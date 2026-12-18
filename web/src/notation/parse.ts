/**
 * The input notation.  ASCII or Unicode: `->` `&` `|` `~` `T` (⊤) `F` (⊥) `[]` `<>` `nu0` (ν₀)
 * `@1` `#0` (the bound branch ▢0), and parentheses.  `□` and `◇` are read at the focus:
 * `□φ := ν_f @▢0 φ` with `f` the focus, `◇φ := ¬□¬φ` (Lean `WFF.box`, `WFF.dia`).
 */
import { BOT, neg, type WFF, type WRef } from '../core/syntax';

export class ParseError extends Error {}

type Tok = { t: string; v?: number | string };

const SYMS: [string, string][] = [
  ['->', 'imp'], ['→', 'imp'], ['&', 'and'], ['∧', 'and'], ['|', 'or'], ['∨', 'or'], ['~', 'neg'],
  ['¬', 'neg'], ['[]', 'box'], ['□', 'box'], ['<>', 'dia'], ['◇', 'dia'], ['(', '('], [')', ')'],
  ['@', 'at'], ['⊤', 'top'], ['⊥', 'bot'], ['ν', 'nu'], ['#', '#'], ['▢', '#'], ['_', '_'],
];

function tokenize(s: string): Tok[] {
  const toks: Tok[] = [];
  let i = 0;
  while (i < s.length) {
    const c = s[i];
    if (/\s/.test(c)) { i++; continue; }
    const m = SYMS.find(([k]) => s.startsWith(k, i));
    if (m) { toks.push({ t: m[1] }); i += m[0].length; continue; }
    if (/[0-9]/.test(c)) {
      let j = i;
      while (j < s.length && /[0-9]/.test(s[j])) j++;
      toks.push({ t: 'num', v: +s.slice(i, j) });
      i = j;
      continue;
    }
    if (/[A-Za-z]/.test(c)) {
      let j = i;
      while (j < s.length && /[A-Za-z0-9']/.test(s[j])) j++;
      const w = s.slice(i, j);
      i = j;
      const nu = /^nu([0-9]*)$/.exec(w);
      if (nu) {
        toks.push({ t: 'nu' });
        if (nu[1]) toks.push({ t: 'num', v: +nu[1] });
      } else if (w === 'T') toks.push({ t: 'top' });
      else if (w === 'F') toks.push({ t: 'bot' });
      else toks.push({ t: 'id', v: w });
      continue;
    }
    throw new ParseError(`unexpected '${c}'`);
  }
  return toks;
}

/** What the parser builds: formulas with `□` and `◇` still in them. */
export type Surface =
  | { k: 'atom'; r: string }
  | { k: 'top' } | { k: 'bot' }
  | { k: 'and' | 'or' | 'imp'; a: Surface; b: Surface }
  | { k: 'box' | 'dia'; b: Surface }
  | { k: 'nu'; m: WRef; b: Surface }
  | { k: 'goto'; t: WRef; b: Surface };

export function parseSurface(s: string): Surface {
  const toks = tokenize(s);
  let k = 0;
  const peek = () => toks[k];
  const eat = (t: string) => {
    if (!toks[k] || toks[k].t !== t) throw new ParseError(t === 'num' ? 'expected a number' : `expected ${t}`);
    return toks[k++];
  };
  const ref = (): WRef => {
    if (peek()?.t === '_') k++;
    const tk = peek();
    if (tk?.t === '#') { k++; return { bnd: eat('num').v as number }; }
    if (tk?.t === 'num') { k++; return { free: tk.v as number }; }
    throw new ParseError('expected a node: a number, or #k for a bound branch');
  };
  const imp = (): Surface => {
    const a = or();
    if (peek()?.t === 'imp') { k++; return { k: 'imp', a, b: imp() }; }
    return a;
  };
  const or = (): Surface => {
    let a = and();
    while (peek()?.t === 'or') { k++; a = { k: 'or', a, b: and() }; }
    return a;
  };
  const and = (): Surface => {
    let a = un();
    while (peek()?.t === 'and') { k++; a = { k: 'and', a, b: un() }; }
    return a;
  };
  const un = (): Surface => {
    const tk = peek();
    if (!tk) throw new ParseError('the formula ends too soon');
    k++;
    switch (tk.t) {
      case 'neg': return { k: 'imp', a: un(), b: { k: 'bot' } };
      case 'box': return { k: 'box', b: un() };
      case 'dia': return { k: 'dia', b: un() };
      case 'nu': { const m = ref(); return { k: 'nu', m, b: un() }; }
      case 'at': { const t = ref(); return { k: 'goto', t, b: un() }; }
      case 'top': return { k: 'top' };
      case 'bot': return { k: 'bot' };
      case 'id': return { k: 'atom', r: tk.v as string };
      case '(': { const f = imp(); eat(')'); return f; }
    }
    throw new ParseError('unexpected symbol');
  };
  const f = imp();
  if (k < toks.length) throw new ParseError('unexpected text after the formula');
  return f;
}

/** A place inside a formula: a free node, or the binder at depth `lvl` (counted from outside). */
type Place = { free: number } | { lvl: number };
const toRef = (p: Place, depth: number): WRef => ('free' in p ? { free: p.free } : { bnd: depth - 1 - p.lvl });
const toPlace = (r: WRef, depth: number): Place => ('free' in r ? { free: r.free } : { lvl: depth - 1 - r.bnd });

function expand(f: Surface, depth: number, focus: Place): WFF {
  const bound = (r: WRef) => {
    if ('bnd' in r && r.bnd >= depth) throw new ParseError(`▢${r.bnd} has no ν binding it`);
  };
  switch (f.k) {
    case 'atom': return { k: 'atom', r: f.r, args: [] };
    case 'top': case 'bot': return { k: f.k };
    case 'and': case 'or': case 'imp':
      return { k: f.k, a: expand(f.a, depth, focus), b: expand(f.b, depth, focus) };
    case 'box':
      return { k: 'nu', m: toRef(focus, depth),
        b: { k: 'goto', t: { bnd: 0 }, b: expand(f.b, depth + 1, { lvl: depth }) } };
    case 'dia': {
      const box: WFF = { k: 'nu', m: toRef(focus, depth),
        b: { k: 'goto', t: { bnd: 0 }, b: neg(expand(f.b, depth + 1, { lvl: depth })) } };
      return { k: 'imp', a: box, b: BOT };
    }
    case 'nu': bound(f.m); return { k: 'nu', m: f.m, b: expand(f.b, depth + 1, focus) };
    case 'goto': bound(f.t); return { k: 'goto', t: f.t, b: expand(f.b, depth, toPlace(f.t, depth)) };
  }
}

/** A formula typed at node `focus`. */
export function parseAt(text: string, focus: number): WFF {
  if (!text || !text.trim()) throw new ParseError('type a formula');
  return expand(parseSurface(text), 0, { free: focus });
}
