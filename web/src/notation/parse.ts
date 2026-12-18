/**
 * The input notation.  ASCII or Unicode: `->` `&` `|` `~` `T` (⊤) `F` (⊥) `[]` `<>` `nu0` (ν₀)
 * `@1` `#0` (the bound branch ▢0), and parentheses.  `□` and `◇` are read at the focus:
 * `□φ := ν_f @▢0 φ` with `f` the focus, `◇φ := ¬□¬φ` (Lean `WFF.box`, `WFF.dia`).
 *
 * First order (stage 2): `P(x, f(y))`, `s = t`, and `all x φ` / `ex x φ` (or `∀x φ`, `∃x φ`).  A
 * quantifier binds tightly, like `¬`; with a dot, `∀x. φ`, its scope runs as far right as it can.
 * In a term, a name bound by a quantifier around it is that bound variable; otherwise a nullary
 * function symbol of the signature is a constant; otherwise it is a free variable (checked against
 * the line's context later, by `wf`).  `x_1` and `x₁` are names like any other.
 */
import { emptySignature, type Signature } from '../core/signature';
import { BASE, bvar, BOT, fvar, neg, type Term, type WFF, type WRef } from '../core/syntax';

export class ParseError extends Error {}

type Tok = { t: string; v?: number | string };

const SYMS: [string, string][] = [
  ['->', 'imp'], ['→', 'imp'], ['&', 'and'], ['∧', 'and'], ['|', 'or'], ['∨', 'or'], ['~', 'neg'],
  ['¬', 'neg'], ['[]', 'box'], ['□', 'box'], ['<>', 'dia'], ['◇', 'dia'], ['(', '('], [')', ')'],
  ['@', 'at'], ['⊤', 'top'], ['⊥', 'bot'], ['ν', 'nu'], ['#', '#'], ['▢', '#'], ['_', '_'],
  ['∀', 'all'], ['∃', 'ex'], ['=', '='], [',', ','], ['.', '.'],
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
      let w = s.slice(i, j);
      const nu = /^nu([0-9]*)$/.exec(w);
      if (!nu) {
        // `x_1` and `x₁` are names.
        const sub = /^(_[0-9]+|[₀-₉]+)/.exec(s.slice(j));
        if (sub) { w += sub[0]; j += sub[0].length; }
      }
      i = j;
      if (nu) {
        toks.push({ t: 'nu' });
        if (nu[1]) toks.push({ t: 'num', v: +nu[1] });
      } else if (w === 'T') toks.push({ t: 'top' });
      else if (w === 'F') toks.push({ t: 'bot' });
      else if (w === 'all') toks.push({ t: 'all' });
      else if (w === 'ex') toks.push({ t: 'ex' });
      else toks.push({ t: 'id', v: w });
      continue;
    }
    throw new ParseError(`unexpected '${c}'`);
  }
  return toks;
}

/** A term as typed: names not yet resolved. */
export interface STerm { name: string; args: STerm[] | null }

/** What the parser builds: formulas with `□` and `◇` still in them, names unresolved. */
export type Surface =
  | { k: 'atom'; r: string; args: STerm[] }
  | { k: 'eq'; a: STerm; b: STerm }
  | { k: 'all' | 'ex'; x: string; b: Surface }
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
  const term = (): STerm => {
    const tk = peek();
    if (tk?.t !== 'id') throw new ParseError('expected a term');
    k++;
    return { name: tk.v as string, args: peek()?.t === '(' ? argList() : null };
  };
  const argList = (): STerm[] => {
    eat('(');
    const args = [term()];
    while (peek()?.t === ',') { k++; args.push(term()); }
    eat(')');
    return args;
  };
  /** An atom `P`, `P(t, …)`, or an equation `s = t`. */
  const atomic = (name: string): Surface => {
    const args = peek()?.t === '(' ? argList() : null;
    if (peek()?.t === '=') {
      k++;
      return { k: 'eq', a: { name, args }, b: term() };
    }
    return { k: 'atom', r: name, args: args ?? [] };
  };
  const quant = (q: 'all' | 'ex'): Surface => {
    const tk = peek();
    if (tk?.t !== 'id') throw new ParseError(`${q === 'all' ? '∀' : '∃'} needs a variable name`);
    k++;
    if (peek()?.t === '.') { k++; return { k: q, x: tk.v as string, b: imp() }; }
    return { k: q, x: tk.v as string, b: un() };
  };
  const un = (): Surface => {
    const tk = peek();
    if (!tk) throw new ParseError('the formula ends too soon');
    k++;
    switch (tk.t) {
      case 'all': return quant('all');
      case 'ex': return quant('ex');
      case 'neg': return { k: 'imp', a: un(), b: { k: 'bot' } };
      case 'box': return { k: 'box', b: un() };
      case 'dia': return { k: 'dia', b: un() };
      case 'nu': { const m = ref(); return { k: 'nu', m, b: un() }; }
      case 'at': { const t = ref(); return { k: 'goto', t, b: un() }; }
      case 'top': return { k: 'top' };
      case 'bot': return { k: 'bot' };
      case 'id': return atomic(tk.v as string);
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

/** A typed term resolved: bound names (innermost first in `names`), constants, free variables. */
function resolveTerm(t: STerm, names: string[], sig: Signature): Term {
  if (t.args) return { k: 'func', f: t.name, args: t.args.map((a) => resolveTerm(a, names, sig)) };
  const i = names.indexOf(t.name);
  if (i >= 0) return bvar(i);
  if (sig.funcs.some((s) => s.name === t.name)) return { k: 'func', f: t.name, args: [] };
  return fvar(t.name);
}

function expand(f: Surface, depth: number, focus: Place, names: string[], sig: Signature): WFF {
  const bound = (r: WRef) => {
    if ('bnd' in r && r.bnd >= depth) throw new ParseError(`▢${r.bnd} has no ν binding it`);
  };
  const go = (g: Surface, d: number, at: Place) => expand(g, d, at, names, sig);
  switch (f.k) {
    case 'atom': return { k: 'atom', r: f.r, args: f.args.map((t) => resolveTerm(t, names, sig)) };
    case 'eq': return { k: 'eq', a: resolveTerm(f.a, names, sig), b: resolveTerm(f.b, names, sig) };
    case 'all': case 'ex': return { k: f.k, ty: BASE, b: expand(f.b, depth, focus, [f.x, ...names], sig) };
    case 'top': case 'bot': return { k: f.k };
    case 'and': case 'or': case 'imp':
      return { k: f.k, a: go(f.a, depth, focus), b: go(f.b, depth, focus) };
    case 'box':
      return { k: 'nu', m: toRef(focus, depth),
        b: { k: 'goto', t: { bnd: 0 }, b: go(f.b, depth + 1, { lvl: depth }) } };
    case 'dia': {
      const box: WFF = { k: 'nu', m: toRef(focus, depth),
        b: { k: 'goto', t: { bnd: 0 }, b: neg(go(f.b, depth + 1, { lvl: depth })) } };
      return { k: 'imp', a: box, b: BOT };
    }
    case 'nu': bound(f.m); return { k: 'nu', m: f.m, b: go(f.b, depth + 1, focus) };
    case 'goto': bound(f.t); return { k: 'goto', t: f.t, b: go(f.b, depth, toPlace(f.t, depth)) };
  }
}

/** A formula typed at node `focus`; `sig` tells constants from free variables. */
export function parseAt(text: string, focus: number, sig: Signature = emptySignature()): WFF {
  if (!text || !text.trim()) throw new ParseError('type a formula');
  return expand(parseSurface(text), 0, { free: focus }, [], sig);
}

/** A term typed on its own (a term line's, or a rule's parameter). */
export function parseTerm(text: string, sig: Signature = emptySignature()): Term {
  if (!text || !text.trim()) throw new ParseError('type a term');
  const toks = tokenize(text);
  // A term is an atom's argument: parse `P(t)` and take the argument.
  const s = parseSurface(`P(${text})`);
  if (s.k !== 'atom' || s.args.length !== 1 || !toks.length) throw new ParseError('expected one term');
  return resolveTerm(s.args[0], [], sig);
}
