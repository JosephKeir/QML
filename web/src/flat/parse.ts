/**
 * Flat input notation (plan §13.4).  ASCII or Unicode, as on the main page: `->` `&` `|` `~` `T`
 * (⊤) `F` (⊥) `[]` (□) `<>` (◇), `all x φ` / `ex x φ` (or `∀`, `∃`; a type after a colon,
 * `all y:[]base, φ`; with a dot or a comma the scope runs as far right as it can).
 *
 * * Types: `base` (`ι`), `1` (`𝟙`), `A * B` (`×`), `[]A`, `<>A`.
 * * `[]φ`, `<>_x φ` (`◇_x`), `[]_x φ` (`□_x φ := ¬◇_x¬φ`).  A subscript is a path up to the next
 *   space, or anything in braces (`<>_{p.1} φ`).
 * * Paths: a name and steps `.1`, `.2`, and the content marks `_[]` (`c□`, also `_□`) and `_<>`
 *   (`o◇`, also `_◇`).  The marks may be left out: elaboration then reads them off the operators
 *   around the path (the one visible path with those projections).  Once any mark is typed, the
 *   path is taken as written.
 * * Terms: `f(s, t)`, a constant (a nullary function symbol), `()`, `<s, t>` (`⟨s, t⟩`), `[]t`
 *   (`□t`, `t` built inside `□`), `<>_x t` (`◇_x t`, built inside `◇_x`).
 *
 * In a term a name bound by a quantifier around it is that bound variable; otherwise a nullary
 * function symbol is a constant; otherwise it is a free variable, looked up in the context.
 */
import type { Signature } from '../core/signature';
import { funcArity, relArity } from '../core/signature';
import { boxIn, diaIn, insert, mapOf, reach, type FCtx, type FMap } from './ctx';
import { printFPath, printFTy, TEXT } from './print';
import {
  deepEqual, type FPath, type FRoot, type FStep, type FTerm, type FTy, type FWFF,
} from './syntax';
import { FWfError, wfIn } from './wf';

export class FParseError extends Error {}

type Tok = { t: string; v?: number | string; sp?: boolean };

const SYMS: [string, string][] = [
  ['->', 'imp'], ['→', 'imp'], ['&', 'and'], ['∧', 'and'], ['|', 'or'], ['∨', 'or'], ['~', 'neg'], ['¬', 'neg'],
  ['[]', 'box'], ['□', 'box'], ['<>', 'dia'], ['◇', 'dia'], ['(', '('], [')', ')'], ['⊤', 'top'], ['⊥', 'bot'],
  ['∀', 'all'], ['∃', 'ex'], ['=', '='], [',', ','], ['.', '.'], ['{', '{'], ['}', '}'], [':', ':'],
  ['*', '*'], ['×', '*'], ['ι', 'iota'], ['𝟙', 'one'], ['⟨', '<'], ['⟩', '>'], ['<', '<'], ['>', '>'],
  ['_', '_'],
];

function tokenize(s: string): Tok[] {
  const toks: Tok[] = [];
  let i = 0, sp = false;
  const push = (t: Tok) => { if (sp) t.sp = true; sp = false; toks.push(t); };
  while (i < s.length) {
    const c = s[i];
    if (/\s/.test(c)) { i++; sp = true; continue; }
    if (/[A-Za-z]/.test(c)) {
      let j = i;
      while (j < s.length && /[A-Za-z0-9']/.test(s[j])) j++;
      let w = s.slice(i, j);
      const sub = /^(_[0-9]+|[₀-₉]+)/.exec(s.slice(j));
      if (sub) { w += sub[0]; j += sub[0].length; }
      i = j;
      if (w === 'T') push({ t: 'top' });
      else if (w === 'F') push({ t: 'bot' });
      else if (w === 'all' || w === 'ex') push({ t: w });
      else if (w === 'base') push({ t: 'iota' });
      else push({ t: 'id', v: w });
      continue;
    }
    if (/[0-9]/.test(c)) {
      let j = i;
      while (j < s.length && /[0-9]/.test(s[j])) j++;
      push({ t: 'num', v: +s.slice(i, j) });
      i = j;
      continue;
    }
    const m = SYMS.find(([k]) => s.startsWith(k, i));
    if (m) { push({ t: m[1] }); i += m[0].length; continue; }
    throw new FParseError(`unexpected '${c}'`);
  }
  return toks;
}

/** A path as typed: a name, its steps, and whether any mark was typed. */
export interface SPath { name: string; steps: FStep[]; marked: boolean }

export type STerm =
  | { k: 'name'; p: SPath; args: STerm[] | null }
  | { k: 'unit' }
  | { k: 'pair'; a: STerm; b: STerm }
  | { k: 'boxtm'; b: STerm }
  | { k: 'diatm'; x: SPath; b: STerm };

export type SForm =
  | { k: 'atom'; r: string; args: STerm[] }
  | { k: 'eq'; a: STerm; b: STerm }
  | { k: 'top' } | { k: 'bot' }
  | { k: 'and' | 'or' | 'imp'; a: SForm; b: SForm }
  | { k: 'neg'; a: SForm }
  | { k: 'all' | 'ex'; x: string; ty: FTy; b: SForm }
  | { k: 'box'; b: SForm }
  | { k: 'dia' | 'boxx'; x: SPath; b: SForm };

class P {
  private toks: Tok[];
  k = 0;
  constructor(text: string, private sig: Signature) { this.toks = tokenize(text); }
  peek(n = 0) { return this.toks[this.k + n]; }
  is(t: string, n = 0) { return this.peek(n)?.t === t; }
  done() { return this.k >= this.toks.length; }
  eat(t: string) {
    const tk = this.toks[this.k];
    if (!tk || tk.t !== t) throw new FParseError(`expected ${t === 'id' ? 'a name' : t}`);
    this.k++;
    return tk;
  }

  /* types */
  ty(): FTy {
    const a = this.tyPre();
    if (this.is('*')) { this.k++; return { k: 'prod', a, b: this.ty() }; }
    return a;
  }
  tyPre(): FTy {
    const tk = this.peek();
    if (!tk) throw new FParseError('expected a type');
    if (tk.t === 'iota') { this.k++; return { k: 'base' }; }
    if (tk.t === 'one' || (tk.t === 'num' && tk.v === 1)) { this.k++; return { k: 'unit' }; }
    if (tk.t === 'box') { this.k++; return { k: 'box', a: this.tyPre() }; }
    if (tk.t === 'dia') { this.k++; return { k: 'dia', a: this.tyPre() }; }
    if (tk.t === '(') { this.k++; const t = this.ty(); this.eat(')'); return t; }
    throw new FParseError('expected a type');
  }

  /* paths: a name, then steps with no space before them */
  steps(): { steps: FStep[]; marked: boolean } {
    const steps: FStep[] = [];
    let marked = false;
    for (;;) {
      const a = this.peek(), b = this.peek(1);
      if (!a || a.sp || !b || b.sp) break;
      if (a.t === '.' && b.t === 'num' && (b.v === 1 || b.v === 2)) {
        steps.push(b.v === 1 ? 'fst' : 'snd');
        this.k += 2;
      } else if (a.t === '_' && (b.t === 'box' || b.t === 'dia')) {
        steps.push(b.t);
        marked = true;
        this.k += 2;
      } else break;
    }
    return { steps, marked };
  }
  path(): SPath {
    const name = this.eat('id').v as string;
    return { name, ...this.steps() };
  }
  /** `_x` or `_{path}`. */
  subscript(): SPath {
    this.eat('_');
    if (this.is('{')) { this.k++; const p = this.path(); this.eat('}'); return p; }
    return this.path();
  }

  /* terms */
  term(): STerm {
    const tk = this.peek();
    if (!tk) throw new FParseError('expected a term');
    if (tk.t === '(' && this.is(')', 1)) { this.k += 2; return { k: 'unit' }; }
    if (tk.t === '(') { this.k++; const t = this.term(); this.eat(')'); return t; }
    if (tk.t === '<') {
      this.k++;
      const a = this.term();
      this.eat(',');
      const b = this.term();
      this.eat('>');
      return { k: 'pair', a, b };
    }
    if (tk.t === 'box') { this.k++; return { k: 'boxtm', b: this.term() }; }
    if (tk.t === 'dia') { this.k++; const x = this.subscript(); return { k: 'diatm', x, b: this.term() }; }
    if (tk.t === 'id') {
      const p = this.path();
      if (!p.steps.length && this.is('(') && !this.peek()!.sp) {
        this.k++;
        const args: STerm[] = [];
        if (!this.is(')')) {
          args.push(this.term());
          while (this.is(',')) { this.k++; args.push(this.term()); }
        }
        this.eat(')');
        return { k: 'name', p, args };
      }
      return { k: 'name', p, args: null };
    }
    throw new FParseError('expected a term');
  }

  /* formulas */
  formula(): SForm {
    const a = this.or();
    if (this.is('imp')) { this.k++; return { k: 'imp', a, b: this.formula() }; }
    return a;
  }
  or(): SForm {
    let a = this.and();
    while (this.is('or')) { this.k++; a = { k: 'or', a, b: this.and() }; }
    return a;
  }
  and(): SForm {
    let a = this.un();
    while (this.is('and')) { this.k++; a = { k: 'and', a, b: this.un() }; }
    return a;
  }
  un(): SForm {
    const tk = this.peek();
    if (!tk) throw new FParseError('expected a formula');
    if (tk.t === 'neg') { this.k++; return { k: 'neg', a: this.un() }; }
    if (tk.t === 'box') {
      this.k++;
      if (this.is('_') && !this.peek()!.sp) { const x = this.subscript(); return { k: 'boxx', x, b: this.un() }; }
      return { k: 'box', b: this.un() };
    }
    if (tk.t === 'dia') {
      this.k++;
      if (!this.is('_')) throw new FParseError('◇ takes a witness: ◇_x φ');
      const x = this.subscript();
      return { k: 'dia', x, b: this.un() };
    }
    if (tk.t === 'all' || tk.t === 'ex') {
      this.k++;
      const x = this.eat('id').v as string;
      let ty: FTy = { k: 'base' };
      if (this.is(':')) { this.k++; ty = this.tyPre(); }
      if (this.is('.') || this.is(',')) {
        this.k++;
        return { k: tk.t, x, ty, b: this.formula() };
      }
      return { k: tk.t, x, ty, b: this.un() };
    }
    return this.atomic();
  }
  atomic(): SForm {
    const tk = this.peek()!;
    if (tk.t === 'top') { this.k++; return { k: 'top' }; }
    if (tk.t === 'bot') { this.k++; return { k: 'bot' }; }
    if (tk.t === '(' && !this.is(')', 1)) {
      // a bracketed formula, or a bracketed term before `=`
      const save = this.k;
      try {
        this.k++;
        const f = this.formula();
        this.eat(')');
        if (!this.is('=')) return f;
      } catch (e) {
        if (!(e instanceof FParseError)) throw e;
      }
      this.k = save;
    }
    if (tk.t === 'id' && relArity(this.sig, tk.v as string) !== undefined) {
      this.k++;
      const args: STerm[] = [];
      if (this.is('(') && !this.peek()!.sp) {
        this.k++;
        if (!this.is(')')) {
          args.push(this.term());
          while (this.is(',')) { this.k++; args.push(this.term()); }
        }
        this.eat(')');
      }
      return { k: 'atom', r: tk.v as string, args };
    }
    const a = this.term();
    this.eat('=');
    return { k: 'eq', a, b: this.term() };
  }
}

export function parseSurface(text: string, sig: Signature): SForm {
  const p = new P(text, sig);
  const f = p.formula();
  if (!p.done()) throw new FParseError('unexpected text at the end');
  return f;
}
export function parseTySurface(text: string): FTy {
  const p = new P(text, { funcs: [], rels: [] });
  const t = p.ty();
  if (!p.done()) throw new FParseError('unexpected text after the type');
  return t;
}
export function parseTermSurface(text: string, sig: Signature): STerm {
  const p = new P(text, sig);
  const t = p.term();
  if (!p.done()) throw new FParseError('unexpected text after the term');
  return t;
}

/* ---------------------------------------------------------------- elaboration */

/** Where elaboration stands: the map, and the quantifiers around (innermost last). */
interface Scope { M: FMap; bound: string[] }

const strip = (steps: FStep[]): FStep[] => steps.filter((s) => s === 'fst' || s === 'snd');

/** A typed path resolved: its root, and its marks read off the scope if none were typed. */
function resolvePath(sig: Signature, S: Scope, p: SPath): FPath {
  const qd = S.bound.length, i = S.bound.lastIndexOf(p.name);
  let root: FRoot;
  if (i >= 0) root = { bnd: qd - 1 - i };
  else {
    if (funcArity(sig, p.name) !== undefined) throw new FParseError(`${p.name} is a function symbol, not a variable`);
    root = { free: p.name };
  }
  const lvl: FRoot = 'bnd' in root ? { bnd: qd - 1 - root.bnd } : root;
  const show = (steps: FStep[]) => printFPath({ root: { free: p.name }, steps }, TEXT);
  if (p.marked) {
    if (!reach(S.M).some((e) => deepEqual(e.path, { root: lvl, steps: p.steps })))
      throw new FParseError(`${show(p.steps)} is not visible here`);
    return { root, steps: p.steps };
  }
  const want = strip(p.steps);
  const hits = reach(S.M).filter((e) => deepEqual(e.path.root, lvl) && deepEqual(strip(e.path.steps), want));
  if (!hits.length) throw new FParseError(`${show(p.steps)} is not visible here`);
  if (hits.length > 1) throw new FParseError(`${show(p.steps)} is ambiguous here: write its marks`);
  return { root, steps: hits[0].path.steps };
}
const lvlPath = (p: FPath, qd: number): FPath =>
  ('bnd' in p.root ? { root: { bnd: qd - 1 - p.root.bnd }, steps: p.steps } : p);

function elabTerm(sig: Signature, S: Scope, t: STerm): FTerm {
  switch (t.k) {
    case 'unit': return { k: 'unit' };
    case 'pair': return { k: 'pair', a: elabTerm(sig, S, t.a), b: elabTerm(sig, S, t.b) };
    case 'boxtm': return { k: 'boxtm', b: elabTerm(sig, { M: boxIn(S.M), bound: S.bound }, t.b) };
    case 'diatm': {
      const x = resolvePath(sig, S, t.x);
      return { k: 'diatm', x, b: elabTerm(sig, { M: diaIn(S.M, lvlPath(x, S.bound.length)), bound: S.bound }, t.b) };
    }
    case 'name': {
      const { p, args } = t;
      const bound = S.bound.includes(p.name);
      if (!bound && funcArity(sig, p.name) !== undefined) {
        if (p.steps.length) throw new FParseError(`${p.name} is a function symbol: it has no components`);
        return { k: 'func', f: p.name, args: (args ?? []).map((a) => elabTerm(sig, S, a)) };
      }
      if (args) throw new FParseError(`${p.name} is not a function symbol`);
      return { k: 'var', v: resolvePath(sig, S, p) };
    }
  }
}

function elab(sig: Signature, S: Scope, f: SForm): FWFF {
  const go = (g: SForm) => elab(sig, S, g);
  switch (f.k) {
    case 'atom': return { k: 'atom', r: f.r, args: f.args.map((a) => elabTerm(sig, S, a)) };
    case 'eq': return { k: 'eq', a: elabTerm(sig, S, f.a), b: elabTerm(sig, S, f.b) };
    case 'top': case 'bot': return { k: f.k };
    case 'and': case 'or': case 'imp': return { k: f.k, a: go(f.a), b: go(f.b) };
    case 'neg': return { k: 'imp', a: go(f.a), b: { k: 'bot' } };
    case 'all': case 'ex': {
      const qd = S.bound.length;
      return { k: f.k, ty: f.ty, b: elab(sig, { M: insert(S.M, { bnd: qd }, f.ty), bound: [...S.bound, f.x] }, f.b) };
    }
    case 'box': return { k: 'box', b: elab(sig, { M: boxIn(S.M), bound: S.bound }, f.b) };
    case 'dia': case 'boxx': {
      const x = resolvePath(sig, S, f.x);
      const body = elab(sig, { M: diaIn(S.M, lvlPath(x, S.bound.length)), bound: S.bound }, f.b);
      const d: FWFF = { k: 'dia', x, b: f.k === 'dia' ? body : { k: 'imp', a: body, b: { k: 'bot' } } };
      return f.k === 'dia' ? d : { k: 'imp', a: d, b: { k: 'bot' } };
    }
  }
}

const showP = (p: FPath) => printFPath(p, TEXT);

/** A formula typed in a context, resolved and checked well formed there. */
export function parseFormula(text: string, sig: Signature, C: FCtx): FWFF {
  const s = parseSurface(text, sig);
  const M = mapOf(C);
  const f = elab(sig, { M, bound: [] }, s);
  try {
    wfIn(sig, M, f, 0, showP);
  } catch (e) {
    if (e instanceof FWfError) throw new FParseError(e.message);
    throw e;
  }
  return f;
}

/** A term typed in a context (for `∀E`, `∃I`, `=I`), resolved; its type is checked by the rule. */
export function parseTerm(text: string, sig: Signature, C: FCtx): FTerm {
  return elabTerm(sig, { M: mapOf(C), bound: [] }, parseTermSurface(text, sig));
}

/** A formula with a hole (`=E`'s motive): the hole a quantifier's slot of type ι, named `hole`. */
export function parseMotive(text: string, hole: string, sig: Signature, C: FCtx): FWFF {
  const s = parseSurface(text, sig);
  const M = insert(mapOf(C), { bnd: 0 }, { k: 'base' });
  const f = elab(sig, { M, bound: [hole] }, s);
  try {
    wfIn(sig, M, f, 1, showP);
  } catch (e) {
    if (e instanceof FWfError) throw new FParseError(e.message);
    throw e;
  }
  return f;
}

export const parseType = parseTySurface;
export { printFTy };

/**
 * A context as typed: entries separated by commas, read left to right: `u : A` declares `u`,
 * `[]` (`□`) enters `□`'s view, `<>_x` (`◇_x`) enters `◇_x`'s (`x` resolved where it stands,
 * marks read off as in formulas).  The entries follow `base` (empty text: `base` itself).
 */
export function parseCtx(text: string, sig: Signature, base: FCtx = []): FCtx {
  const parts: string[] = [];
  let depth = 0, cur = '';
  for (const ch of text) {
    if ('({⟨<'.includes(ch)) depth++;
    if (')}⟩>'.includes(ch)) depth--;
    if (ch === ',' && depth === 0) { parts.push(cur); cur = ''; } else cur += ch;
  }
  if (cur.trim()) parts.push(cur);
  const C: FCtx = [...base];
  for (const raw of parts) {
    const s = raw.trim();
    if (s === '[]' || s === '□') { C.push({ k: 'box' }); continue; }
    const d = /^(<>|◇)\s*_\s*(.+)$/.exec(s);
    if (d) {
      const p = new P(d[2].replace(/^\{(.*)\}$/, '$1'), sig);
      const sp = p.path();
      if (!p.done()) throw new FParseError(`a ◇ entry is ◇_x: ${s}`);
      C.push({ k: 'dia', x: resolvePath(sig, { M: mapOf(C), bound: [] }, sp) });
      continue;
    }
    const v = /^([A-Za-z][A-Za-z0-9']*)\s*:\s*(.+)$/.exec(s);
    if (!v) throw new FParseError(`not a context entry: ${s}`);
    if (funcArity(sig, v[1]) !== undefined || relArity(sig, v[1]) !== undefined)
      throw new FParseError(`${v[1]} is a symbol of the signature`);
    C.push({ k: 'var', x: v[1], ty: parseTySurface(v[2]) });
  }
  return C;
}
