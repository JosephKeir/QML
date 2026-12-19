/**
 * The input notation.  ASCII or Unicode: `->` `&` `|` `~` `T` (⊤) `F` (⊥) `[]` `<>` `nu0` (ν₀)
 * `@1` `#0` (the bound branch ▢0), and parentheses.  `□` and `◇` are read at the focus:
 * `□φ := ν_f @▢0 φ` with `f` the focus, `◇φ := ¬□¬φ` (Lean `WFF.box`, `WFF.dia`).
 *
 * First order (stage 2): `P(x, f(y))`, `s = t`, and `all x φ` / `ex x φ` (or `∀x φ`, `∃x φ`).  A
 * quantifier binds tightly, like `¬`; with a dot or a comma, `∀x. φ` or `∀x, φ`, its scope runs as
 * far right as it can (the printer writes the comma).
 * In a term, a name bound by a quantifier around it is that bound variable; otherwise a nullary
 * function symbol of the signature is a constant; otherwise it is a free variable (checked against
 * the line's context later, by `wf`).  `x_1` and `x₁` are names like any other.
 *
 * Stage 3 (plan §10.2–10.4):
 * * types: `base` (or `ι`), `1` (or `𝟙`), `A * B` (or `×`), `[]A`, `@1 A`, `nu. A`, parentheses;
 *   a quantifier takes one after a colon, `all y:[]base φ` (a product in parentheses);
 * * addresses: a name and steps, `y[1]` (a family at successor 1), `y@1` (read at 1), `y.1`,
 *   `y.2`, and `y_1` for `y[1]@1` (a necessary object's value), `y_{1,#0}` for several;
 * * terms: `()`, `<s, t>`, `@1 u`, `nu. u`, `[]u` (`ν. @▢0 u`: `[]c` is the necessary object
 *   `c_□`).  World indices `#k` count every world binder around them: a formula's `ν` (and `[]`),
 *   a type's, a term's own.
 *
 * Stage 4a (plan §11.2): the type `<>A` (`◇A`); a possible content `o{1}` (`o⦃1⦄`, the step
 * `dia 1`); `<>0_{o{1}} φ` (`◇⁰`, also typed `◇0`); `<>_o φ` and `[]_o φ` (`◇_o`, `□_o`, read at the
 * focus as `◇` and `□` are); the term `<>_o u` (`diatm`: `u` at the term's own branch `#0`, with
 * `o{#0}` opened).  A subscript is a name with steps up to the next space (`<>0_o{1} @1 φ`), or
 * anything in braces (`<>_{p.1} φ`).
 */
import { eqH, termTy } from '../core/eqh';
import { emptySignature, type Signature } from '../core/signature';
import type { VarRegistry } from '../core/vars';
import { printTyText } from './print';
import {
  BASE, BOT, deepEqual, mapAddrRefs, neg, type Addr, type Root, type Step, type Term, type Ty, type WFF, type WRef,
} from '../core/syntax';

export class ParseError extends Error {}

/** A token; `sp`: whitespace before it (an unbraced subscript ends there). */
type Tok = { t: string; v?: number | string; sp?: boolean };

const SYMS: [string, string][] = [
  ['<>0', 'opn'], ['◇⁰', 'opn'], ['◇0', 'opn'], ['⦃', '{'], ['⦄', '}'], ['->', 'imp'], ['→', 'imp'], ['&', 'and'], ['∧', 'and'], ['|', 'or'], ['∨', 'or'], ['~', 'neg'],
  ['¬', 'neg'], ['[]', 'box'], ['□', 'box'], ['<>', 'dia'], ['◇', 'dia'], ['(', '('], [')', ')'],
  ['@', 'at'], ['⊤', 'top'], ['⊥', 'bot'], ['ν', 'nu'], ['#', '#'], ['▢', '#'], ['_', '_'],
  ['∀', 'all'], ['∃', 'ex'], ['==', 'eqh'], ['≡', 'eqh'], ['=', '='], [',', ','], ['.', '.'], ['[', '['], [']', ']'], ['{', '{'],
  ['}', '}'], [':', ':'], ['*', '*'], ['×', '*'], ['ι', 'iota'], ['𝟙', 'one'], ['⟨', '<'], ['⟩', '>'],
  ['<', '<'], ['>', '>'],
];

function tokenize(s: string): Tok[] {
  const toks: Tok[] = [];
  let i = 0, sp = false;
  const push = toks.push.bind(toks);
  toks.push = (...ts: Tok[]) => {
    for (const t of ts) { if (sp) t.sp = true; sp = false; push(t); }
    return toks.length;
  };
  while (i < s.length) {
    const c = s[i];
    if (/\s/.test(c)) { i++; sp = true; continue; }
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

/** An address step as typed; `route` is `_w` or `_{w, …}` (each `[w]@w`). */
export type SStep = Step | { k: 'route'; ws: WRef[] };

/** A term as typed: names not yet resolved. */
export type STerm =
  | { k: 'name'; name: string; args: STerm[] | null; steps: SStep[] }
  | { k: 'unit' }
  | { k: 'pair'; a: STerm; b: STerm }
  | { k: 'atm'; t: WRef; b: STerm }
  | { k: 'nutm'; b: STerm }
  | { k: 'box'; b: STerm }
  | { k: 'diatm'; x: STerm; b: STerm };

/** What the parser builds: formulas with `□` and `◇` still in them, names unresolved. */
export type Surface =
  | { k: 'atom'; r: string; args: STerm[] }
  | { k: 'eq' | 'eqh'; a: STerm; b: STerm }
  | { k: 'all' | 'ex'; x: string; ty: Ty; b: Surface }
  | { k: 'top' } | { k: 'bot' }
  | { k: 'and' | 'or' | 'imp'; a: Surface; b: Surface }
  | { k: 'box' | 'dia'; b: Surface }
  | { k: 'nu'; m: WRef; b: Surface }
  | { k: 'goto'; t: WRef; b: Surface }
  | { k: 'opn'; y: STerm; b: Surface }
  | { k: 'diaX' | 'boxX'; x: STerm; b: Surface };

/** A parser over the tokens of `s`. */
class P {
  private toks: Tok[];
  k = 0;
  constructor(text: string) { this.toks = tokenize(text); }
  peek(n = 0) { return this.toks[this.k + n]; }
  done() { return this.k >= this.toks.length; }
  eat(t: string) {
    if (!this.toks[this.k] || this.toks[this.k].t !== t)
      throw new ParseError(t === 'num' ? 'expected a number' : `expected ${t}`);
    return this.toks[this.k++];
  }
  is(t: string, n = 0) { return this.peek(n)?.t === t; }

  ref(): WRef {
    if (this.is('_')) this.k++;
    const tk = this.peek();
    if (tk?.t === '#') { this.k++; return { bnd: this.eat('num').v as number }; }
    if (tk?.t === 'num') { this.k++; return { free: tk.v as number }; }
    throw new ParseError('expected a node: a number, or #k for a bound branch');
  }

  /** A type: prefix forms bind tightly, `*` is right-associative. */
  ty(): Ty {
    const a = this.tyUn();
    if (this.is('*')) { this.k++; return { k: 'prod', a, b: this.ty() }; }
    return a;
  }
  tyUn(): Ty {
    const tk = this.peek();
    if (!tk) throw new ParseError('expected a type');
    switch (tk.t) {
      case 'box': this.k++; return { k: 'nu', b: { k: 'at', w: { bnd: 0 }, a: this.tyUn() } };
      case 'at': { this.k++; const w = this.ref(); return { k: 'at', w, a: this.tyUn() }; }
      case 'nu': this.k++; this.eat('.'); return { k: 'nu', b: this.tyUn() };
      case 'dia': this.k++; return { k: 'dia', a: this.tyUn() };
      case 'iota': this.k++; return BASE;
      case 'one': this.k++; return { k: 'unit' };
      case 'num':
        if (tk.v !== 1) throw new ParseError('a type: base, 1, A * B, []A, @1 A, nu. A or <>A');
        this.k++;
        return { k: 'unit' };
      case 'id':
        if (tk.v !== 'base') throw new ParseError(`${tk.v} is not a type (base, 1, A * B, []A, @1 A, nu. A, <>A)`);
        this.k++;
        return BASE;
      case '(': { this.k++; const t = this.ty(); this.eat(')'); return t; }
    }
    throw new ParseError('expected a type');
  }

  /** A term. */
  term(): STerm {
    const tk = this.peek();
    if (!tk) throw new ParseError('expected a term');
    switch (tk.t) {
      case 'box': this.k++; return { k: 'box', b: this.term() };
      case 'dia': {
        this.k++;
        if (!this.is('_')) throw new ParseError('a possible object\'s term is <>_x u, x the object it is built on');
        const x = this.subAddr();
        return { k: 'diatm', x, b: this.term() };
      }
      case 'at': { this.k++; const t = this.ref(); return { k: 'atm', t, b: this.term() }; }
      case 'nu': this.k++; this.eat('.'); return { k: 'nutm', b: this.term() };
      case '(':
        this.k++;
        if (this.is(')')) { this.k++; return { k: 'unit' }; }
        { const t = this.term(); this.eat(')'); return t; }
      case '<': {
        this.k++;
        const a = this.term();
        this.eat(',');
        const b = this.term();
        this.eat('>');
        return { k: 'pair', a, b };
      }
      case 'id': {
        this.k++;
        const args = this.is('(') ? this.argList() : null;
        return { k: 'name', name: tk.v as string, args, steps: args ? [] : this.steps() };
      }
    }
    throw new ParseError('expected a term');
  }
  argList(): STerm[] {
    this.eat('(');
    const args = [this.term()];
    while (this.is(',')) { this.k++; args.push(this.term()); }
    this.eat(')');
    return args;
  }
  /** A subscript address, after `_`: a name with steps, or a term in braces. */
  subAddr(): STerm {
    this.eat('_');
    if (this.is('{')) {
      this.k++;
      const t = this.term();
      this.eat('}');
      return t;
    }
    const tk = this.peek();
    if (tk?.t !== 'id') throw new ParseError('expected an address: a name with steps, or one in braces');
    this.k++;
    return { k: 'name', name: tk.v as string, args: null, steps: this.steps(true) };
  }

  /** An address's steps after a name; with `tight`, up to the first space (a subscript's). */
  steps(tight = false): SStep[] {
    const out: SStep[] = [];
    for (;;) {
      if (tight && this.peek()?.sp) return out;
      if (this.is('{')) { this.k++; const w = this.ref(); this.eat('}'); out.push({ k: 'dia', w }); continue; }
      if (this.is('[')) { this.k++; const w = this.ref(); this.eat(']'); out.push({ k: 'app', w }); continue; }
      if (this.is('at') && (this.is('num', 1) || this.is('#', 1))) { this.k++; out.push({ k: 'at', w: this.ref() }); continue; }
      if (this.is('.') && this.is('num', 1)) {
        if (![1, 2].includes(this.peek(1)!.v as number)) throw new ParseError('a pair has the components .1 and .2');
        this.k++;
        out.push({ k: this.eat('num').v === 1 ? 'fst' : 'snd' });
        continue;
      }
      if (this.is('_') && this.is('{', 1)) {
        this.k += 2;
        const ws = [this.ref()];
        while (this.is(',')) { this.k++; ws.push(this.ref()); }
        this.eat('}');
        out.push({ k: 'route', ws });
        continue;
      }
      if (this.is('_')) { this.k++; out.push({ k: 'route', ws: [this.ref()] }); continue; }
      return out;
    }
  }
}

export function parseSurface(text: string): Surface {
  const p = new P(text);
  const imp = (): Surface => {
    const a = or();
    if (p.is('imp')) { p.k++; return { k: 'imp', a, b: imp() }; }
    return a;
  };
  const or = (): Surface => {
    let a = and();
    while (p.is('or')) { p.k++; a = { k: 'or', a, b: and() }; }
    return a;
  };
  const and = (): Surface => {
    let a = un();
    while (p.is('and')) { p.k++; a = { k: 'and', a, b: un() }; }
    return a;
  };
  /** An atom `P`, `P(t, …)`, or an equation `s = t` (whose left side may be any term). */
  const atomic = (): Surface => {
    const save = p.k;
    const tk = p.peek();
    if (tk?.t === 'id' && !p.is('=', 1) && !p.is('eqh', 1) && !p.is('[', 1) && !p.is('.', 1) && !p.is('_', 1) && !p.is('{', 1) &&
      !(p.is('at', 1) && (p.is('num', 2) || p.is('#', 2)))) {
      p.k++;
      const args = p.is('(') ? p.argList() : null;
      if (!p.is('=') && !p.is('eqh')) return { k: 'atom', r: tk.v as string, args: args ?? [] };
      p.k = save;
    }
    const a = p.term();
    if (p.is('eqh')) { p.k++; return { k: 'eqh', a, b: p.term() }; }
    p.eat('=');
    return { k: 'eq', a, b: p.term() };
  };
  const quant = (q: 'all' | 'ex'): Surface => {
    const tk = p.peek();
    if (tk?.t !== 'id') throw new ParseError(`${q === 'all' ? '∀' : '∃'} needs a variable name`);
    p.k++;
    let ty: Ty = BASE;
    if (p.is(':')) { p.k++; ty = p.tyUn(); }
    // `all x. φ` or `all x, φ`: the scope runs as far right as it can.
    if (p.is('.') || p.is(',')) { p.k++; return { k: q, x: tk.v as string, ty, b: imp() }; }
    return { k: q, x: tk.v as string, ty, b: un() };
  };
  const un = (): Surface => {
    const tk = p.peek();
    if (!tk) throw new ParseError('the formula ends too soon');
    switch (tk.t) {
      case 'all': p.k++; return quant('all');
      case 'ex': p.k++; return quant('ex');
      case 'neg': p.k++; return { k: 'imp', a: un(), b: { k: 'bot' } };
      case 'box': case 'dia': {
        p.k++;
        if (p.is('_')) { const x = p.subAddr(); return { k: tk.t === 'box' ? 'boxX' : 'diaX', x, b: un() }; }
        return { k: tk.t, b: un() };
      }
      case 'opn': {
        p.k++;
        if (!p.is('_')) throw new ParseError('◇⁰ takes a possible content: <>0_{o{1}} φ');
        const y = p.subAddr();
        return { k: 'opn', y, b: un() };
      }
      case 'nu': { p.k++; const m = p.ref(); return { k: 'nu', m, b: un() }; }
      case 'at': { p.k++; const t = p.ref(); return { k: 'goto', t, b: un() }; }
      case 'top': p.k++; return { k: 'top' };
      case 'bot': p.k++; return { k: 'bot' };
      case 'id': case '<': return atomic();
      case '(': {
        // A parenthesised formula, or a term on the left of `=` (`(s) = t`, `() = ()`).
        const save = p.k;
        p.k++;
        let err: unknown = null;
        try {
          const f = imp();
          p.eat(')');
          if (!p.is('=')) return f;
        } catch (e) { err = e; }
        p.k = save;
        try {
          return atomic();
        } catch (e) {
          throw err ?? e;
        }
      }
    }
    throw new ParseError('unexpected symbol');
  };
  const f = imp();
  if (!p.done()) throw new ParseError('unexpected text after the formula');
  return f;
}

/** A place inside a formula: a free node, or the binder at depth `lvl` (counted from outside). */
type Place = { free: number } | { lvl: number };
const toRef = (p: Place, depth: number): WRef => ('free' in p ? { free: p.free } : { bnd: depth - 1 - p.lvl });
const toPlace = (r: WRef, depth: number): Place => ('free' in r ? { free: r.free } : { lvl: depth - 1 - r.bnd });

const ROUTE = /^(.+)_([0-9]+)$/;

/** A typed term resolved: bound names (innermost first in `names`), constants, free variables.
 *  A name `y_1` that no quantifier binds is `y`'s value at 1 (names cannot contain `_`). */
function resolveTerm(t: STerm, names: string[], sig: Signature): Term {
  const go = (u: STerm) => resolveTerm(u, names, sig);
  switch (t.k) {
    case 'unit': return { k: 'unit' };
    case 'pair': return { k: 'pair', a: go(t.a), b: go(t.b) };
    case 'atm': return { k: 'atm', t: t.t, b: go(t.b) };
    case 'nutm': return { k: 'nutm', b: go(t.b) };
    case 'box': return { k: 'nutm', b: { k: 'atm', t: { bnd: 0 }, b: go(t.b) } };
    case 'diatm': return { k: 'diatm', x: addrOf(t.x, names, sig, '◇_'), b: go(t.b) };
    case 'name': break;
  }
  if (t.args) return { k: 'func', f: t.name, args: t.args.map(go) };
  let name = t.name, steps = t.steps;
  const m = ROUTE.exec(name);
  if (m && !names.includes(name)) {
    name = m[1];
    steps = [{ k: 'route', ws: [{ free: +m[2] }] }, ...steps];
  }
  const flat: Step[] = steps.flatMap((st): Step[] => (st.k === 'route'
    ? st.ws.flatMap((w): Step[] => [{ k: 'app', w }, { k: 'at', w }]) : [st]));
  const i = names.indexOf(name);
  let root: Root;
  if (i >= 0) root = { bnd: i };
  else if (sig.funcs.some((s) => s.name === name)) {
    if (flat.length) throw new ParseError(`${name} is a constant: it has no steps`);
    return { k: 'func', f: name, args: [] };
  } else root = { free: name };
  return { k: 'var', v: { root, steps: flat } };
}

/** A typed address (a subscript): a variable with steps, not a constant or an application. */
function addrOf(t: STerm, names: string[], sig: Signature, what: string): Addr {
  const r = resolveTerm(t, names, sig);
  if (r.k !== 'var') throw new ParseError(`${what} takes an address (a variable with steps), not a ${r.k === 'func' ? 'function symbol' : 'term'}`);
  return r.v;
}

/** A reference put under one more world binder. */
const shiftAddr = (a: Addr): Addr => mapAddrRefs(a, (r) => ('bnd' in r ? { bnd: r.bnd + 1 } : r));

/** What `≡` needs to type its sides: the declared variables, and the quantifiers' types (innermost
 *  first) with the world depth each was bound at. */
interface TyInfo { vars?: VarRegistry; binders: { ty: Ty; depth: number }[] }

function expand(f: Surface, depth: number, focus: Place, names: string[], sig: Signature, ti: TyInfo): WFF {
  const bound = (r: WRef) => {
    if ('bnd' in r && r.bnd >= depth) throw new ParseError(`▢${r.bnd} has no ν binding it`);
  };
  const go = (g: Surface, d: number, at: Place) => expand(g, d, at, names, sig, ti);
  switch (f.k) {
    case 'atom': return { k: 'atom', r: f.r, args: f.args.map((t) => resolveTerm(t, names, sig)) };
    case 'eq': return { k: 'eq', a: resolveTerm(f.a, names, sig), b: resolveTerm(f.b, names, sig) };
    case 'all': case 'ex':
      return { k: f.k, ty: f.ty,
        b: expand(f.b, depth, focus, [f.x, ...names], sig, { ...ti, binders: [{ ty: f.ty, depth }, ...ti.binders] }) };
    case 'eqh': {
      // s ≡ t: Lean's WFF.eqH at the sides' type, read at the focus (plan §11.3)
      const a = resolveTerm(f.a, names, sig), b = resolveTerm(f.b, names, sig);
      // Bound variables are typed by their quantifiers; free ones need the declared types.
      const cx = { vars: ti.vars ?? {}, binders: ti.binders };
      let Ta: Ty, Tb: Ty;
      try {
        Ta = termTy(a, depth, cx);
        Tb = termTy(b, depth, cx);
      } catch (e) {
        if (!ti.vars) throw new ParseError('≡ needs the variables\' types (type it where a line is built)');
        throw new ParseError(`≡: ${(e as Error).message}`);
      }
      if (!deepEqual(Ta, Tb)) {
        throw new ParseError(`≡ needs two objects of one type, not ${printTyText(Ta)} and ${printTyText(Tb)}`);
      }
      try {
        return eqH(Ta, a, b, toRef(focus, depth));
      } catch (e) {
        throw new ParseError(`≡: ${(e as Error).message}`);
      }
    }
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
    case 'opn': {
      const y = addrOf(f.y, names, sig, '◇⁰');
      mapAddrRefs(y, (r) => { bound(r); return r; });
      if (y.steps[y.steps.length - 1]?.k !== 'dia') throw new ParseError('◇⁰ takes a possible content, o{1}');
      return { k: 'opn', y, b: go(f.b, depth, focus) };
    }
    case 'diaX': case 'boxX': {
      // ◇_x φ := ¬□¬◇⁰_{x⦃▢0⦄} φ;  □_x φ := ¬◇_x¬φ  (Lean `WFF.diaX`, `boxX`)
      const x = addrOf(f.x, names, sig, f.k === 'diaX' ? '◇_' : '□_');
      mapAddrRefs(x, (r) => { bound(r); return r; });
      const y: Addr = { root: x.root, steps: [...shiftAddr(x).steps, { k: 'dia', w: { bnd: 0 } }] };
      const body = go(f.b, depth + 1, { lvl: depth });
      const opn: WFF = { k: 'opn', y, b: f.k === 'diaX' ? body : neg(body) };
      const dia: WFF = neg({ k: 'nu', m: toRef(focus, depth), b: { k: 'goto', t: { bnd: 0 }, b: neg(opn) } });
      return f.k === 'diaX' ? dia : neg(dia);
    }
  }
}

/** A formula typed at node `focus`; `sig` tells constants from free variables, `vars` gives the
 *  declared variables' types (needed for `≡`). */
export function parseAt(text: string, focus: number, sig: Signature = emptySignature(), vars?: VarRegistry): WFF {
  if (!text || !text.trim()) throw new ParseError('type a formula');
  return expand(parseSurface(text), 0, { free: focus }, [], sig, { vars, binders: [] });
}

/** A term typed on its own (a term line's, or a rule's parameter). */
export function parseTerm(text: string, sig: Signature = emptySignature()): Term {
  if (!text || !text.trim()) throw new ParseError('type a term');
  const p = new P(text);
  const t = p.term();
  if (!p.done()) throw new ParseError('unexpected text after the term');
  return resolveTerm(t, [], sig);
}

/** A type typed on its own (a variable's declaration). */
export function parseTy(text: string): Ty {
  if (!text || !text.trim()) throw new ParseError('type a type');
  const p = new P(text);
  const t = p.ty();
  if (!p.done()) throw new ParseError('unexpected text after the type');
  return t;
}
