/**
 * The display notation, kept apart from the logic.  `□`/`◇` are recognised at the focus
 * (`ν_f @▢0 φ` and `¬□¬φ`); with `abbrev` off everything is shown with `ν` and `@`.  Output is HTML
 * (bound branches boxed) or plain text.
 *
 * Variables (plan §9.3): a quantifier binds `xₖ`, `k` its nesting depth in the formula (Lean's slot
 * number plus one); free variables are shown by name.  In HTML they carry the classes `fv` and `bv`,
 * for their two colours.
 *
 * Stage 3 (plan §10): types `ι` (base), `𝟙`, `A × B`, `ν.B`, `@t A`, and `□A` for `ν.@▢0 A`.  Terms
 * `()`, `⟨s, t⟩`, `@t u`, `ν. u`, and `□u` for `ν. @▢0 u`.  Addresses show their steps raw, `y[1]`,
 * `y@1`, `y.1`, `y.2`, or, with abbreviations on, a necessary object's value `y[w]@w` as `y_w`
 * (several in a row: `y_{1,▢0}`, the write-up's route notation).
 *
 * Stage 4a (plan §11.2): `◇A`; a possible content `o⦃t⦄`; `◇⁰_{o⦃t⦄} φ`; `◇_x φ` for
 * `¬□¬◇⁰_{x⦃▢0⦄} φ` and `□_x φ` for `¬◇_x¬φ` (Lean `WFF.diaX`, `boxX`), read at the focus as `□`
 * and `◇` are; `diatm x u` as `◇_x u`.  In plain text a subscript that is more than a name is put in
 * braces, as it is typed: `◇⁰_{o⦃1⦄}`, `◇_{p.1}`.
 *
 * Stage 4b (plan §11.3): `s ≡ t` for `≡`'s unfolding at a type other than ι of two addresses
 * (`showEqH`), read at the focus like `□`.
 */
import { isNeg, mapAddrRefs, type Addr, type Term, type Ty, type WFF, type WRef } from '../core/syntax';
import { showEqH } from '../core/eqh';
import { nodeName } from '../core/wf';

export interface PrintOpts { abbrev: boolean; html: boolean }

type Place = { free: number } | { lvl: number };
const toPlace = (r: WRef, depth: number): Place => ('free' in r ? { free: r.free } : { lvl: depth - 1 - r.bnd });
const toRef = (p: Place, depth: number): WRef => ('free' in p ? { free: p.free } : { bnd: depth - 1 - p.lvl });
const samePlace = (x: Place, y: Place) => ('free' in x ? 'free' in y && y.free === x.free : 'lvl' in y && y.lvl === x.lvl);

const esc = (s: string) => s.replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]!);

function isBoxAt(f: WFF, depth: number, focus: Place): f is { k: 'nu'; m: WRef; b: { k: 'goto'; t: WRef; b: WFF } } {
  return f.k === 'nu' && samePlace(toPlace(f.m, depth), focus) && f.b.k === 'goto' && 'bnd' in f.b.t &&
    f.b.t.bnd === 0;
}

const SUBS = '₀₁₂₃₄₅₆₇₈₉';
const subDigits = (n: number) => String(n).split('').map((d) => SUBS[+d]).join('');

/** The name a quantifier at nesting depth `qd` (0 outermost) binds. */
const boundName = (qd: number, html: boolean) =>
  html ? `<span class="bv">x<sub>${qd + 1}</sub></span>` : `x${subDigits(qd + 1)}`;

const refOf = (r: WRef, o: PrintOpts) => ('free' in r ? nodeName(r.free)
  : o.html ? `<span class="bi">${r.bnd}</span>` : `▢${r.bnd}`);

/** A type, with its precedence: 3 atoms, 2 prefix, 1 ×. */
function tyPrec(ty: Ty, o: PrintOpts): [string, number] {
  const pre = (op: string, a: Ty): [string, number] => {
    const [x, p] = tyPrec(a, o);
    return [op + (p < 2 ? `(${x})` : x), 2];
  };
  switch (ty.k) {
    case 'base': return ['ι', 3];
    case 'unit': return ['𝟙', 3];
    case 'prod': {
      const [x, px] = tyPrec(ty.a, o), [y, py] = tyPrec(ty.b, o);
      return [`${px <= 1 ? `(${x})` : x} × ${py < 1 ? `(${y})` : y}`, 1];
    }
    case 'nu':
      if (o.abbrev && ty.b.k === 'at' && 'bnd' in ty.b.w && ty.b.w.bnd === 0) return pre('□', ty.b.a);
      return pre('ν.', ty.b);
    case 'at': return pre(`@${refOf(ty.w, o)} `, ty.a);
    case 'dia': return pre('◇', ty.a);
  }
}

export const printTy = (ty: Ty, o: PrintOpts): string => tyPrec(ty, o)[0];
export const printTyText = (ty: Ty, abbrev = true): string => printTy(ty, { abbrev, html: false });

/** An address, read under `qd` quantifiers. */
export function printAddr(a: Addr, o: PrintOpts, qd = 0): string {
  const r = a.root;
  let s = 'free' in r ? (o.html ? `<span class="fv">${esc(r.free)}</span>` : r.free)
    : r.bnd < qd ? boundName(qd - 1 - r.bnd, o.html) : `‹unbound ${r.bnd}›`;
  const st = a.steps;
  for (let i = 0; i < st.length;) {
    const x = st[i], y = st[i + 1];
    if (o.abbrev && x.k === 'app' && y?.k === 'at' && JSON.stringify(x.w) === JSON.stringify(y.w)) {
      const route: string[] = [];
      while (st[i]?.k === 'app' && st[i + 1]?.k === 'at' &&
        JSON.stringify((st[i] as { w: WRef }).w) === JSON.stringify((st[i + 1] as { w: WRef }).w)) {
        route.push(refOf((st[i] as { w: WRef }).w, o));
        i += 2;
      }
      const plain = route.length === 1 && /^[0-9]+$/.test(route[0]);
      s += o.html ? `<sub>${route.join(',')}</sub>` : plain ? `_${route[0]}` : `_{${route.join(',')}}`;
      continue;
    }
    switch (x.k) {
      case 'fst': s += '.1'; break;
      case 'snd': s += '.2'; break;
      case 'app': s += `[${refOf(x.w, o)}]`; break;
      case 'at': s += `@${refOf(x.w, o)}`; break;
      case 'dia': s += `⦃${refOf(x.w, o)}⦄`; break;
    }
    i++;
  }
  return s;
}

/** A term, read under `qd` quantifiers. */
export function printTerm(t: Term, o: PrintOpts, qd = 0): string {
  switch (t.k) {
    case 'var': return printAddr(t.v, o, qd);
    case 'func': {
      const f = o.html ? esc(t.f) : t.f;
      return t.args.length ? `${f}(${t.args.map((a) => printTerm(a, o, qd)).join(', ')})` : f;
    }
    case 'unit': return '()';
    case 'pair': return `⟨${printTerm(t.a, o, qd)}, ${printTerm(t.b, o, qd)}⟩`;
    case 'atm': return `@${refOf(t.t, o)} ${printTerm(t.b, o, qd)}`;
    case 'nutm':
      if (o.abbrev && t.b.k === 'atm' && 'bnd' in t.b.t && t.b.t.bnd === 0) return `□${printTerm(t.b.b, o, qd)}`;
      return `ν. ${printTerm(t.b, o, qd)}`;
    case 'diatm': return `◇${subscript(printAddr(t.x, o, qd), t.x, o)} ${printTerm(t.b, o, qd)}`;
  }
}

/** An address as a subscript: in HTML a `<sub>`; in text `_x`, or `_{…}` if it is more than a name. */
function subscript(text: string, a: Addr, o: PrintOpts, brace = false): string {
  if (o.html) return `<sub>${text}</sub>`;
  return brace || a.steps.length ? `_{${text}}` : `_${text}`;
}

/** `◇⁰_{x⦃▢0⦄} φ` with `x` from outside the `ν` (it does not mention `▢0`): `x`, read outside. */
function heldOfOpn(g: WFF): Addr | null {
  if (g.k !== 'opn') return null;
  const st = g.y.steps, last = st[st.length - 1];
  if (last?.k !== 'dia' || !('bnd' in last.w) || last.w.bnd !== 0) return null;
  const x: Addr = { root: g.y.root, steps: st.slice(0, -1) };
  let inner = false;
  const out = mapAddrRefs(x, (r) => {
    if (!('bnd' in r)) return r;
    if (r.bnd === 0) inner = true;
    return { bnd: r.bnd - 1 };
  });
  return inner ? null : out;
}

export function print(f: WFF, focus: number, o: PrintOpts): string {
  return printOpen(f, focus, o).text;
}

/** The same, and whether the text ends in a quantifier's scope (`∀x, φ`), so that it is bracketed
 *  in a list where something follows it (a context row's hypotheses). */
export function printOpen(f: WFF, focus: number, o: PrintOpts): { text: string; open: boolean } {
  const ref = (r: WRef) => refOf(r, o);
  const sub = (s: string) => (o.html ? `<sub>${s}</sub>` : `_${s}`);
  let qd = 0; // quantifiers around the part being printed
  // -> [text, precedence, open]: 5 atoms, 4 prefix, 3 ∧, 2 ∨, 1 →, 0 a quantifier, `∀x, φ`, whose
  // scope runs as far right as it can.  `open`: the text ends in such a scope, so it is bracketed
  // when anything follows it.
  const go = (g: WFF, depth: number, at: Place): [string, number, boolean?] => {
    const pre = (op: string, h: WFF, d: number, a: Place): [string, number, boolean?] => {
      const [x, p, open] = go(h, d, a);
      if (open) return [op + x, 4, true];
      return [op + (p < 4 ? `(${x})` : x), 4];
    };
    /** `◇_x φ` or `□_x φ`, `φ` read in the `ν`'s body. */
    const held = (op: string, x: Addr, body: WFF): [string, number, boolean?] =>
      pre(`${op}${subscript(printAddr(x, o, qd), x, o)} `, body, depth + 1, { lvl: depth });
    const bin = (op: string, prec: number, a: WFF, b: WFF, right: boolean): [string, number, boolean?] => {
      const [x, px, xo] = go(a, depth, at), [y, py, yo] = go(b, depth, at);
      // → nested on the right: bracketed too; an open scope on the left always, on the right never
      const lp = xo || (right ? px <= prec : px < prec), rp = !yo && py <= prec;
      return [`${lp ? `(${x})` : x} ${op} ${rp ? `(${y})` : y}`, prec, !rp && yo];
    };
    if (o.abbrev) {
      // s ≡ t: ≡'s unfolding at a type other than ι, of two addresses (core/eqh.ts showEqH)
      const e = showEqH(g, toRef(at, depth));
      if (e) return [`${printAddr(e.s, o, qd)} ≡ ${printAddr(e.t, o, qd)}`, 3.5];
    }
    switch (g.k) {
      case 'atom': {
        const r = o.html ? `<i>${esc(g.r)}</i>` : g.r;
        return [g.args.length ? `${r}(${g.args.map((t) => printTerm(t, o, qd)).join(', ')})` : r, 5];
      }
      case 'eq': return [`${printTerm(g.a, o, qd)} = ${printTerm(g.b, o, qd)}`, 3.5];
      case 'all': case 'ex': {
        // `∀x:A, φ`: the comma ends the type, so only a product is bracketed (as it is typed).
        const ty = printTy(g.ty, o);
        const name = boundName(qd, o.html) + (g.ty.k === 'base' ? '' : `:${g.ty.k === 'prod' ? `(${ty})` : ty}`);
        qd++;
        const [x] = go(g.b, depth, at);
        qd--;
        return [`${g.k === 'all' ? '∀' : '∃'}${name}, ${x}`, 0, true];
      }
      case 'top': return ['⊤', 5];
      case 'bot': return ['⊥', 5];
      case 'and': return bin('∧', 3, g.a, g.b, false);
      case 'or': return bin('∨', 2, g.a, g.b, false);
      case 'imp':
        if (isNeg(g)) {
          const a = g.a;
          if (o.abbrev) {
            // □_x φ := ¬◇_x¬φ
            const dx = diaX(a, depth, at);
            if (dx && isNeg(dx.body)) return held('□', dx.x, dx.body.a);
            if (isBoxAt(a, depth, at) && isNeg(a.b.b)) {
              const x = heldOfOpn(a.b.b.a);
              if (x) return held('◇', x, (a.b.b.a as { b: WFF }).b);
              return pre('◇', a.b.b.a, depth + 1, { lvl: depth });
            }
          }
          return pre('¬', a, depth, at);
        }
        return bin('→', 1, g.a, g.b, true);
      case 'nu':
        if (o.abbrev && isBoxAt(g, depth, at)) return pre('□', g.b.b, depth + 1, { lvl: depth });
        return pre(`ν${sub(ref(g.m))} `, g.b, depth + 1, at);
      case 'goto': return pre(`@${ref(g.t)} `, g.b, depth, toPlace(g.t, depth));
      case 'opn': return pre(`◇⁰${subscript(printAddr(g.y, o, qd), g.y, o, true)} `, g.b, depth, at);
    }
  };
  /** `◇_x φ` (`¬□¬◇⁰_{x⦃▢0⦄} φ` at the focus): `x` and `φ`. */
  const diaX = (g: WFF, depth: number, at: Place): { x: Addr; body: WFF } | null => {
    if (!isNeg(g) || !isBoxAt(g.a, depth, at) || !isNeg(g.a.b.b)) return null;
    const x = heldOfOpn(g.a.b.b.a);
    return x ? { x, body: (g.a.b.b.a as { b: WFF }).b } : null;
  };
  const [text, , open] = go(f, 0, { free: focus });
  return { text, open: !!open };
}

export const printText = (f: WFF, focus: number, abbrev = true) => print(f, focus, { abbrev, html: false });
export const printHtml = (f: WFF, focus: number, abbrev = true) => print(f, focus, { abbrev, html: true });
/** Formulas in a list, `φ, ψ`: one whose quantifier scope runs to its end is bracketed when another
 *  follows it. */
export function printList(fs: { f: WFF; at: number }[], o: PrintOpts, wrap = (s: string) => s): string[] {
  return fs.map(({ f, at }, i) => {
    const { text, open } = printOpen(f, at, o);
    return wrap(open && i < fs.length - 1 ? `(${text})` : text);
  });
}
export { esc };
