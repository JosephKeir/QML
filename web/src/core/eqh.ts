/**
 * `≡`, the defined equality (stage 4b, plan §11.3): notation, computed as Lean's `WFF.eqH`
 * (`QML_v14_EqHDef`) is, by recursion on the type, reading each term through its introduction:
 * `=` at ι, `⊤` at `𝟙`, `∧` at `A × B`, `ν_f (≡ of the values)` at `ν.B`, `@t (≡)` at `@t A`, and at
 * `◇A`: `□((either present) → both present ∧ ≡ of the contents)`.  A variable of a type other than ι
 * is read through its η-expansion (Lean's terms are η-long: `Term.eta`).
 *
 * Also the inverse, for display: a formula that is exactly `≡`'s unfolding of two addresses at a
 * type other than ι is shown `s ≡ t` (`showEqH`); and a term typer for the parser (`termTy`), since
 * `s == t` needs the type.
 */
import {
  deepEqual, isBnd, mapAddrRefs, mapTermRefs, mapTyRefs, openTy, type Addr, type Step, type Term, type Ty,
  type WFF, type WRef,
} from './syntax';

/** A reference put under one more world binder. */
const up = (r: WRef, d: number): WRef => (isBnd(r) && r.bnd >= d ? { bnd: r.bnd + 1 } : r);
/** Out from under a binder: `null` if it refers to that binder. */
const down = (r: WRef, d: number): WRef | null =>
  (!isBnd(r) || r.bnd < d ? r : r.bnd === d ? null : { bnd: r.bnd - 1 });

export const shiftAddr = (a: Addr): Addr => mapAddrRefs(a, up);
export const shiftTerm = (t: Term): Term => mapTermRefs(t, up);
export const shiftTy = (ty: Ty, n = 1): Ty =>
  mapTyRefs(ty, (r, d) => (isBnd(r) && r.bnd >= d ? { bnd: r.bnd + n } : r));

/** An address out from under one binder, or `null` if it mentions that binder. */
function unshiftAddr(a: Addr): Addr | null {
  let ok = true;
  const out = mapAddrRefs(a, (r, d) => {
    const x = down(r, d);
    if (!x) { ok = false; return r; }
    return x;
  });
  return ok ? out : null;
}

const step = (a: Addr, st: Step): Addr => ({ root: a.root, steps: [...a.steps, st] });
const B0: WRef = { bnd: 0 };

export class EqHError extends Error {}

/**
 * ⭐**η-expansion** (Lean `Term.eta`): the address `a` of type `T` as an introduction form, all the
 * way down.  Under a term's own branch (`nutm`, `diatm`) the address is shifted and `▢0` is that
 * branch.
 */
export function etaTerm(T: Ty, a: Addr): Term {
  switch (T.k) {
    case 'base': return { k: 'var', v: a };
    case 'unit': return { k: 'unit' };
    case 'prod': return { k: 'pair', a: etaTerm(T.a, step(a, { k: 'fst' })), b: etaTerm(T.b, step(a, { k: 'snd' })) };
    case 'nu': return { k: 'nutm', b: etaTerm(T.b, step(shiftAddr(a), { k: 'app', w: B0 })) };
    case 'at': return { k: 'atm', t: T.w, b: etaTerm(T.a, step(a, { k: 'at', w: T.w })) };
    case 'dia': return { k: 'diatm', x: a, b: etaTerm(T.a, step(shiftAddr(a), { k: 'dia', w: B0 })) };
  }
}

/** A term read through its introduction: a variable η-expanded, anything else as it is. */
const intro = (T: Ty, t: Term): Term => (t.k === 'var' && T.k !== 'base' ? etaTerm(T, t.v) : t);

/**
 * ⭐**`≡`** (Lean `WFF.eqH`): `s ≡ t` at type `T`, read at the place `focus` (a reference at the
 * formula's depth).
 */
export function eqH(T: Ty, s: Term, t: Term, focus: WRef): WFF {
  const a = intro(T, s), b = intro(T, t);
  switch (T.k) {
    case 'base': return { k: 'eq', a, b };
    case 'unit': return { k: 'top' };
    case 'prod':
      if (a.k !== 'pair' || b.k !== 'pair') throw new EqHError('≡ at a product needs pairs');
      return { k: 'and', a: eqH(T.a, a.a, b.a, focus), b: eqH(T.b, a.b, b.b, focus) };
    case 'nu':
      if (a.k !== 'nutm' || b.k !== 'nutm') throw new EqHError('≡ at ν.B needs ν-terms');
      return { k: 'nu', m: focus, b: eqH(T.b, a.b, b.b, up(focus, 0)) };
    case 'at':
      if (a.k !== 'atm' || b.k !== 'atm' || !deepEqual(a.t, T.w) || !deepEqual(b.t, T.w))
        throw new EqHError(`≡ at @t A needs @t-terms`);
      return { k: 'goto', t: T.w, b: eqH(T.a, a.b, b.b, T.w) };
    case 'dia': {
      if (a.k !== 'diatm' || b.k !== 'diatm') throw new EqHError('≡ at ◇A needs possible objects');
      const ya = step(shiftAddr(a.x), { k: 'dia', w: B0 }), yb = step(shiftAddr(b.x), { k: 'dia', w: B0 });
      const either: WFF = { k: 'or', a: { k: 'opn', y: ya, b: { k: 'top' } }, b: { k: 'opn', y: yb, b: { k: 'top' } } };
      const both: WFF = { k: 'opn', y: ya, b: { k: 'opn', y: yb, b: eqH(T.a, a.b, b.b, B0) } };
      return { k: 'nu', m: focus, b: { k: 'goto', t: B0, b: { k: 'imp', a: either, b: both } } };
    }
  }
}

/** `≡`'s unfolding, read back: a type and two terms whose `≡` is `f`, or `null`. */
function readEqH(f: WFF, focus: WRef): { T: Ty; s: Term; t: Term } | null {
  switch (f.k) {
    case 'eq': return { T: { k: 'base' }, s: f.a, t: f.b };
    case 'top': return { T: { k: 'unit' }, s: { k: 'unit' }, t: { k: 'unit' } };
    case 'and': {
      const x = readEqH(f.a, focus), y = readEqH(f.b, focus);
      if (!x || !y) return null;
      return { T: { k: 'prod', a: x.T, b: y.T }, s: { k: 'pair', a: x.s, b: y.s }, t: { k: 'pair', a: x.t, b: y.t } };
    }
    case 'goto': {
      const x = readEqH(f.b, f.t);
      return x && { T: { k: 'at', w: f.t, a: x.T }, s: { k: 'atm', t: f.t, b: x.s }, t: { k: 'atm', t: f.t, b: x.t } };
    }
    case 'nu': {
      if (!deepEqual(f.m, focus)) return null;
      const g = f.b;
      // ◇A: □((◇⁰_{x⦃▢0⦄} ⊤ ∨ ◇⁰_{y⦃▢0⦄} ⊤) → ◇⁰_{x⦃▢0⦄} ◇⁰_{y⦃▢0⦄} (≡ of the contents))
      if (g.k === 'goto' && deepEqual(g.t, B0) && g.b.k === 'imp' && g.b.b.k === 'opn' && g.b.b.b.k === 'opn') {
        const ya = g.b.b.y, yb = g.b.b.b.y;
        const x = readEqH(g.b.b.b.b, B0);
        const ha = unshiftAddr({ root: ya.root, steps: ya.steps.slice(0, -1) });
        const hb = unshiftAddr({ root: yb.root, steps: yb.steps.slice(0, -1) });
        if (x && ha && hb) {
          return { T: { k: 'dia', a: x.T }, s: { k: 'diatm', x: ha, b: x.s }, t: { k: 'diatm', x: hb, b: x.t } };
        }
      }
      const x = readEqH(g, up(focus, 0));
      return x && { T: { k: 'nu', b: x.T }, s: { k: 'nutm', b: x.s }, t: { k: 'nutm', b: x.t } };
    }
    default: return null;
  }
}

/** The address whose η-expansion at `T` is `t`, or `null`. */
export function contract(T: Ty, t: Term): Addr | null {
  const strip = (a: Addr | null, k: Step['k']): Addr | null => {
    const last = a?.steps[a.steps.length - 1];
    return a && last?.k === k ? { root: a.root, steps: a.steps.slice(0, -1) } : null;
  };
  let a: Addr | null = null;
  switch (T.k) {
    case 'base': a = t.k === 'var' ? t.v : null; break;
    case 'unit': return null;
    case 'prod':
      if (t.k !== 'pair') return null;
      a = strip(contract(T.a, t.a), 'fst') ?? strip(contract(T.b, t.b), 'snd');
      break;
    case 'nu': {
      if (t.k !== 'nutm') return null;
      const inner = strip(contract(T.b, t.b), 'app');
      a = inner && unshiftAddr(inner);
      break;
    }
    case 'at': a = t.k === 'atm' ? strip(contract(T.a, t.b), 'at') : null; break;
    case 'dia': a = t.k === 'diatm' ? t.x : null; break;
  }
  return a && deepEqual(etaTerm(T, a), t) ? a : null;
}

/**
 * ⭐**`s ≡ t` for display**: when `f` (read at `focus`) is exactly `≡`'s unfolding at a type other
 * than ι of two addresses, those addresses.  (A formula like `a = b ∧ c = d` is also `≡` at a
 * product, of pairs; it is shown as typed.)
 */
export function showEqH(f: WFF, focus: WRef): { s: Addr; t: Addr } | null {
  if (f.k !== 'nu' && f.k !== 'and' && f.k !== 'goto') return null;
  const r = readEqH(f, focus);
  if (!r || r.T.k === 'base') return null;
  const s = contract(r.T, r.s), t = contract(r.T, r.t);
  if (!s || !t) return null;
  try {
    return deepEqual(eqH(r.T, r.s, r.t, focus), f) ? { s, t } : null;
  } catch {
    return null;
  }
}

/* ---------------------------------------------------------------- types of terms (for the parser) */

/** Where a term is typed: the declared variables' types, and the quantifiers' (innermost first),
 *  each with the world depth it was bound at. */
export interface TyCtx {
  vars: Record<string, { ty: Ty }>;
  binders: { ty: Ty; depth: number }[];
}

/** A term's type at world depth `depth`, by its formers (Lean `Term`'s typing, without checks of
 *  where things live: `wf` checks those). */
export function termTy(t: Term, depth: number, c: TyCtx): Ty {
  switch (t.k) {
    case 'func': return { k: 'base' };
    case 'unit': return { k: 'unit' };
    case 'pair': return { k: 'prod', a: termTy(t.a, depth, c), b: termTy(t.b, depth, c) };
    case 'atm': return { k: 'at', w: t.t, a: termTy(t.b, depth, c) };
    case 'nutm': return { k: 'nu', b: termTy(t.b, depth + 1, c) };
    case 'diatm': return { k: 'dia', a: termTy(t.b, depth + 1, c) };
    case 'var': return addrTy(t.v, depth, c);
  }
}

/** An address's type at world depth `depth`. */
export function addrTy(a: Addr, depth: number, c: TyCtx): Ty {
  const r = a.root;
  let T: Ty;
  if ('free' in r) {
    const v = c.vars[r.free];
    if (!v) throw new EqHError(`${r.free} is not a declared variable`);
    T = v.ty;
  } else {
    const b = c.binders[r.bnd];
    if (!b) throw new EqHError('a bound variable has no quantifier binding it');
    T = shiftTy(b.ty, depth - b.depth);
  }
  for (const st of a.steps) {
    switch (st.k) {
      case 'fst': case 'snd':
        if (T.k !== 'prod') throw new EqHError('.1 and .2 need a pair');
        T = st.k === 'fst' ? T.a : T.b;
        break;
      case 'app':
        if (T.k !== 'nu') throw new EqHError('[w] needs an object of a ν type');
        T = openTy(T.b, st.w);
        break;
      case 'at':
        if (T.k !== 'at' || !deepEqual(T.w, st.w)) throw new EqHError('@w needs an object of @w A');
        T = T.a;
        break;
      case 'dia':
        if (T.k !== 'dia') throw new EqHError('a content needs a possible object');
        T = openTy(T.a, st.w);
        break;
    }
  }
  return T;
}
