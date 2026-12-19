/**
 * The strong laws' formulas (stage 4b, plan §11.3): Lean's `LawInst` (`QML_v14_Proof`), one per
 * row of the system panel (`onto`/`inj`, half `box`/`dia`, kind).  An `onto` row is an axiom (premise
 * `⊤`, here `null`); an `inj` row has a premise.  Formulas are built at the focus `f` (a free node),
 * with `≡` computed as Lean's `WFF.eqH` (`eqh.ts`) and objects η-expanded (`Term.eta`).
 *
 * * K, T, B (value pairs `f → t`, Lean `ArrowK`): `onto box` (comprehension at K)
 *   `∀n:B[t] ∃o:ν.B o.app t ≡ n` (`WFF.ontoBox`); `onto dia` (naming at K)
 *   `∀n:@t A[t] ∃o:◇A @t ◇⁰_{o⦃t⦄} (o⦃t⦄ ≡ n@t)` (`ontoDia`); `inj box`: from `≡`'s `ν`-body at `t`,
 *   `x ≡ y` for `x y : ν.B` (`LawInst.box`); `inj dia`: from `@t ◇⁰_{x⦃t⦄} ◇⁰_{y⦃t⦄} (≡)`, `x ≡ y`.
 * * D (`ser`): the same at some successor, `¬ν_f ¬φ` with `φ` at `ν`'s branch (`WFF.serD`); the inj
 *   rows as axioms (`injBox`, `injDia`).
 * * 4 (`comp`, lift pair `f → t`), 5 (`eucl`, `t → f`): `inj`: from `ν_t` over `≡`'s body, `x ≡ y`
 *   (`liftB`, `liftD`); `onto` 4: every `□A`/`◇A` object at `t` is the lift of one here
 *   (`ontoLiftB`, `ontoLiftD`); `onto` 5: every one here is the lift of one at `s`
 *   (`ontoLiftBE`, `ontoLiftDE`).
 */
import { eqH, etaTerm, shiftTy } from './eqh';
import { deepEqual, mapTyRefs, neg, openAt, openTy, type Addr, type Step, type Term, type Ty, type WFF, type WRef } from './syntax';
import type { Half, Kind, Law } from './system';

export class LawError extends Error {}

const B0: WRef = { bnd: 0 };
const TOP: WFF = { k: 'top' };
/** The quantifiers' variables in a law's body: `o` the inner (`∃`, or the second `∀`), `n` the outer. */
const O: Addr = { root: { bnd: 0 }, steps: [] };
const N: Addr = { root: { bnd: 1 }, steps: [] };
const st = (a: Addr, ...s: Step[]): Addr => ({ root: a.root, steps: [...a.steps, ...s] });
const app = (w: WRef): Step => ({ k: 'app', w });
const at = (w: WRef): Step => ({ k: 'at', w });
const dia = (w: WRef): Step => ({ k: 'dia', w });

/** Whether a type mentions no binder outside itself (the laws' types are typed at the focus). */
function closedTy(T: Ty): boolean {
  let ok = true;
  mapTyRefs(T, (r, d) => { if ('bnd' in r && r.bnd >= d) ok = false; return r; });
  return ok;
}

/** `◇⁰_{o'} ⊤ ∨ ◇⁰_{n'} ⊤ → ◇⁰_{o'} ◇⁰_{n'} (o' ≡ n')`, the contents at `A[w]`, read at `w`. */
function presence(A: Ty, o: Addr, n: Addr, w: WRef): WFF {
  const either: WFF = { k: 'or', a: { k: 'opn', y: o, b: TOP }, b: { k: 'opn', y: n, b: TOP } };
  const Aw = openTy(A, w);
  return { k: 'imp', a: either, b: { k: 'opn', y: o, b: { k: 'opn', y: n, b: eqH(Aw, etaTerm(Aw, o), etaTerm(Aw, n), w) } } };
}

/** `∀n:B[t] ∃o:ν.B o.app t ≡ n` at `focus`, `t` one move on (Lean `WFF.ontoBox`). */
function ontoBox(focus: WRef, t: WRef, B: Ty): WFF {
  const Bt = openTy(B, t);
  return { k: 'all', ty: Bt, b: { k: 'ex', ty: { k: 'nu', b: B },
    b: eqH(Bt, etaTerm(Bt, st(O, app(t))), etaTerm(Bt, N), focus) } };
}

/** `∀n:@t A[t] ∃o:◇A @t ◇⁰_{o⦃t⦄} (o⦃t⦄ ≡ n@t)` (Lean `WFF.ontoDia`). */
function ontoDia(t: WRef, A: Ty): WFF {
  const At = openTy(A, t), c = st(O, dia(t));
  return { k: 'all', ty: { k: 'at', w: t, a: At }, b: { k: 'ex', ty: { k: 'dia', a: A },
    b: { k: 'goto', t, b: { k: 'opn', y: c, b: eqH(At, etaTerm(At, c), etaTerm(At, st(N, at(t))), t) } } } };
}

/** `∀n m:ν.B (o.app t ≡ n.app t → o ≡ n)` (Lean `WFF.injBox`, D's row). */
function injBox(focus: WRef, t: WRef, B: Ty): WFF {
  const Bt = openTy(B, t), T: Ty = { k: 'nu', b: B };
  return { k: 'all', ty: T, b: { k: 'all', ty: T, b: { k: 'imp',
    a: eqH(Bt, etaTerm(Bt, st(O, app(t))), etaTerm(Bt, st(N, app(t))), focus),
    b: eqH(T, etaTerm(T, O), etaTerm(T, N), focus) } } };
}

/** `∀n m:◇A (@t ◇⁰_{o⦃t⦄} ◇⁰_{n⦃t⦄} (o⦃t⦄ ≡ n⦃t⦄) → o ≡ n)` (Lean `WFF.injDia`, D's row). */
function injDia(focus: WRef, t: WRef, A: Ty): WFF {
  const At = openTy(A, t), T: Ty = { k: 'dia', a: A }, co = st(O, dia(t)), cn = st(N, dia(t));
  return { k: 'all', ty: T, b: { k: 'all', ty: T, b: { k: 'imp',
    a: { k: 'goto', t, b: { k: 'opn', y: co, b: { k: 'opn', y: cn, b: eqH(At, etaTerm(At, co), etaTerm(At, cn), t) } } },
    b: eqH(T, etaTerm(T, O), etaTerm(T, N), focus) } } };
}

/** At some successor: `¬ν_f ¬φ` (Lean `WFF.serD`). */
const serD = (focus: number, phi: WFF): WFF => neg({ k: 'nu', m: { free: focus }, b: neg(phi) });

/** A row's instance: what a line of rule `law` needs. */
export interface LawArgs {
  /** The focus. */
  focus: number;
  /** The pair's other node: `t` (`f → t`, or the lift pair's second place), `s` for 5's onto rows;
   *  none for D. */
  other?: number;
  /** The objects' type: `ν.B` for `box` rows (`□A` for 4 and 5's onto rows), `◇A` for `dia` rows. */
  ty: Ty;
  /** `inj` rows outside D: the two objects. */
  x?: Term;
  y?: Term;
}

/** ⭐**A row's instance**: its premise (`null`: an axiom) and conclusion, built at the focus. */
export function lawInstance(law: Law, half: Half, kind: Kind, a: LawArgs): { pre: WFF | null; post: WFF } {
  const T = a.ty, f: WRef = { free: a.focus };
  if (!closedTy(T)) throw new LawError('the type mentions a binder outside it');
  if (half === 'box' ? T.k !== 'nu' : T.k !== 'dia') {
    throw new LawError(half === 'box' ? 'a box row is about necessary objects: a type ν.B (or □A)'
      : 'a dia row is about possible objects: a type ◇A');
  }
  const body = T.k === 'nu' ? T.b : (T as { a: Ty }).a;
  if (kind === 'ser') {
    // D's rows at ν's new branch, under ¬ν_f¬ (Lean ontoBoxD, ontoDiaD, injBoxD, injDiaD).
    const T1 = shiftTy(T), b1 = T1.k === 'nu' ? T1.b : (T1 as { a: Ty }).a, f1: WRef = { free: a.focus };
    const phi = law === 'onto' ? (half === 'box' ? ontoBox(f1, B0, b1) : ontoDia(B0, b1))
      : (half === 'box' ? injBox(f1, B0, b1) : injDia(f1, B0, b1));
    return { pre: null, post: serD(a.focus, phi) };
  }
  if (a.other === undefined) throw new LawError('the row needs the pair\'s other node');
  const t: WRef = { free: a.other };
  const lift = kind === 'comp' || kind === 'eucl';
  if (law === 'inj') {
    if (!a.x || !a.y) throw new LawError('an injectivity row needs the two objects');
    const post = eqH(T, a.x, a.y, f);
    // ≡'s ν-body: ν_f φ (box), or ν_f @▢0 (either → both ≡) (dia).
    if (post.k !== 'nu') throw new LawError('internal: ≡ at a ν or ◇ type is a ν');
    if (lift) return { pre: { k: 'nu', m: t, b: post.b }, post };
    if (half === 'box') return { pre: openAt(post.b, a.other), post };
    const g = post.b as { k: 'goto'; b: { k: 'imp'; b: WFF } };
    return { pre: openAt({ k: 'goto', t: B0, b: g.b.b }, a.other), post };
  }
  if (!lift) return { pre: null, post: half === 'box' ? ontoBox(f, t, body) : ontoDia(t, body) };
  // The lift onto rows: □A and ◇A objects one move on (4), or here (5).
  if (half === 'box' && !(body.k === 'at' && deepEqual(body.w, B0))) {
    throw new LawError('the lift rows are about □A, ν.@▢0 A');
  }
  const A = half === 'box' ? (body as { a: Ty }).a : body;
  const nuB = (m: WRef, g: WFF): WFF => ({ k: 'nu', m, b: { k: 'goto', t: B0, b: g } });
  if (kind === 'comp') {
    // ∀n:@t □A ∃o:□A ν_t @▢0 (o_▢0 ≡ (n@t)_▢0), or the ◇A form (Lean ontoLiftB, ontoLiftD).
    const ty: Ty = { k: 'at', w: t, a: T };
    const o = half === 'box' ? st(O, app(B0), at(B0)) : st(O, dia(B0));
    const n = half === 'box' ? st(N, at(t), app(B0), at(B0)) : st(N, at(t), dia(B0));
    const A0 = openTy(A, B0);
    const g = half === 'box' ? eqH(A0, etaTerm(A0, o), etaTerm(A0, n), B0) : presence(A, o, n, B0);
    return { pre: null, post: { k: 'all', ty, b: { k: 'ex', ty: T, b: nuB(t, g) } } };
  }
  // ∀n:□A ∃o:@s □A ν_f @▢0 ((o@s)_▢0 ≡ n_▢0), or the ◇A form (Lean ontoLiftBE, ontoLiftDE).
  const ty: Ty = { k: 'at', w: t, a: T };
  const o = half === 'box' ? st(O, at(t), app(B0), at(B0)) : st(O, at(t), dia(B0));
  const n = half === 'box' ? st(N, app(B0), at(B0)) : st(N, dia(B0));
  const A0 = openTy(A, B0);
  const g = half === 'box' ? eqH(A0, etaTerm(A0, o), etaTerm(A0, n), B0) : presence(A, o, n, B0);
  return { pre: null, post: { k: 'all', ty: T, b: { k: 'ex', ty, b: nuB(f, g) } } };
}
