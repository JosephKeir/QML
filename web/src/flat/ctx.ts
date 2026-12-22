/**
 * Flat contexts (plan §13), as Lean's V12 builds them: from the empty context by declaring free
 * variables (`Ctx.insert`) and entering views (`Ctx.boxIn`, `Ctx.diaIn x`).  A line's context is
 * that construction, a list of entries read left to right, so the export writes it as the same
 * Lean expression and two premises share a context exactly when their lists agree.
 *
 * What a context shows is its *map*: the paths it declares, with their types (Lean: the `Ctx`
 * function's domain).  Components of pairs are reached by projection (`ref`).  Inside `□` the
 * map is the necessary objects' contents `u□ : A` for each reachable `u : □A`; inside `◇_x`,
 * those and `x◇ : X` for `x : ◇X`.
 *
 * In maps (and only there) a bound root is named by its level, the number of quantifiers outside
 * its own, as Lean's slots are: `{ bnd: level }`.
 */
import {
  deepEqual, isProj, pathKey, tyStep, type FPath, type FRoot, type FTy,
} from './syntax';

export type FEntry =
  | { k: 'var'; x: string; ty: FTy }
  | { k: 'box' }
  | { k: 'dia'; x: FPath };
export type FCtx = FEntry[];

/** A map: declared paths and their types, in order. */
export type FMap = { path: FPath; ty: FTy }[];

export const sameCtx = (a: FCtx, b: FCtx): boolean => deepEqual(a, b);

/** The type at a path: projections from the parent, otherwise declared (Lean `Ctx.ref`). */
export function ref(M: FMap, p: FPath): FTy | null {
  const n = p.steps.length;
  if (n && isProj(p.steps[n - 1])) {
    const t = ref(M, { root: p.root, steps: p.steps.slice(0, -1) });
    return t ? tyStep(t, p.steps[n - 1]) : null;
  }
  const k = pathKey(p);
  return M.find((e) => pathKey(e.path) === k)?.ty ?? null;
}

/** Every reachable path: the declared ones and their components. */
export function reach(M: FMap): { path: FPath; ty: FTy }[] {
  const out: { path: FPath; ty: FTy }[] = [];
  const go = (path: FPath, ty: FTy) => {
    out.push({ path, ty });
    if (ty.k === 'prod') {
      go({ root: path.root, steps: [...path.steps, 'fst'] }, ty.a);
      go({ root: path.root, steps: [...path.steps, 'snd'] }, ty.b);
    }
  };
  M.forEach((e) => go(e.path, e.ty));
  return out;
}

/** Inside `□` (Lean `Ctx.boxIn`). */
export const boxIn = (M: FMap): FMap =>
  reach(M).flatMap(({ path, ty }) => (ty.k === 'box'
    ? [{ path: { root: path.root, steps: [...path.steps, 'box' as const] }, ty: ty.a }] : []));

/** Inside `◇_x` (Lean `Ctx.diaIn`): `□`'s view and `x◇`. */
export function diaIn(M: FMap, x: FPath): FMap {
  const t = ref(M, x);
  const own = t?.k === 'dia' ? [{ path: { root: x.root, steps: [...x.steps, 'dia' as const] }, ty: t.a }] : [];
  return [...boxIn(M), ...own];
}

/** Declare a root (Lean `Ctx.insert`). */
export const insert = (M: FMap, r: FRoot, ty: FTy): FMap =>
  [...M.filter((e) => !(deepEqual(e.path.root, r) && e.path.steps.length === 0)), { path: { root: r, steps: [] }, ty }];

/** No declared path has this root (Lean `Ctx.RootFresh`). */
export const rootFresh = (M: FMap, r: FRoot): boolean => !M.some((e) => deepEqual(e.path.root, r));

export class CtxError extends Error {}

/** A context's map, checking each entry as it is added: a declared variable is fresh there, a
 *  `◇_x` view's `x` a possible object there. */
export function mapOf(C: FCtx): FMap {
  let M: FMap = [];
  C.forEach((e) => {
    if (e.k === 'var') {
      if (!rootFresh(M, { free: e.x })) throw new CtxError(`${e.x} is declared twice`);
      M = insert(M, { free: e.x }, e.ty);
    } else if (e.k === 'box') M = boxIn(M);
    else {
      if (ref(M, e.x)?.k !== 'dia') throw new CtxError('a ◇ view needs a possible object');
      M = diaIn(M, e.x);
    }
  });
  return M;
}

export function ctxProblem(C: FCtx): string {
  try {
    mapOf(C);
    return '';
  } catch (e) {
    if (e instanceof CtxError) return e.message;
    throw e;
  }
}

/** The variables declared at the context's top level (after its last view): those `∀I`, `∃E` and
 *  pair elimination may bind, the last first. */
export function topVars(C: FCtx): { x: string; ty: FTy }[] {
  const out: { x: string; ty: FTy }[] = [];
  for (let i = C.length - 1; i >= 0; i--) {
    const e = C[i];
    if (e.k !== 'var') break;
    out.push({ x: e.x, ty: e.ty });
  }
  return out;
}

/** How many views the context has entered. */
export const depthOf = (C: FCtx): number => C.filter((e) => e.k !== 'var').length;
