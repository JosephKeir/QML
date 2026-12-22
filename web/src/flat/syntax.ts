/**
 * Flat K (plan §13): the original language, `□` and `◇_x` primitive, mirroring Lean's V12
 * (`QML_v12_Symbols`, `QML_v12_Terms`, `QML_v12_WFF`).
 *
 * * Types (`VarType`): `ι`, `𝟙`, `A × B`, `□A`, `◇A`.
 * * Paths (`VarSymb`): a root and steps, innermost last.  `fst`/`snd` are components; `box` is a
 *   necessary object's content inside `□` (`c□`), `dia` a possible object's inside `◇_c` (`c◇`).
 * * Variables are locally nameless: a free one is its name, a bound one an index counting the
 *   quantifiers strictly between it and its binder (Lean: a slot named by depth; the export
 *   converts).
 * * Terms: paths (at any type here: the export η-expands those of other types than `ι`), function
 *   applications, `()`, pairs, `□t` (`t` built inside `□`, Lean `boxtm`), `◇_x t` (`diatm`).
 *   Formulas hold only terms of type `ι` (atoms and `=`); the others are rule parameters.
 * * Formulas: atoms, `=` at `ι`, `⊤`, `⊥`, `∧`, `∨`, `→`, `∀`/`∃` at a type, `□φ`, `◇_x φ`;
 *   `¬φ := φ → ⊥`, `□_x φ := ¬◇_x¬φ`.
 */
import { deepEqual } from '../core/syntax';

export { deepEqual };

export type FTy =
  | { k: 'base' }
  | { k: 'unit' }
  | { k: 'prod'; a: FTy; b: FTy }
  | { k: 'box'; a: FTy }
  | { k: 'dia'; a: FTy };

export type FRoot = { free: string } | { bnd: number };
export type FStep = 'fst' | 'snd' | 'box' | 'dia';
export interface FPath { root: FRoot; steps: FStep[] }

export type FTerm =
  | { k: 'var'; v: FPath }
  | { k: 'func'; f: string; args: FTerm[] }
  | { k: 'unit' }
  | { k: 'pair'; a: FTerm; b: FTerm }
  | { k: 'boxtm'; b: FTerm }
  | { k: 'diatm'; x: FPath; b: FTerm };

export type FWFF =
  | { k: 'atom'; r: string; args: FTerm[] }
  | { k: 'eq'; a: FTerm; b: FTerm }
  | { k: 'top' }
  | { k: 'bot' }
  | { k: 'and'; a: FWFF; b: FWFF }
  | { k: 'or'; a: FWFF; b: FWFF }
  | { k: 'imp'; a: FWFF; b: FWFF }
  | { k: 'all'; ty: FTy; b: FWFF }
  | { k: 'ex'; ty: FTy; b: FWFF }
  | { k: 'box'; b: FWFF }
  | { k: 'dia'; x: FPath; b: FWFF };

/* ---------------------------------------------------------------- constructors */

export const IOTA: FTy = { k: 'base' };
export const ONE: FTy = { k: 'unit' };
export const tProd = (a: FTy, b: FTy): FTy => ({ k: 'prod', a, b });
export const tBox = (a: FTy): FTy => ({ k: 'box', a });
export const tDia = (a: FTy): FTy => ({ k: 'dia', a });

export const TOP: FWFF = { k: 'top' };
export const BOT: FWFF = { k: 'bot' };
export const atom = (r: string, args: FTerm[] = []): FWFF => ({ k: 'atom', r, args });
export const and = (a: FWFF, b: FWFF): FWFF => ({ k: 'and', a, b });
export const or = (a: FWFF, b: FWFF): FWFF => ({ k: 'or', a, b });
export const imp = (a: FWFF, b: FWFF): FWFF => ({ k: 'imp', a, b });
export const neg = (a: FWFF): FWFF => imp(a, BOT);
export const all = (ty: FTy, b: FWFF): FWFF => ({ k: 'all', ty, b });
export const ex = (ty: FTy, b: FWFF): FWFF => ({ k: 'ex', ty, b });
export const box = (b: FWFF): FWFF => ({ k: 'box', b });
export const dia = (x: FPath, b: FWFF): FWFF => ({ k: 'dia', x, b });
/** `□_x φ := ¬◇_x¬φ` (Lean `WFF.boxx`). */
export const boxx = (x: FPath, b: FWFF): FWFF => neg(dia(x, neg(b)));

export const path = (name: string, ...steps: FStep[]): FPath => ({ root: { free: name }, steps });
export const bpath = (i: number, ...steps: FStep[]): FPath => ({ root: { bnd: i }, steps });
export const pv = (p: FPath): FTerm => ({ k: 'var', v: p });
export const fv = (name: string, ...steps: FStep[]): FTerm => pv(path(name, ...steps));
export const bv = (i: number, ...steps: FStep[]): FTerm => pv(bpath(i, ...steps));
export const ext = (p: FPath, s: FStep): FPath => ({ root: p.root, steps: [...p.steps, s] });

export const isNeg = (f: FWFF): f is { k: 'imp'; a: FWFF; b: { k: 'bot' } } =>
  f.k === 'imp' && f.b.k === 'bot';
/** `□_x φ`: its witness and body. */
export function boxxOf(f: FWFF): { x: FPath; b: FWFF } | null {
  if (!isNeg(f) || f.a.k !== 'dia' || !isNeg(f.a.b)) return null;
  return { x: f.a.x, b: f.a.b.a };
}

export const samePath = (a: FPath, b: FPath): boolean => deepEqual(a, b);
export const pathKey = (p: FPath): string => JSON.stringify(p);

/** A type one step in (Lean `VarType.step`). */
export function tyStep(t: FTy, s: FStep): FTy | null {
  if (t.k === 'prod' && s === 'fst') return t.a;
  if (t.k === 'prod' && s === 'snd') return t.b;
  if (t.k === 'box' && s === 'box') return t.a;
  if (t.k === 'dia' && s === 'dia') return t.a;
  return null;
}
export const isProj = (s: FStep): boolean => s === 'fst' || s === 'snd';

/* ---------------------------------------------------------------- traversals */

/** The paths of a term (witnesses of `◇_x t` included), with how many quantifiers they sit under
 *  beyond `qd`'s. */
function termPaths(t: FTerm, f: (p: FPath) => void): void {
  switch (t.k) {
    case 'var': f(t.v); return;
    case 'func': t.args.forEach((a) => termPaths(a, f)); return;
    case 'unit': return;
    case 'pair': termPaths(t.a, f); termPaths(t.b, f); return;
    case 'boxtm': termPaths(t.b, f); return;
    case 'diatm': f(t.x); termPaths(t.b, f); return;
  }
}

/** Every path of a formula, with the number of quantifiers around it. */
export function forPaths(g: FWFF, f: (p: FPath, qd: number) => void, qd = 0): void {
  const tm = (t: FTerm) => termPaths(t, (p) => f(p, qd));
  switch (g.k) {
    case 'atom': g.args.forEach(tm); return;
    case 'eq': tm(g.a); tm(g.b); return;
    case 'top': case 'bot': return;
    case 'and': case 'or': case 'imp': forPaths(g.a, f, qd); forPaths(g.b, f, qd); return;
    case 'all': case 'ex': forPaths(g.b, f, qd + 1); return;
    case 'box': forPaths(g.b, f, qd); return;
    case 'dia': f(g.x, qd); forPaths(g.b, f, qd); return;
  }
}

/** Whether a free variable occurs. */
export function mentions(g: FWFF, name: string): boolean {
  let m = false;
  forPaths(g, (p) => { if ('free' in p.root && p.root.free === name) m = true; });
  return m;
}
export function termMentions(t: FTerm, name: string): boolean {
  let m = false;
  termPaths(t, (p) => { if ('free' in p.root && p.root.free === name) m = true; });
  return m;
}

/** The free variables of a formula. */
export function freeVars(g: FWFF): Set<string> {
  const s = new Set<string>();
  forPaths(g, (p) => { if ('free' in p.root) s.add(p.root.free); });
  return s;
}

/** Rename roots, by a map on paths given the quantifier depth (paths only: no terms in). */
function mapPathsT(t: FTerm, f: (p: FPath) => FPath): FTerm {
  switch (t.k) {
    case 'var': return { k: 'var', v: f(t.v) };
    case 'func': return { k: 'func', f: t.f, args: t.args.map((a) => mapPathsT(a, f)) };
    case 'unit': return t;
    case 'pair': return { k: 'pair', a: mapPathsT(t.a, f), b: mapPathsT(t.b, f) };
    case 'boxtm': return { k: 'boxtm', b: mapPathsT(t.b, f) };
    case 'diatm': return { k: 'diatm', x: f(t.x), b: mapPathsT(t.b, f) };
  }
}
export function mapPaths(g: FWFF, f: (p: FPath, qd: number) => FPath, qd = 0): FWFF {
  const tm = (t: FTerm) => mapPathsT(t, (p) => f(p, qd));
  switch (g.k) {
    case 'atom': return { k: 'atom', r: g.r, args: g.args.map(tm) };
    case 'eq': return { k: 'eq', a: tm(g.a), b: tm(g.b) };
    case 'top': case 'bot': return g;
    case 'and': case 'or': case 'imp': return { k: g.k, a: mapPaths(g.a, f, qd), b: mapPaths(g.b, f, qd) };
    case 'all': case 'ex': return { k: g.k, ty: g.ty, b: mapPaths(g.b, f, qd + 1) };
    case 'box': return { k: 'box', b: mapPaths(g.b, f, qd) };
    case 'dia': return { k: 'dia', x: f(g.x, qd), b: mapPaths(g.b, f, qd) };
  }
}
