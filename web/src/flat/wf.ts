/**
 * Well-formedness in a flat context (Lean V12: a `WFF σ Γ 0`, a `Term σ Γ T a`).  Formulas are
 * checked against the context's map; a quantifier declares its slot (by level) and `□`, `◇_x`
 * move to their views, slots included, as Lean's `WFF.all`, `WFF.box`, `WFF.dia` do.
 */
import type { Signature } from '../core/signature';
import { funcArity, relArity } from '../core/signature';
import { boxIn, diaIn, insert, mapOf, ref, type FCtx, type FMap } from './ctx';
import { printFTyText } from './print';
import { deepEqual, type FPath, type FTerm, type FTy, type FWFF } from './syntax';

export class FWfError extends Error {}
const bad = (m: string): never => { throw new FWfError(m); };

/** A path as the map names it: a bound root by level. */
export function toLevel(p: FPath, qd: number): FPath {
  if (!('bnd' in p.root)) return p;
  if (p.root.bnd >= qd) bad('a bound variable has no quantifier');
  return { root: { bnd: qd - 1 - p.root.bnd }, steps: p.steps };
}

/** A path's type, under `qd` quantifiers. */
export function pathTy(M: FMap, p: FPath, qd: number, show: () => string): FTy {
  const t = ref(M, toLevel(p, qd));
  if (!t) bad(`${show()} is not visible here`);
  return t!;
}

/** A term's type, under `qd` quantifiers (Lean `Term σ Γ T a`). */
export function termTy(sig: Signature, M: FMap, t: FTerm, qd: number, show: (p: FPath) => string): FTy {
  switch (t.k) {
    case 'var': return pathTy(M, t.v, qd, () => show(t.v));
    case 'func': {
      const n = funcArity(sig, t.f);
      if (n === undefined) bad(`${t.f} is not a function symbol`);
      if (n !== t.args.length) bad(`${t.f} takes ${n} argument(s)`);
      t.args.forEach((a) => baseTerm(sig, M, a, qd, show));
      return { k: 'base' };
    }
    case 'unit': return { k: 'unit' };
    case 'pair': return { k: 'prod', a: termTy(sig, M, t.a, qd, show), b: termTy(sig, M, t.b, qd, show) };
    case 'boxtm': return { k: 'box', a: termTy(sig, boxIn(M), t.b, qd, show) };
    case 'diatm': {
      const x = toLevel(t.x, qd);
      if (pathTy(M, t.x, qd, () => show(t.x)).k !== 'dia') bad(`${show(t.x)} is not a possible object`);
      return { k: 'dia', a: termTy(sig, diaIn(M, x), t.b, qd, show) };
    }
  }
}

function baseTerm(sig: Signature, M: FMap, t: FTerm, qd: number, show: (p: FPath) => string): void {
  const ty = termTy(sig, M, t, qd, show);
  if (ty.k !== 'base') bad(`an argument has type ${printFTyText(ty)}, not ι`);
}

/** Checks a formula in a map, under `qd` quantifiers. */
export function wfIn(sig: Signature, M: FMap, g: FWFF, qd: number, show: (p: FPath) => string): void {
  switch (g.k) {
    case 'atom': {
      const n = relArity(sig, g.r);
      if (n === undefined) bad(`${g.r} is not a relation symbol`);
      if (n !== g.args.length) bad(`${g.r} takes ${n} argument(s)`);
      g.args.forEach((a) => baseTerm(sig, M, a, qd, show));
      return;
    }
    case 'eq': baseTerm(sig, M, g.a, qd, show); baseTerm(sig, M, g.b, qd, show); return;
    case 'top': case 'bot': return;
    case 'and': case 'or': case 'imp': wfIn(sig, M, g.a, qd, show); wfIn(sig, M, g.b, qd, show); return;
    case 'all': case 'ex': wfIn(sig, insert(M, { bnd: qd }, g.ty), g.b, qd + 1, show); return;
    case 'box': wfIn(sig, boxIn(M), g.b, qd, show); return;
    case 'dia': {
      if (pathTy(M, g.x, qd, () => show(g.x)).k !== 'dia') bad(`${show(g.x)} is not a possible object`);
      wfIn(sig, diaIn(M, toLevel(g.x, qd)), g.b, qd, show);
      return;
    }
  }
}

const showPlain = (p: FPath) => JSON.stringify(p);

/** A formula well formed in a context, or why not. */
export function wfProblem(sig: Signature, C: FCtx, g: FWFF, show = showPlain): string {
  try {
    wfIn(sig, mapOf(C), g, 0, show);
    return '';
  } catch (e) {
    if (e instanceof Error) return e.message;
    throw e;
  }
}

/** A term's type in a context (throws `FWfError`). */
export const termTyIn = (sig: Signature, C: FCtx, t: FTerm, show = showPlain): FTy =>
  termTy(sig, mapOf(C), t, 0, show);

export const sameTy = (a: FTy, b: FTy): boolean => deepEqual(a, b);
