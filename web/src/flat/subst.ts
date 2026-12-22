/**
 * Substitution in flat formulas, as Lean's V12 does it (`QML_v12_Subst`: `SubE`, `WFF.subst`).
 * A root is replaced by an entry, a path or a term; a path through the root takes its steps into
 * the entry: a projection into a pair, `box` into `□t` (its body), `dia` into `◇_w t` (its body,
 * the witness becoming `w`), or, for a path entry, the steps appended.
 *
 * * `instantiate`: a quantifier's body at a term (`∀E`, `∃I`, `=E`; Lean `WFF.instantiate`);
 * * `abstract`: a free variable bound to the slot (`∀I`, `∃E`; Lean `WFF.bindFree`);
 * * `bindPair`: `u₁ ↦ z.1`, `u₂ ↦ z.2` (pair elimination; Lean `WFF.bindPair`).
 */
import type { FPath, FStep, FTerm, FWFF } from './syntax';

export class SubstError extends Error {}

/** A path's steps taken into an entry: a term, or (for a path entry, or a term whose steps stop at
 *  a path) a path. */
function into(e: FTerm, steps: FStep[]): FTerm {
  let t = e;
  for (let i = 0; i < steps.length; i++) {
    const s = steps[i];
    if (t.k === 'var') return { k: 'var', v: { root: t.v.root, steps: [...t.v.steps, ...steps.slice(i)] } };
    if (s === 'fst' && t.k === 'pair') t = t.a;
    else if (s === 'snd' && t.k === 'pair') t = t.b;
    else if (s === 'box' && t.k === 'boxtm') t = t.b;
    else if (s === 'dia' && t.k === 'diatm') t = t.b;
    else throw new SubstError(`a ${s} step into a term that is not of its form`);
  }
  return t;
}

/** A witness position (`◇_x`, `◇_x t`): the entry's path, or a possible object's witness. */
function witness(e: FTerm, steps: FStep[]): FPath {
  const t = into(e, steps);
  if (t.k === 'var') return t.v;
  if (t.k === 'diatm') return t.x;
  throw new SubstError('a possible object is needed as a witness');
}

/** Replace the roots `hit` picks (given the quantifiers around), the others mapped by `keep`. */
type Hit = (p: FPath, qd: number) => FTerm | null;

function substT(t: FTerm, hit: Hit, qd: number): FTerm {
  const path = (p: FPath): FPath => {
    const e = hit({ root: p.root, steps: [] }, qd);
    return e ? witness(e, p.steps) : p;
  };
  switch (t.k) {
    case 'var': {
      const e = hit({ root: t.v.root, steps: [] }, qd);
      return e ? into(e, t.v.steps) : t;
    }
    case 'func': return { k: 'func', f: t.f, args: t.args.map((a) => substT(a, hit, qd)) };
    case 'unit': return t;
    case 'pair': return { k: 'pair', a: substT(t.a, hit, qd), b: substT(t.b, hit, qd) };
    case 'boxtm': return { k: 'boxtm', b: substT(t.b, hit, qd) };
    case 'diatm': return { k: 'diatm', x: path(t.x), b: substT(t.b, hit, qd) };
  }
}

function subst(g: FWFF, hit: Hit, qd = 0): FWFF {
  const tm = (t: FTerm) => substT(t, hit, qd);
  switch (g.k) {
    case 'atom': return { k: 'atom', r: g.r, args: g.args.map(tm) };
    case 'eq': return { k: 'eq', a: tm(g.a), b: tm(g.b) };
    case 'top': case 'bot': return g;
    case 'and': case 'or': case 'imp': return { k: g.k, a: subst(g.a, hit, qd), b: subst(g.b, hit, qd) };
    case 'all': case 'ex': return { k: g.k, ty: g.ty, b: subst(g.b, hit, qd + 1) };
    case 'box': return { k: 'box', b: subst(g.b, hit, qd) };
    case 'dia': {
      const e = hit({ root: g.x.root, steps: [] }, qd);
      return { k: 'dia', x: e ? witness(e, g.x.steps) : g.x, b: subst(g.b, hit, qd) };
    }
  }
}

/** A quantifier's body at a term with no bound variables: the slot `qd` levels in is the term,
 *  bound variables beyond it one fewer. */
export function instantiate(body: FWFF, t: FTerm): FWFF {
  return subst(body, (p, qd) => {
    if (!('bnd' in p.root)) return null;
    if (p.root.bnd === qd) return t;
    if (p.root.bnd > qd) return { k: 'var', v: { root: { bnd: p.root.bnd - 1 }, steps: [] } };
    return null;
  });
}

/** A free variable bound to a new outermost slot (the body of `∀x`): bound variables beyond the
 *  formula's own one more. */
export function abstract(g: FWFF, name: string): FWFF {
  return subst(g, (p, qd) => {
    if ('free' in p.root) return p.root.free === name ? { k: 'var', v: { root: { bnd: qd }, steps: [] } } : null;
    if (p.root.bnd >= qd) return { k: 'var', v: { root: { bnd: p.root.bnd + 1 }, steps: [] } };
    return null;
  });
}

/** `u₁ ↦ z.1`, `u₂ ↦ z.2`. */
export function bindPair(g: FWFF, u1: string, u2: string, z: string): FWFF {
  return subst(g, (p) => {
    if (!('free' in p.root)) return null;
    if (p.root.free === u1) return { k: 'var', v: { root: { free: z }, steps: ['fst'] } };
    if (p.root.free === u2) return { k: 'var', v: { root: { free: z }, steps: ['snd'] } };
    return null;
  });
}

/** A free variable renamed (for the composer). */
export const renameFree = (g: FWFF, from: string, to: string): FWFF =>
  subst(g, (p) => ('free' in p.root && p.root.free === from
    ? { k: 'var', v: { root: { free: to }, steps: [] } } : null));
