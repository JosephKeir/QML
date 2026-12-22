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

/**
 * `=E`'s motive from its premise `φ(s)` and the target `φ(t)`: the two walked together, the
 * places where the premise has `s` and the target `t` becoming the hole (the slot of a quantifier
 * outside the formula); elsewhere they agree.  `null` if they differ otherwise.
 */
export function motiveOf(pre: FWFF, tgt: FWFF, s: FTerm, t: FTerm): FWFF | null {
  const eq = (a: unknown, b: unknown) => JSON.stringify(a) === JSON.stringify(b);
  const term = (a: FTerm, b: FTerm, qd: number): FTerm | null => {
    if (eq(a, s) && eq(b, t) && !eq(s, t)) return { k: 'var', v: { root: { bnd: qd }, steps: [] } };
    if (a.k === 'func' && b.k === 'func' && a.f === b.f && a.args.length === b.args.length) {
      const args = a.args.map((x, i) => term(x, b.args[i], qd));
      return args.every((x) => x) ? { k: 'func', f: a.f, args: args as FTerm[] } : null;
    }
    // a line's formulas have no bound variable beyond their own quantifiers: nothing shifts
    return eq(a, b) ? a : null;
  };
  const go = (a: FWFF, b: FWFF, qd: number): FWFF | null => {
    if (a.k !== b.k) return null;
    switch (a.k) {
      case 'atom': {
        const bb = b as typeof a;
        if (a.r !== bb.r || a.args.length !== bb.args.length) return null;
        const args = a.args.map((x, i) => term(x, bb.args[i], qd));
        return args.every((x) => x) ? { k: 'atom', r: a.r, args: args as FTerm[] } : null;
      }
      case 'eq': {
        const bb = b as typeof a, x = term(a.a, bb.a, qd), y = term(a.b, bb.b, qd);
        return x && y ? { k: 'eq', a: x, b: y } : null;
      }
      case 'top': case 'bot': return a;
      case 'and': case 'or': case 'imp': {
        const bb = b as typeof a, x = go(a.a, bb.a, qd), y = go(a.b, bb.b, qd);
        return x && y ? { k: a.k, a: x, b: y } : null;
      }
      case 'all': case 'ex': {
        const bb = b as typeof a;
        if (!eq(a.ty, bb.ty)) return null;
        const x = go(a.b, bb.b, qd + 1);
        return x && { k: a.k, ty: a.ty, b: x };
      }
      case 'box': { const x = go(a.b, (b as typeof a).b, qd); return x && { k: 'box', b: x }; }
      case 'dia': {
        const bb = b as typeof a;
        if (!eq(a.x, bb.x)) return null;
        const x = go(a.b, bb.b, qd);
        return x && { k: 'dia', x: a.x, b: x };
      }
    }
  };
  return go(pre, tgt, 0);
}
