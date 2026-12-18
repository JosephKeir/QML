/**
 * The object language, mirroring Lean's V14 types (`QML_v14_Symbols`, `QML_v14_Terms`,
 * `QML_v14_WFF`).  The types are declared in full so that saved derivations keep one format
 * across the stages; formers a stage does not yet support are rejected by `stageCheck`, and the
 * operations below throw a `StageError` on them.
 *
 * Nodes are locally nameless, as in Lean: a free node is a registry number (Lean's `Pos`, renumbered
 * on export), a bound one an index `▢i` counting the `ν`s strictly between it and its binder.
 *
 * Variables are locally nameless too (plan §9).  A free variable is its name, declared in the
 * derivation's variable registry at a node (Lean: an entry of that node's layer).  A bound one is an
 * index counting the quantifiers strictly between it and its binder (Lean: a slot, named by depth
 * instead; the export converts).  Node indices count `ν`s, variable indices count quantifiers.
 */

/** A world reference (Lean `WRef`). */
export type WRef = { free: number } | { bnd: number };

/** Types (Lean `Ty`).  Stage 1 uses none of them. */
export type Ty =
  | { k: 'base' }
  | { k: 'unit' }
  | { k: 'prod'; a: Ty; b: Ty }
  | { k: 'nu'; b: Ty }
  | { k: 'at'; w: WRef; a: Ty }
  | { k: 'dia'; a: Ty };

/** A variable (Lean `Root`): free, by its registered name, or bound, by a quantifier index. */
export type Root = { free: string } | { bnd: number };
/** An address's steps (Lean `Step`). */
export type Step =
  | { k: 'fst' }
  | { k: 'snd' }
  | { k: 'app'; w: WRef }
  | { k: 'at'; w: WRef }
  | { k: 'dia'; w: WRef };
/** An address: a root and steps, innermost last (Lean `Addr`). */
export interface Addr { root: Root; steps: Step[] }

/** Terms (Lean `Term`).  Stage 2 on. */
export type Term =
  | { k: 'var'; v: Addr }
  | { k: 'func'; f: string; args: Term[] }
  | { k: 'unit' }
  | { k: 'pair'; a: Term; b: Term }
  | { k: 'nutm'; b: Term }
  | { k: 'atm'; t: WRef; b: Term }
  | { k: 'diatm'; x: Addr; b: Term };

/** Formulas (Lean `WFF`).  `goto` is written `@t φ`. */
export type WFF =
  | { k: 'atom'; r: string; args: Term[] }
  | { k: 'eq'; a: Term; b: Term }
  | { k: 'top' }
  | { k: 'bot' }
  | { k: 'and'; a: WFF; b: WFF }
  | { k: 'or'; a: WFF; b: WFF }
  | { k: 'imp'; a: WFF; b: WFF }
  | { k: 'all'; ty: Ty; b: WFF }
  | { k: 'ex'; ty: Ty; b: WFF }
  | { k: 'nu'; m: WRef; b: WFF }
  | { k: 'goto'; t: WRef; b: WFF }
  | { k: 'opn'; y: Addr; b: WFF };

/** A former the current stage does not support. */
export class StageError extends Error {}

/** The stage the tool is at: 2 = first order at `base`. */
export const STAGE = 2;

/** Rejects what stage 2 does not support: modal types, their terms, addresses with steps, `◇⁰`. */
export function stageCheckTerm(t: Term): void {
  switch (t.k) {
    case 'var':
      if (t.v.steps.length) throw new StageError('addresses with steps come with stage 3');
      return;
    case 'func': t.args.forEach(stageCheckTerm); return;
    default: throw new StageError('terms of modal types come with stage 3');
  }
}
export function stageCheckTy(ty: Ty): void {
  if (ty.k !== 'base') throw new StageError('quantifiers at types other than base come with stage 3');
}
export function stageCheck(f: WFF): void {
  switch (f.k) {
    case 'atom': f.args.forEach(stageCheckTerm); return;
    case 'eq': stageCheckTerm(f.a); stageCheckTerm(f.b); return;
    case 'top': case 'bot': return;
    case 'and': case 'or': case 'imp': stageCheck(f.a); stageCheck(f.b); return;
    case 'all': case 'ex': stageCheckTy(f.ty); stageCheck(f.b); return;
    case 'nu': case 'goto': stageCheck(f.b); return;
    case 'opn': throw new StageError('◇⁰ comes with stage 4');
  }
}

/* ---------------------------------------------------------------- constructors */

export const TOP: WFF = { k: 'top' };
export const BOT: WFF = { k: 'bot' };
export const atom = (r: string, args: Term[] = []): WFF => ({ k: 'atom', r, args });
export const BASE: Ty = { k: 'base' };
export const fvar = (name: string): Term => ({ k: 'var', v: { root: { free: name }, steps: [] } });
export const bvar = (i: number): Term => ({ k: 'var', v: { root: { bnd: i }, steps: [] } });
export const neg = (a: WFF): WFF => ({ k: 'imp', a, b: BOT });
export const isNeg = (f: WFF): f is { k: 'imp'; a: WFF; b: { k: 'bot' } } =>
  f.k === 'imp' && f.b.k === 'bot';

/* ---------------------------------------------------------------- world references */

export const isFree = (r: WRef): r is { free: number } => 'free' in r;
export const isBnd = (r: WRef): r is { bnd: number } => 'bnd' in r;

/** A term's world references (none at `base`: stage-2 terms are returned as they are). */
function mapTermRefs(t: Term): Term {
  stageCheckTerm(t);
  return t;
}

/** Every world reference, with the number of `ν`s it sits under.  Stage 1 and 2 formers. */
export function mapRefs(f: WFF, fn: (r: WRef, depth: number) => WRef, depth = 0): WFF {
  switch (f.k) {
    case 'atom': return { k: 'atom', r: f.r, args: f.args.map(mapTermRefs) };
    case 'eq': return { k: 'eq', a: mapTermRefs(f.a), b: mapTermRefs(f.b) };
    case 'top': case 'bot': return f;
    case 'and': case 'or': case 'imp':
      return { k: f.k, a: mapRefs(f.a, fn, depth), b: mapRefs(f.b, fn, depth) };
    case 'all': case 'ex': stageCheckTy(f.ty); return { k: f.k, ty: f.ty, b: mapRefs(f.b, fn, depth) };
    case 'nu': return { k: 'nu', m: fn(f.m, depth), b: mapRefs(f.b, fn, depth + 1) };
    case 'goto': return { k: 'goto', t: fn(f.t, depth), b: mapRefs(f.b, fn, depth) };
    default: throw new StageError(`${f.k} is not in stage 2`);
  }
}

/** A `ν` body opened at node `v` (Lean `inst 0`): `▢0` becomes `v`, the indices above drop. */
export const openAt = (body: WFF, v: number): WFF =>
  mapRefs(body, (r, d) => {
    if (!isBnd(r)) return r;
    if (r.bnd === d) return { free: v };
    return r.bnd > d ? { bnd: r.bnd - 1 } : r;
  });

/** Node `c` closed into a new outermost binder (the inverse of `openAt`). */
export const closeAt = (f: WFF, c: number): WFF =>
  mapRefs(f, (r, d) => {
    if (isFree(r)) return r.free === c ? { bnd: d } : r;
    return r.bnd >= d ? { bnd: r.bnd + 1 } : r;
  });

/** The free nodes a formula mentions. */
export function freeNodes(f: WFF): Set<number> {
  const s = new Set<number>();
  mapRefs(f, (r) => {
    if (isFree(r)) s.add(r.free);
    return r;
  });
  return s;
}

/* ---------------------------------------------------------------- variables */

/** A term with each variable replaced, given how many quantifiers it sits under. */
export function mapTermVars(t: Term, fn: (r: Root, qd: number) => Term, qd: number): Term {
  stageCheckTerm(t);
  if (t.k === 'var') return fn(t.v.root, qd);
  if (t.k === 'func') return { k: 'func', f: t.f, args: t.args.map((a) => mapTermVars(a, fn, qd)) };
  return t;
}

/** Every variable of a formula replaced, with the number of quantifiers it sits under. */
export function mapVars(f: WFF, fn: (r: Root, qd: number) => Term, qd = 0): WFF {
  const tm = (t: Term) => mapTermVars(t, fn, qd);
  switch (f.k) {
    case 'atom': return { k: 'atom', r: f.r, args: f.args.map(tm) };
    case 'eq': return { k: 'eq', a: tm(f.a), b: tm(f.b) };
    case 'top': case 'bot': return f;
    case 'and': case 'or': case 'imp': return { k: f.k, a: mapVars(f.a, fn, qd), b: mapVars(f.b, fn, qd) };
    case 'all': case 'ex': return { k: f.k, ty: f.ty, b: mapVars(f.b, fn, qd + 1) };
    case 'nu': return { k: 'nu', m: f.m, b: mapVars(f.b, fn, qd) };
    case 'goto': return { k: 'goto', t: f.t, b: mapVars(f.b, fn, qd) };
    default: throw new StageError(`${f.k} is not in stage 2`);
  }
}

/** The free variables of a term. */
export function termFreeVars(t: Term, out = new Set<string>()): Set<string> {
  mapTermVars(t, (r) => {
    if ('free' in r) out.add(r.free);
    return { k: 'var', v: { root: r, steps: [] } };
  }, 0);
  return out;
}

/** The free variables of a formula. */
export function freeVars(f: WFF): Set<string> {
  const out = new Set<string>();
  mapVars(f, (r) => {
    if ('free' in r) out.add(r.free);
    return { k: 'var', v: { root: r, steps: [] } };
  });
  return out;
}

/** A term with no bound variables (what may be put for one). */
export const closedTerm = (t: Term): boolean => {
  let ok = true;
  mapTermVars(t, (r) => {
    if ('bnd' in r) ok = false;
    return { k: 'var', v: { root: r, steps: [] } };
  }, 0);
  return ok;
};

/** A quantifier's body opened at a term (Lean `WFF.inst`): index 0 becomes `t`, those above drop. */
export function instVar(body: WFF, t: Term): WFF {
  if (!closedTerm(t)) throw new Error('instVar: the term has bound variables');
  return mapVars(body, (r, qd) => {
    if ('free' in r) return { k: 'var', v: { root: r, steps: [] } };
    if (r.bnd === qd) return t;
    return bvar(r.bnd > qd ? r.bnd - 1 : r.bnd);
  });
}

/** A free variable closed into a new outermost quantifier's index (the inverse of `instVar`). */
export function absVar(f: WFF, name: string): WFF {
  return mapVars(f, (r, qd) => {
    if ('free' in r) return r.free === name ? bvar(qd) : { k: 'var', v: { root: r, steps: [] } };
    return bvar(r.bnd >= qd ? r.bnd + 1 : r.bnd);
  });
}

/**
 * `=E`'s abstraction: the `φ` (a quantifier's body: the slot is index 0) with `φ[s] = from` and
 * `φ[t] = to`, the slot wherever `from` has `s` and `to` has `t`; `null` if the two differ elsewhere.
 * `s` and `t` are closed terms.
 */
export function abstractPair(from: WFF, to: WFF, s: Term, t: Term): WFF | null {
  const keep = (u: Term, qd: number): Term =>
    mapTermVars(u, (r) => ('bnd' in r && r.bnd >= qd ? bvar(r.bnd + 1) : { k: 'var', v: { root: r, steps: [] } }), qd);
  const term = (a: Term, b: Term, qd: number): Term | null => {
    if (deepEqual(a, b)) return keep(a, qd);
    if (deepEqual(a, s) && deepEqual(b, t)) return bvar(qd);
    if (a.k === 'func' && b.k === 'func' && a.f === b.f && a.args.length === b.args.length) {
      const args: Term[] = [];
      for (let i = 0; i < a.args.length; i++) {
        const x = term(a.args[i], b.args[i], qd);
        if (!x) return null;
        args.push(x);
      }
      return { k: 'func', f: a.f, args };
    }
    return null;
  };
  const go = (a: WFF, b: WFF, qd: number): WFF | null => {
    switch (a.k) {
      case 'atom': {
        if (b.k !== 'atom' || a.r !== b.r || a.args.length !== b.args.length) return null;
        const args: Term[] = [];
        for (let i = 0; i < a.args.length; i++) {
          const x = term(a.args[i], b.args[i], qd);
          if (!x) return null;
          args.push(x);
        }
        return { k: 'atom', r: a.r, args };
      }
      case 'eq': {
        if (b.k !== 'eq') return null;
        const x = term(a.a, b.a, qd), y = term(a.b, b.b, qd);
        return x && y ? { k: 'eq', a: x, b: y } : null;
      }
      case 'top': case 'bot': return b.k === a.k ? a : null;
      case 'and': case 'or': case 'imp': {
        if (b.k !== a.k) return null;
        const x = go(a.a, b.a, qd), y = go(a.b, b.b, qd);
        return x && y ? { k: a.k, a: x, b: y } : null;
      }
      case 'all': case 'ex': {
        if (b.k !== a.k || !deepEqual(a.ty, b.ty)) return null;
        const x = go(a.b, b.b, qd + 1);
        return x ? { k: a.k, ty: a.ty, b: x } : null;
      }
      case 'nu': {
        if (b.k !== 'nu' || !deepEqual(a.m, b.m)) return null;
        const x = go(a.b, b.b, qd);
        return x ? { k: 'nu', m: a.m, b: x } : null;
      }
      case 'goto': {
        if (b.k !== 'goto' || !deepEqual(a.t, b.t)) return null;
        const x = go(a.b, b.b, qd);
        return x ? { k: 'goto', t: a.t, b: x } : null;
      }
      default: return null;
    }
  };
  return go(from, to, 0);
}

/** Structural equality (key order does not matter, so loaded files compare correctly). */
export function deepEqual(a: unknown, b: unknown): boolean {
  if (a === b) return true;
  if (typeof a !== 'object' || typeof b !== 'object' || a === null || b === null) return false;
  if (Array.isArray(a) !== Array.isArray(b)) return false;
  const ka = Object.keys(a), kb = Object.keys(b);
  if (ka.length !== kb.length) return false;
  return ka.every((k) => deepEqual((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k]));
}
export const sameWFF = (a: WFF, b: WFF): boolean => deepEqual(a, b);
