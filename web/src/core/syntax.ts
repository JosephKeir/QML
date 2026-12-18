/**
 * The object language, mirroring Lean's V14 types (`QML_v14_Symbols`, `QML_v14_Terms`,
 * `QML_v14_WFF`).  The types are declared in full so that saved derivations keep one format
 * across the stages; formers a stage does not yet support are rejected by `stageCheck`, and the
 * operations below throw a `StageError` on them.
 *
 * Nodes are locally nameless, as in Lean: a free node is a registry number (Lean's `Pos`, renumbered
 * on export), a bound one an index `▢i` counting the `ν`s strictly between it and its binder.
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

/** A variable's name at its node (Lean `Name`): the `n`th declared there, or a bound slot. */
export type Name = { free: number } | { bnd: number };
/** Where a variable was declared, and its name there (Lean `Root`). */
export interface Root { node: number; name: Name }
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

/** The stage the tool is at: 1 = propositional. */
export const STAGE = 1;

/** Rejects what stage 1 does not support: terms, `=`, quantifiers, `◇⁰`, atoms with arguments. */
export function stageCheck(f: WFF): void {
  switch (f.k) {
    case 'atom':
      if (f.args.length) throw new StageError(`${f.r} takes arguments: that comes with stage 2`);
      return;
    case 'top': case 'bot': return;
    case 'and': case 'or': case 'imp': stageCheck(f.a); stageCheck(f.b); return;
    case 'nu': case 'goto': stageCheck(f.b); return;
    case 'eq': throw new StageError('= comes with stage 2');
    case 'all': case 'ex': throw new StageError('quantifiers come with stage 2');
    case 'opn': throw new StageError('◇⁰ comes with stage 4');
  }
}

/* ---------------------------------------------------------------- constructors */

export const TOP: WFF = { k: 'top' };
export const BOT: WFF = { k: 'bot' };
export const atom = (r: string): WFF => ({ k: 'atom', r, args: [] });
export const neg = (a: WFF): WFF => ({ k: 'imp', a, b: BOT });
export const isNeg = (f: WFF): f is { k: 'imp'; a: WFF; b: { k: 'bot' } } =>
  f.k === 'imp' && f.b.k === 'bot';

/* ---------------------------------------------------------------- world references */

export const isFree = (r: WRef): r is { free: number } => 'free' in r;
export const isBnd = (r: WRef): r is { bnd: number } => 'bnd' in r;

/** Every world reference, with the number of `ν`s it sits under.  Stage 1 formers only. */
export function mapRefs(f: WFF, fn: (r: WRef, depth: number) => WRef, depth = 0): WFF {
  switch (f.k) {
    case 'atom':
      if (f.args.length) throw new StageError('terms come with stage 2');
      return f;
    case 'top': case 'bot': return f;
    case 'and': case 'or': case 'imp':
      return { k: f.k, a: mapRefs(f.a, fn, depth), b: mapRefs(f.b, fn, depth) };
    case 'nu': return { k: 'nu', m: fn(f.m, depth), b: mapRefs(f.b, fn, depth + 1) };
    case 'goto': return { k: 'goto', t: fn(f.t, depth), b: mapRefs(f.b, fn, depth) };
    default: throw new StageError(`${f.k} is not in stage 1`);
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
