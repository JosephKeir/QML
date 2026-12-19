/**
 * The object language, mirroring Lean's V14 types (`QML_v14_Symbols`, `QML_v14_Terms`,
 * `QML_v14_WFF`).  Every former is supported from stage 4a on (possible objects, plan §11); `≡`
 * (stage 4b) is notation over these formers, and the strong laws are rules.
 *
 * Nodes are locally nameless, as in Lean: a free node is a registry number (Lean's `Pos`, renumbered
 * on export), a bound one an index `▢i` counting the `ν`s strictly between it and its binder.
 *
 * Variables are locally nameless too (plan §9).  A free variable is its name, declared in the
 * derivation's variable registry at a node (Lean: an entry of that node's layer).  A bound one is an
 * index counting the quantifiers strictly between it and its binder (Lean: a slot, named by depth
 * instead; the export converts).  Node indices count world binders, variable indices count
 * quantifiers.
 *
 * World binders (stage 3, plan §10): a formula's `ν`, a type's `ν` (and `◇`), a term's own `ν`
 * (`nutm`, and `diatm`).  A bound world index counts all of them between it and its binder, so a
 * type or term inside a formula reads the formula's `ν`s by indices above its own binders.
 *
 * Possible objects (stage 4a, plan §11.1): `◇A`'s objects have, at each successor `w` of where they
 * are held, a possible content `o⦃w⦄` (the step `dia w`), a value only where it is opened.  `◇⁰_y φ`
 * (`opn`) opens the content `y` for `φ`; `diatm x u` is a possible object built on the held `x`.
 * Two places hold an address rather than a term: `◇⁰`'s content and `diatm`'s held object.
 * Substitution reads them as Lean's `SubE.wIdx` and `SubE.held` do (`heldOf`).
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

/** A world-reference map: the reference and the number of world binders around it. */
export type RefFn = (r: WRef, depth: number) => WRef;

/** A type's world references: `ν` and `◇` bind one world. */
export function mapTyRefs(ty: Ty, fn: RefFn, depth = 0): Ty {
  switch (ty.k) {
    case 'base': case 'unit': return ty;
    case 'prod': return { k: 'prod', a: mapTyRefs(ty.a, fn, depth), b: mapTyRefs(ty.b, fn, depth) };
    case 'nu': return { k: 'nu', b: mapTyRefs(ty.b, fn, depth + 1) };
    case 'at': return { k: 'at', w: fn(ty.w, depth), a: mapTyRefs(ty.a, fn, depth) };
    case 'dia': return { k: 'dia', a: mapTyRefs(ty.a, fn, depth + 1) };
  }
}

/** An address's world references (its `app`, `at`, `dia` steps). */
export function mapAddrRefs(a: Addr, fn: RefFn, depth = 0): Addr {
  return { root: a.root, steps: a.steps.map((st): Step => (st.k === 'fst' || st.k === 'snd' ? st
    : { k: st.k, w: fn(st.w, depth) })) };
}

/** A term's world references: `nutm` and `diatm` bind one world (the term's own branch). */
export function mapTermRefs(t: Term, fn: RefFn, depth = 0): Term {
  switch (t.k) {
    case 'var': return { k: 'var', v: mapAddrRefs(t.v, fn, depth) };
    case 'func': return { k: 'func', f: t.f, args: t.args.map((a) => mapTermRefs(a, fn, depth)) };
    case 'unit': return t;
    case 'pair': return { k: 'pair', a: mapTermRefs(t.a, fn, depth), b: mapTermRefs(t.b, fn, depth) };
    case 'nutm': return { k: 'nutm', b: mapTermRefs(t.b, fn, depth + 1) };
    case 'atm': return { k: 'atm', t: fn(t.t, depth), b: mapTermRefs(t.b, fn, depth) };
    case 'diatm': return { k: 'diatm', x: mapAddrRefs(t.x, fn, depth), b: mapTermRefs(t.b, fn, depth + 1) };
  }
}

/** Every world reference of a formula, with the number of world binders around it. */
export function mapRefs(f: WFF, fn: RefFn, depth = 0): WFF {
  const tm = (t: Term) => mapTermRefs(t, fn, depth);
  switch (f.k) {
    case 'atom': return { k: 'atom', r: f.r, args: f.args.map(tm) };
    case 'eq': return { k: 'eq', a: tm(f.a), b: tm(f.b) };
    case 'top': case 'bot': return f;
    case 'and': case 'or': case 'imp':
      return { k: f.k, a: mapRefs(f.a, fn, depth), b: mapRefs(f.b, fn, depth) };
    case 'all': case 'ex': return { k: f.k, ty: mapTyRefs(f.ty, fn, depth), b: mapRefs(f.b, fn, depth) };
    case 'nu': return { k: 'nu', m: fn(f.m, depth), b: mapRefs(f.b, fn, depth + 1) };
    case 'goto': return { k: 'goto', t: fn(f.t, depth), b: mapRefs(f.b, fn, depth) };
    case 'opn': return { k: 'opn', y: mapAddrRefs(f.y, fn, depth), b: mapRefs(f.b, fn, depth) };
  }
}

/** A reference put under `d` more binders: a bound one shifts, a free one stays. */
const under = (w: WRef, d: number): WRef => (isBnd(w) ? { bnd: w.bnd + d } : w);

/** Opening a binder (Lean `inst 0`): its index becomes `w`, the indices above drop. */
const opener = (w: WRef): RefFn => (r, d) => {
  if (!isBnd(r)) return r;
  if (r.bnd === d) return under(w, d);
  return r.bnd > d ? { bnd: r.bnd - 1 } : r;
};
/** Closing node `c` into a new outermost binder (Lean `abst 0`). */
const closer = (c: number): RefFn => (r, d) => {
  if (isFree(r)) return r.free === c ? { bnd: d } : r;
  return r.bnd >= d ? { bnd: r.bnd + 1 } : r;
};

/** A `ν` body opened at node `v` (Lean `inst 0`): `▢0` becomes `v`, the indices above drop. */
export const openAt = (body: WFF, v: number): WFF => mapRefs(body, opener({ free: v }));
/** Node `c` closed into a new outermost binder (the inverse of `openAt`). */
export const closeAt = (f: WFF, c: number): WFF => mapRefs(f, closer(c));
/** The same for types (`ν.B`'s body) and terms (`nutm`'s). */
export const openTy = (b: Ty, w: WRef): Ty => mapTyRefs(b, opener(w));
export const closeTy = (b: Ty, c: number): Ty => mapTyRefs(b, closer(c));
export const openTerm = (b: Term, w: WRef): Term => mapTermRefs(b, opener(w));
export const closeTerm = (b: Term, c: number): Term => mapTermRefs(b, closer(c));

/** The free nodes a formula mentions (in its types and terms too). */
export function freeNodes(f: WFF): Set<number> {
  const s = new Set<number>();
  mapRefs(f, (r) => {
    if (isFree(r)) s.add(r.free);
    return r;
  });
  return s;
}

/** The free nodes a type mentions. */
export function tyNodes(ty: Ty): Set<number> {
  const s = new Set<number>();
  mapTyRefs(ty, (r) => {
    if (isFree(r)) s.add(r.free);
    return r;
  });
  return s;
}

/* ---------------------------------------------------------------- variables */

/** A variable occurrence's replacement: given the address, the quantifiers and the world binders
 *  around it. */
export type VarFn = (v: Addr, qd: number, depth: number) => Term;

/** A held possible object after its variable was replaced (Lean `SubE.held`): an address stays
 *  one; a `diatm` gives the object it is built on. */
export function heldOf(t: Term): Addr {
  if (t.k === 'var') return t.v;
  if (t.k === 'diatm') return t.x;
  throw new Error(`a possible object's address cannot become ${t.k}`);
}

/** An address position with its variable replaced: a held object (`diatm`'s), or a possible
 *  content (`◇⁰`'s, Lean `SubE.wIdx`): the held object's replacement, then the content step. */
function mapAddrVars(a: Addr, fn: VarFn, qd: number, depth: number, content: boolean): Addr {
  const last = a.steps[a.steps.length - 1];
  if (!content || last?.k !== 'dia') return heldOf(fn(a, qd, depth));
  const held = heldOf(fn({ root: a.root, steps: a.steps.slice(0, -1) }, qd, depth));
  return { root: held.root, steps: [...held.steps, last] };
}

/** A term with each variable replaced. */
export function mapTermVars(t: Term, fn: VarFn, qd: number, depth = 0): Term {
  switch (t.k) {
    case 'var': return fn(t.v, qd, depth);
    case 'func': return { k: 'func', f: t.f, args: t.args.map((a) => mapTermVars(a, fn, qd, depth)) };
    case 'unit': return t;
    case 'pair': return { k: 'pair', a: mapTermVars(t.a, fn, qd, depth), b: mapTermVars(t.b, fn, qd, depth) };
    case 'nutm': return { k: 'nutm', b: mapTermVars(t.b, fn, qd, depth + 1) };
    case 'atm': return { k: 'atm', t: t.t, b: mapTermVars(t.b, fn, qd, depth) };
    case 'diatm':
      return { k: 'diatm', x: mapAddrVars(t.x, fn, qd, depth, false), b: mapTermVars(t.b, fn, qd, depth + 1) };
  }
}

/** Every variable of a formula replaced. */
export function mapVars(f: WFF, fn: VarFn, qd = 0, depth = 0): WFF {
  const tm = (t: Term) => mapTermVars(t, fn, qd, depth);
  switch (f.k) {
    case 'atom': return { k: 'atom', r: f.r, args: f.args.map(tm) };
    case 'eq': return { k: 'eq', a: tm(f.a), b: tm(f.b) };
    case 'top': case 'bot': return f;
    case 'and': case 'or': case 'imp':
      return { k: f.k, a: mapVars(f.a, fn, qd, depth), b: mapVars(f.b, fn, qd, depth) };
    case 'all': case 'ex': return { k: f.k, ty: f.ty, b: mapVars(f.b, fn, qd + 1, depth) };
    case 'nu': return { k: 'nu', m: f.m, b: mapVars(f.b, fn, qd, depth + 1) };
    case 'goto': return { k: 'goto', t: f.t, b: mapVars(f.b, fn, qd, depth) };
    case 'opn': return { k: 'opn', y: mapAddrVars(f.y, fn, qd, depth, true), b: mapVars(f.b, fn, qd, depth) };
  }
}

const same = (v: Addr): Term => ({ k: 'var', v });
const withRoot = (v: Addr, root: Root): Term => ({ k: 'var', v: { root, steps: v.steps } });

/** The free variables of a term. */
export function termFreeVars(t: Term, out = new Set<string>()): Set<string> {
  mapTermVars(t, (v) => {
    if ('free' in v.root) out.add(v.root.free);
    return same(v);
  }, 0);
  return out;
}

/** The free variables of a formula. */
export function freeVars(f: WFF): Set<string> {
  const out = new Set<string>();
  mapVars(f, (v) => {
    if ('free' in v.root) out.add(v.root.free);
    return same(v);
  });
  return out;
}

/** A term with no bound variables (what may be put for one). */
export const closedTerm = (t: Term): boolean => {
  let ok = true;
  mapTermVars(t, (v) => {
    if ('bnd' in v.root) ok = false;
    return same(v);
  }, 0);
  return ok;
};

/** A term read through address steps (Lean `SubE.projTm`): a pair's components, `nutm u`'s value at
 *  `w` (`u` with its own branch sent to `w`), `atm`'s body, `diatm x u`'s content at `w` (`u` with
 *  its own branch sent to `w`: `x`'s content there, read through `u`); a variable takes the steps
 *  on. */
export function project(t: Term, steps: Step[]): Term {
  let u = t;
  for (const st of steps) {
    if (u.k === 'var') { u = { k: 'var', v: { root: u.v.root, steps: [...u.v.steps, st] } }; continue; }
    if ((st.k === 'fst' || st.k === 'snd') && u.k === 'pair') { u = st.k === 'fst' ? u.a : u.b; continue; }
    if (st.k === 'app' && u.k === 'nutm') { u = openTerm(u.b, st.w); continue; }
    if (st.k === 'at' && u.k === 'atm' && deepEqual(u.t, st.w)) { u = u.b; continue; }
    if (st.k === 'dia' && u.k === 'diatm') { u = openTerm(u.b, st.w); continue; }
    throw new Error(`a ${st.k} step does not fit the term (${u.k})`);
  }
  return u;
}

/** A quantifier's body opened at a term (Lean `WFF.inst`): index 0 becomes `t`, read through each
 *  occurrence's steps (`project`); the indices above drop.  `t` is closed, so it needs no shifting
 *  under the binders it lands in. */
export function instVar(body: WFF, t: Term): WFF {
  if (!closedTerm(t)) throw new Error('instVar: the term has bound variables');
  return mapVars(body, (v, qd) => {
    const r = v.root;
    if ('free' in r) return same(v);
    if (r.bnd === qd) return project(t, v.steps);
    return withRoot(v, { bnd: r.bnd > qd ? r.bnd - 1 : r.bnd });
  });
}

/** A free variable closed into a new outermost quantifier's index (the inverse of `instVar`). */
export function absVar(f: WFF, name: string): WFF {
  return mapVars(f, (v, qd) => {
    const r = v.root;
    if ('free' in r) return r.free === name ? withRoot(v, { bnd: qd }) : same(v);
    return withRoot(v, { bnd: r.bnd >= qd ? r.bnd + 1 : r.bnd });
  });
}

/**
 * `=E`'s abstraction: the `φ` (a quantifier's body: the slot is index 0) with `φ[s] = from` and
 * `φ[t] = to`, the slot wherever `from` has `s` and `to` has `t`; `null` if the two differ elsewhere.
 * `s` and `t` are closed terms.
 */
export function abstractPair(from: WFF, to: WFF, s: Term, t: Term): WFF | null {
  const keep = (u: Term, qd: number): Term =>
    mapTermVars(u, (v) => ('bnd' in v.root && v.root.bnd >= qd ? withRoot(v, { bnd: v.root.bnd + 1 }) : same(v)), qd);
  const keepAddr = (y: Addr, qd: number): Addr =>
    ('bnd' in y.root && y.root.bnd >= qd ? { root: { bnd: y.root.bnd + 1 }, steps: y.steps } : y);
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
      case 'opn': {
        if (b.k !== 'opn' || !deepEqual(a.y, b.y)) return null;
        const x = go(a.b, b.b, qd);
        return x ? { k: 'opn', y: keepAddr(a.y, qd), b: x } : null;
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
