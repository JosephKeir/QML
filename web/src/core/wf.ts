/**
 * Well-formedness at a place (Lean: a `WFF σ Γ` exists): symbols in the signature with their
 * arities, nodes in the tree, `@t` along an arrow from the focus, and `ν_m`'s body checked at a new
 * branch of `m` (a virtual node, numbered below 0, that is never registered).
 *
 * Variables (plan §9.1): a free one must be in the context, at its node; a bound one sits at its
 * quantifier's node.  An address is read where it lives (Lean `View.Ty`), so `∀x □P(x)` is not well
 * formed at base: inside `□` the focus is elsewhere.
 *
 * Stage 3 (plan §10.1), as Lean:
 * * **Types** (`Tree.WfTy`): `@t A` needs an arrow to `t` and `A` at `t`; `ν.B` needs `B` at a new
 *   branch of the node, the node staying.  The branch is checked frozen: it then has the fewest
 *   arrows, and Lean asks for both.
 * * **Addresses** (`Tree.Ref`): `.1`/`.2` a pair's components; `[w]` a `ν`-family at the successor
 *   `w` (an arrow from where it is held), the address staying; `@w` an object of `@w A`, read at `w`.
 * * **Terms**, by their introductions: `()`, pairs, `@t u` (`u` at `t`), `ν. u` (`u` at a new
 *   frozen branch of the focus, closed over it).  An address of any type is a term, as Lean's
 *   `Term.eta` makes it one.  Atoms and `=` take terms of type `ι` (base).
 *
 * Stage 4a (plan §11.1), as Lean:
 * * **`◇A`** (`Tree.WfTy.dia`): `A` formed at a new branch of the node, *at* the branch.
 * * **Contents** (`Tree.Wit`, `Tree.Ref`): `o⦃w⦄` needs `o : ◇A` and an arrow from where `o` is
 *   held to `w`; it lives at `w`, of type `A` opened at `w`, and is a value only where it is opened
 *   (`Tree.Opened`): by the context, by a `◇⁰` around it, or by a `diatm` body.
 * * **`◇⁰_y φ`** (`WFF.opn`): `y` a possible content (opened or not), `φ` with it opened.
 * * **`diatm x u`** (`Term.diatm`): `x : ◇X` held at the focus, `u` at a new frozen branch `c`
 *   with `x⦃c⦄` opened, its type well formed at `c` without the opening; of type `◇A`, `A` the
 *   body's type closed over `c`.
 * Openings are kept by key: a bound root by its quantifier's level from the outside, so the key
 * does not change under further quantifiers.
 */
import type { Env } from './env';
import { funcArity, relArity } from './signature';
import {
  closeTy, deepEqual, isBnd, openAt, openTerm, openTy, type Addr, type Term, type Ty, type WFF, type WRef,
} from './syntax';
import { arrows, type Registry, type Tree } from './tree';
import { printAddr, printTyText } from '../notation/print';

/** A formula that is not well formed where it is used. */
export class WfError extends Error {}

/** How a node is named in messages: virtual nodes are new branches (a `ν`'s, or a term's own). */
export const nodeName = (n: number): string => (n < 0 ? 'the new branch' : String(n));
/** The same with its noun: `node 1`, `the new branch`. */
export const placeName = (n: number): string => (n < 0 ? 'the new branch' : `node ${n}`);

/** What a line stands in: its tree, variables, frozen nodes and opened contents (free roots). */
export interface Place { tree: Tree; vars: string[]; frozen?: number[]; opened?: Addr[] }

/** The worlds in view: the nodes, their parents, the frozen ones, and the opened contents' keys. */
interface View { ns: Tree; reg: Registry; fz: ReadonlySet<number>; op: ReadonlySet<string> }
/** A quantifier around the place being checked: its node and its slot's type. */
interface Bind { node: number; ty: Ty }

const tyText = (ty: Ty) => printTyText(ty);

/** An address's key for the opened set: a bound root by its quantifier's level, from outside. */
function addrKey(a: Addr, binders: readonly Bind[]): string {
  const r = a.root;
  return JSON.stringify(['free' in r ? r.free : binders.length - 1 - r.bnd, a.steps]);
}
const withOpened = (V: View, key: string): View => ({ ...V, op: new Set([...V.op, key]) });
const addrText = (a: Addr, binders: readonly Bind[]) => printAddr(a, { abbrev: true, html: false }, binders.length);

class Checker {
  private virtual = -1;
  constructor(private env: Env, private vars: string[]) {}

  /** A new branch of `parent`, frozen or not: a virtual node. */
  private branch(V: View, parent: number, frozen: boolean): [View, number] {
    const c = this.virtual--;
    return [{ ...V, ns: [...V.ns, c], reg: { ...V.reg, [c]: parent }, fz: frozen ? new Set([...V.fz, c]) : V.fz }, c];
  }

  private arrow(V: View, a: number, b: number): boolean {
    return arrows(V.ns, V.reg, this.env.sys, V.fz).has(`${a},${b}`);
  }

  /** A world reference that must be a node in view, one move from `from` (when given). */
  private target(V: View, w: WRef, what: string, from?: number): number {
    if (isBnd(w)) throw new WfError(`▢${w.bnd} has no ν binding it`);
    if (!V.ns.includes(w.free)) throw new WfError(`${what}: ${placeName(w.free)} is not in the tree`);
    if (from !== undefined && !this.arrow(V, from, w.free))
      throw new WfError(`${what} needs an arrow ${nodeName(from)} → ${nodeName(w.free)}`);
    return w.free;
  }

  /** A type well formed at node `at` (Lean `Tree.WfTy`). */
  ty(V: View, T: Ty, at: number): void {
    switch (T.k) {
      case 'base': case 'unit': return;
      case 'prod': this.ty(V, T.a, at); this.ty(V, T.b, at); return;
      case 'at': this.ty(V, T.a, this.target(V, T.w, `@${refText(T.w)} in a type`, at)); return;
      case 'nu': {
        const [V2, c] = this.branch(V, at, true);
        this.ty(V2, openTy(T.b, { free: c }), at);
        return;
      }
      case 'dia': {
        const [V2, c] = this.branch(V, at, true);
        this.ty(V2, openTy(T.a, { free: c }), c);
        return;
      }
    }
  }

  /** An address's type and where it lives (Lean `Tree.Ref`, `Addr.pos`).  With `wit`, a last content
   *  step need not be opened (Lean `Tree.Wit`: a possible content, opened or not). */
  addr(V: View, a: Addr, binders: Bind[], wit = false): { ty: Ty; pos: number } {
    let ty: Ty, pos: number;
    const r = a.root;
    if ('free' in r) {
      const info = this.env.vars[r.free];
      if (!info) throw new WfError(`${r.free} is not a declared variable`);
      if (!this.vars.includes(r.free)) throw new WfError(`${r.free} is not in the line's context`);
      [ty, pos] = [info.ty, info.node];
    } else {
      if (r.bnd >= binders.length) throw new WfError('a bound variable has no quantifier binding it');
      const b = binders[binders.length - 1 - r.bnd];
      [ty, pos] = [b.ty, b.node];
    }
    for (const [i, st] of a.steps.entries()) {
      switch (st.k) {
        case 'fst': case 'snd':
          if (ty.k !== 'prod') throw new WfError(`.${st.k === 'fst' ? 1 : 2} needs a pair, not an object of ${tyText(ty)}`);
          ty = st.k === 'fst' ? ty.a : ty.b;
          break;
        case 'app': {
          if (ty.k !== 'nu') throw new WfError(`[${refText(st.w)}] needs an object of a ν type, not of ${tyText(ty)}`);
          const w = this.target(V, st.w, `[${refText(st.w)}]`, pos);
          ty = openTy(ty.b, { free: w });
          break;
        }
        case 'at':
          if (ty.k !== 'at' || !deepEqual(ty.w, st.w))
            throw new WfError(`@${refText(st.w)} needs an object of @${refText(st.w)} A, not of ${tyText(ty)}`);
          pos = this.target(V, st.w, `@${refText(st.w)}`);
          ty = ty.a;
          break;
        case 'dia': {
          const here: Addr = { root: a.root, steps: a.steps.slice(0, i + 1) };
          const what = `the content ${addrText(here, binders)}`;
          if (ty.k !== 'dia') throw new WfError(`${what} needs a possible object (of a ◇ type), not one of ${tyText(ty)}`);
          const w = this.target(V, st.w, what, pos);
          ty = openTy(ty.a, { free: w });
          pos = w;
          if (!(wit && i === a.steps.length - 1) && !V.op.has(addrKey(here, binders)))
            throw new WfError(`${what} is not opened here (it is a value only where opened: by ◇⁰, ` +
              '<>0_{o{1}} @1 φ; by ◇_o, <>_o φ with o{#0} in φ; or in the context\'s opened field)');
          break;
        }
      }
    }
    return { ty, pos };
  }

  /** A term's type, read at node `at` (Lean `Term σ V T`). */
  term(V: View, t: Term, at: number, binders: Bind[]): Ty {
    switch (t.k) {
      case 'var': {
        const { ty, pos } = this.addr(V, t.v, binders);
        if (pos !== at) {
          const r = t.v.root, last = t.v.steps[t.v.steps.length - 1];
          let hint = 'a variable is visible only at its own node';
          if (last?.k === 'dia') {
            hint = at < 0 && pos >= 0
              ? `inside ◇, □ and ν the new world is #0: a content there is written o{#0}; ${addrText(t.v, binders)} is ` +
                `the content at node ${pos}, read there with @${pos}`
              : `a content is read at its own world${pos >= 0 ? `: @${pos} …` : ''}`;
          }
          const tail = ` read at ${placeName(at)} (${hint})`;
          if (t.v.steps.length) {
            throw new WfError(`the address ${addrText(t.v, binders)} lives at ${placeName(pos)}, but is${tail}`);
          }
          if ('free' in r) throw new WfError(`${r.free} lives at ${placeName(pos)}, but is${tail}`);
          throw new WfError(`a variable bound at ${placeName(pos)} is${tail}`);
        }
        if (ty.k !== 'base') this.ty(V, ty, at);
        return ty;
      }
      case 'func': {
        const a = funcArity(this.env.sig, t.f);
        if (a === undefined) throw new WfError(`${t.f} is not a function symbol of the signature`);
        if (a !== t.args.length) throw new WfError(`${t.f} takes ${a} argument${a === 1 ? '' : 's'}`);
        t.args.forEach((u) => this.base(V, u, at, binders, `${t.f}'s arguments`));
        return { k: 'base' };
      }
      case 'unit': return { k: 'unit' };
      case 'pair': return { k: 'prod', a: this.term(V, t.a, at, binders), b: this.term(V, t.b, at, binders) };
      case 'atm': {
        const w = this.target(V, t.t, `@${refText(t.t)} in a term`, at);
        return { k: 'at', w: { free: w }, a: this.term(V, t.b, w, binders) };
      }
      case 'nutm': {
        const [V2, c] = this.branch(V, at, true);
        return { k: 'nu', b: closeTy(this.term(V2, openTerm(t.b, { free: c }), at, binders), c) };
      }
      case 'diatm': {
        const { ty, pos } = this.addr(V, t.x, binders);
        const what = `◇_${addrText(t.x, binders)}`;
        if (ty.k !== 'dia') throw new WfError(`${what} needs a possible object (of a ◇ type), not one of ${tyText(ty)}`);
        if (pos !== at) throw new WfError(`${what}: the possible object is held at ${placeName(pos)}, not at ${placeName(at)}`);
        const [V2, c] = this.branch(V, at, true);
        const cont: Addr = { root: t.x.root, steps: [...t.x.steps, { k: 'dia', w: { free: c } }] };
        const A = this.term(withOpened(V2, addrKey(cont, binders)), openTerm(t.b, { free: c }), c, binders);
        this.ty(V2, A, c);
        return { k: 'dia', a: closeTy(A, c) };
      }
    }
  }

  /** A term of type ι (base). */
  base(V: View, t: Term, at: number, binders: Bind[], what: string): void {
    const ty = this.term(V, t, at, binders);
    if (ty.k !== 'base') throw new WfError(`${what} must be of type ι, not ${tyText(ty)}`);
  }

  fml(V: View, g: WFF, at: number, binders: Bind[]): void {
    switch (g.k) {
      case 'atom': {
        const a = relArity(this.env.sig, g.r);
        if (a === undefined) throw new WfError(`${g.r} is not a relation symbol of the signature`);
        if (a !== g.args.length) throw new WfError(`${g.r} takes ${a} argument${a === 1 ? '' : 's'}`);
        g.args.forEach((t) => this.base(V, t, at, binders, `${g.r}'s arguments`));
        return;
      }
      case 'eq':
        this.base(V, g.a, at, binders, 'the two sides of =');
        this.base(V, g.b, at, binders, 'the two sides of =');
        return;
      case 'top': case 'bot': return;
      case 'and': case 'or': case 'imp':
        this.fml(V, g.a, at, binders);
        this.fml(V, g.b, at, binders);
        return;
      case 'all': case 'ex':
        this.ty(V, g.ty, at);
        this.fml(V, g.b, at, [...binders, { node: at, ty: g.ty }]);
        return;
      case 'nu': {
        const m = this.target(V, g.m, 'ν');
        const [V2, v] = this.branch(V, m, false);
        this.fml(V2, openAt(g.b, v), at, binders);
        return;
      }
      case 'goto':
        this.fml(V, g.b, this.target(V, g.t, `@${refText(g.t)}`, at), binders);
        return;
      case 'opn': {
        const last = g.y.steps[g.y.steps.length - 1];
        if (last?.k !== 'dia') throw new WfError(`◇⁰ opens a possible content o⦃t⦄, not ${addrText(g.y, binders)}`);
        // The holder must be a possible object; a content of the wrong type is most likely ◇_ given a
        // content where it takes the possible object itself (◇_y φ := ¬□¬◇⁰_{y⦃▢0⦄} φ).
        const holder: Addr = { root: g.y.root, steps: g.y.steps.slice(0, -1) };
        const hty = this.addr(V, holder, binders, true).ty;
        if (hty.k !== 'dia') {
          const h = addrText(holder, binders);
          throw new WfError(`◇⁰ and ◇_ need a possible object (of a ◇ type), but ${h} is of type ${tyText(hty)}` +
            (holder.steps[holder.steps.length - 1]?.k === 'dia'
              ? `: it is a content. ◇_y takes y itself, <>_y φ, with y{#0} in φ for its content at the new ` +
                'world (at node 1: <>0_{y{1}} @1 φ)'
              : ''));
        }
        this.addr(V, g.y, binders, true);
        this.fml(withOpened(V, addrKey(g.y, binders)), g.b, at, binders);
        return;
      }
    }
  }

  /** A context's variables: registered, at nodes of the tree, their types well formed there; its
   *  opened contents possible contents of the tree (Lean `Tree.Good.opened`). */
  context(V: View, opened: readonly Addr[]): void {
    for (const x of this.vars) {
      const info = this.env.vars[x];
      if (!info) throw new WfError(`${x} is not a declared variable`);
      if (!V.ns.includes(info.node)) throw new WfError(`${x} lives at node ${info.node}, which is not in the tree`);
      try {
        this.ty(V, info.ty, info.node);
      } catch (e) {
        throw new WfError(`${x}'s type ${tyText(info.ty)} at node ${info.node}: ${(e as Error).message}`);
      }
    }
    for (const y of opened) {
      const last = y.steps[y.steps.length - 1];
      if (!('free' in y.root) || last?.k !== 'dia') throw new WfError(`${addrText(y, [])} is not a possible content`);
      try {
        this.addr(V, y, [], true);
      } catch (e) {
        throw new WfError(`the opened ${addrText(y, [])}: ${(e as Error).message}`);
      }
    }
  }
}

const refText = (w: WRef) => ('free' in w ? String(w.free) : `▢${w.bnd}`);

function view(env: Env, P: Place): View {
  return { ns: P.tree, reg: env.reg, fz: new Set(P.frozen ?? []), op: new Set((P.opened ?? []).map((y) => addrKey(y, []))) };
}

/** A checker and its view, the place's context checked. */
function start(env: Env, P: Place, focus: number): [Checker, View] {
  if (!P.tree.includes(focus)) throw new WfError(`node ${focus} is not in the tree`);
  const C = new Checker(env, P.vars), V = view(env, P);
  C.context(V, P.opened ?? []);
  return [C, V];
}

/** A formula well formed at `focus` in a place (Lean: a `WFF σ Γ` exists). */
export function wf(env: Env, f: WFF, P: Place, focus: number): void {
  const [C, V] = start(env, P, focus);
  C.fml(V, f, focus, []);
}

/** A term's type at a focus, in a place (a term line's judgement, Lean `Term σ V A`). */
export function termType(env: Env, t: Term, P: Place, focus: number): Ty {
  const [C, V] = start(env, P, focus);
  return C.term(V, t, focus, []);
}

/** A term at a focus, in a place: well formed, of any type. */
export function wfTerm(env: Env, t: Term, P: Place, focus: number): void {
  termType(env, t, P, focus);
}

/** A type well formed at a node of a tree (Lean `Tree.WfTy`). */
export function wfType(env: Env, ty: Ty, nodes: Tree, at: number, frozen: number[] = []): void {
  if (!nodes.includes(at)) throw new WfError(`node ${at} is not in the tree`);
  new Checker(env, []).ty(view(env, { tree: nodes, vars: [], frozen }), ty, at);
}

/** A place's context alone: variables and opened contents. */
export function wfPlace(env: Env, P: Place): void {
  new Checker(env, P.vars).context(view(env, P), P.opened ?? []);
}

const asProblem = (run: () => void): string => {
  try {
    run();
    return '';
  } catch (e) {
    return (e as Error).message;
  }
};

/** `wf` as a message: '' when well formed. */
export const wfProblem = (env: Env, f: WFF, P: Place, focus: number): string => asProblem(() => wf(env, f, P, focus));

/** `wfTerm` as a message. */
export const wfTermProblem = (env: Env, t: Term, P: Place, focus: number): string =>
  asProblem(() => wfTerm(env, t, P, focus));
