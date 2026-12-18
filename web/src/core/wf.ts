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
 */
import type { Env } from './env';
import { funcArity, relArity } from './signature';
import {
  closeTy, deepEqual, isBnd, openAt, openTerm, openTy, stageCheck, stageCheckTerm, stageCheckTy,
  type Addr, type Term, type Ty, type WFF, type WRef,
} from './syntax';
import { arrows, type Registry, type Tree } from './tree';
import { printTyText } from '../notation/print';

/** A formula that is not well formed where it is used. */
export class WfError extends Error {}

/** How a node is named in messages: virtual nodes are new branches (a `ν`'s, or a term's own). */
export const nodeName = (n: number): string => (n < 0 ? 'the new branch' : String(n));

/** The worlds in view: the nodes, their parents, and the frozen ones. */
interface View { ns: Tree; reg: Registry; fz: ReadonlySet<number> }
/** A quantifier around the place being checked: its node and its slot's type. */
interface Bind { node: number; ty: Ty }

const tyText = (ty: Ty) => printTyText(ty);

class Checker {
  private virtual = -1;
  constructor(private env: Env, private vars: string[]) {}

  /** A new branch of `parent`, frozen or not: a virtual node. */
  private branch(V: View, parent: number, frozen: boolean): [View, number] {
    const c = this.virtual--;
    return [{ ns: [...V.ns, c], reg: { ...V.reg, [c]: parent }, fz: frozen ? new Set([...V.fz, c]) : V.fz }, c];
  }

  private arrow(V: View, a: number, b: number): boolean {
    return arrows(V.ns, V.reg, this.env.sys, V.fz).has(`${a},${b}`);
  }

  /** A world reference that must be a node in view, one move from `from` (when given). */
  private target(V: View, w: WRef, what: string, from?: number): number {
    if (isBnd(w)) throw new WfError(`▢${w.bnd} has no ν binding it`);
    if (!V.ns.includes(w.free)) throw new WfError(`${what}: node ${nodeName(w.free)} is not in the tree`);
    if (from !== undefined && !this.arrow(V, from, w.free))
      throw new WfError(`${what} needs an arrow ${nodeName(from)} → ${nodeName(w.free)}`);
    return w.free;
  }

  /** A type well formed at node `at` (Lean `Tree.WfTy`). */
  ty(V: View, T: Ty, at: number): void {
    stageCheckTy(T);
    switch (T.k) {
      case 'base': case 'unit': return;
      case 'prod': this.ty(V, T.a, at); this.ty(V, T.b, at); return;
      case 'at': this.ty(V, T.a, this.target(V, T.w, `@${refText(T.w)} in a type`, at)); return;
      case 'nu': {
        const [V2, c] = this.branch(V, at, true);
        this.ty(V2, openTy(T.b, { free: c }), at);
        return;
      }
      case 'dia': return; // rejected by the stage check
    }
  }

  /** An address's type and where it lives (Lean `Tree.Ref`, `Addr.pos`). */
  addr(V: View, a: Addr, binders: Bind[]): { ty: Ty; pos: number } {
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
    for (const st of a.steps) {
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
        case 'dia': throw new WfError('a possible object\'s content comes with stage 4');
      }
    }
    return { ty, pos };
  }

  /** A term's type, read at node `at` (Lean `Term σ V T`). */
  term(V: View, t: Term, at: number, binders: Bind[]): Ty {
    stageCheckTerm(t);
    switch (t.k) {
      case 'var': {
        const { ty, pos } = this.addr(V, t.v, binders);
        if (pos !== at) {
          const r = t.v.root, tail = ` read at node ${nodeName(at)} (a variable is visible only at its own node)`;
          if (t.v.steps.length) throw new WfError(`the address lives at node ${nodeName(pos)}, but is${tail}`);
          if ('free' in r) throw new WfError(`${r.free} lives at node ${nodeName(pos)}, but is${tail}`);
          throw new WfError(`a variable bound at node ${nodeName(pos)} is${tail}`);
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
      case 'diatm': throw new WfError('a possible object\'s term comes with stage 4');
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
      case 'opn': throw new WfError('◇⁰ comes with stage 4');
    }
  }

  /** A context's variables: registered, at nodes of the tree, their types well formed there. */
  context(V: View): void {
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
  }
}

const refText = (w: WRef) => ('free' in w ? String(w.free) : `▢${w.bnd}`);

const view = (env: Env, nodes: Tree, frozen: number[]): View => ({ ns: nodes, reg: env.reg, fz: new Set(frozen) });

export function wf(env: Env, f: WFF, nodes: Tree, focus: number, vars: string[], frozen: number[] = []): void {
  stageCheck(f);
  if (!nodes.includes(focus)) throw new WfError(`node ${focus} is not in the tree`);
  const C = new Checker(env, vars), V = view(env, nodes, frozen);
  C.context(V);
  C.fml(V, f, focus, []);
}

/** A term's type at a focus, in a context (a term line's judgement, Lean `Term σ V A`). */
export function termType(env: Env, t: Term, nodes: Tree, focus: number, vars: string[], frozen: number[] = []): Ty {
  if (!nodes.includes(focus)) throw new WfError(`node ${focus} is not in the tree`);
  const C = new Checker(env, vars), V = view(env, nodes, frozen);
  C.context(V);
  return C.term(V, t, focus, []);
}

/** A term at a focus, in a context: well formed, of any type. */
export function wfTerm(env: Env, t: Term, nodes: Tree, focus: number, vars: string[], frozen: number[] = []): void {
  termType(env, t, nodes, focus, vars, frozen);
}

/** A type well formed at a node of a tree (Lean `Tree.WfTy`). */
export function wfType(env: Env, ty: Ty, nodes: Tree, at: number, frozen: number[] = []): void {
  if (!nodes.includes(at)) throw new WfError(`node ${at} is not in the tree`);
  new Checker(env, []).ty(view(env, nodes, frozen), ty, at);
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
export const wfProblem = (env: Env, f: WFF, nodes: Tree, focus: number, vars: string[], frozen: number[] = []): string =>
  asProblem(() => wf(env, f, nodes, focus, vars, frozen));

/** `wfTerm` as a message. */
export const wfTermProblem = (env: Env, t: Term, nodes: Tree, focus: number, vars: string[], frozen: number[] = []): string =>
  asProblem(() => wfTerm(env, t, nodes, focus, vars, frozen));
