/**
 * Well-formedness at a place (Lean: a `WFF σ Γ` exists): symbols in the signature with their
 * arities, nodes in the tree, `@t` along an arrow from the focus, and `ν_m`'s body checked at a new
 * branch of `m` (a virtual node, numbered below 0, that is never registered).
 *
 * Variables (stage 2, plan §9.1): a free one must be in the context and declared at the node where it
 * is read (Lean `View.Ty`: an address lives at the focus); a bound one is read at its quantifier's
 * node, for the same reason.  So `∀x □P(x)` is not well formed: inside `□` the focus is elsewhere.
 */
import type { Env } from './env';
import { funcArity, relArity } from './signature';
import { isBnd, openAt, stageCheck, stageCheckTerm, type Term, type WFF } from './syntax';
import { arrows, type Registry, type Tree } from './tree';

/** A formula that is not well formed where it is used. */
export class WfError extends Error {}

/** How a node is named in messages: virtual nodes are the new branch of a `ν`. */
export const nodeName = (n: number): string => (n < 0 ? 'the new branch' : String(n));

/**
 * A term read at node `at`: `vars` the context's free variables, `binders` the nodes of the
 * quantifiers around it (outermost first).
 */
function termAt(env: Env, t: Term, vars: string[], binders: number[], at: number): void {
  stageCheckTerm(t);
  if (t.k === 'var') {
    const r = t.v.root;
    if ('free' in r) {
      const info = env.vars[r.free];
      if (!info) throw new WfError(`${r.free} is not a declared variable`);
      if (!vars.includes(r.free)) throw new WfError(`${r.free} is not in the line's context`);
      if (info.ty.k !== 'base') throw new WfError(`${r.free} is not of type base`);
      if (info.node !== at)
        throw new WfError(`${r.free} lives at node ${info.node}, but is read at node ${nodeName(at)} ` +
          '(a variable is visible only at its own node)');
      return;
    }
    if (r.bnd >= binders.length) throw new WfError('a bound variable has no quantifier binding it');
    const home = binders[binders.length - 1 - r.bnd];
    if (home !== at)
      throw new WfError(`a variable bound at node ${nodeName(home)} is read at node ${nodeName(at)} ` +
        '(a variable is visible only at its own node)');
    return;
  }
  if (t.k === 'func') {
    const a = funcArity(env.sig, t.f);
    if (a === undefined) throw new WfError(`${t.f} is not a function symbol of the signature`);
    if (a !== t.args.length) throw new WfError(`${t.f} takes ${a} argument${a === 1 ? '' : 's'}`);
    t.args.forEach((u) => termAt(env, u, vars, binders, at));
  }
}

export function wf(env: Env, f: WFF, nodes: Tree, focus: number, vars: string[]): void {
  stageCheck(f);
  let virtual = -1;
  const go = (g: WFF, ns: Tree, reg: Registry, at: number, binders: number[]): void => {
    switch (g.k) {
      case 'atom': {
        const a = relArity(env.sig, g.r);
        if (a === undefined) throw new WfError(`${g.r} is not a relation symbol of the signature`);
        if (a !== g.args.length) throw new WfError(`${g.r} takes ${a} argument${a === 1 ? '' : 's'}`);
        g.args.forEach((t) => termAt(env, t, vars, binders, at));
        return;
      }
      case 'eq':
        termAt(env, g.a, vars, binders, at);
        termAt(env, g.b, vars, binders, at);
        return;
      case 'top': case 'bot': return;
      case 'and': case 'or': case 'imp':
        go(g.a, ns, reg, at, binders);
        go(g.b, ns, reg, at, binders);
        return;
      case 'all': case 'ex': go(g.b, ns, reg, at, [...binders, at]); return;
      case 'nu': {
        if (isBnd(g.m)) throw new WfError(`▢${g.m.bnd} has no ν binding it`);
        const m = g.m.free;
        if (!ns.includes(m)) throw new WfError(`ν: node ${nodeName(m)} is not in the tree`);
        const v = virtual--;
        go(openAt(g.b, v), [...ns, v], { ...reg, [v]: m }, at, binders);
        return;
      }
      case 'goto': {
        if (isBnd(g.t)) throw new WfError(`▢${g.t.bnd} has no ν binding it`);
        const t = g.t.free;
        if (!ns.includes(t)) throw new WfError(`@: node ${nodeName(t)} is not in the tree`);
        if (!arrows(ns, reg, env.sys).has(`${at},${t}`))
          throw new WfError(`@${nodeName(t)} needs an arrow ${nodeName(at)} → ${nodeName(t)}`);
        go(g.b, ns, reg, t, binders);
        return;
      }
      default: throw new WfError(`${g.k} is not in stage 2`);
    }
  };
  if (!nodes.includes(focus)) throw new WfError(`node ${focus} is not in the tree`);
  varsProblem(env, nodes, vars);
  go(f, nodes, env.reg, focus, []);
}

/** A context's variables: registered, at nodes of the tree. */
function varsProblem(env: Env, nodes: Tree, vars: string[]): void {
  for (const x of vars) {
    const info = env.vars[x];
    if (!info) throw new WfError(`${x} is not a declared variable`);
    if (!nodes.includes(info.node)) throw new WfError(`${x} lives at node ${info.node}, which is not in the tree`);
  }
}

/** A term at a focus, in a context (a term line's judgement, Lean `Term σ V A`). */
export function wfTerm(env: Env, t: Term, nodes: Tree, focus: number, vars: string[]): void {
  if (!nodes.includes(focus)) throw new WfError(`node ${focus} is not in the tree`);
  varsProblem(env, nodes, vars);
  termAt(env, t, vars, [], focus);
}

const asProblem = (run: () => void): string => {
  try {
    run();
    return '';
  } catch (e) {
    if (e instanceof WfError || (e instanceof Error && e.name === 'StageError')) return e.message;
    return (e as Error).message;
  }
};

/** `wf` as a message: '' when well formed. */
export const wfProblem = (env: Env, f: WFF, nodes: Tree, focus: number, vars: string[]): string =>
  asProblem(() => wf(env, f, nodes, focus, vars));

/** `wfTerm` as a message. */
export const wfTermProblem = (env: Env, t: Term, nodes: Tree, focus: number, vars: string[]): string =>
  asProblem(() => wfTerm(env, t, nodes, focus, vars));
