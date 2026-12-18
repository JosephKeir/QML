/**
 * Well-formedness at a place (Lean: a `WFF σ Γ` exists): symbols in the signature with their
 * arities, nodes in the tree, `@t` along an arrow from the focus, and `ν_m`'s body checked at a new
 * branch of `m` (a virtual node, numbered below 0, that is never registered).
 */
import type { Env } from './env';
import { relArity } from './signature';
import { isBnd, openAt, stageCheck, type WFF } from './syntax';
import { arrows, type Registry, type Tree } from './tree';

/** A formula that is not well formed where it is used. */
export class WfError extends Error {}

/** How a node is named in messages: virtual nodes are the new branch of a `ν`. */
export const nodeName = (n: number): string => (n < 0 ? 'the new branch' : String(n));

export function wf(env: Env, f: WFF, nodes: Tree, focus: number): void {
  stageCheck(f);
  let virtual = -1;
  const go = (g: WFF, ns: Tree, reg: Registry, at: number): void => {
    switch (g.k) {
      case 'atom': {
        const a = relArity(env.sig, g.r);
        if (a === undefined) throw new WfError(`${g.r} is not in the signature`);
        if (a !== g.args.length) throw new WfError(`${g.r} takes ${a} arguments`);
        return;
      }
      case 'top': case 'bot': return;
      case 'and': case 'or': case 'imp': go(g.a, ns, reg, at); go(g.b, ns, reg, at); return;
      case 'nu': {
        if (isBnd(g.m)) throw new WfError(`▢${g.m.bnd} has no ν binding it`);
        const m = g.m.free;
        if (!ns.includes(m)) throw new WfError(`ν: node ${nodeName(m)} is not in the tree`);
        const v = virtual--;
        go(openAt(g.b, v), [...ns, v], { ...reg, [v]: m }, at);
        return;
      }
      case 'goto': {
        if (isBnd(g.t)) throw new WfError(`▢${g.t.bnd} has no ν binding it`);
        const t = g.t.free;
        if (!ns.includes(t)) throw new WfError(`@: node ${nodeName(t)} is not in the tree`);
        if (!arrows(ns, reg, env.sys).has(`${at},${t}`))
          throw new WfError(`@${nodeName(t)} needs an arrow ${nodeName(at)} → ${nodeName(t)}`);
        go(g.b, ns, reg, t);
        return;
      }
      default: throw new WfError(`${g.k} is not in stage 1`);
    }
  };
  if (!nodes.includes(focus)) throw new WfError(`node ${focus} is not in the tree`);
  go(f, nodes, env.reg, focus);
}

/** `wf` as a message: '' when well formed. */
export function wfProblem(env: Env, f: WFF, nodes: Tree, focus: number): string {
  try {
    wf(env, f, nodes, focus);
    return '';
  } catch (e) {
    return (e as Error).message;
  }
}
