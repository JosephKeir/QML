/**
 * A rule: Lean's `Proof.Raw` constructor in its stage-1 case.  `apply` takes the cited lines (in
 * the rule's order) and concrete parameters and gives the conclusion, or throws a `RuleError`
 * saying which side condition fails.
 */
import type { Env } from '../core/env';
import type { Hyp, Judgement } from '../core/line';
import type { WFF } from '../core/syntax';
import type { Axiom } from '../core/system';
import { treeProblem, type Tree } from '../core/tree';
import { wf, WfError } from '../core/wf';

export class RuleError extends Error {}

export type Group = 'Start' | 'Connectives' | 'Modal';

export interface Rule<P = Record<string, unknown>> {
  id: string;
  name: string;
  group: Group;
  /** How many lines it cites. */
  premises: number;
  /** The weak axiom it needs, if any. */
  gate?: Axiom;
  /** One line, for the palette's hover text. */
  summary: string;
  /** The Lean constructor it mirrors. */
  lean: string;
  apply(env: Env, prem: Judgement[], params: P): Judgement;
}

/* ---------------------------------------------------------------- helpers for rules */

export function fail(msg: string): never {
  throw new RuleError(msg);
}

/** `wf`, its error turned into a rule error naming what was checked. */
export function wfOr(env: Env, f: WFF, tree: Tree, at: number, what: string): void {
  try {
    wf(env, f, tree, at);
  } catch (e) {
    if (e instanceof WfError) fail(`${what}: ${e.message}`);
    throw e;
  }
}

/** A context given as a parameter: a tree of the registry, hypotheses well formed in it. */
export function checkCtx(env: Env, tree: Tree, hyps: Hyp[]): void {
  const p = treeProblem(tree, env.reg);
  if (p) fail(p);
  hyps.forEach((h) => wfOr(env, h.f, tree, h.node, `the hypothesis at ${h.node}`));
}

export function need<T>(x: T | undefined | null, what: string): T {
  if (x === undefined || x === null) fail(`missing parameter: ${what}`);
  return x;
}
