/**
 * A rule: a Lean `Proof.Raw` constructor (or, for term lines, a `Term` constructor).  `apply` takes
 * the cited formula lines and term lines (each in the rule's order: the formula lines are cited
 * first) and concrete parameters, and gives the conclusion, or throws a `RuleError` saying which
 * side condition fails.
 */
import type { Env } from '../core/env';
import type { AnyJudgement, Hyp, Judgement, TermJudgement } from '../core/line';
import { StageError, type WFF } from '../core/syntax';
import type { Axiom } from '../core/system';
import { treeProblem, type Tree } from '../core/tree';
import { wf, WfError } from '../core/wf';

export class RuleError extends Error {}

export type Group = 'Start' | 'Connectives' | 'Modal' | 'Quantifiers' | 'Terms';

export interface Rule<P = Record<string, unknown>, J extends AnyJudgement = Judgement> {
  id: string;
  name: string;
  group: Group;
  /** How many formula lines it cites. */
  premises: number;
  /** How many term lines it cites, after the formula lines (none if absent). */
  terms?: (env: Env, params: P) => number;
  /** The weak axiom it needs, if any. */
  gate?: Axiom;
  /** One line, for the palette's hover text. */
  summary: string;
  /** The Lean constructor it mirrors. */
  lean: string;
  apply(env: Env, prem: Judgement[], params: P, terms: TermJudgement[]): J;
}

/** Any rule, for the registry. */
// eslint-disable-next-line @typescript-eslint/no-explicit-any
export type AnyRule = Rule<any, AnyJudgement>;

/* ---------------------------------------------------------------- helpers for rules */

export function fail(msg: string): never {
  throw new RuleError(msg);
}

/** `wf` in a context (tree and variables), its error turned into a rule error naming what was
 *  checked. */
export function wfOr(env: Env, f: WFF, ctx: { tree: Tree; vars: string[] }, at: number, what: string): void {
  try {
    wf(env, f, ctx.tree, at, ctx.vars);
  } catch (e) {
    if (e instanceof WfError || e instanceof StageError) fail(`${what}: ${e.message}`);
    throw e;
  }
}

/** A context given as a parameter: a tree of the registry, its variables registered at nodes of
 *  the tree, hypotheses well formed in it. */
export function checkCtx(env: Env, tree: Tree, vars: string[], hyps: Hyp[]): void {
  const p = treeProblem(tree, env.reg);
  if (p) fail(p);
  for (const x of vars) {
    const info = env.vars[x];
    if (!info) fail(`${x} is not a declared variable`);
    if (!tree.includes(info.node)) fail(`${x} lives at node ${info.node}, which is not in the tree`);
  }
  hyps.forEach((h) => wfOr(env, h.f, { tree, vars }, h.node, `the hypothesis at ${h.node}`));
}

export function need<T>(x: T | undefined | null, what: string): T {
  if (x === undefined || x === null) fail(`missing parameter: ${what}`);
  return x;
}
