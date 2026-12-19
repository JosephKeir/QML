/**
 * A rule: a Lean `Proof.Raw` constructor (or, for term lines, a `Term` constructor).  `apply` takes
 * the cited formula lines and term lines (each in the rule's order: the formula lines are cited
 * first) and concrete parameters, and gives the conclusion, or throws a `RuleError` saying which
 * side condition fails.
 */
import type { Env } from '../core/env';
import type { AnyJudgement, Hyp, Judgement, TermJudgement } from '../core/line';
import type { WFF } from '../core/syntax';
import type { Axiom } from '../core/system';
import { treeProblem } from '../core/tree';
import { wf, WfError, wfPlace, wfType, type Place } from '../core/wf';
import { printTyText } from '../notation/print';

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

/** `wf` in a context (tree, variables, opened contents), its error turned into a rule error naming
 *  what was checked. */
export function wfOr(env: Env, f: WFF, ctx: Place, at: number, what: string): void {
  try {
    wf(env, f, ctx, at);
  } catch (e) {
    if (e instanceof WfError) fail(`${what}: ${e.message}`);
    throw e;
  }
}

/** A context given as a parameter: a tree of the registry, its variables registered at nodes of
 *  the tree with their types well formed there, hypotheses well formed in it; a term line's frozen
 *  nodes in the tree; its openings possible contents (Lean `Tree.Good.opened`). */
export function checkCtx(env: Env, P: Place, hyps: Hyp[]): void {
  const { tree, vars } = P, frozen = P.frozen ?? [];
  const p = treeProblem(tree, env.reg);
  if (p) fail(p);
  const f = frozen.find((n) => !tree.includes(n));
  if (f !== undefined) fail(`the frozen node ${f} is not in the tree`);
  for (const x of vars) {
    const info = env.vars[x];
    if (!info) fail(`${x} is not a declared variable`);
    if (!tree.includes(info.node)) fail(`${x} lives at node ${info.node}, which is not in the tree`);
    if (frozen.includes(info.node)) fail(`${x} lives at the frozen node ${info.node} (a term's own branch has no variables)`);
    try {
      wfType(env, info.ty, tree, info.node, frozen);
    } catch (e) {
      fail(`${x}'s type ${printTyText(info.ty)} at node ${info.node}: ${(e as Error).message}`);
    }
  }
  try {
    wfPlace(env, P);
  } catch (e) {
    fail((e as Error).message);
  }
  hyps.forEach((h) => wfOr(env, h.f, P, h.node, `the hypothesis at ${h.node}`));
}

export function need<T>(x: T | undefined | null, what: string): T {
  if (x === undefined || x === null) fail(`missing parameter: ${what}`);
  return x;
}
