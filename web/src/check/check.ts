/**
 * Rechecking a derivation, line by line: each line's rule is applied again to the lines it cites,
 * with its stored parameters, and must give the stored judgement.  Used on load, on every change of
 * signature or system, and (later) before export.
 */
import type { Env } from '../core/env';
import { sameJudgement, type Derivation, type Judgement, type Line } from '../core/line';
import { ruleById } from '../rules';
import { RuleError } from '../rules/rule';
import { treeProblem } from '../core/tree';
import { wfProblem } from '../core/wf';

export interface LineReport {
  /** The line's own problems: its rule fails, or it does not give the stored judgement. */
  errors: string[];
  /** Cited lines that have problems themselves. */
  badCites: number[];
}

export const envOf = (d: Derivation): Env => ({ sig: d.signature, sys: d.system, reg: d.registry });

/** Applies a line's rule to its cited judgements (throws `RuleError`). */
export function applyLine(env: Env, prem: Judgement[], rule: string, params: Record<string, unknown>): Judgement {
  const r = ruleById(rule);
  if (!r) throw new RuleError(`unknown rule ${rule}`);
  if (prem.length !== r.premises) throw new RuleError(`${r.name} cites ${r.premises} line(s)`);
  return r.apply(env, prem, params);
}

export function checkLine(env: Env, lines: Line[], i: number): string[] {
  const L = lines[i], errs: string[] = [];
  const tp = treeProblem(L.tree, env.reg);
  if (tp) errs.push(tp);
  L.hyps.forEach((h) => {
    const p = wfProblem(env, h.f, L.tree, h.node);
    if (p) errs.push(`hypothesis at ${h.node}: ${p}`);
  });
  const cp = wfProblem(env, L.concl, L.tree, L.focus);
  if (cp) errs.push(`conclusion: ${cp}`);
  const late = L.cites.find((c) => c < 0 || c >= i);
  if (late !== undefined) return [...errs, `line ${i + 1} cites line ${late + 1}, which does not come before it`];
  try {
    const j = applyLine(env, L.cites.map((c) => lines[c]), L.rule, L.params);
    if (!sameJudgement(j, L)) errs.push('the rule does not give this line');
  } catch (e) {
    if (!(e instanceof Error)) throw e;
    errs.push(e.message);
  }
  return [...new Set(errs)];
}

export function checkDerivation(d: Derivation): LineReport[] {
  const env = envOf(d), out: LineReport[] = [];
  d.lines.forEach((L, i) => {
    const errors = checkLine(env, d.lines, i);
    const badCites = L.cites.filter((c) => c >= 0 && c < i && (out[c].errors.length || out[c].badCites.length));
    out.push({ errors, badCites });
  });
  return out;
}
