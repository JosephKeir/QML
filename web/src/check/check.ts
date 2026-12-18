/**
 * Rechecking a derivation, line by line: each line's rule is applied again to the lines it cites,
 * with its stored parameters, and must give the stored judgement.  Used on load, on every change of
 * signature or system, and (later) before export.
 */
import type { Env } from '../core/env';
import { sameJudgement, type Derivation, type Judgement, type Line } from '../core/line';
import { ruleById } from '../rules';
import { RuleError } from '../rules/rule';
import { derivedById, runMacro } from '../rules/derived';
import { deepEqual } from '../core/syntax';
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
  if (L.macro) errs.push(...checkMacro(env, lines, i));
  return [...new Set(errs)];
}

/** A derived rule's record: running the macro again gives the lines it claims. */
function checkMacro(env: Env, lines: Line[], i: number): string[] {
  const m = lines[i].macro!;
  const name = derivedById(m.rule)?.name ?? m.rule;
  if (m.start < 0 || m.start > i) return [`${name}: its steps do not end here`];
  if (m.cites.some((c) => c < 0 || c >= m.start)) return [`${name} cites a line that does not come before it`];
  try {
    const again = runMacro(env, lines.slice(0, m.start), m.rule, m.cites, m.params);
    const stored = lines.slice(m.start, i + 1);
    const same = again.length === stored.length && again.every((a, k) => {
      const s = stored[k];
      return a.rule === s.rule && deepEqual(a.cites, s.cites) && sameJudgement(a, s);
    });
    return same ? [] : [`${name}: its steps are not the macro's`];
  } catch (e) {
    return [`${name}: ${(e as Error).message}`];
  }
}

/** Lines inside a derived rule's expansion (all but its last line), mapped to that last line. */
export function macroMembers(lines: Line[]): Map<number, number> {
  const out = new Map<number, number>();
  lines.forEach((L, i) => {
    if (L.macro) for (let k = L.macro.start; k < i; k++) out.set(k, i);
  });
  return out;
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
