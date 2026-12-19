/** The rule registry: the primitive rules.  The derived rules are in `derived.ts`. */
import type { Env } from '../core/env';
import { isTermJ, type AnyJudgement, type Judgement, type TermJudgement } from '../core/line';
import { andE1, andE2, andI, botE, impE, impI, orE, orI1, orI2 } from './connectives';
import { dRule, gotoE, gotoI, nuE, nuI, opnE, opnI } from './modal';
import { eqhE, eqhRefl, eqhSymm, eqhTrans, law, lawInj } from './eqh';
import { allE, allI, eqE, eqI, exE, exI } from './quantifiers';
import { RuleError, type AnyRule } from './rule';
import { hyp, lem, topI } from './start';
import { atT, diaT, fnT, nuT, pairT, unitT, varT } from './terms';
import { weaken, weakenTerm } from './weaken';

// The registry holds rules of different parameter types; callers pass the parameters as data.
export const RULES: AnyRule[] = [
  hyp, topI, lem, weaken,
  andI, andE1, andE2, orI1, orI2, orE, impI, impE, botE,
  nuI, nuE, gotoI, gotoE, dRule, opnI, opnE,
  allI, allE, exI, exE, eqI, eqE, eqhRefl, eqhSymm, eqhTrans, eqhE, law, lawInj,
  varT, fnT, unitT, pairT, atT, nuT, diaT, weakenTerm,
];

export const ruleById = (id: string): AnyRule | undefined => RULES.find((r) => r.id === id);

/** How many term lines a rule cites with these parameters. */
export const termCount = (env: Env, r: AnyRule, params: Record<string, unknown>): number =>
  r.terms ? r.terms(env, params) : 0;

/**
 * Applies a rule to the judgements it cites: the formula lines first, then the term lines (throws
 * `RuleError`).
 */
export function applyRule(env: Env, cited: AnyJudgement[], id: string, params: Record<string, unknown>): AnyJudgement {
  const r = ruleById(id);
  if (!r) throw new RuleError(`unknown rule ${id}`);
  const nt = termCount(env, r, params), n = r.premises + nt;
  if (cited.length !== n) {
    const what = n === 0 ? 'no lines' : nt === 0 ? `${r.premises} line(s)` : r.premises === 0 ? `${nt} term line(s)`
      : `${r.premises} formula line(s) and ${nt} term line(s)`;
    throw new RuleError(`${r.name} cites ${what}`);
  }
  const prem = cited.slice(0, r.premises), terms = cited.slice(r.premises);
  prem.forEach((j, i) => {
    if (isTermJ(j)) throw new RuleError(`${r.name}: cited line ${i + 1} is a term line; it needs a formula line`);
  });
  terms.forEach((j, i) => {
    if (!isTermJ(j)) throw new RuleError(`${r.name}: cited line ${r.premises + i + 1} needs to be a term line`);
  });
  return r.apply(env, prem as Judgement[], params, terms as TermJudgement[]);
}
