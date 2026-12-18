/** The rule registry: the primitive rules of stage 1.  The derived rules are in `derived.ts`. */
import { andE1, andE2, andI, botE, impE, impI, orE, orI1, orI2 } from './connectives';
import { dRule, gotoE, gotoI, nuE, nuI } from './modal';
import type { Rule } from './rule';
import { hyp, lem, topI } from './start';
import { weaken } from './weaken';

// The registry holds rules of different parameter types; callers pass the parameters as data.
export const RULES: Rule<any>[] = [
  hyp, topI, lem, weaken,
  andI, andE1, andE2, orI1, orI2, orE, impI, impE, botE,
  nuI, nuE, gotoI, gotoE, dRule,
];

export const ruleById = (id: string): Rule<any> | undefined => RULES.find((r) => r.id === id);
