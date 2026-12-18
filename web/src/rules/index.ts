/** The rule registry: the primitive rules of stage 1, and the ones planned (shown disabled). */
import { andE1, andE2, andI, botE, impE, impI, orI1, orI2 } from './connectives';
import { dRule, gotoE, gotoI, nuE, nuI } from './modal';
import type { Rule } from './rule';
import { hyp, lem, topI } from './start';
import { weaken } from './weaken';

// The registry holds rules of different parameter types; callers pass the parameters as data.
export const RULES: Rule<any>[] = [
  hyp, topI, lem, weaken,
  andI, andE1, andE2, orI1, orI2, impI, impE, botE,
  nuI, nuE, gotoI, gotoE, dRule,
];

export const ruleById = (id: string): Rule<any> | undefined => RULES.find((r) => r.id === id);

/** Rules to come (plan §8 step 2), shown greyed out in the palette. */
export interface Planned { id: string; name: string; group: string; summary: string }
export const PLANNED: Planned[] = [
  { id: 'orE', name: '∨E', group: 'Connectives',
    summary: 'From ⊢ φ ∨ ψ and two lines ⊢ χ, from φ and from ψ at the focus (discharged).' },
  { id: 'boxI', name: '□I', group: 'Derived', summary: 'νI, then @I.' },
  { id: 'boxE', name: '□E', group: 'Derived', summary: 'νE, then @E.' },
  { id: 'diaI', name: '◇I', group: 'Derived', summary: 'A macro.' },
  { id: 'diaE', name: '◇E', group: 'Derived', summary: 'A macro.' },
  { id: 'negI', name: '¬I', group: 'Derived', summary: '→I into ⊥.' },
  { id: 'raa', name: 'RAA', group: 'Derived', summary: 'LEM and ∨E.' },
];
