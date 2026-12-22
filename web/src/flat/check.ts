/**
 * Flat derived rules and rechecking, as on the main page (`rules/derived.ts`, `check/check.ts`): a
 * derived rule expands to primitive lines, its last line records it, and the checker runs it
 * again.  Every line is rechecked: well-formedness, then its rule on the lines it cites.
 */
import type { Signature } from '../core/signature';
import { ctxProblem } from './ctx';
import { hasF, sameFJ, type FDerivation, type FJudgement, type FLine } from './line';
import { printFPath, TEXT } from './print';
import { applyFRule, FRuleError } from './rules';
import { deepEqual, neg, type FPath, type FWFF } from './syntax';
import { wfProblem } from './wf';

interface Node { idx: number; j: FJudgement }

export class FBuilder {
  readonly added: FLine[] = [];
  constructor(private sig: Signature, private lines: FLine[], private cites: number[]) {}
  ext(i: number): Node { return { idx: this.cites[i], j: this.lines[this.cites[i]] }; }
  step(rule: string, from: Node[], params: Record<string, unknown> = {}): Node {
    const j = applyFRule(this.sig, from.map((n) => n.j), rule, params);
    const line: FLine = { ...j, rule, cites: from.map((n) => n.idx), params };
    this.added.push(line);
    return { idx: this.lines.length + this.added.length - 1, j: line };
  }
}

export interface FDerived {
  id: string;
  name: string;
  premises: number;
  summary: string;
  expands: string;
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  build(b: FBuilder, params: any): Node;
}

const raa: FDerived = {
  id: 'raa', name: 'RAA', premises: 1, expands: 'LEM φ, and ∨E: φ from φ, and φ from ⊥ (⊥E) with ¬φ',
  summary: 'From ⊥ with ¬φ: φ (¬φ discharged).',
  build(b, { f }: { f: FWFF }) {
    if (!f) throw new FRuleError('missing parameter: φ');
    const P = b.ext(0);
    if (P.j.concl.k !== 'bot') throw new FRuleError('needs ⊥');
    if (!hasF(P.j.hyps, neg(f))) throw new FRuleError('¬φ is not a hypothesis');
    const l = b.step('lem', [], { ctx: P.j.ctx, f });
    const h = b.step('hyp', [], { ctx: P.j.ctx, f });
    const e = b.step('botE', [P], { f });
    return b.step('orE', [l, h, e]);
  },
};

export const FDERIVED: FDerived[] = [raa];
export const fDerivedById = (id: string): FDerived | undefined => FDERIVED.find((r) => r.id === id);

/** Runs a derived rule after `lines`: the lines it adds, the last recording it. */
export function runFMacro(sig: Signature, lines: FLine[], id: string, cites: number[],
  params: Record<string, unknown>): FLine[] {
  const r = fDerivedById(id);
  if (!r) throw new FRuleError(`unknown rule ${id}`);
  if (cites.length !== r.premises) throw new FRuleError(`${r.name} cites ${r.premises} line(s)`);
  const b = new FBuilder(sig, lines, cites);
  r.build(b, params);
  const last = b.added[b.added.length - 1];
  last.macro = { rule: id, cites, params, start: lines.length };
  return b.added;
}

const showP = (p: FPath) => printFPath(p, TEXT);

export function checkFLine(sig: Signature, lines: FLine[], i: number): string[] {
  const L = lines[i], errs: string[] = [];
  const cp = ctxProblem(L.ctx);
  if (cp) return [`context: ${cp}`];
  L.hyps.forEach((h) => {
    const p = wfProblem(sig, L.ctx, h, showP);
    if (p) errs.push(`hypothesis: ${p}`);
  });
  const p = wfProblem(sig, L.ctx, L.concl, showP);
  if (p) errs.push(`conclusion: ${p}`);
  const late = L.cites.find((c) => c < 0 || c >= i);
  if (late !== undefined) return [...errs, `line ${i + 1} cites line ${late + 1}, which does not come before it`];
  try {
    const j = applyFRule(sig, L.cites.map((c) => lines[c]), L.rule, L.params);
    if (!sameFJ(j, L)) errs.push('the rule does not give this line');
  } catch (e) {
    if (!(e instanceof Error)) throw e;
    errs.push(e.message);
  }
  if (L.macro) {
    const m = L.macro, name = fDerivedById(m.rule)?.name ?? m.rule;
    try {
      if (m.start < 0 || m.start > i || m.cites.some((c) => c < 0 || c >= m.start))
        throw new FRuleError('its steps are out of place');
      const again = runFMacro(sig, lines.slice(0, m.start), m.rule, m.cites, m.params);
      const stored = lines.slice(m.start, i + 1);
      const same = again.length === stored.length && again.every((a, k) =>
        a.rule === stored[k].rule && deepEqual(a.cites, stored[k].cites) && sameFJ(a, stored[k]));
      if (!same) errs.push(`${name}: its steps are not the macro’s`);
    } catch (e) {
      errs.push(`${name}: ${(e as Error).message}`);
    }
  }
  return [...new Set(errs)];
}

export interface FLineReport { errors: string[]; badCites: number[] }

export function checkFDerivation(d: FDerivation): FLineReport[] {
  const out: FLineReport[] = [];
  d.lines.forEach((L, i) => {
    const errors = checkFLine(d.signature, d.lines, i);
    const badCites = L.cites.filter((c) => c >= 0 && c < i && (out[c].errors.length || out[c].badCites.length));
    out.push({ errors, badCites });
  });
  return out;
}

/** Lines inside a derived rule's expansion (all but its last), mapped to that last line. */
export function fMacroMembers(lines: FLine[]): Map<number, number> {
  const out = new Map<number, number>();
  lines.forEach((L, i) => {
    if (L.macro) for (let k = L.macro.start; k < i; k++) out.set(k, i);
  });
  return out;
}
