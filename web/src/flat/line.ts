/**
 * Flat lines and derivations (plan §13).  A line is a judgement `Γ; Δ ⊢ φ`, a context (a list of
 * entries, `ctx.ts`), hypotheses (a set; Lean's are a list, and the export reindexes them) and a
 * conclusion, together with how it was obtained, as on the main page (`core/line.ts`).
 */
import type { Signature } from '../core/signature';
import { sameCtx, type FCtx } from './ctx';
import { deepEqual, type FWFF } from './syntax';

export interface FJudgement { ctx: FCtx; hyps: FWFF[]; concl: FWFF }

export interface FMacroInfo {
  rule: string;
  cites: number[];
  params: Record<string, unknown>;
  start: number;
}

export interface FLineInfo {
  rule: string;
  cites: number[];
  params: Record<string, unknown>;
  macro?: FMacroInfo;
}

export type FLine = FJudgement & FLineInfo;

export interface FDerivation {
  format: 'qml-flat-derivation';
  version: 1;
  signature: Signature;
  lines: FLine[];
}

export const hasF = (hs: FWFF[], f: FWFF): boolean => hs.some((h) => deepEqual(h, f));
export function unionF(...lists: FWFF[][]): FWFF[] {
  const out: FWFF[] = [];
  for (const h of lists.flat()) if (!hasF(out, h)) out.push(h);
  return out;
}
export const minusF = (hs: FWFF[], f: FWFF): FWFF[] => hs.filter((h) => !deepEqual(h, f));
export const sameHypsF = (a: FWFF[], b: FWFF[]): boolean => a.every((h) => hasF(b, h)) && b.every((h) => hasF(a, h));

export const sameFJ = (a: FJudgement, b: FJudgement): boolean =>
  sameCtx(a.ctx, b.ctx) && sameHypsF(a.hyps, b.hyps) && deepEqual(a.concl, b.concl);

/** A theorem: the empty context, no hypotheses. */
export const isFTheorem = (j: FJudgement): boolean => j.ctx.length === 0 && j.hyps.length === 0;

export const emptyFlat = (sig: Signature): FDerivation =>
  ({ format: 'qml-flat-derivation', version: 1, signature: sig, lines: [] });
