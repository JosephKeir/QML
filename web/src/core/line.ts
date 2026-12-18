/**
 * Lines and derivations.  A line is a judgement (a tree sequent: tree, hypotheses at places of the
 * tree as in Lean's `HypAt`, the focus, the conclusion) together with how it was obtained: the rule,
 * the lines it cites (in the order the rule takes them) and the rule's parameters.  Parameters are
 * concrete and serialisable, so a saved derivation can be rechecked line by line.
 */
import type { Signature } from './signature';
import { deepEqual, type WFF } from './syntax';
import type { ModalSys } from './system';
import { sameTree, type Registry, type Tree } from './tree';

/** A hypothesis at a node. */
export interface Hyp { node: number; f: WFF }

/** A note part: text, or a formula read at a node. */
export type NotePart = string | { f: WFF; at: number };

export interface Judgement {
  tree: Tree;
  focus: number;
  hyps: Hyp[];
  concl: WFF;
  /** The move the rule made, drawn as an arrow. */
  arrow?: [number, number];
  note?: NotePart[];
}

export interface Line extends Judgement {
  rule: string;
  /** Cited lines, 0-based, in the order the rule takes them. */
  cites: number[];
  params: Record<string, unknown>;
  /** On the last line of a derived rule's expansion: the derived rule, the lines it cites, its
   *  parameters, and where its expansion starts (lines `start` to this one). */
  macro?: MacroInfo;
}

export interface MacroInfo {
  rule: string;
  cites: number[];
  params: Record<string, unknown>;
  start: number;
  /** What to say when the steps are hidden (presentation only). */
  note?: NotePart[];
}

export interface Derivation {
  format: 'qml-v14-derivation';
  version: 1;
  signature: Signature;
  system: ModalSys;
  registry: Registry;
  lines: Line[];
}

/* ---------------------------------------------------------------- hypotheses */

export const sameHyp = (a: Hyp, b: Hyp): boolean => a.node === b.node && deepEqual(a.f, b.f);
export const hasHyp = (hs: Hyp[], h: Hyp): boolean => hs.some((x) => sameHyp(x, h));

/** Union, keeping the first occurrence (hypotheses form a set). */
export function unionHyps(...lists: Hyp[][]): Hyp[] {
  const out: Hyp[] = [];
  for (const h of lists.flat()) if (!hasHyp(out, h)) out.push(h);
  return out;
}
export const sameHyps = (a: Hyp[], b: Hyp[]): boolean =>
  a.every((h) => hasHyp(b, h)) && b.every((h) => hasHyp(a, h));

/** The same context: tree and hypotheses (rules with several premises need it). */
export const sameCtx = (a: Judgement, b: Judgement): boolean =>
  sameTree(a.tree, b.tree) && sameHyps(a.hyps, b.hyps);

/** The same judgement (the arrow and note are presentation). */
export const sameJudgement = (a: Judgement, b: Judgement): boolean =>
  sameCtx(a, b) && a.focus === b.focus && deepEqual(a.concl, b.concl);

/** A theorem: the root alone, no hypotheses. */
export const isTheorem = (j: Judgement): boolean => j.tree.length === 1 && j.hyps.length === 0;
