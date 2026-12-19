/**
 * Lines and derivations.  A line is a judgement together with how it was obtained: the rule, the
 * lines it cites (in the order the rule takes them) and the rule's parameters.  Parameters are
 * concrete and serialisable, so a saved derivation can be rechecked line by line.
 *
 * Two kinds of judgement (plan §9.4):
 * * a formula line, a tree sequent: tree, the context's variables, hypotheses at places of the
 *   tree as in Lean's `HypAt`, the focus, the conclusion;
 * * a term line, `⊢ t : A` at the focus of a view: tree and variables, no hypotheses (Lean's
 *   `Term σ V A` depends on the view only).
 */
import type { Signature } from './signature';
import { deepEqual, type Addr, type Term, type Ty, type WFF } from './syntax';
import type { ModalSys } from './system';
import { sameTree, sortNodes, type Registry, type Tree } from './tree';
import { sameVars, type VarRegistry } from './vars';

/** A hypothesis at a node. */
export interface Hyp { node: number; f: WFF }

/** A note part: text, or a formula read at a node. */
export type NotePart = string | { f: WFF; at: number };

/** Where a judgement stands: a tree, the context's free variables (a set), the focus.  A term
 *  line's tree may have *frozen* nodes (stage 3: a term's own `ν`, moved into and not out of);
 *  a formula line's never has (Lean's contexts are thawed).  Either may have *opened* possible
 *  contents (stage 4a: `o⦃t⦄`, a set; Lean `Layer.opened`, at the layer of `t`), values there. */
export interface View {
  tree: Tree;
  focus: number;
  vars: string[];
  frozen?: number[];
  opened?: Addr[];
}

/** A view's frozen nodes, sorted. */
export const frozenOf = (v: View): number[] => sortNodes(v.frozen ?? []);

/** A set of opened contents, without repeats, in a fixed order. */
export function sortOpened(ys: Iterable<Addr>): Addr[] {
  const m = new Map<string, Addr>();
  for (const y of ys) m.set(JSON.stringify(y), y);
  return [...m.entries()].sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0)).map(([, y]) => y);
}
/** A view's opened contents, in a fixed order. */
export const openedOf = (v: View): Addr[] => sortOpened(v.opened ?? []);
/** The node a content lives at: its last step's. */
export function contentNode(y: Addr): number | undefined {
  const st = y.steps[y.steps.length - 1];
  return st?.k === 'dia' && 'free' in st.w ? st.w.free : undefined;
}
/** The optional view fields, present only when non-empty (saved files stay as they were). */
export function extras(frozen: number[], opened: Addr[]): { frozen?: number[]; opened?: Addr[] } {
  return { ...(frozen.length ? { frozen } : {}), ...(opened.length ? { opened } : {}) };
}
/** A view without its focus: tree, variables, and its frozen nodes and openings if it has any.
 *  Rules build their conclusions from it, so nothing of the context is dropped. */
export const placeOf = (v: View): { tree: Tree; vars: string[]; frozen?: number[]; opened?: Addr[] } =>
  ({ tree: v.tree, vars: v.vars, ...extras(frozenOf(v), openedOf(v)) });

/** A formula line's judgement. */
export interface Judgement extends View {
  hyps: Hyp[];
  concl: WFF;
  /** The move the rule made, drawn as an arrow. */
  arrow?: [number, number];
  note?: NotePart[];
}

/** A term line's judgement: `⊢ term : ty` at the focus. */
export interface TermJudgement extends View {
  term: Term;
  ty: Ty;
  note?: NotePart[];
}

export type AnyJudgement = Judgement | TermJudgement;
export const isTermJ = (j: AnyJudgement): j is TermJudgement => 'term' in j;

/** How a line was obtained. */
export interface LineInfo {
  rule: string;
  /** Cited lines, 0-based, in the order the rule takes them. */
  cites: number[];
  params: Record<string, unknown>;
  /** On the last line of a derived rule's expansion: the derived rule, the lines it cites, its
   *  parameters, and where its expansion starts (lines `start` to this one). */
  macro?: MacroInfo;
}

export type FormulaLine = Judgement & LineInfo;
export type TermLine = TermJudgement & LineInfo;
export type Line = FormulaLine | TermLine;
export const isTermLine = (L: Line): L is TermLine => 'term' in L;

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
  /** 2: stage 2 (variables).  Version-1 files load, upgraded (`serialize.ts`). */
  version: 2;
  signature: Signature;
  system: ModalSys;
  registry: Registry;
  variables: VarRegistry;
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

/** The same tree, variables, frozen nodes and opened contents (Lean: the same layers). */
export const sameView = (a: View, b: View): boolean => sameTree(a.tree, b.tree) && sameVars(a.vars, b.vars) &&
  sameTree(frozenOf(a), frozenOf(b)) && deepEqual(openedOf(a), openedOf(b));

/** The same context: tree, variables and hypotheses (rules with several premises need it). */
export const sameCtx = (a: Judgement, b: Judgement): boolean => sameView(a, b) && sameHyps(a.hyps, b.hyps);

/** The same judgement (the arrow and note are presentation). */
export function sameJudgement(a: AnyJudgement, b: AnyJudgement): boolean {
  if (isTermJ(a) || isTermJ(b)) {
    return isTermJ(a) && isTermJ(b) && sameView(a, b) && a.focus === b.focus && deepEqual(a.term, b.term) &&
      deepEqual(a.ty, b.ty);
  }
  return sameCtx(a, b) && a.focus === b.focus && deepEqual(a.concl, b.concl);
}

/** A theorem: the root alone, no variables, no hypotheses. */
export const isTheorem = (j: AnyJudgement): boolean =>
  !isTermJ(j) && j.tree.length === 1 && j.vars.length === 0 && j.hyps.length === 0;
