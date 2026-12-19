/**
 * `W`: weakening (Lean `use`, with `Ctx.Inc`): the same conclusion in a larger context: more nodes,
 * variables and hypotheses.  `Wt` weakens a term line (Lean `Term.wkTo`): more nodes and variables.
 */
import { frozenOf, hasHyp, type Hyp, type NotePart, type TermJudgement, type View } from '../core/line';
import { sortNodes, type Tree } from '../core/tree';
import { sortVars } from '../core/vars';
import { wfTermProblem } from '../core/wf';
import { checkCtx, fail, need, type Rule } from './rule';

/** The larger view: every node and variable kept; what is new, for the note. */
function larger(L: View, tree: Tree, vars: string[]): { newNodes: number[]; newVars: string[] } {
  const lost = L.tree.find((n) => !tree.includes(n));
  if (lost !== undefined) fail(`weakening keeps every node: ${lost} is missing`);
  const lostV = L.vars.find((x) => !vars.includes(x));
  if (lostV !== undefined) fail(`weakening keeps every variable: ${lostV} is missing`);
  return { newNodes: tree.filter((n) => !L.tree.includes(n)), newVars: vars.filter((x) => !L.vars.includes(x)) };
}

function addedNote(newNodes: number[], newVars: string[], frozen: number[] = []): NotePart[] {
  const parts = [...newNodes.map((n) => `${frozen.includes(n) ? 'frozen ' : ''}node ${n}`),
    ...newVars.map((x) => `variable ${x}`)];
  return parts.length ? ['adding ' + parts.join(', ')] : ['adding '];
}

export const weaken: Rule<{ tree: Tree; vars?: string[]; hyps: Hyp[] }> = {
  id: 'W', name: 'W', group: 'Start', premises: 1, lean: 'use',
  summary: 'Weakening: the same conclusion in a larger context (more nodes, variables, hypotheses).',
  apply(env, [L], p) {
    const tree = sortNodes(need(p.tree, 'tree')), vars = sortVars(p.vars ?? L.vars);
    const hyps = need(p.hyps, 'hypotheses');
    const { newNodes, newVars } = larger(L, tree, vars);
    const lostH = L.hyps.find((h) => !hasHyp(hyps, h));
    if (lostH) fail(`weakening keeps every hypothesis: one at ${lostH.node} is missing`);
    checkCtx(env, tree, vars, hyps);
    const newHyps = hyps.filter((h) => !hasHyp(L.hyps, h));
    if (!newNodes.length && !newVars.length && !newHyps.length)
      fail('nothing added: choose a line, a node, a variable or more hypotheses');
    const note = addedNote(newNodes, newVars);
    newHyps.forEach((h, i) =>
      note.push(newNodes.length || newVars.length || i ? ', ' : '', { f: h.f, at: h.node }, ` at ${h.node}`));
    return { tree, focus: L.focus, vars, hyps, concl: L.concl, note };
  },
};

export const weakenTerm: Rule<{ tree: Tree; vars: string[]; frozen?: number[] }, TermJudgement> = {
  id: 'Wt', name: 'W', group: 'Terms', premises: 0, terms: () => 1, lean: 'Term.wkTo',
  summary: 'Weakening a term line: the same term in a larger view (more nodes, variables; new nodes may ' +
    'be frozen, for a term\'s own branch).',
  apply(env, _prem, p, [t]) {
    const tree = sortNodes(need(p.tree, 'tree')), vars = sortVars(need(p.vars, 'variables'));
    const frozen = sortNodes(p.frozen ?? frozenOf(t));
    const { newNodes, newVars } = larger(t, tree, vars);
    // Lean `Layer.Le`: a frozen layer may grow into a thawed one, not the other way.
    const iced = frozen.find((n) => t.tree.includes(n) && !frozenOf(t).includes(n));
    if (iced !== undefined) fail(`node ${iced} is not frozen in the line, so it stays thawed`);
    checkCtx(env, tree, vars, [], frozen);
    const thawed = frozenOf(t).filter((n) => !frozen.includes(n));
    if (!newNodes.length && !newVars.length && !thawed.length) fail('nothing added: choose a line, a node or a variable');
    const p2 = wfTermProblem(env, t.term, { tree, vars, frozen }, t.focus);
    if (p2) fail(p2);
    const note = addedNote(newNodes, newVars, frozen);
    if (thawed.length) note.push(`${newNodes.length || newVars.length ? ', ' : ''}thawing ${thawed.join(', ')}`);
    return { tree, focus: t.focus, vars, ...(frozen.length ? { frozen } : {}), term: t.term, ty: t.ty, note };
  },
};
