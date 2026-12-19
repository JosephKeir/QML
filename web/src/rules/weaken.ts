/**
 * `W`: weakening (Lean `use`, with `Ctx.Inc`): the same conclusion in a larger context: more nodes,
 * variables, openings and hypotheses.  `Wt` weakens a term line (Lean `Term.wkTo`): more nodes,
 * variables and openings.
 */
import {
  extras, frozenOf, hasHyp, openedOf, sortOpened, type Hyp, type NotePart, type TermJudgement, type View,
} from '../core/line';
import { deepEqual, type Addr } from '../core/syntax';
import { sortNodes, type Tree } from '../core/tree';
import { printAddr } from '../notation/print';
import { sortVars } from '../core/vars';
import { wfTermProblem } from '../core/wf';
import { checkCtx, fail, need, type Rule } from './rule';

const ctext = (y: Addr) => printAddr(y, { abbrev: true, html: false });

/** The larger view: every node, variable and opening kept; what is new, for the note. */
function larger(L: View, tree: Tree, vars: string[], opened: Addr[]) {
  const lost = L.tree.find((n) => !tree.includes(n));
  if (lost !== undefined) fail(`weakening keeps every node: ${lost} is missing`);
  const lostV = L.vars.find((x) => !vars.includes(x));
  if (lostV !== undefined) fail(`weakening keeps every variable: ${lostV} is missing`);
  const has = (ys: Addr[], y: Addr) => ys.some((z) => deepEqual(z, y));
  const lostO = openedOf(L).find((y) => !has(opened, y));
  if (lostO) fail(`weakening keeps every opening: ${ctext(lostO)} is missing`);
  return { newNodes: tree.filter((n) => !L.tree.includes(n)), newVars: vars.filter((x) => !L.vars.includes(x)),
    newOpened: opened.filter((y) => !has(openedOf(L), y)) };
}

function addedNote(newNodes: number[], newVars: string[], newOpened: Addr[], frozen: number[] = []): NotePart[] {
  const parts = [...newNodes.map((n) => `${frozen.includes(n) ? 'frozen ' : ''}node ${n}`),
    ...newVars.map((x) => `variable ${x}`), ...newOpened.map((y) => `opening ${ctext(y)}`)];
  return parts.length ? ['adding ' + parts.join(', ')] : ['adding '];
}

export const weaken: Rule<{ tree: Tree; vars?: string[]; hyps: Hyp[]; opened?: Addr[] }> = {
  id: 'W', name: 'W', group: 'Start', premises: 1, lean: 'use',
  summary: 'Weakening: the same conclusion in a larger context (more nodes, variables, openings, ' +
    'hypotheses).',
  apply(env, [L], p) {
    const tree = sortNodes(need(p.tree, 'tree')), vars = sortVars(p.vars ?? L.vars);
    const opened = sortOpened(p.opened ?? openedOf(L));
    const hyps = need(p.hyps, 'hypotheses');
    const { newNodes, newVars, newOpened } = larger(L, tree, vars, opened);
    const lostH = L.hyps.find((h) => !hasHyp(hyps, h));
    if (lostH) fail(`weakening keeps every hypothesis: one at ${lostH.node} is missing`);
    const P = { tree, vars, ...extras([], opened) };
    checkCtx(env, P, hyps);
    const newHyps = hyps.filter((h) => !hasHyp(L.hyps, h));
    if (!newNodes.length && !newVars.length && !newOpened.length && !newHyps.length)
      fail('nothing added: choose a line, a node, a variable, an opening or more hypotheses');
    const note = addedNote(newNodes, newVars, newOpened);
    newHyps.forEach((h, i) => note.push(newNodes.length || newVars.length || newOpened.length || i ? ', ' : '',
      { f: h.f, at: h.node }, ` at ${h.node}`));
    return { ...P, focus: L.focus, hyps, concl: L.concl, note };
  },
};

export const weakenTerm: Rule<{ tree: Tree; vars: string[]; frozen?: number[]; opened?: Addr[] }, TermJudgement> = {
  id: 'Wt', name: 'W', group: 'Terms', premises: 0, terms: () => 1, lean: 'Term.wkTo',
  summary: 'Weakening a term line: the same term in a larger view (more nodes, variables, openings; new ' +
    'nodes may be frozen, for a term\'s own branch).',
  apply(env, _prem, p, [t]) {
    const tree = sortNodes(need(p.tree, 'tree')), vars = sortVars(need(p.vars, 'variables'));
    const frozen = sortNodes(p.frozen ?? frozenOf(t)), opened = sortOpened(p.opened ?? openedOf(t));
    const { newNodes, newVars, newOpened } = larger(t, tree, vars, opened);
    // Lean `Layer.Le`: a frozen layer may grow into a thawed one, not the other way.
    const iced = frozen.find((n) => t.tree.includes(n) && !frozenOf(t).includes(n));
    if (iced !== undefined) fail(`node ${iced} is not frozen in the line, so it stays thawed`);
    const P = { tree, vars, ...extras(frozen, opened) };
    checkCtx(env, P, []);
    const thawed = frozenOf(t).filter((n) => !frozen.includes(n));
    if (!newNodes.length && !newVars.length && !newOpened.length && !thawed.length)
      fail('nothing added: choose a line, a node, a variable or an opening');
    const p2 = wfTermProblem(env, t.term, P, t.focus);
    if (p2) fail(p2);
    const note = addedNote(newNodes, newVars, newOpened, frozen);
    if (thawed.length) note.push(`${newNodes.length || newVars.length || newOpened.length ? ', ' : ''}thawing ${thawed.join(', ')}`);
    return { ...P, focus: t.focus, term: t.term, ty: t.ty, note };
  },
};
