/** `W`: weakening (Lean `use`, with `Ctx.Inc`): the same conclusion in a larger context. */
import { hasHyp, type Hyp, type NotePart } from '../core/line';
import { sortNodes, type Tree } from '../core/tree';
import { checkCtx, fail, need, type Rule } from './rule';

export const weaken: Rule<{ tree: Tree; hyps: Hyp[] }> = {
  id: 'W', name: 'W', group: 'Start', premises: 1, lean: 'use',
  summary: 'Weakening: the same conclusion in a larger context (more nodes, more hypotheses).',
  apply(env, [L], p) {
    const tree = sortNodes(need(p.tree, 'tree')), hyps = need(p.hyps, 'hypotheses');
    const lost = L.tree.find((n) => !tree.includes(n));
    if (lost !== undefined) fail(`weakening keeps every node: ${lost} is missing`);
    const lostH = L.hyps.find((h) => !hasHyp(hyps, h));
    if (lostH) fail(`weakening keeps every hypothesis: one at ${lostH.node} is missing`);
    checkCtx(env, tree, hyps);
    const newNodes = tree.filter((n) => !L.tree.includes(n));
    const newHyps = hyps.filter((h) => !hasHyp(L.hyps, h));
    if (!newNodes.length && !newHyps.length) fail('nothing added: choose a line, a node or more hypotheses');
    const note: NotePart[] = ['adding '];
    newNodes.forEach((n, i) => note.push(`${i ? ', ' : ''}node ${n}`));
    newHyps.forEach((h, i) => note.push(newNodes.length || i ? ', ' : '', { f: h.f, at: h.node }, ` at ${h.node}`));
    return { tree, focus: L.focus, hyps, concl: L.concl, note };
  },
};
