/**
 * The rules that start a line: `hyp` (Lean `ax`), `⊤I` (`top_intro`) and `LEM` (`lem`).  Each
 * takes its context as a parameter, so a line can start as large as the lines it will meet
 * (weakening is explicit, plan §3).
 */
import type { Hyp } from '../core/line';
import { unionHyps } from '../core/line';
import { neg, TOP, type WFF } from '../core/syntax';
import { sortNodes, type Tree } from '../core/tree';
import { checkCtx, need, wfOr, type Rule } from './rule';

export interface CtxParams { tree: Tree; focus: number; hyps: Hyp[] }

export const hyp: Rule<CtxParams & { fml: WFF }> = {
  id: 'hyp', name: 'hyp', group: 'Start', premises: 0, lean: 'ax',
  summary: 'A hypothesis at a node: the line has its focus there and concludes it. It may start in a ' +
    'larger context (more nodes, more hypotheses), ready to meet other lines.',
  apply(env, _prem, p) {
    const tree = sortNodes(need(p.tree, 'tree')), focus = need(p.focus, 'focus'), f = need(p.fml, 'formula');
    const hyps = unionHyps([{ node: focus, f }], need(p.hyps, 'hypotheses'));
    checkCtx(env, tree, hyps);
    return { tree, focus, hyps, concl: f };
  },
};

export const topI: Rule<CtxParams> = {
  id: 'topI', name: '⊤I', group: 'Start', premises: 0, lean: 'top_intro',
  summary: '⊤ at a node, in a context of your choice.',
  apply(env, _prem, p) {
    const tree = sortNodes(need(p.tree, 'tree')), focus = need(p.focus, 'focus'), hyps = need(p.hyps, 'hypotheses');
    checkCtx(env, tree, hyps);
    wfOr(env, TOP, tree, focus, 'the focus');
    return { tree, focus, hyps, concl: TOP };
  },
};

export const lem: Rule<CtxParams & { fml: WFF }> = {
  id: 'lem', name: 'LEM', group: 'Start', premises: 0, lean: 'lem',
  summary: 'φ ∨ ¬φ at a node, in a context of your choice.',
  apply(env, _prem, p) {
    const tree = sortNodes(need(p.tree, 'tree')), focus = need(p.focus, 'focus'), hyps = need(p.hyps, 'hypotheses');
    const f = need(p.fml, 'formula');
    checkCtx(env, tree, hyps);
    wfOr(env, f, tree, focus, 'φ');
    return { tree, focus, hyps, concl: { k: 'or', a: f, b: neg(f) } };
  },
};
