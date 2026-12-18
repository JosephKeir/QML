/**
 * The rules that start a line: `hyp` (Lean `ax`), `⊤I` (`top_intro`) and `LEM` (`lem`).  Each
 * takes its context as a parameter, so a line can start as large as the lines it will meet
 * (weakening is explicit, plan §3).
 */
import type { Hyp } from '../core/line';
import { unionHyps } from '../core/line';
import { neg, TOP, type WFF } from '../core/syntax';
import { sortNodes, type Tree } from '../core/tree';
import { sortVars } from '../core/vars';
import { checkCtx, need, wfOr, type Rule } from './rule';

/** A start line's context.  `vars` may be absent in files saved before stage 2. */
export interface CtxParams { tree: Tree; focus: number; vars?: string[]; hyps: Hyp[] }

export const hyp: Rule<CtxParams & { fml: WFF }> = {
  id: 'hyp', name: 'hyp', group: 'Start', premises: 0, lean: 'ax',
  summary: 'A hypothesis at a node: the line has its focus there and concludes it. It may start in a ' +
    'larger context (more nodes, more hypotheses), ready to meet other lines.',
  apply(env, _prem, p) {
    const tree = sortNodes(need(p.tree, 'tree')), focus = need(p.focus, 'focus'), f = need(p.fml, 'formula');
    const vars = sortVars(p.vars ?? []);
    const hyps = unionHyps([{ node: focus, f }], need(p.hyps, 'hypotheses'));
    checkCtx(env, tree, vars, hyps);
    return { tree, focus, vars, hyps, concl: f };
  },
};

export const topI: Rule<CtxParams> = {
  id: 'topI', name: '⊤I', group: 'Start', premises: 0, lean: 'top_intro',
  summary: '⊤ at a node, in a context of your choice.',
  apply(env, _prem, p) {
    const tree = sortNodes(need(p.tree, 'tree')), focus = need(p.focus, 'focus'), hyps = need(p.hyps, 'hypotheses');
    const vars = sortVars(p.vars ?? []);
    checkCtx(env, tree, vars, hyps);
    wfOr(env, TOP, { tree, vars }, focus, 'the focus');
    return { tree, focus, vars, hyps, concl: TOP };
  },
};

export const lem: Rule<CtxParams & { fml: WFF }> = {
  id: 'lem', name: 'LEM', group: 'Start', premises: 0, lean: 'lem',
  summary: 'φ ∨ ¬φ at a node, in a context of your choice.',
  apply(env, _prem, p) {
    const tree = sortNodes(need(p.tree, 'tree')), focus = need(p.focus, 'focus'), hyps = need(p.hyps, 'hypotheses');
    const f = need(p.fml, 'formula');
    const vars = sortVars(p.vars ?? []);
    checkCtx(env, tree, vars, hyps);
    wfOr(env, f, { tree, vars }, focus, 'φ');
    return { tree, focus, vars, hyps, concl: { k: 'or', a: f, b: neg(f) } };
  },
};
