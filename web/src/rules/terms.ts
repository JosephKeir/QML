/**
 * The term-line rules (plan §9.4), Lean's `Term` constructors at `base`: `var` (`Term.var`) and `fn`
 * (`Term.func`, through `Func.eval`).  `Wt`, weakening a term line, is in `weaken.ts`.  A term line
 * `⊢ t : base` stands in a view (a tree and its variables) at a focus, with no hypotheses.
 */
import { sameView, type TermJudgement } from '../core/line';
import { funcArity } from '../core/signature';
import { BASE, fvar } from '../core/syntax';
import { sortNodes, type Tree } from '../core/tree';
import { sortVars } from '../core/vars';
import { checkCtx, fail, need, type Rule } from './rule';

/** A start line's view (a term line has no hypotheses). */
export interface ViewParams { tree: Tree; focus: number; vars: string[] }

function startView(env: Parameters<typeof checkCtx>[0], p: Partial<ViewParams>) {
  const tree = sortNodes(need(p.tree, 'tree')), focus = need(p.focus, 'focus'), vars = sortVars(need(p.vars, 'variables'));
  checkCtx(env, tree, vars, []);
  if (!tree.includes(focus)) fail(`node ${focus} is not in the tree`);
  return { tree, focus, vars };
}

export const varT: Rule<ViewParams & { name: string }, TermJudgement> = {
  id: 'var', name: 'var', group: 'Terms', premises: 0, lean: 'Term.var',
  summary: 'A variable declared at the focus is a term there: ⊢ y : base. It starts in a view of your ' +
    'choice (a tree and its variables), which must declare y at the focus.',
  apply(env, _prem, p) {
    const v = startView(env, p), y = need(p.name, 'variable');
    const info = env.vars[y];
    if (!info) fail(`${y} is not a declared variable`);
    if (!v.vars.includes(y)) fail(`${y} is not in the view's variables`);
    if (info.node !== v.focus) fail(`${y} lives at node ${info.node}, not at the focus ${v.focus}`);
    return { ...v, term: fvar(y), ty: BASE };
  },
};

export const fnT: Rule<Partial<ViewParams> & { f: string }, TermJudgement> = {
  id: 'fn', name: 'fn', group: 'Terms', premises: 0, lean: 'Term.func',
  terms: (env, p) => funcArity(env.sig, p.f) ?? 0,
  summary: 'A function symbol applied to term lines (one per argument, all in one view, at one focus): ' +
    '⊢ f(t₁, …, tₙ) : base. A constant (n = 0) starts in a view of your choice.',
  apply(env, _prem, p, args) {
    const f = need(p.f, 'function symbol'), n = funcArity(env.sig, f);
    if (n === undefined) fail(`${f} is not a function symbol of the signature`);
    if (n === 0) return { ...startView(env, p), term: { k: 'func', f, args: [] }, ty: BASE };
    const [a] = args;
    if (args.length !== n) fail(`${f} takes ${n} argument${n === 1 ? '' : 's'}`);
    if (args.some((t) => !sameView(t, a) || t.focus !== a.focus))
      fail('the term lines must have the same tree, variables and focus: weaken one (W)');
    if (args.some((t) => t.ty.k !== 'base')) fail(`${f}'s arguments are of type base`);
    return { tree: a.tree, focus: a.focus, vars: a.vars, term: { k: 'func', f, args: args.map((t) => t.term) }, ty: BASE };
  },
};
