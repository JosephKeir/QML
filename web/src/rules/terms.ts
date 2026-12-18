/**
 * The term-line rules (plan §9.4, §10.4): Lean's `Term` constructors.  A term line `⊢ t : A` stands
 * in a view (a tree, its variables, and its frozen nodes) at a focus, with no hypotheses.
 * * `var` (`Term.var`, `Term.eta`): an address visible at the focus, of any type.
 * * `fn` (`Term.func`, through `Func.eval`): a function symbol on term lines of type ι.
 * * `()` (`Term.unit`), `pair` (`Term.pair`).
 * * `at` (`Term.atm`): a term formed at `t`, seen from a node `s` with an arrow `s → t`: `@t A`.
 * * `nu` (`Term.nutm`): a term formed with a frozen leaf `c` of the focus, closed over `c`: `ν.B`.
 * `Wt`, weakening a term line, is in `weaken.ts`.
 */
import { frozenOf, sameView, type TermJudgement } from '../core/line';
import { funcArity } from '../core/signature';
import { BASE, closeTerm, closeTy, fvar, tyNodes, type Addr, type Term } from '../core/syntax';
import { arrowWhy, leavesOf, sortNodes, type Tree } from '../core/tree';
import { sortVars } from '../core/vars';
import { termType } from '../core/wf';
import type { Env } from '../core/env';
import { checkCtx, fail, need, type Rule } from './rule';

/** A start line's view (a term line has no hypotheses); `frozen`: its frozen nodes. */
export interface ViewParams { tree: Tree; focus: number; vars: string[]; frozen?: number[] }

function startView(env: Env, p: Partial<ViewParams>) {
  const tree = sortNodes(need(p.tree, 'tree')), focus = need(p.focus, 'focus'), vars = sortVars(need(p.vars, 'variables'));
  const frozen = sortNodes(p.frozen ?? []);
  checkCtx(env, tree, vars, [], frozen);
  if (!tree.includes(focus)) fail(`node ${focus} is not in the tree`);
  return frozen.length ? { tree, focus, vars, frozen } : { tree, focus, vars };
}

/** A term's type in a view, its errors as rule errors. */
function typed(env: Env, t: Term, v: { tree: Tree; focus: number; vars: string[]; frozen?: number[] }) {
  try {
    return termType(env, t, v.tree, v.focus, v.vars, v.frozen ?? []);
  } catch (e) {
    return fail((e as Error).message);
  }
}

/** The lines must stand in one view, at one focus. */
function oneView(ts: TermJudgement[]) {
  if (ts.some((t) => !sameView(t, ts[0]) || t.focus !== ts[0].focus))
    fail('the term lines must have the same tree, variables and focus: weaken one (W)');
}

const viewOf = (t: TermJudgement) => {
  const fz = frozenOf(t);
  return fz.length ? { tree: t.tree, focus: t.focus, vars: t.vars, frozen: fz } : { tree: t.tree, focus: t.focus, vars: t.vars };
};

export const varT: Rule<ViewParams & { name?: string; addr?: Addr }, TermJudgement> = {
  id: 'var', name: 'var', group: 'Terms', premises: 0, lean: 'Term.var',
  summary: 'A variable, or an address from one (y_1, p.2, …), visible at the focus is a term there, of ' +
    'its type. It starts in a view of your choice (a tree and its variables).',
  apply(env, _prem, p) {
    const v = startView(env, p);
    const term: Term = p.addr ? { k: 'var', v: p.addr } : fvar(need(p.name, 'variable'));
    const r = (term as { v: Addr }).v.root;
    if ('free' in r) {
      const info = env.vars[r.free];
      if (!info) fail(`${r.free} is not a declared variable`);
      if (!v.vars.includes(r.free)) fail(`${r.free} is not in the view's variables`);
      if (!(term as { v: Addr }).v.steps.length && info.node !== v.focus)
        fail(`${r.free} lives at node ${info.node}, not at the focus ${v.focus}`);
    } else fail('a term line\'s variable is free');
    return { ...v, term, ty: typed(env, term, v) };
  },
};

export const fnT: Rule<Partial<ViewParams> & { f: string }, TermJudgement> = {
  id: 'fn', name: 'fn', group: 'Terms', premises: 0, lean: 'Term.func',
  terms: (env, p) => funcArity(env.sig, p.f) ?? 0,
  summary: 'A function symbol applied to term lines of type ι (one per argument, all in one view, at one ' +
    'focus): ⊢ f(t₁, …, tₙ) : ι. A constant (n = 0) starts in a view of your choice.',
  apply(env, _prem, p, args) {
    const f = need(p.f, 'function symbol'), n = funcArity(env.sig, f);
    if (n === undefined) fail(`${f} is not a function symbol of the signature`);
    if (n === 0) return { ...startView(env, p), term: { k: 'func', f, args: [] }, ty: BASE };
    if (args.length !== n) fail(`${f} takes ${n} argument${n === 1 ? '' : 's'}`);
    oneView(args);
    if (args.some((t) => t.ty.k !== 'base')) fail(`${f}'s arguments are of type ι`);
    return { ...viewOf(args[0]), term: { k: 'func', f, args: args.map((t) => t.term) }, ty: BASE };
  },
};

export const unitT: Rule<ViewParams, TermJudgement> = {
  id: 'unit', name: '()', group: 'Terms', premises: 0, lean: 'Term.unit',
  summary: 'The unit: ⊢ () : 𝟙, in a view of your choice.',
  apply(env, _prem, p) {
    return { ...startView(env, p), term: { k: 'unit' }, ty: { k: 'unit' } };
  },
};

export const pairT: Rule<Record<string, never>, TermJudgement> = {
  id: 'pair', name: 'pair', group: 'Terms', premises: 0, terms: () => 2, lean: 'Term.pair',
  summary: 'From ⊢ s : A and ⊢ t : B in one view, at one focus: ⊢ ⟨s, t⟩ : A × B.',
  apply(_env, _prem, _p, [a, b]) {
    oneView([a, b]);
    return { ...viewOf(a), term: { k: 'pair', a: a.term, b: b.term }, ty: { k: 'prod', a: a.ty, b: b.ty } };
  },
};

export const atT: Rule<{ source: number }, TermJudgement> = {
  id: 'atT', name: 'atm', group: 'Terms', premises: 0, terms: () => 1, lean: 'Term.atm',
  summary: 'From ⊢ u : A with the focus at t, and a node s with an arrow s → t: ⊢ @t u : @t A, the ' +
    'focus at s.',
  apply(env, _prem, p, [u]) {
    const s = need(p.source, 'source'), t = u.focus;
    if (!u.tree.includes(s)) fail(`node ${s} is not in the tree`);
    const why = arrowWhy(u.tree, env.reg, env.sys, s, t, new Set(frozenOf(u)));
    if (!why) fail(`no arrow ${s} → ${t} in this system`);
    return { ...viewOf(u), focus: s, term: { k: 'atm', t: { free: t }, b: u.term },
      ty: { k: 'at', w: { free: t }, a: u.ty } };
  },
};

export const nuT: Rule<{ leaf: number }, TermJudgement> = {
  id: 'nuT', name: 'nutm', group: 'Terms', premises: 0, terms: () => 1, lean: 'Term.nutm',
  summary: 'From ⊢ u : B with a frozen leaf c, a child of the focus (the term\'s own branch): ⊢ ν. u : ν.B, ' +
    'c closed (c becomes ▢0). □c is ν. @▢0 c.',
  apply(env, _prem, p, [u]) {
    const c = need(p.leaf, 'leaf'), fz = frozenOf(u);
    if (!leavesOf(u.tree, env.reg).includes(c)) fail(`${c} is not a leaf of the tree (other than the root)`);
    if (env.reg[c] !== u.focus) fail(`${c} is not a child of the focus ${u.focus}`);
    if (!fz.includes(c)) fail(`${c} is not frozen: a term's own branch is (weaken with it frozen)`);
    const x = u.vars.find((v) => env.vars[v]?.node === c || (env.vars[v] && tyNodes(env.vars[v].ty).has(c)));
    if (x !== undefined) fail(`the variable ${x} lives at ${c} or its type mentions it`);
    const rest = fz.filter((n) => n !== c);
    const view = { tree: u.tree.filter((n) => n !== c), focus: u.focus, vars: u.vars };
    return { ...(rest.length ? { ...view, frozen: rest } : view), term: { k: 'nutm', b: closeTerm(u.term, c) },
      ty: { k: 'nu', b: closeTy(u.ty, c) }, note: [`closing ${c}`] };
  },
};
