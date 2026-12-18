/** The modal rules: `ν` and `@` in and out (Lean `nu_intro`, `nu_elim`, `goto_intro`, `goto_elim`),
 *  and D's rule (`D_open`). */
import type { Hyp, Judgement } from '../core/line';
import { closeAt, freeNodes, isBnd, openAt, tyNodes } from '../core/syntax';
import { arrowWhy, leavesOf, type Registry } from '../core/tree';
import type { VarRegistry } from '../core/vars';
import { fail, need, type Rule } from './rule';

/** Why leaf `c` cannot be closed (or, for D, removed), or ''.  Lean's premise context has a new,
 *  empty layer at `c`: no hypotheses there and no variables declared there. */
export function leafProblem(L: Judgement, reg: Registry, c: number, forD: boolean, vars: VarRegistry): string {
  if (!leavesOf(L.tree, reg).includes(c)) return `${c} is not a leaf of the tree (other than the root)`;
  if (c === L.focus) return `the focus is at ${c}`;
  const x = L.vars.find((v) => vars[v]?.node === c);
  if (x !== undefined) return `the variable ${x} lives at ${c}`;
  const y = L.vars.find((v) => vars[v] && tyNodes(vars[v].ty).has(c));
  if (y !== undefined) return `the type of ${y} mentions ${c}`;
  if (L.hyps.some((h: Hyp) => h.node === c)) return `a hypothesis sits at ${c}`;
  if (L.hyps.some((h: Hyp) => freeNodes(h.f).has(c))) return `a hypothesis mentions ${c}`;
  if (forD && freeNodes(L.concl).has(c)) return `the conclusion mentions ${c}`;
  return '';
}

export const nuI: Rule<{ leaf: number }> = {
  id: 'nuI', name: 'νI', group: 'Modal', premises: 1, lean: 'nu_intro',
  summary: 'A leaf c, a child of m, is closed into ν_m: c becomes ▢0 and the focus stays. The focus ' +
    'may not be c, and no hypothesis or variable may sit at c, nor a hypothesis mention it.',
  apply(env, [L], p) {
    const c = need(p.leaf, 'leaf');
    const why = leafProblem(L, env.reg, c, false, env.vars);
    if (why) fail(`cannot close ${c}: ${why}`);
    const m = env.reg[c] as number;
    return {
      tree: L.tree.filter((x) => x !== c), focus: L.focus, vars: L.vars, hyps: L.hyps,
      concl: { k: 'nu', m: { free: m }, b: closeAt(L.concl, c) }, note: [`closing ${c}`],
    };
  },
};

export const nuE: Rule<{ target: number }> = {
  id: 'nuE', name: 'νE', group: 'Modal', premises: 1, lean: 'nu_elim',
  summary: 'From ⊢ ν_m φ and a node l of the tree with an arrow m → l (the system decides which): φ at l.',
  apply(env, [L], p) {
    if (L.concl.k !== 'nu') fail('needs ⊢ ν_m φ (or □φ)');
    if (isBnd(L.concl.m)) fail('ν_m with m bound');
    const m = L.concl.m.free, l = need(p.target, 'target');
    if (!L.tree.includes(l)) fail(`node ${l} is not in the tree: weaken the line (W)`);
    const why = arrowWhy(L.tree, env.reg, env.sys, m, l);
    if (!why) fail(`no arrow ${m} → ${l} in this system`);
    return { tree: L.tree, focus: L.focus, vars: L.vars, hyps: L.hyps, concl: openAt(L.concl.b, l), arrow: [m, l],
      note: [`${m} → ${l} (${why})`] };
  },
};

export const gotoI: Rule<{ source: number }> = {
  id: 'gotoI', name: '@I', group: 'Modal', premises: 1, lean: 'goto_intro',
  summary: 'A line focused at t gives ⊢ @t φ at a node s of the tree with an arrow s → t.',
  apply(env, [L], p) {
    const s = need(p.source, 'source'), t = L.focus;
    if (!L.tree.includes(s)) fail(`node ${s} is not in the tree`);
    const why = arrowWhy(L.tree, env.reg, env.sys, s, t);
    if (!why) fail(`no arrow ${s} → ${t} in this system`);
    return { tree: L.tree, focus: s, vars: L.vars, hyps: L.hyps, concl: { k: 'goto', t: { free: t }, b: L.concl },
      arrow: [s, t], note: [`${s} → ${t} (${why})`] };
  },
};

export const gotoE: Rule<Record<string, never>> = {
  id: 'gotoE', name: '@E', group: 'Modal', premises: 1, lean: 'goto_elim',
  summary: 'From ⊢ @t φ: the focus moves to t, ⊢ φ.',
  apply(env, [L]) {
    if (L.concl.k !== 'goto') fail('needs ⊢ @t φ');
    if (isBnd(L.concl.t)) fail('@t with t bound');
    const t = L.concl.t.free;
    const why = arrowWhy(L.tree, env.reg, env.sys, L.focus, t);
    if (!why) fail(`no arrow ${L.focus} → ${t} in this system`);
    return { tree: L.tree, focus: t, vars: L.vars, hyps: L.hyps, concl: L.concl.b, arrow: [L.focus, t],
      note: [`${L.focus} → ${t} (${why})`] };
  },
};

export const dRule: Rule<{ leaf: number }> = {
  id: 'D', name: 'D', group: 'Modal', premises: 1, gate: 'D', lean: 'D_open',
  summary: 'With D: a leaf c that the line does not mention, and not the focus, is removed (every node ' +
    'has a successor).',
  apply(env, [L], p) {
    if (!env.sys.D) fail('rule D needs D');
    const c = need(p.leaf, 'leaf');
    const why = leafProblem(L, env.reg, c, true, env.vars);
    if (why) fail(`cannot remove ${c}: ${why}`);
    return { tree: L.tree.filter((x) => x !== c), focus: L.focus, vars: L.vars, hyps: L.hyps, concl: L.concl,
      note: [`removing ${c}`] };
  },
};
