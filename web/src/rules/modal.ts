/** The modal rules: `ν` and `@` in and out (Lean `nu_intro`, `nu_elim`, `goto_intro`, `goto_elim`),
 *  D's rule (`D_open`), and `◇⁰` in and out (stage 4a: `opn_intro`, `opn_elim`). */
import {
  openedOf, placeOf, sameHyps, sameView, unionHyps, type Hyp, type Judgement,
} from '../core/line';
import {
  closeAt, deepEqual, freeNodes, isBnd, mapAddrRefs, openAt, tyNodes, type Addr,
} from '../core/syntax';
import { printAddr } from '../notation/print';
import { arrowWhy, leavesOf, type Registry } from '../core/tree';
import type { VarRegistry } from '../core/vars';
import { fail, need, wfOr, type Rule } from './rule';

/** The nodes an address mentions. */
export function addrNodes(a: Addr): Set<number> {
  const s = new Set<number>();
  mapAddrRefs(a, (r) => {
    if ('free' in r) s.add(r.free);
    return r;
  });
  return s;
}
const contentText = (y: Addr) => printAddr(y, { abbrev: true, html: false });

/** Why leaf `c` cannot be closed (or, for D, removed), or ''.  Lean's premise context has a new,
 *  empty layer at `c`: no hypotheses there and no variables declared there. */
export function leafProblem(L: Judgement, reg: Registry, c: number, forD: boolean, vars: VarRegistry): string {
  if (!leavesOf(L.tree, reg).includes(c)) return `${c} is not a leaf of the tree (other than the root)`;
  if (c === L.focus) return `the focus is at ${c}`;
  const x = L.vars.find((v) => vars[v]?.node === c);
  if (x !== undefined) return `the variable ${x} lives at ${c}`;
  const y = L.vars.find((v) => vars[v] && tyNodes(vars[v].ty).has(c));
  if (y !== undefined) return `the type of ${y} mentions ${c}`;
  const o = openedOf(L).find((z) => addrNodes(z).has(c));
  if (o) return `the opened ${contentText(o)} ${addrNodes({ ...o, steps: o.steps.slice(0, -1) }).has(c) ? 'mentions' : 'lives at'} ${c}`;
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
      ...placeOf(L), tree: L.tree.filter((x) => x !== c), focus: L.focus, hyps: L.hyps,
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
    return { ...placeOf(L), focus: L.focus, hyps: L.hyps, concl: openAt(L.concl.b, l), arrow: [m, l],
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
    return { ...placeOf(L), focus: s, hyps: L.hyps, concl: { k: 'goto', t: { free: t }, b: L.concl },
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
    return { ...placeOf(L), focus: t, hyps: L.hyps, concl: L.concl.b, arrow: [L.focus, t],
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
    return { ...placeOf(L), tree: L.tree.filter((x) => x !== c), focus: L.focus, hyps: L.hyps, concl: L.concl,
      note: [`removing ${c}`] };
  },
};

export const opnI: Rule<{ y: Addr }> = {
  id: 'opnI', name: '◇⁰I', group: 'Modal', premises: 1, lean: 'opn_intro',
  summary: 'From ⊢ φ in a context where the content y is opened: ⊢ ◇⁰_y φ (y is present where it lives, ' +
    'and φ holds with it). The context keeps the opening.',
  apply(_env, [L], p) {
    const y = need(p.y, 'the content');
    if (!openedOf(L).some((z) => deepEqual(z, y)))
      fail(`${contentText(y)} is not opened in the line's context (open it with W, or by ◇⁰E)`);
    return { ...placeOf(L), focus: L.focus, hyps: L.hyps, concl: { k: 'opn', y, b: L.concl },
      note: [`${contentText(y)} present`] };
  },
};

/** `◇⁰E`'s two premises, the `◇⁰` line first: why they do not fit, or ''. */
function opnEFit(M: Judgement, N: Judgement): string {
  if (M.concl.k !== 'opn') return 'needs ⊢ ◇⁰_y φ';
  const { y, b: phi } = M.concl;
  if (M.focus !== N.focus) return 'the lines must have the same focus';
  const opened = [...openedOf(M), y];
  if (!sameView(N, { ...M, opened })) return `the second line's context must be the ◇⁰ line's with ${contentText(y)} opened`;
  if (!sameHyps(N.hyps, unionHyps(M.hyps, [{ node: M.focus, f: phi }])))
    return 'the second line\'s hypotheses must be the ◇⁰ line\'s, with φ assumed at the focus';
  return '';
}

export const opnE: Rule<Record<string, never>> = {
  id: 'opnE', name: '◇⁰E', group: 'Modal', premises: 2, lean: 'opn_elim',
  summary: 'From ⊢ ◇⁰_y φ, and ⊢ χ with y opened and φ assumed at the focus (the same context otherwise): ' +
    '⊢ χ, if χ makes sense without y opened. The lines may be cited in either order.',
  apply(env, [a, b]) {
    const ab = opnEFit(a, b), ba = opnEFit(b, a);
    const [M, N, why] = !ab ? [a, b, ab] : [b, a, ba];
    if (why) return fail(a.concl.k === 'opn' ? ab : why);
    if (M.concl.k !== 'opn') return fail('needs ⊢ ◇⁰_y φ');
    wfOr(env, N.concl, M, M.focus, `χ without ${contentText(M.concl.y)} opened`);
    return { ...placeOf(M), focus: M.focus, hyps: M.hyps, concl: N.concl,
      note: ['discharging ', { f: M.concl.b, at: M.focus }, ` and closing ${contentText(M.concl.y)}`] };
  },
};
