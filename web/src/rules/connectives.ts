/** The connective rules (Lean `and_intro` … `bot_elim`), each keeping its premises' context. */
import { sameCtx, hasHyp, type Judgement } from '../core/line';
import { sameWFF, type WFF } from '../core/syntax';
import { fail, need, wfOr, type Rule } from './rule';

/** Rules with several premises take one context: the same tree, hypotheses and focus. */
function oneContext(a: Judgement, b: Judgement): void {
  if (!sameCtx(a, b))
    fail('the lines must have the same tree and hypotheses: weaken one (W), or start it in a larger context');
  if (a.focus !== b.focus) fail('the lines must have the same focus');
}
const keep = (L: Judgement, concl: WFF): Judgement => ({ tree: L.tree, focus: L.focus, hyps: L.hyps, concl });

export const andI: Rule<Record<string, never>> = {
  id: 'andI', name: '∧I', group: 'Connectives', premises: 2, lean: 'and_intro',
  summary: 'From ⊢ φ and ⊢ ψ (same tree, hypotheses and focus): ⊢ φ ∧ ψ.',
  apply(_env, [a, b]) {
    oneContext(a, b);
    return keep(a, { k: 'and', a: a.concl, b: b.concl });
  },
};

export const andE1: Rule<Record<string, never>> = {
  id: 'andE1', name: '∧E₁', group: 'Connectives', premises: 1, lean: 'and_elim1',
  summary: 'From ⊢ φ ∧ ψ: ⊢ φ.',
  apply(_env, [L]) {
    if (L.concl.k !== 'and') fail('needs ⊢ φ ∧ ψ');
    return keep(L, L.concl.a);
  },
};

export const andE2: Rule<Record<string, never>> = {
  id: 'andE2', name: '∧E₂', group: 'Connectives', premises: 1, lean: 'and_elim2',
  summary: 'From ⊢ φ ∧ ψ: ⊢ ψ.',
  apply(_env, [L]) {
    if (L.concl.k !== 'and') fail('needs ⊢ φ ∧ ψ');
    return keep(L, L.concl.b);
  },
};

export const orI1: Rule<{ fml: WFF }> = {
  id: 'orI1', name: '∨I₁', group: 'Connectives', premises: 1, lean: 'or_intro1',
  summary: 'From ⊢ φ, and a formula ψ: ⊢ φ ∨ ψ.',
  apply(env, [L], p) {
    const f = need(p.fml, 'ψ');
    wfOr(env, f, L.tree, L.focus, 'ψ');
    return keep(L, { k: 'or', a: L.concl, b: f });
  },
};

export const orI2: Rule<{ fml: WFF }> = {
  id: 'orI2', name: '∨I₂', group: 'Connectives', premises: 1, lean: 'or_intro2',
  summary: 'From ⊢ ψ, and a formula φ: ⊢ φ ∨ ψ.',
  apply(env, [L], p) {
    const f = need(p.fml, 'φ');
    wfOr(env, f, L.tree, L.focus, 'φ');
    return keep(L, { k: 'or', a: f, b: L.concl });
  },
};

export const impI: Rule<{ fml: WFF }> = {
  id: 'impI', name: '→I', group: 'Connectives', premises: 1, lean: 'imp_intro',
  summary: 'From ⊢ ψ: ⊢ φ → ψ, discharging the hypothesis φ at the focus (if it is there).',
  apply(env, [L], p) {
    const f = need(p.fml, 'φ');
    wfOr(env, f, L.tree, L.focus, 'φ');
    const h = { node: L.focus, f };
    const hyps = L.hyps.filter((x) => !(x.node === h.node && sameWFF(x.f, f)));
    const note = hasHyp(L.hyps, h) ? ['discharging ', { f, at: L.focus }] : ['nothing discharged'];
    return { ...keep(L, { k: 'imp', a: f, b: L.concl }), hyps, note };
  },
};

export const impE: Rule<Record<string, never>> = {
  id: 'impE', name: '→E', group: 'Connectives', premises: 2, lean: 'imp_elim',
  summary: 'From ⊢ φ → ψ and ⊢ φ (same tree, hypotheses and focus): ⊢ ψ. The lines may be cited in ' +
    'either order.',
  apply(_env, [a, b]) {
    oneContext(a, b);
    const fits = (x: Judgement, y: Judgement) => x.concl.k === 'imp' && sameWFF(x.concl.a, y.concl);
    const major = fits(a, b) ? a : fits(b, a) ? b : null;
    if (!major || major.concl.k !== 'imp') fail('neither line is φ → ψ with φ the other line');
    return keep(a, major.concl.b);
  },
};

export const botE: Rule<{ node: number; fml: WFF }> = {
  id: 'botE', name: '⊥E', group: 'Connectives', premises: 1, lean: 'bot_elim',
  summary: '⊥ is global: from ⊢ ⊥ at any focus, any formula at any node of the same tree.',
  apply(env, [L], p) {
    if (L.concl.k !== 'bot') fail('needs ⊢ ⊥');
    const n = need(p.node, 'node'), f = need(p.fml, 'formula');
    if (!L.tree.includes(n)) fail(`node ${n} is not in the tree`);
    wfOr(env, f, L.tree, n, 'the formula');
    const note = n === L.focus ? undefined : [`⊥ at ${L.focus}, used at ${n}`];
    return { tree: L.tree, focus: n, hyps: L.hyps, concl: f, note };
  },
};
