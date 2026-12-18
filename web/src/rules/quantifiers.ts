/**
 * The quantifier and equality rules at `base` (plan §9.5): Lean's `all_intro`, `all_elim`,
 * `ex_intro`, `ex_elim`, `eq_intro`, `eq_elim`.  The rules that take a term cite a term line in the
 * formula line's view (tree, variables, focus).  The eigenvariable of `∀I` and `∃E` is a variable
 * declared at the focus (Lean: the new entry `Ctx.addEntry` makes).
 */
import { hasHyp, sameHyps, sameView, type Judgement, type TermJudgement } from '../core/line';
import { abstractPair, absVar, BASE, deepEqual, freeVars, fvar, instVar, type WFF } from '../core/syntax';
import { sameTree } from '../core/tree';
import { fail, need, wfOr, type Rule } from './rule';
import type { Env } from '../core/env';

/** The term line fits the formula line: the same view and focus, of type `base`. */
function termFits(L: Judgement, t: TermJudgement): void {
  if (!sameView(L, t) || L.focus !== t.focus)
    fail('the term line must have the formula line\'s tree, variables and focus: weaken one (W)');
  if (t.ty.k !== 'base') fail('the term must be of type base');
}

/** A variable declared at the focus of a line, in its context. */
function atFocus(env: Env, L: Judgement, y: string): void {
  const info = env.vars[y];
  if (!info) fail(`${y} is not a declared variable`);
  if (!L.vars.includes(y)) fail(`${y} is not in the line's context`);
  if (info.node !== L.focus) fail(`${y} lives at node ${info.node}, not at the focus ${L.focus}`);
}

const keepCtx = (L: Judgement, concl: WFF): Judgement =>
  ({ tree: L.tree, focus: L.focus, vars: L.vars, hyps: L.hyps, concl });

export const allI: Rule<{ x: string }> = {
  id: 'allI', name: '∀I', group: 'Quantifiers', premises: 1, lean: 'all_intro',
  summary: 'From ⊢ φ(y), with y a variable at the focus that no hypothesis mentions: ⊢ ∀x₁ φ, and y ' +
    'leaves the context.',
  apply(env, [L], p) {
    const y = need(p.x, 'variable');
    atFocus(env, L, y);
    const h = L.hyps.find((g) => freeVars(g.f).has(y));
    if (h) fail(`a hypothesis at ${h.node} mentions ${y}`);
    return { tree: L.tree, focus: L.focus, vars: L.vars.filter((v) => v !== y), hyps: L.hyps,
      concl: { k: 'all', ty: BASE, b: absVar(L.concl, y) }, note: [`generalising ${y}`] };
  },
};

export const allE: Rule<Record<string, never>> = {
  id: 'allE', name: '∀E', group: 'Quantifiers', premises: 1, terms: () => 1, lean: 'all_elim',
  summary: 'From ⊢ ∀x₁ φ and a term line ⊢ t : base (same tree, variables and focus): ⊢ φ[t].',
  apply(_env, [L], _p, [t]) {
    if (L.concl.k !== 'all') fail('needs ⊢ ∀x₁ φ');
    termFits(L, t);
    return keepCtx(L, instVar(L.concl.b, t.term));
  },
};

export const exI: Rule<{ fml: WFF }> = {
  id: 'exI', name: '∃I', group: 'Quantifiers', premises: 1, terms: () => 1, lean: 'ex_intro',
  summary: 'From ⊢ φ[t] and a term line ⊢ t : base, and the target ∃x₁ φ (which occurrences of t become ' +
    'x₁ is your choice): ⊢ ∃x₁ φ.',
  apply(env, [L], p, [t]) {
    termFits(L, t);
    const f = need(p.fml, 'the target ∃x₁ φ');
    if (f.k !== 'ex') fail('the target must be ∃x₁ φ');
    wfOr(env, f, L, L.focus, 'the target');
    if (!deepEqual(instVar(f.b, t.term), L.concl)) fail('the target with t for x₁ is not the cited line');
    return keepCtx(L, f);
  },
};

/** `∃E`'s two premises, the ∃ line first: which variable is the eigenvariable, or why they fail. */
function exEFit(env: Env, M: Judgement, N: Judgement): string | { y: string; body: WFF } {
  if (M.concl.k !== 'ex') return 'needs ⊢ ∃x₁ φ';
  if (!sameTree(M.tree, N.tree)) return 'the lines must have the same tree';
  if (M.focus !== N.focus) return 'the lines must have the same focus';
  const extra = N.vars.filter((v) => !M.vars.includes(v));
  if (M.vars.some((v) => !N.vars.includes(v)) || extra.length !== 1)
    return 'the second line\'s variables must be the ∃ line\'s plus one, y, at the focus';
  const y = extra[0];
  if (env.vars[y]?.node !== M.focus) return `${y} must live at the focus ${M.focus}`;
  const h = { node: M.focus, f: instVar(M.concl.b, fvar(y)) };
  if (!hasHyp(N.hyps, h)) return `the second line must assume φ[${y}] at the focus`;
  if (!sameHyps(N.hyps.filter((g) => !(g.node === h.node && deepEqual(g.f, h.f))), M.hyps))
    return 'the second line\'s hypotheses must be the ∃ line\'s plus φ[y] at the focus';
  if (freeVars(N.concl).has(y)) return `the conclusion mentions ${y}`;
  return { y, body: M.concl.b };
}

export const exE: Rule<Record<string, never>> = {
  id: 'exE', name: '∃E', group: 'Quantifiers', premises: 2, lean: 'ex_elim',
  summary: 'From ⊢ ∃x₁ φ, and ⊢ χ with a new variable y at the focus and φ[y] assumed there (the same ' +
    'tree, focus and hypotheses otherwise): ⊢ χ, if χ does not mention y. The lines may be cited in ' +
    'either order.',
  apply(env, [a, b]) {
    const ab = exEFit(env, a, b), ba = exEFit(env, b, a);
    const [M, N, fit] = typeof ab !== 'string' ? [a, b, ab] : [b, a, ba];
    if (typeof fit === 'string') return fail(a.concl.k === 'ex' ? (ab as string) : fit);
    return { ...keepCtx(M, N.concl),
      note: ['discharging ', { f: instVar(fit.body, fvar(fit.y)), at: M.focus }, ` and ${fit.y}`] };
  },
};

export const eqI: Rule<Record<string, never>> = {
  id: 'eqI', name: '=I', group: 'Quantifiers', premises: 0, terms: () => 1, lean: 'eq_intro',
  summary: 'From a term line ⊢ t : base: ⊢ t = t, in its view, with no hypotheses (W adds them).',
  apply(_env, _prem, _p, [t]) {
    if (t.ty.k !== 'base') fail('= is at type base');
    return { tree: t.tree, focus: t.focus, vars: t.vars, hyps: [], concl: { k: 'eq', a: t.term, b: t.term } };
  },
};

export const eqE: Rule<{ fml: WFF }> = {
  id: 'eqE', name: '=E', group: 'Quantifiers', premises: 2, lean: 'eq_elim',
  summary: 'From ⊢ s = t and ⊢ ψ (same tree, variables, hypotheses and focus), and a target: ψ with ' +
    'some occurrences of s, read at the focus, replaced by t. The lines may be cited in either order.',
  apply(env, [a, b], p) {
    if (!sameView(a, b) || !sameHyps(a.hyps, b.hyps) || a.focus !== b.focus)
      fail('the lines must have the same tree, variables, hypotheses and focus');
    const f = need(p.fml, 'the target');
    wfOr(env, f, a, a.focus, 'the target');
    const tries: [Judgement, Judgement][] = [[a, b], [b, a]];
    let why = 'neither line is an equation s = t';
    for (const [E, L] of tries) {
      if (E.concl.k !== 'eq') continue;
      const { a: s, b: t } = E.concl;
      const phi = abstractPair(L.concl, f, s, t);
      if (!phi) { why = 'the target is not the line with some occurrences of s replaced by t'; continue; }
      // The slot is read at the focus (Lean: φ over a slot there), so no occurrence inside @ elsewhere.
      try {
        wfOr(env, { k: 'all', ty: BASE, b: phi }, a, a.focus, 'the rewritten places');
      } catch {
        why = 'only occurrences read at the focus can be rewritten (s = t holds there, not at other nodes)';
        continue;
      }
      return { ...keepCtx(L, f), note: ['rewriting by ', { f: E.concl, at: E.focus }] };
    }
    return fail(why);
  },
};
