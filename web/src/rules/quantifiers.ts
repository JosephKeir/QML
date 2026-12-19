/**
 * The quantifier and equality rules (plan §9.5; at any type from stage 3, §10.5; `=` stays at ι): Lean's `all_intro`, `all_elim`,
 * `ex_intro`, `ex_elim`, `eq_intro`, `eq_elim`.  The rules that take a term (`∀E`, `∃I`, `=I`)
 * either cite a term line in the formula line's view (tree, variables, focus) or take the term
 * typed, checked in that view as a formula's terms are (Lean's rules take any typed `Term`).  The eigenvariable of `∀I` and `∃E` is a variable
 * declared at the focus (Lean: the new entry `Ctx.addEntry` makes).
 */
import {
  frozenOf, hasHyp, openedOf, placeOf, sameHyps, sameView, type Hyp, type Judgement, type TermJudgement,
} from '../core/line';
import {
  abstractPair, absVar, BASE, deepEqual, freeVars, fvar, instVar, type Addr, type Term, type Ty, type WFF,
} from '../core/syntax';
import { sameTree, type Tree } from '../core/tree';
import { startPlace } from './start';
import { termType } from '../core/wf';
import { printTyText } from '../notation/print';
import { checkCtx, fail, need, wfOr, type Rule } from './rule';
import type { Env } from '../core/env';

/** The term line fits the formula line: the same view and focus. */
function termFits(L: Judgement, t: TermJudgement): void {
  if (!sameView(L, t) || L.focus !== t.focus)
    fail('the term line must have the formula line\'s tree, variables and focus: weaken one (W)');
}

/** A variable declared at the focus of a line, in its context. */
function atFocus(env: Env, L: Judgement, y: string): void {
  const info = env.vars[y];
  if (!info) fail(`${y} is not a declared variable`);
  if (!L.vars.includes(y)) fail(`${y} is not in the line's context`);
  if (info.node !== L.focus) fail(`${y} lives at node ${info.node}, not at the focus ${L.focus}`);
}

/** A rule's term and its type: the cited term line's, or the one typed (checked at the line's
 *  focus). */
function theTerm(env: Env, L: Judgement, typed: Term | undefined, t: TermJudgement | undefined): { term: Term; ty: Ty } {
  if (typed) {
    try {
      return { term: typed, ty: termType(env, typed, L, L.focus) };
    } catch (e) {
      return fail(`the term: ${(e as Error).message}`);
    }
  }
  if (!t) return fail('cite a term line, or type the term');
  termFits(L, t);
  return { term: t.term, ty: t.ty };
}

/** A term of the slot's type. */
function ofType(ty: Ty, slot: Ty, q: string): void {
  if (!deepEqual(ty, slot)) fail(`the term is of type ${printTyText(ty)}, but ${q} ranges over ${printTyText(slot)}`);
}

const keepCtx = (L: Judgement, concl: WFF): Judgement => ({ ...placeOf(L), focus: L.focus, hyps: L.hyps, concl });

export const allI: Rule<{ x: string }> = {
  id: 'allI', name: '∀I', group: 'Quantifiers', premises: 1, lean: 'all_intro',
  summary: 'From ⊢ φ(y), with y a variable at the focus that no hypothesis mentions: ⊢ ∀x₁ φ, and y ' +
    'leaves the context.',
  apply(env, [L], p) {
    const y = need(p.x, 'variable');
    atFocus(env, L, y);
    const h = L.hyps.find((g) => freeVars(g.f).has(y));
    if (h) fail(`a hypothesis at ${h.node} mentions ${y}`);
    if (openedOf(L).some((z) => 'free' in z.root && z.root.free === y)) fail(`a content of ${y} is opened in the context`);
    return { ...placeOf(L), focus: L.focus, vars: L.vars.filter((v) => v !== y), hyps: L.hyps,
      concl: { k: 'all', ty: env.vars[y].ty, b: absVar(L.concl, y) }, note: [`generalising ${y}`] };
  },
};

export const allE: Rule<{ term?: Term }> = {
  id: 'allE', name: '∀E', group: 'Quantifiers', premises: 1, terms: (_env, p) => (p.term ? 0 : 1),
  lean: 'all_elim',
  summary: 'From ⊢ ∀x₁ φ and a term t at the focus (typed, or a term line ⊢ t : base with the same tree, ' +
    'variables and focus): ⊢ φ[t].',
  apply(env, [L], p, [t]) {
    if (L.concl.k !== 'all') fail('needs ⊢ ∀x₁ φ');
    const { term, ty } = theTerm(env, L, p.term, t);
    ofType(ty, L.concl.ty, '∀');
    return keepCtx(L, instVar(L.concl.b, term));
  },
};

export const exI: Rule<{ fml: WFF; term?: Term }> = {
  id: 'exI', name: '∃I', group: 'Quantifiers', premises: 1, terms: (_env, p) => (p.term ? 0 : 1),
  lean: 'ex_intro',
  summary: 'From ⊢ φ[t], a term t at the focus (typed, or a term line ⊢ t : base), and the target ∃x₁ φ ' +
    '(which occurrences of t become x₁ is your choice): ⊢ ∃x₁ φ.',
  apply(env, [L], p, [t]) {
    const { term: tm, ty } = theTerm(env, L, p.term, t);
    const f = need(p.fml, 'the target ∃x₁ φ');
    if (f.k !== 'ex') fail('the target must be ∃x₁ φ');
    wfOr(env, f, L, L.focus, 'the target');
    ofType(ty, f.ty, '∃');
    if (!deepEqual(instVar(f.b, tm), L.concl)) fail('the target with t for x₁ is not the cited line');
    return keepCtx(L, f);
  },
};

/** `∃E`'s two premises, the ∃ line first: which variable is the eigenvariable, or why they fail. */
function exEFit(env: Env, M: Judgement, N: Judgement): string | { y: string; body: WFF } {
  if (M.concl.k !== 'ex') return 'needs ⊢ ∃x₁ φ';
  if (!sameTree(M.tree, N.tree)) return 'the lines must have the same tree';
  if (!deepEqual(openedOf(M), openedOf(N))) return 'the lines must have the same openings';
  if (M.focus !== N.focus) return 'the lines must have the same focus';
  const extra = N.vars.filter((v) => !M.vars.includes(v));
  if (M.vars.some((v) => !N.vars.includes(v)) || extra.length !== 1)
    return 'the second line\'s variables must be the ∃ line\'s plus one, y, at the focus';
  const y = extra[0];
  if (env.vars[y]?.node !== M.focus) return `${y} must live at the focus ${M.focus}`;
  if (!deepEqual(env.vars[y].ty, M.concl.ty))
    return `${y} is of type ${printTyText(env.vars[y].ty)}, but ∃ ranges over ${printTyText(M.concl.ty)}`;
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

/** `=I` as a start line: a context of your choice and the term typed (like `hyp`'s formula). */
export interface EqIStart { tree: Tree; focus: number; vars: string[]; hyps: Hyp[]; opened?: Addr[]; term: Term }

export const eqI: Rule<Partial<EqIStart>> = {
  id: 'eqI', name: '=I', group: 'Quantifiers', premises: 0, lean: 'eq_intro',
  terms: (_env, p) => (p.term ? 0 : 1),
  summary: '⊢ t = t: a start line, in a context of your choice with the term typed; or from a term line ' +
    '⊢ t : base, in its view with no hypotheses (W adds them).',
  apply(env, _prem, p, [t]) {
    if (p.term) {
      need(p.vars, 'variables');
      const P = startPlace(p), focus = need(p.focus, 'focus'), hyps = need(p.hyps, 'hypotheses');
      checkCtx(env, P, hyps);
      let ty: Ty;
      try {
        ty = termType(env, p.term, P, focus);
      } catch (e) {
        return fail(`the term: ${(e as Error).message}`);
      }
      if (ty.k !== 'base') fail('= is at type ι');
      return { ...P, focus, hyps, concl: { k: 'eq', a: p.term, b: p.term } };
    }
    if (t.ty.k !== 'base') fail('= is at type ι');
    if (frozenOf(t).length) fail('the term line has frozen nodes (a term\'s own branch): close them first');
    return { ...placeOf(t), focus: t.focus, hyps: [], concl: { k: 'eq', a: t.term, b: t.term } };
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
