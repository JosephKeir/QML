/**
 * `≡` and the strong laws (stage 4b, plan §11.3): `≡refl`, `≡symm`, `≡trans`, `≡E` (Lean's derived
 * proofs `Proof.Raw.eqH_refl`, `eqH_symm`, `eqH_trans`, `leibniz`), and `law` (Lean's rule `law`,
 * one `LawInst` row): an axiom row (`onto`, and D's rows) as a start line, an injectivity row (`inj`
 * outside D) from its premise.
 *
 * A `≡` line is read by its shape (`asEqH`): the formula is exactly `≡`'s unfolding at a type, of
 * two objects.  At ι, `≡` is `=`, and the rules work there too.
 */
import { abstractEq, asEqH, eqH, EqHError, named } from '../core/eqh';
import { LawError, lawInstance } from '../core/laws';
import { frozenOf, placeOf, sameHyps, sameView, type Judgement } from '../core/line';
import type { Env } from '../core/env';
import { deepEqual, type Term, type Ty, type WFF } from '../core/syntax';
import type { Axiom, Half, Kind, Law } from '../core/system';
import { arrows } from '../core/tree';
import { termType } from '../core/wf';
import { printText, printTyText } from '../notation/print';
import { checkCtx, fail, need, wfOr, type Rule } from './rule';
import { startPlace, type CtxParams } from './start';

const keepCtx = (L: Judgement, concl: WFF): Judgement => ({ ...placeOf(L), focus: L.focus, hyps: L.hyps, concl });

/** `s ≡ t`, built at a line's focus, its failure a rule error. */
function eqHAt(T: Ty, s: Term, t: Term, focus: number): WFF {
  try {
    return eqH(T, s, t, { free: focus });
  } catch (e) {
    if (e instanceof EqHError) fail(`≡ at ${printTyText(T)}: ${e.message}`);
    throw e;
  }
}

/** A line's conclusion read as `s ≡ t`. */
function eqLine(L: Judgement): { T: Ty; s: Term; t: Term } | null {
  return asEqH(L.concl, { free: L.focus });
}

function sameCtx(a: Judgement, b: Judgement): void {
  if (!sameView(a, b) || !sameHyps(a.hyps, b.hyps) || a.focus !== b.focus)
    fail('the lines must have the same tree, variables, hypotheses and focus');
}

/** `≡refl` as a start line: a context of your choice and the term typed (like `=I`). */
export interface EqHReflStart extends CtxParams { term: Term }

export const eqhRefl: Rule<Partial<EqHReflStart>> = {
  id: 'eqhRefl', name: '≡refl', group: 'Quantifiers', premises: 0, lean: 'Proof.Raw.eqH_refl',
  terms: (_env, p) => (p.term ? 0 : 1),
  summary: '⊢ t ≡ t, at any type: a start line, in a context of your choice with the term typed; or ' +
    'from a term line ⊢ t : A, in its view with no hypotheses (W adds them).',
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
      return { ...P, focus, hyps, concl: eqHAt(ty, p.term, p.term, focus) };
    }
    if (frozenOf(t).length) fail('the term line has frozen nodes (a term\'s own branch): close them first');
    return { ...placeOf(t), focus: t.focus, hyps: [], concl: eqHAt(t.ty, t.term, t.term, t.focus) };
  },
};

export const eqhSymm: Rule<Record<string, never>> = {
  id: 'eqhSymm', name: '≡symm', group: 'Quantifiers', premises: 1, lean: 'Proof.Raw.eqH_symm',
  summary: 'From ⊢ s ≡ t: ⊢ t ≡ s.',
  apply(_env, [L]) {
    const r = eqLine(L);
    if (!r) fail('needs ⊢ s ≡ t (at ι, s = t)');
    return keepCtx(L, eqHAt(r.T, r.t, r.s, L.focus));
  },
};

export const eqhTrans: Rule<Record<string, never>> = {
  id: 'eqhTrans', name: '≡trans', group: 'Quantifiers', premises: 2, lean: 'Proof.Raw.eqH_trans',
  summary: 'From ⊢ s ≡ t and ⊢ t ≡ r (same tree, variables, hypotheses and focus): ⊢ s ≡ r. The lines ' +
    'may be cited in either order.',
  apply(_env, [a, b]) {
    sameCtx(a, b);
    const x = eqLine(a), y = eqLine(b);
    if (!x || !y) fail(`line ${x ? 2 : 1} is not ⊢ s ≡ t`);
    if (!deepEqual(x.T, y.T)) fail(`the lines are ≡ at different types, ${printTyText(x.T)} and ${printTyText(y.T)}`);
    if (deepEqual(x.t, y.s)) return keepCtx(a, eqHAt(x.T, x.s, y.t, a.focus));
    if (deepEqual(y.t, x.s)) return keepCtx(a, eqHAt(x.T, y.s, x.t, a.focus));
    return fail('the lines do not meet: one must end (… ≡ t) where the other starts (t ≡ …)');
  },
};

export const eqhE: Rule<{ fml: WFF }> = {
  id: 'eqhE', name: '≡E', group: 'Quantifiers', premises: 2, lean: 'Proof.Raw.leibniz',
  summary: 'Leibniz: from ⊢ s ≡ t and ⊢ ψ (same tree, variables, hypotheses and focus), and a target: ψ ' +
    'with some occurrences of s, read at the focus, replaced by t (y_▢0 by z_▢0 for y ≡ z at □ι). The ' +
    'lines may be cited in either order.',
  apply(env, [a, b], p) {
    sameCtx(a, b);
    const f = need(p.fml, 'the target');
    wfOr(env, f, a, a.focus, 'the target');
    let why = 'neither line is ⊢ s ≡ t';
    for (const [E, L] of [[a, b], [b, a]] as [Judgement, Judgement][]) {
      const r = eqLine(E);
      if (!r) continue;
      const phi = abstractEq(L.concl, f, named(r.T, r.s), named(r.T, r.t));
      if (!phi) { why = 'the target is not the line with some occurrences of s replaced by t'; continue; }
      // The slot is a variable at the focus (Lean: φ over Γ.bind T), so s is rewritten only there.
      try {
        wfOr(env, { k: 'all', ty: r.T, b: phi }, a, a.focus, 'the rewritten places');
      } catch {
        why = 'only occurrences read at the focus can be rewritten (s ≡ t holds there)';
        continue;
      }
      return { ...keepCtx(L, f), note: ['rewriting by ', { f: E.concl, at: E.focus }] };
    }
    return fail(why);
  },
};

/* ---------------------------------------------------------------- the strong laws */

/** The weak axiom each kind of row needs (K's needs none). */
const KIND_AXIOM: Partial<Record<Kind, Axiom>> = { loop: 'T', conv: 'B', ser: 'D', comp: 'Four', eucl: 'Five' };
const KIND_NAME: Record<Kind, string> = { edge: 'K', loop: 'T', conv: 'B', ser: 'D', comp: '4', eucl: '5' };

/** The row is on, with its axiom. */
function rowOn(env: Env, law: Law, half: Half, kind: Kind): void {
  const ax = KIND_AXIOM[kind];
  const name = `strong ${law === 'onto' ? 'surjective' : 'injective'} ${KIND_NAME[kind]}, ` +
    `${half === 'box' ? 'necessary' : 'possible'} objects`;
  if (ax && !env.sys[ax]) fail(`${name} needs ${KIND_NAME[kind]} on`);
  if (!env.sys.strong[`${law}.${half}.${kind}`]) fail(`${name} is off (the system panel turns it on)`);
}

/**
 * The row's pair, from the focus `f` and the other node (Lean `ArrowK`, `LiftK`): K any arrow
 * `f → t`; T the loop `t = f`; B arrows both ways; 4 an arrow `f → t`; 5 an arrow `t → f`, or, for
 * its onto rows (the pair `(s, f)`), `f → s`.
 */
function pairOk(env: Env, L: { tree: number[]; frozen?: number[] }, law: Law, kind: Kind, f: number, t: number): void {
  if (!L.tree.includes(t)) fail(`node ${t} is not in the tree`);
  const A = arrows(L.tree, env.reg, env.sys, new Set(L.frozen ?? []));
  const has = (p: number, q: number) => A.has(`${p},${q}`);
  switch (kind) {
    case 'edge': case 'comp':
      if (!has(f, t)) fail(`no arrow ${f} → ${t}`);
      return;
    case 'loop':
      if (t !== f) fail(`T's pair is a loop: the other node is the focus ${f}`);
      if (!has(f, f)) fail(`no loop at ${f}`);
      return;
    case 'conv':
      if (!has(f, t) || !has(t, f)) fail(`B's pair needs arrows ${f} → ${t} and ${t} → ${f}`);
      return;
    case 'eucl':
      if (law === 'onto' ? !has(f, t) : !has(t, f)) fail(`no arrow ${law === 'onto' ? `${f} → ${t}` : `${t} → ${f}`}`);
      return;
    case 'ser': return;
  }
}

function instance(law: Law, half: Half, kind: Kind, a: Parameters<typeof lawInstance>[3]) {
  try {
    return lawInstance(law, half, kind, a);
  } catch (e) {
    if (e instanceof LawError || e instanceof EqHError) fail(e.message);
    throw e;
  }
}

/** An axiom row as a start line: the row, the pair's other node (none for D) and the type. */
export interface LawStart extends CtxParams { law: Law; half: Half; kind: Kind; other?: number; ty: Ty }

export const law: Rule<Partial<LawStart>> = {
  id: 'law', name: 'law', group: 'Modal', premises: 0, lean: 'law',
  summary: 'A strong law\'s axiom row (strong surjective X, and D\'s rows), on in the system panel: its ' +
    'instance at the focus, for a pair from the focus and a type, in a context of your choice.',
  apply(env, _prem, p) {
    const lw = need(p.law, 'the row'), half = need(p.half, 'the row'), kind = need(p.kind, 'the row');
    if (lw === 'inj' && kind !== 'ser') fail('an injectivity row has a premise: use law (inj)');
    rowOn(env, lw, half, kind);
    const P = startPlace(p), focus = need(p.focus, 'focus'), hyps = need(p.hyps, 'hypotheses');
    checkCtx(env, P, hyps);
    const ty = need(p.ty, 'the type');
    let other: number | undefined;
    if (kind !== 'ser') {
      other = kind === 'loop' ? (p.other ?? focus) : need(p.other, 'the pair\'s other node');
      pairOk(env, P, lw, kind, focus, other);
    }
    const { post } = instance(lw, half, kind, { focus, other, ty });
    wfOr(env, post, P, focus, 'the instance');
    return { ...P, focus, hyps, concl: post };
  },
};

/** An injectivity row: the pair's other node, and the conclusion `x ≡ y` (it names the objects). */
export interface LawInjParams { kind: Kind; other?: number; fml: WFF }

export const lawInj: Rule<Partial<LawInjParams>> = {
  id: 'lawInj', name: 'law (inj)', group: 'Modal', premises: 1, lean: 'law',
  summary: 'A strong injective row outside D, on in the system panel: from its premise at the pair\'s ' +
    'other node (the objects\' values or contents there ≡), ⊢ x ≡ y. Type the conclusion x ≡ y.',
  apply(env, [L], p) {
    const kind = need(p.kind, 'the row'), f = need(p.fml, 'the conclusion x ≡ y');
    if (kind === 'ser') fail('D\'s injectivity rows are axioms: use law');
    wfOr(env, f, L, L.focus, 'the conclusion');
    const r = asEqH(f, { free: L.focus });
    if (!r || (r.T.k !== 'nu' && r.T.k !== 'dia'))
      fail('the conclusion must be x ≡ y for necessary objects (ν.B, □A) or possible ones (◇A)');
    const half: Half = r.T.k === 'nu' ? 'box' : 'dia';
    rowOn(env, 'inj', half, kind);
    const other = kind === 'loop' ? (p.other ?? L.focus) : need(p.other, 'the pair\'s other node');
    pairOk(env, L, 'inj', kind, L.focus, other);
    const { pre, post } = instance('inj', half, kind, { focus: L.focus, other, ty: r.T, x: r.s, y: r.t });
    if (!pre || !deepEqual(pre, L.concl)) {
      fail(`the cited line must be the row's premise, ${pre ? printText(pre, L.focus) : '⊤'}`);
    }
    return keepCtx(L, post);
  },
};
