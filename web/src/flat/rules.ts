/**
 * The flat rules: Lean's V12 `Proof` constructors (`QML_v12_Proof`), weak K only.  Hypotheses are
 * sets, so the structural rules (`weak`, `contr`, `exch`) are silent, except for adding a
 * hypothesis (`W`); the export puts back what Lean needs (`Proof.ofSubset`).  Rules with several
 * premises need one context; the conclusion's hypotheses are the premises' together.
 */
import type { Signature } from '../core/signature';
import { boxIn, ctxProblem, mapOf, rootFresh, sameCtx, type FCtx } from './ctx';
import { hasF, minusF, unionF, type FJudgement } from './line';
import { printFPath, printFText, printFTy, TEXT } from './print';
import { abstract, bindPair, instantiate } from './subst';
import {
  deepEqual, isNeg, mentions, type FPath, type FTerm, type FTy, type FWFF,
} from './syntax';
import { sameTy, termTyIn, wfIn, wfProblem } from './wf';

export class FRuleError extends Error {}
export const fail = (m: string): never => { throw new FRuleError(m); };
function need<T>(x: T | undefined | null, what: string): T {
  if (x === undefined || x === null) fail(`missing parameter: ${what}`);
  return x as T;
}

export type FGroup = 'Start' | 'Connectives' | 'Quantifiers' | 'Modal';

export interface FRule {
  id: string;
  name: string;
  group: FGroup;
  premises: number;
  summary: string;
  /** The V12 constructor it mirrors. */
  lean: string;
  // eslint-disable-next-line @typescript-eslint/no-explicit-any
  apply(sig: Signature, prem: FJudgement[], params: any): FJudgement;
}

const showP = (p: FPath) => printFPath(p, TEXT);

function ctxOk(C: FCtx): void {
  const p = ctxProblem(C);
  if (p) fail(`the context: ${p}`);
}
function wfOr(sig: Signature, C: FCtx, f: FWFF, what: string): void {
  const p = wfProblem(sig, C, f, showP);
  if (p) fail(`${what}: ${p}`);
}
function oneCtx(ps: FJudgement[]): FCtx {
  if (ps.some((p) => !sameCtx(p.ctx, ps[0].ctx))) fail('the premises need one context');
  return ps[0].ctx;
}
function termOf(sig: Signature, C: FCtx, t: FTerm, ty?: FTy): FTy {
  let got: FTy;
  try {
    got = termTyIn(sig, C, t, showP);
  } catch (e) {
    return fail(`the term: ${(e as Error).message}`);
  }
  if (ty && !sameTy(got, ty)) fail(`the term has type ${printFTy(got)}, not ${printFTy(ty)}`);
  return got;
}

/* ---------------------------------------------------------------- start */

const hyp: FRule = {
  id: 'hyp', name: 'hyp', group: 'Start', premises: 0, lean: 'ax',
  summary: 'φ ⊢ φ, in any context where φ is well formed.',
  apply(sig, _p, { ctx, f }: { ctx: FCtx; f: FWFF }) {
    ctxOk(need(ctx, 'context'));
    wfOr(sig, ctx, need(f, 'formula'), 'the hypothesis');
    return { ctx, hyps: [f], concl: f };
  },
};
const topI: FRule = {
  id: 'topI', name: '⊤I', group: 'Start', premises: 0, lean: 'top_intro',
  summary: '⊢ ⊤.',
  apply(_sig, _p, { ctx }: { ctx: FCtx }) {
    ctxOk(need(ctx, 'context'));
    return { ctx, hyps: [], concl: { k: 'top' } };
  },
};
const lem: FRule = {
  id: 'lem', name: 'LEM', group: 'Start', premises: 0, lean: 'lem',
  summary: '⊢ φ ∨ ¬φ.',
  apply(sig, _p, { ctx, f }: { ctx: FCtx; f: FWFF }) {
    ctxOk(need(ctx, 'context'));
    wfOr(sig, ctx, need(f, 'formula'), 'the formula');
    return { ctx, hyps: [], concl: { k: 'or', a: f, b: { k: 'imp', a: f, b: { k: 'bot' } } } };
  },
};
const weaken: FRule = {
  id: 'W', name: 'W', group: 'Start', premises: 1, lean: 'weak',
  summary: 'Add a hypothesis.',
  apply(sig, [p], { f }: { f: FWFF }) {
    wfOr(sig, p.ctx, need(f, 'formula'), 'the hypothesis');
    return { ...p, hyps: unionF(p.hyps, [f]) };
  },
};
const weakCtx: FRule = {
  id: 'Wv', name: 'Wv', group: 'Start', premises: 1, lean: 'weak_ctx',
  summary: 'Declare a new variable at the end of the context.',
  apply(_sig, [p], { x, ty }: { x: string; ty: FTy }) {
    need(x, 'variable');
    need(ty, 'type');
    if (!rootFresh(mapOf(p.ctx), { free: x })) fail(`${x} is already in the context`);
    return { ...p, ctx: [...p.ctx, { k: 'var', x, ty }] };
  },
};

/* ---------------------------------------------------------------- connectives */

const andI: FRule = {
  id: 'andI', name: '∧I', group: 'Connectives', premises: 2, lean: 'and_intro',
  summary: 'From φ and ψ: φ ∧ ψ.',
  apply(_s, [a, b]) {
    return { ctx: oneCtx([a, b]), hyps: unionF(a.hyps, b.hyps), concl: { k: 'and', a: a.concl, b: b.concl } };
  },
};
const andE = (n: 1 | 2): FRule => ({
  id: `andE${n}`, name: `∧E${n === 1 ? '₁' : '₂'}`, group: 'Connectives', premises: 1,
  lean: n === 1 ? 'and_elim_l' : 'and_elim_r',
  summary: n === 1 ? 'From φ ∧ ψ: φ.' : 'From φ ∧ ψ: ψ.',
  apply(_s, [p]) {
    if (p.concl.k !== 'and') fail('needs a conjunction');
    const c = p.concl as { a: FWFF; b: FWFF };
    return { ...p, concl: n === 1 ? c.a : c.b };
  },
});
const orI = (n: 1 | 2): FRule => ({
  id: `orI${n}`, name: `∨I${n === 1 ? '₁' : '₂'}`, group: 'Connectives', premises: 1,
  lean: n === 1 ? 'or_intro_l' : 'or_intro_r',
  summary: n === 1 ? 'From φ: φ ∨ ψ, for any ψ.' : 'From ψ: φ ∨ ψ, for any φ.',
  apply(sig, [p], { f }: { f: FWFF }) {
    wfOr(sig, p.ctx, need(f, 'the other disjunct'), 'the other disjunct');
    return { ...p, concl: n === 1 ? { k: 'or', a: p.concl, b: f } : { k: 'or', a: f, b: p.concl } };
  },
});
const orE: FRule = {
  id: 'orE', name: '∨E', group: 'Connectives', premises: 3, lean: 'or_elim',
  summary: 'From φ ∨ ψ, χ with φ, and χ with ψ: χ (φ and ψ discharged).',
  apply(_s, [d, l, r]) {
    if (d.concl.k !== 'or') fail('the first premise needs a disjunction');
    const { a, b } = d.concl as { a: FWFF; b: FWFF };
    if (!deepEqual(l.concl, r.concl)) fail('the two cases need one conclusion');
    return { ctx: oneCtx([d, l, r]), hyps: unionF(d.hyps, minusF(l.hyps, a), minusF(r.hyps, b)), concl: l.concl };
  },
};
const impI: FRule = {
  id: 'impI', name: '→I', group: 'Connectives', premises: 1, lean: 'imp_intro',
  summary: 'From ψ with φ: φ → ψ (φ discharged).',
  apply(sig, [p], { f }: { f: FWFF }) {
    wfOr(sig, p.ctx, need(f, 'the antecedent'), 'the antecedent');
    return { ...p, hyps: minusF(p.hyps, f), concl: { k: 'imp', a: f, b: p.concl } };
  },
};
const impE: FRule = {
  id: 'impE', name: '→E', group: 'Connectives', premises: 2, lean: 'imp_elim',
  summary: 'From φ → ψ and φ: ψ.',
  apply(_s, [i, a]) {
    if (i.concl.k !== 'imp') fail('the first premise needs an implication');
    const c = i.concl as { a: FWFF; b: FWFF };
    if (!deepEqual(c.a, a.concl)) fail('the second premise is not the antecedent');
    return { ctx: oneCtx([i, a]), hyps: unionF(i.hyps, a.hyps), concl: c.b };
  },
};
const botE: FRule = {
  id: 'botE', name: '⊥E', group: 'Connectives', premises: 1, lean: 'bot_elim',
  summary: 'From ⊥: anything.',
  apply(sig, [p], { f }: { f: FWFF }) {
    if (p.concl.k !== 'bot') fail('needs ⊥');
    wfOr(sig, p.ctx, need(f, 'formula'), 'the conclusion');
    return { ...p, concl: f };
  },
};

/* ---------------------------------------------------------------- quantifiers */

/** The premise's context ends with a variable: the context before it, and the variable. */
function lastVar(C: FCtx, what: string): { G: FCtx; x: string; ty: FTy } {
  const e = C[C.length - 1];
  if (!e || e.k !== 'var') fail(`${what}: the premise's context needs to end with a variable`);
  const v = e as { x: string; ty: FTy };
  return { G: C.slice(0, -1), x: v.x, ty: v.ty };
}
function notIn(hs: FWFF[], x: string, what: string): void {
  if (hs.some((h) => mentions(h, x))) fail(`${what} ${x} is in a hypothesis`);
}

const allI: FRule = {
  id: 'allI', name: '∀I', group: 'Quantifiers', premises: 1, lean: 'all_intro',
  summary: 'From φ(u), u the context’s last variable and in no hypothesis: ∀x φ(x), u dropped.',
  apply(_s, [p]) {
    const { G, x, ty } = lastVar(p.ctx, '∀I');
    notIn(p.hyps, x, 'the eigenvariable');
    return { ctx: G, hyps: p.hyps, concl: { k: 'all', ty, b: abstract(p.concl, x) } };
  },
};
const allE: FRule = {
  id: 'allE', name: '∀E', group: 'Quantifiers', premises: 1, lean: 'all_elim',
  summary: 'From ∀x:A φ(x) and a term t : A: φ(t).',
  apply(sig, [p], { t }: { t: FTerm }) {
    if (p.concl.k !== 'all') fail('needs ∀');
    const c = p.concl as { ty: FTy; b: FWFF };
    termOf(sig, p.ctx, need(t, 'term'), c.ty);
    return { ...p, concl: instantiate(c.b, t) };
  },
};
const exI: FRule = {
  id: 'exI', name: '∃I', group: 'Quantifiers', premises: 1, lean: 'ex_intro',
  summary: 'From φ(t): ∃x φ(x), naming which occurrences of t become x.',
  apply(sig, [p], { f, t }: { f: FWFF; t: FTerm }) {
    need(f, 'the formula ∃x φ');
    if (f.k !== 'ex') fail('the formula needs to be ∃x φ');
    wfOr(sig, p.ctx, f, 'the formula');
    const c = f as { ty: FTy; b: FWFF };
    termOf(sig, p.ctx, need(t, 'term'), c.ty);
    if (!deepEqual(instantiate(c.b, t), p.concl)) fail('the premise is not φ(t)');
    return { ...p, concl: f };
  },
};
const exE: FRule = {
  id: 'exE', name: '∃E', group: 'Quantifiers', premises: 2, lean: 'ex_elim',
  summary: 'From ∃x φ(x), and χ with φ(u) where u is the context’s last variable and in nothing else: χ.',
  apply(_s, [e, c]) {
    if (e.concl.k !== 'ex') fail('the first premise needs ∃');
    const ex = e.concl as { ty: FTy; b: FWFF };
    const { G, x, ty } = lastVar(c.ctx, '∃E');
    if (!sameCtx(G, e.ctx)) fail('the second premise’s context is the first’s and the eigenvariable');
    if (!deepEqual(ty, ex.ty)) fail(`the eigenvariable has type ${printFTy(ty)}, not ${printFTy(ex.ty)}`);
    const inst = instantiate(ex.b, { k: 'var', v: { root: { free: x }, steps: [] } });
    const rest = minusF(c.hyps, inst);
    notIn(rest, x, 'the eigenvariable');
    if (mentions(c.concl, x)) fail(`the eigenvariable ${x} is in the conclusion`);
    return { ctx: e.ctx, hyps: unionF(e.hyps, rest), concl: c.concl };
  },
};
const eqI: FRule = {
  id: 'eqI', name: '=I', group: 'Quantifiers', premises: 0, lean: 'eq_intro',
  summary: '⊢ t = t, for t : ι.',
  apply(sig, _p, { ctx, t }: { ctx: FCtx; t: FTerm }) {
    ctxOk(need(ctx, 'context'));
    termOf(sig, ctx, need(t, 'term'), { k: 'base' });
    return { ctx, hyps: [], concl: { k: 'eq', a: t, b: t } };
  },
};
const eqE: FRule = {
  id: 'eqE', name: '=E', group: 'Quantifiers', premises: 2, lean: 'eq_elim',
  summary: 'From s = t and φ(s): φ(t), naming the occurrences to replace (the motive φ(x)).',
  apply(sig, [q, p], { motive }: { motive: FWFF }) {
    if (q.concl.k !== 'eq') fail('the first premise needs an equation');
    const { a, b } = q.concl as { a: FTerm; b: FTerm };
    need(motive, 'motive');
    const C = oneCtx([q, p]);
    try {
      wfIn(sig, [...mapOf(C), { path: { root: { bnd: 0 }, steps: [] }, ty: { k: 'base' } }], motive, 1, showP);
    } catch (e) {
      fail(`the motive: ${(e as Error).message}`);
    }
    if (!deepEqual(instantiate(motive, a), p.concl)) fail('the second premise is not the motive at s');
    return { ctx: C, hyps: unionF(q.hyps, p.hyps), concl: instantiate(motive, b) };
  },
};
const pairE: FRule = {
  id: 'pairE', name: '×E', group: 'Quantifiers', premises: 1, lean: 'pair_elim',
  summary: 'With u₁ : A, u₂ : B the context’s last two variables: one z : A × B for them, u₁ as z.1, u₂ as z.2.',
  apply(_s, [p], { z }: { z: string }) {
    need(z, 'the pair’s name');
    const b = lastVar(p.ctx, '×E'), a = lastVar(b.G, '×E');
    if (!rootFresh(mapOf(a.G), { free: z })) fail(`${z} is already in the context`);
    if (z === a.x) fail(`the pair needs a name other than ${a.x}`);
    const m = (f: FWFF) => bindPair(f, a.x, b.x, z);
    return {
      ctx: [...a.G, { k: 'var', x: z, ty: { k: 'prod', a: a.ty, b: b.ty } }],
      hyps: unionF(p.hyps.map(m)), concl: m(p.concl),
    };
  },
};

/* ---------------------------------------------------------------- modal */

/** The premise's context ends with a view: the context before it. */
function lastView(C: FCtx, k: 'box' | 'dia', what: string): { G: FCtx; x?: FPath } {
  const e = C[C.length - 1];
  if (!e || e.k !== k) fail(`${what}: the premise’s context needs to end inside ${k === 'box' ? '□' : '◇_x'}`);
  return { G: C.slice(0, -1), x: e.k === 'dia' ? e.x : undefined };
}

const kBox: FRule = {
  id: 'kBox', name: 'K□', group: 'Modal', premises: 1, lean: 'K_box',
  summary: 'From Δ ⊢ φ inside □: □Δ ⊢ □φ.',
  apply(_s, [p]) {
    const { G } = lastView(p.ctx, 'box', 'K□');
    return { ctx: G, hyps: p.hyps.map((h) => ({ k: 'box', b: h })), concl: { k: 'box', b: p.concl } };
  },
};
const kDia: FRule = {
  id: 'kDia', name: 'K◇', group: 'Modal', premises: 1, lean: 'K_dia',
  summary: 'From ψ, Δ ⊢ φ inside ◇_x: ◇_x ψ, and □_x χ or □χ for each χ of Δ ⊢ ◇_x φ (□χ if χ does '
    + 'not mention x’s content and is not listed for □_x).',
  apply(sig, [p], { main, boxx }: { main: FWFF; boxx?: FWFF[] }) {
    const { G, x } = lastView(p.ctx, 'dia', 'K◇');
    wfOr(sig, p.ctx, need(main, 'ψ (the formula ◇_x ψ is about)'), 'ψ');
    const loose = boxx ?? [];
    const inner = boxIn(mapOf(G));
    const free = (h: FWFF) => {
      try {
        wfIn(sig, inner, h, 0, showP);
        return true;
      } catch {
        return false;
      }
    };
    const rest = minusF(p.hyps, main);
    const bx = rest.filter((h) => hasF(loose, h) || !free(h)), plain = rest.filter((h) => !bx.includes(h));
    const boxxOf = (h: FWFF): FWFF => ({ k: 'imp', a: { k: 'dia', x: x!, b: { k: 'imp', a: h, b: { k: 'bot' } } },
      b: { k: 'bot' } });
    return {
      ctx: G,
      hyps: unionF([{ k: 'dia', x: x!, b: main }], bx.map(boxxOf), plain.map((h) => ({ k: 'box', b: h }))),
      concl: { k: 'dia', x: x!, b: p.concl },
    };
  },
};
const diaBot: FRule = {
  id: 'diaBot', name: '◇⊥', group: 'Modal', premises: 1, lean: 'dia_bot',
  summary: 'From ◇_x ⊥: ⊥.',
  apply(_s, [p]) {
    if (p.concl.k !== 'dia' || p.concl.b.k !== 'bot') fail('needs ◇_x ⊥');
    return { ...p, concl: { k: 'bot' } };
  },
};

export const FRULES: FRule[] = [
  hyp, topI, lem, weaken, weakCtx,
  andI, andE(1), andE(2), orI(1), orI(2), orE, impI, impE, botE,
  allI, allE, exI, exE, eqI, eqE, pairE,
  kBox, kDia, diaBot,
];
export const fRuleById = (id: string): FRule | undefined => FRULES.find((r) => r.id === id);

/** Applies a rule (throws `FRuleError`). */
export function applyFRule(sig: Signature, prem: FJudgement[], id: string, params: Record<string, unknown>):
  FJudgement {
  const r = fRuleById(id);
  if (!r) fail(`unknown rule ${id}`);
  if (prem.length !== r!.premises) fail(`${r!.name} cites ${r!.premises} line(s)`);
  // only the judgement: a rule that spreads its premise must not carry the premise's line fields
  const { ctx, hyps, concl } = r!.apply(sig, prem, params);
  return { ctx, hyps, concl };
}

/** `¬φ`'s `φ`, for the composer. */
export const negBody = (f: FWFF): FWFF | null => (isNeg(f) ? f.a : null);
export { printFText };
