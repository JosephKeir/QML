/** Stage 4a's core (plan §11.6 step 2): `◇A`, contents `o⦃t⦄`, `◇⁰`, `◇_x`/`□_x`, `diatm`. */
import { describe, expect, it } from 'vitest';
import type { Env } from '../src/core/env';
import { sameView } from '../src/core/line';
import { instVar, type Addr, type Ty, type WFF } from '../src/core/syntax';
import { kSystem } from '../src/core/system';
import { termType, wfProblem, wfTermProblem } from '../src/core/wf';
import { parseAt, parseTerm, parseTy } from '../src/notation/parse';
import { printHtml, printText, printTerm, printTy } from '../src/notation/print';

const sig = {
  funcs: [{ name: 'c', arity: 0 }, { name: 'f', arity: 1 }],
  rels: [{ name: 'P', arity: 1 }, { name: 'Q', arity: 0 }],
};
const DIAI: Ty = { k: 'dia', a: { k: 'base' } };
const reg = { 0: null, 1: 0, 2: 1 };
const vars = {
  o: { node: 0, ty: DIAI },
  q: { node: 0, ty: { k: 'dia' as const, a: DIAI } },
  r: { node: 1, ty: DIAI },
};
const env = (sys = {}): Env => ({ sig, sys: { ...kSystem(), ...sys }, reg, vars });
const F = (s: string, at = 0): WFF => parseAt(s, at, sig);
const show = (s: string, at = 0, abbrev = true) => printText(F(s, at), at, abbrev);
const T = (s: string) => parseTerm(s, sig);
const cont = (x: string, ...ws: number[]): Addr =>
  ({ root: { free: x }, steps: ws.map((w) => ({ k: 'dia' as const, w: { free: w } })) });
const P01 = { tree: [0, 1], vars: ['o', 'q'] };

describe('stage 4a notation', () => {
  it('types and contents', () => {
    expect(parseTy('<>base')).toEqual(DIAI);
    expect(printTy(parseTy('<>[]base'), { abbrev: true, html: false })).toBe('◇□ι');
    expect(T('o{1}')).toEqual({ k: 'var', v: cont('o', 1) });
    expect(T('o⦃1⦄')).toEqual(T('o{1}'));
    expect(printTerm(T('q{1}{2}'), { abbrev: true, html: false })).toBe('q⦃1⦄⦃2⦄');
    expect(show('@1 P(o{1})')).toBe('@1 P(o⦃1⦄)');
  });
  it('◇⁰, typed <>0_{…} or ◇⁰_{…}', () => {
    const f = F('<>0_{o{1}} @1 P(o{1})');
    expect(f).toEqual({ k: 'opn', y: cont('o', 1), b: F('@1 P(o{1})') });
    expect(F('◇⁰_o{1} @1 P(o{1})')).toEqual(f);
    expect(printText(f, 0)).toBe('◇⁰_{o⦃1⦄} @1 P(o⦃1⦄)');
    expect(F(printText(f, 0))).toEqual(f);
    expect(printHtml(f, 0)).toContain('◇⁰<sub>');
    expect(() => F('<>0_o P(c)')).toThrow('possible content');
  });
  it('◇_x and □_x: ¬□¬◇⁰_{x⦃▢0⦄} φ and ¬◇_x¬φ, read at the focus', () => {
    const d = F('<>_o P(o{#0})');
    expect(d).toEqual(F('~[]~<>0_{o{#0}} P(o{#0})'));
    expect(printText(d, 0)).toBe('◇_o P(o⦃▢0⦄)');
    expect(show('[]_o P(o{#0})')).toBe('□_o P(o⦃▢0⦄)');
    expect(F('[]_o P(o{#0})')).toEqual(F('~<>_o ~P(o{#0})'));
    expect(show('<>_o P(o{#0})', 0, false)).toBe('¬ν_0 @▢0 ¬◇⁰_{o⦃▢0⦄} P(o⦃▢0⦄)');
    // At another focus it is not ◇_o (the ν is not at the focus).
    expect(show('@1 <>_r Q', 0)).toBe('@1 ◇_r Q');
    expect(show('<>_o (Q & Q)')).toBe('◇_o (Q ∧ Q)');
    // An unbraced subscript ends at a space; with steps it is printed in braces.
    expect(show('<>_o @#0 Q')).toBe('◇_o @▢0 Q');
    expect(F(show('<>_o @#0 Q'))).toEqual(F('<>_o @#0 Q'));
    expect(F('<>_q{1} T', 0)).toEqual(F('<>_{q{1}} T', 0));
    expect(show('@1 <>_q{1} Q', 0)).toBe('@1 ◇_{q⦃1⦄} Q');
  });
  it('the term ◇_x u (diatm), its body at its own branch ▢0', () => {
    const t = T('<>_o o{#0}');
    expect(t).toEqual({ k: 'diatm', x: cont('o'), b: { k: 'var', v: { root: { free: 'o' }, steps: [{ k: 'dia', w: { bnd: 0 } }] } } });
    expect(printTerm(t, { abbrev: true, html: false })).toBe('◇_o o⦃▢0⦄');
    expect(() => T('<>o')).toThrow('<>_x u');
  });
});

describe('stage 4a well-formedness', () => {
  it('◇A forms A at a new branch', () => {
    expect(wfProblem(env(), F('all p:<>base T'), { tree: [0], vars: [] }, 0)).toBe('');
    expect(wfProblem(env(), F('all p:<>@#0 base T'), { tree: [0], vars: [] }, 0)).toMatch('arrow');
    expect(wfProblem(env({ T: true }), F('all p:<>@#0 base T'), { tree: [0], vars: [] }, 0)).toBe('');
  });
  it('a content is a value only where opened', () => {
    expect(wfProblem(env(), F('@1 P(o{1})'), P01, 0)).toMatch('o⦃1⦄ is not opened');
    expect(wfProblem(env(), F('<>0_{o{1}} @1 P(o{1})'), P01, 0)).toBe('');
    expect(wfProblem(env(), F('@1 P(o{1})'), { ...P01, opened: [cont('o', 1)] }, 0)).toBe('');
    // It lives at its world: read at 0 it is not visible.
    expect(wfProblem(env(), F('<>0_{o{1}} P(o{1})'), P01, 0)).toMatch('lives at node 1');
    // It needs an arrow from where the object is held.
    expect(wfProblem(env(), F('<>0_{o{2}} T'), { tree: [0, 1, 2], vars: ['o'] }, 0)).toMatch('arrow 0 → 2');
    expect(wfProblem(env({ Four: true }), F('<>0_{o{2}} T'), { tree: [0, 1, 2], vars: ['o'] }, 0)).toBe('');
    // ◇⁰'s content need not be opened; a nested content's holder must be.
    expect(wfProblem(env(), F('<>0_{q{1}{2}} T'), { tree: [0, 1, 2], vars: ['q'] }, 0)).toMatch('q⦃1⦄ is not opened');
    expect(wfProblem(env(), F('<>0_{q{1}} <>0_{q{1}{2}} @1 @2 P(q{1}{2})'), { tree: [0, 1, 2], vars: ['q'] }, 0)).toBe('');
  });
  it('a context\'s openings are possible contents', () => {
    expect(wfProblem(env(), { k: 'top' }, { ...P01, opened: [cont('o', 2)] }, 0)).toMatch('not in the tree');
    expect(wfProblem(env(), { k: 'top' }, { tree: [0, 1], vars: ['r'], opened: [cont('r', 1)] }, 0)).toMatch('arrow 1 → 1');
    expect(wfProblem(env(), { k: 'top' }, { ...P01, opened: [{ root: { free: 'o' }, steps: [] }] }, 0)).toMatch('not a possible content');
  });
  it('◇_o φ at the focus, and openings of bound objects keep their key under quantifiers', () => {
    expect(wfProblem(env(), F('<>_o P(o{#0})'), { tree: [0], vars: ['o'] }, 0)).toBe('');
    // r is held at 1, so its content at a new branch of 0 is out of reach.
    expect(wfProblem(env(), F('<>_r P(r{#0})'), { tree: [0, 1], vars: ['r'] }, 0)).toMatch('arrow 1 → the new branch');
    expect(wfProblem(env(), F('all p:<>base <>_p P(p{#0})'), { tree: [0], vars: [] }, 0)).toBe('');
    expect(wfProblem(env(), F('all p:<>base <>0_{p{1}} all z @1 P(p{1})'), { tree: [0, 1], vars: [] }, 0)).toBe('');
    expect(wfProblem(env(), F('all p:<>base all z <>0_{z{1}} @1 P(p{1})'), { tree: [0, 1], vars: [] }, 0))
      .toMatch('need a possible object');
  });
  it('diatm: built on an object held at the focus, its content opened in the body', () => {
    expect(termType(env(), T('<>_o o{#0}'), { tree: [0], vars: ['o'] }, 0)).toEqual(DIAI);
    expect(termType(env(), T('<>_o <o{#0}, f(o{#0})>'), { tree: [0], vars: ['o'] }, 0))
      .toEqual({ k: 'dia', a: { k: 'prod', a: { k: 'base' }, b: { k: 'base' } } });
    expect(termType(env(), T('<>_o c'), { tree: [0], vars: ['o'] }, 0)).toEqual(DIAI);
    expect(wfTermProblem(env(), T('<>_r r{#0}'), { tree: [0, 1], vars: ['r'] }, 0)).toMatch('held at node 1');
    expect(wfTermProblem(env(), T('<>_o r{#0}'), { tree: [0, 1], vars: ['o', 'r'] }, 0)).toMatch('arrow 1');
    // An address of ◇ type is a term (η: Lean's diatm on the address itself).
    expect(termType(env(), T('o'), { tree: [0], vars: ['o'] }, 0)).toEqual(DIAI);
  });
});

describe('stage 4a substitution', () => {
  it('∀E at a diatm: a content lands on the held object\'s, a value reads the body', () => {
    const body = (F('all p:<>base <>0_{p{1}} @1 P(p{1})') as { b: WFF }).b;
    expect(instVar(body, T('<>_o f(o{#0})'))).toEqual(F('<>0_{o{1}} @1 P(f(o{1}))'));
    expect(instVar(body, T('o'))).toEqual(F('<>0_{o{1}} @1 P(o{1})'));
    const dx = (F('all p:<>base <>_p P(p{#0})') as { b: WFF }).b;
    expect(instVar(dx, T('<>_o o{#0}'))).toEqual(F('<>_o P(o{#0})'));
  });
  it('opened contents are part of a view', () => {
    const a = { tree: [0, 1], focus: 0, vars: ['o'] };
    expect(sameView(a, { ...a, opened: [] })).toBe(true);
    expect(sameView(a, { ...a, opened: [cont('o', 1)] })).toBe(false);
    expect(sameView({ ...a, opened: [cont('o', 1), cont('o', 1)] }, { ...a, opened: [cont('o', 1)] })).toBe(true);
  });
});

describe('stage 4a: writing ◇_y at node 0 (the messages point to the right forms)', () => {
  const prob = (s: string) => {
    try { return wfProblem(env(), F(s), P01, 0); } catch (e) { return (e as Error).message; }
  };
  it('the two forms that work', () => {
    expect(prob('<>_o P(o{#0})')).toBe('');
    expect(prob('<> <>0_{o{#0}} P(o{#0})')).toBe('');
    expect(prob('<>0_{o{1}} @1 P(o{1})')).toBe('');
  });
  it('a content as ◇_\'s subscript', () => {
    expect(prob('<>_{o{1}} P(o{1})')).toMatch('o⦃1⦄ is of type ι: it is a content. ◇_y takes y itself');
    expect(prob('[]_{o{1}} P(o{1})')).toMatch('it is a content');
    // a content that is itself a possible object is fine: q:◇◇ι
    expect(prob('<>0_{q{1}} @1 <>_{q{1}} P(q{1}{#0})')).toBe('');
  });
  it('an existing node\'s content inside ◇', () => {
    const m = prob('<> <>0_{o{1}} P(o{1})');
    expect(m).toMatch('lives at node 1, but is read at the new branch');
    expect(m).toMatch('the new world is #0');
  });
  it('a content not opened', () => {
    expect(prob('@1 P(o{1})')).toMatch('by ◇⁰, <>0_{o{1}} @1 φ');
  });
});
