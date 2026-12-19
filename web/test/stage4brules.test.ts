/** Stage 4b's rules (plan §11.6, 4b step 3): ≡refl, ≡symm, ≡trans, ≡E (Leibniz), and law. */
import { describe, expect, it } from 'vitest';
import { applyLine, checkDerivation, envOf } from '../src/check/check';
import { lawInstance } from '../src/core/laws';
import type { Derivation, FormulaLine, Line } from '../src/core/line';
import { fromJSON, toJSON } from '../src/core/serialize';
import type { Ty } from '../src/core/syntax';
import { kSystem, type ModalSys } from '../src/core/system';
import { parseAt, parseTerm, parseTy } from '../src/notation/parse';
import { printText } from '../src/notation/print';

const sig = {
  funcs: [{ name: 'c', arity: 0 }, { name: 'f', arity: 1 }],
  rels: [{ name: 'P', arity: 1 }, { name: 'Q', arity: 0 }],
};
const VARS: Record<string, [number, string]> = {
  y: [0, '[]base'], z: [0, '[]base'], w: [0, '[]base'], o: [0, '<>base'], p: [0, '<>base'],
  u: [0, 'base * base'], v: [0, 'base * base'], n: [1, 'base'],
};
const varReg = Object.fromEntries(Object.entries(VARS).map(([x, [node, t]]) => [x, { node, ty: parseTy(t) as Ty }]));
const F = (s: string, at = 0) => parseAt(s, at, sig, varReg);
const tm = (s: string) => parseTerm(s, sig);

function deriv(sys: Partial<ModalSys> = {}, registry: Record<number, number | null> = { 0: null, 1: 0, 2: 1 }): Derivation {
  return { format: 'qml-v14-derivation', version: 2, signature: sig, system: { ...kSystem(), ...sys }, registry,
    variables: varReg, lines: [] };
}
function add(d: Derivation, rule: string, cites: number[] = [], params: Record<string, unknown> = {}): number {
  const c = cites.map((x) => x - 1);
  d.lines.push({ ...applyLine(envOf(d), c.map((x) => d.lines[x]), rule, params), rule, cites: c, params } as Line);
  return d.lines.length;
}
const tryAdd = (d: Derivation, rule: string, cites: number[], params: Record<string, unknown> = {}) =>
  () => applyLine(envOf(d), cites.map((x) => d.lines[x - 1]), rule, params);
const L = (d: Derivation, n: number) => d.lines[n - 1] as FormulaLine;
const text = (d: Derivation, n: number) => printText(L(d, n).concl, L(d, n).focus);
const allGood = (d: Derivation) => checkDerivation(d).every((r) => !r.errors.length && !r.badCites.length);

const ctx = (vars: string[], tree = [0, 1]) => ({ tree, vars, focus: 0, hyps: [] });
const hyp = (d: Derivation, f: string, vars: string[], tree = [0, 1]) =>
  add(d, 'hyp', [], { ...ctx(vars, tree), fml: F(f) });

describe('≡refl, ≡symm, ≡trans', () => {
  it('≡refl at any type: typed, or from a term line', () => {
    const d = deriv();
    expect(text(d, add(d, 'eqhRefl', [], { ...ctx(['y']), term: tm('y') }))).toBe('y ≡ y');
    expect(text(d, add(d, 'eqhRefl', [], { ...ctx(['o']), term: tm('o') }))).toBe('o ≡ o');
    expect(text(d, add(d, 'eqhRefl', [], { ...ctx(['u']), term: tm('u') }))).toBe('u ≡ u');
    expect(L(d, 3).concl).toEqual(F('u.1 = u.1 & u.2 = u.2'));
    expect(text(d, add(d, 'eqhRefl', [], { ...ctx([]), term: tm('c') }))).toBe('c = c');
    const t = add(d, 'var', [], { ...ctx(['y']), name: 'y' });
    expect(text(d, add(d, 'eqhRefl', [t]))).toBe('y ≡ y');
    expect(allGood(d)).toBe(true);
  });
  it('≡symm and ≡trans', () => {
    const d = deriv();
    const vs = ['w', 'y', 'z'];
    const a = hyp(d, 'y == z', vs), b = hyp(d, 'z == w', vs);
    // the hypotheses differ: weaken each to both
    expect(tryAdd(d, 'eqhTrans', [a, b])).toThrow('same tree, variables, hypotheses');
    const both = [{ node: 0, f: F('y == z') }, { node: 0, f: F('z == w') }];
    const a2 = add(d, 'hyp', [], { ...ctx(vs), hyps: both, fml: F('y == z') });
    const b2 = add(d, 'hyp', [], { ...ctx(vs), hyps: both, fml: F('z == w') });
    expect(text(d, add(d, 'eqhSymm', [a2]))).toBe('z ≡ y');
    expect(text(d, add(d, 'eqhTrans', [a2, b2]))).toBe('y ≡ w');
    expect(text(d, add(d, 'eqhTrans', [b2, a2]))).toBe('y ≡ w');
    expect(tryAdd(d, 'eqhTrans', [a2, a2])).toThrow('do not meet');
    expect(tryAdd(d, 'eqhSymm', [hyp(d, 'Q', vs)])).toThrow('needs ⊢ s ≡ t');
    expect(allGood(d)).toBe(true);
  });
  it('≡ at ◇ι: symmetry reorders the presence clauses', () => {
    const d = deriv();
    const s = add(d, 'eqhSymm', [hyp(d, 'o == p', ['o', 'p'])]);
    expect(L(d, s).concl).toEqual(F('p == o'));
    expect(text(d, s)).toBe('p ≡ o');
  });
});

describe('≡E (Leibniz)', () => {
  it('at □ι: y ≡ z → □P(y_{▢0}) → □P(z_{▢0})', () => {
    const d = deriv();
    const vs = ['y', 'z'], H = [{ node: 0, f: F('y == z') }, { node: 0, f: F('[] P(y_#0)') }];
    const e = add(d, 'hyp', [], { ...ctx(vs), hyps: H, fml: F('y == z') });
    const g = add(d, 'hyp', [], { ...ctx(vs), hyps: H, fml: F('[] P(y_#0)') });
    const r = add(d, 'eqhE', [e, g], { fml: F('[] P(z_#0)') });
    expect(text(d, r)).toBe('□P(z_{▢0})');
    expect(text(d, add(d, 'eqhE', [g, e], { fml: F('[] P(z_#0)') }))).toBe('□P(z_{▢0})');
    const i1 = add(d, 'impI', [r], { fml: F('[] P(y_#0)') });
    const i2 = add(d, 'impI', [i1], { fml: F('y == z') });
    expect(text(d, i2)).toBe('y ≡ z → (□P(y_{▢0}) → □P(z_{▢0}))');
    expect(L(d, i2).hyps).toEqual([]);
    expect(allGood(d)).toBe(true);
    expect(allGood(fromJSON(toJSON(d)))).toBe(true);
  });
  it('some occurrences only, and refusals', () => {
    const d = deriv();
    const vs = ['y', 'z'], H = [{ node: 0, f: F('y == z') }, { node: 0, f: F('[] (P(y_#0) & P(y_#0))') }];
    const e = add(d, 'hyp', [], { ...ctx(vs), hyps: H, fml: F('y == z') });
    const g = add(d, 'hyp', [], { ...ctx(vs), hyps: H, fml: F('[] (P(y_#0) & P(y_#0))') });
    expect(text(d, add(d, 'eqhE', [e, g], { fml: F('[] (P(z_#0) & P(y_#0))') }))).toBe('□(P(z_{▢0}) ∧ P(y_{▢0}))');
    expect(tryAdd(d, 'eqhE', [e, g], { fml: F('[] (P(y_#0) & P(c))') })).toThrow('some occurrences of s replaced by t');
    // the hypothesis y ≡ z rewritten into z ≡ z
    expect(text(d, add(d, 'eqhE', [e, e], { fml: F('z == z') }))).toBe('z ≡ z');
    expect(allGood(d)).toBe(true);
  });
  it('a value at another node, reached from the focus: @1 P(y_1) to @1 P(z_1)', () => {
    const d = deriv();
    const vs = ['y', 'z'], H = [{ node: 0, f: F('y == z') }, { node: 0, f: F('@1 P(y_1)') }];
    const e = add(d, 'hyp', [], { ...ctx(vs), hyps: H, fml: F('y == z') });
    const g = add(d, 'hyp', [], { ...ctx(vs), hyps: H, fml: F('@1 P(y_1)') });
    expect(text(d, add(d, 'eqhE', [e, g], { fml: F('@1 P(z_1)') }))).toBe('@1 P(z_1)');
    expect(allGood(d)).toBe(true);
  });
  it('at ◇ι: o ≡ p and ◇_o P(o⦃▢0⦄) give ◇_p P(p⦃▢0⦄)', () => {
    const d = deriv();
    const vs = ['o', 'p'], H = [{ node: 0, f: F('o == p') }, { node: 0, f: F('<>_o P(o{#0})') }];
    const e = add(d, 'hyp', [], { ...ctx(vs), hyps: H, fml: F('o == p') });
    const g = add(d, 'hyp', [], { ...ctx(vs), hyps: H, fml: F('<>_o P(o{#0})') });
    const r = add(d, 'eqhE', [e, g], { fml: F('<>_p P(p{#0})') });
    expect(text(d, r)).toBe('◇_p P(p⦃▢0⦄)');
    expect(allGood(d)).toBe(true);
  });
  it('at a product: u ≡ v rewrites u.1', () => {
    const d = deriv();
    const vs = ['u', 'v'], H = [{ node: 0, f: F('u == v') }, { node: 0, f: F('P(u.1) & P(u.2)') }];
    const e = add(d, 'hyp', [], { ...ctx(vs), hyps: H, fml: F('u == v') });
    const g = add(d, 'hyp', [], { ...ctx(vs), hyps: H, fml: F('P(u.1) & P(u.2)') });
    expect(text(d, add(d, 'eqhE', [e, g], { fml: F('P(v.1) & P(u.2)') }))).toBe('P(v.1) ∧ P(u.2)');
  });
});

describe('law', () => {
  it('comprehension at an edge: on in the system, at an arrow', () => {
    const ty = parseTy('[]base');
    const row = { law: 'onto', half: 'box', kind: 'edge', other: 1, ty };
    expect(tryAdd(deriv(), 'law', [], { ...ctx([]), ...row })).toThrow('is off');
    const d = deriv({ strong: { 'onto.box.edge': true } });
    const n = add(d, 'law', [], { ...ctx([]), ...row });
    expect(L(d, n).concl).toEqual(lawInstance('onto', 'box', 'edge', { focus: 0, other: 1, ty }).post);
    expect(text(d, n)).toBe('∀x₁:@1 ι, ∃x₂:□ι, x₂[1] ≡ x₁');
    // no arrow 0 → 2 in K
    expect(tryAdd(d, 'law', [], { ...ctx([], [0, 1, 2]), ...row, other: 2 })).toThrow('no arrow 0 → 2');
    expect(tryAdd(d, 'law', [], { ...ctx([]), ...row, law: 'inj' })).toThrow('use law (inj)');
    expect(allGood(d)).toBe(true);
  });
  it('gated by the axiom: T\'s loop, 4\'s composite', () => {
    const loop = { law: 'onto', half: 'dia', kind: 'loop', ty: parseTy('<>base') };
    expect(tryAdd(deriv({ strong: { 'onto.dia.loop': true } }), 'law', [], { ...ctx([]), ...loop }))
      .toThrow('needs T on');
    const d = deriv({ T: true, Four: true, strong: { 'onto.dia.loop': true, 'onto.box.comp': true } });
    add(d, 'law', [], { ...ctx([]), ...loop });
    // 4: 0 → 2 by composition
    const n = add(d, 'law', [], { ...ctx([], [0, 1, 2]), law: 'onto', half: 'box', kind: 'comp', other: 2,
      ty: parseTy('[]base') });
    expect(L(d, n).concl).toEqual(F('all n:@2 []base ex o:[]base nu2 @#0 (o_#0 = n@2[#0]@#0)'));
    expect(allGood(d)).toBe(true);
  });
  it('D\'s rows: axioms, under ¬ν¬', () => {
    const d = deriv({ D: true, strong: { 'inj.box.ser': true } });
    const n = add(d, 'law', [], { ...ctx([], [0]), law: 'inj', half: 'box', kind: 'ser', ty: parseTy('[]base') });
    expect(L(d, n).concl).toEqual(F('~ nu0 ~ (all n:[]base all o:[]base (o[#0] == n[#0] -> o == n))'));
    expect(allGood(d)).toBe(true);
  });
  it('necessity of distinctness (inj box edge): from @1 (y_1 = z_1), y ≡ z', () => {
    const d = deriv({ strong: { 'inj.box.edge': true } });
    const pre = hyp(d, '@1 (y_1 = z_1)', ['y', 'z']);
    const n = add(d, 'lawInj', [pre], { kind: 'edge', other: 1, fml: F('y == z') });
    expect(text(d, n)).toBe('y ≡ z');
    expect(tryAdd(d, 'lawInj', [pre], { kind: 'edge', other: 1, fml: F('z == y') }))
      .toThrow('must be the row\'s premise, z[1] ≡ y[1]');
    expect(tryAdd(d, 'lawInj', [pre], { kind: 'edge', other: 1, fml: F('P(c)') })).toThrow('x ≡ y for necessary');
    expect(allGood(d)).toBe(true);
  });
  it('its ◇ form (inj dia edge), and a lift (inj box comp)', () => {
    const d = deriv({ Four: true, strong: { 'inj.dia.edge': true, 'inj.box.comp': true } });
    const pre = hyp(d, '@1 <>0_{o{1}} <>0_{p{1}} (o{1} = p{1})', ['o', 'p']);
    expect(text(d, add(d, 'lawInj', [pre], { kind: 'edge', other: 1, fml: F('o == p') }))).toBe('o ≡ p');
    const pl = hyp(d, 'nu1 @#0 (y_#0 = z_#0)', ['y', 'z']);
    expect(text(d, add(d, 'lawInj', [pl], { kind: 'comp', other: 1, fml: F('y == z') }))).toBe('y ≡ z');
    expect(allGood(d)).toBe(true);
  });
  it('comprehension gives the Barcan form for necessary objects: (∀y:□ι □P(y_▢0)) → □∀x P(x)', () => {
    const d = deriv({ strong: { 'onto.box.edge': true } });
    const H = F('all y:[]base [] P(y_#0)'), E = F('@1 (z_1 = n)');
    const c1 = { tree: [0, 1], vars: ['n'], focus: 0, hyps: [{ node: 0, f: H }] };
    const c2 = { ...c1, vars: ['n', 'z'], hyps: [{ node: 0, f: H }, { node: 0, f: E }] };
    const l1 = add(d, 'law', [], { ...c1, law: 'onto', half: 'box', kind: 'edge', other: 1, ty: parseTy('[]base') });
    const l2 = add(d, 'allE', [l1], { term: tm('@1 n') });
    expect(text(d, l2)).toBe('∃x₁:□ι, @1 (x₁_1 = n)');
    const l4 = add(d, 'gotoE', [add(d, 'hyp', [], { ...c2, fml: E })]);
    const l6 = add(d, 'allE', [add(d, 'hyp', [], { ...c2, fml: H })], { term: tm('z') });
    const l8 = add(d, 'gotoE', [add(d, 'nuE', [l6], { target: 1 })]);
    const l9 = add(d, 'eqE', [l4, l8], { fml: F('P(n)', 1) });
    const l11 = add(d, 'exE', [l2, add(d, 'gotoI', [l9], { source: 0 })]);
    const l13 = add(d, 'allI', [add(d, 'gotoE', [l11])], { x: 'n' });
    const l15 = add(d, 'nuI', [add(d, 'gotoI', [l13], { source: 0 })], { leaf: 1 });
    const l16 = add(d, 'impI', [l15], { fml: H });
    expect(text(d, l16)).toBe('(∀x₁:□ι, □P(x₁_{▢0})) → □∀x₁, P(x₁)');
    expect([L(d, l16).tree, L(d, l16).hyps]).toEqual([[0], []]);
    expect(allGood(d)).toBe(true);
  });
});
