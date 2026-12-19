/** Stage 4b core (plan §11.6, 4b step 2): `≡` as Lean's `WFF.eqH`, its display, the strong laws'
 *  formulas as Lean's `LawInst`. */
import { describe, expect, it } from 'vitest';
import type { Env } from '../src/core/env';
import { eqH, etaTerm } from '../src/core/eqh';
import { lawInstance } from '../src/core/laws';
import { deepEqual, type WFF } from '../src/core/syntax';
import { kSystem, type Half, type Kind, type Law, type ModalSys } from '../src/core/system';
import { wfProblem } from '../src/core/wf';
import { parseAt, parseTy } from '../src/notation/parse';
import { printList, printText } from '../src/notation/print';

const sig = {
  funcs: [{ name: 'c', arity: 0 }, { name: 'f', arity: 1 }],
  rels: [{ name: 'P', arity: 1 }, { name: 'Q', arity: 0 }],
};
const reg = { 0: null, 1: 0, 2: 1 };
const vars = {
  y: { node: 0, ty: parseTy('[]base') },
  z: { node: 0, ty: parseTy('[]base') },
  o: { node: 0, ty: parseTy('<>base') },
  p: { node: 0, ty: parseTy('<>base') },
  u: { node: 0, ty: parseTy('base * base') },
  v: { node: 0, ty: parseTy('base * base') },
  a: { node: 0, ty: parseTy('@1 base') },
  b: { node: 0, ty: parseTy('@1 base') },
  y1: { node: 1, ty: parseTy('[]base') },
  z1: { node: 1, ty: parseTy('[]base') },
  o1: { node: 1, ty: parseTy('<>base') },
  p1: { node: 1, ty: parseTy('<>base') },
};
const env = (sys: Partial<ModalSys> = {}): Env => ({ sig, sys: { ...kSystem(), ...sys }, reg, vars });
const F = (s: string, at = 0): WFF => parseAt(s, at, sig, vars);
const show = (f: WFF, at = 0) => printText(f, at);
const ALL = Object.keys(vars).filter((x) => vars[x as keyof typeof vars].node === 0);
const P01 = { tree: [0, 1], vars: ALL };

describe('≡, Lean\'s WFF.eqH', () => {
  it('at ι it is =', () => {
    expect(F('c == f(c)')).toEqual(F('c = f(c)'));
    expect(show(F('c == f(c)'))).toBe('c = f(c)');
  });
  it('at □ι: □(y_▢0 = z_▢0), the form the Lean export checked (spike)', () => {
    expect(F('y == z')).toEqual(F('[] (y_#0 = z_#0)'));
    expect(show(F('y == z'))).toBe('y ≡ z');
    expect(show(F('[] (y_#0 = z_#0)'))).toBe('y ≡ z');
    expect(wfProblem(env(), F('y == z'), P01, 0)).toBe('');
    // the same read at node 1 sits under ν_1
    expect(F('y == z', 1)).toEqual(F('[] (y_#0 = z_#0)', 1));
  });
  it('at ◇ι: □(either present → both present, contents =)', () => {
    const unfolded = '[] ((<>0_{o{#0}} T | <>0_{p{#0}} T) -> <>0_{o{#0}} <>0_{p{#0}} (o{#0} = p{#0}))';
    expect(F('o == p')).toEqual(F(unfolded));
    expect(show(F(unfolded))).toBe('o ≡ p');
    expect(wfProblem(env(), F('o == p'), P01, 0)).toBe('');
  });
  it('at products and @t types', () => {
    expect(F('u == v')).toEqual(F('u.1 = v.1 & u.2 = v.2'));
    expect(show(F('u == v'))).toBe('u ≡ v');
    expect(F('a == b')).toEqual(F('@1 (a@1 = b@1)'));
    expect(show(F('@1 (a@1 = b@1)'))).toBe('a ≡ b');
  });
  it('under quantifiers, and typed ≡', () => {
    expect(show(F('all x:[]base x == x'))).toBe('∀x₁:□ι, x₁ ≡ x₁');
    expect(F('all x:<>base ex w:<>base x ≡ w')).toEqual(F('all x:<>base ex w:<>base ' +
      '[] ((<>0_{x{#0}} T | <>0_{w{#0}} T) -> <>0_{x{#0}} <>0_{w{#0}} (x{#0} = w{#0}))'));
  });
  it('shown only for two addresses: other unfoldings stay as typed', () => {
    expect(show(F('c = c & f(c) = c'))).toBe('c = c ∧ f(c) = c');
    expect(show(F('[] (c = f(c))'))).toBe('□(c = f(c))');
    expect(show(F('[] (y_#0 = c)'))).toBe('□(y_{▢0} = c)');
    // with abbreviations off, the unfolding
    expect(printText(F('y == z'), 0, false)).toBe('ν_0 @▢0 (y[▢0]@▢0 = z[▢0]@▢0)');
  });
  it('errors: types must agree, and be known', () => {
    expect(() => F('y == o')).toThrow('one type');
    expect(() => parseAt('y == z', 0, sig)).toThrow('variables\' types');
  });
  it('η-expansion (Lean Term.eta)', () => {
    expect(etaTerm(parseTy('[]base'), { root: { free: 'y' }, steps: [] })).toEqual({ k: 'nutm', b: { k: 'atm',
      t: { bnd: 0 }, b: { k: 'var', v: { root: { free: 'y' }, steps: [{ k: 'app', w: { bnd: 0 } }, { k: 'at', w: { bnd: 0 } }] } } } });
    expect(eqH(parseTy('1'), { k: 'unit' }, { k: 'unit' }, { free: 0 })).toEqual({ k: 'top' });
  });
});

describe('the strong laws, Lean\'s LawInst', () => {
  const inst = (law: Law, half: Half, kind: Kind, a: Partial<Parameters<typeof lawInstance>[3]>) =>
    lawInstance(law, half, kind, { focus: 0, ty: parseTy('[]base'), ...a });
  const yv = { k: 'var' as const, v: { root: { free: 'y' }, steps: [] } };
  const zv = { k: 'var' as const, v: { root: { free: 'z' }, steps: [] } };
  const ov = { k: 'var' as const, v: { root: { free: 'o' }, steps: [] } };
  const pv = { k: 'var' as const, v: { root: { free: 'p' }, steps: [] } };
  const fv = (x: string) => ({ k: 'var' as const, v: { root: { free: x }, steps: [] } });

  it('comprehension and naming at an edge: the forms the Lean export checked (spike)', () => {
    const cb = inst('onto', 'box', 'edge', { other: 1 });
    expect(cb.pre).toBeNull();
    expect(cb.post).toEqual(F('all n:@1 base ex o:[]base @1 (o_1 = n@1)'));
    const nm = inst('onto', 'dia', 'edge', { other: 1, ty: parseTy('<>base') });
    expect(nm.post).toEqual(F('all n:@1 base ex o:<>base @1 <>0_{o{1}} (o{1} = n@1)'));
    expect(show(nm.post)).toBe('∀x₁:@1 ι, ∃x₂:◇ι, @1 ◇⁰_{x₂⦃1⦄} (x₂⦃1⦄ = x₁@1)');
  });
  it('necessity of distinctness and its ◇ form: premise and conclusion', () => {
    const nd = inst('inj', 'box', 'edge', { other: 1, x: yv, y: zv });
    expect(nd.pre).toEqual(F('@1 (y_1 = z_1)'));
    expect(nd.post).toEqual(F('y == z'));
    const dd = inst('inj', 'dia', 'edge', { other: 1, ty: parseTy('<>base'), x: ov, y: pv });
    expect(dd.pre).toEqual(F('@1 <>0_{o{1}} <>0_{p{1}} (o{1} = p{1})'));
    expect(dd.post).toEqual(F('o == p'));
  });
  it('lifts: inj under ν at the lift pair\'s second place', () => {
    const lb = inst('inj', 'box', 'comp', { other: 1, x: yv, y: zv });
    expect(lb.pre).toEqual(F('nu1 @#0 (y_#0 = z_#0)'));
    const ld = inst('inj', 'dia', 'eucl', { other: 1, ty: parseTy('<>base'), x: ov, y: pv });
    expect(ld.pre).toEqual(F('nu1 @#0 ((<>0_{o{#0}} T | <>0_{p{#0}} T) -> <>0_{o{#0}} <>0_{p{#0}} (o{#0} = p{#0}))'));
  });
  it('D\'s rows at some successor', () => {
    expect(inst('onto', 'box', 'ser', {}).post)
      .toEqual(F('~ nu0 ~ (all n:@#0 base ex o:[]base @#0 (o_#0 = n@#0))'));
    expect(inst('inj', 'box', 'ser', {}).post)
      .toEqual(F('~ nu0 ~ (all n:[]base all o:[]base (o[#0] == n[#0] -> o == n))'));
  });
  it('the lift onto rows (4, 5)', () => {
    expect(inst('onto', 'box', 'comp', { other: 1 }).post)
      .toEqual(F('all n:@1 []base ex o:[]base nu1 @#0 (o_#0 = n@1[#0]@#0)'));
    expect(inst('onto', 'dia', 'eucl', { other: 1, ty: parseTy('<>base') }).post)
      .toEqual(F('all n:<>base ex o:@1 <>base [] ((<>0_{o@1{#0}} T | <>0_{n{#0}} T) -> ' +
        '<>0_{o@1{#0}} <>0_{n{#0}} (o@1{#0} = n{#0}))'));
  });
  it('every row is well formed where its pair is', () => {
    const rows: [Law, Half][] = [['onto', 'box'], ['onto', 'dia'], ['inj', 'box'], ['inj', 'dia']];
    // [kind, flags, focus, other, tree, laws]: 5's onto rows read a pair (s, focus) with focus → s
    // (Lean ontoLiftBE: LiftK eucl s focus); its inj rows a pair (focus, t) with t → focus.
    const cases: [Kind, Partial<ModalSys>, number, number, number[], Law[]?][] = [
      ['edge', {}, 0, 1, [0, 1]],
      ['loop', { T: true }, 0, 0, [0]],
      ['conv', { B: true }, 0, 1, [0, 1]],
      ['ser', { D: true }, 0, 0, [0]],
      ['comp', { Four: true }, 0, 1, [0, 1, 2]],
      ['eucl', { Five: true }, 1, 0, [0, 1, 2], ['inj']],
      ['eucl', { Five: true }, 0, 1, [0, 1, 2], ['onto']],
    ];
    for (const [kind, sys, focus, other, tree, laws] of cases) {
      for (const [law, half] of rows.filter(([l]) => !laws || laws.includes(l))) {
        const ty = parseTy(half === 'box' ? '[]base' : '<>base');
        const sfx = focus === 1 ? '1' : '';
        const [x, y] = (half === 'box' ? ['y', 'z'] : ['o', 'p']).map((n) => fv(n + sfx));
        const r = lawInstance(law, half, kind, { focus, other, ty, x, y });
        const P = { tree, vars: ['y', 'z', 'o', 'p'].map((n) => n + sfx) };
        const what = `${law} ${half} ${kind}`;
        expect(wfProblem(env(sys), r.post, P, focus), what).toBe('');
        if (r.pre) expect(wfProblem(env(sys), r.pre, P, focus), what).toBe('');
        expect(deepEqual(r.pre === null, law === 'onto' || kind === 'ser'), what).toBe(true);
      }
    }
  });
});

describe('quantifiers with a comma or a dot (user, 2026-12-19)', () => {
  it('typed with a comma or a dot, with or without spaces around the colon', () => {
    expect(F('all x : base, P(x)')).toEqual(F('all x P(x)'));
    expect(F('ex x : base. P(x)')).toEqual(F('ex x P(x)'));
    expect(F('all x, P(x) -> Q')).toEqual(F('all x (P(x) -> Q)'));
    expect(F('all y : []base, ex w:[]base, y == w')).toEqual(F('all y:[]base ex w:[]base y == w'));
  });
  it('printed with a comma; bracketed only when something follows', () => {
    expect(show(F('all x P(x) -> Q'))).toBe('(∀x₁, P(x₁)) → Q');
    expect(show(F('Q -> all x P(x)'))).toBe('Q → ∀x₁, P(x₁)');
    expect(show(F('~ all x P(x) & Q'))).toBe('(¬∀x₁, P(x₁)) ∧ Q');
    expect(show(F('all u:(base * base) P(u.1)'))).toBe('∀x₁:(ι × ι), P(x₁.1)');
  });
  it('in a list (a context row), a scope that runs to its end is bracketed when more follows', () => {
    const o = { abbrev: true, html: false };
    expect(printList([{ f: F('all x P(x)'), at: 0 }, { f: F('Q'), at: 0 }, { f: F('ex x P(x)'), at: 0 }], o))
      .toEqual(['(∀x₁, P(x₁))', 'Q', '∃x₁, P(x₁)']);
  });
  it('what is printed reads back as the same formula', () => {
    for (const s of ['all x P(x) -> Q', 'Q -> all x (P(x) & ex w P(w))', '~ all x P(x) & Q',
      'all y:[]base ex w:[]base y == w', 'all u:(base * base) ex v:@1 base (P(u.1) | @1 P(v@1))',
      '[] all x P(x) -> all y:[]base [] P(y_#0)', 'all q:<>base (<>_q P(q{#0}) -> <> ex x P(x))']) {
      const f = F(s);
      expect(F(show(f)), s).toEqual(f);
    }
  });
});
