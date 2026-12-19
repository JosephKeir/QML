/** Stage 3's rules (plan §10.8 step 3): quantifiers at any type, the new term lines. */
import { describe, expect, it } from 'vitest';
import { applyLine, checkDerivation, envOf } from '../src/check/check';
import type { Derivation, FormulaLine, Line, TermLine } from '../src/core/line';
import { fromJSON, toJSON } from '../src/core/serialize';
import type { Ty } from '../src/core/syntax';
import { kSystem } from '../src/core/system';
import { parseAt, parseTerm, parseTy } from '../src/notation/parse';
import { printTerm, printText, printTy } from '../src/notation/print';

const sig = {
  funcs: [{ name: 'c', arity: 0 }, { name: 'd', arity: 0 }],
  rels: [{ name: 'P', arity: 1 }, { name: 'Q', arity: 1 }],
};
const F = (s: string, at = 0) => parseAt(s, at, sig);
const tm = (s: string) => parseTerm(s, sig);

function deriv(vars: Record<string, [number, string]>, registry: Record<number, number | null> = { 0: null },
  sys = {}): Derivation {
  return { format: 'qml-v14-derivation', version: 2, signature: sig, system: { ...kSystem(), ...sys }, registry,
    variables: Object.fromEntries(Object.entries(vars).map(([x, [node, t]]) => [x, { node, ty: parseTy(t) as Ty }])),
    lines: [] };
}
function add(d: Derivation, rule: string, cites: number[] = [], params: Record<string, unknown> = {}): number {
  const c = cites.map((x) => x - 1);
  d.lines.push({ ...applyLine(envOf(d), c.map((x) => d.lines[x]), rule, params), rule, cites: c, params } as Line);
  return d.lines.length;
}
const L = (d: Derivation, n: number) => d.lines[n - 1] as FormulaLine;
const T = (d: Derivation, n: number) => d.lines[n - 1] as TermLine;
const text = (d: Derivation, n: number) => printText(L(d, n).concl, L(d, n).focus);
const allGood = (d: Derivation) => checkDerivation(d).every((r) => !r.errors.length && !r.badCites.length);
const tryAdd = (d: Derivation, rule: string, cites: number[], params: Record<string, unknown> = {}) =>
  () => applyLine(envOf(d), cites.map((x) => d.lines[x - 1]), rule, params);
const tyOf = (d: Derivation, n: number) => printTy(T(d, n).ty, { abbrev: true, html: false });

describe('quantifiers at modal types', () => {
  it('converse Barcan for necessary objects, in K: □∀x P(x) → ∀y:□ι □P(y_▢0)', () => {
    const d = deriv({ y: [0, '[]base'] }, { 0: null, 1: 0 });
    const h = add(d, 'hyp', [], { tree: [0, 1], focus: 0, vars: ['y'], hyps: [], fml: F('[]all x P(x)') });
    const e = add(d, 'nuE', [h], { target: 1 });
    const g = add(d, 'gotoE', [e]);
    const a = add(d, 'allE', [g], { term: tm('y_1') });
    expect(text(d, a)).toBe('P(y_1)');
    const b = add(d, 'gotoI', [a], { source: 0 });
    const n = add(d, 'nuI', [b], { leaf: 1 });
    expect(text(d, n)).toBe('□P(y_{▢0})');
    const q = add(d, 'allI', [n], { x: 'y' });
    const r = add(d, 'impI', [q], { fml: F('[]all x P(x)') });
    expect(text(d, r)).toBe('(□∀x₁, P(x₁)) → ∀x₁:□ι, □P(x₁_{▢0})');
    expect([L(d, r).tree, L(d, r).vars, L(d, r).hyps]).toEqual([[0], [], []]);
    expect(allGood(d)).toBe(true);
    expect(allGood(fromJSON(toJSON(d)))).toBe(true);
  });

  it('∀E at □c, typed or built as term lines (c at a frozen leaf, at, nu)', () => {
    const d = deriv({}, { 0: null, 1: 0 });
    const h = add(d, 'hyp', [], { tree: [0], focus: 0, vars: [], hyps: [], fml: F('all y:[]base []P(y_#0)') });
    const a = add(d, 'allE', [h], { term: tm('[]c') });
    expect(text(d, a)).toBe('□P(c)');
    const c = add(d, 'fn', [], { f: 'c', tree: [0, 1], focus: 1, vars: [], frozen: [1] });
    const at = add(d, 'atT', [c], { source: 0 });
    expect([printTerm(T(d, at).term, { abbrev: true, html: false }), tyOf(d, at)]).toEqual(['@1 c', '@1 ι']);
    const nu = add(d, 'nuT', [at], { leaf: 1 });
    expect([printTerm(T(d, nu).term, { abbrev: true, html: false }), tyOf(d, nu), T(d, nu).tree]).toEqual(['□c', '□ι', [0]]);
    const b = add(d, 'allE', [h, nu]);
    expect(L(d, b).concl).toEqual(L(d, a).concl);
    expect(allGood(d)).toBe(true);
    expect(allGood(fromJSON(toJSON(d)))).toBe(true);
  });

  it('in T, a necessary object\'s value at the node itself: ∀y:□ι (□P(y_▢0) → P(y_0))', () => {
    const d = deriv({ y: [0, '[]base'] }, { 0: null }, { T: true });
    const h = add(d, 'hyp', [], { tree: [0], focus: 0, vars: ['y'], hyps: [], fml: F('[]P(y_#0)') });
    const e = add(d, 'nuE', [h], { target: 0 });
    const g = add(d, 'gotoE', [e]);
    expect(text(d, g)).toBe('P(y_0)');
    const i = add(d, 'impI', [g], { fml: F('[]P(y_#0)') });
    const q = add(d, 'allI', [i], { x: 'y' });
    expect(text(d, q)).toBe('∀x₁:□ι, □P(x₁_{▢0}) → P(x₁_0)');
    expect(allGood(d)).toBe(true);
  });

  it('products: ∀E at a pair reads .1; the term must be of the slot\'s type', () => {
    const d = deriv({});
    const h = add(d, 'hyp', [], { tree: [0], focus: 0, vars: [], hyps: [], fml: F('all u:(base * base) P(u.1)') });
    const a = add(d, 'allE', [h], { term: tm('<c, d>') });
    expect(text(d, a)).toBe('P(c)');
    expect(tryAdd(d, 'allE', [h], { term: tm('c') })).toThrow('the term is of type ι, but ∀ ranges over ι × ι');
    const u = add(d, 'unit', [], { tree: [0], focus: 0, vars: [] });
    const c = add(d, 'fn', [], { f: 'c', tree: [0], focus: 0, vars: [] });
    const pr = add(d, 'pair', [u, c]);
    expect([printTerm(T(d, pr).term, { abbrev: true, html: false }), tyOf(d, pr)]).toEqual(['⟨(), c⟩', '𝟙 × ι']);
  });

  it('∃ at a type: ∃I checks the term\'s type, ∃E the eigenvariable\'s', () => {
    const d = deriv({ y: [0, '[]base'], z: [0, 'base'] });
    const h = add(d, 'hyp', [], { tree: [0], focus: 0, vars: [], hyps: [], fml: F('[]P(c)') });
    const x = add(d, 'exI', [h], { fml: F('ex y:[]base []P(y_#0)'), term: tm('[]c') });
    expect(text(d, x)).toBe('∃x₁:□ι, □P(x₁_{▢0})');
    expect(tryAdd(d, 'exI', [h], { fml: F('ex y:[]base []P(y_#0)'), term: tm('c') }))
      .toThrow('the term is of type ι, but ∃ ranges over □ι');
    const k = add(d, 'hyp', [], { tree: [0], focus: 0, vars: ['z'], hyps: [{ node: 0, f: F('ex y:[]base []P(y_#0)') }],
      fml: F('P(z)') });
    expect(tryAdd(d, 'exE', [x, k])).toThrow('z is of type ι, but ∃ ranges over □ι');
  });
});

describe('side conditions', () => {
  it('a leaf a variable\'s type mentions cannot be closed', () => {
    const d = deriv({ a: [0, '@1 base'] }, { 0: null, 1: 0 });
    const t = add(d, 'topI', [], { tree: [0, 1], focus: 0, vars: ['a'], hyps: [] });
    expect(tryAdd(d, 'nuI', [t], { leaf: 1 })).toThrow('the type of a mentions 1');
  });
  it('nu needs a frozen leaf of the focus; Wt adds frozen nodes, and never freezes a thawed one', () => {
    const d = deriv({}, { 0: null, 1: 0 });
    const c = add(d, 'fn', [], { f: 'c', tree: [0, 1], focus: 1, vars: [] });
    const at = add(d, 'atT', [c], { source: 0 });
    expect(tryAdd(d, 'nuT', [at], { leaf: 1 })).toThrow('1 is not frozen');
    const c0 = add(d, 'fn', [], { f: 'c', tree: [0], focus: 0, vars: [] });
    const w = add(d, 'Wt', [c0], { tree: [0, 1], vars: [], frozen: [1] });
    expect([T(d, w).frozen, T(d, w).note]).toEqual([[1], ['adding frozen node 1']]);
    expect(tryAdd(d, 'Wt', [at], { tree: [0, 1], vars: [], frozen: [0] })).toThrow('node 0 is not frozen in the line');
  });
  it('a frozen node starts no B converse: at from 1 back to 0 fails', () => {
    const d = deriv({}, { 0: null, 1: 0 }, { B: true });
    const c = add(d, 'fn', [], { f: 'c', tree: [0, 1], focus: 0, vars: [], frozen: [1] });
    expect(tryAdd(d, 'atT', [c], { source: 1 })).toThrow('no arrow 1 → 0');
    const c2 = add(d, 'fn', [], { f: 'c', tree: [0, 1], focus: 0, vars: [] });
    expect(T(d, add(d, 'atT', [c2], { source: 1 })).ty).toEqual({ k: 'at', w: { free: 0 }, a: { k: 'base' } });
  });
});
