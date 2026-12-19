/** Stage 2's rules (plan §9.8 step 3): term lines, the quantifiers and equality. */
import { describe, expect, it } from 'vitest';
import { applyLine, checkDerivation, envOf } from '../src/check/check';
import type { Derivation, FormulaLine, Hyp, Judgement, Line, TermLine } from '../src/core/line';
import { fromJSON, toJSON } from '../src/core/serialize';
import { kSystem } from '../src/core/system';
import { parseAt, parseTerm } from '../src/notation/parse';
import { printTerm, printText } from '../src/notation/print';
import { derivedById, runMacro } from '../src/rules/derived';

const sig = {
  funcs: [{ name: 'c', arity: 0 }, { name: 'd', arity: 0 }, { name: 'f', arity: 1 }],
  rels: [{ name: 'p', arity: 0 }, { name: 'P', arity: 1 }, { name: 'Q', arity: 1 }, { name: 'S', arity: 2 }],
};
const base = { k: 'base' as const };
const F = (s: string, at = 0) => parseAt(s, at, sig);
const H = (node: number, s: string): Hyp => ({ node, f: F(s, node) });

function deriv(vars: Record<string, number>, registry: Record<number, number | null> = { 0: null }): Derivation {
  return { format: 'qml-v14-derivation', version: 2, signature: sig, system: kSystem(), registry,
    variables: Object.fromEntries(Object.entries(vars).map(([x, node]) => [x, { node, ty: base }])), lines: [] };
}
/** Adds a line (cites 1-based, formula lines first); returns its number. */
function add(d: Derivation, rule: string, cites: number[] = [], params: Record<string, unknown> = {}): number {
  const c = cites.map((x) => x - 1);
  if (derivedById(rule)) d.lines.push(...runMacro(envOf(d), d.lines, rule, c, params));
  else d.lines.push({ ...applyLine(envOf(d), c.map((x) => d.lines[x]), rule, params), rule, cites: c, params } as Line);
  return d.lines.length;
}
const L = (d: Derivation, n: number) => d.lines[n - 1] as FormulaLine;
const T = (d: Derivation, n: number) => d.lines[n - 1] as TermLine;
const text = (d: Derivation, n: number) => printText(L(d, n).concl, L(d, n).focus);
const allGood = (d: Derivation) => checkDerivation(d).every((r) => !r.errors.length && !r.badCites.length);
const isThm = (d: Derivation, n: number, goal: string) => {
  const l = L(d, n);
  expect([l.tree, l.vars, l.hyps]).toEqual([[0], [], []]);
  expect(l.concl).toEqual(F(goal));
  expect(allGood(d)).toBe(true);
  expect(allGood(fromJSON(toJSON(d)))).toBe(true);
};
const tryAdd = (d: Derivation, rule: string, cites: number[], params: Record<string, unknown> = {}) =>
  () => applyLine(envOf(d), cites.map((x) => d.lines[x - 1]), rule, params);

describe('term lines', () => {
  it('var: a variable at the focus; fn: functions applied, constants started anywhere', () => {
    const d = deriv({ y: 0, z: 1 }, { 0: null, 1: 0 });
    const v = add(d, 'var', [], { tree: [0], focus: 0, vars: ['y'], name: 'y' });
    const fy = add(d, 'fn', [v], { f: 'f' });
    const ffy = add(d, 'fn', [fy], { f: 'f' });
    expect(printTerm(T(d, ffy).term, { abbrev: true, html: false })).toBe('f(f(y))');
    const c = add(d, 'fn', [], { f: 'c', tree: [0, 1], focus: 1, vars: [] });
    expect([T(d, c).focus, T(d, c).term]).toEqual([1, parseTerm('c', sig)]);
    expect(allGood(d)).toBe(true);
  });
  it('refuses a variable away from the focus, and arguments from different views', () => {
    const d = deriv({ y: 0, z: 1 }, { 0: null, 1: 0 });
    expect(tryAdd(d, 'var', [], { tree: [0, 1], focus: 0, vars: ['z'], name: 'z' })).toThrow('lives at node 1');
    expect(tryAdd(d, 'var', [], { tree: [0], focus: 0, vars: [], name: 'y' })).toThrow('not in the view');
    const a = add(d, 'var', [], { tree: [0], focus: 0, vars: ['y'], name: 'y' });
    const b = add(d, 'fn', [], { f: 'c', tree: [0], focus: 0, vars: [] });
    expect(tryAdd(d, 'fn', [a], { f: 'c' })).toThrow('cites no lines');
    expect(tryAdd(d, 'fn', [], { f: 'f' })).toThrow('cites 1 term line');
    d.signature = { ...sig, funcs: [...sig.funcs, { name: 'g', arity: 2 }] };
    expect(tryAdd(d, 'fn', [a, b], { f: 'g' })).toThrow('same tree, variables and focus');
  });
  it('a formula line is not a term line, nor the reverse', () => {
    const d = deriv({ y: 0 });
    const h = add(d, 'hyp', [], { tree: [0], focus: 0, vars: ['y'], hyps: [], fml: F('P(y)') });
    const v = add(d, 'var', [], { tree: [0], focus: 0, vars: ['y'], name: 'y' });
    expect(tryAdd(d, 'eqI', [h])).toThrow('needs to be a term line');
    expect(tryAdd(d, 'andE1', [v])).toThrow('is a term line');
  });
});

describe('∀', () => {
  it('∀x(P(x) → Q(x)) → (∀x P(x) → ∀x Q(x))', () => {
    const d = deriv({ y: 0 });
    const A = 'all u. P(u) -> Q(u)', B = 'all u P(u)';
    const ctx = { tree: [0], focus: 0, vars: ['y'] };
    const a = add(d, 'hyp', [], { ...ctx, hyps: [H(0, B)], fml: F(A) });
    const b = add(d, 'hyp', [], { ...ctx, hyps: [H(0, A)], fml: F(B) });
    const y = add(d, 'var', [], { ...ctx, name: 'y' });
    const a1 = add(d, 'allE', [a, y]);
    expect(text(d, a1)).toBe('P(y) → Q(y)');
    const b1 = add(d, 'allE', [b, y]);
    const q = add(d, 'impE', [a1, b1]);
    const g = add(d, 'allI', [q], { x: 'y' });
    expect([text(d, g), L(d, g).vars]).toEqual(['∀x₁, Q(x₁)', []]);
    const i1 = add(d, 'impI', [g], { fml: F(B) });
    isThm(d, add(d, 'impI', [i1], { fml: F(A) }), 'all u (P(u) -> Q(u)) -> (all u P(u)) -> all u Q(u)');
  });
  it('∀I: the variable at the focus, mentioned by no hypothesis', () => {
    const d = deriv({ y: 0, z: 1 }, { 0: null, 1: 0 });
    const h = add(d, 'hyp', [], { tree: [0], focus: 0, vars: ['y'], hyps: [], fml: F('P(y)') });
    expect(tryAdd(d, 'allI', [h], { x: 'y' })).toThrow('a hypothesis at 0 mentions y');
    const t = add(d, 'topI', [], { tree: [0, 1], focus: 0, vars: ['z'], hyps: [] });
    expect(tryAdd(d, 'allI', [t], { x: 'z' })).toThrow('lives at node 1, not at the focus 0');
    expect(tryAdd(d, 'allI', [t], { x: 'y' })).toThrow('not in the line\'s context');
  });
  it('∀E: the term line in the line\'s view', () => {
    const d = deriv({ y: 0 });
    const h = add(d, 'hyp', [], { tree: [0], focus: 0, vars: [], hyps: [], fml: F('all u P(u)') });
    const y = add(d, 'var', [], { tree: [0], focus: 0, vars: ['y'], name: 'y' });
    expect(tryAdd(d, 'allE', [h, y])).toThrow('weaken one');
    const c = add(d, 'fn', [], { f: 'c', tree: [0], focus: 0, vars: [] });
    expect(text(d, add(d, 'allE', [h, c]))).toBe('P(c)');
  });
});

describe('∃', () => {
  it('∃x∀y S(x, y) → ∀y∃x S(x, y)', () => {
    const d = deriv({ a: 0, b: 0 });
    const E = 'ex u all v S(u, v)';
    const e = add(d, 'hyp', [], { tree: [0], focus: 0, vars: ['b'], hyps: [], fml: F(E) });
    const s = add(d, 'hyp', [], { tree: [0], focus: 0, vars: ['a', 'b'], hyps: [H(0, E)], fml: F('all v S(a, v)') });
    const tb = add(d, 'var', [], { tree: [0], focus: 0, vars: ['a', 'b'], name: 'b' });
    const ab = add(d, 'allE', [s, tb]);
    const ta = add(d, 'var', [], { tree: [0], focus: 0, vars: ['a', 'b'], name: 'a' });
    const ex = add(d, 'exI', [ab, ta], { fml: F('ex u S(u, b)') });
    const el = add(d, 'exE', [ex, e]); // either order
    expect([text(d, el), L(d, el).vars, L(d, el).hyps.length]).toEqual(['∃x₁, S(x₁, b)', ['b'], 1]);
    const g = add(d, 'allI', [el], { x: 'b' });
    isThm(d, add(d, 'impI', [g], { fml: F(E) }), 'ex u all v S(u, v) -> all v ex u S(u, v)');
  });
  it('∃I: the target with t for x₁ is the line', () => {
    const d = deriv({});
    const h = add(d, 'hyp', [], { tree: [0], focus: 0, vars: [], hyps: [], fml: F('S(c, c)') });
    const c = add(d, 'fn', [], { f: 'c', tree: [0], focus: 0, vars: [] });
    expect(text(d, add(d, 'exI', [h, c], { fml: F('ex u S(u, c)') }))).toBe('∃x₁, S(x₁, c)');
    expect(text(d, add(d, 'exI', [h, c], { fml: F('ex u S(u, u)') }))).toBe('∃x₁, S(x₁, x₁)');
    expect(tryAdd(d, 'exI', [h, c], { fml: F('ex u S(u, d)') })).toThrow('is not the cited line');
  });
  it('∃E: the eigenvariable new, assumed of, and not in the conclusion', () => {
    const d = deriv({ a: 0 });
    const e = add(d, 'hyp', [], { tree: [0], focus: 0, vars: [], hyps: [], fml: F('ex u P(u)') });
    const k = add(d, 'hyp', [], { tree: [0], focus: 0, vars: ['a'], hyps: [H(0, 'ex u P(u)')], fml: F('P(a)') });
    expect(tryAdd(d, 'exE', [e, k])).toThrow('the conclusion mentions a');
    const t = add(d, 'topI', [], { tree: [0], focus: 0, vars: ['a'], hyps: [H(0, 'ex u P(u)')] });
    expect(tryAdd(d, 'exE', [e, t])).toThrow('must assume φ[a]');
  });
});

describe('=', () => {
  it('∀x∀y (x = y → y = x)', () => {
    const d = deriv({ a: 0, b: 0 });
    const ctx = { tree: [0], focus: 0, vars: ['a', 'b'] };
    const h = add(d, 'hyp', [], { ...ctx, hyps: [], fml: F('a = b') });
    const ta = add(d, 'var', [], { ...ctx, name: 'a' });
    const r = add(d, 'eqI', [ta]);
    expect([text(d, r), L(d, r).hyps]).toEqual(['a = a', []]);
    const w = add(d, 'W', [r], { tree: [0], vars: ['a', 'b'], hyps: [H(0, 'a = b')] });
    const s = add(d, 'eqE', [w, h], { fml: F('b = a') }); // either order
    expect(text(d, s)).toBe('b = a');
    const i = add(d, 'impI', [s], { fml: F('a = b') });
    isThm(d, add(d, 'allI', [add(d, 'allI', [i], { x: 'b' })], { x: 'a' }), 'all u all v (u = v -> v = u)');
  });
  it('=E rewrites only at the focus: c = d says nothing of c and d at another node', () => {
    const d = deriv({}, { 0: null, 1: 0 });
    const ctx = { tree: [0, 1], focus: 0, vars: [], hyps: [H(0, 'c = d'), H(0, '@1 P(c) & P(c)')] };
    const e = add(d, 'hyp', [], { ...ctx, fml: F('c = d') });
    const l = add(d, 'hyp', [], { ...ctx, fml: F('@1 P(c) & P(c)') });
    expect(text(d, add(d, 'eqE', [e, l], { fml: F('@1 P(c) & P(d)') }))).toBe('@1 P(c) ∧ P(d)');
    expect(tryAdd(d, 'eqE', [e, l], { fml: F('@1 P(d) & P(c)') })).toThrow('only occurrences read at the focus');
    expect(tryAdd(d, 'eqE', [e, l], { fml: F('@1 P(c) & Q(d)') })).toThrow('some occurrences of s replaced by t');
  });
});

describe('with modal operators', () => {
  it('□∀x P(x) → □P(c), the constant read at the new node', () => {
    const d = deriv({}, { 0: null, 1: 0 });
    const h = add(d, 'hyp', [], { tree: [0, 1], focus: 0, vars: [], hyps: [], fml: F('[] all u P(u)') });
    const b = add(d, 'boxE', [h], { target: 1 });
    expect([L(d, b).focus, text(d, b)]).toEqual([1, '∀x₁, P(x₁)']);
    const c = add(d, 'fn', [], { f: 'c', tree: [0, 1], focus: 1, vars: [] });
    const p = add(d, 'allE', [b, c]);
    const bi = add(d, 'boxI', [p]);
    isThm(d, add(d, 'impI', [bi], { fml: F('[] all u P(u)') }), '[] all u P(u) -> [] P(c)');
  });
});

describe('notes', () => {
  it('∀I and ∃E say what they generalise and discharge', () => {
    const d = deriv({ y: 0 });
    const t = add(d, 'topI', [], { tree: [0], focus: 0, vars: ['y'], hyps: [] });
    expect((L(d, add(d, 'allI', [t], { x: 'y' })) as Judgement).note).toEqual(['generalising y']);
  });
});
