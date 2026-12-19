/** Stage 4a's rules (plan §11.6 step 3): ◇⁰I/E, diatm, ◇_x's derived rules, openings in contexts. */
import { describe, expect, it } from 'vitest';
import { applyLine, checkDerivation, envOf } from '../src/check/check';
import type { Derivation, FormulaLine, Line, TermLine } from '../src/core/line';
import { fromJSON, toJSON } from '../src/core/serialize';
import type { Addr, Ty } from '../src/core/syntax';
import { kSystem } from '../src/core/system';
import { parseAt, parseTerm, parseTy } from '../src/notation/parse';
import { printTerm, printText, printTy } from '../src/notation/print';
import { derivedById, runMacro } from '../src/rules/derived';

const sig = { funcs: [{ name: 'c', arity: 0 }], rels: [{ name: 'P', arity: 1 }, { name: 'Q', arity: 0 }] };
const F = (s: string, at = 0) => parseAt(s, at, sig);
const tm = (s: string) => parseTerm(s, sig);
const cont = (x: string, w: number): Addr => ({ root: { free: x }, steps: [{ k: 'dia', w: { free: w } }] });

function deriv(vars: Record<string, [number, string]>, registry: Record<number, number | null> = { 0: null, 1: 0 },
  sys = {}): Derivation {
  return { format: 'qml-v14-derivation', version: 2, signature: sig, system: { ...kSystem(), ...sys }, registry,
    variables: Object.fromEntries(Object.entries(vars).map(([x, [node, t]]) => [x, { node, ty: parseTy(t) as Ty }])),
    lines: [] };
}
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
const tryAdd = (d: Derivation, rule: string, cites: number[], params: Record<string, unknown> = {}) =>
  () => {
    const c = cites.map((x) => x - 1);
    if (derivedById(rule)) return runMacro(envOf(d), d.lines, rule, c, params);
    return applyLine(envOf(d), c.map((x) => d.lines[x]), rule, params);
  };

describe('◇⁰ in and out', () => {
  it('◇⁰E with ∃I at the opened content: ◇⁰_{o⦃1⦄} @1 P(o⦃1⦄) → @1 ∃x P(x)', () => {
    const d = deriv({ o: [0, '<>base'] });
    const ctx = { tree: [0, 1], vars: ['o'] };
    const H = F('<>0_{o{1}} @1 P(o{1})');
    const m = add(d, 'hyp', [], { ...ctx, focus: 0, hyps: [], fml: H });
    const a = add(d, 'hyp', [], { ...ctx, opened: [cont('o', 1)], focus: 0, hyps: [{ node: 0, f: H }], fml: F('@1 P(o{1})') });
    const b = add(d, 'gotoE', [a]);
    const e = add(d, 'exI', [b], { term: tm('o{1}'), fml: F('ex z P(z)', 1) });
    expect(text(d, e)).toBe('∃x₁, P(x₁)');
    const g = add(d, 'gotoI', [e], { source: 0 });
    // χ must make sense without the opening: @1 P(o⦃1⦄) does not.
    expect(tryAdd(d, 'opnE', [m, a])).toThrow('without o⦃1⦄ opened');
    const n = add(d, 'opnE', [g, m]);
    expect(L(d, n).opened).toBeUndefined();
    const r = add(d, 'impI', [n], { fml: H });
    expect(text(d, r)).toBe('◇⁰_{o⦃1⦄} @1 P(o⦃1⦄) → @1 ∃x₁, P(x₁)');
    expect(L(d, r).hyps).toEqual([]);
    expect(allGood(d)).toBe(true);
    // Openings are saved and rechecked.
    expect(allGood(fromJSON(toJSON(d)))).toBe(true);
  });
  it('◇⁰I needs the content opened; the opening stays', () => {
    const d = deriv({ o: [0, '<>base'] });
    const a = add(d, 'topI', [], { tree: [0, 1], vars: ['o'], opened: [cont('o', 1)], focus: 0, hyps: [] });
    const b = add(d, 'opnI', [a], { y: cont('o', 1) });
    expect(text(d, b)).toBe('◇⁰_{o⦃1⦄} ⊤');
    expect(L(d, b).opened).toEqual([cont('o', 1)]);
    const c = add(d, 'topI', [], { tree: [0, 1], vars: ['o'], focus: 0, hyps: [] });
    expect(tryAdd(d, 'opnI', [c], { y: cont('o', 1) })).toThrow('not opened');
    // W adds it.
    const w = add(d, 'W', [c], { tree: [0, 1], hyps: [], opened: [cont('o', 1)] });
    expect(L(d, w).note?.[0]).toBe('adding opening o⦃1⦄');
    expect(tryAdd(d, 'W', [w], { tree: [0, 1], hyps: [], opened: [] })).toThrow('keeps every opening');
    expect(allGood(d)).toBe(true);
  });
  it('an opening must be a possible content of the context', () => {
    const d = deriv({ o: [0, '<>base'], r: [1, '<>base'] }, { 0: null, 1: 0, 2: 0 });
    expect(tryAdd(d, 'topI', [], { tree: [0, 1, 2], vars: ['r'], opened: [cont('r', 2)], focus: 0, hyps: [] }))
      .toThrow('arrow 1 → 2');
    expect(tryAdd(d, 'topI', [], { tree: [0, 1], vars: [], opened: [cont('o', 1)], focus: 0, hyps: [] }))
      .toThrow('not in the line');
  });
  it('νI, D and ∀I respect openings', () => {
    const d = deriv({ o: [0, '<>base'] });
    const a = add(d, 'topI', [], { tree: [0, 1], vars: ['o'], opened: [cont('o', 1)], focus: 0, hyps: [] });
    expect(tryAdd(d, 'nuI', [a], { leaf: 1 })).toThrow('the opened o⦃1⦄ lives at 1');
    const dD = { ...d, system: { ...d.system, D: true } };
    expect(() => applyLine(envOf(dD), [d.lines[a - 1]], 'D', { leaf: 1 })).toThrow('lives at 1');
    expect(tryAdd(d, 'allI', [a], { x: 'o' })).toThrow('a content of o is opened');
  });
});

describe('diatm', () => {
  it('builds ◇_o o⦃▢0⦄ (o written out in full) and ◇_o c', () => {
    const d = deriv({ o: [0, '<>base'] });
    const v = { tree: [0, 1], focus: 1, vars: ['o'], frozen: [1], opened: [cont('o', 1)] };
    const a = add(d, 'var', [], { ...v, addr: cont('o', 1) });
    expect(printTy(T(d, a).ty, { abbrev: true, html: false })).toBe('ι');
    const b = add(d, 'diaT', [a]);
    expect(printTerm(T(d, b).term, { abbrev: true, html: false })).toBe('◇_o o⦃▢0⦄');
    expect(T(d, b).ty).toEqual(parseTy('<>base'));
    expect(T(d, b)).toMatchObject({ tree: [0], focus: 0 });
    expect(T(d, b).opened).toBeUndefined();
    expect(T(d, b).frozen).toBeUndefined();
    const c = add(d, 'fn', [], { ...v, f: 'c' });
    const e = add(d, 'diaT', [c]);
    expect(printTerm(T(d, e).term, { abbrev: true, html: false })).toBe('◇_o c');
    expect(allGood(d)).toBe(true);
  });
  it('needs exactly the object\'s content opened at a frozen leaf', () => {
    const d = deriv({ o: [0, '<>base'] });
    const a = add(d, 'fn', [], { tree: [0, 1], focus: 1, vars: ['o'], frozen: [1], f: 'c' });
    expect(tryAdd(d, 'diaT', [a])).toThrow('one content must be opened at 1');
    const b = add(d, 'fn', [], { tree: [0, 1], focus: 1, vars: ['o'], opened: [cont('o', 1)], f: 'c' });
    expect(tryAdd(d, 'diaT', [b])).toThrow('not frozen');
  });
  it('∀E at a diatm term: the content lands on the held object\'s', () => {
    const d = deriv({ o: [0, '<>base'] });
    const h = add(d, 'hyp', [], { tree: [0, 1], vars: ['o'], focus: 0, hyps: [], fml: F('all p:<>base <>0_{p{1}} T') });
    const e = add(d, 'allE', [h], { term: tm('<>_o o{#0}') });
    expect(text(d, e)).toBe('◇⁰_{o⦃1⦄} ⊤');
  });
});

describe('◇_x, derived', () => {
  it('◇_xI: from φ at 1 with o⦃1⦄ opened, ◇_o φ at 0', () => {
    const d = deriv({ o: [0, '<>base'] });
    const a = add(d, 'hyp', [], { tree: [0, 1], vars: ['o'], opened: [cont('o', 1)], focus: 1, hyps: [],
      fml: F('P(o{1})', 1) });
    const b = add(d, 'diaXI', [a], { source: 0, y: cont('o', 1) });
    expect(text(d, b)).toBe('◇_o P(o⦃▢0⦄)');
    expect(allGood(d)).toBe(true);
  });
  it('◇_xE: ◇_o P(o⦃▢0⦄) gives ◇_o ∃x P(x)', () => {
    const d = deriv({ o: [0, '<>base'] });
    const A = F('<>_o P(o{#0})');
    const a = add(d, 'hyp', [], { tree: [0], vars: ['o'], focus: 0, hyps: [], fml: A });
    const b = add(d, 'hyp', [], { tree: [0, 1], vars: ['o'], opened: [cont('o', 1)], focus: 1,
      hyps: [{ node: 0, f: A }], fml: F('P(o{1})', 1) });
    const c = add(d, 'exI', [b], { term: tm('o{1}'), fml: F('ex z P(z)', 1) });
    const e = add(d, 'diaXE', [a, c]);
    expect(text(d, e)).toBe('◇_o ∃x₁, P(x₁)');
    expect(L(d, e)).toMatchObject({ tree: [0], focus: 0, hyps: [{ node: 0, f: A }] });
    expect(allGood(d)).toBe(true);
  });
  it('◇_xE*: ◇_o P(o⦃▢0⦄) → ◇∃x P(x), the converse of naming (plan §11.5)', () => {
    const d = deriv({ o: [0, '<>base'] });
    const A = F('<>_o P(o{#0})');
    const a = add(d, 'hyp', [], { tree: [0], vars: ['o'], focus: 0, hyps: [], fml: A });
    const b = add(d, 'hyp', [], { tree: [0, 1], vars: ['o'], opened: [cont('o', 1)], focus: 1,
      hyps: [{ node: 0, f: A }], fml: F('P(o{1})', 1) });
    const c = add(d, 'exI', [b], { term: tm('o{1}'), fml: F('ex z P(z)', 1) });
    const e = add(d, 'diaI', [c], { source: 0 });
    // χ at 1 is refused; at 0 it may not mention 1.
    expect(tryAdd(d, 'diaXEs', [a, c])).toThrow('use ◇ₓE');
    const f = add(d, 'diaXEs', [a, e]);
    expect(text(d, f)).toBe('◇∃x₁, P(x₁)');
    const g = add(d, 'impI', [f], { fml: A });
    expect(L(d, g)).toMatchObject({ tree: [0], vars: ['o'], hyps: [] });
    expect(text(d, g)).toBe('◇_o P(o⦃▢0⦄) → ◇∃x₁, P(x₁)');
    const q = add(d, 'allI', [g], { x: 'o' });
    expect(text(d, q)).toBe('∀x₁:◇ι, ◇_x₁ P(x₁⦃▢0⦄) → ◇∃x₂, P(x₂)');
    expect(F(text(d, q))).toEqual(L(d, q).concl);
    expect(allGood(d)).toBe(true);
  });
  it('◇_xE* with ⊥', () => {
    const d = deriv({ o: [0, '<>base'] });
    const A = F('<>_o F');
    const a = add(d, 'hyp', [], { tree: [0], vars: ['o'], focus: 0, hyps: [], fml: A });
    const b = add(d, 'hyp', [], { tree: [0, 1], vars: ['o'], opened: [cont('o', 1)], focus: 1,
      hyps: [{ node: 0, f: A }], fml: F('F', 1) });
    const e = add(d, 'diaXEs', [a, b]);
    expect(text(d, e)).toBe('⊥');
    expect(L(d, e).tree).toEqual([0]);
    expect(allGood(d)).toBe(true);
  });
});
