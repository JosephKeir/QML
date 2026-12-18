import { describe, expect, it } from 'vitest';
import { applyLine, checkDerivation, envOf, macroMembers } from '../src/check/check';
import { deleteLines, toDelete } from '../src/core/edit';
import type { Derivation, FormulaLine, Hyp, Line } from '../src/core/line';
import { fromJSON, toJSON } from '../src/core/serialize';
import { buildExample, emptyDerivation, EXAMPLES } from '../src/examples';
import { parseAt } from '../src/notation/parse';
import { printText } from '../src/notation/print';
import { runMacro } from '../src/rules/derived';

const F = parseAt;
const H = (node: number, s: string): Hyp => ({ node, f: F(s, node) });

/** Adds a primitive line (cites 1-based). */
function prim(d: Derivation, rule: string, cites: number[], params: Record<string, unknown> = {}) {
  const c = cites.map((x) => x - 1);
  const j = applyLine(envOf(d), c.map((x) => d.lines[x]), rule, params);
  d.lines.push({ ...j, rule, cites: c, params } as Line);
  return d.lines.length;
}
/** Adds a derived rule's lines (cites 1-based); returns the last line's number. */
function der(d: Derivation, rule: string, cites: number[], params: Record<string, unknown> = {}) {
  d.lines.push(...runMacro(envOf(d), d.lines, rule, cites.map((x) => x - 1), params));
  return d.lines.length;
}
const hyp = (d: Derivation, tree: number[], focus: number, hyps: Hyp[], s: string) =>
  prim(d, 'hyp', [], { tree, focus, hyps, fml: F(s, focus) });
const last = (d: Derivation) => d.lines[d.lines.length - 1] as FormulaLine;
const lastText = (d: Derivation) => printText(last(d).concl, last(d).focus);
const allGood = (d: Derivation) => checkDerivation(d).every((r) => !r.errors.length && !r.badCites.length);
const k = (sys = {}, reg: Record<number, number | null> = { 0: null }): Derivation =>
  ({ ...emptyDerivation(), system: { ...emptyDerivation().system, ...sys }, registry: reg });

describe('∨E', () => {
  it('proves p ∨ q → q ∨ p', () => {
    const d = k();
    const l1 = hyp(d, [0], 0, [], 'p | q');
    const l2 = hyp(d, [0], 0, [H(0, 'p | q')], 'p');
    const l3 = prim(d, 'orI2', [l2], { fml: F('q', 0) });
    const l4 = hyp(d, [0], 0, [H(0, 'p | q')], 'q');
    const l5 = prim(d, 'orI1', [l4], { fml: F('p', 0) });
    const l6 = prim(d, 'orE', [l3, l1, l5]); // any order
    prim(d, 'impI', [l6], { fml: F('p | q', 0) });
    expect(lastText(d)).toBe('p ∨ q → q ∨ p');
    expect(last(d).hyps).toEqual([]);
    expect(allGood(d)).toBe(true);
  });
  it('needs the cases\' hypotheses to be the ∨ line\'s plus the disjunct', () => {
    const d = k();
    hyp(d, [0], 0, [], 'p | q');
    hyp(d, [0], 0, [], 'p');
    hyp(d, [0], 0, [H(0, 'p | q')], 'q');
    expect(() => applyLine(envOf(d), d.lines, 'orE', {})).toThrow('left case');
  });
});

describe('derived rules', () => {
  it('□I and □E: the K axiom', () => {
    const d = k({}, { 0: null, 1: 0 });
    const ctx = [H(0, '[](p->q)'), H(0, '[]p')];
    const l1 = hyp(d, [0, 1], 0, ctx, '[](p->q)');
    const l2 = hyp(d, [0, 1], 0, ctx, '[]p');
    const l3 = der(d, 'boxE', [l1], { target: 1 });
    const l4 = der(d, 'boxE', [l2], { target: 1 });
    const l5 = prim(d, 'impE', [l3, l4]);
    const l6 = der(d, 'boxI', [l5]);
    expect(lastText(d)).toBe('□q');
    const l7 = prim(d, 'impI', [l6], { fml: F('[]p', 0) });
    prim(d, 'impI', [l7], { fml: F('[](p->q)', 0) });
    expect(lastText(d)).toBe('□(p → q) → (□p → □q)');
    expect(allGood(d)).toBe(true);
    // Each derived rule is two primitive lines; the first of each pair is inside it.
    expect([...macroMembers(d.lines).keys()]).toEqual([2, 4, 7]);
  });
  it('◇I: p → ◇p in T', () => {
    const d = k({ T: true });
    const l1 = hyp(d, [0], 0, [], 'p');
    const l2 = der(d, 'diaI', [l1], { source: 0 });
    expect(printText((d.lines[l2 - 1] as FormulaLine).concl, 0)).toBe('◇p');
    prim(d, 'impI', [l2], { fml: F('p', 0) });
    expect(lastText(d)).toBe('p → ◇p');
    expect(allGood(d)).toBe(true);
  });
  it('◇I closes the successor inside φ', () => {
    const d = k({ T: true }, { 0: null, 1: 0 });
    const l1 = hyp(d, [0, 1], 1, [], '[]p');
    der(d, 'diaI', [l1], { source: 0 });
    expect(lastText(d)).toBe('◇□p');
    expect(allGood(d)).toBe(true);
  });
  it('◇E*: □(p → q) → (◇p → ◇q) through ⊥', () => {
    const d = k({}, { 0: null, 1: 0 });
    const Hs = [H(0, '[](p->q)'), H(0, '<>p'), H(0, '[]~q')], Hc = [...Hs, H(1, 'p')];
    const l1 = hyp(d, [0], 0, Hs, '<>p');
    const l2 = hyp(d, [0, 1], 0, Hc, '[](p->q)');
    const l3 = hyp(d, [0, 1], 0, Hc, '[]~q');
    const l4 = hyp(d, [0, 1], 1, Hc, 'p');
    const l5 = der(d, 'boxE', [l2], { target: 1 });
    const l6 = der(d, 'boxE', [l3], { target: 1 });
    const l7 = prim(d, 'impE', [l5, l4]);
    const l8 = prim(d, 'impE', [l6, l7]);
    const l9 = der(d, 'diaEs', [l1, l8]);
    expect([last(d).focus, lastText(d)]).toEqual([0, '⊥']);
    const l10 = prim(d, 'impI', [l9], { fml: F('[]~q', 0) });
    const l11 = prim(d, 'impI', [l10], { fml: F('<>p', 0) });
    prim(d, 'impI', [l11], { fml: F('[](p->q)', 0) });
    expect(lastText(d)).toBe('□(p → q) → (◇p → ◇q)');
    expect(allGood(d)).toBe(true);
  });
  it('◇E: monotonicity, ψ read at the successor', () => {
    const d = k({}, { 0: null, 1: 0, 2: 1 });
    const l1 = hyp(d, [0], 0, [], '<>p');
    const l2 = hyp(d, [0, 1], 1, [H(0, '<>p')], 'p');
    const l3 = prim(d, 'orI1', [l2], { fml: F('q', 1) });
    der(d, 'diaE', [l3, l1]); // either order
    expect([last(d).focus, lastText(d)]).toEqual([0, '◇(p ∨ q)']);
    expect(last(d).hyps.map((h) => printText(h.f, h.node))).toEqual(['◇p']);
    // ψ mentioning the leaf: p ∨ □r at 1 becomes ◇(p ∨ □r), the □ read at the successor.
    const m1 = prim(d, 'orI1', [l2], { fml: F('[]r', 1) });
    der(d, 'diaE', [l1, m1]);
    expect(lastText(d)).toBe('◇(p ∨ □r)');
    expect(allGood(d)).toBe(true);
  });
  it('◇E and ◇E*: the side conditions', () => {
    const d = k({}, { 0: null, 1: 0, 2: 1 });
    const l1 = hyp(d, [0], 0, [], '<>p');
    const l2 = prim(d, 'topI', [], { tree: [0, 1], focus: 1, hyps: [H(0, '<>p')] }); // φ not used: allowed
    expect(() => runMacro(envOf(d), d.lines, 'diaE', [l1 - 1, l2 - 1], {})).not.toThrow();
    const l3 = hyp(d, [0, 1], 1, [H(0, '<>p'), H(1, 'q')], 'p');
    expect(() => runMacro(envOf(d), d.lines, 'diaE', [l1 - 1, l3 - 1], {})).toThrow('hypotheses');
    const l4 = hyp(d, [0, 1, 2], 2, [H(0, '<>p')], 'p');
    expect(() => runMacro(envOf(d), d.lines, 'diaE', [l1 - 1, l4 - 1], {})).toThrow('one new leaf');
    const l5p = hyp(d, [0, 1], 1, [H(0, '<>p')], 'p');
    const l5 = prim(d, 'gotoI', [l5p], { source: 0 }); // @1 p at 0, mentioning the leaf
    expect(() => runMacro(envOf(d), d.lines, 'diaEs', [l1 - 1, l5 - 1], {})).toThrow('mentions the new leaf 1');
    expect(() => runMacro(envOf(d), d.lines, 'diaE', [l1 - 1, l5 - 1], {})).toThrow('focused at the new leaf');
    expect(() => runMacro(envOf(d), d.lines, 'diaEs', [l1 - 1, l3 - 1], {})).toThrow('hypotheses');
  });
  it('¬I and RAA: p → ¬¬p and ¬¬p → p', () => {
    const d = k();
    const a1 = hyp(d, [0], 0, [H(0, '~p')], 'p');
    const a2 = hyp(d, [0], 0, [H(0, 'p')], '~p');
    const a3 = prim(d, 'impE', [a2, a1]);
    const a4 = der(d, 'negI', [a3], { node: 0, fml: F('~p', 0) });
    prim(d, 'impI', [a4], { fml: F('p', 0) });
    expect(lastText(d)).toBe('p → ¬¬p');
    const b1 = hyp(d, [0], 0, [H(0, '~p')], '~~p');
    const b2 = hyp(d, [0], 0, [H(0, '~~p')], '~p');
    const b3 = prim(d, 'impE', [b1, b2]);
    const b4 = der(d, 'raa', [b3], { node: 0, fml: F('p', 0) });
    prim(d, 'impI', [b4], { fml: F('~~p', 0) });
    expect(lastText(d)).toBe('¬¬p → p');
    expect(allGood(d)).toBe(true);
  });
  it('a tampered macro record is caught', () => {
    const d = k({ T: true });
    const l1 = hyp(d, [0], 0, [], 'p');
    der(d, 'diaI', [l1], { source: 0 });
    last(d).macro!.params = { source: 5 };
    expect(checkDerivation(d)[d.lines.length - 1].errors.join()).toMatch('◇I');
  });
});

describe('deleting and saving', () => {
  it('deleting a line takes its dependents, and renumbers', () => {
    const d = buildExample(EXAMPLES[0]);
    expect(toDelete(d.lines, 0)).toEqual([0, 2, 4, 6, 7, 8, 9, 10]);
    const e = deleteLines(d, toDelete(d.lines, 0));
    expect(e.lines.map((L) => L.rule)).toEqual(['hyp', 'nuE', 'gotoE']);
    expect(e.lines[2].cites).toEqual([1]);
    expect(allGood(e)).toBe(true);
    // Deleting everything that used node 1 drops it from the registry.
    const f = deleteLines(e, toDelete(e.lines, 0));
    expect(f.registry).toEqual({ 0: null });
  });
  it('deleting inside a derived rule takes the whole rule', () => {
    const d = k({ T: true });
    const l1 = hyp(d, [0], 0, [], 'p');
    der(d, 'diaI', [l1], { source: 0 });
    prim(d, 'impI', [d.lines.length], { fml: F('p', 0) });
    expect(toDelete(d.lines, 3)).toEqual([1, 2, 3, 4, 5, 6, 7, 8]);
    const e = deleteLines(d, toDelete(d.lines, 3));
    expect(e.lines).toHaveLength(1);
  });
  it('a derived rule\'s record is renumbered with the lines', () => {
    const d = k({ T: true });
    hyp(d, [0], 0, [], 'q');
    const l2 = hyp(d, [0], 0, [], 'p');
    der(d, 'diaI', [l2], { source: 0 });
    const e = deleteLines(d, [0]);
    expect(last(e).macro).toMatchObject({ cites: [0], start: 1 });
    expect(allGood(e)).toBe(true);
  });
  it('saves and loads', () => {
    for (const ex of EXAMPLES) {
      const d = buildExample(ex);
      const back = fromJSON(toJSON(d));
      expect(back).toEqual(d);
      expect(allGood(back)).toBe(true);
    }
    expect(() => fromJSON('{')).toThrow('not JSON');
    expect(() => fromJSON('{"format":"x"}')).toThrow('format');
    const d = JSON.parse(toJSON(buildExample(EXAMPLES[0])));
    d.lines[0].tree = 'oops';
    expect(() => fromJSON(JSON.stringify(d))).toThrow('line 1: tree');
  });
});

describe('explanations', () => {
  it('every rule, primitive and derived, has an entry with a schema', async () => {
    const { explainHtml } = await import('../src/ui/explain');
    const { RULES } = await import('../src/rules');
    const { DERIVED } = await import('../src/rules/derived');
    const h = explainHtml();
    for (const r of [...RULES, ...DERIVED]) expect(h, r.id).toContain(`id="explain-${r.id}"`);
    expect(h).not.toContain('<div class="schema math"></div>');
  });
});
