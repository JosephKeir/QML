import { describe, expect, it } from 'vitest';
import { applyLine as applyAny, checkDerivation } from '../src/check/check';
import type { Env } from '../src/core/env';
import type { FormulaLine, Judgement } from '../src/core/line';
import { kSystem } from '../src/core/system';
import { buildExample, EXAMPLES } from '../src/examples';
import { parseAt } from '../src/notation/parse';
import { printText } from '../src/notation/print';

const sig = { funcs: [], rels: ['p', 'q'].map((name) => ({ name, arity: 0 })) };
const env = (sys = {}, reg: Record<number, number | null> = { 0: null, 1: 0, 2: 1 }): Env =>
  ({ sig, sys: { ...kSystem(), ...sys }, reg, vars: {} });
const J = (tree: number[], focus: number, hyps: [number, string][], concl: string): Judgement =>
  ({ tree, focus, vars: [], hyps: hyps.map(([node, s]) => ({ node, f: parseAt(s, node) })),
    concl: parseAt(concl, focus) });
/** The rules of these tests give formula lines. */
const applyLine = (...a: Parameters<typeof applyAny>) => applyAny(...a) as Judgement;
const text = (j: Judgement) => printText(j.concl, j.focus);

describe('contexts', () => {
  it('rules with two premises need one context', () => {
    const a = J([0, 1], 0, [[0, 'p']], 'p -> q'), b = J([0], 0, [[0, 'p']], 'p');
    expect(() => applyLine(env(), [a, b], 'impE', {})).toThrow('same tree, variables, openings and hypotheses');
    const c = J([0, 1], 0, [], 'p');
    expect(() => applyLine(env(), [a, c], 'impE', {})).toThrow('same tree, variables, openings and hypotheses');
    expect(text(applyLine(env(), [J([0, 1], 0, [[0, 'p']], 'p'), a], 'impE', {}))).toBe('q');
  });
  it('W adds nodes and hypotheses, and keeps the old ones', () => {
    const L = J([0], 0, [[0, 'p']], 'p');
    const w = applyLine(env(), [L], 'W', { tree: [0, 1], hyps: [...L.hyps, { node: 1, f: parseAt('q', 1) }] });
    expect(w.tree).toEqual([0, 1]);
    expect(w.hyps).toHaveLength(2);
    expect(() => applyLine(env(), [L], 'W', { tree: [0], hyps: L.hyps })).toThrow('nothing added');
    expect(() => applyLine(env(), [L], 'W', { tree: [0, 1], hyps: [] })).toThrow('keeps every hypothesis');
    expect(() => applyLine(env(), [L], 'W', { tree: [0, 2], hyps: L.hyps })).toThrow('parent 1');
  });
  it('hyp checks its context', () => {
    expect(() => applyLine(env(), [], 'hyp', { tree: [0], focus: 0, hyps: [{ node: 1, f: parseAt('p', 1) }],
      fml: parseAt('p', 0) })).toThrow('not in the tree');
  });
});

describe('modal rules', () => {
  it('νE targets only nodes of the tree, along arrows', () => {
    const L = J([0, 1], 0, [], '[]p');
    expect(text(applyLine(env(), [L], 'nuE', { target: 1 }))).toBe('@1 p');
    expect(() => applyLine(env(), [L], 'nuE', { target: 2 })).toThrow('not in the tree');
    expect(() => applyLine(env(), [L], 'nuE', { target: 0 })).toThrow('no arrow 0 → 0');
    expect(text(applyLine(env({ T: true }), [L], 'nuE', { target: 0 }))).toBe('@0 p');
  });
  it('νI: the eigen-condition', () => {
    const ok = J([0, 1], 0, [[0, 'q']], '@1 p');
    expect(text(applyLine(env(), [ok], 'nuI', { leaf: 1 }))).toBe('□p');
    expect(() => applyLine(env(), [J([0, 1], 1, [], 'p')], 'nuI', { leaf: 1 })).toThrow('the focus is at 1');
    expect(() => applyLine(env(), [J([0, 1], 0, [[1, 'q']], '@1 p')], 'nuI', { leaf: 1 }))
      .toThrow('a hypothesis sits at 1');
    expect(() => applyLine(env(), [J([0, 1], 0, [[0, '@1 q']], '@1 p')], 'nuI', { leaf: 1 }))
      .toThrow('a hypothesis mentions 1');
    expect(() => applyLine(env(), [J([0, 1, 2], 0, [], '@1 p')], 'nuI', { leaf: 1 })).toThrow('not a leaf');
  });
  it('D: needs D, and the conclusion may not mention the leaf', () => {
    const L = J([0, 1], 0, [], 'p');
    expect(() => applyLine(env(), [L], 'D', { leaf: 1 })).toThrow('needs D');
    expect(applyLine(env({ D: true }), [L], 'D', { leaf: 1 }).tree).toEqual([0]);
    expect(() => applyLine(env({ D: true }), [J([0, 1], 0, [], '@1 p')], 'D', { leaf: 1 }))
      .toThrow('the conclusion mentions 1');
  });
  it('@I and @E move the focus along an arrow', () => {
    const L = J([0, 1], 1, [], 'p');
    const up = applyLine(env(), [L], 'gotoI', { source: 0 });
    expect([up.focus, text(up)]).toEqual([0, '@1 p']);
    const down = applyLine(env(), [up], 'gotoE', {});
    expect([down.focus, text(down)]).toEqual([1, 'p']);
    expect(() => applyLine(env(), [J([0, 1], 0, [], 'p')], 'gotoI', { source: 1 })).toThrow('no arrow 1 → 0');
  });
  it('⊥E is global within the tree', () => {
    const L = J([0, 1], 1, [], 'F');
    const j = applyLine(env(), [L], 'botE', { node: 0, fml: parseAt('[]q', 0) });
    expect([j.focus, text(j)]).toEqual([0, '□q']);
    expect(() => applyLine(env(), [L], 'botE', { node: 2, fml: parseAt('q', 2) })).toThrow('not in the tree');
  });
  it('→I discharges only at the focus', () => {
    const L = J([0, 1], 0, [[0, 'p'], [1, 'p']], 'q');
    const j = applyLine(env(), [L], 'impI', { fml: parseAt('p', 0) });
    expect(j.hyps.map((h) => h.node)).toEqual([1]);
  });
});

describe('examples', () => {
  for (const ex of EXAMPLES) {
    it(ex.name, () => {
      const d = buildExample(ex);
      const last = d.lines[d.lines.length - 1] as FormulaLine;
      expect(last.tree).toEqual([0]);
      expect(last.hyps).toEqual([]);
      expect(last.concl).toEqual(parseAt(ex.goal, 0, ex.sig));
      expect(checkDerivation(d).every((r) => !r.errors.length && !r.badCites.length)).toBe(true);
      // Survives a save and load.
      const again = JSON.parse(JSON.stringify(d));
      expect(checkDerivation(again).every((r) => !r.errors.length)).toBe(true);
    });
  }
  it('switching an axiom off flags the lines that use it, and those citing them', () => {
    const cases: [string, 'T' | 'D' | 'B' | 'Four' | 'Five', number[]][] = [
      ['T: □p → p', 'T', [2, 3]], ['D: ◇⊤', 'D', [7]], ['B: p → □◇p', 'B', [3, 4]],
      ['4: □p → □□p', 'Four', [2, 3]], ['5: ◇p → □◇p', 'Five', [3, 4]],
    ];
    for (const [name, ax, bad] of cases) {
      const d = buildExample(EXAMPLES.find((e) => e.name === name)!);
      d.system[ax] = false;
      const rep = checkDerivation(d);
      const own = rep.flatMap((r, i) => (r.errors.length ? [i + 1] : []));
      expect(own, name).toEqual(bad);
      expect(rep[rep.length - 1].badCites.length + rep[rep.length - 1].errors.length, name).toBeGreaterThan(0);
    }
  });
  it('a tampered line is caught', () => {
    const d = buildExample(EXAMPLES[0]);
    (d.lines[6] as FormulaLine).concl = parseAt('p', 1);
    expect(checkDerivation(d)[6].errors).toContain('the rule does not give this line');
  });
});
