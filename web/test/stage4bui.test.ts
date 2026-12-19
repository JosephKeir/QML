/** Stage 4b in the composer (plan §11.6, 4b step 4): ≡'s rules and law, from the page's fields. */
import { describe, expect, it } from 'vitest';
import { checkDerivation, envOf } from '../src/check/check';
import type { Derivation, Line } from '../src/core/line';
import { emptyDerivation } from '../src/examples';
import { printText } from '../src/notation/print';
import { compose, fields, paletteProblem, pairNodes, rowsOn } from '../src/ui/composer';

const sig = { funcs: [{ name: 'c', arity: 0 }], rels: [{ name: 'P', arity: 1 }] };
const page = (strong: Record<string, boolean> = {}, axioms = {}): Derivation => {
  const d = { ...emptyDerivation(), signature: sig };
  return { ...d, system: { ...d.system, ...axioms, strong } };
};
function add(d: Derivation, rule: string, cites: number[], ch: Record<string, string> = {}): Line {
  const { lines, regAdd, varAdd } = compose(envOf(d), d.lines, rule, cites.map((c) => c - 1), ch);
  Object.assign(d.registry, regAdd);
  Object.assign(d.variables, varAdd);
  d.lines.push(...lines);
  return lines[lines.length - 1];
}
const problem = (d: Derivation, rule: string, cites: number[]) =>
  paletteProblem(envOf(d), rule, cites.map((c) => d.lines[c - 1]));
const txt = (L: Line) => ('concl' in L ? printText(L.concl, L.focus) : '');
const good = (d: Derivation) => checkDerivation(d).every((r) => !r.errors.length && !r.badCites.length);

describe('≡ in the composer', () => {
  it('≡refl typed at a context; ≡symm; ≡E with a target', () => {
    const d = page();
    expect(txt(add(d, 'eqhRefl', [], { focus: '0', 'vars@0': 'o: <>base', term: 'o' }))).toBe('o ≡ o');
    add(d, 'hyp', [], { focus: '0', 'vars@0': 'y, z: []base', fml: 'y == z', 'hyps@0': '[] P(y_#0)' });
    add(d, 'hyp', [], { ctx: 'L1', focus: '0', fml: '[] P(y_#0)', 'hyps@0': 'y == z' });
    expect(problem(d, 'eqhSymm', [3])).toBe('needs ⊢ s ≡ t');
    expect(problem(d, 'eqhSymm', [2])).toBe('');
    expect(txt(add(d, 'eqhSymm', [2]))).toBe('z ≡ y');
    expect(problem(d, 'eqhE', [2, 3])).toBe('');
    expect(txt(add(d, 'eqhE', [2, 3], { fml: '[] P(z_#0)' }))).toBe('□P(z_{▢0})');
    expect(good(d)).toBe(true);
  });
});

describe('law in the composer', () => {
  it('rows in force: ticked, with their axiom on', () => {
    expect(problem(page(), 'law', [])).toMatch('tick one in the system panel');
    const d = page({ 'onto.box.edge': true, 'onto.dia.loop': true, 'inj.box.edge': true, 'inj.box.ser': true });
    expect(rowsOn(envOf(d), 'law').map(([k]) => k)).toEqual(['onto.box.edge']);
    expect(rowsOn(envOf(d), 'lawInj').map(([k]) => k)).toEqual(['inj.box.edge']);
    const e = page({ 'onto.dia.loop': true, 'inj.box.ser': true }, { T: true, D: true });
    expect(rowsOn(envOf(e), 'law').map(([k]) => k)).toEqual(['onto.dia.loop', 'inj.box.ser']);
    expect(problem(e, 'lawInj', [])).toMatch('no strong injective row');
  });
  it('the pair\'s nodes: K an arrow, 5\'s onto rows f → s, its inj rows t → f', () => {
    const d = page({}, { Five: true });
    const env = { ...envOf(d), reg: { 0: null, 1: 0, 2: 0 } };
    expect(pairNodes(env, env.reg, [0, 1, 2], 0, 'onto', 'edge').map(([k]) => k)).toEqual(['1', '2']);
    // 5: 1 → 2 (both successors of 0), and loops at 1, 2
    expect(pairNodes(env, env.reg, [0, 1, 2], 1, 'onto', 'eucl').map(([k]) => k)).toEqual(['1', '2']);
    expect(pairNodes(env, env.reg, [0, 1, 2], 1, 'inj', 'eucl').map(([k]) => k)).toEqual(['0', '1', '2']);
  });
  it('comprehension as a start line, then the Barcan form\'s first step', () => {
    const d = page({ 'onto.box.edge': true });
    const ch = { row: 'onto.box.edge', nodes: 'n0', focus: '0', 'vars@1': 'n', 'hyps@0': 'all y:[]base [] P(y_#0)',
      other: '1', ty: '[]base' };
    const fs = fields(envOf(d), d.lines, 'law', [], ch, true);
    expect(fs.map((f) => f.key)).toEqual(['row', 'context', 'other', 'ty']);
    const L = add(d, 'law', [], ch);
    expect(txt(L)).toBe('∀x₁:@1 ι, ∃x₂:□ι, x₂[1] ≡ x₁');
    expect(txt(add(d, 'allE', [1], { term: '@1 n' }))).toBe('∃x₁:□ι, @1 (x₁_1 = n)');
    expect(good(d)).toBe(true);
  });
  it('law (inj): necessity of distinctness from its premise', () => {
    const d = page({ 'inj.box.edge': true });
    add(d, 'hyp', [], { nodes: 'n0', focus: '0', 'vars@0': 'y, z: []base', fml: '@1 (y_1 = z_1)' });
    expect(fields(envOf(d), d.lines, 'lawInj', [d.lines[0]], { row: 'inj.box.edge' }, true).map((f) => f.key))
      .toEqual(['row', 'other', 'fml']);
    expect(txt(add(d, 'lawInj', [1], { row: 'inj.box.edge', other: '1', fml: 'y == z' }))).toBe('y ≡ z');
    expect(() => add(d, 'lawInj', [1], { row: 'inj.box.edge', other: '1', fml: 'z == y' }))
      .toThrow('must be the row\'s premise');
    expect(good(d)).toBe(true);
  });
  it('D\'s row: no pair to choose', () => {
    const d = page({ 'onto.box.ser': true }, { D: true });
    const ch = { row: 'onto.box.ser', focus: '0', ty: '[]base' };
    expect(fields(envOf(d), d.lines, 'law', [], ch, true).map((f) => f.key)).toEqual(['row', 'context', 'ty']);
    expect(txt(add(d, 'law', [], ch))).toBe('¬ν_0 ¬∀x₁:@▢0 ι, ∃x₂:□ι, x₂[▢0] ≡ x₁');
    expect(good(d)).toBe(true);
  });
});
