/** Stage 4a in the composer (plan §11.6 step 4): openings in the context builder, the new rules. */
import { describe, expect, it } from 'vitest';
import { checkDerivation, envOf } from '../src/check/check';
import type { Derivation, FormulaLine, Line } from '../src/core/line';
import { buildExample, emptyDerivation, EXAMPLES } from '../src/examples';
import { printTerm, printText, printTy } from '../src/notation/print';
import { compose, paletteProblem, parseOpening, parseVarDecls } from '../src/ui/composer';
import { lineHtml, lineText } from '../src/ui/lineView';

const sig = { funcs: [{ name: 'c', arity: 0 }], rels: [{ name: 'P', arity: 1 }] };
const page = (): Derivation => ({ ...emptyDerivation(), signature: sig });
function add(d: Derivation, rule: string, cites: number[], ch: Record<string, string> = {}): Line {
  const { lines, regAdd, varAdd } = compose(envOf(d), d.lines, rule, cites.map((c) => c - 1), ch);
  Object.assign(d.registry, regAdd);
  Object.assign(d.variables, varAdd);
  d.lines.push(...lines);
  return lines[lines.length - 1];
}
const problem = (d: Derivation, rule: string, cites: number[]) =>
  paletteProblem(envOf(d), rule, cites.map((c) => d.lines[c - 1]));
const txt = (L: Line) => (('term' in L)
  ? `${printTerm(L.term, { abbrev: true, html: false })} : ${printTy(L.ty, { abbrev: true, html: false })}`
  : printText(L.concl, L.focus));
const good = (d: Derivation) => checkDerivation(d).every((r) => !r.errors.length && !r.badCites.length);

describe('the composer, possible objects', () => {
  it('an opening is typed as the object (its content at the node) or in full', () => {
    const c1 = { root: { free: 'o' }, steps: [{ k: 'dia', w: { free: 1 } }] };
    expect(parseOpening('o', 1)).toEqual(c1);
    expect(parseOpening('o{1}', 1)).toEqual(c1);
    expect(parseOpening('q{1}', 2).steps).toHaveLength(2);
    expect(() => parseOpening('c', 1, sig)).toThrow('an opening is a possible object');
  });
  it('builds ◇_o P(o⦃▢0⦄) → ◇∃x P(x) from an empty page, with an opened field', () => {
    const d = page();
    add(d, 'hyp', [], { fml: '<>_o P(o{#0})', focus: '0', 'vars@0': 'o: <>base' });
    // Start from line 1's context, add node 1, open o's content there.
    const h = add(d, 'hyp', [], { ctx: 'L0', nodes: 'n0', focus: '1', 'open@1': 'o', fml: 'P(o{1})' });
    expect(h.opened).toEqual([parseOpening('o', 1)]);
    const html = lineHtml(h, d.registry, d.variables, { index: 1, selected: false, abbrev: true, rule: 'hyp', cites: [],
      errors: [], badCites: [] });
    expect(html).toContain('<span class="opn" title="opened: a value here">o⦃1⦄</span>');
    expect(problem(d, 'opnI', [1])).toMatch('needs a content opened');
    expect(problem(d, 'opnI', [2])).toBe('');
    add(d, 'exI', [2], { fml: 'ex z P(z)', term: 'o{1}' });
    add(d, 'diaI', [3], { source: '0' });
    const e = add(d, 'diaXEs', [1, d.lines.length]);
    expect(txt(e)).toBe('◇∃x₁, P(x₁)');
    const last = add(d, 'impI', [d.lines.length], { dis: 'h0' }) as FormulaLine;
    expect([txt(last), last.tree, last.hyps]).toEqual(['◇_o P(o⦃▢0⦄) → ◇∃x₁, P(x₁)', [0], []]);
    expect(good(d)).toBe(true);
  });
  it('◇⁰I and ◇_xI choose the content from the line\'s openings; W opens one', () => {
    const d = page();
    add(d, 'topI', [], { nodes: 'n0', focus: '1', 'vars@0': 'o: <>base' });
    expect(problem(d, 'diaXI', [1])).toMatch('needs a content opened at the focus');
    const w = add(d, 'W', [1], { 'open@1': 'o' });
    expect(w.note?.[0]).toBe('adding opening o⦃1⦄');
    expect(txt(add(d, 'opnI', [2], { y: '0' }))).toBe('◇⁰_{o⦃1⦄} ⊤');
    expect(txt(add(d, 'diaXI', [2], { y: '0', source: '0' }))).toBe('◇_o ⊤');
    expect(good(d)).toBe(true);
  });
  it('◇⁰E is offered on lines with different openings', () => {
    const d = page();
    add(d, 'hyp', [], { fml: '<>0_{o{1}} @1 P(o{1})', nodes: 'n0', focus: '0', 'vars@0': 'o: <>base' });
    add(d, 'hyp', [], { ctx: 'L0', 'open@1': 'o', focus: '0', fml: '@1 P(o{1})' });
    add(d, 'gotoE', [2]);
    add(d, 'exI', [3], { fml: 'ex z P(z)', term: 'o{1}' });
    add(d, 'gotoI', [4], { source: '0' });
    expect(problem(d, 'opnE', [1, 5])).toBe('');
    expect(txt(add(d, 'opnE', [1, 5]))).toBe('@1 ∃x₁, P(x₁)');
    expect(good(d)).toBe(true);
  });
  it('diatm on the palette: o written out in full as a term line', () => {
    const d = page();
    add(d, 'topI', [], { focus: '0', 'vars@0': 'o: <>base' });
    const v = add(d, 'var', [], { ctx: 'L0', nodes: 'f0', focus: '1', 'open@1': 'o', name: 'o{1}' });
    expect(v.frozen).toEqual([1]);
    expect(problem(d, 'diaT', [2])).toBe('');
    expect(txt(add(d, 'diaT', [2]))).toBe('◇_o o⦃▢0⦄ : ◇ι');
    const t1 = add(d, 'fn', [], { ctx: 'L0', nodes: 'f0', focus: '2', f: 'c' });
    expect(problem(d, 'diaT', [4])).toMatch('needs one content opened at the focus');
    expect(t1.tree).toEqual([0, 2]);
    expect(good(d)).toBe(true);
  });
});

describe('copy as text (lineText)', () => {
  it('the converse of naming: rule, cites, tree, rows with openings, in Unicode', () => {
    const ex = EXAMPLES.find((e) => e.name.includes('the converse of naming'))!;
    const d = buildExample(ex);
    const text = d.lines.map((L, i) => lineText(L, d.registry, d.variables,
      { index: i, abbrev: true, rule: L.rule, cites: L.cites })).join('\n\n');
    expect(text).toMatch('1. hyp   [tree 0]\n    0: (o:◇ι ; ◇_o P(o⦃▢0⦄))  ⊢ ◇_o P(o⦃▢0⦄)');
    expect(text).toMatch('2. hyp   [tree 0→1]\n    1: (o⦃1⦄ ; P(o⦃1⦄))  ⊢ P(o⦃1⦄)\n    0: (o:◇ι ; ◇_o P(o⦃▢0⦄))');
    expect(text).toMatch('8. →E 7, 4   [tree 0→1]');
    expect(text).toMatch('(theorem)');
    expect(text).not.toMatch('<');
  });
});

describe('≡ typed in the composer (stage 4b core)', () => {
  it('a declaration list shares its type: y, z: []base, w', () => {
    expect(parseVarDecls('y, z: []base, w').map((d) => [d.name, printTy(d.ty, { abbrev: true, html: false })]))
      .toEqual([['y', '□ι'], ['z', '□ι'], ['w', 'ι']]);
    expect(parseVarDecls('a: <>base, b, c: 1').map((d) => printTy(d.ty, { abbrev: true, html: false })))
      .toEqual(['◇ι', '𝟙', '𝟙']);
  });
  it('y == z with y, z declared in the same context: shown y ≡ z, the line checks', () => {
    const d = page();
    const L = add(d, 'hyp', [], { fml: 'y == z', focus: '0', 'vars@0': 'y, z: []base' }) as FormulaLine;
    expect(txt(L)).toBe('y ≡ z');
    expect(good(d)).toBe(true);
    // and as a hypothesis typed in the context builder
    const H = add(d, 'hyp', [], { fml: 'T', focus: '0', 'vars@0': 'y, z: []base', 'hyps@0': 'z == y' }) as FormulaLine;
    expect(H.hyps.map((h) => printText(h.f, 0))).toContain('z ≡ y');
    expect(good(d)).toBe(true);
  });
});
