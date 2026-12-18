/** Stage 2 in the composer (plan §9.8 step 4): declaring variables, term lines, the new rules. */
import { describe, expect, it } from 'vitest';
import { checkDerivation, envOf } from '../src/check/check';
import { deleteLines, toDelete } from '../src/core/edit';
import type { Derivation, FormulaLine, Line, TermLine } from '../src/core/line';
import { emptyDerivation } from '../src/examples';
import { parseAt } from '../src/notation/parse';
import { printText } from '../src/notation/print';
import { compose, fittingTerms, paletteProblem } from '../src/ui/composer';

const sig = {
  funcs: [{ name: 'c', arity: 0 }, { name: 'f', arity: 1 }],
  rels: [{ name: 'P', arity: 1 }, { name: 'Q', arity: 1 }],
};
const page = (): Derivation => ({ ...emptyDerivation(), signature: sig });

/** Adds lines as the page does: compose (cites 1-based, in click order), register, push. */
function add(d: Derivation, rule: string, cites: number[], ch: Record<string, string> = {}): Line {
  const { lines, regAdd, varAdd } = compose(envOf(d), d.lines, rule, cites.map((c) => c - 1), ch);
  Object.assign(d.registry, regAdd);
  Object.assign(d.variables, varAdd);
  d.lines.push(...lines);
  return lines[lines.length - 1];
}
const problem = (d: Derivation, rule: string, cites: number[]) =>
  paletteProblem(envOf(d), rule, cites.map((c) => d.lines[c - 1]));

describe('the composer, first order', () => {
  it('builds ∀x(P(x) → Q(x)) → (∀x P(x) → ∀x Q(x)) from an empty page', () => {
    const d = page();
    const l1 = add(d, 'hyp', [], { fml: 'all u. P(u) -> Q(u)', ctx: 'none', focus: '0', vars: 'y',
      more: '0: all u P(u)' }) as FormulaLine;
    expect(d.variables).toEqual({ y: { node: 0, ty: { k: 'base' } } });
    expect([l1.vars, l1.hyps.length]).toEqual([['y'], 2]);
    add(d, 'hyp', [], { fml: 'all u P(u)', ctx: 'L0', focus: '0' });
    const v = add(d, 'var', [], { name: 'y', ctx: 'L0', focus: '0' }) as TermLine;
    expect([v.vars, v.focus]).toEqual([['y'], 0]);
    expect(problem(d, 'allE', [1])).toBe('cites 1 formula line and 1 term line');
    expect(fittingTerms(d.lines, d.lines[0] as FormulaLine)).toEqual([2]);
    add(d, 'allE', [3, 1]); // the term line clicked first
    add(d, 'allE', [2, 3]);
    add(d, 'impE', [4, 5]);
    expect(problem(d, 'allI', [6])).toBe('');
    add(d, 'allI', [6], { x: 'y' });
    add(d, 'impI', [7], { dis: 'typed', fml: 'all u P(u)' });
    const last = add(d, 'impI', [8], { dis: 'typed', fml: 'all u. P(u) -> Q(u)' }) as FormulaLine;
    expect([last.tree, last.vars, last.hyps]).toEqual([[0], [], []]);
    expect(printText(last.concl, 0)).toBe('∀x₁ (P(x₁) → Q(x₁)) → (∀x₁ P(x₁) → ∀x₁ Q(x₁))');
    expect(checkDerivation(d).every((r) => !r.errors.length)).toBe(true);
  });

  it('declares variables at nodes, and refuses bad names', () => {
    const d = page();
    add(d, 'topI', [], { ctx: 'none', focus: '0', add: 'new:0', vars: 'a, b@1' });
    expect(d.variables).toEqual({ a: { node: 0, ty: { k: 'base' } }, b: { node: 1, ty: { k: 'base' } } });
    expect(() => compose(envOf(d), d.lines, 'topI', [], { ctx: 'none', focus: '0', vars: 'f' }))
      .toThrow('symbol of the signature');
    expect(() => compose(envOf(d), d.lines, 'topI', [], { ctx: 'none', focus: '0', vars: 'b@0' }))
      .toThrow('b is a variable at node 1');
    expect(() => compose(envOf(d), d.lines, 'topI', [], { ctx: 'none', focus: '0', vars: 'x_2' }))
      .toThrow('kept for bound variables');
  });

  it('term lines: constants and functions, W on a term line is Wt', () => {
    const d = page();
    const c = add(d, 'fn', [], { f: 'c', ctx: 'none', focus: '0' }) as TermLine;
    expect(c.rule).toBe('fn');
    const fc = add(d, 'fn', [1], { f: 'f' }) as TermLine;
    expect(printText(parseAt('P(f(c))', 0, sig), 0)).toBe('P(f(c))');
    expect(fc.term).toEqual({ k: 'func', f: 'f', args: [c.term] });
    const w = add(d, 'W', [2], { add: 'new:0', vars: 'z@1' }) as TermLine;
    expect([w.rule, w.tree, w.vars]).toEqual(['Wt', [0, 1], ['z']]);
    expect(problem(d, 'fn', [1, 2])).toMatch('no function symbol takes 2 arguments');
    expect(problem(d, 'andI', [1])).toMatch('cites 2 lines');
    expect(problem(d, 'boxE', [1])).toBe('cites formula lines only');
  });

  it('∃E and =E through the composer', () => {
    const d = page();
    add(d, 'hyp', [], { fml: 'ex u P(u)', ctx: 'none', focus: '0' });
    add(d, 'hyp', [], { fml: 'P(a)', ctx: 'L0', focus: '0', vars: 'a' });
    const ta = add(d, 'var', [], { name: 'a', ctx: 'L1', focus: '0' });
    expect(ta.vars).toEqual(['a']);
    add(d, 'exI', [2, 3], { fml: 'ex u P(u)' });
    expect(problem(d, 'exE', [1, 4])).toBe('');
    const e = add(d, 'exE', [1, 4]) as FormulaLine;
    expect([e.vars, printText(e.concl, 0)]).toEqual([[], '∃x₁ P(x₁)']);
    add(d, 'fn', [], { f: 'c', ctx: 'none', focus: '0' });
    add(d, 'eqI', [6]);
    expect(printText((d.lines[6] as FormulaLine).concl, 0)).toBe('c = c');
  });

  it('deleting the lines at a node drops the variables declared there', () => {
    const d = page();
    add(d, 'topI', [], { ctx: 'none', focus: '0', add: 'new:0', vars: 'b@1' });
    const after = deleteLines(d, toDelete(d.lines, 0));
    expect([after.registry, after.variables]).toEqual([{ 0: null }, {}]);
  });
});
