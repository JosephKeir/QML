/** Stage 2 in the composer (plan §9.8 step 4): declaring variables, term lines, the new rules. */
import { describe, expect, it } from 'vitest';
import { checkDerivation, envOf } from '../src/check/check';
import { deleteLines, toDelete } from '../src/core/edit';
import type { Derivation, FormulaLine, Line, TermLine } from '../src/core/line';
import { emptyDerivation } from '../src/examples';
import { parseAt } from '../src/notation/parse';
import { printText } from '../src/notation/print';
import { compose, ctxModel, fittingTerms, paletteProblem } from '../src/ui/composer';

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
    const l1 = add(d, 'hyp', [], { fml: 'all u. P(u) -> Q(u)', ctx: 'none', focus: '0', 'vars@0': 'y',
      'hyps@0': 'all u P(u)' }) as FormulaLine;
    expect(d.variables).toEqual({ y: { node: 0, ty: { k: 'base' } } });
    expect([l1.vars, l1.hyps.length]).toEqual([['y'], 2]);
    add(d, 'hyp', [], { fml: 'all u P(u)', ctx: 'L0', focus: '0' });
    const v = add(d, 'var', [], { name: 'y', ctx: 'L0', focus: '0' }) as TermLine;
    expect([v.vars, v.focus]).toEqual([['y'], 0]);
    expect(problem(d, 'allE', [1])).toBe(''); // the term typed, or a term line cited
    expect(fittingTerms(d.lines, d.lines[0] as FormulaLine)).toEqual([2]);
    add(d, 'allE', [3, 1]); // the term line clicked first
    add(d, 'allE', [2, 3]);
    add(d, 'impE', [4, 5]);
    expect(problem(d, 'allI', [6])).toBe('');
    add(d, 'allI', [6], { x: 'y' });
    add(d, 'impI', [7], { dis: 'typed', fml: 'all u P(u)' });
    const last = add(d, 'impI', [8], { dis: 'typed', fml: 'all u. P(u) -> Q(u)' }) as FormulaLine;
    expect([last.tree, last.vars, last.hyps]).toEqual([[0], [], []]);
    expect(printText(last.concl, 0)).toBe('(∀x₁, P(x₁) → Q(x₁)) → (∀x₁, P(x₁)) → ∀x₁, Q(x₁)');
    expect(checkDerivation(d).every((r) => !r.errors.length)).toBe(true);
  });

  it('declares variables at nodes, and refuses bad names', () => {
    const d = page();
    add(d, 'topI', [], { ctx: 'none', focus: '0', nodes: 'n0', 'vars@0': 'a', 'vars@1': 'b' });
    expect(d.variables).toEqual({ a: { node: 0, ty: { k: 'base' } }, b: { node: 1, ty: { k: 'base' } } });
    expect(() => compose(envOf(d), d.lines, 'topI', [], { ctx: 'none', focus: '0', 'vars@0': 'f' }))
      .toThrow('symbol of the signature');
    expect(() => compose(envOf(d), d.lines, 'topI', [], { ctx: 'none', focus: '0', 'vars@0': 'b' }))
      .toThrow('b is already a variable at node 1');
    expect(() => compose(envOf(d), d.lines, 'topI', [], { ctx: 'none', focus: '0', 'vars@0': 'x_2' }))
      .toThrow('kept for bound variables');
    expect(() => compose(envOf(d), d.lines, 'topI', [], { ctx: 'none', focus: '0', 'vars@0': 'y@1' }))
      .toThrow('write the variables at node 0 as');
  });

  it('term lines: constants and functions, W on a term line is Wt', () => {
    const d = page();
    const c = add(d, 'fn', [], { f: 'c', ctx: 'none', focus: '0' }) as TermLine;
    expect(c.rule).toBe('fn');
    const fc = add(d, 'fn', [1], { f: 'f' }) as TermLine;
    expect(printText(parseAt('P(f(c))', 0, sig), 0)).toBe('P(f(c))');
    expect(fc.term).toEqual({ k: 'func', f: 'f', args: [c.term] });
    const w = add(d, 'W', [2], { nodes: 'n0', 'vars@1': 'z' }) as TermLine;
    expect([w.rule, w.tree, w.vars]).toEqual(['Wt', [0, 1], ['z']]);
    expect(problem(d, 'fn', [1, 2])).toMatch('no function symbol takes 2 arguments');
    expect(problem(d, 'andI', [1])).toMatch('cites 2 lines');
    expect(problem(d, 'boxE', [1])).toBe('cites formula lines only');
  });

  it('∃E and =E through the composer', () => {
    const d = page();
    add(d, 'hyp', [], { fml: 'ex u P(u)', ctx: 'none', focus: '0' });
    add(d, 'hyp', [], { fml: 'P(a)', ctx: 'L0', focus: '0', 'vars@0': 'a' });
    const ta = add(d, 'var', [], { name: 'a', ctx: 'L1', focus: '0' });
    expect(ta.vars).toEqual(['a']);
    add(d, 'exI', [2, 3], { fml: 'ex u P(u)' });
    expect(problem(d, 'exE', [1, 4])).toBe('');
    const e = add(d, 'exE', [1, 4]) as FormulaLine;
    expect([e.vars, printText(e.concl, 0)]).toEqual([[], '∃x₁, P(x₁)']);
    add(d, 'fn', [], { f: 'c', ctx: 'none', focus: '0' });
    add(d, 'eqI', [6]);
    expect(printText((d.lines[6] as FormulaLine).concl, 0)).toBe('c = c');
  });

  it('a name no line uses is free: after deleting its lines, it can be declared at another node', () => {
    const d = page();
    add(d, 'hyp', [], { fml: 'P(w)', ctx: 'none', focus: '0', 'vars@0': 'w' });
    expect(() => compose(envOf(d), d.lines, 'topI', [], { ctx: 'none', nodes: 'n0', focus: '1', 'vars@1': 'w' }))
      .toThrow('already a variable at node 0, used by a line');
    const e = deleteLines(d, toDelete(d.lines, 0));
    expect(e.variables).toEqual({});
    const l = add(e, 'hyp', [], { fml: 'P(w)', ctx: 'none', nodes: 'n0', focus: '1', 'vars@1': 'w' }) as FormulaLine;
    expect([l.focus, e.variables.w.node]).toEqual([1, 1]);
    // A registered name no line uses (as from an old file) is free too.
    const f = page();
    f.variables = { w: { node: 0, ty: { k: 'base' } } };
    f.registry = { 0: null, 1: 0 };
    add(f, 'topI', [], { ctx: 'none', nodes: 'o1', focus: '1', 'vars@1': 'w' });
    expect(f.variables.w.node).toBe(1);
  });

  it('=I starts a line with a typed term, in any context', () => {
    const d = page();
    const l = add(d, 'eqI', [], { term: 'f(w)', ctx: 'none', focus: '0', 'vars@0': 'w', 'hyps@0': 'P(w)' }) as FormulaLine;
    expect([printText(l.concl, 0), l.vars, l.hyps.length]).toEqual(['f(w) = f(w)', ['w'], 1]);
    expect(paletteProblem(envOf(d), 'eqI', [])).toBe('');
    expect(() => compose(envOf(d), d.lines, 'eqI', [], { term: 'f(z)', ctx: 'none', focus: '0' }))
      .toThrow('z is not a declared variable');
    expect(paletteProblem(envOf(d), 'eqI', [d.lines[0]])).toMatch('cites one term line, or nothing');
  });

  it('the context builder: nodes one at a time, a used node offered once its parent is there', () => {
    const d = page();
    add(d, 'topI', [], { ctx: 'none', focus: '0', nodes: 'n0,n1' }); // nodes 1 (child of 0), 2 (child of 1)
    expect(d.registry).toEqual({ 0: null, 1: 0, 2: 1 });
    const M0 = ctxModel(envOf(d), d.lines, {}, [0]);
    expect(M0.addOpts.map(([v]) => v)).toEqual(['n0', 'o1']);
    const M1 = ctxModel(envOf(d), d.lines, { nodes: 'o1,n0' }, [0]);
    expect([M1.tree, M1.regAdd, M1.addOpts.map(([v]) => v)]).toEqual([[0, 1, 3], { 3: 0 }, ['n0', 'n1', 'n3', 'o2']]);
    expect(M1.addOpts[3][1]).toBe('node 2, child of 1 (as in line 1)');
    // An item whose parent is gone (the copied context changed) is skipped.
    expect(ctxModel(envOf(d), d.lines, { nodes: 'n7' }, [0]).tree).toEqual([0]);
  });

  it('∀E and ∃I take a typed term, checked at the line\'s focus, or a term line', () => {
    const d = page();
    add(d, 'hyp', [], { fml: 'all u P(u)', ctx: 'none', focus: '0', 'vars@0': 'y' });
    expect(problem(d, 'allE', [1])).toBe('');
    const e = add(d, 'allE', [1], { term: 'f(y)' }) as FormulaLine;
    expect(printText(e.concl, 0)).toBe('P(f(y))');
    expect(() => compose(envOf(d), d.lines, 'allE', [0], { term: 'f(z)' })).toThrow('z is not a declared variable');
    const x = add(d, 'exI', [2], { fml: 'ex u P(u)', term: 'f(y)' }) as FormulaLine;
    expect(printText(x.concl, 0)).toBe('∃x₁, P(x₁)');
    expect(() => compose(envOf(d), d.lines, 'exI', [1], { fml: 'ex u P(u)', term: 'y' }))
      .toThrow('the target with t for x₁ is not the cited line');
    add(d, 'var', [], { name: 'y', ctx: 'L0', focus: '0' });
    expect(problem(d, 'allE', [1, 4])).toBe('');
    expect(checkDerivation(d).every((r) => !r.errors.length)).toBe(true);
  });

  it('hyp without its formula says where to type it', () => {
    const d = page();
    expect(() => compose(envOf(d), d.lines, 'hyp', [], { nodes: 'n0', focus: '1', 'vars@1': 'w', 'hyps@1': 'P(w)' }))
      .toThrow('type the formula hyp assumes and concludes');
    const l = add(d, 'hyp', [], { nodes: 'n0', focus: '1', 'vars@1': 'w', 'hyps@1': 'P(w)', fml: 'P(w)' }) as FormulaLine;
    expect([l.focus, l.vars, l.hyps.length]).toEqual([1, ['w'], 1]);
  });

  it('x is kept for bound variables: a variable\'s value x_1 would read as x₁', () => {
    const d = page();
    expect(() => compose(envOf(d), d.lines, 'topI', [], { focus: '0', 'vars@0': 'x: []base' }))
      .toThrow('x is kept for bound variables');
  });

  it('deleting the lines at a node drops the variables declared there', () => {
    const d = page();
    add(d, 'topI', [], { ctx: 'none', focus: '0', nodes: 'n0', 'vars@1': 'b' });
    const after = deleteLines(d, toDelete(d.lines, 0));
    expect([after.registry, after.variables]).toEqual([{ 0: null }, {}]);
  });
});
