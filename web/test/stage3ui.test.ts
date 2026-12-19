/** Stage 3 in the composer (plan §10.8 step 4): typed variables, frozen nodes, the new term rules. */
import { describe, expect, it } from 'vitest';
import { checkDerivation, envOf } from '../src/check/check';
import type { Derivation, FormulaLine, Line, TermLine } from '../src/core/line';
import { emptyDerivation } from '../src/examples';
import { printTerm, printText, printTy } from '../src/notation/print';
import { compose, ctxModel, fittingTerms, paletteProblem } from '../src/ui/composer';

const sig = {
  funcs: [{ name: 'c', arity: 0 }, { name: 'd', arity: 0 }],
  rels: [{ name: 'P', arity: 1 }, { name: 'Q', arity: 1 }],
};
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

describe('the composer, modal types', () => {
  it('builds □∀x P(x) → ∀y:□ι □P(y_▢0) from an empty page, y declared with its type', () => {
    const d = page();
    add(d, 'hyp', [], { fml: '[]all x P(x)', nodes: 'n0', focus: '0', 'vars@0': 'y: []base' });
    expect(d.variables.y.ty).toEqual({ k: 'nu', b: { k: 'at', w: { bnd: 0 }, a: { k: 'base' } } });
    add(d, 'nuE', [1], { target: '1' });
    add(d, 'gotoE', [2]);
    expect(txt(add(d, 'allE', [3], { term: 'y_1' }))).toBe('P(y_1)');
    add(d, 'gotoI', [4], { source: '0' });
    add(d, 'nuI', [5], { leaf: '1' });
    add(d, 'allI', [6], { x: 'y' });
    const last = add(d, 'impI', [7], { dis: 'h0' }) as FormulaLine;
    expect([txt(last), last.tree, last.vars, last.hyps]).toEqual(['(□∀x₁, P(x₁)) → ∀x₁:□ι, □P(x₁_{▢0})', [0], [], []]);
    expect(good(d)).toBe(true);
  });

  it('builds □c as term lines: c at a frozen node, at, nu; then ∀E cites it', () => {
    const d = page();
    const M = ctxModel(envOf(d), d.lines, { nodes: 'f0' }, [0], { terms: true });
    expect([M.tree, M.frozen, M.addOpts.map(([v]) => v)]).toEqual([[0, 1], [1], ['n0', 'n1', 'f0', 'f1']]);
    expect(ctxModel(envOf(d), d.lines, { nodes: 'f0' }, [0]).tree).toEqual([0]); // formula lines: no frozen nodes
    const c = add(d, 'fn', [], { f: 'c', nodes: 'f0', focus: '1' }) as TermLine;
    expect([c.frozen, txt(c)]).toEqual([[1], 'c : ι']);
    expect(problem(d, 'atT', [1])).toBe('');
    add(d, 'atT', [1], { source: '0' });
    expect(problem(d, 'nuT', [2])).toBe('');
    const box = add(d, 'nuT', [2], { leaf: '1' }) as TermLine;
    expect([txt(box), box.tree, box.frozen]).toEqual(['□c : □ι', [0], undefined]);
    add(d, 'hyp', [], { fml: 'all y:[]base []P(y_#0)', focus: '0' });
    expect(fittingTerms(d.lines, d.lines[3] as FormulaLine, (d.lines[3] as FormulaLine & { concl: { ty: never } }).concl.ty))
      .toEqual([2]);
    expect(txt(add(d, 'allE', [4, 3]))).toBe('□P(c)');
    expect(good(d)).toBe(true);
  });

  it('nu needs a frozen leaf; W on a term line adds one', () => {
    const d = page();
    add(d, 'fn', [], { f: 'c', nodes: 'n0', focus: '1' });
    add(d, 'atT', [1], { source: '0' });
    expect(problem(d, 'nuT', [2])).toMatch('needs a frozen leaf above the focus');
    add(d, 'fn', [], { f: 'd', focus: '0' });
    const w = add(d, 'W', [3], { nodes: 'f0' }) as TermLine;
    expect([w.rule, w.frozen, w.note]).toEqual(['Wt', [2], ['adding frozen node 2']]);
  });

  it('var: a typed declaration, or an address living at the focus', () => {
    const d = page();
    const z = add(d, 'var', [], { name: 'z: []base', focus: '0' }) as TermLine;
    expect(txt(z)).toBe('z : □ι');
    const v = add(d, 'var', [], { name: 'z_1', ctx: 'L0', nodes: 'n0', focus: '1' }) as TermLine;
    expect([txt(v), v.vars]).toEqual(['z_1 : ι', ['z']]);
    expect(() => compose(envOf(d), d.lines, 'var', [], { name: 'z_1', ctx: 'L0', focus: '0' }))
      .toThrow('node 1 is not in the tree');
    expect(() => compose(envOf(d), d.lines, 'topI', [], { focus: '0', 'vars@0': 'z: base' }))
      .toThrow('z is already a variable of type □ι');
    expect(() => compose(envOf(d), d.lines, 'var', [], { name: 'w_1', focus: '0' })).toThrow('w is not a declared variable');
  });

  it('pair and (): term lines in one view', () => {
    const d = page();
    add(d, 'unit', [], { focus: '0' });
    add(d, 'fn', [], { f: 'c', focus: '0' });
    expect(txt(add(d, 'pair', [1, 2]))).toBe('⟨(), c⟩ : 𝟙 × ι');
    add(d, 'fn', [], { f: 'd', nodes: 'n0', focus: '0' });
    expect(problem(d, 'pair', [1, 4])).toMatch('same tree, variables and focus');
  });
});
