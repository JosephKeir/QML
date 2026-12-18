import { describe, expect, it } from 'vitest';
import { checkDerivation, envOf } from '../src/check/check';
import type { Derivation, FormulaLine } from '../src/core/line';
import { emptyDerivation } from '../src/examples';
import { parseAt } from '../src/notation/parse';
import { printText } from '../src/notation/print';
import { compose, fields, paletteProblem } from '../src/ui/composer';

/** Adds a line as the page does: compose, register new nodes, push. */
function add(d: Derivation, rule: string, cites: number[], ch: Record<string, string> = {}) {
  const { lines, regAdd } = compose(envOf(d), d.lines, rule, cites.map((c) => c - 1), ch);
  Object.assign(d.registry, regAdd);
  d.lines.push(...lines);
  return lines[lines.length - 1] as FormulaLine;
}

describe('the composer', () => {
  it('builds □p ∧ □q → □(p ∧ q) from an empty page', () => {
    const d = emptyDerivation();
    const l1 = add(d, 'hyp', [], { fml: '[]p & []q', ctx: 'none', focus: '0', nodes: 'n0' });
    expect(l1.tree).toEqual([0, 1]);
    expect(d.registry).toEqual({ 0: null, 1: 0 });
    add(d, 'andE1', [1]);
    add(d, 'andE2', [1]);
    add(d, 'nuE', [2], { target: '1' });
    add(d, 'nuE', [3], { target: '1' });
    add(d, 'gotoE', [4]);
    add(d, 'gotoE', [5]);
    add(d, 'andI', [6, 7]);
    add(d, 'gotoI', [8], { source: '0' });
    add(d, 'nuI', [9], { leaf: '1' });
    const last = add(d, 'impI', [10], { dis: 'h0' });
    expect(last.tree).toEqual([0]);
    expect(last.hyps).toEqual([]);
    expect(printText(last.concl, 0)).toBe('□p ∧ □q → □(p ∧ q)');
    expect(checkDerivation(d).every((r) => !r.errors.length)).toBe(true);
  });

  it('starts a line in another line\'s context, with a new node and more hypotheses', () => {
    const d = emptyDerivation();
    add(d, 'hyp', [], { fml: 'p', ctx: 'none', focus: '0' });
    const l2 = add(d, 'hyp', [], { fml: 'q', ctx: 'L0', nodes: 'n0', focus: '1', 'hyps@0': 'r' });
    expect(l2.tree).toEqual([0, 1]);
    expect(l2.focus).toBe(1);
    expect(l2.hyps.map((h) => `${h.node}:${printText(h.f, h.node)}`).sort()).toEqual(['0:p', '0:r', '1:q']);
  });

  it('W weakens up to another line\'s context, and two-premise rules then apply', () => {
    const d = emptyDerivation();
    add(d, 'hyp', [], { fml: 'p -> q', ctx: 'none', focus: '0', nodes: 'n0' });
    add(d, 'hyp', [], { fml: 'p', ctx: 'none', focus: '0' });
    const env = envOf(d);
    expect(paletteProblem(env, 'impE', [d.lines[0], d.lines[1]])).toMatch('same tree, variables and hypotheses');
    add(d, 'W', [2], { ctx: 'L0' });
    add(d, 'W', [1], { ctx: 'L1' });
    expect(paletteProblem(envOf(d), 'impE', [d.lines[3], d.lines[2]])).toBe('');
    const l5 = add(d, 'impE', [4, 3]);
    expect(printText(l5.concl, 0)).toBe('q');
  });

  it('offers only what the rule can use', () => {
    const d = emptyDerivation();
    d.system.B = true;
    add(d, 'hyp', [], { fml: '[]p', ctx: 'none', focus: '0', nodes: 'n0' });
    const env = envOf(d);
    const f = fields(env, d.lines, 'nuE', [d.lines[0]], {}, true);
    expect(f[0].kind === 'select' && f[0].options.map(([v]) => v)).toEqual(['1']);
    add(d, 'hyp', [], { fml: '[]p', ctx: 'none', nodes: 'o1', focus: '1' });
    const g = fields(envOf(d), d.lines, 'nuE', [d.lines[1]], {}, true);
    // From 1: no edge up (1 is a leaf), but B gives 1 → 0.
    expect(g[0].kind === 'select' && g[0].options.map(([v]) => v)).toEqual(['0']);
    expect(paletteProblem(env, 'gotoE', [d.lines[0]])).toBe('needs ⊢ @t φ');
    expect(paletteProblem(env, 'D', [d.lines[0]])).toBe('needs D');
  });

  it('reports typing errors as messages', () => {
    const d = emptyDerivation();
    expect(() => compose(envOf(d), d.lines, 'hyp', [], { fml: 'p ->', focus: '0' })).toThrow('ends too soon');
    expect(() => compose(envOf(d), d.lines, 'hyp', [], { fml: 's', focus: '0' })).toThrow('not a relation symbol of the signature');
    expect(() => compose(envOf(d), d.lines, 'hyp', [], { fml: 'p', focus: '3' })).toThrow('choose a focus among');
    expect(() => compose(envOf(d), d.lines, 'hyp', [], { fml: 'p', focus: '0', 'hyps@0': 'p; q ->' }))
      .toThrow('ends too soon');
    // Entries at a node not in the context are ignored (left over from a node removed).
    expect(compose(envOf(d), d.lines, 'hyp', [], { fml: 'p', focus: '0', 'hyps@5': 'q' }).lines[0].tree).toEqual([0]);
    expect(parseAt('p', 0)).toBeTruthy();
  });

  it('applies derived rules: the K axiom with □E and □I', () => {
    const d = emptyDerivation();
    add(d, 'hyp', [], { fml: '[](p->q)', focus: '0', nodes: 'n0', 'hyps@0': '[]p' });
    add(d, 'hyp', [], { fml: '[]p', ctx: 'L0', focus: '0' });
    const f = fields(envOf(d), d.lines, 'boxE', [d.lines[0]], {}, true);
    expect(f[0].kind === 'select' && f[0].options.map(([v]) => v)).toEqual(['1']);
    add(d, 'boxE', [1], { target: '1' });
    add(d, 'boxE', [2], { target: '1' });
    expect(d.lines).toHaveLength(6);
    add(d, 'impE', [4, 6]);
    const l = add(d, 'boxI', [7]);
    expect(printText(l.concl, 0)).toBe('□q');
    expect(l.macro).toMatchObject({ rule: 'boxI', cites: [6], start: 7 });
    expect(checkDerivation(d).every((r) => !r.errors.length)).toBe(true);
  });

  it('RAA offers the negated hypotheses at the node, and concludes their φ', () => {
    const d = emptyDerivation();
    add(d, 'hyp', [], { fml: '~~p', focus: '0', 'hyps@0': '~p' });
    add(d, 'hyp', [], { fml: '~p', ctx: 'L0', focus: '0' });
    add(d, 'impE', [1, 2]);
    const f = fields(envOf(d), d.lines, 'raa', [d.lines[2]], {}, true);
    const dis = f.find((x) => x.key === 'dis');
    expect(dis?.kind === 'select' && dis.options.map(([, t]) => t)).toEqual(['¬p', 'p', 'a formula typed here']);
    const l = add(d, 'raa', [3], { node: '0', dis: 'h1' });
    expect(printText(l.concl, 0)).toBe('p');
    expect(l.hyps.map((h) => printText(h.f, 0))).toEqual(['¬¬p']);
  });
});
