/**
 * Derivations that exercise corners of the Lean export (plan §9.6) without being worked examples:
 * they go into `QML/QML_v14_WebExamples.lean` after the examples, so CI's Lean build checks them.
 */
import { applyLine, envOf } from '../check/check';
import type { Derivation, Hyp, Line } from '../core/line';
import { kSystem } from '../core/system';
import { FO_SIG } from '../examples';
import { parseAt, parseTerm } from '../notation/parse';

const G = (s: string, at = 0) => parseAt(s, at, FO_SIG);
const H = (n: number, s: string): Hyp => ({ node: n, f: G(s, n) });

function mk(vars: Record<string, number>, registry: Record<number, number | null> = { 0: null }): Derivation {
  return { format: 'qml-v14-derivation', version: 2, signature: FO_SIG, system: kSystem(), registry,
    variables: Object.fromEntries(Object.entries(vars).map(([x, n]) => [x, { node: n, ty: { k: 'base' as const } }])),
    lines: [] };
}
function add(d: Derivation, rule: string, cites: number[] = [], params: Record<string, unknown> = {}) {
  const c = cites.map((x) => x - 1);
  d.lines.push({ ...applyLine(envOf(d), c.map((x) => d.lines[x]), rule, params), rule, cites: c, params } as Line);
}

export interface ExportCheck { name: string; d: Derivation }

export function exportChecks(): ExportCheck[] {
  // W whose premise needs only the second of two entries: the premise keeps the shortest prefix
  // holding its variables, with an entry it does not name.
  const d1 = mk({ a: 0, b: 0 });
  add(d1, 'hyp', [], { tree: [0], focus: 0, vars: ['b'], hyps: [], fml: G('P(b)') });
  add(d1, 'W', [1], { tree: [0], vars: ['a', 'b'], hyps: [H(0, 'P(b)'), H(0, 'Q(a)')] });
  add(d1, 'impI', [2], { fml: G('P(b)') });
  add(d1, 'impI', [3], { fml: G('Q(a)') });
  add(d1, 'allI', [4], { x: 'b' });
  add(d1, 'allI', [5], { x: 'a' });
  // A weakened term line (written at the larger context), and a vacuous ∀.
  const d2 = mk({ y: 0 });
  add(d2, 'hyp', [], { tree: [0], focus: 0, vars: ['y'], hyps: [], fml: G('all u P(u)') });
  add(d2, 'fn', [], { tree: [0], focus: 0, vars: [], f: 'c' });
  add(d2, 'fn', [2], { f: 'f' });
  add(d2, 'Wt', [3], { tree: [0], vars: ['y'] });
  add(d2, 'allE', [1, 4]);
  add(d2, 'impI', [5], { fml: G('all u P(u)') });
  add(d2, 'allI', [6], { x: 'y' });
  // =I as a start line, its term typed.
  const d3 = mk({ x: 0 });
  add(d3, 'eqI', [], { tree: [0], focus: 0, vars: ['x'], hyps: [], term: parseTerm('f(x)', FO_SIG) });
  add(d3, 'allI', [1], { x: 'x' });
  // An open line: its own tree (nodes 0 and 1), a variable, hypotheses at both nodes.
  const d4 = mk({ y: 0 }, { 0: null, 1: 0 });
  add(d4, 'hyp', [], { tree: [0, 1], focus: 0, vars: ['y'], hyps: [H(1, 'Q(c)')], fml: G('all u P(u)') });
  add(d4, 'var', [], { tree: [0, 1], focus: 0, vars: ['y'], name: 'y' });
  add(d4, 'allE', [1, 2]);
  // An open line with its focus off the root and no hypotheses.
  const d5 = mk({}, { 0: null, 1: 0, 2: 0 });
  add(d5, 'topI', [], { tree: [0, 1, 2], focus: 2, vars: [], hyps: [] });
  add(d5, 'gotoI', [1], { source: 0 });
  // ∀E and ∃I with typed terms (no term lines).
  const d6 = mk({ y: 0 });
  add(d6, 'hyp', [], { tree: [0], focus: 0, vars: ['y'], hyps: [], fml: G('all u P(u)') });
  add(d6, 'allE', [1], { term: parseTerm('f(y)', FO_SIG) });
  add(d6, 'exI', [2], { fml: G('ex u P(u)'), term: parseTerm('f(y)', FO_SIG) });
  add(d6, 'impI', [3], { fml: G('all u P(u)') });
  add(d6, 'allI', [4], { x: 'y' });
  return [
    { name: '∀u∀v (Q(u) → P(v) → P(v)), through W with an unnamed entry', d: d1 },
    { name: '∀v (∀u P(u) → P(f(c))), through a weakened term line', d: d2 },
    { name: '∀u (f(u) = f(u)), by =I as a start line', d: d3 },
    { name: 'an open line: P(y) from ∀u P(u) at node 0 and Q(c) at node 1', d: d4 },
    { name: 'an open line: @2 ⊤ at node 0 of the tree 0, 1, 2', d: d5 },
    { name: '∀v (∀u P(u) → ∃u P(u)), by ∀E and ∃I at the typed term f(y)', d: d6 },
  ];
}
