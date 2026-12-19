/**
 * Derivations that exercise corners of the Lean export (plan §9.6) without being worked examples:
 * they go into `QML/QML_v14_WebExamples.lean` after the examples, so CI's Lean build checks them.
 */
import { applyLine, envOf } from '../check/check';
import type { Derivation, Hyp, Line } from '../core/line';
import { kSystem } from '../core/system';
import { FO_SIG } from '../examples';
import { parseAt, parseTerm, parseTy } from '../notation/parse';
import { derivedById, runMacro } from '../rules/derived';
import type { Addr } from '../core/syntax';

const G = (s: string, at = 0) => parseAt(s, at, FO_SIG);
const H = (n: number, s: string): Hyp => ({ node: n, f: G(s, n) });
/** A hypothesis typed with a derivation's variables (≡ needs their types). */
const Q = (n: number, s: string, d: Derivation): Hyp => ({ node: n, f: parseAt(s, n, FO_SIG, d.variables) });

/** A derivation: variables at nodes, `[node, type]` for a type other than ι. */
function mk(vars: Record<string, number | [number, string]>, registry: Record<number, number | null> = { 0: null },
  sys = {}): Derivation {
  return { format: 'qml-v14-derivation', version: 2, signature: FO_SIG, system: { ...kSystem(), ...sys }, registry,
    variables: Object.fromEntries(Object.entries(vars).map(([x, n]) => [x, typeof n === 'number'
      ? { node: n, ty: { k: 'base' as const } } : { node: n[0], ty: parseTy(n[1]) }])),
    lines: [] };
}
const tm = (s: string) => parseTerm(s, FO_SIG);
/** Adds a line (a derived rule adds its expansion); returns the number of the last line. */
function add(d: Derivation, rule: string, cites: number[] = [], params: Record<string, unknown> = {}): number {
  const c = cites.map((x) => x - 1);
  if (derivedById(rule)) d.lines.push(...runMacro(envOf(d), d.lines, rule, c, params));
  else d.lines.push({ ...applyLine(envOf(d), c.map((x) => d.lines[x]), rule, params), rule, cites: c, params } as Line);
  return d.lines.length;
}
/** `o`'s content at node `w`. */
const cont = (o: string, w: number): Addr => ({ root: { free: o }, steps: [{ k: 'dia', w: { free: w } }] });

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
  // Stage 3: converse Barcan for necessary objects (K).
  const e1 = mk({ y: [0, '[]base'] }, { 0: null, 1: 0 });
  add(e1, 'hyp', [], { tree: [0, 1], focus: 0, vars: ['y'], hyps: [], fml: G('[]all u P(u)') });
  add(e1, 'nuE', [1], { target: 1 });
  add(e1, 'gotoE', [2]);
  add(e1, 'allE', [3], { term: tm('y_1') });
  add(e1, 'gotoI', [4], { source: 0 });
  add(e1, 'nuI', [5], { leaf: 1 });
  add(e1, 'allI', [6], { x: 'y' });
  add(e1, 'impI', [7], { fml: G('[]all u P(u)') });
  // ∀E at □c, built as term lines: c at a frozen leaf, atm, nutm.
  const e2 = mk({}, { 0: null, 1: 0 });
  add(e2, 'hyp', [], { tree: [0], focus: 0, vars: [], hyps: [], fml: G('all y:[]base []P(y_#0)') });
  add(e2, 'fn', [], { f: 'c', tree: [0, 1], focus: 1, vars: [], frozen: [1] });
  add(e2, 'atT', [2], { source: 0 });
  add(e2, 'nuT', [3], { leaf: 1 });
  add(e2, 'allE', [1, 4]);
  add(e2, 'impI', [5], { fml: G('all y:[]base []P(y_#0)') });
  // T: a necessary object's value at the node itself.
  const e3 = mk({ y: [0, '[]base'] }, { 0: null }, { T: true });
  add(e3, 'hyp', [], { tree: [0], focus: 0, vars: ['y'], hyps: [], fml: G('[]P(y_#0)') });
  add(e3, 'nuE', [1], { target: 0 });
  add(e3, 'gotoE', [2]);
  add(e3, 'impI', [3], { fml: G('[]P(y_#0)') });
  add(e3, 'allI', [4], { x: 'y' });
  // A pair read through .1, and ∀E at a variable of type □ι (written η-long).
  const e4 = mk({ z: [0, '[]base'] });
  add(e4, 'hyp', [], { tree: [0], focus: 0, vars: ['z'], hyps: [], fml: G('all y:[]base []P(y_#0)') });
  add(e4, 'allE', [1], { term: tm('z') });
  add(e4, 'allI', [2], { x: 'z' });
  add(e4, 'impI', [3], { fml: G('all y:[]base []P(y_#0)') });
  const e5 = mk({});
  add(e5, 'hyp', [], { tree: [0], focus: 0, vars: [], hyps: [], fml: G('all u:(base * base) P(u.1)') });
  add(e5, 'allE', [1], { term: tm('<c, f(c)>') });
  add(e5, 'impI', [2], { fml: G('all u:(base * base) P(u.1)') });
  // ∃I at □c.
  const e6 = mk({});
  add(e6, 'hyp', [], { tree: [0], focus: 0, vars: [], hyps: [], fml: G('[]P(c)') });
  add(e6, 'exI', [1], { fml: G('ex y:[]base []P(y_#0)'), term: tm('[]c') });
  add(e6, 'impI', [2], { fml: G('[]P(c)') });
  // An open line with a variable of type □ι and a hypothesis that reads its value.
  const e7 = mk({ y: [0, '[]base'] });
  add(e7, 'hyp', [], { tree: [0], focus: 0, vars: ['y'], hyps: [], fml: G('[]P(y_#0)') });
  // Stage 4a.  ◇⁰E with ∃I at the opened content, then ∀I over the possible object.
  const g1 = mk({ o: [0, '<>base'] }, { 0: null, 1: 0 });
  const F1 = G('<>0_{o{1}} @1 P(o{1})');
  add(g1, 'hyp', [], { tree: [0, 1], focus: 0, vars: ['o'], hyps: [], fml: F1 });
  add(g1, 'hyp', [], { tree: [0, 1], focus: 0, vars: ['o'], opened: [cont('o', 1)], hyps: [{ node: 0, f: F1 }],
    fml: G('@1 P(o{1})') });
  add(g1, 'gotoE', [2]);
  add(g1, 'exI', [3], { term: tm('o{1}'), fml: G('ex z P(z)', 1) });
  add(g1, 'gotoI', [4], { source: 0 });
  add(g1, 'opnE', [1, 5]);
  add(g1, 'impI', [6], { fml: F1 });
  add(g1, 'allI', [7], { x: 'o' });
  // ◇⁰I: an open line in a context with an opening (the premise has it twice in Lean).
  const g2 = mk({ o: [0, '<>base'] }, { 0: null, 1: 0 });
  add(g2, 'hyp', [], { tree: [0, 1], focus: 1, vars: ['o'], opened: [cont('o', 1)], hyps: [], fml: G('P(o{1})', 1) });
  add(g2, 'opnI', [1], { y: cont('o', 1) });
  add(g2, 'gotoI', [2], { source: 0 });
  // ∀E at a variable of type ◇ι, written η-long (diatm on the variable itself).
  const g3 = mk({ o: [0, '<>base'] }, { 0: null, 1: 0 });
  const F3 = G('all p:<>base @1 <>0_{p{1}} T');
  add(g3, 'hyp', [], { tree: [0, 1], focus: 0, vars: ['o'], hyps: [], fml: F3 });
  add(g3, 'allE', [1], { term: tm('o') });
  add(g3, 'impI', [2], { fml: F3 });
  add(g3, 'allI', [3], { x: 'o' });
  // ∀E at a diatm typed, and at one built as term lines (a frozen leaf with o's content opened).
  const g4 = mk({ o: [0, '<>base'] }, { 0: null, 1: 0, 2: 0 });
  const F4 = G('all p:<>base <>0_{p{1}} @1 P(p{1})');
  add(g4, 'hyp', [], { tree: [0, 1], focus: 0, vars: ['o'], hyps: [], fml: F4 });
  add(g4, 'allE', [1], { term: tm('<>_o f(o{#0})') });
  const tv = { tree: [0, 1, 2], focus: 2, vars: ['o'], frozen: [2], opened: [cont('o', 2)] };
  add(g4, 'var', [], { ...tv, addr: cont('o', 2) });
  add(g4, 'fn', [3], { f: 'f' });
  add(g4, 'diaT', [4]);
  add(g4, 'allE', [1, 5]);
  add(g4, 'andI', [2, 6]);
  add(g4, 'impI', [7], { fml: F4 });
  // The converse of naming, by ◇ₓE*: ∀o:◇ι (◇_o P(o⦃▢0⦄) → ◇∃x P(x)).
  const g5 = mk({ o: [0, '<>base'] }, { 0: null, 1: 0 });
  const F5 = G('<>_o P(o{#0})');
  const a5 = add(g5, 'hyp', [], { tree: [0], focus: 0, vars: ['o'], hyps: [], fml: F5 });
  add(g5, 'hyp', [], { tree: [0, 1], focus: 1, vars: ['o'], opened: [cont('o', 1)], hyps: [{ node: 0, f: F5 }],
    fml: G('P(o{1})', 1) });
  const c5 = add(g5, 'exI', [a5 + 1], { term: tm('o{1}'), fml: G('ex z P(z)', 1) });
  const e5b = add(g5, 'diaI', [c5], { source: 0 });
  const f5 = add(g5, 'diaXEs', [a5, e5b]);
  const i5 = add(g5, 'impI', [f5], { fml: F5 });
  add(g5, 'allI', [i5], { x: 'o' });
  // Stage 4b: ≡'s rules at □ι, as a theorem: ∀y z:□ι (y ≡ z → □P(y_▢0) → □P(z_▢0)), by ≡refl,
  // ≡trans and ≡E (with ≡symm on the way).
  const k1 = mk({ y: [0, '[]base'], z: [0, '[]base'] });
  const q1 = { tree: [0], focus: 0, vars: ['y', 'z'], hyps: [Q(0, 'y == z', k1), Q(0, '[] P(y_#0)', k1)] };
  const e1b = add(k1, 'hyp', [], { ...q1, fml: Q(0, 'y == z', k1).f });
  const g1b = add(k1, 'hyp', [], { ...q1, fml: Q(0, '[] P(y_#0)', k1).f });
  add(k1, 'eqhSymm', [e1b]);
  const r1b = add(k1, 'eqhRefl', [], { ...q1, term: tm('y') });
  const t1b = add(k1, 'eqhTrans', [r1b, e1b]);
  const l1b = add(k1, 'eqhE', [t1b, g1b], { fml: Q(0, '[] P(z_#0)', k1).f });
  const i1b = add(k1, 'impI', [add(k1, 'impI', [l1b], { fml: Q(0, '[] P(y_#0)', k1).f })], { fml: Q(0, 'y == z', k1).f });
  add(k1, 'allI', [add(k1, 'allI', [i1b], { x: 'z' })], { x: 'y' });
  // Each axiom row of law, as a start line (an open line where its pair needs a tree).
  const row = (key: string, ty: string, other: number | undefined, sys: object, registry = { 0: null, 1: 0 } as
    Record<number, number | null>, tree = [0, 1], focus = 0) => {
    const d = mk({}, registry, { ...sys, strong: { [key]: true } });
    const [law, half, kind] = key.split('.');
    add(d, 'law', [], { tree, focus, vars: [], hyps: [], law, half, kind, other, ty: parseTy(ty) });
    return d;
  };
  const R3 = { 0: null, 1: 0, 2: 1 };
  // Each injectivity row outside D, from its premise.
  const inj = (key: string, pre: string, concl: string, vars: Record<string, [number, string]>, sys = {}) => {
    const d = mk(vars, { 0: null, 1: 0 }, { ...sys, strong: { [key]: true } });
    const h = add(d, 'hyp', [], { tree: [0, 1], focus: 0, vars: Object.keys(vars), hyps: [], fml: Q(0, pre, d).f });
    add(d, 'lawInj', [h], { kind: key.split('.')[2], other: 1, fml: Q(0, concl, d).f });
    return d;
  };
  return [
    { name: '∀u∀v (Q(u) → P(v) → P(v)), through W with an unnamed entry', d: d1 },
    { name: '∀v (∀u P(u) → P(f(c))), through a weakened term line', d: d2 },
    { name: '∀u (f(u) = f(u)), by =I as a start line', d: d3 },
    { name: 'an open line: P(y) from ∀u P(u) at node 0 and Q(c) at node 1', d: d4 },
    { name: 'an open line: @2 ⊤ at node 0 of the tree 0, 1, 2', d: d5 },
    { name: '∀v (∀u P(u) → ∃u P(u)), by ∀E and ∃I at the typed term f(y)', d: d6 },
    { name: 'stage 3: converse Barcan for necessary objects, □∀x P(x) → ∀y:□ι □P(y_▢0)', d: e1 },
    { name: 'stage 3: ∀E at □c built as term lines (c at a frozen leaf, atm, nutm)', d: e2 },
    { name: 'stage 3, T: ∀y:□ι (□P(y_▢0) → P(y_0))', d: e3 },
    { name: 'stage 3: ∀E at a variable of type □ι, written η-long', d: e4 },
    { name: 'stage 3: ∀E at a pair, read through .1', d: e5 },
    { name: 'stage 3: ∃I at □c', d: e6 },
    { name: 'stage 3: an open line, y : □ι with □P(y_▢0) assumed', d: e7 },
    { name: 'stage 4a: ◇⁰E with ∃I at the opened content o⦃1⦄', d: g1 },
    { name: 'stage 4a: ◇⁰I, an open line with o⦃1⦄ opened', d: g2 },
    { name: 'stage 4a: ∀E at o : ◇ι, written η-long', d: g3 },
    { name: 'stage 4a: ∀E at ◇_o f(o⦃▢0⦄), typed and built as term lines', d: g4 },
    { name: 'stage 4a: the converse of naming, ∀o:◇ι (◇_o P(o⦃▢0⦄) → ◇∃x P(x)), by ◇ₓE*', d: g5 },
    { name: 'stage 4b: ∀y z:□ι (y ≡ z → □P(y_▢0) → □P(z_▢0)), by ≡refl, ≡trans, ≡E', d: k1 },
    { name: 'stage 4b: naming (strong surjective K, possible objects)', d: row('onto.dia.edge', '<>base', 1, {}) },
    { name: 'stage 4b: strong surjective T at the loop', d: row('onto.box.loop', '[]base', undefined, { T: true },
      { 0: null }, [0]) },
    { name: 'stage 4b: strong surjective B, possible objects', d: row('onto.dia.conv', '<>base', 1, { B: true }) },
    { name: 'stage 4b: strong surjective D, under ¬ν¬', d: row('onto.box.ser', '[]base', undefined, { D: true },
      { 0: null }, [0]) },
    { name: 'stage 4b: strong injective D, possible objects', d: row('inj.dia.ser', '<>base', undefined, { D: true },
      { 0: null }, [0]) },
    { name: 'stage 4b: strong surjective 4 along a composite arrow 0 → 2', d: row('onto.box.comp', '[]base', 2,
      { Four: true }, R3, [0, 1, 2]) },
    { name: 'stage 4b: strong surjective 4, possible objects', d: row('onto.dia.comp', '<>base', 1, { Four: true }) },
    { name: 'stage 4b: strong surjective 5 at the pair (1, 2)', d: row('onto.box.eucl', '[]base', 1, { Five: true },
      R3, [0, 1, 2], 1) },
    { name: 'stage 4b: strong surjective 5, possible objects', d: row('onto.dia.eucl', '<>base', 1, { Five: true },
      R3, [0, 1, 2], 1) },
    { name: 'stage 4b: necessity of distinctness, from @1 (y_1 = z_1)', d: inj('inj.box.edge', '@1 (y_1 = z_1)',
      'y == z', { y: [0, '[]base'], z: [0, '[]base'] }) },
    { name: 'stage 4b: strong injective K, possible objects', d: inj('inj.dia.edge',
      '@1 <>0_{o{1}} <>0_{p{1}} (o{1} = p{1})', 'o == p', { o: [0, '<>base'], p: [0, '<>base'] }) },
    { name: 'stage 4b: strong injective 4, necessary objects', d: inj('inj.box.comp', 'nu1 @#0 (y_#0 = z_#0)',
      'y == z', { y: [0, '[]base'], z: [0, '[]base'] }, { Four: true }) },
  ];
}
