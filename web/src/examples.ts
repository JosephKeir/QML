/**
 * Worked examples, written as rule scripts: each step names a rule (primitive or derived), the
 * steps it cites (1-based) and its parameters, and the derivation is built by applying them, so the
 * examples are checked by construction (and again by the tests).  A derived rule adds several lines;
 * citing its step cites its last line.
 */
import { applyLine, envOf } from './check/check';
import type { Derivation, Hyp, Line } from './core/line';
import type { Signature } from './core/signature';
import { kSystem, type ModalSys } from './core/system';
import type { Registry } from './core/tree';
import type { VarRegistry } from './core/vars';
import { parseAt, parseTerm, parseTy } from './notation/parse';
import type { Addr } from './core/syntax';
import { derivedById, runMacro } from './rules/derived';

interface Step { rule: string; cites?: number[]; params?: Record<string, unknown> }
export interface Example {
  name: string;
  /** The theorem it proves, as text at the root. */
  goal: string;
  sys: Partial<ModalSys>;
  registry: Registry;
  /** The signature, if not `exampleSignature()` (stage 2 on). */
  sig?: Signature;
  /** The variables the example declares (stage 2 on). */
  vars?: VarRegistry;
  steps: Step[];
}

const F = (text: string, at: number) => parseAt(text, at);
const H = (node: number, text: string): Hyp => ({ node, f: F(text, node) });
/** A start line's context. */
const C = (tree: number[], focus: number, hyps: Hyp[]) => ({ tree, focus, hyps });

/* First order (stage 2): a signature with constants, a function and relations of several arities. */
export const FO_SIG: Signature = {
  funcs: [{ name: 'c', arity: 0 }, { name: 'f', arity: 1 }],
  rels: [{ name: 'P', arity: 1 }, { name: 'Q', arity: 1 }, { name: 'S', arity: 2 }],
};
const G = (text: string, at: number) => parseAt(text, at, FO_SIG);
const GH = (node: number, text: string): Hyp => ({ node, f: G(text, node) });
/** A first-order start line's context: tree, focus, variables, hypotheses. */
const V = (tree: number[], focus: number, vars: string[], hyps: Hyp[] = []) => ({ tree, focus, vars, hyps });
const vars = (o: Record<string, number>): VarRegistry =>
  Object.fromEntries(Object.entries(o).map(([x, node]) => [x, { node, ty: { k: 'base' as const } }]));
/** Variables with types (stage 3): `[node, type]`. */
const tvars = (o: Record<string, [number, string]>): VarRegistry =>
  Object.fromEntries(Object.entries(o).map(([x, [node, t]]) => [x, { node, ty: parseTy(t) }]));
/** A typed term, and an address. */
const TT = (text: string) => parseTerm(text, FO_SIG);
const TA = (text: string): Addr => (TT(text) as { v: Addr }).v;
/** Formulas with `≡`, typed with the example's variables (stage 4b). */
const GV = (vs: VarRegistry) => (text: string, at: number) => parseAt(text, at, FO_SIG, vs);
const A_PQ = 'all u. P(u) -> Q(u)';
const E_ALL = 'ex u all v S(u, v)';

export const EXAMPLES: Example[] = [
  {
    name: 'K: □(p → q) → (□p → □q)', goal: '[](p->q) -> ([]p -> []q)', sys: {},
    registry: { 0: null, 1: 0 },
    steps: [
      { rule: 'hyp', params: { ...C([0, 1], 0, [H(0, '[]p')]), fml: F('[](p->q)', 0) } },
      { rule: 'hyp', params: { ...C([0, 1], 0, [H(0, '[](p->q)')]), fml: F('[]p', 0) } },
      { rule: 'nuE', cites: [1], params: { target: 1 } },
      { rule: 'nuE', cites: [2], params: { target: 1 } },
      { rule: 'gotoE', cites: [3] },
      { rule: 'gotoE', cites: [4] },
      { rule: 'impE', cites: [5, 6] },
      { rule: 'gotoI', cites: [7], params: { source: 0 } },
      { rule: 'nuI', cites: [8], params: { leaf: 1 } },
      { rule: 'impI', cites: [9], params: { fml: F('[]p', 0) } },
      { rule: 'impI', cites: [10], params: { fml: F('[](p->q)', 0) } },
    ],
  },
  {
    name: 'K: □p ∧ □q → □(p ∧ q)', goal: '[]p & []q -> [](p & q)', sys: {},
    registry: { 0: null, 1: 0 },
    steps: [
      { rule: 'hyp', params: { ...C([0, 1], 0, []), fml: F('[]p & []q', 0) } },
      { rule: 'andE1', cites: [1] },
      { rule: 'andE2', cites: [1] },
      { rule: 'nuE', cites: [2], params: { target: 1 } },
      { rule: 'nuE', cites: [3], params: { target: 1 } },
      { rule: 'gotoE', cites: [4] },
      { rule: 'gotoE', cites: [5] },
      { rule: 'andI', cites: [6, 7] },
      { rule: 'gotoI', cites: [8], params: { source: 0 } },
      { rule: 'nuI', cites: [9], params: { leaf: 1 } },
      { rule: 'impI', cites: [10], params: { fml: F('[]p & []q', 0) } },
    ],
  },
  {
    name: 'T: □p → p', goal: '[]p -> p', sys: { T: true }, registry: { 0: null },
    steps: [
      { rule: 'hyp', params: { ...C([0], 0, []), fml: F('[]p', 0) } },
      { rule: 'nuE', cites: [1], params: { target: 0 } },
      { rule: 'gotoE', cites: [2] },
      { rule: 'impI', cites: [3], params: { fml: F('[]p', 0) } },
    ],
  },
  {
    name: 'D: ◇⊤', goal: '<>T', sys: { D: true }, registry: { 0: null, 1: 0 },
    steps: [
      { rule: 'hyp', params: { ...C([0, 1], 0, []), fml: F('[]~T', 0) } },
      { rule: 'nuE', cites: [1], params: { target: 1 } },
      { rule: 'gotoE', cites: [2] },
      { rule: 'topI', params: C([0, 1], 1, [H(0, '[]~T')]) },
      { rule: 'impE', cites: [3, 4] },
      { rule: 'botE', cites: [5], params: { node: 0, fml: F('F', 0) } },
      { rule: 'D', cites: [6], params: { leaf: 1 } },
      { rule: 'impI', cites: [7], params: { fml: F('[]~T', 0) } },
    ],
  },
  {
    name: 'B: p → □◇p', goal: 'p -> []<>p', sys: { B: true }, registry: { 0: null, 1: 0 },
    steps: [
      { rule: 'hyp', params: { ...C([0, 1], 0, [H(1, '[]~p')]), fml: F('p', 0) } },
      { rule: 'hyp', params: { ...C([0, 1], 1, [H(0, 'p')]), fml: F('[]~p', 1) } },
      { rule: 'nuE', cites: [2], params: { target: 0 } },
      { rule: 'gotoE', cites: [3] },
      { rule: 'impE', cites: [1, 4] },
      { rule: 'botE', cites: [5], params: { node: 1, fml: F('F', 1) } },
      { rule: 'impI', cites: [6], params: { fml: F('[]~p', 1) } },
      { rule: 'gotoI', cites: [7], params: { source: 0 } },
      { rule: 'nuI', cites: [8], params: { leaf: 1 } },
      { rule: 'impI', cites: [9], params: { fml: F('p', 0) } },
    ],
  },
  {
    name: '4: □p → □□p', goal: '[]p -> [][]p', sys: { Four: true }, registry: { 0: null, 1: 0, 2: 1 },
    steps: [
      { rule: 'hyp', params: { ...C([0, 1, 2], 0, []), fml: F('[]p', 0) } },
      { rule: 'nuE', cites: [1], params: { target: 2 } },
      { rule: 'gotoE', cites: [2] },
      { rule: 'gotoI', cites: [3], params: { source: 1 } },
      { rule: 'nuI', cites: [4], params: { leaf: 2 } },
      { rule: 'gotoI', cites: [5], params: { source: 0 } },
      { rule: 'nuI', cites: [6], params: { leaf: 1 } },
      { rule: 'impI', cites: [7], params: { fml: F('[]p', 0) } },
    ],
  },
  {
    name: '5: ◇p → □◇p', goal: '<>p -> []<>p', sys: { Five: true }, registry: { 0: null, 1: 0, 2: 0 },
    steps: [
      { rule: 'hyp', params: { ...C([0, 1], 0, [H(1, '[]~p')]), fml: F('<>p', 0) } },
      { rule: 'hyp', params: { ...C([0, 1, 2], 1, [H(0, '<>p')]), fml: F('[]~p', 1) } },
      { rule: 'nuE', cites: [2], params: { target: 2 } },
      { rule: 'gotoE', cites: [3] },
      { rule: 'gotoI', cites: [4], params: { source: 0 } },
      { rule: 'nuI', cites: [5], params: { leaf: 2 } },
      { rule: 'impE', cites: [1, 6] },
      { rule: 'botE', cites: [7], params: { node: 1, fml: F('F', 1) } },
      { rule: 'impI', cites: [8], params: { fml: F('[]~p', 1) } },
      { rule: 'gotoI', cites: [9], params: { source: 0 } },
      { rule: 'nuI', cites: [10], params: { leaf: 1 } },
      { rule: 'impI', cites: [11], params: { fml: F('<>p', 0) } },
    ],
  },
  {
    name: 'K, derived rules: □(p → q) → (◇p → ◇q)', goal: '[](p->q) -> (<>p -> <>q)', sys: {},
    registry: { 0: null, 1: 0 },
    steps: [
      { rule: 'hyp', params: { ...C([0], 0, [H(0, '[](p->q)')]), fml: F('<>p', 0) } },
      { rule: 'hyp', params: { ...C([0, 1], 0, [H(0, '<>p'), H(1, 'p')]), fml: F('[](p->q)', 0) } },
      { rule: 'hyp', params: { ...C([0, 1], 1, [H(0, '<>p'), H(0, '[](p->q)')]), fml: F('p', 1) } },
      { rule: 'boxE', cites: [2], params: { target: 1 } },
      { rule: 'impE', cites: [4, 3] },
      { rule: 'diaE', cites: [1, 5] },
      { rule: 'impI', cites: [6], params: { fml: F('<>p', 0) } },
      { rule: 'impI', cites: [7], params: { fml: F('[](p->q)', 0) } },
    ],
  },
  {
    name: 'B, derived rules: ◇□p → p', goal: '<>[]p -> p', sys: { B: true }, registry: { 0: null, 1: 0 },
    steps: [
      { rule: 'hyp', params: { ...C([0], 0, []), fml: F('<>[]p', 0) } },
      { rule: 'hyp', params: { ...C([0, 1], 1, [H(0, '<>[]p')]), fml: F('[]p', 1) } },
      { rule: 'boxE', cites: [2], params: { target: 0 } },
      { rule: 'diaEs', cites: [1, 3] },
      { rule: 'impI', cites: [4], params: { fml: F('<>[]p', 0) } },
    ],
  },
  {
    name: 'K, derived rules: □¬p → ¬◇p', goal: '[]~p -> ~<>p', sys: {}, registry: { 0: null, 1: 0 },
    steps: [
      { rule: 'hyp', params: { ...C([0], 0, [H(0, '[]~p')]), fml: F('<>p', 0) } },
      { rule: 'hyp', params: { ...C([0, 1], 0, [H(0, '<>p'), H(1, 'p')]), fml: F('[]~p', 0) } },
      { rule: 'hyp', params: { ...C([0, 1], 1, [H(0, '<>p'), H(0, '[]~p')]), fml: F('p', 1) } },
      { rule: 'boxE', cites: [2], params: { target: 1 } },
      { rule: 'impE', cites: [4, 3] },
      { rule: 'diaEs', cites: [1, 5] },
      { rule: 'impI', cites: [6], params: { fml: F('<>p', 0) } },
      { rule: 'impI', cites: [7], params: { fml: F('[]~p', 0) } },
    ],
  },
  {
    name: 'Classical, derived rules: ¬□p → ◇¬p', goal: '~[]p -> <>~p', sys: {}, registry: { 0: null, 1: 0 },
    steps: [
      { rule: 'hyp', params: { ...C([0, 1], 1, [H(0, '~[]p'), H(0, '[]~~p')]), fml: F('~p', 1) } },
      { rule: 'hyp', params: { ...C([0, 1], 0, [H(0, '~[]p'), H(1, '~p')]), fml: F('[]~~p', 0) } },
      { rule: 'boxE', cites: [2], params: { target: 1 } },
      { rule: 'impE', cites: [3, 1] },
      { rule: 'raa', cites: [4], params: { node: 1, fml: F('p', 1) } },
      { rule: 'boxI', cites: [5] },
      { rule: 'hyp', params: { ...C([0], 0, [H(0, '[]~~p')]), fml: F('~[]p', 0) } },
      { rule: 'impE', cites: [7, 6] },
      { rule: 'negI', cites: [8], params: { node: 0, fml: F('[]~~p', 0) } },
      { rule: 'impI', cites: [9], params: { fml: F('~[]p', 0) } },
    ],
  },
  {
    name: 'First order: ∀x(P(x) → Q(x)) → (∀x P(x) → ∀x Q(x))', goal: `(${A_PQ}) -> (all u P(u)) -> all u Q(u)`,
    sys: {}, registry: { 0: null }, sig: FO_SIG, vars: vars({ y: 0 }),
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, ['y'], [GH(0, 'all u P(u)')]), fml: G(A_PQ, 0) } },
      { rule: 'hyp', params: { ...V([0], 0, ['y'], [GH(0, A_PQ)]), fml: G('all u P(u)', 0) } },
      { rule: 'var', params: { ...V([0], 0, ['y']), name: 'y' } },
      { rule: 'allE', cites: [1, 3] },
      { rule: 'allE', cites: [2, 3] },
      { rule: 'impE', cites: [4, 5] },
      { rule: 'allI', cites: [6], params: { x: 'y' } },
      { rule: 'impI', cites: [7], params: { fml: G('all u P(u)', 0) } },
      { rule: 'impI', cites: [8], params: { fml: G(A_PQ, 0) } },
    ],
  },
  {
    name: 'First order: ∃x∀y S(x, y) → ∀y∃x S(x, y)', goal: `${E_ALL} -> all v ex u S(u, v)`,
    sys: {}, registry: { 0: null }, sig: FO_SIG, vars: vars({ a: 0, b: 0 }),
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, ['b']), fml: G(E_ALL, 0) } },
      { rule: 'hyp', params: { ...V([0], 0, ['a', 'b'], [GH(0, E_ALL)]), fml: G('all v S(a, v)', 0) } },
      { rule: 'var', params: { ...V([0], 0, ['a', 'b']), name: 'b' } },
      { rule: 'allE', cites: [2, 3] },
      { rule: 'var', params: { ...V([0], 0, ['a', 'b']), name: 'a' } },
      { rule: 'exI', cites: [4, 5], params: { fml: G('ex u S(u, b)', 0) } },
      { rule: 'exE', cites: [1, 6] },
      { rule: 'allI', cites: [7], params: { x: 'b' } },
      { rule: 'impI', cites: [8], params: { fml: G(E_ALL, 0) } },
    ],
  },
  {
    name: 'First order: ∀x P(x) → P(c), at a constant', goal: 'all u P(u) -> P(c)',
    sys: {}, registry: { 0: null }, sig: FO_SIG,
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, []), fml: G('all u P(u)', 0) } },
      { rule: 'fn', params: { ...V([0], 0, []), f: 'c' } },
      { rule: 'allE', cites: [1, 2] },
      { rule: 'impI', cites: [3], params: { fml: G('all u P(u)', 0) } },
    ],
  },
  {
    name: 'First order: ∀x P(x) → ∃x P(x), given a constant (domains may be empty)',
    goal: 'all u P(u) -> ex u P(u)', sys: {}, registry: { 0: null }, sig: FO_SIG,
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, []), fml: G('all u P(u)', 0) } },
      { rule: 'fn', params: { ...V([0], 0, []), f: 'c' } },
      { rule: 'allE', cites: [1, 2] },
      { rule: 'exI', cites: [3, 2], params: { fml: G('ex u P(u)', 0) } },
      { rule: 'impI', cites: [4], params: { fml: G('all u P(u)', 0) } },
    ],
  },
  {
    name: 'First order: ∀x∀y (x = y → y = x)', goal: 'all u all v (u = v -> v = u)',
    sys: {}, registry: { 0: null }, sig: FO_SIG, vars: vars({ a: 0, b: 0 }),
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, ['a', 'b']), fml: G('a = b', 0) } },
      { rule: 'var', params: { ...V([0], 0, ['a', 'b']), name: 'a' } },
      { rule: 'eqI', cites: [2] },
      { rule: 'W', cites: [3], params: { tree: [0], vars: ['a', 'b'], hyps: [GH(0, 'a = b')] } },
      { rule: 'eqE', cites: [1, 4], params: { fml: G('b = a', 0) } },
      { rule: 'impI', cites: [5], params: { fml: G('a = b', 0) } },
      { rule: 'allI', cites: [6], params: { x: 'b' } },
      { rule: 'allI', cites: [7], params: { x: 'a' } },
    ],
  },
  {
    name: 'First order, K: □∀x(P(x) → Q(x)) → (□∀x P(x) → □∀x Q(x))',
    goal: `[](${A_PQ}) -> ([] all u P(u)) -> [] all u Q(u)`,
    sys: {}, registry: { 0: null, 1: 0 }, sig: FO_SIG, vars: vars({ y: 1 }),
    steps: [
      { rule: 'hyp', params: { ...V([0, 1], 0, ['y'], [GH(0, '[] all u P(u)')]), fml: G(`[](${A_PQ})`, 0) } },
      { rule: 'hyp', params: { ...V([0, 1], 0, ['y'], [GH(0, `[](${A_PQ})`)]), fml: G('[] all u P(u)', 0) } },
      { rule: 'boxE', cites: [1], params: { target: 1 } },
      { rule: 'boxE', cites: [2], params: { target: 1 } },
      { rule: 'var', params: { ...V([0, 1], 1, ['y']), name: 'y' } },
      { rule: 'allE', cites: [3, 5] },
      { rule: 'allE', cites: [4, 5] },
      { rule: 'impE', cites: [6, 7] },
      { rule: 'allI', cites: [8], params: { x: 'y' } },
      { rule: 'boxI', cites: [9] },
      { rule: 'impI', cites: [10], params: { fml: G('[] all u P(u)', 0) } },
      { rule: 'impI', cites: [11], params: { fml: G(`[](${A_PQ})`, 0) } },
    ],
  },
  {
    name: 'First order: □∀x P(x) → □P(c), the constant read at the successor',
    goal: '[] all u P(u) -> [] P(c)', sys: {}, registry: { 0: null, 1: 0 }, sig: FO_SIG,
    steps: [
      { rule: 'hyp', params: { ...V([0, 1], 0, []), fml: G('[] all u P(u)', 0) } },
      { rule: 'boxE', cites: [1], params: { target: 1 } },
      { rule: 'fn', params: { ...V([0, 1], 1, []), f: 'c' } },
      { rule: 'allE', cites: [2, 3] },
      { rule: 'boxI', cites: [4] },
      { rule: 'impI', cites: [5], params: { fml: G('[] all u P(u)', 0) } },
    ],
  },
  /* Stage 3: modal types (plan §10.8 step 6). */
  {
    name: 'Modal types, K: □∀x P(x) → ∀y:□ι □P(y_▢0), converse Barcan for necessary objects',
    goal: '[] all u P(u) -> all y:[]base [] P(y_#0)', sys: {}, registry: { 0: null, 1: 0 }, sig: FO_SIG,
    vars: tvars({ y: [0, '[]base'] }),
    steps: [
      { rule: 'hyp', params: { ...V([0, 1], 0, ['y']), fml: G('[] all u P(u)', 0) } },
      { rule: 'boxE', cites: [1], params: { target: 1 } },
      { rule: 'var', params: { ...V([0, 1], 1, ['y']), addr: TA('y_1') } },
      { rule: 'allE', cites: [2, 3] },
      { rule: 'boxI', cites: [4] },
      { rule: 'allI', cites: [5], params: { x: 'y' } },
      { rule: 'impI', cites: [6], params: { fml: G('[] all u P(u)', 0) } },
    ],
  },
  {
    name: 'Modal types: ∀y:□ι □P(y_▢0) → □P(c), at the necessary object □c (built as term lines)',
    goal: 'all y:[]base [] P(y_#0) -> [] P(c)', sys: {}, registry: { 0: null, 1: 0 }, sig: FO_SIG,
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, []), fml: G('all y:[]base [] P(y_#0)', 0) } },
      { rule: 'fn', params: { ...V([0, 1], 1, []), frozen: [1], f: 'c' } },
      { rule: 'atT', cites: [2], params: { source: 0 } },
      { rule: 'nuT', cites: [3], params: { leaf: 1 } },
      { rule: 'allE', cites: [1, 4] },
      { rule: 'impI', cites: [5], params: { fml: G('all y:[]base [] P(y_#0)', 0) } },
    ],
  },
  {
    name: 'Modal types, T: ∀y:□ι (□P(y_▢0) → P(y_0)), a necessary object\'s value at the node itself',
    goal: 'all y:[]base ([] P(y_#0) -> P(y_0))', sys: { T: true }, registry: { 0: null }, sig: FO_SIG,
    vars: tvars({ y: [0, '[]base'] }),
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, ['y']), fml: G('[] P(y_#0)', 0) } },
      { rule: 'boxE', cites: [1], params: { target: 0 } },
      { rule: 'impI', cites: [2], params: { fml: G('[] P(y_#0)', 0) } },
      { rule: 'allI', cites: [3], params: { x: 'y' } },
    ],
  },
  {
    name: 'Modal types, products: ∀u:(ι × ι) S(u.1, u.2) → ∀x S(x, x), at the pair ⟨y, y⟩',
    goal: 'all u:(base * base) S(u.1, u.2) -> all v S(v, v)', sys: {}, registry: { 0: null }, sig: FO_SIG,
    vars: vars({ y: 0 }),
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, ['y']), fml: G('all u:(base * base) S(u.1, u.2)', 0) } },
      { rule: 'allE', cites: [1], params: { term: TT('<y, y>') } },
      { rule: 'allI', cites: [2], params: { x: 'y' } },
      { rule: 'impI', cites: [3], params: { fml: G('all u:(base * base) S(u.1, u.2)', 0) } },
    ],
  },
  {
    name: 'Modal types, B: ∀x P(x) → □∀a:(@0 ι) @0 P(a@0), objects of the root seen from a successor',
    goal: 'all u P(u) -> [] all a:@0 base @0 P(a@0)', sys: { B: true }, registry: { 0: null, 1: 0 }, sig: FO_SIG,
    vars: tvars({ a: [1, '@0 base'] }),
    steps: [
      { rule: 'hyp', params: { ...V([0, 1], 0, ['a']), fml: G('all u P(u)', 0) } },
      { rule: 'var', params: { ...V([0, 1], 0, ['a']), addr: TA('a@0') } },
      { rule: 'allE', cites: [1, 2] },
      { rule: 'gotoI', cites: [3], params: { source: 1 } },
      { rule: 'allI', cites: [4], params: { x: 'a' } },
      { rule: 'boxI', cites: [5] },
      { rule: 'impI', cites: [6], params: { fml: G('all u P(u)', 0) } },
    ],
  },
  {
    name: 'Modal types: ∃y:□ι □P(y_▢0) → □∃x P(x), by ∃E at a necessary object',
    goal: 'ex y:[]base [] P(y_#0) -> [] ex u P(u)', sys: {}, registry: { 0: null, 1: 0 }, sig: FO_SIG,
    vars: tvars({ z: [0, '[]base'] }),
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, []), fml: G('ex y:[]base [] P(y_#0)', 0) } },
      { rule: 'hyp', params: { ...V([0, 1], 0, ['z'], [GH(0, 'ex y:[]base [] P(y_#0)')]), fml: G('[] P(z_#0)', 0) } },
      { rule: 'boxE', cites: [2], params: { target: 1 } },
      { rule: 'exI', cites: [3], params: { fml: G('ex u P(u)', 1), term: TT('z_1') } },
      { rule: 'boxI', cites: [4] },
      { rule: 'exE', cites: [1, 5] },
      { rule: 'impI', cites: [6], params: { fml: G('ex y:[]base [] P(y_#0)', 0) } },
    ],
  },
  /* Stage 4a: possible objects (plan §11.6 step 6). */
  {
    name: 'Possible objects, K: ◇_o (P(o⦃▢0⦄) ∧ Q(o⦃▢0⦄)) → ◇_o P(o⦃▢0⦄), by ◇ₓE',
    goal: 'all p:<>base (<>_p (P(p{#0}) & Q(p{#0})) -> <>_p P(p{#0}))', sys: {}, registry: { 0: null, 1: 0 },
    sig: FO_SIG, vars: tvars({ o: [0, '<>base'] }),
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, ['o']), fml: G('<>_o (P(o{#0}) & Q(o{#0}))', 0) } },
      { rule: 'hyp', params: { ...V([0, 1], 1, ['o'], [GH(0, '<>_o (P(o{#0}) & Q(o{#0}))')]), opened: [TA('o{1}')],
        fml: G('P(o{1}) & Q(o{1})', 1) } },
      { rule: 'andE1', cites: [2] },
      { rule: 'diaXE', cites: [1, 3] },
      { rule: 'impI', cites: [4], params: { fml: G('<>_o (P(o{#0}) & Q(o{#0}))', 0) } },
      { rule: 'allI', cites: [5], params: { x: 'o' } },
    ],
  },
  {
    name: 'Possible objects: ∀o:◇ι (◇_o P(o⦃▢0⦄) → ◇∃x P(x)), the converse of naming',
    goal: 'all p:<>base (<>_p P(p{#0}) -> <> ex u P(u))', sys: {}, registry: { 0: null, 1: 0 }, sig: FO_SIG,
    vars: tvars({ o: [0, '<>base'] }),
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, ['o']), fml: G('<>_o P(o{#0})', 0) } },
      { rule: 'hyp', params: { ...V([0, 1], 1, ['o'], [GH(0, '<>_o P(o{#0})')]), opened: [TA('o{1}')],
        fml: G('P(o{1})', 1) } },
      { rule: 'exI', cites: [2], params: { fml: G('ex u P(u)', 1), term: TT('o{1}') } },
      { rule: 'diaI', cites: [3], params: { source: 0 } },
      { rule: 'diaXEs', cites: [1, 4] },
      { rule: 'impI', cites: [5], params: { fml: G('<>_o P(o{#0})', 0) } },
      { rule: 'allI', cites: [6], params: { x: 'o' } },
    ],
  },
  {
    name: 'Possible objects: □∀x P(x) → ∀o:◇ι □_o P(o⦃▢0⦄), by ◇ₓE* and ¬I',
    goal: '[] all u P(u) -> all p:<>base []_p P(p{#0})', sys: {}, registry: { 0: null, 1: 0 }, sig: FO_SIG,
    vars: tvars({ o: [0, '<>base'] }),
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, ['o']), fml: G('[] all u P(u)', 0) } },
      { rule: 'hyp', params: { ...V([0], 0, ['o'], [GH(0, '[] all u P(u)')]), fml: G('<>_o ~P(o{#0})', 0) } },
      { rule: 'hyp', params: { ...V([0, 1], 1, ['o'], [GH(0, '[] all u P(u)'), GH(0, '<>_o ~P(o{#0})')]),
        opened: [TA('o{1}')], fml: G('~P(o{1})', 1) } },
      { rule: 'hyp', params: { ...V([0, 1], 0, ['o'], [GH(0, '<>_o ~P(o{#0})'), GH(1, '~P(o{1})')]),
        opened: [TA('o{1}')], fml: G('[] all u P(u)', 0) } },
      { rule: 'boxE', cites: [4], params: { target: 1 } },
      { rule: 'allE', cites: [5], params: { term: TT('o{1}') } },
      { rule: 'impE', cites: [3, 6] },
      { rule: 'diaXEs', cites: [2, 7] },
      { rule: 'negI', cites: [8], params: { node: 0, fml: G('<>_o ~P(o{#0})', 0) } },
      { rule: 'allI', cites: [9], params: { x: 'o' } },
      { rule: 'impI', cites: [10], params: { fml: G('[] all u P(u)', 0) } },
    ],
  },
  {
    name: 'Possible objects: ◇_o P(f(o⦃▢0⦄)) → ∃p:◇ι ◇_p P(p⦃▢0⦄), at ◇_o f(o⦃▢0⦄) as term lines',
    goal: 'all q:<>base (<>_q P(f(q{#0})) -> ex p:<>base <>_p P(p{#0}))', sys: {}, registry: { 0: null, 1: 0 },
    sig: FO_SIG, vars: tvars({ o: [0, '<>base'] }),
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, ['o']), fml: G('<>_o P(f(o{#0}))', 0) } },
      { rule: 'var', params: { ...V([0, 1], 1, ['o']), frozen: [1], opened: [TA('o{1}')], addr: TA('o{1}') } },
      { rule: 'fn', cites: [2], params: { f: 'f' } },
      { rule: 'diaT', cites: [3] },
      { rule: 'exI', cites: [1, 4], params: { fml: G('ex p:<>base <>_p P(p{#0})', 0) } },
      { rule: 'impI', cites: [5], params: { fml: G('<>_o P(f(o{#0}))', 0) } },
      { rule: 'allI', cites: [6], params: { x: 'o' } },
    ],
  },
  /* Stage 4b: ≡ and the strong laws (plan §11.6 step 6). */
  {
    name: '≡ at ◇ι: ∀o:◇ι o ≡ o, by ≡refl (wherever either is present, both are, with = contents)',
    goal: 'all p:<>base p == p', sys: {}, registry: { 0: null }, sig: FO_SIG, vars: tvars({ o: [0, '<>base'] }),
    steps: [
      { rule: 'eqhRefl', params: { ...V([0], 0, ['o']), term: TT('o') } },
      { rule: 'allI', cites: [1], params: { x: 'o' } },
    ],
  },
  ((vs = tvars({ y: [0, '[]base'], z: [0, '[]base'] }), E = GV(vs)) => ({
    name: 'Leibniz at □ι: ∀y z:□ι (y ≡ z → □P(y_▢0) → □P(z_▢0)), by ≡E',
    goal: 'all y:[]base all z:[]base (y == z -> [] P(y_#0) -> [] P(z_#0))', sys: {}, registry: { 0: null },
    sig: FO_SIG, vars: vs,
    steps: [
      { rule: 'hyp', params: { ...V([0], 0, ['y', 'z'], [{ node: 0, f: E('[] P(y_#0)', 0) }]), fml: E('y == z', 0) } },
      { rule: 'hyp', params: { ...V([0], 0, ['y', 'z'], [{ node: 0, f: E('y == z', 0) }]), fml: E('[] P(y_#0)', 0) } },
      { rule: 'eqhE', cites: [1, 2], params: { fml: E('[] P(z_#0)', 0) } },
      { rule: 'impI', cites: [3], params: { fml: E('[] P(y_#0)', 0) } },
      { rule: 'impI', cites: [4], params: { fml: E('y == z', 0) } },
      { rule: 'allI', cites: [5], params: { x: 'z' } },
      { rule: 'allI', cites: [6], params: { x: 'y' } },
    ],
  }))(),
  ((vs = tvars({ n: [1, 'base'], z: [0, '[]base'] })) => {
    const BH = G('all y:[]base [] P(y_#0)', 0), EH = GV(vs)('@1 (z_1 = n)', 0);
    const c1 = V([0, 1], 0, ['n'], [{ node: 0, f: BH }]);
    const c2 = V([0, 1], 0, ['n', 'z'], [{ node: 0, f: BH }, { node: 0, f: EH }]);
    return {
      name: 'Comprehension (strong surjective K, necessary objects): ∀y:□ι □P(y_▢0) → □∀x P(x)',
      goal: '(all y:[]base [] P(y_#0)) -> [] all u P(u)', sys: { strong: { 'onto.box.edge': true } },
      registry: { 0: null, 1: 0 }, sig: FO_SIG, vars: vs,
      steps: [
        { rule: 'law', params: { ...c1, law: 'onto', half: 'box', kind: 'edge', other: 1, ty: parseTy('[]base') } },
        { rule: 'allE', cites: [1], params: { term: TT('@1 n') } },
        { rule: 'hyp', params: { ...c2, fml: EH } },
        { rule: 'gotoE', cites: [3] },
        { rule: 'hyp', params: { ...c2, fml: BH } },
        { rule: 'allE', cites: [5], params: { term: TT('z') } },
        { rule: 'boxE', cites: [6], params: { target: 1 } },
        { rule: 'eqE', cites: [4, 7], params: { fml: G('P(n)', 1) } },
        { rule: 'gotoI', cites: [8], params: { source: 0 } },
        { rule: 'exE', cites: [2, 9] },
        { rule: 'gotoE', cites: [10] },
        { rule: 'allI', cites: [11], params: { x: 'n' } },
        { rule: 'boxI', cites: [12] },
        { rule: 'impI', cites: [13], params: { fml: BH } },
      ],
    };
  })(),
  ((vs = tvars({ y: [0, '[]base'], z: [0, '[]base'] }), E = GV(vs)) => {
    const N = { node: 0, f: E('~ y == z', 0) }, Q1 = { node: 1, f: E('y_1 = z_1', 1) };
    return {
      name: 'Necessity of distinctness (strong injective K): ∀y z:□ι (¬y ≡ z → □¬(y_▢0 = z_▢0))',
      goal: 'all y:[]base all z:[]base (~ y == z -> [] ~(y_#0 = z_#0))', sys: { strong: { 'inj.box.edge': true } },
      registry: { 0: null, 1: 0 }, sig: FO_SIG, vars: vs,
      steps: [
        { rule: 'hyp', params: { ...V([0, 1], 1, ['y', 'z'], [N]), fml: Q1.f } },
        { rule: 'gotoI', cites: [1], params: { source: 0 } },
        { rule: 'lawInj', cites: [2], params: { kind: 'edge', other: 1, fml: E('y == z', 0) } },
        { rule: 'hyp', params: { ...V([0, 1], 0, ['y', 'z'], [Q1]), fml: N.f } },
        { rule: 'impE', cites: [4, 3] },
        { rule: 'negI', cites: [5], params: { node: 1, fml: Q1.f } },
        { rule: 'boxI', cites: [6] },
        { rule: 'impI', cites: [7], params: { fml: N.f } },
        { rule: 'allI', cites: [8], params: { x: 'z' } },
        { rule: 'allI', cites: [9], params: { x: 'y' } },
      ],
    };
  })(),
  ((vs = tvars({ n: [1, 'base'], o: [0, '<>base'] })) => {
    const E = GV(vs), D = { node: 0, f: G('<> ex u P(u)', 0) }, NG = { node: 0, f: G('~ ex p:<>base <>_p P(p{#0})', 0) };
    const X = { node: 1, f: G('ex u P(u)', 1) }, PN = { node: 1, f: E('P(n)', 1) };
    const OE = { node: 0, f: E('@1 <>0_{o{1}} (o{1} = n)', 0) }, EQ = { node: 1, f: E('o{1} = n', 1) };
    const base = [D, NG, X];
    const inner = [...base, PN, OE, EQ];
    const op = { opened: [TA('o{1}')] };
    return {
      name: 'Naming (strong surjective K, possible objects): ◇∃x P(x) → ∃o:◇ι ◇_o P(o⦃▢0⦄)',
      goal: '<> ex u P(u) -> ex p:<>base <>_p P(p{#0})', sys: { strong: { 'onto.dia.edge': true } },
      registry: { 0: null, 1: 0 }, sig: FO_SIG, vars: vs,
      steps: [
        // naming at the pair (0, 1), at n's value there
        { rule: 'law', params: { ...V([0, 1], 0, ['n'], [...base, PN]), law: 'onto', half: 'dia', kind: 'edge',
          other: 1, ty: parseTy('<>base') } },
        { rule: 'allE', cites: [1], params: { term: TT('@1 n') } },
        // with o's content at 1 opened and equal to n: P(o⦃1⦄), so ◇_o P(o⦃▢0⦄), against the assumption
        { rule: 'hyp', params: { ...V([0, 1], 1, ['n', 'o'], inner), ...op, fml: EQ.f } },
        { rule: 'eqhSymm', cites: [3] },
        { rule: 'hyp', params: { ...V([0, 1], 1, ['n', 'o'], inner), ...op, fml: PN.f } },
        { rule: 'eqE', cites: [4, 5], params: { fml: E('P(o{1})', 1) } },
        { rule: 'opnI', cites: [6], params: { y: TA('o{1}') } },
        { rule: 'diaI', cites: [7], params: { source: 0 } },
        { rule: 'exI', cites: [8], params: { fml: G('ex p:<>base <>_p P(p{#0})', 0), term: TT('o') } },
        { rule: 'hyp', params: { ...V([0, 1], 0, ['n', 'o'], inner), ...op, fml: NG.f } },
        { rule: 'impE', cites: [10, 9] },
        { rule: 'botE', cites: [11], params: { node: 1, fml: G('F', 1) } },
        // ◇⁰E on o's content at 1, then ∃E on o, then ∃E on n, then ◇E*
        { rule: 'hyp', params: { ...V([0, 1], 0, ['n', 'o'], [...base, PN, OE]), fml: OE.f } },
        { rule: 'gotoE', cites: [13] },
        { rule: 'opnE', cites: [14, 12] },
        { rule: 'botE', cites: [15], params: { node: 0, fml: G('F', 0) } },
        { rule: 'exE', cites: [2, 16] },
        { rule: 'botE', cites: [17], params: { node: 1, fml: G('F', 1) } },
        { rule: 'hyp', params: { ...V([0, 1], 1, [], base), fml: X.f } },
        { rule: 'exE', cites: [19, 18] },
        { rule: 'hyp', params: { ...V([0], 0, [], [NG]), fml: D.f } },
        { rule: 'diaEs', cites: [21, 20] },
        { rule: 'raa', cites: [22], params: { node: 0, fml: G('ex p:<>base <>_p P(p{#0})', 0) } },
        { rule: 'impI', cites: [23], params: { fml: D.f } },
      ],
    };
  })(),
];

export const exampleSignature = () => ({ funcs: [], rels: ['p', 'q', 'r'].map((name) => ({ name, arity: 0 })) });

/** Builds an example's derivation by applying its steps. */
export function buildExample(ex: Example): Derivation {
  const d: Derivation = {
    format: 'qml-v14-derivation', version: 2, signature: ex.sig ?? exampleSignature(),
    system: { ...kSystem(), ...ex.sys }, registry: { ...ex.registry }, variables: { ...ex.vars }, lines: [],
  };
  const env = envOf(d);
  const lineOf: number[] = []; // step -> its (last) line
  ex.steps.forEach((s, i) => {
    const cites = (s.cites ?? []).map((c) => lineOf[c - 1]), params = s.params ?? {};
    try {
      if (derivedById(s.rule)) d.lines.push(...runMacro(env, d.lines, s.rule, cites, params));
      else {
        const j = applyLine(env, cites.map((c) => d.lines[c]), s.rule, params);
        d.lines.push({ ...j, rule: s.rule, cites, params } as Line);
      }
      lineOf.push(d.lines.length - 1);
    } catch (e) {
      throw new Error(`${ex.name}, step ${i + 1} (${s.rule}): ${(e as Error).message}`);
    }
  });
  return d;
}

export const emptyDerivation = (): Derivation => ({
  format: 'qml-v14-derivation', version: 2, signature: exampleSignature(), system: kSystem(),
  registry: { 0: null }, variables: {}, lines: [],
});

