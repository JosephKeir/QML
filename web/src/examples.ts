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
import { parseAt } from './notation/parse';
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

