/**
 * Flat K's worked examples (plan §13.3 step 6), as rule scripts like the main page's
 * (`../examples.ts`): each step names a rule, the steps it cites (1-based) and its parameters, as
 * text.  A formula or term is read in the step's own context (`ctx`, for a rule with no premises)
 * or its first premise's; a derived rule's step cites its last line.
 */
import type { Signature } from '../core/signature';
import { runFMacro } from './check';
import type { FCtx } from './ctx';
import type { FDerivation, FLine } from './line';
import { parseCtx, parseFormula, parseMotive, parseTerm, parseType } from './parse';
import { applyFRule, fRuleById } from './rules';

export const FLAT_SIG: Signature = {
  funcs: [{ name: 'c', arity: 0 }],
  rels: [{ name: 'p', arity: 0 }, { name: 'q', arity: 0 }, { name: 'P', arity: 1 }, { name: 'Q', arity: 1 },
    { name: 'R', arity: 2 }],
};

interface FStepS {
  rule: string;
  cites?: number[];
  /** The context of a rule with no premises. */
  ctx?: string;
  /** A formula (`hyp`, `lem`, `W`, `∨I`, `→I`, `⊥E`, `∃I`, RAA). */
  f?: string;
  /** A term (`∀E`, `∃I`, `=I`). */
  t?: string;
  /** `Wv`'s variable and type. */
  x?: string;
  ty?: string;
  /** `=E`'s motive, its hole `h`. */
  motive?: string;
  /** `×E`'s pair. */
  z?: string;
  /** `K◇`'s ψ, and the hypotheses read as `□_x` though witness-free. */
  main?: string;
  boxx?: string[];
}

export interface FExample { name: string; goal: string; steps: FStepS[] }

export const FLAT_EXAMPLES: FExample[] = [
  {
    name: 'K: □(p → q) → (□p → □q)', goal: '[](p -> q) -> ([]p -> []q)',
    steps: [
      { rule: 'hyp', ctx: '[]', f: 'p -> q' },
      { rule: 'hyp', ctx: '[]', f: 'p' },
      { rule: 'impE', cites: [1, 2] },
      { rule: 'kBox', cites: [3] },
      { rule: 'impI', cites: [4], f: '[]p' },
      { rule: 'impI', cites: [5], f: '[](p -> q)' },
    ],
  },
  {
    name: 'K for a possible object: □∀x(P x → Q x) → (◇_y P(y) → ◇_y Q(y))',
    goal: 'all y:<>base, [](all x, P(x) -> Q(x)) -> (<>_y P(y) -> <>_y Q(y))',
    steps: [
      { rule: 'hyp', ctx: 'u:<>base, <>_u', f: 'all x, P(x) -> Q(x)' },
      { rule: 'allE', cites: [1], t: 'u' },
      { rule: 'hyp', ctx: 'u:<>base, <>_u', f: 'P(u)' },
      { rule: 'impE', cites: [2, 3] },
      { rule: 'kDia', cites: [4], main: 'P(u)' },
      { rule: 'impI', cites: [5], f: '<>_u P(u)' },
      { rule: 'impI', cites: [6], f: '[](all x, P(x) -> Q(x))' },
      { rule: 'allI', cites: [7] },
    ],
  },
  {
    name: 'The converse Barcan formula: □∀x P x → ∀y:□ι □P(y)',
    goal: '[](all x, P(x)) -> all y:[]base, []P(y)',
    steps: [
      { rule: 'hyp', ctx: 'u:[]base, []', f: 'all x, P(x)' },
      { rule: 'allE', cites: [1], t: 'u' },
      { rule: 'kBox', cites: [2] },
      { rule: 'allI', cites: [3] },
      { rule: 'impI', cites: [4], f: '[](all x, P(x))' },
    ],
  },
  {
    name: 'No possible object makes ⊥ true: ∀y:◇ι ¬◇_y ⊥',
    goal: 'all y:<>base, ~<>_y F',
    steps: [
      { rule: 'hyp', ctx: 'u:<>base', f: '<>_u F' },
      { rule: 'diaBot', cites: [1] },
      { rule: 'impI', cites: [2], f: '<>_u F' },
      { rule: 'allI', cites: [3] },
    ],
  },
  {
    name: '□_y with ◇_y: ∀y:◇ι (□_y P(y) ∧ ◇_y Q(y) → ◇_y (P(y) ∧ Q(y)))',
    goal: 'all y:<>base, []_y P(y) & <>_y Q(y) -> <>_y (P(y) & Q(y))',
    steps: [
      { rule: 'hyp', ctx: 'u:<>base, <>_u', f: 'P(u)' },
      { rule: 'hyp', ctx: 'u:<>base, <>_u', f: 'Q(u)' },
      { rule: 'andI', cites: [1, 2] },
      { rule: 'kDia', cites: [3], main: 'Q(u)' },
      { rule: 'hyp', ctx: 'u:<>base', f: '[]_u P(u) & <>_u Q(u)' },
      { rule: 'andE2', cites: [5] },
      { rule: 'impI', cites: [4], f: '<>_u Q(u)' },
      { rule: 'impE', cites: [7, 6] },
      { rule: 'impI', cites: [8], f: '[]_u P(u)' },
      { rule: 'andE1', cites: [5] },
      { rule: 'impE', cites: [9, 10] },
      { rule: 'impI', cites: [11], f: '[]_u P(u) & <>_u Q(u)' },
      { rule: 'allI', cites: [12] },
    ],
  },
  {
    name: 'Pairs: (∀x∀y R(x, y)) → ∀z:ι×ι R(z.1, z.2)',
    goal: '(all x all y R(x, y)) -> all z:(base * base), R(z.1, z.2)',
    steps: [
      { rule: 'hyp', ctx: 'a:base, b:base', f: 'all x all y R(x, y)' },
      { rule: 'allE', cites: [1], t: 'a' },
      { rule: 'allE', cites: [2], t: 'b' },
      { rule: 'pairE', cites: [3], z: 'z' },
      { rule: 'allI', cites: [4] },
      { rule: 'impI', cites: [5], f: 'all x all y R(x, y)' },
    ],
  },
  {
    name: 'Equality: ∀x∀y (x = y → (P(x) → P(y)))',
    goal: 'all x all y, x = y -> (P(x) -> P(y))',
    steps: [
      { rule: 'hyp', ctx: 'a:base, b:base', f: 'a = b' },
      { rule: 'hyp', ctx: 'a:base, b:base', f: 'P(a)' },
      { rule: 'eqE', cites: [1, 2], motive: 'P(h)' },
      { rule: 'impI', cites: [3], f: 'P(a)' },
      { rule: 'impI', cites: [4], f: 'a = b' },
      { rule: 'allI', cites: [5] },
      { rule: 'allI', cites: [6] },
    ],
  },
  {
    name: 'A possible object’s content is a witness: (∃y:◇ι ◇_y P(y)) → ¬□¬∃x P(x)',
    goal: '(ex y:<>base, <>_y P(y)) -> ~[]~ex x, P(x)',
    steps: [
      { rule: 'hyp', ctx: 'u:<>base, <>_u', f: 'P(u)' },
      { rule: 'exI', cites: [1], f: 'ex x, P(x)', t: 'u' },
      { rule: 'hyp', ctx: 'u:<>base, <>_u', f: '~ex x, P(x)' },
      { rule: 'impE', cites: [3, 2] },
      { rule: 'kDia', cites: [4], main: 'P(u)' },
      { rule: 'diaBot', cites: [5] },
      { rule: 'impI', cites: [6], f: '[]~ex x, P(x)' },
      { rule: 'hyp', ctx: '', f: 'ex y:<>base, <>_y P(y)' },
      { rule: 'exE', cites: [8, 7] },
      { rule: 'impI', cites: [9], f: 'ex y:<>base, <>_y P(y)' },
    ],
  },
  {
    name: 'Double negation: ¬¬p → p (RAA)',
    goal: '~~p -> p',
    steps: [
      { rule: 'hyp', ctx: '', f: '~~p' },
      { rule: 'hyp', ctx: '', f: '~p' },
      { rule: 'impE', cites: [1, 2] },
      { rule: 'raa', cites: [3], f: 'p' },
      { rule: 'impI', cites: [4], f: '~~p' },
    ],
  },
];

/** Builds an example's derivation by applying its steps. */
export function buildFExample(ex: FExample, sig: Signature = FLAT_SIG): FDerivation {
  const lines: FLine[] = [];
  const at: number[] = []; // step k (0-based) -> its last line
  ex.steps.forEach((s, k) => {
    const cites = (s.cites ?? []).map((c) => {
      if (c < 1 || c > k) throw new Error(`${ex.name}: step ${k + 1} cites step ${c}`);
      return at[c - 1];
    });
    const C: FCtx = s.ctx !== undefined ? parseCtx(s.ctx, sig) : cites.length ? lines[cites[0]].ctx : [];
    const params: Record<string, unknown> = {};
    if (s.ctx !== undefined) params.ctx = C;
    if (s.f !== undefined) params.f = parseFormula(s.f, sig, C);
    if (s.t !== undefined) params.t = parseTerm(s.t, sig, C);
    if (s.x !== undefined) params.x = s.x;
    if (s.ty !== undefined) params.ty = parseType(s.ty);
    if (s.motive !== undefined) params.motive = parseMotive(s.motive, 'h', sig, C);
    if (s.z !== undefined) params.z = s.z;
    if (s.main !== undefined) params.main = parseFormula(s.main, sig, C);
    if (s.boxx !== undefined) params.boxx = s.boxx.map((b) => parseFormula(b, sig, C));
    try {
      if (fRuleById(s.rule)) {
        const j = applyFRule(sig, cites.map((c) => lines[c]), s.rule, params);
        lines.push({ ...j, rule: s.rule, cites, params });
      } else lines.push(...runFMacro(sig, lines, s.rule, cites, params));
    } catch (e) {
      throw new Error(`${ex.name}: step ${k + 1} (${s.rule}): ${(e as Error).message}`);
    }
    at.push(lines.length - 1);
  });
  return { format: 'qml-flat-derivation', version: 1, signature: sig, lines };
}
