/** Stage 2's core (plan §9.8 step 2): terms, variables, well-formedness, substitution, notation. */
import { describe, expect, it } from 'vitest';
import { applyLine, checkDerivation } from '../src/check/check';
import type { Env } from '../src/core/env';
import type { Derivation, Judgement, TermJudgement } from '../src/core/line';
import { fromJSON, toJSON } from '../src/core/serialize';
import { badSymbolName } from '../src/core/signature';
import { absVar, fvar, freeVars, instVar, type Term, type WFF } from '../src/core/syntax';
import { kSystem } from '../src/core/system';
import { badVarName } from '../src/core/vars';
import { wfProblem, wfTermProblem } from '../src/core/wf';
import { buildExample, EXAMPLES } from '../src/examples';
import { parseAt, parseTerm } from '../src/notation/parse';
import { printHtml, printTerm, printText } from '../src/notation/print';

const sig = {
  funcs: [{ name: 'c', arity: 0 }, { name: 'd', arity: 0 }, { name: 'f', arity: 1 }],
  rels: [{ name: 'p', arity: 0 }, { name: 'P', arity: 1 }, { name: 'Q', arity: 1 }, { name: 'S', arity: 2 }],
};
const reg = { 0: null, 1: 0, 2: 0 };
const vars = { x: { node: 0, ty: { k: 'base' as const } }, y: { node: 0, ty: { k: 'base' as const } },
  z: { node: 1, ty: { k: 'base' as const } } };
const env = (sys = {}): Env => ({ sig, sys: { ...kSystem(), ...sys }, reg, vars });
const F = (s: string, at = 0): WFF => parseAt(s, at, sig);
const show = (s: string, at = 0) => printText(F(s, at), at);
const J = (tree: number[], focus: number, vs: string[], hyps: [number, string][], concl: string): Judgement =>
  ({ tree, focus, vars: vs, hyps: hyps.map(([node, s]) => ({ node, f: F(s, node) })), concl: F(concl, focus) });

describe('notation', () => {
  it('prints bound variables x₁, x₂, … by nesting depth, siblings reusing numbers', () => {
    expect(show('all x. P(x) -> Q(x)')).toBe('∀x₁, P(x₁) → Q(x₁)');
    expect(show('all x P(x) -> Q(c)')).toBe('(∀x₁, P(x₁)) → Q(c)');
    expect(show('∀u ∃v S(u, v)')).toBe('∀x₁, ∃x₂, S(x₁, x₂)');
    expect(show('∀u P(u) & ∀v Q(v)')).toBe('(∀x₁, P(x₁)) ∧ ∀x₁, Q(x₁)');
    expect(show('~(f(c) = y)')).toBe('¬(f(c) = y)');
    expect(show('x = y & p')).toBe('x = y ∧ p');
  });
  it('reads formulas up to the names of bound variables', () => {
    expect(F('all x P(x)')).toEqual(F('all y P(y)'));
    expect(F('all x_1 P(x_1)')).toEqual(F('∀x₁ P(x₁)'));
    expect(F('all x S(x, y)')).not.toEqual(F('all y S(y, y)'));
  });
  it('tells constants, free variables and bound variables apart', () => {
    const f = F('ex x S(x, c) & P(y)');
    expect(f).toEqual({ k: 'and', a: { k: 'ex', ty: { k: 'base' }, b: { k: 'atom', r: 'S', args: [
      { k: 'var', v: { root: { bnd: 0 }, steps: [] } }, { k: 'func', f: 'c', args: [] }] } },
    b: { k: 'atom', r: 'P', args: [fvar('y')] } });
    expect([...freeVars(f)]).toEqual(['y']);
  });
  it('colours free and bound variables in HTML', () => {
    const h = printHtml(F('all u S(u, y)'), 0);
    expect(h).toContain('<span class="fv">y</span>');
    expect(h).toContain('<span class="bv">x<sub>1</sub></span>');
  });
  it('reads terms on their own, functions composed', () => {
    const t = parseTerm('f(f(c))', sig);
    expect(printTerm(t, { abbrev: true, html: false })).toBe('f(f(c))');
    expect(parseTerm('y', sig)).toEqual(fvar('y'));
  });
});

describe('substitution', () => {
  const body = (s: string): WFF => {
    const f = F(s);
    if (f.k !== 'all' && f.k !== 'ex') throw new Error('not a quantifier');
    return f.b;
  };
  it('opens a quantifier at a term, the inner quantifiers renumbered', () => {
    const t: Term = { k: 'func', f: 'c', args: [] };
    expect(printText(instVar(body('∀u ∀v S(u, v)'), t), 0)).toBe('∀x₁, S(c, x₁)');
    expect(printText(instVar(body('∃u (P(u) ∧ ∀v S(v, u))'), fvar('y')), 0)).toBe('P(y) ∧ ∀x₁, S(x₁, y)');
  });
  it('closing a fresh variable undoes opening', () => {
    const b = body('∀u (P(u) → ∃v S(u, v))');
    expect(absVar(instVar(b, fvar('w')), 'w')).toEqual(b);
  });
});

describe('well-formedness with variables', () => {
  const T = [0, 1, 2];
  const wf = (s: string, at: number, vs: string[], sys = {}) => wfProblem(env(sys), F(s, at), { tree: T, vars: vs }, at);
  it('a free variable is in the context and read at its own node', () => {
    expect(wf('P(x)', 0, ['x'])).toBe('');
    expect(wf('P(x)', 0, [])).toMatch('not in the line\'s context');
    expect(wf('P(w)', 0, ['w'])).toMatch('not a declared variable');
    expect(wf('P(z)', 0, ['z'])).toMatch('lives at node 1, but is read at node 0');
    expect(wf('@1 P(z)', 0, ['z'])).toBe('');
  });
  it('a bound variable is read at its quantifier\'s node: □∀x P(x), not ∀x □P(x)', () => {
    expect(wf('[] all u P(u)', 0, [])).toBe('');
    expect(wf('all u [] P(u)', 0, [])).toMatch('bound at node 0 is read at the new branch');
    expect(wf('all u @0 P(u)', 0, [], { T: true })).toBe('');
  });
  it('symbols with their arities', () => {
    expect(wf('P(c, c)', 0, [])).toMatch('P takes 1 argument');
    expect(wf('P(f(c, c))', 0, [])).toMatch('f takes 1 argument');
    expect(wf('P(g(c))', 0, [])).toMatch('g is not a function symbol');
    expect(wfTermProblem(env(), parseTerm('f(x)', sig), { tree: T, vars: ['x'] }, 0)).toBe('');
    expect(wfTermProblem(env(), parseTerm('f(z)', sig), { tree: T, vars: ['z'] }, 0)).toMatch('read at node 0');
  });
  it('names: variables lower case, not bound-style, not symbols, one node each', () => {
    expect(badVarName(sig, vars, 'w', 2)).toBe('');
    expect(badVarName(sig, vars, 'x_1', 0)).toMatch('kept for bound variables');
    expect(badVarName(sig, vars, 'f', 0)).toMatch('symbol of the signature');
    expect(badVarName(sig, vars, 'z', 0)).toMatch('already a variable at node 1');
    expect(badVarName(sig, vars, 'z', 1)).toBe('');
    expect(badSymbolName(sig, 'R', ['x'])).toBe('');
    expect(badSymbolName(sig, 'w', ['w'])).toMatch('already a variable');
    expect(badSymbolName(sig, 'x')).toMatch('kept for bound variables');
    expect(badSymbolName(sig, 'all')).toMatch('reserved');
  });
});

describe('rules carry variables', () => {
  const ap = (prem: Judgement[], rule: string, params: Record<string, unknown> = {}, terms: TermJudgement[] = []) =>
    applyLine(env(), [...prem, ...terms], rule, params);
  it('start lines and W declare variables; W keeps them', () => {
    const a = ap([], 'hyp', { tree: [0], focus: 0, vars: ['x'], hyps: [], fml: F('P(x)') }) as Judgement;
    expect(a.vars).toEqual(['x']);
    expect(() => ap([], 'hyp', { tree: [0], focus: 0, vars: [], hyps: [], fml: F('P(x)') }))
      .toThrow('not in the line\'s context');
    const w = ap([a], 'W', { tree: [0], vars: ['x', 'y'], hyps: a.hyps }) as Judgement;
    expect(w.vars).toEqual(['x', 'y']);
    expect(() => ap([a], 'W', { tree: [0], vars: ['y'], hyps: a.hyps })).toThrow('keeps every variable');
  });
  it('rules with two premises need the same variables', () => {
    const a = J([0], 0, ['x'], [], 'p -> p'), b = J([0], 0, [], [], 'p');
    expect(() => ap([a, b], 'impE')).toThrow('same tree, variables, openings and hypotheses');
  });
  it('νI and D do not close a node with a variable on it', () => {
    const L = J([0, 1], 0, ['z'], [], 'p');
    expect(() => ap([L], 'nuI', { leaf: 1 })).toThrow('the variable z lives at 1');
    expect(() => applyLine(env({ D: true }), [L], 'D', { leaf: 1 })).toThrow('the variable z lives at 1');
    expect((ap([J([0, 1], 0, [], [], 'p')], 'nuI', { leaf: 1 }) as Judgement).concl.k).toBe('nu');
  });
  it('W for term lines: a larger view, the term unchanged', () => {
    const t: TermJudgement = { tree: [0], focus: 0, vars: ['x'], term: parseTerm('f(x)', sig), ty: { k: 'base' } };
    const w = ap([], 'Wt', { tree: [0, 1], vars: ['x', 'z'] }, [t]) as TermJudgement;
    expect([w.tree, w.vars, w.term]).toEqual([[0, 1], ['x', 'z'], t.term]);
    expect(() => ap([], 'Wt', { tree: [0], vars: [] }, [t])).toThrow('keeps every variable');
    expect(() => ap([t as unknown as Judgement], 'W', { tree: [0], hyps: [] })).toThrow('is a term line');
  });
});

describe('files', () => {
  it('a version-1 file (stage 1) loads, upgraded, and checks', () => {
    const d = buildExample(EXAMPLES[0]);
    const old = JSON.parse(toJSON(d));
    old.version = 1;
    delete old.variables;
    for (const L of old.lines) delete L.vars;
    const back: Derivation = fromJSON(JSON.stringify(old));
    expect(back.version).toBe(2);
    expect(back.variables).toEqual({});
    expect(back.lines.every((L) => Array.isArray(L.vars) && !L.vars.length)).toBe(true);
    expect(checkDerivation(back).every((r) => !r.errors.length)).toBe(true);
  });
  it('term lines and variables survive a save and load', () => {
    const d: Derivation = { ...buildExample(EXAMPLES[0]), signature: sig, variables: { ...vars }, lines: [] };
    const t = { tree: [0], focus: 0, vars: ['x'], term: parseTerm('f(x)', sig), ty: { k: 'base' as const } };
    d.lines.push({ ...t, rule: 'Wt', cites: [], params: {} });
    const back = fromJSON(toJSON(d));
    expect(back.lines[0]).toEqual(d.lines[0]);
    expect(back.variables).toEqual(vars);
    // The line is checked (its rule cites nothing, so it is caught), not trusted.
    expect(checkDerivation(back)[0].errors.join()).toMatch('cites 1 term line');
  });
});
