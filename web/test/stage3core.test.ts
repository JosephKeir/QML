/** Stage 3's core (plan §10.8 step 2): types, addresses, terms, substitution, notation. */
import { describe, expect, it } from 'vitest';
import type { Env } from '../src/core/env';
import { closeAt, fvar, instVar, openAt, type Ty, type WFF } from '../src/core/syntax';
import { kSystem } from '../src/core/system';
import { arrows } from '../src/core/tree';
import { badVarName } from '../src/core/vars';
import { termType, wfProblem, wfTermProblem } from '../src/core/wf';
import { parseAt, parseTerm, parseTy } from '../src/notation/parse';
import { printHtml, printText, printTy, printTerm } from '../src/notation/print';

const sig = {
  funcs: [{ name: 'c', arity: 0 }, { name: 'd', arity: 0 }, { name: 'f', arity: 1 }],
  rels: [{ name: 'P', arity: 1 }, { name: 'Q', arity: 1 }],
};
const BOXI: Ty = { k: 'nu', b: { k: 'at', w: { bnd: 0 }, a: { k: 'base' } } };
const reg = { 0: null, 1: 0, 2: 1 };
const vars = {
  y: { node: 0, ty: BOXI },
  p: { node: 0, ty: { k: 'prod' as const, a: { k: 'base' as const }, b: { k: 'base' as const } } },
  a: { node: 0, ty: { k: 'at' as const, w: { free: 1 }, a: { k: 'base' as const } } },
  b: { node: 1, ty: { k: 'base' as const } },
};
const env = (sys = {}): Env => ({ sig, sys: { ...kSystem(), ...sys }, reg, vars });
const F = (s: string, at = 0): WFF => parseAt(s, at, sig);
const show = (s: string, at = 0, abbrev = true) => printText(F(s, at), at, abbrev);
const ty = (s: string, abbrev = true) => printTy(parseTy(s), { abbrev, html: false });
const T = (s: string) => parseTerm(s, sig);
const term = (s: string, abbrev = true) => printTerm(T(s), { abbrev, html: false });
const ALL = ['y', 'p', 'a', 'b'];

describe('stage 3 notation', () => {
  it('types: ι, 𝟙, ×, □A for ν.@▢0 A, @t A', () => {
    expect(parseTy('[]base')).toEqual(BOXI);
    expect(ty('[]base')).toBe('□ι');
    expect(ty('[]base', false)).toBe('ν.@▢0 ι');
    expect(ty('base * 1 * []base')).toBe('ι × 𝟙 × □ι');
    expect(ty('(base * base) * base')).toBe('(ι × ι) × ι');
    expect(ty('@1 [][]base')).toBe('@1 □□ι');
    expect(ty('nu. @#0 (base * base)')).toBe('□(ι × ι)');
  });
  it('typed quantifiers, and addresses by route', () => {
    expect(show('all y:[]base []P(y_#0)')).toBe('∀x₁:□ι, □P(x₁_{▢0})');
    expect(show('all y:[]base []P(y_#0)', 0, false)).toBe('∀x₁:ν.@▢0 ι, ν_0 @▢0 P(x₁[▢0]@▢0)');
    expect(F('all u:(base * base) P(u.1)')).toEqual(F('all v:(ι×ι). P(v.1)'));
    expect(show('all u:(base * base) P(u.1)')).toBe('∀x₁:(ι × ι), P(x₁.1)');
    expect(show('all a:@1 base @1 P(a@1)')).toBe('∀x₁:@1 ι, @1 P(x₁@1)');
    expect(show('@1 P(y_1)')).toBe('@1 P(y_1)');
    expect(F('P(y_1)', 1)).toEqual(F('P(y[1]@1)', 1));
    expect(show('@1 @2 P(z_{1,2})')).toBe('@1 @2 P(z_{1,2})');
    expect(printHtml(F('@1 P(y_1)'), 0)).toContain('y</span><sub>1</sub>');
  });
  it('terms: (), pairs, @t u, ν. u, and □u for ν. @▢0 u', () => {
    expect(term('[]c')).toBe('□c');
    expect(term('[]c', false)).toBe('ν. @▢0 c');
    expect(term('<c, f(d)>')).toBe('⟨c, f(d)⟩');
    expect(term('()')).toBe('()');
    expect(term('@1 c')).toBe('@1 c');
    expect(() => T('c_1')).toThrow('c is a constant');
    expect(badVarName(sig, {}, 'base', 0)).toMatch('reserved');
  });
});

describe('stage 3 well-formedness', () => {
  it('reads an address where it lives', () => {
    const t = [0, 1];
    expect(wfProblem(env(), F('all y:[]base []P(y_#0)'), { tree: [0], vars: [] }, 0)).toBe('');
    expect(wfProblem(env(), F('all y:[]base P(y)'), { tree: [0], vars: [] }, 0)).toMatch('must be of type ι, not □ι');
    expect(wfProblem(env(), F('all y:[]base []P(y)'), { tree: [0], vars: [] }, 0)).toMatch('a variable bound at node 0 is read');
    expect(wfProblem(env(), F('P(y_1)', 1), { tree: t, vars: ALL }, 1)).toBe('');
    expect(wfProblem(env(), F('@1 P(y_1)'), { tree: t, vars: ALL }, 0)).toBe('');
    expect(wfProblem(env(), F('P(y_1)'), { tree: t, vars: ALL }, 0)).toMatch('the address y_1 lives at node 1, but is read at node 0');
    expect(wfProblem(env(), F('P(p.2) & P(a@1)'), { tree: t, vars: ALL }, 0)).toMatch('lives at node 1');
    expect(wfProblem(env(), F('P(p.2) & @1 P(a@1)'), { tree: t, vars: ALL }, 0)).toBe('');
    expect(() => F('P(p.3)')).toThrow('a pair has the components .1 and .2');
    expect(wfProblem(env(), F('@1 P(y_2)', 0), { tree: [0, 1, 2], vars: ALL }, 0)).toMatch('needs an arrow 0 → 2');
  });
  it('types need their arrows; a variable\'s type is checked at its node', () => {
    expect(wfProblem(env(), F('all u:@1 base T', 0), { tree: [0, 1], vars: [] }, 0)).toBe('');
    expect(wfProblem(env(), F('all u:@2 base T', 0), { tree: [0, 1, 2], vars: [] }, 0)).toMatch('needs an arrow 0 → 2');
    expect(wfProblem(env({ Four: true }), F('all u:@2 base T', 0), { tree: [0, 1, 2], vars: [] }, 0)).toBe('');
    expect(wfProblem(env(), F('T'), { tree: [0], vars: ['a'] }, 0)).toMatch('a\'s type @1 ι at node 0');
  });
  it('terms are typed by their introductions', () => {
    const tt = (s: string, nodes = [0, 1], at = 0) => printTy(termType(env(), T(s), { tree: nodes, vars: ALL }, at), { abbrev: true, html: false });
    expect(tt('[]c')).toBe('□ι');
    expect(tt('<c, f(d)>')).toBe('ι × ι');
    expect(tt('@1 c')).toBe('@1 ι');
    expect(tt('@1 b')).toBe('@1 ι');
    expect(tt('y')).toBe('□ι');
    expect(tt('[](y_#0)')).toBe('□ι'); // y η-expanded: its value at the term's own branch
    expect(wfTermProblem(env(), T('@2 c'), { tree: [0, 1, 2], vars: ALL }, 0)).toMatch('needs an arrow 0 → 2');
    expect(wfTermProblem(env(), T('[]b'), { tree: [0, 1], vars: ALL }, 0)).toMatch('b lives at node 1');
  });
  it('a frozen node starts no converse (B) or Euclidean (5) arrow', () => {
    const r = { 0: null, 1: 0 };
    expect(arrows([0, 1], r, { ...kSystem(), B: true }).has('1,0')).toBe(true);
    expect(arrows([0, 1], r, { ...kSystem(), B: true }, new Set([1])).has('1,0')).toBe(false);
  });
});

describe('stage 3 substitution', () => {
  it('reads addresses through the term put for the variable', () => {
    const f = F('all y:[]base []P(y_#0)');
    if (f.k !== 'all') throw new Error();
    expect(printText(instVar(f.b, T('[]c')), 0)).toBe('□P(c)');
    expect(printText(instVar(f.b, fvar('z')), 0)).toBe('□P(z_{▢0})');
    expect(printText(instVar(f.b, T('[]f(d)')), 0)).toBe('□P(f(d))');
    const g = F('all u:(base * base). P(u.1) & Q(u.2)');
    if (g.k !== 'all') throw new Error();
    expect(printText(instVar(g.b, T('<c, d>')), 0)).toBe('P(c) ∧ Q(d)');
    const h = F('all u:@1 base @1 P(u@1)');
    if (h.k !== 'all') throw new Error();
    expect(printText(instVar(h.b, T('@1 c')), 0)).toBe('@1 P(c)');
  });
  it('opening and closing nodes reach types and addresses', () => {
    const f = F('all u:@1 base @1 P(u@1) & P(y_1) ', 0);
    expect(openAt(closeAt(f, 1), 1)).toEqual(f);
    expect(JSON.stringify(closeAt(f, 1))).not.toContain('"free":1');
  });
});
