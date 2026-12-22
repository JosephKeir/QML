import { readFileSync } from 'node:fs';
import { describe, expect, it } from 'vitest';
import type { Signature } from '../src/core/signature';
import { checkFDerivation, runFMacro } from '../src/flat/check';
import { boxIn, mapOf, type FCtx } from '../src/flat/ctx';
import type { FDerivation, FJudgement, FLine } from '../src/flat/line';
import { parseFormula, parseTerm, parseType } from '../src/flat/parse';
import { printFText } from '../src/flat/print';
import { applyFRule } from '../src/flat/rules';
import { instantiate } from '../src/flat/subst';
import { buildFExample, FLAT_EXAMPLES, FLAT_SIG } from '../src/flat/examples';
import { exportFlatLean, flatExamplesLean } from '../src/flat/export';
import { tBox, tDia, IOTA, tProd, type FWFF } from '../src/flat/syntax';

const sig: Signature = { funcs: [{ name: 'c', arity: 0 }, { name: 'f', arity: 1 }],
  rels: [{ name: 'P', arity: 1 }, { name: 'Q', arity: 0 }, { name: 'R', arity: 2 }] };

const pf = (s: string, C: FCtx = []) => parseFormula(s, sig, C);
const show = (s: string, C: FCtx = [], marks = true) => printFText(pf(s, C), marks);

describe('flat notation', () => {
  it('parses and prints connectives and quantifiers', () => {
    expect(show('Q -> Q & Q | ~Q')).toBe('Q → Q ∧ Q ∨ ¬Q');
    expect(show('all y, P(y) -> ex z:[]base, []P(z)')).toBe('∀x₁, P(x₁) → ∃x₂:□ι, □P(x₂_□)');
    expect(show('[]_y P(y)', [{ k: 'var', x: 'y', ty: tDia(IOTA) }])).toBe('□_y P(y_◇)');
    expect(show('<>_y P(y)', [{ k: 'var', x: 'y', ty: tDia(IOTA) }], false)).toBe('◇_y P(y)');
  });
  it('reads the marks off the operators', () => {
    const C: FCtx = [{ k: 'var', x: 'n', ty: tBox(tProd(IOTA, tBox(IOTA))) }];
    expect(show('[](P(n.1) & [] P(n.2))', C)).toBe('□(P(n_□.1) ∧ □P(n_□.2_□))');
    expect(show('[](P(n.1) & [] P(n.2))', C, false)).toBe('□(P(n.1) ∧ □P(n.2))');
    expect(show('[](P(n_[].1))', C)).toBe('□P(n_□.1)');
    expect(() => pf('P(n.1)', C)).toThrow(/not visible/);
    expect(() => pf('[](P(n_[]_[].1))', C)).toThrow(/not visible/);
  });
  it('reads a view’s context', () => {
    const C: FCtx = [{ k: 'var', x: 'n', ty: tBox(IOTA) }, { k: 'var', x: 'a', ty: IOTA }, { k: 'box' }];
    expect(mapOf(C).map((e) => e.path.root)).toEqual([{ free: 'n' }]);
    expect(show('P(n)', C)).toBe('P(n_□)');
    expect(() => pf('P(a)', C)).toThrow(/not visible/);
    expect(boxIn(mapOf(C))).toEqual([]);
  });
  it('parses types and terms', () => {
    expect(parseType('[]base * <>1')).toEqual(tProd(tBox(IOTA), tDia({ k: 'unit' })));
    const C: FCtx = [{ k: 'var', x: 'o', ty: tDia(IOTA) }];
    expect(parseTerm('<>_o o', sig, C)).toEqual({ k: 'diatm', x: { root: { free: 'o' }, steps: [] },
      b: { k: 'var', v: { root: { free: 'o' }, steps: ['dia'] } } });
    expect(parseTerm('f(c)', sig, [])).toEqual({ k: 'func', f: 'f', args: [{ k: 'func', f: 'c', args: [] }] });
  });
  it('instantiates through modal steps', () => {
    const C: FCtx = [{ k: 'var', x: 'o', ty: tDia(IOTA) }];
    const f = pf('all y:<>base, <>_y P(y)');
    const t = parseTerm('<>_o o', sig, C);
    expect(printFText(instantiate((f as { b: FWFF }).b, t))).toBe('◇_o P(o_◇)');
    const g = pf('all y:[]base, []P(y)');
    expect(printFText(instantiate((g as { b: FWFF }).b, parseTerm('[]c', sig, [])))).toBe('□P(c)');
  });
});

/** Lines built through the rules. */
class D {
  lines: FLine[] = [];
  add(rule: string, cites: number[], params: Record<string, unknown> = {}): number {
    const j: FJudgement = applyFRule(sig, cites.map((c) => this.lines[c]), rule, params);
    this.lines.push({ ...j, rule, cites, params });
    return this.lines.length - 1;
  }
  macro(rule: string, cites: number[], params: Record<string, unknown>): number {
    this.lines.push(...runFMacro(sig, this.lines, rule, cites, params));
    return this.lines.length - 1;
  }
  get last() { return this.lines[this.lines.length - 1]; }
  deriv(): FDerivation { return { format: 'qml-flat-derivation', version: 1, signature: sig, lines: this.lines }; }
}

describe('flat rules', () => {
  it('K□: □(Q ∧ Q) → □Q', () => {
    const d = new D(), B: FCtx = [{ k: 'box' }];
    const h = d.add('hyp', [], { ctx: B, f: pf('Q & Q', B) });
    const a = d.add('andE1', [h]);
    const k = d.add('kBox', [a]);
    d.add('impI', [k], { f: pf('[](Q & Q)') });
    expect(printFText(d.last.concl)).toBe('□(Q ∧ Q) → □Q');
    expect(d.last.hyps).toEqual([]);
    expect(checkFDerivation(d.deriv()).every((r) => !r.errors.length)).toBe(true);
  });
  it('the converse Barcan formula, □∀y P y → ∀y:□ι □P(y□)', () => {
    const d = new D();
    const C1: FCtx = [{ k: 'var', x: 'u', ty: tBox(IOTA) }, { k: 'box' }];
    const h = d.add('hyp', [], { ctx: C1, f: pf('all y, P(y)', C1) });
    const e = d.add('allE', [h], { t: parseTerm('u', sig, C1) });
    expect(printFText(d.lines[e].concl)).toBe('P(u_□)');
    const k = d.add('kBox', [e]);
    const a = d.add('allI', [k]);
    expect(d.lines[a].hyps.length).toBe(1);
    d.add('impI', [a], { f: pf('[]all y, P(y)') });
    expect(printFText(d.last.concl)).toBe('(□∀x₁, P(x₁)) → ∀x₁:□ι, □P(x₁_□)');
    expect(printFText(d.last.concl, false)).toBe('(□∀x₁, P(x₁)) → ∀x₁:□ι, □P(x₁)');
    expect(checkFDerivation(d.deriv()).every((r) => !r.errors.length)).toBe(true);
  });
  it('K◇ with □ and □_x hypotheses', () => {
    const d = new D();
    const X: FCtx = [{ k: 'var', x: 'o', ty: tDia(IOTA) }];
    const I: FCtx = [...X, { k: 'dia', x: { root: { free: 'o' }, steps: [] } }];
    const a = d.add('hyp', [], { ctx: I, f: pf('P(o)', I) });
    const b = d.add('hyp', [], { ctx: I, f: pf('Q', I) });
    const c = d.add('andI', [a, b]);
    d.add('kDia', [c], { main: pf('T', I) });
    expect(d.last.hyps.map((h) => printFText(h))).toEqual(['◇_o ⊤', '□_o P(o_◇)', '□Q']);
    expect(printFText(d.last.concl)).toBe('◇_o (P(o_◇) ∧ Q)');
    d.add('kDia', [c], { main: pf('Q', I), boxx: [] });
    expect(d.last.hyps.map((h) => printFText(h))).toEqual(['◇_o Q', '□_o P(o_◇)']);
  });
  it('∃E and RAA', () => {
    const d = new D();
    const C: FCtx = [{ k: 'var', x: 'u', ty: IOTA }];
    const e = d.add('hyp', [], { ctx: [], f: pf('ex y, P(y)') });
    const h = d.add('hyp', [], { ctx: C, f: pf('P(u)', C) });
    const o = d.add('orI1', [h], { f: pf('Q', C) });
    const i = d.add('exI', [o], { f: pf('ex y, P(y) | Q', C), t: parseTerm('u', sig, C) });
    const w = d.add('Wv', [e], { x: 'u', ty: IOTA });
    expect(() => d.add('exE', [w, i])).toThrow(/context/);
    d.lines.pop();
    d.add('exE', [e, i]);
    expect(printFText(d.last.concl)).toBe('∃x₁, P(x₁) ∨ Q');
    // RAA: ¬¬Q ⊢ Q
    const nq = d.add('hyp', [], { ctx: [], f: pf('~~Q') });
    const q = d.add('hyp', [], { ctx: [], f: pf('~Q') });
    const bot = d.add('impE', [nq, q]);
    d.macro('raa', [bot], { f: pf('Q') });
    expect(printFText(d.last.concl)).toBe('Q');
    expect(d.last.hyps.map((x) => printFText(x))).toEqual(['¬¬Q']);
    expect(checkFDerivation(d.deriv()).every((r) => !r.errors.length)).toBe(true);
  });
  it('pair elimination and =E', () => {
    const d = new D();
    const C: FCtx = [{ k: 'var', x: 'a', ty: IOTA }, { k: 'var', x: 'b', ty: IOTA }];
    const q = d.add('hyp', [], { ctx: C, f: pf('a = b', C) });
    const p = d.add('hyp', [], { ctx: C, f: pf('R(a, a)', C) });
    const m = parseFormula('R(a, z)', sig, [...C, { k: 'var', x: 'z', ty: IOTA }]);
    void m;
    const r = d.add('eqE', [q, p], { motive: { k: 'atom', r: 'R', args: [
      { k: 'var', v: { root: { free: 'a' }, steps: [] } }, { k: 'var', v: { root: { bnd: 0 }, steps: [] } }] } });
    expect(printFText(d.lines[r].concl)).toBe('R(a, b)');
    d.add('pairE', [r], { z: 'p' });
    expect(printFText(d.last.concl)).toBe('R(p.1, p.2)');
    expect(d.last.hyps.map((x) => printFText(x))).toEqual(['p.1 = p.2', 'R(p.1, p.1)']);
    expect(checkFDerivation(d.deriv()).every((r) => !r.errors.length)).toBe(true);
  });
});

describe('flat examples', () => {
  it('build, check, and prove their goals', () => {
    for (const ex of FLAT_EXAMPLES) {
      const d = buildFExample(ex);
      const rep = checkFDerivation(d);
      expect(rep.every((r) => !r.errors.length), ex.name).toBe(true);
      const last = d.lines[d.lines.length - 1];
      expect(last.ctx, ex.name).toEqual([]);
      expect(last.hyps, ex.name).toEqual([]);
      expect(last.concl, ex.name).toEqual(parseFormula(ex.goal, FLAT_SIG, []));
    }
  });
  it('export', () => {
    for (const ex of FLAT_EXAMPLES) expect(exportFlatLean(buildFExample(ex))).toContain('theorem_');
  });
  it('the committed Lean file is up to date (run `npm run export-examples` if not)', () => {
    const committed = readFileSync(new URL('../../QML/QML_v14_FlatExamples.lean', import.meta.url), 'utf8');
    expect(committed.replace(/\r\n/g, '\n')).toBe(
      flatExamplesLean(FLAT_EXAMPLES.map((ex) => ({ name: ex.name, d: buildFExample(ex) }))));
  });
});
