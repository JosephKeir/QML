/** Flat K mode in the composer (plan §13.3 step 4): lines built as the page builds them. */
import { describe, expect, it } from 'vitest';
import { checkFDerivation } from '../src/flat/check';
import { deleteLinesF, fromFlatJSON, toDeleteF, toFlatJSON } from '../src/flat/edit';
import { FLAT_SIG } from '../src/flat/examples';
import { emptyFlat, type FDerivation, type FLine } from '../src/flat/line';
import { printFText } from '../src/flat/print';
import { composeFlat, flatPaletteProblem } from '../src/ui/flat';

const page = (): FDerivation => emptyFlat(FLAT_SIG);
/** Adds lines as the page does (cites 1-based, in click order). */
function add(d: FDerivation, rule: string, cites: number[], ch: Record<string, string> = {}): FLine {
  const lines = composeFlat(d, rule, cites.map((c) => c - 1), ch);
  d.lines.push(...lines);
  return lines[lines.length - 1];
}
const ok = (d: FDerivation) => checkFDerivation(d).every((r) => !r.errors.length);

describe('the flat composer', () => {
  it('builds the converse Barcan formula from a typed context', () => {
    const d = page();
    add(d, 'hyp', [], { ctxAdd: 'u: []base, []', fml: 'all x, P(x)' });
    const e = add(d, 'allE', [1], { term: 'u' });
    expect(printFText(e.concl)).toBe('P(u_□)');
    expect(flatPaletteProblem('kBox', [e])).toBe('');
    expect(flatPaletteProblem('kDia', [e])).toMatch(/inside ◇_x/);
    add(d, 'kBox', [2]);
    add(d, 'allI', [3]);
    const l = add(d, 'impI', [4]); // discharging the one hypothesis, chosen by default
    expect(printFText(l.concl, false)).toBe('(□∀x₁, P(x₁)) → ∀x₁:□ι, □P(x₁)');
    expect([l.ctx, l.hyps]).toEqual([[], []]);
    expect(ok(d)).toBe(true);
  });
  it('K◇ with a chosen ψ, and =E from a typed target', () => {
    const d = page();
    add(d, 'hyp', [], { ctxAdd: 'o: <>base, <>_o', fml: 'P(o)' });
    add(d, 'hyp', [], { ctxFrom: 'L0', fml: 'Q(o)' });
    add(d, 'andI', [1, 2]);
    const k = add(d, 'kDia', [3], { main: 'h1' });
    expect(k.hyps.map((h) => printFText(h))).toEqual(['◇_o Q(o_◇)', '□_o P(o_◇)']);
    const t = add(d, 'kDia', [3], { main: 'top' });
    expect(t.hyps.map((h) => printFText(h))).toEqual(['◇_o ⊤', '□_o P(o_◇)', '□_o Q(o_◇)']);
    add(d, 'hyp', [], { ctxAdd: 'a: base, b: base', fml: 'a = b' });
    add(d, 'hyp', [], { ctxFrom: 'L5', fml: 'R(a, a) & P(a)' });
    const q = add(d, 'eqE', [6, 7], { fml: 'R(a, b) & P(b)' });
    expect(printFText(q.concl)).toBe('R(a, b) ∧ P(b)');
    expect(() => add(d, 'eqE', [6, 7], { fml: 'R(b, b) & Q(b)' })).toThrow(/replaced/);
    expect(ok(d)).toBe(true);
  });
  it('RAA, deleting, and saving', () => {
    const d = page();
    add(d, 'hyp', [], { fml: '~~p' });
    add(d, 'hyp', [], { fml: '~p' });
    add(d, 'impE', [1, 2]);
    const r = add(d, 'raa', [3], { dis: 'h1' }); // ¬p, the second hypothesis: φ = p
    expect(printFText(r.concl)).toBe('p');
    expect(r.macro?.rule).toBe('raa');
    add(d, 'impI', [d.lines.length], { dis: 'h0' });
    expect(ok(d)).toBe(true);
    const back = fromFlatJSON(toFlatJSON(d));
    expect(back).toEqual(d);
    const gone = toDeleteF(d.lines, 2);
    expect(gone).toEqual([2, 3, 4, 5, 6, 7]);
    expect(deleteLinesF(d, gone).lines.length).toBe(2);
  });
  it('palette checks', () => {
    const d = page();
    add(d, 'hyp', [], { ctxAdd: 'u: base', fml: 'P(u)' });
    expect(flatPaletteProblem('allI', [d.lines[0]])).toBe('');
    expect(() => add(d, 'allI', [1])).toThrow(/eigenvariable/);
    expect(flatPaletteProblem('pairE', [d.lines[0]])).toMatch(/two variables/);
    expect(flatPaletteProblem('hyp', [d.lines[0]])).toMatch(/cite nothing/);
  });
});
