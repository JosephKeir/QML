import { readFileSync } from 'node:fs';
import { describe, expect, it } from 'vitest';
import { buildExample, emptyDerivation, EXAMPLES } from '../src/examples';
import { examplesLean } from '../src/export/examples';
import { exportChecks } from '../src/export/checks';
import { ExportError, exportLean } from '../src/export/lean';
import { applyLine, envOf } from '../src/check/check';
import { parseAt } from '../src/notation/parse';

describe('export to Lean', () => {
  it('exports every example', () => {
    for (const [k, ex] of EXAMPLES.entries()) {
      const text = exportLean(buildExample(ex), { name: `Ex${k}` });
      expect(text).toContain('def theorem_ : Proof σ Ctx.root []');
      expect(text.split('\n').every((l) => [...l].length <= 100), ex.name).toBe(true);
    }
  });

  it('the committed Lean file is up to date (run `npm run export-examples` if not)', () => {
    const committed = readFileSync(new URL('../../QML/QML_v14_WebExamples.lean', import.meta.url), 'utf8');
    expect(committed.replace(/\r\n/g, '\n')).toBe(examplesLean());
  });

  it('exports an open line as `result`, and refuses term lines and lines with problems', () => {
    const d = emptyDerivation();
    const j = applyLine(envOf(d), [], 'hyp', { tree: [0], focus: 0, hyps: [], fml: parseAt('p', 0) });
    d.lines.push({ ...j, rule: 'hyp', cites: [], params: { tree: [0], focus: 0, hyps: [], fml: parseAt('p', 0) } });
    const text = exportLean(d, { name: 'X' });
    expect(text).toContain('def a0 : HypAt σ c0 := ⟨[], c0.here, g0⟩');
    expect(text).toContain('def result : Proof σ c0 [a0]');
    expect(text).not.toContain('theorem_');
    const t = buildExample(EXAMPLES.find((x) => x.name.startsWith('First order: ∀x(P(x)'))!);
    const k = t.lines.findIndex((L) => 'term' in L);
    expect(k).toBeGreaterThanOrEqual(0);
    expect(() => exportLean(t, { name: 'X', line: k })).toThrow(ExportError);
    expect(() => exportLean(t, { name: 'X', line: k })).toThrow('is a term line');
    const e = buildExample(EXAMPLES[2]); // T: □p → p
    e.system.T = false;
    expect(() => exportLean(e, { name: 'X' })).toThrow('has problems');
    expect(() => exportLean(emptyDerivation(), { name: 'X' })).toThrow('no lines');
  });

  it('writes the system and the signature', () => {
    const text = exportLean(buildExample(EXAMPLES.find((x) => x.name.startsWith('5:'))!), { name: 'Five' });
    expect(text).toContain('scoped instance sys : ModalSys := { Five := true }');
    expect(text).toContain('| «p»');
    expect(text).toContain('.eucl (p := ');
  });
});

describe('export to Lean, stage 4b (plan §11.6 step 5)', () => {
  const check = (prefix: string) => exportChecks().find((c) => c.name.startsWith(prefix))!.d;
  it('≡\'s rules call Lean\'s derived proofs, cast along ≡ with fuel', () => {
    const text = exportLean(check('stage 4b: ∀y z:□ι'), { name: 'Eq' });
    for (const s of ['Proof.Raw.eqH_refl', 'Proof.Raw.eqH_trans', 'Proof.Raw.leibniz (φ := p',
      '(WFF.eqH_size t', 'set_option linter.unusedSimpArgs false']) expect(text).toContain(s);
  });
  it('a law: the rows in force in the instance, the law step in a def of its own, then cast', () => {
    const text = exportLean(check('stage 4b: naming'), { name: 'Naming' });
    expect(text).toContain('scoped instance sys : ModalSys where\n  onto := fun\n    | .dia, .edge => true\n' +
      '    | _, _ => false');
    expect(text).toMatch(/def law1 :=\n {2}\(Proof\.Raw\.law/);
    expect(text).toContain('(by simp only [WFF.ontoDia, WFF.eqH_size, Term.eta_size]; rfl)');
    expect(text.split('\n').every((l) => [...l].length <= 100)).toBe(true);
  });
  it('a composite arrow names its middle position', () => {
    expect(exportLean(check('stage 4b: strong surjective 4 along'), { name: 'C4' })).toContain('.trans (q := [0])');
  });
});
