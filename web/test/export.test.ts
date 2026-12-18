import { readFileSync } from 'node:fs';
import { describe, expect, it } from 'vitest';
import { buildExample, emptyDerivation, EXAMPLES } from '../src/examples';
import { examplesLean } from '../src/export/examples';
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

  it('refuses what is not a theorem, or has problems', () => {
    const d = emptyDerivation();
    const j = applyLine(envOf(d), [], 'hyp', { tree: [0], focus: 0, hyps: [], fml: parseAt('p', 0) });
    d.lines.push({ ...j, rule: 'hyp', cites: [], params: { tree: [0], focus: 0, hyps: [], fml: parseAt('p', 0) } });
    expect(() => exportLean(d, { name: 'X' })).toThrow(ExportError);
    expect(() => exportLean(d, { name: 'X' })).toThrow('not a theorem');
    const e = buildExample(EXAMPLES[2]); // T: □p → p
    e.system.T = false;
    expect(() => exportLean(e, { name: 'X' })).toThrow('has problems');
    expect(() => exportLean(emptyDerivation(), { name: 'X' })).toThrow('no lines');
  });

  it('writes the system and the signature', () => {
    const text = exportLean(buildExample(EXAMPLES.find((x) => x.name.startsWith('5:'))!), { name: 'Five' });
    expect(text).toContain('scoped instance sys : ModalSys := { Five := true }');
    expect(text).toContain('| «p»');
    expect(text).toContain('.eucl rfl');
  });
});
