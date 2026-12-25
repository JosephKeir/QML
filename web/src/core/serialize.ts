/**
 * Saving and loading.  A derivation is saved as JSON exactly as it is held (`Derivation`); loading
 * checks the shape, and the checker then rechecks every line, so a hand-edited file is never
 * trusted.  Version 1 (stage 1, before variables) is upgraded: no variables anywhere.
 */
import type { Derivation } from './line';
import { AXIOMS } from './system';

export const toJSON = (d: Derivation): string => JSON.stringify(d, null, 1);

export class LoadError extends Error {}

const isObj = (x: unknown): x is Record<string, unknown> => typeof x === 'object' && x !== null && !Array.isArray(x);
const isNat = (x: unknown): x is number => Number.isInteger(x) && (x as number) >= 0;

export function fromJSON(text: string): Derivation {
  let d: unknown;
  try {
    d = JSON.parse(text);
  } catch (e) {
    throw new LoadError(`not JSON: ${(e as Error).message}`);
  }
  const bad = (what: string): never => { throw new LoadError(`not a derivation file: ${what}`); };
  if (!isObj(d) || d.format !== 'qml-v14-derivation') bad('the format field is missing');
  const o = d as Record<string, unknown>;
  if (o.version !== 1 && o.version !== 2) bad(`version ${String(o.version)} is not known`);
  const v1 = o.version === 1;
  const sig = o.signature;
  if (!isObj(sig) || !Array.isArray(sig.funcs) || !Array.isArray(sig.rels)) bad('signature');
  for (const s of [...(sig as { funcs: unknown[] }).funcs, ...(sig as { rels: unknown[] }).rels])
    if (!isObj(s) || typeof s.name !== 'string' || !isNat(s.arity)) bad('a symbol');
  const sys = o.system;
  if (!isObj(sys) || AXIOMS.some((a) => typeof sys[a] !== 'boolean') || !isObj(sys.strong)) bad('system');
  const reg = o.registry;
  if (!isObj(reg) || reg[0] !== null) bad('registry (the root 0 has no parent)');
  const regOut: Record<number, number | null> = {};
  for (const [k, v] of Object.entries(reg as Record<string, unknown>)) {
    if (!isNat(+k) || (v !== null && !isNat(v))) bad(`registry entry ${k}`);
    regOut[+k] = v as number | null;
  }
  const vars = v1 ? {} : o.variables;
  if (!isObj(vars)) bad('variables');
  for (const [k, v] of Object.entries(vars as Record<string, unknown>))
    if (!isObj(v) || !isNat(v.node) || !isObj(v.ty)) bad(`variable ${k}`);
  if (!Array.isArray(o.lines)) bad('lines');
  const lines = (o.lines as unknown[]).map((L, i) => {
    const at = `line ${i + 1}`;
    if (!isObj(L)) bad(at);
    const l = (v1 ? { ...(L as object), vars: [] } : L) as Record<string, unknown>;
    if (!Array.isArray(l.tree) || !l.tree.every(isNat) || !isNat(l.focus)) bad(`${at}: tree or focus`);
    if (!Array.isArray(l.vars) || !l.vars.every((x) => typeof x === 'string')) bad(`${at}: variables`);
    // Files saved before the frozen rule was dropped (2026-12-25) may mark frozen nodes: ignored.
    if ('frozen' in l) delete l.frozen;
    if (l.opened !== undefined && (!Array.isArray(l.opened) || !l.opened.every((y) => isObj(y) && isObj(y.root) &&
      Array.isArray(y.steps)))) bad(`${at}: opened contents`);
    if ('term' in l) {
      if (!isObj(l.term) || !isObj(l.ty)) bad(`${at}: term or type`);
    } else {
      if (!Array.isArray(l.hyps) || !l.hyps.every((h) => isObj(h) && isNat(h.node) && isObj(h.f)))
        bad(`${at}: hypotheses`);
      if (!isObj(l.concl)) bad(`${at}: conclusion`);
    }
    if (typeof l.rule !== 'string' || !isObj(l.params)) bad(`${at}: rule or parameters`);
    if (!Array.isArray(l.cites) || !l.cites.every(isNat)) bad(`${at}: cited lines`);
    if (l.macro !== undefined) {
      const m = l.macro;
      if (!isObj(m) || typeof m.rule !== 'string' || !Array.isArray(m.cites) || !m.cites.every(isNat) ||
        !isNat(m.start) || !isObj(m.params)) bad(`${at}: derived rule`);
    }
    return l;
  });
  return { ...(o as unknown as Derivation), version: 2, registry: regOut,
    variables: vars as Derivation['variables'], lines: lines as unknown as Derivation['lines'] };
}
