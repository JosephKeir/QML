/**
 * Editing and saving flat derivations, as on the main page (`core/edit.ts`, `core/serialize.ts`):
 * deleting a line takes the lines that depend on it and a derived rule's whole expansion; a file
 * is the derivation as held, its shape checked on loading (the checker rechecks every line).
 */
import type { FDerivation, FLine } from './line';

function macroGroup(lines: FLine[], k: number): number[] {
  for (let i = k; i < lines.length; i++) {
    const m = lines[i].macro;
    if (m && m.start <= k) return Array.from({ length: i - m.start + 1 }, (_, t) => m.start + t);
  }
  return [k];
}

/** The lines that go if line `i` is deleted, in order. */
export function toDeleteF(lines: FLine[], i: number): number[] {
  const out = new Set<number>(), queue = [i];
  while (queue.length) {
    const k = queue.pop()!;
    for (const g of macroGroup(lines, k)) {
      if (out.has(g)) continue;
      out.add(g);
      lines.forEach((L, j) => {
        if (j > g && (L.cites.includes(g) || L.macro?.cites.includes(g)) && !out.has(j)) queue.push(j);
      });
    }
  }
  return [...out].sort((a, b) => a - b);
}

export function deleteLinesF(d: FDerivation, gone: number[]): FDerivation {
  const set = new Set(gone), map = new Map<number, number>();
  d.lines.forEach((_, i) => { if (!set.has(i)) map.set(i, map.size); });
  const re = (c: number) => {
    const n = map.get(c);
    if (n === undefined) throw new Error(`line ${c + 1} is still cited`);
    return n;
  };
  const lines = d.lines.filter((_, i) => !set.has(i)).map((L) => ({
    ...L, cites: L.cites.map(re),
    ...(L.macro ? { macro: { ...L.macro, cites: L.macro.cites.map(re), start: re(L.macro.start) } } : {}),
  }));
  return { ...d, lines };
}

export const FLAT_FORMAT = 'qml-flat-derivation';
export const toFlatJSON = (d: FDerivation): string => JSON.stringify(d, null, 1);

const isObj = (x: unknown): x is Record<string, unknown> => typeof x === 'object' && x !== null && !Array.isArray(x);
const isNat = (x: unknown): x is number => Number.isInteger(x) && (x as number) >= 0;

/** Whether parsed JSON is a flat derivation file (by its format field). */
export const isFlatFile = (o: unknown): boolean => isObj(o) && o.format === FLAT_FORMAT;

export function fromFlatJSON(text: string): FDerivation {
  let d: unknown;
  try {
    d = JSON.parse(text);
  } catch (e) {
    throw new Error(`not JSON: ${(e as Error).message}`);
  }
  const bad = (what: string): never => { throw new Error(`not a flat derivation file: ${what}`); };
  if (!isObj(d) || d.format !== FLAT_FORMAT) bad('the format field is missing');
  const o = d as Record<string, unknown>;
  if (o.version !== 1) bad(`version ${String(o.version)} is not known`);
  const sig = o.signature;
  if (!isObj(sig) || !Array.isArray(sig.funcs) || !Array.isArray(sig.rels)) bad('signature');
  for (const s of [...(sig as { funcs: unknown[] }).funcs, ...(sig as { rels: unknown[] }).rels])
    if (!isObj(s) || typeof s.name !== 'string' || !isNat(s.arity)) bad('a symbol');
  if (!Array.isArray(o.lines)) bad('lines');
  (o.lines as unknown[]).forEach((L, i) => {
    const at = `line ${i + 1}`;
    if (!isObj(L) || !Array.isArray(L.ctx) || !Array.isArray(L.hyps) || !isObj(L.concl)) bad(at);
    const l = L as Record<string, unknown>;
    if (typeof l.rule !== 'string' || !isObj(l.params) || !Array.isArray(l.cites) || !l.cites.every(isNat))
      bad(`${at}: rule, parameters or cited lines`);
    if (l.macro !== undefined) {
      const m = l.macro;
      if (!isObj(m) || typeof m.rule !== 'string' || !Array.isArray(m.cites) || !isNat(m.start) || !isObj(m.params))
        bad(`${at}: derived rule`);
    }
  });
  return d as FDerivation;
}
