/**
 * Editing a derivation: deleting a line takes with it every line that depends on it (cites it,
 * directly or not) and, for a derived rule, its whole expansion.  The remaining lines are
 * renumbered, registry nodes no tree uses any more are dropped, and so are variables no line uses.
 */
import type { Derivation, Line } from './line';
import type { Registry } from './tree';
import type { VarRegistry } from './vars';

/** A derived rule's lines, if line `k` is one of them. */
function macroGroup(lines: Line[], k: number): number[] {
  for (let i = k; i < lines.length; i++) {
    const m = lines[i].macro;
    if (m && m.start <= k) return Array.from({ length: i - m.start + 1 }, (_, t) => m.start + t);
  }
  return [k];
}

/** The lines that go if line `i` is deleted, in order. */
export function toDelete(lines: Line[], i: number): number[] {
  const out = new Set<number>();
  const queue = [i];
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

export function deleteLines(d: Derivation, gone: number[]): Derivation {
  const set = new Set(gone), map = new Map<number, number>();
  d.lines.forEach((_, i) => { if (!set.has(i)) map.set(i, map.size); });
  const re = (c: number) => {
    const n = map.get(c);
    if (n === undefined) throw new Error(`line ${c + 1} is still cited`);
    return n;
  };
  const lines: Line[] = d.lines.filter((_, i) => !set.has(i)).map((L) => ({
    ...L,
    cites: L.cites.map(re),
    ...(L.macro ? { macro: { ...L.macro, cites: L.macro.cites.map(re), start: re(L.macro.start) } } : {}),
  }));
  const registry = pruneRegistry(d.registry, lines);
  return { ...d, lines, registry, variables: pruneVars(d.variables, lines) };
}

/** Drops variables no line uses: a name is free to be declared afresh, at any node. */
export function pruneVars(vars: VarRegistry, lines: Line[]): VarRegistry {
  const used = new Set(lines.flatMap((L) => L.vars));
  return Object.fromEntries(Object.entries(vars).filter(([x]) => used.has(x)));
}

/** Drops nodes no line's tree uses (trees are closed downwards, so what stays is closed too). */
export function pruneRegistry(reg: Registry, lines: Line[]): Registry {
  const used = new Set<number>([0]);
  lines.forEach((L) => L.tree.forEach((n) => used.add(n)));
  const out: Registry = {};
  for (const [k, v] of Object.entries(reg)) if (used.has(+k)) out[+k] = v;
  return out;
}
