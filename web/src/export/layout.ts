/**
 * Laying Lean terms out within 100 columns (the linter's limit), for both exporters
 * (`lean.ts`, `../flat/export.ts`).
 */
/** A Lean term: an atom, an application `(f a …)`, an anonymous constructor `⟨a, …⟩`, or a named
 *  argument `(n := a)`. */
export type T = string | { k: 'app'; f: string; a: T[] } | { k: 'anon'; a: T[] } | { k: 'named'; n: string; a: T }
  | { k: 'seq'; open: string; close: string; a: T[] } | { k: 'asc'; a: T; t: T };
export const app = (f: string, ...a: T[]): T => ({ k: 'app', f, a });
export const anon = (...a: T[]): T => ({ k: 'anon', a });
export const named = (n: string, a: T): T => ({ k: 'named', n, a });
/** A list `[a, …]` or a tuple `(a, …)`, broken across lines as an anonymous constructor is. */
export const list = (...a: T[]): T => ({ k: 'seq', open: '[', close: ']', a });
export const tuple = (...a: T[]): T => ({ k: 'seq', open: '(', close: ')', a });
/** A type ascription `(a : t)`. */
export const asc = (a: T, t: T): T => ({ k: 'asc', a, t });

export function flat(t: T): string {
  if (typeof t === 'string') return t;
  switch (t.k) {
    case 'app': return `(${[t.f, ...t.a.map(flat)].join(' ')})`;
    case 'anon': return `⟨${t.a.map(flat).join(', ')}⟩`;
    case 'seq': return `${t.open}${t.a.map(flat).join(', ')}${t.close}`;
    case 'named': return `(${t.n} := ${flat(t.a)})`;
    case 'asc': return `(${flat(t.a)} : ${flat(t.t)})`;
  }
}

const W = 100;
const pad = (n: number) => ' '.repeat(n);

/** Lays a term out within 100 columns, its first line starting at `col` and `reserve` columns
 *  kept free after its last: arguments packed while they fit, then one per line, each laid out in
 *  turn.  `outer`: no parentheses (a `def` body). */
export function render(t: T, col: number, outer = false, reserve = 0): string {
  const s = flat(t);
  if (typeof t === 'string') return s;
  if (t.k === 'app' && outer) {
    const inner = s.slice(1, -1);
    if (col + inner.length + reserve <= W) return inner;
  } else if (col + s.length + reserve <= W) return s;
  switch (t.k) {
    case 'named': return `(${t.n} :=\n${pad(col + 2)}${render(t.a, col + 2, false, reserve + 1)})`;
    case 'asc':
      return `(${render(t.a, col + 1, false, 2)} :\n${pad(col + 1)}${render(t.t, col + 1, false, reserve + 1)})`;
    case 'anon': case 'seq': {
      const [o, cl] = t.k === 'anon' ? ['⟨', '⟩'] : [t.open, t.close];
      return o + t.a.map((x, i) => {
        const last = i === t.a.length - 1;
        return (i ? `\n${pad(col + 1)}` : '') + render(x, col + 1, false, last ? reserve + 1 : 1) + (last ? '' : ',');
      }).join('') + cl;
    }
    case 'app': {
      const open = outer ? t.f : `(${t.f}`, close = outer ? '' : ')';
      const parts: string[] = [];
      let cur = open, broken = false;
      t.a.forEach((x, i) => {
        const fx = flat(x), end = i === t.a.length - 1 ? close.length + reserve : 0;
        // packed while they fit; after a break, short arguments still share a line
        const last = cur.slice(cur.lastIndexOf('\n') + 1);
        if (!broken && col + cur.length + 1 + fx.length + end <= W) cur += ' ' + fx;
        else if (broken && !cur.includes('\n') && !fx.includes('\n')
          && last.length + 1 + fx.length + end <= W) cur += ' ' + fx;
        else {
          broken = true;
          parts.push(cur);
          cur = pad(col + 2) + render(x, col + 2, false, end);
        }
      });
      parts.push(cur);
      return parts.join('\n') + close;
    }
  }
}

