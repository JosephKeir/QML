/**
 * The display notation, kept apart from the logic.  `□`/`◇` are recognised at the focus
 * (`ν_f @▢0 φ` and `¬□¬φ`); with `abbrev` off everything is shown with `ν` and `@`.  Output is HTML
 * (bound branches boxed) or plain text.
 */
import { isNeg, type WFF, type WRef } from '../core/syntax';
import { nodeName } from '../core/wf';

export interface PrintOpts { abbrev: boolean; html: boolean }

type Place = { free: number } | { lvl: number };
const toPlace = (r: WRef, depth: number): Place => ('free' in r ? { free: r.free } : { lvl: depth - 1 - r.bnd });
const samePlace = (x: Place, y: Place) => ('free' in x ? 'free' in y && y.free === x.free : 'lvl' in y && y.lvl === x.lvl);

const esc = (s: string) => s.replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]!);

function isBoxAt(f: WFF, depth: number, focus: Place): f is { k: 'nu'; m: WRef; b: { k: 'goto'; t: WRef; b: WFF } } {
  return f.k === 'nu' && samePlace(toPlace(f.m, depth), focus) && f.b.k === 'goto' && 'bnd' in f.b.t &&
    f.b.t.bnd === 0;
}

export function print(f: WFF, focus: number, o: PrintOpts): string {
  const ref = (r: WRef) => ('free' in r ? nodeName(r.free)
    : o.html ? `<span class="bi">${r.bnd}</span>` : `▢${r.bnd}`);
  const sub = (s: string) => (o.html ? `<sub>${s}</sub>` : `_${s}`);
  // -> [text, precedence]: 5 atoms, 4 prefix, 3 ∧, 2 ∨, 1 →.
  const go = (g: WFF, depth: number, at: Place): [string, number] => {
    const pre = (op: string, h: WFF, d: number, a: Place): [string, number] => {
      const [x, p] = go(h, d, a);
      return [op + (p < 4 ? `(${x})` : x), 4];
    };
    const bin = (op: string, prec: number, a: WFF, b: WFF, right: boolean): [string, number] => {
      const [x, px] = go(a, depth, at), [y, py] = go(b, depth, at);
      const lp = right ? px <= prec : px < prec, rp = py <= prec; // → nested on the right: bracketed too
      return [`${lp ? `(${x})` : x} ${op} ${rp ? `(${y})` : y}`, prec];
    };
    switch (g.k) {
      case 'atom': return [o.html ? `<i>${esc(g.r)}</i>` : g.r, 5];
      case 'top': return ['⊤', 5];
      case 'bot': return ['⊥', 5];
      case 'and': return bin('∧', 3, g.a, g.b, false);
      case 'or': return bin('∨', 2, g.a, g.b, false);
      case 'imp':
        if (isNeg(g)) {
          const a = g.a;
          if (o.abbrev && isBoxAt(a, depth, at) && isNeg(a.b.b)) return pre('◇', a.b.b.a, depth + 1, { lvl: depth });
          return pre('¬', a, depth, at);
        }
        return bin('→', 1, g.a, g.b, true);
      case 'nu':
        if (o.abbrev && isBoxAt(g, depth, at)) return pre('□', g.b.b, depth + 1, { lvl: depth });
        return pre(`ν${sub(ref(g.m))} `, g.b, depth + 1, at);
      case 'goto': return pre(`@${ref(g.t)} `, g.b, depth, toPlace(g.t, depth));
      default: return [`‹${g.k}›`, 5];
    }
  };
  return go(f, 0, { free: focus })[0];
}

export const printText = (f: WFF, focus: number, abbrev = true) => print(f, focus, { abbrev, html: false });
export const printHtml = (f: WFF, focus: number, abbrev = true) => print(f, focus, { abbrev, html: true });
export { esc };
