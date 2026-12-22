/**
 * Flat display notation (plan §13.4).  Types `ι`, `𝟙`, `A × B`, `□A`, `◇A`; paths a name and
 * steps, `.1`, `.2`, and the content marks `c□` and `o◇` as subscripts (text `c_□`, `o_◇`), or
 * with `marks` off left out: they are read off the operators around the path (§13.4).  A
 * quantifier binds `xₖ`, `k` its nesting depth, as on the main page.  `¬φ` for `φ → ⊥`, `□_x φ`
 * for `¬◇_x¬φ`.  HTML or plain text.
 */
import type { FPath, FTerm, FTy, FWFF } from './syntax';
import { boxxOf, isNeg } from './syntax';

export interface FPrintOpts { html: boolean; marks: boolean }
export const TEXT: FPrintOpts = { html: false, marks: true };

const esc = (s: string) => s.replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]!);
const SUBS = '₀₁₂₃₄₅₆₇₈₉';
const subDigits = (n: number) => String(n).split('').map((d) => SUBS[+d]).join('');
const boundName = (qd: number, html: boolean) =>
  html ? `<span class="bv">x<sub>${qd + 1}</sub></span>` : `x${subDigits(qd + 1)}`;

function tyPrec(ty: FTy): [string, number] {
  const pre = (op: string, a: FTy): [string, number] => {
    const [x, p] = tyPrec(a);
    return [op + (p < 2 ? `(${x})` : x), 2];
  };
  switch (ty.k) {
    case 'base': return ['ι', 3];
    case 'unit': return ['𝟙', 3];
    case 'prod': {
      const [x, px] = tyPrec(ty.a), [y, py] = tyPrec(ty.b);
      return [`${px <= 1 ? `(${x})` : x} × ${py < 1 ? `(${y})` : y}`, 1];
    }
    case 'box': return pre('□', ty.a);
    case 'dia': return pre('◇', ty.a);
  }
}
export const printFTy = (ty: FTy): string => tyPrec(ty)[0];
export const printFTyText = printFTy;

/** A path, under `qd` quantifiers. */
export function printFPath(p: FPath, o: FPrintOpts, qd = 0): string {
  const r = p.root;
  let s = 'free' in r ? (o.html ? `<span class="fv">${esc(r.free)}</span>` : r.free)
    : r.bnd < qd ? boundName(qd - 1 - r.bnd, o.html) : `‹unbound ${r.bnd}›`;
  for (const st of p.steps) {
    if (st === 'fst') s += '.1';
    else if (st === 'snd') s += '.2';
    else if (o.marks) {
      const m = st === 'box' ? '□' : '◇';
      s += o.html ? `<sub class="mark">${m}</sub>` : `_${m}`;
    }
  }
  return s;
}

/** A path as a subscript (`◇_x`): in HTML a `<sub>`; in text `_x`, or `_{…}` if more than a name. */
function subscript(p: FPath, o: FPrintOpts, qd: number): string {
  const text = printFPath(p, o, qd);
  if (o.html) return `<sub>${text}</sub>`;
  return /^[A-Za-z][A-Za-z0-9'₀-₉]*$/.test(text) ? `_${text}` : `_{${text}}`;
}

export function printFTerm(t: FTerm, o: FPrintOpts, qd = 0): string {
  switch (t.k) {
    case 'var': return printFPath(t.v, o, qd);
    case 'func': {
      const f = o.html ? esc(t.f) : t.f;
      return t.args.length ? `${f}(${t.args.map((a) => printFTerm(a, o, qd)).join(', ')})` : f;
    }
    case 'unit': return '()';
    case 'pair': return `⟨${printFTerm(t.a, o, qd)}, ${printFTerm(t.b, o, qd)}⟩`;
    case 'boxtm': return `□${atomic(t.b, o, qd)}`;
    case 'diatm': return `◇${subscript(t.x, o, qd)} ${atomic(t.b, o, qd)}`;
  }
}
const atomic = (t: FTerm, o: FPrintOpts, qd: number) => {
  const s = printFTerm(t, o, qd);
  return t.k === 'boxtm' || t.k === 'diatm' ? `(${s})` : s;
};

/** A formula; `open`: the text ends in a quantifier's scope (bracketed when something follows). */
export function printFOpen(f: FWFF, o: FPrintOpts): { text: string; open: boolean } {
  let qd = 0;
  const go = (g: FWFF): [string, number, boolean?] => {
    const pre = (op: string, h: FWFF): [string, number, boolean?] => {
      const [x, p, open] = go(h);
      if (open) return [op + x, 4, true];
      return [op + (p < 4 ? `(${x})` : x), 4];
    };
    const bin = (op: string, prec: number, a: FWFF, b: FWFF, right: boolean): [string, number, boolean?] => {
      const [x, px, xo] = go(a), [y, py, yo] = go(b);
      const lp = xo || (right ? px <= prec : px < prec), rp = !yo && py <= prec;
      return [`${lp ? `(${x})` : x} ${op} ${rp ? `(${y})` : y}`, prec, !rp && yo];
    };
    switch (g.k) {
      case 'atom': {
        const r = o.html ? `<i>${esc(g.r)}</i>` : g.r;
        return [g.args.length ? `${r}(${g.args.map((t) => printFTerm(t, o, qd)).join(', ')})` : r, 5];
      }
      case 'eq': return [`${printFTerm(g.a, o, qd)} = ${printFTerm(g.b, o, qd)}`, 3.5];
      case 'top': return ['⊤', 5];
      case 'bot': return ['⊥', 5];
      case 'and': return bin('∧', 3, g.a, g.b, false);
      case 'or': return bin('∨', 2, g.a, g.b, false);
      case 'imp': {
        const bx = boxxOf(g);
        if (bx) return pre(`□${subscript(bx.x, o, qd)} `, bx.b);
        if (isNeg(g)) return pre('¬', g.a);
        return bin('→', 1, g.a, g.b, true);
      }
      case 'all': case 'ex': {
        const ty = printFTy(g.ty);
        const name = boundName(qd, o.html) + (g.ty.k === 'base' ? '' : `:${g.ty.k === 'prod' ? `(${ty})` : ty}`);
        qd++;
        const [x] = go(g.b);
        qd--;
        return [`${g.k === 'all' ? '∀' : '∃'}${name}, ${x}`, 0, true];
      }
      case 'box': return pre('□', g.b);
      case 'dia': return pre(`◇${subscript(g.x, o, qd)} `, g.b);
    }
  };
  const [text, , open] = go(f);
  return { text, open: !!open };
}

export const printF = (f: FWFF, o: FPrintOpts): string => printFOpen(f, o).text;
export const printFText = (f: FWFF, marks = true): string => printF(f, { html: false, marks });

/** Formulas in a list: one whose quantifier scope runs to its end is bracketed when another
 *  follows it. */
export function printFList(fs: FWFF[], o: FPrintOpts, wrap = (s: string) => s): string[] {
  return fs.map((f, i) => {
    const { text, open } = printFOpen(f, o);
    return wrap(open && i < fs.length - 1 ? `(${text})` : text);
  });
}
export { esc };
