/**
 * Derived rules: macros that expand to primitive lines.  A derived rule builds its expansion with a
 * `Builder`, step by step through the primitive rules, so every line it adds is a primitive line
 * and is checked as one; the last line records the derived rule (`Line.macro`), and the checker
 * runs the macro again to confirm the expansion.
 */
import type { Env } from '../core/env';
import { hasHyp, sameHyps, unionHyps, type Hyp, type Judgement, type Line } from '../core/line';
import { BOT, closeAt, isBnd, isNeg, neg, openAt, sameWFF, type WFF } from '../core/syntax';
import { ruleById } from './index';
import { fail, need, RuleError } from './rule';

/** A line the macro can cite: an existing line or one it has added. */
interface Node { idx: number; j: Judgement }

export class Builder {
  readonly added: Line[] = [];
  constructor(private env: Env, private lines: Line[], private cites: number[]) {}
  ext(i: number): Node {
    return { idx: this.cites[i], j: this.lines[this.cites[i]] };
  }
  step(rule: string, from: Node[], params: Record<string, unknown> = {}): Node {
    const r = ruleById(rule);
    if (!r) throw new RuleError(`unknown rule ${rule}`);
    const j = r.apply(this.env, from.map((n) => n.j), params);
    const line: Line = { ...j, rule, cites: from.map((n) => n.idx), params };
    this.added.push(line);
    return { idx: this.lines.length + this.added.length - 1, j: line };
  }
}

export interface Derived<P = Record<string, unknown>> {
  id: string;
  name: string;
  premises: number;
  summary: string;
  /** How it expands, in words. */
  expands: string;
  build(b: Builder, env: Env, params: P): Node;
}

/* ---------------------------------------------------------------- recognising □ and ◇ */

/** `□φ` read at the focus `f`: `ν_f @▢0 φ`; returns the `ν`'s body. */
function boxBody(f: WFF, focus: number): WFF | null {
  if (f.k !== 'nu' || isBnd(f.m) || f.m.free !== focus) return null;
  if (f.b.k !== 'goto' || !isBnd(f.b.t) || f.b.t.bnd !== 0) return null;
  return f.b;
}
/** `◇φ = ¬□¬φ` at the focus; returns the `□`. */
function diaBox(f: WFF, focus: number): WFF | null {
  if (!isNeg(f)) return null;
  const body = boxBody(f.a, focus);
  return body && body.k === 'goto' && isNeg(body.b) ? f.a : null;
}

/* ---------------------------------------------------------------- the rules */

const boxE: Derived<{ target: number }> = {
  id: 'boxE', name: '□E', premises: 1, expands: 'νE, then @E',
  summary: 'From ⊢ □φ at x and a node l of the tree with an arrow x → l: φ at l, the focus moving to l.',
  build(b, _env, p) {
    const L = b.ext(0);
    if (!boxBody(L.j.concl, L.j.focus)) fail('needs ⊢ □φ');
    const n1 = b.step('nuE', [L], { target: need(p.target, 'target') });
    return b.step('gotoE', [n1]);
  },
};

const boxI: Derived<Record<string, never>> = {
  id: 'boxI', name: '□I', premises: 1, expands: '@I from the parent, then νI',
  summary: 'From a line focused at a leaf c (a child of m): □φ at m, closing c. As for νI, no hypothesis ' +
    'may sit at c or mention it.',
  build(b, env) {
    const L = b.ext(0), c = L.j.focus, f = env.reg[c];
    if (f === null || f === undefined) fail('the focus is the root: □I closes the focus, a leaf above it');
    const n1 = b.step('gotoI', [L], { source: f });
    return b.step('nuI', [n1], { leaf: c });
  },
};

const diaI: Derived<{ source: number }> = {
  id: 'diaI', name: '◇I', premises: 1,
  expands: 'assume □¬φ at f, νE to l, @E, →E, ⊥E back to f, →I',
  summary: 'From ⊢ φ at l and a node s of the tree with an arrow s → l: ◇φ at s.',
  build(b, _env, p) {
    const L = b.ext(0), l = L.j.focus, f = need(p.source, 'source');
    const phi = L.j.concl;
    // □¬φ at f, φ read at the new successor: ν_f @▢0 ¬φ, with l closed.
    const nb: WFF = { k: 'nu', m: { free: f }, b: closeAt({ k: 'goto', t: { free: l }, b: neg(phi) }, l) };
    const h: Hyp = { node: f, f: nb };
    const L1 = hasHyp(L.j.hyps, h) ? L : b.step('W', [L], { tree: L.j.tree, hyps: unionHyps(L.j.hyps, [h]) });
    const n1 = b.step('hyp', [], { tree: L.j.tree, focus: f, hyps: L1.j.hyps, fml: nb });
    const n2 = b.step('nuE', [n1], { target: l });
    const n3 = b.step('gotoE', [n2]);
    const n4 = b.step('impE', [n3, L1]);
    const n5 = b.step('botE', [n4], { node: f, fml: BOT });
    return b.step('impI', [n5], { fml: nb });
  },
};

const diaE: Derived<Record<string, never>> = {
  id: 'diaE', name: '◇E', premises: 2,
  expands: '⊥E to c, →I discharging φ at c, @I, νI closing c, →E with ◇φ',
  summary: 'From ⊢ ◇φ at x, and ⊢ ⊥ on the same tree with a new leaf c above x and φ assumed at c ' +
    '(the same hypotheses otherwise): ⊥ at f.',
  build(b) {
    let A = b.ext(0), B = b.ext(1);
    if (!diaBox(A.j.concl, A.j.focus)) [A, B] = [B, A];
    const f = A.j.focus, box = diaBox(A.j.concl, f);
    if (!box || box.k !== 'nu') fail('needs ⊢ ◇φ');
    if (B.j.concl.k !== 'bot') fail('needs ⊢ ⊥ from φ at a new leaf');
    const extra = B.j.tree.filter((n) => !A.j.tree.includes(n));
    if (extra.length !== 1 || A.j.tree.some((n) => !B.j.tree.includes(n)))
      fail('the ⊥ line\'s tree must be the ◇ line\'s with one new leaf');
    const c = extra[0];
    const opened = openAt(box.b, c);
    if (opened.k !== 'goto' || !isNeg(opened.b)) fail('needs ⊢ ◇φ');
    const phiC = opened.b.a;
    if (!sameHyps(B.j.hyps.filter((x) => !(x.node === c && sameWFF(x.f, phiC))), A.j.hyps))
      fail('the ⊥ line\'s hypotheses must be the ◇ line\'s, with φ at the new leaf');
    const b1 = B.j.focus === c ? B : b.step('botE', [B], { node: c, fml: BOT });
    const b2 = b.step('impI', [b1], { fml: phiC });
    const b3 = b.step('gotoI', [b2], { source: f });
    const b4 = b.step('nuI', [b3], { leaf: c });
    return b.step('impE', [A, b4]);
  },
};

const negI: Derived<{ node: number; fml: WFF }> = {
  id: 'negI', name: '¬I', premises: 1, expands: '⊥E to the node (if needed), then →I',
  summary: 'From ⊢ ⊥: ¬φ at a node y of the tree, discharging φ there.',
  build(b, _env, p) {
    const L = b.ext(0), n = need(p.node, 'node'), f = need(p.fml, 'φ');
    if (L.j.concl.k !== 'bot') fail('needs ⊢ ⊥');
    const l1 = L.j.focus === n ? L : b.step('botE', [L], { node: n, fml: BOT });
    return b.step('impI', [l1], { fml: f });
  },
};

const raa: Derived<{ node: number; fml: WFF }> = {
  id: 'raa', name: 'RAA', premises: 1, expands: 'LEM φ, and ∨E: φ from φ, and φ from ⊥ (⊥E) with ¬φ',
  summary: 'From ⊢ ⊥: φ at a node y of the tree, discharging ¬φ there.',
  build(b, _env, p) {
    const L = b.ext(0), n = need(p.node, 'node'), f = need(p.fml, 'φ');
    if (L.j.concl.k !== 'bot') fail('needs ⊢ ⊥');
    const hn: Hyp = { node: n, f: neg(f) };
    const rest = L.j.hyps.filter((x) => !(x.node === n && sameWFF(x.f, hn.f)));
    const L1 = hasHyp(L.j.hyps, hn) ? L : b.step('W', [L], { tree: L.j.tree, hyps: unionHyps(L.j.hyps, [hn]) });
    const a = b.step('lem', [], { tree: L.j.tree, focus: n, hyps: rest, fml: f });
    const l = b.step('hyp', [], { tree: L.j.tree, focus: n, hyps: rest, fml: f });
    const r = b.step('botE', [L1], { node: n, fml: f });
    return b.step('orE', [a, l, r]);
  },
};

export const DERIVED: Derived<any>[] = [boxI, boxE, diaI, diaE, negI, raa];
export const derivedById = (id: string): Derived<any> | undefined => DERIVED.find((r) => r.id === id);

/** Runs a derived rule: its new lines, the last one carrying the macro record. */
export function runMacro(env: Env, lines: Line[], id: string, cites: number[], params: Record<string, unknown>): Line[] {
  const r = derivedById(id);
  if (!r) throw new RuleError(`unknown derived rule ${id}`);
  if (cites.length !== r.premises) throw new RuleError(`${r.name} cites ${r.premises} line(s)`);
  const b = new Builder(env, lines, cites);
  const last = r.build(b, env, params);
  if (!b.added.length || last.idx !== lines.length + b.added.length - 1)
    throw new RuleError(`${r.name} added no line`);
  b.added[b.added.length - 1] = { ...b.added[b.added.length - 1], macro: { rule: id, cites, params, start: lines.length } };
  return b.added;
}
