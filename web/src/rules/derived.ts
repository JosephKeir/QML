/**
 * Derived rules: macros that expand to primitive lines.  A derived rule builds its expansion with a
 * `Builder`, step by step through the primitive rules, so every line it adds is a primitive line
 * and is checked as one; the last line records the derived rule (`Line.macro`), and the checker
 * runs the macro again to confirm the expansion.
 */
import type { Env } from '../core/env';
import { hasHyp, isTermJ, isTermLine, sameHyps, unionHyps, type Hyp, type Judgement, type Line, type NotePart }
  from '../core/line';
import { BOT, closeAt, freeNodes, isBnd, isNeg, neg, openAt, sameWFF, type WFF } from '../core/syntax';
import { applyRule } from './index';
import { fail, need, RuleError } from './rule';

/** A line the macro can cite: an existing line or one it has added. */
interface Node { idx: number; j: Judgement }

export class Builder {
  readonly added: Line[] = [];
  /** The derived rule's own note, shown when its steps are hidden. */
  note: NotePart[] | undefined;
  constructor(private env: Env, private lines: Line[], private cites: number[]) {}
  ext(i: number): Node {
    const L = this.lines[this.cites[i]];
    if (isTermLine(L)) throw new RuleError(`cited line ${i + 1} is a term line; a formula line is needed`);
    return { idx: this.cites[i], j: L };
  }
  step(rule: string, from: Node[], params: Record<string, unknown> = {}): Node {
    const j = applyRule(this.env, from.map((n) => n.j), rule, params);
    if (isTermJ(j)) throw new RuleError(`${rule} gives a term line`);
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
    b.note = n1.j.note;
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
    b.note = [`closing ${c}`];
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
    const n1 = b.step('hyp', [], { tree: L.j.tree, vars: L.j.vars, focus: f, hyps: L1.j.hyps, fml: nb });
    const n2 = b.step('nuE', [n1], { target: l });
    b.note = n2.j.note;
    const n3 = b.step('gotoE', [n2]);
    const n4 = b.step('impE', [n3, L1]);
    const n5 = b.step('botE', [n4], { node: f, fml: BOT });
    return b.step('impI', [n5], { fml: nb });
  },
};

/**
 * The common part of the two `◇E` rules: a line ⊢ ◇φ at x (tree T, hypotheses H), and a line on
 * T with one new leaf c, a child of x, whose hypotheses are H with φ assumed at c.  The lines may be
 * cited in either order.
 */
function diaSetup(b: Builder, env: Env) {
  let A = b.ext(0), B = b.ext(1);
  if (!diaBox(A.j.concl, A.j.focus)) [A, B] = [B, A];
  const x = A.j.focus, box = diaBox(A.j.concl, x);
  if (!box || box.k !== 'nu') fail('needs ⊢ ◇φ');
  const extra = B.j.tree.filter((n) => !A.j.tree.includes(n));
  if (extra.length !== 1 || A.j.tree.some((n) => !B.j.tree.includes(n)))
    fail('the second line\'s tree must be the ◇ line\'s with one new leaf');
  const c = extra[0];
  if (env.reg[c] !== x) fail(`the new leaf ${c} must be a child of ${x}, the ◇ line's focus`);
  const opened = openAt(box.b, c);
  if (opened.k !== 'goto' || !isNeg(opened.b)) fail('needs ⊢ ◇φ');
  const phiC = opened.b.a;
  if (!sameHyps(B.j.hyps.filter((h) => !(h.node === c && sameWFF(h.f, phiC))), A.j.hyps))
    fail('the second line\'s hypotheses must be the ◇ line\'s, with φ at the new leaf');
  b.note = ['closing the new leaf ', String(c), ', discharging ', { f: phiC, at: c }];
  return { A, B, x, c, phiC };
}

/** Adds a hypothesis to a line by W, unless it is there already. */
const withHyp = (b: Builder, L: Node, h: Hyp): Node =>
  (hasHyp(L.j.hyps, h) ? L : b.step('W', [L], { tree: L.j.tree, hyps: unionHyps(L.j.hyps, [h]) }));

/**
 * From ⊥ at the new leaf's side (a line with φ assumed at c, its other hypotheses `L`'s plus
 * `extra`): ⊥ at x, on the ◇ line's tree.  `⊥E` to c, `→I` discharging φ, `@I` from x, `νI`
 * closing c (giving □¬φ at x), `→E` with ◇φ.
 */
function refute(b: Builder, s: ReturnType<typeof diaSetup>, bot: Node, extra: Hyp[]): Node {
  const b1 = bot.j.focus === s.c ? bot : b.step('botE', [bot], { node: s.c, fml: BOT });
  const b2 = b.step('impI', [b1], { fml: s.phiC });
  const b3 = b.step('gotoI', [b2], { source: s.x });
  const b4 = b.step('nuI', [b3], { leaf: s.c });
  const A1 = extra.reduce((L, h) => withHyp(b, L, h), s.A);
  return b.step('impE', [A1, b4]);
}

const diaE: Derived<Record<string, never>> = {
  id: 'diaE', name: '◇E', premises: 2,
  expands: 'assume □¬ψ at x, νE and @E to c, →E with ψ, then as ◇E*: →I discharging φ, @I, νI closing c, ' +
    '→E with ◇φ, →I discharging □¬ψ',
  summary: 'From ⊢ ◇φ at x, and ⊢ ψ at a new leaf c above x with φ assumed at c (the same hypotheses ' +
    'otherwise): ◇ψ at x. ψ is read at the successor.',
  build(b, env) {
    const s = diaSetup(b, env), B = s.B;
    if (B.j.focus !== s.c) fail(`the second line must be focused at the new leaf ${s.c}`);
    const psi = B.j.concl;
    // □¬ψ at x, ψ read at the successor: c closed inside it.
    const nb: WFF = { k: 'nu', m: { free: s.x }, b: closeAt({ k: 'goto', t: { free: s.c }, b: neg(psi) }, s.c) };
    const h: Hyp = { node: s.x, f: nb };
    const B1 = withHyp(b, B, h);
    const n1 = b.step('hyp', [], { tree: B1.j.tree, vars: B1.j.vars, focus: s.x, hyps: B1.j.hyps, fml: nb });
    const n2 = b.step('nuE', [n1], { target: s.c });
    const n3 = b.step('gotoE', [n2]);
    const n4 = b.step('impE', [n3, B1]);
    const n5 = refute(b, s, n4, [h]);
    return b.step('impI', [n5], { fml: nb });
  },
};

const diaEs: Derived<Record<string, never>> = {
  id: 'diaEs', name: '◇E*', premises: 2,
  expands: 'assume ¬χ, →E: ⊥; ⊥E to c, →I discharging φ, @I, νI closing c, →E with ◇φ; then RAA for χ ' +
    '(when χ is ⊥: ⊥E back instead)',
  summary: 'From ⊢ ◇φ at x, and ⊢ χ derived with φ assumed at a new leaf c above x (the same hypotheses ' +
    'otherwise): χ, if χ does not mention c and is not at c (⊥ may be anywhere).',
  build(b, env) {
    const s = diaSetup(b, env), B = s.B, z = B.j.focus, chi = B.j.concl;
    if (chi.k === 'bot') {
      const n = refute(b, s, B, []);
      return n.j.focus === z || z === s.c ? n : b.step('botE', [n], { node: z, fml: BOT });
    }
    if (z === s.c) fail(`χ is at the new leaf ${s.c}: use ◇E, which gives ◇χ`);
    if (freeNodes(chi).has(s.c)) fail(`χ mentions the new leaf ${s.c}`);
    const h: Hyp = { node: z, f: neg(chi) };
    const B1 = withHyp(b, B, h);
    const n1 = b.step('hyp', [], { tree: B1.j.tree, vars: B1.j.vars, focus: z, hyps: B1.j.hyps, fml: neg(chi) });
    const n2 = b.step('impE', [n1, B1]);
    const n3 = refute(b, s, n2, [h]); // ⊥ at x, hypotheses H with ¬χ at z
    // RAA, inline: LEM χ, and ∨E of χ from χ, and χ from ⊥ with ¬χ.
    const rest = n3.j.hyps.filter((x) => !(x.node === z && sameWFF(x.f, h.f)));
    const a = b.step('lem', [], { tree: n3.j.tree, vars: n3.j.vars, focus: z, hyps: rest, fml: chi });
    const l = b.step('hyp', [], { tree: n3.j.tree, vars: n3.j.vars, focus: z, hyps: rest, fml: chi });
    const r = b.step('botE', [n3], { node: z, fml: chi });
    return b.step('orE', [a, l, r]);
  },
};

const negI: Derived<{ node: number; fml: WFF }> = {
  id: 'negI', name: '¬I', premises: 1, expands: '⊥E to the node (if needed), then →I',
  summary: 'From ⊢ ⊥: ¬φ at a node y of the tree, discharging φ there.',
  build(b, _env, p) {
    const L = b.ext(0), n = need(p.node, 'node'), f = need(p.fml, 'φ');
    if (L.j.concl.k !== 'bot') fail('needs ⊢ ⊥');
    const l1 = L.j.focus === n ? L : b.step('botE', [L], { node: n, fml: BOT });
    const out = b.step('impI', [l1], { fml: f });
    b.note = out.j.note;
    return out;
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
    b.note = hasHyp(L.j.hyps, hn) ? ['discharging ', { f: hn.f, at: n }] : ['nothing discharged'];
    const a = b.step('lem', [], { tree: L.j.tree, vars: L.j.vars, focus: n, hyps: rest, fml: f });
    const l = b.step('hyp', [], { tree: L.j.tree, vars: L.j.vars, focus: n, hyps: rest, fml: f });
    const r = b.step('botE', [L1], { node: n, fml: f });
    return b.step('orE', [a, l, r]);
  },
};

export const DERIVED: Derived<any>[] = [boxI, boxE, diaI, diaE, diaEs, negI, raa];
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
  const note = b.note ? { note: b.note } : {};
  b.added[b.added.length - 1] = { ...b.added[b.added.length - 1],
    macro: { rule: id, cites, params, start: lines.length, ...note } };
  return b.added;
}
