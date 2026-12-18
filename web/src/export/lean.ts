/**
 * Export to Lean (plan §8 step 3, §9.6): a derivation becomes a Lean file whose `Proof` term `lake`
 * checks, against `QML/QML_v14_Export.lean`.
 *
 * * **Contexts are assigned from the theorem upwards**, as Lean's rules dictate: the theorem at the
 *   root; `νI` and `D` put their new branch at the context's next branch number `bd` (Lean's
 *   `Ctx.nu`); `W` keeps the premise's positions in the same order.  So each web node gets its
 *   Lean position where it is first needed, and a line cited from places with different contexts is
 *   written once per context.  Every context is a `Ctx.ofPos` (empty layers at listed positions),
 *   or, when the derivation has variables, a `Ctx.ofEnt` (base entries at each position).
 * * **Variables get their entry numbers the same way** (§9.6): `∀I` and `∃E` make the next entry at
 *   the focus (Lean's `Ctx.addEntry`); `W`'s premise keeps the shortest prefix of each position's
 *   entries that holds its variables.  Bound variables are slots, numbered by depth (`Ctx.sd`).
 * * **A hypothesis is one term on every line**: its context is the smallest it needs (the paths to
 *   its node and to the nodes it mentions, the entries up to the variables it mentions).  `→I`, `∨E`
 *   and `∃E` re-home it to the discharging context first (`Proof.Raw.rehome`).
 * * **Each line is a `def`** stating its context, hypotheses and conclusion; Lean checks the rule
 *   gives exactly that, computing moved, weakened and instantiated formulas.  A term a rule takes is
 *   a `def` of its own (a term line, or `=E`'s `s` and `t`): left inside the rule's arguments, its
 *   symbol is not yet known when Lean unfolds the instance.
 * * Arrows are given as proof terms built from the closure (`Tree.Arrow` constructors), membership
 *   and inclusion as explicit chains or `decide`.
 */
import { isTermLine, type Derivation, type FormulaLine, type Hyp, type Line, type TermLine } from '../core/line';
import { isTheorem, sameCtx } from '../core/line';
import { abstractPair, deepEqual, freeNodes, freeVars, fvar, instVar, isBnd, type Term, type WFF, type WRef }
  from '../core/syntax';
import type { ModalSys } from '../core/system';
import { orECases } from '../rules/connectives';
import { checkDerivation } from '../check/check';

export class ExportError extends Error {}

type Pos = number[];
const pkey = (p: Pos) => p.join('.');
const plit = (p: Pos) => `[${p.join(', ')}]`;
const pslit = (ps: Pos[]) => `[${ps.map(plit).join(', ')}]`;

/* ---------------------------------------------------------------- terms and layout */

/** A Lean term: an atom, an application `(f a …)`, an anonymous constructor `⟨a, …⟩`, or a named
 *  argument `(n := a)`. */
type T = string | { k: 'app'; f: string; a: T[] } | { k: 'anon'; a: T[] } | { k: 'named'; n: string; a: T };
const app = (f: string, ...a: T[]): T => ({ k: 'app', f, a });
const anon = (...a: T[]): T => ({ k: 'anon', a });
const named = (n: string, a: T): T => ({ k: 'named', n, a });

function flat(t: T): string {
  if (typeof t === 'string') return t;
  switch (t.k) {
    case 'app': return `(${[t.f, ...t.a.map(flat)].join(' ')})`;
    case 'anon': return `⟨${t.a.map(flat).join(', ')}⟩`;
    case 'named': return `(${t.n} := ${flat(t.a)})`;
  }
}

const W = 100;
const pad = (n: number) => ' '.repeat(n);

/** Lays a term out within 100 columns, its first line starting at `col` and `reserve` columns
 *  kept free after its last: arguments packed while they fit, then one per line, each laid out in
 *  turn.  `outer`: no parentheses (a `def` body). */
function render(t: T, col: number, outer = false, reserve = 0): string {
  const s = flat(t);
  if (typeof t === 'string') return s;
  if (t.k === 'app' && outer) {
    const inner = s.slice(1, -1);
    if (col + inner.length + reserve <= W) return inner;
  } else if (col + s.length + reserve <= W) return s;
  switch (t.k) {
    case 'named': return `(${t.n} :=\n${pad(col + 2)}${render(t.a, col + 2, false, reserve + 1)})`;
    case 'anon':
      return '⟨' + t.a.map((x, i) => {
        const last = i === t.a.length - 1;
        return (i ? `\n${pad(col + 1)}` : '') + render(x, col + 1, false, last ? reserve + 1 : 1) + (last ? '' : ',');
      }).join('') + '⟩';
    case 'app': {
      const open = outer ? t.f : `(${t.f}`, close = outer ? '' : ')';
      const parts: string[] = [];
      let cur = open, broken = false;
      t.a.forEach((x, i) => {
        const fx = flat(x), end = i === t.a.length - 1 ? close.length + reserve : 0;
        if (!broken && col + cur.length + 1 + fx.length + end <= W) cur += ' ' + fx;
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

/* ---------------------------------------------------------------- arrows */

/** The arrows of a tree of positions with Lean proof terms (`Tree.Arrow` constructors). */
function arrowProofs(ps: Pos[], sys: ModalSys): Map<string, T> {
  const has = new Set(ps.map(pkey));
  const A = new Map<string, T>();
  const key = (a: Pos, b: Pos) => `${pkey(a)}>${pkey(b)}`;
  const byKey = new Map<string, Pos>(ps.map((p) => [pkey(p), p]));
  const H = '⟨_, rfl⟩', FR = '⟨_, rfl, rfl⟩';
  for (const c of ps) {
    if (c.length && has.has(pkey(c.slice(1)))) A.set(key(c.slice(1), c), app('.up', H, H));
    if (sys.T) A.set(key(c, c), app('.refl', 'rfl', H));
  }
  for (let changed = true; changed;) {
    changed = false;
    const list = [...A.keys()].map((k) => k.split('>').map((s) => byKey.get(s)!) as [Pos, Pos]);
    const add = (a: Pos, b: Pos, t: T) => {
      if (!A.has(key(a, b))) { A.set(key(a, b), t); changed = true; }
    };
    for (const [a, b] of list) {
      const ab = A.get(key(a, b))!;
      if (sys.B) add(b, a, app('.symm', 'rfl', FR, ab));
      for (const [c, d] of list) {
        if (sys.Four && pkey(b) === pkey(c)) add(a, d, app('.trans', 'rfl', ab, A.get(key(c, d))!));
        if (sys.Five && pkey(a) === pkey(c)) add(b, d, app('.eucl', 'rfl', FR, ab, A.get(key(c, d))!));
      }
    }
  }
  return A;
}

/* ---------------------------------------------------------------- the exporter */

/** A Lean context: positions (in order), entries per position, branches opened, focus. */
interface LCtx { ps: Pos[]; ents: Record<string, number>; bd: number; focus: Pos }
/** Where a variable is in Lean: an entry of a position. */
type VMap = Map<string, { pos: Pos; idx: number }>;
interface HypDef { name: string; ctx: string; fml: string; order: number; c: LCtx }

const entsOf = (c: LCtx, p: Pos) => c.ents[pkey(p)] ?? 0;
const pairs = (c: LCtx) => `[${c.ps.map((p) => `(${plit(p)}, ${entsOf(c, p)})`).join(', ')}]`;

export interface ExportOptions {
  /** The Lean namespace (a valid identifier part). */
  name: string;
  /** The line to export (default: the last): a formula line.  A theorem gives `theorem_` at
   *  `Ctx.root`; any other line gives `result`, at its own context (its tree, focus and variables)
   *  from its hypotheses at places of that tree (`HypAt`). */
  line?: number;
  /** Include the file header (imports); off when several derivations share a file. */
  header?: boolean;
}

export function exportLean(d: Derivation, o: ExportOptions): string {
  const report = checkDerivation(d);
  const bad = report.findIndex((r) => r.errors.length || r.badCites.length);
  if (bad >= 0) throw new ExportError(`line ${bad + 1} has problems: fix them before exporting`);
  const target = o.line ?? d.lines.length - 1;
  if (target < 0) throw new ExportError('there are no lines');
  if (isTermLine(d.lines[target]))
    throw new ExportError(`line ${target + 1} is a term line: export a formula line`);
  return new Exporter(d).run(target, o);
}

class Exporter {
  private out: string[] = [];
  private ctxNames = new Map<string, string>();
  private fmlNames = new Map<string, string>();
  private hypNames = new Map<string, HypDef>();
  private termNames = new Map<string, string>();
  private occ = new Map<string, string>();
  private arrowMemo = new Map<string, Map<string, T>>();
  private counts = new Map<number, number>();
  /** Contexts with entries (`Ctx.ofEnt`): when the derivation has variables. */
  private ent: boolean;

  constructor(private d: Derivation) {
    this.ent = d.lines.some((L) => L.vars.length > 0);
  }

  run(target: number, o: ExportOptions): string {
    const L = this.d.lines[target] as FormulaLine;
    const thm = isTheorem(L);
    const { c, map, vmap } = this.startCtx(L);
    const last = this.line(target, c, map, vmap);
    const concl = render(this.fml(L.concl, c, map, vmap), 4, false, 3);
    const flags = (['T', 'D', 'B', 'Four', 'Five'] as const).filter((a) => this.d.system[a]);
    const head = o.header === false ? [] : [
      'import QML.QML_v14_Export', '',
      '/-! Exported from the web proof tool (`web/`); checked against `QML_v14_Export`. -/', '',
      'set_option linter.unusedVariables false', '',
    ];
    let tail: string[];
    if (thm) {
      tail = ['/-- ⭐The theorem, at the root, from no hypotheses. -/',
        'def theorem_ : Proof σ Ctx.root []', `    ${concl} :=`, `  ${last}`];
    } else {
      const { ats, body } = this.reseatAll(L, c, map, vmap, last);
      const cn = this.ctx(c);
      tail = [`/-- ⭐Line ${target + 1}, in its own context, from its hypotheses at places of its tree. -/`,
        `def result : Proof σ ${cn} [${ats.join(', ')}]`, `    ${concl} :=`, `  ${render(body, 2, true)}`];
    }
    return [
      ...head,
      `namespace WebExport.${o.name}`, '', 'open V14', '',
      ...this.signature(),
      `/-- The system: K${flags.map((f) => ` + ${f === 'Four' ? '4' : f === 'Five' ? '5' : f}`).join('')}. -/`,
      `scoped instance sys : ModalSys := {${flags.map((f) => ` ${f} := true`).join(',')} }`, '',
      ...this.out, '',
      ...tail, '',
      `end WebExport.${o.name}`, '',
    ].join('\n');
  }

  /** The exported line's own Lean context: the root at `[]`, each further node a new branch of its
   *  parent's position (as `νI` would open it), each variable the next entry at its node's. */
  private startCtx(L: FormulaLine): { c: LCtx; map: Map<number, Pos>; vmap: VMap } {
    const map = new Map<number, Pos>([[0, []]]);
    const ps: Pos[] = [[]];
    let bd = 0;
    for (let rest = L.tree.filter((n) => n !== 0); rest.length;) {
      const n = rest.find((x) => map.has(this.d.registry[x] as number));
      if (n === undefined) throw new ExportError('internal: the line\'s tree is not rooted at node 0');
      const p = [bd++, ...map.get(this.d.registry[n] as number)!];
      map.set(n, p);
      ps.unshift(p);
      rest = rest.filter((x) => x !== n);
    }
    const ents: Record<string, number> = {};
    const vmap: VMap = new Map();
    for (const x of L.vars) {
      const pos = map.get(this.d.variables[x].node)!, idx = ents[pkey(pos)] ?? 0;
      ents[pkey(pos)] = idx + 1;
      vmap.set(x, { pos, idx });
    }
    return { c: { ps, ents, bd, focus: map.get(L.focus)! }, map, vmap };
  }

  /** The line's hypotheses as `HypAt`s (`a0`, `a1`, …), and the proof `last` re-seated onto them:
   *  each internal hypothesis (at its smallest context) moved to its place of the tree, last first,
   *  so the list ends as `[a0, a1, …]` (`Proof.Raw.reseat`). */
  private reseatAll(L: FormulaLine, c: LCtx, map: Map<number, Pos>, vmap: VMap, last: string):
    { ats: string[]; body: T } {
    const cn = this.ctx(c);
    const pairsH = L.hyps.map((h) => ({ h, d: this.hyp(h, map, vmap) })).sort((a, b) => a.d.order - b.d.order)
      .filter((x, i, xs) => xs.findIndex((y) => y.d.name === x.d.name) === i);
    const ats = pairsH.map(({ h }, j) => {
      const at: LCtx = { ...c, focus: map.get(h.node)! }, an = this.ctx(at);
      const g = `g${j}`;
      this.out.push(`def ${g} : WFF σ ${an} :=\n  ${render(this.fml(h.f, at, map, vmap), 2, true)}`);
      this.out.push(`/-- Hypothesis ${j + 1}, at node ${h.node}. -/\n` +
        `def a${j} : HypAt σ ${cn} := ⟨${plit(at.focus)}, ${an}.here, ${g}⟩`);
      return { name: `a${j}`, at, an };
    });
    const k = pairsH.length;
    let body: T = last;
    // Before step j the list is [a_{j+1}, …, a_{k-1}, h_0, …, h_j]; after it, [a_j, …, h_{j-1}].
    for (let j = k - 1; j >= 0; j--) {
      const hj = pairsH[j].d, A = ats[j];
      const as = ats.slice(j + 1).map((a) => `${a.name}.toHyp`);
      const hsBefore = pairsH.slice(0, j + 1).map((x) => x.d.name), hsAfter = hsBefore.slice(0, j);
      const before = [...as, ...hsBefore], after = [...as, ...hsAfter];
      let hin: T = app('HypsIn.nil', cn);
      for (let i = after.length - 1; i >= 0; i--) {
        const h = i < as.length ? null : pairsH[i - as.length].d;
        hin = app('HypsIn.cons', hin, h ? this.inT(h.ctx, h.c, cn, c) : app('Ctx.atPos_in', '_', '_', '_'));
      }
      body = app('Proof.Raw.reseat', `(Γ := ${cn})`, `(Δ := ${hj.ctx})`, `(ψ := ${hj.fml})`,
        `(φ := ${A.name}.fml)`, `(H := [${after.join(', ')}])`,
        this.incT(hj.ctx, hj.c, A.an, A.at), app('Ctx.atPos_in', '_', '_', '_'), 'rfl', hin,
        this.subOr(before, hj.name, after), body);
    }
    return { ats: ats.map((a) => a.name), body };
  }

  /** The signature: relation symbols `Sym`, function symbols `Fun`, with their arities. */
  private signature(): string[] {
    const { rels, funcs } = this.d.signature;
    const nullary = rels.every((r) => r.arity === 0);
    const out = [
      `/-- The relation symbols${nullary ? ' (all nullary)' : ''}. -/`,
      `inductive Sym where${rels.map((r) => `\n  | «${r.name}»`).join('')}\n  deriving DecidableEq`, '',
    ];
    if (funcs.length) {
      out.push('/-- The function symbols. -/',
        `inductive Fun where${funcs.map((f) => `\n  | «${f.name}»`).join('')}\n  deriving DecidableEq`, '');
    }
    out.push('def σ : Signature where',
      `  FuncSyms := ${funcs.length ? 'Fun' : 'Empty'}`, '  RelSyms := Sym',
      funcs.length ? `  funcArity := fun${funcs.map((f) => `\n    | .«${f.name}» => ${f.arity}`).join('')}`
        : '  funcArity := Empty.elim',
      nullary ? '  relArity := fun _ => 0' : `  relArity := fun${rels.map((r) => `\n    | .«${r.name}» => ${r.arity}`).join('')}`,
      '');
    return out;
  }

  /* -------------------------------------------------------------- names */

  private ctx(c: LCtx): string {
    const k = this.ent ? `${pairs(c)}|${c.bd}|${plit(c.focus)}` : `${pslit(c.ps)}|${c.bd}|${plit(c.focus)}`;
    let n = this.ctxNames.get(k);
    if (!n) {
      n = `c${this.ctxNames.size}`;
      this.ctxNames.set(k, n);
      const t = this.ent ? app('Ctx.ofEnt', pairs(c), String(c.bd), plit(c.focus), '(by decide)', '(by decide)')
        : app('Ctx.ofPos', pslit(c.ps), String(c.bd), plit(c.focus), '(by decide)', '(by decide)');
      this.out.push(`def ${n} : Ctx :=\n  ${render(t, 2, true)}`);
    }
    return n;
  }

  /** `Δ.Inc Γ` for contexts (named) of these shapes (same focus). */
  private incT(dn: string, from: LCtx, gn: string, to: LCtx): T {
    return this.ent
      ? app('Ctx.inc_of_ofEnt', `(Δ := ${dn})`, `(Γ := ${gn})`, `(ps := ${pairs(from)})`, `(ps' := ${pairs(to)})`,
        'rfl', 'rfl', 'rfl', 'rfl')
      : app('Ctx.inc_of_ofPos', `(Δ := ${dn})`, `(Γ := ${gn})`, `(ps := ${pslit(from.ps)})`, `(ps' := ${pslit(to.ps)})`,
        'rfl', 'rfl', 'rfl', '(by decide)');
  }
  /** `Δ.In Γ`. */
  private inT(dn: string, from: LCtx, gn: string, to: LCtx): T {
    return this.ent
      ? app('Ctx.in_of_ofEnt', `(Δ := ${dn})`, `(Γ := ${gn})`, `(ps := ${pairs(from)})`, `(ps' := ${pairs(to)})`,
        'rfl', 'rfl', 'rfl')
      : app('Ctx.in_of_ofPos', `(Δ := ${dn})`, `(Γ := ${gn})`, `(ps := ${pslit(from.ps)})`, `(ps' := ${pslit(to.ps)})`,
        'rfl', 'rfl', '(by decide)');
  }

  private arrows(ps: Pos[]): Map<string, T> {
    const k = pslit(ps);
    let A = this.arrowMemo.get(k);
    if (!A) { A = arrowProofs(ps, this.d.system); this.arrowMemo.set(k, A); }
    return A;
  }
  private arrow(ps: Pos[], a: Pos, b: Pos): T {
    const t = this.arrows(ps).get(`${pkey(a)}>${pkey(b)}`);
    if (!t) throw new ExportError(`no arrow ${plit(a)} → ${plit(b)} in the Lean tree ${pslit(ps)}`);
    return t;
  }

  /* -------------------------------------------------------------- formulas and terms */

  /** A web term, `binders` the positions of the quantifiers around it (outermost first). */
  private term(t: Term, vmap: VMap, binders: Pos[]): T {
    switch (t.k) {
      case 'var': {
        if (t.v.steps.length) throw new ExportError('addresses with steps are exported from stage 3, step 5');
        const r = t.v.root;
        if ('free' in r) {
          const v = vmap.get(r.free);
          if (!v) throw new ExportError(`internal: ${r.free} has no Lean entry here`);
          return app('.var', app('.root', `⟨${plit(v.pos)}, .free ${v.idx}⟩`), '⟨rfl, rfl⟩');
        }
        const d = binders.length - 1 - r.bnd;
        if (d < 0) throw new ExportError('internal: an unbound variable');
        return app('.var', app('.root', `⟨${plit(binders[d])}, .bnd ${d}⟩`), '⟨rfl, rfl⟩');
      }
      case 'func': {
        let f: T = app('.F', `⟨Fun.«${t.f}», rfl⟩`);
        for (const a of t.args) f = app('.eval', f, this.term(a, vmap, binders));
        return app('.func', f);
      }
      default: throw new ExportError(`terms of the form ${t.k} come with stage 3`);
    }
  }

  /** A web formula at a Lean context, nodes through `map`, variables through `vmap`; `binders0` the
   *  positions of quantifiers already around it (for `=E`'s abstraction). */
  private fml(f: WFF, c: LCtx, map: Map<number, Pos>, vmap: VMap, binders0: Pos[] = []): T {
    const go = (g: WFF, ps: Pos[], bd: number, focus: Pos, bound: Pos[], binders: Pos[]): T => {
      const ref = (r: WRef): Pos => {
        if (isBnd(r)) return bound[r.bnd];
        const p = map.get(r.free);
        if (!p) throw new ExportError(`node ${r.free} has no Lean position here`);
        return p;
      };
      switch (g.k) {
        case 'atom': {
          let r: T = app('.R', `⟨Sym.«${g.r}», rfl⟩`);
          for (const a of g.args) r = app('.eval', r, this.term(a, vmap, binders));
          return app('.atom', r);
        }
        case 'eq': return app('.eq', this.term(g.a, vmap, binders), this.term(g.b, vmap, binders));
        case 'top': return '.top';
        case 'bot': return '.bot';
        case 'and': case 'or': case 'imp':
          return app(`.${g.k}`, go(g.a, ps, bd, focus, bound, binders), go(g.b, ps, bd, focus, bound, binders));
        case 'all': case 'ex':
          if (g.ty.k !== 'base') throw new ExportError('quantifiers at other types are exported from stage 3, step 5');
          return app(`.${g.k}`, '.base', '.base', go(g.b, ps, bd, focus, bound, [...binders, focus]));
        case 'nu': {
          const m = ref(g.m), nw = [bd, ...m];
          return app('.nu', plit(m), '⟨_, rfl⟩', go(g.b, [nw, ...ps], bd + 1, focus, [nw, ...bound], binders));
        }
        case 'goto': {
          const t = ref(g.t);
          return app('.goto', plit(t), this.arrow(ps, focus, t), go(g.b, ps, bd, t, bound, binders));
        }
        default: throw new ExportError(`${g.k} comes with a later stage`);
      }
    };
    return go(f, c.ps, c.bd, c.focus, [], binders0);
  }

  /** A term a rule takes, as a `def` of its own at context `c`. */
  private termDef(t: Term, c: LCtx, vmap: VMap): string {
    const cn = this.ctx(c), body = this.term(t, vmap, []);
    const k = `${cn}|${flat(body)}`;
    let n = this.termNames.get(k);
    if (!n) {
      n = `t${this.termNames.size}`;
      this.termNames.set(k, n);
      this.out.push(`def ${n} : Term σ ${cn}.toView .base :=\n  ${render(body, 2, true)}`);
    }
    return n;
  }

  /** A hypothesis's one Lean term: at the smallest context it needs. */
  private hyp(h: Hyp, map: Map<number, Pos>, vmap: VMap): HypDef {
    const nodes = [h.node, ...freeNodes(h.f)];
    const ps: Pos[] = [];
    const seen = new Set<string>();
    for (const n of nodes) {
      const p = map.get(n);
      if (!p) throw new ExportError(`node ${n} has no Lean position here`);
      for (let k = 0; k <= p.length; k++) {
        const q = p.slice(k);
        if (!seen.has(pkey(q))) { seen.add(pkey(q)); ps.push(q); }
      }
    }
    ps.sort((a, b) => b.length - a.length || pkey(a).localeCompare(pkey(b)));
    const ents: Record<string, number> = {};
    for (const x of freeVars(h.f)) {
      const v = vmap.get(x);
      if (!v) throw new ExportError(`internal: ${x} has no Lean entry here`);
      ents[pkey(v.pos)] = Math.max(ents[pkey(v.pos)] ?? 0, v.idx + 1);
    }
    const bd = Math.max(-1, ...ps.flat()) + 1;
    const c: LCtx = { ps, ents, bd, focus: map.get(h.node)! };
    const cn = this.ctx(c);
    const body = this.fml(h.f, c, map, vmap);
    const fk = `${cn}|${flat(body)}`;
    let fn = this.fmlNames.get(fk);
    if (!fn) {
      fn = `f${this.fmlNames.size}`;
      this.fmlNames.set(fk, fn);
      this.out.push(`def ${fn} : WFF σ ${cn} :=\n  ${render(body, 2, true)}`);
    }
    let hn = this.hypNames.get(fk);
    if (!hn) {
      hn = { name: `h${this.hypNames.size}`, ctx: cn, fml: fn, order: this.hypNames.size, c };
      this.hypNames.set(fk, hn);
      this.out.push(`def ${hn.name} : Hyp σ := ⟨${cn}, ${fn}⟩`);
    }
    return hn;
  }

  private hypList(L: FormulaLine, map: Map<number, Pos>, vmap: VMap) {
    return L.hyps.map((h) => this.hyp(h, map, vmap)).sort((a, b) => a.order - b.order)
      .filter((h, i, xs) => xs.findIndex((y) => y.name === h.name) === i);
  }

  /* -------------------------------------------------------------- proofs of lists */

  private mem(k: number): T {
    let t: T = 'List.mem_cons_self';
    for (let i = 0; i < k; i++) t = app('List.mem_cons_of_mem', '_', t);
    return t;
  }
  /** `∀ x ∈ xs, x ∈ ys`, the lists given by hypothesis names. */
  private sub(xs: string[], ys: string[]): T {
    let t: T = '(fun _ h => by cases h)';
    for (let i = xs.length - 1; i >= 0; i--) {
      const k = ys.indexOf(xs[i]);
      if (k < 0) throw new ExportError(`internal: ${xs[i]} is not among ${ys.join(', ')}`);
      t = app('List.forall_mem_cons.mpr', anon(this.mem(k), t));
    }
    return t;
  }
  /** `∀ x ∈ xs, x = special ∨ x ∈ ys`. */
  private subOr(xs: string[], special: string, ys: string[]): T {
    let t: T = '(fun _ h => by cases h)';
    for (let i = xs.length - 1; i >= 0; i--) {
      const one: T = xs[i] === special ? app('Or.inl', 'rfl') : app('Or.inr', this.mem(ys.indexOf(xs[i])));
      if (xs[i] !== special && ys.indexOf(xs[i]) < 0) throw new ExportError(`internal: ${xs[i]} is not among ${ys.join(', ')}`);
      t = app('List.forall_mem_cons.mpr', anon(one, t));
    }
    return t;
  }
  /** `HypsIn hs Γ`, `Γ` (named `g`) of shape `to`. */
  private hypsIn(hs: HypDef[], g: string, to: LCtx): T {
    let t: T = app('HypsIn.nil', g);
    for (let i = hs.length - 1; i >= 0; i--) t = app('HypsIn.cons', t, this.inT(hs[i].ctx, hs[i].c, g, to));
    return t;
  }

  /* -------------------------------------------------------------- lines */

  /** The variables of line `L` placed by `vmap` (all must be). */
  private restrict(L: Line, vmap: VMap, i: number): VMap {
    const out: VMap = new Map();
    for (const x of L.vars) {
      const v = vmap.get(x);
      if (!v) throw new ExportError(`internal: variable ${x} of line ${i + 1} has no Lean entry`);
      out.set(x, v);
    }
    return out;
  }

  /** A context with a new entry at the focus for `y` (Lean's `Ctx.addEntry`). */
  private addEntry(c: LCtx, vmap: VMap, y: string): [LCtx, VMap] {
    const idx = entsOf(c, c.focus);
    return [{ ...c, ents: { ...c.ents, [pkey(c.focus)]: idx + 1 } }, new Map([...vmap, [y, { pos: c.focus, idx }]])];
  }

  /** The occurrence key and its `def` name, or the name already made. */
  private occName(i: number, c: LCtx, map: Map<number, Pos>, vmap: VMap): { key: string; known?: string } {
    const L = this.d.lines[i];
    const mine = [...map].filter(([n]) => L.tree.includes(n)).sort((a, b) => a[0] - b[0]);
    const key = `${i}|${pairs(c)}|${c.bd}|${plit(c.focus)}|${JSON.stringify(mine)}|${JSON.stringify([...vmap].sort())}`;
    for (const n of L.tree) if (!map.has(n)) throw new ExportError(`internal: node ${n} of line ${i + 1} has no position`);
    return { key, known: this.occ.get(key) };
  }
  private newName(i: number, key: string): string {
    const k = (this.counts.get(i) ?? 0) + 1;
    this.counts.set(i, k);
    const name = `l${i + 1}${k > 1 ? `_${k}` : ''}`;
    this.occ.set(key, name);
    return name;
  }

  /** Term line `i` at Lean context `c`: the name of its `def`.  `Wt` is the premise itself, written at
   *  the larger context (a term line has no hypotheses, so it is written wherever it is used). */
  private termLine(i: number, c: LCtx, map: Map<number, Pos>, vmap0: VMap): string {
    const L = this.d.lines[i] as TermLine;
    const vmap = this.restrict(L, vmap0, i);
    if (L.rule === 'Wt') return this.termLine(L.cites[0], c, map, vmap);
    const { key, known } = this.occName(i, c, map, vmap);
    if (known) return known;
    const cn = this.ctx(c);
    let body: T;
    switch (L.rule) {
      case 'var': body = this.term(L.term, vmap, []); break;
      case 'fn': {
        let f: T = app('.F', `⟨Fun.«${L.params.f as string}», rfl⟩`);
        for (const a of L.cites) f = app('.eval', f, this.termLine(a, c, map, vmap));
        body = app('.func', f);
        break;
      }
      default: throw new ExportError(`line ${i + 1}: term rule ${L.rule} cannot be exported`);
    }
    const name = this.newName(i, key);
    this.out.push(`/-- Line ${i + 1} (${L.rule}), a term. -/\ndef ${name} : Term σ ${cn}.toView .base :=\n  ${render(body, 2, true)}`);
    return name;
  }

  /** Line `i` at Lean context `c` with nodes placed by `map`, variables by `vmap`: its `def`'s name. */
  private line(i: number, c: LCtx, map: Map<number, Pos>, vmap0: VMap): string {
    if (isTermLine(this.d.lines[i])) return this.termLine(i, c, map, vmap0);
    const L = this.d.lines[i] as FormulaLine;
    const vmap = this.restrict(L, vmap0, i);
    const { key, known } = this.occName(i, c, map, vmap);
    if (known) return known;

    const P = (k: number) => this.d.lines[L.cites[k]] as FormulaLine;
    const at = (focusNode: number): LCtx => ({ ...c, focus: map.get(focusNode)! });
    const same = (k: number) => this.line(L.cites[k], at(this.d.lines[L.cites[k]].focus), map, vmap);
    const hl = this.hypList(L, map, vmap);
    const names = hl.map((h) => h.name);
    const cn = this.ctx(c);
    let body: T;

    // Re-homing the hypothesis φ at the focus of the premise context `pc` before →I, ∨E, ∃E discharge it.
    const rehome = (k: number, phi: WFF, prem: string, pc: LCtx = c, pv: VMap = vmap) => {
      const pcn = this.ctx(pc);
      const h = this.hyp({ node: L.focus, f: phi }, map, pv);
      const pn = this.hypList(P(k), map, pv).map((x) => x.name);
      return app('Proof.Raw.rehome', `(Γ := ${pcn})`, `(Δ := ${h.ctx})`, `(ψ := ${h.fml})`, this.incT(h.ctx, h.c, pcn, pc),
        'rfl', this.hypsIn(hl, pcn, pc), this.subOr(pn, h.name, names), prem);
    };

    switch (L.rule) {
      case 'hyp': {
        const h = this.hyp({ node: L.focus, f: L.concl }, map, vmap);
        body = app('.ax', `(Γ := ${cn})`, `(Γ' := ${h.ctx})`, `(ψ := ${h.fml})`, this.mem(names.indexOf(h.name)),
          this.incT(h.ctx, h.c, cn, c));
        break;
      }
      case 'topI': body = '.top_intro'; break;
      case 'lem': {
        if (L.concl.k !== 'or') throw new ExportError('internal: LEM');
        body = app('.lem', '(σ := σ)', `(Γ := ${cn})`, this.fml(L.concl.a, c, map, vmap));
        break;
      }
      case 'W': {
        const Q = P(0);
        const qv = this.restrict(Q, vmap, L.cites[0]);
        const ents: Record<string, number> = {};
        for (const { pos, idx } of qv.values()) ents[pkey(pos)] = Math.max(ents[pkey(pos)] ?? 0, idx + 1);
        const Pc: LCtx = { ...c, ps: c.ps.filter((p) => Q.tree.some((n) => pkey(map.get(n)!) === pkey(p))), ents };
        const prem = this.line(L.cites[0], Pc, map, qv);
        const ph = this.hypList(Q, map, qv), pn = ph.map((x) => x.name);
        const pcn = this.ctx(Pc);
        body = app('.use', this.incT(pcn, Pc, cn, c), this.hypsIn(ph, pcn, Pc),
          app('Proof.Raw.supply', this.sub(pn, names)), prem);
        break;
      }
      case 'andI': body = app('.and_intro', same(0), same(1)); break;
      case 'andE1': body = app('.and_elim1', same(0)); break;
      case 'andE2': body = app('.and_elim2', same(0)); break;
      case 'orI1': {
        if (L.concl.k !== 'or') throw new ExportError('internal: ∨I');
        body = app('.or_intro1', `(Γ := ${cn})`, this.fml(L.concl.b, c, map, vmap), same(0));
        break;
      }
      case 'orI2': {
        if (L.concl.k !== 'or') throw new ExportError('internal: ∨I');
        body = app('.or_intro2', `(Γ := ${cn})`, this.fml(L.concl.a, c, map, vmap), same(0));
        break;
      }
      case 'orE': {
        const order = orECases(L.cites.map((x) => this.d.lines[x] as FormulaLine));
        if (typeof order === 'string') throw new ExportError(`line ${i + 1}: ${order}`);
        const [mj, lf, rt] = order, maj = P(mj).concl;
        if (maj.k !== 'or') throw new ExportError('internal: ∨E');
        body = app('.or_elim', same(mj), rehome(lf, maj.a, same(lf)), rehome(rt, maj.b, same(rt)));
        break;
      }
      case 'impI': {
        if (L.concl.k !== 'imp') throw new ExportError('internal: →I');
        body = app('.imp_intro', rehome(0, L.concl.a, same(0)));
        break;
      }
      case 'impE': {
        const [a, b] = [P(0), P(1)];
        const majFirst = a.concl.k === 'imp' && sameCtx(a, b) && deepEqual(a.concl.a, b.concl);
        body = majFirst ? app('.imp_elim', same(0), same(1)) : app('.imp_elim', same(1), same(0));
        break;
      }
      case 'botE':
        body = app('.bot_elim', `(Γ := ${cn})`, `(Γ' := ${this.ctx(at(P(0).focus))})`, 'rfl',
          this.fml(L.concl, c, map, vmap), same(0));
        break;
      case 'nuI': case 'D': {
        const leaf = L.params.leaf as number, m = this.d.registry[leaf] as number;
        const nw = [c.bd, ...map.get(m)!];
        const map2 = new Map(map);
        map2.set(leaf, nw);
        const Pc: LCtx = { ps: [nw, ...c.ps], ents: c.ents, bd: c.bd + 1, focus: c.focus };
        const prem = this.line(L.cites[0], Pc, map2, vmap);
        body = L.rule === 'nuI' ? app('.nu_intro', prem)
          : app('.D_open', 'rfl', `(m := ${plit(map.get(m)!)})`, '⟨_, rfl⟩', prem);
        break;
      }
      case 'nuE': {
        const Pl = P(0);
        if (Pl.concl.k !== 'nu' || isBnd(Pl.concl.m)) throw new ExportError('internal: νE');
        const m = map.get(Pl.concl.m.free)!, l = map.get(L.params.target as number)!;
        body = app('.nu_elim', `(l := ${plit(l)})`, this.arrow(c.ps, m, l), same(0));
        break;
      }
      case 'gotoI': {
        const t = map.get(P(0).focus)!;
        body = app('.goto_intro', `(t := ${plit(t)})`, named('ha', this.arrow(c.ps, c.focus, t)), same(0));
        break;
      }
      case 'gotoE': {
        const from = map.get(P(0).focus)!;
        body = app('.goto_elim', `(t := ${plit(c.focus)})`, named('ha', this.arrow(c.ps, from, c.focus)), same(0));
        break;
      }
      case 'allI': {
        const [Pc, pv] = this.addEntry(c, vmap, L.params.x as string);
        body = app('.all_intro', this.line(L.cites[0], Pc, map, pv));
        break;
      }
      case 'allE': case 'exI': {
        const t = L.params.term ? this.termDef(L.params.term as Term, c, vmap) : this.termLine(L.cites[1], c, map, vmap);
        body = app(L.rule === 'allE' ? '.all_elim' : '.ex_intro', t, same(0));
        break;
      }
      case 'eqI':
        body = app('.eq_intro', L.params.term ? this.termDef(L.params.term as Term, c, vmap)
          : this.termLine(L.cites[0], c, map, vmap));
        break;
      case 'exE': {
        // The ∃ line has the fewer variables; the other adds the eigenvariable y at the focus.
        const [a, b] = [P(0), P(1)];
        const [mk, nk] = a.concl.k === 'ex' && a.vars.length < b.vars.length ? [0, 1] : [1, 0];
        const M = P(mk), N = P(nk);
        if (M.concl.k !== 'ex') throw new ExportError('internal: ∃E');
        const y = N.vars.find((v) => !M.vars.includes(v))!;
        const [Pc, pv] = this.addEntry(c, vmap, y);
        const prem = this.line(L.cites[nk], Pc, map, pv);
        body = app('.ex_elim', same(mk), rehome(nk, instVar(M.concl.b, fvar(y)), prem, Pc, pv));
        break;
      }
      case 'eqE': {
        const [a, b] = [P(0), P(1)];
        let found: [number, number, WFF] | null = null;
        for (const [ek, lk] of [[0, 1], [1, 0]] as const) {
          const E = [a, b][ek].concl, Lp = [a, b][lk].concl;
          if (E.k !== 'eq') continue;
          const phi = abstractPair(Lp, L.concl, E.a, E.b);
          if (phi && deepEqual(instVar(phi, E.a), Lp)) { found = [ek, lk, phi]; break; }
        }
        if (!found) throw new ExportError('internal: =E');
        const [ek, lk, phi] = found, E = P(ek).concl as { k: 'eq'; a: Term; b: Term };
        const pn = `p${this.fmlNames.size}`;
        this.fmlNames.set(`phi|${pn}`, pn);
        this.out.push(`def ${pn} : WFF σ (${cn}.bind .base .base) :=\n  ` +
          render(this.fml(phi, c, map, vmap, [c.focus]), 2, true));
        body = app('.eq_elim', `(φ := ${pn})`, this.termDef(E.a, c, vmap), this.termDef(E.b, c, vmap), same(ek), same(lk));
        break;
      }
      default: throw new ExportError(`line ${i + 1}: rule ${L.rule} cannot be exported yet`);
    }

    const name = this.newName(i, key);
    const concl = this.fml(L.concl, c, map, vmap);
    const ty = `Proof.Raw σ ${cn} [${names.join(', ')}]`;
    this.out.push(`/-- Line ${i + 1} (${L.rule}). -/\ndef ${name} : ${ty}\n    ${render(concl, 4, false, 3)} :=\n  ${render(body, 2, true)}`);
    return name;
  }
}
