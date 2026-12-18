/**
 * Export to Lean (plan §8 step 3): a derivation becomes a Lean file whose `Proof` term `lake`
 * checks, against `QML/QML_v14_Export.lean`.
 *
 * * **Contexts are assigned from the theorem upwards**, as Lean's rules dictate: the theorem at the
 *   root; `νI` and `D` put their new branch at the context's next branch number `bd` (Lean's
 *   `Ctx.nu`); `W` keeps the premise's positions in the same order.  So each web node gets its
 *   Lean position where it is first needed, and a line cited from places with different contexts is
 *   written once per context.  Every context is a `Ctx.ofPos` (empty layers at listed positions).
 * * **A hypothesis is one term on every line**: its context is the smallest it needs (the paths to
 *   its node and to the nodes it mentions).  `→I` and `∨E` re-home it to the discharging context
 *   first (`Proof.Raw.rehome`).
 * * **Each line is a `def`** stating its context, hypotheses and conclusion; Lean checks the rule
 *   gives exactly that, computing moved formulas (`νE`) and weakened ones (hypotheses).
 * * Arrows are given as proof terms built from the closure (`Tree.Arrow` constructors), membership
 *   and inclusion as explicit chains or `decide`.
 */
import { isTermLine, type Derivation, type FormulaLine, type Hyp } from '../core/line';
import { isTheorem, sameCtx } from '../core/line';
import { freeNodes, isBnd, type WFF, type WRef } from '../core/syntax';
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

interface LCtx { ps: Pos[]; bd: number; focus: Pos }
interface HypDef { name: string; ctx: string; fml: string; order: number; ps: Pos[] }

/** `Δ.Inc Γ` for stage-1 contexts (named) with these positions (same focus). */
const incT = (d: string, from: Pos[], g: string, to: Pos[]): T =>
  app('Ctx.inc_of_ofPos', `(Δ := ${d})`, `(Γ := ${g})`, `(ps := ${pslit(from)})`, `(ps' := ${pslit(to)})`, 'rfl',
    'rfl', 'rfl', '(by decide)');
/** `Δ.In Γ` for stage-1 contexts (named) with these positions. */
const inT = (d: string, from: Pos[], g: string, to: Pos[]): T =>
  app('Ctx.in_of_ofPos', `(Δ := ${d})`, `(Γ := ${g})`, `(ps := ${pslit(from)})`, `(ps' := ${pslit(to)})`, 'rfl',
    'rfl', '(by decide)');

export interface ExportOptions {
  /** The Lean namespace (a valid identifier part). */
  name: string;
  /** The line to export (default: the last); it must be a theorem. */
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
  if (!isTheorem(d.lines[target])) throw new ExportError(`line ${target + 1} is not a theorem (the root alone, no hypotheses)`);
  if (d.signature.funcs.length || d.signature.rels.some((r) => r.arity))
    throw new ExportError('the export covers stage 1 so far: nullary relation symbols only');
  if (d.lines.some((L) => isTermLine(L) || L.vars.length))
    throw new ExportError('the export covers stage 1 so far: no variables or term lines');
  return new Exporter(d).run(target, o);
}

class Exporter {
  private out: string[] = [];
  private ctxNames = new Map<string, string>();
  private fmlNames = new Map<string, string>();
  private hypNames = new Map<string, HypDef>();
  private occ = new Map<string, string>();
  private arrowMemo = new Map<string, Map<string, T>>();
  private counts = new Map<number, number>();

  /** Formula lines only: `exportLean` refuses term lines. */
  private lines: FormulaLine[];

  constructor(private d: Derivation) {
    this.lines = d.lines as FormulaLine[];
  }

  run(target: number, o: ExportOptions): string {
    const root: LCtx = { ps: [[]], bd: 0, focus: [] };
    const last = this.line(target, root, new Map([[0, []]]));
    const concl = this.fml(this.lines[target].concl, root, new Map([[0, []]]));
    const rels = this.d.signature.rels.map((r) => r.name);
    const flags = (['T', 'D', 'B', 'Four', 'Five'] as const).filter((a) => this.d.system[a]);
    const head = o.header === false ? [] : [
      'import QML.QML_v14_Export', '',
      '/-! Exported from the QML V14 web tool (`web/`); checked against `QML_v14_Export`. -/', '',
      'set_option linter.unusedVariables false', '',
    ];
    return [
      ...head,
      `namespace WebExport.${o.name}`, '', 'open V14', '',
      '/-- The relation symbols (all nullary). -/',
      `inductive Sym where${rels.map((r) => `\n  | «${r}»`).join('')}\n  deriving DecidableEq`, '',
      'def σ : Signature where',
      '  FuncSyms := Empty', '  RelSyms := Sym', '  funcArity := Empty.elim', '  relArity := fun _ => 0', '',
      `/-- The system: K${flags.map((f) => ` + ${f === 'Four' ? '4' : f === 'Five' ? '5' : f}`).join('')}. -/`,
      `scoped instance sys : ModalSys := {${flags.map((f) => ` ${f} := true`).join(',')} }`, '',
      ...this.out, '',
      '/-- ⭐The theorem, at the root, from no hypotheses. -/',
      'def theorem_ : Proof σ Ctx.root []',
      `    ${render(concl, 4, false, 3)} :=`,
      `  ${last}`, '',
      `end WebExport.${o.name}`, '',
    ].join('\n');
  }

  /* -------------------------------------------------------------- names */

  private ctx(c: LCtx): string {
    const k = `${pslit(c.ps)}|${c.bd}|${plit(c.focus)}`;
    let n = this.ctxNames.get(k);
    if (!n) {
      n = `c${this.ctxNames.size}`;
      this.ctxNames.set(k, n);
      this.out.push(`def ${n} : Ctx :=\n  ${render(app('Ctx.ofPos', pslit(c.ps), String(c.bd), plit(c.focus), '(by decide)',
        '(by decide)'), 2, true)}`);
    }
    return n;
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

  /** A web formula at a Lean context, nodes through `map`. */
  private fml(f: WFF, c: LCtx, map: Map<number, Pos>): T {
    const go = (g: WFF, ps: Pos[], bd: number, focus: Pos, bound: Pos[]): T => {
      const ref = (r: WRef): Pos => {
        if (isBnd(r)) return bound[r.bnd];
        const p = map.get(r.free);
        if (!p) throw new ExportError(`node ${r.free} has no Lean position here`);
        return p;
      };
      switch (g.k) {
        case 'atom': return app('.atom', app('.R', `⟨Sym.«${g.r}», rfl⟩`));
        case 'top': return '.top';
        case 'bot': return '.bot';
        case 'and': case 'or': case 'imp': return app(`.${g.k}`, go(g.a, ps, bd, focus, bound), go(g.b, ps, bd, focus, bound));
        case 'nu': {
          const m = ref(g.m), nw = [bd, ...m];
          return app('.nu', plit(m), '⟨_, rfl⟩', go(g.b, [nw, ...ps], bd + 1, focus, [nw, ...bound]));
        }
        case 'goto': {
          const t = ref(g.t);
          return app('.goto', plit(t), this.arrow(ps, focus, t), go(g.b, ps, bd, t, bound));
        }
        default: throw new ExportError(`${g.k} is not in stage 1`);
      }
    };
    return go(f, c.ps, c.bd, c.focus, []);
  }

  /** A hypothesis's one Lean term: at the smallest context it needs. */
  private hyp(h: Hyp, map: Map<number, Pos>): HypDef {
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
    const bd = Math.max(-1, ...ps.flat()) + 1;
    const c: LCtx = { ps, bd, focus: map.get(h.node)! };
    const cn = this.ctx(c);
    const body = this.fml(h.f, c, map);
    const fk = `${cn}|${flat(body)}`;
    let fn = this.fmlNames.get(fk);
    if (!fn) {
      fn = `f${this.fmlNames.size}`;
      this.fmlNames.set(fk, fn);
      this.out.push(`def ${fn} : WFF σ ${cn} :=\n  ${render(body, 2, true)}`);
    }
    let hn = this.hypNames.get(fk);
    if (!hn) {
      hn = { name: `h${this.hypNames.size}`, ctx: cn, fml: fn, order: this.hypNames.size, ps };
      this.hypNames.set(fk, hn);
      this.out.push(`def ${hn.name} : Hyp σ := ⟨${cn}, ${fn}⟩`);
    }
    return hn;
  }

  private hypList(L: FormulaLine, map: Map<number, Pos>) {
    return L.hyps.map((h) => this.hyp(h, map)).sort((a, b) => a.order - b.order)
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
  /** `HypsIn hs Γ` for stage-1 contexts, `Γ` (named `g`) with positions `to`. */
  private hypsIn(hs: HypDef[], g: string, to: Pos[]): T {
    let t: T = app('HypsIn.nil', g);
    for (let i = hs.length - 1; i >= 0; i--) t = app('HypsIn.cons', t, inT(hs[i].ctx, hs[i].ps, g, to));
    return t;
  }

  /* -------------------------------------------------------------- lines */

  /** Line `i` at Lean context `c` with nodes placed by `map`: the name of its `def`. */
  private line(i: number, c: LCtx, map: Map<number, Pos>): string {
    const L = this.lines[i];
    const mine = new Map([...map].filter(([n]) => L.tree.includes(n)));
    const key = `${i}|${pslit(c.ps)}|${c.bd}|${plit(c.focus)}|${JSON.stringify([...mine].sort((a, b) => a[0] - b[0]))}`;
    const known = this.occ.get(key);
    if (known) return known;
    for (const n of L.tree) if (!map.has(n)) throw new ExportError(`internal: node ${n} of line ${i + 1} has no position`);

    const P = (k: number) => this.lines[L.cites[k]];
    const at = (focusNode: number): LCtx => ({ ...c, focus: map.get(focusNode)! });
    const same = (k: number) => this.line(L.cites[k], at(P(k).focus), map);
    const hl = this.hypList(L, map);
    const names = hl.map((h) => h.name);
    const cn = this.ctx(c);
    let body: T;

    // Re-homing the hypothesis φ at the focus before →I / ∨E discharge it.
    const rehome = (k: number, phi: WFF, prem: string) => {
      const h = this.hyp({ node: L.focus, f: phi }, map);
      const pn = this.hypList(P(k), map).map((x) => x.name);
      return app('Proof.Raw.rehome', `(Γ := ${cn})`, `(Δ := ${h.ctx})`, `(ψ := ${h.fml})`, incT(h.ctx, h.ps, cn, c.ps),
        'rfl', this.hypsIn(hl, cn, c.ps), this.subOr(pn, h.name, names), prem);
    };

    switch (L.rule) {
      case 'hyp': {
        const h = this.hyp({ node: L.focus, f: L.concl }, map);
        body = app('.ax', `(Γ := ${cn})`, `(Γ' := ${h.ctx})`, `(ψ := ${h.fml})`, this.mem(names.indexOf(h.name)),
          incT(h.ctx, h.ps, cn, c.ps));
        break;
      }
      case 'topI': body = '.top_intro'; break;
      case 'lem': {
        if (L.concl.k !== 'or') throw new ExportError('internal: LEM');
        body = app('.lem', '(σ := σ)', `(Γ := ${cn})`, this.fml(L.concl.a, c, map));
        break;
      }
      case 'W': {
        const Pc: LCtx = { ...c, ps: c.ps.filter((p) => P(0).tree.some((n) => pkey(map.get(n)!) === pkey(p))) };
        const prem = this.line(L.cites[0], Pc, map);
        const ph = this.hypList(P(0), map), pn = ph.map((x) => x.name);
        const pcn = this.ctx(Pc);
        body = app('.use', incT(pcn, Pc.ps, cn, c.ps), this.hypsIn(ph, pcn, Pc.ps),
          app('Proof.Raw.supply', this.sub(pn, names)), prem);
        break;
      }
      case 'andI': body = app('.and_intro', same(0), same(1)); break;
      case 'andE1': body = app('.and_elim1', same(0)); break;
      case 'andE2': body = app('.and_elim2', same(0)); break;
      case 'orI1': {
        if (L.concl.k !== 'or') throw new ExportError('internal: ∨I');
        body = app('.or_intro1', `(Γ := ${cn})`, this.fml(L.concl.b, c, map), same(0));
        break;
      }
      case 'orI2': {
        if (L.concl.k !== 'or') throw new ExportError('internal: ∨I');
        body = app('.or_intro2', `(Γ := ${cn})`, this.fml(L.concl.a, c, map), same(0));
        break;
      }
      case 'orE': {
        const order = orECases(L.cites.map((x) => this.lines[x]));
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
        const majFirst = a.concl.k === 'imp' && sameCtx(a, b) && JSON.stringify(a.concl.a) === JSON.stringify(b.concl);
        body = majFirst ? app('.imp_elim', same(0), same(1)) : app('.imp_elim', same(1), same(0));
        break;
      }
      case 'botE':
        body = app('.bot_elim', `(Γ := ${cn})`, `(Γ' := ${this.ctx(at(P(0).focus))})`, 'rfl', this.fml(L.concl, c, map),
          same(0));
        break;
      case 'nuI': case 'D': {
        const leaf = L.params.leaf as number, m = this.d.registry[leaf] as number;
        const nw = [c.bd, ...map.get(m)!];
        const map2 = new Map(map);
        map2.set(leaf, nw);
        const Pc: LCtx = { ps: [nw, ...c.ps], bd: c.bd + 1, focus: c.focus };
        const prem = this.line(L.cites[0], Pc, map2);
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
      default: throw new ExportError(`line ${i + 1}: rule ${L.rule} cannot be exported yet`);
    }

    const k = (this.counts.get(i) ?? 0) + 1;
    this.counts.set(i, k);
    const name = `l${i + 1}${k > 1 ? `_${k}` : ''}`;
    this.occ.set(key, name);
    const concl = this.fml(L.concl, c, map);
    const ty = `Proof.Raw σ ${cn} [${names.join(', ')}]`;
    this.out.push(`/-- Line ${i + 1} (${L.rule}). -/\ndef ${name} : ${ty}\n    ${render(concl, 4, false, 3)} :=\n  ${render(body, 2, true)}`);
    return name;
  }
}
