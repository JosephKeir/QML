/**
 * Export to Lean (plan §8 step 3, §9.6): a derivation becomes a Lean file whose `Proof` term `lake`
 * checks, against `QML/QML_v14_Export.lean`.
 *
 * * **Contexts are assigned from the theorem upwards**, as Lean's rules dictate: the theorem at the
 *   root; `νI` and `D` put their new branch at the context's next branch number `bd` (Lean's
 *   `Ctx.nu`); `W` keeps the premise's positions in the same order.  So each web node gets its
 *   Lean position where it is first needed, and a line cited from places with different contexts is
 *   written once per context.  Every context is a `Ctx.ofTO`: at each listed position, its
 *   entries' types and its opened contents.
 * * **Variables get their entry numbers the same way** (§9.6): `∀I` and `∃E` make the next entry at
 *   the focus (Lean's `Ctx.addEntry`); `W`'s premise keeps the shortest prefix of each position's
 *   entries that holds its variables.  Bound variables are slots, numbered by depth (`Ctx.sd`).
 * * **A hypothesis is one term on every line**: its context is the smallest it needs (the paths to
 *   its node and to the nodes it mentions, the entries up to the variables it mentions).  `→I`, `∨E`
 *   and `∃E` re-home it to the discharging context first (`Proof.Img.rehome`).
 * * **Each line is a `Proof.Img`**: its hypotheses read on its tree by a theorem of their own
 *   (`HypsIn`, one per context and list), passed to every rule as `hin`.
 * * **Each line is a `def`** stating its context, hypotheses and conclusion; Lean checks the rule
 *   gives exactly that, computing moved, weakened and instantiated formulas.  A term a rule takes is
 *   a `def` of its own (a term line, or `=E`'s `s` and `t`): left inside the rule's arguments, its
 *   symbol is not yet known when Lean unfolds the instance.
 * * Arrows are given as proof terms built from the closure (`Tree.Arrow` constructors), membership
 *   and inclusion as explicit chains or `decide`.
 * * **Stage 3** (plan §10.6): each entry's type is proved well formed on the positions alone.  A quantifier's type is written with
 *   its `hT` (`Ctx.wfTy_*`; `ν.B`'s body at the context's next branch, `Tree.WfTy.nu_of_bd`), stated
 *   once as a theorem at the binder's context, `wN` (elaborated inside the statement it was slow).  Addresses are typed step by step (`Tree.Ref`), terms written by
 *   their introductions (`Term.nutm (V := …)` naming its view), a variable of another type η-long
 *   (`Term.eta`).  A term line of stage 3 is written from its term.
 * * **Stage 4a** (plan §11.4): each position's openings are listed and proved possible contents
 *   (`Tree.Wit`).  The lists are kept exactly
 *   as Lean's rules make them: `◇⁰I`'s and `◇⁰E`'s premises have the content appended (Lean's
 *   `Γ.openW y`, a repeat if it is there already), as has a `◇⁰`'s body and a `diatm` body (its
 *   own branch's list is the held object's content).  A content's `Ref` proof finds it in the list;
 *   a hypothesis's smallest context has the openings its formula needs (found by writing it once).
 *   `◇A` is proved well formed by `Ctx.wfTy_dia`, and an address of `◇A` is η-long `Term.diatm`.
 */
import { isTermLine, type Derivation, type FormulaLine, type Hyp, type Line, type TermLine } from '../core/line';
import { isTheorem, openedOf, sameCtx, sameHyps, sortOpened, unionHyps } from '../core/line';
import { abstractPair, deepEqual, freeNodes, freeVars, fvar, instVar, isBnd, type Addr, type Term, type Ty, type WFF,
  type WRef } from '../core/syntax';
import { AXIOM_INFO, strongRows, type Axiom, type Kind, type ModalSys } from '../core/system';
import { abstractEq, asEqH, named as namedObj } from '../core/eqh';
import { orECases } from '../rules/connectives';
import { checkDerivation } from '../check/check';
import { anon, app, flat, list, named, render, tuple, type T } from './layout';


export class ExportError extends Error {}

type Pos = number[];
const pkey = (p: Pos) => p.join('.');
const plit = (p: Pos) => `[${p.join(', ')}]`;
const pslit = (ps: Pos[]) => `[${ps.map(plit).join(', ')}]`;

/* ---------------------------------------------------------------- terms and layout */

/* ---------------------------------------------------------------- arrows */

/** The arrows of a tree of positions with Lean proof terms (`Tree.Arrow` constructors). */
function arrowProofs(ps: Pos[], sys: ModalSys): Map<string, T> {
  const has = new Set(ps.map(pkey));
  const A = new Map<string, T>();
  const key = (a: Pos, b: Pos) => `${pkey(a)}>${pkey(b)}`;
  const byKey = new Map<string, Pos>(ps.map((p) => [pkey(p), p]));
  const H = '⟨_, rfl⟩';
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
      if (sys.B) add(b, a, app('.symm', 'rfl', ab));
      for (const [c, d] of list) {
        // The middle position named: Lean cannot always infer it (an edge's branch number).
        if (sys.Four && pkey(b) === pkey(c)) add(a, d, app('.trans', `(q := ${plit(b)})`, 'rfl', ab, A.get(key(c, d))!));
        if (sys.Five && pkey(a) === pkey(c))
          add(b, d, app('.eucl', `(p := ${plit(a)})`, 'rfl', ab, A.get(key(c, d))!));
      }
    }
  }
  return A;
}

/* ---------------------------------------------------------------- the exporter */

/* ---------------------------------------------------------------- types at positions */

/** A type whose free world references are Lean positions (bound ones are the type's own). */
type LTy = { k: 'base' } | { k: 'unit' } | { k: 'prod'; a: LTy; b: LTy } | { k: 'nu'; b: LTy }
  | { k: 'at'; w: { free: Pos } | { bnd: number }; a: LTy } | { k: 'dia'; a: LTy };

/** A web type at positions: free nodes through `ref`, and bound indices beyond the type's own
 *  binders (a formula's `ν`s around it) through `ref` too. */
function lty(ty: Ty, ref: (r: WRef) => Pos, k = 0): LTy {
  switch (ty.k) {
    case 'base': case 'unit': return { k: ty.k };
    case 'prod': return { k: 'prod', a: lty(ty.a, ref, k), b: lty(ty.b, ref, k) };
    case 'nu': return { k: 'nu', b: lty(ty.b, ref, k + 1) };
    case 'at': {
      const w = ty.w;
      return { k: 'at', w: isBnd(w) && w.bnd < k ? { bnd: w.bnd } : { free: ref(isBnd(w) ? { bnd: w.bnd - k } : w) },
        a: lty(ty.a, ref, k) };
    }
    case 'dia': return { k: 'dia', a: lty(ty.a, ref, k + 1) };
  }
}
const ltyLean = (t: LTy): T => {
  switch (t.k) {
    case 'base': return '.base';
    case 'unit': return '.unit';
    case 'prod': return app('.prod', ltyLean(t.a), ltyLean(t.b));
    case 'nu': return app('.nu', ltyLean(t.b));
    case 'at': return app('.at', 'free' in t.w ? app('.free', plit(t.w.free)) : app('.bnd', String(t.w.bnd)), ltyLean(t.a));
    case 'dia': return app('.dia', ltyLean(t.a));
  }
};
/** Lean `Ty.inst k p`: index `k` becomes position `p`, those above drop. */
function ltyInst(t: LTy, p: Pos, k = 0): LTy {
  switch (t.k) {
    case 'base': case 'unit': return t;
    case 'prod': return { k: 'prod', a: ltyInst(t.a, p, k), b: ltyInst(t.b, p, k) };
    case 'nu': return { k: 'nu', b: ltyInst(t.b, p, k + 1) };
    case 'dia': return { k: 'dia', a: ltyInst(t.a, p, k + 1) };
    case 'at': {
      const w = 'free' in t.w ? t.w : t.w.bnd === k ? { free: p } : t.w.bnd > k ? { bnd: t.w.bnd - 1 } : t.w;
      return { k: 'at', w, a: ltyInst(t.a, p, k) };
    }
  }
}
/** Lean `Ty.abst k p`: position `p` becomes index `k`, indices from `k` on rise. */
function ltyAbst(t: LTy, p: Pos, k = 0): LTy {
  switch (t.k) {
    case 'base': case 'unit': return t;
    case 'prod': return { k: 'prod', a: ltyAbst(t.a, p, k), b: ltyAbst(t.b, p, k) };
    case 'nu': return { k: 'nu', b: ltyAbst(t.b, p, k + 1) };
    case 'dia': return { k: 'dia', a: ltyAbst(t.a, p, k + 1) };
    case 'at': {
      const w = 'free' in t.w ? (pkey(t.w.free) === pkey(p) ? { bnd: k } : t.w) : t.w.bnd >= k ? { bnd: t.w.bnd + 1 } : t.w;
      return { k: 'at', w, a: ltyAbst(t.a, p, k) };
    }
  }
}
/** The positions a type mentions. */
function ltyPositions(t: LTy, out: Pos[] = []): Pos[] {
  if (t.k === 'prod') { ltyPositions(t.a, out); ltyPositions(t.b, out); }
  if (t.k === 'nu') ltyPositions(t.b, out);
  if (t.k === 'dia') ltyPositions(t.a, out);
  if (t.k === 'at') { if ('free' in t.w) out.push(t.w.free); ltyPositions(t.a, out); }
  return out;
}

/** A term of stage 2: variables without steps and function symbols. */
const plainTerm = (t: Term): boolean =>
  (t.k === 'var' && !t.v.steps.length) || (t.k === 'func' && t.args.every(plainTerm));

/** A Lean address: its root (position, `.free n` or `.bnd d`, the root's type) and steps at
 *  positions (a step holds a position, never a bound world). */
type LStep = { k: 'fst' } | { k: 'snd' } | { k: 'app' | 'at' | 'dia'; w: Pos };
interface LAddr { root: { pos: Pos; name: string; ty: LTy }; steps: LStep[] }
const laddrLean = (a: LAddr): T => a.steps.reduce<T>((e, st) => app('.step', e,
  st.k === 'fst' || st.k === 'snd' ? `.${st.k}` : app(`.${st.k}`, plit(st.w))),
app('.root', `⟨${plit(a.root.pos)}, ${a.root.name}⟩`));
const lkey = (a: LAddr) => flat(laddrLean(a));
/** The position a content lives at. */
const lcontentPos = (a: LAddr): Pos => {
  const st = a.steps[a.steps.length - 1];
  if (!st || st.k !== 'dia') throw new ExportError('internal: an opening that is not a content');
  return st.w;
};
/** Openings by position (their Lean lists, in order). */
type LOpened = Record<string, LAddr[]>;
const withOpening = (op: LOpened, y: LAddr): LOpened => {
  const k = pkey(lcontentPos(y));
  return { ...op, [k]: [...(op[k] ?? []), y] };
};

/** A Lean context: positions (in order), each position's entries (their types, oldest first) and
 *  openings (stage 4a), branches opened, focus. */
interface LCtx { ps: Pos[]; ents: Record<string, LTy[]>; bd: number; focus: Pos; op?: LOpened }
/** Where a variable is in Lean: an entry of a position, and its type. */
type VMap = Map<string, { pos: Pos; idx: number; ty: LTy }>;
interface HypDef { name: string; ctx: string; fml: string; order: number; c: LCtx }
/** A quantifier around a place: its position and slot type (Lean names the slot by its depth). */
interface Bind { pos: Pos; ty: LTy }
/** Where a term is formed: the tree's positions, next branch, focus, openings,
 *  and the view as a Lean expression (when it must be named).  `miss`: collects the contents not
 *  opened (a hypothesis's context is found that way) instead of failing. */
interface TV {
  ps: Pos[]; bd: number; focus: Pos; expr: string | null; op: LOpened;
  miss?: Map<string, LAddr>;
}

const entsOf = (c: LCtx, p: Pos) => (c.ents[pkey(p)] ?? []).length;
const entList = (c: LCtx, p: Pos) => c.ents[pkey(p)] ?? [];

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
  /** Helper `def`s and `theorem`s (a law's step, its pair). */
  private aux = 0;
  /** Each line's reading of its hypotheses on its tree (`HypsIn`, a theorem per context and list). */
  private readingOf = new Map<string, string>();
  private readings = new Map<string, string>();
  constructor(private d: Derivation) {}

  /** The context's list as a term (`Ctx.ofTO`'s triples), which the layout can break. */
  private pairsT(c: LCtx): T {
    return list(...c.ps.map((p) => tuple(plit(p), list(...entList(c, p).map(ltyLean)),
      list(...(c.op?.[pkey(p)] ?? []).map(laddrLean)))));
  }

  /** A context's list on one line: its key. */
  private pairs(c: LCtx): string {
    return `[${c.ps.map((p) => `(${plit(p)}, [${entList(c, p).map((t) => flat(ltyLean(t))).join(', ')}], [${
      (c.op?.[pkey(p)] ?? []).map(lkey).join(', ')}])`).join(', ')}]`;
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
      'set_option linter.unusedVariables false',
      '-- The casts of ≡ and the strong laws unfold with a fixed lemma list; not every lemma fires.',
      'set_option linter.unusedSimpArgs false', '',
    ];
    let tail: string[];
    if (thm) {
      tail = [
        '/-- ⭐The theorem, at the root, from no hypotheses. -/',
        'def theorem_ : Proof σ Ctx.root []', `    ${concl} :=`,
        `  Proof.Img.toProof (H := []) (hin := ${this.readingOf.get(last)}) ${last}`];
    } else {
      const { ats, body } = this.reseatAll(L, c, map, vmap, last);
      const cn = this.ctx(c);
      tail = [
        `/-- ⭐Line ${target + 1}, in its own context, from its hypotheses at places of its tree. -/`,
        `def result : Proof σ ${cn} [${ats.join(', ')}]`, `    ${concl} :=`,
        `  ${render(app('Proof.Img.toProof', `(H := [${ats.join(', ')}])`, '(hin := HypsIn.toHyp _)', body), 2, true)}`];
    }
    return [
      ...head,
      `namespace WebExport.${o.name}`, '', 'open V14', '',
      ...this.signature(),
      `/-- The system: K${flags.map((f) => ` + ${f === 'Four' ? '4' : f === 'Five' ? '5' : f}`).join('')}. -/`,
      ...this.instance(flags), '',
      ...this.out, '',
      ...tail, '',
      `end WebExport.${o.name}`, '',
    ].join('\n');
  }

  /** The `ModalSys` instance: the weak axioms on, and the strong rows in force (ticked, their axiom
   *  on) as its `onto` and `inj` fields, one row per line. */
  private instance(flags: string[]): string[] {
    const on = AXIOM_INFO.filter((a) => a.id === 'K' || this.d.system[a.id as Axiom])
      .flatMap((a) => strongRows(a).map((r) => r.key)).filter((k) => this.d.system.strong[k]);
    if (!on.length) return [`scoped instance sys : ModalSys := {${flags.map((f) => ` ${f} := true`).join(',')} }`];
    return ['scoped instance sys : ModalSys where', ...flags.map((f) => `  ${f} := true`),
      ...(['onto', 'inj'] as const).flatMap((law) => {
        const rows = on.filter((k) => k.startsWith(`${law}.`)).map((k) => k.split('.'));
        return rows.length ? [`  ${law} := fun`, ...rows.map(([, h, k]) => `    | .${h}, .${k} => true`),
          '    | _, _ => false'] : [];
      })];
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
    const ents: Record<string, LTy[]> = {};
    const vmap: VMap = new Map();
    for (const x of L.vars) {
      const pos = map.get(this.d.variables[x].node)!, list = ents[pkey(pos)] ?? [];
      const ty = lty(this.d.variables[x].ty, this.refOf(map, []));
      ents[pkey(pos)] = [...list, ty];
      vmap.set(x, { pos, idx: list.length, ty });
    }
    let op: LOpened = {};
    for (const y of openedOf(L)) op = withOpening(op, this.resolveAddr(y, vmap, [], this.refOf(map, [])));
    return { c: { ps, ents, bd, focus: map.get(L.focus)!, op }, map, vmap };
  }

  /** The line's hypotheses as `HypAt`s (`a0`, `a1`, …), and the proof `last` re-seated onto them:
   *  each internal hypothesis (at its smallest context) moved to its place of the tree, last first,
   *  so the list ends as `[a0, a1, …]` (`Proof.Img.reseat`). */
  private reseatAll(L: FormulaLine, c: LCtx, map: Map<number, Pos>, vmap: VMap, last: string):
    { ats: string[]; body: T } {
    const cn = this.ctx(c);
    const pairsH = L.hyps.map((h) => ({ h, d: this.hyp(h, map, vmap, c) })).sort((a, b) => a.d.order - b.d.order)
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
    let body: T = last, bodyHin: T = this.readingOf.get(last)!;
    // Before step j the list is [a_{j+1}, …, a_{k-1}, h_0, …, h_j]; after it, [a_j, …, h_{j-1}].
    for (let j = k - 1; j >= 0; j--) {
      const hj = pairsH[j].d, A = ats[j];
      const as = ats.slice(j + 1).map((a) => `${a.name}.toHyp`);
      const hsBefore = pairsH.slice(0, j + 1).map((x) => x.d.name), hsAfter = hsBefore.slice(0, j);
      const before = [...as, ...hsBefore], after = [...as, ...hsAfter];
      let hin: T = app('HypsIn.nil', cn);
      for (let i = after.length - 1; i >= 0; i--) {
        const h = i < as.length ? null : pairsH[i - as.length].d;
        hin = app('HypsIn.cons', hin, h ? this.inT(h.ctx, cn) : app('HypAt.toHyp_in', '_'));
      }
      body = app('Proof.Img.reseat', `(Γ := ${cn})`, `(Δ := ${hj.ctx})`, `(ψ := ${hj.fml})`,
        `(φ := ${A.name}.fml)`, `(H := [${after.join(', ')}])`,
        this.incT(hj.ctx, A.an), this.inT(A.an, cn), 'rfl', hin,
        this.subOr(before, hj.name, after), bodyHin, body);
      bodyHin = app('HypsIn.cons', hin, this.inT(A.an, cn));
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
    const k = `${this.pairs(c)}|${c.bd}|${plit(c.focus)}`;
    let n = this.ctxNames.get(k);
    if (!n) {
      n = `c${this.ctxNames.size}`;
      this.ctxNames.set(k, n);
      const t = app('Ctx.ofTO', this.pairsT(c), String(c.bd), plit(c.focus), '(by decide)', '(by decide)', '(by decide)',
        this.entsWf(c), this.openWf(c));
      this.out.push(`def ${n} : Ctx :=\n  ${render(t, 2, true)}`);
    }
    return n;
  }

  /** `Ctx.ofTO`'s side condition: every entry's type well formed at its position, on the positions
   *  alone (`Tree.ofPos`), each proof stated at that view. */
  private entsWf(c: LCtx): T {
    if (c.ps.every((p) => !entList(c, p).length)) return '(noEntries rfl)';
    const none = '(fun _ h => by cases h)';
    let outer: T = none;
    for (let i = c.ps.length - 1; i >= 0; i--) {
      const p = c.ps[i];
      let inner: T = none;
      const ts = entList(c, p);
      for (let j = ts.length - 1; j >= 0; j--) {
        const v = app('Ctx.ofPos', pslit(c.ps), String(c.bd), plit(p), '(by decide)', '(by decide)', '(by decide)');
        const pf = app('show', app('Ctx.WfTy', flat(v), ltyLean(ts[j])), 'from',
          this.wfTy(ts[j], { ps: c.ps, bd: c.bd, focus: p, expr: null, op: {} }));
        inner = app('List.forall_mem_cons.mpr', anon(pf, inner));
      }
      outer = app('List.forall_mem_cons.mpr', anon(inner, outer));
    }
    return outer;
  }

  /** `Ctx.ofTO`'s openings: each lives at its position, a possible content of the tree (`Tree.Wit`:
   *  the holder's `Ref` and an arrow to where the content lives). */
  private openWf(c: LCtx): T {
    if (c.ps.every((p) => !(c.op?.[pkey(p)] ?? []).length)) return '(noOpenings rfl)';
    const none = '(fun _ h => by cases h)';
    const v: TV = { ps: c.ps, bd: c.bd, focus: c.focus, expr: null, op: c.op ?? {} };
    let outer: T = none;
    for (let i = c.ps.length - 1; i >= 0; i--) {
      let inner: T = none;
      const ys = c.op?.[pkey(c.ps[i])] ?? [];
      for (let j = ys.length - 1; j >= 0; j--)
        inner = app('List.forall_mem_cons.mpr', anon(anon('rfl', this.proveAddr(ys[j], v, true).proof), inner));
      outer = app('List.forall_mem_cons.mpr', anon(inner, outer));
    }
    return outer;
  }

  /** `V.WfTy T` at a view found from the expected type (`Ctx.wfTy_*`): `ν.B` from its body at the
   *  view's next branch, `@t A` from an arrow and `A` at `t`. */
  private wfTy(t: LTy, v: TV): T {
    switch (t.k) {
      case 'base': return '.base';
      case 'unit': return '.unit';
      case 'prod': return app('Ctx.wfTy_prod', this.wfTy(t.a, v), this.wfTy(t.b, v));
      case 'at': {
        if (!('free' in t.w)) throw new ExportError('internal: @ at a bound world');
        const w = t.w.free;
        return app('Ctx.wfTy_at', this.arrow(v.ps, v.focus, w), this.wfTy(t.a, { ...v, focus: w }));
      }
      case 'nu': {
        const c = [v.bd, ...v.focus];
        const inner = this.wfTy(ltyInst(t.b, c), { ps: [c, ...v.ps], bd: v.bd + 1, focus: v.focus,
          expr: null, op: v.op });
        return app('Ctx.wfTy_nu', this.supp(t.b, 1), inner);
      }
      case 'dia': {
        const c = [v.bd, ...v.focus];
        const inner = this.wfTy(ltyInst(t.a, c), { ps: [c, ...v.ps], bd: v.bd + 1, focus: c,
          expr: null, op: v.op });
        return app('Ctx.wfTy_dia', this.supp(t.a, 1), inner);
      }
    }
  }

  /** `B.Supp L.Has L.HasRoot k`: free positions in the tree, bound ones below `k`. */
  private supp(t: LTy, k: number): T {
    switch (t.k) {
      case 'base': case 'unit': return 'trivial';
      case 'prod': return anon(this.supp(t.a, k), this.supp(t.b, k));
      case 'nu': return this.supp(t.b, k + 1);
      case 'dia': return this.supp(t.a, k + 1);
      case 'at': return anon('free' in t.w ? '⟨_, rfl⟩' : `(by decide : ${t.w.bnd} < ${k})`, this.supp(t.a, k));
    }
  }

  /** `Δ.Inc Γ` for named contexts (same focus); Lean reads their lists off the names. */
  private incT(dn: string, gn: string): T {
    return app('Ctx.inc_of_ofTO', `(Δ := ${dn})`, `(Γ := ${gn})`, 'rfl', 'rfl', 'rfl', 'rfl');
  }
  /** `Δ.In Γ`. */
  private inT(dn: string, gn: string): T {
    return app('Ctx.in_of_ofTO', `(Δ := ${dn})`, `(Γ := ${gn})`, 'rfl', 'rfl', 'rfl');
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

  /** Where things are while writing a term or formula: nodes, variables, quantifiers around
   *  (outermost first), and the positions of the world binders around (innermost first). */
  private refOf(map: Map<number, Pos>, bound: Pos[]) {
    return (r: WRef): Pos => {
      if (isBnd(r)) {
        const p = bound[r.bnd];
        if (!p) throw new ExportError('internal: an unbound world');
        return p;
      }
      const p = map.get(r.free);
      if (!p) throw new ExportError(`node ${r.free} has no Lean position here`);
      return p;
    };
  }

  /** A web address in Lean: its root's entry (or slot) and type, its steps at positions. */
  private resolveAddr(a: Addr, vmap: VMap, binders: Bind[], ref: (r: WRef) => Pos): LAddr {
    const r = a.root;
    let root: LAddr['root'];
    if ('free' in r) {
      const x = vmap.get(r.free);
      if (!x) throw new ExportError(`internal: ${r.free} has no Lean entry here`);
      root = { pos: x.pos, name: `.free ${x.idx}`, ty: x.ty };
    } else {
      const d = binders.length - 1 - r.bnd;
      if (d < 0) throw new ExportError('internal: an unbound variable');
      root = { pos: binders[d].pos, name: `.bnd ${d}`, ty: binders[d].ty };
    }
    return { root, steps: a.steps.map((st): LStep => (st.k === 'fst' || st.k === 'snd' ? st : { k: st.k, w: ref(st.w) })) };
  }

  /** A Lean address: its form, its `Tree.Ref` proof, where it lives, and its type.  A content (`dia`)
   *  step is found in the view's openings; with `wit`, a last content step is a possible content
   *  only, and the proof is `∃ X, Tree.Wit y X`'s. */
  private proveAddr(a: LAddr, v: TV, wit = false): { e: T; proof: T; pos: Pos; ty: LTy } {
    let e: T = app('.root', `⟨${plit(a.root.pos)}, ${a.root.name}⟩`), pos = a.root.pos, ty = a.root.ty;
    let proof: T = 'rfl';
    a.steps.forEach((st, i) => {
      switch (st.k) {
        case 'fst': case 'snd':
          if (ty.k !== 'prod') throw new ExportError('internal: a projection off a pair');
          e = app('.step', e, `.${st.k}`);
          proof = anon('_', proof);
          ty = st.k === 'fst' ? ty.a : ty.b;
          break;
        case 'app': {
          if (ty.k !== 'nu') throw new ExportError('internal: [w] off a ν type');
          e = app('.step', e, app('.app', plit(st.w)));
          proof = anon('_', proof, this.arrow(v.ps, pos, st.w), 'rfl');
          ty = ltyInst(ty.b, st.w);
          break;
        }
        case 'at': {
          if (ty.k !== 'at') throw new ExportError('internal: @w off an @ type');
          e = app('.step', e, app('.at', plit(st.w)));
          [pos, ty] = [st.w, ty.a];
          break;
        }
        case 'dia': {
          if (ty.k !== 'dia') throw new ExportError('internal: a content off a ◇ type');
          const ar = this.arrow(v.ps, pos, st.w);
          e = app('.step', e, app('.dia', plit(st.w)));
          if (wit && i === a.steps.length - 1) proof = anon('_', '_', proof, ar, 'rfl');
          else {
            const here: LAddr = { root: a.root, steps: a.steps.slice(0, i + 1) };
            const list = v.op[pkey(st.w)] ?? [], k = list.findIndex((y) => lkey(y) === lkey(here));
            if (k < 0 && !v.miss) throw new ExportError(`internal: ${flat(e)} is not opened here`);
            if (k < 0) v.miss!.set(lkey(here), here);
            proof = anon('_', proof, ar, 'rfl', '_', 'rfl', k < 0 ? 'sorry' : this.mem(k));
          }
          [pos, ty] = [st.w, ltyInst(ty.a, st.w)];
          break;
        }
      }
    });
    return { e, proof, pos, ty };
  }

  /** A web address in Lean, proved (`proveAddr`). */
  private addr(a: Addr, v: TV, vmap: VMap, binders: Bind[], ref: (r: WRef) => Pos) {
    const la = this.resolveAddr(a, vmap, binders, ref);
    return { la, ...this.proveAddr(la, v) };
  }

  /** An address of any type as a term, η-long (Lean `Term.eta`): `.var` at ι. */
  private eta(a: { la: LAddr; e: T; proof: T; pos: Pos; ty: LTy }, v: TV): T {
    const t = a.ty;
    const step = (st: LStep, e: T) => ({ la: { root: a.la.root, steps: [...a.la.steps, st] }, e });
    switch (t.k) {
      case 'base': return app('.var', a.e, anon('rfl', a.proof));
      case 'unit': return '.unit';
      case 'prod':
        return app('.pair', this.eta({ ...step({ k: 'fst' }, app('.step', a.e, '.fst')), proof: anon('_', a.proof), pos: a.pos,
          ty: t.a }, v),
        this.eta({ ...step({ k: 'snd' }, app('.step', a.e, '.snd')), proof: anon('_', a.proof), pos: a.pos, ty: t.b }, v));
      case 'nu': {
        const c = [v.bd, ...v.focus], ch = this.child(v);
        const inner = this.eta({ ...step({ k: 'app', w: c }, app('.step', a.e, app('.app', plit(c)))),
          proof: anon('_', a.proof, this.arrow(ch.ps, a.pos, c), 'rfl'), pos: a.pos, ty: ltyInst(t.b, c) }, ch);
        return app('Term.nutm', `(V := ${v.expr})`, inner);
      }
      case 'at': {
        if (!('free' in t.w)) throw new ExportError('internal: @ at a bound world');
        const w = t.w.free;
        return app('.atm', plit(w), this.arrow(v.ps, v.focus, w),
          this.eta({ ...step({ k: 'at', w }, app('.step', a.e, app('.at', plit(w)))), proof: a.proof, pos: w,
            ty: t.a }, this.atView(v, w)));
      }
      case 'dia': {
        // `diatm` built on the address itself, its content at the term's own branch (opened there).
        const ch = this.child(v), c = ch.ps[0];
        const hx = anon('_', 'rfl', a.proof);
        const body = this.diaBody(v, ch, a.la, hx);
        const k = body.op[pkey(c)].length - 1;
        const inner = this.eta({ ...step({ k: 'dia', w: c }, app('.step', a.e, app('.dia', plit(c)))),
          proof: anon('_', a.proof, this.arrow(ch.ps, a.pos, c), 'rfl', '_', 'rfl', this.mem(k)),
          pos: c, ty: ltyInst(t.a, c) }, body);
        return app('Term.diatm', `(V := ${v.expr})`, a.e, hx, this.wfTyAt(ltyInst(t.a, c), ch, c), inner);
      }
    }
  }

  /** A `diatm` body's view (Lean `Ctx.diaBody`): the term's own branch `c` (`ch`, the child view),
   *  moved to, with `x⦃c⦄` opened there. */
  private diaBody(v: TV, ch: TV, x: LAddr, hx: T): TV {
    const c = ch.ps[0];
    const y: LAddr = { root: x.root, steps: [...x.steps, { k: 'dia', w: c }] };
    const ex = v.expr && (v.expr.includes(' ') ? `(${v.expr})` : v.expr);
    return { ...ch, focus: c, op: withOpening(ch.op, y),
      expr: ex && `(Ctx.diaBody ${ex} ${flat(laddrLean(x))} ${flat(hx)})` };
  }

  /** `Tree.WfTy` of a type at position `c` of a view's tree (as `Term.diatm`'s `hA` asks), through
   *  `Ctx.WfTy` at that view seen from `c`. */
  private wfTyAt(t: LTy, v: TV, c: Pos): T {
    const pf = this.wfTy(t, { ...v, focus: c, expr: null });
    if (t.k === 'base' || t.k === 'unit') return pf;
    if (!v.expr) throw new ExportError('internal: a possible object\'s term with no view to name');
    return app('show', app('Ctx.WfTy', `(${v.expr}.at ${plit(c)} ⟨_, rfl⟩)`, ltyLean(t)), 'from', pf);
  }

  /** A term's own branch: a new child of the focus (Lean `Ctx.child`). */
  private child(v: TV): TV {
    const c = [v.bd, ...v.focus];
    return { ps: [c, ...v.ps], bd: v.bd + 1, focus: v.focus, op: v.op,
      miss: v.miss, expr: v.expr && `${v.expr.includes(' ') ? `(${v.expr})` : v.expr}.child` };
  }
  /** The same view seen from `w` (Lean `Ctx.at`). */
  private atView(v: TV, w: Pos): TV {
    return { ...v, focus: w, expr: v.expr && `(${v.expr}.at ${plit(w)} ⟨_, rfl⟩)` };
  }

  /** A web term in Lean, with its type. */
  private term(t: Term, v: TV, vmap: VMap, binders: Bind[], map: Map<number, Pos>, bound: Pos[]): { e: T; ty: LTy } {
    const ref = this.refOf(map, bound);
    switch (t.k) {
      case 'var': {
        const a = this.addr(t.v, v, vmap, binders, ref);
        if (pkey(a.pos) !== pkey(v.focus)) throw new ExportError('internal: an address read away from where it lives');
        return { e: this.eta(a, v), ty: a.ty };
      }
      case 'func': {
        let f: T = app('.F', `⟨Fun.«${t.f}», rfl⟩`);
        for (const a of t.args) f = app('.eval', f, this.term(a, v, vmap, binders, map, bound).e);
        return { e: app('.func', f), ty: { k: 'base' } };
      }
      case 'unit': return { e: '.unit', ty: { k: 'unit' } };
      case 'pair': {
        const a = this.term(t.a, v, vmap, binders, map, bound), b = this.term(t.b, v, vmap, binders, map, bound);
        return { e: app('.pair', a.e, b.e), ty: { k: 'prod', a: a.ty, b: b.ty } };
      }
      case 'atm': {
        const w = ref(t.t);
        const b = this.term(t.b, this.atView(v, w), vmap, binders, map, bound);
        return { e: app('.atm', plit(w), this.arrow(v.ps, v.focus, w), b.e), ty: { k: 'at', w: { free: w }, a: b.ty } };
      }
      case 'nutm': {
        const ch = this.child(v), c = ch.ps[0];
        const b = this.term(t.b, ch, vmap, binders, map, [c, ...bound]);
        return { e: app('Term.nutm', `(V := ${v.expr})`, b.e), ty: { k: 'nu', b: ltyAbst(b.ty, c) } };
      }
      case 'diatm': {
        const x = this.addr(t.x, v, vmap, binders, ref);
        const ch = this.child(v), c = ch.ps[0];
        const hx = anon('_', 'rfl', x.proof);
        const b = this.term(t.b, this.diaBody(v, ch, x.la, hx), vmap, binders, map, [c, ...bound]);
        return { e: app('Term.diatm', `(V := ${v.expr})`, x.e, hx, this.wfTyAt(b.ty, ch, c), b.e),
          ty: { k: 'dia', a: ltyAbst(b.ty, c) } };
      }
    }
  }

  /** A web formula at a Lean context, nodes through `map`, variables through `vmap`; `binders0` the
   *  quantifiers already around it (for `=E`'s abstraction). */
  private fml(f: WFF, c: LCtx, map: Map<number, Pos>, vmap: VMap, binders0: Bind[] = [],
    miss?: Map<string, LAddr>): T {
    let op: LOpened = c.op ?? {};
    // The Lean context at each point, while it can be written (a formula at the line's context).
    const go = (g: WFF, ps: Pos[], bd: number, focus: Pos, bound: Pos[], binders: Bind[],
      cx: T | null): T => {
      const ref = this.refOf(map, bound);
      const v: TV = { ps, bd, focus, expr: null, op, miss };
      const tm = (t: Term) => this.term(t, v, vmap, binders, map, bound).e;
      switch (g.k) {
        case 'atom': {
          let r: T = app('.R', `⟨Sym.«${g.r}», rfl⟩`);
          for (const a of g.args) r = app('.eval', r, tm(a));
          return app('.atom', r);
        }
        case 'eq': return app('.eq', tm(g.a), tm(g.b));
        case 'top': return '.top';
        case 'bot': return '.bot';
        case 'and': case 'or': case 'imp':
          return app(`.${g.k}`, go(g.a, ps, bd, focus, bound, binders, cx),
            go(g.b, ps, bd, focus, bound, binders, cx));
        case 'all': case 'ex': {
          const T0 = lty(g.ty, ref);
          const h = this.binderWf(T0, v, cx);
          return app(`.${g.k}`, ltyLean(T0), h, go(g.b, ps, bd, focus, bound, [...binders, { pos: focus, ty: T0 }],
            cx && app('Ctx.bind', cx, ltyLean(T0), h)));
        }
        case 'nu': {
          const m = ref(g.m), nw = [bd, ...m];
          return app('.nu', plit(m), '⟨_, rfl⟩', go(g.b, [nw, ...ps], bd + 1, focus, [nw, ...bound], binders,
            cx && app('Ctx.nu', cx, plit(m), '⟨_, rfl⟩')));
        }
        case 'goto': {
          const t = ref(g.t), a = this.arrow(ps, focus, t);
          return app('.goto', plit(t), a, go(g.b, ps, bd, t, bound, binders, cx && app('Ctx.goto', cx, plit(t), a)));
        }
        case 'opn': {
          // ◇⁰_y φ: φ in the tree with y opened where it lives (Lean `Ctx.openW`).
          const y = this.resolveAddr(g.y, vmap, binders, ref);
          const w = this.proveAddr(y, v, true);
          const saved = op;
          op = withOpening(op, y);
          const b = go(g.b, ps, bd, focus, bound, binders, cx && app('Ctx.openW', cx, w.e, w.proof));
          op = saved;
          return app('.opn', w.e, w.proof, b);
        }
      }
    };
    return go(f, c.ps, c.bd, c.focus, [], binders0, binders0.length ? null : this.ctx(c));
  }

  private wfNames = new Map<string, string>();

  /** A quantifier's `hT`: stated once as a theorem at the binder's context when that context can be
   *  written, so that the formula's statement uses a constant.  Elaborated in place, a proof through
   *  an arrow took about 20 s per statement (`docs/v12-cleanup.md`, "Slow binder proofs in the
   *  web export"). */
  private binderWf(t: LTy, v: TV, cx: T | null): T {
    const pf = this.wfTy(t, v);
    if (cx === null || typeof pf === 'string') return pf;
    const ty = app('Ctx.WfTy', cx, ltyLean(t));
    const key = flat(ty);
    let n = this.wfNames.get(key);
    if (!n) {
      n = `w${this.wfNames.size}`;
      this.wfNames.set(key, n);
      const head = `theorem ${n} : `;
      this.out.push(`${head}${render(ty, head.length, true, 3)} :=\n  ${render(pf, 2, true)}`);
    }
    return n;
  }

  /** A term a rule takes, as a `def` of its own at context `c`, typed. */
  private termDef(t: Term, c: LCtx, map: Map<number, Pos>, vmap: VMap): string {
    const cn = this.ctx(c);
    const r = this.term(t, { ps: c.ps, bd: c.bd, focus: c.focus, expr: `${cn}`, op: c.op ?? {} },
      vmap, [], map, []);
    const k = `${cn}|${flat(r.e)}`;
    let n = this.termNames.get(k);
    if (!n) {
      n = `t${this.termNames.size}`;
      this.termNames.set(k, n);
      this.out.push(`def ${n} : Term σ ${cn} ${flat(ltyLean(r.ty))} :=\n  ${render(r.e, 2, true)}`);
    }
    return n;
  }

  /** A hypothesis's one Lean term: at the smallest context it needs (the paths to its node, the
   *  nodes it mentions, its variables' nodes and the nodes their entries' types mention; each
   *  position's entries up to the variables it mentions, from the line's context `lc`). */
  private hyp(h: Hyp, map: Map<number, Pos>, vmap: VMap, lc: LCtx): HypDef {
    const ps: Pos[] = [];
    const seen = new Set<string>();
    const addPath = (p: Pos) => {
      for (let k = 0; k <= p.length; k++) {
        const q = p.slice(k);
        if (!seen.has(pkey(q))) { seen.add(pkey(q)); ps.push(q); }
      }
    };
    for (const n of [h.node, ...freeNodes(h.f)]) {
      const p = map.get(n);
      if (!p) throw new ExportError(`node ${n} has no Lean position here`);
      addPath(p);
    }
    const ents: Record<string, LTy[]> = {};
    for (const x of freeVars(h.f)) {
      const v = vmap.get(x);
      if (!v) throw new ExportError(`internal: ${x} has no Lean entry here`);
      if (entsOf({ ...lc, ents }, v.pos) < v.idx + 1) ents[pkey(v.pos)] = entList(lc, v.pos).slice(0, v.idx + 1);
      addPath(v.pos);
    }
    for (const ts of Object.values(ents)) for (const t of ts) ltyPositions(t).forEach(addPath);
    ps.sort((a, b) => b.length - a.length || pkey(a).localeCompare(pkey(b)));
    const bd = Math.max(-1, ...ps.flat()) + 1;
    const c: LCtx = { ps, ents, bd, focus: map.get(h.node)! };
    // The openings the formula needs: the contents it reads as values, not opened by a ◇⁰ of its own.
    const miss = new Map<string, LAddr>();
    this.fml(h.f, { ...c, op: {} }, map, vmap, [], miss);
    let op: LOpened = {};
    for (const k of [...miss.keys()].sort()) op = withOpening(op, miss.get(k)!);
    c.op = op;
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

  private hypList(L: FormulaLine, map: Map<number, Pos>, vmap: VMap, lc: LCtx) {
    return L.hyps.map((h) => this.hyp(h, map, vmap, lc)).sort((a, b) => a.order - b.order)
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
  /** The reading of hypotheses `hs` on `Γ` (named `g`): a theorem of its own. */
  private reading(hs: HypDef[], g: string): string {
    const names = hs.map((h) => h.name), key = `${g}|${names.join(',')}`;
    let r = this.readings.get(key);
    if (!r) {
      r = `r${this.readings.size}`;
      this.readings.set(key, r);
      const head = `theorem ${r} : HypsIn (σ := σ) [${names.join(', ')}] ${g} :=`;
      this.out.push(head.length + 13 <= 100 ? `${head} by hyps_ofTO` : `${head}\n  by hyps_ofTO`);
    }
    return r;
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

  /** A context with a new entry at the focus for `y`, of its type (Lean's `Ctx.addEntry`). */
  private addEntry(c: LCtx, vmap: VMap, y: string, map: Map<number, Pos>): [LCtx, VMap] {
    const list = entList(c, c.focus), ty = lty(this.d.variables[y].ty, this.refOf(map, []));
    return [{ ...c, ents: { ...c.ents, [pkey(c.focus)]: [...list, ty] } },
      new Map([...vmap, [y, { pos: c.focus, idx: list.length, ty }]])];
  }

  /** The occurrence key and its `def` name, or the name already made. */
  private occName(i: number, c: LCtx, map: Map<number, Pos>, vmap: VMap): { key: string; known?: string } {
    const L = this.d.lines[i];
    const mine = [...map].filter(([n]) => L.tree.includes(n)).sort((a, b) => a[0] - b[0]);
    const key = `${i}|${this.pairs(c)}|${c.bd}|${plit(c.focus)}|${JSON.stringify(mine)}|${JSON.stringify([...vmap].sort())}`;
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
    // Stage 3 terms are written from the term itself, by their introductions (a term line cited by a
    // formula line has the formula line's view).
    if (!plainTerm(L.term) || L.ty.k !== 'base') return this.termDef(L.term, c, map, vmap);
    if (L.rule === 'Wt') return this.termLine(L.cites[0], c, map, vmap);
    const { key, known } = this.occName(i, c, map, vmap);
    if (known) return known;
    const cn = this.ctx(c);
    let body: T;
    switch (L.rule) {
      case 'var': body = this.term(L.term, { ps: c.ps, bd: c.bd, focus: c.focus, expr: null,
        op: c.op ?? {} }, vmap, [], map, []).e; break;
      case 'fn': {
        let f: T = app('.F', `⟨Fun.«${L.params.f as string}», rfl⟩`);
        for (const a of L.cites) f = app('.eval', f, this.termLine(a, c, map, vmap));
        body = app('.func', f);
        break;
      }
      default: throw new ExportError(`line ${i + 1}: term rule ${L.rule} cannot be exported`);
    }
    const name = this.newName(i, key);
    this.out.push(`/-- Line ${i + 1} (${L.rule}), a term. -/\ndef ${name} : Term σ ${cn} .base :=\n  ${render(body, 2, true)}`);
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
    const hl = this.hypList(L, map, vmap, c);
    const names = hl.map((h) => h.name);
    const cn = this.ctx(c);
    const rd = this.reading(hl, cn), hin = named('hin', rd);
    const rOf = (n: string) => named('hin', this.readingOf.get(n)!);
    let body: T;

    // Re-homing the hypothesis φ at the focus of the premise context `pc` before →I, ∨E, ∃E discharge it.
    const rehome = (k: number, phi: WFF, prem: string, pc: LCtx = c, pv: VMap = vmap) => {
      const pcn = this.ctx(pc);
      const h = this.hyp({ node: L.focus, f: phi }, map, pv, pc);
      const pn = this.hypList(P(k), map, pv, pc).map((x) => x.name);
      return app('Proof.Img.rehome', `(Γ := ${pcn})`, `(Δ := ${h.ctx})`, `(ψ := ${h.fml})`, this.incT(h.ctx, pcn),
        'rfl', this.reading(hl, pcn), this.subOr(pn, h.name, names), this.readingOf.get(prem)!, prem);
    };

    switch (L.rule) {
      case 'hyp': {
        const h = this.hyp({ node: L.focus, f: L.concl }, map, vmap, c);
        body = app('.ax', `(Γ := ${cn})`, `(Γ' := ${h.ctx})`, `(ψ := ${h.fml})`, this.mem(names.indexOf(h.name)),
          this.incT(h.ctx, cn), hin);
        break;
      }
      case 'topI': body = app('.top_intro', hin); break;
      case 'lem': {
        if (L.concl.k !== 'or') throw new ExportError('internal: LEM');
        body = app('.lem', '(σ := σ)', `(Γ := ${cn})`, this.fml(L.concl.a, c, map, vmap), hin);
        break;
      }
      case 'W': {
        const Q = P(0);
        const qv = this.restrict(Q, vmap, L.cites[0]);
        const ents: Record<string, LTy[]> = {};
        for (const { pos, idx } of qv.values())
          if ((ents[pkey(pos)] ?? []).length < idx + 1) ents[pkey(pos)] = entList(c, pos).slice(0, idx + 1);
        const keep = new Set(openedOf(Q).map((y) => lkey(this.resolveAddr(y, qv, [], this.refOf(map, [])))));
        const op: LOpened = Object.fromEntries(Object.entries(c.op ?? {})
          .map(([k, ys]) => [k, ys.filter((y) => keep.has(lkey(y)))]));
        const Pc: LCtx = { ...c, ps: c.ps.filter((p) => Q.tree.some((n) => pkey(map.get(n)!) === pkey(p))), ents, op };
        const prem = this.line(L.cites[0], Pc, map, qv);
        const ph = this.hypList(Q, map, qv, Pc), pn = ph.map((x) => x.name);
        const pcn = this.ctx(Pc);
        body = app('.use', this.incT(pcn, cn), this.readingOf.get(prem)!, named('hinΓ\'', rd),
          app('Proof.Img.supply', this.sub(pn, names), hin), prem);
        void ph;
        break;
      }
      case 'andI': body = app('.and_intro', hin, same(0), same(1)); break;
      case 'andE1': body = app('.and_elim1', hin, same(0)); break;
      case 'andE2': body = app('.and_elim2', hin, same(0)); break;
      case 'orI1': {
        if (L.concl.k !== 'or') throw new ExportError('internal: ∨I');
        body = app('.or_intro1', `(Γ := ${cn})`, this.fml(L.concl.b, c, map, vmap), hin, same(0));
        break;
      }
      case 'orI2': {
        if (L.concl.k !== 'or') throw new ExportError('internal: ∨I');
        body = app('.or_intro2', `(Γ := ${cn})`, this.fml(L.concl.a, c, map, vmap), hin, same(0));
        break;
      }
      case 'orE': {
        const order = orECases(L.cites.map((x) => this.d.lines[x] as FormulaLine));
        if (typeof order === 'string') throw new ExportError(`line ${i + 1}: ${order}`);
        const [mj, lf, rt] = order, maj = P(mj).concl;
        if (maj.k !== 'or') throw new ExportError('internal: ∨E');
        body = app('.or_elim', hin, same(mj), rehome(lf, maj.a, same(lf)), rehome(rt, maj.b, same(rt)));
        break;
      }
      case 'impI': {
        if (L.concl.k !== 'imp') throw new ExportError('internal: →I');
        body = app('.imp_intro', hin, rehome(0, L.concl.a, same(0)));
        break;
      }
      case 'impE': {
        const [a, b] = [P(0), P(1)];
        const majFirst = a.concl.k === 'imp' && sameCtx(a, b) && deepEqual(a.concl.a, b.concl);
        body = majFirst ? app('.imp_elim', hin, same(0), same(1)) : app('.imp_elim', hin, same(1), same(0));
        break;
      }
      case 'botE':
        body = app('.bot_elim', `(Γ := ${cn})`, `(Γ' := ${this.ctx(at(P(0).focus))})`, 'rfl',
          this.fml(L.concl, c, map, vmap), hin, same(0));
        break;
      case 'nuI': case 'D': {
        const leaf = L.params.leaf as number, m = this.d.registry[leaf] as number;
        const nw = [c.bd, ...map.get(m)!];
        const map2 = new Map(map);
        map2.set(leaf, nw);
        const Pc: LCtx = { ps: [nw, ...c.ps], ents: c.ents, bd: c.bd + 1, focus: c.focus, op: c.op };
        const prem = this.line(L.cites[0], Pc, map2, vmap);
        body = L.rule === 'nuI' ? app('.nu_intro', hin, prem)
          : app('.D_open', 'rfl', `(m := ${plit(map.get(m)!)})`, '⟨_, rfl⟩', hin, prem);
        break;
      }
      case 'nuE': {
        const Pl = P(0);
        if (Pl.concl.k !== 'nu' || isBnd(Pl.concl.m)) throw new ExportError('internal: νE');
        const m = map.get(Pl.concl.m.free)!, l = map.get(L.params.target as number)!;
        body = app('.nu_elim', `(l := ${plit(l)})`, this.arrow(c.ps, m, l), hin, same(0));
        break;
      }
      case 'gotoI': {
        const t = map.get(P(0).focus)!;
        body = app('.goto_intro', `(t := ${plit(t)})`, named('ha', this.arrow(c.ps, c.focus, t)), hin, same(0));
        break;
      }
      case 'gotoE': {
        const from = map.get(P(0).focus)!;
        const prem = same(0);
        body = app('.goto_elim', `(t := ${plit(c.focus)})`, named('ha', this.arrow(c.ps, from, c.focus)), rOf(prem),
          prem);
        break;
      }
      case 'allI': {
        const [Pc, pv] = this.addEntry(c, vmap, L.params.x as string, map);
        body = app('.all_intro', hin, this.line(L.cites[0], Pc, map, pv));
        break;
      }
      case 'allE': case 'exI': {
        const t = L.params.term ? this.termDef(L.params.term as Term, c, map, vmap)
          : this.termLine(L.cites[1], c, map, vmap);
        body = app(L.rule === 'allE' ? '.all_elim' : '.ex_intro', t, hin, same(0));
        break;
      }
      case 'eqI':
        body = app('.eq_intro', L.params.term ? this.termDef(L.params.term as Term, c, map, vmap)
          : this.termLine(L.cites[0], c, map, vmap), hin);
        break;
      case 'exE': {
        // The ∃ line has the fewer variables; the other adds the eigenvariable y at the focus.
        const [a, b] = [P(0), P(1)];
        const [mk, nk] = a.concl.k === 'ex' && a.vars.length < b.vars.length ? [0, 1] : [1, 0];
        const M = P(mk), N = P(nk);
        if (M.concl.k !== 'ex') throw new ExportError('internal: ∃E');
        const y = N.vars.find((v) => !M.vars.includes(v))!;
        const [Pc, pv] = this.addEntry(c, vmap, y, map);
        const prem = this.line(L.cites[nk], Pc, map, pv);
        body = app('.ex_elim', hin, same(mk), rehome(nk, instVar(M.concl.b, fvar(y)), prem, Pc, pv));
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
          render(this.fml(phi, c, map, vmap, [{ pos: c.focus, ty: { k: 'base' } }]), 2, true));
        body = app('.eq_elim', `(φ := ${pn})`, this.termDef(E.a, c, map, vmap), this.termDef(E.b, c, map, vmap),
          hin, same(ek), same(lk));
        break;
      }
      case 'opnI': {
        // The premise is in Γ.openW y: y appended to its position's list again.
        const y = this.resolveAddr(L.params.y as Addr, vmap, [], this.refOf(map, []));
        const yp = lcontentPos(y), k = (c.op?.[pkey(yp)] ?? []).findIndex((z) => lkey(z) === lkey(y));
        if (k < 0) throw new ExportError('internal: ◇⁰I of a content not opened');
        const prem = this.line(L.cites[0], { ...c, op: withOpening(c.op ?? {}, y) }, map, vmap);
        body = app('.opn_intro', `(y := ${flat(laddrLean(y))})`, anon('_', 'rfl', this.mem(k)), hin, prem);
        break;
      }
      case 'opnE': {
        let found: [number, number] | null = null;
        for (const [mk, nk] of [[0, 1], [1, 0]] as const) {
          const M = P(mk), N = P(nk);
          if (M.concl.k === 'opn' && sameHyps(N.hyps, unionHyps(M.hyps, [{ node: M.focus, f: M.concl.b }])) &&
            deepEqual(openedOf(N), sortOpened([...openedOf(M), M.concl.y]))) { found = [mk, nk]; break; }
        }
        if (!found) throw new ExportError('internal: ◇⁰E');
        const [mk, nk] = found, M = P(mk);
        if (M.concl.k !== 'opn') throw new ExportError('internal: ◇⁰E');
        const y = this.resolveAddr(M.concl.y, vmap, [], this.refOf(map, []));
        const Pc: LCtx = { ...c, op: withOpening(c.op ?? {}, y) };
        const prem = this.line(L.cites[nk], Pc, map, vmap);
        body = app('.opn_elim', hin, same(mk), rehome(nk, M.concl.b, prem, Pc, vmap));
        break;
      }
      case 'eqhRefl': {
        const t = L.params.term ? this.termDef(L.params.term as Term, c, map, vmap)
          : this.termLine(L.cites[0], c, map, vmap);
        body = app('Proof.Img.cast', app('WFF.eqH_size', t, t), hin,
          app('Proof.Img.thm\'', app('Proof.eqH_refl', '_', t), rd));
        break;
      }
      case 'eqhSymm': {
        const [s, t] = this.eqTerms(P(0), c, map, vmap);
        body = app('Proof.Img.cast', app('WFF.eqH_size', t, s), hin,
          app('Proof.Img.eqH_symm', hin, this.eqIn(s, t, same(0), rd)));
        break;
      }
      case 'eqhTrans': {
        const [x, y] = [this.eqTerms(P(0), c, map, vmap), this.eqTerms(P(1), c, map, vmap)];
        const [k1, k2] = x[1] === y[0] ? [0, 1] : [1, 0];
        const [[s, t], [, r]] = k1 === 0 ? [x, y] : [y, x];
        body = app('Proof.Img.cast', app('WFF.eqH_size', s, r), hin,
          app('Proof.Img.eqH_trans', hin, this.eqIn(s, t, same(k1), rd),
            this.eqIn(t, r, same(k2), rd)));
        break;
      }
      case 'eqhE': {
        let found: [number, number, WFF, Ty] | null = null;
        for (const [ek, lk] of [[0, 1], [1, 0]] as const) {
          const r = asEqH(P(ek).concl, { free: P(ek).focus });
          if (!r) continue;
          const phi = abstractEq(P(lk).concl, L.concl, namedObj(r.T, r.s), namedObj(r.T, r.t));
          if (phi) { found = [ek, lk, phi, r.T]; break; }
        }
        if (!found) throw new ExportError('internal: ≡E');
        const [ek, lk, phi, Ty0] = found;
        const [s, t] = this.eqTerms(P(ek), c, map, vmap);
        const Tl = lty(Ty0, this.refOf(map, []));
        const v: TV = { ps: c.ps, bd: c.bd, focus: c.focus, expr: null, op: c.op ?? {} };
        const pn = `p${this.fmlNames.size}`;
        this.fmlNames.set(`phi|${pn}`, pn);
        this.out.push(`def ${pn} : WFF σ\n    ${render(app(`${cn}.bind`, ltyLean(Tl), this.wfTy(Tl, v)), 4, false, 3)} :=\n  ` +
          render(this.fml(phi, c, map, vmap, [{ pos: c.focus, ty: Tl }]), 2, true));
        body = app('Proof.Img.leibniz', `(φ := ${pn})`, `(t := ${s})`, `(s := ${t})`, hin, this.eqIn(s, t, same(ek), rd),
          same(lk));
        break;
      }
      case 'law': case 'lawInj': {
        body = this.law(L, c, map, vmap, cn, names, same, rd);
        break;
      }
      default: throw new ExportError(`line ${i + 1}: rule ${L.rule} cannot be exported yet`);
    }

    const name = this.newName(i, key);
    const concl = this.fml(L.concl, c, map, vmap);
    const ty = `Proof.Img σ ${cn} [${names.join(', ')}]`;
    const cs = render(concl, 4, false, 3);
    this.out.push(`/-- Line ${i + 1} (${L.rule}). -/\ndef ${name} : ${ty}\n    ${cs}\n    ${rd} :=\n  ` +
      render(body, 2, true));
    this.readingOf.set(name, rd);
    return name;
  }

  /* -------------------------------------------------------------- ≡ and the strong laws */

  /** A `≡` line's two objects, as `def`s of Lean terms (η-long, as Lean's). */
  private eqTerms(E: FormulaLine, c: LCtx, map: Map<number, Pos>, vmap: VMap): [string, string] {
    const r = asEqH(E.concl, { free: E.focus });
    if (!r) throw new ExportError('internal: not a ≡ line');
    return [this.termDef(namedObj(r.T, r.s), c, map, vmap), this.termDef(namedObj(r.T, r.t), c, map, vmap)];
  }
  /** A line `s ≡ t`, written out, cast into Lean's `WFF.eqH` (the fuel equation, a term). */
  private eqIn(s: string, t: string, prem: string, r: string): T {
    return app('Proof.Img.cast', `(WFF.eqH_size ${s} ${t}).symm`, named('hin', r), prem);
  }

  /** A strong law's line: the law step in a `def` of its own (its proofs elaborated before any
   *  cast, plan §11.4), then cast to the line's written-out formula by unfolding `≡` and `Term.eta`
   *  with fuel. */
  private law(L: FormulaLine, c: LCtx, map: Map<number, Pos>, vmap: VMap, cn: string, names: string[],
    same: (k: number) => string, rd: string): T {
    const hin = named('hin', rd);
    const p = L.params as { law?: string; half?: string; kind: Kind; other?: number; ty?: Ty };
    const f = c.focus, kind = p.kind, k = ++this.aux;
    const v: TV = { ps: c.ps, bd: c.bd, focus: f, expr: null, op: c.op ?? {} };
    const wf = (t: LTy, at: TV = v): T => this.wfTy(t, at);
    const H = `(H := [${names.join(', ')}])`;
    const other = kind === 'loop' ? f : kind === 'ser' ? null : map.get(p.other as number)!;
    const ar = (a: Pos, b: Pos) => flat(this.arrow(c.ps, a, b));
    /** The pair: `ArrowK` (K, T, B) or `LiftK` (4, 5), as a theorem of its own. */
    const pair = (law: string): string => {
      const t = other!;
      let ty: string, pf: string;
      if (kind === 'comp' || kind === 'eucl') {
        const [a, b] = law === 'onto' && kind === 'eucl' ? [t, f] : [f, t];
        ty = `${cn}.tree.LiftK .${kind} ${plit(a)} ${plit(b)}`;
        pf = `⟨rfl, ${kind === 'comp' ? ar(f, t) : law === 'onto' ? ar(f, t) : ar(t, f)}⟩`;
      } else {
        ty = `${cn}.tree.ArrowK .${kind} ${plit(f)} ${plit(t)}`;
        pf = kind === 'edge' ? `(${ar(f, t)} : ${cn}.tree.Arrow ${plit(f)} ${plit(t)})`
          : kind === 'loop' ? `⟨rfl, rfl, ${ar(f, f)}⟩` : `⟨rfl, ${ar(f, t)}, ${ar(t, f)}⟩`;
      }
      this.out.push(`theorem hp${k} : ${ty} :=\n  ${pf}`);
      return `hp${k}`;
    };
    /** The cast's lemmas: the row's formula, then `≡` and `Term.eta` with fuel. */
    const unfold = (fm?: string) => `${fm ? `${fm}, ` : ''}WFF.eqH_size, Term.eta_size`;
    let step: T;
    if (L.rule === 'lawInj') {
      const r = asEqH(L.concl, { free: L.focus });
      if (!r) throw new ExportError('internal: law (inj)');
      const [x, y] = [this.termDef(namedObj(r.T, r.s), c, map, vmap), this.termDef(namedObj(r.T, r.t), c, map, vmap)];
      const half = r.T.k === 'nu' ? 'box' : 'dia';
      const lift = kind === 'comp' || kind === 'eucl';
      const ctor = lift ? (half === 'box' ? '.liftB' : '.liftD') : `.${half}`;
      const fm = half === 'box' ? 'WFF.eqHNu' : lift ? 'WFF.eqHDiaNu' : 'WFF.eqHDiaBoth';
      const prem = app('Proof.Img.cast', `(by simp only [${fm}, WFF.eqH_size]; rfl)`, hin, same(0));
      step = app('Proof.Img.law', app(ctor, `(k := .${kind})`, 'rfl', pair('inj'), x, y), hin, prem);
      return this.lawStep(k, cn, names, step, unfold(), rd);
    } else {
      const T0 = lty(p.ty as Ty, this.refOf(map, []));
      const half = p.half as string, law = p.law as string;
      const body = T0.k === 'nu' ? T0.b : T0.k === 'dia' ? T0.a : null;
      if (!body) throw new ExportError('internal: a law\'s type');
      let inst: T, fm: string;
      if (kind === 'ser') {
        // D's rows: in Γ.nu Γ.focus Γ.here, at the new branch.
        const nw = [c.bd, ...f];
        const nv: TV = { ...v, ps: [nw, ...c.ps], bd: c.bd + 1 };
        const ctor = `.${law}${half === 'box' ? 'Box' : 'Dia'}D`;
        const hT = half === 'box' ? ltyInst(body, nw) : { k: 'at' as const, w: { free: nw }, a: ltyInst(body, nw) };
        inst = app(ctor, 'rfl', 'rfl', `(${half === 'box' ? 'B' : 'A'} := ${flat(ltyLean(body))})`, wf(hT, nv), wf(T0, nv));
        fm = `WFF.${law}${half === 'box' ? 'Box' : 'Dia'}`;
      } else if (kind === 'comp' || kind === 'eucl') {
        const A = half === 'box' ? (body as { a: LTy }).a : body;
        const atT: LTy = { k: 'at', w: { free: other! }, a: T0 };
        const ctor = `.ontoLift${half === 'box' ? 'B' : 'D'}${kind === 'eucl' ? 'E' : ''}`;
        const [h1, h2] = kind === 'comp' ? [wf(atT), wf(T0)] : [wf(T0), wf(atT)];
        inst = app(ctor, 'rfl', pair('onto'), `(A := ${flat(ltyLean(A))})`, h1, h2);
        fm = `WFF${ctor}`;
      } else {
        const t = other!;
        const hT = half === 'box' ? ltyInst(body, t) : { k: 'at' as const, w: { free: t }, a: ltyInst(body, t) };
        inst = app(half === 'box' ? '.ontoBox' : '.ontoDia', `(k := .${kind})`,
          `(${half === 'box' ? 'B' : 'A'} := ${flat(ltyLean(body))})`, 'rfl', pair('onto'), wf(hT), wf(T0));
        fm = half === 'box' ? 'WFF.ontoBox' : 'WFF.ontoDia';
      }
      step = app('Proof.Img.law', H, inst, hin, app('.top_intro', hin));
      return this.lawStep(k, cn, names, step, unfold(fm), rd);
    }
  }

  private lawStep(k: number, cn: string, names: string[], step: T, unfold: string, r: string): T {
    this.out.push(`/-- A strong law's step, elaborated before the cast. -/\ndef law${k} :=\n  ` +
      `(${render(step, 3, true)} :\n    Proof.Img σ ${cn} [${names.join(', ')}] _ ${r})`);
    return app('Proof.Img.cast', `(by simp only [${unfold}]; rfl)`, named('hin', r), `law${k}`);
  }
}
