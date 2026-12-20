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
 * * **Stage 3** (plan §10.6): with a variable of a type other than ι, contexts are `Ctx.ofTy`, each
 *   entry's type proved well formed on the positions alone.  A quantifier's type is written with
 *   its `hT` (`View.wfTy_*`, the view found from the expected type; `ν.B`'s body at the view's next
 *   branch, `Tree.WfTy.nu_of_bd`).  Addresses are typed step by step (`Tree.Ref`), terms written by
 *   their introductions (`Term.nutm (V := …)` naming its view), a variable of another type η-long
 *   (`Term.eta`).  A term line of stage 3 is written from its term: the line cited by a formula line
 *   has no frozen node.  Frozen positions (a term's own branch, a type's new one) start no B or 5
 *   arrow.
 * * **Stage 4a** (plan §11.4): with an opened content on some line, contexts are `Ctx.ofTO`, each
 *   position's openings listed and proved possible contents (`Tree.Wit`).  The lists are kept exactly
 *   as Lean's rules make them: `◇⁰I`'s and `◇⁰E`'s premises have the content appended (Lean's
 *   `Γ.openW y`, a repeat if it is there already), as has a `◇⁰`'s body and a `diatm` body (its
 *   own branch's list is the held object's content).  A content's `Ref` proof finds it in the list;
 *   a hypothesis's smallest context has the openings its formula needs (found by writing it once).
 *   `◇A` is proved well formed by `View.wfTy_dia`, and an address of `◇A` is η-long `Term.diatm`.
 */
import { isTermLine, type Derivation, type FormulaLine, type Hyp, type Line, type TermLine } from '../core/line';
import { isTheorem, openedOf, sameCtx, sameHyps, sortOpened, unionHyps } from '../core/line';
import { abstractPair, deepEqual, freeNodes, freeVars, fvar, instVar, isBnd, type Addr, type Term, type Ty, type WFF,
  type WRef } from '../core/syntax';
import { AXIOM_INFO, strongRows, type Axiom, type Kind, type ModalSys } from '../core/system';
import { abstractEq, asEqH, named as namedObj } from '../core/eqh';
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
type T = string | { k: 'app'; f: string; a: T[] } | { k: 'anon'; a: T[] } | { k: 'named'; n: string; a: T }
  | { k: 'seq'; open: string; close: string; a: T[] };
const app = (f: string, ...a: T[]): T => ({ k: 'app', f, a });
const anon = (...a: T[]): T => ({ k: 'anon', a });
const named = (n: string, a: T): T => ({ k: 'named', n, a });
/** A list `[a, …]` or a tuple `(a, …)`, broken across lines as an anonymous constructor is. */
const list = (...a: T[]): T => ({ k: 'seq', open: '[', close: ']', a });
const tuple = (...a: T[]): T => ({ k: 'seq', open: '(', close: ')', a });

function flat(t: T): string {
  if (typeof t === 'string') return t;
  switch (t.k) {
    case 'app': return `(${[t.f, ...t.a.map(flat)].join(' ')})`;
    case 'anon': return `⟨${t.a.map(flat).join(', ')}⟩`;
    case 'seq': return `${t.open}${t.a.map(flat).join(', ')}${t.close}`;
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

/** The arrows of a tree of positions with Lean proof terms (`Tree.Arrow` constructors).  A frozen
 *  position (a term's own branch, or a type's new branch) starts no B or 5 arrow (Lean `Free`). */
function arrowProofs(ps: Pos[], sys: ModalSys, frozen: ReadonlySet<string> = new Set()): Map<string, T> {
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
      if (sys.B && !frozen.has(pkey(b))) add(b, a, app('.symm', 'rfl', FR, ab));
      for (const [c, d] of list) {
        // The middle position named: Lean cannot always infer it (an edge's branch number).
        if (sys.Four && pkey(b) === pkey(c)) add(a, d, app('.trans', `(q := ${plit(b)})`, 'rfl', ab, A.get(key(c, d))!));
        if (sys.Five && pkey(a) === pkey(c) && !frozen.has(pkey(b)))
          add(b, d, app('.eucl', `(p := ${plit(a)})`, 'rfl', FR, ab, A.get(key(c, d))!));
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
 *  positions. */
type LStep = { k: 'fst' } | { k: 'snd' } | { k: 'app' | 'at' | 'dia'; w: Pos };
interface LAddr { root: { pos: Pos; name: string; ty: LTy }; steps: LStep[] }
const laddrLean = (a: LAddr): T => a.steps.reduce<T>((e, st) => app('.step', e,
  st.k === 'fst' || st.k === 'snd' ? `.${st.k}` : app(`.${st.k}`, app('.free', plit(st.w)))),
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
/** Where a term is formed: the tree's positions, next branch, focus, frozen positions, openings,
 *  and the view as a Lean expression (when it must be named).  `miss`: collects the contents not
 *  opened (a hypothesis's context is found that way) instead of failing. */
interface TV {
  ps: Pos[]; bd: number; focus: Pos; frozen: Set<string>; expr: string | null; op: LOpened;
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
  /** Contexts: `Ctx.ofPos` (no variables), `Ctx.ofEnt` (variables, all of type ι), `Ctx.ofTy`
   *  (some variable of another type), `Ctx.ofTO` (some line has an opened content). */
  private mode: 'pos' | 'ent' | 'ty' | 'to';
  private get ent() { return this.mode !== 'pos'; }
  private get typed() { return this.mode === 'ty' || this.mode === 'to'; }

  constructor(private d: Derivation) {
    const used = new Set(d.lines.flatMap((L) => L.vars));
    this.mode = d.lines.some((L) => L.opened?.length) ? 'to' : !used.size ? 'pos'
      : [...used].some((x) => d.variables[x]?.ty.k !== 'base') ? 'ty' : 'ent';
  }

  /** The context's list as a term: in `Ctx.ofTO` mode a list of triples that the layout can break,
   *  otherwise as `pairs`. */
  private pairsT(c: LCtx): T {
    if (this.mode !== 'to') return this.pairs(c);
    return list(...c.ps.map((p) => tuple(plit(p), list(...entList(c, p).map(ltyLean)),
      list(...(c.op?.[pkey(p)] ?? []).map(laddrLean)))));
  }

  /** A context's entries as `Ctx.ofEnt`'s counts or `Ctx.ofTy`'s type lists, with `Ctx.ofTO`'s
   *  openings. */
  private pairs(c: LCtx): string {
    return `[${c.ps.map((p) => `(${plit(p)}, ${this.typed
      ? `[${entList(c, p).map((t) => flat(ltyLean(t))).join(', ')}]` : entsOf(c, p)}${this.mode === 'to'
      ? `, [${(c.op?.[pkey(p)] ?? []).map(lkey).join(', ')}]` : ''})`).join(', ')}]`;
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
   *  so the list ends as `[a0, a1, …]` (`Proof.Raw.reseat`). */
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
    const k = this.ent ? `${this.pairs(c)}|${c.bd}|${plit(c.focus)}` : `${pslit(c.ps)}|${c.bd}|${plit(c.focus)}`;
    let n = this.ctxNames.get(k);
    if (!n) {
      n = `c${this.ctxNames.size}`;
      this.ctxNames.set(k, n);
      const t = this.mode === 'to'
        ? app('Ctx.ofTO', this.pairsT(c), String(c.bd), plit(c.focus), '(by decide)', '(by decide)', '(by decide)', this.entsWf(c),
          this.openWf(c))
        : this.mode === 'ty'
        ? app('Ctx.ofTy', this.pairs(c), String(c.bd), plit(c.focus), '(by decide)', '(by decide)', '(by decide)', this.entsWf(c))
        : this.ent ? app('Ctx.ofEnt', this.pairs(c), String(c.bd), plit(c.focus), '(by decide)', '(by decide)', '(by decide)')
          : app('Ctx.ofPos', pslit(c.ps), String(c.bd), plit(c.focus), '(by decide)', '(by decide)', '(by decide)');
      this.out.push(`def ${n} : Ctx :=\n  ${render(t, 2, true)}`);
    }
    return n;
  }

  /** `Ctx.ofTy`'s side condition: every entry's type well formed at its position, on the positions
   *  alone (`Tree.ofPos`), each proof stated at that view. */
  private entsWf(c: LCtx): T {
    const none = '(fun _ h => by cases h)';
    let outer: T = none;
    for (let i = c.ps.length - 1; i >= 0; i--) {
      const p = c.ps[i];
      let inner: T = none;
      const ts = entList(c, p);
      for (let j = ts.length - 1; j >= 0; j--) {
        const v = app('Ctx.ofPos', pslit(c.ps), String(c.bd), plit(p), '(by decide)', '(by decide)', '(by decide)');
        const pf = app('show', app('View.WfTy', `${flat(v)}.toView`, ltyLean(ts[j])), 'from',
          this.wfTy(ts[j], { ps: c.ps, bd: c.bd, focus: p, frozen: new Set(), expr: null, op: {} }));
        inner = app('List.forall_mem_cons.mpr', anon(pf, inner));
      }
      outer = app('List.forall_mem_cons.mpr', anon(inner, outer));
    }
    return outer;
  }

  /** `Ctx.ofTO`'s openings: each lives at its position, a possible content of the tree (`Tree.Wit`:
   *  the holder's `Ref` and an arrow to where the content lives). */
  private openWf(c: LCtx): T {
    const none = '(fun _ h => by cases h)';
    const v: TV = { ps: c.ps, bd: c.bd, focus: c.focus, frozen: new Set(), expr: null, op: c.op ?? {} };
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

  /** `V.WfTy T` at a view found from the expected type (`View.wfTy_*`): `ν.B` from its body at the
   *  view's next branch (taken frozen: the fewest arrows), `@t A` from an arrow and `A` at `t`. */
  private wfTy(t: LTy, v: TV): T {
    switch (t.k) {
      case 'base': return '.base';
      case 'unit': return '.unit';
      case 'prod': return app('View.wfTy_prod', this.wfTy(t.a, v), this.wfTy(t.b, v));
      case 'at': {
        if (!('free' in t.w)) throw new ExportError('internal: @ at a bound world');
        const w = t.w.free;
        return app('View.wfTy_at', this.arrow(v.ps, v.focus, w, v.frozen), this.wfTy(t.a, { ...v, focus: w }));
      }
      case 'nu': {
        const c = [v.bd, ...v.focus];
        const inner = this.wfTy(ltyInst(t.b, c), { ps: [c, ...v.ps], bd: v.bd + 1, focus: v.focus,
          frozen: new Set([...v.frozen, pkey(c)]), expr: null, op: v.op });
        return app('View.wfTy_nu', this.supp(t.b, 1), app('fun _ =>', inner));
      }
      case 'dia': {
        const c = [v.bd, ...v.focus];
        const inner = this.wfTy(ltyInst(t.a, c), { ps: [c, ...v.ps], bd: v.bd + 1, focus: c,
          frozen: new Set([...v.frozen, pkey(c)]), expr: null, op: v.op });
        return app('View.wfTy_dia', this.supp(t.a, 1), app('fun _ =>', inner));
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

  /** `Δ.Inc Γ` for contexts (named) of these shapes (same focus). */
  private incT(dn: string, from: LCtx, gn: string, to: LCtx): T {
    if (this.mode === 'to')
      return app('Ctx.inc_of_ofTO', `(Δ := ${dn})`, `(Γ := ${gn})`, named('ps', this.pairsT(from)),
        named('ps\'', this.pairsT(to)), 'rfl', 'rfl', 'rfl', 'rfl');
    if (this.mode === 'ty')
      return app('Ctx.inc_of_ofTy', `(Δ := ${dn})`, `(Γ := ${gn})`, `(ps := ${this.pairs(from)})`,
        `(ps' := ${this.pairs(to)})`, 'rfl', 'rfl', 'rfl', 'rfl');
    return this.ent
      ? app('Ctx.inc_of_ofEnt', `(Δ := ${dn})`, `(Γ := ${gn})`, `(ps := ${this.pairs(from)})`, `(ps' := ${this.pairs(to)})`,
        'rfl', 'rfl', 'rfl', 'rfl')
      : app('Ctx.inc_of_ofPos', `(Δ := ${dn})`, `(Γ := ${gn})`, `(ps := ${pslit(from.ps)})`, `(ps' := ${pslit(to.ps)})`,
        'rfl', 'rfl', 'rfl', '(by decide)');
  }
  /** `Δ.In Γ`. */
  private inT(dn: string, from: LCtx, gn: string, to: LCtx): T {
    if (this.mode === 'to')
      return app('Ctx.in_of_ofTO', `(Δ := ${dn})`, `(Γ := ${gn})`, named('ps', this.pairsT(from)),
        named('ps\'', this.pairsT(to)), 'rfl', 'rfl', 'rfl');
    if (this.mode === 'ty')
      return app('Ctx.in_of_ofTy', `(Δ := ${dn})`, `(Γ := ${gn})`, `(ps := ${this.pairs(from)})`,
        `(ps' := ${this.pairs(to)})`, 'rfl', 'rfl', 'rfl');
    return this.ent
      ? app('Ctx.in_of_ofEnt', `(Δ := ${dn})`, `(Γ := ${gn})`, `(ps := ${this.pairs(from)})`, `(ps' := ${this.pairs(to)})`,
        'rfl', 'rfl', 'rfl')
      : app('Ctx.in_of_ofPos', `(Δ := ${dn})`, `(Γ := ${gn})`, `(ps := ${pslit(from.ps)})`, `(ps' := ${pslit(to.ps)})`,
        'rfl', 'rfl', '(by decide)');
  }

  private arrows(ps: Pos[], frozen: ReadonlySet<string> = new Set()): Map<string, T> {
    const k = `${pslit(ps)}|${[...frozen].sort().join(';')}`;
    let A = this.arrowMemo.get(k);
    if (!A) { A = arrowProofs(ps, this.d.system, frozen); this.arrowMemo.set(k, A); }
    return A;
  }
  private arrow(ps: Pos[], a: Pos, b: Pos, frozen: ReadonlySet<string> = new Set()): T {
    const t = this.arrows(ps, frozen).get(`${pkey(a)}>${pkey(b)}`);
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
          e = app('.step', e, app('.app', app('.free', plit(st.w))));
          proof = anon('_', proof, this.arrow(v.ps, pos, st.w, v.frozen), 'rfl');
          ty = ltyInst(ty.b, st.w);
          break;
        }
        case 'at': {
          if (ty.k !== 'at') throw new ExportError('internal: @w off an @ type');
          e = app('.step', e, app('.at', app('.free', plit(st.w))));
          [pos, ty] = [st.w, ty.a];
          break;
        }
        case 'dia': {
          if (ty.k !== 'dia') throw new ExportError('internal: a content off a ◇ type');
          const ar = this.arrow(v.ps, pos, st.w, v.frozen);
          e = app('.step', e, app('.dia', app('.free', plit(st.w))));
          if (wit && i === a.steps.length - 1) proof = anon('_', '_', proof, ar, 'rfl');
          else {
            const here: LAddr = { root: a.root, steps: a.steps.slice(0, i + 1) };
            const list = v.op[pkey(st.w)] ?? [], k = list.findIndex((y) => lkey(y) === lkey(here));
            if (k < 0 && !v.miss) throw new ExportError(`internal: ${flat(e)} is not opened here`);
            if (k < 0) v.miss!.set(lkey(here), here);
            proof = anon('_', proof, ar, 'rfl', '_', '_', 'rfl', 'rfl', k < 0 ? 'sorry' : this.mem(k));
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
        const inner = this.eta({ ...step({ k: 'app', w: c }, app('.step', a.e, app('.app', app('.free', plit(c))))),
          proof: anon('_', a.proof, this.arrow(ch.ps, a.pos, c, ch.frozen), 'rfl'), pos: a.pos, ty: ltyInst(t.b, c) }, ch);
        return app('Term.nutm', `(V := ${v.expr})`, inner);
      }
      case 'at': {
        if (!('free' in t.w)) throw new ExportError('internal: @ at a bound world');
        const w = t.w.free;
        return app('.atm', plit(w), this.arrow(v.ps, v.focus, w, v.frozen),
          this.eta({ ...step({ k: 'at', w }, app('.step', a.e, app('.at', app('.free', plit(w))))), proof: a.proof, pos: w,
            ty: t.a }, this.atView(v, w)));
      }
      case 'dia': {
        // `diatm` built on the address itself, its content at the term's own branch (opened there).
        const ch = this.child(v), c = ch.ps[0];
        const hx = anon('_', 'rfl', a.proof);
        const body = this.diaBody(v, ch, a.la, hx);
        const k = body.op[pkey(c)].length - 1;
        const inner = this.eta({ ...step({ k: 'dia', w: c }, app('.step', a.e, app('.dia', app('.free', plit(c))))),
          proof: anon('_', a.proof, this.arrow(ch.ps, a.pos, c, ch.frozen), 'rfl', '_', '_', 'rfl', 'rfl', this.mem(k)),
          pos: c, ty: ltyInst(t.a, c) }, body);
        return app('Term.diatm', `(V := ${v.expr})`, a.e, hx, this.wfTyAt(ltyInst(t.a, c), ch, c), inner);
      }
    }
  }

  /** A `diatm` body's view (Lean `View.diaBody`): the term's own branch `c` (`ch`, the child view),
   *  moved to, with `x⦃c⦄` opened there. */
  private diaBody(v: TV, ch: TV, x: LAddr, hx: T): TV {
    const c = ch.ps[0];
    const y: LAddr = { root: x.root, steps: [...x.steps, { k: 'dia', w: c }] };
    const ex = v.expr && (v.expr.includes(' ') ? `(${v.expr})` : v.expr);
    return { ...ch, focus: c, op: withOpening(ch.op, y),
      expr: ex && `(View.diaBody ${ex} ${flat(laddrLean(x))} ${flat(hx)})` };
  }

  /** `Tree.WfTy` of a type at position `c` of a view's tree (as `Term.diatm`'s `hA` asks), through
   *  `View.WfTy` at that view seen from `c`. */
  private wfTyAt(t: LTy, v: TV, c: Pos): T {
    const pf = this.wfTy(t, { ...v, focus: c, expr: null });
    if (t.k === 'base' || t.k === 'unit') return pf;
    if (!v.expr) throw new ExportError('internal: a possible object\'s term with no view to name');
    return app('show', app('View.WfTy', `(${v.expr}.at ${plit(c)} ⟨_, rfl⟩)`, ltyLean(t)), 'from', pf);
  }

  /** A term's own branch: a frozen child of the focus (Lean `View.child`). */
  private child(v: TV): TV {
    const c = [v.bd, ...v.focus];
    return { ps: [c, ...v.ps], bd: v.bd + 1, focus: v.focus, frozen: new Set([...v.frozen, pkey(c)]), op: v.op,
      miss: v.miss, expr: v.expr && `${v.expr.includes(' ') ? `(${v.expr})` : v.expr}.child` };
  }
  /** The same view seen from `w` (Lean `View.at`). */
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
        return { e: app('.atm', plit(w), this.arrow(v.ps, v.focus, w, v.frozen), b.e), ty: { k: 'at', w: { free: w }, a: b.ty } };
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
    const go = (g: WFF, ps: Pos[], bd: number, focus: Pos, bound: Pos[], binders: Bind[]): T => {
      const ref = this.refOf(map, bound);
      const v: TV = { ps, bd, focus, frozen: new Set(), expr: null, op, miss };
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
          return app(`.${g.k}`, go(g.a, ps, bd, focus, bound, binders), go(g.b, ps, bd, focus, bound, binders));
        case 'all': case 'ex': {
          const T0 = lty(g.ty, ref);
          return app(`.${g.k}`, ltyLean(T0), this.wfTy(T0, v),
            go(g.b, ps, bd, focus, bound, [...binders, { pos: focus, ty: T0 }]));
        }
        case 'nu': {
          const m = ref(g.m), nw = [bd, ...m];
          return app('.nu', plit(m), '⟨_, rfl⟩', go(g.b, [nw, ...ps], bd + 1, focus, [nw, ...bound], binders));
        }
        case 'goto': {
          const t = ref(g.t);
          return app('.goto', plit(t), this.arrow(ps, focus, t), go(g.b, ps, bd, t, bound, binders));
        }
        case 'opn': {
          // ◇⁰_y φ: φ in the tree with y opened where it lives (Lean `Ctx.openW`).
          const y = this.resolveAddr(g.y, vmap, binders, ref);
          const w = this.proveAddr(y, v, true);
          const saved = op;
          op = withOpening(op, y);
          const b = go(g.b, ps, bd, focus, bound, binders);
          op = saved;
          return app('.opn', w.e, w.proof, b);
        }
      }
    };
    return go(f, c.ps, c.bd, c.focus, [], binders0);
  }

  /** A term a rule takes, as a `def` of its own at context `c`, typed. */
  private termDef(t: Term, c: LCtx, map: Map<number, Pos>, vmap: VMap): string {
    const cn = this.ctx(c);
    const r = this.term(t, { ps: c.ps, bd: c.bd, focus: c.focus, frozen: new Set(), expr: `${cn}.toView`, op: c.op ?? {} },
      vmap, [], map, []);
    const k = `${cn}|${flat(r.e)}`;
    let n = this.termNames.get(k);
    if (!n) {
      n = `t${this.termNames.size}`;
      this.termNames.set(k, n);
      this.out.push(`def ${n} : Term σ ${cn}.toView ${flat(ltyLean(r.ty))} :=\n  ${render(r.e, 2, true)}`);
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
    if (this.mode === 'to') {
      // The openings the formula needs: the contents it reads as values, not opened by a ◇⁰ of its own.
      const miss = new Map<string, LAddr>();
      this.fml(h.f, { ...c, op: {} }, map, vmap, [], miss);
      let op: LOpened = {};
      for (const k of [...miss.keys()].sort()) op = withOpening(op, miss.get(k)!);
      c.op = op;
    }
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
    // formula line has no frozen node: its view is the formula line's).
    if (!plainTerm(L.term) || L.ty.k !== 'base') return this.termDef(L.term, c, map, vmap);
    if (L.rule === 'Wt') return this.termLine(L.cites[0], c, map, vmap);
    const { key, known } = this.occName(i, c, map, vmap);
    if (known) return known;
    const cn = this.ctx(c);
    let body: T;
    switch (L.rule) {
      case 'var': body = this.term(L.term, { ps: c.ps, bd: c.bd, focus: c.focus, frozen: new Set(), expr: null,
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
    const hl = this.hypList(L, map, vmap, c);
    const names = hl.map((h) => h.name);
    const cn = this.ctx(c);
    let body: T;

    // Re-homing the hypothesis φ at the focus of the premise context `pc` before →I, ∨E, ∃E discharge it.
    const rehome = (k: number, phi: WFF, prem: string, pc: LCtx = c, pv: VMap = vmap) => {
      const pcn = this.ctx(pc);
      const h = this.hyp({ node: L.focus, f: phi }, map, pv, pc);
      const pn = this.hypList(P(k), map, pv, pc).map((x) => x.name);
      return app('Proof.Raw.rehome', `(Γ := ${pcn})`, `(Δ := ${h.ctx})`, `(ψ := ${h.fml})`, this.incT(h.ctx, h.c, pcn, pc),
        'rfl', this.hypsIn(hl, pcn, pc), this.subOr(pn, h.name, names), prem);
    };

    switch (L.rule) {
      case 'hyp': {
        const h = this.hyp({ node: L.focus, f: L.concl }, map, vmap, c);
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
        const Pc: LCtx = { ps: [nw, ...c.ps], ents: c.ents, bd: c.bd + 1, focus: c.focus, op: c.op };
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
        const [Pc, pv] = this.addEntry(c, vmap, L.params.x as string, map);
        body = app('.all_intro', this.line(L.cites[0], Pc, map, pv));
        break;
      }
      case 'allE': case 'exI': {
        const t = L.params.term ? this.termDef(L.params.term as Term, c, map, vmap)
          : this.termLine(L.cites[1], c, map, vmap);
        body = app(L.rule === 'allE' ? '.all_elim' : '.ex_intro', t, same(0));
        break;
      }
      case 'eqI':
        body = app('.eq_intro', L.params.term ? this.termDef(L.params.term as Term, c, map, vmap)
          : this.termLine(L.cites[0], c, map, vmap));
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
          render(this.fml(phi, c, map, vmap, [{ pos: c.focus, ty: { k: 'base' } }]), 2, true));
        body = app('.eq_elim', `(φ := ${pn})`, this.termDef(E.a, c, map, vmap), this.termDef(E.b, c, map, vmap),
          same(ek), same(lk));
        break;
      }
      case 'opnI': {
        // The premise is in Γ.openW y: y appended to its position's list again.
        const y = this.resolveAddr(L.params.y as Addr, vmap, [], this.refOf(map, []));
        const yp = lcontentPos(y), k = (c.op?.[pkey(yp)] ?? []).findIndex((z) => lkey(z) === lkey(y));
        if (k < 0) throw new ExportError('internal: ◇⁰I of a content not opened');
        const prem = this.line(L.cites[0], { ...c, op: withOpening(c.op ?? {}, y) }, map, vmap);
        body = app('.opn_intro', `(y := ${flat(laddrLean(y))})`, anon(plit(yp), '_', 'rfl', 'rfl', this.mem(k)), prem);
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
        body = app('.opn_elim', same(mk), rehome(nk, M.concl.b, prem, Pc, vmap));
        break;
      }
      case 'eqhRefl': {
        const t = L.params.term ? this.termDef(L.params.term as Term, c, map, vmap)
          : this.termLine(L.cites[0], c, map, vmap);
        const refl: T = app('Proof.Raw.eqH_refl', '_', t);
        body = app('Proof.Raw.cast', app('WFF.eqH_size', t, t),
          names.length ? app('Proof.Raw.addHyps', refl, '(fun _ h => by cases h)') : refl);
        break;
      }
      case 'eqhSymm': {
        const [s, t] = this.eqTerms(P(0), c, map, vmap);
        body = app('Proof.Raw.cast', app('WFF.eqH_size', t, s), app('Proof.Raw.eqH_symm', this.eqIn(s, t, same(0))));
        break;
      }
      case 'eqhTrans': {
        const [x, y] = [this.eqTerms(P(0), c, map, vmap), this.eqTerms(P(1), c, map, vmap)];
        const [k1, k2] = x[1] === y[0] ? [0, 1] : [1, 0];
        const [[s, t], [, r]] = k1 === 0 ? [x, y] : [y, x];
        body = app('Proof.Raw.cast', app('WFF.eqH_size', s, r),
          app('Proof.Raw.eqH_trans', this.eqIn(s, t, same(k1)), this.eqIn(t, r, same(k2))));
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
        const v: TV = { ps: c.ps, bd: c.bd, focus: c.focus, frozen: new Set(), expr: null, op: c.op ?? {} };
        const pn = `p${this.fmlNames.size}`;
        this.fmlNames.set(`phi|${pn}`, pn);
        this.out.push(`def ${pn} : WFF σ\n    ${render(app(`${cn}.bind`, ltyLean(Tl), this.wfTy(Tl, v)), 4, false, 3)} :=\n  ` +
          render(this.fml(phi, c, map, vmap, [{ pos: c.focus, ty: Tl }]), 2, true));
        body = app('Proof.Raw.leibniz', `(φ := ${pn})`, `(t := ${s})`, `(s := ${t})`, this.eqIn(s, t, same(ek)), same(lk));
        break;
      }
      case 'law': case 'lawInj': {
        body = this.law(L, c, map, vmap, cn, names, same);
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

  /* -------------------------------------------------------------- ≡ and the strong laws */

  /** A `≡` line's two objects, as `def`s of Lean terms (η-long, as Lean's). */
  private eqTerms(E: FormulaLine, c: LCtx, map: Map<number, Pos>, vmap: VMap): [string, string] {
    const r = asEqH(E.concl, { free: E.focus });
    if (!r) throw new ExportError('internal: not a ≡ line');
    return [this.termDef(namedObj(r.T, r.s), c, map, vmap), this.termDef(namedObj(r.T, r.t), c, map, vmap)];
  }
  /** A line `s ≡ t`, written out, cast into Lean's `WFF.eqH` (the fuel equation, a term). */
  private eqIn(s: string, t: string, prem: string): T {
    return app('Proof.Raw.cast', `(WFF.eqH_size ${s} ${t}).symm`, prem);
  }

  /** A strong law's line: the law step in a `def` of its own (its proofs elaborated before any
   *  cast, plan §11.4), then cast to the line's written-out formula by unfolding `≡` and `Term.eta`
   *  with fuel. */
  private law(L: FormulaLine, c: LCtx, map: Map<number, Pos>, vmap: VMap, cn: string, names: string[],
    same: (k: number) => string): T {
    const p = L.params as { law?: string; half?: string; kind: Kind; other?: number; ty?: Ty };
    const f = c.focus, kind = p.kind, k = ++this.aux;
    const v: TV = { ps: c.ps, bd: c.bd, focus: f, frozen: new Set(), expr: null, op: c.op ?? {} };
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
      const prem = app('Proof.Raw.cast', `(by simp only [${fm}, WFF.eqH_size]; rfl)`, same(0));
      step = app('Proof.Raw.law', app(ctor, `(k := .${kind})`, 'rfl', pair('inj'), x, y), prem);
      return this.lawStep(k, cn, names, step, unfold());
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
      step = app('Proof.Raw.law', H, inst, '.top_intro');
      return this.lawStep(k, cn, names, step, unfold(fm));
    }
  }

  private lawStep(k: number, cn: string, names: string[], step: T, unfold: string): T {
    this.out.push(`/-- A strong law's step, elaborated before the cast. -/\ndef law${k} :=\n  ` +
      `(${render(step, 3, true)} :\n    Proof.Raw σ ${cn} [${names.join(', ')}] _)`);
    return app('Proof.Raw.cast', `(by simp only [${unfold}]; rfl)`, `law${k}`);
  }
}
