/**
 * Flat export (plan §13.3 step 5): a flat derivation becomes a Lean file whose V12 `Proof` term
 * `lake` checks, against `QML/QML_v14_FlatExport.lean` (which imports V12's calculus).
 *
 * * **Contexts are written as they are built** (`ctx.ts`): `Ctx.empty`, then `insert`, `boxIn`,
 *   `diaIn x` entry by entry, one `abbrev` per prefix, so a rule's premise and conclusion
 *   contexts are the same Lean expressions V12's constructors relate.  Free variables are numbered
 *   in order of appearance; a bound variable is the slot of its level (Lean's `bnd d`).
 * * **Each line is a `def`** stating its context, hypotheses and conclusion; Lean checks the
 *   constructor gives exactly that, computing weakened, instantiated and bound formulas.
 * * **Hypotheses are lists in Lean**: a premise is moved to the list its rule needs by explicit
 *   membership proofs (`re`, `HypsIn`), never by `decide`.
 * * Freshness side conditions are named theorems (`by fresh`), closed before the constructor is
 *   elaborated: left as tactic blocks they are still open when Lean unfolds `WFF.bindPair`.
 * * A term of a type other than `ι` (a rule's parameter) is written η-long: V12's only variable
 *   terms are of type `ι`.
 */
import type { Signature } from '../core/signature';
import { app, asc, list, named, render, type T } from '../export/layout';
import { checkFDerivation } from './check';
import { applyFRule } from './rules';
import { diaIn, boxIn, insert, mapOf, ref, type FCtx, type FMap } from './ctx';
import type { FDerivation, FLine } from './line';
import { instantiate } from './subst';
import { deepEqual, type FPath, type FTerm, type FTy, type FWFF } from './syntax';
import { toLevel } from './wf';
import { printFText } from './print';

export class FExportError extends Error {}

export interface FExportOpts { name?: string; header?: boolean; line?: number }

class Exporter {
  private names = new Map<string, number>();
  private ctxNames = new Map<string, string>();
  private out: string[] = [];
  constructor(private d: FDerivation) {}

  private num(x: string): number {
    let n = this.names.get(x);
    if (n === undefined) { n = this.names.size; this.names.set(x, n); }
    return n;
  }

  /* -------------------------------------------------------------- syntax */

  ty(t: FTy): T {
    switch (t.k) {
      case 'base': return '.Var';
      case 'unit': return '.VTypeOne';
      case 'prod': return app('.VTypeProd', this.ty(t.a), this.ty(t.b));
      case 'box': return app('.VTypeBox', this.ty(t.a));
      case 'dia': return app('.VTypeDia', this.ty(t.a));
    }
  }
  /** A path; a bound root is given by level already when `lvl`, else by index under `qd`. */
  path(p: FPath, qd: number, lvl = false): T {
    const r = 'free' in p.root ? app('.free', String(this.num(p.root.free)))
      : app('.bnd', String(lvl ? p.root.bnd : qd - 1 - p.root.bnd));
    let t: T = app('.root', r);
    for (const s of p.steps) t = app('.step', t, `.${s}`);
    return t;
  }
  /** A term, η-long at its type in the map `M` (under `qd` quantifiers). */
  term(t: FTerm, M: FMap, qd: number): T {
    switch (t.k) {
      case 'var': {
        const lv = toLevel(t.v, qd), ty = ref(M, lv);
        if (!ty) throw new FExportError('a path is not visible');
        return this.eta(lv, ty, M);
      }
      case 'func': {
        let f: T = app('.F (σ := σ)', `⟨Fun.«${t.f}», rfl⟩`);
        for (const a of t.args) f = app('.eval', f, this.term(a, M, qd));
        return app('.func', f);
      }
      case 'unit': return '.unit';
      case 'pair': return app('.pair', this.term(t.a, M, qd), this.term(t.b, M, qd));
      case 'boxtm': return app('.boxtm', this.term(t.b, boxIn(M), qd));
      case 'diatm': {
        const x = toLevel(t.x, qd);
        return app('.diatm', this.path(x, qd, true), '⟨_, rfl⟩', this.term(t.b, diaIn(M, x), qd));
      }
    }
  }
  /** A path (bound roots by level) at its type, η-long. */
  eta(p: FPath, ty: FTy, M: FMap): T {
    const step = (s: 'fst' | 'snd' | 'box' | 'dia'): FPath => ({ root: p.root, steps: [...p.steps, s] });
    switch (ty.k) {
      case 'base': return app('.var', this.path(p, 0, true), 'rfl');
      case 'unit': return '.unit';
      case 'prod': return app('.pair', this.eta(step('fst'), ty.a, M), this.eta(step('snd'), ty.b, M));
      case 'box': return app('.boxtm', this.eta(step('box'), ty.a, boxIn(M)));
      case 'dia': return app('.diatm', this.path(p, 0, true), '⟨_, rfl⟩', this.eta(step('dia'), ty.a, diaIn(M, p)));
    }
  }
  /** A formula in the map `M`, under `qd` quantifiers. */
  wff(g: FWFF, M: FMap, qd = 0): T {
    switch (g.k) {
      case 'atom': {
        let r: T = app('.R (σ := σ)', `⟨Sym.«${g.r}», rfl⟩`);
        for (const a of g.args) r = app('.eval', r, this.term(a, M, qd));
        return app('.atom', r);
      }
      case 'eq': return app('.eq', this.term(g.a, M, qd), this.term(g.b, M, qd));
      case 'top': return '.top';
      case 'bot': return '.bot';
      case 'and': case 'or': case 'imp': return app(`.${g.k}`, this.wff(g.a, M, qd), this.wff(g.b, M, qd));
      case 'all': case 'ex':
        return app(`.${g.k}`, this.ty(g.ty), this.wff(g.b, insert(M, { bnd: qd }, g.ty), qd + 1));
      case 'box': return app('.box', this.wff(g.b, boxIn(M), qd));
      case 'dia': {
        const x = toLevel(g.x, qd);
        return app('.dia', this.path(x, qd, true), '⟨_, rfl⟩', this.wff(g.b, diaIn(M, x), qd));
      }
    }
  }
  hyps(hs: FWFF[], M: FMap): T { return list(...hs.map((h) => this.wff(h, M))); }

  /* ascribed, for named arguments: elaborated before Lean knows the context otherwise */
  /** A formula at a context. */
  fAt(g: FWFF, C: FCtx): T { return asc(this.wff(g, mapOf(C)), `WFF σ ${this.ctx(C)} 0`); }
  /** A quantifier's body at a context, its slot of type `ty`. */
  bodyAt(g: FWFF, C: FCtx, ty: FTy): T {
    return asc(this.wff(g, insert(mapOf(C), { bnd: 0 }, ty), 1),
      app('WFF σ', app(`${this.ctx(C)}.insert`, '(.bnd 0)', this.ty(ty)), '1'));
  }
  /** A term at a context, of type `ty`. */
  tAt(t: FTerm, C: FCtx, ty: FTy): T {
    return asc(this.term(t, mapOf(C), 0), app('Term σ', this.ctx(C), this.ty(ty), '_'));
  }
  /** Hypotheses at a context (`.boxIn`: in its `□` view). */
  hAt(hs: FWFF[], C: FCtx, view = ''): T {
    const M = view ? boxIn(mapOf(C)) : mapOf(C);
    return asc(this.hyps(hs, M), `List (WFF σ ${this.ctx(C)}${view} 0)`);
  }

  /* -------------------------------------------------------------- contexts */

  ctx(C: FCtx): string {
    if (!C.length) return 'Ctx.empty';
    const k = JSON.stringify(C);
    let n = this.ctxNames.get(k);
    if (n) return n;
    const prev = this.ctx(C.slice(0, -1)), e = C[C.length - 1];
    const t: T = e.k === 'var' ? app(`${prev}.insert`, app('.free', String(this.num(e.x))), this.ty(e.ty))
      : e.k === 'box' ? `${prev}.boxIn` : app(`${prev}.diaIn`, this.path(e.x, 0));
    n = `c${this.ctxNames.size}`;
    this.ctxNames.set(k, n);
    this.out.push(`abbrev ${n} : Ctx :=\n  ${render(t, 2, true)}`, '');
    return n;
  }

  /** `Γ.RootFresh (.free n)`, as a named theorem. */
  private fresh(name: string, C: FCtx, x: string): string {
    this.out.push(`theorem ${name} : ${this.ctx(C)}.RootFresh (.free ${this.num(x)}) := by fresh`, '');
    return name;
  }

  /** A premise moved from its hypotheses to `to`. */
  private re(from: FWFF[], to: FWFF[], p: string): T {
    if (deepEqual(from, to)) return p;
    const mem = (j: number): T => (j === 0 ? app('.head', '_') : app('.tail', '_', mem(j - 1)));
    let h: T = '.nil';
    for (let i = from.length - 1; i >= 0; i--) {
      const j = to.findIndex((x) => deepEqual(x, from[i]));
      if (j < 0) throw new FExportError(`a hypothesis is missing from the list it moves to: ${printFText(from[i])} not in [${to.map((x) => printFText(x)).join('; ')}]`);
      h = app('.cons', mem(j), h);
    }
    return app('re', h, p);
  }

  /* -------------------------------------------------------------- lines */

  line(L: FLine, i: number, lines: FLine[]): void {
    const name = `l${i}`, M = mapOf(L.ctx), C = this.ctx(L.ctx);
    const P = L.cites.map((c) => lines[c]), pn = L.cites.map((c) => `l${c}`);
    const w = (g: FWFF, MM = M) => this.wff(g, MM);
    const H = L.hyps, pr = L.params as Record<string, unknown>;
    let body: T;
    switch (L.rule) {
      case 'hyp': body = app('.ax', '_'); break;
      case 'topI': body = '.top_intro'; break;
      case 'lem': body = app('.lem', '_'); break;
      case 'W': body = this.re(P[0].hyps, H, pn[0]); break;
      case 'Wv': {
        const e = L.ctx[L.ctx.length - 1] as { x: string; ty: FTy };
        const hu = this.fresh(`${name}_hu`, P[0].ctx, e.x);
        body = app('.weak_ctx', String(this.num(e.x)), this.ty(e.ty), hu, pn[0]);
        break;
      }
      case 'andI': body = app('.and_intro', this.re(P[0].hyps, H, pn[0]), this.re(P[1].hyps, H, pn[1])); break;
      case 'andE1': body = app('.and_elim_l', pn[0]); break;
      case 'andE2': body = app('.and_elim_r', pn[0]); break;
      case 'orI1': body = app('.or_intro_l', '_', pn[0]); break;
      case 'orI2': body = app('.or_intro_r', '_', pn[0]); break;
      case 'orE': {
        const { a, b } = P[0].concl as { a: FWFF; b: FWFF };
        body = app('.or_elim', this.re(P[0].hyps, H, pn[0]), this.re(P[1].hyps, [a, ...H], pn[1]),
          this.re(P[2].hyps, [b, ...H], pn[2]));
        break;
      }
      case 'impI': body = app('.imp_intro', this.re(P[0].hyps, [pr.f as FWFF, ...H], pn[0])); break;
      case 'impE': body = app('.imp_elim', this.re(P[0].hyps, H, pn[0]), this.re(P[1].hyps, H, pn[1])); break;
      case 'botE': body = app('.bot_elim', '_', pn[0]); break;
      case 'allI': {
        const e = P[0].ctx[P[0].ctx.length - 1] as { x: string; ty: FTy };
        const hu = this.fresh(`${name}_hu`, L.ctx, e.x);
        body = app('.all_intro', String(this.num(e.x)), this.ty(e.ty), hu,
          named('φ', this.fAt(P[0].concl, P[0].ctx)), pn[0]);
        break;
      }
      case 'allE': {
        const c = P[0].concl as { ty: FTy; b: FWFF };
        body = app('.all_elim', named('φ', this.bodyAt(c.b, L.ctx, c.ty)), this.ty(c.ty),
          this.tAt(pr.t as FTerm, L.ctx, c.ty), pn[0]);
        break;
      }
      case 'exI': {
        const c = L.concl as { ty: FTy; b: FWFF };
        body = app('.ex_intro', named('φ', this.bodyAt(c.b, L.ctx, c.ty)), this.ty(c.ty),
          this.tAt(pr.t as FTerm, L.ctx, c.ty), pn[0]);
        break;
      }
      case 'exE': {
        const ex = P[0].concl as { ty: FTy; b: FWFF };
        const e = P[1].ctx[P[1].ctx.length - 1] as { x: string; ty: FTy };
        const hu = this.fresh(`${name}_hu`, L.ctx, e.x);
        const inst = instantiate(ex.b, { k: 'var', v: { root: { free: e.x }, steps: [] } });
        body = app('.ex_elim', String(this.num(e.x)), this.ty(ex.ty), hu, named('φ', this.fAt(inst, P[1].ctx)),
          this.re(P[0].hyps, H, pn[0]), this.re(P[1].hyps, [inst, ...H], pn[1]));
        break;
      }
      case 'eqI': body = app('.eq_intro', this.tAt(pr.t as FTerm, L.ctx, { k: 'base' })); break;
      case 'eqE': {
        const q = P[0].concl as { a: FTerm; b: FTerm };
        body = app('.eq_elim', named('φ', this.bodyAt(pr.motive as FWFF, L.ctx, { k: 'base' })),
          this.tAt(q.a, L.ctx, { k: 'base' }), this.tAt(q.b, L.ctx, { k: 'base' }), this.re(P[0].hyps, H, pn[0]),
          this.re(P[1].hyps, H, pn[1]));
        break;
      }
      case 'pairE': {
        const pc = P[0].ctx, n = pc.length;
        const u1 = pc[n - 2] as { x: string; ty: FTy }, u2 = pc[n - 1] as { x: string; ty: FTy };
        const G = pc.slice(0, -2), z = pr.z as string;
        const [a, b, c] = [this.num(u1.x), this.num(u2.x), this.num(z)];
        this.out.push(`theorem ${name}_hu : (${a} : ℕ) ≠ ${b} := by decide`,
          `theorem ${name}_hz : (${c} : ℕ) ≠ ${a} := by decide`, '');
        const h1 = this.fresh(`${name}_h1`, G, u1.x), h2 = this.fresh(`${name}_h2`, G, u2.x);
        const h3 = this.fresh(`${name}_h3`, G, z);
        body = app('.pair_elim', named('Γ', this.ctx(G)), this.ty(u1.ty), this.ty(u2.ty), String(a), String(b),
          String(c), `${name}_hu`, `${name}_hz`, h1, h2, h3, named('Δ', this.hAt(P[0].hyps, pc)),
          named('φ', this.fAt(P[0].concl, pc)), pn[0]);
        break;
      }
      case 'kBox': body = app('.K_box', named('Δ', this.hAt(P[0].hyps, P[0].ctx)), pn[0]); break;
      case 'kDia': {
        const pc = P[0].ctx, x = (pc[pc.length - 1] as { x: FPath }).x;
        const main = pr.main as FWFF;
        // the conclusion's hypotheses after `◇_x ψ`: `□_x χ` then `□χ`, as the rule makes them
        const rest = H.slice(1);
        const bx = rest.filter((h) => h.k === 'imp').map((h) => ((h as { a: { b: { a: FWFF } } }).a.b.a));
        const plain = rest.filter((h) => h.k === 'box').map((h) => (h as { b: FWFF }).b);
        body = app('.K_dia', named('Δ₁', this.hAt(plain, L.ctx, '.boxIn')), named('Δ₂', this.hAt(bx, pc)),
          this.path(x, 0), '⟨_, rfl⟩', this.re(P[0].hyps, [main, ...bx, ...plain], pn[0]));
        break;
      }
      case 'diaBot': {
        const x = (P[0].concl as { x: FPath }).x;
        body = app('.dia_bot', this.path(x, 0), '⟨_, rfl⟩', pn[0]);
        break;
      }
      default: throw new FExportError(`no export for rule ${L.rule}`);
    }
    const ty = app('Proof σ', C, this.hyps(H, M), w(L.concl));
    this.out.push(`def ${name} : ${render(ty, 6 + name.length, true, 3)} :=\n  ${render(body, 2, true)}`, '');
  }

  /* -------------------------------------------------------------- the file */

  signature(sig: Signature): string[] {
    const { rels, funcs } = sig;
    const nullary = rels.every((r) => r.arity === 0);
    const out = [
      `/-- The relation symbols${nullary ? ' (all nullary)' : ''}. -/`,
      rels.length ? `inductive Sym where${rels.map((r) => `\n  | «${r.name}»`).join('')}\n  deriving DecidableEq`
        : 'abbrev Sym := Empty', '',
    ];
    if (funcs.length) {
      out.push('/-- The function symbols. -/',
        `inductive Fun where${funcs.map((f) => `\n  | «${f.name}»`).join('')}\n  deriving DecidableEq`, '');
    }
    out.push('def σ : Signature where',
      `  FuncSyms := ${funcs.length ? 'Fun' : 'Empty'}`, '  RelSyms := Sym',
      funcs.length ? `  funcArity := fun${funcs.map((f) => `\n    | .«${f.name}» => ${f.arity}`).join('')}`
        : '  funcArity := Empty.elim',
      !rels.length ? '  relArity := Empty.elim' : nullary ? '  relArity := fun _ => 0'
        : `  relArity := fun${rels.map((r) => `\n    | .«${r.name}» => ${r.arity}`).join('')}`,
      '');
    return out;
  }

  run(opts: FExportOpts): string {
    const d = this.d, n = opts.line ?? d.lines.length - 1;
    if (n < 0) throw new FExportError('there is no line to export');
    const rep = checkFDerivation(d);
    const need = new Set<number>(), todo = [n];
    while (todo.length) {
      const k = todo.pop()!;
      if (need.has(k)) continue;
      if (rep[k].errors.length) throw new FExportError(`line ${k + 1} has a problem: ${rep[k].errors[0]}`);
      need.add(k);
      todo.push(...d.lines[k].cites);
    }
    // Lean's constructors fix the order of hypotheses: each line as its rule gives it (the checker
    // compares them as sets, so a saved file's order is not trusted).
    const lines: FLine[] = [];
    d.lines.forEach((L, k) => {
      if (!need.has(k)) { lines.push(L); return; }
      const j = applyFRule(d.signature, L.cites.map((c) => lines[c]), L.rule, L.params);
      lines.push({ ...L, ...j });
    });
    const body: string[] = [];
    [...need].sort((a, b) => a - b).forEach((k) => {
      this.out = [];
      this.line(lines[k], k, lines);
      body.push(...this.out);
    });
    const last = lines[n];
    const ns = `FlatExport.${opts.name ?? 'Derivation'}`;
    const result = last.ctx.length === 0 && last.hyps.length === 0 ? 'theorem_' : 'result';
    this.out = [];
    const fin = `def ${result} : ${render(app('Proof σ', this.ctx(last.ctx), this.hyps(last.hyps, mapOf(last.ctx)),
      this.wff(last.concl, mapOf(last.ctx))), 6 + result.length, true, 3)} :=\n  l${n}`;
    const head = opts.header === false ? [] : [
      'import QML.QML_v14_FlatExport', '',
      '/-! A derivation of the proof tool’s flat K mode, exported to V12’s calculus. -/', '',
      'set_option linter.unusedVariables false', '',
    ];
    return [
      ...head,
      `namespace ${ns}`, '', 'open V12 V12.FlatExport', '',
      ...this.signature(d.signature),
      ...body,
      fin, '',
      `end ${ns}`, '',
    ].join('\n');
  }
}

/** The derivation's last line (or `opts.line`) as Lean. */
export function exportFlatLean(d: FDerivation, opts: FExportOpts = {}): string {
  return new Exporter(d).run(opts);
}

/** The flat worked examples as one Lean file (`QML/QML_v14_FlatExamples.lean`). */
export function flatExamplesLean(exs: { name: string; d: FDerivation }[]): string {
  return [
    'import QML.QML_v14_FlatExport', '',
    '/-!',
    '# The web tool\'s flat K examples, exported to V12\'s calculus',
    '',
    'Generated by `web/scripts/export-examples.ts` (`npm run export-examples`); do not edit.  Each',
    'example is a namespace `FlatExport.ExN` ending in `theorem_ : Proof σ Ctx.empty [] φ`.',
    '-/', '',
    'set_option linter.unusedVariables false', '',
    ...exs.map((e, k) => `/-! ## ${e.name} -/\n\n` + exportFlatLean(e.d, { name: `Ex${k}`, header: false })),
  ].join('\n');
}
