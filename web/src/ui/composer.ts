/**
 * The new-line composer: the palette, the chosen rule's fields, and their resolution into the rule's
 * concrete parameters (plus any new nodes for the registry).  A line that starts (or `W`, which
 * grows one) has its context built step by step: copy another line's, add nodes one at a time (a
 * new child of a node already there, or a node other lines use), then give each node its variables,
 * opened contents (stage 4a) and hypotheses.  The rule itself only ever sees the resolved tree,
 * focus, variables, openings, hypotheses and formulas.
 */
import type { Env } from '../core/env';
import {
  contentNode, frozenOf, isTermLine, openedOf, sameCtx, sameView, sortOpened, unionHyps, type FormulaLine, type Hyp,
  type Line, type TermLine,
} from '../core/line';
import type { Signature } from '../core/signature';
import { BASE, deepEqual, freeVars, type Addr, type Ty } from '../core/syntax';
import { badVarName, sortVars, type VarRegistry } from '../core/vars';
import { isBnd } from '../core/syntax';
import { arrows, leavesOf, nextNode, registered, sortNodes, type Registry, type Tree } from '../core/tree';
import { parseAt, parseTerm, parseTy } from '../notation/parse';
import { printAddr, printText, printTyText } from '../notation/print';
import { ruleById, termCount } from '../rules';
import { leafProblem } from '../rules/modal';
import { applyLine } from '../check/check';
import { derivedById, runMacro } from '../rules/derived';
import { asEqH } from '../core/eqh';
import { AXIOM_INFO, strongRows, type Axiom, type Kind, type Law } from '../core/system';

/** The context builder: `start` (a line that starts: a focus to choose) or growing a premise's
 *  (`W`); `hyps`: hypotheses may be added (not on term lines). */
export interface CtxField {
  key: 'context'; kind: 'context'; label: string; start: boolean; hyps: boolean;
  base: Tree; baseVars: string[]; baseHyps: Hyp[]; baseFocus: number;
  /** A term line's view: frozen nodes may be added (a term's own branch). */
  terms: boolean; baseFrozen: number[];
  /** The premise's openings (W). */
  baseOpened: Addr[];
}

export type Field =
  | { key: string; label: string; kind: 'select'; options: [string, string][]; rerender?: boolean }
  | { key: string; label: string; kind: 'fml' | 'name' | 'term' | 'ty' }
  | CtxField;

/** What a rule needs of its cited lines, checked before any parameter is chosen. */
const SHAPE: Record<string, [string, string]> = {
  andE1: ['and', 'needs ⊢ φ ∧ ψ'], andE2: ['and', 'needs ⊢ φ ∧ ψ'], nuE: ['nu', 'needs ⊢ ν_m φ (or □φ)'],
  gotoE: ['goto', 'needs ⊢ @t φ'], botE: ['bot', 'needs ⊢ ⊥'], allE: ['all', 'needs ⊢ ∀x₁ φ'],
};

/** The cited lines in the order rules take them: formula lines first, then term lines, each in the
 *  order they were clicked. */
export const citeOrder = (lines: Line[], selIdx: number[]): number[] =>
  [...selIdx.filter((i) => !isTermLine(lines[i])), ...selIdx.filter((i) => isTermLine(lines[i]))];

/** The primitive rule a palette button runs: `W` on a term line is `Wt`. */
export const actualRule = (id: string, sel: Line[]): string =>
  id === 'W' && sel.length === 1 && isTermLine(sel[0]) ? 'Wt' : id;

/** Term lines that fit a formula line: its tree, variables and focus (and a type, when given). */
export const fittingTerms = (lines: Line[], L: FormulaLine, ty?: Ty): number[] =>
  lines.flatMap((T, i) => (isTermLine(T) && sameView(T, L) && T.focus === L.focus &&
    (!ty || deepEqual(T.ty, ty)) ? [i] : []));

const cites = (n: number, nt: number): string => {
  const part = (k: number, what: string) => `${k} ${what}${k === 1 ? '' : 's'}`;
  if (!n && !nt) return 'cites no lines';
  if (!nt) return `cites ${part(n, 'line')}`;
  if (!n) return `cites ${part(nt, 'term line')}`;
  return `cites ${part(n, 'formula line')} and ${part(nt, 'term line')}`;
};

/** Variables of a line at its focus that no hypothesis mentions: ∀I's candidates. */
export function generalisable(env: Env, L: FormulaLine): string[] {
  return L.vars.filter((x) => env.vars[x]?.node === L.focus && !L.hyps.some((h) => freeVars(h.f).has(x)));
}

/** What a derived rule needs of its cited lines. */
function derivedProblem(env: Env, id: string, sel: FormulaLine[]): string {
  const r = derivedById(id);
  if (!r) return 'not in the tool yet';
  if (sel.length !== r.premises) return `cites ${r.premises} line${r.premises > 1 ? 's' : ''}`;
  const L = sel[0];
  switch (id) {
    case 'boxE': {
      const c = L.concl;
      return c.k === 'nu' && !isBnd(c.m) && c.m.free === L.focus && c.b.k === 'goto' ? '' : 'needs ⊢ □φ';
    }
    case 'boxI': return env.reg[L.focus] === null ? 'the focus is the root: □I closes the focus, a leaf above it' : '';
    case 'diaXI': return openedAt(L, L.focus).length ? '' : `needs a content opened at the focus, x⦃${L.focus}⦄`;
    case 'negI': case 'raa': return L.concl.k === 'bot' ? '' : 'needs ⊢ ⊥';
    default: return '';
  }
}

/** The strong rows in force (ticked, with their axiom on), keyed `law.half.kind`: `law`'s (every onto
 *  row, and D's rows), or `law (inj)`'s (the inj rows outside D). */
export function rowsOn(env: Env, which: 'law' | 'lawInj'): [string, string][] {
  return AXIOM_INFO.filter((a) => a.id === 'K' || env.sys[a.id as Axiom]).flatMap((a) => strongRows(a)
    .filter((r) => {
      const [law, , kind] = r.key.split('.');
      return env.sys.strong[r.key] && (which === 'law' ? law === 'onto' || kind === 'ser' : law === 'inj' && kind !== 'ser');
    })
    .map((r): [string, string] => [r.key, r.label]));
}

/** The nodes that make a row's pair with the focus `f` (Lean `ArrowK`, `LiftK`; the rule checks
 *  again): K and 4 an arrow `f → t`, B both ways, 5 `t → f` (inj) or `f → s` (onto). */
export function pairNodes(env: Env, reg: Registry, tree: Tree, f: number, law: Law, kind: Kind,
  frozen: number[] = []): [string, string][] {
  const A = arrows(tree, reg, env.sys, new Set(frozen)), has = (p: number, q: number) => A.has(`${p},${q}`);
  const out: [string, string][] = [];
  for (const t of tree) {
    if ((kind === 'edge' || kind === 'comp' || (kind === 'eucl' && law === 'onto')) && has(f, t))
      out.push([String(t), `${t}  (${f} → ${t})`]);
    else if (kind === 'conv' && has(f, t) && has(t, f)) out.push([String(t), `${t}  (${f} ⇄ ${t})`]);
    else if (kind === 'eucl' && law === 'inj' && has(t, f)) out.push([String(t), `${t}  (${t} → ${f})`]);
  }
  return out;
}

/** A row's key taken apart. */
const rowOf = (key: string) => {
  const [law, half, kind] = key.split('.');
  return { law: law as Law, half, kind: kind as Kind };
};

export function paletteProblem(env: Env, id: string, selAny: Line[]): string {
  const sel = selAny.filter((L) => !isTermLine(L)) as FormulaLine[];
  const terms = selAny.filter(isTermLine) as TermLine[];
  if (derivedById(id)) return terms.length ? 'cites formula lines only' : derivedProblem(env, id, sel);
  const r = ruleById(actualRule(id, selAny));
  if (!r) return 'not in the tool yet';
  if (r.gate && !env.sys[r.gate]) return `needs ${r.gate === 'Four' ? '4' : r.gate === 'Five' ? '5' : r.gate}`;
  if (id === 'fn') {
    if (sel.length) return 'cites term lines only (one per argument)';
    if (!env.sig.funcs.some((f) => f.arity === terms.length))
      return terms.length ? `no function symbol takes ${terms.length} argument${terms.length > 1 ? 's' : ''}`
        : 'no constant: add a function symbol of arity 0';
    if (terms.some((t) => !sameView(t, terms[0]) || t.focus !== terms[0].focus))
      return 'the term lines must have the same tree, variables and focus: weaken one (W)';
    return '';
  }
  if (id === 'eqI' || id === 'eqhRefl') {
    if (!sel.length && terms.length <= 1) return '';
    return 'cites one term line, or nothing (then type the term)';
  }
  if (id === 'law' && !selAny.length && !rowsOn(env, 'law').length)
    return 'no strong surjective row (or D row) is on: tick one in the system panel';
  if (id === 'lawInj' && !rowsOn(env, 'lawInj').length)
    return 'no strong injective row (outside D) is on: tick one in the system panel';
  const nt = termCount(env, r, {});
  const typed = id === 'allE' || id === 'exI'; // or the term typed
  if (sel.length !== r.premises || (terms.length !== nt && !(typed && !terms.length)))
    return typed ? `cites 1 line, and a term line or none (then type the term)` : cites(r.premises, nt);
  const shape = SHAPE[id];
  if (shape && sel[0].concl.k !== shape[0]) return shape[1];
  if (id === 'pair' && terms.some((t) => !sameView(t, terms[0]) || t.focus !== terms[0].focus))
    return 'the term lines must have the same tree, variables and focus: weaken one (W)';
  if (id === 'atT' && !atSources(env, terms[0]).length) return 'no node has an arrow to the term line\'s focus';
  if (id === 'nuT' && !nuLeaves(env, terms[0]).length)
    return 'needs a frozen leaf above the focus: weaken the term line (W), adding a new frozen child';
  if (id === 'diaT') {
    const T = terms[0];
    if (!frozenOf(T).includes(T.focus) || !leavesOf(T.tree, env.reg).includes(T.focus))
      return 'needs the focus at a frozen leaf (the term\'s own branch)';
    if (openedAt(T, T.focus).length !== 1) return `needs one content opened at the focus ${T.focus}, x⦃${T.focus}⦄`;
  }
  if (id === 'opnI' && !openedOf(sel[0]).length) return 'needs a content opened in the line\'s context (W opens one)';
  if (id === 'opnE' && sel[0].concl.k !== 'opn' && sel[1].concl.k !== 'opn') return 'needs ⊢ ◇⁰_y φ';
  const isEq = (L: FormulaLine) => !!asEqH(L.concl, { free: L.focus });
  if (id === 'eqhSymm' && !isEq(sel[0])) return 'needs ⊢ s ≡ t';
  if ((id === 'eqhTrans' && !(isEq(sel[0]) && isEq(sel[1]))) || (id === 'eqhE' && !isEq(sel[0]) && !isEq(sel[1])))
    return id === 'eqhTrans' ? 'needs two lines ⊢ s ≡ t, ⊢ t ≡ r' : 'needs ⊢ s ≡ t';
  if (nt && sel.length && terms.some((t) => !sameView(t, sel[0]) || t.focus !== sel[0].focus))
    return 'the term line must have the formula line\'s tree, variables and focus: weaken one (W)';
  if (r.premises === 2 && id !== 'exE' && id !== 'opnE' && !sameCtx(sel[0], sel[1]))
    return 'the lines must have the same tree, variables and hypotheses: weaken one (W), or start it in a ' +
      'larger context';
  if (r.premises === 2 && sel[0].focus !== sel[1].focus) return 'the lines must have the same focus';
  if (id === 'allI' && !generalisable(env, sel[0]).length)
    return 'no variable at the focus that no hypothesis mentions';
  if ((id === 'nuI' || id === 'D') && !leavesOf(sel[0].tree, env.reg).some((c) => !leafProblem(sel[0], env.reg, c, id === 'D', env.vars)))
    return 'no leaf can be closed';
  return '';
}

const nodeOpt = (n: number): [string, string] => [String(n), String(n)];

/** A node added to the context being built: new (a child of `parent`, registered with the line), or
 *  one other lines already use; frozen (a term line's own branch) or not. */
export interface AddedNode { node: number; parent: number; fresh: boolean; frozen: boolean }

/** The context being built, from the choices so far (`ch.ctx`: a line whose context is copied;
 *  `ch.nodes`: the nodes added, in order, `n3` a new child of 3, `f3` a new frozen child of 3 (term
 *  lines only), `o4` node 4 as other lines have it). */
export interface CtxModel {
  like: Line | null; tree: Tree; regAdd: Registry; added: AddedNode[]; frozen: number[];
  /** What “add” can add next: a new child of any node, or a used node whose parent is there. */
  addOpts: [string, string][];
}

export function ctxModel(env: Env, lines: Line[], ch: Record<string, string>, base: Tree,
  o: { terms?: boolean; baseFrozen?: number[] } = {}): CtxModel {
  const like = ch.ctx && ch.ctx !== 'none' ? lines[+ch.ctx.slice(1)] ?? null : null;
  let tree = sortNodes([...base, ...(like ? like.tree : [])]);
  const frozen = new Set([...(o.baseFrozen ?? []), ...(o.terms && like ? frozenOf(like) : [])]);
  const regAdd: Registry = {}, added: AddedNode[] = [];
  let next = nextNode(env.reg);
  for (const it of (ch.nodes ?? '').split(',').filter(Boolean)) {
    const m = /^([nfo])(\d+)$/.exec(it);
    if (!m) continue;
    const k = +m[2];
    if (m[1] === 'n' || m[1] === 'f') {
      if (!tree.includes(k) || (m[1] === 'f' && !o.terms)) continue;
      regAdd[next] = k;
      added.push({ node: next, parent: k, fresh: true, frozen: m[1] === 'f' });
      if (m[1] === 'f') frozen.add(next);
      tree = sortNodes([...tree, next++]);
    } else {
      const p = env.reg[k];
      if (!(k in env.reg) || p === null || tree.includes(k) || !tree.includes(p)) continue;
      added.push({ node: k, parent: p, fresh: false, frozen: false });
      tree = sortNodes([...tree, k]);
    }
  }
  const used = registered(env.reg).filter((n) => !tree.includes(n) && env.reg[n] !== null && tree.includes(env.reg[n]!));
  const addOpts: [string, string][] = [
    ...tree.map((p): [string, string] => [`n${p}`, `a new child of ${p} (node ${next})`]),
    ...(o.terms ? tree.map((p): [string, string] => [`f${p}`, `a new frozen child of ${p} (node ${next}), a term's own branch`]) : []),
    ...used.map((n): [string, string] => {
      const k = lines.findIndex((L) => L.tree.includes(n));
      return [`o${n}`, `node ${n}, child of ${env.reg[n]}${k >= 0 ? ` (as in line ${k + 1})` : ''}`];
    }),
  ];
  return { like, tree, regAdd, added, addOpts, frozen: sortNodes([...frozen].filter((n) => tree.includes(n))) };
}

/** The model for a context field. */
export const ctxModelFor = (env: Env, lines: Line[], ch: Record<string, string>, f: CtxField): CtxModel =>
  ctxModel(env, lines, ch, f.base, { terms: f.terms, baseFrozen: f.baseFrozen });

function ctxField(start: boolean, hyps: boolean, base: Tree = [0], baseVars: string[] = [], baseHyps: Hyp[] = [],
  baseFocus = 0, terms = false, baseFrozen: number[] = [], baseOpened: Addr[] = []): CtxField {
  return { key: 'context', kind: 'context', label: start ? 'context' : 'grow the context', start, hyps, base,
    baseVars, baseHyps, baseFocus, terms, baseFrozen, baseOpened };
}

const ctext = (y: Addr) => printAddr(y, { abbrev: true, html: false });

/** A line's openings at a node. */
export const openedAt = (L: Line, n: number): Addr[] => openedOf(L).filter((y) => contentNode(y) === n);

/** One entry of an opened field at node `n`: an object `o` (its content `o⦃n⦄`), or a content in
 *  full, `o{n}`. */
export function parseOpening(text: string, n: number, sig?: Signature): Addr {
  const t = parseTerm(text, sig);
  if (t.k !== 'var' || !('free' in t.v.root))
    throw new Error(`“${text}”: an opening is a possible object o (its content at ${n}), or a content o{${n}}`);
  const st = t.v.steps[t.v.steps.length - 1];
  if (st?.k === 'dia' && 'free' in st.w && st.w.free === n) return t.v;
  return { root: t.v.root, steps: [...t.v.steps, { k: 'dia', w: { free: n } }] };
}

/** A term line's sources for `at`: nodes with an arrow to its focus. */
export function atSources(env: Env, T: TermLine): number[] {
  const A = arrows(T.tree, env.reg, env.sys, new Set(frozenOf(T)));
  return T.tree.filter((s) => A.has(`${s},${T.focus}`));
}
/** A term line's leaves `nu` can close: frozen leaves, children of the focus. */
export const nuLeaves = (env: Env, T: TermLine): number[] =>
  leavesOf(T.tree, env.reg).filter((c) => frozenOf(T).includes(c) && env.reg[c] === T.focus);

/** One entry of a variables field: `y` (of type ι) or `y: type`. */
/** A node's variable declarations, `y, z: []base, w`: a type is shared by the untyped names just
 *  before it (types have no commas), so `y` and `z` are of `□ι` and `w` of ι. */
export function parseVarDecls(text: string | undefined): { name: string; ty: Ty }[] {
  const ds = (text ?? '').split(/[,;]/).map((y) => y.trim()).filter(Boolean).map((e) => {
    const m = /^([^:]+?)\s*(?::\s*(.+))?$/.exec(e);
    if (!m) throw new Error(`“${e}”: write a variable as  y  or  y: type`);
    return { name: m[1].trim(), ty: m[2] ? parseTy(m[2]) : undefined };
  });
  // From the end: names after the last type are of ι; a type is carried back to the names before it.
  let carry: Ty = BASE;
  return ds.reverse().map((d) => {
    if (d.ty) carry = d.ty;
    return { name: d.name, ty: carry };
  }).reverse();
}

export function parseVarDecl(text: string): { name: string; ty: Ty } {
  const m = /^([^:]+?)\s*(?::\s*(.+))?$/.exec(text.trim());
  if (!m) throw new Error(`“${text}”: write a variable as  y  or  y: type`);
  return { name: m[1].trim(), ty: m[2] ? parseTy(m[2]) : BASE };
}

export function fields(env: Env, _lines: Line[], id: string, sel: Line[], ch: Record<string, string>,
  abbrev: boolean): Field[] {
  const L = sel.find((x) => !isTermLine(x)) as FormulaLine; // cited formula line, if any
  const terms = sel.filter(isTermLine) as TermLine[];
  switch (id) {
    case 'var':
      return [{ key: 'name', label: 'variable or address (a new name is declared at the focus)', kind: 'name' },
        ctxField(true, false, [0], [], [], 0, true)];
    case 'unit': return [ctxField(true, false, [0], [], [], 0, true)];
    case 'pair': return [];
    case 'atT': return [{ key: 'source', label: 'from', kind: 'select',
      options: atSources(env, terms[0]).map((s2): [string, string] => [String(s2), `${s2}  (${s2} → ${terms[0].focus})`]) }];
    case 'nuT': return [{ key: 'leaf', label: 'close the frozen leaf', kind: 'select',
      options: nuLeaves(env, terms[0]).map(nodeOpt) }];
    case 'fn': {
      const fs: Field[] = [{ key: 'f', label: 'function symbol', kind: 'select', options: env.sig.funcs
        .filter((f) => f.arity === terms.length).map((f): [string, string] => [f.name, `${f.name} /${f.arity}`]) }];
      return terms.length ? fs : [...fs, ctxField(true, false, [0], [], [], 0, true)];
    }
    case 'allI': return [{ key: 'x', label: 'generalise', kind: 'select',
      options: generalisable(env, L).map((x): [string, string] => [x, x]) }];
    case 'allE': return terms.length ? [] : [{ key: 'term', label: 'term t', kind: 'term' }];
    case 'exI': return [{ key: 'fml', label: 'target ∃x₁ φ', kind: 'fml' },
      ...(terms.length ? [] : [{ key: 'term', label: 'term t', kind: 'term' } as Field])];
    case 'eqI': return terms.length ? [] : [ctxField(true, true),
      { key: 'term', label: `term t, at the focus (node ${ch.focus ?? 0})`, kind: 'term' }];
    case 'eqE': case 'eqhE': return [{ key: 'fml', label: 'target', kind: 'fml' }];
    case 'eqhRefl': return terms.length ? [] : [ctxField(true, true),
      { key: 'term', label: `term t, at the focus (node ${ch.focus ?? 0})`, kind: 'term' }];
    case 'law': {
      const rows = rowsOn(env, 'law');
      const key = rows.some(([k]) => k === ch.row) ? ch.row : rows[0]?.[0];
      const fs: Field[] = [{ key: 'row', label: 'row', kind: 'select', rerender: true, options: rows },
        ctxField(true, true)];
      if (!key) return fs;
      const { law, half, kind } = rowOf(key);
      if (kind !== 'ser' && kind !== 'loop') {
        const M = ctxModel(env, _lines, ch, [0]), f = ch.focus !== undefined ? +ch.focus : 0;
        fs.push({ key: 'other', label: kind === 'eucl' ? 'the pair\'s first place s' : 'the pair\'s other node t',
          kind: 'select', options: pairNodes(env, { ...env.reg, ...M.regAdd }, M.tree, f, law, kind, M.frozen) });
      }
      fs.push({ key: 'ty', label: half === 'box'
        ? 'the type of the necessary objects (ν.B; □A for 4 and 5)' : 'the type of the possible objects (◇A)', kind: 'ty' });
      return fs;
    }
    case 'lawInj': {
      const rows = rowsOn(env, 'lawInj');
      const key = rows.some(([k]) => k === ch.row) ? ch.row : rows[0]?.[0];
      const fs: Field[] = [{ key: 'row', label: 'row', kind: 'select', rerender: true, options: rows }];
      if (!key) return fs;
      const { kind } = rowOf(key);
      if (kind !== 'loop') {
        fs.push({ key: 'other', label: 'the pair\'s other node t', kind: 'select',
          options: pairNodes(env, env.reg, L.tree, L.focus, 'inj', kind, frozenOf(L)) });
      }
      fs.push({ key: 'fml', label: 'the conclusion x ≡ y', kind: 'fml' });
      return fs;
    }
    // The formula comes after the context: it is read at the focus chosen there.
    case 'hyp': return [ctxField(true, true),
      { key: 'fml', label: `formula assumed and concluded, at the focus (node ${ch.focus ?? 0})`, kind: 'fml' }];
    case 'topI': return [ctxField(true, true)];
    case 'lem': return [ctxField(true, true), { key: 'fml', label: `φ, at the focus (node ${ch.focus ?? 0})`, kind: 'fml' }];
    case 'W': return terms.length ? [ctxField(false, false, terms[0].tree, terms[0].vars, [], terms[0].focus, true,
      frozenOf(terms[0]), openedOf(terms[0]))]
      : [ctxField(false, true, L.tree, L.vars, L.hyps, L.focus, false, [], openedOf(L))];
    case 'opnI': return [{ key: 'y', label: 'the content', kind: 'select',
      options: openedOf(L).map((y, k): [string, string] => [String(k), ctext(y)]) }];
    case 'diaXI': {
      const A = arrows(L.tree, env.reg, env.sys);
      return [{ key: 'y', label: 'the content', kind: 'select',
        options: openedOf(L).map((y, k): [string, string] => [String(k), ctext(y)])
          .filter(([k]) => contentNode(openedOf(L)[+k]) === L.focus) },
      { key: 'source', label: 'at', kind: 'select', options: L.tree.filter((s2) => A.has(`${s2},${L.focus}`))
        .map((s2): [string, string] => [String(s2), `${s2}  (${s2} → ${L.focus}: ${A.get(`${s2},${L.focus}`)})`]) }];
    }
    case 'orI1': return [{ key: 'fml', label: 'ψ', kind: 'fml' }];
    case 'orI2': return [{ key: 'fml', label: 'φ', kind: 'fml' }];
    case 'impI': {
      const hs = L.hyps.map((h, k): [Hyp, number] => [h, k]).filter(([h]) => h.node === L.focus)
        .map(([h, k]): [string, string] => [`h${k}`, printText(h.f, h.node, abbrev)]);
      const fs: Field[] = [{ key: 'dis', label: 'discharge', kind: 'select', rerender: true,
        options: [...hs, ['typed', 'a formula typed here']] }];
      if ((ch.dis ?? hs[0]?.[0] ?? 'typed') === 'typed') fs.push({ key: 'fml', label: 'φ', kind: 'fml' });
      return fs;
    }
    case 'botE':
      return [{ key: 'node', label: 'at node', kind: 'select', options: L.tree.map(nodeOpt) },
        { key: 'fml', label: 'formula', kind: 'fml' }];
    case 'nuI': case 'D':
      return [{ key: 'leaf', label: 'leaf', kind: 'select',
        options: leavesOf(L.tree, env.reg).filter((c) => !leafProblem(L, env.reg, c, id === 'D', env.vars)).map(nodeOpt) }];
    case 'nuE': {
      if (L.concl.k !== 'nu' || isBnd(L.concl.m)) return [];
      const m = L.concl.m.free, A = arrows(L.tree, env.reg, env.sys);
      return [{ key: 'target', label: 'target', kind: 'select', options: L.tree.filter((l) => A.has(`${m},${l}`))
        .map((l): [string, string] => [String(l), `${l}  (${m} → ${l}: ${A.get(`${m},${l}`)})`]) }];
    }
    case 'gotoI': {
      const A = arrows(L.tree, env.reg, env.sys);
      return [{ key: 'source', label: 'from', kind: 'select', options: L.tree.filter((s) => A.has(`${s},${L.focus}`))
        .map((s): [string, string] => [String(s), `${s}  (${s} → ${L.focus}: ${A.get(`${s},${L.focus}`)})`]) }];
    }
    case 'boxE': {
      const A = arrows(L.tree, env.reg, env.sys), f = L.focus;
      return [{ key: 'target', label: 'target', kind: 'select', options: L.tree.filter((l) => A.has(`${f},${l}`))
        .map((l): [string, string] => [String(l), `${l}  (${f} → ${l}: ${A.get(`${f},${l}`)})`]) }];
    }
    case 'diaI': {
      const A = arrows(L.tree, env.reg, env.sys);
      return [{ key: 'source', label: 'at', kind: 'select', options: L.tree.filter((s2) => A.has(`${s2},${L.focus}`))
        .map((s2): [string, string] => [String(s2), `${s2}  (${s2} → ${L.focus}: ${A.get(`${s2},${L.focus}`)})`]) }];
    }
    case 'negI': case 'raa': {
      const node = ch.node !== undefined && L.tree.includes(+ch.node) ? +ch.node : L.focus;
      const hs = L.hyps.map((h, k): [Hyp, number] => [h, k])
        .filter(([h]) => h.node === node && (id === 'negI' || (h.f.k === 'imp' && h.f.b.k === 'bot')))
        .map(([h, k]): [string, string] => [`h${k}`, id === 'negI' ? printText(h.f, h.node, abbrev)
          : printText((h.f as { a: Hyp['f'] }).a, h.node, abbrev)]);
      const fs: Field[] = [
        { key: 'node', label: 'at node', kind: 'select', rerender: true,
          options: [L.focus, ...L.tree.filter((n) => n !== L.focus)].map(nodeOpt) },
        { key: 'dis', label: id === 'negI' ? 'discharge φ' : 'conclude φ (discharging ¬φ)', kind: 'select',
          rerender: true, options: [...hs, ['typed', 'a formula typed here']] }];
      if ((ch.dis ?? hs[0]?.[0] ?? 'typed') === 'typed') fs.push({ key: 'fml', label: 'φ', kind: 'fml' });
      return fs;
    }
    default: return [];
  }
}

/** Hypotheses typed at one node: formulas separated by `;` (or new lines). */
export function parseHypsAt(text: string | undefined, node: number, sig?: Signature, vars?: VarRegistry): Hyp[] {
  return (text ?? '').split(/[;\n]/).map((x) => x.trim()).filter(Boolean)
    .map((f) => ({ node, f: parseAt(f, node, sig, vars) }));
}

export interface Resolved { params: Record<string, unknown>; regAdd: Registry; varAdd: VarRegistry }

/** The fields' choices as the rule's parameters. */
export function resolve(env: Env, lines: Line[], id: string, sel: Line[], ch: Record<string, string>): Resolved {
  const regAdd: Registry = {}, varAdd: VarRegistry = {};
  /** Variables some line uses: these keep their node.  An unused one may be declared afresh. */
  const used = new Set(lines.flatMap((x) => x.vars));
  const known = (name: string) => varAdd[name] ?? (used.has(name) ? env.vars[name] : undefined);
  /** The variables' types for ≡: the derivation's and those declared now. */
  const varsNow = (): VarRegistry => ({ ...env.vars, ...varAdd });
  /** A variable used by name: declared already (it stays where it is), or declared now at `node`. */
  const declare = (name: string, node: number, ty?: Ty): number => {
    const old = known(name);
    if (old) {
      if (ty && !deepEqual(old.ty, ty))
        throw new Error(`${name} is already a variable of type ${printTyText(old.ty)}, used by a line`);
      return old.node;
    }
    const inUse = Object.fromEntries(Object.entries(env.vars).filter(([x]) => used.has(x)));
    const bad = badVarName(env.sig, inUse, name, node);
    if (bad) throw new Error(bad);
    varAdd[name] = { node, ty: ty ?? BASE };
    return node;
  };
  /** The context built: the base (and a copied line's), the nodes added, the focus, and each node's
   *  variables and hypotheses (`vars@n`, `hyps@n`). */
  const ctx = (base: Tree, baseVars: string[], baseHyps: Hyp[], start: boolean, withHyps: boolean,
    terms = false, baseFrozen: number[] = [], baseOpened: Addr[] = []) => {
    const M = ctxModel(env, lines, ch, base, { terms, baseFrozen });
    Object.assign(regAdd, M.regAdd);
    let focus: number | null = null;
    if (start) {
      if (ch.focus === undefined || !M.tree.includes(+ch.focus)) throw new Error('choose a focus among the context\'s nodes');
      focus = +ch.focus;
    }
    const vars = [...baseVars, ...(M.like ? M.like.vars : [])];
    const opened = [...baseOpened, ...(M.like ? openedOf(M.like) : [])];
    const more: Hyp[] = [];
    for (const n of M.tree) {
      for (const { name: x, ty } of parseVarDecls(ch[`vars@${n}`])) {
        if (!/^[^@]+$/.test(x)) throw new Error(`“${x}”: write the variables at node ${n} as  x, y: type`);
        const at = declare(x, n, ty);
        if (at !== n) throw new Error(`${x} is already a variable at node ${at}, used by a line`);
        vars.push(x);
      }
      for (const e of (ch[`open@${n}`] ?? '').split(/[,;]/).map((y) => y.trim()).filter(Boolean))
        opened.push(parseOpening(e, n, env.sig));
    }
    // Hypotheses after every node's variables: ≡ types its sides by them.
    if (withHyps) for (const n of M.tree) more.push(...parseHypsAt(ch[`hyps@${n}`], n, env.sig, varsNow()));
    const likeHyps = M.like && !isTermLine(M.like) ? M.like.hyps : [];
    return { tree: M.tree, focus, vars: sortVars([...new Set(vars)]), hyps: unionHyps(baseHyps, likeHyps, more),
      frozen: M.frozen, opened: sortOpened(opened) };
  };
  const fz = (c: { frozen: number[]; opened: Addr[] }) =>
    ({ ...(c.frozen.length ? { frozen: c.frozen } : {}), ...(c.opened.length ? { opened: c.opened } : {}) });
  const op = (c: { opened: Addr[] }) => (c.opened.length ? { opened: c.opened } : {});
  const fml = (at: number) => parseAt(ch.fml ?? '', at, env.sig, varsNow());
  const L = sel.find((x) => !isTermLine(x)) as FormulaLine;
  const terms = sel.filter(isTermLine) as TermLine[];
  const done = (params: Record<string, unknown>): Resolved => ({ params, regAdd, varAdd });
  switch (id) {
    case 'var': {
      const c = ctx([0], [], [], true, false, true);
      if (c.focus === null) throw new Error('choose a focus');
      const text = (ch.name ?? '').trim();
      if (!text) throw new Error('type a variable (y, or y: type to declare one) or an address (y_1, p.2)');
      if (/^[a-z][A-Za-z0-9']*\s*(:.*)?$/.test(text)) {
        const { name, ty } = parseVarDecl(text);
        if (declare(name, c.focus, text.includes(':') ? ty : undefined) !== c.focus)
          throw new Error(`${name} lives at node ${known(name)!.node} (a line uses it there), not at the focus`);
        return done({ tree: c.tree, focus: c.focus, vars: sortVars([...c.vars, name]), ...fz(c), name });
      }
      const t = parseTerm(text, env.sig);
      if (t.k !== 'var' || !('free' in t.v.root)) throw new Error('var takes a variable or an address from one (y_1, p.2)');
      const root = t.v.root.free;
      if (!c.vars.includes(root) && !known(root)) throw new Error(`${root} is not a declared variable: declare it at its node first`);
      return done({ tree: c.tree, focus: c.focus, vars: sortVars([...c.vars, root]), ...fz(c), addr: t.v });
    }
    case 'unit': {
      const c = ctx([0], [], [], true, false, true);
      if (c.focus === null) throw new Error('choose a focus');
      return done({ tree: c.tree, focus: c.focus, vars: c.vars, ...fz(c) });
    }
    case 'pair': return done({});
    case 'atT':
      if (ch.source === undefined) throw new Error('no node has an arrow to the term line\'s focus');
      return done({ source: +ch.source });
    case 'nuT':
      if (ch.leaf === undefined) throw new Error('no frozen leaf above the focus: weaken the term line (W) with a new frozen child');
      return done({ leaf: +ch.leaf });
    case 'fn': {
      if (ch.f === undefined) throw new Error('no function symbol fits');
      if (terms.length) return done({ f: ch.f });
      const c = ctx([0], [], [], true, false, true);
      if (c.focus === null) throw new Error('choose a focus');
      return done({ f: ch.f, tree: c.tree, focus: c.focus, vars: c.vars, ...fz(c) });
    }
    case 'allI':
      if (ch.x === undefined) throw new Error('no variable to generalise');
      return done({ x: ch.x });
    case 'allE': return done(terms.length ? {} : { term: parseTerm(ch.term ?? '', env.sig) });
    case 'exI': return done(terms.length ? { fml: fml(L.focus) }
      : { fml: fml(L.focus), term: parseTerm(ch.term ?? '', env.sig) });
    case 'eqE': case 'eqhE': return done({ fml: fml(L.focus) });
    case 'law': {
      if (!ch.row) throw new Error('no row is on: tick one in the system panel');
      const { law, half, kind } = rowOf(ch.row);
      const c = ctx([0], [], [], true, true);
      if (c.focus === null) throw new Error('choose a focus');
      if (kind !== 'ser' && kind !== 'loop' && ch.other === undefined)
        throw new Error('no node of the context makes the row\'s pair with the focus: add one');
      if (!(ch.ty ?? '').trim()) throw new Error('type the objects\' type, e.g. []base or <>base');
      return done({ tree: c.tree, focus: c.focus, vars: c.vars, hyps: c.hyps, ...op(c), law, half, kind,
        ...(ch.other !== undefined && kind !== 'ser' && kind !== 'loop' ? { other: +ch.other } : {}),
        ty: parseTy(ch.ty ?? '') });
    }
    case 'lawInj': {
      if (!ch.row) throw new Error('no row is on: tick one in the system panel');
      const { kind } = rowOf(ch.row);
      if (kind !== 'loop' && ch.other === undefined)
        throw new Error('no node of the line\'s tree makes the row\'s pair with the focus: weaken the line (W)');
      return done({ kind, ...(kind !== 'loop' ? { other: +ch.other! } : {}), fml: fml(L.focus) });
    }
    case 'eqI': case 'eqhRefl': {
      if (terms.length) return done({});
      const c = ctx([0], [], [], true, true);
      if (c.focus === null) throw new Error('choose a focus');
      if (!(ch.term ?? '').trim()) throw new Error('type the term t, in the field below the context');
      return done({ tree: c.tree, focus: c.focus, vars: c.vars, hyps: c.hyps, ...op(c),
        term: parseTerm(ch.term ?? '', env.sig) });
    }
    case 'hyp': case 'topI': case 'lem': {
      const c = ctx([0], [], [], true, true);
      if (c.focus === null) throw new Error('choose a focus');
      const params: Record<string, unknown> = { tree: c.tree, focus: c.focus, vars: c.vars, hyps: c.hyps, ...op(c) };
      if (id !== 'topI' && !(ch.fml ?? '').trim()) {
        throw new Error(id === 'hyp'
          ? 'type the formula hyp assumes and concludes, in the field below the context (the hypotheses ' +
            'typed at the nodes are further ones)'
          : 'type φ, in the field below the context');
      }
      if (id !== 'topI') params.fml = fml(c.focus);
      return { params, regAdd, varAdd };
    }
    case 'W': {
      if (terms.length) {
        const c = ctx(terms[0].tree, terms[0].vars, [], false, false, true, frozenOf(terms[0]), openedOf(terms[0]));
        return done({ tree: c.tree, vars: c.vars, frozen: c.frozen, opened: c.opened });
      }
      const c = ctx(L.tree, L.vars, L.hyps, false, true, false, [], openedOf(L));
      return done({ tree: c.tree, vars: c.vars, hyps: c.hyps, opened: c.opened });
    }
    case 'opnI':
      if (ch.y === undefined) throw new Error('no content is opened in the line\'s context');
      return done({ y: openedOf(L)[+ch.y] });
    case 'diaXI':
      if (ch.y === undefined) throw new Error(`no content is opened at the focus ${L.focus}`);
      if (ch.source === undefined) throw new Error(`no node of this tree has an arrow to ${L.focus}`);
      return done({ y: openedOf(L)[+ch.y], source: +ch.source });
    case 'orI1': case 'orI2': return { params: { fml: fml(L.focus) }, regAdd, varAdd };
    case 'impI': {
      const hs = L.hyps.map((h, k): [Hyp, number] => [h, k]).filter(([h]) => h.node === L.focus);
      const dis = ch.dis ?? (hs.length ? `h${hs[0][1]}` : 'typed');
      return { params: { fml: dis === 'typed' ? fml(L.focus) : L.hyps[+dis.slice(1)].f }, regAdd, varAdd };
    }
    case 'botE': {
      if (ch.node === undefined) throw new Error('choose a node');
      return { params: { node: +ch.node, fml: fml(+ch.node) }, regAdd, varAdd };
    }
    case 'nuI': case 'D':
      if (ch.leaf === undefined) throw new Error('no leaf can be closed');
      return { params: { leaf: +ch.leaf }, regAdd, varAdd };
    case 'nuE':
      if (ch.target === undefined) throw new Error('no node of this tree has an arrow from m: weaken the line (W)');
      return { params: { target: +ch.target }, regAdd, varAdd };
    case 'gotoI': case 'diaI':
      if (ch.source === undefined) throw new Error(`no node of this tree has an arrow to ${L.focus}`);
      return { params: { source: +ch.source }, regAdd, varAdd };
    case 'boxE':
      if (ch.target === undefined) throw new Error(`no node of this tree has an arrow from ${L.focus}: weaken the line (W)`);
      return { params: { target: +ch.target }, regAdd, varAdd };
    case 'negI': case 'raa': {
      const node = ch.node !== undefined ? +ch.node : L.focus;
      const hs = L.hyps.map((h, k): [Hyp, number] => [h, k])
        .filter(([h]) => h.node === node && (id === 'negI' || (h.f.k === 'imp' && h.f.b.k === 'bot')));
      const dis = ch.dis ?? (hs.length ? `h${hs[0][1]}` : 'typed');
      if (dis === 'typed') return { params: { node, fml: fml(node) }, regAdd, varAdd };
      const h = L.hyps[+dis.slice(1)].f;
      return { params: { node, fml: id === 'negI' ? h : (h as { a: Hyp['f'] }).a }, regAdd, varAdd };
    }
    default: return { params: {}, regAdd, varAdd };
  }
}

/** The new lines (one, or a derived rule's expansion), or an error. */
export function compose(env: Env, lines: Line[], id: string, selIdx0: number[], ch: Record<string, string>):
  { lines: Line[]; regAdd: Registry; varAdd: VarRegistry } {
  const selIdx = citeOrder(lines, selIdx0), sel = selIdx.map((i) => lines[i]);
  const { params, regAdd, varAdd } = resolve(env, lines, id, sel, ch);
  const env2 = { ...env, reg: { ...env.reg, ...regAdd }, vars: { ...env.vars, ...varAdd } };
  if (derivedById(id)) return { lines: runMacro(env2, lines, id, selIdx, params), regAdd, varAdd };
  const rule = actualRule(id, sel);
  const j = applyLine(env2, sel, rule, params);
  return { lines: [{ ...j, rule, cites: selIdx, params } as Line], regAdd, varAdd };
}

