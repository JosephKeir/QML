/**
 * The new-line composer: the palette, the chosen rule's fields, and their resolution into the rule's
 * concrete parameters (plus any new nodes for the registry).  A line that starts (or `W`, which
 * grows one) has its context built step by step: copy another line's, add nodes one at a time (a
 * new child of a node already there, or a node other lines use), then give each node its variables
 * and hypotheses.  The rule itself only ever sees the resolved tree, focus, variables, hypotheses
 * and formulas.
 */
import type { Env } from '../core/env';
import { isTermLine, sameCtx, sameView, unionHyps, type FormulaLine, type Hyp, type Line, type TermLine }
  from '../core/line';
import type { Signature } from '../core/signature';
import { BASE, freeVars } from '../core/syntax';
import { badVarName, sortVars, type VarRegistry } from '../core/vars';
import { isBnd } from '../core/syntax';
import { arrows, leavesOf, nextNode, registered, sortNodes, type Registry, type Tree } from '../core/tree';
import { parseAt, parseTerm } from '../notation/parse';
import { printText } from '../notation/print';
import { ruleById, termCount } from '../rules';
import { leafProblem } from '../rules/modal';
import { applyLine } from '../check/check';
import { derivedById, runMacro } from '../rules/derived';

/** The context builder: `start` (a line that starts: a focus to choose) or growing a premise's
 *  (`W`); `hyps`: hypotheses may be added (not on term lines). */
export interface CtxField {
  key: 'context'; kind: 'context'; label: string; start: boolean; hyps: boolean;
  base: Tree; baseVars: string[]; baseHyps: Hyp[]; baseFocus: number;
}

export type Field =
  | { key: string; label: string; kind: 'select'; options: [string, string][]; rerender?: boolean }
  | { key: string; label: string; kind: 'fml' | 'name' | 'term' }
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

/** Term lines that fit a formula line: its tree, variables and focus. */
export const fittingTerms = (lines: Line[], L: FormulaLine): number[] =>
  lines.flatMap((T, i) => (isTermLine(T) && sameView(T, L) && T.focus === L.focus ? [i] : []));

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
    case 'negI': case 'raa': return L.concl.k === 'bot' ? '' : 'needs ⊢ ⊥';
    default: return '';
  }
}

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
  if (id === 'eqI') {
    if (!sel.length && terms.length <= 1) return '';
    return 'cites one term line, or nothing (then type the term)';
  }
  const nt = termCount(env, r, {});
  const typed = id === 'allE' || id === 'exI'; // or the term typed
  if (sel.length !== r.premises || (terms.length !== nt && !(typed && !terms.length)))
    return typed ? `cites 1 line, and a term line or none (then type the term)` : cites(r.premises, nt);
  const shape = SHAPE[id];
  if (shape && sel[0].concl.k !== shape[0]) return shape[1];
  if (nt && sel.length && terms.some((t) => !sameView(t, sel[0]) || t.focus !== sel[0].focus))
    return 'the term line must have the formula line\'s tree, variables and focus: weaken one (W)';
  if (r.premises === 2 && id !== 'exE' && !sameCtx(sel[0], sel[1]))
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
 *  one other lines already use. */
export interface AddedNode { node: number; parent: number; fresh: boolean }

/** The context being built, from the choices so far (`ch.ctx`: a line whose context is copied;
 *  `ch.nodes`: the nodes added, in order, `n3` a new child of 3, `o4` node 4 as other lines have it). */
export interface CtxModel {
  like: Line | null; tree: Tree; regAdd: Registry; added: AddedNode[];
  /** What “add” can add next: a new child of any node, or a used node whose parent is there. */
  addOpts: [string, string][];
}

export function ctxModel(env: Env, lines: Line[], ch: Record<string, string>, base: Tree): CtxModel {
  const like = ch.ctx && ch.ctx !== 'none' ? lines[+ch.ctx.slice(1)] ?? null : null;
  let tree = sortNodes([...base, ...(like ? like.tree : [])]);
  const regAdd: Registry = {}, added: AddedNode[] = [];
  let next = nextNode(env.reg);
  for (const it of (ch.nodes ?? '').split(',').filter(Boolean)) {
    const m = /^([no])(\d+)$/.exec(it);
    if (!m) continue;
    const k = +m[2];
    if (m[1] === 'n') {
      if (!tree.includes(k)) continue;
      regAdd[next] = k;
      added.push({ node: next, parent: k, fresh: true });
      tree = sortNodes([...tree, next++]);
    } else {
      const p = env.reg[k];
      if (!(k in env.reg) || p === null || tree.includes(k) || !tree.includes(p)) continue;
      added.push({ node: k, parent: p, fresh: false });
      tree = sortNodes([...tree, k]);
    }
  }
  const used = registered(env.reg).filter((n) => !tree.includes(n) && env.reg[n] !== null && tree.includes(env.reg[n]!));
  const addOpts: [string, string][] = [
    ...tree.map((p): [string, string] => [`n${p}`, `a new child of ${p} (node ${next})`]),
    ...used.map((n): [string, string] => {
      const k = lines.findIndex((L) => L.tree.includes(n));
      return [`o${n}`, `node ${n}, child of ${env.reg[n]}${k >= 0 ? ` (as in line ${k + 1})` : ''}`];
    }),
  ];
  return { like, tree, regAdd, added, addOpts };
}

function ctxField(start: boolean, hyps: boolean, base: Tree = [0], baseVars: string[] = [], baseHyps: Hyp[] = [],
  baseFocus = 0): CtxField {
  return { key: 'context', kind: 'context', label: start ? 'context' : 'grow the context', start, hyps, base,
    baseVars, baseHyps, baseFocus };
}

export function fields(env: Env, _lines: Line[], id: string, sel: Line[], ch: Record<string, string>,
  abbrev: boolean): Field[] {
  const L = sel.find((x) => !isTermLine(x)) as FormulaLine; // cited formula line, if any
  const terms = sel.filter(isTermLine) as TermLine[];
  switch (id) {
    case 'var':
      return [{ key: 'name', label: 'variable (declared at the focus)', kind: 'name' }, ctxField(true, false)];
    case 'fn': {
      const fs: Field[] = [{ key: 'f', label: 'function symbol', kind: 'select', options: env.sig.funcs
        .filter((f) => f.arity === terms.length).map((f): [string, string] => [f.name, `${f.name} /${f.arity}`]) }];
      return terms.length ? fs : [...fs, ctxField(true, false)];
    }
    case 'allI': return [{ key: 'x', label: 'generalise', kind: 'select',
      options: generalisable(env, L).map((x): [string, string] => [x, x]) }];
    case 'allE': return terms.length ? [] : [{ key: 'term', label: 'term t', kind: 'term' }];
    case 'exI': return [{ key: 'fml', label: 'target ∃x₁ φ', kind: 'fml' },
      ...(terms.length ? [] : [{ key: 'term', label: 'term t', kind: 'term' } as Field])];
    case 'eqI': return terms.length ? [] : [ctxField(true, true),
      { key: 'term', label: `term t, at the focus (node ${ch.focus ?? 0})`, kind: 'term' }];
    case 'eqE': return [{ key: 'fml', label: 'target', kind: 'fml' }];
    // The formula comes after the context: it is read at the focus chosen there.
    case 'hyp': return [ctxField(true, true),
      { key: 'fml', label: `formula assumed and concluded, at the focus (node ${ch.focus ?? 0})`, kind: 'fml' }];
    case 'topI': return [ctxField(true, true)];
    case 'lem': return [ctxField(true, true), { key: 'fml', label: `φ, at the focus (node ${ch.focus ?? 0})`, kind: 'fml' }];
    case 'W': return terms.length ? [ctxField(false, false, terms[0].tree, terms[0].vars, [], terms[0].focus)]
      : [ctxField(false, true, L.tree, L.vars, L.hyps, L.focus)];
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
export function parseHypsAt(text: string | undefined, node: number, sig?: Signature): Hyp[] {
  return (text ?? '').split(/[;\n]/).map((x) => x.trim()).filter(Boolean)
    .map((f) => ({ node, f: parseAt(f, node, sig) }));
}

export interface Resolved { params: Record<string, unknown>; regAdd: Registry; varAdd: VarRegistry }

/** The fields' choices as the rule's parameters. */
export function resolve(env: Env, lines: Line[], id: string, sel: Line[], ch: Record<string, string>): Resolved {
  const regAdd: Registry = {}, varAdd: VarRegistry = {};
  /** Variables some line uses: these keep their node.  An unused one may be declared afresh. */
  const used = new Set(lines.flatMap((x) => x.vars));
  const known = (name: string) => varAdd[name] ?? (used.has(name) ? env.vars[name] : undefined);
  /** A variable used by name: declared already (it stays where it is), or declared now at `node`. */
  const declare = (name: string, node: number): number => {
    const old = known(name);
    if (old) return old.node;
    const inUse = Object.fromEntries(Object.entries(env.vars).filter(([x]) => used.has(x)));
    const bad = badVarName(env.sig, inUse, name, node);
    if (bad) throw new Error(bad);
    varAdd[name] = { node, ty: BASE };
    return node;
  };
  /** The context built: the base (and a copied line's), the nodes added, the focus, and each node's
   *  variables and hypotheses (`vars@n`, `hyps@n`). */
  const ctx = (base: Tree, baseVars: string[], baseHyps: Hyp[], start: boolean, withHyps: boolean) => {
    const M = ctxModel(env, lines, ch, base);
    Object.assign(regAdd, M.regAdd);
    let focus: number | null = null;
    if (start) {
      if (ch.focus === undefined || !M.tree.includes(+ch.focus)) throw new Error('choose a focus among the context\'s nodes');
      focus = +ch.focus;
    }
    const vars = [...baseVars, ...(M.like ? M.like.vars : [])];
    const more: Hyp[] = [];
    for (const n of M.tree) {
      for (const x of (ch[`vars@${n}`] ?? '').split(/[,;\s]+/).map((y) => y.trim()).filter(Boolean)) {
        if (!/^[^@:]+$/.test(x)) throw new Error(`“${x}”: write the variables at node ${n} as  x, y`);
        const at = declare(x, n);
        if (at !== n) throw new Error(`${x} is already a variable at node ${at}, used by a line`);
        vars.push(x);
      }
      if (withHyps) more.push(...parseHypsAt(ch[`hyps@${n}`], n, env.sig));
    }
    const likeHyps = M.like && !isTermLine(M.like) ? M.like.hyps : [];
    return { tree: M.tree, focus, vars: sortVars([...new Set(vars)]), hyps: unionHyps(baseHyps, likeHyps, more) };
  };
  const fml = (at: number) => parseAt(ch.fml ?? '', at, env.sig);
  const L = sel.find((x) => !isTermLine(x)) as FormulaLine;
  const terms = sel.filter(isTermLine) as TermLine[];
  const done = (params: Record<string, unknown>): Resolved => ({ params, regAdd, varAdd });
  switch (id) {
    case 'var': {
      const c = ctx([0], [], [], true, false);
      if (c.focus === null) throw new Error('choose a focus');
      const name = (ch.name ?? '').trim();
      if (!name) throw new Error('type a variable name');
      if (declare(name, c.focus) !== c.focus)
        throw new Error(`${name} lives at node ${known(name)!.node} (a line uses it there), not at the focus`);
      return done({ tree: c.tree, focus: c.focus, vars: sortVars([...c.vars, name]), name });
    }
    case 'fn': {
      if (ch.f === undefined) throw new Error('no function symbol fits');
      if (terms.length) return done({ f: ch.f });
      const c = ctx([0], [], [], true, false);
      if (c.focus === null) throw new Error('choose a focus');
      return done({ f: ch.f, tree: c.tree, focus: c.focus, vars: c.vars });
    }
    case 'allI':
      if (ch.x === undefined) throw new Error('no variable to generalise');
      return done({ x: ch.x });
    case 'allE': return done(terms.length ? {} : { term: parseTerm(ch.term ?? '', env.sig) });
    case 'exI': return done(terms.length ? { fml: fml(L.focus) }
      : { fml: fml(L.focus), term: parseTerm(ch.term ?? '', env.sig) });
    case 'eqE': return done({ fml: fml(L.focus) });
    case 'eqI': {
      if (terms.length) return done({});
      const c = ctx([0], [], [], true, true);
      if (c.focus === null) throw new Error('choose a focus');
      if (!(ch.term ?? '').trim()) throw new Error('type the term t, in the field below the context');
      return done({ tree: c.tree, focus: c.focus, vars: c.vars, hyps: c.hyps, term: parseTerm(ch.term ?? '', env.sig) });
    }
    case 'hyp': case 'topI': case 'lem': {
      const c = ctx([0], [], [], true, true);
      if (c.focus === null) throw new Error('choose a focus');
      const params: Record<string, unknown> = { tree: c.tree, focus: c.focus, vars: c.vars, hyps: c.hyps };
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
        const c = ctx(terms[0].tree, terms[0].vars, [], false, false);
        return done({ tree: c.tree, vars: c.vars });
      }
      const c = ctx(L.tree, L.vars, L.hyps, false, true);
      return done({ tree: c.tree, vars: c.vars, hyps: c.hyps });
    }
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

