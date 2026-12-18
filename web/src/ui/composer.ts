/**
 * The new-line composer: the palette, the chosen rule's fields, and their resolution into the rule's
 * concrete parameters (plus any new nodes for the registry).  The fields offer conveniences (start
 * in another line's context, add a node, type more hypotheses); the rule itself only ever sees the
 * resolved tree, focus, hypotheses and formulas.
 */
import type { Env } from '../core/env';
import { isTermLine, sameCtx, unionHyps, type FormulaLine, type Hyp, type Line } from '../core/line';
import type { Signature } from '../core/signature';
import { sortVars } from '../core/vars';
import { isBnd } from '../core/syntax';
import { arrows, leavesOf, nextNode, pathTo, registered, sortNodes, type Registry, type Tree } from '../core/tree';
import { parseAt } from '../notation/parse';
import { printText } from '../notation/print';
import { ruleById } from '../rules';
import { leafProblem } from '../rules/modal';
import { applyLine } from '../check/check';
import { derivedById, runMacro } from '../rules/derived';

export type Field =
  | { key: string; label: string; kind: 'select'; options: [string, string][]; rerender?: boolean }
  | { key: string; label: string; kind: 'fml' | 'hyps' };

/** What a rule needs of its cited lines, checked before any parameter is chosen. */
const SHAPE: Record<string, [string, string]> = {
  andE1: ['and', 'needs ⊢ φ ∧ ψ'], andE2: ['and', 'needs ⊢ φ ∧ ψ'], nuE: ['nu', 'needs ⊢ ν_m φ (or □φ)'],
  gotoE: ['goto', 'needs ⊢ @t φ'], botE: ['bot', 'needs ⊢ ⊥'],
};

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
  if (selAny.some(isTermLine)) return 'cites formula lines (term lines are for the stage-2 rules)';
  const sel = selAny as FormulaLine[];
  if (derivedById(id)) return derivedProblem(env, id, sel);
  const r = ruleById(id);
  if (!r) return 'not in the tool yet';
  if (r.gate && !env.sys[r.gate]) return `needs ${r.gate === 'Four' ? '4' : r.gate === 'Five' ? '5' : r.gate}`;
  if (sel.length !== r.premises)
    return r.premises === 0 ? 'cites no lines' : `cites ${r.premises} line${r.premises > 1 ? 's' : ''}`;
  const shape = SHAPE[id];
  if (shape && sel[0].concl.k !== shape[0]) return shape[1];
  if (r.premises === 2 && !sameCtx(sel[0], sel[1]))
    return 'the lines must have the same tree and hypotheses: weaken one (W), or start it in a larger context';
  if (r.premises === 2 && sel[0].focus !== sel[1].focus) return 'the lines must have the same focus';
  if ((id === 'nuI' || id === 'D') && !leavesOf(sel[0].tree, env.reg).some((c) => !leafProblem(sel[0], env.reg, c, id === 'D', env.vars)))
    return 'no leaf can be closed';
  return '';
}

const nodeOpt = (n: number): [string, string] => [String(n), String(n)];

function ctxFields(env: Env, lines: Line[], ch: Record<string, string>, base: Tree, start: boolean): Field[] {
  const like = ch.ctx && ch.ctx !== 'none' ? lines[+ch.ctx.slice(1)] : null;
  const ns = sortNodes([...base, ...(like ? like.tree : [])]);
  const opts: [string, string][] = [...registered(env.reg).map(nodeOpt),
    ...ns.map((k): [string, string] => [`new:${k}`, `new child of ${k}`])];
  const fs: Field[] = [{ key: 'ctx', label: start ? 'in the context of' : 'up to the context of', kind: 'select',
    rerender: true, options: [['none', '(no line)'], ...lines.map((_, i): [string, string] => [`L${i}`, `line ${i + 1}`])] }];
  if (start) fs.push({ key: 'focus', label: 'focus', kind: 'select', options: opts });
  fs.push({ key: 'add', label: 'add node', kind: 'select', options: [['none', 'none'], ...opts] });
  fs.push({ key: 'more', label: 'more hypotheses', kind: 'hyps' });
  return fs;
}

export function fields(env: Env, lines: Line[], id: string, sel: Line[], ch: Record<string, string>,
  abbrev: boolean): Field[] {
  const L = sel[0] as FormulaLine; // the palette admits formula lines only (`paletteProblem`)
  switch (id) {
    case 'hyp': return [{ key: 'fml', label: 'formula', kind: 'fml' }, ...ctxFields(env, lines, ch, [0], true)];
    case 'topI': return ctxFields(env, lines, ch, [0], true);
    case 'lem': return [{ key: 'fml', label: 'φ', kind: 'fml' }, ...ctxFields(env, lines, ch, [0], true)];
    case 'W': return ctxFields(env, lines, ch, L.tree, false);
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

/** "1: []~p; 0: q" -> hypotheses at registered nodes. */
export function parseHyps(text: string | undefined, reg: Registry, sig?: Signature): Hyp[] {
  const out: Hyp[] = [];
  for (const part of (text ?? '').split(/[;\n]/).map((x) => x.trim()).filter(Boolean)) {
    const m = /^(\d+)\s*:\s*(.+)$/.exec(part);
    if (!m) throw new Error(`“${part}”: write a hypothesis as  node: formula`);
    const n = +m[1];
    if (!(n in reg)) throw new Error(`node ${n} is not in the derivation yet`);
    out.push({ node: n, f: parseAt(m[2], n, sig) });
  }
  return out;
}

export interface Resolved { params: Record<string, unknown>; regAdd: Registry }

/** The fields' choices as the rule's parameters. */
export function resolve(env: Env, lines: Line[], id: string, sel: Line[], ch: Record<string, string>): Resolved {
  const regAdd: Registry = {};
  const reg = () => ({ ...env.reg, ...regAdd });
  const pick = (v: string | undefined): number | null => {
    if (v === undefined || v === 'none') return null;
    if (!v.startsWith('new:')) return +v;
    const id2 = nextNode(env.reg) + Object.keys(regAdd).length;
    regAdd[id2] = +v.slice(4);
    return id2;
  };
  const ctx = (base: Tree, baseVars: string[], baseHyps: Hyp[], start: boolean) => {
    const like = ch.ctx && ch.ctx !== 'none' ? lines[+ch.ctx.slice(1)] : null;
    const focus = start ? pick(ch.focus) : null, add = pick(ch.add);
    const more = parseHyps(ch.more, reg(), env.sig);
    let tree = sortNodes([...base, ...(like ? like.tree : [])]);
    for (const x of [focus, add, ...more.map((h) => h.node)])
      if (x !== null) tree = sortNodes([...tree, ...pathTo(x, reg())]);
    const vars = sortVars([...baseVars, ...(like ? like.vars : [])]);
    const likeHyps = like && !isTermLine(like) ? like.hyps : [];
    return { tree, focus, vars, hyps: unionHyps(baseHyps, likeHyps, more) };
  };
  const fml = (at: number) => parseAt(ch.fml ?? '', at, env.sig);
  const L = sel[0] as FormulaLine;
  switch (id) {
    case 'hyp': case 'topI': case 'lem': {
      const c = ctx([0], [], [], true);
      if (c.focus === null) throw new Error('choose a focus');
      const params: Record<string, unknown> = { tree: c.tree, focus: c.focus, vars: c.vars, hyps: c.hyps };
      if (id !== 'topI') params.fml = fml(c.focus);
      return { params, regAdd };
    }
    case 'W': {
      const c = ctx(L.tree, L.vars, L.hyps, false);
      return { params: { tree: c.tree, vars: c.vars, hyps: c.hyps }, regAdd };
    }
    case 'orI1': case 'orI2': return { params: { fml: fml(L.focus) }, regAdd };
    case 'impI': {
      const hs = L.hyps.map((h, k): [Hyp, number] => [h, k]).filter(([h]) => h.node === L.focus);
      const dis = ch.dis ?? (hs.length ? `h${hs[0][1]}` : 'typed');
      return { params: { fml: dis === 'typed' ? fml(L.focus) : L.hyps[+dis.slice(1)].f }, regAdd };
    }
    case 'botE': {
      if (ch.node === undefined) throw new Error('choose a node');
      return { params: { node: +ch.node, fml: fml(+ch.node) }, regAdd };
    }
    case 'nuI': case 'D':
      if (ch.leaf === undefined) throw new Error('no leaf can be closed');
      return { params: { leaf: +ch.leaf }, regAdd };
    case 'nuE':
      if (ch.target === undefined) throw new Error('no node of this tree has an arrow from m: weaken the line (W)');
      return { params: { target: +ch.target }, regAdd };
    case 'gotoI': case 'diaI':
      if (ch.source === undefined) throw new Error(`no node of this tree has an arrow to ${L.focus}`);
      return { params: { source: +ch.source }, regAdd };
    case 'boxE':
      if (ch.target === undefined) throw new Error(`no node of this tree has an arrow from ${L.focus}: weaken the line (W)`);
      return { params: { target: +ch.target }, regAdd };
    case 'negI': case 'raa': {
      const node = ch.node !== undefined ? +ch.node : L.focus;
      const hs = L.hyps.map((h, k): [Hyp, number] => [h, k])
        .filter(([h]) => h.node === node && (id === 'negI' || (h.f.k === 'imp' && h.f.b.k === 'bot')));
      const dis = ch.dis ?? (hs.length ? `h${hs[0][1]}` : 'typed');
      if (dis === 'typed') return { params: { node, fml: fml(node) }, regAdd };
      const h = L.hyps[+dis.slice(1)].f;
      return { params: { node, fml: id === 'negI' ? h : (h as { a: Hyp['f'] }).a }, regAdd };
    }
    default: return { params: {}, regAdd };
  }
}

/** The new lines (one, or a derived rule's expansion), or an error. */
export function compose(env: Env, lines: Line[], id: string, selIdx: number[], ch: Record<string, string>):
  { lines: Line[]; regAdd: Registry } {
  const sel = selIdx.map((i) => lines[i]);
  const { params, regAdd } = resolve(env, lines, id, sel, ch);
  const env2 = { ...env, reg: { ...env.reg, ...regAdd } };
  if (derivedById(id)) return { lines: runMacro(env2, lines, id, selIdx, params), regAdd };
  const j = applyLine(env2, sel, id, params);
  return { lines: [{ ...j, rule: id, cites: selIdx, params } as Line], regAdd };
}

