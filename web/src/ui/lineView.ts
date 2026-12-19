/** A line as the layout shows it: the tree, a row per node (variables and opened contents ;
 *  hypotheses), `⊢ φ` on the focus row, and the rule with the lines it cites. */
import { contentNode, frozenOf, isTermJ, isTheorem, openedOf, type AnyJudgement, type NotePart } from '../core/line';
import type { Registry } from '../core/tree';
import type { VarRegistry } from '../core/vars';
import { esc, printAddr, printHtml, printList, printTerm, printText, printTy } from '../notation/print';
import { ruleById } from '../rules';
import { treeSvg } from './treeSvg';

export interface LineViewOpts {
  index: number | null; // null: a preview
  selected: boolean;
  abbrev: boolean;
  rule: string;
  cites: number[];
  errors: string[];
  badCites: number[];
  /** A derived rule's name, shown instead of the primitive rule (steps hidden). */
  label?: string;
  /** Inside a derived rule's expansion (steps shown): its inner lines, or its last line. */
  inMacro?: 'inner' | 'last';
  /** Extra text after the note. */
  extra?: string;
}

const fml = (f: Parameters<typeof printHtml>[0], at: number, abbrev: boolean) =>
  `<span class="fml">${printHtml(f, at, abbrev)}</span>`;

export const noteHtml = (note: NotePart[] | undefined, abbrev: boolean): string =>
  (note ?? []).map((p) => (typeof p === 'string' ? esc(p) : fml(p.f, p.at, abbrev))).join('');

/** Nodes top level first, as in the layout (node 0 at the bottom). */
function nodeOrder(nodes: number[], par: Registry): number[] {
  const depth = (n: number) => {
    let d = 0;
    for (let x = par[n]; x !== null && x !== undefined; x = par[x]) d++;
    return d;
  };
  return [...nodes].sort((a, b) => depth(b) - depth(a) || a - b);
}

/** The type of a term line. */
const tyHtml = (L: AnyJudgement, abbrev: boolean) => (isTermJ(L) ? printTy(L.ty, { abbrev, html: true }) : '');

/** A variable in a row: its name, and its type unless ι. */
export const varHtml = (x: string, vars: VarRegistry, abbrev: boolean) => {
  const ty = vars[x]?.ty;
  return `<span class="fv">${esc(x)}</span>` +
    (ty && ty.k !== 'base' ? `<span class="tyann">:${printTy(ty, { abbrev, html: true })}</span>` : '');
};

/** A line as plain Unicode text, for copying: number, rule and cited lines, the tree's edges, then
 *  a row per node as the layout shows them (top level first, `⊢` on the focus row). */
export function lineText(L: AnyJudgement, par: Registry, vars: VarRegistry,
  o: { index: number; abbrev: boolean; rule: string; cites: number[]; label?: string }): string {
  const name = o.label ?? ruleById(o.rule)?.name ?? o.rule;
  const cites = o.cites.length ? ' ' + o.cites.map((c) => c + 1).join(', ') : '';
  const edges = L.tree.filter((n) => par[n] !== null && par[n] !== undefined && L.tree.includes(par[n]!))
    .map((n) => `${par[n]}→${n}`);
  const fz = frozenOf(L);
  const tree = `tree ${edges.length ? edges.join(', ') : L.tree.join(', ')}` +
    (fz.length ? `, frozen ${fz.join(', ')}` : '');
  const ty = (t: Parameters<typeof printTy>[0]) => printTy(t, { abbrev: o.abbrev, html: false });
  const rows = nodeOrder(L.tree, par).map((n) => {
    const hs = isTermJ(L) ? [] : printList(L.hyps.filter((h) => h.node === n).map((h) => ({ f: h.f, at: n })),
      { abbrev: o.abbrev, html: false });
    const vs = [...L.vars.filter((x) => vars[x]?.node === n)
      .map((x) => { const t = vars[x]?.ty; return t && t.k !== 'base' ? `${x}:${ty(t)}` : x; }),
    ...openedOf(L).filter((y) => contentNode(y) === n).map((y) => printAddr(y, { abbrev: o.abbrev, html: false }))];
    const ctx = isTermJ(L) ? `(${vs.join(', ') || '·'})` : `(${vs.join(', ') || '·'} ; ${hs.join(', ') || '·'})`;
    const goal = n !== L.focus ? '' : isTermJ(L)
      ? `  ⊢ ${printTerm(L.term, { abbrev: o.abbrev, html: false })} : ${ty(L.ty)}`
      : `  ⊢ ${printText(L.concl, n, o.abbrev)}`;
    return `    ${n}: ${ctx}${goal}`;
  });
  return [`${o.index + 1}. ${name}${cites}${isTheorem(L) ? ' (theorem)' : ''}   [${tree}]`, ...rows].join('\n');
}

export function lineHtml(L: AnyJudgement, par: Registry, vars: VarRegistry, o: LineViewOpts): string {
  const preview = o.index === null;
  const cls = ['ln', preview ? 'preview' : '', o.selected ? 'sel' : '', o.errors.length ? 'bad' : '',
    !o.errors.length && o.badCites.length ? 'weak' : '', o.inMacro ? 'inmacro' : '',
    o.inMacro === 'last' ? 'mlast' : '', isTermJ(L) ? 'tln' : ''].join(' ');
  let rows = '';
  for (const n of nodeOrder(L.tree, par)) {
    const hs = isTermJ(L) ? [] : printList(L.hyps.filter((h) => h.node === n).map((h) => ({ f: h.f, at: n })),
      { abbrev: o.abbrev, html: true }, (x) => `<span class="fml">${x}</span>`);
    const vs = [...L.vars.filter((x) => vars[x]?.node === n).map((x) => varHtml(x, vars, o.abbrev)),
      ...openedOf(L).filter((y) => contentNode(y) === n)
        .map((y) => `<span class="opn" title="opened: a value here">${esc(printAddr(y, { abbrev: o.abbrev, html: false }))}</span>`)];
    const dot = '<span class="dot">·</span>';
    const ctx = isTermJ(L) ? `(${vs.length ? vs.join(', ') : dot})`
      : `(${vs.length ? vs.join(', ') : dot} ; ${hs.length ? hs.join(', ') : dot})`;
    const foc = n === L.focus;
    const goal = !foc ? '' : isTermJ(L)
      ? `<span class="fml term">${printTerm(L.term, { abbrev: o.abbrev, html: true })} : ${tyHtml(L, o.abbrev)}</span>`
      : fml(L.concl, n, o.abbrev);
    rows += `<div class="row${foc ? ' foc' : ''}"><span class="nn">${n}:</span><span class="ctx">${ctx}</span>` +
      `<span class="goal">${goal}</span></div>`;
  }
  const name = o.label ? `<span class="mname">${esc(o.label)}</span>`
    : `<span class="nm">${esc(ruleById(o.rule)?.name ?? o.rule)}</span>`;
  const thm = isTheorem(L) ? '<span class="badge">theorem</span>' : '';
  const cites = o.cites.length ? ' ' + o.cites.map((c) => c + 1).join(', ') : '';
  const note = (L.note?.length ? `<span class="why">${noteHtml(L.note, o.abbrev)}</span>` : '') +
    (o.extra ? `<span class="why">${o.extra}</span>` : '');
  const errs = o.errors.map((e) => `<span class="msg">${esc(e)}</span>`).join('');
  const weak = !o.errors.length && o.badCites.length
    ? `<span class="cited">cites line${o.badCites.length > 1 ? 's' : ''} ${o.badCites.map((c) => c + 1).join(', ')}, ` +
      'which has problems</span>' : '';
  return `<div class="${cls}" data-line="${preview ? '' : o.index}">` +
    `<div class="no">${preview ? '' : `<span>${(o.index as number) + 1}.</span>` +
      `<button class="del" data-del="${o.index}" title="delete this line and the lines that depend on it">×</button>`}</div>` +
    `<div>${treeSvg(L.tree, par, L.focus, isTermJ(L) ? undefined : L.arrow, { frozen: frozenOf(L) })}</div>` +
    `<div class="rows">${rows}</div>` +
    `<div class="rule">${name}${cites}${thm}${note}${errs}${weak}</div></div>`;
}
