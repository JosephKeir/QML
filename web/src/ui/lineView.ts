/** A line as the layout shows it: the tree, a row per node (variables ; hypotheses), `⊢ φ` on the
 *  focus row, and the rule with the lines it cites. */
import { isTheorem, type Judgement, type NotePart } from '../core/line';
import type { Registry } from '../core/tree';
import { esc, printHtml } from '../notation/print';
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

export function lineHtml(L: Judgement, par: Registry, o: LineViewOpts): string {
  const preview = o.index === null;
  const cls = ['ln', preview ? 'preview' : '', o.selected ? 'sel' : '', o.errors.length ? 'bad' : '',
    !o.errors.length && o.badCites.length ? 'weak' : ''].join(' ');
  let rows = '';
  for (const n of nodeOrder(L.tree, par)) {
    const hs = L.hyps.filter((h) => h.node === n).map((h) => fml(h.f, n, o.abbrev));
    const ctx = `(<span class="dot">·</span> ; ${hs.length ? hs.join(', ') : '<span class="dot">·</span>'})`;
    const foc = n === L.focus;
    rows += `<div class="row${foc ? ' foc' : ''}"><span class="nn">${n}:</span><span class="ctx">${ctx}</span>` +
      `<span class="goal">${foc ? fml(L.concl, n, o.abbrev) : ''}</span></div>`;
  }
  const name = ruleById(o.rule)?.name ?? o.rule;
  const thm = isTheorem(L) ? '<span class="badge">theorem</span>' : '';
  const cites = o.cites.length ? ' ' + o.cites.map((c) => c + 1).join(', ') : '';
  const note = L.note?.length ? `<span class="why">${noteHtml(L.note, o.abbrev)}</span>` : '';
  const errs = o.errors.map((e) => `<span class="msg">${esc(e)}</span>`).join('');
  const weak = !o.errors.length && o.badCites.length
    ? `<span class="cited">cites line${o.badCites.length > 1 ? 's' : ''} ${o.badCites.map((c) => c + 1).join(', ')}, ` +
      'which has problems</span>' : '';
  return `<div class="${cls}" data-line="${preview ? '' : o.index}">` +
    `<div class="no">${preview ? '' : (o.index as number) + 1 + '.'}</div>` +
    `<div>${treeSvg(L.tree, par, L.focus, L.arrow)}</div>` +
    `<div class="rows">${rows}</div>` +
    `<div class="rule"><span class="nm">${esc(name)}</span>${cites}${thm}${note}${errs}${weak}</div></div>`;
}
