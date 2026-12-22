/** The page: state, the three panels, the explanations drawer, and events. */
import './style.css';
import { checkDerivation, envOf, macroMembers, type LineReport } from '../check/check';
import { deleteLines, toDelete } from '../core/edit';
import { isTermLine, type Derivation, type FormulaLine, type Line } from '../core/line';
import { fromJSON, toJSON } from '../core/serialize';
import { badSymbolName } from '../core/signature';
import { AXIOM_INFO, strongRows, type Axiom } from '../core/system';
import type { Registry } from '../core/tree';
import type { VarRegistry } from '../core/vars';
import { buildExample, emptyDerivation, EXAMPLES } from '../examples';
import { esc, printTerm, printTy } from '../notation/print';
import { RULES, ruleById } from '../rules';
import { DERIVED, derivedById } from '../rules/derived';
import { compose, ctxModelFor, fields, fittingTerms, paletteProblem, type CtxField } from './composer';
import { treeSvg } from './treeSvg';
import { explainHtml } from './explain';
import { exportLean } from '../export/lean';
import { lineHtml, lineText } from './lineView';
import {
  F, FLAT_EXAMPLE_LIST, flatClick, flatDerivationText, flatExample, flatField, flatLean, flatRecheck, flatReset,
  freshFlat, renderFlatComposer, renderFlatLines,
} from './flat';
import { flatExplainHtml } from './flatExplain';
import { deleteLinesF, fromFlatJSON, isFlatFile, toDeleteF, toFlatJSON } from '../flat/edit';
import type { Signature } from '../core/signature';

interface State {
  d: Derivation;
  report: LineReport[];
  sel: number[];
  rule: string | null;
  ch: Record<string, string>;
  order: 'lr' | 'rl';
  abbrev: boolean;
  showSteps: boolean;
  pending: { lines: Line[]; regAdd: Registry; varAdd: VarRegistry } | null;
  /** The example menu's value: an example's index, 'fresh' or 'own'. */
  which: string;
  /** Flat K mode (plan §13): the derivation panel shows the flat derivation (`./flat.ts`). */
  flat: boolean;
  /** The flat example menu's value. */
  flatWhich: string;
}

const S: State = {
  d: emptyDerivation(), report: [], sel: [], rule: null, ch: {}, order: 'lr', abbrev: true, showSteps: false,
  pending: null, which: 'own', flat: false, flatWhich: 'own',
};
/** The signature of the mode shown. */
const sig = (): Signature => (S.flat ? F.d.signature : S.d.signature);

const $ = <T extends HTMLElement = HTMLElement>(q: string) => document.querySelector(q) as T;
const env = () => envOf(S.d);
const resetComposer = () => { S.sel = []; S.rule = null; S.ch = {}; S.pending = null; };
const ruleName = (id: string) => ruleById(id)?.name ?? derivedById(id)?.name ?? id;

/* ---------------------------------------------------------------- saving */

const STORE = 'qml-v14-tool';

/** After every change: recheck, and keep the work in the browser. */
function changed() {
  S.report = checkDerivation(S.d);
  flatRecheck();
  try {
    localStorage.setItem(STORE, JSON.stringify({ d: toJSON(S.d), flat: toFlatJSON(F.d),
      prefs: { abbrev: S.abbrev, order: S.order, showSteps: S.showSteps, flatMode: S.flat, marks: F.marks } }));
    $('#saved').textContent = 'kept in this browser';
  } catch {
    $('#saved').textContent = 'not kept: browser storage unavailable';
  }
}

/** `which`: the example loaded, `'fresh'` (a fresh derivation) or `'own'` (kept work, a file). */
function load(d: Derivation, which: number | 'fresh' | 'own') {
  S.d = d;
  resetComposer();
  changed();
  $<HTMLSelectElement>('#example').value = String(which);
  S.which = String(which);
  renderAll();
}

/** Flat mode's `load`. */
function loadFlat(d: typeof F.d, which: number | 'fresh' | 'own') {
  F.d = d;
  flatReset();
  S.flat = true;
  S.flatWhich = String(which);
  changed();
  renderAll();
}

function restore(): boolean {
  try {
    const raw = localStorage.getItem(STORE);
    if (!raw) return false;
    const o = JSON.parse(raw);
    Object.assign(S, { abbrev: o.prefs?.abbrev ?? true, order: o.prefs?.order ?? 'lr', showSteps: !!o.prefs?.showSteps });
    F.marks = o.prefs?.marks ?? true;
    if (o.flat) {
      try { F.d = fromFlatJSON(o.flat); } catch { /* the flat work is lost, the rest kept */ }
    }
    S.flat = !!o.prefs?.flatMode;
    load(fromJSON(o.d), 'own');
    return true;
  } catch {
    return false;
  }
}

function download(text: string, file: string, type: string) {
  const blob = new Blob([text], { type });
  const a = document.createElement('a');
  a.href = URL.createObjectURL(blob);
  a.download = file;
  a.click();
  URL.revokeObjectURL(a.href);
}

/** The last line as a Lean file: a `Proof` term, checked against `QML/QML_v14_Export.lean`. */
function exportToLean() {
  try {
    download(S.flat ? flatLean() : exportLean(S.d, { name: 'Derivation' }), 'Derivation.lean', 'text/plain');
    $('#saved').textContent = 'Derivation.lean: put it in the repo\'s QML/ folder and run  lake env lean QML/Derivation.lean';
  } catch (e) {
    alert(`Cannot export to Lean: ${(e as Error).message}`);
  }
}

/* ---------------------------------------------------------------- panels */

function renderSig() {
  const chip = (kind: string, name: string, shown: string, ar: number) =>
    `<span class="chip"><span class="math">${shown}</span><span class="ar">/${ar}</span>` +
    `<button data-${kind}="${esc(name)}" title="remove">×</button></span>`;
  const vs = document.querySelector<HTMLElement>('.vars');
  if (vs) vs.hidden = S.flat;
  $('#relChips').innerHTML = sig().rels.map((r) => chip('rel', r.name, `<i>${esc(r.name)}</i>`, r.arity))
    .join('') || '<span class="note">none</span>';
  $('#funcChips').innerHTML = sig().funcs.map((f) => chip('func', f.name, esc(f.name), f.arity))
    .join('') || '<span class="note">none</span>';
  $('#varChips').innerHTML = Object.entries(S.d.variables).map(([x, v]) =>
    `<span class="chip"><span class="fv">${esc(x)}</span>${v.ty.k === 'base' ? '' : `<span class="tyann">:` +
      `${printTy(v.ty, { abbrev: S.abbrev, html: true })}</span>`}<span class="ar">at node ${v.node}</span>` +
    `<button data-var="${esc(x)}" title="remove (if no line uses it)">×</button></span>`).join('') ||
    '<span class="note">none yet</span>';
}

function renderSys() {
  const sw = '<div class="flatsw"><label><input type="checkbox" id="flatMode" ' + (S.flat ? 'checked' : '') +
    '> <b>Flat K</b>: the original language, □ and ◇<sub>x</sub> primitive, a context a list of typed ' +
    'variables (no tree, nodes or @), weak K only; proofs export to V12’s calculus.</label>' +
    (S.flat ? '<span class="note"> The tree sequents’ derivation is kept; untick to go back to it.</span>' : '') +
    '</div>';
  $('#strongNote').hidden = S.flat;
  if (S.flat) { $('#sys').innerHTML = sw; return; }
  $('#sys').innerHTML = sw + AXIOM_INFO.map((a) => {
    const on = a.id === 'K' || S.d.system[a.id];
    const head = a.id === 'K'
      ? '<div class="head">K <span class="always">always on</span></div>'
      : `<div class="head"><label><input type="checkbox" data-ax="${a.id}" ${on ? 'checked' : ''}> ${a.name}</label></div>`;
    const tip = `Strong rows of ${a.name} act on ${a.rows}. Rule law uses the rows ticked` +
      (on ? '.' : `; they need ${a.name} on.`);
    const rows = strongRows(a).map((r) =>
      `<label title="${esc(tip)}"${on ? '' : ' class="off"'}><input type="checkbox" data-strong="${r.key}" ` +
      `${S.d.system.strong[r.key] ? 'checked' : ''} ${on ? '' : 'disabled'}> <span>${esc(r.label)}</span></label>`).join('');
    return `<div class="ax${on ? ' on' : ''}">${head}<div class="weak">${esc(a.weak)}</div>` +
      `<div class="strong">${rows}</div></div>`;
  }).join('');
}

function renderLines() {
  if (S.flat) { renderFlatLines($('#lines'), S.showSteps); return; }
  const lines = S.d.lines, members = macroMembers(lines);
  if (!lines.length) {
    $('#lines').innerHTML = '<p class="note" style="padding:8px 4px">No lines yet: choose <b>hyp</b>, ' +
      '<b>⊤I</b> or <b>LEM</b> below.</p>';
    return;
  }
  const rep = (i: number) => S.report[i] ?? { errors: [], badCites: [] };
  $('#lines').innerHTML = lines.map((L, i) => {
    if (!S.showSteps && members.has(i)) return '';
    const base = { index: i, selected: S.sel.includes(i), abbrev: S.abbrev, rule: L.rule, cites: L.cites,
      errors: rep(i).errors, badCites: rep(i).badCites };
    const m = L.macro;
    if (m) {
      const name = ruleName(m.rule), span = m.start < i ? `lines ${m.start + 1}–${i + 1}` : `line ${i + 1}`;
      if (S.showSteps) return lineHtml(L, S.d.registry, S.d.variables, { ...base, inMacro: 'last', extra: `end of ${esc(name)} (${span})` });
      const group = Array.from({ length: i - m.start + 1 }, (_, t) => m.start + t);
      const errors = group.flatMap((g) => rep(g).errors.map((e) => (g === i ? e : `step ${g + 1}: ${e}`)));
      const badCites = m.cites.filter((c) => rep(c).errors.length || rep(c).badCites.length);
      return lineHtml({ ...L, note: m.note }, S.d.registry, S.d.variables, { ...base, label: name, cites: m.cites, errors, badCites,
        extra: `${i - m.start + 1} primitive line${i > m.start ? 's' : ''} (${span})` });
    }
    return lineHtml(L, S.d.registry, S.d.variables, { ...base, inMacro: members.has(i) ? 'inner' : undefined });
  }).join('');
}

/** The derivation as plain Unicode text, as the page shows it (derived rules folded or not).  The
 *  lines shown are numbered 1, 2, 3, … and their citations follow (the page keeps the real numbers,
 *  with gaps where a derived rule's steps are hidden); if a shown line cites a hidden one, the real
 *  numbers are kept. */
function derivationText(): string {
  const lines = S.d.lines, members = macroMembers(lines), fold = !S.showSteps;
  const shown = lines.map((L, i) => {
    const m = L.macro, base = { index: i, abbrev: S.abbrev, rule: L.rule, cites: L.cites };
    return m && fold ? { ...base, label: ruleName(m.rule), cites: m.cites } : base;
  }).filter((o) => !(fold && members.has(o.index)));
  const num = new Map(shown.map((o, k) => [o.index, k]));
  const renumber = shown.every((o) => o.cites.every((c) => num.has(c)));
  return shown.map((o) => lineText(lines[o.index], S.d.registry, S.d.variables, renumber
    ? { ...o, index: num.get(o.index)!, cites: o.cites.map((c) => num.get(c)!) } : o)).join('\n\n') + '\n';
}

async function copyText() {
  const text = S.flat ? flatDerivationText(S.showSteps) : derivationText();
  try {
    await navigator.clipboard.writeText(text);
  } catch {
    // No clipboard API (an insecure context): select the text in a hidden textarea and copy that.
    const ta = document.createElement('textarea');
    ta.value = text;
    document.body.appendChild(ta);
    ta.select();
    document.execCommand('copy');
    ta.remove();
  }
  $('#saved').textContent = 'copied as text';
}

/* ---------------------------------------------------------------- composer */

function renderComposer() {
  if (S.flat) { renderFlatComposer($('#composer'), S.order); return; }
  const sel = S.sel.map((i) => S.d.lines[i]);
  let h = '<h3>New line</h3>';
  h += `<div class="help">Order: <label><input type="radio" name="ord" value="lr" ${S.order === 'lr' ? 'checked' : ''}>` +
    ' cite lines, then pick a rule</label> &nbsp; <label><input type="radio" name="ord" value="rl" ' +
    `${S.order === 'rl' ? 'checked' : ''}> pick a rule, then cite lines</label></div>`;
  h += `<div class="help" style="margin-top:4px">${sel.length
    ? 'Citing ' + S.sel.map((i) => `line ${i + 1}`).join(', ') + ' &nbsp;<button data-act="clearsel">clear</button>'
    : 'Click lines above to cite them.'}</div>`;
  const button = (id: string, name: string, summary: string, gated: boolean) => {
    const why = paletteProblem(env(), id, sel);
    const dis = gated || (S.order === 'lr' && why);
    return `<button data-rule="${id}" class="${S.rule === id ? 'on' : ''}" ${dis ? 'disabled' : ''} ` +
      `title="${esc(summary + (why ? ' — ' + why : ''))}">${esc(name)}</button>`;
  };
  const groups: [string, string[]][] = [
    ...(['Start', 'Connectives', 'Modal', 'Quantifiers', 'Terms'] as const).map((g): [string, string[]] => [g,
      RULES.filter((r) => r.group === g && r.id !== 'Wt')
        .map((r) => button(r.id, r.name, r.summary, !!r.gate && !S.d.system[r.gate]))]),
    ['Derived', DERIVED.map((r) => button(r.id, r.name, `${r.summary} (Expands to: ${r.expands}.)`, false))],
  ];
  h += '<div class="palette">' + groups.map(([g, bs]) =>
    `<div class="grp"><span class="gname">${g}</span><div class="btns">${bs.join('')}</div></div>`).join('') + '</div>';
  h += '<div class="detail" id="detail"></div>';
  h += '<p class="help">Typing: <code>-&gt;</code> <code>&amp;</code> <code>|</code> <code>~</code> ' +
    '<code>T</code> (⊤) <code>F</code> (⊥) <code>[]</code> <code>&lt;&gt;</code> <code>nu0</code> (ν<sub>0</sub>) ' +
    '<code>@1</code> <code>#0</code> (a bound branch, ▢0). □ and ◇ are read at the focus: ' +
    '<code>[]p</code> at node 1 is ν<sub>1</sub> @▢0 p. Several hypotheses at a node: <code>[]~p; q</code>. ' +
    'First order: <code>P(x, f(c))</code>, <code>s = t</code>, <code>s == t</code> (≡, at any type), ' +
    '<code>all x φ</code>, <code>ex x φ</code> ' +
    '(binding tightly, like ~; <code>all x, φ</code> or <code>all x. φ</code> reaches as far right as it ' +
    'can, and is how formulas are shown). Variables at a node: ' +
    '<code>y, z: []base</code> (a new name is declared there; <code>x</code> is kept for bound ' +
    'variables). Types: <code>base</code> (ι), <code>1</code>, ' +
    '<code>A * B</code>, <code>[]A</code>, <code>@1 A</code>, <code>nu. A</code>; <code>all y:[]base φ</code>. ' +
    'Addresses: <code>y_1</code> (y\'s value at 1, in full <code>y[1]@1</code>), <code>y_{1,#0}</code>, ' +
    '<code>p.1</code>, <code>p.2</code>. Terms: <code>[]c</code> (□c), <code>&lt;s, t&gt;</code>, <code>()</code>, ' +
    '<code>@1 u</code>, <code>nu. u</code>. Possible objects: the type <code>&lt;&gt;A</code> (◇A); a ' +
    'content <code>o{1}</code> (o⦃1⦄, o\'s content at 1, a value only where opened: the <i>opened</i> field, ' +
    'or ◇⁰); <code>&lt;&gt;0_{o{1}} φ</code> (◇⁰<sub>o⦃1⦄</sub> φ), <code>&lt;&gt;_o φ</code> (◇<sub>o</sub> φ), ' +
    '<code>[]_o φ</code> (□<sub>o</sub> φ); the term <code>&lt;&gt;_o u</code> (◇<sub>o</sub> u, u at its own ' +
    'branch #0 with o{#0} opened). With <code>y: &lt;&gt;base</code> at node 0 and 0 → 1: ' +
    '<code>&lt;&gt;_y P(y{#0})</code> (at some successor y is present and its content is P; inside ◇ ' +
    'the new world is #0), or <code>&lt;&gt;0_{y{1}} @1 P(y{1})</code> (y is present at node 1 and ' +
    'its content there is P).</p>';
  $('#composer').innerHTML = h;
  renderDetail();
}

function renderDetail() {
  const el = $('#detail');
  if (!el) return;
  const id = S.rule;
  const prim = id ? ruleById(id) : undefined, der = id ? derivedById(id) : undefined;
  if (!id || (!prim && !der)) { el.innerHTML = '<span class="help">Pick a rule.</span>'; return; }
  const sel = S.sel.map((i) => S.d.lines[i]);
  const about = prim ? `${esc(prim.summary)} (Lean: <code>${prim.lean}</code>)`
    : `${esc(der!.summary)} (Expands to: ${esc(der!.expands)}.)`;
  let h = `<div><span class="math" style="font-size:16px">${esc(ruleName(id))}</span> &nbsp;` +
    `<span class="help">${about} <a href="#" data-explain="${id}">more</a></span></div>`;
  const why = paletteProblem(env(), id, sel);
  if (why) { el.innerHTML = h + `<p class="err">${esc(why)}</p>` + termChips(id, sel); return; }
  const fs = fields(env(), S.d.lines, id, sel, S.ch, S.abbrev);
  h += '<div class="params">' + fs.map((f) => {
    if (f.kind === 'context') return ctxHtml(f);
    if (f.kind !== 'select') {
      const ph = { fml: id === 'exI' ? 'e.g. ex x P(x)' : 'e.g. [](p -> q)', name: 'e.g. y, y: []base, y_1',
        term: 'e.g. f(c), []c, <c, d>', ty: 'e.g. []base, <>base' }[f.kind];
      return `<label>${esc(f.label)} <input type="text" data-p="${f.key}" value="${esc(S.ch[f.key] ?? '')}" ` +
        `placeholder="${ph}" autocomplete="off" spellcheck="false"></label>`;
    }
    if (!f.options.some(([v]) => v === S.ch[f.key])) {
      if (f.options.length) S.ch[f.key] = f.options[0][0];
      else delete S.ch[f.key];
    }
    return `<label>${esc(f.label)} <select data-p="${f.key}"${f.rerender ? ' data-rerender="1"' : ''}>` +
      f.options.map(([v, t]) => `<option value="${esc(v)}" ${S.ch[f.key] === v ? 'selected' : ''}>${esc(t)}</option>`)
        .join('') + '</select></label>';
  }).join('') + '</div>' + termChips(id, sel) + '<div id="preview"></div>';
  el.innerHTML = h;
  renderPreview();
}

/** The context builder: (1) copy a line's context, (2) add nodes one at a time, (3) the focus,
 *  (4) a node's variables and hypotheses, the node chosen in a menu or by clicking the picture. */
function ctxHtml(f: CtxField): string {
  const e = env(), M = ctxModelFor(e, S.d.lines, S.ch, f), par = { ...S.d.registry, ...M.regAdd };
  if (f.start && !M.tree.includes(+(S.ch.focus ?? NaN))) S.ch.focus = String(M.tree[0]);
  const focus = f.start ? +S.ch.focus : f.baseFocus;
  if (!M.tree.includes(+(S.ch.at ?? NaN))) S.ch.at = String(focus);
  const at = +S.ch.at;
  if (!M.addOpts.some(([v]) => v === S.ch.pick)) S.ch.pick = M.addOpts[0]?.[0] ?? '';
  const opt = (v: string, t: string, cur?: string) =>
    `<option value="${esc(v)}" ${cur === v ? 'selected' : ''}>${esc(t)}</option>`;
  const step = (n: number, body: string) => `<div class="step"><span class="sn">${n}</span>${body}</div>`;
  let h = `<fieldset class="ctxb"><legend>${f.start ? 'The context' : 'Grow the context'}</legend>`;
  h += step(1, `<label>${f.start ? 'Start from' : 'Take in'} <select data-p="ctx" data-rerender="1">` +
    opt('none', f.start ? 'the root alone' : 'nothing more', S.ch.ctx ?? 'none') +
    S.d.lines.map((_, i) => opt(`L${i}`, `the context of line ${i + 1}`, S.ch.ctx)).join('') + '</select></label>' +
    `<span class="help">${f.start ? 'Lines meet in a rule (∧I, →E, …) only with the same context: start from a ' +
      'line\'s to get its nodes, variables and hypotheses.' : 'Another line\'s nodes, variables and hypotheses, ' +
      'to meet it in a rule.'}</span>`);
  const n = M.added.length;
  const chips = M.added.map((a, k) => `<span class="chip">${a.node} <span class="ar">${a.fresh ? 'new, ' : ''}` +
    `${a.frozen ? 'frozen, ' : ''}child of ` +
    `${a.parent}</span>${k === n - 1 ? '<button data-act="rmnode" title="remove this node">×</button>' : ''}</span>`).join('');
  h += step(2, '<div class="col"><div class="nodes"><span>Nodes</span>' +
    `${treeSvg(M.tree, par, focus, undefined, { pick: true, ring: at, frozen: M.frozen })}${chips}</div>` +
    (M.addOpts.length ? `<div class="row"><label>add <select data-p="pick">${M.addOpts.map(([v, t]) => opt(v, t, S.ch.pick))
      .join('')}</select></label> <button data-act="addnode">add node</button></div>` : '') + '</div>');
  if (f.start) {
    h += step(3, `<label>focus <select data-p="focus" data-rerender="1">${M.tree.map((x) => opt(String(x), String(x),
      S.ch.focus)).join('')}</select></label><span class="help">where the line\'s formula is read</span>`);
  }
  const count = (x: number) => {
    const v = (S.ch[`vars@${x}`] ?? '').split(/[,;]/).filter((y) => y.trim()).length;
    const op = (S.ch[`open@${x}`] ?? '').split(/[,;]/).filter((y) => y.trim()).length;
    const hs = (S.ch[`hyps@${x}`] ?? '').split(/[;\n]/).filter((y) => y.trim()).length;
    const parts = [v ? `${v} variable${v > 1 ? 's' : ''}` : '', op ? `${op} opened` : '',
      hs ? `${hs} hypothes${hs > 1 ? 'es' : 'is'}` : ''];
    return parts.filter(Boolean).length ? ` (${parts.filter(Boolean).join(', ')} added)` : '';
  };
  h += step(f.start ? 4 : 3, `<label>at node <select data-p="at" data-rerender="1">${M.tree.map((x) =>
    opt(String(x), `${x}${count(x)}`, S.ch.at)).join('')}</select></label>` +
    '<span class="help">(or click a node in the picture)</span>' +
    `<label>variables <input type="text" data-p="vars@${at}" value="${esc(S.ch[`vars@${at}`] ?? '')}" ` +
    'placeholder="e.g. y, z: []base" autocomplete="off" spellcheck="false"></label>' +
    `<label>opened <input type="text" data-p="open@${at}" value="${esc(S.ch[`open@${at}`] ?? '')}" ` +
    `placeholder="e.g. o (for o{${at}})" autocomplete="off" spellcheck="false" ` +
    `title="possible contents opened here: o, for o's content at ${at} (o : ◇A held one arrow below), or a content in full"></label>` +
    (f.hyps ? `<label>hypotheses <input type="text" data-p="hyps@${at}" value="${esc(S.ch[`hyps@${at}`] ?? '')}" ` +
      'placeholder="e.g. []~p; q" autocomplete="off" spellcheck="false"></label>' : ''));
  return h + '<div class="help">The new line below shows the context as built.</div></fieldset>';
}

/** For a rule that takes a term, the term lines that fit, to cite with one click. */
function termChips(id: string, sel: Line[]): string {
  if (!['allE', 'exI'].includes(id) || sel.some(isTermLine)) return '';
  const f = sel.find((L) => !isTermLine(L)) as FormulaLine | undefined;
  if (id !== 'eqI' && !f) return '';
  const ty = f && id === 'allE' && f.concl.k === 'all' ? f.concl.ty : undefined;
  const idx = f ? fittingTerms(S.d.lines, f, ty) : S.d.lines.flatMap((L, i) => (isTermLine(L) ? [i] : []));
  if (!idx.length) return '';
  return '<p class="help">Or cite a term line that fits: ' + idx.map((i) => {
    const T = S.d.lines[i];
    const t = isTermLine(T) ? printTerm(T.term, { abbrev: S.abbrev, html: true }) : '';
    return `<button class="tchip" data-addsel="${i}">line ${i + 1}: <span class="math">${t}</span></button>`;
  }).join(' ') + '</p>';
}

function renderPreview() {
  const el = $('#preview');
  if (!el || !S.rule) return;
  try {
    const { lines, regAdd, varAdd } = compose(env(), S.d.lines, S.rule, S.sel, S.ch);
    const par = { ...S.d.registry, ...regAdd }, n = S.d.lines.length;
    const vars = { ...S.d.variables, ...varAdd };
    const view = (L: Line, k: number, label?: string) => lineHtml(L, par, vars, {
      index: null, selected: false, abbrev: S.abbrev, rule: L.rule, cites: L.macro && label ? L.macro.cites : L.cites,
      errors: [], badCites: [], label, extra: k >= 0 ? `will be line ${n + k + 1}` : undefined });
    const last = lines[lines.length - 1];
    const body = last.macro && !S.showSteps
      ? view({ ...last, note: last.macro.note }, lines.length - 1, ruleName(last.macro.rule)) +
        `<div class="help">${lines.length} primitive line${lines.length > 1 ? 's' : ''}, hidden while the steps ` +
        'of derived rules are not shown.</div>'
      : lines.map((L, k) => view(L, k)).join('');
    el.innerHTML = `<div class="help">The new line${lines.length > 1 ? 's' : ''}:</div>${body}` +
      `<div style="margin-top:6px"><button id="addLine">Add line${lines.length > 1 ? 's' : ''}</button></div>`;
    S.pending = { lines, regAdd, varAdd };
  } catch (e) {
    S.pending = null;
    el.innerHTML = `<p class="err">${esc((e as Error).message)}</p>`;
  }
}

function renderAll() {
  $<HTMLInputElement>('#abbrev').checked = S.abbrev;
  $<HTMLInputElement>('#steps').checked = S.showSteps;
  $<HTMLInputElement>('#marks').checked = F.marks;
  $('#abbrevL').hidden = S.flat;
  $('#marksL').hidden = !S.flat;
  examples();
  renderSig(); renderSys(); renderLines(); renderComposer();
}

/** The example menu, for the mode shown. */
function examples() {
  const el = $<HTMLSelectElement>('#example'), list = S.flat ? FLAT_EXAMPLE_LIST : EXAMPLES;
  el.innerHTML = '<option value="own" hidden>(your derivation)</option>' +
    '<option value="fresh">(fresh derivation)</option>' +
    list.map((e, k) => `<option value="${k}">${esc(e.name)}</option>`).join('');
  el.value = S.flat ? S.flatWhich : S.which;
}

const flatHost = {
  refresh: () => { renderLines(); renderComposer(); },
  changed: () => { S.flatWhich = 'own'; changed(); $<HTMLSelectElement>('#example').value = 'own'; },
  order: () => S.order,
};

/* ---------------------------------------------------------------- the drawer */

function openDrawer(id?: string) {
  const body = $('#drawerBody'), mode = S.flat ? 'flat' : 'trees';
  if (!body.innerHTML || body.dataset.mode !== mode) {
    body.innerHTML = S.flat ? flatExplainHtml() : explainHtml();
    body.dataset.mode = mode;
  }
  $('#drawer').classList.add('open');
  if (id) {
    const el = document.getElementById(`explain-${id}`);
    if (el) {
      el.scrollIntoView({ block: 'start' });
      el.classList.add('flash');
      setTimeout(() => el.classList.remove('flash'), 1200);
    }
  }
}

/** The toolbar's buttons in flat mode (true if handled). */
function toolbarFlat(t: HTMLElement): boolean {
  if (t.id === 'undo' && F.d.lines.length) {
    F.d = deleteLinesF(F.d, toDeleteF(F.d.lines, F.d.lines.length - 1));
    flatReset(); flatHost.changed(); flatHost.refresh(); return true;
  }
  if (t.id === 'clear') {
    if (F.d.lines.length && !confirm('Clear every line?')) return true;
    F.d = { ...freshFlat(), signature: F.d.signature };
    flatReset(); flatHost.changed(); flatHost.refresh(); return true;
  }
  if (t.id === 'save') { download(toFlatJSON(F.d), 'flat-derivation.json', 'application/json'); return true; }
  return false;
}

/* ---------------------------------------------------------------- events */

document.addEventListener('click', (ev) => {
  const t = ev.target as HTMLElement;
  const ex = t.closest<HTMLElement>('[data-explain]');
  if (ex) { ev.preventDefault(); openDrawer(ex.dataset.explain); return; }
  if (t.id === 'explain') { openDrawer(); return; }
  if (t.id === 'drawerClose') { $('#drawer').classList.remove('open'); return; }
  if (S.flat && flatClick(t, flatHost)) return;
  if (S.flat && toolbarFlat(t)) return;
  const del = t.closest<HTMLElement>('[data-del]');
  if (del) {
    const gone = toDelete(S.d.lines, +del.dataset.del!);
    const list = gone.map((g) => g + 1).join(', ');
    if (confirm(gone.length > 1 ? `Delete lines ${list}? (They depend on line ${+del.dataset.del! + 1}.)`
      : `Delete line ${list}?`)) {
      S.d = deleteLines(S.d, gone);
      resetComposer(); changed(); renderLines(); renderComposer();
    }
    return;
  }
  const rel = t.closest<HTMLElement>('[data-rel]');
  if (rel) {
    sig().rels = sig().rels.filter((x) => x.name !== rel.dataset.rel);
    changed(); renderAll(); return;
  }
  const fn = t.closest<HTMLElement>('[data-func]');
  if (fn) {
    sig().funcs = sig().funcs.filter((x) => x.name !== fn.dataset.func);
    changed(); renderAll(); return;
  }
  const vr = t.closest<HTMLElement>('[data-var]');
  if (vr) {
    const x = vr.dataset.var!, user = S.d.lines.findIndex((L) => L.vars.includes(x));
    if (user >= 0) { alert(`${x} is used by line ${user + 1}: delete that line first.`); return; }
    delete S.d.variables[x];
    changed(); renderAll(); return;
  }
  const pickNode = t.closest<HTMLElement>('[data-atnode]');
  if (pickNode) { S.ch.at = pickNode.dataset.atnode!; renderDetail(); return; }
  if (t.dataset.act === 'addnode' && S.ch.pick) {
    S.ch.nodes = [...(S.ch.nodes ?? '').split(',').filter(Boolean), S.ch.pick].join(',');
    const f = fields(env(), S.d.lines, S.rule!, S.sel.map((i) => S.d.lines[i]), S.ch, S.abbrev)
      .find((x) => x.kind === 'context') as CtxField | undefined;
    const M = f && ctxModelFor(env(), S.d.lines, S.ch, f);
    if (M?.added.length) S.ch.at = String(M.added[M.added.length - 1].node);
    renderDetail(); return;
  }
  if (t.dataset.act === 'rmnode') {
    const items = (S.ch.nodes ?? '').split(',').filter(Boolean);
    const f = fields(env(), S.d.lines, S.rule!, S.sel.map((i) => S.d.lines[i]), S.ch, S.abbrev)
      .find((x) => x.kind === 'context') as CtxField | undefined;
    const gone = f && ctxModelFor(env(), S.d.lines, S.ch, f).added.pop();
    if (gone) { delete S.ch[`vars@${gone.node}`]; delete S.ch[`open@${gone.node}`]; delete S.ch[`hyps@${gone.node}`]; }
    S.ch.nodes = items.slice(0, -1).join(',');
    renderDetail(); return;
  }
  const add = t.closest<HTMLElement>('[data-addsel]');
  if (add) {
    S.sel = [...S.sel, +add.dataset.addsel!];
    S.ch = {};
    renderLines(); renderComposer(); return;
  }
  const ln = t.closest<HTMLElement>('.ln[data-line]');
  // A drag that selected text is a selection to copy, not a click on the line.
  if (ln && !window.getSelection()?.isCollapsed) return;
  if (ln && ln.dataset.line !== '') {
    const i = +ln.dataset.line!;
    S.sel = S.sel.includes(i) ? S.sel.filter((x) => x !== i) : [...S.sel, i];
    S.ch = {};
    if (S.order === 'lr' && S.rule && paletteProblem(env(), S.rule, S.sel.map((k) => S.d.lines[k]))) S.rule = null;
    renderLines(); renderComposer(); return;
  }
  const rb = t.closest<HTMLElement>('[data-rule]');
  if (rb) { S.rule = rb.dataset.rule === S.rule ? null : rb.dataset.rule!; S.ch = {}; renderComposer(); return; }
  if (t.dataset.act === 'clearsel') { S.sel = []; S.ch = {}; renderLines(); renderComposer(); return; }
  if (t.id === 'addLine' && S.pending) {
    Object.assign(S.d.registry, S.pending.regAdd);
    Object.assign(S.d.variables, S.pending.varAdd);
    S.d.lines.push(...S.pending.lines);
    resetComposer(); changed(); renderLines(); renderComposer(); return;
  }
  if (t.id === 'undo' && S.d.lines.length) {
    const lastI = S.d.lines.length - 1;
    S.d = deleteLines(S.d, toDelete(S.d.lines, lastI));
    resetComposer(); changed(); renderLines(); renderComposer(); return;
  }
  if (t.id === 'clear') {
    if (S.d.lines.length && !confirm('Clear every line?')) return;
    load({ ...emptyDerivation(), signature: S.d.signature, system: S.d.system }, 'own'); return;
  }
  if (t.id === 'save') { download(toJSON(S.d), 'derivation.json', 'application/json'); return; }
  if (t.id === 'lean') { exportToLean(); return; }
  if (t.id === 'copyText') { void copyText(); return; }
  if (t.id === 'open') { $<HTMLInputElement>('#file').click(); return; }
  if (t.id === 'relAdd' || t.id === 'funcAdd') {
    const k = t.id === 'relAdd' ? 'rel' : 'func';
    const input = $<HTMLInputElement>(`#${k}Name`), v = input.value.trim();
    const arity = +$<HTMLInputElement>(`#${k}Arity`).value;
    let bad = badSymbolName(sig(), v, S.flat ? [] : Object.keys(S.d.variables));
    if (!bad && !(Number.isInteger(arity) && arity >= 0 && arity <= 9)) bad = 'the arity is a number from 0 to 9';
    $(`#${k}Err`).textContent = bad;
    if (!bad) {
      (k === 'rel' ? sig().rels : sig().funcs).push({ name: v, arity });
      input.value = ''; changed(); renderAll();
    }
  }
});

document.addEventListener('change', async (ev) => {
  const t = ev.target as HTMLInputElement;
  if (t.id === 'flatMode') { S.flat = t.checked; resetComposer(); flatReset(); changed(); renderAll(); return; }
  if (t.id === 'marks') { F.marks = t.checked; changed(); renderLines(); renderComposer(); return; }
  if (S.flat && flatField(t)) return;
  if (S.flat && t.id === 'example') {
    const fresh = t.value === 'fresh';
    if (F.d.lines.length && !confirm(fresh ? 'Start a fresh flat derivation? (Save first if you want to keep it.)'
      : 'Replace the current flat derivation with the example? (Save it first if you want to keep it.)')) {
      t.value = S.flatWhich; return;
    }
    loadFlat(fresh ? freshFlat() : flatExample(+t.value), fresh ? 'fresh' : +t.value);
    return;
  }
  if (t.dataset.ax) { S.d.system[t.dataset.ax as Axiom] = t.checked; changed(); renderAll(); return; }
  if (t.dataset.strong) {
    S.d.system = { ...S.d.system, strong: { ...S.d.system.strong, [t.dataset.strong]: t.checked } };
    changed(); renderAll(); return;
  }
  if (t.name === 'ord') { S.order = t.value as 'lr' | 'rl'; changed(); renderComposer(); return; }
  if (t.id === 'abbrev') { S.abbrev = t.checked; changed(); renderLines(); renderComposer(); return; }
  if (t.id === 'steps') { S.showSteps = t.checked; S.sel = []; changed(); renderLines(); renderComposer(); return; }
  if (t.id === 'file' && t.files?.[0]) {
    try {
      const text = await t.files[0].text();
      let flat = false;
      try { flat = isFlatFile(JSON.parse(text)); } catch { /* fromJSON says why */ }
      if (flat) loadFlat(fromFlatJSON(text), 'own');
      else { S.flat = false; load(fromJSON(text), 'own'); }
    } catch (e) {
      alert(`Could not open the file: ${(e as Error).message}`);
    }
    t.value = '';
    return;
  }
  if (t.id === 'example') {
    const fresh = t.value === 'fresh';
    if (S.d.lines.length && !confirm(fresh
      ? 'Start a fresh derivation? Every line, variable and added symbol goes, and the system is reset. ' +
        '(Save first if you want to keep them.)'
      : 'Replace the current derivation with the example? (Save it first if you want to keep it.)')) {
      t.value = S.which; return;
    }
    load(fresh ? emptyDerivation() : buildExample(EXAMPLES[+t.value]), fresh ? 'fresh' : +t.value);
    return;
  }
  if (t.dataset.p && t.tagName === 'SELECT') {
    S.ch[t.dataset.p] = t.value;
    if (t.dataset.rerender) renderDetail(); else renderPreview();
  }
});

document.addEventListener('input', (ev) => {
  const t = ev.target as HTMLInputElement;
  if (S.flat && flatField(t)) return;
  if (t.dataset.p && t.tagName === 'INPUT') { S.ch[t.dataset.p] = t.value; renderPreview(); }
});

document.addEventListener('keydown', (ev) => {
  const t = ev.target as HTMLElement;
  if (ev.key === 'Escape') $('#drawer').classList.remove('open');
  if (ev.key === 'Enter' && t.id === 'relName') $('#relAdd').click();
  if (ev.key === 'Enter' && t.id === 'funcName') $('#funcAdd').click();
  if (ev.key === 'Enter' && t.dataset?.p && S.pending) $('#addLine').click();
  if (ev.key === 'Enter' && t.dataset?.fp && F.pending) $('#faddLine').click();
});

examples();
// `?example=N` opens an example (replacing the kept work), `?flat=N` a flat K example (`&marks=0`:
// content marks hidden), `&steps=1` shows derived rules' steps, `&rules` or `&rules=ID` opens the explanations.
const q = new URLSearchParams(location.search);
const exQ = q.get('example'), flQ = q.get('flat');
if (flQ !== null && FLAT_EXAMPLE_LIST[+flQ]) {
  if (q.has('steps')) S.showSteps = q.get('steps') !== '0';
  if (!restore()) load(buildExample(EXAMPLES[0]), 0);
  if (q.has('marks')) F.marks = q.get('marks') !== '0';
  loadFlat(flatExample(+flQ), +flQ);
} else if (exQ !== null && EXAMPLES[+exQ]) {
  if (q.has('steps')) S.showSteps = q.get('steps') !== '0';
  load(buildExample(EXAMPLES[+exQ]), +exQ);
} else if (!restore()) load(buildExample(EXAMPLES[0]), 0);
if (q.has('rules')) openDrawer(q.get('rules') || undefined);
