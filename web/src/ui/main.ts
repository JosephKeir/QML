/** The page: state, the three panels, and events. */
import './style.css';
import { checkDerivation, envOf, type LineReport } from '../check/check';
import type { Derivation, Line } from '../core/line';
import { badSymbolName } from '../core/signature';
import { AXIOM_INFO, strongRows, type Axiom } from '../core/system';
import type { Registry } from '../core/tree';
import { buildExample, emptyDerivation, EXAMPLES } from '../examples';
import { esc } from '../notation/print';
import { PLANNED, RULES, ruleById } from '../rules';
import { compose, fields, paletteProblem } from './composer';
import { lineHtml } from './lineView';

interface State {
  d: Derivation;
  report: LineReport[];
  sel: number[];
  rule: string | null;
  ch: Record<string, string>;
  order: 'lr' | 'rl';
  abbrev: boolean;
  pending: { line: Line; regAdd: Registry } | null;
}

const S: State = {
  d: emptyDerivation(), report: [], sel: [], rule: null, ch: {}, order: 'lr', abbrev: true, pending: null,
};

const $ = <T extends HTMLElement = HTMLElement>(q: string) => document.querySelector(q) as T;
const env = () => envOf(S.d);
const recheck = () => { S.report = checkDerivation(S.d); };
const resetComposer = () => { S.sel = []; S.rule = null; S.ch = {}; S.pending = null; };

function load(d: Derivation, exampleIndex: number | null) {
  S.d = d;
  resetComposer();
  recheck();
  $<HTMLSelectElement>('#example').value = exampleIndex === null ? '' : String(exampleIndex);
  renderAll();
}

/* ---------------------------------------------------------------- panels */

function renderSig() {
  $('#relChips').innerHTML = S.d.signature.rels.map((r) =>
    `<span class="chip"><span class="math"><i>${esc(r.name)}</i></span><span class="ar">/${r.arity}</span>` +
    `<button data-rel="${esc(r.name)}" title="remove">×</button></span>`).join('') ||
    '<span class="note">none</span>';
}

function renderSys() {
  $('#sys').innerHTML = AXIOM_INFO.map((a) => {
    const on = a.id === 'K' || S.d.system[a.id];
    const head = a.id === 'K'
      ? '<div class="head">K <span class="always">always on</span></div>'
      : `<div class="head"><label><input type="checkbox" data-ax="${a.id}" ${on ? 'checked' : ''}> ${a.name}</label></div>`;
    const tip = `Strong rows of ${a.name} act on ${a.rows}. Stage 4: they concern objects only and change ` +
      'nothing propositionally.';
    const rows = strongRows(a).map((r) =>
      `<label title="${esc(tip)}"><input type="checkbox" disabled> <span>${esc(r.label)}</span></label>`).join('');
    return `<div class="ax${on ? ' on' : ''}">${head}<div class="weak">${esc(a.weak)}</div>` +
      `<div class="strong">${rows}</div></div>`;
  }).join('');
}

function renderLines() {
  $('#lines').innerHTML = S.d.lines.length
    ? S.d.lines.map((L, i) => lineHtml(L, S.d.registry, {
      index: i, selected: S.sel.includes(i), abbrev: S.abbrev, rule: L.rule, cites: L.cites,
      errors: S.report[i]?.errors ?? [], badCites: S.report[i]?.badCites ?? [],
    })).join('')
    : '<p class="note" style="padding:8px 4px">No lines yet: choose <b>hyp</b>, <b>⊤I</b> or <b>LEM</b> below.</p>';
}

/* ---------------------------------------------------------------- composer */

function renderComposer() {
  const sel = S.sel.map((i) => S.d.lines[i]);
  let h = '<h3>New line</h3>';
  h += `<div class="help">Order: <label><input type="radio" name="ord" value="lr" ${S.order === 'lr' ? 'checked' : ''}>` +
    ' cite lines, then pick a rule</label> &nbsp; <label><input type="radio" name="ord" value="rl" ' +
    `${S.order === 'rl' ? 'checked' : ''}> pick a rule, then cite lines</label></div>`;
  h += `<div class="help" style="margin-top:4px">${sel.length
    ? 'Citing ' + S.sel.map((i) => `line ${i + 1}`).join(', ') + ' &nbsp;<button data-act="clearsel">clear</button>'
    : 'Click lines above to cite them.'}</div>`;
  const groups = ['Start', 'Connectives', 'Modal', 'Derived'];
  h += '<div class="palette">' + groups.map((g) => {
    const live = RULES.filter((r) => r.group === g).map((r) => {
      const why = paletteProblem(env(), r.id, sel);
      const gated = r.gate && !S.d.system[r.gate];
      const dis = gated || (S.order === 'lr' && why);
      return `<button data-rule="${r.id}" class="${S.rule === r.id ? 'on' : ''}" ${dis ? 'disabled' : ''} ` +
        `title="${esc(r.summary + (why ? ' — ' + why : ''))}">${esc(r.name)}</button>`;
    });
    const later = PLANNED.filter((r) => r.group === g).map((r) =>
      `<button disabled title="${esc(r.summary + ' — coming in step 2')}">${esc(r.name)}</button>`);
    return `<div class="grp"><span class="gname">${g === 'Derived' ? 'Derived (later)' : g}</span>` +
      `<div class="btns">${[...live, ...later].join('')}</div></div>`;
  }).join('') + '</div>';
  h += '<div class="detail" id="detail"></div>';
  h += '<p class="help">Typing: <code>-&gt;</code> <code>&amp;</code> <code>|</code> <code>~</code> ' +
    '<code>T</code> (⊤) <code>F</code> (⊥) <code>[]</code> <code>&lt;&gt;</code> <code>nu0</code> (ν<sub>0</sub>) ' +
    '<code>@1</code> <code>#0</code> (a bound branch, ▢0). □ and ◇ are read at the focus: ' +
    '<code>[]p</code> at node 1 is ν<sub>1</sub> @▢0 p. More hypotheses: <code>1: []~p; 0: q</code>.</p>';
  $('#composer').innerHTML = h;
  renderDetail();
}

function renderDetail() {
  const el = $('#detail');
  if (!el) return;
  const r = S.rule ? ruleById(S.rule) : undefined;
  if (!r) { el.innerHTML = '<span class="help">Pick a rule.</span>'; return; }
  const sel = S.sel.map((i) => S.d.lines[i]);
  let h = `<div><span class="math" style="font-size:16px">${esc(r.name)}</span> &nbsp;` +
    `<span class="help">${esc(r.summary)} (Lean: <code>${r.lean}</code>)</span></div>`;
  const why = paletteProblem(env(), r.id, sel);
  if (why) { el.innerHTML = h + `<p class="err">${esc(why)}</p>`; return; }
  const fs = fields(env(), S.d.lines, r.id, sel, S.ch, S.abbrev);
  h += '<div class="params">' + fs.map((f) => {
    if (f.kind !== 'select') {
      const ph = f.kind === 'fml' ? 'e.g. [](p -> q)' : 'e.g. 1: []~p; 0: q';
      return `<label>${esc(f.label)} <input type="text" data-p="${f.key}" value="${esc(S.ch[f.key] ?? '')}" ` +
        `placeholder="${ph}" autocomplete="off" spellcheck="false"></label>`;
    }
    if (S.ch[f.key] === undefined && f.options.length) S.ch[f.key] = f.options[0][0];
    if (S.ch[f.key] !== undefined && !f.options.some(([v]) => v === S.ch[f.key]))
      S.ch[f.key] = f.options[0]?.[0];
    return `<label>${esc(f.label)} <select data-p="${f.key}"${f.rerender ? ' data-rerender="1"' : ''}>` +
      f.options.map(([v, t]) => `<option value="${esc(v)}" ${S.ch[f.key] === v ? 'selected' : ''}>${esc(t)}</option>`)
        .join('') + '</select></label>';
  }).join('') + '</div><div id="preview"></div>';
  el.innerHTML = h;
  renderPreview();
}

function renderPreview() {
  const el = $('#preview');
  if (!el || !S.rule) return;
  try {
    const { line, regAdd } = compose(env(), S.d.lines, S.rule, S.sel, S.ch);
    el.innerHTML = '<div class="help">The new line:</div>' + lineHtml(line, { ...S.d.registry, ...regAdd }, {
      index: null, selected: false, abbrev: S.abbrev, rule: line.rule, cites: line.cites, errors: [], badCites: [],
    }) + '<div style="margin-top:6px"><button id="addLine">Add line</button></div>';
    S.pending = { line, regAdd };
  } catch (e) {
    S.pending = null;
    el.innerHTML = `<p class="err">${esc((e as Error).message)}</p>`;
  }
}

function renderAll() {
  renderSig(); renderSys(); renderLines(); renderComposer();
}

/* ---------------------------------------------------------------- events */

document.addEventListener('click', (ev) => {
  const t = ev.target as HTMLElement;
  const rel = t.closest<HTMLElement>('[data-rel]');
  if (rel) {
    S.d.signature.rels = S.d.signature.rels.filter((x) => x.name !== rel.dataset.rel);
    recheck(); renderAll(); return;
  }
  const ln = t.closest<HTMLElement>('.ln[data-line]');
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
    S.d.lines.push(S.pending.line);
    resetComposer(); recheck(); renderLines(); renderComposer(); return;
  }
  if (t.id === 'undo') { S.d.lines.pop(); resetComposer(); recheck(); renderLines(); renderComposer(); return; }
  if (t.id === 'clear') {
    const d = emptyDerivation();
    load({ ...d, signature: S.d.signature, system: S.d.system }, null); return;
  }
  if (t.id === 'relAdd') {
    const input = $<HTMLInputElement>('#relName'), v = input.value.trim();
    const bad = badSymbolName(S.d.signature, v);
    $('#relErr').textContent = bad;
    if (!bad) { S.d.signature.rels.push({ name: v, arity: 0 }); input.value = ''; recheck(); renderAll(); }
  }
});

document.addEventListener('change', (ev) => {
  const t = ev.target as HTMLInputElement;
  if (t.dataset.ax) { S.d.system[t.dataset.ax as Axiom] = t.checked; recheck(); renderAll(); return; }
  if (t.name === 'ord') { S.order = t.value as 'lr' | 'rl'; renderComposer(); return; }
  if (t.id === 'abbrev') { S.abbrev = t.checked; renderLines(); renderComposer(); return; }
  if (t.id === 'example') {
    if (t.value !== '') load(buildExample(EXAMPLES[+t.value]), +t.value);
    return;
  }
  if (t.dataset.p && t.tagName === 'SELECT') {
    S.ch[t.dataset.p] = t.value;
    if (t.dataset.rerender) renderDetail(); else renderPreview();
  }
});

document.addEventListener('input', (ev) => {
  const t = ev.target as HTMLInputElement;
  if (t.dataset.p && t.tagName === 'INPUT') { S.ch[t.dataset.p] = t.value; renderPreview(); }
});

document.addEventListener('keydown', (ev) => {
  const t = ev.target as HTMLElement;
  if (ev.key === 'Enter' && t.id === 'relName') $('#relAdd').click();
  if (ev.key === 'Enter' && t.dataset?.p && S.pending) $('#addLine').click();
});

$('#example').innerHTML = '<option value="">(start your own)</option>' +
  EXAMPLES.map((e, k) => `<option value="${k}">${esc(e.name)}</option>`).join('');
load(buildExample(EXAMPLES[0]), 0);
