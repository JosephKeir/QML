/**
 * The page in flat K mode (plan §13.3 step 4): the derivation panel and the composer for the
 * original language (`../flat/`), switched on in the system panel.  Lines read
 * `(variables ; hypotheses) ⊢ φ`, the variables those the context shows (inside a view, the
 * contents `c□`, `o◇`, marks shown or not), tagged with the views the line is inside.
 */
import { checkFDerivation, fDerivedById, FDERIVED, fMacroMembers, runFMacro, type FLineReport } from '../flat/check';
import { mapOf, topVars, type FCtx } from '../flat/ctx';
import { deleteLinesF, toDeleteF } from '../flat/edit';
import { buildFExample, FLAT_EXAMPLES, FLAT_SIG } from '../flat/examples';
import { exportFlatLean } from '../flat/export';
import { emptyFlat, type FDerivation, type FJudgement, type FLine } from '../flat/line';
import { parseCtx, parseFormula, parseTerm, parseType } from '../flat/parse';
import { esc, printFList, printFOpen, printFPath, printFTy, type FPrintOpts } from '../flat/print';
import { applyFRule, FRULES, fRuleById } from '../flat/rules';
import { motiveOf } from '../flat/subst';
import { isNeg, type FTerm, type FWFF } from '../flat/syntax';

export interface FlatState {
  d: FDerivation;
  report: FLineReport[];
  sel: number[];
  rule: string | null;
  ch: Record<string, string>;
  marks: boolean;
  pending: FLine[] | null;
}

export const F: FlatState = {
  d: { ...emptyFlat(FLAT_SIG), signature: { funcs: [...FLAT_SIG.funcs], rels: [...FLAT_SIG.rels] } },
  report: [], sel: [], rule: null, ch: {}, marks: true, pending: null,
};

export const flatReset = () => { F.sel = []; F.rule = null; F.ch = {}; F.pending = null; };
export const flatRecheck = () => { F.report = checkFDerivation(F.d); };
export const flatRuleName = (id: string) => fRuleById(id)?.name ?? fDerivedById(id)?.name ?? id;
export const FLAT_EXAMPLE_LIST = FLAT_EXAMPLES;
export const flatExample = (k: number): FDerivation => buildFExample(FLAT_EXAMPLES[k]);
export const freshFlat = (): FDerivation =>
  ({ ...emptyFlat(FLAT_SIG), signature: { funcs: [...FLAT_SIG.funcs], rels: [...FLAT_SIG.rels] } });

const opts = (html: boolean): FPrintOpts => ({ html, marks: F.marks });
const fmlH = (f: FWFF) => `<span class="fml">${printFOpen(f, opts(true)).text}</span>`;

/* ---------------------------------------------------------------- showing lines */

/** The views a context is inside, left to right: `□`, `◇_x`. */
function scopes(C: FCtx, o: FPrintOpts): string[] {
  return C.filter((e) => e.k !== 'var').map((e) => (e.k === 'box' ? '□'
    : `◇${o.html ? `<sub>${printFPath(e.x, o)}</sub>` : `_${printFPath(e.x, o)}`}`));
}
/** The context's visible variables, `x` or `x:A`. */
function varsShown(C: FCtx, o: FPrintOpts): string[] {
  return mapOf(C).map(({ path, ty }) => printFPath(path, o) +
    (ty.k === 'base' ? '' : o.html ? `<span class="tyann">:${esc(printFTy(ty))}</span>` : `:${printFTy(ty)}`));
}

interface ViewOpts { index: number | null; label?: string; cites: number[]; errors: string[]; badCites: number[];
  extra?: string; inMacro?: 'inner' | 'last' }

export function flatLineHtml(L: FJudgement & { rule: string }, o: ViewOpts): string {
  const preview = o.index === null, h = opts(true);
  const cls = ['ln', 'fln', preview ? 'preview' : '', !preview && F.sel.includes(o.index!) ? 'sel' : '',
    o.errors.length ? 'bad' : '', !o.errors.length && o.badCites.length ? 'weak' : '', o.inMacro ? 'inmacro' : '',
    o.inMacro === 'last' ? 'mlast' : ''].join(' ');
  const dot = '<span class="dot">·</span>';
  const vs = varsShown(L.ctx, h), hs = printFList(L.hyps, h, (x) => `<span class="fml">${x}</span>`);
  const sc = scopes(L.ctx, h);
  const row = `<div class="row foc"><span class="nn"></span><span class="ctx">(${vs.join(', ') || dot} ; ` +
    `${hs.join(', ') || dot})</span><span class="goal">${fmlH(L.concl)}</span></div>`;
  const name = o.label ? `<span class="mname">${esc(o.label)}</span>` : `<span class="nm">${esc(flatRuleName(L.rule))}</span>`;
  const thm = !L.ctx.length && !L.hyps.length ? '<span class="badge">theorem</span>' : '';
  const cites = o.cites.length ? ' ' + o.cites.map((c) => c + 1).join(', ') : '';
  const extra = o.extra ? `<span class="why">${o.extra}</span>` : '';
  const errs = o.errors.map((e) => `<span class="msg">${esc(e)}</span>`).join('');
  const weak = !o.errors.length && o.badCites.length
    ? `<span class="cited">cites line${o.badCites.length > 1 ? 's' : ''} ${o.badCites.map((c) => c + 1).join(', ')}, ` +
      'which has problems</span>' : '';
  return `<div class="${cls}" data-fline="${preview ? '' : o.index}">` +
    `<div class="no">${preview ? '' : `<span>${o.index! + 1}.</span>` +
      `<button class="del" data-fdel="${o.index}" title="delete this line and the lines that depend on it">×</button>`}</div>` +
    `<div class="scope">${sc.length ? `<span title="the views this line is inside">in ${sc.join(' · ')}</span>` : ''}</div>` +
    `<div class="rows">${row}</div>` +
    `<div class="rule">${name}${cites}${thm}${extra}${errs}${weak}</div></div>`;
}

export function flatLineText(L: FLine, index: number, label: string | undefined, cites: number[]): string {
  const t = opts(false);
  const sc = scopes(L.ctx, t), vs = varsShown(L.ctx, t), hs = printFList(L.hyps, t);
  const thm = !L.ctx.length && !L.hyps.length ? ' (theorem)' : '';
  return `${index + 1}. ${label ?? flatRuleName(L.rule)}${cites.length ? ' ' + cites.map((c) => c + 1).join(', ') : ''}` +
    `${thm}${sc.length ? `   [in ${sc.join(' · ')}]` : ''}\n    (${vs.join(', ') || '·'} ; ${hs.join(', ') || '·'})` +
    `  ⊢ ${printFOpen(L.concl, t).text}`;
}

export function renderFlatLines(el: HTMLElement, showSteps: boolean): void {
  const lines = F.d.lines, members = fMacroMembers(lines);
  if (!lines.length) {
    el.innerHTML = '<p class="note" style="padding:8px 4px">No lines yet: choose <b>hyp</b>, <b>⊤I</b> or ' +
      '<b>LEM</b> below.</p>';
    return;
  }
  const rep = (i: number) => F.report[i] ?? { errors: [], badCites: [] };
  el.innerHTML = lines.map((L, i) => {
    if (!showSteps && members.has(i)) return '';
    const base = { index: i, cites: L.cites, errors: rep(i).errors, badCites: rep(i).badCites };
    const m = L.macro;
    if (m) {
      const name = flatRuleName(m.rule), span = m.start < i ? `lines ${m.start + 1}–${i + 1}` : `line ${i + 1}`;
      if (showSteps) return flatLineHtml(L, { ...base, inMacro: 'last', extra: `end of ${esc(name)} (${span})` });
      const group = Array.from({ length: i - m.start + 1 }, (_, t) => m.start + t);
      const errors = group.flatMap((g) => rep(g).errors.map((e) => (g === i ? e : `step ${g + 1}: ${e}`)));
      const badCites = m.cites.filter((c) => rep(c).errors.length || rep(c).badCites.length);
      return flatLineHtml(L, { ...base, label: name, cites: m.cites, errors, badCites,
        extra: `${i - m.start + 1} primitive line${i > m.start ? 's' : ''} (${span})` });
    }
    return flatLineHtml(L, { ...base, inMacro: members.has(i) ? 'inner' : undefined });
  }).join('');
}

/** The derivation as text, as shown (derived rules folded or not). */
export function flatDerivationText(showSteps: boolean): string {
  const lines = F.d.lines, members = fMacroMembers(lines), fold = !showSteps;
  const shown = lines.map((L, i) => (L.macro && fold ? { i, label: flatRuleName(L.macro.rule), cites: L.macro.cites }
    : { i, label: undefined, cites: L.cites })).filter((o) => !(fold && members.has(o.i)));
  const num = new Map(shown.map((o, k) => [o.i, k]));
  const renumber = shown.every((o) => o.cites.every((c) => num.has(c)));
  return shown.map((o) => flatLineText(lines[o.i], renumber ? num.get(o.i)! : o.i, o.label,
    renumber ? o.cites.map((c) => num.get(c)!) : o.cites)).join('\n\n') + '\n';
}

/* ---------------------------------------------------------------- the composer */

type Field =
  | { key: string; label: string; kind: 'fml' | 'term' | 'name' | 'ty' | 'ctx' }
  | { key: string; label: string; kind: 'select'; options: [string, string][]; rerender?: boolean };

const PREMISES = (id: string): number => fRuleById(id)?.premises ?? fDerivedById(id)?.premises ?? 0;

/** Why the cited lines cannot take the rule, before any parameter ('' if they can). */
export function flatPaletteProblem(id: string, sel: FLine[]): string {
  const n = PREMISES(id);
  if (sel.length !== n) return n === 0 ? 'starts a line: cite nothing' : `cites ${n} line${n > 1 ? 's' : ''}`;
  const [a, b] = sel, last = (L: FLine) => L.ctx[L.ctx.length - 1];
  switch (id) {
    case 'andE1': case 'andE2': return a.concl.k === 'and' ? '' : 'needs ⊢ φ ∧ ψ';
    case 'orE': return a.concl.k === 'or' ? '' : 'the first line needs ⊢ φ ∨ ψ';
    case 'impE': return a.concl.k === 'imp' ? '' : 'the first line needs ⊢ φ → ψ';
    case 'botE': case 'raa': return a.concl.k === 'bot' ? '' : 'needs ⊢ ⊥';
    case 'allE': return a.concl.k === 'all' ? '' : 'needs ⊢ ∀x φ';
    case 'exE': return a.concl.k !== 'ex' ? 'the first line needs ⊢ ∃x φ'
      : last(b)?.k !== 'var' ? 'the second line’s context needs to end with a variable' : '';
    case 'eqE': return a.concl.k === 'eq' ? '' : 'the first line needs ⊢ s = t';
    case 'allI': return last(a)?.k === 'var' ? '' : 'the context needs to end with a variable';
    case 'pairE': return last(a)?.k === 'var' && a.ctx[a.ctx.length - 2]?.k === 'var' ? ''
      : 'the context needs to end with two variables';
    case 'kBox': return last(a)?.k === 'box' ? '' : 'the line needs to be inside □ (its context ends with □)';
    case 'kDia': return last(a)?.k === 'dia' ? '' : 'the line needs to be inside ◇_x (its context ends with ◇_x)';
    case 'diaBot': return a.concl.k === 'dia' && a.concl.b.k === 'bot' ? '' : 'needs ⊢ ◇_x ⊥';
    default: return '';
  }
}

const show = (f: FWFF) => printFOpen(f, opts(false)).text;
const START = ['hyp', 'topI', 'lem', 'eqI'];

function fieldsFor(ch: Record<string, string>, id: string, sel: FLine[]): Field[] {
  const L = sel[0];
  const ctx: Field = { key: 'ctxAdd', label: 'then add', kind: 'ctx' };
  switch (id) {
    case 'hyp': return [ctx, { key: 'fml', label: 'φ', kind: 'fml' }];
    case 'topI': return [ctx];
    case 'lem': return [ctx, { key: 'fml', label: 'φ', kind: 'fml' }];
    case 'eqI': return [ctx, { key: 'term', label: 'term t (of type ι)', kind: 'term' }];
    case 'W': return [{ key: 'fml', label: 'hypothesis', kind: 'fml' }];
    case 'Wv': return [{ key: 'x', label: 'variable', kind: 'name' }, { key: 'ty', label: 'type', kind: 'ty' }];
    case 'orI1': return [{ key: 'fml', label: 'ψ (the right disjunct)', kind: 'fml' }];
    case 'orI2': return [{ key: 'fml', label: 'φ (the left disjunct)', kind: 'fml' }];
    case 'botE': return [{ key: 'fml', label: 'formula', kind: 'fml' }];
    case 'impI': case 'raa': {
      const hs = L.hyps.map((h, k): [string, FWFF] => [`h${k}`, h])
        .filter(([, h]) => id === 'impI' || isNeg(h)).map(([k, h]): [string, string] =>
          [k, id === 'impI' ? show(h) : show((h as { a: FWFF }).a)]);
      const fs: Field[] = [{ key: 'dis', label: id === 'impI' ? 'discharge φ' : 'conclude φ (discharging ¬φ)',
        kind: 'select', rerender: true, options: [...hs, ['typed', 'a formula typed here']] }];
      if ((ch.dis ?? hs[0]?.[0] ?? 'typed') === 'typed') fs.push({ key: 'fml', label: 'φ', kind: 'fml' });
      return fs;
    }
    case 'allE': return [{ key: 'term', label: 'term t', kind: 'term' }];
    case 'exI': return [{ key: 'fml', label: 'target ∃x φ', kind: 'fml' }, { key: 'term', label: 'term t', kind: 'term' }];
    case 'eqE': return [{ key: 'fml', label: 'target φ(t)', kind: 'fml' }];
    case 'pairE': return [{ key: 'x', label: 'the pair’s name z', kind: 'name' }];
    case 'kDia': {
      const hs = L.hyps.map((h, k): [string, string] => [`h${k}`, show(h)]);
      const fs: Field[] = [{ key: 'main', label: 'ψ, for ◇_x ψ', kind: 'select', rerender: true,
        options: [...hs, ['top', '⊤'], ['typed', 'a formula typed here']] }];
      if ((ch.main ?? hs[0]?.[0] ?? 'top') === 'typed') fs.push({ key: 'fml', label: 'ψ', kind: 'fml' });
      return fs;
    }
    default: return [];
  }
}

/** The start context: a line's, or empty, then the entries typed. */
function startCtx(d: FDerivation, ch: Record<string, string>): FCtx {
  const from = ch.ctxFrom ?? 'none';
  const base = from === 'none' ? [] : d.lines[+from.slice(1)]?.ctx ?? [];
  return parseCtx(ch.ctxAdd ?? '', d.signature, base);
}

function resolve(d: FDerivation, ch: Record<string, string>, id: string, sel: FLine[]): Record<string, unknown> {
  const sig = d.signature, L = sel[0];
  const need = (k: string, what: string) => {
    const v = (ch[k] ?? '').trim();
    if (!v) throw new Error(`type ${what}`);
    return v;
  };
  if (START.includes(id)) {
    const ctx = startCtx(d, ch);
    if (id === 'topI') return { ctx };
    if (id === 'eqI') return { ctx, t: parseTerm(need('term', 'a term'), sig, ctx) };
    return { ctx, f: parseFormula(need('fml', 'a formula'), sig, ctx) };
  }
  const fml = () => parseFormula(need('fml', 'a formula'), sig, L.ctx);
  switch (id) {
    case 'W': case 'orI1': case 'orI2': case 'botE': return { f: fml() };
    case 'Wv': return { x: need('x', 'a name'), ty: parseType(need('ty', 'a type')) };
    case 'impI': case 'raa': {
      const hs = L.hyps.map((h, k): [number, FWFF] => [k, h]).filter(([, h]) => id === 'impI' || isNeg(h));
      const dis = ch.dis ?? (hs.length ? `h${hs[0][0]}` : 'typed');
      if (dis === 'typed') return { f: fml() };
      const h = L.hyps[+dis.slice(1)];
      return { f: id === 'impI' ? h : (h as { a: FWFF }).a };
    }
    case 'allE': return { t: parseTerm(need('term', 'a term'), sig, L.ctx) };
    case 'exI': return { f: fml(), t: parseTerm(need('term', 'a term'), sig, L.ctx) };
    case 'eqE': {
      const q = L.concl as { a: FTerm; b: FTerm };
      const m = motiveOf(sel[1].concl, fml(), q.a, q.b);
      if (!m) throw new Error('the target is not the second line with some s replaced by t');
      return { motive: m };
    }
    case 'pairE': return { z: need('x', 'a name') };
    case 'kDia': {
      const main = ch.main ?? (L.hyps.length ? 'h0' : 'top');
      return { main: main === 'top' ? { k: 'top' } : main === 'typed' ? fml() : L.hyps[+main.slice(1)] };
    }
    default: return {};
  }
}

/** The new lines (one, or a derived rule's expansion), the lines cited (0-based) in click order
 *  and the composer's fields as typed (throws if they do not make a line). */
export function composeFlat(d: FDerivation, id: string, selIdx: number[], ch: Record<string, string>): FLine[] {
  const sel = selIdx.map((i) => d.lines[i]), why = flatPaletteProblem(id, sel);
  if (why) throw new Error(why);
  const params = resolve(d, ch, id, sel);
  if (fDerivedById(id)) return runFMacro(d.signature, d.lines, id, selIdx, params);
  const j = applyFRule(d.signature, sel, id, params);
  return [{ ...j, rule: id, cites: [...selIdx], params }];
}

export function renderFlatComposer(el: HTMLElement, order: 'lr' | 'rl'): void {
  const sel = F.sel.map((i) => F.d.lines[i]);
  let h = '<h3>New line</h3>';
  h += `<div class="help">Order: <label><input type="radio" name="ord" value="lr" ${order === 'lr' ? 'checked' : ''}>` +
    ' cite lines, then pick a rule</label> &nbsp; <label><input type="radio" name="ord" value="rl" ' +
    `${order === 'rl' ? 'checked' : ''}> pick a rule, then cite lines</label></div>`;
  h += `<div class="help" style="margin-top:4px">${sel.length
    ? 'Citing ' + F.sel.map((i) => `line ${i + 1}`).join(', ') + ' &nbsp;<button data-fact="clearsel">clear</button>'
    : 'Click lines above to cite them.'}</div>`;
  const button = (id: string, name: string, summary: string) => {
    const why = flatPaletteProblem(id, sel);
    return `<button data-frule="${id}" class="${F.rule === id ? 'on' : ''}" ${order === 'lr' && why ? 'disabled' : ''} ` +
      `title="${esc(summary + (why ? ' — ' + why : ''))}">${esc(name)}</button>`;
  };
  const groups: [string, string[]][] = [
    ...(['Start', 'Connectives', 'Modal', 'Quantifiers'] as const).map((g): [string, string[]] =>
      [g, FRULES.filter((r) => r.group === g).map((r) => button(r.id, r.name, r.summary))]),
    ['Derived', FDERIVED.map((r) => button(r.id, r.name, `${r.summary} (Expands to: ${r.expands}.)`))],
  ];
  h += '<div class="palette">' + groups.map(([g, bs]) =>
    `<div class="grp"><span class="gname">${g}</span><div class="btns">${bs.join('')}</div></div>`).join('') + '</div>';
  h += '<div class="detail" id="fdetail"></div>';
  h += '<p class="help">Typing: <code>-&gt;</code> <code>&amp;</code> <code>|</code> <code>~</code> <code>T</code> (⊤) ' +
    '<code>F</code> (⊥) <code>[]φ</code> (□φ) <code>&lt;&gt;_x φ</code> (◇<sub>x</sub> φ, x a possible object) ' +
    '<code>[]_x φ</code> (□<sub>x</sub> φ := ¬◇<sub>x</sub>¬φ); <code>P(x, f(c))</code>, <code>s = t</code>, ' +
    '<code>all x φ</code>, <code>ex y:[]base, φ</code> (binding tightly, like ~; with a comma or a dot the scope ' +
    'runs as far right as it can). Types: <code>base</code> (ι), <code>1</code>, <code>A * B</code>, ' +
    '<code>[]A</code>, <code>&lt;&gt;A</code>. Paths: <code>p.1</code>, <code>p.2</code>, and the content marks ' +
    '<code>c_[]</code> (c<sub>□</sub>: c\'s content inside □, c : □A) and <code>o_&lt;&gt;</code> ' +
    '(o<sub>◇</sub>: o\'s content inside ◇<sub>o</sub>); leave the marks out and they are read off the ' +
    'operators around: <code>[]P(c)</code> is □P(c<sub>□</sub>). Terms: <code>&lt;s, t&gt;</code>, ' +
    '<code>()</code>, <code>[]t</code> (built inside □), <code>&lt;&gt;_o t</code> (built inside ◇<sub>o</sub>). ' +
    'A context: entries left to right, <code>u: []base, [], v: base, &lt;&gt;_w</code>: declare u, go inside □, ' +
    'declare v, go inside ◇<sub>w</sub>.</p>';
  el.innerHTML = h;
  renderFlatDetail();
}

const $ = (q: string) => document.querySelector(q) as HTMLElement | null;

export function renderFlatDetail(): void {
  const el = $('#fdetail');
  if (!el) return;
  const id = F.rule;
  const prim = id ? fRuleById(id) : undefined, der = id ? fDerivedById(id) : undefined;
  if (!id || (!prim && !der)) { el.innerHTML = '<span class="help">Pick a rule.</span>'; return; }
  const sel = F.sel.map((i) => F.d.lines[i]);
  const about = prim ? `${esc(prim.summary)} (Lean: <code>V12.Proof.${prim.lean}</code>)`
    : `${esc(der!.summary)} (Expands to: ${esc(der!.expands)}.)`;
  let h = `<div><span class="math" style="font-size:16px">${esc(flatRuleName(id))}</span> &nbsp;` +
    `<span class="help">${about} <a href="#" data-explain="flat-${id}">more</a></span></div>`;
  const why = flatPaletteProblem(id, sel);
  if (why) { el.innerHTML = h + `<p class="err">${esc(why)}</p>`; return; }
  const opt = (v: string, t: string, cur?: string) =>
    `<option value="${esc(v)}" ${cur === v ? 'selected' : ''}>${esc(t)}</option>`;
  h += '<div class="params">' + fieldsFor(F.ch, id, sel).map((f) => {
    if (f.kind === 'select') {
      if (!f.options.some(([v]) => v === F.ch[f.key])) {
        if (f.options.length) F.ch[f.key] = f.options[0][0];
        else delete F.ch[f.key];
      }
      return `<label>${esc(f.label)} <select data-fp="${f.key}"${f.rerender ? ' data-rerender="1"' : ''}>` +
        f.options.map(([v, t]) => opt(v, t, F.ch[f.key])).join('') + '</select></label>';
    }
    if (f.kind === 'ctx') {
      return `<label>context: start from <select data-fp="ctxFrom">${opt('none', 'the empty context', F.ch.ctxFrom ?? 'none')}` +
        F.d.lines.map((_, i) => opt(`L${i}`, `the context of line ${i + 1}`, F.ch.ctxFrom)).join('') + '</select></label>' +
        `<label>${esc(f.label)} <input type="text" data-fp="ctxAdd" value="${esc(F.ch.ctxAdd ?? '')}" ` +
        'placeholder="e.g. u: []base, [], v: base, <>_w" autocomplete="off" spellcheck="false"></label>';
    }
    const ph = { fml: id === 'exI' ? 'e.g. ex x P(x)' : 'e.g. [](p -> q)', name: 'e.g. z', term: 'e.g. f(c), []c, <a, b>',
      ty: 'e.g. []base, <>base' }[f.kind];
    return `<label>${esc(f.label)} <input type="text" data-fp="${f.key}" value="${esc(F.ch[f.key] ?? '')}" ` +
      `placeholder="${ph}" autocomplete="off" spellcheck="false"></label>`;
  }).join('') + '</div>';
  if (id === 'allI' || id === 'exE' || id === 'pairE') {
    const vs = topVars((id === 'exE' ? sel[1] : sel[0]).ctx);
    if (vs.length) h += `<p class="help">The eigenvariable${id === 'pairE' ? 's' : ''}: ` +
      `${(id === 'pairE' ? vs.slice(0, 2).reverse() : vs.slice(0, 1)).map((v) => `<span class="fv">${esc(v.x)}</span>`).join(', ')}` +
      ' (the last declared).</p>';
  }
  el.innerHTML = h + '<div id="fpreview"></div>';
  renderFlatPreview();
}

export function renderFlatPreview(): void {
  const el = $('#fpreview');
  if (!el || !F.rule) return;
  try {
    const lines = composeFlat(F.d, F.rule, F.sel, F.ch), n = F.d.lines.length, last = lines[lines.length - 1];
    const view = (L: FLine, k: number) => flatLineHtml(L, { index: null, cites: L.cites, errors: [], badCites: [],
      extra: `will be line ${n + k + 1}` });
    el.innerHTML = `<div class="help">The new line${lines.length > 1 ? 's' : ''}:</div>` +
      (last.macro ? flatLineHtml(last, { index: null, label: flatRuleName(last.macro.rule), cites: last.macro.cites,
        errors: [], badCites: [], extra: `${lines.length} primitive line${lines.length > 1 ? 's' : ''}` })
        : lines.map(view).join('')) +
      `<div style="margin-top:6px"><button id="faddLine">Add line${lines.length > 1 ? 's' : ''}</button></div>`;
    F.pending = lines;
  } catch (e) {
    F.pending = null;
    el.innerHTML = `<p class="err">${esc((e as Error).message)}</p>`;
  }
}

/* ---------------------------------------------------------------- events */

export interface FlatHost { refresh(): void; changed(): void; order: () => 'lr' | 'rl' }

/** A click in flat mode: true if handled. */
export function flatClick(t: HTMLElement, host: FlatHost): boolean {
  const del = t.closest<HTMLElement>('[data-fdel]');
  if (del) {
    const gone = toDeleteF(F.d.lines, +del.dataset.fdel!), list = gone.map((g) => g + 1).join(', ');
    if (confirm(gone.length > 1 ? `Delete lines ${list}? (They depend on line ${+del.dataset.fdel! + 1}.)`
      : `Delete line ${list}?`)) {
      F.d = deleteLinesF(F.d, gone);
      flatReset(); host.changed(); host.refresh();
    }
    return true;
  }
  const ln = t.closest<HTMLElement>('.ln[data-fline]');
  if (ln && !window.getSelection()?.isCollapsed) return true;
  if (ln && ln.dataset.fline !== '') {
    const i = +ln.dataset.fline!;
    F.sel = F.sel.includes(i) ? F.sel.filter((x) => x !== i) : [...F.sel, i];
    F.ch = {};
    if (host.order() === 'lr' && F.rule && flatPaletteProblem(F.rule, F.sel.map((k) => F.d.lines[k]))) F.rule = null;
    host.refresh();
    return true;
  }
  const rb = t.closest<HTMLElement>('[data-frule]');
  if (rb) { F.rule = rb.dataset.frule === F.rule ? null : rb.dataset.frule!; F.ch = {}; host.refresh(); return true; }
  if (t.dataset.fact === 'clearsel') { F.sel = []; F.ch = {}; host.refresh(); return true; }
  if (t.id === 'faddLine' && F.pending) {
    F.d.lines.push(...F.pending);
    flatReset(); host.changed(); host.refresh();
    return true;
  }
  return false;
}

/** A change or input in the composer's fields: true if handled. */
export function flatField(t: HTMLInputElement | HTMLSelectElement): boolean {
  if (!t.dataset.fp) return false;
  F.ch[t.dataset.fp] = t.value;
  if (t.dataset.rerender) renderFlatDetail(); else renderFlatPreview();
  return true;
}

/** The last line as Lean (V12's calculus). */
export const flatLean = (): string => exportFlatLean(F.d, { name: 'Derivation' });
