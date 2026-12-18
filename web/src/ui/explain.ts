/**
 * The rule explanations, shown in a side panel (plan §6).  Schemas use (T, H) ⊢_x φ for a line with
 * tree T, hypotheses H (each at a node of T) and focus x; H ∪ {φ@x} adds the hypothesis φ at x.
 */
import { AXIOM_INFO } from '../core/system';
import { esc } from '../notation/print';
import { RULES } from '../rules';
import { DERIVED } from '../rules/derived';

interface Entry { schema: string; conditions?: string; why?: string }

const E: Record<string, Entry> = {
  hyp: { schema: '⟹ (T, H ∪ {φ@x}) ⊢_x φ',
    conditions: 'T is any tree of the derivation and H any hypotheses at its nodes: a line can start as ' +
      'large as the lines it will meet.' },
  topI: { schema: '⟹ (T, H) ⊢_x ⊤' },
  lem: { schema: '⟹ (T, H) ⊢_x φ ∨ ¬φ', why: 'The logic is classical.' },
  W: { schema: '(T, H) ⊢_x φ ⟹ (T′, H′) ⊢_x φ',
    conditions: 'T ⊆ T′ and H ⊆ H′: more nodes, more variables, more hypotheses.',
    why: 'Rules with several premises need them in one context; W, or a larger start, gets them there.' },
  andI: { schema: '(T, H) ⊢_x φ,  (T, H) ⊢_x ψ ⟹ (T, H) ⊢_x φ ∧ ψ' },
  andE1: { schema: '(T, H) ⊢_x φ ∧ ψ ⟹ (T, H) ⊢_x φ' },
  andE2: { schema: '(T, H) ⊢_x φ ∧ ψ ⟹ (T, H) ⊢_x ψ' },
  orI1: { schema: '(T, H) ⊢_x φ ⟹ (T, H) ⊢_x φ ∨ ψ' },
  orI2: { schema: '(T, H) ⊢_x ψ ⟹ (T, H) ⊢_x φ ∨ ψ' },
  orE: { schema: '(T, H) ⊢_x φ ∨ ψ,  (T, H ∪ {φ@x}) ⊢_x χ,  (T, H ∪ {ψ@x}) ⊢_x χ ⟹ (T, H) ⊢_x χ' },
  impI: { schema: '(T, H ∪ {φ@x}) ⊢_x ψ ⟹ (T, H) ⊢_x φ → ψ',
    conditions: 'Only a hypothesis at the focus is discharged; if φ is not there, nothing is.' },
  impE: { schema: '(T, H) ⊢_x φ → ψ,  (T, H) ⊢_x φ ⟹ (T, H) ⊢_x ψ' },
  botE: { schema: '(T, H) ⊢_x ⊥ ⟹ (T, H) ⊢_y φ,  for any node y of T',
    why: '⊥ is global: a contradiction anywhere in the tree sequent makes the whole of it impossible.' },
  nuI: { schema: '(T + c, H) ⊢_x φ ⟹ (T, H) ⊢_x ν_m φ[c := ▢0]',
    conditions: 'c is a leaf of the tree, a child of m; the focus x is not c; no hypothesis or variable ' +
      'sits at c, and no hypothesis mentions it.',
    why: 'Nothing is assumed about the new successor c, so φ holds at every successor of m.' },
  nuE: { schema: '(T, H) ⊢_x ν_m φ ⟹ (T, H) ⊢_x φ[▢0 := l]',
    conditions: 'l is a node of T with an arrow m → l. Which arrows there are depends on the system ' +
      '(the arrows below).' },
  gotoI: { schema: '(T, H) ⊢_t φ ⟹ (T, H) ⊢_s @t φ', conditions: 's → t is an arrow of T.' },
  gotoE: { schema: '(T, H) ⊢_x @t φ ⟹ (T, H) ⊢_t φ', conditions: 'x → t is an arrow of T.' },
  D: { schema: '(T + c, H) ⊢_x φ ⟹ (T, H) ⊢_x φ',
    conditions: 'Needs D. c is a leaf, not the focus, no variable sits at it, and neither the hypotheses ' +
      'nor φ mention it.',
    why: 'In D every node has a successor, so assuming one costs nothing.' },
  boxI: { schema: '(T + c, H) ⊢_c φ ⟹ (T, H) ⊢_m □φ', conditions: 'c is a leaf, a child of m; as for νI.' },
  boxE: { schema: '(T, H) ⊢_x □φ ⟹ (T, H) ⊢_l φ', conditions: 'x → l is an arrow of T.' },
  diaI: { schema: '(T, H) ⊢_l φ ⟹ (T, H) ⊢_s ◇φ', conditions: 's → l is an arrow of T.' },
  diaE: { schema: '(T, H) ⊢_x ◇φ,  (T + c, H ∪ {φ@c}) ⊢_c ψ ⟹ (T, H) ⊢_x ◇ψ',
    conditions: 'c is a new leaf, a child of x. φ and ψ are read at the successor: occurrences of c ' +
      'become the bound branch.',
    why: 'It takes apart the ◇ of ◇φ, so it counts as an elimination; the conclusion stays possible, as ' +
      'in Pfenning and Davies\' ◇E (Garson: ◇Out). It is ◇\'s monotonicity, □(φ → ψ) → (◇φ → ◇ψ).' },
  diaEs: { schema: '(T, H) ⊢_x ◇φ,  (T + c, H ∪ {φ@c}) ⊢_z χ ⟹ (T, H) ⊢_z χ',
    conditions: 'c is a new leaf, a child of x; χ does not mention c, and z is not c (except that ⊥, ' +
      'being global, may be at c).',
    why: 'Simpson\'s labelled ◇E, like ∃E: whatever follows from some successor where φ holds, without ' +
      'depending on which successor, follows from ◇φ. Since ◇ is ¬□¬ here, its expansion uses RAA.' },
  allI: { schema: '(T + y, H) ⊢_x φ[y] ⟹ (T, H) ⊢_x ∀x₁ φ',
    conditions: 'y is a variable declared at the focus x; no hypothesis mentions it. It leaves the context.',
    why: 'Nothing is assumed about y, so φ holds of every object at x. Lean: the premise has a new entry at ' +
      'the focus (Ctx.addEntry).' },
  allE: { schema: '(T, H) ⊢_x ∀x₁ φ,  T ⊢_x t : base ⟹ (T, H) ⊢_x φ[t]',
    conditions: 'The term t is typed, checked at the focus x, or comes from a cited term line with the same ' +
      'tree, variables and focus.' },
  exI: { schema: '(T, H) ⊢_x φ[t],  T ⊢_x t : base ⟹ (T, H) ⊢_x ∃x₁ φ',
    conditions: 'You give the target ∃x₁ φ: which occurrences of t become x₁ is your choice. The term t is ' +
      'typed or comes from a term line, as for ∀E.' },
  exE: { schema: '(T, H) ⊢_x ∃x₁ φ,  (T + y, H ∪ {φ[y]@x}) ⊢_x χ ⟹ (T, H) ⊢_x χ',
    conditions: 'y is a new variable at the focus x; χ does not mention it.',
    why: 'Domains may be empty: ∃ is the only way, besides a term, to get an object.' },
  eqI: { schema: '⟹ (T, H) ⊢_x t = t,  or  T ⊢_x t : base ⟹ (T, ∅) ⊢_x t = t',
    conditions: 'As a start line, the term is typed and must be formed at the focus: its variables declared ' +
      'there in T. Cited on a term line, the line keeps the term line\'s view.' },
  eqE: { schema: '(T, H) ⊢_x s = t,  (T, H) ⊢_x φ[s] ⟹ (T, H) ⊢_x φ[t]',
    conditions: 'Only occurrences read at the focus are rewritten, not those inside @ to another node.',
    why: 's = t says that s and t, evaluated at the focus\'s world, agree; it says nothing of their values ' +
      'elsewhere, which is a claim about the corresponding necessary objects (stage 3).' },
  var: { schema: '⟹ T ⊢_x y : base,  y declared at x in T',
    conditions: 'A variable is a term only at its own node.' },
  fn: { schema: 'T ⊢_x t₁ : base, …, T ⊢_x tₙ : base ⟹ T ⊢_x f(t₁, …, tₙ) : base',
    conditions: 'One term line per argument, all with the same tree, variables and focus. A constant ' +
      '(n = 0) starts in any view.' },
  Wt: { schema: 'T ⊢_x t : A ⟹ T′ ⊢_x t : A',
    conditions: 'T ⊆ T′: more nodes, more variables. A term line has no hypotheses.' },
  negI: { schema: '(T, H ∪ {φ@y}) ⊢ ⊥ ⟹ (T, H) ⊢_y ¬φ' },
  raa: { schema: '(T, H ∪ {¬φ@y}) ⊢ ⊥ ⟹ (T, H) ⊢_y φ' },
};

/** `⊢_x` and `ν_m` with subscripts. */
const sub = (t: string) => esc(t).replace(/([⊢ν])_(\w)/g, '$1<sub>$2</sub>');

const entry = (id: string, name: string, lean: string, summary: string) => {
  const e = E[id] ?? { schema: '' };
  return `<div class="ex-rule" id="explain-${id}"><h4><span class="math">${esc(name)}</span>` +
    `<span class="lean">${esc(lean)}</span></h4>` +
    `<div class="schema math">${sub(e.schema)}</div><p>${sub(summary)}</p>` +
    (e.conditions ? `<p><b>Conditions.</b> ${esc(e.conditions)}</p>` : '') +
    (e.why ? `<p class="why2">${esc(e.why)}</p>` : '') + '</div>';
};

export function explainHtml(): string {
  const groups = ['Start', 'Connectives', 'Modal', 'Quantifiers', 'Terms'];
  let h = '<h3>Reading a line</h3>' +
    '<p>Each line is a <i>tree sequent</i>. On the left is its tree: node 0 at the bottom, the focus ' +
    'filled, and in orange the arrow the rule moved along. In the middle, one row per node, ' +
    '<span class="math">(variables ; hypotheses)</span>: the variables declared there, in ' +
    '<span class="fv">green</span>, then the hypotheses; the focus row carries <span class="math">⊢</span> ' +
    'and the conclusion. On the right, the rule and the lines it cites.</p>' +
    '<p>A <i>term line</i> <span class="math">⊢ t : base</span> says that the term t is formed at the focus: ' +
    'its variables are declared there. A variable is visible only at its own node. Quantifiers bind ' +
    '<span class="bv">x<sub>1</sub></span>, <span class="bv">x<sub>2</sub></span>, … (in magenta), numbered ' +
    'by how deeply they are nested.</p>' +
    '<p>A line with only the root and no hypotheses is a theorem. <b>Export to Lean</b> takes the last ' +
    'line: a theorem becomes <code>theorem_</code> at the root; any other line becomes <code>result</code>, ' +
    'a Lean <code>Proof</code> in the line\'s own context, its hypotheses at the nodes of its tree.</p>' +
    '<h3>Starting a line</h3><p>A line that starts (hyp, ⊤I, LEM, =I typed, var, fn) has its context built ' +
    'in four steps: (1) start from the root alone, or from another line\'s context (lines meet in a rule ' +
    'only with the same context); (2) add nodes one at a time, each a new child of a node already there, ' +
    'or a node other lines use; (3) choose the focus; (4) choose a node, in the menu or by clicking the ' +
    'picture, and type its variables (<code>x, y</code>) and hypotheses (<code>[]~p; q</code>). W grows a ' +
    'line\'s context the same way.</p>' +
    '<h3>The formulas</h3><p><span class="math">ν<sub>m</sub> φ</span>: φ at every successor of node m; ' +
    'inside φ the successor is the bound branch <span class="math"><span class="bi">0</span></span> (more ' +
    'νs inside count up). <span class="math">@t φ</span>: φ at node t, one arrow from the focus. ' +
    '<span class="math">□φ</span> is <span class="math">ν<sub>f</sub> @<span class="bi">0</span> φ</span> with f the ' +
    'focus, and <span class="math">◇φ</span> is <span class="math">¬□¬φ</span>.</p>' +
    '<h3>Arrows</h3><p>The tree\'s edges point upwards. The system adds arrows:</p><ul>' +
    AXIOM_INFO.map((a) => `<li><b>${a.name}</b>: ${esc(a.weak)}</li>`).join('') + '</ul>' +
    '<p>The arrows are closed under the chosen axioms (so with T, B and 4 every pair of nodes is ' +
    'linked). Lean: <code>Tree.Arrow</code>.</p>' +
    '<h3>Schemas</h3><p><span class="math">(T, H) ⊢_x φ</span>: tree T, hypotheses H (each at a node), ' +
    'focus x. <span class="math">T + c</span>: T with a leaf c added; <span class="math">T + y</span>: ' +
    'T with a variable y declared at the focus. <span class="math">T ⊢_x t : base</span>: a term line.</p>';
  for (const g of groups) {
    const rs = RULES.filter((x) => x.group === g);
    if (!rs.length) continue;
    h += `<h3>${g}</h3>`;
    for (const r of rs) h += entry(r.id, r.name, r.lean, r.summary);
  }
  h += '<h3>Derived rules</h3><p>Each is a macro: it adds the primitive lines shown under ' +
    '“expands to”, which can be shown or hidden (“show the steps of derived rules”).</p>';
  for (const r of DERIVED) h += entry(r.id, r.name, `expands to: ${r.expands}`, r.summary);
  return h;
}
