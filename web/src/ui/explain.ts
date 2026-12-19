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
    conditions: 'T ⊆ T′ and H ⊆ H′: more nodes, more variables, more openings, more hypotheses.',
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
    conditions: 'c is a leaf of the tree, a child of m; the focus x is not c; no hypothesis, variable or ' +
      'opening sits at c, and no hypothesis or opening mentions it.',
    why: 'Nothing is assumed about the new successor c, so φ holds at every successor of m.' },
  nuE: { schema: '(T, H) ⊢_x ν_m φ ⟹ (T, H) ⊢_x φ[▢0 := l]',
    conditions: 'l is a node of T with an arrow m → l. Which arrows there are depends on the system ' +
      '(the arrows below).' },
  gotoI: { schema: '(T, H) ⊢_t φ ⟹ (T, H) ⊢_s @t φ', conditions: 's → t is an arrow of T.' },
  gotoE: { schema: '(T, H) ⊢_x @t φ ⟹ (T, H) ⊢_t φ', conditions: 'x → t is an arrow of T.' },
  D: { schema: '(T + c, H) ⊢_x φ ⟹ (T, H) ⊢_x φ',
    conditions: 'Needs D. c is a leaf, not the focus, no variable or opening sits at it, and neither the ' +
      'hypotheses, the openings nor φ mention it.',
    why: 'In D every node has a successor, so assuming one costs nothing.' },
  opnI: { schema: '(T + y, H) ⊢_x φ ⟹ (T + y, H) ⊢_x ◇⁰_y φ',
    conditions: 'y, a possible content o⦃t⦄, is opened in the context (T + y).',
    why: 'Opened, y is a value where it lives: assumed present. ◇⁰_y φ says so, and that φ holds of it.' },
  opnE: { schema: '(T, H) ⊢_x ◇⁰_y φ,  (T + y, H ∪ {φ@x}) ⊢_x χ ⟹ (T, H) ⊢_x χ',
    conditions: 'The second line is the first\'s context with y opened and φ assumed at the focus; χ must ' +
      'make sense without y opened (it may still mention y in a ◇⁰).',
    why: 'Like ∃E: y\'s presence is taken as an assumption (the opening) and discharged.' },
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
  allI: { schema: '(T + y:A, H) ⊢_x φ[y] ⟹ (T, H) ⊢_x ∀x₁:A φ',
    conditions: 'y is a variable declared at the focus x, of any type A; no hypothesis mentions it. It leaves ' +
      'the context.',
    why: 'Nothing is assumed about y, so φ holds of every object at x. Lean: the premise has a new entry at ' +
      'the focus (Ctx.addEntry).' },
  allE: { schema: '(T, H) ⊢_x ∀x₁:A φ,  T ⊢_x t : A ⟹ (T, H) ⊢_x φ[t]',
    conditions: 'The term t is typed, checked at the focus x, or comes from a cited term line with the same ' +
      'tree, variables and focus; it is of the type A the ∀ ranges over. Each occurrence\'s steps are read ' +
      'through t: with t = □c, x₁_{l} becomes c read at l.' },
  exI: { schema: '(T, H) ⊢_x φ[t],  T ⊢_x t : A ⟹ (T, H) ⊢_x ∃x₁:A φ',
    conditions: 'You give the target ∃x₁ φ: which occurrences of t become x₁ is your choice. The term t is ' +
      'typed or comes from a term line, as for ∀E.' },
  exE: { schema: '(T, H) ⊢_x ∃x₁:A φ,  (T + y:A, H ∪ {φ[y]@x}) ⊢_x χ ⟹ (T, H) ⊢_x χ',
    conditions: 'y is a new variable at the focus x, of the type A; χ does not mention it.',
    why: 'Domains may be empty: ∃ is the only way, besides a term, to get an object.' },
  eqI: { schema: '⟹ (T, H) ⊢_x t = t,  or  T ⊢_x t : ι ⟹ (T, ∅) ⊢_x t = t',
    conditions: 'As a start line, the term is typed and must be formed at the focus: its variables declared ' +
      'there in T. Cited on a term line, the line keeps the term line\'s view.' },
  eqE: { schema: '(T, H) ⊢_x s = t,  (T, H) ⊢_x φ[s] ⟹ (T, H) ⊢_x φ[t]',
    conditions: 'Only occurrences read at the focus are rewritten, not those inside @ to another node.',
    why: 's = t says that s and t, evaluated at the focus\'s world, agree; it says nothing of their values ' +
      'elsewhere, which is a claim about the corresponding necessary objects (□c, stage 3). = is at ι.' },
  eqhRefl: { schema: '⟹ (T, H) ⊢_x t ≡ t,  or  T ⊢_x t : A ⟹ (T, ∅) ⊢_x t ≡ t',
    conditions: 'At any type A. As for =I: typed at the focus, or from a term line.',
    why: '≡ is the logic\'s equality at every type, defined by the type (Lean WFF.eqH): = at ι, ⊤ at 𝟙, ' +
      '∧ at A × B, the values ≡ at every successor at ν.B, and at ◇A: wherever either is present, both are, ' +
      'with ≡ contents. Its laws are derived in Lean.' },
  eqhSymm: { schema: '(T, H) ⊢_x s ≡ t ⟹ (T, H) ⊢_x t ≡ s' },
  eqhTrans: { schema: '(T, H) ⊢_x s ≡ t,  (T, H) ⊢_x t ≡ r ⟹ (T, H) ⊢_x s ≡ r' },
  eqhE: { schema: '(T, H) ⊢_x s ≡ t,  (T, H) ⊢_x φ[s] ⟹ (T, H) ⊢_x φ[t]',
    conditions: 'φ is over a variable at the focus (Lean leibniz: φ over Γ.bind T): only occurrences read ' +
      'at the focus are rewritten, each through its steps (y_▢0 becomes z_▢0).',
    why: 'Leibniz\'s law at every type: ≡ is the strongest relation the language can express.' },
  law: { schema: '⟹ (T, H) ⊢_x the row\'s instance at x (and t, or s)',
    conditions: 'The row is on in the system panel, with its axiom. Its pair: K any arrow x → t; T the loop ' +
      'at x; B arrows both ways between x and t; 4 an arrow x → t; 5 (onto) an arrow x → s; D none (the ' +
      'row holds at some successor, under ¬ν¬).',
    why: 'Strong surjective X: every object at the far end is one of the objects the axiom\'s map reads ' +
      'there (at K: comprehension for necessary objects, naming for possible ones). D\'s injective rows ' +
      'are axioms too.' },
  lawInj: { schema: '(T, H) ⊢_x the row\'s premise at t ⟹ (T, H) ⊢_x x ≡ y',
    conditions: 'The row is on, with its axiom. K, T, B: x and y\'s values (or contents, both present) at t ' +
      'are ≡; 4: at every successor of t (an arrow x → t); 5: at every successor of t (an arrow t → x).',
    why: 'Strong injective X: objects that agree where the axiom\'s map reads them are ≡ (at K, for ' +
      'necessary objects: necessity of distinctness).' },
  var: { schema: '⟹ T ⊢_x v : A,  v an address living at x',
    conditions: 'A variable, or an address from one (y_1, p.2), is a term only where it lives: y at its own ' +
      'node, y_1 at node 1. Of any type (Lean writes it out in full: η-expansion).' },
  fn: { schema: 'T ⊢_x t₁ : ι, …, T ⊢_x tₙ : ι ⟹ T ⊢_x f(t₁, …, tₙ) : ι',
    conditions: 'One term line per argument, all with the same tree, variables and focus. A constant ' +
      '(n = 0) starts in any view.' },
  unit: { schema: '⟹ T ⊢_x () : 𝟙' },
  pair: { schema: 'T ⊢_x s : A,  T ⊢_x t : B ⟹ T ⊢_x ⟨s, t⟩ : A × B',
    conditions: 'Both term lines in one view, at one focus.' },
  atT: { schema: 'T ⊢_t u : A ⟹ T ⊢_s @t u : @t A',
    conditions: 's → t is an arrow of T.', why: '@t A has the objects of A at t, seen from s.' },
  nuT: { schema: 'T + c* ⊢_x u : B ⟹ T ⊢_x ν. u : ν.B[c := ▢0]',
    conditions: 'c* is a frozen leaf, a child of the focus x: the term\'s own branch (added frozen by W). No ' +
      'variable sits at c or has a type mentioning it.',
    why: 'A necessary object: a value at every successor. A frozen branch is moved into but not out of ' +
      '(no B or 5 arrows back), so the value does not depend on where the successor leads. □c is ν. @▢0 c: ' +
      'make c at c*, then atm, then nutm.' },
  diaT: { schema: 'T + c* + x⦃c⦄ ⊢_c u : A ⟹ T ⊢_s ◇_x u : ◇A[c := ▢0]',
    conditions: 'c* is a frozen leaf, a child of s, and the only content opened at c is x⦃c⦄, x : ◇X held at ' +
      's; no variable sits at c, and nothing else mentions it.',
    why: 'A possible object built on x: present where x is, its content u (it redescribes x\'s contents, ' +
      'never makes a new one). ◇_o o⦃▢0⦄ is o itself, written out in full.' },
  Wt: { schema: 'T ⊢_x t : A ⟹ T′ ⊢_x t : A',
    conditions: 'T ⊆ T′: more nodes, more variables, more openings. New nodes may be frozen; a frozen one ' +
      'may be thawed. A term line has no hypotheses.' },
  diaXI: { schema: '(T + x⦃l⦄, H) ⊢_l φ ⟹ (T + x⦃l⦄, H) ⊢_s ◇_x φ',
    conditions: 's → l is an arrow of T, x is held at s, and x⦃l⦄ is opened.',
    why: '◇_x φ := ◇◇⁰_{x⦃▢0⦄} φ: a successor where x is present, with φ of it (Lean WFF.diaX).' },
  diaXE: { schema: '(T, H) ⊢_s ◇_x φ,  (T + c + x⦃c⦄, H ∪ {φ@c}) ⊢_c ψ ⟹ (T, H) ⊢_s ◇_x ψ',
    conditions: 'c is a new leaf, a child of s, with x⦃c⦄ opened. As ◇E, with x\'s content carried along.' },
  diaXEs: { schema: '(T, H) ⊢_s ◇_x φ,  (T + c + x⦃c⦄, H ∪ {φ@c}) ⊢_z χ ⟹ (T, H) ⊢_z χ',
    conditions: 'c is a new leaf, a child of s, with x⦃c⦄ opened; χ does not mention c, and z is not c ' +
      '(⊥ may be at c). As ◇E*, with x\'s content carried along.' },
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
    '<span class="fv">green</span>, and the contents opened there, <span class="opn">highlighted</span>; then the ' +
    'hypotheses; the focus row carries <span class="math">⊢</span> ' +
    'and the conclusion. On the right, the rule and the lines it cites.</p>' +
    '<p>A <i>term line</i> <span class="math">⊢ t : A</span> says that the term t, of type A, is formed at ' +
    'the focus. A variable is visible only at its own node. Quantifiers bind ' +
    '<span class="bv">x<sub>1</sub></span>, <span class="bv">x<sub>2</sub></span>, … (in magenta), numbered ' +
    'by how deeply they are nested; so <code>x</code> is not a variable name, and a value at a node, ' +
    '<span class="math">y<sub>1</sub></span>, never reads as a bound variable.</p>' +
    '<p><b>Types</b> (typed <code>base</code>, <code>1</code>, <code>A * B</code>, <code>[]A</code>, ' +
    '<code>@1 A</code>, <code>nu. A</code>): <span class="math">ι</span> the objects at a world, ' +
    '<span class="math">𝟙</span>, <span class="math">A × B</span>, <span class="math">@t A</span> an object of A ' +
    'at t, <span class="math">ν.B</span> a value of B at every successor, and <span class="math">□A</span> := ' +
    '<span class="math">ν.@▢0 A</span>, a <i>necessary object</i>. An object is used where its value lives: ' +
    'for y : □ι at node 0, <span class="math">y<sub>1</sub></span> (typed <code>y_1</code>, in full ' +
    '<code>y[1]@1</code>) is its value at node 1, a term there. Terms: <code>()</code>, <code>&lt;s, t&gt;</code>, ' +
    '<code>@1 u</code>, <code>nu. u</code>, and <code>[]c</code> for □c, the necessary object c<sub>□</sub> ' +
    '(c read at each successor).</p>' +
    '<p><b>Possible objects</b> (typed <code>&lt;&gt;A</code>): an object o : <span class="math">◇A</span> held ' +
    'at a node has, at each successor t, a <i>possible content</i> <span class="math">o⦃t⦄</span> (typed ' +
    '<code>o{t}</code>), of type A there. A content is a value only where it is <i>opened</i>, which ' +
    'assumes it present: by the context (a node\'s <i>opened</i> field), or by ' +
    '<span class="math">◇⁰<sub>o⦃t⦄</sub> φ</span> (typed <code>&lt;&gt;0_{o{t}} φ</code>): o\'s content ' +
    'at t is present, and φ holds with it. <span class="math">◇<sub>o</sub> φ</span> := ' +
    '<span class="math">◇◇⁰<sub>o⦃▢0⦄</sub> φ</span>, some successor where o is present, and ' +
    '<span class="math">□<sub>o</sub> φ</span> := <span class="math">¬◇<sub>o</sub>¬φ</span>. The term ' +
    '<span class="math">◇<sub>o</sub> u</span> (typed <code>&lt;&gt;_o u</code>) is a possible object present ' +
    'where o is, with content u: <span class="math">◇<sub>o</sub> o⦃▢0⦄</span> is o itself.</p>' +
    '<p><b>≡</b> (typed <code>s == t</code>) is equality at every type, defined by the type: ' +
    '<span class="math">=</span> at ι, ⊤ at 𝟙, ∧ at a product, at ν.B the values ≡ at every successor, ' +
    'at @t A the objects ≡ at t, and at ◇A: wherever either is present, both are, with ≡ contents. It is ' +
    'notation: a formula is shown <span class="math">s ≡ t</span> when it is exactly that unfolding, of ' +
    'two addresses (so <span class="math">□(y<sub>▢0</sub> = z<sub>▢0</sub>)</span> is ' +
    '<span class="math">y ≡ z</span>; with abbreviations off, the unfolding). Its rules: ≡refl, ≡symm, ' +
    '≡trans and ≡E (Leibniz). <b>The strong laws</b> are the rows of the system panel; tick one, and ' +
    'rule <b>law</b> gives its instances (strong surjective X: every object at the far end is one the ' +
    'axiom\'s map reads, e.g. comprehension at K), <b>law (inj)</b> the strong injective ones (objects ' +
    'that agree where the map reads them are ≡).</p>' +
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
    'T with a variable y declared at the focus; <span class="math">T + o⦃t⦄</span>: T with the possible ' +
    'content o⦃t⦄ opened. <span class="math">T ⊢_x t : A</span>: a term line.</p>';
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
