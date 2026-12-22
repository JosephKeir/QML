/**
 * The rule explanations in flat K mode (the drawer, as `explain.ts` on the main page).  Schemas
 * write `Γ; Δ ⊢ φ` for a line with context Γ (entries left to right) and hypotheses Δ.
 */
import { esc } from '../flat/print';
import { FDERIVED } from '../flat/check';
import { FRULES } from '../flat/rules';

interface Entry { schema: string; conditions?: string; why?: string }

const E: Record<string, Entry> = {
  hyp: { schema: '⟹ Γ; φ ⊢ φ', conditions: 'φ is well formed in Γ.' },
  topI: { schema: '⟹ Γ; ⊢ ⊤' },
  lem: { schema: '⟹ Γ; ⊢ φ ∨ ¬φ', why: 'The logic is classical.' },
  W: { schema: 'Γ; Δ ⊢ φ ⟹ Γ; Δ, ψ ⊢ φ',
    why: 'Rules with several premises take the hypotheses of all of them; W adds one a rule needs.' },
  Wv: { schema: 'Γ; Δ ⊢ φ ⟹ Γ, u:A; Δ ⊢ φ', conditions: 'u is not in Γ.',
    why: 'Lines meet in a rule only with the same context; a variable can be added at the end.' },
  andI: { schema: 'Γ; Δ ⊢ φ,  Γ; Δ′ ⊢ ψ ⟹ Γ; Δ, Δ′ ⊢ φ ∧ ψ' },
  andE1: { schema: 'Γ; Δ ⊢ φ ∧ ψ ⟹ Γ; Δ ⊢ φ' },
  andE2: { schema: 'Γ; Δ ⊢ φ ∧ ψ ⟹ Γ; Δ ⊢ ψ' },
  orI1: { schema: 'Γ; Δ ⊢ φ ⟹ Γ; Δ ⊢ φ ∨ ψ' },
  orI2: { schema: 'Γ; Δ ⊢ ψ ⟹ Γ; Δ ⊢ φ ∨ ψ' },
  orE: { schema: 'Γ; Δ ⊢ φ ∨ ψ,  Γ; Δ′, φ ⊢ χ,  Γ; Δ″, ψ ⊢ χ ⟹ Γ; Δ, Δ′, Δ″ ⊢ χ' },
  impI: { schema: 'Γ; Δ, φ ⊢ ψ ⟹ Γ; Δ ⊢ φ → ψ', conditions: 'If φ is not a hypothesis, nothing is discharged.' },
  impE: { schema: 'Γ; Δ ⊢ φ → ψ,  Γ; Δ′ ⊢ φ ⟹ Γ; Δ, Δ′ ⊢ ψ' },
  botE: { schema: 'Γ; Δ ⊢ ⊥ ⟹ Γ; Δ ⊢ φ' },
  allI: { schema: 'Γ, u:A; Δ ⊢ φ(u) ⟹ Γ; Δ ⊢ ∀x:A φ(x)',
    conditions: 'u is the context’s last entry and in no hypothesis.' },
  allE: { schema: 'Γ; Δ ⊢ ∀x:A φ(x) ⟹ Γ; Δ ⊢ φ(t)',
    conditions: 't is a term of type A in Γ: a variable, a pair, □s (s built inside □), ◇_o s (s built ' +
      'inside ◇_o). Substituting reads the paths through x into t: x.1 into a pair, x□ into □s, x◇ into ◇_o s ' +
      '(and ◇_x becomes ◇_o).' },
  exI: { schema: 'Γ; Δ ⊢ φ(t) ⟹ Γ; Δ ⊢ ∃x:A φ(x)', conditions: 't is a term of type A in Γ.' },
  exE: { schema: 'Γ; Δ ⊢ ∃x:A φ(x),  Γ, u:A; Δ′, φ(u) ⊢ χ ⟹ Γ; Δ, Δ′ ⊢ χ',
    conditions: 'u is the second line’s last entry, in neither χ nor Δ′.' },
  eqI: { schema: '⟹ Γ; ⊢ t = t', conditions: 't has type ι.' },
  eqE: { schema: 'Γ; Δ ⊢ s = t,  Γ; Δ′ ⊢ φ(s) ⟹ Γ; Δ, Δ′ ⊢ φ(t)',
    conditions: 'Type the target φ(t): the occurrences of s that become t are read off it.' },
  pairE: { schema: 'Γ, u₁:A, u₂:B; Δ ⊢ φ ⟹ Γ, z:A × B; Δ[z.1/u₁, z.2/u₂] ⊢ φ[z.1/u₁, z.2/u₂]',
    conditions: 'u₁, u₂ are the context’s last two entries; z is new.',
    why: 'Objects of a product type are pairs: a fact about any two objects is one about any pair.' },
  kBox: { schema: 'Γ, □; Δ ⊢ φ ⟹ Γ; □Δ ⊢ □φ',
    conditions: 'The premise is inside □: its context is Γ’s □ view, the contents c□ : A of the necessary ' +
      'objects c : □A of Γ.',
    why: 'K, as a rule: what follows from Δ at every successor, follows from □Δ.' },
  kDia: { schema: 'Γ, ◇_x; ψ, Δ ⊢ φ ⟹ Γ; ◇_x ψ, □_x Δ₂, □Δ₁ ⊢ ◇_x φ',
    conditions: 'The premise is inside ◇_x: Γ’s □ view and x’s content x◇. Δ₁ are the hypotheses that do ' +
      'not mention x◇ (they become □χ), Δ₂ the others (□_x χ). ψ is chosen: a hypothesis, or ⊤.',
    why: 'K for a possible object: at a successor where x is, ψ and Δ give φ; so ◇_x ψ, with Δ wherever x is, ' +
      'gives ◇_x φ.' },
  diaBot: { schema: 'Γ; Δ ⊢ ◇_x ⊥ ⟹ Γ; Δ ⊢ ⊥' },
  raa: { schema: 'Γ; Δ, ¬φ ⊢ ⊥ ⟹ Γ; Δ ⊢ φ' },
};

/** `◇_x`, `□_x` with subscripts. */
const sub = (t: string) => esc(t).replace(/([◇□])_(\w)/g, '$1<sub>$2</sub>');

const entry = (id: string, name: string, lean: string, summary: string) => {
  const e = E[id] ?? { schema: '' };
  return `<div class="ex-rule" id="explain-flat-${id}"><h4><span class="math">${esc(name)}</span>` +
    `<span class="lean">${esc(lean)}</span></h4>` +
    `<div class="schema math">${sub(e.schema)}</div><p>${sub(summary)}</p>` +
    (e.conditions ? `<p><b>Conditions.</b> ${sub(e.conditions)}</p>` : '') +
    (e.why ? `<p class="why2">${sub(e.why)}</p>` : '') + '</div>';
};

export function flatExplainHtml(): string {
  let h = '<h3>Flat K</h3>' +
    '<p>The original language: <span class="math">□φ</span> and <span class="math">◇<sub>x</sub> φ</span> ' +
    'primitive, with <span class="math">□<sub>x</sub> φ</span> := <span class="math">¬◇<sub>x</sub>¬φ</span>; no ' +
    'tree, nodes or @. A context is a list of typed variables, read left to right; it can also enter views, ' +
    '<span class="math">□</span> and <span class="math">◇<sub>x</sub></span>, as a premise of K□ or K◇ does. ' +
    'Weak K only. Proofs export to Lean in V12’s calculus (<code>QML_v12_Proof</code>, sound and complete ' +
    'for K).</p>' +
    '<p><b>Objects.</b> Types <span class="math">ι</span>, <span class="math">𝟙</span>, ' +
    '<span class="math">A × B</span>, <span class="math">□A</span> (necessary objects), ' +
    '<span class="math">◇A</span> (possible objects). Inside <span class="math">□</span> a necessary object ' +
    'c : □A is seen by its content <span class="math">c<sub>□</sub></span> : A; inside ' +
    '<span class="math">◇<sub>o</sub></span> the possible object o : ◇A is seen by its content ' +
    '<span class="math">o<sub>◇</sub></span> : A (and the necessary objects by theirs). Nothing else of the ' +
    'outside is visible there. The marks can be hidden (“show content marks”): they are read off the ' +
    'operators around a variable, which is how they may be typed, too.</p>' +
    '<p><b>Reading a line.</b> <span class="math">(variables ; hypotheses) ⊢ φ</span>: the variables the ' +
    'context shows, with their types unless ι, then the hypotheses. A line inside views is tagged with ' +
    'them, <span class="math">in □ · ◇<sub>u</sub></span>. A line with an empty context and no hypotheses ' +
    'is a theorem.</p>';
  for (const g of ['Start', 'Connectives', 'Quantifiers', 'Modal']) {
    h += `<h3>${g}</h3>`;
    for (const r of FRULES.filter((x) => x.group === g)) h += entry(r.id, r.name, `V12.Proof.${r.lean}`, r.summary);
  }
  h += '<h3>Derived rules</h3>';
  for (const r of FDERIVED) h += entry(r.id, r.name, `expands to: ${r.expands}`, r.summary);
  return h;
}
