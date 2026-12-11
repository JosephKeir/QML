# V14 design note: presence as proof, and Leibniz across dependent types

*(Proposal, revised 2026-12-11.  Agreed with the user: a term's presence evidence is a proof, bottoming out in the
two structural kinds; the stronger `Model.Full` that comes with it.  The first revision's base term former `opnv`
is withdrawn (§6).  This revision: `opm` may open extra contents, and substitution writes them into formulas as
`◇⁰` (§4.2), checked on paper in §8.  If it fails, the fallback is a witness design (§9).  Nothing is built.)*

## 1. The problem

V14's types mention objects in exactly one place: `◇⁰_y B`, where `y = v.dia t` is a possible object's content.
It is there so that binders can be hoisted through `◇⁰`, as `ν.B` and `@t A` let them through `ν` and `goto` (the
ν route binds every object at the root, spec §6 check 2).  So a type depends on every variable whose type contains
`◇` (`◇A`, `ν.◇A`, `@t ◇A`, products of these), and two `≡` variables give types that are equal in every model: a
type depends only on a content's presence and value, never on which possible object carries it (`semTy` at
`◇⁰_y B` is `opn ((η.get y).isSome) …`).

**The counterexample.** For `x₁ ≡ x₂ : ◇A`, let `Tᵢ := ν.◇⁰_{xᵢ.dia ▢0} 𝟙`.  Then

    x₁ ≡ x₂,  ∀z:T₁. ⊥  ⊢  ∀z:T₂. ⊥

is valid (the two types denote the same carrier), but not derivable today.  Using `∀z:T₁` needs a term of `T₁`,
and none can be built: inside `nutm`'s frozen branch `c`, the content `x₁.dia c` is neither opened (nothing is
opened at a term's own branch) nor held (the only held object there is `z₂.app c`, evidence for `x₂.dia c`), and
a term cannot use the formula `x₁ ≡ x₂`.  So V13's derived Leibniz, ported, would be incomplete for quantifiers
whose domains depend on the slot.

V13 never met this: it had no `◇⁰` type, so its quantifier domains did not change under substitution (its
`SubstRel.bind` sends the new slot to the same entry on both sides, at the same type).

**Rejected (user, 2026-12-11):** Leibniz as a rule at every type (`eq_elim` at `≡`), primitive `=` at every type
with extensionality, and the incomplete port.

## 2. Decisions

1. **A term's evidence of presence is a proof.**  Terms carry no evidence; the rule that uses a term proves what
   the term needs (§3.1).  Every such proof bottoms out where presence proofs always do, in `opn_intro`'s side
   condition `Tree.Present y`: `y` opened, or an object of `◇⁰_y B` held.  `Tree.Present` stays, but only there.
2. **The stronger `Model.Full`** (§3.3): every term has a value wherever what it needs holds.  A new existence
   principle, a mild comprehension, accepted.
3. **Leibniz stays derived** (§5), by V13's induction, its quantifier case instantiating at a transported term
   (§4).  No new proof rule.

## 3. Terms that need presence

### 3.1 `Term.need`

`opm` loses its evidence argument and gains a list of extra openings (§4.2): `opm y Y u : ◇⁰_y B`, with `u` at
`V.openW y`, then each content of `Y` opened, and `B` formed at `V.openW y` alone (the type never mentions `Y`).
Ordinary terms have `Y = []`.  Each term `t` at a context `Γ` has a formula `t.need : WFF σ Γ`, read through the
term as `eqH` reads it (terms at a frozen branch enter the formula's thawed branch by `Term.wkTo`):

| term | `need` |
|---|---|
| `var v`, `unit` | `⊤` |
| `func f s₁ … sₙ` | `need s₁ ∧ … ∧ need sₙ` |
| `pair s t` | `need s ∧ need t` |
| `nutm t` | `ν. need t` (at the new branch, the focus staying) |
| `atm t u` | `goto t (need u)` |
| `opm y Y u` | `◇⁰_y ◇⁰_{Y} (need u)` (`◇⁰_{Y}`: one `◇⁰` per content of `Y`) |
| `diatm x u` | `□(◇⁰_{x.dia ▢0} ⊤ → ◇⁰_{x.dia ▢0} (need u))`: the body only where `x`'s content is present |

The rules that take a term take a proof of its need, at the same context and hypotheses: `all_elim t`,
`ex_intro t`.  `eq_intro` and `eq_elim` are at base type, where terms (`var`, `func`) need nothing.

**Why not proofs inside terms.**  `Proof`'s constructors compute with terms (`φ.inst t`), so a `Term` holding a
`Proof` cannot be one Lean mutual inductive with it.  Recording the obligation as a formula keeps terms pure
syntax and puts every proof in `Proof`.

**Trivial needs are discharged by one helper.**  Where today's structural evidence exists, the need has a proof
by `opn_intro` (`.inl` opened or `.inr` held) and the connective rules.  `Proof.eta_need`: the η-expansion of an
address has a provable need (its `opm`s are held by the address's own components).

### 3.2 Where presence proofs come from

Anything the calculus proves: an opened content or a held `◇⁰` object (the ground cases); hypotheses and axioms
(`ν. ◇⁰_{x.dia ▢0} ⊤`, "`x`'s content is present at every successor"); `∀`-instances; case splits (`lem`,
`or_elim`); modal reasoning (`nu_elim`, `goto`); and `≡` facts at `◇A`, which say two contents are present at the
same successors (the case Leibniz uses).

### 3.3 The stronger `Full`

    Model.Full M := ∀ Γ T (t : Term σ Γ.toView T) η, η.Fits Γ.tree → sat η t.need → (Term.interp η t).isSome

(today: every term has a value, structural evidence guaranteeing the presences).  So carriers contain every
term-definable family and possible object wherever the presences it needs hold.  New validities follow, e.g.

    ν. ◇⁰_{x.dia ▢0} ⊤  ⊢  ∃z : ν.◇⁰_{x.dia ▢0} 𝟙. ⊤

derivable by `ex_intro (nutm (opm (x.dia c) [] unit))` with the hypothesis as its need; today it is not valid (a
Henkin carrier may be empty, no term forcing a member).  Standard models (every family, every possible object) are
still `Full`.

### 3.4 Partial terms, not maybe-objects

What the witness design had, and the user objects to, is **maybe-objects in domains**: variables ranging over
contents that may be absent (`x : ?A`), their presence asserted separately.  Here domains are unchanged: every
variable denotes, `∀`/`∃` range over objects, no type gains an "absent" inhabitant.  What is new is that a
**compound term can fail to have a value**, as a description can, and its use is guarded by its need.

* For terms with no extra openings, a term fails only where **its type is empty**: `opm y [] u` fails where `y` is
  absent, exactly where `◇⁰_y B` is empty; `nutm` fails where some successor's type is empty, so the family type
  is.  This is the "Σ over a proposition" reading.
* Extra openings (§4.2) break that: `opm y₁ [y₂] u` fails where `y₂` is absent, though `◇⁰_{y₁} B` may not be
  empty there.  They arise only from transport, where `y₁` and `y₂` are present together *given the equation*: the
  term's value depends on the equation, not only on its type.  Every transport term must be like that (it reads
  `z₂`'s body, which exists only where `y₂` is), so this is the irreducible cost of transport.
* **Formulas never contain a term that can fail**: formulas contain base terms only (`var`, `func`), and the extra
  openings appear in them as explicit `◇⁰` (§4.2).  So no formula is in a free logic.

## 4. Transport

### 4.1 The transported term

Two types have **the same shape** (`Ty.Same T₁ T₂`) if they differ only in the contents their `◇⁰`s name.  For an
address `w : T₂` and `T₁` of the same shape, `Term.tr T₁ T₂ w : Term T₁` is η-expansion with `T₁`'s addresses,
by recursion on the shape:

* base: `var w`; `𝟙`: `unit`; `×`: `pair (tr (w.fst)) (tr (w.snd))`;
* `ν`: `nutm (tr (w.app c))`; `@t`: `atm t (tr (w.at t))`;
* `◇`: `diatm w (tr (w.dia c))` (`diatm` may hold an object of another content type, so `w` itself is held);
* ⭐`◇⁰`: `T₁ = ◇⁰_{y₁} B₁`, `T₂ = ◇⁰_{y₂} B₂`: `opm y₁ [y₂] (tr B₁ B₂ (w.opn))`, or `opm y₁ [] …` when
  `y₁ = y₂`.  With `y₂` opened in the body, `w.opn : B₂` is an address there (`Tree.Ref` at `.opn` asks
  `Opened y₂`).

In the counterexample: `tr T₁ T₂ z₂ = nutm (opm (x₁.dia c) [x₂.dia c] unit)`, with need
`ν. ◇⁰_{x₁.dia ▢0} ◇⁰_{x₂.dia ▢0} ⊤`, proved from `z₂` (held: `ν. ◇⁰_{x₂.dia ▢0} ⊤`) and `x₁ ≡ x₂` (at each
successor where one content is present, both are: `eqH` at `◇A`).

### 4.2 Extra openings, written into formulas by substitution

A term with extra openings, substituted into a formula, has base components that need contents the formula has not
opened: in `φ.inst t₁`, `φ` reads `slot.opn` under its own `◇⁰_y`, which becomes `◇⁰_{y₁}`, while `t₁`'s body
needs `y₂` as well.  So:

* **Entries carry pending openings.**  `SubE.tm` and `SubE.body` gain a list of contents still to open;
  `projTm`'s `.opn` step into `opm y Y u` adds `Y` (mapped along the entry's map, as `heldTm` maps `x`).  An
  ordinary term's entries have none.
* **`Fits` relative to the openings**: a term entry fits at `L` if its view moves into `L` with its pending
  openings opened (`Tree.Moves … (L.openWs Y)`); `Y = []` is today's `Fits`.
* ⭐**Substitution wraps atoms**: `WFF.subst` at `atom r` (and `s = t`) collects the pending openings of the
  entries its addresses reach, and gives `◇⁰_{Y} (atom (r.subst …))`, the atom substituted at the opened context.
  Every other case is as now.  Base terms occur only in atoms and `=`, so nothing else meets a pending opening.
* **The substitution lemma under the entries' values**: an entry with a value has its pending openings present
  wherever its base components are read (a family's at every successor, as `nuVal` needs every value), so each
  wrapper holds where the substitution lemma reads it.  `sat_subst` gains the premise that the entries have
  values, which the rules supply through the need (`Full`).

This is why `opm` with extra openings, rejected in the first revision, now works: the body no longer has to land
where only `y₁` is opened, because the substitution opens `y₂` at the atom.

### 4.3 `≡` with extra openings, and between types of the same shape

* `eqH` at `◇⁰`: for `opm y Y u` and `opm y Y' v`, `◇⁰_y ◇⁰_{Y} ◇⁰_{Y'} (u ≡ v)`.  False where a pending opening
  is absent, as `=` is false where a side has no value.  Ordinary terms: as now.
* The Leibniz induction relates each variable's two images by a fact, and the images can have different types
  (`T[θ₁]`, `T[θ₂]`).  `eqH₂ T₁ T₂ t s` (for `Ty.Same T₁ T₂`) is a definition, recursive on the shape as `eqH`
  is: base `=`, `𝟙` `⊤`, `×` `∧`, `ν` and `@t` and `◇` as `eqH`; at `◇⁰`,
  `◇⁰_{y₁} ◇⁰_{Y} ◇⁰_{y₂} ◇⁰_{Y'} (eqH₂ u v)` (all opened, as `eqH` at `◇A` opens both).  When `T₁ = T₂` it
  says what `eqH` says.
* Lemmas: `tr T₁ T₂ w` is `eqH₂`-related to `η w`; its need is provable from the facts relating each `y₁` to its
  `y₂` (§8).

## 5. Leibniz, derived

As V13's `LeibAt` (`QML_v13_Leibniz`), two substitutions `θ₁ θ₂` into one context, related by facts in `E`:

* **Facts at addresses** (`addrFact`): along `fst`/`snd` (`∧`-elimination), `app l` (`nu_elim` along
  `Arrow q l`), `at t` (`goto_elim`), `opn` (all opened, from the `◇⁰` fact), `dia u` (from the `◇A` fact read at
  `u`).  Facts are `eqH₂`, at a context on the target's tree at the address's position (no `reroute`).
* **Atoms and `=`**: the two sides are `◇⁰_{Y₁} P(a₁)` and `◇⁰_{Y₂} P(a₂)`.  From the first: open `Y₁`
  (`opn_elim`); each content of `Y₂` is present by the facts (it is paired with one the formula or `Y₁` has
  opened); open `Y₂`; congruence at base type (`termEq`, `relCong`); close `Y₂` again (`opn_intro` at `Opened`).
* **Connectives**; `ν` (the facts read in the larger tree, the body up its own branch: V13's `box_up`); `goto`
  (same tree, focus moved); `◇⁰_y` with `y = v.dia u` and different images (V13's `optxDia'`: open both, record
  the contents' fact).
* ⭐**Quantifiers:** for `∀z:T. φ`, `all_intro` a fresh `z₂ : T[θ₂]`, prove the need of `t₁ := tr T[θ₁] T[θ₂] z₂`
  from the facts, `all_elim t₁`, and continue with `z ↦ t₁` / `z ↦ z₂` related by the `eqH₂` fact of §4.3.
  `∃` symmetrically.
* `Proof.leibniz`: from `s ≡ t` and `φ[s]`, `φ[t]` (no need premise: `≡` implies both needs, §8 item 8).  Then
  `eqH_symm`, `eqH_trans` as in V13.

## 6. Withdrawn: `opnv`

The first revision's `opnv y u : Var` (`u`'s value where `y` is present) puts a term that can fail into formulas:
`P(opnv y₂ u)` is false where `y₂` is absent, a negative free logic for base terms.  It is semantically the same as
§4.2's `◇⁰_{y₂} P(u)`; the difference is where it shows.  With `opnv`, `Var` has terms that fail though `Var` is
never empty, and formulas carry them; with §4.2, formulas stay total and the presence is an explicit `◇⁰`.  Neither
puts maybe-objects in domains (§3.4).

Also considered and rejected: `w.opn` an address wherever `w` is held (the substitution breaks: a formula could
use `slot.opn` unopened, and an `opm` instance's body cannot be placed there); opening `y₂` in the proof before
instantiating (works at ground level, not inside `ν`/`◇` types, whose branches the proof never reaches).

## 7. What changes in the prototype

* `Terms`: `opm y Y u` (no evidence, extra openings).  `Term.need` (new, after `WFF`, by recursion on the type as
  `eqH`).  `Eta`: `opm y []`; `Proof.eta_need`.
* `SubstBase`/`SubstFits`/`Subst`: pending openings on `tm`/`body` entries, `Fits` relative to them, atoms wrapped.
  Gone: `SubE.Fits.present`, `Subst.Ok.present`, `Subst.On.present`, `Env.Fits.present`.
* `Sem*`: `Term.interp` at `opm` checks `Y`'s presence too; `sat_subst` under the entries' values.
* `Proof`: `all_elim`, `ex_intro` take a need proof.  `Model.Full` as §3.3; soundness: a need gives a value.
* `EqH`: `eqH` at `opm` with extra openings.  New: `Ty.Same`, `Term.tr`, `eqH₂`, then the Leibniz files (§5).

## 8. Paper check (2026-12-11)

1. **The counterexample** (§4.1): `φ(s) := ∀z:ν.◇⁰_{s.dia ▢0} 𝟙. ⊥`.  `all_intro` a fresh `z₂`; `tr`'s need is
   proved from `z₂` and `x₁ ≡ x₂`; `all_elim t₁` on `φ(x₁)` gives `⊥`.  **Passes.**
2. **A base body under `ν`**: `Tᵢ := ν.◇⁰_{xᵢ.dia ▢0} Var`, `φ(s) := ∀z:T[s]. ν. goto ▢0 ◇⁰_{s.dia ▢0}
   P(z.app ▢0 .opn)`.  `t₁ := nutm (opm (x₁.dia c) [x₂.dia c] (var (z₂.app c .opn)))`; `x₂.dia c` is opened at
   the term's frozen branch (as `diaBody` opens `contC x` there), so the body is typed.  `φ₁[t₁]` reads
   `ν. goto ▢0 ◇⁰_{x₁.dia ▢0} ◇⁰_{x₂.dia ▢0} P(z₂.app ▢0 .opn)`: at the formula's branch `n`, the entry of
   `z.app n .opn` is `t₁`'s body with `c ↦ n` (`projTm`'s `updW`), its pending opening `x₂.dia n`.  Against
   `φ₂[z₂] = ∀z. ν. goto ▢0 ◇⁰_{x₂.dia ▢0} P(z.app ▢0 .opn)` at `z₂`: the atom case (§5) opens `x₂.dia n`, present
   by the `◇A` fact where `x₁.dia n` is; the two atoms are then the same atom (`t₁`'s leaf is `z₂`'s own address),
   so congruence is trivial; and the `◇⁰_{x₁}` / `◇⁰_{x₂}` formulas are V13's `optxDia'` case.  **Passes.**
3. **Nested `◇⁰`** (`s : ◇◇A'`, `T = ◇⁰_{s.dia u} ◇⁰_{(s.dia u).dia u'} C`): `tr = opm y₁ [y₂] (opm (y₁.dia u')
   [y₂.dia u'] (var (z₂.opn.opn)))`.  `y₂.dia u'` is a content in the body's view (`y₂` opened there, so
   `Ref y₂` at `◇A'`), and `z₂.opn.opn` is typed with it opened.  Need `◇⁰_{y₁} ◇⁰_{y₂} ◇⁰_{y₁.dia u'}
   ◇⁰_{y₂.dia u'} ⊤`: `y₂`'s presence from `z₂`, `y₁`'s from the `◇A` fact at `u`; the contents' contents from
   that fact's content fact (`≡` at `◇A'`).  The pending openings do not stack across levels: each `opm` carries
   its own.  **Passes.**
4. **Inside `◇`** (`T = ◇(◇⁰_{s.dia ▢0} C)`): `tr = diatm z₂ (opm (x₁.dia c) [x₂.dia c] (var ((z₂.dia c).opn)))`,
   the content `z₂.dia c` opened by `diaBody` and of type `◇⁰_{x₂.dia c} C`.  `diatm`'s content type
   `◇⁰_{x₁.dia c} C` is formed without the opening, as `diatm` asks.  Need: `□(◇⁰_{z₂.dia ▢0} ⊤ →
   ◇⁰_{z₂.dia ▢0} ◇⁰_{x₁.dia ▢0} ◇⁰_{x₂.dia ▢0} ⊤)`: where `z₂`'s content is present it is held at
   `◇⁰_{x₂.dia ▢0} C`, so `x₂`'s content is, and `x₁`'s by the fact.  **Passes.**
5. **`Ty.Same` under the formers**: moves and substitutions change addresses only, so they keep it; `tr` is typed
   under every former because `diatm` holds any possible object and `opm`'s type ignores `Y`.  **Passes.**
6. **The substitution lemma with wrappers**: the one new case is the atom; an entry with a value has its pending
   openings present where its base components are read (case 2: the family's value exists, so every successor's
   body has one, so `x₂.dia l` is present at every `l`).  **Passes in outline**; the formal statement must carry
   "entries have values" through `ν` (every successor) and `◇` (where the content is present).
7. **What it costs**: pending openings thread through `SubstBase`/`SubstFits`/`Subst`/`SemSubst` (each entry
   lemma gets a list); atoms gain a wrapper case; `sat_subst` a premise.  Rough size: 600–1 000 lines of changes
   before the Leibniz files, which are then V13-sized (≈1 200).
8. **`≡` implies both needs** (`eqH T s t → need s ∧ need t`), by recursion on `T`.  Base: `var`/`func` need
   `⊤`.  `×`: componentwise.  `ν`: `ν(A ∧ B) → ν A ∧ ν B` (`nu_intro` over `nu_elim` at the new branch, V13's
   `box_up` pattern).  `@t`: inside `goto`.  `◇⁰`: from `◇⁰_y ◇⁰_{Y} ◇⁰_{Y'} (u ≡ v)` the needs of `u` and `v`
   inside, then drop the other side's openings (`opn_elim` with a conclusion that does not mention them; the order
   of openings as in item 11).  `◇`: from `◇⁰_{x.dia l} ⊤` the disjunction, so
   `◇⁰_{x.dia l} ◇⁰_{x'.dia l} (u ≡ v)`, so `◇⁰_{x.dia l} (need u)` after dropping `x'`: exactly `diatm`'s need.
   **Holds**, so `Proof.leibniz` needs no need premise.
9. **Reflexivity now takes the need**: `eqH_refl t : need t → t ≡ t` (the same recursion, the need's `◇⁰`s
   opening what `eqH`'s do).  `≡` is reflexive on terms with values, as `=` would be on failing terms.  Every
   variable's η-expansion has a provable need (`Proof.eta_need`), so `x ≡ x` stays a theorem for every variable;
   the Leibniz induction's `EntRel.refl` is only used at variables (`ren` entries: roots outside the slot and
   binders' slots).  **Holds; a small change to `eqH_refl`.**
10. **Soundness.**  `all_elim t` with `need t`: `Full` gives `t` a value, then `sat_inst` as now; `ex_intro`
    likewise.  `sat_subst` with wrappers: item 6, and inside `◇` the same: a `diatm` entry's value exists, so at
    each successor where its content is present the body has a value, so its pending openings are present there;
    and the wrapper is read only under the formula's `◇⁰` of that content (`Ref` at `.opn` asks it opened).
    Nothing else in `Proof` changes.  **Holds.**
11. **Order of openings.**  `◇⁰_a ◇⁰_b φ` and `◇⁰_b ◇⁰_a φ` have bodies at `(L.openW a).openW b` and
    `(L.openW b).openW a`: different trees (the opened lists differ in order), each included in the other.  A
    formula moves between them along the identity (`Tree.Moves.of_le`, as `Term.wkTo` does).  Symmetry of `≡` at
    `◇⁰` and `◇` (which swaps `Y` and `Y'`, `x` and `x'`), the atom case of §5 and item 8 use it.  **Holds**; one
    lemma (`Tree.le_openW_swap`).
12. **Leibniz's other cases.**  `∃`: `ex_elim` a fresh `z₁ : T[θ₁]`, `t₂ := tr T[θ₂] T[θ₁] z₁`, its need from the
    facts read the other way (`eqH` at `◇A` is symmetric in presence: its premise is a disjunction); `ex_intro t₂`.
    `→`: `LeibAt` gives both directions, as in V13.  `ν`: the facts are formulas at positions of the target tree,
    so they read unchanged in the larger tree; pending openings are addresses mapped with their entry, so a new
    branch leaves them alone.  **Hold.**
13. **Cut elimination.**  The principal `∀` cut becomes cuts on `need t` and on `φ(t)`, after substituting `t` for
    the eigenvariable in the `∀R` derivation.  Two changes from V13:
    * substitution is admissible but no longer a literal map of derivations: a rule that used the eigenvariable's
      value (e.g. `=`-introduction on a component) now meets a wrapped atom and must open it first, using
      `need t`; so substitution is not height-preserving;
    * `φ(t)` can be **larger** than `∀z.φ` (each wrapped atom gains `◇⁰`s), so plain formula size need not drop.

    Remedy: measure a cut by its rank with `◇⁰_{Y} (atom)` counted as an atom (rank 0), then by its number of
    `◇⁰`s, then by height.  The `∀` case drops in rank; a cut on a wrapped atom reduces, by `◇⁰`'s principal case,
    to a cut on the atom (same rank, fewer `◇⁰`s); the substitutions that grow a derivation occur only where the
    rank has dropped.  Free logics with existence premises are cut-free in the same way.  **Plausible; to be
    checked against the sequent calculus when cut elimination is ported** (the spec's `Der`).
14. **Completeness.**  (a) The canonical model is `Full`: if `need t` is in the saturated theory, so is
    `∃z:T. η z ≡ t` (`ex_intro t` with `eqH_refl t`), so a Henkin witness names `t`'s value.  (b) The `∀` truth
    case: an object of `sem T₁` may be named by `z₂ : T₂` with `sem T₂ = sem T₁` (contents identified, by
    `pos_inj`); derived Leibniz gives `∀z:T₂. ψ₂` from `∀z:T₁. ψ₁`, so `ψ₂(z₂)` is in the theory, and the
    environments agree.  This is the case that motivated the note, now closed.  ⚠ *Caveat*: two syntactic types
    with the same semantic type must have the same shape.  Under K (worlds are tree positions) the only freedom
    is `◇⁰`'s content, which `Ty.Same` allows.  Under T, B, 4, 5, if two positions denote one world in the
    canonical model, `@t A` and `@t' A` coincide too, and `Ty.Same` must allow `@`'s world to differ (with world
    identity as a fact, for which V14 has no formula).  To recheck when the axioms are ported.
15. **No new extents (D18).**  `tr` at `◇` is `diatm z₂ …`: it redescribes `z₂`'s contents, present where `z₂`
    is.  Extra openings shrink where a term has a value; they never add an extent.  **Holds.**

**Verdict: the design holds on paper**, with two items to revisit later: the cut-elimination measure (item 13,
when the sequent calculus is ported) and same-shape types under the other axioms (item 14, when T, B, 4, 5 are
ported).  Nothing found forces the fallback.  The cost is the pending-openings bookkeeping in substitution, a need
premise on `eqH_refl`, and one honest concession (§3.4): a transport term's value depends on the equation it
transports along, and formulas show this as explicit `◇⁰`.

## 9. The fallback: witnesses (if this fails)

`?A` as the basic former and modal operator, `◇A` derived (spec §6, "check 5", superseded 2026-12-10).  What it
would change here:
* **Leibniz**: no type mentions a content (contents are variables of `?`-types, and `◇⁰` opens a variable), so
  V13's derived Leibniz ports as it stands, provided no type former depends on a `?`-variable.  If binders are to
  be hoisted through `◇⁰` (the ν route's root binding), some dependent former returns, and with it this note's
  problem; that would need checking first.
* **Sourcing**: binders over `?_s A` need the law "the domain is the image of `dia`", or contents are ghostly.
  Check 5 found one new rule, shaped like `cover` (from `x : ?_s A` at `v`, a fresh `y : ◇A` at `s` with
  `y_v ≡ x`), sound, flowing backwards, viable only on the ν route; or no binders over `?`-types.
* It reintroduces maybe-objects in domains (absent contents, indistinguishable from each other), which this note's
  design avoids.

## 10. Alternative: identifications in the context (paper check, 2026-12-11)

*The user's picture:* a possible object `x : ◇A` held at `s` labels the arrows out of `s` at whose ends it is
present; `x.dia t` is available at the end of a labelled arrow; `≡` of possible objects equates their labelled
arrows.  V14 already has the labels: `x.dia t` opened is "the arrow `s → t` carries `x`".  The idea checked here:
record `≡` in the context as well, so that labels are read *up to identification*, structurally and decidably,
and terms need no proofs.

### 10.1 The design

* **Identifications** `a ≈ b`: pairs of addresses of one type, stored in the tree (as openings are).  Meaning:
  along every path of steps `π` that reaches a content, `a.π` is present iff `b.π` is (the same labels, at every
  depth).  Not identity: only presence.
* **One new rule**, shaped like `opn_elim`: from `a ≡ b` (`eqH T (η a) (η b)`) and a proof of `χ` at `Γ` with
  `a ≈ b` added, conclude `χ` at `Γ`.  Sound: `≡` gives the same presence along parallel paths, by recursion on `T`
  (at `◇A` the presence clause, at `◇⁰` the same `y` on both sides as `a` and `b` share a type).  Needs no
  `pos_inj`.
* **Labels up to `≈`**: `Opened`, `Present` (and so `Ref` at `.opn` and `.dia`) hold of `a.π` when they hold of
  `b.π` for a recorded `a ≈ b` (closed under symmetry and chains).  Decidable: finitely many pairs, a finite
  search for a parallel path.
* `opm` keeps its structural evidence; terms stay total; `Model.Full` stays as it is.  No pending openings, no
  `need`.

### 10.2 Checks

1. **The counterexample.**  Add `x₁ ≈ x₂`; `all_intro z₂ : T₂`; `t₁ := nutm (opm (x₁.dia c) ⟨…⟩ unit)` with
   structural evidence: `z₂.app c` is held at `◇⁰_{x₂.dia c} 𝟙`, so `x₂.dia c` is present, so `x₁.dia c` is,
   by `≈`.  `all_elim t₁` gives `⊥`.  **Passes**, with a total term.
2. **Leibniz**, reduced to variables: prove `∀a b. a ≡ b → φ(a) → φ(b)`, then instantiate at `s`, `t` (the
   η-substitution lemma: substituting `s` for `a` in `η a` gives `s`, which V13 also needed).  With `a ≈ b`
   recorded:
   * `◇⁰` with images `a.π`, `b.π`: one opening serves both (opening `a.π` makes `b.π` opened, by `≈`); V13's
     "open both" becomes trivial.
   * Quantifiers: `tr T[a] T[b] z₂` is total (§4.1 without extra openings: `z₂`'s bodies are addresses where the
     `b`-contents count as opened, by `≈`).  Its base leaves and its held objects are `z₂`'s own, so the relation
     between `z ↦ t₁` and `z ↦ z₂` is "equal up to `≈` in `◇⁰` addresses": no `eqH₂`.
   * Atoms: base facts `a.π = b.π` from `a ≡ b` (V13's `addrFact`, `termEq`, `relCong`).  **Passes**, and is
     simpler than §5.
3. **`Full` unchanged**: a term whose evidence uses `≈` has a value in every environment fitting the context,
   since fitting includes the identifications, and its type denotes the same carrier as the identified one
   (`semTy` at `◇⁰` reads only presence, a `Prop`, equal by `propext`).  No new comprehension.  **Passes.**
4. **Substitution and moves**: identifications are made by the rule, at addresses of the proof's context, so
   their roots are free; `Subst.inst`/`under` fix free roots, so identifications survive substitution unchanged;
   moves map them along `ρ` (one more `Tree.Moves` field).  Frozen branches inherit them (`addChild` keeps the
   tree's data).  **Passes**; bookkeeping in every tree lemma about `Opened`/`Ref`.
5. **Decidability**: yes (10.1).
6. ⚠**Cut elimination: fails, as far as I can see.**  In a sequent calculus the rule is a left rule on the
   compound formula `a ≡ b` (`□(…)` at `◇A`) that adds structure.  A cut of a derivation of `⊢ a ≡ b` (ending in
   `νR`) against the rule has no reduction: the right derivation may use `≈` inside terms' frozen branches (the
   counterexample does), where only structure can justify presence, and the left derivation supplies only
   formulas (presence at a generic successor, proved under `ν`).  To turn those formulas back into presence
   inside terms is exactly what the needs design (§3) does.  This is equality reflection's usual failure: an
   equation proved as a formula, used as structure, cannot be cut away.  If `≡` at `◇A` were primitive with this
   as its left rule, the principal cut (`≡R` from the unfolding against `≡L`) is stuck for the same reason.

**Verdict.**  On soundness, Leibniz, decidability, `Full` and size, identifications are better than the needs
design: total terms, no comprehension, no pending openings, a simpler Leibniz.  But the rule is equality
reflection, recorded and so decidable, and it seems to cost cut elimination, which the needs design keeps (§8
item 13).  The underlying reason: presence that terms rely on at a *generic* successor (a term's own branch)
can be justified only by a proof, since structure records only particular arrows.  The needs design carries
those proofs; identifications put a proved equation into structure.

### 10.3 Side finding: held evidence and `◇⁰`'s principal cut (current prototype)

The same question applies to the prototype as it stands (`a30abe1`).  `opn_intro`'s evidence may be a held
object (`Tree.Present`'s `.inr`).  The principal cut of `◇⁰R` against `◇⁰L` reduces to a cut on the body at
`Γ.openW y`, and then needs to drop the opening, which is trivial when `y` was already opened (V13's only case)
but not when `y` was only held: the right derivation may read `y`'s content.  Two fixes, both small and good for
either design: **close `Opened` under held objects** (a held object of `◇⁰_y B` makes `y` opened, so
`Γ.openW y` is `Γ`; the labels reading, and the unification the user asked about at `a30abe1`), or a structural
rule opening a content whose presence a held object shows.  To decide before the sequent calculus is ported;
recorded in `docs/v14-plan.md` §7.2d.

## 11. Option 0: no `◇⁰` type (paper check, 2026-12-11)

*Found:* `◇⁰_y B` is not in the write-up's type table (`docs/writeup-notes.md` §7, agreed 2026-12-10: "presence
belongs to formulas, not to types"); the V14 plan added it the same day only to mirror every operator (user,
2026-12-11).  It is the only type former that mentions an object, and it causes everything in §§1–10.  *User
(2026-12-11):* it was there only for mirroring; the pairing `◇⁰_y` (formulas) ↔ `◇A` (types) is fine, and removes
an asymmetry (`◇A` had no formula operator of its own).

**The design.**  Types: base, `𝟙`, `×`, `ν.B`, `@t A`, primitive `◇A`; `□A` derived.  `◇⁰_y` a formula former
only.  Contents are the sourced addresses `x.dia t`, values once opened.  No witness types, no sourcing rule, no
maybe-objects.

**Checks.**
1. **No type mentions an object.**  `@t A` mentions a position, and substitution never changes positions; so
   `Ty.subst θ` is the identity, quantifier domains never change under substitution, and the counterexample of §1
   cannot be stated.  V13's derived Leibniz ports as it stands (its `SubstRel.bind`: the new slot to the same
   entry on both sides, at the same type), and `eqH_symm`, `eqH_trans` with it.  **Passes.**
2. **Hoisting binders to the root (the ν route's root binding), with empty domains allowed.**  A binder at `t`
   under `◇⁰_y` has a type formed without `y` (nothing can depend on it), and at the root its domain is `@t B`'s,
   backfilled from `t`'s (a term of `@t B` is a term at `t`).  `◇⁰_y φ` reads "`y` present, and `φ`", so
   * `◇⁰_y ∃z:B. ψ ↔ ∃z:@t B. ◇⁰_y ψ`: both sides need `y` present and a witness;
   * `◇⁰_y ∀z:B. ψ ↔ ◇⁰_y ⊤ ∧ ∀z:@t B. ◇⁰_y ψ`: the conjunct keeps "`y` present" when the domain is empty.

   **Passes**, for every domain.
3. **Presence evidence.**  `opn_intro` needs `y` opened again, as V13's `optx_intro`; the held case of
   `Tree.Present` existed only for `◇⁰` types.  So §10.3's cut problem goes: in `◇⁰`'s principal cut, `y` is
   already opened, and the opening is dropped trivially (V13's case).  **Passes.**
4. **`Model.Full`**: its degeneracy (plan §7.2b) came from `opm`; with no `opm`, `Full` is today's condition with
   one case fewer.  **Passes.**
5. **Strong laws and the other axioms** (spec's formulas for `TStrongW`, strong B rows, `cover`): they use `◇⁰`
   as a formula (`◇⁰_{o.dia 0}(o.dia 0 ≡ n)`, `⇑◇⁰_{p.back}(…)`), never as a type.  **Nothing found that needs
   the type.**
6. **What it removes from the prototype**: `Ty.opn`, the address step `.opn`, `opm`, `Tree.Present` (back to
   `Opened`), η at `◇⁰`, `SemTy.opn`/`opn_congr`, and every `opn` case of `Supp`/`inst`/`abst`/`move`/`wmap`;
   types then contain no addresses at all, so `Ty.subst` and its lemmas go, and `Term.subst` no longer casts
   types.  Most of `a30abe1` is undone.  The dependent `SemTy` families (`nu w F`, `dia w F`) stay: they serve
   substitution at non-successors, not `◇⁰`.
7. **The mirror**: ν ↔ `ν.B`, `goto t` ↔ `@t A`, `◇⁰` ↔ `◇A`, `∧` ↔ `×`, `⊤` ↔ `𝟙`.  `◇⁰_y` opens one
   content; `◇A`'s objects are what such contents come from, as ν's successors are what `@t` reads at.

**Verdict: Option 0 holds on paper and is the simplest design found** — V13's Leibniz, total terms, no needs, no
sourcing, no new rule, and a smaller prototype.  §§2–10 stand as the record of the alternatives, should a use for
`◇⁰` types turn up.

**Decided and built (user, 2026-12-11).**  Item 6's removals are done (plan §7.2d), built through soundness.
Two leftovers, both there only for addresses inside types, are on the clean-up list: entries' maps
`Pos → WRef` (back to V13's `Pos → Pos`) and `Env.get`'s bound-world argument.
