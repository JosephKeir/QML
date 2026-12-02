# The stacked core: specification (draft)

Branch `wip/stacked-core` (from `wip/in-atom` at 10021e7).  This document specifies the new core
logical system on paper before any code: the stacked natural deduction (stacked ND) becomes the
calculus, in place of v12m's flat ND.  It is the first stage of `docs/v12-modal-extensions.md`
§12.71 8, decided on 2026-12-02 (§12.106) after weak B with `◇⁰` and `⇑` turned out to need a
depth-2 calculus that the flat design can only imitate.

v12m (`QML/QML_v12m_*`, namespace `V12M`) stays as it is, as v12 did when v12m began.

---

## 0. Decisions

User decisions, 2026-12-02, unless marked otherwise.

* **(D1) The stacked ND is the core calculus.**  It replaces the flat ND.  Rules that are derived
  in the stacked ND are dropped as primitives.  This covers the flat ND's stand-ins (`up_name`,
  `up_nameW`, `up_nameB`, `loop`, `loopP`, `loop_b`; cleanup §1) and every rule that a cross-level
  statement makes derivable.
* **(D2) `◇_x` is a definition**: `◇_x φ := ◇◇⁰_x φ`, with `◇ := ¬□¬`, and `□_x` by duality.
  It is already valid (`sat_diaOpt`), with the rules `dia_opt`/`opt_dia` (§12.71 4).  `diaIn`,
  `diaPush` and every recursion's `◇_x` case go (in v12m about 258 files, about 7 000 lines).
  `K_dia` becomes derived from `K_box` and `K_opt`.
* **(D3) Rules may be stated across levels.**  A rule may relate formulas at different layers of
  one stack: e.g. strong 4's lift as a statement about a lower layer's object at a higher layer.
  This is where the strong forms simplify.
* **(D4) No world names in the syntax** (standing).  Layers are positional, so a layer is "the
  `i`th world of this evaluation's history", never a name.
* **(D5) The by-hand stacked syntax is the reference model; the stack is computed bottom-up.**
  * That syntax is a literal stack of layers, each a variable context with its formulas.
  * Every layer is computed from the one below: the items of its `□`-typed variables, the
    possible contents of its `◇`-typed ones, and the bodies of its `□`-hypotheses (§1.2).
  * The axiom rule may take the focus at any **open** layer of such a context (§1.4: the judgment
    records how many layers are open).
  * So Lean stores the bottom, each open layer's additions and the height, never the whole tower.
* **(D6) Uniform formers** (standing, memory `project_qml_opt_end_state`): `□`, `◇⁰`, `⇑`,
  `∀`/`∃`, `=` at `Var` only, atoms and connectives.
  * `≡` at every other type stays a **definition** (`eqH`, as now), proved to satisfy Leibniz
    (`Proof.leibnizH`).
  * Function and product terms are handled as now.
  * Axioms add address steps and edge kinds, not formula formers.
  * The `Opt` flag dissolves: possible objects exist in every system.
* **(D9) Two systems on paper (Q2).**
  * (1) K in the original language: simple, sound, complete, with a cut-free ordinary sequent
    calculus (v12, kept as is).
  * (2) The extended language for the whole cube, `◇⁰` and `⇑` built in from the start: V13, this
    core.
  * The `Opt`-off cube stays in v12m and is not ported.
* **(D10) `GKN` stays the cut-free calculus (Q3)**, for cut, Craig and interpolation, with
  translations between the stacked ND and `GKN` as there are now between the flat ND and `GKN`.
* **(D11) Names (Q4):** namespace `V13`, files `QML/QML_v13_*`, a fresh `qbuild` target list.
* **(D7) Clean-up folded in where the rework touches it** (`docs/v12-cleanup.md`; §6 below).  The
  aim is files that are as clean and well organised as possible.
* **(D8) Semantics unchanged** (§12.71 11): frames with arrow pairs, environments along paths,
  items linked, deposits and witness roots free.

---

## 1. Contexts: what is stored and what is computed

**1.1 The reference model (D5).**  A stacked context is a list of layers `ℓ₀ … ℓₙ` with a
**focus** `i ≤ n`.
* Layer `ℓⱼ` holds its own declarations:
  * roots and bound slots introduced while it was the focus;
  * witness declarations;
  * `◇⁰` openings;
  * deposits: back values of the open layers above it, computed (§1.4).
* Each edge `ℓⱼ₋₁ → ℓⱼ` has a kind: `□` for K; the identity for T; the back view for B (an
  identification with `ℓⱼ₋₂`, §12.71 5); later 5's and the strong forms' deposit kinds.
* The visible context at the focus is computed:
  * its own declarations;
  * the **items**: lower layers' objects read along the edges up to it (derived names, not
    declarations; §12.71 3);
  * the **deposits** of layers above it that are still in the stack.  The focused form keeps a
    layer after `⇑` moves the focus below it (§12.81 7), and this is what makes (N) and (N_b)
    derived.

**1.2 The stack is computed bottom-up (user, Q1).**  The user's example: the bottom layer
```
x : □Var, y : ◇Var, z : Var ;   □P(x), ◇Q(y), R(z)
```
gives one layer up
```
x.box : Var, y.dia : ?Var ;   P(x), …
```
and nothing further up, since no `□`/`◇` is left.
* *Declarations.*  The layer above `Γ` is `Γ`'s `□` view: an item `u.box : A` for each reachable
  `u : □A`, and a possible content `y.dia : ?A` (present or absent at a given successor) for each
  possible object `y : ◇A`, i.e. its arrow witness.  A `Var` (or `𝟙`) contributes nothing.  This is
  v12m's `Ctx.boxIn`, which already computes exactly this (`boxIn`, `boxWit`).
* *Layers count from the bottom*: layer `j+1` sits on top of layer `j`.
* *Hypotheses (Q5, settled).*  The layer above holds **exactly the bodies of the `□`-hypotheses**,
  as in K's `Γ^□`, and nothing else.
  * With `◇_x := ◇◇⁰_x` and `□_x := □□⁰_x` unfolded, every modal hypothesis that projects is
    literally `□(…)`: `□_y φ` projects as `□⁰_y φ`.
  * `◇Q(y)` (that is, `¬□¬Q(y)`) projects nothing.
  * Non-`□` hypotheses are not erased: they stay at their own layer.  From above they are reached
    through `⇑` (U2, `ψ ⊢ □⇑ψ°`, is derived: a layer's hypotheses are available at the focus below
    it).
* *Focus.*  The axiom rule (hypothesis use) may take the focus at any open layer of the computed
  tower (§1.4).  `□`-elimination moves a formula up into an open layer; `□`-introduction derives
  at a freshly opened layer with only the projected hypotheses, then closes it.
* *What a derivation adds.*  `∀`-introduction, `∃`-elimination and `→`-introduction at a layer `j`
  add declarations or hypotheses **at `j`**, and the layers above `j` are recomputed from the
  extended layer `j`.  So the stored data is the bottom plus each layer's own additions.  Everything
  else (items, contents, projected hypotheses, and with `⇑` the deposits of §1.3) is computed.  The
  additions are positional (layer `j`), never named worlds (D4).
* *Consequences.*
  * "Presented contexts are the real ones" becomes structural: a context is its bottom plus
    per-layer additions.  `Ctx.Presented`, `CtxExpr`, the flattenings (`BFlat`/`OAFlat`/`OBFlat`)
    and the "one context map" item (cleanup §1) collapse into the definition.
  * The linked invariant needs no flag: items are computed, so they are their home's objects
    along the arrow by construction (§12.71 2 (i)).

**1.3 Addresses: a first pass.**
* *Roots carry their layer.*  An address is, as now, a root followed by steps (projections
  `fst`/`snd`, level steps `box`/`dia`, B's `back`).  The change is that a root records the layer
  it was added at, **counted from the bottom** (a de Bruijn *level*, not an index): a root is
  `(j, n)`.
* *An address's layer* is its root's layer, plus one per `box`/`dia` step, minus one per `back`
  step.  At the focus `j` the visible addresses are exactly the well-typed ones of layer `j`:
  * layer-`j` roots;
  * items `u.box` of layer-`(j−1)` addresses `u : □A`, and contents `y.dia : ?A` of
    `y : ◇A` (§1.2);
  * with `⇑`, the **deposits** `n.back : A` of layer-`(j+1)` addresses `n : □A` still in the stack.
    v12m's `backTy` gives a back value only to `□`-typed addresses (a necessary object read along
    the arrow back), and the same holds here.
  * Two layers down, `a.back.back`, and so on: no special case.
* *Why levels, not indices.*
  * Pushing a layer, moving the focus, and keeping layers above it rename nothing.  So v12m's
    `upShift`/`homeShift`, and their partial shift of deeper layers' indices (§12.71 2 (iii)),
    disappear.
  * The naming clash that made D-b′ invent `withHome` (a child root against a parent item,
    §12.101 1) cannot occur: a layer-1 root and an item of a layer-0 root have different roots.
  * Moving a closed theorem to a higher layer (as in necessitation inside derived rules) is a
    **uniform** shift of every root's layer: a total renaming, never a partial one.
* *Typing.*  `ref` along the steps, as `Ctx.ref` now, with `back` typed like `box` in reverse
  (`n : □A` at `j+1` gives `n.back : A` at `j`), and witness back values (`◇`-typed, B's back
  witnesses) like `dia`.
* *Stored data* (§1.2): the bottom's declarations and each layer's own additions, i.e. a list of
  per-layer declaration lists, newest layer last.  Every visible address is checked against it by
  `ref`.
* *Substitution*: a map per layer on that layer's roots.  An item's image is computed (the image of
  `u.box` is `(image of u).box`, β at a `boxtm`), so there are no item entries and no
  `SubstStack`.
* *Weakening*: layer-wise inclusion of the additions.

**1.4 Judgments: open layers, height and focus (user, 2026-12-02; revised).**
* *Layers count from the bottom*: layer 0 is the bottom (the world the derivation is about), and
  layer `j+1` sits on top of layer `j` (a successor of its world).
* *Computed contexts.*  Every layer's context (declarations and hypotheses) is computed bottom-up
  from the bottom and the additions made at lower layers (§1.2).  The tower of computed contexts is
  "maximal" for free: it exists at every height, empty beyond the modal depth.
* *But a judgment must record which layers are **open**: its **height**.*
  * A computed layer above the height is only a context in waiting (what `□`-introduction would
    open), not a world the derivation may reason in.
  * Without this, `K` becomes unsound.  From `□⊥` at layer 0, `□`-elimination would give `⊥` at
    the computed layer 1, then (with `⊥ ⊢ ⇑⊥` and `⇑`-elimination) `⊥` at layer 0: `□⊥ ⊢ ⊥`, which
    is D's axiom, invalid in K (no successor need exist).
* *The judgment* `S, h ⊢ φ @ i` stores:
  * the bottom and the additions at each open layer (`S`: a list of per-layer additions);
  * the height `h` (layers `0 … h` open);
  * the focus `i ≤ h`.
  Contexts are computed; nothing else is stored.
* *The modal rules in this form* (user, 2026-12-02: `□`-introduction closes the **top** layer):
  * **`□`-introduction**: from `S, h+1 ⊢ φ @ h+1` infer `S, h ⊢ □φ @ h`.
    * It closes the top layer and puts the conclusion one layer down, at the new top, with a `□`
      added.
    * The premise's layer `h+1` is opened with its computed context (no additions), so at the
      start of the subderivation it is fresh.
  * **`□`-elimination**: from `□φ @ i` infer `φ @ i+1`, provided `i+1 ≤ h` (the layer is open).
  * **`⇑`-elimination / introduction**: the focus moves between adjacent open layers, the stack
    unchanged (§12.81 7's focused form: the layer left stays open, so its names stay usable as
    deposits).
  * **D**: open a new layer above the current top with no additions (its context is the computed
    one, so the `□`-bodies of the layer below are there): from `S, h+1 ⊢ χ @ i` infer
    `S, h ⊢ χ @ i`.  Seriality is exactly "a successor may be opened".
  * *A modal body never sees layers kept above the focus.*  The body of `□φ` at focus `i` lives in
    the stack truncated to `i` plus a fresh layer `i+1`.  A layer kept at `i+1` (by `⇑`) is not in
    the body's context, so the new layer cannot clash with it.
  * *Carrying a deposit under a modality.*  A deposit `n.back` (with `n` in the kept layer) is a
    term at layer `i`, but not inside a modal body there.  To use it under `□`, name it: `∃z.(z ≡
    n.back)` by `∃`-intro and `≡`-reflexivity, then `∃`-elimination gives a fresh layer-`i` root
    `z` with `z ≡ n.back`.  `z` goes under `□` freely, and Leibniz for `≡` moves facts across.
    This is the stacked form of (N) and (N_b), from ordinary rules.
  * *Proving `□ψ` with the focus below the top* is then ordinary: `ψ`'s body mentions only names
    of the truncated stack (roots such as `z`), so `□`-introduction runs on that stack, and the
    result is weakened by the layers kept above.  No layer is ever replaced while something
    refers to it.
* *`◇` and its elimination are derived* (`◇ := ¬□¬`; D2).  Only `□`-introduction and D open
  layers.  Joint possibility stays confined to pairing: two `◇`s cannot share a layer, because
  each is unpacked through its own `□`-introduction.
* *Deposits stay computed addresses* (`n.back`), valid while their layer is open, and never
  inside modal bodies (above).  Since `□`-introduction only closes the top layer, no deposit is
  ever left dangling.  This supersedes §1.5 (iv)'s frozen declarations.

**1.5 The checks.**
* **(i) The focus with layers kept above it.**
  * One conclusion, at the focus.  Layers above it store contexts only (§1.3 (i)).
  * `⇑` keeps them; `□`-introduction's premise replaces them (§1.4).
* **(ii) `◇⁰` openings are layer-local additions.**
  * A witness at layer `j` is a possible content: `y.dia : ?A` for `y : ◇A` at `j−1`, or a witness
    root declared at `j`.
  * `◇⁰_y φ` evaluates `φ` at layer `j` with `y.dia : A` present: an addition at `j`, from which
    the layers above are recomputed.  So `◇⁰` then `□` gives items `y.dia.box` at `j+1`, as now.
  * Nothing projects upward from a witness itself (it speaks of layer `j`'s world only).
* **(iii) Witness back values mirror `dia`.**
  * `x : ◇X` at `j+1` gives a back witness `x.back : ?X` at `j` (B's back witness, v12m
    `backWit`).
  * `n : □A` at `j+1` gives a back value `n.back : A` at `j` (§1.3).
  * Nothing else has a back value (a successor's plain object need not exist at home).
* **(iv) Deposits (revised).**  A first version found that a deposit `n.back` became ambiguous
  when a fresh layer replaced `n`'s.  With `□`-introduction closing only the top layer (§1.4), no
  layer is replaced while something below refers to it, and modal bodies never see kept layers.
  Deposits stay computed addresses.  A deposit is carried under a modality by naming it
  (`∃`-elim with `z ≡ n.back`).  v12m's back entries and their de Bruijn indices still go.
* **(v) Relocation is shift plus weakening.**
  * Using a derived rule, proved at a stack `S`, at the focus of a stack `S′` below which `S` sits:
    shift every root's layer by `|S′|` (a total renaming), then weaken by `S′`'s items.
  * Needed wherever a lemma is applied away from where it was proved; it is the stacked form of
    necessitation.
  * Substitution never relocates (it acts per layer).
* **(vi) Environments and `sat`.**
  * An environment along a stack is a path of worlds `w₀ … wₙ`, an arrow pair `(aᵢ, rᵢ)` into each
    `wᵢ` (`aᵢ : wᵢ₋₁ → wᵢ`, `rᵢ` back), and per layer the values of its own declarations,
    deposits included.
  * Items are computed: `u.box ↦ val(u)` along `aⱼ`.  Contents are partial, along `aⱼ`.  Back
    values: `n.back ↦ val(n)` along `rⱼ₊₁`, for the open layer `j+1`.
  * `sat` at focus `j`:
    * connectives and quantifiers at layer `j`;
    * `□φ`: for every arrow pair out of `wⱼ`, `φ` at a fresh layer `j+1` of the path truncated to
      `j` (the body never mentions layers kept above `j`, §1.4);
    * `◇⁰_y φ`: `y` present, `φ` with its content;
    * `⇑φ`: `φ` at focus `j−1`, layer `j` kept.
  * This is v12m's semantics (§12.71 11) re-indexed, with `HomeData` and stacks replaced by the
    path.
* **(vii) Edge kinds (first pass; the axioms' own checks follow).**
  * **K**: a `□` edge; the layer above gets the `□`-bodies (§1.2).
  * **T**: the identity edge.  Cross-level rule: `□φ` at `j` gives `φ` at `j` with `u.box` read as
    `u` along the reflexive arrow (v12m's collapse), as one relocation.
  * **4**: the layer above also gets the `□`-hypotheses themselves (K4's `Γ^□ ∪ □Γ^□`), and
    `u : □A` gives `u.keep : □A` up there.  Strong 4's lifts are cross-level rules (D3).
  * **B**: the back-view edge.  Layer `j+2` may be **identified** with layer `j`: same world, same
    names, arrow pair reversed, its home layer `j+1`.  Converse `□`-elimination is `□φ` at `j+1`
    giving `φ` at that identified layer.  It cannot be relocated down to `j`, because `φ`'s `⇑`
    must return to `j+1` (§12.106 1).  The stack stays a list with one back-pointer.
  * **5**: side deposits (values carried to a sibling), with the K5/KD5 gap still undesigned
    (§12.64; memory `project_qml_possible_gaps`).

---

## 2. Formulas and judgments

**2.1 Formers (D2, D6).**
* `atom`, `=` (at `Var`), `⊤`, `⊥`, `∧`, `∨`, `→`, `∀`, `∃`;
* `□` (push a `□` layer);
* `◇⁰_y` (open the witness `y` within the layer);
* `⇑` (move to the layer below).

Defined: `◇ := ¬□¬`, `◇_x := ◇◇⁰_x`, `□_x := ¬◇_x¬`, `□⁰`, and `≡` at every type (`eqH`).  **Gone:** `◇_x` as a former, `Here`,
`Back`, `RetS`, `RetxS`, `link`, `linkx`.  Their content becomes edge kinds and cross-level rules
(§3), or definitions.

**2.2 The judgment.**  `𝓢 ⊢ φ @ i`: a stacked context `𝓢` with hypotheses attached at its layers,
and a conclusion at the focus `i`.  This is the by-hand syntax (D5): a stack of variable contexts,
each with its formulas.

---

## 3. The rules: kept, derived, cross-level

v12m's flat ND has 106 rules (`QML_v12m_Proof.lean`).  Each is sorted into one of four kinds:
* **P**: primitive in V13;
* **D**: derived in the stacked ND (sketch given);
* **E**: an edge kind or cross-level rule of one axiom (D3);
* **X**: gone, because its former or relation is gone; its content is restated where shown.

**3.1 The modal core (K, `◇⁰`, `⇑`): the new primitives.**
* **P `□`-intro, `□`-elim** (§1.4): close the top layer, the conclusion one layer down with `□`
  added; move a formula into an open layer.
* **P `⇑`-intro, `⇑`-elim**: the focus up or down one open layer, the stack unchanged.
* **P `⊥` is global**: `⊥` at any open layer gives anything at any open layer, since all layers
  lie on one path.
* **P `◇⁰`-intro, `◇⁰`-elim: an edit of the current layer** (user, 2026-12-02).
  * `◇⁰_y φ` says "`y` is present at this layer's world, and `φ` of its content": a same-world
    existential over the possible content.
  * *Elimination*: from `◇⁰_y φ`, in a subderivation the current layer is **edited**: `y`
    becomes present (its content `y.dia` declared at its type instead of `?A`) and `φ` holds.
    The layers above are recomputed from the edited layer (so `y.dia : □B` brings items
    `y.dia.box` one layer up).  Conclude any `χ` not mentioning `y.dia`.
  * *Introduction*: where `y` is present (opened) at the focus, `φ` gives `◇⁰_y φ`.
  * Opening an already-present `y` changes nothing (`opt_reopen`, now idempotence of the edit).
  * The K-rule form (`K_opt`: from `ψ, Δ₂, Δ₁ ⊢ φ` with `y` opened, `◇⁰_y ψ, □⁰_y Δ₂, Δ₁ ⊢ ◇⁰_y φ`)
    is derived from these, as is `opt_bot`.
  * Unlike `□`, the edit stays at the same world, so the layer's other hypotheses stay (`K_opt`'s
    `Δ₁`).
* **P `D`** (D only): open a new layer above the top, with no additions (§1.4).

**3.2 The flat ND's rules, sorted.**

| Rules | Kind | Note |
|---|---|---|
| `ax`, `weak`, `contr`, `exch`, `weak_ctx` | P | layer-aware: hypotheses at open layers; `weak_ctx` is an addition at a layer |
| `and_*`, `or_*`, `imp_*`, `top_intro`, `bot_elim`, `lem` | P | layer-local; `bot_elim` becomes global `⊥` |
| `all_intro`, `all_elim`, `ex_intro`, `ex_elim` | P | layer-local; eigenvariables are additions at the focus |
| `eq_intro`, `eq_elim`, `pair_elim` | P | `=` at `Var`; `≡` and its Leibniz stay theorems (D6) |
| `K_box` | D | `□`-intro after `□`-elim of each hypothesis |
| `K_dia`, `dia_bot` | D | `◇_x := ◇◇⁰_x` (D2): `□`-intro plus the `◇⁰` rules |
| `dia_opt`, `opt_dia` | D | definitional (D2) |
| `K_opt`, `opt_bot`, `opt_reopen` | D | from `◇⁰`-intro/elim (to confirm with 3.1) |
| `up_K` | D | `⇑`-elim on each hypothesis, derive one layer down, `⇑`-intro |
| `up_bot` | D | `⇑`-elim, then global `⊥` |
| `up_neg` | D | `lem` one layer down, `⇑`-intro on each side (`⇑` has one home: the layer below) |
| `up_home` (U2) | D | `□`-intro, then `⇑`-intro of the hypothesis one layer down; `φ°` is now literally `φ` (absolute layers, §1.3) |
| `up_name` (N), `up_nameB` (N_b), `up_nameW` (N◇) | D | focused `⇑` keeps the layer, so its objects' back values are terms one layer down (§12.81 7) |
| `B_up` (B1) | D (B) | B's identified layer: `□χ` at `j+1` puts `χ` at `j+2 ≡ j`; up-local `χ` reads there with `u.box` as `u.back` |
| `loop`, `loopP`, `loop_b` | D (B) | converse `□`-elim into the identified layer; its names are the home's, so no copies are needed (§12.106 1) |
| `B_dia` | D (B) | `◇□ψ`: inside the `□`-intro, converse `□`-elim to `≡ j`; closed `ψ` relocates down |
| `D_box` | E (D) | the open-a-layer rule (3.1) |
| `D_ex` | E (strong D) | existence of a possible object with a nonempty extent; cross-level |
| `T_box` | E (T) | identity edge: `□φ` at `j` gives `φ` at `j`, items read along the reflexive arrow (collapse as one relocation) |
| `T_dia`, `T_nec` | E (strong T) | cross-level along the identity edge; T's identity witness kind (`◇⁰ᵀ`, `y.at`) is `◇⁰` along that edge |
| `here_elim`, `here_intro`, `here_beta`, `here_name`, `here_subst`, `here_eq`, `here_keep` | X | `Here` is `Opt`-off only; with `◇⁰` it is the identity view and its rules are derived (§12.25, §12.32) |
| `four_box`, `four_dia` | E (4) | 4's projection: the layer above also gets the `□`-hypotheses, and `keep` items (§1.5 (vii)) |
| `keep_lift` | E (strong 4) | cross-level: an object at `j+1` is the kept image of one at `j` |
| `five_box`, `five_dia`, `five_refl` | E (5 with 4) | restated with `◇ := ¬□¬`; cross-level along 5's edge (to check) |
| `five_diaL`, `five_dia_backL`, `five_boxL`, `five_gatherL`, `five_reflL`, `link_K`, `linkx_K`, `link_map`, `link_comap`, `link_oneI`, `link_oneE` | X → E (5 without 4) | links are gone; their content becomes side deposits.  **Design open: the K5/KD5 gap** |
| `back_*` (11, with `back_hereX`), `B_strong`, `ret_*` (22, with `ret_bridge`) | X | `Back`/`Ret` are primitive relations of the `Opt`-off era.  Strong B with `◇⁰` is two `⇑`-laws (§12.88 6), as E (strong B) cross-level rules: rows 1–2 `∀x.(◇⊤ → ∃c:□□A.□⇑(c.box.back ≡ x))`, rows 3–4 `∀x.□∃p:◇A.⇑◇⁰_{p.back}(p.here ≡ x)` |

**3.3 Counts.**
* Of 106 rules, 23 stay primitive (layer-aware: the propositional, quantifier and equality rules),
  joined by the eight modal primitives of 3.1.
* 20 are derived.
* 11 become edge kinds or cross-level rules of single axioms.
* 52 go with their formers: `Here` (7), `Back`/`Ret` (34), and the links with their K5 rules (11).
  The K5 rules' content returns as side deposits once designed.
* The strong forms reduce to a few cross-level rules each.

**3.4 Checks this table leaves.**
* (a) The `◇⁰` primitives of 3.1 against `K_opt`, `opt_bot` and `opt_reopen`, and against the
  arrow/identity witness kinds.
* (b) Each D's derivation in full: U2, B1, (N), (N_b), (N◇), `loop`, `loopP`, `loop_b`, `B_dia`
  are the ones that carry the stacked ND's point.
* (c) The edge kinds' rules: T's relocation, 4's projection with `keep`, B's identification,
  5's side deposits and the K5/KD5 design.
* (d) Strong B's two laws as cross-level rules: soundness, and whether the 34 `Back`/`Ret` rules'
  uses in completeness are covered (the `Opt`-off cube keeps them in v12m).
* (e) Soundness of the global `⊥` and of the open-layer bookkeeping (§1.4).

---

## 4. The canonical model's shape (from §12.100–12.106)

* World theories at single-layer contexts.
* Edge theories at two-layer contexts: B's forward edge at `[p, k]` and its back edge at
  `[p, k, ≡p]` (§12.106 1).  One calculus, so no conservativity question.
* Carried over from the OB work as ideas, not code: (Refl), the K transfer by pull-backs,
  `⇑`-agreement, the births and realisations.

---

## 5. Order of work (§12.71 8, revised)

1. **This specification**, through §1.3, §3's table, the edge kinds for T, D, 4, B, 5 (with the
   K5/KD5 gap's design question), and §4.  B and 5 are "morally finished" here, as checked paper
   arguments.
2. **S0, the deciding prototype:** K with `◇⁰` and `⇑`.  Syntax, semantics, substitution, and
   soundness.  Stop if it is not simpler than v12m.
3. Completeness for S0 (porting the OG/OA canonical trees), then T and 4, B, the strong forms,
   and 5.
4. `GKN` for the extended language, with translations to and from the stacked ND (D10).

---

## 6. Clean-up items absorbed (from `docs/v12-cleanup.md`)

* §1, the flat ND's stand-ins: derived (§3).
* §1, the OB network beside B's, and its parallel realisation layer: not ported.  One network
  over the new contexts.
* §1, one map between contexts and lists: structural (§1.2).
* §1, no shapes, no `Ind`, no primitive relations: §2.1.
* §1, structural invariants (`Presented`, `OpenedT`): structural (§1.2).
* §1, completeness at presented views: a corollary of root completeness (§12.71 3).
* §2, `Ctx.linked`, linked substitutions, the gated `⇑` defaults, `upOn_false`, `Coh`'s home
  clause: gone with the stack (§1.3).
* §2, scope classes and flags: to be settled with the dissolved `Opt` flag (Q2).

---

## 7. Questions

* ~~Q1~~ (answered: §1.2, D5).  ~~Q2~~ (D9).  ~~Q3~~ (D10).  ~~Q4~~ (D11).
* ~~Q5~~ (answered: only `□`-bodies project; §1.2).
