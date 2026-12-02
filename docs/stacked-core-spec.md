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
  * deposits (values frozen into it when a layer above was popped).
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
* *The modal rules in this form* (the user's picture: `□`-introduction closes a layer):
  * **`□`-introduction**: from `S|≤i + fresh, i+1 ⊢ φ @ i+1` infer `S, h ⊢ □φ @ i`.  The premise
    opens layer `i+1` fresh, as its computed context, and closes it in the conclusion.  Any open
    layers above `i` in the conclusion are not in the premise.
  * **`□`-elimination**: from `□φ @ i` infer `φ @ i+1`, provided `i+1 ≤ h` (the layer is open).
  * **`⇑`-elimination / introduction**: the focus moves between adjacent open layers, the stack
    unchanged (§12.81 7's focused form: the layer left is kept, so its names stay usable as
    deposits).
  * **D**: open a layer without closing it, i.e. from `S + fresh, h+1 ⊢ χ @ i` infer `S, h ⊢ χ @ i`.
    Seriality is exactly "a successor may be opened".
* *`◇` and its elimination are derived* (`◇ := ¬□¬`; D2).  Only `□`-introduction and D open
  layers.  Joint possibility stays confined to pairing: two `◇`s cannot share a layer, because
  each is unpacked through its own `□`-introduction.
* *Deposits* (§1.5 (iv)) are frozen when `□`-introduction's premise drops layers above the focus.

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
* **(iv) ⚠ Deposits must be frozen when their layer is replaced (a finding).**
  * A deposit `n.back` names a layer-`j` object through a root `n` of the kept layer `j+1`.  If a
    fresh layer `j+1` is then started (§1.4), the new layer's roots reuse layer `j+1`'s numbering,
    so `n.back` becomes ambiguous.  Semantically it is still a perfectly good layer-`j` object.
  * Fix, as §12.71 3 has it: **deposits are layer-`j` declarations**, each with a link to its
    source while that layer is kept (`d = n.back`).
    * Moving the focus down by `⇑` declares them.
    * Replacing the layer above turns them into plain declarations (values frozen).
    * Re-entering the kept layer reads the link.
  * The environment stores a deposit's value at layer `j`; while the source is kept, the link is
    an equation `sat` must respect.
  * Cost: one declaration kind with an optional link.  It replaces v12m's back entries and their
    de Bruijn indices.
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
    values: `n.back ↦ val(n)` along `rⱼ₊₁` (while kept; frozen otherwise).
  * `sat` at focus `j`:
    * connectives and quantifiers at layer `j`;
    * `□φ`: for every arrow pair out of `wⱼ`, `φ` at a fresh layer `j+1` (layers above `j`
      replaced, deposits frozen);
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

v12m's flat ND has 110 rules (`QML_v12m_Proof.lean`).  First sorting (to be checked rule by rule):
* **Kept, as layer-local rules:** structural rules; connectives; `∀`/`∃`; `=` at `Var`
  (`eq_intro`, `eq_elim`; Leibniz for `≡` is a theorem); `pair_elim`; `lem`.
* **Kept as the modal core:** `□`-introduction and elimination (push/pop of a layer, replacing
  `K_box`); `◇⁰` (`K_opt`, `opt_bot`, `opt_reopen`); `⇑` (focus down, replacing `up_K`, `up_bot`,
  `up_neg`).
* **Derived (dropped):**
  * `K_dia`, `dia_bot`, `dia_opt`, `opt_dia` (D2);
  * the flat stand-ins `up_name`, `up_nameW`, `up_nameB`, `loop`, `loopP`, `loop_b` (focused
    stacks; §12.81 7, §12.82 4);
  * `up_home` (U2: weakening into a layer above);
  * `B_up` (B1: the back view's identification).
* **Axioms as edge kinds and cross-level rules** (D3), one per flag:
  * T: identity edge (`T_box`, `T_dia`, `T_nec`, and the `Here` family become reading along the
    identity edge);
  * D: `D_box`, `D_ex`;
  * 4: composite edges (`four_box`, `four_dia`; `keep_lift` as a cross-level rule);
  * B: the back-view edge (`B_dia`; strong B's `Back`/`Ret` family as cross-level rules on the
    back edge);
  * 5: side deposits (`five_*`, the link family as cross-level rules).
* *To do:* the per-rule table, with each derived rule's derivation sketched in the stacked ND.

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
