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
* **(D13) Relational semantics only** (user, 2026-12-02: "if we don't need to build the arrow
  semantics then we shouldn't").
  * *Frames* are `R : W → W → Prop`.  A necessary object is a function on successors; a possible
    object's extent is a set of successors; an environment along a stack is a path of related
    worlds.  No arrow data.
  * *Why nothing is lost*: v12m's completeness theorems are already relational.  They are stated
    over `Model.{0, 0}`, whose arrows are `Prop` (§3.3's 2026-10-23 correction).  The
    arrow-indexed `Frame` only widened what soundness covers.  It also brought arrow laws
    (`trans_assoc`, `side_side`, `side a (a ; c) = c`, …) that relational frames meet by proof
    irrelevance.
  * *What simplifies*:
    * the frame and its laws;
    * (α′) is moot, since the way back is unique;
    * B-open's pair is just `R wₕ wₕ₋₁`;
    * items depend on worlds, not routes;
    * environments carry no arrows, so no universe bump (§12.71 7's `Env` risk).
  * *What to watch*: where two routes of a stack reach one world (T's identity layer with B or 4;
    B with 4; 5's side arrows against composites), relational frames make the routes' values
    agree.  So the calculus must derive those **coherence laws** or state them, as identifications
    of layers.  v12m faced the same (`side_loop`, `five_refl`, the loop rules) because its
    theorems were relational too.  Each system's paper check (§4.8) states them.
  * *Canonical models*: arrows become edges of a relation, at most one per ordered pair, each
    carrying its theory where §4.4 needs one.  A construction that would make two edges between
    one pair must merge them, which is where the coherence laws are used.
* **(D14) No annotations in terms' types** (2026-12-02, during S0's substitution; open to the
  user's veto).  `Term σ Γ T`, not `Term σ Γ T a`.
  * *Why*: with `≡` a definition (D6), nothing reads a term's witnesses off its type.  The index
    only fed the substitution's annotation map `ι` and its coherence `Coh` (v12m's `CohL`: `ty`,
    `wit`, `opened`, `openedTo`, …).
  * *What replaces `Coh`*: an entry carries its own context (§5.7), so "an opened witness goes to
    an opened one" is the entry's context being included in the target, checked by `Ok`.
  * A term's witnesses can still be read off the term itself (`diatm x …` names `x`), should `≡`
    want them.
* **(D15) Untyped environments; models by combinators, `Full` a metatheorem** (2026-12-02;
  revised the same day with the user).
  * *Environments are data*: a world per layer and, per root, an object carrying its world and
    type (`Frame.Obj`).  Items and contents are computed step by step (`Env.get`).  So `□`'s
    truncation and `⇑` need no transport between worlds, and typing is a theorem
    (`Env.Fits.get`, `Term.interp_some`).  Term values are objects too (`Term.interp`), so
    agreeing environments give literally equal values.
  * *Models* (user: "I do like the combinator version better").  A model has:
    * the frame and carriers;
    * `funcInterp` and `relInterp`;
    * **injective** evaluation of necessary and possible objects (as in v12 and v12m: an object
      *is* its values, which is what makes ≡ mean identity);
    * an interpretation of each **combinator** (v12m's `GFunc`, K fragment: `id`, `comp`, `fst`,
      `snd`, tupling, `unit`, `func f`, `boxMap G`, `diaMap G`, `boxPair`, `boxUnit`,
      `strength`), with its evaluation law.

    No terms, contexts or binders appear in the definition.  `□` and `◇` act on maps (there are
    no function types), so `boxMap G` and `diaMap G` are indexed by combinators: the signature
    of generators is inductively generated, like an infinite many-sorted FOL signature.  `◇`
    does not distribute over pairing, so no finite set of generators suffices.  With injective
    evaluation the operations are fixed by their laws: a closure condition, as a total `fᴹ` is
    in FOL.  The term-to-object map is *not* injective: terms with the same values denote the
    same object.
  * *`Model.Full` is a metatheorem* (`Model.full`, built in `QML_v13_Full`): every model gives
    every term a value in every fitting environment, proved by compiling terms to combinators.
    A `□`-body at
    layer f+1 reads layer f only through its exit points (the layer-f addresses whose next step
    is `box`, or `dia` for the `diatm`'s own `x`), so the support is those exit points.
    Compilation is paid for once, here, and not in every substitution proof as in v12m.
  * *Soundness*: `Proof.sound` assumes `M.Full`, so it holds for the larger class of `Full`
    structures (injective or not); for models, `Model.full` discharges the assumption.
  * *Equivalence* (paper check, 2026-12-02): for a fixed signature, a structure is `Full` iff it
    carries combinator operations.
    * ⇐: compilation, as above.
    * ⇒: every combinator is term-definable, by η-expansion (pairs of components, `boxtm` of the
      value one up, `diatm x` of the content) and substitution (composition; the modal β in
      `Subst.at` takes the projections).  Each operation is the value of a term with its
      arguments as free roots, and the laws follow from `Term.interp_subst`.
    * The converse is optional; to build only if wanted.
  * *Nonempty carriers*, the analogue of FOL's 0-ary generators: `boxUnit` makes `Nec 𝟙 w`
    inhabited at every world.  `Pos` carriers may be empty, since every `diatm` needs a possible
    object to build on.
* **(D12) Strong laws are per-arrow surjectivity** (Q6, Q7; §3.10–3.11).  Each is a cross-layer
  `∃`-elimination of "an object over there is the image of a fresh object over here, along this
  kind of arrow".  Strong B is per arrow.  The uniform carrier law is per-arrow strong B plus
  comprehension, filed with Barcan.  Strong D is existence.  Refined by D19 (which maps).
* **(D19) The maps come from the propositional laws, read inwards** (user, 2026-12-04; section
  5.18).  A weak axiom gives maps on objects, read off its propositional laws towards an object
  that exists here.  An outward reading that would construct an object from too little data is
  rephrased as an inward map about an object that does exist.  Each strong law is the surjectivity
  of one such map.  Barcan formulas are neither sought nor excluded: they are in if they fit.
* **(D20) The next bound name is the tree's** (user, 2026-12-04; section 5.19).  Bound names are
  levels; the counter for the next one (`Ctx.sd`) is computed from the tree's slots, not stored,
  so contexts on one tree agree and none claims binders it does not have.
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
* *How `→`-intro and `∀`-intro work* (user, 2026-12-02).  Their premise is the conclusion's
  stack with **one addition at the focus `i`**: a hypothesis `φ`, or a fresh root `x`.  Nothing is
  recomputed by a step.  Every layer's context is a function of the stored additions, evaluated
  when a formula is typed, so the addition shows up wherever it should:
  * upwards: `φ = □χ` projects `χ` into an open layer `i+1` (sound: that layer is a successor of
    `i`'s world); `x : □A` has items `x.box` there;
  * downwards: `x : □A` at `i` has a deposit `x.back` at `i−1`.
  
  A formula typed against the conclusion's stack is weakened along the inclusion of contexts into
  the premise's, as `WFF.mono` does now.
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
  witnesses) like `dia`.  `back` steps exist **only under B** (they read along the way back);
  `⇑` itself is in every system (§4.2).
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
  * **D**: from `S, h+1 ⊢ χ @ i` infer `S, h ⊢ χ @ i` (`i ≤ h`; the premise's top layer has no
    additions).
    * Read upwards, it opens a new layer above the top (its context the computed one, so the
      `□`-bodies of the layer below are there).
    * Read downwards, it **closes the top layer without adding a `□`**: the layer's existence was
      an assumption, and seriality discharges it.
    * Example, `□φ, □¬φ ⊢ ⊥` (i.e. `□φ ⊢ ◇φ`):
      1. at height 1, `φ` and `¬φ` are hypotheses at layer 1, so `⊥ @ 1`;
      2. global `⊥` gives `⊥ @ 0`, still at height 1, a K-valid judgment (the stack presupposes
         a successor);
      3. D closes layer 1, giving `□φ, □¬φ ⊢ ⊥ @ 0` at height 0.
      
      Without D, the only way to close a layer is `□`-introduction, which yields `□⊥`.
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

**3.5 (a) `◇⁰` against the witness kinds: passes, with one rule pair for every witness.**
* *Where a layer's witnesses come from.*  Three sources, all "a possible content at this layer's
  world":
  * the contents `y.dia : ?A` of `◇`-typed `y` one layer down (v12m's arrow kind);
  * the back witnesses `x.back : ?X` of `◇`-typed `x` one layer up, while it is open (§1.5 (iii));
  * witness roots declared at the layer (additions; v12m's `witAt`).
  
  `◇⁰`-intro/elim (3.1) treat them alike: the edit makes the witness present at the focus.
* *Derived:*
  * `K_opt`: eliminate `◇⁰_y ψ`, read each `□⁰_y δ` as `δ` under the opening (else
    `◇⁰_y ¬δ` by intro), keep the layer's other hypotheses, then intro.
  * `opt_bot`: elim to `⊥`.
  * `opt_reopen`: idempotence of the edit.
* *T's identity kind* (`◇⁰ᵀ`, `optInT`, `y.at`) is **not** a second primitive.  It is `◇⁰` at
  T's identity layer: open a layer along the reflexive arrow (T's edge, §1.5 (vii)), and there
  `y.dia` is `y` read along `refl`.  Its relocation back down is `y.at`.  Under T and 4
  (`keepOpt`), 4's `keep` items inside the identity layer give v12m's `x.keep.at`.
* *Witness naming: one new primitive, the witness form of `∃`-elimination.*
  * *Rule.*  From `S + (u : ?X a fresh witness root at layer i; hypothesis witEq(u, q)) ⊢ χ @ i`
    infer `S ⊢ χ @ i`, where `q` is any witness at layer `i` of content type `X` and `χ` does not
    mention `u`.  (`witEq(u, q)`: the two are present together, with `≡` contents, the formula
    `Leibniz` already uses.)
  * *Why it is needed.*  Objects are named by `∃z.(z ≡ b)`, a theorem, then `∃`-elimination.
    Witnesses cannot be quantified (§12.73), so the theorem cannot be stated; the rule bundles the
    two steps ("let `u` be `q`").
  * *When it is used.*  A witness that depends on a layer kept above the focus, e.g. a back witness
    `x.back` of an `x : ◇X` in the open layer `i+1`, is not visible inside a modal body at `i`
    (§1.4).  Naming it `u`, a witness root of layer `i` itself, lets it go under `□`, and through
    `⇑` back to `i` from inside.  This is how (N◇) is derived.
  * *Sound*: a witness root is a free declaration; interpret `u`'s content as `q`'s (present
    exactly when `q` is, with the same value).  Then `witEq(u, q)` holds, and `χ` does not mention
    `u`.
  * It also serves the presentations' witness roots (v12m's `witAt`).

**3.6 (b) The derived rules: sketches.**  Primitives used:
* `□`-intro/elim, `⇑`-intro/elim, global `⊥` (3.1);
* `∃`, `≡` and Leibniz;
* the `◇⁰` pair and witness naming (3.5);
* for B, two rules of B's edge (below).

The derivations:
* *`K_box`*: `□`-intro; the `□`-hypotheses' bodies are in the new layer's computed context.
* *`K_dia`*: unfold `◇_x = ¬□¬◇⁰_x`.  Refute `□¬◇⁰_x φ` against `◇_x ψ` by proving `□¬◇⁰_x ψ`.
  * `□`-intro; at the new layer `◇⁰`-elim on `◇⁰_x ψ`, with `□_x Δ₂ = □□⁰_x Δ₂` projected and
    read under the opening, and `Δ₁` projected.
  * The given derivation, then `◇⁰`-intro: `◇⁰_x φ` against the projected `¬◇⁰_x φ`.
* *`dia_bot`*: `□`-intro of `¬◇⁰_x ⊥` by `◇⁰`-elim to `⊥`.
* *`dia_opt`, `opt_dia`*: definitional.
* *`up_K`*: `⇑`-elim each hypothesis, the given derivation one layer down (`⇑`'s view *is* the
  layer below with the layer left open, so its deposits are there), then `⇑`-intro.
* *`up_bot`*: `⇑`-elim, global `⊥`.
* *`up_neg`*: `lem` one layer down; `⇑`-intro on each side.
* *U2 (`up_home`)*: `□`-intro, then `⇑`-intro of the hypothesis `ψ` from the layer below.
  `ψ°` is `ψ` (absolute layers).
* *(N) (`up_name`)*: refute `□¬⇑ψ` against `◇⇑ψ`.
  * `□`-intro; assume `⇑ψ`; `⇑`-elim (the new layer stays open, so `b` is a term one layer down);
    name `b` by `∃z.(z ≡ b)`.
  * Rebuild `◇(⇑ψ ∧ ⇑(b ≡ z°))` by `□`-elim of its negation into the still-open layer, where
    `⇑ψ` and `⇑(b ≡ z°)` (by `⇑`-intro) hold.
  * The given derivation then gives `χ`.
* *(N_b) (`up_nameB`)*: as (N), with `∃`-elim of the successor's `n` first.
* *(N◇) (`up_nameW`)*: witness naming (3.5).

*B's edge: two primitives* (B, §1.5 (vii)):
* **B-open**: with `h ≥ 1`, open above the top `h` a layer `≡(h−1)`, the home again along the
  arrow pair reversed.  Sound under weak B: every arrow has its way back.
* **Identification**: the layer `≡(h−1)` and the layer `h−1` are one world.  Its names and facts
  move between them, swapping `box` and `back` relative to layer `h`:
  * roots of `≡(h−1)` become roots of `h−1`;
  * items `u.box` (for `u` at `h`) become the deposits `u.back`;
  * deposits `m.back` at `h` (for `m` at `≡(h−1)`) become items `m.box`.
  
  A formula whose `⇑` escapes from `≡(h−1)` return to `h`, as `⇑` at `h−1` cannot, moves only
  through those deposit/item swaps.

With these:
* *B1 (`B_up`)*: `□χ` at `h`; B-open `≡(h−1)`; `□`-elim; identification down (up-local `χ`, so
  items become back values: `ret χ`); `⇑`-intro.
* *`B_dia`* (`◇□ψ ⊢ ψ`, closed): refute with `¬ψ`.
  * `□`-intro; assume `□ψ`; B-open `≡h`; `□`-elim gives `ψ` there.
  * Identification: closed `ψ` at `h`, against `¬ψ`.
* *`loop`*: B-open `≡(h−1)` at focus `h`.  `Θ` projects, the home's facts hold by
  identification, and the round-trip clauses are the identification's swaps.  Derive `⇑φ` there,
  then `⇑`-elim to `h`.
* *`loopP`*: as `loop`; home terms are available by identification, so no copies are needed.
* *`loop_b`*: inside the refutation of the `◇`:
  * open `x`, B-open `≡h`, `□`-elim, `∃`-elim `m`;
  * identification moves `m` to a home object `o`, and `⇑(m.back ≡ y°)` to `o.box ≡ y`.
* *`D_box`* (D): D-open, `□`-elim of `⊥`, global `⊥`.

**3.8 B's edge, precisely.**
* *Semantics it rests on*: relational frames (D13).  Under B, `wₕ R wₕ₋₁` whenever `wₕ₋₁ R wₕ`, and
  the way back is unique, so B-open's layer is just the related world `wₕ₋₁`.  (Under v12m's arrow
  frames this needed (α′), §12.70 15.)
* **B-open.**  With `h ≥ 1`, open above the top a layer `ℓ ≡ (h−1)`: the world `wₕ₋₁` along
  `(rₕ, aₕ)`.  The stack records the identification (an edge kind with a back-pointer, §12.71 5).
  Read downwards, it closes such a layer without adding `□`, as D does; sound because every path
  has this extension.
* **Its context** has two parts.
  * As a `□`-successor of layer `h`: the computed context, i.e. items `u.box` (= `u` along `rₕ`),
    contents `y.dia`, and the `□`-bodies of `h`'s hypotheses.
  * As the world `wₕ₋₁` itself: layer `h−1`'s names and hypotheses, visible as they are.
  * The two meet in **aliases**: `u.box` and the deposit `u.back` (both `u` along `rₕ`), and
    `y.dia` and the back witness `y.back`.  These are equations of the context (`≡`, and
    `witEq`), true by construction.
* *`⇑` from `ℓ`* goes to layer `h` (its home on the stack), not to `h−2`.  So a formula at `ℓ`
  whose `⇑` escapes to `h` is not a formula of layer `h−1`, and that is the point of having the
  layer.
* **B-merge.**  The additions made at `ℓ` (roots, hypotheses) may be moved to layer `h−1`.
  * Roots are renamed `m ↦ o`, a fresh root of `h−1`, everywhere in the judgment.
  * Deposits `m.back` at layer `h` (`m` along `r` of `ℓ`'s pair, which is `aₕ`) become the items
    `o.box`: `box` and `back` swap.
  * Hypotheses at `ℓ` without escaping `⇑` move to `h−1` renamed.  Those with escapes stay, or
    are first brought down to `h` by `⇑`-elimination.
  * Sound: `ℓ`'s world is `wₕ₋₁` and its objects are `wₕ₋₁`'s, and the renaming preserves every
    value (`m.back = m` along `aₕ = (o).box`).
  * This is the step `loop_b` needs (§3.6).
* So B adds three things to the core:
  * an identified edge kind, with its alias equations;
  * B-open, whose downward reading closes such a layer;
  * B-merge.
  
  (§3.7's "identification" is B's context, with the aliases, plus B-merge.)

**3.9 Soundness of the primitives (sketch).**
* *The judgment's meaning*: `S, h ⊢ φ @ i` holds when, in every model, every path of length `h`
  (with the edge kinds' constraints), and every environment along it satisfying all hypotheses at
  all open layers, `φ` holds at layer `i`.
* *Global `⊥`*: if `⊥` is derivable at some layer, no such environment exists.
* *`⇑`-intro/elim*: `⇑φ` at `i ≥ 1` is `φ` at `i−1` on the same path.
* *`□`-elim*: `□φ` at `wᵢ` covers the path's own pair into `wᵢ₊₁` (any pair, (α′)).
* *`□`-intro*: the premise covers every extension by a pair, and the new layer's hypotheses (the
  `□`-bodies) hold for every pair.
* *D*: every path extends by one pair (seriality, with a way back under B).
* *B-open*: every path extends by its reversed pair.
* *B-merge*: by value preservation (3.8).
* *`◇⁰`*: as v12m's `K_opt` (same world, content present).
* *Witness naming*: by free witness roots (3.5).
* *`→`/`∀`/`∃` and the rest*: layer-local, as now.
* Remaining for the formal proof: the environment's definition along an identified layer
  (aliases as definitional equalities of values), and weakening.

**3.10 (c) The edges for T, 4 and 5, and the strong forms (2026-12-02, paper).**

*A frame axiom gives arrows between worlds of the path; each becomes a way to open a layer, or a
projection, plus aliases.*  Under (α′), `□` at `w` covers every pair (arrow out, arrow back), so a
pair built from existing arrows is always a pair the rules may use.

**T: the identity layer.**
* *T-open*: above the top `h`, open `ℓ ≡ h`, the world `wₕ` along the pair `(refl, refl)`.
* *Context*: as a `□`-successor of `h`, the computed context: items `u.box` (= `u` along `refl`,
  "`u` here"), contents `y.dia` (= `y` along `refl`), and the `□`-bodies of `h`'s hypotheses.
* *Relocation is total here* (unlike B, 3.8), because `ℓ`'s home is `h` itself, the same world,
  and the back arrow is `refl`:
  * items `u.box` become `u.here` at `h`;
  * contents `y.dia` become the identity witness `y.at` at `h`;
  * an escaping `⇑ψ` at `ℓ` becomes `ψ` at `h`;
  * `ℓ`'s roots become roots of `h`.
  
  So T needs no merge rule: a single **T-collapse** moves any judgment at `ℓ` down to `h`.
* *Derived*:
  * `T_box` (`□φ ⊢ φ`): T-open, `□`-elim, collapse; it is v12m's collapse as one relocation.
  * The identity witness kind `◇⁰ᵀ` (3.5): `◇⁰` at `ℓ`, collapsed.
* *Address steps it adds*: `here` (`u : □A` gives `u.here : A`) and `at` (`y : ◇A` gives a witness
  content `y.at : ?A`), both level-preserving, as in v12m.

**4: a projection two layers up, and `keep`.**
* Transitivity: every successor of `wₕ` is a successor of `wₕ₋₁` (by the composite arrow).
* *Projection*: under 4, layer `h`'s computed context also contains, for each `□`-hypothesis `□χ`
  of layer `h−1`, the `□`-hypothesis `□χ⁺` at `h` (K4's `Γ^□ ∪ □Γ^□`).  `χ⁺` reads `h−1`'s
  objects along the composite: `u.box ↦ u.keep.box`.
* *Address step*: `u : □A` at `h−1` gives `u.keep : □A` at `h` (the necessary object restricted
  along `aₕ`), and likewise `x.keep : ◇A` for possible objects.  Its items at `h+1` are `u` along
  the composite.
* *Derived*: `four_box` (`□φ ⊢ □□φ⁺`) and `four_dia` are the projection read as rules.

**5: side layers.**
* Euclidean: for `aₕ : wₕ₋₁ → wₕ` and any `b : wₕ₋₁ → v` there is `s : wₕ → v`.  So every successor
  of `wₕ₋₁` is a successor of `wₕ`.
* *5-open*: above the top `h ≥ 1`, open a **side layer** `ℓ`: a successor `v` of `wₕ₋₁` (along
  `b`), entered from `h` (along `s`, with a way back under (α′)).  Its home on the stack is `h`.
* *Context*: the computed context **from both** layers:
  * as a successor of `h`: items `u.box` of `h`'s objects (along `s`), and `h`'s `□`-bodies;
  * as a successor of `h−1`: **side items** `u.side` of `h−1`'s objects (along `b`), and `h−1`'s
    `□`-bodies.
  * No alias relates `u.box.box` (along `aₕ` then `s`) to `u.side` (along `b`): in arrow frames
    `s ∘ aₕ` need not be `b`.  They are two names for possibly different objects, and that is
    fine.
* *5-`□`-introduction*: from `S + side layer ℓ, h+1 ⊢ φ @ ℓ` infer `S, h ⊢ □φ' @ h−1`.
  * `φ` may mention only `ℓ`'s own names and `h−1`'s side items, not `h`'s items, which mean
    nothing at `h−1`'s other successors.  `φ'` renames side items to `□`-items one layer up.
  * `φ`'s derivation may use `h`'s hypotheses (projected along `s`): every successor of `wₕ₋₁` is a
    successor of `wₕ`.
  * The focus `h` stays open in the conclusion: it was the vantage point, not a closed layer.
* *Derived*:
  * `five_box` (`◇□φ ⊢ □φ`): open the `◇`'s successor `h` with `□φ`, 5-open a side layer, `□`-elim
    gives `φ` there, 5-`□`-intro.
  * `five_dia` (`◇_x φ ⊢ □◇_x φ`): the same through `◇⁰`, the possible object `x` read by its side
    content.
* **The links go.**  v12m's K5 links (`□[d ↦ t] φ`, "with `d` the value `t` moved across") are
  exactly side items: a lower layer's object read at a side layer.  So the 11 link and K5 rules
  (`five_*L`, `link_*`) reduce to side items, 5-open and 5-`□`-intro.  No new former is needed.

**The strong forms: surjectivity, as `∃`-elimination across layers (D3; user, 2026-12-02).**
* *The schema.*  Every strong form says that an **item map along an edge is surjective**: every
  object of the right type over there is the image of an object over here.
* For an edge `e` from layer `j` to layer `k`, with item map `img_e`, the rule is `∃`-elimination
  of the cross-layer existential `∃o:R @ j. img_e(o) ≡ n @ k`:
  > from `S + (a fresh root o : R at layer j; img_e(o) ≡ n at layer k) ⊢ χ @ i` infer
  > `S ⊢ χ @ i` (`χ` not mentioning `o`; `n` a term at `k` of the liftable type).
* The existential relates two layers, so in general it is not a formula of either.  The rule
  bundles its introduction (true by the axiom) with its elimination, as witness naming does for
  witnesses (3.5).

| Strong form | Edge `j → k` | `img_e` | Surjective onto |
|---|---|---|---|
| T (`T_nec`) | identity, `k = j` | `o : □A ↦ o.here` | objects `x : A` at `j` |
| T, weak (`T_dia`) | identity | `y : ◇A ↦ y.at` | present contents at `j` |
| 4 (`keep_lift`) | `□`, `k = j+1` | `o : □A ↦ o.keep` | necessary objects at `j+1` |
| 4, weak | `□` | `x : ◇A ↦ x.keep` | possible objects at `j+1` |
| B | back, `j+1 → j` (the identified layer's arrow in) | `m : □A ↦ m.back` | objects at `j`, per pair (3.11) |
| 5 (`five_gatherL`) | side, `h−1 → ℓ` | `o ↦ o.side` | the side layer's objects (to check with K5) |

* *Direction decides expressibility, not the rule form.*
  * Within a layer (T), the existential is a formula: `∀x∃o:□A.(o.here ≡ x)`.
  * Downwards (B: the preimage at the upper layer, related to the lower one by a deposit), it is
    a formula at the upper layer through `⇑`: `□∃m:□A.⇑(m.back ≡ x°)`.
  * Upwards (4, 5: the preimage at the lower layer of an upper object), it is a formula of no
    layer.  It would need `⇓`, which the language does not have (`feedback_qml_metatheory_
    priorities`).  So the rule form is not a convenience but the only form.
  * The rule form is uniform across all three.
* *Strong B's existing laws* (§12.88 6): rows 1–2 are the uniform version (one carrier at home),
  rows 3–4 per arrow.  Settled in 3.11: the per-arrow form is the right one, and the uniform form
  adds comprehension.
* *Strong D* (`D_ex`, a possible object with a nonempty extent) is existence rather than
  surjectivity, but it has the same shape: `∃`-elimination of a fresh `y : ◇A` at `j` whose content
  is present at a D-opened layer `j+1`.

**3.11 (d) Strong B, and the right form of every strong law (2026-12-02, paper; user: "is this
the *right* strong form?").**

*The pattern, read off v12m's own flag definitions* (`ModalSys`, `QML_v12m_Symbols`).
* Each weak axiom adds a **kind of arrow**: T `refl`, 4 composites, B ways back, 5 sides.  D adds
  existence only.
* Each strong axiom says the **item map along that kind of arrow is surjective**: for necessary
  objects (`XStrong`), or for possible objects, with contents (`XStrongW`).

| Flag | v12m's definition | Per arrow? |
|---|---|---|
| `TStrong` | every object is `u.here` of a necessary `u` | yes (per world) |
| `TStrongW` | every object is a possible object's content here | yes |
| `FourStrong` | along any arrow, every necessary object at the target is the `keep` of one at the source | yes |
| `FourStrongW` | the same for possible objects | yes |
| `FiveStrong` | along any arrow, every necessary object at the target, read along the sides, is one at the source | yes |
| `BStrongW` | along any arrow, some possible object at the source has the arrow in its extent, with any given content at the target | yes |
| `BStrong` | "every object is the **constant** round trip of some carrier" (one carrier at home for every pair) | **no** |
| `DStrongW` | some possible object has a nonempty extent | existence, as D is |

*So `BStrong` is the odd one out, and it is not the right strong form.*
* Its row 1, `∀x.(◇⊤ → ∃c:□□A.□⇑(c.box.back ≡ x))`, chooses **one carrier at home** for every
  pair.
* The per-arrow law is weaker: **every object at the home is the value along the way back of
  some necessary object at the successor**, i.e. `∀x.□∃m:□A.⇑(m.back ≡ x°)`, per pair.
* Row 1 is the per-arrow law plus **comprehension**, twice:
  * across the ways back `r`: one `m` with `m` along `r` equal to `x` for every `r`;
  * across the ways out `b`: one `c` with `c.box = m_b` at every successor.
  
  Each moves an `∃` out of a `□`.  That is the Barcan/comprehension family, which the standing
  decision keeps out of the cube (memory `feedback_qml_cube_vs_barcan`).  Rows 1 and 2 (the two
  "legs") also collapse: a per-arrow law covers every arrow, so legs are not needed.
* **Proposed strong B, the cross-layer `∃`-elimination of 3.10**: at an open successor `j+1` and
  for any `x` at `j`, a fresh `m : □A` at `j+1` with `m.back ≡ x`.  As a formula at home,
  `∀x.□∃m:□A.⇑(m.back ≡ x°)` (downward, so expressible with `⇑`).
* *The same law seen from B's identified layer* (3.8): the way back is the arrow into
  `ℓ ≡ j`, and `m.back` is the item `m.box` there.  So strong B is **"the item map along a way
  back is onto"**, exactly the pattern, with the identified layer as the target.
  * Under B every arrow is a way back for some pair ((α′): `r : v → w` has some `a : w → v`, and
    `(a, r)` is a pair).  So strong B says the necessary objects of an arrow's source cover its
    target.  This is memory `project_qml_b_domains_split`'s "□-BF".
* *Strong B, witnessed* (`BStrongW`): per arrow already.  At an open successor, for any `x` at
  `j`, a fresh `p : ◇A` at `j+1` whose back witness at `j` is present with content `≡ x`.  As a
  formula: `∀x.□∃p:◇A.⇑◇⁰_{p.back}(p.back's content ≡ x)`.  §3.10's earlier `p.here` wording
  was a T-ism, now corrected.
* *What drops out*: the 34 `Back`/`Ret` rules existed to name and manipulate uniform carriers and
  returning possibilities.  With the per-arrow law there are no carriers to name.  The `Opt`-off
  cube keeps them in v12m.

*Every strong law is then one rule shape*: `∃`-elimination of "an object over there is the image
of a fresh object over here along this kind of arrow".
* T, 4, 5: upward or within a layer.  The rule is the only form for 4 and 5.
* B: downward, also a formula through `⇑`.
* D: existence.

*Completeness side.*  A per-arrow law is a **realisation obligation per edge and object**: for
each edge and each home object `x`, a successor object with back value `x`.  The edge theories of
§12.100–12.104 (realisations with pull-backs) discharge exactly such obligations.  The uniform
form needed carriers at home, and the 34-rule apparatus, instead.

*Questions for the user.*
* ~~Q6~~ **Decided (user, 2026-12-02):** per-arrow strong B.  The uniform row-1 law is recorded as
  per-arrow strong B plus comprehension, kept apart from the cube with Barcan.
* ~~Q7~~ **Decided:** D's strong form stays existence (`DStrongW`).

**What is left: the K5/KD5 gap, sharpened.**
* *The calculus side is now clean*: side layers and side items replace links, with no extra
  former.  That was half of what made 5 without 4 hard in v12m (§12.64; memory
  `project_qml_possible_gaps`).
* *Still open*: the canonical model for 5 without 4.  The cluster model of K45 uses 4 (composite
  arrows inside a cluster); without 4, the side arrows `s` are not composites, so the network
  must realise side items as their own commitments.  That is a completeness question, for the
  canonical-model part of the spec (§4), not a calculus question.

**3.7 What (a) and (b) leave.**
* The primitives are settled at 11 for K, `◇⁰` and `⇑` (for B "identification" is made precise in
  3.8 as the identified edge kind with aliases, plus B-merge):
  * `□`-intro/elim, `⇑`-intro/elim, global `⊥`, `◇⁰`-intro/elim, witness naming;
  * D-open (D);
  * B-open and identification (B).
* The 20 derived rules all go through.  The B ones rest entirely on B-open and identification.
* *To check next:*
  * the identification's relocation precisely: which formulas move, and its soundness;
  * soundness of global `⊥`, `⇑`-intro at `h ≥ 1`, D-open and B-open;
  * then (c) T, 4 and 5's edges and (d) strong B.

---

## 4. The canonical model's shape (first pass, 2026-12-02)

**4.1 What completeness is stated for.**
* *Root judgments*: `S, 0 ⊢ φ @ 0`, a bottom layer with its additions, one layer open.  Every
  context is presented by construction (§1.2), so this is "every presented context" with no
  flattening.
* *Every judgment reduces to a root one*, by derived rules:
  * open layers above the focus are packed into `◇∃(their additions)`;
  * deposits the conclusion mentions are first named (`∃z.(z ≡ n.back)`, §1.4);
  * a focus above `0` is brought down by `⇑`/`□`-introduction.

  So v12m's recorded gap, completeness at presented views with `⇑` (cleanup §1), closes as a
  corollary, as §12.71 3 predicted.  *To check*: that the packing is an equivalence at every
  judgment shape.

**4.2 `⇑` in every system; back values only under B.**
* In V13 `⇑` is in the language of every system (D9).  `⇑φ` at layer `j` is `φ` at `wⱼ₋₁`, the
  world the path came from, and needs no arrow back.
* **Deposits** (`n.back`, back witnesses) read along the way back, so they exist **only under B**.
* So without B a formula's `⇑`-parts mention only names of lower layers: they are **rigid**, and
  they pull out of `□`/`◇` by U2 and self-duality (`□(⇑ψ ∨ θ) ⊣⊢ ψ ∨ □θ`).
* Consequence: **without B, world theories suffice**, and the truth lemma's `□` case reduces to
  world theories plus rigid home facts.

**4.3 The canonical frame: a network with one kind of arrow per axiom.**
* *Nodes*: worlds, each with a maximal consistent theory in its flat language (its own roots and
  witness roots), as in G/OB now.
* *Arrows*: the tree's `□` arrows (children, made for `◇`-obligations), plus, per axiom:

| Axiom | Arrows added | Item map to realise |
|---|---|---|
| T | a loop at each node | `here` |
| 4 | composites (the tree's paths) | `keep` |
| B | a way back for each arrow | `back` |
| 5 | a side arrow between any two children of a node | `side` |

* *Strong laws* (D12): one realisation obligation per arrow and object, discharged by the chain
  with pull-backs (§12.104's pattern: a realised root reads as its preimage's tuple).
* *Weak laws* without objects (D, and B's frame condition): the arrows exist.

**4.4 Arrow theories: where mixed information lives.**
* A formula at a two-layer stack `[p, k]` may relate the layers.  Under B, back values of `k`'s
  objects can appear inside `p`'s formulas through `⇑`, under quantifier alternation (§12.99 3).
  Such facts are about **the arrow**, not about either world, so they need a theory of their own.
* *Which arrows need one*: exactly those along which a back value is read.
  * **B**: each tree arrow with its way back.  Its theory lives at the identified stack
    `[p, k, ≡p]`, which contains `[p, k]` (focus at `k`) and the way back (focus at `≡p`).  One
    theory per pair, so coherence is built in (§12.106 1).
  * **5 with B** (KB5 and S5 with `◇⁰`): each side arrow, at its stack `[p, k₁, k₂ side]`.
  * Without B, none (4.2).
* *Invariants*, carried over from D-b′ (§12.100–12.104), now in one calculus:
  * (Refl): every finite part of an arrow theory is possible at its source;
  * the K transfer;
  * `⇑`-agreement;
  * the endpoints' world theories included.

  The conservativity question of §12.106 2 is gone: world theories and arrow theories are
  theories of one calculus at nested contexts.

**4.5 The truth lemma along paths: a gluing lemma (the main new metatheorem).**
* Truth is evaluated along paths of any length.  A formula at focus `i` can reach down by `⇑`
  and up by deposits.
* *Gluing lemma (to prove)*: a formula at a path is decided by the arrow theories of the path's
  consecutive arrows.
* The tool is naming: a deposit two layers up (`m.back.back`) is named at the middle layer
  (`∃y.(y ≡ m.back)`), so every cross-layer dependency becomes adjacent.
* This is §12.100 6's NF₁, now inside the calculus: naming is ordinary `∃`/`≡`, not stand-in
  rules.
* *Risk*: moderate.  It is the stacked form of an argument already checked on paper for single
  edges.

**4.6 The chain.**
* G/OB's fair chain, with arrow theories stored per arrow:
  * births: the `◇`-successor type, from any formula;
  * realisations with pull-backs;
  * re-completion when either end grows;
  * Henkin steps at nodes and at arrows;
  * one realisation step per strong-law obligation.
* §12.105 2's routine part, without the conservativity problem.

**4.7 ⚠ The open question: 5 without 4 (K5, KD5).**
* A side arrow `k₁ → k₂` (both children of `p`) is a genuine third world entered from `k₁`.
* Under B its arrow theory lives at `[p, k₁, k₂ side]`.  Without B, the side item map still has to
  be realised, as a commitment.
* The side layer cannot be identified with `k₂` on the stack (that would need a world name).  So
  the network must choose, for each ordered pair of children, a side commitment consistent with:
  * both world theories;
  * both tree arrows' information (`[p, k₁]`, `[p, k₂]`);
  * the euclidean structure: every pair, at once.
* That is a joint amalgamation over all pairs of siblings.  K45 avoids it, because the side arrows
  are composites inside a cluster.
* *Proposed*: a separate paper check after S0.  The calculus is settled (§3.10), so only the
  model is open, and the rest of the cube does not wait on it.

**4.8 Order.**
1. S0 (K with `◇⁰` and `⇑`): no deposits (no B), so world theories plus rigid pull-out.  The
   deciding prototype.
2. T, D, 4 (projections, loops, `keep`).
3. B: arrow theories at identified stacks, and the gluing lemma.
4. Strong laws, as realisation steps.
5. 5 with 4 (cluster); then the K5/KD5 paper check.
6. `GKN` and the translations (D10).

---

## 5. S0: the Lean types (proposal, 2026-12-02)

S0 is K with `◇⁰` and `⇑`: no T, D, 4, B or 5, so no deposits (no `back`) and no identified
layers (§4.2).  The types are chosen to take the later edge kinds without change of shape.

**5.1 Kept from v12m as they are.**
* `VarType` (`Var`, `𝟙`, `×`, `□`, `◇`), `Signature`, `Func`.  `Ann` is gone (D14).
* Terms' constructors: `var`, `func`, `unit`, `pair`, `boxtm`, and `diatm`, whose body context
  is now "push, then open `x`" (5.4).
* `eqH`/`eqRec` as definitions, with Leibniz (D6).
* Locally nameless binders with a binder depth `d` (`WFF σ Γ d`, slots `bnd d`), so that adding a
  free root never renames a slot (v12m's reason, kept).

**5.2 Names.**
* `Root := ⟨layer : ℕ, name⟩`, `name := free n | bnd d`.  The layer is counted from the bottom
  (§1.3).
* `VarSymb := root r | step v s`, with the steps for S0 being `fst`, `snd`, `box`, `dia`.  `here`,
  `at`, `keep`, `back` and `side` join with T, 4, B and 5, as constructors present from the start
  and gated by the flags, as in v12m.
* An address's layer is its root's layer plus one per `box`/`dia`.

**5.3 Contexts: layers and a focus.**
* `Layer := List Entry`, with `Entry := decl T | wit X`: a free root at type `T`, or a witness root
  with content type `X`.  Names are positional within the layer, as `ctxOfE` does now.
* **`Ctx := ⟨layers : List Layer, focus : ℕ⟩`**, bottom first, `focus < layers.length`, plus two
  scope fields at the focus that formula formers extend:
  * the **slots**: bound variables in scope at each layer;
  * the **openings**: witnesses opened by `◇⁰`, at each layer.
* *Visible addresses* (`Ctx.ref`, computed): at layer `k`,
  * its own entries and slots;
  * items `u.box : A` of addresses `u : □A` visible at `k−1`;
  * contents `y.dia : A` of `y : ◇A` visible at `k−1`, as terms if `y` is opened at `k`, as
    witnesses (`Ctx.wit`) otherwise.

  This is v12m's `boxIn` and `optIn`, iterated from the bottom.
* *The formers' contexts*:
  * `□`'s body: `⟨layers.take (focus+1) ++ [[]], focus+1⟩`, the layers above the focus dropped (a
    modal body never sees them, §1.4);
  * `⇑`'s body: `⟨layers, focus−1⟩`, the layer left kept (it matters under B);
  * `∀`/`∃`: a slot at the focus;
  * `◇⁰_y`: `y` opened at the focus.
* *Weakening*: layer-wise inclusion of entries, the same slots and openings.

**5.4 Formulas.**
* `atom`, `eq` (at `Var`), `top`, `bot`, `and`, `or`, `imp`, `all`, `ex`, `box`, `optx`
  (`◇⁰_y`), `up`.
* Defined: `◇`, `◇_x`, `□_x`, `□⁰`, `≡`.
* Gone from v12m: `dia`, `here`, `back`, `retS`, `retxS`, `link`, `linkx` (§3).

**5.5 Judgments** (as built, `QML_v13_Proof`: hypotheses carry their own context, so `ax` is
membership plus inclusion, and exchange, contraction and weakening of hypotheses are admissible).

* `Proof σ (L : List Layer) (H : Hyps L) (i : ℕ) (φ : WFF σ ⟨L, i⟩ 0)`.
  * `L` is the open layers, so the height is `L.length − 1`.
  * `i` is the focus.
  * `H : List (Σ k, WFF σ ⟨L, k⟩ 0)` holds the hypotheses, each tagged with its layer.
* A hypothesis's type depends on `L` and its own layer, **not on the focus**, so moving the focus
  (`⇑`) leaves `H` unchanged.
* **Hypotheses are explicit only.**  The projected `□`-bodies of §1.2 are reached by
  `□`-elimination into an open layer, so nothing is computed into `H`.
* *The modal rules* (§1.4, 3.1):
  * `□`-intro: `L ++ [[]], H, i+1 ⊢ φ` gives `L, H, i ⊢ □φ`, with `i` the top;
  * `□`-elim: `□φ @ i` gives `φ @ i+1`, with `i+1` open;
  * `⇑`-intro/elim: the focus moves, `L` and `H` unchanged;
  * weakening by open layers above the focus (sound: more layers, more assumptions);
  * global `⊥`;
  * `◇⁰`-intro/elim: the opening at the focus;
  * witness naming.

**5.6 Semantics (relational, D13; as built with D15, `QML_v13_Model`, `QML_v13_Sat`).**
* *Frame*: `W`, `R : W → W → Prop`, an actual world.
* *Carriers* as v12m's, without shapes, `Ind` or root possibilities (cleanup §1, "no shapes, no
  `Ind`"):
  * `Nec A w`, evaluating injectively to sections over the successors;
  * `Pos A w`, evaluating to an extent (a set of successors) with a value at each member;
  * `D w` for `Var`.
* *Environment along `⟨L, i⟩`*: a path `w₀ R w₁ … R wₙ`, and per layer the values of its entries
  and slots and the openings' presence.  Items and contents are computed along `R`.
* *`sat` at the focus*:
  * `□φ`: every `v` with `wᵢ R v`, the path truncated at `i` and extended by `v`;
  * `⇑φ`: focus `i−1`, same path;
  * `◇⁰_y φ`: `y`'s content present at `wᵢ`.

**5.7 Substitution** (built, `QML_v13_Subst`, 2026-12-02).
* *Entries for roots only* (`Subst.root : Root → SubE`).  Items and contents are computed along
  the steps (`Subst.at`, `SubE.proj`), with β at `boxtm` (`u.box ↦ t`) and `diatm` (`y.dia ↦`
  the witness `x.dia` read through `t`).
* *Entries carry their own context*: `ren w | tm Δ₀ T t | body z Δ₀ T b | absent | hide`.  So
  weakening a substitution costs nothing, and a term is weakened once, where it is used
  (`SubE.toVar`).
* ⭐*The invariant* (`SubE.Fits`, `Ctx.At`): the image of an address at layer `j` lives on the
  target's layers up to `j` (`L.take (j+1)`).
  * `□`'s truncation keeps every entry (`Subst.Ok.push`).
  * `⇑` changes nothing: `WFF.subst`'s `up` case is one line.
  * There are no `SubstStack`, homes, `SimHomes`, `UpOK` or `HomesFit`.
  * A deposit (`n.back`, under B) is not truncation-safe, so it is never an image.  This is §1.4's
    "name it first" made structural.
* *Witnesses* (`SubE.FitsW`) go to a witness (`ren z`), a witness read through a body (`body z b`),
  a present value (`tm`) or an absent one (`absent`).  `◇⁰_y` is kept, dropped, or becomes `⊥`
  accordingly.
* *`Ok`* checks the declared roots (`Stack.decl`), the witness roots and the openings.  The heart
  lemma `Subst.Ok.fits` gives every address its fit, and `Ok` passes through `□`, `◇⁰` (witness or
  value), binders (`Subst.under`, with `Stack.BndBelow`) and `⇑`.
* *Instantiation*:
  * `WFF.inst` takes a term of the focus, restricted to the layers up to the focus
    (`Term.restrict`).
  * `WFF.instFree` takes the next free root.
  * Both need `Stack.OpenOk` (every opening is a witness), which `◇⁰` guarantees.
* *Scope*: none (5.15).  K's scope class `KEdges` is gone: one β for terms serves K, T and 4.
* *Relocation* (§1.5 (v)) is a uniform shift of every root's layer (not yet built).

**5.8 Files (namespace `V13`).**

| File | Contents |
|---|---|
| `QML_v13_Symbols` | types, annotations, names, steps |
| `QML_v13_Ctx` | layers, contexts, `ref`/`wit`, formers' contexts, weakening |
| `QML_v13_Terms` | terms |
| `QML_v13_WFF` | formulas |
| `QML_v13_Move` | layer maps, moving terms and formulas |
| `QML_v13_Subst` | substitution, weakening of formulas, instantiation |
| `QML_v13_Model` | frames, carriers, environments |
| `QML_v13_Sat` | `sat` and its laws |
| `QML_v13_SatMove` | moving keeps truth |
| `QML_v13_Cover` | the strong laws of T, D and 4, as data (§5.16) |
| `QML_v13_Proof` | the stacked ND |
| `QML_v13_Soundness` | soundness |
| `QML_v13_EqH`, `EqHRefl`, `EqHSubst`, `LeibnizCases`, … | `≡`, its laws and Leibniz |
| `QML_v13_Pack` | abstraction, packing a finite layer, what a world is asked (§5.16) |
| `QML_v13_World`, `Henkin`, `Child` | worlds, completing layers together, children |
| `QML_v13_CanonObj`, `CanonOps`, `CanonModel`, `Truth`, `Completeness` | the canonical model, completeness |

A fresh `qbuild` target list (`13/Completeness`).

**5.9 Decisions (user, 2026-12-02: all confirmed).**
* **P1** `Ctx` is layers plus a focus (5.3).
* **P1′** A layer's own declarations are a **list** (positional names, lookup computed): "probably
  an improvement on what we have" (5.10).  Supersedes memory `feedback_qml_one_context_map` for
  V13.
* **P2** Roots carry their layer; free names positional within a layer; binders locally nameless
  with depth `d`.
* **P3** Hypotheses explicit and tagged with their layer; `□`-bodies by `□`-elimination, with a
  derived projected axiom.
* **P4** Carriers as v12m's, without shapes, `Ind` and root possibilities.
* **P5** *Environments*: given a path `w₀ R … R wₙ` (one world per open layer), a world-local
  environment at every position, for that layer's own names.
  * Items and contents are computed along `R`.
  * `⇑` keeps the environment.
  * `□` at focus `i` truncates the path at `i` and extends it by a fresh successor, with an empty
    environment there.

**5.10 The user's questions (2026-12-02).**
* *What is data, what is computed.*
  * Data: the fresh objects of each layer (its own entries and slots) and its openings.
  * Computed bottom-up: the items and contents.
* *Lists or functions* (this reverses memory `feedback_qml_one_context_map`'s "contexts stay
  functions" unless the user prefers otherwise; see P1′ below).
  * With a layer as a list, names are **positional**, so they cannot repeat: no `Nodup`
    hypothesis, and a fresh name is the next position.  Lookup is the computed function
    (`Ctx.ref`), which every typing rule uses.  So the list is the presentation and the function
    is computed from it.  That is "one fixed map", list → function, with no second list form
    beside it.
  * *Limits.*  No v12m construction uses an infinite context: the canonical models are staged
    (`WorldLang` stages, entry lists with suffix inclusion, `GGrows`), and a limit theory is a
    directed union of stage theories with every formula at some stage.  Lists keep that pattern
    unchanged.  What is lost is a single infinite context as one object, which nothing used.
  * *The alternative*: a layer's own declarations as a function (`name → Option type`).  Infinite
    layers are then possible, but fresh names need a finite-support hypothesis or a name supply
    (v12m's `Presented.bound`), which is the overhead the list removes.
  * The "arcane" list structures the earlier decision guarded against (`CtxExpr` beside `Ctx`,
    marks, parity) came from having two forms at once.  Here there is one.
* *P3: projected hypotheses as a rule, or computed.*  Both give the same provable judgments.
  * Computed: the axiom rule reads `φ` at layer `i+1` directly from `□φ` at `i`.  It is closest to
    the by-hand picture.
  * As a rule: `□`-elimination does it, and `□`-elim is needed anyway for `□`-formulas that are
    derived rather than assumed, so computing would duplicate it.  The judgment's data is then
    just the list of assumptions, which every other rule (`→`-intro discharging, weakening,
    substitution) edits directly; a computed hypothesis set would have to be recomputed and
    re-proved stable under each of them.
  * Recommended: the rule, with a derived **projected axiom** (`□ⁿφ` assumed at `i` gives `φ` at
    `i+n` when open) so that derivations read as the by-hand ones.
* *Environments: per world, or along paths?*  Per **layer**, each an ordinary environment at its
  world: an environment along `⟨L, i⟩` is a path `w₀ R w₁ … R wₙ` with, at each position `k`, an
  environment `eₖ` **at `wₖ`** for layer `k`'s own names.  So a stacked context is a path through
  worlds, picking up an environment at each, as the user has it.
  * The one refinement is that the environment belongs to the **position**, not the world.  A
    world can occur twice on a path (T's identity layer, B's identified layer), with different
    fresh objects at each occurrence (an `∃`-elimination at `ℓ ≡ h`).  So "one environment per
    world" would be too coarse.
  * Items are computed from `eₖ₋₁` along `R`.

**5.11 `≡` and Leibniz (2026-12-02).**
* *Built*:
  * `WFF.eqH` (`QML_v13_EqH`), as v12m's: `=` at `Var`, `⊤` at `𝟙`, componentwise at products,
    `□(t ≡ s)` at `□A`, and at `◇A` "either content present only if both are, then `≡`".
  * `Proof.eqH_refl`, and `Proof.box_any` (`□`-introduction at any focus).
  * `sat_eqH` (`QML_v13_SemEqH`): `t ≡ s` holds iff the values are equal.  It uses injective
    evaluation.
* *Calculus correction*: the rule `weak` (§5.5's "weakening by open layers above the focus", missed
  in the first build).  Without it `□` could not be introduced below the top of the stack.  It
  carries only the hypotheses that lie within the smaller stack, which keeps it sound.
* *Why Leibniz must be derived proof-theoretically*: the canonical model's truth lemma needs it.
  `∀x:□A. φ(x)` is decided per object, and an object has many naming terms.
* *Plan* (v12m's `Proof.substEqH`, adapted):
  * **Core lemma.** Two substitutions whose entries are provably `≡` send a formula to formulas
    that prove each other, in both directions (so the implication case closes).  The proof is by
    induction on the formula, with the substitutions extended under binders by the identity.
  * **Hypotheses.** The `≡` hypotheses lie within the truncated target stack.  So `□` goes
    through `box_any`, and `⇑` changes nothing (hypotheses are not erased by moving the focus).
  * **Items.** An item's `≡` is derived on demand rather than stored.
    * At `□A`, `box_elim` of `□(a ≡ b)` gives `a ≡ b` at the open layer above.
    * At `◇A`, `◇⁰`-elimination of the `◇` clause opens both witnesses with `≡` contents, which
      is what the `◇⁰_y` case of the induction needs.
  * **Entries.** For the instantiation case only `ren`/`ren` (identical), `tm`/`tm` and
    `body`/`body` pairs arise.  An address entry is η-expanded to a term (`Term.eta`: pairs,
    `boxtm`, `diatm`), so every related pair is a pair of terms.
  * **Base case.** At `Var`, congruence of function applications from primitive `eq_elim`.
  * **Also needed:** `eqH_symm` (the converse direction), η-expansion with its typing and value,
    and the bookkeeping of weakening equalities (`WFF.mono_mono`, `mono_self`, `eqH_mono`).
* *Estimate*: 1.5k–3k lines.  v12m's Leibniz files total about 4–5k, but V13 has no witness
  kinds, no homes and no annotations.
* *Progress (2026-12-02)*:
  * **One instantiation.** `∀`-introduction and `∃`-elimination now instantiate at the
    η-expanded fresh root (`Term.eta`, `WFF.instFresh`; `Term.interp_eta` for soundness), so
    `WFF.inst` is the calculus's only instantiation.  `WFF.instFree` is gone, and with it one of
    v12m's two binder composition lemmas.
  * **Substitution facts.**
    * `Term.subst_diatm` restates `diatm`'s case at any entry equal to `θ.at x`.
    * `Term.subst_mono_id`: the identity on a term's roots leaves it as it was.
    * `WFF.mono_subst`: substituting, then weakening, is substituting into the larger target.
  * **Composition** (`QML_v13_SubstComp`): `WFF.subst_comp`, given "`κ` after `θ`" entry by entry
    (`SubE.Comp`, `Subst.CompOn`), with `◇⁰` handled per kind of entry (`WFF.subst_optx_wit`,
    `_val`, `_absent`).
  * **The binder equation** (`WFF.instFresh_subst`): instantiating at the fresh root after
    substituting under a binder is substituting with the slot sent to the fresh root.
* ⭐*Leibniz done* (2026-12-02): `Proof.leibniz`, from `t ≡ s` and `φ[t]`, `φ[s]`, at every type and
  every judgment context, then `Proof.eqH_symm` and `Proof.eqH_trans` from it.  About 1800 lines,
  no new rule, choice-free.  How it differs from the plan above:
  * ⭐**Truncation at `□`, nowhere else.** `□χ`'s body lives on the layers up to the focus (plus the
    fresh one) by definition, in every system.  So the `□` case proves `□χ₁ → □χ₂` on those layers
    and brings it back, and `⇑` is just one layer down and the induction hypothesis.  (A first
    version, be4123f, truncated at `⇑` instead.  That needed *every* formula to ignore the layers
    above its focus, which B's way back makes false.)
  * **Facts apart from hypotheses.** The relation (`SubstRel E`) lists the `≡` facts in `E`, each
    recorded on the layers it needs.  A `Supply` gives their proofs at the current stack.  v12m's
    `eqHSat` and `boxConjs` are not needed: facts at components and `□`'s values are derived from
    the root's, one elimination per step (`addrFact`).
  * **Facts into `□`** (`Proof.localise`).  A fact recorded on the kept layers becomes a hypothesis
    there at the focus, as `⇑ⁿ` of itself, and its implication is discharged on return.  Facts that
    need a higher layer are forgotten (`Hyp.keep`); nothing under `□` can mention them.
  * **Across the cube** (expected, not built): what changes is `≡`'s elimination along each edge
    (`here`, `keep`, `back`, `side`) in `addrFact`.  `≡` at `◇` is a `□` formula, so it uses the same
    eliminations.  `⇑`, `□`, `◇⁰` and the binders stay as they are.
  * **`◇⁰` at a possible object's content**: `w`'s fact at `◇`, read one layer up (`diaFact`),
    opens both witnesses at once, and one induction hypothesis serves both directions.
  * **Symmetry is a consequence**, not an input: the induction proves both directions together.
  * *Files*: `QML_v13_Derived`, `LeibnizRel`, `LeibnizCong`, `LeibnizCases`,
    `Leibniz`, `EqHSubst` (`Term.subst_eta`, `WFF.subst_eqH`, symmetry, transitivity).

* ⚠ *To check for B* (2026-12-02): §1.4 names a deposit by `∃z(z ≡ n.back)`.  At a type `□A` or
  `◇A` the deposit has no term there: η-expansion puts `n.back.box` inside a `□`, where `n`'s layer
  is not visible.  So the derivation seems to work only at types without `□` or `◇`.  v12m had
  primitive naming rules here ((N), (N◇)); V13 may need one.  Leibniz does not depend on it.

**5.12 ⭐⭐Completeness for S0 (2026-12-02).** K, with or without D, with `◇⁰` and `⇑`, over a countable
signature, at **every** judgment (`Ctx.Wf`: no slots, every opening a witness), whatever its stack
and focus.
* *Theorems* (`QML_v13_Completeness`): `exists_model`, `strong_completeness`, `completeness`,
  `proves_iff` (with soundness), `compactness`.  About 3550 lines in ten files, with no new rule.
* ⭐*Worlds are stacks.*  A world (`World`) is a growing sequence of stacks with a complete Henkin
  theory of its top layer.  Its stack contains its ancestors' layers, so a child already names its
  parent's objects: a parent's `x : □A` is the child's `x.box`.  Nothing has to be chosen, so there is
  no staged network, no commitment and no realisation step, which v12's flat world languages needed.
  (§4's network is not used for S0.)
* *Cut* (`Proof.cutAll`, `QML_v13_Cut`): what follows from provable hypotheses is provable, for
  hypotheses recorded at any layer of any smaller stack.  `weak` is the only case with content, by
  `Proof.localise`.  Everything about theories rests on it (`Holds.cut`).
* *Henkin* (`QML_v13_Henkin`): one layer is completed at a time, those below growing and those above
  kept as they are.  A consistent existential gets a fresh name, and a consistent `◇⁰_y φ` opens `y`.
  A judgment's layers are completed from the bottom, each giving a child of the world before
  (`exists_over`), so judgments with several layers need no packing into root judgments (4.1).
* *Children* (`QML_v13_Child`): `□φ` holds at a world just when `φ` holds at every child;
  `◇⁰_y φ` just when `y` is opened and `φ` holds; `⇑ψ` at a child just when `ψ` holds at the parent.
* *Objects* (`QML_v13_CanonObj`, `CanonModel`): terms up to provable `≡`.  A necessary object delivers
  its body, read in the child's language.  A possible object is present where its witness is opened.
  Injectivity holds because `≡` at `□` and at `◇` is a `□` formula.  Combinators act on terms.
* *Truth* (`QML_v13_Truth`): `Over.truth`, by induction on the formula's size.
* *What B and 5 change* (T and 4: 5.15):
  * a child adds one layer, and every arrow goes up the stack;
  * `WFF.restrict` at `⇑`: a formula of the parent mentions nothing above it.  Under B it may, and
    arrow theories (4.4) are what replaces this.
* *Next*: T and 4, done (5.15).

**5.13 One modal step and layer maps, for the whole cube (2026-12-02; D16, adopted by the user after the
check of B in 5.14).**  Planned so that T, 4 and D share every construction, and B and 5 reuse them.

* *The idea.*  An axiom adds arrows between worlds of the path, and nothing else.  So the only
  question an object can be asked is "what are you at that layer?", when there is an arrow there.
* ⭐*One step for necessary objects, one for possible ones.*  `box` and `dia` carry how many layers up
  they read: `x.box d : A` for `x : □A` at layer `i`, living at layer `i + d`, and `x.dia d` likewise.
  They are typed when the stack has an arrow from layer `i` to layer `i + d`:

  | `d` | arrow | replaces |
  |---|---|---|
  | 1 | always | `box`, `dia` |
  | 0 | T | `here`, `at` |
  | ≥ 2 | 4 | `keep` (below) |

  * `keep` is then not a step.  `x.keep` at the next layer is `boxtm (x.box 2)`.  For possible objects,
    `diatm x t` may be built on an `x` of any layer with an arrow to the new one.
  * *The semantics is already this.*  `Model.stepObj` reads an object at the world of the target
    layer, if that world is accessible; it never looks at which step was used.
* ⭐*Layer maps.*  Moving a formula or term along an arrow reads `□`'s fresh layer `i+1` as layer
  `i+d`, with the layers above it moved along: `ρ(l) = l` for `l ≤ i`, and `l - 1 + d` above.
  * A step from layer `a` to layer `b` becomes one from `ρ a` to `ρ b`.
  * `⇑` at layer `l` becomes `⇑ⁿ` with `n = ρ(l) - ρ(l-1)`.  So an escaping `⇑ψ` becomes `ψ` under T
    and `⇑ⁿψ` under 4: both are the same rule.
  * Roots keep their names, and merged layers cannot clash: slots are numbered by binder depth.
  * *Checked in Lean (scratch)*, for every combination of T and 4: `ρ` is monotone, sends arrows to
    arrows, and passes under `□` unchanged.
* *What each axiom then is*: the set of allowed `d`.  `□`-elimination is one rule: from `□φ` at layer
  `i`, `φ` read at any open layer `i + d` with an arrow.  `□`-introduction is unchanged.
* *Substitution*: the step `box d` into `boxtm t` is `t` moved by `ρ`.  Moving is a renaming, defined
  before substitution, so there is no circularity.  This is v12m's collapse (T) and `keepE` (4) as one
  operation.
* *Completeness*: worlds, the Henkin construction and children stay as they are (§5.12).  Accessibility
  is the tree order the axioms ask for: children, with T also the world itself, with 4 also all
  descendants.  A descendant's stack contains its ancestor's, so it names the ancestor's objects by
  `x.box d`: still nothing to choose.  `□φ` at `w` gives `φ` read at each such world by the one
  elimination rule; the converse needs only children.
  * The truth lemma's measure must count `⇑` second (moving may add `⇑`s, but no other former).
  * So one proof should give K, D, T, K4, KD4 and S4.
* *The models' closure conditions* (D15) gain two generators: reading a necessary object here (T), and
  a necessary (or possible) object as a necessary one of kept objects (4).
* ⚠ *B and 5.*  §5.11's naming problem has a cause: deposits live on layers that `□` drops.  The same
  idea removes deposits.
  * The way back opens a layer **on top**, marked as the same world as layer `k` (3.8's identified
    layer).  Nothing it reads is ever dropped, and `n.box 1` there is the old `n.back`.
  * A name of layer `k` is read there by a step that changes only the layer.  That move is a monotone
    layer map too (checked).
  * The arrows of a stack are then computed from its marks.  For 5 the marked layer is a sibling.
  * ⇑'s body would live on that marked layer under B, so that a formula can mention the successor's
    objects back home.  *Not checked beyond this sketch*: the rules for closing and merging the marked
    layer, and strong B.
* *Cost*: the change touches the files that mention `box`/`dia` steps, mostly substitution, its
  composition laws, the semantics of substitution, Leibniz's address facts and the canonical objects.
  New: layer maps and their laws.  Estimate 1.5k–3k lines changed or added.  `KEdges` splits: the
  lemmas that only need "steps never go down" keep working for T and 4.

**5.14 The check of B and 5 against 5.13 (2026-12-02, paper).**  ⚠ *Superseded by 5.17 (2026-12-03): marked layers have a flaw.*  Question: do numbered steps survive, or
would B force them to be undone?  *They survive.*  B and 5 add marks to layers, and change `⇑`'s body.

* *Marked layers.*  A layer `ℓ` on top may be marked `≡ j`: the same world as the earlier layer `j`.
  `⇑`'s way back from `k+1` is a layer `ℓ ≡ k` on top of `k+1`.  Nothing is ever read from a layer that
  `□` drops, so no deposits, and 1.4's and 3.8's `back` steps go.
* *Arrows are computed from the stack*: the neighbours `m-1 → m`, read between worlds (layers up to
  marks), closed under the system's axioms.  For unmarked stacks this is 5.13's table.
* ⚠ *Two names for one object, and the cure.*  With `ℓ ≡ k` and `x : □Var` at `k-1`, both `x.box 1` at
  `k` and `x.box 3` at `ℓ` would name `x`'s value at that world.  Two conventions leave one name each:
  1. *`box d` goes to the lowest layer of its world at or above `x`'s own layer.*  So `x.box 3` is not
     typed here, but `n.box 1` is, for `n` at `k+1`: the old `n.back`.
  2. *A step `same`, at `Var` only*, reads an object of `k` at `ℓ`.  At other types nothing is needed:
     `x : □A` of layer `k` is `boxtm (x.box …)` at `ℓ`, as with `keep`.

  Without marks every world has one layer, and both conventions are empty.  So T and 4 are unaffected.
* *The naming problem is solved* (5.11's ⚠).  `n.box 1 : □B` at `ℓ` is a term of `ℓ`, and `z : □B` of layer
  `k` is one there too.  `z ≡ n.box 1` is a formula of `ℓ` at every type, and `□` inside it keeps every
  layer it needs.
* *Rules* (each sound by one fact: moving along a layer map keeps truth):
  * **open/close**: above the top `h`, a layer `ℓ ≡ j` may be opened and closed again when there is an
    arrow from `h` to `j` (B), as D opens a new one;
  * **transport**: `ψ` at `j` and `ψ` moved to `ℓ` are interchangeable;
  * **`□`-elimination** is 5.13's one rule, into any open layer with an arrow;
  * **naming**: for a term `t` at `ℓ ≡ k`, a fresh root `z` at layer `k` with `z ≡ t` at `ℓ`.  This replaces
    B-merge (3.8) and v12m's (N), (N◇) and (N_b).  It is primitive: `∃`-introduction gives a name at
    `ℓ`, not at `k`.
* *`φ ⊢ □◇φ`* (`φ` without names of its layer): at `k+1` assume `□¬φ`; open `ℓ ≡ k`; `□`-elimination gives
  `¬φ` at `ℓ`, transport gives `φ` there; `⊥`, close.  ✓
* *Strong B* (Q6's per-arrow law): for `t : A` at `ℓ ≡ k`, a fresh `m : □A` at `k+1` with `m.box 1 ≡ t` at `ℓ`.
  It is the common shape of every strong law, with a formula of `ℓ` as its hypothesis.  ✓
* *5*: a side layer `ℓ` on top of `h`, unmarked, with arrows from `h` and from `h-1`.  Then `side` is
  `box 2` from `h-1`.  5-`□`-introduction closes `ℓ` with the conclusion at `h-1`, by a layer map
  (`h ↦ ℓ`).  ✓
* *`⇑`'s body under B* is on the marked layer, so that a formula can mention the successor's objects back
  home.  Without B it stays at the layer below, as now: the two agree there by transport.  So the code
  should reach `⇑`'s body through one function of the context, to be changed in one place.
* *Substitution*: `boxtm t` for `n` at `k+1`, read at `ℓ`: `t` already lives on `[…, k+1, fresh]`, and `ℓ` is
  that fresh layer.  B needs no new collapse.  Moving an address must re-find the lowest layer of each
  world it passes (convention 1): a function on addresses.
* *Not covered*: completeness for B (arrow theories, 4.4) and for 5 without 4 (4.7).

**D17 (2026-12-02; restricted by D18, 5.15): a possible object is built on a witness.**  `diatm y t`, with `y` a witness of the next layer
and `t` a term there with `y` opened, instead of `diatm x t` with `y = x.dia`.  Under 4 the possible object
may be of any lower layer, and only its witness at the next layer matters.  Substitution then treats
`diatm` exactly as `◇⁰`: both follow the witness's image.

**5.15 T and 4, as built (2026-12-03).**  D16 and D17 are implemented in every file, and ⭐**soundness,
completeness, strong completeness and compactness hold for K, D, T, K4, D4 and S4 by one proof**, at every
judgment, with `◇⁰` and `⇑`.  Sorry-free, and the proof library is free of choice.  Leibniz and the symmetry and
transitivity of `≡` hold for the same systems.

* *Steps and layers*: `box d` and `dia d`, with layers as natural numbers (no step goes down, so the integers
  went).  `ModalSys.arr d` is the one place where T and 4 are read.
* *Layer maps* (`QML_v13_Move`):
  * `ArrMap ρ`: neighbouring layers are sent along an arrow.  That is all the condition needed: every arrow is
    then sent along an arrow, and the condition passes through every former.
  * `Term.move`, `WFF.move`, defined before substitution, with `⇑` becoming `⇑ⁿ`.
  * Laws: an identity map weakens; moving commutes with weakening, `≡`, η-expansion and the combinators;
    moving twice is moving once.  No law for moving past a substitution was needed.
* *The calculus*: `box_elim` takes an arrow `d`.  It is the only rule that T and 4 change (derived:
  `Proof.box_here`, `Proof.box_dup`).
* *The semantics*: `sat_move` (moving keeps truth) is the one new fact.  It gives the rule's soundness and modal β.
* *Models* gained three operations with their laws: `here` (T), `boxDup` and `diaDup` (4), as v12m's `extract`,
  `dup` and `dkeep`.
  `Model.full` (every term has a value) holds for every choice of flags.  A first version had a fourth, `diaHere`;
  D18 removed it.
* *Completeness*: worlds, the Henkin construction and children are untouched.  Accessibility is "`d` children on,
  with an arrow of length `d`" (`World.Desc`, `World.Acc`).  An object is read at a descendant by moving its term.
  The truth lemma's induction counts `⇑` second (`WFF.size`, `WFF.lead`).
* *Against vacuity*: `Model.one` is a model for every choice of flags, so the calculus is consistent
  (`Proof.consistent`), and `proves_iff_S4` is a concrete instance.
* *Left*: completeness assumes B and 5 off (`ModalSys.UpArrows`), in the canonical frame only.  The flags for
  strong axioms had no rules at this point; those of T, D and 4 now do (§5.16).

**D18 (user, 2026-12-03): which objects can be gathered from a family over the accessible worlds.**

* *Necessary objects*: gather a family when **one term names its member at an arbitrary accessible world**.
  That is `boxtm t`.  A description ("the `F` at `v`") is not a term, so gathering by description is
  comprehension, and stays outside the cube.
* *Possible objects*: **redescribe contents, never make a new extent.**  A possible object that a term builds is
  present just where one held here (of the focus or below) is present, among the worlds accessible from here.
  Its content may be any term that uses that one's content.
* *So*:
  * `diaMap` and `strength` change the content and keep the extent.  4's `diaDup` keeps it, seen from a later
    world.
  * Two unrelated possible objects are not paired: the overlap of their extents would be new.  This is the
    reason behind "joint possibility goes through pairing".
  * `□◇A → ◇A` under T (present at `v` where `x(v)` is present at `v`) is not built.  D17's first version
    allowed it, by letting a possible object be built on any witness of the next layer.  The analogy with
    `□□A → □A` fails: a necessary object is present everywhere, so gathering one makes no extent.
* *In the syntax*: `diatm y t` needs `Ctx.Poss`: `y` is the content, one layer up, of a possible object of the
  focus or below.  Moving and substitution keep this (`Ctx.Moves.poss`, `Subst.wIdx_poss`).  Formulas are not
  restricted: `◇⁰` may speak of any witness.
* *As a theorem*: `Term.extent_held`.
* *B and 5* must keep it.  Their marked and side layers name more possible objects, so the question to ask there
  is which of them count as held here.

**5.16 The strong forms of T, D and 4 (2026-12-03, paper pass; built the same day, see "As built" at the end).**  D12 and 3.10 fix what they say.  This
checks the rules, the models and completeness in the layers as built.  *It goes through*, with one rule shape, one
axiom, and one change to the Henkin construction.

* *What they say* (worlds; frames are relational):

| Flag | Law | New extents (D18)? |
|---|---|---|
| `TStrong` | every object at `w` is the value at `w` of a necessary object of `w` | no |
| `TStrongW` | every object at `w` is the content at `w` of a possible object of `w` | yes: one containing `w` |
| `FourStrong` | if `w → v`, every necessary object of `v` is one of `w`, kept at `v` | no |
| `FourStrongW` | if `w → v`, every possible object of `v` is one of `w`, kept at `v` | yes: at `w` |
| `DStrongW` | some possible object of `w` has a nonempty extent | yes |

  * D18 governs what *terms* build.  These are existence axioms, so they may go beyond it, and the last column
    says which do.  Each is per world or per arrow, never uniform in the arrow, so none is comprehension.
* ⭐*One rule for T and 4*, `cover`: `∃`-elimination of "`n`, at layer `i + d`, comes from a fresh `o` at layer `i`".
  > from a proof of `χ @ i` with a fresh root `o : T` at `i` and the hypothesis `o ⇝ n @ i+d`, infer `χ @ i`.

| | `d` | `o` | `n` | `o ⇝ n` |
|---|---|---|---|---|
| `TStrong` | 0 | `□A` | any `A` | `o.box 0 ≡ n` |
| `TStrongW` | 0 | `◇A` | any `A` | `◇⁰_{o.dia 0}(o.dia 0 ≡ n)` |
| `FourStrong` | 1 | `□A` | `□A` | `boxtm (o.box 2) ≡ n` |
| `FourStrongW` | 1 | `◇A` | `◇A` | `diatm (o.dia 2) (o.dia 2) ≡ n` |

  * For T it is also a formula of the layer, `∃o. o ⇝ n`.  For 4 it is a formula of no layer (3.10), so the rule is
    the only form.
  * Longer arrows follow: lift one layer at a time.
  * Strong B has the same shape, with a marked layer as the target and `n` of any type (5.14).
* *Strong D* stays a closed axiom: `∃x:◇𝟙. ◇◇⁰_{x.dia 1} ⊤`.
* *Derived*: `DStrongW` gives D's rule (`D_open`).  `TStrongW` gives `DStrongW`: if `x`'s content is present here and
  `□¬◇⁰_{x.dia 1} ⊤` held, T would read it here.
* *Soundness*: one law on models per row, each read off at the rule.  No new term former, so `Comb`, `Model.full`
  and Leibniz do not change.  `Model.one` satisfies all five laws.

*Completeness.*
* *T and D cost nothing.*  They are formulas of one layer, so every world's theory has them, and the Henkin
  construction names the `o`.
* *4: the difficulty.*  The law asks for a name **in the parent**.  A necessary object `n` of a child `v` must be the
  `keep` of some object that `w` already has.  `w` cannot be given a new name for it, because `w` has other children
  and its theory is finished.
* ⭐*The answer: the parent already has one.*
  1. While `v` is being built, what is known of it beyond `w`'s theory is finite: some names `r⃗`, some witnesses
     opened, and a formula `F`.
  2. Suppose no name `t` of `w` could be added as `keep t ≡ n`.  For each such `t`, `w` then proves
     `□(∀r⃗. F → ¬ keep t ≡ n)`, with `□⁰` for each opened witness.
  3. So `w` proves this for all `o : □A`.  Otherwise its Henkin property would name a counterexample.
  4. Then it holds for a fresh `o`, and `cover` refutes `F`, which is a contradiction.
  * This needs **packing**: the finite part of `v` as one formula of `w`.  The opened witnesses come off first, last
    opened first, and then the names.  It needs one new tool, abstracting a free root into a slot (a substitution).
    Substituting `t` into the packed formula is avoided by assuming `o ≡ t` and using Leibniz.
* ⚠*What has to change: the layers of a judgment.*  They are now completed one at a time, from the bottom
  (`exists_over`).  Under strong 4 that fails for an infinite set `S`.  `S` may say infinitely much about an object
  `c` of layer 1, which rules out every name of layer 0 one by one, and packing needs a finite part.
  * *Fix*: complete **all the layers of the judgment together**.  A `cover` step then adds its fresh `o` to the lower
    layer, which is still growing, and the rule itself says this is consistent.  The worlds are the truncations.
  * This also simplifies: `exists_over`'s induction over the layers goes, and one construction serves a judgment's
    layers and a child's single layer.
* *Where the law lives in the canonical frame*: accessibility is a relation between all worlds, so being a child must
  include it: `World.Child` gains "every liftable object of `v` is the `keep` of one of `w`".  Longer arrows compose.
* *The rest of completeness* (objects, the model, truth) does not change, beyond reading off the five laws.

*Work*: `cover`, strong D, the laws and soundness, about 250 lines; completing the layers together, about 400
changed; packing and the child's `cover` step, about 400; the canonical laws, about 150.  Order: the rules and
soundness; T and D complete; the joint completion, which is an improvement with or without 4; then 4.

*Not covered*: strong 5 and strong B, which wait for side and marked layers.

⭐⭐**As built (2026-12-03).**  Soundness, completeness, strong completeness and compactness hold for **every choice of
T, D and 4 and of their strong forms**, at every judgment, by the same one proof.  `proves_iff_S4Strong` is the
instance with all of them on, and `Model.one` still shows that nothing is vacuous.  The paper pass was right about the
rule and about packing.  Four things came out better or different.

* *Strong D is a fifth row of `cover`*, not an axiom: `Cover.dExt`, with `d = 0`, `o : ◇𝟙`, and for `o ⇝ n` the
  formula `◇◇⁰_{o.dia 1} ⊤` (`n : 𝟙` says nothing).  So the five strong laws are one rule, `Proof.cover`, over one
  list of laws, `Cover d T U` (`QML_v13_Cover`).
* *The laws are a property of each world* (`World.cover`), and `World.Child` did not change.  The fresh `o` is a name
  of the world's own stack, which has all its ancestors' layers.  So "some object of the parent" is an address of the
  child's language at the layer below, and `Child.down` types it in the parent.
* *A world answers its children while it is being built.*  The paper pass had the finished parent find an `o` by its
  Henkin property and then substituted it into the packed formula.  As built, the request is handled when the parent
  is built, at its current stage: the question "may `n` of this finite child stage come from a name of mine?" is one
  formula `∃x φ` (`exists_request`).
  * If it is consistent, it is added with a fresh name, and that name is the answer.
  * If not, its negation holds, and by `cover` the child stage is inconsistent already.
  * The result is `World.sat`, and a child's construction rests on it (`World.Partial.low`).  No name of one world is
    ever substituted for a name of another, so the step with `o ≡ t` and Leibniz was not needed.
* *The layers of a judgment are completed together* (`exists_worlds`), and a child is the same construction with one
  layer over a base.  `exists_over` is gone.  What a construction keeps on the way is a parameter (`Inv`): nothing for
  a judgment; for a child, "one built layer, and finitely many formulas more than the parent's".

*The canonical laws* (`QML_v13_CanonModel`): T's and D's come from `World.cover` at the world itself.  4's comes from it
at a child, and then along any arrow one child at a time (`Desc.exists_fBox`, `Desc.exists_fDia`).

*New extents*: `tDia`, `fDia` and `dExt` assert possible objects whose extents are new, as the table says.  They are
assumptions on models (`Model.tDia`, …), never operations on terms, so D18 stands.

*New tools worth knowing for B and 5*: `WFF.abs` with `Proof.abs_iff` (a free root made into a slot), `pack` (a finite
layer packed into the layer below), and `World.sat` (a world anticipates finite requests from above).  Strong B will
ask a world for an object of a *marked* layer, which has the same shape.

*Not proved as derived rules*: that `DStrongW` gives `D_open`, and that `TStrongW` gives `DStrongW` (both above).

**5.17 B on paper, and with it 5 (2026-12-03, paper; adopted by the user, being built).**  Two findings.  5.14's marked
layers do not work as they stand.  A simpler change to the core does, and it covers B, 5, K5/KD5 and every strong form by
one completeness proof.

*What is wrong with marked layers (5.14).*
* ⚠ *`⇑` from a marked layer.*  Let the path be `u, w, v`, with `ℓ ≡ w` on top of `v`.
  * If `ℓ` was opened to read `□φ` at `v`, then `⇑` inside `φ` must go to `v`.
  * If `ℓ` was opened as the home of `v` (the body of a `⇑` at `v`), then `⇑` there must go to `u`.

  So a layer's mark does not say where `⇑` goes.  It would have to be stored as well.
* ⚠ *Completeness.*  From `ℓ ≡ w`, `□` reaches the other children of `w`.  So one formula can relate the objects of two
  children, and a child's theory speaks only of itself and its ancestors.  This is 4.5's gluing lemma, which was never
  proved.
* Both have one cause.  A layer stands for two things at once: **a world**, with its names, and **a visit** to it, which
  is what `⇑` undoes.  On a stack without B the two coincide.

⭐*The proposal: a tree, and a stack that is a walk in it* (form due to the user, 2026-12-03, who does not want world
names anywhere in the syntax, contexts included).  A first version had a set of open worlds, each named and pointing to
its parent.  Now a context has
1. a **tree of layers**.  Each node has its own names and openings, as a layer has now.  A node has no name: it is
   *where it is*, the branches taken from the root (as `Tree` and `Lab` in `GKN`).
2. a **stack**, which is a walk in the tree.  Each layer of the stack records the **move** that led to it.  The focus is where
   the walk ends.

| Move | Axiom |
|---|---|
| up a branch | always |
| stay | T |
| up several branches | 4 |
| down | B |
| down and up another branch (over to a sibling) | 5 |

  Each system has the moves these generate.  E.g. with 5 alone, every node above the root can move to every node above the
  root (itself included), and the root only to its children.  On a stack with upward moves only, the walk is a path from
  the root, and everything is as now.

* *Formulas do not change*: `□`, `◇⁰`, `⇑`, `∀`, `∃`, `=`, atoms, connectives.  No world names, no `@`, no `⇓`.
  * `□φ`: `φ` after a move up a new branch.  **Nothing is dropped.**
  * ⭐`⇑φ`: `φ` with the **last move undone**, whatever it was.  After moving down from `v` to `w`, `⇑` is back at `v`.  After moving
    up from `u` to `w`, it is back at `u`.  This is the distinction that marked layers lacked.
* *Names*: for `x : □A` at one node and a move from it, `x.box` along the move is `x`'s value there.  This is D16's `box d` with
  more moves than "up `d`".  B's back value is `n.box↓`, and 5's side value is `n.box` over to a sibling.  There are no deposits,
  no `back` steps and no `same` step, and each object of a node has the one name there.
* *Two kinds of branch*: those a proof has opened at a node, numbered in order, as names are; and the one that a formula's own
  `□` opens, marked by how deeply nested that `□` is, as a quantifier's slot is.  So opening more branches in a proof renames
  nothing inside formulas.  (Truncation at `□` was the other way to get this, and is what made names disappear.)
* *In Lean* a stack layer stores its position in the tree, and the move is read off two positions: the same data.  Below,
  a *world* is a node of the tree, a *history* is the stack's list of positions, and `x.box[l]` is the value along the move
  to the position `l`.
* ⭐*Reading `□`'s body along a move* grafts its branch, with everything above it, at the target.  Checked in Lean: every edge
  goes to an allowed move (`graft_edge`, scratch, choice-free).
* *A gain*: whether a move is allowed follows from the shape of the tree alone.  No node stores its parent.
* *Names belong to the node, the route to the stack* (agreed with the user, 2026-12-03).  A formula's own `□` always opens a new
  node with an empty environment, even if a model sends it to a world visited before.  A move to a node that is already
  open shares that node's names.  Two visits to one node differ only in what `⇑` undoes.
* *Why a list is enough without B and 5*: every move goes up or stays, so nothing read in one branch comes from another, and
  a branch that is left can be forgotten.  With B or 5 names pass between branches.  The walk is needed for `⇑` alone, and
  it does not determine the tree: the hypotheses and the conclusion each have their own walk in one shared tree.

*The rules.*
* **`□`-introduction**: a fresh branch at the focus, and `φ` after moving up it.  It may be used at any focus, with any other
  worlds open.
* ⭐**`□`-elimination**: from `□φ` at history `h` and an allowed move from its end to `l`, `φ` at `h·l`, with `□`'s branch
  grafted at `l`.  This is the only rule that T, B, 4 and 5 change.
  * `⇑` needs no care: at `h·l` it goes back to `h`, where `□φ` was.  Under T and 4 it stays one `⇑` instead of `⇑ⁿ`, so
    `WFF.raise` goes.
* **`⇑`**: `φ` at `h` and `⇑φ` at `h·l` are interchangeable, as now.
* **D**: a fresh world opened from any open world.
* *Hypotheses* are usable at any longer history with the same end.  So a formula that does not look back past its own
  world holds at one visit just when it holds at another.
  * For a derived fact this needs excluded middle and global `⊥`, and no new rule: assume `¬φ` at the short history; it
    holds at the long one too.
* *Strong laws*: the one rule `cover`, now for any arrow `i → l`.

| Law | Given | Fresh | With |
|---|---|---|---|
| T | `n : A` at `i` | `o : □A` at `i` | `o.box[i] ≡ n` at `i` |
| B | `n : A` at `i` | `o : □A` at `l` | `o.box[i] ≡ n` at `i` |
| 4 | `n : □A` at `l` | `o : □A` at `i` | `□_b(o.box[b] ≡ n.box[b])` at `l` |
| 5 | `n : □A` at `l` | `o : □A` at `i` | `□_b(o.box[b] ≡ n.box[b])` at `i` |

  with the witnessed rows alike, and D as now.

*Examples.*
* *B*, `φ ⊢ □◇φ` (`φ` closed): at `[w]` assume `φ`.  Open `v`.  Assume `□¬φ` at `[w,v]`.  `v → w` gives `¬φ` at `[w,v,w]`, and the
  hypothesis gives `φ` there.  ✓
* *5*, `◇φ ⊢ □◇φ`: open `v`, and assume `□¬φ` at `[w,v]`.  Open `x` from `w`.  `v → x` gives `¬φ` at `[w,v,x]`, so at `[w,x]`.  `□`-introduction
  closes `x` with `v` still open: `□¬φ` at `[w]`.  ✓
* *Strong B as a formula*, `∀x.□∃m:□A.⇑(m.box ≡ x)`: open `v`; the rule gives `m` at `v` with `m.box[w] ≡ x` at `[w]`; then
  `⇑`-introduction and `∃`-introduction.  ✓  So `⇑` can speak of what a successor's objects are back home, as wanted.
* *Naming* (5.11's ⚠): `∃z.(z ≡ n.box[w])` at `w` holds at every type, by `≡`-reflexivity.  At `□A` the term is
  `boxtm (n.box[w].box[c])`, and `n`'s world is still open there.  ✓  So (N), (N◇), (N_b) and B-merge are all derived.

*Terms build no new objects under B.*  A world bound by `boxtm` or `diatm` is **frozen**: arrows go into it, and none out
of it to older worlds.  Otherwise `boxtm (y.box[c].box[w].box[c])` would be an operation no model has.
* ⭐*Checked in Lean* (scratch, about 100 lines, no axioms used):
  * computed arrows hold in every frame of the system;
  * a map sending edges to arrows, and unfrozen worlds to unfrozen ones, sends arrows to arrows;
  * `□`'s body read along any arrow is such a map;
  * with 4 and 5 off, only the objects of `w` itself can be read in a frozen world over `w`.
* So B adds no combinator to models.  4 keeps its two.  5 adds one for necessary objects and one for possible ones: at `w → i`, an
  object of `i` read at the successors of `w`.
* *D18 for B and 5*: `diatm` is built on the content, at the frozen world, of a possible object that an open world holds.
  B changes nothing.  Under 5 that may be a sibling's, and the new object is present just where it is, among the worlds
  accessible from here.

⭐⭐*Completeness: one tree of worlds, completed all at once.*
1. Start from the judgment's open worlds and a consistent set of formulas at them.
2. Run through all formulas at all histories.  Add each one that is consistent, with
   * a fresh name for `∃`, and the witness opened for `◇⁰`, as now;
   * ⭐a **fresh world** for `¬□φ`, with `¬φ` there.  This is consistent by `□`-introduction.

   Run through the strong laws too (a fresh name, by `cover`), and with D open a world from every world.
3. The limit has infinitely many open worlds, with one complete theory of them all.  These *are* the canonical model's
   worlds, and accessibility is the computed arrows.  So the frame conditions hold by definition.
4. The objects of a world are the terms there, up to provable `≡`.  Every world is still being built while any other is, so
   no law has to be anticipated: `World.sat`, packing and `World.Child` go.
5. *Truth*: `φ` holds at a history just when it is in the theory there.  For `□φ` at `h`: an arrow to `l` gives `φ` at `h·l` by
   `□`-elimination, and a false `□φ` has its fresh world.  There is one environment throughout (`Over` and its
   extensions go).

* Two children are never glued, because they are completed in one theory.
* *Nothing here depends on the axioms.*  So B, 5 **without 4** (K5 and KD5, v12m's recorded gap), KB5 with strong B (the other one), and
  every strong form are the same proof.  `ModalSys.UpArrows` goes.  This is the completeness of prefixed tableaux
  (Fitting) and nested sequents, with names.

*What changes in the code.*
* *Rewritten*: a layer's number becomes a position in the tree; contexts get the tree and the walk; a step carries a move;
  typing asks that the move is allowed.  This touches `Symbols` to `Subst`, the `sat` files, `Full` and `Leibniz`.
  Their arguments stay, and several get shorter: numbered steps, `⇑ⁿ`, truncation (`Restrict`, `Hyp.keep`, `localise`
  in Leibniz's `□` case) go.
* *Replaced*: `Pack`, `World`, `Henkin`, `Child`, and most of `Truth` (about 3 100 lines), by one Henkin construction and a
  short truth lemma.
* *Estimate*: 6 000–9 000 lines touched, and a total below today's 16 000.  B and 5 are then finished, strong forms included.
* *Order*: positions, moves, contexts and terms; moving and substitution; semantics and soundness for every
  axiom; Leibniz; the Henkin construction and truth.
* *For `GKN` (D10)*: its sequents are trees of nodes already, so the translations should get closer.

*Risks.*
1. The refactor's size.  Its substitution files are the delicate part.  Histories and arrows enter them only through
   maps of worlds, which 5.13 already introduced.
2. *Not checked*: compiling terms to combinators (`Model.full`) under 5, where a frozen world reads objects of several
   worlds.  The Lean scratch gives which ones, and one step along an arrow at a time should suffice.
3. *Not checked*: cut-freeness or interpolation for the new form.

*Alternatives considered.*
* *`@`, jumping to a world of the history.*  It also works.  It is excluded by the standing decision on world names, and
  the history makes it unnecessary.
* *Marked layers with a home stored on each.*  This amounts to a history, but keeps two names per object and the gluing
  problem.
* *No back values in the language* (`⇑`'s body may not mention the successor's objects).  Then `⇑ψ` under a `□` never varies, so
  it can always be pulled out by cases, and `⇑` adds nothing to the language.  That is already so for V13 as built,
  without B.

*Questions for the user.*
* **Q8.**  Adopt the tree with a walk as the core?  (The user prefers this form to named worlds, 2026-12-03; the go-ahead to
  build is still open.)  It revises D5 (the stack) and 1.4 (`□`-introduction at the top only), and
  it replaces 3.8, 4.3–4.7 and 5.14.
* **Q9.**  Build it before anything else for B?  Recommended: B by any other route would be thrown away when 5 comes.

*Decisions while building (user, 2026-12-03).*
* *Branches are plain numbers*: a new branch, opened by a formula's `□` or by a proof, gets the number of branches the
  context has opened so far (`bd`), so it is new everywhere.  The earlier split into "opened by a proof" and "opened by
  `□` at depth `d`" went.  Weakening into a context with more branches renumbers a formula's own (`Term.wk`, `WFF.wk`).
* *The tree carries no system*: it records how places were introduced (up-a-branch edges only).  The axioms act only on
  the computed moves (`Tree.Arrow`: up a branch, closed under T, B, 4, 5).  A term's own branch is frozen: moves go in,
  none come out to older positions.
* *A walk is a walk*: consecutive positions of a context's route are one allowed move apart, as a field of `Ctx`, not a
  metatheorem, so every context a user can write is a genuine walk.  Every former keeps it (moves are monotone in the
  tree and preserved by maps of positions; `⇑` drops the last move).  Soundness and completeness do not need it.
* *`□`-introduction's new branch is new for the hypotheses too*: no side condition is needed.  Soundness carries the
  invariant that the hypotheses' trees lie within the conclusion's (`Proof.sound`'s premise), so they cannot mention
  the new branch (checked 2026-12-03 while building soundness; the eigenvariable condition proposed earlier is not
  added).
* *Two-premise rules* take one context, walk included.  Facts from other contexts are moved first: `use` (a larger
  tree), `reroute` (a formula without `⇑`, another visit), `cutAt` (another place, by excluded middle and global `⊥`).

⭐*Metatheorem to prove: linear trees suffice for K, D, T and 4* (user, 2026-12-03).  Without B and 5 every move goes up,
so a walk climbs one path, and a formula at it mentions only positions on that path.  So for a judgment whose conclusion
and hypotheses lie on one path, the tree calculus proves it just when the stacked calculus does (the tree calculus is a
conservative extension).  In practice: for those systems one need only think about linear trees, which keeps proofs by
hand simple.
* *Planned route, semantic*: soundness of the tree calculus and completeness of the stacked one (already proved for K,
  D, T, 4 and their strong forms), and the converse direction directly.
* *Alternative, syntactic*: prune a proof by induction.  Side branches (from `□`-introduction, D, or a contradiction
  carried by global `⊥`) become the stacked calculus's "cut the stack back to `w` and push a fresh layer".
* Fails with B or 5: names pass between branches.

*As built (2026-12-04): completeness for every axiom and strong form.*  Soundness, strong completeness, completeness
and compactness hold for every choice of T, D, B, 4, 5 and their strong forms, by one proof, for every judgment
context (`QML_v13_Completeness`: `exists_model`, `strong_completeness`, `completeness`, `proves_iff`, `compactness`;
countable signature).  No rule was added; the proof library (`Proof`, `Derived`, `EqH`, `Leibniz`) stays choice-free.
* *One infinite tree* (`Limit`, `Henkin`, `HenkinChain`).  Stages are contexts with consistent sets of hypotheses;
  each step serves a request (a hypothesis decided, D's new branch, a strong law's fresh root), and a surjection
  `ℕ → Req` serves every request at some stage.  `Holds g S x`: `x` follows from the limit set at some stage.  The
  limit is consistent and complete, and has Henkin witnesses for `∃`, `◇⁰` (opened), `¬□` (a fresh branch), D and
  each strong law (`Henk`).
* *Canonical model* (`CanonObj` … `CanonLaws`).  Worlds are the positions of the limit tree, `R` its moves.  Objects
  at a world are terms of any stage at that position up to provable `≡`.  A necessary object's value at `v` is its
  body read along the move (`boxAt`).  A possible object is present at `v` when its witness, read at `v`, is
  (`◇⁰_y ⊤`), and its content is the body there, with the witness opened (`diaAt`).  Extensionality comes from the
  Henkin `¬□` witness (`nec_ext`, `pos_ext`).  The operations are the combinators on terms (`Comb.tm`, `eval_val`).
  5's side operations read a body along a side move.  The strong laws are the Henkin chain's `cover` facts read as
  equations of values.  No new model operation (D18 holds: `posSide`'s extent is the original's).
* *Truth lemma* (`CanonEnv`, `CanonTruth`).  The canonical environment sends each position to itself and each root
  that is a value in the limit to its address's object.  Every typed address then has its η-expansion's object
  (`get_ref`), and a witness is present just where it is opened at some stage (`get_wit`).  A term's value, along a
  move into a stage, is its moved term's object (`Term.interp_canon`).  `truth`: `sat (env H) φ ↔ Holds ⟨Δ, φ⟩` for
  every context `Δ` of the limit, by induction on a size that moving and instantiating keep (`WFF.sz`).  `□`'s body
  is read along a move to each world (`Ctx.push_moves`); `∀`/`∃` are instantiated at a term for the object or at the
  Henkin witness; `◇⁰` opens at a stage where its witness is opened; `⇑` keeps the environment.
* *What the tree made unnecessary*: `World`, `Child`, `Pack`, the per-layer `sat` of worlds being built and
  `exists_over`.  B needs no machinery of its own (frozen term branches), and 5 needs only its two side operations;
  K5 and KD5, strong forms included, are covered by the same proof.

**5.18 The strong forms by inward maps; strong 5 (D19, 2026-12-04).**

*How it came up.*  v12m's `FiveStrong`, the "gather", says that along `w → v` every necessary object of `v`,
restricted to `w`'s successors, is one of `w` (under 5, `w`'s successors are all `v`'s).  In V13 a term at `w`
writes that restriction, `boxtm (n.box[b])`: the body reads `n` along `v → b`, which 5 gives from `w → v` and
`w → b`.  So every model has it (`necSide`, `posSide`, needed by `Model.full`), and the flag was inert.  The
gather is a map of weak 5, the counterpart of 4's `keep`, and the strong form is its surjectivity.

*The table.*  Read each law inwards, towards an object that exists here:

| Axiom | Propositional law | Read inwards: the map | Its type | Strong form: onto |
|---|---|---|---|---|
| T | `□φ ⊢ φ` | a necessary object's value here | `□A → A` | `TStrong` |
| T | `φ ⊢ ◇φ` (outward: a value does not determine a possible object) | a possible object present here gives its content here | `◇A → A`, where present | `TStrongW` |
| B | `◇□φ ⊢ φ` | a necessary object of `v`, its value back at `w` | `□A → A` along the way back | `BStrong` |
| B | `φ ⊢ □◇φ` (outward) | a possible object of `v` present at `w` gives its content | `◇A → A` along the way back | `BStrongW` |
| 4 | `□φ ⊢ □□φ` | `keep`: a necessary object restricted to `v`'s successors | `□A → □□A` | `FourStrong` |
| 4 | `◇◇φ ⊢ ◇φ` (outward: gluing extents from the successors is undetermined) | `keep` of a possible object here, at each successor; formula level `◇◇_{y.keep}φ → ◇_y φ` | `◇A → □◇A` | `FourStrongW` |
| 5 | `◇□φ ⊢ □φ` | `necSide`: a necessary object of `v` restricted to `w`'s successors | `□A` at `v` `→ □A` | `FiveStrong`: extension |
| 5 | `◇φ ⊢ □◇φ` (outward: extending to `v`'s other successors is undetermined) | `posSide`: a possible object of `v` restricted to `w`'s successors | `◇A` at `v` `→ ◇A` | `FiveStrongW`: extension |
| D | `□φ ⊢ ◇φ`: no map (a term would make a new extent, D18) | — | — | `DStrongW`: existence |

*Types are not formulas*: a type `◇A` allows an empty extent, so the type of a map (`diaDup : ◇A → □◇A`) is not
the propositional law it reads (the formula `◇φ → □◇φ` is 5, not 4).

* Laws ending in a plain `A` (T, B) give value maps; laws ending in a modal type (4, 5) give restrictions.  4
  restricts outwards (`w` to `v`), 5 inwards (`v` to `w`); both strong forms are extension.
* K has no law of this shape, so no strong form; "values onto along every arrow" (a Barcan formula) is not
  excluded on principle, it has no axiom to belong to.
* Laws that K5 derives (`□(□φ → φ)`, `□(φ → □◇φ)`) give maps at reached worlds; whether their onto forms
  follow from the primary ones is still to check.
* The witnessed strong 5 gives de re 5: `∀y:◇A. ◇_y φ → □∃z:◇A. ◇_z φ`.

*Rules: one shape.*  Every row of `Cover` says "`n` at `q` comes from a fresh `o` at the focus `p`".  4 and 5
now share two rows, `liftB` and `liftD`, with the fact `boxtm (o.box) ≡ n` (and the `◇` version) at `q`:
* gated by `ModalSys.lifts`: a move `p → q` under 4 (strong 4), a move `q → p` under 5 (strong 5), as
  `ModalSys.onto` gates T's and B's rows;
* `o` is read one move on up a new branch (`Term.liftB`, `Term.liftD`), by transitivity under 4 and by
  Euclideanness under 5 (`ModalSys.lifts.arrow`).
No `⇑` is needed.  As formulas, the 5 rows read downwards (`∀m:□A. □∃o:□A. ⇑(boxtm (o.box) ≡ m)`), like strong
B; not checked in Lean.

*As built (2026-12-04).*  Flags `FiveStrong` (redefined) and `FiveStrongW` (new).  Model laws `fSide`, `fSideD`
(`necSide`, `posSide` onto), proved in `Model.one` and the canonical model (`Canon.fSide`, `Canon.fSideD`, by
extensionality: values and extents along every move agree).  Soundness: `Term.interp_liftB`,
`Term.interp_liftD`.  Completeness unchanged otherwise.

**5.19 Tree sequents, cut and Craig: paper pass (2026-12-04).**  Nothing built.  v12m's `GKN` (§12.39–12.64 of
`v12-modal-extensions.md`, about 15 000 lines) is the precedent; V13 should need much less, for the reasons in 2.

*1. The calculus.*  A **tree sequent** is a context `C` (its tree is the sequent's tree) and two lists of hypotheses
`⟨Γ, φ⟩`, each with `Γ.In C`: formulas at places of one tree, exactly ND's `Hyp`.  It holds when every environment
fitting the tree satisfies some right formula or fails some left one, each in its own context (`sat` is already
global).  Rules, G3-style (principal formulas kept):
* local rules at any hypothesis's context; eigenvariables (`∀R`, `∃L`) by `addEntry` at its focus, the other
  hypotheses moved onto the larger tree (`Ctx.on`, `WFF.wk`), as ND's `all_intro`;
* `□R`: `□φ` on the right at `Γ` gives `φ` at `Γ.push`, a new branch (numbered by the tree's `bd`, so new
  everywhere);
* `□L`: `□φ` on the left at `Γ` and a move `Γ.focus → l` of the tree give `φ.goto` at `Γ.go l`.  **One rule for
  every axiom**: the moves already close the edges under T, B, 4, 5, where `GKN` needed shifts, collapses and keeps
  per system;
* `◇⁰L` opens the witness in the tree; `◇⁰R` needs it opened (ND's `optx_intro`); `⇑L`, `⇑R` move to `Γ.down`;
* D: a new branch anywhere (`D_open`); the strong laws: ND's `cover`, a left rule adding a fresh root and its fact;
* identity on atoms at one context; `=`: reflexivity on the left and replacement on atoms.

*2. Why this should be cheaper than `GKN`.*  ND is already tree-shaped (hypotheses at any place of the tree,
global `⊥`, `use`, `cutAt`), so the translations are nearly rule for rule:
* *sequent → ND, cut-free:* read `Δ ⇒ Θ` as `Δ, ¬Θ ⊢ ⊥` (global `⊥`).  `□R` becomes `raa` at `Γ.push` and
  `box_intro` (the other hypotheses lie in the smaller tree, as `box_intro` wants), `□L` is `box_elim`, the
  rest are ND's rules.  This direction first: it checks the rule list against ND.
* *ND → sequent, with cut:* every ND rule is a sequent rule plus cuts; `use` is a cut.
* No per-system machinery (`shiftIter`, `collapse`, `keep`, `deepen`): the arrow relation carries the system.

*3. Cut elimination.*  Induction on the cut formula's size, then heights.
* *Easy principal cases:* connectives; `◇⁰` (the witness is opened on both sides, so `◇⁰L`'s opening changes
  nothing, `Ctx.openW_le`); `⇑`.
* *Quantifiers:* replace the eigenvariable by the term: **derivations closed under substitution** (`WFF.subst`
  exists, its derivation-level version does not; it is also metatheory item 3, uniform substitution).
* *`□`:* the left premise has `φ` at a fresh branch `c`, the right uses `φ` at `l` along `p → l`.  Reduce by
  **grafting** `c`'s subtree onto `l` in the left derivation: positions `xs ++ c ↦ xs ++ l`, a map of positions
  (moves exist for terms and formulas, `WFF.move`).  Branch numbers created on one derivation branch are distinct,
  so the graft does not collide with `l`'s own children.  But **roots born at `c` must be renamed** after `l`'s
  (names are positional in a layer), so the graft is a move *and* a substitution: one lemma, derivations closed
  under "substitution along a map of positions".  This is the main cost, as in `GKN` (`GKNSubst`, `GKNRelabel`,
  `GKNDeepen`: about 5 000 lines there).
* *Strong rows:* `cover` only adds a left formula with a fresh root, so cuts permute past it.  Two checks:
  **Leibniz at modal types, cut-free** (`≡` is a defined formula; ND derives Leibniz with `box_elim` and
  `optx_*`, and the sequent calculus must derive or admit it without cut); and **strong 4 or strong 5 with only one
  of its two rows**: v12m's counterexamples (§12.61–62) were for lift rules that replace terms, while V13's rows are
  `∃`-eliminations with an `≡` fact.  The first counterexample becomes cut-free if Leibniz is (it needs
  `boxtm (d.keep) ≡ o.keep`, which the row supplies); the second (§12.62, possibilities over different witnesses)
  must be rechecked.
* *Alternative route, semantic:* prove cut-free completeness directly (a failed proof search gives a Hintikka
  tree, read as a model), which gives cut admissibility without the graft lemma, and is enough for Maehara's
  Craig.  Cost and risk: objects as terms modulo `≡` need a closure of the branch under `≡`, which cut-free search
  does not give for free.  Recommended: the syntactic route, as `GKN` did (a proven path; and derivation-level
  substitution is wanted anyway, item 3).

*4. Craig.*  Maehara per node, as `GK.craig`.
* *Without B and 5* (K, D, T, 4): rules can be ordered so that a node's eigenvariables precede its children's
  use of them, so per-node interpolants bind correctly; expected to go through (`GK.craig` did K, KD, K4, KD4).
  T: v12m's failure (§4 of the metatheory notes) was about `Here` at `◇`-contents; V13 has no `Here`, to recheck.
* *With B:* an object born at a parent **after** a child exists and used in the child (§12.40, case 2) needs a
  binder over both ends; `⇑` is in the language, but the binder needs to return to *that* child (`⇓`).  Case 3
  (two children) is where a Fine-style failure would live.  Open.
* *5, strong 4, strong 5, S5:* expected to fail in the constant-domain cells (Fine 1979; §12.59).

*5. Order and size.*
1. Tree sequents, soundness (from `sat`), sequent → ND for cut-free derivations.  1 000–1 500 lines.
2. ND → sequent with cut.  500–800.
3. Derivations under substitution along maps of positions (with renaming of roots): the core lemma.  2 000–3 500.
4. Cut elimination, K/D/T/4 first, then B, 5, the strong rows.  1 500–2 500.
5. Craig without B and 5, then the open cases.  1 500–2 500.
Total 6 500–10 000.  First risk to settle on paper before step 3: the shape of "substitution along a map of
positions" (one combined map, or a move followed by a substitution), against `WFF.subst` and `WFF.move`.

*Step 1 as built (2026-12-04).*  `QML_v13_Seq` (`Der σ C Δ Θ`, the rules of 1), `QML_v13_SeqND` (`Der.toND`: a
derivation gives `⊥` at `C` from `Δ` and the negated `Θ`; constructive, in the proof library's choice check),
`QML_v13_SeqSound` (`Der.sound`).  Each formula is read on the sequent's tree (`Γ.on C`); a right rule's premise
gives its formula by reductio there (`Proof.posOn`), a left rule's new formula is cut in through `use`
(`Proof.discharge`, `Proof.useOn`).  Two adjustments to the rule list: `refl` carries `Γ.In C`, and `◇⁰R` states its
premise on the tree (`(φ.move …).mono (Ctx.openW_le …)`, ND's `optx_intro`).  About 450 lines.
* *Cut* (user, 2026-12-04): one inductive `Der σ k` with a flag; `cut` needs `k = true`.  `Der σ false` is the
  cut-free calculus, `Der σ true` the standard one; `Der.withCut` embeds the first in the second, step 4 the converse.
* *Order revised: 1, 3, 2, 4, 5.*  ND's `use` (a proof carried into a larger tree) and `bot_elim` between contexts
  that share a tree but not their branch count both need a derivation carried to a larger tree, which renames the
  branches and roots the derivation creates: step 3's lemma.  So step 3 comes before step 2.

*Step 3 on paper (2026-12-04): what carrying a derivation needs.*
* *The uses.*  (a) ND's `use` and cross-context `bot_elim` (step 2): a derivation over `C` carried to a larger
  tree `C'`.  (b) Cut's `□` case (step 4): the fresh branch `c` grafted onto an existing `l`, its layer merged
  into `l`'s.  (c) Cut's `∀`/`∃` cases: an eigenvariable replaced by a term.
* *Fresh roots must be renamed, not only positions.*  A rule that adds a root (`∀R`, `∃L`, `cover`) names it by
  its index in the layer (`addEntry` appends).  Carried to a tree whose layer there has more entries, or merged
  into another layer (b), the root needs a new index.  Maps of positions (`Tree.Moves`) keep names
  (`Layer.Moves`: entries a prefix), and substitutions keep positions (`Subst.On`).  Neither renames, and a move
  followed by a substitution cannot express a merge: the intermediate layer would need both layers' entries as
  prefixes.  Branches need no extra care: a branch is a position, and positions already move.
* *(c) needs no renaming* if the eigenvariable's entry stays in the tree, unused: substitute at a fixed tree
  (`Der.subst`, `Subst.On` with the same tree on both sides, so fresh items coincide), and carry the other cut
  premise to the larger tree with (a).
* *So the core is (a)+(b): maps of trees.*  Two designs:
  * **(M1) Positions and entries.**  A map of trees is `ρ` on positions with an injective renaming of entries
    per position, `ε p : ℕ → ℕ`: a root `⟨p, free n⟩` goes to `⟨ρ p, free (ε p n)⟩`, bound slots keep their
    depth.  `Layer.Moves` asks `ℓ'.entries[ε p n] = ℓ.entries[n]` in place of the prefix.  Today's moves are
    `ε = id` (a prefix gives that), so the existing move machinery is generalised in place, with `ε` defaulting
    to the identity; statements about today's moves stay as they are.  Then `Der.map` carries a derivation
    along a map of trees, extending `ρ` at each new branch and `ε` at each new root.
  * **(M2) Global names.**  Roots named from a counter shared with branches (as `bd`), entries kept by name, not
    position.  Then one renaming of numbers moves branches and roots alike.  It changes `Layer`, `Tree.entry`
    and everything that reads entries, so it is the larger change.
* *Recommendation: (M1).*  It generalises what exists (a move is a map of trees that renames nothing), merges
  layers directly, and leaves the representation alone.  Cost, rough: generalising `MoveBase`/`Move` (about
  1 000 lines touched), `Der.map` (1 000–1 500), `Der.subst` at a fixed tree (800–1 200).

*Step 3, first part as built (2026-12-04).*  Maps of trees: `VarSymb.move ρ ν` renames a root to `⟨ρ r.pos, ν r⟩`
(`ν` defaults to keeping the name, so a move is unchanged definitionally); `Layer.Moves ρ ν p` finds entry `n` at the
name `ν ⟨p, n⟩` gives it (a prefix is the default case, `Layer.entries_of_prefix`); `Tree.Moves`, `View.Moves`,
`Ctx.Moves` take `ν` with a field keeping bound slots' names; `Term.move`, `WFF.move` follow.  Every existing lemma
holds as stated; the structural ones are general in `ν`, with `VarSymb.move_move'`, `Tree.Moves.comp'`,
`View.Moves.comp'` for renamings in turn.  The whole v13 tree builds unchanged.
*Found next:* the quantifier and `=` rules carry `φ.inst t`, so carrying a derivation needs moving to commute with
instantiation, `(φ.inst t).move M = (φ.move (M.bind T)).inst (t.move M)`.  Its inductive form relates a substitution
to a moved one entry by entry, and a term entry `SubE.tm V T t ρ` moved by a renaming map is `t` read along a map
**with a renaming**: so the entries (`SubE.tm`, `SubE.body`) take the optional `ν` too (about 55 places in `Subst`,
`SubstLaws`, `SatSubst`, `LeibRel`).  Then `WFF.move_subst`, `Der.map` (as `Nonempty`: hypotheses correspond
relationally, so nothing is chosen), and `Der.subst`.

*Step 3, second part as built (2026-12-04).*  Entries take `ν` (`SubE.tm V T t ρ ν`, `SubE.body z V T t ρ ν`), and
everything downstream follows; `Term.move_move` and `Term.move_eta` allow a renaming.  New file `QML_v13_MoveSubst`:
* `Term.move_move₂`: two maps of trees in turn are one, for **any** renamings, equal where the source has roots
  (`ν' ⟨ρ r.pos, ν r⟩ = ν'' r` for typed `r`).  Renamings only matter at typed roots: a pushed layer is empty, so
  the position-dependence of a composite renaming at the new branch never shows.
* `SubE.Moved ρ ν e e'`: an entry and its image along a map of trees.  An address goes to the moved address; a
  term entry goes to the **same term moved along some map** `(π, μ)`, the entries' own maps composing to the same
  places and names.  It is closed under steps (`Moved.proj`, the step moved) and so holds at every address once it
  holds at the roots (`Moved.at`); the image's term is the moved term (`Moved.toTerm`) and its witness the moved
  witness (`Moved.wIdx`).  Literal equality of entries would fail: a composite renaming depends on positions, and
  a step into `boxtm` updates the map at the new branch.
* ⭐`WFF.move_subst`: moving commutes with substitution when the roots' entries correspond; ⭐`WFF.move_inst`:
  `(φ.inst t).move M = (φ.move (M.bind T)).inst (t.move M.view)`.  About 450 lines.
* `WFF.move_move₂`, `WFF.move_congr₂` (renamings in formulas); `View.Moves.addEntry` (a new entry on both sides,
  the renaming extended by `View.extName` to send the new root to the new root; `Tree.Moves.congr_name`: only the
  renaming of typed roots matters); ⭐`WFF.move_instFresh`.  About 700 lines in all.

*Found for `Der.map` (2026-12-04, not built).*  A hypothesis's image is a formula moved along the map into **some**
context `Γ₁` (`Γ.Moves ρ Γ₁ ν`, past exactly `Γ.past.map ρ`): carrying a derivation to a larger tree (use (a))
must keep the hypotheses in their own contexts, so images cannot be one canonical context.  Every rule but two
already reads its hypothesis on the sequent's tree (`Γ.on C`), and all images of `Γ` read the same on `C'`.  The two
exceptions compare hypotheses' contexts literally: `ax` (`Γ.Inc Γ'`) and `repl` (both premises at one `Γ`).
**Adopted (user, 2026-12-04), built:** state both on the tree: `ax` from `⟨Γ, φ⟩ ∈ Δ`, `⟨Γ', ψ⟩ ∈ Θ` with `(Γ.on C).Inc (Γ'.on C)` and
`(φ.move _).wk _ = ψ.move _`; `repl` with its second premise at `Γ'`, read on `C` into `Γ`'s reading.  Today's
forms are instances.  Not a new principle: no rule then depends on how a hypothesis's context is presented, only on
its reading on the tree.  Without it `Der.map` fails at `ax` (images' trees are unrelated), and so does cut-free
relocation of hypotheses (the identity axiom at atoms).
As built: `Der.ax` takes `hx`, `hx'`, `h : (Γ.on C hx).Inc (Γ'.on C hx')` and
`e : (φ.wk _).wk h = ψ.wk _`; `Der.repl` takes its second premise `⟨Γ', ψ⟩` with
`h : (Γ'.on C hx').Inc (Γ.on C hx)` and `e : (ψ.wk _).wk h = (φ.inst s).wk _`.  The old forms are `Der.axInc` and
`Der.replSame` (`Ctx.Inc.on`); `Der.toND` follows (`repl` cuts in `φ(s)` first), soundness unchanged.
*The `cover` case* needs `Cover` and `Cover.says` along maps of trees (`ModalSys.onto`'s position conditions, and
`eqH`, `liftB`/`liftD`, `diaX` moved): checked, see below.

*`Der.map` as built (2026-12-04).*  `QML_v13_SeqMap` (in TOP13, about 630 lines; axioms `propext`, `Quot.sound`):
⭐⭐`Der.map`: a derivation of `C ⊢ Δ ⇒ Θ`, a map of trees `C.tree → C'.tree` (`ρ`, `ν`, with `C.sd = C'.sd`) and
images of the hypotheses (`Hyps.Moved`: each hypothesis has an image in the target lists; `Hyp.Moved ρ ν x x'`: a
move `x.1 → x'.1`, the route exactly mapped, `x'.2 = x.2.move N`) give `Nonempty (Der σ k C' Δ' Θ')`.  The map
grows with the derivation: `□R` sends the new branch to the image's (`upd`), `∀R`/`∃L` and `cover` the new root to
the image's (`View.extName`), D the new branch at `p` to the one at `ρ p` (`Tree.Moves.grow`); old hypotheses keep
their images (`Hyps.Moved.congr_pos`, `congr_name`).  `refl` and `cut` need an image of a context not in the lists:
`Ctx.image` (place and route mapped, the image tree).  The strong laws move (`Cover.move`: `onto` only asks
`p = q`, `lifts` asks arrows, which maps keep), and so does what they say (`Cover.says_move`, through `eqH`, `optx`,
`liftB`/`liftD`, `diaX`); the fact's new root goes to the new root (`Cover.fact_moved`).  Tool: `WFF.move_square`
(two routes of moves agree when their composites do).  No rule needed changing beyond `ax`/`repl`.
*Next:* `Der.subst` at a fixed tree (cut's `∀`/`∃` case), then step 2 (ND → sequents with cut), whose `use` is
`Der.map` along an inclusion.

*Found next (2026-12-04, not built).*
* *`Der.subst` is not at a fixed tree.*  Cut's `∀` case ends on the tree without the eigenvariable, and dropping
  its entry renumbers every root born after it.  So `Der.subst` goes between two trees with the same positions:
  the eigenvariable to the term, each later new root to the target's new root (`ren` entries; substitutions
  already keep positions and may rename within a layer).  Every rule whose premise instantiates (`∀L`, `∃R`,
  `repl`) then needs `(φ.inst t).subst θ = (φ.subst (θ.under …)).inst (t.subst θ)`: a substitution **after** one
  with a term entry.  V13 composes substitutions only when the second leaves term entries alone (`SubE.Comp`,
  enough for ND completeness), so a general composition law comes first: a correspondence between `θ₁`'s entries
  and the composite's (a term entry goes to the term substituted), closed under steps, as `SubE.Moved` was for
  moves.  Risk to check on paper: a term entry's own branch (`V.new`) may already be a position of the target
  tree, so moving and substituting must not meet there.  Rough cost 500–900 lines, then `Der.subst` 600–900.
* *Step 2 meets binder depth.*  ND's `bot_elim` passes `⊥` between any two contexts on one tree, even of different
  `sd`; a sequent has one `sd` (a hypothesis is read on the tree only at the sequent's `sd`, `Ctx.In`), so a proof
  through a context of another depth has no direct counterpart.  Every use of `bot_elim` in V13 has equal `sd`
  to hand (`cutAt`'s one caller, `reroute` by `Le`, the Henkin stages by `hsd`), so **proposal:** add
  `Γ'.sd = Γ.sd` to `bot_elim` (about 15 edits: `cutAt`, `Stage.absurd`, `Cons.neg`, soundness, `addHyps`).
  Checked by an experiment that the first breakages are only these; reverted.
  **Decided instead (user, 2026-12-04), built: the counter is the tree's (D20).**  `sd` was only the next
  bound name (bound names are levels, as v12's `WFF σ Γ d`); stored, it let two contexts on one tree disagree
  (e.g. `[w₀ : a, #0 | next #1]` and `[w₀ : a, #0 | next #2]`).  Now `Ctx.sd := Tree.nextSlot` (one more than
  every slot, a fold that an empty new layer leaves alone by definition); the fields `sd` and `slots` are gone
  (`Ctx.slots` a theorem), with `Ctx.sd_bind`, `sd_openW`, `sd_addEntry` where `rfl` no longer reaches.  No rule
  changed; ND's `bot_elim` keeps its form, and contexts on one tree now agree on `sd` by definition.  About
  20 edits outside `Ctx.lean`.

*Step 2 as built (2026-12-04).*  `QML_v13_NDSeq` (in TOP13, about 360 lines): ⭐⭐`Proof.toDer`, an ND proof of
`φ` at `Γ` from `H` gives `Γ ⊢ H ⇒ ⟨Γ, φ⟩` with cut; ⭐⭐`Der.nd_iff`, ND and tree sequents with cut prove the
same (with `Der.toND`).  Introductions are right rules; eliminations a cut on the major premise and a left rule
closed by identity.  Tools: `Der.retree` (weakening and a larger tree: `Der.map` along an inclusion),
`Der.relabelR` (a right formula exchanged for one that reads the same on the tree: cut and identity, which is
where the on-tree `ax` pays), `Der.cutAll` (`use`'s hypotheses cut away).  `bot_elim` needs nothing (contexts on
one tree agree on `sd`, D20); `◇⁰E`'s opened context goes along `y.move id = y` by `Der.map`.  One match over the
27 ND rules, at twice the default heartbeats; `Classical.choice` through `tauto` in list inclusions (metatheory,
outside the proof library).

*`Der.subst` on paper (2026-12-04).*
* *What it is.*  Cut's `∀` case: `C₁ ⊢ Δ ⇒ ψ(c), Θ` with `c` the eigenvariable (`C₁ = (Γ.on C).addEntry`), to
  `C ⊢ Δ ⇒ ψ(s), Θ`.  A substitution `θ` from `C₁`'s tree to `C`'s (same positions): `c ↦ s` (a term entry
  `s.ent`, id-form), the slot entries `ren` themselves, and as the derivation grows, each later new root of the
  source to the target's (`ren`; one index lower at `c`'s position).  Hypotheses relate as for `Der.map`:
  `x ↦ x'` with `θ.OnC x.1 x'.1`, the same route, `x'.2 = x.2.subst θ`.
* *Rule by rule.*  Local rules, `□R` (`Ok.add`), `◇⁰L/R` (`OnC.openW`), D (`Ok.add` at `bd :: p`, both `bd`s
  equal), `⇑`: as `Der.map`, with `WFF.move_subst` where a rule reads on the tree (`inc_on`, `goto`, `mono`): its
  side condition is `SubE.Moved ρ name e e` for `θ`'s entries, true when `ρ` fixes their positions (they live in
  the base target tree; the moves fix it except at new branches, numbered at or above `bd`, so outside it).
  `∀R/∃L`: `θ` extended at the new root (`Ok.declare`), and `instFresh` commutes as `move_instFresh` did.  `cover`:
  `Cover` keeps its positions; `Cover.says` commutes as `says_move` did (`o` a root sent by `ren`).  `ax`/`repl`:
  readings on the tree, as in `Der.map`.
* *The one new law: a substitution after an instantiation.*  `∀L`, `∃R`, `repl` need
  `(φ.inst t).subst θ = (φ.subst (θ.under Γ Δ)).inst (t.subst θ)`.  With `subst_inst` the right side is
  `φ.subst (θ.set slot (t.subst θ).ent)`, so the law is a composition `θ ∘ inst t`.  `SubE.Comp` cannot express it
  (its term entries are untouched by the second substitution).  New relation `SubE.CompT θ e₁ e₃` ("`e₃` is `θ`
  after `e₁`"): `ren w ↦ θ.at w`; `hide ↦ hide`; a term entry `tm V T t ρ ν` ↦ `tm X T (t.subst θ h) ρ ν` with
  `h : θ.On V X`, where `ρ` fixes the base target tree and `ν` keeps the names of `V`'s roots; `body z …` likewise
  with witness `(θ.at z).wIdx`.  Only **id-form** first entries occur (`inst`, `instFresh`: `ρ = id`, `ν = name`,
  `V` the base view), so this suffices; projections keep the form (`ρ` updated only at the term's own new
  branches).  Laws as for `SubE.Moved`: `CompT.proj`, `CompT.at`, `CompT.wIdx`, `CompT.toTerm` (by
  `Term.move_subst`: the use site's two moves are the fits of `e₁` and `e₃`), then `Term/WFF.subst_subst` by
  induction, and `subst_inst'`, `subst_instFresh` as corollaries.
* *The risk checked: the term's own branch.*  A projected term entry moves its own new branch `V.new` to the use
  site's `l`.  `Term.move_subst` then needs `θ`'s entries not to use `V.new`.  They live in the base target tree
  `X`, whose branches are numbered below `X.bd = V.bd` (`Good.boxes`), and `V.new = V.bd :: _` and every deeper own
  branch contain `V.bd`: never positions of `X`.  So no clash; no new invariant.
* *Cost.*  `CompT` and its laws 250–350 lines; `subst_subst` and corollaries 200–300; `Der.subst` 600–800 (as
  `Der.map`, plus `Cover.says_subst`, `Ok` along `addEntry` with the renaming).  About 1 100–1 400.  No rule
  changes; Der.subst is admissibility.

*Composition law as built (2026-12-04).*  `QML_v13_SubstComp` (in TOP13, about 380 lines, axioms `propext`,
`Quot.sound`): `SubE.Moved.refl`, `Subst.Ok.congr`, `SubE.CompT` (with the base trees `L`, `L'` as parameters) and
its laws (`proj`, `at`, `toTerm`, `wIdx`, `set`), `Subst.CompTOn.bind`, ⭐⭐`Term/WFF.subst_subst`, ⭐⭐`WFF.subst_inst'`
(`(φ.inst t).subst κ = (φ.subst (κ.under Γ Δ)).inst (t.subst κ)`).  As on paper; the own-branch argument is
`hX : L'.Has q → X.tree.Has q` with `X.new = V.new` not in `X`.

*Found starting `Der.subst` (2026-12-04, not built).*  The paper pass related hypotheses by `θ.OnC x.1 x'.1`, as
`Der.map` did by moves.  `OnC` needs **equal branch counters** (`V.bd = W.bd`: a substitution keeps positions, so
`□` must open the same branch on both sides).  That fails for `refl` and `cut`: they put a new hypothesis at
**any** context `Γ' ⊆ C`, whose counter may be below `C`'s while its tree holds the eigenvariable; the term `s`
that replaces it lives at a larger tree, numbered past `Γ'.bd`, so no context with `Γ'`'s counter can hold its
image.  `Der.map` escaped this because a move does not fix the counter.  Two ways out:
* **(R) `refl` and `cut` read on the tree**, as every other rule now does: the new hypothesis at `Γ.on C` (`refl`'s
  term there, the cut formula there).  Then every hypothesis a derivation creates lives on its tree (counter
  `C.bd`), and the original ones keep their image (the substitution fixes their roots, `x.2.subst θ = x.2`), so one
  relation (`OnC`, exact) covers all.  Changes: `Seq` (two rules), `withCut`, `toND`, `Der.map` (its `refl`/`cut`
  cases get simpler: no `Ctx.image`), `toDer` (cuts at original contexts go through `Der.map`'s originals-to-readings
  first; `relabelR`, `cutAll`).  About 100–200 lines touched.  Old forms derivable with cut.
* **(T) Two relations**: originals fixed (`x' = x`) or readings (`x'.2 = (x.2.wk).subst θ`), each rule case split.
  No rule change; roughly doubles `Der.subst`'s cases (to 1 200–1 600 lines).
**(R) adopted (user, 2026-12-04), built:** `Der.refl` takes `t` at `Γ.on C hx` and adds `⟨Γ.on C hx, t = t⟩`;
`Der.cut` cuts a formula at `Γ.on C hx`.  `toND` and `Der.map` follow (their cases simpler); `Der.relabelR` and
`Der.cutAll` (NDSeq) first move the original hypothesis to its reading by `Der.map` (`Hyp.Moved.on`), then cut.
Strict build 69/69 green.

*`Der.subst` as built (2026-12-04).*  `QML_v13_SeqSubst` (in TOP13, about 630 lines; axioms `propext`,
`Quot.sound`): ⭐⭐`Der.subst`: a derivation of `C ⊢ Δ ⇒ Θ`, a substitution `θ` with `θ.Ok C.tree C'.tree`, equal
branch counters and `sd`, and images of the hypotheses (`Hyps.Subst`: `θ.OnC x.1 x'.1`, the same route,
`x'.2 = x.2.subst θ _`) give `Nonempty (Der σ k C' Δ' Θ')`.  Each new root of the source goes to the target's
(`Subst.Ok.addEntry`, `θ.set newRoot (.ren newRoot')`); `refl`/`cut` place their image at `Γ.onSk C'` (the place
and route on the target tree).  Tools: `WFF.subst_move_fix` (substitution commutes with a move fixing the
target's entries; `subst_wk` its weakening case), `WFF.subst_instFresh`, `Cover.sk`, `Cover.says_subst`,
`Cover.fact_subst`, `Subst.Ok.opened_wIdx` (an opened witness's image is opened).  With `WFF.subst_inst'`
(SubstComp) this is step 3 complete: derivations carry along maps of trees and along substitutions.
*Next:* step 4, cut elimination.  For the `∀`/`∃` case one more small lemma: a substitution that fixes a
hypothesis's roots leaves it (`x.2.subst θ h = x.2`), so the side hypotheses are their own images.

*Step 4 on paper: cut elimination (2026-12-04).*
* *Statement.*  Cut admissibility: from cut-free `C ⊢ Δ ⇒ x, Θ` and `C ⊢ x, Δ ⇒ Θ`, with `x` at a reading
  `Γ.on C`, a cut-free `C ⊢ Δ ⇒ Θ`.  Then every derivation with cut has a cut-free one, by induction on it.
* *Measure.*  The cut formula's size (`WFF.sz`, unchanged by moves and substitutions), then the sum of the two
  premises' heights.  The calculus is G3 with principal formulas kept, so there is no contraction rule; weakening,
  maps of trees and substitutions must be **height-preserving** (`Der.map`, `Der.subst` return a derivation no
  higher).  Whether `x` is principal is decided classically (metatheory).
* *Non-principal cases.*  Permute the cut into the premise(s), carrying the other derivation to the premise's tree
  (`Der.map` along the inclusion; the cut formula goes to its reading there).  Every rule qualifies, `cover` and D
  included (they only add).
* *Principal cases.*  The kept copy of `x` in the premise is cut first (height), then:
  * `∧ ∨ →`: as usual;
  * `∀`/`∃`: `Der.subst` with `θ = id.set c t.ent` from `(Γ.on C).addEntry` to `C`; the side hypotheses are their
    own images (`θ` fixes their roots), the principal goes to `φ.inst t` (`subst_inst'`, `subst_instFresh`);
    then a cut on `φ.inst t`, smaller;
  * `□`: `Der.map` grafting the new branch `c` onto `l` (`Ctx.push_moves`), the side hypotheses fixed, the
    principal going to `φ.goto`; then a cut on it, smaller;
  * `◇⁰`: the witness is opened on both sides (`◇⁰R` needs it), so `◇⁰L`'s context is the tree already
    (`Ctx.openW_le`): `Der.map` along the inclusion, then a cut on the body;
  * `⇑`: both premises at `Γ.down`; a cut on the body.
* *The obstacle: replacement of arbitrary formulas.*  `repl` replaces in **any** `φ`.  When the cut formula
  `φ(s)` is `repl`'s second premise on the right, the reduction needs `φ(t)` on the right of the left premise: a
  cut on `φ(t)`, of the **same** size, between derivations of unbounded height, so the induction fails.  This is
  why Negri and von Plato restrict replacement to atoms: an atomic cut formula on the right is principal only in
  `ax`, and the case closes by weakening.  **Proposal (A): `repl` on atoms** (`atom` and `eq` bodies), and
  replacement in any formula **derivable without cut**, by induction on `φ`.  The induction is short here: a
  variable of base type at the focus is unreachable under `□` (an address one move on is a necessary object's
  value, a `□`-typed step) and under `⇑` (the past focus), so those bodies do not mention it; the quantifier and
  `◇⁰` cases stay at the focus.  Needs: a lemma that substitution ignores a slot its body cannot reach.  ND's
  `eq_elim` (step 2) then goes through the derived replacement and a cut.  **(B)** keep `repl` general: cut
  elimination fails at this case, and there is no standard fix.
* *Order.*  (i) `Der.height`; `Der.map`, `Der.subst` height-preserving.  (ii) The `repl` decision.  (iii) The
  lemma that a substitution fixing a hypothesis's roots leaves it.  (iv) Cut admissibility, case by case.
  (v) Cut elimination.  Rough size 1 500–2 500, plus 400–700 for (A)'s derived replacement.
*Step 4, first part as built (2026-12-04).*  (i) `Der.height`; `Der.mapH`, `Der.substH` return a derivation no
higher (`Der.map`, `Der.subst` their corollaries).  (iii) `WFF.subst_idOn` (a substitution leaving a formula's
roots alone leaves it, up to weakening), `Subst.IdOn.under`, `Rel.subst_mono_id`, `Hyp.Subst.self`.  (ii) awaits
the user.
(A) adopted (user, 2026-12-04; v12's `GKN` had `ref`/`repl` on atoms, `WFF.IsAtom`).
*Found while planning (A)'s derived replacement (2026-12-04): routes.*  v12's general replacement assumed
`UpOff`: under `□` the variable was invisible.  With `⇑` it is not: `□⇑P(x)` returns to the variable's world.  And
returning shows a gap in **identity**, independent of `repl`: `ax` asks the left context's route to be a prefix of the
right's (`Inc`: the right may have visited more, further back).  So `P@(w, [v]) ⇒ P@(w, [])` (the same atom at
`w`, reached from `v`, and not reached from anywhere) has **no cut-free derivation**, yet ND proves it
(`Proof.reroute`: a formula proved along a longer route holds along a shorter one, through excluded middle and the
global `⊥`), so the calculus with cut does.  Cut elimination fails as the rules stand, `repl` or not.
* **Proposal (R2): identity along a common extension.**  `ax` closes `⟨Γ, φ⟩` on the left and `⟨Γ', ψ⟩` on the
  right when both, read on the tree, extend to one context `Λ` (`(Γ.on C).Inc Λ`, `(Γ'.on C).Inc Λ`) where they
  read the same.  Sound: a formula looks back only along its own route, which `Λ`'s extends.  Today's `ax` is the
  case `Λ = Γ'.on C`; `reroute` is `Λ = Γ.on C`.  `repl` (atomic) likewise takes its two premises along
  compatible routes, with the replaced atom placed at the shorter.
* Cut elimination then needs, for the `ax` cases, **relocation**: a left hypothesis may be swapped for one that reads
  the same along a common extension, height-preserving and cut-free (induction on the derivation, inverting moves:
  a moved formula has its source's top former).  `toND` takes the new `ax` by reading both at `Λ`.
*(R2) as built (2026-12-04).*  Adopted (user).  `Hyp.Ext C x y` (both on the tree, `x`'s reading included in
`y`'s, reading the same there) and `Hyp.Equiv C` (`Type`, its closure under symmetry and transitivity: chains of
common extensions).  `ax` takes `x ∈ Δ`, `y ∈ Θ`, `Hyp.Equiv C x y`; `repl` is atomic (`WFF.IsAtom`), with its
equation and its atom given up to `≈` and the replaced atom at a reading `Γ.on C`; `∀L`/`∃R` take a term at
`Γ.on C` (every rule now reads on the tree).  `toND`: `Hyp.Equiv.transfer` (an extension is `liftInc` one way and
`reroute` the other).  `Der.map`/`Der.subst` carry `≈` (`Hyp.Equiv.map`, `Hyp.Equiv.subst`, through canonical
images `Hyp.img`, `Hyp.imgS`).  (A temporary `sorry` in `Der.replGen` here was removed the same day: below.)
*Identity on atoms, identity derived (2026-12-04; decision (A2), confirmed by the user).*  Inverting `≈` chains
for every former (needed if `ax` closes any formula) means a lemma per former through symmetric and transitive
steps, each moving to new premise contexts.  As with `repl` in (A), the G3 choice avoids it: **`ax` closes atoms
only** (`x.2.IsAtom`, still up to `≈`), and identity for every formula is **derived, cut-free**
(`QML_v13_SeqId`, ⭐⭐`Der.idSame`): two hypotheses **read alike** (`Hyp.Same C x y`: read on the tree, both extend
to one place and route `Λ` of the tree where they read the same; symmetric, so `→`'s antecedent may change sides)
are derivable from each other, by induction on the size (`WFF.sz`, moved to `QML_v13_Size`).  Each step: a moved
formula has its source's former (`WFF.move_inv_*`), the rules' premises read alike again at `Λ` carried along
(`Λ.down`, `(Λ.on C₁).go`, `Λ.on D`); the equations are `WFF.move_square` with identity maps throughout, plus
`WFF.move_inst` and `Term.move_move` for the quantifiers.  Corollaries `Der.idExt`, `Der.axInc`, `Der.axSame`
(all `Nonempty`: `Hyp.Same`'s common extension is a propositional existential).  Consequences: in cut
elimination an `ax` cut formula is atomic, so the rereading it needs touches atoms only, which occur only through
`≈` (in `ax`, `repl`): `Der.map` generalised to images up to `≈` at atoms, no inversion.  About 330 lines.
*Replacement, cut-free (2026-12-04, built; the `sorry` is gone).*  The user kept natural deduction's `eq_elim`
general (restricting it to atoms is how contingent-identity systems block substitution under `□`, and a reader could
take the restriction for that), so replacement is a theorem of the sequent calculus: ⭐⭐`Der.replGen` (any `k`, so
cut-free): `Γ ⊢ φ(s), s = t ⇒ φ(t)` (`QML_v13_SeqRepl`, about 780 lines).  As `Proof.leib`: two substitutions
`θ₁`, `θ₂` agreeing off the slot, `s`/`t` there (either way round: `→` swaps the sides), every other root sent
to an address.  ⭐The two hypotheses are kept as the substituted formula over a **virtual target** `Δ`, moved into
the sequent's tree along one map (`ReplInv`), so every rule's step is a step of the formula: `□R`/`□L` give
`Δ.push` (the new branch to the real one), `⇑` gives `Δ.down`, `◇⁰L`/`◇⁰R` open the same witness (its root is not
the slot), and `∀`/`∃` open the body at a fresh root on both sides (`WFF.subst_instFresh`; the source becomes
`φ.instFresh`, so the induction is on size).  At an atom (`Der.replAtom`): away from the slot's world the slot is
unused (`Term.subst_away`) and `ax` closes; at it, the atom with the slot abstracted (`θ₁` with the slot sent to
the newest bound slot of `Δ.bind`, `WFF.subst_subst`) gives one `repl` and `ax`, the slot's entry first read at
the target (`WFF.move_subst` with identity moves).  The equation is reached by `≈` through the place with no
route (`Ctx.lone`), so no route bookkeeping is needed; when the sides are swapped, `refl` and `repl` first turn it
round (`replAtomP`).  `toDer`'s `eq_elim` now uses it; strict build green, no `sorry`.
*Atomic rereading (2026-12-04, built).*  `QML_v13_SeqReread`, ⭐⭐`Der.rereadH`: a derivation, with hypotheses
exchanged for their rereadings (`Hyp.Reread`: itself, or for an atom an equivalent atom), is a derivation no
higher; corollaries `Der.rereadL`/`rereadR` (one atomic hypothesis exchanged for an equivalent one already in the
sequent).  No inversion: a compound principal formula is its own rereading, and atoms are used only through `≈`
(composed in `ax` and `repl`); premises on larger trees carry `≈` along (`Hyp.Equiv.mono`).  About 200 lines.
*Cut elimination (2026-12-04, built): step 4 complete.*  `QML_v13_SeqCut` (about 1 000 lines; metatheory, uses
`Classical.choice` for case splits).  ⭐⭐`Der.cutAdm`: a cut on any hypothesis `x` on the tree, between cut-free
derivations, stated with **inclusions** (`Δ₁ ⊆ Δ`, `Θ₁ ⊆ x ∪ Θ`, `Δ₂ ⊆ x ∪ Δ`, `Θ₂ ⊆ Θ`, `SubX`), so weakening and
exchange are built in; induction on `x`'s size, then on the sum of the heights (`CutStmt`).  The dispatcher reads
the hypothesis each last rule acts on (`Der.lastR`, `Der.lastL`):
* the left rule not acting on `x` on the right: the cut goes up the left derivation (`permR`; the right one carried
  to a premise's larger tree by `Der.liftH`, height-preserving);
* `x` an atom closed by `ax` on the left: the right derivation reread (`atomCase`, `Der.rereadH`);
* the right rule not acting on `x` on the left (and `x` compound, so `repl` cannot use it: `≈` keeps atoms atoms,
  `Hyp.Equiv.isAtom`): up the right derivation (`permL`);
* both acting on `x` (`prinCase`): the kept copies cut first (height), then cuts on smaller formulas: `∧`, `∨`, `→`,
  `⇑` directly; `∀`/`∃` through `Der.subst` sending the fresh root to the term (`Subst.OnC.fresh`,
  `WFF.instFresh_subst_set`, `Hyps.Subst.fresh`); `□` through `Der.map` grafting the new branch onto `□L`'s move
  (`Ctx.push_moves`); `◇⁰` through `Der.map` along `◇⁰L`'s opened context into the tree (`Ctx.openW_le`); `⊤` has
  no left rule.
⭐⭐⭐`Der.cutElim`: every derivation with cut has a cut-free one.  With `toDer` (ND into sequents with cut) and
`toND`, **natural deduction and the cut-free tree sequents prove the same**.
*Next:* step 5, Craig interpolation (Maehara's method on cut-free derivations), §5.19.

*Step 5 on paper: Craig for tree sequents (2026-12-04).*  Target as `GK.craig`: from `φ ⊢ ψ` at `Γ`, `χ` at `Γ`
with `φ ⊢ χ`, `χ ⊢ ψ`, every relation symbol of `χ` in both (equality logical; function symbols and free variables
unrestricted; `cover`'s facts are `≡`-formulas, so they carry no relation symbol).
* **Interpolants are multicomponent.**  A premise's formulas sit at several places of its tree, so its interpolant
  is a positive combination of located formulas `M ::= ⟨X, χ⟩ | M ∧ M | M ∨ M` (`X` on the tree), with
  `Δ₁ ⇒ Θ₁ ; M` (`M` on the right: `∧` = both derivations, `∨` = both formulas) and `M ; Δ₂ ⇒ Θ₂` (dually), the
  side derivations allowed to cut (only provability matters).  Only at the root is `M` one formula.
* **Rules that keep the tree**: as Maehara (axioms, local connectives, `□L`, `⇑`, `◇⁰R`, `∀L`/`∃R`, `refl`, `repl`
  with the equation crossing sides as `t = s → M'`).
* **A new branch** (`□R`, `serial`): the components at the new leaf `c` are pushed to its parent, `◇` when the
  principal formula is in the first part, `□` in the second, after putting `M'` in disjunctive (resp.
  conjunctive) normal form over `c`'s components.  Sound when **no other component depends on `c`**, i.e. no
  component's walk passes through `c`: true without B and 5 (walks go only to descendants); with B or 5 a
  component reached back from `c` can return to it by `⇑`, and pushing it needs a way back down (`⇓`): the
  expected failure point (spec 4, §12.40).
* **A new root** (`∀R`, `∃L`, `cover`, and `◇⁰L`'s opened content): bind it, `∃a` (first part) or `∀a` (second),
  over the components that mention it.  These are at the root's place, and also (1) at **children** when the root
  has a modal type (`a.l` names its value at the child `l`), and (2) at contexts whose walk passes through the
  place (`⇑`).  A binder over a component at an **existing** child `c` cannot be written at the parent: "at that
  child" has no formula.  Whether it is needed depends on the derivation's order: if the eigenvariable rule comes
  below `c`'s creation the binder goes outside (`∃a … □(… a.c …)`, fine); above it, the push of `c` meets
  `∀c ∃a`, which needs `⇓` again.
* **Consequences.**  (i) *Local fragment* (no `⇑`, quantifiers and possible objects only where every use of a
  root stays at its place, systems K, D, T, 4, weak forms): Maehara on arbitrary cut-free derivations, no
  reordering.  (ii) *Full language, K, D, T, 4*: needs derivations in **GK order** (at each node, its own rules,
  eigenvariables included, before the rules creating its children), by permutation or by a cut-free completeness
  proof for the ordered calculus; `⇑` is rigid there and can be eliminated first (pulled out of `□`, keeping
  relation symbols).  (iii) *B, 5*: open, likely needs `⇓` (memory: `⇓` allowed if it buys cut/Craig).
  (iv) *Strong forms*: `cover` binds like an eigenvariable; strong 4/5 expected to fail (Fine 1979, §12.59).
  *Correction (user, 2026-12-04):* (iii) and (iv) are obstacles for the **naive** construction (fold per child,
  bind per place), not evidence of failure: no counterexample is known for weak B or 5, and Fine's S5 example has
  an interpolant in this language (possible objects, v12 metatheory notes).  The stuck steps need "at that
  node"; a possible object `o : ◇X` is a function from successors to objects (`∃o ∀c` for `∀c ∃a`), and under B a
  content of type `□T` reaches back to the parent, so the repair may be inside the language.  Strong 4 (its `□Var`
  fragment is constant-domain QS4, §12.59) remains the likeliest real failure, unproved for the full language.
  So A and B keep folding and binding as separate steps, to try a possible-object version there afterwards.
*Decided (user, 2026-12-04): A, the local fragment, first; then B, GK order and the full language for K, D, T, 4.*
B, 5 and the strong forms to be revisited once A and B are built (fail definitely, a clever argument, or `⇓`).
*A on paper, the obstacle found first: strengthening.*  Formulas are typed by their context's **whole tree**, so a
component produced high in a derivation sits on a tree with everything created there (new branches, new roots,
opened witnesses), even where it does not use them.  At a rule that shrinks the tree (going down past `□R`,
`serial`, `∀R`, `∃L`, `◇⁰L`), the components **away** from the new part must be re-read on the smaller tree.  This
is neither a move (the new entries have no image) nor a substitution (`Subst.Ok` asks every root to fit).  So A
needs one new general lemma, **strengthening**: a formula using only part of its tree is a formula on that part
(`WFF.lower`, with a support condition: every address it uses refers into the smaller tree), the inverse of
`WFF.mono`.  Across `□R` the branch counter also differs (`bd + 1`), so the components' own `□`-branches are
renumbered: strengthening composed with a move.  In the local fragment the support condition holds for every
component away from the new part (a `⇑`-free formula at `q` uses roots at `q`, steps from them, and its own
virtual branches; with T a step to `q` itself, with 4 to descendants; never the new branch or the new root
elsewhere).  Then interpolants: multiformulas with `cnf`/`dnf` (`M` on the right: every clause; on the left:
every dual clause), components normalised to their position's place without a route (`C.lone q`), the
swap by negation, and the rule cases above.
*Plan for A.*  A1 strengthening (`Term`/`Rel`/`WFF.lower`, support predicates, `mono_lower`), and the support
lemma for components in the local fragment.  A2 multiformulas, `cnf`/`dnf`, `Itp`, swap.  A3 the rules that keep
the tree.  A4 the new branch (push to the parent).  A5 new roots and opened witnesses (bind).  A6 `Der.craig` at a
root context.  Rough size: 2 500–3 500 (A1 about 800–1 200 of it).
*Refined (user, 2026-12-04): a formula depends only on its focus's ancestors* (without B and 5 every arrow goes
down: `Tree.Arrow.anc`), so pieces need no general strengthening, only agreement on the ancestors.
*A1 as built so far (`QML_v13_Lower`, 320 lines, uncommitted).*  `WFF/Term/Rel.Low` (every address used is in the
smaller tree) and ⭐`WFF.lower` with ⭐`WFF.mono_lower` (lowering undoes weakening); `Supp` (an abstract support
relation: carries addresses and witnesses at the focus, passes into `push`, `openW`, `bind`) with
⭐`Supp.wff_low` (every `⇑`-free formula is supported); ⭐⭐`pathSupp`: without B and 5, **agreeing on the focus's
ancestors** (`PathAgree`) is a support relation (`Tree.Arrow.anc`, `Tree.Ref.restrict`, `Tree.Wit.restrict`).
*Design consequence:* no separate path contexts are needed.  A piece at `q` lives at the route-free place `q` on
its tree, with a branch counter at least the tree's (hypotheses need only `In`, which ignores the counter); going
down a rule, it is lowered to the smaller tree with the same counter (the trees agree on `q`'s ancestors unless the
rule's change is at an ancestor of `q`), and the counter is adjusted only when a piece is wrapped, by a move along
the identity (moves do not fix the counter).  Remaining for A1: dropping an unused entry or opening at an
ancestor (a second `Supp` instance), and the place-with-counter context.
*A1 complete (2026-12-04, uncommitted; `QML_v13_Lower`, about 560 lines, in TOP13).*  Added: `VarType.Local`
(no `□`/`◇` step leads out); `TreeDrop p₀ L₀ L` (`L` is `L₀` with entries of local type and openings of
local-content witnesses added at `p₀`), with `TreeDrop.ref` (an address of `L` is one of `L₀`, or of a local
type at `p₀`), `.wit`, `.add`, `.modify`; ⭐⭐`dropSupp p₀` (a support relation away from `p₀`); `Ctx.place C q b`
(route-free place with branch counter `b ≥ C.bd`), `Ctx.place_le`; ⭐`WFF.lowerPath` / `WFF.lowerDrop` with
`mono_lowerPath` / `mono_lowerDrop`: a piece at `q` carried down to the smaller tree when the trees agree on `q`'s
ancestors, or differ only by an unused local entry or opening at another place.  Strict 70/70, no `sorry`.
*Next:* A2, multiformula interpolants (`cnf`/`dnf`, `Itp`, the swap).
*A2–A4 built (2026-12-04, uncommitted; `QML_v13_SeqCraig`, about 1 600 lines, in TOP13, no `sorry`).*
* **A2, interpolants.**  `MF` (positive combinations of hypotheses), `cnf`/`dnf`, `RDer`/`LDer`, `Itp` with the
  fields `piece` (every component a **piece**: a `⇑`-free formula at a route-free place `C.place q b` of the tree,
  `b ≥ C.bd`), `right`, `left`, `occ` (relation symbols; `WFF.Occ`, invariant under move, mono, substitution and
  `≈`).  ⭐`Itp.swap` (negation exchanges the parts).  Atoms are normalised to their place (`Hyp.atPlace`).
* **A3, rules that keep the tree.**  `CraigStmt C Δ Θ` (every split on the tree has an interpolant) and one lemma
  per rule: generic `CraigStmt.one`/`two` (principal formulas in either part, the second part by the swap),
  axioms (`Itp.axCross`: the atom at its place), `botL`/`topR`, the connectives, `∀L`/`∃R`, `refl`, `□L`, `⇑`,
  `◇⁰R`, and `repl` (equation and atom in different parts: the equation joins the interpolant as `s = t ∧ M`;
  the converse by the swap).
* **A4, a new branch** (`CraigStmt.boxR`, `CraigStmt.serial`; B and 5 off).  For the premise's `M'` on the tree
  with the new leaf `c = C.bd :: w`: per clause `d` of `M'.dnf`, the pieces at `c` are moved to the body of `□` at
  the parent's place (`Piece.toLeaf`) and conjoined, the others lowered (`Piece.lower`, via `lowerPath`); the
  interpolant is `⋁_d (◇⋀A_d ∧ ⋀B'_d)` (`branchN`).  The second part derives each dual clause by `◇` on the left
  (`diaL`: `□R` at the place); the first part each clause by `◇` on the right (`diaR`: `□L` to the leaf) and
  ⭐`MF.transversal` (every transversal of a DNF holds a CNF clause; classical).  Pieces are reread through cut
  with derived identity (`Der.sameL`/`sameR`, `Hyp.same_moved`, `Hyp.same_mono`).  `serial` needs no swap: the
  leaf is made in the first part's derivation whatever the split.
*Next:* A5, new roots and opened witnesses (`∀R`, `∃L`, `◇⁰L`, `cover`): bind at the place.
*A5–A6 built (2026-12-04, uncommitted; `QML_v13_SeqCraig` about 2 500 lines, new `QML_v13_SubstEta`;
strict 72/72, no `sorry`): ⭐⭐⭐**Craig A complete.***
* **One fold for every change of the tree.**  A4's construction generalised: `Wraps C E sp` (the pieces at the
  changed place made one piece of the smaller tree, derivable back on either side) and `Lowers C E sp` (the
  others lowered); ⭐`foldN`/`Itp.fold` build `⋁_d (wrap A_d ∧ ⋀ B'_d)` over the premise's DNF for any rule.
  Wraps: `leafWrap` (`◇`, new branch), `optWrap` (`◇⁰`, opened witness: the opened tree is the same, moves
  only), `exWrap` (`∃`, new root).  Lowering past a new root or opening: `Piece.lowerDrop` (`TreeDrop.addEntry`,
  `TreeDrop.openW`).  `∀R`, `∃L`, `◇⁰L` need neither B nor 5 off; only the new branch does.
* **Binding a new root** (`QML_v13_SubstEta`): ⭐`WFF.subst_etaAgree`: a substitution sending a root of the base
  type to its own variable term is the renaming (a term entry and a renaming read alike at the base type; a
  base-type root has no components or witnesses: `Tree.ref_varRoot`, `Tree.wit_varRoot`).  Hence
  ⭐⭐`WFF.instFresh_abstractFresh`: the fresh root renamed to the bound slot (`WFF.abstractFresh`), the binder
  opened at the fresh root again, is the formula.  Only for `∀`/`∃` over `Var` (products and `One`: extend
  `subst_etaAgree` through `projTm`; recorded as open).
* **`cover`** cannot apply with the strong flags off (`Cover.weak_elim`).
* **A6.**  The fragment as invariants kept by every rule upward: `WFF.VarB` (every `∀`/`∃` over `Var`) on the
  sequent, `Tree.LocalEntries` (roots of local types; witnesses then have local contents, `.wit`) on the tree.
  ⭐⭐`Der.craigA`: every cut-free derivation in the fragment satisfies `CraigStmt` (every split has an
  interpolant).  ⭐⭐⭐`Der.craig`: at a context whose tree is one place, from `φ ⇒ ψ` (with cut) a formula `χ`
  with `φ ⇒ χ` and `χ ⇒ ψ` cut-free, every relation symbol of `χ` in both (`MF.toWFF`, `toWFF_R/L`).  Axioms:
  propext, choice, Quot.sound (choice in the metatheory: `MF.transversal`, `Exists` everywhere).
* **Open in A:** `∀`/`∃` over `One` and products; contexts with more than one place (presented contexts: their
  interpolant is a multiformula, made one formula by folding the other places down, as A4); ND statement
  (`Proof` ↔ `Der` exist).  *Next:* B (GK order, full language for K, D, T, 4), or the constructive cut
  elimination.
*Finishing touches (2026-12-05, uncommitted; strict 72/72, no `sorry`).*
* **Binders over every local type** (`One`, products): `Subst.EtaAgree` now says `θ` fixes a root `r₀` of a
  local type and `θ'` sends it to its η-expansion; ⭐`EtaAgree.at_root` follows the expansion through
  components (`projTm` of a pair), `Tree.ref_localRoot`/`wit_localRoot` rule out `□`/`◇` steps and
  witnesses, `Subst.Ok.resetL` generalises `reset`.  `WFF.instFresh_abstractFresh` for every local `T`;
  `WFF.LocalB` (binders local) replaces `VarB`.
* **ND statement**: ⭐⭐⭐`Der.craigND`: from `⊢ φ → ψ` (ND), `χ` with `⊢ φ → χ`, `⊢ χ → ψ`, symbols shared
  (`impIntro`, `impElim` by a cut, `Der.nd_iff`).
* ⭐⭐⭐**B and 5 included.**  As predicted, B and 5 entered only through `pathSupp`'s `Tree.Arrow.anc`, used
  only for `□`/`◇`-step addresses.  New ⭐`SuppL` (support for formulas with local binders) and ⭐⭐`locSupp`:
  in **every system**, agreeing at the focus is a support relation for local formulas over local roots
  (`Tree.Ref.agree`, `Tree.Wit.agree`); `WFF.lowerLoc`.  Pieces now carry `LocalB`.  The new branch is the
  same fold (the leaf re-made by `◇L` is the same position, so B's and 5's arrows are the same).
  `ModalSys.WeakForms` bundles the strong flags off (`Cover.weak_elim`).  So `Der.craigA`, `Der.craig`,
  `Der.craigND` hold for **every system of the cube, weak forms**, local fragment, one-place contexts.
* **General contexts, on paper.**  Formula contexts come from a one-place context by `push`, `down`, `bind`,
  `openW`, `addEntry`; the walk is every ancestor of the focus (without B/5), and every other place lies in a
  subtree left behind by `down`.  Recipe: pieces at walk places reach the focus by `⇑ⁱ` (interpolant uses
  `⇑`; `upL`/`upR`), off-walk subtrees fold leaf by leaf as `◇` (A4 at an *existing* leaf: part 1 by `□L`;
  part 2 re-makes a leaf by `◇L` and maps the derivation along the swap of the two leaves, `Der.map`).
  Wrinkle: a piece at an off-walk place may mention that place's own slots (unused by `φ`, `ψ`; terms from
  `∀L`), so the fold needs `∃` over them too (abstraction as `exWrap`).  With B/5 the walk can go up, so
  "walk = ancestors" needs restating.  Not built.
*Walk contexts built (2026-12-05, uncommitted; strict 72/72).*  `Ctx.downs Γ i` (`i` moves back along the
walk), ⭐`WFF.ups` (`⇑ⁱ`), `upsR`/`upsL` (derivations through `⇑ⁱ` on either side), `MF.toWFFf` with
`toWFFf_R/L` (a multiformula as one formula, each piece read by any transport that is derivable on both
sides).  ⭐⭐⭐`Der.craig` and `Der.craigND` now hold at **every context whose tree is its focus and its walk**
(`∀ q ∈ Γ.tree, q = Γ.focus ∨ q ∈ Γ.past`): every context reached from a one-place context by `push`, `bind`,
`openW`, `addEntry` (the contexts of subformulas not under `⇑`), and in every system.  Pieces at the `i`-th
place back are read at the focus under `⇑ⁱ`, so the interpolant may use `⇑`.
*Off-walk subtrees: re-assessed, harder than the paper pass said.*  A context with a subtree off the walk
(the context of a formula under `⇑`) carries that subtree as information the second part's derivation may use:
its other branches (`□⊥` at `c` and a child of `c` close a branch), its declared roots and its bound slots
(terms of `∀L`).  So folding only the pieces at `c` is wrong; the interpolant must **describe the subtree**:
for each off-walk place `p`, `D_p = ∃(p's roots) ◇⁰(p's openings) (⋀ pieces at p ∧ ⋀_children ◇ D_c)`, with
the first part deriving `D_p` from the subtree that is there (`□L`, `∃R`, `◇⁰R`) and the second part
re-making a copy (`◇L`, `∃L`, `◇⁰L`) and carrying the derivation to it (`Der.map` along a tree isomorphism
for places and free roots; bound slots cannot be renamed to free roots by a move, so `Der.subst` there).
Estimate 800–1 500 lines, moderate engineering risk, no expected logical obstacle.  Value: only contexts of
formulas under `⇑`; root and walk contexts, where theorems are stated, are covered.
*Off-walk subtrees: the obstacle (2026-12-05).*  Planned route: cut the context down to its walk (`Γ₀`), add
a symbol-free description `D` of the off-walk subtrees (`◇`, `∃x:T ⊤` per root type) to the first part, get
`D ∧ φ₀ ⇒ ψ₀` at `Γ₀` semantically (an environment of `Γ₀` satisfying `D` extends to `Γ`; `sat_agree`,
`sat_mono`, `proves_iff`), apply the walk-context theorem, weaken `χ₀` back.  **Blocked by the global slot
counter**: `Ctx.sd = Tree.nextSlot` is a maximum over the whole tree, so when an off-walk layer has binder
slots (`□∀x … ⇑ …`, the usual case) `Γ₀.sd < Γ.sd`; lowering, weakening and moves all need equal counters,
and a substitution cannot drop positions (`Subst.Ok.sk`).  The syntactic route (re-make the subtree in the
derivation) meets the same thing from the other side: `∃L` makes free roots, and a move cannot rename slots.
Options: restrict to off-walk subtrees without slots; make the counter local (per branch or per layer), a core
change; or a lowering that renumbers bound slots (a partial substitution that may drop positions).
*Off-walk subtrees built (2026-12-05, uncommitted; new `QML_v13_CraigGen`, about 1 150 lines; strict 73/73, no
`sorry`).*  User chose option 1; it came out simpler than a renumbering: **a `One`-slot is invisible** (terms
look up only base-type addresses, and a `One` root has no components), so the counter is kept by padding.
* `Ctx.padOne`: when the focus does not hold the deepest slot, a `One`-slot of depth `Γ.sd - 1` at the focus;
  `exists_pad` (same places, walk and witnesses, every environment extends).  `Ctx.walkPart`: the padded tree
  cut down to the focus and walk (same counter, `walkPart.sd`).
* ⭐`WalkSupp` / `focusSupp` / `wff_lowW` / `WFF.lowerW`: lowering along the walk, **`⇑` included**, when the
  larger tree adds nothing usable at the walk's places (its roots there are the smaller's or `One`-slots).
  `SuppL.ty` narrowed to the base type.  Name clash with `QML_v13_Full`'s `Supp`: A1's renamed `LowSupp`.
* ⭐`descAt` (an object of each root type, each child a described successor; no relation symbol) and
  `DescSem` (what it says, `sat_descAt`); `walkDesc` at the walk part (each walk place, read back by `⇑ⁱ`, its
  children off the walk); true wherever the whole tree fits (`sat_walkDesc_of_fits`); ⭐⭐`exists_extend`: an
  environment of the walk part satisfying it extends to the whole tree (`extWorld`, `extRoot`, by choice).
* ⭐⭐⭐`craigGen` (ND): from `⊢ φ → ψ` at `Γ`, `χ` with `⊢ φ → χ`, `⊢ χ → ψ`, symbols shared, `χ` local; every
  cube system, weak forms, local fragment.  Hypotheses on `Γ`: the walk goes up branches (`UpWalk`), places off
  the walk hang below it (`hpar`, `hcl`), witness roots on the walk — all true of contexts reached from a
  one-place context by the formers (not yet proved as a lemma).  Countable signature (completeness).  Route:
  `D ∧ φ₀ ⇒ ψ₀` valid at the walk part (soundness at `Γ` after extension), derivable (`proves_iff`), walk
  Craig, `χ₀` weakened to the padding and lowered to `Γ`; both entailments by soundness and completeness.
  `Der.craig`/`craigND` now also give `χ.LocalB`.
*Craig A complete.*  ⭐`Ctx.Reach` (contexts reached from a one-place context with no walk by `push`, `down`,
`bind`, `openW`: the contexts of formulas) and `Ctx.CraigReady` (`craigGen`'s hypotheses, witness roots at the
walk's start so that `down` keeps it); ⭐⭐`Ctx.Reach.craigReady`; ⭐⭐⭐`craigReach`: Craig at the context of
any formula, hypotheses only the fragment's (`LocalEntries`, `LocalB`) and the weak forms.  Next: B
(modal-type binders, strong forms); constructive pass last.
*Subformula property (2026-12-05, by inspection, not formalised).*  Cut-free tree derivations have it in the
extended sense: every formula is a subformula of the end sequent, relocated (`move`/`goto`/`mono` to a place of
the tree) and instantiated (`inst` by a term of the place, `instFresh`), except atoms introduced by `refl`
(`t = t`) and `repl` (the replaced atom), and, with the strong forms, `cover`'s facts (equations).  A formal
shadow is used by Craig A (`LocalB` and `LocalEntries` kept upward through `Der.craigA`).  No subterm property:
`∀L`/`∃R` instantiate at any term of the place.
*Part B on paper (2026-12-05).*  Fragment A already allows `⇑` everywhere (pieces are built from atoms and never
contain it); its one real restriction is local types.  Part B lifts it: roots and binders of type `□A`/`◇A`.
* **What survives.**  A piece at `q` mentions only addresses at `q`: roots at `q`, and values `x.q` of necessary
  objects (and contents of possible objects) at places with an arrow to `q`, i.e. ancestors (K, D, T, 4).  So
  (i) the new-branch fold is unchanged: pieces at the leaf mention ancestors' values `x.c`, which become `x.new`
  in the body of `◇` (with 4, the grandparent's arrow to `new` exists in the body's tree too); (ii) pieces away
  from the leaf lower by `pathSupp` (agreement on ancestors, B and 5 off), which never needed locality.
* **What breaks: binding a new modal root.**  An eigenroot `a : □A` at `p` (from `∀R`, `∃L`; likewise an opened
  modal witness, `◇⁰L`) has values `a.l` at descendants `l`; pieces there mention them.  If `l` was created
  *below* the eigen rule (an existing branch when we bind going down), the binder `∃a` at `p` cannot reach the
  piece at `l` ("at that child" is not a formula).  If the eigen rule is below every creation of a descendant of
  `p`, the descendants' pieces are already folded into `p` (`∃a … ◇(… a.new …)`) and binding is as in A.
* **GK order.**  So B needs cut-free derivations in which every eigen rule at `p` happens while `p` has no
  descendants (the end sequent's own aside).  Route (B1): a permutation lemma — a rule that does not touch a new
  branch commutes below the rule that made it (`□R`, `serial`); trees built in another order are equal up to
  `Tree.at` (transport by `Der.map` along the identity, height-preserving).  Also needed: abstraction of a fresh
  root of modal type (`subst_etaAgree` through `boxtm`/`diatm` η-expansions) and a drop-lowering for an entry of
  any type at `p`, away from `p`'s descendants.  Alternatives: (B2) cut-free completeness of an ordered calculus
  by proof search (new completeness proof); (B3) semantic Craig by amalgamation of models (uses completeness;
  untried here).
* **Where the language runs out.**  At a walk context, an eigenroot at a walk ancestor `p` (from `⇑∀x:□A …`) has
  values at the focus `f` (a walk place, in the end tree, so never "created"); pieces at `f` mention `x.f`, and
  binding `∃x` at `p` must reach `f`.  Without `⇓` this is not expressible: B at walk contexts with modal
  binders under `⇑` is the expected failure point (or the place to add `⇓`).  Root (one-place) contexts, and walk
  contexts without such binders, are unaffected.
* **Plan proposed.**  B for K, D, T, 4, weak forms, at one-place contexts, by (B1): B-1 the ordered predicate and
  the permutation lemma; B-2 modal abstraction; B-3 lowering past a modal entry; B-4 the wraps and `craigA` for
  ordered derivations; B-5 assembly (and walk contexts without modal binders under `⇑`).
*Decided (user, 2026-12-05): route B1; first look for a counterexample in the walk case.*
*The walk case, a bounded search (2026-12-05).*  Setting: `p → f`, focus `f`, walk `[p]`, K, weak forms.  What
the language can say about `p`'s necessary objects from `f`: uniform statements `⇑∀x:□A □C(x.new)` and
`⇑∃x:□A (◇A(x.new) ∧ □C(x.new))`, and, at `f`, properties of `f`'s own objects.  What it cannot say: "`y` (an
object at `f`) is the value at *this* world of a necessary object of `p` with property `A` at `p`" — from `p`
there is no way back to `f` without `⇓`, and from `f` no variable reaches `p`.  So a counterexample must be an
entailment `φ ⊨ ψ` at `f` that goes through that correlation, with the correlating facts in `φ`'s and `ψ`'s
private vocabularies.  Every candidate tried (`□` facts at `p` flowing to `f`, `∃y` at `f`, uniform `⇑∀x□`)
had an interpolant: facts that `p` passes to `f` about `x` pass to every successor, so `⇑∀x□…`/`∃y …` carry
them; but `ψ` cannot state the correlation either, which makes the needed entailments hard to build.  Not
settled: proving failure needs an invariance argument for the walk language (a bisimulation that preserves
every formula at `f` with `⇑` but not the correlation), the analogue of Fine's argument for constant-domain
S5.  Kept open; the proof-theoretic obstruction stands and is localised (eigenroots of modal type introduced at
a walk ancestor through `⇑`).
*B1 examined before building (2026-12-05).*
* **`⇑` limits GK order too.**  An eigen formula can reach a place `p` *from a child* `c` by `⇑` (`⇑∀x:□A …` at
  `c`, `upR`); its `∀R` at `p` then needs `c` to exist, and pieces at `c` mention `x.c`.  No reordering helps.  So
  B1 covers formulas with no modal binder (nor modal `◇⁰` opening) under `⇑` — the same boundary as the walk
  case.  Without that, every formula at `p` arrives from `p`'s own rules or from ancestors by `□L`, neither of
  which needs `p`'s children, so GK order is reachable in principle.
* **The permutation lemma is large.**  It is not a local swap: between a branch's creation and a late eigen rule
  at `p` there are rules that use the branch and rules that produced the eigen formula; all rules not touching
  the branch must move below its creation, recursively, with derivations re-indexed by trees built in another
  order.  In this membership-based calculus every rule is invertible by weakening (premises contain their
  conclusions), and an eigen rule made redundant by an earlier one is removed by substituting its root
  (`Der.subst`).  Estimate 2 500–4 000 lines, the largest single piece so far.
* **A cheap step on the way ("A+").**  Modal roots in the *context* (free necessary or possible objects, never
  bound in the derivation) need no binding: branch folds carry their values (`x.c ↦ x.new` in the `◇` body),
  lowering away from a new leaf is `pathSupp` (K, D, T, 4, no locality needed), dropping a new local root keeps
  them (`TreeDrop` constrains only the added entries).  Only binders and eigenroots must stay local.  Expected
  small; B and 5 still need `locSupp`'s locality.
*The semantic route on paper (2026-12-05).*  Proposed as a general method: the Henkin chain of §5.17 run on pairs
`(T₁, T₂)` (left and right vocabulary), the invariant being **inseparability** (no multiformula over the stage's tree,
in the common vocabulary, with `T₁ ⊢ I` and `T₂, I ⊢ ⊥`); in the limit, two complete sets that agree on the common
vocabulary, read as one model (each side's canonical model, merged over common roots).
* **The steps.**  Deciding a formula: the separators of the two choices, joined by `∨`.  A new branch: no obligation for
  the conclusion (the old separator does not mention the branch), and the fold where it does.  `cover`: the strong
  laws, as expected (Fine).  **A Henkin witness of modal type at a position that already has descendants**, call it
  (H): from `T₁, ψ(c) ⊢ I(c)` and `T₂, I(c) ⊢ ⊥` with `c` fresh, find a separator without `c`.  After distributing
  (`MF.transversal`) the residue is `∃c [A(c) at p ∧ B(c.l) at l ∧ …]`, a binder over pieces at existing children.
* **(H) cannot be avoided by order** in one `ℕ`-chain: ancestors receive new modal witnesses at every stage, after
  their descendants exist (finishing a layer first needs `ω` steps per layer).  So (H) is the route's one real lemma,
  and it is also the missing case of the syntactic proof (an eigen rule above a branch's creation).
* ⚠ **(H) is false, and so is Craig at walk contexts** (K, weak forms; the same for D, T, 4).  Context `Γ`: root
  `p`, a push to `l`, a root `y₀ : Var` at `l` (focus `l`, walk `[p]`).  Vocabularies `{P}` and `{Q}`.
  * `φ := ⇑∃x:□Var □P(x.new) ∧ ∀z (P z → z = y₀)`,  `ψ := ⇑∀x:□Var □Q(x.new) → Q y₀`.
  * `φ ⊨ ψ`: the witness `x` has `P (x.l)`, so `x.l = y₀`, and `Q (x.l)`.  By completeness `⊢ φ → ψ` at `Γ`.
  * Models: `p → l`, `l`'s objects `{y₀, b}`.  `M₁`: one necessary object `c` with `c.l = y₀`, `P = {y₀}`.  `M₂`:
    one necessary object `c'` with `c'.l = b`, `Q = {b}`.  `M₁ ⊨ φ`, `M₂ ⊨ ¬ψ`.
  * No interpolant (pure equality): swapping `y₀ ↔ b` at `l` maps `(M₁, y₀)` to `(M₂, b)`, and in `M₂`, `y₀` and `b`
    satisfy the same formulas at `Γ`: at `l` a formula sees `l`'s objects and its own binders, and under `⇑` it is at
    `p`'s view, which sees no root of `l` (`Ctx.down`: `□` from there makes a new branch, not `l`).  So every
    common-vocabulary `χ` true at `(M₁, y₀)` is true at `(M₂, y₀)`, and `φ ⊨ χ ⊨ ψ` is impossible.
  * The interpolant it needs is "`y₀` is the value here of a necessary object of `p`": `⇑∃x:□Var ⇓(x.here = y₀)`,
    with `⇓` returning to where `⇑` came from.  Frames: `D` adds a leaf above `l`, `T` loops, `4` closure; none lets
    `p` see `l` itself.  Strong forms change the models (`cover` would make `y₀` a value).  **B and 5 not checked:**
    under B, `l` has an arrow to `p`, and a necessary object at `l` of type `□□Var` has a value at `p` that is a
    necessary object there; the user's "content of type `□T` reaches back" may give the interpolant.
  * Same configuration as a stage of the chain: `T₁ = {∃x:□Var □P(x.new) at p, ∀z (P z → z = y₀) at l}`,
    `T₂ = {∀x:□Var □Q(x.new) at p, ¬Q y₀ at l}` are inseparable (the same models), and the witness step separates
    them.  So the route's invariant breaks; the semantic route is **not** general in this language.
* **Root contexts are not touched.**  At a root context every child and its objects are bound inside `φ` or `ψ`, and
  the correlation is then expressible with the binder outside (`∃x:□Var ◇R(x.new)`, uniqueness by a common
  relation); every root-context attempt had an interpolant.  B1's analysis stands there (GK order, no modal binder
  under `⇑`).
* **The repair, if wanted: an ancestor binder.**  `∃↑x:A θ` at a walk context: a root `x` added to the layer the last
  move came from, the focus unchanged (`⇑∃x ⇓θ`, a `⇓` only straight after a binder under `⇑`).  No world names; its
  semantics is `exists_extend`'s environment extension (`CraigGen`).  It gives the counterexample's interpolant
  (`∃↑x:□Var (x.here = y₀)`).  Open: whether it gives Craig in general; the remaining configuration is (H) with
  **two** existing children (`∃c [B(c.l) at l ∧ C(c.l') at l']`), which `∃↑` at one child cannot reach.  It never
  appears in an end context (contexts are walks), only inside a derivation or a chain.
*Craig at the bottom of the walk (2026-12-05, paper; the user's question).*  The case the user cares about: `φ` and `ψ`
at a context whose focus is the start of its walk (`past = []`: nothing visited before the focus, so no leading `⇑`; the
tree may still have other nodes with their own layers).  This is the stacked core's "focus at the bottom of the
stack", the entailments that are not inside a `□`-subproof; completeness already covers them, only Craig's statement
is restricted.  Expected true for K, D,
T, 4 and their combinations, weak forms, in the full language.
* *Why the counterexample does not transfer.*  It needs an object at a **given** child shared by `φ` and `ψ`.  At the
  bottom every child is made inside `φ` or `ψ` (by `□`/`◇`), so a binder for `p`'s objects can stand outside it
  (`∃x:□Var ◇R(x.new)`, `∃x:□Var □∀z (R z → z = x.new)`); every attempt had an interpolant.
* *Step 1: `⇑` can be removed at the bottom (K, D, T, 4).*  Under `⇑` a formula is at the view of the place the last
  move came from, which sees none of the roots bound after the move (`Ctx.down`; no arrow back without B or 5).  So
  `⇑θ` is rigid inside its move: `∀z (A ∨ ⇑θ) ↔ ∀z A ∨ ⇑θ`, `∃z (A ∧ ⇑θ) ↔ ∃z A ∧ ⇑θ` (empty domains included),
  likewise `◇⁰`; and at the move itself `□(A ∨ ⇑θ) ↔ □A ∨ θ`, `◇_x(A ∧ ⇑θ) ↔ ◇_x A ∧ θ`.  Pulling every `⇑` out to
  the move it undoes removes it, keeping relation symbols (`Occ`).  Proof cheaply: the equivalences semantically
  (`sat`), then ND by completeness (`proves_iff`, countable signature, as `craigGen`).
* *Step 2: Craig for `⇑`-free formulas at the bottom.*  B1's analysis: a formula at a place comes from its own rules,
  from ancestors by `□L` (T: itself; 4: further ancestors), never from its children.  So cut-free derivations can be
  put in GK order (each place's eigen rules before the rules making its children), and then a modal eigenroot is
  bound before its place has descendants: the folds, binds and lowerings of Craig A, plus modal abstraction
  (`subst_etaAgree` through `boxtm`/`diatm`) and dropping a modal entry.  Cost: the permutation lemma (2 500–4 000
  lines) plus about 1 000.
* *Not covered.*  B and 5 (`⇑` is not rigid: B's arrows reach back, and children deposit names in their parents);
  strong forms (Fine).  Walk contexts with modal binders under `⇑`: false (above).
*The failure is at every non-empty walk (2026-12-05, paper).*  The counterexample needs no root at all.  Walk `p → f`,
both layers empty, K (D, T, 4 alike), vocabularies `{P, R}` and `{Q, R}`:
* `φ := ⇑∃x:□Var □P(x.new) ∧ ∃y (∀z (P z → z = y) ∧ R y)`,  `ψ := ⇑∀x:□Var □Q(x.new) → ∃y (R y ∧ Q y)`.
* `φ ⊨ ψ`: `x.f` is the one `P` there, so it is `R`, and `Q` by the antecedent.
* `M₁`, `M₂`: `p` has children `f` and `g`.  `M₁`: `f = {a, b}`, `R = {a}`, one necessary object `c` with `c.f = a`,
  `c.g = e` (`g = {e, h}`, `R = {h}`).  `M₂`: `f` the same, `c'.f = b`, `c'.g = c₀` (`g = {c₀, d}`, `R = {c₀}`),
  `Q = {b, c₀}`.  `M₁ ⊨ φ`, `M₂ ⊨ ¬ψ`.
* Equivalent at `f` in `{R, =}`: `f`'s own structure is the same in both, and a formula under `⇑` is at `p`, sees no
  binder of `f`, and cannot tell `f` from `g`; `M₁` and `M₂` seen from `p` are isomorphic by swapping `f` and `g`.
So: **Craig fails at every context whose walk is not empty** (K, D, T, 4, weak forms), with modal binders under a
top-level `⇑`.  Formulas *at* the bottom whose `⇑` comes back from a `□`/`◇` inside them are the other case (the
plan above).
*B and 5 at the bottom (paper, first look).*  No counterexample known, but the K plan does not carry over: `⇑` is not
rigid (a child's necessary objects have values at the parent), and formulas at `p` arrive from children (`□L` along
B's arrow back), so neither step 1 nor GK order holds, and a derivation meets (H) inside.  The user's repair inside the
language, binding at the child a `z : □□A` whose value at `p` plays the eigenroot, needs such a `z` to exist: weak B's
domains do not give one, strong B's cover (`□`-BF) may.  So strong B may be the better case for Craig.  Open.
*The semantic route at the bottom (2026-12-05, paper; the user's question).*  It works for K, D, T, 4 (weak forms),
but **not on the one-tree chain**: whatever the judgment, that chain adds witnesses to a place after its children
exist, and then needs (H).  It works on a **layered** construction, the stacked core's of §5.12/§5.15 (deleted in
7b47c65): each world's layer is completed (a Henkin chain over its ancestors' fixed languages) before its children
are made from it.  With `past = []` the judgment is one layer, so every world is made this way (the old `Pack`, for
judgments of several layers, is exactly the walk case and is not needed).
* *Separators are single formulas* at the world's layer (common vocabulary, `⇑` reaching the ancestors), Gabbay's
  notion; no multiformulas.  Steps: decide (`χ₁ ∨ χ₂`); a witness of any type at the layer (`∃c χ(c)`: nothing
  above the layer exists yet, so a modal `c`'s values occur only inside `□`/`◇` in `χ`); `◇⁰` opening (as `optWrap`);
  a child from `¬□ψ` (child separated by `χ` gives `◇χ`/`□¬χ` at the parent, with `b → □⇑b` for the parent's facts).
  T and 4 as in §5.15 (the world's own and its ancestors' necessities in the child).  `⇑` needs nothing: a child's
  `⇑` facts are its parent's.  Strong forms: the old requests (`Stage.Good.request`, `Inv.low`) are the one step
  to check, the expected Fine point.
* *The limit*: on each side a complete theory of its vocabulary, one tree of worlds (children from either side's
  `¬□`).  Objects are common: every term gets a root with `∃y. y ≡ t` (a Henkin step), and equations of roots are
  common formulas, so both sides agree on them.  One model: each relation symbol read from its side.  Truth lemma
  for the formulas of one side (closed under subformulas and instances at roots), by the old induction.  No
  signature restriction needed (`Occ`).
* *Cost*: a layered canonical model on the tree core (old World, Henkin, Child, Truth, Canon*: about 4 800 lines on
  stacks; ported and run on pairs, 3 000–5 000), and the merge.  No permutation lemma, no `⇑` removal, no use of
  Craig A's multiformulas.  Classical: existence, not a computed interpolant (B1 would give that).  Leaves a second
  canonical model for K, D, T, 4 beside the tree's (clean-up item if adopted).
*B and 5 at the bottom: what a check would be (2026-12-05, first pass).*
* *Every route met so far breaks on B structurally*: the layered construction (children deposit objects in their
  parent, `z.box p`, so a parent cannot be finished first), GK order (formulas reach a place from its children by
  `□L` along B's arrow back), and the one-tree chain (it needs (H)).
* *(H) under B.*  The counterexample stage of (H), read in B's frames: **weak B**, still inseparable (the same models,
  made symmetric, with no necessary objects at `l`); **strong B**, separable: `∃z:□□Var ((z.box p).box l = y₀)` at
  `l` (an address `l → p → l`, typed by `Tree.Ref`), true because the cover gives a `z` whose value at `p` is the
  witness, and refuted by `T₂` because `z.box p` is one of `p`'s necessary objects.  So under strong B a binder at the
  **child** replaces the parent's.  Not yet checked: (H) with **two** existing children `l, l'` (pieces at both).  In
  K it fails (as with one); under strong B one binder at `l` reaches `l'` only by an address, not by a formula, so
  it may fail there too.
* *Proposed checks, in order.*  (1) Truth, weak B at the bottom: a counterexample needs a binder at one place
  correlated with a given object at a place one move away, where neither formula names the move (the template of
  the walk counterexample); at the bottom every such place is made inside one formula, and B's internal walks
  (`◇ … ⇑`) are the only way back.  Either an argument that bottom judgments cannot realise the template, or a
  counterexample.  (2) Strong B: (H) with two children.  If it holds, the one-tree chain is a method for strong B
  (and the D/T/4 cells that come with it); if not, a construction that never meets two children is needed.
  (3) 5 afterwards (side moves between siblings make the two-children case central).
*Check (2) done (2026-12-05, paper): (H) with two children fails under strong B.*  Strong B (`Cover.box` with
`ModalSys.onto … BStrong`): along **every** arrow `p → q`, every object at `q` is the value there of a necessary
object at `p`; B's arrows go both ways, so the law covers parents from children and children from parents.
* Stage: `p` with children `l`, `l'`, roots `y₀` at `l`, `y₁` at `l'`.  `T₁ = {∃x:□Var □P(x.new) at p,
  ∀z (P z → z = y₀) at l, ∀z (P z → z = y₁) at l'}`, `T₂ = {∀x:□Var (◇Q(x.new) → □Q(x.new)) at p, Q y₀ at l,
  ¬Q y₁ at l'}`.  The witness step separates: `I(c) = (c.l = y₀) at l ∧ (c.l' = y₁) at l'`.
* Inseparable before it.  `l = {y₀, u}`, `l' = {y₁, v}`, `p = {w}`.  `M₁`: necessary objects `(y₀, y₁)` and
  `(u, v)` (values at `l`, `l'`), `P = {y₀}`, `{y₁}`.  `M₂`: `(y₀, v)` and `(u, y₁)`, `Q = {y₀}`, `{v}`.  Higher types
  full over these, so every cover holds (`□Var` at `l`: the maps on `{p}`; `□□Var` at `p`: all maps, so every `□Var`
  object of a child is a value, and so on).  `σ`: identity at `l`, `y₁ ↔ v` at `l'`, is an isomorphism `M₁ ≅ M₂`,
  sending the roots to `(y₀, v)`.  In `M₂` the automorphism swapping the two necessary objects (`y₀ ↔ u`,
  `v ↔ y₁`) moves only `v ↔ y₁` among what a piece at `l'` can see: no root of `l` is addressable from `l'` (an
  address starts at a root in scope; `l → p → l'` starts at a root of `l` only for types that have steps, and `y₀`
  is `Var`).  So piece by piece `(M₂; y₀, v) ≡ (M₂; y₀, y₁)`, and `M₁ ≡ M₂` on every multiformula.
* So strong B's binder at the child handles **one** existing child, not two: the one-tree chain is not a method for
  strong B either.  (At the bottom the same entailment has an interpolant, `∃x:□Var (◇R₀(x.new) ∧ ◇R₁(x.new))`, when
  the two children come from `◇` in the formulas: the failure is of the method, not yet of Craig.)
* *Where B stands.*  Every construction met so far (layered, GK order, one-tree chain with or without the child
  binder) needs a binding step that is false under B.  A method for B would need an order in which no place
  receives a modal witness while two of its children hold pieces about it; B's back-flow makes such an order hard
  to see.  Truth at the bottom (check 1) is untested.
*Towards one method for every cube system (2026-12-05, paper; the user's hint: at the bottom the entailment is between
facts at one world).*
* *The hint fits every finding.*  Each counterexample pins a world by a move the formulas cannot name: a walk
  ancestor (walk contexts), or existing children of a stage (the chains' (H)).  At the bottom every other world is made
  inside `φ` or `ψ`, and each time the binder could stand outside.  Every method that failed works **stage by stage on
  a tree of pinned positions**; the failures are of that, not (so far) of Craig.
* *The method that uses only one world: amalgamation* (Robinson's joint consistency).  If `φ, ψ` have no interpolant,
  there are pointed models `(M₁, w₁) ⊨ φ`, `(M₂, w₂) ⊨ ¬ψ` with the same common-vocabulary theory at the one world (a
  complete common theory consistent with each; no tree, no positions).  Merge them: worlds are matched pairs, objects
  matched pairs, each relation symbol from its side.
  * Frames are free: every cube condition (T, D, B, 4, 5) is a universal Horn condition on `R`, kept by matched pairs
    (D needs every world matched, which zig-zag gives).  So B and 5 cost nothing **at the level of frames**.
  * Objects are the crux.  A matched necessary object `(x₁, x₂)` needs its values matched at **every** matched
    successor pair, and possible objects likewise; with first-order objects the matching is a family of partial
    isomorphisms that depends on the history, while a merged model needs one matching per world pair.  Descending
    from the one world (K, D, T, 4) a world is first met from its parent, so its objects are matched before its
    successors are (GK order, semantically).  Under B and 5 a world is met again from a child or a sibling, with that
    world's objects in scope (B's deposits `z.box p`, 5's side moves), and the matching chosen at the first meeting
    must suit them: the gluing lemma of §5.14, never proved.
  * Strong forms: the merged cover needs, for a matched pair `(o₁, o₂)` at a successor, a matched `(x₁, x₂)` with
    **exactly** those values: two half-types realised by one object.  Same-world covers (strong T, strong D) are
    common theorems `∃o. o.box p ≡ n` witnessed on both sides: fine.  Covers across a move (strong 4, strong B,
    strong 5) are Fine's mechanism: constant domains.  Literature: no constant-domain first-order modal logic between
    K and S5 has Craig (Fine 1979; Marx–Areces 1998; Kurucz–Wolter–Zakharyaschev, KR 2023); first-order S5 fails with
    varying domains too (Fine).  But in our richer language Fine's varying-domain S5 example has an interpolant
    (`QML_v12m_FineExample`), so the literature bounds the standard language only.
* *Checks proposed.*  (a) Marx–Areces' constant-domain S5 example (one variable, shared `e`) read in strong 4, strong
  B, strong 5: look for an interpolant in our language (possible objects, modal types, `⇑`).  (b) Weak B and 5: the
  gluing question for the amalgam, as a counterexample search: a world met twice (down and back, or by a side move)
  where the two meetings force incompatible matchings.  (c) If (b) finds nothing, the amalgam with a history-free
  matching chosen as the union over meetings, checked on paper for weak B.
*Check (b) done (2026-12-05, paper): no counterexample; the obstacle located.*
* *The user's picture holds for formulas, in every system.*  From the bottom a formula reaches other worlds only by
  `□` (all successors) and `◇_x`/`◇⁰` (one, by its contents); B's and 5's extra arrows add more successors, still
  generic.  The only specific return is `⇑`, to the previous world of the walk.  In derivations, too, a child is an
  eigen-world (`□R`, `◇L`).
* *What B and 5 add: a return brings the child's objects back.*  Under B a child's necessary object `z` has a value
  `z.box w` at `w` (`Tree.Arrow.symm`); under 5 a body is read along a side move.  So after `◇∃z:□A (… ⇑θ(z.box w))`
  an object of the origin depends on an object of the child.  Every such constraint is **expressible at the origin**
  with the binder at the child, and with origin objects bound before the `◇` in scope after `⇑`
  (`◇∃z:□Var ⇑(z.box w = u)`).  Patterns tried: deposits equal to or related with origin objects; deposits of two
  children related (only through `w`'s `□`, so uniformly); `⇑∃x` after a deposit (the binder pulls out:
  `∃x ◇∃z (… ⇑ρ(x, z.box w))`); 5's side reads (uniform over siblings).  Each had an interpolant.  A failure would
  need `∀x` at the origin after the child's objects, refuted by the other side from outside the child, which the other
  side can only do uniformly (as in K).
* *Why the methods still fail.*  The same feature, objects of the origin depending on objects up the walk, defeats
  every order that finishes a world before its children: the merged model (the origin's matching must later absorb
  deposits, i.e. realise types over unboundedly many parameters), the layered construction (a deposit `z.box w` is
  not one of `w`'s terms, and making it one needs a witness at `w` for a formula about `z`), and stacked ND (the
  eigenvariable for `⇑∃x ρ(x, z.box w)` must be taken at `w` while `z` is in scope at `c`).  Under K, D, T, 4 `⇑` is
  rigid and the dependence cannot arise; that is exactly why those systems have an order.  This is the known
  varying-domain difficulty of B (Corsi–Orlandelli: symmetry forces constant domains in the canonical construction).
* *So*: no counterexample for weak B or 5 at the bottom, and no method; a method needs a construction that grows the
  origin and its children together (as the one-tree chain does for completeness) without meeting (H) with two
  children.  Open.
*Closing makes children generic (the user, 2026-12-05) — what it gives and what it does not.*
* *True of the calculus.*  In `Proof` every branch lives only inside the premise of the rule that made it
  (`box_intro`, `D_open`; roots by `ex_elim`, `all_intro`, `cover`; witnesses by `optx_elim`), and lifetimes nest.  A
  judgment at the bottom ends with every branch closed, and a closed branch is generic: all that survives is `□φ`,
  `D`'s or `◇`'s conclusion at `w`.  This is why no counterexample appears at the bottom.
* *Not enough for rule-by-rule interpolation.*  Inside an open branch the proof goes down to `w` (`up_elim`; the branch
  stays in the tree, off the walk) and back to that branch (`box_elim` along the arrow), and introduces eigenroots at
  `w` while branches are open.  Under K, D, T, 4 these steps can be moved before the branch opens (`⇑` rigid).  Under
  B they cannot when the eigen formula mentions deposits: with `c` open (`z` there), `w` reached by `up_elim`, `c₂`
  opened from `w` (`z₂` there), `w` reached again, `∀u ∀u' ∃x ψ(x, u, u')` at `w` instantiated at `z.box w`,
  `z₂.box w`: the eigenroot `x` needs both deposits, so it lives inside both branches' lifetimes, and pieces at `w`,
  `c`, `c₂` mention it: the two-children configuration inside the derivation, before either branch is generic.
  Strong B's child binder cannot help (bound at `c₂`, the inner branch, it is out of scope at `c`; bound at `c`, it
  does not reach `c₂`).
* *What would use it: interpolating a closed branch whole*, at the moment it becomes generic, instead of rule by rule
  inside it.  Needs a measure that makes the closed branch's entailment smaller than the whole and a way to
  interpolate it without looking inside: not found yet.
*Tree interpolants (the user's idea, 2026-12-05; first sketch, to be paper-checked).*  Craig for **every** context, the
interpolant having the target's tree: a **located prefix** (binders `∃x@q`/`∀x@q` at nodes, scoping over the whole
tree) and a multiformula matrix (pieces at nodes, as Craig A).  On one node it is a formula; the bottom is the special
case.  At a walk context it is genuinely a tree (the counterexample's is `∃x@p (x.l = y₀)@l`), which agrees with the
failure there.  Induction: Maehara, rule by rule, **any rule order**.
* *Binding is now trivial*: an eigenroot at `p` goes into the prefix at `p`, whatever children exist ((H) disappears).
* *Everything moves to the fold* (a branch `c` closed by the rule that made it), and genericity does it: the side that
  did not make `c` sees it only through `□`-contents, so its part of the derivation at `c` is a `□R` premise.
  * K, D, T, 4: that side's binders at `p` never depend on `c`'s objects (`⇑` rigid; what it gets by `⇑` is uniform),
    so the prefix reorders: `∃z@c ∀x@p` becomes `∀x ∃z` for the making side (weaker, fine) and `∃x ∀z` for the other
    (its `x` is chosen without `z`).  Then `c`'s binders go inside, and each DNF disjunct's `c`-pieces are wrapped
    under one `◇` (or `□`).  No permutation lemma, and `⇑`-arriving eigen formulas (B1's obstruction) need nothing.
  * B: the other side's binder at `w` may depend on `c`'s objects, but only through their deposits `z.box w`, which
    are `w`'s objects.  So a binder over a closed branch's object becomes a binder at `w` over its deposit plus a link,
    `∃u@w … ◇∃z' (⇑(z'.box w = u) ∧ c-pieces(z'))` (`⇑` from the generic successor returns to `w`, where `u` is in
    scope).  The link is all the other side can know of `c` beyond `□`-contents.  Checked on the deposit example
    (interpolant `◇∃z:□Var ⇑∀x (E(x, z.back) → ◇R(x.new))`) and on the two-open-children shape that defeated the
    earlier methods (`c₂`'s binder becomes `∃u@w` with a link, so it no longer has to scope from a closed node).
  * 5: the same with side values (`z.box c'` read at a sibling) and links taken at the sibling (`◇` from `c'` reaches
    `c`, and `⇑` returns to `c'`).  Sketched only.
  * Strong T, strong D: same-node covers, fine.  Strong 4, B, 5: `cover` makes a parent object whose value at a child
    is a given child object, a correlation no link states (the walk counterexample's shape): where Fine's failure
    should appear.
* *To check before building*: the fold lemma exactly (normal form under a located prefix; one `◇` per disjunct; prefix
  reordering justified by which side's eigen formula mentions what); genericity as a lemma about the other side's
  derivation part (its sequent at `c` is a `□R` premise, up to links); deposits through several moves (a child's
  child, 4 with B, chains of links); 5.  Reuses Craig A (multiformulas, wraps, lowering); new: the located prefix.
*Tree interpolants: the paper check (2026-12-05).*
* *Form that works: deferred binding.*  Maehara keeps the interpolant as a multiformula `M` whose eigenroots stay
  **free**, each recorded with its side and its eigen formula; the invariant is `L + ψ⃗ ⊨ M` and `R + θ⃗ ⊨ ¬M` (all
  roots free, `ψ⃗`/`θ⃗` the two sides' eigen formulas), checked semantically on tree models (an embedding of the
  tree's nodes; the final formula is turned into a proof by completeness, as `craigGen`).  A node's roots are bound
  when the node is **closed** (its creating rule), innermost, together with the node's world (`∃` if the left made
  it, `∀` if the right did; D's branch either way).  At the end the bottom's roots are bound.  Binding then is
  automatically in "parent before children" order: the semantic GK order, with no permutation of the derivation.
  * The eigen steps and every other rule: as Craig A, with no binding obligation (the root is just recorded).
  * *Genericity is free*: the premise of the creating rule has no formula of the other side at the new node, so that
    side's condition holds for every embedding of it.
  * *The closing step* (leaf `c` of parent `p`): `M = ⋁_S (⋀_{k∈S} P_k ∧ C_S)` with `P_k` the pieces away from `c` and
    `C_S` a combination of `c`'s pieces (Shannon on the `P`'s; negated pieces allowed); then
    `∃c Q⃗_c M ≡ ⋁_S (⋀ P_k ∧ ◇(Q⃗_c C_S))`, `□` dually.  Valid when nothing still free depends on `c`: no other piece
    and no recorded eigen formula mentions `c`'s roots or depends on where `c` is embedded.
* *K, D, T, 4: passes.*  Roots of `c` are seen only at `c` (arrows into `c` come from ancestors, and `c` itself under T),
  and a formula elsewhere reads `c`'s world only through `□`/`◇` over all successors.  So every close is valid, in any
  rule order, at every context; at a walk context the result is a tree interpolant (walk nodes are never closed), at
  the bottom a formula.  `⇑`-arriving eigen formulas need nothing.  Symbols: `WFF.Occ` concerns relation symbols only,
  as in Craig A.
* *B and 5: one more device, and one residual case.*  `c`'s modal roots are seen outside `c`: under B their deposits
  `z.box p` at the parent (and, with 4, `z.box a` at ancestors); under 5 their side values at siblings, which are the
  values of the parent term `boxtm (z.box new)` (5's side operation, typed by `Arrow.eucl`), so again a parent object.
  *Views* (a root's deposit or lift at the parent) restore the close: introduce `u@p` for the view and keep the link at
  `c`, `⇑(z.box p ≡ u)` (resp. `⇑(boxtm (z.box new) ≡ u)`), reached by `⇑` from `c`'s body.  Every other free root
  then depends on `u`, not on `z`.
  * For roots **of the side that made `c`**, the side chooses `c` and `z` itself, so it can commit to `u` first:
    `∃u (…) ∃c ∃z (link ∧ …)`.  Valid.
  * ⚠ For roots **of the other side** at `c` (`∀w@c` for a left-made `c`, from the right's `□∃w θ(w)`), whose view is used
    by a root outside (`∃y@p` with eigen formula mentioning `w.box p`) whose value at `c` (`y.box c`) is used at `c`:
    the right chooses `w` only after `c`, so cannot commit to the view first, and the close needs
    `∃c ∀w ∃y [A(y, w.box p) at p ∧ B(y.box c, w) at c]`, a binder at `p` reaching `c` (the walk counterexample's
    shape).  A generic-successor link (`◇∃w' (⇑(w'.box p = w.box p) ∧ B(y.new, w'))`) fails: the right's refutation
    at `c` uses its eigen formula `θ(w)`, which `w'` need not satisfy.  The examples tried in this shape had
    interpolants (each side's own claims about `y`'s values are uniform, `□…(y.new)`), so it is a gap in the method,
    not known to be a gap in Craig.
* *Summary.*  Tree interpolants with deferred binding prove Craig for K, D, T, 4 (every context, every combination,
  weak forms; strong T and D by same-node covers) without a permutation lemma.  For B and 5 the method works except
  for the residual case above; strong 4, B, 5 meet Fine's point at `cover`.
*The residual case examined (2026-12-05, paper).*
* *What is needed.*  `∃c ∀w ∃y [A(y, w.box p) at p ∧ B(y.box c) at c]`: a root `y` of `p`, chosen after the other side's
  root `w` at `c` (through its view), read back at `c`.  Two ways to say it at `c` without a binder at `p`:
  (a) a generic successor with a link (`◇∃w' (⇑(w'.box p = w.box p) ∧ B(y.new))`) fails when the other side's
  refutation at `c` uses its own eigen formula for `w` (a `w'` with the same view need not satisfy it); (b) a **round
  trip**: a root `z : □(□A)` at `c` whose value at `p` is `y`, so that `y`'s value at `c` is the address
  `(z.box p).box c` (typed: `c → p` by B, `p → c` up).  Then the claim is `◇∀w ∃z (⇑A(z.back, w.back) ∧
  B((z.box p).box c))`, all at `c`.
* *Strong B closes it.*  The cover along `c → p` (`Cover.box`, B's row holds along every arrow) gives, for every
  `y : □A` at `p`, a `z : □□A` at `c` with `z.box p ≡ y`.  So (b) is available, and the close is valid.  The cover
  steps themselves (a root at `p` for an object at `c`, or the reverse) are named the same way.  Still to check
  against Fine: strong B is a constant-domain law, and the standard language lacks Craig there (KWZ); the round
  trips are exactly what that language lacks.
* ⚠ *Weak B: a counterexample candidate* (KTB, weak forms; not yet proved).  Vocabularies `{P, B}` and `{Q, B}`:
  * `φ := ◇∀v (P v → B v) ∧ ∀u ∃y:□Var (y.here = u ∧ □P(y.new))`;
  * `¬ψ := □∃w:□Var Q(w.here) ∧ ∀y:□Var □∀w:□Var ((Q(w.here) ∧ ⇑(y.here = w.back)) → ¬B(y.new))`.
  * `φ ⊨ ψ`: at `φ`'s successor `c`, `¬ψ`'s `w` with `Q(w.c)`; `φ`'s `y` through `u = w.box p` has `P`, so `B`, at
    `c`; `¬ψ` says `¬B(y.c)`.
  * The interpolant would say "some successor `s` where every deposit `w.box p` (`w` at `s`) has a `y` through it with
    `B(y.s)`": `y` chosen after `s`, read at `s`.
  * Models: `M₂ ⊨ ¬ψ`: successors `sᵢ` (infinitely many), at each a special `wᵢ` (its value `aᵢ` is the only `Q`, and
    no other necessary object of `sᵢ` has value `aᵢ`; weak B allows that domain) with deposit `dᵢ`, all `dᵢ` distinct;
    every `y` through `dᵢ` has `¬B(y.sᵢ)`, and `B` elsewhere; every deposit realised at every `sᵢ` by ordinary
    objects; no `□□Var` objects that would name `y` by a round trip.  `M₁ ⊨ φ`: the same with one more successor `c`
    of the same shape and no such `¬B`.
  * Why no `{B, =}` formula should separate them: a successor's own structure is the same; a `y` read at `s` must be
    bound before entering `s` (so it cannot depend on `s`'s deposits), or reached by a round trip (none); finitely
    many `y` bound in advance cannot detect a successor free of defects, since each defect `dᵢ` sits at one `sᵢ`.
    To prove: an invariance (bisimulation) argument for formulas with `⇑`, `T`'s stay and B's deposits.
* *5*: by analogy (lifts `boxtm (w.box new)` for deposits), strong 5's lift law should give the round trip
  (`y = boxtm (z.box new)`, `y`'s value at `c` is `z`'s, `c → c` by Euclideanness) and weak 5 should fail alike.
  Not checked.
* *If the candidate holds*: Craig at the bottom fails for weak B (and likely weak 5) in this language, while strong B
  (and likely strong 5) supply the names; the reverse of 4, where strong forms cause the failure.
*Strong 4: suspected, not known (2026-12-05).*  The basis is v12 §12.59: the `□Var` fragment with the `□`-lift is
constant-domain QS4 (QK4 without T), checked on paper both ways (`τ`), where Fine 1979 and KWZ prove that the
**standard** language lacks Craig.  Not settled: whether our extra formers (`≡` at every type, quantifiers over modal
types, possible objects, `◇⁰`, `⇑`) give an interpolant.  New since then: in the tree-interpolant method the strong-4
`cover` step needs a parent object whose value at a child is a given child object, with no arrow back (unlike B), so
no round trip names it; that is an obstacle to the method, not a proof of failure.  Deciding check: take an explicit
non-interpolable pair (Mints–Olkhovikov–Urquhart's constant-domain intuitionistic example through the Gödel
translation into constant-domain S4, or a K4-based one), translate by `τ`, and extend the published bisimulation
argument to our formers.
*Strong B against Fine-type examples (2026-12-05, paper).*  Reading: an individual is a necessary object `x : □Var`
of the world where it is bound, an atom `I(x)` at a world is `I` of `x`'s value there (`x.here` by T, `x.new`
along a move).  Frames S5-like (T and B at least).  Strong B's cover (`Cover.box`, along every arrow, the reflexive
one included) makes every `Var` object of a world a value of one of its own concepts, so quantifying over concepts
is quantifying over the world's objects.
* *Fine's example* (as reproduced by Kurucz–Wolter–Zakharyaschev): `Σ := □[(rep → ◇∀x(I x → □(rep → ¬I x))) ∧
  (¬rep → □∃x(I x ∧ □(¬rep → I x)))]` defines `rep` implicitly from `I` in constant-domain S5, and no explicit
  definition exists in the standard language; so `Σ(I, rep) ∧ rep ⊨ Σ(I, rep') → rep'` has no interpolant there.
  **In our language it has one**: `χ := ◇∀x:□Var (I(x.here) → ⇑¬I(x.box w))`, "there is a successor whose objects in
  power are all out of power **here**".  `⇑` returns to the world we came from, and B types `x.box w` there.
  `Σ ∧ rep ⊨ χ` (take `Σ`'s successor; `rep` holds at `w`), and `χ ∧ Σ' ∧ ¬rep'` fails (`Σ'` gives at that successor a
  concept in power there and at every `¬rep'` world, `w` among them).  No strong form is used.
* *Marx–Areces' example* (one variable, shared `e`) only bounds the number of variables; with three it has the
  interpolant `∃x∃y∃z (◇(e x ∧ ¬e y ∧ ¬e z) ∧ ◇(e y ∧ ¬e x ∧ ¬e z) ∧ ◇(e z ∧ ¬e x ∧ ¬e y))` (concepts at the root).
* *What this shows.*  The standard examples fail for want of "at the world we came from" (hybrid `@`), which `⇑`
  with B supplies.  Not a proof of Craig for strong B: our `@` is only a **stack pop** (after `⇑` the worlds visited
  later are gone), while hybrid logic can return to any named world.  The pattern our language lacks is "bind at an
  earlier world, then go back to a later one", e.g. `↓s … @p ∃y @s B(y)`; that is the residual case, which strong B's
  round trips name (`(z.box p).box s`) and weak B cannot (the KTB candidate).  A Fine-type test for strong B would need
  an entailment whose interpolant returns into a world visited after one it pops back to, beyond what round trips
  name.  None known.
*`⇑` on types (the user, 2026-12-05).*  An asymmetry: `□` and `◇` act on formulas and on types alike, `⇑` on formulas
only.  The missing former is a type `⇑A`, "an object of type `A` at the world the last move came from".
* *What it is internally*: a binder at the walk's previous layer.  A variable `x : ⇑A` at `l` (walk `p → l`) is a root
  of `p`'s layer, bound from `l`; its value here, for `A = □B`, is the existing address `x.box l` (the step along
  `p → l`), and `⇑φ` may mention `x` at `p`.  So: `∀`/`∃` with a target layer `past.head` (`Ctx.addEntry` there),
  nothing else new (addresses, values, `⇑` exist).  It is the ancestor binder `∃↑` above (`∃x:⇑A φ ≡ ⇑∃x:A ⇓φ`, a
  `⇓` only straight after a binder), but as a type, which keeps formers uniform.  No world names.
* *What it would buy* (paper, first look):
  * the walk counterexample gets an interpolant, `∃x:⇑(□Var) (x.box l = y₀)`: Craig at walk contexts becomes possible;
  * weak B's residual case closes without round trips, `◇∀w ∃y:⇑(□Var) (⇑A(y, w.box p) ∧ B(y.box c))`, so the weak-KTB
    candidate gets an interpolant;
  * strong 4's `cover` obstacle (a parent object whose value at the child is a given child object) becomes
    expressible, `∃o:⇑(□A) (o.box q ≡ n)`: the Fine point for strong 4 has to be rechecked;
  * the tree-interpolant close: a parent root that depends on the closing child moves into the child's body as a
    `⇑`-typed binder, the parent's pieces brought in by `⇑`.
* *Still open with it*: crossing dependencies between two open siblings (`y` depends on `c`'s object and is used at
  `c'`, with `c'` made first): `y` must be bound inside `c`'s body while `c'` holds pieces about it.  If `c'` is made
  after `c` it closes first and its pieces become the parent's, which `⇑` then brings in; so creation order matters.
* *Cost* (guess): a binder variant in `WFF` and `Ctx` (entry at `past.head`), `sat` (the environment extended at that
  layer, as `exists_extend`), substitution and moves for it, ND and sequent rules, soundness, Henkin witnesses at that
  layer (the one-tree chain already adds roots anywhere), cut elimination's new cases.
*`⇑` types: the paper pass (2026-12-05).*
* *(1) Definition.*  Binder-level, not a first-class type: `∀x:⇑ⁱA φ` / `∃x:⇑ⁱA φ` add a slot at the walk's `i`-th previous
  layer (`i = 0`: today's `∀`/`∃`).  Proposal: generalise `WFF.all`/`ex` and `Ctx.bind` by a walk index rather than add
  formers (uniform formers).  `sat`: the environment extended at that layer (`exists_extend`).  ND: intro by a fresh
  root at that layer, elim at a term of that layer's view; sequent rules likewise; Henkin witnesses at that layer.
  Values come from existing addresses (`x.box l` along the move).  A first-class `⇑A` (inside products, under `□`) would
  change meaning under further moves; not needed, so not proposed.
* *(2) Crossing siblings.*
  * K, D, T, 4: a parent's roots never depend on a child's (no arrow from child to parent), so a close never has to
    bind a parent root.  New: at a **walk context** the final tree interpolant becomes a formula, binders at walk
    ancestors as `⇑ⁱ` binders and their pieces under `⇑ⁱ`.  So with `⇑` binders the method gives Craig at **every
    formula context** for K, D, T, 4 (weak forms, strong T and D).
  * B, 5: one child is fine (the residual case closes, `◇∀w ∃y:⇑(□Var) (⇑A(y, w.box p) ∧ B(y.box c))`).  Two children
    are not: a parent root chosen after both (depending on objects of both, through views) and used at both,
    `∃c ∃q ∀w@c ∀v@q ∃y@p [A(y, w.box p, v.box p) ∧ B(y.box c) ∧ C(y.box q)]`.  From `q`'s body `c` is gone (a
    pop), and `@c` is not available.  Candidate (KTB): `φ := ◇∀v(P v → B v) ∧ ◇∀v(P v → C v) ∧ ∀u ∀u' ∃y:□Var
    (A(y.here, u, u') ∧ □P(y.new))`; `¬ψ := □∃w Q(w.here) ∧ □∃v Q'(v.here) ∧ ∀y □∀w ((Q(w.here) ∧ B(y.new)) →
    ⇑□∀v ((Q'(v.here) ∧ ⇑A(y.here, w.box p, v.box p)) → ¬C(y.new)))`; `φ ⊨ ψ`.  Caveat found: under B a formula can
    reach the parent by a **move** (keeping `c` on the walk): `◇∀w ◇◇∀v ∃y:⇑□Var (⇑A(…) ∧ C(y.box q) ∧ ⇑⇑B(y.box c))`
    works if the other side's facts hold at every world two moves out (it must refute for a generic middle world, not
    only `p`).  With `¬ψ` holding at `p` only it is not refuted; whether another interpolant exists is open
    (invariance proof not done).
* *(3) Strong 4.*  One cover is now expressible (`∃o:⇑(□A) (o.keep ≡ n)`).  Crossing covers are not: `o` covering an
  object of child `q` and used at child `c'`, `o'` covering one of `c'` and used at `q`; no creation order serves both.
  That is where the constant-domain (Fine) failure would sit.  Not checked against an explicit example.
* *(4) Cost* (guess): every `WFF` recursion gains the walk index on its `∀`/`∃` cases (most V13 files), `sat`, ND and
  sequent rules, soundness, cut elimination's principal cases, completeness (witness at a walk layer): 2 000-4 000
  lines, mostly mechanical.
* *Verdict.*  `⇑` binders are principled and buy Craig at every formula context for K, D, T, 4 (and one-child B/5).
  They do not settle B, 5 or strong 4: each meets a two-children crossing that needs `@` to a world popped off the
  walk.  Craig at the bottom for K, D, T, 4 needs none of this.
*The two-children pattern: a walk-keeping return (2026-12-05, paper; the user's questions).*
* *Diagnosis.*  Our language revisits worlds only along the current walk, and `⇑` **pops**: after `c → p` by `⇑`, `c`
  is gone.  The crossing needs both children live while a parent root is chosen and read at both.
* *The analogue for B: `⟲φ`, "φ at the world the last move came from, reached by a move"* (typed when the focus has an
  arrow to `past.head`, which B gives).  Deterministic (`⟲` is its own dual).  It differs from `⇑φ` only in the walk
  inside `φ`: `[…, p, c, p]` instead of `[…, p]`, so `⇑` inside `φ` returns to `c`.  For `⇑`-free `φ`, `⟲φ ↔ ⇑φ`.
  Relative, no world names; the tree core's walks already contain down moves (`Ctx.go`), so only the former is new.
  With `⇑` binders it closes the B crossing: `χ := ◇∀w ⟲◇∀v ∃y:⇑(□Var) (⇑A(y.here, w.box p, v.box p) ∧
  C(y.box q) ∧ ⇑⇑B(y.box c))` (walk `p, c, p, q`; `y` bound at the second `p`; `⇑⇑` back to `c`).  The left side
  takes its `c`, `q`; the other side refutes at the **specific** `p` (no generic middle world, so the caveat goes).
* *5 with 4* (K45, KD45, S5): siblings see each other and a child's successors are the parent's, so the crossing is
  already expressible with `⇑` binders (walk `p, c, q'`, `y` bound by `⇑²`, `⇑` back to `c`).  *5 without 4* (K5, KD5):
  a child's new successor is not syntactically the parent's (`y.box q'` untyped), so the crossing stays open there.
* *Strong 4*: crossing covers need two live children with no arrow back; nothing relative reaches them.  The expected
  Fine point.
* *Same-tree interpolation* (the user's question): that is the form the method proves (tree interpolants over the
  end tree, which at the bottom is one node).  It does not remove the caveat: the crossing is between nodes made inside
  the derivation, and genericity is what bit (the middle world reached by a move from `c` is generic, so the other
  side's facts at `p` do not reach it).  `⟲` makes that move specific.
* *Cost of `⟲`* (guess): a former gated by an arrow to `past.head`, `sat`, ND and sequent rules (one modality, both
  directions), soundness, the truth-lemma case, cut's principal case: 1 000-2 000 lines on top of `⇑` binders.
*`⟲` set aside (user, 2026-12-05).*  It has no modal operator of its own: semantically `⟲φ` is `⇑φ` (same world); it
only changes the walk.  The scheme the user works from pairs each axiom's operator with a type former: B with `⇑`, T
with `◇⁰ᵀ` (objects: the address `x.here`, so no type needed), 4 expressible (`keep`).  Its completion is `⇑` on
types (the binder at the previous layer).  Within that scheme the B crossing (a parent root chosen after two children,
read at both) is not expressible: from `q`'s body `c` is popped, and the only way back is generic.  So either Craig
fails for B there (the KTB crossing candidate, to be proved with `⇑` binders in the language), or the language needs
more.  A **tree-pattern former** (`⟨c, q⟩ [∀w@c ∀v@q ∃y@p] (φ_p, φ_c, φ_q)`: successors `c`, `q` opened at once, a
quantifier prefix interleaved across `p`, `c`, `q`, a body at each; `◇` is the one-node case) would close the B
crossing and strong 4's crossing covers.  It came from an analogy between formulas and contexts (contexts are trees,
formulas walks), **not** the user's parallel, which is between variables and formulas: it has no variable-side
counterpart and no axiom's operator, so it is out of scheme like `⟲`.  Withdrawn (user, 2026-12-05).  Within the
scheme, the one variable-side resource that spans several successors is a possible object (`◇A`, a partial function
on successors); the KTB crossing proof must rule it out (weak forms give no extents that single out a world).
*Naming possibilities (Fable's proposal, 2026-12-05; paper check).*  Every failure above needs "at that successor"
after other choices: the successor came from a plain `◇`/`□`, whose witness is not an object.  In the
variables–formulas parallel, plain `◇φ` (= `¬□¬φ`) is the one former without a variable side; a possible object of
type `◇𝟙` (an extent, a set of routes) is that side.  The principle:
```
N:   ◇Φ  ⊢  ∃x:◇𝟙. (◇_x ⊤ ∧ □_x Φ)        (Φ at the □ body's context: home's items, ⇑ to home; parameters before x)
```
* *What it is.*  Not D's strong form: it makes no successor (it holds in K), it names the ones a formula says exist.
  Weak D + N ⊢ strong D (`Cover.ext` is N at `Φ = ⊤`).  It is v12's `D_name` (§11.19) **with separation**: `D_name`
  (`∃x. ◇_x Φ`) is useless here, since one object present everywhere satisfies it.  It is comprehension for routes:
  every nonempty definable set of successors contains an extent.  Full models satisfy it (every set of successors is
  an extent).  A model law on possible objects, no term former, so D18 holds.  Kept outside the cube, as Barcan is.
* *Barcan at other types; no collapse.*  The possibilist BF at `A`, `◇∃y:A. φ(y) ⊢ ∃x:◇A. ◇_x φ(x.dia)`, is **not**
  implied: N supplies the extent, not contents; a `◇A` object's contents are terms (`diatm O body`), i.e. values of
  home's necessary objects, and no term chooses a witness per world.  BF at `A` = N + the `□`-cover along the arrow
  (every object at the successor a value of a necessary object of home), which only strong T and strong B give.  So:
  weak forms + N: no Barcan at any type but `𝟙`; strong B + N ⊢ the possibilist BF (v12's observation), which is the
  intended reading of `◇A` (possibilia), not constant domains: `Var` objects never cross worlds, nothing makes `A`'s
  domains equal across worlds, and no `◇A → A` holds.  N + 4 ⊢ 4's witnessed join (`◇◇φ ⊢ ◇φ ⊢ ∃z. …`), as v12
  expected (§11.19: "every route has a name").
* *The closing step with names* (tree interpolants, deferred binding).  The creating rule becomes: `◇Φ` (left) gives a
  name `O` (a left eigenroot at `p`, by N), then `c` as an `O`-witness child with `Φ` there by `□_O Φ`.  At `c` the
  left side knows `Φ` and the uniform consequences of its `p`-formulas, and its eigenroots at `c` come from formulas
  holding at every `O`-world: **its knowledge is uniform over `O`-worlds**.  The other side's is uniform over all
  successors.  So `c` is generic for both sides relative to `O`, and the close is
  `∃O (◇_O ⊤ ∧ Q⃗_p [ p-pieces … □_O (Q⃗_c c-pieces) … ])`:
  * the left's claims at `c` become `□_O` (true at every `O`-world); the right refutes at any `O`-world it chooses
    (`◇_O ⊤`), its choices there (world, eigenroots) commuting with its other existentials;
  * a parent root depending on a `c`-root's view (B's deposit, 5's lift, a strong-4 cover): bind the view at `p`
    (`∀u`/`∃u`) and keep a link under `□_O` (`∀w (⇑(w.box p = u) → …)`).  For the right's roots the left's claim
    is universal over `O`-worlds and linked objects, which its uniform knowledge supports, and the right refutes at
    its own world and witness.  For the left's own roots, the left first commits the view `u`, then names the refined
    set `◇∃z (⇑(z.box p = u) ∧ Φ)` by N: the interpolant mentions only the name, never `Φ` (the name hides the
    private description, as a propositional quantifier would).
  * Examples: weak-KTB residual, `∃O (◇_O⊤ ∧ ∀u ∃y:□Var (y.here = u ∧ □_O B(y.new)))`; two-children crossing,
    `∃O ∃O' (◇_O⊤ ∧ ◇_O'⊤ ∧ ∀u ∀u' ∃y (A(y.here, u, u') ∧ □_O B(y.new) ∧ □_O' C(y.new)))`; crossing covers in strong
    4 the same way (`∀o … □_O ∀n (n ≡ o.keep → …)`).
* *So, on paper*: with N the method needs no `⇑` binders, `⟲` or tree-pattern formers at the bottom, and covers every
  dependency met so far (K, D, T, 4, B, 5, their strong forms) by one device.  The standard-language failures (Fine,
  KWZ) are not contradicted: N quantifies over definable sets of successors, the strength of Fitting's propositional
  quantifiers (his S5 repair), with Henkin-style (definable) comprehension.
* *Not covered*: walk contexts (the counterexample's object `y₀` is not visible at `p`, so no name describes it; `⇑`
  binders would be needed there).
* *To check next*: the closing step as a lemma (nested names, names inside names' bodies, both sides' roots
  interleaved); N's sequent rule against cut elimination (an `∃`-introducing rule like `cover`, expected to permute);
  completeness with N (a Henkin request per `◇Φ`, canonical extents); an explicit constant-domain example (strong 4)
  run through.
*Naming as a rule, and the remaining checks (2026-12-05, paper).*
* *The rule.*  N is an `∃`-elimination, the same shape as `ex_elim`, `optx_elim` and `cover`:
  ```
  Γ ⊢ ◇Φ      Γ, x:◇𝟙 ⊢ (◇_x ⊤ ∧ □_x Φ) → χ          (x fresh, not in χ)
  ──────────────────────────────────────────────  naming
  Γ ⊢ χ
  ```
  Equivalently a second `□`-introduction, "a necessity is what every named possibility meets":
  `Γ, x:◇𝟙, ◇_x ⊤ ⊢ ◇_x ψ` gives `Γ ⊢ □ψ` (so `□ψ ↔ ∀x:◇𝟙 (◇_x ⊤ → ◇_x ψ)`).  The two are interderivable
  classically.  In the sequent calculus they are one rule: `□ψ` on the right, kept, plus a fresh `x` with
  `◇_x ⊤, □_x ¬ψ` on the left.
* *(b) Cut.*  The rule keeps its principal formula and only adds facts about a fresh root, like `cover`: a cut on `□ψ`
  whose left premise ends in naming moves up into naming's premise (which still has `□ψ`), at smaller height; the fresh
  `x` does not meet the other premise.  No new principal case.  Fine.
* *(c) Completeness.*  One more request in the Henkin chain: a decided `¬□ψ` at `D` gets a fresh `x:◇𝟙` at `D`'s focus
  with `◇_x ⊤ ∧ □_x ¬ψ`, consistent by the rule (as `coverStep` by `Proof.cover`).  The canonical model then satisfies
  N's law: every object is a term, every `◇Φ` with term parameters is decided, and its name's extent is the set of
  worlds where its witness is opened, nonempty and inside `Φ` by the truth lemma (`◇_x`/`□_x` cases exist).  Sound
  for the models satisfying the law (full models do).  Fine.
* *(a) The closing step: world-level yes, object-level no.*  The argument above needs the creating side's knowledge at
  `c` to be uniform over `O`-worlds.  It is, **as long as it depends on `c` only through formulas**.  It fails when a
  parent root depends on a child **object** with a private property and is read back at the child.  Candidate (weak
  KTB with N), vocabularies `{ψ', B, E}` and `{θ, B, E}`:
  * `φ := ◇⊤ ∧ ∀y:□Var □∀z:□Var ((ψ'(z.here) ∧ ⇑(y.here = z.box p)) → B(y.new)) ∧ □∀w∃z (ψ'(z.here) ∧ E(z.here, w.here))`;
  * `¬ψ := □∃w θ(w.here) ∧ ∀y □∀w ∀z ((θ(w.here) ∧ E(z.here, w.here) ∧ ⇑(y.here = z.box p)) → ¬B(y.new)) ∧
    ∀u ∃y:□Var (y.here = u)`;
  * `φ ⊨ ψ` (at the successor: `θ`-witness `w`, `φ`'s `z` for it, `y` through `z`'s deposit: `B` and `¬B`).
  * The interpolant says "some successor where every `w` has an `E`-related `z` such that **every parent object through
    `z`'s deposit is `B` here**": `∀y` at `p` after `z`, read at `s`.  With `⇑` binders:
    `◇⊤ ∧ □∀w ∃z (E(z.here, w.here) ∧ ∀y:⇑(□Var) (⇑(y.here = z.box p) → B(y.box s)))`.  With names alone: none found.
    A name hides a set of **worlds**; `ψ'` is a property of **objects**, and a per-`u` name family cannot be indexed
    from inside `s` (the walk problem again).  Strong B's round trip also gives it.
* *Two kinds of missing variable side.*  Names are the variable side of plain `◇` (world-level); `⇑A` is the variable
  side of `⇑` (object-level, at the previous world).  Together they cover: the world-level crossings (two children,
  B's residual), the object-level single-child case, walk contexts.  Not covered: an object-level crossing at **two**
  children (a parent root through private-property objects of both, read at both): `⇑A` binds from one child only, and
  a round trip fixes the root before the other child is seen.  Hiding object properties across worlds would take
  possible objects with chosen contents, `◇∃z:A Φ(z) ⊢ ∃x:◇A (◇_x ⊤ ∧ □_x Φ(x.dia))` (N at type `A`, i.e. the
  possibilist Barcan formula with separation): not constant domains (as above), but the comprehension kept outside
  the cube.  Whether the two-child object-level case is a genuine failure: unchecked.
* *(d) Strong 4 and a constant-domain example.*  KWZ's explicit S4 example was not available (only the S5 ones, both
  with interpolants here).  A strong-4 cover over an arbitrary root of the other side is world-level (link
  `n ≡ o.keep` under `□_O`, the other side choosing its world, `n`, then `o`); a cover over a private-property object
  is the object-level case.  So strong 4 sits with the open two-child object-level case, consistent with Fine.
*Decided (user, 2026-12-05): `⇑` on variables (binders at a walk layer) is in the design; naming at every type is
acceptable as a flag that gives Craig.*  Naming at type `A`,
`N_A:  ◇∃z:A Φ(z) ⊢ ∃x:◇A (◇_x ⊤ ∧ □_x Φ(x.dia))`,
**does give the possibilist Barcan formula** at `A`, `◇∃z:A φ(z) ⊢ ∃x:◇A ◇_x φ(x.dia)`: take `Φ := φ` and use
`◇_x ⊤ ∧ □_x φ ⊢ ◇_x φ`.  It is that formula plus separation (the possible object has only `φ`-routes); the converse
fails in general (the formula alone allows a possible object present elsewhere too).  It does **not** give the classical
Barcan formula or `□`-BF: every object of a successor becomes the content of a possible object of home, never the value
of a necessary one (that is the strong forms' `cover`), `Var` objects still never cross worlds, and no `◇A → A` holds.
So: possibilist Barcan yes, constant domains no.  `N_𝟙` is the naming of worlds; with weak D it gives strong D, with 4
the witnessed join.
*Naming at every type: the paper check of the object-level cases (2026-12-05).*
* *The device: lift a closed child to its parent.*  With `N_A` every choice made at a successor can be replaced by a
  choice of a possible object at the parent, read through its contents (`x.dia`), and the successor itself by the
  extent of such objects.  Each side makes its own choices uniform by separation (the possible object has only
  contents satisfying that side's eigen formula, linked to earlier ones, with a fixed view), and the other side's
  choices become universals over possible objects, which that side realises by naming its own choices.
* *The single-child object case without `⇑` binders* (the weak-KTB candidate above):
  `χ := ◇⊤ ∧ ∀x:◇□Var (◇_x ⊤ → ∃u ∃x':◇□Var (◇_x' ⊤ ∧ □_x' [x present ∧ E(x'.dia.here, x.dia.here) ∧
  ⇑(x'.dia.box p = u)] ∧ ∀y:□Var (y.here = u → □_x' B(y.new))))`.
  * Left: given a nonempty `x`, take a world `s₀` of it, its `ψ'`-object `z₀` for `x`'s content, `u := z₀`'s deposit;
    name by `N_A` the `ψ'`-objects `E`-related to `x`'s contents with deposit `u` (nonempty, `s₀`); then every `y`
    through `u` is `B` at every world of `x'` (the left's `p`-fact).
  * Right: take `x :=` the name of its `θ`-witnesses (`N_A`, nonempty by `◇⊤` and `□∃w θ`); for the left's `u`, `x'`,
    a world `s` of `x'`: `w := x`'s content (`θ`), `z := x'`'s (`E(z, w)`, deposit `u`), `y` through `u`; `χ` says
    `B(y.s)`, the right's fact `¬B(y.s)`.
* *The two-child object case*: the same with one pair `(x, x')` per child, views `u, u'`, and `∀y (A(y.here, u, u')
  → □_x'_c B(y.new) ∧ □_x'_q C(y.new))`.  Everything sits at `p`: no return to either child is needed, so the
  crossing disappears.  The left fixes each view before naming that child's objects (separation); the right picks a
  world in each final extent.
* *The closing step in general.*  Close `c` (made by `◇Φ`) by lifting: `c`'s world to a name `O` (`N_𝟙`), each root at
  `c`, in derivation order, to a possible object whose extent lies inside the previous ones (the left's by `∃`,
  with separation; the right's by `∀`), views of `c`'s roots used outside `c` (B's deposits, 5's lifts, strong 4's
  covers `n ≡ o.keep`) to parent variables fixed inside the extents.  Pieces at `c` become `□` over the last extent,
  read through contents.  Each side's knowledge holds at every world of the extents it chose; the other side refutes
  at a world of its choice.  Dependencies through views and through private properties of objects are both absorbed.
  On paper this covers every system and strong form met so far at the bottom, **without `⇑` binders**.
* *Still needs `⇑` binders*: walk contexts (the walk's own world and its object `y₀` are not an extent's).
* *Expressibility used*: `□_x`/`◇_x` over possible objects, contents of several present possible objects at one world
  (`◇⁰` openings; a content is unique, so opening is deterministic), deposits of contents (`x.dia.box p`, typed by B).
* *Not yet checked*: the lifting lemma written out (nested children, folded earlier into `c`'s pieces, lift inside
  `c` first); that nonemptiness can always be kept (each `∃` extent is chosen inside a nonempty one, by a world the
  side already has).
*The lifting lemma (2026-12-05, paper, written out).*
* *Data.*  Tree interpolants with deferred binding: for a split sequent over a tree `T`, a multiformula `M` over `T`
  (common vocabulary) and recorded roots, each with a node, a side, and an eigen formula (its side's vocabulary,
  mentioning only earlier roots), in a linear order.  Invariant, on tree models (nodes embedded in worlds along the
  arrows `T` requires):
  * (IL) if `L` holds and every `L`-root satisfies its eigen formula, then `M` (the `R`-roots arbitrary);
  * (IR) if `R` holds and every `R`-root satisfies its eigen formula, then `¬M` (the `L`-roots arbitrary).
  Eigen rules only record a root.  At the end (the bottom) the roots are bound in order, `∃` for `L`, `∀` for `R`;
  each side can meet its eigen formulas in turn, since each is satisfiable given the earlier values (by its
  derivation, and below by N).
* *The closing step.*  A leaf `c` with parent `p`, made by side `L` from `◇Φ` at `p` through a name `O` (an `L`-root at
  `p`, eigen formula `◇_O ⊤ ∧ □_O Φ`); in the premise `R` has no formula at `c`.  The premise's roots: `c`'s roots
  `r₁ … r_k` (either side, each `rᵢ : Aᵢ` with eigen formula `εᵢ` at `c`), and roots elsewhere, of which those whose
  eigen formulas mention a **view** of some `rᵢ` (a term at another node built from it: B's deposit `rᵢ.box q`, 5's
  side value, which is a value of the parent term `boxtm (rᵢ.box new)`, B with 4's deposit at an ancestor) or which are
  strong-4 cover roots `o` with the fact `o.keep ≡ rᵢ` at `c`.
* *The lift.*  In the global order, replace each `rᵢ` (side `σᵢ`) by, at the same position:
  * for each view of `rᵢ` used outside `c` (and each cover root over `rᵢ`), a root `uᵢ` of side `σᵢ` at the view's node
    (for a side value, at `p`), committed first, with eigen formula
    `Gᵢ → ◇(Ext_{i-1} ∧ ∃z (εᵢ(z) ∧ λᵢ(z, uᵢ)))`, where `λᵢ` is the link (`⇑(z.box p = uᵢ)`, `⇑ⁿ(z.box a = uᵢ)` up the
    walk, `⇑(boxtm (z.box new) ≡ uᵢ)`, or `z ≡ uᵢ.keep` for a cover);
  * a possible object `xᵢ : ◇Aᵢ` at `p`, side `σᵢ`, eigen formula
    `Gᵢ → (◇_xᵢ ⊤ ∧ □_xᵢ (Ext_{i-1} ∧ εᵢ(xᵢ.dia) ∧ λᵢ(xᵢ.dia, uᵢ)))`, satisfiable by `N_{Aᵢ}` given the `uᵢ` above.
  Here `x₀ := O`, `Ext_j` says `x₀ … x_j` are present (so the extents are nested), `εᵢ` reads every `r_j` as `x_j.dia`,
  and `Gᵢ` is the conjunction of the **other side's** earlier conditions `Cond(x_j)`, with
  `Cond(x_j) := ◇_x_j ⊤ ∧ □_x_j (Ext_{j-1} ∧ λ_j(x_j.dia, u_j))` (common vocabulary: presence, `≡`, links; no `ε`).
  Roots that read a view now read `uᵢ`.
* *The new matrix.*  Normal form `M ≡ ⋁_S (⋀_{k∈S} Q_k ∧ ⋀_{k∉S} ¬Q_k ∧ C_S)`, `Q_k` the pieces away from `c` (they no
  longer mention `c`'s roots, and a formula elsewhere reads `c`'s world only through `□`/`◇` over all successors, so
  they do not depend on where `c` is), `C_S` a combination of `c`'s pieces.  Let
  `M'' := ⋁_S (⋀ ±Q ∧ □_x_k C_S[r_j := x_j.dia])` and `M' := H₁(H₂(… H_k(M'') …))`, with `Hᵢ(Z) := Cond(xᵢ) → Z` for an
  `R`-root and `Cond(xᵢ) ∧ Z` for an `L`-root.
* *(IL) for `M'`.*  If an `R`-condition fails, `M'` holds at that point (the earlier `L`-conditions hold by their eigen
  formulas, whose guards held).  Otherwise every condition holds, and for each world `s` of `x_k`'s extent the
  premise's (IL) applies with `c ↦ s`, `r_j ↦ x_j.dia(s)`: `s` is a successor of `p`, so every arrow `T + c` asks of `c`
  holds (`4`, B, 5, T alike; under T `s` may be `p`); `O` is present and `Φ` holds (`□_O`); the `L`-contents satisfy
  their `ε`; roots reading views satisfy theirs, since the links fix the views.  So `M(s)` for every `s`; the `±Q` are
  the same at every `s`, so the same `S` works and `□_x_k C_S` holds: `M''`.
* *(IR) for `M'`.*  If an `L`-condition fails, `M'` fails.  Otherwise the `R`-roots meet their (now unguarded)
  conditions, the last extent is nonempty, and at any world `s` of it the premise's (IR) applies (`R` has no formula at
  `c`, so every embedding of `c` is allowed): `¬M(s)`, so for the `S` of the true `±Q`, `¬C_S(s)`, refuting `□_x_k C_S`:
  `¬M''`.
* *Variants.*  A branch made by `R`: the same for `¬M`, then negate (Craig is symmetric).  A branch made by D's
  seriality: a name from `◇⊤` (`N_𝟙`), given to either side.  Children of `c` already closed: their lifted roots are
  roots of `c` of type `◇B` and lift again, to `◇◇B` at `p`.  A witness opened at `c`: a presence condition in `Ext`.
  Strong B's cover from `p` into `c` (a root at `c` read off a `p`-object) is an ordinary root of `c`.
* *Verdict.*  The lemma holds on paper for every system and strong form: no binding obligation is ever left at a
  closed child, no `⇑` binder is needed at the bottom, and the interpolant is in the common vocabulary (eigen formulas
  stay in the recorded data).  What it uses of the language: possible objects of every type (including `◇` of `◇`
  types), presence and content opening, `≡` at modal types, `⇑` inside a successor back to `p` (links), and N at every
  type (soundness: models satisfying it).  Walk contexts still need `⇑` binders for the walk's own roots at the end.
*Which Craig (2026-12-05, for the user's decision).*
* *(T) Tree to tree.*  Hypotheses split over a context's tree (any walk), jointly inconsistent: a **tree interpolant** on
  the same tree (binders located at nodes, alternating, and a multiformula over the nodes), common vocabulary.  It is
  the method's invariant, at the end with the remaining roots bound at their nodes, so it comes with the method.  No
  language change: located binders are part of the interpolant's format, not formulas.  Needs N (all types) for B, 5
  and the strong forms of 4, B, 5; K, D, T, 4 weak and strong T, D need nothing.
* *(O) At the origin of a walk.*  `φ ⊢ ψ` at a context whose focus starts its walk: a **formula**.  Corollary of (T)
  when the tree is the focus alone (presented contexts: variables at one place, the classical statement).  Same
  flags as (T).  If the context keeps popped branches (a `Ctx.Reach` context after `⇑`), their parts must be folded:
  their roots are free context variables, not eigenroots, so lifting does not apply; a description of the branch
  (`craigGen`'s `descAt`, with B's deposits as `◇∃w ⇑(w.box p = u)`) is the expected route.
* *(G) Fully general.*  `φ ⊢ ψ` at any formula context: a formula.  (T) plus turning a tree interpolant on the walk into
  a formula at the focus, which needs `⇑` binders (the walk counterexample fails without them, even in K), plus the
  popped-branch descriptions of (O).
* *Recommendation.*  Build (T) as the theorem and (O) as its corollary; (G) after `⇑` binders.
*The user (2026-12-05): (T) is the correct general statement for this logic; (G) as well if `⇑` binders give it.*
* *(T) stated as a sequent.*  A context `C` (a tree with a walk) and a two-sided tree sequent `Γ ⊢ Δ` of formulas located
  at `C`'s nodes, split `Γ = Γ₁ ∪ Γ₂`, `Δ = Δ₁ ∪ Δ₂`.  If it is derivable, there is a tree interpolant `I` on `C` in the
  common vocabulary of `(Γ₁, Δ₁)` and `(Γ₂, Δ₂)` with `Γ₁ ⊢ I, Δ₁` and `I, Γ₂ ⊢ Δ₂`.  The entailment form is `Γ₂ = Δ₁ = ∅`:
  "the located formulas `Γ₁` entail `I`, which entails one of `Δ₂`".  "Jointly inconsistent" was the refutation form
  (`Γ₁ ∪ ¬Δ₂ ⊢ ⊥`), the same statement.  A tree interpolant: binders located at nodes (in an order, alternating),
  then a combination of located formulas.
* *(O)*: correction, presented contexts are structural in V13 (§1.2), so (O) needs no "presented" restriction; it is (T)
  at a context whose tree is its focus alone.  Contexts with popped branches are covered by (T) directly.
*`⇑` types versus `⇑` binders (the user's question, 2026-12-05).*  The design makes variables follow formulas; T and 4
were built simplified (T's identity view became the address `x.here`, 4's composite move the step `keep`/`box d`
instead of type formers with their own rules).  The same holds for `⇑`:
* A type `⇑A` at `l` (reached from `p`) would have the objects of `A` at `p`, with an introduction `uptm t` (`t : A`
  at `p`) and an elimination `x.up : A` at `p`, mirroring `boxtm` and `x.box`.  Since roots carry their layer (§1.3),
  a variable `x : ⇑A` at `l` **is** a root of type `A` at `p`: `x.up` is that root, `uptm` is the identity, and its
  values at `l` are the existing steps (`x.box l` for `A = □B`).  So `∀x:⇑A` simplifies to the `⇑` binder, as T's and
  4's formers simplified to address steps.  Products split into one binder per layer.
* *The one place it does not simplify*: `⇑` under `□`/`◇`.  `□(⇑A)` at `p` would be a family of `p`-objects indexed by
  successors.  Under B these are deposits (`z : □□A`, `(z.box s).box p`), so they reduce to existing types; without B
  they would be new objects (a choice of a home object per successor).  Craig does not need them.  So: `⇑` types at
  binder level = `⇑` binders; nested `⇑` is a separate question, new only without B.
* *Compared with T and 4 (the user's question).*  Their formers are **arrow** modalities: the object side is an address
  step typed by `Tree.Arrow` (`box` along `refl`, which needs T; along `trans`, which needs 4; B's deposits along `symm`;
  5's side values along `eucl`).  Unsimplified, T's type would hold objects along the reflexive arrow (= `A` itself)
  and 4's along the composite arrow (= `keep`); switched off, the arrow is absent and the former is not typed, so it
  adds nothing.  Nested (`□` of them) they reduce too (`□(T A) ≅ □A`).  `⇑` is the one **walk** modality: it undoes
  the last move in every system (S0 has it with K), arrow or not.  At binder level that costs nothing (the root sits in
  the previous layer; its values here come along the forward move).  Nested under `□` it would refer back to home
  with no arrow to carry it, which is why it is new without B; with B the move back is an arrow and it reduces to
  deposits.  Keeping the parallel: type nested `⇑` only along an arrow back (B), and keep binder-level `⇑` in every
  system.

**5.20 Plan: Craig for the whole cube (2026-12-05, agreed with the user; work waits on the user's go-ahead).**

*Decisions in force.*
* Target theorem **(T)**: Craig tree to tree, at every context, the interpolant a tree interpolant on the same tree
  (§5.19, "(T) stated as a sequent").  Corollary **(O)**: at a context whose tree is its focus, a formula.  **(G)**
  (a formula at every formula context) afterwards, with `⇑` binders.
* **Naming at every type** (`N_A: ◇∃z:A Φ ⊢ ∃x:◇A (◇_x ⊤ ∧ □_x Φ(x.dia))`, an `∃`-elimination rule) is a flag outside the
  cube.  It is needed for B, 5 and the strong forms of 4, B, 5; K, D, T, 4 (weak) and strong T, D need nothing.  It gives
  the possibilist Barcan formula, not constant domains.
* **`⇑` binders** are the binder-level form of `⇑` types (roots carry their layer).  Nested `⇑` types are not built;
  if ever wanted, typed only along B's arrow back, where they reduce to deposits.
* Withdrawn: B1's permutation lemma, the semantic chain route, `⟲`, tree-pattern formers, the ancestor binder as a
  separate former (it is the `⇑` binder).
* Kept: Craig A (`SeqCraig`, `SubstEta`, `CraigGen`), whose multiformulas, wraps and lowering are reused.

*Milestone 1: (T) and (O) for K, D, T, 4 and strong T, D (no flag).*
1. **Tree interpolants** (new file, `QML_v13_TreeItp`): the data (recorded roots with node, side, eigen formula, in
   order; a multiformula over the tree), semantics on tree models (embeddings of nodes along arrows), invariants (IL)
   and (IR), final binding at the end.  Reuse `MF`, pieces, `Hyp.Equiv`.  About 1 000-1 500 lines.
   *Status (2026-12-06): 1a built* (`QML_v13_TreeItp`, about 400 lines): `MF.sat`, `Rec`, `TItp` (an extended
   context `X` with `C.In X`, records, the multiformula, the two halves on `Model.{0}`), the axioms, `swap`, `inv`
   (one-premise rules on the same tree, stated as "the premise fails wherever the conclusion does"), `orComb` and
   `andComb`, `recordFirst`/`recordSecond`, and `Der.onTree`.  *Decision*: two premises never clash, because the
   second is taken on the first's extended tree (`Der.onTree`, height-preserving), so the records add up with no
   renaming; Maehara recurses on height.  *Next, 1b*: what a record promises (its side can meet its eigen formula
   wherever its part of the conclusion fails), and the final binding at the end.
   ⚠ *1b on paper (2026-12-06): flat records cannot be bound as a prefix at the end.*  Domains may be empty (V13's
   `Frame.Dom` has no nonemptiness; `craigGen` handles it explicitly), and a record from a branch that "did not
   happen" (the left premise of `orComb` when only the right one fails) may have an unsatisfiable eigen formula.
   Then `∃x (M₁ ∨ M₂)` is false where `M₂` is true, so the prefix at the end is unsound; binders must keep the
   scope of the rule that made them, as in Craig A.  *Proposed fix*: the multiformula gets **binders annotated with
   their eigen formula** (`ex r e B`, `all r e B`), placed at the eigen rule, and the invariant reads it two ways:
   `M^L` (the first part's binders `∃x (e(x) ∧ B)`, the second's `∀x B`) for `Δ₁ ⊢ M^L, Θ₁`, and `M^R` (the first's
   `∃x B`, the second's `∀x (e(x) → B)`) for `M^R, Δ₂ ⊢ Θ₂`.  The plain reading `M` lies between
   (`M^L → M → M^R`), so it is the interpolant; the annotations keep the uniformity the closing step needs.  Flat
   records go.  *Still open*: turning a binder into a formula at the end needs the bound root to be readable in a
   context where it is the last entry, while atoms live in larger trees; either a substitution into the target
   context sending the bound roots to slots (unbound later entries hidden), or lowering past unused entries of any
   type (Craig A's lowering covers local types only).
   *Status (2026-12-06): 1b built* (`QML_v13_TreeItp` rewritten, about 600 lines, `qbuild` clean).  `MFB`: hypotheses,
   `∧`, `∨`, and `bind r T first e B` (a root of a type, its part, its eigen formula).  Readings `satL`, `satR`,
   `satP` with `satL_P`, `satP_R`, and `neg_sat` (negation exchanges them).  `TItp` is now just the multiformula, its
   symbols and the two halves (no extended context, no record list).  Rebuilt on it: `swap`, the axioms (the crossing
   atom read at its place with no route, `Hyp.atPlace`), `inv`, `orComb`/`andComb` (both premises on the same
   tree), and `bindFirst`/`bindSecond` (the eigen rule's content as three semantic conditions: fitting, a witness
   where the part fails, and the other part not seeing the root).  *The end, option 1*: `MFB.FScoped` (hypotheses at
   the focus with no route, each binder binding the fresh root), `MFB.conv` (hypotheses moved to the focus, binders
   as `∃`/`∀` over `WFF.abstractFresh`), `sat_ex_abstractFresh`/`sat_all_abstractFresh` (the substitution lemma
   plus agreement), `MFB.sat_conv` (the formula reads as `satP`), `MFB.occ_conv`, and ⭐`TItp.formula`: a tree
   interpolant readable at the focus is one formula with `Δ₁ ⊢ χ, Θ₁` and `χ, Δ₂ ⊢ Θ₂`.  No lowering was needed: a
   binder's body is read in the context with its root as the newest entry, which is where the eigen rule put it.
   *Next, step 2*: Maehara over cut-free `Der`, rule by rule, discharging the semantic conditions; and keeping the
   hypotheses readable (`FScoped` at the end), which with one node is the axioms' placement plus the binders'
   order.
   *Status (2026-12-06): step 2 built* (`QML_v13_TreeCraig`, about 950 lines, `qbuild` clean, no sorry).
   `MFB.Placed` (hypotheses on the tree with no route, binders binding the next entry of their place, openings
   at witnesses of the tree) and `TStmt` (every split has a placed tree interpolant).  Generic lemmas carry the
   rule content as semantic conditions: `oneL`/`oneR`/`twoL`/`twoR` (premise additions hold or fail wherever
   the principal formula does), `zero` (reflexivity: no principal formula), `eigen_first` (a new root at any
   context of the tree; `∃L`, `∀R`, `cover`).  Non-propositional rule content is read off one-rule derivations
   by soundness (`sat_left_rule`, `sat_right_rule`), so no rule needs its own semantic lemma.  Rules: axioms,
   `⊥`, `⊤`, the connectives, `⇑`, `∀L`/`∃R`, `□L`, `◇⁰R`, reflexivity, replacement (across the parts the
   equation, read at its place, joins the interpolant, as Craig A), `∃L`/`∀R`, `cover` (the fact is the eigen
   formula; `≡` and the laws' facts use no relation symbols, `WFF.occ_eqH`, `Cover.occ_says`), and `◇⁰L`.
   *Decision*: `◇⁰L` changes the tree (the witness opened), so the multiformula gets a fourth former, an
   **opening** `opn y first B` (read `◇⁰_y B` in the first part, `◇⁰_y ⊤ → B` in the second; negation swaps
   them; at the end `◇⁰_y` and `◇⁰_y ⊤ → ◇⁰_y`), added to `QML_v13_TreeItp` with every reading, `neg_sat`,
   `FScoped`, `conv`, `sat_conv`, `occ_conv`.  This is the "◇⁰ only records" of the plan.  ⭐`Der.tstmt`:
   every cut-free derivation gives `TStmt`, given `Closing` (`□R` and D's branch: Craig's statement passes
   from the premise's tree to the conclusion's), which is step 3.  ⚠ *For step 3*: `Closing` is stated as
   "`TStmt` of the premise gives `TStmt` of the conclusion"; if closing needs more than `Placed` from the
   premise's interpolant (e.g. which pieces lie on the new branch), `TStmt` grows that invariant first.
2. **Maehara with deferred binding** over cut-free `Der`: every rule case; eigen rules (`∀R`, `∃L`, `◇⁰`, `cover`)
   only record; branching rules combine as in Craig A; `⇑` rules move pieces.  Mostly an adaptation of `craigA`.
   About 1 500-2 500.
3. **Closing a branch without views** (K, D, T, 4): Shannon normal form over the pieces away from the branch, then `◇`
   or `□` of the branch's part with its roots bound inside; validity because nothing outside reads the branch.
   About 800-1 500.
   *Step 3 on paper (2026-12-06): the risk recorded at step 2 is real; two changes are forced, one choice is open.*
   * **`Closing` as stated is not provable.**  Binders keep the scope of the rule that made them (1b), so an eigen rule
     at the parent `p` (or at any node other than the new leaf `c`) inside `□R`'s premise leaves its binder *inside*
     the branch's scope: `◇_c (∀x@p …)` for the side that made `c`.  A formula needs `∀x ◇(…)`.  Read off the
     premise's interpolant alone that is `∃v ∀o → ∀o ∃v`, fine for the first part, but the second part needs
     `¬Θ₂ ∧ Δ₂ → ∃o ∀v ¬B(o, v)` from `∀v ∃o (e(o) ∧ ¬B(o, v))`: the order of `∃o` and `∀v` is wrong, and nothing in a
     `TItp` (one witness per binder) fixes it.  So `TStmt → TStmt` is Craig for the conclusion over again.
   * **Forced change A: per-object readings** (the free-root invariant of the paper check, kept under scoped binders).
     In its own part a binder reads "some object satisfies its eigen formula, and **every** such object works":
     `sL(bind x own e B) = (∃o e(o)) ∧ ∀o (e(o) → sL B)`, `sL(bind x other e B) = ∀o sL B`; one reading, the other part
     read through negation: `TItp` becomes `Δ₁, ¬Θ₁ ⊨ sL M` and `Δ₂, ¬Θ₂ ⊨ sL M.neg`.  The plain reading still lies
     between (`sL M → satP M → ¬ sL M.neg`), so `TItp.formula` stands.  Everything built carries over: the eigen
     rules give the per-object fact directly (the premise's interpolant works at every object satisfying the eigen
     formula, since the eigen formula is exactly what the premise adds), so `bindFirst`'s witness condition splits
     into "some object satisfies `e`" and "every such object makes the premise's part fail".  With it the reorder is
     valid when **(U)** the moved binder's eigen formula and domain do not read `c` (its world or roots): `x`'s
     existence is read off one instance of the branch and holds at all.  (U) is the K, D, T, 4 condition (roots of
     `c` are seen only at `c`; formulas elsewhere read `c` only through `□`/`◇` over all successors); under B it
     fails exactly through deposits, matching §5.19.
   * **Forced change B: a branch is a binder of worlds.**  Closing is then trivial semantically, for **every** system:
     the owner reads `∃v (R w v ∧ B)`, the other part `∀v (R w v → B)` (no eigen formula needed).  All the work moves
     to the conversion into a formula: pieces away from `c` inside `c`'s scope (atoms and binders at `p`, at
     ancestors, at open siblings, openings) are pulled out:
     * atoms by Shannon (`π[M] ≡ (A ∧ π[M[A:=⊤]]) ∨ (¬A ∧ π[M[A:=⊥]])`, `A` uniform over the scope `π`);
     * binders by the pull with a **guard**: for `x` owned by the first part, `π[bind x B]` becomes
       `π[⊥] ∨ bind x π[B]`, dually `π[⊤] ∧ bind x π[B]` (`π[⊥]`: the scope has no instance, e.g. `□⊥`, `□∀z ⊥`;
       a formula at `p` with no relation symbols).  Checked on paper in both readings: if `π[⊥]` fails some
       instance exists, (U) moves `x`'s existence out of it, and monotonicity moves the rest; the other reading is
       monotonicity alone.
     * a binder inside a connective under the scope moves out of the connective first (`(bind x B) ∨ D` to
       `D ∨ bind x (B ∨ D)`, dually), duplicating `D`; the measure is the number of non-`c` formers under `c`'s scope.
     When only `c`'s pieces are left under its scope, the scope is one formula at `p` (`◇` or `□` of `conv`), an
     atom placed at `p`.
   * **Also needed**: (U) formally, a lemma that a formula at a context whose focus and walk avoid the leaf `c` does
     not read `c` (an agreement lemma "off a leaf"; `sat_agree` needs agreement on the whole tree, and
     `CraigGen`'s lowering covers local types only).
   * **Open choice: where the conversion happens.**  (i) At the close, as planned: `TStmt` keeps placed multiformulas
     on the current tree, and step 3 is the normal form.  (ii) At the end: a branch former in `MFB`, `Closing`
     becomes a few lines for every system, and the normal form is part of step 4's conversion (with (U) as its
     side condition, which is where weak B's failure would show).  (ii) separates what is valid everywhere (the
     tree interpolant with branch formers, for all of the cube) from what needs K, D, T, 4 (turning it into a
     formula), and milestone 2 reuses its closing unchanged.  Recommended: (ii).
   * *Cost* (guess): A, 300-500 lines (a rewrite of the readings in `TreeItp`, local edits in `TreeCraig`); B's former
     and closing, 200-400; the normal form with guards and (U), 1 500-2 500.
   * *Decided (the user, 2026-12-06)*: (ii), the conversion at the end.
   *Status (2026-12-06): step 3 built* (`qbuild` clean, no sorry).  (A) per-object readings in `TreeItp`: only the
   own-binder clauses changed (`satL` of a first-part binder, `satR` of a second-part one, `neg_sat` redone);
   `bindFirst`'s witness condition is now "some object satisfies `e`, and every such object makes the premise's part
   fail", which `∃L`, `∀R` and `cover` give at once.  (B) `MFB.branch p c first B` (`◇` for its owner, `□` for the
   other; `FScoped` when the body is the node's alone, converted to `◇`/`□`, with `sat_conv` and `occ_conv`);
   `Placed` for it; `TStmt.box_first`/`boxR` and `TStmt.serial` close a branch in every system.  The `Closing`
   hypothesis is gone: ⭐`Der.tstmt` gives `TStmt` for every cut-free derivation, in every system.  What is valid only
   for K, D, T, 4 is now concentrated in step 4: the normal form that moves other nodes' pieces out of a branch's
   scope (Shannon, guards, (U)), before `TItp.formula`.

4. **Assembly**: (T) for these systems; (O) by binding at the focus, with ND proofs by completeness (`proves_iff`,
   countable signature, as `craigGen`).  About 500-1 000.
   *Step 4 on paper (2026-12-06): the normal form, three issues the plan missed, and the design.*
   * **The pulls.**  Inside a branch's body, an *outermost* piece away from its node `c` (its path from the branch
     passes only `c`'s binders, openings and branches and the connectives: a one-hole context `K`, the branch on
     top) comes out by one of three templates:
     * a closed piece `S` (an atom, or a branch elsewhere whose body is already local): `K[S] ⇝ (S ∧ K[⊤]) ∨ K[⊥]`;
     * a first-part binder at `q ≠ c`: `K[bind x D] ⇝ K[⊥] ∨ bind x K'[D]` (`K'`: below);
     * a first-part opening: `K[opn y D] ⇝ K[⊥] ∨ opn y K[D]`.
     Each is a **sandwich** (`satL M → satL M'`, `satR M' → satR M`, every environment).  A sandwich is invariant
     under negation, so the second part's templates are the first's negated (`⊤`, `∧`).  Validity: what is away
     from `c` reads only its focus's ancestors, which avoid `c`'s subtree (`sat_agreeP`, below, (U)); and where
     `K[⊥]` fails some instance of `K` is reached, whose binder gives the existence of `x` for all instances
     (per-object readings, step 3).  Termination: the number of formers away from `c` in the body; each template
     replaces a branch by at most two with fewer.  Bottom-up: inner branches are made local first.
   * ⚠ **Issue 1, names.**  Both premises of a binary rule are on the same tree, so sibling binders at one place
     take the **same name**.  A pull puts `K`'s siblings under `x`; a later pull of a sibling binder then nests two
     binders of one name, and `x`'s body is captured.  Some renaming is unavoidable (`□(∃x D ∨ ∃w E)` needs
     `∃x ∃w □(D ∨ E)`).  *Design*: `K'` is `K` with its **siblings shifted**: `x`'s entry inserted at its index
     in its layer (a de Bruijn shift: names at or above it go up one), exact by `sat_move` (a move with `ν`).
     Rejected: unique names from 1a's extended trees (atoms then carry other premises' entries, and dropping them
     needs usage tracking through the derivation); lazy weakening formers (renaming formers under pulls).
   * ⚠ **Issue 2, closed leaves.**  An atom pulled out of `c` has `c` in its tree; at the end it must be read
     where `c` is not.  *Design*: placement for the normal form (`PlacedN`) constrains atoms and eigen formulas
     only on their **focus's ancestors** (those layers within the current tree's); `Placed` gives it, and pulled
     pieces keep it.  At the end each atom is lowered to its path (`WFF.lowerPath`, which exists; it needs the
     slots at ancestors, true for (O): a one-node context, all slots at the root).
   * ⚠ **Issue 3, labels.**  A branch's label is the counter at its making; after pulls, the branches enclosing a
     piece are its ancestors only, so the labels are not the conversion's `Y.new`.  *Design*: the conversion reads
     the multiformula **through a map of positions** (`ρ`, updated at each branch to `Y.new`), atoms moved along it
     after lowering; names need no map once shifted (consecutive along every nesting path).
   * *Scope*: (O) at one-node contexts.  A branch-free (T) at larger trees needs slots off the paths handled;
     deferred.
   * *Order*: (a) `sat_agreeP` (K, D, T, 4: environments agreeing on the focus's ancestors satisfy the same
     formulas; this is (U)); (b) `PlacedN` and the readings' agreement lemma; (c) one-hole contexts, the instance
     lemma, the templates; (d) the shift (contexts, hypotheses, multiformulas, readings); (e) the normal form;
     (f) the conversion by moves and (O).  Cost (guess): 2 500-3 500 lines.
   *Status (2026-12-06): (a)-(d) built, uncommitted* (`qbuild` clean, no sorry).  (a) `QML_v13_SatPath`:
   `Tree.Ref.anc`, `Env.AgreeP`, `sat_agreeP`.  `Placed` now records each binder's eigen formula (on the tree,
   same slots, at the root's place or at a strong law's `CoverAt`) and that nothing lies below a new branch.
   (b)-(d) `QML_v13_TreeNorm`: `PlacedN` (`Placed.toN` without B, 5 and strong 4), `Away`, `MFB.agreeOff`;
   `Env.Off`, one-hole contexts `Hole` with `monoL`/`monoR`, `Hole.Corr` with `transportL`/`transportR`,
   sandwiches `MFB.Sand` (`neg`, `plug`, `TItp.sand`), the five templates (`sand_closed`, `sand_opn_first`,
   `sand_opn_second`, `sand_bind_first`, `sand_bind_second`; no instance lemma needed: a case split on the
   piece's truth, uniform over the instances by (U)); the shift (`shiftN`, `Tree.shift`, `Ctx.shift`,
   `Hyp.shift`, `MFB.shift`, `MFB.sat_shift`, `PlacedN.shift`, `MFB.sibOK_shift`).  *Next, (e)*: hole tree
   accounting, siblings shifted (`Corr` from placement; needs the trees' openings typed), placement of the
   templates' results, the decomposition at an outermost piece away from `c`, and the recursion.
   *Status (2026-12-06): (e) built, uncommitted* (`QML_v13_TreeNorm`, about 2 300 lines; `qbuild` clean, no
   sorry).  ⭐⭐⭐`MFB.normal` (K, D, T, 4): every multiformula placed for the normal form (on a tree whose
   openings are typed, `Tree.OpenOK`) has a **local** one (`MFB.Loc`: each branch's body has no piece outside its
   node's subtree) between its readings, placed on the same tree, with no new relation symbols.  Pieces:
   `Hole.tr`/`Pl`/`placedN_plug` (placement split at a hole), `MFB.cnt` (pieces outside a set, branches not
   entered), `Hole.decomp` (an outermost piece), `Hole.shiftSib` with `corr_shift` and `pl_shiftSib`,
   `PlacedN.restrict`/`grow`/`congr`, `pull_step` (the five templates with their placement), `pullAll`
   (recursion on the count).
   *(f) on paper: the conversion.*  Two things remain between a local multiformula and a formula.
   * Atoms carry layers off their path (closed branches beside them).  Each atom is lowered to its path
     (`WFF.lowerPath`), which needs the path to keep the slot counter: placement gains "slots only on the focus's
     ancestors" (true for (O): every derivation tree's slots are the one-node context's).
   * Branch labels are the counters at their making, not the conversion's `Y.new`: the conversion reads the
     local multiformula through a position map `ρ` (updated at each branch to `Y.new`), the lowered atoms moved
     along it (`sat_move`); binder names need no map (the normal form keeps "next entry").
   Then (O): `Der.tstmt` → `Placed.toN` → `MFB.normal` → conversion → one formula at the one-node context,
   ND by completeness as in `craigGen`.  Cost (guess): 800-1 400 lines.
   *(f) as built (2026-12-06, uncommitted; `qbuild` clean, no sorry).*  Simpler than the paper note: **no map of
   positions**.  `Ctx.Inc` lets a formula pass between contexts differing only in their branch counter, so a
   branch converts at the context whose counter is its own label (`Ctx.withBd`); placement records that a
   branch's label is above every label of its tree (`Placed`, `PlacedN`), and that atoms have no `⇑`.  The slot
   question disappears at contexts with **no slots** (`sd = 0`, e.g. world languages): every tree then has none,
   so an atom's path (`Ctx.pathOf`, `WFF.toPath` by `pathSupp`) keeps the counter.  `QML_v13_TreeConv` (about
   450 lines): `MFB.FS` (readable at a context), `MFB.convN`, `sat_convN`, `occ_convN`, `MFB.toFS` (a local
   placed multiformula is readable at a one-node context), ⭐⭐⭐`craigOne` (K, D, T, 4 with strong T and D, every
   type: a cut-free derivation at a one-node context with no slots, split in two, has an interpolant formula
   there), `craigOne_root` (world languages), ⭐⭐⭐`craigOneND` (natural deduction, by cut elimination and
   completeness).  **Milestone 1's (O) is done.**  Left of milestone 1: a branch-free (T) on larger trees
   (slots off the paths; not needed for (O)); the walk contexts wait for milestone 3 (`⇑` binders).

*Milestone 2: every system, with the naming flag.*
*Step 5 on paper (2026-12-06): the naming rule's semantics.*
* *The rule*, as an `∃`-elimination mirroring `cover`: from `◇∃z:A Φ` at `Γ` (`WFF.dia (.ex A Φ)`) and a derivation of
  `χ` at `Γ.addEntry (.decl (◇A))` from the fact `◇_x ⊤ ∧ □_x Φ(x.dia)` (`x` the new root; `Φ` moved under `□_x`'s
  opening and instantiated at the content address), infer `χ`.  Sequent form: the same with the principal formula
  on the left.  Syntax, substitution and moves follow `cover`.
* ⚠ *The law it needs is not structural.*  `N_A` asks for a possible object whose contents satisfy a **formula**.  A
  frame law "every object of a successor is the content of a possible object present there alone" would give it, but
  the canonical model's possible objects are term-denoted (`CanonPos`: `diatm y s`, present where the witness is),
  and no term names a single successor, so that law fails canonically.  What the canonical model gives is the
  **definable** law, as Henkin's condition: for every context, environment and `Φ`, `◇∃z Φ` true implies some
  possible object with nonempty extent and `Φ`-contents (`Model.Names`, a condition on models like `Model.Full`,
  but not automatic).  Soundness for models with `Names` is immediate.
* ⚠ *Completeness then needs the canonical model to satisfy `Names` at every environment*, not only at the
  canonical one (`truth` is for `env H`).  Route: every environment over the canonical model fitting a tree is the
  canonical one pulled back along a move of positions and a substitution of terms (canonical objects are term
  values, `term_of_obj`; worlds are positions of the limit), so `sat_move`/`sat_subst` and the truth lemma reduce
  `Names` to the Henkin request for `◇∃z Φ` (substituted), added to the construction.  New machinery: the
  environment lemma, the request, its consistency.  Cost (guess): step 5 from 800-1 500 to 1 500-2 500 lines.
* *Decided (user, 2026-12-06): the definable law* (option 1 of the discussion: Henkin comprehension, `Model.Names`
  under the flag; rejected: a structural law with singleton possible objects, which breaks the truth lemma for
  `∀x:◇A`; postponing N behind `⇑` binders; semantic-only Craig).  The environment lemma is expected to serve
  canonicity too (metatheory to-do §9).
* ⚠ *Step 5a started, then paused (2026-12-06): the sequent rule breaks cut elimination.*  Built (saved as
  `docs/wip/naming-step5a.patch`, reverted from the tree): the flag `ModalSys.Naming`, `WFF.nameFact`, the ND rule
  `Proof.name`, `Model.Names` and soundness, completeness under a temporary `Naming = false`, the sequent rule
  `Der.name` (principal `◇∃z:A Φ` kept on the left, a fresh `x : ◇A` with the fact) and its ND translation.
  The plan's "its cut case permutes, as `cover`" is wrong: `cover` has no principal formula, naming has one, and
  it is compound.  When the cut formula `◇∃zΦ = ¬□¬∃zΦ` is introduced on the left (`→R`) and principal for
  naming on the right, the reduction gives `□¬∃zΦ, Δ ⊢ Θ` and `fact(x), Δ ⊢ Θ` (both by cuts on the same formula
  at smaller height), and closing them needs `Δ ⊢ □¬∃zΦ, Θ` from the second: naming applied to a formula no longer
  there, i.e. the cut again.  This is the usual failure for non-geometric axioms (Negri: rules from axioms are
  cut-admissible when the formulas involved are atomic).  So: the tree Craig method needs cut-free derivations in
  a calculus with naming, and syntactic cut elimination does not give them.
  *Ways on (for the user):* (a) an analytic form of naming on tree sequents (acting on a child, a root at it and
  the tree, not on `◇∃zΦ`); unclear that one exists, since "present only where `Φ` holds" is not local;
  (b) **cut-free completeness** of tree sequents with naming for models with `Names` (a countermodel from a failed
  proof search), which gives cut-free derivations semantically, for every system, and leaves `Der.tstmt`'s
  naming case an ordinary eigen rule (eigen formula = the fact; the witness from `Names`); (c) another interpolation
  method for the systems with naming.
* *Analytic forms of naming tried (2026-12-06, paper, the user's questions).*
  * *Naming at the child* (the rule acting after `◇` and `∃z` are decomposed: child `c`, root `z` at `c`, `Φ(z)` at `c`
    on the left, a fresh `x` at the parent with the fact).  It removes the stuck case above: `Δ ⊢ □¬∃zΦ, Θ` follows
    cut-free from `fact(x), Δ ⊢ Θ` (`□R`, `∃L`, the child rule), and the cut moves to the smaller `□¬∃zΦ`.  But its own
    principal `Φ(z)` at `c` is arbitrary, and when it is the cut formula, discharging `x` needs every world where `x`
    is present identified with `c`: the obstacle does not descend, it becomes "where is `x` present".
  * *Singleton naming with a merge rule* (labelled style, atomic premises, worlds identified by a map of trees):
    analytic in principle (Negri's geometric rules), but needs structural marks, node merging and a canonical quotient,
    and the structural law.  Not liked (user).
  * *Diagnosis.*  Naming makes **new extents**, which no term describes (cf. D18: terms never make new extents).
    Cut-free derivations reason about objects only through terms and roots, so eliminating a named object in a cut
    means saying where it is present.  Every form of naming meets this, with or without separation (plain possibilist
    Barcan too), `N_𝟙` included.
  * ⭐*The user (2026-12-06): a principle that does not allow cut elimination is the wrong principle.*  Naming is set
    aside as a device for Craig.  Next: option 2, a paper check of what Craig reaches **without naming** (with
    milestone 3's `⇑` binders), system by system, and whether the remaining cases fail genuinely.
* *Option 2 on paper (2026-12-06): Craig at the bottom without naming, with `⇑` binders.*  The derivation's
  multiformula (`Der.tstmt`) opens its branches nested, so a formula can follow it along **one walk**: pieces at walk
  nodes by `⇑ⁱ`, binders there by `⇑ⁱ` binders, branches as steps from the walk's end.  A step from the end `e` stands
  for a branch at `m` when `R(e) = R(m)`.
  * Holds: K, D, T, K4, KD4, S4 (weak; strong T, D), since branches do not interact (milestone 1's (U)); K45, KD45,
    KB5, S5 (all forms), since in a cluster a child's successors are the parent's (re-nesting).
  * Fails, by the method: KB, KDB, KTB, K5, KD5 (weak); strong 4 outside clusters.  One cause: the formula must go
    back to a specific earlier world (a child left for a sibling), and it can only open new successors or pop.
  * *The user's diagnosis (2026-12-06).*  `⇑` **erases** the step it undoes; B's frames have a backward edge at
    every edge, so a formula should be able to go back down **keeping** the walk, and `⇑` then reads the record
    (`⇑³` from `p, c, p, c', p` is `c`).  Likewise 5's move is not "pop, then up" nor "down, then up" but the side route
    itself, and 4's is a jump (which `□` already is).  This revives `⟲` (set aside 2026-12-05) on a new ground:
    `⇑` is not B's operator (undoing a move is sound in every system), the backward move is.

*Walk-keeping formers: the paper pass (2026-12-06, the user's proposal; nothing built).*  ⚠ *(1) D3, `⇣` and (9)'s open case superseded by the next note: `□ₖ`.*
* *(1) What "down" must mean.*  Three readings, checked against cut elimination's `□` case (`□L` reads `□`'s
  body at **any** move target `l`, grafting the new branch `c` onto `l`, `Ctx.push_moves`):
  * (D1) *to the tree parent* (`l.tail`).  ✗ Not stable under the graft: inside the body, down from `c` goes to
    `p`; after grafting at `l` (under B possibly `p`'s own parent, under T `p` itself) the tree parent is another node.
  * (D2) *reverse the last move* (`⟲` of 2026-12-05).  Stable (the walk is mapped with the positions), but it
    **oscillates**: after `p, c, g` it goes to `c`, then back to `g`.  It cannot go down two levels, so a formula
    cannot leave a grandchild for a new child of `p` without popping the grandchild.
  * ⭐(D3) *back down the edge the current position was reached by*: the walk's steps are **calls** (`□`'s, `◇`'s and
    `□ˢ`'s steps; a `□`-body read along any move is still a call) and **returns** (this former); a return goes to the
    source of the latest unmatched call and is recorded as a step.  After `p, c, g`: down to `c`, down to `p`.  Stable
    under grafts (a call `p → c` becomes `p → l`, and its return still goes to `p`), deterministic, its own dual.
    Agrees with (D2) when the last step is a call.  Needs one label per step in `Ctx.past` (positions alone do not
    tell a call from a return: under B `c → p` may be a `□`-body read at the parent).
  * Write `⇣φ` for (D3).  Typed when the focus has an arrow (`Tree.Arrow`) to the call's source: always under B
    (`Arrow.symm` of the call), under 5 when the source is not the root (`Arrow.eucl`), under T after a stay.
* *(2) `□ˢ`, the side route.*  `□ˢφ` at focus `e`, reached by a call from `m`: `φ` at a **new child of `m`**, the step
  `e → q` recorded (labelled with source `m`); `◇ˢ = ¬□ˢ¬`.  Typed by 5: `m → e` and `m → q` give `e → q`
  (`Arrow.eucl`).  `⇑` from `q` returns to `e`, so `e` stays live.
  * Not new under B (`□ˢφ` is `⇣□φ'`, with `φ'`'s first `⇑` read as `⇑²`) or under 4 with 5 (`R(e) = R(m)`, so `□`).
    It is new exactly in K5 and KD5, where `R(e) ⊋ R(m)` at a child of the root.
* *(3) Semantics.*  `sat η (⇣φ) = sat η φ` (as `⇑`: the environment stays, the focus moves).  `sat η (□ˢφ)`: `φ` at
  `η.push` of the new child for every successor of `η.world m`.  The environment's arrow `e → v` is the frame's
  Euclidean arrow, as for 5's other moves.  Soundness is that of `⇑` and of `□`.
* *(4) Rules.*  `⇣`: `φ` at the returned context and `⇣φ` interchangeable (ND), `⇣L`/`⇣R` (sequents), as `⇑`.  `□ˢ`:
  `□`'s rules moved to `m`: `□ˢR` opens a fresh child of `m` with the side step; `□ˢL` reads the body along any move
  `m → l`, with the step `e → l` (an arrow, by Euclid).  D, `cover` and every other rule unchanged.
* *(5) Cut elimination: passes.*
  * `⇣`: principal case, both premises at the returned context, a cut on the body (as `⇑`); no fresh name, so the
    other cases permute.  `Der.map` and `Der.subst` carry it (the return is read off the labelled walk).
  * `□ˢ`: principal case, `□ˢR`'s fresh child `q` of `m` against `□ˢL`'s move `m → l`: `Der.map` grafting `q`'s subtree
    onto `l`, as `□`'s case.  The side step `e → q` is an arrow built from up-edges, so `Arrow.map` sends it to
    `e → l`.  Labels map unchanged.  Then a cut on the body.  The other cases permute (as `□R`).
  * Neither former makes an object (D18) or has a non-atomic side condition: no Negri-type failure.
* *(6) Completeness: expected, one new request.*  `⇣` is `⇑`'s case.  `□ˢ` needs the Henkin request "`◇ˢψ` at `Γ` gives a
  fresh child of `m` with `ψ` across the side step"; the chain already opens fresh worlds at any open world (`□R`,
  D), so this is `□`'s request at another node.  Not checked in detail.
* *(7) Variables.*  No new domains.  Each move already has its address step: B's back value along a return, 5's side
  value along a side step (§5.17, D19); binders at walk nodes are milestone 3's `⇑ⁱ` binders.  So the pairing is
  "move ↔ address step", not "former ↔ new type": for the user to judge against the parallel.
* *(8) `⇑` is still needed.*  `⇣` and `□ˢ` keep nodes on the walk; only `⇑` reads back what they kept (from
  `p, c, g, c, p, q`, `⇑³` is `g`: popping returns undoes them).  `⇑` itself is axiom-neutral (sound in K).
* *(9) Which crossings close.*  With `⇑ⁱ` binders, `⇣` and `□ˢ` the multiformula becomes a formula **in its own
  order**, without closing or pulling, as long as every branch it opens is a child of a node the walk can reach by
  returns (an ancestor, along calls, of the walk's end) or a side child: walk to that node, open, go on.  Pieces and
  binders are then always at walk nodes.
  * *K5, KD5 (weak, strong 5): close.*  Above the root a K5 frame is a cluster: for children `c, c'` of `p`,
    `R(c) = R(c')` is one set `C` that sees itself, `R(p) ⊆ C`, and every world reached from `c` has successors `C`
    (Euclid; syntactically `Arrow.eucl` makes every non-root node of the tree an arrow away from every other).  So a
    branch at a non-root node is a `□` step from any non-root walk end, and a branch at the root is a `□ˢ` step from a
    child of the root, reached by returns (5's arrows) when the walk is deeper.  Strong 5's covers are binders at walk
    nodes.
  * *B (KB, KDB, KTB, any strength): the two-children crossing closes* (walk `p, c, ⇣ p, q`; `⇑²` back to `c`;
    the KTB candidate of §5.19 gets `◇∀w ⇣◇∀v ∃y:⇑(□Var) (⇑A(…) ∧ C(y.box q) ∧ ⇑⇑B(y.box c))`), at any depth by (D3).
    ⚠ *Open*: a branch at a node the walk has **left** for another subtree.  E.g. nodes made in the order `c` (child
    of `p`), `g` (child of `c`), `q` (child of `p`), `h` (child of `g`): after `q` the walk end's ancestors are `p` and
    `q`, so `h` cannot be opened without popping `q`.  Harmless when `h`'s and `q`'s world quantifiers commute (same
    side) or when nothing chosen after `h` is read at `q`; the bad case is alternating sides with a root bound after
    `h` (through B's deposits from `h`) and read at `q`.  Either a reordering argument (the side that is generic at
    `h` or `q` makes its quantifier movable) or a deeper KTB counterexample.  Not decided.
  * *Strong 4 without 5 or B*: unchanged (neither former is typed); crossing covers stay the expected Fine point.
* *(10) Resulting picture (paper).*  Holds: K, D, T, K4, KD4, S4 (weak, strong T and D); K45, KD45, KB5, S5 (all
  forms); K5, KD5 (all forms, needs `□ˢ` and `⇣`).  Open: KB, KDB, KTB beyond the two-children crossing (the nested
  case above).  Expected to fail: strong 4 outside clusters.
* *Cost* (guess): labelled walk steps in `Ctx` (every `Ctx` construction), two formers through `WFF`'s recursions,
  `sat`, substitution and moves, ND and sequent rules, soundness, cut's two principal cases, the truth lemma's two
  cases and one Henkin request: 2 000-3 500 lines, on top of `⇑` binders (milestone 3).
*The open B case checked (2026-12-06, paper): it closes, with `□ₖ` instead of `⇣`.*
* *Why `⇣` cannot.*  In the example (nodes made `c`, `g` under `c`, `q`, `h` under `g`) the formula must open `h`
  under `g` after `q`.  The walk is `p, c, g, ⇣c, ⇣p, q`; `⇣` retraces only **unmatched** calls, and `c`'s and `g`'s were
  matched when the walk left them, so from `q` it reaches `p` and nothing above.  Returns only go down; `g` is off the
  call stack.  Reordering does not help in general (the quantifiers of `q` and `h` can alternate).
* *What does: `□` at an earlier walk node, the route recorded as one step.*  `□ₖφ` at walk end `e`: `φ` at a **new child
  of the node `k` steps back on the walk**, the walk extended by the single step `e → q`; `◇ₖ = ¬□ₖ¬`; `□₀ = □`,
  `□₁ = □ˢ`.  Typed when the frame gives a **route** of moves from `e` to `q` (`ReflTransGen Tree.Arrow` on the
  extended tree): under B always (the tree is connected by `Arrow.symm`); under 5 by one Euclidean arrow (every non-root
  node is an arrow away from every child of every node); under K, D, T, 4 only for `k = 0` (no route back).  This is the
  user's "take the side route directly", for any route: 4's move is already "up several, as one move".
  `sat η (□ₖφ) = ∀ v, R (η.world m) v → sat (η.push q v) φ` with `m` the node `k` back: exactly `MFB.satP`'s branch.
* ⭐*The conversion becomes a transcription.*  `MFB.conv` needs everything at the focus (`FScoped`), so milestone 1
  had to pull pieces out of branches first (`MFB.normal`, which uses (U)).  Along a walk it needs nothing of that kind:
  * a branch at `p` becomes `□ₖ`/`◇ₖ` with `p` the node `k` back: the **same position**, so every address in the
    pieces stays typed as in the multiformula's tree (no re-nesting);
  * a binder at node `n` becomes a `⇑ⁱ` binder with `n` the node `i` back (milestone 3);
  * an atom at `n` becomes `⇑ⁱ` of it (atoms are `UpFree` and read only their node);
  * an opening at `n` needs `◇⁰` to open a witness at a walk node, not only at the focus (`Ctx.Wit` asks
    `y.pos = focus`).  Its reading is a global presence check (`sat` of `optx` moves nothing), so this is a typing
    relaxation of the same kind as `⇑ⁱ` binders ("`⇑` on witnesses"), not a move.
  * Every node the multiformula opens stays on the walk (the prefix never pops; only pieces do, inside themselves).
    So `sat χ η ↔ M.satP η` by induction, as `sat_conv`, and `satL_P`, `satP_R` give the interpolant.  No normal
    form, no closing, no (U): the plain reading **is** the formula.
* *Typing check of the example*: walk `p, c, g`; `q` by `◇₂`/`□₂` from `g` (route `g → c → p → q`); `h` by `□₁` from `q`
  (route `q → p → c → g → h`); walk `p, c, g, q, h`; from `h`, `⇑` is `q`, `⇑²` is `g`.  ✓
* *Walk steps.*  `Tree.Walk` asks each step to be one `Tree.Arrow`.  Under 5 the new steps are arrows; under B they are
  routes.  The only use of a step's arrow is `Tree.Walk.head_arrow` in `SatPath`, for (U) under `B = false`, so the
  relaxation ("a step is a route", with `⇑` undoing the whole step) is cheap.  The alternative, recording the route's
  positions, keeps arrow steps but needs `⇑` to pop a group: no simpler.
* *Cut elimination for `□ₖ`*: as for `□ˢ` in (5) above: `□ₖR` opens a fresh child of `m`, `□ₖL` reads along any move
  `m → l` with the step `e → l` (a route: back to `m` under B, Euclid under 5); the principal case grafts the fresh
  child onto `l` (`Arrow.map`; routes map with their arrows).  No object made, no non-atomic side condition.
  Completeness: `□`'s Henkin request at `m`.
* *`⇣` is not needed* (pieces reach back by `⇑ⁱ`; branches by `□ₖ`), so the labelled walk of (D3) is dropped.  The
  variable side of `□ₖ` is the `⇑ᵏ` binder at `□A` (a necessary object of the node `k` back): no new domain.
* *Result (paper).*  Craig at the bottom holds for **every system with B or 5**, every strength, by transcription;
  K, D, T, K4, KD4, S4 (weak, strong T and D) by milestone 1.  The KTB candidates of §5.19 have interpolants.  The one
  expected failure is **strong 4 without B and 5**: its crossing covers need two live children `c`, `q` of `p`, i.e.
  `□₁` from `c`, and K4 gives no route from `c` to `q`.
  * Without the route gate (`□ₖ` typed always: the same semantics, a "jump" with no edge), strong 4 would very likely
    close too.  This matches the known repair: hybrid quantified modal logic with `@` and `↓` has interpolation
    (Areces–Blackburn–Marx 2003, from memory, to verify).  The gate is the user's principle (no moves the frame does
    not give), and it is what leaves strong 4 out.
* *Cost* (guess, replacing (D3)'s): `□` generalised to `□ₖ` (one index on `WFF.box`, `Ctx.push` at a walk node, route
  steps in `Tree.Walk`), `◇⁰` at walk nodes, rules, soundness, cut's `□` case at `m`, the truth lemma's request, and
  `conv` along walks: 1 500-3 000 lines, on top of `⇑` binders (milestone 3).  `TreeNorm` stays for K, D, T, 4.
*Two follow-ups (2026-12-06, the user's questions).*
* *Strong 4 with an ungated `□₁`.*  The crossing covers: children `c`, `q` of `p`; `n : □A` at `c` and `n' : □A` at `q`;
  `cover` gives `o : □A` at `p` agreeing with `n` above `c` (eigen fact `□(o.box ≡ n.box)` at `c`) and `o'` agreeing with
  `n'` above `q`; pieces at `q` use `o` (`o.box q`), pieces at `c` use `o'`.  Transcribed:
  `◇∀n:□A ◇₁∀n':□A ∃o:⇑²(□A) ∃o':⇑²(□A) (Q(o.box q, n') ∧ ⇑C(o'.box c, n) ∧ ⇑²P(o, o'))`, walk `p, c, q`.  Every
  address is typed by K4's arrows (`p → c`, `p → q`, and 4 above them); only the walk step `c → q` has no route.
  Gated, `q` is reached by `⇑◇` (popping `c`, so `o'`, bound after `n'`, cannot reach `c`) or from `c` (`□` ranges over
  `R(c)`, not `R(p)`).  Ungated, the same transcription works for **every** system, K..S4 included (`TreeNorm`
  unneeded); its only gain over `⇑ᵏ□` is that `⇑` inside returns to where the formula was.  Not yet checked: an explicit
  strong-4 pair with no gated interpolant (the Fine-type invariance proof).
* *`◇⁰` at a walk node: no index.*  A `⇑ᵏ` binder needs `k` because it makes a new slot and must say at which layer; a
  witness `y` is an address and names its own node (`y.pos`).  So only `Ctx.Wit`'s condition changes, from
  `y.pos = focus` to `y.pos ∈ focus :: past`; `optx`'s reading (`(η.get y).isSome ∧ sat η φ`) and `Ctx.openW` (a mark on
  the tree) are unchanged.  The opening must scope over the rest (not `⇑ⁱ◇⁰_y ⊤ ∧ …`) because the body's pieces read
  `y`'s content, which is typed only where the mark is.
*Decided (user, 2026-12-06): `□ₖ` without a route gate, and `◇⁰` at walk nodes.*  `□ₖφ`: back `k` walk steps to `m`,
`φ` at every successor of `m` (the one taken included); as `⇑ᵏ□φ` except that `⇑` inside returns to where the formula
was.  It is memory, not travel, so no route from the current world is asked for.  `◇⁰_y φ` with `y.pos` anywhere on the
walk (no index).  Consequences (paper):
* The transcription of `MFB.satP` works in **every** system: Craig at the bottom for the whole cube and every strong
  form, strong 4 included, by one method.  No expected failures remain at the bottom.  (Fine's and KWZ's failures are
  for the standard language; the walk's memory is what our language adds, as `@`/`↓` do for hybrid logic.)
* ⚠ *To check while building*: (U) (`sat_agreeP`) is stated for the focus's ancestors using
  `Tree.Walk.head_arrow`; with `□ₖ` steps a walk node need not be an ancestor of the next, so (U) becomes "ancestors of
  walk nodes" (only atoms use it in `MFB.normal`, so milestone 1 is unaffected); `Tree.Walk`'s step condition becomes
  "an arrow, or a `□ₖ` step to a new child of an earlier walk node".
* `TreeNorm` (`MFB.normal`) and `TreeConv`'s branch conversion are then not needed for Craig at the bottom; whether to
  keep them (they give `□ₖ`-free interpolants in K..S4) is a clean-up question (`docs/v12-cleanup.md` §5).
* *Revised plan* (replaces milestone 2, which was naming, and milestone 3's items 8-9):
  1. `⇑ⁱ` binders (item 8 as planned): 2 000-4 000.
  2. `□ₖ`: `WFF.box` with a walk index (`□₀ = □`), `Ctx.push` at a walk node, the walk's step condition, `sat`,
     substitution and moves, ND and sequent rules, soundness, cut's `□` case at `m`, the truth lemma's request at `m`:
     1 500-2 500.
  3. `◇⁰` at walk nodes (`Ctx.Wit` relaxed; every use of `y.pos = focus` rechecked): 200-500.
  4. The transcription (`MFB.conv` along a walk, `sat_conv` with `⇑ⁱ`), and Craig at the bottom for the cube:
     500-1 000.
  Then (G) at walk contexts and (T) on larger trees as before.
*Proposed revision (user, 2026-12-09; paper, nothing built): gated, with routes recorded arrow by arrow, as two
formers.*  ⚠ *Reopens the 2026-12-06 decision above; settle it before step 2.*
* *Why.*  An ungated step `e → q` is not a move.  That breaks the invariant that every walk step is an arrow, which
  three things use:
  * `Tree.Walk.head_arrow`, used in (U);
  * the transport maps through `⇑` (K's `⇑□A → A` needs an arrow from the walk predecessor to here);
  * the reading of soundness as a homomorphism, where each walk step maps to an R-edge.

  The walk should mean the worlds held in mind, each reached by a move from a held world.
* *Where routes exist.*
  * **B**: the tree is connected by converses.
  * **5**: all non-root nodes form one cluster and each sees exactly it.  If `t → u`, Euclid gives `u → u`, then
    `w → u`, then `u → v` for `u → w → v`.  The root sees a subset of the cluster, which can be proper without 4.
  * **Strong 4 without B or 5**: no route.  It is the only strong law whose surjectivity puts the preimage at an
    arrow's *source*, depending on its target: `keep : ⇑□A → □A` runs parent → child, and the other laws' maps run
    child → parent or stay at one world.  So information flows against the arrows with nothing to carry it back.
* *Two formers, each with a fixed walk shape.*  One former whose recorded route depended on the system would shift
  the `⇑` indices in its body between systems.  For example, a KB formula's indices would change in S5, so KB's
  theorems would not be S5's.
  * `□ᵇₖ` ("back", B): branch at walk node `k`; the walk records `k` converse steps, then the edge (`k+1` steps).
  * `□ˢₖ` ("side", 5): the same branch; the walk records one Euclidean step `e → q`.
  * Semantics for both, as before: `∀ v, R (η.world m) v → sat (η.push q v) φ`.  The names follow §1 of
    `docs/writeup-notes.md` (B's `back`, 5's `side`).
* *What is new by system.*
  * B: any `k`.
  * K5, KD5: only `□ˢ` at the walk's start (the root).  Every other instance is plain `□` semantically, but keeps
    `q` a child of `m`, so the multiformula's addresses stay typed.
  * K45, KD45, KB5, S5: nothing beyond `□`.
  * K, D, T, 4 (weak; strong T and D): nothing (normal form).
* *To check on paper.*  Under 5, that `e → q` and the addresses `m → q` are given by `Tree.Arrow`'s Euclidean
  closure, through transitivity at non-root positions, including `eucl`'s `Free` conditions.
* *Costs.*
  * An exception to the 2026-11-17 end state (same formers everywhere): axioms add arrow operations, and two of them
    add a gated former (entry in `docs/v12-cleanup.md` §5).
  * Craig at the bottom for strong 4 without B or 5 is possibly lost.  That is acceptable under the recorded
    priorities, but no counterexample has been checked.

*Revised again (user, 2026-12-09; paper, nothing built): moves back to held worlds, named lexically.*  This
supersedes `□ᵇₖ` above.  `□ˢ` stays, for the root only.
* *The move back.*  "Back to `▢j`": the focus moves to the world of the `j`-th enclosing `□`, or to a free node on
  a derivation line.  This is the same boxed de Bruijn indexing as bound worlds in terms (`docs/writeup-notes.md`
  §6).  Nothing is forgotten.
  * **The walk counts every move.**  It records the route arrow by arrow: under B, the converse steps retracing
    the walk; under 5, one Euclidean step.  So the walk's length is the number of moves actually taken, and each
    step is an R-edge.
  * The index names only the target, and retrace steps add no `□`, so no index shifts.  The arithmetic is
    automatic.
  * Lean: the former carries the target position, as `box l` does.
* *Typed when a route of moves exists.*
  * B: always.
  * 5: from any non-root focus to any non-root target, at any depth and in any branch, in one step.
    `Tree.Arrow`'s `eucl` closes over all arrows, not only tree edges, so non-root nodes are mutually adjacent.
    For example, `p → c, p → q` gives `c → q`, and then `c → g, c → q` gives `g → q`.  From the root, only its
    children are reachable (under K5 the root does not see its grandchildren), and nothing moves into the root.
  * K, D, T, 4: never (no route back).
  * *Rule for every combination:* an operator is typed exactly when its step is an arrow of the closure in force.
    * K45: the root sees every non-root node, so `□ˢ` is plain `□`.
    * KB5, S5: the root is in the cluster too, so moves go everywhere.
  * *Names (2026-12-10).*  B's operator moves back along the walk.  5's operators move anywhere within the
    cluster of non-root nodes ("cluster move", not "side": siblings are only the case drawn most simply).
    `□ˢ` keeps its letter, read as the 5 branch.
  * *`□ˢ`, the branch at the root*, works from any non-root focus at any depth: the new child of the root is one
    Euclidean step from every non-root node.  It cannot be built from a move and `□`, since nothing moves into
    the root.  From the root itself it is plain `□`.
  * Branching at a held world is "back to `▢j`" followed by `□`.  Under B, the walk-node binders are then
    derivable: `∀ⁱx.φ` is: back to the binder's world, `∀x`, back to the starting world, `φ`.
* *One former suffices.*  The recorded route is invisible to the syntax, so systems may record different routes
  without changing any formula's meaning.  The KB/S5 inclusion problem, which motivated fixed-shape formers,
  disappears.
  * *The binders `∀ⁱ`/`∃ⁱ` become redundant* (user, 2026-12-10):
    * K, D, T, 4: the normal form puts binders at the focus;
    * B, and within 5's cluster: move back, bind, move back again;
    * 5 at the root: nothing depends on a later node, so the root's binders come before leaving it.

    They count walk steps, which retrace steps would shift, but that matters only while both exist.  The same
    holds for roadmap step 3 (`◇⁰` at walk nodes): move back, then `◇⁰` at the focus.  So the plan may remove
    step 1's binders and step 3, not only change step 2.
* *Strong 5 travels the right way.*  In `Cover`'s 5 row the arrow is `q → p`, with the preimage `o` at `p`, the
  arrow's target.  The dependency follows the arrow, within the cluster, where every direction is a move.  No
  arrow enters the root, so strong 5 never makes the root depend on a later node.  Strong 4 is the only row whose
  preimage sits at the arrow's source.
* *K5, KD5 and the root.*  Nothing at the root depends on a later node:
  * no map or cover leads into it;
  * `side` gives `□A` objects at the root from a child's, but their content lies in the root's successors, where
    `□ˢ` reaches it;
  * strong D stays at one world.

  So the transcription can state the root's atoms before leaving it.  5 then needs `□ˢ` at the root and the move
  back within the cluster.
* *Candidate end state.*  Every change of focus is a move: `□` (branch from the focus), `□E`, the move back (B, or
  5's cluster), `□ˢ` at the root (K5, KD5).  The forgetting `⇑` would be eliminable everywhere: K, D, T and 4 by
  the existing result (writeup §2), B and 5 by these operators.
  * The forgetting `⇑` is **not ruled out** (user): it is well behaved (an undo, never a jump), and the only
    case against it is that it may not be needed.
* *The maps without the forgetting `⇑` (user, 2026-12-10).*  Every weak map of writeup §1 can be stated:
  * where it lands at the later world, it is a term at the focus.  K: `x_{c}`; T: `x_{0}`; 4: `boxtm(x_{▢0})` at
    the child, typed by 4's composite arrow.
  * where it lands at the earlier world, the new operators reach it.  B: `m_{p}` after the move back to `p`;
    5: `m_{▢0}` inside `□ˢ`, typed by the Euclidean arrow `c → q`.
* *Strong forms as formulas.*
  * T and D: within one world.
  * B: at `p`, `∀n:A. □∃m:□A. (back to p) m_{p} ≡ n`.  The preimage is at the child, depending on the parent:
    forward.
  * 5: at `p`, `∀o:□A. □∃m:□A. □ˢ(o_{▢0} ≡ m_{▢0})`.  Also forward.
  * **Strong 4 cannot be stated** without a binder at a held world.  `∀n` (at `c`) must come before `∃o` (at
    `p`), and the comparison happens at `c`'s successors.
    * The move back does not exist in K4.
    * The forgetting `⇑` reaches `p` but never returns to `c`'s successors.
    * The dual has the same ordering.
    * Only `∀n:□A. ∃¹o:□A. □(o_{▢0} ≡ n_{▢0})` states it: `⇑` as a type, `∃o:⇑(□A)`.

    So `∃ⁱ`/`⇑A` is needed exactly to state strong 4, the law that is also Craig's exception (the preimage at the
    arrow's source).  The calculus does not need it: strong 4 is the `cover` rule.
  * Options:
    1. Drop the binders, present strong 4 as a rule, and give its formula form semantically.  *Leaning.*
    2. Keep `∃ⁱ`/`⇑A` for strong 4 alone.
* *Paper checks before step 2.*
  1. Under 5, `Tree.Arrow`'s Euclidean closure gives the arrows used, including `eucl`'s `Free` conditions.
  2. The move back passes the walk-only-former precedent (the rejected `⟲`).  Its type partner is the type of
     objects at the target world.
  3. The K5/KD5 root argument, checked against every row of `Cover`.
  4. B's laws and the transcription restated with the move back.  The walk's length equals the moves taken
     throughout.
*Eliminability (2026-12-06, the user's question; paper).*
* *No general elimination.*  The new devices add expressive power even in K: `□∃x:⇑(□Var) P(x.box v)` ("every
  successor has a necessary object of here with `P` there", `x` chosen per successor) lies strictly between the base
  formulas `∃x:□Var □P(…)` and `□∃y P(y)`.  Expected not base-definable (Cresswell/Hazen-style backward-looking
  quantification); not proved for our base language, which already has `⇑` and modal types.
* *What does hold.*
  * **Conservativity, at the level of proofs**: with cut elimination and the subformula property for the extended
    tree sequents, a cut-free derivation of a base sequent uses only base formulas and base rules (`□ₖ` steps, walk-node
    binders and openings arise only from formulas that have them).  So base theorems need nothing new.
  * **Trivial cases in every system**: `□ₖφ` with a body that never looks back past its own world is `⇑ᵏ□φ`; a walk-node
    binder or opening whose scope is read only at that node can move inside `⇑ⁱ`.
  * **Interpolants in K, D, T, 4 (weak; strong T and D)**: `MFB.normal` (milestone 1) is the elimination.  Its local
    normal form has every branch, binder and opening at the focus, so the transcription along a walk uses only `□₀`
    and binders and openings at the focus: a base formula.  Build the transcription as `MFB.conv` generalised to walks;
    then milestone 1 is "normalise, then transcribe with every index 0", one code path.
  * *For B, 5 and strong 4* whether a base interpolant always exists is the open invariance question of §5.19 (KTB
    candidates, Fine-type examples).  Optional paper item.
*The hybrid comparison, made precise (2026-12-06, the user's question; from memory, citations to verify).*  Nominals
and `@` alone (`H(@)`) do not give interpolation; adding `↓` does (Areces–Blackburn–Marx; ten Cate: roughly the least
such extension of the basic language), at the price of decidability (`H(↓)` is the bounded fragment of first-order
logic).  The first-order repair (Areces–Blackburn–Marx, APAL 2003) uses `↓`-bound state variables, i.e. **memory of
visited worlds, not free world names**.  Our walk is a name-free, stack-shaped version of that memory: every world on
the walk is implicitly remembered, `⇑ⁱ`, walk-node binders, openings and `□ₖ` act at remembered worlds, and nothing
reaches an unvisited specific world.  Decidability costs us nothing (first-order already lacks it).  The analogy
motivates; it does not prove anything: our claims rest on the transcription argument alone.
*Step 1 on paper: `⇑ⁱ` binders (2026-12-06).*  Nothing built.
* *Form.*  `∀x:⇑ⁱA φ`, `∃x:⇑ⁱA φ` at `Γ`, for `i ≤ Γ.past.length`: a slot in the layer of the walk's node `i` back
  (`Γ.node i = (Γ.focus :: Γ.past)[i]`), the focus and walk unchanged.  `i = 0` is today's binder.  Indexed by the walk,
  not by position: moves, grafts, `Ctx.on` and longer histories (`Ctx.Inc`: `past` a prefix, older entries added
  behind) keep walk indices, so no reindexing anywhere; under `⇑`/`□` a binder's index is relative to its own context.
* *Context.*  `Ctx.bindAt i` = `View.bind` at `Γ.node i` instead of the focus, with the global slot counter `Γ.sd`
  (slots are numbered tree-wide, `Tree.nextSlot_bindF` already takes any position); `Ctx.addEntryAt i` likewise.  The
  layer is thawed (formula contexts have no frozen layer).
* *Use of the variable.*  Terms at the focus reach it only through addresses ending at the focus (`View.Ty`): `x.box e`
  along an arrow `q → e` when there is one, or directly inside `⇑ⁱ` (focus `q`).  With ungated `□ₖ` (step 2) there may
  be no arrow; then only `⇑ⁱ` reads it.  No new typing rule.
* *`sat`*: `∀ o : Dom T (η.world q), sat (η.set ⟨q, .bnd Γ.sd⟩ o) φ` (and `∃`), `q = Γ.node i`.
* *Rules.*  ND: `all_intro`/`ex_elim` with a fresh root at `q` (`addEntryAt i`, `instFreshAt`); `all_elim`/`ex_intro`
  with a term of `q`'s view (`Term σ (Γ.toView.at q _) T`, as `cover`'s `n`); `Subst.inst` generalised to the slot at
  `q` (`SubE.Fits` already takes the position).  Sequents: `∀R`/`∃L` eigen at `q`, `∀L`/`∃R` with a term of `q`'s view.
  `eq_elim` stays at `i = 0`.
* *Soundness*: `exists_extend` at `q`.  *Cut*: the principal `∀`/`∃` case is `Der.subst` sending the fresh root at `q`
  to the term (the same lemma, with `q` for the focus).  *Completeness*: the Henkin request for `∃x:⇑ⁱA φ` adds its
  witness root at `q`; the one-tree chain adds roots anywhere; the truth lemma's `∀` case reads `q`'s canonical terms.
* *Sanity law*, derivable: `∃x:⇑A ⇑φ(x) ↔ ⇑∃x:A φ(x)` (and `∀`).  (←) by `up_elim`, `ex_elim` at `Γ.down` and global
  `⊥`, then `up_intro` and `ex_intro` at node 1 with the new root.  Not a definition: `□∃x:⇑A φ` has no `⇑`-form.
* *Existing Craig files.*  `TreeCraig`'s `Placed` binds an eigenroot at the hypothesis's focus (`e.1.focus = r.pos ∨
  CoverAt …`): **generalise** to "`r.pos` on the eigen hypothesis's walk", since the transcription (step 4) uses
  `Der.tstmt` on the extended language.  Milestone 1 (`TreeNorm`, `TreeConv`, `craigOne`), Craig A (`SeqCraig`,
  `Lower`) and `CraigGen`: **restrict** to base formulas (`WFF.Base`: every binder at index 0, later every `□` at
  index 0 and every opening at the focus), with a lemma that a cut-free derivation of a base sequent has only base
  hypotheses (subformula property, instances of base formulas are base).  Cheap, and they are superseded or
  eliminations anyway.
* *Order.*  1a `Ctx.bindAt`/`addEntryAt` and their `Le`/`Inc`/`Moves` lemmas; 1b the constructors and every `WFF`
  recursion (mono, wk, move, goto, subst, size, symbols, countable), unchanged at `i = 0`; 1c `sat` and its lemmas
  (agree, move, subst, mono), soundness; 1d ND rules; 1e sequent rules, both translations, `Der.map`/`Der.subst`,
  derived identity, cut; 1f completeness; 1g `WFF.Base`, the subformula lemma, restrictions, `Placed` generalised;
  1h the sanity law and the K example as tests.
* *Decisions wanted.*  (D1) generalise `WFF.all`/`ex` by the index (uniform formers; about 200 match sites, mechanical)
  rather than add constructors: recommended.  (D2) index `i` with `i ≤ past.length` rather than a position: recommended.
  (D3) restrict the older Craig files by `WFF.Base` rather than extend them: recommended.
* *Cost*: 2 000-4 000 lines (as planned), most of it 1b-1e.
* *Decided (user, 2026-12-06).*  Notation **`∀ⁱx:A φ`, `∃ⁱx:A φ`**: the index on the quantifier, which ranges over
  objects of type `A` at the world `i` steps back down the walk (no type `⇑ⁱA` for now; the reason first given,
  "relative to the walk", was wrong: see "`⇑ⁱA` as a type" below).  Indexed formers are then those acting at an earlier walk node: `∀ⁱ`, `∃ⁱ`, `□ₖ`; `◇⁰` needs
  no index (its witness names its node).  D1-D3 as recommended.  Earlier notes' `∃x:⇑(□Var)` reads `∃¹x:□Var`.
*Step 1 as built (2026-12-07, 8539f24; strict 77/77, no `sorry`, no choice).*
* *Contexts*: `Ctx.node i` (the walk's node `i` back), `View.bindAt`/`addEntryAt` at a position, `Ctx.bindAt i`,
  `Ctx.addEntryAt i`, `Ctx.nodeView i`; `Ctx.bind`/`addEntry` stay their own definitions, equal to index 0 by `rfl`
  (`bindAt_zero`), so existing rewrites keep working.  Node lemmas under `Le`, `Inc`, `Moves`, `OnC`, `⇑`, `□`.
* *Formulas*: constructors `WFF.allAt i hi T φ`, `exAt` (`hi : i ≤ past.length`); `WFF.all`/`ex` are index-0
  abbreviations, so construction sites are unchanged; every recursion generalised (mono, move, subst and its
  laws, size, countable coding, symbols).  `sat` quantifies over `Γ.node i`'s domain.
* *Proofs*: ND constructors `all_introAt`, `all_elimAt`, `ex_introAt`, `ex_elimAt` (old names index-0
  abbreviations), with `WFF.instAt`, `instFreshAt` (through `Ctx.freshTm`, a term in canonical form).  Sequent rules
  generalised in place (index implicit).  Leibniz, soundness, the Henkin witness at the node, the truth lemma,
  `Der.map`, `Der.subst`, derived identity and replacement, both translations and cut elimination all cover them.
* *Craig files (D3)*: Craig A's fragment `LocalB` and `Lower`'s `UpFree` now ask index 0, so `SeqCraig`/`CraigGen`
  are restricted as decided.  `TreeCraig`: `Placed` and `TStmt` take a flag `w`; an eigenroot may sit on its eigen
  hypothesis's walk when `w = true`; `Der.tstmt` proves `w = false` when every hypothesis binds here
  (`WFF.BindsHere`, kept by every rule's premises: the subformula-style lemma).  Milestone 1 (`craigOne`,
  `craigOneND`) now assumes its formulas bind here; `TStmt.of_tree` moves a statement between contexts on one tree.
* *(U)* (`sat_agreeP`) holds with walk-node binders (`Ctx.node_anc`: walk nodes are ancestors in K, D, T, 4).
* *Not yet*: 1h, the sanity law `∃¹x:A ⇑φ(x) ↔ ⇑∃x:A φ(x)` as an ND test.

*`⇑ⁱA` as a type (user, 2026-12-07, paper): it can be one; nesting it is the open choice.*
* *Correction.*  Walk-relative indices are already handled: in `□∀¹x:A P` the count starts at the successor, since
  every formula is typed against its own walk.  Types can be checked the same way: **formation** "if `A` is a type
  at the node `i` back, `⇑ⁱA` is a type here"; **terms** "if `x : A` lives `i` back, `⇑ⁱx : ⇑ⁱA`".  Cost: types
  stop being context-free (`VarType` is a plain inductive today, checked against the tree only through `Ref`).
* *At the top of a binder it is what we have:* `∀x:⇑ⁱA φ ≡ ∀ⁱx:A φ`; `⇑ⁱx ≡ ⇑ⁱy` amounts to `⇑ⁱ(x ≡ y)`, an atom
  about `⇑ⁱx` to `⇑ⁱ` of it.  So `∀ⁱ` can be read as notation for this (or conversely), and the uniformity of
  types and formulas is kept in the presentation.  `□ₖ`'s variable side (a `∃ᵏ` binder at `□A`) is this use.
* *Nested it is new:* `⇑A × B` splits into two binders (nothing new); `□(⇑A)` at `τ` is a choice of a `τ`-object
  for each successor, so `∃f:□(⇑A).□φ(f)` is a Skolemised `□∃¹x:A φ`, equivalent only with full domains
  (the same gap `□A` already has between `∃m:□A.□φ(m.box)` and `□∃x:A φ`); `◇(⇑A)` likewise (unchecked).
* *D18 does not object (user, correcting me).*  D18 governs what **terms** build; a variable `f : □(⇑A)` is held,
  as `x : ◇Var` is, its domain the model's (Henkin, no fullness asked).  It is a necessary object: one value one
  step back at each successor, so it makes no extent.  The term `boxtm (⇑x)` is D18's allowed shape (one term
  names the member at every accessible world).  Withdrawn: the 2026-12-05 "new objects without B" and my first
  version of this note.  Probably conservative (expand an old model with the families `boxtm (⇑x)` builds;
  unchecked, and strong forms for the new types would be a separate choice).
* *The real cost: indices shift under view steps.*  `f : □(⇑A)` at `τ`, kept by 4 at a child `c`: its value at a
  successor `g` of `c` is at `τ`, two steps back from `g`, so `f.keep : □(⇑²A)`.  T's `here` lowers the index
  (`f.here : A` at `τ`), 5's side and B's back move it likewise.  So every view operation needs an index
  transformer on types, and every model law at modal types its `⇑` case.  Mechanical, but it touches the view
  machinery everywhere.
* *Recommendation:* no objection in principle; it is a uniformity gain.  Craig for the cube does not need it
  (`□ₖ` closes strong 4), so defer: decide at the end state, after steps 2-4 (agreed, user 2026-12-07).  **Keep it
  in mind as a fallback** if Craig for some cube system does not close: its Skolem-style dependence (a `τ`-object
  per successor) is the kind of power a missing interpolant might need.  Open question below updated.

*Why `⇑` at all (for the write-up, 2026-12-07, paper).*
* `⇑` has no frame condition (sound in K), so it is no axiom's operator.  It is **ineliminable** only when an object
  born later on the walk has a value at an earlier world: in the cube, only with B (values flow up in K, D, T, 4, and
  sideways in K45/KD45 clusters, never back to the root; there `TreeNorm` eliminates it).
* *The open B instance* (parallel to T's `P ⊢ ◇P` needing `◇⁰`): `□∀m:□A.(□P(m.box) → ⇑P(m.back))`, valid under B
  (τ is one of the child's neighbours).  `m` is bound at the child and the consequent is about τ; from the child, `□`
  and `◇` reach τ only generically, and from τ `m` is out of scope.  Propositionally `□(□p → ⇑p) ↔ (◇□p → p)` (`⇑p`
  is constant across successors); the open object blocks the elimination, as for `◇⁰`.
* *Craig*: weak B lacks Craig without `⇑` (separating example, `v12-modal-extensions.md` §12.41 continued; weak KB5,
  KDB5, S5 §12.46 item 3; strong forms dissolve it).  Paper only.  *Completeness*: not needed (the `⇑`-free language
  is complete for its own sentences).

*A scan for problems nested `⇑` types would fix (2026-12-07, paper): none found.*  `f : □(⇑A)` gives a `p`-object
per successor **world**; every recorded Craig problem (the B crossing, strong 4's crossing covers: `∀w@c ∀v@q
∃y@p`) needs a `p`-object chosen after **objects** at children, which `f` cannot express in either order.
Interpolants from derivations follow the walk, so their dependencies are linear; nested `⇑` adds branching
(world-indexed) choice, which would matter only for a semantic proof of Craig.  K5/KD5, naming and D are unrelated.

*The object maps at one world (2026-12-07, paper).*  §5.16's table read at a child `c` of `p`, with `⇑A` as a type
(a term type, not nested):

| Axiom | `□` half | `◇` half | Propositional, at `c` (`□`; `◇` outward) | Strong (onto) |
|---|---|---|---|---|
| T | `here : □A → A` | `here : ◇A ⇀ A`, where present | `□p → p`; `p → ◇p` | `TStrong`, `TStrongW` |
| B | `back : □A → ⇑A` | `back : ◇A ⇀ ⇑A`, where present at `p` | `□p → ⇑p`; `⇑p → ◇p` | `BStrong`, `BStrongW` |
| 4 | `keep : ⇑□A → □A` | `keep : ⇑◇A → ◇A` | `⇑□p → □p`; `◇p → ⇑◇p` | `FourStrong`, `FourStrongW` |
| 5 | `side : □A → ⇑□A` | `side : ◇A → ⇑◇A` | `□p → ⇑□p`; `⇑◇p → ◇p` | `FiveStrong`, `FiveStrongW` |
| D | no map | no map | `□p → ◇p` | `DStrongW`: existence |

* Both halves map the same way; the `◇` law's propositional form runs outward (types are not formulas).  Value
  maps (T, B) are partial on `◇`, needing a presence former: `◇⁰` for T, the witnessed `⇑` (v12's `⇑⁰_p`, §12.45)
  for B (whether V13's `◇⁰` at walk nodes covers it: unchecked).  Restriction maps (4, 5) are total.
* **B is T one step back** (target `⇑A` for `A`); **5 is 4 reversed** (4 restricts the parent's object to the
  child's successors; 5 carries the child's back to the parent's, which it sees by Euclid).  Every strong form is
  "this map is onto", at one world; D12's unbuilt surjectivity form of strong 5 is "`side` onto".
* *D* (partly corrected: see "D's map, and a proposal" below): T, B, 4, 5 each give an operation on arrows (loop,
  converse, composition, Euclidean side step) and the maps read objects along it; D gives only the existence of an
  arrow, so its object form is existence.
  `□A → ◇A` (full extent) is not D's map: it is well typed in K (`◇A` allows an empty extent); it makes a possible
  extent no held possible object need have (D18); and with `boxtm unit : □𝟙` and weak D it proves `DStrongW`
  (`Model.someExt`), merging D's weak and strong forms against "object existence only in strong forms" (Q7).
* `⇑` itself belongs to no axiom: it is how one world refers to its predecessor, and B, 4 and 5 use it.
* *Refinements (2026-12-07).*  (a) K has a row: `box : ⇑□A → A`, `dia : ⇑◇A → ?A` (the `□`/`◇` views); T is K
  with the `⇑` dropped (the loop), B is K with it moved to the other side (the converse), 5 is to 4 as B is to K.
  (b) The `◇` halves are **total** maps into possible contents `?A` (§1.3): `here : ◇A → ?A`, `back : ◇A → ⇑?A`
  (the latter's typing unchecked); presence is `◇⁰`'s job alone (`?A` to `A` where present), so no partial maps.
  (c) *D at a child* would be "at any child, a map `A → ?A`" (the parent's `□A → ◇A` seen from there).  It is not
  D: reading at a child presupposes an arrow, which is all D says, so any such law holds in K.  And the map is not
  wanted in K either (user): if `?A` is bare "possibly present", it is a tautology and only adds redundant
  expressions (a `?A` term is usable only inside `◇⁰`, and `◇⁰` of a coerced `x` says `P(x)` again); if `?A` is
  a held possible object's content (V13 now), it builds the full extent (D18) and with `boxtm unit` turns weak D
  into `DStrongW`.  So D's row stays empty.  *(The redundancy argument covers `A → ?A` at one world only; see
  below.)*

*D's map, and a proposal (2026-12-08, paper).*
* *Correction: strong D is a map.*  v12m derived `□A → ◇A` at every type from `DStrongW`'s witness
  (`Proof.D_schema`, `QML_v12m_StrongD`; `v12-modal-extensions.md` "Strong: implemented"): from `z : ◇𝟙` with
  `◇_z ⊤`, `diatm z (u.box)` puts `u`'s value on `z`'s witness (`u.box` is a `□`-item, in scope in `z`'s view), by
  K's `strength`; the extent is `z`'s, held, so D18 holds.  So as things stand: weak D is frame-only (`Frame.serial`,
  `D_open`/`Der.serial`: grow a branch), strong D **is** the map `□A → ◇A` on a held witness (equivalently its `𝟙`
  instance `∃x:◇𝟙.◇_x ⊤`, `Cover.ext`, `Model.someExt`).  D is the axiom whose weak form has no map and whose strong
  form is the map's existence (seen from a child: K's `dia : ⇑◇𝟙 → ?𝟙` hits a present unit along some arrow).  The
  objection above stands only for the **full-extent** `□A → ◇A`.  V13: `D_schema` not yet checked.
* ⭐*Proposal (user, 2026-12-08; under consideration, user sleeping on it): `ι : A → ?A` in K.*  The spec already
  reads `◇A` as `□?A` (`◇_x := ◇◇⁰_x`: `x.dia : ?A` one layer up, as `u.box : A`).  With `ι` at every world,
  necessitation gives K's map `u ↦ boxtm (ι (u.box)) : □A → ◇A`, the **full extent** with `u`'s value throughout.
  What it lacks against strong D is `◇_x ⊤`, which for a full extent is `◇⊤`.
  * *Gains.*  (1) D fits the table exactly: the map is K's, D's content is only the arrow (`◇⊤`, making full extents
    nonempty), and `DStrongW` is **derived** (`boxtm unit` with weak D).  (2) Plain `◇`/`□` get a variable side:
    `◇_f φ ↔ ◇φ`, `□_f φ ↔ □φ` for the full object `f` (formers match operators); not naming (no world singled
    out).  (3) The strong-D schema becomes a K law with a premise: `□φ(u.box) ∧ ◇⊤ ⊢ ∃x:◇A. ◇_x φ(x.dia)`.
  * *Costs.*  D18 amended: the full extent always counts as held (a necessary object is a possible object present
    everywhere, as `A` sits in `?A`); pairing with a held object gives its extent, 4's `keep` gives the child's full
    extent, T's `here` finds it present (no other new extent found; not exhaustive).  Q7 reversed: no separate
    weak/strong D for possible objects.  One model law (each necessary object's full-extent counterpart); a term
    former in the calculus, no new rule, cut unaffected.  "Object existence only in strong forms": no more than
    `boxtm unit` already asserts; the extent may be empty without D.
  * *User's assessment:* mostly about a neat calculus, nothing dramatic either way.
* ⭐*Declined (user, 2026-12-08): D stays as it is.*  Opening a new world is weak D's law; `DStrongW` is the correct
  strong form; `x : ?A` reads "`x` may be in the image of a possible object held by a predecessor".  Reasons: `ι`
  holds at any child, so it is not D's map; its surjectivity would collapse `◇` into `□` (wrong direction); the
  other axioms' arrow operations are functions with determinate endpoints, which transport needs, while D's
  (`∀w ∃v, R w v`) has no determinate target, so D has no transport, its law is existential (not `□` of a child
  law) and is stated at the parent, its content propositional (`◇⊤`, hence `𝟙`).  Write-up: `docs/writeup-notes.md`
  §1 (D) and §4 (why laws sit at the successor: the parent form is `□` of the child form with `⇑` pulled out,
  valid for one-bit truth values, not for objects that depend on the child).
* ⭐*Decided (user, 2026-12-08): the source reading; free witness roots go.*  `x : ?A` is the impression a possible
  object held at a source leaves at a world: not a "ghostly" or free-logic maybe-nonexistent object, but one with a
  concrete existence, since the possible object really is somewhere at some world.  The bare reading ("might be
  present") would demand `ι : A → ?A` in K, declined above; the two readings are the only consistent ones, and the
  source reading matches every serious use.  *Check (2026-12-08):* no V13 construction creates a witness root (every
  `addEntry`/`addEntryAt` adds `.decl`; generic `e` only in lemmas); they enter only through the starting context
  (`Ctx.root (n : List Entry)`, completeness for any `Γ`); V13 has no `Ctx.Presented`; witness naming (3.5) was
  never built.  Every witness a derivation uses is sourced: `y.dia` along an arrow (`Tree.Wit`'s step case, which
  also covers T's loop and B's converse).  So dropping them shrinks the contexts the metatheorems cover and nothing
  else.  Removal (clean-up pass, `docs/v12-cleanup.md`): about 55 sites in 16 files.  If witness naming is ever
  built, its root is an alias (`witEq` to a sourced witness), the one legitimate witness root.
* *Consequence of the `?A` reading: witness roots (the analysis behind the decision above).*  Today a witness root
  (`Entry.wit X`, `Tree.Wit (.root r)`) is a **free** `?X` at any position, read barely: `Env.Fits.wroot` asks only
  "absent, or an object of `X` there".  Uses: witness naming (3.5: `u` named for a witness `q`, linked by `witEq`),
  presentations' free witness names (v12m's `witAt`), and `Ctx.CraigReady.wit` even puts them at the walk's start.
  Under the predecessor reading:
  * a witness at a world needs a possible object held at a world with an arrow **into** it.  At a walk's start
    there is none in K, D, 4 (the root has no in-arrow); under T the loop supplies one (`here : ◇A → ?A`, the
    identity layer), under B the converse from a child (back witnesses);
  * a present witness root should be the content of some such possible object, not any object of `X`: `wroot`
    strengthened, or witness roots allowed only as names (`witEq` to a witness that has a source).  Witness naming
    already respects this; free presentation roots at the start do not.
  * To check: what needs free witness roots at the start (presentations, `CraigReady`, completeness for every
    context), and whether naming alone suffices.

*`∀ⁱ` against `⇑` types (2026-12-07, paper; supersedes the recommendations above).*
* *Outermost-only loses compositionality* (user).  Formulas still necessitate (a variable keeps its node; seen from
  deeper its type is `⇑²A`, still outermost), but terms do not: `boxtm (⇑x)` needs `□(⇑A)`, `⟨⇑x, z⟩` needs
  `⇑A × B` (and so `◇(⇑A × B)` for pairing under `◇`).  Formulas have the case (`□⇑P(x)`).
* *The collapse* (user's proposal): `□(⇑A) := A` read at the parent (`boxtm (⇑t) := t`), pairs distributing
  (`boxtm ⟨⇑t, z⟩ := ⟨t, boxtm z⟩`), and `◇(⇑A) := A × ◇𝟙` (`diatm y (⇑t) := ⟨t, diatm y unit⟩`, after
  `◇⇑p ↔ p ∧ ◇⊤`).  Types then normalise to outermost.  It needs every `⇑`-typed term under `□` to be rigid (`⇑t`),
  true in K, D, T, 4; false with B (`m.box.back`, `m : □□A`: the round trip, child-dependent) and 5
  (`n.box.side`).  *`□⊥`*: harmless while the collapse is a definition (`□(⇑A)` is no type, so nothing compares);
  if both readings coexisted, at a dead end `boxtm (⇑x) ≡ boxtm (⇑x')` for all `x, x'` (the term form of
  `□⇑p ↔ □⊥ ∨ p`).  Under D there are no dead ends.
* *Comparison with `∀ⁱ`.*  Outermost-only `⇑ⁱA` **is** `∀ⁱ` with the index on the type: every use of `⇑x : ⇑A` at
  `c` is `⇑` of a formula (`⇑x ≡ ⇑y` is `⇑(x ≡ y)`; atoms cannot mix `⇑x` with `c`'s terms, signature types being
  context-free) or needs nesting.  In K, D, T, 4 nesting with the collapse is the same language again, written
  compositionally (pairs across worlds split into two binders).  With B, 5 the non-collapsing families are deposits,
  determined by a source `m : □□A` the language already quantifies over.
* ⭐*So `∀ⁱ` is a stand-in (user, 2026-12-07).*  Being equivalent to outermost-only types, which are not
  compositional, the binders inherit their lack of principle.  The principled end state is `⇑` as a type former,
  nested anywhere, `∀ⁱx:A` read as notation for `∀x:⇑ⁱA`.  Step 1's machinery (slots at walk nodes) is its
  top-level case and stays.  Two questions remain: **presentation** (index on the type, term formers total:
  notation in K, D, T, 4, nearly so with B, 5) and **power** (does `□(⇑A)` range over families no term denotes,
  i.e. world-indexed choice: a Henkin-domain question like `□A`'s).  Both at the end state; clean-up entry in
  `docs/v12-cleanup.md`.  Still the fallback if Craig fails somewhere.
5. **The naming rule at every type**: a `ModalSys` flag; `Proof` rule (`∃`-elimination shape, as `cover`); its
   substitution and move cases; soundness for models satisfying the law (a `Model` field; full models do); the
   sequent rule (`□ψ` kept, fresh `x` with `◇_x ⊤, □_x ¬ψ`) with soundness, the ND translation and its cut case (it
   permutes, as `cover`); completeness by one more Henkin request.  Derived: weak D + N gives strong D, N + 4 gives the
   witnessed join.  About 800-1 500.
6. **The lifting lemma** (§5.19, written out): views and covers committed as roots, possible objects with nested
   extents and guarded eigen formulas, the nested matrix, (IL) and (IR); variants (branches made by the right side,
   D's branch, nested children at `◇◇` types, opened witnesses).  The riskiest step.  About 2 000-3 500.
7. **Assembly**: (T) and (O) for every cube system and strong form, under the flag.  About 300-600.

*Milestone 3: (G).*
8. **`⇑` binders**: `WFF.all`/`ex` and `Ctx.bind` generalised by a walk index; every `WFF` recursion; `sat`; ND and
   sequent rules; soundness; cut's principal cases; completeness (a witness at a walk layer).  About 2 000-4 000.
9. **(G)**: a tree interpolant on the walk turned into a formula at the focus (binders by `⇑ⁱ` binders, pieces under
   `⇑ⁱ`); popped branches by descriptions, as `craigGen`'s `descAt`.  About 1 000-2 000.

*Open questions, paper only, any time.*
* Whether Craig really fails without the flag for weak B and 5 (the KTB candidates of §5.19: invariance proofs).
* Strong 4 with the flag against an explicit constant-domain example (Kurucz–Wolter–Zakharyaschev's S4 one).
* Whether nested `⇑` types are wanted at all (2026-12-07: they are typable and D18 allows them; cost = index shifts under view steps;
  deferred to the end state, see
  "`⇑ⁱA` as a type" in §5.20).
* The constructive pass (cut elimination and the syntactic Craig A computable) stays last; (T)/(O)/(G) are
  classical (semantic invariants, completeness).

## 6. Order of work (§12.71 8, revised)

*Current plan for Craig (2026-12-10; supersedes the 2026-12-06 roadmap of §5.20, "Decided: `□ₖ` without a route
gate").*  Design: §5.20, "Revised again".  Aim: Craig at the bottom for the whole cube except strong 4 without B or
5 (accepted, user 2026-12-10: its preimage sits at the arrow's source, Barcan-shaped, with no route back).
Already built:
* K, D, T, 4 (weak; strong T and D) by the normal form (`craigOne`, `craigOneND`);
* step 1's binders `∀ⁱ`/`∃ⁱ`, which become unnecessary under this plan.

*Risks, most serious first.*
1. **Cut elimination under the graft.**  In `□`'s principal case a fresh child `c` is replaced by any move target
   `l`.  The 2026-12-06 pass rejected two readings of "down" and needed labelled steps for a third:
   * (D1), to the tree parent: unstable under the graft;
   * (D2), reverse the last move: oscillates;
   * (D3), `⇣`: needed labelled walk steps.

   The move back names its target by position, so the graft maps it, and recorded arrows map by `Arrow.map`.
   Unchecked: routes through `c` after grafting at `l`, including `l = p` under T or B.
2. **The case `⇣` left open** (§5.20 (9)): a branch at a node the walk has left for another subtree.  The move
   back reaches any held world (under B: down through `p`, up through `c`), so it should close; unchecked.
3. **K5/KD5: nothing at the root depends on a later node.**  Argued, not checked.  If it fails, the forgetting `⇑`
   returns for those two systems.
4. **`□ˢ`'s Henkin request** (a fresh child of the root, from deep in the tree): "not checked in detail" (§5.20
   (6)).  The move back's truth case should be `⇑`'s.
5. **`eucl`'s `Free` condition** (frozen layers) may block arrows the transcription needs under 5.
6. **Positions in formulas**: substitution, moves, `Der.map` and weakening must carry the target.  This follows a
   proven path (addresses carry positions), but it touches every recursion.
7. Low: coexistence with `∀ⁱ` (their indices stay well defined); the walk-only-former precedent (§5.20 (7) already
   pairs "move ↔ address step").
8. Scope creep: eliminating the forgetting `⇑` is not needed for Craig.  Keep it off the critical path.

*Paper passes before building.*  P1 and P2 decide whether to go ahead; P3-P6 are shorter.
* **P1, cut elimination.**  The move back's principal case and permutations; `□`'s graft with recorded routes
  (`l = p`); `□ˢ`'s graft onto the root's child.  Must conclude that targets and routes map, with no labels.
* **P2, transcription.**  The left-subtree example (`p, c, g, q, h`), the strong-B crossing and §5.19's KTB
  candidates, with interpolants written out and walks checked.
* **P3, the K5/KD5 root argument.**  Every `Cover` row and map; the transcription's order for pieces at the root.
* **P4, `Free`.**  The arrows P2 and P3 use, each derivable with frozen layers.
* **P5, `□ˢ`'s Henkin request** in the canonical construction.
* **P6, representation.**  The move's Lean form (target position and route; `Ctx` grown by several arrows),
  weakening (`Ctx.Inc`, a prefix of `past`), `MoveSubst`.

*P1 result (2026-12-10, paper): passes, with one design consequence.*
* *How grafts act.*  `Ctx.Moves ρ Γ Γ'` sends positions by `ρ` and asks `Γ.past.map ρ <+: Γ'.past`.  Arrows map
  by `Arrow.map`, given up-edges to arrows (`Tree.Moves.up`) and `Free` preserved.  `□`'s principal case is
  `Ctx.push_moves`: `upd id c l`, onto `Δ.go l ha`.
* *The move back maps.*  Its target is a position, so `ρ` sends it.  Its route is a list of arrows, each sent by
  `Arrow.map`.  The source `Γ.goRoute t r` maps onto `Γ'.goRoute (ρ t) (ρ r)`, and the past condition holds
  step by step.
  * This is (D1)'s failure avoided: nothing is computed from the tree's shape after the map.
  * It is (D2)'s avoided: the target is named, so nothing oscillates.
  * It is (D3)'s labels avoided: nothing needs to tell calls from returns.
* *Routes through the grafted child.*  A route through `c` becomes one through `l`, generically.
  * `c → f` is `symm (up f c)`, sent to `symm` of `f → l`.  When `l = f` (T), that is `f → f`; when `l` is `f`'s
    parent (B), it is `l → f`.
  * Every case is `Arrow.map`'s induction.  Its `Free` side conditions belong to P4.
* *The move back's own cases.*  Its principal case is `⇑`'s: both rules are invertible, and the cut moves to the
  body at the target.  It permutes with every other rule: no fresh name, no object (D18).
* *`□ˢ`'s graft.*  The fresh child `q` of the root goes to any move target `l` of the root.  The step `e → q`
  (Euclidean closure from the up-edge `root → q`) is sent to `e → l` by `Arrow.map`.
* ⚠ *Design consequence: the route is observable while the forgetting `⇑` exists.*  A `⇑` inside a move's body pops
  the route's last arrow, landing on an intermediate route node.  So the route is part of the formula's meaning,
  and a system-chosen route would bring back the KB/S5 inclusion problem.  Options:
  * (a) **the route is data in the formula** (Lean: positions with `Arrow` proofs, mapped pointwise).  The paper
    shows its kind (back: retrace; cluster: one step) only when a `⇑` in the body reaches it.  *Recommended.*
  * (b) `⇑` pops a whole route: labels in `past`, (D3)'s cost.
  * (c) `⇑` untyped across a route step: labels again.
  * (d) no forgetting `⇑`: the route becomes invisible.  But the forgetting `⇑` is not ruled out (user).
* *Naming.*  The move goes to any held world, forward as well as back (for example to a held child `s` from a
  revisit of `p`).  "Move to a held world" is the accurate name.

*P2 result (2026-12-10, paper): B passes generically; the examples check.*
* *Generic argument.*  Under B every node is reachable from every node by arrows (converses and up-edges).  So
  `MFB.satP` transcribes **in its own order**:
  * a piece at `n`: move to `n`, then the piece;
  * a binder at `n`: move to `n`, bind, move back, then the rest under the binder;
  * an opening at `n`: the same, with the rest in the opening's scope;
  * a branch at `n`: move to `n`, then `□`/`◇`.

  Each node is created by its branch before any piece uses it, so every target is held.  Pieces keep the
  multiformula's positions, so addresses stay typed with no re-nesting.  `sat_conv` holds because moves change
  only the focus and the environment is fixed: each piece is read at its node, as in `MFB.satP`.  No `∀ⁱ`,
  no forgetting `⇑`, no `◇⁰` at walk nodes.
* *`⇣`'s open case* (`c`, `g` under `c`, `q`, `h` under `g`).  At `g`: to `p` (`g → c → p`), `◇`/`□` to `q`.  At
  `q`, `q`'s binders, then to `g` (`q → p → c → g`) and the branch `h`.  An object bound after `h` and read at `q`:
  to `q` (`h → g → c → p → q`).  Its terms are typed by the same arrows.  Closes.
* *The KTB candidate* (above, "Weak B: a counterexample candidate").  The interpolant, with no binder at a held
  world: `◇∀w:□Var. ⟨to p⟩ ∃y:□Var (y_{p} = w_{p} ∧ ⟨to s⟩ B(y_{s}))`.  Here `w_{p}` is B's deposit (arrow
  `s → p`), `y_{p}` T's stay, and `y_{s}` the edge.  Walk `p, s, p, s`.  Closes.
* *The two-children crossing* (§5.20 (9)): to `p`, the branch `q`, then to `c` for `⇑²`'s pieces.  Closes.
* Left for P3: the same argument under 5, where it holds in the cluster, and the root.

*P3 result, revised (2026-12-10, paper): the permutation argument fails in weak K5/KD5, at one identified point;
it holds in every other system with 5.*
* ⚠ *Correction to (i) below.*  `Var`-typed terms at the root are root-local, but `□A`/`◇A`-typed ones are not.
  5's `side` map exists at term level: `boxtm (x.box q')` at the root, with `q'` the root's new frozen child and `x`
  at a child `c`.  It is typed by `eucl` (`root → c`, `root → q'`, `Free c`), as `Term.liftB` is.  So a root
  instantiation (`∃R`/`∀L` at the root, witness `side x`) can depend on an eigenvariable bound at `c`.  The root
  rule must then sit above `c`'s rule, and the interpolant needs a root binder after `c`'s binder.  No permutation
  removes a dependency carried by a witness term.
* *Where the dependency can be absorbed.*  Every use of such a `z : □A` at the root is up to `≡` (Leibniz), and
  its content lies in the root's successors.  So the binder can move to `c`, as `∃w:□A` at `c` with `z := side w`,
  whenever every root object equals some `side w`:
  * **K45, KD45**: 4's `keep` sends `z` to `c`, `R(root) = R(c)`, and `z ≡ side (keep z)`.  Absorbed.
  * **K5, KD5 with strong 5** (`FiveStrong` for `□A`, `FiveStrongW` for `◇A`): `side` is onto (`Cover.liftB/liftD`
    with `q` the root).  Absorbed.
  * **KB5, S5**: the root is reachable by moves.  No issue.
  * **Weak K5, KD5** (a missing lift): `side` need not be onto, and the root's `□A` domain can be larger than the
    image.  **Not absorbed.**  These systems need a root binder after a child's.
* *What supplies it there:*
  * the forgetting `⇑` (pop to the root, bind, move to the held child; the fallback below);
  * or a binder at a held world (`∃ⁱ`, i.e. `⇑` as a type).
* So the only system-level cost of having neither is Craig at the bottom, by this method, for weak K5/KD5.  These
  are already the cube's odd ones out: v12m's completeness gaps, and the only systems needing `□ˢ`.

*P3 result, first version (superseded in part, see the correction above).*
* *(i) No object at the root depends on a later node* (true for `Var`-typed terms and for `Cover`; false for `□A`/`◇A`
  terms, see above).
  * Terms: no arrow enters the root under K5/KD5.  Only `up`, `refl` (T), `symm` (B), `trans` (4) and `eucl` (from
    an arrow into the root) could produce one.
  * `Cover`'s rows:
    * `box` and `dia` need T or B, so they are off;
    * `liftB` and `liftD` under 5 need `q → p` with `o` at `p`, so `p` is never the root (with `q` the root, `o` sits
      at a child: forward);
    * `ext` (strong D) stays at one world, and its `n : 𝟙` carries nothing.
* *(ii) Open: quantifier order.*  `MFB.satP` may nest a root binder inside a later node's binder or branch.  That
  comes from the proof's rule order, not from term dependencies.  Hoisting it above them changes the prefix
  (`∃x ∀y` against `∀y ∃x`), which is sound only by a permutation argument on cut-free derivations.  That argument
  is not done.
* *(iii) Fallback: the forgetting `⇑` plus the move to a held world.*  Lexical naming changes what forgetting
  costs: a popped world can still be *named*, and moved to when a route exists.
  * At `c`: `⇑` down to the root, bind there, then move to the held world `c` (root to `c` by up-edges, always a
    move), and continue.
  * The same gives `□ˢ` as a derived form: `⇑` to the root, `□` to a new child `q`, then move to the held `e` (`q → e`,
    one Euclidean step).
  * So K5/KD5 need **no new former** if the forgetting `⇑` is used there.  Build step 3 would shrink to a
    derivation, and P5 (`□ˢ`'s Henkin request) would be moot.  This is the forgetting `⇑`'s one use in the plan.
  * To check: the derived `□ˢ` against the primitive one, and `sat` of the `⇑`-then-move pattern.

*P4 result (2026-12-10): passes.*  `Ctx` carries `thawed : tree.Thawed`: every layer of a context's tree is
`Free`.  Only a term's own `□` layer (`boxtm`, inside a `View`) is frozen.  The transcription's moves are formula
moves, between `Ctx`s, so every `eucl`/`symm` side condition holds, and `Arrow.map`'s `Free` hypothesis holds on
grafts (`Ctx.push_moves` asks `Free l`, as now).  Pieces' terms are unchanged, so no term-level move is added.

*P6 result (2026-12-10): passes; the former mirrors `⇑`.*
* *The former.*  `WFF.goto (t : Pos) (h : Γ.tree.Route Γ.focus t) : WFF σ (Γ.goto t h) → WFF σ Γ`, where
  `Route := Relation.ReflTransGen Γ.tree.Arrow`.  `Ctx.goto`: the view at `t` (as `Ctx.down` uses `View.at`), the
  past extended.  Every recursion gets a case shaped like `up`'s; `sat` sets the focus to `t`.
* *Recording.*  Either (R1) one walk step per move, with `Tree.Walk`'s step condition relaxed to `Route`; or (R2)
  every arrow, which needs the route as data (P1).  R1 makes the route invisible to the syntax: with the forgetting
  `⇑`, `⇑` undoes a whole move, with no labels, so P1's observability problem disappears.  Its cost is that the
  walk's length counts moves, not arrows.
* *Weakening* (`Ctx.Inc`: `past` a prefix; walks extend backwards) is unchanged.  *Maps* (`Ctx.Moves`): `goto t h`
  goes to `goto (ρ t) (h.map)`, with `Route.map` from `Arrow.map` (P1, P4).  *(U)* (`SatPath`, `B = false`,
  `Five = false`) needs `head_arrow` only in `up`'s case.  Moves are untyped there.

*Removing the forgetting `⇑` (2026-12-10, the user's question).*
* *Does everything work without it?*
  * K, D, T, 4: yes (normal form).
  * B systems: yes (P2).
  * K45, KD45, KB5, S5, and K5/KD5 with strong 5: yes (P3 revised).
  * **Weak K5/KD5**: only if a binder at a held world (`∃ⁱ`) stays; otherwise Craig at the bottom by this method is
    lost there.
  * Completeness: unaffected.  `⇑` appears in the canonical model only as its own truth case
    (`holds_up_iff`).  B's rules are `box_elim` along `Arrow.symm`, and `Cover.says` does not look back.
  * B's open laws are stated with moves (writeup §2's argument holds with "move to a held world" for `⇑`).
* *Where `⇑` is used* (grep): only as its own former.  There are cases in every recursion (about 40 files; heaviest
  `SeqCraig` 78, `SeqCut` 34, `CraigGen` 22, `Lower` 20, `TreeCraig` 17); its ND rules, sequent rules,
  soundness, cut and truth cases; Leibniz's case.  Craig A's fragment restriction `UpFree` becomes trivial.  No
  construction builds a `⇑` formula for another purpose.
* *Cheaper first or last?*  **First**, if it goes at all.
  * Building the move with `⇑` present needs either R2 (route data, mapping lists of arrows, `⇑` popping route
    steps) or R1's whole-move undo.  Both are work for a former that would then be removed.
  * Removal is mostly deletion, with low risk.
  * Removing the **walk** itself, once `⇑` and the walk-indexed binders are gone, is a large `Ctx` refactor.  Leave
    it to clean-up.
* *Options:*
  * (A) Keep `⇑`; record moves by R1 (one step each, `⇑` undoes a move).  Cheapest to build, and weak K5/KD5
    covered by `⇑`.
  * (B) Remove `⇑` first; keep the binders `∀ⁱ`/`∃ⁱ`, re-indexed by held world (position) rather than walk steps.
    They are `⇑` as a type, the type side of the move (the "formers match operators" pairing).  They cover weak
    K5/KD5's root binders and strong 4's formula form.  The walk then has no readers: drop it at clean-up.
  * (C) Remove both: weak K5/KD5 lose Craig by this method.

*Two candidates (2026-12-10; to decide after the checks below).  Supersede options (A)-(C).*
* **(D), the travel route.**
  * Remove the forgetting `⇑` first.
  * Uniform formers gated only by `Tree.Arrow`:
    * `goto t` (one arrow from the focus to `t`; longer trips are nested `goto`s, so the count of moves is the
      nesting depth, with no route data);
    * `□_m` (branch at `m`, typed when `m`'s new child is one arrow from the focus: plain `□` in K, T, 4, B; any
      `m` under 5, so `□ˢ` is its 5 instance).
  * Binders re-indexed by position and gated the same way, covering weak K5/KD5's root (`□_root A`).
  * Clean-up: drop the walk; binders become type formers.
* **The ν route, the memory route.**  `□` decomposes as `ν. goto ▢0`.  ν binds a fresh successor and the focus
  stays.  `ν_m` (at a held world) and binders at held worlds are memory, not travel; `goto` moves only along
  arrows.
  * *Rules:* νI is □I with the focus left behind (premise at `p`, tree extended by a fresh child).  νE
    instantiates at any move target of `m`, focus staying.  `□`'s rules are ν's plus `goto`'s.  `D_open` is νE at
    a fresh world.
  * *Transcription:* bind every world and object at the root in `MFB.satP`'s order, and reach each piece by
    forward `goto`s along tree edges.  These exist in every system.  So: no move back, no forgetting `⇑`, no gates,
    no walk.
    * Weak K5/KD5: the root binder is just a binder at the root.
    * Strong 4's crossing: `ν c. ν q. ∀n:@c(□A). ∀n′:@q(□A). ∃o:□A. ∃o′:□A. (goto c C(o′, n) ∧ goto q Q(o, n′) ∧
      P(o, o′))`.  Every `goto` is an edge, so this closes on paper.
  * *Expressivity:* hybrid-like even in K (backward-looking quantification over successors).  Base theorems
    preserved only at the level of proofs.  Positioning: writeup §9.
  * *End state:* types decompose as formulas do (writeup §7).
    * `□A = ν. @▢0 A` and `◇A = ν. @▢0 ?_p A`.
    * Paired formers: ν ↔ ν, `goto` ↔ `@`, `◇⁰` ↔ `?_s`, with `?_s A` sourced (typed only when `s → focus`; its
      domain is the image of `dia`).
    * ν-types are primitive carriers, not all families.
    * `□`, `◇`, `◇_x` stay as derived notation.
    * The 2026-12-07 decision ("`⇑` as a type former, `∀ⁱ` as notation") becomes `@`/ν as type formers with
      ordinary binders.
  * ⚠ *Risks:*
    * D18 and the frozen `boxtm` layer must be restated for term-level ν and `@` (term `goto` only along arrows,
      not out of the new world);
    * `VarType` gains world indices: the largest cost, end state only;
    * completeness must respect `?_s`'s law (a Henkin witness at the source);
    * `Cover`'s `?`-rows need explicit sources.
* **Checks before choosing:**
  1. ν's and `goto`'s rules, using Braüner's hybrid ND as the template, and ν's principal case at a held `m` (the
     graft, as `□ₖ`'s);
  2. the strong 4 crossing and the weak K5 interpolant written out in full;
  3. ν's Henkin request;
  4. whether the forgetting `⇑` and the walk can both go (under ν nothing reads the walk);
  5. under (D): `□_m`'s principal case, and single-arrow `goto` in the B transcription.

*The ν route: paper checks 1-4 (2026-12-10).  All pass; nothing found against the route.*  Rules designed
directly; Braüner's hybrid ND not yet consulted (still to verify, writeup §9).
* **Check 1: rules and cut elimination.**
  * *`goto t φ`.*  Formation: `φ : WFF σ (Γ.at t)`, with `Γ.tree.Arrow Γ.focus t`.
    * `sat` sets the focus to `t`.  The gate is the principle (no moves the frame does not give); soundness would
      hold without it.
    * ND: φ at the target and `goto t φ` here are interchangeable (as `up_intro`/`up_elim`).
    * Sequents: `gotoL`/`gotoR` are invertible.  The principal cut becomes a cut on φ at the target (located
      sequents already cut across the tree, `cutAt`).  No eigen-node, so it permutes freely.
    * Maps: `goto t` goes to `goto (ρ t)` by `Arrow.map`.  Weakening keeps arrows (`Sk.arrow`).
    * If the walk is kept, `goto` records one arrow, so the walk stays a path of arrows.
  * *`ν_m φ`.*  Formation: `φ : WFF σ` (the tree extended by a fresh child `c` of a held `m`, focus unchanged).
    `ν = ν_focus`.  Gate: a forward route from the focus to `m`, so that `c` is reachable by `goto`s.
    * `sat`: `∀ v, R (η.world m) v → sat (η.push c v) φ`.
    * νI: from φ at the extended tree, `c` occurring in no open assumption (□I's eigen condition).
    * νE: from `ν_m φ` and `Γ.tree.Arrow m l`, conclude `φ[c := l]`, focus unchanged.
    * The instance map is `upd id c l`, as `Ctx.push_moves` but keeping the focus (`f ≠ c`, so `ρ f = f`).
      `Tree.Moves.up` holds: `m → c` goes to `m → l`, and `c` is a leaf.  `Free l` holds (contexts are thawed),
      and `c`'s layer merges into `l`'s, as in `□`'s graft (§5.19 step 3).
  * *Principal case `νR`/`νL`:* `Der.map` by `upd id c l`, then a cut on `φ[c := l]`, a smaller formula.  This is
    `□`'s case with the focus left behind.  `νR` permutes as `□R` (eigen-node); `νL` freely.
  * *Derived:* `□φ := ν. goto ▢0 φ`.  □I is νI then gotoI, and □E is νE then gotoE.  `D_open` is νE at a fresh
    world.
* **Check 2: the interpolants written out.**  Bind every world and object at the root, in `MFB.satP`'s order, and
  reach each piece by nested forward `goto`s along tree edges.  These exist in every system.
  * *Strong 4's crossing covers* (§5.20, "Two follow-ups"), at `p`:
    `ν̄c. ∀n:@c(□A). ν̄q. ∀n′:@q(□A). ∃o:□A. ∃o′:□A. (goto q Q(o_q, n′) ∧ goto c C(o′_c, n) ∧ P(o, o′))`.
    * The binder at `c` is held from `p` (arrow `p → c`).
    * `o_q` and `o′_c` are read along `p → q` and `p → c`, and every `goto` is an edge.
    * `o′` comes after `n′` and is used at `c`: the crossing is just binder order at `p`.  **Closes.**
  * *Weak K5/KD5's root binder* (P3 revised), at the root `r`:
    `ν̄c. ∀x:@c(□A). ∃z:□A. (goto c ψ(x) ∧ ν q. goto q S(z_q, x_q))`.
    * `z`'s witness `side x = boxtm (x.box q′)` is typed by `eucl` (`r → c`, `r → q′`).
    * `x_q` is typed by `c → q` (Euclid).
    * `z` is bound at the root after `x`, and the focus never left.  **Closes.**
  * *Strong forms as formulas,* now all statable:
    * B: `ν c. ∃m:@c(□A). m_p ≡ n`, with `m_p` along the converse `c → p`, so no `goto` is needed;
    * strong 4: `ν c. ∀n:@c(□A). ∃o:□A. goto c □(o_{▢0} ≡ n_{▢0})`, with `o` read along 4's composite.

    The "strong 4 cannot be stated" finding above holds only without binders at held worlds.
* **Check 3: ν's Henkin request.**  `¬ν_m φ` at Γ: open a fresh child `c′` of `m` in the chain, and add
  `¬φ[c := c′]` at Γ, focus unchanged.  This is `□`'s request located at Γ instead of at the child.  The chain
  already opens fresh worlds at any open world (`□R`, `D`).
  * Truth case: `ν_m φ` holds iff `φ[c := l]` holds for every `l` with `Arrow m l` in the limit tree.  (⇒) is νE;
    (⇐) is the request, by contraposition.  `□`'s case with the focus kept.
  * Binders at held worlds reuse `∀ⁱ`'s completeness, re-indexed by position.  Low risk.
* **Check 4: can the forgetting `⇑` and the walk both go?  Yes.**
  * `⇑`: no use left.  The transcription uses none, and B's and 5's laws use `goto` along their arrows (or terms
    alone, as strong B above).  Completeness never needed it.
  * Walk: its readers were `⇑` (gone), the walk-indexed binders (re-indexed by position: from the root, the focus
    never moves, so walk indices could not serve anyway), `Ctx.Inc`'s prefix and `reroute` (both trivial without
    a walk), and (U).
  * (U) (`sat_agreeP`) is used only by milestone 1's normal form (`TreeNorm`).  It holds for the base fragment
    (no `goto`/ν), restated with tree ancestors instead of walk positions.  `goto` to a descendant breaks it in
    general, so it stays a base-fragment lemma.
  * Timing: the walk is harmless meanwhile (`goto` records one arrow, ν records nothing), so drop it at clean-up.
* ⭐**Decided (user, 2026-12-10): no type of possible contents; `◇⁰` at a held world.**  Supersedes check 5
  below.  Full account: writeup §7, "Types".
  * Formula formers:
    * ν;
    * `goto t`;
    * `◇⁰_{x.dia t}`: `x : ◇A` held at its node `s`, `Arrow s t`; the focus uninvolved, with `t`
      forward-reachable from it on the ν route.

    `goto_x t := ◇⁰_{x.dia t} goto t`, `◇_x := ν̄. goto_x ▢0`, and `□`, `◇` are derived notation.
  * Types: `□A = ν. @▢0 A`; `◇A` primitive; `@t A`.
  * A content exists only as the sourced address `x.dia t`, a value once opened.  So there are no `?`-binders, no
    sourcing rule and no free logic.
  * Rules and semantics are today's `optx_intro`/`optx_elim`, with the mark at `t` instead of at the focus (the old
    step 3, by position).
  * *Why:* the user prefers getting rid of witnesses.  This returns to the original K design (possible objects,
    `◇_x`).  A primitive `?_s A` needs a sourcing rule for its binders, which the user does not want, or binders
    defined through the source, which are not a binder's standard rules.  Having no binders loses compositionality.
  * Clean-up: "drop free witness roots" stands, and the entry `.wit` goes with it.
* **Check 5 (superseded): `?_s A` primitive, `◇A := ν. @▢0 ?_p A` (user's question).  Goes through, with one new
  rule.**
  * *Typing.*  `?_s A` at `v` when `s → v`; T's loop gives `?_s A` at `s`.  Grafts and νE send the source with
    `ρ`, and the arrow by `Arrow.map`.
  * *Simplifications.*
    * A possible object is a ν-family of `?`-contents, so the address step `.dia l` becomes `.box l` at a `?`-type.
      `Step.dia` and `Ref`'s `dia` case merge into `box`'s.
    * Opening is then a fact about a `?`-typed address (`◇⁰`, `Ctx.openW`, unchanged).  `Tree.Wit` becomes
      "`Ref` at a `?`-type".
    * Witness roots become sourced declarations `x : ?_s A`, which replaces the clean-up job "drop free witness
      roots".
  * *Identity.*  Absent contents are indistinguishable: no formula reads an absent `x : ?A` except through `◇⁰`,
    which fails.  So `?_s A` at `v` is, up to `≡`, the present values of `s`'s possible objects at `v`, plus one
    absent content if some object of `s` is absent there.
  * ⚠ *The new rule.*  Binders over `?_s A` need §5's law (the domain is the image of `dia`) to be derivable,
    otherwise contents could be ghostly.  So a **sourcing rule** is needed, shaped like `cover`: from
    `x : ?_s A` at `v`, a fresh `y : ◇A` at `s`, with fact `y_v ≡ x`.
    * It is sound in every model, since the law is part of what `?_s A` means.
    * It is a surjectivity in the **base**, and it flows **backwards**: `y` at the source depends on `x` at the
      later `v`, as strong 4's covers do.  Without the ν route this would put a strong-4-type crossing into K
      itself.  Under the ν route, binders at held worlds absorb it (check 2's pattern).  So `?_s` primitive is
      viable **only with the ν route**.
    * Alternatives: no binders over `?`-types (`?` only a type of terms), or no law (ghostly contents, against
      writeup §5).
  * *Strong forms' `?`-rows* (`Cover.dia`, `liftD`) are restated with explicit sources (`o_q` present and `≡ n`;
    `liftD` as a ν-family read one move on).  No change of content.
* **Cheapest build path found:** turn `⇑` into `goto` rather than deleting one and adding the other.  `up`'s
  context is the view at `past.head`, and `goto`'s is the view at a named `t` with an arrow.  Every recursion's
  `up` case becomes the `goto` case with little change.  The semantics changes from popping to extending the walk.
  (U)'s `up` case moves to the base-fragment restriction.

*Order of work (line counts are guesses, against §5.20's 2 000-3 500 for `⇣` and `□ˢ` with labelled walks).*
⚠ *Written for the move-back plan.  To be redone once (D) or the ν route is chosen; step 0's paper passes are
followed by the checks listed under "Two candidates".*

| step | content | guess (lines) |
|---|---|---|
| 0 | P1-P6, results recorded in §5.20 | — |
| 1 | the move back: former, `Ctx` route extension, `sat`, substitution and moves, ND and sequent rules, soundness, cut case, truth case (mirror `⇑` and `box_elim`) | 1 200-2 500 |
| 2 | transcription for B (KB, KDB, KTB, every strength) and the cluster systems (K45, KD45, KB5, S5) | 600-1 200 |
| 3 | `□ˢ` (mirror `□` at the root: rules, graft, Henkin request), then the K5/KD5 transcription | 900-1 800 |
| 4 | the cube statement, with strong 4 without B or 5 documented as the exception | 200-400 |
| 5 | clean-up: `∀ⁱ`/`∃ⁱ` retired or kept as notation; the forgetting `⇑`; `TreeNorm`'s role; the end-state exception | separate |

Step 2 comes before `□ˢ` so that the B systems give a working result early and test the move back.  **Not to build:**
the old step 3 (`◇⁰` at walk nodes) and the ungated `□ₖ`.

*Earlier plan (kept for the record).*

1. **This specification**, through §1.3, §3's table, the edge kinds for T, D, 4, B, 5 (with the
   K5/KD5 gap's design question), and §4.  B and 5 are "morally finished" here, as checked paper
   arguments.
2. **S0, the deciding prototype:** K with `◇⁰` and `⇑`.  Syntax, semantics, substitution, and
   soundness.  Stop if it is not simpler than v12m.
3. Completeness for S0 (**done**, §5.12: worlds as stacks, not a port of the OG/OA trees), then T and
   4 (**done**, §5.15), the strong forms of T, D and 4 (**done**, §5.16), then B and 5 together (proposal: §5.17).
4. `GKN` for the extended language, with translations to and from the stacked ND (D10).

---

## 7. Clean-up items absorbed (from `docs/v12-cleanup.md`)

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

## 8. Questions

* ~~Q1~~ (answered: §1.2, D5).  ~~Q2~~ (D9).  ~~Q3~~ (D10).  ~~Q4~~ (D11).
* ~~Q5~~ (answered: only `□`-bodies project; §1.2).
