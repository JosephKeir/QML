# Write-up notes

Framings and arguments agreed with the user for the eventual write-up.  Each entry names its source
(spec section, design note); the detailed arguments stay there.

## 0. Terminology: strong surjective and strong injective forms; naming and comprehension

*(User, 2026-12-17.)*  Each axiom X (K, D, T, B, 4, 5) has a weak form, its frame condition, and two
strong forms on its map (§1, §10, §11), one for each half:
* **strong surjective X**: X's map is onto (`onto m k`): every object at the far end comes from one at
  the near end;
* **strong injective X**: X's map loses nothing (`inj m k`): objects that agree at the far end are the
  same.

Say which half when it matters: *for necessary objects* (`box`: `ν`-types, `□A`) or *for possible
objects* (`dia`: `◇A`).  The kinds: K = `edge`, T = `loop`, B = `conv`, D = `ser`, 4 = `comp`, 5 =
`eucl`; for 4 and 5 the map is the lift (§11).  "Strong X" alone means both forms.  Entries written
before §10 predate the injective forms, and their "strong form" is the surjective one.  V13's "strong
D" (`DStrongW`, `∃o:◇𝟙. ◇_o ⊤`) is strong surjective D for possible objects, read at `𝟙` (§11.5).

**Naming and comprehension** are K's strong surjective forms.  K's strong forms lie outside the cube
(plan §1 table, §2.4).
* **Naming** is strong surjective K for possible objects, `onto dia edge`.  At every arrow `s → t`, every
  object at `t` (of the content type `A`, read at `t`) is the content at `t` of some possible object
  `o : ◇A` held at `s` and present at `t`.  The possible object is a name, held at `s`, for the object
  at `t`: whatever exists at an accessible world can be named from here.  As a formula it is the
  possibilist Barcan form, `◇∃x:A φ(x) → ∃o:◇A ◇_o φ(o's content)` (§12).
* **Comprehension** is strong surjective K for necessary objects, `onto box edge`.  At every arrow
  `s → t`, every object at `t` is the value at `t` of some necessary object held at `s`.  At the types
  `□A` it is the Barcan form for necessary objects (§12).

## 1. The organising principle: axioms are arrow operations, their content is transport

*(Agreed 2026-12-07; spec §5.20, "The object maps at one world" and its refinements.)*

A modal system is a set of **operations on arrows**; its content about objects is the **transport of
domains along those operations**; its strong (surjective) forms say that each transport is **onto**.  Nothing
else is added per axiom: formula formers (`□`, `◇_x`, `◇⁰`, `⇑`, binders) are the same in every
system (2026-11-17 end state).

| Axiom | Arrow operation | `□` half (at a child) | `◇` half | Propositional, at a child | Strong surjective form |
|---|---|---|---|---|---|
| K | — | `box : ⇑□A → A` | `dia : ⇑◇A → ?A` | `⇑□p → p` | — |
| T | loop | `here : □A → A` | `here : ◇A → ?A` | `□p → p` | `here` onto |
| B | converse | `back : □A → ⇑A` | `back : ◇A → ⇑?A` | `□p → ⇑p` | `back` onto |
| 4 | composition | `keep : ⇑□A → □A` | `keep : ⇑◇A → ◇A` | `⇑□p → □p` | `keep` onto |
| 5 | Euclidean side step | `side : □A → ⇑□A` | `side : ◇A → ⇑◇A` | `□p → ⇑□p` | `side` onto |
| D | an arrow out of each world | none (weak); `□A → ◇A` on a held witness (strong surjective) | — | `□p → ◇p` | the map exists (`DStrongW`) |

* Read at a child `c` of `p`, with `⇑A` as a type (objects of `A` at `p`) and `?A` the possible
  contents (present or absent; `◇⁰` alone turns `?A` into `A` where present).
* Both halves map the same way.  The `◇` law's propositional form runs outward (`p → ◇p` for T):
  types are not formulas, since a value does not determine a possible object.
* *Patterns.*  T is K with the `⇑` dropped (the predecessor is the world itself); B is K with the `⇑`
  moved to the other side (the converse); 5 is to 4 as B is to K.  B and 5 are the two axioms whose
  maps land in a `⇑` type, which is why `⇑` is ineliminable exactly with them.
* *D is the exception, for a reason (decided 2026-12-08, user).*  The other operations are **functions** with
  determinate endpoints (loop `w ↦ (w → w)`, converse `(w → v) ↦ (v → w)`, composite and side step: two arrows
  to one), and a transport map needs a determinate arrow to carry objects along.  D is only `∀w ∃v, R w v`: an
  arrow with no determinate target, so no transport and no surjectivity.  Its law is existential, not `□` of a
  child law, so there is no child to state it at (none is given); it is stated at the parent, and its content is
  propositional (`◇⊤`), which is why its strong surjective form lives at the subsingleton `𝟙`.  (v12 found the same from
  another side: function, relation or existence "is forced by whether a canonical arrow exists".)
  * *D's natural form is `⊢ ◇⊤`, not `□p ⊢ ◇p`* (user, 2026-12-08).  It has no schematic letter, so nothing is
    carried from one world to another: the propositional shadow of an arrow operation with no determinate target.
    `□p → ◇p` is derived in K, as its object form `□A → ◇A` on a witness (v12m `D_schema`) is derived from strong
    D by K's `strength`; reading the derived form as primary is what sent us looking for a map of D's own.  Weak
    and strong surjective D are then one formula, plain and witnessed: `⊢ ◇⊤` (`D_open`, open a world) and
    `⊢ ∃x:◇𝟙.◇_x ⊤` (v12's `D_ex`; witnessed `D_open`, open a world with its source, clean-up entry), as `◇_x`
    is to `◇`.
  * Weak D: opening a new world (`D_open`, `Der.serial`), frame-only.  Strong surjective D: `DStrongW`, a held possible
    object witnesses `◇⊤` (`∃x:◇𝟙.◇_x ⊤`); by K's `strength` it gives `□A → ◇A` on that witness at every type
    (v12m `Proof.D_schema`).  Not a surjectivity in V13's reading.  V14 reads it as one: D's map for possible
    objects, onto at `𝟙` (`onto dia ser`, §11.5).
  * *Declined (2026-12-08):* `ι : A → ?A` in K.  It holds at any child, so it is not D's map (reading D at a
    child loses D's content, which the child already witnesses); its surjectivity would collapse `◇` into `□`
    (the wrong direction, nobody's strong surjective form); necessitated it would give a full-extent `□A → ◇A` and make
    weak D prove `DStrongW`.  `x : ?A` keeps the reading "`x` may be in the image of a possible object held
    by a predecessor" (spec §5.20).
* *Base, not axioms.*  Presence (`◇⁰`, `?A`) belongs to K's language; axioms add maps on what the base
  supplies.
* *History worth telling.*  v12 repeatedly added per-axiom structure (`Back`, `Ret`, links,
  `ret_monoS`, side terms with laws) and each time folded it back into a map plus a law.  The table is
  where that ends.
* *Without the forgetting `⇑` (2026-12-10, user; spec §5.20, "Revised again", paper).*  Every weak map can be
  stated without the forgetting `⇑`.
  * Maps landing at the later world (K, T, 4) are terms at the focus.
  * B's and 5's maps, which land at the earlier world, are reached by the move back and by `□ˢ`.

  The strong surjective forms are statable as formulas, except strong surjective 4.  Its preimage sits at the
  arrow's source, so the binder for it must come after the child's, at the parent.  That needs `⇑` as a type
  (`∃o:⇑(□A)`).  Strong surjective 4
  lives in the calculus as the `cover` rule regardless.  (Leaning: present it as a rule, with its formula form
  given semantically.)
* *Status.*  T, 4 (and their strong surjective forms) are built this way (`Tree.Arrow`, `box_elim` with an
  arrow, one `Cover` row per strong surjective form).  B's and 5's maps need `⇑A` as a type to be stated at one
  world (end-state decision, cleanup entry "`∀ⁱ`/`∃ⁱ` binders are a stand-in").  Strong surjective 5
  (D12) is unbuilt; it is stated as extension rows today.

## 2. Why `⇑` is in the language

*(2026-12-07; spec §5.20, "Why `⇑` at all"; `v12-modal-extensions.md` §12.41 continued, §12.46.)*

* `⇑` has no frame condition (sound in K), so it is no axiom's operator: it is how one world refers to
  its predecessor, and B, 4, 5 use it (table above).
* *Needed for B, as `◇⁰` is for T.*  T's open instance `P ⊢ ◇P` needs a possible object whose value is
  here (`◇⁰`).  B's open instance `□∀m:□A.(□P(m.box) → ⇑P(m.back))` needs a way to say "here" from
  the child: `m` is bound at the child, the consequent is about the parent, and from the child `□`/`◇`
  reach the parent only generically.  Propositionally `□(□p → ⇑p) ↔ (◇□p → p)`; the open object blocks
  the elimination.
* *Craig:* weak B (and weak KB5, KDB5, S5) lacks Craig without `⇑` (separating example, paper).
  Strong surjective forms dissolve it.  *Completeness* does not need `⇑`.
* Eliminable without B (K, D, T, 4; K45, KD45).

## 3. B's domains, three cases

*(2026-11-10; memory note `project_qml_b_domains_split.md`.)*  Weak B: frame only; strong surjective B for
necessary objects: they cover (`□`-BF); for possible objects (`BStrongW`): they cover (`◇`-BF).

## 4. Why the laws are stated at the successor, though propositional ones sit at the parent

*(2026-12-08; spec §5.20, "D's map, and a proposal".)*  The user's intuition: propositions compose in a
unique way (a returning possibility can only land on the value 1), objects do not.

* Every law relating two worlds has a parent form that is `□` of its child form with `⇑` pulled out:
  B `p → □◇p` is `□(⇑p → ◇p)`; 4 `□p → □□p` is `□(⇑□p → □p)`; 5 `◇p → □◇p` is `□(⇑◇p → ◇p)`.  The
  pull-out is `□(⇑p → φ) ↔ (p → □φ)`, valid because `p`'s truth value at the parent is one bit, constant
  across successors, and needs no binding.
* For objects the same step would move a **binder** out of `□`, which needs the object chosen at the
  parent independently of the child.  Transport maps produce objects that depend on the child (`m.back`
  on `m`, bound at `c`), so the law stays inside `□`, at the child: the open B instance
  `□∀m:□A.(□P(m.box) → ⇑P(m.back))` is exactly a law where the pull-out fails.
* Only the successor names both ends of the arrow: from `c` they are "here" and `⇑` (the walk gives a
  unique predecessor); from `p`, `c` is one successor among many.
* So the parent form is the special case of subsingleton contents: a true proposition has one inhabitant,
  so where a returning possibility lands carries no data.  It is the same fact as `⇑`'s propositional
  eliminability.  D is the one law that is not `□` of a child law (it is existential), so it alone is
  stated at the parent.

## 5. Possible contents are not ghostly objects

*(Decided 2026-12-08, user; spec §5.20, "Decided: the source reading".)*  An object of type `?A` at a world
is the **impression left by a possible object** held at a source (a world with an arrow into this one):
`y.dia` for `y : ◇A`.  It is not a free-logic "maybe-nonexistent" object: it always has a concrete kind of
existence, because the possible object really is somewhere, at some possible world.
* There are two consistent readings of `?A`: "might be present" (which would demand a map `A → ?A` in K,
  rejected with D's analysis, §1) and "may be the image of a possible object held at a source".  The second
  matches every serious use of witnesses, and it is the one taken: there are no free witnesses.
* Consequence: at a walk's start in K, D, 4 there are no witnesses at all (no arrow comes in); under T the
  loop, and under B the converse from a child, supply sources.

## 6. Paper notation for terms: routes, with nameless bound worlds

*(Decided 2026-12-09, user; layout in `docs/tree-nd-layout.tex`.)*

* *A term lists the heads of its route.*  A term reached from `x` by modal steps is written
  `x_{l₁,…,l_k}`, where `l₁,…,l_k` are the worlds the steps arrive at, in order.  The start is not written:
  it is the node where `x` is declared.  So the number of indices is the number of modal type formers
  stripped: from `x : □□A`, `x_{l} : □A` and `x_{l,l'} : A`.  This is the Lean address exactly:
  `VarSymb` is a root plus steps, and a `box l`/`dia l` step names only its target position.
* *Free indices* are nodes of the displayed tree, numbered in the picture.  They name nodes of the diagram,
  not worlds.  In a theorem statement, the only free node is the root, which is the point of evaluation.
* *Bound indices* (de Bruijn) refer to worlds introduced by `□` bodies inside the formula (`◇ = ¬□¬`
  included).  The index counts the `□`s that lie strictly between the reference and the `□` that introduced
  the world, along the formula's syntax tree.  `⇑` is not counted: it moves the focus but introduces no
  world.  They are not names either: they only record which enclosing `□` a step lands in.  Formulas
  that differ only in the choice of bound names are literally the same formula.
* *Typography (user, 2026-12-09).*  A bound index is a **boxed numeral**, a numeral in a small square
  (LaTeX `\boxed{0}`, tight `\fboxsep`; written `▢0` in these notes).  The box ties the index to the `□`
  binder it counts back to.  The `□` itself stays plain, as `λ` does under de Bruijn indices.  Free indices
  are plain numerals, matching the numbered node circles of the picture.  `□ₖ` (subscripted box) was not
  used because it is reserved for "`□` at walk node `k`".
* *Rules.*  These are the locally nameless pattern, as for `∀`:
  * □E along `f → l` *opens* the body: the indices pointing at the outermost `□` become the free node `l`.
  * □I *closes* the premise at the eigen-node `c`: `c` becomes the index counting back to the new `□`.
* *Examples.*
  * K: `□P(x_{▢0})` with `x : □A` at 0.  □E to node 1 gives `P(x_{1})`.
  * T: both routes from `x : □□A` at 0 into one `□` body are `□(P(x_{0,▢0}) ∧ P(x_{▢0,▢0}))`.  The
    first takes the loop at 0, the second the loop at the successor.
  * B: `□⇑P(x_{▢0,0})`, with `x : □□Var` at the root 0.  The first step goes along the edge into the
    body's world `c`, giving `x_{▢0} : □Var` there.  The second goes back along the converse `c → 0`,
    giving `x_{▢0,0} : Var` at 0.  The atom must be at the focus, so `⇑` is needed to bring the focus
    back to 0 before `P` applies.
    * Reading: for every successor, carry `x`'s value there back to the root; `P` holds of the result.
      This is B's transport map (§1): `x_{▢0}` is `m : □A` at the child, and `x_{▢0,0}` is
      `m.back : ⇑A`.
    * Free and bound indices can alternate.
  * 5 with `⇑`: `□(Q ∧ ⇑□R(x_{▢1,▢0}))`.  The first step lands in the outer body's world, the second
    side-steps to the inner body's world.  Both `□`s enclose `R`, so the indices stay correct whatever
    `⇑` did in between.
* *Why it is uniform.*  Every world that a route passes through is either a tree node or the world of an
  enclosing `□`.  A subformula's context adds one world per enclosing `□` and nothing else.  So every route
  can be written in this notation in every system, with no per-axiom labels.
  * *Rejected alternatives:* relative step labels (loop/child/parent/sibling) and boxed pruned regions in
    the picture.  Neither is uniform.
  * *Superseded:* bound world names (`□^c φ`), which put world names in the syntax.
* *Open:* whether to elide routes where they are unique (always in K and D; for T, ambiguous iff
  `0 < d < k`).  The walk (orange arcs) does not fix a term's route, so elision would rest on uniqueness,
  not on the picture.

## 7. The decomposition story: K's composite formers, taken apart by the cube

*(User's framing, 2026-12-10; spec §5.20, "The ν route".  Paper; the ν parts are unbuilt.)*

* *K's two composites.*
  * `◇_x φ` is "open a new world", then "open the witness there" (`◇⁰_x`).  This decomposition is already made
    (V13's formers).
  * `□φ` is "open a fresh world" (ν), then "move there" (`goto`): `□φ = ν. goto ▢0 φ`.
  * In full: `◇_x φ = ν̄. goto ▢0 ◇⁰_x φ`, with `ν̄ = ¬ν¬`.  There are three kinds of piece: ν binds a successor
    (the world part), `goto` moves (the travel part), and `◇⁰` opens a witness here (the object part).
* *In K the pieces always occur together*, so the composites suffice: the original system worked perfectly for K.
  The cube's axioms are where the pieces come apart:

| axiom | piece used alone | why |
|---|---|---|
| T | `◇⁰` without a new world | a possible object's content *here*, along the loop (T's open instance `P ⊢ ◇P`) |
| B, 5 | `goto` without ν | moves to worlds that are not fresh but stay accessible (B's converse, 5's Euclidean step) |
| 4 | `goto` along the composite | the move that skips a world (weak 4, as `□E` already does) |
| D | ν's range | `◇⊤`: there is a successor (below) |
| strong surjective 4, weak K5/KD5 | ν without `goto` | binding here after the child world is chosen (⚠ paper, unchecked) |

* *D is the axiom about ν itself.*  `◇⊤ = ¬ν. goto ▢0 ⊥ ≡ ¬ν⊥`.  In general D is `νφ → φ` for φ not mentioning
  `▢0`: a vacuous ν can be dropped, as `∀x φ → φ` holds for non-empty domains.  The rule `D_open` (open a branch,
  conclude what does not mention it) is ν-elimination at a fresh world.  The other axioms add arrow operations
  (§1), and D only says ν's range is never empty.  That is why it is propositional, has no map, and is stated at
  the parent.
* *With §1.*  Axioms are arrow operations.  The decomposition is the language side: an arrow operation is usable
  only if formulas can take the composite apart and use the right piece.  `goto` follows the new arrows, `◇⁰`
  reads a witness along them, and ν handles the order of quantifiers they create.
* *Types* (end state, user 2026-12-10): `□A = ν. @▢0 A` decomposes; `◇A` stays primitive.

| formula former | type former |
|---|---|
| ν (bind a successor, focus stays) | ν (a primitive carrier of families, generalising `□A`'s: not all families) |
| `goto t` (move along an arrow) | `@t A`, objects at `t`; a type at the focus when the focus has an arrow to `t` |
| `◇⁰_{x.dia t}` (open a content at a held world) | `◇A`, possible objects (primitive) |
| derived: `□`, `◇`, `◇_x = ν̄. goto_x ▢0`, `goto_x t = ◇⁰_{x.dia t} goto t` | derived: `□A` |

  * *No type of possible contents.*  A content exists only as the address `x.dia t`: a possible object `x` held
    at `s`, read at `t` along an arrow `s → t`, so it is sourced by construction (§5).  It becomes a value (an
    `A`-object) only once its presence is asserted (`◇⁰`).  So there is no type of maybe-present objects: no
    binders over one, no sourcing rule, **no free logic**.  An absent content is not an object.
  * *Why `◇A` does not decompose.*  A possible object is a family of *presences*, not of objects.  Presence
    belongs to formulas (`◇⁰`), not to types.  So `□A` decomposes and `◇A` does not, and the pairing `◇⁰ ↔ ◇A` is
    the original `◇_x ↔ ◇A`.
  * *`◇⁰`'s typing:* `x : ◇A` at its own node `s`, and `Arrow s t` (as `Tree.Wit` types `x.dia t`).  The focus is
    not involved, since nothing moves; on the ν route `t` must be forward-reachable from the focus, the gate of
    binders at held worlds.
    * Today's `◇⁰` is the case `t = focus`.
    * T's witness here: `s = t = focus`, along the loop.
    * B's content at the parent: `s` the child, `t` the parent, along the converse.
  * *A return to the original K design* (user): possible objects with `◇_x` as the operator, and no witness types.
    The decomposition (ν, `goto`, `◇⁰`) is what the cube adds.
  * *Rejected on the way (2026-12-10):* `?_s A` as a primitive type.
    * Binders over it need a sourcing rule (`dia` onto `?A`), or else the reading becomes free logic.
    * Defining its binders through the source works, but it is not a binder's standard rules.
    * Without binders it loses compositionality.
* *Notation.*  `□`, `◇` and `◇_x` stay as derived notation and are written wherever ν is followed straight away
  by the move, so formulas read as modal formulas.  ν appears only where it does work of its own.  Not `□⁰`: that
  is `◇⁰`'s dual (`boxOpt`), and `⁰` means "at distance zero", which ν is not.

## 8. Nodes are parameters, not names

*(User, 2026-12-10; the general form of §6's argument.)*  Formulas, terms and types mention worlds in two ways,
and neither is a world name.
* *Bound indices* (boxed numerals) name nothing.  They record which ν or `□` binds them, and formulas or types
  that differ only in the choice of bound names are the same.
* *Free indices* are nodes of the accompanying graph: derivation bookkeeping, like line numbers or the picture's
  vertices.  Worlds enter only through the map from the graph into a model (the environment `η`, nodes to
  worlds).  Under it, a formula at `t` is read at `η t`, and `@t A` denotes the `A`-objects at `η t`.
* *Nodes are parameters, not constants.*  Free nodes behave like eigenvariables: they occur only on derivation
  lines, are discharged by νI/□I, and a theorem's statement contains only the root, its point of evaluation.  A
  free variable in a first-order derivation is not the name of an object; a free node is not the name of a world.
* *Implementation.*  The Lean's concrete positions (`Pos`) are a representation choice, like locally nameless
  syntax, and add no names to the logic.

## 9. Relation to hybrid logic

*(2026-12-10.  Literature cited from memory: to verify before relying on it.)*

| ours | hybrid logic |
|---|---|
| `goto t φ` | `@_t φ`, the satisfaction operator |
| bound worlds (`▢j`) | state variables bound by `↓` |
| `νφ` | roughly `↓p. □↓v. @_p φ` |
| `@t A`, `ν.B` | "A at w" types and world quantification in hybrid type theories (ML5) |
| tree ND, formulas located at nodes | labelled ND (Simpson), Braüner's hybrid ND (every formula `@`-prefixed) |

* *Ours is deliberately weaker*, by the project's principles:
  1. **No nominals.**  Worlds are never formulas: no "here is `v`", no world equality.  Hybrid logic defines
     irreflexivity (`↓x.□¬x`); we cannot.  Frame definability stays modal, so the cube's axioms keep their
     meaning.  Nodes are parameters, not constants (§8).
  2. **`goto` only along arrows**: no moves the frame does not give.  Hybrid `@` jumps anywhere.
  3. **ν binds only successors**: no general `↓`, no quantification over arbitrary worlds.
  4. **Modal types and transport maps.**  Necessary and possible objects, `cover` and the strong forms have no
     hybrid counterpart.
* *Precedent* (lowers the risk; follow proven paths):
  * Areces, Blackburn and Marx, "Repairing the interpolation theorem in quantified modal logic" (APAL 2003):
    `@` and `↓` restore Craig, possibly for every class of frames definable by pure hybrid formulas.
  * Braüner, *Hybrid Logic and its Proof Theory* (2011): normalisation for `@`/`↓` natural deduction.  Its rules
    are the template for ν's and `goto`'s.
* *Positioning.*  Craig for a weaker language does not follow from Craig for a stronger one, since a stronger
  language's interpolants may use nominals or unrestricted jumps.  The claim is that the weakest such extension
  suffices: no world names, moves only along the frame's arrows, decomposing operators K already has (§7), with
  modal types and the strong forms.
* *Strong surjective 4.*  Our language shows the frame's restrictions as missing moves.  Strong surjective 4
  is where a missing move
  costs (spec §5.20).  Hybrid logic covers it by ignoring the frame; if the ν route covers it, that will
  be because ν binds without moving.

## 10. Injectivity of the same maps (option of 2026-12-10, built in V14)

*(2026-12-10, recorded as an option; built 2026-12-15 as the `inj` table, `docs/v14-plan.md` §7.2j.
Literature cited from memory: to verify.  How the flags depend on one another: §11.  Uniform injectivity collapses
at `◇𝟙`, at products and at relational types; the alternative, laws up to restriction: §15.)*

The strong laws had been surjectivity of the maps of plan §2.4 (strong surjective X).  Injectivity of the same
maps (strong injective X) is the other natural refinement.

* **What it says.**
  * *Value map at an edge* (`□A` at `s` to `A` at a successor): necessary objects that meet at one successor
    meet at all, `◇(x_{▢0} ≡ y_{▢0}) → □(x_{▢0} ≡ y_{▢0})` for `x, y : □A`; equivalently necessity of
    distinctness for necessary objects.  Its failure is contingent identity (Gibbard's statue and lump).  The
    joint form (over all successors) is already in: it is extensionality, `ev` injective.
  * *Content map*: possible objects with the same content at one world are the same; possibilia as individuals
    rather than intensions.
  * *Loop map* (T): necessary objects agreeing here agree everywhere.
  * *Lift maps*: mostly inherited.  The value map `w → u` is the lift `w → v` then the value map `v → u`;
    injectivity passes backwards along this factorisation, surjectivity forwards.  So the injectivity table
    has fewer independent entries.
  * *Bijective* at loops and edges: necessary objects match local ones, Kripke's constant domains with
    trans-world individuals; the value maps become counterpart functions.
* **The propositional case.**
  * Propositional modal logic has no types, so every refinement (arbitrary, onto, injective, bijective) has the
    same propositional fragment, the weak axiom.  The quantified generalisation leaves the map open: four
    options.  This matches counterpart and functor semantics (Lewis; Ghilardi's presheaf models,
    Braüner–Ghilardi in the *Handbook of Modal Logic*), where transition maps are arbitrary; there surjectivity
    corresponds to the Barcan formula and injectivity to necessity of distinctness (to verify).
  * Read with propositions as types and proof irrelevance, injectivity is free, and so is the content map's
    surjectivity in a full model, but the value map's surjectivity is `◇p → □p`: one more reason formulas are
    not types.
* **Cost.**  No new formers; expressible with base `≡` and the derived `□`.  The canonical model should get it
  as directly as onto.  It is an `≡` principle crossing worlds, so it must pass the cut-elimination test before
  adoption.  Natural form: a second table `inj : Map → Kind → Bool` beside `onto`.  Out of the prototype.

## 11. How the flags depend on one another (V14, 2026-12-15)

*(Paper map, `docs/v14-plan.md` §7.2l.  Checked in Lean, `QML_v14_FlagMap` and `QML_v14_StrongD`:
points 2 and 3, point 4 with its caveat as a hypothesis, and point 5 but for its strictness claim;
the rest not yet.)*

**The flags.**
* The weak axioms: T, D, B, 4, 5.
* The strong laws, one per axiom and half, each needing its axiom on (plan §7.2m, the §1 table):
  * `onto box k` and `onto dia k`: axiom `k`'s map is onto, for necessary and possible objects (strong
    surjective X, §0);
  * `inj box k` and `inj dia k`: axiom `k`'s map loses nothing (strong injective X).

  For K, T and B the map is the value or content at the pair's second world.  For 4 and 5 it is the lift
  of a `□A`/`◇A` object to the second world.
* D's rows (`k = ser`, plan §8 item 3; built 2026-12-17): K's rows at *some* successor, the one that
  `¬ν¬` provides (`¬ν_s ¬φ`, `φ` read at `ν`'s new branch).  Each row chooses its own successor, so there
  is no joint (bijective) D law.  V13's strong D (`DStrongW`) is retired; it is strong surjective D for
  possible objects at `𝟙`, `onto dia ser` (point 5).

**How to read an entry.**  "X gives Y" means that every model meeting the conditions of the flags in X
also meets Y's condition.  V14 is complete for every combination of flags, so Y's axioms are then theorems
of X, and switching Y's flag on changes nothing.  The flags are not independent: even propositionally,
T gives D.

**1. The weak axioms.**
* T gives D.  B and 4 give 5; B and 5 give 4; T and 5 give B and 4.
* D and B with 4 or 5 give T (paper, 2026-12-26).  D gives `s` a successor `t`, and B the arrow back,
  `t → s`.  With 4, `s → t → s` gives `s → s`.  With 5, the arrow `t → s` taken twice gives `s → s`.
  So KDB4, KDB5 and S5 have the same theorems at the weak level.  The strong laws still follow
  their axiom (next point), so T's rows (`loop`) need T switched on, which costs nothing.
* *Strong laws follow their axiom, not the frame.*  With T and 5 on and 4 off, the frame is transitive, but
  strong surjective and strong injective 4 are not available: they strengthen axiom 4, so one switches 4 on, which costs nothing at the weak
  level.  This is a choice (plan §7.2m).  Lifts need a flag in any case: "every successor of `t` is one of
  `s`'s" is not stable as a tree grows unless a flagged rule supplies the arrows.

**2. K's rows contain T's and B's** (strong surjective K gives strong surjective T and B, and the same
for strong injective).  A value pair of T or B is an arrow, so `onto box edge` gives `onto box
loop` (with T) and `onto box conv` (with B), and the same for `dia` and for `inj`.  Under B, every arrow is
a value pair of B, so the B rows and the K rows say the same.  *Checked in Lean (2026-12-17,
`QML_v14_FlagMap`): the T and B row instances are K's row instances outright, since the rows use the pair
only through its arrow.*

**3. Injectivity passes backwards: strong injective K and D give strong injective 4 and 5 for necessary
objects.**  The value map from `s` to a successor
`u` of `t` is the lift from `s` to `t` followed by the value map from `t` to `u`.
* D and `inj box edge` give `inj box comp` (with 4) and `inj box eucl` (with 5).  Suppose two `□A` objects
  at `s` agree at every successor of `t`.  D supplies one such successor `u`, and `u` is a successor of `s`
  too, so K's row at `(s, u)` makes them equal.
* Without D, a lift pair whose second world is a dead end makes the lift law identify all objects of the
  type at `s`.  This is what the law says (plan §7.2j).
* *Checked in Lean (2026-12-17, `QML_v14_FlagMap`): `Model.ev_liftK_of_edge`; the `liftB` law, premise
  implies `≡`, is a theorem under D and `inj box edge` (`Proof.liftB_of_edge`).*
* *Not for `◇A`.*  `inj dia comp` and `inj dia eucl` are not given by `inj dia edge`.  Two possible
  objects absent from every successor of `t` agree there trivially, and the content map says nothing about
  them.  These rows are laws about possible objects that never appear beyond `t`.

**4. Surjectivity passes forwards: strong surjective T and strong surjective 4 or 5 give strong surjective
K.**
* With T and 4: `onto dia loop` (strong surjective T) and `onto dia comp` (strong surjective 4, a lift)
  give `onto dia edge`, i.e. naming (§0).  Take a content `n` at a successor `t` of `s`.  The T row at `t` gives a possible object at
  `t` present there with content `n`.  The lift row gives one at `s` with the same presence and contents
  at `t`'s successors, `t` among them.
* With T and 5: `onto dia loop` and `onto dia eucl` give `onto dia` at every arrow `t → s`.  In such frames
  every arrow is symmetric, so this is again naming.
* The same for necessary objects (`onto box loop` with `onto box comp`, or with `onto box eucl` under 5),
  but only at the types `□A = ν.@▢0 A` that have lifts.  A general `ν.B` holds its values where it is held,
  so its value map is not reached this way.  This is a partial redundancy, not a flag implication.
* *The far end.*  The argument reads the type at both ends, so it needs the type well formed at `t` as
  well as at `s`.  This holds in S4 and S5, where a fresh successor of `t` reaches what a fresh successor
  of `s` reaches: by 4 (`s → t → t'`), or by 5 (`t → s` and `t → t'` give `s → t'`).  Checked in Lean
  (2026-12-24, `Tree.WfTy.dia_far`, `box_far`), so the caveat is no condition.
* *Checked in Lean (2026-12-17, `QML_v14_FlagMap`; the caveat discharged 2026-12-24):* at an arrow `s → t`
  of the tree, strong surjective K for possible objects (naming) is a
  theorem of T and 4 with strong surjective T and strong surjective 4 for possible objects (`onto dia loop`,
  `onto dia comp`; `Proof.ontoDia_of_comp`), and of T and 5 with strong surjective T and strong surjective 5
  for possible objects (`onto dia loop`, `onto dia eucl`) given the converse arrow `t → s`
  (`Proof.ontoDia_of_eucl`); strong surjective K for necessary objects (comprehension) at `□A` likewise
  (`Proof.ontoBox_of_comp`, `ontoBox_of_eucl`).
* *For the write-up.*  In S4 and S5 the cube's strong
  surjective forms already give K's, which lies outside the cube: strong surjective T with strong surjective 4 (or 5) gives strong surjective K for possible objects
  (naming), and for necessary objects at `□A` (comprehension).

**5. Strong surjective D and naming.**  Each value row holds at all types, `𝟙` included, and `◇_o ⊤` is presence at
some successor.  V13's strong D, `∃o : ◇𝟙. ◇_o ⊤`, is D's dia onto row (strong surjective D for possible
objects) read at `𝟙`: checked in Lean
(`Proof.dStrong`, `QML_v14_StrongD`, through completeness).  Every D row follows from the matching
K, T or B row: K's with D, T's (at `(s, s)`), B's with D, read with `ν`'s new branch at the pair's
second world (checked in Lean, `QML_v14_FlagMap`: `Proof.ontoBoxD_of` and the other three).  Onto ◇ at all
types is strictly stronger than strong surjective D at `𝟙` (checked in Lean, `QML_v14_DStrict`: a full
one-world model with no onto law, strong D valid, and no possible object whose content is the base
object `true`; its carriers are cut down by how a value depends on its bound world, so comprehension
fails too, while `ν.(@p base)` keeps its constant families).  So
strong surjective D at `𝟙` also follows from (checked in Lean: `Proof.dStrong_of_edge`, `dStrong_of_loop`, `dStrong_of_conv`):
* D and strong surjective K for possible objects (`onto dia edge`, naming);
* T and `onto dia loop` (strong surjective T for possible objects, at the pair `(s, s)`);
* B, D and `onto dia conv` (with B every arrow is a value pair of B).

The lift rows do not give it: they turn possible objects at a successor into ones here, but need one there
to start from.  Conversely, strong surjective D gives D in any case: its possible object is present somewhere, and
presence needs an arrow.

**6. No dependency expected.**
* Between `inj` and `onto` at one axiom and half: together they make the map a bijection.
* From the strong flags to the weak ones beyond their gating (each needs its axiom).
* `inj dia k` versus the built-in extensionality of possible objects (`pos_inj`): the row is strictly
  stronger, comparing at one world instead of all.

**7. Gluing, pairing and extension (§15; checked in Lean, `QML_v14_FlagMapRestr`, 2026-12-26).**
* Strong injective X for possible objects gives gluing at X's pairs (the two objects are one, a
  common extension of both); K's injectivity gives the lift gluing rows.  Gluing gives coherence
  (one content in common at a world of the pair, the same content wherever both are present).
* As for the other tables, each new table's D row follows from its K, T or B row (with D, T, or
  B and D), and its 4 and 5 rows are K's row under `ν` at the lift pair's new branch.
* Pairing with naming at `A` and at `B` gives naming at `A × B`; extension with naming gives
  comprehension at `□A`, and with strong injective X for necessary objects each possible object
  extends exactly one necessary object.
* **The collapse** (checked in models): pairing with strong injective X for possible objects makes
  compresent possible objects coextensive, since a pair's first projection has the pair's extent and
  the first object's content.  That is why option B puts gluing where injectivity was.

## 12. The Barcan forms (V14, 2026-12-15)

*(Paper, 2026-12-15; checked in Lean 2026-12-17, see the end of this section.  Literature from memory,
to verify.  Flags as in §11.)*

**No textbook Barcan formula.**  Base objects belong to their world: a variable bound at `w` cannot be used
at a successor.  Objects cross worlds only as necessary objects `y : □A` (`ν.@▢0 A`, a value at each
successor) or possible objects `o : ◇A` (a content where present).  Each Barcan form becomes a statement
about one of these kinds, and each lines up with K's map for that kind.

**Converse Barcan forms: theorems of K.**  They say that K's maps exist.
* `□∀x:A φ(x) → ∀y:□A □φ(y's value)`: instantiate the `∀` at each successor with `y`'s value there.
* `∃o:◇A ◇_o φ(o's content) → ◇∃x:A φ(x)`: the content, where present, is an object there.

**Barcan forms proper: strong surjective K.**  They say that K's maps are onto.
* *Necessary objects:* `∀y:□A □φ(y's value) → □∀x:A φ(x)`, and dually `◇∃x:A φ → ∃y:□A ◇φ(y's value)`.
  Both need every object at a successor to be some necessary object's value there: strong surjective K
  for necessary objects (`onto box edge`, comprehension), at the types `□A`.  Conversely, the form with a parameter at the successor gives the
  row back.
* *Possible objects:* the possibilist form `◇∃x:A φ → ∃o:◇A ◇_o φ(o's content)` is strong surjective K
  for possible objects (`onto dia edge`, naming).
* *Constant domains:* K's map for necessary objects a bijection, `onto box edge` with `inj box edge`
  (strong surjective and strong injective K for necessary objects).  This
  is Kripke's trans-world individuals, read as one-to-one counterpart maps.
* *Identity:* necessity of identity is built in (`≡` at `□A` is agreement at every successor); necessity of
  distinctness is `inj box edge` (strong injective K for necessary objects).
* This matches functor and counterpart semantics (Ghilardi): the Barcan formula is surjectivity of the
  transition maps, its converse their totality.  To verify.

**Where it sits.**  Each axiom's strong surjective row is a Barcan formula along that axiom's arrow operation: T's at
the loop, B's along the converse, 4's and 5's for `□A`/`◇A` objects through the lifts.  The Barcan formula
proper is K's row: outside the cube, two optional flags (plan §2.4).  It is reached from the cube in two
ways (§11):
* *Strong surjective B is Barcan under B.*  With B on, every arrow is one of B's value pairs, so B's row and
  K's row say the same.  Strong surjective B for necessary objects gives their Barcan form; for possible objects, the
  possibilist form.  This is §3's split, found again.
* *In S4 and S5, strong surjective T with strong surjective 4 or 5 gives Barcan:* together they give
  the possibilist form at every type, and the necessary-object form at the `□A` types (checked in Lean;
  §11.4's both-ends condition holds automatically, `Tree.WfTy.dia_far`, `box_far`).

So "Barcan separated from the cube" (memory note on the cube and Barcan) holds for the weak cube and for
strong surjective T, 4 and 5 taken alone.  It does not hold for strong surjective B, nor for strong
surjective T combined with strong surjective 4 or 5.

**Checked in Lean (2026-12-17).**  The forms are formulas of the proof library (`QML_v14_Barcan`:
`WFF.cbfBox`, `bfBox`, `cbfDia`, `bfDia`); the theorems not derived syntactically are proved in models
and by completeness (`QML_v14_BarcanSem`).
* Converse forms, theorems of K: `Proof.cbfBox` (syntactic), `Proof.cbfDia`.
* Necessary objects:
  * K with strong surjective K for necessary objects (comprehension): `Proof.bfBox` (syntactic);
  * B with strong surjective B for necessary objects: `Proof.bfBoxB` (syntactic);
  * T and 4 with strong surjective T and strong surjective 4 for necessary objects:
    `Proof.bfBox_of_comp`; T and 5 with strong surjective T and strong surjective 5 for necessary
    objects: `Proof.bfBox_of_eucl`.
* Possible objects (the possibilist form):
  * K with strong surjective K for possible objects (naming): `Proof.bfDia`;
  * B with strong surjective B for possible objects: `Proof.bfDiaB`;
  * T and 4 with strong surjective T and strong surjective 4 for possible objects:
    `Proof.bfDia_of_comp`; T and 5 with strong surjective T and strong surjective 5 for possible
    objects: `Proof.bfDia_of_eucl`.
* In models, each Barcan form holds wherever the matching K map is onto at every successor
  (`Model.sat_bfBox_of`, `Model.sat_bfDia_of`).
* The S4/S5 theorems need no condition on the type (§11.4's caveat is discharged); the S5 ones take
  the arrow back from `□`'s branch to the focus.
* Not done: the converse direction ("the form with a parameter at the successor gives the row back"),
  and the dual forms (`◇∃x:A φ → ∃y:□A ◇φ(y's value)`), which follow propositionally from `bfBox` at
  `¬φ`.

## 13. Invariance under isomorphism, and what to quote (2026-12-21)

*The point.*  In the standard Kripke semantics for QML (domains `D(w) ⊆ U`, cross-world identity
the identity of `U`), models that are isomorphic world by world can disagree: two worlds `w → v`,
`D(w) = D(v) = {a}` against `D(w) = {a}`, `D(v) = {b}`, and `∀x □∃y (x = y)` is true in the first,
false in the second.  So the standard semantics is invariant only under maps that respect the
hidden cross-world identity.  Here every link between worlds is structure (`ev`, `ext`, `cont`);
the clauses never compare carriers of different worlds, and the theorem to prove
(metatheory-todo §9 item 12) is invariance under isomorphisms chosen world by world, subject only
to commuting with those maps.  Framing agreed (user): **state our theorem and compare it with a
quoted standard one**; no formalised standard semantics, no translation (it would be
underspecified: base, necessary or possible objects).

*The restricted morphisms of the standard side* (what the user remembered).  Invariance for modal
predicate logic is stated with **world-object bisimulations**: relations between a world with a
tuple of objects in one model and a world with a tuple in the other, combining bisimulation (the
modal steps) with partial isomorphism (the tuples: atoms *and identities* among the tracked objects
preserved).  The modal step carries the tracked objects to the successor, and there "the same
objects" is the global identity, so the invariance is relative to the cross-world identity: a
world-by-world isomorphism that does not respect it need not be such a bisimulation (the example
above).  Our `ev`/`cont` maps play exactly the role that the global identity plays there, as
structure.  Slogan to quote: "ML : FOL = bisimulation : partial isomorphism".

*Sources.*  Checked = seen in a search result or a page read this session; the rest unverified.
* **K. Fine, "Model theory for modal logic. Part I — the de re/de dicto distinction",
  *J. Philosophical Logic* 7 (1978), 125–156** (doi:10.1007/BF00245931; Part II "The elimination
  of de re modality", *JPL* 7 (1978), 277–306; Part III "Existence and predication", *JPL* 10
  (1981), 293–307).  **The quote for the standard side** (the user's recollection, 2026-12-21):
  de dicto formulas keep their truth values when the individuals are permuted, and up to
  equivalence they are the only ones that do; so permutation invariance is the semantic
  counterpart of being de dicto, and the de re formulas are exactly the ones that see the hidden
  cross-world identity.  Checked only at second hand, in the MIT OCW notes for 24.244 Modal Logic
  (Spring 2015), #10 "Modal Predicate Metalogic", pp. 2–3: two worlds, universal access, constant
  domain `{a₁, a₂}`, one model with `φ = {⟨a₁,w₁⟩, ⟨a₁,w₂⟩}`, the other with `a₁, a₂` swapped at
  `w₂` only (`φ = {⟨a₁,w₁⟩, ⟨a₂,w₂⟩}`).  Each world is the same structure in both, de dicto formulas
  agree (by induction), but `∃x □φ(x)` is true in the first and false in the second; so it is not
  S5+BF-equivalent to any de dicto formula.  "Kit Fine has shown that not only do de dicto formulas
  retain their truth-values through permutations, but they are the only formulas with this
  property (up to equivalence …)."  That example is our point exactly: a world-by-world
  isomorphism that changes the truth of a de re formula.  **Not yet checked in Fine's text:** the
  exact form of his permutations (world by world, as in the example, or some other form), which
  systems and domain conditions the characterisation covers (the notes work with S5 and constant
  domains), and the theorem's number.  The comparison to make: in the standard semantics the
  formulas invariant under world-wise relabelling are (up to equivalence) the de dicto ones; in
  ours every formula is invariant, because what de re formulas depend on (which object at `v` is
  "the same" as one at `w`) is structure (`ev`, `cont`) that an isomorphism must respect.
  Access: Springer (doi above), JSTOR or a library copy; also reviewed in *J. Symbolic Logic*
  50(4) (1985), 1083–1093.  M. Fitting, "De re, de dicto, and binding modalities" (checked as
  existing) is a secondary source with the same reading: de dicto truth is settled world by world,
  with no cross-world identification.
* **J. van Benthem, *Modal Logic for Open Minds*, CSLI Publications, 2010**, p. 124, Theorem 21:
  world-object bisimulation characterises modal predicate logic.  (Checked as cited by
  G. K. Olkhovikov, "Model-theoretic characterization of predicate intuitionistic formulas",
  *J. Logic and Computation* 24(4), 2014, 809–829 (arXiv:1202.1195), which calls it "a rather
  direct combination of bisimulation and partial isomorphism".  The definition itself, in
  particular how the modal step treats the tracked objects, is **not yet checked** in the book.)
* **J. van Benthem and D. Bonnay, "Modal logic and invariance"** (ILLC preprint; journal version
  believed *J. Applied Non-Classical Logics* 2008, unverified): potential isomorphisms, atoms
  preserved and objects commuting.  Possibly the best place for the general invariance framing.
* **H. Sturm and F. Wolter, "First-order expressivity for S5-models: modal vs. two-sorted
  languages", *J. Philosophical Logic* 30 (2001), 571–591** (checked): modal predicate logic over
  S5-models as a fragment of a two-sorted language with world and object sorts; their
  bisimulations are the technical form of "invariance respecting identity".
* **V. Goranko and M. Otto, "Model theory of modal logic"**, *Handbook of Modal Logic*, 2007
  (checked as existing): bisimulation is to modal model theory what partial isomorphism is to
  classical model theory; propositional only.
* *The repairs, where cross-world identity becomes structure* (the family our semantics belongs
  to): D. Lewis, "Counterpart theory and quantified modal logic", *J. Philosophy* 65 (1968);
  S. Ghilardi's functor (presheaf) semantics (1989), and T. Braüner and S. Ghilardi, "First-order
  modal logic", *Handbook of Modal Logic*, 2007; M. Kracht and O. Kutz, counterpart frames (AiML
  2002; they say their semantics is "closely related to the functor-semantics proposed by
  Ghilardi"); S. Ghilardi and M. Marquès, "First-order modal logic via logical categories",
  arXiv:2504.02985 (2025), a representation theorem into counterpart structures.  The SEP
  supplement on Lewis's counterpart semantics notes that Lewis's disjoint domains can be dropped
  without changing the logic if predication is world-relative and objects are linked by the
  counterpart relation: the same moral as ours (identity across worlds does no work beyond the
  linking structure).  All checked as existing; none yet read for an explicit isomorphism-
  invariance statement.
* *Still to find:* Fine's own statement (above: the form of the permutations, the scope, the
  number), read from the paper itself.  Hughes and Cresswell, *A New Introduction to Modal Logic*,
  is the place to look for a textbook statement of the same point.

## 14. Why contexts start as trees (2026-12-22)

*(User, 2026-12-22.)*  Question: why can a starting context not carry an extra edge, e.g. three
places all accessible to one another in K?  A model may well have more arrows than the tree shows.
* *A context is what formulas grow.*  Formulas reach their parts through the bodies of their
  operators: `ν`'s body adds a node, `goto`'s moves the focus, `◇⁰`'s opens a possible content,
  the binders add slots.  Only `ν` adds a node, always a fresh child of a node already there
  (`Ctx.nu`, `View.addChild`), and the edge to it comes with it.  No operation adds an edge between
  nodes already there.
* *The other edges are the frame's.*  Loops (T), back arrows (B), composites (4) and Euclidean
  edges (5) are not added: they are what an arrow is once the flag is on (`Tree.Arrow`), and they
  hold in every model of the class (`Env.Fits.arrow`).  A context with them says no more than the
  bare tree.
* *Arrows are presupposed, never asserted.*  `@t A` and `goto t` are well-formed only along an
  arrow (`WfTy.at`, `Ctx.goto`), and no formula states one.  So an extra edge could only be
  structure that no formula grows and no frame condition forces.  The semantics would take it
  (`Fits` would ask for one more arrow), but the sequent would then carry a hypothesis no formula
  expresses (in K, "three mutually accessible worlds" is not modally definable).
* *Theorems lose nothing*: a theorem's context is the bare root, and no rule needs an extra edge.
* *Admitting edges is a different logic.*  Either an edge formula `p ⇝ q` asserting what `@q`
  presupposes (well-formedness would then depend on hypotheses; with ν's binding, irreflexivity
  becomes definable, cf. §9.1), or bare relational structure as in labelled calculi (Negri).
* *A scoped edge operator* (user, 2026-12-22).  The principled form of an edge former is a modal
  operator `E_{p,q}` on two nodes whose body sees the tree with the edge added (dual pair
  `E⁺`/`E⁻`, like `ν`/`¬ν¬`); well-formedness then stays a matter of the tree alone.  Recorded
  as an interesting avenue, not taken: `E⁺_{p,q}⊤` is the edge formula, so the logic would talk
  directly about accessibility (irreflexivity, cycles), a significantly stronger logic that
  changes even the propositional case (close to `↓`-hybrid logic, cf. §9).

## 15. Strong laws up to restriction (2026-12-25, paper; `docs/v14-plan.md` §7.2u)

*(Found while starting HOML's C5.  Open design question; the user leans to option B.)*

* **The problem.**  Injectivity of the content map, applied at every type, says more than
  identity of individuals.  At `◇𝟙` it makes extents disjoint, and since a term built on a
  possible object keeps its extent, possible objects present together are coextensive.  With
  pairs it says the same of any two individuals that can be paired: a pair lives where both its
  components are, so its projections are *restrictions* of them, and strict injectivity leaves
  no room for restrictions.  At the type of propositions (HOML) it gives back `◇p → □p` and,
  with T, `p → □p`.  Strong S5 with naming and injectivity then has world-bound individuals.
* **The fibre picture.**  For a successor `v` and an object `x` there, take the possible objects
  present at `v` with content `x`.  Naming: there is one.  Strict injectivity: at most one.
  Once possible objects are ordered by restriction the right analogue of "at most one" is
  *directed*: any two have a common extension.  That is **gluing**, `◇(◇⁰_a ◇⁰_b (a° ≡ b°)) →
  ∃c. □_a ◇⁰_c (a° ≡ c°) ∧ □_b ◇⁰_c (b° ≡ c°)`.  It implies *coherence* (possible objects with
  one content in common agree wherever both are present), which is the necessity of identity
  in its varying-domain form; for necessary objects, present everywhere, coherence is the
  existing injectivity.
* **Its surjective partner, pairing**: compresent possible objects make a possible pair, present
  wherever both are.  It is surjectivity of the map read off `◇(p ∧ q) → ◇p ∧ ◇q` onto its
  natural image, the compresent pairs, up to restriction.
* **A third map, restriction** of a necessary object to an extent (strength,
  `□A ∧ ◇B → ◇(A ∧ B)`, at `B = ⊤`).  Its injectivity follows from injectivity for necessary
  objects; its surjectivity, *extension* (every possible object is a necessary one restricted),
  would be a new law, propositionally `◇p → □p`.
* **Three options.**  (A) Strict injectivity at the non-product types only: possible pairs are
  couples, whose components share their extent.  (B) Gluing, pairing and naming: classical
  individuals return as possible objects modulo restriction, and counts modulo them are the
  necessitist's.  (C) The classical picture, where the extent belongs to the individual and a
  pair's projections are the individuals themselves; it gives up "no new extents" and is
  rejected.  Laws at relational types get flags of their own in any case.
* **Framing.**  The propositional laws leave open whether their maps are injective, surjective
  or both (§10); at types the choice also has an ordered version, "up to restriction", which is
  what the classical principles about identity become once pairs are possible objects.
