# V14 plan: moves, ν, and types that mirror the operators

*(Agreed with the user 2026-12-10.  How we got here: `docs/stacked-core-spec.md` §5.20 and §6, "The ν route" and
its checks 1-5; the write-up framing: `docs/writeup-notes.md` §1, §7-9.  V13 stays frozen as the reference, as V12
did for V12m.)*

## 1. Why a new version

* **The goal.** Craig at the bottom for the whole cube, by one method, possibly including strong 4.  On paper, the
  ν route does it (spec §6, checks 1-4):
  * bind every world and object at the root, in the multiformula's order;
  * reach each piece by forward `goto`s along tree edges.
* **What it removes.** The design needs no walk, no forgetting `⇑`, no witness types and no per-axiom formers.  About
  a third of V13 (the Craig machinery built around the walk: `TreeNorm`, Craig A, `UpFree`, `Lower`) and most of
  the walk's bookkeeping become unnecessary.
* **The plan.**
  * (4): a **deciding prototype**, K only, then
  * (3): a **port, module by module**, from V13 into a clean V14 core.

  V13 was quick to build because each layer built on and simplified the one before.  The aim is the same here:
  every system after K is a flag on one core.

## 2. The design

### 2.1 Contexts and moves

* **A context** is a tree and a focus.  There is no walk.  Every node of the tree is a held world.
* **Accessibility** is `Tree.Arrow`: tree edges closed under the conditions in force (T loops, B converses, 4
  composites, 5 Euclidean steps).  It is the only notion of a move.  Contexts are thawed.  Frozen layers occur
  only in a term's own ν, as V13's `boxtm` layer does.
* **Nodes are parameters, not names** (writeup §8).  Free nodes are derivation bookkeeping, discharged by νI.
  Bound nodes are lexical (boxed de Bruijn indices on paper, positions in Lean).  A theorem's statement mentions
  only the root.

### 2.2 Formula formers

| former | reading | typed when | rules |
|---|---|---|---|
| connectives, `∀`/`∃` at the focus, `≡` | as V13 | as V13 | as V13 |
| `νφ`, `ν_m φ` | for every successor of `m` (bound as a fresh child `c`), φ, the focus staying | `m` forward-reachable from the focus (`ν = ν_focus`) | νI: φ at the tree with a fresh child of `m`, `c` in no open assumption.  νE: instantiate `c` at any `l` with `Arrow m l` (`upd id c l`, focus kept) |
| `goto t φ` | φ at `t` | `Arrow focus t` | φ at `t` and `goto t φ` here interchangeable |
| `◇⁰_{x.dia t} φ` | `x`'s content is present at `t`, and φ (with it opened) | `x : ◇A` at its node `s`, `Arrow s t`; `t` forward-reachable from the focus | V13's `optx_intro`/`optx_elim`, with the mark at `t` |

* **Derived notation**, used wherever possible so formulas read as modal formulas:
  * `□φ := ν. goto ▢0 φ`, `◇ := ¬□¬`, `ν̄ := ¬ν¬`;
  * `goto_x t φ := ◇⁰_{x.dia t} goto t φ`, `◇_x φ := ν̄. goto_x ▢0 φ`.
* **Semantics.**  One environment `η` maps nodes to worlds.
  * `goto` sets the focus.
  * `ν_m φ` is `∀ v, R (η m) v → sat (η.push c v) φ`.
  * `◇⁰_{x.dia t} φ` is "`x`'s content at `η t` is present, and φ".

  No former quantifies over worlds except ν.
* **D** is `νφ → φ` for φ not mentioning the bound world: ν's range is never empty.  `D_open` is νE at a fresh
  world.

### 2.3 Types: each primitive operator, and pairing, mirrored

| formula operator | type former | objects |
|---|---|---|
| `∧` | `A × B` | pairs |
| `⊤` | `𝟙` | the unit |
| ν | `ν.B` | a family over successors (a primitive carrier with injective evaluation, not all families) |
| `goto t` | `@t A` | objects of `A` at `t` (formed when `Arrow focus t`) |
| `◇⁰_y` | — | none: presence belongs to formulas; `◇⁰_y` on formulas mirrors `◇A` on types |

(Decided 2026-12-11, `docs/v14-presence-proofs.md` §11, "Option 0": a `◇⁰_y B` type was in the first
prototype only to mirror the operator; it let quantifier domains depend on objects, which broke V13's derived
Leibniz.  No type mentions an object.)

* **Base and parameter types.**
  * `Var`.
  * `◇A`, possible objects: the type of what `◇⁰` opens, as ν takes a world.  It is primitive: a possible
    object is the source of presence, so it cannot be built from the presence type.
* **Derived:** `□A := ν. @▢0 A`.  Binders at held worlds are ordinary binders over `@m A`.
* **No witness types, no free logic.**  A possible content is only the address `x.dia t`; once opened (under
  `◇⁰_{x.dia t}`) it is a value of type `A`.  Nothing absent is an object, and no sourcing rule is needed.
* **Equality** (Leibniz, by type, with no `⇑`):
  * at `ν.B`: `ν. goto ▢0 (x_{▢0} ≡ y_{▢0})`;
  * at `@t A`: `goto t (x ≡ y)`;
  * at `◇A`: the same presence at every successor, and equal contents where present.

### 2.4 Strong laws: surjectivity of maps, in one table

*(Revised 2026-12-15, §7.2m: indexed by axiom and half, gated by the axiom.  The earlier version indexed the
value maps by arrow patterns and kept the compound rows; superseded.)*

* **Kinds = the axioms' arrow operations** (write-up §1): edge (K), loop (T), converse (B), composite (4),
  Euclidean (5).  Each strong law of T, B, 4 or 5 needs that axiom on, as the weak laws do.
* **Halves:** `box` (necessary objects) and `dia` (possible objects).  The map is fixed by the axiom:
  * K, T, B: the value (`box`) or content (`dia`) at the pair's second world, at the axiom's **value pairs**
    (`Tree.ArrowK`: any arrow; the loop, with T; an arrow and its converse, with B);
  * 4, 5: the lift of a `□A`/`◇A` object to the second world, at the axiom's **lift pairs** (`Tree.LiftK`:
    `s → t` with 4; `t → s` with 5).
* **Flags** `ModalSys.onto : Map → Kind → Bool` (onto) and `ModalSys.inj` (injective), `Map` = {box, dia}.
  Each law is an axiom (`LawInst`; the old `cover` rule is gone, §7.2j).  Strong D (existence) stays
  separate, gated by D.
* **Dropped (2026-12-15):** the value maps along composite and Euclidean arrows.  They are compounds (a lift
  followed by a value map), not one axiom's map.

| kind | `□` half onto | `◇` half onto (present contents cover `A`) |
|---|---|---|
| edge (K) | strong K□ (comprehension; optional, outside the cube) | naming (possibilist Barcan; optional, outside the cube) |
| loop (T) | `TStrong` | `TStrongW` |
| converse (B) | `BStrong` | `BStrongW` |
| composite (4) | `FourStrong` | `FourStrongW` |
| Euclidean (5) | `FiveStrong` | `FiveStrongW` |

* **Direction** (writeup §7, spec §5.20).
  * Maps running along the arrow (K's value maps, 4's `keep`) have backward onto forms: the preimage is at the
    source and depends on the target.
  * Maps running against it (B's `back`, 5's `side`) are forward.
  * T stays at one world.

  The ν route absorbs the backward ones (binders at the root).

* **Injectivity of the same maps** (writeup §10): built as the second table `inj`, §7.2j; indexed as `onto`.

## 3. The prototype (step 4)

**Scope:** K only.  Contexts without a walk, the formers of 2.2, the types of 2.3, terms and addresses, `sat`,
moves and substitution (on formulas, terms and types), ND, soundness.  No completeness, sequents or Craig yet.

**What it must test** (the risks, in order):
1. **Types as a family over views.**  `Ty V`, with `Term σ V T`, `T : Ty V`.  Moves and substitution act on
   types: nodes by `ρ`, and addresses inside `◇⁰_y` by `VarSymb.move`.  Mirror `WFF.move`.
2. **Carriers in models.**  The carrier of `ν.B` depends on the worlds of `B`'s free nodes (for example,
   `ν. @▢1 A` is a family of the parent's objects).  So carriers are indexed by a closed type together with a
   world tuple, generalising V13's per-world `Pos`, with injective evaluation.
3. **Rules for the type formers.**
   * `ν.B`: intro by an eigen-node, elim at a move target; the graft at term level.
   * `@t`: intro and elim by `goto`.
   * `◇⁰_y`: intro from presence, elim by opening.
4. **No new extents (D18)** restated: the term-level ν's eigen-node takes over the frozen layer; term-level `goto`
   runs only along arrows and not out of the new world.
5. **That no walk really simplifies things.**  Weakening is tree inclusion only; there is no `reroute` and no
   `Ctx.Inc.past`.

**Stopping test:** is it simpler than the corresponding part of V13?  Compare:
* `Ctx` plus `MoveBase` plus `MoveSubst` plus `Subst*` plus `Sat*`, in size and in the number of special cases;
* whether moves, ν's graft and type substitution go through as uniform map lemmas.

If not, stop and reconsider (in place: spec §6 option (1)).

## 4. The port (step 3), after the prototype

V13 stays frozen as the reference.  New files `QML/QML_v14_*.lean`, namespace `V14`.  `qbuild.py`'s targets move to
V14's top modules.  Each module is copied and adapted, mirroring V13's construction where the design has not
changed (`Tree.Arrow`, addresses, `View.Moves`, `Arrow.map`, the Henkin chain, `Der.map`).

1. **ND and Leibniz** (`Proof`, `Derived`, `Leib*`, `EqH`): new rules; no `reroute`; `≡` by type as in 2.3.
2. **Soundness** (`Soundness`, `Full`).
3. **Sequents and cut** (`Seq*`).  ν's principal case is `□`'s graft with the focus kept; `goto`'s and `◇⁰`'s are
   invertible.
4. **Completeness** (`Henkin*`, `Limit`, `Canon*`).
   * ν's Henkin request: `□`'s, with the formula located at the current context.
   * Binders at held worlds.
   * Carriers for `ν.B` and `◇A`.
5. **The systems as flags:** T, B, 4, 5, D (arrow closure, as now); then the strong forms (the table of 2.4, one
   `cover` rule); then K's optional flags.
6. **Craig by transcription**, directly: tree interpolants (`TreeItp`'s construction, ported) transcribed from the
   root.  No `TreeNorm`, no Craig A.
   * Targets: the whole cube with its strong forms; strong 4 if check 2's crossing holds in general.
   * Strong 4 failing is acceptable (user).

**Size** (guess): 20 000-24 000 lines against V13's 30 200, mostly because Craig shrinks.

## 5. Risks and open points

* **Dependent types** (§3, 1-2) are the largest change, and they are what the prototype decides.
* **ν's graft at term level**, and D18 restated (§3, 3-4).
* **Craig for strong 4**: on paper for the two-children crossing only (spec §6, check 2).  The general case needs
  the transcription's correctness at every shape.
* **Literature to verify** before the write-up relies on it (writeup §9): Areces, Blackburn and Marx (APAL 2003);
  Braüner (2011), whose hybrid ND is the template for ν's and `goto`'s rules.
* **Expressivity**: the language is hybrid-like even in K.  Base theorems are preserved at the level of proofs
  (cut elimination and the subformula property); state and prove this once sequents are ported.
* **Clean-up items absorbed:** "drop free witness roots" (no witness entries exist), "`∀ⁱ` is a stand-in" (binders
  over `@m A`), "the walk" (gone), `TreeNorm`'s role (not needed).  Mark them in `docs/v12-cleanup.md` when V14
  supersedes V13.

## 6. Decisions recorded here

* (4) then (3): prototype, then port, with V13 frozen (user, 2026-12-10).
* End-state types from the start (user, 2026-12-10): the rule is that **the primitive modal operators and pairing
  are reflected in the object types**.  `@t A`, `ν.B`, `×`; `◇A` primitive; `□A` derived; no witness
  types.  (`◇⁰_y B` was dropped 2026-12-11: `◇⁰_y` mirrors `◇A`, §2.3.)
* No forgetting `⇑`, no walk, no witness types (user, 2026-12-10; spec §6, checks 4-5 and the decision entry).
* `□`, `◇`, `◇_x` kept as derived notation and used wherever possible (user, 2026-12-10).
* Strong laws as one table of (map, arrow kind) surjectivities with one `cover` rule (user, 2026-12-10).
* Variables are at base type only, as in V13; compound-typed roots appear in terms η-expanded, through the
  formers (user, 2026-12-10).

## 7. Prototype design notes (2026-12-10, in progress)

### 7.1 Syntax (built: `QML_v14_Symbols`)

* **World references** are locally nameless: `WRef.free p` or `WRef.bnd i`.
  * Types are stored in the tree's layers (a declaration's type), so a `ν` inside a type cannot bind a concrete
    position.  It binds an index, with `shift`, `inst` (open) and `abst` (close).
  * Contexts and formulas keep concrete positions, as V13 does for `□`'s body.
* **Addresses**: a root (always at a free position: variables are declared only at the context's positions),
  then steps:
  * `fst`, `snd`;
  * `app w`: a ν-family at the successor `w`; the object stays where it is held;
  * `at w`: unwrap `@w A`, landing at `w`;
  * `dia w`: a possible object's content, landing at `w`.
  (`opn`, unwrapping `◇⁰_y B`, went with that type, 2026-12-11.)

  Where an address lives is syntactic (`Addr.pos`).  `x.box l` is `x.app l .at l`.
* **Types** are raw (`Ty`): `base`, `unit`, `prod`, `nu`, `at`, `dia` (`opn` dropped 2026-12-11), with `Ty.box A := nu (at ▢0 A)`.
  Well-formedness relative to a tree and a position comes next, as a predicate (V13's `Tree.Ref` style).

### 7.2 Semantics: the model mirrors the syntax (agreed with the user 2026-12-10)

* **Semantic types.**  For the model's worlds `W`:
  `SemTy W ::= base | unit | prod S S | nu (F : W → SemTy W) | at (v : W) S | opn (P : Prop) S | dia (F : W → SemTy W)`.
  * `nu` takes its body as a function of the bound world, so there are no indices.
  * `at` names a world.
  * `opn` carries the presence condition as a proposition (gone with `◇⁰_y B`, 2026-12-11).

  A raw `Ty` is interpreted into `SemTy` by resolving its references: ν's bound index becomes the function's
  argument, `@t` becomes `at (η t)`, and `◇⁰_y` becomes `opn (y is present)`.
* **The model, in the syntax's order:**
  1. **Worlds and accessibility**, with the frame conditions of the flags.
  2. **Carriers**, opaque fields:
     * `D w`, the base type;
     * `Nec w F`, the ν-types, one for each family `F : W → SemTy W`;
     * `Pos w F`, the `◇`-types, one for each content family.
  3. **Domains by recursion**, `Dom w S`:
     * `base` is `D w`; `unit`, `prod` as usual;
     * `nu F` is `Nec w F`;
     * `at v S` is `Dom v S` (no carrier of its own);
     * `opn P S` is "`P`, and a `Dom w S`" (empty when absent);
     * `dia F` is `Pos w F`.
  4. **Evaluation**, in a separate structure, since its types mention `Dom` (as V13 separates `Frame` from
     `Frame.Ops`):
     * ν: `ev : Nec w F → ∀ v, R w v → Dom w (F v)`, injective.  The body is read at `w`, since ν keeps the
       focus; with `F v = at v S` this is V13's necessary objects.
     * `◇`: an extent `ext x ⊆ R(w)` and a content `cont x v h : Dom v S` on it, injective, as before.
* **Consequences.**
  * No circularity, and the model's definition mentions no terms.
  * A carrier depends only on the semantic family, so equivalent types share it.  Substitution then reduces to
    "interpretation commutes with it".
* **Values are typed**: `Obj = Σ w S, Dom w S`, as V13.  Addresses evaluate step by step, partially:
  * `app` evaluates the family at a world;
  * `at` and `opn` re-index without changing the value;
  * `dia` returns the content where present.

  Typing is a theorem (as V13's `Env.Fits.get`).

### 7.2a `◇A` binds its extent world (found while building the model, 2026-12-10)

A stored type is locally nameless, so `◇A`'s content type, formed at a new branch, must not name that branch: it
can (in K through `◇⁰_{z.dia c}`, with T through `@c`), and a later `ν` reuses the position.  So `◇A` binds the
extent world as `ν.B` binds the successor: `A` under one more index, opened where the content is read
(`Ref`/`Wit` at `x.dia u` give `A.inst 0 u`; `WfTy.dia` and `diatm` open it at the new branch).  Semantically
`dia F`, with `cont p v : Dom v (F v)`.  V13's `◇A` is the constant family.

### 7.2b Built (2026-12-10)

* `QML_v14_Terms`: `var` (base only), `func`, `unit`, `pair`, `nutm`, `atm`, `opm`, `diatm`; `Term.boxtm`
  derived (`nutm (atm c t)`, typed `□A` by `Ty.inst_shift`).
* `QML_v14_WFF`: atoms, `=`, connectives, `∀`/`∃` over well-formed types at the focus, `ν_m`, `goto`, `◇⁰`;
  `□`, `◇`, `◇_x`, `□_x` derived.
* `QML_v14_Model`: `SemTy`, `Frame` (opaque `D`/`Nec`/`Pos`), `Dom` by recursion, `Model` (`ev`, `ext`,
  `cont`, injective), environments with bound worlds `ρ`, `Env.semTy`, `Env.get`, `Term.interp`, `Model.Full`
  as a condition, `sat`.
* `QML_v14_SemTyping`: opening commutes with meaning (`Env.semTy_inst`, `Env.get_inst`) and typing of addresses
  (`Env.Fits.get`).  No casts beyond one rewrite of the type per step.
* **Introductions close, eliminations open** (decided while building agreement, 2026-12-10).  `nutm`,
  `diatm`, `WfTy.nu`/`dia` give `ν.(B.abst 0 c)`: a body type already naming the fresh `c` (e.g.
  `@c A`) would otherwise refer to a non-existent world, and `Model.Full` would fail in every model.
  Closing removes `c` by construction; `inst ∘ abst = id` unconditionally.  A gain: `boxtm` now types
  bodies that mention their own successor (`ν.@▢0 ◇⁰_{z.dia ▢0} base`).
* **Support** (`QML_v14_Supp`): which positions and roots a type mentions, with a bound depth.  `Tree.Good`
  gains "roots' types are supported"; `bind`/`addEntry` take the proof.
* `QML_v14_SemAgree`: meaning depends only on what is mentioned; the closing lemma; agreement of term
  values and of `sat` on a tree.
* Moves: `QML_v14_MoveSyn` (moving raw syntax commutes with opening, and with closing when nothing else
  goes where the closed position goes), `QML_v14_SemMove` (moved syntax means the same along the map),
  `QML_v14_Move` (tree and view maps, types moved with entries; a new branch to a new branch),
  `QML_v14_MoveTerm` (`WfTy.move`; `Term.move`, one cast at the closing introductions),
  `QML_v14_MoveWFF` (`Ctx.Moves`, `WFF.move`).  All constructive.
* `QML_v14_SemMoveTerm`: moved terms and formulas mean the same along the map (`Term.interp_move`,
  `sat_move`), via `Env.Along` passing into new branches and binders.
* **Substitution** (`QML_v14_SubstBase`, `QML_v14_SubstFits`, `QML_v14_Subst`), as V13's lazy entries
  with two changes:
  * types are substituted (`Ty.subst θ`, whose only change is `◇⁰_y B ↦ ◇⁰_{θ.wit y} B`; gone with
    that type, §7.2d). Positions
    stay: `Subst.On θ V W` keeps the focus and the next branch number.
  * a term entry's map sends positions to *world references* (`f : Pos → WRef`), so that a step at a bound
    world inside a type (`x.dia ▢0` in `ν.◇⁰_{x.dia ▢0} base`) can be recorded.
  * Commuting with opening and closing (`Ty.subst_inst`, `Ty.subst_abst`) goes through one lemma about acting
    on references (`Ty.wmap`, `SubE.Mapped`): entries that fit the target are *clean* (`SubE.Clean`), so any map
    fixing the target's positions leaves them alone.
  * Entries fit (`SubE.Fits`/`FitsW`): an address there, or a term whose view moves there. `ν`'s *graft*
    (`Tree.Moves.graft`) sends a term's new branch to a position one move away (modal β). Weakening is a
    move with the identity (`Tree.Moves.of_le`).
  * `Term.subst` rebuilds `◇A`'s objects on the possible object the entry holds (`SubE.held`).  A ∀-intro
    instance is a `ren` entry (`WFF.instFresh`); `WFF.instE` instantiates with any entry that fits,
    `Term.ent` makes a term an entry, and `WFF.inst` instantiates with a term (the quantifier rules).
  * **η-expansion** (`QML_v14_Eta`, 2026-12-11, as V13's `Eta`): `Term.eta` makes every address
    visible at the focus, of a type well formed there, a term through the introductions (`ν` at the
    term's own frozen branch, closed again by `Ty.abst_inst`; `◇A` as `diatm` on the address
    itself).  Variables stay at base type; an address of compound type enters a rule as its
    η-expansion.  Constructive (propext, Quot.sound).
  * The syntax side is constructive (checked with `#print axioms`: propext and Quot.sound only).
* *(Superseded 2026-12-14, §7.2g: families are over all worlds.)*  **Families are over the
  successors** (decided while preparing the semantic substitution lemma,
  2026-12-10; first as `unit` padding, then, with the user, as dependent families).  `Env.semTy`
  takes the world where the type is formed; `SemTy W R` has `nu w F` and `dia w F` with
  `F : (v : W) → R w v → SemTy W R`, so a family has no value at a non-successor at all (as
  V13's `Nec` read its body only along arrows).  Reason: substitution can change a family at a
  non-successor.  For example, take `ν.◇⁰_{(v.app ▢0).dia l} base` with `v : ν.◇A` and substitute
  `nutm (diatm z u)` for `v`.  Before, the content is absent at a non-successor `v'` (the `.app` step
  fails); after, the type reads `◇⁰_{z'.dia l}`, which can be present.  So the two `Nec` types would
  differ.  The syntax forms `ν`'s body only at a new successor branch, so the model now does the same.
  `QML_v14_SemFits`: fits through the formers (`agree`, `push`, `set`, `openW`, `pull`), and
  `Term.interp_typed` / `Term.interp_some` (a term's value has its type's meaning; full models).
* **Settled before the semantic substitution lemma** (2026-12-10, agreed with the user).
  `(θ.env η).sem w T = η.sem w (T.subst θ)` needs every `◇⁰_y` in `T` to have `y` a possible content
  of the source (so that `θ.wit y` is right), and that again under each binder of `T`.
  1. *`◇⁰`'s body depends on the presence proof*: `SemTy.opn (P : Prop) (S : P → SemTy W R)`, and
     `Dom w (.opn P S) = (h : P) ×' Dom w (S h)`.  The induction enters the body with `y` present,
     as the syntax forms it with `y` opened.  `SemTy.opn_congr` compares two such types.
  2. *Well-formed types, structurally* (the user: "`◇⁰_y` should only be a type former when it
     makes sense, … parallel the way that formulas work").
     * `Tree.WfTy` is **cofinite** (locally nameless): `ν.B` and `◇A` are well formed when the body
       opened at *every* fresh branch number is (`Tree.FreshB`), and `bd` is gone from `WfTy`.  So
       `Tree.WfTy.mono` (inclusion) is a plain induction in `QML_v14_Ctx`, and trees can carry
       well-formedness.  Keeping `bd` would have made monotonicity a move, imported after `View`.
       Support from a cofinite premise: two fresh numbers (`Ty.Supp.of_inst₂`, `Good.supp_open`).
     * `Tree.Good.wf`: every root's type is well formed at its position.  `View.bind`/`addEntry`,
       `Ctx.bind`/`addEntry` take a `WfTy` proof (support is derived), as `∀`/`∃` already did.
     * `Term.diatm` has a side condition: its content type is well formed at the term's own branch
       *without* the opening (`V.child.tree.WfTy V.c A`).  The opening serves the term, not its
       type, which can mention `x`'s content only under `◇⁰`, as a formula can.
     * `Term.wfTy`: every term's type is well formed at its focus (`QML_v14_Subst`; a closing
       introduction renames its own branch to each fresh one, `View.wfTy_close`).
     * `WfTy.move` moved to `QML_v14_MoveTerm` (`diatm` moves its side condition);
       `Tree.Moves.addFreshB`/`closeB` take any fresh target number.  `WfTy.subst` uses the same
       fresh number on both sides (positions stay).
     * Deferred: instantiating a `ν`-type at a *frozen* successor leaves `WfTy` once B or 5 is on
       (`WfTy.nu` forms at an unfrozen branch).  K-only for now; to settle with the axioms.
       *Settled by the η-expansion step (2026-12-11):* `WfTy.nu`/`dia` now form their bodies at
       every fresh branch, frozen or not (`∀ b, FreshB b → ∀ f, …`).  Under K, T, D and 4 this
       changes nothing (`Arrow.refl` needs only `Has`); under B and 5 it excludes the types whose
       body needs a return arrow from the new branch (`symm`/`eucl` need it thawed), e.g.
       `ν.@▢0 @p A` reaching back to `p` — types no term could inhabit, since a term's own branch
       is frozen.  To revisit with B/5 if a natural type is lost.
* **The semantic substitution lemma** (`QML_v14_SemSubst`, V13 `SatSubst`'s analogue): entries' values
  (`SubE.val`), the induced environment `θ.env η`, modal β in values (`val_fst`/`snd`/`app`/`at`/`opn`/
  `dia`), `Subst.env_get`/`env_get_wit`/`env_present`, **`Subst.env_semTy`** (by induction on `WfTy`:
  under `ν`/`◇` one fresh branch on both sides sent to the successor, `Env.semTy_cons_inst`; under
  `◇⁰_y` the presences agree and the bodies are compared with `y` present), `Subst.env_fits`,
  `Subst.env_push`/`env_set`, `Term.interp_subst` and **`sat_subst`**, for full models.  As V13,
  except that `ν`'s and `◇`'s families are compared pointwise (`Model.nuVal_congr'`/`diaVal_congr'`)
  through `env_semTy`, and `opm` splits on presence (its type depends on the presence proof).
* **ND and soundness** (2026-12-11).  `QML_v14_Proof` (constructive): `Ctx.Inc` (same focus and
  next bound name, larger tree), weakening `WFF.wk` as a move along the identity (no separate
  `Mono`), `Ctx.In`/`Ctx.on` for `use`; the rules of §2.2 for K: V13's connectives, `⊥` global,
  `use`; `∀`-intro/`∃`-elim at a fresh root (`WFF.instFresh`), `∀`-elim/`∃`-intro and `=`-elim at
  a term (`WFF.inst`; first built with entries, switched to terms with the user 2026-12-11, an
  address entering as `Term.eta`);
  `νI` up a new branch of `m`, `νE` along `Ctx.nuE` (the same graft as term-level β,
  `Tree.Moves.graft`); `goto` intro/elim; `◇⁰` intro with the content opened, elim opening it.
  `QML_v14_Soundness`: `Proof.sound` for full models (`sat_wk`, `sat_inst`, `sat_instFresh`,
  `Env.Fits.addEntry`, `Env.along_nuE`).  No D or strong laws yet.

* *(Superseded 2026-12-11 by Option 0, §7.2d: the type is gone.)*  **`◇⁰_y B`'s objects are pairs with
  evidence** (found starting the port, decided with the user
  2026-12-11).  The prototype's `opm` built an object of `◇⁰_y B` from `y` being only a possible
  content; where `y` is absent the term had no value, so `Model.Full` held only in models whose
  possible objects are present at every successor.  V13 never met this: it had no `◇⁰` *type*, and
  its openings sat under `◇` (`optx` is a formula, false when absent; `diatm`'s content is read only
  where present).  Fix, the user's reading: an object of `◇⁰_y B` is a dependent pair, a proof that
  `y` is present and a `B`.  `opm` takes evidence `Tree.Present y`: `y` opened, or an object of
  `◇⁰_y B'` held (an address of that type: the first projection).  η at `◇⁰_y B` is
  `opm y ⟨w held⟩ (η of w.opn)`, so variables stay base-only and η total.  `opn_intro` takes the
  same evidence, which gives "an object of `◇⁰_y B` makes `y` present" with no new rule.  Evidence
  moves (`Tree.Moves.present`) and substitutes (`Subst.Ok.present`, via `SubE.Fits.present`: an
  entry of `◇⁰_y B` is an address of it or a pair carrying evidence); semantically
  `Env.Fits.present`, and `Term.interp_opm`: an `opm` has a value whenever its body does.

### 7.2c The stopping test (§3), 2026-12-11

* **Size.**  The group §3 names (V13 `Ctx`, `MoveBase`, `MoveSubst`, `Move`, `Subst`, `SubstLaws`,
  `Entry`, `Mono`, `Eta`, `Sat`, `SatAgree`, `SatFits`, `SatSubst`, `SatPath`) is 5997 lines; the
  V14 counterpart (`Ctx`, `Supp`, `Move*`, `Subst*`, `Sem*` but `Model`) is 5258.  Through soundness:
  V13 7252 lines in 22 files, V14 7015 in 22.  V14 is K only, while V13 has every axiom, the strong
  laws and `≡` at every type; V14's types are richer (`@t A`, `◇⁰_y B`, `ν.B` over any well-formed
  body) and its semantics dependent.
* **Uniform map lemmas: yes.**  One `Tree.Moves` serves weakening (`of_le`), moves, `ν`'s graft
  (term β *and* `νE`), opening into a tree (`openW_into`) and substitution's fit (`Subst.Ok` via
  moved entries); `Ty.subst` touches only `◇⁰`'s content; `WfTy.move`/`WfTy.subst`/`env_semTy` are
  one cofinite induction each.
* **Special cases gone:** the walk (`past`, `reroute`, `Ctx.Inc.past`, `⇑`, `SatPath`), `Mono` as
  a separate operation, per-node binders (`allAt`/`exAt`).  (η-expansion was first counted here;
  it is back, as `QML_v14_Eta`, 146 lines, since the quantifier rules take terms.)
* **Costs paid instead:** locally nameless bookkeeping (`inst`/`abst`, `Supp`, `of_inst₂`, the
  cofinite `WfTy` and `Good.wf`), one cast at each closing introduction (`Term.interp_cast`), the
  dependent `SemTy` (`opn_congr`, families compared pointwise, `opm` split on presence).
* **Open, carried into the port:** `ν`-instantiation at a frozen successor under B/5 (§7.2b);
  D and the strong laws (the `cover` rule) not yet tried.
* **Assessment (for the user's decision):** passes — smaller for more types, with the map lemmas
  uniform; the remaining risk is B/5's frozen successors.

### 7.2d The port, step 1 (ND and Leibniz), in progress (2026-12-11)

* `QML_v14_MoveLaws`: a move into the same context fixing its positions changes nothing
  (`Term.move_fix`, `WFF.move_fix`, as `HEq`, with congruence lemmas for the formers);
  `WFF.wk_self`.
* `QML_v14_Derived` (V13's, without `reroute`): `Proof.cast`, `addHyps`, `hyp`, `lift`, `weakTo`,
  `thm`, `raa`, `cutAt`.
* `QML_v14_EqH`: `≡` by type as §2.3, reading terms through their introductions (`Term.nuBody`,
  `diaHeld`, `diaBodyTm`).  A frozen layer is included in a thawed one (`Tree.le_add_thaw`), so a
  term's body enters the formula along the identity (`Term.wkTo`), with no `thaw` move.  `◇A`:
  `□((◇⁰_{x.dia ▢0}⊤ ∨ ◇⁰_{x'.dia ▢0}⊤) → ◇⁰_{x.dia ▢0} ◇⁰_{x'.dia ▢0} (u ≡ v))`.
  `Proof.opn_of` (derived: a `◇⁰_y` fact makes `y` present for another `◇⁰_y` formula, via
  `opn_elim` and evidence `Opened`), `Proof.eqH_refl`.  All constructive.
* Next: Leibniz (V13 `LeibRel`, `LeibCong`, `Leibniz`): two related substitutions, facts at
  positions, `addrFact` along address steps; then symmetry and transitivity of `≡`.
* ⭐**Found 2026-12-11: V13's derived Leibniz is incomplete in V14**, since quantifier domains can depend on the
  slot through `◇⁰_y` types and no term transports between them.  Design note:
  `docs/v14-presence-proofs.md` (agreed: presence evidence is a proof, the stronger `Full`; revised: `opm` with
  extra openings, written into formulas as `◇⁰` at atoms by substitution; checked on paper, passes; fallback a
  witness design; §10: identifications in the context, decidable and simpler but likely costing cut elimination;
  §10.3: ⚠ held evidence in `opn_intro` threatens `◇⁰`'s principal cut in the current prototype; fix by closing
  `Opened` under held objects; ⭐§11: **Option 0, drop the type `◇⁰_y B`** (the write-up's table, user: it was only
  for mirroring), checked on paper: V13's Leibniz ports as it stands).  **Decided (user, 2026-12-11):
  Option 0.**
* ⭐**Option 0 built (2026-12-11).**  Removed: `Ty.opn`, `Step.opn`, `Term.opm`, `Tree.Present`,
  `WfTy.opn`, `SemTy.opn`/`opn_congr`, `Frame.Dom`'s and `stepObj`'s `opn` cases, `Ty.subst` and
  everything it needed (`Ty.wmap`, `Ty.subst_inst`/`abst`/`wmap`, `SubE.Mapped`/`Clean`,
  `Addr.wmap`), `SubE.Fits.opn`/`present`, `Subst.Ok.present`, `Env.Fits.present`,
  `Term.interp_opm`, `SubE.val_opn`.  `opn_intro` takes `y` opened again (V13's `optx_intro`), which
  also settles §10.3's cut worry.  `Term.subst` keeps the type (`Term σ V T → Term σ W T`; the casts
  at `nutm`/`diatm` are just `h.c`); `Tree.WfTy.subst` is "stays well formed";
  `Subst.env_semTy` is one line (`Env.semTy_world`: a type's meaning depends only on the worlds).
  Built through `QML_v14_EqH` and `QML_v14_Soundness`, no `sorry`, proof library choice-free.
  Left over: entries' maps `Pos → WRef` (V13: `Pos → Pos`) and `Env.get`'s bound-world argument,
  both there only for addresses inside types (clean-up list).  Next: the Leibniz port.
* **Leibniz port, foundations (2026-12-11, uncommitted).**  `QML_v14_MoveComp`: moving twice is
  moving once (`Term.move_move`, `WFF.move_move`, `HEq` with the target free up to equality, both
  moves renaming roots).  `QML_v14_SubstLaws` (V13's `SubstLaws`, `HEq` style):
  `Term.subst_move_id` (`Subst.IdOn`), composition `Term/WFF.subst_comp` (`SubE.Comp`,
  `Subst.CompOn`, `CompOn.bind`), weakening after substituting `Term/WFF.move_subst_id` (V13's
  `mono_subst`), the binder equation `WFF.subst_instE` (`Subst.On.set`; `Subst.OnC` until 2026-12-25).  No `move_subst` for
  general moves is needed: ν's case moves the already substituted body (nu_elim after weakening,
  then `move_move` + `move_fix`).  Next: entries as terms at every type (`SubE.toTermT`: `ren` by
  `Term.eta`), `Term.move_eta`, `≡` moved, then `LeibRel` (facts at a refocused context in place of
  V13's `Ctx.lone`; ∧/ν/goto eliminations along fst/snd/app/at, `EqFact.dia`); the ∀ case relates
  the slot's `(eta fresh).ent` (from `all_elim`) and `ren fresh` (from `instFresh`) by a "same
  term" `EntRel` case.
* ⭐**Leibniz built (2026-12-11, uncommitted).**  `QML_v14_TermT`: entries as terms at every type
  (`SubE.toTermT`), `Term.move_eta`, `WFF.eqH_move`.  `QML_v14_LeibRel`: the target refocused
  (`Ctx.atP`, in place of V13's `lone`), facts `EqFact` at positions with ∧/goto/ν eliminations
  (`EqFact.fst`/`snd`/`at`/`app`), related entries (`EntRel`: `same` or a `fact` in `E`) and
  substitutions (`SubstRel`), `addrFact` along an address's steps.  `QML_v14_LeibCong`: congruence
  of terms (`Proof.termEq`, `relCong`).  `QML_v14_Leibniz`: `LeibAt` by cases, `Proof.leib`,
  ⭐`Proof.leibniz` (from `t ≡ s` and `φ[t]`, `φ[s]`, every type and context).  The `◇⁰` case
  (`LeibAt.opnDia`): `EqFact.dia` reads `w`'s fact one move away (`ν`-elimination, then the moved
  shape is the content's own, `SubE.toTermT_dia`, `WFF.diaShape_move`); with no reroute the two
  foci are joined through global `⊥` (reductio, `bot_elim` twice), and the `◇⁰` conclusion is
  rebuilt where the image is opened (`Proof.opn_subst_wk`).  No `sorry`; the proof library
  (through `QML_v14_Leibniz`) is choice-free.  `Tree.entry_bind_cases` copies SemFits'
  `Tree.entry_bindF` (clean-up list).  Next: symmetry and transitivity of `≡` via Leibniz, which
  need `≡` substituted (`WFF.subst_eqH`) and η-expansions substituted (`Term.subst_eta`).
* ⭐**Symmetry and transitivity of `≡` built (2026-12-11, uncommitted).**  `QML_v14_EqHLaws`:
  `Term.subst_move_fix` (substituting after a move fixing the tree) and so `Term.subst_wkTo`
  (substituting after weakening is weakening after substituting); `nuBody`/`diaHeld`/`diaBodyTm`
  of substituted terms; ⭐`WFF.subst_eqH`; terms of `ν`/`◇` determined by their bodies
  (`Term.nu_ext`, `Term.dia_ext`); ⭐`Term.subst_eta` (an η-expanded address substituted is its
  entry's term, by type, through LeibRel's `toTermT_pair`/`at`/`app` and Leibniz's
  `toTermT_dia`, each moved along the identity); the slot η-expanded (`Term.slotT`,
  `WFF.inst_eqHL`/`R`); ⭐`Proof.eqH_symm`, `Proof.eqH_trans` (V13's, by Leibniz).  No `sorry`;
  choice-free.  Port step 1 (ND, `≡`, Leibniz, `≡` an equivalence) is done.

### 7.2e The port, step 2 (soundness), 2026-12-11

Soundness itself (`Proof.sound`, for full models) was built with the prototype.  `Model.Full` stays
a condition (§7.3's fallback), so V13's compilation to combinators (`QML_v13_Full`) has no
counterpart; what it gave is proved instead:
* `QML_v14_SemEqH`: ⭐`sat_eqH`, `≡` means identity in a full model (at `ν.B` by `ev_inj`, at `◇A`
  by `pos_inj`; values read through introductions, `Term.interp_nu`/`interp_dia`).
* `QML_v14_Full`: `Model.one` (one world, every possible object present everywhere) and
  ⭐`Model.one_full`, by induction on terms (a body's type at a successor is its family's,
  `Env.sem_push`), so the condition is met; ⭐`Proof.consistent` at the root context
  (`Ctx.root`, one empty layer); ⭐`Term.extent_held` (D18: a `◇A` term's object is present
  just where the object it is built on is).
* Left to step 5 with their axioms: V13's `Cover.sound` (strong laws) and the B/D lifts.

No `sorry`; standard axioms only.  Committed 9c05f93.

### 7.2f The port, step 3 (sequents and cut), done (2026-12-14)

Built, sorry-free, the proof side choice-free (cc14 check over SeqND, MoveSubst, NDSeq, SeqReread):
* `QML_v14_Seq`: tree sequents `Der σ k C Δ Θ` as V13's, without the walk.  A hypothesis is read on
  the tree (`Hyp.on`, `Hyp.Reads`); two read alike when their readings are equal (`Hyp.Same`,
  replacing V13's `Hyp.Equiv`).  Connectives and `goto` act on a hypothesis as it stands; `∀`/`∃`,
  `ν`, `◇⁰`, `repl` on its reading.  `opnR`'s premise is at `Γ.openW y hy`, as ND's `opn_intro`.
* `QML_v14_SeqND`: ⭐`Der.toND` (a derivation gives an ND proof of `⊥`).  `QML_v14_SeqSound`:
  ⭐`Der.sound` (full models) and `Der.consistent`.
* `QML_v14_MoveSubst`: ⭐`Term.move_subst`/`WFF.move_subst` (moving commutes with substitution
  when the entries correspond, `SubE.Moved`; any root names), ⭐`WFF.move_inst`, and the fresh root
  along a map: `Tree.Moves.rename`, `Tree.Moves.addEntry`, `Ctx.freshNames`, `Ctx.Moves.addEntry`,
  ⭐`WFF.move_instFresh`.  `Ctx.newRoot`/`not_hasRoot_newRoot` moved from Soundness to Subst;
  `HypsIn.mono`/`cons` moved to Proof (they were defined twice, in LeibRel/Leibniz and SeqND).
* `QML_v14_SeqMap`: ⭐`Der.mapH`/`Der.map`, derivations carried along maps of trees, no higher.
  Readings go to readings at the image place (`Ctx.place`, `Hyp.Reads.image`, `Hyp.Same.map`);
  `∀R`/`∃L` send the new root to the image's (`Ctx.freshNames`), `νR` the new branch to the
  image's; `νL`'s graft commutes with the map (`WFF.move_square`).

* ⭐**Decision: `∀R`/`∃L` take the η-expanded fresh root** (`WFF.instEta`, Eta: the slot gets
  `(Term.freshEta Γ T hT).ent`, V13's `instFresh`), so that identity is derivable at every type
  (`allR`'s premise must equal `allL`'s at a term, and terms are η-long since variables are
  base-only).  ND keeps `instFresh` (a `ren` entry); the two are interchangeable in ND by Leibniz
  (`Proof.instEta_iff`, Leibniz), which `Der.toND` uses.  `Ctx.freshAddr`/`ty_fresh`/
  `Term.freshEta` moved from Leibniz to Eta.  SeqMap: `Ctx.Moves.freshEta_moved`,
  ⭐`WFF.move_instEta`, `WFF.move_instEta_inst` (the fresh root along a map, as an instance).
* `QML_v14_Size`: `WFF.sz`, kept by moves, substitution, `inst`, `instEta`.
* `QML_v14_SeqId`: ⭐`Der.idSame` (identity at every formula, cut-free, by size) and `Der.axSame`.
  The connectives and `goto` invert a moved formula (`WFF.move_inv_*`, over an equation of the
  target contexts); `∀`/`∃`, `ν`, `◇⁰` read one hypothesis by the other's reading (`Same.reads`,
  `Same.mono`), so no inversion is needed for them.

* `QML_v14_SubstComp` (V13's): `SubE.CompT κ L L'` (`κ` after an entry, reaching into term
  entries that start where they are used: map fixing `L'`, roots kept), `CompT.projTm`/`proj`/
  `toTerm`/`held`/`wIdx`, ⭐`Term/WFF.subst_subst`, `CompT.set`, `CompTOn.bind`,
  ⭐`WFF.subst_inst'` (instantiation commutes with substitution), `Term/WFF.subst_congr`-style
  `Subst.On.congr`, ⭐`WFF.subst_idOn` (a substitution fixing a formula's roots leaves it alone).
* `QML_v14_SeqSubst`: `Subst.Ok.addEntry` (new root to new root), `Subst.On.place`,
  `WFF.subst_congr`, ⭐`WFF.subst_instEta`, `Hyp.Subst` (no route: `∃ h, x'.2 = x.2.subst h`),
  `Hyp.Reads.subst` (a reading goes to the same place of the target), `Same.subst`,
  ⭐`Der.substH`/`Der.subst` (no higher).  `Ctx.entry_addEntry_cases` moved from Soundness to Subst.
* Constructivity: `omega` on a conjunction goal uses `Classical.choice` (on one inequality it does
  not): split such goals (`⟨by omega, by omega⟩`); SeqId had three.  Likewise a recursion over
  `Term σ V .base` with the index fixed falls back to well-founded recursion (Mathlib `simp`
  lemmas, choice): state it at every type with `T = .base` as a hypothesis, so it is structural.
* `QML_v14_SeqRepl`: ⭐`Der.replGen` (replacement at every formula, cut-free), by `replAux` on
  size with V13's virtual target `Δ`.  Simpler than V13: ONE image context `X` for both sides
  (no pasts; a hypothesis moved by `N` reads as moved by `N.toOn` into its place on the tree,
  `Hyp.reads_move`).  Atoms: `replAtom` (abstract the slot at the target, `WFF.subst_subst`,
  then `repl` + `ax`), away from the slot's world `Term.subst_away` (base terms are variables at
  their own world and function symbols).  `◇⁰`: `opnR` opens again, so the premise from the
  induction (at the once-opened tree) is carried into the twice-opened one by `Der.map`; the
  invariant therefore carries `HypsIn` for both sides.

* `QML_v14_NDSeq`: ⭐`Proof.toDer` (every ND rule, with cut) and ⭐`Der.nd_iff`.  ND's
  `instFresh` and the sequents' `instEta` are exchanged by substitution (`Der.etaR`/`etaL`, with
  `Subst.id.set Γ.newRoot (freshEta).ent`, `WFF.instFresh_eta`); a hypothesis is relabelled by
  one that reads alike by cut and `idSame` (`Der.relabelR`).  Mathlib `tauto` uses
  `Classical.choice`: list inclusions are closed by a constructive `subs` macro instead.
* `QML_v14_SeqReread`: `Hyps.Reread` (atoms may be replaced by hypotheses that read alike),
  ⭐`Der.rereadH`, `Der.rereadL`/`rereadR`.
* `QML_v14_SeqCut`: ⭐⭐⭐`Der.cutElim`, ⭐`cutAdm` (by size of the cut formula, then the sum of
  heights, as V13), ⭐`Proof.cutFree` (ND proofs have cut-free derivations).  Rule pairs that
  do not match are excluded by kinds (`WFF.kind`, `Der.lastRK`/`lastLK`); reading-based rules
  unify their principal formulas by `Hyp.Reads.unique`.  `∀`/`∃`: `WFF.instEta_subst`
  (substituting the term for the fresh root).  `ν`'s principal case: `Der.map` along the graft
  `Γ.nuE` (simpler than V13's `□`); `◇⁰`'s: the cut at the twice-opened tree, carried back by
  `Tree.Moves.openW_into`.
* ⭐**Decision: SeqCut is metatheory, classical** (`by_cases` on whether the cut hypothesis is
  principal, as V13): it is outside the cc14 check (which covers everything up to SeqReread);
  `Proof.cutFree` depends on `propext`, `Classical.choice`, `Quot.sound` only.
  *Later (user, 2026-12-14, low priority):* a constructive cut elimination, meaning an algorithm
  that can be extracted (computable, returning `Der` rather than `Nonempty`), not merely one free
  of `Classical.choice`.

Step 3 done (2026-12-14).  Next: step 4, completeness.

### 7.2g The port, step 4 (completeness), done for K (2026-12-14)

Built (uncommitted), sorry-free, classical (metatheory), as V13's with K's witnesses only:
* `QML_v14_Countable`: codes for terms and formulas; a term's type is computed from its parts
  (`ν`'s and `◇`'s bodies closed), so injectivity for terms is stated across types (`HEq`).
* `QML_v14_Limit`: `Grow` (a stage's context used as it is: no walk, so no `lone`), `Holds`,
  `Holds.cut`, `Holds.wk_iff` (the two places on a tree are equal, `Ctx.on_focus`, moved from NDSeq
  to Proof), consistency and completeness of a set.
* `QML_v14_Henkin`, `QML_v14_HenkinChain`: stages, witnesses for `∃` (`exWit`), `◇⁰` (`opnWit`)
  and `¬ν_m` (`nuWit`, by `ν`-introduction), the chain, its limit consistent and complete,
  `henk_ex`/`henk_opn`/`henk_nu`.  The witnesses are stated for the formula as read in a stage
  (an equation with its weakening), so no move of a type is computed.  D and the strong laws join
  the requests in step 5.

⚠ **Found 2026-12-14: V14's K is incomplete for its semantics as it stands.**
* *Counterexample.*  At a context with no declarations, over a signature without function symbols:
  `(ν. goto ▢0 ⊥) → ∃x:ν.base. ⊤`.
  * Valid in every full model: where `ν. goto ▢0 ⊥` holds the world has no successors, so every
    `ν`-family formed there is the empty function and all `ν`-types there share one carrier
    (`Nec w F` depends only on `F`).  `Model.Full` gives `nutm unit` a value, so that carrier is
    inhabited.
  * Not derivable: cut-free, `∃R` needs a term of `ν.base` (none: no base term at the focus) and
    `νL` an arrow from the root (none).
  * The same at `◇`: all `◇`-types at a world without successors share one `Pos` carrier, inhabited
    once any `◇` term exists there (`∃x:◇◇base.⊤` with one held `y : ◇unit`, any signature), and
    nested (`◇ν.base` and `◇ν.unit` when every successor has none).
* *Cause.*  Families are over the successors (§7.2b), so they collapse where there are none.  That
  choice was made because substitution could change a family at a non-successor, through `◇⁰_y B`
  types; Option 0 removed them, and types are no longer substituted at all.
* ⭐**Decided (user, 2026-12-14): option 1, families over all worlds.**  The empty family is an
  object of a `ν`-type only if the model admits it there (Henkin semantics: carriers are the
  admitted families, not all functions); option 2, the empty family always an object, would need a
  new rule (no term can depend on `ν⊥`) and a `◇` counterpart against D18.  **Built:** `SemTy`
  lost its `R` parameter; `ev`/`cont` are unchanged in meaning; `Model.nuVal_congr'`/
  `diaVal_congr'` take families equal at every world.  Everything through `Full`, the sequents and
  the Henkin chain builds.
* *The fix.*  Families over all worlds: `SemTy.nu w F`,
  `SemTy.dia w F` with `F : W → SemTy W R`.  `ev` and `cont` are still read only along arrows and
  on the extent, so nothing else changes in meaning.  Refactor of the semantics files (drop the
  arrow argument of families: Model, SemTyping, SemAgree, SemFits, SemMove, SemMoveTerm,
  SemSubst, Soundness, SemEqH, Full); mechanical.
  * The canonical model then takes **every position as a world** (those outside the limit tree
    isolated, with a loop so that every frame law holds), so that distinct types have distinct
    meanings and each carrier is one type's terms up to `≡`, as in V13.
  * Rejected: tagging `ν`/`◇` with the body's shape (types of one shape still collapse at worlds
    without successors); a rule giving terms at such worlds (a term cannot depend on a formula).

⚠ **Found 2026-12-14 (before the canonical model): the canonical model is not full "by
construction" (§7.3 assumed it).**  `Model.Full` asks every term to have a value in *every* fitting
environment of the model, not just the canonical one.  An arbitrary environment sends a view's
positions to any canonical worlds (two positions may go to one) and its roots to any objects.  The
existence of `nutm`'s and `diatm`'s values (`nuVal`/`diaVal`) then needs one stage term whose
values at all successors are the body's: Henkin's substitution argument.  Every environment's
value of a term is the canonical value of the term *translated* along the environment (positions
moved by its worlds, roots replaced by stage terms for their objects).  In V13 `Full` was a theorem
of every model (operations), so the question never arose.
* What the translation needs:
  * a move that may identify positions.  `Tree.Moves` keeps bound slots' names, so two slots of one
    depth at identified positions clash.  Fix: unique slot depths across a tree (a `Tree.Good`
    field; the calculus already binds at `nextSlot`), or let term moves rename slots;
  * `Term.interp_subst` with fullness replaced by "the entries have values" (it assumes `Full`,
    which is what is being proved);
  * the canonical term-value lemma (stage terms' values are their classes).
* Options: (A, recommended) the translation, as above (standard, large); (B) §7.3's operations
  (set aside in advance, by §7.3's analysis, never tried; world-binding combinators would
  move the translation into a compilation proved once for every model, as V13's `Full`);
  (C) validity in a weaker class (environment-relative fullness; not natural).  **Open: for the user.**
* **Option B checked on paper (2026-12-14): it works, as V13's architecture with world
  parameters.**  `Full` becomes a theorem of every model; the canonical model interprets each
  operation on term classes; nothing translates along an arbitrary environment.
  * *Combinators* `Comb k A B`: `A`, `B` types whose world references are bound only (`▢0..▢k-1`,
    the parameters; no free position, since combinators belong to no tree).  Evaluated at a world
    `w` with parameters `ρ`.  Formers: V13's (`id`, `comp`, `fst`, `snd`, `pair`, `unit`, `func`),
    and for V14's types:
    * `nuMap P` (`P` with one more parameter, `▢0` the successor; evaluated at `w`, since `ν`
      keeps the focus), `nuPair`, and **`nuConst`**: an object of `w` as the `ν`-object with that
      value at every successor (new: V13's body sat at the successor, V14's sits at `w`, so what
      the body takes from `w` enters as a constant);
    * `atMap G` (`G` evaluated at `ρ i`), with coercions between `@p @q A` and `@q A`
      (`Dom` is the same; the types differ);
    * `posMap P` (content at the successor), `strength` (`ν`-family `@▢0 A` with a possible
      object), as V13;
    * **`app i`**: a `ν`-object's value at the parameter world `ρ i`.  Partial: it needs
      `R w (ρ i)`.  Needed because a body may read `n.app c` and step on with `.app t`
      (`n : ν.ν.B`).  So evaluation takes a definedness proof (`Comb.Def w ρ`, by recursion:
      `app i` needs the arrow, `atMap` moves the world, `nuMap` adds the successor, whose
      `app 0` is always defined).
  * *Operations* (`Frame.Ops`) indexed by combinator and parameters: `necMap P ρ :
    Nec w (v ↦ ⟦A⟧(v::ρ, w)) → Nec w (v ↦ ⟦B⟧(v::ρ, w))`, with laws as V13's
    (`ev (necMap P ρ n) v = eval P (v::ρ) w (ev n v)`, …).  Uniform in the successor by
    construction, so §7.3's worry (operations indexed by arbitrary families) does not arise.
  * *Compilation* (V13's `QML_v13_Full`): a term at `V` compiles to a support (addresses of `V`,
    each typed `@p A` at its position `p`, plainly at the focus), the positions it mentions as
    parameters, and a combinator; `interp η t = eval G (η.world ∘ params) (supp.val η)`.  Merged
    positions are just equal parameters: no slot clash, no substitution.
  * *Body exit* (V13's `View.Body.exit`): in K, a `nutm` body's support splits into addresses not
    mentioning the new branch `c` (constants, via `nuConst`) and `(address at the focus).app c`
    followed by steps (fst, snd, `.at c`, `.app t`: a step combinator).  `.dia` steps cannot
    follow (the child opens nothing).  A `diatm` body at `c` sees the opened content and
    `n.app c .at c` (V13's `strength` shape).  4 and 5 add V13's keep routes (`necDup`,
    `necSide`, …): step 5.
  * *Canonical model*: each operation is a syntactic operation on terms (`nuMap P` on `nutm b` is
    `nutm` of `P`, its parameters instantiated at positions and `▢0` at `c`, applied to `b`;
    `app i` on `nutm b` grafts `b` to `ρ i`; `nuConst a` is `nutm` of `a` weakened); laws from the
    term-value lemma; well defined on `≡`-classes by Leibniz.  Still needs `semTy` injective (the
    isolated worlds).
  * *Size*, V13's counterparts: `Full` 790 lines, `CanonOps` 503.  V14's B: about 1.5 times
    that (parameters, `app`'s definedness, `@`'s coercions, `nuConst`), so roughly 1500-2200.
    Option A: roughly 1000-1500, but it edits the substitution files and `Tree.Good`.  Same order.
  * *Risks*: `Comb.Def` threading through evaluation and the laws (dependent types); realising
    combinators on terms needs their typing at a stage (the arrows `Def` asks for are `Acc`
    arrows, so a late enough stage has them).
* Also found: the extra worlds for injectivity.  Non-limit positions with trivial carriers break
  under T (a loop needs real carriers).  Better: the chain adds infinitely many *isolated*
  positions (parent absent, so no arrows), which are then ordinary canonical worlds.  Needs one
  lemma: adding an unreachable layer keeps consistency (move proofs back along a map sending it to
  any position).
* ⭐**Decided (user, 2026-12-14): option B.  Built so far (2026-12-14): `Closed → Full` for K.**
  The design was refined while building; it is simpler than the paper version above.
  * *No `Ops` structure, no change to `Model`*: one term-free condition, **`Model.Closed`**
    (`QML_v14_Comb`): every typed combinator (`Comb.Has P A B`) respecting arrows of the model
    (`Comb.Ok P Arr x`, every `Arr a b` an arrow `R (ws a) (ws b)`) has a value of type `B` on
    every object of type `A`, at the world of `x`.  Soundness (for `Full`) and completeness (for
    closed models) then hold for closed models.
  * *References resolved by a map `ws : WRef → W`* (`SemTy.ofTy ws`), not parameters; `Env.semTy`
    is the case `ws = η.wsem ρ` (`Env.semTy_ofTy`).
  * *Combinators untyped*, typed by the predicate `Comb.Has` (no casts).  *One binder each*, with a
    **named** position, so a body's combinator is used as it is (no combinator abstraction):
    `nuLam c B g` (the `ν`-object whose value at a successor `v` is `g`'s with `c` sent to `v`,
    held where it is) and `diaLam x c B g` (the possible object on a given one, content `g`'s on
    the content and the environment read as `@x`).  `nuMap`, `nuPair`, `nuConst`, `strength`,
    `posMap` are instances; `app u`; `@` is transparent (`Dom w (@v S) = Dom v S`), so supports
    carry every address as `@p A` and the `at` formers (`atOut`, `atIn`, `atRe`, `atJoin`,
    `atMap`, `atPair`, `atUnit`) move objects between worlds without reading them.
  * *Partiality*: `Comb.Ok` is syntactic (an arrow context, extended by the binders), not
    "defined at every successor": at a world without successors that holds vacuously, yet the
    canonical model must still give the value as a term.
  * **Built** (`QML_v14_Compile`, sorry-free): supports (`Supp`, values carried to the focus), the
    body exit for `nutm` and `diatm` (`View.Body.exit`/`supp`: an address of a body is one of the
    tree's, or a `ν`-object of the focus applied at the new branch and steps on, or the opened
    content), `Term.compiles`, and ⭐**`Model.Closed.full`** for K (`ModalSys.NoTreeAx`: T, 4,
    B, 5 off; D is fine).  The other axioms add tree arrows the body could read along; their keep
    combinators belong to step 5.
  * *Next*: the canonical model (isolated worlds in the chain; frame; carriers = terms up to
    `≡`; values; the canonical closure: every `Ok` combinator realised on terms; truth lemma;
    completeness for closed models).
* **Built (2026-12-14, resumed session): isolated positions** (`QML_v14_HenkinIso`).  Each chain
  step adds an empty layer at `[bd, bd]` (`Ctx.addIso`, `Stage.iso`): its parent `[bd]` is never
  made, since every later branch is numbered from `bd + 1` on, so no arrow reaches it under K.
  `Cons.addIso`: a contradiction in the larger tree folds back (`Tree.Moves.fold`, the layer sent
  to the focus; `Der.map` through tree sequents).  `fresh_pos`: every stage leaves a new position
  in the next.
* ⚠ **Found and fixed (2026-12-14): `Model.Closed` asked too much.**  A binder could build objects
  of a family no well-formed type has, e.g. `diaLam x c (@x E) fst : E × ◇A → ◇(@x E)` (`Ok`, but
  `◇(@x E)` is ill formed in K: no arrow from the successor back).  The canonical carriers are
  terms, so they could not be closed.  Fix: `Comb.Ok` asks of each binder that its body's type
  have a well-formed **spine** (`Ty.Spine`: every `@u` reached through products and `@` one arrow
  away; `ν`- and `◇`-parts are objects already).  `Term.compiles` supplies it from the body's
  typing (`Tree.WfTy.spine`).  Built; `Model.Closed.full` unchanged otherwise.
* **Canonical model, design (2026-12-14, worked out before building):**
  * *Worlds*: positions of the limit tree; `R` the arrows of some stage (K: up arrows).
  * *Types*: `csem w T` = the canonical environment's `sem` (positions to their worlds, others to
    the root).  Injective on types of a stage: under a binder, a fresh world from a later stage
    (`fresh_pos`) tells the families apart.
  * *Carriers* keyed by syntactic types: `D w` = base terms at `w` up to `≡` (V13's `Obj`);
    `Nec w F` = `Σ B` with `csem`'s family `F`, classes of terms of `ν.B`; `Pos` likewise.
    `Dom` at a type is then the term classes read along the type (`@` transparent: an `atm`'s
    body at its world).
  * *`ev`*: a `nutm`'s body moved to the successor (`c ↦ v`); `ev_inj` by `henk_nu` and
    "equal values ⇒ `≡`".  *`ext`*: presence (`◇⁰` of the held object's content at `v`);
    *`cont`*: the content term moved to `v`, in a stage where the content is opened (`henk_opn`).
  * *Closure*: combinators realised on **generalised terms** (terms, but `@p A` read as a
    generalised term at `p`: `Dom`'s own shape), at any view; a binder's body is turned back into
    a term along its spine (hence the fix above).  Naturality of the realisation along moves gives
    the `ν`-object's values at every successor.
  * *Truth lemma* by induction on formula size, through `sat_subst` (with `Full` from the closure)
    and `sat_move`; then completeness for closed models.
* **Built (2026-12-14): the canonical model (K)**, sorry-free:
  * `QML_v14_CanonObj`: worlds (`Grow.World`), stage contexts (`Grow.cx`), objects = terms up to
    `≡` (`Canon.Obj`, `ob`).
  * `QML_v14_CanonTy`: `csem` and its injectivity on stage types (`csem_inj`, through
    `Grow.Fresh`).
  * `QML_v14_CanonFrame`: `Henk` (what the limit gives), the frame, `val` (a term's object of any
    type) with `val_eq_iff`, `val_wk`, `exists_val`.
  * `QML_v14_CanonNec`: `Term.graft` (a `ν`-term's value one move away), `Canon.ev`, ⭐`ev_inj`;
    `nu_witness` (`henk_nu` at every later stage), `WFF.eqH_nu_move`.
  * `QML_v14_CanonPos`: `Term.diaAt` (a possible object's content at `l`, where opened),
    `WFF.diaFact` and `Proof.eqH_dia_at` (`◇`'s `≡` one move away), presence (`Canon.Pres`,
    `posExt`) and its independence of term and stage, `pres_opened` (`henk_opn`), contents
    (`Canon.cont`, `cont_ob`), ⭐`pos_inj`.
  * `QML_v14_CanonModel`: relation symbols (`relObj_ob`), ⭐`Canon.model`.
  * *Next*: the closure (`Model.Closed` for `Canon.model`: realise every `Ok` combinator on
    terms, for an arbitrary world assignment `ws`), the canonical environment, truth lemma,
    completeness for closed models.
* **Built (2026-12-14): the canonical closure (K)**, sorry-free: ⭐**`Canon.closed :
  Model.Closed (Canon.model g S H hK)`**, so the canonical model is full (`Model.Closed.full`).
  * `QML_v14_CanonRen`: combinators and types renamed along a map of references into a tree
    (`Comb.ren`, `Ty.ren`, `Within`), and their reading (`SemTy.ofTy_ren`).
  * `QML_v14_CanonGT`: generalised terms (`GTb`: terms, with `@q A` read as a generalised term at
    `q`), their objects (`gom`, moved along any `Tree.Moves` into a stage), agreement along moves
    and weakening (`gom_agree`, `gom_wk`), and terms read back from generalised ones along a
    spine (`gom_toTerm`).
  * `QML_v14_CanonClosed`: `Realises` (every combinator, renamed into a tree, has a generalised
    term of the output type, natural in the move into a stage), one lemma per former
    (`realises_nuLam`, `realises_diaLam`, `app`, the `at` formers, …), ⭐`realises` by recursion on
    `Comb.Has`; then `exists_gval` (every object of the canonical model is a generalised term's)
    and `closed`.
  * Clean-up (recorded in `docs/v12-cleanup.md`): term-level lemmas proved in `namespace Canon`
    (`Term.diaAt_move_of`, `Term.move_heq_view`, …) belong with the term files; `fam_ren` and
    `fam_ws` overlap.
  * *Next*: the canonical environment and its `Fits`, the term-value lemma (a term's value in the
    canonical environment is its class), the truth lemma, completeness for closed models.

* ⭐**Built (2026-12-14): completeness for closed models (K)**, sorry-free, proof library still
  constructive.
  * `QML_v14_CanonEnv`: the canonical environment (`Canon.env`: positions to their worlds, roots to
    the objects of their η-expansions); `get_ref` (every typed address has its η-expansion's
    object), `env_fits`; ⭐⭐**the term-value lemma** `Term.interp_canon` (with `Func.` and
    `Rel.interp_canon`): along a move into a stage, a term's value is its moved term's object.
  * `QML_v14_CanonTruth`: ⭐⭐**`Canon.truth`**, by induction on size.  `ν_m` through `Henk.nu`
    and the graft into a stage (`nu_moves`); `◇⁰` through `Henk.opn` one way and, the other way,
    a present content is opened at some stage (`get_wit`), so the opened context lies in the
    limit (`Tree.Le.openW_into`); `∃` through `Henk.ex` and the fresh root's own object; `∀`
    through `∃¬`: `Proof.ex_neg_of_not_all`, derived (the fresh root's η-expansion is an
    instance of the weakened body, `WFF.move_instEta_inst`; the two contexts' trees are equal,
    so `bot_elim` crosses).  Objects are terms' values at a later stage (`term_of_obj`).
  * `QML_v14_Completeness`: `Entails` over **closed models**; ⭐`exists_model`,
    ⭐⭐`strong_completeness`, `completeness`, `proves_iff`, `compactness`, all for K
    (`ModalSys.IsK`), every judgment context.
  * *Next*: step 5, systems as flags (the other axioms' keep combinators for
    `Model.Closed.full`, their canonical arrows).

### 7.2h The port, step 5 (systems as flags): 5a, 5b done (2026-12-14)

**The framing (write-up §1).** Each weak axiom is an operation on arrows: loop (T), converse (B),
composite (4), Euclidean side step (5).  Its content is the transport of domains along that
operation, and its strong form says the transport is onto.  D is the exception: it is existence,
with no map.  In V14 the transport needs no new semantic machinery.  Families are over **all**
worlds, and `ev x v hv` reads a `ν`-object along **any** `R`-proof, so a derived arrow carries
values by itself.  The weak axioms are then arrow closure and nothing else.

**Where K is assumed now.** A survey of the sources:
* `Tree.Arrow`, `Env.Fits.arrow`, `nu_elim`/`goto`, sequents and cut, soundness for full models,
  and the truth lemma's graft (`nu_moves`) all take any arrow already.
* The compiler uses `NoTreeAx` at **one** step: `View.arrow_body` (via `Tree.Arrow.up_of`).  It
  reads an arrow of a `ν`-body's tree as one of `Comb.Arrows.upd V.tree.ArrowW c f`, which is the
  old arrows plus `f → c`.  `Body.exit`, `Body.supp`, `arrowW_body`, `Func`/`Term.compiles` and
  `Closed.full` only pass `hK` along.
* The canonical side uses `IsK` only in the five absurd fields of `Canon.frame` (`serial`,
  `refl`, `trans`, `symm`, `eucl`).  The other roughly 300 occurrences only pass it along.

**5a. The weak axioms T, B, 4, 5: closing the combinators' arrows.**
* Inside a body, new arrows only **enter** `c`, because a term's own branch is frozen and
  `symm`/`eucl` need a free target to leave it:
  * from `f` (the edge);
  * from `c` itself (T);
  * from `q` with `q → f` (4: `keep`, V13's `necDup`);
  * from `q` with `f → q` (5: `side`, V13's `necSide`);
  * and from their combinations.
  
  No new arrow joins two old positions.
* `Comb.Arrows.upd` becomes the closure of `old ∪ {x → c}` under the flagged operations.  It
  mirrors `Tree.Arrow` constructor by constructor, with `c` frozen.  So the arrow context of
  `Comb.Ok` carries a frozen set as well as the arrows: binders' worlds stay frozen in nested
  binders, as a term's own branches do.
  * The frozen set is needed on the canonical side.  `realises_nuLam` maps the binder's arrows
    into the child view's tree, where `c` is frozen, so a closure that ignored freezing would
    ask for `c → f` under B, which that tree lacks.
* `View.arrow_body` becomes an induction on `L.Arrow`.  The `up` case is the current proof (an
  old arrow, or `f → c`); `refl`, `symm`, `trans` and `eucl` are the closure's constructors.
  `NoTreeAx` leaves the compiler; `Closed.full` holds for every flag.
* Semantically, the closure lies inside `R` whenever its base does, by the frame's flagged
  fields (as `Env.Fits.arrow`).  `Model.Closed` is unchanged.
* Canonically:
  * `realises_nuLam`/`diaLam`'s `harr'` maps the closure into the child view's tree by the same
    induction, using `Free` of unfrozen references.
  * `Canon.frame`'s five fields become `Acc`'s closure.  Stages are thawed, so every position is
    `Free` and `Tree.Arrow`'s constructors apply at a stage after `arrow_of_le`.
  * The truth lemma is untouched.
* **No keep combinators.** V13's `necDup`/`necSide` are the terms `ν. o@▢0` read along the
  composite or side arrow, and they compile through the closed arrows.
* **Estimate: small** (Comb, Compile and the canonical closure's `harr'`, plus the frame's
  fields).  It is the test of the framing; if it costs more, the framing is at fault, not the
  axioms.

* ⭐**Built (2026-12-14): 5a, the weak axioms.**  Plan agreed with the user (frozen set; V13's rules
  for 5b and 5c).  Built more simply than planned: the arrow context of `Comb.Ok` is a **tree**
  (`Comb.Ok P L x`), not a relation with a frozen set.  A binder adds its world as a frozen layer
  (`L.add c true`, with `Comb.NewAt L c x`: `c = b :: p`, `x = p`, nothing held above `c`), so
  the moves are `Tree.Arrow`'s, the axioms' closure and the frozen discipline included.
  * Why a tree: a closure of a relation reaches through references the combinator never
    mentions (under 5, `x → b → a` needs `b` to give `a → c`), and the canonical realisation
    could not send them into one stage.  A tree is finite, so one stage holds all its positions
    and moves (`Canon.TreeMap`: positions, free ones and going up a branch, carried; every move
    follows by `Tree.Arrow.map`).
  * Compiler: `NoTreeAx`, `up_of`, `arrow_body` and `arrowW_body` gone.  A body's tree has the
    tree's positions and the new branch, frozen (`View.Body.sk`, new fields `free`, `has_c`).
    ⭐`Model.Closed.full` holds **for every system**.
  * Canonical side: `Canon.TreeMap`, `TreeMap.add` (under a binder), `Canon.closed` over a
    finite tree; `Acc.refl`/`trans`/`symm`/`eucl` (stages are thawed), so `Canon.frame`'s
    fields hold.  `ModalSys.IsK` became `ModalSys.NoD` (`D = false`), until 5b.
  * ⭐⭐`strong_completeness`, `completeness`, `compactness`: **every system with D off**, T, B, 4
    and 5 weak, in any combination.  About 430 lines changed, 220 removed.  No keep combinators.
  * *Next*: 5b (D).
* ⭐**Built (2026-12-14): 5b, D.**
  * `Proof.D_open` (V13's rule: a new branch anywhere, `Γ.nu m hm`, the focus staying), with its
    `addHyps` case and soundness (the frame's `serial`).  Sequents: `Der.serial`, through
    `withCut`, `height`, `toND`, `mapH`, `substH`, `rereadH`, `toDer` and cut elimination
    (`permR`, `permL`, `cutElim`: the rule acts on no formula, so the cut goes up past it).
  * **No Henkin step for D** (V13 had `Stage.serial`, `henk_serial`).  `¬ν_m ⊥` is a theorem
    (`Proof.not_nu_bot`: `D_open`, then `ν` read up its own branch, `Proof.nu_up`), so it holds at
    every world of the limit, and `Henk.nu` gives its witness: a new branch at a later stage
    (`Canon.Acc.serial`).  The canonical frame takes the fact (`Canon.Serial g`, from
    `Henk.serial`) where it took `ModalSys.NoD`.  (Clean-up, 2026-12-20: the frame now takes
    `H : Henk g S` itself and reads `H.serial`; the separate `hSer` argument is gone.)
  * ⭐⭐`strong_completeness`, `completeness`, `compactness`: **every weak system**, with no flag
    hypothesis.  Proof library `CHOICE-OK`; `not_nu_bot` constructive.
  * *Next*: 5c (the strong laws).

**5b. D: `D_open` (V13's rule: a new branch anywhere).**
* `Proof.D_open` (`Γ.grow p`) with its `Proof` cases (moves, weakening), sequent rule, cut case
  and soundness (pick an `R`-successor by `serial`).
* Henkin: V13's `Stage.serial` step and `henk_serial`; `Canon.frame.serial` from it.  Isolated
  positions get successors too, since every world is a held position of a stage.
* D adds no arrows, so nothing changes in Comb or the compiler.

**5c. The strong laws: one `cover` rule over the (map, kind) table.**
* `Cover L s t m k`, V14's version of V13's `Cover` (`QML_v13_Cover`), indexed by
  `ModalSys.onto m k` and an arrow of kind `k` in the tree.  The four maps are:
  * `box`: `o`'s value at `t`;
  * `dia`: its content, under `◇⁰`;
  * `liftB`/`liftD`: the term `ν. o@▢0` (or its `◇` analogue) at `t`, which compiles by 5a.
  
  Strong D is V13's `ext` case.
* `Proof.cover`: "`n` at `t` is the map of a fresh `o` at `s`", a fresh root with the fact as a
  hypothesis, as V13.  Sequent rule and cut case, as V13's `Seq`/`SeqCut` (cut elimination vets
  it).
* Semantics: `Frame` gets one onto condition per (map, kind), stated with `ev`/`cont` along an
  arrow of the kind, plus V13's existence for strong D.
* Henkin: V13's `coverStep`/`henk_cover`; the canonical onto conditions follow from the fresh
  witnesses and `val_eq_iff` (as V13's `CanonLaws`).
* K's optional flags (strong K□ = comprehension, naming) are the `edge` row: the same rule.

**Order.** 5a (the test), then 5b, then 5c (T/B rows, then 4/5 rows, then strong D, then edge).
Each closes with completeness for the flags reached: the `IsK` hypothesis shrinks to the flags
not yet done, and is gone at the end.

**Risks.**
* (i) 5a's frozen set threading through `Comb.Ok`, `Ok.mono` and the canonical `harr'`.  It is
  bookkeeping, but it touches every binder lemma.
* (ii) Backward strong laws (K's value maps, 4's `keep`): the preimage is at the source and
  depends on the target.  V13 handled them; check the ν route still absorbs them.
* (iii) The `WfTy.nu` restriction under B/5 (§7.2b) excludes types needing a return arrow from a
  frozen branch.  Check that no cover fact needs one.

**Craig on the weak systems: the paper check (2026-12-14).**  Each V14 sequent rule was set against
V13's `SeqCraig` cases.
* *Routine (direct mirrors).*  These rules leave the tree unchanged:
  * ax, ⊥L, ⊤R and the propositional rules (`one`/`two`, swap);
  * ∀L/∃R at a term (`Occ` counts relation symbols only);
  * refl, repl/`replCross`;
  * νL along any arrow (= V13 `boxL`);
  * gotoL/R (one premise);
  * ◇⁰R (= `optR`);
  * cut (eliminated first).

  T, B, 4 and 5 only add arrows, and arrows enter only through νL, goto and `atm`, which leave
  the tree unchanged.  So the weak axioms add no case.
* *The fold (rules that grow or change the tree).*  These are νR and `serial` (a new leaf: V13's
  `Itp.branch`), ∀R/∃L (a new root) and ◇⁰L (an opened content).  The generic algebra
  (`foldN`, `transversal`, MF clauses) carries over.  One V13 lemma fails as stated:
  * **`Piece.lower`**: in V13, a piece away from the new leaf never mentions it (pieces are
    local; this is V13's `LocalB`/`LocalEntries`/`Piece` fragment).
  * In V14, a hypothesis at one place can mention others: `Ty.at`, `ν_m` at any `m`, `goto`,
    and addresses whose types name the leaf (e.g. under B, an object at `r` reached through the
    leaf).
* *Two routes.*
  * (a) **Mirror V13's fragment.**  Restrict to local types, as V13's `LocalB` did; this is
    proven but restrictive.
  * (b) **No fragment.**  Read every piece at the root focus by chains of `goto` (under K
    every place descends from the root by child arrows, and T/B/4/5 only add arrows).  Wrap all
    leaf-mentioning pieces at once, as `◇_m`/`ν_m` of a conjunction at the root.  Quantify a
    new root at `p` at the root over the nested type `at c₁ (… (at p T))`, its instance built
    by `atm`.  Possibly an MF becomes one formula.  This route is unprecedented and needs its
    own paper check: η for nested `at`, and the side of the wrap per part.
* *Scope.*  This is fine for the main theorem, at a context whose focus is its tree's root.
  At every context (V13's `CraigGen`), places above the focus are unreachable under K and V14
  has no ⇑, so this is the recorded "tree-interpolant-on-larger-trees" gap again.
  *Refinement (user's suggestion, wrap at the graft):*
  * Name the graft point with the binder (`ν_m`, where `m` is where the new leaf hangs) and read
    everything at the end sequent's focus `f`.  This works because `ν_m` may stand at any focus.
  * Every hypothesis's focus stays reachable from `f`.  Only `goto` moves a focus, and it moves
    along arrows; νR, νL, ∀R/∃L and ◇⁰L keep the focus; arrows only grow as the tree grows.
  * So the wrap at `f` is `ν_m`/`◇_m` of `goto` chains from `f`, and a new root at `p` is
    quantified at `f` over the nested `at` type along a chain `f → p`.
  * The original tree's other places are shared vocabulary: Craig restricts relation symbols
    only.
  * With this, one proof covers every context, and route (b) is its case `f` = root.  No
    separate `CraigGen` layer is needed, and the gap closes.
  * Checks: a new leaf makes no old place reachable that was not reachable before (T/B/4/5
    closures); refl at an unreachable place is harmless; η for nested `at`.
  *The checks, done on paper (2026-12-14):*
  * (1) **Leaf and old arrows.**
    * When `m` already has a child `c`: arrows between old places are unchanged.
      `Tree.Arrow.map` with `ℓ ↦ c` is the identity on old places.  Contexts are `thawed`, so
      the `Free` side conditions hold.
    * When `m` is childless, this **fails**.  Under B+4 without T, a lone `m` gains `m → m`.
    * **Not needed, though.**  Fold by selection: a piece stays outside the wrap only if it
      lowers to the smaller tree, with a reading chain there; every other piece goes inside.
      Extra pieces inside the wrap are harmless, because the wrap's body context is exactly
      `E = C.nu m`.  This replaces V13's `Piece.lower`.
  * (2) **refl at an unreachable place: harmless.**
    * Reachability from `f` only grows along a branch (`sk.arrow`).  So a place unreachable at
      an axiom was unreachable all the way down the branch.
    * Only refl and repl put hypotheses there, and from refl's `t = t` repl yields only
      `t = t`.  No axiom closes there: the right side is always reachable.
    * Pieces there are trivial: drop them, a clause holding one from the CNF, the piece itself
      from a DNF clause.
  * (3) **η for nested `at`: passes.**
    * `WfTy.at` takes one arrow per layer, which the chain gives.
    * η-expansion is built in (`QML_v14_Eta`: `@t A` ↦ `atm`), and so is β (`SubstBase`: `proj`
      of `atm` by an `.at` step).  `Term.subst_eta` covers `.at`.
    * A new root `r` in part 1 gives `∃x:U. I(x)`: `exR` at `atm`-chain(η `r`) in part 1, `exL`
      in part 2, and `∀` by the swap.  This is V13's `allR` pattern.
    * Remaining work, with a precedent: the abstraction `r ↦ x.at c₁…at p` and its round trip,
      by the substitution-composition laws.
  * Also: ◇⁰L's wrap `opn y` needs no arrow, so it stands at `f` directly.
  * **No blocker found.**

**Craig on the strong systems: prospects (2026-12-14, a quick look).**
* *The cover rule.*  V13's `TreeCraig` already treated `cover` as an eigen rule: a fresh `o` at
  `s` with a fact `map(o) ≡ n`.  The fact uses no relation symbols (`WFF.occ_eqH`,
  `Cover.occ_says`), so it can join either part.
  * Put it in part 1.  The interpolant is then `∃o. I(o)`.
  * Part 1: cover, then `exR` at `o`.
  * Part 2: `exL`; part 2 never used the fact.
  * This is the same case as ∃L, so in V14 `o` is quantified at `f` over the nested `at` type
    along a chain `f → s`.
  * Eigen order matches dependence: `o` is folded before `n`'s binder, as cut-free order gives.
* *Why the literature's failure need not apply.*  Fine (1979), Marx–Areces (1998) and KWZ show
  that constant-domain QML between K and S5 lacks Craig, but in the **standard** language: it
  cannot quantify over an object at `m` after choosing a successor.
  * V14 can: inside `ν_m` the focus stays at `f`, and `∃x : at …(at m □A)` binds an object at
    `m` "after" the successor.
  * This is the hybrid repair (Areces–Blackburn–Marx 2003: `@` and `↓` restore interpolation
    for QML).  `ν` names the successor, `at` types act as `@` for objects, and `goto` is `@`
    restricted to arrows.
* *The condition: `s` reachable from `f`.*
  * Strong T and strong D: `s = t`.  Fine (as V13 found).
  * Strong B: under B every place of the connected tree is reachable.
  * Strong 5: the source is a non-root node, and the non-root nodes form a cluster.
  * At a root context (`f` = the tree's root), every place is reachable.  So **the main theorem
    looks fine for every strong form.**
  * **At risk: strong 4 (and the edge row, outside the cube) at contexts below the root.**
    `s` can be an ancestor of `f`, which K4/S4 cannot reach.
  * Possible rescue: a cover at an unreachable `s` is replaced by one at `f`, if 4's lifts
    compose (`s → f → t`).  Unchecked.  Otherwise, Craig at every context fails for strong 4
    only; the user accepts strong-form failures.
* *The strong 4 / strong K check (2026-12-15, paper).*  The issue is real, and there is a
  rescue.
  * **The naive rescue fails.**  Replacing the cover at `s` by one at `f` loses `o`'s value at
    `f`, which K4 without T doesn't reach (`f → f` is missing).  Strong 4 at `s` makes "a `□A`
    at `f` gives an `A` at `f`" true at `f`.  The fix is also not a new law: no valid pair-cover
    exists in strong K4.
  * **The rescue: quantify `o`'s visible content, not `o`.**
    * An address from `o` reaches a reachable place only by `app w` / `at w`, with `s → w` and
      `w` reachable.
    * Under K4, `o`'s type cannot point at old places (a fresh branch has no arrow to them).
      So nothing passes through an unreachable place on the way.
    * The visible content is one type at `f`:
      * K + strong K: `A` (the value at `f`);
      * K4 / KD4: `A × □A` (the value, and `lift o`);
      * S4, and K45 with the root as `s`: `□A`;
      * the edge row with 5: `□A`.
    * The interpolant is `∃z. I'(z)`.
    * Part 1: cover at `s`, then `exR` at the term (`o.app f.at f`, `ν c. o.app c.at c`).  The
      lifts compose by β (`SubstBase`).
    * Part 2: `exL z`, then rename `o`'s visible addresses to `z`'s.  This needs **no law**:
      part 2 never inspects `o` itself.
  * **New lemmas, unprecedented.**
    * Pruning: hypotheses at unreachable places (only refl/repl's `t = t`) can be deleted.
    * Address renaming on cut-free derivations: a prefix map from `o`'s visible addresses to
      `z`'s.  Not a root `Subst`: it changes the root's place.
  * **Unchecked**: the witnessed forms (`liftD`, `◇A` contents); the cube rows with 5 beyond
    K45's root.
* *Not checked*: weak B/5's V13 counterexample candidate (§ "Weak B: a counterexample candidate"
  in the stacked-core spec) is a ⇑-language worry.  With `at` types it should dissolve, by the
  same naming.
* *Verdict.*  No sign that weak-system Craig fails.  About two-thirds of the cases port
  routinely.  The risk is concentrated in the fold, where a design choice, (a) or (b), is
  needed first.

### 7.2i The port, step 6 (Craig, weak systems), begun (2026-12-15)

**Design (chosen for the strong forms later; the user asked for those options).**
* **One formula, not a multiformula.**  The interpolant of a split is a single formula `χ` at the
  *reading context* `R := C` with focus `f` (the end sequent's focus), `C` the current context.
  * `Itp`: `Δ₁ ⇒ ⟨R, χ⟩, Θ₁` and `⟨R, χ⟩, Δ₂ ⇒ Θ₂` (both with cut; the end re-eliminates it).
  * Every relation symbol of `χ` occurs in both parts.
  * This is §1's "bind every world and object at the root, reach each piece by forward `goto`s",
    done rule by rule (Maehara) instead of by transcription.  V13's MF, CNF/DNF, `foldN`,
    `Piece`, `LocalB` and `CraigGen` are not needed.
* **Pieces read at `f`.**  A hypothesis at place `q` is read by a chain of `goto`s from `f`
  (`Tree.Reach`).  The invariant: every hypothesis is at a place reachable from `f`, or is a
  trivial `t = t`, which only refl and repl put at unreachable places.
* **Tree-growing rules wrap the whole formula**, so no selection is needed.
  * νR / serial: `ν_m χ` or `◇_m χ` at `R`; the new leaf is the same slot in every part.
  * ◇⁰L: `opn y χ` or its dual.
  * ∀R / ∃L: `∀`/`∃` over the nested type `at c₁ (… (at p T))` along a chain `f → p`.
    * Part 1: `exR`/`allL` at the `atm` chain of `η o`.
    * Part 2: the IH derivation, substituted `o ↦ y.at c₁ … at p` (`SeqSubst`).
* **For the strong forms later**, the eigen fold is one lemma over an abstraction interface:
  * the abstracted formula;
  * part 1's instantiating term;
  * part 2's derivation transfer;
  * optional symbol-free facts added to one part.

  The weak forms instantiate it with the substitution above.  `cover` will add its fact, and
  strong 4 will instantiate it with the visible-content map (§7.2h).
* **Files**: `QML_v14_CraigBase` (relation symbols, reachability, `goto` chains), then
  `QML_v14_Craig` (`Itp`, `CraigStmt`, the cases, the theorem).

**Progress (2026-12-15): Craig for the weak systems DONE, no sorry, uncommitted.**
* Files, in order:
  * `QML_v14_CraigBase`: `WFF.Occ`, `Ctx.ext_of`, `Tree.Path`/`Reach`, `goto` chains.
  * `QML_v14_Craig`: the core (`Ctx.atF`, `Itp`, `CraigStmt`, the swap, `one`/`two`); the rules
    that keep the tree; repl; νR and serial (the wrap `◇_m χ'`/`ν_p χ'`, through `Der.nuSelf`:
    `ν_m ψ` read on a tree with its new branch and sent along it is `ψ` again, `Hyp.nu_leaf`);
    ◇⁰R (`CraigStmt.transport` to an ambient whose tree is within and around, then `one`);
    ◇⁰L (the wrap `opn y χ'`).
  * `QML_v14_CraigEigen`: ∀R/∃L.  `Ty.atChain`, `Addr.atChain`, `Term.atmChain`
    (`Subst.at_atChain`: the steps of an `atm` chain lead back to its end, by `rfl`).  The fold
    `Itp.eigen` gives `χ = ∃z. χ'[o := z.at c₁ … at q]`:
    * first part: the derivation carried along `o ↦ η o` (`Subst.On.freshEta`), which fixes the
      principal formula's instance (`WFF.instEta_eta`, new) and the tree's hypotheses; the
      interpolant's image is `body₀.inst (atmChain (η o))` (`WFF.subst_subst`, the abstraction
      being a `.ren`); `∃R`; then relabelled (`Der.relabelR`) to the interpolant at `f`, read on
      the premise's tree (`WFF.move_subst`, `Ty.move_id`);
    * second part: `∃L` at `o'`, the derivation carried along
      `o ↦ κ.at (z.at c₁ … at q)` (`WFF.subst_subst` again, no η law needed).
    The Γ of the rule is replaced by `C.atF q` (`Ctx.ext_of`), which makes the chain's end view
    and the fresh root's view the same by definition.
  * `QML_v14_CraigMain`: the dispatcher `craigA` over cut-free derivations with the invariant
    `Craig.Inv` (hypotheses on the tree; right ones reached from `f`; left ones reached or a
    trivial `t = t`); `Der.craig` (any split of a derivation, with or without cut, whose
    hypotheses lie at places reached from the context's focus: an interpolant at the context);
    `Proof.craig` (ND: `⊢ φ → ψ` gives `⊢ φ → χ`, `⊢ χ → ψ`, `χ`'s relation symbols in both).
* Axioms of `Der.craig`/`Proof.craig`: propext, Classical.choice, Quot.sound (metatheory);
  `cc14` still prints CHOICE-OK.
* Side changes: `Tree.Le.openW_into` moved from `QML_v14_CanonTruth` to `QML_v14_Ctx` (same full
  name); `CraigStmt.one`/`two`'s rule argument now also gets the left list on the tree.
* For the strong forms: `Itp.eigen` is the abstraction interface (formula, first part's
  instantiating term, second part's transfer); `cover`'s fact and strong 4's visible-content map
  (§7.2h) would instantiate it.  V14 modules are not yet in `scripts/qbuild.py`'s `TOP`.

### 7.2j Plan: injectivity beside surjectivity (2026-12-15; (b)–(e) agreed, (a) open)

The user asked for flags for injectivity of the cube's maps as well as surjectivity, for every
modality including K (D a special case), threaded through what V14 has.  This extends §2.4's
open option (write-up §10).

**What injectivity says (V14's reading, object level).**
* Pairs of worlds are classified by **pattern**, the same in the tree and in a frame.  Each
  pattern includes the arrow the map needs.
  * edge: `R s t`;
  * loop: `s = t`, `R s s`;
  * conv: `R s t ∧ R t s`;
  * comp: `R s t ∧ ∃ r, R s r ∧ R r t`;
  * eucl: `R s t ∧ ∃ r, R r s ∧ R r t`.
* `inj box k`: `ev · t h` is injective, for objects held at `s`, at every pair `(s, t)` of
  pattern `k`.
  * As a formula: `goto t (x_t ≡ y_t) → x ≡ y` for `x y : ν.B` at `s`.  This is necessity of
    distinctness for necessary objects.  Off, contingent identity is allowed: `ev_inj` is only
    the joint (extensional) form.
* `inj dia k`: possible objects present at `t` with the same content there are the same.
  * As a formula: `◇⁰_{x.dia t} ◇⁰_{y.dia t} (x.dia t ≡ y.dia t) → x ≡ y` for `x y : ◇A`.
* `inj liftB k` / `inj liftD k` (comp, eucl): agreement at every successor of `t` gives
  agreement at every successor of `s`.
  * As a formula: `goto t (ν_t. goto ▢0 (x_▢0 ≡ y_▢0)) → x ≡ y`.  No lift term is needed.
  * It follows from `inj box`/`inj dia` along the composite when `t` has a successor
    (injectivity passes backwards along the factorisation).
  * It is kept in the table for uniformity.
* **D**: it has no map, so it gets no injectivity flag.  Its strong form is existence (the dia
  row at type `𝟙`), and the dia row's `inj` at `𝟙` is already the "injective D" one could ask
  for.
* **Propositional fragment unchanged**: the facts mention only `≡`.  This replaces
  `docs/v12-modal-extensions.md` axis 5's reading (injectivity as converse frame conditions,
  e.g. `φ → □φ`), which belonged to v12's maps.
* Patterns make the edge row imply the others (every pattern is an `R` pair).  Under B, conv and
  edge coincide, since a symmetric frame has no direction.  This is a decision shared with 5c's
  "arrow of kind k" (V13 split `TStrong`/`BStrong` by `p = q`).

**Threading (mirrors `refl` and 5b's `serial`, a rule with no principal formula).**
* *Symbols*: `ModalSys.inj : Map → Kind → Bool := fun _ _ => false` beside `onto`.
  `Tree.ArrowK L k p q` (the patterns, over `Tree.Arrow`), shared with 5c; `mono` under `Le`
  and moves.
* *The fact*: `WFF.injFact m k` at `s`, closed: `∀x y : T. (premise → x ≡ y)`, so terms come
  in by `∀L` and no address side conditions are needed.  Built from computable formers
  (ProofLib stays constructive).  Lemmas: its moves and substitutions are facts again, and it
  has no relation symbols (`Occ`).
* *ND*: `Proof.inj (hs : ModalSys.inj m k = true) (ha : Γ.tree.ArrowK k s t)` proves the fact
  at the place `s`.  Cases in moves, weakening and rereading.
* *Sequents*: `Der.injF hs ha : Der C (⟨C.at s, fact⟩ :: Δ) Θ → Der C Δ Θ`, shaped like `refl`
  (a fact at a place of the tree).
  * Cases in `mapH`, `substH`, reread, `withCut`, `toND`/`toDer`, `cutElim`.  The rule is never
    principal, so cut only permutes past it, as with `refl`.
  * The fact is not analytic.  Cut elimination survives, but the subformula property does not
    hold for it, as with V13's `cover`.
* *Semantics*: `Model` gets `ev_injK`/`cont_injK`/lift conditions, gated by the flag and
  stated over the semantic patterns.  Soundness uses `sat_eqH` (`≡` iff equal values).
* *Completeness*: no Henkin step.  The fact is a theorem, so it holds in every limit, and the
  canonical conditions follow as `Canon.ev_inj` does, with `val_eq_iff` and the fact in place of
  `henk_nu`.
  * The canonical carriers exist only for syntactic families (`Nec w F := Σ B, csem B = F`), so
    the conditions over all `G` hold vacuously elsewhere.
  * Fields of `Canon.model` only.
* *Craig*: the fact has no relation symbols.  It goes in part 1, as `refl`'s equation does: the
  "symbol-free fact" slot of §7.2i's interface.
  * **Risk**: a fact at a place not reached from `f` breaks `Craig.Inv`, because its
    decomposition puts `goto t (x_t ≡ y_t)` on the right there.
  * At a context whose focus reaches its whole tree (the root, which the main theorem's
    statement allows) there is no issue.
  * Elsewhere this is the same open point as strong 4.

**Order (proposed).**
1. Shared infrastructure for 5c and injectivity: `ArrowK`, the semantic patterns, and the gated
   `Model` fields.
2. Injectivity, all rows: cheaper than onto (no eigenvariable, no Henkin witnesses).  It tests
   the infrastructure.
3. 5c's onto rows as planned (`cover` = a fact plus a fresh root).
4. Craig with both tables.

**Decisions for the user.**
* (a) Fact rule (recommended) versus an analytic atomic rule (cross-world replacement at base
  types only).  The analytic rule leaves compound types (e.g. `□◇B`) unreduced.
* (b) D without an `inj` flag.
* (c) Kinds as patterns (edge implies the rest; under B, conv = edge), shared with 5c.
* (d) Order: injectivity before onto.
* (e) Lift rows kept, though they follow from the box/dia rows given successors.

**Answers (2026-12-15).**
* (b), (c), (d) and (e) are agreed.  For (e): after the strong systems, map out the dependencies
  between the flags, which are not expected to be independent (even propositionally, T implies
  D).
* (a) is open.  The user asked whether, with Leibniz, an analytic rule would still handle non-base
  types.
  * **Partly.**  `≡` at `×`, `@` and `𝟙` is componentwise, and `ν. x_▢0.fst` is a term.  So
    an atomic cross-world replacement rule reaches every value type built from base by those
    formers.  Its paths are `x.app t` followed by projection and `at` steps.
  * **Not where the value is compared modally**, at `□□A`, `□◇A`, `□(◇A × B)`.  There
    `x_t ≡ y_t` is a `ν`/`◇⁰` formula, not an atom.  The principle at those types does not
    follow from the base one.  Countermodel: `s → t`, `s → u`; `x, y : □□A` agree at `t` and
    differ at `u`.  Base injectivity speaks only of `□base` objects.
  * Taking the compound equation as the rule's side formula fails cut reduction.  Cutting it
    away needs `x ≡ y`, which is larger than it.
  * Restricting the semantic condition to such value types is the ◇-free restriction rejected
    before (memory: no ◇-free restrictions).
  * So the fact rule stays recommended, unless a type-general analytic shape turns up.  The
    candidate to check on paper is an instance rule for `≡`'s `ν` at an existing successor.
    Its cut case is the question.

**Paper check of (a) (2026-12-15).**

Notation: `x, y : ν.B` at `s`, `(s, t)` of pattern `k`.  Write
`E := x ≡ y = ν_s. goto ▢0 (x_▢0 ≡_B y_▢0)` and `G := goto t (x_t ≡_B y_t)` (at `s`).
Injectivity is the Horn principle `G → E`.  Its two sides speak of different worlds, linked
only through the objects.

*Candidate shapes:*
* **(R) Instance on the right**: `Δ ⇒ G, Θ / Δ ⇒ E, Θ`.  This is `νR` taken at the existing
  `t` instead of a fresh leaf, only for `≡`-bodies.  It is type-general.
  * Principal cut against `νL` at `u` needs `Δ ⇒ goto u (x_u ≡ y_u)` from `Δ ⇒ G`.  That is the
    principle again, at a cut on `E`, which is no smaller.  **Fails.**
* **(L) Side formula on the left**: `G ∈ Δ`, `Δ, E ⇒ Θ / Δ ⇒ Θ` (repl's shape).
  * A cut on `G` where `G` is only the side formula needs `Δ ⇒ E` from `Δ ⇒ G`, which is (R),
    then a cut on the larger `E`.  **Fails unless `G` and `E` are atoms.**
* **(A) Atomic: geometric conversion** (Negri–von Plato), a cross-world `repl`.
  * The rule: `e` reads `(x.app t).π = (y.app t).π` at `t`, and `a` reads the atom
    `φ((x.app u).π)` at a successor `u` of `s`.  Add `φ((y.app u).π)` at `u`.  Here `π` is a
    path of `fst`/`snd`/`at` steps ending at base type.
  * It is analytic, and its cut cases are `repl`'s.  Through `ν. x_▢0.π` it is per-path
    injectivity at `□base`.
  * **Reach**: value types built from base by `×`, `@`, `𝟙` only.
    * `□□A` and `□◇A` are not reached, since there `x_t ≡ y_t` is a `ν`/`◇⁰` formula.
    * The dia row is not reached either: it must also carry presence (`◇⁰_{y.dia u}`), which
      is not an atom.
* **Existential-elimination shape (as `cover`)**: none.  Injectivity asserts uniqueness, not
  existence.  An existential reading needs a left inverse, i.e. function objects, which V14
  does not have.
* **(H) The Horn rule, two premises** (non-analytic, every type and every row):
  `Δ ⇒ G, Θ` and `Δ, E ⇒ Θ` give `Δ ⇒ Θ`, for terms `x, y` at `s`.
  * It is the fact rule with its `→L` built in.  Interderivable with the fact rule.
  * It is never principal, so cuts permute past it, as with `refl`/`cover`.
  * The subformula property fails, as for V13's `cover`.
  * Craig: `two` with both new formulas symbol-free (either part); needs `s` reached from `f`.

**Verdict**: no type-general analytic rule.  The obstruction is structural: a Horn principle
whose antecedent is a compound formula at another world.  The geometric (atomic) conversion
is the only analytic one, and it covers only the box rows at componentwise value types.
**Recommended: (H)**, the cut-free form of the fact rule and the counterpart of `cover`
(`cover` eliminates an existential with a fresh root; (H) eliminates a Horn instance with a
case split).
**Agreed (2026-12-15): (H).**

*Subformula property: **BUILT (2026-12-15), `QML_v14_Subformula`, no sorry, uncommitted.***
* `Hyp.Step`, one step as the rules take it: `∧`/`∨`/`→` components; a quantifier's body at a
  term or at the fresh root (`instEta`); the bodies of `ν`/`goto`/`◇⁰`; a move along any map of
  trees (readings, `νL`'s instance); `repl`'s atom with its term replaced.
* `Hyp.Sub`, its reflexive-transitive closure.  `Der.Mem`: the hypotheses of a derivation's
  sequents.
* ⭐`Der.subformula`: in a cut-free derivation, every hypothesis is `Sub` of an end-sequent
  formula or of an equation (`refl`'s).  Axioms: propext and Quot.sound only.
* `Der.occ_end`: every relation symbol of a cut-free derivation occurs in its end sequent.
* `Proof.subformula`: an ND-provable `φ` has a cut-free derivation of `⇒ φ` with all hypotheses
  `Sub φ` or `Sub` of an equation.
* It holds *up to instances* (any term, any move), not v12m's sharp "single substitution
  instance" form; a sharpening is possible later.

*(Earlier status note, superseded:)*  Not proved for V14 (nor V13).
§5 lists it ("state and prove this once sequents are ported"), and v12m's
`GK.subformula`/`subformula_sharp_of_provable` is the precedent (another calculus).
* For V14's cut-free `Der`, the expected form is *up to instances*: every formula is a
  move/substitution instance of a subformula of the end sequent (`νL`'s move, `∀L`/`∃R` at
  terms, `instEta`), or an equation from `refl`/`repl`.
* (H) and `cover` break it.  For the strong systems, the form becomes "subformulas plus the
  laws' instance formulas".
* *Surjective forms (expectation, unchecked):* `cover` as planned (an `eqH` fact at any type,
  any term `n`) breaks it as (H) does.  Being existential, it has a geometric form:
  * fresh `o`, with atomic equations for the fact at value types built by `×`/`@`/`𝟙`;
  * for the dia row, presence made structural (open `o.dia t` in the tree, as `◇⁰L` does).

  That form would give the weak subformula property (subformulas plus atomic equations, as for
  Negri's geometric rules).  (H)'s dia row cannot do this: it must carry presence between
  existing objects.  Strong D (a fresh opening) is structural outright.  At `ν`/`◇` value
  types (`□□A`, `□◇A`) and in the lift rows (strong 4/5: agreement at every successor of `t`),
  the fact is compound and universal, so it is expected to break there.  v12m's KT
  obstruction (`Here`/`Ind`, cross-fibre) should not recur, since contents are compared by
  real equality (`pos_inj`); the dia row still needs its own paper check.
* **Decided (user, 2026-12-15): no geometric variant.**  The strong laws are axioms, not proper
  rules: they import new formulas, so the subformula property is expected to fail for them.  A
  geometric `cover` would split the statement in two and reach only componentwise value types.
  `cover` stays the uniform fact rule, and (H) likewise.  The subformula property is a
  weak-system result.

**Step 1, shared infrastructure: BUILT (2026-12-15, uncommitted).**
* `ModalSys.inj : Map → Kind → Bool` beside `onto` (`QML_v14_Symbols`).
* `Tree.ArrowK L k p q`, the patterns: `ArrowK.arrow`, `ArrowK.map`, `Sk.arrowK`
  (`QML_v14_Tree`), and `Tree.Moves.arrowK` (`QML_v14_Move`).
* `Frame.RelK` (the same patterns on `R`), `RelK.rel`, `RelK.of_arrowK`, `Env.Fits.arrowK`
  (`QML_v14_Model`).
* `Canon.relK_stage`: a canonical arrow of a kind is a stage's (`QML_v14_CanonFrame`).
* Not in step 1: the gated `Model` fields.  The completeness theorem takes no flag hypotheses
  (the strong flags are not yet used anywhere), so a field gated on `inj` must come with its
  rule and its canonical proof in the same step, or `Canon.model` would break.  They go into
  step 2 (injectivity) and step 3 (onto).
* Everything rebuilds; `cc14` still prints CHOICE-OK.

**Step 2, injectivity: DONE (box `afd41ce`, dia `cbcdb61`, lifts `a69c9e0`).**
* *Shape.*  One law predicate, `InjInst Γ pre post` (`QML_v14_Proof`), and one rule per
  calculus:
  * `Proof.inj : InjInst Γ pre post → Proof Γ H pre → Proof Γ H post`;
  * `Der.inj`, shaped like (H): `Δ ⇒ pre, Θ` and `post, Δ ⇒ Θ` give `Δ ⇒ Θ`, at a place of the
    tree (as `refl`).

  Adding a row only adds an `InjInst` constructor and its cases in the closure lemmas; the rule
  cases stay.
* *Box row*: `InjInst.box`.  `post = x ≡ y` (`ν.B`).  `pre` is `νL`'s instance of `x ≡ y` at
  `t`: `(WFF.eqHNu x y).move (Γ.nuE …)`, the grafts' `≡` (`WFF.eqH_nu_move`).
* *Reorganisation.*
  * `WFF.eqH`'s definition moved to the new `QML_v14_EqHDef`, before `Proof`; the laws stay in
    `QML_v14_EqH`.  New `WFF.eqHNu`, `WFF.eqH_nu`.
  * `Soundness` split: its lemmas are in the new `QML_v14_SoundBase` (imported by `SemEqH`), and
    `Proof.sound` imports `SemEqH`.  `Full` and `Completeness` import `Soundness`.
* *Semantics*: `Model.ev_injK` (gated by the flag, over `Frame.RelK`); `sat_inj`; `Model.one`
  satisfies it trivially.
* *Completeness*: `Canon.ev_injK`, as `Canon.ev_inj` with the rule in place of `henk_nu`.
  `completeness` holds with the box flags on.
* *Sequent metatheory*: `InjInst.move` (`SeqMap`, via `WFF.move_square` and
  `WFF.move_nuE_heq`), `InjInst.subst` (`SeqSubst`, via `WFF.move_subst`); cases in `mapH`,
  `substH`, `rereadH`, `permR`/`permL`/`cutElim`, `toND`/`toDer`.
* *Subformula*: the exception class is now **seeds** (`Hyp.Seed`: `refl`'s equations, and the
  laws' `pre`/`post`), all without relation symbols (`WFF.not_occ_eqH`, `InjInst.not_occ`).
  `Der.subformula` is still choice-free.
* *Craig*: `CraigStmt.inj` (`two`, both formulas in the first part).  `Craig.Inv` gains `all`:
  with an injectivity flag on (`ModalSys.HasInj`), `f` reaches every place.  It is kept by the
  tree-growing rules (`Craig.all_nu`, `Craig.all_back`).  `Der.craig`/`Proof.craig` take it as a
  hypothesis, which only binds when a flag is on.
* **Dia row: committed (`cbcdb61`).**
  * `InjInst.dia`: `post = x ≡ y` (`◇A`).  `pre` is `νL`'s instance at `t` of
    `□(both contents present, ≡)`, i.e. `(goto c (WFF.eqHDiaBoth x y)).move (Γ.nuE …)`.
    `WFF.eqHDiaBoth` is the consequent of `≡`'s `□`-body (`WFF.eqH_dia_both`, in `EqHDef`).
    The premise is again a `ν`-body moved along `nuE`, so the transport proofs repeat the box
    row's, with `WFF.nu_goto_imp_heq` to read the consequent off `≡`'s body.
  * `Model.cont_injK`; `sat_inj`'s dia case (presence by `Model.diaVal_some`).
  * `Canon.cont_injK`, as `Canon.pos_inj`: `WFF.diaBothAt` (`diaFact`'s consequent),
    `Proof.diaBoth_of_eq`, `WFF.goto_imp_cons`.  `completeness` holds with the dia flags on.
* **Lift rows: committed (2026-12-15).**
  * *Pairs*: `Tree.LiftK L k s t` (`QML_v14_Tree`), V13's `ModalSys.lifts` as patterns:
    `comp` = 4 on and `s → t`; `eucl` = 5 on and `t → s`; the other kinds lift nothing.
    `LiftK.succ`: `t`'s successors are `s`'s (the arrows the lift reads along are of the kind).
    The same on frames, `Frame.LiftK` (`QML_v14_Model`), with `Env.Fits.liftK`.
  * *Premise*: no lift term and no `goto t` (5's `t` is not a successor of `s`): `ν_t` taken
    at `s` directly, `ν_t ((≡'s ν-body).move liftE)`.  `Ctx.liftE` (`QML_v14_Proof`) is the
    graft sending `≡`'s new branch at the focus to `ν_t`'s, one move from the focus by
    `Ctx.liftArrow`.  `InjInst.liftB` (body `WFF.eqHNu`) and `InjInst.liftD` (body the new
    `WFF.eqHDiaNu`, `WFF.eqH_dia_nu`, `QML_v14_EqHDef`).
  * *Semantics*: `Model.ev_liftK` (same values at every successor of `v` ⇒ same) and
    `Model.cont_liftK` (same presence and contents there ⇒ same); soundness through
    `Env.along_liftE` (`QML_v14_SoundBase`).
  * *Completeness*: `Canon.ev_liftK` (`QML_v14_CanonNec`) and `Canon.cont_liftK`
    (`QML_v14_CanonPos`).  The premise holds by `henk_nu` at `t` (`nu_witness_at`, any held
    world, with `Ctx.nuE_inc_at`): a witness branch of `t` is one of the focus's, and the lift
    then `ν`'s move at `t` is `ν`'s move at the focus (`WFF.move_liftE_nuE`).  `pos_inj`'s ending
    is now the shared `Canon.pos_bad`, used by both.  `completeness` holds with every inj flag.
  * *Sequent metatheory*: `WFF.liftPre_move` (`SeqMap`), `WFF.liftPre_subst` (`SeqSubst`), and
    the `not_occ`/`hasInj` cases; the rule cases needed nothing.
  * ⚠ **Dead ends**: if `t` has no successor the premise is vacuous, so the law makes all objects
    of the type at `s` one (the lift into the empty family is injective only so).  This is what
    the law says; under D it never arises.  With a successor `u` of `t`, `inj box comp` at
    `(s, u)` gives `inj liftB comp` (and `dia` similarly): the plan's dependency, for the map
    of flags later.  The user accepts the dead-end collapse as what the law says (2026-12-15): no
    exception for it; those who want these laws will mostly want D too.

**Step 3 (5c), the onto rows as axioms: DONE (2026-12-15): box, dia, strong D, lifts.**
* ⏳ *To revisit later (user, 2026-12-15): strong D in the maps paradigm.*  Read at `𝟙`, the dia
  map is the extent map of `◇𝟙` objects (contents carry nothing; `pos_inj`).  Weak D: its
  codomain (the successors) is nonempty; strong D: its image is nonempty; naming at `𝟙` (dia
  onto, edge, at `𝟙`): it is onto — so naming at `𝟙` with D gives strong D (for the flag map).
  The injectivity partner is the dia row's inj at `𝟙` (distinct `◇𝟙` objects have disjoint
  extents).  The user's reading, D as a map out of `𝟙`: injectivity vacuous, surjectivity =
  uniqueness of `◇𝟙` objects; such a map would make a new extent (D18), as would `□φ → ◇φ`
  as a map.  Kept for now: strong D as the axiom `∃o : ◇𝟙. ◇_o ⊤`.
* *Decided (user, 2026-12-15)*: each onto row is an axiom, `∀n ∃o. fact`, not V13's `cover`
  rule (interderivable: `cover` = the axiom, then `∀L`, `∃L`).  Lift rows only at `□A`
  (`ν.@▢0 A`, any `A`) and `◇A`: in V14 a `ν`-object's values are held where it is held, so a
  general `ν.B` (e.g. `ν.base`) has no lift.  Order: box/dia rows, strong D, lift rows.
* *One law predicate*: `InjInst` is now `LawInst Γ pre post` (rule `Proof.law`/`Der.law`,
  `ModalSys.HasLaw` covers inj, onto and strong D).  An onto axiom is a law with `pre = ⊤`, so the
  proof and sequent rules, cut elimination, the subformula property (seeds) and Craig need no new
  rule cases.
* *Box row*: `WFF.ontoBox` (`QML_v14_EqHDef`): `∀n : B[t]. ∃o : ν.B. o.app t ≡ n`, the terms
  η-expansions of the slots' addresses (`Ctx.slotN`, `Ctx.slotO`).  `LawInst.ontoBox`.
  * Transport: `WFF.ontoBox_move` (`SeqMap`, by `Term.move_eta`), `WFF.ontoBox_subst`
    (`SeqSubst`, by `Term.subst_eta`); `not_occ`, `hasLaw`.
  * Semantics: `Model.Onto` (new `QML_v14_Onto`), a predicate like `Model.Closed`: for families
    of well-formed types under maps of references respecting a tree's arrows.  Soundness and the
    completeness theorems now range over closed models satisfying it (`Model.one_onto`).
    New general lemma `Term.interp_eta` (`QML_v14_SemEta`): an η-expanded address means the
    address's object (moved there: `Model.nuVal_eq`, `Model.diaVal_eq`).
  * Completeness: `Canon.onto` (new `QML_v14_CanonOnto`): the axiom at a stage holding a renamed
    copy of the type (`Tree.WfTy.map` along `Tree.PosMap`, `Ty.ren_eq_move`) holds there, so by
    the truth lemma the canonical environment satisfies it (`Model.box_of_sat`), and the
    preimages carry back (`Model.box_transfer`, `fam_ws`).
  * Committed `8091534`.
* *Dia row* DONE (2026-12-15), committed `38e8a9b`: `WFF.ontoDia` (`QML_v14_EqHDef`),
  `∀n : @t A[t]. ∃o : ◇A. goto t ◇⁰_{o.dia t} (o.dia t ≡ n.at t)` — `o`'s content lives at `t`
  (`Step.to`), so `n` is an `@t` object and the body goes to `t`; `Ctx.contO`,
  `Ctx.ontoDiaCtx`.  `LawInst.ontoDia`.
  * Transport: `WFF.ontoDia_move` (`SeqMap`, shape lemmas `Ctx.dshape`, `WFF.dshape_congr`,
    `Term.eta_dshape_heq`), `WFF.ontoDia_subst` (`SeqSubst`, `SubE.toTermT_dshape_heq`: the
    opened content's address changes under the substitution, so the terms are compared across
    contexts); `not_occ`, `hasLaw`.
  * Semantics: `Model.Onto.dia` (every content at the successor is some possible object's
    there), `Model.Onto.dia_env`; soundness by `Model.stepObj_dia`; `Model.one_onto`.
  * Completeness: `Model.dia_of_sat`, `Model.pos_transfer`, `Model.dia_transfer`; `Canon.onto`'s
    stage construction factored out as `Canon.onto_stage`, shared by both rows.
* *Strong D* DONE (2026-12-15), committed `06766ea`: `WFF.dStrong` (`QML_v14_EqHDef`),
  `∃o : ◇𝟙. ◇_o ⊤` (`Ctx.wfTy_diaUnit`), flag `DStrongW`, `LawInst.dStrong` (premise `⊤`).
  * Transport: `WFF.dStrong_congr` (shape lemma, `EqHDef`), `WFF.dStrong_move` (`SeqMap`: `▢0`
    goes to the image's new branch by `upd`), `WFF.dStrong_subst` (`SeqSubst`); `not_occ`,
    `hasLaw` (`HasLaw` already listed `DStrongW`).
  * Semantics: `Model.Onto.dStrong` (at every world some `◇𝟙` object has a nonempty extent);
    `Model.sat_dStrong` (`QML_v14_Onto`): the formula holds iff such an object exists at the
    focus's world, both ways, so it gives soundness and the canonical case at once;
    `Model.one_onto`.
  * Completeness: `Canon.onto`'s third part: the axiom at a stage holding the world, the truth
    lemma, `Model.sat_dStrong`, `env_world`.
* *Lift rows* BUILT (2026-12-15, uncommitted): four axioms, `□A` (`A.boxT := ν.@▢0 A`) and
  `◇A`, for strong 4 (comp) and strong 5 (eucl).  Each is stated **at the arrow's source**,
  since `@` reaches only along arrows: comp pairs `(s, t)` have `s → t`, eucl pairs `t → s`.
  * *Forward (comp, at `s`)*: `WFF.ontoLiftB`
    `∀n : @t □A. ∃o : □A. ν_t. goto ▢0 ((o.app ▢0).at ▢0 ≡ ((n.at t).app ▢0).at ▢0)` and
    `WFF.ontoLiftD` `∀n : @t ◇A. ∃o : ◇A. ν_t. goto ▢0 (◇⁰o' ⊤ ∨ ◇⁰n' ⊤ → ◇⁰o' ◇⁰n' (o' ≡ n'))`
    (`o' := o.dia ▢0`, `n' := (n.at t).dia ▢0`), in `QML_v14_Proof` (they need
    `Ctx.liftArrow`).  The comparison is of contents at each successor `u` of `t` (one of the
    focus's by `LiftK.succ`), where both live.
  * *Backward (eucl, at `t`)*: `WFF.ontoLiftBE` `∀n : □A. ∃o : @s □A. □(((o.at s).app ▢0).at ▢0
    ≡ (n.app ▢0).at ▢0)` and `WFF.ontoLiftDE` likewise; `Ctx.liftArrowE` (`s` sees the focus's
    new branch, Euclidean).  `LawInst.ontoLiftB/D` (`onto … .comp`) and `ontoLiftBE/DE`
    (`onto … .eucl`).
  * Transport: shape lemmas `Ctx.lshape`/`ldshape` with `WFF.lshape_congr`, `ldshape_congr`,
    `Term.eta_lshape_heq`, `eta_ldshape_heq` (`SeqMap`), `SubE.toTermT_lshape_heq`,
    `toTermT_ldshape_heq` (`SeqSubst`), shared by all four; `WFF.ontoLift*_move`, `_subst`.
  * Semantics: `Model.Onto.liftB`, `liftD`, `liftBE`, `liftDE`, stated with the axiom's own
    hypotheses (a lift pair in `V`'s tree and both types well formed: `□A` at `t` does not follow
    from `□A` at `s`, so the canonical model needs it).  Meaning lemmas
    `Model.sat_ontoLift*` (iff, giving soundness and the canonical cases), `…_env` forms,
    transfer lemmas.  `Model.stepObj_app_eq` moved from `CanonClosed` to `SemTyping`.
  * Completeness: four new parts of `Canon.onto` (stage by `onto_stage` at kind `edge`).
  * Clean-up recorded: the four meaning lemmas and canonical cases are parallel copies
    (`docs/v12-cleanup.md`).
* Next: Craig for the strong systems (§7.2k), then the flag-dependency map (§7.2l).

### 7.2k Craig for the strong systems (2026-12-15)

**Status: proven, with one side condition.**  Every strong law is a `LawInst` (the four
injectivity rows, the onto box/dia rows at every kind, strong D, the four lift rows).  All of
them go through the one rule `law`, and `CraigStmt.law` treats them alike: a law's formulas
contain no relation symbols (`LawInst.not_occ`), so they join either part.  So `Der.craig` and
`Proof.craig` hold for every `ModalSys`, with no flag excluded, on one condition: with
`ModalSys.HasLaw` (an `inj` or `onto` flag, or `DStrongW`), the focus must reach every place of
the context's tree.  Axioms: propext, Classical.choice, Quot.sound.
* The condition matters for writable contexts with a nontrivial tree and the focus below the
  root, in systems where the root is not reached (no B).  Presentedness is structural in V14:
  every writable context counts, so this is a real restriction.

**The interpolant's form.**  One formula at a *reading place* `f`, not a tree of interpolants
(one per node).  `CraigStmt C f` is general in `f`: the hypotheses lie anywhere on the tree,
reached from `f`, and the interpolant reaches them by `goto` chains, `ν` and `at` types.  The end
theorems take `f` to be the context's focus.

**Paper pass: removing the condition (2026-12-15).**
* *Where it is used.*  Only in the law case: an instance may stand at any place `q` of the tree,
  and the invariant needs `q` reached from `f`.
* *What lives at an unreached place `q`.*  Nothing from the end sequent: formulas reach `q` only
  from law instances (and trivial `t = t`), and formulas move only along arrows, so they never
  pass from a reached place to `q`.  They reach the reached part only along an arrow `q → p` with
  `p` reached.  Such arrows exist already in K: `q` the parent of `f`.  Under 4, any ancestor.
* *Two channels into the reached part.*
  * (i) **Objects at `q`.**  Context constants at `q` are harmless: the interpolant may name their
    visible addresses, as in the weak systems.  **Eigen roots at `q`** come from the `∃` of an
    onto axiom or of strong D, opened by `∃L` at `q`.  A formula at a reached `p` can mention one
    through `o.at p`, `(o.app p).at p` or `o.dia p`.  The interpolant at `f` cannot quantify over
    an object at `q`.  This is the serious case.  The only rescue on record (§7.2h, the strong 4
    check) quantifies `o`'s visible content instead.  It needs two lemmas with no precedent:
    pruning, and address renaming on cut-free derivations.  It is unchecked for the `◇A` rows,
    the lifts and 5.
  * (ii) **Crossings at `q`** (an identity, or `repl`, between the two parts at `q`).  Both sides
    are born from laws.  The law case puts `pre` in one part and `post` in the other, so this is
    not excluded by itself.
* *Injectivity only* (no onto, no strong D): the laws' formulas are `≡` facts with no object
  quantifier, so channel (i) brings no eigen roots.  Only (ii) remains; plausibly removable by
  a pruning or one-part argument.  Unchecked.
* *Places with no arrow path into the reached part* (another component, or no arrow to a
  reached place): a pruning lemma would delete them.  New, but simple in kind.
* *A located variant.*  Reading at a place that reaches every place gives an interpolant there
  with no condition, in every system.  It is a tree-sequent statement
  (`Δ₁ ⇒ χ@r, Θ₁` and `χ@r, Δ₂ ⇒ Θ₂`), not a formula at the focus.  For the tree's root to
  qualify, trees must be prefix-closed.  `Tree.Good` does not require that, so it is not
  structural now.
* **Verdict.**  For the onto rows, strong D and the lifts the difficulty is serious: channel (i)
  carries real information from unreached places, and the rescue is unprecedented and partly
  unchecked.  **Decided (user, 2026-12-15): the restriction stays, for every strong system**
  (injectivity-only included).  Removing it (injectivity only, or the located variant) is not
  planned.
* Docstrings of `Der.craig`/`Proof.craig` state the scope (2026-12-15, uncommitted).

### 7.2l The flag-dependency map (2026-12-15, paper)

Written up in `docs/writeup-notes.md` §11.  Summary:
* Weak: T gives D; B and 4 give 5; B and 5 give 4; T and 5 give B and 4; strong D gives D.
* Kinds (revised with §7.2m): the edge row gives the loop and converse rows (value pairs are arrows);
  under B, conv = edge.  The comp/eucl value rows are gone.
* Injectivity backwards: D with `inj box edge` gives the `□A` lift rows' injectivity (`inj box
  comp`/`eucl`); the `◇A` lift rows are independent.
* Surjectivity forwards: T and 4 with `onto dia loop` and `onto dia comp` (the lift) give naming
  (`onto dia edge`); T and 5 with `onto dia eucl` likewise; for `□A` types only, the same with the
  box rows.
* Strong D from naming (edge with D), from strong T◇ (loop with T), from B's row (conv with B and
  D); not from the lift rows.
* **Open:**
  * *(Resolved, §7.2m.)*  Lift pairs stay gated by 4/5, as every strong law is gated by its axiom.
  * The forward argument needs types well formed at both ends.  *(Holds in S4/S5: `Tree.WfTy.dia_far`,
    `box_far`, 2026-12-24.)*
  * None of this is checked in Lean.  Semantic lemmas over `Model.Onto` would confirm the
    implications, and completeness turns them into derivability.

*Barcan forms (2026-12-15, paper):* write-up §12.  Converse Barcan forms are K-theorems; the Barcan forms are
K's onto row (both halves); strong B is Barcan under B; in S4/S5 strong T with a strong lift gives it.

### 7.2m Strong laws indexed by axiom (decided and built 2026-12-15)

* *Why.*  The value rows were indexed by arrow patterns (the shape of the arrows, whichever axiom made them),
  the lift rows by the 4/5 flags.  Lifts cannot be pattern-based: "every successor of `t` is one of `s`'s" is
  not stable as the tree grows, unless a flagged rule supplies the new arrows.  So the coherent choice is
  the write-up §1 table: each strong law strengthens one weak axiom's map and is gated by that axiom, as the
  weak laws are.
* *Decided (user, 2026-12-15).*  Adopt it; drop the compound rows (value maps along composite/Euclidean
  arrows).
* *Built.*
  * `Map` = {box, dia} (no `liftB`/`liftD`).  `onto m k`/`inj m k`: axiom `k`'s `m`-half map.
  * `Tree.ArrowK`/`Frame.RelK` are the value pairs: edge any arrow; loop `T ∧ p = q ∧ Arrow p p`; conv
    `B ∧ Arrow p q ∧ Arrow q p`; comp and eucl none.  `LiftK` unchanged (already gated by 4/5).
  * The lift rows read the `box`/`dia` flags at comp/eucl (`LawInst.liftB/liftD`, `ontoLift*`;
    `Model.ev_liftK`, `cont_liftK`, `Model.Onto.lift*`).
  * Strong D needs D (`LawInst.dStrong hD hs`, `Model.Onto.dStrong`).
  * Everything builds; no sorry; CHOICE-OK; `completeness`, `Canon.onto`, `Proof.craig` keep their axioms.
* *Consequence.*  With T and 5 on and 4 off, strong 4 is not available: it strengthens axiom 4, so switch 4
  on (no cost at the weak level, since T and 5 give 4).

### 7.2n Spike: carriers keyed by syntax over worlds (2026-12-20)

*Question (user, 2026-12-20, from the parent-closure clean-up):* the canonical chain's isolated
positions (`QML_v14_HenkinIso`) exist only so that distinct types have distinct meanings
(`Canon.csem_inj`: families `W → SemTy W` told apart at a world new to the stage).  Why not key
carriers by the syntactic type, as V13 did (`Nec : VarType → W → Type`)?
* *Why V14 has functions:* its types mention positions (`@p A`, `▢0` in bodies), which a model
  cannot see; resolution to worlds was coded with the binders as functions
  (`SemTy.nu w (F : W → SemTy W)`), first over the successors (for the `◇⁰_y B` types, dropped),
  then over all worlds (§7.2g's fix).  Nothing about products: a product's objects are pairs either
  way.
* *The alternative:* `STy W`, `Ty` with worlds in place of positions and bound indices kept
  (first-order binders); `Dom w (nu B) = Nec w B`, `ev : Nec w B → (v) → R w v → Dom w (B.open_ 0 v)`,
  `cont : Pos w A → (v) → ext → Dom v (A.open_ 0 v)`; no formation world recorded (`Dom w` gives
  it); a bound reference outside every binder is junk (read at the current world, as `Env.ρ₀`).
* *Spike* (`docs/spikes/SemTyFO.lean`, compiles against `QML_v14_Supp`, no sorry): the definitions
  (`STy`, `Frame'.Dom`, `Model'`'s `ev`/`cont`); `ofTyK` (resolution under `k` binders) and
  ⭐`ofTy_open` (opening commutes with resolution: `Env.semTy_inst`'s counterpart, a propositional
  equation as now, so no new casts); ⭐`ofTy_inj`: resolution is injective on supported types as
  soon as the map is injective on positions: **no fresh worlds**; the 2026-12-14 counterexample's
  `ν.base`, `ν.unit` are distinct carriers at every world.
* *Inventory* (2026-12-20):
  * every family in the development is a resolved type (`Env.semTy`, `SemTy.ofTy`, `csem`): none
    is built otherwise, so the change is mechanical: `G v` becomes `B.open_ 0 v`, `funext` on
    families becomes syntax equality;
  * mentions per file: `Onto` 137, `BarcanSem` 63, `Comb` 51, `Export` 50, `Model` 49, `FlagMap`
    35, `Soundness` 33, `GenConst` 32, the canonical files about 120, the other semantic files
    about 200; `Env.semTy` and `SemTy.ofTy` (duplicates, `Env.semTy_ofTy`) become one;
  * `ConsFO`'s full carriers (`FDom`, recursion through `G PUnit.unit`) become recursion on the
    body itself (one world: opening changes nothing `FDom` reads) plus a lemma
    `FDom (B.open_ k v) = FDom B`, so its `ev` is a cast;
  * `stepObj`'s `.app`/`.dia` read the object's world instead of the recorded one; an object's
    world now matters for `ν`/`◇` types (it did only for base types and products); watch `Obj`
    comparisons (`Obj.as`);
  * removed: `QML_v14_HenkinIso` (142 lines: `addIso`, `Cons.addIso`, `Tree.Moves.fold`), the
    fresh-world half of `QML_v14_CanonTy` (`Grow.Fresh`, `RefMap.cons_fresh`), `fresh_pos`, the
    `H.fresh` arguments of `csem_inj` (9 uses); the canonical frame keys carriers by `STy` (the
    subtype `{B // ofTyK ws₀ 1 B = B'}` has one element by `ofTy_inj`);
  * then parent closure can be a field of `Tree.Good` (clean-up list), if no other construction
    breaks it.
* *Estimate:* one to two sessions.  Logic and theorem statements unchanged.  **Open: for the user.**
* **Done (2026-12-20, uncommitted at the time of writing; user: "make a start on it").**  Strict
  build clean (90 targets, no sorry, no choice in the proof library); web tests pass.
  * `SemTy` (`QML_v14_Model`): `base | unit | prod | nu B | at v S | atB i S | dia A`, bodies
    first-order (`atB i` a bound world; `Dom w (atB i S) = Dom w S` is junk).  `SemTy.inst k v`
    opens a body; `ofTyK ws k` resolves under `k` binders (`atRef`), `ofTy ws` outside them;
    `ofTyK_one_inst`.  `Env.semTy ρ A = ofTy (η.wsem ρ) A` and `Env.semB ρ B = ofTyK (η.wsem ρ) 1 B`
    (abbrevs: one notion, no duplicate); `Env.sem` takes no world.
  * `Frame.Nec w B`, `Pos w A` keyed by the body; `ev : Nec w B → (v) → R w v → Dom w (B.inst 0 v)`,
    `cont : … → Dom v (A.inst 0 v)`.  `stepObj`'s `.app`/`.dia` read the object's own world.
  * The lift rows' bodies are `.at (.bnd 0) A` (`ofTyK ws 1` of it is `.atB 0 _`), so the transfer
    lemmas read `Dom w ((.atB 0 F).inst 0 u) = Dom u …` definitionally.
  * Canonical model: `csem g T = ofTy (ws₀ g) T`, `csemB g B = ofTyK (ws₀ g) 1 B`; `csem_inj`,
    `csemB_inj` with no fresh worlds; the frame's carriers are `Σ B : {B // csemB g B = F}, …`.
    Removed: `QML_v14_HenkinIso` (`addIso`, `Cons.addIso`, `Tree.Moves.fold`), `Stage.iso`,
    `fresh_pos`, `Henk.fresh`, `CanonTy`'s fresh-world half.  The chain is `process` alone.
  * Many family-transfer proofs became `rfl` (two environments with the same worlds give the same
    `semB`); `ConsFO`'s `FDom` recurses on the body with `FDom_inst`.
  * **Then parent closure** (clean-up list): `Tree.Good` has `root : L.Has []` and
    `parent : ∀ b p, L.Has (b :: p) → L.Has p`.  Only three constructions needed anything:
    `Tree.Good.add` takes the parent of the new position (`addB`, `addF`, `View.addChild` give it),
    `Ctx.root`, and the export's builders (`Ctx.ofPos/ofEnt/ofTy/ofTO` take `hc : PosClosed ps`,
    proved by `decide`; the web exporter emits it; `QML_v14_WebExamples` regenerated).  So every
    writable context's tree is reached from the root.  The Craig restriction (focus reaching every
    place, §7.2k) is unchanged: closure gives the root, not the focus.

### 7.2o The relation to flat K (plan §8 item 10; begun 2026-12-21)

*Decided (user, 2026-12-21):* the semantic route, as `ConsModal`: no flat proof rules; a flat
formula is valid under direct Kripke clauses iff its translation is a theorem.  The flat language
has V12's types.  Design (file `QML_v14_ConsFlat`):

* **Types** `FTy`: `base`, `unit`, `prod A B`, `box A` (necessary objects), `dia A` (possible
  objects).  Translated: `box A` as `A.boxT` (`ν.@▢0 A`), the rest alike.  Closed: no positions.
* **Paths** `FPath`: `root n` (named variables), `fst`, `snd`, `box p` (a necessary object's
  content inside `□`), `dia p` (a possible object's content inside `◇_x`).  A **view**
  `FCtx := FPath → Option FTy` types its own paths (`root`, `box`, `dia`); projections are
  computed.  `□`'s view: `box q` for each `q : box A` outside (V12's `boxIn`); `◇_x`'s view:
  `dia x` and the `box q` (V12's `diaIn`).  Quantifiers bind `root n`, shadowing allowed, so the
  semantics needs no substitution.
* **Formulas** `FForm σ Γ` (intrinsic): atoms and `=` on base terms (paths and function symbols),
  `⊥`, `→`, `∧`, `∨`, `∀n:A`, `∃n:A`, `□`, `◇_x`.
* **Semantics** directly in the logic's models (no second model class): an assignment sends the
  view's paths to objects; `□φ` at `w`: at every successor `v`, with `box q` sent to `q`'s value
  applied at `v` and read there (`appObj`, `atObj`); `◇_x φ` at `w`: at some `v` where `x` is
  present, with `dia x` sent to its content there (`diaObj`).
* **Translation** along an embedding (each path of the view an address of the context, typed by
  the translated type): `□φ` as `WFF.box`, `box q` as `(e q).app c .at c`; `◇_x φ` as
  `WFF.dia (◇⁰_{(e x).dia c} φ')`; `∀` as `WFF.all` with `root n` at the new slot.
* **Results**: the translation lemma (`sat η (tr φ) ↔ holds …`), then, by soundness and
  completeness, `FForm.proves_iff`: a closed flat formula is a theorem at the root iff it holds at
  every world of every model of the flags (full, the strong laws).  ⚠ The model class is the
  logic's own (fullness included); a flat semantics on arbitrary frames would need ConsModal's
  second direction (every flat model a full model) and is left as a possible follow-up.

*Done (2026-12-21), `QML_v14_ConsFlat`, sorry-free, every flag:* the translation lemma
`FForm.sat_tr` (any view, any embedding, an assignment matching the environment), then at the
root (`FCtx.empty`, `FEmb.empty`, `FForm.trRoot`): `FForm.holds_of_proof` (soundness, any
universe), `FForm.proof_of_valid` (completeness, closed models being full) and
`FForm.proves_iff`; `FForm.proof_K` as the first example.  The ◇_x clause is `WFF.diaX`, i.e.
`¬□¬` around `◇⁰` of `x`'s content at the new branch, so the possible object's presence is the
`opn` conjunct.  Possible follow-ups: the flat semantics on arbitrary frames (above), and
examples with `◇_x` (they need a weakening of flat formulas from `□`'s view into `◇_x`'s).

### 7.2p Linear trees for K, D, T and 4 (plan §8 item 10; scoping, 2026-12-21)

*Aim (user, 2026-12-21):* the statement about **proofs**, not only formulas: for these systems a
judgment at a linear context (the tree a path) has a proof all of whose contexts are linear.

* **Why the rules alone don't stay linear.**  `ν`-intro and `D_open` add a branch at any `m`; at
  an `m` that already has a child `a`, the tree branches.  Example: hypotheses `◇p → □q` at `m`
  and `p` at `a`, goal `□(q ∨ r)` at `m`: `◇p` at `m` uses `a` (no new branch), but going inside
  `□` at `m` adds a sibling of `a`.  The linear proof derives `□q → □(q ∨ r)` in the tree cut
  at `m` and brings it back by `use`.  So the hypotheses at `a` do not simply drop out (naive
  separation fails: `□q` needs both sides); what crosses is a formula at `m`.
* **The linear calculus** (to state): the logic's rules, with `ν`-intro and `D_open` at `m`
  allowed only where `m` is the top (or: first cutting the tree at `m` and dropping the
  hypotheses above it, V13's stacked `□`-intro).  Target: for the weak systems without B and 5,
  at a linear context, `Proof ↔ LinProof`.
* **Routes.**  (1) Completeness of the linear calculus by a canonical model on stacks (the V14
  Henkin machinery restricted to linear trees; known path, V13 did stacks; large).  (2) A
  location interpolant at the branching node: Maehara on cut-free sequent proofs (the Craig
  machinery), the interpolant placed at the path rather than sharing symbols; gives a proof
  transformation.  To check on paper first.
* *Open:* which strong laws, if any, are covered (weak only first).

**Paper check (2026-12-21).**

1. *The statement needs the stacked fragment.*  Unrestricted it is false: at `m` with child `a`,
   `ν(goto new ⊤ ∧ goto a q)` follows from `q` at `a` (a successor exists), but its only proof
   introduces `ν` at `m`, a sibling of `a`.  A `ν` whose body (focus staying) sees an existing
   successor is inherently branching.  Fragment: every `ν` is a box (`ν (goto new …)` at the
   focus), every `goto` the box's; `◇_x`'s opening is at the new branch.  This is the stacked
   language's image, so the write-up's sentence is about it anyway.  In the fragment a formula
   at `p` mentions only the path below `p` and branches it makes itself (no arrows to siblings
   without B and 5).
2. *Route (2), interpolation at the branching node: not recommended.*  Set-up: the first `νR`
   at a non-top `m` (premise height `h-1`), split the premise's formulas by region (A = the old
   chain above `m`, B = the new branch, P = the path, shared), interpolant at P, cut at the
   linear context, recurse on the two sides (heights `≤ h-1`, contexts `C−B` and `C−A`, both
   linear).  Two obstructions: (a) shared P formulas break Maehara at two-premise rules (with
   `◇p → □q` at `m` neither `θ₁ ∨ θ₂` nor `θ₁ ∧ θ₂` works), so each P formula must be given a
   side; (b) then a P box on side 2 instantiated into A (`νL` at `a`) makes the interpolant
   mention `a`; lifting it to `m` (`◇θ`) makes side 2 rerun at a fresh sibling, which branches
   again, and no measure is in sight.  Tree interpolants (V13's `TreeItp`) might repair it;
   research risk.
3. *Route (1), a canonical model of stacks: recommended.*  Linear consistency (`LinProof`).
   Worlds: a stack with a theory complete for the stack's language; Lindenbaum on a stack needs
   no branch (`∃` and `◇⁰` witnesses are entries and openings; `¬ν` is left to successors);
   successors: the stack plus a top layer with `¬ψ` (consistent by `ν`-intro at the top) or
   with nothing (D, by `D_open` at the top); the world at a lower place is the truncation (its
   theory the restriction, still complete).  Built layer by layer, a place's theory is complete
   before anything branches above it, which is exactly what the one-tree Henkin construction
   (decisions interleaved with branching) cannot give.  Truth lemma for the fragment only (the
   `ν` case uses that the body sees only the new branch).  Reuse: the canonical objects and
   frame are keyed to the one-tree limit (`g.World`, `Henk`); how much carries over depends on
   how much of `Henk` is used for non-fragment formulas.  Estimate 3–6k lines (the completeness
   chain is ~6k).

**Decided (user, 2026-12-21).**
* *Existence, not transformation*: the theorem's use is to tell someone looking for a proof that
  they may restrict attention to proofs over linear trees.  Statement: for B and 5 off, a judgment
  at a linear context in the stacked fragment has a proof iff it has one all of whose contexts
  are linear.
* *Every strong law in scope* (B and 5 being off: those of K, T, D and 4, onto and inj).  The
  precedent: V13's stacked phase, commit `a9aa90e` (2026-12-03), complete for T, D, 4 and all
  their strong forms, strong 4 included (`exists_request`: a world answers its children's
  requests while being built; `exists_worlds`: a judgment's layers completed together; ~2.9k
  lines in `Henkin`, `World`, `Cover`, `Canon*`).  Strong 4's expected failure is Craig's, not
  completeness's.  The injective rows are new since V13 and need a check.
* *Add-on to check*: whether cut elimination (`QML_v14_SeqCut`) keeps trees linear; if so,
  linear proofs can be taken cut-free, and by the subformula property all their formulas in the
  fragment.
* Route (1), with `a9aa90e` as the template.  Next: a reading pass over it and V14's `Henk` and
  canonical files, for what carries over and a firmer estimate.

**Reading pass (2026-12-21).**
* *Route (1) reuses less than hoped.*  V14's canonical model is one limit tree: `Henk g S` over
  `Holds g S` (tree proofs at stages), worlds its positions, objects terms at `g.cx n w`
  (`CanonObj` … `CanonClosed`, ~5k lines, keyed to `g`).  A stack-built theory cannot feed `Henk`
  (its consistency for tree proofs is the theorem itself), and a linear `Holds` is undefined for
  formulas and objects spanning two children (pairs of `@a A` and `@b A` terms, which `Full`
  still needs).  So stack worlds need their own objects, V13-style (`a9aa90e`), redone for V14's
  types: 5–8k lines.
* *Route (3), new: from cut-free derivations.*  Existence lets us start from a cut-free
  derivation (`NDSeq`, `SeqCut`); by the subformula property every formula is in the fragment, so
  none mentions both the old chain A above `m` and the new branch `b`.  (a) **Separated form**,
  by induction on height, no pairwise permutations: a derivation of `S + B` (B the formulas
  mentioning `b`'s region) becomes non-`b` rules on `S` first, then derivations using only
  `b`-rules (principal mentioning `b`'s region, incl. `νL` from path boxes into it), or `S`
  alone is derivable; a `b`-rule's premises are combined by running one premise's non-`b` part,
  then the other's (weakened), then the rule.  Then above each `νR`/`serial` only its own region
  is used, so on each branch of the derivation the created nodes form a chain.  (b)
  **Strengthening**: a derivation none of whose formulas mentions A rebuilt over the tree without
  A.  Missing: `Der.Raw.map` needs a total map of trees, and A has no image (merging it into `b`'s
  chain branches it).  Needs WFF strengthening by support (nothing like it exists; the
  Craig gap of `docs/v12-cleanup.md` §5 is a different, V13-specific problem).  (c) Linear ND: `SeqND`'s translation,
  each `νR` premise at the cut-down tree brought back by `use`.  (d) To check: terms of stacked
  types at a place mention no existing successor (a pair would show `@a A` in its type; `app a`
  without `at a` has type `@a A`), and the law rule's instances (one chain each).  Estimate 4–6k;
  the result is cut-free.

**Route (3) checked (2026-12-21).**
* *(d) holds on paper.*  Terms are introduction forms (`var` of base type at the focus, `func`,
  `unit`, `pair`, `nutm`, `atm`, `diatm`); `atm t` needs a move from its own focus, `nutm` and
  `diatm` bodies sit at their own frozen branch, and a base address landing at `p` cannot pass
  through a successor (K, D, 4: moves go up).  So a term of a stacked type (no free positions) at
  `p` mentions only the path below `p` and its own frozen branches; induction on terms.  Law
  instances: one arrow or lift chain each, so each lies in one region.
* *(a) holds on paper*, with bookkeeping: a rule acts on its principal formula **as read on the
  whole tree** (`Hyp.Reads`), so what a non-`b` rule above `νR(b)` adds is typed over a tree that
  already has `b`; moving the rule below `νR(b)` needs those formulas (and its terms) without `b`.
* *(b) strengthening is needed twice, and is the crux*: removing a region nothing mentions, (i)
  `b` from the non-`b` rules moved below `νR(b)`, (ii) the old chain A from the `b`-only part.
  Starting from a root formula (packing the judgment) removes (ii) only.  `Der.Raw.map` cannot
  do it (total maps of trees; a removed region has no image unless T gives a loop).  Needed:
  support of terms and formulas by positions, and their preimage under the inclusion of the
  tree without the region (`WfTy`'s cofinite bodies must be re-established on the smaller tree,
  where the removed positions become fresh); then derivations by induction.
* *Revised estimate*: strengthening 1.5–2.5k, separated form 1.5–2.5k, linear ND 0.5–1k, the
  term lemma 0.3k: 4–6.5k.  The risk is concentrated in strengthening (intrinsically typed
  formulas rebuilt over a smaller tree).  Suggested go/no-go: a strengthening spike for terms and
  formulas first.

**Strengthening spike (2026-12-21): go.**  `QML/QML_v14_Strengthen.lean` (~680 lines, compiles,
no sorry; not in `TOP14`).  B and 5 off throughout (then arrows only go up: `Tree.Arrow.suffix`).
* *Trees.*  `Tree.Shrink R L L'`: `L'` is `L` without a region `R` (entries kept off `R`, none
  dropped into `R`; `R` closed upwards and fresh in `L'`).  Positions (`Has`, `Free`), entries,
  openings, `Ref`, `Wit` and arrows transfer back for addresses avoiding `R`; `add` and `modify`
  preserve the relation.
* *Types and `Good`.*  The one real snag: `Tree.Good.shrink` needs `WfTy` on the smaller tree, and
  `WfTy`'s cofinite bodies (`nu_of_bd`/`dia_of_bd`) need the smaller tree `Good`, which is what is
  being proved.  Broken with **skeletons**: `WfTy` reads only positions, so the proof goes
  through `Tree.skel L'` (the positions with empty layers), which is `Good` for free
  (`Tree.PosShrink`, `Tree.WfTy.shrink'`).
* *Terms and formulas.*  `Term.Within R`/`WFF.Within R` (addresses, `@`-targets, quantified and
  content types, `ν`/`goto`/opened places avoid `R`); `Term.shrink`, `WFF.shrink` rebuild them
  over the smaller view or context, with casts at `nutm`/`diatm` exactly as `Term.move`'s.
  Contexts: `Ctx.Shrink` asks for the **same next slot** (`sd`), so binder names agree; `nu`,
  `goto`, `openW` and `bind` preserve it.
* *Shrinking undone by weakening.*  `Term.move_shrink`: weakening `Term.shrink t` back along the
  identity gives `t` (`HEq`; mutual with `Func`, generalised over the target view and a map
  equal to the identity, so the `ν`/`◇` cases go through `upd`).  With `Term.move`'s existing
  commuting lemmas this should give shrink's commuting lemmas (instantiation, readings) by
  injectivity of the weakening, rather than proving each again.
* *Not done.*  The term lemma (d) (`Within` from the type and focus), the formula-level
  `move_shrink`, injectivity of weakening, and strengthening of `Der.Raw` (rule by rule, the
  readings `Hyp.Reads` and the law instances).  Then the separated form and linear ND.
* *Estimate.*  Unchanged at 4–6.5k overall; strengthening's remaining part ~1–2k (mostly the
  derivation induction).  The risk has moved from "can intrinsically typed syntax be rebuilt
  over a smaller tree" (yes, moderate friction) to the derivation layer.

**Build, first session (2026-12-21, user: "start on it").**
* *A vacuity bug in the spike, fixed.*  `Tree.Shrink`/`PosShrink` asked the region to be closed
  upwards over all positions (`up`) **and** within the finite tree (`sub`): together only the
  empty region.  `sub` is now `rooted` (each position of the region extends one of the tree's in
  it), adding a branch takes "outside the region" explicitly (`PosShrink.not_child`), and a
  non-vacuity `example` (removing `[1]` from a two-branch tree) is in the file.  Everything still
  compiles, so the spike's verdict stands.
* *Done:* `WFF.move_shrink` (and `Rel.move_shrink`): weakening a shrunk formula gives it back.
* *Separated form: a termination gap.*  Combining a two-premise `b`-rule's premises runs one
  premise's non-`b` part above the other's leaves; when both create a branch at the same `m'`
  (e.g. a `◇` on the left at `m'` in each), the combination branches at `m'` afresh.  So the
  non-`b` part handed back to the recursion can have new branching nodes, and no measure is in
  sight short of labelling rule instances by their original depth (a multiset order).  Not
  formalisable cheaply.
* *Alternative: packing (the formula interpretation of tree sequents, as for nested sequents).*
  A sequent over any tree is read as one formula at the root: at each place, its entries `∀`,
  its openings `◇⁰`, then (left formulas → right formulas ∨ a box per child).  Its proofs need
  only linear contexts (into a box: `ν`-intro at the top).  Then every rule is an implication
  between packed formulas with a linear ND proof, by a generic "deep" lemma (descend along the
  rule's place, carrying the places' left formulas) plus a local fact at the place; induction
  on the cut-free derivation is plain structural, with no reordering and no strengthening of
  derivations.  At a linear end sequent the packed formula unpacks along the path.  Needs: the
  fragment (every formula, its top `goto`s stripped, mentions only the path to its place: via the
  subformula property), formula strengthening (done), an entry → slot abstraction (an ordinary
  substitution: `Subst.Ok` asks only positions, declarations and openings; `WFF.subst_subst`
  composes), the packed contexts (actual positions, a box's branch renamed by a move), the deep
  lemmas, the rules' local facts.  Estimate 4.5–7k; the risk is the packed formula's dependent
  definition.  A proven path (Brünnler's and Poggiolesi's formula interpretations).

**Packing, design pass (2026-12-22, user: "get back to the work on linear contexts").**
* *A simplification.*  The packed contexts keep the tree's own branch numbers: a box for the child
  `c = b :: p` is `ν_p goto c (…)` formed at the packed context with its next branch set to `b`
  (good when branch numbers grow along paths, an invariant of trees grown by the rules from a
  one-place context), then weakened along `Inc` (which ignores the next branch).  So a hypothesis
  enters the packed formula as its reading on the tree, strengthened to the path (`WFF.shrink`)
  and weakened: no renaming, no substitution.  The one substitution is the abstraction of a
  place's new entries into the `∀`s' slots (`instFresh`'s inverse, round trip by `subst_subst`).
* *Two-premise rules are free*: the body at a place is `⋀ left → ⋁ right ∨ boxes`, and every rule
  that changes only formulas at one place follows from one generic lemma plus the rule's local
  soundness (`left, ¬right ⊢ ⋁ᵢ (newleftᵢ ∧ ¬newrightᵢ)`), linear because it never leaves the
  place's packed context.  Rules that change the tree (`∀R`, `∃L`, `◇⁰L/R`, `νR`, `serial`) and
  `νL` into a child need their own local facts.
* ⚠ *Slots: a real restriction for linear contexts (Stage B).*  All contexts of a proof share the
  next bound name (`use` needs `Inc`), so a proof cannot cut the tree down past a slot above the
  cut.  Counterexample: context root (slot 0) → `[0]` (slot 1), focus `[0]`; hypothesis
  `¬□(q ∨ ¬q)` at the root; goal `⊥`.  Every proof needs `□(q ∨ ¬q)` at the root, so a `ν` at the
  root (a sibling of `[0]`) or a `use` from the root alone (next bound name 1 ≠ 2): no linear
  proof.  An artefact of naming slots by depth.  Stage B (hypotheses at places of a linear
  context) needs every slot at the root.
* *Stage A first*: judgments at a one-place context (theorems, hypotheses at the root).  Then
  `Pack(end sequent) = ⋀H → φ`, no unpacking, and no slot problem.
* *The fragment, made precise.*  Not only formulas: **types**.  An address may carry a dangling
  `app` parameter: with `r : ν.ν.@▢0 base` held at `a`, `r.app s .app p .at p` is a base address
  at `p` that mentions `s`, a sibling of `p`.  So the plan's term lemma (d) needs **stacked types**
  (`Ty.Stk`: base, unit, products, `□A = ν.@▢0 A`, `◇A` with `A` not reading the extent): with
  stacked roots every address is a chain of moves, and every term at `p` mentions only `p`'s path
  and its own frozen branches.  The fragment: stacked roots in the context, stacked quantified
  types, `ν`s that are boxes.  Entries made by `∀R`/`∃L` are then stacked too.
* ⚠ *Strong laws break the derivation-based routes* (packing and the separated form alike):
  1. Laws at **composite pairs** under 4 (K's rows at any arrow, the `comp` lifts): a formula at
     `p` about a grandchild `t`.  A formula interpretation has no place for it (at focus `p` with
     `t` present means outside `c`'s quantifiers, where `t`'s pack cannot be).  Only a packing
     anchored at the root with `@t` types (which needs 4 itself) would fit: a second development.
  2. Laws at **unstacked types** (`ontoBox` at any `B`): `∃o : ν.B` makes an entry `o` at `p`, and
     with `B = ν.@▢0 base` the address `o.app s .app c .at c` lets later instantiations mention a
     sibling `s` of `c`.  The derivation is given, so its instances can't be chosen.
  Adjacent pairs (K's rows with 4 off, T's loops, D's rows) avoid 1 but not 2.
* *Proposal (to the user)*: the weak systems (K, D, T, 4 and their combinations, B and 5 off) by
  packing, Stage A then Stage B; the strong laws later by route (1), the canonical model of stacks
  (V13's `exists_request`; the onto rows at unstacked types to be checked), or left out.

**Stage A, build (2026-12-22, user: weak systems first).**
* *Done.*  `QML_v14_LinFrag` (stacked types `Ty.Stk`, stacked roots, stacked formulas
  `WFF.Stk`, regions; a term of a stacked type at `p` and a stacked formula avoid every region
  off `p`'s path: `Term.within_of`, `WFF.within_of`), `QML_v14_LinShrink` (shrinking undoes
  weakening, so weakening is injective on formulas that avoid a region: `WFF.shrink_wk`,
  `WFF.wk_inj_of_shrink`), `QML_v14_EtaFresh` (below).  All compile, no sorry; not in `TOP14`.
* *An obstacle, removed.*  The sequent calculus's `∀R`/`∃L` instantiate at the η-expanded fresh
  root (`instEta`), natural deduction's `∀`-intro at the fresh root (`instFresh`); the bridge
  `Proof.Raw.instEta_iff` goes through Leibniz, whose proofs leave the linear contexts.  Now
  `WFF.instEta_eq_instFresh`: the two are literally equal (`QML_v14_EtaFresh`: agreeing
  substitutions give the same formula, `WFF.subst_obs`; the η-expanded address agrees with the
  address along every chain of steps, `SubE.obsAt_eta`).
* *Packing, made relational and mirrored.*  `Packs C Δ Θ P φ` (with `Boxes`): at the place
  `P.focus`, `∀` for each of `C`'s further entries there (the premise at `P.addEntry`, through
  `instFresh`), then `□⁰ y` (`¬◇⁰ y ¬`) for each further opening, then the body
  `⋀ ls → ⋁ rs ∨ ⋁ boxes`; a leaf `y : WFF P` is tied to a hypothesis `x` of the place (its top
  `goto`s stripped) by weakening, `y.wk = x` read on `C`; a box for the child `b :: q` is
  `(ν_q goto (b :: q) ψ).wk` from `P` with its next branch set to `b`, so inside it positions are
  the tree's own.  The main induction (on the cut-free derivation) proves *every* packing of the
  conclusion linearly from *some* packing of each premise, and the premise's packing is built
  from the conclusion's: the same structure, with the rule's new leaves obtained by inverting
  the principal formula's weakening (its components, its instance at a strengthened term, its
  move along `νL`'s arrow).  So no packing is ever computed from scratch except the end
  sequent's (one place: the formulas themselves), and **formula strengthening, uniqueness of
  leaves, and the invariants on branch numbers and on the order of openings are not needed**;
  only terms are strengthened (`allL`, `exR`, `refl`, `repl`), which needs stacked roots and
  stacked formulas.  Two general lemmas remain: the abstraction of an entry into a slot
  (`instFresh`'s inverse, for the premise's `∀`s, by `subst_subst`) and the descent (mirror along
  the path to the rule's place, the places' left formulas carried as hypotheses, used at a
  deeper focus `l` through the tree refocused at their place and `goto l`: `ν`-elimination along
  the tree's arrow there, which covers K's children, T's loops and 4's descendants).
* *Files planned.*  `LinPack` (the relation, `Packs.mono`), `LinND` (linear proofs and their
  combinators), `LinAbs`, `LinDescent`, `LinRules` (each rule's local fact), `LinMain`.
* *Built (2026-12-22, uncommitted, no sorry).*  `LinKit` (weakening through `◇⁰`, `□⁰` intro and
  elim, `∀` at the fresh entry `LinPr.inst_fresh`, hypotheses discharged, packed boxes monotone
  `LinPr.pbox_mono`), `LinAbs` (`WFF.abstract`), `LinDescent` (`descent`: n-ary premises
  `Sq`/`PremOK`/`Mirror`/`LocalOK`; induction on the distance to the rule's place, the stages at a
  place by structural recursion; `Tree.kids` made duplicate-free so the path's child is unique;
  `Packs.opn` asks the opening to be at the focus; `PathOK C P`: linear, focus on top, layers
  above it `C`'s), `LinPath` (`C`'s tree shrinks to the packed path off `OffPath`;
  `WFF.wk_inj_path`, `Term.toPath`), `LinLeaf` (leaves inverted), `LinRules` (`Claim`,
  `Claim.step`, `localOK_same`: the local fact for rules on the same tree), `LinProp` (claims
  for ∧, ∨, → on both sides, ⊥L, ⊤R, gotoL/R, identity on atoms).  Left: νL, νR, D, ◇⁰L/R,
  ∀/∃ both sides, refl, repl; then `LinMain` (the induction, the invariants: hypotheses in the
  tree, stacked roots, stacked strips; the end sequent's packing).
* ⭐**Stage A done (2026-12-22, uncommitted, no sorry).**  Further files: `LinNu` (`Claim.nuL`;
  formulas and terms moved to the path, `WFF.toPath`, `Emb.exists_of_stk`, `Emb.inj_stk`),
  `LinBranch` (`Claim.branch`, `Claim.serial`, `Claim.nuR`), `LinGrow` (a packing weakened to a
  packed context grown at its focus packs the grown sequent: `Packs.grow`, `Grow`), `LinQuant`
  (`Claim.grow`; `Claim.allR`, `exL`, `opnL`, `opnR`), `LinInst` (`Claim.allL`, `exR`, `refl`,
  `repl`: terms strengthened to the path), `LinMain`: the invariants `Inv` (hypotheses in the
  tree, stacked roots, stacked strips), ⭐`Der.Raw.claim` (every packing of a cut-free
  derivation's end sequent has a linear proof; induction on the derivation; `law` excluded by
  `NoLaws`, cut by `k = false`), and ⭐`Proof.Raw.linear` / `Proof.linear_hyps` /
  `Proof.linear`: B and 5 off, no strong laws; `Γ`'s tree only its root, the focus there,
  stacked roots; the hypotheses and the goal stacked; then `Proof σ Γ (H.map HypAt.here) φ`
  gives `LinPr Γ (H.map ⟨Γ, ·⟩) φ`, a proof all of whose contexts are linear.  Restrictions, all
  real: the stacked fragment (`WFF.Stk`: `ν` only as a box at the focus, no other `goto`,
  openings at the focus, stacked quantified types; `Tree.StkRoots`), a one-place context.  Not in
  `TOP14`.  Next: Stage B (hypotheses at places of a linear context; slots all at the root,
  above).
* ⭐**Stage B done (2026-12-22, uncommitted, no sorry).**  `LinUnpack`: a packing proved at the
  root unpacks at the sequent's own places (⭐`Packs.unpack` / `Boxes.unpack`, mutual: with `¬φ`
  among the hypotheses, `⊥` at `Γ` refocused at each place on the path; `∀` at the place's
  entries, `LinPr.all_at`; `□⁰` at its openings, `LinPr.boxW_at`; leaves from the hypotheses,
  `LinPr.strip_on`; boxes along the tree's arrow, `LinPr.pbox_at`; `⊥` moved down by
  `bot_elim`).  `LinExist`: the end sequent's packing exists (⭐`Packs.exists_root`): the root's
  packed context is the tree's entries at `[]` alone (`Ctx.rootCtx`, good by `Tree.Good.shrink`),
  and each place is packed in stages: its entries in order (`Packs.exists_ent`, the body
  abstracted by `WFF.abstract`), its openings in order (`Packs.exists_opn`, the witness cut down
  to the path by `Tree.Shrink.wit`), then the body (`Packs.exists_body`, leaves by
  `Emb.exists_of_stk`, the child's box by induction on the height left, `ChildOK.of_height`).
  ⭐⭐⭐`Proof.Raw.linear_tree` / `Proof.linear_tree`: B and 5 off, no strong laws; then
  `Proof σ Γ H φ` gives `LinPr Γ (H.map HypAt.toHyp) φ` with the focus anywhere.  Restrictions,
  all real (`ExOK`): `Γ`'s tree linear with stacked roots; the hypotheses and the goal stacked
  (hypotheses: their strips); `Tree.SlotsAtRoot` (bound slots only in root entries of the tree's
  list); `Tree.Incr` (branch numbers increase along the path: a box is `□` with the next branch
  set to the child's number; an isomorphism-invariance theorem renumbering branches would remove
  it); `Tree.OpenOrd` (each opening off the root is a possible content with only the earlier
  openings at its place; not every `Ctx` has it, though contexts built by the rules from a
  one-place context should, since `◇⁰` opens only what is already a possible content: unproved).
  Stage A is the case of a one-place tree with the focus at the root.  `14/LinExist` is in
  `TOP14`.  Not yet: the strong laws (`law` in `Der.Raw.claim`), B and 5.

### 7.3 Terms' values: operations, with a Henkin fallback

Goal (user): term-free models, with the carriers closed under operations, as V13's `Comb`/`Frame.Ops`, for K's term
formers (mapping inside a family, pairing, the unit, constant families for objects held at another world, the `◇`
versions), each with its evaluation law.
* ⚠ *The difficulty, seen in advance.*  A term of ν-type denotes a family that depends on the bound world uniformly
  (one term, the world a parameter).  Operations indexed by arbitrary families of combinators would be stronger
  than terms need: they would make carriers closed under non-uniform choices, which the canonical model (terms)
  cannot meet.  So the combinators would have to bind world parameters, which is close to reproducing terms.
* **Fallback (agreed):** the model structure stays term-free, and fullness ("every term's family lies in its
  carrier") is a condition, stated after terms.  Soundness is proved for full models.  The canonical model is full
  by construction.  Try the operations first; fall back if they grow heavy.

### 7.2q Normal natural deduction (plan §8 item 11; plan, 2026-12-22)

*Goal.*  Every proof has a **normal** one, with the subformula property, obtained from the cut-free
sequent calculus rule by rule (`docs/v12-metatheory-todo.md` §9 item 11), not by reductions on
proofs: global `⊥` and `use` make a direct normalisation hard, and existence is what the write-up
needs.  Today `QML_v14_SeqND` translates a derivation into natural deduction by reductio, cutting
each left rule's formula in through `use`; its images are full of detours.

*1. The notion: normal proofs as their own type* (intercalation style, as Prawitz's normal form
read off the typing; normality structural, not a predicate).  Two judgments, mutually inductive:
* `Ne Γ H φ`, *neutral* (built: `Neutral.Raw`): a hypothesis (`ax`, along an inclusion) or
  reflexivity, under eliminations along their major premises: `∧E₁/₂`, `→E` (minor premise
  normal), `∀E`, `νE`, `gotoE`, `=E` on atoms (minor premise normal), `law` (premise normal), and
  `use` with neutral supplies (weakening, `Neutral.Raw.weakTo`; §7 below).
* `Nm Γ H φ`, *normal* (built: `Normal.Raw`): a neutral proof; the introductions (`⊤`, `∧`, `∨₁/₂`, `→`, `∀`, `∃`, `=`,
  `ν`, `goto`, `◇⁰`); and the eliminations with an arbitrary conclusion, whose major premise is
  neutral: `∨E`, `∃E`, `◇⁰E`, `⊥E` (global, as `bot_elim`); and `D_open`.
* So no introduction is a major premise (no maximal formula) and no `∨E`/`∃E`/`◇⁰E` conclusion is
  one (no maximal segment): the full normal form, permutative conversions included.  `use` occurs
  only as weakening.  `Nm.toProof`/`Ne.toProof` forget into `Proof.Raw`, rule by rule.
* Classical logic: **reductio** in the normal judgment, `raa : Nm Γ (⟨Γ, ¬φ⟩ :: H) ⊥ → Nm Γ H φ`
  (into `Proof.Raw` as `Proof.Raw.raa`, through `lem`), on any `φ`; being normal, its conclusion is
  never a major premise (no classical detour, below).  The translation applies it only to
  subformulas of the end sequent.  *(Revised 2026-12-22 after the literature, below: first
  planned as excluded middle, a neutral head used by `∨E`, which would put `φ ∨ ¬φ`, not a
  subformula, into the proofs.)*

*2. Structural tools.*
* `addHyps` (more hypotheses) for both judgments.
* **Substitution of neutral proofs for hypotheses** (`Nm.subst`, `Ne.subst`): given, for each
  hypothesis, a neutral proof of it at its own context, replace each occurrence (an `ax` along an
  inclusion) by that proof weakened (`use`) to the occurrence's context.  A neutral head replaced by
  a neutral proof stays neutral, so no detour arises (plain structural recursion, no hereditary
  substitution).  Mirrors `Supply`/`use` (`QML_v14_Derived`).
* Weakening is a rule of the normal calculus, not proved admissible: admissibility would repeat
  `QML_v14_SeqMap`'s map of derivations (about 1 500 lines) for both judgments.

*3. The translation*, `Der.Raw σ false C Δ Θ → Nm C (Δ ++ ¬Θ) ⊥`, rule by rule as `SeqND`
(its placement helpers `readAx`, `posTree`, `closeRead`, `reR`, the global `⊥`, redone for `Nm`):
* identity, `⊥L`, `⊤R`: neutral (`¬y` applied to `x`; `⊥`; `¬⊤` applied to `⊤I`);
* left rules: `∧L`, `∀L`, `νL`, `gotoL`, `refl`, `repl` and `law`'s left premise substitute an
  elimination on the hypothesis read for the premise's new hypotheses; `∨L`, `∃L`, `◇⁰L` and
  `serial` are the general eliminations, the hypothesis their major premise; `→L` takes its minor
  premise by reductio (below);
* right rules on `θ` (hypothesis `¬θ`): `¬θ` applied to `θ`'s introduction, each premise formula
  `φ` supplied by reductio, `raa p`, `p` the premise's proof of `⊥` from `¬φ`: a normal proof in
  von Plato and Siders' shape (eliminations down to `⊥`, reductio, introductions);
* reductio only at immediate subformulas (instances included) of principal formulas, so a
  translated proof has the **subformula property** in the classical form: every formula a
  subformula of the end sequent, the negation of one, or `⊥`.

*4. Results.*
* ⭐`Proof.normal`: every `Proof σ Γ H φ` has a normal proof: cut elimination
  (`Proof.cutFreeD`, through `Proof.Raw.toDerD`), the translation, then reductio on `φ`.
  Computable throughout (`cutFreeD` and the translation are `def`s): a normaliser by sequents,
  checkable by `#eval` on the web examples.
* The subformula property, for the translated proofs (every formula in them a subformula, in
  `Subformula`'s sense, of the end sequent or a negation of one); stated as a predicate on `Nm`, or
  through the formulas reductio is applied to.
* Later, optional: linear normal proofs (the linear-trees theorem's `LinPr`, §7.2p, with this).

*5. The literature (checked 2026-12-22) and the decisions.*
* *How the classical rule is usually handled* (survey: Guerrieri and Naibo, "Postponement of raa
  and Glivenko's theorem, revisited", arXiv 1710.08854, §2, read in full text):
  * Prawitz (1965): the fragment `⊥, ∧, →, ∀` (`∨`, `∃` defined), reductio reduced to atomic
    conclusions, then intuitionistic normalisation.  The atomic restriction is tied to dropping
    `∨` and `∃`.
  * Statman (1974): the full language, with restricted `∨`/`∃`-eliminations.
  * Stålmarck (1991, JSL 56): the full language, no restrictions, reductio on any formula; normal =
    no maximum formula, *classical detours* included (a reductio whose conclusion is the major
    premise of an elimination), removed by pushing reductio down; permutative conversions for
    `∨`, `∃`.
  * von Plato and Siders (2012, RSL 5): the full language, no restrictions, general eliminations;
    normal = every major premise of an elimination is an assumption; reductio on any formula,
    separating the elimination part from the introduction part; subformula property.  Their
    abstract says the result also covers classical modal logic.
  * Seldin (1986): reductio postponed to one final step (Glivenko as a corollary).
* *For this logic:* `∨`, `∃`, `◇⁰` and `D_open` are primitive with eliminations of arbitrary
  conclusion, so Prawitz's atomic restriction is not available; the common practice for the full
  language is Stålmarck's and von Plato–Siders': **reductio on arbitrary formulas, no classical
  detours, the subformula property up to negations and `⊥`**.  The `Ne`/`Nm` typing gives that
  normal form directly (reductio is in `Nm`, so never a major premise; `∨E`/`∃E` conclusions
  likewise, so no maximal segments), and the translation from cut-free sequents gives normal
  proofs without reductions (as Negri and von Plato do for the intuitionistic case).
* *Settled by this:* (a) reductio on arbitrary formulas (subformulas in the translation), not
  excluded middle and not atoms only; (b) β-normal, not η-long (η-long needs the atomic
  restriction); (c) no normalisation by reductions.
* *Unchecked:* labelled modal natural deduction (Basin, Matthews and Viganò, 1996–98; Simpson's
  thesis, 1994), the nearest precedent for a `⊥` that moves between places and for reductio at
  a place; their reports could not be read here.

*6. Size.*  Types and embedding 200–300 lines; `addHyps`, substitution, weakening 300–500; the
translation 600–1 000 (`SeqND` is 326, but its left rules are single cuts); results 200–400.  Two to
three sessions.  Risks: inclusions composing at substitution leaves (`WFF.wk_wk`), the readings at
places of the tree (reuse `SeqND`'s helpers), and the public form over `HypAt`.

*7. Status.*
* **Step 1, the types and the embedding: done** (2026-12-22, `QML_v14_Normal`, in `TOP14` and the
  constructive check): `Neutral.Raw`, `Normal.Raw` (mutual), `…toProof` into `Proof.Raw`,
  `…addHyps`, `Neutral.Raw.hyp`/`weakTo`, the public `Proof.Normal` (over `HypAt`), and two
  examples (`φ → φ`; excluded middle as reductio then introductions).  Choices made in the build:
  * weakening is `Neutral.Raw.use`, `Proof.Raw.use` with **neutral supplies**, not a bare `wk`: a
    bare `wk` needs the hypotheses within the smaller context, which `addHyps` cannot keep, and the
    supplies are where substitution will act (a substitution put off; a neutral proof for a
    hypothesis keeps the proof neutral);
  * **reflexivity is a neutral head** (an axiom: equations are atoms), so substituting it for `refl`'s
    new hypothesis keeps neutrality; replacement (`eq_elim`) is on atoms only (`WFF.IsAtom`, as
    `repl`), its minor premise normal, its conclusion neutral;
  * **reductio is global**, as `⊥`: `raa (hL : Γ'.tree = Γ.tree) : Normal.Raw σ Γ' (⟨Γ, ¬φ⟩ :: H) ⊥ →
    Normal.Raw σ Γ H φ`, for the translation's readings at places of the tree; `⊥E` keeps a neutral
    major premise;
  * the strong laws in `Neutral.Raw`, the premise normal (an axiom `pre → post` under `→E`).
* **Step 2, substitution: done** (2026-12-22, same module).  The supply is not "a proof at the
  hypothesis's own context" (as first planned) but `NSupply C H x`: a neutral proof of `x` at
  **every context that includes `x`'s own and whose tree contains `C`'s** (`C` the sequent's
  context; `subst` carries `C.In Γ` under the binders).  So the occurrence case is a lookup, and
  `Proof.Raw.relocate`'s step (a hypothesis replaced by its reading on `C`'s tree, for `∨L`, `∨R`,
  `→R`) is a supply (`NSupply.relocate`), as is a proof at the hypothesis's own context
  (`NSupply.ofLocal`, weakened by `use`).  New hypotheses under binders stand for themselves
  (`NSubst.cons`, deciding equality of hypotheses as `Hyps.ImgD.cons`).  `Normal.Raw.discharge`.
* **Steps 3 and 4a, the translation and normalisation: done** (2026-12-22, `QML_v14_NormalSeq`, in
  `TOP14` in place of `QML_v14_Normal`, and the constructive check): `Der.Raw.toNormal`, rule for rule
  as `SeqND`'s `toND`, its helpers redone (`readAx`, `close`, `closeRead`, `posOn`, `posTree`,
  `relocate`; supplies `NSupply.ofOn`, `ofBase`, `ofLocal`); ⭐`Proof.normalD` (computable),
  `Proof.normal`, `Proof.normal_iff`.  Against `toND`:
  * `∨R` by **reductio twice** (the second premise formula refuted after the first is introduced),
    not excluded middle twice: no `φ ∨ ¬φ`;
  * `⊥` at another place of the same tree after `∨E`, `∃E`, `◇⁰E` (whose conclusions are at their
    own place) comes over by **reductio with nothing to discharge** (`exfalsoAt`: ex falso on a
    normal premise, the vacuous case of reductio, as in von Plato and Siders); `⊥E` itself keeps a
    neutral premise;
  * `gotoR` needs no `use`: the weakened `goto` and the context agree definitionally.
  * `#eval` runs it on the web examples (`Proof.normalD` then a node count; scratch check,
    2026-12-22): Ex0–Ex23 normalise (normal proofs of 12–50 nodes, each within a minute or two
    with the imports); Ex24 (the first possible-object example, `◇ₓE`) hits the interpreter's
    recursion limit, and with a 400 MB thread stack did not finish in 15 minutes; Ex25–Ex32 not
    run.  *Found and fixed (2026-12-22):* the time went into **redundant rule applications** in
    cut elimination.  The rules keep their principal formula, so `andL` can split a conjunction
    whose parts are there already; a weakening (`Der.Raw.mapHD`) put such steps into a context
    holding the parts, and the next cut copied them again: 2, 32, 64, 256 `andL`s, all but one
    redundant, doubling at each of the ~40 chained cuts of Ex24.  ⭐`Der.Raw.mapHD` now drops a
    rule whose premise adds only formulas whose images are there already, mapping the premise with
    them sent to those (`Hyps.ImgD.consIn`; every rule that adds formulas on the same tree, each
    premise of a two-premise rule separately; no new definitions downstream, the height bound
    kept).  Now all 33 examples normalise (12–63 nodes, at most 4.4 s each, Ex24 in 1 s);
    Ex0–Ex23's normal proofs are as before.  Left: `Hyps.ImgD` is a chain of closures, each lookup
    deciding equality of hypotheses down the chain (quadratic in the height; harmless now that
    heights stay small).
* **Step 4b, the subformula property: done** (2026-12-22, `QML_v14_NormalSub`, in `TOP14` in place of
  `QML_v14_NormalSeq`; metatheory, outside the constructive check, as `QML_v14_Subformula`).
  `Neutral.Raw.AllP P`/`Normal.Raw.AllP P`: every formula of the proof (each subproof's conclusion,
  supplies included) satisfies `P`; kept by `addHyps`, casts and substitution (a supply needs `P`
  only where its hypothesis occurs: `Normal.Raw.allP_subst`).  `NGood Δ Θ`: a subformula up to
  instances of the sequent or of a seed (`SubOf`), `⊥`, or the negation of one.
  ⭐`Der.Raw.toNormal_good`, ⭐`Proof.normal_subformula` (every formula of `p.normalD` is `NGood` for
  the hypotheses and the conclusion), and `Proof.normal_occ` (every relation symbol of the normal
  proof occurs in a hypothesis or the conclusion).  The seeds are as for the sequents: reflexivity's
  equations and the strong laws' formulas.
* *Left, optional:* linear normal proofs (§7.2p's `LinPr` with this; not wanted, user
  2026-12-22).

### 7.2r The frozen rule abolished (user, 2026-12-24; built 2026-12-25)

* **The rule.**  A term's own branch (`nutm`'s, `diatm`'s) was a *frozen* layer: no B converse and
  no Euclidean step left it (`Tree.Free` premises on `Tree.Arrow.symm`/`eucl`), so nothing at an
  arbitrary world could reach back into the world it was read from.  Contexts were thawed, so the
  rule bit only inside terms, and only under B and 5.
* **Why it goes.**  It blocked well-formed, intended types: under B, `ν_c. @▢0 ι` at the term's
  own branch (the constant family `□@0 c`, a necessary object whose value at each successor is the
  base world's `c`), and in HOML the instances of comprehension whose body mentions the base world.
  The experiment (branch `try/thaw`, 6068c90) dropped the two premises: every check passed
  (soundness, completeness, `CanonClosed`, cut elimination, Craig, normalisation, linear trees,
  the choice checks), and the only proofs that changed were ones that had discharged the premise.
* **Built.**  The machinery is deleted, not just switched off: `Layer.frozen`, `Tree.Free`,
  `Layer.new`'s argument, `Tree.add`'s flag (`L.add p`), the `∀ f` in `WfTy.nu`/`WfTy.dia`, the
  `free` components of `Sk`, `Layer.Le`, `Layer.Moves`, `Tree.PosMap`, `TreeMap`, `View.Body`,
  `Tree.PosShrink`, `Ctx.thawed` (a context is now a view: `structure Ctx extends View`, no fields
  of its own), `Tree.le_add_thaw` (a term's body enters the formula along `Tree.Le.refl`),
  `View.child_free`, `Tree.Arrow.map`'s and `LiftK.succ`'s freeness premises, and
  `Tree.Le.add_into`'s (it takes `Has`).  The web checker and exporter follow (`View.frozen`,
  the composer's new-frozen-child option and the hollow nodes are gone; legacy saved files with a
  `frozen` key still load).
* **Consequence.**  Under B and 5 more types are well formed, so the logic proves more there (the
  new instances are sound: the semantics never used the rule).  Every metatheorem is unchanged in
  statement.
* **Clean-up left** (`docs/v12-cleanup.md`): merge `Ctx` into `View` (about 1,700 `toView`s);
  `Term.wkTo` along `Tree.Le.refl` can become the identity.  Both done (§7.2t; the second the
  same day: `≡` at `ν.B` uses the bodies as they stand).

### 7.2s `Proof.Raw` retired: one natural deduction type (user, 2026-12-24; built 2026-12-25)

* **The change.**  As in HOML's port: natural deduction is one type, `Pf σ B p hp H φ`
  (`QML_v14_Proof`), a proof at the place `p` of a board `B` from hypotheses at places of the same
  board (`HypOn`); `Proof σ Γ H φ` is `Pf` at a context's board and focus.  `Proof.Raw` (each
  hypothesis at its own context, §8 item 8) is deleted; so are its rules and lemmas.
* **Hypotheses at their own contexts** remain the metatheory's working form (Henkin stages, the
  sequents' translations).  They are read onto a board: ⭐`Proof.Img σ Γ H φ hin`
  (`QML_v14_ProofImg`) is `Pf` at `Γ`'s board from `Hyps.img H hin`, `hin : HypsIn H Γ` the proof
  that they lie within `Γ`'s tree.  The readings depend on the board alone (`Ctx.InB`,
  `Hyp.imgB`, `QML_v14_HypImg`), so refocusing is the identity.  `Proof.Img` is an abbreviation,
  so every `Pf` rule applies; its wrappers mirror the old raw rules: leaves take `hin` as an
  auto-parameter (`hyps_in`), the other rules a bare `{hin}`, the premises' readings computed
  (`hin.cons`, `hin.inc`, `hin.base`).  ⊥ across the tree (`bot_elim`, `cutAt`) needs only the
  same tree: the proof is carried to the other context's board by `Pf.up`, so no side condition on
  `bd` appears.  `Proof.toImg`/`Proof.Img.toProof` go between the two forms.
* **Ported**: Derived, EqH, Leibniz and the ≡ laws, Barcan, Limit, Henkin, HenkinChain, the
  canonical model, Soundness (`Pf.sound`, by induction on `Pf`, as HOML), SeqSound
  (`Proof.Img.sound`), SeqND (`toND` into `Proof.Img`), NDSeq (`Pf.toDerD`, `Proof.Img.toDerD`),
  SeqCut, Completeness, USubst, GenConst, CraigMain; normal proofs (`Normal.Raw.toImg`,
  `Proof.Img.normalD`); the linear trees (`Pf.Lin`, every board linear; `LinPr Γ H φ` = the tree
  linear and, for every reading, a linear `Proof.Img`; the combinators keep their statements);
  the web export (`Proof.Img.reseat`/`rehome`; each exported line is a `Proof.Img` whose reading
  is a theorem of its own, `rN : HypsIn [hs] c`, passed to every rule as `hin`).
* **Still internal, by design**: `Der.Raw` (the tree sequents, hypotheses at their own contexts;
  `Der` over `HypAt` is public) and `Normal.Raw`/`Neutral.Raw` (normal proofs as their own types;
  `Proof.Normal` over `HypAt` is public).  They are separate calculi, not copies of natural
  deduction; moving them onto boards is recorded in `docs/v12-cleanup.md`.
* **Lean lesson.**  An implicit `hin` inside a premise's type is not assigned by unification
  (proof irrelevance settles `Hyps.img H ?hin =?= Hyps.img H h` without assigning), so callers
  pass `(hin := …)`; an auto-parameter given as `_` becomes an ordinary metavariable.

### 7.2t `View` and `Ctx` one type (user, 2026-12-25; built 2026-12-25)

With the frozen rule gone (§7.2r) a context had no field of its own (`structure Ctx extends
View`), so the two are merged: **one structure, `Ctx`** (tree, branch number, focus, goodness,
the focus held), where terms and formulas both live; `View` is gone (user's choice of name).
* **Why one namespace, not `abbrev Ctx := View`.**  Lean's dot notation finds `Ctx.*` names only
  on terms whose type is written `Ctx`, so with an alias `(Γ.openW y hy).Moves` (an operation
  returning `View`) silently meant `View.Moves`.  One type with one namespace leaves every name
  one meaning.
* **The three notions that differed** were renamed on the old `View` side before the merge, while
  the types were still apart (so Lean flagged every use precisely): `View.bind` (a slot at a
  given depth) → `Ctx.bindAt` (`Ctx.bind` is it at the next slot name, `sd`); `View.Moves`
  (focus and tree) → `Ctx.MovesT` (`Ctx.Moves` extends it with the next slot name);
  `View.Shrink` → `Ctx.ShrinkT` (`Ctx.Shrink` extends it likewise; until the clean-up of
  2026-12-25 both held it in a field `view`; `Subst.OnC`, which held `Subst.On` so, is now
  `Subst.On` itself).
* **Restatements dropped**: the old `Ctx` copies of `newAt`, `openW`, `addEntry`, `nextEntry`,
  `newRoot`, `not_hasRoot_newRoot`, `entry_addEntry(_cases)`, `le_addEntry`, `openW_congr`, the
  `Countable`/`DecidableEq` instances, and `Ctx.atP` (now `Ctx.at`; `Ctx.In.atP` became
  `Ctx.In.refocus`).  About 1,450 `toView`s gone.  The formers' names stay as aliases with a
  formula-facing reading: `Ctx.nu` (= `addChild`), `Ctx.goto` (= `at`), `Ctx.bind` (= `bindAt`
  at `sd`).
* **Lean lesson.**  Inside `namespace Ctx` (and in declarations named `Ctx.*`) a bare `Ty` now
  means `Ctx.Ty` (the addresses visible at the focus), so the type of types is written `V14.Ty`
  there, as the old `View` code already did.  Proof arguments that unification used to fill
  through a pair's `.fst` (`Ctx.arrow_nu _ _ _`, `Ctx.entry_addEntry _ _ _`) are now given
  (four sites, CanonNec and CanonTruth).
* **Web export**: `Term σ cN` (no `.toView`), `Ctx.wfTy_*`, `Ctx.diaBody`.  Checked: `qbuild
  --strict`, the web tests, WebExamples and FlatExamples rebuilt.

### 7.2u Strong laws and restrictions: the collapses, options A–C (2026-12-25, paper)

Found while starting HOML's C5 (expressivity in strong S5).  On paper; the user found the
arguments convincing and wants no Lean check of them.  Write-up §15.
* **Uniform injectivity collapses.**  The inj rows hold at every type.
  1. *`◇𝟙`, and through it every type.*  Inj ◇ at `𝟙` makes distinct `◇𝟙` objects disjoint
     (§8 item 3's note).  `diatm p ⟨⟩` is `p`'s extent as a `◇𝟙` object (D18: terms keep
     extents), so possible objects present at a common successor are coextensive.  With naming
     at `𝟙` a world's successors split into cells, every extent one cell.
  2. *Products.*  Inj ◇ at `ι` and a pair object `o` with content `(a, b)` at `v` (from naming at
     `ι × ι` or anywhere else): its projections (`diatm o` on `o`'s content's `fst`, `snd`) have
     `o`'s extent and contents `a`, `b`, so they are `a`'s and `b`'s possible objects, and
     compresent individuals are coextensive.  A pair lives where both components are; its
     projections are restrictions, which strict injectivity forbids.
  3. *Relational types (HOML only).*  Inj □ at `⟨𝟙⟩`, on `ν.λ_. φ` and `ν.λ_. ⊤`, gives
     `◇φ → □φ` (Alt1) for `φ` at the branch; at the loop (T), `φ → □φ` (Triv); inj ◇ at `⟨𝟙⟩`:
     what holds at one world of an extent holds throughout it.  These are the propositional
     principles read at the type of propositions (propositions as objects).  With propositions
     as types injectivity says nothing (write-up §10).
  So strong S5 with naming and injectivity (HOML's C5 system, decided 2026-12-23) has possible
  individuals bound to cells and, in HOML, worlds within a cell that nothing tells apart.
* **Fibres.**  The fibre of the content map at a successor `v` over `x`: the possible objects
  present at `v` with content `x`.  Naming: nonempty.  Strict injectivity: at most one.
  *Coherence*: pairwise compatible (they agree wherever both are present).  *Gluing*: directed
  (any two have a common extension).  With possible objects ordered by restriction, "directed"
  is the analogue of "at most one"; gluing asserts existence but sits on the injective side.
* **Three maps at K's value pairs.**  Value at `v` (`ν.A` to `A` at `v`): onto □ (comprehension),
  inj □.  Content at `v` (`◇A` to `A` at `v`): naming; inj ◇ or gluing.  Restriction (`ν.A` to
  `◇A`, `n` restricted to an extent: strength `ν.A × ◇B → ◇(A × B)` at `B = 𝟙`, a term):
  its surjectivity is **extension**, `∀p:◇A ∃n:ν.A. □_p(n's value ≡ p°)` (new; propositional
  shadow `◇p → □p`; with naming it gives onto □); its injectivity follows from inj □.
  Coherence's dual for necessary objects is inj □ itself: total sections that share one value
  are equal.
* **Classically.**  Inj □ is the necessity of identity and distinctness with rigid variables;
  coherence is its varying-domain form, `x = y → □(Ex ∧ Ey → x = y)`.  Classical models have
  strict injectivity and pairing together because a classical pair's projections are the
  individuals themselves: the extent belongs to the individual (option C).
* **Options.**
  * (A) Strict injectivity at the non-product types only (`ι`, `ν.B`, `◇A`, `@t A`; not `×`,
    `𝟙`, `⟨·⟩`).  A possible pair is a couple: that its components share their extent is a
    theorem.  Pairing cannot link individuals whose extents differ.  User: not out of the window.
  * (B) Gluing (injective side), pairing (surjective side, up to restriction) and naming.
    Gluing: `◇(◇⁰_a ◇⁰_b (a° ≡ b°)) → ∃c. □_a ◇⁰_c (a° ≡ c°) ∧ □_b ◇⁰_c (b° ≡ c°)`; it implies
    coherence.  Pairing: `◇(◇⁰_p ◇⁰_q ⊤) → ∃o:◇(A × B). □(◇⁰_p ⊤ ∧ ◇⁰_q ⊤ → ◇⁰_o ⊤) ∧
    □_o ◇⁰_p ◇⁰_q (o° ≡ (p°, q°))`, surjectivity of the map read off `◇(p ∧ q) → ◇p ∧ ◇q` onto
    the compresent pairs.  With naming, possible objects modulo coinciding (chained) behave as
    classical individuals, and counts modulo them are the necessitist's.  Sums, if added, would
    need restrictions too.  **The user leans to B (2026-12-25).**
  * (C) Projections take their component's own extent: the classical picture, but it gives up
    D18.  Rejected.
  * Whatever the choice, the relational types (HOML) get their own flags: strong laws indexed by
    kind of type (user: more flags are fine, ad hoc restrictions are not).
* **Types** (user, 2026-12-25).  Finite products and the modalities; no sums, zero or
  exponentials.  Coherent as it is; products kept for their expressive gain.  `□`/`◇` are not
  the analogues of `∀`/`∃` (dependent products and pairs would be).  HOML's relational types
  serve the debate it intervenes in, not the nicest logic; a modal type theory on this pattern
  with sums, exponentials and inductive types is a possible follow-up project.
* **Step 3 (user, 2026-12-25): B's laws as rows, on paper.**  Work list item 12.
  * *Only `◇` gets new rows.*  For necessary objects (total sections) gluing is injectivity (a
    common extension of two is equal to both) and pairing is a bijection by terms
    (`ν.(A × B) ≅ ν.A × ν.B`).  So two new tables beside `onto` and `inj`:
    `glue : Kind → Bool`, `pair : Kind → Bool`, each gated by its axiom, as `inj .dia k`.
  * *Kinds: the value pairs (`edge`, `loop`, `conv`) and `ser`; lift rows add nothing*
    (paper check of the lifts, user's request, 2026-12-25).  A lift pair `(w, v)`
    (`Frame.LiftK`: 4's is `w R v`, 5's is `v R w`; either way `R(v) ⊆ R(w)`) has the
    restriction map `Pos_w → Pos_v`, `p ↦ p` on `R(v)` (4: `w` the focus, `v = t`; 5: `w = s`,
    `v` the focus).
    * *Gluing.*  The ordered reading of "the fibres of the restriction map are directed": `x`,
      `y` held at `w` whose restrictions coincide somewhere, at `u ∈ R(v)`, have a common
      extension at `w`.  That is K's row at `w` along `w → u`, and the tree has the arrow:
      opening `u` by `ν` at `t` (4) or at the focus (5), `Tree.Arrow`'s closure gives
      `focus → u` (4, `trans`) or `s → u` (5, `eucl` from `focus → s`, `focus → u`); for 5 the
      row is used at `Γ.goto s`.  So lift rows would only be K's rows restricted to the lift's
      successors: a weakening, not a law with a map of its own.  The other reading, fibres over
      *equal* restrictions, has a case over the empty restriction (`x`, `y` both absent from
      `R(v)`) that would make any two such objects coherent; the up-to-restriction reading
      drops it.
    * *Pairing* (nullary included) is about the product map, not the lifts; objects compresent
      at `u ∈ R(v)` pair by K's row at `w` along the same arrow.
    * *Found on the way: strict lift injectivity has the same empty case.*  `cont_liftK` /
      `ev_liftK` at a 4-pair `(w, t)` with `R(t) = ∅` (possible in K4, KD4 without T) make all
      possible (necessary) objects held at `w` of each type equal: with naming (comprehension)
      every successor of `w` then has at most one object of each type.  At 5's pairs `R(v)`
      contains `s`, so 5 is not affected; nor is anything with T.  It belongs with the
      collapses above (strict injectivity's, not B's).
  * *Form: axioms (premise `⊤`), mirroring `WFF.injDia` and `WFF.ontoDia`* (every strong law an
    axiom; the K/T/B inj rows are rules only for historical reasons).  One new formula
    builder, `o ⊑ c` ("`c` extends `o`"): `ν.goto(◇⁰_o ⊤ → ◇⁰_o ◇⁰_c (o° ≡ c°))`, the half of
    `WFF.eqHDiaNu` with one presence implying the other (`eqHDiaBoth` as its consequent).  At an
    arrow `focus → t` of kind `k`:
    * `glueDia`: `∀o o' : ◇A. goto t ◇⁰_{o.dia t} ◇⁰_{o'.dia t} (o.dia t ≡ o'.dia t) →
      ∃c : ◇A. o ⊑ c ∧ o' ⊑ c` (`injDia`'s premise; conclusion `∃c` for `o ≡ o'`);
    * `pairDia`: `∀o : ◇A ∀o' : ◇B. goto t ◇⁰_{o.dia t} ◇⁰_{o'.dia t} ⊤ → ∃c : ◇(A × B).
      ν.goto((◇⁰_o ⊤ ∧ ◇⁰_{o'} ⊤ ↔ ◇⁰_c ⊤) ∧ (◇⁰_c ⊤ → ◇⁰_c ◇⁰_o ◇⁰_{o'}
      (c°.fst ≡ o° ∧ c°.snd ≡ o'°)))`: `c`'s extent is exactly the overlap.
    * `ser`: each under `¬ν¬` with `t` the new branch (`WFF.serD`), as `injDiaD`.
  * *Choices, decided (user, 2026-12-25): gluing not exact, pairing exact, nullary pairing in;
    the lifts checked on paper first (above), before any Lean.*  (i) Gluing as stated gives
    *some* common extension (enough for counting); the exact form (the join) would add
    `ν.goto(◇⁰_c ⊤ → ◇⁰_o ⊤ ∨ ◇⁰_{o'} ⊤)`.  Pairing as stated is exact (the meet); the weak
    form (`c` present at `t`, its projections restrictions of `o`, `o'`) would suffice for
    linking.  (ii) Nullary pairing, the `𝟙` case of products: at `t`, `∃o : ◇𝟙` present at
    every successor (the meet of no extents); with D at `ser` it gives strong D, and more.
  * *Lift rows after all, for uniformity (user, 2026-12-25): every kind gets its row*, as in
    the other tables where some entries coincide.  At a lift pair `(w, v)` the premise is the
    coincidence (presence, for pairing) at *some* successor of `v`, opened by `¬ν_v¬`; the
    conclusion is K's, at `w`.  4 (`w` the focus, `v = t`): `∀x y : ◇A. ¬ν_t ¬ goto u
    (◇⁰_x ◇⁰_y (x° ≡ y°)) → ∃c. x ⊑ c ∧ y ⊑ c`, `u` the new branch (the arrow `focus → u` by
    `trans`).  5 (`w = s`, `v` the focus): the same under `goto s`, with `ν` at the focus's
    place (`WFF.nu` takes any place, the focus staying) and the arrow `s → u` by `eucl`.
    Pairing's and nullary pairing's lift rows alike.  Each is derivable from the K row at `w`
    and weaker than it; gated by 4 and 5.
  * *Strength's surjectivity, extension, as a third table* `ext : Kind → Bool` (user's question,
    2026-12-25).  `∀p : ◇A. (p present at t) → ∃n : ν.A. p ⊑ n`, with `p ⊑ n` the formula
    `ν.goto(◇⁰_p ⊤ → ◇⁰_p (p° ≡ n.app u))` (`n`'s value at the new branch `u`).  The premise
    keeps it at an arrow, so it has rows at every kind as gluing and pairing do (lift rows by
    `¬ν_v¬`, D's under `¬ν¬`); without it an empty-extent object would still demand an `n`.
    Meaning: every possible object present somewhere is a necessary object restricted to its
    extent; propositionally `◇p → □p`.  Canonical model: `ontoBox`'s case already supplies
    Henkin witnesses of `ν`-type, so the same route.  Flag map: `ext k` with naming at `A`
    gives `onto .box k` at `A`; with `inj .box k`, each possible object restricts exactly one
    necessary object.  **Not part of B**: with B it gives constant domains.  Coherence (from
    gluing) makes necessary objects follow careers: `diatm P (n's value)` coincides with `P`
    wherever `n`'s value is `P`'s content, so if they agree at one world of `P`'s extent they
    agree on all of it.  With nullary pairing's total extent `e`, `diatm e (n's value)` is a
    possible object present everywhere; extension puts every `p` under some `n`, so every
    class of possible objects (modulo coinciding) contains one present at every successor, and
    by coherence meets each successor once: every possible individual exists at every
    successor.  *Internal and external* (user, 2026-12-25): the theorem is internal, "every
    possible object present somewhere extends to one present at every successor" (unique, by
    coherence and `≡` at `◇A`), with naming "every object at a successor is such a one's
    content"; "same career" is internal too (`∃c. p ⊑ c ∧ q ⊑ c`, an equivalence under
    gluing).  Reading a career as one individual existing at every world is external: it is
    identity of base objects across worlds, which the logic does not express.  A necessitist
    option, independent of A/B.
  * *Semantics.*  Existence laws, so `Model.Laws` fields stated over well-formed types (with
    `ws`), as `dia`: `glue`: at a `RelK k` pair `(w, v)`, possible objects of a well-formed
    family present at `v` with one content have a common extension (`∀ u hp, ∃ hc, cont c u hc
    = cont p u hp`, likewise for `q`); `pair`: possible objects of two well-formed families,
    both present at `v`, have a possible object of the product family present exactly where
    both are, contents the pairs.  Meanings `Model.sat_glueDia`, `sat_pairDia`, through a
    `sat_le` lemma for `⊑` (as `eqHDiaNu`'s).
  * *Soundness*: the fields, read through the meanings (`sat_ontoDia_of`'s pattern).
  * *Canonical model (the check asked for)*: **satisfied by the existing route, no new
    machinery expected.**  `Canon.onto`'s cases realise a view at a Henkin stage and read the
    law there by the truth lemma; a canonical possible object is a term's (`exists_ob₂`), so for
    `p`, `q` the axiom instance at their terms is in the theory, its premise true by the truth
    lemma (as in `injDia`'s case, which already takes two objects), and its `∃c` gets a Henkin
    witness term (as in `ontoDia`'s case), whose value satisfies the field by the truth lemma
    and `sat_le`.  Families no type gives have no canonical possible objects (vacuous, as for
    the inj fields).  `ser`'s rows take the successor from `serD_succ`, as the D rows do.
  * *The rest of the metatheory.*  Axioms with premise `⊤`: no new rule cases for cut
    elimination, normalisation, the subformula property; new `_move`/`_subst` lemmas for the two
    formulas (`QML_v14_SeqMap`, `QML_v14_SeqSubst`) and their `LawInst` cases in the
    constructive algorithms.  Craig: `ModalSys.HasLaw` gains the two tables (the existing
    restriction).  Conservativity (`ConsSys`): `Model.kripke` has one object of each type,
    present at every successor, so both fields hold trivially.  Flag map: `inj .dia k` gives
    `glue k` (take `c := o`); `glue` gives coherence; `pair k` with naming at `A` and `B` gives
    naming at `A × B`; `pair` with `inj .dia k` at `A` gives coextension (the collapse).
  * *Models of B with varying extents* (for HOML's C5): a necessitist structure (individuals
    with existence sets, S5) with counterpart classes at every type generated from the
    individuals; possible objects the restrictions of classes to nonempty subsets of their
    extents; necessary objects and function symbols rigid (one class), so `diatm` lands in a
    class.  Naming, gluing (unions, within a class) and pairing (intersections) hold; closure
    under terms would be proved as `Rigid`'s is in HOML.
  * *Cost in QML*: one table pair in `ModalSys`, two formulas and `⊑`, four `LawInst`
    constructors (K/T/B rows and `ser`'s, each law), two `Model.Laws` fields, their soundness
    and canonical cases, the closure lemmas, and the flag map.  Comparable in size to the D
    rows (§8 item 3).
  * **Built (2026-12-26, uncommitted): all three tables, every kind, sorry-free.**  Flags
    `glue`, `pair`, `ext : Kind → Bool` (`ModalSys`); formulas in `QML_v14_EqHDef` (`WFF.leDia`,
    `glueDia`, `pairBin`, `pairNull`, `pairDia`, `extLe`, `extDia`; `Ty.boxT` moved there from
    `QML_v14_Proof`); nine `LawInst` constructors (value pairs, `…D` at `ser` under `serD`,
    `…L` at lifts under `ν`); `_move`/`_subst` lemmas (`SeqMap`, `SeqSubst`); `Model.Laws`
    fields `glue…`, `pair…`, `ext…` (19 fields in all) over `Model.GlueAt`, `PairAt`, `ExtAt`
    with meanings `sat_glueDia`, `sat_pairDia`, `sat_extDia` (`QML_v14_Onto`); soundness; the
    canonical model (`QML_v14_CanonOnto`, the existing route as predicted: truth lemma plus
    Henkin witness; pairing needed `nu_stage₂`, two types at one stage); Craig's `HasLaw`, the
    isomorphism transfer, `Full`, `ConsModal`, `ConsFO`, `DStrict`, `USubst`, `LinMain`'s
    `NoLaws`.  *Extension's form*: `p ⊑ n` states `n`'s value at `□`'s new branch directly
    (`extVal`, the branch's `app` then `at`), not through a new restriction term; its binder
    pair is `Ctx.extCtx` (`◇A` then `Ty.boxT A`, `Ctx.wfTy_boxT`).  `DStrict`'s model satisfies
    extension without its `hon` hypothesis.  Committed 0d6ac1f.
  * **Flag map built (2026-12-26, `QML_v14_FlagMapRestr`, uncommitted).**  Strong injective X
    for possible objects gives gluing: value rows at X's pairs (`Proof.glueDia_of_inj`), D's
    row at a supplied kind (`glueD_of_inj`), the lift rows from K's (`glueL_of_inj`).  Gluing
    gives coherence (`Model.GlueAt.coherent`, in models).  D's rows of the three tables from a
    supplied kind (`Proof.glueD_of`, `pairD_of`, `extD_of`); the lift rows are K's under `ν_q`
    syntactically (`LawInst.glueL_edge`, `pairL_edge`, `extL_edge`).  Pairing with naming at `A`
    and `B` gives naming at `A × B` (`Proof.ontoDia_prod`, an implication between the
    instances); extension with naming gives comprehension at `□A` (`Proof.ontoBox_of_ext`);
    with strong injective X for necessary objects the extension is unique (`Model.ext_unique`).
    **The collapse** in models (`Model.coext_of_pair_inj`): at a pair of strong injective X for
    possible objects, compresent possible objects with a possible pair are coextensive (through
    `Model.diaFst_exists`, a full model's projections).  Left: the collapse and coherence as
    derivable formulas (each a new formula and its meaning), and extension's constant-domains
    consequence (the bullet above).

## 8. Work list (agreed with the user, 2026-12-15)

In order.

1. **Next: the Lean check of the flag map and of the Barcan forms** (write-up §11, §12; plan §7.2l).
   * Prove the map's implications as lemmas about the models' conditions; completeness turns them into
     derivability.  Terms as in `docs/writeup-notes.md` §0 (user, 2026-12-17): *strong surjective X* /
     *strong injective X* for axiom X's `onto`/`inj` rows; *naming* = strong surjective K for possible
     objects, *comprehension* = strong surjective K for necessary objects.  Main items:
     * strong surjective T with strong surjective 4 or 5 gives naming.  *Done with the caveat as a hypothesis (2026-12-17,
       `QML_v14_FlagMap`): at a tree arrow `s → t`, the loop row at `t` then the lift row along
       `(s, t)`, reflexivity putting `t` among its own successors.  `Proof.ontoDia_of_comp` (T, 4,
       `onto dia loop`, `onto dia comp`), `Proof.ontoDia_of_eucl` (T, 5, `onto dia loop`, `onto dia
       eucl`, with the converse arrow `t → s`), and the `□A` forms `Proof.ontoBox_of_comp`,
       `ontoBox_of_eucl`; model lemmas `Model.Onto.dia_of_comp` etc.  Each takes the type well
       formed at `t` as well as at `s`.*
     * D with K's injectivity row gives the `□A` lifts' injectivity.  *Done (2026-12-17,
       `QML_v14_FlagMap`): `Model.ev_liftK_of_edge` (D's successor of `t` is the focus's, K's row
       there); `Proof.liftB_of_edge`: the `liftB` law as an implication, premise to `≡`, a theorem
       under D and `inj box edge` at every lift pair, the lift's own flag on or off.  Soundness's
       `liftB` case is now `Model.sat_liftB_of` (`QML_v14_Soundness`), with the lift's injectivity a
       hypothesis, shared by both.*
     * strong surjective D at `𝟙` (V13's strong D) from strong surjective K for possible objects
       (naming), strong surjective T for possible objects, strong surjective B for possible objects.  *Done (2026-12-17,
       `QML_v14_StrongD`): `Proof.dStrong_of_edge` (D, `onto dia edge`), `dStrong_of_loop` (T,
       `onto dia loop`), `dStrong_of_conv` (B, D, `onto dia conv`), all through
       `Model.sat_dStrong_of_relK` (a dia onto row at any value pair out of the focus's world).*
     * *Added and done (2026-12-17, `QML_v14_FlagMap`): D's rows from K's, T's and B's.*  D's
       row of a half is that half's row at a pair the model supplies out of the focus's world,
       `ν`'s new branch read as its second world (`Model.sat_ontoBoxD_of_relK`, `…DiaD…`,
       `…injBoxD…`, `…injDiaD…`; the tree need not hold the pair).  Pairs out of every world
       (`Kind.Supplied`): K's with D, T's with T, B's with B and D.  So the four D rows are
       theorems there (`Proof.ontoBoxD_of`, `ontoDiaD_of`, `injBoxD_of`, `injDiaD_of`), whether
       or not D's own flags are on.
     * K's rows contain T's and B's.  *Done (2026-12-17), new module `QML_v14_FlagMap` (in
       `TOP14`): syntactically, every value-row instance at a pair of any kind is an instance of
       K's row (`LawInst.box_edge`, `dia_edge`, `ontoBox_edge`, `ontoDia_edge`: the rows use the
       pair only through its arrow), so no completeness is needed; and in models, K's conditions
       give every value-pair kind's (`Model.ev_injK_edge`, `cont_injK_edge`,
       `Model.Onto.box_edge`, `dia_edge`).*
   * The "type well formed at both ends" caveat (expected in S4/S5): now an explicit hypothesis of
     `Proof.ontoDia_of_comp` and the rest.  Paper check (2026-12-17), not in Lean: without B and 5
     the tree's arrows only go down, so a `◇A` content type reaches no old place and `A` is
     closed; moving it from `s` to `t` should then follow from `Tree.WfTy.map` along the map
     sending `s`'s fresh branch to `t`'s (a position map by 4).  With 5 (no B), `A` may name places
     that `s` reaches, and `t`'s fresh branch reaches them by a Euclidean step at `t`, which needs
     `t` thawed (`Free`): a frozen `t` may be a real exception.
     *Left open (user, 2026-12-17: hedge and move on).*  *Discharged (2026-12-24): the near end is a
     context's focus, so it is thawed, and the Euclidean step goes through; `Tree.WfTy.fresh_far`
     (the map `s`'s fresh branch ↦ `t`'s, `Tree.WfTy.map`), `dia_far`, `box_far`, with the arrows
     `Tree.Arrow.up_comp` (4) and `up_eucl` (5), in `QML_v14_FlagMap`.  The hypothesis is gone from
     the eight theorems.*
   * **Barcan:** which flag combinations give which Barcan forms (for necessary objects, both directions;
     the possibilist form; the converse forms, expected theorems of K).  *Done semantically (2026-12-17), new
     module `QML_v14_BarcanSem` (in `TOP14`; metatheory).  The possible-object forms are now formulas
     of the library (`QML_v14_Barcan`: `WFF.atDiaVal`, the slot sent to the bound possible object's
     opened content at `□`'s branch; `WFF.cbfDia`, `WFF.bfDia`).  In models: `Model.sat_dia_iff`,
     `sat_diaEx_iff`, `sat_diaVal_iff`, `sat_boxAll_iff`, `sat_boxVal_iff` (the two sides), via
     `sat_instOn` (`sat_instE` into a larger context); `Model.sat_cbfDia` (every model);
     `Model.sat_bfDia_of`/`sat_bfBox_of` (where K's map is onto at every successor).  Theorems:
     `Proof.cbfDia` (K); `Proof.bfDia` (K with strong surjective K for possible objects, naming),
     `bfDiaB` (B with strong surjective B for possible objects), `bfDia_of_comp`, `bfDia_of_eucl`
     (T and 4 / T and 5 with strong surjective T and strong surjective 4 / 5 for possible objects);
     `Proof.bfBox_of_comp`, `bfBox_of_eucl` (the same for necessary objects).  The
     S5 ones take the arrow back (the both-ends caveat, once a hypothesis, discharged 2026-12-24).
     Not done: the converse (the form gives the row back) and the dual forms.*
     *Closed (user, 2026-12-22): the Barcan work is done; the remaining forms are not needed.  The
     converse Barcan form is an easy theorem of K (`Proof.cbfBox` below; it can be proved in the
     web tool).*
   * **Syntactic proofs of the Barcan forms** in the systems where they hold, as object-language
     derivations (the proof library, constructive), not only via completeness.
   * *Progress (2026-12-16; committed `7869b67`, `e0f836a`):* new module `QML_v14_Barcan` (proof library, constructive,
     in `TOP14` and `choice_check14`).
     * The forms as formulas, for an arbitrary body `φ(x)` at `□`'s branch: `WFF.cbfBox`, `WFF.bfBox`
       (necessary objects; the body carried to `y`'s value by `WFF.atBoxVal`, a substitution).
     * Derived rules: `Proof.all_elimR` (`∀`-elimination at an address), `Proof.box_up` (`□` read at its
       own branch), `Ctx.Moves.box`/`WFF.box_move` (`□` along a map), `Proof.name` (`∃m. m ≡ t`).
     * **`Proof.cbfBox`: the converse Barcan form for necessary objects, derived in K** (axioms
       propext, Quot.sound).
     * **`Proof.bfBox`: the Barcan form for necessary objects, derived in K with `onto box edge`.**
       Route: `∀`-introduction over `@c A` at the focus (`Proof.all_at`); the onto law gives a
       necessary object `y₀` whose value at `c` is the fresh `n` (`Proof.onto_elim`); Leibniz with
       the body in a smaller context (`Proof.leibR`) carries the hypothesis at `y₀` (`Proof.allBox_at`)
       across.
     * **`Proof.bfBoxB`: the same form in B with `onto box conv`, as the textbook B proof goes.**
       `∀`-introduction at `c` (a fresh `x₀`); back to the focus along B's converse arrow
       (`Tree.Arrow.symm`); there `x₀` named `m₀ : @c A` (`Proof.name_elim`) and `m₀` the value
       at `c` of a necessary object `y₀` (`Proof.onto_elim` at `conv`); the hypothesis at `y₀`
       read at `c`; Leibniz twice.  Unlike the textbook proof, the B frame alone does not suffice:
       naming an object of `c` as a necessary object's value needs the strong law `onto box conv`.
     * Tactics (new module `QML_v14_WffEq`, in the library through `Barcan`): `wff_eq`/`wff_heq`
       (formula casts through substitutions and moves, moves of moves included), `tree_le`,
       `ctx_simp`, `ty_tac`, `arrow_tac`, `ctx_in`/`ctx_inc`/`hyps_in`, `fact_eq` (`≡`-facts through
       weakenings), and `discharge` (in `Barcan`: all of them).  `bfBox` and `bfBoxB` are rule
       applications ending in `all_goals discharge`.  Axioms of all three derivations: propext,
       Quot.sound; `choice_check14` CHOICE-OK.
     * *Decided (user, 2026-12-16):* the remaining Barcan forms and the flag map are to be done
       semantically; no syntactic proof is needed for every case.  *Next:* those, semantically.
2. Verify the literature claims before the write-up relies on them (Ghilardi's functor semantics;
   Areces–Blackburn–Marx; Fine; Marx–Areces; Braüner).
3. Revisit strong D in the maps reading (user's open item, §7.2 step 3).
   * *The reading (user, 2026-12-17).*  D is a value-pair axiom like K, T and B, but its pair is
     existential: `(s, t)` for *some* successor `t` (weak D: `¬ν_s ⊥ = ¬ν_s ¬⊤`).  Its strong laws
     are K's rows at that pair, written `¬ν_s ¬ R(s, t)` with `t` the new branch (inside `ν_s` the
     focus stays at `s` and `t` is in the tree, so no existing node is named; semantically "some
     successor in the model").  Four rows, as for K:
     * onto ◇: `¬ν_s ¬ ∀n : @t A[t]. ∃o : ◇A. goto t ◇⁰_{o.dia t} (o.dia t ≡ n.at t)`;
     * onto □: `¬ν_s ¬ ∀n : B[t]. ∃x : ν.B. x.app t ≡ n`;
     * inj ◇: `¬ν_s ¬ ∀o o' : ◇A. (at t both present, contents ≡) → o ≡ o'`;
     * inj □: `¬ν_s ¬ ∀x y : ν.B. x.app t ≡ y.app t → x ≡ y`.

     Strong D is onto ◇ at `𝟙`: `∀n : @t 𝟙` is trivial, `≡` at `𝟙` holds, and `∃o` (bound at
     `s`, whose objects do not depend on the branch) moves out of `¬ν¬`, giving
     `∃o : ◇𝟙. ◇_o ⊤`.  The inj rows are axioms (premise `⊤`), unlike K/T/B's rules: their premise
     would have to name the chosen `t`.  Quantifier order: the successor first; the other order
     (`∀o o'` outside) is valid already, by `pos_inj`, `ext_R` and weak D.
   * *Paper check (2026-12-17).*
     * Well formed: `ν_s`'s new branch is fresh, so `WfTy.dia`/`WfTy.nu` give `A[t]` at `t` (and
       `B[t]` at `s`) from `◇A`/`ν.B` at `s` alone.  Simpler than K's rows, which need the type
       well formed at both ends.
     * Sound: `¬ν_s ¬φ` holds when some successor `v` satisfies `φ` (`Env.push`); the model
       conditions are K's at "some successor", stated as `Model.Onto` is (views, `ws`): onto ◇:
       `∀ V A ws, V.WfTy (◇A) → ∃ v, R (ws focus) v ∧ ∀ x, ∃ p h, cont p v h = x`; inj ◇ (a
       `Model` field, as `cont_injK`): `∀ w G, ∃ v, R w v ∧ ∀ p q, ext p v → ext q v → cont = cont
       → p = q`; the `□` rows alike.  Each row gives weak D (`ν⊥ → ν¬φ`), so gating by D is free.
     * Canonical model: the route of `Canon.onto`'s cases (the law at a Henkin stage realising
       the view, the truth lemma, `sat` unfolded, a family transfer), with the pair supplied by
       the truth lemma's `ν` case instead of a given arrow: no new Henkin machinery.  For the inj
       fields the canonical carriers help: a canonical possible object is a term's (`exists_ob₂`),
       so `Pos w F` is empty for a family no type gives (weak D supplies `v`), and otherwise the
       axiom at that type, by the truth lemma, gives `v` with injectivity for all of `Pos w F`
       (needs `≡` at `◇A`/`ν.B` read as equality in full models, as the inj rows' soundness has).
     * Cut elimination, the subformula property, Craig: laws with premise `⊤`, so no new rule
       cases; closure under maps and substitutions composes `ontoDia`'s (and the inj formulas')
       with `ν`'s (no arrow hypothesis to carry).  Craig: they join `ModalSys.HasLaw`, so the
       existing restriction applies, no worse.
     * Flag map: K's rows with D, T's (with `t = s`), B's with D give the D rows, each half;
       each D row gives weak D; onto ◇ at `𝟙` is strong D; onto ◇ at all types is expected
       strictly stronger (sketch: a successor with more base objects than closed terms name, one
       `◇𝟙` object present there); the lifts give none.
       *Strictness not checked (user, 2026-12-17: record and move on).*  Soundness covers only
       full models, so the separating model's carriers must be closed under every term former.
       Comprehension must fail too (with every necessary object, a `◇𝟙` object at the successor
       redescribed by a value gives the base row).  And the restriction cannot be by world:
       contents of type `◇(@here base)` must be restricted while `◇(@p base)` (an old place `p`
       at the same world) must stay full, so carriers would be restricted by how a family depends
       on its bound world, with a new fullness proof.  To-do: `docs/v12-metatheory-todo.md` §9
       item 10.  *Done (2026-12-25, `QML_v14_DStrict`):* one world, its own successor, base
       objects `Bool`; the carriers of `ν.B` and `◇A` keep the values whose base parts at the bound
       world are `false` (`Rk`, at every nesting depth), so `ν.(@p base)` keeps its constant
       families.  Fullness by induction on terms with the restriction read on the syntax (`RQ`;
       a term's own branch joins the restricted places, and every value reached there comes from
       a carrier).  `DStrict.not_proves`: with no onto flag on, `dStrong → row` at `base` has no
       proof at the root context (any weak axioms, any inj flags).
     * Not in the pattern: a joint (bijective) law at one successor.  Every other kind has its
       halves at every pair, so they hold jointly automatically; for D each row picks its own
       successor, and a joint law would be a new kind of law.  Not proposed.
   * *Built (2026-12-17; user: "retire DStrongW, and go ahead").*  `strict` build clean
     (84 targets, no `sorry`, no `Classical.choice` in the proof library).
     * `Kind.ser` (`QML_v14_Symbols`; `ArrowK`, `LiftK`, `Frame.RelK`, `Frame.LiftK` are `False`
       at it); the flags `onto/inj box/dia ser`, each gated by D; `DStrongW` gone.
     * `WFF.serD Γ φ := ¬ν_s ¬φ`, `φ` read at `ν`'s new branch.  Four `LawInst` constructors,
       premise `⊤` (`ontoBoxD`, `ontoDiaD`, `injBoxD`, `injDiaD`, `QML_v14_Proof`).  The onto rows
       reuse `WFF.ontoBox`/`ontoDia`.  The inj rows are new formulas, `WFF.injBox`
       (`∀x y : ν.B. x.app t ≡ y.app t → x ≡ y`) and `WFF.injDia` (`∀o o' : ◇A. goto t
       ◇⁰_{o.dia t} ◇⁰_{o'.dia t}(≡) → o ≡ o'`), in `QML_v14_EqHDef`.
     * Closure under maps and substitutions (`QML_v14_SeqMap`, `QML_v14_SeqSubst`): congruence
       lemmas for `ν` plus the four rows' `_move`/`_subst` lemmas.
     * Semantics (`QML_v14_Onto`): `Model.Onto` fields `boxD`, `diaD`, `injBoxD`, `injDiaD`;
       meanings `Model.sat_injBox`, `Model.sat_injDia`, and the transfers.  Soundness: the rows
       read through `Model.sat_serD`, with `sat_ontoBox_of`/`sat_ontoDia_of` factored out of
       K's cases.  Canonical model (`QML_v14_CanonOnto`): `onto_stage₀`, `d_posMap`, `d_refs`,
       `serD_succ`, then the four cases on `Canon.onto`'s route.
     * Craig: the rows join `ModalSys.HasLaw`, which is now just "an `inj` or `onto` flag".
     * Strong D derived (new module `QML_v14_StrongD`, metatheory, in `TOP14`).
       `Model.sat_dStrong_of`: the `diaD` field at `𝟙`.  `Proof.dStrong`: with D and
       `onto dia ser` on, `⊢ ∃o : ◇𝟙. ◇_o ⊤` at every context, through `completeness`.
       `WFF.dStrong` stays as the formula; `dStrong_congr` and `dStrong_move`/`_subst` are
       deleted.
     * Departures from the paper check.
       * The inj formulas are written directly with η-expanded slot terms (`app`, content), not
         as moved `ν`-bodies.
       * The inj conditions are fields of `Model.Onto`, not `Model`: their canonical proof needs
         the truth lemma, which comes after `Model`'s fields are proved.  So `Onto` now holds
         every strong-law condition proved through the truth lemma.  (Renamed `Model.Laws`,
         2026-12-20; `docs/v12-cleanup.md` §5.)
       * The rows' types may mention `ν`'s new branch, as K's do; the paper check's simpler
         well-formedness was not needed.
     * Not yet done: write-up §11 (the flag map's D rows).  The strictness check is done
       (`QML_v14_DStrict`, 2026-12-25; above).
4. The remaining metatheory (`docs/v12-metatheory-todo.md` §9, for V14): uniform substitution,
   generalisation on constants, canonicity system by system, conservativity (over propositional modal
   logic, over first-order logic, between systems), the root theorems package (low priority).
   * *Uniform substitution: done semantically (2026-12-16), new module
     `QML_v14_USubst` (metatheory, classical; in `TOP14`, not in `choice_check14`).*
     * Substitutes `ψ R : WFF σ (Ctx.holeRoot n)`: the root with one bound slot of type
       `Ty.tup n` (`unit`, `base × unit`, …), so `ψ R` uses only its own `n` arguments.
     * `WFF.usubst ψ`: each atom `R(t₁,…,tₙ)` (a `Rel` built by `.eval`) becomes `ψ R` placed at
       the tuple `(t₁,(…,()))` (`USubst.place`): its slot renamed to the focus's next slot
       (`Subst.inst`), moved along `(· ++ focus)` into `Γ.bind (tup n)` (`Ctx.Moves`, which needs
       equal next slots, hence the renaming first), then instantiated by the tuple (`WFF.inst`).
       Every other former is kept.
     * Semantics: `Model.uswap ψ` reads `R` as `ψ R` (only `relInterp` changes); Closed and Onto
       carry over (`closed_uswap`, `onto_uswap`), so every flag combination is covered.  Truth
       lemma `USubst.sat_usubst`: `sat (η.toU ψ) φ ↔ sat η (WFF.usubst ψ φ)`.
     * Theorems: `Entails.usubst`; `Derives.usubst` (sets of hypotheses, via strong
       completeness, countable signatures); `Proof.usubst` (lists, `Nonempty`); `Proof.usubst_thm`
       (theorems).  Hypotheses at places of the goal's tree (`HypAt`, item 8), so no side
       condition; non-constructive (axioms propext, Classical.choice, Quot.sound).
     * Not covered (as discussed with the user): `ψ` with parameters (V14 has no rigid objects to
       carry them), substitution for function symbols, `=`/`≡`, base types; a constructive map on
       derivations (preserving cut-freeness) would be the syntactic route.
   * *Canonicity: done (2026-12-17), `Canon.canonical` (`QML_v14_Completeness`): for every flag
     combination the canonical model is closed and onto, the frame laws and strong injective laws being
     fields; in the sense of the metatheory list, not the frame-level one.*
   * *Conservativity: done semantically (2026-12-18), two new metatheory modules (in `TOP14`).*
     * *Over propositional modal logic* (`QML_v14_ConsModal`).  `PForm` (atoms = nullary relation
       symbols, `⊥`, `→`, `∧`, `∨`, `□`; `◇ := ¬□¬`), translated by `PForm.tr` (`□` = `WFF.box`),
       read in `KModel`s (frames with the weak axioms' conditions of the flags in force).  Every V14
       model is a Kripke model (`Model.toK`, truth lemma `PForm.sat_tr`); every Kripke model is a
       V14 model with one object of each type and possible objects present at every successor
       (`Model.kripke`, full and onto for every flag: `kripke_full`, `kripke_onto`).  Result
       `PForm.proves_iff`: a translation is a theorem at the root iff valid on every frame of the
       weak axioms; `proof_of_valid` at any context.  So the propositional fragment is the standard
       logic of those frames (textbook completeness of K…S5, cited), and the strong laws add nothing
       to it.  Examples: `PForm.proof_K`; `PForm.not_proof_T` (`□p → p` fails without T and B).
       Only translated formulas are covered: V14's own propositional formulas (trees, `goto` along
       any arrow) are larger.
     * *Over first-order logic* (`QML_v14_ConsFO`).  The fragment `WFF.IsFO` (atoms, `=`, the
       connectives, `∀`/`∃` at base type; terms from roots and function symbols), read by Tarski's
       clauses `WFF.foTrue` in `FOStruct`s, **empty domains allowed**, assignments partial.  Every V14
       model gives a structure at each world (`Model.structAt`, truth lemma `WFF.sat_fo`); every
       structure is a one-world V14 model with full carriers (`FDom`, by recursion on the semantic
       type; `Model.fo`, full and onto for every flag).  Result `WFF.foProves_iff`: at a first-order
       context (`Ctx.IsFO`: only base variables, at the focus, nothing opened), a fragment formula
       is a theorem iff true in every structure under every assignment fitting the context
       (`FOStruct.Fits`); `foProves_iff_root` for sentences; completeness direction at any context.
       So the fragment is FOL with explicit contexts (empty domains): `Proof.not_ex_top` (`∃x. ⊤` is
       not a theorem at the root without constants).  FOL's completeness for that logic is cited,
       not formalised.  `Ctx.IsFO` is the fragment's notion of context, a restriction only of the
       soundness direction.
     * *Between systems, on the propositional fragment: done (2026-12-22), new module
       `QML_v14_ConsSys` (in `TOP14`, in place of `ConsModal`, which it imports).*  `PForm.ThmIn S φ`:
       `φ`'s translation is a theorem at the root of the system `S` (an explicit `ModalSys`).
       `ModalSys.WeakLe S S'`: `S'` has every weak axiom of `S`.  ⭐`PForm.thmIn_mono`: then `S'`
       proves every propositional theorem of `S` (an `S'`-Kripke model is an `S`-one,
       `KModel.weaken`).  ⭐`PForm.thmIn_iff`: the same weak axioms, the same propositional
       theorems, whatever the strong laws; ⭐`PForm.thmIn_weak`: every system is conservative over
       its weak part (`ModalSys.weak`).  Not stated across systems: the first-order fragment (each
       system's is first-order logic already, `ConsFO`; a cross-system statement would need a
       formula type outside `WFF`, whose contexts depend on the flags) and the flat fragment, where
       the strong laws are not conservative (the Barcan forms, `BarcanSem`).
     * Not done: the syntactic route (cut-free proofs of fragment formulas stay in the fragment),
       which the strong laws' seeds would complicate.
   * *Generalisation on constants: done semantically (2026-12-18), `QML_v14_GenConst` (in `TOP14`).*
     ⭐`Proof.genConst`: a nullary `f` read at the root of the context's tree (`Γ.focus = []`, any
     tree), in neither the hypotheses nor `ψ` (`WFF.Avoids`); from `ψ(f)`, `∀x:base. ψ(x)`; for
     every flag combination with **T and B off** (D, 4, 5 and every strong law allowed);
     `genConst_root` for theorems.  **The scope is forced** (counterexamples on paper, not
     formalised): a family carries `f`'s value back to the focus.  T: `∃n:□base. (n.app ▢).at ▢ = f`
     at the root (`n := □f` read at the loop), but not `∀x ∃n …= x` without strong surjective T.
     B: `□∃m:□base. (m.app root).at root = f`, likewise.  Below the root (already K): the parent's
     `∀y:□base. Q((y.app p).at p)` gives `Q(f)` at `p`, not `∀x. Q(x)`, without strong surjective
     K.  (A `ν base` object's values are read where it is held, so `ν.f` ties nothing: the
     counterexamples need `□base = ν.@▢0 base`.)  Base type only: a constant is a base term.
     * Proof: soundness and strong completeness.  The canonical countermodel's arrows are the
       limit tree's (`exists_model_focus`), and without T and B no move reaches the root
       (`Tree.Arrow.ne_nil`), so the root world `w₀` has no predecessor.  `M.setF f w₀ d` reads `f`
       as `d` at `w₀`: onto (same frame, values, contents); full (`SetF.full_setF`): a term read
       away from `w₀` is read as in `M` (`interp_ne`), one read at `w₀` as `M` reads it with `f` at
       the focus replaced by a new root holding `d` (`Term.replF`, `interp_replF`) — not by
       reinterpretation alone, since `M`'s carriers need not hold families built from `d`; Henkin
       models are not closed under reading constants anew.
     * Decision: `funcInterp` moved from `Frame` to `Model` (as `relInterp`, for USubst), so that
       a model reading a symbol anew keeps its frame (`Frame.Dom` is not definitional under a
       frame update).
     * Open: T or B with their strong surjective rows (the counterexamples then fail; whether
       the theorem holds is unchecked); generalising `f` at a focus below the root under
       strong surjective K.
5. Old open design points to confirm: §7.2h risks (ii) (the backward strong laws under the ν route) and
   (iii) (the `WfTy.nu` restriction under B/5 against the strong axioms).
   * *Checked (2026-12-17): both closed by what is built.*
     * (ii) The backward laws (K's value row `onto box edge`, the lift rows `ontoLift*`) became axioms
       (`LawInst`, §7.2m), not V13's `cover` rule, and `Canon.onto` proves their model conditions
       on the ν route (a Henkin stage realising the view, the law there, the truth lemma).
       `completeness` takes no flag hypothesis, so the ν route absorbs them in every system.
     * (iii) Every law instance is taken at a well-formed type (the constructors' `hT`/`hB`), and
       `Model.Onto` quantifies over the same well-formed types, so the restriction is the same on
       both sides and completeness holds with it.  The excluded types (a `ν`-body needing a return
       arrow from its own new branch under B/5, e.g. `ν.@▢0 @p A`) are ones no term inhabits.
       Strong B's laws never needed one (`Proof.bfBoxB` derives B's Barcan form, the D rows read
       their bodies at `ν`'s new branch).  Left open only as a question of expressiveness: whether
       some natural formula is lost.  None has come up.
6. The general clean-up (`docs/v12-cleanup.md`, V14 entries first: parent closure, the lift rows' parallel
   copies, `Tree.entry_bind_cases`, step 5a leftovers, misplaced term lemmas, `◇⁰_y B` leftovers; then the
   older entries as V14 supersedes V13).  *2026-12-21:* the V14 entries are done, the last being the
   `◇⁰_y B` leftovers (address steps hold positions, `Env.get` without bound worlds; cleanup doc).
7. **A web tool for writing proofs in the system** (user, 2026-12-15; academic tool, presentation not
   important).  The user builds a tree, puts hypotheses at its nodes, and makes a derivation by the
   calculus's rules: working at a focus, moving to any accessible node, `ν` opening a branch fresh of
   hypotheses, and so on, with the structural rules (permutation, contraction, weakening) handled
   silently.  Also a place to try handwritten notation (the user dislikes `goto`), with the rendering
   kept separate from the logic.
   * *Purpose (user):* help the system catch on, or at least get people to try it; the calculus has
     drifted from what readers know, and a hands-on tool helps with that.
   * *Scope (user):* a limited fragment is acceptable if it makes the tool easier (smaller alphabet,
     fewer symbol sorts, fewer formers); the whole logic is also an option.
   * *Feasibility (2026-12-15):* doable, a real project.  Easy: tree sequents as click-to-apply state,
     implicit structural rules, the propositional rules, `goto`, `ν` with freshness, the weak axioms'
     arrows, a static page.  Hard: the typing layer (types with world references, addresses, η) and
     substitution and moves.  Approach: stages (propositional modal + `ν`/`goto` + weak axioms, then
     quantifiers over simple types, then `◇A`, `≡`/Leibniz, strong laws); the page's own checker for
     feedback, plus export to a Lean file checked by `lake`; rendering separate from the logic.
   * *Planning started (2026-12-18): `docs/web-tool-plan.md`.*  User's decisions: propositional
     first, built for the general case; panels top to bottom: signature (stage 1: nullary
     relations only), system (K always on; T, D, B, 4, 5 selectable, four strong rows each, greyed
     out in stage 1), derivation; forward lines only, each a tree sequent laid out as
     `docs/tree-nd-layout.tex`; `goto t φ` written `@t φ`; TypeScript static page in `web/`.
8. **No writable false proofs** (user, 2026-12-16; done).  The calculus took hypotheses
   each at its own context (`Hyp σ = Σ Δ, WFF σ Δ`), and soundness, completeness, Craig and cut
   elimination assumed them within the conclusion's tree (`HypsIn`).  Without it a term of the type
   was not a proof: `φ(c)` at `Γ.addEntry T hT` gives `∀x. φ(x)` at `Γ` by `ax` and `all_intro`
   (fresh names are deterministic, so a hypothesis can name the entry a rule will make).  The user:
   it must not be possible to write a false proof; variables must be handled by how proofs are
   built.  *Design (the user's):* proofs take hypotheses at places of the conclusion's tree, and
   are taken apart into the own-context form for the internal work.
   * The old types are internal: `Proof.Raw`, `Der.Raw` (lemmas `Proof.Raw.*`, `Der.Raw.*`).
     (2026-12-25: `Proof.Raw` retired for `Pf`/`Proof.Img`, §7.2s.)
   * `HypAt σ Γ`: a place `pos` of `Γ`'s tree and a formula at `Γ.atPos pos has` (`Γ`'s tree,
     focused there); `HypAt.here φ` at the focus.  `HypAt.toHyp` reads it at its own context; its
     image lies within `Γ` (`HypsIn.toHyp`), by reflexivity.  No shrinking is needed: the
     own-context form only asks for a stage of the conclusion's tree, and the tree itself is one.
   * Public `Proof σ Γ H φ` and `Der σ k C Δ Θ`: abbreviations for the raw types at the mapped
     lists, so every rule, derived rule and tactic applies unchanged.  Inside a proof the invariant
     holds by itself: every rule grows the tree or keeps it, `use` checks its new hypotheses, and
     every hypothesis a rule adds lies at its premise's context.
   * Restated without `HypsIn`: `Proof.sound`, `Entails`/`Derives` (now over `Set (HypAt σ Γ)`),
     `strong_completeness`, `entails_iff`, `compactness`, `Der.sound`, `Der.cutElim`, `Der.craig`,
     `Der.subformula`, `Der.nd_iff` (right side `[.here φ]`), `Proof.cutFree`, `Proof.craig`,
     `Proof.subformula`, `Proof.cbfBox`/`bfBox`/`bfBoxB`, `Proof.usubst`.  Internal machinery
     (`Cons`, the Henkin stages, `exists_model`) keeps own-context hypotheses.
   * A raw term with hypotheses outside the tree still exists, as raw syntax does; no public
     statement mentions one.
9. **Constructive cut elimination, then Craig** (user, 2026-12-14, low priority; added to the list
   2026-12-19, after the clean-up; **done 2026-12-22**, below).  An algorithm that can be
   extracted: computable, returning `Der` rather than `Nonempty (Der …)`, not merely free of
   `Classical.choice` (§7.2f).
   The user's order since V13 (2026-12-04): the constructive pass, cut elimination and Craig, last.
   * *What is classical now:* `QML_v14_SeqCut` (`cutAdm`'s three `by_cases`, lines 976–979: is
     the last rule's principal hypothesis the cut hypothesis; is it an atom).  Comparing
     hypotheses needs decidable equality on `Hyp σ = Σ Γ, WFF σ Γ`: contexts are built from
     decidable data (tree, `bd`, focus, proofs); formulas have none yet.  Candidates: the codes of
     `QML_v14_Countable` (`WFF.code_inj`; `Code` is a plain tree), once they stop going through
     `natCode` (`Classical.choose`) for symbols, using the signature's `DecidableEq`; or cut on
     places (`HypAt`) so that only formulas are compared.  A spike settles this first.
   * *What is `Nonempty` now:* the sequent layer's tools (about 16 statements in 12 files:
     `Der.Raw.map` (SeqMap), `Der.Raw.subst` (SeqSubst), SeqId, SeqRepl, NDSeq, …), choice-free
     (cc14 covers up to SeqReread) but stated as theorems.  Each becomes a `def` returning the
     derivation; proofs that take data out of an `∃`/`∨` need restructuring.  Then `cutAdm` and
     `cutElim` are defs by recursion (cut formula's size, then the sum of heights).
   * Craig (`QML_v14_Craig*`) sits on the same layer and follows.  Test: run the algorithm on an
     exported web-tool derivation.  Estimate: one to two sessions after the spike.
   * *Spike (2026-12-22): both obstacles yield.*  (1) `QML_v14_DecEq`: computable decidable
     equality of `View`, `Ctx`, terms, formulas and `Hyp σ`, from `Countable`'s codes with the
     data itself at the leaves (`Leaf`, `DCode`) in place of `natCode`; axioms `propext`,
     `Quot.sound`; `#eval` decides equality of the web tool's exported hypotheses.
     (2) `QML_v14_SeqIdC`: `Der.Raw.idSameD`, identity as a `def` returning the derivation; the
     existential inversions (`WFF.move_inv_and`, …) are replaced by `cases` on the second formula,
     equations from `∧`-valued forms (`move_inv_and'`), mismatches discarded by
     `try (exfalso; obtain …; cases h; done)` (a nested `by`'s failure is logged, not thrown, so
     `try exact absurd … (by …)` does not work).  `#eval` on Ex0's `□(p → q)` gives a derivation
     of height 6; axioms `propext`, `Quot.sound`.
   * *The real cost found:* the relational tools.  `Hyps.Moved` (SeqMap), `Hyps.Subst`
     (SeqSubst) and `Hyps.Reread` (SeqReread) are `∀ x ∈ H, ∃ x' ∈ H', R x x'`, and `mapH` takes
     image hypotheses out of them about twenty times.  `Moves` is not decidable (`bnd` quantifies
     over every root of an arbitrary `ν`) and images are not unique, so `List.choose` cannot
     find them: the relations must carry data, `∀ x, x ∈ H → {x' // x' ∈ H' ∧ R x x'}`, with
     their combinators as `def`s (`cons` decides `x = y` by `DecEq`; inclusions stay `Prop`).
     Callers build them from the same combinators.  Then: SeqMap, SeqSubst, SeqRepl, Reread,
     NDSeq as `def`s; `cutAdm`/`cutElim` by recursion (size, then sum of heights); `CraigStmt`
     `Type`-valued (the interpolant as data, conditions `Prop`); the theorem forms as corollaries
     (`⟨_⟩`), so no duplicates remain.  About 7000 lines to touch, mostly mechanical; revised
     estimate three to five sessions.  Bonus: the proof-library choice check (cc14) can then
     cover cut elimination and Craig.
   * *Done (2026-12-22), in one session.*  Every tool is a `def` returning its derivation, the
     theorem forms kept as one-line corollaries (`⟨…D …⟩`) where other files use them:
     - `QML_v14_DecEq`: `Hyps.ImgD R H H'` (images given), with `cons` (deciding `x = y`),
       `cons₂`, `mono` and `nonempty` (the relational `∃` form gives `Nonempty (ImgD …)` inside
       proofs).  `Hyps.MovedD`, `Hyps.SubstD` are `ImgD` of the old relations; `Hyps.Reread` is
       now `ImgD (Hyp.Reread C)` itself (only SeqCut used it).
     - SeqMap `mapHD`/`mapD`, SeqSubst `substHD`/`substD`, SeqId `idSameD`/`axSameD` (SeqIdC
       gone), SeqRepl `replGenD` (`ReplPair` a `PSum`), NDSeq `retreeD`, `wknD`, `relabelRD`,
       `cutAllD`, `etaRD`/`etaLD`, `Proof.Raw.toDerD` (`List.indexD` finds a hypothesis's place:
       Mathlib's `List.getElem?_idxOf` uses choice), SeqReread `rereadH` etc.
     - SeqCut: `CutStmt` is `Type`-valued; `permR`, `permL`, the principal cases, `atomCase`,
       `prinCase` are `def`s; `cutAdm` is well-founded recursion on (size bound, height sum)
       (`Nat.strongRecOn` is noncomputable); `WFF.decIsAtom` decides atoms (without it
       `by_cases` fell back to `Classical.propDecidable`).  `Der.Raw.cutElimD`, `Der.cutElimD`,
       `Proof.cutFreeD`; axioms `propext`, `Quot.sound`.
     - Craig: `Itp` is `Type`-valued (the two derivations as data, `occ` a `Prop`), `CraigStmt`
       returns `Σ χ, Itp …`; the splits are decided (`memApp`, `PSum` in `one`/`two`); chains are
       data (`Tree.ReachD`, a path with its proof), so `Craig.Inv` is `Type`-valued (`left` a
       `PSum` of a chain and `Triv`).  Public algorithms `Der.Raw.craigD`, `Der.craigD`,
       `Proof.craigD` take the chains as data (none needed for `Proof.craigD` unless a strong law
       is on); axioms `propext`, `Quot.sound`.  The `Prop` theorems (`Der.craig`, `Proof.craig`)
       choose the chains from `Reach` with `Classical.choice`, inside their proofs.  Deciding
       `Arrow` instead (a closure under T/B/4/5 with side conditions, completeness of the search
       needed) would let the algorithms take `Reach`; not done.
     - The seven `tauto`s in Craig (list inclusions) are explicit case splits now.
     - The proof-library check `scripts/choice_check14.lean` now imports `QML_v14_SeqCut`
       (`CHOICE-OK`): cut elimination, theorem forms included, is part of the constructive
       library.  Craig stays outside: run over it, the check flags only `Der.Raw.craig`,
       `Der.craig` and `Proof.craig` (the chains chosen).  Bringing it in would need the chains
       from `Reach` constructively: finitely many for the hypotheses (an `ImgD.nonempty`-style
       induction), but `hall` ranges over every place of the tree (an enumeration of a tree's
       places, or deciding `Arrow`).
   * *Run:* `Proof.cutFreeD` on the exported web examples (heights with cut → cut-free: Ex0
     18 → 9, Ex8 37 → 7, Ex32 84 → 24, Ex1 15 → 24); `Proof.craigD` on Ex0 (K's
     `□(p → q) → (□p → □q)`) gives `¬¬¬ν[].¬¬¬¬((@[0] p → ⊥) ∨ @[0] q)`, i.e. `□(p → q)` up to
     double negations (the swaps negate); Ex2 (T), Ex3 (D), Ex4 (B) run too.
10. **The relation to the simpler calculi** (user, 2026-12-20; flat K done 2026-12-21, §7.2o).
    *Wanted later (user, 2026-12-21):* the whole flat proof system for weak K, for a flat mode of
    the web tool (`docs/web-tool-plan.md` §13); the write-up introduces modal types through it.
    The linear (stacked) systems only need the semantic treatment, for a remark like "for these
    systems it suffices to write linear trees".  Show
    where the logic sits over the calculi it grew from:
    * *Basic K, contexts as one list.*  The flat calculus: a context is a single list of formulas,
      `□` and `◇_x` primitive (V12's K-only shape).  Translate it into the logic (one position, `□`
      as `ν` read up its branch, `◇_x` through a possible object opened at a new branch) and show
      the logic conservative over it: a flat sequent is derivable there iff its translation is
      derivable here.
    * *K, D, T, 4, contexts as a stack.*  Linear trees: for judgments whose context tree is a path,
      the tree calculus is conservative over the stacked one (the V13 item of
      `docs/v12-metatheory-todo.md` §7, "linear trees suffice for K, D, T and 4", never done).  So
      proofs for those systems can be written as stacks.  B and 5 need the tree (back and side
      arrows), which is the point of trees.
    * *Routes.*  Semantically, as `ConsModal`/`ConsFO` did (soundness here, completeness of the
      simpler calculus for the same models, or a model correspondence); or syntactically, by pruning
      a proof to the path or the one position, which gives a proof transformation and would serve
      cut elimination too.
    * *Decided (user, 2026-12-20):* everything lives in V14 (small flat and stacked calculi stated
      afresh there, no link to the frozen namespaces); semantic conservativity results are enough.
      After the remaining clean-up items.  Still open: which strong laws, if any, the stacked
      comparison should cover.
11. **Normal natural deduction** (user, 2026-12-22; `docs/v12-metatheory-todo.md` §9 item 11):
    plan §7.2q.  *Literature checked (§7.2q 5): reductio on arbitrary formulas, Stålmarck's and
    von Plato–Siders' normal form.  Normalisation and the subformula property
    done (`QML_v14_Normal`, `QML_v14_NormalSeq`, `QML_v14_NormalSub`: `Proof.normalD`,
    `Proof.normal_subformula`).*
12. **Strong laws up to restriction, option B** (user, 2026-12-25; §7.2u, write-up §15):
    gluing and pairing as axiom rows beside the inj rows, the relational types' flags apart
    (HOML), then the canonical model.  Blocks HOML's C5.  *Built with extension, every kind
    (2026-12-26, §7.2u), committed 0d6ac1f; flag map `QML_v14_FlagMapRestr`.*
