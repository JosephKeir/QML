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
| `◇⁰_y` | `◇⁰_y B` | a `B` provided `y` is present: **empty when `y` is absent** (a sum over a proposition) |

* **Base and parameter types.**
  * `Var`.
  * `◇A`, possible objects: the type of what `◇⁰` opens, as ν takes a world.  It is primitive: a possible
    object is the source of presence, so it cannot be built from the presence type.
* **Derived:** `□A := ν. @▢0 A`.  Binders at held worlds are ordinary binders over `@m A`.
* **No witness types, no free logic.**  A possible content is only the address `x.dia t`.  Opened, it is an object
  of `◇⁰_{x.dia t} A`.  Nothing absent is an object, and no sourcing rule is needed.
* **Equality** (Leibniz, by type, with no `⇑`):
  * at `ν.B`: `ν. goto ▢0 (x_{▢0} ≡ y_{▢0})`;
  * at `@t A`: `goto t (x ≡ y)`;
  * at `◇⁰_y B`: `◇⁰_y (x ≡ z)`;
  * at `◇A`: the same presence at every successor, and equal contents where present.

### 2.4 Strong laws: surjectivity of maps, in one table

* **Arrow kinds** (predicates on the tree, gating laws only; `Arrow` stays a `Prop`):
  * edge (K);
  * loop (T);
  * converse (B);
  * composite (4);
  * Euclidean (5).
* **Maps:**
  * value maps: `box` (`□A` at `s` to `A` at `t`) and `dia` (`◇A` at `s` to the content at `t`); these are the
    address steps;
  * lift maps: `liftB`/`liftD` (`□A`/`◇A` at `s` to the same type at `t`, read one move on).
* **One flag per (map, kind)**, `ModalSys.onto : Map → Kind → Bool`, and **one** `cover` rule: "`n` at `t` is the
  map of a fresh `o` at `s`".  Strong D (existence) stays separate.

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
   * Carriers for `ν.B` and `◇⁰_y B`.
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
  are reflected in the object types**.  `@t A`, `ν.B`, `◇⁰_y B`, `×`; `◇A` primitive; `□A` derived; no witness
  types.
* No forgetting `⇑`, no walk, no witness types (user, 2026-12-10; spec §6, checks 4-5 and the decision entry).
* `□`, `◇`, `◇_x` kept as derived notation and used wherever possible (user, 2026-12-10).
* Strong laws as one table of (map, arrow kind) surjectivities with one `cover` rule (user, 2026-12-10).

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
  * `dia w`: a possible object's content, landing at `w`;
  * `opn`: unwrap `◇⁰_y B`.

  Where an address lives is syntactic (`Addr.pos`).  `x.box l` is `x.app l .at l`.
* **Types** are raw (`Ty`): `base`, `unit`, `prod`, `nu`, `at`, `opn`, `dia`, with `Ty.box A := nu (at ▢0 A)`.
  Well-formedness relative to a tree and a position comes next, as a predicate (V13's `Tree.Ref` style).

### 7.2 Semantics: an untyped universe, types as predicates

The carriers of `ν.B` depend on the worlds and objects that `B` mentions.  So model fields cannot be indexed by
syntactic types without circularity (the type of a field would depend on the interpretation, which depends on the
fields).  Proposal:
* **Values.**  A model has one type `Val` of values, with pairing (`pair`/`fst`/`snd`, surjective), a unit, the
  function symbols, `app : Val → W → Val` (a family at a world) and `cont : Val → W → Option Val` (a possible
  object's content, `none` where absent).
* **Types are predicates.**  `⟦T⟧ η bs w : Val → Prop`, where `η` gives worlds to positions and values to roots,
  `bs` gives worlds to bound indices, and `w` is the world where the object is held.
  * `⟦@u A⟧ … w = ⟦A⟧ … (world u)`.
  * `⟦◇⁰_y B⟧ … w x = (y present) ∧ ⟦B⟧ … w x`.
  * `⟦ν.B⟧ … w x = nuOK w P x`, with `P v = ⟦B⟧ η (v :: bs) w`: `B` is read at `w`, since ν keeps the focus.
  * `⟦◇A⟧ … w x = posOK w P x`.
* **Carriers are general** (not all families).  The model gives `nuOK w P` and `posOK w P` for each world and
  each semantic family `P : ∀ v, R w v → Val → Prop`, with:
  * evaluation into `P`;
  * injectivity: an object *is* its values.

  The carrier depends only on the semantic family, so syntactically different but equivalent `B`s share it.
  This removes most of the substitution burden.
* **Addresses evaluate untyped**: `app`, `cont` and the projections; `at` and `opn` leave the value unchanged.
  Typing is a theorem, as V13's `Env.Fits.get`.

### 7.3 Open choice: what guarantees that every term denotes

V13 made this a **theorem**: models interpret the combinators (`Comb`, `Frame.Ops`, injective evaluation), and the
model definition mentions no terms.  With dependent `ν`-families the combinators become complicated (families
depending on other worlds' values).

* **(a) Henkin-style.**  A model is *full* when every term's family lies in the carrier.  Soundness is stated for
  full models, and the canonical model is full by construction.  This is standard for general models and much
  smaller, but the definition of a model mentions terms.
* **(b) Combinators**, as V13: term-free models, at the cost of a combinator algebra for ν-families.

Leaning (a) for the prototype, since it tests everything else.  (b) can be added later if the term-free model
definition matters for the write-up.  **To decide (user).**
