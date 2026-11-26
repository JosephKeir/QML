# QML v12m: roadmap *(2026-10-03; status table 2026-11-06)*

This supersedes the "Order of work" and "START HERE" blocks of `v12-modal-extensions.md` §9, which
predate the semantic-annotation work (§10.23–10.41) and still describe the retired `◇`-equality
package.  Design detail stays in `v12-modal-extensions.md` (per axiom) and `v12-arrow-canonical.md`
(the network/arrow canonical model); this file only orders the work.

## Where things stand

| Flags | Sound | Complete | Canonical model |
|---|---|---|---|
| K, T (weak, strong), D (weak, strong), 4 (weak), any combination without B | ✓ | ✓ (+ strong completeness, compactness) | the tree (`Canon.*`) |
| weak B with any of T, D (both strengths), without 4 (`NoFour`) | ✓ | ✓ (+ strong completeness, compactness; every presented context) | the network (`BArrow.*`) |
| strong B, rows 1–2 (carriers `□□A`, `◇_y□A`), with T and D in either strength, 4 off | ✓ | ✓ (+ strong completeness, compactness; every presented context; T added 2026-10-20, `v12-modal-extensions.md` §11.21) | the network, strong chain (`bdataS`) |
| strong B, rows 3–4 (row 3: B's unit `A → □◇A` read per arrow; row 4 the same along `◇_y`; flag `BStrongW`), with T (strong form, `WCoh`) and D (either strength), 4 off | ✓ | ✓ (+ strong completeness, compactness; every presented context; 2026-10-22, `v12-modal-extensions.md` §11.23: the per-arrow reading — model law `posBack_exists`, rule `ret_realise` (`ret_route` derived, `Proof.ret_route_node`, and removed), every edge doubly witnessed; the uniform-carrier design with named back witnesses abandoned, record branch `record/b2-named-witnesses`) | the network, strong chain (`bdataS`, `LimitEx.ofW`) |
| 4 with its strong forms (the lift `FourStrong`, `FourStrongW`, either or both, independently), T and D (either strength), B off | ✓ | ✓ (+ strong completeness, compactness; every presented context; `GArrow.completenessG_presented`, 2026-10-25; T by D-H3 and the leaf calculus; `FourStrongW` without `FourStrong` under T by the leaf-valued root action, `RootKeepLaws`) | the growing tree (`GArrow.*`, `gmodel`) |
| 5 with 4 (K45, KD45 with any lifts; S5 with every strong form; KB5, KDB5 weak, with or without lifts); B with 4 means 5 | ✓ | ✓ (`completenessCube`; the cluster model `GArrow.cmodel`, the hub `Model.cone` for K45/KD45 without both lifts, the root's loop for KB5/KDB5) | the cluster on the growing tree |
| **`Opt` on** (branch `wip/in-atom`): K, D (either strength) | ✓ | ✓ (`OCanon.completeness`, 2026-11-12; every presented context) | the `Opt` tree (`OCanon.*`), `Ind` equality, no shapes |
| *Exceptions (recorded, possible gaps):* KB5 with strong B (KDB5 strong read as S5 strong); `FiveStrong` without `FourStrong` in K45/KD45 (incomplete as ruled, outside the cube); **5 without 4, K5 and KD5, weak and strong** (sound; incomplete as ruled, missing `five_rigid`; no construction: an amalgamation obstruction, saturation the most promising route, judged not worth it) | ✓ where stated | — | — |
| 4's converse (`□□A → □A`, density; beyond the cube, see milestone 4) | not stated | — | — |

`here_beta` stays general: §10.18 is decided (keep).

**How many systems (2026-11-06).**  `ModalSys` has 12 Boolean flags, 4 096 assignments.
* **1 408** satisfy `ModalSys.CubeSys`, so `completenessCube` covers them.
* **372** remain after merging assignments that differ only in a flag no rule or law can see: a strong form whose rules and laws all need its weak form off (`TStrong` without T, `BStrongW` without strong B, 4's lifts without 4, `FiveStrong` without 5).
* **67** distinct logics remain after merging assignments whose model classes coincide.  The laws are implied, so by soundness and completeness of each the theorems coincide too:
  * T gives D;
  * strong T gives strong D;
  * strong D gives D;
  * D with strong B rows 3–4 gives strong D (`posSerial_of_posBack`);
  * T with 5 gives B;
  * 5 with T or B gives both of 4's lifts (`Model.boxLift_of_reached`);
  * 5 with the `□`-lift gives the gather.
* *By family:* K 1, D 2, T 3, KB 3, KDB 5, KTB 7, K4 4, KD4 8, S4 12, K45 4, KD45 8, KB5 1, KDB5 2, S5 7.  B with 4 is B with 4 and 5.
* *Not covered:* KB5 with strong B, `FiveStrong` without `FourStrong` in K45/KD45, and 5 without 4 (K5, KD5, weak and strong).


T is finished (§10.41): every component is sound and complete at every content type.

## The two canonical models

Everything ahead turns on this.  The **tree** (`QML_v12m_Canon*`) is staged by depth; successors are
worlds one deeper, and a successor sees `u.box` at an address (`succAddr`).  The **network**
(`QML_v12m_B*`) is a fair ω-chain of worlds whose languages are root-only (`ctxOf l`); an arrow is a
renaming of roots (`img`, `stg`), and pushing the canonical environment along an arrow is reading
the target's canonical environment through a substitution (`boxPush_canon`).  The tree cannot do B
(no route back); the network now does weak T too (milestone 1).

## Milestone 1 — B with T (KTB)  ✓

**Why weak T is not the cheap half.**  `WFF.here` and all six `Here` rules are gated by weak T alone
(`hT : ModalSys.T = true`); only `T_dia` needs `TStrong`.  So the network model has to host the whole
`Here` layer even for weak T — extents containing the identity arrow, realisation read off the
theory, shape tags, `Ind`, models proper.  Strong T then adds one thing: the chain's term query
(`World.retW`).  Weak and strong T with B are therefore one milestone in two steps, and most of the
cost is in the first.

**1a. Scoping — done** (`v12-arrow-canonical.md` §9, 2026-10-03).  Findings:
* the `□` case at the identity arrow is easy (`sat_boxHere`; collapse need not be a substitution);
* **the real new work is syntactic**: under T, `u.here` is a projection, so a root-only box view
  contains `r.here.q.box` too, and `VarType.bc`/`arrowS`/`arrowIdx` need a T-aware form
  (`bc(□A) = A × bc(A)`) across the B syntax layer;
* `Here` layer: **share** the theory level (restate over `StageSys`, adapter for `BWorld`),
  **port** the model level (`rden`'s `◇` clause, shapes by arrow images, a decoder that inverts
  arrows — needs a new `imgInj` from the construction); no migration.

**1b. Weak T + B**, in the order of `v12-arrow-canonical.md` §9.4:
1. ✅ **Syntax** (2026-10-03, `v12-arrow-canonical.md` §9.5): T-aware `bc` (`bcB`), `itemAt`, `here`
   in projection paths; everything up to `BData` now needs only 4 off (`ModalSys.NoFour`).
   `imgInj` moves to step 4.
2. ✅ **Theory-level `Here` layer over `StageSys`** (2026-10-03, `v12-arrow-canonical.md` §9.6):
   shared by both models; `BWorld` adapter (`QML_v12m_BStaged`), root-form `BWorld.exW`.
3. ✅ **Model, below the instance** (2026-10-03, `v12-arrow-canonical.md` §9.7): own arrows (`RT`,
   `irrefl`), extents with the own arrow, `rden` and `extract` there, the frame.  The `□` case moves
   to step 4: the `Model` instance needs shapes under T.
4. ✅ **Shapes on the network** — 4a ✅ (§9.8: shape layer, tags, `Model` instance under weak T);
   4b ✅ (§9.9: canonical environment and `interp_canon` under weak T); 4c ✅ (2026-10-03, §9.10:
   leaves by arrow images under exact levels, decoding by the own arrow and a network arrow
   together — no `imgInj` needed — tags determine annotations; `Ind := Rel`; the truth lemma's
   `□`/`◇` (own arrow) and `here` cases; canonical `IndInvariant`).  The truth lemma and models
   proper now hold under `NoFourNoTS`.
5. ✅ **Statements** (2026-10-03, `v12-arrow-canonical.md` §9.11): `NoFourNoTS` (4 off, strong T
   off) replaces `NoTFour`, which is gone; completeness, strong completeness, compactness, every
   presented context.  Nothing beyond the flag class had to change.

**1c. ✅ Strong T + B** (2026-10-03, `v12-arrow-canonical.md` §9.12).  No new operation: strong T's
existential `∃y:◇A. Here y t` is a theorem (`Proof.retEx`, by `T_dia` and `∃`-introduction), so the
network's Henkin witnessing gives `retW`; `posRet_exists` then as in §10.41.  The flag class is
just `NoFour`.

**Milestone 1 is done.**

*Done when:* completeness, strong completeness and compactness for every 4-free flag set
(K, T, D, B, both strengths of T and D).

## Milestone 2 — strong B

Next while B is in mind (user, 2026-10-03), and the closest relative of what milestone 1 builds.
The design is decided: **relational**, a predicate `Back u t` — "some round trip returns `u` to
`t`" — with the forced ∀-out/∃-back pairing (`v12-modal-extensions.md` §9, decision of
2026-09-25).  What `Here` taught that should carry over:
* *a predicate, not an equation*: the returned value has no canonical name, exactly as `Here`'s
  content has none — so read it up to indistinguishability (`Ind`), not identity (§10.23, §10.33);
* *atoms in the theory*: if `∃t. Back u t` (or its analogue) is valid but not derivable, the chain
  must add the atom, as it does `Here` for strong T (`Model.sat_here_ex`, `World.retW`), and the
  canonical model reads the datum off the atom (`realised_of_here`);
* *rules about the predicate, not computations*: elimination/introduction across two readings, a
  β-like commutation with hole-filling, and Leibniz for its content (`here_eq`), each checked for
  closure under `Proof.subst` from the start (§10.11);
* *shapes*: whether the frame condition needs shape tags, as `Here` did, is the first thing to check.

Start by writing the frame condition and the rules, then check them against the model's β-laws
before building on them (the lesson of §10.10).

**Design pass done (2026-10-03, `v12-modal-extensions.md` §11):** all four witnessed/unwitnessed
rows as one leg-parameterised predicate; `Back` asserts its out leg is nonempty (so functionality is
unconditional and surjectivity takes `◇⊤`); unique return arrows (relational frames) for
functionality.

**Decided (2026-10-03, `v12-modal-extensions.md` §11.9): the hybrid.**  Relational atoms (`Here`,
`Back`) where both ends of a route can be named at the origin; ∃-elimination rules, with no
positivity condition, for objects born elsewhere — strong B's `B_ret` for a child's items coming
home, and later 4's lift and 5's carrier principle.  T stays relational.  `B_ret` checked on paper
(§11.10): sound on relational frames, closed under substitution, derives `P`, and the canonical
construction goes through in outline (extended back-transfer, commit at birth).  The remaining
paper items are settled in §11.11: the home reading by item kind (`B_ret` needs a witnessed,
leg-parameterised form), the own arrow under T (collapse plus `back_here`), `back_fun` derived from
`back_joint`.  **`◇`-typed contents** (§11.12, decided with the user): first build `◇`-free; then lift
by making canonical `Ind` the equivalence generated by the atoms (`Here` co-naming, `Back`
co-returning) and gating shapes by `T ∨ strong B` instead of T, with a T-free leaf decoder (typed
`arrowIdx` injectivity, `imgInj`).

**Revised (2026-10-03, §11.14): the returning possibility replaces `B_ret`.**  A formula former
`◇[d ↦ t] Φ(d)` — "possibly a necessary object `d` with `Φ(d)` whose content comes back here as
`t`" — with existence, elimination (with carriers), β, monotonicity, Leibniz and a T-rule.  Born items
are then relational too, so the dividing line is just *does the route return?*: all of T and strong
B relational, 4's lift and 5 existential.  Checked on paper: substitution, the canonical truth-lemma
case (the construction's invariant becomes an atom invariant, and committing a born item becomes
Henkin witnessing), and `back_joint` reduces to `back_pair`.

**Implementation plan (2026-10-03, draft).**  Scope of the first build: rows 1–2 (carriers `□□A` and
`◇□A`; out leg plain or witnessed), `◇`-free contents, frames with unique ways home.  Steps in the
style of milestone 1, each ending green and committed:
1. **Flags and frames.**  `ModalSys.BStrong` (requiring `B`); a frame law
   `homeUnique : BStrong = true → ∀ {v w}, Subsingleton (R v w)`.  Every existing canonical frame is
   relational (`Prop`-valued), so the law holds by `Subsingleton` of proofs; soundness of existing
   rules does not use it.
2. **Syntax.**  Two `WFF` constructors, gated by `BStrong` as `here` is by T:
   `back (L : Leg) (s : Term σ Γ (L.carrier A) b) (t : Term σ Γ A a)` and
   `ret (L : Leg) (t : Term σ Γ A a) (Φ : body in the out leg's view with d : □A bound)`, where `Leg`
   is an inductive with the plain and witnessed out legs (`nec`, `pos x`), to be extended with
   witnessed back legs for rows 3–4 without touching `WFF` again.  Content type restricted to
   `◇`-free in the constructors (lifted later, §11.12).  Then the mechanical ripple through every
   recursion on `WFF` (mono, subst, collapse, shift, size, instantiate, countability, decidable
   equality, …) — some thirty files, mirroring how `here` threads through them (§10.16).
   *Done (2026-10-03), as built:* `BLeg` is `nec | pos` with `BLeg.carrier` giving `□□A` or
   `◇□A` (the witnessed leg's witness is the carrier itself, so no variable in the leg); `ret` has
   no leg — it ranges over every successor, and the witnessed form comes from the bridging rule
   `Back x s, ◇_x Θ(x.dia) ⊢ ◇[d ↦ s] Θ(d)` (step 4).  `sat` is in already (`Model.Backs`), so step
   3 is the model law and the soundness lemmas.  `ModalSys.NoB` now also turns strong B off (it
   needs weak B), which dismisses both formers in the tree's truth lemma.  **Temporary:** B's
   network does not build strong B's worlds until step 5, so for now `ModalSys.NoFour` (which
   every B completeness theorem assumes) also turned strong B off (`noBStrong`); step 6 replaced
   it by `noTStrong` (strong B ⇒ T off).
3. **Semantics and soundness.**  `sat` clauses (`Back`: out leg nonempty, ∀ out ∃ home, `Ind`;
   `ret`: ∃ out, ∃ `d`, `Φ(d)`, home value `Ind t`); a `Model` field `backRet_exists` per row
   (surjectivity, after `Ind`); a `SemBack` file with one soundness lemma per rule, using
   `homeUnique` and `IndInvariant`.
   *Done (2026-10-03), as built:* **one** law, `Model.backRet_exists` (row 1, `◇`-free contents,
   given a way out); row 2's carriers come from row 1's by strength over a nonempty extent, so it
   has no field (to be checked when row 2's `B_strong` is stated in step 4).  `QML_v12m_SemBack`
   proves the rules at the level of values over a generic out leg (`Model.RoundTrip`), to which
   both rows' carriers unfold (`backs_nec_boxtm`, `backs_pos_diatm`): `ne`, `elim`, `intro`,
   `of_def` (weak B), `map` (β), `pair` (`homeUnique`), `own` (T), `ret_exists` (weak B),
   `ret_counit` (no carriers), and surjectivity at a fresh carrier (`sat_back_ex`).  Hole formulas
   are `WFF.holeRead` / `Model.holeSat`.  **No congruence law on `Ind` is needed:** in a model
   proper, `Ind` to a *named* object at a `◇`-free type is equality (`Model.eq_of_ind`, the slot
   formula `z = t`), so β, pairing and the own arrow are equations.  Left to step 4, where the
   syntax is fixed: the WFF-level forms of each lemma (the readings `◇□ψ⟨bd⟩`, the mapped and
   paired carriers, `u.here.here` by collapse), `back_eq` (immediate from `sat_eqRec`), and the
   returning possibility's extension form, carriers in elimination, β, monotonicity, Leibniz and
   T-rule.
4. **Proof rules.**  `back_counit`, `back_unit`, `back_ne`, `back_beta`, `back_eq`, `back_pair`,
   `back_here` (T), `back_def`, `B_strong` (∃-elimination per row, as `T_dia`); `ret_exists`
   (extension form), `ret_counit` (with carriers), `ret_beta`, `ret_mono`, `ret_eq`, `ret_here` (T);
   `Proof.subst` cases; soundness assembled.  `back_fun` as a derived rule.
   *`Back` half done (2026-10-04):* the nine `Back` rules are in `Proof`, with `Proof.subst` cases
   and soundness.  They are stated once over the out leg — `OutLeg` (`QML_v12m_BackSyntax`): `nec`
   or a witness `pos y`, with its view, `◇`/`□` (`OutLeg.dia`, `OutLeg.box`) and the atom of a
   carrier given by its body (`OutLeg.back`), all of which substitution acts on definitionally.
   Hole formulas and terms are `WFF.holeRead`, `Term.holeRead`.  `back_eq` is stated at any carrier
   term and leg; `back_here` concludes the equation `u.here.here = t` (two collapses, `◇`-free);
   `back_def` takes its definability premise as one formula `∀z. θ(z) → z = t`; `B_strong` is row 1
   only, with the premise `◇⊤`.
   *Returning-possibility half done (2026-10-04):* ten `ret_*` rules, with `Proof.subst` cases and
   soundness.  Design (a), chosen with the user: `ret` keeps its **single** binder `d : □A`, several
   items being one paired item, and two body substitutions move between forms — `WFF.bodyRepl`
   (the item becomes a term over a new one) and `WFF.bodySplit` (two items become the components
   `Term.boxFst`/`boxSnd` of one); hole readings inside a body use `WFF.holeAt`/`Term.holeAt`
   (any depth).  The rules: `ret_new` and `ret_ext` (existence, as `∃`-eliminations with a fresh
   value; `ret_ext` adds a companion item, its subproof's hypothesis a weakening so `Proof.subst`
   goes as for `T_dia`), `ret_counit`, `ret_back` (a carrier joins the item — with elimination and
   monotonicity this is elimination with carriers), `ret_mono`, `ret_dia`, `ret_beta`, `ret_eq`,
   `ret_here` (T) and `ret_bridge` (a `Back` atom plus a possibility, either out leg).  Each body
   substitution commutes with an outer substitution by `WFF.subst_comp` (`WFF.subst_bodyRepl`,
   `subst_bodySplit`).  **Not done:** `back_fun` as a derived rule (needed only in step 5).
   *Lifted to every content type (2026-10-04, `v12-modal-extensions.md` §11.15, phase L1):* step 5
   found that the network commits items with `◇`-typed contents, so the `◇`-free first build could
   not be finished; with the user's agreement strong B now works at every type.  A model proper
   gains two congruence laws on `Ind`; `back_here` is substitutional; `ret_back` became
   elimination with a carrier, `ret_counitC`; `back_def` stays `◇`-free.  L3's model side is done:
   shapes are gated by `ModalSys.shaped` (`T ∨ strong B`); the network's T-free leaf decoder moved
   to L4.  L2 is done: the network's `Ind` is attested by single atoms (`BData.Att`, §11.16),
   and the tree is unchanged.  Next: L4 (the network, step 5 proper, with `Att`'s `back`
   constructor and the T-free decoder).
5. **The canonical network.**  The hard step:
   * the **atom invariant** replaces the back arrows' necessity transfer (`Transfer` becomes a
     consequence), and committing a born item becomes Henkin witnessing of `ret_exists` (in `BLocal`,
     `BNet*`);
   * **commit at birth** for `Back`-carriers (`∃t. Back u t` decided at `u`'s stage, image the `exW`
     root);
   * a new network operation giving every `ret` atom a child, as `exX` does for `◇_x`, with fairness;
   * `backRet_exists_canon` by Henkin witnessing (as step 6 of milestone 1); `BTruth`'s `back` and
     `ret` cases; canonical `Ind` unchanged at `◇`-free types.

   *Status (2026-10-09), built for strong B **without T** (T is combined afterwards, §11.20):*
   L4a–e are done (`v12-modal-extensions.md` §11.17, §11.20).  The invariants (`RetInv`,
   `RetInvW`, `RetInvX`, `RetInvWD`; `RetData`, `GoodS`), the realisation steps, aliases, the four
   returning successors (`mkRet`, `mkRetX`, `mkRetD`, `mkRetXD`, with the K-laws `ret_K`, `retx_K`,
   `retD_K`, `retxD_K` derived; the fourth needed the rule `ret_unitWD`) and a kind on back arrows
   (`bkind`, content `bcx`) are in; the chain is `netS` with the fair schedule `schedS`
   (`QML_v12m_BNetS`: `goodS_netS`, `ext_netS`).  Commit at birth for `Back` carriers turned out
   unnecessary, and `back_def` was replaced by `back_ret` (user, 2026-10-09; `Back` as the definite
   description of `ret`).  **Decided (user, 2026-10-10, §11.20):** at `◇`-typed contents `Back`
   reads a model primitive `Ret` ("comes back as", keyed on round-trip data, laws in models
   proper), as `Ind` is; built (semantics, soundness, the rule `back_eqC`).  **L4f so far:**
   aliases persist (`packRoots`, `alias_interch`), canonical `Ind` = related representatives, the
   T-free decoder with injective images (`ImgInj`), the pair law on carriers' data, back-witness
   arrows in extents and the strong chain (`StrongChain`, E1 steps 1–2), and the fourth returning
   successor (§11.20), the returning invariants at the limit (E1 step 3, `lretAt`), and canonical
   `Ret` with its laws (step 4; `ret_counitC` now leg-indexed; `Ret_fwd` from `bdataS`'s
   `backRel`/`backRelX`, `QML_v12m_BBackTail`).  Step 5 begun: sizes, `back` membership ⇒ truth,
   `back` truth ⇒ membership on both legs at every content type (`QML_v12m_BBackTruth`,
   `QML_v12m_BBackLimit`; new `BData` field `unl`), plan in §11.20.
   `ret` truth ⇒ membership for all four forms (both legs, every shape;
   `QML_v12m_BRetTruth`, `QML_v12m_BRetTruthW`; `ret_eq` generalised to `ret_eqS`, and β on
   the possible part `ret_mapD` added after an audit of necessary vs possible parts, §11.20).
   `ret` membership ⇒ truth for all four forms (both legs, every shape; `QML_v12m_BRetOut`).
   The cases are wired into the truth lemma (`BData.StrongTruth`, `bdataS_strongTruth`), and
   the canonical `Ret` is a congruence (`BData.retCongr`, `bdataS_indInvariant`).  **Done.**
6. **Statements (done, 2026-10-11).**  `NoFour.noBStrong` is replaced by `noTStrong` (strong B ⇒
   T off, for now); `exists_canonB` picks the strong limit under strong B, so completeness
   (every presented context), strong completeness and compactness hold for strong B with T off,
   rows 1–2, at every content type.
7. **Strong B with T** (`v12-modal-extensions.md` §11.21, planned 2026-10-11).
   * *Back commitments under T*: a born root's `here` items must come back, coherently with the
     object.  An equation works only when `□` contents are `◇`-free.  In general: a new shape
     `boxT` (value = the whole image `bc(□A)`), an existence rule and a `ShapeMap` `packT`;
     the user decides.
   * *The own arrow in the truth cases*: products are derivable; witnessed shapes, the `◇_x` leg
     and `Back` row 2 are not.  Proposed: `ret_hereS` (every shape and leg) and `back_here` on
     the leg; the user decides.
   * *One name per leg under T*: resolved on paper (`here_intro` at `⊤`).
   * *Then*: flag-generic obligations, pull-backs and births; `hT` dropped from the network and
     the limit; `NoFour.noTStrong` removed.
   * **Done (2026-10-20).**  `NoFour` is 4 off only; `bdataS` takes no `hT`, and completeness,
     strong completeness and compactness hold for strong B with T.
Then rows 3–4 (multi-labelled edges, per-witness components) and `◇`-typed contents (§11.12).
**Main risks:** step 5's refactor of the back arrows (the invariant changes shape); step 2's ripple
is large but mechanical.

## Milestone 2a — 4's four cases, and 4 with T, D, B  ← next *(2026-10-22)*

Paper pass: `v12-modal-extensions.md` §3 4, "4's four cases".  Weak/strong × `□`/`◇`:

1. **Weak `◇`, `four_dia`** (missing; part of `Four`): `x.keep : ◇A` in the `□` view, the extent
   pulled back along the arrow; rule `◇◇_{x.keep}(shift φ) ⊢ ◇_x φ`.  In the tree, with T and D.
   Risks: a label for a restricted possible object when shaped (an action of arrows on roots), a
   `keepE` for `◇` entries in substitution, the own arrow under T.
   * **Done for K4 and D4 (2026-10-23)**, staged to unshaped systems: sound, and complete over
     relational frames — canonical worlds record their parent (`extent_keep`).
   * **Done for T + 4 (2026-10-23)**: the model law `posShape_wf` (Finding 4's invariant), rule
     `here_keep`, extents and contents by realisation, `WFF.realiseAtA_shift_keep`; the staging
     gate is gone, so weak `◇`-4 holds with every flag combination without B.
2. **Strong `□`, the lift**, per arrow: `O.dia (∃n:□A. φ(n)) ⊢ ∃m:□A. O.dia φ(m.keep)`.  Tree, with
   a stepwise (Barcan-style) child construction.
   * **Both strong forms complete with T and B off (2026-10-24)** on the growing tree, at root
     languages (`completenessG`; `v12-modal-extensions.md` §3 4, "The canonical model on the
     growing tree, built"); presented contexts, strong completeness and compactness 2026-10-25
     (`GFlat`).
   * **T + 4 complete (2026-10-25)**: strong 4 lifts generators (D-H3), tags determine
     annotations (`ann_eq_of_grden`, `GLeaf`/`GLeafInj`); the `here` case (`ghere_truth`) and
     `IndInvariant` (`GInd`) as B's.
   * **The `◇`-lift without the `□`-lift under T, complete (2026-10-25)**: the leaf-valued root
     action (`GKeep`) and address shapes (`GTemplate`) replace the shape templates, and
     `ModalSys.FourCoh` is gone (§3 4, "Phase 2b").  Every combination of 4's strong forms is
     complete with T and D, B off.
   * **One theorem for every system without B (2026-10-25)**: `ModalSys.NoB` is just "B off"
     (the temporary `noFourStrong`/`noFourStrongW` are gone, and the growing tree's `NoSym` is
     folded into it).  The staged tree asks `ModalSys.StagedSys` (B off, and 4's strong forms off
     when 4 is on).  `QML_v12m_NoBComplete.lean` dispatches on 4: ⭐`completenessNoB`,
     `provable_iff_validNoB`, `model_existenceNoB`, `strong_completenessNoB`, `compactnessNoB`,
     for every well-formed presentation.
3. **Strong `◇`, the join**, per arrow (as `posBack_exists`):
   `◇∃y:◇A. ◇_y(shift φ)(y.dia) ⊢ ∃z:◇A. ◇_z φ(z.dia)`.  Needs witnesses added to a world after its
   successors exist: the network, or an ω-chain tree.
4. **4 with B — deferred to milestone 3 (decision, user, 2026-10-23).**  4 is designed with B off
   throughout.  B + 4 frames are euclidean, so by flag closure (`v12-modal-extensions.md` §4) B + 4
   must include 5's object-level components (KB4 = KB5 propositionally), as `WCoh` makes
   `BStrongW ∧ T` include strong T.  So B + 4 comes after weak 5 is designed, by closure, rather
   than by solving round-trip coherence on its own.

## Milestone 3 — B with 4, and S5 (5 itself)

The open question is **round-trip coherence** (`v12-arrow-canonical.md` §4, §8 q. 1): with 4 and B,
every out-and-back route through different successors must return the same value.  Conjecture:
coherence is the shadow of flag closure, supplied by 5's object-level component
`◇□χ(u.keep.box) ⊢ □χ(u.box)`.  So this milestone starts with **designing 5** (no flag, rules or
frame condition exist yet) and testing the conjecture; if coherence fails, these systems are
complete only over arrow frames, which is a decision about the intended semantics.  Strong B's
`Back` (milestone 2) is likely to be what states the coherence.

**Plan (2026-10-25, paper; `v12-modal-extensions.md` §3 5, "5: scope and plan").**  5 follows B
and 4's strategy.
* *Frame.*  An operation `side a b : v → s`.
* *Weak 5.*  `x.side` (`Pos(w) → Pos(v)`) with `five_dia`, `five_dia_back` and `five_box`, through
  a side translation `sideTr` (5's `shift`, partial without 4).
* *Strong 5.*  The gather, per arrow: `◇∃n:□A. □(sideTr χ)(n.box) ⊢ ∃m:□A. □χ(m.box)`.  There is
  no strong `◇` for 5 alone.
* *Without 4.*  Weak completeness needs no outward principle: the values of `v`'s objects along
  side arrows are named at the target, as weak B's back values.
* *Canonical model.*  A cluster network: relational clusters, sibling arrows, late roots.
* *With 4.*  The coherence component is `five_box` with a `keep` parameter, which is the step-4
  test of the conjecture.
* *Order.*  Paper P1–P4, then flags and semantics, then syntax, then K5/KD5, K45/KD45, strong 5,
  B + 5 (closing B + 4 by closure), S5, and one theorem.
* *Decisions.*  F1 and F3 decided (user, 2026-10-29); F2 deferred to paper check P2 (lean:
  K45 first); F4, F5 open.

**Progress (2026-10-30).**  Steps 1 (semantics) and 2 (K45 rules) are built.  The K45 canonical
model is the root-centric cluster model on the growing tree (`v12-modal-extensions.md` §3 5, "The
K45 cluster model: design pass against the code").  Built so far: names by origin (N1,
`glorigin`); `GCluPre` (`□`-uniformity along edges and paths, `box_cluster`); `GCluNames`
(`names_unique`); `GCluDia` (`◇`-uniformity, R2); `GCluOrig` (one canonical preimage along
paths, uniformity for it; names forward; the round trip is weakening, R4); `SubstFaithful`
(substitution reads only η-faithful addresses); `GCluDom` (denotations, stage independence,
and R4 in the model: at modal types every world defines what the root defines); `GCluTr` (the
path translation's round trip); `GCluFunc` (the function algebra); `GCluModel` (the model);
`GCluTerm`, `GCluTruth` (the truth lemma); **`GCluCompleteness`: K45 and KD45 with both lifts
complete** (presented contexts, strong completeness, compactness), and dispatched in
`NoBComplete` (`NoB.fiveCluster` in place of the temporary `noFive`).

**S5 with both lifts complete (2026-10-31).**  The cluster model carries T, strong T and weak B
(`CluFlags`: 5, both lifts, `B → T`, strong B off), so the `C` theorems cover K45, KD45 and S5, with
`B` on or off; `NoB.fiveCluster` no longer asks for T off.  `QML_v12m_CubeComplete` states it all once
(`ModalSys.CubeSys`, `completenessCube`).

**Strong B on S5 complete (2026-11-01).**  `CluFlags` has strong B with weak B, no hypothesis of
strong B being off remains, and `CubeSys.strongB` asks only for weak B: with 4 that gives 5
(`four_B`), so 4 on is the cluster and 4 off the network.  `ModalSys.S5Strong`, every flag on, is
in the cube (`ModalSys.S5Strong_cube`), with `completenessCube`, `strong_completenessCube` and
`compactnessCube`.  The truth lemma is `GCluRet`, `GCluRetOut`, `GCluRetW`; the congruence `GCluCongr`.
**Weak KB5 and KDB5 complete (2026-11-01):** the root's self-edge, no new rule (`QML_v12m_GLoop`, `QML_v12m_GLoopStep`,
`QML_v12m_GLoopLimit`, `QML_v12m_GCluLoop`), in the cube as `ModalSys.KB5_cube`, `ModalSys.KDB5_cube`.  Strong B on them is checked on paper
(`v12-modal-extensions.md`, "Strong B on KB5 and KDB5"): with 4 and B it makes arrows unique, so KDB5 gets S5's arrow frames (`Frame.exists_unit_of_serial`), and with T off it needs new rules, a `Here` without T and about
9 500 lines redone.  **Decided (2026-11-01):** KDB5 with strong B is read as S5 with strong B, and KB5 with strong B is a **possible gap**: review it once everything else is finished, and fill it only if it
still seems worthwhile.  **The open lifts are scoped (2026-11-01, `v12-modal-extensions.md`, "The open lifts: scope"):** committing cluster arrows is superseded.  **Every S5 column is complete (2026-11-01):** T and 5 prove
4's lifts (`QML_v12m_LiftT`, `ModalSys.S5NoLift_cube`, `ModalSys.S5StrongNoLift_cube`).  With T off, `Proof.loop_tup`'s statement is valid in every model and not derivable without the lifts ("The countermodel check", on paper), so those cells were incomplete as ruled.  **The rule is added (2026-11-02):** `Proof.five_refl`, U with objects, `QML_v12m_LoopHat`, `QML_v12m_SemRefl`, `QML_v12m_LoopHatSubst`, sound and closed under substitution, both rows (`v12-modal-extensions.md`, "The proposed rule", "Built").  No completeness proof uses it yet, so those cells stay open.  **Every column of KB5 and KDB5 is complete (2026-11-02, "KB5 and KDB5 without lifts: the check"):** with weak B, `keep_lift` is derivable at both legs from the rule and closed T, through the `□` view tuple (`QML_v12m_LiftB`, `Proof.keep_lift_B`, `Proof.keep_lift_posB`, `ModalSys.KB5NoLift_cube`, `ModalSys.KDB5NoLift_cube`).  **The hub is checked on paper (2026-11-02, "K45 and KD45 without both lifts: the hub"):** it works with no new rule.  The tree's root is a virtual hub outside the cluster, the real root is a separate world on top (`Model.cone`), and `GClu*` should not change; 3 500 to 5 500 lines.  One correction: `FiveStrong` without `FourStrong`, T and B off, must leave the cube.  **Hub steps 1 and 2 built (2026-11-05):** the closed sentence `F` is a hypothesis of the lifts, every node holds it (`Good.ax`), with `HubOn` the tree's root is the hub, and the world asked about is in the network (`GNetSt.src`, the edge `src → []` committed by `realF []`, Henkin steps by `henkSrc`).  **Steps 3 and 4 built (2026-11-05):** the world asked about in the limit (`QML_v12m_GHubLimit`: `gsrcWorld`, `hstg`, `gltr_hub`) and the cone, generic (`QML_v12m_Cone`: `Model.ConeData`, `ConeData.cone`, `sat_cone`).  **Step 5 built (2026-11-05): K45 and KD45 with no lift by flag are complete** (`QML_v12m_ConeApex`: `ConeData.Keyed`, `sat_apex_box`, `sat_apex_dia`, `Model.interp_applyG`; `QML_v12m_GHubTruth`: `hubV`, `apex_box_iff`, `apex_dia_iff`, `hubData`, `hubTruth`; the dispatch's `noHub` guard replaced by `hubNoLift`; `ModalSys.K45NoLift_cube`, `ModalSys.KD45NoLift_cube`).  **Step 6 built (2026-11-05): every column of K45 and KD45 is complete:** `lift []` from the world asked about at every term of a type lifted by flag (`GNetSt.lift`, `hub_lift_total`, `hub_lift_limit`), `LiftEntOk` exempting the hub's edge, and the cone's lifts and gather from cmodel's (`hub_lifted`); the dispatch's guard is now only `FiveStrong → FourStrong` with the hub (`CubeSys.hub_fiveS`; `ModalSys.K45BoxLift_cube`, `K45DiaLift_cube`, `K45Strong5_cube`, `KD45Strong5_cube`).  Next for 5: K5/KD5, **not yet scoped for building** (2026-11-05, `v12-modal-extensions.md`, "K5 and KD5: where the scope stands"): they need new syntax (`x.keep` on `◇`-items without 4), substitution (F2: the witnessed shift into `◇_{y.keep}`; candidates (w) view item, (a) former, (a′) links) and the rules without 4; the model's precedent is the hub, with the apex seeing part of the cluster.  **F2 checked on paper (2026-11-05, "K5 and KD5: the substitution check, F2"):** (w) and (a) fail (an env holds only objects at its own world; joint reading would be unpaired); (a′) works as **links only**, `□[d ↦ t]` and `◇_y[d ↦ t]` gated by `Five` and not `Four`, shaped as `retS`/`retxS`, substitution structural, rules over the side view with generality by pairing, sound from the existing laws.  **U and the gather without 4 checked (2026-11-05, "K5 and KD5: U and the gather without 4"):** the gather is `five_box` with a necessary object carried (∃-elimination, link form); U with objects is needed in collapse form, `□∀k⃗ q⃗. (□[d⃗ ↦ q⃗]χ(k⃗.box, d⃗) → ∃c⃗. χ(c⃗, q⃗))`, with one law `side_loop` (`side (side a a) c = c`, T-off `side_refl`).  **The model checked (2026-11-06, "K5 and KD5: the model, the check"):** the precedent is B's network, not `GClu*` or the hub: the root's tree edges plus an arrow between every two non-root nodes (loops included), each committing the source's variables as roots of the target (plain by `five_box`, labelled by `five_dia`, at the source's parent; loops by U), no round-trip coherence without 4; `BData` is nearly the interface (its `symm`, `irrefl` and strong-B fields aside, plus a link transfer), leaning to generalise it; strong 5 adds a lift into the parent (GArrow's).  About 12 000 to 22 000 lines, low confidence.  Order: link syntax, rules with `side_loop`, U's `◇_x` row, `BData` (generalise or mirror), the K5 network, the model and truth lemma (weak K5/KD5), then strong 5.  **Step 1 built (2026-11-06):** `WFF.link`, `WFF.linkx` (gated `Five`, not `Four`), their semantics through `posSide`, every recursion over `WFF` and `sat_subst`; truth lemmas dismiss them by flag; `sat_cone` takes `Five → Four`.  **Correction:** a link binds a tuple of side images, a `DShape` (as `retS` an `RShape`): links do not nest at one arrow.  **Step 2, the weak rules built (2026-11-06):** `five_diaL`, `five_dia_backL`, `five_boxL` over `WFF.holeAt` bodies, sound (`QML_v12m_SemLink`, `sideOf_side`) and closed under substitution.  **Step 2 complete (2026-11-06):** the gather `five_gatherL` (either leg, `∃` conclusion; `necSide_exists` with `IndInvariant`) and U `five_reflL` (closed formula, the new frame law `side_loop`, `□` row only), sound and closed under substitution.  **Step 4 decided by audit (2026-11-06): generalise `BData`.**  Its model half depends on B only through fields that can be gated (`irrefl` by T, `symm` by B, `sep` and `unl` by strong B), and on 5 off in 13 places that K5 must fill anyway.  **4a built (2026-11-06):** `ModalSys.FourOff` (4 off, 5 any), which `NoFour` extends; `BData` and its imports under it; `irrefl` gated by T, `symm`, `unl`, `sep` and strong B's `backRel`, `backRelX` by `Five = false`.  Next: step 5, the K5 network.  **Design question found (2026-11-06, "step 5: the network, design"):** a link to a term `diatm y h` needs at the target a side image whose label contents are terms, not roots; (A) aliases (BAlias's precedent; `posSide_content` up to `Ind`) or (T) term contents in `BData`.  **(A) decided and its laws built (2026-11-06):** `posSide_content` up to `Ind`, and a model proper (`IndInvariant`) states `posSide_side` and `posSide_loop` up to `Ind` (lemmas where `Ind` is equality); the link rules' soundness goes through `holeSat_ind`.  Next: the K5 network.  **Gap found starting it (2026-11-06, "step 5: a gap, the links' structural rules"):** links have no structural rules (no K, no link-to-unit as a plain modality, no combining along shape maps), each needed by the network; proposed `link_K`, `linkx_K`, `link_map`, `linkx_map` after `K_box`, `K_dia`, `ret_map`.  **Decided and built (2026-11-06):** `link_K` (`K_box`'s shape, the slot a fresh eigenvariable), `linkx_K` (`K_dia`'s), `link_map` and `link_comap` along maps of tuple shapes (`DShape.Map`, either leg), `link_oneI` and `link_oneE` (a link to `()` is the leg's modality); sound and closed under substitution, no new law.  **Network: a coherence problem found before any code (2026-11-06, "step 5: the network, a coherence problem"):** the design's consistency argument assumes each arrow commits all of its source's items at once; incrementally, a determined side-image entry can clash with a `□`-item's Henkin image chosen earlier.  Options: (H) names through one cluster world, via a `◇`-gather that holds at cluster worlds; (C) constrained completions; (Q) a countermodel check.  **Paper check (2026-11-06):** strong and weak 5 part ways.  With the gather, every `□`-object and possible object of the cluster is named through one cluster world, so cluster arrows commit nothing of their own (GArrow's and `GClu*`'s shape, not B's network).  Without it no fix was found: the clash needs joint consistency of `□`-types and `◇`-types (interpolation-like), (H) fails since weak K5 can force the gather to fail below the root, and (Q) found no missing rule.  Proposed: strong K5/KD5 first by names through one world; weak K5/KD5 a possible gap for the final review.  **Alternatives for weak 5 scoped (2026-11-06, "Weak K5 and KD5: alternative constructions, scoped"):** six local constructions fail; the obstruction is private `□`-objects at cluster worlds (no gather), shared possible objects (side images) and completions one world at a time, met only by weak K5/KD5.  Left: a global (labelled) calculus, or a reduction to K45 needing a conservativity theorem.  **Decided (2026-11-06):** weak K5/KD5 are possible gaps for the final review; next, strong K5/KD5 by names through one cluster world (design check against `GArrow` and `GClu*` first).  **Finding (2026-11-06, "Strong K5 and KD5: the gather rule is too weak"):** strong K5/KD5 are incomplete as ruled.  `five_gatherL` transfers only `□`-facts, while `necSide_exists` is exact; `□(◇∃n. ◇P(n.box) → ∃m. ◇P(m.box))` is valid and not derivable (a symmetric countermodel).  Repairs: (R1) a `◇`-preserving gather, under a box; (R2) an identity form with a new former; (R3) drop them from the cube.  **(R1) scoped and withdrawn (2026-11-06):** a type-transfer schema with a list of `◇`s, no precedent.  **Proposed (R2′):** links with necessary components (`DShape.box`, binding every match), and strong 5 as the Barcan formula across `side`, `◇[e ↦ t] ∃n. Φ(n, e) ⊢ ∃m. ◇[⟨e, k⟩ ↦ ⟨t, m⟩] Φ(k, e)`; a paper check of the link rules under matching semantics first.  **(R2′) checked (2026-11-06): fails at the root.**  The rules mostly survive (maps restricted, `five_boxL` at necessary components only under a box, `five_gatherL` derivable), but at the root's successors matches are not unique, so `□[k ↦ m]` links break the truth lemma.  Strong 5's exactness holds only at cluster worlds, so any rule for it must be relativised as U is.  No help for weak 5.  Options: (R1) under a box, (R3) drop, or a U-shaped principle (not found).  **Precedent found and principle proposed (2026-11-06, "Strong 5: the precedent, and cluster rigidity"):** `back_joint`'s n-ary list was rejected for one binder (D1); possibilities do not combine, so the body moves as a whole.  Proposed `five_rigid`, `□∀q. (◇[e ↦ q] Φ(e) → Φ(q))` for `Φ` uniform (every atom under a modality; quantifiers outside over `◇`-types, and over `□`-types with strong 5): K5's rigidity of modalized formulas, with objects.  Paper checks listed.  **Checks done (2026-11-06):** the uniform class and the soundness lemma pass with the existing laws (`side a` is a bijection below a predecessor in any frame).  The `◇`-gather is valid and very likely underivable, so weak K5 is incomplete as ruled too.  **Check 4 fails:** the root's own necessary objects (nothing sees the root, so nothing names them) bring the weak obstruction back in strong K5, with the namer in the middle world's place.  K45 escaped through `keep`.  One route left for strong: the root as a possible object at the namer (a conservativity result).  **Last routes checked (2026-11-06, "Strong K5: the last routes, checked"):** the root's marker cannot exist (the root can force every possible object's extent into `P` while seeing `¬P`); a namer outside the root's view meets the same clash between two coordinators; arrow semantics keeps the `side_side` identifications that cause it.  The obstruction is amalgamation: private necessary objects with values at several worlds of a cluster that shares possible objects.  Proposed: strong K5/KD5 possible gaps too, with `five_rigid` noted as their missing rule.  **Decided (2026-11-06): strong K5/KD5 are possible gaps too.**  **A saturation construction scoped ("5 without 4: a saturation construction, scoped"):** deciding every theory first and identifying afterwards (arrows as realizations, possible objects paired by back-and-forth on uniform types) dissolves the obstruction, weak and strong.  But two-way realization inside a cluster needs saturated models of one size (a set-theoretic hypothesis or monster models) and new model theory for this logic.  Recorded for the final review.

**S5, paper check (2026-10-30; `v12-modal-extensions.md` §3 5, "paper check for S5").**
* Under T the root is in the cluster already (the empty path is an arrow).  So S5 is the K45
  cluster model with T, and weak B is free.  KB5 and KDB5 (no T) need the root's loop, so **S5
  comes first**.
* Round-trip coherence: for weak B it is flag closure, as conjectured.  Strong B needs one
  B + 4 rule, `back_keep` (a kept carrier comes back as its own value; sound by `homeUnique`;
  underivability still to confirm).  With it, strong B collapses in the cluster: rows 3–4 are
  free, and `Back`/`ret` reduce to kept carriers.
* First target: S5 with both of 4's lifts, `BStrong` off.  Work: names by origin under T
  (`here` projections), `keepOnly` cluster files, a cluster leaf calculus (identity root action),
  T's model fields, then completeness and the class `FiveCoh`.
* *Decided (user, 2026-10-30):* S5 first, as above; `back_keep` is added for strong B once its
  underivability is confirmed.

## Milestone 4 — completing the cube

**Done (2026-11-06), with exceptions recorded.**  Every cell of the cube is sound and complete except the possible gaps in the status table: KB5 with strong B, and 5 without 4 (K5, KD5, weak and strong).  Those are left for the final review (`docs/claude-memory/project_qml_possible_gaps.md`).

*Done when:* every flag combination of the cube (T, D, B, 4, 5, weak and strong) is sound and
complete, or the exceptions are understood and recorded.

**Beyond the cube (not owed by it; recorded only so they aren't lost).**
* *4's converse:* density, `□□φ → □φ` (`R ⊆ R∘R`), with the map `□□A → □A`.  A different axiom
  from 4.  The lift makes `Nec(w) → Nec(v)` surjective; density is the injective side, and it
  pulls against the lift (`v12-modal-extensions.md` §2c).
* *D's graph form:* `∀u:□A. ∃x:◇A. ◇_x(x.dia = u.box)`, rejected as a statement of strong D for
  want of equality at `◇` types.  Strong D itself (`D_ex`, the map `Nec → Pos`) is complete.  A
  relation form, like `Here`, is possible but has no present use (§2c).

## Milestone 5 — the `Opt` refactor (branch `wip/in-atom`)  ← now *(order agreed 2026-11-12)*

**Goal:** the end state of `v12-modal-extensions.md` §12.17: shapes deleted, interpolation in every
system if possible, and `Opt` a semi-independent flag (required where a system needs it).
**And (user, 2026-11-13): every primitive relation goes**, replaced by modal operators read along
canonical arrows: `Here` (M2), `Back`/`ret` (M4b, `⟪back⟫`), the links (M4c, side view); `Ind` with
`≡` (§12.29, §12.31).  Design:
§12.10–12.22.

**Review of the whole programme (2026-11-14): `docs/v12-opt-review.md`.**  Read it before planning
further.  In short: the tree systems (K, D, T, 4) should go through, B and 5 are open research on
the proof-theoretic side, and the gate (M3: cut elimination and Craig with `◇⁰`) does not depend on
completeness, so it should be tested **before** the KT tree.  Its proposed order: step 4's `Here`
rules, the model class with `Opt` on (`Ind := Eq`, shapes off), GK with `◇⁰` for K and D, GKT, then
the KT tree.  **Agreed by the user (2026-11-14).**

**Status and replanning (2026-11-16).**  Read this before the milestone list below, which it
updates.
* *Done since the review:* M3 in full (GK with `◇⁰`: cut, ND equivalence, Craig, for K, KD, K4,
  KD4 and with `Opt` K, KD, **KT, KDT**; `v12-modal-extensions.md` §12.33, §12.35).  The KT
  obstacle is gone.
* *M2's tree (KT completeness with `Opt`):* the crux is closed syntactically (reading an identity
  view at a name; §12.36); the frame generalisation of M1's files is planned there and is
  mechanical.  NecT and strong T's tree case follow it.
* *B and 5 are no longer open on the proof-theoretic side at the propositional level:*
  `QML/KBNestedProto.lean` proves cut admissibility for a nested (labelled) calculus for every
  combination of T, B, 4, 5 by one proof.  The judgement is a **tree** of nodes, not a path and not
  a hypersequent (§12.37, §12.38).
* *First-order design:* `GKN`, contexts computed on the tree, an address being an object and a
  walk; the step `.back k` for B; relabellings act as step renamings, of which `collapse`, `shift`
  and `ret` are instances (§12.39).  **Not built.**
* **Revised order for the rest of Milestone 5:**
  1. M2's tree (KT, KDT completeness with `Opt`), NecT.  Mechanical; plan in §12.36.
  2. `GKN` for K, then with `Opt`: the first-order tree calculus, equivalent to `GK` (§12.39 steps
     1–2).  Decide the representation of "a formula at a node" first.
  3. M4a (4): unchanged; in `GKN` it is the `.keep` walk.
  4. Weak B in `GKN` (§12.39 step 3), then its completeness on the network with `Opt`.
  5. S5, K45, KD45 in `GKN` with cluster contexts (§12.38).
  6. Interpolation in `GKN`; for B the operator `⇑` and its ND rules (the old M4b "far-world
     operator" work, now driven by interpolation only and placed last).
  7. Strong forms as existence rules (cut permutes); K5/KD5 only after the completeness gap.
  8. The requirement fields and the deletion of shapes, as before.
* *Decided (2026-11-16):* `⇑` replaces the planned `⟪back⟫`/`[back]`.  *Reopened the same day
  (§12.40):* Craig for first-order B and for the clusters; cut elimination is unaffected.  Item 6
  starts with the paper test named there.
* *Decisions waiting for the user:* the representation in item 2; whether `⇑` (item 6) is wanted
  in the object language at all, or Craig for B is stated only for the calculus.  *Evidence
  (§12.41 continued, paper):* the plain language of weak B lacks Craig (a case-1 pair with a
  trivial bisimulation), and `⇑` supplies the interpolant; so if Craig for B is a goal, `⇑` is
  needed in the language.

**Status (2026-11-18).**  Since the list above: `GKN` steps 1–2 (K, KD, KT, KDT: ND equivalence,
collapse, cut); the decision on uniform formula formers (`v12-modal-extensions.md` §12.54: the
same formers in every system, each axiom adding only address steps and witness kinds; the `Opt`
flag dissolves); B's risk sweep (§12.52).  **4 is being finished first** (§12.53, agreed
2026-11-17): 4a (paper) and **4b done** (the language with `◇⁰` and 4, with and without T; the
gate lifted, `optStage` is `Opt → (B || BStrong || Five) = false`; commit c2b7707).  Next
(order revised 2026-11-18, §12.55): 4c-ii (KT4/KDT4 with `◇⁰` on the growing tree as it is,
lifting the staged canonical model's `KeepOff` scope), 4c-i (K4/KD4: the tree's flat edges cannot
carry arrow witnesses, so node languages get **witness slots**, decided (D)), 4d (strong 4), 4e
(`GKN` with 4); then B, ND first.

**Status (2026-11-21).**  **4c done:** 4c-ii (KT4/KDT4 with `◇⁰`, `completenessOG_presented`) and
4c-i (K4/KD4 with `◇⁰`, arrow witnesses, `completenessOA_presented`), both in every presented
context and dispatched in `QML_v12m_OptComplete` (`OptSys`, commit 765cb10).  With `◇⁰`, every
system with B and 5 off is complete except strong T or strong 4 together with 4.  **Next, 4d**,
scoped on paper (`v12-modal-extensions.md` §12.58): 4d-0 (strong T without T, trivial), 4d-A
(strong 4 with T: the network already lifts; port `gkeep_edge` to `ogden`; a `keepOpt` view
tuple), 4d-B (strong T with 4: port M2's faithfulness and Henkin witnesses), 4d-C (strong 4 with
arrow witnesses: the lift grows the child by a witness root; first-pass paper check positive, no new
rule).  About 2 300-4 300 lines in all.  Then 4e, then B.

**Status (2026-11-22).**  **4d done:** 4d-0, 4d-A (commit 3692254), 4d-B (d768886) and 4d-C
(strong 4 with arrow witnesses, uncommitted; §12.58 "4d-C built").  With `◇⁰`, **every system with
B and 5 off is complete**, with every strong form of D, T and 4 (`OptSys` is `Opt` alone).
**Next: 4e** (`GKN` with 4, every strong form), scoped on paper (§12.60): rules along accessibility paths over a general interface reusable for B and 5, a height-preserving relabelling, strong 4 by a structural `lift`, strong T and D, ND→`GKN` direct (decided 2026-11-22).  Then B.
  **Built so far (2026-11-22):** paths in GKN's modal rules, subst and cut along paths (cut for 4
  with `◇⁰`), GKN→ND for 4 with `◇⁰`, and ND→GKN direct (`GKN.provable_iff_root`: ND ↔ cut-free
  `GKN` in K, KD, KT, KDT, K4, KD4, `◇⁰` either way; §12.60 "built").  Next: `GKN.collapse` with
  T + 4, then the strong forms.
  **Strong 4 left out of `GKN` (user, 2026-11-22; §12.61-12.62):** with one lift cut fails for
  any term-replacing lift, with both lifts cut is open; revisit with `⇑`/B.  The last `NoFourO`
  is moot under `KeepOff` (KT4/KDT4 in `GKN` is the `keepOpt` extension).  **Strong T and strong D built (2026-11-22, §12.63):** one rule `exist` (an existence formula
  on the left at a reachable node, as `ref`); `GKN.provable_iff_root` now with strong D and
  strong T.  4e done up to strong 4 (out) and KT4/KDT4 (`keepOpt`).
* **Revisit when B is done (user, 2026-11-22): strong 4's preimage entries in `⇑`'s view**
  (§12.61, "Idea").  `⇑` is a former in every system (§12.54) and is eliminable without B.
  Strong 4 would contribute an address step `c.lift` (`c.lift.keep = c`) to its view, with a
  chosen section per arrow as a model law.  That names the preimage with no `∃` and no world
  names; the aim is a candidate repair of strong 4's interpolation.  In those systems `⇑` would
  then not be eliminable and would need its own completeness.  To settle on paper then:
  - coherence along composite arrows;
  - preimages of compound terms with one lift on;
  - Maehara's `lift` case.
* **Next: `⇑`'s infrastructure for B, planned (§12.65, 2026-11-22).**  One up view generated by
  per-axiom entry generators: B's back values and back witnesses now; 5's side witnesses and
  strong 4's preimages later, with slots reserved (`Step.up k h` with `UpKind`, a central
  `Ctx.boxWit`).  `WFF.up` is gated to `B && Opt` at first.  Stages: fields (no logic), syntax,
  semantics with weak B's transfer, substitution, then weak B's completeness with `Opt`.  About
  8 000-16 000 lines.  Decisions (D1)-(D5) **agreed** (user, 2026-11-22).  **No new B work without `◇⁰`**:
  `Opt` is required for B, weak and strong, which settles "weak B as interpolation decides".  The
  `Opt`-off B results stay until the `Opt`-on ones cover their cells.
  - *Decided (user, 2026-11-25, §12.67): no `⇑` at a root context* (it would need a designated
    actual world, `@`'s trouble), and no separate home-part syntax: a context with a home is a
    presented view.  §12.67 (c) is now completeness and the other metatheorems at presented
    views, with stage 4 (not a plain corollary of the root versions: a view sequent equals
    `⊢ □(⋀Δ → φ)` at the root, not `□Δ ⊢ □φ`, so getting back into the view needs unboxing).
* ✅ **Done (2026-11-22, §12.64): 5 needs no former of its own** (`[sib] = ⇑□`, `⟨sib⟩ = ⇑◇`).
  But `⇑`'s view needs room for a third kind of entry, **side witnesses**: witnesses of its `□`
  view with no object at the up world.  Soundness forces this, only K5/KD5 need them, and they
  are not built now.  Amend §12.54 (lowering as a third contribution).  The original question
  follows.
* **Check before B's ND work (user, 2026-11-18): does 5 need a formula former of its own?**
  §12.54 assumes not, by reading 5's planned `[sib]`/`⟨sib⟩` as `⇑□`/`⇑◇` (§12.46's scope note,
  marked "to confirm" and never checked).  The diagonal design is where it could fail, and only
  without 4 (K5, KD5; §12.47 fact (a): with 4 the side step is `keep` and 5 adds `⇑` only).
  Points to settle on paper, writing weak K5's rules (Euclid `□χ ⊢ ⇑□ side(χ)` with lowering, the
  bridge, `five_dia`) and the gathers in the uniform-former language:
  1. `⇑`'s view at the parent would hold the child's objects **with no value there** (no way back
     without B), which become side-arrow witnesses only under the following `□`; B's back entries
     do have values at the parent.  Is that a witness kind (so `⇑`'s view must be designed for it
     from the start), or does 5 need its own former (a side view)?
  2. `side(χ)` lowers `□A` items to `◇A` items: a kind relaxation (strength's precedent), a third
     kind of contribution beside steps and witness kinds; record it in §12.54 if it stands.
  3. Whether the `◇`-gather is statable (a quantifier over the parent's objects from inside the
     view, `⇑∃…` then a side reading).
  The outcome amends §12.54; point 1 constrains `⇑`'s design, so the check comes before `⇑` is
  built for B.

* **M1, K and D with `Opt` on: done (2026-11-12).**  Rules, soundness, Leibniz along `≡`, and
  completeness for the tree (`QML_v12m_OCanon*`, `OCanon.completeness`).
* **M2, KT** ← next.  `Here` through `◇⁰` at the identity arrow; shapes and `Ind` off the tree;
  `φ ⊢ ψ` and its interpolant.  T's necessary form (NecT, item 1 of the next section) goes here,
  since T is being reworked anyway.  Scoped (2026-11-12, `v12-modal-extensions.md` §12.23): the crux is
  `T_box`'s collapse of `◇⁰_u` at the identity arrow; candidates (H) collapse into a binder with
  `Here` primitive as identity, (S) a new identity-reading step; paper check of (H) first.  **(H) checked (§12.24): it fails substitution closure** (the body lands in `Here`'s subject on one side and in the formula on the other).  **Recommended: (S):** a step `y.at` that is neither a projection nor a level step; identity witnesses derived from `ref`; the collapse a homomorphism; `Here` definable, with its weak rules derivable.  **(S) passes the second check (§12.25):** steps get a third class (`Step.isLevel` beside `isProj`), witnesses a kind (arrow, identity) on `optx`, `optIn` and M1's rules, the identity kind derived from `ref`; `T_box` sound with a homomorphic collapse; all seven weak `Here` rules derived.  Decisions taken (2026-11-12): kind parameter, `WFF.here` gated to `Opt` off, `Step.at`.
  **Step 1 of 7 built (2026-11-12): `Step.at`**, the strict build green (§12.26: `isProj` means
  "no level", the new `isStruct` "read off the parent"; a `dia` collapses to `.at` only with
  `Opt` on).  **Step 2 built (2026-11-13): the witness kind** (§12.27 `at_coh` and a hiding
  `insert`; §12.28 `WitKind`, `witT`, `optInT`, `optx`/`CtxExpr.optIn`/M1's rules over the kind;
  identity cases provisional, disposed of by `Ctx.witT_stage`).  Next: step 3, `T_box`'s collapse
  case and its soundness, dropping T from `optStage`.
* **M3, GK with `◇⁰`.**  Cut elimination and Craig for K and KT.  Stop if the interpolation proof's
  `◇⁰` case fails.
* **M4a, 4 on the tree.**  No new rule on paper (§12.12).
* **M4b, B on the network.**  **First, on paper: B by a far-world operator instead of relations**
  (user, 2026-11-13: modal operators rather than relations, before adding `Opt` to B and 5;
  `v12-modal-extensions.md` §12.29).  At the far world the way home of the arrow just taken is
  canonical under strong B (`symm` + `homeUnique`), so a view `⟪back⟫ψ` can read along it, with `w`'s
  addresses stored in the `□` view as home names and their values carried by the environment, as
  `Ctx.wit`/`Env.wit` already do for witnesses (the precedent past F2's obstruction).  Then `Back`
  and the returning possibility become definable (`Back(c,t) := □⟪back⟫(c.box.box ≡ t)`,
  `◇[d ↦ t]Φ := ◇∃d.(Φ(d) ∧ ⟪back⟫(d.box ≡ t))`), weak B follows from "home is home", and most
  `ret`/`back` rules should become derived.  Check: the rules, soundness, the truth lemma along the
  network's back edges, cut elimination.  Then: theory-decided labels replace `sep` and `unl`;
  strong B's invariants without `sep` to check.  The redundancy sweep (item 3 of the next section)
  goes here, since it is mostly about strong B's `ret`/`back` rules and `Ret` may go.
* **M4c, 5 redesigned, on paper first** (user, 2026-11-12: don't port the current 5 and then remake
  it).  Includes the far-world operator for 5 (§12.29): a *side* view at `v` along `side a b` for
  every `b` out of `w`, which might make the links `□[d ↦ t]` definable.  F2 rejected view formers
  for 5 assuming the far world cannot name `w`'s objects; the witness mechanism removes that premise,
  so recheck F2 first.  Item 2 of the next section: the diagonal transport `m.side : □A → □◇A` with the gather as
  its surjectivity, the `◇`-gather (`FiveStrongW`), whether they close the K5/KD5 gaps, and whether
  5 needs `Opt` at all.  Check first whether `Opt`'s witnesses (values along the arrow just taken)
  get past F2's obstruction ("an environment holds only objects at its own world"): a necessary
  object moved across is defined only on `side a`'s image, which is what a witness is.  If 5 does
  not need `Opt`, decide whether the new rules belong on the `Opt`-off side too.
* **M4d, 5 built once,** in the form M4c settles.
* **Finally:** the requirement fields (`Opt` required for T and strong B; weak B and 5 as
  interpolation decides), then delete shapes (`Shp`, `Arrows.Leaf`, `RootPoss`, `GFunc.shp`,
  `termShp`, `CarrierTag`, `IndInvariant`, probably `Model.Ret`) and the files the refactor made
  redundant.  Shapes can go only here: strong B and S5 use them until M4b and M4d.

## After the `Opt` refactor — the strong forms' pattern (user, 2026-11-10)

**When:** next, once the `Opt` refactor (branch `wip/in-atom`) is through and shapes are, with
luck, removed.  **Why:** the model laws tell one story.  Weak forms are frame conditions plus maps
already determined by existing objects (outward).  Strong forms are existence laws (inward,
"diagonal": an object at the end of the axiom's path is realised by one here, a level up), one law
for necessary objects and one for possible objects.  Two cells of that grid are empty.

| | necessary objects | possible objects |
|---|---|---|
| D | trivially satisfied (`necUnit`) | `DStrong` (`posSerial`) |
| T | **empty** | `TStrong` (`posRet_exists`) |
| B | `BStrong` (`backRet_exists`: □-BF) | `BStrongW` (`posBack_exists`: ◇-BF) |
| 4 | `FourStrong` (□-lift) | `FourStrongW` (◇-lift) |
| 5 | `FiveStrong` (the gather, `necSide_exists`) | **empty** |

1. **T's necessary form (NecT): fill the cell.**  `P(a) ⊢ ∃u:□A. P(u.here)`, law "every object is
   `necExtract` of a necessary object" (`v12-modal-extensions.md`, "Candidate: necessary-object
   strong T", 2026-09-19; `T_dia` factorises through it there).  Strong B with T validates it
   (`backRet_exists` at the identity arrow, `homeUnique`), as `BStrongW` with T gives `TStrong`
   (`Model.posRet_of_posBack`, `WCoh.strongT`).  Expected not hard; worth doing to complete the
   pattern.
2. **5's possible form: investigate.**  The ◇-gather, `posSide` onto along every arrow: every
   possible object at a successor is, up to `Ind`, the side image of one here.  Already known to
   hold at every cluster world in every model, not at the root, and very likely underivable (weak
   K5 incomplete as ruled; `v12-modal-extensions.md`, "K5 and KD5", the `◇`-gather).  Unchecked:
   (a) the relativised ◇-gather as weak 5's missing rule; (b) a `FiveStrongW` flag, the ◇-gather at
   every world (root included), and whether naming every possible object at the root removes the
   network's incremental clash; with 4 it should coincide with `FourStrongW` (`x.side` is
   `x.keep`).  Every strong-5 repair tried so far was about necessary objects.
   *Also:* the gather is the one strong law that is not diagonal (it meets `□A` at `w` and `□A` at
   `v` at a third world).  Without 4 there is no necessary transport across for it to make onto;
   moved across, a necessary object is defined only on `side a`'s image, i.e. a possible object.
   A diagonal form would add that transport (`m.side : □A → □◇A`) and state the gather as its
   surjectivity; check it against F2 first (a view item and a former failed there for a related
   transport).

3. **Redundancy among the rules: the unit-type instances** (user, 2026-11-11).  Found by setting the
   parameter of the parameterised □-BF derivation to `u : □𝟙`: it does not become the
   parameter-free derivation, and the difference shows the `Back` rules as the parameter-free
   (`𝟙`-typed) cases of the returning possibility's rules with a carrier.
   * *`back_counit`:* very likely derivable from `ret_counitC` with the returned value at `𝟙`, its
     first premise from `◇□ψ(bd)` by `ret_new` at `□𝟙` (`∃d:□𝟙` is free, and the fresh `c : 𝟙` is
     not in the conclusion).  Derive it in Lean; if it goes through, make it a derived rule, as
     `ret_unit` is `ret_unitC` without companions.
   * *`back_unit` against `ret_unitC`:* unclear.  `back_unit` concludes along every arrow (`□◇`),
     the ret rules along the one arrow found; check whether an argument by contradiction and a
     match between `back_unit`'s carrier and `ret_unitC`'s `sb` give it.
   * *Weak B under strong B:* `ret_unit` at a `𝟙`-typed returning possibility gives
     `θ, ◇Ψ ⊢ ◇(Ψ ∧ ◇θ)` for closed `θ`, interderivable with `B_box`.  Expected (strong ⇒ weak), not
     a redundancy: `B_dia` is still needed without strong B.  Worth stating as a derived fact.
   * *A sweep through the other rules* for the same pattern: specialise each rule's parameters,
     companions, carriers or witnessed parts to `𝟙` (or to `[]`, `.nec`, the identity arrow) and
     ask whether it becomes another primitive.  Candidates to look at first: the rest of strong B's
     `back_*` and `ret_*` families (`back_ne` against `ret_diaS`, `back_beta`/`back_pair` against
     `ret_map`, the witnessed units against the plain ones), strong T's `ret_here*` and `T_dia`,
     strong 4's lifts against `keep_lift`, and 5's links (`link_oneI`/`link_oneE` already make a
     link to `()` the leg's modality).  Record each as derivable, independent, or open; demote only
     what is derived in Lean.

## Afterwards — general metatheory (`v12-metatheory-todo.md`)

Generalisation on constants, uniform substitution, cut elimination (scope open beyond K), Craig
interpolation, `T_dia∀ ⇔` the positive-Φ rule.  Deferred until the cube is finished (user,
2026-10-03): each result should then be stated once, for every system.

## The clean-up phase (user, 2026-11-19)

**The full list of clean-up jobs is `docs/v12-cleanup.md`** (user, 2026-11-22); add new ones there.

After the main work — soundness and completeness through the cube, cut elimination of some kind,
interpolation — time is spent on a clean-up towards the end state:
* **One map between contexts and lists** (docs §12.57, "the context design"): contexts stay
  functions; one fixed map to entry lists, used wherever a list is needed, replacing the parallel
  list forms (`CtxExpr` histories, flat `List VarType` languages, marks) that each remember
  different things; "every well-formed finite context is presented"; every network's nodes store
  contexts (B's network moves too).
* **No shapes, no `Ind`**, and **no primitive relations** (`Back`, `Side`, `Ret`, links) in favour of
  operators that also act on the context (the uniform formers of the `Opt` end state).
* Unused bits, temporary flags and scope classes; unify the sibling constructions (`readNames` /
  `readNamesD`, and the like).

## Small items, any time

* Named `◇`-duals of `T_box` and `four_box`; `Actual s := ∃a. Here s a`.
* Retire the K-only `QML_v12_*` files once nothing depends on them.
