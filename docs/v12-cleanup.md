# v12m clean-up list

The one place where clean-up jobs are recorded (user, 2026-11-22: "keep a good record somewhere of
all the cleanup jobs").  The clean-up phase comes after the main work (roadmap, "The clean-up
phase").  Add new items here as they arise, with a pointer to where they were found; strike them
through (~~…~~) with the commit when done.  Section numbers are `docs/v12-modal-extensions.md`'s.

**Final status (user, 2026-12-28: the project is finished).**  Every entry not struck through
concerns the frozen developments (v12m, V13, the K-only V12, the legacy files): **closed, not to
be done**, kept as a record in case those files are revisited.  Two V14 entries stay open by
decision, neither a fault: `≡` and `Term.eta` with fuel (§6; waits on Lean unfolding
well-founded definitions) and `Der.Raw`/`Normal.Raw` onto boards (§6; the user's decision:
record, port later if at all).  The legacy files (§5) are still in the repository, outside every
top module.  Old branches are archived as tags `archive/<branch>` (2026-12-28).

*Earlier (2026-12-20):* the logic's current development is V14 (`QML_v14_*`); entries marked V14,
and §6's web and export items, are the live ones.  The other entries concern the frozen
developments (v12m, V13): kept as a record, and done only if those files are revisited.

Deferred **work** is not here: KT4/KDT4 in `GKN` (`keepOpt`, §12.61), strong 4 in `GKN` (revisit
with `⇑`/B, §12.61-12.62), K5/KD5 and the single-lift flags (`docs/claude-memory/`
`project_qml_possible_gaps.md`).

## 1. The end-state language and contexts (decided directions)

* **The flat ND's stand-ins for a stacked calculus** (§12.81 7, §12.83).  `up_name` (N),
  `up_nameW` (N◇), `up_nameB` (N_b), `loop_b` (Loop_b) and `loop`/`loopP` give the flat ND the
  reach a focused stacked ND (one branch of `GKN`) has structurally: after `⇑`, the layer it came
  from stays in the stack, and the loop successor *is* the parent node.  If the layer redesign
  adopts focused stacks, re-derive them there and retire them as rules.  `WFF.plug` (a closed
  formula plugged through a one-entry substitution) goes with `loop_b`; the loop rules' `ρ` could
  use it too.

* **The `OB*` network beside B's** (stage 4 step A, §12.80; user, 2026-12-01).  Weak B with
  `◇⁰` gets its own copy of weak B's network files on entry lists (`ctxOfE`), because `NetSt` is
  shared with strong B (about 1 850 `ctxOf` sites).  B's network feeds `BData`; OB's will
  feed its own `OBData` (§12.88: witness maps, up-local transfer, no labels).  When the `Opt`
  flag dissolves, strong B moves onto OB (§12.88 6), and `BData` with B's model layer is
  superseded.  Unify them at the layer
  redesign (which retires both), or by making `NetSt` generic over the node language.
  OB's realisation layer is parallel too (§12.81 10, (R2)): B's `tup`/`abs`/`extArrow` on entry
  lists with G's witness handling, beside G's 4-specific `gtup`/`gabs`/`gextArrow`.  The realisation layer (§12.84) is duplicated too: `OBAbs`, `OBRealise`, `OBRealStep` restate
  G's `GAbs`/`GAbsWit`/`GRealWit`/`GRealStepW` without kept items, over B's `bc` types and
  `ctxOfD` sources (R2, user 2026-12-01).  One layer over a 4 flag (R1) would serve both.

* **One map between contexts and lists** (§12.57, "the context design"; user 2026-11-19):
  - contexts stay functions, with one fixed map to entry lists used wherever a list is needed;
  - it replaces the parallel list forms (`CtxExpr` histories, flat `List VarType` languages,
    marks);
  - "every well-formed finite context is presented";
  - every network's nodes store contexts.  **B's network moves too**, and with it the temporary
    duplicates of the layer's definitions kept for B (§12.57, staging S2-S6).
* **No shapes, no `Ind`, no primitive relations** (`Back`, `Side`, `Ret`, links): use operators
  that also act on the context, the uniform formers of the `Opt` end state (§12.54).  The `Opt`
  flag dissolves.
  - With it go `realHyp`'s `Opt`-off branch (`Here`) and `ExistKind.real`'s `hO` (§12.63).
* **Structural invariants:** `Presented` and `OpenedT` are hypotheses of many lemmas (`OpenedT` is
  in a dozen, §12.30).  Make them fields or structural where possible (memory
  `feedback_qml_structural_invariants`).
* `Ctx.ref` recurses on the context; make it read only `ty` (§12.57 step 3 notes).

* **Completeness at presented views with `⇑` in force, deferred to the redesign** (§12.71 items
  8-11; user, 2026-11-29: finish B and 5 first, then redesign and clean up together).  B and 5 with
  `◇⁰` state completeness at presented contexts without a home.  The paper check (§12.71 11) reduces
  every presented context to that, given (O1) U2′ and its `□_x` form for linked views (the linked
  invariant: the explicit-layer redesign, or F\*), (O2) transport along `Subst.homeShift`, (O3) the
  back-entry renaming pair for up-views, (O4) `□⁰`-unboxing in an `◇⁰` view, (O5) the witness case
  split at layers with homes.  The redesign (§12.71 3-5, `◇_x` derived) is the clean-up's first job.

## 2. Scope classes, flags and temporary hypotheses

* **`Ctx.linked`, the push flag** (§12.70 19 (a), §12.75; user, 2026-11-28: (L1), linked views now
  on the flat design).  A sixth `Ctx` field: `boxIn`/`diaIn` set it, `upFrom` and `upTo` leave it
  `false`, `insert`, `optIn`, `optInT`, `addWit` copy it.  It says the view's items are its home's
  objects along the arrow in, which `soundness_up` carries and U2′ and (Loop) read.  The layer
  redesign derives items (§12.71 3), so the flag and the invariant go there.  About 250 anonymous
  `Ctx` patterns gained a sixth component (`lk` or `_`); they go with it.
* **Linked substitutions** (§12.77 7).  `Subst.LinkedSub`, `UpOK`'s sixth field, its transfer
  through the renamings, the `linked_triv` macro, the flag clauses of `Ctx.HomeRel` and
  `Ctx.HomeIncl` (with `HomeRel.incl` and the shifted projections), `Ctx.Le.link`,
  `Ctx.Presented.homeBox` and `Subst.linkedSub_of_idHome` exist only because of the flag; they go
  with it.  `Proof.loop` is `Proof.loopP` with no parameters: merge them (the
  redesign retires both for a back-view edge kind, §12.77's answer to "which rules are retired").

* **`NoFourO`:** left on `GKN.collapse`, `GKN.depth_zero` and the `TCanon*` files.  It goes when
  T + 4 exists in `GKN` (`keepOpt`).  Renaming it is not needed (user, 2026-11-22).
* `GKN.deepen`, `retargetBoxPath` and `retargetDiaPath` take a temporary `T = false` (§12.60).
* **Unify the scope classes:** `TOpt` (GK) vs `TNeedsOpt` (`GKN`); `GKBase` vs `GKNBase`; the
  `kflag` (GKFromND) and `kflagN` (GKNFromND) macros; `KeepOff`.  Settle them when `Opt`
  dissolves.
* Unused bits, temporary flags and scope classes generally (roadmap).

* **`ModalSys.upOn_false`** (§12.65 stage 0).  It discharges the home component of three
  inclusions false with `⇑` (`Ctx.boxIn_empty_le` twice, `Ctx.Le.kView_addWit`).  When B with
  `Opt` is admitted they take `upOn = false` as a hypothesis, and `upOn_false` goes.
  `Ctx.boxIn_empty_le` exists twice (BChild, LiftB): merge.
* **The gated `⇑` defaults** (§12.65 stage 0).  `Frame.Env.up`, `Subst.home`, and the stack
  hypotheses of `Env.ext'`/`Env.ext_val`/`Subst.ext'` default to `absurd` via `upOn_false`.
  Constructions that build an environment or substitution from scratch (`Env.empty`,
  `Subst.single`, the function coercion and the like) rely on that default.  At stage 3 they get
  real stacks (the identity substitution's homes), and the defaults go with `upOn_false`.
* **`Coh`'s home clause defaulted by `up_triv`** (§12.67 3b).  This covers `Coh.restrict`,
  `coh_mono`, `coh_single`, `LeibnizQuant`'s `idRen` coherence, and the scratch substitutions of
  the `Opt`-off and canonical-model files.  Stage 3c made the core ones real (`coh_box`, `coh_dia`,
  `coh_under`, `coh_optIn`, `coh_optVal`, `coh_optInT`, `Subst.coh_up`, and `shiftS`/`retS`
  with no level present).  The rest go when
  `upOn_false` goes.
* ~~**`WFF.subst`'s instance arguments**~~ *(done 2026-11-30, §12.78 5: the classes are gone;
  `Ctx.SlotsFrom` carries `homes` and `fresh` with no defaults, every construction proves them,
  `Ctx.Flat.noSlots` by `Ctx.Flat.upFreshWH`)* (§12.67 3c): `Ctx.HomeSlotsI` twice and the target's
  `Ctx.UpFreshI`, with low-priority instances through `upOn_false` (`HomeSlotsI.off`,
  `UpFreshI.off`).  Every caller outside `WFF.subst` uses the defaults,
  and inside it freshness is defaulted under binders, `◇⁰` and `◇⁰ᵀ` (the target gains a root or a
  witness content, so `Ctx.UpFresh` needs root and witness clauses there; a presented target is
  up-fresh by `LevelDepth`).  When `upOn_false` goes they
  pass real proofs (a root context has no home, so it is trivial there).  `Ctx.SlotsFrom.mono'` is
  the plain monotonicity, named apart from a hereditary one that `SlotsFrom` cannot carry.
  The rule `Proof.up_home` (§12.67 3e) takes the same two classes as instance arguments.
  Since the `Proof.subst` clean-up (§12.68), `Proof.subst` also reads a grown target's
  freshness (an insertion, `◇⁰`'s views, weakening's target) from `Ctx.UpFreshI`, so these
  instances are where every target's freshness now waits.
* ~~**`Proof.subst`'s `⇑` conditions defaulted by `up_triv`**~~ *(done 2026-11-29, §12.68
  "Clean-up: `Proof.subst`'s `⇑` conditions")*: recursive calls take them in hand (`upok_triv`
  tries `assumption` first) or by `Subst.UpOK.transfer`; `Proof.mono` by `Subst.upOK_idRen`;
  outside callers by `upOK_of_idHome`, `upOK_of_home_none` or scope.
  **Left on `up_triv`:** `Chain.toFlat`'s link case (`BFlat`): an arbitrary pair's inverse at
  an arbitrary presented link.  Goes with the flattening of `⇑` presentations (`CtxExpr.up`):
  give `BArrow.Pair` an `UpOK` field for `θ'`, as it has `simH`.
* **The public `sat_subst` wrapper** (§12.67 3d).  It dismisses `sat_substG`'s `⇑` hypotheses by
  `up_triv` (T and 4 off, the target stack genuine at present levels, source homes and target
  with its homes declaring no projection last), and its instance arguments are `WFF.subst`'s
  defaults.  Every caller outside `SatSubst` uses it.  When `upOn_false` goes, callers at contexts
  with homes go through `sat_substG` (soundness carries the hypotheses as invariants: `StackOT`
  implies `StackGen`, `HomesNPL`).  Also: the `Env.ext'`/`Env.ext_val` stack defaults in the
  files that build substituted environments outside `SemSubst`/`SatSubst` (`BFlat` and the like).
  *Progress (2026-12-01, §12.78 6):* the instantiation lemmas (`sat_substRoot`,
  `sat_instantiate`, `sat_renameRoot`, `sat_bindFree`, `sat_holeAt`) go through `sat_substG` and
  take the conditions as defaulted arguments; soundness, `sat_bindPair` and `sat_loopRT_at` pass
  them.  The defaults still dismiss by scope at `⇑`-off callers; the wrapper itself remains for
  the rest.
* **`Ctx.NoProjLast` as a structural invariant** (user, 2026-11-24).  No context that arises
  declares an address ending in a projection (`fst`, `snd`, `here`): presented contexts declare
  roots, and the views declare `n.box`, `n.keep`, `x.dia`, `x.at`, back entries.  It is carried as
  a hypothesis (`hnp` everywhere, `Ctx.HomesNPL`, and `sat_substG`'s target clause from §12.67 3d)
  only because a `Ctx` is a raw function.  Make it part of what a context is, and drop the
  hypotheses.
* ~~**`CtxExpr.up`'s `up_off` cases**~~ *(done 2026-11-29, §12.70 item 17, (V4))*: the
  flattening chains, `normT`, `noWit`, `declOK_witOK` dismiss an up view by scope only
  (`up_scope`, `NoArrowWit.upOn_absurd`, or a carried `upOn = false`).  `levelDepth`,
  `viewFresh`, `not_below`, `Presented.tame`, `Presented.leveled` and `Presented.declOK_of`
  default `upOn = false` by `up_false_scope`, with no `upOn_false`.  The B-with-`Opt` chain is
  stage-4 work (§12.69, with (V1′) views come by unboxing).
* ~~**`SimHomes` defaults by `up_triv`**~~ *(done 2026-11-29, §12.68 "Clean-up: SimHomes")*:
  `WFF.subst_congr`, `WFF.subst_comp` and `WFF.subst_mono_eq` default to `simhomes_triv` (no
  `upOn_false`).  **Left on `up_triv`, recorded:** GK's and GKN's sites (`GKEq` ×3, `GKNSubst` ×11,
  `GKNFromND` ×2: B-free calculi, whose homes come with `GKN`-B; GK's Leibniz compares
  substitutions differing at base-type entries, whose homes cannot agree level by level); 5's loop
  (`GLoop` ×2, `GLoopStep` ×3) and the strong-B ret machinery (`BRetW` ×1, `BStepC` ×2), all
  `Opt`-off families to be retired (§12.65); `pairAtRootA`'s `simH` (with its homes, above).
* ~~**Substitutions with the default home**~~ *(done 2026-11-28, §12.68 "Clean-up: default
  homes")*: `Subst.home` defaults to the identity stack, `Coh.home` to `homes_fit` (no
  `upOn_false`); operations within a level copy their substitution's homes (`set`, `updWit`,
  `rootsRen`) or weaken them (`toFree`, `extS`, `addWS`).  **Left on `up_triv`, recorded:**
  `gpairAbs` (GLoopStep, 5's loop: the item map packs the new variable into a slot, so no home
  level fits; 5 is outside `⇑`) and `pairAtRootA`'s two `coh_renSW` (FlatOpenA: the homes are the
  same renaming one level out; needed when B with `◇⁰` flattens presented contexts, stage 4).
* **Home clauses still defaulted in the weakening layer** (§12.67 3g part 7): ~~`coh_mono` and
  `coh_idS_le` take `HomesFit` by `up_triv`~~ (done: `homesFit_mono`, `homesFit_of_le`);
  ~~`WFF.subst_id`'s cases other than `⇑` pass
  `SimHomes` by default~~ (done: `box_idS_home`, `dia_idS_home`).  ~~`WFF.subst_id` and
  `WFF.subst_ren` take `_hTF`/`_hr` by `up_triv`~~ (done 2026-11-29: `_hTF` by `tf_off`, `_hr` by
  `renhomes_triv`, `Subst.renHomes_of_id`; `BRetX` and `ProofAdmissible` pass the inclusion).
  **Left on `up_triv`:** `GKNSubst`'s `lf_weaken` and `lf_unbind` (`_hr`; with GKN's other
  sites, above).
* **Duplicate:** `SubE.mono_refl'` (GLoopStep) duplicates `SubE.mono_refl` (ProofSubst).
* **Found at step 4-0** (§12.68, "4-0, first attempt"): `SubstF`'s low-priority instances
  `Ctx.HomeSlotsI.off`, `Ctx.UpFreshI.off` hold only by `upOn_false` (real instances, or a scope
  class, where `WFF.subst` is used at abstract contexts); ~~`coh_single`'s home clause~~ (done:
  `homesFit_of_le`); `ReadsNamesD` needs `noUp` as `ReadsNames`
  has; the `◇⁰` models without B (`frameO`, `ogframe`, `oaframe`) need a B-off scope for `conv`
  (the scope exists: `ModalSys.NoBO`, carried by `TCanon*` and `OptSys`; `OCanon*`, `OG*` and
  `OA*` take it, or 4 or T, when the gate opens).
* **`ModalSys.NoBO` is a staging scope** (§12.68, "Clean-up: the soundness wrapper"; user,
  2026-11-29).  "`Opt` free" exists only while the `Opt` flag does.  In the target end state
  (uniform formers, `Opt` dissolved) there are no `Opt`-free cases: `NoBO` reduces to "B off" for
  the `◇⁰` trees, or goes once B-capable constructions cover them.  The `Opt`-off cube (relations
  and predicates, the historical first end state) stays as it is and needs no `NoBO`.
* ~~**The public `soundness` wrapper**~~ *(done 2026-11-29, §12.68 "Clean-up: the soundness
  wrapper")*: the hypothesis on homes is its last argument, by default `homes_ok` (`⇑` off by
  scope, or no home: `Model.homesOK_of_home_none`).  The `◇⁰` trees without B (`TCanon*`) and
  `OptSys` now carry `ModalSys.NoBO`.
* **(α′)'s staging, the strong-B family** (§12.70 item 18).  `OutLeg.sat_dia`/`sat_box` take
  `upOn = false` by scope (`up_false_scope`, which finds strong B through `opt_off`), and the
  `retS`/`retxS`/`link`/`linkx` proofs fix the arrow back to the default by `back_off`.  The
  clauses themselves quantify the arrow back independently of `retS`'s way home `r`; stage 5
  (strong B with `⇑`) decides whether the push's arrow back should *be* `r` (the natural (α′)
  reading) and redoes `OutLeg.push` with an arrow back.  Retire with the `Opt`-off family
  otherwise.
* **(α′): `Frame.someBack` written out in proofs** (§12.70 item 18).  Value-level steps (`box_beta`,
  `dia_beta`, agreement lemmas whose arrow back no goal determines) name `Frame.someBack`
  explicitly.  Harmless; a pass could state the agreement lemmas with a default arrow back on
  each side to drop most of them.
* **The `up_off` dismissals of `WFF.up`** (§12.65 stage 1, 95 sites).  They use `upOn_false`
  first.  When B with `Opt` is admitted, the B-with-`Opt` files need real clauses (stages 2-4).
  Every other file needs its dismissal by scope (`opt_off`, or no B), which `up_off` tries
  second.
  *Progress (2026-12-01, §12.78 6):* `up_scope` also reads `NoArrowWit` and the scope a
  structure in context carries (`Collapses`: T, `Shifts`: 4, `ReadsNames`/`ReadsNamesD`: `noUp`);
  generic recursions got real `⇑` cases (`mono_mono`, `mono_refl`, `size_mono`, `weight_mono'`,
  `Occ`, `occ_mono`, `conjPath`, `usubst`).
* **`ModalSys.UpOff`, a staging scope** (§12.78 6).  For lemmas stated only for the `⇑`-free
  language: `WFF.size_subst`, `WFF.weight_subst`, `WFF.occ_subst` (their `⇑` case would need the
  substitution's home levels present and free of values, a hypothesis like `NoOptVal` for the whole
  stack) and what is built on them (GK's and `GKN`'s cut, interpolation, the OA truth lemma).
  Instances from `NoBO`, `NoOpt`, `NoArrowWit`; `UpOff.ofFour`/`ofT` for a flag in hand
  (`haveI`); a low-priority `UpOff.fallback` through `upOn_false` until the gate opens.  The
  fallback goes with `upOn_false`; for B with `Opt`, the three lemmas get their real form (presence
  of home levels) when a completeness proof needs it.
  *After the pass (2026-12-01):* nothing resolves `UpOff` through the fallback any more.
  *Gate opened (2026-12-01):* `UpOff.fallback` and `upOn_false` are deleted, so every `UpOff` now
  comes from a real scope.  What remains of this entry: the three lemmas' real form for B with
  `Opt`.

* **The syntax computable and free of `Classical.choice`** (user, 2026-11-29: "the syntax-only
  files [should] have no noncomputable parts and not depend on classical.choice"; fine in the
  semantics).  Checked by a scan (`#print axioms`-style, over every top module): roots are the
  declarations that use a choice-dependent library constant directly.
  - *Done (2026-11-29):* `Ctx.sizeOf_home` (`simp only`), `Option.eq_none_iff_forall_ne_some`
    → `V12M.option_eq_none_of_ne_some`, `max_le_max` → `V12M.nat_max_le_max`, `Subst.cohA`
    and the new `Subst.okA` by elimination, `Subst.LinkedSub` restated as `Le ∧ ∀ h : Le, …`.
    `Term.subst` and `WFF.subst` are now choice-free.
  - *Incidental, by pattern:* `cases` on a cyclic address equation (`z.keep = z.keep.at`) gets an
    acyclicity proof closed by `simp` with Mathlib's order lemmas, which use choice; `injection`
    first, then `cases` on the last steps, avoids it.  Sites: `EqHDef.simT_optInT₂_dia`, and the
    `Order.*`/`contravariant_*` roots in `GEntry`, `GKN*`, `BSyntax`, `UpDerived`, `GView*`, …
  - *Decisions in syntactic definitions (design each):* `Subst.compO` (`noncomputable`; take
    `Coh`'s home clause `HomesFitC` as the fit instead of deciding it), `Subst.updIdx`
    (WitRead), `Subst.setWitIdx` (WitSplit), `GArrow.entOf` (GAbs),
    `Ctx.FlatOK.presentedUpTo` (FlatCtx).
  - *Scope (user, 2026-11-29):* the files imported for writing object-language proofs; classical
    reasoning is allowed in metatheory and semantics.  Made concrete as `QML_v12m_ProofLib`
    (`Proof`, `ProofSubst`, `ProofAdmissible`, `UpDerived`, `Eq`, `LeibnizProof`, `RetDerived`,
    and the derived-rule families below), checked by `qbuild.py --strict` (`scripts/choice_check.lean`, which lists offenders in its
    import closure).
  - *Exception (user, 2026-11-30):* choice (and `noncomputable`) is acceptable in that closure
    for parts of the design planned to be discarded, if documented: an entry here naming the
    declaration, why it is classical and the plan that removes it, with its `known` entry in
    `choice_check.lean` pointing here.  A constructive route at about the same cost still wins.
  - *Done with it:* the import edges `Stages → Theory` (dropped) and `UpFresh → CtxFin`
    (`ref_decomp` and its helpers moved into `UpFresh`); `Provable` split out of `Theory` into
    `QML_v12m_Provable`; `EqHDef.simT_optInT₂_dia` (injection first), `UpDerived.upReach_le`
    (`Nat.max_le`), `BSyntax`'s list arithmetic, `arrowXIdx` (no longer `noncomputable`),
    `FlatCtx.upTo_upTo` (explicit cases) and `FlatOK.presentedUpTo`/`presented` (match on the
    option instead of `Exists.choose`; computable).
  - *Allowed until the layer redesign (`known` in the check; user, 2026-11-29):* the `compO` family
    (`Subst.compO`, `compO_some`, `compStackC`, `compStack`, `Subst.comp`).  The redesign retires
    `SubstStack` (§12.71 item 3: "substitution is per layer by type"), so `compO`/`compStack` go and
    `Subst.comp` loses its `home` field and its `noncomputable`.  Remove the `known` list then.
    *If the redesign is dropped:* `compO` takes the level's fit as an argument and `compStack` passes
    `HomesFitC`'s along (about 40 sites: SubstTwice, UpComm, LeibnizQuant, BFlat, FlatWit).
    Since 2026-12-01 `LeibnizUp`'s Lift lemmas (`WFF.subst_shiftH_up`, `WFF.upConjs_subst`,
    `HomeRelC.liftK`, `HomeRel.box`, `HomeRel.weaken`) also depend on the family, through
    `WFF.subst_comp` and `subst_retS_up`.  These are `Prop` facts only, so `Proof.substEqH`'s
    data does not depend on the family (§12.79).
  - *Derived-rule families joined (2026-11-29):* `StrongD`, `AbsRules`, `LoopHat`, `BAbs`, `BPack`
    (as they were, `absIdx`/`abs` made computable), and strong B's returning possibility (`RetK`,
    `RetKX`, `RetKD`, `RetKXD`, `RetForget`, `RouteDerived`): the 27 syntactic declarations they
    took from `BRet`, `BRetW`, `BRetX`, `BDia`, `BRetChildD`, `BRetChildXD` and `Henkin` moved into
    the new `QML_v12m_BRetSyntax` (`kPsi_pack2` into `RetK`, beside `kPsi`); `packXIdx`,
    `pack2XIdx`, `pack2X` and six `Proof.*_node` definitions no longer `noncomputable`.
    Tools: the scratchpad's `needs.py` / `needsP.py` list what a module (or its derivations) takes
    from outside the library, transitively.
  - *Group 1 joined (2026-11-29):* `LiftT`, `LiftB`, `RetGPack`, with `GLoop`, `RealiseKeep`,
    `ShiftIter`, `SubstShift`, `GSyntax`, `GItems`, `GAbs`, `GView`, `GViewSubst`.  Moves: `GK`'s
    `WFF.weight` into `ShiftIter` (which no longer imports the sequent calculus); `BodyAbs` split at
    its semantics (`QML_v12m_BodyAbsSyntax`); `GAbs` split at its entry maps (`QML_v12m_GEntries`:
    `entOf` decides an inclusion classically, so it stays with 4's tree construction) and `LTerm`
    moved into `GItems`; `LiftT`'s two semantic lemmas into `SemRefl`; `GLoopStep`'s
    `subst_loopHat` into `GLoop`; single lemmas of `BDia`, `Henkin`, `RetLift`, `RetLiftW` into
    `BRetSyntax`.  Files outside the library that had reached a module only through a narrowed one
    import it directly (`GK`: CanonWorld, GKNTree, GKShift, SubstIter; `CanonWorld`: Completeness,
    SubstRealise, ReadName; `RetLift`: GLoopStep; `BodyAbs`: GKShift, HereOpt; `RetLiftW`: GCluBack;
    `GLoopStep`: GLift; `Completeness`: GPathW, GPathA).
  - *Group 2 joined (2026-11-30):* the `RetLift` family (`RetLift`, `RetLiftN`, `RetLiftW`,
    `RetUnlift`, `RetUnliftC`).  Moves: `GFunc` out of `Model` into `QML_v12m_GFunc`; `Canon.applyG`,
    `varTerm`, `Spine.ofFn` and their substitution lemmas out of `CanonFunc` into
    `QML_v12m_GFuncTerm`, with `GCanonAlg`'s `applyG_keep_eta`; into `BRetSyntax`: `BRet`'s pairing
    group (`pairItem`, `WFF.pairUp`, …) and `bodyRepl_eta`, `CanonInterch`'s
    `instantiate_bodyRepl`, `BRetW`'s hole terms on pairs, `pairUpS` and `packW`, `BRetChildC`'s
    `at_compsFst_compsSlot`, `BRetTruth`'s slot formulas (`retSlot`, `retxSlot`), `BCompNamed`'s
    `OutLeg.retSlot`/`compSlot`, `BBackTail`'s `counitBodyC`, `BItems`'s `NShape.packTy`, `BStepC`'s
    `bodyRepl_eta'`.  Split at their semantics: `RetLiftN`'s `Model` lemmas into
    `QML_v12m_RetLiftNSem`, `RetUnliftC`'s `BWorld.back_here_rel` into `QML_v12m_RetUnliftCSem`; both
    imported by `GCluModel`, with `GCanonLift` (which `RetLiftW` had brought in).  Also into
    `BRetSyntax`: `BRetOutC`'s `NShape.packComps`/`packOk`/`packed` and `unpackG` (`packG` stays,
    with the canonical model).  `WFF.instantiate_retxSlot` used `hyS.choose_spec` in its proof
    (`obtain` on a copy instead).  Scanning pitfall: `needs.py` stops at the library's closure *as
    built*, so a module that a library file still imports (here `BRetOutC`, through the old
    `RetLiftN`) hides what a later file takes from it; rescan after narrowing imports.
  - *Metatheory, classical by nature:* `Theory` (Lindenbaum by Zorn), `Henkin*`, `StageSys`,
    `Countable`, the B networks (`BNet*`, `BFair*`, `BRet*`, `BStep*`), `CtxFin`'s `Set.Finite`.

## 3. The sequent calculi (`GK`, `GKN`)

* **Retire the GK route to `GKN`:** `GK.toGKN`, `GK.toGKN_root`, `GKN.ofProof` (GKNEmbed) and
  `GKN.provable_iff` (GKNToND) are superseded by `GKN.ofProof_root`/`GKN.provable_iff_root`
  (GKNFromND).  Keep `GK` itself for the flat results and their Craig (§12.60, §12.63).
* **Split `cut_step`** (GKNCut): its heartbeat budget is 10M (§12.60).
* **One relabelling interface** (§12.60, step 2 decision):
  - abstract `GKNSubst` (`SubSetup`), `GKNRelabel` (`TMap`), `GKNCollapse` (`CSetup`) and
    `GKNDeepen` (`DSetup`) into one theorem: a label map sending edges to accessibility steps,
    with a coherent substitution family;
  - their four `exist` cases and four `reach` lemmas (§12.63) are the same proof four times;
  - this is the interface reusable for B and 5.
* **Two vacancy-safety notions:** `Pop` (a node carries a formula; `weakenBirth`, `SubSetup`)
  and `Tree.Reach` (`exist`, `toND`'s `Inv`).  Consider one (§12.63).
* **Two eigenvariable renamings:** `Subst.rename` (`GKN`'s `exL` cases) and `Subst.renameTm`
  (ND's strong-T lemmas), bridged by `Subst.sim_rename_renameTm` (§12.63).  Pick one.
* **List helpers:**
  - GKNFromND's `boxx_list` and `optBox_list` sit beside GKNEmbed's `boxL_list`/`diaR_list`;
    merge them;
  - `ofProofAt` (about 700 lines) could be split by rule group.
* `SubSetup`'s pure part (definitions and `okCoh`, GKNSubst lines 1-1500) could move below `GKN`.
  That is needed only if a rule's premise must be a tree substitution, as strong 4's lift would
  be (§12.62).

* **V13 tree sequents (`QML_v13_Seq*`, `NDSeq`).**
  - `Proof.toDer` (NDSeq) depends on `Classical.choice`, only through `tauto` in the `subs` tactic
    (list inclusions).  Replace it with a constructive inclusion tactic; not a priority (user,
    2026-12-04).
  - `Proof.toDer` is one match over 27 rules at twice the default heartbeats; split by rule group
    if it grows.

## 4. Duplicates to merge (canonical models and readings)

* ~~**V14: a new free root, for views and for contexts**~~ **Done 2026-12-20**: the view
  versions (`View.nextEntry`, `newRoot`, `entry_addEntry(_cases)`, …) live in `QML_v14_Subst`,
  `Env.agree_newRootV`/`Fits.addEntryV` in `QML_v14_SoundBase`; the context ones are derived.
  `USubst` and `SetF` share one transfer: `Model.reread`/`Env.reread` (`QML_v14_USubst`), with
  `Env.get_reread`, `Env.Fits.reread`, `Model.Laws.reread`, …; `Model.uswap`, `Model.setF`,
  `Env.toU`, `Env.toF` are abbreviations of it.

* **Arrow-name reading: substitution versus `readNamesD`** (§12.90).  OB reads an arrow
  witness's view at its name by substitution with an optional value (`WitE.val`,
  `Proof.witValIff`), which works under `⇑`.  OA/OG still use `ReadNamesD` (with `noUp`).  Move
  them to the substitution route and retire `ReadNamesD`'s arrow kind; `ReadNames` (identity
  witnesses) stays, for `Subst.Coh.openedT`.

* `og_nameSent_mono` = M2's `OCanon.nameSent_mono`; `og_sig_readNames` = `sig_readNames`;
  `og_absurd`; `ogw` = `gw` (§12.56, §12.59).
* `BWorld.mem_pres`/`mem_imp_or_l` repeat M2's `World` versions (§12.59).
* `readNames` / `readNamesD`: one reading, with the content step as a parameter (§12.57,
  ReadNamesD).
* `viewTuple`/`viewTupleK`, `pullS`/`pullSK`, `pullD`/`pullDK`: one form over
  `VarSymb.content`; with them `LiftAdm0`/`LiftAdm` (§12.57).
* `Ctx.Flat.addr` = BBackTruth's `flat_addr` = BDecode's `root_of_flat` (§12.57 step 1).
* The parallel path layer along `eSW` (option (P), user 2026-11-21) is to be merged with the
  existing layer (§12.57 step 4).
* `TCanon*` reuse M1's names in namespace `OCanon` (`ModalSys.opt_absurd`, `Ctx.stage_step`, …),
  so the two families cannot be imported together.  Fix this when M1's files go (§12.36).
* OGFlat's generic renaming lemmas (`rePre`, `atItem`, `boxView_ref`, `Chain.append`, …) belong
  in a file of their own (§12.57).
* `kTheta`/`ret_K` are the `[]` instances of `kThetaC`/`ret_KC`; fold them in (§11.21).
* Path lemmas on `VarSymb` (§12.67 3c): `ext_append`, `ext_nil`, `ext_step`, `eq_root_ext` moved
  from BSyntax to UpFresh, where the rest go: CanonLeaf's `ext_append_ext`, GView's
  `ext_append_step`/`eq_root_ext`/`ext_ext`, Realise's `ext_snoc`.  CanonInd's `eq_of_rt_path` and
  ProofSubst's `Ctx.ref_empty` were deleted as duplicates (now upstream).
* **SubstTwice's §12.67 3g helpers belong upstream** (kept there to avoid rebuilding the world):
  `Step.upFree_of_struct` (Symbols, by `UpFree`), `Ctx.ref_ext_struct`, `Ctx.boxIn_reach`,
  `Ctx.diaIn_reach` (Symbols or CtxFin, by `ref_decomp`), `Term.mono_shift`, `witOpened_eq`,
  `SubE.upShiftE_mono`, `WitE.optBody_upShiftW` and friends (SubstUp), `Subst.Ok.of_entries`
  (Subst, by `CohL.congr`).  `SubE.comp_backUp`'s term case (E2) repeats
  `Term.subst_ren_natural`'s argument inline: rewrite it through that lemma, as (E1) goes through
  `Term.subst_shift_natural`.
* **`witOpened` is the plain shift at coherent levels** (`Subst.witOpened_eq`, §12.67 3g):
  `Subst.up`'s witness clause could use `upShiftW` throughout, if `coh_up` can get the opened
  clause from `witOpened_eq` instead of by construction.  Then `witOpened` and its lemmas go.
* Names with `ctxOf` that now speak of `ctxOfE` (`levels_boxIn_ctxOf`, `ctxOf_fin`, `ctxOf_step`,
  …): rename them (§12.57 step 3).

## 5. Dead or restricted code

* **The `Opt`-off B development** (BArrow's weak B, `BRet*`/`BBack*` strong B, the KB5/KDB5/S5
  cluster files on the `Opt`-off side): retire it once the `Opt`-on B work (§12.65) covers the
  same cells.  Until then it is the only completeness proof there (§12.65 decisions).

* The T-off children (`retSeed*_consistent` in `BRetChild*`, `RetDataB.ofK`, `retInvB_false`, …)
  are unused outside their files, but the companion files import helpers from them.  Move the
  helpers, then delete (§11.21).
* Restricted lemmas whose statements fail at an absent or present witness value (`size`/`weight`/
  `occ_subst`, `SharpSub`, `GK.subst`, `CorrW`/`ShiftCorrW`, `PreRead`'s `lands`): generalise
  them if ever needed (§12.57, (V)).
* Retire the K-only `QML_v12_*` files once nothing depends on them (roadmap, small items).
* Legacy files (`QML_Full_v8.lean`, `Soundness2.lean`, …) carry sorries and warnings: archive
  them or drop them from the build.
* `Ctx.RootFresh.rf` is the identity, kept so that the scripted `.root` → `.rf` migration of
  (C+) step 1 reads alike for `RootFresh` and `SlotsFrom` (§12.78 4): drop the `.rf` on
  `RootFresh` arguments and the lemma.
* ~~**V14, leftovers of the `◇⁰_y B` type**~~ **Done 2026-12-21** (the principled form below):
  steps hold positions (`Step.app/at/dia (w : Pos)`), `Addr.pos : Pos`, `Step.Supp`/`Addr.Supp`
  without a depth; the address `shift/inst/abst` and their lemmas, `WRef.toPos`, `updW`,
  `Addr.mapW` (now `Addr.move`), `SubE.posOf`, `TmFits.free`, `SubE.Moved`'s `free`,
  `SubE.CompT`'s `hfree`, `Env.get`'s `ρ`, `Env.get_bnd`, `Env.Along.get0`, `Env.get_ρ₀_push`,
  `Addr.Supp.pos_free`, `Tree.Le.arrowW`, `Tree.Moves.arrowW` gone; `Tree.Opened y` is
  `∃ ℓ, L.at y.pos = some ℓ ∧ y ∈ ℓ.opened`.  Objects step through world-level helpers
  (`Model.fstObj/sndObj/appObj/atObj/diaObj`), shared by `Model.stepObj` (positions, for `get`)
  and `Comb.eval` (world references, for combinators, which legitimately see bound worlds).  The
  web exporter writes the new steps.  Possible follow-ups: `Ty.move`'s root map `ν` and
  `Ty.Supp`'s root predicate `Q` are unused for types (types mention no roots).
  Original entry (dropped 2026-12-11, `docs/v14-plan.md` §7.2d): an
  entry's map sends positions to world references (`f : Pos → WRef`, `updW`, `Addr.mapW`,
  `SubE.posOf`, `TmFits.free`) where V13's sends them to positions, and `Env.get` takes bound
  worlds (`ρ`; `Env.get_bnd`, `Env.Along.get0`).  Both served addresses inside types stepping at
  a bound world; every reference in terms and formulas is free.  Go back to `Pos → Pos` and drop
  `get`'s `ρ`.
  *Scope (looked at 2026-12-20):* the principled form goes further than the entry.  Address steps
  themselves hold world references (`Step.app/at/dia (w : WRef)`, `Addr.pos : WRef`), and
  `Addr.Supp`, `Step.shift/inst/abst` and `Addr.shift/inst/abst` carry the bound depth for them;
  that is why `get` needs `ρ` and `projTm` needs `updW`.  Done properly: steps hold positions,
  `Addr.pos : Pos`, `Addr.Supp` without a depth, the address `shift/inst/abst` and their lemmas
  gone, `Addr.mapW` replaced by `Addr.move`, entries' maps `Pos → Pos`, `get` without `ρ`.  About
  1500 sites in some 30 files (`.dia (.free p)` 650, `.at (.free p)` 530 of which part are types,
  `.app (.free p)` 290).  Types keep `WRef` (`@▢0 A` inside `ν`).  The narrow form (entries'
  maps `Pos → Pos` with steps still holding `WRef`) would need junk values for bound steps.
* ~~**V14, `Tree.entry_bind_cases`**~~ **Done 2026-12-20**: one lemma, `Tree.entry_bindF`
  (`QML_v14_Subst`).
* ~~**V14 step 5a leftovers**~~ (2026-12-14).  *Done 2026-12-20:* one `Tree.Sk.add` (any layer, no
  freshness hypothesis), `Tree.free_of_add`, `Tree.mem_of_has` and `Tree.ArrowW.sk` in
  `QML_v14_Tree`; `View.focus_ne_c` replaced by `View.newAt_c.ne`.  Also done 2026-12-20: the
  canonical files no longer thread `hSer : Canon.Serial g` beside `H : Henk g S`; the frame
  takes `H` (`Canon.frame g S H`, `serial := H.serial`), and `Canon.model g S H`, `Canon.env H`,
  `Canon.Realises H`, `Canon.canonical H` lost their `hSer`.
* ~~**V14 trees closed under parents, structurally**~~ **Done 2026-12-20** (plan §7.2n):
  `Tree.Good.root`, `Tree.Good.parent`, after the first-order `SemTy` port removed the canonical
  chain's isolated positions.  Leftovers: the `L.Has p` premises beside `L.Has (b :: p)` in
  `Tree.Arrow.up` (`QML_v14_Tree`), `Tree.Moves.up` (`QML_v14_Move`), `Env.Fits.up`
  (`QML_v14_Model`) and `Canon`'s `up` (`QML_v14_CanonClosed`) now follow from `Good.parent`
  where a `Good` tree is at hand; but `Tree.Arrow` and the rest are stated for any tree, so the
  premises stay (looked at 2026-12-20; not worth a change).
* ~~**V14 first-order `SemTy` leftovers**~~ **Done 2026-12-20**: `Model.box_env_bridge`/
  `dia_env_bridge` gone; the four lift rows in `QML_v14_Onto` lost their `rfl` equations and
  `Model.lift_transfer`, `liftD_transfer`, `ext_cast`, `cont_cast_heq`, `ev_cast_heq`.
* ~~**V14 lift onto rows, parallel copies**~~ (2026-12-15): the four lift rows' meaning lemmas
  (`Model.sat_ontoLiftB`, `…LiftD`, `…LiftBE`, `…LiftDE`, `QML_v14_Onto`) each recompute their
  two terms' objects (`gets`) and repeat the two directions; the forward and backward forms
  differ only in which binder carries the `@`.  A shared lemma over the body context
  (`Ctx.lshape`/`Ctx.ldshape`, `QML_v14_SeqMap`) with the two addresses as parameters would
  halve `QML_v14_Onto`'s lift part; the same for the four canonical cases (`Canon.onto`).
  `Tree.WfTy.inst_arrow`/`inst_arrow_dia` (`QML_v14_LeibRel`) sit above `QML_v14_Proof`, so the
  lift formulas derive well-formedness from `nu_inv`/`dia_inv` directly; moving them down
  would need `View.Moves.wfTy` moved too.
  *Done 2026-12-20, in part:* the canonical cases (`Canon.laws`, `QML_v14_CanonOnto`) share
  `wfTy_stage` (a type carried to a stage, ten copies), `semB_ws`/`semB_fam` (the body's meaning,
  ten), `d_stage` and `d_law` (D's stage and successor, four each).  *Left, on purpose:* the four
  meaning lemmas in `QML_v14_Onto`.  What they share is the tail (the environments' fits, `sat_eqH`,
  `Term.interp_eta`, about twenty lines each); the `gets` computations and which binder carries the
  `@` differ, and a shared statement over `Ctx.lshape` with those as parameters costs about what
  it saves (looked at 2026-12-20).
* ~~**V14 `Model.Onto` holds injectivity conditions too**~~ (2026-12-17, plan §8 item 3).  D's inj
  rows (`injBoxD`, `injDiaD`) are fields of `Model.Onto` (`QML_v14_Onto`), not `Model`.  Their
  canonical proof needs the truth lemma, and `Model`'s fields are proved before it.  `Onto` is now
  "the strong-law conditions proved through the truth lemma"; rename it (e.g. `Model.Laws`), or
  move K/T/B's inj conditions there too for uniformity.  The four D canonical cases
  (`Canon.onto`, `QML_v14_CanonOnto`) repeat one route (stage, `d_posMap`, truth lemma,
  `serD_succ`, move, transfer); one lemma parametrised by the row would share it.  Likewise the
  four soundness cases (`QML_v14_Soundness`), which differ only in the meaning lemma and the
  transfer.
  *Done 2026-12-20:* renamed `Model.Laws` ("the strong laws' conditions over types"; the frame-level
  injectivity conditions stay fields of `Model`), with `Canon.laws`, `Model.one_laws`,
  `Model.fo_laws`, `Model.kripke_laws`.  The four canonical D cases share `d_stage` and `d_law`;
  the four soundness cases share `Env.world_push_newAt` and `Env.semB_push_newAt`
  (`QML_v14_Soundness`).
* **V14 canonical model, misplaced term lemmas** (2026-12-14).  *Done 2026-12-20:*
  `Term.nuBody_cast_nutm`, `diaBodyTm_cast_diatm`, `diaHeld_cast_diatm`, `move_heq_view` to
  `QML_v14_TermT`; `View.contC_move_upd` to `QML_v14_MoveLaws` (its `View.diaBody_congr` was a
  copy of the one there); `Ty.nu_inst_upd` to `QML_v14_MoveSyn`; `Ty.abst_move_inst` to
  `QML_v14_MoveSubst`; `Tree.WfTy.of_sk` to `QML_v14_Tree`; `Proof.Raw.ex_neg_of_not_all` into
  the proof library (`QML_v14_SeqMap`, by `WFF.move_instEta_inst`).  `fam_ws` was already derived
  from `fam_ren`, and `Tree.Le.openW_into` already in `QML_v14_Ctx`.  *Left, on purpose:*
  `Term.diaAt_move_of`, `Term.graft_eta`, `Term.diaAt_eta` are about `Term.diaAt`/`Term.graft`,
  which the canonical files define (`QML_v14_CanonPos`, `QML_v14_CanonNec`).

* ~~**V13 tree Craig: the tree interpolant on larger trees**~~ *Closed (user, 2026-12-22): not needed;
  V14's Craig (`QML_v14_CraigMain`) is the form kept.*  (stacked-core spec §5.20, step 4 (f).)  Milestone 1
  proves (O) only at one-node contexts without slots (`craigOne`, `craigOneND`).  Still to state and prove: (T),
  every cut-free tree sequent has a **branch-free tree interpolant on the same tree** (binders located at its
  nodes, pieces placed on it), K, D, T, 4 with strong T and D.  The user (2026-12-06) regards (T) as the most
  appropriate form of Craig for this setting, so it is a gap to fill at clean-up, not optional.  What it needs:
  `MFB.normal` gives the local form already; the conversion of each closed branch into a formula at its parent
  (`MFB.convN` per branch) must work at a node of a larger tree, so atoms' paths must keep the slot counter when
  the tree has slots off the path (a "slots only on ancestors" placement fact, or lowering that drops slot-free
  layers only), and pieces at different nodes of the tree stay as located formulas.
* ~~**V13: the move back and `□ˢ` as end-state exceptions**~~ *Settled by V14 (user, 2026-12-22):* the
  formers are the same in every system (`goto` along arrows); the axioms only add arrows (`Tree.Arrow`), the
  arrow-operation framing.  (stacked-core spec §5.20, "Revised again (user,
  2026-12-09)").  If they replace the ungated `□ₖ`, two formers are typed only under some axioms: the move back to a
  held world (B, or within 5's cluster) and `□ˢ` at the root (K5, KD5).  This departs from the 2026-11-17 rule
  "same formers everywhere".  At the end state, either fold them into the arrow-operation framing (write-up notes
  §1) or justify the exception.  Also decide whether the forgetting `⇑` stays once it is known whether it is needed.
* ~~**V13 tree Craig: `TreeNorm` after `□ₖ`**~~ *Absorbed by V14* (`docs/v14-plan.md` §5: `TreeNorm`'s
  role is not needed; V14's Craig, `QML_v14_CraigMain`, has no normalisation step).  (stacked-core spec
  §5.20, "Decided: `□ₖ` without a route gate").  Once
  the transcription along walks is built, Craig at the bottom needs neither `MFB.normal` (`QML_v13_TreeNorm`) nor
  `TreeConv`'s branch conversion.  Leaning (2026-12-06): keep `MFB.normal` as the **elimination step** (normalise,
  then transcribe with every index 0 gives base interpolants in K, D, T, 4; (T)'s entry above relies on it too), and
  retire `TreeConv`'s own conversion in favour of the generalised transcription.
* ~~**V13: Craig A and `CraigGen` restricted to binders here**~~ *Absorbed by V14* (`docs/v14-plan.md`
  §5: the walk is gone; V14's Craig covers every binder).  (stacked-core spec §5.20, "Step 1 as built", D3).
  `LocalB` (Craig A's fragment) and `Lower`'s `UpFree` ask every binder at index 0, and milestone 1 (`craigOne`)
  assumes `BindsHere`; `TreeCraig`'s `Placed`/`TStmt` carry a flag `w` for walk-node eigenroots.  Once the
  transcription along walks gives Craig for the whole language, retire Craig A and `CraigGen`, and decide whether the
  flag `w` stays (it marks the base fragment that `TreeNorm` eliminates to).
* ~~**V13: `∀ⁱ`/`∃ⁱ` binders are a stand-in for `⇑` as a type former**~~ *Absorbed by V14* (`docs/v14-plan.md`
  §5: binders range over `@m A` types, which nest).  (stacked-core spec §5.20, "`∀ⁱ` against `⇑`
  types").  The binders are equivalent to outermost-only `⇑ⁱA`, which is not compositional (`boxtm (⇑x)`,
  `⟨⇑x, z⟩` untypable), so they inherit its lack of principle (user, 2026-12-07).  At the end state: `⇑` as a type
  former, nested anywhere, with `∀ⁱx:A` as notation for `∀x:⇑ⁱA`; decide whether `□(⇑A)` ranges beyond what its
  terms denote (the power question).  Step 1's machinery (slots at walk nodes) stays as the top-level case.
  *Lean idea (user, 2026-12-07):* with `⇑A` types, code `ModalSys` as a set of arrow operations whose object
  content is a transport map per operation (and an onto law per strong flag), as in `docs/writeup-notes.md` §1.
* ~~**V13: drop free witness roots**~~ *Absorbed by V14* (`docs/v14-plan.md` §5: V14 has no witness
  entries).  (decided, user 2026-12-08; stacked-core spec §5.20, "Decided: the source
  reading").  `x : ?A` is the impression of a possible object held at a source; free witness roots carry the bare
  reading (`Env.Fits.wroot`: absent or any object) and go.  Checked: no construction creates one (only `.decl`
  entries are added), they come only from the starting context, nothing presented needs them.  Remove:
  `Entry.wit` (so `Entry` is `decl` only, or `Layer.entries : List VarType`), `Tree.Wit`'s root case, `Tree.Ref`'s
  witness-root clause, `Env.Fits.wroot`, `Subst`'s `wroot` (`FitsW` at roots), `LeibRel.wroot`, the `◇⁰`-at-a-root
  cases of `Leibniz`, `CraigGen`'s `hwit` and `CraigReady.wit`, `Lower.ref`'s witness-root branch, `CanonEnv`'s
  cases, `CraigGen`'s `filterMap` on entries; also `SatFits`, `SatSubst`, `SatAgree`, `SeqRepl`, `SubstComp`,
  `SubstEta`, `SubstLaws`, `MoveSubst` (about 55 sites in 16 files).  Restate `Ctx.root` without witness entries.
  Witness naming, if ever built, introduces an alias (`witEq` to a sourced witness), not a free root.
* ~~**V13 (optional): strong D as witnessed `D_open`**~~ *Settled by V14 (user, 2026-12-22):* strong D is D's
  rows (`Kind.ser`, `onto`/`inj ser`), V13's form derived (`Proof.dStrong`, `QML_v14_StrongD`).  (user, 2026-12-08.)  `Cover.ext` is the one `Cover` row not
  along a move (`p = q`, its `𝟙` term ignored): a fresh `o : ◇𝟙` at the focus with `◇_o ⊤`.  Replace it by a
  witnessed form of D's rule: from `χ` derived with a fresh `o : ◇𝟙` at `p` and a new child `q` where `o` is opened,
  infer `χ` (D's world opened with its source).  Interderivable with `Cover.ext` (`◇_o`-elim one way, `◇_o`-intro
  the other), so no change in power; it pairs weak and strong D as `◇` and `◇_x` (witnessed rules follow the K
  paradigm), fits the source reading of `?A`, and leaves `Cover` with moves only.  Not a cross-world `Cover` row
  for D: the tree does not record which rule made a branch, and on a `□`-intro branch that row would give a Barcan
  formula for worlds (every successor in a held extent), on a plain `◇`-elim branch the naming principle.

## 6. Small items, any time (roadmap)

* Named `◇`-duals of `T_box` and `four_box`; `Actual s := ∃a. Here s a`.
* ~~**Web tool:** `web/mockup/index.html`~~ *Done (2026-12-22, user): deleted.*  It was the first single-file mock-up. The real tool in
  `web/src` supersedes it (`docs/web-tool-plan.md` §8, step 1). It is kept for reference; delete
  it once the user no longer needs it for comparison.
* ~~**Web export contexts (V14):**~~ *Done (2026-12-22):* every export goes through `Ctx.ofTO`
  (`web/src/export/lean.ts` has no modes left); `Ctx.ofEnt`, `Ctx.ofTy`, their trees and inclusion
  lemmas, and `Ctx.ofPos`'s inclusion lemmas are deleted, `Ctx.ofPos` kept as the positions-alone
  view for `ofTO`'s well-formedness condition; `QML_v14_WebExamples` regenerated.  The entry was: `QML_v14_Export` has four context constructors, each added by a
  stage of the web tool: `Ctx.ofPos` (empty layers), `Ctx.ofEnt` (base entries), `Ctx.ofTy` (typed
  entries) and `Ctx.ofTO` (typed entries and opened contents), each with its own inclusion lemmas.
  `ofTO` covers the others; once the web tool is stable, export everything through it (or one
  constructor over `List (Pos × Layer)` with decidable side conditions) and drop the rest,
  regenerating `QML_v14_WebExamples`. Kept apart so far so that earlier stages' output stays byte
  for byte the same (`docs/web-tool-plan.md` §11).  *Assessed (2026-12-22):* about 190 references
  in `QML_v14_Export`, 24 in the exporter (`web/src`) and 600 in the generated examples; a pass of
  its own, with the TypeScript side, once the tool is stable.
* **`≡` and `Term.eta` with fuel (V14):** `QML_v14_Export` copies `WFF.eqH` and `Term.eta` as
  `WFF.eqHF` and `Term.etaF`, recursing on a number (falling back on the originals at `0`), so
  that the exporter's lines check by unfolding; `WFF.eqH_eqHF`/`Term.eta_etaF` equate them for any
  fuel (`docs/web-tool-plan.md` §11.4, 4b spike).  A duplicate of each definition: if Lean ever
  unfolds well-founded definitions on closed terms, or if the originals are redefined with fuel
  (their equation lemmas then proved once), drop the copies.
* ~~**`instEta` and `instFresh` (V14)**~~  *Done (2026-12-22, user):* the sequent rules `∀R`/`∃L`
  (`QML_v14_Seq`) take the fresh root as natural deduction does (`instFresh`).
  `WFF.instEta_eq_instFresh` (`QML_v14_EtaFresh`, which no longer imports Leibniz) now sits below
  `Seq`.  Identity and replacement, whose `∀L`/`∃R` instantiate at the root's η-expansion (the one
  term for it), meet the rules through it, so `WFF.instEta` stays as their instance.  Gone:
  `Der.Raw.etaRD`/`etaLD` and `WFF.instFresh_eta` (NDSeq), `WFF.occ_instEta`; `SeqND`'s
  `instEta_iff` casts and the linear files' conversions.  New `instFresh` forms, each from its
  `instEta` one through the equation: `WFF.subst_instFresh` (SeqSubst), `WFF.instFresh_subst_inst`
  (SeqCut), `Hyp.Subst.instFresh_eta` (CraigEigen), `WFF.occ_instFresh`, `WFF.sz_instFresh`;
  Subformula's steps are `allFresh`/`exFresh`.  `Proof.Raw.instEta_iff` (Leibniz) stays for the
  ND proofs written against `instEta` (Barcan, SeqMap's `ex_neg_of_not_all`, LinKit).
* ~~**Linear trees (V14, `QML_v14_Lin*`, 2026-12-22): duplicates.**~~  *Done (2026-12-22):*
  `WFF.wk_wk` now lives in `QML_v14_MoveComp` (`LinPack`'s `wk_trans`, `Limit`'s and `Export`'s
  `wk_wk'` gone); `Ctx.ext_of` in `QML_v14_Ctx` (`CraigBase`'s and `LinNu`'s `eq_of_parts` gone);
  `Hyp.Reads.focus` in `QML_v14_Seq` (Craig's orientation; `LinInst`'s gone); `WFF.wk_all` and
  `WFF.wk_ex` are corollaries of one `WFF.wk_quant` (`LinGrow`); `Ctx.Inc.wfTyMv` kept (the type as
  `WFF.move` writes it), proved from `Ctx.Inc.wfTy`.  *Kept:* the linear `LinPr.nu_up` and
  `LinPr.inst_fresh` (`LinKit`), the originals' forms for linear proofs.
* ~~**`Frame.Obj.mk_inj` (V14, 2026-12-22)**~~  *Done (2026-12-22):* in `QML_v14_Model` beside
  `Frame.Obj.eq_of_eq`; `QML_v14_Iso` no longer imports `SemEqH`.
* ~~**Whole-code-base pass (2026-12-22, user: "one quick pass over the whole code base")**~~
  *Done (2026-12-22):* 25 V14 lemmas nothing used deleted (`Ctx.bx_bind`, `val_up`,
  `exists_ob_ge`, `Term.diaAt_view`, `SemTy.ofTy_upd`, `SemTy.ofTyK_abst`, `Hyps.occ_cons`,
  `Term.move_fn_heq`, `Ctx.atP_self`, `LinPr.mono_front`, `WFF.wk_and`/`or`/`bot`/`top`,
  `WFF.move_goto`, `Ctx.atP_tree`/`focus`, `ofTyK_congr`, `Model.stepObj_at`, `Term.interp_heq'`,
  `wsem_move`, `Subst.env_agree`, `Bnd.ins_succ`, `Ctx.on_self`, `SubX.of_sub`,
  `Env.set_reread`); kept though unused: the named results and the export's `View.wfTy_*` family.
  `Tree.WfTy.nu_of_bd`/`dia_of_bd` moved from `QML_v14_Export` to `QML_v14_MoveComp`, so
  `QML_v14_Strengthen` (and the linear trees) no longer import the web export's support file.
  Web: ten functions nothing used deleted (`shiftTerm`, `termFreeVars`, `rootRegistry`, `varsAt`,
  flat `depthOf`, `isFTheorem`, `negBody`, `renameFree`, `samePath`, `termMentions`).  Stray build
  logs (`lean_build_*.txt`, from the initial commit) removed; `README.md` rewritten for the current
  development; `web/README.md` and `CLAUDE.md` brought up to stage 4 and Flat K.  Checked and
  clean: no V14 module outside `TOP14`'s closure, no TODO markers.
* ~~**Constructive pass (V14, 2026-12-22)**~~  *Done (2026-12-22):* SeqIdC is gone (SeqId converted
  in place).  `QML_v14_Countable` now encodes terms and formulas by `QML_v14_DecEq`'s codes
  (`DCode` countable through `DCode.toCode`, its leaves by `natCode`; its own `Code` encoding, about
  170 lines, gone).  `WFF.decIsAtom` moved to `QML_v14_Seq` (beside `WFF.IsAtom`), `Hyps.ImgD.sub`
  to `QML_v14_DecEq`, and the list helpers there as `List.indexD` (was `Hyps.index`) and
  `List.memMapD`.
* ~~**`Ctx` into `View` (V14, 2026-12-25; plan §7.2r).**~~  *Done (2026-12-25, plan §7.2t):* one
  structure `Ctx`, `View` gone; the clashing notions renamed (`bindAt`, `MovesT`, `ShrinkT`), the
  restatements dropped.
* ~~**`Term.wkTo` along `Tree.Le.refl` (V14, 2026-12-25; plan §7.2r).**~~  *Done (2026-12-25):*
  at `ν.B` a term's own branch and the formula's `ν` are one context, so `WFF.eqH`/`eqHNu` (and
  the export copy `WFF.eqHF`) use the bodies as they stand; at `◇A` the weakening is real (the
  second content opened) and stays, its bounds `Ctx.le_diaXX₁/₂` without the `Le.refl` step.  The
  proofs that unwrapped the identity move (`WFF.eqH_move`, `WFF.subst_eqH`, `sat_eqH`, soundness of
  the injectivity laws, `EqFact.app`, `Proof.Img.eqH_graft`, `WFF.eqH_nu_move`) lost a step; one
  `Term.move_agree` (two moves agreeing, into equal contexts) in `QML_v14_TermT` replaces the
  copies in `CanonNec` and `CanonGT` (`move_agree'`).
* ~~**Slow binder proofs in the web export (V14, 2026-12-25).**~~  `WebExport.Check26` (strong
  surjective 5) needed about 22 s per statement: a quantifier's well-formedness proof through an
  arrow, elaborated inside the statement while its context was still being worked out (as a
  theorem with its statement fixed it is instant; postponing it with `by exact` cured Check26 but
  sent Check25 past the heartbeat limit).  *Done (2026-12-25):* the exporter carries the Lean
  context through each formula and states every non-atomic binder proof once, `theorem wN :
  Ctx.WfTy <context> T` (`binderWf` in `web/src/export/lean.ts`); the heartbeat allowance is gone.
  `QML_v14_WebExamples` compiles in 1m06 (was 2m35), 69 lines longer.
* **`Der.Raw` and `Normal.Raw` onto boards (V14, 2026-12-25; plan §7.2s).**  Natural deduction is
  one board-indexed type (`Pf`, `Proof.Img`); the tree sequents (`Der.Raw`) and the normal proofs
  (`Neutral.Raw`/`Normal.Raw`) still take hypotheses at their own contexts, behind public
  `Der`/`Proof.Normal` over `HypAt`.  Board-indexed versions (as `Pf`) would drop the `HypsIn`
  bookkeeping of `toND`, `toNormal`, `cutElimD` and Craig; large (SeqCut, NormalSub, Craig*), and
  nothing is wrong with them as they are.
  *Spike (2026-12-25; kept out of the repo, user's decision: record, port later if at all):*
  `DerB σ k B Δ Θ` over `List (HypOn σ B)`, the tree-growing rules mapping both lists by
  `HypOn.wk` (as `Pf`).  Built and compiling: every case of `mapHD` (images as data, `MovedD`;
  one lemma `Moved.grow` serves every tree-growing rule, `MovedD.map` searches the mapped list by
  `DecidableEq`), `liftH` (`mapHD` along an inclusion), `toND` into `Pf` for ax, ∧L, ∀R, goto-L,
  and `CutStmt` (cut formula read onto the board, `readB`; `readB_wk` by `WFF.wk_wk`) with the
  ∀R case of `permR`.  Findings: `toND` clearly simpler (goto-L 2 lines against 9; the reading
  helpers `useOn`, `discharge`, `closeRead`, `posTree`, ... go; ∀R about 14 lines, list
  reordering); `mapHD` a wash (no `HypsIn`, `Reads`/`Same`; instead the lists re-mapped at each
  tree-growing rule); `permR` ∀R 12 lines against 7, one `▸` by `readB_wk`.  Untested: the cut
  stated over a `HypOn` on the board by size induction (principal cases matching directly, no
  `Reads`); substitution (SeqSubst, needed by the principal ∀/∃ cases), Craig (the main risk),
  NormalSub.  Size: about 20 files, 11k lines, at least as large as retiring `Proof.Raw`.
  Suggested order if taken up: SeqMap, SeqCut + SeqSubst, then a go/no-go check.
* **Readings in the web export (V14, 2026-12-25; plan §7.2s).**  Each exported line states its
  hypotheses' reading as a theorem (`rN : HypsIn [hs] c`, one per context and list), a chain of
  `Ctx.in_of_ofTO`; `QML_v14_WebExamples` grew from about 13,000 to 16,200 lines.  A lemma reading
  a whole list on one tree at once (all the hypotheses' contexts on prefixes of the same position
  list) would make each reading one line.  **Done (2026-12-25)**: the lists are inferred from the
  context names, the layout packs short arguments, and each reading is one line (`by hyps_ofTO`);
  the file is 11,822 lines, its compile time unchanged.
* ~~**Names left by the `View`/`Ctx` merge (V14, 2026-12-25; plan §7.2t).**~~  *Done
  (2026-12-25):* `Ctx.Moves`, `Ctx.Shrink` and `Subst.OnC` held their `View`-era part in a field
  `view`; they now `extend` it (`Ctx.MovesT`, `Ctx.ShrinkT`, `Subst.On`), so `N.view.focus` reads
  `N.focus` and a bare part is `N.toMovesT`, `h.toShrinkT`, `h.toOn` (about 800 sites).
  `Ctx.atP_congr` (a copy of `Ctx.at_congr`) is gone and `Ctx.inc_atP` is `Ctx.inc_at`.  The
  formers' aliases `Ctx.nu`, `Ctx.goto`, `Ctx.bind` stay (formula-facing names, §7.2t).
  Then `Subst.OnC`, adding nothing to `Subst.On`, was merged into it (2026-12-25): its lemmas are
  `Subst.On`'s, its `openW` (the only clash) is `On.openW` at `rfl`, and the double constructors
  `⟨⟨…⟩⟩` are single.
