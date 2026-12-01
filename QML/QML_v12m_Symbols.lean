import Mathlib.Tactic

/-!
# QML v12m — foundations: modal systems, types, addresses, contexts, annotations

The generalised counterpart of `QML_v12_Symbols`, parameterised by a modal system (`ModalSys`,
a type class, so the parameter is invisible in the notation).  With every flag off it is K.

* **Variable symbols are ADDRESSES**: a root and a path of steps.  Steps are either
  *projections* (`fst`, `snd`, and under T `here`), which stay at the current level and are always
  reached from the parent (`Ctx.ref`), or *level steps* (`box`, `dia`, and under 4 `keep`), which
  descend into a modality and must be visible.
* **Weak T** reads a necessary object at the current world: `u.here : A` for `u : □A`.  It is a
  projection, so it needs no context entry.  It is a different step from `box`: for `u : □□C`,
  inside a `□` the address `u.here.box` is `u(w)(v)` while `u.box.here` is `u(v)(v)`.
* **Collapsing** a level turns a `box` into `here` (`VarSymb.collapse k`: the level step with
  exactly `k` level steps after it).  It moves syntax from a `□` view to the current level.
* **Weak 4** keeps a necessary object inside a `□`, restricted to the worlds accessible from there:
  `u.keep : □A` for `u : □A`.  At each level an address records whether an object was evaluated
  (`box`) or kept (`keep`), so every object has one address.
* **Shifting** inserts a `keep` below a level (`VarSymb.shift k`).  It moves syntax from a `□` view
  one view further in.
* **T and 4 together** make `u.box` the kept copy read where it was kept (`u.keep.here`).  A view
  then shows only `u.keep` (`ModalSys.keepOnly`), so its entries stay independent and every object
  still has one address; `VarSymb.inner` builds the contents address for either case.
-/

namespace V12M

set_option linter.unusedSectionVars false

/-! ## Modal systems -/

/-- The modal principles in force.  K has every flag off. -/
class ModalSys where
  /-- Weak T: necessary objects can be read at the current world (`u.here`). -/
  T : Bool
  /-- Weak 4: necessary objects stay visible, restricted, inside `□` (`u.keep`). -/
  Four : Bool
  /-- Strong T, the **possible-object form** (`W`: witnessed, as `BStrongW`, `FourStrongW`): every
      object has a possible object realised at the current world with it as its content there.
      Needs weak T, which the rules using it require.  (Named `TStrong` before 2026-11-16; a plain
      `XStrong` is a necessary-object form.) -/
  TStrongW : Bool
  /-- Weak D: every world has an accessible world. -/
  D : Bool
  /-- Strong D, a **possible-object form** (`W`): some possible object has a nonempty extent,
      `⊢ ∃x:◇𝟙. ◇_x ⊤`.  (Named `DStrong` before 2026-11-16; D needs no necessary-object form.) -/
  DStrongW : Bool
  /-- Weak B: what is possibly necessary is true, for closed formulas, `◇□ψ ⊢ ψ`. -/
  B : Bool
  /-- Strong B: round trips are named — `Back` (an object comes back as a given value from every
      successor) and the returning possibility `◇[d ↦ t]` — and every object is the constant round
      trip of some carrier (`docs/v12-modal-extensions.md` §11).  Needs weak B, which the rules
      using it require. -/
  BStrong : Bool
  /-- Strong B with **witnessed ways home** (rows 3–4, `docs/v12-modal-extensions.md` §11.23):
      along any arrow, some possible object at its source has the arrow in its extent, with any
      given content at its target.  Read at a returning possibility's way home it is B's unit
      `A → □◇A` per arrow (`Proof.ret_realise`); read at its arrow out it names the route,
      which is derivable (`Proof.ret_route_node`).  Needs strong B, which the rules using it
      require. -/
  BStrongW : Bool
  /-- ⭐Strong 4, the **`□`-lift** (`docs/v12-modal-extensions.md` §3 4, "4's strong forms"):
      along any arrow, every necessary object at its target is the restriction (`keep`) of one at
      its source.  Rows `(□,□)` and `(◇,□)` of 4's grid.  Needs weak 4, which the rule requires. -/
  FourStrong : Bool
  /-- ⭐Strong 4, the **`◇`-lift**: along any arrow, every possible object at its target is the
      restriction of one at its source.  The join `◇◇A → ◇A` follows with `four_dia`.  Rows
      `(□,◇)` and `(◇,◇)`.  Needs weak 4, which the rule requires. -/
  FourStrongW : Bool
  /-- ⭐Weak 5 (`docs/v12-modal-extensions.md` §3 5, "5: scope and plan"): for arrows `a : w → v`
      and `b : w → s` an arrow `side a b : v → s`, and possible objects stay visible inside `□`,
      their extents moved across (`x.side`). -/
  Five : Bool
  /-- ⭐Strong 5, the **gather**: along any arrow `a : w → v`, every necessary object at `v`, read
      along the side arrows `side a b`, is one at `w`.  Needs weak 5, which the rule requires. -/
  FiveStrong : Bool
  /-- **The box view of possible objects** (branch `wip/in-atom`, docs §12.13–12.16): inside a
      view, each possible object of the context one level out is a **witness** whose value along
      the arrow just taken (present or not) is in view, read by `◇⁰`.  A language switch, not an
      axiom: off, the language is the one every existing construction is built for; it is on while
      the constructions are extended, and goes when they all are. -/
  Opt : Bool := false
  /-- **The stage of the build** (branch `wip/in-atom`): the box view of possible objects is built
      for K and D first (M1), then T (M2); 4, B (weak and strong) and 5 each read it in their own
      milestone (docs §12.10), and this field loses a disjunct with each.  Meanwhile their syntax
      may assume `Opt` off.  4 reads it, with and without T (docs §12.53, 4b: under T and 4 the
      `keepOnly` notation, `ModalSys.keepOpt`).  Weak B will read it with T and 4 off (`⇑`'s stage
      4, docs §12.68, step 4-0: the disjunct `B` becomes `B && (T || Four)`). -/
  optStage : Opt = true → (B || BStrong || Five) = false := by decide
  /-- ⭐Strong T, the **necessary-object form** (NecT, `docs/v12-modal-extensions.md` §12.36):
      every object is the value here (`u.here`) of a necessary object, `Proof.T_nec`.  Needs weak
      T and `Opt` (the rule states `u.here ≡ t`, and `≡` exists at every type only with `Opt` on),
      which the rule requires; its law, `Model.necRet_exists`, is asked only then. -/
  TStrong : Bool := false

/-- The system K. -/
def ModalSys.K : ModalSys :=
  ⟨false, false, false, false, false, false, false, false, false, false, false, false, false,
    by decide, false⟩

/-- With B on, `Opt` is off (for now: `ModalSys.optStage`; goes at step 4-0, docs §12.68). -/
theorem ModalSys.noOpt_of_B [ModalSys] (h : ModalSys.B = true) :
    ModalSys.Opt = false := by
  cases hO : ModalSys.Opt
  · rfl
  · have := ModalSys.optStage hO; simp [h] at this

/-- With B and T on, `Opt` is off (`ModalSys.optStage`).  For now by B alone; after step 4-0
    (docs §12.68) the hypothesis on T is what excludes `Opt`. -/
theorem ModalSys.noOpt_of_BT [ModalSys] (h : ModalSys.B = true) (_hT : ModalSys.T = true) :
    ModalSys.Opt = false :=
  ModalSys.noOpt_of_B h

/-- With B and 4 on, `Opt` is off (`ModalSys.optStage`).  For now by B alone; after step 4-0 the
    hypothesis on 4 is what excludes `Opt`. -/
theorem ModalSys.noOpt_of_BFour [ModalSys] (h : ModalSys.B = true)
    (_hF : ModalSys.Four = true) : ModalSys.Opt = false :=
  ModalSys.noOpt_of_B h

/-- With strong B on, `Opt` is off (for now: `ModalSys.optStage`). -/
theorem ModalSys.noOpt_of_BStrong [ModalSys] (h : ModalSys.BStrong = true) :
    ModalSys.Opt = false := by
  cases hO : ModalSys.Opt
  · rfl
  · have := ModalSys.optStage hO; simp [h] at this

/-- With 5 on, `Opt` is off (for now: `ModalSys.optStage`). -/
theorem ModalSys.noOpt_of_Five [ModalSys] (h : ModalSys.Five = true) :
    ModalSys.Opt = false := by
  cases hO : ModalSys.Opt
  · rfl
  · have := ModalSys.optStage hO; simp [h] at this

/-- 4's lifts are derivable: with T and 5 (`Proof.keep_lift_T`), or with 5, T and strong B off, from
    the closed sentences `Proof.five_refl` necessitates (`Proof.keep_lift_F`): weak B gives them
    wherever something is accessible, and without B the tree's root is a hub that holds them
    (docs, "K45 and KD45 without both lifts: the hub"). -/
def ModalSys.liftsProved [ModalSys] : Bool :=
  ModalSys.Five && (ModalSys.T || !ModalSys.BStrong)

/-- The tree's nodes must hold those closed sentences: the lifts are derived from them, T off, and
    not both lifts are given by flag. -/
def ModalSys.axNeed [ModalSys] : Bool :=
  ModalSys.liftsProved && !ModalSys.T && !(ModalSys.FourStrong && ModalSys.FourStrongW)

/-- ⭐**The tree's root is a hub**, not the world asked about: B off, so nothing gives the closed
    sentences at the root itself. -/
def ModalSys.hubFlags [ModalSys] : Bool := ModalSys.axNeed && !ModalSys.B

/-- 4's `□`-lift in force: `FourStrong`, or derivable. -/
def ModalSys.fourL [ModalSys] : Bool := ModalSys.FourStrong || ModalSys.liftsProved

/-- 4's `◇`-lift in force: `FourStrongW`, or derivable. -/
def ModalSys.fourLW [ModalSys] : Bool := ModalSys.FourStrongW || ModalSys.liftsProved

/-- The language without the box view of possible objects: `Opt` off, so no view has witnesses.
    What every construction built before it assumes (branch `wip/in-atom`, docs §12.16). -/
class ModalSys.NoOpt [ModalSys] : Prop where
  noOpt : ModalSys.Opt = false

/-- `Opt` is off: an assumption, `NoOpt`, or a flag in context that excludes it (`optStage`).
    The default for constructions that exist only in the `◇⁰`-free language. -/
macro "opt_off" : tactic => `(tactic| first
  | assumption
  | exact ModalSys.NoOpt.noOpt
  | exact ModalSys.noOpt_of_B ‹_›
  | exact ModalSys.noOpt_of_BT ‹_› ‹_›
  | exact ModalSys.noOpt_of_BFour ‹_› ‹_›
  | exact ModalSys.noOpt_of_BStrong ‹_›
  | exact ModalSys.noOpt_of_Five ‹_›)

/-- The systems without T: the growing tree's first canonical model (`GCanon*`), and M1's tree
    (`OCanon*`) and its Leibniz (`LeibnizH`) until M2 step 6 generalises them. -/
class ModalSys.NoT [ModalSys] : Prop where
  noT : ModalSys.T = false

theorem ModalSys.NoT.absurd [ModalSys] [ModalSys.NoT] (h : ModalSys.T = true) : False := by
  rw [ModalSys.NoT.noT] at h
  cases h

/-- 4 off, `Opt` free: what the box view's own constructions (M1's and M2's trees, `OCanon*` and
    `TCanon*`, and their Leibniz and reading renamings) are built for until 4c extends them along
    4's growing tree (docs §12.53). -/
class ModalSys.NoFourO [ModalSys] : Prop where
  noFour : ModalSys.Four = false

theorem ModalSys.NoFourO.absurd [ModalSys] [ModalSys.NoFourO] (h : ModalSys.Four = true) :
    False := by
  rw [ModalSys.NoFourO.noFour] at h
  cases h

/-- The systems without B.  B's accessible worlds lead back to their origin, against the order
    of construction; its canonical model is the arrow-based network (`BArrow`).  Strong B needs
    weak B, so it is off too.  Their canonical model is the staged tree (`Canon`) without 4's strong
    forms and the growing tree (`GArrow`) with 4. -/
class ModalSys.NoB [ModalSys] : Prop extends ModalSys.NoOpt where
  noB : ModalSys.B = false
  noBStrong : ModalSys.BStrong = false
  /-- 5 is covered with 4 and both of 4's lifts — K45, KD45 and S5 (the cluster model,
      `GArrow.cmodel`, `docs/v12-modal-extensions.md` §3 5); its other systems are not yet. -/
  fiveCluster : ModalSys.Five = true → ModalSys.Four = true ∧
    ModalSys.fourL = true ∧ ModalSys.fourLW = true
  /-- With the hub (K45 and KD45 without both lifts), strong 5 comes with strong 4: without it,
      strong 5 is incomplete as ruled (docs, "K45 and KD45 without both lifts: the hub", 6). -/
  hubFiveS : ModalSys.hubFlags = true → ModalSys.FiveStrong = true → ModalSys.FourStrong = true

/-- **Scope: B off, `Opt` free**: what the `◇⁰` constructions without B (M1's and M2's trees,
    the growing tree with `◇⁰`, `OCanon*`, `TCanon*`, `OG*`, `OA*`) are built for.  Until step
    4-0 it follows from `Opt` (`ModalSys.optStage`); after it, B with `Opt` is admitted and these
    constructions ask for it (docs §12.68, "Clean-up: the soundness wrapper"). -/
class ModalSys.NoBO [ModalSys] : Prop where
  noB : ModalSys.B = false

instance ModalSys.NoBO.ofNoB [ModalSys] [ModalSys.NoB] : ModalSys.NoBO := ⟨ModalSys.NoB.noB⟩

/-- 5 off: what the staged tree and the growing tree are built for (with 5, the cluster model). -/
class ModalSys.NoFive [ModalSys] : Prop where
  noFive : ModalSys.Five = false

/-- ⭐**The systems the staged canonical model is built for**: B and 5 off, and 4's strong forms
    off when 4 is on (with 4 the growing tree covers every strong form, `GArrow`). -/
class ModalSys.StagedSys [ModalSys] : Prop extends ModalSys.NoB, ModalSys.NoFive where
  noLift : ModalSys.Four = true → ModalSys.FourStrong = false ∧ ModalSys.FourStrongW = false

/-- ⭐**The systems the growing tree is built for**: B and 5 off (4 on, its strong forms free). -/
class ModalSys.GrowSys [ModalSys] : Prop extends ModalSys.NoB, ModalSys.NoFive

theorem ModalSys.NoB.absurd [ModalSys] [ModalSys.NoB] (hB : ModalSys.B = true) : False := by
  rw [ModalSys.NoB.noB] at hB
  cases hB

theorem ModalSys.NoFive.absurdFive [ModalSys] [ModalSys.NoFive] (hV : ModalSys.Five = true) :
    False := by
  rw [ModalSys.NoFive.noFive] at hV
  cases hV

theorem ModalSys.NoB.absurdStrong [ModalSys] [ModalSys.NoB] (hB : ModalSys.BStrong = true) :
    False := by
  rw [ModalSys.NoB.noBStrong] at hB
  cases hB

/-- A link (5 without 4) is never formed under `NoB`: there 5 comes with 4. -/
theorem ModalSys.NoB.absurdLink [ModalSys] [ModalSys.NoB] (hV : ModalSys.Five = true)
    (hF : ModalSys.Four = false) : False := by
  have h := (ModalSys.NoB.fiveCluster hV).1
  rw [hF] at h
  cases h

/-- ⭐**The strong forms cohere** (`docs/v12-modal-extensions.md` §11.23): strong B with witnessed
    ways home contains strong T at the own arrow (`Model.posRet_of_posBack`), and only strong T's
    rule introduces `Here` atoms, so a system with it and T has strong T too; completeness under
    `BStrongW` asks for this.  (It contains strong D as well, `Model.posSerial_of_posBack`, but
    there no flag is needed: strong D's law is asked of a model only under `DStrongW`, and its
    formula is derivable by naming a route, itself derivable, `Proof.ret_route_node`.) -/
class ModalSys.WCoh [ModalSys] : Prop extends ModalSys.NoOpt where
  strongT : ModalSys.BStrongW = true → ModalSys.T = true → ModalSys.TStrongW = true

/-- Under T and 4 a view shows only kept objects: the contents of `u` are `u.keep.here`. -/
def ModalSys.keepOnly [ModalSys] : Bool := ModalSys.T && ModalSys.Four

theorem ModalSys.keepOnly_flags [ModalSys] (hk : ModalSys.keepOnly = true) :
    ModalSys.T = true ∧ ModalSys.Four = true := by
  simpa [ModalSys.keepOnly] using hk

/-- ⭐**The `keepOnly` notation reads possible objects** (T and 4 with `Opt`, docs §12.53, 4a):
    a `□` view has no arrow witnesses, and `◇_x`'s content is `x.keep.at`
    (`VarSymb.content`), as `u.box` is `u.keep.here` (`VarSymb.inner`). -/
def ModalSys.keepOpt [ModalSys] : Bool := ModalSys.keepOnly && ModalSys.Opt

/-- ⭐**`⇑` is in force** (docs §12.65, (D1)): B with `Opt`, at first.  The end state (`⇑` in
    every system, §12.54) lifts the gate; strong 4 and 5 without 4 join it when their entries are
    built. -/
def ModalSys.upOn [ModalSys] : Bool := ModalSys.B && ModalSys.Opt

theorem ModalSys.B_of_upOn [ModalSys] (h : ModalSys.upOn = true) : ModalSys.B = true := by
  simp only [ModalSys.upOn, Bool.and_eq_true] at h
  exact h.1

theorem ModalSys.upOn_eq_false_of_noOpt [ModalSys] (h : ModalSys.Opt = false) :
    ModalSys.upOn = false := by
  simp [ModalSys.upOn, h]

theorem ModalSys.Opt_of_upOn [ModalSys] (h : ModalSys.upOn = true) : ModalSys.Opt = true := by
  simp only [ModalSys.upOn, Bool.and_eq_true] at h
  exact h.2

/-- **For now `⇑` is off everywhere**: `Opt` excludes B (`ModalSys.optStage`).  Step 4-0 (docs
    §12.68) removes it; its uses are the `⇑` entries of `docs/v12-cleanup.md`. -/
theorem ModalSys.upOn_false [ModalSys] : ModalSys.upOn = false := by
  cases hB : ModalSys.B
  · simp [ModalSys.upOn, hB]
  · simp [ModalSys.upOn, ModalSys.noOpt_of_B hB]

theorem ModalSys.upOn_ne_of_noOpt [ModalSys] (hO : ModalSys.Opt = false) :
    ModalSys.upOn ≠ true := by
  simp [ModalSys.upOn, hO]

theorem ModalSys.upOn_ne_of_noB [ModalSys] (hB : ModalSys.B = false) :
    ModalSys.upOn ≠ true := by
  simp [ModalSys.upOn, hB]

/-- `⇑` is in force only with T off (for now: `ModalSys.optStage`). -/
theorem ModalSys.noT_of_upOn [ModalSys] (hU : ModalSys.upOn = true) : ModalSys.T = false := by
  rw [ModalSys.upOn_false] at hU; cases hU

/-- `⇑` is in force only with 4 off (for now: `ModalSys.optStage`). -/
theorem ModalSys.noFour_of_upOn [ModalSys] (hU : ModalSys.upOn = true) :
    ModalSys.Four = false := by
  rw [ModalSys.upOn_false] at hU; cases hU

theorem ModalSys.upOn_absurd_T [ModalSys] (hU : ModalSys.upOn = true)
    (hT : ModalSys.T = true) : False := by
  rw [ModalSys.noT_of_upOn hU] at hT; cases hT

theorem ModalSys.upOn_absurd_Four [ModalSys] (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = true) : False := by
  rw [ModalSys.noFour_of_upOn hU] at hF; cases hF

set_option hygiene false in
/-- **`⇑` is off here by scope**: dismiss a `WFF.up` case by its gate `h`, through `Opt` being
    off (`opt_off`), B being off, T or 4 being on (`ModalSys.optStage`; docs §12.68, 4-0), no
    arrow witnesses (`ModalSys.NoArrowWit`), or a structure in context that carries one of these
    (`Ctx.Collapses`: T; `Ctx.Shifts`: 4; `Ctx.ReadsNames`, `Ctx.ReadsNamesD`: their `noUp`), or
    a local `ModalSys.UpOff` (an argument or section variable, never the global fallback).
    Never through `ModalSys.upOn_false`, so it stays valid when the gate opens. -/
macro "up_scope" h:term : tactic => `(tactic| first
  | exact absurd $h (ModalSys.upOn_ne_of_noOpt (by opt_off))
  | exact absurd $h (ModalSys.upOn_ne_of_noB
      (by first | assumption | exact ModalSys.NoB.noB | exact ModalSys.NoBO.noB))
  | (exfalso; apply ModalSys.upOn_absurd_T $h; assumption)
  | (exfalso; apply ModalSys.upOn_absurd_Four $h; assumption)
  | exact (ModalSys.NoArrowWit.upOn_absurd $h).elim
  | (exfalso; apply ModalSys.upOn_absurd_T $h; exact (‹V12M.Ctx.Collapses _ _ _›).hT)
  | (exfalso; apply ModalSys.upOn_absurd_Four $h; exact (‹V12M.Ctx.Shifts _ _ _›).hF)
  | exact absurd $h (by rw [(‹V12M.Ctx.ReadsNames _ _ _ _›).noUp]; decide)
  | exact absurd $h (by rw [(‹V12M.Ctx.ReadsNamesD _ _ _ _›).noUp]; decide)
  | exact (@ModalSys.UpOff.absurd _ ‹ModalSys.UpOff› $h).elim)

/-- With `⇑` in force T and 4 are off (`ModalSys.optStage`, after step 4-0). -/
macro "tf_off" : tactic =>
  `(tactic| exact fun hU => ⟨ModalSys.noT_of_upOn hU, ModalSys.noFour_of_upOn hU⟩)

set_option hygiene false in
/-- A renaming's homes rename to themselves by default: no home at the source, the identity's
    homes over an included source (`Subst.renHomes_of_id`, the inclusion from the context), or
    `⇑` off by scope.  Names later lemmas at the use site. -/
macro "renhomes_triv" : tactic => `(tactic| first
  | (intro _; exact trivial)
  | exact V12M.Subst.renHomes_of_id (V12M.Ctx.Le.refl _) fun _ => HEq.rfl
  | (apply V12M.Subst.renHomes_of_id <;> first | assumption | exact fun _ => HEq.rfl)
  | (intro hU; up_scope hU))

/-- **`⇑` is off**: by scope (`up_scope`), or, until step 4-0 (docs §12.68), by
    `ModalSys.upOn_false`.  Its remaining uses are the `⇑` entries of `docs/v12-cleanup.md`. -/
macro "up_off" h:term : tactic => `(tactic| first
  | up_scope $h
  | exact absurd $h (by rw [ModalSys.upOn_false]; decide))

/-- A clause gated by `⇑` with nothing to check while it is off (`up_off`). -/
macro "up_triv" : tactic => `(tactic| (intro hU; up_off hU))

set_option hygiene false in
/-- `Proof.subst`'s `⇑` conditions (`Subst.UpOK`) by default: in hand (a recursive call at the
    same source and substitution), no home at the source (`Subst.upOK_of_home_none`), or `⇑` off
    by scope.  Names later lemmas at the use site. -/
macro "upok_triv" : tactic => `(tactic| first
  | assumption
  | exact V12M.Subst.upOK_of_home_none (by first
      | rfl | assumption | exact V12M.Ctx.Flat.home | exact V12M.BArrow.ctxOfW_home _ _
      | exact V12M.BArrow.ctxOfE_home _)
  | (intro hU; up_scope hU))

/-- `⇑` is off here (`up_off`'s scope assumptions), as an equation. -/
macro "up_false" : tactic => `(tactic| exact Bool.eq_false_iff.mpr fun h => by up_off h)

/-- `⇑` is off here **by scope** (`up_scope`: no `Opt`, no B, or T or 4 on), as an equation. -/
macro "up_false_scope" : tactic => `(tactic| first
  | assumption
  | (apply Bool.eq_false_iff.mpr; intro h; up_scope h))

theorem ModalSys.keepOpt_flags [ModalSys] (hk : ModalSys.keepOpt = true) :
    ModalSys.keepOnly = true ∧ ModalSys.Opt = true := by
  simpa [ModalSys.keepOpt] using hk

theorem ModalSys.keepOpt_false_of_noOpt [ModalSys] (hO : ModalSys.Opt = false) :
    ModalSys.keepOpt = false := by
  simp [ModalSys.keepOpt, hO]

theorem ModalSys.keepOpt_false_of_keepOnly [ModalSys] (hk : ModalSys.keepOnly = false) :
    ModalSys.keepOpt = false := by
  simp [ModalSys.keepOpt, hk]

theorem ModalSys.keepOpt_false_of_noT [ModalSys] (hT : ModalSys.T = false) :
    ModalSys.keepOpt = false := by
  simp [ModalSys.keepOpt, ModalSys.keepOnly, hT]

theorem ModalSys.keepOpt_false_of_noFour [ModalSys] (hF : ModalSys.Four = false) :
    ModalSys.keepOpt = false := by
  simp [ModalSys.keepOpt, ModalSys.keepOnly, hF]


/-- Possible objects carry a **shape** (their semantic annotation, docs §10.27) under T or strong B,
    **with `Opt` off**:
    T's `extract` and strong B's round trips both read a possibility back at its origin, so both
    need to know where the possibilities inside an object come from (§11.15, phase L3). -/
def ModalSys.shaped [ModalSys] : Bool := (ModalSys.T || ModalSys.BStrong) && !ModalSys.Opt

theorem ModalSys.shaped_of_T [ModalSys] (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = false := by opt_off) : ModalSys.shaped = true := by
  simp [ModalSys.shaped, hT, hO]

theorem ModalSys.shaped_of_BStrong [ModalSys] (hB : ModalSys.BStrong = true) :
    ModalSys.shaped = true := by
  simp [ModalSys.shaped, hB, ModalSys.noOpt_of_BStrong hB]

/-- Shapes are off with `Opt` on: `≡` compares what shapes kept apart (docs §12.12, review §2). -/
theorem ModalSys.noOpt_of_shaped [ModalSys] (hS : ModalSys.shaped = true) :
    ModalSys.Opt = false := by
  cases hO : ModalSys.Opt
  · rfl
  · simp [ModalSys.shaped, hO] at hS

theorem ModalSys.shaped_false_of_opt [ModalSys] (hO : ModalSys.Opt = true) :
    ModalSys.shaped = false := by
  simp [ModalSys.shaped, hO]

/-- **Scope: `keepOpt` off** — not T and 4 together with `Opt` (docs §12.53).  Asked of the
    constructions whose invariants exclude the identity readings of kept objects in `◇` views
    (the staged canonical model's `Ctx.NoTopAt`) until 4c-ii extends them.  Every system with
    `Opt`, T or 4 off has it. -/
class ModalSys.KeepOff [ModalSys] : Prop where
  keepOff : ModalSys.keepOpt = false

/-- With `keepOpt` off, T and 4 together leave `Opt` off. -/
theorem ModalSys.KeepOff.noOpt_of_TFour [ModalSys] [ModalSys.KeepOff] (hT : ModalSys.T = true)
    (hF : ModalSys.Four = true) : ModalSys.Opt = false := by
  have h := ModalSys.KeepOff.keepOff (self := ‹_›)
  simpa [ModalSys.keepOpt, ModalSys.keepOnly, hT, hF] using h

/-- With `keepOpt` off, `keepOnly` leaves `Opt` off. -/
theorem ModalSys.KeepOff.noOpt_of_keepOnly [ModalSys] [ModalSys.KeepOff]
    (hk : ModalSys.keepOnly = true) : ModalSys.Opt = false :=
  ModalSys.KeepOff.noOpt_of_TFour (ModalSys.keepOnly_flags hk).1 (ModalSys.keepOnly_flags hk).2

instance ModalSys.KeepOff.ofNoOpt [ModalSys] [ModalSys.NoOpt] : ModalSys.KeepOff :=
  ⟨ModalSys.keepOpt_false_of_noOpt ModalSys.NoOpt.noOpt⟩

instance ModalSys.KeepOff.ofNoT [ModalSys] [ModalSys.NoT] : ModalSys.KeepOff :=
  ⟨ModalSys.keepOpt_false_of_noT ModalSys.NoT.noT⟩

instance ModalSys.KeepOff.ofNoFourO [ModalSys] [ModalSys.NoFourO] : ModalSys.KeepOff :=
  ⟨ModalSys.keepOpt_false_of_noFour ModalSys.NoFourO.noFour⟩

/-- **Scope: no arrow witnesses** — a `□` view declares none: `Opt` off, or T and 4 with it
    (`keepOpt`: views expose only keep, and identity witnesses come from `ref`; docs §12.56).
    The growing tree's network translates views into flat languages, which have no witnesses
    (§12.55), so it asks this. -/
class ModalSys.NoArrowWit [ModalSys] : Prop where
  noArrowWit : ModalSys.Opt = true → ModalSys.keepOpt = true

instance ModalSys.NoArrowWit.ofNoOpt [ModalSys] [ModalSys.NoOpt] : ModalSys.NoArrowWit :=
  ⟨fun h => absurd h (by rw [ModalSys.NoOpt.noOpt]; decide)⟩

/-- Without arrow witnesses `⇑` is off: with `Opt` on, T is on (`keepOpt`), and `⇑` asks T off. -/
theorem ModalSys.NoArrowWit.upOn_absurd [ModalSys] [ModalSys.NoArrowWit]
    (hU : ModalSys.upOn = true) : False :=
  ModalSys.upOn_absurd_T hU (ModalSys.keepOnly_flags (ModalSys.keepOpt_flags
    (ModalSys.NoArrowWit.noArrowWit (ModalSys.Opt_of_upOn hU))).1).1

/-- **`⇑` is off: a scope assumption** for lemmas stated only for the `⇑`-free language, whose
    `⇑` case would need the substitution's home levels present and free of values (the sizes,
    weights and occurrences of a substitution: `WFF.size_subst`, `WFF.weight_subst`,
    `WFF.occ_subst`; docs §12.78).  Instances from the scope classes (B off, `Opt` off, no arrow
    witnesses); the fallback through `ModalSys.upOn_false` goes when the gate opens. -/
class ModalSys.UpOff [ModalSys] : Prop where
  upOff : ModalSys.upOn = false

instance ModalSys.UpOff.ofNoBO [ModalSys] [ModalSys.NoBO] : ModalSys.UpOff :=
  ⟨Bool.eq_false_iff.mpr (ModalSys.upOn_ne_of_noB ModalSys.NoBO.noB)⟩

instance ModalSys.UpOff.ofNoOpt [ModalSys] [ModalSys.NoOpt] : ModalSys.UpOff :=
  ⟨ModalSys.upOn_eq_false_of_noOpt ModalSys.NoOpt.noOpt⟩

instance ModalSys.UpOff.ofNoArrowWit [ModalSys] [ModalSys.NoArrowWit] : ModalSys.UpOff :=
  ⟨Bool.eq_false_iff.mpr ModalSys.NoArrowWit.upOn_absurd⟩

/-- Until step 4-0 opens the gate (docs §12.78): `⇑` is off everywhere. -/
instance (priority := 10) ModalSys.UpOff.fallback [ModalSys] : ModalSys.UpOff :=
  ⟨ModalSys.upOn_false⟩

theorem ModalSys.UpOff.absurd [ModalSys] [ModalSys.UpOff] (hU : ModalSys.upOn = true) : False := by
  rw [ModalSys.UpOff.upOff] at hU; cases hU

/-- The scope from a flag in hand (for `haveI`): 4 on. -/
theorem ModalSys.UpOff.ofFour [ModalSys] (hF : ModalSys.Four = true) : ModalSys.UpOff :=
  ⟨Bool.eq_false_iff.mpr fun hU => ModalSys.upOn_absurd_Four hU hF⟩

/-- The scope from a flag in hand (for `haveI`): T on. -/
theorem ModalSys.UpOff.ofT [ModalSys] (hT : ModalSys.T = true) : ModalSys.UpOff :=
  ⟨Bool.eq_false_iff.mpr fun hU => ModalSys.upOn_absurd_T hU hT⟩

/-- `keepOpt` is off: `Opt` off (`opt_off`), T off, 4 off, or `keepOnly` off in context.  The
    default for constructions without T and 4 together, or without `Opt`. -/
macro "keepopt_off" : tactic => `(tactic| first
  | assumption
  | exact ModalSys.keepOpt_false_of_keepOnly ‹_›
  | exact ModalSys.keepOpt_false_of_noT ‹_›
  | exact ModalSys.keepOpt_false_of_noFour ‹_›
  | exact ModalSys.keepOpt_false_of_noT ModalSys.NoT.noT
  | exact ModalSys.keepOpt_false_of_noFour ModalSys.NoFourO.noFour
  | exact ModalSys.KeepOff.keepOff
  | exact ModalSys.keepOpt_false_of_noOpt (by opt_off)
  | exact ModalSys.keepOpt_false_of_noOpt (ModalSys.noOpt_of_shaped ‹_›))

theorem ModalSys.NoB.T_of_shaped [ModalSys] [ModalSys.NoB] (h : ModalSys.shaped = true) :
    ModalSys.T = true := by
  have h' : ModalSys.T = true ∧ ModalSys.Opt = false := by
    simpa [ModalSys.shaped, ModalSys.NoB.noBStrong] using h
  exact h'.1

/-! ## Types and steps -/

inductive VarType where
  | Var
  | VTypeOne
  | VTypeProd (A B : VarType)
  | VTypeBox (A : VarType)
  | VTypeDia (A : VarType)
deriving DecidableEq

/-- What made an entry of `⇑`'s view (docs §12.65): B's back values and back witnesses (`back`),
    5's side witnesses without 4 (`side`), strong 4's preimages (`lift`).  All three exist from the
    start, so the later axioms add no step. -/
inductive UpKind where
  | back
  | side
  | lift
deriving DecidableEq

inductive Step where
  | fst
  | snd
  | box
  | dia
  /-- Under T: a necessary object read at the current world. -/
  | here
  /-- Under 4: a necessary object kept, restricted, one level further in. -/
  | keep
  /-- Under T with `Opt`: a possible object's content **at the identity arrow**, declared when the
      witness is opened there.  Not a level step (it sits at its parent's depth, so `collapse`,
      `shift` and `levels` pass it like a projection), but not structural either: it is partial,
      so `Ctx.ref` reads it from the declarations (`Step.isStruct`).  The collapse sends `y.dia`
      to `y.at` (docs §12.24–12.25). -/
  | at
  /-- `⇑`'s entries (docs §12.65): `n.up k i` is the entry of kind `k` made from `n` by the up
      view `i` levels out (de Bruijn: an up view shifts its home's indices by one, and its own
      entries have index 0).  A level step going **up**: neither a projection nor structural, so
      `Ctx.ref` reads it from the declarations.  `collapse` and `shift` do not treat it yet: they
      never meet it before KTB or B with 4 (§12.65 item 5). -/
  | up (k : UpKind) (i : ℕ)
deriving DecidableEq

/-- Projection steps stay at the current level; the others are level steps. -/
def Step.isProj : Step → Bool
  | .fst => true
  | .snd => true
  | .here => true
  | .at => true
  | _ => false

/-- **Structural** steps are read off the parent's value (`Ctx.ref`, environments): the
    projections proper.  `at` is not a level step but is declared, not structural. -/
def Step.isStruct : Step → Bool
  | .fst => true
  | .snd => true
  | .here => true
  | _ => false

theorem Step.isProj_of_isStruct {s : Step} (h : s.isStruct = true) : s.isProj = true := by
  cases s <;> first | rfl | cases h

theorem Step.isStruct_of_isProj {s : Step} (h : s.isProj = true) (ha : s ≠ .at) :
    s.isStruct = true := by
  cases s <;> first | rfl | exact absurd rfl ha | cases h

theorem Step.not_isStruct_of_not_isProj {s : Step} (h : ¬ s.isProj = true) :
    ¬ s.isStruct = true := fun h' => h (Step.isProj_of_isStruct h')

/-- The number of level steps of a path. -/
def Step.levels : List Step → ℕ
  | [] => 0
  | s :: p => (if s.isProj then 0 else 1) + Step.levels p

theorem Step.levels_append : ∀ (p q : List Step),
    Step.levels (p ++ q) = Step.levels p + Step.levels q
  | [], q => by simp [Step.levels]
  | s :: p, q => by
      change (if s.isProj then 0 else 1) + Step.levels (p ++ q) =
        ((if s.isProj then 0 else 1) + Step.levels p) + Step.levels q
      rw [Step.levels_append p q]
      omega

/-- ⭐**An up-free path**: no `⇑` step.  Types and annotations walk only these, so coherence of a
    substitution is asked along these only (docs §12.67, as `WitPath` in §12.57). -/
def Step.UpFree (p : List Step) : Prop := ∀ k i, Step.up k i ∉ p

theorem Step.UpFree.nil : Step.UpFree [] := fun _ _ h => nomatch h

theorem Step.UpFree.cons {s : Step} {p : List Step} (hs : ∀ k i, s ≠ .up k i)
    (hp : Step.UpFree p) : Step.UpFree (s :: p) := fun k i h => by
  rcases List.mem_cons.mp h with h | h
  · exact hs k i h.symm
  · exact hp k i h

theorem Step.UpFree.tail {s : Step} {p : List Step} (h : Step.UpFree (s :: p)) :
    Step.UpFree p := fun k i hm => h k i (List.mem_cons_of_mem _ hm)

theorem Step.UpFree.head {s : Step} {p : List Step} (h : Step.UpFree (s :: p)) :
    ∀ k i, s ≠ .up k i := fun k i e => h k i (e ▸ List.mem_cons_self)

theorem Step.UpFree.append {p q : List Step} (hp : Step.UpFree p) (hq : Step.UpFree q) :
    Step.UpFree (p ++ q) := fun k i h => by
  rcases List.mem_append.mp h with h | h
  · exact hp k i h
  · exact hq k i h

theorem Step.UpFree.of_append_left {p q : List Step} (h : Step.UpFree (p ++ q)) :
    Step.UpFree p := fun k i hm => h k i (List.mem_append_left _ hm)

theorem Step.UpFree.of_append_right {p q : List Step} (h : Step.UpFree (p ++ q)) :
    Step.UpFree q := fun k i hm => h k i (List.mem_append_right _ hm)

theorem Step.ne_up_of_isStruct {s : Step} (hs : s.isStruct = true) : ∀ k i, s ≠ .up k i :=
  fun _ _ e => by subst e; cases hs

/-- Up-freeness of a path: an assumption, the empty path, or a concrete list of steps. -/
syntax "up_free" : tactic
macro_rules | `(tactic| up_free) => `(tactic| first
  | assumption
  | exact Step.UpFree.nil
  | (intro _ _ h; simp at h; done)
  | exact Step.UpFree.cons (fun _ _ e => nomatch e) (by up_free)
  | exact Step.UpFree.cons (Step.ne_up_of_isStruct (by assumption)) (by up_free)
  | exact Step.UpFree.append (by assumption) (by assumption)
  | exact Step.UpFree.tail (by assumption))

/-! ## Addresses -/

inductive Root where
  | free (n : ℕ)
  | bnd (n : ℕ)
deriving DecidableEq

/-- A variable symbol: a root and steps, the innermost step LAST. -/
inductive VarSymb where
  | root (r : Root)
  | step (v : VarSymb) (s : Step)
deriving DecidableEq

/-- What a `dia` becomes when collapsed with no level step after it.  With `Opt` on it is its
    content read at the identity arrow (`at`).  With `Opt` off nothing reads a witness at the
    current world, and the junk `here` keeps every construction built before `Opt` as it was. -/
def Step.diaZero [ModalSys] : Step := if ModalSys.Opt then .at else .here

namespace VarSymb

def rt : VarSymb → Root
  | root r => r
  | step v _ => v.rt

/-- The steps, root-first. -/
def path : VarSymb → List Step
  | root _ => []
  | step v s => v.path ++ [s]

def ext : VarSymb → List Step → VarSymb
  | v, [] => v
  | v, s :: p => ext (.step v s) p

def reroot (r' : Root) : VarSymb → VarSymb
  | root _ => root r'
  | step v s => step (v.reroot r') s

/-- The last step is structural (read off the parent). -/
def lastProj : VarSymb → Bool
  | root _ => false
  | step _ s => s.isStruct

/-- Collapse the level step with exactly `k` level steps after it: a `box` becomes `here`, and a
    `keep` disappears (a kept object read at the world it was kept from is the object).  (On a
    `dia` this is `Step.diaZero`: with `Opt` on the content at the identity arrow, junk
    otherwise.) -/
def collapse [ModalSys] : ℕ → VarSymb → VarSymb
  | _, root r => root r
  | k, step v s =>
      if s.isProj then step (collapse k v) s
      else match k with
        | 0 => if s = .keep then v else if s = .dia then step v Step.diaZero else step v .here
        | k + 1 => step (collapse k v) s

/-- Insert a level below the level step with exactly `k` level steps after it: that step is then
    reached through a `keep`. -/
def shift : ℕ → VarSymb → VarSymb
  | _, root r => root r
  | k, step v s =>
      if s.isProj then step (shift k v) s
      else match k with
        | 0 => step (step v .keep) s
        | k + 1 => step (shift k v) s

theorem ext_rt : ∀ (v : VarSymb) (p : List Step), (v.ext p).rt = v.rt
  | _, [] => rfl
  | v, s :: p => ext_rt (.step v s) p

theorem ext_path : ∀ (v : VarSymb) (p : List Step), (v.ext p).path = v.path ++ p
  | v, [] => by simp [ext]
  | v, s :: p => by
      change (ext (.step v s) p).path = _
      rw [ext_path]
      simp [path]

theorem reroot_ext (r' : Root) :
    ∀ (v : VarSymb) (p : List Step), (v.ext p).reroot r' = (v.reroot r').ext p
  | _, [] => rfl
  | v, s :: p => reroot_ext r' (.step v s) p

theorem collapse_rt [ModalSys] : ∀ (k : ℕ) (v : VarSymb), (v.collapse k).rt = v.rt
  | _, root _ => rfl
  | k, step v s => by
      by_cases hs : s.isProj = true
      · simp only [collapse, if_pos hs, rt]
        exact collapse_rt k v
      · cases k with
        | zero =>
            simp only [collapse, if_neg hs]
            split_ifs <;> rfl
        | succ k =>
            simp only [collapse, if_neg hs, rt]
            exact collapse_rt k v

theorem shift_rt : ∀ (k : ℕ) (v : VarSymb), (v.shift k).rt = v.rt
  | _, root _ => rfl
  | k, step v s => by
      by_cases hs : s.isProj = true
      · simp only [shift, if_pos hs, rt]
        exact shift_rt k v
      · cases k with
        | zero =>
            simp only [shift, if_neg hs]
            rfl
        | succ k =>
            simp only [shift, if_neg hs, rt]
            exact shift_rt k v

/-- Shift the addresses under the slot `bnd d` to the slot `bnd d'`. -/
def shiftSlot (ι : VarSymb → VarSymb) (d d' : ℕ) : VarSymb → VarSymb :=
  fun i => if i.rt = .bnd d then i.reroot (.bnd d') else ι i

end VarSymb

/-! ## Reading addresses off a declaration function -/

/-- A step on types with every projection available (`here` whatever T says): what a bare
    declaration function supports, flag-free.  `VarType.step` agrees with it where it is defined
    (`VarType.pstep_of_step`). -/
def VarType.pstep : VarType → Step → Option VarType
  | .VTypeProd A _, .fst => some A
  | .VTypeProd _ B, .snd => some B
  | .VTypeBox A, .box => some A
  | .VTypeBox A, .here => some A
  | .VTypeDia A, .dia => some A
  | _, _ => none

/-- The type an address reaches through a declaration function, flag-free: `Ctx.ref` with every
    projection available.  It states the coherence of identity contents (`Ctx.at_coh`) without
    making `Ctx` depend on the flags. -/
def VarSymb.refAll (f : VarSymb → Option VarType) : VarSymb → Option VarType
  | .root r => f (.root r)
  | .step v s => if s.isStruct then (refAll f v).bind (·.pstep s) else f (.step v s)

/-- The last step is `at`: an identity content. -/
def VarSymb.lastAt : VarSymb → Bool
  | .step _ .at => true
  | _ => false

/-- What an address refers to depends only on the declarations at its root. -/
theorem VarSymb.refAll_congr_rt {f g : VarSymb → Option VarType} :
    ∀ (y : VarSymb), (∀ v, v.rt = y.rt → f v = g v) → y.refAll f = y.refAll g
  | .root _, h => h _ rfl
  | .step v s, h => by
      simp only [VarSymb.refAll]
      rw [VarSymb.refAll_congr_rt v h, h _ rfl]

/-- Declaring more keeps what an address reaches. -/
theorem VarSymb.refAll_mono {f g : VarSymb → Option VarType}
    (h : ∀ v T, f v = some T → g v = some T) :
    ∀ (y : VarSymb) {R : VarType}, y.refAll f = some R → y.refAll g = some R
  | .root _, _, hy => h _ _ hy
  | .step v s, R, hy => by
      by_cases hs : s.isStruct = true
      · simp only [VarSymb.refAll, if_pos hs] at hy ⊢
        cases hv : v.refAll f with
        | none => rw [hv] at hy; cases hy
        | some U => rw [hv] at hy; rw [VarSymb.refAll_mono h v hv]; exact hy
      · simp only [VarSymb.refAll, if_neg hs] at hy ⊢
        exact h _ _ hy

/-! ## Contexts: declarations and freshness -/

/-- An environment's respect for its opened witnesses where there is nothing to check
    (`Frame.Env.opened`); the rules are added where the contexts are (`QML_v12m_Env`,
    `ctxOf_wit`). -/
syntax "opened_triv" : tactic

/-- ⭐**A context**: the visible addresses with their types (`ty`), and — inside a view, with the
    box view of possible objects on (`ModalSys.Opt`, branch `wip/in-atom`, docs §12.16) — the
    **witnesses** (`wit`): `wit y = some X` says that the possible object `y : ◇X` of the context
    one level out can be asked about along the arrow just taken (`WFF.optx`).  Only `Ctx.boxIn`
    makes witnesses; every other operation copies them.  A context written as a function has none
    (the coercion below), so it is the old notion of context. -/
structure Ctx where
  /-- The visible addresses and their types. -/
  ty : VarSymb → Option VarType
  /-- The witnesses in view, with the types of their contents. -/
  wit : VarSymb → Option VarType := fun _ => none
  /-- A witness's content address is free or holds its content: what `Ctx.optIn` declares there
      agrees with what is there already (in `y`'s own `◇_y` view, `y.dia`). -/
  wit_dia : ∀ y X, wit y = some X → ty (.step y .dia) = none ∨ ty (.step y .dia) = some X := by
    intro _ _ h; cases h
  /-- ⭐An identity content is its possible object's content: a declared `y.at` has the type
      that `y : ◇X` gives it (`Ctx.optIn` at the identity kind, docs §12.27).  `Ctx.insert` keeps
      this by hiding the identity contents whose type a rebound root changes. -/
  at_coh : ∀ y T, ty (.step y .at) = some T → VarSymb.refAll ty y = some (.VTypeDia T) := by
    intro _ _ h; cases h
  /-- `⇑`: the context this view was entered from (docs §12.52, §12.65): `boxIn` and `diaIn` set
      it, every other operation copies it.  A context written as a function has none. -/
  home : Option Ctx := none
  /-- ⭐**Linked** (docs §12.70 19 (a), §12.75): this view's items are its home's objects read
      along the arrow in.  `boxIn` and `diaIn` set it, `upFrom` clears it (`⇑`'s view renames the
      home's addresses, so it claims nothing), every other operation copies it.  `false` claims
      nothing and is always safe; only U2′ and (Loop) read it.  Superseded by the layer redesign
      (items derived), `docs/v12-cleanup.md`. -/
  linked : Bool := false

instance : CoeFun Ctx (fun _ => VarSymb → Option VarType) := ⟨Ctx.ty⟩

/-- A context written as a function: no witnesses, and no identity contents. -/
instance : Coe (VarSymb → Option VarType) Ctx :=
  ⟨fun f => { ty := fun v => if v.lastAt then none else f v
              at_coh := fun _ _ h => by simp [VarSymb.lastAt] at h }⟩

namespace Ctx

/-- ⭐**Declare a root** `r : T`.  Every other address and every witness at `r` is hidden: the root
    is rebound, so nothing below it survives (docs §12.78 4).  Below a fresh root there is nothing
    to hide (`Ctx.insert_ne_of_fresh`, `Ctx.le_insert`).  The hiding is what keeps an insert at a
    root already in use harmless: no identity content changes its possible object (`Ctx.at_coh`),
    and no item of the new root has a declared extension (up-freshness, `Ctx.UpFresh`). -/
def insert (Γ : Ctx) (r : Root) (T : VarType) : Ctx where
  ty := fun v => if v = .root r then some T else if v.rt = r then none else Γ v
  home := Γ.home
  linked := Γ.linked
  wit := fun y => if y.rt = r then none else Γ.wit y
  wit_dia y X h := by
    split_ifs at h with hy
    have hd : (VarSymb.step y .dia).rt ≠ r := hy
    simp only [if_neg (show VarSymb.step y .dia ≠ .root r from fun he => by cases he),
      if_neg hd]
    exact Γ.wit_dia y X h
  at_coh y U h := by
    simp only [if_neg (show VarSymb.step y .at ≠ .root r from fun he => by cases he)] at h
    split_ifs at h with hb
    have hy : y.rt ≠ r := hb
    rw [VarSymb.refAll_congr_rt y (g := Γ.ty) fun v hv => by
      rw [if_neg (fun he => hy (by rw [← hv, he]; rfl)), if_neg (by rw [hv]; exact hy)]]
    exact Γ.at_coh y U h

theorem insert_apply (Γ : Ctx) (r : Root) (T : VarType) (v : VarSymb) :
    Γ.insert r T v = if v = .root r then some T else if v.rt = r then none else Γ v := rfl

theorem insert_wit (Γ : Ctx) (r : Root) (T : VarType) (y : VarSymb) :
    (Γ.insert r T).wit y = if y.rt = r then none else Γ.wit y := rfl

/-- Under another root, `insert` changes nothing. -/
theorem insert_ne_rt {Γ : Ctx} {r : Root} {T : VarType} {v : VarSymb} (h : v.rt ≠ r) :
    Γ.insert r T v = Γ v := by
  rw [insert_apply, if_neg (fun he => h (by subst he; rfl)), if_neg h]

/-- Under another root, `insert` keeps the witnesses. -/
theorem insert_wit_ne {Γ : Ctx} {r : Root} {T : VarType} {y : VarSymb} (h : y.rt ≠ r) :
    (Γ.insert r T).wit y = Γ.wit y := by
  rw [insert_wit, if_neg h]

/-- Below the root, `insert` hides every other address. -/
theorem insert_below {Γ : Ctx} {r : Root} {T : VarType} {v : VarSymb} (h : v ≠ .root r)
    (hv : v.rt = r) : Γ.insert r T v = none := by
  rw [insert_apply, if_neg h, if_pos hv]

/-- What `insert` declares off the root, `Γ` declared. -/
theorem insert_ne_some {Γ : Ctx} {r : Root} {T U : VarType} {v : VarSymb}
    (hv : Γ.insert r T v = some U) (h : v ≠ .root r) : Γ v = some U := by
  rw [insert_apply, if_neg h] at hv
  split_ifs at hv
  exact hv

/-- A witness after `insert` was a witness before, under another root. -/
theorem insert_wit_some {Γ : Ctx} {r : Root} {T X : VarType} {y : VarSymb}
    (h : (Γ.insert r T).wit y = some X) : Γ.wit y = some X := by
  rw [insert_wit] at h
  split_ifs at h
  exact h

theorem insert_wit_rt {Γ : Ctx} {r : Root} {T X : VarType} {y : VarSymb}
    (h : (Γ.insert r T).wit y = some X) : y.rt ≠ r := by
  rw [insert_wit] at h
  split_ifs at h with hb
  exact hb

/-- What `insert` declares off the root lies under another root. -/
theorem insert_rt_ne {Γ : Ctx} {r : Root} {T U : VarType} {v : VarSymb}
    (hv : Γ.insert r T v = some U) (h : v ≠ .root r) : v.rt ≠ r := by
  rw [insert_apply, if_neg h] at hv
  split_ifs at hv with hb
  exact hb

/-- What `Γ` declares under another root, `insert` declares. -/
theorem insert_some {Γ : Ctx} {r : Root} {T U : VarType} {v : VarSymb} (h : v.rt ≠ r)
    (hv : Γ v = some U) : Γ.insert r T v = some U := by
  rw [insert_ne_rt h]
  exact hv

/-- A home and its ancestors included in another chain, level by level: declarations,
    witnesses, and where a level has a home its push flag (`⇑`, docs §12.65, §12.77). -/
def HomeIncl : Ctx → Option Ctx → Prop
  | _, none => False
  | ⟨ty, wit, _, _, home, lk⟩, some H' =>
      (∀ v T, ty v = some T → H' v = some T) ∧ (∀ y X, wit y = some X → H'.wit y = some X) ∧
        match home with
        | none => True
        | some H₂ => (lk = true → H'.linked = true) ∧ HomeIncl H₂ H'.home

/-- ⭐**The homes, included level by level** (`⇑`, docs §12.65): where `Γ` was entered from a
    home, `Γ'` was entered from one too, flagged if `Γ` is (docs §12.77: the loop rule reads the
    flag, so weakening must keep it), and the first home's declarations and witnesses are the
    second's, and so on up the chain.  Nothing is asked of a context with no home.  It reads only
    the `home` and `linked` fields, so it passes through every operation that copies them. -/
def HomeRel (Γ Γ' : Ctx) : Prop :=
  match Γ.home with
  | none => True
  | some H => (Γ.linked = true → Γ'.linked = true) ∧ HomeIncl H Γ'.home

theorem HomeIncl.refl : ∀ H : Ctx, HomeIncl H (some H)
  | ⟨_, _, _, _, none, _⟩ => ⟨fun _ _ h => h, fun _ _ h => h, trivial⟩
  | ⟨_, _, _, _, some H₂, _⟩ => ⟨fun _ _ h => h, fun _ _ h => h, id, HomeIncl.refl H₂⟩

theorem HomeRel.refl (Γ : Ctx) : HomeRel Γ Γ := by
  unfold HomeRel
  cases h : Γ.home with
  | none => trivial
  | some H => exact ⟨id, HomeIncl.refl H⟩

theorem HomeIncl.none_false (H : Ctx) : ¬ HomeIncl H none := by
  obtain ⟨_, _, _, _, _⟩ := H
  exact id

/-- The homes' inclusion alone, without the flag. -/
theorem HomeRel.incl {Γ Γ' : Ctx} (h : HomeRel Γ Γ') :
    match Γ.home with
    | none => True
    | some H => HomeIncl H Γ'.home := by
  rcases Γ with ⟨_, _, _, _, _ | H, _⟩
  · trivial
  · exact h.2

/-- Unfolding the inclusion of a home in another: its declarations, its witnesses, and its own home
    in the other's (`Ctx.HomeRel`). -/
theorem HomeIncl.some_iff {H H' : Ctx} :
    HomeIncl H (some H') ↔ (∀ v T, H v = some T → H' v = some T) ∧
      (∀ y X, H.wit y = some X → H'.wit y = some X) ∧ HomeRel H H' := by
  obtain ⟨_, _, _, _, home⟩ := H
  cases home <;> exact Iff.rfl

/-- An option with no value is `none` (as Mathlib's `Option.eq_none_iff_forall_ne_some`, without
    choice). -/
theorem _root_.V12M.option_eq_none_of_ne_some {α : Type*} {o : Option α}
    (h : ∀ a, o ≠ some a) : o = none := by
  cases o with
  | none => rfl
  | some a => exact absurd rfl (h a)

/-- `max` is monotone (Mathlib's `max_le_max` uses choice through its lattice instance). -/
theorem _root_.V12M.nat_max_le_max {a b c d : ℕ} (h₁ : a ≤ b) (h₂ : c ≤ d) :
    max a c ≤ max b d := by
  omega

theorem sizeOf_home {H H₀ : Ctx} (h : H.home = some H₀) : sizeOf H₀ < sizeOf H := by
  obtain ⟨_, _, _, _, home⟩ := H
  cases h
  simp only [Ctx.mk.sizeOf_spec, Option.some.sizeOf_spec]
  omega

theorem HomeIncl.trans {H H₁ : Ctx} {o : Option Ctx} (h₁ : HomeIncl H (some H₁))
    (h₂ : HomeIncl H₁ o) : HomeIncl H o := by
  cases o with
  | none => exact (HomeIncl.none_false H₁ h₂).elim
  | some H₂ =>
      obtain ⟨a₁, b₁, c₁⟩ := HomeIncl.some_iff.mp h₁
      obtain ⟨a₂, b₂, c₂⟩ := HomeIncl.some_iff.mp h₂
      refine HomeIncl.some_iff.mpr ⟨fun v T h => a₂ v T (a₁ v T h),
        fun y X h => b₂ y X (b₁ y X h), ?_⟩
      unfold HomeRel at c₁ c₂ ⊢
      cases hH : H.home with
      | none => trivial
      | some H₀ =>
          have := sizeOf_home hH
          simp only [hH] at c₁
          cases hH₁ : H₁.home with
          | none => simp only [hH₁] at c₁; exact (HomeIncl.none_false H₀ c₁.2).elim
          | some _ =>
              simp only [hH₁] at c₁ c₂
              exact ⟨fun h => c₂.1 (c₁.1 h), HomeIncl.trans c₁.2 c₂.2⟩
termination_by sizeOf H

theorem HomeRel.trans {Γ Γ' Γ'' : Ctx} (h₁ : HomeRel Γ Γ') (h₂ : HomeRel Γ' Γ'') :
    HomeRel Γ Γ'' := by
  unfold HomeRel at *
  cases hΓ : Γ.home with
  | none => trivial
  | some H =>
      simp only [hΓ] at h₁
      cases hΓ' : Γ'.home with
      | none => simp only [hΓ'] at h₁; exact (HomeIncl.none_false H h₁.2).elim
      | some H' =>
          simp only [hΓ'] at h₁ h₂
          exact ⟨fun h => h₂.1 (h₁.1 h), HomeIncl.trans h₁.2 h₂.2⟩

section

variable [ModalSys]

/-- ⭐`Γ'` shows everything `Γ` shows: its addresses at their types, and its witnesses; with `⇑`
    in force also its homes (`Ctx.HomeRel`, docs §12.65). -/
structure Le (Γ Γ' : Ctx) : Prop where
  ty : ∀ v T, Γ v = some T → Γ' v = some T
  wit : ∀ y X, Γ.wit y = some X → Γ'.wit y = some X
  home : ModalSys.upOn = true → HomeRel Γ Γ'

instance {Γ Γ' : Ctx} : CoeFun (Γ.Le Γ') (fun _ => ∀ v T, Γ v = some T → Γ' v = some T) :=
  ⟨Le.ty⟩

theorem Le.refl (Γ : Ctx) : Γ.Le Γ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ => HomeRel.refl Γ⟩

theorem Le.trans {Γ Γ' Γ'' : Ctx} (h₁ : Γ.Le Γ') (h₂ : Γ'.Le Γ'') : Γ.Le Γ'' :=
  ⟨fun v T h => h₂ v T (h₁ v T h), fun y X h => h₂.wit y X (h₁.wit y X h),
    fun hU => (h₁.home hU).trans (h₂.home hU)⟩

theorem Le.insert {Γ Γ' : Ctx} (h : Γ.Le Γ') (r : Root) (T : VarType) :
    (Γ.insert r T).Le (Γ'.insert r T) := by
  refine ⟨fun v U hv => ?_, fun y X hy => ?_, h.home⟩
  · simp only [Ctx.insert] at hv ⊢
    split_ifs at hv ⊢ <;> first | exact hv | exact h v U hv
  · simp only [Ctx.insert] at hy ⊢
    split_ifs at hy ⊢
    exact h.wit y X hy

end

/-- No slot at or above `d` is visible, as an address or as a witness: the slot fields of
    `Ctx.SlotsAt` (`QML_v12m_SlotsFresh`), which adds `⇑`'s invariants. -/
structure SlotsAt (Γ : Ctx) (d : ℕ) : Prop where
  ty : ∀ v n, v.rt = .bnd n → d ≤ n → Γ v = none
  wit : ∀ y n, y.rt = .bnd n → d ≤ n → Γ.wit y = none

instance {Γ : Ctx} {d : ℕ} :
    CoeFun (Γ.SlotsAt d) (fun _ => ∀ v n, v.rt = .bnd n → d ≤ n → Γ v = none) :=
  ⟨SlotsAt.ty⟩

theorem SlotsAt.root {Γ : Ctx} {d : ℕ} (h : Γ.SlotsAt d) : Γ (.root (.bnd d)) = none :=
  h _ d rfl le_rfl

theorem SlotsAt.insert {Γ : Ctx} {d : ℕ} (h : Γ.SlotsAt d) (T : VarType) :
    (Γ.insert (.bnd d) T).SlotsAt (d + 1) := by
  refine ⟨fun v n hv hn => ?_, fun y n hy hn => ?_⟩
  · simp only [Ctx.insert]
    split_ifs with hvr
    · subst hvr
      cases hv
      omega
    · rfl
    · exact h v n hv (by omega)
  · simp only [Ctx.insert]
    split_ifs
    · rfl
    · exact h.wit y n hy (by omega)

theorem SlotsAt.insertFree {Γ : Ctx} {d : ℕ} (h : Γ.SlotsAt d) (u : ℕ) (T : VarType) :
    (Γ.insert (.free u) T).SlotsAt d := by
  refine ⟨fun v n hv hn => ?_, fun y n hy hn => ?_⟩
  · simp only [Ctx.insert]
    split_ifs with hvr
    · subst hvr
      cases hv
    · rfl
    · exact h v n hv hn
  · simp only [Ctx.insert]
    split_ifs
    · rfl
    · exact h.wit y n hy hn

/-- Every address with root `r` is hidden. -/
structure RootFresh (Γ : Ctx) (r : Root) : Prop where
  ty : ∀ v, v.rt = r → Γ v = none
  /-- No witness is named at `r` either: a root declared in a view must not share its name with a
      possible object of the context one level out, whose content address would be its too. -/
  wit : ∀ y, y.rt = r → Γ.wit y = none

instance {Γ : Ctx} {r : Root} : CoeFun (Γ.RootFresh r) (fun _ => ∀ v, v.rt = r → Γ v = none) :=
  ⟨RootFresh.ty⟩

theorem RootFresh.root {Γ : Ctx} {r : Root} (h : Γ.RootFresh r) : Γ (.root r) = none := h _ rfl

theorem RootFresh.insert_ne {Γ : Ctx} {r r' : Root} (h : Γ.RootFresh r) (hne : r' ≠ r)
    (T : VarType) : (Γ.insert r' T).RootFresh r := by
  refine ⟨fun v hv => ?_, fun y hy => ?_⟩
  · simp only [Ctx.insert]
    split_ifs with hvr
    · subst hvr
      exact absurd hv hne
    · rfl
    · exact h v hv
  · simp only [Ctx.insert]
    split_ifs
    · rfl
    · exact h.wit y hy

theorem SlotsAt.rootFresh {Γ : Ctx} {d n : ℕ} (h : Γ.SlotsAt d) (hn : d ≤ n) :
    Γ.RootFresh (.bnd n) :=
  ⟨fun v hv => h v n hv hn, fun y hy => h.wit y n hy hn⟩

/-- The fresh root a slot condition gives (`le_insert`'s hypothesis). -/
theorem SlotsAt.rf {Γ : Ctx} {d : ℕ} (h : Γ.SlotsAt d) : Γ.RootFresh (.bnd d) :=
  h.rootFresh le_rfl

/-- A fresh root, as `le_insert` takes it (so that `h.rf` reads alike for both). -/
theorem RootFresh.rf {Γ : Ctx} {r : Root} (h : Γ.RootFresh r) : Γ.RootFresh r := h

/-- Below a fresh root, `insert` changes nothing off the root. -/
theorem insert_ne_of_fresh {Γ : Ctx} {r : Root} {T : VarType} {v : VarSymb} (h : v ≠ .root r)
    (hr : Γ.RootFresh r) : Γ.insert r T v = Γ v := by
  rw [insert_apply, if_neg h]
  split_ifs with hb
  · exact (hr v hb).symm
  · rfl

/-- Below a fresh root, `insert` keeps the witnesses. -/
theorem insert_wit_of_fresh {Γ : Ctx} {r : Root} {T : VarType} (hr : Γ.RootFresh r)
    (y : VarSymb) : (Γ.insert r T).wit y = Γ.wit y := by
  rw [insert_wit]
  split_ifs with hb
  · exact (hr.wit y hb).symm
  · rfl

/-- A fresh root stays fresh in a smaller context. -/
theorem RootFresh.of_le [ModalSys] {Γ Γ' : Ctx} {r : Root} (hle : Γ.Le Γ')
    (h : Γ'.RootFresh r) : Γ.RootFresh r := by
  refine ⟨fun v hv => ?_, fun y hy => ?_⟩
  · cases hΓ : Γ v with
    | none => rfl
    | some T =>
        have := hle v T hΓ
        rw [h v hv] at this
        cases this
  · cases hΓ : Γ.wit y with
    | none => rfl
    | some X =>
        have := hle.wit y X hΓ
        rw [h.wit y hy] at this
        cases this

/-- ⭐**Weakening by a fresh root.** -/
theorem le_insert [ModalSys] {Γ : Ctx} {r : Root} (hr : Γ.RootFresh r) (T : VarType) :
    Γ.Le (Γ.insert r T) := by
  refine ⟨fun v U hv => ?_, fun y X hy => ?_, fun _ => Ctx.HomeRel.refl _⟩
  · by_cases h : v = .root r
    · subst h
      rw [hr.root] at hv
      cases hv
    · rw [insert_ne_of_fresh h hr]
      exact hv
  · rw [insert_wit_of_fresh hr]
    exact hy

/-- The empty context. -/
def empty : Ctx := { ty := fun _ => none }

theorem RootFresh.empty (r : Root) : Ctx.empty.RootFresh r := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The empty context is below every context: closed formulas weaken anywhere. -/
theorem empty_le [ModalSys] (Γ : Ctx) : Ctx.empty.Le Γ :=
  ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ => trivial⟩

theorem insert_swap_le [ModalSys] {Γ : Ctx} {r r' : Root} (hne : r ≠ r') (T T' : VarType) :
    ((Γ.insert r T).insert r' T').Le ((Γ.insert r' T').insert r T) := by
  refine ⟨fun v U hv => ?_, fun y X hy => ?_, fun _ => Ctx.HomeRel.refl _⟩
  · simp only [Ctx.insert] at hv ⊢
    by_cases h₁ : v = .root r' <;> by_cases h₂ : v = .root r <;>
      by_cases h₃ : v.rt = r <;> by_cases h₄ : v.rt = r' <;> simp_all [VarSymb.rt]
  · simp only [Ctx.insert] at hy ⊢
    by_cases h₃ : y.rt = r <;> by_cases h₄ : y.rt = r' <;> simp_all

end Ctx

/-! ## Witness annotations -/

/-- ⭐A type with no `◇` in it.  `Ann` branches only at `.dia`, so at such a type the annotation is
    unique (`Ann.eq_of_diaFree`): a term of it carries no witness information, and equality needs no
    annotation index.  This is the content type `Here` is restricted to (§2d): a `Here` whose value
    is a possible object would combine two possibilities that nothing has joined. -/
def VarType.diaFree : VarType → Bool
  | .Var => true
  | .VTypeOne => true
  | .VTypeProd A B => A.diaFree && B.diaFree
  | .VTypeBox A => A.diaFree
  | .VTypeDia _ => false


/-- `◇`-freeness of a product, from its components. -/
theorem VarType.diaFree_prod {A B : VarType} (hA : A.diaFree = true) (hB : B.diaFree = true) :
    (VarType.VTypeProd A B).diaFree = true := by
  simp only [VarType.diaFree, Bool.and_eq_true]
  exact ⟨hA, hB⟩

/-- `◇`-freeness under `□`. -/
theorem VarType.diaFree_box {A : VarType} (hA : A.diaFree = true) :
    (VarType.VTypeBox A).diaFree = true := hA

inductive Ann : VarType → Type where
  | var : Ann .Var
  | one : Ann .VTypeOne
  | prod {A B : VarType} (a : Ann A) (b : Ann B) : Ann (.VTypeProd A B)
  | box {A : VarType} (a : Ann A) : Ann (.VTypeBox A)
  | dia {A : VarType} (i : VarSymb) (a : Ann A) : Ann (.VTypeDia A)
deriving DecidableEq


/-- ⭐At a `◇`-free type the annotation is unique, since `Ann` branches only at `.dia`. -/
theorem Ann.eq_of_diaFree : {T : VarType} → T.diaFree = true → ∀ a a' : Ann T, a = a'
  | .Var, _, .var, .var => rfl
  | .VTypeOne, _, .one, .one => rfl
  | .VTypeProd _ _, h, .prod a b, .prod a' b' => by
      simp only [VarType.diaFree, Bool.and_eq_true] at h
      rw [Ann.eq_of_diaFree h.1 a a', Ann.eq_of_diaFree h.2 b b']
  | .VTypeBox _, h, .box a, .box a' => by
      simp only [VarType.diaFree] at h
      rw [Ann.eq_of_diaFree h a a']
def Ann.mapIdx (f : VarSymb → VarSymb) : {T : VarType} → Ann T → Ann T
  | _, .var => .var
  | _, .one => .one
  | _, .prod a b => .prod (a.mapIdx f) (b.mapIdx f)
  | _, .box a => .box (a.mapIdx f)
  | _, .dia i a => .dia (f i) (a.mapIdx f)

/-- Collapse the indices of an annotation found `k` levels below the collapsed one. -/
def Ann.collapse [ModalSys] : ℕ → {T : VarType} → Ann T → Ann T
  | _, _, .var => .var
  | _, _, .one => .one
  | k, _, .prod a b => .prod (a.collapse k) (b.collapse k)
  | k, _, .box a => .box (a.collapse (k + 1))
  | k, _, .dia i a => .dia (i.collapse k) (a.collapse (k + 1))

/-- Shift the indices of an annotation found `k` levels below the shifted one. -/
def Ann.shift : ℕ → {T : VarType} → Ann T → Ann T
  | _, _, .var => .var
  | _, _, .one => .one
  | k, _, .prod a b => .prod (a.shift k) (b.shift k)
  | k, _, .box a => .box (a.shift (k + 1))
  | k, _, .dia i a => .dia (i.shift k) (a.shift (k + 1))

/-- The index at the `◇`-node a path reaches (junk otherwise).  Reading a necessary object at the
    current world (`here`) collapses the level it would have descended into; keeping it (`keep`)
    shifts its body one view further in. -/
def Ann.idxAt [ModalSys] : {T : VarType} → Ann T → List Step → VarSymb
  | _, .dia i _, [] => i
  | _, .prod a _, .fst :: p => a.idxAt p
  | _, .prod _ b, .snd :: p => b.idxAt p
  | _, .box a, .box :: p => a.idxAt p
  | _, .box a, .here :: p => (a.idxAt p).collapse (Step.levels p)
  | _, .dia _ a, .at :: p => (a.idxAt p).collapse (Step.levels p)
  | _, .box a, .keep :: p => (Ann.box (a.shift 0)).idxAt p
  | _, .dia i a, .keep :: p => (Ann.dia (.step i .keep) (a.shift 0)).idxAt p
  | _, .dia _ a, .dia :: p => a.idxAt p
  | _, _, _ => .root (.free 0)

/-! ## The system-dependent part: reaching addresses and modal views -/

variable [ModalSys]

/-- No possible object is kept: 4 is off. -/
abbrev ModalSys.NoDiaKeep : Prop := ModalSys.Four = false

/-- The types whose objects 4 keeps one view further in: necessary objects (`u.keep`, the
    restriction of `u`) and possible objects (`x.keep`, `x`'s extent pulled back along the
    arrow).  Under T + 4 a possible object's shape is kept too, which the labelling convention as a
    model law makes lawful (`Model.posShape_wf`, docs §3 4, "T + 4"). -/
def VarType.keepable : VarType → Bool
  | .VTypeBox _ => true
  | .VTypeDia _ => true
  | _ => false

omit [ModalSys] in
theorem VarType.keepable_dia {A : VarType} : (VarType.VTypeDia A).keepable = true := rfl

/-- The types strong 4 lifts by rule: `□`-types under `FourStrong`, `◇`-types under
    `FourStrongW`. -/
def VarType.liftableR : VarType → Bool
  | .VTypeBox _ => ModalSys.FourStrong
  | .VTypeDia _ => ModalSys.FourStrongW
  | _ => false

/-- The types with 4's lift in force: `VarType.liftableR`, and both kinds where the lift is
    derivable (`ModalSys.liftsProved`). -/
def VarType.liftable : VarType → Bool
  | .VTypeBox _ => ModalSys.fourL
  | .VTypeDia _ => ModalSys.fourLW
  | _ => false

theorem VarType.liftable_of_R {T : VarType} (h : T.liftableR = true) : T.liftable = true := by
  cases T <;> simp_all [VarType.liftableR, VarType.liftable, ModalSys.fourL, ModalSys.fourLW]

theorem VarType.liftableR_or {T : VarType} (h : T.liftable = true) :
    T.liftableR = true ∨ ModalSys.liftsProved = true := by
  cases T <;> simp_all [VarType.liftableR, VarType.liftable, ModalSys.fourL, ModalSys.fourLW]

theorem ModalSys.liftsProved_cases (h : ModalSys.liftsProved = true) :
    ModalSys.Five = true ∧ (ModalSys.T = true ∨
      (ModalSys.T = false ∧ ModalSys.shaped = false)) := by
  cases hT : ModalSys.T <;> cases hS : ModalSys.BStrong <;>
    cases hV : ModalSys.Five <;> simp_all [ModalSys.liftsProved, ModalSys.shaped]

theorem ModalSys.axNeed_flags (h : ModalSys.axNeed = true) :
    ModalSys.Five = true ∧ ModalSys.T = false ∧ ModalSys.shaped = false := by
  cases hT : ModalSys.T <;> cases hS : ModalSys.BStrong <;> cases hV : ModalSys.Five <;>
    simp_all [ModalSys.axNeed, ModalSys.liftsProved, ModalSys.shaped]

/-- The third way to a lift, `Proof.keep_lift_F`, is taken only when the nodes must hold the closed
    sentences. -/
theorem VarType.axNeed_of {T : VarType} (hl : T.liftable = true) (hR : T.liftableR = false)
    (hT : ModalSys.T = false) : ModalSys.axNeed = true := by
  have h := (VarType.liftableR_or hl).resolve_left (by simp [hR])
  cases T <;> simp_all [VarType.liftableR, VarType.liftable, ModalSys.axNeed]

theorem VarType.keepable_of_liftable {T : VarType} (h : T.liftable = true) :
    T.keepable = true := by
  cases T <;> first | rfl | (simp [VarType.liftable] at h)

theorem VarType.keepable_of_liftableR {T : VarType} (h : T.liftableR = true) :
    T.keepable = true :=
  VarType.keepable_of_liftable (VarType.liftable_of_R h)

theorem ModalSys.StagedSys.not_liftable [ModalSys.StagedSys] (hF : ModalSys.Four = true)
    {T : VarType} (h : T.liftableR = true) : False := by
  obtain ⟨h₁, h₂⟩ := ModalSys.StagedSys.noLift hF
  cases T <;> simp [VarType.liftableR, h₁, h₂] at h

def VarType.step : VarType → Step → Option VarType
  | .VTypeProd A _, .fst => some A
  | .VTypeProd _ B, .snd => some B
  | .VTypeBox A, .box => some A
  | .VTypeBox A, .here => if ModalSys.T then some A else none
  | .VTypeDia A, .dia => some A
  | _, _ => none

theorem VarType.step_here {A T : VarType} (h : (VarType.VTypeBox A).step .here = some T) :
    ModalSys.T = true ∧ A = T := by
  simp only [VarType.step] at h
  split_ifs at h with hT
  exact ⟨hT, Option.some.inj h⟩

/-- The contents of `u : □A` one view in: `u.box`, or under T and 4 `u.keep.here`. -/
def VarSymb.inner (u : VarSymb) : VarSymb :=
  if ModalSys.keepOnly then .step (.step u .keep) .here else .step u .box

theorem VarSymb.inner_keepOnly {u : VarSymb} (hk : ModalSys.keepOnly = true) :
    u.inner = .step (.step u .keep) .here :=
  if_pos hk

theorem VarSymb.inner_box {u : VarSymb} (hk : ModalSys.keepOnly = false) :
    u.inner = .step u .box :=
  if_neg (by simp [hk])

/-- ⭐**The content of `x : ◇X` in `◇_x`'s view**: `x.dia`, or under T and 4 with `Opt` the
    identity content of the kept object, `x.keep.at` (`ModalSys.keepOpt`, docs §12.53). -/
def VarSymb.content (x : VarSymb) : VarSymb :=
  if ModalSys.keepOpt then .step (.step x .keep) .at else .step x .dia

theorem VarSymb.content_keepOpt {x : VarSymb} (hk : ModalSys.keepOpt = true) :
    x.content = .step (.step x .keep) .at :=
  if_pos hk

theorem VarSymb.content_dia {x : VarSymb} (hk : ModalSys.keepOpt = false) :
    x.content = .step x .dia :=
  if_neg (by simp [hk])

namespace Ctx

/-- The type reachable at an address: projections from the parent, level steps must be visible. -/
def ref (Γ : Ctx) : VarSymb → Option VarType
  | .root r => Γ (.root r)
  | .step v s => if s.isStruct then (Γ.ref v).bind (·.step s) else Γ (.step v s)

/-- ⭐**The witnesses of the `□` view**, in one place (docs §12.65, (D3)): with `Opt` on (and not
    under T and 4), the reachable possible objects `y : ◇X`.  5 without 4 will add the side
    witnesses of `⇑`'s view here (§12.64), so `Ctx.boxIn_wit` is the only lemma reading it. -/
def boxWit (Γ : Ctx) (y : VarSymb) : Option VarType :=
  if ModalSys.Opt = true ∧ ModalSys.keepOnly = false then
    match Γ.ref y with
    | some (.VTypeDia X) => some X
    | _ => none
  else none

/-- Inside `□`: `v.box : A` exactly when `v : □A` is reachable, and under 4 also `v.keep : □A`
    and, for `v : ◇A`, `v.keep : ◇A`.  Under T and 4 only `v.keep`: `v.box` would be
    `v.keep.here`.  With `Opt` on, every reachable possible object `y : ◇X` is a **witness** of the
    view (docs §12.16): along the arrow just taken it may be present, with a content of type `X`.
    Under T and 4 none is: the view's handle on `y` is `y.keep`, whose identity content is `y`'s
    along the arrow (`ModalSys.keepOpt`, docs §12.53). -/
def boxIn (Γ : Ctx) : Ctx where
  ty v :=
    match v with
    | .step u .box =>
        if ModalSys.keepOnly then none
        else
          match Γ.ref u with
          | some (.VTypeBox A) => some A
          | _ => none
    | .step u .keep =>
        if ModalSys.Four then
          match Γ.ref u with
          | some (.VTypeBox A) => some (.VTypeBox A)
          | some (.VTypeDia A) => some (.VTypeDia A)
          | _ => none
        else none
    | _ => none
  home := some Γ
  linked := true
  wit := Γ.boxWit
  wit_dia _ _ _ := .inl rfl

/-- Inside `◇_x`: the `□` view, and `x`'s content `x.content : X` where `x : ◇X`: `x.dia`, or
    under T and 4 with `Opt` `x.keep.at` (`VarSymb.content`).  The witnesses are the `□` view's;
    `x`'s own content there is `x.dia`. -/
def diaIn (Γ : Ctx) (x : VarSymb) : Ctx where
  ty v :=
    match v with
    | .step u .dia =>
        if ModalSys.keepOpt = false ∧ u = x then
          match Γ.ref x with
          | some (.VTypeDia X) => some X
          | _ => none
        else none
    | .step u .at =>
        if ModalSys.keepOpt = true ∧ u = .step x .keep then
          match Γ.ref x with
          | some (.VTypeDia X) => some X
          | _ => none
        else none
    | v => Γ.boxIn v
  home := some Γ
  linked := true
  wit := Γ.boxIn.wit
  wit_dia y X h := by
    by_cases hyx : y = x
    · subst hyx
      right
      change (if ModalSys.Opt = true ∧ ModalSys.keepOnly = false then (match Γ.ref y with
        | some (.VTypeDia X) => some X
        | _ => none) else none) = some X at h
      split_ifs at h with hOk
      have hk : ModalSys.keepOpt = false := ModalSys.keepOpt_false_of_keepOnly hOk.2
      change (if ModalSys.keepOpt = false ∧ y = y then (match Γ.ref y with
        | some (.VTypeDia X) => some X
        | _ => none) else none) = some X
      rw [if_pos ⟨hk, rfl⟩]
      exact h
    · left
      change (if ModalSys.keepOpt = false ∧ y = x then _ else none) = none
      rw [if_neg (fun h => hyx h.2)]
  at_coh z T h := by
    change (if ModalSys.keepOpt = true ∧ z = .step x .keep then
      (match Γ.ref x with | some (.VTypeDia X) => some X | _ => none) else none) = some T at h
    split_ifs at h with hk
    obtain ⟨hk, rfl⟩ := hk
    cases hx : Γ.ref x with
    | none => rw [hx] at h; cases h
    | some U =>
        rw [hx] at h
        cases U with
        | VTypeDia X =>
            cases h
            have hF := (ModalSys.keepOnly_flags (ModalSys.keepOpt_flags hk).1).2
            change (Ctx.boxIn Γ).ty (.step x .keep) = some (.VTypeDia _)
            simp only [Ctx.boxIn, hF, if_true, hx]
        | _ => cases h

theorem boxIn_keep {Γ : Ctx} {u : VarSymb} {T : VarType}
    (h : Γ.boxIn (.step u .keep) = some T) :
    ModalSys.Four = true ∧ Γ.ref u = some T ∧ T.keepable = true := by
  change (if ModalSys.Four = true then
    (match Γ.ref u with
      | some (.VTypeBox A) => some (.VTypeBox A)
      | some (.VTypeDia A) => some (.VTypeDia A)
      | _ => none) else none) = some T at h
  by_cases hF : ModalSys.Four = true
  swap
  · rw [if_neg hF] at h; cases h
  rw [if_pos hF] at h
  refine ⟨hF, ?_⟩
  cases hu : Γ.ref u with
  | none => rw [hu] at h; cases h
  | some U =>
      rw [hu] at h
      cases U with
      | VTypeBox A => cases h; exact ⟨rfl, rfl⟩
      | VTypeDia A => cases h; exact ⟨rfl, rfl⟩
      | _ => cases h


theorem boxIn_keep_of' {Γ : Ctx} {u : VarSymb} {T : VarType} (hF : ModalSys.Four = true)
    (hu : Γ.ref u = some T) (hk : T.keepable = true) : Γ.boxIn (.step u .keep) = some T := by
  change (if ModalSys.Four = true then
    (match Γ.ref u with
      | some (.VTypeBox B) => some (.VTypeBox B)
      | some (.VTypeDia B) => some (.VTypeDia B)
      | _ => none) else none) = some T
  rw [if_pos hF, hu]
  cases T with
  | VTypeBox A => rfl
  | VTypeDia A => rfl
  | _ => cases hk

theorem boxIn_keep_of {Γ : Ctx} {u : VarSymb} {A : VarType} (hF : ModalSys.Four = true)
    (hu : Γ.ref u = some (.VTypeBox A)) : Γ.boxIn (.step u .keep) = some (.VTypeBox A) :=
  boxIn_keep_of' hF hu rfl

theorem boxIn_keep_none {Γ : Ctx} {u : VarSymb} (hu : Γ.ref u = none) :
    Γ.boxIn (.step u .keep) = none := by
  change (if ModalSys.Four = true then
    (match Γ.ref u with
      | some (.VTypeBox B) => some (.VTypeBox B)
      | some (.VTypeDia B) => some (.VTypeDia B)
      | _ => none) else none) =
      (none : Option VarType)
  rw [hu]
  split_ifs <;> rfl

/-- An address the `□` view declares ends in a level step (`box` or `keep`). -/
theorem boxIn_level {Γ : Ctx} {u : VarSymb} {s : Step} {T : VarType}
    (h : Γ.boxIn (.step u s) = some T) : s.isProj = false := by
  cases s <;> first | rfl | cases h

/-- An address the `◇_x` view declares ends in a level step, unless it is the content
    `x.keep.at` (`ModalSys.keepOpt`). -/
theorem diaIn_level {Γ : Ctx} {x u : VarSymb} {s : Step} {T : VarType}
    (h : Γ.diaIn x (.step u s) = some T) (hk : ModalSys.keepOpt = false := by keepopt_off) :
    s.isProj = false := by
  by_cases hs : s = .at
  · subst hs
    change (if ModalSys.keepOpt = true ∧ u = .step x .keep then _ else none) = some T at h
    rw [if_neg (fun h' => by rw [hk] at h'; cases h'.1)] at h
    cases h
  · cases s <;> first | rfl | exact absurd rfl hs | exact boxIn_level (Γ := Γ) (u := u) h

theorem boxIn_box {Γ : Ctx} {u : VarSymb} {T : VarType}
    (h : Γ.boxIn (.step u .box) = some T) :
    ModalSys.keepOnly = false ∧ Γ.ref u = some (.VTypeBox T) := by
  change (if ModalSys.keepOnly = true then none
    else (match Γ.ref u with | some (.VTypeBox A) => some A | _ => none)) = some T at h
  split_ifs at h with hk
  refine ⟨Bool.eq_false_iff.mpr hk, ?_⟩
  cases hu : Γ.ref u with
  | none => rw [hu] at h; cases h
  | some U =>
      rw [hu] at h
      cases U <;> first | (cases h; done) | (cases h; rfl)

theorem boxIn_box_of {Γ : Ctx} {u : VarSymb} {A : VarType} (hk : ModalSys.keepOnly = false)
    (hu : Γ.ref u = some (.VTypeBox A)) : Γ.boxIn (.step u .box) = some A := by
  change (if ModalSys.keepOnly = true then none
    else (match Γ.ref u with | some (.VTypeBox B) => some B | _ => none)) = some A
  rw [if_neg (by simp [hk]), hu]

theorem boxIn_box_none {Γ : Ctx} {u : VarSymb} (hu : Γ.ref u = none) :
    Γ.boxIn (.step u .box) = none := by
  change (if ModalSys.keepOnly = true then none
    else (match Γ.ref u with | some (.VTypeBox B) => some B | _ => none)) =
      (none : Option VarType)
  rw [hu]
  split_ifs <;> rfl

theorem ref_nonproj (Γ : Ctx) : ∀ {v : VarSymb}, v.lastProj = false → Γ.ref v = Γ v
  | .root _, _ => rfl
  | .step v s, h => by
      change (if s.isStruct then (Γ.ref v).bind (·.step s) else Γ (.step v s)) = _
      have hs : s.isStruct = false := h
      rw [if_neg (Bool.eq_false_iff.mp hs)]

theorem ref_step_proj (Γ : Ctx) (v : VarSymb) {s : Step} (hs : s.isStruct = true) :
    Γ.ref (.step v s) = (Γ.ref v).bind (·.step s) := by
  change (if s.isStruct then (Γ.ref v).bind (·.step s) else Γ (.step v s)) = _
  rw [if_pos hs]

theorem ref_step_nonproj (Γ : Ctx) (v : VarSymb) {s : Step} (hs : ¬ s.isStruct = true) :
    Γ.ref (.step v s) = Γ (.step v s) := by
  change (if s.isStruct then (Γ.ref v).bind (·.step s) else Γ (.step v s)) = _
  rw [if_neg hs]

/-- ⭐**The content of a reachable possible address is reachable in its view**, at
    `w.content`. -/
theorem ref_diaIn_content {Γ : Ctx} {w : VarSymb} {A : VarType}
    (h : Γ.ref w = some (.VTypeDia A)) : (Γ.diaIn w).ref w.content = some A := by
  unfold VarSymb.content
  split_ifs with hk
  · rw [ref_step_nonproj _ _ (by decide)]
    change (if ModalSys.keepOpt = true ∧ VarSymb.step w .keep = .step w .keep then
      (match Γ.ref w with | some (.VTypeDia X) => some X | _ => none) else none) = some A
    rw [if_pos ⟨hk, rfl⟩, h]
  · rw [ref_nonproj _ (rfl : (VarSymb.step w .dia).lastProj = false)]
    change (if ModalSys.keepOpt = false ∧ w = w then
      (match Γ.ref w with | some (.VTypeDia X) => some X | _ => none) else none) = some A
    rw [if_pos ⟨Bool.eq_false_iff.mpr hk, rfl⟩, h]

/-- The content of a reachable possible address is reachable in its view, at `w.dia`
    (`keepOpt` off). -/
theorem ref_diaIn_of {Γ : Ctx} {w : VarSymb} {A : VarType} (h : Γ.ref w = some (.VTypeDia A))
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    (Γ.diaIn w).ref (.step w .dia) = some A := by
  have := ref_diaIn_content h
  rwa [VarSymb.content_dia hk] at this

/-- What `◇_x` declares at a `dia` address: `x`'s content, `keepOpt` off. -/
theorem diaIn_dia {Γ : Ctx} {x u : VarSymb} {T : VarType} (h : Γ.diaIn x (.step u .dia) = some T) :
    ModalSys.keepOpt = false ∧ u = x ∧ Γ.ref x = some (.VTypeDia T) := by
  change (if ModalSys.keepOpt = false ∧ u = x then
    (match Γ.ref x with | some (.VTypeDia X) => some X | _ => none) else none) = some T at h
  split_ifs at h with hc
  refine ⟨hc.1, hc.2, ?_⟩
  cases hx : Γ.ref x with
  | none => rw [hx] at h; cases h
  | some U =>
      rw [hx] at h
      cases U <;> first | (cases h; done) | (cases h; rfl)

/-- What `◇_x` declares at an `at` address: `x`'s content at `x.keep.at`, `keepOpt` on. -/
theorem diaIn_at {Γ : Ctx} {x u : VarSymb} {T : VarType} (h : Γ.diaIn x (.step u .at) = some T) :
    ModalSys.keepOpt = true ∧ u = .step x .keep ∧ Γ.ref x = some (.VTypeDia T) := by
  change (if ModalSys.keepOpt = true ∧ u = .step x .keep then
    (match Γ.ref x with | some (.VTypeDia X) => some X | _ => none) else none) = some T at h
  split_ifs at h with hc
  refine ⟨hc.1, hc.2, ?_⟩
  cases hx : Γ.ref x with
  | none => rw [hx] at h; cases h
  | some U =>
      rw [hx] at h
      cases U <;> first | (cases h; done) | (cases h; rfl)

/-- `◇_x` declares at a `dia` or `at` address only when `x` is reachable. -/
theorem diaIn_dia_none {Γ : Ctx} {x u : VarSymb} (hx : Γ.ref x = none) :
    Γ.diaIn x (.step u .dia) = none := by
  change (if ModalSys.keepOpt = false ∧ u = x then
    (match Γ.ref x with | some (.VTypeDia X) => some X | _ => none) else none) = none
  rw [hx]; split_ifs <;> rfl

theorem diaIn_at_none {Γ : Ctx} {x u : VarSymb} (hx : Γ.ref x = none) :
    Γ.diaIn x (.step u .at) = none := by
  change (if ModalSys.keepOpt = true ∧ u = .step x .keep then
    (match Γ.ref x with | some (.VTypeDia X) => some X | _ => none) else none) = none
  rw [hx]; split_ifs <;> rfl

/-- At a `dia` or `at` address, `◇_x` declares something only for `x` itself. -/
theorem diaIn_dia_ne {Γ : Ctx} {x u : VarSymb} (hu : u ≠ x) :
    Γ.diaIn x (.step u .dia) = none := by
  change (if ModalSys.keepOpt = false ∧ u = x then _ else none) = none
  rw [if_neg (fun h => hu h.2)]

theorem diaIn_at_ne {Γ : Ctx} {x u : VarSymb} (hu : u ≠ .step x .keep) :
    Γ.diaIn x (.step u .at) = none := by
  change (if ModalSys.keepOpt = true ∧ u = .step x .keep then _ else none) = none
  rw [if_neg (fun h => hu h.2)]

theorem ref_none_of_rootFresh {Γ : Ctx} {r : Root} (h : ∀ v, v.rt = r → Γ v = none) :
    ∀ v, v.rt = r → Γ.ref v = none := by
  intro v
  induction v with
  | root r' => intro hv; exact h _ hv
  | step v s ih =>
      intro hv
      simp only [ref]
      split_ifs
      · simp only [ih hv, Option.bind_none]
      · exact h _ hv

theorem Le.ref {Γ Γ' : Ctx} (h : Γ.Le Γ') :
    ∀ {v : VarSymb} {T : VarType}, Γ.ref v = some T → Γ'.ref v = some T := by
  intro v
  induction v with
  | root r => intro T hv; exact h _ _ hv
  | step v s ih =>
      intro T hv
      simp only [Ctx.ref] at hv ⊢
      split_ifs at hv ⊢ with hs
      · cases hU : Γ.ref v with
        | none => rw [hU] at hv; cases hv
        | some U => rw [hU] at hv; rw [ih hU]; exact hv
      · exact h _ _ hv

/-- A context reaches what it declares along projections: fewer declarations reach less. -/
theorem ref_of_ty {Γ Γ' : Ctx} (h : ∀ v T, Γ v = some T → Γ' v = some T) :
    ∀ {v : VarSymb} {T : VarType}, Γ.ref v = some T → Γ'.ref v = some T := by
  intro v
  induction v with
  | root r => intro T hv; exact h _ _ hv
  | step v s ih =>
      intro T hv
      simp only [Ctx.ref] at hv ⊢
      split_ifs at hv ⊢ with hs
      · cases hU : Γ.ref v with
        | none => rw [hU] at hv; cases hv
        | some U => rw [hU] at hv; rw [ih hU]; exact hv
      · exact h _ _ hv

/-- What a context reaches at an address depends only on the declarations at its root. -/
theorem ref_congr_rt {Γ Γ' : Ctx} :
    ∀ (v : VarSymb), (∀ w, w.rt = v.rt → Γ w = Γ' w) → Γ.ref v = Γ'.ref v
  | .root _, h => h _ rfl
  | .step v s, h => by
      simp only [Ctx.ref]
      rw [ref_congr_rt v h, h _ rfl]

/-- The witnesses of a `□` view: the reachable possible objects, with `Opt` on and `keepOpt`
    off (under T and 4 the view's handle on `y` is `y.keep`). -/
theorem boxIn_wit {Γ : Ctx} {y : VarSymb} {X : VarType} :
    Γ.boxIn.wit y = some X ↔
      ModalSys.Opt = true ∧ ModalSys.keepOpt = false ∧ Γ.ref y = some (.VTypeDia X) := by
  change (if ModalSys.Opt = true ∧ ModalSys.keepOnly = false then (match Γ.ref y with
    | some (.VTypeDia X) => some X
    | _ => none) else none) = some X ↔ _
  constructor
  · intro h
    split_ifs at h with hO
    refine ⟨hO.1, ModalSys.keepOpt_false_of_keepOnly hO.2, ?_⟩
    cases hu : Γ.ref y with
    | none => rw [hu] at h; cases h
    | some U =>
        rw [hu] at h
        cases U <;> first | (cases h; done) | (cases h; rfl)
  · rintro ⟨hO, hk, hu⟩
    have hk' : ModalSys.keepOnly = false := by
      simpa [ModalSys.keepOpt, hO] using hk
    rw [if_pos ⟨hO, hk'⟩, hu]

/-- With no arrow witnesses (`ModalSys.NoArrowWit`), a `□` view has no witness. -/
theorem boxIn_noWit [ModalSys.NoArrowWit] (Γ : Ctx) (y : VarSymb) : Γ.boxIn.wit y = none := by
  cases h : Γ.boxIn.wit y with
  | none => rfl
  | some X =>
      obtain ⟨hO, hk, -⟩ := boxIn_wit.mp h
      rw [ModalSys.NoArrowWit.noArrowWit hO] at hk
      cases hk

/-- With no arrow witnesses, a `◇` view has no witness. -/
theorem diaIn_noWit [ModalSys.NoArrowWit] (Γ : Ctx) (x y : VarSymb) : (Γ.diaIn x).wit y = none :=
  boxIn_noWit Γ y

/-- `h : Γ.wit y = some X` is absurd: `Γ` has no witnesses, or is a view with no arrow
    witnesses (`ModalSys.NoArrowWit`).  Fails cleanly otherwise (no `nomatch`). -/
syntax "nowit_at " ident : tactic

macro_rules
  | `(tactic| nowit_at $h:ident) => `(tactic| first
    | (cases $h:ident; done)
    | (rw [V12M.Ctx.boxIn_noWit] at $h:ident; cases $h:ident; done)
    | (rw [V12M.Ctx.diaIn_noWit] at $h:ident; cases $h:ident; done)
    | (simp only [V12M.Ctx.insert_wit, V12M.Ctx.diaIn_noWit,
        V12M.Ctx.boxIn_noWit, reduceCtorEq, ite_self] at $h:ident; done)
    | (replace $h:ident := V12M.Ctx.insert_wit_some $h:ident; nowit_at $h:ident))

/-- A witness of the `□` view, `keepOpt` off by default (`Ctx.boxIn_wit`). -/
theorem boxIn_wit_mk {Γ : Ctx} {y : VarSymb} {X : VarType} (hO : ModalSys.Opt = true)
    (h : Γ.ref y = some (.VTypeDia X)) (hk : ModalSys.keepOpt = false := by keepopt_off) :
    Γ.boxIn.wit y = some X :=
  boxIn_wit.mpr ⟨hO, hk, h⟩

theorem Le.boxIn {Γ Γ' : Ctx} (h : Γ.Le Γ') : Γ.boxIn.Le Γ'.boxIn := by
  refine ⟨fun v T hv => ?_, fun y X hy => ?_,
    fun hU => ⟨fun _ => rfl, HomeIncl.some_iff.mpr ⟨h.ty, h.wit, h.home hU⟩⟩⟩
  swap
  · obtain ⟨hO, hk, hu⟩ := boxIn_wit.mp hy
    exact boxIn_wit.mpr ⟨hO, hk, h.ref hu⟩
  match v with
  | .step u .box =>
      obtain ⟨hk, hu⟩ := boxIn_box hv
      exact boxIn_box_of hk (h.ref hu)
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := boxIn_keep hv
      exact boxIn_keep_of' hF (h.ref hu) hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem Le.diaIn {Γ Γ' : Ctx} (h : Γ.Le Γ') (x : VarSymb) : (Γ.diaIn x).Le (Γ'.diaIn x) := by
  refine ⟨fun v T hv => ?_, h.boxIn.wit,
    fun hU => ⟨fun _ => rfl, HomeIncl.some_iff.mpr ⟨h.ty, h.wit, h.home hU⟩⟩⟩
  match v with
  | .step u .dia =>
      obtain ⟨hk, rfl, hx⟩ := diaIn_dia hv
      change (if ModalSys.keepOpt = false ∧ u = u then
        (match Γ'.ref u with | some (.VTypeDia X) => some X | _ => none) else none) = some T
      rw [if_pos ⟨hk, rfl⟩, h.ref hx]
  | .step u .at =>
      obtain ⟨hk, rfl, hx⟩ := diaIn_at hv
      change (if ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
        (match Γ'.ref x with | some (.VTypeDia X) => some X | _ => none) else none) = some T
      rw [if_pos ⟨hk, rfl⟩, h.ref hx]
  | .step u .box => exact h.boxIn (.step u .box) T hv
  | .step u .keep => exact h.boxIn (.step u .keep) T hv
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

theorem le_boxIn_diaIn (Γ : Ctx) (x : VarSymb) : Γ.boxIn.Le (Γ.diaIn x) := by
  refine ⟨fun v T hv => ?_, fun _ _ hy => hy, fun _ => ⟨fun _ => rfl, HomeIncl.refl Γ⟩⟩
  match v with
  | .step u .box => exact hv
  | .step u .keep => exact hv
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem SlotsAt.boxIn {Γ : Ctx} {d : ℕ} (h : Γ.SlotsAt d) : Γ.boxIn.SlotsAt d := by
  refine ⟨fun v n hv hn => ?_, fun y n hy hn => ?_⟩
  swap
  · rcases hw : Γ.boxIn.wit y with _ | X
    · rfl
    · have hfresh : ∀ w, w.rt = .bnd n → Γ w = none := fun w hw => h w n hw hn
      have h₁ := (boxIn_wit.mp hw).2.2
      rw [ref_none_of_rootFresh hfresh y hy] at h₁
      cases h₁
  have hfresh : ∀ w, w.rt = .bnd n → Γ w = none := fun w hw => h w n hw hn
  match v with
  | .step u .box => exact boxIn_box_none (ref_none_of_rootFresh hfresh u hv)
  | .step u .keep => exact boxIn_keep_none (ref_none_of_rootFresh hfresh u hv)
  | .root _ => rfl
  | .step _ .fst => rfl
  | .step _ .snd => rfl
  | .step _ .dia => rfl
  | .step _ .here => rfl
  | .step _ .at => rfl
  | .step _ (.up _ _) => rfl

theorem SlotsAt.diaIn {Γ : Ctx} {d : ℕ} (h : Γ.SlotsAt d) (x : VarSymb) :
    (Γ.diaIn x).SlotsAt d := by
  refine ⟨fun v n hv hn => ?_, (h.boxIn).wit⟩
  have hfresh : ∀ w, w.rt = .bnd n → Γ w = none := fun w hw => h w n hw hn
  match v with
  | .step u .dia =>
      by_cases hux : u = x
      · subst hux
        exact diaIn_dia_none (ref_none_of_rootFresh hfresh u hv)
      · exact diaIn_dia_ne hux
  | .step u .at =>
      by_cases hux : u = .step x .keep
      · subst hux
        exact diaIn_at_none (ref_none_of_rootFresh hfresh x hv)
      · exact diaIn_at_ne hux
  | .step u .box => exact h.boxIn (.step u .box) n hv hn
  | .step u .keep => exact h.boxIn (.step u .keep) n hv hn
  | .root _ => rfl
  | .step _ .fst => rfl
  | .step _ .snd => rfl
  | .step _ .here => rfl
  | .step _ (.up _ _) => rfl

theorem RootFresh.boxIn {Γ : Ctx} {r : Root} (h : Γ.RootFresh r) : Γ.boxIn.RootFresh r := by
  refine ⟨fun v hv => ?_, fun y hy => ?_⟩
  swap
  · rcases hw : Γ.boxIn.wit y with _ | X
    · rfl
    · have h₁ := (boxIn_wit.mp hw).2.2
      rw [ref_none_of_rootFresh h y hy] at h₁
      cases h₁
  match v with
  | .step u .box => exact boxIn_box_none (ref_none_of_rootFresh h u hv)
  | .step u .keep => exact boxIn_keep_none (ref_none_of_rootFresh h u hv)
  | .root _ => rfl
  | .step _ .fst => rfl
  | .step _ .snd => rfl
  | .step _ .dia => rfl
  | .step _ .here => rfl
  | .step _ .at => rfl
  | .step _ (.up _ _) => rfl

theorem RootFresh.diaIn {Γ : Ctx} {r : Root} (h : Γ.RootFresh r) (x : VarSymb) :
    (Γ.diaIn x).RootFresh r := by
  refine ⟨fun v hv => ?_, (h.boxIn).wit⟩
  match v with
  | .step u .dia =>
      by_cases hux : u = x
      · subst hux
        exact diaIn_dia_none (ref_none_of_rootFresh h u hv)
      · exact diaIn_dia_ne hux
  | .step u .at =>
      by_cases hux : u = .step x .keep
      · subst hux
        exact diaIn_at_none (ref_none_of_rootFresh h x hv)
      · exact diaIn_at_ne hux
  | .step u .box => exact h.boxIn (.step u .box) hv
  | .step u .keep => exact h.boxIn (.step u .keep) hv
  | .root _ => rfl
  | .step _ .fst => rfl
  | .step _ .snd => rfl
  | .step _ .here => rfl
  | .step _ (.up _ _) => rfl


/-! ### The view of a witness (branch `wip/in-atom`, docs §12.16) -/

omit [ModalSys] in
/-- The arrow view keeps every declaration. -/
theorem optIn_ty_le (Γ : Ctx) (y v : VarSymb) {U : VarType} (hv : Γ v = some U) :
    (if v = .step y .dia then (match Γ.wit y with | some X => some X | none => Γ v)
      else Γ v) = some U := by
  by_cases hc : v = .step y .dia
  · subst hc
    rw [if_pos rfl]
    cases hw : Γ.wit y with
    | none => exact hv
    | some X =>
        rcases Γ.wit_dia y X hw with h | h
        · rw [h] at hv; cases hv
        · rw [h] at hv; exact hv
  · rw [if_neg hc]; exact hv

/-- ⭐**The view of the witness `y`** (`WFF.optx`): the same level, with `y`'s content along the
    arrow declared at `y.dia`.  Nothing is hidden and nothing changes type: a witness's content
    address is free or holds its content already (`Ctx.wit_dia`), so `Γ` sits inside the view
    (`Ctx.le_optIn`).  In a `□` view it declares what `Γ.diaIn y` does. -/
def optIn (Γ : Ctx) (y : VarSymb) : Ctx where
  ty v :=
    if v = .step y .dia then
      match Γ.wit y with
      | some X => some X
      | none => Γ v
    else Γ v
  home := Γ.home
  linked := Γ.linked
  wit := Γ.wit
  at_coh z T h := by
    rw [if_neg (show VarSymb.step z .at ≠ .step y .dia from fun he => by cases he)] at h
    exact VarSymb.refAll_mono (fun v U hv => optIn_ty_le Γ y v hv) z (Γ.at_coh z T h)
  wit_dia y' X h := by
    by_cases hy : y' = y
    · subst hy
      right
      simp [h]
    · have hne : VarSymb.step y' .dia ≠ .step y .dia := fun he => hy (VarSymb.step.inj he).1
      simp only [if_neg hne]
      exact Γ.wit_dia y' X h

omit [ModalSys] in
theorem optIn_apply (Γ : Ctx) (y v : VarSymb) :
    Γ.optIn y v = if v = .step y .dia then (match Γ.wit y with
      | some X => some X
      | none => Γ v) else Γ v := rfl

omit [ModalSys] in
theorem optIn_content_none {Γ : Ctx} {y : VarSymb} (hw : Γ.wit y = none) :
    Γ.optIn y (.step y .dia) = Γ (.step y .dia) := by
  rw [optIn_apply, if_pos rfl, hw]

omit [ModalSys] in
/-- The content of the witness `y`, in its view. -/
theorem optIn_content {Γ : Ctx} {y : VarSymb} {X : VarType} (h : Γ.wit y = some X) :
    Γ.optIn y (.step y .dia) = some X := by
  simp [optIn, h]

omit [ModalSys] in
theorem optIn_ne {Γ : Ctx} {y v : VarSymb} (hv : v ≠ .step y .dia) : Γ.optIn y v = Γ v := by
  simp [optIn, hv]

/-- ⭐A context sits inside the view of any of its witnesses. -/
theorem le_optIn (Γ : Ctx) (y : VarSymb) : Γ.Le (Γ.optIn y) := by
  refine ⟨fun v T hv => ?_, fun _ _ hy => hy, fun _ => HomeRel.refl Γ⟩
  by_cases hc : v = .step y .dia
  · subst hc
    cases hw : Γ.wit y with
    | none => simp [optIn, hw, hv]
    | some X =>
        rcases Γ.wit_dia y X hw with h | h
        · rw [h] at hv; cases hv
        · rw [h] at hv; cases hv; exact optIn_content hw
  · rw [optIn_ne hc]; exact hv

theorem Le.optIn {Γ Γ' : Ctx} (h : Γ.Le Γ') (y : VarSymb) : (Γ.optIn y).Le (Γ'.optIn y) := by
  refine ⟨fun v T hv => ?_, h.wit, h.home⟩
  by_cases hc : v = .step y .dia
  · subst hc
    rcases hw : Γ.wit y with _ | X
    · rw [optIn_content_none hw] at hv
      exact (le_optIn Γ' y) _ _ (h _ _ hv)
    · rw [optIn_content hw] at hv
      cases hv
      exact optIn_content (h.wit y _ hw)
  · rw [optIn_ne hc] at hv ⊢
    exact h _ _ hv

omit [ModalSys] in
theorem SlotsAt.optIn {Γ : Ctx} {d : ℕ} (h : Γ.SlotsAt d) (y : VarSymb) :
    (Γ.optIn y).SlotsAt d := by
  refine ⟨fun v n hv hn => ?_, h.wit⟩
  by_cases hc : v = .step y .dia
  · subst hc
    have h₀ : Γ (.step y .dia) = none := h _ n hv hn
    have hw : Γ.wit y = none := h.wit y n hv hn
    rw [optIn_content_none hw]
    exact h₀
  · rw [optIn_ne hc]
    exact h v n hv hn


/-- ⭐The `◇_z` view sits inside the view of the witness `z` in the `□` view (with `Opt` on): a
    `diatm z b`'s body is a body there too, so substitution carries it over unchanged. -/
theorem le_diaIn_boxIn_optIn {Γ : Ctx} {z : VarSymb} {X : VarType} (hO : ModalSys.Opt = true)
    (hz : Γ.ref z = some (.VTypeDia X)) (hk : ModalSys.keepOpt = false := by keepopt_off) :
    (Γ.diaIn z).Le (Γ.boxIn.optIn z) := by
  refine ⟨fun v T hv => ?_, fun _ _ hy => hy, fun _ => ⟨fun _ => rfl, HomeIncl.refl Γ⟩⟩
  by_cases hc : v = .step z .dia
  · subst hc
    have h₁ : (Γ.diaIn z) (.step z .dia) = some X := ref_diaIn_of hz hk |>.symm.trans
      (ref_nonproj _ rfl) |>.symm
    rw [h₁] at hv
    cases hv
    exact optIn_content (boxIn_wit.mpr ⟨hO, hk, hz⟩)
  · rw [optIn_ne hc]
    match v, hc with
    | .step u .dia, hc =>
        obtain ⟨-, rfl, -⟩ := diaIn_dia hv
        exact absurd rfl hc
    | .step u .at, _ =>
        obtain ⟨hk', -, -⟩ := diaIn_at hv
        rw [hk] at hk'
        cases hk'
    | .step u .box, _ => exact hv
    | .step u .keep, _ => exact hv
    | .root _, _ => exact hv
    | .step _ .fst, _ => exact hv
    | .step _ .snd, _ => exact hv
    | .step _ .here, _ => exact hv

omit [ModalSys] in
theorem RootFresh.optIn {Γ : Ctx} {r : Root} (h : Γ.RootFresh r) (y : VarSymb) :
    (Γ.optIn y).RootFresh r := by
  refine ⟨fun v hv => ?_, h.wit⟩
  by_cases hc : v = .step y .dia
  · subst hc
    rw [optIn_content_none (h.wit y hv)]
    exact h _ hv
  · rw [optIn_ne hc]
    exact h v hv

theorem ref_insert_root (Γ : Ctx) (r : Root) (T : VarType) :
    (Γ.insert r T).ref (.root r) = some T := by
  simp [Ctx.ref, Ctx.insert]

theorem ref_insert_fst (Γ : Ctx) (r : Root) (A B : VarType) :
    (Γ.insert r (.VTypeProd A B)).ref (.step (.root r) .fst) = some A := by
  simp [Ctx.ref, Ctx.insert, Step.isStruct, VarType.step]

theorem ref_insert_snd (Γ : Ctx) (r : Root) (A B : VarType) :
    (Γ.insert r (.VTypeProd A B)).ref (.step (.root r) .snd) = some B := by
  simp [Ctx.ref, Ctx.insert, Step.isStruct, VarType.step]

/-! ### The identity view (M2, docs §12.25–12.27) -/

theorem _root_.V12M.VarType.pstep_of_step {A B : VarType} {s : Step} (h : A.step s = some B) :
    A.pstep s = some B := by
  cases A <;> cases s <;> simp only [VarType.step, reduceCtorEq] at h <;>
    first
    | exact h
    | (split_ifs at h; exact h)

/-- What `Ctx.ref` reaches, the flag-free walk reaches too. -/
theorem refAll_of_ref (Γ : Ctx) : ∀ (y : VarSymb) {R : VarType}, Γ.ref y = some R →
    y.refAll Γ.ty = some R
  | .root _, _, h => h
  | .step v s, R, h => by
      by_cases hs : s.isStruct = true
      · simp only [Ctx.ref, if_pos hs] at h
        simp only [VarSymb.refAll, if_pos hs]
        obtain ⟨U, hU, hR⟩ := Option.bind_eq_some_iff.mp h
        rw [refAll_of_ref Γ v hU, Option.bind_some]
        exact VarType.pstep_of_step hR
      · simp only [Ctx.ref, if_neg hs] at h
        simp only [VarSymb.refAll, if_neg hs]
        exact h

/-- Nothing is reachable below a root none of whose addresses is declared. -/
theorem ref_none_of_rt {Γ : Ctx} {r : Root} (h : ∀ v, v.rt = r → Γ v = none) :
    ∀ y : VarSymb, y.rt = r → Γ.ref y = none
  | .root _, hy => h _ hy
  | .step v s, hy => by
      by_cases hs : s.isStruct = true
      · simp only [Ctx.ref, if_pos hs, ref_none_of_rt h v hy, Option.bind_none]
      · simp only [Ctx.ref, if_neg hs]
        exact h _ hy

/-- ⭐**Identity witnesses** (M2, docs §12.25): under T with `Opt`, every reachable possible object
    `y : ◇X` can be asked about at the identity arrow, its content there of type `X`.  Derived from
    the context, not stored: the identity arrow belongs to every world. -/
def witT (Γ : Ctx) (y : VarSymb) : Option VarType :=
  if ModalSys.T = true ∧ ModalSys.Opt = true then
    match Γ.ref y with
    | some (.VTypeDia X) => some X
    | _ => none
  else none

theorem witT_spec {Γ : Ctx} {y : VarSymb} {X : VarType} (h : Γ.witT y = some X) :
    ModalSys.T = true ∧ ModalSys.Opt = true ∧ Γ.ref y = some (.VTypeDia X) := by
  unfold witT at h
  split_ifs at h with hTO
  refine ⟨hTO.1, hTO.2, ?_⟩
  split at h
  · rename_i hr
    cases h
    exact hr
  · cases h

theorem witT_of {Γ : Ctx} {y : VarSymb} {X : VarType} (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) (h : Γ.ref y = some (.VTypeDia X)) : Γ.witT y = some X := by
  unfold witT
  rw [if_pos ⟨hT, hO⟩, h]

theorem _root_.V12M.VarType.step_of_pstep (hT : ModalSys.T = true) {A B : VarType} {s : Step}
    (h : A.pstep s = some B) : A.step s = some B := by
  cases A <;> cases s <;> simp only [VarType.pstep, reduceCtorEq] at h <;>
    first
    | exact h
    | (simp only [VarType.step, hT, if_true]; exact h)

/-- Under T, what the flag-free walk reaches, `Ctx.ref` reaches. -/
theorem ref_of_refAll (hT : ModalSys.T = true) (Γ : Ctx) : ∀ (y : VarSymb) {R : VarType},
    y.refAll Γ.ty = some R → Γ.ref y = some R
  | .root _, _, h => h
  | .step v s, R, h => by
      by_cases hs : s.isStruct = true
      · simp only [VarSymb.refAll, if_pos hs] at h
        simp only [Ctx.ref, if_pos hs]
        obtain ⟨U, hU, hR⟩ := Option.bind_eq_some_iff.mp h
        rw [ref_of_refAll hT Γ v hU, Option.bind_some]
        exact VarType.step_of_pstep hT hR
      · simp only [VarSymb.refAll, if_neg hs] at h
        simp only [Ctx.ref, if_neg hs]
        exact h

/-- Under T with `Opt`, a declared identity content makes its possible object an identity
    witness (`Ctx.at_coh`). -/
theorem witT_of_at {Γ : Ctx} {y : VarSymb} {X : VarType} (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) (h : Γ (.step y .at) = some X) : Γ.witT y = some X :=
  witT_of hT hO (ref_of_refAll hT Γ y (Γ.at_coh y X h))

theorem Le.witT {Γ Γ' : Ctx} (h : Γ.Le Γ') {y : VarSymb} {X : VarType}
    (hy : Γ.witT y = some X) : Γ'.witT y = some X := by
  obtain ⟨hT, hO, hr⟩ := witT_spec hy
  exact witT_of hT hO (h.ref hr)

/-- The declarations of the identity view of `y`. -/
def optInTTy (Γ : Ctx) (y v : VarSymb) : Option VarType :=
  if v = .step y .at then
    match Γ.witT y with
    | some X => some X
    | none => Γ v
  else Γ v

/-- The identity view keeps every declaration: a declared identity content is the content
    already (`Ctx.at_coh`). -/
theorem optInT_ty_le (Γ : Ctx) (y v : VarSymb) {U : VarType} (hv : Γ v = some U) :
    Γ.optInTTy y v = some U := by
  unfold optInTTy
  by_cases hc : v = .step y .at
  · subst hc
    rw [if_pos rfl]
    cases hw : Γ.witT y with
    | none => exact hv
    | some X =>
        obtain ⟨-, -, hr⟩ := witT_spec hw
        have h₁ := Γ.at_coh y U hv
        rw [refAll_of_ref Γ y hr] at h₁
        cases h₁
        rfl
  · rw [if_neg hc]; exact hv

/-- ⭐**The identity view of `y`** (`WFF.optx` at the identity kind, M2): the same world, with `y`'s
    content at the identity arrow declared at `y.at`.  Its type is `y`'s possibility's content, so
    a declared `y.at` agrees with it already (`Ctx.at_coh`) and `Γ` sits inside the view
    (`Ctx.le_optInT`). -/
def optInT (Γ : Ctx) (y : VarSymb) : Ctx where
  ty := Γ.optInTTy y
  home := Γ.home
  linked := Γ.linked
  wit := Γ.wit
  wit_dia y' X h := by
    unfold optInTTy
    rw [if_neg (show VarSymb.step y' .dia ≠ .step y .at from fun he => by cases he)]
    exact Γ.wit_dia y' X h
  at_coh z T h := by
    have hmono : ∀ {R : VarType}, z.refAll Γ.ty = some R → z.refAll (Γ.optInTTy y) = some R :=
      fun hr => VarSymb.refAll_mono (fun v U hv => optInT_ty_le Γ y v hv) z hr
    unfold optInTTy at h
    by_cases hz : z = y
    · subst hz
      rw [if_pos rfl] at h
      cases hw : Γ.witT z with
      | none =>
          rw [hw] at h
          exact hmono (Γ.at_coh z T h)
      | some X =>
          rw [hw] at h
          cases h
          exact hmono (refAll_of_ref Γ z (witT_spec hw).2.2)
    · rw [if_neg (fun he => hz (VarSymb.step.inj he).1)] at h
      exact hmono (Γ.at_coh z T h)

theorem optInT_ne {Γ : Ctx} {y v : VarSymb} (hv : v ≠ .step y .at) : Γ.optInT y v = Γ v := by
  simp [optInT, optInTTy, hv]

/-- The content of the identity witness `y`, in its view. -/
theorem optInT_content {Γ : Ctx} {y : VarSymb} {X : VarType} (h : Γ.witT y = some X) :
    Γ.optInT y (.step y .at) = some X := by
  simp [optInT, optInTTy, h]

theorem optInT_content_none {Γ : Ctx} {y : VarSymb} (hw : Γ.witT y = none) :
    Γ.optInT y (.step y .at) = Γ (.step y .at) := by
  simp [optInT, optInTTy, hw]

/-- ⭐A context sits inside the identity view of any address. -/
theorem le_optInT (Γ : Ctx) (y : VarSymb) : Γ.Le (Γ.optInT y) :=
  ⟨fun v _ hv => optInT_ty_le Γ y v hv, fun _ _ hy => hy, fun _ => Ctx.HomeRel.refl _⟩

/-- ⭐Under T and 4 with `Opt`, `◇_x`'s view is the identity view of `x.keep` in the `□` view
    (docs §12.53, 4a: `diaIn x = boxIn.optInK (boxWit x)`); one direction, as a weakening. -/
theorem le_optInT_diaIn (hk : ModalSys.keepOpt = true) (Γ : Ctx) (x : VarSymb) :
    (Γ.boxIn.optInT (.step x .keep)).Le (Γ.diaIn x) := by
  refine ⟨fun v T hv => ?_, fun _ _ hy => hy, fun _ => ⟨fun _ => rfl, HomeIncl.refl Γ⟩⟩
  by_cases hc : v = .step (.step x .keep) .at
  · subst hc
    cases hw : Γ.boxIn.witT (.step x .keep) with
    | none =>
        rw [optInT_content_none hw] at hv
        cases hv
    | some X =>
        rw [optInT_content hw] at hv
        cases hv
        obtain ⟨hT, hO, hr⟩ := witT_spec hw
        have hx := (boxIn_keep ((ref_nonproj _ rfl).symm.trans hr)).2.1
        have h₁ := ref_diaIn_content hx
        rwa [VarSymb.content_keepOpt hk, ref_nonproj _ (show
          (VarSymb.step (.step x .keep) .at).lastProj = false from by
            simp [VarSymb.lastProj, Step.isStruct])] at h₁
  · rw [optInT_ne hc] at hv
    exact (le_boxIn_diaIn Γ x) v T hv

/-- The other direction: under T and 4 with `Opt`, `◇_x`'s view is `x.keep`'s identity view. -/
theorem le_diaIn_optInT (hk : ModalSys.keepOpt = true) (Γ : Ctx) (x : VarSymb) :
    (Γ.diaIn x).Le (Γ.boxIn.optInT (.step x .keep)) := by
  refine ⟨fun v T hv => ?_, fun _ _ hy => hy, fun _ => ⟨fun _ => rfl, HomeIncl.refl Γ⟩⟩
  obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk'
  match v with
  | .step u .dia =>
      have := (diaIn_dia hv).1
      rw [hk] at this
      cases this
  | .step u .at =>
      obtain ⟨-, rfl, hx⟩ := diaIn_at hv
      refine optInT_content (witT_of hT hO ?_)
      exact (ref_nonproj _ rfl).trans (boxIn_keep_of' hF hx rfl)
  | .step u .box => exact le_optInT Γ.boxIn _ _ _ hv
  | .step u .keep => exact le_optInT Γ.boxIn _ _ _ hv
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

theorem Le.optInT {Γ Γ' : Ctx} (h : Γ.Le Γ') (y : VarSymb) : (Γ.optInT y).Le (Γ'.optInT y) := by
  refine ⟨fun v T hv => ?_, h.wit, h.home⟩
  by_cases hc : v = .step y .at
  · subst hc
    cases hw : Γ.witT y with
    | none =>
        rw [optInT_content_none hw] at hv
        exact le_optInT Γ' y _ _ (h _ _ hv)
    | some X =>
        rw [optInT_content hw] at hv
        cases hv
        exact optInT_content (h.witT hw)
  · rw [optInT_ne hc] at hv ⊢
    exact h _ _ hv

theorem SlotsAt.optInT {Γ : Ctx} {d : ℕ} (h : Γ.SlotsAt d) (y : VarSymb) :
    (Γ.optInT y).SlotsAt d := by
  refine ⟨fun v n hv hn => ?_, h.wit⟩
  by_cases hc : v = .step y .at
  · subst hc
    have hw : Γ.witT y = none := by
      cases hw : Γ.witT y with
      | none => rfl
      | some X =>
          have hr := (witT_spec hw).2.2
          rw [ref_none_of_rt (fun v hv' => h v n hv' hn) y hv] at hr
          cases hr
    rw [optInT_content_none hw]
    exact h _ n hv hn
  · rw [optInT_ne hc]
    exact h v n hv hn


theorem RootFresh.optInT {Γ : Ctx} {r : Root} (h : Γ.RootFresh r) (y : VarSymb) :
    (Γ.optInT y).RootFresh r := by
  refine ⟨fun v hv => ?_, h.wit⟩
  by_cases hc : v = .step y .at
  · subst hc
    have hw : Γ.witT y = none := by
      cases hw : Γ.witT y with
      | none => rfl
      | some X =>
          have hr := (witT_spec hw).2.2
          rw [ref_none_of_rt h.ty y hv] at hr
          cases hr
    rw [optInT_content_none hw]
    exact h _ hv
  · rw [optInT_ne hc]
    exact h v hv

end Ctx

/-- ⭐**Which arrow a witness is asked about along** (M2, docs §12.25): the arrow just taken
    (`y.dia`, the witnesses `Ctx.wit` of a view) or, under T, the identity arrow (`y.at`, the
    witnesses `Ctx.witT`, every possible object in view). -/
inductive WitKind where
  | arrow
  | ident
deriving DecidableEq

/-- The step declaring a witness's content at its kind's arrow. -/
def WitKind.step : WitKind → Step
  | .arrow => .dia
  | .ident => .at

namespace Ctx

/-- The witnesses of a kind. -/
def witK (Γ : Ctx) : WitKind → VarSymb → Option VarType
  | .arrow, y => Γ.wit y
  | .ident, y => Γ.witT y

/-- The view of a witness of a kind: `Ctx.optIn` along the arrow, `Ctx.optInT` at the identity. -/
def optInK (Γ : Ctx) : WitKind → VarSymb → Ctx
  | .arrow, y => Γ.optIn y
  | .ident, y => Γ.optInT y

theorem Le.witK {Γ Γ' : Ctx} (h : Γ.Le Γ') {k : WitKind} {y : VarSymb} {X : VarType}
    (hy : Γ.witK k y = some X) : Γ'.witK k y = some X := by
  cases k
  · exact h.wit y X hy
  · exact h.witT hy

theorem le_optInK (Γ : Ctx) : ∀ (k : WitKind) (y : VarSymb), Γ.Le (Γ.optInK k y)
  | .arrow, y => le_optIn Γ y
  | .ident, y => le_optInT Γ y

theorem Le.optInK {Γ Γ' : Ctx} (h : Γ.Le Γ') : ∀ (k : WitKind) (y : VarSymb),
    (Γ.optInK k y).Le (Γ'.optInK k y)
  | .arrow, y => h.optIn y
  | .ident, y => h.optInT y

theorem SlotsAt.optInK {Γ : Ctx} {d : ℕ} (h : Γ.SlotsAt d) :
    ∀ (k : WitKind) (y : VarSymb), (Γ.optInK k y).SlotsAt d
  | .arrow, y => h.optIn y
  | .ident, y => h.optInT y


theorem RootFresh.optInK {Γ : Ctx} {r : Root} (h : Γ.RootFresh r) :
    ∀ (k : WitKind) (y : VarSymb), (Γ.optInK k y).RootFresh r
  | .arrow, y => h.optIn y
  | .ident, y => h.optInT y

theorem optInK_wit (Γ : Ctx) : ∀ (k : WitKind) (y : VarSymb), (Γ.optInK k y).wit = Γ.wit
  | .arrow, _ => rfl
  | .ident, _ => rfl

/-- The witness's content in its view, at its kind's step. -/
theorem optInK_content {Γ : Ctx} : ∀ {k : WitKind} {y : VarSymb} {X : VarType},
    Γ.witK k y = some X → Γ.optInK k y (.step y k.step) = some X
  | .arrow, _, _, h => optIn_content h
  | .ident, _, _, h => optInT_content h

end Ctx

/-- ⭐**The `□` view's witness for a possible object** (docs §12.53, 4a): `x` itself along the
    arrow, or under T and 4 with `Opt` (`ModalSys.keepOpt`) the kept `x.keep` at the identity,
    as `VarSymb.inner` is the contents of a necessary object.  Its kind: -/
def ModalSys.boxWitK [ModalSys] : WitKind := if ModalSys.keepOpt then .ident else .arrow

/-- and its address. -/
def VarSymb.boxWit [ModalSys] (x : VarSymb) : VarSymb :=
  if ModalSys.keepOpt then .step x .keep else x

namespace Ctx

/-- A reachable possible object's `□`-view witness is a witness of its kind, with `Opt` on. -/
theorem boxIn_witK_boxWit {Γ : Ctx} (hO : ModalSys.Opt = true) {x : VarSymb} {X : VarType}
    (hx : Γ.ref x = some (.VTypeDia X)) :
    Γ.boxIn.witK ModalSys.boxWitK x.boxWit = some X := by
  unfold ModalSys.boxWitK VarSymb.boxWit
  split_ifs with hk
  · obtain ⟨hk', -⟩ := ModalSys.keepOpt_flags hk
    obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk'
    exact witT_of hT hO ((ref_nonproj _ rfl).trans (boxIn_keep_of' hF hx rfl))
  · exact boxIn_wit.mpr ⟨hO, Bool.eq_false_iff.mpr hk, hx⟩

theorem boxIn_witK_boxWit' {Γ : Ctx} (hO : ModalSys.Opt = true) {x : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) :
    ∃ X, Γ.boxIn.witK ModalSys.boxWitK x.boxWit = some X :=
  hx.imp fun _ h => boxIn_witK_boxWit hO h

/-- ⭐**`◇_x`'s view sits inside its `□`-view witness's view** (with `Opt` on): `x.dia` is the
    arrow witness's content, or (`keepOpt`) `x.keep.at` the kept one's identity content. -/
theorem le_diaIn_optInK_boxWit {Γ : Ctx} (hO : ModalSys.Opt = true) {x : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) :
    (Γ.diaIn x).Le (Γ.boxIn.optInK ModalSys.boxWitK x.boxWit) := by
  unfold ModalSys.boxWitK VarSymb.boxWit
  split_ifs with hk
  · exact le_diaIn_optInT hk Γ x
  · obtain ⟨X, hX⟩ := hx
    exact le_diaIn_boxIn_optIn hO hX (Bool.eq_false_iff.mpr hk)

end Ctx

/-! ## `⇑`'s view (docs §12.65)

The context `⇑` reads from `Γ`, entered from its home `H`: `H` with every up index shifted by one
(de Bruijn, (D5)), plus the entries the generators make from `Γ`'s items at index 0.  Only B's
generator exists so far: a necessary object `n : □A` gives `n.up back 0 : A`, the object at home
along the way back, and with `Opt` a possible object `x : ◇X` gives the witness `x.up back 0` with
content type `X`. -/

/-- One more level out: an up step's index goes up by one, every other step is kept. -/
def Step.upShift : Step → Step
  | .up k i => .up k (i + 1)
  | s => s

/-- The partial inverse: an up step of index 0 has none. -/
def Step.upUnshift : Step → Option Step
  | .up _ 0 => none
  | .up k (i + 1) => some (.up k i)
  | s => some s

theorem Step.upUnshift_upShift : ∀ s : Step, s.upShift.upUnshift = some s
  | .up _ _ => rfl
  | .fst => rfl
  | .snd => rfl
  | .box => rfl
  | .dia => rfl
  | .here => rfl
  | .keep => rfl
  | .at => rfl

theorem Step.eq_upShift_of_upUnshift : ∀ {s s' : Step}, s.upUnshift = some s' → s = s'.upShift
  | .up _ 0, _, h => nomatch h
  | .up _ (_ + 1), _, h => by cases h; rfl
  | .fst, _, h => by cases h; rfl
  | .snd, _, h => by cases h; rfl
  | .box, _, h => by cases h; rfl
  | .dia, _, h => by cases h; rfl
  | .here, _, h => by cases h; rfl
  | .keep, _, h => by cases h; rfl
  | .at, _, h => by cases h; rfl

theorem Step.isStruct_upShift : ∀ s : Step, s.upShift.isStruct = s.isStruct
  | .up _ _ => rfl
  | .fst => rfl
  | .snd => rfl
  | .box => rfl
  | .dia => rfl
  | .here => rfl
  | .keep => rfl
  | .at => rfl

theorem Step.pstep_upShift (A : VarType) : ∀ s : Step, A.pstep s.upShift = A.pstep s
  | .up _ _ => by cases A <;> rfl
  | .fst => rfl
  | .snd => rfl
  | .box => rfl
  | .dia => rfl
  | .here => rfl
  | .keep => rfl
  | .at => rfl

namespace VarSymb

/-- Every up index one more (docs §12.65, (D5)). -/
def upShift : VarSymb → VarSymb
  | root r => root r
  | step v s => step v.upShift s.upShift

/-- The partial inverse: none when an up index is 0. -/
def upUnshift : VarSymb → Option VarSymb
  | root r => some (root r)
  | step v s => v.upUnshift.bind fun v' => s.upUnshift.map (step v')

theorem upUnshift_upShift : ∀ v : VarSymb, v.upShift.upUnshift = some v
  | root _ => rfl
  | step v s => by
      simp only [upShift, upUnshift, upUnshift_upShift v, Step.upUnshift_upShift, Option.bind_some,
        Option.map_some]

theorem eq_upShift_of_upUnshift : ∀ {v v' : VarSymb}, v.upUnshift = some v' → v = v'.upShift
  | root _, _, h => by cases h; rfl
  | step v s, v', h => by
      simp only [upUnshift] at h
      cases hv : v.upUnshift with
      | none => rw [hv] at h; cases h
      | some u =>
          cases hs : s.upUnshift with
          | none => rw [hv] at h; simp [hs] at h
          | some s' =>
              rw [hv] at h
              simp only [hs, Option.bind_some, Option.map_some, Option.some.injEq] at h
              subst h
              rw [eq_upShift_of_upUnshift hv, Step.eq_upShift_of_upUnshift hs]
              rfl

theorem upShift_injective {v w : VarSymb} (h : v.upShift = w.upShift) : v = w := by
  have := congrArg upUnshift h
  rwa [upUnshift_upShift, upUnshift_upShift, Option.some.injEq] at this

/-- B's back entry: `n.up back 0` is the one made from `n`. -/
def backOf : VarSymb → Option VarSymb
  | step n (.up .back 0) => some n
  | _ => none

theorem backOf_upShift : ∀ v : VarSymb, v.upShift.backOf = none
  | root _ => rfl
  | step _ (.up k _) => by cases k <;> rfl
  | step _ .fst => rfl
  | step _ .snd => rfl
  | step _ .box => rfl
  | step _ .dia => rfl
  | step _ .here => rfl
  | step _ .keep => rfl
  | step _ .at => rfl

theorem upUnshift_of_backOf {v n : VarSymb} (h : v.backOf = some n) : v.upUnshift = none := by
  match v, h with
  | step n (.up .back 0), _ =>
      simp only [upUnshift, Step.upUnshift]
      cases n.upUnshift <;> rfl

/-- The type an unshifted address reaches through the shifted declarations. -/
theorem refAll_upShift {f g : VarSymb → Option VarType}
    (hfg : ∀ v, v.lastProj = false → f v.upShift = g v) :
    ∀ v : VarSymb, refAll f v.upShift = refAll g v
  | root r => hfg (root r) rfl
  | step v s => by
      by_cases hs : s.isStruct = true
      · simp only [upShift, refAll, Step.isStruct_upShift, if_pos hs, refAll_upShift hfg v]
        cases refAll g v with
        | none => rfl
        | some A => exact Step.pstep_upShift A s
      · simp only [upShift, refAll, Step.isStruct_upShift, if_neg hs]
        exact hfg (step v s) (by simpa [lastProj] using hs)

end VarSymb

namespace Ctx

/-- B's back value of an address: `A` where `n : □A` is reachable. -/
def backTy (Γ : Ctx) (n : VarSymb) : Option VarType :=
  if ModalSys.B then
    match Γ.ref n with
    | some (.VTypeBox A) => some A
    | _ => none
  else none

/-- B's back witness of an address, with `Opt`: content type `X` where `x : ◇X` is reachable. -/
def backWit (Γ : Ctx) (x : VarSymb) : Option VarType :=
  if ModalSys.B ∧ ModalSys.Opt then
    match Γ.ref x with
    | some (.VTypeDia X) => some X
    | _ => none
  else none

/-- ⭐**`⇑`'s view from `Γ`, entered from `H`** (docs §12.65): `H` one level out (`upShift`),
    plus the back entries made from `Γ`. -/
def upFrom (Γ H : Ctx) : Ctx where
  ty v :=
    match v.backOf with
    | some n => Γ.backTy n
    | none => v.upUnshift.bind H.ty
  wit v :=
    match v.backOf with
    | some x => Γ.backWit x
    | none => v.upUnshift.bind H.wit
  home := H.home
  wit_dia y X h := by
    have hb : (VarSymb.step y .dia).backOf = none := rfl
    simp only [hb]
    cases hy : y.backOf with
    | some x =>
        left
        have := VarSymb.upUnshift_of_backOf hy
        simp [VarSymb.upUnshift, this]
    | none =>
        simp only [hy] at h
        cases hu : y.upUnshift with
        | none => rw [hu] at h; cases h
        | some y' =>
            rw [hu, Option.bind_some] at h
            have e : (VarSymb.step y .dia).upUnshift = some (.step y' .dia) := by
              simp [VarSymb.upUnshift, hu, Step.upUnshift]
            rw [e, Option.bind_some]
            exact H.wit_dia y' X h
  at_coh y T h := by
    have hb : (VarSymb.step y .at).backOf = none := rfl
    simp only [hb] at h
    cases hu : y.upUnshift with
    | none =>
        have e : (VarSymb.step y .at).upUnshift = none := by simp [VarSymb.upUnshift, hu]
        rw [e] at h; cases h
    | some y' =>
        have e : (VarSymb.step y .at).upUnshift = some (.step y' .at) := by
          simp [VarSymb.upUnshift, hu, Step.upUnshift]
        rw [e, Option.bind_some] at h
        rw [VarSymb.eq_upShift_of_upUnshift hu]
        refine (VarSymb.refAll_upShift (g := H.ty) (fun v _ => ?_) y').trans (H.at_coh y' T h)
        simp only [VarSymb.backOf_upShift, VarSymb.upUnshift_upShift, Option.bind_some]

/-- ⭐**`⇑`'s view** (docs §12.65): from `Γ`'s home.  A context with no home has an empty one
    (`WFF.up` asks for a home, so nothing reads it). -/
def up (Γ : Ctx) : Ctx := Γ.upFrom (Γ.home.getD Ctx.empty)

theorem up_home (Γ : Ctx) : Γ.up.home = (Γ.home.getD Ctx.empty).home := rfl

theorem upFrom_ty (Γ H : Ctx) (v : VarSymb) :
    Γ.upFrom H v = match v.backOf with
      | some n => Γ.backTy n
      | none => v.upUnshift.bind H.ty := rfl

theorem upFrom_wit (Γ H : Ctx) (v : VarSymb) :
    (Γ.upFrom H).wit v = match v.backOf with
      | some n => Γ.backWit n
      | none => v.upUnshift.bind H.wit := rfl

/-- A back value's type: `n : □A` is reachable, under B. -/
theorem backTy_ref {Γ : Ctx} {n : VarSymb} {A : VarType} (h : Γ.backTy n = some A) :
    ModalSys.B = true ∧ Γ.ref n = some (.VTypeBox A) := by
  unfold backTy at h
  split_ifs at h with hB
  refine ⟨hB, ?_⟩
  split at h
  · rename_i B hn
    cases h
    exact hn
  · cases h

/-- A back witness's content type: `x : ◇X` is reachable, under B with `Opt`. -/
theorem backWit_ref {Γ : Ctx} {x : VarSymb} {X : VarType} (h : Γ.backWit x = some X) :
    (ModalSys.B = true ∧ ModalSys.Opt = true) ∧ Γ.ref x = some (.VTypeDia X) := by
  unfold backWit at h
  split_ifs at h with hB
  refine ⟨hB, ?_⟩
  split at h
  · rename_i B hn
    cases h
    exact hn
  · cases h

/-- The home's declarations, one level out. -/
theorem upFrom_upShift (Γ H : Ctx) (v : VarSymb) : Γ.upFrom H v.upShift = H v := by
  change (match v.upShift.backOf with
    | some n => Γ.backTy n
    | none => v.upShift.upUnshift.bind H.ty) = H.ty v
  rw [VarSymb.backOf_upShift, VarSymb.upUnshift_upShift, Option.bind_some]

theorem upFrom_wit_upShift (Γ H : Ctx) (v : VarSymb) :
    (Γ.upFrom H).wit v.upShift = H.wit v := by
  change (match v.upShift.backOf with
    | some n => Γ.backWit n
    | none => v.upShift.upUnshift.bind H.wit) = H.wit v
  rw [VarSymb.backOf_upShift, VarSymb.upUnshift_upShift, Option.bind_some]

/-- B's back values. -/
theorem upFrom_back (Γ H : Ctx) (n : VarSymb) :
    Γ.upFrom H (.step n (.up .back 0)) = Γ.backTy n := rfl

/-- B's back witnesses. -/
theorem upFrom_wit_back (Γ H : Ctx) (x : VarSymb) :
    (Γ.upFrom H).wit (.step x (.up .back 0)) = Γ.backWit x := rfl

/-- Every declaration of the up view is a home declaration shifted, or a back entry. -/
theorem upFrom_cases {Γ H : Ctx} {v : VarSymb} {T : VarType} (h : Γ.upFrom H v = some T) :
    (∃ v', v = v'.upShift ∧ H v' = some T) ∨
      (∃ n, v = .step n (.up .back 0) ∧ Γ.backTy n = some T) := by
  change (match v.backOf with
    | some n => Γ.backTy n
    | none => v.upUnshift.bind H.ty) = some T at h
  cases hb : v.backOf with
  | some n =>
      rw [hb] at h
      right
      refine ⟨n, ?_, h⟩
      match v, hb with
      | .step n (.up .back 0), rfl => rfl
  | none =>
      rw [hb] at h
      left
      cases hu : v.upUnshift with
      | none => rw [hu] at h; cases h
      | some v' =>
          rw [hu, Option.bind_some] at h
          exact ⟨v', VarSymb.eq_upShift_of_upUnshift hu, h⟩

theorem _root_.V12M.VarSymb.eq_of_backOf {v n : VarSymb} (h : v.backOf = some n) :
    v = .step n (.up .back 0) := by
  match v, h with
  | .step _ (.up .back 0), rfl => rfl

/-- A back value stays one in a larger context. -/
theorem Le.backTy {Γ Γ' : Ctx} (h : Γ.Le Γ') {n : VarSymb} {A : VarType}
    (hn : Γ.backTy n = some A) : Γ'.backTy n = some A := by
  obtain ⟨hB, hr⟩ := backTy_ref hn
  simp [Ctx.backTy, hB, h.ref hr]

/-- A back witness stays one in a larger context. -/
theorem Le.backWit {Γ Γ' : Ctx} (h : Γ.Le Γ') {x : VarSymb} {X : VarType}
    (hx : Γ.backWit x = some X) : Γ'.backWit x = some X := by
  obtain ⟨hB, hr⟩ := backWit_ref hx
  simp [Ctx.backWit, hB.1, hB.2, h.ref hr]

/-- ⭐**`⇑`'s views of included contexts are included**, when the homes are (level by level). -/
theorem Le.upFrom {Γ Γ' H H' : Ctx} (h : Γ.Le Γ') (hH : HomeIncl H (some H')) :
    (Γ.upFrom H).Le (Γ'.upFrom H') := by
  obtain ⟨hty, hwit, hrel⟩ := HomeIncl.some_iff.mp hH
  refine ⟨fun v T hv => ?_, fun y X hy => ?_, fun _ => ?_⟩
  rotate_left 2
  · -- `⇑`'s views are unflagged: only the homes' inclusion is asked
    unfold HomeRel at hrel ⊢
    rcases H with ⟨_, _, _, _, _ | H₀, _⟩
    · trivial
    · exact ⟨fun h => (by cases h), hrel.2⟩
  · rcases upFrom_cases hv with ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
    · rw [upFrom_upShift]; exact hty v' T hv'
    · exact h.backTy hn
  · rw [upFrom_wit] at hy ⊢
    cases hb : y.backOf with
    | some x =>
        rw [hb] at hy
        exact h.backWit hy
    | none =>
        rw [hb] at hy
        cases hu : y.upUnshift with
        | none => rw [hu] at hy; cases hy
        | some y' =>
            rw [hu] at hy
            exact hwit y' X hy

/-- An included context has a home where the smaller one has, with `⇑` in force. -/
theorem Le.home_some {Γ Γ' : Ctx} (h : Γ.Le Γ') (hU : ModalSys.upOn = true) {H : Ctx}
    (hH : Γ.home = some H) : ∃ H', Γ'.home = some H' ∧ HomeIncl H (some H') := by
  have hr := h.home hU
  unfold HomeRel at hr
  rw [hH] at hr
  cases hH' : Γ'.home with
  | none => rw [hH'] at hr; exact (HomeIncl.none_false _ hr.2).elim
  | some H' => rw [hH'] at hr; exact ⟨H', rfl, hr.2⟩

/-- With `⇑` in force, an included context is flagged where the smaller one is flagged and has a
    home (docs §12.77). -/
theorem Le.link {Γ Γ' : Ctx} (h : Γ.Le Γ') (hU : ModalSys.upOn = true)
    (hl : Γ.linked = true) (hh : Γ.home.isSome = true) : Γ'.linked = true := by
  have hr := h.home hU
  unfold HomeRel at hr
  obtain ⟨H, hH⟩ := Option.isSome_iff_exists.mp hh
  rw [hH] at hr
  exact hr.1 hl

theorem Le.home_isSome {Γ Γ' : Ctx} (h : Γ.Le Γ') (hU : ModalSys.upOn = true)
    (hh : Γ.home.isSome = true) : Γ'.home.isSome = true := by
  obtain ⟨H, hH⟩ := Option.isSome_iff_exists.mp hh
  obtain ⟨H', hH', -⟩ := h.home_some hU hH
  rw [hH']; rfl

/-- The empty context's declarations are in every home. -/
theorem HomeIncl.empty (H' : Ctx) : HomeIncl Ctx.empty (some H') := by
  refine HomeIncl.some_iff.mpr ⟨fun _ _ h => ?_, fun _ _ h => ?_, ?_⟩
  · cases h
  · cases h
  · trivial

/-- ⭐**Weakening passes through `⇑`**: included contexts have included up views. -/
theorem Le.up {Γ Γ' : Ctx} (h : Γ.Le Γ') (hU : ModalSys.upOn = true) : Γ.up.Le Γ'.up := by
  unfold Ctx.up
  cases hH : Γ.home with
  | none => exact h.upFrom (HomeIncl.empty _)
  | some H =>
      obtain ⟨H', hH', hi⟩ := h.home_some hU hH
      rw [hH']
      exact h.upFrom hi

end Ctx

end V12M
