import QML.QML_v12m_FlatOpenA
import QML.QML_v12m_FlatWit
import QML.QML_v12m_GPairW
import QML.QML_v12m_OACompleteness

/-!
# QML v12m — K4 and KD4 with `◇⁰`: completeness in every presented context

OGFlat's assembly for arrow witnesses (docs §12.57, step 5, piece 6).

* ⭐`Pair.optIn`, `Chain.optIn`: a pair, a chain, pushed under an arrow opening — with arrow
  witnesses the witness clauses are real; every fact needed comes from the pair's own `sim` and
  `simId` (`Sim.isWit`, `Sim.idx`, `isWit_comp`, `idxAlong_comp`, `isWit_wit_of_comp`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace WitE

variable {σ : Signature} {ι₂ : VarSymb → VarSymb} {Δ₁ Δ₂ : Ctx}
  (θ₂ : Subst σ Δ₂) (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂)

/-- A pushed entry is a witness only where the second substitution keeps the entry's witness. -/
theorem isWit_wit_of_comp (hO : ModalSys.Opt = true) :
    ∀ {e : WitE σ Δ₁} {X : VarType}, e.OkW X → (e.comp θ₂ hθ₂ hc₂).isWit = true →
      (θ₂.wit (e.idxAlong [])).isWit = true
  | .ren _, _, _, h => h
  | .tm z b, _, he, h => by
      obtain ⟨Z, hZ⟩ := he.1
      by_cases hw₂ : (θ₂.wit z).isWit = true
      · exact hw₂
      · have hw₂' : (θ₂.wit z).isWit = false := Bool.eq_false_iff.mpr hw₂
        by_cases hv : (θ₂.wit z).isVal = true
        · rw [comp_tm_val θ₂ hθ₂ hc₂ hO hZ b hw₂' hv] at h
          cases h
        · rw [comp_tm_absent θ₂ hθ₂ hc₂ hO hZ b hw₂' (Bool.eq_false_iff.mpr hv)] at h
          cases h
  | .absent, _, _, h => nomatch h
  | .val _, _, _, h => nomatch h
  | .hide, _, he, _ => False.elim he

end WitE

namespace BArrow

variable {σ : Signature} {Γ Δ : Ctx}

/-- A substitution similar to the identity stays so under an arrow view. -/
theorem sim_optIn_of (hO : ModalSys.Opt = true) {Γ : Ctx} {θ : Subst σ Γ} {y : VarSymb}
    {X : VarType} (hy : Γ.wit y = some X) (hw : (θ.wit y).idxAlong [] = y)
    (h : Subst.Sim Γ θ (Subst.idS σ Γ)) :
    Subst.Sim (Γ.optIn y) (θ.optIn y y) (Subst.idS σ (Γ.optIn y)) := by
  refine Subst.sim_of ?_ fun hO' y' X' hy' => (h.wit hO' y' X' hy').mono (Ctx.le_optIn Γ y)
  intro v U hlp hv
  by_cases hc : v = .step y .dia
  · subst hc
    rw [Ctx.optIn_content hy] at hv
    cases hv
    rw [Subst.optIn_content]
    exact (h.wit hO y X hy).optBody hw
  · rw [Ctx.optIn_ne hc] at hv
    rw [Subst.optIn_ne θ y hc]
    have hs := h v U ((Ctx.ref_nonproj Γ hlp).trans hv)
    rw [Subst.at_nonproj θ hlp, Subst.at_idS] at hs
    exact hs.mono _

/-- The facts about a pair at a witness of its source that pushing it under the witness's view
    needs: its entries there are witnesses, landing at the image, and going out and back is the
    witness itself. -/
structure Pair.WitFacts (P : Pair σ Γ Δ) (y : VarSymb) (X : VarType) : Prop where
  wt : (P.θ.wit y).isWit = true
  idx : (P.θ.wit y).idxAlong [] = P.ι y
  wt' : (P.θ'.wit (P.ι y)).isWit = true
  wt₃ : (P.θ₃.wit y).isWit = true
  back : P.ι' (P.ι y) = y
  self : P.ι₃ y = y
  idx₃ : (P.θ₃.wit y).idxAlong [] = y
  tgt : ∃ X₁, Δ.wit (P.ι y) = some X₁

/-- ⭐**Every pair has them**, from its `sim` and `simId`. -/
theorem Pair.witFacts (hO : ModalSys.Opt = true) (P : Pair σ Γ Δ) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) : P.WitFacts y X := by
  have hs₃ := P.simId.wit hO y X hy
  have hwt₃ : (P.θ₃.wit y).isWit = true := hs₃.isWit
  have hidx₃ : (P.θ₃.wit y).idxAlong [] = y := hs₃.idx
  have hs := P.sim.wit hO y X hy
  have hwc : ((P.θ.wit y).comp P.θ' P.hθ' P.hc').isWit = true := hs.isWit ▸ hwt₃
  have hok := P.hθ.wit hO y X hy
  have hwt₁ := WitE.isWit_comp P.θ' P.hθ' P.hc' hok hwc
  have hidx₁ : (P.θ.wit y).idxAlong [] = P.ι y := P.hc.wit hO y X hy [] (WitE.lands_nil hwt₁)
  have hwt₂ : (P.θ'.wit (P.ι y)).isWit = true :=
    hidx₁ ▸ WitE.isWit_wit_of_comp P.θ' P.hθ' P.hc' hO hok hwc
  have hidxc := WitE.idxAlong_comp P.θ' P.hθ' P.hc' hO hok hwc
  have hback : P.ι' (P.ι y) = y := by
    rw [← hidx₁, ← hidxc]
    exact hs.idx.symm.trans hidx₃
  have hself : P.ι₃ y = y :=
    (P.hc₃.wit hO y X hy [] (WitE.lands_nil hwt₃)).symm.trans hidx₃
  exact ⟨hwt₁, hidx₁, hwt₂, hwt₃, hback, hself, hidx₃, WitE.wit_of hok hwt₁ hidx₁⟩

/-- ⭐**A pair pushed under an arrow view**: the opened witness goes to its image. -/
noncomputable def Pair.optIn (hO : ModalSys.Opt = true) (P : Pair σ Γ Δ) {y : VarSymb}
    {X : VarType} (hy : Γ.wit y = some X) : Pair σ (Γ.optIn y) (Δ.optIn (P.ι y)) :=
  have F := P.witFacts hO hy
  { ι := P.ι
    ι' := P.ι'
    ι₃ := P.ι₃
    θ := P.θ.optIn y (P.ι y)
    θ' := P.θ'.optIn (P.ι y) y
    θ₃ := P.θ₃.optIn y y
    hθ := Subst.ok_optIn P.hθ hO hy F.idx F.wt
    hc := Subst.coh_optIn P.hθ P.hc hO hy F.wt
    hθ' := Subst.ok_optIn P.hθ' hO F.tgt.choose_spec
      ((P.hc'.wit hO _ _ F.tgt.choose_spec [] (WitE.lands_nil F.wt')).trans F.back) F.wt'
    hc' := by
      have h := Subst.coh_optIn P.hθ' P.hc' hO F.tgt.choose_spec F.wt'
      rwa [F.back] at h
    hθ₃ := Subst.ok_optIn P.hθ₃ hO hy F.idx₃ F.wt₃
    hc₃ := by
      have h := Subst.coh_optIn P.hθ₃ P.hc₃ hO hy F.wt₃
      rwa [F.self] at h
    sim := by
      have key : ∀ (w : VarSymb) (_ : P.ι' (P.ι y) = w)
          (hθw : Subst.Ok (Δ.optIn (P.ι y)) (P.θ'.optIn (P.ι y) w))
          (hcw : Subst.Coh P.ι' (Δ.optIn (P.ι y)) (P.θ'.optIn (P.ι y) w)),
          Subst.Sim (Γ.optIn y) (P.θ₃.optIn y w)
            ((P.θ.optIn y (P.ι y)).comp (P.θ'.optIn (P.ι y) w) hθw hcw) := by
        intro w hw hθw hcw
        subst hw
        exact Subst.sim_optIn_comp P.hθ P.hc P.hθ' P.hc' P.sim hO hy F.tgt.choose_spec F.wt
          F.wt' (by rw [F.idx₃, F.back])
      exact key y F.back _ _
    simId := sim_optIn_of hO hy F.idx₃ P.simId }

/-- ⭐A chain pushed under an arrow view: the opened witness travels along the links. -/
noncomputable def Chain.optIn (hO : ModalSys.Opt = true) :
    {Γ Δ : Ctx} → (C : Chain σ Γ Δ) → {y : VarSymb} →
    {X : VarType} → Γ.wit y = some X → Chain σ (Γ.optIn y) (Δ.optIn (C.diaIdx y))
  | _, _, .nil hΓ, _, _, _ =>
      letI := hΓ
      .nil inferInstance
  | _, _, .cons hΓ P C, _, _, hy =>
      letI := hΓ
      .cons inferInstance (P.optIn hO hy) (C.optIn hO (P.witFacts hO hy).tgt.choose_spec)

end BArrow

namespace GArrow

open BArrow

variable {σ : Signature}

/-! ## Several arrow openings: effectiveness, idempotence, chains pushed under them -/

/-- Every opening of the list is at a witness. -/
def _root_.V12M.Ctx.OptEffA (Γ : Ctx) (L : List VarSymb) : Prop := ∀ y ∈ L, ∃ X, Γ.wit y = some X

theorem _root_.V12M.Ctx.OptEffA.mono {Γ Γ' : Ctx} (h : Γ.Le Γ') {L : List VarSymb}
    (he : Γ.OptEffA L) :
    Γ'.OptEffA L := fun y hy => (he y hy).imp fun X hX => h.wit y X hX

/-- The view's converse inclusion: the `□` view with `x` opened sits inside the `◇_x` view. -/
theorem _root_.V12M.Ctx.le_boxIn_optIn_diaIn {Γ : Ctx} {z : VarSymb} {X : VarType}
    (hO : ModalSys.Opt = true) (hz : Γ.ref z = some (.VTypeDia X))
    (hk : ModalSys.keepOpt = false) : (Γ.boxIn.optIn z).Le (Γ.diaIn z) := by
  refine ⟨fun v T hv => ?_, fun _ _ hy => hy⟩
  by_cases hc : v = .step z .dia
  · subst hc
    rw [Ctx.optIn_content (Ctx.boxIn_wit.mpr ⟨hO, hk, hz⟩)] at hv
    cases hv
    change (if ModalSys.keepOpt = false ∧ z = z then (match Γ.ref z with
      | some (.VTypeDia X) => some X | _ => none) else none) = some X
    rw [if_pos ⟨hk, rfl⟩, hz]
  · rw [Ctx.optIn_ne hc] at hv
    exact (Ctx.le_boxIn_diaIn Γ z) v T hv

/-- An opening already made changes nothing. -/
theorem optIn_of_decl {Γ : Ctx} {y : VarSymb} {X : VarType} (hw : Γ.wit y = some X)
    (hd : Γ (.step y .dia) = some X) : Γ.optIn y = Γ := by
  refine Ctx.ext' (funext fun v => ?_) rfl
  change (if v = .step y .dia then (match Γ.wit y with | some X => some X | none => Γ v)
    else Γ v) = Γ v
  by_cases hv : v = .step y .dia
  · rw [if_pos hv, hw, hv, hd]
  · rw [if_neg hv]

/-- An opening of the list is declared, at its type. -/
theorem optIns_decl {Γ : Ctx} : ∀ {L : List VarSymb} {y : VarSymb}, y ∈ L → ∀ {X : VarType},
    Γ.wit y = some X → Γ.optIns L (.step y .dia) = some X
  | z :: L, y, hy, X, hX => by
      by_cases hyz : y = z
      · subst hyz
        exact Ctx.optIn_content (by rw [Ctx.optIns_wit]; exact hX)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd rfl hyz
        · change (Γ.optIns L).optIn z (.step y .dia) = some X
          rw [Ctx.optIn_ne (fun he => hyz (VarSymb.step.inj he).1)]
          exact optIns_decl hy hX

/-- A chain sends a witness to a witness. -/
theorem chain_wit_diaIdx (hO : ModalSys.Opt = true) :
    ∀ {Γ Δ : Ctx} (C : Chain σ Γ Δ) {y : VarSymb} {X : VarType}, Γ.wit y = some X →
      ∃ Z, Δ.wit (C.diaIdx y) = some Z
  | _, _, .nil _, _, X, hy => ⟨X, hy⟩
  | _, _, .cons _ P C, _, _, hy =>
      chain_wit_diaIdx hO C (P.witFacts hO hy).tgt.choose_spec

/-- The images of the openings, without repetition, and the chain pushed under them. -/
structure OptChainA (Γ Δ : Ctx) (L : List VarSymb) where
  L' : List VarSymb
  nodup : L'.Nodup
  eff : Δ.OptEffA L'
  ch : Chain σ (Γ.optIns L) (Δ.optIns L')

open Classical in
/-- ⭐**A chain pushed under several arrow openings**, an image already opened dropped (the
    opening is idempotent, `optIn_of_decl`). -/
noncomputable def chainOptIns (hO : ModalSys.Opt = true) {Γ Δ : Ctx} (C : Chain σ Γ Δ) :
    (L : List VarSymb) → Γ.OptEffA L → OptChainA (σ := σ) Γ Δ L
  | [], _ => ⟨[], List.nodup_nil, (fun _ h => nomatch h), C⟩
  | y :: L, h =>
      let R := chainOptIns hO C L fun z hz => h z (List.mem_cons_of_mem _ hz)
      have hX : (Γ.optIns L).wit y = some (h y List.mem_cons_self).choose := by
        rw [Ctx.optIns_wit]; exact (h y List.mem_cons_self).choose_spec
      have hw := chain_wit_diaIdx hO R.ch hX
      if hm : R.ch.diaIdx y ∈ R.L' then
        ⟨R.L', R.nodup, R.eff, by
          have e : (Δ.optIns R.L').optIn (R.ch.diaIdx y) = Δ.optIns R.L' := by
            have hw' : Δ.wit (R.ch.diaIdx y) = some hw.choose := by
              rw [← Ctx.optIns_wit Δ R.L']; exact hw.choose_spec
            exact optIn_of_decl hw.choose_spec (optIns_decl hm hw')
          exact e ▸ R.ch.optIn hO hX⟩
      else
        ⟨R.ch.diaIdx y :: R.L', List.nodup_cons.mpr ⟨hm, R.nodup⟩,
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact ⟨hw.choose, by rw [← Ctx.optIns_wit Δ R.L']; exact hw.choose_spec⟩
            · exact R.eff z hz),
          R.ch.optIn hO hX⟩

/-! ## World languages with openings -/

/-- A witness root of a list of entries declares nothing. -/
theorem ctxOfE_wit_none {l : List Entry} {r : ℕ} {Y : VarType}
    (h : (ctxOfE l).wit (.root (.free r)) = some Y) : ctxOfE l (.root (.free r)) = none := by
  rw [ctxOfE_root, ((ctxOfE_wit_root l r Y).mp h).2]

/-- A witness of a list of entries is a root. -/
theorem ctxOfE_wit_rootE {l : List Entry} {y : VarSymb} {Y : VarType}
    (h : (ctxOfE l).wit y = some Y) : ∃ r, y = .root (.free r) :=
  (ctxOfE_flat l).wit y Y h

/-- ⭐**With distinct openings nothing is declared under a content not yet opened.** -/
theorem hpre_optIns (l : List Entry) {y : VarSymb} : ∀ (L : List VarSymb),
    (ctxOfE l).OptEffA L → y ∉ L →
    ∀ w, VarSymb.HasPre (.step y .dia) w → ((ctxOfE l).optIns L) w = none
  | [], _, _, w, hp => by
      change ctxOfE l w = none
      cases hw : ctxOfE l w with
      | none => rfl
      | some T =>
          obtain ⟨r, rfl, -⟩ := ctxOfE_decl hw
          cases hp
  | z :: L, he, hy, w, hp => by
      have hyz : y ≠ z := fun h => hy (h ▸ List.mem_cons_self)
      have hyL : y ∉ L := fun h => hy (List.mem_cons_of_mem _ h)
      change ((ctxOfE l).optIns L).optIn z w = none
      by_cases hz : w = .step z .dia
      · subst hz
        obtain ⟨X, hX⟩ := he z List.mem_cons_self
        obtain ⟨r, rfl⟩ := ctxOfE_wit_rootE hX
        rcases hp with he' | hp
        · exact absurd (VarSymb.step.inj he').1.symm hyz
        · cases hp
      · rw [Ctx.optIn_ne hz]
        exact hpre_optIns l L (fun z' hz' => he z' (List.mem_cons_of_mem _ hz')) hyL w hp

/-- Openings never touch a root. -/
theorem _root_.V12M.Ctx.optIns_root (Γ : Ctx) (r : Root) :
    ∀ L : List VarSymb, (Γ.optIns L) (.root r) = Γ (.root r)
  | [] => rfl
  | _ :: L => (Ctx.optIn_ne (fun he => by cases he)).trans (Ctx.optIns_root Γ r L)

/-- Openings of a presented context are presented. -/
def presentedOptIns' (Γ : Ctx) [Γ.Presented] : (L : List VarSymb) → (Γ.optIns L).Presented
  | [] => (inferInstance : Γ.Presented)
  | y :: L =>
      letI := presentedOptIns' Γ L
      (inferInstance : ((Γ.optIns L).optIn y).Presented)

/-- The renamings of a world language's openings, under `□`. -/
structure RenOutA (l : List Entry) (L : List VarSymb) where
  l' : List Entry
  ch : Chain σ ((ctxOfE l).optIns L).boxIn (ctxOfE l').boxIn
  tgt : ch.TgtNTA

/-- ⭐**The openings of a world language renamed to fresh roots, outermost first, under `□`**
    (`pairAtRootA`; a world language's witnesses are roots). -/
noncomputable def renChainA : (l : List Entry) → (L : List VarSymb) → L.Nodup →
    (ctxOfE l).OptEffA L → RenOutA (σ := σ) l L
  | l, [], _, _ => ⟨l, .nil (show (ctxOfE l).boxIn.Presented from inferInstance),
      fun _ => Ctx.noTopAt_boxIn _⟩
  | l, .root (.free u) :: L, hnd, h =>
      have hX := (h _ List.mem_cons_self).choose_spec
      have hw : ((ctxOfE l).optIns L).wit (.root (.free u)) =
          some (h _ List.mem_cons_self).choose := by
        rw [Ctx.optIns_wit]; exact hX
      have hc : ((ctxOfE l).optIns L).RootFresh (.free l.length) :=
        (ctxOfE_fresh le_rfl).optIns L
      have hpre := hpre_optIns l L (fun z hz => h z (List.mem_cons_of_mem _ hz))
        (List.nodup_cons.mp hnd).1
      have hu0 : ((ctxOfE l).optIns L) (.root (.free u)) = none := by
        rw [Ctx.optIns_root]
        exact ctxOfE_wit_none hX
      let P := pairAtRootA σ hw hc hpre hu0
      have heq : ((ctxOfE l).optIns L).insert (.free l.length) (h _ List.mem_cons_self).choose =
          (ctxOfE (.decl (h _ List.mem_cons_self).choose :: l)).optIns L :=
        Ctx.insert_optIns_comm _ _ _ L
      let R := renChainA (.decl (h _ List.mem_cons_self).choose :: l) L
        (List.nodup_cons.mp hnd).2
        (fun z hz => (h z (List.mem_cons_of_mem _ hz)).imp fun Z hZ =>
          (Ctx.le_insert ((ctxOfE_fresh le_rfl).ty _ rfl) _).wit z Z hZ)
      letI := presentedOptIns' (ctxOfE l) L
      let P' : Pair σ (((ctxOfE l).optIns L).optIn (.root (.free u))).boxIn
          ((ctxOfE (.decl (h _ List.mem_cons_self).choose :: l)).optIns L).boxIn :=
        (congrArg Ctx.boxIn heq) ▸ P
      let ch : Chain σ (((ctxOfE l).optIns L).optIn (.root (.free u))).boxIn
          (ctxOfE R.l').boxIn :=
        .cons inferInstance P' R.ch
      ⟨R.l', ch, And.intro (fun _ => Ctx.noTopAt_boxIn _) R.tgt⟩
  | _, .root (.bnd _) :: _, _, h => False.elim (by
      obtain ⟨r, hr⟩ := ctxOfE_wit_rootE (h _ List.mem_cons_self).choose_spec
      cases hr)
  | _, .step _ _ :: _, _, h => False.elim (by
      obtain ⟨r, hr⟩ := ctxOfE_wit_rootE (h _ List.mem_cons_self).choose_spec
      cases hr)

/-! ## The normal form, level by level -/

/-- ⭐**A presentation, level by level**: a core, with arrow openings after it, and the core's
    chain into a world language. -/
structure OANF (e : CtxExpr) where
  core : CtxExpr
  fresh : core.Fresh
  L : List VarSymb
  eq : e.denote = core.denote.optIns L
  eff : core.denote.OptEffA L
  nta : core.denote.NoTopAt
  l : List Entry
  ch : Chain σ core.denote (ctxOfE l)
  tgt : ch.TgtNTA

/-- ⭐**A `□` view of a presentation, flattened**: the core's chain pushed under its openings, the
    images renamed to roots under `□`, then the tree's `□`-child edge with witnesses. -/
noncomputable def boxChainA (hF : ModalSys.Four = true) (hO : ModalSys.Opt = true)
    {e : CtxExpr} (N : OANF (σ := σ) e) :
    Σ l : List Entry, {C : Chain σ e.denote.boxIn (ctxOfE l) // C.TgtNTA} :=
  letI : N.core.denote.Presented := ⟨N.core, N.fresh, rfl⟩
  let R := chainOptIns hO N.ch N.L N.eff
  let Q := renChainA (σ := σ) N.l R.L' R.nodup R.eff
  let G := gpairW (σ := σ) hF Q.l' .VTypeOne
  let C := (R.ch.box.append Q.ch).snoc G inferInstance
  have hC : C.TgtNTA := tgtNTA_snoc _ G _ (tgtNTA_append _ _ (fun _ => Ctx.noTopAt_boxIn _)
    (tgtNTA_box _) Q.tgt) (fun _ => ctxOfE_noTopAt _)
  ⟨childE Q.l' none .VTypeOne, (congrArg Ctx.boxIn N.eq).symm ▸
    (⟨C, hC⟩ : {C : Chain σ (N.core.denote.optIns N.L).boxIn
      (ctxOfE (childE Q.l' none .VTypeOne)) // C.TgtNTA})⟩

/-- A root fresh for a presentation is fresh for its core. -/
theorem OANF.rootFresh {e : CtxExpr} (N : OANF (σ := σ) e) {u : ℕ}
    (hu : e.denote.RootFresh (.free u)) : N.core.denote.RootFresh (.free u) := by
  refine ⟨fun v hv' => ?_, fun y hy => ?_⟩
  · cases hd : N.core.denote v with
    | none => rfl
    | some U =>
        have h₁ := (Ctx.le_optIns N.core.denote N.L) v U hd
        rw [← N.eq, hu.ty v hv'] at h₁
        cases h₁
  · have h₁ := hu.wit y hy
    rwa [N.eq, Ctx.optIns_wit] at h₁

/-- ⭐**Every well-formed presentation has a normal form** (4 with arrow witnesses). -/
noncomputable def oanf (hF : ModalSys.Four = true) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) : (e : CtxExpr) → e.Fresh → e.Views → OANF (σ := σ) e
  | .empty, _, _ => ⟨.empty, trivial, [], rfl, (fun _ h => nomatch h), (fun _ _ h => by cases h),
      [], .nil ⟨.empty, trivial, rfl⟩, (fun _ _ _ h => by cases h)⟩
  | .insertFree e u T, h, hv =>
      let N := oanf hF hO hk e h.1 hv
      have hu' := N.rootFresh h.2
      letI : N.core.denote.Presented := ⟨N.core, N.fresh, rfl⟩
      ⟨.insertFree N.core u T, ⟨N.fresh, hu'⟩, N.L, by
          change e.denote.insert (.free u) T = (N.core.denote.insert (.free u) T).optIns N.L
          rw [N.eq, Ctx.insert_optIns_comm],
        N.eff.mono (Ctx.le_insert (hu'.ty _ rfl) T), N.nta.insertG _ _, .decl T :: N.l,
        N.ch.insertRoot T u N.l.length hu' (ctxOfE_fresh le_rfl) (fun _ => N.nta) N.tgt,
        tgtNTA_insertRoot T N.ch u N.l.length hu' (ctxOfE_fresh le_rfl) (fun _ => N.nta) N.tgt⟩
  | .witAt e u X, h, hv =>
      let N := oanf hF hO hk e h.1 hv.1
      have hu' := N.rootFresh h.2
      have hne : ∀ y ∈ N.L, y.rt ≠ .free u := fun y hy =>
        (N.eff y hy).elim fun _ hZ => wit_rt_ne_of_fresh hu' hZ
      letI : N.core.denote.Presented := ⟨N.core, N.fresh, rfl⟩
      ⟨.witAt N.core u X, ⟨N.fresh, hu'⟩, N.L, by
          change e.denote.addWit u X = (N.core.denote.addWit u X).optIns N.L
          rw [N.eq, Ctx.addWit_optIns_comm _ u X N.L hne],
        fun y hy => (N.eff y hy).imp fun Z hZ => by
          change (N.core.denote.addWit u X).wit y = some Z
          rw [Ctx.addWit_wit_ne X (hne y hy)]; exact hZ,
        fun w T hw => N.nta w T hw, .wit X :: N.l,
        N.ch.addWit hO hk X u N.l.length hu' (ctxOfE_fresh le_rfl) (fun _ => N.nta) N.tgt,
        Chain.tgtNTA_addWit hO hk X N.ch u N.l.length hu' (ctxOfE_fresh le_rfl) (fun _ => N.nta)
          N.tgt⟩
  | .boxIn e, h, hv =>
      let B := boxChainA hF hO (oanf hF hO hk e h hv)
      ⟨.boxIn e, h, [], rfl, (fun _ h => nomatch h), Ctx.noTopAt_boxIn _, B.1, B.2.1, B.2.2⟩
  | .diaIn e x, h, hv =>
      let B := boxChainA hF hO (oanf hF hO hk e h hv.1)
      have hx : e.denote.boxIn.wit x = some hv.2.choose :=
        Ctx.boxIn_wit.mpr ⟨hO, hk, hv.2.choose_spec⟩
      ⟨.boxIn e, h, [x], ctx_eq_of_le (Ctx.le_diaIn_boxIn_optIn hO hv.2.choose_spec hk)
          (Ctx.le_boxIn_optIn_diaIn hO hv.2.choose_spec hk),
        (fun y hy => by
          rcases List.mem_singleton.mp hy with rfl
          exact ⟨_, hx⟩),
        Ctx.noTopAt_boxIn _, B.1, B.2.1, B.2.2⟩
  | .optIn e .arrow y, h, hv =>
      let N := oanf hF hO hk e h hv.1
      ⟨N.core, N.fresh, y :: N.L, by
          change e.denote.optIn y = (N.core.denote.optIns N.L).optIn y
          rw [N.eq],
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · obtain ⟨X, hX⟩ := hv.2
            refine ⟨X, ?_⟩
            have h₁ : e.denote.wit z = some X := hX
            rwa [N.eq, Ctx.optIns_wit] at h₁
          · exact N.eff z hz),
        N.nta, N.l, N.ch, N.tgt⟩
  | .optIn e .ident y, _, hv => absurd (Ctx.witT_spec hv.2.choose_spec).1 (by
      rw [ModalSys.T_false_of_arrowWit hF (ModalSys.arrowWit_iff.mpr ⟨hO, hk⟩)]
      decide)

/-! ## Completeness in every presented context -/

variable [Countable σ.FuncSyms] [Countable σ.RelSyms] [ModalSys.OAWeak]

/-- Completeness at a core: its chain is a translation into a world language. -/
theorem complete_coreA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    {Γ : Ctx} [Γ.Presented] (hna : Γ.NoTopAt) {l : List Entry}
    (C : Chain σ Γ (ctxOfE l)) (hC : C.TgtNTA) {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0}
    (hval : ValidO Δ φ) : Provable Δ φ := by
  let F := C.toFlat hC
  refine F.prov (completenessOA hF hwa ?_)
  intro M hM w e _ hΔ
  rw [F.sat]
  exact hval M hM _ (Ctx.Presented.noProjLast _) (fun z _ _ hv => (hna z _ hv).elim)
    fun ψ hψ => (F.sat e ψ).mp (hΔ _ (List.mem_map_of_mem hψ))

/-- Completeness over the openings of a core, by route 2's reduction, one opening at a time. -/
theorem complete_openingsA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    {Γ : Ctx} [Γ.Presented] (hna : Γ.NoTopAt) {l : List Entry}
    (C : Chain σ Γ (ctxOfE l)) (hC : C.TgtNTA) : ∀ (L : List VarSymb), Γ.OptEffA L →
      ∀ {Δ : List (WFF σ (Γ.optIns L) 0)} {φ : WFF σ (Γ.optIns L) 0},
        ValidO Δ φ → Provable Δ φ
  | [], _, _, _, hval => complete_coreA hF hwa hna C hC hval
  | y :: L, h, _, _, hval => by
      letI := presentedOptIns' Γ L
      letI := presentedOptIns' Γ (y :: L)
      have hy : (Γ.optIns L).wit y = some (h y List.mem_cons_self).choose := by
        rw [Ctx.optIns_wit]; exact (h y List.mem_cons_self).choose_spec
      exact complete_optIn (oaO hwa) hy
        (complete_openingsA hF hwa hna C hC L fun z hz => h z (List.mem_cons_of_mem _ hz)) hval

/-- ⭐**Completeness for K4 and KD4 with `◇⁰` in every presented context** (D in either strength;
    strong 4 off): a sequent that holds in every model, in every environment respecting its
    identity contents, is provable. -/
theorem completenessOA_presented (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    (e : CtxExpr) (he : e.Wf) {Δ : List (WFF σ e.denote 0)} {φ : WFF σ e.denote 0}
    (hval : ValidO Δ φ) : Provable Δ φ := by
  have hO := oaO hwa
  have hk := (ModalSys.arrowWit_iff.mp hwa).2
  let N := oanf (σ := σ) hF hO hk e he.1 he.2
  letI : N.core.denote.Presented := ⟨N.core, N.fresh, rfl⟩
  have key : ∀ (Γ : Ctx) (_ : Γ = N.core.denote.optIns N.L) {Δ : List (WFF σ Γ 0)}
      {φ : WFF σ Γ 0}, ValidO Δ φ → Provable Δ φ := by
    intro Γ hΓ
    subst hΓ
    exact complete_openingsA hF hwa N.nta N.ch N.tgt N.L N.eff
  exact key _ N.eq hval

/-- ⭐**Soundness and completeness for K4 and KD4 with `◇⁰` in every presented context.** -/
theorem provable_iff_validOA_presented (hF : ModalSys.Four = true)
    (hwa : ModalSys.arrowWit = true) (e : CtxExpr) (he : e.Wf) {Δ : List (WFF σ e.denote 0)}
    {φ : WFF σ e.denote 0} : Provable Δ φ ↔ ValidO Δ φ :=
  letI : e.denote.Presented := ⟨e, he.1, rfl⟩
  ⟨fun ⟨p⟩ M hM _ env hnp hop => Model.soundness p M hM env (Ctx.Presented.tame _) hnp hop,
    completenessOA_presented hF hwa e he⟩

/-! ## Model existence, strong completeness, compactness -/

/-- Model existence at a world language: the canonical model over a maximal consistent
    extension satisfies the set at its root. -/
theorem model_existenceOA_ctxOf (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    {l₀ : List Entry} {S : Set (WFF σ (ctxOfE l₀) 0)} (hS : WFF.SetConsistent S) :
    WFF.SetSatisfiableO S := by
  obtain ⟨hSM, hM₀⟩ := complete_spec (setConsistent_iff.mp hS)
  obtain ⟨hle, htruth, hmem₀⟩ := exists_canonOA hF hwa hM₀
  let env₀ : (oamodel hF hwa hM₀).Env (ctxOfE l₀) (groot hF _) :=
    { val := fun v T hv => oacanonEnv hwa hM₀ (groot hF _) 0 v T (hle v T hv)
      wit := fun y X hy => (oacanonEnv hwa hM₀ (groot hF _) 0).wit y X (hle.wit y X hy)
      opened := fun z Z _ hv =>
        ((Ctx.Flat.noTopDia inferInstance) z .dia Z (Or.inl rfl) hv).elim }
  have hag : Model.Env.Agree hle env₀ (oacanonEnv hwa hM₀ (groot hF _) 0) := fun _ _ _ => rfl
  have hwag : Model.Env.WitAgree hle env₀ (oacanonEnv hwa hM₀ (groot hF _) 0) :=
    fun _ _ _ => rfl
  exact ⟨oamodel hF hwa hM₀, oa_indInv hF hwa hM₀, groot hF _, env₀,
    fun z _ _ hv => (ctxOfE_noTopAt _ z _ hv).elim,
    fun ψ hψ => (Model.sat_mono hag ψ (fun _ => hwag)).mp ((htruth _).mpr (hmem₀ ψ (hSM hψ)))⟩

/-- Model existence over the openings of a core: its chain, then route 2 for sets. -/
theorem model_existence_openingsA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    {Γ : Ctx} [Γ.Presented] (hna : Γ.NoTopAt) {l : List Entry}
    (C : Chain σ Γ (ctxOfE l)) (hC : C.TgtNTA) : ∀ (L : List VarSymb), Γ.OptEffA L →
      ∀ S : Set (WFF σ (Γ.optIns L) 0), WFF.SetConsistent S → WFF.SetSatisfiableO S
  | [], _, S, hS => by
      let F := C.toFlat hC
      obtain ⟨M, hM, w, env, -, hsat⟩ :=
        model_existenceOA_ctxOf hF hwa (F.setConsistent (S := S) hS)
      exact ⟨M, hM, w, F.env env, fun z _ _ hv => (hna z _ hv).elim,
        fun ψ hψ => (F.sat env ψ).mp (hsat _ ⟨ψ, hψ, rfl⟩)⟩
  | y :: L, h, S, hS => by
      letI := presentedOptIns' Γ L
      letI := presentedOptIns' Γ (y :: L)
      have hy : (Γ.optIns L).wit y = some (h y List.mem_cons_self).choose := by
        rw [Ctx.optIns_wit]; exact (h y List.mem_cons_self).choose_spec
      exact satisfiable_optIn (oaO hwa) hy
        (model_existence_openingsA hF hwa hna C hC L fun z hz => h z (List.mem_cons_of_mem _ hz))
        hS

/-- ⭐**Model existence for K4 and KD4 with `◇⁰`** in every well-formed presented context. -/
theorem model_existenceOA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    (e : CtxExpr) (he : e.Wf) {S : Set (WFF σ e.denote 0)}
    (hS : WFF.SetConsistent S) : WFF.SetSatisfiableO S := by
  have hO := oaO hwa
  have hk := (ModalSys.arrowWit_iff.mp hwa).2
  let N := oanf (σ := σ) hF hO hk e he.1 he.2
  letI : N.core.denote.Presented := ⟨N.core, N.fresh, rfl⟩
  have key : ∀ (Γ : Ctx) (_ : Γ = N.core.denote.optIns N.L) (S : Set (WFF σ Γ 0)),
      WFF.SetConsistent S → WFF.SetSatisfiableO S := by
    intro Γ hΓ
    subst hΓ
    exact model_existence_openingsA hF hwa N.nta N.ch N.tgt N.L N.eff
  exact key _ N.eq S hS

/-- ⭐**Strong completeness for K4 and KD4 with `◇⁰`**: a formula true wherever a set of premises
    is follows from finitely many of them. -/
theorem strong_completenessOA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    (e : CtxExpr) (he : e.Wf) {S : Set (WFF σ e.denote 0)} {φ : WFF σ e.denote 0}
    (hval : ∀ (M : Model.{0, 0} σ), M.IndInvariant → ∀ {w : M.frame.W} (env : M.Env e.denote w),
      env.OpenedT → (∀ ψ ∈ S, M.sat env ψ) → M.sat env φ) :
    ∃ Δ : List (WFF σ e.denote 0), (∀ ψ ∈ Δ, ψ ∈ S) ∧ Provable Δ φ := by
  by_contra hno
  have hcons : WFF.SetConsistent (insert φ.neg S) := by
    intro Δ hΔ p
    refine hno ⟨Δ.filter (· ≠ φ.neg), fun ψ hψ => ?_, Provable.byContra (Provable.mono ?_ p)⟩
    · obtain ⟨hψΔ, hne⟩ := List.mem_filter.mp hψ
      exact (Set.mem_insert_iff.mp (hΔ ψ hψΔ)).resolve_left (by simpa using hne)
    · intro θ hθ
      by_cases h : θ = φ.neg
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hθ, by simpa using h⟩)
  obtain ⟨M, hM, w, env, hop, hsat⟩ := model_existenceOA hF hwa e he hcons
  exact hsat φ.neg (Set.mem_insert _ _)
    (hval M hM env hop fun ψ hψ => hsat ψ (Set.mem_insert_of_mem _ hψ))

/-- ⭐**Compactness for K4 and KD4 with `◇⁰`**: a set of formulas is satisfiable when every finite
    subset is — in models of any universe. -/
theorem compactnessOA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    (e : CtxExpr) (he : e.Wf) {S : Set (WFF σ e.denote 0)}
    (hfin : ∀ Δ : List (WFF σ e.denote 0), (∀ ψ ∈ Δ, ψ ∈ S) →
      ∃ (M : Model.{u, v} σ) (_ : M.IndInvariant) (w : M.frame.W) (env : M.Env e.denote w),
        env.OpenedT ∧ ∀ ψ ∈ Δ, M.sat env ψ) :
    WFF.SetSatisfiableO S := by
  letI : e.denote.Presented := ⟨e, he.1, rfl⟩
  refine model_existenceOA hF hwa e he fun Δ hΔ ⟨p⟩ => ?_
  obtain ⟨M, hM, w, env, hop, hsat⟩ := hfin Δ hΔ
  exact Model.soundness p M hM env (Ctx.Presented.tame _) (Ctx.Presented.noProjLast _) hop hsat

end GArrow

end V12M
