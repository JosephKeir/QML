import QML.QML_v12m_BFlat

/-!
# QML v12m — flattening a witness declaration

A presentation's `witAt u X` (a witness declared at a fresh root, docs §12.57 (P1)) flattens to a
witness entry of the world language.  As `extS`/`Pair.insertRoot` for a declared root:

* `addWS θ hle u v`: a substitution extended by a witness root — `θ`'s entries, and the witness
  root `u` sent to the witness root `v`; index map `extIdx` (rerooting at `u`).
* `ok_addWS`, `coh_addWS`, `simId_addWS`, `sim_addWS`: freshness keeps every other clause the old
  substitution's (nothing is declared at `u`, and no other witness is rooted there).
* ⭐`Pair.addWit`, ⭐`Chain.addWit` (with `Chain.tgtNTA_addWit`): a pair and a chain extended by a
  witness declared on each side (docs §12.57, step 5, piece 2).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace BArrow

variable {σ : Signature}

/-- A substitution extended by a witness root: `θ`'s entries, the witness `u` to the witness `v`. -/
def addWS {Δ Δ' : Ctx} (θ : Subst σ Δ) (hle : Δ.Le Δ') (u v : ℕ) : Subst σ Δ' where
  ty := (θ.mono hle).ty
  wit y := if y = .root (.free u) then .ren (.root (.free v)) else (θ.mono hle).wit y
  home := (θ.mono hle).home

/-- Its homes are the substitution's, where the inclusion keeps the home. -/
theorem addWS_home {Δ Δ' : Ctx} (θ : Subst σ Δ) (hle : Δ.Le Δ') (u v : ℕ)
    (e : Δ'.home = Δ.home) (hU : ModalSys.upOn = true) :
    HEq ((addWS θ hle u v).home hU) (θ.home hU) :=
  Subst.mono_home_self θ hle e hU

theorem addWS_wit_self {Δ Δ' : Ctx} (θ : Subst σ Δ) (hle : Δ.Le Δ') (u v : ℕ) :
    (addWS θ hle u v).wit (.root (.free u)) = .ren (.root (.free v)) := if_pos rfl

theorem addWS_wit_ne {Δ Δ' : Ctx} (θ : Subst σ Δ) (hle : Δ.Le Δ') {u v : ℕ} {y : VarSymb}
    (hy : y ≠ .root (.free u)) : (addWS θ hle u v).wit y = (θ.wit y).mono hle := if_neg hy

/-- A witness of a declared witness root's extension is the root or an old witness. -/
theorem addWit_wit_cases {Γ : Ctx} {u : ℕ} {X Y : VarType} (hfr : Γ.RootFresh (.free u))
    {y : VarSymb} (hy : (Γ.addWit u X).wit y = some Y) :
    (y = .root (.free u) ∧ Y = X) ∨ (y ≠ .root (.free u) ∧ Γ.wit y = some Y) := by
  rcases Ctx.addWit_wit hy with h | h
  · refine .inr ⟨fun he => ?_, h⟩
    subst he
    rw [hfr.wit _ rfl] at h
    cases h
  · exact .inl h

theorem ok_addWS {Γ Δ Δ' : Ctx} {θ : Subst σ Δ} (hθ : Subst.Ok Γ θ) (hle : Δ.Le Δ')
    {u v : ℕ} {X : VarType} (hfr : Γ.RootFresh (.free u))
    (hv : Δ'.wit (.root (.free v)) = some X) :
    Subst.Ok (Γ.addWit u X) (addWS θ hle u v) := by
  refine ⟨fun w U hlp hw => SubE.okRef_mono hle (hθ w U hlp (Ctx.addWit_ty_some hw)),
    fun hO y Y hy => ?_⟩
  rcases addWit_wit_cases hfr hy with ⟨rfl, rfl⟩ | ⟨hne, h⟩
  · rw [addWS_wit_self]
    exact hv
  · rw [addWS_wit_ne θ hle hne]
    exact WitE.okW_mono hle (hθ.wit hO y Y h)

theorem coh_addWS {ι : VarSymb → VarSymb} {Γ Δ Δ' : Ctx} {θ : Subst σ Δ}
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hle : Δ.Le Δ') {u v : ℕ} {X : VarType}
    (hfr : Γ.RootFresh (.free u)) (hv : Δ'.wit (.root (.free v)) = some X)
    (hΓt : ModalSys.Opt = true → Γ.NoTopAt) :
    Subst.Coh (extIdx ι u v) (Γ.addWit u X) (addWS θ hle u v) := by
  have hcm := Subst.coh_mono hc hle
  refine Subst.coh_of (ok_addWS hθ hle hfr hv) (hhome := fun hU => hcm.home hU) ?_
    (fun hO y Y hy p hl _ => ?_)
    (fun hO y Y z hy hyd hz => ?_)
    (fun hO y Y z hy hyd hz hwt => ?_)
    (fun y Y _ hy hv _ => (hΓt (Ctx.witT_spec hy).2.1 y Y (Ctx.addWit_ty_some hv)).elim)
    (fun y Y _ hy hv _ => (hΓt (Ctx.witT_spec hy).2.1 y Y (Ctx.addWit_ty_some hv)).elim)
  · intro w U hlp hw p _
    replace hw := Ctx.addWit_ty_some hw
    have hrt : (w.ext p).rt ≠ .free u := by
      rw [VarSymb.ext_rt]
      exact fun he => by rw [hfr w he] at hw; cases hw
    simp only [extIdx]
    rw [if_neg hrt, show (addWS θ hle u v).ty w = (θ.mono hle).ty w from rfl,
      ← Subst.at_nonproj _ hlp]
    exact hcm.ty w U ((Ctx.ref_nonproj Γ hlp).trans hw) p (by up_free)
  · rcases addWit_wit_cases hfr hy with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · rw [addWS_wit_self]
      change (VarSymb.root (.free v)).ext p = extIdx ι u v ((VarSymb.root (.free u)).ext p)
      simp only [extIdx]
      rw [if_pos (by rw [VarSymb.ext_rt]; rfl), VarSymb.reroot_eq, VarSymb.ext_path]
      rfl
    · rw [addWS_wit_ne θ hle hne] at hl ⊢
      simp only [extIdx]
      rw [if_neg (by rw [VarSymb.ext_rt]; exact wit_rt_ne_of_fresh hfr h)]
      exact hcm.wit hO y Y h p hl (by up_free)
  · rcases addWit_wit_cases hfr hy with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · exact absurd (Ctx.addWit_ty_some hyd) (by rw [hfr _ rfl]; exact nofun)
    · rw [addWS_wit_ne θ hle hne] at hz ⊢
      exact hcm.opened hO y Y z h (Ctx.addWit_ty_some hyd) hz
  · rcases addWit_wit_cases hfr hy with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · exact absurd (Ctx.addWit_ty_some hyd) (by rw [hfr _ rfl]; exact nofun)
    · rw [addWS_wit_ne θ hle hne] at hz hwt
      exact hcm.openedTo hO y Y z h (Ctx.addWit_ty_some hyd) hz hwt

/-- The extension of a substitution similar to the identity is similar to the identity. -/
theorem simId_addWS {Γ : Ctx} {θ : Subst σ Γ} {u : ℕ} {X : VarType}
    (hfr : Γ.RootFresh (.free u)) (h : Subst.Sim Γ θ (Subst.idS σ Γ)) :
    Subst.Sim (Γ.addWit u X) (addWS θ (Ctx.le_addWit hfr X) u u)
      (Subst.idS σ (Γ.addWit u X)) := by
  refine Subst.sim_of (fun w U hlp hw => ?_) fun hO y Y hy => ?_
  · have hs := h w U ((Ctx.ref_nonproj Γ hlp).trans (Ctx.addWit_ty_some hw))
    rw [Subst.at_idS, Subst.at_nonproj θ hlp] at hs
    exact hs.mono (Ctx.le_addWit hfr X)
  · rcases addWit_wit_cases hfr hy with ⟨rfl, rfl⟩ | ⟨hne, h'⟩
    · rw [addWS_wit_self]
      exact .refl _
    · rw [addWS_wit_ne θ _ hne]
      exact (h.wit hO y Y h').mono (Ctx.le_addWit hfr X)

/-- ⭐Going out and back along extended substitutions is the extended composite. -/
theorem sim_addWS {Γ Δ : Ctx} {ι' : VarSymb → VarSymb} {θ : Subst σ Δ} {θ' : Subst σ Γ}
    {θ₃ : Subst σ Γ} (hθ : Subst.Ok Γ θ) (hθ' : Subst.Ok Δ θ') (hc' : Subst.Coh ι' Δ θ')
    {u v : ℕ} {X : VarType} (hu : Γ.RootFresh (.free u)) (hv : Δ.RootFresh (.free v))
    (hΔt : ModalSys.Opt = true → Δ.NoTopAt) (hwv : (Δ.addWit v X).wit (.root (.free v)) = some X)
    (hwu : (Γ.addWit u X).wit (.root (.free u)) = some X)
    (hsim : Subst.Sim Γ θ₃ (θ.comp θ' hθ' hc')) :
    Subst.Sim (Γ.addWit u X) (addWS θ₃ (Ctx.le_addWit hu X) u u)
      ((addWS θ (Ctx.le_addWit hv X) u v).comp (addWS θ' (Ctx.le_addWit hu X) v u)
        (ok_addWS hθ' (Ctx.le_addWit hu X) hv hwu)
        (coh_addWS hθ' hc' (Ctx.le_addWit hu X) hv hwu hΔt)) := by
  have hlu := Ctx.le_addWit hu X
  have hlv := Ctx.le_addWit hv X
  have heq : ∀ (y : VarSymb) (U : VarType), Δ.ref y = some U →
      (addWS θ' hlu v u).at y = (θ'.at y).mono hlu := fun y U _ => by
    rw [← Subst.at_mono]
    exact at_eq_of_agree (p := fun _ => True) (θ₁ := addWS θ' hlu v u) (θ₂ := θ'.mono hlu)
      (fun _ _ => rfl) y trivial
  have hweq : ∀ z Z, Δ.wit z = some Z → (addWS θ' hlu v u).wit z = (θ'.wit z).mono hlu :=
    fun z Z hz => addWS_wit_ne θ' hlu (fun he => by subst he; rw [hv.wit _ rfl] at hz; cases hz)
  refine Subst.sim_of (fun w U hlp hw => ?_) fun hO y Y hy => ?_
  · have hwr : Γ.ref w = some U := (Ctx.ref_nonproj Γ hlp).trans (Ctx.addWit_ty_some hw)
    have hs := hsim w U hwr
    rw [Subst.at_nonproj _ hlp, Subst.at_comp hθ θ' hθ' hc' hwr,
      Subst.at_nonproj θ hlp] at hs
    change SubE.Sim U ((θ₃ w).mono hlu) (SubE.comp (addWS θ' hlu v u) _ _ ((θ w).mono hlv))
    rw [SubE.comp_mono θ' hθ' hc' hlv hlu _ _ _ heq (hθ w U hlp (Ctx.addWit_ty_some hw))]
    exact hs.mono hlu
  · rcases addWit_wit_cases hu hy with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · change WitE.Sim Y ((addWS θ₃ hlu u u).wit _)
        (((addWS θ hlv u v).wit _).comp (addWS θ' hlu v u) _ _)
      rw [addWS_wit_self, addWS_wit_self]
      change WitE.Sim Y (.ren _) ((addWS θ' hlu v u).wit (.root (.free v)))
      rw [addWS_wit_self]
      exact .refl _
    · change WitE.Sim Y ((addWS θ₃ hlu u u).wit y)
        (((addWS θ hlv u v).wit y).comp (addWS θ' hlu v u) _ _)
      rw [addWS_wit_ne _ _ hne, addWS_wit_ne _ _ hne,
        WitE.comp_mono θ' hθ' hc' hO hlv hlu _ _ _ heq hweq (hθ.wit hO y Y h)]
      exact (hsim.wit hO y Y h).mono hlu

variable {Γ Δ : Ctx}

/-- ⭐**A pair extended by a witness declared on each side.** -/
def Pair.addWit (P : Pair σ Γ Δ) {u v : ℕ} {X : VarType}
    (hu : Γ.RootFresh (.free u)) (hv : Δ.RootFresh (.free v))
    (hwu : (Γ.addWit u X).wit (.root (.free u)) = some X)
    (hwv : (Δ.addWit v X).wit (.root (.free v)) = some X)
    (hΓt : ModalSys.Opt = true → Γ.NoTopAt) (hΔt : ModalSys.Opt = true → Δ.NoTopAt) :
    Pair σ (Γ.addWit u X) (Δ.addWit v X) where
  ι := extIdx P.ι u v
  ι' := extIdx P.ι' v u
  ι₃ := extIdx P.ι₃ u u
  θ := addWS P.θ (Ctx.le_addWit hv X) u v
  θ' := addWS P.θ' (Ctx.le_addWit hu X) v u
  θ₃ := addWS P.θ₃ (Ctx.le_addWit hu X) u u
  hθ := ok_addWS P.hθ _ hu hwv
  hc := coh_addWS P.hθ P.hc _ hu hwv hΓt
  hθ' := ok_addWS P.hθ' _ hv hwu
  hc' := coh_addWS P.hθ' P.hc' _ hv hwu hΔt
  hθ₃ := ok_addWS P.hθ₃ _ hu hwu
  hc₃ := coh_addWS P.hθ₃ P.hc₃ _ hu hwu hΓt
  sim := sim_addWS P.hθ P.hθ' P.hc' hu hv hΔt hwv hwu P.sim
  simId := simId_addWS hu P.simId
  simH := fun hU => by
    have h := P.simH hU
    change (match (Γ.addWit u X).home with
      | none => True
      | some G => Subst.SimHomesC G ((addWS P.θ₃ (Ctx.le_addWit hu X) u u).home hU)
          (Subst.compStack (Δ.addWit v X).home
            ((addWS P.θ (Ctx.le_addWit hv X) u v).home hU)
            ((addWS P.θ' (Ctx.le_addWit hu X) v u).home hU)))
    rw [eq_of_heq (addWS_home P.θ₃ (Ctx.le_addWit hu X) u u rfl hU),
      eq_of_heq (addWS_home P.θ (Ctx.le_addWit hv X) u v rfl hU),
      eq_of_heq (addWS_home P.θ' (Ctx.le_addWit hu X) v u rfl hU)]
    exact h
  simIdH := fun hU => by
    have h := P.simIdH hU
    change (match (Γ.addWit u X).home with
      | none => True
      | some G => Subst.SimHomesC G ((addWS P.θ₃ (Ctx.le_addWit hu X) u u).home hU)
          ((Subst.idS σ Γ).home hU))
    rw [eq_of_heq (addWS_home P.θ₃ (Ctx.le_addWit hu X) u u rfl hU)]
    exact h

/-- With arrow witnesses (`Opt` on, `keepOpt` off) a witness declared at a fresh root is a
    witness there. -/
theorem addWit_wit_self (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) {Γ : Ctx}
    {u : ℕ} (hfr : Γ.RootFresh (.free u)) (X : VarType) :
    (Γ.addWit u X).wit (.root (.free u)) = some X :=
  Ctx.addWit_wit_of hO hk hfr

/-- Declaring a witness declares no identity reading. -/
theorem noTopAt_addWit {Γ : Ctx} (u : ℕ) (X : VarType) (h : ModalSys.Opt = true → Γ.NoTopAt) :
    ModalSys.Opt = true → (Γ.addWit u X).NoTopAt :=
  fun hO w T hv => h hO w T (Ctx.addWit_ty_some hv)

/-- ⭐**A chain extended by a declared witness**: extend every link.  The endpoints' names are
    given; each intermediate context uses its own presentation's fresh name. -/
def Chain.addWit (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) (X : VarType) :
    {Γ Δ : Ctx} → (C : Chain σ Γ Δ) → (u v : ℕ) →
    Γ.RootFresh (.free u) → Δ.RootFresh (.free v) → (ModalSys.Opt = true → Γ.NoTopAt) →
    C.TgtNTA → Chain σ (Γ.addWit u X) (Δ.addWit v X)
  | _, _, .nil hΓ, _, _, hu, hv, hΓt, _ =>
      letI := hΓ
      .cons (hΓ.witAt _ hu _)
        ((Pair.id _).addWit hu hv (addWit_wit_self hO hk hu X) (addWit_wit_self hO hk hv X) hΓt hΓt)
        (.nil (hΓ.witAt _ hv _))
  | _, _, .cons hΓ P C, _, v, hu, hv, hΓt, hC =>
      letI := hΓ
      letI := C.srcPresented
      .cons (hΓ.witAt _ hu _)
        (P.addWit hu (Ctx.Presented.fresh_bound (Ctx.Presented.bound _) le_rfl)
          (addWit_wit_self hO hk hu X)
          (addWit_wit_self hO hk (Ctx.Presented.fresh_bound (Ctx.Presented.bound _) le_rfl) X)
          hΓt hC.1)
        (C.addWit hO hk X (Ctx.Presented.bound _) v
          (Ctx.Presented.fresh_bound (Ctx.Presented.bound _) le_rfl) hv hC.1 hC.2)

/-- The extended chain's targets still declare no identity reading. -/
theorem Chain.tgtNTA_addWit (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false)
    (X : VarType) :
    ∀ {Γ Δ : Ctx} (C : Chain σ Γ Δ) (u v : ℕ) (hu : Γ.RootFresh (.free u))
      (hv : Δ.RootFresh (.free v)) (hΓt : ModalSys.Opt = true → Γ.NoTopAt) (hC : C.TgtNTA),
      (C.addWit hO hk X u v hu hv hΓt hC).TgtNTA
  | _, _, .nil _, _, _, _, _, hΓt, _ =>
      ⟨noTopAt_addWit _ X hΓt, noTopAt_addWit _ X hΓt⟩
  | _, _, .cons _ _ C, _, v, _, hv, _, hC =>
      ⟨noTopAt_addWit _ X hC.1, Chain.tgtNTA_addWit hO hk X C _ v _ hv hC.1 hC.2⟩

end BArrow

end V12M
