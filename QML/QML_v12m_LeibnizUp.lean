import QML.QML_v12m_LeibnizHRel
import QML.QML_v12m_UpComm
import QML.QML_v12m_SubstAddWit
import QML.QML_v12m_ProofSubst

/-!
# QML v12m — Leibniz along `≡` through `⇑`: the hypotheses one level out (docs §12.79)

`Proof.substEqH` carries a list `E` of hypotheses relating two substitutions.  Through `⇑` the
substitutions are read one level out (`Subst.up`), and so must the hypotheses be: `E^`, the
`⇑`-formulas of `E` read off as `boxConjs` reads boxes (`WFF.upConjs`):
* `⇑χ` gives `χ`;
* `□c`, for up-local `c`, gives the conjuncts of `ret c`: B's transfer (`B_up`, B1) carries what
  holds at every successor back to the home, which is one of them.

Every member of `E^` holds through `⇑` from `E` (`Proof.upConjAll`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

/-- ⭐**`ret χ`**, B1's reading back of a `□`-view formula in `⇑`'s view, exactly as `B_up`
    states it. -/
abbrev WFF.retB {σ : Signature} {Γ : Ctx} [Γ.NoSlots] (hU : ModalSys.upOn = true)
    (χ : WFF σ Γ.boxIn 0) : WFF σ Γ.up 0 :=
  WFF.subst (Subst.retIdx Γ) (Subst.retS Γ.up)
    (Subst.ok_retS_box hU (ModalSys.noFour_of_upOn hU))
    (Subst.coh_retS_box hU (ModalSys.noFour_of_upOn hU) (Ctx.NoSlots.upFreshH (Γ := Γ) hU).self)
    Ctx.NoSlots.slots (Ctx.slotsFrom_up' hU) χ

/-! ## `≡` reads no home -/

section UpLocal

variable {σ : Signature}

/-- ⭐**`≡` is up-local**: it has no `⇑`. -/
theorem WFF.upReach_eqH (hO : ModalSys.Opt = true) : {Γ : Ctx} → {d : ℕ} → (T : VarType) →
    {a b : Ann T} → (t : Term σ Γ T a) → (s : Term σ Γ T b) →
    (eqH hO T t s : WFF σ Γ d).upReach = 0
  | _, _, .Var, .var, .var, t, s => by rw [eqH_Var]; rfl
  | _, _, .VTypeOne, _, _, _, _ => rfl
  | _, _, .VTypeProd A B, .prod _ _, .prod _ _, .pair t₁ t₂, .pair s₁ s₂ => by
      change max (eqH hO A t₁ s₁ : WFF σ _ _).upReach (eqH hO B t₂ s₂ : WFF σ _ _).upReach = 0
      rw [WFF.upReach_eqH hO A, WFF.upReach_eqH hO B]
      rfl
  | _, _, .VTypeBox A, .box _, .box _, .boxtm t, .boxtm s => by
      change (eqH hO A t s : WFF σ _ _).upReach - 1 = 0
      rw [WFF.upReach_eqH hO A]
  | _, _, .VTypeDia A, .dia x _, .dia x' _, .diatm _ hx t, .diatm _ hx' s => by
      by_cases hk : ModalSys.keepOpt = true
      · rw [eqH_diaT hO hk hx hx' t s]
        simp only [WFF.upReach]
        rw [WFF.upReach_eqH hO A]
        rfl
      · rw [eqH_dia hO hx hx' t s (Bool.eq_false_iff.mpr hk)]
        simp only [WFF.upReach]
        rw [WFF.upReach_eqH hO A]
        rfl

/-- Every atom `t ≡ s` gives is up-local. -/
theorem WFF.upReach_eqHSat (hO : ModalSys.Opt = true) : {Γ : Ctx} → (T : VarType) →
    {a b : Ann T} → (t : Term σ Γ T a) → (s : Term σ Γ T b) →
    ∀ c ∈ eqHSat hO T t s, c.upReach = 0
  | _, .VTypeProd A B, .prod _ _, .prod _ _, .pair t₁ t₂, .pair s₁ s₂, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · exact WFF.upReach_eqHSat hO A t₁ s₁ c hc
      · exact WFF.upReach_eqHSat hO B t₂ s₂ c hc
  | Γ, .VTypeBox A, .box _, .box _, .boxtm t, .boxtm s, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        change c₀.upReach - 1 = 0
        rw [WFF.upReach_eqHSat hO A t s c₀ hc₀]
      · by_cases hT : ModalSys.T = true
        · rw [dif_pos hT] at hc
          exact WFF.upReach_eqHSat hO A _ _ c hc
        · rw [dif_neg hT] at hc
          cases hc
  | _, .Var, .var, .var, t, s, c, hc => by
      rw [List.mem_singleton.mp hc]
      exact WFF.upReach_eqH hO .Var t s
  | _, .VTypeOne, _, _, t, s, c, hc => by
      rw [List.mem_singleton.mp hc]
      exact WFF.upReach_eqH hO .VTypeOne t s
  | _, .VTypeDia A, _, _, t, s, c, hc => by
      rw [List.mem_singleton.mp hc]
      exact WFF.upReach_eqH hO (.VTypeDia A) t s

theorem WFF.upReach_witEq {d : ℕ} (hO : ModalSys.Opt = true) {Γ : Ctx} (X : VarType)
    {z z' : VarSymb} (hz : ∃ Z, Γ.wit z = some Z) (hz' : ∃ Z, Γ.wit z' = some Z) {a b : Ann X}
    (c : Term σ (Γ.optIn z) X a) (c' : Term σ (Γ.optIn z') X b) :
    (witEq hO X hz hz' c c' : WFF σ Γ d).upReach = 0 := by
  simp only [WFF.upReach]
  rw [WFF.upReach_eqH hO X]
  rfl

theorem WFF.upReach_witNone {d : ℕ} (hO : ModalSys.Opt = true) {Γ : Ctx} {z : VarSymb}
    (hz : ∃ Z, Γ.wit z = some Z) : (witNone hO hz : WFF σ Γ d).upReach = 0 := rfl

theorem WFF.upReach_witIs {d : ℕ} (hO : ModalSys.Opt = true) {Γ : Ctx} (X : VarType)
    {z : VarSymb} (hz : ∃ Z, Γ.wit z = some Z) {a b : Ann X} (c : Term σ (Γ.optIn z) X a)
    (t : Term σ Γ X b) : (witIs hO X hz c t : WFF σ Γ d).upReach = 0 :=
  WFF.upReach_eqH hO X _ _

end UpLocal

/-- `ret` of an up-local formula, and nothing otherwise. -/
def WFF.retUL {σ : Signature} {Γ : Ctx} [Γ.NoSlots] (hU : ModalSys.upOn = true)
    (c : WFF σ Γ.boxIn 0) : Option (WFF σ Γ.up 0) :=
  if c.upReach = 0 then some (WFF.retB hU c) else none

/-- ⭐**The hypotheses one level out** (docs §12.79): `⇑χ` gives `χ`, `□ψ` gives `ret c` for each
    up-local conjunct `c` of `ψ` (as `boxConjs` gives the conjuncts), anything else nothing. -/
def WFF.upConjs {σ : Signature} {Γ : Ctx} [Γ.NoSlots] (hU : ModalSys.upOn = true) :
    WFF σ Γ 0 → List (WFF σ Γ.up 0)
  | .up _ _ χ => [χ]
  | .box ψ => ψ.conjuncts.filterMap (WFF.retUL hU)
  | _ => []

theorem WFF.retB_mem_upConjs {σ : Signature} {Γ : Ctx} [Γ.NoSlots]
    (hU : ModalSys.upOn = true) {ψ c : WFF σ Γ.boxIn 0} (hc : c ∈ ψ.conjuncts)
    (hr : c.upReach = 0) : WFF.retB hU c ∈ (WFF.box ψ).upConjs hU :=
  List.mem_filterMap.mpr ⟨c, hc, if_pos hr⟩

namespace Proof

variable {σ : Signature} {Γ : Ctx}

/-- `ret` of the up-local ones among proved boxes, by `B_up`. -/
def retConj [Γ.NoSlots] (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true)
    {M : List (WFF σ Γ 0)} {c : WFF σ Γ.up 0} :
    (L : List (WFF σ Γ.boxIn 0)) → (∀ c₀ ∈ L, Proof σ Γ M (.box c₀)) →
    c ∈ L.filterMap (WFF.retUL hU) → Proof σ Γ M (.up hU hh c)
  | [], _, h => absurd h List.not_mem_nil
  | c₀ :: L, p, h =>
      if hc : c₀.upReach = 0 ∧ WFF.retB hU c₀ = c then
        Proof.conv (congrArg (WFF.up hU hh) hc.2)
          (Proof.B_up hU (ModalSys.noT_of_upOn hU) (ModalSys.noFour_of_upOn hU) hh hc.1
            (p c₀ List.mem_cons_self))
      else retConj hU hh L (fun c₁ h₁ => p c₁ (List.mem_cons_of_mem _ h₁)) (by
        rw [List.filterMap_cons] at h
        unfold WFF.retUL at h
        by_cases hr : c₀.upReach = 0
        · rw [if_pos hr] at h
          rcases List.mem_cons.mp h with h | h
          · exact absurd ⟨hr, h.symm⟩ hc
          · exact h
        · rwa [if_neg hr] at h)

/-- ⭐Each hypothesis one level out holds through `⇑`: by lookup, or by `B_up` on a conjunct. -/
def upConj [Γ.NoSlots] (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true)
    {c : WFF σ Γ.up 0} : (a : WFF σ Γ 0) → c ∈ a.upConjs hU → Proof σ Γ [a] (.up hU hh c)
  | .up _ _ χ, h => by
      have hc : c = χ := List.mem_singleton.mp h
      subst hc
      exact Proof.ax _
  | .box ψ, h =>
      retConj hU hh ψ.conjuncts (fun _ h₀ => Proof.box_mono (Proof.conjunct ψ h₀)) h
  | .atom _, h | .eq _ _, h | .top, h | .bot, h | .and _ _, h | .or _ _, h | .imp _ _, h
  | .all _ _, h | .ex _ _, h | .dia _ _ _, h | .here _ _ _ _, h | .back _ _ _ _, h
  | .retS _ _ _ _, h | .retxS _ _ _ _ _ _, h | .link _ _ _ _, h | .linkx _ _ _ _ _ _, h
  | .optx _ _ _ _ _, h => absurd h List.not_mem_nil

/-- ⭐**The hypotheses prove every hypothesis one level out, through `⇑`.** -/
def upConjAll [Γ.NoSlots] (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true) :
    (E : List (WFF σ Γ 0)) → {c : WFF σ Γ.up 0} →
    c ∈ E.flatMap (WFF.upConjs hU) → Proof σ Γ E (.up hU hh c)
  | [], _, h => absurd h List.not_mem_nil
  | a :: E, c, h =>
      if ha : c ∈ a.upConjs hU then Proof.weakenTail E (Proof.upConj hU hh a ha)
      else Proof.weak a (upConjAll hU hh E ((List.mem_append.mp h).resolve_left ha))

/-- ⭐**`⇑`'s step for a list of hypotheses**: what follows from the hypotheses one level out
    holds through `⇑` from the hypotheses themselves. -/
def upStep [Γ.NoSlots] (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true)
    {E : List (WFF σ Γ 0)} {ψ₁ ψ₂ : WFF σ Γ.up 0}
    (p : Proof σ Γ.up (ψ₁ :: E.flatMap (WFF.upConjs hU)) ψ₂) :
    Proof σ Γ (.up hU hh ψ₁ :: E) (.up hU hh ψ₂) :=
  Proof.dischargeAll (Proof.up_K hU hh p)
    (.cons (Proof.lookup List.mem_cons_self)
      (Proofs.ofMap (WFF.up hU hh) _ fun _ hc =>
        Proof.weak _ (upConjAll hU hh E hc)))

end Proof

/-! ## `≡` entries moved along a substitution (docs §12.79, L2) -/

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- On the view of a witness `z` that goes to a witness, `θ`'s view is `θ` weakened. -/
theorem simT_optIn_one {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hc : Coh ι Γ θ)
    (hO : ModalSys.Opt = true) {z : VarSymb} {Z : VarType} (hz : Γ.wit z = some Z)
    (hw : (θ.wit z).isWit = true) :
    SimT Γ (θ.optIn z (ι z)) (θ.mono (Ctx.le_optIn Δ (ι z))) := by
  have hι : (θ.wit z).idxAlong [] = ι z := hc.wit hO z Z hz [] (WitE.lands_nil hw) (by up_free)
  refine simT_of fun v T _ hv => ?_
  by_cases hvz : v = .step z .dia
  · subst hvz
    rcases Γ.wit_dia z Z hz with h | h
    · rw [h] at hv
      cases hv
    · rw [h] at hv
      cases hv
      rw [optIn_content, ← hc.opened hO z Z (ι z) hz h hι]
      exact .refl _
  · rw [optIn_ne _ _ hvz]
    exact .refl _

end Subst

section Moved

variable {σ : Signature} {ι : VarSymb → VarSymb}

/-- Substitution commutes with `witNone` where the witness goes to a witness. -/
theorem WFF.subst_witNone (hO : ModalSys.Opt = true) {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d')
    {z : VarSymb} (hz : ∃ Z, Γ.wit z = some Z) (hw : (θ.wit z).isWit = true)
    (hy : ∃ Y, Δ.wit (ι z) = some Y) :
    WFF.subst ι θ hθ hc hΓ hΔ (witNone hO hz : WFF σ Γ d) = witNone hO hy := by
  change WFF.imp (WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .arrow z hz .top)) .bot = _
  rw [WFF.subst_optx_wit _ _ _ _ _ _ hO z hz .top hw]
  rfl

/-- Substitution commutes with `witIs` where the witness goes to a witness. -/
theorem WFF.subst_witIs (hO : ModalSys.Opt = true) {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d')
    (X : VarType) {z : VarSymb} {Z : VarType} (hz : Γ.wit z = some Z)
    (hw : (θ.wit z).isWit = true) {a b : Ann X} (c : Term σ (Γ.optIn z) X a)
    (t : Term σ Γ X b) (hθz : Subst.Ok (Γ.optIn z) (θ.optIn z (ι z)))
    (hcz : Subst.Coh ι (Γ.optIn z) (θ.optIn z (ι z))) (hy : ∃ Y, Δ.wit (ι z) = some Y) :
    WFF.subst ι θ hθ hc hΓ hΔ (witIs hO X ⟨Z, hz⟩ c t : WFF σ Γ d) =
      witIs hO X hy (Term.subst ι (θ.optIn z (ι z)) hθz hcz c) (Term.subst ι θ hθ hc t) := by
  change WFF.subst ι θ hθ hc hΓ hΔ
    (.optx hO .arrow z ⟨Z, hz⟩ (eqH hO X c (Term.mono (Ctx.le_optIn Γ z) t))) = _
  rw [WFF.subst_optx_wit _ _ _ _ _ _ hO z _ _ hw, WFF.subst_eqH, Term.subst_mono,
    Term.subst_congr_eq _ _ _ (Subst.ok_mono hθ (Ctx.le_optIn _ (ι z))) _
      (Subst.coh_mono hc (Ctx.le_optIn _ (ι z))) (Subst.simT_optIn_one hc hO hz hw) t,
    ← Term.mono_subst _ _ hθ hc]

/-- ⭐**Substitution commutes with `eqHSat`** (T off: no collapsed reading). -/
theorem eqHSat_subst (hO : ModalSys.Opt = true) (hT : ModalSys.T = false) :
    {Γ Δ : Ctx} → (θ : Subst σ Δ) → (hθ : Subst.Ok Γ θ) → (hc : Subst.Coh ι Γ θ) →
    (hΓ : Γ.SlotsFrom 0) → (hΔ : Δ.SlotsFrom 0) → (T : VarType) → {a b : Ann T} →
    (t : Term σ Γ T a) → (s : Term σ Γ T b) →
    (eqHSat hO T t s).map (WFF.subst ι θ hθ hc hΓ hΔ) =
      eqHSat hO T (Term.subst ι θ hθ hc t) (Term.subst ι θ hθ hc s)
  | _, _, θ, hθ, hc, hΓ, hΔ, .VTypeProd A B, .prod _ _, .prod _ _, .pair t₁ t₂, .pair s₁ s₂ => by
      change (eqHSat hO A t₁ s₁ ++ eqHSat hO B t₂ s₂).map _ =
        eqHSat hO A (Term.subst ι θ hθ hc t₁) (Term.subst ι θ hθ hc s₁) ++
          eqHSat hO B (Term.subst ι θ hθ hc t₂) (Term.subst ι θ hθ hc s₂)
      rw [List.map_append, eqHSat_subst hO hT θ hθ hc hΓ hΔ A,
        eqHSat_subst hO hT θ hθ hc hΓ hΔ B]
  | Γ, Δ, θ, hθ, hc, hΓ, hΔ, .VTypeBox A, .box _, .box _, .boxtm t, .boxtm s => by
      have hT' : ¬ ModalSys.T = true := by rw [hT]; decide
      change ((eqHSat hO A t s).map (fun c => WFF.box (Γ := Γ) c) ++
          (if hT : ModalSys.T = true then
            eqHSat hO A (Term.collapse (Ctx.collapses_boxIn_self hT Γ) t)
              (Term.collapse (Ctx.collapses_boxIn_self hT Γ) s) else [])).map _ =
        (eqHSat hO A (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) t)
            (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) s)).map
            (fun c => WFF.box (Γ := Δ) c) ++
          (if hT : ModalSys.T = true then
            eqHSat hO A (Term.collapse (Ctx.collapses_boxIn_self hT Δ)
                (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) t))
              (Term.collapse (Ctx.collapses_boxIn_self hT Δ)
                (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) s)) else [])
      rw [dif_neg hT', dif_neg hT', List.append_nil, List.append_nil, List.map_map,
        ← eqHSat_subst hO hT θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn A t s,
        List.map_map]
      rfl
  | _, _, θ, hθ, hc, hΓ, hΔ, .Var, .var, .var, t, s => by
      change [WFF.subst ι θ hθ hc hΓ hΔ (eqH hO .Var t s)] =
        [eqH hO .Var (Term.subst ι θ hθ hc t) (Term.subst ι θ hθ hc s)]
      rw [WFF.subst_eqH]
  | _, _, θ, hθ, hc, hΓ, hΔ, .VTypeOne, _, _, t, s => by
      change [WFF.subst ι θ hθ hc hΓ hΔ (eqH hO .VTypeOne t s)] =
        [eqH hO .VTypeOne (Term.subst ι θ hθ hc t) (Term.subst ι θ hθ hc s)]
      rw [WFF.subst_eqH]
  | _, _, θ, hθ, hc, hΓ, hΔ, .VTypeDia A, _, _, t, s => by
      change [WFF.subst ι θ hθ hc hΓ hΔ (eqH hO (.VTypeDia A) t s)] =
        [eqH hO (.VTypeDia A) (Term.subst ι θ hθ hc t) (Term.subst ι θ hθ hc s)]
      rw [WFF.subst_eqH]

variable {hO : ModalSys.Opt = true} {Δ₁ Δ₂ : Ctx} (θ : Subst σ Δ₂) (hθ : Subst.Ok Δ₁ θ)
  (hc : Subst.Coh ι Δ₁ θ) (h₁ : Δ₁.SlotsFrom 0) (h₂ : Δ₂.SlotsFrom 0)

/-- ⭐**`≡` entries moved along a substitution** (T off): where every up-local hypothesis goes to
    one (the hypotheses `≡` uses are up-local). -/
theorem SubE.EqH.comp (hT : ModalSys.T = false) {E : List (WFF σ Δ₁ 0)}
    {E' : List (WFF σ Δ₂ 0)}
    (hE : ∀ φ ∈ E, φ.upReach = 0 → WFF.subst ι θ hθ hc h₁ h₂ φ ∈ E') {T : VarType}
    {e₁ e₂ : SubE σ Δ₁} (h : SubE.EqH hO E T e₁ e₂) :
    e₁.OkRef T → e₂.OkRef T → SubE.EqH hO E' T (e₁.comp θ hθ hc) (e₂.comp θ hθ hc) := by
  induction h with
  | same e => exact fun _ _ => .same _
  | @prod A B e e' _ _ ih₁ ih₂ =>
      intro he he'
      refine .prod ?_ ?_
      · rw [SubE.proj_comp θ hθ hc he rfl rfl, SubE.proj_comp θ hθ hc he' rfl rfl]
        exact ih₁ (SubE.okRef_proj he rfl rfl) (SubE.okRef_proj he' rfl rfl)
      · rw [SubE.proj_comp θ hθ hc he rfl rfl, SubE.proj_comp θ hθ hc he' rfl rfl]
        exact ih₂ (SubE.okRef_proj he rfl rfl) (SubE.okRef_proj he' rfl rfl)
  | @box A a b t s hm _ _ =>
      intro _ _
      refine .box (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) t)
        (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) s) (fun c hc' => ?_)
        (fun hT' => absurd hT' (by rw [hT]; decide))
      rw [← eqHSat_subst hO hT θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) h₁.boxIn h₂.boxIn
        A t s] at hc'
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
      exact hE _ (hm c₀ hc₀) (by
        change c₀.upReach - 1 = 0
        rw [WFF.upReach_eqHSat hO A t s c₀ hc₀])
  | mem t s hT' hm =>
      intro _ _
      refine .mem _ _ hT' ?_
      have := hE _ hm (WFF.upReach_eqH hO _ t s)
      rwa [WFF.subst_eqH] at this

/-- ⭐**Witness `≡` entries moved along a substitution** that sends the witnesses to
    witnesses. -/
theorem WitE.EqH.comp (hw : ∀ z Z, Δ₁.wit z = some Z → (θ.wit z).isWit = true)
    {E : List (WFF σ Δ₁ 0)} {E' : List (WFF σ Δ₂ 0)}
    (hE : ∀ φ ∈ E, φ.upReach = 0 → WFF.subst ι θ hθ hc h₁ h₂ φ ∈ E') {X : VarType}
    {w₁ w₂ : WitE σ Δ₁}
    (h : WitE.EqH hO E X w₁ w₂) : WitE.EqH hO E' X (w₁.comp θ hθ hc) (w₂.comp θ hθ hc) := by
  have hok : ∀ {z Z}, (hz : Δ₁.wit z = some Z) → Subst.Ok (Δ₁.optIn z) (θ.optIn z (ι z)) :=
    fun {z Z} hz => Subst.ok_optIn hθ hO hz
      (hc.wit hO z Z hz [] (WitE.lands_nil (hw z Z hz)) (by up_free)) (hw z Z hz)
  have hcoh : ∀ {z Z}, (hz : Δ₁.wit z = some Z) → Subst.Coh ι (Δ₁.optIn z) (θ.optIn z (ι z)) :=
    fun {z Z} hz => Subst.coh_optIn hθ hc hO hz (hw z Z hz)
  have hy : ∀ {z Z}, Δ₁.wit z = some Z → ∃ Y, Δ₂.wit (ι z) = some Y :=
    fun {z Z} hz => WitE.wit_of (hθ.wit hO z Z hz) (hw z Z hz)
      (hc.wit hO z Z hz [] (WitE.lands_nil (hw z Z hz)) (by up_free))
  cases h with
  | same w => exact .same _
  | mem hz hz' c c' hm =>
      obtain ⟨Z, hz⟩ := hz
      obtain ⟨Z', hz'⟩ := hz'
      rw [WitE.comp_tm θ hθ hc hO hz c (hw _ Z hz), WitE.comp_tm θ hθ hc hO hz' c' (hw _ Z' hz')]
      refine .mem (hy hz) (hy hz') _ _ ?_
      have := hE _ hm (WFF.upReach_witEq hO X _ _ c c')
      rwa [WFF.subst_witEq hO θ hθ hc h₁ h₂ X hz hz' (hw _ Z hz) (hw _ Z' hz') c c' rfl rfl
        (hok hz) (hcoh hz) (hok hz') (hcoh hz') (hy hz) (hy hz')] at this
  | none hz c hm =>
      obtain ⟨Z, hz⟩ := hz
      rw [WitE.comp_tm θ hθ hc hO hz c (hw _ Z hz)]
      refine .none (hy hz) _ ?_
      have := hE _ hm (WFF.upReach_witNone hO _)
      rwa [WFF.subst_witNone hO θ hθ hc h₁ h₂ ⟨Z, hz⟩ (hw _ Z hz) (hy hz)] at this
  | val hz c t hm =>
      obtain ⟨Z, hz⟩ := hz
      rw [WitE.comp_tm θ hθ hc hO hz c (hw _ Z hz)]
      refine .val (hy hz) _ (Term.subst ι θ hθ hc t) ?_
      have := hE _ hm (WFF.upReach_witIs hO X _ c t)
      rwa [WFF.subst_witIs hO θ hθ hc h₁ h₂ X hz (hw _ Z hz) c t (hok hz) (hcoh hz)
        (hy hz)] at this

end Moved

/-! ## The back entries (docs §12.79, L3) -/

section Back

variable {σ : Signature} {hO : ModalSys.Opt = true} {Δ : Ctx} [Δ.NoSlots]
  (hU : ModalSys.upOn = true)

/-- `□` and then `ret` is B's back image. -/
theorem SubE.unbox_comp_retS : ∀ {e : SubE σ Δ} {A : VarType}, e.OkRef (.VTypeBox A) →
    e.unbox.comp (Subst.retS Δ.up) (Subst.ok_retS_box hU (ModalSys.noFour_of_upOn hU))
        (Subst.coh_retS_box hU (ModalSys.noFour_of_upOn hU)
          (Ctx.NoSlots.upFreshH (Γ := Δ) hU).self) =
      e.backUp hU (ModalSys.noFour_of_upOn hU) (Ctx.NoSlots.upFreshH (Γ := Δ) hU).self
  | .ren w, _, _ => by
      have hk : ModalSys.keepOnly = false := by
        simp [ModalSys.keepOnly, ModalSys.noFour_of_upOn hU]
      change (SubE.ren w.inner).comp _ _ _ = _
      rw [VarSymb.inner_box hk]
      rfl
  | .tm (.boxtm _), _, _ => rfl
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.diatm _ _ _), _, he => nomatch he
  | .hide, _, he => he.elim

/-- Every up-local conjunct under a box of the hypotheses goes, by `ret`, to a hypothesis one
    level out. -/
theorem WFF.retB_mem_flatMap {E : List (WFF σ Δ 0)} :
    ∀ φ ∈ E.flatMap WFF.boxConjs, φ.upReach = 0 →
      WFF.retB hU φ ∈ E.flatMap (WFF.upConjs hU) := by
  intro φ hφ hr
  obtain ⟨a, ha, hφa⟩ := List.mem_flatMap.mp hφ
  refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
  match a, hφa with
  | .box ψ, hφa =>
      have hc : φ ∈ ψ.conjuncts := by
        rcases List.mem_append.mp hφa with h | h
        · exact h
        · rw [dif_neg (by rw [ModalSys.noFour_of_upOn hU]; decide)] at h
          cases h
      exact WFF.retB_mem_upConjs hU hc hr

/-- ⭐**The Back lemma, necessary objects**: `≡` entries at `□A` have `≡` back images, from the
    hypotheses one level out (B1, `B_up`). -/
theorem SubE.EqH.backUp {E : List (WFF σ Δ 0)} {A : VarType} {e₁ e₂ : SubE σ Δ}
    (h : SubE.EqH hO E (.VTypeBox A) e₁ e₂) (he₁ : e₁.OkRef (.VTypeBox A))
    (he₂ : e₂.OkRef (.VTypeBox A)) :
    SubE.EqH hO (E.flatMap (WFF.upConjs hU)) A
      (e₁.backUp hU (ModalSys.noFour_of_upOn hU) (Ctx.NoSlots.upFreshH (Γ := Δ) hU).self)
      (e₂.backUp hU (ModalSys.noFour_of_upOn hU) (Ctx.NoSlots.upFreshH (Γ := Δ) hU).self) := by
  rw [← SubE.unbox_comp_retS hU he₁, ← SubE.unbox_comp_retS hU he₂]
  exact SubE.EqH.comp _ _ _ Ctx.NoSlots.slots (Ctx.slotsFrom_up' hU) (ModalSys.noT_of_upOn hU)
    (WFF.retB_mem_flatMap hU) h.unbox (SubE.okRef_unbox he₁) (SubE.okRef_unbox he₂)

/-- ⭐**The Back lemma, possible objects**: `≡` entries at `◇X` have `≡` back witnesses. -/
theorem SubE.EqH.toBackWit {E : List (WFF σ Δ 0)} {X : VarType} {e₁ e₂ : SubE σ Δ}
    (h : SubE.EqH hO E (.VTypeDia X) e₁ e₂) (he₁ : e₁.OkRef (.VTypeDia X))
    (he₂ : e₂.OkRef (.VTypeDia X)) :
    WitE.EqH hO (E.flatMap (WFF.upConjs hU)) X
      (e₁.toBackWit hU (ModalSys.noFour_of_upOn hU) (Ctx.NoSlots.upFreshH (Γ := Δ) hU).self)
      (e₂.toBackWit hU (ModalSys.noFour_of_upOn hU) (Ctx.NoSlots.upFreshH (Γ := Δ) hU).self) := by
  rw [← SubE.comp_retS_toWit hU (ModalSys.noFour_of_upOn hU) _ hO he₁,
    ← SubE.comp_retS_toWit hU (ModalSys.noFour_of_upOn hU) _ hO he₂]
  exact WitE.EqH.comp _ _ _ Ctx.NoSlots.slots (Ctx.slotsFrom_up' hU) (fun _ _ _ => rfl)
    (WFF.retB_mem_flatMap hU) h.toWit

end Back

/-! ## The homes' relation (docs §12.79, L4) -/

theorem VarSymb.lastProj_upShift : ∀ v : VarSymb, v.upShift.lastProj = v.lastProj
  | .root _ => rfl
  | .step _ s => Step.isStruct_upShift s

namespace Subst

variable {σ : Signature}

/-- ⭐**`shiftS` with the identity's homes**: a home's formula one level out, `⇑`s and all.
    `homeShift Γ` is the one at `Γ.boxIn.up`. -/
def shiftH (X : Ctx) : Subst σ X where
  ty v := .ren v.upShift
  wit y := .ren y.upShift
  home _ := SubstStack.id σ X.home

theorem ok_shiftH {H X : Ctx} (h : ShiftFits H X) : Ok H (shiftH (σ := σ) X) :=
  ⟨(ok_shiftS h).ty, (ok_shiftS h).wit⟩

theorem coh_shiftH {H X : Ctx} (h : ShiftFits H X) (hh : X.home = H.home) :
    Coh VarSymb.upShift H (shiftH (σ := σ) X) :=
  ⟨CohL.congr (θ := shiftS X) rfl rfl (cohL_shiftS h), homesFit_id hh fun _ => by
    change HEq (SubstStack.id σ X.home) _
    rw [hh]⟩

theorem shiftH_at {X : Ctx} (w : VarSymb) : (shiftH (σ := σ) X).at w = .ren w.upShift :=
  (congrFun (at_congr (θ := shiftH X) (θ' := shiftS X) rfl) w).trans (at_shiftS w)

theorem homeShift_eq_shiftH (Γ : Ctx) : homeShift (σ := σ) Γ = shiftH Γ.boxIn.up := rfl

end Subst

section ShiftH

variable {σ : Signature}

/-- An entry pushed through `shiftH` is the entry one level out. -/
theorem SubE.comp_shiftH {H X : Ctx} (h : Subst.ShiftFits H X) (hh : X.home = H.home) :
    ∀ e : SubE σ H, e.comp (Subst.shiftH X) (Subst.ok_shiftH h) (Subst.coh_shiftH h hh) =
      e.upShiftE h
  | .hide => rfl
  | .ren w => Subst.shiftH_at w
  | .tm s => SubE.tm_eq_of_sig (Term.subst_congr _ _ _ _ _ _
      (fun v _ _ => by rw [Subst.at_congr (θ := Subst.shiftH X) (θ' := Subst.shiftS _) rfl]
                       exact .refl _) s)

theorem WitE.comp_shiftH (hO : ModalSys.Opt = true) {H X : Ctx} (h : Subst.ShiftFits H X)
    (hh : X.home = H.home) :
    ∀ {w : WitE σ H} {Y : VarType}, w.OkW Y →
      w.comp (Subst.shiftH X) (Subst.ok_shiftH h) (Subst.coh_shiftH h hh) = w.upShiftW h
  | .hide, _, _ => rfl
  | .absent, _, _ => rfl
  | .ren _, _, _ => rfl
  | .val t, _, _ => WitE.val_eq_of_sig (Term.subst_congr _ _ _ _ _ _
      (fun v _ _ => by rw [Subst.at_congr (θ := Subst.shiftH X) (θ' := Subst.shiftS _) rfl]
                       exact .refl _) t)
  | .tm z b, _, he => by
      obtain ⟨Z, hZ⟩ := he.1
      rw [WitE.comp_tm _ (Subst.ok_shiftH h) (Subst.coh_shiftH h hh) hO hZ b rfl]
      have hty : ((Subst.shiftH (σ := σ) X).optIn z z.upShift).ty =
          (Subst.shiftS (σ := σ) (X.optIn z.upShift)).ty := by
        funext v
        by_cases hv : v = .step z .dia
        · subst hv
          rw [Subst.optIn_content]
          rfl
        · rw [Subst.optIn_ne _ _ hv]
          rfl
      exact WitE.tm_eq_of_sig (Term.subst_congr _ _ _ _ _ _
        (fun v _ _ => by rw [Subst.at_congr hty]; exact .refl _) b)

/-- An opened witness one level out is its witness entry one level out, at a coherent level. -/
theorem Subst.witOpened_eq_upShiftW {H Δ' : Ctx} (hS : Subst.ShiftFits H Δ')
    {l : SubstLevel σ H} {G : Ctx} {ι' : VarSymb → VarSymb} (hl : Subst.Ok G l.toSubstA)
    (hlc : Subst.CohL ι' G l.toSubstA) (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
    (hy : G.wit y = some X) (hyd : G (.step y .dia) = some X) :
    Subst.witOpened hS l y = (l.wit y).upShiftW hS := by
  have hop : (l.ty (.step y .dia)).mono (Ctx.le_optIn H ((l.wit y).idxAlong [])) =
      (l.wit y).optBody ((l.wit y).idxAlong []) := hlc.opened hO y X _ hy hyd rfl
  have hw : (l.wit y).OkW X := hl.wit hO y X hy
  have he := hl.ty (.step y .dia) X rfl hyd
  change (l.ty (.step y .dia)).OkRef X at he
  unfold Subst.witOpened
  generalize l.wit y = ew at hop hw ⊢
  generalize l.ty (.step y .dia) = ee at hop he ⊢
  cases ew with
  | ren w => rfl
  | tm w b =>
      cases ee with
      | tm s =>
          change SubE.tm _ = (if h : w = w then _ else _) at hop
          rw [dif_pos rfl] at hop
          injection hop with hT ha hs
          subst hT
          cases ha
          have hb := (eq_of_heq hs).trans (Term.mono_refl _ b)
          rw [← hb]
          change WitE.tm _ _ = WitE.tm _ _
          refine congrArg (WitE.tm _) ?_
          rw [Term.subst_mono, Term.mono_subst]
          exact Term.subst_congr_eq ((Subst.shiftS Δ').mono _) (Subst.shiftS _) _ _ _ _
            (Subst.simT_of fun _ _ _ _ => by
              change SubE.Sim _ (SubE.ren _) (SubE.ren _)
              exact .refl _) s
      | ren _ =>
          change SubE.ren _ = (if h : w = w then _ else _) at hop
          rw [dif_pos rfl] at hop
          cases hop
      | hide => exact he.elim
  | val t =>
      cases ee with
      | tm s =>
          injection hop with hT ha hs
          subst hT
          cases ha
          have hst := Term.mono_inj _ (eq_of_heq hs)
          subst hst
          rfl
      | ren _ => cases hop
      | hide => exact he.elim
  | absent =>
      cases ee with
      | hide => exact he.elim
      | ren _ => cases hop
      | tm _ => cases hop
  | hide => exact hw.elim

/-- A home's context has no slots where the context has none (with `⇑` in force). -/
theorem Ctx.SlotsFrom.homeD (hU : ModalSys.upOn = true) {Γ : Ctx} {d : ℕ} (h : Γ.SlotsFrom d) :
    (Γ.home.getD Ctx.empty).SlotsFrom d := by
  rcases Γ with ⟨ty, wit, wd, ac, _ | H, lk⟩
  · exact Ctx.SlotsFrom.empty d
  · have hH : (⟨ty, wit, wd, ac, some H, lk⟩ : Ctx).home = some H := rfl
    have hs := (h.homes hU).of_home hH
    exact ⟨hs.1.ty, hs.1.wit, fun hU' => ((h.homes hU').of_home hH).2,
      fun hU' => (h.fresh hU').home hH⟩

end ShiftH

section HomeRel

variable {σ : Signature}

/-- The shift of a home into an up-view one level further out. -/
theorem Subst.ShiftFits.upNext {o : Option Ctx} {X : Ctx}
    (hX : X.home = (o.getD Ctx.empty).home) :
    Subst.ShiftFits (((o.getD Ctx.empty).home).getD Ctx.empty) X.up :=
  (congrArg (fun o' => Subst.ShiftFits (o'.getD Ctx.empty) X.up) hX).mp
    (Subst.ShiftFits.upFrom X (X.home.getD Ctx.empty))

theorem Ctx.up_home_next {o : Option Ctx} {X : Ctx} (hX : X.home = (o.getD Ctx.empty).home) :
    X.up.home = ((((o.getD Ctx.empty).home).getD Ctx.empty)).home := by
  change (X.home.getD Ctx.empty).home = _
  rw [hX]

/-- One level of the homes' relation: the tops agree, and present tops are `EqRelH` from some
    hypotheses `F` at the home whose shifts into the up-view `X` are among `L`. -/
def HomeRelTop (hO : ModalSys.Opt = true) (G : Ctx) (o : Option Ctx) (X : Ctx)
    (hNX : X.NoSlots) (hS : Subst.ShiftFits (o.getD Ctx.empty) X)
    (hX : X.home = (o.getD Ctx.empty).home) (hN : (o.getD Ctx.empty).SlotsFrom 0)
    (L : List (WFF σ X 0)) (st₁ st₂ : SubstStack σ o) : Prop :=
  st₁.topD.isSome = st₂.topD.isSome ∧
  ∀ l₁ l₂, st₁.topD = some l₁ → st₂.topD = some l₂ →
    ∃ F : List (WFF σ (o.getD Ctx.empty) 0),
      Subst.EqRelH hO F G l₁.toSubstA l₂.toSubstA ∧
      ∀ φ ∈ F, φ.upReach = 0 →
        WFF.subst VarSymb.upShift (Subst.shiftH X) (Subst.ok_shiftH hS) (Subst.coh_shiftH hS hX)
          hN hNX.slots φ ∈ L

/-- ⭐**The homes' relation** (docs §12.79), by the source's homes `G`: at each level the targets'
    home stacks `st₁`, `st₂` (over `o`) are related as `HomeRelTop` says, with the hypotheses
    `L` at the up-view `X`, then one level out with `X.up` and `L^`. -/
def HomeRelC (hO : ModalSys.Opt = true) (hU : ModalSys.upOn = true) :
    (G : Ctx) → (o : Option Ctx) → (X : Ctx) → (hNX : X.NoSlots) →
    Subst.ShiftFits (o.getD Ctx.empty) X → X.home = (o.getD Ctx.empty).home →
    (o.getD Ctx.empty).SlotsFrom 0 → List (WFF σ X 0) → SubstStack σ o → SubstStack σ o → Prop
  | ⟨ty, wit, wd, ac, none, lk⟩, o, X, hNX, hS, hX, hN, L, st₁, st₂ =>
      HomeRelTop hO ⟨ty, wit, wd, ac, none, lk⟩ o X hNX hS hX hN L st₁ st₂
  | ⟨ty, wit, wd, ac, some G₁, lk⟩, o, X, hNX, hS, hX, hN, L, st₁, st₂ =>
      HomeRelTop hO ⟨ty, wit, wd, ac, some G₁, lk⟩ o X hNX hS hX hN L st₁ st₂ ∧
      HomeRelC hO hU G₁ ((o.getD Ctx.empty).home) X.up ⟨Ctx.slotsFrom_up' hU⟩
        (Subst.ShiftFits.upNext hX) (Ctx.up_home_next hX) (hN.homeD hU)
        (L.flatMap (@WFF.upConjs _ σ X hNX hU)) st₁.restD st₂.restD
termination_by structural G => G

/-- The homes' relation of two substitutions from `Γ`: vacuous without `⇑` or without a home. -/
def HomeRel (hO : ModalSys.Opt = true) (Γ : Ctx) {Δ : Ctx} [Δ.NoSlots] (E : List (WFF σ Δ 0))
    (θ₁ θ₂ : Subst σ Δ) : Prop :=
  ∀ hU : ModalSys.upOn = true,
    match Γ.home with
    | none => True
    | some G => HomeRelC hO hU G Δ.home Δ.up ⟨Ctx.slotsFrom_up' hU⟩
        (Subst.ShiftFits.upFrom Δ (Δ.home.getD Ctx.empty)) rfl
        (Ctx.NoSlots.slots.homeD hU) (E.flatMap (WFF.upConjs hU)) (θ₁.home hU) (θ₂.home hU)

/-- ⭐**The relation Leibniz carries through `⇑`** (docs §12.79): provably `≡` entries, and the
    homes related level by level. -/
structure Subst.EqRelHS (hO : ModalSys.Opt = true) {Δ : Ctx} [Δ.NoSlots]
    (E : List (WFF σ Δ 0)) (Γ : Ctx) (θ₁ θ₂ : Subst σ Δ) : Prop where
  base : Subst.EqRelH hO E Γ θ₁ θ₂
  homes : HomeRel hO Γ E θ₁ θ₂

end HomeRel

/-! ## One level out (docs §12.79, the `⇑` step) -/

section UpStep

variable {σ : Signature} {hO : ModalSys.Opt = true} {hU : ModalSys.upOn = true}

theorem HomeRelC.top {G : Ctx} {o : Option Ctx} {X : Ctx} {hNX : X.NoSlots}
    {hS : Subst.ShiftFits (o.getD Ctx.empty) X} {hX : X.home = (o.getD Ctx.empty).home}
    {hN : (o.getD Ctx.empty).SlotsFrom 0} {L : List (WFF σ X 0)} {st₁ st₂ : SubstStack σ o}
    (h : HomeRelC hO hU G o X hNX hS hX hN L st₁ st₂) :
    HomeRelTop hO G o X hNX hS hX hN L st₁ st₂ := by
  rcases G with ⟨_, _, _, _, _ | _, _⟩
  · exact h
  · exact h.1

theorem HomeRelC.rest {G G₁ : Ctx} {o : Option Ctx} {X : Ctx} {hNX : X.NoSlots}
    {hS : Subst.ShiftFits (o.getD Ctx.empty) X} {hX : X.home = (o.getD Ctx.empty).home}
    {hN : (o.getD Ctx.empty).SlotsFrom 0} {L : List (WFF σ X 0)} {st₁ st₂ : SubstStack σ o}
    (h : HomeRelC hO hU G o X hNX hS hX hN L st₁ st₂) (hG : G.home = some G₁) :
    HomeRelC hO hU G₁ ((o.getD Ctx.empty).home) X.up ⟨Ctx.slotsFrom_up' hU⟩
      (Subst.ShiftFits.upNext hX) (Ctx.up_home_next hX) (hN.homeD hU)
      (L.flatMap (@WFF.upConjs _ σ X hNX hU)) st₁.restD st₂.restD := by
  rcases G with ⟨_, _, _, _, _ | _, _⟩
  · cases hG
  · cases hG
    exact h.2

/-- ⭐**The relation one level out** (docs §12.79): where both home tops are present, the
    substitutions into `⇑`'s view are related from the hypotheses one level out.  Back entries by
    the Back lemma (B1), shifted ones by the homes' relation. -/
theorem Subst.EqRelHS.up {Γ Δ : Ctx} [Δ.NoSlots] {E : List (WFF σ Δ 0)} {θ₁ θ₂ : Subst σ Δ}
    {ι₁ ι₂ : VarSymb → VarSymb} (hθ₁ : Subst.Ok Γ θ₁) (hθ₂ : Subst.Ok Γ θ₂)
    (hc₁ : Subst.Coh ι₁ Γ θ₁) (hc₂ : Subst.Coh ι₂ Γ θ₂) (h : Subst.EqRelHS hO E Γ θ₁ θ₂)
    (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true) {l₁ l₂ : SubstLevel σ Δ.homeD}
    (hl₁ : (θ₁.home hU).topD = some l₁) (hl₂ : (θ₂.home hU).topD = some l₂)
    (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) :
    @Subst.EqRelHS _ σ hO Δ.up ⟨Ctx.slotsFrom_up' hU⟩ (E.flatMap (WFF.upConjs hU)) Γ.up
      (θ₁.up Γ hU hF hfr l₁) (θ₂.up Γ hU hF hfr l₂) := by
  obtain ⟨G, hG⟩ := Option.isSome_iff_exists.mp hh
  have hR : HomeRelC hO hU G Δ.home Δ.up ⟨Ctx.slotsFrom_up' hU⟩
      (Subst.ShiftFits.upFrom Δ (Δ.home.getD Ctx.empty)) rfl (Ctx.NoSlots.slots.homeD hU)
      (E.flatMap (WFF.upConjs hU)) (θ₁.home hU) (θ₂.home hU) := by
    have := h.homes hU
    simp only [hG] at this
    exact this
  obtain ⟨-, hall⟩ := hR.top
  obtain ⟨F, hFrel, hFL⟩ := hall l₁ l₂ hl₁ hl₂
  have hGD : Γ.home.getD Ctx.empty = G := by rw [hG]; rfl
  obtain ⟨⟨ι₁', hlok₁, hlc₁⟩, -, -⟩ := Subst.up_data hc₁ hU hh hl₁
  obtain ⟨⟨ι₂', hlok₂, hlc₂⟩, -, -⟩ := Subst.up_data hc₂ hU hh hl₂
  change Subst.Ok (Γ.home.getD Ctx.empty) _ at hlok₁ hlok₂
  change Subst.CohL _ (Γ.home.getD Ctx.empty) _ at hlc₁ hlc₂
  rw [hGD] at hlok₁ hlok₂ hlc₁ hlc₂
  have hS : Subst.ShiftFits (Δ.home.getD Ctx.empty) Δ.up :=
    Subst.ShiftFits.upFrom Δ (Δ.home.getD Ctx.empty)
  haveI : Δ.up.NoSlots := ⟨Ctx.slotsFrom_up' hU⟩
  refine ⟨Subst.eqRelH_of (fun v T hlp hv => ?_) (fun y X hy => ?_), ?_⟩
  · cases hb : v.backOf with
    | some n =>
        obtain rfl := VarSymb.eq_of_backOf hb
        change Γ.backTy n = some T at hv
        obtain ⟨-, hn⟩ := Ctx.backTy_ref hv
        exact SubE.EqH.backUp hU (h.base.ty n _ hn) (Subst.okRef_at hθ₁ hn)
          (Subst.okRef_at hθ₂ hn)
    | none =>
        cases hu : v.upUnshift with
        | none =>
            exfalso
            change (Γ.upFrom (Γ.home.getD Ctx.empty)).ty v = some T at hv
            rw [Ctx.upFrom_ty, hb, hu] at hv
            cases hv
        | some v₀ =>
            obtain rfl := VarSymb.eq_upShift_of_upUnshift hu
            have hv₀ : G v₀ = some T := by
              change (Γ.upFrom (Γ.home.getD Ctx.empty)).ty v₀.upShift = some T at hv
              rw [Ctx.upFrom_ty, VarSymb.backOf_upShift, VarSymb.upUnshift_upShift, hGD] at hv
              exact hv
            have hlp₀ : v₀.lastProj = false := by rwa [VarSymb.lastProj_upShift] at hlp
            have hr₀ : G.ref v₀ = some T := (Ctx.ref_nonproj G hlp₀).trans hv₀
            have hrel := hFrel.ty v₀ T hr₀
            have hok₁ := Subst.okRef_at hlok₁ hr₀
            have hok₂ := Subst.okRef_at hlok₂ hr₀
            rw [Subst.at_nonproj _ hlp₀] at hrel hok₁ hok₂
            rw [Subst.at_nonproj _ hlp₀] at hrel
            rw [Subst.up_ty_shift, Subst.up_ty_shift, ← SubE.comp_shiftH hS rfl,
              ← SubE.comp_shiftH hS rfl]
            exact SubE.EqH.comp _ _ _ _ _ (ModalSys.noT_of_upOn hU) hFL hrel hok₁ hok₂
  · cases hb : y.backOf with
    | some x =>
        obtain rfl := VarSymb.eq_of_backOf hb
        change Γ.backWit x = some X at hy
        obtain ⟨-, hx⟩ := Ctx.backWit_ref hy
        exact SubE.EqH.toBackWit hU (h.base.ty x _ hx) (Subst.okRef_at hθ₁ hx)
          (Subst.okRef_at hθ₂ hx)
    | none =>
        cases hu : y.upUnshift with
        | none =>
            exfalso
            change (Γ.upFrom (Γ.home.getD Ctx.empty)).wit y = some X at hy
            rw [Ctx.upFrom_wit, hb, hu] at hy
            cases hy
        | some y₀ =>
            obtain rfl := VarSymb.eq_upShift_of_upUnshift hu
            have hy₀ : G.wit y₀ = some X := by
              change (Γ.upFrom (Γ.home.getD Ctx.empty)).wit y₀.upShift = some X at hy
              rw [Ctx.upFrom_wit, VarSymb.backOf_upShift, VarSymb.upUnshift_upShift, hGD] at hy
              exact hy
            have key : ∀ (l : SubstLevel σ Δ.homeD) (ι' : VarSymb → VarSymb),
                Subst.Ok G l.toSubstA → Subst.CohL ι' G l.toSubstA →
                (if (Γ.homeD (.step y₀ .dia)).isSome then Subst.witOpened hS l y₀
                  else (l.wit y₀).upShiftW hS) =
                (l.wit y₀).comp (Subst.shiftH Δ.up) (Subst.ok_shiftH hS)
                  (Subst.coh_shiftH hS rfl) := by
              intro l ι' hl hlc
              rw [WitE.comp_shiftH hO hS rfl (show (l.wit y₀).OkW X from hl.wit hO y₀ X hy₀)]
              split
              · rename_i hd
                have hd' : G (.step y₀ .dia) = some X := by
                  change ((Γ.home.getD Ctx.empty) (.step y₀ .dia)).isSome = true at hd
                  rw [hGD] at hd
                  rcases G.wit_dia y₀ X hy₀ with h' | h'
                  · rw [h'] at hd
                    cases hd
                  · exact h'
                exact Subst.witOpened_eq_upShiftW hS hl hlc hO hy₀ hd'
              · rfl
            rw [Subst.up_wit_shift, Subst.up_wit_shift, key l₁ ι₁' hlok₁ hlc₁,
              key l₂ ι₂' hlok₂ hlc₂]
            exact WitE.EqH.comp _ _ _ _ _ (fun _ _ _ => rfl) hFL (hFrel.wit y₀ X hy₀)
  · intro hU'
    have hupH : Γ.up.home = G.home := by
      change (Γ.home.getD Ctx.empty).home = _
      rw [hGD]
    cases hG1 : G.home with
    | none => simp only [hupH, hG1]
    | some G₁ =>
        have := hR.rest hG1
        simp only [hupH, hG1]
        exact this

end UpStep

/-! ## The hypotheses one level out, substituted (docs §12.79, Lift) -/

section UpConjsSubst

variable {σ : Signature}

/-- ⭐A substitution that sends every witness to a witness keeps the conjuncts. -/
theorem WFF.conjuncts_subst {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d')
    (hw : ∀ y X, Γ.wit y = some X → (θ.wit y).isWit = true) :
    ∀ φ : WFF σ Γ d,
      (WFF.subst ι θ hθ hc hΓ hΔ φ).conjuncts = φ.conjuncts.map (WFF.subst ι θ hθ hc hΓ hΔ)
  | .and φ ψ => by
      change (WFF.subst ι θ hθ hc hΓ hΔ φ).conjuncts ++ (WFF.subst ι θ hθ hc hΓ hΔ ψ).conjuncts =
        (φ.conjuncts ++ ψ.conjuncts).map _
      rw [List.map_append, WFF.conjuncts_subst θ hθ hc hΓ hΔ hw φ,
        WFF.conjuncts_subst θ hθ hc hΓ hΔ hw ψ]
  | .optx hO .arrow y hy φ => by
      rw [show (WFF.optx hO .arrow y hy φ).conjuncts = [.optx hO .arrow y hy φ] from rfl,
        List.map_singleton, WFF.subst_optx_wit _ _ _ _ _ _ hO y hy φ
          (hy.elim fun X hX => hw y X hX)]
      rfl
  | .up hU hh φ => by
      rw [show (WFF.up hU hh φ).conjuncts = [.up hU hh φ] from rfl, List.map_singleton]
      rcases WFF.subst_up_shape θ hθ hc hΓ hΔ hU hh φ with ⟨_, _, e⟩ | e <;> rw [e] <;> rfl
  | .atom _ | .eq _ _ | .top | .bot | .or _ _ | .imp _ _ | .all _ _ | .ex _ _ | .box _
  | .dia _ _ _ | .here _ _ _ _ | .back _ _ _ _ | .retS _ _ _ _ | .retxS _ _ _ _ _ _
  | .link _ _ _ _ | .linkx _ _ _ _ _ _ | .optx _ .ident _ _ _ => rfl

/-- ⭐**The hypotheses one level out commute with substitution** (docs §12.79): by a renaming
    `κ` whose home top is present, a hypothesis one level out of `a` goes, by `κ.up`, to one of
    `a`'s image (`subst_up_of`; at boxes `subst_retS_up`). -/
theorem WFF.upConjs_subst {Z Z' : Ctx} [Z.NoSlots] [Z'.NoSlots] (hU : ModalSys.upOn = true)
    (κ : Subst σ Z') {ι : VarSymb → VarSymb} (hκ : Subst.Ok Z κ) (hc : Subst.Coh ι Z κ)
    (hren : ∀ v T, Z.ref v = some T → ∃ w, κ.at v = .ren w) {l : SubstLevel σ Z'.homeD}
    (hl : (κ.home hU).topD = some l) (hh : Z.home.isSome = true) {a : WFF σ Z 0}
    {φ : WFF σ Z.up 0} (hφ : φ ∈ a.upConjs hU) :
    WFF.subst (Subst.upIdx κ Z l)
        (κ.up Z hU (ModalSys.noFour_of_upOn hU) (Ctx.NoSlots.upFreshH (Γ := Z') hU).self l)
        (by obtain ⟨⟨_, hl', hlc⟩, -⟩ := Subst.up_data hc hU hh hl; exact Subst.ok_up hκ hl' hlc)
        (by
          obtain ⟨⟨_, hl', hlc⟩, hrest, -⟩ := Subst.up_data hc hU hh hl
          exact Subst.coh_up hκ (ModalSys.noT_of_upOn hU) hl' hlc hrest)
        (Ctx.slotsFrom_up' hU) (Ctx.slotsFrom_up' hU) φ ∈
      (WFF.subst ι κ hκ hc Ctx.NoSlots.slots Ctx.NoSlots.slots a).upConjs hU := by
  match a, hφ with
  | .up _ hh' χ, hφ =>
      have hφ' : φ = χ := List.mem_singleton.mp hφ
      subst hφ'
      rw [WFF.subst_up_of κ hκ hc _ _ hU hh' φ (ModalSys.noT_of_upOn hU)
        (ModalSys.noFour_of_upOn hU) hl]
      exact List.mem_singleton_self _
  | .box ψ, hφ =>
      obtain ⟨c, hc', hcr⟩ := List.mem_filterMap.mp hφ
      unfold WFF.retUL at hcr
      by_cases hr : c.upReach = 0
      · rw [if_pos hr] at hcr
        cases hcr
        have hwb : ∀ y X, Z.boxIn.wit y = some X → (κ.box.wit y).isWit = true := by
          intro y _ hy
          obtain ⟨w, hw⟩ := hren y _ (Ctx.boxIn_wit.mp hy).2.2
          change (κ.at y).toWit.isWit = true
          rw [hw]
          rfl
        refine List.mem_filterMap.mpr ⟨WFF.subst ι κ.box (Subst.ok_box hκ) (Subst.coh_box hκ hc)
          Ctx.NoSlots.slots Ctx.NoSlots.slots c, ?_, ?_⟩
        · change _ ∈ (WFF.subst ι κ.box (Subst.ok_box hκ) (Subst.coh_box hκ hc)
            Ctx.NoSlots.slots Ctx.NoSlots.slots ψ).conjuncts
          rw [WFF.conjuncts_subst _ _ _ _ _ hwb]
          exact List.mem_map_of_mem hc'
        · unfold WFF.retUL
          rw [if_pos (Nat.le_zero.mp ((WFF.upReach_subst _ _ _ _ _ c).trans (le_of_eq hr)))]
          exact congrArg some (WFF.subst_retS_up κ hκ hc hU (ModalSys.noFour_of_upOn hU)
            (ModalSys.noT_of_upOn hU) (Ctx.NoSlots.upFreshH (Γ := Z) hU).self
            (Ctx.NoSlots.upFreshH (Γ := Z') hU).self l _ _ Ctx.NoSlots.slots
            (Ctx.slotsFrom_up' hU) Ctx.NoSlots.slots (Ctx.slotsFrom_up' hU) c).symm
      · rw [if_neg hr] at hcr
        cases hcr
  | .atom _, hφ | .eq _ _, hφ | .top, hφ | .bot, hφ | .and _ _, hφ | .or _ _, hφ
  | .imp _ _, hφ | .all _ _, hφ | .ex _ _, hφ | .dia _ _ _, hφ | .here _ _ _ _, hφ
  | .back _ _ _ _, hφ | .retS _ _ _ _, hφ | .retxS _ _ _ _ _ _, hφ | .link _ _ _ _, hφ
  | .linkx _ _ _ _ _ _, hφ | .optx _ _ _ _ _, hφ => exact absurd hφ List.not_mem_nil

end UpConjsSubst

/-! ## Lift (docs §12.79): the homes' relation along a renaming with the identity's homes -/

section Lift

variable {σ : Signature} {hO : ModalSys.Opt = true}

theorem SubstStack.topD_id_some (H : Ctx) :
    (SubstStack.id σ (some H)).topD = some (SubstLevel.id σ H) := by
  rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

theorem SubstStack.restD_id : ∀ o : Option Ctx,
    (SubstStack.id σ o).restD = SubstStack.id σ (o.getD Ctx.empty).home
  | none => rfl
  | some H => by rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

/-- `θ.up` over the identity level is the identity on the shifted home. -/
theorem Subst.up_at_shift_of_id {Δ Γ : Ctx} (θ : Subst σ Δ) (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) {l : SubstLevel σ Δ.homeD}
    (hid : ∀ v, l.ty v = .ren v) :
    ∀ v : VarSymb, (θ.up Γ hU hF hfr l).at v.upShift = .ren v.upShift
  | .root r => by
      change (θ.up Γ hU hF hfr l).ty (VarSymb.root r).upShift = _
      rw [Subst.up_ty_shift, hid]
      rfl
  | .step w s => by
      change (if s.upShift.isStruct then ((θ.up Γ hU hF hfr l).at w.upShift).proj s.upShift
        else (θ.up Γ hU hF hfr l).ty (VarSymb.step w s).upShift) = _
      split
      · rw [Subst.up_at_shift_of_id θ hU hF hfr hid w]
        rfl
      · rw [Subst.up_ty_shift, hid]
        rfl

theorem Subst.up_wit_shift_of_id {Δ Γ : Ctx} (θ : Subst σ Δ) (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) {l : SubstLevel σ Δ.homeD}
    (hid : ∀ y, l.wit y = .ren y) (y : VarSymb) :
    (θ.up Γ hU hF hfr l).wit y.upShift = .ren y.upShift := by
  rw [Subst.up_wit_shift]
  split
  · unfold Subst.witOpened
    rw [hid]
  · rw [hid]
    rfl

/-- A substitution renaming every declared address of the non-projection kind renames every
    declared address. -/
theorem Subst.at_ren_of_decl {Δ Γ : Ctx} (θ : Subst σ Δ)
    (h : ∀ v T, v.lastProj = false → Γ v = some T → ∃ w, θ v = .ren w) :
    ∀ v T, Γ.ref v = some T → ∃ w, θ.at v = .ren w
  | .root r, T, hv => h (.root r) T rfl ((Ctx.ref_nonproj Γ rfl).symm.trans hv)
  | .step v s, T, hv => by
      by_cases hs : s.isStruct = true
      · change (if s.isStruct then (Γ.ref v).bind (·.step s) else Γ (.step v s)) = some T at hv
        change ∃ w, (if s.isStruct then (θ.at v).proj s else θ (.step v s)) = _
        rw [if_pos hs] at hv ⊢
        cases hU : Γ.ref v with
        | none => rw [hU] at hv; cases hv
        | some U =>
            obtain ⟨w, hw⟩ := Subst.at_ren_of_decl θ h v U hU
            rw [hw]
            exact ⟨_, rfl⟩
      · have hlp : (VarSymb.step v s).lastProj = false := by
          simpa [VarSymb.lastProj] using hs
        rw [Subst.at_nonproj θ hlp]
        exact h _ T hlp ((Ctx.ref_nonproj Γ hlp).symm.trans hv)

/-- The renaming one level out of a renaming with the identity's top level. -/
theorem Subst.up_ren {Y Y' : Ctx} [Y'.NoSlots] (hU : ModalSys.upOn = true) (κ₀ : Subst σ Y')
    (hren : ∀ v T, Y.ref v = some T → ∃ w, κ₀.at v = .ren w) {l : SubstLevel σ Y'.homeD}
    (hid : ∀ v, l.ty v = .ren v) :
    ∀ v T, Y.up.ref v = some T → ∃ w,
      (κ₀.up Y hU (ModalSys.noFour_of_upOn hU) (Ctx.NoSlots.upFreshH (Γ := Y') hU).self l).at v =
        .ren w := by
  refine Subst.at_ren_of_decl _ fun v T _ hv => ?_
  cases hb : v.backOf with
  | some n =>
      obtain rfl := VarSymb.eq_of_backOf hb
      change Y.backTy n = some T at hv
      obtain ⟨-, hn⟩ := Ctx.backTy_ref hv
      obtain ⟨w, hw⟩ := hren n _ hn
      refine ⟨.step w (.up .back 0), ?_⟩
      change (κ₀.at n).backUp hU (ModalSys.noFour_of_upOn hU)
        (Ctx.NoSlots.upFreshH (Γ := Y') hU).self = _
      rw [hw]
      rfl
  | none =>
      cases hu : v.upUnshift with
      | none =>
          change (Y.upFrom (Y.home.getD Ctx.empty)).ty v = some T at hv
          rw [Ctx.upFrom_ty, hb, hu] at hv
          cases hv
      | some v₀ =>
          obtain rfl := VarSymb.eq_upShift_of_upUnshift hu
          exact ⟨v₀.upShift, by rw [Subst.up_ty_shift, hid]; rfl⟩

/-- The homes' relation over an absent home holds outright. -/
theorem HomeRelC.of_none (hU : ModalSys.upOn = true) : (G : Ctx) → (o : Option Ctx) →
    (X : Ctx) → (hNX : X.NoSlots) → (hS : Subst.ShiftFits (o.getD Ctx.empty) X) →
    (hX : X.home = (o.getD Ctx.empty).home) → (hN : (o.getD Ctx.empty).SlotsFrom 0) →
    (L : List (WFF σ X 0)) → (st₁ st₂ : SubstStack σ o) → o = none →
    HomeRelC hO hU G o X hNX hS hX hN L st₁ st₂
  | ⟨_, _, _, _, none, _⟩, _, _, _, _, _, _, _, _, _, rfl => ⟨rfl, fun _ _ h _ => nomatch h⟩
  | ⟨_, _, _, _, some G₁, _⟩, _, _, _, _, _, _, _, _, _, rfl =>
      ⟨⟨rfl, fun _ _ h _ => nomatch h⟩, HomeRelC.of_none hU G₁ _ _ _ _ _ _ _ _ _ rfl⟩
termination_by structural G => G

/-- ⭐**Shifting a home's formula, then renaming one level out, is shifting** (docs §12.79): by
    a renaming `κ₀` with the identity's homes, through `WFF.subst_comp`. -/
theorem WFF.subst_shiftH_up {Y Y' : Ctx} [Y.NoSlots] [Y'.NoSlots] (hU : ModalSys.upOn = true)
    (κ₀ : Subst σ Y') {ι : VarSymb → VarSymb} (hκ : Subst.Ok Y κ₀) (hc : Subst.Coh ι Y κ₀)
    (hh : Y.home.isSome = true) {l₀ : SubstLevel σ Y'.homeD}
    (hl₀ : (κ₀.home hU).topD = some l₀) (hidt : ∀ v, l₀.ty v = .ren v)
    (hidw : ∀ y, l₀.wit y = .ren y)
    (hidr : (κ₀.home hU).restD = SubstStack.id σ (Y'.home.getD Ctx.empty).home)
    (hS : Subst.ShiftFits (Y.home.getD Ctx.empty) Y.up)
    (hS' : Subst.ShiftFits (Y.home.getD Ctx.empty) Y'.up)
    (hX' : Y'.up.home = (Y.home.getD Ctx.empty).home)
    (hN : (Y.home.getD Ctx.empty).SlotsFrom 0) (φ : WFF σ (Y.home.getD Ctx.empty) 0) :
    WFF.subst (Subst.upIdx κ₀ Y l₀)
        (κ₀.up Y hU (ModalSys.noFour_of_upOn hU) (Ctx.NoSlots.upFreshH (Γ := Y') hU).self l₀)
        (by obtain ⟨⟨_, hl', hlc⟩, -⟩ := Subst.up_data hc hU hh hl₀; exact Subst.ok_up hκ hl' hlc)
        (by
          obtain ⟨⟨_, hl', hlc⟩, hrest, -⟩ := Subst.up_data hc hU hh hl₀
          exact Subst.coh_up hκ (ModalSys.noT_of_upOn hU) hl' hlc hrest)
        (Ctx.slotsFrom_up' hU) (Ctx.slotsFrom_up' hU)
        (WFF.subst VarSymb.upShift (Subst.shiftH Y.up) (Subst.ok_shiftH hS)
          (Subst.coh_shiftH hS rfl) hN (Ctx.slotsFrom_up' hU) φ) =
      WFF.subst VarSymb.upShift (Subst.shiftH Y'.up) (Subst.ok_shiftH hS')
        (Subst.coh_shiftH hS' hX') hN (Ctx.slotsFrom_up' hU) φ := by
  obtain ⟨⟨_, hl', hlc⟩, hrest, -⟩ := Subst.up_data hc hU hh hl₀
  have hok : Subst.Ok Y.up (κ₀.up Y hU (ModalSys.noFour_of_upOn hU)
      (Ctx.NoSlots.upFreshH (Γ := Y') hU).self l₀) := Subst.ok_up hκ hl' hlc
  have hcoh : Subst.Coh (Subst.upIdx κ₀ Y l₀) Y.up (κ₀.up Y hU (ModalSys.noFour_of_upOn hU)
      (Ctx.NoSlots.upFreshH (Γ := Y') hU).self l₀) :=
    Subst.coh_up hκ (ModalSys.noT_of_upOn hU) hl' hlc hrest
  refine WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _
    ⟨fun v T hv => ?_, fun _ y X _ => ?_⟩ φ
    (Subst.simHomes_comp_idL hok hcoh hcoh.home rfl (fun _ => HEq.rfl)
      (fun hU' => (congrArg SubstStack.restD (show κ₀.home hU' = κ₀.home hU from rfl)).trans
        hidr |>.symm))
  · rw [Subst.at_comp (Subst.ok_shiftH hS) _ hok hcoh hv, Subst.shiftH_at, Subst.shiftH_at]
    change SubE.Sim T _ ((κ₀.up Y hU _ _ l₀).at v.upShift)
    rw [Subst.up_at_shift_of_id κ₀ hU _ _ hidt]
    exact .refl _
  · change WitE.Sim X (.ren y.upShift) ((κ₀.up Y hU _ _ l₀).wit y.upShift)
    rw [Subst.up_wit_shift_of_id κ₀ hU _ _ hidw]
    exact .refl _

end Lift

section LiftK

variable {σ : Signature} {hO : ModalSys.Opt = true}

theorem Ctx.sizeOf_home_lt {G G₁ : Ctx} (h : G.home = some G₁) : sizeOf G₁ < sizeOf G := by
  rcases G with ⟨_, _, _, _, _ | G₂, _⟩
  · cases h
  · cases h
    simp only [Ctx.mk.sizeOf_spec, Option.some.sizeOf_spec]
    omega

theorem HomeRelC.intro {hU : ModalSys.upOn = true} {G : Ctx} {o : Option Ctx} {X : Ctx}
    {hNX : X.NoSlots} {hS : Subst.ShiftFits (o.getD Ctx.empty) X}
    {hX : X.home = (o.getD Ctx.empty).home} {hN : (o.getD Ctx.empty).SlotsFrom 0}
    {L : List (WFF σ X 0)} {st₁ st₂ : SubstStack σ o}
    (ht : HomeRelTop hO G o X hNX hS hX hN L st₁ st₂)
    (hr : ∀ G₁, G.home = some G₁ → HomeRelC hO hU G₁ ((o.getD Ctx.empty).home) X.up
      ⟨Ctx.slotsFrom_up' hU⟩ (Subst.ShiftFits.upNext hX) (Ctx.up_home_next hX) (hN.homeD hU)
      (L.flatMap (@WFF.upConjs _ σ X hNX hU)) st₁.restD st₂.restD) :
    HomeRelC hO hU G o X hNX hS hX hN L st₁ st₂ := by
  rcases G with ⟨_, _, _, _, _ | G₁, _⟩
  · exact ht
  · exact ⟨ht, hr G₁ rfl⟩

theorem SubstStack.topD_id_isSome : ∀ o : Option Ctx, o.isSome = true →
    (SubstStack.id σ o).topD = some (SubstLevel.id σ (o.getD Ctx.empty))
  | some H, _ => SubstStack.topD_id_some H

/-- ⭐**Lift** (docs §12.79): the homes' relation moves from the up-view `Y.up` to `Y'.up` along
    a renaming `κ₀ : Y → Y'` with the identity's homes, the hypotheses one level out following
    (`hL`, for `κ₀.up`).  For `□` and `◇`, `κ₀ = homeShift Δ`; for a weakening, `idRen`. -/
theorem HomeRelC.liftK (hU : ModalSys.upOn = true) : ∀ (G : Ctx) {Y Y' : Ctx} [Y.NoSlots]
    [Y'.NoSlots] (_hYY : Y'.home = Y.home) (κ₀ : Subst σ Y') {ι : VarSymb → VarSymb}
    (hκ : Subst.Ok Y κ₀) (hc : Subst.Coh ι Y κ₀)
    (hren : ∀ v T, Y.ref v = some T → ∃ w, κ₀.at v = .ren w)
    (hid : ∀ hU', κ₀.home hU' = SubstStack.id σ Y'.home) {hNX : Y.up.NoSlots}
    {hNX' : Y'.up.NoSlots} {hS : Subst.ShiftFits (Y.home.getD Ctx.empty) Y.up}
    {hX : Y.up.home = (Y.home.getD Ctx.empty).home}
    {hN : (Y.home.getD Ctx.empty).SlotsFrom 0}
    {hS' : Subst.ShiftFits (Y.home.getD Ctx.empty) Y'.up}
    {hX' : Y'.up.home = (Y.home.getD Ctx.empty).home} {L : List (WFF σ Y.up 0)}
    {L' : List (WFF σ Y'.up 0)} {st₁ st₂ : SubstStack σ Y.home},
    (∀ (hh : Y.home.isSome = true) (l₀ : SubstLevel σ Y'.homeD)
      (hl₀ : (κ₀.home hU).topD = some l₀), ∀ φ ∈ L,
        WFF.subst (Subst.upIdx κ₀ Y l₀)
          (κ₀.up Y hU (ModalSys.noFour_of_upOn hU) (Ctx.NoSlots.upFreshH (Γ := Y') hU).self l₀)
          (by obtain ⟨⟨_, hl', hlc⟩, -⟩ := Subst.up_data hc hU hh hl₀
              exact Subst.ok_up hκ hl' hlc)
          (by
            obtain ⟨⟨_, hl', hlc⟩, hrest, -⟩ := Subst.up_data hc hU hh hl₀
            exact Subst.coh_up hκ (ModalSys.noT_of_upOn hU) hl' hlc hrest)
          (Ctx.slotsFrom_up' hU) (Ctx.slotsFrom_up' hU) φ ∈ L') →
    HomeRelC hO hU G Y.home Y.up hNX hS hX hN L st₁ st₂ →
    HomeRelC hO hU G Y.home Y'.up hNX' hS' hX' hN L' st₁ st₂ := by
  intro G Y Y' _ _ hYY κ₀ ι hκ hc hren hid hNX hNX' hS hX hN hS' hX' L L' st₁ st₂ hL h
  by_cases hYs : Y.home.isSome = true
  · have hY's : Y'.home.isSome = true := by rw [hYY]; exact hYs
    have hl₀ : (κ₀.home hU).topD = some (SubstLevel.id σ Y'.homeD) := by
      rw [hid hU]
      exact SubstStack.topD_id_isSome _ hY's
    have hidr : (κ₀.home hU).restD = SubstStack.id σ (Y'.home.getD Ctx.empty).home := by
      rw [hid hU, SubstStack.restD_id]
    have top : HomeRelTop hO G Y.home Y.up hNX hS hX hN L st₁ st₂ →
        HomeRelTop hO G Y.home Y'.up hNX' hS' hX' hN L' st₁ st₂ := fun ht =>
      ⟨ht.1, fun l₁ l₂ e₁ e₂ => by
        obtain ⟨F, hF, hFL⟩ := ht.2 l₁ l₂ e₁ e₂
        refine ⟨F, hF, fun φ hφ hr => ?_⟩
        rw [← WFF.subst_shiftH_up hU κ₀ hκ hc hYs hl₀ (fun _ => rfl) (fun _ => rfl) hidr hS hS'
          hX' hN φ]
        exact hL hYs _ hl₀ _ (hFL φ hφ hr)⟩
    refine HomeRelC.intro (top h.top) (fun G₁ hG₁ => ?_)
    · obtain ⟨⟨_, hl', hlc⟩, hrest, -⟩ := Subst.up_data hc hU hYs hl₀
      have hok : Subst.Ok Y.up (κ₀.up Y hU (ModalSys.noFour_of_upOn hU)
          (Ctx.NoSlots.upFreshH (Γ := Y') hU).self (SubstLevel.id σ Y'.homeD)) :=
        Subst.ok_up hκ hl' hlc
      have hcoh : Subst.Coh (Subst.upIdx κ₀ Y (SubstLevel.id σ Y'.homeD)) Y.up
          (κ₀.up Y hU (ModalSys.noFour_of_upOn hU) (Ctx.NoSlots.upFreshH (Γ := Y') hU).self
            (SubstLevel.id σ Y'.homeD)) :=
        Subst.coh_up hκ (ModalSys.noT_of_upOn hU) hl' hlc hrest
      haveI := hNX
      haveI := hNX'
      have hren' := Subst.up_ren (Y := Y) hU κ₀ hren (l := SubstLevel.id σ Y'.homeD)
        (fun _ => rfl)
      refine HomeRelC.liftK hU G₁ (Y := Y.up) (Y' := Y'.up) (by
          change (Y'.home.getD Ctx.empty).home = (Y.home.getD Ctx.empty).home
          rw [hYY]) _ hok hcoh hren' (fun hU' => by
          change (κ₀.home hU').restD = _
          rw [hid hU', SubstStack.restD_id]
          rfl) (fun hh' l₁' hl₁' φ hφ => ?_) (h.rest hG₁)
      obtain ⟨a, ha, hφa⟩ := List.mem_flatMap.mp hφ
      exact List.mem_flatMap.mpr ⟨_, hL hYs _ hl₀ a ha,
        WFF.upConjs_subst hU _ hok hcoh hren' hl₁' hh' hφa⟩
  · exact HomeRelC.of_none hU G _ _ _ _ _ _ _ _ _ (Option.not_isSome_iff_eq_none.mp hYs)
termination_by G => G
decreasing_by all_goals exact Ctx.sizeOf_home_lt hG₁

end LiftK

/-! ## The relation in the views (docs §12.79, L5) -/

section Views

variable {σ : Signature} {hO : ModalSys.Opt = true}

/-- `U2`'s hypotheses under a box: each hypothesis, read back home from a successor. -/
def WFF.homeUps {Δ : Ctx} [Δ.NoSlots] (E : List (WFF σ Δ 0)) : List (WFF σ Δ.boxIn 0) :=
  if hU : ModalSys.upOn = true then
    E.map fun χ => .up hU rfl (WFF.subst VarSymb.upShift (Subst.homeShift Δ) Subst.ok_homeShift
      Subst.coh_homeShift Ctx.NoSlots.slots (Ctx.slotsFrom_boxIn_up hU) χ)
  else []

/-- ⭐**The hypotheses under a box** (docs §12.79): the conjuncts under boxes, and with `⇑` each
    hypothesis read back home (`up_home`, U2). -/
def WFF.boxHyps {Δ : Ctx} [Δ.NoSlots] (E : List (WFF σ Δ 0)) : List (WFF σ Δ.boxIn 0) :=
  E.flatMap WFF.boxConjs ++ WFF.homeUps E

theorem WFF.mem_boxHyps_conj {Δ : Ctx} [Δ.NoSlots] {E : List (WFF σ Δ 0)}
    {c : WFF σ Δ.boxIn 0} (h : c ∈ E.flatMap WFF.boxConjs) : c ∈ WFF.boxHyps E :=
  List.mem_append_left _ h

/-- The hypotheses one level out under a box include each hypothesis, read back home. -/
theorem WFF.mem_boxHyps_up {Δ : Ctx} [Δ.NoSlots] (hU : ModalSys.upOn = true)
    {E : List (WFF σ Δ 0)} {φ : WFF σ Δ 0} (hφ : φ ∈ E) :
    WFF.subst VarSymb.upShift (Subst.homeShift Δ) Subst.ok_homeShift Subst.coh_homeShift
        Ctx.NoSlots.slots (Ctx.slotsFrom_boxIn_up hU) φ ∈
      (WFF.boxHyps E).flatMap (@WFF.upConjs _ σ Δ.boxIn _ hU) :=
  List.mem_flatMap.mpr ⟨_, List.mem_append_right _ (by
    unfold WFF.homeUps
    rw [dif_pos hU]
    exact List.mem_map_of_mem hφ), List.mem_singleton_self _⟩

/-- A level read as a substitution has the substitution's entries. -/
theorem Subst.eqRelH_toSubstA {Γ Δ : Ctx} {E : List (WFF σ Δ 0)} {θ₁ θ₂ : Subst σ Δ}
    (h : Subst.EqRelH hO E Γ θ₁ θ₂) :
    Subst.EqRelH hO E Γ (⟨θ₁.ty, θ₁.wit⟩ : SubstLevel σ Δ).toSubstA
      (⟨θ₂.ty, θ₂.wit⟩ : SubstLevel σ Δ).toSubstA :=
  ⟨fun v T hv => by
    rw [Subst.at_congr (θ := (⟨θ₁.ty, θ₁.wit⟩ : SubstLevel σ Δ).toSubstA) (θ' := θ₁) rfl,
      Subst.at_congr (θ := (⟨θ₂.ty, θ₂.wit⟩ : SubstLevel σ Δ).toSubstA) (θ' := θ₂) rfl]
    exact h.ty v T hv, fun y X hy => h.wit y X hy⟩

/-- ⭐**The homes under a box** (docs §12.79): the top is `θ`'s own level, related by `E`, whose
    reading back home lies among the hypotheses one level out; the levels above are `θ`'s
    homes, lifted along `homeShift` (`HomeRelC.liftK`). -/
theorem HomeRel.box {Γ Δ : Ctx} [Δ.NoSlots] {E : List (WFF σ Δ 0)} {θ₁ θ₂ : Subst σ Δ}
    (h : Subst.EqRelHS hO E Γ θ₁ θ₂) : HomeRel hO Γ.boxIn (WFF.boxHyps E) θ₁.box θ₂.box := by
  intro hU
  change HomeRelC hO hU Γ (some Δ) Δ.boxIn.up ⟨Ctx.slotsFrom_up' hU⟩
    (Subst.ShiftFits.upFrom Δ.boxIn Δ) rfl ((Ctx.NoSlots.slots (Γ := Δ.boxIn)).homeD hU)
    ((WFF.boxHyps E).flatMap (WFF.upConjs hU)) (θ₁.box.home hU) (θ₂.box.home hU)
  refine HomeRelC.intro ⟨?_, fun l₁ l₂ e₁ e₂ => ?_⟩ fun G₁ hG₁ => ?_
  · change (SubstStack.push _ _).top.isSome = (SubstStack.push _ _).top.isSome
    rw [SubstStack.top_push, SubstStack.top_push]
    rfl
  · change (SubstStack.push _ _).top = some l₁ at e₁
    change (SubstStack.push _ _).top = some l₂ at e₂
    rw [SubstStack.top_push] at e₁ e₂
    cases e₁
    cases e₂
    exact ⟨E, Subst.eqRelH_toSubstA h.base, fun φ hφ _ => WFF.mem_boxHyps_up hU hφ⟩
  · change HomeRelC hO hU G₁ Δ.home Δ.boxIn.up.up _ _ _ _ _ (SubstStack.push _ _).rest
      (SubstStack.push _ _).rest
    rw [SubstStack.rest_push, SubstStack.rest_push]
    have hr : HomeRelC hO hU G₁ Δ.home Δ.up ⟨Ctx.slotsFrom_up' hU⟩
        (Subst.ShiftFits.upFrom Δ (Δ.home.getD Ctx.empty)) rfl (Ctx.NoSlots.slots.homeD hU)
        (E.flatMap (WFF.upConjs hU)) (θ₁.home hU) (θ₂.home hU) := by
      have := h.homes hU
      simp only [hG₁] at this
      exact this
    haveI : Δ.boxIn.up.NoSlots := ⟨Ctx.slotsFrom_boxIn_up hU⟩
    refine HomeRelC.liftK hU G₁ (Y := Δ) (Y' := Δ.boxIn.up) rfl (Subst.homeShift Δ)
      Subst.ok_homeShift Subst.coh_homeShift (fun v _ _ => ⟨_, Subst.homeShift_at v⟩)
      (fun _ => rfl) (fun hh l₀ hl₀ φ hφ => ?_) hr
    obtain ⟨a, ha, hφa⟩ := List.mem_flatMap.mp hφ
    exact List.mem_flatMap.mpr ⟨_, WFF.mem_boxHyps_up hU ha,
      WFF.upConjs_subst hU (Subst.homeShift Δ) Subst.ok_homeShift Subst.coh_homeShift
        (fun v _ _ => ⟨_, Subst.homeShift_at v⟩) hl₀ hh hφa⟩

/-- ⭐**The homes along a weakening that keeps the home** (docs §12.79): by Lift along `idRen`,
    the hypotheses weakened. -/
theorem HomeRel.weaken {Γ Γ' Δ Δ' : Ctx} [Δ.NoSlots] [Δ'.NoSlots] (hΓ : Γ'.home = Γ.home)
    (hle : Δ.Le Δ') (e : Δ'.home = Δ.home) {E : List (WFF σ Δ 0)} {E' : List (WFF σ Δ' 0)}
    (hE : ∀ φ ∈ E, WFF.mono hle φ ∈ E') {θ₁ θ₂ : Subst σ Δ} {θ₁' θ₂' : Subst σ Δ'}
    (h₁ : ∀ hU, HEq (θ₁'.home hU) (θ₁.home hU)) (h₂ : ∀ hU, HEq (θ₂'.home hU) (θ₂.home hU))
    (h : HomeRel hO Γ E θ₁ θ₂) : HomeRel hO Γ' E' θ₁' θ₂' := by
  intro hU
  have hr := h hU
  rcases Γ' with ⟨gty, gwit, gwd, gac, g', glk⟩
  change g' = Γ.home at hΓ
  subst hΓ
  rcases Δ' with ⟨dty, dwit, dwd, dac, o', dlk⟩
  change o' = Δ.home at e
  subst e
  have e₁ := eq_of_heq (h₁ hU)
  have e₂ := eq_of_heq (h₂ hU)
  change match Γ.home with
    | none => True
    | some G => HomeRelC hO hU G Δ.home _ _ _ _ _ _ (θ₁'.home hU) (θ₂'.home hU)
  rw [e₁, e₂]
  revert hr
  cases hG : Γ.home with
  | none => intro _; trivial
  | some G =>
      intro hr
      change HomeRelC hO hU G Δ.home Δ.up _ _ _ _ _ _ _ at hr
      refine HomeRelC.liftK hU G (Y := Δ) (Y' := ⟨dty, dwit, dwd, dac, Δ.home, dlk⟩) rfl
        (Subst.idRen _) (Subst.ok_idRen.restrict hle)
        (Subst.coh_idRen.restrict hle) (fun v _ _ => ⟨v, Subst.at_idRen v⟩) (fun _ => rfl)
        (fun hh l₀ hl₀ φ hφ => ?_) hr
      obtain ⟨a, ha, hφa⟩ := List.mem_flatMap.mp hφ
      refine List.mem_flatMap.mpr ⟨_, ?_, WFF.upConjs_subst hU _ (Subst.ok_idRen.restrict hle)
        (Subst.coh_idRen.restrict hle) (fun v _ _ => ⟨v, Subst.at_idRen v⟩) hl₀ hh hφa⟩
      rw [WFF.subst_ren hle _ _ _ _ _ (fun v _ _ => Subst.at_idRen v) a fun _ _ _ _ => rfl]
      exact hE a ha

/-- Two substitutions with the same homes are related at the homes by nothing. -/
theorem HomeRelC.refl (hU : ModalSys.upOn = true) : (G : Ctx) → (o : Option Ctx) → (X : Ctx) →
    (hNX : X.NoSlots) → (hS : Subst.ShiftFits (o.getD Ctx.empty) X) →
    (hX : X.home = (o.getD Ctx.empty).home) → (hN : (o.getD Ctx.empty).SlotsFrom 0) →
    (L : List (WFF σ X 0)) → (st : SubstStack σ o) →
    HomeRelC hO hU G o X hNX hS hX hN L st st
  | ⟨_, _, _, _, none, _⟩, _, _, _, _, _, _, _, _ =>
      ⟨rfl, fun l₁ l₂ e₁ e₂ => by
        rw [e₁] at e₂
        cases e₂
        exact ⟨[], ⟨fun _ _ _ => .same _, fun _ _ _ => .same _⟩, fun _ h _ => absurd h
          List.not_mem_nil⟩⟩
  | ⟨_, _, _, _, some G₁, _⟩, _, _, _, _, _, _, _, _ =>
      ⟨⟨rfl, fun l₁ l₂ e₁ e₂ => by
        rw [e₁] at e₂
        cases e₂
        exact ⟨[], ⟨fun _ _ _ => .same _, fun _ _ _ => .same _⟩, fun _ h _ => absurd h
          List.not_mem_nil⟩⟩, HomeRelC.refl hU G₁ _ _ _ _ _ _ _ _⟩
termination_by structural G => G

theorem HomeRel.of_home_eq {Γ Δ : Ctx} [Δ.NoSlots] {E : List (WFF σ Δ 0)}
    {θ₁ θ₂ : Subst σ Δ} (h : ∀ hU, θ₁.home hU = θ₂.home hU) : HomeRel hO Γ E θ₁ θ₂ := by
  intro hU
  rw [h hU]
  split
  · trivial
  · exact HomeRelC.refl hU _ _ _ _ _ _ _ _ _

/-- The homes' relation for a smaller source's homes. -/
theorem HomeRelC.restrictSrc (hU : ModalSys.upOn = true) : (G G' : Ctx) →
    Ctx.HomeIncl G (some G') → {o : Option Ctx} → {X : Ctx} → {hNX : X.NoSlots} →
    {hS : Subst.ShiftFits (o.getD Ctx.empty) X} → {hX : X.home = (o.getD Ctx.empty).home} →
    {hN : (o.getD Ctx.empty).SlotsFrom 0} → {L : List (WFF σ X 0)} →
    {st₁ st₂ : SubstStack σ o} → HomeRelC hO hU G' o X hNX hS hX hN L st₁ st₂ →
    HomeRelC hO hU G o X hNX hS hX hN L st₁ st₂ := by
  intro G G' hi o X hNX hS hX hN L st₁ st₂ h
  have top : HomeRelTop hO G o X hNX hS hX hN L st₁ st₂ := by
    obtain ⟨htop, hall⟩ := h.top
    refine ⟨htop, fun l₁ l₂ e₁ e₂ => ?_⟩
    obtain ⟨F, hF, hFL⟩ := hall l₁ l₂ e₁ e₂
    have hle := Ctx.HomeIncl.le hi
    exact ⟨F, ⟨fun v T hv => hF.ty v T (hle.ref hv), fun y X hy => hF.wit y X (hle.wit y X hy)⟩,
      hFL⟩
  refine HomeRelC.intro top fun G₁ hG₁ => ?_
  have hi' := (Ctx.HomeIncl.some_iff.mp hi).2.2
  unfold Ctx.HomeRel at hi'
  rw [hG₁] at hi'
  obtain ⟨-, hi₁⟩ := hi'
  cases hG' : G'.home with
  | none => rw [hG'] at hi₁; exact (Ctx.HomeIncl.none_false _ hi₁).elim
  | some G₁' =>
      rw [hG'] at hi₁
      exact HomeRelC.restrictSrc hU G₁ G₁' hi₁ (h.rest hG')
termination_by G => G
decreasing_by all_goals exact Ctx.sizeOf_home_lt hG₁

theorem HomeRel.restrict {Γ Γ' Δ : Ctx} [Δ.NoSlots] (hle : Γ.Le Γ') {E : List (WFF σ Δ 0)}
    {θ₁ θ₂ : Subst σ Δ} (h : HomeRel hO Γ' E θ₁ θ₂) : HomeRel hO Γ E θ₁ θ₂ := by
  intro hU
  have hr := h hU
  have hh := hle.home hU
  unfold Ctx.HomeRel at hh
  revert hr hh
  cases hG : Γ.home with
  | none => intro _ _; trivial
  | some G =>
      intro hr hh
      obtain ⟨-, hi⟩ := hh
      cases hG' : Γ'.home with
      | none => rw [hG'] at hi; exact (Ctx.HomeIncl.none_false _ hi).elim
      | some G' =>
          rw [hG'] at hi hr
          exact HomeRelC.restrictSrc hU G G' hi hr

end Views

/-! ## Proofs of the hypotheses under a box (docs §12.79) -/

section BoxHypsProofs

variable {σ : Signature} {hO : ModalSys.Opt = true}

/-- Related by fewer hypotheses, related by more. -/
theorem Subst.EqRelH.sub {Γ Δ : Ctx} {E E' : List (WFF σ Δ 0)} {θ θ' : Subst σ Δ}
    (h : Subst.EqRelH hO E Γ θ θ') (hE : ∀ φ ∈ E, φ ∈ E') : Subst.EqRelH hO E' Γ θ θ' :=
  ⟨fun v T hv => (h.ty v T hv).sub hE, fun y X hy => (h.wit y X hy).sub hE⟩

/-- Each hypothesis read back home holds under a box, by `up_home` (U2). -/
def Proof.homeUpsAux {Δ : Ctx} [Δ.NoSlots] (hU : ModalSys.upOn = true)
    {M : List (WFF σ Δ 0)} {c : WFF σ Δ.boxIn 0} :
    (E : List (WFF σ Δ 0)) → (∀ φ ∈ E, φ ∈ M) →
    c ∈ E.map (fun χ => WFF.up hU rfl (WFF.subst VarSymb.upShift (Subst.homeShift Δ)
      Subst.ok_homeShift Subst.coh_homeShift Ctx.NoSlots.slots (Ctx.slotsFrom_boxIn_up hU) χ)) →
    Proof σ Δ M (.box c)
  | [], _, h => absurd h List.not_mem_nil
  | χ :: E, hE, h =>
      if hc : c = WFF.up hU rfl (WFF.subst VarSymb.upShift (Subst.homeShift Δ)
          Subst.ok_homeShift Subst.coh_homeShift Ctx.NoSlots.slots
          (Ctx.slotsFrom_boxIn_up hU) χ) then
        Proof.conv (congrArg WFF.box hc.symm)
          (Proof.up_home hU (ModalSys.noT_of_upOn hU) (ModalSys.noFour_of_upOn hU)
            (Proof.lookup (hE χ List.mem_cons_self)))
      else Proof.homeUpsAux hU E (fun φ hφ => hE φ (List.mem_cons_of_mem _ hφ))
        ((List.mem_cons.mp h).resolve_left hc)

/-- ⭐**The hypotheses prove the box of each hypothesis under a box**: conjuncts under boxes by
    `boxedConj`, hypotheses read back home by `up_home`. -/
def Proof.boxedHyp {Δ : Ctx} [Δ.NoSlots] (E : List (WFF σ Δ 0)) {c : WFF σ Δ.boxIn 0}
    (h : c ∈ WFF.boxHyps E) : Proof σ Δ E (.box c) :=
  if h' : c ∈ E.flatMap WFF.boxConjs then Proof.boxedConj E h'
  else if hU : ModalSys.upOn = true then
    Proof.homeUpsAux hU E (fun _ h => h) (by
      have h'' := (List.mem_append.mp h).resolve_left h'
      unfold WFF.homeUps at h''
      rwa [dif_pos hU] at h'')
  else absurd ((List.mem_append.mp h).resolve_left h') (by
    unfold WFF.homeUps
    rw [dif_neg hU]
    exact List.not_mem_nil)

/-- `□` of the hypotheses under a box and one more boxed formula, from the hypotheses and that
    formula's box. -/
def Proof.boxedWithH {Δ : Ctx} [Δ.NoSlots] (E : List (WFF σ Δ 0)) (a : WFF σ Δ.boxIn 0)
    (M : List (WFF σ Δ 0)) (ha : WFF.box a ∈ M) (hE : ∀ φ ∈ E, φ ∈ M) :
    Proofs σ Δ M ((a :: WFF.boxHyps E).map fun χ => WFF.box (Γ := Δ) χ) :=
  Proofs.ofMap (fun χ => WFF.box (Γ := Δ) χ) _ fun c hc =>
    if h : c = a then by
      subst h
      exact Proof.lookup ha
    else Proof.ofSubset hE (Proof.boxedHyp E ((List.mem_cons.mp hc).resolve_left h))

end BoxHypsProofs

/-! ## `EqRelHS` forwards the entry relation -/

section EqRelHSApi

variable {σ : Signature} {hO : ModalSys.Opt = true}

theorem Subst.EqRelHS.ty {Γ Δ : Ctx} [Δ.NoSlots] {E : List (WFF σ Δ 0)} {θ₁ θ₂ : Subst σ Δ}
    (h : Subst.EqRelHS hO E Γ θ₁ θ₂) :
    ∀ v T, Γ.ref v = some T → SubE.EqH hO E T (θ₁.at v) (θ₂.at v) :=
  h.base.ty

theorem Subst.EqRelHS.wit {Γ Δ : Ctx} [Δ.NoSlots] {E : List (WFF σ Δ 0)} {θ₁ θ₂ : Subst σ Δ}
    (h : Subst.EqRelHS hO E Γ θ₁ θ₂) :
    ∀ y X, Γ.wit y = some X → WitE.EqH hO E X (θ₁.wit y) (θ₂.wit y) :=
  h.base.wit

theorem Subst.EqRelHS.restrict {Γ Γ' Δ : Ctx} [Δ.NoSlots] (hle : Γ.Le Γ')
    {E : List (WFF σ Δ 0)} {θ₁ θ₂ : Subst σ Δ} (h : Subst.EqRelHS hO E Γ' θ₁ θ₂) :
    Subst.EqRelHS hO E Γ θ₁ θ₂ :=
  ⟨⟨fun v T hv => h.base.ty v T (hle.ref hv), fun y X hy => h.base.wit y X (hle.wit y X hy)⟩,
    HomeRel.restrict hle h.homes⟩

end EqRelHSApi

/-! ## `EqRelHS` in the views (docs §12.79, L5) -/

section EqRelHSViews

variable {σ : Signature} {hO : ModalSys.Opt = true} {Δ : Ctx} [Δ.NoSlots]
  {E : List (WFF σ Δ 0)} {Γ : Ctx} {θ θ' : Subst σ Δ}

namespace Subst.EqRelHS

theorem box (h : Subst.EqRelHS hO E Γ θ θ') :
    Subst.EqRelHS hO (WFF.boxHyps E) Γ.boxIn θ.box θ'.box :=
  ⟨(Subst.eqRelH_box h.base).sub fun _ hc => WFF.mem_boxHyps_conj hc, HomeRel.box h⟩

theorem toFree (h : Subst.EqRelHS hO E Γ θ θ') {d u : ℕ} (T : VarType)
    (hh : Δ.RootFresh (.free u)) :
    Subst.EqRelHS hO (E.map (WFF.mono (Ctx.le_insert hh T))) (Γ.insert (.bnd d) T)
      (θ.toFree d u T hh) (θ'.toFree d u T hh) :=
  ⟨Subst.eqRelH_toFree h.base T hh, HomeRel.weaken rfl (Ctx.le_insert hh T) rfl
    (fun _ hφ => List.mem_map_of_mem hφ) (fun _ => HEq.rfl) (fun _ => HEq.rfl) h.homes⟩

theorem optIn (h : Subst.EqRelHS hO E Γ θ θ') {y z : VarSymb} (hsame : θ.wit y = θ'.wit y) :
    Subst.EqRelHS hO (E.map (WFF.mono (Ctx.le_optIn Δ z))) (Γ.optIn y) (θ.optIn y z)
      (θ'.optIn y z) :=
  ⟨Subst.eqRelH_optIn h.base hsame, HomeRel.weaken rfl (Ctx.le_optIn Δ z) rfl
    (fun _ hφ => List.mem_map_of_mem hφ) (fun _ => HEq.rfl) (fun _ => HEq.rfl) h.homes⟩

theorem optVal (h : Subst.EqRelHS hO E Γ θ θ') {y : VarSymb} (hsame : θ.wit y = θ'.wit y) :
    Subst.EqRelHS hO E (Γ.optIn y) (θ.optVal y) (θ'.optVal y) :=
  ⟨Subst.eqRelH_optVal h.base hsame, h.homes⟩

theorem optIn₂ (h : Subst.EqRelHS hO E Γ θ θ') {y z₁ z₂ : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) {a₁ a₂ : Ann X} {c₁ : Term σ (Δ.optIn z₁) X a₁}
    {c₂ : Term σ (Δ.optIn z₂) X a₂} (hw₁ : θ.wit y = .tm z₁ c₁) (hw₂ : θ'.wit y = .tm z₂ c₂) :
    Subst.EqRelHS hO (eqHSat hO X (Term.mono (Ctx.le_optIn _ z₂) c₁)
          (Term.mono ((Ctx.le_optIn Δ z₁).optIn z₂) c₂) ++
        E.map (WFF.mono ((Ctx.le_optIn Δ z₁).trans (Ctx.le_optIn _ z₂))))
      (Γ.optIn y) ((θ.optIn y z₁).mono (Ctx.le_optIn _ z₂))
      ((θ'.optIn y z₂).mono ((Ctx.le_optIn Δ z₁).optIn z₂)) :=
  ⟨Subst.eqRelH_optIn₂ h.base hy hw₁ hw₂,
    HomeRel.weaken rfl ((Ctx.le_optIn Δ z₁).trans (Ctx.le_optIn _ z₂)) rfl
      (fun _ hφ => List.mem_append_right _ (List.mem_map_of_mem hφ))
      (fun hU => Subst.mono_home_self (θ.optIn y z₁) (Ctx.le_optIn _ z₂) rfl hU)
      (fun hU => Subst.mono_home_self (θ'.optIn y z₂) ((Ctx.le_optIn Δ z₁).optIn z₂) rfl hU)
      h.homes⟩

theorem optInVal (h : Subst.EqRelHS hO E Γ θ θ') {y z : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) {a b : Ann X} {c : Term σ (Δ.optIn z) X a} {t : Term σ Δ X b}
    (hw₁ : θ.wit y = .tm z c) (hw₂ : θ'.wit y = .val t) :
    Subst.EqRelHS hO (eqHSat hO X c (Term.mono (Ctx.le_optIn Δ z) t) ++
        E.map (WFF.mono (Ctx.le_optIn Δ z)))
      (Γ.optIn y) (θ.optIn y z) ((θ'.optVal y).mono (Ctx.le_optIn Δ z)) :=
  ⟨Subst.eqRelH_optInVal h.base hy hw₁ hw₂,
    HomeRel.weaken rfl (Ctx.le_optIn Δ z) rfl
      (fun _ hφ => List.mem_append_right _ (List.mem_map_of_mem hφ))
      (fun _ => HEq.rfl) (fun hU => Subst.mono_home_self (θ'.optVal y) (Ctx.le_optIn Δ z) rfl hU)
      h.homes⟩

/-- The identity kind needs T, which `⇑` excludes: its homes' part is vacuous. -/
theorem of_T (hT : ModalSys.T = true) {Δ' : Ctx} [Δ'.NoSlots] {E' : List (WFF σ Δ' 0)}
    {Γ' : Ctx} {θ₁ θ₂ : Subst σ Δ'} (h : Subst.EqRelH hO E' Γ' θ₁ θ₂) :
    Subst.EqRelHS hO E' Γ' θ₁ θ₂ :=
  ⟨h, fun hU => absurd hT (by rw [ModalSys.noT_of_upOn hU]; decide)⟩

theorem dia (h : Subst.EqRelHS hO E Γ θ θ') {x z : VarSymb} (hsame : θ.at x = θ'.at x) :
    Subst.EqRelHS hO ((WFF.boxHyps E).map (WFF.mono (Ctx.le_boxIn_diaIn Δ z))) (Γ.diaIn x)
      (θ.dia x z) (θ'.dia x z) :=
  ⟨(Subst.eqRelH_dia h.base hsame).sub fun φ hφ => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ
      exact List.mem_map_of_mem (WFF.mem_boxHyps_conj hc),
    HomeRel.weaken (Γ := Γ.boxIn) rfl (Ctx.le_boxIn_diaIn Δ z) rfl
      (fun _ hφ => List.mem_map_of_mem hφ) (fun _ => HEq.rfl) (fun _ => HEq.rfl)
      (HomeRel.box h)⟩

theorem dia₂ (hk : ModalSys.keepOpt = false) (h : Subst.EqRelHS hO E Γ θ θ')
    {x x₁ x₂ : VarSymb} {X : VarType} (hrx : Γ.ref x = some (.VTypeDia X))
    (hx₁ : ∃ Y, Δ.ref x₁ = some (.VTypeDia Y)) (hx₂ : ∃ Y, Δ.ref x₂ = some (.VTypeDia Y))
    {a₁ a₂ : Ann X} {b₁ : Term σ (Δ.diaIn x₁) X a₁} {b₂ : Term σ (Δ.diaIn x₂) X a₂}
    (he₁ : θ.at x = .tm (.diatm x₁ hx₁ b₁)) (he₂ : θ'.at x = .tm (.diatm x₂ hx₂ b₂)) :
    Subst.EqRelHS hO (eqHSat hO X (Term.mono (Ctx.le_diaIn_optIn₂ hO hx₁ x₂) b₁)
          (Term.mono (Ctx.le_diaIn_optIn₂' hO x₁ hx₂) b₂) ++
        (WFF.boxHyps E).map
          (WFF.mono ((Ctx.le_optIn Δ.boxIn x₁).trans (Ctx.le_optIn _ x₂))))
      (Γ.diaIn x) ((θ.dia x x₁).mono (Ctx.le_diaIn_optIn₂ hO hx₁ x₂))
      ((θ'.dia x x₂).mono (Ctx.le_diaIn_optIn₂' hO x₁ hx₂)) :=
  ⟨(Subst.eqRelH_dia₂ hk h.base hrx hx₁ hx₂ he₁ he₂).sub fun φ hφ => by
      rcases List.mem_append.mp hφ with hφ | hφ
      · exact List.mem_append_left _ hφ
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ
        exact List.mem_append_right _ (List.mem_map_of_mem (WFF.mem_boxHyps_conj hc)),
    HomeRel.weaken (Γ := Γ.boxIn) (θ₁ := θ.box) (θ₂ := θ'.box) rfl
      ((Ctx.le_optIn Δ.boxIn x₁).trans (Ctx.le_optIn _ x₂)) rfl
      (fun _ hφ => List.mem_append_right _ (List.mem_map_of_mem hφ))
      (fun hU => Subst.mono_home_self (θ.dia x x₁) (Ctx.le_diaIn_optIn₂ hO hx₁ x₂) rfl hU)
      (fun hU => Subst.mono_home_self (θ'.dia x x₂) (Ctx.le_diaIn_optIn₂' hO x₁ hx₂) rfl hU)
      (HomeRel.box h)⟩

end Subst.EqRelHS

end EqRelHSViews

/-- Related substitutions have their home tops present together. -/
theorem Subst.EqRelHS.tops {σ : Signature} {hO : ModalSys.Opt = true} {Γ Δ : Ctx} [Δ.NoSlots]
    {E : List (WFF σ Δ 0)} {θ₁ θ₂ : Subst σ Δ} (h : Subst.EqRelHS hO E Γ θ₁ θ₂)
    (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true) :
    (θ₁.home hU).topD.isSome = (θ₂.home hU).topD.isSome := by
  obtain ⟨G, hG⟩ := Option.isSome_iff_exists.mp hh
  have := h.homes hU
  simp only [hG] at this
  exact this.top.1

end V12M
