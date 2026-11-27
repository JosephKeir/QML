import QML.QML_v12m_SubstShift
import QML.QML_v12m_SubstId

/-!
# QML v12m — shifts as substitutions, with witnesses

A shift is a substitution: the identity read at the shifted addresses (`Subst.atShiftW`), each
witness at its shifted witness (`shiftW`).  `GK.shiftD` used this without `◇⁰`; the nested
calculus with 4 needs it with witnesses and at contexts whose addresses lie at many levels
(docs §12.60, step 2).

* `Ctx.Leveled` (moved from `QML_v12m_GKShift`): every declared address lies a fixed number of
  levels below its root.
* `Subst.atShiftW`, `Subst.shiftIdxW`, `ok_atShiftW`, `coh_atShiftW`, `preShift_atShiftW`,
  `Ctx.Shifts.dia_shiftW` (moved from `QML_v12m_GViewA`): one-level views.
* ⭐`Subst.coh_atShiftWL`: any leveling, witnesses one level above the items (as in a `□` view).
* ⭐`WFF.shift_eq_subst`: a shift is the substitution of the shifted identity.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- No witness in `Γ`: `Opt` off, or a view with no arrow witnesses. -/
macro "nowit_triv" : tactic => `(tactic| first
  | exact fun hO => absurd hO (by rw [show ModalSys.Opt = false by opt_off]; decide)
  | (intro _ _ _ h; nowit_at h))

/-- No identity content declared in `Γ`: a `□` view, or a `◇` view with `keepOpt` off. -/
macro "noat_triv" : tactic => `(tactic| first
  | (intro _ _ h; cases h; done)
  | exact fun _ _ h => absurd (Ctx.diaIn_at h).1
      (by rw [show ModalSys.keepOpt = false by keepopt_off]; decide))

theorem WitE.lands_cons {Δ : Ctx} : ∀ {e : WitE σ Δ} {s : Step} {q : List Step},
    e.Lands (s :: q) → s = .dia := by
  intro e s q h
  cases e <;> cases s <;> first | rfl | exact (h : False).elim

/-! ## Leveled contexts -/

namespace Ctx

/-- Every declared address of `Γ` lies `L r` level steps below its root `r`. -/
def Leveled (Γ : Ctx) (L : Root → ℕ) : Prop :=
  ∀ v T, v.lastProj = false → Γ v = some T → Step.levels v.path = L v.rt

theorem Leveled.ref {Γ : Ctx} {L : Root → ℕ} (h : Γ.Leveled L) :
    ∀ {v : VarSymb} {T : VarType}, Γ.ref v = some T → Step.levels v.path = L v.rt
  | .root _, T, hv => h _ T rfl hv
  | .step v s, T, hv => by
      by_cases hs : s.isStruct = true
      · rw [Γ.ref_step_proj v hs] at hv
        cases hT : Γ.ref v with
        | none => rw [hT] at hv; cases hv
        | some T' =>
            change Step.levels (v.path ++ [s]) = L v.rt
            rw [Step.levels_append, h.ref hT]
            simp [Step.levels, Step.isProj_of_isStruct hs]
      · rw [Γ.ref_step_nonproj v hs] at hv
        exact h _ T (Bool.eq_false_iff.mpr hs) hv

theorem Leveled.levels_step {Γ : Ctx} {L : Root → ℕ} (h : Γ.Leveled L) {u : VarSymb}
    {s : Step} (hs : s.isProj = false) {T : VarType} (hu : Γ.ref u = some T) :
    Step.levels (VarSymb.step u s).path = L u.rt + 1 := by
  change Step.levels (u.path ++ [s]) = _
  rw [Step.levels_append, h.ref hu]
  simp [Step.levels, hs]

theorem Leveled.boxIn {Γ : Ctx} {L : Root → ℕ} (h : Γ.Leveled L) :
    Γ.boxIn.Leveled (fun r => L r + 1) := by
  intro v T _ hv
  match v, hv with
  | .step u .box, hv => exact h.levels_step rfl (boxIn_box hv).2
  | .step u .keep, hv => exact h.levels_step rfl (boxIn_keep hv).2.1
  | .root _, hv => cases hv
  | .step _ .fst, hv => cases hv
  | .step _ .snd, hv => cases hv
  | .step _ .dia, hv => cases hv
  | .step _ .here, hv => cases hv

theorem Leveled.diaIn {Γ : Ctx} {L : Root → ℕ} (h : Γ.Leveled L) (x : VarSymb)
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    (Γ.diaIn x).Leveled (fun r => L r + 1) := by
  intro v T hlp hv
  match v, hv with
  | .step u .at, hv =>
      have := (Ctx.diaIn_at hv).1
      rw [hk] at this
      cases this
  | .step u .dia, hv =>
      obtain ⟨-, rfl, hv⟩ := Ctx.diaIn_dia hv
      exact h.levels_step rfl hv
  | .step u .box, hv => exact h.boxIn _ T hlp hv
  | .step u .keep, hv => exact h.boxIn _ T hlp hv
  | .root _, hv => cases hv
  | .step _ .fst, hv => cases hv
  | .step _ .snd, hv => cases hv
  | .step _ .here, hv => cases hv

omit [ModalSys] in
theorem Leveled.insert {Γ : Ctx} {L : Root → ℕ} (h : Γ.Leveled L) {r : Root}
    (hr : Γ.RootFresh r) (T : VarType) : (Γ.insert r T).Leveled (Function.update L r 0) := by
  intro v U hlp hv
  simp only [Ctx.insert] at hv
  split_ifs at hv with hvr
  · subst hvr
    simp [VarSymb.path, Step.levels, VarSymb.rt]
  · have hne : v.rt ≠ r := fun he => by rw [hr v he] at hv; cases hv
    rw [Function.update_of_ne hne]
    exact h v U hlp hv

end Ctx

namespace Subst

variable {Δ : Ctx}

variable {σ : Signature} {Δ : Ctx}

/-- `atShift` with witness entries: a witness read at its shifted witness. -/
def atShiftW (Ψ : Subst σ Δ) : Subst σ Δ where
  ty v := Ψ.at (v.shift 0)
  wit y := Ψ.wit (y.shiftW 0)

theorem at_atShiftW (Ψ : Subst σ Δ) : ∀ v : VarSymb, (atShiftW Ψ).at v = Ψ.at (v.shift 0)
  | .root _ => rfl
  | .step v s => by
      by_cases hs : s.isStruct = true
      · change (if s.isStruct then ((atShiftW Ψ).at v).proj s else _) = _
        rw [if_pos hs, at_atShiftW Ψ v, VarSymb.shift_proj (Step.isProj_of_isStruct hs)]
        change _ = (if s.isStruct then (Ψ.at (v.shift 0)).proj s else _)
        rw [if_pos hs]
      · rw [at_nonproj _ (show (VarSymb.step v s).lastProj = false from
          Bool.eq_false_iff.mpr hs)]
        rfl

/-- `atShift`'s index map, a witness's own index (a level-free address) at its shifted witness. -/
def shiftIdxW (ι : VarSymb → VarSymb) (y : VarSymb) : VarSymb :=
  if Step.levels y.path = 0 then ι (y.shiftW 0) else ι (y.shift (Step.levels y.path - 1))

theorem ok_atShiftW {Γ Γ' : Ctx} (C : Ctx.Shifts 0 Γ Γ') {Ψ : Subst σ Δ} (hΨ : Ok Γ' Ψ) :
    Ok Γ (atShiftW Ψ) :=
  ⟨fun v T hlp hv => okRef_at hΨ (C v T ((Ctx.ref_nonproj Γ hlp).trans hv)),
    fun hO y X h => hΨ.2 hO _ X (C.wit y X h)⟩

/-- A shift sends a witness's content to its shifted witness's. -/
theorem _root_.V12M.Ctx.Shifts.dia_shiftW {Γ Γ' : Ctx} (C : Ctx.Shifts 0 Γ Γ') {y : VarSymb}
    {X : VarType}
    (h : Γ (.step y .dia) = some X) : Γ' (.step (y.shiftW 0) .dia) = some X := by
  have := C.ty _ _ ((Ctx.ref_nonproj Γ rfl).trans h)
  rw [VarSymb.shift_dia_shiftW] at this
  exact (Ctx.ref_nonproj Γ' rfl).symm.trans this

/-- ⭐**`atShift` with witnesses is coherent**: items as `coh_atShift`; a witness's own paths land
    at its shifted witness's (`shift_dia_shiftW`). -/
theorem coh_atShiftW {Γ Γ' : Ctx} (C : Ctx.Shifts 0 Γ Γ') {Ψ : Subst σ Δ} (hΨ : Ok Γ' Ψ)
    {ι : VarSymb → VarSymb} (hc : Coh ι Γ' Ψ)
    (hlv : ∀ v T, v.lastProj = false → Γ v = some T → Step.levels v.path = 1)
    (hwp : ∀ y X, Γ.wit y = some X → Step.levels y.path = 0)
    (hat : ∀ y X, Γ (.step y .at) = some X → False := by noat_triv) :
    Coh (shiftIdxW ι) Γ (atShiftW Ψ) := by
  refine coh_of (ok_atShiftW C hΨ) (fun v T hlp hv p _ => ?_) (fun hO y X hy p hp _ => ?_)
    (fun hO y X z hy hd hz => ?_) (fun hO y X z hy hd hz hw => ?_)
    (fun y X _ _ h => (hat y X h).elim) (fun y X _ _ h => (hat y X h).elim)
    (fun hU => absurd C.hF (by rw [ModalSys.noFour_of_upOn hU]; decide))
  · change (Ψ.at (v.shift 0)).idxAlong p = _
    rw [hc _ _ (C v T ((Ctx.ref_nonproj Γ hlp).trans hv)) p (by up_free)]
    unfold shiftIdxW
    rw [VarSymb.ext_path, Step.levels_append, hlv v T hlp hv, if_neg (by omega),
      show 1 + Step.levels p - 1 = 0 + Step.levels p by omega, VarSymb.shift_ext]
  · change (Ψ.wit (y.shiftW 0)).Lands p at hp
    change (Ψ.wit (y.shiftW 0)).idxAlong p = _
    rw [hc.wit hO _ X (C.wit y X hy) p hp (by up_free)]
    have hl0 := hwp y X hy
    rcases p with _ | ⟨s, k⟩
    · unfold shiftIdxW
      rw [if_pos (by simpa using hl0)]
      rfl
    · obtain rfl := WitE.lands_cons hp
      unfold shiftIdxW
      have hlk : Step.levels (y.ext (.dia :: k)).path = 1 + Step.levels k := by
        rw [VarSymb.ext_path, Step.levels_append, hl0, Step.levels_cons, if_neg (by decide)]
        omega
      rw [hlk, if_neg (by omega), show 1 + Step.levels k - 1 = 0 + Step.levels k by omega]
      change ι ((VarSymb.step (y.shiftW 0) .dia).ext k) =
        ι (((VarSymb.step y .dia).ext k).shift (0 + Step.levels k))
      rw [VarSymb.shift_ext, VarSymb.shift_dia_shiftW]
  · change (Ψ.at ((VarSymb.step y .dia).shift 0)).mono _ = (Ψ.wit (y.shiftW 0)).optBody z
    rw [VarSymb.shift_dia_shiftW, Subst.at_nonproj _ rfl]
    exact hc.opened hO (y.shiftW 0) X z (C.wit y X hy) (C.dia_shiftW hd) hz
  · exact hc.openedTo hO (y.shiftW 0) X z (C.wit y X hy) (C.dia_shiftW hd) hz hw

theorem preShift_atShiftW (Γ : Ctx) (Ψ : Subst σ Δ) : PreShift 0 Γ Ψ (atShiftW Ψ) :=
  fun v _ _ => by
    rw [at_atShiftW]
    exact .refl _

end Subst

namespace Subst

variable {Δ : Ctx}

/-- `shiftIdxW` for any leveling `L`: a witness (one level above its root's items) at its
    shifted witness, an address with level steps past its root's level shifted just after it. -/
def shiftIdxWL (L : Root → ℕ) (ι : VarSymb → VarSymb) (y : VarSymb) : VarSymb :=
  if Step.levels y.path + 1 = L y.rt then ι (y.shiftW 0)
  else ι (y.shift (Step.levels y.path - L y.rt))

/-- ⭐**The shifted identity is coherent at any leveling**, witnesses one level above the items
    (as in a `□` view). -/
theorem coh_atShiftWL {Γ Γ' : Ctx} (C : Ctx.Shifts 0 Γ Γ') {Ψ : Subst σ Δ} (hΨ : Ok Γ' Ψ)
    {ι : VarSymb → VarSymb} (hc : Coh ι Γ' Ψ) {L : Root → ℕ} (hlv : Γ.Leveled L)
    (hwp : ∀ y X, Γ.wit y = some X → Step.levels y.path + 1 = L y.rt)
    (hat : ∀ y X, Γ (.step y .at) = some X → False) :
    Coh (shiftIdxWL L ι) Γ (atShiftW Ψ) := by
  refine coh_of (ok_atShiftW C hΨ) (fun v T hlp hv p _ => ?_) (fun hO y X hy p hp _ => ?_)
    (fun hO y X z hy hd hz => ?_) (fun hO y X z hy hd hz hw => ?_)
    (fun y X _ _ h => (hat y X h).elim) (fun y X _ _ h => (hat y X h).elim)
    (fun hU => absurd C.hF (by rw [ModalSys.noFour_of_upOn hU]; decide))
  · change (Ψ.at (v.shift 0)).idxAlong p = _
    rw [hc _ _ (C v T ((Ctx.ref_nonproj Γ hlp).trans hv)) p (by up_free)]
    have hl := hlv v T hlp hv
    unfold shiftIdxWL
    rw [VarSymb.ext_path, VarSymb.ext_rt, Step.levels_append, hl, if_neg (by omega),
      show L v.rt + Step.levels p - L v.rt = 0 + Step.levels p by omega, VarSymb.shift_ext]
  · change (Ψ.wit (y.shiftW 0)).Lands p at hp
    change (Ψ.wit (y.shiftW 0)).idxAlong p = _
    rw [hc.wit hO _ X (C.wit y X hy) p hp (by up_free)]
    have hl0 := hwp y X hy
    rcases p with _ | ⟨s, k⟩
    · unfold shiftIdxWL
      rw [if_pos (by simpa using hl0)]
      rfl
    · obtain rfl := WitE.lands_cons hp
      unfold shiftIdxWL
      have hlk : Step.levels (y.ext (.dia :: k)).path = Step.levels y.path + 1 + Step.levels k := by
        rw [VarSymb.ext_path, Step.levels_append, Step.levels_cons, if_neg (by decide)]
        omega
      rw [hlk, VarSymb.ext_rt, if_neg (by omega),
        show Step.levels y.path + 1 + Step.levels k - L y.rt = 0 + Step.levels k by omega]
      change ι ((VarSymb.step (y.shiftW 0) .dia).ext k) =
        ι (((VarSymb.step y .dia).ext k).shift (0 + Step.levels k))
      rw [VarSymb.shift_ext, VarSymb.shift_dia_shiftW]
  · change (Ψ.at ((VarSymb.step y .dia).shift 0)).mono _ = (Ψ.wit (y.shiftW 0)).optBody z
    rw [VarSymb.shift_dia_shiftW, Subst.at_nonproj _ rfl]
    exact hc.opened hO (y.shiftW 0) X z (C.wit y X hy) (C.dia_shiftW hd) hz
  · exact hc.openedTo hO (y.shiftW 0) X z (C.wit y X hy) (C.dia_shiftW hd) hz hw

end Subst

/-- ⭐**A shift is a substitution**: the shifted identity's. -/
theorem WFF.shift_eq_subst {Γ Γ' : Ctx} (C : Ctx.Shifts 0 Γ Γ') (hΓ : Γ.SlotsFrom 0)
    (hΓ' : Γ'.SlotsFrom 0) {ι' : VarSymb → VarSymb}
    (hok : Subst.Ok Γ (Subst.atShiftW (Subst.idS σ Γ')))
    (hc : Subst.Coh ι' Γ (Subst.atShiftW (Subst.idS σ Γ'))) (φ : WFF σ Γ 0) :
    WFF.shift C hΓ φ = WFF.subst ι' (Subst.atShiftW (Subst.idS σ Γ')) hok hc hΓ hΓ' φ :=
  (WFF.subst_id Subst.ok_idS Subst.coh_idS hΓ' _).symm.trans
    (WFF.subst_shift C hΓ hΓ' (Subst.idS σ Γ') Subst.ok_idS Subst.coh_idS _ hok hc hΓ'
      (Subst.preShift_atShiftW Γ _) φ (fun _ _ _ _ => .refl _))

end V12M
