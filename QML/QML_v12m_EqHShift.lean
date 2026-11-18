import QML.QML_v12m_EqH
import QML.QML_v12m_ShiftSubst

/-!
# QML v12m — heterogeneous equality `≡` under 4's shift

What Leibniz along `≡` needs under 4 (docs §12.56, step 2a): the `□` view of a context with 4 shows
kept items `u.keep`, whose entries are the shifted ones (`SubE.keepE`), so the hypotheses relating
them are the shifted `≡`s, boxed once more — what `four_box` gives.

* ⭐`WFF.shift_eqH`: shifting commutes with `≡` at every type, as `WFF.collapse_eqH` does for
  collapsing.  At `◇` types the witnesses sit under `□`, one level further in, where the shift
  is at the next level: an arrow witness `x` goes to `x.shift k`, and under T and 4 with `Opt`
  the kept `x.keep` to `(x.shift k).keep`.
* `eqHSat_shift`: and with `eqHSat`, T's readings at the world itself included
  (`Term.shift_collapse`).
-/

namespace V12M

variable [ModalSys]

/-- ⭐**Shifting commutes with `≡`** at every type: each clause is the corresponding clause of
    `WFF.shift`. -/
theorem WFF.shift_eqH {σ : Signature} {d : ℕ} (hO : ModalSys.Opt = true) : {k : ℕ} →
    {Γ₁ Γ₂ : Ctx} → (h : Ctx.Shifts k Γ₁ Γ₂) → (hs : Γ₁.SlotsFrom d) → (T : VarType) →
    {a b : Ann T} → (t : Term σ Γ₁ T a) → (s : Term σ Γ₁ T b) →
    WFF.shift h hs (eqH hO T t s : WFF σ Γ₁ d) = eqH hO T (Term.shift h t) (Term.shift h s)
  | _, _, _, h, hs, .Var, .var, .var, t, s =>
      (congrArg (WFF.shift h hs) (eqH_Var hO t s)).trans (eqH_Var hO _ _).symm
  | _, _, _, _, _, .VTypeOne, _, _, .unit, .unit => rfl
  | _, _, _, h, hs, .VTypeProd A B, .prod _ _, .prod _ _, .pair t₁ t₂, .pair s₁ s₂ => by
      change WFF.and (WFF.shift h hs (eqH hO A t₁ s₁)) (WFF.shift h hs (eqH hO B t₂ s₂)) = _
      rw [WFF.shift_eqH hO h hs A, WFF.shift_eqH hO h hs B]
      rfl
  | _, _, _, h, hs, .VTypeBox A, .box _, .box _, .boxtm t, .boxtm s => by
      change WFF.box (WFF.shift h.boxIn hs.boxIn (eqH hO A t s)) = _
      rw [WFF.shift_eqH hO h.boxIn hs.boxIn A]
      rfl
  | k, Γ₁, Γ₂, h, hs, .VTypeDia A, .dia x _, .dia x' _, .diatm _ hx t, .diatm _ hx' s => by
      have hxs : ∃ Y, Γ₂.ref (x.shift k) = some (.VTypeDia Y) := hx.imp fun _ hY => h x _ hY
      have hxs' : ∃ Y, Γ₂.ref (x'.shift k) = some (.VTypeDia Y) :=
        hx'.imp fun _ hY => h x' _ hY
      change _ = (eqH hO (.VTypeDia A) (Term.diatm (x.shift k) hxs (Term.shift (h.diaIn x) t))
        (Term.diatm (x'.shift k) hxs' (Term.shift (h.diaIn x') s)) : WFF σ Γ₂ d)
      by_cases hk : ModalSys.keepOpt = true
      · -- the kept objects at the identity: `x.keep` shifts one level in to `(x.shift k).keep`
        rw [eqH_diaT hO hk hx hx' t s, eqH_diaT hO hk hxs hxs']
        obtain ⟨X, hX⟩ := Ctx.boxIn_witT_keep hk hx
        obtain ⟨X', hX'⟩ := Ctx.boxIn_witT_keep hk hx'
        have C : Ctx.Shifts (k + 1)
            ((Γ₁.boxIn.optInT (.step x .keep)).optInT (.step x' .keep))
            ((Γ₂.boxIn.optInT (.step (x.shift k) .keep)).optInT
              (.step (x'.shift k) .keep)) :=
          (h.boxIn.optInT hX).optInT ((Ctx.le_optInT _ _).witT hX')
        have ht : Term.shift C (Term.mono (Ctx.le_optInT _ _)
              (Term.mono (Ctx.le_diaIn_optInT hk _ x) t)) =
            Term.mono (Ctx.le_optInT _ _)
              (Term.mono (Ctx.le_diaIn_optInT hk _ (x.shift k)) (Term.shift (h.diaIn x) t)) := by
          rw [Term.mono_mono, Term.mono_mono, Term.shift_mono (h.diaIn x) C _
            ((Ctx.le_diaIn_optInT hk _ _).trans (Ctx.le_optInT _ _))]
        have hs' : Term.shift C (Term.mono ((Ctx.le_optInT _ _).optInT _)
              (Term.mono (Ctx.le_diaIn_optInT hk _ x') s)) =
            Term.mono ((Ctx.le_optInT _ _).optInT _)
              (Term.mono (Ctx.le_diaIn_optInT hk _ (x'.shift k))
                (Term.shift (h.diaIn x') s)) := by
          rw [Term.mono_mono, Term.mono_mono, Term.shift_mono (h.diaIn x') C _
            ((Ctx.le_diaIn_optInT hk _ _).trans ((Ctx.le_optInT _ _).optInT _))]
        change WFF.box (WFF.imp (WFF.or _ _) (WFF.optx hO .ident _ _ (WFF.optx hO .ident _ _
          (WFF.shift C _ (eqH hO A _ _))))) = _
        rw [WFF.shift_eqH hO C _ A, ht, hs']
        rfl
      · have hk : ModalSys.keepOpt = false := Bool.eq_false_iff.mpr hk
        rw [eqH_dia hO hx hx' t s hk, eqH_dia hO hxs hxs' _ _ hk]
        obtain ⟨X, hX⟩ := Ctx.boxIn_wit_of hO hx hk
        obtain ⟨X', hX'⟩ := Ctx.boxIn_wit_of hO hx' hk
        have C : Ctx.Shifts (k + 1) ((Γ₁.boxIn.optIn x).optIn x')
            ((Γ₂.boxIn.optIn (x.shift k)).optIn (x'.shift k)) :=
          (h.boxIn.optIn hX).optIn ((Ctx.le_optIn _ x).wit _ _ hX')
        have ht : Term.shift C (Term.mono (Ctx.le_optIn _ x')
              (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx hk) t)) =
            Term.mono (Ctx.le_optIn _ (x'.shift k))
              (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hxs hk) (Term.shift (h.diaIn x) t)) := by
          rw [Term.mono_mono, Term.mono_mono, Term.shift_mono (h.diaIn x) C _
            ((Ctx.le_diaIn_boxIn_optIn' hO hxs hk).trans (Ctx.le_optIn _ _))]
        have hs' : Term.shift C (Term.mono ((Ctx.le_optIn _ x).optIn x')
              (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx' hk) s)) =
            Term.mono ((Ctx.le_optIn _ (x.shift k)).optIn (x'.shift k))
              (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hxs' hk)
                (Term.shift (h.diaIn x') s)) := by
          rw [Term.mono_mono, Term.mono_mono, Term.shift_mono (h.diaIn x') C _
            ((Ctx.le_diaIn_boxIn_optIn' hO hxs' hk).trans ((Ctx.le_optIn _ _).optIn _))]
        change WFF.box (WFF.imp (WFF.or _ _) (WFF.optx hO .arrow _ _ (WFF.optx hO .arrow _ _
          (WFF.shift C _ (eqH hO A _ _))))) = _
        rw [WFF.shift_eqH hO C _ A, ht, hs']
        rfl

/-- `eqHSat` depends on its terms only up to their annotations. -/
theorem eqHSat_sig {σ : Signature} (hO : ModalSys.Opt = true) {Γ : Ctx} (T : VarType)
    {p p' q q' : Σ a : Ann T, Term σ Γ T a} (hp : p = p') (hq : q = q') :
    eqHSat hO T p.2 q.2 = eqHSat hO T p'.2 q'.2 := by
  subst hp hq
  rfl

/-- ⭐**Shifting commutes with `eqHSat`**, T's readings at the world itself included: shifting
    at the next level and collapsing at `0` commute (`Term.shift_collapse`). -/
theorem eqHSat_shift {σ : Signature} (hO : ModalSys.Opt = true) : {k : ℕ} → {Γ₁ Γ₂ : Ctx} →
    (h : Ctx.Shifts k Γ₁ Γ₂) → (hs : Γ₁.SlotsFrom 0) → (T : VarType) → {a b : Ann T} →
    (t : Term σ Γ₁ T a) → (s : Term σ Γ₁ T b) →
    (eqHSat hO T t s).map (WFF.shift h hs) = eqHSat hO T (Term.shift h t) (Term.shift h s)
  | _, _, _, h, hs, .VTypeProd A B, .prod _ _, .prod _ _, .pair t₁ t₂, .pair s₁ s₂ => by
      change (eqHSat hO A t₁ s₁ ++ eqHSat hO B t₂ s₂).map _ =
        eqHSat hO A (Term.shift h t₁) (Term.shift h s₁) ++
          eqHSat hO B (Term.shift h t₂) (Term.shift h s₂)
      rw [List.map_append, eqHSat_shift hO h hs A, eqHSat_shift hO h hs B]
  | _, Γ₁, Γ₂, h, hs, .VTypeBox A, .box _, .box _, .boxtm t, .boxtm s => by
      change ((eqHSat hO A t s).map (fun c => WFF.box (Γ := Γ₁) c) ++
          (if hT : ModalSys.T = true then
            eqHSat hO A (Term.collapse (Ctx.collapses_boxIn_self hT Γ₁) t)
              (Term.collapse (Ctx.collapses_boxIn_self hT Γ₁) s) else [])).map
            (WFF.shift h hs) =
        (eqHSat hO A (Term.shift h.boxIn t) (Term.shift h.boxIn s)).map
            (fun c => WFF.box (Γ := Γ₂) c) ++
          (if hT : ModalSys.T = true then
            eqHSat hO A (Term.collapse (Ctx.collapses_boxIn_self hT Γ₂) (Term.shift h.boxIn t))
              (Term.collapse (Ctx.collapses_boxIn_self hT Γ₂) (Term.shift h.boxIn s)) else [])
      rw [List.map_append, List.map_map, ← eqHSat_shift hO h.boxIn hs.boxIn A, List.map_map]
      congr 1
      by_cases hT : ModalSys.T = true
      · rw [dif_pos hT, dif_pos hT, eqHSat_shift hO h hs A]
        exact eqHSat_sig hO A
          (Term.shift_collapse (k := _) (m := 0) h.boxIn (Ctx.collapses_boxIn_self hT Γ₂)
            (Ctx.collapses_boxIn_self hT Γ₁) h t).symm
          (Term.shift_collapse (k := _) (m := 0) h.boxIn (Ctx.collapses_boxIn_self hT Γ₂)
            (Ctx.collapses_boxIn_self hT Γ₁) h s).symm
      · rw [dif_neg hT, dif_neg hT]
        rfl
  | _, _, _, h, hs, .Var, _, _, t, s => by
      change [WFF.shift h hs (eqH hO .Var t s)] = [eqH hO .Var (Term.shift h t) (Term.shift h s)]
      rw [WFF.shift_eqH]
  | _, _, _, h, hs, .VTypeOne, _, _, t, s => by
      change [WFF.shift h hs (eqH hO .VTypeOne t s)] =
        [eqH hO .VTypeOne (Term.shift h t) (Term.shift h s)]
      rw [WFF.shift_eqH]
  | _, _, _, h, hs, .VTypeDia A, _, _, t, s => by
      change [WFF.shift h hs (eqH hO (.VTypeDia A) t s)] =
        [eqH hO (.VTypeDia A) (Term.shift h t) (Term.shift h s)]
      rw [WFF.shift_eqH]

/-- Under T and 4 the `□` view shows only kept items (`keepOnly`), so shifting then collapsing at
    level `0` leaves its addresses as they were: `u.keep ↦ u.keep.keep ↦ u.keep`. -/
theorem Ctx.shiftCollapseId_boxIn_zero (hk : ModalSys.keepOnly = true) (Γ : Ctx) :
    Γ.boxIn.ShiftCollapseId 0 := by
  refine Ctx.ShiftCollapseId.of_raw ?_
  intro v T _ hv
  match v with
  | .step u .box =>
      have := (Ctx.boxIn_box hv).1
      rw [hk] at this
      cases this
  | .step u .keep => rw [VarSymb.shift_level_zero rfl, VarSymb.collapse_keep_zero]
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv
  | .step _ .at => cases hv

/-- ⭐**`≡` between kept possible objects** (4): in the `□` view, `≡` at `◇` of the entries kept
    from `◇_x t`, `◇_{x'} s` (`SubE.keepE`: along `x.keep`, the bodies shifted) is `□` of the
    original's witness equality shifted at level `0` — what `four_box` gives from `□ W`. -/
theorem eqH_dia_keep {σ : Signature} (hO : ModalSys.Opt = true) (hF : ModalSys.Four = true)
    {Δ : Ctx} {A : VarType} {x x' : VarSymb} {a b : Ann A}
    (hx : ∃ X, Δ.ref x = some (.VTypeDia X)) (hx' : ∃ X, Δ.ref x' = some (.VTypeDia X))
    (t : Term σ (Δ.diaIn x) A a) (s : Term σ (Δ.diaIn x') A b) (W : WFF σ Δ.boxIn 0)
    (hW : (eqH hO (.VTypeDia A) (Term.diatm x hx t) (Term.diatm x' hx' s) : WFF σ Δ 0) = .box W)
    (hs : Δ.boxIn.SlotsFrom 0) :
    (eqH hO (.VTypeDia A) (Term.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
        (Term.shift (Ctx.shifts_diaIn_keep hF Δ x) t))
      (Term.diatm (.step x' .keep) (Ctx.exists_keep_dia hF hx')
        (Term.shift (Ctx.shifts_diaIn_keep hF Δ x') s)) : WFF σ Δ.boxIn 0) =
      .box (WFF.shift (Ctx.shifts_boxIn_boxIn hF Δ) hs W) := by
  have D := Ctx.shifts_boxIn_boxIn hF Δ
  by_cases hk : ModalSys.keepOpt = true
  · rw [eqH_diaT hO hk hx hx' t s] at hW
    cases hW
    rw [eqH_diaT hO hk (Ctx.exists_keep_dia hF hx) (Ctx.exists_keep_dia hF hx')]
    obtain ⟨X, hX⟩ := Ctx.boxIn_witT_keep hk hx
    obtain ⟨X', hX'⟩ := Ctx.boxIn_witT_keep hk hx'
    have C : Ctx.Shifts 0
        ((Δ.boxIn.optInT (.step x .keep)).optInT (.step x' .keep))
        ((Δ.boxIn.boxIn.optInT (.step (.step x .keep) .keep)).optInT
          (.step (.step x' .keep) .keep)) :=
      (D.optInT hX).optInT ((Ctx.le_optInT _ _).witT hX')
    have ht : Term.shift C (Term.mono (Ctx.le_optInT _ _)
          (Term.mono (Ctx.le_diaIn_optInT hk _ x) t)) =
        Term.mono (Ctx.le_optInT _ _)
          (Term.mono (Ctx.le_diaIn_optInT hk _ (.step x .keep))
            (Term.shift (Ctx.shifts_diaIn_keep hF Δ x) t)) := by
      rw [Term.mono_mono, Term.mono_mono, Term.shift_mono (Ctx.shifts_diaIn_keep hF Δ x) C _
        ((Ctx.le_diaIn_optInT hk _ _).trans (Ctx.le_optInT _ _))]
    have hs' : Term.shift C (Term.mono ((Ctx.le_optInT _ _).optInT _)
          (Term.mono (Ctx.le_diaIn_optInT hk _ x') s)) =
        Term.mono ((Ctx.le_optInT _ _).optInT _)
          (Term.mono (Ctx.le_diaIn_optInT hk _ (.step x' .keep))
            (Term.shift (Ctx.shifts_diaIn_keep hF Δ x') s)) := by
      rw [Term.mono_mono, Term.mono_mono, Term.shift_mono (Ctx.shifts_diaIn_keep hF Δ x') C _
        ((Ctx.le_diaIn_optInT hk _ _).trans ((Ctx.le_optInT _ _).optInT _))]
    change _ = WFF.box (WFF.imp (WFF.or _ _) (WFF.optx hO .ident _ _ (WFF.optx hO .ident _ _
      (WFF.shift C _ (eqH hO A _ _)))))
    rw [WFF.shift_eqH hO C _ A, ht, hs']
    rfl
  · have hk : ModalSys.keepOpt = false := Bool.eq_false_iff.mpr hk
    rw [eqH_dia hO hx hx' t s hk] at hW
    cases hW
    rw [eqH_dia hO (Ctx.exists_keep_dia hF hx) (Ctx.exists_keep_dia hF hx') _ _ hk]
    obtain ⟨X, hX⟩ := Ctx.boxIn_wit_of hO hx hk
    obtain ⟨X', hX'⟩ := Ctx.boxIn_wit_of hO hx' hk
    have C : Ctx.Shifts 0 ((Δ.boxIn.optIn x).optIn x')
        ((Δ.boxIn.boxIn.optIn (.step x .keep)).optIn (.step x' .keep)) :=
      (D.optIn hX).optIn ((Ctx.le_optIn _ x).wit _ _ hX')
    have ht : Term.shift C (Term.mono (Ctx.le_optIn _ x')
          (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx hk) t)) =
        Term.mono (Ctx.le_optIn _ (.step x' .keep))
          (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO (Ctx.exists_keep_dia hF hx) hk)
            (Term.shift (Ctx.shifts_diaIn_keep hF Δ x) t)) := by
      rw [Term.mono_mono, Term.mono_mono, Term.shift_mono (Ctx.shifts_diaIn_keep hF Δ x) C _
        ((Ctx.le_diaIn_boxIn_optIn' hO (Ctx.exists_keep_dia hF hx) hk).trans
          (Ctx.le_optIn _ _))]
    have hs' : Term.shift C (Term.mono ((Ctx.le_optIn _ x).optIn x')
          (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx' hk) s)) =
        Term.mono ((Ctx.le_optIn _ (.step x .keep)).optIn (.step x' .keep))
          (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO (Ctx.exists_keep_dia hF hx') hk)
            (Term.shift (Ctx.shifts_diaIn_keep hF Δ x') s)) := by
      rw [Term.mono_mono, Term.mono_mono, Term.shift_mono (Ctx.shifts_diaIn_keep hF Δ x') C _
        ((Ctx.le_diaIn_boxIn_optIn' hO (Ctx.exists_keep_dia hF hx') hk).trans
          ((Ctx.le_optIn _ _).optIn _))]
    change _ = WFF.box (WFF.imp (WFF.or _ _) (WFF.optx hO .arrow _ _ (WFF.optx hO .arrow _ _
      (WFF.shift C _ (eqH hO A _ _)))))
    rw [WFF.shift_eqH hO C _ A, ht, hs']
    rfl

end V12M
