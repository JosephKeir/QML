import QML.QML_v12m_ShiftSubst
import QML.QML_v12m_SubstTwice

/-!
# QML v12m — substituting into a shifted term

`Term.shift_subst` moves a shift inside a substitution.  This file goes the other way: substituting
into a shifted term is substituting into the term, by the entries the substitution has at the
shifted addresses (`Subst.PreShift`), up to η:

* `Subst.preShift_of`, `preShift_box`, `preShift_dia`: the correspondence at the reachable
  addresses, under `□` and `◇`;
* ⭐`Term.subst_shift`: `subst Ψ (shift t) = subst Ψ' t` when `Ψ (v.shift k) ∼ Ψ' v`;
* `preShift_under` and ⭐`WFF.subst_shift`, the same for formulas.  5 on the growing tree needs
  it: `five_box`'s shift meets an edge's translation (docs §3 5, `GCluPre`).

The growing tree needs it for strong 4's `◇`-lift (`docs/v12-modal-extensions.md` §3 4, D-H1): a
term kept along the edge of a lifted view tuple is the translation of its shift.
-/

namespace V12M

variable [ModalSys]

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- `Ψ` substitutes each address shifted at `k` as `Ψ'` substitutes the address, up to η. -/
def PreShift (k : ℕ) (Γ : Ctx) (Ψ Ψ' : Subst σ Δ) : Prop :=
  ∀ v T, Γ.ref v = some T → SubE.Sim T (Ψ.at (v.shift k)) (Ψ'.at v)

theorem preShift_of {k : ℕ} {Γ : Ctx} {Ψ Ψ' : Subst σ Δ}
    (hvis : ∀ v T, v.lastProj = false → Γ v = some T → SubE.Sim T (Ψ.at (v.shift k)) (Ψ' v)) :
    PreShift k Γ Ψ Ψ' := by
  intro v
  induction v with
  | root r => intro T hv; exact hvis _ _ rfl hv
  | step v s ih =>
      intro T hv
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ _ hs] at hv
        cases hU : Γ.ref v with
        | none => rw [hU] at hv; cases hv
        | some U =>
            rw [hU] at hv
            rw [VarSymb.shift_proj (Step.isProj_of_isStruct hs)]
            change SubE.Sim T (if s.isStruct then (Ψ.at (v.shift k)).proj s else Ψ _)
              (if s.isStruct then (Ψ'.at v).proj s else Ψ' _)
            rw [if_pos hs, if_pos hs]
            exact (ih U hU).proj_step hs hv
      · have hlp : (VarSymb.step v s).lastProj = false := Bool.eq_false_iff.mpr hs
        rw [at_nonproj Ψ' hlp]
        exact hvis _ _ hlp (by rwa [Ctx.ref_step_nonproj _ _ hs] at hv)

theorem preShift_box {k : ℕ} {Γ : Ctx} {Ψ Ψ' : Subst σ Δ} (hp : PreShift k Γ Ψ Ψ') :
    PreShift (k + 1) Γ.boxIn Ψ.box Ψ'.box := by
  refine preShift_of ?_
  intro v T _ hv
  match v with
  | .step u .box =>
      have hu := Ctx.boxIn_step_box hv
      rw [VarSymb.shift_level_succ rfl, at_nonproj _ rfl]
      exact (hp u _ hu).unbox
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep hv
      rw [VarSymb.shift_level_succ rfl, at_nonproj _ rfl]
      exact (hp u _ hu).keepE' hF hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem preShift_dia {k : ℕ} {Γ : Ctx} {Ψ Ψ' : Subst σ Δ} (hp : PreShift k Γ Ψ Ψ')
    {x ιx : VarSymb} (hw : (Ψ.at (x.shift k)).idxAlong [] = ιx) :
    PreShift (k + 1) (Γ.diaIn x) (Ψ.dia (x.shift k) ιx) (Ψ'.dia x ιx) := by
  refine preShift_of ?_
  intro v T _ hv
  match v with
  | .step u .dia =>
      obtain ⟨hk, rfl, hx⟩ := Ctx.diaIn_dia hv
      rw [VarSymb.shift_level_succ rfl, at_nonproj _ rfl]
      change SubE.Sim _ (if u.shift k = u.shift k then (Ψ.at (u.shift k)).diaBody ιx
        else SubE.hide) (if u = u then (Ψ'.at u).diaBody ιx else SubE.hide)
      rw [if_pos rfl, if_pos rfl]
      exact (hp u _ hx).diaBody hk hw
  | .step u .at =>
      obtain ⟨hk, rfl, hx⟩ := Ctx.diaIn_at hv
      rw [VarSymb.shift_proj rfl, VarSymb.shift_level_succ rfl, at_nonproj _ rfl]
      change SubE.Sim _
        (if h : ModalSys.keepOpt = true ∧ VarSymb.step (x.shift k) .keep = .step (x.shift k) .keep
          then (Ψ.at (x.shift k)).keptAt h.1 ιx else SubE.hide)
        (if h : ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
          (Ψ'.at x).keptAt h.1 ιx else SubE.hide)
      rw [dif_pos ⟨hk, rfl⟩, dif_pos ⟨hk, rfl⟩]
      exact (hp x _ hx).keptAt hk hw
  | .step u .box =>
      have hu := Ctx.boxIn_step_box (Γ := Γ) hv
      rw [VarSymb.shift_level_succ rfl, at_nonproj _ rfl]
      exact (hp u _ hu).unbox.mono _
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep (Γ := Γ) hv
      rw [VarSymb.shift_level_succ rfl, at_nonproj _ rfl]
      exact ((hp u _ hu).keepE' hF hk).mono _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

end Subst

section SubstShift

variable {σ : Signature}

mutual
  theorem Func.subst_shift {k : ℕ} {ι ι' : VarSymb → VarSymb} {Γ Γ' Δ : Ctx}
      (C : Ctx.Shifts k Γ Γ') (Ψ : Subst σ Δ) (hΨ : Subst.Ok Γ' Ψ) (hc : Subst.Coh ι Γ' Ψ)
      (Ψ' : Subst σ Δ) (hΨ' : Subst.Ok Γ Ψ') (hc' : Subst.Coh ι' Γ Ψ')
      (hp : Subst.PreShift k Γ Ψ Ψ') :
      {n : ℕ} → (f : Func σ Γ n) →
      Func.subst ι Ψ hΨ hc (Func.shift C f) = Func.subst ι' Ψ' hΨ' hc' f
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.subst ι Ψ hΨ hc (Func.shift C g))
            (Term.subst ι Ψ hΨ hc (Term.shift C t)) =
          Func.eval (Func.subst ι' Ψ' hΨ' hc' g) (Term.subst ι' Ψ' hΨ' hc' t)
        rw [Func.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp g,
          eq_of_heq (Sigma.mk.inj (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp t)).2]
    termination_by structural _ f => f

  /-- ⭐**Substituting into a shifted term** is substituting into the term, by the entries at the
      shifted addresses. -/
  theorem Term.subst_shift {k : ℕ} {ι ι' : VarSymb → VarSymb} {Γ Γ' Δ : Ctx}
      (C : Ctx.Shifts k Γ Γ') (Ψ : Subst σ Δ) (hΨ : Subst.Ok Γ' Ψ) (hc : Subst.Coh ι Γ' Ψ)
      (Ψ' : Subst σ Δ) (hΨ' : Subst.Ok Γ Ψ') (hc' : Subst.Coh ι' Γ Ψ')
      (hp : Subst.PreShift k Γ Ψ Ψ') :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ T a) →
      (⟨_, Term.subst ι Ψ hΨ hc (Term.shift C t)⟩ : Σ b, Term σ Δ T b) =
        ⟨_, Term.subst ι' Ψ' hΨ' hc' t⟩
    | _, _, .var v hv =>
        congrArg (Sigma.mk _) ((hp v _ hv).toVar _ _)
    | _, _, .func f => by
        change (⟨_, Term.func (Func.subst ι Ψ hΨ hc (Func.shift C f))⟩ :
            Σ b, Term σ Δ .Var b) = ⟨_, Term.func (Func.subst ι' Ψ' hΨ' hc' f)⟩
        rw [Func.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp f]
    | _, _, .unit => rfl
    | _, _, .pair s t =>
        sig_pair (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp s)
          (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp t)
    | _, _, .boxtm t =>
        sig_boxtm (Term.subst_shift C.boxIn Ψ.box (Subst.ok_box hΨ) (Subst.coh_box hΨ hc)
          Ψ'.box (Subst.ok_box hΨ') (Subst.coh_box hΨ' hc') (Subst.preShift_box hp) t)
    | _, _, .diatm x hx t => by
        have hw : (Ψ.at (x.shift k)).idxAlong [] = ι (x.shift k) :=
          hx.elim fun _ hX => hc _ _ (C x _ hX) [] (by up_free)
        have hw' : (Ψ'.at x).idxAlong [] = ι' x := hx.elim fun _ hX => hc' x _ hX [] (by up_free)
        have hι : ι (x.shift k) = ι' x :=
          hx.elim fun _ hX => hw.symm.trans (((hp x _ hX).idx).trans hw')
        have key : ∀ (y y' : VarSymb) (_hy : y = y') (hwy : (Ψ.at (x.shift k)).idxAlong [] = y)
            (P : ∃ Y, Δ.ref y = some (.VTypeDia Y))
            (p : Subst.Ok (Γ'.diaIn (x.shift k)) (Ψ.dia (x.shift k) y))
            (q : Subst.Coh ι (Γ'.diaIn (x.shift k)) (Ψ.dia (x.shift k) y))
            (P' : ∃ Y, Δ.ref y' = some (.VTypeDia Y))
            (p' : Subst.Ok (Γ.diaIn x) (Ψ'.dia x y')) (q' : Subst.Coh ι' (Γ.diaIn x) (Ψ'.dia x y')),
            (⟨_, Term.diatm y P (Term.subst ι (Ψ.dia (x.shift k) y) p q
                (Term.shift (C.diaIn x) t))⟩ : Σ b, Term σ Δ _ b) =
              ⟨_, Term.diatm y' P' (Term.subst ι' (Ψ'.dia x y') p' q' t)⟩ := by
          intro y y' hy hwy P p q P' p' q'
          subst hy
          exact sig_diatm (Term.subst_shift (C.diaIn x) _ p q _ p' q' (Subst.preShift_dia hp hwy) t)
        exact key _ _ hι hw _ _ _ _ _ _
    termination_by structural _ _ t => t
end

end SubstShift

namespace Subst

variable {σ : Signature} {Δ : Ctx}

theorem preShift_under {k : ℕ} {Γ : Ctx} {Ψ Ψ' : Subst σ Δ} (hp : PreShift k Γ Ψ Ψ') {d d' : ℕ}
    (hΓ : Γ.SlotsFrom d) (T : VarType) (h : Δ (.root (.bnd d')) = none) :
    PreShift k (Γ.insert (.bnd d) T) (Ψ.under d d' T h) (Ψ'.under d d' T h) := by
  refine preShift_of ?_
  intro v U hlp hv
  by_cases hvr : v = .root (.bnd d)
  · subst hvr
    change SubE.Sim U ((Ψ.under d d' T h).at (.root (.bnd d)))
      ((Ψ'.under d d' T h) (.root (.bnd d)))
    rw [show (Ψ.under d d' T h).at (.root (.bnd d)) = .ren (.root (.bnd d')) from if_pos rfl,
      show Ψ'.under d d' T h (.root (.bnd d)) = .ren (.root (.bnd d')) from if_pos rfl]
    exact .refl _
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    have hrt : v.rt ≠ .bnd d := fun he => by
      rw [hΓ v d he le_rfl] at hv'
      cases hv'
    rw [at_under_ne Ψ T h (by rwa [VarSymb.shift_rt]),
      show Ψ'.under d d' T h v = (Ψ' v).mono (Ctx.le_insert h T) from if_neg hvr]
    have h₁ := hp v U ((Ctx.ref_nonproj Γ hlp).trans hv')
    rw [at_nonproj Ψ' hlp] at h₁
    exact h₁.mono _

/-- ⭐**The witnesses of a pre-shift** (4 with `Opt`): `Ψ` reads each shifted witness
    (`VarSymb.shiftW`) as `Ψ'` reads the witness, up to η. -/
def PreShiftW (k : ℕ) (Γ : Ctx) (Ψ Ψ' : Subst σ Δ) : Prop :=
  ∀ y X, Γ.wit y = some X → WitE.Sim X (Ψ.wit (y.shiftW k)) (Ψ'.wit y)

theorem preShiftW_box {k : ℕ} {Γ : Ctx} {Ψ Ψ' : Subst σ Δ} (hp : PreShift k Γ Ψ Ψ') :
    PreShiftW (k + 1) Γ.boxIn Ψ.box Ψ'.box := fun y X hy => by
  obtain ⟨hO, hk, hr⟩ := Ctx.boxIn_wit.mp hy
  exact (hp y _ hr).toWit hO hk

theorem preShiftW_dia {k : ℕ} {Γ : Ctx} {Ψ Ψ' : Subst σ Δ} (hp : PreShift k Γ Ψ Ψ')
    (x : VarSymb) {xk ιx : VarSymb} :
    PreShiftW (k + 1) (Γ.diaIn x) (Ψ.dia xk ιx) (Ψ'.dia x ιx) := fun y X hy =>
  (preShiftW_box hp y X hy).mono (Ctx.le_boxIn_diaIn Δ ιx)

theorem preShiftW_under {k : ℕ} {Γ : Ctx} {Ψ Ψ' : Subst σ Δ} (hpw : PreShiftW k Γ Ψ Ψ')
    {d d' : ℕ} (T : VarType) (h : Δ (.root (.bnd d')) = none) :
    PreShiftW k (Γ.insert (.bnd d) T) (Ψ.under d d' T h) (Ψ'.under d d' T h) := fun y X hy =>
  (hpw y X hy).mono (Ctx.le_insert h T)

theorem preShiftW_optIn {k : ℕ} {Γ : Ctx} {Ψ Ψ' : Subst σ Δ} (hpw : PreShiftW k Γ Ψ Ψ')
    (y z : VarSymb) :
    PreShiftW k (Γ.optIn y) (Ψ.optIn (y.shiftW k) z) (Ψ'.optIn y z) := fun y' X hy =>
  (hpw y' X hy).mono (Ctx.le_optIn Δ z)

/-- ⭐A witness's view pre-shifts into the shifted witness's view. -/
theorem preShift_optIn {k : ℕ} {Γ Γ' : Ctx} {Ψ Ψ' : Subst σ Δ} {ι : VarSymb → VarSymb}
    (C : Ctx.Shifts k Γ Γ') (hc : Coh ι Γ' Ψ) (hp : PreShift k Γ Ψ Ψ')
    (hpw : PreShiftW k Γ Ψ Ψ') (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) {z : VarSymb} (hz : (Ψ.wit (y.shiftW k)).idxAlong [] = z) :
    PreShift k (Γ.optIn y) (Ψ.optIn (y.shiftW k) z) (Ψ'.optIn y z) := by
  have hy' : Γ'.wit (y.shiftW k) = some X := C.wit y X hy
  refine preShift_of ?_
  intro v T hlp hv
  by_cases hcv : v = .step y .dia
  · subst hcv
    rw [Ctx.optIn_content hy] at hv
    cases hv
    rw [VarSymb.shift_dia_shiftW, at_nonproj _ rfl, optIn_content, optIn_content]
    exact (hpw y X hy).optBody hz
  · rw [Ctx.optIn_ne hcv] at hv
    have href : Γ.ref v = some T := (Ctx.ref_nonproj Γ hlp).trans hv
    rw [at_optIn_of hc hO hy' hz _ _ (C v T href), optIn_ne Ψ' z hcv]
    have h₁ := hp v T href
    rw [at_nonproj Ψ' hlp] at h₁
    exact h₁.mono _

/-- A witness's body read at a present value pre-shifts into the shifted witness's. -/
theorem preShift_optVal {k : ℕ} {Γ Γ' : Ctx} {Ψ Ψ' : Subst σ Δ} {ι : VarSymb → VarSymb}
    (C : Ctx.Shifts k Γ Γ') (hc : Coh ι Γ' Ψ) (hp : PreShift k Γ Ψ Ψ')
    (hpw : PreShiftW k Γ Ψ Ψ') (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) (hv : (Ψ'.wit y).isVal = true) :
    PreShift k (Γ.optIn y) (Ψ.optVal (y.shiftW k)) (Ψ'.optVal y) := by
  have hy' : Γ'.wit (y.shiftW k) = some X := C.wit y X hy
  have hsw := hpw y X hy
  have hv' : (Ψ.wit (y.shiftW k)).isVal = true := hsw.isVal.trans hv
  refine preShift_of ?_
  intro v T hlp hv₀
  by_cases hcv : v = .step y .dia
  · subst hcv
    rw [Ctx.optIn_content hy] at hv₀
    cases hv₀
    rw [VarSymb.shift_dia_shiftW, at_nonproj _ rfl, optVal_content, optVal_content,
      hsw.eq_of_isVal hv']
    exact .refl _
  · rw [Ctx.optIn_ne hcv] at hv₀
    have href : Γ.ref v = some T := (Ctx.ref_nonproj Γ hlp).trans hv₀
    rw [at_optVal_of hc hO hy' hv' _ _ (C v T href), optVal_ne Ψ' hcv]
    have h₁ := hp v T href
    rw [at_nonproj Ψ' hlp] at h₁
    exact h₁

theorem preShiftW_optInT {k : ℕ} {Γ : Ctx} {Ψ Ψ' : Subst σ Δ} (hpw : PreShiftW k Γ Ψ Ψ')
    (y z : VarSymb) :
    PreShiftW k (Γ.optInT y) (Ψ.optInT (y.shift k) z) (Ψ'.optInT y z) := fun y' X hy =>
  (hpw y' X hy).mono (Ctx.le_optInT Δ z)

/-- ⭐**An identity view pre-shifts into the shifted object's identity view** (T + 4 with `Opt`,
    docs §12.53): the content `y.at` by the entries' identity contents (`SubE.Sim.atBody`). -/
theorem preShift_optInT {k : ℕ} {Γ Γ' : Ctx} {Ψ Ψ' : Subst σ Δ} {ι : VarSymb → VarSymb}
    (C : Ctx.Shifts k Γ Γ') (hc : Coh ι Γ' Ψ) (hp : PreShift k Γ Ψ Ψ') {y : VarSymb}
    {X : VarType} (hy : Γ.witT y = some X) {z : VarSymb}
    (hz : (Ψ.at (y.shift k)).idxAlong [] = z) :
    PreShift k (Γ.optInT y) (Ψ.optInT (y.shift k) z) (Ψ'.optInT y z) := by
  obtain ⟨hT, hO, hr⟩ := Ctx.witT_spec hy
  have hy' : Γ'.witT (y.shift k) = some X := C.witT hy
  refine preShift_of ?_
  intro v T hlp hv
  by_cases hcv : v = .step y .at
  · subst hcv
    rw [Ctx.optInT_content hy] at hv
    cases hv
    rw [VarSymb.shift_proj (s := Step.at) rfl, at_nonproj _ rfl, optInT_content, optInT_content]
    exact (hp y _ hr).atBody hT hO hz
  · rw [Ctx.optInT_ne hcv] at hv
    have href : Γ.ref v = some T := (Ctx.ref_nonproj Γ hlp).trans hv
    rw [at_optInT_of hc hy' hz _ _ (C v T href), optInT_ne Ψ' z hcv]
    have h₁ := hp v T href
    rw [at_nonproj Ψ' hlp] at h₁
    exact h₁.mono _

end Subst

section SubstShiftW

variable {σ : Signature}

theorem Rel.subst_shift {k : ℕ} {ι ι' : VarSymb → VarSymb} {Γ Γ' Δ : Ctx}
    (C : Ctx.Shifts k Γ Γ') (Ψ : Subst σ Δ) (hΨ : Subst.Ok Γ' Ψ) (hc : Subst.Coh ι Γ' Ψ)
    (Ψ' : Subst σ Δ) (hΨ' : Subst.Ok Γ Ψ') (hc' : Subst.Coh ι' Γ Ψ')
    (hp : Subst.PreShift k Γ Ψ Ψ') :
    {n : ℕ} → (ρ : Rel σ Γ n) →
    Rel.subst ι Ψ hΨ hc (Rel.shift C ρ) = Rel.subst ι' Ψ' hΨ' hc' ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      change Rel.eval (Rel.subst ι Ψ hΨ hc (Rel.shift C ρ))
          (Term.subst ι Ψ hΨ hc (Term.shift C t)) =
        Rel.eval (Rel.subst ι' Ψ' hΨ' hc' ρ) (Term.subst ι' Ψ' hΨ' hc' t)
      rw [Rel.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp ρ,
        eq_of_heq (Sigma.mk.inj (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp t)).2]

/-- ⭐**Substituting into a shifted formula** is substituting into the formula, by the entries at
    the shifted addresses. -/
theorem WFF.subst_shift : {k : ℕ} → {ι ι' : VarSymb → VarSymb} → {Γ Γ' Δ : Ctx} → {d d' : ℕ} →
    (C : Ctx.Shifts k Γ Γ') → (hΓ : Γ.SlotsFrom d) → (hΓ' : Γ'.SlotsFrom d) →
    (Ψ : Subst σ Δ) → (hΨ : Subst.Ok Γ' Ψ) → (hc : Subst.Coh ι Γ' Ψ) →
    (Ψ' : Subst σ Δ) → (hΨ' : Subst.Ok Γ Ψ') → (hc' : Subst.Coh ι' Γ Ψ') →
    (hΔ : Δ.SlotsFrom d') → Subst.PreShift k Γ Ψ Ψ' → (φ : WFF σ Γ d) →
    (_hpw : ModalSys.Opt = true → Subst.PreShiftW k Γ Ψ Ψ' := by wit_triv) →
    WFF.subst ι Ψ hΨ hc hΓ' hΔ (WFF.shift C hΓ φ) = WFF.subst ι' Ψ' hΨ' hc' hΓ hΔ φ
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .up hU _ _, _ => by up_off hU
  | _, _, _, _, _, _, _, _, C, _, _, Ψ, hΨ, hc, Ψ', hΨ', hc', _, hp, .atom ρ, _ =>
      congrArg WFF.atom (Rel.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp ρ)
  | _, _, _, _, _, _, _, _, C, _, _, Ψ, hΨ, hc, Ψ', hΨ', hc', _, hp, .eq t s, _ =>
      congrArg₂ WFF.eq (eq_of_heq (Sigma.mk.inj (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp t)).2)
        (eq_of_heq (Sigma.mk.inj (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp s)).2)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .top, _ => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .bot, _ => rfl
  | _, _, _, _, _, _, _, _, C, hΓ, hΓ', Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .and φ ψ, hpw =>
      congrArg₂ WFF.and (WFF.subst_shift C hΓ hΓ' Ψ hΨ hc Ψ' hΨ' hc' hΔ hp φ hpw)
        (WFF.subst_shift C hΓ hΓ' Ψ hΨ hc Ψ' hΨ' hc' hΔ hp ψ hpw)
  | _, _, _, _, _, _, _, _, C, hΓ, hΓ', Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .or φ ψ, hpw =>
      congrArg₂ WFF.or (WFF.subst_shift C hΓ hΓ' Ψ hΨ hc Ψ' hΨ' hc' hΔ hp φ hpw)
        (WFF.subst_shift C hΓ hΓ' Ψ hΨ hc Ψ' hΨ' hc' hΔ hp ψ hpw)
  | _, _, _, _, _, _, _, _, C, hΓ, hΓ', Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .imp φ ψ, hpw =>
      congrArg₂ WFF.imp (WFF.subst_shift C hΓ hΓ' Ψ hΨ hc Ψ' hΨ' hc' hΔ hp φ hpw)
        (WFF.subst_shift C hΓ hΓ' Ψ hΨ hc Ψ' hΨ' hc' hΔ hp ψ hpw)
  | _, _, _, _, _, _, d, d', C, hΓ, hΓ', Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .all T φ, hpw =>
      congrArg (WFF.all T) (WFF.subst_shift (C.insert (hΓ.rootFresh le_rfl) T) (hΓ.insert T)
        (hΓ'.insert T) (Ψ.under d d' T hΔ.root) (Subst.ok_under hΨ T hΔ.root)
        (Subst.coh_under hΨ hc hΓ' T hΔ.root) (Ψ'.under d d' T hΔ.root)
        (Subst.ok_under hΨ' T hΔ.root) (Subst.coh_under hΨ' hc' hΓ T hΔ.root) (hΔ.insert T)
        (Subst.preShift_under hp hΓ T hΔ.root) φ
        fun hO => Subst.preShiftW_under (hpw hO) T hΔ.root)
  | _, _, _, _, _, _, d, d', C, hΓ, hΓ', Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .ex T φ, hpw =>
      congrArg (WFF.ex T) (WFF.subst_shift (C.insert (hΓ.rootFresh le_rfl) T) (hΓ.insert T)
        (hΓ'.insert T) (Ψ.under d d' T hΔ.root) (Subst.ok_under hΨ T hΔ.root)
        (Subst.coh_under hΨ hc hΓ' T hΔ.root) (Ψ'.under d d' T hΔ.root)
        (Subst.ok_under hΨ' T hΔ.root) (Subst.coh_under hΨ' hc' hΓ T hΔ.root) (hΔ.insert T)
        (Subst.preShift_under hp hΓ T hΔ.root) φ
        fun hO => Subst.preShiftW_under (hpw hO) T hΔ.root)
  | _, _, _, _, _, _, _, _, C, hΓ, hΓ', Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .box φ, _ =>
      congrArg WFF.box (WFF.subst_shift C.boxIn hΓ.boxIn hΓ'.boxIn Ψ.box (Subst.ok_box hΨ)
        (Subst.coh_box hΨ hc) Ψ'.box (Subst.ok_box hΨ') (Subst.coh_box hΨ' hc') hΔ.boxIn
        (Subst.preShift_box hp) φ fun _ => Subst.preShiftW_box hp)
  | k, ι, ι', Γ, Γ', Δ, _, d', C, hΓ, hΓ', Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .dia x hx φ, _ => by
      have hw : (Ψ.at (x.shift k)).idxAlong [] = ι (x.shift k) :=
        hx.elim fun _ hX => hc _ _ (C x _ hX) [] (by up_free)
      have hw' : (Ψ'.at x).idxAlong [] = ι' x := hx.elim fun _ hX => hc' x _ hX [] (by up_free)
      have hι : ι (x.shift k) = ι' x :=
        hx.elim fun _ hX => hw.symm.trans (((hp x _ hX).idx).trans hw')
      have key : ∀ (y y' : VarSymb) (_hy : y = y') (hwy : (Ψ.at (x.shift k)).idxAlong [] = y)
          (P : ∃ Y, Δ.ref y = some (.VTypeDia Y))
          (p : Subst.Ok (Γ'.diaIn (x.shift k)) (Ψ.dia (x.shift k) y))
          (q : Subst.Coh ι (Γ'.diaIn (x.shift k)) (Ψ.dia (x.shift k) y))
          (hΔy : (Δ.diaIn y).SlotsFrom d')
          (P' : ∃ Y, Δ.ref y' = some (.VTypeDia Y))
          (p' : Subst.Ok (Γ.diaIn x) (Ψ'.dia x y')) (q' : Subst.Coh ι' (Γ.diaIn x) (Ψ'.dia x y'))
          (hΔy' : (Δ.diaIn y').SlotsFrom d'),
          (WFF.dia y P (WFF.subst ι (Ψ.dia (x.shift k) y) p q (hΓ'.diaIn (x.shift k)) hΔy
              (WFF.shift (C.diaIn x) (hΓ.diaIn x) φ)) : WFF σ Δ d') =
            WFF.dia y' P' (WFF.subst ι' (Ψ'.dia x y') p' q' (hΓ.diaIn x) hΔy' φ) := by
        intro y y' hy hwy P p q hΔy P' p' q' hΔy'
        subst hy
        exact congrArg (WFF.dia y _) (WFF.subst_shift (C.diaIn x) (hΓ.diaIn x)
          (hΓ'.diaIn (x.shift k)) _ p q _ p' q' hΔy (Subst.preShift_dia hp hwy) φ
          fun _ => Subst.preShiftW_dia hp x)
      exact key _ _ hι hw _ _ _ _ _ _ _ _
  | k, ι, ι', Γ, Γ', Δ, _, d', C, hΓ, hΓ', Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp,
      .optx hO .arrow y hy φ, hpw => by
      obtain ⟨X, hX⟩ := hy
      have hy' : Γ'.wit (y.shiftW k) = some X := C.wit y X hX
      have hsw := (hpw hO) y X hX
      rw [show WFF.shift C hΓ (.optx hO .arrow y ⟨X, hX⟩ φ) = .optx hO .arrow (y.shiftW k)
          ⟨X, hy'⟩ (WFF.shift (C.optIn hX) (hΓ.optIn y) φ) from rfl]
      by_cases hwt : (Ψ'.wit y).isWit = false
      · have hwt' : (Ψ.wit (y.shiftW k)).isWit = false := hsw.isWit.trans hwt
        by_cases hv : (Ψ'.wit y).isVal = true
        · have hv' : (Ψ.wit (y.shiftW k)).isVal = true := hsw.isVal.trans hv
          rw [WFF.subst_optx_val _ _ _ _ _ _ hO _ _ _ hwt' hv',
            WFF.subst_optx_val _ _ _ _ _ _ hO _ _ _ hwt hv]
          exact WFF.subst_shift (C.optIn hX) (hΓ.optIn y) (hΓ'.optIn (y.shiftW k)) _ _ _ _ _ _
            hΔ (Subst.preShift_optVal C hc hp (hpw hO) hO hX hv) φ fun hO' => hpw hO'
        · have hv₀ : (Ψ'.wit y).isVal = false := Bool.eq_false_iff.mpr hv
          rw [WFF.subst_optx_absent _ _ _ _ _ _ hO _ _ _ hwt' (hsw.isVal.trans hv₀),
            WFF.subst_optx_absent _ _ _ _ _ _ hO _ _ _ hwt hv₀]
      have hwt₁ : (Ψ'.wit y).isWit = true := Bool.not_eq_false _ ▸ hwt
      have hwt₁' : (Ψ.wit (y.shiftW k)).isWit = true := hsw.isWit.trans hwt₁
      rw [WFF.subst_optx_wit _ _ _ _ _ _ hO _ _ _ hwt₁',
        WFF.subst_optx_wit _ _ _ _ _ _ hO _ _ _ hwt₁]
      have hw : (Ψ.wit (y.shiftW k)).idxAlong [] = ι (y.shiftW k) :=
        hc.wit hO _ X hy' [] (WitE.lands_nil hwt₁') (by up_free)
      have hw' : (Ψ'.wit y).idxAlong [] = ι' y := hc'.wit hO y X hX [] (WitE.lands_nil hwt₁)
          (by up_free)
      have hι : ι (y.shiftW k) = ι' y := hw.symm.trans (hsw.idx.trans hw')
      have key : ∀ (z z' : VarSymb) (_hz : z = z') (hwz : (Ψ.wit (y.shiftW k)).idxAlong [] = z)
          (P : ∃ Z, Δ.wit z = some Z)
          (p : Subst.Ok (Γ'.optIn (y.shiftW k)) (Ψ.optIn (y.shiftW k) z))
          (q : Subst.Coh ι (Γ'.optIn (y.shiftW k)) (Ψ.optIn (y.shiftW k) z))
          (hΔz : (Δ.optIn z).SlotsFrom d') (P' : ∃ Z, Δ.wit z' = some Z)
          (p' : Subst.Ok (Γ.optIn y) (Ψ'.optIn y z'))
          (q' : Subst.Coh ι' (Γ.optIn y) (Ψ'.optIn y z')) (hΔz' : (Δ.optIn z').SlotsFrom d'),
          (WFF.optx hO .arrow z P (WFF.subst ι (Ψ.optIn (y.shiftW k) z) p q
              (hΓ'.optIn (y.shiftW k)) hΔz (WFF.shift (C.optIn hX) (hΓ.optIn y) φ)) :
                WFF σ Δ d') =
            WFF.optx hO .arrow z' P' (WFF.subst ι' (Ψ'.optIn y z') p' q' (hΓ.optIn y) hΔz' φ) := by
        intro z z' hz hwz P p q hΔz P' p' q' hΔz'
        subst hz
        exact congrArg (WFF.optx hO .arrow z _) (WFF.subst_shift (C.optIn hX) (hΓ.optIn y)
          (hΓ'.optIn (y.shiftW k)) _ p q _ p' q' hΔz
          (Subst.preShift_optIn C hc hp (hpw hO) hO hX hwz) φ
          fun hO' => Subst.preShiftW_optIn (hpw hO') y _)
      exact key _ _ hι hw _ _ _ _ _ _ _ _
  | k, ι, ι', Γ, Γ', Δ, _, d', C, hΓ, hΓ', Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp,
      .optx hO .ident y hy φ, hpw => by
      -- T + 4 with `Opt` (docs §12.53, 4b): the identity view pre-shifts
      obtain ⟨X, hX⟩ := hy
      obtain ⟨-, -, hr⟩ := Ctx.witT_spec hX
      have hw : (Ψ.at (y.shift k)).idxAlong [] = ι (y.shift k) := hc _ _ (C y _ hr) [] (by up_free)
      have hw' : (Ψ'.at y).idxAlong [] = ι' y := hc' y _ hr [] (by up_free)
      have hι : ι (y.shift k) = ι' y := hw.symm.trans ((hp y _ hr).idx.trans hw')
      have key : ∀ (z z' : VarSymb) (_hz : z = z') (hwz : (Ψ.at (y.shift k)).idxAlong [] = z)
          (P : ∃ Z, Δ.witT z = some Z)
          (p : Subst.Ok (Γ'.optInT (y.shift k)) (Ψ.optInT (y.shift k) z))
          (q : Subst.Coh ι (Γ'.optInT (y.shift k)) (Ψ.optInT (y.shift k) z))
          (hΔz : (Δ.optInT z).SlotsFrom d') (P' : ∃ Z, Δ.witT z' = some Z)
          (p' : Subst.Ok (Γ.optInT y) (Ψ'.optInT y z'))
          (q' : Subst.Coh ι' (Γ.optInT y) (Ψ'.optInT y z'))
          (hΔz' : (Δ.optInT z').SlotsFrom d'),
          (WFF.optx hO .ident z P (WFF.subst ι (Ψ.optInT (y.shift k) z) p q
              (hΓ'.optInT (y.shift k)) hΔz (WFF.shift (C.optInT hX) (hΓ.optInT y) φ)) :
                WFF σ Δ d') =
            WFF.optx hO .ident z' P' (WFF.subst ι' (Ψ'.optInT y z') p' q' (hΓ.optInT y) hΔz' φ)
          := by
        intro z z' hz hwz P p q hΔz P' p' q' hΔz'
        subst hz
        exact congrArg (WFF.optx hO .ident z _) (WFF.subst_shift (C.optInT hX) (hΓ.optInT y)
          (hΓ'.optInT (y.shift k)) _ p q _ p' q' hΔz
          (Subst.preShift_optInT C hc hp hX hwz) φ
          fun hO' => Subst.preShiftW_optInT (hpw hO') y _)
      exact key _ _ hι hw _ _ _ _ _ _ _ _
  | _, _, _, _, _, _, _, _, C, _, _, Ψ, hΨ, hc, Ψ', hΨ', hc', _, hp, .here hT s t hO, _ =>
      WFF.here_congr hT (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp s)
        (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp t)
  | _, _, _, _, _, _, _, _, C, _, _, Ψ, hΨ, hc, Ψ', hΨ', hc', _, hp, .back hB L s t, _ =>
      WFF.back_congr hB L (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp s)
        (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp t)
  | _, _, _, _, _, _, d, d', C, hΓ, hΓ', Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .retS hB S t Φ, _ =>
      WFF.retS_congr hB S (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp t)
        (WFF.subst_shift (C.boxIn.insert (hΓ.boxIn.rootFresh le_rfl) _) (hΓ.boxIn.insert _)
          (hΓ'.boxIn.insert _) (Ψ.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hΨ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hΨ) (Subst.coh_box hΨ hc) hΓ'.boxIn _ hΔ.boxIn.root)
          (Ψ'.box.under d d' _ hΔ.boxIn.root) (Subst.ok_under (Subst.ok_box hΨ') _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hΨ') (Subst.coh_box hΨ' hc') hΓ.boxIn _ hΔ.boxIn.root)
          (hΔ.boxIn.insert _) (Subst.preShift_under (Subst.preShift_box hp) hΓ.boxIn _
            hΔ.boxIn.root) Φ)
  | k, ι, ι', Γ, Γ', Δ, d, d', C, hΓ, hΓ', Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp,
      .retxS hB y hy S t Φ, _ => by
      have hw : (Ψ.at (y.shift k)).idxAlong [] = ι (y.shift k) :=
        hy.elim fun _ hY => hc _ _ (C y _ hY) [] (by up_free)
      have hw' : (Ψ'.at y).idxAlong [] = ι' y := hy.elim fun _ hY => hc' y _ hY [] (by up_free)
      have hι : ι (y.shift k) = ι' y :=
        hy.elim fun _ hY => hw.symm.trans (((hp y _ hY).idx).trans hw')
      have key : ∀ (z z' : VarSymb) (_hz : z = z') (hwz : (Ψ.at (y.shift k)).idxAlong [] = z)
          (P : ∃ Y, Δ.ref z = some (.VTypeDia Y)) (hΔz : (Δ.diaIn z).SlotsFrom d')
          (p : Subst.Ok ((Γ'.diaIn (y.shift k)).insert (.bnd d) S.ty)
            ((Ψ.dia (y.shift k) z).under d d' _ hΔz.root))
          (q : Subst.Coh (VarSymb.shiftSlot ι d d') ((Γ'.diaIn (y.shift k)).insert (.bnd d) S.ty)
            ((Ψ.dia (y.shift k) z).under d d' _ hΔz.root))
          (P' : ∃ Y, Δ.ref z' = some (.VTypeDia Y)) (hΔz' : (Δ.diaIn z').SlotsFrom d')
          (p' : Subst.Ok ((Γ.diaIn y).insert (.bnd d) S.ty)
            ((Ψ'.dia y z').under d d' _ hΔz'.root))
          (q' : Subst.Coh (VarSymb.shiftSlot ι' d d') ((Γ.diaIn y).insert (.bnd d) S.ty)
            ((Ψ'.dia y z').under d d' _ hΔz'.root)),
          (WFF.retxS hB z P S (Term.subst ι Ψ hΨ hc (Term.shift C t))
              (WFF.subst (VarSymb.shiftSlot ι d d') ((Ψ.dia (y.shift k) z).under d d' _ hΔz.root)
                p q ((hΓ'.diaIn (y.shift k)).insert _) (hΔz.insert _)
                (WFF.shift ((C.diaIn y).insert ((hΓ.diaIn y).rootFresh le_rfl) _)
                  ((hΓ.diaIn y).insert _) Φ)) : WFF σ Δ d') =
            WFF.retxS hB z' P' S (Term.subst ι' Ψ' hΨ' hc' t)
              (WFF.subst (VarSymb.shiftSlot ι' d d') ((Ψ'.dia y z').under d d' _ hΔz'.root)
                p' q' ((hΓ.diaIn y).insert _) (hΔz'.insert _) Φ) := by
        intro z z' hz hwz P hΔz p q P' hΔz' p' q'
        subst hz
        exact WFF.retxS_congr hB _ _ S (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp t)
          (WFF.subst_shift ((C.diaIn y).insert ((hΓ.diaIn y).rootFresh le_rfl) _)
            ((hΓ.diaIn y).insert _) ((hΓ'.diaIn (y.shift k)).insert _) _ p q _ p' q'
            (hΔz.insert _) (Subst.preShift_under (Subst.preShift_dia hp hwz) (hΓ.diaIn y) _
              hΔz.root) Φ)
      exact key _ _ hι hw _ (hΔ.diaIn _) _ _ _ (hΔ.diaIn _) _ _
  | _, _, _, _, _, _, d, d', C, hΓ, hΓ', Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .link hV hF t Φ, _ =>
      WFF.link_congr hV hF (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp t)
        (WFF.subst_shift (C.boxIn.insert (hΓ.boxIn.rootFresh le_rfl) _) (hΓ.boxIn.insert _)
          (hΓ'.boxIn.insert _) (Ψ.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hΨ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hΨ) (Subst.coh_box hΨ hc) hΓ'.boxIn _ hΔ.boxIn.root)
          (Ψ'.box.under d d' _ hΔ.boxIn.root) (Subst.ok_under (Subst.ok_box hΨ') _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hΨ') (Subst.coh_box hΨ' hc') hΓ.boxIn _ hΔ.boxIn.root)
          (hΔ.boxIn.insert _) (Subst.preShift_under (Subst.preShift_box hp) hΓ.boxIn _
            hΔ.boxIn.root) Φ)
  | k, ι, ι', Γ, Γ', Δ, d, d', C, hΓ, hΓ', Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp,
      .linkx hV hF y hy (D := D) t Φ, _ => by
      have hw : (Ψ.at (y.shift k)).idxAlong [] = ι (y.shift k) :=
        hy.elim fun _ hY => hc _ _ (C y _ hY) [] (by up_free)
      have hw' : (Ψ'.at y).idxAlong [] = ι' y := hy.elim fun _ hY => hc' y _ hY [] (by up_free)
      have hι : ι (y.shift k) = ι' y :=
        hy.elim fun _ hY => hw.symm.trans (((hp y _ hY).idx).trans hw')
      have key : ∀ (z z' : VarSymb) (_hz : z = z') (hwz : (Ψ.at (y.shift k)).idxAlong [] = z)
          (P : ∃ Y, Δ.ref z = some (.VTypeDia Y)) (hΔz : (Δ.diaIn z).SlotsFrom d')
          (p : Subst.Ok ((Γ'.diaIn (y.shift k)).insert (.bnd d) D.ty)
            ((Ψ.dia (y.shift k) z).under d d' _ hΔz.root))
          (q : Subst.Coh (VarSymb.shiftSlot ι d d')
            ((Γ'.diaIn (y.shift k)).insert (.bnd d) D.ty)
            ((Ψ.dia (y.shift k) z).under d d' _ hΔz.root))
          (P' : ∃ Y, Δ.ref z' = some (.VTypeDia Y)) (hΔz' : (Δ.diaIn z').SlotsFrom d')
          (p' : Subst.Ok ((Γ.diaIn y).insert (.bnd d) D.ty)
            ((Ψ'.dia y z').under d d' _ hΔz'.root))
          (q' : Subst.Coh (VarSymb.shiftSlot ι' d d') ((Γ.diaIn y).insert (.bnd d) D.ty)
            ((Ψ'.dia y z').under d d' _ hΔz'.root)),
          (WFF.linkx hV hF z P (Term.subst ι Ψ hΨ hc (Term.shift C t))
              (WFF.subst (VarSymb.shiftSlot ι d d') ((Ψ.dia (y.shift k) z).under d d' _ hΔz.root)
                p q ((hΓ'.diaIn (y.shift k)).insert _) (hΔz.insert _)
                (WFF.shift ((C.diaIn y).insert ((hΓ.diaIn y).rootFresh le_rfl) _)
                  ((hΓ.diaIn y).insert _) Φ)) : WFF σ Δ d') =
            WFF.linkx hV hF z' P' (Term.subst ι' Ψ' hΨ' hc' t)
              (WFF.subst (VarSymb.shiftSlot ι' d d') ((Ψ'.dia y z').under d d' _ hΔz'.root)
                p' q' ((hΓ.diaIn y).insert _) (hΔz'.insert _) Φ) := by
        intro z z' hz hwz P hΔz p q P' hΔz' p' q'
        subst hz
        exact WFF.linkx_congr hV hF _ _ (Term.subst_shift C Ψ hΨ hc Ψ' hΨ' hc' hp t)
          (WFF.subst_shift ((C.diaIn y).insert ((hΓ.diaIn y).rootFresh le_rfl) _)
            ((hΓ.diaIn y).insert _) ((hΓ'.diaIn (y.shift k)).insert _) _ p q _ p' q'
            (hΔz.insert _) (Subst.preShift_under (Subst.preShift_dia hp hwz) (hΓ.diaIn y) _
              hΔz.root) Φ)
      exact key _ _ hι hw _ (hΔ.diaIn _) _ _ _ (hΔ.diaIn _) _ _

end SubstShiftW

end V12M
