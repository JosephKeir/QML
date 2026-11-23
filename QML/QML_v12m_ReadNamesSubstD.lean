import QML.QML_v12m_ReadNamesD
import QML.QML_v12m_SubstShift

/-!
# QML v12m — substituting into a formula whose arrow contents are read at names

The sibling of `QML_v12m_ReadNamesSubst` for `readNamesD` (docs §12.57, (N)): a named witness's
name is sent where the substitution sends the witness's arrow content (`WitE.optBody`).

* `Subst.PreReadD`, `preReadD_of`, `_box`, `_dia`, `_under`, `_optIn`, `_optInT`.
* ⭐`Term.subst_readNamesD`, ⭐`WFF.subst_readNamesD`.
-/

namespace V12M

variable [ModalSys]

namespace Subst

variable {σ : Signature} {Δ : Ctx} {ν : VarSymb → Option VarSymb}

/-- `Ψ` substitutes each address read at the names as `Ψ'` substitutes the address, up to η; the
    witnesses one level out likewise; and a named witness's name as its arrow content. -/
structure PreReadD (ν : VarSymb → Option VarSymb) (k : ℕ) (Γ : Ctx) (Ψ Ψ' : Subst σ Δ) :
    Prop where
  ty : ∀ v T, Γ.ref v = some T → SubE.Sim T (Ψ.at (v.readNamesD ν k)) (Ψ'.at v)
  wit : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X →
    WitE.Sim X (Ψ.wit (y.readNamesDW ν k)) (Ψ'.wit y)
  named : k = 0 → ∀ y n X, ν y = some n → Γ.wit y = some X →
    SubE.Sim X ((Ψ.at n).mono (Ctx.le_optIn Δ ((Ψ'.wit y).idxAlong [])))
      ((Ψ'.wit y).optBody ((Ψ'.wit y).idxAlong []))
  /-- The source's witness entries land on witnesses (the readings are used with renamings). -/
  lands : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → (Ψ'.wit y).isWit = true

/-- The named clause, weakened. -/
theorem named_mono {Δ' : Ctx} (h : Δ.Le Δ') (e : WitE σ Δ) (a : SubE σ Δ) {X : VarType}
    (H : SubE.Sim X (a.mono (Ctx.le_optIn Δ (e.idxAlong []))) (e.optBody (e.idxAlong []))) :
    SubE.Sim X ((a.mono h).mono (Ctx.le_optIn Δ' ((e.mono h).idxAlong [])))
      ((e.mono h).optBody ((e.mono h).idxAlong [])) := by
  have key : ∀ w, (e.mono h).idxAlong [] = w →
      SubE.Sim X ((a.mono h).mono (Ctx.le_optIn Δ' w)) ((e.mono h).optBody w) := by
    intro w hw
    rw [WitE.idxAlong_mono] at hw
    subst hw
    have H' := H.mono (h.optIn (e.idxAlong []))
    rw [WitE.optBody_mono, SubE.mono_mono] at H'
    rwa [SubE.mono_mono]
  exact key _ rfl

theorem preReadD_of {k : ℕ} {Γ : Ctx} {Ψ Ψ' : Subst σ Δ}
    (hvis : ∀ v T, v.lastProj = false → Γ v = some T →
      SubE.Sim T (Ψ.at (v.readNamesD ν k)) (Ψ' v))
    (hwit : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X →
      WitE.Sim X (Ψ.wit (y.readNamesDW ν k)) (Ψ'.wit y))
    (hnamed : k = 0 → ∀ y n X, ν y = some n → Γ.wit y = some X →
      SubE.Sim X ((Ψ.at n).mono (Ctx.le_optIn Δ ((Ψ'.wit y).idxAlong [])))
        ((Ψ'.wit y).optBody ((Ψ'.wit y).idxAlong [])))
    (hlands : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → (Ψ'.wit y).isWit = true) :
    PreReadD ν k Γ Ψ Ψ' := by
  refine ⟨?_, hwit, hnamed, hlands⟩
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
            rw [VarSymb.readNamesD_struct hs]
            change SubE.Sim T (if s.isStruct then (Ψ.at (v.readNamesD ν k)).proj s else Ψ _)
              (if s.isStruct then (Ψ'.at v).proj s else Ψ' _)
            rw [if_pos hs, if_pos hs]
            exact (ih U hU).proj_step hs hv
      · have hlp : (VarSymb.step v s).lastProj = false := Bool.eq_false_iff.mpr hs
        rw [at_nonproj Ψ' hlp]
        exact hvis _ _ hlp (by rwa [Ctx.ref_step_nonproj _ _ hs] at hv)

theorem preReadD_box {k : ℕ} {Γ : Ctx} {Ψ Ψ' : Subst σ Δ} (hΨ' : Ok Γ Ψ')
    (hp : PreReadD ν k Γ Ψ Ψ') :
    PreReadD ν (k + 1) Γ.boxIn Ψ.box Ψ'.box := by
  refine preReadD_of (hlands := fun hO y X hy => by
      obtain ⟨-, hk, hr⟩ := Ctx.boxIn_wit.mp hy
      exact SubE.isWit_toWit hO hk (okRef_at hΨ' hr)) ?_ (fun hO y X hy => ?_)
    (fun h0 => absurd h0 (by omega))
  · intro v T _ hv
    match v with
    | .step u .box =>
        have hu := Ctx.boxIn_step_box hv
        rw [VarSymb.readNamesD_level_succ rfl, at_nonproj _ rfl]
        exact (hp.ty u _ hu).unbox
    | .step u .keep =>
        obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep hv
        rw [VarSymb.readNamesD_level_succ rfl, at_nonproj _ rfl]
        exact (hp.ty u _ hu).keepE' hF hk
    | .root _ => cases hv
    | .step _ .fst => cases hv
    | .step _ .snd => cases hv
    | .step _ .dia => cases hv
    | .step _ .here => cases hv
    | .step _ .at => cases hv
  · obtain ⟨-, hk, hr⟩ := Ctx.boxIn_wit.mp hy
    exact (hp.ty y _ hr).toWit hO hk

theorem preReadD_dia {k : ℕ} {Γ : Ctx} {Ψ Ψ' : Subst σ Δ} (hΨ' : Ok Γ Ψ')
    (hp : PreReadD ν k Γ Ψ Ψ')
    {x ιx : VarSymb} (hw : (Ψ.at (x.readNamesD ν k)).idxAlong [] = ιx) :
    PreReadD ν (k + 1) (Γ.diaIn x) (Ψ.dia (x.readNamesD ν k) ιx) (Ψ'.dia x ιx) := by
  refine preReadD_of (hlands := fun hO y X hy => by
      obtain ⟨-, hk, hr⟩ := Ctx.boxIn_wit.mp hy
      exact (WitE.isWit_mono _ _).trans (SubE.isWit_toWit hO hk (okRef_at hΨ' hr)))
    ?_ (fun hO y X hy => ?_) (fun h0 => absurd h0 (by omega))
  · intro v T _ hv
    match v with
    | .step u .dia =>
        obtain ⟨hk, rfl, hx⟩ := Ctx.diaIn_dia hv
        rw [VarSymb.readNamesD_level_succ rfl, at_nonproj _ rfl]
        change SubE.Sim _ (if u.readNamesD ν k = u.readNamesD ν k then
          (Ψ.at (u.readNamesD ν k)).diaBody ιx else SubE.hide)
          (if u = u then (Ψ'.at u).diaBody ιx else SubE.hide)
        rw [if_pos rfl, if_pos rfl]
        exact (hp.ty u _ hx).diaBody hk hw
    | .step u .at =>
        obtain ⟨hk, rfl, hx⟩ := Ctx.diaIn_at hv
        rw [VarSymb.readNamesD_proj rfl, VarSymb.readNamesD_level_succ rfl, at_nonproj _ rfl]
        change SubE.Sim _
          (if h : ModalSys.keepOpt = true ∧ VarSymb.step (x.readNamesD ν k) .keep =
              .step (x.readNamesD ν k) .keep then
            (Ψ.at (x.readNamesD ν k)).keptAt h.1 ιx else SubE.hide)
          (if h : ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
            (Ψ'.at x).keptAt h.1 ιx else SubE.hide)
        rw [dif_pos ⟨hk, rfl⟩, dif_pos ⟨hk, rfl⟩]
        exact (hp.ty x _ hx).keptAt hk hw
    | .step u .box =>
        have hu := Ctx.boxIn_step_box (Γ := Γ) hv
        rw [VarSymb.readNamesD_level_succ rfl, at_nonproj _ rfl]
        exact (hp.ty u _ hu).unbox.mono _
    | .step u .keep =>
        obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep (Γ := Γ) hv
        rw [VarSymb.readNamesD_level_succ rfl, at_nonproj _ rfl]
        exact ((hp.ty u _ hu).keepE' hF hk).mono _
    | .root _ => cases hv
    | .step _ .fst => cases hv
    | .step _ .snd => cases hv
    | .step _ .here => cases hv
  · obtain ⟨-, hk, hr⟩ := (Ctx.boxIn_wit (Γ := Γ)).mp hy
    exact ((hp.ty y _ hr).toWit hO hk).mono (Ctx.le_boxIn_diaIn Δ ιx)

theorem preReadD_under {k : ℕ} {Γ : Ctx} {Ψ Ψ' : Subst σ Δ} (hp : PreReadD ν k Γ Ψ Ψ') {d d' : ℕ}
    (hΓ : Γ.SlotsFrom d) (hn : ∀ y n, ν y = some n → n.rt ≠ .bnd d)
    (_hdom : ∀ y n, ν y = some n → y.rt ≠ .bnd d) (T : VarType)
    (h : Δ (.root (.bnd d')) = none) :
    PreReadD ν k (Γ.insert (.bnd d) T) (Ψ.under d d' T h) (Ψ'.under d d' T h) := by
  refine preReadD_of (hlands := fun hO y X hy => (WitE.isWit_mono _ _).trans (hp.lands hO y X hy))
    ?_ (fun hO y X hy => (hp.wit hO y X hy).mono (Ctx.le_insert h T))
    (fun h0 y n X hyn hy => ?_)
  · intro v U hlp hv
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
      rw [at_under_ne Ψ T h (VarSymb.readNamesD_rt_ne hn v hrt),
        show Ψ'.under d d' T h v = (Ψ' v).mono (Ctx.le_insert h T) from if_neg hvr]
      have h₁ := hp.ty v U ((Ctx.ref_nonproj Γ hlp).trans hv')
      rw [at_nonproj Ψ' hlp] at h₁
      exact h₁.mono _
  · rw [at_under_ne Ψ T h (hn y n hyn)]
    exact named_mono (Ctx.le_insert h T) _ _ (hp.named h0 y n X hyn hy)

theorem preReadD_optIn {k : ℕ} {Γ Γ₂ : Ctx} {ι ι' : VarSymb → VarSymb} {Ψ Ψ' : Subst σ Δ}
    (h : Ctx.ReadsNamesD ν k Γ Γ₂) (hc : Coh ι Γ₂ Ψ) (_hc' : Coh ι' Γ Ψ')
    (hp : PreReadD ν k Γ Ψ Ψ') (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) {z : VarSymb} (hz : (Ψ'.wit y).idxAlong [] = z) :
    PreReadD ν k (Γ.optIn y) (Ψ.optIn (y.readNamesDW ν k) z) (Ψ'.optIn y z) := by
  have hz₂ : (Ψ.wit (y.readNamesDW ν k)).idxAlong [] = z := ((hp.wit hO y X hy).idx).trans hz
  refine preReadD_of
    (hlands := fun hO' y' X' hy' => (WitE.isWit_mono _ _).trans (hp.lands hO' y' X' hy'))
    ?_ (fun hO' y' X' hy' => (hp.wit hO' y' X' hy').mono (Ctx.le_optIn Δ z))
    (fun h0 y' n X' hyn hy' => ?_)
  · intro v T hlp hv
    by_cases hc0 : v = .step y .dia
    · subst hc0
      rw [Ctx.optIn_content hy] at hv
      cases hv
      rw [optIn_content]
      by_cases hk : k = 0 ∧ (ν y).isSome
      · obtain ⟨rfl, hs⟩ := hk
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
        rw [VarSymb.readNamesD_dia_named hn]
        obtain ⟨X', hX', hnT⟩ := h.named rfl y n hn
        rw [hy] at hX'
        cases hX'
        rw [at_optIn_of hc hO (h.wit y X hy) hz₂ n _ hnT]
        have H := hp.named rfl y n _ hn hy
        rw [hz] at H
        exact H
      · have e : (VarSymb.step y .dia).readNamesD ν k = .step (y.readNamesDW ν k) .dia := by
          cases k with
          | zero =>
              have hnone : ν y = none := by
                cases hv : ν y with
                | none => rfl
                | some _ => exact absurd ⟨rfl, by rw [hv]; rfl⟩ hk
              exact VarSymb.readNamesD_dia_unnamed hnone
          | succ k => exact VarSymb.readNamesD_level_succ rfl
        rw [e, at_nonproj _ rfl, optIn_content]
        exact (hp.wit hO y _ hy).optBody hz₂
    · rw [Ctx.optIn_ne hc0] at hv
      have hv' := (Ctx.ref_nonproj Γ hlp).trans hv
      rw [optIn_ne Ψ' z hc0, at_optIn_of hc hO (h.wit y X hy) hz₂ _ T (h v T hv')]
      have h₁ := hp.ty v T hv'
      rw [at_nonproj Ψ' hlp] at h₁
      exact h₁.mono _
  · obtain ⟨X'', hX'', hn⟩ := h.named h0 y' n hyn
    change Γ.wit y' = some X' at hy'
    rw [hX''] at hy'
    cases hy'
    rw [at_optIn_of hc hO (h.wit y X hy) hz₂ n _ hn]
    exact named_mono (Ctx.le_optIn Δ z) _ _ (hp.named h0 y' n _ hyn hX'')

theorem preReadD_optInT {k : ℕ} {Γ Γ₂ : Ctx} {ι ι' : VarSymb → VarSymb} {Ψ Ψ' : Subst σ Δ}
    (h : Ctx.ReadsNamesD ν k Γ Γ₂) (hc : Coh ι Γ₂ Ψ) (_hc' : Coh ι' Γ Ψ')
    (hp : PreReadD ν k Γ Ψ Ψ') {y : VarSymb} {X : VarType} (hy : Γ.witT y = some X)
    {z : VarSymb} (hz : (Ψ'.at y).idxAlong [] = z) :
    PreReadD ν k (Γ.optInT y) (Ψ.optInT (y.readNamesD ν k) z) (Ψ'.optInT y z) := by
  obtain ⟨hT, hO, hr⟩ := Ctx.witT_spec hy
  have hz₂ : (Ψ.at (y.readNamesD ν k)).idxAlong [] = z := ((hp.ty y _ hr).idx).trans hz
  have hyT₂ := h.witT hy
  refine preReadD_of
    (hlands := fun hO' y' X' hy' => (WitE.isWit_mono _ _).trans (hp.lands hO' y' X' hy'))
    ?_ (fun hO' y' X' hy' => (hp.wit hO' y' X' hy').mono (Ctx.le_optInT Δ z))
    (fun h0 y' n X' hyn hy' => ?_)
  · intro v T hlp hv
    by_cases hc0 : v = .step y .at
    · subst hc0
      rw [Ctx.optInT_content hy] at hv
      cases hv
      have e : (VarSymb.step y .at).readNamesD ν k = .step (y.readNamesD ν k) .at :=
        VarSymb.readNamesD_proj rfl
      rw [optInT_content, e, at_nonproj _ rfl, optInT_content]
      exact (hp.ty y _ hr).atBody hT hO hz₂
    · rw [Ctx.optInT_ne hc0] at hv
      have hv' := (Ctx.ref_nonproj Γ hlp).trans hv
      rw [optInT_ne Ψ' z hc0, at_optInT_of hc hyT₂ hz₂ _ T (h v T hv')]
      have h₁ := hp.ty v T hv'
      rw [at_nonproj Ψ' hlp] at h₁
      exact h₁.mono _
  · obtain ⟨X'', hX'', hn⟩ := h.named h0 y' n hyn
    change Γ.wit y' = some X' at hy'
    rw [hX''] at hy'
    cases hy'
    rw [at_optInT_of hc hyT₂ hz₂ n _ hn]
    exact named_mono (Ctx.le_optInT Δ z) _ _ (hp.named h0 y' n _ hyn hX'')

end Subst

section SubstReadNames

variable {σ : Signature} {ν : VarSymb → Option VarSymb}

mutual
  theorem Func.subst_readNamesD {k : ℕ} {ι ι' : VarSymb → VarSymb} {Γ Γ₂ Δ : Ctx}
      (h : Ctx.ReadsNamesD ν k Γ Γ₂) (Ψ : Subst σ Δ) (hΨ : Subst.Ok Γ₂ Ψ)
      (hc : Subst.Coh ι Γ₂ Ψ) (Ψ' : Subst σ Δ) (hΨ' : Subst.Ok Γ Ψ') (hc' : Subst.Coh ι' Γ Ψ')
      (hp : Subst.PreReadD ν k Γ Ψ Ψ') :
      {n : ℕ} → (f : Func σ Γ n) →
      Func.subst ι Ψ hΨ hc (Func.readNamesD h f) = Func.subst ι' Ψ' hΨ' hc' f
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.subst ι Ψ hΨ hc (Func.readNamesD h g))
            (Term.subst ι Ψ hΨ hc (Term.readNamesD h t)) =
          Func.eval (Func.subst ι' Ψ' hΨ' hc' g) (Term.subst ι' Ψ' hΨ' hc' t)
        rw [Func.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp g,
          eq_of_heq (Sigma.mk.inj (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp t)).2]
    termination_by structural _ f => f

  /-- ⭐**Substituting into a term read at names** is substituting into the term, by the entries
      at the renamed addresses. -/
  theorem Term.subst_readNamesD {k : ℕ} {ι ι' : VarSymb → VarSymb} {Γ Γ₂ Δ : Ctx}
      (h : Ctx.ReadsNamesD ν k Γ Γ₂) (Ψ : Subst σ Δ) (hΨ : Subst.Ok Γ₂ Ψ)
      (hc : Subst.Coh ι Γ₂ Ψ) (Ψ' : Subst σ Δ) (hΨ' : Subst.Ok Γ Ψ') (hc' : Subst.Coh ι' Γ Ψ')
      (hp : Subst.PreReadD ν k Γ Ψ Ψ') :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ T a) →
      (⟨_, Term.subst ι Ψ hΨ hc (Term.readNamesD h t)⟩ : Σ b, Term σ Δ T b) =
        ⟨_, Term.subst ι' Ψ' hΨ' hc' t⟩
    | _, _, .var v hv => congrArg (Sigma.mk _) ((hp.ty v _ hv).toVar _ _)
    | _, _, .func f => by
        change (⟨_, Term.func (Func.subst ι Ψ hΨ hc (Func.readNamesD h f))⟩ :
            Σ b, Term σ Δ .Var b) = ⟨_, Term.func (Func.subst ι' Ψ' hΨ' hc' f)⟩
        rw [Func.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp f]
    | _, _, .unit => rfl
    | _, _, .pair s t =>
        sig_pair (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp s)
          (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp t)
    | _, _, .boxtm t =>
        sig_boxtm (Term.subst_readNamesD h.boxIn Ψ.box (Subst.ok_box hΨ) (Subst.coh_box hΨ hc)
          Ψ'.box (Subst.ok_box hΨ') (Subst.coh_box hΨ' hc') (Subst.preReadD_box hΨ' hp) t)
    | _, _, .diatm x hx t => by
        have hw : (Ψ.at (x.readNamesD ν k)).idxAlong [] = ι (x.readNamesD ν k) :=
          hx.elim fun _ hX => hc _ _ (h x _ hX) [] (by up_free)
        have hw' : (Ψ'.at x).idxAlong [] = ι' x := hx.elim fun _ hX => hc' x _ hX [] (by up_free)
        have hι : ι (x.readNamesD ν k) = ι' x :=
          hx.elim fun _ hX => hw.symm.trans (((hp.ty x _ hX).idx).trans hw')
        have key : ∀ (y y' : VarSymb) (_hy : y = y')
            (hwy : (Ψ.at (x.readNamesD ν k)).idxAlong [] = y)
            (P : ∃ Y, Δ.ref y = some (.VTypeDia Y))
            (p : Subst.Ok (Γ₂.diaIn (x.readNamesD ν k)) (Ψ.dia (x.readNamesD ν k) y))
            (q : Subst.Coh ι (Γ₂.diaIn (x.readNamesD ν k)) (Ψ.dia (x.readNamesD ν k) y))
            (P' : ∃ Y, Δ.ref y' = some (.VTypeDia Y))
            (p' : Subst.Ok (Γ.diaIn x) (Ψ'.dia x y'))
            (q' : Subst.Coh ι' (Γ.diaIn x) (Ψ'.dia x y')),
            (⟨_, Term.diatm y P (Term.subst ι (Ψ.dia (x.readNamesD ν k) y) p q
                (Term.readNamesD (h.diaIn x) t))⟩ : Σ b, Term σ Δ _ b) =
              ⟨_, Term.diatm y' P' (Term.subst ι' (Ψ'.dia x y') p' q' t)⟩ := by
          intro y y' hy hwy P p q P' p' q'
          subst hy
          exact sig_diatm (Term.subst_readNamesD (h.diaIn x) _ p q _ p' q'
            (Subst.preReadD_dia hΨ' hp hwy) t)
        exact key _ _ hι hw _ _ _ _ _ _
    termination_by structural _ _ t => t
end

theorem Rel.subst_readNamesD {k : ℕ} {ι ι' : VarSymb → VarSymb} {Γ Γ₂ Δ : Ctx}
    (h : Ctx.ReadsNamesD ν k Γ Γ₂) (Ψ : Subst σ Δ) (hΨ : Subst.Ok Γ₂ Ψ) (hc : Subst.Coh ι Γ₂ Ψ)
    (Ψ' : Subst σ Δ) (hΨ' : Subst.Ok Γ Ψ') (hc' : Subst.Coh ι' Γ Ψ')
    (hp : Subst.PreReadD ν k Γ Ψ Ψ') :
    {n : ℕ} → (ρ : Rel σ Γ n) →
    Rel.subst ι Ψ hΨ hc (Rel.readNamesD h ρ) = Rel.subst ι' Ψ' hΨ' hc' ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      change Rel.eval (Rel.subst ι Ψ hΨ hc (Rel.readNamesD h ρ))
          (Term.subst ι Ψ hΨ hc (Term.readNamesD h t)) =
        Rel.eval (Rel.subst ι' Ψ' hΨ' hc' ρ) (Term.subst ι' Ψ' hΨ' hc' t)
      rw [Rel.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp ρ,
        eq_of_heq (Sigma.mk.inj (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp t)).2]

/-- ⭐**Substituting into a formula read at names** is substituting into the formula, by the
    entries at the renamed addresses; the names and the named witnesses avoid the slots. -/
theorem WFF.subst_readNamesD (hν : ∀ y n, ν y = some n → ∀ e, n.rt ≠ .bnd e)
    (hdom : ∀ y n, ν y = some n → ∀ e, y.rt ≠ .bnd e) :
    {k : ℕ} → {ι ι' : VarSymb → VarSymb} → {Γ Γ₂ Δ : Ctx} → {d d' : ℕ} →
    (h : Ctx.ReadsNamesD ν k Γ Γ₂) → (hΓ : Γ.SlotsFrom d) → (hΓ₂ : Γ₂.SlotsFrom d) →
    (Ψ : Subst σ Δ) → (hΨ : Subst.Ok Γ₂ Ψ) → (hc : Subst.Coh ι Γ₂ Ψ) →
    (Ψ' : Subst σ Δ) → (hΨ' : Subst.Ok Γ Ψ') → (hc' : Subst.Coh ι' Γ Ψ') →
    (hΔ : Δ.SlotsFrom d') → Subst.PreReadD ν k Γ Ψ Ψ' → (φ : WFF σ Γ d) →
    WFF.subst ι Ψ hΨ hc hΓ₂ hΔ (WFF.readNamesD hν h hΓ φ) = WFF.subst ι' Ψ' hΨ' hc' hΓ hΔ φ
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .up hU _ _ => by up_off hU
  | _, _, _, _, _, _, _, _, h, _, _, Ψ, hΨ, hc, Ψ', hΨ', hc', _, hp, .atom ρ =>
      congrArg WFF.atom (Rel.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp ρ)
  | _, _, _, _, _, _, _, _, h, _, _, Ψ, hΨ, hc, Ψ', hΨ', hc', _, hp, .eq t s =>
      congrArg₂ WFF.eq
        (eq_of_heq (Sigma.mk.inj (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp t)).2)
        (eq_of_heq (Sigma.mk.inj (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp s)).2)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .top => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .bot => rfl
  | _, _, _, _, _, _, _, _, h, hΓ, hΓ₂, Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .and φ ψ =>
      congrArg₂ WFF.and (WFF.subst_readNamesD hν hdom h hΓ hΓ₂ Ψ hΨ hc Ψ' hΨ' hc' hΔ hp φ)
        (WFF.subst_readNamesD hν hdom h hΓ hΓ₂ Ψ hΨ hc Ψ' hΨ' hc' hΔ hp ψ)
  | _, _, _, _, _, _, _, _, h, hΓ, hΓ₂, Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .or φ ψ =>
      congrArg₂ WFF.or (WFF.subst_readNamesD hν hdom h hΓ hΓ₂ Ψ hΨ hc Ψ' hΨ' hc' hΔ hp φ)
        (WFF.subst_readNamesD hν hdom h hΓ hΓ₂ Ψ hΨ hc Ψ' hΨ' hc' hΔ hp ψ)
  | _, _, _, _, _, _, _, _, h, hΓ, hΓ₂, Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .imp φ ψ =>
      congrArg₂ WFF.imp (WFF.subst_readNamesD hν hdom h hΓ hΓ₂ Ψ hΨ hc Ψ' hΨ' hc' hΔ hp φ)
        (WFF.subst_readNamesD hν hdom h hΓ hΓ₂ Ψ hΨ hc Ψ' hΨ' hc' hΔ hp ψ)
  | _, _, _, _, _, _, d, d', h, hΓ, hΓ₂, Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .all T φ =>
      congrArg (WFF.all T) (WFF.subst_readNamesD hν hdom
        (h.insert (hΓ.rootFresh le_rfl) (fun y n hy => hν y n hy d) T) (hΓ.insert T)
        (hΓ₂.insert T) (Ψ.under d d' T hΔ.root) (Subst.ok_under hΨ T hΔ.root)
        (Subst.coh_under hΨ hc hΓ₂ T hΔ.root) (Ψ'.under d d' T hΔ.root)
        (Subst.ok_under hΨ' T hΔ.root) (Subst.coh_under hΨ' hc' hΓ T hΔ.root) (hΔ.insert T)
        (Subst.preReadD_under hp hΓ (fun y n hy => hν y n hy d) (fun y n hy => hdom y n hy d) T
          hΔ.root) φ)
  | _, _, _, _, _, _, d, d', h, hΓ, hΓ₂, Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .ex T φ =>
      congrArg (WFF.ex T) (WFF.subst_readNamesD hν hdom
        (h.insert (hΓ.rootFresh le_rfl) (fun y n hy => hν y n hy d) T) (hΓ.insert T)
        (hΓ₂.insert T) (Ψ.under d d' T hΔ.root) (Subst.ok_under hΨ T hΔ.root)
        (Subst.coh_under hΨ hc hΓ₂ T hΔ.root) (Ψ'.under d d' T hΔ.root)
        (Subst.ok_under hΨ' T hΔ.root) (Subst.coh_under hΨ' hc' hΓ T hΔ.root) (hΔ.insert T)
        (Subst.preReadD_under hp hΓ (fun y n hy => hν y n hy d) (fun y n hy => hdom y n hy d) T
          hΔ.root) φ)
  | _, _, _, _, _, _, _, _, h, hΓ, hΓ₂, Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .box φ =>
      congrArg WFF.box (WFF.subst_readNamesD hν hdom h.boxIn hΓ.boxIn hΓ₂.boxIn Ψ.box
        (Subst.ok_box hΨ) (Subst.coh_box hΨ hc) Ψ'.box (Subst.ok_box hΨ') (Subst.coh_box hΨ' hc')
        hΔ.boxIn (Subst.preReadD_box hΨ' hp) φ)
  | k, ι, ι', Γ, Γ₂, Δ, _, d', h, hΓ, hΓ₂, Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .dia x hx φ => by
      have hw : (Ψ.at (x.readNamesD ν k)).idxAlong [] = ι (x.readNamesD ν k) :=
        hx.elim fun _ hX => hc _ _ (h x _ hX) [] (by up_free)
      have hw' : (Ψ'.at x).idxAlong [] = ι' x := hx.elim fun _ hX => hc' x _ hX [] (by up_free)
      have hι : ι (x.readNamesD ν k) = ι' x :=
        hx.elim fun _ hX => hw.symm.trans (((hp.ty x _ hX).idx).trans hw')
      have key : ∀ (y y' : VarSymb) (_hy : y = y')
          (hwy : (Ψ.at (x.readNamesD ν k)).idxAlong [] = y)
          (P : ∃ Y, Δ.ref y = some (.VTypeDia Y))
          (p : Subst.Ok (Γ₂.diaIn (x.readNamesD ν k)) (Ψ.dia (x.readNamesD ν k) y))
          (q : Subst.Coh ι (Γ₂.diaIn (x.readNamesD ν k)) (Ψ.dia (x.readNamesD ν k) y))
          (hΔy : (Δ.diaIn y).SlotsFrom d')
          (P' : ∃ Y, Δ.ref y' = some (.VTypeDia Y))
          (p' : Subst.Ok (Γ.diaIn x) (Ψ'.dia x y')) (q' : Subst.Coh ι' (Γ.diaIn x) (Ψ'.dia x y'))
          (hΔy' : (Δ.diaIn y').SlotsFrom d'),
          (WFF.dia y P (WFF.subst ι (Ψ.dia (x.readNamesD ν k) y) p q
              (hΓ₂.diaIn (x.readNamesD ν k)) hΔy
              (WFF.readNamesD hν (h.diaIn x) (hΓ.diaIn x) φ)) : WFF σ Δ d') =
            WFF.dia y' P' (WFF.subst ι' (Ψ'.dia x y') p' q' (hΓ.diaIn x) hΔy' φ) := by
        intro y y' hy hwy P p q hΔy P' p' q' hΔy'
        subst hy
        exact congrArg (WFF.dia y _) (WFF.subst_readNamesD hν hdom (h.diaIn x) (hΓ.diaIn x)
          (hΓ₂.diaIn (x.readNamesD ν k)) _ p q _ p' q' hΔy (Subst.preReadD_dia hΨ' hp hwy) φ)
      exact key _ _ hι hw _ _ _ _ _ _ _ _
  | k, ι, ι', Γ, Γ₂, Δ, _, d', h, hΓ, hΓ₂, Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp,
      .optx hO .arrow y hy φ => by
      obtain ⟨X, hX⟩ := id hy
      have hwt' : (Ψ'.wit y).isWit = true := hp.lands hO y X hX
      have hwt : (Ψ.wit (y.readNamesDW ν k)).isWit = true := (hp.wit hO y X hX).isWit.trans hwt'
      have hw : (Ψ.wit (y.readNamesDW ν k)).idxAlong [] = ι (y.readNamesDW ν k) :=
        hc.wit hO _ X (h.wit y X hX) [] (WitE.lands_nil hwt) (by up_free)
      have hw' : (Ψ'.wit y).idxAlong [] = ι' y := hc'.wit hO y X hX [] (WitE.lands_nil hwt')
          (by up_free)
      have hι : ι (y.readNamesDW ν k) = ι' y :=
        hw.symm.trans (((hp.wit hO y X hX).idx).trans hw')
      have key : ∀ (z z' : VarSymb) (_hz : z = z') (hwz : (Ψ'.wit y).idxAlong [] = z')
          (P : ∃ Y, Δ.wit z = some Y)
          (p : Subst.Ok (Γ₂.optIn (y.readNamesDW ν k)) (Ψ.optIn (y.readNamesDW ν k) z))
          (q : Subst.Coh ι (Γ₂.optIn (y.readNamesDW ν k)) (Ψ.optIn (y.readNamesDW ν k) z))
          (hΔz : (Δ.optIn z).SlotsFrom d')
          (P' : ∃ Y, Δ.wit z' = some Y)
          (p' : Subst.Ok (Γ.optIn y) (Ψ'.optIn y z'))
          (q' : Subst.Coh ι' (Γ.optIn y) (Ψ'.optIn y z'))
          (hΔz' : (Δ.optIn z').SlotsFrom d'),
          (WFF.optx hO .arrow z P (WFF.subst ι (Ψ.optIn (y.readNamesDW ν k) z) p q
              (hΓ₂.optIn (y.readNamesDW ν k)) hΔz
              (WFF.readNamesD hν (h.optIn hX) (hΓ.optIn y) φ)) : WFF σ Δ d') =
            WFF.optx hO .arrow z' P' (WFF.subst ι' (Ψ'.optIn y z') p' q' (hΓ.optIn y) hΔz' φ) := by
        intro z z' hz hwz P p q hΔz P' p' q' hΔz'
        subst hz
        exact congrArg (WFF.optx hO .arrow z _) (WFF.subst_readNamesD hν hdom (h.optIn hX)
          (hΓ.optIn y) (hΓ₂.optIn _) _ p q _ p' q' hΔz
          (Subst.preReadD_optIn h hc hc' hp hO hX hwz) φ)
      change WFF.subst ι Ψ hΨ hc hΓ₂ hΔ (.optx hO .arrow (y.readNamesDW ν k) _
        (WFF.readNamesD hν _ (hΓ.optIn y) φ)) = _
      rw [WFF.subst_optx_wit _ _ _ _ _ _ hO _ _ _ hwt, WFF.subst_optx_wit _ _ _ _ _ _ hO _ _ _ hwt']
      exact key _ _ hι hw' _ _ _ _ _ _ _ _
  | k, ι, ι', Γ, Γ₂, Δ, _, d', h, hΓ, hΓ₂, Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp,
      .optx hO .ident y hy φ => by
      obtain ⟨X, hX⟩ := id hy
      obtain ⟨-, -, hr⟩ := Ctx.witT_spec hX
      have hw : (Ψ.at (y.readNamesD ν k)).idxAlong [] = ι (y.readNamesD ν k) :=
        hc _ _ (h y _ hr) [] (by up_free)
      have hw' : (Ψ'.at y).idxAlong [] = ι' y := hc' y _ hr [] (by up_free)
      have hι : ι (y.readNamesD ν k) = ι' y := hw.symm.trans (((hp.ty y _ hr).idx).trans hw')
      have key : ∀ (z z' : VarSymb) (_hz : z = z') (hwz : (Ψ'.at y).idxAlong [] = z')
          (P : ∃ Y, Δ.witT z = some Y)
          (p : Subst.Ok (Γ₂.optInT (y.readNamesD ν k)) (Ψ.optInT (y.readNamesD ν k) z))
          (q : Subst.Coh ι (Γ₂.optInT (y.readNamesD ν k)) (Ψ.optInT (y.readNamesD ν k) z))
          (hΔz : (Δ.optInT z).SlotsFrom d')
          (P' : ∃ Y, Δ.witT z' = some Y)
          (p' : Subst.Ok (Γ.optInT y) (Ψ'.optInT y z'))
          (q' : Subst.Coh ι' (Γ.optInT y) (Ψ'.optInT y z'))
          (hΔz' : (Δ.optInT z').SlotsFrom d'),
          (WFF.optx hO .ident z P (WFF.subst ι (Ψ.optInT (y.readNamesD ν k) z) p q
              (hΓ₂.optInT (y.readNamesD ν k)) hΔz
              (WFF.readNamesD hν (h.optInT hX) (hΓ.optInT y) φ)) : WFF σ Δ d') =
            WFF.optx hO .ident z' P'
              (WFF.subst ι' (Ψ'.optInT y z') p' q' (hΓ.optInT y) hΔz' φ) := by
        intro z z' hz hwz P p q hΔz P' p' q' hΔz'
        subst hz
        exact congrArg (WFF.optx hO .ident z _) (WFF.subst_readNamesD hν hdom (h.optInT hX)
          (hΓ.optInT y) (hΓ₂.optInT _) _ p q _ p' q' hΔz
          (Subst.preReadD_optInT h hc hc' hp hX hwz) φ)
      exact key _ _ hι hw' _ _ _ _ _ _ _ _
  | _, _, _, _, _, _, _, _, h, _, _, Ψ, hΨ, hc, Ψ', hΨ', hc', _, hp, .here hT s t hO =>
      WFF.here_congr hT (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp s)
        (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp t)
  | _, _, _, _, _, _, _, _, h, _, _, Ψ, hΨ, hc, Ψ', hΨ', hc', _, hp, .back hB L s t =>
      WFF.back_congr hB L (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp s)
        (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp t)
  | _, _, _, _, _, _, d, d', h, hΓ, hΓ₂, Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .retS hB S t Φ =>
      WFF.retS_congr hB S (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp t)
        (WFF.subst_readNamesD hν hdom (h.boxIn.insert (hΓ.boxIn.rootFresh le_rfl)
          (fun y n hy => hν y n hy d) _) (hΓ.boxIn.insert _)
          (hΓ₂.boxIn.insert _) (Ψ.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hΨ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hΨ) (Subst.coh_box hΨ hc) hΓ₂.boxIn _ hΔ.boxIn.root)
          (Ψ'.box.under d d' _ hΔ.boxIn.root) (Subst.ok_under (Subst.ok_box hΨ') _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hΨ') (Subst.coh_box hΨ' hc') hΓ.boxIn _ hΔ.boxIn.root)
          (hΔ.boxIn.insert _) (Subst.preReadD_under (Subst.preReadD_box hΨ' hp) hΓ.boxIn
            (fun y n hy => hν y n hy d) (fun y n hy => hdom y n hy d) _ hΔ.boxIn.root) Φ)
  | k, ι, ι', Γ, Γ₂, Δ, d, d', h, hΓ, hΓ₂, Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp,
      .retxS hB y hy S t Φ => by
      have hw : (Ψ.at (y.readNamesD ν k)).idxAlong [] = ι (y.readNamesD ν k) :=
        hy.elim fun _ hY => hc _ _ (h y _ hY) [] (by up_free)
      have hw' : (Ψ'.at y).idxAlong [] = ι' y := hy.elim fun _ hY => hc' y _ hY [] (by up_free)
      have hι : ι (y.readNamesD ν k) = ι' y :=
        hy.elim fun _ hY => hw.symm.trans (((hp.ty y _ hY).idx).trans hw')
      have key : ∀ (z z' : VarSymb) (_hz : z = z')
          (hwz : (Ψ.at (y.readNamesD ν k)).idxAlong [] = z)
          (P : ∃ Y, Δ.ref z = some (.VTypeDia Y)) (hΔz : (Δ.diaIn z).SlotsFrom d')
          (p : Subst.Ok ((Γ₂.diaIn (y.readNamesD ν k)).insert (.bnd d) S.ty)
            ((Ψ.dia (y.readNamesD ν k) z).under d d' _ hΔz.root))
          (q : Subst.Coh (VarSymb.shiftSlot ι d d')
            ((Γ₂.diaIn (y.readNamesD ν k)).insert (.bnd d) S.ty)
            ((Ψ.dia (y.readNamesD ν k) z).under d d' _ hΔz.root))
          (P' : ∃ Y, Δ.ref z' = some (.VTypeDia Y)) (hΔz' : (Δ.diaIn z').SlotsFrom d')
          (p' : Subst.Ok ((Γ.diaIn y).insert (.bnd d) S.ty)
            ((Ψ'.dia y z').under d d' _ hΔz'.root))
          (q' : Subst.Coh (VarSymb.shiftSlot ι' d d') ((Γ.diaIn y).insert (.bnd d) S.ty)
            ((Ψ'.dia y z').under d d' _ hΔz'.root)),
          (WFF.retxS hB z P S (Term.subst ι Ψ hΨ hc (Term.readNamesD h t))
              (WFF.subst (VarSymb.shiftSlot ι d d')
                ((Ψ.dia (y.readNamesD ν k) z).under d d' _ hΔz.root)
                p q ((hΓ₂.diaIn (y.readNamesD ν k)).insert _) (hΔz.insert _)
                (WFF.readNamesD hν ((h.diaIn y).insert ((hΓ.diaIn y).rootFresh le_rfl)
                  (fun y n hy => hν y n hy d) _) ((hΓ.diaIn y).insert _) Φ)) : WFF σ Δ d') =
            WFF.retxS hB z' P' S (Term.subst ι' Ψ' hΨ' hc' t)
              (WFF.subst (VarSymb.shiftSlot ι' d d') ((Ψ'.dia y z').under d d' _ hΔz'.root)
                p' q' ((hΓ.diaIn y).insert _) (hΔz'.insert _) Φ) := by
        intro z z' hz hwz P hΔz p q P' hΔz' p' q'
        subst hz
        exact WFF.retxS_congr hB _ _ S (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp t)
          (WFF.subst_readNamesD hν hdom ((h.diaIn y).insert ((hΓ.diaIn y).rootFresh le_rfl)
            (fun y n hy => hν y n hy d) _)
            ((hΓ.diaIn y).insert _) ((hΓ₂.diaIn (y.readNamesD ν k)).insert _) _ p q _ p' q'
            (hΔz.insert _) (Subst.preReadD_under (Subst.preReadD_dia hΨ' hp hwz) (hΓ.diaIn y)
              (fun y n hy => hν y n hy d) (fun y n hy => hdom y n hy d) _ hΔz.root) Φ)
      exact key _ _ hι hw _ (hΔ.diaIn _) _ _ _ (hΔ.diaIn _) _ _
  | _, _, _, _, _, _, d, d', h, hΓ, hΓ₂, Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp, .link hV hF t Φ =>
      WFF.link_congr hV hF (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp t)
        (WFF.subst_readNamesD hν hdom (h.boxIn.insert (hΓ.boxIn.rootFresh le_rfl)
          (fun y n hy => hν y n hy d) _) (hΓ.boxIn.insert _)
          (hΓ₂.boxIn.insert _) (Ψ.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hΨ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hΨ) (Subst.coh_box hΨ hc) hΓ₂.boxIn _ hΔ.boxIn.root)
          (Ψ'.box.under d d' _ hΔ.boxIn.root) (Subst.ok_under (Subst.ok_box hΨ') _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hΨ') (Subst.coh_box hΨ' hc') hΓ.boxIn _ hΔ.boxIn.root)
          (hΔ.boxIn.insert _) (Subst.preReadD_under (Subst.preReadD_box hΨ' hp) hΓ.boxIn
            (fun y n hy => hν y n hy d) (fun y n hy => hdom y n hy d) _ hΔ.boxIn.root) Φ)
  | k, ι, ι', Γ, Γ₂, Δ, d, d', h, hΓ, hΓ₂, Ψ, hΨ, hc, Ψ', hΨ', hc', hΔ, hp,
      .linkx hV hF y hy (D := D) t Φ => by
      have hw : (Ψ.at (y.readNamesD ν k)).idxAlong [] = ι (y.readNamesD ν k) :=
        hy.elim fun _ hY => hc _ _ (h y _ hY) [] (by up_free)
      have hw' : (Ψ'.at y).idxAlong [] = ι' y := hy.elim fun _ hY => hc' y _ hY [] (by up_free)
      have hι : ι (y.readNamesD ν k) = ι' y :=
        hy.elim fun _ hY => hw.symm.trans (((hp.ty y _ hY).idx).trans hw')
      have key : ∀ (z z' : VarSymb) (_hz : z = z')
          (hwz : (Ψ.at (y.readNamesD ν k)).idxAlong [] = z)
          (P : ∃ Y, Δ.ref z = some (.VTypeDia Y)) (hΔz : (Δ.diaIn z).SlotsFrom d')
          (p : Subst.Ok ((Γ₂.diaIn (y.readNamesD ν k)).insert (.bnd d) D.ty)
            ((Ψ.dia (y.readNamesD ν k) z).under d d' _ hΔz.root))
          (q : Subst.Coh (VarSymb.shiftSlot ι d d')
            ((Γ₂.diaIn (y.readNamesD ν k)).insert (.bnd d) D.ty)
            ((Ψ.dia (y.readNamesD ν k) z).under d d' _ hΔz.root))
          (P' : ∃ Y, Δ.ref z' = some (.VTypeDia Y)) (hΔz' : (Δ.diaIn z').SlotsFrom d')
          (p' : Subst.Ok ((Γ.diaIn y).insert (.bnd d) D.ty)
            ((Ψ'.dia y z').under d d' _ hΔz'.root))
          (q' : Subst.Coh (VarSymb.shiftSlot ι' d d') ((Γ.diaIn y).insert (.bnd d) D.ty)
            ((Ψ'.dia y z').under d d' _ hΔz'.root)),
          (WFF.linkx hV hF z P (Term.subst ι Ψ hΨ hc (Term.readNamesD h t))
              (WFF.subst (VarSymb.shiftSlot ι d d')
                ((Ψ.dia (y.readNamesD ν k) z).under d d' _ hΔz.root)
                p q ((hΓ₂.diaIn (y.readNamesD ν k)).insert _) (hΔz.insert _)
                (WFF.readNamesD hν ((h.diaIn y).insert ((hΓ.diaIn y).rootFresh le_rfl)
                  (fun y n hy => hν y n hy d) _) ((hΓ.diaIn y).insert _) Φ)) : WFF σ Δ d') =
            WFF.linkx hV hF z' P' (Term.subst ι' Ψ' hΨ' hc' t)
              (WFF.subst (VarSymb.shiftSlot ι' d d') ((Ψ'.dia y z').under d d' _ hΔz'.root)
                p' q' ((hΓ.diaIn y).insert _) (hΔz'.insert _) Φ) := by
        intro z z' hz hwz P hΔz p q P' hΔz' p' q'
        subst hz
        exact WFF.linkx_congr hV hF _ _ (Term.subst_readNamesD h Ψ hΨ hc Ψ' hΨ' hc' hp t)
          (WFF.subst_readNamesD hν hdom ((h.diaIn y).insert ((hΓ.diaIn y).rootFresh le_rfl)
            (fun y n hy => hν y n hy d) _)
            ((hΓ.diaIn y).insert _) ((hΓ₂.diaIn (y.readNamesD ν k)).insert _) _ p q _ p' q'
            (hΔz.insert _) (Subst.preReadD_under (Subst.preReadD_dia hΨ' hp hwz) (hΓ.diaIn y)
              (fun y n hy => hν y n hy d) (fun y n hy => hdom y n hy d) _ hΔz.root) Φ)
      exact key _ _ hι hw _ (hΔ.diaIn _) _ _ _ (hΔ.diaIn _) _ _

end SubstReadNames

end V12M
