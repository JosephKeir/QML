import QML.QML_v12m_WitSplit
import QML.QML_v12m_FreshWit

/-!
# QML v12m — readings of a witness and substitutions commute

The realisation of a root's witnesses (docs §12.57, step 3 (C), "(C1)") reads witnesses at
optional values on both sides of an edge: the parent's (`Subst.setWit`, a witness of a view) and
the child's (`Subst.fillWit`, a fresh witness root).  Both readings commute with the edge's
substitution:

* ⭐`Subst.updWit θ y e`: `θ` with `y`'s witness entry replaced by `e`; index map `updIdx` (along
  the paths where `e` has an address, `e`'s indices); `ok_updWit`, `coh_updWit` under
  `Ctx.LandsFree` (nothing else of the context reaches those paths).
* ⭐`WFF.subst_setWit_comp`: reading at a value or absence, then substituting, is substituting
  with the entry pushed through.
* ⭐`WFF.fillWit_subst`: substituting with `y` sent to a fresh witness root `u`, then reading `u`,
  is substituting with `y` sent to the reading.
-/

namespace V12M

variable [ModalSys] {σ : Signature}

/-- **Nothing else of `Γ` reaches the paths where `e` has an address below `y`**: no declared
    address, and no other witness, extends to `y.ext q` for `e.Lands q`.  For an absence nothing;
    for a value `Ctx.ContentFree`; for a witness also `y` itself. -/
def Ctx.LandsFree (Γ : Ctx) {Δ : Ctx} (y : VarSymb) (e : WitE σ Δ) : Prop :=
  ∀ w, ((∃ T, Γ.ref w = some T) ∨ ((∃ Y, Γ.wit w = some Y) ∧ w ≠ y)) →
    ∀ p q, e.Lands q → w.ext p ≠ y.ext q

theorem Ctx.landsFree_of_contentFree {Δ : Ctx} {Γ : Ctx} {y : VarSymb} (h : Γ.ContentFree y)
    {e : WitE σ Δ} (he : e.isWit = false) : Γ.LandsFree y e := by
  intro w hw p q hq
  rcases q with _ | ⟨s, q⟩
  · cases e <;> first | exact (hq : False).elim | cases he
  · obtain rfl := WitE.lands_cons hq
    exact h w hw p q

namespace Subst

variable {Δ : Ctx}

/-- ⭐**Replace a witness's entry.** -/
def updWit (θ : Subst σ Δ) (y : VarSymb) (e : WitE σ Δ) : Subst σ Δ where
  ty := θ.ty
  wit y' := if y' = y then e else θ.wit y'
  home := θ.home

open Classical in
/-- Its index map: along the paths where the new entry has an address, the entry's indices. -/
noncomputable def updIdx (ι : VarSymb → VarSymb) (y : VarSymb) (e : WitE σ Δ) :
    VarSymb → VarSymb :=
  fun v => if h : ∃ q, v = y.ext q ∧ e.Lands q then e.idxAlong h.choose else ι v

theorem updWit_wit_self (θ : Subst σ Δ) (y : VarSymb) (e : WitE σ Δ) :
    (θ.updWit y e).wit y = e := if_pos rfl

theorem updWit_wit_ne (θ : Subst σ Δ) {y y' : VarSymb} (e : WitE σ Δ) (h : y' ≠ y) :
    (θ.updWit y e).wit y' = θ.wit y' := if_neg h

theorem at_updWit (θ : Subst σ Δ) (y : VarSymb) (e : WitE σ Δ) :
    ∀ v, (θ.updWit y e).at v = θ.at v
  | .root _ => rfl
  | .step v s => by
      change (if s.isStruct then ((θ.updWit y e).at v).proj s else θ (.step v s)) =
        (if s.isStruct then (θ.at v).proj s else θ (.step v s))
      rw [at_updWit θ y e v]

theorem updIdx_lands (ι : VarSymb → VarSymb) (y : VarSymb) (e : WitE σ Δ) {q : List Step}
    (hq : e.Lands q) : updIdx ι y e (y.ext q) = e.idxAlong q := by
  have h : ∃ q', y.ext q = y.ext q' ∧ e.Lands q' := ⟨q, rfl, hq⟩
  unfold updIdx
  rw [dif_pos h, ← VarSymb.ext_inj_path h.choose_spec.1]

theorem updIdx_of {ι : VarSymb → VarSymb} {y v : VarSymb} {e : WitE σ Δ}
    (hv : ∀ q, e.Lands q → v ≠ y.ext q) : updIdx ι y e v = ι v :=
  dif_neg fun ⟨q, hq, hl⟩ => hv q hl hq

theorem ok_updWit {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) {e : WitE σ Δ} (he : e.OkW X) : Ok Γ (θ.updWit y e) := by
  refine ⟨fun v T hlp hv => hθ v T hlp hv, fun hO y' Y hy' => ?_⟩
  by_cases h : y' = y
  · subst h
    rw [updWit_wit_self]
    rw [hy] at hy'
    cases hy'
    exact he
  · rw [updWit_wit_ne _ _ h]
    exact hθ.wit hO y' Y hy'

theorem coh_updWit {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hc : Coh ι Γ θ) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (hcf : Γ.ContentFree y) {e : WitE σ Δ} (he : e.OkW X) (hlf : Γ.LandsFree y e) :
    Coh (updIdx ι y e) Γ (θ.updWit y e) := by
  have hnd : ∀ {y' : VarSymb} {Y : VarType}, Γ (.step y' .dia) = some Y → y' ≠ y :=
    fun {y'} {Y} hyd he' => by
      subst he'
      exact hcf (.step y' .dia) (.inl ⟨Y, (Ctx.ref_nonproj Γ rfl).trans hyd⟩) [] [] rfl
  refine coh_of (ok_updWit hθ hy he) (hhome := fun hU => hc.home hU)
    (fun v T hlp hv p _ => ?_) (fun hO y' Y hy' p hp _ => ?_)
    (fun hO y' Y z hy' hyd hz => ?_) (fun hO y' Y z hy' hyd hz hwt => ?_)
    (fun y' Y z hy' hyd hz => ?_) (fun y' Y z hy' hyd hz => ?_)
  · have hr : Γ.ref v = some T := (Ctx.ref_nonproj Γ hlp).trans hv
    change (θ v).idxAlong p = _
    rw [updIdx_of fun q hq h => hlf v (.inl ⟨T, hr⟩) p q hq h, ← at_nonproj θ hlp]
    exact hc v T hr p (by up_free)
  · by_cases h : y' = y
    · subst h
      rw [updWit_wit_self] at hp ⊢
      exact (updIdx_lands ι y' e hp).symm
    · rw [updWit_wit_ne _ _ h] at hp ⊢
      rw [updIdx_of fun q hq h' => hlf y' (.inr ⟨⟨Y, hy'⟩, h⟩) p q hq h']
      exact hc.wit hO y' Y hy' p hp (by up_free)
  · have hne := hnd hyd
    rw [updWit_wit_ne _ _ hne] at hz ⊢
    exact hc.opened hO y' Y z hy' hyd hz
  · have hne := hnd hyd
    rw [updWit_wit_ne _ _ hne] at hz hwt
    exact hc.openedTo hO y' Y z hy' hyd hz hwt
  · rw [at_updWit] at hz ⊢
    exact hc.openedT y' Y z hy' hyd hz
  · rw [at_updWit] at hz
    exact hc.openedToT y' Y z hy' hyd hz

end Subst

/-! ## Reading at the parent, then substituting -/

theorem WitE.okW_comp_nw {Δ₁ Δ₂ : Ctx} {ι₂ : VarSymb → VarSymb} (θ₂ : Subst σ Δ₂)
    (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂) :
    ∀ {e : WitE σ Δ₁} {X : VarType}, e.OkW X → e.isWit = false →
      (e.comp θ₂ hθ₂ hc₂).OkW X ∧ (e.comp θ₂ hθ₂ hc₂).isWit = false
  | .absent, _, _, _ => ⟨trivial, rfl⟩
  | .val _, _, he, _ => ⟨he, rfl⟩
  | .hide, _, he, _ => False.elim he
  | .ren _, _, _, h => nomatch h
  | .tm _ _, _, _, h => nomatch h

/-- ⭐**Reading at the parent, then substituting**, is substituting with the reading's entry pushed
    through.  The reading may land in a larger context `Δ₀` (a value at a fresh name). -/
theorem WFF.subst_setWit_comp {ι : VarSymb → VarSymb} {Γ Δ₀ Δ : Ctx} {d d₀ d' : ℕ}
    (hle : Γ.Le Δ₀) (θ : Subst σ Δ) (hθ : Subst.Ok Δ₀ θ) (hc : Subst.Coh ι Δ₀ θ) {y : VarSymb}
    {X : VarType} (hy : Γ.wit y = some X) (hcf : Γ.ContentFree y)
    (hcfΔ : ∀ e' : WitE σ Δ, e'.isWit = false → Γ.LandsFree y e') {e : WitE σ Δ₀}
    (he : e.OkW X) (hw : e.isWit = false) (hΓ : Γ.SlotsFrom d) (hΔ₀ : Δ₀.SlotsFrom d₀)
    (hΔ : Δ.SlotsFrom d') (ψ : WFF σ Γ d) :
    WFF.subst ι θ hθ hc hΔ₀ hΔ (WFF.subst (Subst.setWitIdx y e) (Subst.setWit Δ₀ y e)
        (Subst.ok_setWit hle hy he)
        (Subst.coh_setWit hle hy hcf he fun h => by
          cases e <;> first | exact (h : False).elim | cases hw) hΓ hΔ₀ ψ) =
      WFF.subst (Subst.updIdx ι y (e.comp θ hθ hc)) (θ.updWit y (e.comp θ hθ hc))
        (Subst.ok_updWit (hθ.restrict hle) hy (WitE.okW_comp_nw θ hθ hc he hw).1)
        (Subst.coh_updWit (hθ.restrict hle) (hc.restrict hle) hy hcf
          (WitE.okW_comp_nw θ hθ hc he hw).1 (hcfΔ _ (WitE.okW_comp_nw θ hθ hc he hw).2))
        hΓ hΔ ψ := by
  refine WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _ ?_ ψ
    (Subst.simHomes_comp_idL_le _ _ hc.home hle.home (fun _ => rfl) fun _ => rfl)
  refine Subst.sim_of (fun v T hlp hv => ?_) fun _ y' Y hy' => ?_
  · change SubE.Sim T (θ v) ((SubE.ren v).comp θ hθ hc)
    change SubE.Sim T (θ v) (θ.at v)
    rw [Subst.at_nonproj θ hlp]
    exact .refl _
  · by_cases h : y' = y
    · subst h
      rw [Subst.updWit_wit_self]
      change WitE.Sim Y _ (((Subst.setWit Δ₀ y' e).wit y').comp θ hθ hc)
      rw [Subst.setWit_wit_self]
      exact .refl _
    · rw [Subst.updWit_wit_ne _ _ h]
      change WitE.Sim Y _ (((Subst.setWit Δ₀ y e).wit y').comp θ hθ hc)
      rw [Subst.setWit_wit_ne h]
      exact .refl _

/-! ## Substituting to a fresh witness root, then reading it -/

section Fill

variable {Δ : Ctx} {u : ℕ} {X : VarType}

/-- A term of `Δ`, weakened to `Δ + u` and read at `u`, is itself. -/
theorem Term.subst_fillWit_mono (hu : Δ.RootFresh (.free u)) {e : WitE σ Δ} (he : e.OkW X)
    {T : VarType} {a : Ann T} (t : Term σ Δ T a) :
    (⟨_, Term.subst (Subst.fillWitIdx u e) (Subst.fillWit Δ u e) (Subst.ok_fillWit hu he)
      (Subst.coh_fillWit hu he) (Term.mono (Ctx.le_addWit hu X) t)⟩ : Σ b, Term σ Δ T b) =
      ⟨_, t⟩ := by
  rw [Term.subst_mono]
  refine (Term.subst_ren (Ctx.Le.refl Δ) _ _ _ (fun v _ _ => Subst.at_fillWit u e v) t).trans ?_
  rw [Term.mono_refl]

/-- An entry of `Δ`, weakened and read at the fresh witness `u`, is itself. -/
theorem SubE.comp_fillWit_mono (hu : Δ.RootFresh (.free u)) {e : WitE σ Δ} (he : e.OkW X) :
    ∀ s : SubE σ Δ, (s.mono (Ctx.le_addWit hu X)).comp (Subst.fillWit Δ u e)
      (Subst.ok_fillWit hu he) (Subst.coh_fillWit hu he) = s
  | .hide => rfl
  | .ren w => Subst.at_fillWit u e w
  | .tm t => SubE.tm_eq_of_sig (Term.subst_fillWit_mono hu he t)

/-- ⭐**Substituting with `y` sent to a fresh witness root, then reading the root**, is
    substituting with `y` sent to the reading — when `θ₀`'s other witness entries are no
    contents read at a witness (`.tm`). -/
theorem WFF.fillWit_subst {ι₀ : VarSymb → VarSymb} {Γ : Ctx} {d d' : ℕ} (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) (hu : Δ.RootFresh (.free u)) (θ₀ : Subst σ Δ)
    (hθ₀ : Subst.Ok Γ θ₀) (hc₀ : Subst.Coh ι₀ Γ θ₀) {y : VarSymb} (hy : Γ.wit y = some X)
    (hcf : Γ.ContentFree y)
    (hlf : Γ.LandsFree y (WitE.ren (σ := σ) (Δ := Δ.addWit u X) (.root (.free u))))
    (hnt : ∀ y', y' ≠ y → (θ₀.wit y').isWit = true → ∃ w, θ₀.wit y' = .ren w)
    {e : WitE σ Δ} (he : e.OkW X) (hlfe : Γ.LandsFree y e)
    (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d') (ψ : WFF σ Γ d) :
    WFF.subst (Subst.fillWitIdx u e) (Subst.fillWit Δ u e) (Subst.ok_fillWit hu he)
        (Subst.coh_fillWit hu he) (hΔ.addWit u X) hΔ
        (WFF.subst (Subst.updIdx ι₀ y (.ren (.root (.free u))))
          ((θ₀.mono (Ctx.le_addWit hu X)).updWit y (.ren (.root (.free u))))
          (Subst.ok_updWit (Subst.ok_mono hθ₀ _) hy (Ctx.addWit_wit_of hO hk hu))
          (Subst.coh_updWit (Subst.ok_mono hθ₀ _) (Subst.coh_mono hc₀ _) hy hcf
            (Ctx.addWit_wit_of hO hk hu) hlf) hΓ (hΔ.addWit u X) ψ) =
      WFF.subst (Subst.updIdx ι₀ y e) (θ₀.updWit y e) (Subst.ok_updWit hθ₀ hy he)
        (Subst.coh_updWit hθ₀ hc₀ hy hcf he hlfe) hΓ hΔ ψ := by
  refine WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _ ?_ ψ
    (Subst.simHomes_comp_id _ _ (fun hU => Subst.homesFit_mono hc₀.home (Ctx.le_addWit hu X) hU)
      rfl (fun _ => HEq.rfl)
      fun hU => (Subst.mono_home_self θ₀ (Ctx.le_addWit hu X) rfl hU).symm)
  refine Subst.sim_of (fun v T _ _ => ?_) fun _ y' Y hy' => ?_
  · change SubE.Sim T (θ₀ v) (((θ₀ v).mono _).comp _ _ _)
    rw [SubE.comp_fillWit_mono hu he]
    exact .refl _
  · by_cases h : y' = y
    · subst h
      rw [Subst.updWit_wit_self]
      change WitE.Sim Y e ((((θ₀.mono _).updWit y' _).wit y').comp _ _ _)
      rw [Subst.updWit_wit_self]
      change WitE.Sim Y e ((Subst.fillWit Δ u e).wit (.root (.free u)))
      rw [Subst.fillWit_wit_self]
      exact .refl _
    · rw [Subst.updWit_wit_ne _ _ h]
      change WitE.Sim Y _ ((((θ₀.mono _).updWit y _).wit y').comp _ _ _)
      rw [Subst.updWit_wit_ne _ _ h]
      change WitE.Sim Y _ (((θ₀.wit y').mono _).comp _ _ _)
      have hok := hθ₀.wit ‹_› y' Y hy'
      cases hw : θ₀.wit y' with
      | ren w =>
          rw [hw] at hok
          have hne : w ≠ .root (.free u) := fun e' => by
            subst e'
            change Δ.wit _ = some Y at hok
            rw [hu.wit _ rfl] at hok
            cases hok
          change WitE.Sim Y (.ren w) ((Subst.fillWit Δ u e).wit w)
          rw [Subst.fillWit_wit_ne hne]
          exact .refl _
      | absent => exact .refl _
      | hide => exact .refl _
      | val t =>
          change WitE.Sim Y (.val t) (.val (Term.subst _ _ _ _ (Term.mono _ t)))
          rw [WitE.val_eq_of_sig (Term.subst_fillWit_mono hu he t)]
          exact .refl _
      | tm z b =>
          obtain ⟨w, hw'⟩ := hnt y' h (by rw [hw]; rfl)
          rw [hw] at hw'
          cases hw'

end Fill

end V12M
