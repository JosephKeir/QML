import QML.QML_v12m_OBChild
import QML.QML_v12m_BChild
import QML.QML_v12m_UpDerived

/-!
# QML v12m — an OB child's birth: both edges (docs §12.85)

A `□`-child of a node `tp` made for a true `◇φ`, `φ` up-local: its theory completes the seed
(`obSeed`, consistent by `obchild_consistentW`), its forward edge commits all of the parent's
entries (`obFwd_of_seed`), and its back edge commits nothing yet: weak B's base case
(`BArrow.closed_back`, closed necessities of the child hold at the parent) gives it
(`obFwdData_of_closed`).

Under `⇑` a formula of the empty context's `□` view is not literally closed (its view has a
home), so the back edge's up-local transfer and B's closed transfer are related by the
reach-limited congruence: an up-local formula of an entry-less view is substituted alike by
every substitution (`WFF.subst_congrK` at `0`).

* `obSeed`, `obFwd_of_seed`, `cTransfer_of_seed`.
* `emptyDown`: into `Ctx.empty`; ⭐`obFwdData_of_closed`.
* ⭐`obBirth`: the child's theory, maximal consistent, with `φ`'s image and both edges.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

/-! ## The seed and the forward edge -/

/-- ⭐**An OB child's seed** for `◇φ`: `φ`'s image and the images of the parent's up-local
    necessities. -/
def obSeed [ModalSys.FourFalse] (l : List Entry) (M : Set (WFF σ (ctxOfE l) 0))
    (φ : WFF σ (ctxOfE l).boxIn 0) : Set (WFF σ (ctxOfE (childEB l)) 0) :=
  {obChildArrowW l φ} ∪
    {χ | ∃ ψ, ψ.upReach = 0 ∧ kBox none (kDecl_none _) ψ ∈ M ∧ χ = obChildArrowW l ψ}

/-- ⭐**A theory containing the seed is a forward OB edge's target**, all of the parent's
    entries committed. -/
theorem obFwd_of_seed [ModalSys.FourFalse] (tp : GNodeSt σ) (φ : WFF σ (ctxOfE tp.l).boxIn 0)
    {N : Set (WFF σ (ctxOfE (childEB tp.l)) 0)} (hN : obSeed tp.l tp.M φ ⊆ N) :
    OBFwdData tp ⟨childEB tp.l, N⟩ tp.l (ofRen obChildF) (birthWit tp.l) := by
  have hle := ctxOfD_le_ctxOfE tp.l
  refine ⟨List.suffix_refl _, (entOk_ofRen (itemOk_obChildF tp.l)).of_le hle.boxIn,
    fun y X hy => witOkE_birthB tp.l y X (hle.boxIn.wit y X hy), fun ψ hψu hψ => ?_⟩
  have h := hN (Or.inr ⟨WFF.mono hle.boxIn ψ, (WFF.upReach_mono _ ψ).trans hψu, hψ, rfl⟩)
  change WFF.subst _ _ _ _ _ _ (WFF.mono hle.boxIn ψ) ∈ N at h
  rwa [WFF.subst_mono hle.boxIn _ _ _ Ctx.NoSlots.slots] at h

/-- The parent's closed necessities hold at a theory containing the seed. -/
theorem cTransfer_of_seed [ModalSys.FourFalse] {l : List Entry} {M : Set (WFF σ (ctxOfE l) 0)}
    {φ : WFF σ (ctxOfE l).boxIn 0} {N : Set (WFF σ (ctxOfE (childEB l)) 0)}
    (hN : obSeed l M φ ⊆ N) : CTransfer M N := by
  intro χ hχ
  have h := hN (Or.inr ⟨χ.closed _, WFF.upReach_closed _ χ, hχ, rfl⟩)
  change WFF.subst _ _ _ _ _ _ (WFF.mono _ χ) ∈ N at h
  rwa [WFF.subst_mono_empty _ (Ctx.empty_le _)] at h

/-! ## The back edge from closed transfer -/

theorem empty_boxIn_wit {y : VarSymb} {X : VarType} (h : Ctx.empty.boxIn.wit y = some X) :
    False :=
  absurd (Ctx.boxIn_wit.mp h).2.2 (by rw [Ctx.ref_empty]; simp)

/-- Into `Ctx.empty`, from its `□` view (which has no entries). -/
def emptyDown (σ : Signature) : Subst σ Ctx.empty := Subst.idS σ Ctx.empty

theorem ok_emptyDown : Subst.Ok Ctx.empty.boxIn (emptyDown σ) :=
  ⟨fun v T _ hv => absurd hv (by rw [boxIn_empty v]; simp),
    fun _ _ _ hy => (empty_boxIn_wit hy).elim⟩

theorem coh_emptyDown : Subst.Coh id Ctx.empty.boxIn (emptyDown σ) :=
  Subst.coh_of ok_emptyDown (fun v T _ hv => absurd hv (by rw [boxIn_empty v]; simp))
    (fun _ _ _ hy => (empty_boxIn_wit hy).elim)
    (fun _ _ _ _ hy => (empty_boxIn_wit hy).elim)
    (fun _ _ _ _ hy => (empty_boxIn_wit hy).elim)
    (fun x _ _ hy => absurd (Ctx.witT_spec hy).2.2
      (by rw [Ctx.ref_none_of_rootFresh (fun v _ => boxIn_empty v) x rfl]; simp))
    (fun x _ _ hy => absurd (Ctx.witT_spec hy).2.2
      (by rw [Ctx.ref_none_of_rootFresh (fun v _ => boxIn_empty v) x rfl]; simp))
    (Subst.homesFit_of_target_none rfl)

/-- Any two substitutions agree on the empty context's `□` view. -/
theorem sim_emptyBox {Δ : Ctx} (θ θ' : Subst σ Δ) : Subst.Sim Ctx.empty.boxIn θ θ' :=
  Subst.sim_of (fun v _ _ hv => absurd hv (by rw [boxIn_empty v]; simp))
    (fun _ _ _ hy => (empty_boxIn_wit hy).elim)

/-- ⭐**An up-local formula of the empty context's `□` view is substituted alike by every
    substitution**: the view has no entries, and the formula reaches no home. -/
theorem emptyBox_subst_eq {Δ : Ctx} (hΔ : Δ.SlotsFrom 0) (θ θ' : Subst σ Δ)
    (hθ : Subst.Ok Ctx.empty.boxIn θ) (hθ' : Subst.Ok Ctx.empty.boxIn θ')
    {ι ι' : VarSymb → VarSymb} (hc : Subst.Coh ι Ctx.empty.boxIn θ)
    (hc' : Subst.Coh ι' Ctx.empty.boxIn θ') (ψ : WFF σ Ctx.empty.boxIn 0) (hψu : ψ.upReach = 0) :
    WFF.subst ι θ hθ hc Ctx.NoSlots.slots hΔ ψ = WFF.subst ι' θ' hθ' hc' Ctx.NoSlots.slots hΔ ψ :=
  WFF.subst_congrK θ θ' hθ hθ' hc hc' _ hΔ (sim_emptyBox _ _) 0 ψ hψu.le
    (fun _ => by split <;> trivial)

/-- An up-local formula of the empty context's `□` view, weakened, is its reading in
    `Ctx.empty`, weakened. -/
theorem mono_emptyBox {Δ : Ctx} (hΔ : Δ.SlotsFrom 0) (h : Ctx.empty.boxIn.Le Δ)
    (h' : Ctx.empty.Le Δ) (ψ : WFF σ Ctx.empty.boxIn 0) (hψu : ψ.upReach = 0) :
    WFF.mono h ψ = WFF.mono h' (WFF.subst id (emptyDown σ) ok_emptyDown coh_emptyDown
      Ctx.NoSlots.slots (Ctx.SlotsFrom.empty 0) ψ) := by
  conv_lhs => rw [← WFF.subst_id Subst.ok_idS Subst.coh_idS Ctx.NoSlots.slots ψ]
  rw [WFF.mono_subst h _ _ _ _ _ hΔ, WFF.mono_subst h' _ _ _ _ _ hΔ]
  exact emptyBox_subst_eq hΔ _ _ _ _ _ _ ψ hψu

/-- ⭐**Closed transfer gives an OB edge with nothing committed**: an up-local formula of the
    empty context's `□` view is a closed formula, read anywhere. -/
theorem obFwdData_of_closed {tk tp : GNodeSt σ} (h : CTransfer tk.M tp.M)
    (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) : OBFwdData tk tp [] f fw := by
  haveI : Ctx.empty.Flat := ctxOfD_flat []
  have hf : EntOk (ctxOfD []).boxIn (ctxOfE tp.l) f :=
    fun v _ _ hv => absurd hv (by change Ctx.empty.boxIn v ≠ _; rw [boxIn_empty v]; simp)
  have hw : WitOkE (ctxOfD []) (ctxOfE tp.l) fw := fun _ _ hy => (empty_boxIn_wit hy).elim
  refine ⟨List.nil_suffix, hf, hw, fun ψ hψu hψ => ?_⟩
  have hle := ctxOfD_le_of_suffix (cl := []) (l := tk.l) List.nil_suffix
  have hbox := h _ (by
    change WFF.box (WFF.mono _ _) ∈ tk.M
    rw [← mono_emptyBox Ctx.NoSlots.slots hle.boxIn _ ψ hψu]
    exact hψ)
  change WFF.mono _ _ ∈ tp.M at hbox
  refine (congrArg (· ∈ tp.M) ?_).mp hbox
  rw [WFF.mono_subst _ _ _ _ _ _ Ctx.NoSlots.slots]
  exact emptyBox_subst_eq Ctx.NoSlots.slots _ _ _ (ok_eSW hf hw) _ (coh_eSW hf hw) ψ hψu

/-! ## The birth -/

/-- ⭐**An OB child's birth**: for a true `◇φ`, `φ` up-local, at a node with a maximal consistent
    theory, the completed seed is maximal consistent, holds `φ`'s image, and is the target of the
    forward edge and the source of the back edge (weak B). -/
theorem obBirth [ModalSys.FourFalse] (hB : ModalSys.B = true) (hT : ModalSys.T = false)
    {tp : GNodeSt σ} (hp : Theory.IsMCS tp.M) {φ : WFF σ (ctxOfE tp.l).boxIn 0}
    (hφu : φ.upReach = 0) (hφ : kDia none (kDecl_none _) φ ∈ tp.M) :
    let N := complete (obSeed tp.l tp.M φ)
    Theory.IsMCS N ∧ obChildArrowW tp.l φ ∈ N ∧
      OBFwdData tp ⟨childEB tp.l, N⟩ tp.l (ofRen obChildF) (birthWit tp.l) ∧
      ∀ f fw, OBFwdData ⟨childEB tp.l, N⟩ tp [] f fw := by
  intro N
  obtain ⟨hS, hN⟩ := complete_spec (obchild_consistentW hT hp hφu hφ)
  refine ⟨hN, hS (Or.inl rfl), obFwd_of_seed tp φ hS, fun f fw => ?_⟩
  exact obFwdData_of_closed (tk := ⟨childEB tp.l, N⟩) (closed_back hB hp hN
    (cTransfer_of_seed hS)) f fw

end OBArrow

end V12M
