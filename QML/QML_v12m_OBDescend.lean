import QML.QML_v12m_OBFair

/-!
# QML v12m — OB's edges transfer the full language's `□` view (docs §12.88 4, E1)

An OB edge's transfer is stated over the committed **declarations'** `□` view `(ctxOfD cl).boxIn`
(§12.84 4).  The truth lemma meets `□ψ` over a world's **full** language `(ctxOfE l).boxIn`.  The
two views have the same items and witnesses (`addWit` at a fresh root declares nothing,
`ctxOfD_apply`), and differ only in their homes.  So an up-local formula moves down: substitute
along the identity with no home (`pullRen`), and weakening back gives the formula again
(`subst_congrK 0`, which ignores homes, then `subst_id`) — §12.85's pull-back argument.

* `ctxOfD_apply`, `ctxOfD_ref`, `ctxOfD_boxIn_apply`, `ctxOfD_boxIn_wit`: the declarations agree.
* ⭐`descD`, ⭐`mono_descD`: the descent and its round trip on up-local formulas.
* `EntOk.ofD`, `WitOkE.ofD`: an edge's maps type the full view.
* ⭐`OBTransferW.full`: an edge transfers up-local necessities of the full language's `□` view of
  any committed suffix.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

/-! ## The declarations agree -/

/-- ⭐The committed declarations declare what the full context declares. -/
theorem ctxOfD_apply : ∀ (l : List Entry) (v : VarSymb), ctxOfD l v = ctxOfE l v
  | [], _ => rfl
  | .decl A :: l, v => by
      rw [ctxOfD_cons_decl, ctxOfE_cons_decl, Ctx.insert_apply, Ctx.insert_apply,
        ctxOfD_apply l v]
  | .wit X :: l, v => by
      rw [ctxOfD_cons_wit, ctxOfE_cons_wit, Ctx.addWit_apply, ctxOfD_apply l v]
      split_ifs with h
      · exact (ctxOfE_fresh (l := l) le_rfl).ty v h
      · rfl

theorem ctxOfD_ref (l : List Entry) (v : VarSymb) : (ctxOfD l).ref v = (ctxOfE l).ref v := by
  cases h : (ctxOfE l).ref v with
  | some T => exact Ctx.ref_of_ty (fun w U hw => by rwa [ctxOfD_apply]) h
  | none =>
      cases h' : (ctxOfD l).ref v with
      | none => rfl
      | some T =>
          rw [Ctx.ref_of_ty (fun w U hw => by rwa [← ctxOfD_apply]) h'] at h
          cases h

theorem ctxOfD_boxIn_apply (l : List Entry) (v : VarSymb) :
    (ctxOfD l).boxIn v = (ctxOfE l).boxIn v := by
  have h : (ctxOfD l).ref = (ctxOfE l).ref := funext (ctxOfD_ref l)
  unfold Ctx.boxIn
  dsimp only
  rw [h]

theorem ctxOfD_boxIn_wit (l : List Entry) (y : VarSymb) :
    (ctxOfD l).boxIn.wit y = (ctxOfE l).boxIn.wit y := by
  have h : (ctxOfD l).ref = (ctxOfE l).ref := funext (ctxOfD_ref l)
  change (ctxOfD l).boxWit y = (ctxOfE l).boxWit y
  unfold Ctx.boxWit
  rw [h]

/-- The full view renames into the declarations' view by the identity. -/
theorem renFitsDE (l : List Entry) :
    Subst.RenFits (ctxOfE l).boxIn (ctxOfD l).boxIn id id id :=
  ⟨fun _ _ hv => Ctx.ref_of_ty (fun w U hw => by rwa [ctxOfD_boxIn_apply]) hv,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun y X hy => by rwa [ctxOfD_boxIn_wit],
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-! ## The descent -/

/-- ⭐**An up-local formula of the full `□` view, in the declarations' view**: along the identity
    with no home. -/
noncomputable def descD (hT : ModalSys.T = false) (l : List Entry)
    (ψ : WFF σ (ctxOfE l).boxIn 0) : WFF σ (ctxOfD l).boxIn 0 :=
  WFF.subst (fun x => id (id x)) ((Subst.idS σ (ctxOfD l).boxIn).pullRen id id)
    (Subst.ok_pullRen Subst.ok_idS (renFitsDE l))
    (Subst.coh_pullRen Subst.ok_idS Subst.coh_idS (renFitsDE l) hT)
    Ctx.NoSlots.slots Ctx.NoSlots.slots ψ

theorem upReach_descD (hT : ModalSys.T = false) (l : List Entry)
    (ψ : WFF σ (ctxOfE l).boxIn 0) : (descD hT l ψ).upReach ≤ ψ.upReach :=
  WFF.upReach_subst _ _ _ _ _ ψ

/-- ⭐**The descent's round trip**: weakening back gives the formula, when it is up-local. -/
theorem mono_descD (hT : ModalSys.T = false) (l : List Entry) (ψ : WFF σ (ctxOfE l).boxIn 0)
    (hψ : ψ.upReach = 0) : WFF.mono (ctxOfD_le_ctxOfE l).boxIn (descD hT l ψ) = ψ := by
  unfold descD
  rw [WFF.mono_subst _ _ _ _ _ _ Ctx.NoSlots.slots]
  refine (WFF.subst_congrK _ (Subst.idS σ _) _ Subst.ok_idS _ Subst.coh_idS _ _
    (Subst.sim_of (fun v T hl hv => ?_) (fun _ y Y _ => ?_)) 0 ψ hψ.le
    (fun _ => by split <;> trivial)).trans (WFF.subst_id _ _ _ ψ)
  · change SubE.Sim T (SubE.mono _ ((Subst.idS σ (ctxOfD l).boxIn).at v)) (.ren v)
    rw [Subst.at_idS]
    exact .refl _
  · exact .refl _

/-! ## The edges' maps type the full view -/

theorem EntOk.ofD {l : List Entry} {Δ : Ctx} {f : VarSymb → LEnt σ}
    (h : EntOk (ctxOfD l).boxIn Δ f) : EntOk (ctxOfE l).boxIn Δ f :=
  fun v T hl hv => h v T hl (by rwa [ctxOfD_boxIn_apply])

theorem WitOkE.ofD {l : List Entry} {Δ : Ctx} {fw : VarSymb → ℕ}
    (h : WitOkE (ctxOfD l) Δ fw) : WitOkE (ctxOfE l) Δ fw :=
  fun y X hy => h y X (by rwa [ctxOfD_boxIn_wit])

/-! ## Transfer over the full view -/

/-- ⭐**An OB edge transfers the full language's `□` view**: for a committed suffix `L` of the
    committed entries, every up-local `ψ` of `(ctxOfE L).boxIn` with `□ψ` in the source theory is
    sent along `eSW` into the target's. -/
theorem OBTransferW.full (hT : ModalSys.T = false) {Γ : Ctx} {M : Set (WFF σ Γ 0)}
    {cl : List Entry} {hle : (ctxOfD cl).Le Γ} {Γt : Ctx} [Γt.Flat] {N : Set (WFF σ Γt 0)}
    {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ} {hf : EntOk (ctxOfD cl).boxIn Γt f}
    {hw : WitOkE (ctxOfD cl) Γt fw} (htr : OBTransferW M (ctxOfD cl) hle N f fw hf hw)
    {L : List Entry} (hL : L <:+ cl) (hleL : (ctxOfE L).Le Γ)
    (hfE : EntOk (ctxOfE L).boxIn Γt f) (hwE : WitOkE (ctxOfE L) Γt fw)
    (ψ : WFF σ (ctxOfE L).boxIn 0) (hψu : ψ.upReach = 0)
    (hψ : WFF.mono hleL (WFF.box ψ) ∈ M) :
    WFF.subst (eIdxW f fw) (eSW σ Γt f fw) (ok_eSW hfE hwE) (coh_eSW hfE hwE)
      Ctx.NoSlots.slots Ctx.NoSlots.slots ψ ∈ N := by
  have hDL := ctxOfD_le_ofD hL
  have hu : (WFF.mono hDL.boxIn (descD hT L ψ)).upReach = 0 :=
    (WFF.upReach_mono _ _).trans (Nat.le_zero.mp ((upReach_descD hT L ψ).trans hψu.le))
  have hm : WFF.mono hle (WFF.box (WFF.mono hDL.boxIn (descD hT L ψ))) ∈ M := by
    have e : WFF.mono hle (WFF.box (WFF.mono hDL.boxIn (descD hT L ψ))) =
        WFF.mono hleL (WFF.box (WFF.mono (ctxOfD_le_ctxOfE L).boxIn (descD hT L ψ))) := by
      change WFF.box (WFF.mono _ (WFF.mono _ _)) = WFF.box (WFF.mono _ (WFF.mono _ _))
      rw [WFF.mono_mono, WFF.mono_mono]
    rw [e, mono_descD hT L ψ hψu]
    exact hψ
  have h₁ := htr _ hu hm
  rw [WFF.subst_mono _ _ _ _ Ctx.NoSlots.slots] at h₁
  rw [← mono_descD hT L ψ hψu, WFF.subst_mono _ _ _ _ Ctx.NoSlots.slots]
  exact h₁

end OBArrow

end V12M
