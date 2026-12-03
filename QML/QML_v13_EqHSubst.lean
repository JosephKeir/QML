import QML.QML_v13_Leibniz

/-!
# QML v13 — symmetry and transitivity of `≡`

* `Term.subst_eta`: substituting an η-expanded address gives its entry's term;
* `WFF.subst_eqH`: substitution commutes with `≡`;
* `Proof.eqH_symm`, `Proof.eqH_trans`: Leibniz at `x ≡ t` and at `t ≡ x`, as v12m's.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

theorem Term.one_eq {Γ : Ctx} (t : Term σ Γ .VTypeOne) : t = .unit := by
  cases t
  rfl

/-- ⭐**Substituting an η-expanded address** gives its entry's term. -/
theorem Term.subst_eta (θ : Subst σ) :
    ∀ (U : VarType) {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers)
      (v : VarSymb) (hv : Γ.ty v = some U),
      Term.subst θ hf hθ (Term.eta U v hv) = (θ.at v).toTerm Δ U (hθ.fits_ty hf hv)
  | .Var, _, _, _, _, _, _ => (SubE.toTerm_var _ _).symm
  | .VTypeOne, _, _, _, _, _, _ => (Term.one_eq _).symm
  | .VTypeProd A B, _, _, hf, hθ, v, hv => by
      rw [SubE.toTerm_prod _ _ (hθ.fits_ty hf (Ctx.ty_fst hv)) (hθ.fits_ty hf (Ctx.ty_snd hv))]
      simp only [Term.eta, Term.subst]
      rw [Term.subst_eta θ A, Term.subst_eta θ B]
      rfl
  | .VTypeBox A, Γ, Δ, hf, hθ, v, hv => by
      have hf' : Γ.push.focus = Δ.push.focus := by simp only [Ctx.push, hf]
      rw [SubE.toTerm_box _ _ ((hθ.ctxPush hf).fits_ty hf' (Ctx.ty_box hv))]
      simp only [Term.eta, Term.subst]
      rw [Term.subst_eta θ A]
      rfl
  | .VTypeDia A, Γ, Δ, hf, hθ, v, hv => by
      have hf' : (Γ.push.openW (.step v (.dia 1))).focus =
          (Δ.push.openW ((θ.at v).dw 1)).focus := by
        simp only [Ctx.openW, Ctx.modifyFocus, Ctx.push, hf]
      rw [SubE.toTerm_dia _ _ (hθ.fits_ty hf hv).dw_wit
        ((hθ.ctxDia hf ⟨A, Ctx.push_wit_dia hv⟩).fits_ty hf' (Ctx.ty_dia hv))]
      simp only [Term.eta, Term.subst]
      rw [Term.subst_eta θ A]
      rfl

/-- ⭐**Substitution commutes with `≡`.** -/
theorem WFF.subst_eqH (θ : Subst σ) :
    ∀ (U : VarType) {Γ Δ : Ctx} {d d' : ℕ} (hf : Γ.focus = Δ.focus)
      (hθ : θ.Ok Γ.layers Δ.layers) (hs : Γ.layers.BndBelow d) (ht : Δ.layers.BndBelow d')
      (t s : Term σ Γ U),
      WFF.subst θ hf hθ hs ht (WFF.eqH U t s) =
        WFF.eqH U (Term.subst θ hf hθ t) (Term.subst θ hf hθ s)
  | .Var, _, _, _, _, _, _, _, _, _, _ => rfl
  | .VTypeOne, _, _, _, _, _, _, _, _, _, _ => rfl
  | .VTypeProd A B, _, _, _, _, hf, hθ, hs, ht, .pair t₁ t₂, .pair s₁ s₂ => by
      simp only [WFF.eqH, WFF.subst, Term.subst]
      rw [WFF.subst_eqH θ A, WFF.subst_eqH θ B]
  | .VTypeBox A, _, _, _, _, hf, hθ, hs, ht, .boxtm t, .boxtm s => by
      simp only [WFF.eqH, WFF.subst, Term.subst]
      rw [WFF.subst_eqH θ A]
  | .VTypeDia A, Γ, Δ, d, d', hf, hθ, hs, ht, .diatm y hp₀ t, .diatm y' hp₀' s => by
      have hy : ∃ X, Γ.push.wit y = some X := hp₀.imp fun _ h => h.1
      have hy' : ∃ X, Γ.push.wit y' = some X := hp₀'.imp fun _ h => h.1
      have hf' : Γ.push.focus = Δ.push.focus := by simp only [Ctx.push, hf]
      have hp := hθ.ctxPush hf
      have hz := Subst.wIdx_wit hf hθ hy
      have hz' := Subst.wIdx_wit hf hθ hy'
      have w : (θ.at y).isWit = true := hy.elim fun _ h => hθ.isWit_push hf h
      have w' : (θ.at y').isWit = true := hy'.elim fun _ h => hθ.isWit_push hf h
      have o := hθ.ctxDia hf hy
      have o' := hθ.ctxDia hf hy'
      have hfo : (Γ.push.openW y).focus = (Δ.push.openW (θ.at y).wIdx).focus := hf'
      have oo : θ.Ok ((Γ.push.openW y).openW y').layers
          ((Δ.push.openW (θ.at y).wIdx).openW (θ.at y').wIdx).layers :=
        hy'.elim fun _ h => o.ctxOpenW hfo ((Γ.push.le_openW _).witF h) w'
      change WFF.box (.imp (.or
          (WFF.subst θ hf' hp (hs.push _) (ht.push _) (.optx _ hy .top))
          (WFF.subst θ hf' hp (hs.push _) (ht.push _) (.optx _ hy' .top)))
        (WFF.subst θ hf' hp (hs.push _) (ht.push _) (.optx _ hy (.optx _ _ _)))) = _
      rw [WFF.subst_optx_wit θ hf' hp _ _ _ hy .top hz o (SubE.wit_shape w),
        WFF.subst_optx_wit θ hf' hp _ _ _ hy' .top hz' o' (SubE.wit_shape w'),
        WFF.subst_optx_wit θ hf' hp _ _ _ hy _ hz o (SubE.wit_shape w),
        WFF.subst_optx_wit θ hfo o _ _ _ _ _
          (hz'.imp fun _ h => (Δ.push.le_openW _).witF h) oo (SubE.wit_shape w'),
        WFF.subst_eqH θ A,
        ← Term.subst_mono_both θ ((Γ.push.openW _).le_openW _) ((Δ.push.openW _).le_openW _)
          hfo o hfo oo t,
        ← Term.subst_mono_both θ (Γ.push.le_openW_swap y y')
          (Δ.push.le_openW_swap (θ.at y).wIdx (θ.at y').wIdx) hf' o' hfo oo s]
      rfl

/-! ## Symmetry and transitivity -/

section

variable {Γ : Ctx} (hw : Γ.Wf) {T : VarType}

/-- The newest slot, η-expanded. -/
abbrev Term.etaSlot (Γ : Ctx) (T : VarType) : Term σ (Γ.bind 0 T) T :=
  Term.eta T (.root ⟨Γ.focus, .bnd 0⟩) (Ctx.ty_slot Γ 0 T)

/-- Instantiation sends the η-expanded slot to the term. -/
theorem Term.subst_inst_etaSlot (u : Term σ Γ T) (hf : (Γ.bind 0 T).focus = Γ.focus)
    (hθ : (Subst.inst Γ.focus 0 (.tm Γ.trunc T u.restrict)).Ok (Γ.bind 0 T).layers Γ.layers) :
    Term.subst (Subst.inst Γ.focus 0 (.tm Γ.trunc T u.restrict)) hf hθ (Term.etaSlot Γ T) = u := by
  have he : (Subst.inst Γ.focus 0 (.tm Γ.trunc T u.restrict) : Subst σ).at
      (.root ⟨Γ.focus, .bnd 0⟩) = .tm Γ.trunc T u.restrict := by
    simp only [Subst.at, Subst.inst, if_true]
  rw [Term.subst_eta, SubE.toTerm_congr he _ ⟨rfl, Γ.trunc_at⟩]
  exact Term.restrict_mono u

theorem WFF.inst_eqHL (t u : Term σ Γ T) :
    WFF.inst hw.2 hw.1 (WFF.eqH T (Term.etaSlot Γ T) (Term.mono (Ctx.le_bind hw.1 T) t)) u =
      WFF.eqH T u t := by
  rw [WFF.inst, WFF.subst_eqH, Term.subst_inst_etaSlot, Term.subst_inst_mono hw.1]

theorem WFF.inst_eqHR (t u : Term σ Γ T) :
    WFF.inst hw.2 hw.1 (WFF.eqH T (Term.mono (Ctx.le_bind hw.1 T) t) (Term.etaSlot Γ T)) u =
      WFF.eqH T t u := by
  rw [WFF.inst, WFF.subst_eqH, Term.subst_inst_etaSlot, Term.subst_inst_mono hw.1]

/-- ⭐**Symmetry of `≡`**: Leibniz at `x ≡ t`, from `t ≡ t`. -/
def Proof.eqH_symm {H : List (Hyp σ)} {t s : Term σ Γ T} (p : Proof σ Γ H (WFF.eqH T t s)) :
    Proof σ Γ H (WFF.eqH T s t) :=
  Proof.cast (WFF.inst_eqHL hw t s)
    (Proof.leibniz hw p (Proof.cast (WFF.inst_eqHL hw t t).symm (Proof.eqH_refl T t)))

/-- ⭐**Transitivity of `≡`**: Leibniz at `t ≡ x`, along `s ≡ r`. -/
def Proof.eqH_trans {H : List (Hyp σ)} {t s r : Term σ Γ T} (p : Proof σ Γ H (WFF.eqH T t s))
    (q : Proof σ Γ H (WFF.eqH T s r)) : Proof σ Γ H (WFF.eqH T t r) :=
  Proof.cast (WFF.inst_eqHR hw t r)
    (Proof.leibniz hw q (Proof.cast (WFF.inst_eqHR hw t s).symm p))

end

end V13
