import QML.QML_v12m_GFunc
import QML.QML_v12m_LeibnizSpine
import QML.QML_v12m_ProofSubst

/-!
# QML v12m — the function algebra as terms

A definable map applied to a term (`Canon.applyG`), its spines (`Spine.ofFn`, `Canon.varTerm`)
and their substitution (moved from `QML_v12m_CanonFunc`, so that the proof library does not import
the canonical model).
-/

namespace V12M

variable [ModalSys]

/-- The spine of the arguments `ts 0, ts 1, …`. -/
def Spine.ofFn {σ : Signature} {Δ : Ctx} : {n : ℕ} → (Fin n → Term σ Δ .Var .var) → Spine σ Δ n
  | 0, _ => .nil
  | _ + 1, ts => .cons (ts 0) (Spine.ofFn fun k => ts k.succ)

namespace Canon

variable {σ : Signature}

/-- A base-typed term with its (only possible) annotation. -/
def varTerm {Γ : Ctx} : (Σ b : Ann .Var, Term σ Γ .Var b) → Term σ Γ .Var .var
  | ⟨.var, t⟩ => t

/-- A definable map applied to a term. -/
def applyG :
    {A B : VarType} → GFunc σ A B → {Γ : Ctx} → {a : Ann A} → Term σ Γ A a →
    Σ b : Ann B, Term σ Γ B b
  | _, _, .id _, _, _, t => ⟨_, t⟩
  | _, _, .comp g f, _, _, t => applyG g (applyG f t).2
  | _, _, .fst, _, _, .pair s _ => ⟨_, s⟩
  | _, _, .snd, _, _, .pair _ u => ⟨_, u⟩
  | _, _, .pair f g, _, _, t => ⟨_, .pair (applyG f t).2 (applyG g t).2⟩
  | _, _, .unit _, _, _, _ => ⟨.one, .unit⟩
  | _, _, .func f args, _, _, t =>
      ⟨.var, .func ((Spine.ofFn fun k => varTerm (applyG (args k) t)).fill (.F ⟨f, rfl⟩))⟩
  | _, _, .boxMap f, _, _, .boxtm b => ⟨_, .boxtm (applyG f b).2⟩
  | _, _, .boxPair _ _, _, _, .pair (.boxtm b) (.boxtm c) => ⟨_, .boxtm (.pair b c)⟩
  | _, _, .boxUnit, _, _, .unit => ⟨_, .boxtm .unit⟩
  | _, _, .diaMap f, _, _, .diatm x hx c => ⟨_, .diatm x hx (applyG f c).2⟩
  | _, _, .strength _ _, Γ, _, .pair (.boxtm b) (.diatm x hx c) =>
      ⟨_, .diatm x hx (.pair (Term.mono (Ctx.le_boxIn_diaIn Γ x) b) c)⟩
  | _, _, .extract hT, Γ, _, .boxtm b => ⟨_, Term.collapse (Ctx.collapses_boxIn_self hT Γ) b⟩
  | _, _, .dup hF, Γ, _, .boxtm b =>
      ⟨_, .boxtm (.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF Γ) b))⟩
  | _, _, .dkeep hF, Γ, _, .diatm x hx c =>
      ⟨_, .boxtm (.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
        (Term.shift (Ctx.shifts_diaIn_keep hF Γ x) c))⟩

/-- A spine substituted. -/
def Spine.subst {σ : Signature} (ι : VarSymb → VarSymb) {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) : {n : ℕ} → Spine σ Γ n → Spine σ Δ n
  | _, .nil => .nil
  | _, .cons t S => .cons (Term.subst ι θ hθ hc t) (Spine.subst ι θ hθ hc S)

theorem Func.subst_fill {σ : Signature} (ι : VarSymb → VarSymb) {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) :
    ∀ {n : ℕ} (S : Spine σ Γ n) (f : Func σ Γ n),
      Func.subst ι θ hθ hc (S.fill f) =
        (Spine.subst ι θ hθ hc S).fill (Func.subst ι θ hθ hc f)
  | _, .nil, _ => rfl
  | _, .cons t S, f => Func.subst_fill ι θ hθ hc S (.eval f t)

theorem Spine.subst_ofFn {σ : Signature} (ι : VarSymb → VarSymb) {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) :
    ∀ {n : ℕ} (ts : Fin n → Term σ Γ .Var .var),
      Spine.subst ι θ hθ hc (Spine.ofFn ts) = Spine.ofFn (fun k => Term.subst ι θ hθ hc (ts k))
  | 0, _ => rfl
  | _ + 1, ts => congrArg (Spine.cons _) (Spine.subst_ofFn ι θ hθ hc (fun k => ts k.succ))

theorem varTerm_subst {σ : Signature} (ι : VarSymb → VarSymb) {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) :
    ∀ p : (Σ b : Ann .Var, Term σ Γ .Var b),
      varTerm (⟨p.1.mapIdx ι, Term.subst ι θ hθ hc p.2⟩ : Σ b : Ann .Var, Term σ Δ .Var b) =
        Term.subst ι θ hθ hc (varTerm p)
  | ⟨.var, _⟩ => rfl

/-- Substituting into the `◇_x` view of a term weakened from the `□` view is weakening its
    substitution into the `□` view. -/
theorem Term.subst_dia_mono {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {x : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hw : (θ.at x).idxAlong [] = ι x) {A : VarType}
    {a : Ann A} (b : Term σ Γ.boxIn A a) :
    Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
        (Term.mono (Ctx.le_boxIn_diaIn Γ x) b) =
      Term.mono (Ctx.le_boxIn_diaIn Δ (ι x))
        (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) b) := by
  rw [Term.subst_mono, Term.mono_subst]
  refine eq_of_heq (Sigma.mk.inj (Term.subst_congr _ _ _ _ _ _ ?_ b)).2
  intro v T hv
  rw [Subst.dia_eq_box_mono θ x (ι x) v T hv, ← Subst.at_mono]
  exact .refl _

/-- ⭐Applying a definable map commutes with substitution. -/
theorem applyG_subst :
    ∀ {A B : VarType} (g : GFunc σ A B) {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
      (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {a : Ann A} (t : Term σ Γ A a),
    applyG g (Term.subst ι θ hθ hc t) =
      ⟨(applyG g t).1.mapIdx ι, Term.subst ι θ hθ hc (applyG g t).2⟩
  | _, _, .id _, _, _, _, _, _, _, _, _ => rfl
  | _, _, .comp g f, _, _, _, θ, hθ, hc, _, t => by
      have hf := applyG_subst f θ hθ hc t
      simp only [applyG]
      rw [hf]
      exact applyG_subst g θ hθ hc _
  | _, _, .fst, _, _, _, _, _, _, _, .pair _ _ => rfl
  | _, _, .snd, _, _, _, _, _, _, _, .pair _ _ => rfl
  | _, _, .pair f g, _, _, _, θ, hθ, hc, _, t => by
      have hf := applyG_subst f θ hθ hc t
      have hg := applyG_subst g θ hθ hc t
      simp only [applyG, Term.subst]
      rw [hf, hg]
      rfl
  | _, _, .unit _, _, _, _, _, _, _, _, _ => rfl
  | _, _, .func f args, ι, _, _, θ, hθ, hc, _, t => by
      have hj : ∀ j, varTerm (applyG (args j) (Term.subst ι θ hθ hc t)) =
          Term.subst ι θ hθ hc (varTerm (applyG (args j) t)) := fun j => by
        rw [applyG_subst (args j) θ hθ hc t]
        exact varTerm_subst ι θ hθ hc _
      simp only [applyG, Term.subst]
      rw [Func.subst_fill, Spine.subst_ofFn]
      simp only [hj]
      rfl
  | _, _, .boxMap f, _, _, _, θ, hθ, hc, _, .boxtm b => by
      have hf := applyG_subst f θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) b
      simp only [applyG, Term.subst]
      rw [hf]
      rfl
  | _, _, .boxPair _ _, _, _, _, _, _, _, _, .pair (.boxtm _) (.boxtm _) => rfl
  | _, _, .boxUnit, _, _, _, _, _, _, _, .unit => rfl
  | _, _, .diaMap f, ι, _, _, θ, hθ, hc, _, .diatm x hx c => by
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hf := applyG_subst f (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) c
      simp only [applyG, Term.subst]
      rw [hf]
      rfl
  | _, _, .strength _ _, ι, _, _, θ, hθ, hc, _, .pair (.boxtm b) (.diatm x hx c) => by
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      simp only [applyG, Term.subst]
      rw [Term.subst_dia_mono θ hθ hc hx hw b]
      rfl
  | _, _, .extract hT, _, Γ, Δ, θ, hθ, hc, _, .boxtm b => by
      simp only [applyG, Term.subst]
      exact Term.collapse_subst (Ctx.collapses_boxIn_self hT Γ) (Ctx.collapses_boxIn_self hT Δ)
        θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) θ hθ hc (Subst.corr_box_self hT hθ) b
  | _, _, .dup hF, _, Γ, Δ, θ, hθ, hc, _, .boxtm b => by
      simp only [applyG, Term.subst]
      exact sig_boxtm (sig_boxtm (Term.shift_subst (Ctx.shifts_boxIn_boxIn hF Γ)
        (Ctx.shifts_boxIn_boxIn hF Δ) θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc)
        θ.box.box (Subst.ok_box (Subst.ok_box hθ))
        (Subst.coh_box (Subst.ok_box hθ) (Subst.coh_box hθ hc))
        (Subst.shiftCorr_box_box hF hθ) b))
  | _, _, .dkeep hF, ι, Γ, Δ, θ, hθ, hc, _, .diatm x hx c => by
      obtain ⟨X, hX⟩ := id hx
      have hw : (θ.at x).idxAlong [] = ι x := hc x _ hX [] (by up_free)
      have hwk : (θ.box.at (.step x .keep)).idxAlong [] = .step (ι x) .keep :=
        Subst.idx_box_keep_dia hF hθ hc hX
      have hk₂ : ι (.step x .keep) = .step (ι x) .keep := by
        have h := hc x _ hX [.keep] (by up_free)
        rw [SubE.idxAlong_keep_dia (Subst.okRef_at hθ hX), hw] at h
        exact h.symm
      obtain ⟨X₂, hy₂⟩ := SubE.ref_witness (Subst.okRef_at hθ hX) hw
      have hxk : ∃ X', Γ.boxIn.ref (.step x .keep) = some (.VTypeDia X') :=
        Ctx.exists_keep_dia hF hx
      change (⟨_, Term.boxtm (Term.diatm (.step (ι x) .keep) _
          (Term.shift (Ctx.shifts_diaIn_keep hF Δ (ι x))
            (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) c)))⟩ :
          Σ b, Term σ Δ (.VTypeBox (.VTypeDia _)) b) =
        ⟨_, Term.boxtm (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc)
          (Term.diatm (.step x .keep) hxk (Term.shift (Ctx.shifts_diaIn_keep hF Γ x) c)))⟩
      refine sig_boxtm (Eq.symm ((Term.subst_diatm_sig θ.box
        (Subst.ok_box hθ) (Subst.coh_box hθ hc) hxk _ hk₂ hwk
        (Subst.ok_dia (Subst.ok_box hθ) hxk hwk)
        (hk₂ ▸ Subst.coh_dia (Subst.ok_box hθ) (Subst.coh_box hθ hc) hxk)
        ⟨X₂, Ctx.ref_keep_of' hF hy₂ VarType.keepable_dia⟩).trans (sig_diatm ?_)))
      exact (Term.shift_subst (Ctx.shifts_diaIn_keep hF Γ x)
        (Ctx.shifts_diaIn_keep hF Δ (ι x)) (θ.dia x (ι x))
        (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) _ _ _
        (Subst.shiftCorr_dia_keep hF hθ hx hw) c).symm

end Canon

namespace GArrow

variable {σ : Signature} {hF : ModalSys.Four = true}

-- from `GCanonAlg`
/-! ## Keeping an η-expansion -/

/-- Keeping an η-expanded address is the η-expansion of its kept item, inside `□`. -/
theorem applyG_keep_eta {Γ : Ctx} : ∀ {T : VarType} (hk : T.keepable = true) (r : VarSymb)
    (h : Γ.ref r = some T),
    Canon.applyG (GFunc.keep (σ := σ) hF hk) (Term.eta r T h) =
      ⟨_, .boxtm (Term.eta (.step r .keep) T (Ctx.ref_keep_of' hF h hk))⟩
  | .VTypeBox B, _, r, h =>
      sig_boxtm (sig_boxtm ((Term.shift_eta (Ctx.shifts_boxIn_boxIn hF Γ) r.inner B
        (Ctx.ref_inner h)).trans (Term.eta_congr (VarSymb.inner_shift_zero r) B _ _)))
  | .VTypeDia B, _, r, h =>
      sig_boxtm (sig_diatm ((Term.shift_eta (Ctx.shifts_diaIn_keep hF Γ r) r.content B
        (Ctx.ref_diaIn_content h)).trans
          (Term.eta_congr (VarSymb.shift_content_zero r) B _ _)))
  | .Var, hk, _, _ => (Bool.false_ne_true hk).elim
  | .VTypeOne, hk, _, _ => (Bool.false_ne_true hk).elim
  | .VTypeProd _ _, hk, _, _ => (Bool.false_ne_true hk).elim

end GArrow

end V12M
