import QML.QML_v12m_CollapseSubst

/-!
# QML v12m — shifting commutes with substitution (weak 4)

The facts about moving syntax one view further in that substituting twice, renaming proofs and
the 4 rule need, mirroring `QML_v12m_CollapseSubst`:

* **Shifts commute** with shifts at other levels and with collapses (`Term.shift_shift`,
  `Term.shift_shift_same`, `Term.shift_collapse`), matching the address lemmas.
* **Shifting a substituted term is substituting into the shifted term** (`Term.shift_subst`,
  `WFF.shift_subst`), whenever the second substitution sends each shifted address to the shifted
  entry of the first, up to η (`Subst.ShiftCorr`).
* The `□□` view of a substitution corresponds, across the shift, to its `□` view
  (`Subst.shiftCorr_box_box`).
-/

namespace V12M

/-! ## Annotations -/

theorem Ann.shift_shift : ∀ {T : VarType} (a : Ann T) (k m : ℕ),
    (a.shift (k + 1 + m)).shift m = (a.shift m).shift (k + 2 + m)
  | _, .var, _, _ => rfl
  | _, .one, _, _ => rfl
  | _, .prod a b, k, m => by
      change Ann.prod _ _ = Ann.prod _ _
      rw [Ann.shift_shift a k m, Ann.shift_shift b k m]
  | _, .box a, k, m => by
      change Ann.box ((a.shift (k + 1 + m + 1)).shift (m + 1)) =
        Ann.box ((a.shift (m + 1)).shift (k + 2 + m + 1))
      rw [show k + 1 + m + 1 = k + 1 + (m + 1) by omega,
        show k + 2 + m + 1 = k + 2 + (m + 1) by omega, Ann.shift_shift a k (m + 1)]
  | _, .dia i a, k, m => by
      change Ann.dia ((i.shift (k + 1 + m)).shift m) ((a.shift (k + 1 + m + 1)).shift (m + 1)) =
        Ann.dia ((i.shift m).shift (k + 2 + m)) ((a.shift (m + 1)).shift (k + 2 + m + 1))
      rw [show k + 1 + m + 1 = k + 1 + (m + 1) by omega,
        show k + 2 + m + 1 = k + 2 + (m + 1) by omega, Ann.shift_shift a k (m + 1),
        VarSymb.shift_shift i k m]

/-- The index a path reaches in a shifted annotation. -/
theorem Ann.idxAt_shift [ModalSys] : ∀ {T : VarType} (a : Ann T) (k : ℕ) (p : List Step),
    (a.shift k).idxAt p = (a.idxAt p).shift (k + Step.levels p)
  | _, .var, _, [] => rfl
  | _, .var, _, _ :: _ => rfl
  | _, .one, _, [] => rfl
  | _, .one, _, _ :: _ => rfl
  | _, .prod _ _, _, [] => rfl
  | _, .prod a _, k, .fst :: p => by
      change (a.shift k).idxAt p = (a.idxAt p).shift (k + (0 + Step.levels p))
      rw [Ann.idxAt_shift a k p, Nat.zero_add]
  | _, .prod _ b, k, .snd :: p => by
      change (b.shift k).idxAt p = (b.idxAt p).shift (k + (0 + Step.levels p))
      rw [Ann.idxAt_shift b k p, Nat.zero_add]
  | _, .prod _ _, _, .box :: _ => rfl
  | _, .prod _ _, _, .dia :: _ => rfl
  | _, .prod _ _, _, .here :: _ => rfl
  | _, .prod _ _, _, .keep :: _ => rfl
  | _, .prod _ _, _, (.up _ _) :: _ => rfl
  | _, .box _, _, [] => rfl
  | _, .box a, k, .box :: p => by
      change (a.shift (k + 1)).idxAt p = _
      rw [Ann.idxAt_shift a (k + 1) p]
      change _ = (a.idxAt p).shift (k + (1 + Step.levels p))
      rw [Nat.add_assoc]
  | _, .box a, k, .here :: p => by
      change ((a.shift (k + 1)).idxAt p).collapse (Step.levels p) =
        ((a.idxAt p).collapse (Step.levels p)).shift (k + (0 + Step.levels p))
      rw [Ann.idxAt_shift a (k + 1) p, Nat.zero_add, VarSymb.shift_collapse]
  | _, .box a, k, .keep :: p => by
      change (Ann.box ((a.shift (k + 1)).shift 0)).idxAt p =
        ((Ann.box (a.shift 0)).idxAt p).shift (k + (1 + Step.levels p))
      rw [← Nat.add_assoc, ← Ann.idxAt_shift (Ann.box (a.shift 0)) (k + 1) p]
      change (Ann.box ((a.shift (k + 1 + 0)).shift 0)).idxAt p =
        (Ann.box ((a.shift 0).shift (k + 2 + 0))).idxAt p
      rw [Ann.shift_shift a k 0]
  | _, .box _, _, .fst :: _ => rfl
  | _, .box _, _, .snd :: _ => rfl
  | _, .box _, _, .dia :: _ => rfl
  | _, .box _, _, (.up _ _) :: _ => rfl
  | _, .dia _ _, _, [] => rfl
  | _, .dia _ a, k, .dia :: p => by
      change (a.shift (k + 1)).idxAt p = _
      rw [Ann.idxAt_shift a (k + 1) p]
      change _ = (a.idxAt p).shift (k + (1 + Step.levels p))
      rw [Nat.add_assoc]
  | _, .dia _ _, _, .fst :: _ => rfl
  | _, .dia _ _, _, .snd :: _ => rfl
  | _, .dia _ _, _, .box :: _ => rfl
  | _, .dia _ _, _, (.up _ _) :: _ => rfl
  | _, .dia _ _, _, .here :: _ => rfl
  | _, .dia i a, k, .keep :: p => by
      change (Ann.dia (.step (i.shift k) .keep) ((a.shift (k + 1)).shift 0)).idxAt p =
        ((Ann.dia (.step i .keep) (a.shift 0)).idxAt p).shift (k + (1 + Step.levels p))
      rw [← Nat.add_assoc, ← Ann.idxAt_shift (Ann.dia (.step i .keep) (a.shift 0)) (k + 1) p]
      change (Ann.dia (.step (i.shift k) .keep) ((a.shift (k + 1 + 0)).shift 0)).idxAt p =
        (Ann.dia ((VarSymb.step i .keep).shift (k + 1))
          ((a.shift 0).shift (k + 2 + 0))).idxAt p
      rw [Ann.shift_shift a k 0, VarSymb.shift_level_succ (s := .keep) rfl]
  | _, .prod _ _, _, .at :: _ => rfl
  | _, .box _, _, .at :: _ => rfl
  | _, .dia _ a, k, .at :: p => by
      change ((a.shift (k + 1)).idxAt p).collapse (Step.levels p) =
        ((a.idxAt p).collapse (Step.levels p)).shift (k + (0 + Step.levels p))
      rw [Ann.idxAt_shift a (k + 1) p, Nat.zero_add, VarSymb.shift_collapse]

variable [ModalSys]

/-! ## Shifts commute with shifts and collapses -/

mutual
  theorem Func.shift_shift {σ : Signature} {k m : ℕ} {Γ₁ Γ₂ Γ₃ Γ₄ : Ctx}
      (h₁₂ : Ctx.Shifts m Γ₁ Γ₂) (h₂₃ : Ctx.Shifts (k + 2 + m) Γ₂ Γ₃)
      (h₁₄ : Ctx.Shifts (k + 1 + m) Γ₁ Γ₄) (h₄₃ : Ctx.Shifts m Γ₄ Γ₃) :
      {n : ℕ} → (f : Func σ Γ₁ n) →
      Func.shift h₂₃ (Func.shift h₁₂ f) = Func.shift h₄₃ (Func.shift h₁₄ f)
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.shift h₂₃ (Func.shift h₁₂ g)) (Term.shift h₂₃ (Term.shift h₁₂ t)) =
          Func.eval (Func.shift h₄₃ (Func.shift h₁₄ g)) (Term.shift h₄₃ (Term.shift h₁₄ t))
        rw [Func.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ g,
          eq_of_heq (Sigma.mk.inj (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ t)).2]
    termination_by structural _ f => f

  /-- A shift outside another shift commutes with it. -/
  theorem Term.shift_shift {σ : Signature} {k m : ℕ} {Γ₁ Γ₂ Γ₃ Γ₄ : Ctx}
      (h₁₂ : Ctx.Shifts m Γ₁ Γ₂) (h₂₃ : Ctx.Shifts (k + 2 + m) Γ₂ Γ₃)
      (h₁₄ : Ctx.Shifts (k + 1 + m) Γ₁ Γ₄) (h₄₃ : Ctx.Shifts m Γ₄ Γ₃) :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ₁ T a) →
      (⟨_, Term.shift h₂₃ (Term.shift h₁₂ t)⟩ : Σ b, Term σ Γ₃ T b) =
        ⟨_, Term.shift h₄₃ (Term.shift h₁₄ t)⟩
    | _, _, .var v _ => sig_var (VarSymb.shift_shift v k m).symm _ _
    | _, _, .func f => by
        change (⟨_, Term.func (Func.shift h₂₃ (Func.shift h₁₂ f))⟩ : Σ b, Term σ Γ₃ .Var b) =
          ⟨_, Term.func (Func.shift h₄₃ (Func.shift h₁₄ f))⟩
        rw [Func.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ f]
    | _, _, .unit => rfl
    | _, _, .pair s t =>
        sig_pair (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ s) (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ t)
    | _, _, .boxtm t =>
        sig_boxtm (Term.shift_shift (m := m + 1) h₁₂.boxIn h₂₃.boxIn h₁₄.boxIn h₄₃.boxIn t)
    | _, _, .diatm x hx t => by
        have key : ∀ (y : VarSymb) (_hy : y = (x.shift m).shift (k + 2 + m))
            (P : ∃ X, Γ₃.ref y = some (.VTypeDia X))
            (h' : Ctx.Shifts (m + 1) (Γ₄.diaIn (x.shift (k + 1 + m))) (Γ₃.diaIn y)),
            (⟨_, Term.shift h₂₃ (Term.shift h₁₂ (Term.diatm x hx t))⟩ : Σ b, Term σ Γ₃ _ b) =
              ⟨_, Term.diatm y P (Term.shift h' (Term.shift (h₁₄.diaIn x) t))⟩ := by
          intro y hy P h'
          subst hy
          exact sig_diatm (Term.shift_shift (m := m + 1) (h₁₂.diaIn x) (h₂₃.diaIn _)
            (h₁₄.diaIn x) h' t)
        exact key _ (VarSymb.shift_shift x k m) _ _
    termination_by structural _ _ t => t
end

mutual
  theorem Func.shift_shift_same {σ : Signature} {m : ℕ} {Γ₁ Γ₂ Γ₃ : Ctx}
      (h₁₂ : Ctx.Shifts m Γ₁ Γ₂) (h₂₃ : Ctx.Shifts m Γ₂ Γ₃) (h₂₃' : Ctx.Shifts (m + 1) Γ₂ Γ₃) :
      {n : ℕ} → (f : Func σ Γ₁ n) →
      Func.shift h₂₃ (Func.shift h₁₂ f) = Func.shift h₂₃' (Func.shift h₁₂ f)
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.shift h₂₃ (Func.shift h₁₂ g)) (Term.shift h₂₃ (Term.shift h₁₂ t)) =
          Func.eval (Func.shift h₂₃' (Func.shift h₁₂ g)) (Term.shift h₂₃' (Term.shift h₁₂ t))
        rw [Func.shift_shift_same h₁₂ h₂₃ h₂₃' g,
          eq_of_heq (Sigma.mk.inj (Term.shift_shift_same h₁₂ h₂₃ h₂₃' t)).2]
    termination_by structural _ f => f

  /-- Shifting twice at one level: the two inserted `keep`s are adjacent either way. -/
  theorem Term.shift_shift_same {σ : Signature} {m : ℕ} {Γ₁ Γ₂ Γ₃ : Ctx}
      (h₁₂ : Ctx.Shifts m Γ₁ Γ₂) (h₂₃ : Ctx.Shifts m Γ₂ Γ₃) (h₂₃' : Ctx.Shifts (m + 1) Γ₂ Γ₃) :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ₁ T a) →
      (⟨_, Term.shift h₂₃ (Term.shift h₁₂ t)⟩ : Σ b, Term σ Γ₃ T b) =
        ⟨_, Term.shift h₂₃' (Term.shift h₁₂ t)⟩
    | _, _, .var v _ => sig_var (VarSymb.shift_shift_same v m) _ _
    | _, _, .func f => by
        change (⟨_, Term.func (Func.shift h₂₃ (Func.shift h₁₂ f))⟩ : Σ b, Term σ Γ₃ .Var b) =
          ⟨_, Term.func (Func.shift h₂₃' (Func.shift h₁₂ f))⟩
        rw [Func.shift_shift_same h₁₂ h₂₃ h₂₃' f]
    | _, _, .unit => rfl
    | _, _, .pair s t =>
        sig_pair (Term.shift_shift_same h₁₂ h₂₃ h₂₃' s) (Term.shift_shift_same h₁₂ h₂₃ h₂₃' t)
    | _, _, .boxtm t =>
        sig_boxtm (Term.shift_shift_same (m := m + 1) h₁₂.boxIn h₂₃.boxIn h₂₃'.boxIn t)
    | _, _, .diatm x hx t => by
        have key : ∀ (y : VarSymb) (_hy : y = (x.shift m).shift m)
            (P : ∃ X, Γ₃.ref y = some (.VTypeDia X))
            (h' : Ctx.Shifts (m + 1 + 1) (Γ₂.diaIn (x.shift m)) (Γ₃.diaIn y)),
            (⟨_, Term.shift h₂₃ (Term.shift h₁₂ (Term.diatm x hx t))⟩ : Σ b, Term σ Γ₃ _ b) =
              ⟨_, Term.diatm y P (Term.shift h' (Term.shift (h₁₂.diaIn x) t))⟩ := by
          intro y hy P h'
          subst hy
          exact sig_diatm (Term.shift_shift_same (m := m + 1) (h₁₂.diaIn x) (h₂₃.diaIn _) h' t)
        exact key _ (VarSymb.shift_shift_same x m).symm _ _
    termination_by structural _ _ t => t
end

mutual
  theorem Func.shift_collapse {σ : Signature} {k m : ℕ} {Γ₁ Γ₂ Γ₃ Γ₄ : Ctx}
      (h₁₂ : Ctx.Shifts (k + 1 + m) Γ₁ Γ₂) (h₂₃ : Ctx.Collapses m Γ₂ Γ₃)
      (h₁₄ : Ctx.Collapses m Γ₁ Γ₄) (h₄₃ : Ctx.Shifts (k + m) Γ₄ Γ₃) :
      {n : ℕ} → (f : Func σ Γ₁ n) →
      Func.collapse h₂₃ (Func.shift h₁₂ f) = Func.shift h₄₃ (Func.collapse h₁₄ f)
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.collapse h₂₃ (Func.shift h₁₂ g))
            (Term.collapse h₂₃ (Term.shift h₁₂ t)) =
          Func.eval (Func.shift h₄₃ (Func.collapse h₁₄ g)) (Term.shift h₄₃ (Term.collapse h₁₄ t))
        rw [Func.shift_collapse h₁₂ h₂₃ h₁₄ h₄₃ g,
          eq_of_heq (Sigma.mk.inj (Term.shift_collapse h₁₂ h₂₃ h₁₄ h₄₃ t)).2]
    termination_by structural _ f => f

  /-- A shift outside a collapse commutes with it. -/
  theorem Term.shift_collapse {σ : Signature} {k m : ℕ} {Γ₁ Γ₂ Γ₃ Γ₄ : Ctx}
      (h₁₂ : Ctx.Shifts (k + 1 + m) Γ₁ Γ₂) (h₂₃ : Ctx.Collapses m Γ₂ Γ₃)
      (h₁₄ : Ctx.Collapses m Γ₁ Γ₄) (h₄₃ : Ctx.Shifts (k + m) Γ₄ Γ₃) :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ₁ T a) →
      (⟨_, Term.collapse h₂₃ (Term.shift h₁₂ t)⟩ : Σ b, Term σ Γ₃ T b) =
        ⟨_, Term.shift h₄₃ (Term.collapse h₁₄ t)⟩
    | _, _, .var v _ => sig_var (VarSymb.shift_collapse v k m) _ _
    | _, _, .func f => by
        change (⟨_, Term.func (Func.collapse h₂₃ (Func.shift h₁₂ f))⟩ :
            Σ b, Term σ Γ₃ .Var b) = ⟨_, Term.func (Func.shift h₄₃ (Func.collapse h₁₄ f))⟩
        rw [Func.shift_collapse h₁₂ h₂₃ h₁₄ h₄₃ f]
    | _, _, .unit => rfl
    | _, _, .pair s t =>
        sig_pair (Term.shift_collapse h₁₂ h₂₃ h₁₄ h₄₃ s) (Term.shift_collapse h₁₂ h₂₃ h₁₄ h₄₃ t)
    | _, _, .boxtm t =>
        sig_boxtm (Term.shift_collapse (m := m + 1) h₁₂.boxIn h₂₃.boxIn h₁₄.boxIn h₄₃.boxIn t)
    | _, _, .diatm x hx t => by
        have key : ∀ (y : VarSymb) (_hy : y = (x.shift (k + 1 + m)).collapse m)
            (P : ∃ X, Γ₃.ref y = some (.VTypeDia X))
            (h' : Ctx.Shifts (k + m + 1) (Γ₄.diaIn (x.collapse m)) (Γ₃.diaIn y)),
            (⟨_, Term.collapse h₂₃ (Term.shift h₁₂ (Term.diatm x hx t))⟩ :
              Σ b, Term σ Γ₃ _ b) =
              ⟨_, Term.diatm y P (Term.shift h' (Term.collapse (h₁₄.diaIn x) t))⟩ := by
          intro y hy P h'
          subst hy
          exact sig_diatm (Term.shift_collapse (m := m + 1) (h₁₂.diaIn x) (h₂₃.diaIn _)
            (h₁₄.diaIn x) h' t)
        exact key _ (VarSymb.shift_collapse x k m).symm _ _
    termination_by structural _ _ t => t
end

/-! ## Shifting entries -/

namespace SubE

variable {σ : Signature}

/-- Move an entry one view further in. -/
def shift {k : ℕ} {Δ Δ' : Ctx} (D : Ctx.Shifts k Δ Δ') : SubE σ Δ → SubE σ Δ'
  | .hide => .hide
  | .ren w => .ren (w.shift k)
  | .tm s => .tm (Term.shift D s)

theorem shift_mono {k : ℕ} {Δ₁ Δ₂ Δ₁' Δ₂' : Ctx} (D₁ : Ctx.Shifts k Δ₁ Δ₁')
    (D₂ : Ctx.Shifts k Δ₂ Δ₂') (l : Δ₁.Le Δ₂) (l' : Δ₁'.Le Δ₂') :
    ∀ (e : SubE σ Δ₁), (e.mono l).shift D₂ = (e.shift D₁).mono l'
  | .hide => rfl
  | .ren _ => rfl
  | .tm s => congrArg SubE.tm (Term.shift_mono D₁ D₂ l l' s)

theorem unbox_keepE {Δ : Ctx} (hF : ModalSys.Four = true) : ∀ {e : SubE σ Δ} {A : VarType},
    e.OkRef (.VTypeBox A) → e.keepE.unbox = e.unbox.shift (Ctx.shifts_boxIn_boxIn hF Δ)
  | .ren w, _, _ => by
      change SubE.ren (VarSymb.step w .keep).inner = SubE.ren (w.inner.shift 0)
      rw [VarSymb.inner_shift_zero]
  | .hide, _, he => False.elim he
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s with
      | boxtm t =>
          rw [keepE_tm _ hF]
          rfl

theorem keepE_keepE {Δ : Ctx} (hF : ModalSys.Four = true) : ∀ {e : SubE σ Δ} {A : VarType},
    e.OkRef (.VTypeBox A) → e.keepE.keepE = e.keepE.shift (Ctx.shifts_boxIn_boxIn hF Δ)
  | .ren w, _, _ => by
      change SubE.ren (.step (.step w .keep) .keep) = SubE.ren ((VarSymb.step w .keep).shift 0)
      rw [VarSymb.shift_level_zero rfl]
  | .hide, _, he => False.elim he
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s with
      | boxtm t =>
          rw [keepE_tm _ hF, keepE_tm _ hF]
          exact tm_eq_of_sig (sig_boxtm (Term.shift_shift_same (m := 0)
            (Ctx.shifts_boxIn_boxIn hF Δ) (Ctx.shifts_boxIn_boxIn hF Δ.boxIn)
            (Ctx.shifts_boxIn_boxIn hF Δ).boxIn t))

/-- The body of a kept possible entry, at the kept witness, is the body shifted. -/
theorem keepE_diaBody {Δ : Ctx} (hF : ModalSys.Four = true)
    {z : VarSymb} :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) → e.idxAlong [] = z →
      (e.keepE).diaBody (.step z .keep) =
        (e.diaBody z).shift (Ctx.shifts_diaIn_keep hF Δ z)
  | .ren w, _, _, hw => by
      have hw' : w = z := hw
      subst hw'
      rfl
  | .hide, _, he, _ => False.elim he
  | .tm (T := U) s, X, he, hw => by
      have hU : U = .VTypeDia X := he
      subst hU
      cases s with
      | diatm y hy u =>
          have hy' : y = z := hw
          subst hy'
          rw [keepE_dia _ _ _ hF, diaBody_diatm, diaBody_diatm]
          rfl

/-- `keepE_keepE` at any keepable type. -/
theorem keepE_keepE' {Δ : Ctx} (hF : ModalSys.Four = true) : ∀ {e : SubE σ Δ} {T : VarType},
    T.keepable = true → e.OkRef T →
      e.keepE.keepE = e.keepE.shift (Ctx.shifts_boxIn_boxIn hF Δ)
  | .ren w, _, _, _ => by
      change SubE.ren (.step (.step w .keep) .keep) = SubE.ren ((VarSymb.step w .keep).shift 0)
      rw [VarSymb.shift_level_zero rfl]
  | .hide, _, _, he => False.elim he
  | .tm (T := U) s, T, hk, he => by
      have hU : U = T := he
      subst hU
      cases U with
      | VTypeBox A => exact keepE_keepE hF (e := .tm s) rfl
      | VTypeDia A =>
          cases s with
          | diatm y hy t =>
              rw [keepE_dia _ _ _ hF, keepE_dia _ _ _ hF]
              exact tm_eq_of_sig (sig_diatm (Term.shift_shift_same (m := 0)
                (Ctx.shifts_diaIn_keep hF Δ y)
                (Ctx.shifts_diaIn_keep hF Δ.boxIn (.step y .keep))
                ((Ctx.shifts_boxIn_boxIn hF Δ).diaIn (.step y .keep)) t))
      | _ => cases hk

variable {k : ℕ} {Δ Δ' : Ctx} (D : Ctx.Shifts k Δ Δ')

theorem okRef_shift : ∀ {e : SubE σ Δ} {T : VarType}, e.OkRef T → (e.shift D).OkRef T
  | .ren w, _, he => D w _ he
  | .tm _, _, he => he
  | .hide, _, he => he.elim

theorem idxAlong_shift : ∀ (e : SubE σ Δ) (p : List Step),
    (e.shift D).idxAlong p = (e.idxAlong p).shift (k + Step.levels p)
  | .ren w, p => (VarSymb.shift_ext w p k).symm
  | .tm (a := a) _, p => Ann.idxAt_shift a k p
  | .hide, _ => rfl

theorem toVar_shift : ∀ (e : SubE σ Δ) (he : e.OkRef .Var),
    Term.shift D (e.toVar he) = (e.shift D).toVar (okRef_shift D he)
  | .ren _, _ => rfl
  | .tm (.var _ _), _ => rfl
  | .tm (.func _), _ => rfl
  | .tm .unit, h => nomatch h
  | .tm (.pair _ _), h => nomatch h
  | .tm (.boxtm _), h => nomatch h
  | .tm (.diatm _ _ _), h => nomatch h
  | .hide, h => False.elim h

theorem unbox_shift : ∀ {e : SubE σ Δ} {A : VarType}, e.OkRef (.VTypeBox A) →
    e.unbox.shift D.boxIn = (e.shift D).unbox
  | .ren w, _, _ => by
      change SubE.ren (w.inner.shift (k + 1)) = SubE.ren (w.shift k).inner
      rw [VarSymb.inner_shift_succ]
  | .hide, _, he => False.elim he
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s
      rfl

theorem keepE_shift : ∀ {e : SubE σ Δ} {A : VarType}, e.OkRef (.VTypeBox A) →
    e.keepE.shift D.boxIn = (e.shift D).keepE
  | .ren w, _, _ => by
      change SubE.ren ((VarSymb.step w .keep).shift (k + 1)) = SubE.ren (.step (w.shift k) .keep)
      rw [VarSymb.shift_level_succ rfl]
  | .hide, _, he => False.elim he
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s with
      | boxtm t =>
          change (SubE.tm (Term.boxtm t)).keepE.shift D.boxIn =
            (SubE.tm (Term.boxtm (Term.shift D.boxIn t))).keepE
          by_cases hF : ModalSys.Four = true
          · rw [keepE_tm _ hF, keepE_tm _ hF]
            exact tm_eq_of_sig (sig_boxtm (Term.shift_shift (k := k) (m := 0)
              (Ctx.shifts_boxIn_boxIn hF Δ) D.boxIn.boxIn D.boxIn
              (Ctx.shifts_boxIn_boxIn hF Δ') t))
          · rw [show (SubE.tm (Term.boxtm t) : SubE σ Δ).keepE = .hide from dif_neg hF,
              show (SubE.tm (Term.boxtm (Term.shift D.boxIn t)) : SubE σ Δ').keepE = .hide
                from dif_neg hF]
            rfl

/-- `keepE_shift` at any keepable type. -/
theorem keepE_shift' : ∀ {e : SubE σ Δ} {T : VarType}, T.keepable = true → e.OkRef T →
    e.keepE.shift D.boxIn = (e.shift D).keepE
  | .ren w, _, _, _ => by
      change SubE.ren ((VarSymb.step w .keep).shift (k + 1)) = SubE.ren (.step (w.shift k) .keep)
      rw [VarSymb.shift_level_succ rfl]
  | .hide, _, _, he => False.elim he
  | .tm (T := U) s, T, hk, he => by
      have hU : U = T := he
      subst hU
      cases U with
      | VTypeBox A => exact keepE_shift D (e := .tm s) rfl
      | VTypeDia A =>
          cases s with
          | diatm y hy t =>
              change (SubE.tm (Term.diatm y hy t)).keepE.shift D.boxIn =
                (SubE.tm (Term.diatm (y.shift k) _ (Term.shift (D.diaIn y) t))).keepE
              by_cases hK : ModalSys.Four = true
              · have hF := hK
                rw [keepE_dia _ _ _ hF, keepE_dia _ _ _ hF]
                exact tm_eq_of_sig (sig_diatm (Term.shift_shift (k := k) (m := 0)
                  (Ctx.shifts_diaIn_keep hF Δ y) (D.boxIn.diaIn (.step y .keep)) (D.diaIn y)
                  (Ctx.shifts_diaIn_keep hF Δ' (y.shift k)) t))
              · rw [keepE_dia_off _ _ _ hK, keepE_dia_off _ _ _ hK]
                rfl
      | _ => cases hk

/-- The projections of a shifted entry. -/
theorem proj_shift : ∀ {e : SubE σ Δ} {U T : VarType} {s : Step}, e.OkRef U →
    s.isStruct = true → U.step s = some T → (e.proj s).shift D = (e.shift D).proj s
  | .ren w, _, _, s, _, hs, _ => by
      change SubE.ren ((VarSymb.step w s).shift k) = SubE.ren (.step (w.shift k) s)
      rw [VarSymb.shift_proj (Step.isProj_of_isStruct hs)]
  | .hide, _, _, _, he, _, _ => False.elim he
  | .tm (T := U') s₀, U, T, s, he, hs, hst => by
      have hU : U' = U := he
      subst hU
      cases s with
      | fst =>
          cases s₀ <;> cases hst
          rfl
      | snd =>
          cases s₀ <;> cases hst
          rfl
      | box => cases hs
      | dia => cases hs
      | keep => cases hs
      | up _ _ => cases hs
      | «at» => cases hs
      | here =>
          cases s₀ with
          | boxtm t =>
              obtain ⟨hT, hAT⟩ := VarType.step_here hst
              subst hAT
              change ((SubE.tm (Term.boxtm t)).proj .here).shift D =
                (SubE.tm (Term.boxtm (Term.shift D.boxIn t))).proj .here
              rw [proj_boxtm_here _ hT, proj_boxtm_here _ hT]
              exact tm_eq_of_sig (Term.shift_collapse (k := k) (m := 0) D.boxIn
                (Ctx.collapses_boxIn_self hT Δ') (Ctx.collapses_boxIn_self hT Δ) D t).symm
          | _ => cases hst

theorem diaBody_shift {ιx : VarSymb} : ∀ {e : SubE σ Δ} {X : VarType},
    e.OkRef (.VTypeDia X) → e.idxAlong [] = ιx →
    (e.diaBody ιx).shift (D.diaIn ιx) = (e.shift D).diaBody (ιx.shift k)
  | .ren w, _, _, hw => by
      have hw' : w = ιx := hw
      subst hw'
      change SubE.ren ((VarSymb.step w .dia).shift (k + 1)) = SubE.ren (.step (w.shift k) .dia)
      rw [VarSymb.shift_level_succ rfl]
  | .tm (.diatm y hy u), _, _, hw => by
      have hyx : y = ιx := hw
      subst hyx
      rw [diaBody_diatm]
      change SubE.tm (Term.shift (D.diaIn y) u) =
        (SubE.tm (Term.diatm (y.shift k) _ (Term.shift (D.diaIn y) u))).diaBody (y.shift k)
      rw [diaBody_diatm]
  | .tm (.var _ _), _, he, _ => nomatch he
  | .tm (.func _), _, he, _ => nomatch he
  | .tm .unit, _, he, _ => nomatch he
  | .tm (.pair _ _), _, he, _ => nomatch he
  | .tm (.boxtm _), _, he, _ => nomatch he
  | .hide, _, he, _ => False.elim he

theorem Sim.shift {T : VarType} {e e' : SubE σ Δ} (h : Sim T e e') :
    Sim T (e.shift D) (e'.shift D) := by
  cases h with
  | refl => exact .refl _
  | eta_ren w hw =>
      change Sim T (SubE.tm (Term.shift D (Term.eta w T hw))) (.ren (w.shift k))
      rw [tm_eq_of_sig (Term.shift_eta D w T hw)]
      exact .eta_ren _ _
  | ren_eta w hw =>
      change Sim T (.ren (w.shift k)) (SubE.tm (Term.shift D (Term.eta w T hw)))
      rw [tm_eq_of_sig (Term.shift_eta D w T hw)]
      exact .ren_eta _ _

/-- A witness entry's content, read one view in and shifted further in, is the shifted entry's
    (4 with `Opt`). -/
theorem toWit_optBody_shift (hO : ModalSys.Opt = true) {z : VarSymb} {Z : VarType}
    (hz : Δ.boxIn.wit z = some Z) :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) → e.idxAlong [] = z →
      (e.toWit.optBody z).shift (D.boxIn.optIn hz) = (e.shift D).toWit.optBody (z.shift k)
  | .ren w, _, _, hw => by
      have hw' : w = z := hw
      subst hw'
      change SubE.ren ((VarSymb.step w .dia).shift (k + 1)) = SubE.ren (.step (w.shift k) .dia)
      rw [VarSymb.shift_level_succ rfl]
  | .tm (.diatm x hx b), _, _, hw => by
      have hxz : x = z := hw
      subst hxz
      have hk := (Ctx.boxIn_wit.mp hz).2.1
      obtain ⟨Y, hY⟩ := id hx
      have hY' : Δ'.ref (x.shift k) = some (.VTypeDia Y) := D x _ hY
      rw [show (SubE.tm (Term.diatm x hx b) : SubE σ Δ).toWit =
          WitE.tm x (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY) b) from dif_pos ⟨hO, hk⟩,
        show (WitE.tm x (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY) b) :
            WitE σ Δ.boxIn).optBody x =
          SubE.tm (Term.mono (Ctx.Le.refl _) (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY) b))
          from dif_pos rfl]
      change SubE.tm (Term.shift _ _) =
        (SubE.tm (Term.diatm (x.shift k) ⟨Y, hY'⟩ (Term.shift (D.diaIn x) b))).toWit.optBody
          (x.shift k)
      rw [show (SubE.tm (Term.diatm (x.shift k) ⟨Y, hY'⟩ (Term.shift (D.diaIn x) b)) :
            SubE σ Δ').toWit = WitE.tm (x.shift k)
            (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY') (Term.shift (D.diaIn x) b))
          from dif_pos ⟨hO, hk⟩,
        show (WitE.tm (x.shift k)
            (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY') (Term.shift (D.diaIn x) b)) :
            WitE σ Δ'.boxIn).optBody (x.shift k) =
          SubE.tm (Term.mono (Ctx.Le.refl _)
            (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY') (Term.shift (D.diaIn x) b)))
          from dif_pos rfl,
        Term.mono_refl, Term.mono_refl]
      exact congrArg SubE.tm (Term.shift_mono (D.diaIn x) _ _ _ b)
  | .tm (.var _ _), _, he, _ => nomatch he
  | .tm (.func _), _, he, _ => nomatch he
  | .tm .unit, _, he, _ => nomatch he
  | .tm (.pair _ _), _, he, _ => nomatch he
  | .tm (.boxtm _), _, he, _ => nomatch he
  | .hide, _, he, _ => False.elim he

omit D in
/-- ⭐**At the shifted level a witness entry's content is the kept entry's** (4 with `Opt`): the
    parent's `z` one view in, shifted, is `z.keep` two views in. -/
theorem toWit_optBody_keep {Δ : Ctx} (hF : ModalSys.Four = true) (hO : ModalSys.Opt = true)
    {z : VarSymb} {Z : VarType} (hz : Δ.boxIn.wit z = some Z) :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) → e.idxAlong [] = z →
      (e.toWit.optBody z).shift ((Ctx.shifts_boxIn_boxIn hF Δ).optIn hz) =
        e.keepE.toWit.optBody (.step z .keep)
  | .ren w, _, _, hw => by
      have hw' : w = z := hw
      subst hw'
      change SubE.ren ((VarSymb.step w .dia).shift 0) = SubE.ren (.step (.step w .keep) .dia)
      rw [VarSymb.shift_level_zero rfl]
  | .tm (.diatm x hx b), _, _, hw => by
      have hxz : x = z := hw
      subst hxz
      have hk := (Ctx.boxIn_wit.mp hz).2.1
      obtain ⟨Y, hY⟩ := id hx
      have hYk : Δ.boxIn.ref (.step x .keep) = some (.VTypeDia Y) :=
        Ctx.ref_keep_of' hF hY VarType.keepable_dia
      rw [keepE_dia x hx b hF,
        show (SubE.tm (Term.diatm x hx b) : SubE σ Δ).toWit =
          WitE.tm x (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY) b) from dif_pos ⟨hO, hk⟩,
        show (WitE.tm x (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY) b) :
            WitE σ Δ.boxIn).optBody x =
          SubE.tm (Term.mono (Ctx.Le.refl _) (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY) b))
          from dif_pos rfl,
        show (SubE.tm (Term.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
            (Term.shift (Ctx.shifts_diaIn_keep hF Δ x) b)) : SubE σ Δ.boxIn).toWit =
          WitE.tm (.step x .keep) (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hYk)
            (Term.shift (Ctx.shifts_diaIn_keep hF Δ x) b)) from dif_pos ⟨hO, hk⟩,
        show (WitE.tm (.step x .keep) (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hYk)
            (Term.shift (Ctx.shifts_diaIn_keep hF Δ x) b)) : WitE σ Δ.boxIn.boxIn).optBody
            (.step x .keep) =
          SubE.tm (Term.mono (Ctx.Le.refl _) (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hYk)
            (Term.shift (Ctx.shifts_diaIn_keep hF Δ x) b))) from dif_pos rfl,
        Term.mono_refl, Term.mono_refl]
      exact congrArg SubE.tm (Term.shift_mono (Ctx.shifts_diaIn_keep hF Δ x) _ _ _ b)
  | .tm (.var _ _), _, he, _ => nomatch he
  | .tm (.func _), _, he, _ => nomatch he
  | .tm .unit, _, he, _ => nomatch he
  | .tm (.pair _ _), _, he, _ => nomatch he
  | .tm (.boxtm _), _, he, _ => nomatch he
  | .hide, _, he, _ => False.elim he

/-- A possible object's identity content, shifted further in, is the shifted entry's (T and 4
    with `Opt`, docs §12.53; as `atBody_collapse`). -/
theorem atBody_shift {z : VarSymb} {Z : VarType} (hz : Δ.witT z = some Z) :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) → e.idxAlong [] = z →
      (e.atBody z).shift (D.optInT hz) = (e.shift D).atBody (z.shift k)
  | .ren w, _, _, hw => by
      have hw' : w = z := hw
      subst hw'
      change SubE.ren ((VarSymb.step w .at).shift k) = SubE.ren (.step (w.shift k) .at)
      rw [VarSymb.shift_proj rfl]
  | .tm (.diatm x hx b), _, _, hw => by
      have hxz : x = z := hw
      subst hxz
      obtain ⟨hT, hO, -⟩ := Ctx.witT_spec hz
      obtain ⟨Y, hY⟩ := id hx
      have hY' : Δ'.ref (x.shift k) = some (.VTypeDia Y) := D x _ hY
      rw [show (SubE.tm (Term.diatm x hx b) : SubE σ Δ).atBody x =
          SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx) b)
          from dif_pos ⟨hT, hO, rfl⟩]
      change SubE.tm (Term.shift _ _) =
        (SubE.tm (Term.diatm (x.shift k) ⟨Y, hY'⟩ (Term.shift (D.diaIn x) b))).atBody
          (x.shift k)
      rw [show (SubE.tm (Term.diatm (x.shift k) ⟨Y, hY'⟩ (Term.shift (D.diaIn x) b)) :
            SubE σ Δ').atBody (x.shift k) =
          SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ ⟨Y, hY'⟩)
            (Term.shift (D.diaIn x) b)) from dif_pos ⟨hT, hO, rfl⟩]
      exact SubE.tm_eq_of_sig (Term.shift_collapse (k := k) (m := 0) (D.diaIn x) _ _
        (D.optInT hz) b).symm
  | .tm (.var _ _), _, he, _ => nomatch he
  | .tm (.func _), _, he, _ => nomatch he
  | .tm .unit, _, he, _ => nomatch he
  | .tm (.pair _ _), _, he, _ => nomatch he
  | .tm (.boxtm _), _, he, _ => nomatch he
  | .hide, _, he, _ => False.elim he

/-- ⭐**The kept identity content commutes with shifting** (docs §12.53). -/
theorem keptAt_shift (hk : ModalSys.keepOpt = true) {ιx : VarSymb} {e : SubE σ Δ}
    {X : VarType} (he : e.OkRef (.VTypeDia X)) (hw : e.idxAlong [] = ιx) :
    (e.keptAt hk ιx).shift (D.diaIn ιx) = (e.shift D).keptAt hk (ιx.shift k) := by
  obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk'
  obtain ⟨Y, hY⟩ := SubE.ref_witness he hw
  have hz : Δ.boxIn.witT (.step ιx .keep) = some Y :=
    Ctx.witT_of hT hO (Ctx.ref_keep_of' hF hY VarType.keepable_dia)
  have hek := SubE.okRef_keepE' hF VarType.keepable_dia he
  have hwk : e.keepE.idxAlong [] = .step ιx .keep := by
    rw [SubE.idxAlong_keepE' hF [] VarType.keepable_dia he, SubE.idxAlong_keep_dia he, hw]
  unfold SubE.keptAt
  rw [shift_mono (D.boxIn.optInT hz) (D.diaIn ιx) _ (Ctx.le_optInT_diaIn hk Δ' _),
    atBody_shift D.boxIn hz hek hwk, keepE_shift' D VarType.keepable_dia he]
  have e : (VarSymb.step ιx .keep).shift (k + 1) = .step (ιx.shift k) .keep :=
    VarSymb.shift_level_succ rfl
  generalize_proofs L₁ L₂
  revert L₁ L₂
  rw [e]
  intro _ _
  rfl

omit D in
/-- ⭐**Keeping a content gives the kept object's content** (T and 4 with `Opt`): at the shifted
    level the kept identity content of `e` is that of `e.keepE` (docs §12.53). -/
theorem keptAt_keep {Δ : Ctx} (hk : ModalSys.keepOpt = true) {ιx : VarSymb} {e : SubE σ Δ}
    {X : VarType} (he : e.OkRef (.VTypeDia X)) (hw : e.idxAlong [] = ιx) :
    (e.keptAt hk ιx).shift (Ctx.shifts_diaIn_keep
      (ModalSys.keepOnly_flags (ModalSys.keepOpt_flags hk).1).2 Δ ιx) =
      e.keepE.keptAt hk (.step ιx .keep) := by
  obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk'
  obtain ⟨Y, hY⟩ := SubE.ref_witness he hw
  have hz : Δ.boxIn.witT (.step ιx .keep) = some Y :=
    Ctx.witT_of hT hO (Ctx.ref_keep_of' hF hY VarType.keepable_dia)
  have hek := SubE.okRef_keepE' hF VarType.keepable_dia he
  have hwk : e.keepE.idxAlong [] = .step ιx .keep := by
    rw [SubE.idxAlong_keepE' hF [] VarType.keepable_dia he, SubE.idxAlong_keep_dia he, hw]
  unfold SubE.keptAt
  rw [shift_mono ((Ctx.shifts_boxIn_boxIn hF Δ).optInT hz) _ _
      (Ctx.le_optInT_diaIn hk Δ.boxIn _),
    atBody_shift (Ctx.shifts_boxIn_boxIn hF Δ) hz hek hwk,
    ← keepE_keepE' hF VarType.keepable_dia he]
  have e : (VarSymb.step ιx .keep).shift 0 = .step (.step ιx .keep) .keep :=
    VarSymb.shift_level_zero rfl
  generalize_proofs L₁ L₂
  revert L₁ L₂
  rw [e]
  intro _ _
  rfl

end SubE

/-! ## Substitutions corresponding across a shift -/

namespace Subst

variable {σ : Signature}

/-- `θ'` substitutes each shifted address as `θ` substitutes the address, shifted. -/
def ShiftCorr {k : ℕ} (Γ : Ctx) {Δ Δ' : Ctx} (D : Ctx.Shifts k Δ Δ') (θ : Subst σ Δ)
    (θ' : Subst σ Δ') : Prop :=
  ∀ v T, Γ.ref v = some T → SubE.Sim T (θ'.at (v.shift k)) ((θ.at v).shift D)

/-- Under 4, the `□□` view of a substitution corresponds to its `□` view. -/
theorem shiftCorr_box_box_of {Γ Δ : Ctx} (hF : ModalSys.Four = true) {θ : Subst σ Δ}
    (hθ : Ok Γ θ)
    (hvis : ∀ (v : VarSymb) (T : VarType), v.lastProj = false → Γ.boxIn v = some T →
      SubE.Sim T (θ.box.box.at (v.shift 0)) ((θ.box v).shift (Ctx.shifts_boxIn_boxIn hF Δ))) :
    ShiftCorr Γ.boxIn (Ctx.shifts_boxIn_boxIn hF Δ) θ.box θ.box.box := by
  intro v
  induction v with
  | root r => intro T hv; exact hvis _ _ rfl hv
  | step v s ih =>
      intro T hv
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ _ hs] at hv
        cases hU : Γ.boxIn.ref v with
        | none => rw [hU] at hv; cases hv
        | some U =>
            rw [hU] at hv
            rw [VarSymb.shift_proj (Step.isProj_of_isStruct hs)]
            change SubE.Sim T (if s.isStruct then (θ.box.box.at (v.shift 0)).proj s else _)
              ((if s.isStruct then (θ.box.at v).proj s else _).shift _)
            rw [if_pos hs, if_pos hs,
              SubE.proj_shift (Ctx.shifts_boxIn_boxIn hF Δ) (okRef_at (ok_box hθ) hU) hs hv]
            exact (ih U hU).proj_step hs hv
      · have hlp : (VarSymb.step v s).lastProj = false := Bool.eq_false_iff.mpr hs
        rw [at_nonproj θ.box hlp]
        exact hvis _ _ hlp (by rwa [Ctx.ref_step_nonproj _ _ hs] at hv)

theorem shiftCorr_box_box {Γ Δ : Ctx} (hF : ModalSys.Four = true) {θ : Subst σ Δ}
    (hθ : Ok Γ θ) : ShiftCorr Γ.boxIn (Ctx.shifts_boxIn_boxIn hF Δ) θ.box θ.box.box := by
  refine shiftCorr_box_box_of hF hθ ?_
  intro v T _ hv
  match v with
  | .step u .box =>
      have hu := Ctx.boxIn_step_box hv
      change SubE.Sim T ((θ.at u).keepE.unbox) ((θ.at u).unbox.shift _)
      rw [SubE.unbox_keepE hF (okRef_at hθ hu)]
      exact .refl _
  | .step u .keep =>
      obtain ⟨_, hu, hk⟩ := Ctx.boxIn_keep hv
      change SubE.Sim T ((θ.at u).keepE.keepE) ((θ.at u).keepE.shift _)
      rw [SubE.keepE_keepE' hF hk (okRef_at hθ hu)]
      exact .refl _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

/-- ⭐**The witnesses of a correspondence across a shift** (4 with `Opt`): the shifted witness's
    content is the witness's content shifted (`VarSymb.shiftW`). -/
def ShiftCorrW {k : ℕ} (Γ : Ctx) {Δ Δ' : Ctx} (D : Ctx.Shifts k Δ Δ') (θ : Subst σ Δ)
    (θ' : Subst σ Δ') : Prop :=
  ∀ y X, Γ.wit y = some X → ∀ z : VarSymb, (θ.wit y).idxAlong [] = z →
    (θ.wit y).isWit = true ∧ (θ'.wit (y.shiftW k)).isWit = true ∧
    (θ'.wit (y.shiftW k)).idxAlong [] = z.shiftW k ∧
    ∃ (Z : VarType) (hz : Δ.wit z = some Z),
      SubE.Sim X ((θ'.wit (y.shiftW k)).optBody (z.shiftW k))
        (((θ.wit y).optBody z).shift (D.optIn hz))

/-- A correspondence's witnesses pass to weakened substitutions with the same witnesses. -/
theorem ShiftCorrW.transfer {k : ℕ} {Γ Γ₁ Δ₀ Δ₀' Δ₁ Δ₁' : Ctx} {D₀ : Ctx.Shifts k Δ₀ Δ₀'}
    {D₁ : Ctx.Shifts k Δ₁ Δ₁'} {θ₀ : Subst σ Δ₀} {θ₀' : Subst σ Δ₀'} {θ₁ : Subst σ Δ₁}
    {θ₁' : Subst σ Δ₁'} (l : Δ₀.Le Δ₁) (l' : Δ₀'.Le Δ₁') (hcw : ShiftCorrW Γ D₀ θ₀ θ₀')
    (hΓ : ∀ y, Γ₁.wit y = Γ.wit y) (hw : ∀ y, θ₁.wit y = (θ₀.wit y).mono l)
    (hw' : ∀ y X, Γ.wit y = some X →
      θ₁'.wit (y.shiftW k) = (θ₀'.wit (y.shiftW k)).mono l') :
    ShiftCorrW Γ₁ D₁ θ₁ θ₁' := by
  intro y X hy z hzi
  rw [hΓ] at hy
  rw [hw y, WitE.idxAlong_mono] at hzi
  obtain ⟨hwt, hwt', hi, Z, hz, hsim⟩ := hcw y X hy z hzi
  refine ⟨by rw [hw y, WitE.isWit_mono]; exact hwt, by rw [hw' y X hy, WitE.isWit_mono]; exact hwt',
    by rw [hw' y X hy, WitE.idxAlong_mono]; exact hi, Z, l.wit _ _ hz, ?_⟩
  rw [hw' y X hy, hw y, ← WitE.optBody_mono, ← WitE.optBody_mono,
    SubE.shift_mono (D₀.optIn hz) (D₁.optIn (l.wit _ _ hz)) (l.optIn _) (l'.optIn _)]
  exact hsim.mono _

/-- Under 4, the `□□` view's witnesses correspond to the `□` view's: the parent's `y` is kept. -/
theorem shiftCorrW_box_box {Γ Δ : Ctx} (hF : ModalSys.Four = true) {θ : Subst σ Δ}
    (hθ : Ok Γ θ) : ShiftCorrW Γ.boxIn (Ctx.shifts_boxIn_boxIn hF Δ) θ.box θ.box.box := by
  intro y X hy z hzi
  obtain ⟨hO, hk, hr⟩ := Ctx.boxIn_wit.mp hy
  have he := okRef_at hθ hr
  have hzi' : (θ.at y).idxAlong [] = z := (SubE.idxAlong_toWit hO hk [] he).symm.trans hzi
  have hek := SubE.okRef_keepE' hF VarType.keepable_dia he
  have hi : (θ.at y).keepE.toWit.idxAlong [] = .step z .keep := by
    rw [SubE.idxAlong_toWit hO hk [] hek, SubE.idxAlong_keepE' hF [] VarType.keepable_dia he,
      SubE.idxAlong_keep_dia he, hzi']
  refine ⟨SubE.isWit_toWit hO hk he, SubE.isWit_toWit hO hk hek, hi, ?_⟩
  obtain ⟨Z, hZ⟩ := WitE.wit_of (SubE.okW_toWit hO hk he) (SubE.isWit_toWit hO hk he) hzi
  refine ⟨Z, hZ, ?_⟩
  change SubE.Sim X ((θ.at y).keepE.toWit.optBody (.step z .keep))
    (((θ.at y).toWit.optBody z).shift ((Ctx.shifts_boxIn_boxIn hF Δ).optIn hZ))
  rw [SubE.toWit_optBody_keep hF hO hZ he hzi']
  exact .refl _

/-- Under 4, the `◇_{x.keep}` view's witnesses correspond to the `◇_x` view's. -/
theorem shiftCorrW_dia_keep {Γ₀ Δ₀ : Ctx} (hF : ModalSys.Four = true) {θ₀ : Subst σ Δ₀}
    (hθ : Ok Γ₀ θ₀) (x ιx : VarSymb) :
    ShiftCorrW (Γ₀.diaIn x) (Ctx.shifts_diaIn_keep hF Δ₀ ιx) (θ₀.dia x ιx)
      (θ₀.box.dia (.step x .keep) (.step ιx .keep)) :=
  ShiftCorrW.transfer (Ctx.le_boxIn_diaIn Δ₀ ιx) (Ctx.le_boxIn_diaIn Δ₀.boxIn (.step ιx .keep))
    (shiftCorrW_box_box hF hθ) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

variable {k : ℕ} {Γ Δ Δ' : Ctx} {D : Ctx.Shifts k Δ Δ'} {θ : Subst σ Δ} {θ' : Subst σ Δ'}

theorem shiftCorr_of (hθ : Ok Γ θ)
    (hvis : ∀ v T, v.lastProj = false → Γ v = some T →
      SubE.Sim T (θ'.at (v.shift k)) ((θ v).shift D)) :
    ShiftCorr Γ D θ θ' := by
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
            change SubE.Sim T (if s.isStruct then (θ'.at (v.shift k)).proj s else θ' _)
              ((if s.isStruct then (θ.at v).proj s else θ _).shift D)
            rw [if_pos hs, if_pos hs, SubE.proj_shift D (okRef_at hθ hU) hs hv]
            exact (ih U hU).proj_step hs hv
      · have hlp : (VarSymb.step v s).lastProj = false := Bool.eq_false_iff.mpr hs
        rw [at_nonproj θ hlp]
        exact hvis _ _ hlp (by rwa [Ctx.ref_step_nonproj _ _ hs] at hv)

theorem shiftCorr_box (hθ : Ok Γ θ) (hcr : ShiftCorr Γ D θ θ') :
    ShiftCorr Γ.boxIn D.boxIn θ.box θ'.box := by
  refine shiftCorr_of (ok_box hθ) ?_
  intro v T _ hv
  match v with
  | .step u .box =>
      have hu := Ctx.boxIn_step_box hv
      change SubE.Sim T (θ'.at (u.shift k)).unbox ((θ.at u).unbox.shift D.boxIn)
      rw [SubE.unbox_shift D (okRef_at hθ hu)]
      exact (hcr u _ hu).unbox
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep hv
      change SubE.Sim T (θ'.at (u.shift k)).keepE ((θ.at u).keepE.shift D.boxIn)
      rw [SubE.keepE_shift' D hk (okRef_at hθ hu)]
      exact (hcr u _ hu).keepE' hF hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem shiftCorr_dia (hθ : Ok Γ θ) (hcr : ShiftCorr Γ D θ θ') {x ιx : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hw : (θ.at x).idxAlong [] = ιx)
    (hw' : (θ'.at (x.shift k)).idxAlong [] = ιx.shift k) :
    ShiftCorr (Γ.diaIn x) (D.diaIn ιx) (θ.dia x ιx) (θ'.dia (x.shift k) (ιx.shift k)) := by
  refine shiftCorr_of (ok_dia hθ hx hw) ?_
  obtain ⟨X, hX⟩ := hx
  intro v T _ hv
  match v with
  | .step u .dia =>
      obtain ⟨hk, rfl, hX'⟩ := Ctx.diaIn_dia hv
      rw [hX] at hX'
      cases hX'
      change SubE.Sim X
        (if u.shift k = u.shift k then (θ'.at (u.shift k)).diaBody (ιx.shift k) else SubE.hide)
        ((if u = u then (θ.at u).diaBody ιx else SubE.hide).shift (D.diaIn ιx))
      rw [if_pos rfl, if_pos rfl, SubE.diaBody_shift D (okRef_at hθ hX) hw]
      exact (hcr u _ hX).diaBody hk hw'
  | .step u .at =>
      obtain ⟨hk, rfl, hX'⟩ := Ctx.diaIn_at hv
      rw [hX] at hX'
      cases hX'
      change SubE.Sim X
        (if h : ModalSys.keepOpt = true ∧ VarSymb.step (x.shift k) .keep =
            .step (x.shift k) .keep then
          (θ'.at (x.shift k)).keptAt h.1 (ιx.shift k) else SubE.hide)
        ((if h : ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
          (θ.at x).keptAt h.1 ιx else SubE.hide).shift (D.diaIn ιx))
      rw [dif_pos ⟨hk, rfl⟩, dif_pos ⟨hk, rfl⟩, SubE.keptAt_shift D hk (okRef_at hθ hX) hw]
      exact (hcr x _ hX).keptAt hk hw'
  | .step u .box =>
      have hu := Ctx.boxIn_step_box (Γ := Γ) hv
      change SubE.Sim T ((θ'.at (u.shift k)).unbox.mono (Ctx.le_boxIn_diaIn Δ' (ιx.shift k)))
        ((((θ.at u).unbox).mono (Ctx.le_boxIn_diaIn Δ ιx)).shift (D.diaIn ιx))
      rw [SubE.shift_mono D.boxIn (D.diaIn ιx) (Ctx.le_boxIn_diaIn Δ ιx)
          (Ctx.le_boxIn_diaIn Δ' (ιx.shift k)), SubE.unbox_shift D (okRef_at hθ hu)]
      exact ((hcr u _ hu).unbox).mono _
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep (Γ := Γ) hv
      change SubE.Sim T
        ((θ'.at (u.shift k)).keepE.mono (Ctx.le_boxIn_diaIn Δ' (ιx.shift k)))
        ((((θ.at u).keepE).mono (Ctx.le_boxIn_diaIn Δ ιx)).shift (D.diaIn ιx))
      rw [SubE.shift_mono D.boxIn (D.diaIn ιx) (Ctx.le_boxIn_diaIn Δ ιx)
          (Ctx.le_boxIn_diaIn Δ' (ιx.shift k)), SubE.keepE_shift' D hk (okRef_at hθ hu)]
      exact ((hcr u _ hu).keepE' hF hk).mono _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

theorem shiftCorr_under (hθ : Ok Γ θ) (hcr : ShiftCorr Γ D θ θ') {d d' : ℕ}
    (hΓ : Γ.SlotsFrom d) (T : VarType) (h : Δ (.root (.bnd d')) = none)
    (h' : Δ' (.root (.bnd d')) = none) (hr : Δ.RootFresh (.bnd d')) :
    ShiftCorr (Γ.insert (.bnd d) T) (D.insert hr T) (θ.under d d' T h) (θ'.under d d' T h') := by
  refine shiftCorr_of (ok_under hθ T h) ?_
  intro v U hlp hv
  by_cases hvr : v = .root (.bnd d)
  · subst hvr
    change SubE.Sim U ((θ'.under d d' T h') (.root (.bnd d)))
      ((θ.under d d' T h (.root (.bnd d))).shift (D.insert hr T))
    rw [show θ'.under d d' T h' (.root (.bnd d)) = .ren (.root (.bnd d')) from if_pos rfl,
      show θ.under d d' T h (.root (.bnd d)) = .ren (.root (.bnd d')) from if_pos rfl]
    exact .refl _
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    have hrt : v.rt ≠ .bnd d := fun he => by
      rw [hΓ v d he le_rfl] at hv'
      cases hv'
    rw [at_under_ne θ' T h' (by rwa [VarSymb.shift_rt]),
      show θ.under d d' T h v = (θ v).mono (Ctx.le_insert h T) from if_neg hvr,
      SubE.shift_mono D (D.insert hr T) (Ctx.le_insert h T) (Ctx.le_insert h' T)]
    have h₁ := hcr v U ((Ctx.ref_nonproj Γ hlp).trans hv')
    rw [at_nonproj θ hlp] at h₁
    exact h₁.mono _

/-- The `□` view's witnesses correspond: they are the possible objects' entries. -/
theorem ShiftCorrW.box (hθ : Ok Γ θ) (hcr : ShiftCorr Γ D θ θ') :
    ShiftCorrW Γ.boxIn D.boxIn θ.box θ'.box := by
  intro y X hy z hzi
  obtain ⟨hO, hk, hr⟩ := Ctx.boxIn_wit.mp hy
  have hsim := hcr y _ hr
  have he := okRef_at hθ hr
  have he' : (θ'.at (y.shift k)).OkRef (.VTypeDia X) :=
    hsim.okRef_left (SubE.okRef_shift D he)
  have hzi' : (θ.at y).idxAlong [] = z := (SubE.idxAlong_toWit hO hk [] he).symm.trans hzi
  have hi : (θ'.at (y.shift k)).idxAlong [] = z.shift k := by
    rw [hsim.idx, SubE.idxAlong_shift, hzi']
    rfl
  have hi' : (θ'.at (y.shift k)).toWit.idxAlong [] = z.shift k :=
    (SubE.idxAlong_toWit hO hk [] he').trans hi
  refine ⟨SubE.isWit_toWit hO hk he, SubE.isWit_toWit hO hk he', hi', ?_⟩
  obtain ⟨Z, hZ⟩ := WitE.wit_of (SubE.okW_toWit hO hk he) (SubE.isWit_toWit hO hk he) hzi
  refine ⟨Z, hZ, ?_⟩
  change SubE.Sim X ((θ'.at (y.shift k)).toWit.optBody (z.shift k))
    (((θ.at y).toWit.optBody z).shift (D.boxIn.optIn hZ))
  rw [SubE.toWit_optBody_shift D hO hZ he hzi']
  exact (hsim.toWit hO hk).optBody hi'

/-- The `◇_x` view's witnesses are the `□` view's. -/
theorem ShiftCorrW.dia (hθ : Ok Γ θ) (hcr : ShiftCorr Γ D θ θ') (x ιx : VarSymb) :
    ShiftCorrW (Γ.diaIn x) (D.diaIn ιx) (θ.dia x ιx) (θ'.dia (x.shift k) (ιx.shift k)) :=
  ShiftCorrW.transfer (Ctx.le_boxIn_diaIn Δ ιx) (Ctx.le_boxIn_diaIn Δ' (ιx.shift k))
    (ShiftCorrW.box hθ hcr) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

theorem ShiftCorrW.under (hcw : ShiftCorrW Γ D θ θ') {d d' : ℕ} (T : VarType)
    (h : Δ (.root (.bnd d')) = none) (h' : Δ' (.root (.bnd d')) = none)
    (hr : Δ.RootFresh (.bnd d')) :
    ShiftCorrW (Γ.insert (.bnd d) T) (D.insert hr T) (θ.under d d' T h) (θ'.under d d' T h') :=
  ShiftCorrW.transfer (Ctx.le_insert h T) (Ctx.le_insert h' T) hcw (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ => rfl)

/-- ⭐A witness's view corresponds to the shifted witness's view. -/
theorem shiftCorr_optIn {Γ' : Ctx} {ι' : VarSymb → VarSymb} (C : Ctx.Shifts k Γ Γ')
    (hθ : Ok Γ θ) (hc' : Coh ι' Γ' θ') (hcr : ShiftCorr Γ D θ θ') (hcw : ShiftCorrW Γ D θ θ')
    (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    {z : VarSymb} (hzi : (θ.wit y).idxAlong [] = z) {Z : VarType} (hz : Δ.wit z = some Z) :
    ShiftCorr (Γ.optIn y) (D.optIn hz) (θ.optIn y z) (θ'.optIn (y.shiftW k) (z.shiftW k)) := by
  have hy' : Γ'.wit (y.shiftW k) = some X := C.wit y X hy
  have hi : (θ'.wit (y.shiftW k)).idxAlong [] = z.shiftW k := (hcw y X hy z hzi).2.2.1
  refine shiftCorr_of (ok_optIn hθ hO hy hzi (hcw y X hy z hzi).1) ?_
  intro v T hlp hv
  by_cases hc : v = .step y .dia
  · subst hc
    rw [Ctx.optIn_content hy] at hv
    cases hv
    rw [VarSymb.shift_dia_shiftW, at_nonproj _ rfl, optIn_content, optIn_content]
    obtain ⟨-, -, -, Z', hz', hsim⟩ := hcw y _ hy z hzi
    exact hsim
  · rw [Ctx.optIn_ne hc] at hv
    have href : Γ.ref v = some T := (Ctx.ref_nonproj Γ hlp).trans hv
    rw [at_optIn_of hc' hO hy' hi _ _ (C v T href), optIn_ne θ z hc,
      SubE.shift_mono D (D.optIn hz) (Ctx.le_optIn Δ z) (Ctx.le_optIn Δ' _)]
    have h₁ := hcr v T href
    rw [at_nonproj θ hlp] at h₁
    exact h₁.mono _

theorem ShiftCorrW.optIn (hcw : ShiftCorrW Γ D θ θ') (y : VarSymb) {z : VarSymb}
    {Z : VarType} (hz : Δ.wit z = some Z) :
    ShiftCorrW (Γ.optIn y) (D.optIn hz) (θ.optIn y z) (θ'.optIn (y.shiftW k) (z.shiftW k)) :=
  ShiftCorrW.transfer (Ctx.le_optIn Δ z) (Ctx.le_optIn Δ' _) hcw (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => rfl)

/-- ⭐**Into an identity view on both sides** (T + 4 with `Opt`, docs §12.53): the content `y.at`
    corresponds by the identity content of the corresponding entries (`SubE.atBody_shift`,
    `SubE.Sim.atBody`), everything else as before. -/
theorem shiftCorr_optInT {Γ' : Ctx} {ι' : VarSymb → VarSymb} (C : Ctx.Shifts k Γ Γ')
    (hθ : Ok Γ θ) (hc' : Coh ι' Γ' θ') (hcr : ShiftCorr Γ D θ θ') {y : VarSymb} {X : VarType}
    (hy : Γ.witT y = some X) {z : VarSymb} (hzi : (θ.at y).idxAlong [] = z) {Z : VarType}
    (hz : Δ.witT z = some Z) :
    ShiftCorr (Γ.optInT y) (D.optInT hz) (θ.optInT y z)
      (θ'.optInT (y.shift k) (z.shift k)) := by
  obtain ⟨hT, hO, hr⟩ := Ctx.witT_spec hy
  have hy' : Γ'.witT (y.shift k) = some X := C.witT hy
  have hi : (θ'.at (y.shift k)).idxAlong [] = z.shift k := by
    have h₂ := (hcr y _ hr).idx
    rw [SubE.idxAlong_shift, hzi] at h₂
    exact h₂
  refine shiftCorr_of (ok_optInT hθ hy hzi) ?_
  intro v T hlp hv
  by_cases hc : v = .step y .at
  · subst hc
    rw [Ctx.optInT_content hy] at hv
    cases hv
    rw [VarSymb.shift_proj (s := Step.at) rfl, at_nonproj _ rfl,
      optInT_content, optInT_content,
      SubE.atBody_shift D hz (okRef_at hθ hr) hzi]
    exact (hcr y _ hr).atBody hT hO hi
  · rw [Ctx.optInT_ne hc] at hv
    have href : Γ.ref v = some T := (Ctx.ref_nonproj Γ hlp).trans hv
    rw [at_optInT_of hc' hy' hi _ _ (C v T href), optInT_ne θ z hc,
      SubE.shift_mono D (D.optInT hz) (Ctx.le_optInT Δ z) (Ctx.le_optInT Δ' _)]
    have h₁ := hcr v T href
    rw [at_nonproj θ hlp] at h₁
    exact h₁.mono _

theorem ShiftCorrW.optInT (hcw : ShiftCorrW Γ D θ θ') (y : VarSymb) {z : VarSymb}
    {Z : VarType} (hz : Δ.witT z = some Z) :
    ShiftCorrW (Γ.optInT y) (D.optInT hz) (θ.optInT y z) (θ'.optInT (y.shift k) (z.shift k)) :=
  ShiftCorrW.transfer (Ctx.le_optInT Δ z) (Ctx.le_optInT Δ' _) hcw (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => rfl)

/-- Coherence at a kept witness: the kept possible address goes to the kept image. -/
theorem coh_keep_dia {ι : VarSymb → VarSymb} {Γ₀ Δ₀ : Ctx} {θ₀ : Subst σ Δ₀} (hθ : Ok Γ₀ θ₀)
    (hc : Coh ι Γ₀ θ₀) {x : VarSymb} {X : VarType} (hX : Γ₀.ref x = some (.VTypeDia X)) :
    ι (.step x .keep) = .step (ι x) .keep := by
  have h := hc x _ hX [.keep] (by up_free)
  rw [SubE.idxAlong_keep_dia (okRef_at hθ hX), hc x _ hX [] (by up_free)] at h
  exact h.symm

/-- The witness of a kept possible entry is the kept witness. -/
theorem idx_box_keep_dia {ι : VarSymb → VarSymb} {Γ₀ Δ₀ : Ctx} (hF : ModalSys.Four = true)
 {θ₀ : Subst σ Δ₀} (hθ : Ok Γ₀ θ₀) (hc : Coh ι Γ₀ θ₀)
    {x : VarSymb} {X : VarType} (hX : Γ₀.ref x = some (.VTypeDia X)) :
    (θ₀.box.at (.step x .keep)).idxAlong [] = .step (ι x) .keep := by
  change ((θ₀.at x).keepE).idxAlong [] = _
  rw [SubE.idxAlong_keepE' hF [] VarType.keepable_dia (okRef_at hθ hX),
    SubE.idxAlong_keep_dia (okRef_at hθ hX), hc x _ hX [] (by up_free)]
  rfl

/-- ⭐Under 4, the `◇_{x.keep}` view of a substitution's `□` view corresponds to its `◇_x` view,
    one level further in: `x.dia ↦ x.keep.dia`, and the `□` entries as in `shiftCorr_box_box`. -/
theorem shiftCorr_dia_keep {Γ₀ Δ₀ : Ctx} (hF : ModalSys.Four = true)
 {θ₀ : Subst σ Δ₀}
    (hθ : Ok Γ₀ θ₀) {x ιx : VarSymb} (hx : ∃ X, Γ₀.ref x = some (.VTypeDia X))
    (hw : (θ₀.at x).idxAlong [] = ιx) :
    ShiftCorr (Γ₀.diaIn x) (Ctx.shifts_diaIn_keep hF Δ₀ ιx) (θ₀.dia x ιx)
      (θ₀.box.dia (.step x .keep) (.step ιx .keep)) := by
  refine shiftCorr_of (ok_dia hθ hx hw) ?_
  obtain ⟨X, hX⟩ := hx
  intro v T _ hv
  match v with
  | .step u .at =>
      obtain ⟨hk, rfl, hX'⟩ := Ctx.diaIn_at hv
      rw [hX] at hX'
      cases hX'
      change SubE.Sim X
        (if h : ModalSys.keepOpt = true ∧ VarSymb.step (.step x .keep) .keep =
            .step (.step x .keep) .keep then
          (θ₀.box.at (.step x .keep)).keptAt h.1 (.step ιx .keep) else SubE.hide)
        ((if h : ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
          (θ₀.at x).keptAt h.1 ιx else SubE.hide).shift _)
      rw [dif_pos ⟨hk, rfl⟩, dif_pos ⟨hk, rfl⟩]
      change SubE.Sim X ((θ₀.at x).keepE.keptAt hk (.step ιx .keep)) _
      rw [SubE.keptAt_keep hk (okRef_at hθ hX) hw]
      exact .refl _
  | .step u .dia =>
      obtain ⟨-, rfl, hX'⟩ := Ctx.diaIn_dia hv
      rw [hX] at hX'
      cases hX'
      change SubE.Sim X
        (if VarSymb.step u .keep = VarSymb.step u .keep then
          (θ₀.box.at (.step u .keep)).diaBody (.step ιx .keep) else SubE.hide)
        ((if u = u then (θ₀.at u).diaBody ιx else SubE.hide).shift _)
      rw [if_pos rfl, if_pos rfl]
      change SubE.Sim X ((θ₀.at u).keepE.diaBody (.step ιx .keep)) _
      rw [SubE.keepE_diaBody hF (okRef_at hθ hX) hw]
      exact .refl _
  | .step u .box =>
      have hu := Ctx.boxIn_step_box (Γ := Γ₀) hv
      change SubE.Sim T (((θ₀.at u).keepE.unbox).mono (Ctx.le_boxIn_diaIn _ _))
        ((((θ₀.at u).unbox).mono (Ctx.le_boxIn_diaIn Δ₀ ιx)).shift _)
      rw [SubE.shift_mono (Ctx.shifts_boxIn_boxIn hF Δ₀) _ (Ctx.le_boxIn_diaIn Δ₀ ιx)
          (Ctx.le_boxIn_diaIn _ _), ← SubE.unbox_keepE hF (okRef_at hθ hu)]
      exact .refl _
  | .step u .keep =>
      obtain ⟨_, hu, hk⟩ := Ctx.boxIn_keep (Γ := Γ₀) hv
      change SubE.Sim T (((θ₀.at u).keepE.keepE).mono (Ctx.le_boxIn_diaIn _ _))
        ((((θ₀.at u).keepE).mono (Ctx.le_boxIn_diaIn Δ₀ ιx)).shift _)
      rw [SubE.shift_mono (Ctx.shifts_boxIn_boxIn hF Δ₀) _ (Ctx.le_boxIn_diaIn Δ₀ ιx)
          (Ctx.le_boxIn_diaIn _ _), ← SubE.keepE_keepE' hF hk (okRef_at hθ hu)]
      exact .refl _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

end Subst

/-! ## Shifting a substituted term -/

section ShiftSubst

variable {σ : Signature}

mutual
  theorem Func.shift_subst {k : ℕ} {ι ι' : VarSymb → VarSymb} {Γ Γ' Δ Δ' : Ctx}
      (C : Ctx.Shifts k Γ Γ') (D : Ctx.Shifts k Δ Δ')
      (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
      (θ' : Subst σ Δ') (hθ' : Subst.Ok Γ' θ') (hc' : Subst.Coh ι' Γ' θ')
      (hcr : Subst.ShiftCorr Γ D θ θ') :
      {n : ℕ} → (f : Func σ Γ n) →
      Func.shift D (Func.subst ι θ hθ hc f) = Func.subst ι' θ' hθ' hc' (Func.shift C f)
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.shift D (Func.subst ι θ hθ hc g))
            (Term.shift D (Term.subst ι θ hθ hc t)) =
          Func.eval (Func.subst ι' θ' hθ' hc' (Func.shift C g))
            (Term.subst ι' θ' hθ' hc' (Term.shift C t))
        rw [Func.shift_subst C D θ hθ hc θ' hθ' hc' hcr g,
          eq_of_heq (Sigma.mk.inj (Term.shift_subst C D θ hθ hc θ' hθ' hc' hcr t)).2]
    termination_by structural _ f => f

  /-- ⭐Shifting a substituted term is substituting the corresponding entries into the shifted
      term. -/
  theorem Term.shift_subst {k : ℕ} {ι ι' : VarSymb → VarSymb} {Γ Γ' Δ Δ' : Ctx}
      (C : Ctx.Shifts k Γ Γ') (D : Ctx.Shifts k Δ Δ')
      (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
      (θ' : Subst σ Δ') (hθ' : Subst.Ok Γ' θ') (hc' : Subst.Coh ι' Γ' θ')
      (hcr : Subst.ShiftCorr Γ D θ θ') :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ T a) →
      (⟨_, Term.shift D (Term.subst ι θ hθ hc t)⟩ : Σ b, Term σ Δ' T b) =
        ⟨_, Term.subst ι' θ' hθ' hc' (Term.shift C t)⟩
    | _, _, .var v hv =>
        congrArg (Sigma.mk _) ((SubE.toVar_shift D _ _).trans ((hcr v _ hv).toVar _ _).symm)
    | _, _, .func f => by
        change (⟨_, Term.func (Func.shift D (Func.subst ι θ hθ hc f))⟩ :
            Σ b, Term σ Δ' .Var b) = ⟨_, Term.func (Func.subst ι' θ' hθ' hc' (Func.shift C f))⟩
        rw [Func.shift_subst C D θ hθ hc θ' hθ' hc' hcr f]
    | _, _, .unit => rfl
    | _, _, .pair s t =>
        sig_pair (Term.shift_subst C D θ hθ hc θ' hθ' hc' hcr s)
          (Term.shift_subst C D θ hθ hc θ' hθ' hc' hcr t)
    | _, _, .boxtm t =>
        sig_boxtm (Term.shift_subst C.boxIn D.boxIn θ.box (Subst.ok_box hθ)
          (Subst.coh_box hθ hc) θ'.box (Subst.ok_box hθ') (Subst.coh_box hθ' hc')
          (Subst.shiftCorr_box hθ hcr) t)
    | _, _, .diatm x hx t => by
        have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
        have hwι : ι' (x.shift k) = (ι x).shift k := hx.elim fun _ hX => by
          have h₁ := hc' (x.shift k) _ (C x _ hX) [] (by up_free)
          have h₂ := (hcr x _ hX).idx
          rw [SubE.idxAlong_shift, hw] at h₂
          exact h₁.symm.trans h₂
        have hw' : (θ'.at (x.shift k)).idxAlong [] = (ι x).shift k :=
          hx.elim fun _ hX => (hc' _ _ (C x _ hX) [] (by up_free)).trans hwι
        have key : ∀ (y : VarSymb) (_hy : y = (ι x).shift k)
            (P : ∃ Y, Δ'.ref y = some (.VTypeDia Y))
            (p : Subst.Ok (Γ'.diaIn (x.shift k)) (θ'.dia (x.shift k) y))
            (q : Subst.Coh ι' (Γ'.diaIn (x.shift k)) (θ'.dia (x.shift k) y)),
            (⟨_, Term.shift D (Term.subst ι θ hθ hc (Term.diatm x hx t))⟩ :
              Σ b, Term σ Δ' _ b) =
              ⟨_, Term.diatm y P
                (Term.subst ι' (θ'.dia (x.shift k) y) p q (Term.shift (C.diaIn x) t))⟩ := by
          intro y hy P p q
          subst hy
          exact sig_diatm (Term.shift_subst (C.diaIn x) (D.diaIn (ι x)) (θ.dia x (ι x))
            (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
            (θ'.dia (x.shift k) ((ι x).shift k)) p q
            (Subst.shiftCorr_dia hθ hcr hx hw hw') t)
        exact key _ hwι _ _ _
    termination_by structural _ _ t => t
end

theorem Term.shift_subst_var {k : ℕ} {ι ι' : VarSymb → VarSymb} {Γ Γ' Δ Δ' : Ctx}
    (C : Ctx.Shifts k Γ Γ') (D : Ctx.Shifts k Δ Δ')
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (θ' : Subst σ Δ') (hθ' : Subst.Ok Γ' θ') (hc' : Subst.Coh ι' Γ' θ')
    (hcr : Subst.ShiftCorr Γ D θ θ') (t : Term σ Γ .Var .var) :
    Term.shift D (Term.subst ι θ hθ hc t) = Term.subst ι' θ' hθ' hc' (Term.shift C t) :=
  eq_of_heq (Sigma.mk.inj (Term.shift_subst C D θ hθ hc θ' hθ' hc' hcr t)).2

theorem Rel.shift_subst {k : ℕ} {ι ι' : VarSymb → VarSymb} {Γ Γ' Δ Δ' : Ctx}
    (C : Ctx.Shifts k Γ Γ') (D : Ctx.Shifts k Δ Δ')
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (θ' : Subst σ Δ') (hθ' : Subst.Ok Γ' θ') (hc' : Subst.Coh ι' Γ' θ')
    (hcr : Subst.ShiftCorr Γ D θ θ') :
    {n : ℕ} → (ρ : Rel σ Γ n) →
    Rel.shift D (Rel.subst ι θ hθ hc ρ) = Rel.subst ι' θ' hθ' hc' (Rel.shift C ρ)
  | _, .R _ => rfl
  | _, .eval ρ t => by
      change Rel.eval (Rel.shift D (Rel.subst ι θ hθ hc ρ))
          (Term.shift D (Term.subst ι θ hθ hc t)) =
        Rel.eval (Rel.subst ι' θ' hθ' hc' (Rel.shift C ρ))
          (Term.subst ι' θ' hθ' hc' (Term.shift C t))
      rw [Rel.shift_subst C D θ hθ hc θ' hθ' hc' hcr ρ,
        Term.shift_subst_var C D θ hθ hc θ' hθ' hc' hcr t]

/-- ⭐Shifting a substituted formula is substituting into the shifted formula. -/
theorem WFF.shift_subst : {k : ℕ} → {ι ι' : VarSymb → VarSymb} → {Γ Γ' Δ Δ' : Ctx} →
    {d d' : ℕ} → (C : Ctx.Shifts k Γ Γ') → (D : Ctx.Shifts k Δ Δ') →
    (θ : Subst σ Δ) → (hθ : Subst.Ok Γ θ) → (hc : Subst.Coh ι Γ θ) →
    (θ' : Subst σ Δ') → (hθ' : Subst.Ok Γ' θ') → (hc' : Subst.Coh ι' Γ' θ') →
    (hΓ : Γ.SlotsFrom d) → (hΓ' : Γ'.SlotsFrom d) → (hΔ : Δ.SlotsFrom d') →
    (hΔ' : Δ'.SlotsFrom d') → Subst.ShiftCorr Γ D θ θ' → (φ : WFF σ Γ d) →
    (_hcw : ModalSys.Opt = true → Subst.ShiftCorrW Γ D θ θ' := by wit_triv) →
    WFF.shift D hΔ (WFF.subst ι θ hθ hc hΓ hΔ φ) =
      WFF.subst ι' θ' hθ' hc' hΓ' hΔ' (WFF.shift C hΓ φ)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .up hU _ _, _ => by up_off hU
  | _, _, _, _, _, _, _, _, _, C, D, θ, hθ, hc, θ', hθ', hc', _, _, _, _, hcr, .atom ρ, _ =>
      congrArg WFF.atom (Rel.shift_subst C D θ hθ hc θ' hθ' hc' hcr ρ)
  | _, _, _, _, _, _, _, _, _, C, D, θ, hθ, hc, θ', hθ', hc', _, _, _, _, hcr, .eq t s, _ =>
      congrArg₂ WFF.eq (Term.shift_subst_var C D θ hθ hc θ' hθ' hc' hcr t)
        (Term.shift_subst_var C D θ hθ hc θ' hθ' hc' hcr s)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .top, _ => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .bot, _ => rfl
  | _, _, _, _, _, _, _, _, _, C, D, θ, hθ, hc, θ', hθ', hc', hΓ, hΓ', hΔ, hΔ', hcr,
      .and φ ψ, hcw =>
      congrArg₂ WFF.and (WFF.shift_subst C D θ hθ hc θ' hθ' hc' hΓ hΓ' hΔ hΔ' hcr φ hcw)
        (WFF.shift_subst C D θ hθ hc θ' hθ' hc' hΓ hΓ' hΔ hΔ' hcr ψ hcw)
  | _, _, _, _, _, _, _, _, _, C, D, θ, hθ, hc, θ', hθ', hc', hΓ, hΓ', hΔ, hΔ', hcr,
      .or φ ψ, hcw =>
      congrArg₂ WFF.or (WFF.shift_subst C D θ hθ hc θ' hθ' hc' hΓ hΓ' hΔ hΔ' hcr φ hcw)
        (WFF.shift_subst C D θ hθ hc θ' hθ' hc' hΓ hΓ' hΔ hΔ' hcr ψ hcw)
  | _, _, _, _, _, _, _, _, _, C, D, θ, hθ, hc, θ', hθ', hc', hΓ, hΓ', hΔ, hΔ', hcr,
      .imp φ ψ, hcw =>
      congrArg₂ WFF.imp (WFF.shift_subst C D θ hθ hc θ' hθ' hc' hΓ hΓ' hΔ hΔ' hcr φ hcw)
        (WFF.shift_subst C D θ hθ hc θ' hθ' hc' hΓ hΓ' hΔ hΔ' hcr ψ hcw)
  | _, _, _, _, _, _, _, d, d', C, D, θ, hθ, hc, θ', hθ', hc', hΓ, hΓ', hΔ, hΔ', hcr,
      .all T φ, hcw =>
      congrArg (WFF.all T) (WFF.shift_subst (C.insert (hΓ.rootFresh le_rfl) T)
        (D.insert (hΔ.rootFresh le_rfl) T) (θ.under d d' T hΔ.root)
        (Subst.ok_under hθ T hΔ.root) (Subst.coh_under hθ hc hΓ T hΔ.root)
        (θ'.under d d' T hΔ'.root) (Subst.ok_under hθ' T hΔ'.root)
        (Subst.coh_under hθ' hc' hΓ' T hΔ'.root) (hΓ.insert T) (hΓ'.insert T) (hΔ.insert T)
        (hΔ'.insert T)
        (Subst.shiftCorr_under hθ hcr hΓ T hΔ.root hΔ'.root (hΔ.rootFresh le_rfl)) φ
        fun hO => (hcw hO).under T hΔ.root hΔ'.root (hΔ.rootFresh le_rfl))
  | _, _, _, _, _, _, _, d, d', C, D, θ, hθ, hc, θ', hθ', hc', hΓ, hΓ', hΔ, hΔ', hcr,
      .ex T φ, hcw =>
      congrArg (WFF.ex T) (WFF.shift_subst (C.insert (hΓ.rootFresh le_rfl) T)
        (D.insert (hΔ.rootFresh le_rfl) T) (θ.under d d' T hΔ.root)
        (Subst.ok_under hθ T hΔ.root) (Subst.coh_under hθ hc hΓ T hΔ.root)
        (θ'.under d d' T hΔ'.root) (Subst.ok_under hθ' T hΔ'.root)
        (Subst.coh_under hθ' hc' hΓ' T hΔ'.root) (hΓ.insert T) (hΓ'.insert T) (hΔ.insert T)
        (hΔ'.insert T)
        (Subst.shiftCorr_under hθ hcr hΓ T hΔ.root hΔ'.root (hΔ.rootFresh le_rfl)) φ
        fun hO => (hcw hO).under T hΔ.root hΔ'.root (hΔ.rootFresh le_rfl))
  | _, _, _, _, _, _, _, _, _, C, D, θ, hθ, hc, θ', hθ', hc', hΓ, hΓ', hΔ, hΔ', hcr,
      .box φ, _ =>
      congrArg WFF.box (WFF.shift_subst C.boxIn D.boxIn θ.box (Subst.ok_box hθ)
        (Subst.coh_box hθ hc) θ'.box (Subst.ok_box hθ') (Subst.coh_box hθ' hc') hΓ.boxIn
        hΓ'.boxIn hΔ.boxIn hΔ'.boxIn (Subst.shiftCorr_box hθ hcr) φ
        fun _ => Subst.ShiftCorrW.box hθ hcr)
  | k, ι, ι', Γ, Γ', Δ, Δ', _, d', C, D, θ, hθ, hc, θ', hθ', hc', hΓ, hΓ', hΔ, hΔ', hcr,
      .dia x hx φ, _ => by
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hwι : ι' (x.shift k) = (ι x).shift k := hx.elim fun _ hX => by
        have h₁ := hc' (x.shift k) _ (C x _ hX) [] (by up_free)
        have h₂ := (hcr x _ hX).idx
        rw [SubE.idxAlong_shift, hw] at h₂
        exact h₁.symm.trans h₂
      have hw' : (θ'.at (x.shift k)).idxAlong [] = (ι x).shift k :=
        hx.elim fun _ hX => (hc' _ _ (C x _ hX) [] (by up_free)).trans hwι
      have key : ∀ (y : VarSymb) (_hy : y = (ι x).shift k)
          (P : ∃ Y, Δ'.ref y = some (.VTypeDia Y))
          (p : Subst.Ok (Γ'.diaIn (x.shift k)) (θ'.dia (x.shift k) y))
          (q : Subst.Coh ι' (Γ'.diaIn (x.shift k)) (θ'.dia (x.shift k) y))
          (hΔy : (Δ'.diaIn y).SlotsFrom d'),
          WFF.shift D hΔ (WFF.subst ι θ hθ hc hΓ hΔ (.dia x hx φ)) =
            .dia y P (WFF.subst ι' (θ'.dia (x.shift k) y) p q (hΓ'.diaIn (x.shift k)) hΔy
              (WFF.shift (C.diaIn x) (hΓ.diaIn x) φ)) := by
        intro y hy P p q hΔy
        subst hy
        exact congrArg (WFF.dia ((ι x).shift k) _) (WFF.shift_subst (C.diaIn x)
          (D.diaIn (ι x)) (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
          (θ'.dia (x.shift k) ((ι x).shift k)) p q (hΓ.diaIn x) (hΓ'.diaIn (x.shift k))
          (hΔ.diaIn (ι x)) hΔy (Subst.shiftCorr_dia hθ hcr hx hw hw') φ
          fun _ => Subst.ShiftCorrW.dia hθ hcr x (ι x))
      exact key _ hwι _ _ _ _
  | k, ι, ι', Γ, Γ', Δ, Δ', _, d', C, D, θ, hθ, hc, θ', hθ', hc', hΓ, hΓ', hΔ, hΔ', hcr,
      .optx hO .arrow y hy φ, hcw => by
      obtain ⟨X, hX⟩ := hy
      have hwt : (θ.wit y).isWit = true := ((hcw hO) y X hX _ rfl).1
      have hzi : (θ.wit y).idxAlong [] = ι y := hc.wit hO y X hX [] (WitE.lands_nil hwt)
          (by up_free)
      obtain ⟨Z, hz⟩ := WitE.wit_of (hθ.wit hO y X hX) hwt hzi
      have hy' : Γ'.wit (y.shiftW k) = some X := C.wit y X hX
      have hι : ι' (y.shiftW k) = (ι y).shiftW k :=
        (hc'.wit hO _ X hy' [] (WitE.lands_nil ((hcw hO) y X hX (ι y) hzi).2.1)
          (by up_free)).symm.trans
          ((hcw hO) y X hX (ι y) hzi).2.2.1
      have key : ∀ (z : VarSymb) (_hz : z = (ι y).shiftW k) (P : ∃ Z, Δ'.wit z = some Z)
          (p : Subst.Ok (Γ'.optIn (y.shiftW k)) (θ'.optIn (y.shiftW k) z))
          (q : Subst.Coh ι' (Γ'.optIn (y.shiftW k)) (θ'.optIn (y.shiftW k) z))
          (hΔz : (Δ'.optIn z).SlotsFrom d'),
          WFF.shift D hΔ (WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .arrow y ⟨X, hX⟩ φ)) =
            .optx hO .arrow z P (WFF.subst ι' (θ'.optIn (y.shiftW k) z) p q
              (hΓ'.optIn (y.shiftW k)) hΔz (WFF.shift (C.optIn hX) (hΓ.optIn y) φ)) := by
        intro z hz' P p q hΔz
        subst hz'
        rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ φ hwt]
        exact congrArg (WFF.optx hO .arrow ((ι y).shiftW k) _) (WFF.shift_subst
          (C.optIn hX) (D.optIn hz) (θ.optIn y (ι y)) (Subst.ok_optIn hθ hO hX hzi hwt)
          (Subst.coh_optIn hθ hc hO hX hwt) (θ'.optIn (y.shiftW k) ((ι y).shiftW k)) p q
          (hΓ.optIn y) (hΓ'.optIn (y.shiftW k)) (hΔ.optIn (ι y)) hΔz
          (Subst.shiftCorr_optIn C hθ hc' hcr (hcw hO) hO hX hzi hz) φ
          (fun _ => Subst.ShiftCorrW.optIn (hcw hO) y hz))
      rw [show WFF.shift C hΓ (.optx hO .arrow y ⟨X, hX⟩ φ) = .optx hO .arrow (y.shiftW k)
          ⟨X, hy'⟩ (WFF.shift (C.optIn hX) (hΓ.optIn y) φ) from rfl,
        WFF.subst_optx_wit _ _ _ _ _ _ hO _ _ _ ((hcw hO) y X hX (ι y) hzi).2.1]
      exact key _ hι _ _ _ _
  | k, ι, ι', Γ, Γ', Δ, Δ', _, d', C, D, θ, hθ, hc, θ', hθ', hc', hΓ, hΓ', hΔ, hΔ', hcr,
      .optx hO .ident y hy φ, hcw => by
      -- T + 4 with `Opt` (docs §12.53, 4b): the identity view shifts to the shifted one
      obtain ⟨X, hX⟩ := hy
      obtain ⟨hT, -, hr⟩ := Ctx.witT_spec hX
      have hzi : (θ.at y).idxAlong [] = ι y := hc y _ hr [] (by up_free)
      obtain ⟨Z, hZ⟩ := SubE.ref_witness (Subst.okRef_at hθ hr) hzi
      have hz : Δ.witT (ι y) = some Z := Ctx.witT_of hT hO hZ
      have hι : ι' (y.shift k) = (ι y).shift k := by
        have h₁ := hc' (y.shift k) _ (C y _ hr) [] (by up_free)
        have h₂ := (hcr y _ hr).idx
        rw [SubE.idxAlong_shift, hzi] at h₂
        exact h₁.symm.trans h₂
      have key : ∀ (z : VarSymb) (_hz : z = (ι y).shift k) (P : ∃ Z, Δ'.witT z = some Z)
          (p : Subst.Ok (Γ'.optInT (y.shift k)) (θ'.optInT (y.shift k) z))
          (q : Subst.Coh ι' (Γ'.optInT (y.shift k)) (θ'.optInT (y.shift k) z))
          (hΔz : (Δ'.optInT z).SlotsFrom d'),
          WFF.shift D hΔ (WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .ident y ⟨X, hX⟩ φ)) =
            .optx hO .ident z P (WFF.subst ι' (θ'.optInT (y.shift k) z) p q
              (hΓ'.optInT (y.shift k)) hΔz (WFF.shift (C.optInT hX) (hΓ.optInT y) φ)) := by
        intro z hz' P p q hΔz
        subst hz'
        exact congrArg (WFF.optx hO .ident ((ι y).shift k) _) (WFF.shift_subst
          (C.optInT hX) (D.optInT hz) (θ.optInT y (ι y)) (Subst.ok_optInT hθ hX hzi)
          (Subst.coh_optInT hθ hc hX) (θ'.optInT (y.shift k) ((ι y).shift k)) p q
          (hΓ.optInT y) (hΓ'.optInT (y.shift k)) (hΔ.optInT (ι y)) hΔz
          (Subst.shiftCorr_optInT C hθ hc' hcr hX hzi hz) φ
          (fun hO' => (hcw hO').optInT y hz))
      exact key _ hι _ _ _ _
  | _, _, _, _, _, _, _, _, _, C, D, θ, hθ, hc, θ', hθ', hc', _, _, _, _, hcr, .here hT s t hO, _ =>
      WFF.here_congr hT (Term.shift_subst C D θ hθ hc θ' hθ' hc' hcr s)
        (Term.shift_subst C D θ hθ hc θ' hθ' hc' hcr t)
  | _, _, _, _, _, _, _, _, _, C, D, θ, hθ, hc, θ', hθ', hc', _, _, _, _, hcr,
      .back hB L s t, _ =>
      WFF.back_congr hB L (Term.shift_subst C D θ hθ hc θ' hθ' hc' hcr s)
        (Term.shift_subst C D θ hθ hc θ' hθ' hc' hcr t)
  | _, _, _, _, _, _, _, d, d', C, D, θ, hθ, hc, θ', hθ', hc', hΓ, hΓ', hΔ, hΔ', hcr,
      .retS hB S t Φ, _ =>
      WFF.retS_congr hB S (Term.shift_subst C D θ hθ hc θ' hθ' hc' hcr t)
        (WFF.shift_subst (C.boxIn.insert (hΓ.boxIn.rootFresh le_rfl) _)
          (D.boxIn.insert (hΔ.boxIn.rootFresh le_rfl) _) (θ.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
          (θ'.box.under d d' _ hΔ'.boxIn.root) (Subst.ok_under (Subst.ok_box hθ') _ hΔ'.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ') (Subst.coh_box hθ' hc') hΓ'.boxIn _ hΔ'.boxIn.root)
          (hΓ.boxIn.insert _) (hΓ'.boxIn.insert _) (hΔ.boxIn.insert _) (hΔ'.boxIn.insert _)
          (Subst.shiftCorr_under (Subst.ok_box hθ) (Subst.shiftCorr_box hθ hcr) hΓ.boxIn _
            hΔ.boxIn.root hΔ'.boxIn.root (hΔ.boxIn.rootFresh le_rfl)) Φ)
  | k, ι, ι', Γ, Γ', Δ, Δ', d, d', C, D, θ, hθ, hc, θ', hθ', hc', hΓ, hΓ', hΔ, hΔ', hcr,
      .retxS hB y hy S t Φ, _ => by
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have hwι : ι' (y.shift k) = (ι y).shift k := hy.elim fun _ hY => by
        have h₁ := hc' (y.shift k) _ (C y _ hY) [] (by up_free)
        have h₂ := (hcr y _ hY).idx
        rw [SubE.idxAlong_shift, hw] at h₂
        exact h₁.symm.trans h₂
      have hw' : (θ'.at (y.shift k)).idxAlong [] = (ι y).shift k :=
        hy.elim fun _ hY => (hc' _ _ (C y _ hY) [] (by up_free)).trans hwι
      have hr := (hΔ.diaIn (ι y)).root
      have key : ∀ (z : VarSymb) (_hz : z = (ι y).shift k)
          (P : ∃ Y, Δ'.ref z = some (.VTypeDia Y)) (hΔz : (Δ'.diaIn z).SlotsFrom d')
          (p : Subst.Ok ((Γ'.diaIn (y.shift k)).insert (.bnd d) S.ty)
            ((θ'.dia (y.shift k) z).under d d' _ hΔz.root))
          (q : Subst.Coh (VarSymb.shiftSlot ι' d d')
            ((Γ'.diaIn (y.shift k)).insert (.bnd d) S.ty)
            ((θ'.dia (y.shift k) z).under d d' _ hΔz.root)),
          WFF.shift D hΔ (WFF.subst ι θ hθ hc hΓ hΔ (.retxS hB y hy S t Φ)) =
            .retxS hB z P S (Term.subst ι' θ' hθ' hc' (Term.shift C t))
              (WFF.subst (VarSymb.shiftSlot ι' d d')
                ((θ'.dia (y.shift k) z).under d d' _ hΔz.root) p q
                ((hΓ'.diaIn (y.shift k)).insert _) (hΔz.insert _)
                (WFF.shift ((C.diaIn y).insert ((hΓ.diaIn y).rootFresh le_rfl) _)
                  ((hΓ.diaIn y).insert _) Φ)) := by
        intro z hz P hΔz p q
        subst hz
        exact WFF.retxS_congr hB _ _ S (Term.shift_subst C D θ hθ hc θ' hθ' hc' hcr t)
          (WFF.shift_subst ((C.diaIn y).insert ((hΓ.diaIn y).rootFresh le_rfl) _)
            ((D.diaIn (ι y)).insert ((hΔ.diaIn (ι y)).rootFresh le_rfl) _)
            ((θ.dia y (ι y)).under d d' _ hr) (Subst.ok_under (Subst.ok_dia hθ hy hw) _ hr)
            (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _ hr)
            _ p q ((hΓ.diaIn y).insert _) ((hΓ'.diaIn (y.shift k)).insert _)
            ((hΔ.diaIn (ι y)).insert _) (hΔz.insert _)
            (Subst.shiftCorr_under (Subst.ok_dia hθ hy hw) (Subst.shiftCorr_dia hθ hcr hy hw hw')
              (hΓ.diaIn y) _ hr hΔz.root ((hΔ.diaIn (ι y)).rootFresh le_rfl)) Φ)
      exact key _ hwι _ (hΔ'.diaIn _) _ _
  | _, _, _, _, _, _, _, d, d', C, D, θ, hθ, hc, θ', hθ', hc', hΓ, hΓ', hΔ, hΔ', hcr,
      .link hV hF t Φ, _ =>
      WFF.link_congr hV hF (Term.shift_subst C D θ hθ hc θ' hθ' hc' hcr t)
        (WFF.shift_subst (C.boxIn.insert (hΓ.boxIn.rootFresh le_rfl) _)
          (D.boxIn.insert (hΔ.boxIn.rootFresh le_rfl) _) (θ.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
          (θ'.box.under d d' _ hΔ'.boxIn.root) (Subst.ok_under (Subst.ok_box hθ') _ hΔ'.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ') (Subst.coh_box hθ' hc') hΓ'.boxIn _ hΔ'.boxIn.root)
          (hΓ.boxIn.insert _) (hΓ'.boxIn.insert _) (hΔ.boxIn.insert _) (hΔ'.boxIn.insert _)
          (Subst.shiftCorr_under (Subst.ok_box hθ) (Subst.shiftCorr_box hθ hcr) hΓ.boxIn _
            hΔ.boxIn.root hΔ'.boxIn.root (hΔ.boxIn.rootFresh le_rfl)) Φ)
  | k, ι, ι', Γ, Γ', Δ, Δ', d, d', C, D, θ, hθ, hc, θ', hθ', hc', hΓ, hΓ', hΔ, hΔ', hcr,
      .linkx hV hF y hy (D := Ds) t Φ, _ => by
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have hwι : ι' (y.shift k) = (ι y).shift k := hy.elim fun _ hY => by
        have h₁ := hc' (y.shift k) _ (C y _ hY) [] (by up_free)
        have h₂ := (hcr y _ hY).idx
        rw [SubE.idxAlong_shift, hw] at h₂
        exact h₁.symm.trans h₂
      have hw' : (θ'.at (y.shift k)).idxAlong [] = (ι y).shift k :=
        hy.elim fun _ hY => (hc' _ _ (C y _ hY) [] (by up_free)).trans hwι
      have hr := (hΔ.diaIn (ι y)).root
      have key : ∀ (z : VarSymb) (_hz : z = (ι y).shift k)
          (P : ∃ Y, Δ'.ref z = some (.VTypeDia Y)) (hΔz : (Δ'.diaIn z).SlotsFrom d')
          (p : Subst.Ok ((Γ'.diaIn (y.shift k)).insert (.bnd d) Ds.ty)
            ((θ'.dia (y.shift k) z).under d d' _ hΔz.root))
          (q : Subst.Coh (VarSymb.shiftSlot ι' d d')
            ((Γ'.diaIn (y.shift k)).insert (.bnd d) Ds.ty)
            ((θ'.dia (y.shift k) z).under d d' _ hΔz.root)),
          WFF.shift D hΔ (WFF.subst ι θ hθ hc hΓ hΔ (.linkx hV hF y hy t Φ)) =
            .linkx hV hF z P (Term.subst ι' θ' hθ' hc' (Term.shift C t))
              (WFF.subst (VarSymb.shiftSlot ι' d d')
                ((θ'.dia (y.shift k) z).under d d' _ hΔz.root) p q
                ((hΓ'.diaIn (y.shift k)).insert _) (hΔz.insert _)
                (WFF.shift ((C.diaIn y).insert ((hΓ.diaIn y).rootFresh le_rfl) _)
                  ((hΓ.diaIn y).insert _) Φ)) := by
        intro z hz P hΔz p q
        subst hz
        exact WFF.linkx_congr hV hF _ _ (Term.shift_subst C D θ hθ hc θ' hθ' hc' hcr t)
          (WFF.shift_subst ((C.diaIn y).insert ((hΓ.diaIn y).rootFresh le_rfl) _)
            ((D.diaIn (ι y)).insert ((hΔ.diaIn (ι y)).rootFresh le_rfl) _)
            ((θ.dia y (ι y)).under d d' _ hr) (Subst.ok_under (Subst.ok_dia hθ hy hw) _ hr)
            (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _ hr)
            _ p q ((hΓ.diaIn y).insert _) ((hΓ'.diaIn (y.shift k)).insert _)
            ((hΔ.diaIn (ι y)).insert _) (hΔz.insert _)
            (Subst.shiftCorr_under (Subst.ok_dia hθ hy hw) (Subst.shiftCorr_dia hθ hcr hy hw hw')
              (hΓ.diaIn y) _ hr hΔz.root ((hΔ.diaIn (ι y)).rootFresh le_rfl)) Φ)
      exact key _ hwι _ (hΔ'.diaIn _) _ _
end ShiftSubst

end V12M
