import QML.QML_v13_MoveBase

/-!
# QML v13 — moving terms and formulas

Spec §5.17.  `Term.move` and `WFF.move` take a term or a formula along a map of positions
(`View.Moves`, `Ctx.Moves`).  `⇑` stays one `⇑`: it goes back along the route, and the route is
moved too.

Laws: what matters is where the source's positions go, and moving commutes with weakening
(`move_mono_both`); a map that fixes them weakens (`move_id`); moving twice is moving once
(`move_move`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Moving terms -/

mutual
  /-- Moving function applications. -/
  def Func.move {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν) :
      {n : ℕ} → Func σ V n → Func σ V' n
    | _, .F f => .F f
    | _, .eval f t => .eval (Func.move h f) (Term.move h t)

  /-- ⭐**Moving terms.** -/
  def Term.move {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν) :
      {T : VarType} → Term σ V T → Term σ V' T
    | _, .var v hv => .var (v.move ρ ν) (h.ty hv)
    | _, .func f => .func (Func.move h f)
    | _, .unit => .unit
    | _, .pair t s => .pair (Term.move h t) (Term.move h s)
    | _, .boxtm t => .boxtm (Term.move (h.push fun h => h) t)
    | _, .diatm y hy t => .diatm (y.move (upd ρ V.new V'.new) ν) (hy.imp fun _ => h.poss)
        (Term.move (h.pushW y hy _) t)
end

/-- Two variables with the same address. -/
theorem Term.var_congr {V : View} {v v' : VarSymb} (e : v = v') (hv : V.Ty v .Var)
    (hv' : V.Ty v' .Var) : (Term.var v hv : Term σ V .Var) = .var v' hv' := by
  subst e
  rfl

/-- Two possible objects on the same witness. -/
theorem Term.diatm_congr {V : View} {A : VarType} {y y' : VarSymb} (e : y = y')
    (hy : ∃ X, V.Poss y X) (hy' : ∃ X, V.Poss y' X) {t : Term σ (V.pushW y hy) A}
    {t' : Term σ (V.pushW y' hy') A}
    (h : Term.mono ((V.push true).openW_le_of_eq e _ _) t = t') :
    Term.diatm y hy t = .diatm y' hy' t' := by
  subst e
  rw [Term.mono_self] at h
  rw [h]

mutual
  theorem Func.move_mono_both {ρ ρ' : Pos → Pos} {ν : Root → Name} {V₁ V₂ W₁ W₂ : View}
      (hA : V₁.Le V₂) (hB : W₁.Le W₂) (h₁ : V₁.Moves ρ W₁ ν) (h₂ : V₂.Moves ρ' W₂ ν)
      (e : ∀ p, V₁.tree.Has p → ρ p = ρ' p) :
      {n : ℕ} → (f : Func σ V₁ n) →
        Func.mono hB (Func.move h₁ f) = Func.move h₂ (Func.mono hA f)
    | _, .F _ => rfl
    | _, .eval f t => by
        simp only [Func.move, Func.mono, Func.move_mono_both hA hB h₁ h₂ e f,
          Term.move_mono_both hA hB h₁ h₂ e t]

  /-- ⭐**Moving commutes with weakening**, and depends on where the source's positions go. -/
  theorem Term.move_mono_both {ρ ρ' : Pos → Pos} {ν : Root → Name} {V₁ V₂ W₁ W₂ : View}
      (hA : V₁.Le V₂) (hB : W₁.Le W₂) (h₁ : V₁.Moves ρ W₁ ν) (h₂ : V₂.Moves ρ' W₂ ν)
      (e : ∀ p, V₁.tree.Has p → ρ p = ρ' p) :
      {T : VarType} → (t : Term σ V₁ T) →
        Term.mono hB (Term.move h₁ t) = Term.move h₂ (Term.mono hA t)
    | _, .var v hv => by
        simp only [Term.move, Term.mono]
        exact Term.var_congr (VarSymb.move_congr (hv.2.all.imp e)) _ _
    | _, .func f => by
        simp only [Term.move, Term.mono, Func.move_mono_both hA hB h₁ h₂ e f]
    | _, .unit => rfl
    | _, .pair t s => by
        simp only [Term.move, Term.mono, Term.move_mono_both hA hB h₁ h₂ e t,
          Term.move_mono_both hA hB h₁ h₂ e s]
    | _, .boxtm t => by
        simp only [Term.move, Term.mono]
        refine congrArg _ (Term.move_mono_both _ _ _ _ (fun p hp => ?_) t)
        rw [← hA.new, ← hB.new]
        exact upd_agree e _ p hp
    | _, .diatm y hy t => by
        have e' : ∀ p, (V₁.push true).tree.Has p →
            upd ρ V₁.new W₁.new p = upd ρ' V₂.new W₂.new p := fun p hp => by
          rw [← hA.new, ← hB.new]
          exact upd_agree e _ p hp
        have ey : y.move (upd ρ V₁.new W₁.new) ν = y.move (upd ρ' V₂.new W₂.new) ν :=
          VarSymb.move_congr (hy.elim fun _ h => h.1.2.all.imp e')
        simp only [Term.move, Term.mono]
        refine Term.diatm_congr ey _ _ ?_
        rw [Term.mono_mono]
        exact Term.move_mono_both _ _ _ _ (fun p hp => e' p (View.has_openW hp)) t
end

mutual
  theorem Func.move_move {ρ ρ' ρ'' : Pos → Pos} {ν : Root → Name} {V V' V'' : View}
      (h : V.Moves ρ V' ν) (h' : V'.Moves ρ' V'') (h'' : V.Moves ρ'' V'' ν)
      (e : ∀ p, V.tree.Has p → ρ' (ρ p) = ρ'' p) :
      {n : ℕ} → (f : Func σ V n) → Func.move h' (Func.move h f) = Func.move h'' f
    | _, .F _ => rfl
    | _, .eval f t => by
        simp only [Func.move, Func.move_move h h' h'' e f, Term.move_move h h' h'' e t]

  /-- ⭐**Moving twice is moving once** (the first move may rename roots). -/
  theorem Term.move_move {ρ ρ' ρ'' : Pos → Pos} {ν : Root → Name} {V V' V'' : View}
      (h : V.Moves ρ V' ν) (h' : V'.Moves ρ' V'') (h'' : V.Moves ρ'' V'' ν)
      (e : ∀ p, V.tree.Has p → ρ' (ρ p) = ρ'' p) :
      {T : VarType} → (t : Term σ V T) → Term.move h' (Term.move h t) = Term.move h'' t
    | _, .var v hv => Term.var_congr ((v.move_move' ρ ρ' ν fun r => r.name).trans
        (VarSymb.move_congr (hv.2.all.imp e))) _ _
    | _, .func f => by simp only [Term.move, Func.move_move h h' h'' e f]
    | _, .unit => rfl
    | _, .pair t s => by
        simp only [Term.move, Term.move_move h h' h'' e t, Term.move_move h h' h'' e s]
    | _, .boxtm t => by
        simp only [Term.move]
        exact congrArg _ (Term.move_move _ _ _ (upd_agree₂ h.tree e _) t)
    | _, .diatm y hy t => by
        have e' := upd_agree₂ (f := true) h.tree e V''.new
        have ey : (y.move (upd ρ V.new V'.new) ν).move (upd ρ' V'.new V''.new) =
            y.move (upd ρ'' V.new V''.new) ν := (y.move_move' _ _ _ _).trans
          (VarSymb.move_congr (hy.elim fun _ h => h.1.2.all.imp e'))
        have hy₁ : ∃ X, V'.Poss (y.move (upd ρ V.new V'.new) ν) X := hy.imp fun _ => h.poss
        have hy₂ := hy₁.imp fun _ => h'.poss
        have hy₃ : ∃ X, V''.Poss (y.move (upd ρ'' V.new V''.new) ν) X :=
          hy.imp fun _ => h''.poss
        have k := (h'.pushW _ hy₁ hy₂).trans_le
          ((V''.push true).openW_le_of_eq ey (View.Poss.wit hy₂) (View.Poss.wit hy₃))
        simp only [Term.move]
        refine Term.diatm_congr ey _ _ ?_
        rw [Term.move_mono_both (.refl _) _ _ k (fun _ _ => rfl), Term.mono_self]
        exact Term.move_move _ _ _ (fun p hp => e' p (View.has_openW hp)) t
end

mutual
  theorem Func.move_le {V V' : View} (h : V.Moves (fun p => p) V') (h' : V.Le V') :
      {n : ℕ} → (f : Func σ V n) → Func.move h f = Func.mono h' f
    | _, .F _ => rfl
    | _, .eval f t => by simp only [Func.move, Func.mono, Func.move_le h h' f, Term.move_le h h' t]

  theorem Term.move_le {V V' : View} (h : V.Moves (fun p => p) V') (h' : V.Le V') :
      {T : VarType} → (t : Term σ V T) → Term.move h t = Term.mono h' t
    | _, .var v _ => Term.var_congr v.move_self _ _
    | _, .func f => by simp only [Term.move, Term.mono, Func.move_le h h' f]
    | _, .unit => rfl
    | _, .pair t s => by simp only [Term.move, Term.mono, Term.move_le h h' t, Term.move_le h h' s]
    | _, .boxtm t => by
        simp only [Term.move, Term.mono]
        have l : (V.push true).Le (V'.push true) := h'.push fun h => h
        have := Term.move_mono_both (.refl _) (.refl _)
          (h.push (f := true) (f' := true) fun h => h) (.of_le l)
          (fun p _ => by rw [← h'.new]; exact upd_id _ p) t
        rw [Term.mono_self, Term.mono_self] at this
        rw [this, Term.move_le (.of_le l) l t]
    | _, .diatm y hy t => by
        simp only [Term.move, Term.mono]
        have e : ∀ p, upd (fun p => p) V.new V'.new p = p := fun p => by
          rw [← h'.new]; exact upd_id _ p
        have ey : y.move (upd (fun p => p) V.new V'.new) = y := by
          rw [show upd (fun p => p) V.new V'.new = fun p => p from funext e]; exact y.move_self
        have l := h'.pushW y hy (hy.imp fun _ => h'.poss)
        refine Term.diatm_congr ey _ _ ?_
        rw [Term.move_mono_both (.refl _) _ _ (.of_le l) (fun p _ => e p) t, Term.mono_self,
          Term.move_le (.of_le l) l t]
end

/-- ⭐**A map that fixes the source's positions is weakening.** -/
theorem Term.move_id {ρ : Pos → Pos} {V V' : View} (h : V.Moves ρ V') (h' : V.Le V')
    (e : ∀ p, V.tree.Has p → ρ p = p) {T : VarType} (t : Term σ V T) :
    Term.move h t = Term.mono h' t := by
  have := Term.move_mono_both (.refl _) (.refl _) h (.of_le h') e t
  rw [Term.mono_self, Term.mono_self] at this
  rw [this, Term.move_le (.of_le h') h' t]

/-- The same move, by two maps. -/
theorem Term.move_congr {ρ ρ' : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν)
    (h' : V.Moves ρ' V' ν)
    (e : ∀ p, V.tree.Has p → ρ p = ρ' p) {T : VarType} (t : Term σ V T) :
    Term.move h t = Term.move h' t := by
  have := Term.move_mono_both (.refl _) (.refl _) h h' e t
  rwa [Term.mono_self, Term.mono_self] at this

/-- Moving, then weakening, is moving further. -/
theorem Term.mono_move {ρ : Pos → Pos} {ν : Root → Name} {V V' V'' : View} (h : V.Moves ρ V' ν)
    (h' : V'.Le V'')
    {T : VarType} (t : Term σ V T) :
    Term.mono h' (Term.move h t) = Term.move (h.trans_le h') t := by
  rw [Term.move_mono_both (.refl _) h' h (h.trans_le h') (fun _ _ => rfl), Term.mono_self]

/-- Weakening, then moving, is moving. -/
theorem Term.move_mono {ρ : Pos → Pos} {ν : Root → Name} {V₀ V V' : View} (h₀ : V₀.Le V)
    (h : V.Moves ρ V' ν)
    {T : VarType} (t : Term σ V₀ T) :
    Term.move h (Term.mono h₀ t) = Term.move (h.le_trans h₀) t := by
  rw [← Term.move_mono_both h₀ (.refl _) (h.le_trans h₀) h (fun _ _ => rfl), Term.mono_self]

/-! ## Moving formulas -/

/-- Moving relation applications. -/
def Rel.move {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν) :
    {n : ℕ} → Rel σ V n → Rel σ V' n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (Rel.move h ρ) (Term.move h t)

/-- ⭐**Moving formulas.** -/
def WFF.move : {Γ : Ctx} → {ρ : Pos → Pos} → {ν : Root → Name} → {Γ' : Ctx} → Γ.Moves ρ Γ' ν →
    WFF σ Γ → WFF σ Γ'
  | _, _, _, _, h, .atom r => .atom (Rel.move h.view r)
  | _, _, _, _, h, .eq t s => .eq (Term.move h.view t) (Term.move h.view s)
  | _, _, _, _, _, .top => .top
  | _, _, _, _, _, .bot => .bot
  | _, _, _, _, h, .and φ ψ => .and (WFF.move h φ) (WFF.move h ψ)
  | _, _, _, _, h, .or φ ψ => .or (WFF.move h φ) (WFF.move h ψ)
  | _, _, _, _, h, .imp φ ψ => .imp (WFF.move h φ) (WFF.move h ψ)
  | _, _, _, _, h, .allAt i hi T φ => .allAt i (hi.trans h.length_le) T (WFF.move (h.bindAt hi T) φ)
  | _, _, _, _, h, .exAt i hi T φ => .exAt i (hi.trans h.length_le) T (WFF.move (h.bindAt hi T) φ)
  | _, _, _, _, h, .box φ => .box (WFF.move h.push φ)
  | _, ρ, ν, _, h, .optx y hy φ =>
      .optx (y.move ρ ν) (hy.imp fun _ => h.view.wit) (WFF.move (h.openW y hy _) φ)
  | _, _, _, _, h, .up hh φ => .up (h.past_ne hh) (WFF.move (h.down hh _) φ)

theorem Rel.move_mono_both {ρ ρ' : Pos → Pos} {ν : Root → Name} {V₁ V₂ W₁ W₂ : View}
    (hA : V₁.Le V₂) (hB : W₁.Le W₂) (h₁ : V₁.Moves ρ W₁ ν) (h₂ : V₂.Moves ρ' W₂ ν)
    (e : ∀ p, V₁.tree.Has p → ρ p = ρ' p) :
    {n : ℕ} → (r : Rel σ V₁ n) → Rel.mono hB (Rel.move h₁ r) = Rel.move h₂ (Rel.mono hA r)
  | _, .R _ => rfl
  | _, .eval r t => by
      simp only [Rel.move, Rel.mono, Rel.move_mono_both hA hB h₁ h₂ e r,
        Term.move_mono_both hA hB h₁ h₂ e t]

theorem Rel.move_move {ρ ρ' ρ'' : Pos → Pos} {V V' V'' : View} (h : V.Moves ρ V')
    (h' : V'.Moves ρ' V'') (h'' : V.Moves ρ'' V'') (e : ∀ p, V.tree.Has p → ρ' (ρ p) = ρ'' p) :
    {n : ℕ} → (r : Rel σ V n) → Rel.move h' (Rel.move h r) = Rel.move h'' r
  | _, .R _ => rfl
  | _, .eval r t => by
      simp only [Rel.move, Rel.move_move h h' h'' e r, Term.move_move h h' h'' e t]

theorem Rel.move_id {ρ : Pos → Pos} {V V' : View} (h : V.Moves ρ V') (h' : V.Le V')
    (e : ∀ p, V.tree.Has p → ρ p = p) : {n : ℕ} → (r : Rel σ V n) → Rel.move h r = Rel.mono h' r
  | _, .R _ => rfl
  | _, .eval r t => by simp only [Rel.move, Rel.mono, Rel.move_id h h' e r, Term.move_id h h' e t]

/-- Two `◇⁰`s on the same witness. -/
theorem WFF.optx_congr {Γ : Ctx} {y y' : VarSymb} (e : y = y') (hy : ∃ X, Γ.Wit y X)
    (hy' : ∃ X, Γ.Wit y' X) {φ : WFF σ (Γ.openW y hy)} {φ' : WFF σ (Γ.openW y' hy')}
    (h : φ.mono (Γ.openW_le_of_eq e hy hy') = φ') : WFF.optx y hy φ = .optx y' hy' φ' := by
  subst e
  rw [WFF.mono_self] at h
  rw [h]

/-- ⭐**Moving commutes with weakening**, and depends on where the source's positions go. -/
theorem WFF.move_mono_both {Γ₁ : Ctx} (φ : WFF σ Γ₁) :
    ∀ {ρ ρ' : Pos → Pos} {ν : Root → Name} {Γ₂ Δ₁ Δ₂ : Ctx} (hA : Γ₁.Le Γ₂) (hB : Δ₁.Le Δ₂)
      (h₁ : Γ₁.Moves ρ Δ₁ ν) (h₂ : Γ₂.Moves ρ' Δ₂ ν) (_ : ∀ p, Γ₁.tree.Has p → ρ p = ρ' p),
      WFF.mono hB (WFF.move h₁ φ) = WFF.move h₂ (WFF.mono hA φ) := by
  induction φ with
  | atom r =>
      intro ρ ρ' ν Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ e
      simp only [WFF.move, WFF.mono, Rel.move_mono_both hA.view hB.view h₁.view h₂.view e]
  | eq t s =>
      intro ρ ρ' ν Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ e
      simp only [WFF.move, WFF.mono, Term.move_mono_both hA.view hB.view h₁.view h₂.view e]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ =>
      intro ρ ρ' ν Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ e
      simp only [WFF.move, WFF.mono, i₁ hA hB h₁ h₂ e, i₂ hA hB h₁ h₂ e]
  | or φ ψ i₁ i₂ =>
      intro ρ ρ' ν Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ e
      simp only [WFF.move, WFF.mono, i₁ hA hB h₁ h₂ e, i₂ hA hB h₁ h₂ e]
  | imp φ ψ i₁ i₂ =>
      intro ρ ρ' ν Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ e
      simp only [WFF.move, WFF.mono, i₁ hA hB h₁ h₂ e, i₂ hA hB h₁ h₂ e]
  | allAt i hi T φ ih =>
      intro ρ ρ' ν Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ e
      simp only [WFF.move, WFF.mono]
      exact congrArg _ (ih _ _ _ _ fun p hp => e p (Ctx.has_bindAt hp))
  | exAt i hi T φ ih =>
      intro ρ ρ' ν Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ e
      simp only [WFF.move, WFF.mono]
      exact congrArg _ (ih _ _ _ _ fun p hp => e p (Ctx.has_bindAt hp))
  | box φ ih =>
      intro ρ ρ' ν Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ e
      simp only [WFF.move, WFF.mono]
      refine congrArg _ (ih _ _ _ _ fun p hp => ?_)
      rw [← hA.view.new, ← hB.view.new]
      exact upd_agree e _ p hp
  | optx y hy φ ih =>
      intro ρ ρ' ν Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ e
      simp only [WFF.move, WFF.mono]
      refine WFF.optx_congr (VarSymb.move_congr (hy.elim fun _ h => h.2.all.imp e)) _ _ ?_
      rw [WFF.mono_mono]
      exact ih _ _ _ _ fun p hp => e p (View.has_openW (hy := hy) hp)
  | up hh φ ih =>
      intro ρ ρ' ν Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ e
      simp only [WFF.move, WFF.mono]
      exact congrArg _ (ih _ _ _ _ e)

theorem WFF.mono_move {Γ : Ctx} (φ : WFF σ Γ) {ρ : Pos → Pos} {ν : Root → Name} {Γ' Γ'' : Ctx}
    (h : Γ.Moves ρ Γ' ν)
    (h' : Γ'.Le Γ'') : WFF.mono h' (WFF.move h φ) = WFF.move (h.trans_le h') φ := by
  rw [WFF.move_mono_both φ (.refl _) h' h (h.trans_le h') (fun _ _ => rfl), WFF.mono_self]

theorem WFF.move_mono {Γ₀ : Ctx} (φ : WFF σ Γ₀) {ρ : Pos → Pos} {ν : Root → Name} {Γ Γ' : Ctx}
    (h₀ : Γ₀.Le Γ) (h : Γ.Moves ρ Γ' ν) :
    WFF.move h (WFF.mono h₀ φ) = WFF.move (h.le_trans h₀) φ := by
  rw [← WFF.move_mono_both φ h₀ (.refl _) (h.le_trans h₀) h (fun _ _ => rfl), WFF.mono_self]

theorem WFF.move_congr {Γ : Ctx} (φ : WFF σ Γ) {ρ ρ' : Pos → Pos} {ν : Root → Name} {Γ' : Ctx}
    (h : Γ.Moves ρ Γ' ν) (h' : Γ.Moves ρ' Γ' ν) (e : ∀ p, Γ.tree.Has p → ρ p = ρ' p) :
    WFF.move h φ = WFF.move h' φ := by
  have := WFF.move_mono_both φ (.refl _) (.refl _) h h' e
  rwa [WFF.mono_self, WFF.mono_self] at this

/-- ⭐**Moving twice is moving once.** -/
theorem WFF.move_move {Γ : Ctx} (φ : WFF σ Γ) : ∀ {ρ ρ' ρ'' : Pos → Pos} {Γ' Γ'' : Ctx}
    (h : Γ.Moves ρ Γ') (h' : Γ'.Moves ρ' Γ'') (h'' : Γ.Moves ρ'' Γ'')
    (_ : ∀ p, Γ.tree.Has p → ρ' (ρ p) = ρ'' p), WFF.move h' (WFF.move h φ) = WFF.move h'' φ := by
  induction φ with
  | atom r =>
      intro ρ ρ' ρ'' Γ' Γ'' h h' h'' e
      simp only [WFF.move, Rel.move_move h.view h'.view h''.view e]
  | eq t s =>
      intro ρ ρ' ρ'' Γ' Γ'' h h' h'' e
      simp only [WFF.move, Term.move_move h.view h'.view h''.view e]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ =>
      intro ρ ρ' ρ'' Γ' Γ'' h h' h'' e
      simp only [WFF.move, i₁ h h' h'' e, i₂ h h' h'' e]
  | or φ ψ i₁ i₂ =>
      intro ρ ρ' ρ'' Γ' Γ'' h h' h'' e
      simp only [WFF.move, i₁ h h' h'' e, i₂ h h' h'' e]
  | imp φ ψ i₁ i₂ =>
      intro ρ ρ' ρ'' Γ' Γ'' h h' h'' e
      simp only [WFF.move, i₁ h h' h'' e, i₂ h h' h'' e]
  | allAt i hi T φ ih =>
      intro ρ ρ' ρ'' Γ' Γ'' h h' h'' e
      simp only [WFF.move]
      exact congrArg _ (ih _ _ _ fun p hp => e p (Ctx.has_bindAt hp))
  | exAt i hi T φ ih =>
      intro ρ ρ' ρ'' Γ' Γ'' h h' h'' e
      simp only [WFF.move]
      exact congrArg _ (ih _ _ _ fun p hp => e p (Ctx.has_bindAt hp))
  | box φ ih =>
      intro ρ ρ' ρ'' Γ' Γ'' h h' h'' e
      simp only [WFF.move]
      exact congrArg _ (ih _ _ _ (upd_agree₂ h.view.tree e _))
  | optx y hy φ ih =>
      intro ρ ρ' ρ'' Γ' Γ'' h h' h'' e
      have ey : (y.move ρ).move ρ' = y.move ρ'' := (y.move_move _ _).trans
        (VarSymb.move_congr (hy.elim fun _ h => h.2.all.imp e))
      have hy₁ : ∃ X, Γ'.Wit (y.move ρ) X := hy.imp fun _ => h.view.wit
      have hy₂ := hy₁.imp fun _ => h'.view.wit
      have hy₃ : ∃ X, Γ''.Wit (y.move ρ'') X := hy.imp fun _ => h''.view.wit
      simp only [WFF.move]
      refine WFF.optx_congr ey hy₂ hy₃ ?_
      rw [WFF.mono_move]
      exact ih _ _ _ fun p hp => e p (View.has_openW (hy := hy) hp)
  | up hh φ ih =>
      intro ρ ρ' ρ'' Γ' Γ'' h h' h'' e
      simp only [WFF.move]
      exact congrArg _ (ih _ _ _ e)

/-- ⭐**A map that fixes the source's positions is weakening.** -/
theorem WFF.move_id {Γ : Ctx} (φ : WFF σ Γ) : ∀ {ρ : Pos → Pos} {Γ' : Ctx} (h : Γ.Moves ρ Γ')
    (h' : Γ.Le Γ') (_ : ∀ p, Γ.tree.Has p → ρ p = p), WFF.move h φ = WFF.mono h' φ := by
  induction φ with
  | atom r => intro ρ Γ' h h' e; simp only [WFF.move, WFF.mono, Rel.move_id h.view h'.view e]
  | eq t s => intro ρ Γ' h h' e; simp only [WFF.move, WFF.mono, Term.move_id h.view h'.view e]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ => intro ρ Γ' h h' e; simp only [WFF.move, WFF.mono, i₁ h h' e, i₂ h h' e]
  | or φ ψ i₁ i₂ => intro ρ Γ' h h' e; simp only [WFF.move, WFF.mono, i₁ h h' e, i₂ h h' e]
  | imp φ ψ i₁ i₂ => intro ρ Γ' h h' e; simp only [WFF.move, WFF.mono, i₁ h h' e, i₂ h h' e]
  | allAt i hi T φ ih =>
      intro ρ Γ' h h' e
      simp only [WFF.move, WFF.mono]
      exact congrArg _ (ih _ _ fun p hp => e p (Ctx.has_bindAt hp))
  | exAt i hi T φ ih =>
      intro ρ Γ' h h' e
      simp only [WFF.move, WFF.mono]
      exact congrArg _ (ih _ _ fun p hp => e p (Ctx.has_bindAt hp))
  | box φ ih =>
      intro ρ Γ' h h' e
      simp only [WFF.move, WFF.mono]
      refine congrArg _ (ih _ _ fun p hp => ?_)
      rw [← h'.view.new]
      exact (upd_agree e _ p hp).trans (upd_id _ p)
  | optx y hy φ ih =>
      intro ρ Γ' h h' e
      have ey : y.move ρ = y := VarSymb.move_id (hy.elim fun _ h => h.2.all.imp e)
      have hy₁ : ∃ X, Γ'.Wit (y.move ρ) X := hy.imp fun _ => h.view.wit
      simp only [WFF.move, WFF.mono]
      refine WFF.optx_congr ey hy₁ (hy.imp fun _ => h'.view.wit) ?_
      rw [WFF.mono_move]
      exact ih _ _ fun p hp => e p (View.has_openW (hy := hy) hp)
  | up hh φ ih =>
      intro ρ Γ' h h' e
      simp only [WFF.move, WFF.mono]
      exact congrArg _ (ih _ _ e)

/-! ## Weakening into a context with more branches -/

/-- ⭐**Weakening a term** into a view that may have opened more branches: its own are renumbered. -/
abbrev Term.wk {V V' : View} (h : V.Inc V') {T : VarType} (t : Term σ V T) : Term σ V' T :=
  Term.move h.moves t

/-- ⭐**Weakening a formula**, likewise. -/
abbrev WFF.wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') (φ : WFF σ Γ) : WFF σ Γ' := φ.move h.moves

theorem Term.wk_le {V V' : View} (h : V.Le V') {T : VarType} (t : Term σ V T) :
    Term.wk h.inc t = Term.mono h t := Term.move_le _ h t

theorem WFF.wk_le {Γ Γ' : Ctx} (h : Γ.Le Γ') (φ : WFF σ Γ) : φ.wk h.inc = φ.mono h :=
  φ.move_id _ h fun _ _ => rfl

theorem Term.wk_self {V : View} (h : V.Inc V) {T : VarType} (t : Term σ V T) : Term.wk h t = t :=
  (Term.move_le _ (.refl V) t).trans (Term.mono_self _ t)

theorem WFF.wk_self {Γ : Ctx} (h : Γ.Inc Γ) (φ : WFF σ Γ) : φ.wk h = φ :=
  (φ.move_id _ (.refl Γ) fun _ _ => rfl).trans (φ.mono_self _)

theorem Term.wk_wk {V V' V'' : View} (h : V.Inc V') (h' : V'.Inc V'') {T : VarType}
    (t : Term σ V T) : Term.wk h' (Term.wk h t) = Term.wk (h.trans h') t :=
  Term.move_move _ _ _ (fun _ _ => rfl) t

theorem WFF.wk_wk {Γ Γ' Γ'' : Ctx} (h : Γ.Inc Γ') (h' : Γ'.Inc Γ'') (φ : WFF σ Γ) :
    (φ.wk h).wk h' = φ.wk (h.trans h') := φ.move_move _ _ _ fun _ _ => rfl

end V13
