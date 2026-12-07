import QML.QML_v13_WFF

/-!
# QML v13 — weakening

Terms move along an inclusion of views (`View.Le`), and formulas along one of contexts (`Ctx.Le`): a
larger tree, and for a formula possibly a longer past.  Inclusion passes through every former, and
no name changes.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

mutual
  /-- Weakening of function applications. -/
  def Func.mono {V V' : View} (h : V.Le V') : {n : ℕ} → Func σ V n → Func σ V' n
    | _, .F f => .F f
    | _, .eval f t => .eval (Func.mono h f) (Term.mono h t)

  /-- ⭐**Weakening of terms.** -/
  def Term.mono {V V' : View} (h : V.Le V') : {T : VarType} → Term σ V T → Term σ V' T
    | _, .var v hv => .var v (h.ty hv)
    | _, .func f => .func (Func.mono h f)
    | _, .unit => .unit
    | _, .pair t s => .pair (Term.mono h t) (Term.mono h s)
    | _, .boxtm t => .boxtm (Term.mono (h.push fun h => h) t)
    | _, .diatm y hy t =>
        .diatm y (hy.imp fun _ => h.poss) (Term.mono (h.pushW y _ _) t)
end

/-- Weakening of relation applications. -/
def Rel.mono {V V' : View} (h : V.Le V') : {n : ℕ} → Rel σ V n → Rel σ V' n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (Rel.mono h ρ) (Term.mono h t)

/-- ⭐**Weakening of formulas.** -/
def WFF.mono : {Γ Γ' : Ctx} → Γ.Le Γ' → WFF σ Γ → WFF σ Γ'
  | _, _, h, .atom ρ => .atom (Rel.mono h.view ρ)
  | _, _, h, .eq t s => .eq (Term.mono h.view t) (Term.mono h.view s)
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, h, .and φ ψ => .and (WFF.mono h φ) (WFF.mono h ψ)
  | _, _, h, .or φ ψ => .or (WFF.mono h φ) (WFF.mono h ψ)
  | _, _, h, .imp φ ψ => .imp (WFF.mono h φ) (WFF.mono h ψ)
  | _, _, h, .allAt i hi T φ =>
      .allAt i (hi.trans h.past.length_le) T (WFF.mono (h.bindAt hi T) φ)
  | _, _, h, .exAt i hi T φ =>
      .exAt i (hi.trans h.past.length_le) T (WFF.mono (h.bindAt hi T) φ)
  | _, _, h, .box φ => .box (WFF.mono h.push φ)
  | _, _, h, .optx y hy φ =>
      .optx y (hy.imp fun _ => h.view.wit) (WFF.mono (h.openW y hy _) φ)
  | _, _, h, .up hh φ => .up (h.past_ne hh) (WFF.mono (h.down hh _) φ)

/-! ## Weakening twice, and along a context's own inclusion -/

mutual
  theorem Func.mono_mono {V V' V'' : View} (h₁ : V.Le V') (h₂ : V'.Le V'') :
      {n : ℕ} → (f : Func σ V n) → Func.mono h₂ (Func.mono h₁ f) = Func.mono (h₁.trans h₂) f
    | _, .F _ => rfl
    | _, .eval f t => by
        simp only [Func.mono, Func.mono_mono h₁ h₂ f, Term.mono_mono h₁ h₂ t]

  /-- Weakening twice is weakening once. -/
  theorem Term.mono_mono {V V' V'' : View} (h₁ : V.Le V') (h₂ : V'.Le V'') :
      {T : VarType} → (t : Term σ V T) → Term.mono h₂ (Term.mono h₁ t) = Term.mono (h₁.trans h₂) t
    | _, .var _ _ => rfl
    | _, .func f => by simp only [Term.mono, Func.mono_mono h₁ h₂ f]
    | _, .unit => rfl
    | _, .pair s t => by simp only [Term.mono, Term.mono_mono h₁ h₂ s, Term.mono_mono h₁ h₂ t]
    | _, .boxtm t => by simp only [Term.mono, Term.mono_mono (h₁.push fun h => h) (h₂.push fun h =>
        h) t]
    | _, .diatm x hx t => by
        simp only [Term.mono, Term.mono_mono (h₁.pushW x _ _) (h₂.pushW x _ _) t]
end

mutual
  theorem Func.mono_self {V : View} (h : V.Le V) :
      {n : ℕ} → (f : Func σ V n) → Func.mono h f = f
    | _, .F _ => rfl
    | _, .eval f t => by simp only [Func.mono, Func.mono_self h f, Term.mono_self h t]

  /-- Weakening along a context's inclusion in itself changes nothing. -/
  theorem Term.mono_self {V : View} (h : V.Le V) :
      {T : VarType} → (t : Term σ V T) → Term.mono h t = t
    | _, .var _ _ => rfl
    | _, .func f => by simp only [Term.mono, Func.mono_self h f]
    | _, .unit => rfl
    | _, .pair s t => by simp only [Term.mono, Term.mono_self h s, Term.mono_self h t]
    | _, .boxtm t => by simp only [Term.mono, Term.mono_self (h.push fun h => h) t]
    | _, .diatm x hx t => by simp only [Term.mono, Term.mono_self (h.pushW x _ _) t]
end

theorem Rel.mono_mono {V V' V'' : View} (h₁ : V.Le V') (h₂ : V'.Le V'') :
    {n : ℕ} → (ρ : Rel σ V n) → Rel.mono h₂ (Rel.mono h₁ ρ) = Rel.mono (h₁.trans h₂) ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by simp only [Rel.mono, Rel.mono_mono h₁ h₂ ρ, Term.mono_mono h₁ h₂ t]

theorem Rel.mono_self {V : View} (h : V.Le V) :
    {n : ℕ} → (ρ : Rel σ V n) → Rel.mono h ρ = ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by simp only [Rel.mono, Rel.mono_self h ρ, Term.mono_self h t]

/-- ⭐**Weakening a formula twice is weakening it once.** -/
theorem WFF.mono_mono {Γ : Ctx} (φ : WFF σ Γ) :
    ∀ {Γ' Γ'' : Ctx} (h₁ : Γ.Le Γ') (h₂ : Γ'.Le Γ''),
      WFF.mono h₂ (WFF.mono h₁ φ) = WFF.mono (h₁.trans h₂) φ := by
  induction φ with
  | atom ρ => intros; simp only [WFF.mono, Rel.mono_mono]
  | eq s t => intros; simp only [WFF.mono, Term.mono_mono]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ ihφ ihψ => intro _ _ h₁ h₂; simp only [WFF.mono, ihφ h₁ h₂, ihψ h₁ h₂]
  | or φ ψ ihφ ihψ => intro _ _ h₁ h₂; simp only [WFF.mono, ihφ h₁ h₂, ihψ h₁ h₂]
  | imp φ ψ ihφ ihψ => intro _ _ h₁ h₂; simp only [WFF.mono, ihφ h₁ h₂, ihψ h₁ h₂]
  | allAt i hi T φ ih => intro _ _ h₁ h₂; simp only [WFF.mono, ih]
  | exAt i hi T φ ih => intro _ _ h₁ h₂; simp only [WFF.mono, ih]
  | box φ ih => intro _ _ h₁ h₂; simp only [WFF.mono, ih]
  | optx y hy φ ih => intro _ _ h₁ h₂; simp only [WFF.mono, ih]
  | up hh φ ih => intro _ _ h₁ h₂; simp only [WFF.mono, ih]

/-- Weakening a formula along its context's inclusion in itself changes nothing. -/
theorem WFF.mono_self {Γ : Ctx} (φ : WFF σ Γ) : ∀ (h : Γ.Le Γ), WFF.mono h φ = φ := by
  induction φ with
  | atom ρ => intro h; simp only [WFF.mono, Rel.mono_self]
  | eq s t => intro h; simp only [WFF.mono, Term.mono_self]
  | top => intro _; rfl
  | bot => intro _; rfl
  | and φ ψ ihφ ihψ => intro h; simp only [WFF.mono, ihφ, ihψ]
  | or φ ψ ihφ ihψ => intro h; simp only [WFF.mono, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => intro h; simp only [WFF.mono, ihφ, ihψ]
  | allAt i hi T φ ih => intro h; simp only [WFF.mono, ih]
  | exAt i hi T φ ih => intro h; simp only [WFF.mono, ih]
  | box φ ih => intro h; simp only [WFF.mono, ih]
  | optx y hy φ ih => intro h; simp only [WFF.mono, ih]
  | up hh φ ih => intro h; simp only [WFF.mono, ih]

end V13
