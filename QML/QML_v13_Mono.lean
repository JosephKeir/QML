import QML.QML_v13_WFF

/-!
# QML v13 — weakening

Terms and formulas move along an inclusion of contexts (`Ctx.Le`), and through every former:
inclusion passes into `□` (`Ctx.Le.push`), `⇑` (`Ctx.Le.down`), binders (`Ctx.Le.bind`) and `◇⁰`
(`Ctx.Le.openW`).  No side conditions: slots shadow, and layers are compared one by one.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

mutual
  /-- Weakening of function applications. -/
  def Func.mono {Γ Γ' : Ctx} (h : Γ.Le Γ') : {n : ℕ} → Func σ Γ n → Func σ Γ' n
    | _, .F f => .F f
    | _, .eval f t => .eval (Func.mono h f) (Term.mono h t)

  /-- ⭐**Weakening of terms.** -/
  def Term.mono {Γ Γ' : Ctx} (h : Γ.Le Γ') : {T : VarType} → Term σ Γ T → Term σ Γ' T
    | _, .var v hv => .var v (h.ty hv)
    | _, .func f => .func (Func.mono h f)
    | _, .unit => .unit
    | _, .pair t s => .pair (Term.mono h t) (Term.mono h s)
    | _, .boxtm t => .boxtm (Term.mono h.push t)
    | _, .diatm y hy t =>
        .diatm y (hy.imp fun _ hX => h.push.witF hX) (Term.mono (h.push.openW _) t)
end

/-- Weakening of relation applications. -/
def Rel.mono {Γ Γ' : Ctx} (h : Γ.Le Γ') : {n : ℕ} → Rel σ Γ n → Rel σ Γ' n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (Rel.mono h ρ) (Term.mono h t)

/-- ⭐**Weakening of formulas.** -/
def WFF.mono : {Γ Γ' : Ctx} → Γ.Le Γ' → {d : ℕ} → WFF σ Γ d → WFF σ Γ' d
  | _, _, h, _, .atom ρ => .atom (Rel.mono h ρ)
  | _, _, h, _, .eq t s => .eq (Term.mono h t) (Term.mono h s)
  | _, _, _, _, .top => .top
  | _, _, _, _, .bot => .bot
  | _, _, h, _, .and φ ψ => .and (WFF.mono h φ) (WFF.mono h ψ)
  | _, _, h, _, .or φ ψ => .or (WFF.mono h φ) (WFF.mono h ψ)
  | _, _, h, _, .imp φ ψ => .imp (WFF.mono h φ) (WFF.mono h ψ)
  | _, _, h, d, .all T φ => .all T (WFF.mono (h.bind d T) φ)
  | _, _, h, d, .ex T φ => .ex T (WFF.mono (h.bind d T) φ)
  | _, _, h, _, .box φ => .box (WFF.mono h.push φ)
  | _, _, h, _, .optx y hy φ => .optx y (hy.imp fun _ hX => h.witF hX) (WFF.mono (h.openW y) φ)
  | _, _, h, _, .up hh φ => .up (h.focus ▸ hh) (WFF.mono h.down φ)

/-! ## Weakening twice, and along a context's own inclusion -/

mutual
  theorem Func.mono_mono {Γ Γ' Γ'' : Ctx} (h₁ : Γ.Le Γ') (h₂ : Γ'.Le Γ'') :
      {n : ℕ} → (f : Func σ Γ n) → Func.mono h₂ (Func.mono h₁ f) = Func.mono (h₁.trans h₂) f
    | _, .F _ => rfl
    | _, .eval f t => by
        simp only [Func.mono, Func.mono_mono h₁ h₂ f, Term.mono_mono h₁ h₂ t]

  /-- Weakening twice is weakening once. -/
  theorem Term.mono_mono {Γ Γ' Γ'' : Ctx} (h₁ : Γ.Le Γ') (h₂ : Γ'.Le Γ'') :
      {T : VarType} → (t : Term σ Γ T) → Term.mono h₂ (Term.mono h₁ t) = Term.mono (h₁.trans h₂) t
    | _, .var _ _ => rfl
    | _, .func f => by simp only [Term.mono, Func.mono_mono h₁ h₂ f]
    | _, .unit => rfl
    | _, .pair s t => by simp only [Term.mono, Term.mono_mono h₁ h₂ s, Term.mono_mono h₁ h₂ t]
    | _, .boxtm t => by simp only [Term.mono, Term.mono_mono h₁.push h₂.push t]
    | _, .diatm x hx t => by
        simp only [Term.mono, Term.mono_mono (h₁.push.openW _) (h₂.push.openW _) t]
end

mutual
  theorem Func.mono_self {Γ : Ctx} (h : Γ.Le Γ) :
      {n : ℕ} → (f : Func σ Γ n) → Func.mono h f = f
    | _, .F _ => rfl
    | _, .eval f t => by simp only [Func.mono, Func.mono_self h f, Term.mono_self h t]

  /-- Weakening along a context's inclusion in itself changes nothing. -/
  theorem Term.mono_self {Γ : Ctx} (h : Γ.Le Γ) :
      {T : VarType} → (t : Term σ Γ T) → Term.mono h t = t
    | _, .var _ _ => rfl
    | _, .func f => by simp only [Term.mono, Func.mono_self h f]
    | _, .unit => rfl
    | _, .pair s t => by simp only [Term.mono, Term.mono_self h s, Term.mono_self h t]
    | _, .boxtm t => by simp only [Term.mono, Term.mono_self h.push t]
    | _, .diatm x hx t => by simp only [Term.mono, Term.mono_self (h.push.openW _) t]
end

theorem Rel.mono_mono {Γ Γ' Γ'' : Ctx} (h₁ : Γ.Le Γ') (h₂ : Γ'.Le Γ'') :
    {n : ℕ} → (ρ : Rel σ Γ n) → Rel.mono h₂ (Rel.mono h₁ ρ) = Rel.mono (h₁.trans h₂) ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by simp only [Rel.mono, Rel.mono_mono h₁ h₂ ρ, Term.mono_mono h₁ h₂ t]

theorem Rel.mono_self {Γ : Ctx} (h : Γ.Le Γ) :
    {n : ℕ} → (ρ : Rel σ Γ n) → Rel.mono h ρ = ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by simp only [Rel.mono, Rel.mono_self h ρ, Term.mono_self h t]

/-- ⭐**Weakening a formula twice is weakening it once.** -/
theorem WFF.mono_mono {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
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
  | all T φ ih => intro _ _ h₁ h₂; simp only [WFF.mono, ih]
  | ex T φ ih => intro _ _ h₁ h₂; simp only [WFF.mono, ih]
  | box φ ih => intro _ _ h₁ h₂; simp only [WFF.mono, ih]
  | optx y hy φ ih => intro _ _ h₁ h₂; simp only [WFF.mono, ih]
  | up hh φ ih => intro _ _ h₁ h₂; simp only [WFF.mono, ih]

/-- Weakening a formula along its context's inclusion in itself changes nothing. -/
theorem WFF.mono_self {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) : ∀ (h : Γ.Le Γ), WFF.mono h φ = φ := by
  induction φ with
  | atom ρ => intro h; simp only [WFF.mono, Rel.mono_self]
  | eq s t => intro h; simp only [WFF.mono, Term.mono_self]
  | top => intro _; rfl
  | bot => intro _; rfl
  | and φ ψ ihφ ihψ => intro h; simp only [WFF.mono, ihφ, ihψ]
  | or φ ψ ihφ ihψ => intro h; simp only [WFF.mono, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => intro h; simp only [WFF.mono, ihφ, ihψ]
  | all T φ ih => intro h; simp only [WFF.mono, ih]
  | ex T φ ih => intro h; simp only [WFF.mono, ih]
  | box φ ih => intro h; simp only [WFF.mono, ih]
  | optx y hy φ ih => intro h; simp only [WFF.mono, ih]
  | up hh φ ih => intro h; simp only [WFF.mono, ih]

end V13
