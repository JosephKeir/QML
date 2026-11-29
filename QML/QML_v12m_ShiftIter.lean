import QML.QML_v12m_ProofSubst
import QML.QML_v12m_RetMono

/-!
# QML v12m — shifts iterated along paths

What 4 needs to move a formula along a path of edges (docs §12.60): a `□` body read `n + 1` edges
down is shifted `n` times (`WFF.shiftIter`); a `◇_x` body, through `x.keepⁿ`
(`WFF.shiftDiaIter`).  The formula forms of `Term.shiftIter` and `Term.shiftDia`.

Moved here from `QML_v12m_CanonWorld` (`Ctx.boxIter`, `VarSymb.keepIter`, `Ctx.ref_keepIter`),
`QML_v12m_GKShift` (`WFF.shift_mono`, `WFF.weight_shift`) and `QML_v12m_LiftT`
(`WFF.shift_shift_same`), so that the nested calculus can use them without the model's files.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

-- moved from `GK`, so that this file does not import the sequent calculus
/-- The **weight** of a formula: its connectives, quantifiers and modal operators.  Terms do not
    count, so instantiating a slot keeps it (`WFF.weight_instantiate`). -/
def WFF.weight {σ : Signature} : {Γ : Ctx} → {d : ℕ} → WFF σ Γ d → ℕ
  | _, _, .atom _ => 0
  | _, _, .eq _ _ => 0
  | _, _, .top => 0
  | _, _, .bot => 0
  | _, _, .and φ ψ => φ.weight + ψ.weight + 1
  | _, _, .or φ ψ => φ.weight + ψ.weight + 1
  | _, _, .imp φ ψ => φ.weight + ψ.weight + 1
  | _, _, .all _ φ => φ.weight + 1
  | _, _, .ex _ φ => φ.weight + 1
  | _, _, .box φ => φ.weight + 1
  | _, _, .dia _ _ φ => φ.weight + 2
  | _, _, .here _ _ _ _ => 0
  | _, _, .back _ _ _ _ => 0
  | _, _, .retS _ _ _ Φ => Φ.weight + 2
  | _, _, .retxS _ _ _ _ _ Φ => Φ.weight + 2
  | _, _, .link _ _ _ Φ => Φ.weight + 2
  | _, _, .linkx _ _ _ _ _ Φ => Φ.weight + 2
  | _, _, .optx _ _ _ _ φ => φ.weight + 1
  | _, _, .up _ _ φ => φ.weight + 1

/-! ## Views and keeps, iterated -/

/-- The `□` view taken `n` times, innermost first. -/
def Ctx.boxIter : ℕ → Ctx → Ctx
  | 0, Γ => Γ
  | n + 1, Γ => Ctx.boxIter n Γ.boxIn

/-- The `□` view taken once more, outermost. -/
theorem Ctx.boxIter_succ' : ∀ (n : ℕ) (Γ : Ctx),
    Ctx.boxIter (n + 1) Γ = (Ctx.boxIter n Γ).boxIn
  | 0, _ => rfl
  | n + 1, Γ => Ctx.boxIter_succ' n Γ.boxIn

theorem Ctx.Le.boxIter : ∀ (n : ℕ) {Γ Γ' : Ctx}, Γ.Le Γ' →
    (Ctx.boxIter n Γ).Le (Ctx.boxIter n Γ')
  | 0, _, _, h => h
  | n + 1, _, _, h => Ctx.Le.boxIter n h.boxIn

/-- `keep` taken `n` times: where an address of a world is read `n` proper steps on. -/
def VarSymb.keepIter : ℕ → VarSymb → VarSymb
  | 0, v => v
  | n + 1, v => VarSymb.keepIter n (.step v .keep)

theorem VarSymb.keepIter_succ' : ∀ (n : ℕ) (v : VarSymb),
    VarSymb.keepIter (n + 1) v = .step (VarSymb.keepIter n v) .keep
  | 0, _ => rfl
  | n + 1, v => VarSymb.keepIter_succ' n (.step v .keep)

/-- A `◇` entry kept `n` times is a `◇` entry `n` views further in. -/
theorem Ctx.ref_keepIter : ∀ (n : ℕ), (n ≠ 0 → ModalSys.Four = true) → ∀ {Γ : Ctx}
    {x : VarSymb} {X : VarType}, Γ.ref x = some (.VTypeDia X) →
      (Ctx.boxIter n Γ).ref (VarSymb.keepIter n x) = some (.VTypeDia X)
  | 0, _, _, _, _, h => h
  | n + 1, hK, _, _, _, h =>
      Ctx.ref_keepIter n (fun _ => hK (Nat.succ_ne_zero n))
        (Ctx.ref_keep_of' (hK (Nat.succ_ne_zero n)) h VarType.keepable_dia)

variable {σ : Signature}

/-! ## Shifting commutes with weakening; weight -/

theorem Rel.shift_mono {k : ℕ} {Γ₁ Γ₂ Γ₁' Γ₂' : Ctx} (h : Ctx.Shifts k Γ₁ Γ₂)
    (h' : Ctx.Shifts k Γ₁' Γ₂') (l₁ : Γ₁.Le Γ₁') (l₂ : Γ₂.Le Γ₂') :
    {n : ℕ} → (ρ : Rel σ Γ₁ n) → Rel.shift h' (Rel.mono l₁ ρ) = Rel.mono l₂ (Rel.shift h ρ)
  | _, .R _ => rfl
  | _, .eval ρ t => by
      change Rel.eval (Rel.shift h' (Rel.mono l₁ ρ)) (Term.shift h' (Term.mono l₁ t)) = _
      rw [Rel.shift_mono h h' l₁ l₂ ρ, Term.shift_mono h h' l₁ l₂ t]
      rfl

/-- Shifting commutes with weakening. -/
theorem WFF.shift_mono : ∀ {k : ℕ} {Γ₁ Γ₂ Γ₁' Γ₂' : Ctx} {d : ℕ} (h : Ctx.Shifts k Γ₁ Γ₂)
    (h' : Ctx.Shifts k Γ₁' Γ₂') (l₁ : Γ₁.Le Γ₁') (l₂ : Γ₂.Le Γ₂') (hs : Γ₁.SlotsFrom d)
    (hs' : Γ₁'.SlotsFrom d) (φ : WFF σ Γ₁ d),
    WFF.shift h' hs' (WFF.mono l₁ φ) = WFF.mono l₂ (WFF.shift h hs φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, _, _, .atom ρ =>
      congrArg WFF.atom (Rel.shift_mono h h' l₁ l₂ ρ)
  | _, _, _, _, _, _, h, h', l₁, l₂, _, _, .eq t s => by
      change WFF.eq (Term.shift h' (Term.mono l₁ t)) (Term.shift h' (Term.mono l₁ s)) = _
      rw [Term.shift_mono h h' l₁ l₂ t, Term.shift_mono h h' l₁ l₂ s]
      rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, .top => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, .bot => rfl
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .and φ ψ =>
      congrArg₂ WFF.and (WFF.shift_mono h h' l₁ l₂ hs hs' φ) (WFF.shift_mono h h' l₁ l₂ hs hs' ψ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .or φ ψ =>
      congrArg₂ WFF.or (WFF.shift_mono h h' l₁ l₂ hs hs' φ) (WFF.shift_mono h h' l₁ l₂ hs hs' ψ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .imp φ ψ =>
      congrArg₂ WFF.imp (WFF.shift_mono h h' l₁ l₂ hs hs' φ) (WFF.shift_mono h h' l₁ l₂ hs hs' ψ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .all T φ =>
      congrArg (WFF.all T) (WFF.shift_mono (h.insert (hs.rootFresh le_rfl) T)
        (h'.insert (hs'.rootFresh le_rfl) T) (l₁.insert _ T) (l₂.insert _ T) (hs.insert T)
        (hs'.insert T) φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .ex T φ =>
      congrArg (WFF.ex T) (WFF.shift_mono (h.insert (hs.rootFresh le_rfl) T)
        (h'.insert (hs'.rootFresh le_rfl) T) (l₁.insert _ T) (l₂.insert _ T) (hs.insert T)
        (hs'.insert T) φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .box φ =>
      congrArg WFF.box (WFF.shift_mono h.boxIn h'.boxIn l₁.boxIn l₂.boxIn hs.boxIn hs'.boxIn φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .dia x _ φ =>
      congrArg (WFF.dia _ _) (WFF.shift_mono (h.diaIn x) (h'.diaIn x) (l₁.diaIn x)
        (l₂.diaIn _) (hs.diaIn x) (hs'.diaIn x) φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, _, _, .here hT s t hO => by
      change WFF.here hT (Term.shift h' (Term.mono l₁ s)) (Term.shift h' (Term.mono l₁ t)) = _
      rw [Term.shift_mono h h' l₁ l₂ s, Term.shift_mono h h' l₁ l₂ t]
      rfl
  | _, _, _, _, _, _, h, h', l₁, l₂, _, _, .back hB L s t => by
      change WFF.back hB L (Term.shift h' (Term.mono l₁ s)) (Term.shift h' (Term.mono l₁ t)) = _
      rw [Term.shift_mono h h' l₁ l₂ s, Term.shift_mono h h' l₁ l₂ t]
      rfl
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .retS hB S t Φ =>
      WFF.retS_congr' hB S (Term.shift_mono h h' l₁ l₂ t)
        (WFF.shift_mono (h.boxIn.insert (hs.boxIn.rootFresh le_rfl) _)
          (h'.boxIn.insert (hs'.boxIn.rootFresh le_rfl) _) (l₁.boxIn.insert _ _)
          (l₂.boxIn.insert _ _) (hs.boxIn.insert _) (hs'.boxIn.insert _) Φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .retxS hB y _ S t Φ =>
      WFF.retxS_congr' hB _ _ S (Term.shift_mono h h' l₁ l₂ t)
        (WFF.shift_mono ((h.diaIn y).insert ((hs.diaIn y).rootFresh le_rfl) _)
          ((h'.diaIn y).insert ((hs'.diaIn y).rootFresh le_rfl) _) ((l₁.diaIn y).insert _ _)
          ((l₂.diaIn _).insert _ _) ((hs.diaIn y).insert _) ((hs'.diaIn y).insert _) Φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .link hV hF t Φ =>
      WFF.link_congr' hV hF (Term.shift_mono h h' l₁ l₂ t)
        (WFF.shift_mono (h.boxIn.insert (hs.boxIn.rootFresh le_rfl) _)
          (h'.boxIn.insert (hs'.boxIn.rootFresh le_rfl) _) (l₁.boxIn.insert _ _)
          (l₂.boxIn.insert _ _) (hs.boxIn.insert _) (hs'.boxIn.insert _) Φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .linkx hV hF y _ t Φ =>
      WFF.linkx_congr' hV hF _ _ (Term.shift_mono h h' l₁ l₂ t)
        (WFF.shift_mono ((h.diaIn y).insert ((hs.diaIn y).rootFresh le_rfl) _)
          ((h'.diaIn y).insert ((hs'.diaIn y).rootFresh le_rfl) _) ((l₁.diaIn y).insert _ _)
          ((l₂.diaIn _).insert _ _) ((hs.diaIn y).insert _) ((hs'.diaIn y).insert _) Φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .optx _ .arrow y hy φ => by
      obtain ⟨X, hX⟩ := hy
      simp only [WFF.shift, WFF.mono]
      rw [WFF.shift_mono (h.optIn hX) (h'.optIn (l₁.wit _ _ hX)) (l₁.optIn y) (l₂.optIn _)
        (hs.optIn y) (hs'.optIn y) φ]
  | _, _, _, _, _, _, _, _, _, _, _, _, .up hU _ _ => by up_off hU
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .optx _ .ident y hy φ => by
      obtain ⟨X, hX⟩ := hy
      simp only [WFF.shift, WFF.mono]
      rw [WFF.shift_mono (h.optInT hX) (h'.optInT (l₁.witT hX)) (l₁.optInT y) (l₂.optInT _)
        (hs.optInT y) (hs'.optInT y) φ]

/-- Shifting keeps the weight. -/
theorem WFF.weight_shift : ∀ {k : ℕ} {Γ₁ Γ₂ : Ctx} {d : ℕ} (h : Ctx.Shifts k Γ₁ Γ₂)
    (hs : Γ₁.SlotsFrom d) (φ : WFF σ Γ₁ d), (WFF.shift h hs φ).weight = φ.weight
  | _, _, _, _, _, _, .atom _ => rfl
  | _, _, _, _, _, _, .eq _ _ => rfl
  | _, _, _, _, _, _, .top => rfl
  | _, _, _, _, _, _, .bot => rfl
  | _, _, _, _, h, hs, .and φ ψ => by
      simp only [WFF.shift, WFF.weight]
      rw [WFF.weight_shift h hs φ, WFF.weight_shift h hs ψ]
  | _, _, _, _, h, hs, .or φ ψ => by
      simp only [WFF.shift, WFF.weight]
      rw [WFF.weight_shift h hs φ, WFF.weight_shift h hs ψ]
  | _, _, _, _, h, hs, .imp φ ψ => by
      simp only [WFF.shift, WFF.weight]
      rw [WFF.weight_shift h hs φ, WFF.weight_shift h hs ψ]
  | _, _, _, _, _, _, .all _ φ => by
      simp only [WFF.shift, WFF.weight]
      rw [WFF.weight_shift _ _ φ]
  | _, _, _, _, _, _, .ex _ φ => by
      simp only [WFF.shift, WFF.weight]
      rw [WFF.weight_shift _ _ φ]
  | _, _, _, _, _, _, .box φ => by
      simp only [WFF.shift, WFF.weight]
      rw [WFF.weight_shift _ _ φ]
  | _, _, _, _, _, _, .dia _ _ φ => by
      simp only [WFF.shift, WFF.weight]
      rw [WFF.weight_shift _ _ φ]
  | _, _, _, _, _, _, .here _ _ _ _ => rfl
  | _, _, _, _, _, _, .back _ _ _ _ => rfl
  | _, _, _, _, _, _, .retS _ _ _ Φ => by
      simp only [WFF.shift, WFF.weight]
      rw [WFF.weight_shift _ _ Φ]
  | _, _, _, _, _, _, .retxS _ _ _ _ _ Φ => by
      simp only [WFF.shift, WFF.weight]
      rw [WFF.weight_shift _ _ Φ]
  | _, _, _, _, _, _, .link _ _ _ Φ => by
      simp only [WFF.shift, WFF.weight]
      rw [WFF.weight_shift _ _ Φ]
  | _, _, _, _, _, _, .linkx _ _ _ _ _ Φ => by
      simp only [WFF.shift, WFF.weight]
      rw [WFF.weight_shift _ _ Φ]
  | _, _, _, _, _, _, .optx _ .arrow _ _ φ => by
      simp only [WFF.shift, WFF.weight]
      rw [WFF.weight_shift _ _ φ]
  | _, _, _, _, _, _, .up hU _ _ => by up_off hU
  | _, _, _, _, _, _, .optx _ .ident _ _ φ => by
      simp only [WFF.shift, WFF.weight]
      rw [WFF.weight_shift _ _ φ]

/-! ## Shifting twice at one level -/

theorem Rel.shift_shift_same {m : ℕ} {Γ₁ Γ₂ Γ₃ : Ctx}
    (h₁₂ : Ctx.Shifts m Γ₁ Γ₂) (h₂₃ : Ctx.Shifts m Γ₂ Γ₃) (h₂₃' : Ctx.Shifts (m + 1) Γ₂ Γ₃) :
    {n : ℕ} → (ρ : Rel σ Γ₁ n) →
    Rel.shift h₂₃ (Rel.shift h₁₂ ρ) = Rel.shift h₂₃' (Rel.shift h₁₂ ρ)
  | _, .R _ => rfl
  | _, .eval ρ t => by
      change Rel.eval (Rel.shift h₂₃ (Rel.shift h₁₂ ρ)) (Term.shift h₂₃ (Term.shift h₁₂ t)) = _
      rw [Rel.shift_shift_same h₁₂ h₂₃ h₂₃' ρ,
        eq_of_heq (Sigma.mk.inj (Term.shift_shift_same h₁₂ h₂₃ h₂₃' t)).2]
      rfl

/-- ⭐**Shifting twice at one level**: `Term.shift_shift_same` for formulas. -/
theorem WFF.shift_shift_same : ∀ {m : ℕ} {Γ₁ Γ₂ Γ₃ : Ctx} {d : ℕ}
    (h₁₂ : Ctx.Shifts m Γ₁ Γ₂) (h₂₃ : Ctx.Shifts m Γ₂ Γ₃) (h₂₃' : Ctx.Shifts (m + 1) Γ₂ Γ₃)
    (hs₁ : Γ₁.SlotsFrom d) (hs₂ : Γ₂.SlotsFrom d) (φ : WFF σ Γ₁ d),
    WFF.shift h₂₃ hs₂ (WFF.shift h₁₂ hs₁ φ) = WFF.shift h₂₃' hs₂ (WFF.shift h₁₂ hs₁ φ)
  | _, _, _, _, _, h₁₂, h₂₃, h₂₃', _, _, .atom ρ =>
      congrArg WFF.atom (Rel.shift_shift_same h₁₂ h₂₃ h₂₃' ρ)
  | _, _, _, _, _, h₁₂, h₂₃, h₂₃', _, _, .eq t s =>
      congrArg₂ WFF.eq (eq_of_heq (Sigma.mk.inj (Term.shift_shift_same h₁₂ h₂₃ h₂₃' t)).2)
        (eq_of_heq (Sigma.mk.inj (Term.shift_shift_same h₁₂ h₂₃ h₂₃' s)).2)
  | _, _, _, _, _, _, _, _, _, _, .top => rfl
  | _, _, _, _, _, _, _, _, _, _, .bot => rfl
  | _, _, _, _, _, h₁₂, h₂₃, h₂₃', hs₁, hs₂, .and φ ψ =>
      congrArg₂ WFF.and (WFF.shift_shift_same h₁₂ h₂₃ h₂₃' hs₁ hs₂ φ)
        (WFF.shift_shift_same h₁₂ h₂₃ h₂₃' hs₁ hs₂ ψ)
  | _, _, _, _, _, h₁₂, h₂₃, h₂₃', hs₁, hs₂, .or φ ψ =>
      congrArg₂ WFF.or (WFF.shift_shift_same h₁₂ h₂₃ h₂₃' hs₁ hs₂ φ)
        (WFF.shift_shift_same h₁₂ h₂₃ h₂₃' hs₁ hs₂ ψ)
  | _, _, _, _, _, h₁₂, h₂₃, h₂₃', hs₁, hs₂, .imp φ ψ =>
      congrArg₂ WFF.imp (WFF.shift_shift_same h₁₂ h₂₃ h₂₃' hs₁ hs₂ φ)
        (WFF.shift_shift_same h₁₂ h₂₃ h₂₃' hs₁ hs₂ ψ)
  | _, _, _, _, _, h₁₂, h₂₃, h₂₃', hs₁, hs₂, .all T φ =>
      congrArg (WFF.all T) (WFF.shift_shift_same (h₁₂.insert (hs₁.rootFresh le_rfl) T)
        (h₂₃.insert (hs₂.rootFresh le_rfl) T) (h₂₃'.insert (hs₂.rootFresh le_rfl) T)
        (hs₁.insert T) (hs₂.insert T) φ)
  | _, _, _, _, _, h₁₂, h₂₃, h₂₃', hs₁, hs₂, .ex T φ =>
      congrArg (WFF.ex T) (WFF.shift_shift_same (h₁₂.insert (hs₁.rootFresh le_rfl) T)
        (h₂₃.insert (hs₂.rootFresh le_rfl) T) (h₂₃'.insert (hs₂.rootFresh le_rfl) T)
        (hs₁.insert T) (hs₂.insert T) φ)
  | _, _, _, _, _, h₁₂, h₂₃, h₂₃', hs₁, hs₂, .box φ =>
      congrArg WFF.box (WFF.shift_shift_same h₁₂.boxIn h₂₃.boxIn h₂₃'.boxIn hs₁.boxIn
        hs₂.boxIn φ)
  | m, _, Γ₂, Γ₃, _, h₁₂, h₂₃, h₂₃', hs₁, hs₂, .dia x hx φ => by
      have key : ∀ (y : VarSymb) (_hy : y = (x.shift m).shift m)
          (P : ∃ X, Γ₃.ref y = some (.VTypeDia X))
          (h' : Ctx.Shifts (m + 1 + 1) (Γ₂.diaIn (x.shift m)) (Γ₃.diaIn y)),
          WFF.shift h₂₃ hs₂ (WFF.shift h₁₂ hs₁ (.dia x hx φ)) =
            .dia y P (WFF.shift h' (hs₂.diaIn _) (WFF.shift (h₁₂.diaIn x) (hs₁.diaIn x) φ)) := by
        intro y hy P h'
        subst hy
        exact congrArg (WFF.dia _ P) (WFF.shift_shift_same (h₁₂.diaIn x) (h₂₃.diaIn _) h'
          (hs₁.diaIn x) (hs₂.diaIn _) _)
      exact key _ (VarSymb.shift_shift_same x m).symm _ _
  | _, _, _, _, _, h₁₂, h₂₃, h₂₃', _, _, .here hT s t hO =>
      WFF.here_congr hT (Term.shift_shift_same h₁₂ h₂₃ h₂₃' s)
        (Term.shift_shift_same h₁₂ h₂₃ h₂₃' t)
  | _, _, _, _, _, h₁₂, h₂₃, h₂₃', _, _, .back hB L s t =>
      WFF.back_congr hB L (Term.shift_shift_same h₁₂ h₂₃ h₂₃' s)
        (Term.shift_shift_same h₁₂ h₂₃ h₂₃' t)
  | _, _, _, _, _, h₁₂, h₂₃, h₂₃', hs₁, hs₂, .retS hB S t Φ =>
      WFF.retS_congr hB S (Term.shift_shift_same h₁₂ h₂₃ h₂₃' t)
        (WFF.shift_shift_same (h₁₂.boxIn.insert (hs₁.boxIn.rootFresh le_rfl) _)
          (h₂₃.boxIn.insert (hs₂.boxIn.rootFresh le_rfl) _)
          (h₂₃'.boxIn.insert (hs₂.boxIn.rootFresh le_rfl) _)
          (hs₁.boxIn.insert _) (hs₂.boxIn.insert _) Φ)
  | m, _, Γ₂, Γ₃, _, h₁₂, h₂₃, h₂₃', hs₁, hs₂, .retxS hB y hy S t Φ => by
      have key : ∀ (z : VarSymb) (_hz : z = (y.shift m).shift m)
          (P : ∃ Y, Γ₃.ref z = some (.VTypeDia Y))
          (h' : Ctx.Shifts (m + 1 + 1) ((Γ₂.diaIn (y.shift m)).insert (.bnd _) S.ty)
            ((Γ₃.diaIn z).insert (.bnd _) S.ty)),
          WFF.shift h₂₃ hs₂ (WFF.shift h₁₂ hs₁ (.retxS hB y hy S t Φ)) =
            .retxS hB z P S (Term.shift h₂₃' (Term.shift h₁₂ t))
              (WFF.shift h' ((hs₂.diaIn _).insert _)
                (WFF.shift ((h₁₂.diaIn y).insert ((hs₁.diaIn y).rootFresh le_rfl) _)
                  ((hs₁.diaIn y).insert _) Φ)) := by
        intro z hz P h'
        subst hz
        exact WFF.retxS_congr hB _ P S (Term.shift_shift_same h₁₂ h₂₃ h₂₃' t)
          (WFF.shift_shift_same ((h₁₂.diaIn y).insert ((hs₁.diaIn y).rootFresh le_rfl) _)
            ((h₂₃.diaIn _).insert ((hs₂.diaIn _).rootFresh le_rfl) _) h'
            ((hs₁.diaIn y).insert _) ((hs₂.diaIn _).insert _) Φ)
      exact key _ (VarSymb.shift_shift_same y m).symm _ _
  | _, _, _, _, _, h₁₂, h₂₃, h₂₃', hs₁, hs₂, .link hV hF t Φ =>
      WFF.link_congr hV hF (Term.shift_shift_same h₁₂ h₂₃ h₂₃' t)
        (WFF.shift_shift_same (h₁₂.boxIn.insert (hs₁.boxIn.rootFresh le_rfl) _)
          (h₂₃.boxIn.insert (hs₂.boxIn.rootFresh le_rfl) _)
          (h₂₃'.boxIn.insert (hs₂.boxIn.rootFresh le_rfl) _)
          (hs₁.boxIn.insert _) (hs₂.boxIn.insert _) Φ)
  | m, _, Γ₂, Γ₃, _, h₁₂, h₂₃, h₂₃', hs₁, hs₂, .linkx hV hF y hy (D := D) t Φ => by
      have key : ∀ (z : VarSymb) (_hz : z = (y.shift m).shift m)
          (P : ∃ Y, Γ₃.ref z = some (.VTypeDia Y))
          (h' : Ctx.Shifts (m + 1 + 1) ((Γ₂.diaIn (y.shift m)).insert (.bnd _) D.ty)
            ((Γ₃.diaIn z).insert (.bnd _) D.ty)),
          WFF.shift h₂₃ hs₂ (WFF.shift h₁₂ hs₁ (.linkx hV hF y hy t Φ)) =
            .linkx hV hF z P (Term.shift h₂₃' (Term.shift h₁₂ t))
              (WFF.shift h' ((hs₂.diaIn _).insert _)
                (WFF.shift ((h₁₂.diaIn y).insert ((hs₁.diaIn y).rootFresh le_rfl) _)
                  ((hs₁.diaIn y).insert _) Φ)) := by
        intro z hz P h'
        subst hz
        exact WFF.linkx_congr hV hF _ P (Term.shift_shift_same h₁₂ h₂₃ h₂₃' t)
          (WFF.shift_shift_same ((h₁₂.diaIn y).insert ((hs₁.diaIn y).rootFresh le_rfl) _)
            ((h₂₃.diaIn _).insert ((hs₂.diaIn _).rootFresh le_rfl) _) h'
            ((hs₁.diaIn y).insert _) ((hs₂.diaIn _).insert _) Φ)
      exact key _ (VarSymb.shift_shift_same y m).symm _ _
  | m, _, Γ₂, Γ₃, _, h₁₂, h₂₃, h₂₃', hs₁, hs₂, .optx hO .arrow y hy φ => by
      obtain ⟨X, hX⟩ := hy
      have hX₂ : Γ₂.wit (y.shiftW m) = some X := h₁₂.wit y X hX
      have key : ∀ (z : VarSymb) (_hz : z = (y.shiftW m).shiftW m)
          (P : ∃ X, Γ₃.wit z = some X)
          (h' : Ctx.Shifts (m + 1) (Γ₂.optIn (y.shiftW m)) (Γ₃.optIn z)),
          WFF.shift h₂₃ hs₂ (WFF.shift h₁₂ hs₁ (.optx hO .arrow y ⟨X, hX⟩ φ)) =
            .optx hO .arrow z P (WFF.shift h' (hs₂.optIn _)
              (WFF.shift (h₁₂.optIn hX) (hs₁.optIn y) φ)) := by
        intro z hz P h'
        subst hz
        exact congrArg (WFF.optx hO .arrow _ P) (WFF.shift_shift_same (h₁₂.optIn hX)
          (h₂₃.optIn hX₂) h' (hs₁.optIn y) (hs₂.optIn _) _)
      exact key _ (VarSymb.shiftW_shiftW_same y m).symm _ _
  | _, _, _, _, _, _, _, _, _, _, .up hU _ _ => by up_off hU
  | m, _, Γ₂, Γ₃, _, h₁₂, h₂₃, h₂₃', hs₁, hs₂, .optx hO .ident y hy φ => by
      -- T + 4 with `Opt` (docs §12.53, 4b): the identity view, shifted twice
      obtain ⟨X, hX⟩ := hy
      have hX₂ : Γ₂.witT (y.shift m) = some X := h₁₂.witT hX
      have key : ∀ (z : VarSymb) (_hz : z = (y.shift m).shift m)
          (P : ∃ X, Γ₃.witT z = some X)
          (h' : Ctx.Shifts (m + 1) (Γ₂.optInT (y.shift m)) (Γ₃.optInT z)),
          WFF.shift h₂₃ hs₂ (WFF.shift h₁₂ hs₁ (.optx hO .ident y ⟨X, hX⟩ φ)) =
            .optx hO .ident z P (WFF.shift h' (hs₂.optInT _)
              (WFF.shift (h₁₂.optInT hX) (hs₁.optInT y) φ)) := by
        intro z hz P h'
        subst hz
        exact congrArg (WFF.optx hO .ident _ P) (WFF.shift_shift_same (h₁₂.optInT hX)
          (h₂₃.optInT hX₂) h' (hs₁.optInT y) (hs₂.optInT _) _)
      exact key _ (VarSymb.shift_shift_same y m).symm _ _

/-! ## Shifting at two levels -/

/-- Two shifted witnesses commute as `VarSymb.shift_shift` has it. -/
theorem VarSymb.shiftW_shiftW (y : VarSymb) (k : ℕ) :
    ∀ m, (y.shiftW (k + 1 + m)).shiftW m = (y.shiftW m).shiftW (k + 2 + m)
  | 0 => by
      change VarSymb.step (y.shift k) .keep = (VarSymb.step y .keep).shift (k + 1)
      exact (VarSymb.shift_level_succ rfl).symm
  | m + 1 => by
      change (y.shift (k + 1 + m)).shift m = (y.shift m).shift (k + 2 + m)
      exact VarSymb.shift_shift y k m

theorem Rel.shift_shift {k m : ℕ} {Γ₁ Γ₂ Γ₃ Γ₄ : Ctx}
    (h₁₂ : Ctx.Shifts m Γ₁ Γ₂) (h₂₃ : Ctx.Shifts (k + 2 + m) Γ₂ Γ₃)
    (h₁₄ : Ctx.Shifts (k + 1 + m) Γ₁ Γ₄) (h₄₃ : Ctx.Shifts m Γ₄ Γ₃) :
    {n : ℕ} → (ρ : Rel σ Γ₁ n) →
    Rel.shift h₂₃ (Rel.shift h₁₂ ρ) = Rel.shift h₄₃ (Rel.shift h₁₄ ρ)
  | _, .R _ => rfl
  | _, .eval ρ t => by
      change Rel.eval (Rel.shift h₂₃ (Rel.shift h₁₂ ρ)) (Term.shift h₂₃ (Term.shift h₁₂ t)) =
        Rel.eval (Rel.shift h₄₃ (Rel.shift h₁₄ ρ)) (Term.shift h₄₃ (Term.shift h₁₄ t))
      rw [Rel.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ ρ,
        eq_of_heq (Sigma.mk.inj (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ t)).2]

/-- ⭐**A shift outside another shift commutes with it** (the outer one moves out by one):
    `Term.shift_shift` for formulas. -/
theorem WFF.shift_shift : ∀ {k m : ℕ} {Γ₁ Γ₂ Γ₃ Γ₄ : Ctx} {d : ℕ}
    (h₁₂ : Ctx.Shifts m Γ₁ Γ₂) (h₂₃ : Ctx.Shifts (k + 2 + m) Γ₂ Γ₃)
    (h₁₄ : Ctx.Shifts (k + 1 + m) Γ₁ Γ₄) (h₄₃ : Ctx.Shifts m Γ₄ Γ₃)
    (hs₁ : Γ₁.SlotsFrom d) (hs₂ : Γ₂.SlotsFrom d) (hs₄ : Γ₄.SlotsFrom d) (φ : WFF σ Γ₁ d),
    WFF.shift h₂₃ hs₂ (WFF.shift h₁₂ hs₁ φ) = WFF.shift h₄₃ hs₄ (WFF.shift h₁₄ hs₁ φ)
  | _, _, _, _, _, _, _, h₁₂, h₂₃, h₁₄, h₄₃, _, _, _, .atom ρ =>
      congrArg WFF.atom (Rel.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ ρ)
  | _, _, _, _, _, _, _, h₁₂, h₂₃, h₁₄, h₄₃, _, _, _, .eq t s =>
      congrArg₂ WFF.eq (eq_of_heq (Sigma.mk.inj (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ t)).2)
        (eq_of_heq (Sigma.mk.inj (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ s)).2)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .top => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .bot => rfl
  | _, _, _, _, _, _, _, h₁₂, h₂₃, h₁₄, h₄₃, hs₁, hs₂, hs₄, .and φ ψ =>
      congrArg₂ WFF.and (WFF.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ hs₁ hs₂ hs₄ φ)
        (WFF.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ hs₁ hs₂ hs₄ ψ)
  | _, _, _, _, _, _, _, h₁₂, h₂₃, h₁₄, h₄₃, hs₁, hs₂, hs₄, .or φ ψ =>
      congrArg₂ WFF.or (WFF.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ hs₁ hs₂ hs₄ φ)
        (WFF.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ hs₁ hs₂ hs₄ ψ)
  | _, _, _, _, _, _, _, h₁₂, h₂₃, h₁₄, h₄₃, hs₁, hs₂, hs₄, .imp φ ψ =>
      congrArg₂ WFF.imp (WFF.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ hs₁ hs₂ hs₄ φ)
        (WFF.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ hs₁ hs₂ hs₄ ψ)
  | _, _, _, _, _, _, _, h₁₂, h₂₃, h₁₄, h₄₃, hs₁, hs₂, hs₄, .all T φ =>
      congrArg (WFF.all T) (WFF.shift_shift (h₁₂.insert (hs₁.rootFresh le_rfl) T)
        (h₂₃.insert (hs₂.rootFresh le_rfl) T) (h₁₄.insert (hs₁.rootFresh le_rfl) T)
        (h₄₃.insert (hs₄.rootFresh le_rfl) T) (hs₁.insert T) (hs₂.insert T) (hs₄.insert T) φ)
  | _, _, _, _, _, _, _, h₁₂, h₂₃, h₁₄, h₄₃, hs₁, hs₂, hs₄, .ex T φ =>
      congrArg (WFF.ex T) (WFF.shift_shift (h₁₂.insert (hs₁.rootFresh le_rfl) T)
        (h₂₃.insert (hs₂.rootFresh le_rfl) T) (h₁₄.insert (hs₁.rootFresh le_rfl) T)
        (h₄₃.insert (hs₄.rootFresh le_rfl) T) (hs₁.insert T) (hs₂.insert T) (hs₄.insert T) φ)
  | _, _, _, _, _, _, _, h₁₂, h₂₃, h₁₄, h₄₃, hs₁, hs₂, hs₄, .box φ =>
      congrArg WFF.box (WFF.shift_shift (m := _ + 1) h₁₂.boxIn h₂₃.boxIn h₁₄.boxIn h₄₃.boxIn
        hs₁.boxIn hs₂.boxIn hs₄.boxIn φ)
  | k, m, _, Γ₂, Γ₃, Γ₄, _, h₁₂, h₂₃, h₁₄, h₄₃, hs₁, hs₂, hs₄, .dia x hx φ => by
      have key : ∀ (y : VarSymb) (_hy : y = (x.shift m).shift (k + 2 + m))
          (P : ∃ X, Γ₃.ref y = some (.VTypeDia X))
          (h' : Ctx.Shifts (m + 1) (Γ₄.diaIn (x.shift (k + 1 + m))) (Γ₃.diaIn y)),
          WFF.shift h₂₃ hs₂ (WFF.shift h₁₂ hs₁ (.dia x hx φ)) =
            .dia y P (WFF.shift h' (hs₄.diaIn _) (WFF.shift (h₁₄.diaIn x) (hs₁.diaIn x) φ)) := by
        intro y hy P h'
        subst hy
        exact congrArg (WFF.dia _ P) (WFF.shift_shift (m := m + 1) (h₁₂.diaIn x) (h₂₃.diaIn _)
          (h₁₄.diaIn x) h' (hs₁.diaIn x) (hs₂.diaIn _) (hs₄.diaIn _) φ)
      exact key _ (VarSymb.shift_shift x k m) _ _
  | _, _, _, _, _, _, _, h₁₂, h₂₃, h₁₄, h₄₃, _, _, _, .here hT s t hO =>
      WFF.here_congr hT (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ s)
        (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ t)
  | _, _, _, _, _, _, _, h₁₂, h₂₃, h₁₄, h₄₃, _, _, _, .back hB L s t =>
      WFF.back_congr hB L (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ s)
        (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ t)
  | _, _, _, _, _, _, _, h₁₂, h₂₃, h₁₄, h₄₃, hs₁, hs₂, hs₄, .retS hB S t Φ =>
      WFF.retS_congr hB S (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ t)
        (WFF.shift_shift (m := _ + 1) (h₁₂.boxIn.insert (hs₁.boxIn.rootFresh le_rfl) _)
          (h₂₃.boxIn.insert (hs₂.boxIn.rootFresh le_rfl) _)
          (h₁₄.boxIn.insert (hs₁.boxIn.rootFresh le_rfl) _)
          (h₄₃.boxIn.insert (hs₄.boxIn.rootFresh le_rfl) _)
          (hs₁.boxIn.insert _) (hs₂.boxIn.insert _) (hs₄.boxIn.insert _) Φ)
  | k, m, _, Γ₂, Γ₃, Γ₄, _, h₁₂, h₂₃, h₁₄, h₄₃, hs₁, hs₂, hs₄, .retxS hB y hy S t Φ => by
      have key : ∀ (z : VarSymb) (_hz : z = (y.shift m).shift (k + 2 + m))
          (P : ∃ Y, Γ₃.ref z = some (.VTypeDia Y))
          (h' : Ctx.Shifts (m + 1) ((Γ₄.diaIn (y.shift (k + 1 + m))).insert (.bnd _) S.ty)
            ((Γ₃.diaIn z).insert (.bnd _) S.ty)),
          WFF.shift h₂₃ hs₂ (WFF.shift h₁₂ hs₁ (.retxS hB y hy S t Φ)) =
            .retxS hB z P S (Term.shift h₄₃ (Term.shift h₁₄ t))
              (WFF.shift h' ((hs₄.diaIn _).insert _)
                (WFF.shift ((h₁₄.diaIn y).insert ((hs₁.diaIn y).rootFresh le_rfl) _)
                  ((hs₁.diaIn y).insert _) Φ)) := by
        intro z hz P h'
        subst hz
        exact WFF.retxS_congr hB _ P S (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ t)
          (WFF.shift_shift (m := m + 1)
            ((h₁₂.diaIn y).insert ((hs₁.diaIn y).rootFresh le_rfl) _)
            ((h₂₃.diaIn _).insert ((hs₂.diaIn _).rootFresh le_rfl) _)
            ((h₁₄.diaIn y).insert ((hs₁.diaIn y).rootFresh le_rfl) _) h'
            ((hs₁.diaIn y).insert _) ((hs₂.diaIn _).insert _) ((hs₄.diaIn _).insert _) Φ)
      exact key _ (VarSymb.shift_shift y k m) _ _
  | _, _, _, _, _, _, _, h₁₂, h₂₃, h₁₄, h₄₃, hs₁, hs₂, hs₄, .link hV hF t Φ =>
      WFF.link_congr hV hF (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ t)
        (WFF.shift_shift (m := _ + 1) (h₁₂.boxIn.insert (hs₁.boxIn.rootFresh le_rfl) _)
          (h₂₃.boxIn.insert (hs₂.boxIn.rootFresh le_rfl) _)
          (h₁₄.boxIn.insert (hs₁.boxIn.rootFresh le_rfl) _)
          (h₄₃.boxIn.insert (hs₄.boxIn.rootFresh le_rfl) _)
          (hs₁.boxIn.insert _) (hs₂.boxIn.insert _) (hs₄.boxIn.insert _) Φ)
  | k, m, _, Γ₂, Γ₃, Γ₄, _, h₁₂, h₂₃, h₁₄, h₄₃, hs₁, hs₂, hs₄,
      .linkx hV hF y hy (D := D) t Φ => by
      have key : ∀ (z : VarSymb) (_hz : z = (y.shift m).shift (k + 2 + m))
          (P : ∃ Y, Γ₃.ref z = some (.VTypeDia Y))
          (h' : Ctx.Shifts (m + 1) ((Γ₄.diaIn (y.shift (k + 1 + m))).insert (.bnd _) D.ty)
            ((Γ₃.diaIn z).insert (.bnd _) D.ty)),
          WFF.shift h₂₃ hs₂ (WFF.shift h₁₂ hs₁ (.linkx hV hF y hy t Φ)) =
            .linkx hV hF z P (Term.shift h₄₃ (Term.shift h₁₄ t))
              (WFF.shift h' ((hs₄.diaIn _).insert _)
                (WFF.shift ((h₁₄.diaIn y).insert ((hs₁.diaIn y).rootFresh le_rfl) _)
                  ((hs₁.diaIn y).insert _) Φ)) := by
        intro z hz P h'
        subst hz
        exact WFF.linkx_congr hV hF _ P (Term.shift_shift h₁₂ h₂₃ h₁₄ h₄₃ t)
          (WFF.shift_shift (m := m + 1)
            ((h₁₂.diaIn y).insert ((hs₁.diaIn y).rootFresh le_rfl) _)
            ((h₂₃.diaIn _).insert ((hs₂.diaIn _).rootFresh le_rfl) _)
            ((h₁₄.diaIn y).insert ((hs₁.diaIn y).rootFresh le_rfl) _) h'
            ((hs₁.diaIn y).insert _) ((hs₂.diaIn _).insert _) ((hs₄.diaIn _).insert _) Φ)
      exact key _ (VarSymb.shift_shift y k m) _ _
  | k, m, _, Γ₂, Γ₃, Γ₄, _, h₁₂, h₂₃, h₁₄, h₄₃, hs₁, hs₂, hs₄, .optx hO .arrow y hy φ => by
      obtain ⟨X, hX⟩ := hy
      have hX₂ : Γ₂.wit (y.shiftW m) = some X := h₁₂.wit y X hX
      have hX₄ : Γ₄.wit (y.shiftW (k + 1 + m)) = some X := h₁₄.wit y X hX
      have key : ∀ (z : VarSymb) (_hz : z = (y.shiftW m).shiftW (k + 2 + m))
          (P : ∃ X, Γ₃.wit z = some X)
          (h' : Ctx.Shifts m (Γ₄.optIn (y.shiftW (k + 1 + m))) (Γ₃.optIn z)),
          WFF.shift h₂₃ hs₂ (WFF.shift h₁₂ hs₁ (.optx hO .arrow y ⟨X, hX⟩ φ)) =
            .optx hO .arrow z P (WFF.shift h' (hs₄.optIn _)
              (WFF.shift (h₁₄.optIn hX) (hs₁.optIn y) φ)) := by
        intro z hz P h'
        subst hz
        exact congrArg (WFF.optx hO .arrow _ P) (WFF.shift_shift (h₁₂.optIn hX)
          (h₂₃.optIn hX₂) (h₁₄.optIn hX) h' (hs₁.optIn y) (hs₂.optIn _) (hs₄.optIn _) _)
      exact key _ (VarSymb.shiftW_shiftW y k m) _ _
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .up hU _ _ => by up_off hU
  | k, m, _, Γ₂, Γ₃, Γ₄, _, h₁₂, h₂₃, h₁₄, h₄₃, hs₁, hs₂, hs₄, .optx hO .ident y hy φ => by
      obtain ⟨X, hX⟩ := hy
      have hX₂ : Γ₂.witT (y.shift m) = some X := h₁₂.witT hX
      have key : ∀ (z : VarSymb) (_hz : z = (y.shift m).shift (k + 2 + m))
          (P : ∃ X, Γ₃.witT z = some X)
          (h' : Ctx.Shifts m (Γ₄.optInT (y.shift (k + 1 + m))) (Γ₃.optInT z)),
          WFF.shift h₂₃ hs₂ (WFF.shift h₁₂ hs₁ (.optx hO .ident y ⟨X, hX⟩ φ)) =
            .optx hO .ident z P (WFF.shift h' (hs₄.optInT _)
              (WFF.shift (h₁₄.optInT hX) (hs₁.optInT y) φ)) := by
        intro z hz P h'
        subst hz
        exact congrArg (WFF.optx hO .ident _ P) (WFF.shift_shift (h₁₂.optInT hX)
          (h₂₃.optInT hX₂) (h₁₄.optInT hX) h' (hs₁.optInT y) (hs₂.optInT _) (hs₄.optInT _) _)
      exact key _ (VarSymb.shift_shift y k m) _ _

/-! ## Shifts iterated -/

/-- ⭐**A `□` body moved `n` views further in** (under 4 when `n ≠ 0`): `n` shifts at level 0, as
    `Term.shiftIter`.  What a node `n + 1` edges down reads of `□χ`. -/
def WFF.shiftIter : (n : ℕ) → (n ≠ 0 → ModalSys.Four = true) → {Γ : Ctx} → Γ.SlotsFrom 0 →
    WFF σ Γ.boxIn 0 → WFF σ (Ctx.boxIter (n + 1) Γ) 0
  | 0, _, _, _, φ => φ
  | n + 1, hF, Γ, hs, φ =>
      WFF.shiftIter n (fun _ => hF (Nat.succ_ne_zero n)) (Γ := Γ.boxIn) hs.boxIn
        (WFF.shift (Ctx.shifts_boxIn_boxIn (hF (Nat.succ_ne_zero n)) Γ) hs.boxIn φ)

/-- ⭐**A `◇_x` body moved `n` views further in**, its witness kept at each (under 4 when
    `n ≠ 0`), as `Term.shiftDia`.  What a node `n + 1` edges down reads of `◇_x θ`. -/
def WFF.shiftDiaIter : (n : ℕ) → (n ≠ 0 → ModalSys.Four = true) → {Γ : Ctx} → Γ.SlotsFrom 0 →
    {x : VarSymb} → WFF σ (Γ.diaIn x) 0 →
      WFF σ ((Ctx.boxIter n Γ).diaIn (VarSymb.keepIter n x)) 0
  | 0, _, _, _, _, φ => φ
  | n + 1, hF, Γ, hs, x, φ =>
      WFF.shiftDiaIter n (fun _ => hF (Nat.succ_ne_zero n)) (Γ := Γ.boxIn) hs.boxIn
        (x := .step x .keep)
        (WFF.shift (Ctx.shifts_diaIn_keep (hF (Nat.succ_ne_zero n)) Γ x) (hs.diaIn x) φ)

theorem WFF.weight_shiftIter : ∀ (n : ℕ) (hF : n ≠ 0 → ModalSys.Four = true) {Γ : Ctx}
    (hs : Γ.SlotsFrom 0) (φ : WFF σ Γ.boxIn 0), (WFF.shiftIter n hF hs φ).weight = φ.weight
  | 0, _, _, _, _ => rfl
  | n + 1, hF, Γ, hs, φ => by
      change (WFF.shiftIter n _ hs.boxIn _).weight = _
      rw [WFF.weight_shiftIter n _ hs.boxIn, WFF.weight_shift]

theorem WFF.weight_shiftDiaIter : ∀ (n : ℕ) (hF : n ≠ 0 → ModalSys.Four = true) {Γ : Ctx}
    (hs : Γ.SlotsFrom 0) {x : VarSymb} (φ : WFF σ (Γ.diaIn x) 0),
    (WFF.shiftDiaIter n hF hs φ).weight = φ.weight
  | 0, _, _, _, _, _ => rfl
  | n + 1, hF, Γ, hs, x, φ => by
      change (WFF.shiftDiaIter n _ hs.boxIn _).weight = _
      rw [WFF.weight_shiftDiaIter n _ hs.boxIn, WFF.weight_shift]

/-- Iterated shifts commute with weakening. -/
theorem WFF.shiftIter_mono : ∀ (n : ℕ) (hF : n ≠ 0 → ModalSys.Four = true) {Γ Γ' : Ctx}
    (h : Γ.Le Γ') (hs : Γ.SlotsFrom 0) (hs' : Γ'.SlotsFrom 0) (φ : WFF σ Γ.boxIn 0),
    WFF.shiftIter n hF hs' (WFF.mono h.boxIn φ) =
      WFF.mono (Ctx.Le.boxIter (n + 1) h) (WFF.shiftIter n hF hs φ)
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, hF, Γ, Γ', h, hs, hs', φ => by
      have hF' := hF (Nat.succ_ne_zero n)
      change WFF.shiftIter n (fun _ => hF') hs'.boxIn (WFF.shift (Ctx.shifts_boxIn_boxIn hF' Γ')
        hs'.boxIn (WFF.mono h.boxIn φ)) = _
      rw [WFF.shift_mono (Ctx.shifts_boxIn_boxIn hF' Γ) (Ctx.shifts_boxIn_boxIn hF' Γ') h.boxIn
        h.boxIn.boxIn hs.boxIn hs'.boxIn φ]
      exact WFF.shiftIter_mono n (fun _ => hF') h.boxIn hs.boxIn hs'.boxIn _

/-- Iterated `◇` shifts commute with weakening. -/
theorem WFF.shiftDiaIter_mono : ∀ (n : ℕ) (hF : n ≠ 0 → ModalSys.Four = true) {Γ Γ' : Ctx}
    (h : Γ.Le Γ') (hs : Γ.SlotsFrom 0) (hs' : Γ'.SlotsFrom 0) {x : VarSymb}
    (φ : WFF σ (Γ.diaIn x) 0),
    WFF.shiftDiaIter n hF hs' (WFF.mono (h.diaIn x) φ) =
      WFF.mono ((Ctx.Le.boxIter n h).diaIn _) (WFF.shiftDiaIter n hF hs φ)
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, hF, Γ, Γ', h, hs, hs', x, φ => by
      have hF' := hF (Nat.succ_ne_zero n)
      change WFF.shiftDiaIter n (fun _ => hF') hs'.boxIn (WFF.shift (Ctx.shifts_diaIn_keep hF' Γ' x)
        (hs'.diaIn x) (WFF.mono (h.diaIn x) φ)) = _
      rw [WFF.shift_mono (Ctx.shifts_diaIn_keep hF' Γ x) (Ctx.shifts_diaIn_keep hF' Γ' x)
        (h.diaIn x) (h.boxIn.diaIn _) (hs.diaIn x) (hs'.diaIn x) φ]
      exact WFF.shiftDiaIter_mono n (fun _ => hF') h.boxIn hs.boxIn hs'.boxIn _

/-! ## Iterated shifts, shifted (4e, docs §12.60)

What moving a subtree one level down does to the path rules' formulas.  A path that now passes
one more edge reads one more shift (`WFF.shift_shiftIter`, `WFF.shift_shiftDiaIter`): a shift
at any level up to the path's depth is the next one at level 0 (`WFF.shift_chain`).  A path
inside the moved subtree reads the same number of shifts of the shifted formula
(`WFF.shiftIter_shift`, `WFF.shiftDiaIter_shift`). -/

theorem Ctx.SlotsFrom.boxIter {d : ℕ} : ∀ (n : ℕ) {Γ : Ctx}, Γ.SlotsFrom d →
    (Ctx.boxIter n Γ).SlotsFrom d
  | 0, _, h => h
  | n + 1, _, h => Ctx.SlotsFrom.boxIter n h.boxIn

theorem Ctx.Shifts.boxIter : ∀ (n : ℕ) {j : ℕ} {Γ Γ' : Ctx}, Ctx.Shifts j Γ Γ' →
    Ctx.Shifts (j + n) (Ctx.boxIter n Γ) (Ctx.boxIter n Γ')
  | 0, _, _, _, C => C
  | n + 1, j, _, _, C => by
      have := Ctx.Shifts.boxIter n C.boxIn
      rwa [show j + 1 + n = j + (n + 1) by omega] at this

/-- `keepIter n x` shifted below its keeps is one keep longer. -/
theorem VarSymb.keepIter_shift : ∀ (n j : ℕ) (x : VarSymb), j < n →
    (VarSymb.keepIter n x).shift j = VarSymb.keepIter (n + 1) x
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, x, _ => by
      rw [VarSymb.keepIter_succ' n, VarSymb.shift_level_zero rfl, ← VarSymb.keepIter_succ',
        ← VarSymb.keepIter_succ']
  | n + 1, j + 1, x, h => by
      rw [VarSymb.keepIter_succ' n, VarSymb.shift_level_succ rfl,
        VarSymb.keepIter_shift n j x (by omega), ← VarSymb.keepIter_succ']

/-- `keepIter n x` shifted beyond its keeps is `x` shifted, kept. -/
theorem VarSymb.keepIter_shift_add : ∀ (n j : ℕ) (x : VarSymb),
    (VarSymb.keepIter n x).shift (j + n) = VarSymb.keepIter n (x.shift j)
  | 0, _, _ => rfl
  | n + 1, j, x => by
      rw [VarSymb.keepIter_succ' n, VarSymb.keepIter_succ' n,
        show j + (n + 1) = j + n + 1 by omega, VarSymb.shift_level_succ rfl,
        VarSymb.keepIter_shift_add n j x]

/-- `keepIter n x`'s shifted witness at a level up to `n` is one keep longer. -/
theorem VarSymb.keepIter_shiftW (n j : ℕ) (x : VarSymb) (hj : j ≤ n) :
    (VarSymb.keepIter n x).shiftW j = VarSymb.keepIter (n + 1) x := by
  cases j with
  | zero => exact (VarSymb.keepIter_succ' n x).symm
  | succ j => exact VarSymb.keepIter_shift n j x (by omega)

/-- `keepIter n x`'s shifted witness beyond its keeps is `x` shifted, kept. -/
theorem VarSymb.keepIter_shiftW_add (n j : ℕ) (x : VarSymb) :
    (VarSymb.keepIter n x).shiftW (j + n + 1) = VarSymb.keepIter n (x.shift j) :=
  VarSymb.keepIter_shift_add n j x

/-- Under 4, `n + 1` views in shift to `n + 2` at every level up to `n`. -/
theorem Ctx.shifts_boxIter (hF : ModalSys.Four = true) (Γ : Ctx) :
    ∀ (n j : ℕ), j ≤ n → Ctx.Shifts j (Ctx.boxIter (n + 1) Γ) (Ctx.boxIter (n + 2) Γ)
  | n, 0, _ => by
      have := Ctx.shifts_boxIn_boxIn hF (Ctx.boxIter n Γ)
      rwa [← Ctx.boxIter_succ', ← Ctx.boxIter_succ'] at this
  | 0, j + 1, hj => absurd hj (by omega)
  | n + 1, j + 1, hj => by
      have := (Ctx.shifts_boxIter hF Γ n j (by omega)).boxIn
      rwa [← Ctx.boxIter_succ', ← Ctx.boxIter_succ'] at this

/-- Under 4, the `◇` view `n` views in, through `x.keepⁿ`, shifts to the one `n + 1` views in at
    every level up to `n`. -/
theorem Ctx.shifts_diaIter (hF : ModalSys.Four = true) (Γ : Ctx) (x : VarSymb) :
    ∀ (n j : ℕ), j ≤ n → Ctx.Shifts j ((Ctx.boxIter n Γ).diaIn (VarSymb.keepIter n x))
      ((Ctx.boxIter (n + 1) Γ).diaIn (VarSymb.keepIter (n + 1) x))
  | n, 0, _ => by
      have := Ctx.shifts_diaIn_keep hF (Ctx.boxIter n Γ) (VarSymb.keepIter n x)
      rwa [← Ctx.boxIter_succ', ← VarSymb.keepIter_succ'] at this
  | 0, j + 1, hj => absurd hj (by omega)
  | n + 1, j + 1, hj => by
      have := (Ctx.shifts_boxIter hF Γ n j (by omega)).diaIn (VarSymb.keepIter (n + 1) x)
      rwa [VarSymb.keepIter_shift (n + 1) j x (by omega)] at this

/-- ⭐**Along a chain of level-0 shifts, a shift at any level up to the step's index is the next
    step**: by `WFF.shift_shift_same` at level 1 and `WFF.shift_shift` above it. -/
theorem WFF.shift_chain (A : ℕ → Ctx) (hsA : ∀ n, (A n).SlotsFrom 0)
    (hA : ∀ n j, j ≤ n → Ctx.Shifts j (A n) (A (n + 1))) (ψ : ∀ n, WFF σ (A n) 0)
    (hψ : ∀ n, ψ (n + 1) = WFF.shift (hA n 0 (Nat.zero_le _)) (hsA n) (ψ n)) :
    ∀ (n j : ℕ) (h : Ctx.Shifts j (A n) (A (n + 1))), j ≤ n →
      WFF.shift h (hsA n) (ψ n) = ψ (n + 1)
  | n, 0, _, _ => (hψ n).symm
  | 0, _ + 1, _, hj => absurd hj (by omega)
  | n + 1, 1, h, _ => by
      rw [hψ n, ← WFF.shift_shift_same (hA n 0 (Nat.zero_le _)) (hA (n + 1) 0 (Nat.zero_le _)) h
        (hsA n) (hsA (n + 1)), ← hψ n, ← hψ (n + 1)]
  | n + 1, j + 2, h, hj => by
      rw [hψ n, WFF.shift_shift (k := j) (m := 0) (hA n 0 (Nat.zero_le _)) h
          (hA n (j + 1) (by omega)) (hA (n + 1) 0 (Nat.zero_le _)) (hsA n) (hsA (n + 1))
          (hsA (n + 1)),
        WFF.shift_chain A hsA hA ψ hψ n (j + 1) (hA n (j + 1) (by omega)) (by omega),
        ← hψ (n + 1)]

/-- `WFF.shiftIter` with its last shift outermost. -/
theorem WFF.shiftIter_succ' (hF : ModalSys.Four = true) : ∀ (n : ℕ) {Γ : Ctx}
    (hs : Γ.SlotsFrom 0) (h : Ctx.Shifts 0 (Ctx.boxIter (n + 1) Γ) (Ctx.boxIter (n + 2) Γ))
    (hs' : (Ctx.boxIter (n + 1) Γ).SlotsFrom 0) (χ : WFF σ Γ.boxIn 0),
    WFF.shiftIter (n + 1) (fun _ => hF) hs χ =
      WFF.shift h hs' (WFF.shiftIter n (fun _ => hF) hs χ)
  | 0, _, _, _, _, _ => rfl
  | n + 1, _, hs, h, hs', _ => WFF.shiftIter_succ' hF n hs.boxIn h hs' _

/-- `WFF.shiftDiaIter` with its last shift outermost. -/
theorem WFF.shiftDiaIter_succ' (hF : ModalSys.Four = true) : ∀ (n : ℕ) {Γ : Ctx}
    (hs : Γ.SlotsFrom 0) {x : VarSymb}
    (h : Ctx.Shifts 0 ((Ctx.boxIter n Γ).diaIn (VarSymb.keepIter n x))
      ((Ctx.boxIter (n + 1) Γ).diaIn (VarSymb.keepIter (n + 1) x)))
    (hs' : ((Ctx.boxIter n Γ).diaIn (VarSymb.keepIter n x)).SlotsFrom 0)
    (θ : WFF σ (Γ.diaIn x) 0),
    WFF.shiftDiaIter (n + 1) (fun _ => hF) hs θ =
      WFF.shift h hs' (WFF.shiftDiaIter n (fun _ => hF) hs θ)
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, _, hs, _, h, hs', _ => WFF.shiftDiaIter_succ' hF n hs.boxIn (x := .step _ .keep) h hs' _

/-- ⭐**A `□` body read along a path one edge longer** (4e, case (b)): shifting `shiftIter n χ`
    at a level up to `n` gives `shiftIter (n + 1) χ`. -/
theorem WFF.shift_shiftIter (hF : ModalSys.Four = true) {Γ : Ctx} (hs : Γ.SlotsFrom 0)
    (n j : ℕ) (hj : j ≤ n) (h : Ctx.Shifts j (Ctx.boxIter (n + 1) Γ) (Ctx.boxIter (n + 2) Γ))
    (hs' : (Ctx.boxIter (n + 1) Γ).SlotsFrom 0) (χ : WFF σ Γ.boxIn 0) :
    WFF.shift h hs' (WFF.shiftIter n (fun _ => hF) hs χ) =
      WFF.shiftIter (n + 1) (fun _ => hF) hs χ :=
  WFF.shift_chain (fun n => Ctx.boxIter (n + 1) Γ) (fun n => Ctx.SlotsFrom.boxIter (n + 1) hs)
    (fun n j hj => Ctx.shifts_boxIter hF Γ n j hj) (fun n => WFF.shiftIter n (fun _ => hF) hs χ)
    (fun n => WFF.shiftIter_succ' hF n hs _ _ χ) n j h hj

/-- ⭐**A `◇_x` body read along a path one edge longer** (4e, case (b)). -/
theorem WFF.shift_shiftDiaIter (hF : ModalSys.Four = true) {Γ : Ctx} (hs : Γ.SlotsFrom 0)
    {x : VarSymb} (n j : ℕ) (hj : j ≤ n)
    (h : Ctx.Shifts j ((Ctx.boxIter n Γ).diaIn (VarSymb.keepIter n x))
      ((Ctx.boxIter (n + 1) Γ).diaIn (VarSymb.keepIter (n + 1) x)))
    (hs' : ((Ctx.boxIter n Γ).diaIn (VarSymb.keepIter n x)).SlotsFrom 0)
    (θ : WFF σ (Γ.diaIn x) 0) :
    WFF.shift h hs' (WFF.shiftDiaIter n (fun _ => hF) hs θ) =
      WFF.shiftDiaIter (n + 1) (fun _ => hF) hs θ :=
  WFF.shift_chain (fun n => (Ctx.boxIter n Γ).diaIn (VarSymb.keepIter n x))
    (fun n => (Ctx.SlotsFrom.boxIter n hs).diaIn _)
    (fun n j hj => Ctx.shifts_diaIter hF Γ x n j hj)
    (fun n => WFF.shiftDiaIter n (fun _ => hF) hs θ)
    (fun n => WFF.shiftDiaIter_succ' hF n hs _ _ θ) n j h hj

/-- ⭐**A `□` body read along a path inside the moved subtree** (4e, case (c)): the shift moves
    inside the iteration. -/
theorem WFF.shiftIter_shift (hF : ModalSys.Four = true) : ∀ (n : ℕ) {Γ Γ' : Ctx} {j L : ℕ}
    (C : Ctx.Shifts j Γ Γ') (_hL : L = j + n + 1)
    (h : Ctx.Shifts L (Ctx.boxIter (n + 1) Γ) (Ctx.boxIter (n + 1) Γ'))
    (hs : Γ.SlotsFrom 0) (hs' : Γ'.SlotsFrom 0) (hsn : (Ctx.boxIter (n + 1) Γ).SlotsFrom 0)
    (χ : WFF σ Γ.boxIn 0),
    WFF.shift h hsn (WFF.shiftIter n (fun _ => hF) hs χ) =
      WFF.shiftIter n (fun _ => hF) hs' (WFF.shift C.boxIn hs.boxIn χ)
  | 0, _, _, _, _, _, hL, _, _, _, _, _ => by
      subst hL
      rfl
  | n + 1, Γ, Γ', j, _, C, hL, h, hs, hs', hsn, χ =>
      (WFF.shiftIter_shift hF n C.boxIn (by omega) h hs.boxIn hs'.boxIn hsn _).trans
        (congrArg (WFF.shiftIter n (fun _ => hF) hs'.boxIn)
          (WFF.shift_shift (k := j) (m := 0) (Ctx.shifts_boxIn_boxIn hF Γ) C.boxIn.boxIn C.boxIn
            (Ctx.shifts_boxIn_boxIn hF Γ') hs.boxIn hs.boxIn.boxIn hs'.boxIn χ))

/-- ⭐**A `◇_x` body read along a path inside the moved subtree** (4e, case (c)). -/
theorem WFF.shiftDiaIter_shift (hF : ModalSys.Four = true) : ∀ (n : ℕ) {Γ Γ' : Ctx} {j L : ℕ}
    (_C : Ctx.Shifts j Γ Γ') {x y : VarSymb} (_hy : y = x.shift j) (_hL : L = j + n + 1)
    (h : Ctx.Shifts L ((Ctx.boxIter n Γ).diaIn (VarSymb.keepIter n x))
      ((Ctx.boxIter n Γ').diaIn (VarSymb.keepIter n y)))
    (C' : Ctx.Shifts (j + 1) (Γ.diaIn x) (Γ'.diaIn y))
    (hs : Γ.SlotsFrom 0) (hs' : Γ'.SlotsFrom 0)
    (hsn : ((Ctx.boxIter n Γ).diaIn (VarSymb.keepIter n x)).SlotsFrom 0)
    (θ : WFF σ (Γ.diaIn x) 0),
    WFF.shift h hsn (WFF.shiftDiaIter n (fun _ => hF) hs θ) =
      WFF.shiftDiaIter n (fun _ => hF) hs' (WFF.shift C' (hs.diaIn x) θ)
  | 0, _, _, _, _, _, _, _, _, hL, _, _, _, _, _, _ => by
      subst hL
      rfl
  | n + 1, Γ, Γ', j, _, C, x, y, hy, hL, h, C', hs, hs', hsn, θ => by
      have e : (VarSymb.step x .keep).shift (j + 1) = .step y .keep := by
        rw [hy]
        exact VarSymb.shift_level_succ rfl
      have C'' : Ctx.Shifts (j + 1 + 1) (Γ.boxIn.diaIn (.step x .keep))
          (Γ'.boxIn.diaIn (.step y .keep)) := by
        rw [← e]
        exact C.boxIn.diaIn _
      exact (WFF.shiftDiaIter_shift hF n C.boxIn e.symm (by omega) h C'' hs.boxIn hs'.boxIn
        hsn _).trans
        (congrArg (WFF.shiftDiaIter n (fun _ => hF) hs'.boxIn)
          (WFF.shift_shift (k := j) (m := 0) (Ctx.shifts_diaIn_keep hF Γ x) C'' C'
            (Ctx.shifts_diaIn_keep hF Γ' y) (hs.diaIn x) (hs.boxIn.diaIn _) (hs'.diaIn y) θ))


/-! ## Iterated shifts of `◇⁰` (4 with `Opt`, 4e) -/

/-- Under 4, a `◇` address kept `n` times is a witness `n + 1` views in. -/
theorem Ctx.wit_boxIter_keepIter (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) :
    ∀ (n : ℕ), (n ≠ 0 → ModalSys.Four = true) → ∀ {Γ : Ctx} {x : VarSymb} {X : VarType},
      Γ.ref x = some (.VTypeDia X) →
      (Ctx.boxIter (n + 1) Γ).wit (VarSymb.keepIter n x) = some X
  | 0, _, _, _, _, h => Ctx.boxIn_wit_mk hO h hk
  | n + 1, h4, _, _, _, h =>
      Ctx.wit_boxIter_keepIter hO hk n (fun _ => h4 (Nat.succ_ne_zero n))
        (Ctx.ref_keep_of' (h4 (Nat.succ_ne_zero n)) h VarType.keepable_dia)

/-- ⭐**A `◇⁰_y` body moved `n` views further in** (under 4 when `n ≠ 0`): shifted at level 0
    `n` times through the `◇⁰_{y.keepᵏ}` views, as `WFF.shiftDiaIter` through the `◇` views. -/
def WFF.shiftOptIter : (n : ℕ) → (n ≠ 0 → ModalSys.Four = true) → {Γ : Ctx} → Γ.SlotsFrom 0 →
    {y : VarSymb} → {X : VarType} → Γ.boxIn.wit y = some X → WFF σ (Γ.boxIn.optIn y) 0 →
      WFF σ ((Ctx.boxIter (n + 1) Γ).optIn (VarSymb.keepIter n y)) 0
  | 0, _, _, _, _, _, _, ψ => ψ
  | n + 1, hF, Γ, hs, y, X, hy, ψ =>
      WFF.shiftOptIter n (fun _ => hF (Nat.succ_ne_zero n)) (Γ := Γ.boxIn) hs.boxIn
        (y := .step y .keep) ((Ctx.shifts_boxIn_boxIn (hF (Nat.succ_ne_zero n)) Γ).wit y X hy)
        (WFF.shift ((Ctx.shifts_boxIn_boxIn (hF (Nat.succ_ne_zero n)) Γ).optIn hy)
          (hs.boxIn.optIn y) ψ)

/-- ⭐**`◇⁰_y ψ` read `n` views further in** is `◇⁰_{y.keepⁿ}` of `ψ` moved in. -/
theorem WFF.shiftIter_optx (hO : ModalSys.Opt = true) : ∀ (n : ℕ)
    (h4 : n ≠ 0 → ModalSys.Four = true) {Γ : Ctx} (hs : Γ.SlotsFrom 0) {y : VarSymb}
    {X : VarType} (hy : Γ.boxIn.wit y = some X) (ψ : WFF σ (Γ.boxIn.optIn y) 0)
    (P : ∃ X, Γ.boxIn.wit y = some X)
    (P' : ∃ X, (Ctx.boxIter (n + 1) Γ).wit (VarSymb.keepIter n y) = some X),
    WFF.shiftIter n h4 hs (WFF.optx hO .arrow y P ψ) =
      WFF.optx hO .arrow (VarSymb.keepIter n y) P' (WFF.shiftOptIter n h4 hs hy ψ)
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, h4, _, hs, _, _, hy, _, _, P' =>
      WFF.shiftIter_optx hO n (fun _ => h4 (Nat.succ_ne_zero n)) hs.boxIn
        ((Ctx.shifts_boxIn_boxIn (h4 (Nat.succ_ne_zero n)) _).wit _ _ hy) _ _ P'

/-- ⭐**A fold's body moved in is the `◇` body moved in**, weakened into the `◇⁰` view. -/
theorem WFF.shiftOptIter_mono (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) :
    ∀ (n : ℕ) (h4 : n ≠ 0 → ModalSys.Four = true) {Γ : Ctx} (hs : Γ.SlotsFrom 0)
    {x : VarSymb} {X : VarType} (_hX : Γ.ref x = some (.VTypeDia X))
    (hy : Γ.boxIn.wit x = some X) (l : (Γ.diaIn x).Le (Γ.boxIn.optIn x))
    (ln : ((Ctx.boxIter n Γ).diaIn (VarSymb.keepIter n x)).Le
      ((Ctx.boxIter (n + 1) Γ).optIn (VarSymb.keepIter n x)))
    (θ : WFF σ (Γ.diaIn x) 0),
    WFF.shiftOptIter n h4 hs hy (WFF.mono l θ) = WFF.mono ln (WFF.shiftDiaIter n h4 hs θ)
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, h4, Γ, hs, x, _, hX, hy, l, ln, θ => by
      have hF := h4 (Nat.succ_ne_zero n)
      have hX' := Ctx.ref_keep_of' hF hX VarType.keepable_dia
      exact (congrArg (WFF.shiftOptIter n (fun _ => hF) hs.boxIn
        ((Ctx.shifts_boxIn_boxIn hF Γ).wit x _ hy))
        (WFF.shift_mono (Ctx.shifts_diaIn_keep hF Γ x) ((Ctx.shifts_boxIn_boxIn hF Γ).optIn hy) l
          (Ctx.le_diaIn_boxIn_optIn hO hX' hk) (hs.diaIn x) (hs.boxIn.optIn x) θ)).trans
        (WFF.shiftOptIter_mono hO hk n (fun _ => hF) hs.boxIn hX' _
          (Ctx.le_diaIn_boxIn_optIn hO hX' hk) ln _)

end V12M
