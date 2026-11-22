import QML.QML_v12m_GK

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

/-! ## Views and keeps, iterated -/

/-- The `□` view taken `n` times, innermost first. -/
def Ctx.boxIter : ℕ → Ctx → Ctx
  | 0, Γ => Γ
  | n + 1, Γ => Ctx.boxIter n Γ.boxIn

theorem Ctx.Le.boxIter : ∀ (n : ℕ) {Γ Γ' : Ctx}, Γ.Le Γ' →
    (Ctx.boxIter n Γ).Le (Ctx.boxIter n Γ')
  | 0, _, _, h => h
  | n + 1, _, _, h => Ctx.Le.boxIter n h.boxIn

/-- `keep` taken `n` times: where an address of a world is read `n` proper steps on. -/
def VarSymb.keepIter : ℕ → VarSymb → VarSymb
  | 0, v => v
  | n + 1, v => VarSymb.keepIter n (.step v .keep)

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

end V12M
