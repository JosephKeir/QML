import QML.QML_v14_CraigBase

/-!
# QML v14 — Craig interpolation for tree sequents

Plan §7.2i.  The interpolant of a split `Δ₁ ; Θ₁ | Δ₂ ; Θ₂` of a sequent on `C`'s tree is **one
formula** `χ` at the *reading context* `C.atF f`: `C`'s tree with the focus at `f`, the end
sequent's focus (`Itp`).  It is derivable on the right of the first part and on the left of the
second, and uses only relation symbols of both.

Every hypothesis it uses is read at `f` by a chain of `goto`s (`readAt`): the derivation keeps
every right hypothesis at a place reached from `f`, and every left one too unless it is a trivial
equation (`Good`), which only reflexivity and replacement put elsewhere.  Rules that grow the tree
wrap the whole interpolant (`ν_m`, `◇⁰`, a quantifier over a nested `@`-type), so nothing is
lowered or selected (V13's multiformulas, `Piece` and `LocalB` are not needed).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The reading context and the interpolant -/

/-- ⭐**The reading context**: the tree of `C`, the focus at `f`. -/
def Ctx.atF (C : Ctx) (f : Pos) (hf : C.tree.Has f) : Ctx where
  toView := C.toView.at f hf
  thawed := C.thawed

theorem Ctx.atF_in (C : Ctx) (f : Pos) (hf : C.tree.Has f) : (C.atF f hf).In C :=
  ⟨Tree.Le.refl _, rfl⟩

theorem HypsIn.append {A B : List (Hyp σ)} {C : Ctx} (hA : HypsIn A C) (hB : HypsIn B C) :
    HypsIn (A ++ B) C := fun y hy => (List.mem_append.mp hy).elim (hA y) (hB y)

theorem HypsIn.app_left {A B : List (Hyp σ)} {C : Ctx} (h : HypsIn (A ++ B) C) : HypsIn A C :=
  fun y hy => h y (List.mem_append_left _ hy)

theorem HypsIn.app_right {A B : List (Hyp σ)} {C : Ctx} (h : HypsIn (A ++ B) C) : HypsIn B C :=
  fun y hy => h y (List.mem_append_right _ hy)

/-- ⭐⭐**An interpolant of a split** `Δ₁ ; Θ₁ | Δ₂ ; Θ₂` on `C`'s tree: a formula at the reading
    context, derivable on the right of the first part and on the left of the second, using only
    relation symbols of both. -/
structure Itp (C : Ctx) (f : Pos) (hf : C.tree.Has f) (Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ))
    (χ : WFF σ (C.atF f hf)) : Type where
  right : Der.Raw σ true C Δ₁ (⟨_, χ⟩ :: Θ₁)
  left : Der.Raw σ true C (⟨_, χ⟩ :: Δ₂) Θ₂
  occ : ∀ r, χ.Occ r → Hyps.Occ r (Δ₁ ++ Θ₁) ∧ Hyps.Occ r (Δ₂ ++ Θ₂)

/-- ⭐**Craig's statement for a sequent**: every split of it, on the tree, has an interpolant. -/
def CraigStmt (C : Ctx) (f : Pos) (hf : C.tree.Has f) (Δ Θ : List (Hyp σ)) : Type :=
  ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ → HypsIn (Δ₁ ++ Θ₁) C →
    HypsIn (Δ₂ ++ Θ₂) C → Σ χ, Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ

variable {C : Ctx} {f : Pos} {hf : C.tree.Has f}

/-- Which part a hypothesis of a joined list lies in, decided. -/
def memApp {x : Hyp σ} {L₁ L₂ : List (Hyp σ)} (h : x ∈ L₁ ++ L₂) : PSum (x ∈ L₁) (x ∈ L₂) :=
  if h₁ : x ∈ L₁ then .inl h₁ else .inr ((List.mem_append.mp h).resolve_left h₁)

/-! ## Moving across by negation -/

/-- ⭐**The swap**: an interpolant of the swapped split, negated. -/
def Itp.swap {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} {χ : WFF σ (C.atF f hf)}
    (I : Itp C f hf Δ₂ Θ₂ Δ₁ Θ₁ χ) (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) :
    Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ.neg := by
  have hR := Ctx.atF_in C f hf
  refine ⟨?_, ?_, fun r ho => ?_⟩
  · have d := I.left
    have d' := Der.Raw.wknD (Θ' := ⟨_, (.bot : WFF σ (C.atF f hf))⟩ :: ⟨_, χ.neg⟩ :: Θ₁) d
      (List.Subset.refl _) (fun y hy => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
      (h₁.app_left.cons hR) ((h₁.app_right.cons hR).cons hR)
    exact .impR List.mem_cons_self d'
  · have d := I.right
    have hΔ : HypsIn (⟨_, χ.neg⟩ :: Δ₂) C := h₂.app_left.cons hR
    have d₁ := Der.Raw.wknD (Δ' := ⟨_, χ.neg⟩ :: Δ₂) (Θ' := ⟨_, χ⟩ :: Θ₂) d
      (List.subset_cons_self _ _) (List.Subset.refl _) hΔ (h₂.app_right.cons hR)
    exact .impL List.mem_cons_self d₁ (.botL List.mem_cons_self)
  · rcases ho with ho | ho
    · exact (I.occ r ho).symm
    · exact ho.elim

/-! ## The generic cases: rules that keep the tree -/

/-- The new hypotheses' symbols, in the part with the old. -/
theorem occ_app {A B Δ₁ Θ₁ : List (Hyp σ)}
    (occ : ∀ r, Hyps.Occ r (A ++ B) → Hyps.Occ r (Δ₁ ++ Θ₁)) :
    ∀ r, Hyps.Occ r (A ++ Δ₁ ++ (B ++ Θ₁)) → Hyps.Occ r (Δ₁ ++ Θ₁) := by
  rintro r ⟨y, hy, ho⟩
  simp only [List.mem_append] at hy
  rcases hy with (hy | hy) | hy | hy
  · exact occ r ⟨y, List.mem_append_left _ hy, ho⟩
  · exact ⟨y, List.mem_append_left _ hy, ho⟩
  · exact occ r ⟨y, List.mem_append_right _ hy, ho⟩
  · exact ⟨y, List.mem_append_right _ hy, ho⟩

theorem sub_comm {Δ Δ₁ Δ₂ : List (Hyp σ)} (s : Δ ⊆ Δ₁ ++ Δ₂) : Δ ⊆ Δ₂ ++ Δ₁ :=
  fun _ hy => List.mem_append.mpr (List.mem_append.mp (s hy)).symm

theorem sub_left {A Δ Δ₁ Δ₂ : List (Hyp σ)} (s : Δ ⊆ Δ₁ ++ Δ₂) : A ++ Δ ⊆ A ++ Δ₁ ++ Δ₂ :=
  fun y hy => by
    have := @s y
    simp only [List.mem_append] at hy this ⊢
    rcases hy with hy | hy
    · exact .inl (.inl hy)
    · rcases this hy with h | h
      · exact .inl (.inr h)
      · exact .inr h

/-- The interpolant's formula moves past the new right hypotheses. -/
def wkn_mid {Δ B Θ : List (Hyp σ)} {x : Hyp σ} (hx : x.1.In C) (hΔ : HypsIn Δ C)
    (hBΘ : HypsIn (B ++ Θ) C) (d : Der.Raw σ true C Δ (x :: (B ++ Θ))) :
    Der.Raw σ true C Δ (B ++ x :: Θ) :=
  Der.Raw.wknD d (List.Subset.refl _)
    (fun y hy => by
      simp only [List.mem_cons, List.mem_append] at hy ⊢
      rcases hy with rfl | hy | hy
      · exact .inr (.inl rfl)
      · exact .inl hy
      · exact .inr (.inr hy))
    hΔ (fun y hy => by
      simp only [List.mem_cons, List.mem_append] at hy
      rcases hy with hy | rfl | hy
      · exact hBΘ y (List.mem_append_left _ hy)
      · exact hx
      · exact hBΘ y (List.mem_append_right _ hy))

/-- ⭐**A one-premise rule, its principal formulas in the first part.** -/
def CraigStmt.one₁ {Δ Θ A B Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}
    (ih : CraigStmt C f hf (A ++ Δ) (B ++ Θ))
    (sΔ : Δ ⊆ Δ₁ ++ Δ₂) (sΘ : Θ ⊆ Θ₁ ++ Θ₂) (h₁ : HypsIn (Δ₁ ++ Θ₁) C)
    (h₂ : HypsIn (Δ₂ ++ Θ₂) C) (on : HypsIn (A ++ B) C)
    (occ : ∀ r, Hyps.Occ r (A ++ B) → Hyps.Occ r (Δ₁ ++ Θ₁))
    (R : ∀ {Θ'}, Θ₁ ⊆ Θ' → HypsIn Θ' C → Der.Raw σ true C (A ++ Δ₁) (B ++ Θ') →
      Der.Raw σ true C Δ₁ Θ') :
    Σ χ, Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ := by
  have hA : HypsIn (A ++ Δ₁) C := on.app_left.append h₁.app_left
  have hB : HypsIn (B ++ Θ₁) C := on.app_right.append h₁.app_right
  have hR := Ctx.atF_in C f hf
  obtain ⟨χ, I⟩ := ih (A ++ Δ₁) (B ++ Θ₁) Δ₂ Θ₂ (sub_left sΔ) (sub_left sΘ) (hA.append hB) h₂
  have d := I.right
  have d' := wkn_mid hR hA hB d
  exact ⟨χ, R (List.subset_cons_self _ _) (h₁.app_right.cons hR) d', I.left,
    fun r ho => ⟨occ_app occ r (I.occ r ho).1, (I.occ r ho).2⟩⟩

/-- ⭐**A two-premise rule, its principal formula in the first part**: the interpolants'
    disjunction. -/
def CraigStmt.two₁ {Δ Θ A₁ B₁ A₂ B₂ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}
    (ih₁ : CraigStmt C f hf (A₁ ++ Δ) (B₁ ++ Θ)) (ih₂ : CraigStmt C f hf (A₂ ++ Δ) (B₂ ++ Θ))
    (sΔ : Δ ⊆ Δ₁ ++ Δ₂) (sΘ : Θ ⊆ Θ₁ ++ Θ₂) (h₁ : HypsIn (Δ₁ ++ Θ₁) C)
    (h₂ : HypsIn (Δ₂ ++ Θ₂) C) (on₁ : HypsIn (A₁ ++ B₁) C) (on₂ : HypsIn (A₂ ++ B₂) C)
    (occ₁ : ∀ r, Hyps.Occ r (A₁ ++ B₁) → Hyps.Occ r (Δ₁ ++ Θ₁))
    (occ₂ : ∀ r, Hyps.Occ r (A₂ ++ B₂) → Hyps.Occ r (Δ₁ ++ Θ₁))
    (R : ∀ {Θ'}, Θ₁ ⊆ Θ' → HypsIn Θ' C → Der.Raw σ true C (A₁ ++ Δ₁) (B₁ ++ Θ') →
      Der.Raw σ true C (A₂ ++ Δ₁) (B₂ ++ Θ') → Der.Raw σ true C Δ₁ Θ') :
    Σ χ, Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ := by
  have hA₁ : HypsIn (A₁ ++ Δ₁) C := on₁.app_left.append h₁.app_left
  have hB₁ : HypsIn (B₁ ++ Θ₁) C := on₁.app_right.append h₁.app_right
  have hA₂ : HypsIn (A₂ ++ Δ₁) C := on₂.app_left.append h₁.app_left
  have hB₂ : HypsIn (B₂ ++ Θ₁) C := on₂.app_right.append h₁.app_right
  have hR := Ctx.atF_in C f hf
  obtain ⟨χ₁, I₁⟩ := ih₁ (A₁ ++ Δ₁) (B₁ ++ Θ₁) Δ₂ Θ₂ (sub_left sΔ) (sub_left sΘ)
    (hA₁.append hB₁) h₂
  obtain ⟨χ₂, I₂⟩ := ih₂ (A₂ ++ Δ₁) (B₂ ++ Θ₁) Δ₂ Θ₂ (sub_left sΔ) (sub_left sΘ)
    (hA₂.append hB₂) h₂
  -- the first part: `χ₁ ∨ χ₂` on the right, both disjuncts kept
  let Θ' : List (Hyp σ) := ⟨_, χ₁⟩ :: ⟨_, χ₂⟩ :: ⟨_, χ₁.or χ₂⟩ :: Θ₁
  have hΘ' : HypsIn Θ' C := ((h₁.app_right.cons hR).cons hR).cons hR
  have s₁ : ∀ {B}, B ++ ⟨_, χ₁⟩ :: Θ₁ ⊆ B ++ Θ' := fun {B} y hy => by
    simp only [Θ', List.mem_cons, List.mem_append] at hy ⊢
    rcases hy with hy | rfl | hy
    · exact .inl hy
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (.inr hy)))
  have s₂ : ∀ {B}, B ++ ⟨_, χ₂⟩ :: Θ₁ ⊆ B ++ Θ' := fun {B} y hy => by
    simp only [Θ', List.mem_cons, List.mem_append] at hy ⊢
    rcases hy with hy | rfl | hy
    · exact .inl hy
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inr hy)))
  have d₁ := I₁.right
  have d₁ := wkn_mid hR hA₁ hB₁ d₁
  have d₁ := Der.Raw.wknD d₁ (List.Subset.refl _) s₁ hA₁ (on₁.app_right.append hΘ')
  have d₂ := I₂.right
  have d₂ := wkn_mid hR hA₂ hB₂ d₂
  have d₂ := Der.Raw.wknD d₂ (List.Subset.refl _) s₂ hA₂ (on₂.app_right.append hΘ')
  have d := R (fun y hy => by simp only [Θ', List.mem_cons]; exact .inr (.inr (.inr hy))) hΘ' d₁ d₂
  have l₁ := I₁.left
  have l₂ := I₂.left
  have hl : HypsIn (⟨_, χ₁.or χ₂⟩ :: Δ₂) C := h₂.app_left.cons hR
  have l₁ := Der.Raw.wknD (Δ' := ⟨_, χ₁⟩ :: ⟨_, χ₁.or χ₂⟩ :: Δ₂) l₁
    (List.cons_subset_cons _ (List.subset_cons_self _ _)) (List.Subset.refl _)
    (hl.cons hR) h₂.app_right
  have l₂ := Der.Raw.wknD (Δ' := ⟨_, χ₂⟩ :: ⟨_, χ₁.or χ₂⟩ :: Δ₂) l₂
    (List.cons_subset_cons _ (List.subset_cons_self _ _)) (List.Subset.refl _)
    (hl.cons hR) h₂.app_right
  refine ⟨χ₁.or χ₂, .orR List.mem_cons_self d, .orL List.mem_cons_self l₁ l₂,
    fun r ho => ?_⟩
  rcases ho with ho | ho
  · exact ⟨occ_app occ₁ r (I₁.occ r ho).1, (I₁.occ r ho).2⟩
  · exact ⟨occ_app occ₂ r (I₂.occ r ho).1, (I₂.occ r ho).2⟩

/-- ⭐**A one-premise rule**: its principal formulas where `P` says, in one part or the other. -/
def CraigStmt.one {Δ Θ A B : List (Hyp σ)} (P : List (Hyp σ) → List (Hyp σ) → Prop)
    (hP : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ →
      PSum (P Δ₁ Θ₁) (P Δ₂ Θ₂))
    (ih : CraigStmt C f hf (A ++ Δ) (B ++ Θ))
    (on : ∀ {Δ' Θ'}, P Δ' Θ' → HypsIn (Δ' ++ Θ') C → HypsIn (A ++ B) C)
    (occ : ∀ {Δ' Θ'}, P Δ' Θ' → ∀ r, Hyps.Occ r (A ++ B) → Hyps.Occ r (Δ' ++ Θ'))
    (R : ∀ {Δ' Θ' Θ''}, P Δ' Θ' → HypsIn Δ' C → Θ' ⊆ Θ'' → HypsIn Θ'' C →
      Der.Raw σ true C (A ++ Δ') (B ++ Θ'') → Der.Raw σ true C Δ' Θ'') :
    CraigStmt C f hf Δ Θ := by
  have key : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), P Δ₁ Θ₁ → Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ →
      HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C → Σ χ, Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ :=
    fun _ _ _ _ hp sΔ sΘ h₁ h₂ =>
      one₁ ih sΔ sΘ h₁ h₂ (on hp h₁) (occ hp) fun hs hΘ d => R hp h₁.app_left hs hΘ d
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases hP _ _ _ _ sΔ sΘ with hp | hp
  · exact key _ _ _ _ hp sΔ sΘ h₁ h₂
  · obtain ⟨χ, I⟩ := key _ _ _ _ hp (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₁ h₂⟩

/-- ⭐**A two-premise rule**: its principal formula where `P` says, in one part or the other. -/
def CraigStmt.two {Δ Θ A₁ B₁ A₂ B₂ : List (Hyp σ)} (P : List (Hyp σ) → List (Hyp σ) → Prop)
    (hP : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ →
      PSum (P Δ₁ Θ₁) (P Δ₂ Θ₂))
    (ih₁ : CraigStmt C f hf (A₁ ++ Δ) (B₁ ++ Θ)) (ih₂ : CraigStmt C f hf (A₂ ++ Δ) (B₂ ++ Θ))
    (on : ∀ {Δ' Θ'}, P Δ' Θ' → HypsIn (Δ' ++ Θ') C → HypsIn (A₁ ++ B₁ ++ (A₂ ++ B₂)) C)
    (occ : ∀ {Δ' Θ'}, P Δ' Θ' → ∀ r, Hyps.Occ r (A₁ ++ B₁ ++ (A₂ ++ B₂)) →
      Hyps.Occ r (Δ' ++ Θ'))
    (R : ∀ {Δ' Θ' Θ''}, P Δ' Θ' → HypsIn Δ' C → Θ' ⊆ Θ'' → HypsIn Θ'' C →
      Der.Raw σ true C (A₁ ++ Δ') (B₁ ++ Θ'') → Der.Raw σ true C (A₂ ++ Δ') (B₂ ++ Θ'') →
      Der.Raw σ true C Δ' Θ'') :
    CraigStmt C f hf Δ Θ := by
  have key : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), P Δ₁ Θ₁ → Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ →
      HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C → Σ χ, Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ :=
    fun _ _ _ _ hp sΔ sΘ h₁ h₂ =>
      two₁ ih₁ ih₂ sΔ sΘ h₁ h₂ (on hp h₁).app_left (on hp h₁).app_right
        (fun r ⟨y, hy, ho⟩ => occ hp r ⟨y, List.mem_append_left _ hy, ho⟩)
        (fun r ⟨y, hy, ho⟩ => occ hp r ⟨y, List.mem_append_right _ hy, ho⟩)
        fun hs hΘ d₁ d₂ => R hp h₁.app_left hs hΘ d₁ d₂
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases hP _ _ _ _ sΔ sΘ with hp | hp
  · exact key _ _ _ _ hp sΔ sΘ h₁ h₂
  · obtain ⟨χ, I⟩ := key _ _ _ _ hp (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₁ h₂⟩

/-! ## Reading a hypothesis at the reading context -/

/-- A formula moved along an equation of contexts, as a hypothesis, is the same hypothesis. -/
theorem Hyp.cast_eq {Γ Γ' : Ctx} (e : Γ' = Γ) (φ : WFF σ Γ) :
    (⟨Γ', cast (congrArg (WFF σ) e.symm) φ⟩ : Hyp σ) = ⟨Γ, φ⟩ := by
  subst e; rfl

theorem WFF.occ_cast (r : σ.RelSyms) {Γ Γ' : Ctx} (e : Γ = Γ') (φ : WFF σ Γ) :
    (cast (congrArg (WFF σ) e) φ).Occ r ↔ φ.Occ r := by
  subst e; rfl

/-- ⭐**A hypothesis read at the reading context**: its reading on the tree, at the end of a chain
    of moves from `f` to its place. -/
def Hyp.readAt (x : Hyp σ) (hx : x.1.In C) (ts : List Pos) (h : C.tree.Path f ts)
    (e : Tree.Path.last f ts = x.1.focus) : WFF σ (C.atF f hf) :=
  WFF.gotos (Γ := C.atF f hf) ts h
    (cast (congrArg (WFF σ) (Ctx.gotos_eq_on (R := C.atF f hf) (C := C) rfl rfl hx ts h e).symm)
      (x.on C hx).2)

theorem Hyp.readAt_hyp (x : Hyp σ) (hx : x.1.In C) (ts : List Pos) (h : C.tree.Path f ts)
    (e : Tree.Path.last f ts = x.1.focus) :
    (⟨(C.atF f hf).gotos ts h, cast (congrArg (WFF σ)
      (Ctx.gotos_eq_on (R := C.atF f hf) (C := C) rfl rfl hx ts h e).symm) (x.on C hx).2⟩ : Hyp σ) =
      x.on C hx :=
  Hyp.cast_eq (Ctx.gotos_eq_on (R := C.atF f hf) (C := C) rfl rfl hx ts h e) _

theorem Hyp.occ_readAt (r : σ.RelSyms) (x : Hyp σ) (hx : x.1.In C) (ts : List Pos)
    (h : C.tree.Path f ts) (e : Tree.Path.last f ts = x.1.focus) :
    (x.readAt (hf := hf) hx ts h e).Occ r ↔ x.2.Occ r :=
  (WFF.occ_gotos r (Γ := C.atF f hf) ts h _).trans ((WFF.occ_cast r
    (Ctx.gotos_eq_on (R := C.atF f hf) (C := C) rfl rfl hx ts h e).symm _).trans
    (WFF.occ_wk r (Ctx.inc_on hx) x.2))

namespace Der.Raw

/-- ⭐**A reading on the right**, from the hypothesis it reads. -/
def readR {k : Bool} {Δ Θ : List (Hyp σ)} {x : Hyp σ} (hx : x.1.In C) (ts : List Pos)
    (h : C.tree.Path f ts) (e : Tree.Path.last f ts = x.1.focus) (hΔ : HypsIn Δ C)
    (hΘ : HypsIn Θ C)
    (d : Der.Raw σ k C Δ (x.on C hx :: ⟨_, x.readAt (hf := hf) hx ts h e⟩ :: Θ)) :
    Der.Raw σ k C Δ (⟨C.atF f hf, x.readAt (hf := hf) hx ts h e⟩ :: Θ) := by
  have hR := Ctx.atF_in C f hf
  refine gotosR (Γ := C.atF f hf) ts h _ List.mem_cons_self hΔ (hΘ.cons hR) ?_ ?_
  · rw [Ctx.gotos_eq_on (R := C.atF f hf) (C := C) rfl rfl hx ts h e]; exact Ctx.on_in _ _ hx
  · rw [Hyp.readAt_hyp x hx ts h e]; exact d

/-- ⭐**A reading on the left**, used as the hypothesis it reads. -/
def readL {k : Bool} {Δ Θ : List (Hyp σ)} {x : Hyp σ} (hx : x.1.In C) (ts : List Pos)
    (h : C.tree.Path f ts) (e : Tree.Path.last f ts = x.1.focus) (hΔ : HypsIn Δ C)
    (hΘ : HypsIn Θ C)
    (d : Der.Raw σ k C (x.on C hx :: ⟨_, x.readAt (hf := hf) hx ts h e⟩ :: Δ) Θ) :
    Der.Raw σ k C (⟨C.atF f hf, x.readAt (hf := hf) hx ts h e⟩ :: Δ) Θ := by
  have hR := Ctx.atF_in C f hf
  refine gotosL (Γ := C.atF f hf) ts h _ List.mem_cons_self (hΔ.cons hR) hΘ ?_ ?_
  · rw [Ctx.gotos_eq_on (R := C.atF f hf) (C := C) rfl rfl hx ts h e]; exact Ctx.on_in _ _ hx
  · rw [Hyp.readAt_hyp x hx ts h e]; exact d

/-- ⭐**A hypothesis's reading, used in its place**, by a cut. -/
def useOn {Δ Θ : List (Hyp σ)} {x : Hyp σ} (hx : x.1.In C) (hm : x ∈ Δ)
    (d : Der.Raw σ true C (x.on C hx :: Δ) Θ) : Der.Raw σ true C Δ Θ := by
  have d₁ := idSameD (k := true) _ (Nat.lt_succ_self _) (Hyp.same_on x hx).symm hm
    (List.mem_cons_self (a := x.on C hx) (l := Θ))
  exact .cut rfl hx d₁ d

end Der.Raw

/-! ## Axioms -/

/-- The empty interpolant on the right: the first part derives itself. -/
def Itp.bot {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d : Der.Raw σ true C Δ₁ Θ₁) (h₁ : HypsIn (Δ₁ ++ Θ₁) C)
    :
    Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ .bot :=
  ⟨Der.Raw.wknD d (List.Subset.refl _) (List.subset_cons_self _ _) h₁.app_left
    (h₁.app_right.cons (Ctx.atF_in C f hf)), .botL List.mem_cons_self, fun _ h => h.elim⟩

/-- The empty interpolant on the left: the second part derives itself. -/
def Itp.top {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d : Der.Raw σ true C Δ₂ Θ₂) (h₂ : HypsIn (Δ₂ ++ Θ₂) C)
    :
    Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ .top :=
  ⟨.topR List.mem_cons_self, Der.Raw.wknD d (List.subset_cons_self _ _) (List.Subset.refl _)
    (h₂.app_left.cons (Ctx.atF_in C f hf)) h₂.app_right, fun _ h => h.elim⟩

/-- ⭐**The axiom across the parts**: the left atom, read at `f`, is the interpolant. -/
def Itp.axCross {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} {x y : Hyp σ} (hx : x ∈ Δ₁) (hy : y ∈ Θ₂)
    (e : Hyp.Same C x y) (hr : C.tree.ReachD f y.1.focus) (h₁ : HypsIn (Δ₁ ++ Θ₁) C)
    (h₂ : HypsIn (Δ₂ ++ Θ₂) C) : Σ χ, Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ := by
  have hR := Ctx.atF_in C f hf
  have hfx : x.1.focus = y.1.focus := by
    have := congrArg (fun z : Hyp σ => z.1.focus) e.eq
    exact this
  obtain ⟨ts, h, el⟩ := hr
  have el' : Tree.Path.last f ts = x.1.focus := el.trans hfx.symm
  have hxo := Ctx.on_in _ _ e.hx
  refine ⟨x.readAt (hf := hf) e.hx ts h el', ?_, ?_, fun r ho => ?_⟩
  · refine Der.Raw.readR e.hx ts h el' h₁.app_left (h₁.app_right) ?_
    exact Der.Raw.idSameD _ (Nat.lt_succ_self _) (Hyp.same_on x e.hx).symm hx List.mem_cons_self
  · refine Der.Raw.readL e.hx ts h el' h₂.app_left h₂.app_right ?_
    exact Der.Raw.idSameD _ (Nat.lt_succ_self _) ((Hyp.same_on x e.hx).trans e) List.mem_cons_self
      hy
  · have ho' := (Hyp.occ_readAt r x e.hx ts h el').mp ho
    refine ⟨⟨x, List.mem_append_left _ hx, ho'⟩, ⟨y, List.mem_append_right _ hy, ?_⟩⟩
    have hxy := congrArg (fun z : Hyp σ => z.2.Occ r) e.eq
    simp only at hxy
    rw [← WFF.occ_wk r (Ctx.inc_on e.hy), ← hxy, WFF.occ_wk]
    exact ho'

/-- ⭐**Axioms.** -/
def CraigStmt.ax {Δ Θ : List (Hyp σ)} {x y : Hyp σ} (hat : x.2.IsAtom) (hl : x ∈ Δ)
    (hr : y ∈ Θ) (e : Hyp.Same C x y) (hre : C.tree.ReachD f y.1.focus) :
    CraigStmt C f hf Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases memApp (sΔ hl) with hx | hx <;>
    rcases memApp (sΘ hr) with hy | hy
  · exact ⟨_, Itp.bot (.ax hat hx hy e) h₁⟩
  · exact Itp.axCross hx hy e hre h₁ h₂
  · obtain ⟨χ, I⟩ := Itp.axCross (Δ₁ := Δ₂) (Θ₁ := Θ₂) (Δ₂ := Δ₁) (Θ₂ := Θ₁) hx hy e hre h₂ h₁
    exact ⟨_, I.swap h₁ h₂⟩
  · exact ⟨_, Itp.top (.ax hat hx hy e) h₂⟩

def CraigStmt.botL {Δ Θ : List (Hyp σ)} {Γ : Ctx} (hl : ⟨Γ, (.bot : WFF σ Γ)⟩ ∈ Δ) :
    CraigStmt C f hf Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ _ h₁ h₂
  rcases memApp (sΔ hl) with hx | hx
  · exact ⟨_, Itp.bot (.botL hx) h₁⟩
  · exact ⟨_, Itp.top (.botL hx) h₂⟩

def CraigStmt.topR {Δ Θ : List (Hyp σ)} {Γ : Ctx} (hr : ⟨Γ, (.top : WFF σ Γ)⟩ ∈ Θ) :
    CraigStmt C f hf Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ _ sΘ h₁ h₂
  rcases memApp (sΘ hr) with hx | hx
  · exact ⟨_, Itp.bot (.topR hx) h₁⟩
  · exact ⟨_, Itp.top (.topR hx) h₂⟩

/-! ## Rules that keep the tree -/

/-- A principal formula on the left lies in one part or the other. -/
def splitL {Δ Θ : List (Hyp σ)} {x : Hyp σ} (hx : x ∈ Δ) :
    ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ → PSum (x ∈ Δ₁) (x ∈ Δ₂) :=
  fun _ _ _ _ sΔ _ => memApp (sΔ hx)

/-- A principal formula on the right lies in one part or the other. -/
def splitR {Δ Θ : List (Hyp σ)} {x : Hyp σ} (hx : x ∈ Θ) :
    ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ → PSum (x ∈ Θ₁) (x ∈ Θ₂) :=
  fun _ _ _ _ _ sΘ => memApp (sΘ hx)

theorem occL {Δ' Θ' : List (Hyp σ)} {x : Hyp σ} {r : σ.RelSyms} (hx : x ∈ Δ') (h : x.2.Occ r) :
    Hyps.Occ r (Δ' ++ Θ') := ⟨x, List.mem_append_left _ hx, h⟩

theorem occR {Δ' Θ' : List (Hyp σ)} {x : Hyp σ} {r : σ.RelSyms} (hx : x ∈ Θ') (h : x.2.Occ r) :
    Hyps.Occ r (Δ' ++ Θ') := ⟨x, List.mem_append_right _ hx, h⟩

theorem inL {Δ' Θ' : List (Hyp σ)} {x : Hyp σ} (hx : x ∈ Δ') (h : HypsIn (Δ' ++ Θ') C) :
    x.1.In C := h x (List.mem_append_left _ hx)

theorem inR {Δ' Θ' : List (Hyp σ)} {x : Hyp σ} (hx : x ∈ Θ') (h : HypsIn (Δ' ++ Θ') C) :
    x.1.In C := h x (List.mem_append_right _ hx)

/-- Every new hypothesis is at a place of the tree. -/
theorem in_all {A : List (Hyp σ)} {Γ : Ctx} (hΓ : Γ.In C) (h : ∀ y ∈ A, y.1 = Γ) : HypsIn A C :=
  fun y hy => h y hy ▸ hΓ

/-- A reading has the symbols of what it reads. -/
theorem Hyp.Reads.occ {x : Hyp σ} {Γ : Ctx} {φ : WFF σ Γ} (r : Hyp.Reads C x ⟨Γ, φ⟩)
    (s : σ.RelSyms) : φ.Occ s ↔ x.2.Occ s := by
  rw [← show (x.on C r.hx).2.Occ s = φ.Occ s from congrArg (fun z : Hyp σ => z.2.Occ s) r.eq]
  exact WFF.occ_wk s (Ctx.inc_on r.hx) x.2

/-- A reading is at the place of what it reads. -/
theorem Hyp.Reads.focus {x : Hyp σ} {Γ : Ctx} {φ : WFF σ Γ} (r : Hyp.Reads C x ⟨Γ, φ⟩) :
    Γ.focus = x.1.focus := (congrArg (fun z : Hyp σ => z.1.focus) r.eq).symm

def CraigStmt.andL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.and ψ⟩ ∈ Δ)
    (ih : CraigStmt C f hf (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Δ) Θ) : CraigStmt C f hf Δ Θ :=
  one (A := [⟨Γ, φ⟩, ⟨Γ, ψ⟩]) (B := []) _ (splitL h) ih
    (fun hp hh => in_all (inL hp hh) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · exact occL hp (Or.inl ho)
      · exact occL hp (Or.inr ho))
    fun hp _ _ _ d => .andL hp d

def CraigStmt.andR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.and ψ⟩ ∈ Θ)
    (ih₁ : CraigStmt C f hf Δ (⟨Γ, φ⟩ :: Θ)) (ih₂ : CraigStmt C f hf Δ (⟨Γ, ψ⟩ :: Θ)) :
    CraigStmt C f hf Δ Θ :=
  two (A₁ := []) (B₁ := [⟨Γ, φ⟩]) (A₂ := []) (B₂ := [⟨Γ, ψ⟩]) _ (splitR h) ih₁ ih₂
    (fun hp hh => in_all (inR hp hh) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.nil_append, List.mem_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hy
      rcases hy with rfl | rfl
      · exact occR hp (Or.inl ho)
      · exact occR hp (Or.inr ho))
    fun hp _ hs _ d₁ d₂ => .andR (hs hp) d₁ d₂

def CraigStmt.orL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.or ψ⟩ ∈ Δ)
    (ih₁ : CraigStmt C f hf (⟨Γ, φ⟩ :: Δ) Θ) (ih₂ : CraigStmt C f hf (⟨Γ, ψ⟩ :: Δ) Θ) :
    CraigStmt C f hf Δ Θ :=
  two (A₁ := [⟨Γ, φ⟩]) (B₁ := []) (A₂ := [⟨Γ, ψ⟩]) (B₂ := []) _ (splitL h) ih₁ ih₂
    (fun hp hh => in_all (inL hp hh) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.append_nil, List.mem_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hy
      rcases hy with rfl | rfl
      · exact occL hp (Or.inl ho)
      · exact occL hp (Or.inr ho))
    fun hp _ _ _ d₁ d₂ => .orL hp d₁ d₂

def CraigStmt.orR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.or ψ⟩ ∈ Θ)
    (ih : CraigStmt C f hf Δ (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Θ)) : CraigStmt C f hf Δ Θ :=
  one (A := []) (B := [⟨Γ, φ⟩, ⟨Γ, ψ⟩]) _ (splitR h) ih
    (fun hp hh => in_all (inR hp hh) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · exact occR hp (Or.inl ho)
      · exact occR hp (Or.inr ho))
    fun hp _ hs _ d => .orR (hs hp) d

def CraigStmt.impL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.imp ψ⟩ ∈ Δ)
    (ih₁ : CraigStmt C f hf Δ (⟨Γ, φ⟩ :: Θ)) (ih₂ : CraigStmt C f hf (⟨Γ, ψ⟩ :: Δ) Θ) :
    CraigStmt C f hf Δ Θ :=
  two (A₁ := []) (B₁ := [⟨Γ, φ⟩]) (A₂ := [⟨Γ, ψ⟩]) (B₂ := []) _ (splitL h) ih₁ ih₂
    (fun hp hh => in_all (inL hp hh) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.nil_append, List.append_nil, List.mem_append, List.mem_cons,
        List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · exact occL hp (Or.inl ho)
      · exact occL hp (Or.inr ho))
    fun hp _ _ _ d₁ d₂ => .impL hp d₁ d₂

def CraigStmt.impR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.imp ψ⟩ ∈ Θ)
    (ih : CraigStmt C f hf (⟨Γ, φ⟩ :: Δ) (⟨Γ, ψ⟩ :: Θ)) : CraigStmt C f hf Δ Θ :=
  one (A := [⟨Γ, φ⟩]) (B := [⟨Γ, ψ⟩]) _ (splitR h) ih
    (fun hp hh => in_all (inR hp hh) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hy
      rcases hy with rfl | rfl
      · exact occR hp (Or.inl ho)
      · exact occR hp (Or.inr ho))
    fun hp _ hs _ d => .impR (hs hp) d

def CraigStmt.gotoL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {t : Pos} {ha : Γ.tree.Arrow Γ.focus t}
    {φ : WFF σ (Γ.goto t ha)} (h : ⟨Γ, .goto t ha φ⟩ ∈ Δ)
    (ih : CraigStmt C f hf (⟨Γ.goto t ha, φ⟩ :: Δ) Θ) : CraigStmt C f hf Δ Θ :=
  one (A := [⟨Γ.goto t ha, φ⟩]) (B := []) _ (splitL h) ih
    (fun hp hh => in_all (C := C) (Γ := Γ.goto t ha) ⟨(inL hp hh).tree, (inL hp hh).sd⟩
      (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
      subst hy
      exact occL hp ho)
    fun hp _ _ _ d => .gotoL hp d

def CraigStmt.gotoR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {t : Pos} {ha : Γ.tree.Arrow Γ.focus t}
    {φ : WFF σ (Γ.goto t ha)} (h : ⟨Γ, .goto t ha φ⟩ ∈ Θ)
    (ih : CraigStmt C f hf Δ (⟨Γ.goto t ha, φ⟩ :: Θ)) : CraigStmt C f hf Δ Θ :=
  one (A := []) (B := [⟨Γ.goto t ha, φ⟩]) _ (splitR h) ih
    (fun hp hh => in_all (C := C) (Γ := Γ.goto t ha) ⟨(inR hp hh).tree, (inR hp hh).sd⟩
      (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hy
      subst hy
      exact occR hp ho)
    fun hp _ hs _ d => .gotoR (hs hp) d

def CraigStmt.allL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {x : Hyp σ} {T : Ty}
    {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (h : x ∈ Δ)
    (r : Hyp.Reads C x ⟨Γ, .all T hT φ⟩) (t : Term σ Γ.toView T)
    (ih : CraigStmt C f hf (⟨Γ, φ.inst t⟩ :: Δ) Θ) : CraigStmt C f hf Δ Θ :=
  one (A := [⟨Γ, φ.inst t⟩]) (B := []) _ (splitL h) ih
    (fun _ _ => in_all r.in (by simp))
    (fun hp s ⟨y, hy, ho⟩ => by
      simp only [List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
      subst hy
      exact occL hp ((r.occ s).mp ((WFF.occ_inst s φ t).mp ho)))
    fun hp _ _ _ d => .allL hp r t d

def CraigStmt.exR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {x : Hyp σ} {T : Ty}
    {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (h : x ∈ Θ)
    (r : Hyp.Reads C x ⟨Γ, .ex T hT φ⟩) (t : Term σ Γ.toView T)
    (ih : CraigStmt C f hf Δ (⟨Γ, φ.inst t⟩ :: Θ)) : CraigStmt C f hf Δ Θ :=
  one (A := []) (B := [⟨Γ, φ.inst t⟩]) _ (splitR h) ih
    (fun _ _ => in_all r.in (by simp))
    (fun hp s ⟨y, hy, ho⟩ => by
      simp only [List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hy
      subst hy
      exact occR hp ((r.occ s).mp ((WFF.occ_inst s φ t).mp ho)))
    fun hp _ hs _ d => .exR (hs hp) r t d

def CraigStmt.nuL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {x : Hyp σ} {m : Pos}
    {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)} (h : x ∈ Δ)
    (r : Hyp.Reads C x ⟨Γ, .nu m hm φ⟩) {l : Pos} (ha : Γ.tree.Arrow m l)
    (ih : CraigStmt C f hf (⟨Γ, φ.move (Γ.nuE m hm ha)⟩ :: Δ) Θ) : CraigStmt C f hf Δ Θ :=
  one (A := [⟨Γ, φ.move (Γ.nuE m hm ha)⟩]) (B := []) _ (splitL h) ih
    (fun _ _ => in_all r.in (by simp))
    (fun hp s ⟨y, hy, ho⟩ => by
      simp only [List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
      subst hy
      exact occL hp ((r.occ s).mp ((WFF.occ_move s _ φ).mp ho)))
    fun hp _ _ _ d => .nuL hp r ha d

/-- Reflexivity: its equation joins the first part (it has no relation symbol). -/
def CraigStmt.refl {Δ Θ : List (Hyp σ)} {Γ : Ctx} (hx : Γ.In C)
    (t : Term σ (Γ.on C hx).toView .base)
    (ih : CraigStmt C f hf (⟨Γ.on C hx, .eq t t⟩ :: Δ) Θ) : CraigStmt C f hf Δ Θ :=
  one (A := [⟨Γ.on C hx, .eq t t⟩]) (B := []) (fun _ _ => True) (fun _ _ _ _ _ _ => .inl trivial)
    ih (fun _ _ => in_all (Ctx.on_in _ _ hx) (by simp))
    (fun _ s ⟨y, hy, ho⟩ => by
      simp only [List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
      subst hy
      exact ho.elim)
    fun _ _ _ _ d => .refl hx t d

/-! ## Replacement -/

/-- ⭐**A trivial equation**: what reflexivity puts at a place, possibly unreachable from `f`. -/
def Hyp.Triv (x : Hyp σ) : Prop := ∃ u, x.2 = .eq u u

/-- A trivial equation reads as a trivial equation. -/
theorem Hyp.Triv.reads_eq {e : Hyp σ} {Γ : Ctx} {s t : Term σ Γ.toView .base} (ht : e.Triv)
    (re : Hyp.Reads C e ⟨Γ, .eq s t⟩) : s = t := by
  obtain ⟨E, φe⟩ := e
  obtain ⟨u, hu⟩ := ht
  obtain ⟨hx, hr⟩ := re
  obtain ⟨h1, h2⟩ := Sigma.mk.inj hr
  subst h1
  have h3 := eq_of_heq h2
  change φe.wk _ = _ at h3
  rw [show φe = .eq u u from hu] at h3
  simp only [WFF.wk, WFF.move] at h3
  injection h3 with _ h4 h5
  exact h4.symm.trans h5

/-- A reading reads as what it reads. -/
theorem Hyp.Reads.on' {e y : Hyp σ} (re : Hyp.Reads C e y) : Hyp.Reads C (e.on C re.hx) y :=
  ⟨Ctx.on_in _ _ re.hx, (Hyp.on_on e re.hx (Ctx.In.refl C)).trans re.eq⟩

/-- ⭐**Replacement across the parts**: the equation in the first part, read at `f`, joins the
    second part's interpolant. -/
def Itp.replCross {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} {Γ : Ctx}
    {φ : WFF σ (Γ.bind .base Tree.WfTy.base)} (hφ : φ.IsAtom) (s t : Term σ Γ.toView .base)
    {e a : Hyp σ} (he : e ∈ Δ₁) (ha : a ∈ Δ₂) (re : Hyp.Reads C e ⟨Γ, .eq s t⟩)
    (ra : Hyp.Reads C a ⟨Γ, φ.inst s⟩) (hre : C.tree.ReachD f e.1.focus)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) {χ : WFF σ (C.atF f hf)}
    (I : Itp C f hf Δ₁ Θ₁ (⟨Γ, φ.inst t⟩ :: Δ₂) Θ₂ χ) : Σ χ, Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ := by
  have hR := Ctx.atF_in C f hf
  have hΓ : Γ.In C := re.in
  obtain ⟨ts, h, el⟩ := hre
  let ε := e.readAt (hf := hf) re.hx ts h el
  have heo := Ctx.on_in _ _ re.hx
  refine ⟨ε.and χ, ?_, ?_, fun r ho => ?_⟩
  · have hΘ : HypsIn (⟨_, ε.and χ⟩ :: Θ₁) C := h₁.app_right.cons hR
    have d₁ := Der.Raw.readR (k := true) (hf := hf) (Θ := ⟨_, ε.and χ⟩ :: Θ₁) re.hx ts h el
      h₁.app_left hΘ
      (Der.Raw.idSameD _ (Nat.lt_succ_self _) (Hyp.same_on e re.hx).symm he List.mem_cons_self)
    have d₂ := I.right
    have d₂ := Der.Raw.wknD (Θ' := ⟨_, χ⟩ :: ⟨_, ε.and χ⟩ :: Θ₁) d₂ (List.Subset.refl _)
      (List.cons_subset_cons _ (List.subset_cons_self _ _)) h₁.app_left (hΘ.cons hR)
    exact .andR List.mem_cons_self d₁ d₂
  · have l := I.left
    have hΔ : HypsIn (⟨_, ε.and χ⟩ :: Δ₂) C := h₂.app_left.cons hR
    have hΔ' : HypsIn (⟨_, ε⟩ :: ⟨_, χ⟩ :: ⟨_, ε.and χ⟩ :: Δ₂) C := (hΔ.cons hR).cons hR
    have hL : HypsIn (⟨Γ, φ.inst t⟩ :: e.on C re.hx :: ⟨_, ε⟩ :: ⟨_, χ⟩ :: ⟨_, ε.and χ⟩ ::
        Δ₂) C := (hΔ'.cons heo).cons hΓ
    have l' := Der.Raw.wknD l (fun y hy => by
      simp only [List.mem_cons] at hy ⊢
      rcases hy with rfl | rfl | hy
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inr (.inr hy)))))
      (List.Subset.refl _) hL h₂.app_right
    have ha' : a ∈ e.on C re.hx :: ⟨_, ε⟩ :: ⟨_, χ⟩ :: ⟨_, ε.and χ⟩ :: Δ₂ :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ ha)))
    have d₀ : Der.Raw σ true C (e.on C re.hx :: ⟨_, ε⟩ :: ⟨_, χ⟩ :: ⟨_, ε.and χ⟩ :: Δ₂) Θ₂ :=
      .repl hφ s t List.mem_cons_self ha' re.on' ra l'
    have d := Der.Raw.readL (Δ := ⟨_, χ⟩ :: ⟨_, ε.and χ⟩ :: Δ₂) re.hx ts h el (hΔ.cons hR)
      h₂.app_right d₀
    exact .andL List.mem_cons_self d
  · rcases ho with ho | ho
    · exact ((re.occ r).mpr ((Hyp.occ_readAt r e re.hx ts h el).mp ho)).elim
    · obtain ⟨o₁, o₂⟩ := I.occ r ho
      refine ⟨o₁, ?_⟩
      obtain ⟨y, hy, hyo⟩ := o₂
      simp only [List.cons_append, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact occL ha ((ra.occ r).mp ((WFF.occ_inst r φ s).mpr ((WFF.occ_inst r φ t).mp hyo)))
      · exact ⟨y, hy, hyo⟩

/-- ⭐**Replacement.**  The equation reached from `f`, or trivial (its reading is then the
    atom's). -/
def CraigStmt.repl {Δ Θ : List (Hyp σ)} {Γ : Ctx}
    {φ : WFF σ (Γ.bind .base Tree.WfTy.base)} (hφ : φ.IsAtom) (s t : Term σ Γ.toView .base)
    {e a : Hyp σ} (he : e ∈ Δ) (ha : a ∈ Δ) (re : Hyp.Reads C e ⟨Γ, .eq s t⟩)
    (ra : Hyp.Reads C a ⟨Γ, φ.inst s⟩) (hg : PSum (C.tree.ReachD f e.1.focus) e.Triv)
    (ih : CraigStmt C f hf (⟨Γ, φ.inst t⟩ :: Δ) Θ) : CraigStmt C f hf Δ Θ := by
  have hΓ : Γ.In C := re.in
  rcases hg with hre | ht
  · intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
    -- both in one part: the rule in that part
    have same : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), e ∈ Δ₁ → a ∈ Δ₁ → Δ ⊆ Δ₁ ++ Δ₂ →
        Θ ⊆ Θ₁ ++ Θ₂ → HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C →
        Σ χ, Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ := fun Δ₁ Θ₁ Δ₂ Θ₂ he₁ ha₁ sΔ sΘ h₁ h₂ =>
      one₁ (A := [⟨Γ, φ.inst t⟩]) (B := []) ih sΔ sΘ h₁ h₂ (in_all hΓ (by simp))
        (fun r ⟨y, hy, ho⟩ => by
          simp only [List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
          subst hy
          exact occL ha₁ ((ra.occ r).mp ((WFF.occ_inst r φ s).mpr ((WFF.occ_inst r φ t).mp ho))))
        fun _ _ d => .repl hφ s t he₁ ha₁ re ra d
    -- across: the new hypothesis joins the atom's part
    have cross : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), e ∈ Δ₁ → a ∈ Δ₂ → Δ ⊆ Δ₁ ++ Δ₂ →
        Θ ⊆ Θ₁ ++ Θ₂ → HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C →
        Σ χ, Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ := fun Δ₁ Θ₁ Δ₂ Θ₂ he₁ ha₂ sΔ sΘ h₁ h₂ => by
      obtain ⟨χ, I⟩ := ih Δ₁ Θ₁ (⟨Γ, φ.inst t⟩ :: Δ₂) Θ₂
        (fun y hy => by
          have := @sΔ y
          simp only [List.mem_cons, List.mem_append] at hy this ⊢
          rcases hy with rfl | hy
          · exact .inr (.inl rfl)
          · rcases this hy with h | h
            · exact .inl h
            · exact .inr (.inr h))
        sΘ h₁ (HypsIn.append (h₂.app_left.cons hΓ) h₂.app_right)
      exact Itp.replCross hφ s t he₁ ha₂ re ra hre h₁ h₂ I
    rcases memApp (sΔ he) with he' | he' <;>
      rcases memApp (sΔ ha) with ha' | ha'
    · exact same _ _ _ _ he' ha' sΔ sΘ h₁ h₂
    · exact cross _ _ _ _ he' ha' sΔ sΘ h₁ h₂
    · obtain ⟨χ, I⟩ := cross _ _ _ _ he' ha' (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
      exact ⟨_, I.swap h₁ h₂⟩
    · obtain ⟨χ, I⟩ := same _ _ _ _ he' ha' (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
      exact ⟨_, I.swap h₁ h₂⟩
  · -- a trivial equation: the new hypothesis is the atom's reading, used by a cut
    have est : s = t := ht.reads_eq re
    subst est
    have ea : a.on C ra.hx = ⟨Γ, φ.inst s⟩ := ra.eq
    rw [← ea] at ih
    exact one (A := [a.on C ra.hx]) (B := []) (fun Δ' _ => a ∈ Δ') (splitL ha) ih
      (fun _ _ => in_all (Ctx.on_in _ _ ra.hx) (by simp))
      (fun hp r ⟨y, hy, ho⟩ => by
        simp only [List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
        subst hy
        exact occL hp ((WFF.occ_wk r (Ctx.inc_on ra.hx) a.2).mp ho))
      fun hp _ _ _ d => Der.Raw.useOn ra.hx hp d

/-! ## Growing the tree: `ν` and seriality -/

/-- A hypothesis at a place with the sequent's tree is its own reading. -/
theorem Hyp.reads_here {Γ : Ctx} (hΓ : Γ.In C) (ht : Γ.tree = C.tree) (hb : Γ.bd = C.bd)
    (φ : WFF σ Γ) : Hyp.Reads C ⟨Γ, φ⟩ ⟨Γ, φ⟩ :=
  have e : Γ.on C hΓ = Γ := Ctx.ext_of (Δ := Γ) ht.symm hb.symm rfl
  ⟨hΓ, Sigma.ext e (WFF.move_fix (Ctx.inc_on hΓ).moves e.symm (fun _ _ => rfl) φ)⟩

/-- ⭐**`ν_m ψ` at its own new branch**: read on a tree with that branch, and sent along it,
    `ψ` again. -/
theorem Hyp.nu_leaf {R D : Ctx} {m : Pos} {hm : R.tree.Has m} (hR : R.In D)
    (hDt : D.tree = (R.nu m hm).tree) (hDb : D.bd = R.bd + 1) (ψ : WFF σ (R.nu m hm))
    (hm' : (R.on D hR).tree.Has m) (ha : (R.on D hR).tree.Arrow m (R.newAt m)) :
    (⟨R.on D hR, (ψ.move ((Ctx.inc_on hR).moves.nu m hm)).move
      ((R.on D hR).nuE m hm' ha)⟩ : Hyp σ) = ⟨R.nu m hm, ψ⟩ := by
  have eC : R.on D hR = R.nu m hm := Ctx.ext_of hDt hDb rfl
  have N : (R.nu m hm).Moves (fun p => p) (R.on D hR) (fun r => r.name) := by
    rw [eC]; exact (Ctx.Inc.refl _).moves
  refine Sigma.ext eC ((WFF.move_move _ _ N rfl ?_ (fun _ _ => rfl) ψ).trans
    (WFF.move_fix N eC.symm (fun _ _ => rfl) ψ))
  intro p hp
  by_cases e : p = R.newAt m
  · subst e
    rw [upd_self, upd_self]
  · have hp' : (R.on D hR).tree.Has p := by change D.tree.Has p; rw [hDt]; exact hp
    rw [upd_ne e, upd_ne ((R.on D hR).toView.ne_newAt hp' m)]

/-- ⭐**`νL` at the place's own new branch**, on a tree with that branch. -/
def Der.Raw.nuSelf {k : Bool} {R D : Ctx} {m : Pos} {hm : R.tree.Has m} {Δ Θ : List (Hyp σ)}
    (hR : R.In D) (hDt : D.tree = (R.nu m hm).tree) (hDb : D.bd = R.bd + 1)
    {ψ : WFF σ (R.nu m hm)} (h : ⟨R, .nu m hm ψ⟩ ∈ Δ)
    (d : Der.Raw σ k D (⟨R.nu m hm, ψ⟩ :: Δ) Θ) : Der.Raw σ k D Δ Θ :=
  have hm' : (R.on D hR).tree.Has m := (Ctx.inc_on hR).moves.has hm
  have hh : (R.on D hR).tree.Has (R.newAt m) := by
    change D.tree.Has _; rw [hDt]; exact ⟨_, if_pos rfl⟩
  have ha : (R.on D hR).tree.Arrow m (R.newAt m) := .up hm' hh
  .nuL (Γ := R.on D hR) (m := m) (hm := hm') (φ := ψ.move ((Ctx.inc_on hR).moves.nu m hm))
    h ⟨hR, rfl⟩ ha ((Hyp.nu_leaf hR hDt hDb ψ hm' ha).symm ▸ d)

/-- ⭐**`νR`, its principal formula in the first part**: the interpolant `◇_m χ'`, its new branch
    the rule's. -/
def Itp.nuR₁ {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} {x : Hyp σ} (hx : x.1.In C) {m : Pos}
    {hm : (x.1.on C hx).tree.Has m} {φ : WFF σ ((x.1.on C hx).nu m hm)}
    (h : x ∈ Θ₁) (e : x.on C hx = ⟨x.1.on C hx, .nu m hm φ⟩)
    {hf' : ((x.1.on C hx).nu m hm).tree.Has f}
    (ih : CraigStmt ((x.1.on C hx).nu m hm) f hf' Δ (⟨_, φ⟩ :: Θ))
    (sΔ : Δ ⊆ Δ₁ ++ Δ₂) (sΘ : Θ ⊆ Θ₁ ++ Θ₂) (h₁ : HypsIn (Δ₁ ++ Θ₁) C)
    (h₂ : HypsIn (Δ₂ ++ Θ₂) C) : Σ χ, Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ := by
  have hC : C.In ((x.1.on C hx).nu m hm) := Ctx.in_nu (Γ := x.1.on C hx) (C := C) rfl m hm
  have hR := Ctx.atF_in C f hf
  have hR' : (C.atF f hf).In ((x.1.on C hx).nu m hm) := hR.trans hC
  have hN : ((C.atF f hf).nu m hm).In ((x.1.on C hx).nu m hm) := ⟨Tree.Le.refl _, rfl⟩
  have hN' : ((C.atF f hf).nu m hm).In ((C.atF f hf).nu m hm) := Ctx.In.refl _
  have hRN : (C.atF f hf).In ((C.atF f hf).nu m hm) := ((C.atF f hf).inc_nu m hm).in
  have hCN : C.In ((C.atF f hf).nu m hm) := Ctx.in_nu (Γ := C.atF f hf) (C := C) rfl m hm
  have hP : (⟨_, φ⟩ : Hyp σ).1.In ((x.1.on C hx).nu m hm) := Ctx.In.refl _
  obtain ⟨χ', I⟩ := ih Δ₁ (⟨_, φ⟩ :: Θ₁) Δ₂ Θ₂ sΔ
    (fun y hy => by
      simp only [List.mem_cons, List.mem_append] at hy ⊢
      rcases hy with hy | hy
      · exact Or.inl (Or.inl hy)
      · rcases List.mem_append.mp (sΘ hy) with hy | hy
        · exact Or.inl (Or.inr hy)
        · exact Or.inr hy)
    (HypsIn.append (h₁.app_left.mono hC) ((h₁.app_right.mono hC).cons hP)) (h₂.mono hC)
  let ψ : WFF σ ((C.atF f hf).nu m hm) := χ'
  have hmR : (C.atF f hf).tree.Has m := hm
  refine ⟨(WFF.nu m hmR ψ.neg).neg, ?_, ?_, fun s ho => ?_⟩
  · have d := I.right
    have d' := Der.Raw.wknD
      (Δ' := ⟨(C.atF f hf).nu m hm, ψ.neg⟩ :: ⟨C.atF f hf, .nu m hmR ψ.neg⟩ :: Δ₁)
      (Θ' := ⟨(C.atF f hf).nu m hm, ψ⟩ :: ⟨_, φ⟩ :: ⟨C.atF f hf, .bot⟩ ::
        ⟨C.atF f hf, (WFF.nu m hmR ψ.neg).neg⟩ :: Θ₁) d
      (fun y hy => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
      (fun y hy => by
        simp only [List.mem_cons] at hy ⊢
        rcases hy with rfl | rfl | hy
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr hy))))
      (((h₁.app_left.mono hC).cons hR').cons hN)
      (((((h₁.app_right.mono hC).cons hR').cons hR').cons hP).cons hN)
    exact .impR List.mem_cons_self (.nuR (x := x)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) ⟨hx, e⟩
      (Der.Raw.nuSelf hR' rfl rfl List.mem_cons_self
        (.impL List.mem_cons_self d' (.botL List.mem_cons_self))))
  · have d := I.left
    have d' := Der.Raw.retreeD
      (C' := (C.atF f hf).nu m hm)
      (Δ' := ⟨(C.atF f hf).nu m hm, ψ⟩ :: ⟨C.atF f hf, (WFF.nu m hmR ψ.neg).neg⟩ :: Δ₂)
      (Θ' := ⟨(C.atF f hf).nu m hm, .bot⟩ :: ⟨(C.atF f hf).nu m hm, ψ.neg⟩ ::
        ⟨C.atF f hf, .nu m hmR ψ.neg⟩ :: Θ₂) d
      (Tree.Le.refl _) rfl (((h₂.app_left.mono hC)).cons hN) (h₂.app_right.mono hC)
      (fun y hy => by
        simp only [List.mem_cons] at hy ⊢
        rcases hy with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hy))
      (fun y hy => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
      (((h₂.app_left.mono hCN).cons hRN).cons hN')
      ((((h₂.app_right.mono hCN).cons hRN).cons hN').cons hN')
    have hr := Hyp.reads_here hR rfl rfl (WFF.nu m hmR ψ.neg)
    exact .impL List.mem_cons_self
      (.nuR List.mem_cons_self hr (.impR (List.mem_cons_self) d'))
      (.botL List.mem_cons_self)
  · simp only [WFF.Occ, or_false] at ho
    obtain ⟨o₁, o₂⟩ := I.occ s ho
    refine ⟨?_, o₂⟩
    obtain ⟨y, hy, hyo⟩ := o₁
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact occL hy hyo
    · exact occR h ((Hyp.Reads.occ ⟨hx, e⟩ s).mp hyo)
    · exact occR hy hyo

/-- ⭐**`νR`**: the new branch is the same in both parts. -/
def CraigStmt.nuR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {x : Hyp σ} {m : Pos}
    {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)} (h : x ∈ Θ) (r : Hyp.Reads C x ⟨Γ, .nu m hm φ⟩)
    {hf' : (Γ.nu m hm).tree.Has f} (ih : CraigStmt (Γ.nu m hm) f hf' Δ (⟨_, φ⟩ :: Θ)) :
    CraigStmt C f hf Δ Θ := by
  obtain ⟨hx, e⟩ := r
  have eΓ : Γ = x.1.on C hx := (congrArg Sigma.fst e).symm
  subst eΓ
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases memApp (sΘ h) with h' | h'
  · exact Itp.nuR₁ hx h' e ih sΔ sΘ h₁ h₂
  · obtain ⟨χ, I⟩ := Itp.nuR₁ hx h' e ih (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₁ h₂⟩

/-- ⭐**Seriality**: the interpolant `ν_p χ'`, the new branch made in the second part. -/
def CraigStmt.serial {Δ Θ : List (Hyp σ)} (hD : ModalSys.D = true) {p : Pos}
    (hp : C.tree.Has p) {hf' : (C.nu p hp).tree.Has f} (ih : CraigStmt (C.nu p hp) f hf' Δ Θ) :
    CraigStmt C f hf Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  have hC : C.In (C.nu p hp) := (C.inc_nu p hp).in
  have hR := Ctx.atF_in C f hf
  have hR' : (C.atF f hf).In (C.nu p hp) := hR.trans hC
  have hN : ((C.atF f hf).nu p hp).In (C.nu p hp) := ⟨Tree.Le.refl _, rfl⟩
  have hN' : ((C.atF f hf).nu p hp).In ((C.atF f hf).nu p hp) := Ctx.In.refl _
  have hRN : (C.atF f hf).In ((C.atF f hf).nu p hp) := ((C.atF f hf).inc_nu p hp).in
  have hCN : C.In ((C.atF f hf).nu p hp) := Ctx.in_nu (Γ := C.atF f hf) (C := C) rfl p hp
  obtain ⟨χ', I⟩ := ih Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ (h₁.mono hC) (h₂.mono hC)
  let ψ : WFF σ ((C.atF f hf).nu p hp) := χ'
  refine ⟨.nu p hp ψ, ?_, ?_, fun s ho => I.occ s ho⟩
  · have d := I.right
    have d' := Der.Raw.retreeD (C' := (C.atF f hf).nu p hp) (Δ' := Δ₁)
      (Θ' := ⟨(C.atF f hf).nu p hp, ψ⟩ :: ⟨C.atF f hf, .nu p hp ψ⟩ :: Θ₁) d
      (Tree.Le.refl _) rfl (h₁.app_left.mono hC) ((h₁.app_right.mono hC).cons hN)
      (List.Subset.refl _)
      (fun y hy => by
        simp only [List.mem_cons] at hy ⊢
        rcases hy with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hy))
      (h₁.app_left.mono hCN) (((h₁.app_right.mono hCN).cons hRN).cons hN')
    exact .nuR List.mem_cons_self (Hyp.reads_here hR rfl rfl (WFF.nu p hp ψ)) d'
  · have d := I.left
    have d' := Der.Raw.wknD
      (Δ' := ⟨(C.atF f hf).nu p hp, ψ⟩ :: ⟨C.atF f hf, .nu p hp ψ⟩ :: Δ₂) (Θ' := Θ₂) d
      (fun y hy => by
        simp only [List.mem_cons] at hy ⊢
        rcases hy with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hy))
      (List.Subset.refl _) (((h₂.app_left.mono hC).cons hR').cons hN) (h₂.app_right.mono hC)
    exact .serial hD hp (Der.Raw.nuSelf hR' rfl rfl (List.mem_cons_self) d')

/-! ## Opening: `◇⁰` -/

/-- Images into a larger list. -/
def Hyps.ImgD.sub {R : Hyp σ → Hyp σ → Prop} {H H' H'' : List (Hyp σ)}
    (h : Hyps.ImgD R H H') (s : H' ⊆ H'') : Hyps.ImgD R H H'' :=
  fun x hx => let z := h x hx; ⟨z.1, s z.2.1, z.2.2⟩

/-- ⭐**Transport** to an ambient with a tree within and around the other's: the interpolant
    weakened (`◇⁰R`'s premise opens again what is opened). -/
def CraigStmt.transport {C' : Ctx} {hf' : C'.tree.Has f} {Δ Θ : List (Hyp σ)}
    (hle : C'.tree.Le C.tree) (hC : C.In C') (ih : CraigStmt C' f hf' Δ Θ) :
    CraigStmt C f hf Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  obtain ⟨χ', I⟩ := ih Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ (h₁.mono hC) (h₂.mono hC)
  have N : (C'.atF f hf').Inc (C.atF f hf) := ⟨hle, rfl, hC.sd.symm⟩
  have hR := Ctx.atF_in C f hf
  have hR' := Ctx.atF_in C' f hf'
  have M : Tree.Moves (fun p => p) C'.tree C.tree (fun r => r.name) := Tree.Moves.of_le hle
  refine ⟨χ'.wk N, ?_, ?_, fun s ho => I.occ s ((WFF.occ_wk s N χ').mp ho)⟩
  · have d := I.right
    exact Der.Raw.mapD d M hC.sd.symm (h₁.app_left.mono hC) ((h₁.app_right.mono hC).cons hR')
      h₁.app_left (h₁.app_right.cons hR) (Hyps.MovedD.self _)
      (Hyps.ImgD.cons (Hyp.Moved.mk N.moves χ') (Hyps.MovedD.self _))
  · have d := I.left
    exact Der.Raw.mapD d M hC.sd.symm ((h₂.app_left.mono hC).cons hR') (h₂.app_right.mono hC)
      (h₂.app_left.cons hR) h₂.app_right
      (Hyps.ImgD.cons (Hyp.Moved.mk N.moves χ') (Hyps.MovedD.self _)) (Hyps.MovedD.self _)

/-- ⭐**`◇⁰R`**: the content opened already, so the premise's tree is the sequent's again. -/
def CraigStmt.opnR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {x : Hyp σ} {y : Addr}
    {hy : ∃ X, Γ.tree.Wit y X} {φ : WFF σ (Γ.openW y hy)} (h : x ∈ Θ)
    (r : Hyp.Reads C x ⟨Γ, .opn y hy φ⟩) (ho : Γ.tree.Opened y)
    {hf' : (Γ.openW y hy).tree.Has f} (ih : CraigStmt (Γ.openW y hy) f hf' Δ (⟨_, φ⟩ :: Θ)) :
    CraigStmt C f hf Δ Θ := by
  have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
  have hle : (Γ.openW y hy).tree.Le C.tree :=
    Tree.Le.openW_into (by rw [r.tree]; exact Tree.Le.refl _) (by rw [← r.tree]; exact ho)
  have hW : (Γ.openW y hy).In C := ⟨hle, hC.sd.symm⟩
  exact one (A := []) (B := [⟨_, φ⟩]) _ (splitR h) (transport hle hC ih)
    (fun _ _ => in_all hW (by simp))
    (fun hp s ⟨z, hz, ho⟩ => by
      simp only [List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hz
      subst hz
      exact occR hp ((r.occ s).mp ho))
    fun hp hΔ' hs hΘ'' d => by
      have d' := Der.Raw.retreeD d hC.tree hC.sd hΔ' (hΘ''.cons hW) (List.Subset.refl _)
        (List.Subset.refl _) (hΔ'.mono hC) ((hΘ''.mono hC).cons (Ctx.In.refl _))
      exact .opnR (hs hp) r ho d'

/-- ⭐**`◇⁰L`, its principal formula in the first part**: the interpolant `◇⁰_y χ'`, the content
    opened in both parts. -/
def Itp.opnL₁ {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} {x : Hyp σ} (hx : x.1.In C) {y : Addr}
    {hy : ∃ X, (x.1.on C hx).tree.Wit y X} {φ : WFF σ ((x.1.on C hx).openW y hy)}
    (h : x ∈ Δ₁) (e : x.on C hx = ⟨x.1.on C hx, .opn y hy φ⟩)
    {hf' : ((x.1.on C hx).openW y hy).tree.Has f}
    (ih : CraigStmt ((x.1.on C hx).openW y hy) f hf' (⟨_, φ⟩ :: Δ) Θ)
    (sΔ : Δ ⊆ Δ₁ ++ Δ₂) (sΘ : Θ ⊆ Θ₁ ++ Θ₂) (h₁ : HypsIn (Δ₁ ++ Θ₁) C)
    (h₂ : HypsIn (Δ₂ ++ Θ₂) C) : Σ χ, Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ := by
  have hC : C.In ((x.1.on C hx).openW y hy) :=
    Ctx.in_openW (Γ := x.1.on C hx) (C := C) rfl y hy
  have hR := Ctx.atF_in C f hf
  have hR' : (C.atF f hf).In ((x.1.on C hx).openW y hy) := hR.trans hC
  have hP : (⟨_, φ⟩ : Hyp σ).1.In ((x.1.on C hx).openW y hy) := Ctx.In.refl _
  obtain ⟨χ', I⟩ := ih (⟨_, φ⟩ :: Δ₁) Θ₁ Δ₂ Θ₂
    (fun z hz => by
      simp only [List.mem_cons, List.mem_append] at hz ⊢
      rcases hz with hz | hz
      · exact Or.inl (Or.inl hz)
      · rcases List.mem_append.mp (sΔ hz) with hz | hz
        · exact Or.inl (Or.inr hz)
        · exact Or.inr hz)
    sΘ (HypsIn.append ((h₁.app_left.mono hC).cons hP) (h₁.app_right.mono hC)) (h₂.mono hC)
  have hyR : ∃ X, (C.atF f hf).tree.Wit y X := hy
  let ψ : WFF σ ((C.atF f hf).openW y hyR) := χ'
  refine ⟨.opn y hyR ψ, ?_, ?_, fun s ho => ?_⟩
  · have d := I.right
    have hy' : ∃ X, ((C.atF f hf).on _ hR').tree.Wit (y.move (fun p => p) (fun r => r.name)) X :=
      hyR.elim fun _ hX => ⟨_, (Tree.Moves.of_le hR'.tree).wit hX⟩
    have ho' : ((C.atF f hf).on _ hR').tree.Opened (y.move (fun p => p) (fun r => r.name)) := by
      rw [Addr.move_id]
      obtain ⟨X, hX⟩ := hy
      exact Tree.Wit.opened_openW hX
    have M₁ := (Ctx.inc_on hR').moves.openW y hyR hy'
    have hCD : ((x.1.on C hx).openW y hy).In (((C.atF f hf).on _ hR').openW _ hy') :=
      ⟨Tree.le_openW _ _, (Tree.nextSlot_openW _ _).symm⟩
    have hD := Ctx.In.refl (((C.atF f hf).on _ hR').openW _ hy')
    have d' := Der.Raw.mapD (C' := ((C.atF f hf).on _ hR').openW _ hy') d
      (Tree.Moves.of_le hCD.tree) hCD.sd
      (Θ' := ⟨_, ψ.move M₁⟩ :: ⟨C.atF f hf, .opn y hyR ψ⟩ :: Θ₁)
      ((h₁.app_left.mono hC).cons hP) ((h₁.app_right.mono hC).cons (Ctx.atF_in _ f hf'))
      (((h₁.app_left.mono hC).mono hCD).cons (hP.trans hCD))
      ((((h₁.app_right.mono hC).mono hCD).cons (hR'.trans hCD)).cons hD)
      (Hyps.MovedD.self _)
      (Hyps.ImgD.cons (Hyp.Moved.mk M₁ ψ)
        ((Hyps.MovedD.self Θ₁).sub (List.subset_cons_self _ _)))
    exact .opnL (x := x) h ⟨hx, e⟩
      (.opnR (Γ := (C.atF f hf).on _ hR') (y := y.move (fun p => p) (fun r => r.name))
        (hy := hy') (φ := ψ.move M₁) List.mem_cons_self ⟨hR', rfl⟩ ho' d')
  · have d := I.left
    have hCW : C.In ((C.atF f hf).openW y hyR) := Ctx.in_openW (Γ := C.atF f hf) (C := C) rfl y hyR
    have hRW : (C.atF f hf).In ((C.atF f hf).openW y hyR) := ((C.atF f hf).inc_openW y hyR).in
    have d' := Der.Raw.retreeD (C' := (C.atF f hf).openW y hyR)
      (Δ' := ⟨(C.atF f hf).openW y hyR, ψ⟩ :: ⟨C.atF f hf, .opn y hyR ψ⟩ :: Δ₂) (Θ' := Θ₂) d
      (Tree.Le.refl _) rfl ((h₂.app_left.mono hC).cons (Ctx.atF_in _ f hf'))
      (h₂.app_right.mono hC)
      (fun z hz => by
        simp only [List.mem_cons] at hz ⊢
        rcases hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hz))
      (List.Subset.refl _) (((h₂.app_left.mono hCW).cons hRW).cons (Ctx.In.refl _))
      (h₂.app_right.mono hCW)
    exact .opnL List.mem_cons_self (Hyp.reads_here hR rfl rfl (WFF.opn y hyR ψ)) d'
  · obtain ⟨o₁, o₂⟩ := I.occ s ho
    refine ⟨?_, o₂⟩
    obtain ⟨z, hz, hzo⟩ := o₁
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with (rfl | hz) | hz
    · exact occL h ((Hyp.Reads.occ ⟨hx, e⟩ s).mp hzo)
    · exact occL hz hzo
    · exact occR hz hzo

/-- ⭐**`◇⁰L`**: the content opened in both parts. -/
def CraigStmt.opnL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {x : Hyp σ} {y : Addr}
    {hy : ∃ X, Γ.tree.Wit y X} {φ : WFF σ (Γ.openW y hy)} (h : x ∈ Δ)
    (r : Hyp.Reads C x ⟨Γ, .opn y hy φ⟩) {hf' : (Γ.openW y hy).tree.Has f}
    (ih : CraigStmt (Γ.openW y hy) f hf' (⟨_, φ⟩ :: Δ) Θ) : CraigStmt C f hf Δ Θ := by
  obtain ⟨hx, e⟩ := r
  have eΓ : Γ = x.1.on C hx := (congrArg Sigma.fst e).symm
  subst eΓ
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases memApp (sΔ h) with h' | h'
  · exact Itp.opnL₁ hx h' e ih sΔ sΘ h₁ h₂
  · obtain ⟨χ, I⟩ := Itp.opnL₁ hx h' e ih (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₁ h₂⟩

/-! ## Injectivity -/

/-- ⭐**Injectivity**: its formulas have no relation symbol, so both join the first part. -/
def CraigStmt.law {Δ Θ : List (Hyp σ)} {Γ : Ctx} (hx : Γ.In C)
    {pre post : WFF σ (Γ.on C hx)} (hL : LawInst _ pre post)
    (ih₁ : CraigStmt C f hf Δ (⟨_, pre⟩ :: Θ)) (ih₂ : CraigStmt C f hf (⟨_, post⟩ :: Δ) Θ) :
    CraigStmt C f hf Δ Θ :=
  two (A₁ := []) (B₁ := [⟨_, pre⟩]) (A₂ := [⟨_, post⟩]) (B₂ := []) (fun _ _ => True)
    (fun _ _ _ _ _ _ => .inl trivial) ih₁ ih₂
    (fun _ _ => in_all (Ctx.on_in _ _ hx) (by simp))
    (fun _ r ⟨y, hy, ho⟩ => by
      simp only [List.nil_append, List.append_nil, List.cons_append, List.mem_cons,
        List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · exact ((hL.not_occ r).1 ho).elim
      · exact ((hL.not_occ r).2 ho).elim)
    fun _ _ _ _ d₁ d₂ => .law hx hL d₁ d₂

end V14
