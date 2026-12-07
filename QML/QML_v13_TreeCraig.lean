import QML.QML_v13_TreeItp

/-!
# QML v13 — Craig tree to tree, rule by rule

Spec §5.20, milestone 1, steps 2-3.  Craig's statement for a tree sequent (`TStmt`): every split
has a tree interpolant whose hypotheses, binders, openings and branches are **placed**
(`MFB.Placed`: hypotheses with no route on the tree, each binder binding the next entry of its
place, each opening a witness of the tree, each branch a new child of its parent).

Each rule's content is semantic: what its premise adds holds or fails wherever its principal
formula does (`TStmt.oneL`, `oneR`, `twoL`, `twoR`; `zero` for reflexivity), read off small
derivations by soundness where the rule is not propositional (`sat_left_rule`, `sat_right_rule`);
the eigen rules `∃L`, `∀R` and `cover` bind their new root (`eigen_first`, the laws giving
`cover`'s witness), `◇⁰L` opens its witness in the interpolant (`opt_first`), and replacement
across the parts adds the equation (`replCross`).  A principal formula in the second part is
handled by swapping the split.  `□R` and D's branch close their branch as a branch of the
multiformula (`box_first`, `serial`), valid in every system; turning branches into formulas is left
to the end.  ⭐`Der.tstmt`: every cut-free derivation gives Craig's statement.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Placed multiformulas -/

/-- A strong law's move from `p` to `q`: where `cover` may put its fact. -/
def CoverAt (p q : Pos) : Prop := ∃ (L : Tree) (T U : VarType), Nonempty (Cover L p q T U)

/-- No position of the tree lies on or below a branch numbered with the view's counter. -/
theorem View.not_below_bd (V : View) {p q : Pos} (hq : V.tree.Has q) : ¬ (V.bd :: p) <:+ q :=
  fun h => Nat.lt_irrefl _ (V.good.boxes q hq _ (h.subset List.mem_cons_self))

namespace MFB

/-- ⭐**Placed on a tree**: hypotheses on the tree with no route, binders binding the next entry of
    their place (what is under them placed on the tree with that entry; the eigen formula on that
    tree, at the place or where a strong law's fact goes), branches new with nothing below. -/
def Placed (w : Bool) : MFB σ → Tree → ℕ → Prop
  | atom x, L, sd => x.1.tree.Le L ∧ x.1.sd = sd ∧ x.1.past = [] ∧ x.2.UpFree
  | top, _, _ => True
  | bot, _, _ => True
  | and A B, L, sd => A.Placed w L sd ∧ B.Placed w L sd
  | or A B, L, sd => A.Placed w L sd ∧ B.Placed w L sd
  | bind r T _ e B, L, sd => ∃ ℓ, L.at r.pos = some ℓ ∧ r.name = .free ℓ.entries.length ∧
      e.1.tree.Le (L.modify (Layer.addE (.decl T)) r.pos) ∧ e.1.sd = sd ∧
      (e.1.focus = r.pos ∨ CoverAt r.pos e.1.focus ∨ (w = true ∧ r.pos ∈ e.1.past)) ∧
      B.Placed w (L.modify (Layer.addE (.decl T)) r.pos) sd
  | opn y _ B, L, sd => (∃ X, L.Wit y X) ∧ B.Placed w (L.modify (Layer.openF y) y.pos) sd
  | branch p c _ B, L, sd => L.Has p ∧ ¬ L.Has c ∧
      (∃ b, c = b :: p ∧ ∀ q, L.Has q → ∀ d ∈ q, d < b) ∧
      (∀ q, L.Has q → ¬ c <:+ q) ∧ B.Placed w (L.add c false) sd

theorem Placed.neg {w : Bool} : ∀ {M : MFB σ} {L : Tree} {sd : ℕ}, M.Placed w L sd →
    M.neg.Placed w L sd
  | atom _, _, _, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, trivial⟩
  | top, _, _, _ => trivial
  | bot, _, _, _ => trivial
  | and _ _, _, _, h => ⟨h.1.neg, h.2.neg⟩
  | or _ _, _, _, h => ⟨h.1.neg, h.2.neg⟩
  | bind _ _ _ _ _, _, _, ⟨ℓ, h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨ℓ, h₁, h₂, h₃, h₄, h₅, h₆.neg⟩
  | opn _ _ _, _, _, h => ⟨h.1, h.2.neg⟩
  | branch _ _ _ _, _, _, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.neg⟩

end MFB

/-! ## Craig's statement -/

/-- ⭐⭐**Craig's statement for a tree sequent**: every split of it, on the tree, has a placed tree
    interpolant. -/
def TStmt (w : Bool) (C : Ctx) (Δ Θ : List (Hyp σ)) : Prop :=
  ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ → HypsIn (Δ₁ ++ Θ₁) C →
    HypsIn (Δ₂ ++ Θ₂) C → ∃ I : TItp C Δ₁ Θ₁ Δ₂ Θ₂, I.M.Placed w C.tree C.sd

/-! ## List lemmas -/

section Lists

variable {Mdl : Model.{0} σ} {η : Env Mdl}

theorem AllSat.append {A B : List (Hyp σ)} (hA : AllSat η A) (hB : AllSat η B) :
    AllSat η (A ++ B) := fun y hy => (List.mem_append.mp hy).elim (hA y) (hB y)

theorem not_someSat_append {A B : List (Hyp σ)} (hA : ¬ SomeSat η A) (hB : ¬ SomeSat η B) :
    ¬ SomeSat η (A ++ B) := fun ⟨y, hy, hs⟩ =>
  (List.mem_append.mp hy).elim (fun h => hA ⟨y, h, hs⟩) (fun h => hB ⟨y, h, hs⟩)

/-- Hypotheses within a tree read the same with a root the tree does not type set. -/
theorem allSat_set_fresh {L : Tree} {H : List (Hyp σ)} (hH : ∀ y ∈ H, y.1.tree.Le L) {r : Root}
    (hr : ¬ L.Typed r) (o : Mdl.frame.Obj) : AllSat η H ↔ AllSat (η.set r o) H :=
  ⟨fun h y hy => (sat_agree y.2 ((Env.agree_set_fresh η hr o).anti (hH y hy))).mp (h y hy),
    fun h y hy => (sat_agree y.2 ((Env.agree_set_fresh η hr o).anti (hH y hy))).mpr (h y hy)⟩

theorem someSat_set_fresh {L : Tree} {H : List (Hyp σ)} (hH : ∀ y ∈ H, y.1.tree.Le L)
    {r : Root} (hr : ¬ L.Typed r) (o : Mdl.frame.Obj) : SomeSat η H ↔ SomeSat (η.set r o) H :=
  ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, (sat_agree y.2 ((Env.agree_set_fresh η hr o).anti (hH y hy))).mp h⟩,
    fun ⟨y, hy, h⟩ =>
      ⟨y, hy, (sat_agree y.2 ((Env.agree_set_fresh η hr o).anti (hH y hy))).mpr h⟩⟩

end Lists

theorem occ_addG {A B Δ₁ Θ₁ : List (Hyp σ)}
    (hocc : ∀ r, Hyps.Occ r (A ++ B) → Hyps.Occ r (Δ₁ ++ Θ₁)) :
    ∀ r, Hyps.Occ r (A ++ Δ₁ ++ (B ++ Θ₁)) → Hyps.Occ r (Δ₁ ++ Θ₁) := by
  rintro r ⟨y, hy, ho⟩
  simp only [List.mem_append] at hy
  rcases hy with (hy | hy) | hy | hy
  · exact hocc r ⟨y, List.mem_append_left _ hy, ho⟩
  · exact ⟨y, List.mem_append_left _ hy, ho⟩
  · exact hocc r ⟨y, List.mem_append_right _ hy, ho⟩
  · exact ⟨y, List.mem_append_right _ hy, ho⟩

theorem occ_addL {A B Δ₁ Θ₁ : List (Hyp σ)} {x : Hyp σ} (hx : x ∈ Δ₁ ++ Θ₁)
    (hocc : ∀ r, Hyps.Occ r (A ++ B) → x.2.Occ r) :
    ∀ r, Hyps.Occ r (A ++ Δ₁ ++ (B ++ Θ₁)) → Hyps.Occ r (Δ₁ ++ Θ₁) :=
  occ_addG fun r h => ⟨x, hx, hocc r h⟩

theorem sub_swap {Δ Δ₁ Δ₂ : List (Hyp σ)} (s : Δ ⊆ Δ₁ ++ Δ₂) : Δ ⊆ Δ₂ ++ Δ₁ :=
  fun _ h => List.mem_append.mpr (List.mem_append.mp (s h)).symm

/-! ## One premise on the same tree -/

namespace TStmt

variable {C : Ctx} {w : Bool}

/-- The principal formula in the first part: the premise's split with the new hypotheses there. -/
theorem one_firstG {Δ Θ A B Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (ih : TStmt w C (A ++ Δ) (B ++ Θ))
    (on : HypsIn (A ++ B) C)
    (hinv : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ →
      ¬ SomeSat η Θ₁ → AllSat η A ∧ ¬ SomeSat η B)
    (hocc : ∀ r, Hyps.Occ r (A ++ B) → Hyps.Occ r (Δ₁ ++ Θ₁)) (sΔ : Δ ⊆ Δ₁ ++ Δ₂)
    (sΘ : Θ ⊆ Θ₁ ++ Θ₂)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) :
    ∃ I : TItp C Δ₁ Θ₁ Δ₂ Θ₂, I.M.Placed w C.tree C.sd := by
  obtain ⟨I, hP⟩ := ih (A ++ Δ₁) (B ++ Θ₁) Δ₂ Θ₂
    (fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ (List.mem_append_left _ hy)
      · rcases List.mem_append.mp (sΔ hy) with h | h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ h)
    (fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ (List.mem_append_left _ hy)
      · rcases List.mem_append.mp (sΘ hy) with h | h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ h)
    (fun y hy => by
      simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy | hy
      · exact on y (List.mem_append_left _ hy)
      · exact h₁ y (List.mem_append_left _ hy)
      · exact on y (List.mem_append_right _ hy)
      · exact h₁ y (List.mem_append_right _ hy))
    h₂
  refine ⟨I.inv (fun Mdl η hη hΔ hΘ => ?_) (fun _ _ _ hΔ hΘ => ⟨hΔ, hΘ⟩) (occ_addG hocc)
    (fun _ h => h), hP⟩
  obtain ⟨hA, hB⟩ := hinv Mdl η hη hΔ hΘ
  exact ⟨hA.append hΔ, not_someSat_append hB hΘ⟩

theorem one_first {Δ Θ A B Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} {x : Hyp σ}
    (ih : TStmt w C (A ++ Δ) (B ++ Θ))
    (on : HypsIn (A ++ B) C) (hx : x ∈ Δ₁ ++ Θ₁)
    (hinv : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ →
      ¬ SomeSat η Θ₁ → AllSat η A ∧ ¬ SomeSat η B)
    (hocc : ∀ r, Hyps.Occ r (A ++ B) → x.2.Occ r) (sΔ : Δ ⊆ Δ₁ ++ Δ₂) (sΘ : Θ ⊆ Θ₁ ++ Θ₂)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) :
    ∃ I : TItp C Δ₁ Θ₁ Δ₂ Θ₂, I.M.Placed w C.tree C.sd :=
  one_firstG ih on hinv (fun r h => ⟨x, hx, hocc r h⟩) sΔ sΘ h₁ h₂

/-- ⭐**A one-premise rule with no principal formula**: what it adds holds on every model and has
    no relation symbols. -/
theorem zero {Δ Θ A B : List (Hyp σ)} (on : HypsIn (A ++ B) C)
    (hinv : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η A ∧ ¬ SomeSat η B)
    (hocc : ∀ r, ¬ Hyps.Occ r (A ++ B)) (ih : TStmt w C (A ++ Δ) (B ++ Θ)) : TStmt w C Δ Θ :=
  fun _ _ _ _ sΔ sΘ h₁ h₂ => one_firstG ih on (fun Mdl η hη _ _ => hinv Mdl η hη)
    (fun r h => (hocc r h).elim) sΔ sΘ h₁ h₂

/-- ⭐**A one-premise rule on the same tree, its principal formula on the left**: what it adds holds
    or fails wherever the principal formula holds. -/
theorem oneL {Δ Θ A B : List (Hyp σ)} {x : Hyp σ} (hxΔ : x ∈ Δ) (on : HypsIn (A ++ B) C)
    (hinv : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → sat η x.2 →
      AllSat η A ∧ ¬ SomeSat η B)
    (hocc : ∀ r, Hyps.Occ r (A ++ B) → x.2.Occ r) (ih : TStmt w C (A ++ Δ) (B ++ Θ)) :
    TStmt w C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΔ hxΔ) with hx | hx
  · exact one_first ih on (List.mem_append_left _ hx)
      (fun Mdl η hη hΔ _ => hinv Mdl η hη (hΔ x hx)) hocc sΔ sΘ h₁ h₂
  · obtain ⟨I, hP⟩ := one_first ih on (List.mem_append_left _ hx)
      (fun Mdl η hη hΔ _ => hinv Mdl η hη (hΔ x hx)) hocc (sub_swap sΔ) (sub_swap sΘ) h₂ h₁
    exact ⟨I.swap, hP.neg⟩

/-- ⭐**A one-premise rule on the same tree, its principal formula on the right.** -/
theorem oneR {Δ Θ A B : List (Hyp σ)} {x : Hyp σ} (hxΘ : x ∈ Θ) (on : HypsIn (A ++ B) C)
    (hinv : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → ¬ sat η x.2 →
      AllSat η A ∧ ¬ SomeSat η B)
    (hocc : ∀ r, Hyps.Occ r (A ++ B) → x.2.Occ r) (ih : TStmt w C (A ++ Δ) (B ++ Θ)) :
    TStmt w C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΘ hxΘ) with hx | hx
  · exact one_first ih on (List.mem_append_right _ hx)
      (fun Mdl η hη _ hΘ => hinv Mdl η hη fun h => hΘ ⟨x, hx, h⟩) hocc sΔ sΘ h₁ h₂
  · obtain ⟨I, hP⟩ := one_first ih on (List.mem_append_right _ hx)
      (fun Mdl η hη _ hΘ => hinv Mdl η hη fun h => hΘ ⟨x, hx, h⟩) hocc (sub_swap sΔ)
      (sub_swap sΘ) h₂ h₁
    exact ⟨I.swap, hP.neg⟩

/-! ## Two premises on the same tree -/

/-- The principal formula in the first part, two premises: `∨` of their interpolants. -/
theorem two_first {Δ Θ A₁ B₁ A₂ B₂ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} {x : Hyp σ}
    (ih₁ : TStmt w C (A₁ ++ Δ) (B₁ ++ Θ)) (ih₂ : TStmt w C (A₂ ++ Δ) (B₂ ++ Θ))
    (on₁ : HypsIn (A₁ ++ B₁) C) (on₂ : HypsIn (A₂ ++ B₂) C) (hx : x ∈ Δ₁ ++ Θ₁)
    (hinv : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ →
      ¬ SomeSat η Θ₁ → (AllSat η A₁ ∧ ¬ SomeSat η B₁) ∨ (AllSat η A₂ ∧ ¬ SomeSat η B₂))
    (hocc₁ : ∀ r, Hyps.Occ r (A₁ ++ B₁) → x.2.Occ r)
    (hocc₂ : ∀ r, Hyps.Occ r (A₂ ++ B₂) → x.2.Occ r) (sΔ : Δ ⊆ Δ₁ ++ Δ₂) (sΘ : Θ ⊆ Θ₁ ++ Θ₂)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) :
    ∃ I : TItp C Δ₁ Θ₁ Δ₂ Θ₂, I.M.Placed w C.tree C.sd := by
  have pre : ∀ {A B : List (Hyp σ)}, HypsIn (A ++ B) C → TStmt w C (A ++ Δ) (B ++ Θ) →
      ∃ I : TItp C (A ++ Δ₁) (B ++ Θ₁) Δ₂ Θ₂, I.M.Placed w C.tree C.sd := by
    intro A B on ih
    exact ih (A ++ Δ₁) (B ++ Θ₁) Δ₂ Θ₂
      (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · exact List.mem_append_left _ (List.mem_append_left _ hy)
        · rcases List.mem_append.mp (sΔ hy) with h | h
          · exact List.mem_append_left _ (List.mem_append_right _ h)
          · exact List.mem_append_right _ h)
      (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · exact List.mem_append_left _ (List.mem_append_left _ hy)
        · rcases List.mem_append.mp (sΘ hy) with h | h
          · exact List.mem_append_left _ (List.mem_append_right _ h)
          · exact List.mem_append_right _ h)
      (fun y hy => by
        simp only [List.mem_append] at hy
        rcases hy with (hy | hy) | hy | hy
        · exact on y (List.mem_append_left _ hy)
        · exact h₁ y (List.mem_append_left _ hy)
        · exact on y (List.mem_append_right _ hy)
        · exact h₁ y (List.mem_append_right _ hy))
      h₂
  obtain ⟨I₁, hP₁⟩ := pre on₁ ih₁
  obtain ⟨I₂, hP₂⟩ := pre on₂ ih₂
  refine ⟨I₁.orComb I₂ (fun Mdl η hη hΔ hΘ => ?_) (fun _ _ _ hΔ hΘ => ⟨⟨hΔ, hΘ⟩, ⟨hΔ, hΘ⟩⟩)
    (fun r h => h.elim (occ_addL hx hocc₁ r) (occ_addL hx hocc₂ r))
    (fun _ h => h.elim id id), hP₁, hP₂⟩
  rcases hinv Mdl η hη hΔ hΘ with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact Or.inl ⟨hA.append hΔ, not_someSat_append hB hΘ⟩
  · exact Or.inr ⟨hA.append hΔ, not_someSat_append hB hΘ⟩

/-- ⭐**A two-premise rule, its principal formula on the left**: wherever it holds, one premise's
    additions hold or fail as they should. -/
theorem twoL {Δ Θ A₁ B₁ A₂ B₂ : List (Hyp σ)} {x : Hyp σ} (hxΔ : x ∈ Δ)
    (on₁ : HypsIn (A₁ ++ B₁) C) (on₂ : HypsIn (A₂ ++ B₂) C)
    (hinv : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → sat η x.2 →
      (AllSat η A₁ ∧ ¬ SomeSat η B₁) ∨ (AllSat η A₂ ∧ ¬ SomeSat η B₂))
    (hocc₁ : ∀ r, Hyps.Occ r (A₁ ++ B₁) → x.2.Occ r)
    (hocc₂ : ∀ r, Hyps.Occ r (A₂ ++ B₂) → x.2.Occ r)
    (ih₁ : TStmt w C (A₁ ++ Δ) (B₁ ++ Θ)) (ih₂ : TStmt w C (A₂ ++ Δ) (B₂ ++ Θ)) :
    TStmt w C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΔ hxΔ) with hx | hx
  · exact two_first ih₁ ih₂ on₁ on₂ (List.mem_append_left _ hx)
      (fun Mdl η hη hΔ _ => hinv Mdl η hη (hΔ x hx)) hocc₁ hocc₂ sΔ sΘ h₁ h₂
  · obtain ⟨I, hP⟩ := two_first ih₁ ih₂ on₁ on₂ (List.mem_append_left _ hx)
      (fun Mdl η hη hΔ _ => hinv Mdl η hη (hΔ x hx)) hocc₁ hocc₂ (sub_swap sΔ) (sub_swap sΘ) h₂
      h₁
    exact ⟨I.swap, hP.neg⟩

/-- ⭐**A two-premise rule, its principal formula on the right.** -/
theorem twoR {Δ Θ A₁ B₁ A₂ B₂ : List (Hyp σ)} {x : Hyp σ} (hxΘ : x ∈ Θ)
    (on₁ : HypsIn (A₁ ++ B₁) C) (on₂ : HypsIn (A₂ ++ B₂) C)
    (hinv : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → ¬ sat η x.2 →
      (AllSat η A₁ ∧ ¬ SomeSat η B₁) ∨ (AllSat η A₂ ∧ ¬ SomeSat η B₂))
    (hocc₁ : ∀ r, Hyps.Occ r (A₁ ++ B₁) → x.2.Occ r)
    (hocc₂ : ∀ r, Hyps.Occ r (A₂ ++ B₂) → x.2.Occ r)
    (ih₁ : TStmt w C (A₁ ++ Δ) (B₁ ++ Θ)) (ih₂ : TStmt w C (A₂ ++ Δ) (B₂ ++ Θ)) :
    TStmt w C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΘ hxΘ) with hx | hx
  · exact two_first ih₁ ih₂ on₁ on₂ (List.mem_append_right _ hx)
      (fun Mdl η hη _ hΘ => hinv Mdl η hη fun h => hΘ ⟨x, hx, h⟩) hocc₁ hocc₂ sΔ sΘ h₁ h₂
  · obtain ⟨I, hP⟩ := two_first ih₁ ih₂ on₁ on₂ (List.mem_append_right _ hx)
      (fun Mdl η hη _ hΘ => hinv Mdl η hη fun h => hΘ ⟨x, hx, h⟩) hocc₁ hocc₂ (sub_swap sΔ)
      (sub_swap sΘ) h₂ h₁
    exact ⟨I.swap, hP.neg⟩

end TStmt

/-! ## Small lists -/

section Small

variable {Mdl : Model.{0} σ} {η : Env Mdl} {a b : Hyp σ}

theorem allSat_nil : AllSat η [] := fun _ h => by cases h

theorem not_someSat_nil : ¬ SomeSat η [] := fun ⟨_, h, _⟩ => by cases h

theorem allSat_one (h : sat η a.2) : AllSat η [a] := fun y hy => by
  rw [List.mem_singleton.mp hy]; exact h

theorem allSat_two (ha : sat η a.2) (hb : sat η b.2) : AllSat η [a, b] := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ha
  · rw [List.mem_singleton.mp hy]; exact hb

theorem not_someSat_one (h : ¬ sat η a.2) : ¬ SomeSat η [a] := fun ⟨y, hy, hs⟩ => by
  rw [List.mem_singleton.mp hy] at hs; exact h hs

theorem not_someSat_two (ha : ¬ sat η a.2) (hb : ¬ sat η b.2) : ¬ SomeSat η [a, b] :=
  fun ⟨y, hy, hs⟩ => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ha hs
    · rw [List.mem_singleton.mp hy] at hs; exact hb hs

theorem occ_one {r : σ.RelSyms} (h : Hyps.Occ r [a]) : a.2.Occ r := by
  obtain ⟨y, hy, ho⟩ := h
  rw [List.mem_singleton.mp hy] at ho; exact ho

theorem occ_two {r : σ.RelSyms} (h : Hyps.Occ r [a, b]) : a.2.Occ r ∨ b.2.Occ r := by
  obtain ⟨y, hy, ho⟩ := h
  rcases List.mem_cons.mp hy with rfl | hy
  · exact Or.inl ho
  · rw [List.mem_singleton.mp hy] at ho; exact Or.inr ho

theorem hypsIn_one {C : Ctx} (h : a.1.In C) : HypsIn [a] C := fun y hy => by
  rw [List.mem_singleton.mp hy]; exact h

theorem hypsIn_two {C : Ctx} (ha : a.1.In C) (hb : b.1.In C) : HypsIn [a, b] C := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ha
  · rw [List.mem_singleton.mp hy]; exact hb

end Small

/-! ## Eigen rules -/

/-- ⭐**A fresh root instantiated**, semantically: the slot gets the fresh root's object. -/
theorem sat_instFresh {Mdl : Model.{0} σ} {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T))
    {η : Env Mdl} (hη : η.Fits Γ.tree) (x : Mdl.frame.Dom T (η.world Γ.focus)) :
    sat (η.set Γ.toView.newRoot ⟨_, T, x⟩) φ.instFresh ↔
      sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, T, x⟩) φ := by
  have ho : Term.interp (η.set Γ.toView.newRoot ⟨_, T, x⟩)
      (Term.eta T _ (Γ.toView.ty_newRoot T)) = some ⟨_, T, x⟩ :=
    (Term.interp_eta T (hη.addEntry x) _ _).trans (if_pos rfl)
  rw [WFF.instFresh, sat_inst (Model.full _) (hη.addEntry x) _ _ ho, sat_mono, Ctx.sd_addEntry]
  exact (sat_agree φ (agree_slot_fresh η Γ T _ _)).symm

/-- A walk-node binder opened at its fresh root, semantically. -/
theorem sat_instFreshAt {Mdl : Model.{0} σ} {Γ : Ctx} {i : ℕ} {T : VarType}
    (φ : WFF σ (Γ.bindAt i T)) {η : Env Mdl} (hη : η.Fits Γ.tree)
    (x : Mdl.frame.Dom T (η.world (Γ.node i))) :
    sat (η.set (Γ.nodeView i).newRoot ⟨_, T, x⟩) φ.instFreshAt ↔
      sat (η.set ⟨Γ.node i, .bnd Γ.sd⟩ ⟨_, T, x⟩) φ := by
  have hη' := hη.addEntry (V := Γ.nodeView i) x
  have ho : Term.interp (η.set (Γ.nodeView i).newRoot ⟨_, T, x⟩) (Ctx.freshTm Γ i T) =
      some ⟨_, T, x⟩ :=
    (Term.interp_eta (V := (Γ.nodeView i).addEntry (.decl T)) T hη' _
      ((Γ.nodeView i).ty_newRoot T)).trans (if_pos rfl)
  rw [WFF.instFreshAt, sat_instAt (Model.full _) hη' _ _ ho, sat_mono, Ctx.sd_addEntryAt]
  exact (sat_agree φ (agree_slot_freshAt η Γ i T _ _)).symm

/-- A formula at a context of the tree reads the same at its place on the tree. -/
theorem sat_on {Mdl : Model.{0} σ} {C Γ : Ctx} (hx : Γ.In C) (φ : WFF σ Γ) (η : Env Mdl) :
    sat η (φ.wk (Ctx.inc_on hx)) ↔ sat η φ := sat_wk _ φ η

namespace TStmt

variable {C : Ctx} {w : Bool}

/-- ⭐**Craig's statement depends on the context only through its tree.** -/
theorem of_tree {C₁ C₂ : Ctx} (ht : C₁.tree = C₂.tree) {Δ Θ : List (Hyp σ)}
    (h : TStmt w C₁ Δ Θ) : TStmt w C₂ Δ Θ := by
  have hsd : C₁.sd = C₂.sd := by unfold Ctx.sd; rw [ht]
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  obtain ⟨I, hP⟩ := h Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ
    (fun y hy => ⟨by rw [ht]; exact (h₁ y hy).tree, (h₁ y hy).sd.trans hsd.symm⟩)
    (fun y hy => ⟨by rw [ht]; exact (h₂ y hy).tree, (h₂ y hy).sd.trans hsd.symm⟩)
  have hP' : I.M.Placed w C₂.tree C₂.sd := by rw [← ht, ← hsd]; exact hP
  exact ⟨⟨I.M, I.occ, fun Mdl η hη => I.right Mdl η (ht ▸ hη),
    fun Mdl η hη => I.left Mdl η (ht ▸ hη)⟩, hP'⟩

/-- The principal formula of an eigen rule in the first part: the premise's interpolant under a
    first-part binder of the new root. -/
theorem eigen_first {G : Ctx} (hG : G.tree = C.tree) {T : VarType}
    {Δ Θ A B Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} {e : Hyp σ}
    (he : e.1.tree.Le (G.addEntry (.decl T)).tree ∧ e.1.sd = C.sd ∧
      (e.1.focus = G.focus ∨ CoverAt G.focus e.1.focus ∨ (w = true ∧ G.focus ∈ e.1.past)))
    (ih : TStmt w (G.addEntry (.decl T)) (A ++ Δ) (B ++ Θ))
    (on : HypsIn (A ++ B) (G.addEntry (.decl T)))
    (hwit : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ →
      ¬ SomeSat η Θ₁ → (∃ o : Mdl.frame.Dom T (η.world G.focus),
        sat (η.set G.toView.newRoot ⟨_, T, o⟩) e.2) ∧
        ∀ o : Mdl.frame.Dom T (η.world G.focus), sat (η.set G.toView.newRoot ⟨_, T, o⟩) e.2 →
          AllSat (η.set G.toView.newRoot ⟨_, T, o⟩) A ∧
          ¬ SomeSat (η.set G.toView.newRoot ⟨_, T, o⟩) B)
    (hocc : ∀ r, Hyps.Occ r (A ++ B) → Hyps.Occ r (Δ₁ ++ Θ₁)) (sΔ : Δ ⊆ Δ₁ ++ Δ₂)
    (sΘ : Θ ⊆ Θ₁ ++ Θ₂) (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) :
    ∃ I : TItp C Δ₁ Θ₁ Δ₂ Θ₂, I.M.Placed w C.tree C.sd := by
  set C' := G.addEntry (.decl T)
  set V := G.toView
  have hsd : C'.sd = C.sd := (Ctx.sd_addEntry _ _).trans (by
    change G.tree.nextSlot = C.tree.nextSlot
    rw [hG])
  have hle : C.tree.Le C'.tree := by
    have := (G.le_addEntry (.decl T)).view.tree
    rwa [hG] at this
  have hinC : ∀ y : Hyp σ, y.1.In C → y.1.In C' := fun y hy => ⟨hy.tree.trans hle,
    hy.sd.trans hsd.symm⟩
  have hfresh : ¬ C.tree.Typed V.newRoot := by
    rw [← hG]; exact V.not_typed_newRoot
  obtain ⟨I, hP⟩ := ih (A ++ Δ₁) (B ++ Θ₁) Δ₂ Θ₂
    (fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ (List.mem_append_left _ hy)
      · rcases List.mem_append.mp (sΔ hy) with h | h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ h)
    (fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ (List.mem_append_left _ hy)
      · rcases List.mem_append.mp (sΘ hy) with h | h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ h)
    (fun y hy => by
      simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy | hy
      · exact on y (List.mem_append_left _ hy)
      · exact hinC y (h₁ y (List.mem_append_left _ hy))
      · exact on y (List.mem_append_right _ hy)
      · exact hinC y (h₁ y (List.mem_append_right _ hy)))
    (fun y hy => hinC y (h₂ y hy))
  have t₁ : ∀ y ∈ Δ₁ ++ Θ₁, y.1.tree.Le C.tree := fun y hy => (h₁ y hy).tree
  have t₂ : ∀ y ∈ Δ₂ ++ Θ₂, y.1.tree.Le C.tree := fun y hy => (h₂ y hy).tree
  refine ⟨I.bindFirst V.newRoot T e
    (fun Mdl η o hη => (show η.Fits G.tree from hG ▸ hη).addEntry (V := V) o)
    (fun Mdl η hη hΔ hΘ => ?_) (fun Mdl η o hη => ⟨?_, ?_⟩) (occ_addG hocc), ?_⟩
  · obtain ⟨hex, hall⟩ := hwit Mdl η hη hΔ hΘ
    refine ⟨hex, fun o he => ?_⟩
    obtain ⟨hA, hB⟩ := hall o he
    refine ⟨hA.append ((allSat_set_fresh (fun y hy => t₁ y (List.mem_append_left _ hy))
      hfresh _).mp hΔ), not_someSat_append hB fun h => hΘ ?_⟩
    exact (someSat_set_fresh (fun y hy => t₁ y (List.mem_append_right _ hy)) hfresh _).mpr h
  · exact allSat_set_fresh (fun y hy => t₂ y (List.mem_append_left _ hy)) hfresh _
  · exact someSat_set_fresh (fun y hy => t₂ y (List.mem_append_right _ hy)) hfresh _
  · obtain ⟨ℓ, hℓ⟩ := V.here
    refine ⟨ℓ, hG ▸ hℓ, by change Name.free V.nextName = _; rw [View.nextName_eq hℓ], ?_, he.2.1,
      he.2.2, ?_⟩
    · rw [← hG]; exact he.1
    · rw [← hG, ← hsd]
      exact hP

/-- ⭐**`∃ⁱL`**: the new root, at the walk node, bound in the part of the principal formula, its
    eigen formula the instance. -/
theorem exL {Γ : Ctx} {Δ Θ : List (Hyp σ)} {i : ℕ} {hi : i ≤ Γ.past.length} {T : VarType}
    {φ : WFF σ (Γ.bindAt i T)} (hw : i = 0 ∨ w = true)
    (h : ⟨Γ, .exAt i hi T φ⟩ ∈ Δ) (hx : Γ.In C)
    (ih : TStmt w ((Γ.on C hx).addEntryAt i (.decl T))
      ([⟨_, (φ.move ((Ctx.inc_on hx).moves.bindAt hi T)).instFreshAt⟩] ++ Δ) ([] ++ Θ)) :
    TStmt w C Δ Θ := by
  set a : Hyp σ :=
    ⟨(Γ.on C hx).addEntryAt i (.decl T),
      (φ.move ((Ctx.inc_on hx).moves.bindAt hi T)).instFreshAt⟩ with ha
  have on : HypsIn ([a] ++ []) (((Γ.on C hx).lone _ ((Γ.on C hx).has_node i)).addEntry
      (.decl T)) := fun y hy => by
    simp only [List.append_nil, List.mem_singleton] at hy
    rw [hy]; exact ⟨Tree.Le.refl _, rfl⟩
  have hocc : ∀ r, Hyps.Occ r ([a] ++ []) → (⟨Γ, .exAt i hi T φ⟩ : Hyp σ).2.Occ r := by
    rintro r ⟨y, hy, ho⟩
    simp only [List.append_nil, List.mem_singleton] at hy
    subst hy
    rw [ha] at ho
    exact (WFF.occ_move r _ φ).mp ((WFF.occ_instFreshAt r _).mp ho)
  have hw' : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → sat η (WFF.exAt i hi T φ) →
      (∃ o : Mdl.frame.Dom T (η.world (Γ.node i)),
        sat (η.set ((Γ.on C hx).nodeView i).newRoot ⟨_, T, o⟩) a.2) ∧
        ∀ o : Mdl.frame.Dom T (η.world (Γ.node i)),
          sat (η.set ((Γ.on C hx).nodeView i).newRoot ⟨_, T, o⟩) a.2 →
          AllSat (η.set ((Γ.on C hx).nodeView i).newRoot ⟨_, T, o⟩) [a] ∧
          ¬ SomeSat (η.set ((Γ.on C hx).nodeView i).newRoot ⟨_, T, o⟩) [] := by
    intro Mdl η hη hs
    obtain ⟨o, ho⟩ := (sat_on hx (WFF.exAt i hi T φ) η).mpr hs
    exact ⟨⟨o, (sat_instFreshAt (Γ := Γ.on C hx) _ hη o).mpr ho⟩,
      fun _ h' => ⟨allSat_one h', not_someSat_nil⟩⟩
  have he : a.1.tree.Le (((Γ.on C hx).lone _ ((Γ.on C hx).has_node i)).addEntry (.decl T)).tree ∧
      a.1.sd = C.sd ∧ (a.1.focus = (Γ.on C hx).node i ∨ CoverAt ((Γ.on C hx).node i) a.1.focus ∨
        (w = true ∧ (Γ.on C hx).node i ∈ a.1.past)) := by
    refine ⟨Tree.Le.refl _, Ctx.sd_addEntryAt _ _ _, ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hw.resolve_left (Nat.pos_iff_ne_zero.mp hpos),
        Ctx.node_mem_past (Γ.on C hx) hi hpos⟩)
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΔ h) with hm | hm
  · exact eigen_first (C := C) (G := (Γ.on C hx).lone _ ((Γ.on C hx).has_node i)) rfl
      he (of_tree (C₁ := (Γ.on C hx).addEntryAt i (.decl T))
        (C₂ := ((Γ.on C hx).lone _ ((Γ.on C hx).has_node i)).addEntry (.decl T)) rfl ih) on
      (fun Mdl η hη hΔ _ => hw' Mdl η hη (hΔ _ hm))
      (fun r h => ⟨_, List.mem_append_left _ hm, hocc r h⟩) sΔ sΘ h₁ h₂
  · obtain ⟨I, hP⟩ := eigen_first (C := C) (G := (Γ.on C hx).lone _ ((Γ.on C hx).has_node i)) rfl
      he (of_tree (C₁ := (Γ.on C hx).addEntryAt i (.decl T))
        (C₂ := ((Γ.on C hx).lone _ ((Γ.on C hx).has_node i)).addEntry (.decl T)) rfl ih) on
      (fun Mdl η hη hΔ _ => hw' Mdl η hη (hΔ _ hm))
      (fun r h => ⟨_, List.mem_append_left _ hm, hocc r h⟩) (sub_swap sΔ) (sub_swap sΘ) h₂ h₁
    exact ⟨I.swap, hP.neg⟩

/-- ⭐**`∀ⁱR`**: the new root, at the walk node, bound in the part of the principal formula, its
    eigen formula the failing instance. -/
theorem allR {Γ : Ctx} {Δ Θ : List (Hyp σ)} {i : ℕ} {hi : i ≤ Γ.past.length} {T : VarType}
    {φ : WFF σ (Γ.bindAt i T)} (hw : i = 0 ∨ w = true)
    (h : ⟨Γ, .allAt i hi T φ⟩ ∈ Θ) (hx : Γ.In C)
    (ih : TStmt w ((Γ.on C hx).addEntryAt i (.decl T))
      ([] ++ Δ) ([⟨_, (φ.move ((Ctx.inc_on hx).moves.bindAt hi T)).instFreshAt⟩] ++ Θ)) :
    TStmt w C Δ Θ := by
  set b : Hyp σ :=
    ⟨(Γ.on C hx).addEntryAt i (.decl T),
      (φ.move ((Ctx.inc_on hx).moves.bindAt hi T)).instFreshAt⟩ with hb
  have on : HypsIn ([] ++ [b]) (((Γ.on C hx).lone _ ((Γ.on C hx).has_node i)).addEntry
      (.decl T)) := fun y hy => by
    simp only [List.nil_append, List.mem_singleton] at hy
    rw [hy]; exact ⟨Tree.Le.refl _, rfl⟩
  have hocc : ∀ r, Hyps.Occ r ([] ++ [b]) → (⟨Γ, .allAt i hi T φ⟩ : Hyp σ).2.Occ r := by
    rintro r ⟨y, hy, ho⟩
    simp only [List.nil_append, List.mem_singleton] at hy
    subst hy
    rw [hb] at ho
    exact (WFF.occ_move r _ φ).mp ((WFF.occ_instFreshAt r _).mp ho)
  have hw' : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree →
      ¬ sat η (WFF.allAt i hi T φ) →
      (∃ o : Mdl.frame.Dom T (η.world (Γ.node i)),
        sat (η.set ((Γ.on C hx).nodeView i).newRoot ⟨_, T, o⟩) b.neg.2) ∧
        ∀ o : Mdl.frame.Dom T (η.world (Γ.node i)),
          sat (η.set ((Γ.on C hx).nodeView i).newRoot ⟨_, T, o⟩) b.neg.2 →
          AllSat (η.set ((Γ.on C hx).nodeView i).newRoot ⟨_, T, o⟩) [] ∧
          ¬ SomeSat (η.set ((Γ.on C hx).nodeView i).newRoot ⟨_, T, o⟩) [b] := by
    intro Mdl η hη hs
    have hs' : ¬ sat η ((WFF.allAt i hi T φ).wk (Ctx.inc_on hx)) := fun h' =>
      hs ((sat_on hx _ η).mp h')
    obtain ⟨o, ho⟩ := not_forall.mp hs'
    have h' : ¬ sat (η.set ((Γ.on C hx).nodeView i).newRoot ⟨_, T, o⟩) b.2 := fun h' =>
      ho ((sat_instFreshAt (Γ := Γ.on C hx) _ hη o).mp h')
    exact ⟨⟨o, h'⟩, fun _ h'' => ⟨allSat_nil, not_someSat_one h''⟩⟩
  have he : b.1.tree.Le (((Γ.on C hx).lone _ ((Γ.on C hx).has_node i)).addEntry (.decl T)).tree ∧
      b.1.sd = C.sd ∧ (b.1.focus = (Γ.on C hx).node i ∨ CoverAt ((Γ.on C hx).node i) b.1.focus ∨
        (w = true ∧ (Γ.on C hx).node i ∈ b.1.past)) := by
    refine ⟨Tree.Le.refl _, Ctx.sd_addEntryAt _ _ _, ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hw.resolve_left (Nat.pos_iff_ne_zero.mp hpos),
        Ctx.node_mem_past (Γ.on C hx) hi hpos⟩)
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΘ h) with hm | hm
  · exact eigen_first (C := C) (G := (Γ.on C hx).lone _ ((Γ.on C hx).has_node i)) (e := b.neg)
      rfl he (of_tree (C₁ := (Γ.on C hx).addEntryAt i (.decl T))
        (C₂ := ((Γ.on C hx).lone _ ((Γ.on C hx).has_node i)).addEntry (.decl T)) rfl ih) on
      (fun Mdl η hη _ hΘ => hw' Mdl η hη fun h' => hΘ ⟨_, hm, h'⟩)
      (fun r h => ⟨_, List.mem_append_right _ hm, hocc r h⟩) sΔ sΘ h₁ h₂
  · obtain ⟨I, hP⟩ := eigen_first (C := C) (G := (Γ.on C hx).lone _ ((Γ.on C hx).has_node i))
      (e := b.neg) rfl he (of_tree (C₁ := (Γ.on C hx).addEntryAt i (.decl T))
        (C₂ := ((Γ.on C hx).lone _ ((Γ.on C hx).has_node i)).addEntry (.decl T)) rfl ih) on
      (fun Mdl η hη _ hΘ => hw' Mdl η hη fun h' => hΘ ⟨_, hm, h'⟩)
      (fun r h => ⟨_, List.mem_append_right _ hm, hocc r h⟩) (sub_swap sΔ)
      (sub_swap sΘ) h₂ h₁
    exact ⟨I.swap, hP.neg⟩

end TStmt


/-! ## Rule content by soundness -/

/-- What a small cut-free derivation proves holds. -/
theorem sat_of_der {C : Ctx} {Δ : List (Hyp σ)} {y : Hyp σ} (hΔ : HypsIn Δ C) (hy : y.1.In C)
    (d : Nonempty (Der σ false C Δ [y])) {Mdl : Model.{0} σ} {η : Env Mdl} (hη : η.Fits C.tree)
    (hs : AllSat η Δ) : sat η y.2 := by
  obtain ⟨d⟩ := d
  obtain ⟨z, hz, hz'⟩ := d.sound hΔ (hypsIn_one hy) Mdl η hη hs
  rw [List.mem_singleton.mp hz] at hz'
  exact hz'

/-- A left rule's addition holds wherever its principal formula does. -/
theorem sat_left_rule {C : Ctx} {x a : Hyp σ} (hx : x.1.In C) (ha : a.1.In C)
    (rule : ∀ {Δ Θ : List (Hyp σ)}, x ∈ Δ → Der σ false C (a :: Δ) Θ → Der σ false C Δ Θ)
    {Mdl : Model.{0} σ} {η : Env Mdl} (hη : η.Fits C.tree) (hs : sat η x.2) : sat η a.2 := by
  obtain ⟨d⟩ := Der.axSame (k := false) (Δ := a :: [x]) (Θ := [a]) (Γ := a.1) (φ := a.2)
    List.mem_cons_self List.mem_cons_self ha
  exact sat_of_der (hypsIn_one hx) ha ⟨rule List.mem_cons_self d⟩ hη (allSat_one hs)

/-- A right rule's addition fails wherever its principal formula does. -/
theorem sat_right_rule {C : Ctx} {x a : Hyp σ} (hx : x.1.In C) (ha : a.1.In C)
    (rule : ∀ {Δ Θ : List (Hyp σ)}, x ∈ Θ → Der σ false C Δ (a :: Θ) → Der σ false C Δ Θ)
    {Mdl : Model.{0} σ} {η : Env Mdl} (hη : η.Fits C.tree) (hs : sat η a.2) : sat η x.2 := by
  obtain ⟨d⟩ := Der.axSame (k := false) (Δ := [a]) (Θ := a :: [x]) (Γ := a.1) (φ := a.2)
    List.mem_cons_self List.mem_cons_self ha
  exact sat_of_der (hypsIn_one ha) hx ⟨rule List.mem_cons_self d⟩ hη (allSat_one hs)

/-! ## Facts without relation symbols -/

/-- `≡` uses no relation symbols. -/
theorem WFF.occ_eqH (r : σ.RelSyms) : ∀ (T : VarType) {Γ : Ctx} (t s : Term σ Γ.toView T),
    ¬ (WFF.eqH T t s).Occ r
  | .Var, _, _, _ => fun h => h
  | .VTypeOne, _, _, _ => fun h => h
  | .VTypeProd A B, _, .pair t₁ _, .pair s₁ _ => fun h =>
      h.elim (WFF.occ_eqH r A t₁ s₁) (WFF.occ_eqH r B _ _)
  | .VTypeBox A, _, .boxtm _, .boxtm _ => WFF.occ_eqH r A _ _
  | .VTypeDia A, _, .diatm _ _ _, .diatm _ _ _ => fun h => by
      rcases h with (h | h) | h
      · exact h
      · exact h
      · exact WFF.occ_eqH r A _ _ h

/-- What a strong law says uses no relation symbols. -/
theorem Cover.occ_says (r : σ.RelSyms) {Γ : Ctx} {p q : Pos} {T U : VarType}
    (c : Cover Γ.tree p q T U) (hq : q = Γ.focus) (o : VarSymb) (ho : Γ.tree.Ref o T)
    (hp : o.pos = p) (n : Term σ Γ.toView U) : ¬ (c.says hq o ho hp n).Occ r := by
  cases c with
  | box => exact WFF.occ_eqH r _ _ _
  | dia => exact WFF.occ_eqH r _ _ _
  | liftB => exact WFF.occ_eqH r _ _ _
  | liftD => exact WFF.occ_eqH r _ _ _
  | ext => intro h; simp [Cover.says, WFF.Occ] at h

theorem Cover.occ_fact (r : σ.RelSyms) {Γ : Ctx} {q : Pos} {T U : VarType}
    (c : Cover Γ.tree Γ.focus q T U) (hq : Γ.tree.Has q) (n : Term σ (Γ.toView.at q hq) U) :
    ¬ (c.fact hq n).2.Occ r :=
  Cover.occ_says r _ rfl _ _ rfl _

namespace TStmt

variable {C : Ctx} {w : Bool}

/-! ## Axioms -/

theorem ax {Δ Θ : List (Hyp σ)} {x y : Hyp σ} (hat : x.2.IsAtom) (hl : x ∈ Δ) (hr : y ∈ Θ)
    (e : Hyp.Equiv C x y) : TStmt w C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΔ hl) with hl | hl <;>
    rcases List.mem_append.mp (sΘ hr) with hr | hr
  · exact ⟨TItp.axFirst hat hl hr e h₁, trivial⟩
  · exact ⟨TItp.axCross hat hl hr e h₁ h₂, Tree.Le.refl _, rfl, rfl,
      (Hyp.atPlace hat (h₁ x (List.mem_append_left _ hl))).choose_spec.1.upFree⟩
  · exact ⟨TItp.axCross' hat hl hr e h₁ h₂, Tree.Le.refl _, rfl, rfl,
      (Hyp.atPlace hat (h₂ x (List.mem_append_left _ hl))).choose_spec.1.upFree, trivial⟩
  · exact ⟨TItp.axSecond hat hl hr e h₂, trivial⟩

theorem botL {Γ : Ctx} {Δ Θ : List (Hyp σ)} (hl : ⟨Γ, (.bot : WFF σ Γ)⟩ ∈ Δ) :
    TStmt w C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ _ _ _
  rcases List.mem_append.mp (sΔ hl) with h | h
  · exact ⟨TItp.botFirst h, trivial⟩
  · exact ⟨TItp.botSecond h, trivial⟩

theorem topR {Γ : Ctx} {Δ Θ : List (Hyp σ)} (hr : ⟨Γ, (.top : WFF σ Γ)⟩ ∈ Θ) :
    TStmt w C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ _ sΘ _ _
  rcases List.mem_append.mp (sΘ hr) with h | h
  · exact ⟨TItp.topFirst h, trivial⟩
  · exact ⟨TItp.topSecond h, trivial⟩

/-! ## Propositional rules and `⇑` -/

variable {Γ : Ctx} {Δ Θ : List (Hyp σ)}

theorem andL {φ ψ : WFF σ Γ} (hΓ : Γ.In C) (h : ⟨Γ, φ.and ψ⟩ ∈ Δ)
    (ih : TStmt w C (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Δ) Θ) : TStmt w C Δ Θ :=
  oneL (A := [⟨Γ, φ⟩, ⟨Γ, ψ⟩]) (B := []) h (hypsIn_two hΓ hΓ)
    (fun _ _ _ hs => ⟨allSat_two hs.1 hs.2, not_someSat_nil⟩) (fun _ ho => occ_two ho) ih

theorem andR {φ ψ : WFF σ Γ} (hΓ : Γ.In C) (h : ⟨Γ, φ.and ψ⟩ ∈ Θ)
    (ih₁ : TStmt w C Δ (⟨Γ, φ⟩ :: Θ)) (ih₂ : TStmt w C Δ (⟨Γ, ψ⟩ :: Θ)) : TStmt w C Δ Θ :=
  twoR (A₁ := []) (B₁ := [⟨Γ, φ⟩]) (A₂ := []) (B₂ := [⟨Γ, ψ⟩]) h (hypsIn_one hΓ)
    (hypsIn_one hΓ)
    (fun _ η _ hs => by
      by_cases h1 : sat η φ
      · exact Or.inr ⟨allSat_nil, not_someSat_one fun h2 => hs ⟨h1, h2⟩⟩
      · exact Or.inl ⟨allSat_nil, not_someSat_one h1⟩)
    (fun _ ho => Or.inl (occ_one ho)) (fun _ ho => Or.inr (occ_one ho)) ih₁ ih₂

theorem orL {φ ψ : WFF σ Γ} (hΓ : Γ.In C) (h : ⟨Γ, φ.or ψ⟩ ∈ Δ)
    (ih₁ : TStmt w C (⟨Γ, φ⟩ :: Δ) Θ) (ih₂ : TStmt w C (⟨Γ, ψ⟩ :: Δ) Θ) : TStmt w C Δ Θ :=
  twoL (A₁ := [⟨Γ, φ⟩]) (B₁ := []) (A₂ := [⟨Γ, ψ⟩]) (B₂ := []) h (hypsIn_one hΓ)
    (hypsIn_one hΓ)
    (fun _ _ _ hs => Or.imp (fun h => ⟨allSat_one h, not_someSat_nil⟩)
      (fun h => ⟨allSat_one h, not_someSat_nil⟩) hs)
    (fun _ ho => Or.inl (occ_one ho)) (fun _ ho => Or.inr (occ_one ho)) ih₁ ih₂

theorem orR {φ ψ : WFF σ Γ} (hΓ : Γ.In C) (h : ⟨Γ, φ.or ψ⟩ ∈ Θ)
    (ih : TStmt w C Δ (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Θ)) : TStmt w C Δ Θ :=
  oneR (A := []) (B := [⟨Γ, φ⟩, ⟨Γ, ψ⟩]) h (hypsIn_two hΓ hΓ)
    (fun _ _ _ hs => ⟨allSat_nil, not_someSat_two (fun h => hs (Or.inl h))
      (fun h => hs (Or.inr h))⟩) (fun _ ho => occ_two ho) ih

theorem impL {φ ψ : WFF σ Γ} (hΓ : Γ.In C) (h : ⟨Γ, φ.imp ψ⟩ ∈ Δ)
    (ih₁ : TStmt w C Δ (⟨Γ, φ⟩ :: Θ)) (ih₂ : TStmt w C (⟨Γ, ψ⟩ :: Δ) Θ) : TStmt w C Δ Θ :=
  twoL (A₁ := []) (B₁ := [⟨Γ, φ⟩]) (A₂ := [⟨Γ, ψ⟩]) (B₂ := []) h (hypsIn_one hΓ)
    (hypsIn_one hΓ)
    (fun _ η _ hs => by
      by_cases h1 : sat η φ
      · exact Or.inr ⟨allSat_one (hs h1), not_someSat_nil⟩
      · exact Or.inl ⟨allSat_nil, not_someSat_one h1⟩)
    (fun _ ho => Or.inl (occ_one ho)) (fun _ ho => Or.inr (occ_one ho)) ih₁ ih₂

theorem impR {φ ψ : WFF σ Γ} (hΓ : Γ.In C) (h : ⟨Γ, φ.imp ψ⟩ ∈ Θ)
    (ih : TStmt w C (⟨Γ, φ⟩ :: Δ) (⟨Γ, ψ⟩ :: Θ)) : TStmt w C Δ Θ :=
  oneR (A := [⟨Γ, φ⟩]) (B := [⟨Γ, ψ⟩]) h (hypsIn_two hΓ hΓ)
    (fun _ η _ hs => by
      by_cases h1 : sat η φ
      · exact ⟨allSat_one h1, not_someSat_one fun h2 => hs fun _ => h2⟩
      · exact (hs fun h' => (h1 h').elim).elim)
    (fun _ ho => occ_two ho) ih

theorem upL (hΓ : Γ.In C) (hh : Γ.past ≠ []) {φ : WFF σ (Γ.down hh)} (h : ⟨Γ, .up hh φ⟩ ∈ Δ)
    (ih : TStmt w C (⟨Γ.down hh, φ⟩ :: Δ) Θ) : TStmt w C Δ Θ :=
  oneL (A := [⟨Γ.down hh, φ⟩]) (B := []) h (hypsIn_one (a := ⟨Γ.down hh, φ⟩) ⟨hΓ.tree, hΓ.sd⟩)
    (fun _ _ _ hs => ⟨allSat_one hs, not_someSat_nil⟩)
    (fun _ ho => occ_one (a := ⟨Γ.down hh, φ⟩) ho) ih

theorem upR (hΓ : Γ.In C) (hh : Γ.past ≠ []) {φ : WFF σ (Γ.down hh)} (h : ⟨Γ, .up hh φ⟩ ∈ Θ)
    (ih : TStmt w C Δ (⟨Γ.down hh, φ⟩ :: Θ)) : TStmt w C Δ Θ :=
  oneR (A := []) (B := [⟨Γ.down hh, φ⟩]) h (hypsIn_one (a := ⟨Γ.down hh, φ⟩) ⟨hΓ.tree, hΓ.sd⟩)
    (fun _ _ _ hs => ⟨allSat_nil, not_someSat_one hs⟩)
    (fun _ ho => occ_one (a := ⟨Γ.down hh, φ⟩) ho) ih

/-! ## Instances, moves and witnesses on the same tree -/

theorem allL {i : ℕ} {hi : i ≤ Γ.past.length} {T : VarType} {φ : WFF σ (Γ.bindAt i T)}
    (h : ⟨Γ, .allAt i hi T φ⟩ ∈ Δ) (hx : Γ.In C) (t : Term σ ((Γ.on C hx).nodeView i) T)
    (ih : TStmt w C (⟨Γ.on C hx, (φ.move ((Ctx.inc_on hx).moves.bindAt hi T)).instAt t⟩ :: Δ)
      Θ) : TStmt w C Δ Θ :=
  oneL (A := [⟨Γ.on C hx, (φ.move ((Ctx.inc_on hx).moves.bindAt hi T)).instAt t⟩]) (B := []) h
    (hypsIn_one (Proof.on_in Γ hx))
    (fun _ _ hη hs => ⟨allSat_one (sat_left_rule (x := ⟨Γ, .allAt i hi T φ⟩) hx
      (Proof.on_in Γ hx) (fun h' d => .allL h' hx t d) hη hs), not_someSat_nil⟩)
    (fun r ho => (WFF.occ_move r _ φ).mp ((WFF.occ_instAt r _ t).mp (occ_one ho))) ih

theorem exR {i : ℕ} {hi : i ≤ Γ.past.length} {T : VarType} {φ : WFF σ (Γ.bindAt i T)}
    (h : ⟨Γ, .exAt i hi T φ⟩ ∈ Θ) (hx : Γ.In C) (t : Term σ ((Γ.on C hx).nodeView i) T)
    (ih : TStmt w C Δ (⟨Γ.on C hx, (φ.move ((Ctx.inc_on hx).moves.bindAt hi T)).instAt t⟩ ::
      Θ)) : TStmt w C Δ Θ :=
  oneR (A := []) (B := [⟨Γ.on C hx, (φ.move ((Ctx.inc_on hx).moves.bindAt hi T)).instAt t⟩]) h
    (hypsIn_one (Proof.on_in Γ hx))
    (fun _ _ hη hs => ⟨allSat_nil, not_someSat_one fun h' => hs (sat_right_rule
      (x := ⟨Γ, .exAt i hi T φ⟩) hx (Proof.on_in Γ hx) (fun h' d => .exR h' hx t d) hη h')⟩)
    (fun r ho => (WFF.occ_move r _ φ).mp ((WFF.occ_instAt r _ t).mp (occ_one ho))) ih

theorem boxL {φ : WFF σ Γ.push} (h : ⟨Γ, .box φ⟩ ∈ Δ) (hx : Γ.In C) {l : Pos}
    (ha : C.tree.Arrow Γ.focus l)
    (ih : TStmt w C (⟨(Γ.on C hx).go l ha, φ.goto (Ctx.inc_on hx) ha (C.thawed l ha.has.2)⟩ :: Δ)
      Θ) : TStmt w C Δ Θ :=
  oneL (A := [⟨(Γ.on C hx).go l ha, φ.goto (Ctx.inc_on hx) ha (C.thawed l ha.has.2)⟩]) (B := [])
    h (hypsIn_one (a := ⟨(Γ.on C hx).go l ha, _⟩) ⟨Tree.Le.refl _, rfl⟩)
    (fun _ _ hη hs => ⟨allSat_one (sat_left_rule (x := ⟨Γ, .box φ⟩) hx
      (a := ⟨(Γ.on C hx).go l ha, _⟩) ⟨Tree.Le.refl _, rfl⟩
      (fun h' d => .boxL h' hx ha d) hη hs), not_someSat_nil⟩)
    (fun r ho => (WFF.occ_move r _ φ).mp (occ_one ho)) ih

theorem optR {y : VarSymb} {hy : ∃ X, Γ.Wit y X} {φ : WFF σ (Γ.openW y hy)}
    (h : ⟨Γ, .optx y hy φ⟩ ∈ Θ) (hx : Γ.In C) (hy' : ∃ X, (Γ.on C hx).Wit (y.move fun p => p) X)
    (ho : (Γ.on C hx).tree.Opened (y.move fun p => p))
    (ih : TStmt w C Δ (⟨Γ.on C hx,
      (φ.move ((Ctx.inc_on hx).moves.openW y hy hy')).mono (Ctx.openW_le hy' ho)⟩ :: Θ)) :
    TStmt w C Δ Θ :=
  oneR (A := []) (B := [⟨Γ.on C hx,
      (φ.move ((Ctx.inc_on hx).moves.openW y hy hy')).mono (Ctx.openW_le hy' ho)⟩]) h
    (hypsIn_one (Proof.on_in Γ hx))
    (fun _ _ hη hs => ⟨allSat_nil, not_someSat_one fun h' => hs (sat_right_rule
      (x := ⟨Γ, .optx y hy φ⟩) hx (Proof.on_in Γ hx) (fun h' d => .optR h' hx hy' ho d) hη h')⟩)
    (fun r ho' => (WFF.occ_move r _ φ).mp ((WFF.occ_mono r _ _).mp (occ_one ho'))) ih

theorem refl (hx : Γ.In C) (t : Term σ (Γ.on C hx).toView .Var)
    (ih : TStmt w C (⟨Γ.on C hx, .eq t t⟩ :: Δ) Θ) : TStmt w C Δ Θ :=
  zero (A := [⟨Γ.on C hx, .eq t t⟩]) (B := []) (hypsIn_one (Proof.on_in Γ hx))
    (fun _ _ hη => by
      refine ⟨allSat_one ?_, not_someSat_nil⟩
      obtain ⟨d⟩ := Der.axSame (k := false) (C := C) (Δ := [⟨Γ.on C hx, .eq t t⟩])
        (Θ := [⟨Γ.on C hx, .eq t t⟩]) List.mem_cons_self List.mem_cons_self (Proof.on_in Γ hx)
      exact sat_of_der (Δ := []) (fun _ h => by cases h) (Proof.on_in Γ hx) ⟨.refl hx t d⟩ hη
        allSat_nil)
    (fun _ ho => occ_one ho) ih

/-! ## Replacement -/

/-- ⭐**Replacement across the parts**: the equation in the first part, the atom in the second.
    The equation, read at its place, joins the interpolant. -/
theorem replCross (hx : Γ.In C) {φ : WFF σ ((Γ.on C hx).bind .Var)} (hφ : φ.IsAtom)
    (s t : Term σ (Γ.on C hx).toView .Var) {e a : Hyp σ} {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}
    (he : e ∈ Δ₁) (ha : a ∈ Δ₂) (hee : Hyp.Equiv C e ⟨Γ.on C hx, .eq s t⟩)
    (haa : Hyp.Equiv C a ⟨Γ.on C hx, φ.inst s⟩)
    (ih : TStmt w C (⟨Γ.on C hx, φ.inst t⟩ :: Δ) Θ) (sΔ : Δ ⊆ Δ₁ ++ Δ₂) (sΘ : Θ ⊆ Θ₁ ++ Θ₂)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) :
    ∃ I : TItp C Δ₁ Θ₁ Δ₂ Θ₂, I.M.Placed w C.tree C.sd := by
  have ho := Proof.on_in Γ hx
  obtain ⟨I, hP⟩ := ih Δ₁ Θ₁ (⟨Γ.on C hx, φ.inst t⟩ :: Δ₂) Θ₂
    (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_append_right _ List.mem_cons_self
      · rcases List.mem_append.mp (sΔ hy) with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
    sΘ h₁
    (fun y hy => by
      simp only [List.cons_append, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ho
      · exact h₂ y hy)
  obtain ⟨ψ, hψ, ⟨e'⟩⟩ := Hyp.atPlace (x := ⟨Γ.on C hx, .eq s t⟩) trivial ho
  have hPl : (⟨_, ψ⟩ : Hyp σ).1.In C := ⟨Tree.Le.refl _, rfl⟩
  have hatE : e.2.IsAtom := (Hyp.Equiv.isAtom hee).mpr trivial
  refine ⟨⟨.and (.atom ⟨_, ψ⟩) I.M, fun r hr => ?_, fun Mdl η hη hΔ => ?_,
    fun Mdl η hη hΔ hM => ?_⟩, ⟨Tree.Le.refl _, rfl, rfl, hψ.upFree⟩, hP⟩
  · obtain ⟨y, hy, hoc⟩ := hr
    rcases List.mem_append.mp hy with hy | hy
    · rw [List.mem_singleton.mp hy] at hoc
      exact ((Hyp.Equiv.occ r e').mp hoc).elim
    · obtain ⟨o₁, z, hz, hz'⟩ := I.occ r ⟨y, hy, hoc⟩
      refine ⟨o₁, ?_⟩
      simp only [List.cons_append, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨a, List.mem_append_left _ ha, (Hyp.Equiv.occ r haa).mpr
          ((WFF.occ_inst r φ s).mpr ((WFF.occ_inst r φ t).mp hz'))⟩
      · exact ⟨z, hz, hz'⟩
  · rcases I.right Mdl η hη hΔ with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(hee.trans e'.symm).sat_of hatE (h₁ e (List.mem_append_left _ he)) hPl hη
        (hΔ e he), h⟩
  · obtain ⟨hψs, hM'⟩ := hM
    obtain ⟨d⟩ := Der.axSame (k := false) (C := C)
      (Δ := [⟨Γ.on C hx, φ.inst t⟩, ⟨_, ψ⟩, a]) (Θ := [⟨Γ.on C hx, φ.inst t⟩])
      List.mem_cons_self List.mem_cons_self ho
    have hft : sat η (φ.inst t) := sat_of_der (Δ := [⟨_, ψ⟩, a])
      (hypsIn_two hPl (h₂ a (List.mem_append_left _ ha))) ho
      ⟨Der.repl hx hφ s t List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) e' haa d⟩
      hη (allSat_two hψs (hΔ a ha))
    refine I.left Mdl η hη (fun y hy => ?_) hM'
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hft
    · exact hΔ y hy

/-- ⭐**Replacement.** -/
theorem repl (hx : Γ.In C) {φ : WFF σ ((Γ.on C hx).bind .Var)} (hφ : φ.IsAtom)
    (s t : Term σ (Γ.on C hx).toView .Var) {e a : Hyp σ} (he : e ∈ Δ) (ha : a ∈ Δ)
    (hee : Hyp.Equiv C e ⟨Γ.on C hx, .eq s t⟩) (haa : Hyp.Equiv C a ⟨Γ.on C hx, φ.inst s⟩)
    (ih : TStmt w C (⟨Γ.on C hx, φ.inst t⟩ :: Δ) Θ) : TStmt w C Δ Θ := by
  have ho := Proof.on_in Γ hx
  have same : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), e ∈ Δ₁ → a ∈ Δ₁ → Δ ⊆ Δ₁ ++ Δ₂ →
      Θ ⊆ Θ₁ ++ Θ₂ → HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C →
      ∃ I : TItp C Δ₁ Θ₁ Δ₂ Θ₂, I.M.Placed w C.tree C.sd := by
    intro Δ₁ Θ₁ Δ₂ Θ₂ he₁ ha₁ sΔ sΘ h₁ h₂
    obtain ⟨d⟩ := Der.axSame (k := false) (C := C)
      (Δ := [⟨Γ.on C hx, φ.inst t⟩, e, a]) (Θ := [⟨Γ.on C hx, φ.inst t⟩])
      List.mem_cons_self List.mem_cons_self ho
    exact one_firstG (A := [⟨Γ.on C hx, φ.inst t⟩]) (B := []) ih (hypsIn_one ho)
      (fun Mdl η hη hΔ _ => ⟨allSat_one (sat_of_der (Δ := [e, a])
        (hypsIn_two (h₁ e (List.mem_append_left _ he₁)) (h₁ a (List.mem_append_left _ ha₁))) ho
        ⟨Der.repl hx hφ s t List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hee
          haa d⟩ hη (allSat_two (hΔ e he₁) (hΔ a ha₁))), not_someSat_nil⟩)
      (fun r h => ⟨a, List.mem_append_left _ ha₁, (Hyp.Equiv.occ r haa).mpr
        ((WFF.occ_inst r φ s).mpr ((WFF.occ_inst r φ t).mp (occ_one h)))⟩) sΔ sΘ h₁ h₂
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΔ he) with he' | he' <;>
    rcases List.mem_append.mp (sΔ ha) with ha' | ha'
  · exact same _ _ _ _ he' ha' sΔ sΘ h₁ h₂
  · exact replCross hx hφ s t he' ha' hee haa ih sΔ sΘ h₁ h₂
  · obtain ⟨I, hP⟩ := replCross hx hφ s t he' ha' hee haa ih (sub_swap sΔ) (sub_swap sΘ) h₂ h₁
    exact ⟨I.swap, hP.neg⟩
  · obtain ⟨I, hP⟩ := same _ _ _ _ he' ha' (sub_swap sΔ) (sub_swap sΘ) h₂ h₁
    exact ⟨I.swap, hP.neg⟩

/-! ## The strong laws -/

/-- ⭐**`cover`**: a new root at `p`, bound in the first part with the fact as its eigen formula;
    the model's laws give the witness. -/
theorem cover {p q : Pos} {T U : VarType} (hp : C.tree.Has p)
    (c : Cover (C.lone p hp).tree p q T U) (hq : C.tree.Has q)
    (n : Term σ ((C.lone p hp).toView.at q hq) U)
    (ih : TStmt w ((C.lone p hp).addEntry (.decl T)) (c.fact hq n :: Δ) Θ) : TStmt w C Δ Θ :=
  fun _ _ _ _ sΔ sΘ h₁ h₂ =>
    eigen_first (C := C) (G := C.lone p hp) rfl (A := [c.fact hq n]) (B := [])
      ⟨Tree.Le.refl _, Ctx.sd_addEntry _ _, Or.inr (Or.inl ⟨_, _, _, ⟨c⟩⟩)⟩ ih
      (hypsIn_one ⟨Tree.Le.refl _, rfl⟩)
      (fun Mdl _ hη _ _ => by
        obtain ⟨o, ho⟩ := Cover.sound Mdl.full c hq n hη
        exact ⟨⟨o, ho⟩, fun _ h' => ⟨allSat_one h', not_someSat_nil⟩⟩)
      (fun r h => (Cover.occ_fact r c hq n (occ_one h)).elim) sΔ sΘ h₁ h₂

/-! ## Openings -/

/-- `◇⁰L` with its principal formula in the first part: the premise's interpolant under an
    opening of the witness. -/
theorem opt_first {y : VarSymb} {hy : ∃ X, Γ.Wit y X} {φ : WFF σ (Γ.openW y hy)} (hx : Γ.In C)
    (hy' : ∃ X, (Γ.on C hx).Wit (y.move fun p => p) X) {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}
    (h : ⟨Γ, .optx y hy φ⟩ ∈ Δ₁)
    (ih : TStmt w ((Γ.on C hx).openW _ hy')
      (⟨_, φ.move ((Ctx.inc_on hx).moves.openW y hy hy')⟩ :: Δ) Θ)
    (sΔ : Δ ⊆ Δ₁ ++ Δ₂) (sΘ : Θ ⊆ Θ₁ ++ Θ₂)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) :
    ∃ I : TItp C Δ₁ Θ₁ Δ₂ Θ₂, I.M.Placed w C.tree C.sd := by
  set C' := (Γ.on C hx).openW _ hy'
  have hsd : C'.sd = C.sd := Ctx.sd_openW _ _ _
  have hle : C.tree.Le C'.tree := ((Γ.on C hx).le_openW _ hy').view.tree
  have hinC : ∀ z : Hyp σ, z.1.In C → z.1.In C' := fun z hz =>
    ⟨hz.tree.trans hle, hz.sd.trans hsd.symm⟩
  obtain ⟨I, hP⟩ := ih (⟨_, φ.move ((Ctx.inc_on hx).moves.openW y hy hy')⟩ :: Δ₁) Θ₁ Δ₂ Θ₂
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_append_left _ List.mem_cons_self
      · rcases List.mem_append.mp (sΔ hz) with h' | h'
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ h')
        · exact List.mem_append_right _ h')
    sΘ
    (fun z hz => by
      simp only [List.cons_append, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Ctx.In.refl _
      · exact hinC z (h₁ z hz))
    (fun z hz => hinC z (h₂ z hz))
  have hread : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), sat η (WFF.optx y hy φ) →
      (η.get (y.move fun p => p)).isSome ∧
        sat η (φ.move ((Ctx.inc_on hx).moves.openW y hy hy')) :=
    fun _ η hs => (sat_wk (Ctx.inc_on hx) (WFF.optx y hy φ) η).mpr hs
  refine ⟨⟨.opn (y.move fun p => p) true I.M, fun r ho => ?_, fun Mdl η hη hΔ => ?_,
    fun Mdl η hη hΔ hM => ?_⟩, ?_⟩
  · obtain ⟨o₁, o₂⟩ := I.occ r ho
    refine ⟨?_, o₂⟩
    obtain ⟨z, hz, hz'⟩ := o₁
    simp only [List.cons_append, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨_, List.mem_append_left _ h, (WFF.occ_move r _ φ).mp hz'⟩
    · exact ⟨z, hz, hz'⟩
  · obtain ⟨hs, ha⟩ := hread Mdl η (hΔ _ h)
    have hη' : η.Fits C'.tree := hη.openW (V := (Γ.on C hx).toView) hy' hs
    rcases I.right Mdl η hη' (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ha
        · exact hΔ z hz) with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨hs, h'⟩
  · exact I.left Mdl η (hη.openW (V := (Γ.on C hx).toView) hy' hM.1) hΔ hM.2
  · obtain ⟨X, hX⟩ := hy'
    refine ⟨⟨X, hX.2⟩, ?_⟩
    rw [hX.1, ← hsd]
    exact hP

/-- ⭐**`◇⁰L`**: the witness opened in the interpolant too, in the part of the principal
    formula. -/
theorem optL {y : VarSymb} {hy : ∃ X, Γ.Wit y X} {φ : WFF σ (Γ.openW y hy)}
    (h : ⟨Γ, .optx y hy φ⟩ ∈ Δ) (hx : Γ.In C) (hy' : ∃ X, (Γ.on C hx).Wit (y.move fun p => p) X)
    (ih : TStmt w ((Γ.on C hx).openW _ hy')
      (⟨_, φ.move ((Ctx.inc_on hx).moves.openW y hy hy')⟩ :: Δ) Θ) : TStmt w C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΔ h) with hm | hm
  · exact opt_first hx hy' hm ih sΔ sΘ h₁ h₂
  · obtain ⟨I, hP⟩ := opt_first hx hy' hm ih (sub_swap sΔ) (sub_swap sΘ) h₂ h₁
    exact ⟨I.swap, hP.neg⟩

/-! ## Closing a branch -/

section Agree

variable {Mdl : Model.{0} σ} {η η' : Env Mdl}

theorem allSat_agree {L : Tree} (ag : Env.Agree L η η') {H : List (Hyp σ)}
    (hH : ∀ y ∈ H, y.1.tree.Le L) : AllSat η H ↔ AllSat η' H :=
  ⟨fun h y hy => (sat_agree y.2 (ag.anti (hH y hy))).mp (h y hy),
    fun h y hy => (sat_agree y.2 (ag.anti (hH y hy))).mpr (h y hy)⟩

theorem someSat_agree {L : Tree} (ag : Env.Agree L η η') {H : List (Hyp σ)}
    (hH : ∀ y ∈ H, y.1.tree.Le L) : SomeSat η H ↔ SomeSat η' H :=
  ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, (sat_agree y.2 (ag.anti (hH y hy))).mp h⟩,
    fun ⟨y, hy, h⟩ => ⟨y, hy, (sat_agree y.2 (ag.anti (hH y hy))).mpr h⟩⟩

end Agree

/-- ⭐**`□R` with its principal formula in the first part**: the premise's interpolant under the
    new branch, a first-part (`◇`) branch. -/
theorem box_first {Γ : Ctx} {φ : WFF σ Γ.push} (hx : Γ.In C) {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}
    (h : ⟨Γ, .box φ⟩ ∈ Θ₁)
    (ih : TStmt w (Γ.on C hx).push Δ (⟨_, φ.move ((Ctx.inc_on hx).moves.push)⟩ :: Θ))
    (sΔ : Δ ⊆ Δ₁ ++ Δ₂) (sΘ : Θ ⊆ Θ₁ ++ Θ₂) (h₁ : HypsIn (Δ₁ ++ Θ₁) C)
    (h₂ : HypsIn (Δ₂ ++ Θ₂) C) : ∃ I : TItp C Δ₁ Θ₁ Δ₂ Θ₂, I.M.Placed w C.tree C.sd := by
  set V := (Γ.on C hx).toView
  have hC : C.In (Γ.on C hx).push := ⟨V.tree_push false, rfl⟩
  obtain ⟨I, hP⟩ := ih Δ₁ (⟨_, φ.move ((Ctx.inc_on hx).moves.push)⟩ :: Θ₁) Δ₂ Θ₂ sΔ
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_append_left _ List.mem_cons_self
      · rcases List.mem_append.mp (sΘ hz) with h' | h'
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ h')
        · exact List.mem_append_right _ h')
    (fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · exact (h₁ z (List.mem_append_left _ hz)).trans hC
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact Ctx.In.refl _
        · exact (h₁ z (List.mem_append_right _ hz)).trans hC)
    (fun z hz => (h₂ z hz).trans hC)
  have hfresh : ¬ C.tree.Has V.new := V.not_has_new
  have t₁ : ∀ y ∈ Δ₁ ++ Θ₁, y.1.tree.Le C.tree := fun y hy => (h₁ y hy).tree
  have t₂ : ∀ y ∈ Δ₂ ++ Θ₂, y.1.tree.Le C.tree := fun y hy => (h₂ y hy).tree
  refine ⟨⟨.branch Γ.focus V.new true I.M, fun r ho => ?_, fun Mdl η hη hΔ => ?_,
    fun Mdl η hη hΔ hM => ?_⟩, V.here, hfresh, ⟨_, rfl, fun q hq => V.good.boxes q hq⟩,
    fun q hq => V.not_below_bd hq, hP⟩
  · obtain ⟨o₁, o₂⟩ := I.occ r ho
    refine ⟨?_, o₂⟩
    obtain ⟨z, hz, hz'⟩ := o₁
    rcases List.mem_append.mp hz with hz | hz
    · exact ⟨z, List.mem_append_left _ hz, hz'⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨_, List.mem_append_right _ h, (WFF.occ_move r _ φ).mp hz'⟩
      · exact ⟨z, List.mem_append_right _ hz, hz'⟩
  · by_cases hΘ : SomeSat η Θ₁
    · exact Or.inl hΘ
    · have hb : ¬ ∀ v, Mdl.frame.R (η.world Γ.focus) v →
          sat (η.push V.new v) (φ.move ((Ctx.inc_on hx).moves.push)) := fun hs =>
        hΘ ⟨_, h, (sat_on hx (WFF.box φ) η).mp hs⟩
      obtain ⟨v, hv⟩ := not_forall.mp hb
      obtain ⟨hR, hφ⟩ := Classical.not_imp.mp hv
      have ag := Env.agree_push_fresh η hfresh v
      have hη' : (η.push V.new v).Fits (Γ.on C hx).push.tree := hη.push (V := V) false hR
      rcases I.right Mdl _ hη'
          ((allSat_agree ag fun y hy => t₁ y (List.mem_append_left _ hy)).mp hΔ) with h' | h'
      · obtain ⟨z, hz, hs⟩ := h'
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hs hφ
        · exact Or.inl ⟨z, hz,
            (sat_agree z.2 (ag.anti (t₁ z (List.mem_append_right _ hz)))).mpr hs⟩
      · exact Or.inr ⟨v, hR, h'⟩
  · obtain ⟨v, hR, hM'⟩ := hM
    have ag := Env.agree_push_fresh η hfresh v
    have hη' : (η.push V.new v).Fits (Γ.on C hx).push.tree := hη.push (V := V) false hR
    obtain ⟨z, hz, hs⟩ := I.left Mdl _ hη'
      ((allSat_agree ag fun y hy => t₂ y (List.mem_append_left _ hy)).mp hΔ) hM'
    exact ⟨z, hz, (sat_agree z.2 (ag.anti (t₂ z (List.mem_append_right _ hz)))).mpr hs⟩

/-- ⭐**`□R`**: the new branch closed in the part of the principal formula. -/
theorem boxR {Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ : WFF σ Γ.push} (h : ⟨Γ, .box φ⟩ ∈ Θ)
    (hx : Γ.In C)
    (ih : TStmt w (Γ.on C hx).push Δ (⟨_, φ.move ((Ctx.inc_on hx).moves.push)⟩ :: Θ)) :
    TStmt w C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΘ h) with hm | hm
  · exact box_first hx hm ih sΔ sΘ h₁ h₂
  · obtain ⟨I, hP⟩ := box_first hx hm ih (sub_swap sΔ) (sub_swap sΘ) h₂ h₁
    exact ⟨I.swap, hP.neg⟩

/-- ⭐**D's new branch**: closed in the first part, whose `◇` the frame's seriality makes true. -/
theorem serial {Δ Θ : List (Hyp σ)} (hD : ModalSys.D = true) {p : Pos} (hp : C.tree.Has p)
    (ih : TStmt w (C.grow p hp) Δ Θ) : TStmt w C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  have hC : C.In (C.grow p hp) := (Ctx.inc_grow C p hp).in
  obtain ⟨I, hP⟩ := ih Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ (fun z hz => (h₁ z hz).trans hC)
    (fun z hz => (h₂ z hz).trans hC)
  have hfresh : ¬ C.tree.Has (C.bd :: p) := C.not_has_bd p
  have t₁ : ∀ y ∈ Δ₁ ++ Θ₁, y.1.tree.Le C.tree := fun y hy => (h₁ y hy).tree
  have t₂ : ∀ y ∈ Δ₂ ++ Θ₂, y.1.tree.Le C.tree := fun y hy => (h₂ y hy).tree
  refine ⟨⟨.branch p (C.bd :: p) true I.M, fun r ho => I.occ r ho, fun Mdl η hη hΔ => ?_,
    fun Mdl η hη hΔ hM => ?_⟩, hp, hfresh, ⟨_, rfl, fun q hq => C.good.boxes q hq⟩,
    fun q hq => C.toView.not_below_bd hq, hP⟩
  · obtain ⟨v, hR⟩ := Mdl.frame.serial hD (η.world p)
    have ag := Env.agree_push_fresh η hfresh v
    rcases I.right Mdl _ (hη.grow (Γ := C) hp hR)
        ((allSat_agree ag fun y hy => t₁ y (List.mem_append_left _ hy)).mp hΔ) with h' | h'
    · exact Or.inl ((someSat_agree ag fun y hy => t₁ y (List.mem_append_right _ hy)).mpr h')
    · exact Or.inr ⟨v, hR, h'⟩
  · obtain ⟨v, hR, hM'⟩ := hM
    have ag := Env.agree_push_fresh η hfresh v
    exact (someSat_agree ag fun y hy => t₂ y (List.mem_append_right _ hy)).mpr
      (I.left Mdl _ (hη.grow (Γ := C) hp hR)
        ((allSat_agree ag fun y hy => t₂ y (List.mem_append_left _ hy)).mp hΔ) hM')

end TStmt

/-! ## Binders here: the base fragment -/

/-- ⭐**Every binder binds here** (index 0): the base language, without `∀ⁱ`/`∃ⁱ` at earlier walk
    nodes (spec §5.20, D3).  Milestone 1's normal form needs it. -/
def WFF.BindsHere {Γ : Ctx} : WFF σ Γ → Prop
  | .atom _ => True
  | .eq _ _ => True
  | .top => True
  | .bot => True
  | .and φ ψ => φ.BindsHere ∧ ψ.BindsHere
  | .or φ ψ => φ.BindsHere ∧ ψ.BindsHere
  | .imp φ ψ => φ.BindsHere ∧ ψ.BindsHere
  | .allAt i _ _ φ => i = 0 ∧ φ.BindsHere
  | .exAt i _ _ φ => i = 0 ∧ φ.BindsHere
  | .box φ => φ.BindsHere
  | .optx _ _ φ => φ.BindsHere
  | .up _ φ => φ.BindsHere

theorem WFF.bindsHere_move : {Γ : Ctx} → {ρ : Pos → Pos} → {ν : Root → Name} →
    {Γ' : Ctx} → (h : Γ.Moves ρ Γ' ν) → (φ : WFF σ Γ) → ((φ.move h).BindsHere ↔ φ.BindsHere)
  | _, _, _, _, _, .atom _ => Iff.rfl
  | _, _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, _, .top => Iff.rfl
  | _, _, _, _, _, .bot => Iff.rfl
  | _, _, _, _, h, .and φ ψ => and_congr (bindsHere_move h φ) (bindsHere_move h ψ)
  | _, _, _, _, h, .or φ ψ => and_congr (bindsHere_move h φ) (bindsHere_move h ψ)
  | _, _, _, _, h, .imp φ ψ => and_congr (bindsHere_move h φ) (bindsHere_move h ψ)
  | _, _, _, _, h, .allAt _ hi T φ => and_congr Iff.rfl (bindsHere_move (h.bindAt hi T) φ)
  | _, _, _, _, h, .exAt _ hi T φ => and_congr Iff.rfl (bindsHere_move (h.bindAt hi T) φ)
  | _, _, _, _, h, .box φ => bindsHere_move h.push φ
  | _, _, _, _, h, .optx y hy φ => bindsHere_move (h.openW y hy _) φ
  | _, _, _, _, h, .up hh φ => bindsHere_move (h.down hh _) φ

theorem WFF.bindsHere_mono : {Γ Γ' : Ctx} → (h : Γ.Le Γ') → (φ : WFF σ Γ) →
    ((φ.mono h).BindsHere ↔ φ.BindsHere)
  | _, _, _, .atom _ => Iff.rfl
  | _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, .top => Iff.rfl
  | _, _, _, .bot => Iff.rfl
  | _, _, h, .and φ ψ => and_congr (bindsHere_mono h φ) (bindsHere_mono h ψ)
  | _, _, h, .or φ ψ => and_congr (bindsHere_mono h φ) (bindsHere_mono h ψ)
  | _, _, h, .imp φ ψ => and_congr (bindsHere_mono h φ) (bindsHere_mono h ψ)
  | _, _, h, .allAt _ hi T φ => and_congr Iff.rfl (bindsHere_mono (h.bindAt hi T) φ)
  | _, _, h, .exAt _ hi T φ => and_congr Iff.rfl (bindsHere_mono (h.bindAt hi T) φ)
  | _, _, h, .box φ => bindsHere_mono h.push φ
  | _, _, h, .optx y hy φ => bindsHere_mono (h.openW y hy _) φ
  | _, _, h, .up hh φ => bindsHere_mono (h.down hh _) φ

theorem WFF.bindsHere_subst : (θ : Subst σ) → {Γ Δ : Ctx} → (h : θ.OnC Γ Δ) → (φ : WFF σ Γ) →
    ((φ.subst θ h).BindsHere ↔ φ.BindsHere)
  | _, _, _, _, .atom _ => Iff.rfl
  | _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, .top => Iff.rfl
  | _, _, _, _, .bot => Iff.rfl
  | θ, _, _, h, .and φ ψ => and_congr (bindsHere_subst θ h φ) (bindsHere_subst θ h ψ)
  | θ, _, _, h, .or φ ψ => and_congr (bindsHere_subst θ h φ) (bindsHere_subst θ h ψ)
  | θ, _, _, h, .imp φ ψ => and_congr (bindsHere_subst θ h φ) (bindsHere_subst θ h ψ)
  | θ, Γ, Δ, h, .allAt i hi T φ =>
      and_congr Iff.rfl (bindsHere_subst (θ.underAt Γ Δ i) (h.bindAt hi T) φ)
  | θ, Γ, Δ, h, .exAt i hi T φ =>
      and_congr Iff.rfl (bindsHere_subst (θ.underAt Γ Δ i) (h.bindAt hi T) φ)
  | θ, _, _, h, .box φ => bindsHere_subst θ h.push φ
  | θ, _, _, h, .optx y hy φ => bindsHere_subst θ (h.openW y hy _) φ
  | θ, _, _, h, .up hh φ => bindsHere_subst θ (h.down hh _) φ

theorem WFF.bindsHere_instAt {Γ : Ctx} {i : ℕ} {T : VarType} {φ : WFF σ (Γ.bindAt i T)}
    (h : φ.BindsHere) (t : Term σ (Γ.nodeView i) T) : (φ.instAt t).BindsHere :=
  (WFF.bindsHere_subst _ _ φ).mpr h

theorem WFF.bindsHere_instFreshAt {Γ : Ctx} {i : ℕ} {T : VarType} {φ : WFF σ (Γ.bindAt i T)}
    (h : φ.BindsHere) : φ.instFreshAt.BindsHere :=
  WFF.bindsHere_instAt ((WFF.bindsHere_mono _ φ).mpr h) _

theorem WFF.bindsHere_eqH : ∀ (T : VarType) {Γ : Ctx} (t s : Term σ Γ.toView T),
    (WFF.eqH T t s).BindsHere
  | .Var, _, _, _ => trivial
  | .VTypeOne, _, _, _ => trivial
  | .VTypeProd A B, _, .pair t₁ t₂, .pair s₁ s₂ =>
      ⟨WFF.bindsHere_eqH A t₁ s₁, WFF.bindsHere_eqH B t₂ s₂⟩
  | .VTypeBox A, _, .boxtm _, .boxtm _ => WFF.bindsHere_eqH A _ _
  | .VTypeDia A, _, .diatm _ _ _, .diatm _ _ _ => ⟨⟨trivial, trivial⟩, WFF.bindsHere_eqH A _ _⟩

theorem Cover.bindsHere_says {Γ : Ctx} {p q : Pos} {T U : VarType} (c : Cover Γ.tree p q T U)
    (hq : q = Γ.focus) (o : VarSymb) (ho : Γ.tree.Ref o T) (hp : o.pos = p)
    (n : Term σ Γ.toView U) : (Cover.says (σ := σ) c hq o ho hp n).BindsHere := by
  unfold Cover.says
  split
  all_goals first
    | exact WFF.bindsHere_eqH _ _ _
    | simp [WFF.BindsHere]

theorem Cover.bindsHere_fact {Γ : Ctx} {q : Pos} {T U : VarType}
    (c : Cover Γ.tree Γ.focus q T U) (hq : Γ.tree.Has q) (n : Term σ (Γ.toView.at q hq) U) :
    (c.fact hq n).2.BindsHere := by
  exact Cover.bindsHere_says _ rfl _ _ rfl _

theorem WFF.IsAtom.bindsHere {Γ : Ctx} : ∀ {φ : WFF σ Γ}, φ.IsAtom → φ.BindsHere
  | .atom _, _ => trivial
  | .eq _ _, _ => trivial

/-- Every hypothesis of a list binds here. -/
def BHyps (H : List (Hyp σ)) : Prop := ∀ x ∈ H, x.2.BindsHere

theorem BHyps.cons {H : List (Hyp σ)} {x : Hyp σ} (hx : x.2.BindsHere) (h : BHyps H) :
    BHyps (x :: H) := fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (h y)

/-! ## Maehara over cut-free derivations -/

theorem hcons {C : Ctx} {H : List (Hyp σ)} {x : Hyp σ} (hx : x.1.In C) (hH : HypsIn H C) :
    HypsIn (x :: H) C := fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (hH y)

/-- ⭐⭐**Maehara, rule by rule**: a cut-free derivation gives Craig's statement for its sequent: a
    placed tree interpolant for every split, in every system.  Binders at earlier walk nodes are
    placed with `w = true`; when every hypothesis binds here, `w = false` holds. -/
theorem Der.tstmt {w : Bool} : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der σ false C Δ Θ →
    HypsIn Δ C → HypsIn Θ C → (w = false → BHyps Δ ∧ BHyps Θ) → TStmt w C Δ Θ
  | _, _, _, .ax hat hl hr e, _, _, _ => TStmt.ax hat hl hr e
  | _, _, _, .botL hl, _, _, _ => TStmt.botL hl
  | _, _, _, .topR hr, _, _, _ => TStmt.topR hr
  | C, _, _, .andL (Γ := Γ) h d, hΔ, hΘ, hb =>
      have hx : Γ.In C := hΔ _ h
      TStmt.andL hx h (Der.tstmt d (hcons hx (hcons hx hΔ)) hΘ fun hw =>
        have p := (hb hw).1 _ h
        ⟨((hb hw).1.cons p.2).cons p.1, (hb hw).2⟩)
  | C, _, _, .andR (Γ := Γ) h d₁ d₂, hΔ, hΘ, hb =>
      have hx : Γ.In C := hΘ _ h
      TStmt.andR hx h
        (Der.tstmt d₁ hΔ (hcons hx hΘ) fun hw => ⟨(hb hw).1, (hb hw).2.cons ((hb hw).2 _ h).1⟩)
        (Der.tstmt d₂ hΔ (hcons hx hΘ) fun hw => ⟨(hb hw).1, (hb hw).2.cons ((hb hw).2 _ h).2⟩)
  | C, _, _, .orL (Γ := Γ) h d₁ d₂, hΔ, hΘ, hb =>
      have hx : Γ.In C := hΔ _ h
      TStmt.orL hx h
        (Der.tstmt d₁ (hcons hx hΔ) hΘ fun hw => ⟨(hb hw).1.cons ((hb hw).1 _ h).1, (hb hw).2⟩)
        (Der.tstmt d₂ (hcons hx hΔ) hΘ fun hw => ⟨(hb hw).1.cons ((hb hw).1 _ h).2, (hb hw).2⟩)
  | C, _, _, .orR (Γ := Γ) h d, hΔ, hΘ, hb =>
      have hx : Γ.In C := hΘ _ h
      TStmt.orR hx h (Der.tstmt d hΔ (hcons hx (hcons hx hΘ)) fun hw =>
        have p := (hb hw).2 _ h
        ⟨(hb hw).1, ((hb hw).2.cons p.2).cons p.1⟩)
  | C, _, _, .impL (Γ := Γ) h d₁ d₂, hΔ, hΘ, hb =>
      have hx : Γ.In C := hΔ _ h
      TStmt.impL hx h
        (Der.tstmt d₁ hΔ (hcons hx hΘ) fun hw => ⟨(hb hw).1, (hb hw).2.cons ((hb hw).1 _ h).1⟩)
        (Der.tstmt d₂ (hcons hx hΔ) hΘ fun hw => ⟨(hb hw).1.cons ((hb hw).1 _ h).2, (hb hw).2⟩)
  | C, _, _, .impR (Γ := Γ) h d, hΔ, hΘ, hb =>
      have hx : Γ.In C := hΘ _ h
      TStmt.impR hx h (Der.tstmt d (hcons hx hΔ) (hcons hx hΘ) fun hw =>
        ⟨(hb hw).1.cons ((hb hw).2 _ h).1, (hb hw).2.cons ((hb hw).2 _ h).2⟩)
  | C, _, _, .allL (Γ := Γ) h hx t d, hΔ, hΘ, hb =>
      TStmt.allL h hx t (Der.tstmt d (hcons (Proof.on_in Γ hx) hΔ) hΘ fun hw =>
        ⟨(hb hw).1.cons (WFF.bindsHere_instAt ((WFF.bindsHere_move _ _).mpr ((hb hw).1 _ h).2) t),
          (hb hw).2⟩)
  | C, _, _, .allR (Γ := Γ) (i := i) h hx d, hΔ, hΘ, hb =>
      have hC : C.In ((Γ.on C hx).addEntryAt i _) :=
        ⟨((Γ.on C hx).le_addEntryAt i _).view.tree, ((Γ.on C hx).le_addEntryAt i _).sd⟩
      TStmt.allR (by
          cases w with
          | false => exact Or.inl ((hb rfl).2 _ h).1
          | true => exact Or.inr rfl) h hx
        (Der.tstmt d (HypsIn.mono hΔ hC) (hcons (Ctx.In.refl _) (HypsIn.mono hΘ hC)) fun hw =>
          ⟨(hb hw).1, (hb hw).2.cons
            (WFF.bindsHere_instFreshAt ((WFF.bindsHere_move _ _).mpr ((hb hw).2 _ h).2))⟩)
  | C, _, _, .exL (Γ := Γ) (i := i) h hx d, hΔ, hΘ, hb =>
      have hC : C.In ((Γ.on C hx).addEntryAt i _) :=
        ⟨((Γ.on C hx).le_addEntryAt i _).view.tree, ((Γ.on C hx).le_addEntryAt i _).sd⟩
      TStmt.exL (by
          cases w with
          | false => exact Or.inl ((hb rfl).1 _ h).1
          | true => exact Or.inr rfl) h hx
        (Der.tstmt d (hcons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC) fun hw =>
          ⟨(hb hw).1.cons
            (WFF.bindsHere_instFreshAt ((WFF.bindsHere_move _ _).mpr ((hb hw).1 _ h).2)),
            (hb hw).2⟩)
  | C, _, _, .exR (Γ := Γ) h hx t d, hΔ, hΘ, hb =>
      TStmt.exR h hx t (Der.tstmt d hΔ (hcons (Proof.on_in Γ hx) hΘ) fun hw =>
        ⟨(hb hw).1, (hb hw).2.cons
          (WFF.bindsHere_instAt ((WFF.bindsHere_move _ _).mpr ((hb hw).2 _ h).2) t)⟩)
  | C, _, _, .refl (Γ := Γ) hx t d, hΔ, hΘ, hb =>
      TStmt.refl hx t (Der.tstmt d (hcons (Proof.on_in Γ hx) hΔ) hΘ fun hw =>
        ⟨(hb hw).1.cons trivial, (hb hw).2⟩)
  | C, _, _, .repl (Γ := Γ) hx hφ s t he ha hee haa d, hΔ, hΘ, hb =>
      TStmt.repl hx hφ s t he ha hee haa (Der.tstmt d (hcons (Proof.on_in Γ hx) hΔ) hΘ fun hw =>
        ⟨(hb hw).1.cons ((WFF.bindsHere_subst _ _ _).mpr hφ.bindsHere), (hb hw).2⟩)
  | C, _, _, .boxR (Γ := Γ) h hx d, hΔ, hΘ, hb =>
      have hC : C.In (Γ.on C hx).push := ⟨(Γ.on C hx).toView.tree_push false, rfl⟩
      TStmt.boxR h hx (Der.tstmt d (HypsIn.mono hΔ hC)
        (hcons (Ctx.In.refl _) (HypsIn.mono hΘ hC)) fun hw =>
          ⟨(hb hw).1, (hb hw).2.cons ((WFF.bindsHere_move _ _).mpr ((hb hw).2 _ h))⟩)
  | C, _, _, .boxL (Γ := Γ) h hx ha d, hΔ, hΘ, hb =>
      TStmt.boxL h hx ha (Der.tstmt d (hcons ⟨Tree.Le.refl _, rfl⟩ hΔ) hΘ fun hw =>
        ⟨(hb hw).1.cons ((WFF.bindsHere_move _ _).mpr ((hb hw).1 _ h)), (hb hw).2⟩)
  | C, _, _, .upL (Γ := Γ) hh h d, hΔ, hΘ, hb =>
      have hx : Γ.In C := hΔ _ h
      TStmt.upL hx hh h (Der.tstmt d (hcons (x := ⟨Γ.down hh, _⟩) ⟨hx.tree, hx.sd⟩ hΔ) hΘ
        fun hw => ⟨(hb hw).1.cons (by have := (hb hw).1 _ h; exact this), (hb hw).2⟩)
  | C, _, _, .upR (Γ := Γ) hh h d, hΔ, hΘ, hb =>
      have hx : Γ.In C := hΘ _ h
      TStmt.upR hx hh h (Der.tstmt d hΔ (hcons (x := ⟨Γ.down hh, _⟩) ⟨hx.tree, hx.sd⟩ hΘ)
        fun hw => ⟨(hb hw).1, (hb hw).2.cons (by have := (hb hw).2 _ h; exact this)⟩)
  | C, _, _, .optL (Γ := Γ) h hx hy' d, hΔ, hΘ, hb =>
      have hC : C.In ((Γ.on C hx).openW _ hy') :=
        ⟨((Γ.on C hx).le_openW _ hy').view.tree, ((Γ.on C hx).le_openW _ hy').sd⟩
      TStmt.optL h hx hy' (Der.tstmt d (hcons (Ctx.In.refl _) (HypsIn.mono hΔ hC))
        (HypsIn.mono hΘ hC) fun hw =>
          ⟨(hb hw).1.cons ((WFF.bindsHere_move _ _).mpr ((hb hw).1 _ h)), (hb hw).2⟩)
  | C, _, _, .optR (Γ := Γ) h hx hy' ho d, hΔ, hΘ, hb =>
      TStmt.optR h hx hy' ho (Der.tstmt d hΔ (hcons (Proof.on_in Γ hx) hΘ) fun hw =>
        ⟨(hb hw).1, (hb hw).2.cons ((WFF.bindsHere_mono _ _).mpr
          ((WFF.bindsHere_move _ _).mpr ((hb hw).2 _ h)))⟩)
  | C, _, _, .serial hD hp d, hΔ, hΘ, hb =>
      have hC : C.In (C.grow _ hp) := (Ctx.inc_grow C _ hp).in
      TStmt.serial hD hp (Der.tstmt d (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC) hb)
  | C, _, _, .cover hp c hq n d, hΔ, hΘ, hb =>
      have hC : C.In ((C.lone _ hp).addEntry _) :=
        ⟨((C.lone _ hp).le_addEntry _).view.tree, ((C.lone _ hp).le_addEntry _).sd⟩
      TStmt.cover hp c hq n (Der.tstmt d (hcons ⟨Tree.Le.refl _, rfl⟩ (HypsIn.mono hΔ hC))
        (HypsIn.mono hΘ hC) fun hw =>
          ⟨(hb hw).1.cons (Cover.bindsHere_fact c hq n), (hb hw).2⟩)
  | _, _, _, .cut hk _ _ _, _, _, _ => absurd hk (by decide)

end V13
