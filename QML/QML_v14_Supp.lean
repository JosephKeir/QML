import QML.QML_v14_Tree

/-!
# QML v14 — support: what a type mentions; opening and closing

* ⭐**Support** (`Ty.Supp P Q k`): every free position a type mentions satisfies `P`, every root
  satisfies `Q`, and its bound indices are below `k`.  What a type's meaning depends on, and what
  an environment must agree on (`QML_v14_SemAgree`).
* ⭐**Opening undoes closing** (`Ty.inst_abst`), unconditionally.  Introduction forms close
  (`ν.B`'s and `◇A`'s bodies are `B.abst 0 c`), so a fresh position is gone from the type by
  construction; eliminations open.
* Opening and closing move support: opening at a supported position lowers the depth, closing
  removes the position and raises it.
-/

namespace V14

set_option linter.unusedSectionVars false

/-! ## Support -/

/-- A reference is a supported position or a bound index below `k`. -/
def WRef.Supp (P : Pos → Prop) (k : ℕ) : WRef → Prop
  | .free q => P q
  | .bnd i => i < k

/-- A step's world reference, if it has one, is supported. -/
def Step.Supp (P : Pos → Prop) (k : ℕ) : Step → Prop
  | .app w => w.Supp P k
  | .at w => w.Supp P k
  | .dia w => w.Supp P k
  | _ => True

/-- ⭐**An address's support**: its root, and its steps' references. -/
def Addr.Supp (P : Pos → Prop) (Q : Root → Prop) (k : ℕ) : Addr → Prop
  | .root r => Q r
  | .step v s => v.Supp P Q k ∧ s.Supp P k

/-- ⭐**A type's support**: positions in `P`, roots in `Q`, bound indices below `k`. -/
def Ty.Supp (P : Pos → Prop) (Q : Root → Prop) : ℕ → Ty → Prop
  | _, .base => True
  | _, .unit => True
  | k, .prod A B => A.Supp P Q k ∧ B.Supp P Q k
  | k, .nu B => B.Supp P Q (k + 1)
  | k, .at w A => w.Supp P k ∧ A.Supp P Q k
  | k, .opn y B => y.Supp P Q k ∧ B.Supp P Q k
  | k, .dia A => A.Supp P Q (k + 1)

/-! ## Monotonicity -/

theorem WRef.Supp.mono {P P' : Pos → Prop} {k k' : ℕ} (hP : ∀ q, P q → P' q) (hk : k ≤ k') :
    ∀ {w : WRef}, w.Supp P k → w.Supp P' k'
  | .free _, h => hP _ h
  | .bnd _, h => Nat.lt_of_lt_of_le h hk

theorem Step.Supp.mono {P P' : Pos → Prop} {k k' : ℕ} (hP : ∀ q, P q → P' q) (hk : k ≤ k') :
    ∀ {s : Step}, s.Supp P k → s.Supp P' k'
  | .fst, _ => trivial
  | .snd, _ => trivial
  | .app _, h => WRef.Supp.mono hP hk h
  | .at _, h => WRef.Supp.mono hP hk h
  | .dia _, h => WRef.Supp.mono hP hk h
  | .opn, _ => trivial

theorem Addr.Supp.mono {P P' : Pos → Prop} {Q Q' : Root → Prop} {k k' : ℕ}
    (hP : ∀ q, P q → P' q) (hQ : ∀ r, Q r → Q' r) (hk : k ≤ k') :
    ∀ {v : Addr}, v.Supp P Q k → v.Supp P' Q' k'
  | .root _, h => hQ _ h
  | .step _ _, h => ⟨Addr.Supp.mono hP hQ hk h.1, Step.Supp.mono hP hk h.2⟩

theorem Ty.Supp.mono {P P' : Pos → Prop} {Q Q' : Root → Prop} (hP : ∀ q, P q → P' q)
    (hQ : ∀ r, Q r → Q' r) : ∀ {k k' : ℕ} {A : Ty}, k ≤ k' → A.Supp P Q k → A.Supp P' Q' k'
  | _, _, .base, _, _ => trivial
  | _, _, .unit, _, _ => trivial
  | _, _, .prod _ _, hk, h => ⟨Ty.Supp.mono hP hQ hk h.1, Ty.Supp.mono hP hQ hk h.2⟩
  | k, k', .nu _, hk, h => Ty.Supp.mono (k := k + 1) (k' := k' + 1) hP hQ (Nat.succ_le_succ hk) h
  | _, _, .at _ _, hk, h => ⟨WRef.Supp.mono hP hk h.1, Ty.Supp.mono hP hQ hk h.2⟩
  | _, _, .opn _ _, hk, h => ⟨Addr.Supp.mono hP hQ hk h.1, Ty.Supp.mono hP hQ hk h.2⟩
  | k, k', .dia _, hk, h => Ty.Supp.mono (k := k + 1) (k' := k' + 1) hP hQ (Nat.succ_le_succ hk) h

/-! ## Opening undoes closing -/

theorem WRef.inst_abst (k : ℕ) (p : Pos) (w : WRef) : (w.abst k p).inst k p = w := by
  cases w with
  | free q =>
      by_cases h : q = p
      · subst h
        simp [WRef.abst, WRef.inst]
      · simp [WRef.abst, WRef.inst, h]
  | bnd i =>
      by_cases h : k ≤ i
      · have h₁ : i + 1 ≠ k := Nat.ne_of_gt (Nat.lt_succ_of_le h)
        have h₂ : k < i + 1 := Nat.lt_succ_of_le h
        simp only [WRef.abst, if_pos h, WRef.inst, if_neg h₁, if_pos h₂, Nat.add_sub_cancel]
      · have h₁ : i ≠ k := fun e => h (Nat.le_of_eq e.symm)
        have h₂ : ¬ k < i := fun hk => h (Nat.le_of_lt hk)
        simp only [WRef.abst, if_neg h, WRef.inst, if_neg h₁, if_neg h₂]

theorem Step.inst_abst (k : ℕ) (p : Pos) : ∀ s : Step, (s.abst k p).inst k p = s
  | .fst => rfl
  | .snd => rfl
  | .app w => congrArg Step.app (w.inst_abst k p)
  | .at w => congrArg Step.at (w.inst_abst k p)
  | .dia w => congrArg Step.dia (w.inst_abst k p)
  | .opn => rfl

theorem Addr.inst_abst (k : ℕ) (p : Pos) : ∀ v : Addr, (v.abst k p).inst k p = v
  | .root _ => rfl
  | .step v s => by
      simp only [Addr.abst, Addr.inst, Addr.inst_abst k p v, Step.inst_abst k p s]

/-- ⭐**Opening undoes closing.** -/
theorem Ty.inst_abst : ∀ (k : ℕ) (p : Pos) (A : Ty), (A.abst k p).inst k p = A
  | _, _, .base => rfl
  | _, _, .unit => rfl
  | k, p, .prod A B => by simp only [Ty.abst, Ty.inst, Ty.inst_abst k p A, Ty.inst_abst k p B]
  | k, p, .nu B => by simp only [Ty.abst, Ty.inst, Ty.inst_abst (k + 1) p B]
  | k, p, .at w A => by simp only [Ty.abst, Ty.inst, WRef.inst_abst, Ty.inst_abst k p A]
  | k, p, .opn y B => by simp only [Ty.abst, Ty.inst, Addr.inst_abst, Ty.inst_abst k p B]
  | k, p, .dia A => by simp only [Ty.abst, Ty.inst, Ty.inst_abst (k + 1) p A]

/-! ## Closing undoes opening, away from the closed position -/

theorem WRef.abst_inst {P : Pos → Prop} {p : Pos} (hp : ¬ P p) (k : ℕ) {n : ℕ} :
    ∀ {w : WRef}, w.Supp P n → (w.inst k p).abst k p = w
  | .free q, hq => by
      have h : q ≠ p := fun e => hp (e ▸ hq)
      change (if q = p then WRef.bnd k else .free q) = .free q
      rw [if_neg h]
  | .bnd i, _ => by
      change WRef.abst k p (if i = k then .free p else if k < i then .bnd (i - 1) else .bnd i) =
        .bnd i
      by_cases h₁ : i = k
      · subst h₁
        rw [if_pos rfl]
        change (if p = p then WRef.bnd i else .free p) = .bnd i
        rw [if_pos rfl]
      · by_cases h₂ : k < i
        · rw [if_neg h₁, if_pos h₂]
          change (if k ≤ i - 1 then WRef.bnd (i - 1 + 1) else .bnd (i - 1)) = .bnd i
          rw [if_pos (by omega), Nat.sub_add_cancel (by omega)]
        · rw [if_neg h₁, if_neg h₂]
          change (if k ≤ i then WRef.bnd (i + 1) else .bnd i) = .bnd i
          rw [if_neg (by omega)]

theorem Step.abst_inst {P : Pos → Prop} {p : Pos} (hp : ¬ P p) (k : ℕ) {n : ℕ} :
    ∀ {s : Step}, s.Supp P n → (s.inst k p).abst k p = s
  | .fst, _ => rfl
  | .snd, _ => rfl
  | .app _, h => congrArg Step.app (WRef.abst_inst hp k h)
  | .at _, h => congrArg Step.at (WRef.abst_inst hp k h)
  | .dia _, h => congrArg Step.dia (WRef.abst_inst hp k h)
  | .opn, _ => rfl

theorem Addr.abst_inst {P : Pos → Prop} {Q : Root → Prop} {p : Pos} (hp : ¬ P p) (k : ℕ)
    {n : ℕ} : ∀ {v : Addr}, v.Supp P Q n → (v.inst k p).abst k p = v
  | .root _, _ => rfl
  | .step _ _, ⟨hv, hs⟩ => by
      simp only [Addr.inst, Addr.abst, Addr.abst_inst hp k hv, Step.abst_inst hp k hs]

/-- ⭐**Closing undoes opening** at a position the type does not mention. -/
theorem Ty.abst_inst {P : Pos → Prop} {Q : Root → Prop} {p : Pos} (hp : ¬ P p) :
    ∀ (k : ℕ) {n : ℕ} (A : Ty), A.Supp P Q n → (A.inst k p).abst k p = A
  | _, _, .base, _ => rfl
  | _, _, .unit, _ => rfl
  | k, _, .prod A B, h => by
      simp only [Ty.inst, Ty.abst, Ty.abst_inst hp k A h.1, Ty.abst_inst hp k B h.2]
  | k, _, .nu B, h => by simp only [Ty.inst, Ty.abst, Ty.abst_inst hp (k + 1) B h]
  | k, _, .at _ A, h => by
      simp only [Ty.inst, Ty.abst, WRef.abst_inst hp k h.1, Ty.abst_inst hp k A h.2]
  | k, _, .opn _ B, h => by
      simp only [Ty.inst, Ty.abst, Addr.abst_inst hp k h.1, Ty.abst_inst hp k B h.2]
  | k, _, .dia A, h => by simp only [Ty.inst, Ty.abst, Ty.abst_inst hp (k + 1) A h]

/-! ## Opening and closing move support -/

theorem WRef.Supp.inst {P : Pos → Prop} {k j : ℕ} {l : Pos} (hl : P l) (hj : j ≤ k) :
    ∀ {w : WRef}, w.Supp P (k + 1) → (w.inst j l).Supp P k
  | .free _, h => h
  | .bnd i, h => by
      by_cases e : i = j
      · simp only [WRef.inst, if_pos e]; exact hl
      · by_cases hi : j < i
        · simp only [WRef.inst, if_neg e, if_pos hi, WRef.Supp]
          change i < k + 1 at h
          omega
        · simp only [WRef.inst, if_neg e, if_neg hi, WRef.Supp]
          omega

theorem WRef.Supp.abst {P : Pos → Prop} {k j : ℕ} {c : Pos} (hj : j ≤ k) :
    ∀ {w : WRef}, w.Supp P k → (w.abst j c).Supp (fun q => q ≠ c ∧ P q) (k + 1)
  | .free q, h => by
      by_cases e : q = c
      · simp only [WRef.abst, if_pos e, WRef.Supp]; omega
      · simp only [WRef.abst, if_neg e, WRef.Supp]; exact ⟨e, h⟩
  | .bnd i, h => by
      change i < k at h
      by_cases hi : j ≤ i
      · simp only [WRef.abst, if_pos hi, WRef.Supp]; omega
      · simp only [WRef.abst, if_neg hi, WRef.Supp]; omega

theorem Step.Supp.inst {P : Pos → Prop} {k j : ℕ} {l : Pos} (hl : P l) (hj : j ≤ k) :
    ∀ {s : Step}, s.Supp P (k + 1) → (s.inst j l).Supp P k
  | .fst, _ => trivial
  | .snd, _ => trivial
  | .app _, h => WRef.Supp.inst hl hj h
  | .at _, h => WRef.Supp.inst hl hj h
  | .dia _, h => WRef.Supp.inst hl hj h
  | .opn, _ => trivial

theorem Step.Supp.abst {P : Pos → Prop} {k j : ℕ} {c : Pos} (hj : j ≤ k) :
    ∀ {s : Step}, s.Supp P k → (s.abst j c).Supp (fun q => q ≠ c ∧ P q) (k + 1)
  | .fst, _ => trivial
  | .snd, _ => trivial
  | .app _, h => WRef.Supp.abst hj h
  | .at _, h => WRef.Supp.abst hj h
  | .dia _, h => WRef.Supp.abst hj h
  | .opn, _ => trivial

theorem Addr.Supp.inst {P : Pos → Prop} {Q : Root → Prop} {k j : ℕ} {l : Pos} (hl : P l)
    (hj : j ≤ k) : ∀ {v : Addr}, v.Supp P Q (k + 1) → (v.inst j l).Supp P Q k
  | .root _, h => h
  | .step _ _, h => ⟨Addr.Supp.inst hl hj h.1, Step.Supp.inst hl hj h.2⟩

theorem Addr.Supp.abst {P : Pos → Prop} {Q : Root → Prop} {k j : ℕ} {c : Pos} (hj : j ≤ k) :
    ∀ {v : Addr}, v.Supp P Q k → (v.abst j c).Supp (fun q => q ≠ c ∧ P q) Q (k + 1)
  | .root _, h => h
  | .step _ _, h => ⟨Addr.Supp.abst hj h.1, Step.Supp.abst hj h.2⟩

/-- ⭐**Opening at a supported position lowers the depth.** -/
theorem Ty.Supp.inst {P : Pos → Prop} {Q : Root → Prop} {l : Pos} (hl : P l) :
    ∀ {k j : ℕ} {A : Ty}, j ≤ k → A.Supp P Q (k + 1) → (A.inst j l).Supp P Q k
  | _, _, .base, _, _ => trivial
  | _, _, .unit, _, _ => trivial
  | _, _, .prod _ _, hj, h => ⟨Ty.Supp.inst hl hj h.1, Ty.Supp.inst hl hj h.2⟩
  | k, j, .nu _, hj, h => Ty.Supp.inst (k := k + 1) (j := j + 1) hl (Nat.succ_le_succ hj) h
  | _, _, .at _ _, hj, h => ⟨WRef.Supp.inst hl hj h.1, Ty.Supp.inst hl hj h.2⟩
  | _, _, .opn _ _, hj, h => ⟨Addr.Supp.inst hl hj h.1, Ty.Supp.inst hl hj h.2⟩
  | k, j, .dia _, hj, h => Ty.Supp.inst (k := k + 1) (j := j + 1) hl (Nat.succ_le_succ hj) h

/-- ⭐**Closing removes the position and raises the depth.** -/
theorem Ty.Supp.abst {P : Pos → Prop} {Q : Root → Prop} {c : Pos} :
    ∀ {k j : ℕ} {A : Ty}, j ≤ k → A.Supp P Q k →
      (A.abst j c).Supp (fun q => q ≠ c ∧ P q) Q (k + 1)
  | _, _, .base, _, _ => trivial
  | _, _, .unit, _, _ => trivial
  | _, _, .prod _ _, hj, h => ⟨Ty.Supp.abst hj h.1, Ty.Supp.abst hj h.2⟩
  | k, j, .nu _, hj, h => Ty.Supp.abst (k := k + 1) (j := j + 1) (Nat.succ_le_succ hj) h
  | _, _, .at _ _, hj, h => ⟨WRef.Supp.abst hj h.1, Ty.Supp.abst hj h.2⟩
  | _, _, .opn _ _, hj, h => ⟨Addr.Supp.abst hj h.1, Ty.Supp.abst hj h.2⟩
  | k, j, .dia _, hj, h => Ty.Supp.abst (k := k + 1) (j := j + 1) (Nat.succ_le_succ hj) h

/-! ## Support from two openings -/

theorem WRef.Supp.of_inst₂ {P : Pos → Prop} {k j : ℕ} {c₁ c₂ : Pos} (hc : c₁ ≠ c₂)
    (hj : j ≤ k) : ∀ {w : WRef}, (w.inst j c₁).Supp (fun q => P q ∨ q = c₁) k →
      (w.inst j c₂).Supp (fun q => P q ∨ q = c₂) k → w.Supp P (k + 1)
  | .free _, h₁, h₂ => h₁.elim id fun e₁ => h₂.elim id fun e₂ => absurd (e₁.symm.trans e₂) hc
  | .bnd i, h₁, _ => by
      change i < k + 1
      by_cases e : i = j
      · omega
      · by_cases hi : j < i
        · simp only [WRef.inst, if_neg e, if_pos hi, WRef.Supp] at h₁
          omega
        · simp only [WRef.inst, if_neg e, if_neg hi, WRef.Supp] at h₁
          omega

theorem Step.Supp.of_inst₂ {P : Pos → Prop} {k j : ℕ} {c₁ c₂ : Pos} (hc : c₁ ≠ c₂)
    (hj : j ≤ k) : ∀ {s : Step}, (s.inst j c₁).Supp (fun q => P q ∨ q = c₁) k →
      (s.inst j c₂).Supp (fun q => P q ∨ q = c₂) k → s.Supp P (k + 1)
  | .fst, _, _ => trivial
  | .snd, _, _ => trivial
  | .app _, h₁, h₂ => WRef.Supp.of_inst₂ hc hj h₁ h₂
  | .at _, h₁, h₂ => WRef.Supp.of_inst₂ hc hj h₁ h₂
  | .dia _, h₁, h₂ => WRef.Supp.of_inst₂ hc hj h₁ h₂
  | .opn, _, _ => trivial

theorem Addr.Supp.of_inst₂ {P : Pos → Prop} {Q : Root → Prop} {k j : ℕ} {c₁ c₂ : Pos}
    (hc : c₁ ≠ c₂) (hj : j ≤ k) : ∀ {v : Addr}, (v.inst j c₁).Supp (fun q => P q ∨ q = c₁) Q k →
      (v.inst j c₂).Supp (fun q => P q ∨ q = c₂) Q k → v.Supp P Q (k + 1)
  | .root _, h₁, _ => h₁
  | .step _ _, h₁, h₂ =>
      ⟨Addr.Supp.of_inst₂ hc hj h₁.1 h₂.1, Step.Supp.of_inst₂ hc hj h₁.2 h₂.2⟩

/-- ⭐**A body supported when opened at two different positions** is supported without either:
    what makes a cofinite (every fresh branch) premise give support. -/
theorem Ty.Supp.of_inst₂ {P : Pos → Prop} {Q : Root → Prop} {c₁ c₂ : Pos} (hc : c₁ ≠ c₂) :
    ∀ {k j : ℕ} {A : Ty}, j ≤ k → (A.inst j c₁).Supp (fun q => P q ∨ q = c₁) Q k →
      (A.inst j c₂).Supp (fun q => P q ∨ q = c₂) Q k → A.Supp P Q (k + 1)
  | _, _, .base, _, _, _ => trivial
  | _, _, .unit, _, _, _ => trivial
  | _, _, .prod _ _, hj, h₁, h₂ =>
      ⟨Ty.Supp.of_inst₂ hc hj h₁.1 h₂.1, Ty.Supp.of_inst₂ hc hj h₁.2 h₂.2⟩
  | k, j, .nu _, hj, h₁, h₂ =>
      Ty.Supp.of_inst₂ (k := k + 1) (j := j + 1) hc (Nat.succ_le_succ hj) h₁ h₂
  | _, _, .at _ _, hj, h₁, h₂ =>
      ⟨WRef.Supp.of_inst₂ hc hj h₁.1 h₂.1, Ty.Supp.of_inst₂ hc hj h₁.2 h₂.2⟩
  | _, _, .opn _ _, hj, h₁, h₂ =>
      ⟨Addr.Supp.of_inst₂ hc hj h₁.1 h₂.1, Ty.Supp.of_inst₂ hc hj h₁.2 h₂.2⟩
  | k, j, .dia _, hj, h₁, h₂ =>
      Ty.Supp.of_inst₂ (k := k + 1) (j := j + 1) hc (Nat.succ_le_succ hj) h₁ h₂

/-! ## Support in a tree -/

namespace Tree

/-- A root with an entry. -/
def HasRoot (L : Tree) (r : Root) : Prop := ∃ T, L.entry r = some T

/-- ⭐**A closed type supported by the tree**: its positions and roots are in it. -/
abbrev SuppTy (L : Tree) (T : Ty) : Prop := T.Supp L.Has L.HasRoot 0

/-- An address supported by the tree. -/
abbrev SuppAddr (L : Tree) (v : Addr) : Prop := v.Supp L.Has L.HasRoot 0

end Tree

end V14
