import QML.QML_v14_Comb
import QML.QML_v14_MoveSyn

/-!
# QML v14 — references sent to positions

`docs/v14-plan.md` §7.2g, the canonical closure.  `Model.Closed` sends references to worlds along
any map `ws`; the canonical model's carriers are keyed by syntactic types over positions.  So a
combinator's type is read in the canonical model by sending its references to positions
(`Ty.ren f k`: the references outside `k` binders, free or bound, go to `f`'s positions; the bound
ones inside stay), and its meaning is unchanged (`SemTy.ofTy_ren`).

Only finitely many references matter to a combinator and its types: those **within** a set
(`WRef.Within`, `Ty.Within`, `Comb.Within`), which typing preserves (`Comb.Has.within`).  Renaming
commutes with the type operations the combinators use: moves (`Ty.move_ren`), closing at a named
binder (`Ty.ren_abst`), opening at a reference (`Ty.ren_instW`), and a position the type avoids
(`Ty.ren_avoid`); a well-formed spine becomes one of positions (`Ty.SpineL`).
-/

namespace V14

set_option linter.unusedSectionVars false

/-! ## Renaming -/

/-- A reference outside `k` binders sent to `f`'s position; one bound inside them kept. -/
def WRef.ren (f : WRef → Pos) (k : ℕ) : WRef → WRef
  | .free q => .free (f (.free q))
  | .bnd i => if i < k then .bnd i else .free (f (.bnd (i - k)))

/-- ⭐**A type with its references sent to positions** (those outside `k` binders). -/
def Ty.ren (f : WRef → Pos) : ℕ → Ty → Ty
  | _, .base => .base
  | _, .unit => .unit
  | k, .prod A B => .prod (A.ren f k) (B.ren f k)
  | k, .nu B => .nu (B.ren f (k + 1))
  | k, .at w A => .at (w.ren f k) (A.ren f k)
  | k, .dia A => .dia (A.ren f (k + 1))

/-- A reference outside `k` binders is in `Rel`. -/
def WRef.Within (Rel : WRef → Prop) (k : ℕ) : WRef → Prop
  | .free q => Rel (.free q)
  | .bnd i => k ≤ i → Rel (.bnd (i - k))

/-- ⭐**Every reference a type makes outside `k` binders is in `Rel`.** -/
def Ty.Within (Rel : WRef → Prop) : ℕ → Ty → Prop
  | _, .base => True
  | _, .unit => True
  | k, .prod A B => A.Within Rel k ∧ B.Within Rel k
  | k, .nu B => B.Within Rel (k + 1)
  | k, .at w A => w.Within Rel k ∧ A.Within Rel k
  | k, .dia A => A.Within Rel (k + 1)

/-- A map to positions with a named binder's position sent to `c'`. -/
def RefPos.upd (f : WRef → Pos) (c c' : Pos) : WRef → Pos :=
  fun r => if r = .free c then c' else f r

/-- A set of references with a named binder's position added. -/
def RefSet.add (Rel : WRef → Prop) (c : Pos) : WRef → Prop := fun r => Rel r ∨ r = .free c

theorem WRef.ren_zero (f : WRef → Pos) : ∀ u : WRef, u.ren f 0 = .free (f u)
  | .free _ => rfl
  | .bnd i => by simp [WRef.ren]

theorem WRef.within_zero {Rel : WRef → Prop} : ∀ {u : WRef}, u.Within Rel 0 ↔ Rel u
  | .free _ => Iff.rfl
  | .bnd i => by simp [WRef.Within]

theorem WRef.Within.mono {Rel Rel' : WRef → Prop} (h : ∀ r, Rel r → Rel' r) {k : ℕ} :
    ∀ {u : WRef}, u.Within Rel k → u.Within Rel' k
  | .free _, hu => h _ hu
  | .bnd _, hu => fun hk => h _ (hu hk)

theorem Ty.Within.mono {Rel Rel' : WRef → Prop} (h : ∀ r, Rel r → Rel' r) :
    ∀ {k : ℕ} {A : Ty}, A.Within Rel k → A.Within Rel' k
  | _, .base, _ => trivial
  | _, .unit, _ => trivial
  | _, .prod A B, ⟨h₁, h₂⟩ => ⟨Ty.Within.mono h (A := A) h₁, Ty.Within.mono h (A := B) h₂⟩
  | _, .nu B, hA => Ty.Within.mono h (A := B) hA
  | _, .at _ A, ⟨h₁, h₂⟩ => ⟨h₁.mono h, Ty.Within.mono h (A := A) h₂⟩
  | _, .dia A, hA => Ty.Within.mono h (A := A) hA

/-! ## Renaming and moves -/

theorem WRef.move_ren (f : WRef → Pos) (ρ : Pos → Pos) (k : ℕ) :
    ∀ r : WRef, (r.ren f k).move ρ = r.ren (fun r => ρ (f r)) k
  | .free _ => rfl
  | .bnd i => by
      simp only [WRef.ren]
      split_ifs <;> rfl

/-- ⭐**Moving a renamed type renames along the move.** -/
theorem Ty.move_ren (f : WRef → Pos) (ρ : Pos → Pos) (ν : Root → Name) :
    ∀ (k : ℕ) (A : Ty), (A.ren f k).move ρ ν = A.ren (fun r => ρ (f r)) k
  | _, .base => rfl
  | _, .unit => rfl
  | k, .prod A B => by rw [Ty.ren, Ty.move, Ty.move_ren f ρ ν k A, Ty.move_ren f ρ ν k B]; rfl
  | k, .nu B => by rw [Ty.ren, Ty.move, Ty.move_ren f ρ ν (k + 1) B]; rfl
  | k, .at w A => by rw [Ty.ren, Ty.move, Ty.move_ren f ρ ν k A, WRef.move_ren]; rfl
  | k, .dia A => by rw [Ty.ren, Ty.move, Ty.move_ren f ρ ν (k + 1) A]; rfl

/-! ## Meaning -/

theorem SemTy.ofTy_ren_lift {W : Type*} {Rel : WRef → Prop} {f : WRef → Pos} {k : ℕ}
    {ws₁ ws₂ : WRef → W} (h : ∀ r, r.Within Rel k → ws₁ (r.ren f k) = ws₂ r) (v : W) :
    ∀ r, r.Within Rel (k + 1) → RefMap.cons v ws₁ (r.ren f (k + 1)) = RefMap.cons v ws₂ r
  | .free q, hr => h (.free q) hr
  | .bnd 0, _ => by simp [WRef.ren, RefMap.cons]
  | .bnd (i + 1), hr => by
      by_cases hi : i < k
      · have e := h (.bnd i) (fun hk => absurd hk (Nat.not_le.mpr hi))
        simp only [WRef.ren, if_pos hi] at e
        simp only [WRef.ren, if_pos (Nat.succ_lt_succ hi), RefMap.cons]
        exact e
      · have hr' : (WRef.bnd i).Within Rel k := fun hk => by
          have := hr (Nat.succ_le_succ hk)
          rwa [Nat.add_sub_add_right] at this
        have e := h (.bnd i) hr'
        simp only [WRef.ren, if_neg hi] at e
        have hi' : ¬ i + 1 < k + 1 := fun h' => hi (Nat.lt_of_succ_lt_succ h')
        simp only [WRef.ren, if_neg hi', Nat.add_sub_add_right, RefMap.cons]
        exact e

/-- ⭐**A renamed type means the type**, when the positions' worlds are the references'. -/
theorem SemTy.ofTy_ren {W : Type*} {Rel : WRef → Prop} (f : WRef → Pos) :
    ∀ (k : ℕ) (ws₁ ws₂ : WRef → W) (w : W) (A : Ty), A.Within Rel k →
      (∀ r, r.Within Rel k → ws₁ (r.ren f k) = ws₂ r) →
      SemTy.ofTy ws₁ w (A.ren f k) = SemTy.ofTy ws₂ w A
  | _, _, _, _, .base, _, _ => rfl
  | _, _, _, _, .unit, _, _ => rfl
  | k, ws₁, ws₂, w, .prod A B, hA, h => by
      simp only [Ty.ren, SemTy.ofTy, SemTy.ofTy_ren f k ws₁ ws₂ w A hA.1 h,
        SemTy.ofTy_ren f k ws₁ ws₂ w B hA.2 h]
  | k, ws₁, ws₂, w, .nu B, hA, h => by
      simp only [Ty.ren, SemTy.ofTy]
      congr 1
      funext v
      exact SemTy.ofTy_ren f (k + 1) _ _ w B hA (SemTy.ofTy_ren_lift h v)
  | k, ws₁, ws₂, _, .at u A, hA, h => by
      simp only [Ty.ren, SemTy.ofTy, h u hA.1, SemTy.ofTy_ren f k ws₁ ws₂ _ A hA.2 h]
  | k, ws₁, ws₂, w, .dia A, hA, h => by
      simp only [Ty.ren, SemTy.ofTy]
      congr 1
      funext v
      exact SemTy.ofTy_ren f (k + 1) _ _ v A hA (SemTy.ofTy_ren_lift h v)

/-! ## Renaming and the type operations -/

theorem WRef.ren_abst {Rel : WRef → Prop} {f : WRef → Pos} {c c' : Pos}
    (hf : ∀ r, Rel r → f r ≠ c') (k : ℕ) :
    ∀ r : WRef, r.Within (RefSet.add Rel c) k →
      (r.ren (RefPos.upd f c c') k).abst k c' = (r.abst k c).ren f (k + 1)
  | .free q, hr => by
      by_cases e : q = c
      · subst e
        simp [WRef.ren, WRef.abst, RefPos.upd]
      · have hq : Rel (.free q) := hr.resolve_right fun h => e (WRef.free.inj h)
        have hne : f (.free q) ≠ c' := hf _ hq
        simp [WRef.ren, WRef.abst, RefPos.upd, e, hne]
  | .bnd i, hr => by
      by_cases hi : i < k
      · have hi' : ¬ k ≤ i := Nat.not_le.mpr hi
        simp [WRef.ren, WRef.abst, hi, hi', Nat.lt_succ_of_lt hi]
      · have hk : k ≤ i := Nat.le_of_not_lt hi
        have hb : Rel (.bnd (i - k)) := (hr hk).resolve_right fun h => by cases h
        have hne : f (.bnd (i - k)) ≠ c' := hf _ hb
        have hi' : ¬ i + 1 < k + 1 := fun h' => hi (Nat.lt_of_succ_lt_succ h')
        simp [WRef.ren, WRef.abst, hi, hk, RefPos.upd, hne, hi', Nat.add_sub_add_right]

/-- ⭐**Closing at a named binder, renamed**: the binder's position sent to the new branch `c'`,
    which no other reference reaches. -/
theorem Ty.ren_abst {Rel : WRef → Prop} {f : WRef → Pos} {c c' : Pos}
    (hf : ∀ r, Rel r → f r ≠ c') :
    ∀ (k : ℕ) (B : Ty), B.Within (RefSet.add Rel c) k →
      (B.ren (RefPos.upd f c c') k).abst k c' = (B.abst k c).ren f (k + 1)
  | _, .base, _ => rfl
  | _, .unit, _ => rfl
  | k, .prod A B, h => by
      simp only [Ty.ren, Ty.abst, Ty.ren_abst hf k A h.1, Ty.ren_abst hf k B h.2]
  | k, .nu B, h => by simp only [Ty.ren, Ty.abst, Ty.ren_abst hf (k + 1) B h]
  | k, .at w A, h => by
      simp only [Ty.ren, Ty.abst, Ty.ren_abst hf k A h.2, WRef.ren_abst hf k w h.1]
  | k, .dia A, h => by simp only [Ty.ren, Ty.abst, Ty.ren_abst hf (k + 1) A h]

theorem WRef.ren_shift (f : WRef → Pos) {k : ℕ} {p : Pos} :
    ∀ {u : WRef}, u.ren f k = .free p → (u.shift 0).ren f (k + 1) = .free p
  | .free _, h => h
  | .bnd j, h => by
      by_cases hj : j < k
      · simp [WRef.ren, hj] at h
      · have hj' : ¬ j + 1 < k + 1 := fun h' => hj (Nat.lt_of_succ_lt_succ h')
        simp only [WRef.ren, if_neg hj] at h
        simp only [WRef.shift, Nat.zero_le, if_true, WRef.ren, if_neg hj',
          Nat.add_sub_add_right]
        exact h

theorem WRef.ren_instW (f : WRef → Pos) {k : ℕ} {u : WRef} {p : Pos}
    (hu : u.ren f k = .free p) :
    ∀ r : WRef, (WRef.instW k u r).ren f k = (r.ren f (k + 1)).inst k p
  | .free _ => rfl
  | .bnd i => by
      by_cases e : i = k
      · subst e
        simp only [WRef.instW, if_true]
        rw [hu]
        simp [WRef.ren, WRef.inst]
      · by_cases hk : k < i
        · have h₁ : ¬ i - 1 < k := by omega
          have h₂ : ¬ i < k + 1 := by omega
          have h₃ : i - 1 - k = i - (k + 1) := by omega
          simp [WRef.instW, WRef.ren, WRef.inst, e, hk, h₁, h₂, h₃]
        · have h₁ : i < k := by omega
          simp [WRef.instW, WRef.ren, WRef.inst, e, hk, h₁, Nat.lt_succ_of_lt h₁]

/-- ⭐**Opening at a reference, renamed**: opening at its position. -/
theorem Ty.ren_instW (f : WRef → Pos) :
    ∀ (k : ℕ) (u : WRef) (p : Pos), u.ren f k = .free p → ∀ B : Ty,
      (B.instW k u).ren f k = (B.ren f (k + 1)).inst k p
  | _, _, _, _, .base => rfl
  | _, _, _, _, .unit => rfl
  | k, u, p, hu, .prod A B => by
      simp only [Ty.instW, Ty.ren, Ty.inst, Ty.ren_instW f k u p hu A, Ty.ren_instW f k u p hu B]
  | k, u, p, hu, .nu B => by
      simp only [Ty.instW, Ty.ren, Ty.inst,
        Ty.ren_instW f (k + 1) (u.shift 0) p (WRef.ren_shift f hu) B]
  | k, u, p, hu, .at w A => by
      simp only [Ty.instW, Ty.ren, Ty.inst, Ty.ren_instW f k u p hu A, WRef.ren_instW f hu w]
  | k, u, p, hu, .dia A => by
      simp only [Ty.instW, Ty.ren, Ty.inst,
        Ty.ren_instW f (k + 1) (u.shift 0) p (WRef.ren_shift f hu) A]

/-- A type avoiding a named binder's position is renamed alike wherever that position goes. -/
theorem Ty.ren_avoid (f : WRef → Pos) (c c' : Pos) :
    ∀ (k : ℕ) (A : Ty), A.Avoids c → A.ren (RefPos.upd f c c') k = A.ren f k
  | _, .base, _ => rfl
  | _, .unit, _ => rfl
  | k, .prod A B, h => by
      simp only [Ty.ren, Ty.ren_avoid f c c' k A h.1, Ty.ren_avoid f c c' k B h.2]
  | k, .nu B, h => by simp only [Ty.ren, Ty.ren_avoid f c c' (k + 1) B h]
  | k, .at w A, h => by
      have hw : w.ren (RefPos.upd f c c') k = w.ren f k := by
        cases w with
        | free q => simp [WRef.ren, RefPos.upd, h.1]
        | bnd i => simp [WRef.ren, RefPos.upd]
      simp only [Ty.ren, Ty.ren_avoid f c c' k A h.2, hw]
  | k, .dia A, h => by simp only [Ty.ren, Ty.ren_avoid f c c' (k + 1) A h]

/-! ## What is within -/

theorem WRef.within_shift {Rel : WRef → Prop} {k : ℕ} :
    ∀ {u : WRef}, u.Within Rel k → (u.shift 0).Within Rel (k + 1)
  | .free _, h => h
  | .bnd j, h => fun hk => by
      simp only [Nat.add_sub_add_right]
      exact h (Nat.le_of_succ_le_succ hk)

theorem WRef.within_instW {Rel : WRef → Prop} {k : ℕ} {u : WRef} (hu : u.Within Rel k) :
    ∀ {r : WRef}, r.Within Rel (k + 1) → (WRef.instW k u r).Within Rel k
  | .free _, h => h
  | .bnd i, h => by
      by_cases e : i = k
      · subst e
        simpa [WRef.instW] using hu
      · by_cases hk : k < i
        · simp only [WRef.instW, if_neg e, if_pos hk]
          intro _
          have := h (by omega)
          rwa [show i - (k + 1) = i - 1 - k by omega] at this
        · simp only [WRef.instW, if_neg e, if_neg hk]
          intro hk'
          omega

theorem Ty.within_instW {Rel : WRef → Prop} :
    ∀ {k : ℕ} {u : WRef} {B : Ty}, u.Within Rel k → B.Within Rel (k + 1) →
      (B.instW k u).Within Rel k
  | _, _, .base, _, _ => trivial
  | _, _, .unit, _, _ => trivial
  | _, _, .prod A B, hu, ⟨h₁, h₂⟩ =>
      ⟨Ty.within_instW (B := A) hu h₁, Ty.within_instW (B := B) hu h₂⟩
  | k, u, .nu B, hu, h => Ty.within_instW (k := k + 1) (u := u.shift 0) (B := B)
      (WRef.within_shift hu) h
  | _, _, .at _ A, hu, ⟨h₁, h₂⟩ => ⟨WRef.within_instW hu h₁, Ty.within_instW (B := A) hu h₂⟩
  | k, u, .dia A, hu, h => Ty.within_instW (k := k + 1) (u := u.shift 0) (B := A)
      (WRef.within_shift hu) h

theorem WRef.within_abst {Rel : WRef → Prop} {c : Pos} {k : ℕ} :
    ∀ {r : WRef}, r.Within (RefSet.add Rel c) k → (r.abst k c).Within Rel (k + 1)
  | .free q, h => by
      by_cases e : q = c
      · subst e
        simp only [WRef.abst, if_true, WRef.Within]
        intro hk
        omega
      · simp only [WRef.abst, if_neg e]
        exact h.resolve_right fun h' => e (WRef.free.inj h')
  | .bnd i, h => by
      by_cases hk : k ≤ i
      · simp only [WRef.abst, if_pos hk, WRef.Within]
        intro _
        rw [Nat.add_sub_add_right]
        exact (h hk).resolve_right fun h' => by cases h'
      · simp only [WRef.abst, if_neg hk, WRef.Within]
        intro hk'
        omega

theorem Ty.within_abst {Rel : WRef → Prop} {c : Pos} :
    ∀ {k : ℕ} {B : Ty}, B.Within (RefSet.add Rel c) k → (B.abst k c).Within Rel (k + 1)
  | _, .base, _ => trivial
  | _, .unit, _ => trivial
  | _, .prod A B, ⟨h₁, h₂⟩ => ⟨Ty.within_abst (B := A) h₁, Ty.within_abst (B := B) h₂⟩
  | k, .nu B, h => Ty.within_abst (k := k + 1) (B := B) h
  | _, .at _ A, ⟨h₁, h₂⟩ => ⟨WRef.within_abst h₁, Ty.within_abst (B := A) h₂⟩
  | k, .dia A, h => Ty.within_abst (k := k + 1) (B := A) h

/-- A renamed type is supported where the references in it are sent. -/
theorem Ty.supp_ren {Rel : WRef → Prop} {f : WRef → Pos} {P : Pos → Prop} {Q : Root → Prop}
    (hf : ∀ r, Rel r → P (f r)) :
    ∀ {k : ℕ} {A : Ty}, A.Within Rel k → (A.ren f k).Supp P Q k
  | _, .base, _ => trivial
  | _, .unit, _ => trivial
  | _, .prod A B, ⟨h₁, h₂⟩ => ⟨Ty.supp_ren hf (A := A) h₁, Ty.supp_ren hf (A := B) h₂⟩
  | k, .nu B, h => Ty.supp_ren hf (k := k + 1) (A := B) h
  | k, .at w A, ⟨h₁, h₂⟩ => by
      refine ⟨?_, Ty.supp_ren hf (A := A) h₂⟩
      cases w with
      | free q => exact hf _ h₁
      | bnd i =>
          by_cases hi : i < k
          · simp only [WRef.ren, if_pos hi]
            exact hi
          · simp only [WRef.ren, if_neg hi]
            exact hf _ (h₁ (Nat.le_of_not_lt hi))
  | k, .dia A, h => Ty.supp_ren hf (k := k + 1) (A := A) h

/-- ⭐**What is within a combinator**: its references and its binders' body types. -/
def Comb.Within {σ : Signature} (Rel : WRef → Prop) : Comb σ → Prop
  | .comp g h => g.Within Rel ∧ h.Within Rel
  | .pair g h => g.Within Rel ∧ h.Within Rel
  | .func _ gs => ∀ i, (gs i).Within Rel
  | .app u => Rel u
  | .atOut u => Rel u
  | .atIn u => Rel u
  | .atRe u => Rel u
  | .atMap u g => Rel u ∧ g.Within Rel
  | .atPair u => Rel u
  | .atUnit u => Rel u
  | .nuLam c B g => B.Within (RefSet.add Rel c) 0 ∧ g.Within (RefSet.add Rel c)
  | .diaLam y c B g => Rel y ∧ B.Within (RefSet.add Rel c) 0 ∧ g.Within (RefSet.add Rel c)
  | _ => True

theorem RefSet.add_mono {Rel Rel' : WRef → Prop} (h : ∀ r, Rel r → Rel' r) (c : Pos) :
    ∀ r, RefSet.add Rel c r → RefSet.add Rel' c r :=
  fun _ h' => h'.imp (h _) id

theorem Comb.Within.mono {σ : Signature} {Rel Rel' : WRef → Prop} (h : ∀ r, Rel r → Rel' r) :
    ∀ {P : Comb σ}, P.Within Rel → P.Within Rel'
  | .id, _ => trivial
  | .comp _ _, ⟨h₁, h₂⟩ => ⟨Comb.Within.mono h h₁, Comb.Within.mono h h₂⟩
  | .fst, _ => trivial
  | .snd, _ => trivial
  | .pair _ _, ⟨h₁, h₂⟩ => ⟨Comb.Within.mono h h₁, Comb.Within.mono h h₂⟩
  | .unit, _ => trivial
  | .func _ _, hg => fun i => Comb.Within.mono h (hg i)
  | .app _, hu => h _ hu
  | .atOut _, hu => h _ hu
  | .atIn _, hu => h _ hu
  | .atRe _, hu => h _ hu
  | .atJoin, _ => trivial
  | .atMap _ _, ⟨hu, hg⟩ => ⟨h _ hu, Comb.Within.mono h hg⟩
  | .atPair _, hu => h _ hu
  | .atUnit _, hu => h _ hu
  | .nuLam c _ _, ⟨hB, hg⟩ =>
      ⟨hB.mono (RefSet.add_mono h c), Comb.Within.mono (RefSet.add_mono h c) hg⟩
  | .diaLam _ c _ _, ⟨hy, hB, hg⟩ =>
      ⟨h _ hy, hB.mono (RefSet.add_mono h c), Comb.Within.mono (RefSet.add_mono h c) hg⟩

/-- ⭐**Typing keeps references within**: a combinator's target type, when its source's are. -/
theorem Comb.Has.within {σ : Signature} {Rel : WRef → Prop} :
    ∀ {P : Comb σ} {A B : Ty}, P.Has A B → P.Within Rel → A.Within Rel 0 → B.Within Rel 0
  | _, _, _, .id _, _, hA => hA
  | _, _, _, .comp hg hh, ⟨wg, wh⟩, hA => Comb.Has.within hg wg (Comb.Has.within hh wh hA)
  | _, _, _, .fst _ _, _, hA => hA.1
  | _, _, _, .snd _ _, _, hA => hA.2
  | _, _, _, .pair hg hh, ⟨wg, wh⟩, hA => ⟨Comb.Has.within hg wg hA, Comb.Has.within hh wh hA⟩
  | _, _, _, .unit _, _, _ => trivial
  | _, _, _, .func _ _, _, _ => trivial
  | _, _, _, .app _ _, hu, hA => Ty.within_instW (WRef.within_zero.mpr hu) hA
  | _, _, _, .atOut _ _, _, hA => hA.2
  | _, _, _, .atIn _ _, hu, hA => ⟨WRef.within_zero.mpr hu, hA⟩
  | _, _, _, .atRe _ _ _, hu, hA => ⟨WRef.within_zero.mpr hu, hA⟩
  | _, _, _, .atJoin _ _ _, _, hA => hA.2
  | _, _, _, .atMap _ hg, ⟨_, wg⟩, hA => ⟨hA.1, Comb.Has.within hg wg hA.2⟩
  | _, _, _, .atPair _ _ _, hu, hA => ⟨WRef.within_zero.mpr hu, hA.1.2, hA.2.2⟩
  | _, _, _, .atUnit _ _, hu, _ => ⟨WRef.within_zero.mpr hu, trivial⟩
  | _, _, _, .nuLam _ _, ⟨hB, _⟩, _ => Ty.within_abst hB
  | _, _, _, .diaLam _ _ _, ⟨_, hB, _⟩, _ => Ty.within_abst hB

/-! ## Finitely many references -/

/-- The references a type makes outside `k` binders. -/
def Ty.refs : ℕ → Ty → List WRef
  | _, .base => []
  | _, .unit => []
  | k, .prod A B => A.refs k ++ B.refs k
  | k, .nu B => B.refs (k + 1)
  | k, .at (.free q) A => .free q :: A.refs k
  | k, .at (.bnd i) A => (if i < k then [] else [.bnd (i - k)]) ++ A.refs k
  | k, .dia A => A.refs (k + 1)

theorem Ty.within_refs : ∀ (k : ℕ) (A : Ty), A.Within (· ∈ A.refs k) k
  | _, .base => trivial
  | _, .unit => trivial
  | k, .prod A B => ⟨(Ty.within_refs k A).mono fun _ h => List.mem_append_left _ h,
      (Ty.within_refs k B).mono fun _ h => List.mem_append_right _ h⟩
  | k, .nu B => Ty.within_refs (k + 1) B
  | k, .at (.free q) A => ⟨List.mem_cons_self,
      (Ty.within_refs k A).mono fun _ h => List.mem_cons_of_mem _ h⟩
  | k, .at (.bnd i) A => by
      refine ⟨fun hk => ?_, (Ty.within_refs k A).mono fun _ h => List.mem_append_right _ h⟩
      have hi : ¬ i < k := Nat.not_lt.mpr hk
      simp [Ty.refs, hi]
  | k, .dia A => Ty.within_refs (k + 1) A

/-- The references a combinator makes, its binders' positions included. -/
def Comb.refs {σ : Signature} : Comb σ → List WRef
  | .comp g h => g.refs ++ h.refs
  | .pair g h => g.refs ++ h.refs
  | .func _ gs => (List.finRange _).flatMap fun i => (gs i).refs
  | .app u => [u]
  | .atOut u => [u]
  | .atIn u => [u]
  | .atRe u => [u]
  | .atMap u g => u :: g.refs
  | .atPair u => [u]
  | .atUnit u => [u]
  | .nuLam _ B g => B.refs 0 ++ g.refs
  | .diaLam y _ B g => y :: (B.refs 0 ++ g.refs)
  | _ => []

theorem Comb.within_refs {σ : Signature} : ∀ P : Comb σ, P.Within (· ∈ P.refs)
  | .id => trivial
  | .comp g h => ⟨(Comb.within_refs g).mono fun _ h' => List.mem_append_left _ h',
      (Comb.within_refs h).mono fun _ h' => List.mem_append_right _ h'⟩
  | .fst => trivial
  | .snd => trivial
  | .pair g h => ⟨(Comb.within_refs g).mono fun _ h' => List.mem_append_left _ h',
      (Comb.within_refs h).mono fun _ h' => List.mem_append_right _ h'⟩
  | .unit => trivial
  | .func _ gs => fun i => (Comb.within_refs (gs i)).mono fun _ h' =>
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, h'⟩
  | .app _ => List.mem_singleton_self _
  | .atOut _ => List.mem_singleton_self _
  | .atIn _ => List.mem_singleton_self _
  | .atRe _ => List.mem_singleton_self _
  | .atJoin => trivial
  | .atMap _ g => ⟨List.mem_cons_self, (Comb.within_refs g).mono fun _ h' =>
      List.mem_cons_of_mem _ h'⟩
  | .atPair _ => List.mem_singleton_self _
  | .atUnit _ => List.mem_singleton_self _
  | .nuLam _ B g => ⟨(Ty.within_refs 0 B).mono fun _ h' => Or.inl (List.mem_append_left _ h'),
      (Comb.within_refs g).mono fun _ h' => Or.inl (List.mem_append_right _ h')⟩
  | .diaLam _ _ B g => ⟨List.mem_cons_self,
      (Ty.within_refs 0 B).mono fun _ h' =>
        Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ h')),
      (Comb.within_refs g).mono fun _ h' =>
        Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ h'))⟩

/-! ## Spines of positions -/

section Spine

variable [ModalSys]

/-- ⭐**A spine of positions**: every `@q` reached through products and `@` one arrow away. -/
def Ty.SpineL (L : Tree) : Pos → Ty → Prop
  | p, .prod A B => Ty.SpineL L p A ∧ Ty.SpineL L p B
  | p, .at (.free q) A => L.Arrow p q ∧ Ty.SpineL L q A
  | _, .at (.bnd _) _ => False
  | _, _ => True

/-- A well-formed spine of references, renamed: one of positions. -/
theorem Ty.Spine.ren {Arr : WRef → WRef → Prop} {Rel : WRef → Prop} {f : WRef → Pos}
    {L : Tree} (hA : ∀ a b, Arr a b → Rel a → Rel b → L.Arrow (f a) (f b)) :
    ∀ {x : WRef} {B : Ty}, B.Spine Arr x → B.Within Rel 0 → Rel x → (B.ren f 0).SpineL L (f x)
  | _, .base, _, _, _ => trivial
  | _, .unit, _, _, _ => trivial
  | _, .nu _, _, _, _ => trivial
  | _, .dia _, _, _, _ => trivial
  | _, .prod A B, ⟨h₁, h₂⟩, ⟨w₁, w₂⟩, hx =>
      ⟨Ty.Spine.ren hA (B := A) h₁ w₁ hx, Ty.Spine.ren hA (B := B) h₂ w₂ hx⟩
  | _, .at u A, ⟨h₁, h₂⟩, ⟨w₁, w₂⟩, hx => by
      have hu : Rel u := WRef.within_zero.mp w₁
      change ((Ty.at u _).ren f 0).SpineL L _
      rw [Ty.ren, WRef.ren_zero]
      exact ⟨hA _ _ h₁ hx hu, Ty.Spine.ren hA (B := A) h₂ w₂ hu⟩

end Spine

end V14
