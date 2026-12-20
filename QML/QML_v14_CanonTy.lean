import QML.QML_v14_CanonObj
import QML.QML_v14_Comb

/-!
# QML v14 — the canonical meanings of types

A type's canonical meaning (`Canon.csem`) resolves each position of the limit tree to itself as a
world (`Canon.wd`; others, and bound references outside every binder, to the root's world, as
`Env.ρ₀` does).  ⭐**Distinct types of a stage have distinct meanings** (`Canon.csem_inj`):
positions go to distinct worlds and bound references stay bound (plan §7.2n), so each carrier of
the canonical model can be keyed by one syntactic type.

The injectivity is proved once for any map of references (`SemTy.ofTyK_inj`).
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Telling types apart -/

/-- Under `k` binders, references go to distinct places: bound ones stay, the others to
    distinct worlds. -/
theorem SemTy.atRef_inj {W : Type u} {P : Pos → Prop} {k : ℕ} {ws : WRef → W}
    (hi : ∀ r r', r.Supp P 0 → r'.Supp P 0 → ws r = ws r' → r = r')
    {r r' : WRef} (hr : r.Supp P k) (hr' : r'.Supp P k) {S S' : SemTy W}
    (e : SemTy.atRef ws k r S = SemTy.atRef ws k r' S') : r = r' ∧ S = S' := by
  rcases r with p | i <;> rcases r' with q | j <;>
    simp only [SemTy.atRef_free, SemTy.atRef_bnd, WRef.Supp] at e hr hr'
  · simp only [SemTy.at.injEq] at e
    exact ⟨hi _ _ hr hr' e.1, e.2⟩
  · simp [hr'] at e
  · simp [hr] at e
  · simp only [hr, hr', if_true, SemTy.atB.injEq] at e
    exact ⟨congrArg WRef.bnd e.1, e.2⟩

/-- `@r` under binders is `@` at a world or at a bound index. -/
theorem SemTy.atRef_cases {W : Type u} (ws : WRef → W) (k : ℕ) (r : WRef) (S : SemTy W) :
    (∃ v, SemTy.atRef ws k r S = .at v S) ∨ (∃ i, SemTy.atRef ws k r S = .atB i S) := by
  rcases r with p | i
  · exact Or.inl ⟨_, rfl⟩
  · by_cases h : i < k
    · exact Or.inr ⟨i, by simp [h]⟩
    · exact Or.inl ⟨ws (.bnd (i - k)), by simp [h]⟩

/-- ⭐**Types are told apart by their meanings** under `k` binders, when their positions go to
    distinct worlds.  Bound references stay bound, so no world new to both types is needed
    (plan §7.2n). -/
theorem SemTy.ofTyK_inj {W : Type u} {P : Pos → Prop} {Q : Root → Prop} {ws : WRef → W}
    (hi : ∀ r r', r.Supp P 0 → r'.Supp P 0 → ws r = ws r' → r = r') :
    ∀ (k : ℕ) (A B : Ty), A.Supp P Q k → B.Supp P Q k →
      SemTy.ofTyK ws k A = SemTy.ofTyK ws k B → A = B
  | _, .base, .base, _, _, _ => rfl
  | _, .unit, .unit, _, _, _ => rfl
  | k, .prod A B, .prod A' B', h, h', e => by
      simp only [SemTy.ofTyK, SemTy.prod.injEq] at e
      rw [SemTy.ofTyK_inj hi k A A' h.1 h'.1 e.1, SemTy.ofTyK_inj hi k B B' h.2 h'.2 e.2]
  | k, .nu B, .nu B', h, h', e => by
      simp only [SemTy.ofTyK, SemTy.nu.injEq] at e
      rw [SemTy.ofTyK_inj hi (k + 1) B B' h h' e]
  | k, .at r A, .at r' A', h, h', e => by
      obtain ⟨rfl, e'⟩ := SemTy.atRef_inj hi h.1 h'.1 e
      rw [SemTy.ofTyK_inj hi k A A' h.2 h'.2 e']
  | k, .dia A, .dia A', h, h', e => by
      simp only [SemTy.ofTyK, SemTy.dia.injEq] at e
      rw [SemTy.ofTyK_inj hi (k + 1) A A' h h' e]
  | k, .base, .unit, _, _, e
  | k, .base, .prod .., _, _, e
  | k, .base, .nu _, _, _, e
  | k, .base, .dia _, _, _, e
  | k, .unit, .base, _, _, e
  | k, .unit, .prod .., _, _, e
  | k, .unit, .nu _, _, _, e
  | k, .unit, .dia _, _, _, e
  | k, .prod .., .base, _, _, e
  | k, .prod .., .unit, _, _, e
  | k, .prod .., .nu _, _, _, e
  | k, .prod .., .dia _, _, _, e
  | k, .nu _, .base, _, _, e
  | k, .nu _, .unit, _, _, e
  | k, .nu _, .prod .., _, _, e
  | k, .nu _, .dia _, _, _, e
  | k, .dia _, .base, _, _, e
  | k, .dia _, .unit, _, _, e
  | k, .dia _, .prod .., _, _, e
  | k, .dia _, .nu _, _, _, e => by simp [SemTy.ofTyK] at e
  | k, .at r A, .base, _, _, e
  | k, .at r A, .unit, _, _, e
  | k, .at r A, .prod .., _, _, e
  | k, .at r A, .nu _, _, _, e
  | k, .at r A, .dia _, _, _, e => by
      rcases SemTy.atRef_cases ws k r (SemTy.ofTyK ws k A) with ⟨v, hv⟩ | ⟨i, hv⟩ <;>
        simp only [SemTy.ofTyK, hv, reduceCtorEq] at e
  | k, .base, .at r A, _, _, e
  | k, .unit, .at r A, _, _, e
  | k, .prod .., .at r A, _, _, e
  | k, .nu _, .at r A, _, _, e
  | k, .dia _, .at r A, _, _, e => by
      rcases SemTy.atRef_cases ws k r (SemTy.ofTyK ws k A) with ⟨v, hv⟩ | ⟨i, hv⟩ <;>
        simp only [SemTy.ofTyK, hv, reduceCtorEq] at e

/-- The same outside every binder. -/
theorem SemTy.ofTy_inj {W : Type u} {P : Pos → Prop} {Q : Root → Prop} {ws : WRef → W}
    (hi : ∀ r r', r.Supp P 0 → r'.Supp P 0 → ws r = ws r' → r = r') {A B : Ty}
    (hA : A.Supp P Q 0) (hB : B.Supp P Q 0) (e : SemTy.ofTy ws A = SemTy.ofTy ws B) : A = B := by
  rw [← SemTy.ofTyK_zero, ← SemTy.ofTyK_zero] at e
  exact SemTy.ofTyK_inj hi 0 A B hA hB e

/-! ## The canonical meanings -/

namespace Canon

variable (g : Grow)

/-- The root's world. -/
def rootW : g.World := ⟨g.root, 0, g.has⟩

open Classical in
/-- ⭐**A position's world**: itself in the limit, else the root's. -/
noncomputable def wd (p : Pos) : g.World := if h : ∃ n, (g.L n).Has p then ⟨p, h⟩ else rootW g

/-- References' worlds: positions their own, bound ones (outside every binder) `[]`'s, as
    `Env.ρ₀`. -/
noncomputable def ws₀ : WRef → g.World
  | .free p => wd g p
  | .bnd _ => wd g []

/-- ⭐**A type's canonical meaning.** -/
noncomputable abbrev csem (T : Ty) : SemTy g.World := SemTy.ofTy (ws₀ g) T

/-- ⭐**A body's canonical meaning** (`▢0` bound). -/
noncomputable abbrev csemB (B : Ty) : SemTy g.World := SemTy.ofTyK (ws₀ g) 1 B

variable {g}

theorem wd_val {p : Pos} (h : ∃ n, (g.L n).Has p) : wd g p = ⟨p, h⟩ := dif_pos h

theorem wd_world (w : g.World) : wd g w.1 = w := wd_val w.2

theorem wd_stage {n : ℕ} {p : Pos} (h : (g.L n).Has p) : wd g p = ⟨p, n, h⟩ := wd_val ⟨n, h⟩

/-- References of a stage go to distinct worlds. -/
theorem ws₀_inj {n : ℕ} : ∀ r r' : WRef, r.Supp (g.L n).Has 0 → r'.Supp (g.L n).Has 0 →
    ws₀ g r = ws₀ g r' → r = r'
  | .free p, .free q, hr, hr', e => by
      change wd g p = wd g q at e
      rw [wd_stage hr, wd_stage hr'] at e
      exact congrArg WRef.free (congrArg Subtype.val e)

/-- ⭐**Distinct types of a stage have distinct meanings.** -/
theorem csem_inj {n : ℕ} {A B : Ty} (hA : (g.L n).SuppTy A) (hB : (g.L n).SuppTy B)
    (e : csem g A = csem g B) : A = B :=
  SemTy.ofTy_inj ws₀_inj hA hB e

/-- Distinct bodies of a stage have distinct meanings. -/
theorem csemB_inj {n : ℕ} {A B : Ty} (hA : (g.L n).SuppTy (.nu A)) (hB : (g.L n).SuppTy (.nu B))
    (e : csemB g A = csemB g B) : A = B :=
  SemTy.ofTyK_inj ws₀_inj 1 A B hA hB e

end Canon

end V14
