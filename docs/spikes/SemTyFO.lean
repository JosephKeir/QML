import QML.QML_v14_Supp

/-!
# Spike: semantic types with first-order binders (carriers keyed by syntax over worlds)

Instead of `SemTy.nu (w : W) (F : W → SemTy W)`, a `ν`/`◇` body is kept as syntax whose
references are worlds or bound indices.  Checks:
1. the definitions go through (`STy`, `Frame'.Dom`, `ev`/`cont`'s types);
2. resolving a type along a map of references (`STy.ofTy`) commutes with opening a body
   (`ofTy_open`), the counterpart of `Env.semTy_inst`;
3. resolution is injective as soon as the map is injective on the type's support: no fresh worlds
   (`ofTy_inj`), the counterpart of `CanonTy`'s `SemTy.ofTy_inj` without `Grow.Fresh`;
4. the 2026-12-14 counterexample: `ν.base` and `ν.unit` have distinct carriers at any world.
-/

namespace V14.Spike

universe u

/-- A reference of a semantic type: a world, or a bound index. -/
inductive SRef (W : Type u) : Type u where
  | free (w : W)
  | bnd (i : ℕ)

/-- ⭐**Semantic types**: `Ty` with worlds in place of positions.  No formation world is recorded:
    `Dom w` supplies it. -/
inductive STy (W : Type u) : Type u where
  | base
  | unit
  | prod (S T : STy W)
  | nu (B : STy W)
  | at (r : SRef W) (S : STy W)
  | dia (A : STy W)

namespace SRef
variable {W : Type u}

/-- Open at index `k` with the world `v`; indices above `k` drop by one. -/
def open_ (k : ℕ) (v : W) : SRef W → SRef W
  | .free w => .free w
  | .bnd i => if i = k then .free v else if k < i then .bnd (i - 1) else .bnd i
end SRef

namespace STy
variable {W : Type u}

/-- ⭐**Opening a body** at index `k` with a world. -/
def open_ (k : ℕ) (v : W) : STy W → STy W
  | .base => .base
  | .unit => .unit
  | .prod S T => .prod (S.open_ k v) (T.open_ k v)
  | .nu B => .nu (B.open_ (k + 1) v)
  | .at r S => .at (r.open_ k v) (S.open_ k v)
  | .dia A => .dia (A.open_ (k + 1) v)

/-- A map of references, under `k` binders: indices below `k` stay bound, the rest (and every
    position) go to worlds by `ws`. -/
def liftRef (ws : WRef → W) (k : ℕ) : WRef → SRef W
  | .free p => .free (ws (.free p))
  | .bnd i => if i < k then .bnd i else .free (ws (.bnd (i - k)))

/-- ⭐**A type's meaning along a map of references**, under `k` binders. -/
def ofTyK (ws : WRef → W) : ℕ → Ty → STy W
  | _, .base => .base
  | _, .unit => .unit
  | k, .prod A B => .prod (ofTyK ws k A) (ofTyK ws k B)
  | k, .nu B => .nu (ofTyK ws (k + 1) B)
  | k, .at r A => .at (liftRef ws k r) (ofTyK ws k A)
  | k, .dia A => .dia (ofTyK ws (k + 1) A)

abbrev ofTy (ws : WRef → W) : Ty → STy W := ofTyK ws 0

/-- `▢0` to `v`, the others down one (as `RefMap.cons`). -/
def cons (v : W) (ws : WRef → W) : WRef → W
  | .free p => ws (.free p)
  | .bnd 0 => v
  | .bnd (i + 1) => ws (.bnd i)

theorem liftRef_open (ws : WRef → W) (v : W) (k : ℕ) (r : WRef) :
    (liftRef ws (k + 1) r).open_ k v = liftRef (cons v ws) k r := by
  cases r with
  | free p => rfl
  | bnd i =>
      simp only [liftRef]
      by_cases h₁ : i < k
      · simp [h₁, show i < k + 1 by omega, SRef.open_, show i ≠ k by omega,
          show ¬ k < i by omega]
      · by_cases h₂ : i = k
        · subst h₂; simp [SRef.open_, cons]
        · obtain ⟨j, hj⟩ : ∃ j, i - k = j + 1 := ⟨i - k - 1, by omega⟩
          have : i - (k + 1) = j := by omega
          simp [h₁, show ¬ i < k + 1 by omega, SRef.open_, cons, this, hj]

/-- ⭐**Opening commutes with meaning**: the body's meaning opened at `v` is the body's meaning
    with `▢0` sent to `v`.  (Counterpart of `Env.semTy_inst`.) -/
theorem ofTy_open (ws : WRef → W) (v : W) :
    ∀ (k : ℕ) (A : Ty), (ofTyK ws (k + 1) A).open_ k v = ofTyK (cons v ws) k A
  | _, .base => rfl
  | _, .unit => rfl
  | k, .prod A B => by simp only [ofTyK, open_, ofTy_open ws v k A, ofTy_open ws v k B]
  | k, .nu B => by simp only [ofTyK, open_, ofTy_open ws v (k + 1) B]
  | k, .at r A => by simp only [ofTyK, open_, liftRef_open, ofTy_open ws v k A]
  | k, .dia A => by simp only [ofTyK, open_, ofTy_open ws v (k + 1) A]

/-- The body of `ν.B` at `▢0 ↦ v`. -/
theorem ofTy_nu_open (ws : WRef → W) (v : W) (B : Ty) :
    (ofTyK ws 1 B).open_ 0 v = ofTy (cons v ws) B := ofTy_open ws v 0 B

/-! ### Injectivity, with no fresh worlds -/

theorem liftRef_inj {P : Pos → Prop} {k : ℕ} {ws : WRef → W}
    (hi : ∀ r r', r.Supp P 0 → r'.Supp P 0 → ws r = ws r' → r = r')
    {r r' : WRef} (hr : r.Supp P k) (hr' : r'.Supp P k)
    (e : liftRef ws k r = liftRef ws k r') : r = r' := by
  rcases r with p | i <;> rcases r' with q | j <;>
    simp only [liftRef, WRef.Supp] at e hr hr'
  · injection e with e; exact hi _ _ hr hr' e
  · simp [hr'] at e
  · simp [hr] at e
  · simp [hr, hr'] at e; rw [e]

/-- ⭐**Resolution is injective** on types supported by `P`, when `ws` is injective on the
    positions of `P`.  Bound indices stay bound, so no world new to both types is needed. -/
theorem ofTy_inj {P : Pos → Prop} {Q : Root → Prop} {ws : WRef → W}
    (hi : ∀ r r', r.Supp P 0 → r'.Supp P 0 → ws r = ws r' → r = r') :
    ∀ (k : ℕ) (A A' : Ty), A.Supp P Q k → A'.Supp P Q k →
      ofTyK ws k A = ofTyK ws k A' → A = A'
  | _, .base, .base, _, _, _ => rfl
  | _, .unit, .unit, _, _, _ => rfl
  | k, .prod A B, .prod A' B', h, h', e => by
      simp only [ofTyK, prod.injEq] at e
      rw [ofTy_inj hi k A A' h.1 h'.1 e.1, ofTy_inj hi k B B' h.2 h'.2 e.2]
  | k, .nu B, .nu B', h, h', e => by
      simp only [ofTyK, nu.injEq] at e
      rw [ofTy_inj hi (k + 1) B B' h h' e]
  | k, .at r A, .at r' A', h, h', e => by
      simp only [ofTyK, at.injEq] at e
      rw [liftRef_inj hi h.1 h'.1 e.1, ofTy_inj hi k A A' h.2 h'.2 e.2]
  | k, .dia A, .dia A', h, h', e => by
      simp only [ofTyK, dia.injEq] at e
      rw [ofTy_inj hi (k + 1) A A' h h' e]
  | _, .base, .unit, _, _, e => by cases e
  | _, .base, .prod .., _, _, e => by cases e
  | _, .base, .nu _, _, _, e => by cases e
  | _, .base, .at .., _, _, e => by cases e
  | _, .base, .dia _, _, _, e => by cases e
  | _, .unit, .base, _, _, e => by cases e
  | _, .unit, .prod .., _, _, e => by cases e
  | _, .unit, .nu _, _, _, e => by cases e
  | _, .unit, .at .., _, _, e => by cases e
  | _, .unit, .dia _, _, _, e => by cases e
  | _, .prod .., .base, _, _, e => by cases e
  | _, .prod .., .unit, _, _, e => by cases e
  | _, .prod .., .nu _, _, _, e => by cases e
  | _, .prod .., .at .., _, _, e => by cases e
  | _, .prod .., .dia _, _, _, e => by cases e
  | _, .nu _, .base, _, _, e => by cases e
  | _, .nu _, .unit, _, _, e => by cases e
  | _, .nu _, .prod .., _, _, e => by cases e
  | _, .nu _, .at .., _, _, e => by cases e
  | _, .nu _, .dia _, _, _, e => by cases e
  | _, .at .., .base, _, _, e => by cases e
  | _, .at .., .unit, _, _, e => by cases e
  | _, .at .., .prod .., _, _, e => by cases e
  | _, .at .., .nu _, _, _, e => by cases e
  | _, .at .., .dia _, _, _, e => by cases e
  | _, .dia _, .base, _, _, e => by cases e
  | _, .dia _, .unit, _, _, e => by cases e
  | _, .dia _, .prod .., _, _, e => by cases e
  | _, .dia _, .nu _, _, _, e => by cases e
  | _, .dia _, .at .., _, _, e => by cases e

end STy

/-! ## Frames and models over first-order semantic types -/

structure Frame' where
  W : Type u
  R : W → W → Prop
  D : W → Type u
  /-- `ν`-objects held at `w` with body `B` (one bound reference, `▢0`, the successor). -/
  Nec : W → STy W → Type u
  /-- Possible objects held at `w` with content type `A` (`▢0`, the world of the content). -/
  Pos : W → STy W → Type u

namespace Frame'
variable (F : Frame'.{u})

/-- ⭐**Objects of a semantic type at a world.**  A bound reference outside every binder (never
    met by a resolved type) is read at the current world. -/
def Dom : F.W → STy F.W → Type u
  | w, .base => F.D w
  | _, .unit => PUnit
  | w, .prod S T => Dom w S × Dom w T
  | w, .nu B => F.Nec w B
  | _, .at (.free v) S => Dom v S
  | w, .at (.bnd _) S => Dom w S
  | w, .dia A => F.Pos w A
end Frame'

/-- The model's evaluation maps, typed with opening in place of applying a family. -/
structure Model' where
  frame : Frame'.{u}
  ev : {w : frame.W} → {B : STy frame.W} → frame.Nec w B → (v : frame.W) → frame.R w v →
    frame.Dom w (B.open_ 0 v)
  ext : {w : frame.W} → {A : STy frame.W} → frame.Pos w A → frame.W → Prop
  cont : {w : frame.W} → {A : STy frame.W} → (p : frame.Pos w A) → (v : frame.W) →
    ext p v →
    frame.Dom v (A.open_ 0 v)

/-- The value of a `ν`-object of `ν.B` (resolved along `ws`) at `v` is an object of `B`'s meaning
    with `▢0 ↦ v`: one rewrite (`ofTy_nu_open`), as `Env.semTy_inst` now. -/
example (M : Model'.{u}) (ws : WRef → M.frame.W) {w : M.frame.W} (B : Ty)
    (n : M.frame.Dom w (STy.ofTy ws (.nu B))) (v : M.frame.W) (h : M.frame.R w v) :
    M.frame.Dom w (STy.ofTy (STy.cons v ws) B) :=
  STy.ofTy_nu_open ws v B ▸ M.ev (B := STy.ofTyK ws 1 B) n v h

/-- 4. The 2026-12-14 counterexample's types: `ν.base` and `ν.unit` are distinct carriers at every
    world, successors or not, so a model may leave the first empty and fill the second. -/
example {W : Type} (ws : WRef → W) : STy.ofTy ws (.nu .base) ≠ STy.ofTy ws (.nu .unit) := by
  simp [STy.ofTyK]

/-- The canonical keying, without fresh worlds: a carrier keyed by a resolved body has at most one
    syntactic body behind it among supported types. -/
example {W : Type} {P : Pos → Prop} {Q : Root → Prop} {ws : WRef → W}
    (hi : ∀ r r', r.Supp P 0 → r'.Supp P 0 → ws r = ws r' → r = r') (B B' : Ty)
    (h : B.Supp P Q 1) (h' : B'.Supp P Q 1) (e : STy.ofTyK ws 1 B = STy.ofTyK ws 1 B') :
    B = B' := STy.ofTy_inj hi 1 B B' h h' e

end V14.Spike
