import QML.QML_v14_CanonObj
import QML.QML_v14_Comb

/-!
# QML v14 — the canonical meanings of types

A type's canonical meaning (`Canon.csem`) resolves each position of the limit tree to itself as a
world (`Canon.wd`; others, and bound references outside every binder, to the root's world, as
`Env.ρ₀` does).  ⭐**Distinct types of a stage have distinct meanings** (`Canon.csem_inj`): under
`ν` and `◇` the families are told apart at a world new to the stage, which the isolated positions
supply (`Grow.Fresh`, `fresh_pos`).  So each carrier of the canonical model can be keyed by one
syntactic type.

The injectivity is proved once for any map of references (`SemTy.ofTy_inj`): references to
distinct worlds, and a supply of worlds new to each of a growing family of sets.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Telling types apart -/

/-- Under a binder: references still go to distinct worlds of the next set, a new world for the
    bound one. -/
theorem RefMap.cons_fresh {W : Type u} {Pm : ℕ → W → Prop} {P : Pos → Prop} {k m : ℕ}
    {ws : WRef → W} {v : W} (hv : Pm (m + 1) v) (hv' : ¬ Pm m v)
    (hmono : ∀ {m : ℕ} {v : W}, Pm m v → Pm (m + 1) v)
    (hm : ∀ r, r.Supp P k → Pm m (ws r))
    (hi : ∀ r r', r.Supp P k → r'.Supp P k → ws r = ws r' → r = r') :
    (∀ r, r.Supp P (k + 1) → Pm (m + 1) (RefMap.cons v ws r)) ∧
    (∀ r r', r.Supp P (k + 1) → r'.Supp P (k + 1) →
      RefMap.cons v ws r = RefMap.cons v ws r' → r = r') := by
  have hb : ∀ {i : ℕ}, i + 1 < k + 1 → i < k := Nat.lt_of_succ_lt_succ
  refine ⟨fun r hr => ?_, fun r r' hr hr' e => ?_⟩
  · rcases r with p | _ | i
    · exact hmono (hm _ hr)
    · exact hv
    · exact hmono (hm (.bnd i) (hb hr))
  · rcases r with p | _ | i <;> rcases r' with q | _ | j <;> simp only [RefMap.cons] at e
    · exact hi _ _ hr hr' e
    · exact absurd (e ▸ hm _ hr) hv'
    · cases hi (.free p) (.bnd j) hr (hb hr') e
    · exact absurd (e ▸ hm _ hr') hv'
    · rfl
    · exact absurd (e ▸ hm (.bnd j) (hb hr')) hv'
    · cases hi (.bnd i) (.free q) (hb hr) hr' e
    · exact absurd (e ▸ hm (.bnd i) (hb hr)) hv'
    · have := hi (.bnd i) (.bnd j) (hb hr) (hb hr') e
      injection this with this
      rw [this]

/-- ⭐**Types are told apart by their meanings**, when their references go to distinct worlds of a
    set of a growing family, each with a world new to it. -/
theorem SemTy.ofTy_inj {W : Type u} {Pm : ℕ → W → Prop}
    (hfresh : ∀ m, ∃ v, Pm (m + 1) v ∧ ¬ Pm m v) (hmono : ∀ {m : ℕ} {v : W}, Pm m v → Pm (m + 1) v)
    {P : Pos → Prop} {Q : Root → Prop} (A : Ty) :
    ∀ (B : Ty) {k m : ℕ} {ws : WRef → W} {w : W}, A.Supp P Q k → B.Supp P Q k →
      (∀ r, r.Supp P k → Pm m (ws r)) →
      (∀ r r', r.Supp P k → r'.Supp P k → ws r = ws r' → r = r') →
      SemTy.ofTy ws w A = SemTy.ofTy ws w B → A = B := by
  induction A with
  | base => intro B _ _ _ _ _ _ _ _ e; cases B <;> first | rfl | simp [SemTy.ofTy] at e
  | unit => intro B _ _ _ _ _ _ _ _ e; cases B <;> first | rfl | simp [SemTy.ofTy] at e
  | prod A₁ A₂ i₁ i₂ =>
      intro B _ _ _ _ hA hB hm hi e
      cases B <;> try simp only [SemTy.ofTy, reduceCtorEq, SemTy.prod.injEq] at e
      obtain ⟨e₁, e₂⟩ := e
      rw [i₁ _ hA.1 hB.1 hm hi e₁, i₂ _ hA.2 hB.2 hm hi e₂]
  | nu A ih =>
      intro B _ m _ _ hA hB hm hi e
      cases B <;> try simp only [SemTy.ofTy, reduceCtorEq, SemTy.nu.injEq, true_and] at e
      obtain ⟨v, hv, hv'⟩ := hfresh m
      obtain ⟨hm', hi'⟩ := RefMap.cons_fresh hv hv' hmono hm hi
      rw [ih _ hA hB hm' hi' (congrFun e v)]
  | «at» u A ih =>
      intro B _ _ _ _ hA hB hm hi e
      cases B <;> try simp only [SemTy.ofTy, reduceCtorEq, SemTy.at.injEq] at e
      obtain ⟨e₁, e₂⟩ := e
      obtain rfl := hi _ _ hA.1 hB.1 e₁
      rw [ih _ hA.2 hB.2 hm hi e₂]
  | dia A ih =>
      intro B _ m _ _ hA hB hm hi e
      cases B <;> try simp only [SemTy.ofTy, reduceCtorEq, SemTy.dia.injEq, true_and] at e
      obtain ⟨v, hv, hv'⟩ := hfresh m
      obtain ⟨hm', hi'⟩ := RefMap.cons_fresh hv hv' hmono hm hi
      rw [ih _ hA hB hm' hi' (congrFun e v)]

/-! ## The canonical meanings -/

/-- ⭐**A new position after every stage.** -/
def Grow.Fresh (g : Grow) : Prop := ∀ n, ∃ p, (g.L (n + 1)).Has p ∧ ¬ (g.L n).Has p

/-- The Henkin chain's limit has new positions. -/
theorem fresh_grow {Γ₀ : Ctx} (s₀ : Stage Γ₀ σ) (e : ℕ → Req σ) : (grow s₀ e).Fresh :=
  fresh_pos s₀ e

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

/-- ⭐**A type's canonical meaning** at a world. -/
noncomputable abbrev csem (w : g.World) (T : Ty) : SemTy g.World := SemTy.ofTy (ws₀ g) w T

variable {g}

theorem wd_val {p : Pos} (h : ∃ n, (g.L n).Has p) : wd g p = ⟨p, h⟩ := dif_pos h

theorem wd_world (w : g.World) : wd g w.1 = w := wd_val w.2

theorem wd_stage {n : ℕ} {p : Pos} (h : (g.L n).Has p) : wd g p = ⟨p, n, h⟩ := wd_val ⟨n, h⟩

/-- ⭐**Distinct types of a stage have distinct meanings.** -/
theorem csem_inj (hf : g.Fresh) {n : ℕ} {A B : Ty} (hA : (g.L n).SuppTy A)
    (hB : (g.L n).SuppTy B) {w : g.World} (e : csem g w A = csem g w B) : A = B := by
  refine SemTy.ofTy_inj (Pm := fun m (x : g.World) => (g.L (n + m)).Has x.1) (m := 0)
    (fun m => ?_) (fun {m} {_} h => Grow.has_up (Nat.le_succ (n + m)) h) A B hA hB
    (fun r hr => ?_) (fun r r' hr hr' e => ?_) e
  · obtain ⟨p, hp, hp'⟩ := hf (n + m)
    exact ⟨⟨p, _, hp⟩, hp, hp'⟩
  · match r, hr with
    | .free p, hr =>
        change (g.L (n + 0)).Has (wd g p).1
        rw [wd_stage hr]
        exact hr
  · match r, r', hr, hr', e with
    | .free p, .free q, hr, hr', e =>
        change wd g p = wd g q at e
        rw [wd_stage hr, wd_stage hr'] at e
        exact congrArg WRef.free (congrArg Subtype.val e)

end Canon

end V14
