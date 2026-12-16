import QML.QML_v14_Countable

/-!
# QML v14 — a growing tree, and what holds in its limit

As V13's.  The canonical model is **one infinite tree**, the limit of a growing sequence of finite
ones (`Grow`): their stages share the next bound name, and the judgment's focus (`root`).  A
context lies in the limit (`Ctx.Lim`) when its tree lies within some stage.  With no walk, a
stage's context is used as it is (V13 took it at the root, without a route).

`Holds g S x`: the hypothesis `x` follows from the set `S` at some stage, read in that stage's tree
(`Ctx.on`).  By `use` (weakening and cut in one) what holds is closed under proof (`Holds.cut`), and
a formula holds at a context just when its weakening does at a larger one (`Holds.wk_iff`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Growing trees -/

/-- ⭐**A growing tree**: the contexts of the stages, each tree within the next, with one next bound
    name, and a position they share. -/
structure Grow where
  C : ℕ → Ctx
  step : ∀ n, (C n).In (C (n + 1))
  root : Pos
  has : (C 0).tree.Has root

namespace Grow

variable (g : Grow)

theorem mono_in {n m : ℕ} (h : n ≤ m) : (g.C n).In (g.C m) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (g.step _)

/-- A stage's tree. -/
abbrev L (n : ℕ) : Tree := (g.C n).tree

theorem mono {n m : ℕ} (h : n ≤ m) : (g.L n).Le (g.L m) := (g.mono_in h).tree

end Grow

/-- ⭐**The context lies in the limit.** -/
def Ctx.Lim (Δ : Ctx) (g : Grow) : Prop := ∃ n, Δ.In (g.C n)

theorem Ctx.In.up {Δ : Ctx} {g : Grow} {n m : ℕ} (h : Δ.In (g.C n)) (hm : n ≤ m) :
    Δ.In (g.C m) := h.trans (g.mono_in hm)

theorem Ctx.Lim.of_in {Δ Δ' : Ctx} {g : Grow} (h : Δ'.Lim g) (hi : Δ.In Δ') : Δ.Lim g :=
  h.imp fun _ h => hi.trans h

/-- A context's place on a tree, carried to a larger tree. -/
theorem Ctx.on_inc {Δ C C' : Ctx} (hx : Δ.In C) (h : C.In C') :
    (Δ.on C hx).Inc (Δ.on C' (hx.trans h)) := ⟨h.tree, rfl, h.sd⟩

/-- Weakening twice is weakening once. -/
theorem WFF.wk_wk {Γ Γ' Γ'' : Ctx} (h : Γ.Inc Γ') (h' : Γ'.Inc Γ'') (φ : WFF σ Γ) :
    (φ.wk h).wk h' = φ.wk (h.trans h') :=
  eq_of_heq (WFF.move_move h.moves h'.moves (h.trans h').moves rfl (fun _ _ => rfl)
    (fun _ _ => rfl) φ)

/-- A proof of a weakening, at an equal context. -/
def Proof.Raw.retarget {Δ Γ₁ Γ₂ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Δ} (e : Γ₁ = Γ₂)
    (h₁ : Δ.Inc Γ₁) (h₂ : Δ.Inc Γ₂) (p : Proof.Raw σ Γ₁ H (φ.wk h₁)) : Proof.Raw σ Γ₂ H (φ.wk h₂) :=
        by
  subst e
  exact p

/-! ## What holds -/

/-- The formula follows from the set at the stage `n`. -/
def HoldsAt (g : Grow) (S : Set (Hyp σ)) (n : ℕ) (x : Hyp σ) (hx : x.1.In (g.C n)) : Prop :=
  ∃ H : List (Hyp σ), (∀ y ∈ H, y ∈ S) ∧ HypsIn H (g.C n) ∧
    Nonempty (Proof.Raw σ (x.1.on (g.C n) hx) H (x.2.wk (Ctx.inc_on hx)))

/-- ⭐**The formula follows from the set**, at some stage. -/
def Holds (g : Grow) (S : Set (Hyp σ)) (x : Hyp σ) : Prop :=
  ∃ (n : ℕ) (hx : x.1.In (g.C n)), HoldsAt g S n x hx

variable {g : Grow} {S : Set (Hyp σ)}

/-- A proof at a stage, carried to a later stage. -/
def Proof.Raw.up {x : Hyp σ} {H : List (Hyp σ)} {C C' : Ctx} (hx : x.1.In C) (hC : C.In C')
    (hin : HypsIn H C) (p : Proof.Raw σ (x.1.on C hx) H (x.2.wk (Ctx.inc_on hx))) :
    Proof.Raw σ (x.1.on C' (hx.trans hC)) H (x.2.wk (Ctx.inc_on (hx.trans hC))) :=
  Proof.Raw.cast (WFF.wk_wk _ _ _) (Proof.Raw.weakTo (Ctx.on_inc hx hC)
    (fun y hy => ⟨(hin y hy).tree, (hin y hy).sd⟩) p)

theorem HoldsAt.up {n m : ℕ} (hm : n ≤ m) {x : Hyp σ} {hx : x.1.In (g.C n)}
    (h : HoldsAt g S n x hx) : HoldsAt g S m x (hx.up hm) := by
  obtain ⟨H, hS, hin, ⟨p⟩⟩ := h
  exact ⟨H, hS, fun y hy => (hin y hy).up hm, ⟨Proof.Raw.up hx (g.mono_in hm) hin p⟩⟩

theorem Holds.lim {x : Hyp σ} (h : Holds g S x) : x.1.Lim g := h.imp fun _ h => h.1

theorem Holds.of_mem {x : Hyp σ} (hx : x ∈ S) (hl : x.1.Lim g) : Holds g S x := by
  obtain ⟨n, hn⟩ := hl
  refine ⟨n, hn, [x], fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, fun y hy => by
    rw [List.mem_singleton.mp hy]; exact hn, ⟨.ax List.mem_cons_self (Ctx.inc_on hn)⟩⟩

/-- Every member of a list holds at one stage, from one list of members of the set. -/
theorem Holds.gather : ∀ (H₀ : List (Hyp σ)), (∀ y ∈ H₀, Holds g S y) → ∀ n₀ : ℕ, ∃ n, n₀ ≤ n ∧
    ∃ H : List (Hyp σ), (∀ y ∈ H, y ∈ S) ∧ HypsIn H (g.C n) ∧
      ∀ y ∈ H₀, ∃ hy : y.1.In (g.C n),
        Nonempty (Proof.Raw σ (y.1.on (g.C n) hy) H (y.2.wk (Ctx.inc_on hy)))
  | [], _, n₀ => ⟨n₀, le_rfl, [], (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h)⟩
  | y :: H₀, h, n₀ => by
      obtain ⟨n₁, hy₁, H₁, hS₁, hin₁, ⟨p₁⟩⟩ := h y List.mem_cons_self
      obtain ⟨n, hn, H₂, hS₂, hin₂, hp₂⟩ :=
        Holds.gather H₀ (fun z hz => h z (List.mem_cons_of_mem _ hz)) (max n₀ n₁)
      have hle : n₁ ≤ n := le_of_max_le_right hn
      have p₁' := Proof.Raw.up hy₁ (g.mono_in hle) hin₁ p₁
      refine ⟨n, le_of_max_le_left hn, H₁ ++ H₂, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
      · rcases List.mem_append.mp hz with hz | hz
        · exact hS₁ z hz
        · exact hS₂ z hz
      · rcases List.mem_append.mp hz with hz | hz
        · exact (hin₁ z hz).up hle
        · exact hin₂ z hz
      · rcases List.mem_cons.mp hz with e | hz
        · rw [e]
          exact ⟨_, ⟨Proof.Raw.addHyps p₁' fun _ h => List.mem_append_left _ h⟩⟩
        · obtain ⟨hz', ⟨q⟩⟩ := hp₂ z hz
          exact ⟨hz', ⟨q.addHyps fun _ h => List.mem_append_right _ h⟩⟩

/-- ⭐**What holds is closed under proof.** -/
theorem Holds.cut {Δ : Ctx} (hΔ : Δ.Lim g) {H₀ : List (Hyp σ)} (hin : HypsIn H₀ Δ)
    (hH : ∀ y ∈ H₀, Holds g S y) {φ : WFF σ Δ} (p : Proof.Raw σ Δ H₀ φ) : Holds g S ⟨Δ, φ⟩ := by
  obtain ⟨n₀, h₀⟩ := hΔ
  obtain ⟨n, hn, H, hS, hinH, hp⟩ := Holds.gather H₀ hH n₀
  have hΔn := h₀.up hn
  refine ⟨n, hΔn, H, hS, hinH, ⟨.use (Ctx.inc_on hΔn) hin (fun i y hi hy => ?_) p⟩⟩
  have hm := List.mem_of_getElem? hi
  exact Classical.choice (hp y hm).choose_spec

/-- A theorem holds everywhere in the limit. -/
theorem Holds.thm {Δ : Ctx} (hΔ : Δ.Lim g) {φ : WFF σ Δ} (p : Proof.Raw σ Δ [] φ) :
    Holds g S ⟨Δ, φ⟩ :=
  Holds.cut hΔ (fun _ h => by cases h) (fun _ h => by cases h) p

/-- A consequence of one fact. -/
theorem Holds.map {Δ : Ctx} {φ ψ : WFF σ Δ} (h : Holds g S ⟨Δ, φ⟩) (p : Proof.Raw σ Δ [⟨Δ, φ⟩] ψ) :
    Holds g S ⟨Δ, ψ⟩ :=
  Holds.cut h.lim (fun x hx => by rw [List.mem_singleton.mp hx]; exact .refl Δ)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact h) p

/-- A consequence of two facts. -/
theorem Holds.map₂ {Δ : Ctx} {φ ψ χ : WFF σ Δ} (h₁ : Holds g S ⟨Δ, φ⟩) (h₂ : Holds g S ⟨Δ, ψ⟩)
    (p : Proof.Raw σ Δ [⟨Δ, φ⟩, ⟨Δ, ψ⟩] χ) : Holds g S ⟨Δ, χ⟩ :=
  Holds.cut h₁.lim (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .refl Δ
      · rw [List.mem_singleton.mp hx]; exact .refl Δ)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h₁
      · rw [List.mem_singleton.mp hx]; exact h₂) p

/-- ⭐**A formula holds just when its weakening does.** -/
theorem Holds.wk_iff {Δ Δ' : Ctx} (h : Δ.Inc Δ') (hΔ' : Δ'.Lim g) {φ : WFF σ Δ} :
    Holds g S ⟨Δ', φ.wk h⟩ ↔ Holds g S ⟨Δ, φ⟩ := by
  constructor
  · rintro ⟨n, hx, H, hS, hin, ⟨p⟩⟩
    have hΔ : Δ.In (g.C n) := h.in.trans hx
    exact ⟨n, hΔ, H, hS, hin, ⟨Proof.Raw.retarget (Ctx.on_focus hx hΔ h.focus) _ _
      (Proof.Raw.cast (WFF.wk_wk h (Ctx.inc_on hx) φ) p)⟩⟩
  · intro h'
    exact Holds.cut hΔ' (fun x hx => by rw [List.mem_singleton.mp hx]; exact h.in)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact h') (.ax List.mem_cons_self h)

theorem Holds.and_iff {Δ : Ctx} {φ ψ : WFF σ Δ} :
    Holds g S ⟨Δ, φ.and ψ⟩ ↔ Holds g S ⟨Δ, φ⟩ ∧ Holds g S ⟨Δ, ψ⟩ :=
  ⟨fun h => ⟨h.map (.and_elim1 (Proof.Raw.hyp List.mem_cons_self)),
      h.map (.and_elim2 (Proof.Raw.hyp List.mem_cons_self))⟩,
    fun h => h.1.map₂ h.2 (.and_intro (Proof.Raw.hyp List.mem_cons_self)
      (Proof.Raw.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

theorem Holds.top {Δ : Ctx} (hΔ : Δ.Lim g) : Holds g S ⟨Δ, .top⟩ := Holds.thm hΔ .top_intro

/-! ## Consistent and complete sets -/

/-- ⭐**No contradiction holds.** -/
def Consistent (g : Grow) (S : Set (Hyp σ)) : Prop := ∀ Δ : Ctx, ¬ Holds g S ⟨Δ, .bot⟩

/-- ⭐**Every formula of the limit is decided.** -/
def Complete (g : Grow) (S : Set (Hyp σ)) : Prop :=
  ∀ Δ : Ctx, Δ.Lim g → ∀ φ : WFF σ Δ, Holds g S ⟨Δ, φ⟩ ∨ Holds g S ⟨Δ, φ.neg⟩

section Theory

variable (hc : Consistent g S) (hm : Complete g S)
include hc

theorem Holds.not_both {Δ : Ctx} {φ : WFF σ Δ} (h₁ : Holds g S ⟨Δ, φ⟩)
    (h₂ : Holds g S ⟨Δ, φ.neg⟩) : False :=
  hc Δ (h₁.map₂ h₂ (.imp_elim (Proof.Raw.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    (Proof.Raw.hyp List.mem_cons_self)))

include hm

theorem Holds.neg_iff {Δ : Ctx} (hΔ : Δ.Lim g) {φ : WFF σ Δ} :
    Holds g S ⟨Δ, φ.neg⟩ ↔ ¬ Holds g S ⟨Δ, φ⟩ :=
  ⟨fun h h' => Holds.not_both hc h' h, fun h => (hm Δ hΔ φ).resolve_left h⟩

theorem Holds.imp_iff {Δ : Ctx} (hΔ : Δ.Lim g) {φ ψ : WFF σ Δ} :
    Holds g S ⟨Δ, φ.imp ψ⟩ ↔ (Holds g S ⟨Δ, φ⟩ → Holds g S ⟨Δ, ψ⟩) := by
  refine ⟨fun h h' => h.map₂ h' (.imp_elim (Proof.Raw.hyp List.mem_cons_self)
    (Proof.Raw.hyp (List.mem_cons_of_mem _ List.mem_cons_self))), fun h => ?_⟩
  rcases hm Δ hΔ φ with h' | h'
  · exact (h h').map (.imp_intro (Proof.Raw.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact h'.map (.imp_intro (Proof.Raw.exfalso (.imp_elim
      (Proof.Raw.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
          (Proof.Raw.hyp List.mem_cons_self))))

theorem Holds.or_iff {Δ : Ctx} (hΔ : Δ.Lim g) {φ ψ : WFF σ Δ} :
    Holds g S ⟨Δ, φ.or ψ⟩ ↔ Holds g S ⟨Δ, φ⟩ ∨ Holds g S ⟨Δ, ψ⟩ := by
  refine ⟨fun h => ?_, fun h => h.elim (fun h => h.map (.or_intro1 _ (Proof.Raw.hyp
    List.mem_cons_self))) fun h => h.map (.or_intro2 _ (Proof.Raw.hyp List.mem_cons_self))⟩
  rcases hm Δ hΔ φ with h' | h'
  · exact Or.inl h'
  · right
    refine h.map₂ h' (.or_elim (Proof.Raw.hyp List.mem_cons_self) (Proof.Raw.exfalso (.imp_elim
      (Proof.Raw.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (Proof.Raw.hyp List.mem_cons_self))) (Proof.Raw.hyp List.mem_cons_self))

end Theory

end V14
