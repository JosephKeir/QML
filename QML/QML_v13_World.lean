import QML.QML_v13_Pack

/-!
# QML v13 — theories over growing stacks, and worlds

Spec §5.12.  A `Chain` is a growing sequence of stacks of one height: a language with infinitely
many names, every formula of which lives at some stage.  `Holds c S x`: the formula `x` follows
from the set `S` at some stage of `c`.  By cut (`Proof.cutAll`) what holds is closed under proof
(`Holds.cut`).

⭐A **world** of the canonical model is a chain with a consistent set of formulas that decides every
formula of the top layer, names the witness of every existential there, opens every witness it says
is present, and has the objects the strong laws ask for, for itself (`World.cover`) and for its
children (`World.sat`).  Its stack has all the layers of its ancestors, so it names their objects:
what a parent's necessary object is at a child is the same address, one step on.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Chains -/

/-- ⭐**A growing sequence of stacks** of one height, focused at layer `top`, with `up` layers above
    it. -/
structure Chain where
  top : ℕ
  up : ℕ
  L : ℕ → Stack
  len : ∀ n, (L n).length = top + 1 + up
  step : ∀ n, (L n).Le (L (n + 1))
  wf : ∀ n, (L n).BndBelow 0 ∧ (L n).OpenOk

namespace Chain

variable (c : Chain)

theorem mono {n m : ℕ} (h : n ≤ m) : (c.L n).Le (c.L m) := by
  induction h with
  | refl => exact Stack.Le.refl _
  | step _ ih => exact ih.trans (c.step _)

/-- The stage's context. -/
def ctx (n : ℕ) : Ctx := ⟨c.L n, c.top, by rw [c.len]; omega⟩

theorem ctx_le {n m : ℕ} (h : n ≤ m) : (c.ctx n).Le (c.ctx m) := ⟨rfl, c.mono h⟩

theorem ctx_wf (n : ℕ) : (c.ctx n).Wf := c.wf n

/-- One chain's stages lie within another's. -/
def Within (c c' : Chain) : Prop := ∀ n, ∃ m, (c.L n).Le (c'.L m)

theorem Within.refl : c.Within c := fun n => ⟨n, Stack.Le.refl _⟩

end Chain

/-- The stack lies within a stage of the chain. -/
def Stack.In (L : Stack) (c : Chain) : Prop := ∃ n, L.Le (c.L n)

theorem Stack.In.trans {L : Stack} {c c' : Chain} (h : L.In c) (hc : c.Within c') : L.In c' := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := hc n
  exact ⟨m, hn.trans hm⟩

theorem Stack.In.of_le {L L' : Stack} {c : Chain} (h : L'.In c) (hle : L.Le L') : L.In c := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hle.trans hn⟩

theorem Chain.ctx_in (c : Chain) (n : ℕ) : (c.ctx n).layers.In c := ⟨n, Stack.Le.refl _⟩

/-! ## What holds -/


/-- ⭐**The formula follows from the set**, at some stage of the chain. -/
def Holds (c : Chain) (S : Set (Hyp σ)) (x : Hyp σ) : Prop :=
  ∃ (n : ℕ) (hx : x.1.layers.Le (c.L n)) (H : List (Hyp σ)), (∀ y ∈ H, y ∈ S) ∧
    HypsIn H (c.L n) ∧
    Proves ⟨c.L n, x.1.focus, Nat.lt_of_lt_of_le x.1.wf hx.length⟩ H (x.grow hx)

/-- Weakening a proof at the same layer. -/
theorem Proves.up {L L' : Stack} (hle : L.Le L') {x : Hyp σ} (hx : x.1.layers.Le L)
    {H : List (Hyp σ)} (hin : HypsIn H L)
    (p : Proves ⟨L, x.1.focus, Nat.lt_of_lt_of_le x.1.wf hx.length⟩ H (x.grow hx)) :
    Proves ⟨L', x.1.focus, Nat.lt_of_lt_of_le x.1.wf (hx.trans hle).length⟩ H
      (x.grow (hx.trans hle)) :=
  p.map fun p => Proof.cast (WFF.mono_mono x.2 (x.le_grow hx) (Ctx.leAt _ _ rfl hle))
    (Proof.weakTo (Ctx.leAt _ _ rfl hle) hin p)

namespace Holds

variable {c : Chain} {S : Set (Hyp σ)}

theorem isIn {x : Hyp σ} (h : Holds c S x) : x.1.layers.In c := by
  obtain ⟨n, hx, -⟩ := h
  exact ⟨n, hx⟩

theorem of_mem {x : Hyp σ} (hx : x ∈ S) (hin : x.1.layers.In c) : Holds c S x := by
  obtain ⟨n, hn⟩ := hin
  exact ⟨n, hn, [x], fun y hy => by rwa [List.mem_singleton.mp hy],
    fun y hy => by rwa [List.mem_singleton.mp hy], Supplied.of_mem List.mem_cons_self hn⟩

/-- In a larger language, from a larger set. -/
theorem trans {c' : Chain} {S' : Set (Hyp σ)} {x : Hyp σ} (h : Holds c S x) (hc : c.Within c')
    (hS : ∀ y ∈ S, y ∈ S') : Holds c' S' x := by
  obtain ⟨n, hx, H, hH, hin, p⟩ := h
  obtain ⟨m, hm⟩ := hc n
  exact ⟨m, hx.trans hm, H, fun y hy => hS y (hH y hy), hin.mono hm, Proves.up hm hx hin p⟩

/-- Finitely many facts hold at one stage, from one finite list. -/
theorem gather : ∀ (H : List (Hyp σ)), (∀ x ∈ H, Holds c S x) → ∀ n₀ : ℕ,
    ∃ (n : ℕ) (_ : n₀ ≤ n) (G : List (Hyp σ)), (∀ y ∈ G, y ∈ S) ∧ HypsIn G (c.L n) ∧
      Supplied H (c.L n) G
  | [], _, n₀ => ⟨n₀, Nat.le_refl _, [], fun _ h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h)⟩
  | x :: H, hH, n₀ => by
      obtain ⟨n₁, hn₁, G, hG, hGin, hs⟩ :=
        gather H (fun y hy => hH y (List.mem_cons_of_mem _ hy)) n₀
      obtain ⟨n₂, hx, K, hK, hKin, p⟩ := hH x List.mem_cons_self
      have h₁ := c.mono (Nat.le_max_left n₁ n₂)
      have h₂ := c.mono (Nat.le_max_right n₁ n₂)
      refine ⟨max n₁ n₂, hn₁.trans (Nat.le_max_left _ _), K ++ G, fun y hy => ?_, fun y hy => ?_,
        fun y hy => ?_⟩
      · exact (List.mem_append.mp hy).elim (hK y) (hG y)
      · exact (List.mem_append.mp hy).elim (fun h => (hKin y h).trans h₂)
          (fun h => (hGin y h).trans h₁)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hx.trans h₂, (Proves.up h₂ hx hKin p).map fun p =>
            Proof.addHyps p fun _ h => List.mem_append_left _ h⟩
        · exact (hs.mono h₁ hGin).sub (fun _ h => List.mem_append_right _ h) y hy

/-- ⭐**What holds is closed under proof.** -/
theorem cut {Γ : Ctx} (hΓ : Γ.layers.In c) {H : List (Hyp σ)} (hin : HypsIn H Γ.layers)
    (hH : ∀ x ∈ H, Holds c S x) {φ : WFF σ Γ 0} (p : Proof σ Γ H φ) : Holds c S ⟨Γ, φ⟩ := by
  obtain ⟨n₀, hn₀⟩ := hΓ
  obtain ⟨n, hn, G, hG, hGin, hs⟩ := gather H hH n₀
  have hle : Γ.layers.Le (c.L n) := hn₀.trans (c.mono hn)
  have q := Proof.weakTo (Hyp.le_grow ⟨Γ, φ⟩ hle) hin p
  exact ⟨n, hle, G, hG, hGin, q.cutAll hGin hs⟩

/-- A theorem holds. -/
theorem thm {Γ : Ctx} (hΓ : Γ.layers.In c) {φ : WFF σ Γ 0} (p : Proof σ Γ [] φ) :
    Holds c S ⟨Γ, φ⟩ :=
  cut hΓ (fun _ h => by cases h) (fun _ h => by cases h) p

/-- What follows from one fact at the same context. -/
theorem map {Γ : Ctx} {φ ψ : WFF σ Γ 0} (h : Holds c S ⟨Γ, φ⟩) (p : Proof σ Γ [⟨Γ, φ⟩] ψ) :
    Holds c S ⟨Γ, ψ⟩ :=
  cut h.isIn (fun _ hx => by rw [List.mem_singleton.mp hx]; exact Stack.Le.refl _)
    (fun _ hx => by rwa [List.mem_singleton.mp hx]) p

/-- What follows from two facts at the same context. -/
theorem map₂ {Γ : Ctx} {φ ψ χ : WFF σ Γ 0} (h₁ : Holds c S ⟨Γ, φ⟩) (h₂ : Holds c S ⟨Γ, ψ⟩)
    (p : Proof σ Γ [⟨Γ, φ⟩, ⟨Γ, ψ⟩] χ) : Holds c S ⟨Γ, χ⟩ := by
  refine cut h₁.isIn (fun x hx => ?_) (fun x hx => ?_) p <;>
    rcases List.mem_cons.mp hx with rfl | hx
  · exact Stack.Le.refl _
  · rw [List.mem_singleton.mp hx]; exact Stack.Le.refl _
  · exact h₁
  · rwa [List.mem_singleton.mp hx]

/-- A fact, weakened. -/
theorem mono {Γ Γ' : Ctx} (hle : Γ.Le Γ') (hΓ : Γ'.layers.In c) {φ : WFF σ Γ 0}
    (h : Holds c S ⟨Γ, φ⟩) : Holds c S ⟨Γ', φ.mono hle⟩ :=
  cut hΓ (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hle.layers)
    (fun _ hx => by rwa [List.mem_singleton.mp hx]) (.ax List.mem_cons_self hle)

/-- A weakened fact, back. -/
theorem of_mono {Γ Γ' : Ctx} (hle : Γ.Le Γ') {φ : WFF σ Γ 0} (h : Holds c S ⟨Γ', φ.mono hle⟩) :
    Holds c S ⟨Γ, φ⟩ := by
  obtain ⟨n, hx, H, hH, hin, p⟩ := h
  refine ⟨n, hle.layers.trans hx, H, hH, hin, p.map fun p => ?_⟩
  refine Proof.cast ?_ (Proof.refocus
    (hk := Nat.lt_of_lt_of_le Γ.wf (hle.layers.trans hx).length) hle.focus.symm p)
  unfold Hyp.grow
  rw [WFF.mono_mono, WFF.mono_mono]

theorem mono_iff {Γ Γ' : Ctx} (hle : Γ.Le Γ') (hΓ : Γ'.layers.In c) {φ : WFF σ Γ 0} :
    Holds c S ⟨Γ', φ.mono hle⟩ ↔ Holds c S ⟨Γ, φ⟩ := ⟨of_mono hle, mono hle hΓ⟩

/-- From `⊥` at any layer, everything at every layer. -/
theorem exfalso {Γ Γ' : Ctx} (h : Holds c S ⟨Γ, .bot⟩) (hΓ : Γ'.layers.In c) (φ : WFF σ Γ' 0) :
    Holds c S ⟨Γ', φ⟩ := by
  obtain ⟨n, hx, H, hH, hin, ⟨p⟩⟩ := h
  obtain ⟨m, hm⟩ := hΓ
  have h₁ := c.mono (Nat.le_max_left n m)
  have h₂ := hm.trans (c.mono (Nat.le_max_right n m))
  obtain ⟨q⟩ := Proves.up (x := ⟨Γ, .bot⟩) h₁ hx hin ⟨p⟩
  exact ⟨_, h₂, H, hH, hin.mono h₁, ⟨.bot_elim
    (Γ := ⟨_, Γ'.focus, Nat.lt_of_lt_of_le Γ'.wf h₂.length⟩)
    (Γ' := ⟨_, Γ.focus, Nat.lt_of_lt_of_le Γ.wf (hx.trans h₁).length⟩) rfl _ q⟩⟩

/-- ⭐**Reductio**: if `⊥` follows with `φ` added, `¬φ` holds. -/
theorem neg_of_bot {Γ Γ' : Ctx} {φ : WFF σ Γ 0} (hΓ : Γ.layers.In c)
    (h : Holds c (insert ⟨Γ, φ⟩ S) ⟨Γ', .bot⟩) : Holds c S ⟨Γ, φ.neg⟩ := by
  obtain ⟨n₁, hx, H, hH, hin, ⟨p⟩⟩ := h
  obtain ⟨n₂, h₂⟩ := hΓ
  have l₁ := c.mono (Nat.le_max_left n₁ n₂)
  have l₂ := h₂.trans (c.mono (Nat.le_max_right n₁ n₂))
  obtain ⟨q⟩ := Proves.up (x := ⟨Γ', .bot⟩) l₁ hx hin ⟨p⟩
  classical
  let x : Hyp σ := ⟨Γ, φ⟩
  let G := H.filter fun y => y ≠ x
  have hG : ∀ y ∈ G, y ∈ S := fun y hy => by
    obtain ⟨hy, hne⟩ := List.mem_filter.mp hy
    exact (hH y hy).resolve_left (of_decide_eq_true hne)
  have hGin : HypsIn G (c.L (max n₁ n₂)) := fun y hy =>
    (hin y (List.mem_filter.mp hy).1).trans l₁
  let x' : Hyp σ := ⟨⟨c.L (max n₁ n₂), Γ.focus, Nat.lt_of_lt_of_le Γ.wf l₂.length⟩, x.grow l₂⟩
  obtain ⟨r⟩ := (Proof.bot_elim (Γ := x'.1)
    (Γ' := ⟨_, Γ'.focus, Nat.lt_of_lt_of_le Γ'.wf (hx.trans l₁).length⟩) rfl .bot q).cutAll
    (H' := x' :: G)
    (hGin.cons (Stack.Le.refl _)) fun y hy => by
      by_cases hyx : y = x
      · subst hyx
        exact ⟨l₂, ⟨Proof.hyp List.mem_cons_self⟩⟩
      · exact (Supplied.refl hGin).sub (fun _ h => List.mem_cons_of_mem _ h) y
          (List.mem_filter.mpr ⟨hy, decide_eq_true hyx⟩)
  exact ⟨_, l₂, G, hG, hGin, ⟨.imp_intro r⟩⟩

end Holds

/-! ## Worlds -/

/-- ⭐**A world**: a chain with a set of formulas that is consistent, decides every formula of the
    top layer, names the witness of every existential there, opens every witness present, and has
    the objects the strong laws ask for: for its own objects (`cover`), and for those of its
    children, which are built a finite layer `ℓ` and finitely many formulas `F` at a time
    (`sat`: unless `F` is inconsistent already, the object `n` may come from one of the world). -/
structure World (σ : Signature) extends Chain where
  S : Set (Hyp σ)
  flat : toChain.up = 0
  inl : ∀ x ∈ S, x.1.layers.In toChain
  con : ∀ Γ, ¬ Holds toChain S ⟨Γ, .bot⟩
  complete : ∀ {Γ : Ctx}, Γ.focus = top → Γ.layers.In toChain → ∀ φ : WFF σ Γ 0,
    Holds toChain S ⟨Γ, φ⟩ ∨ Holds toChain S ⟨Γ, φ.neg⟩
  henkin : ∀ (n : ℕ) (T : VarType) (φ : WFF σ ((toChain.ctx n).bind 0 T) 1),
    Holds toChain S ⟨toChain.ctx n, .ex T φ⟩ → ∃ (m : ℕ) (h : n ≤ m) (r : Root)
      (hr : (toChain.ctx m).ty (.root r) = some T), Holds toChain S ⟨toChain.ctx m,
        WFF.inst (toChain.ctx_wf m).2 (toChain.ctx_wf m).1
          (φ.mono ((toChain.ctx_le h).bind 0 T)) (Term.eta T _ hr)⟩
  cover : ∀ {d : ℕ} {T U : VarType} (c : Cover d T U), d ≤ top → ∀ (n : ℕ)
    (t : Term σ (toChain.ctx n) U), ∃ (m : ℕ) (h : n ≤ m) (o : VarSymb)
      (ho : (toChain.L m).ref o = some T) (hl : o.layer + d = top),
      Holds toChain S ⟨toChain.ctx m, c.says o ho hl (Term.mono (toChain.ctx_le h) t)⟩
  sat : ∀ {T U : VarType} (c : Cover 1 T U) (N : ℕ) {ℓ : Layer}, ℓ.Built (toChain.L N) →
    ∀ (F : List (Hyp σ)), HypsIn F (toChain.L N ++ [ℓ]) →
    ∀ n : Term σ (Ctx.ontop (toChain.L N) ℓ) U,
    (∃ (m : ℕ) (_ : N ≤ m) (H : List (Hyp σ)), (∀ y ∈ H, y ∈ S) ∧ HypsIn H (toChain.L m) ∧
      Proves (Ctx.ontop (toChain.L m) ℓ) (H ++ F) .bot) ∨
    ∃ (m : ℕ) (_ : N ≤ m) (o : VarSymb), (toChain.L m).ref o = some T ∧ o.layer = top ∧
      ∀ (m' : ℕ), m ≤ m' → ∀ H : List (Hyp σ), (∀ y ∈ H, y ∈ S) → HypsIn H (toChain.L m') →
        ∀ (ho : (Ctx.ontop (toChain.L m') ℓ).layers.ref o = some T)
          (hl : o.layer + 1 = (Ctx.ontop (toChain.L m') ℓ).focus)
          (hle : (Ctx.ontop (toChain.L N) ℓ).Le (Ctx.ontop (toChain.L m') ℓ)),
          ¬ Proves (Ctx.ontop (toChain.L m') ℓ) (H ++ F) (.neg (c.says o ho hl (Term.mono hle n)))
  opens : ∀ {Γ : Ctx} {y : VarSymb} (hy : ∃ X, Γ.wit y = some X) (φ : WFF σ (Γ.openW y) 0),
    Γ.focus = top → Holds toChain S ⟨Γ, .optx y hy φ⟩ →
      ∃ n, (toChain.L n).isOpened top y = true

namespace World

variable (w : World σ)

/-- The world's formulas. -/
abbrev Th {Γ : Ctx} (φ : WFF σ Γ 0) : Prop := Holds w.toChain w.S ⟨Γ, φ⟩

theorem height (n : ℕ) : (w.L n).length = w.top + 1 := by rw [w.len, w.flat]

theorem ctx_top (n : ℕ) : (w.ctx n).focus + 1 = (w.ctx n).layers.length := (w.height n).symm

variable {w} {Γ : Ctx}

theorem neg_iff (hf : Γ.focus = w.top) (hΓ : Γ.layers.In w.toChain) {φ : WFF σ Γ 0} :
    w.Th φ.neg ↔ ¬ w.Th φ :=
  ⟨fun h h' => w.con Γ (h.map₂ h' (.imp_elim (Proof.hyp List.mem_cons_self)
      (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))),
    fun h => (w.complete hf hΓ φ).resolve_left h⟩

theorem and_iff {φ ψ : WFF σ Γ 0} : w.Th (φ.and ψ) ↔ w.Th φ ∧ w.Th ψ :=
  ⟨fun h => ⟨h.map (.and_elim1 (Proof.hyp List.mem_cons_self)),
      h.map (.and_elim2 (Proof.hyp List.mem_cons_self))⟩,
    fun h => h.1.map₂ h.2 (.and_intro (Proof.hyp List.mem_cons_self)
      (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

theorem imp_iff (hf : Γ.focus = w.top) (hΓ : Γ.layers.In w.toChain) {φ ψ : WFF σ Γ 0} :
    w.Th (φ.imp ψ) ↔ (w.Th φ → w.Th ψ) := by
  refine ⟨fun h h' => h.map₂ h' (.imp_elim (Proof.hyp List.mem_cons_self)
    (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))), fun h => ?_⟩
  by_cases hφ : w.Th φ
  · exact (h hφ).map (.imp_intro (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact ((neg_iff hf hΓ).mpr hφ).map (.imp_intro (.bot_elim rfl _ (.imp_elim
      (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (Proof.hyp List.mem_cons_self))))

theorem or_iff (hf : Γ.focus = w.top) (hΓ : Γ.layers.In w.toChain) {φ ψ : WFF σ Γ 0} :
    w.Th (φ.or ψ) ↔ w.Th φ ∨ w.Th ψ := by
  refine ⟨fun h => ?_, fun h => h.elim
    (fun h => h.map (.or_intro1 _ (Proof.hyp List.mem_cons_self)))
    fun h => h.map (.or_intro2 _ (Proof.hyp List.mem_cons_self))⟩
  by_contra hn
  rw [not_or] at hn
  have h₁ := (neg_iff hf hΓ).mpr hn.1
  refine hn.2 (h.map₂ h₁ (.or_elim (Proof.hyp List.mem_cons_self) (.bot_elim rfl _ (.imp_elim
    (Proof.hyp ?_) (Proof.hyp List.mem_cons_self))) (Proof.hyp List.mem_cons_self)))
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

end World

end V13
