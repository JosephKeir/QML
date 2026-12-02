import QML.QML_v13_World
import QML.QML_v13_Countable

/-!
# QML v13 — every consistent set extends to a world

One layer of the stack is completed at a time.  The layers below are given as a growing sequence of
stacks (`Base.P`: the ancestors' languages), those above are kept as they are (`Base.U`: the rest of
a judgment's stack), and only the layer itself is extended.  A `Stage` is a finite layer and a set
of formulas.  `Stage.Good.next` handles one formula `x` at the layer: `x` is added if it is
consistent, with a fresh name for an existential (`∃`-elimination) and the witness opened for `◇⁰`
(`◇⁰`-elimination).  `exists_world` runs through all formulas, each infinitely often, and takes the
limit.  Its formulas that do not mention the layers above form a world, and the whole set stays
consistent, so that the next layer can be completed over that world.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Stacks with a top layer -/

theorem Stack.modifyAt_append (g : Layer → Layer) (ℓ : Layer) (U : Stack) : ∀ P : Stack,
    Stack.modifyAt g (P ++ ℓ :: U) P.length = P ++ g ℓ :: U
  | [] => rfl
  | a :: P => congrArg (a :: ·) (Stack.modifyAt_append g ℓ U P)

theorem Stack.Le.append_one {A B : Stack} {a b : Layer} (h : A.Le B) (hl : A.length = B.length)
    (hab : a.Le b) (U : Stack := []) : Stack.Le (A ++ a :: U) (B ++ b :: U) := by
  refine Stack.Le.of_getElem? (by simp [hl]) fun i ℓ hi => ?_
  by_cases hlt : i < A.length
  · rw [List.getElem?_append_left hlt] at hi
    obtain ⟨ℓ', h', hle⟩ := h.getElem? hi
    exact ⟨ℓ', by rw [List.getElem?_append_left (hl ▸ hlt)]; exact h', hle⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
    rw [List.getElem?_append_right (hl ▸ Nat.le_of_not_lt hlt), ← hl]
    cases hd : i - A.length with
    | zero =>
        rw [hd] at hi
        cases hi
        exact ⟨b, rfl, hab⟩
    | succ k =>
        rw [hd] at hi
        exact ⟨ℓ, hi, Layer.Le.refl ℓ⟩

theorem Stack.lt_of_layerAt_take {L : Stack} {k : ℕ} {m : ℤ}
    (h : (Stack.layerAt (L.take k) m).isSome) : 0 ≤ m ∧ m.toNat < k := by
  obtain ⟨h0, hl⟩ := Stack.layerAt_isSome h
  rw [List.length_take] at hl
  exact ⟨h0, by omega⟩

theorem Stack.layerAt_take' {L : Stack} {k : ℕ} {m : ℤ} (h0 : 0 ≤ m) (hm : m.toNat < k) :
    Stack.layerAt (L.take k) m = L.layerAt m := by
  unfold Stack.layerAt
  rw [if_pos h0, if_pos h0]
  exact List.getElem?_take_of_lt hm

theorem Stack.BndBelow.take {L : Stack} {d : ℕ} (h : L.BndBelow d) (k : ℕ) :
    Stack.BndBelow (L.take k) d :=
  fun ℓ hℓ p hp => h ℓ (List.mem_of_mem_take hℓ) p hp

theorem Stack.OpenOk.take [ModalSys.KEdges] {L : Stack} (h : L.OpenOk) (k : ℕ) :
    Stack.OpenOk (L.take k) := by
  intro y hy
  unfold Stack.isOpened at hy
  have hs : (Stack.layerAt (L.take k) y.layer).isSome := by
    cases hl : Stack.layerAt (L.take k) y.layer with
    | none => rw [hl] at hy; cases hy
    | some _ => rfl
  obtain ⟨h0, hk⟩ := Stack.lt_of_layerAt_take hs
  rw [Stack.layerAt_take' h0 hk] at hy
  obtain ⟨X, hX⟩ := h y hy
  refine ⟨X, ?_⟩
  have e : k = (k - 1) + 1 := by omega
  rw [e]
  exact Stack.wit_take hX (by omega)

/-- The ancestors' languages, growing stacks of one height, and the layers kept above. -/
structure Base where
  k : ℕ
  P : ℕ → Stack
  len : ∀ n, (P n).length = k
  U : Stack
  step : ∀ n, (P n).Le (P (n + 1))

theorem Base.mono (B : Base) {n m : ℕ} (h : n ≤ m) : (B.P n).Le (B.P m) := by
  induction h with
  | refl => exact Stack.Le.refl _
  | step _ ih => exact ih.trans (B.step _)

/-! ## Stages -/

/-- A stage: a top layer, over the base from `N` on, and a set of formulas. -/
structure Stage (B : Base) (σ : Signature) where
  N : ℕ
  ℓ : Layer
  T : Set (Hyp σ)
  wf : ∀ n, N ≤ n → (B.P n ++ ℓ :: B.U : Stack).BndBelow 0 ∧ (B.P n ++ ℓ :: B.U : Stack).OpenOk

namespace Stage

variable {B : Base} (s : Stage B σ)

/-- The stage's language. -/
def chain : Chain where
  top := B.k
  up := B.U.length
  L i := B.P (s.N + i) ++ s.ℓ :: B.U
  len n := by rw [List.length_append, B.len, List.length_cons]; omega
  step n := (B.mono (by omega)).append_one (by rw [B.len, B.len]) (Layer.Le.refl _) _
  wf n := s.wf _ (by omega)

/-- The stage `s'` extends `s`. -/
structure Ext (s s' : Stage B σ) : Prop where
  N : s.N ≤ s'.N
  ℓ : s.ℓ.Le s'.ℓ
  T : ∀ x ∈ s.T, x ∈ s'.T

theorem Ext.refl : s.Ext s := ⟨Nat.le_refl _, Layer.Le.refl _, fun _ h => h⟩

theorem Ext.trans {s s' s'' : Stage B σ} (h : s.Ext s') (h' : s'.Ext s'') : s.Ext s'' :=
  ⟨h.N.trans h'.N, h.ℓ.trans h'.ℓ, fun x hx => h'.T x (h.T x hx)⟩

theorem Ext.within {s s' : Stage B σ} (h : s.Ext s') : s.chain.Within s'.chain := fun n =>
  ⟨n, (B.mono (Nat.add_le_add_right h.N n)).append_one (by rw [B.len, B.len]) h.ℓ _⟩

/-- The same stage, over a later part of the base. -/
def later (M : ℕ) (h : s.N ≤ M) : Stage B σ where
  N := M
  ℓ := s.ℓ
  T := s.T
  wf n hn := s.wf n (h.trans hn)

theorem later_within (M : ℕ) (h : s.N ≤ M) : (s.later M h).chain.Within s.chain := fun n =>
  ⟨M + n, (B.mono (show M + n ≤ s.N + (M + n) by omega)).append_one (by rw [B.len, B.len])
    (Layer.Le.refl _) _⟩

/-- A stage is good: consistent, its formulas in its language. -/
structure Good [ModalSys.KEdges] (s : Stage B σ) : Prop where
  con : ∀ Γ, ¬ Holds s.chain s.T ⟨Γ, .bot⟩
  inl : ∀ x ∈ s.T, x.1.layers.In s.chain

variable [ModalSys.KEdges] {s}

theorem Good.later (hs : s.Good) (M : ℕ) (h : s.N ≤ M) : (s.later M h).Good where
  con Γ hb := hs.con Γ (hb.trans (s.later_within M h) fun _ hy => hy)
  inl x hx := (hs.inl x hx).trans
    (Ext.within ⟨h, Layer.Le.refl _, fun _ hy => hy⟩)

end Stage

theorem Chain.exists_stage (c : Chain) : ∀ (H : List (Hyp σ)), (∀ x ∈ H, x.1.layers.In c) →
    ∀ n₀ : ℕ, ∃ n, n₀ ≤ n ∧ HypsIn H (c.L n)
  | [], _, n₀ => ⟨n₀, Nat.le_refl _, fun _ h => (by cases h)⟩
  | x :: H, hH, n₀ => by
      obtain ⟨n₁, h₁, hin⟩ := exists_stage c H (fun y hy => hH y (List.mem_cons_of_mem _ hy)) n₀
      obtain ⟨n₂, h₂⟩ := hH x List.mem_cons_self
      exact ⟨max n₁ n₂, h₁.trans (Nat.le_max_left _ _),
        (hin.mono (c.mono (Nat.le_max_left _ _))).cons (h₂.trans (c.mono (Nat.le_max_right _ _)))⟩

/-! ## One step -/

section Steps

variable [ModalSys.KEdges]

theorem Term.eta_congr {Γ : Ctx} {T : VarType} {v v' : VarSymb} (e : v = v')
    (h : Γ.ty v = some T) (h' : Γ.ty v' = some T) :
    (Term.eta T v h : Term σ Γ T) = Term.eta T v' h' := by
  subst e
  rfl

/-- A binder opened at the fresh name, weakened first or afterwards. -/
theorem WFF.instFresh_mono_eq {X Y : Ctx} {T : VarType} (h : X.Le Y)
    (h' : (X.addEntry (.decl T)).Le (Y.addEntry (.decl T))) (hn : X.nextName = Y.nextName)
    (hwY : Y.Wf) (φ : WFF σ (X.bind 0 T) 1) :
    WFF.instFresh hwY (φ.mono (h.bind 0 T)) =
      WFF.inst (hwY.addEntry (.decl T)).2 (hwY.addEntry (.decl T)).1
        (WFF.mono (h'.bind 0 T) (WFF.mono ((X.le_addEntry _).bind 0 T) φ))
        (Term.mono h' (Term.eta T _ (X.ty_addEntry T))) := by
  unfold WFF.instFresh
  rw [WFF.mono_mono, WFF.mono_mono, Term.mono_eta]
  exact congrArg _ (Term.eta_congr (by rw [h.focus, hn]) _ _)

/-- A proof at an equal context. -/
theorem Proves.eqCtx {Γ Γ' : Ctx} (hf : Γ.focus = Γ'.focus) (hL : Γ.layers = Γ'.layers)
    (h : Γ.Le Γ') {H : List (Hyp σ)} {φ : WFF σ Γ 0} (p : Proves Γ H φ) :
    Proves Γ' H (φ.mono h) := by
  obtain ⟨L, j, hj⟩ := Γ
  obtain ⟨L', j', hj'⟩ := Γ'
  dsimp only at hf hL
  subst hf hL
  rwa [WFF.mono_self]

variable {B : Base} {s : Stage B σ}

/-- The stage with the top layer changed by `g`, and one more formula. -/
def Stage.grow (s : Stage B σ) (g : Layer → Layer) (z : Hyp σ)
    (hwf : ∀ n, s.N ≤ n → (B.P n ++ g s.ℓ :: B.U : Stack).BndBelow 0 ∧
      (B.P n ++ g s.ℓ :: B.U : Stack).OpenOk) : Stage B σ :=
  ⟨s.N, g s.ℓ, insert z s.T, hwf⟩

/-- ⭐**One more formula, when the top layer grows**: consistent, if at every stage `⊥` cannot
    follow in the grown context from the old formulas and the new one. -/
theorem Stage.Good.grow (hs : s.Good) (g : Layer → Layer) (hg : ∀ ℓ : Layer, ℓ.Le (g ℓ))
    {X : Ctx} (z : WFF σ X 0) (hX : X.layers.Le (B.P s.N ++ g s.ℓ :: B.U))
    (hwf : ∀ n, s.N ≤ n → (B.P n ++ g s.ℓ :: B.U : Stack).BndBelow 0 ∧
      (B.P n ++ g s.ℓ :: B.U : Stack).OpenOk)
    (Y : ℕ → Ctx) (hYf : ∀ M, X.focus = (Y M).focus)
    (hYL : ∀ M, (Y M).layers = B.P (s.N + M) ++ g s.ℓ :: B.U)
    (elim : ∀ (M : ℕ) (H : List (Hyp σ)), (∀ y ∈ H, y ∈ s.T) → HypsIn H (s.chain.L M) →
      (hM : X.Le (Y M)) → Proof σ (Y M) H (.neg (z.mono hM)) →
      Proves (s.chain.ctx M) (H) .bot ∨ ∃ Γ, Holds s.chain s.T ⟨Γ, .bot⟩) :
    (s.grow g ⟨X, z⟩ hwf).Good where
  con Γ hb := by
    have hX' : X.layers.In (s.grow g ⟨X, z⟩ hwf).chain := ⟨0, hX⟩
    obtain ⟨n, hx, H, hH, hin, p⟩ := hb.neg_of_bot (φ := z) (S := s.T) hX'
    obtain ⟨M, hM, hin'⟩ := s.chain.exists_stage H (fun y hy => hs.inl y (hH y hy)) n
    have hle := (s.grow g ⟨X, z⟩ hwf).chain.mono hM
    have hXM : X.Le (Y M) := ⟨hYf M, by rw [hYL]; exact hx.trans hle⟩
    have hlt : X.focus < (B.P (s.N + M) ++ g s.ℓ :: B.U).length := by
      rw [← hYL, hYf M]; exact (Y M).wf
    obtain ⟨q⟩ := Proves.eqCtx (Γ := ⟨B.P (s.N + M) ++ g s.ℓ :: B.U, X.focus, hlt⟩) (Γ' := Y M)
      (hYf M) (hYL M).symm ⟨hYf M, by rw [hYL]; exact Stack.Le.refl _⟩
      (Proves.up (x := ⟨X, z.neg⟩) hle hx hin p)
    rcases elim M H hH hin' hXM (Proof.cast (WFF.mono_mono z.neg _ _) q) with hp | ⟨Γ', hb'⟩
    · exact hs.con (s.chain.ctx M) ⟨M, Stack.Le.refl _, H, hH, hin',
        hp.map fun p => Proof.cast (WFF.mono_self _ _).symm p⟩
    · exact hs.con Γ' hb'
  inl x hx := by
    rcases hx with rfl | hx
    · exact ⟨0, hX⟩
    · exact (hs.inl x hx).trans fun n => ⟨n, (Stack.Le.refl _).append_one rfl (hg _) _⟩

/-- The fresh name of the top layer is the same at every stage of its chain. -/
theorem Stage.nextName (s : Stage B σ) (n : ℕ) :
    (s.chain.ctx n).nextName = s.ℓ.entries.length := by
  have h : (B.P (s.N + n) ++ s.ℓ :: B.U)[B.k]? = some s.ℓ := by
    rw [List.getElem?_append_right (Nat.le_of_eq (B.len _)), B.len, Nat.sub_self]
    rfl
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.mp h
  exact congrArg (fun ℓ : Layer => ℓ.entries.length) e

/-- ⭐**The existential's step**: a fresh name at the top layer. -/
theorem Stage.Good.ex (hs : s.Good) {Γ : Ctx} {T : VarType} {φ : WFF σ (Γ.bind 0 T) 1}
    (hx : ⟨Γ, .ex T φ⟩ ∈ s.T) (hf : Γ.focus = B.k) (hΓ : Γ.layers.Le (s.chain.L 0)) :
    ∃ s' : Stage B σ, s.Ext s' ∧ s'.Good ∧ ∃ (h : Γ.Le (s'.chain.ctx 0))
      (t : Term σ (s'.chain.ctx 0) T), ⟨s'.chain.ctx 0, WFF.inst (s'.chain.ctx_wf 0).2
        (s'.chain.ctx_wf 0).1 (φ.mono (h.bind 0 T)) t⟩ ∈ s'.T := by
  let g : Layer → Layer := fun ℓ => { ℓ with entries := ℓ.entries ++ [.decl T] }
  have hg : ∀ ℓ : Layer, ℓ.Le (g ℓ) := fun ℓ =>
    ⟨List.prefix_append _ _, fun _ _ h => h, fun _ h => h⟩
  have hL : ∀ n, ((s.chain.ctx n).addEntry (.decl T)).layers = B.P (s.N + n) ++ g s.ℓ :: B.U := by
    intro n
    change Stack.modifyAt g (B.P (s.N + n) ++ s.ℓ :: B.U) B.k = _
    conv => lhs; rw [← B.len (s.N + n)]
    exact Stack.modifyAt_append g _ _ _
  have hwf : ∀ n, s.N ≤ n → (B.P n ++ g s.ℓ :: B.U : Stack).BndBelow 0 ∧
      (B.P n ++ g s.ℓ :: B.U : Stack).OpenOk := fun n hn => by
    have h := (s.chain.ctx_wf (n - s.N)).addEntry (.decl T)
    unfold Ctx.Wf at h
    rw [hL, show s.N + (n - s.N) = n by omega] at h
    exact h
  have hΓ' : Γ.Le (s.chain.ctx 0) := ⟨hf, hΓ⟩
  let X := (s.chain.ctx 0).addEntry (.decl T)
  let z : WFF σ X 0 := WFF.instFresh (s.chain.ctx_wf 0) (φ.mono (hΓ'.bind 0 T))
  have hX : X.layers.Le (B.P s.N ++ g s.ℓ :: B.U) := by
    change Stack.Le ((s.chain.ctx 0).addEntry (.decl T)).layers _
    rw [hL]; exact Stack.Le.refl _
  have hgood := hs.grow g hg z hX hwf (fun M => (s.chain.ctx M).addEntry (.decl T)) (fun _ => rfl)
    hL fun M H hH hin hXM p => Or.inr (by
    refine ⟨s.chain.ctx M, M, Stack.Le.refl _, ⟨Γ, .ex T φ⟩ :: H, fun y hy => ?_,
      hin.cons (hΓ.trans (s.chain.mono (Nat.zero_le M))), ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hH y hy
    have hle := s.chain.ctx_le (Nat.zero_le M)
    have hΓM : Γ.Le (s.chain.ctx M) := hΓ'.trans hle
    have e := WFF.instFresh_mono_eq hle hXM (by rw [s.nextName, s.nextName]) (s.chain.ctx_wf M)
      (φ.mono (hΓ'.bind 0 T))
    rw [WFF.mono_mono] at e
    have r := (Proof.inst_mono hXM ((s.chain.ctx_wf 0).addEntry _) ((s.chain.ctx_wf M).addEntry _)
      (WFF.mono (((s.chain.ctx 0).le_addEntry _).bind 0 T) (φ.mono (hΓ'.bind 0 T)))
      (Term.eta T _ ((s.chain.ctx 0).ty_addEntry T))).1
    have e₂ : WFF.mono (hΓM.bind 0 T) φ =
        WFF.mono ((hΓ'.bind 0 T).trans (hle.bind 0 T)) φ := rfl
    exact ⟨Proof.cast (WFF.mono_self _ _).symm (.ex_elim (s.chain.ctx_wf M)
      (φ := φ.mono (hΓM.bind 0 T)) (.ax List.mem_cons_self hΓM) (.imp_elim
        (Proof.addHyps p fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        (.imp_elim (Proof.addHyps r fun _ h => by cases h)
          (Proof.cast e (Proof.hyp List.mem_cons_self)))))⟩)
  refine ⟨s.grow g ⟨X, z⟩ hwf, ⟨Nat.le_refl _, hg _, fun _ h => Or.inr h⟩, hgood, ?_⟩
  have e : X = (s.grow g ⟨X, z⟩ hwf).chain.ctx 0 := by
    have := hL 0
    change (s.chain.ctx 0).addEntry (.decl T) = ⟨B.P (s.N + 0) ++ g s.ℓ :: B.U, B.k, _⟩
    generalize hY : (s.chain.ctx 0).addEntry (.decl T) = Y at this
    have hYf : Y.focus = B.k := by rw [← hY]; rfl
    obtain ⟨L, j, hj⟩ := Y
    dsimp only at this hYf
    subst this hYf
    rfl
  have key : ∀ (Y : Ctx) (hY : X = Y) (hwY : Y.Wf), ∃ (h : Γ.Le Y) (t : Term σ Y T),
      ⟨Y, WFF.inst hwY.2 hwY.1 (φ.mono (h.bind 0 T)) t⟩ ∈ (s.grow g ⟨X, z⟩ hwf).T := by
    rintro _ rfl hwY
    refine ⟨hΓ'.trans ((s.chain.ctx 0).le_addEntry _), Term.eta T _ ((s.chain.ctx 0).ty_addEntry T),
      Or.inl ?_⟩
    refine congrArg (fun χ : WFF σ X 0 => (⟨X, χ⟩ : Hyp σ)) ?_
    change _ = WFF.instFresh _ _
    unfold WFF.instFresh
    rw [WFF.mono_mono]
  exact key _ e (Chain.ctx_wf _ 0)

/-- ⭐**The present witness's step**: the witness opened at the top layer. -/
theorem Stage.Good.optx (hs : s.Good) {Γ : Ctx} {y : VarSymb} {hy : ∃ X, Γ.wit y = some X}
    {φ : WFF σ (Γ.openW y) 0} (hx : ⟨Γ, .optx y hy φ⟩ ∈ s.T) (hf : Γ.focus = B.k)
    (hΓ : Γ.layers.Le (s.chain.L 0)) :
    ∃ s' : Stage B σ, s.Ext s' ∧ s'.Good ∧ (s'.chain.L 0).isOpened B.k y = true := by
  let g : Layer → Layer := fun ℓ => { ℓ with opened := ℓ.opened ++ [y] }
  have hg : ∀ ℓ : Layer, ℓ.Le (g ℓ) := fun ℓ =>
    ⟨List.prefix_refl _, fun _ _ h => h, fun _ h => List.mem_append_left _ h⟩
  have hL : ∀ n, ((s.chain.ctx n).openW y).layers = B.P (s.N + n) ++ g s.ℓ :: B.U := fun n => by
    change Stack.modifyAt g (B.P (s.N + n) ++ s.ℓ :: B.U) B.k = _
    conv => lhs; rw [← B.len (s.N + n)]
    exact Stack.modifyAt_append g _ _ _
  have hΓ' : Γ.Le (s.chain.ctx 0) := ⟨hf, hΓ⟩
  have hyn : ∀ n, ∃ X, (s.chain.ctx n).wit y = some X := fun n =>
    hy.imp fun _ h => (hΓ'.trans (s.chain.ctx_le (Nat.zero_le n))).witF h
  have hwf : ∀ n, s.N ≤ n → (B.P n ++ g s.ℓ :: B.U : Stack).BndBelow 0 ∧
      (B.P n ++ g s.ℓ :: B.U : Stack).OpenOk := fun n hn => by
    have h := (s.chain.ctx_wf (n - s.N)).openW (hyn _)
    unfold Ctx.Wf at h
    rw [hL, show s.N + (n - s.N) = n by omega] at h
    exact h
  let X := (s.chain.ctx 0).openW y
  let z : WFF σ X 0 := φ.mono (hΓ'.openW y)
  have hX : X.layers.Le (B.P s.N ++ g s.ℓ :: B.U) := by
    change Stack.Le ((s.chain.ctx 0).openW y).layers _
    rw [hL]; exact Stack.Le.refl _
  have hgood := hs.grow g hg z hX hwf (fun M => (s.chain.ctx M).openW y) (fun _ => rfl)
    hL fun M H hH hin hXM p => Or.inr (by
    refine ⟨s.chain.ctx M, M, Stack.Le.refl _, ⟨Γ, .optx y hy φ⟩ :: H, fun y hy => ?_,
      hin.cons (hΓ.trans (s.chain.mono (Nat.zero_le M))), ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hH y hy
    have hΓM : Γ.Le (s.chain.ctx M) := hΓ'.trans (s.chain.ctx_le (Nat.zero_le M))
    have q : Proof σ ((s.chain.ctx M).openW y) H (.neg (φ.mono (hΓM.openW y))) :=
      Proof.cast (congrArg WFF.neg (WFF.mono_mono φ _ _)) p
    exact ⟨Proof.cast (WFF.mono_self _ _).symm (.optx_elim (y := y) (φ := φ.mono (hΓM.openW y))
      (.ax List.mem_cons_self hΓM) (.imp_elim
        (Proof.addHyps q fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        (Proof.hyp List.mem_cons_self)))⟩)
  refine ⟨s.grow g ⟨X, z⟩ hwf, ⟨Nat.le_refl _, hg _, fun _ h => Or.inr h⟩, hgood, ?_⟩
  have h := (s.chain.ctx 0).isOpened_openW_self y
  rw [hL] at h
  exact h

/-- ⭐**One step for a formula** `x`: added if it is a consistent formula of the top layer, with its
    witness named or opened. -/
theorem Stage.Good.next (hs : s.Good) (x : Hyp σ) : ∃ s' : Stage B σ, s.Ext s' ∧ s'.Good ∧
    s.N < s'.N ∧
    (x.1.focus = B.k → x.1.layers.In s.chain →
      (x ∈ s'.T ∨ ∃ Γ, Holds s.chain (insert x s.T) ⟨Γ, .bot⟩) ∧
      (x ∈ s'.T →
        (∀ (Γ : Ctx) (T : VarType) (φ : WFF σ (Γ.bind 0 T) 1), x = ⟨Γ, .ex T φ⟩ →
          ∃ (h : Γ.Le (s'.chain.ctx 0)) (t : Term σ (s'.chain.ctx 0) T),
            ⟨s'.chain.ctx 0, WFF.inst (s'.chain.ctx_wf 0).2 (s'.chain.ctx_wf 0).1
              (φ.mono (h.bind 0 T)) t⟩ ∈ s'.T) ∧
        (∀ (Γ : Ctx) (y : VarSymb) (hy : ∃ X, Γ.wit y = some X) (φ : WFF σ (Γ.openW y) 0),
          x = ⟨Γ, .optx y hy φ⟩ → (s'.chain.L 0).isOpened B.k y = true))) := by
  by_cases hc : x.1.focus = B.k ∧ x.1.layers.In s.chain ∧
      ∀ Γ, ¬ Holds s.chain (insert x s.T) ⟨Γ, .bot⟩
  · obtain ⟨hf, ⟨i, hi⟩, hcon⟩ := hc
    -- `x` added, over a part of the base where it lives
    let s₀ : Stage B σ := ⟨s.N, s.ℓ, insert x s.T, s.wf⟩
    have h₀ : s₀.Good := ⟨hcon, fun y hy => by
      rcases hy with rfl | hy
      · exact ⟨i, hi⟩
      · exact hs.inl y hy⟩
    let s₁ := s₀.later (s.N + i + 1) (by change s.N ≤ _; omega)
    have h₁ : s₁.Good := h₀.later _ _
    have hx₁ : x ∈ s₁.T := Or.inl rfl
    have hi₁ : x.1.layers.Le (s₁.chain.L 0) := hi.trans
      ((B.mono (show s.N + i ≤ s.N + i + 1 + 0 by omega)).append_one (by rw [B.len, B.len])
        (Layer.Le.refl _) _)
    have he₁ : s.Ext s₁ :=
      ⟨by change s.N ≤ s.N + i + 1; omega, Layer.Le.refl _, fun _ h => Or.inr h⟩
    have hN₁ : s.N < s₁.N := by change s.N < s.N + i + 1; omega
    obtain ⟨Γ, χ⟩ := x
    cases χ with
    | ex T φ =>
        obtain ⟨s', he, hg, h, t, ht⟩ := h₁.ex hx₁ hf hi₁
        refine ⟨s', he₁.trans he, hg, Nat.lt_of_lt_of_le hN₁ he.N, fun _ _ =>
          ⟨Or.inl (he.T _ hx₁), fun _ => ⟨fun Γ' T' φ' e => ?_, fun _ _ _ _ e => (by cases e)⟩⟩⟩
        cases e
        exact ⟨h, t, ht⟩
    | optx y hy φ =>
        obtain ⟨s', he, hg, ho⟩ := h₁.optx hx₁ hf hi₁
        refine ⟨s', he₁.trans he, hg, Nat.lt_of_lt_of_le hN₁ he.N, fun _ _ =>
          ⟨Or.inl (he.T _ hx₁), fun _ => ⟨fun _ _ _ e => (by cases e), fun Γ' y' hy' φ' e => ?_⟩⟩⟩
        cases e
        exact ho
    | _ =>
        exact ⟨s₁, he₁, h₁, hN₁, fun _ _ => ⟨Or.inl hx₁, fun _ => ⟨fun _ _ _ e => (by cases e),
          fun _ _ _ _ e => (by cases e)⟩⟩⟩
  · refine ⟨s.later (s.N + 1) (Nat.le_succ _), ⟨Nat.le_succ _, Layer.Le.refl _, fun _ h => h⟩,
      hs.later _ _, Nat.lt_succ_self _, fun hf hin => ?_⟩
    have hbad : ∃ Γ, Holds s.chain (insert x s.T) ⟨Γ, .bot⟩ := by
      by_contra hno
      exact hc ⟨hf, hin, fun Γ h => hno ⟨Γ, h⟩⟩
    refine ⟨Or.inr hbad, fun hx => False.elim ?_⟩
    obtain ⟨Γ, hb⟩ := hbad
    rw [Set.insert_eq_of_mem (show x ∈ s.T from hx)] at hb
    exact hs.con Γ hb

end Steps

/-! ## The limit -/

/-- Every element of a countable type, infinitely often. -/
theorem exists_enum (α : Type) [Countable α] [Nonempty α] :
    ∃ e : ℕ → α, ∀ (a : α) (N : ℕ), ∃ n, N ≤ n ∧ e n = a := by
  obtain ⟨f, hf⟩ := exists_surjective_nat α
  refine ⟨fun n => f n.unpair.1, fun a N => ?_⟩
  obtain ⟨i, hi⟩ := hf a
  exact ⟨Nat.pair i N, Nat.right_le_pair i N, by
    change f (Nat.unpair (Nat.pair i N)).1 = a
    rw [Nat.unpair_pair]; exact hi⟩

/-- ⭐**Every good stage extends to a world** over the same base: the formulas that do not mention
    the layers above, in a consistent set over the whole stack. -/
theorem exists_world [ModalSys.KEdges] [Countable σ.FuncSyms] [Countable σ.RelSyms] {B : Base}
    (s : Stage B σ) (hs : s.Good) : ∃ (w : World σ) (c : Chain) (S : Set (Hyp σ)), w.top = B.k ∧
      (∀ n, ∃ m ℓ, w.L n = B.P m ++ [ℓ]) ∧ (∀ n, c.L n = w.L n ++ B.U) ∧ s.chain.Within c ∧
      (∀ x ∈ s.T, x ∈ S) ∧ (∀ x ∈ S, x.1.layers.In c) ∧ (∀ Γ, ¬ Holds c S ⟨Γ, .bot⟩) ∧
      ∀ x, x ∈ w.S ↔ x ∈ S ∧ x.1.layers.In w.toChain := by
  have : Nonempty (Hyp σ) := ⟨⟨⟨[Layer.empty], 0, Nat.lt_succ_self 0⟩, .top⟩⟩
  obtain ⟨e, he⟩ := exists_enum (Hyp σ)
  choose nx hext hgood hN hnx using fun (p : {s : Stage B σ // s.Good}) (x : Hyp σ) => p.2.next x
  let q : ℕ → {s : Stage B σ // s.Good} := fun n =>
    Nat.rec ⟨s, hs⟩ (fun n p => ⟨nx p (e n), hgood p (e n)⟩) n
  have hstep : ∀ n, (q n).1.Ext (q (n + 1)).1 := fun n => hext (q n) (e n)
  have hmono : ∀ {n m}, n ≤ m → (q n).1.Ext (q m).1 := fun h => by
    induction h with
    | refl => exact Stage.Ext.refl _
    | step _ ih => exact ih.trans (hstep _)
  have hNn : ∀ n, n ≤ (q n).1.N := fun n => by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hN (q n) (e n)))
  have hle : ∀ {n m}, n ≤ m → ((q n).1.chain.L 0).Le ((q m).1.chain.L 0) := fun h =>
    (B.mono (Nat.add_le_add_right (hmono h).N 0)).append_one (by rw [B.len, B.len]) (hmono h).ℓ _
  let c : Chain :=
    { top := B.k
      up := B.U.length
      L := fun n => (q n).1.chain.L 0
      len := fun n => (q n).1.chain.len 0
      step := fun n => hle (Nat.le_succ n)
      wf := fun n => (q n).1.chain.wf 0 }
  let S : Set (Hyp σ) := {x | ∃ n, x ∈ (q n).1.T}
  -- each stage's language lies within the limit's
  have hin : ∀ n, (q n).1.chain.Within c := fun n i => by
    refine ⟨max n ((q n).1.N + i), (B.mono ?_).append_one (by rw [B.len, B.len])
      (hmono (Nat.le_max_left _ _)).ℓ _⟩
    exact (Nat.le_max_right _ _).trans (hNn _)
  have hconv : ∀ {L : Stack}, L.In c → ∃ n, ∀ m, n ≤ m → L.In (q m).1.chain := fun ⟨n, hn⟩ =>
    ⟨n, fun m hm => ⟨0, hn.trans (hle hm)⟩⟩
  have hfin : ∀ (H : List (Hyp σ)), (∀ x ∈ H, x ∈ S) → ∃ n, ∀ x ∈ H, x ∈ (q n).1.T := by
    intro H
    induction H with
    | nil => exact fun _ => ⟨0, fun _ h => by cases h⟩
    | cons x H ih =>
        intro hH
        obtain ⟨n₁, h₁⟩ := ih fun y hy => hH y (List.mem_cons_of_mem _ hy)
        obtain ⟨n₂, h₂⟩ := hH x List.mem_cons_self
        refine ⟨max n₁ n₂, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (hmono (Nat.le_max_right _ _)).T _ h₂
        · exact (hmono (Nat.le_max_left _ _)).T _ (h₁ y hy)
  have hcon : ∀ Γ, ¬ Holds c S ⟨Γ, .bot⟩ := fun Γ ⟨n, hx, H, hH, hHin, p⟩ => by
    obtain ⟨m, hm⟩ := hfin H hH
    have h₁ := c.mono (Nat.le_max_left n m)
    refine (q (max n m)).2.con Γ ⟨0, hx.trans h₁, H, fun y hy => ?_, hHin.mono h₁,
      Proves.up (x := ⟨Γ, .bot⟩) h₁ hx hHin p⟩
    exact (hmono (Nat.le_max_right _ _)).T _ (hm y hy)
  have hlift : ∀ {n : ℕ} {x : Hyp σ}, Holds (q n).1.chain (q n).1.T x → Holds c S x := fun h =>
    h.trans (hin _) fun _ hy => ⟨_, hy⟩
  -- a formula of the top layer is added when it comes up, or refuted
  have hdec : ∀ (x : Hyp σ), x.1.focus = B.k → x.1.layers.In c → ∀ n₀ : ℕ,
      (∃ n, n₀ ≤ n ∧ e n = x ∧ e n ∈ (q (n + 1)).1.T ∧ x.1.layers.In (q n).1.chain) ∨
        Holds c S ⟨x.1, x.2.neg⟩ := fun x hf hx n₀ => by
    obtain ⟨n₁, hn₁⟩ := hconv hx
    obtain ⟨n, hn, hen⟩ := he x (max n₀ n₁)
    have hxin := hn₁ n ((Nat.le_max_right _ _).trans hn)
    obtain ⟨h₁, -⟩ := hnx (q n) (e n) (by rw [hen]; exact hf) (by rw [hen]; exact hxin)
    rcases h₁ with h₁ | ⟨Γ, hb⟩
    · exact Or.inl ⟨n, (Nat.le_max_left _ _).trans hn, hen, h₁, hxin⟩
    · rw [hen] at hb
      exact Or.inr (hlift (Holds.neg_of_bot hxin hb))
  have hsound : ∀ {Γ : Ctx} {φ : WFF σ Γ 0}, Holds c S ⟨Γ, φ⟩ → ¬ Holds c S ⟨Γ, φ.neg⟩ :=
    fun h h' => hcon _ (h'.map₂ h (.imp_elim (Proof.hyp List.mem_cons_self)
      (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
  -- the layers up to this one
  have hsmall : ∀ n, (c.L n).take (B.k + 1) = B.P ((q n).1.N + 0) ++ [(q n).1.ℓ] := fun n => by
    change (B.P ((q n).1.N + 0) ++ (q n).1.ℓ :: B.U).take (B.k + 1) = _
    rw [← B.len ((q n).1.N + 0), List.take_length_add_append]
    rfl
  let c' : Chain :=
    { top := B.k
      up := 0
      L := fun n => (c.L n).take (B.k + 1)
      len := fun n => by rw [List.length_take, c.len]; change min (B.k + 1) (B.k + 1 + _) = _; omega
      step := fun n => (c.step n).take _
      wf := fun n => ⟨Stack.BndBelow.take (c.wf n).1 _, Stack.OpenOk.take (c.wf n).2 _⟩ }
  have hcc : c'.Within c := fun n => ⟨n, Stack.take_le _ _⟩
  have hinl : ∀ x ∈ S, x.1.layers.In c := fun x ⟨n, hx⟩ => ((q n).2.inl x hx).trans (hin n)
  let S' : Set (Hyp σ) := {x | x ∈ S ∧ x.1.layers.In c'}
  have hup : ∀ {x : Hyp σ}, Holds c' S' x → Holds c S x := fun h => h.trans hcc fun _ hx => hx.1
  -- a formula of the layer that holds over the whole stack is in the set
  have hmem : ∀ {Γ : Ctx} (φ : WFF σ Γ 0), Γ.focus = B.k → Γ.layers.In c' → Holds c S ⟨Γ, φ⟩ →
      Holds c' S' ⟨Γ, φ⟩ := fun {Γ} φ hf hΓ h => by
    rcases hdec ⟨Γ, φ⟩ hf (hΓ.trans hcc) 0 with ⟨n, -, hen, hx, -⟩ | h'
    · exact Holds.of_mem ⟨⟨n + 1, hen ▸ hx⟩, hΓ⟩ hΓ
    · exact False.elim (hsound h h')
  refine ⟨{ toChain := c', S := S', flat := rfl, inl := fun x hx => hx.2,
            con := fun Γ h => hcon Γ (hup h), complete := ?_, henkin := ?_, opens := ?_ },
    c, S, rfl, fun n => ⟨_, _, hsmall n⟩, fun n => ?_, hin 0, fun x hx => ⟨0, hx⟩, hinl, hcon,
    fun x => Iff.rfl⟩
  · intro Γ hf hΓ φ
    rcases hdec ⟨Γ, φ⟩ hf (hΓ.trans hcc) 0 with ⟨n, -, hen, hx, -⟩ | h
    · exact Or.inl (Holds.of_mem ⟨⟨n + 1, hen ▸ hx⟩, hΓ⟩ hΓ)
    · exact Or.inr (hmem _ hf hΓ h)
  · intro n T φ h
    have hle : (c'.ctx n).Le (c.ctx n) := ⟨rfl, Stack.take_le _ _⟩
    rcases hdec ⟨c'.ctx n, .ex T φ⟩ rfl ⟨n, hle.layers⟩ n with ⟨m, hm, hem, hx, hxin⟩ | h'
    · obtain ⟨-, h₂⟩ := hnx (q m) (e m) (by rw [hem]; rfl) (by rw [hem]; exact hxin)
      obtain ⟨h₃, t, ht⟩ := (h₂ hx).1 _ _ _ hem
      have hbig : Holds c S ⟨c.ctx (m + 1), WFF.inst (c.ctx_wf (m + 1)).2 (c.ctx_wf (m + 1)).1
          (φ.mono (h₃.bind 0 T)) t⟩ := Holds.of_mem ⟨m + 1, ht⟩ (c.ctx_in (m + 1))
      have hn : n ≤ m + 1 := hm.trans (Nat.le_succ _)
      have hle' : (c'.ctx (m + 1)).Le (c.ctx (m + 1)) := ⟨rfl, Stack.take_le _ _⟩
      -- the term, at the layers up to this one
      let t' : Term σ (c'.ctx (m + 1)) T := Term.restrict (Γ := c.ctx (m + 1)) t
      have e : Term.mono hle' t' = t := Term.restrict_mono t
      refine ⟨m + 1, hn, t', hmem _ rfl (c'.ctx_in _) (Holds.of_mono hle' ?_)⟩
      have r := (Proof.inst_mono hle' (c'.ctx_wf (m + 1)) (c.ctx_wf (m + 1))
        (φ.mono ((c'.ctx_le hn).bind 0 T)) t').1
      rw [e, WFF.mono_mono] at r
      exact hbig.map (.imp_elim (Proof.addHyps r fun _ h => by cases h)
        (Proof.hyp List.mem_cons_self))
    · exact False.elim (hsound (hup h) h')
  · intro Γ y hy φ hf h
    rcases hdec ⟨Γ, .optx y hy φ⟩ hf (h.isIn.trans hcc) 0 with ⟨m, -, hem, hx, hxin⟩ | h'
    · obtain ⟨-, h₂⟩ := hnx (q m) (e m) (by rw [hem]; exact hf) (by rw [hem]; exact hxin)
      refine ⟨m + 1, ?_⟩
      change Stack.isOpened ((c.L (m + 1)).take (B.k + 1)) B.k y = true
      rw [Stack.isOpened_take (Int.le_refl _)]
      exact (h₂ hx).2 _ _ _ _ hem
    · exact False.elim (hsound (hup h) h')
  · change _ = (c.L n).take (B.k + 1) ++ B.U
    rw [hsmall, List.append_assoc]
    rfl

end V13
