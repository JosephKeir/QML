import QML.QML_v13_World
import QML.QML_v13_Countable

/-!
# QML v13 — every consistent set extends to worlds

Several layers of a stack are completed **together**: all the layers of a judgment, or the one layer
a child adds to its parent.  The layers below are given as a growing sequence of stacks (`Base.P`:
the ancestors' languages).  A `Stage` is finitely many names and openings in the new layers, with a
set of formulas.  One step handles
* a formula `x` at a new layer (`Stage.Good.formula`): it is added if it is consistent, with a fresh
  name for an existential (`∃`-elimination) and the witness opened for `◇⁰` (`◇⁰`-elimination);
* a term `n` at a new layer and a strong law (`Stage.Good.coverStep`, spec §5.16): a fresh name of
  the layer that the law asks for (`Proof.cover`).  Where that layer is one of the base, which can
  take no new name, the base must have one already: `Inv.low`, an assumption here, proved for a
  world's children in `QML_v13_Child`;
* what a child of the new world may ask of it (`Stage.Good.request`): a fresh name that says yes, or
  the fact that says no (`exists_request`).  This is what `Inv.low` rests on, one world up.

`exists_worlds` runs through all these requests, each infinitely often, and takes the limit.  The
formulas that do not mention the layers above a new layer form a world with that layer on top.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Truncated stacks -/

theorem Stack.lt_of_layerAt_take {L : Stack} {k m : ℕ}
    (h : (Stack.layerAt (L.take k) m).isSome) : m < k := by
  have hl := Stack.layerAt_isSome h
  rw [List.length_take] at hl
  omega

theorem Stack.OpenOk.take {L : Stack} (h : L.OpenOk) (k : ℕ) :
    Stack.OpenOk (L.take k) := by
  intro y hy
  unfold Stack.isOpened at hy
  have hs : (Stack.layerAt (L.take k) y.layer).isSome := by
    cases hl : Stack.layerAt (L.take k) y.layer with
    | none => rw [hl] at hy; cases hy
    | some _ => rfl
  have hk := Stack.lt_of_layerAt_take hs
  rw [Stack.layerAt_eq, List.getElem?_take_of_lt hk] at hy
  obtain ⟨X, hX⟩ := h y hy
  refine ⟨X, ?_⟩
  have e : k = (k - 1) + 1 := by omega
  rw [e]
  exact Stack.wit_take hX (by omega)

/-- The ancestors' languages, growing stacks of one height, and the number of layers to complete. -/
structure Base where
  k : ℕ
  P : ℕ → Stack
  len : ∀ n, (P n).length = k
  step : ∀ n, (P n).Le (P (n + 1))
  m : ℕ
  pos : 0 < m

theorem Base.mono (B : Base) {n m : ℕ} (h : n ≤ m) : (B.P n).Le (B.P m) := by
  induction h with
  | refl => exact Stack.Le.refl _
  | step _ ih => exact ih.trans (B.step _)

/-! ## Stages -/

/-- A stage: the new layers, over the base from `N` on, and a set of formulas. -/
structure Stage (B : Base) (σ : Signature) where
  N : ℕ
  M : Stack
  hM : M.length = B.m
  T : Set (Hyp σ)
  wf : ∀ n, N ≤ n → (B.P n ++ M : Stack).BndBelow 0 ∧ (B.P n ++ M : Stack).OpenOk

namespace Stage

variable {B : Base} (s : Stage B σ)

/-- The stage's language. -/
def chain : Chain where
  top := B.k + B.m - 1
  up := 0
  L i := B.P (s.N + i) ++ s.M
  len n := by
    have := B.pos
    rw [List.length_append, B.len, s.hM]
    omega
  step n := (B.mono (by omega)).append (by rw [B.len, B.len]) (Stack.Le.refl _)
  wf n := s.wf _ (by omega)

theorem chain_len (n : ℕ) : (s.chain.L n).length = B.k + B.m := by
  change (B.P (s.N + n) ++ s.M).length = _
  rw [List.length_append, B.len, s.hM]

/-- The language focused at the layer `f`. -/
def at_ (f : ℕ) (hf : f < B.k + B.m) (n : ℕ) : Ctx :=
  ⟨s.chain.L n, f, by rw [s.chain_len]; exact hf⟩

theorem at_wf (f : ℕ) (hf : f < B.k + B.m) (n : ℕ) : (s.at_ f hf n).Wf := s.chain.wf n

theorem at_le (f : ℕ) (hf : f < B.k + B.m) {n m : ℕ} (h : n ≤ m) :
    (s.at_ f hf n).Le (s.at_ f hf m) := ⟨rfl, s.chain.mono h⟩

/-- The stage `s'` extends `s`. -/
structure Ext (s s' : Stage B σ) : Prop where
  N : s.N ≤ s'.N
  M : s.M.Le s'.M
  T : ∀ x ∈ s.T, x ∈ s'.T

theorem Ext.refl : s.Ext s := ⟨Nat.le_refl _, Stack.Le.refl _, fun _ h => h⟩

theorem Ext.trans {s s' s'' : Stage B σ} (h : s.Ext s') (h' : s'.Ext s'') : s.Ext s'' :=
  ⟨h.N.trans h'.N, h.M.trans h'.M, fun x hx => h'.T x (h.T x hx)⟩

theorem Ext.le {s s' : Stage B σ} (h : s.Ext s') {n m : ℕ} (hn : s.N + n ≤ s'.N + m) :
    (s.chain.L n).Le (s'.chain.L m) := (B.mono hn).append (by rw [B.len, B.len]) h.M

theorem Ext.within {s s' : Stage B σ} (h : s.Ext s') : s.chain.Within s'.chain := fun n =>
  ⟨n, h.le (Nat.add_le_add_right h.N n)⟩

/-- The same stage, over a later part of the base. -/
def later (N : ℕ) (h : s.N ≤ N) : Stage B σ where
  N := N
  M := s.M
  hM := s.hM
  T := s.T
  wf n hn := s.wf n (h.trans hn)

theorem later_ext (N : ℕ) (h : s.N ≤ N) : s.Ext (s.later N h) :=
  ⟨h, Stack.Le.refl _, fun _ h => h⟩

theorem later_within (N : ℕ) (h : s.N ≤ N) : (s.later N h).chain.Within s.chain := fun n =>
  ⟨N + n, (B.mono (show N + n ≤ s.N + (N + n) by omega)).append (by rw [B.len, B.len])
    (Stack.Le.refl _)⟩

/-- One more formula. -/
def add (x : Hyp σ) : Stage B σ := ⟨s.N, s.M, s.hM, insert x s.T, s.wf⟩

/-- A change of the layer `f`. -/
def modL (g : Layer → Layer) (f : ℕ) : Stack := Stack.modifyAt g s.M (f - B.k)

theorem modL_eq (g : Layer → Layer) {f : ℕ} (hf : B.k ≤ f) (n : ℕ) :
    Stack.modifyAt g (B.P n ++ s.M) f = B.P n ++ s.modL g f := by
  rw [Stack.modifyAt_append g _ (by rw [B.len]; exact hf), B.len]
  rfl

/-- The stage with the layer `f` changed by `g`, and one more formula. -/
def grow (g : Layer → Layer) (f : ℕ) (z : Hyp σ)
    (hwf : ∀ n, s.N ≤ n → (B.P n ++ s.modL g f : Stack).BndBelow 0 ∧
      (B.P n ++ s.modL g f : Stack).OpenOk) : Stage B σ :=
  ⟨s.N, s.modL g f, by rw [modL, Stack.length_modifyAt, s.hM], insert z s.T, hwf⟩

/-- A stage is good: consistent, its formulas in its language. -/
structure Good (s : Stage B σ) : Prop where
  con : ∀ Γ, ¬ Holds s.chain s.T ⟨Γ, .bot⟩
  inl : ∀ x ∈ s.T, x.1.layers.In s.chain

variable {s}

theorem Good.later (hs : s.Good) (M : ℕ) (h : s.N ≤ M) : (s.later M h).Good where
  con Γ hb := hs.con Γ (hb.trans (s.later_within M h) fun _ hy => hy)
  inl x hx := (hs.inl x hx).trans (s.later_ext M h).within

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

variable {B : Base} {s : Stage B σ}

/-- ⭐**One more formula, when a layer grows**: consistent, if at every stage its refutation in the
    grown context refutes the old formulas. -/
theorem Stage.Good.grow (hs : s.Good) (g : Layer → Layer) (hg : ∀ ℓ : Layer, ℓ.Le (g ℓ)) {f : ℕ}
    {X : Ctx} (z : WFF σ X 0) (hX : X.layers.Le (B.P s.N ++ s.modL g f))
    (hwf : ∀ n, s.N ≤ n → (B.P n ++ s.modL g f : Stack).BndBelow 0 ∧
      (B.P n ++ s.modL g f : Stack).OpenOk)
    (Y : ℕ → Ctx) (hYf : ∀ M, X.focus = (Y M).focus)
    (hYL : ∀ M, (Y M).layers = B.P (s.N + M) ++ s.modL g f)
    (elim : ∀ (M : ℕ) (H : List (Hyp σ)), (∀ y ∈ H, y ∈ s.T) → HypsIn H (s.chain.L M) →
      (hM : X.Le (Y M)) → Proof σ (Y M) H (.neg (z.mono hM)) →
      ∃ Γ, Holds s.chain s.T ⟨Γ, .bot⟩) :
    (s.grow g f ⟨X, z⟩ hwf).Good where
  con Γ hb := by
    have hX' : X.layers.In (s.grow g f ⟨X, z⟩ hwf).chain := ⟨0, hX⟩
    obtain ⟨n, hx, H, hH, hin, p⟩ := hb.neg_of_bot (φ := z) (S := s.T) hX'
    obtain ⟨M, hM, hin'⟩ := s.chain.exists_stage H (fun y hy => hs.inl y (hH y hy)) n
    have hle := (s.grow g f ⟨X, z⟩ hwf).chain.mono hM
    have hXM : X.Le (Y M) := ⟨hYf M, by rw [hYL]; exact hx.trans hle⟩
    have hlt : X.focus < (B.P (s.N + M) ++ s.modL g f).length := by
      rw [← hYL, hYf M]; exact (Y M).wf
    obtain ⟨q⟩ := Proves.eqCtx (Γ := ⟨B.P (s.N + M) ++ s.modL g f, X.focus, hlt⟩) (Γ' := Y M)
      (hYf M) (hYL M).symm ⟨hYf M, by rw [hYL]; exact Stack.Le.refl _⟩
      (Proves.up (x := ⟨X, z.neg⟩) hle hx hin p)
    obtain ⟨Γ', hb'⟩ := elim M H hH hin' hXM (Proof.cast (WFF.mono_mono z.neg _ _) q)
    exact hs.con Γ' hb'
  inl x hx := by
    rcases hx with rfl | hx
    · exact ⟨0, hX⟩
    · exact (hs.inl x hx).trans fun n =>
        ⟨n, (Stack.Le.refl _).append rfl (Stack.le_modifyAt hg _ _)⟩

/-- The fresh name of a new layer is the same at every stage of its chain. -/
theorem Stage.nextName (s : Stage B σ) {f : ℕ} (hk : B.k ≤ f) (hf : f < B.k + B.m) (n : ℕ) :
    (s.at_ f hf n).nextName = (s.at_ f hf 0).nextName := by
  have h : ∀ n, (s.chain.L n)[f]? = s.M[f - B.k]? := fun n => by
    change (B.P (s.N + n) ++ s.M)[f]? = _
    rw [List.getElem?_append_right (by rw [B.len]; exact hk), B.len]
  have hn := (List.getElem?_eq_getElem (s.at_ f hf n).wf).symm.trans (((h n).trans (h 0).symm).trans
    (List.getElem?_eq_getElem (s.at_ f hf 0).wf))
  exact congrArg (fun ℓ : Layer => ℓ.entries.length) (Option.some.inj hn)

/-! ### A fresh name -/

theorem Stage.addEntry_layers (s : Stage B σ) {f : ℕ} (hk : B.k ≤ f) (hf : f < B.k + B.m)
    (T : VarType) (n : ℕ) : ((s.at_ f hf n).addEntry (.decl T)).layers =
      B.P (s.N + n) ++ s.modL (Layer.declF T) f := s.modL_eq (Layer.declF T) hk (s.N + n)

theorem Stage.declF_wf (s : Stage B σ) {f : ℕ} (hk : B.k ≤ f) (hf : f < B.k + B.m) (T : VarType)
    (n : ℕ) (hn : s.N ≤ n) : (B.P n ++ s.modL (Layer.declF T) f : Stack).BndBelow 0 ∧
      (B.P n ++ s.modL (Layer.declF T) f : Stack).OpenOk := by
  have h := (s.at_wf f hf (n - s.N)).addEntry (.decl T)
  unfold Ctx.Wf at h
  rwa [s.addEntry_layers hk hf, show s.N + (n - s.N) = n by omega] at h

/-- The stage with a fresh name at `f`, and a formula. -/
abbrev Stage.named (s : Stage B σ) {f : ℕ} (hk : B.k ≤ f) (hf : f < B.k + B.m) (T : VarType)
    (z : Hyp σ) : Stage B σ := s.grow (Layer.declF T) f z (s.declF_wf hk hf T)

theorem Stage.named_ext (s : Stage B σ) {f : ℕ} (hk : B.k ≤ f) (hf : f < B.k + B.m) (T : VarType)
    (z : Hyp σ) : s.Ext (s.named hk hf T z) :=
  ⟨Nat.le_refl _, Stack.le_modifyAt (Layer.le_declF T) _ _, fun _ h => Or.inr h⟩

theorem Stage.named_at (s : Stage B σ) {f : ℕ} (hk : B.k ≤ f) (hf : f < B.k + B.m) (T : VarType)
    (z : Hyp σ) : (s.at_ f hf 0).addEntry (.decl T) = (s.named hk hf T z).at_ f hf 0 :=
  Ctx.eq_of (s.addEntry_layers hk hf T 0) rfl

/-- ⭐**The existential's step**: a fresh name at its layer. -/
theorem Stage.Good.ex (hs : s.Good) {Γ : Ctx} {T : VarType} {φ : WFF σ (Γ.bind 0 T) 1}
    (hx : ⟨Γ, .ex T φ⟩ ∈ s.T) (hk : B.k ≤ Γ.focus) (hf : Γ.focus < B.k + B.m)
    (hΓ : Γ.layers.Le (s.chain.L 0)) :
    ∃ z : Hyp σ, (s.named hk hf T z).Good ∧ ∃ (h : Γ.Le ((s.named hk hf T z).at_ Γ.focus hf 0))
      (r : Root) (hr : ((s.named hk hf T z).at_ Γ.focus hf 0).ty (.root r) = some T),
      r = (s.at_ Γ.focus hf 0).newRoot ∧
      ⟨(s.named hk hf T z).at_ Γ.focus hf 0, WFF.inst ((s.named hk hf T z).at_wf _ hf 0).2
        ((s.named hk hf T z).at_wf _ hf 0).1 (φ.mono (h.bind 0 T)) (Term.eta T _ hr)⟩ ∈
          (s.named hk hf T z).T := by
  have hΓ' : Γ.Le (s.at_ Γ.focus hf 0) := ⟨rfl, hΓ⟩
  let X := (s.at_ Γ.focus hf 0).addEntry (.decl T)
  let z : WFF σ X 0 := WFF.instFresh (s.at_wf _ hf 0) (φ.mono (hΓ'.bind 0 T))
  have hX : X.layers.Le (B.P s.N ++ s.modL (Layer.declF T) Γ.focus) := by
    change Stack.Le ((s.at_ Γ.focus hf 0).addEntry (.decl T)).layers _
    rw [s.addEntry_layers hk hf]; exact Stack.Le.refl _
  have hgood := hs.grow (Layer.declF T) (Layer.le_declF T) z hX (s.declF_wf hk hf T)
    (fun M => (s.at_ Γ.focus hf M).addEntry (.decl T)) (fun _ => rfl)
    (s.addEntry_layers hk hf T) fun M H hH hin hXM p => by
    refine ⟨s.at_ Γ.focus hf M, M, Stack.Le.refl _, ⟨Γ, .ex T φ⟩ :: H, fun y hy => ?_,
      hin.cons (hΓ.trans (s.chain.mono (Nat.zero_le M))), ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hH y hy
    have hle := s.at_le Γ.focus hf (Nat.zero_le M)
    have hΓM : Γ.Le (s.at_ Γ.focus hf M) := hΓ'.trans hle
    have e := WFF.instFresh_mono_eq hle hXM (s.nextName hk hf M).symm (s.at_wf _ hf M)
      (φ.mono (hΓ'.bind 0 T))
    rw [WFF.mono_mono] at e
    have r := (Proof.inst_mono hXM ((s.at_wf _ hf 0).addEntry _) ((s.at_wf _ hf M).addEntry _)
      (WFF.mono (((s.at_ Γ.focus hf 0).le_addEntry _).bind 0 T) (φ.mono (hΓ'.bind 0 T)))
      (Term.eta T _ ((s.at_ Γ.focus hf 0).ty_addEntry T))).1
    exact ⟨Proof.cast (WFF.mono_self _ _).symm (.ex_elim (s.at_wf _ hf M)
      (φ := φ.mono (hΓM.bind 0 T)) (.ax List.mem_cons_self hΓM) (.imp_elim
        (Proof.addHyps p fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        (.imp_elim (Proof.addHyps r fun _ h => by cases h)
          (Proof.cast e (Proof.hyp List.mem_cons_self)))))⟩
  refine ⟨⟨X, z⟩, hgood, ?_⟩
  have key : ∀ (Y : Ctx) (_ : X = Y) (hwY : Y.Wf), ∃ (h : Γ.Le Y) (r : Root)
      (hr : Y.ty (.root r) = some T), r = (s.at_ Γ.focus hf 0).newRoot ∧
      ⟨Y, WFF.inst hwY.2 hwY.1 (φ.mono (h.bind 0 T)) (Term.eta T _ hr)⟩ ∈
        (s.named hk hf T ⟨X, z⟩).T := by
    rintro _ rfl hwY
    refine ⟨hΓ'.trans ((s.at_ Γ.focus hf 0).le_addEntry _), _,
      (s.at_ Γ.focus hf 0).ty_addEntry T, rfl, Or.inl ?_⟩
    refine congrArg (fun χ : WFF σ X 0 => (⟨X, χ⟩ : Hyp σ)) ?_
    change _ = WFF.instFresh _ _
    unfold WFF.instFresh
    rw [WFF.mono_mono]
  exact key _ (s.named_at hk hf T ⟨X, z⟩) (Stage.at_wf _ _ hf 0)

/-- ⭐**A strong law asks for an object of a lower layer, and the stage has one.** -/
def Stage.Covered (s : Stage B σ) {d : ℕ} {T U : VarType} (c : Cover d T U) {Γ : Ctx}
    (n : Term σ Γ U) : Prop :=
  ∃ (hf : Γ.focus < B.k + B.m) (h : Γ.Le (s.at_ Γ.focus hf 0)) (o : VarSymb)
    (ho : (s.chain.L 0).ref o = some T) (hl : o.layer + d = Γ.focus),
    ⟨s.at_ Γ.focus hf 0, c.says o ho hl (Term.mono h n)⟩ ∈ s.T

/-- ⭐**The strong laws' step**: a fresh name of the layer that the law asks for, if it is new. -/
theorem Stage.Good.coverNew (hs : s.Good) {d : ℕ} {T U : VarType} (c : Cover d T U) {f : ℕ}
    (hk : B.k ≤ f) (hf : f + d < B.k + B.m) {Γ : Ctx} (hΓf : Γ.focus = f + d)
    (hΓ : Γ.layers.Le (s.chain.L 0)) (n : Term σ Γ U) :
    ∃ z : Hyp σ, (s.named hk (Nat.lt_of_le_of_lt (Nat.le_add_right f d) hf) T z).Good ∧
      (s.named hk (Nat.lt_of_le_of_lt (Nat.le_add_right f d) hf) T z).Covered c n := by
  obtain ⟨L, j, hj⟩ := Γ
  dsimp only at hΓf hΓ
  subst hΓf
  have hf' : f < B.k + B.m := Nat.lt_of_le_of_lt (Nat.le_add_right f d) hf
  have hlt : ∀ M, (s.at_ f hf' M).focus + d < (s.at_ f hf' M).layers.length := fun M => by
    change f + d < (s.chain.L M).length
    rw [s.chain_len]; exact hf
  have hΓ' : ∀ M, (⟨L, f + d, hj⟩ : Ctx).Le ((s.at_ f hf' M).raise d (hlt M)) := fun M =>
    ⟨rfl, hΓ.trans (s.chain.mono (Nat.zero_le M))⟩
  let X := ((s.at_ f hf' 0).addEntry (.decl T)).raise d (Ctx.raise_addEntry_lt (hlt 0) _)
  let z : WFF σ X 0 := c.fact (hlt 0) (Term.mono (hΓ' 0) n)
  have hX : X.layers.Le (B.P s.N ++ s.modL (Layer.declF T) f) := by
    change Stack.Le ((s.at_ f hf' 0).addEntry (.decl T)).layers _
    rw [s.addEntry_layers hk hf']; exact Stack.Le.refl _
  have hgood := hs.grow (Layer.declF T) (Layer.le_declF T) z hX (s.declF_wf hk hf' T)
    (fun M => ((s.at_ f hf' M).addEntry (.decl T)).raise d (Ctx.raise_addEntry_lt (hlt M) _))
    (fun _ => rfl) (s.addEntry_layers hk hf' T) fun M H hH hin hXM p => by
    refine ⟨s.at_ f hf' M, M, Stack.Le.refl _, H, hH, hin, ?_⟩
    have en : (s.at_ f hf' 0).nextName = (s.at_ f hf' M).nextName := (s.nextName hk hf' M).symm
    have e : z.mono hXM = c.fact (hlt M) (Term.mono (hΓ' M) n) := by
      have gen : ∀ (N : ℕ) (_ : N = (s.at_ f hf' M).nextName)
          (ho : (((s.at_ f hf' M).addEntry (.decl T)).layers).ref (.root ⟨f, .free N⟩) = some T),
          c.says (Δ := ((s.at_ f hf' M).addEntry (.decl T)).raise d
            (Ctx.raise_addEntry_lt (hlt M) _)) (.root ⟨f, .free N⟩) ho rfl
            (Term.mono hXM (Term.mono (Ctx.raise_le_addEntry (hlt 0) _)
              (Term.mono (hΓ' 0) n))) = c.fact (hlt M) (Term.mono (hΓ' M) n) := by
        rintro _ rfl ho
        unfold Cover.fact
        rw [Term.mono_mono, Term.mono_mono, Term.mono_mono]
        rfl
      have ho : (((s.at_ f hf' M).addEntry (.decl T)).layers).ref
          (.root ⟨f, .free (s.at_ f hf' 0).nextName⟩) = some T :=
        hXM.layers.ref _ (Ctx.ty_iff.mp ((s.at_ f hf' 0).ty_addEntry T)).2
      exact (c.says_mono hXM _ _ _ _ ho rfl).trans (gen _ en ho)
    rw [e] at p
    exact ⟨Proof.cast (WFF.mono_self _ _).symm (.cover (s.at_wf _ hf' M) c (hlt M)
      (Term.mono (hΓ' M) n) (.bot_elim (Γ := (s.at_ f hf' M).addEntry (.decl T))
        (Γ' := ((s.at_ f hf' M).addEntry (.decl T)).raise d
        (Ctx.raise_addEntry_lt (hlt M) _)) rfl .bot (.imp_elim (Proof.lift p)
        (Proof.hyp List.mem_cons_self))))⟩
  refine ⟨⟨X, z⟩, hgood, ?_⟩
  have hXY : X = (s.named hk hf' T ⟨X, z⟩).at_ (f + d) hf 0 :=
    Ctx.eq_of (s.addEntry_layers hk hf' T 0) rfl
  have key : ∀ (Y : Ctx) (_ : X = Y), ∃ (h : (⟨L, f + d, hj⟩ : Ctx).Le Y) (o : VarSymb)
      (ho : Y.layers.ref o = some T) (hl : o.layer + d = Y.focus),
      ⟨Y, c.says o ho hl (Term.mono h n)⟩ ∈ (s.named hk hf' T ⟨X, z⟩).T := by
    rintro _ rfl
    refine ⟨(hΓ' 0).trans (Ctx.raise_le_addEntry (hlt 0) _),
      .root ⟨f, .free (s.at_ f hf' 0).nextName⟩,
      (Ctx.ty_iff.mp ((s.at_ f hf' 0).ty_addEntry T)).2, rfl, Or.inl ?_⟩
    refine congrArg (fun χ : WFF σ X 0 => (⟨X, χ⟩ : Hyp σ)) ?_
    change _ = c.fact (hlt 0) _
    unfold Cover.fact
    rw [Term.mono_mono]
    rfl
  obtain ⟨h, o, ho, hl, hm⟩ := key _ hXY
  exact ⟨hf, h, o, ho, hl, hm⟩

/-! ### An opened witness -/

theorem Stage.openW_layers (s : Stage B σ) {f : ℕ} (hk : B.k ≤ f) (hf : f < B.k + B.m)
    (y : VarSymb) (n : ℕ) : ((s.at_ f hf n).openW y).layers =
      B.P (s.N + n) ++ s.modL (Layer.openF y) f := s.modL_eq (Layer.openF y) hk (s.N + n)

theorem Stage.openF_wf (s : Stage B σ) {f : ℕ} (hk : B.k ≤ f) (hf : f < B.k + B.m) {y : VarSymb}
    (hy : ∃ X, (s.at_ f hf 0).wit y = some X) (n : ℕ) (hn : s.N ≤ n) :
    (B.P n ++ s.modL (Layer.openF y) f : Stack).BndBelow 0 ∧
      (B.P n ++ s.modL (Layer.openF y) f : Stack).OpenOk := by
  have h := (s.at_wf f hf (n - s.N)).openW
    (hy.imp fun _ h => (s.at_le f hf (Nat.zero_le _)).witF h)
  unfold Ctx.Wf at h
  rwa [s.openW_layers hk hf, show s.N + (n - s.N) = n by omega] at h

/-- The stage with a witness opened at `f`, and a formula. -/
abbrev Stage.opn (s : Stage B σ) {f : ℕ} (hk : B.k ≤ f) (hf : f < B.k + B.m) {y : VarSymb}
    (hy : ∃ X, (s.at_ f hf 0).wit y = some X) (z : Hyp σ) : Stage B σ :=
  s.grow (Layer.openF y) f z (s.openF_wf hk hf hy)

/-- ⭐**The present witness's step**: the witness opened at its layer. -/
theorem Stage.Good.optx (hs : s.Good) {Γ : Ctx} {y : VarSymb} {hy : ∃ X, Γ.wit y = some X}
    {φ : WFF σ (Γ.openW y) 0} (hx : ⟨Γ, .optx y hy φ⟩ ∈ s.T) (hk : B.k ≤ Γ.focus)
    (hf : Γ.focus < B.k + B.m) (hΓ : Γ.layers.Le (s.chain.L 0)) :
    ∃ (hy' : ∃ X, (s.at_ Γ.focus hf 0).wit y = some X) (z : Hyp σ),
      (s.opn hk hf hy' z).Good ∧ ((s.opn hk hf hy' z).chain.L 0).isOpened Γ.focus y = true := by
  have hΓ' : Γ.Le (s.at_ Γ.focus hf 0) := ⟨rfl, hΓ⟩
  have hy' : ∃ X, (s.at_ Γ.focus hf 0).wit y = some X := hy.imp fun _ h => hΓ'.witF h
  let X := (s.at_ Γ.focus hf 0).openW y
  let z : WFF σ X 0 := φ.mono (hΓ'.openW y)
  have hX : X.layers.Le (B.P s.N ++ s.modL (Layer.openF y) Γ.focus) := by
    change Stack.Le ((s.at_ Γ.focus hf 0).openW y).layers _
    rw [s.openW_layers hk hf]; exact Stack.Le.refl _
  refine ⟨hy', ⟨X, z⟩, hs.grow (Layer.openF y) (Layer.le_openF y) z hX (s.openF_wf hk hf hy')
    (fun M => (s.at_ Γ.focus hf M).openW y) (fun _ => rfl)
    (s.openW_layers hk hf y) fun M H hH hin hXM p => ?_, ?_⟩
  · refine ⟨s.at_ Γ.focus hf M, M, Stack.Le.refl _, ⟨Γ, .optx y hy φ⟩ :: H, fun y hy => ?_,
      hin.cons (hΓ.trans (s.chain.mono (Nat.zero_le M))), ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hH y hy
    have hΓM : Γ.Le (s.at_ Γ.focus hf M) := hΓ'.trans (s.at_le _ hf (Nat.zero_le M))
    have q : Proof σ ((s.at_ Γ.focus hf M).openW y) H (.neg (φ.mono (hΓM.openW y))) :=
      Proof.cast (congrArg WFF.neg (WFF.mono_mono φ _ _)) p
    exact ⟨Proof.cast (WFF.mono_self _ _).symm (.optx_elim (y := y) (φ := φ.mono (hΓM.openW y))
      (.ax List.mem_cons_self hΓM) (.imp_elim
        (Proof.addHyps q fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        (Proof.hyp List.mem_cons_self)))⟩
  · have h := (s.at_ Γ.focus hf 0).isOpened_openW_self y
    rw [s.openW_layers hk hf] at h
    exact h

/-! ### What every stage on the way keeps -/

/-- ⭐**A property of stages that every step keeps**, under which the strong laws that reach into the
    base can be met there. -/
structure Inv (B : Base) (σ : Signature) where
  ok : Stage B σ → Prop
  later : ∀ {s : Stage B σ} (N : ℕ) (h : s.N ≤ N), ok s → ok (s.later N h)
  add : ∀ {s : Stage B σ} {x : Hyp σ}, x.1.layers.In s.chain → ok s → ok (s.add x)
  named : ∀ {s : Stage B σ} {f : ℕ} (hk : B.k ≤ f) (hf : f < B.k + B.m) (T : VarType) (z : Hyp σ),
    (s.named hk hf T z).Good → ok s → ok (s.named hk hf T z)
  opn : ∀ {s : Stage B σ} {f : ℕ} (hk : B.k ≤ f) (hf : f < B.k + B.m) {y : VarSymb}
    (hy : ∃ X, (s.at_ f hf 0).wit y = some X) (z : Hyp σ), (s.opn hk hf hy z).Good → ok s →
      ok (s.opn hk hf hy z)
  low : ∀ {s : Stage B σ}, ok s → s.Good → ∀ {d : ℕ} {T U : VarType} (c : Cover d T U) {Γ : Ctx}
    (n : Term σ Γ U), B.k ≤ Γ.focus → Γ.focus < B.k + B.m → d ≤ Γ.focus → Γ.focus - d < B.k →
      Γ.layers.In s.chain → ∃ s' : Stage B σ, s.Ext s' ∧ s'.Good ∧ ok s' ∧ s'.Covered c n

/-- What a child asks of the world below: a finite layer `ℓ` on top of the world's, formulas `F`
    there, and a term that a strong law says comes from below. -/
abbrev ChildReq (σ : Signature) : Type :=
  Σ (Γ : Ctx) (ℓ : Layer) (_ : List (Hyp σ)) (T U : VarType) (_ : Cover 1 T U),
    Term σ (Ctx.ontop Γ.layers ℓ) U

/-- A request: a formula, or a strong law and a term, or what a child asks. -/
abbrev Req (σ : Signature) : Type :=
  Hyp σ ⊕ (Σ (d : ℕ) (T U : VarType) (_ : Cover d T U) (Γ : Ctx), Term σ Γ U) ⊕ ChildReq σ

/-- ⭐**What a child asks is settled**: by a fact `x` of the world, either that the child's layer is
    inconsistent, or that the term may come from `o`. -/
def Stage.Served (s : Stage B σ) : ChildReq σ → Prop
  | ⟨Γ, ℓ, F, T, _, c, n⟩ => ∃ x : Hyp σ, Holds s.chain s.T x ∧ Γ.Le x.1 ∧
      Γ.layers.length = x.1.layers.length ∧
      (Proves (Ctx.ontop x.1.layers ℓ) (x :: F) .bot ∨
        ∃ o : VarSymb, x.1.layers.ref o = some T ∧ o.layer = Γ.focus ∧
          ∀ (Y : Ctx) (h : x.1.Le Y), Y.focus + 1 = Y.layers.length → Y.Wf →
            ∀ H : List (Hyp σ), HypsIn H Y.layers →
            ∀ (ho : (Ctx.ontop Y.layers ℓ).layers.ref o = some T)
              (hl : o.layer + 1 = (Ctx.ontop Y.layers ℓ).focus)
              (hle : (Ctx.ontop Γ.layers ℓ).Le (Ctx.ontop Y.layers ℓ)),
              Proves (Ctx.ontop Y.layers ℓ) (H ++ F) (.neg (c.says o ho hl (Term.mono hle n))) →
              Proves Y H (.neg (x.2.mono h)))

/-- What a stage does for a formula: it has it, with its witness named or opened. -/
def Stage.Done (s : Stage B σ) (x : Hyp σ) : Prop :=
  (∀ (Γ : Ctx) (T : VarType) (φ : WFF σ (Γ.bind 0 T) 1), x = ⟨Γ, .ex T φ⟩ →
    ∃ (hf : Γ.focus < B.k + B.m) (h : Γ.Le (s.at_ Γ.focus hf 0)) (r : Root)
      (hr : (s.at_ Γ.focus hf 0).ty (.root r) = some T),
      ⟨s.at_ Γ.focus hf 0, WFF.inst (s.at_wf _ hf 0).2 (s.at_wf _ hf 0).1
        (φ.mono (h.bind 0 T)) (Term.eta T _ hr)⟩ ∈ s.T) ∧
  (∀ (Γ : Ctx) (y : VarSymb) (hy : ∃ X, Γ.wit y = some X) (φ : WFF σ (Γ.openW y) 0),
    x = ⟨Γ, .optx y hy φ⟩ → (s.chain.L 0).isOpened Γ.focus y = true)

/-- ⭐**One step for a formula** `x`: added if it is a consistent formula of a new layer, with its
    witness named or opened. -/
theorem Stage.Good.formula (I : Inv B σ) (hs : s.Good) (hI : I.ok s) (x : Hyp σ) :
    ∃ s' : Stage B σ, s.Ext s' ∧ s'.Good ∧ I.ok s' ∧ s.N < s'.N ∧
      (B.k ≤ x.1.focus → x.1.focus < B.k + B.m → x.1.layers.In s.chain →
        (x ∈ s'.T ∨ ∃ Γ, Holds s.chain (insert x s.T) ⟨Γ, .bot⟩) ∧ (x ∈ s'.T → s'.Done x)) := by
  by_cases hc : B.k ≤ x.1.focus ∧ x.1.focus < B.k + B.m ∧ x.1.layers.In s.chain ∧
      ∀ Γ, ¬ Holds s.chain (insert x s.T) ⟨Γ, .bot⟩
  · obtain ⟨hk, hf, ⟨i, hi⟩, hcon⟩ := hc
    -- `x` added, over a part of the base where it lives
    have h₀ : (s.add x).Good := ⟨hcon, fun y hy => by
      rcases hy with rfl | hy
      · exact ⟨i, hi⟩
      · exact hs.inl y hy⟩
    have hN : (s.add x).N ≤ s.N + i + 1 := by change s.N ≤ _; omega
    let s₁ := (s.add x).later (s.N + i + 1) hN
    have h₁ : s₁.Good := h₀.later _ _
    have hI₁ : I.ok s₁ := I.later _ hN (I.add ⟨i, hi⟩ hI)
    have hx₁ : x ∈ s₁.T := Or.inl rfl
    have he₁ : s.Ext s₁ := ⟨hN, Stack.Le.refl _, fun _ h => Or.inr h⟩
    have hi₁ : x.1.layers.Le (s₁.chain.L 0) := hi.trans
      (he₁.le (show s.N + i ≤ s.N + i + 1 + 0 by omega))
    have hN₁ : s.N < s₁.N := by change s.N < s.N + i + 1; omega
    obtain ⟨Γ, χ⟩ := x
    cases χ with
    | ex T φ =>
        obtain ⟨z, hg, h, r, hr, -, ht⟩ := h₁.ex hx₁ hk hf hi₁
        have he := s₁.named_ext hk hf T z
        refine ⟨_, he₁.trans he, hg, I.named hk hf T z hg hI₁, hN₁, fun _ _ _ =>
          ⟨Or.inl (he.T _ hx₁), fun _ => ⟨fun Γ' T' φ' e => ?_, fun _ _ _ _ e => (by cases e)⟩⟩⟩
        cases e
        exact ⟨hf, h, r, hr, ht⟩
    | optx y hy φ =>
        obtain ⟨hy', z, hg, ho⟩ := h₁.optx hx₁ hk hf hi₁
        refine ⟨s₁.opn hk hf hy' z, he₁.trans ⟨Nat.le_refl _, Stack.le_modifyAt
          (Layer.le_openF y) _ _, fun _ h => Or.inr h⟩, hg, I.opn hk hf hy' z hg hI₁, hN₁,
          fun _ _ _ => ⟨Or.inl (Or.inr hx₁), fun _ => ⟨fun _ _ _ e => (by cases e),
            fun Γ' y' hy' φ' e => ?_⟩⟩⟩
        cases e
        exact ho
    | _ =>
        exact ⟨s₁, he₁, h₁, hI₁, hN₁, fun _ _ _ => ⟨Or.inl hx₁, fun _ =>
          ⟨fun _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e)⟩⟩⟩
  · refine ⟨s.later (s.N + 1) (Nat.le_succ _), s.later_ext _ _, hs.later _ _,
      I.later _ _ hI, Nat.lt_succ_self _, fun hk hf hin => ?_⟩
    have hbad : ∃ Γ, Holds s.chain (insert x s.T) ⟨Γ, .bot⟩ := by
      by_contra hno
      exact hc ⟨hk, hf, hin, fun Γ h => hno ⟨Γ, h⟩⟩
    refine ⟨Or.inr hbad, fun hx => False.elim ?_⟩
    obtain ⟨Γ, hb⟩ := hbad
    rw [Set.insert_eq_of_mem (show x ∈ s.T from hx)] at hb
    exact hs.con Γ hb

/-- ⭐**One step for a strong law and a term.** -/
theorem Stage.Good.coverStep (I : Inv B σ) (hs : s.Good) (hI : I.ok s) {d : ℕ} {T U : VarType}
    (c : Cover d T U) {Γ : Ctx} (n : Term σ Γ U) :
    ∃ s' : Stage B σ, s.Ext s' ∧ s'.Good ∧ I.ok s' ∧ s.N < s'.N ∧
      (B.k ≤ Γ.focus → Γ.focus < B.k + B.m → d ≤ Γ.focus → Γ.layers.In s.chain →
        s'.Covered c n) := by
  have he₀ := s.later_ext (s.N + 1) (Nat.le_succ _)
  have h₀ := hs.later (s.N + 1) (Nat.le_succ _)
  have hI₀ := I.later (s.N + 1) (Nat.le_succ _) hI
  by_cases hc : B.k ≤ Γ.focus ∧ Γ.focus < B.k + B.m ∧ d ≤ Γ.focus ∧ Γ.layers.In s.chain
  · obtain ⟨hk, hf, hd, i, hi⟩ := hc
    by_cases hl : Γ.focus - d < B.k
    · obtain ⟨s', he, hg, hI', hcov⟩ := I.low hI₀ h₀ c n hk hf hd hl
        (Stack.In.trans ⟨i, hi⟩ he₀.within)
      exact ⟨s', he₀.trans he, hg, hI', Nat.lt_of_lt_of_le (Nat.lt_succ_self _) he.N,
        fun _ _ _ _ => hcov⟩
    · have hN : s.N ≤ s.N + i + 1 := by omega
      have he₁ := s.later_ext (s.N + i + 1) hN
      have hf' : Γ.focus - d + d < B.k + B.m := by omega
      obtain ⟨z, hg, hcov⟩ := (hs.later _ hN).coverNew c (Nat.le_of_not_lt hl) hf'
        (Γ := Γ) (by omega) (hi.trans (he₁.le (show s.N + i ≤ s.N + i + 1 + 0 by omega))) n
      exact ⟨_, he₁.trans (Stage.named_ext _ _ _ T z), hg, I.named _ _ T z hg (I.later _ hN hI),
        by change s.N < s.N + i + 1; omega, fun _ _ _ _ => hcov⟩
  · exact ⟨_, he₀, h₀, hI₀, Nat.lt_succ_self _, fun h₁ h₂ h₃ h₄ => absurd ⟨h₁, h₂, h₃, h₄⟩ hc⟩

theorem Stage.Served.ofLe {s : Stage B σ} {Γ Γ' : Ctx} {ℓ : Layer} {F : List (Hyp σ)}
    {T U : VarType} {c : Cover 1 T U} {n : Term σ (Ctx.ontop Γ.layers ℓ) U} (h : Γ.Le Γ')
    (hl : Γ.layers.length = Γ'.layers.length)
    (hle : (Ctx.ontop Γ.layers ℓ).Le (Ctx.ontop Γ'.layers ℓ))
    (hs : s.Served ⟨Γ', ℓ, F, T, U, c, Term.mono hle n⟩) : s.Served ⟨Γ, ℓ, F, T, U, c, n⟩ := by
  obtain ⟨x, hx, hΓ, hxl, hor⟩ := hs
  refine ⟨x, hx, h.trans hΓ, hl.trans hxl, hor.imp_right fun ⟨o, ho, hol, hY⟩ =>
    ⟨o, ho, hol.trans h.focus.symm, fun Y hxY htopY hwY H hH ho' hl' hle' p => ?_⟩⟩
  have hYl : Γ'.layers.length = Y.layers.length := by
    have h₁ := hxY.layers.length
    have h₂ := hxY.focus
    have h₃ := x.1.wf
    omega
  have h' : (Ctx.ontop Γ'.layers ℓ).Le (Ctx.ontop Y.layers ℓ) :=
    Ctx.ontop_le (hΓ.trans hxY).layers hYl (Layer.Le.refl _)
  refine hY Y hxY htopY hwY H hH ho' hl' h' ?_
  rw [Term.mono_mono]
  exact p

/-- ⭐**One step for what a child asks.** -/
theorem Stage.Good.request (I : Inv B σ) (hs : s.Good) (hI : I.ok s) {Γ : Ctx} {ℓ : Layer}
    {F : List (Hyp σ)} {T U : VarType} (c : Cover 1 T U) (n : Term σ (Ctx.ontop Γ.layers ℓ) U) :
    ∃ s' : Stage B σ, s.Ext s' ∧ s'.Good ∧ I.ok s' ∧ s.N < s'.N ∧
      (B.k ≤ Γ.focus → Γ.focus < B.k + B.m → Γ.focus + 1 = Γ.layers.length →
        Γ.layers.In s.chain → ℓ.Built Γ.layers → HypsIn F (Γ.layers ++ [ℓ]) →
          s'.Served ⟨Γ, ℓ, F, T, U, c, n⟩) := by
  by_cases hc : B.k ≤ Γ.focus ∧ Γ.focus < B.k + B.m ∧ Γ.focus + 1 = Γ.layers.length ∧
      Γ.layers.In s.chain ∧ ℓ.Built Γ.layers ∧ HypsIn F (Γ.layers ++ [ℓ])
  swap
  · exact ⟨_, s.later_ext (s.N + 1) (Nat.le_succ _), hs.later _ _, I.later _ _ hI,
      Nat.lt_succ_self _, fun h₁ h₂ h₃ h₄ h₅ h₆ => absurd ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ hc⟩
  obtain ⟨hk, hf, htop, ⟨i, hi⟩, hℓ, hF⟩ := hc
  have hN : s.N ≤ s.N + i + 1 := by omega
  let s₁ := s.later (s.N + i + 1) hN
  have h₁ : s₁.Good := hs.later _ hN
  have hI₁ : I.ok s₁ := I.later _ hN hI
  have he₁ : s.Ext s₁ := s.later_ext _ hN
  have hN₁ : s.N < s₁.N := by change s.N < s.N + i + 1; omega
  -- the world's language, as it now is
  have hΔl : ((s₁.chain.L 0).take (Γ.focus + 1)).length = Γ.focus + 1 := by
    rw [List.length_take, s₁.chain_len]; omega
  let Δ : Ctx := ⟨(s₁.chain.L 0).take (Γ.focus + 1), Γ.focus, by rw [hΔl]; omega⟩
  have hwΔ : Δ.Wf := ⟨Stack.BndBelow.take (s₁.chain.wf 0).1, Stack.OpenOk.take (s₁.chain.wf 0).2 _⟩
  have hΓΔ : Γ.Le Δ := ⟨rfl, by
    have := (hi.trans (he₁.le (show s.N + i ≤ s.N + i + 1 + 0 by omega))).take (Γ.focus + 1)
    rwa [htop, List.take_length, ← htop] at this⟩
  have hl : Γ.layers.length = Δ.layers.length := htop.symm.trans hΔl.symm
  have hle : (Ctx.ontop Γ.layers ℓ).Le (Ctx.ontop Δ.layers ℓ) :=
    Ctx.ontop_le hΓΔ.layers hl (Layer.Le.refl _)
  have hΔs : Δ.Le (s₁.at_ Γ.focus hf 0) := ⟨rfl, Stack.take_le _ _⟩
  obtain ⟨φ, hA, hB⟩ := exists_request hwΔ hΔl.symm (hℓ.mono hΓΔ.layers hl) (hF.mono hle.layers) c
    (Term.mono hle n)
  by_cases hcon : ∀ Γ', ¬ Holds s₁.chain (insert ⟨Δ, .ex T φ⟩ s₁.T) ⟨Γ', .bot⟩
  · -- a fresh name, as asked
    have h₂ : (s₁.add ⟨Δ, .ex T φ⟩).Good := ⟨hcon, fun y hy => by
      rcases hy with rfl | hy
      · exact ⟨0, hΔs.layers⟩
      · exact h₁.inl y hy⟩
    obtain ⟨z, hg, h, r, hr, er, ht⟩ := h₂.ex (Γ := Δ) (Or.inl rfl) hk hf hΔs.layers
    have he₂ := (s₁.add ⟨Δ, .ex T φ⟩).named_ext hk hf T z
    have he₃ : s₁.Ext (s₁.add ⟨Δ, .ex T φ⟩) :=
      ⟨Nat.le_refl _, Stack.Le.refl _, fun _ h => Or.inr h⟩
    refine ⟨_, he₁.trans (he₃.trans he₂), hg,
      I.named hk hf T z hg (I.add ⟨0, hΔs.layers⟩ hI₁), hN₁, fun _ _ _ _ _ _ =>
      Stage.Served.ofLe hΓΔ hl hle ⟨⟨Δ.addEntry (.decl T), WFF.instFresh hwΔ φ⟩, ?_,
        Δ.le_addEntry _, ?_, Or.inr ⟨.root Δ.newRoot, (Ctx.ty_iff.mp (Δ.ty_addEntry T)).2, rfl,
          hB⟩⟩⟩
    · have eN : Δ.nextName = (s₁.at_ Γ.focus hf 0).nextName := by
        have h := List.getElem?_take_of_lt (l := s₁.chain.L 0) (Nat.lt_succ_self Γ.focus)
        have h' := (List.getElem?_eq_getElem Δ.wf).symm.trans
          (h.trans (List.getElem?_eq_getElem (s₁.at_ Γ.focus hf 0).wf))
        exact congrArg (fun ℓ : Layer => ℓ.entries.length) (Option.some.inj h')
      let Y := ((s₁.add ⟨Δ, .ex T φ⟩).named hk hf T z).at_ Γ.focus hf 0
      have hY : (Δ.addEntry (.decl T)).Le Y := by
        have e : (s₁.at_ Γ.focus hf 0).addEntry (.decl T) = Y :=
          (s₁.add ⟨Δ, .ex T φ⟩).named_at hk hf T z
        rw [← e]
        refine ⟨rfl, ?_⟩
        rw [Ctx.addEntry_layers, Ctx.addEntry_layers]
        change Stack.Le (Stack.modifyAt _ ((s₁.chain.L 0).take (Γ.focus + 1)) Γ.focus) _
        rw [← Stack.take_modifyAt _ _ (Nat.lt_succ_self Γ.focus)]
        exact Stack.take_le _ _
      have hwY : Y.Wf := Stage.at_wf _ _ hf 0
      have e : Term.mono hY (Term.eta (σ := σ) T _ (Δ.ty_addEntry T)) =
          Term.eta T (.root r) hr := by
        rw [Term.mono_eta]
        exact Term.eta_congr T (congrArg VarSymb.root ((congrArg
          (fun N => (⟨Γ.focus, .free N⟩ : Root)) eN).trans er.symm)) _ _
      have i := (Proof.inst_mono hY (hwΔ.addEntry _) hwY
        (WFF.mono ((Δ.le_addEntry _).bind 0 T) φ) (Term.eta T _ (Δ.ty_addEntry T))).1
      rw [WFF.mono_mono, e] at i
      exact Holds.of_mono hY ((Holds.of_mem ht ⟨0, Stack.Le.refl _⟩).map (.imp_elim
        (Proof.addHyps i fun _ h => by cases h) (Proof.hyp List.mem_cons_self)))
    · rw [Ctx.addEntry_layers, Stack.length_modifyAt]
  · -- none: the child's layer is inconsistent
    obtain ⟨Γ', hb⟩ := not_forall_not.mp hcon
    exact ⟨s₁, he₁, h₁, hI₁, hN₁, fun _ _ _ _ _ _ => Stage.Served.ofLe hΓΔ hl hle
      ⟨⟨Δ, .neg (.ex T φ)⟩, hb.neg_of_bot ⟨0, hΔs.layers⟩, Ctx.Le.refl _, rfl, Or.inl hA⟩⟩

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

/-- ⭐⭐**Every good stage extends to worlds**, one for each new layer: in a consistent set over the
    whole stack, the formulas that do not mention the layers above. -/
theorem exists_worlds [Countable σ.FuncSyms] [Countable σ.RelSyms] {B : Base} (I : Inv B σ)
    (s : Stage B σ) (hs : s.Good) (hI : I.ok s) : ∃ (c : Chain) (S : Set (Hyp σ))
      (w : (f : ℕ) → B.k ≤ f → f < B.k + B.m → World σ),
      (∀ n, ∃ m M, c.L n = B.P m ++ M) ∧ (∀ n, (c.L n).length = B.k + B.m) ∧
      s.chain.Within c ∧ (∀ x ∈ s.T, x ∈ S) ∧ (∀ x ∈ S, x.1.layers.In c) ∧
      ∀ f hk hf, (w f hk hf).top = f ∧ (∀ n, (w f hk hf).L n = (c.L n).take (f + 1)) ∧
        ∀ x, x ∈ (w f hk hf).S ↔ x ∈ S ∧ x.1.layers.In (w f hk hf).toChain := by
  have : Nonempty (Req σ) := ⟨Sum.inl ⟨⟨[Layer.empty], 0, Nat.lt_succ_self 0⟩, .top⟩⟩
  obtain ⟨e, he⟩ := exists_enum (Req σ)
  have hnext : ∀ (p : {s : Stage B σ // s.Good ∧ I.ok s}) (x : Req σ), ∃ s' : Stage B σ,
      p.1.Ext s' ∧ (s'.Good ∧ I.ok s') ∧ p.1.N < s'.N ∧
      (∀ y, x = .inl y → B.k ≤ y.1.focus → y.1.focus < B.k + B.m → y.1.layers.In p.1.chain →
        (y ∈ s'.T ∨ ∃ Γ, Holds p.1.chain (insert y p.1.T) ⟨Γ, .bot⟩) ∧ (y ∈ s'.T → s'.Done y)) ∧
      (∀ d T U (c : Cover d T U) Γ (n : Term σ Γ U), x = .inr (.inl ⟨d, T, U, c, Γ, n⟩) →
        B.k ≤ Γ.focus → Γ.focus < B.k + B.m → d ≤ Γ.focus → Γ.layers.In p.1.chain →
          s'.Covered c n) ∧
      (∀ Γ ℓ F T U (c : Cover 1 T U) (n : Term σ (Ctx.ontop Γ.layers ℓ) U),
        x = .inr (.inr ⟨Γ, ℓ, F, T, U, c, n⟩) → B.k ≤ Γ.focus → Γ.focus < B.k + B.m →
          Γ.focus + 1 = Γ.layers.length → Γ.layers.In p.1.chain → ℓ.Built Γ.layers →
          HypsIn F (Γ.layers ++ [ℓ]) → s'.Served ⟨Γ, ℓ, F, T, U, c, n⟩) := by
    rintro ⟨s, hs, hI⟩ (y | ⟨d, T, U, c, Γ, n⟩ | ⟨Γ, ℓ, F, T, U, c, n⟩)
    · obtain ⟨s', h₁, h₂, h₃, h₄, h₅⟩ := hs.formula I hI y
      exact ⟨s', h₁, ⟨h₂, h₃⟩, h₄, fun _ e => (by cases e; exact h₅),
        fun _ _ _ _ _ _ e => (by cases e), fun _ _ _ _ _ _ _ e => (by cases e)⟩
    · obtain ⟨s', h₁, h₂, h₃, h₄, h₅⟩ := hs.coverStep I hI c n
      exact ⟨s', h₁, ⟨h₂, h₃⟩, h₄, fun _ e => (by cases e),
        fun _ _ _ _ _ _ e => (by cases e; exact h₅), fun _ _ _ _ _ _ _ e => (by cases e)⟩
    · obtain ⟨s', h₁, h₂, h₃, h₄, h₅⟩ := hs.request I hI (F := F) c n
      exact ⟨s', h₁, ⟨h₂, h₃⟩, h₄, fun _ e => (by cases e), fun _ _ _ _ _ _ e => (by cases e),
        fun _ _ _ _ _ _ _ e => (by cases e; exact h₅)⟩
  choose nx hext hgood hN hnx hcv hsv using hnext
  let q : ℕ → {s : Stage B σ // s.Good ∧ I.ok s} := fun n =>
    Nat.rec ⟨s, hs, hI⟩ (fun n p => ⟨nx p (e n), hgood p (e n)⟩) n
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
    (hmono h).le (Nat.add_le_add_right (hmono h).N 0)
  let c : Chain :=
    { top := B.k + B.m - 1
      up := 0
      L := fun n => (q n).1.chain.L 0
      len := fun n => (q n).1.chain.len 0
      step := fun n => hle (Nat.le_succ n)
      wf := fun n => (q n).1.chain.wf 0 }
  have hclen : ∀ n, (c.L n).length = B.k + B.m := fun n => (q n).1.chain_len 0
  let S : Set (Hyp σ) := {x | ∃ n, x ∈ (q n).1.T}
  -- each stage's language lies within the limit's
  have hin : ∀ n, (q n).1.chain.Within c := fun n i => by
    refine ⟨max n ((q n).1.N + i), (hmono (Nat.le_max_left _ _)).le ?_⟩
    have := hNn (max n ((q n).1.N + i))
    have := Nat.le_max_right n ((q n).1.N + i)
    omega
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
    refine (q (max n m)).2.1.con Γ ⟨0, hx.trans h₁, H, fun y hy => ?_, hHin.mono h₁,
      Proves.up (x := ⟨Γ, .bot⟩) h₁ hx hHin p⟩
    exact (hmono (Nat.le_max_right _ _)).T _ (hm y hy)
  have hlift : ∀ {n : ℕ} {x : Hyp σ}, Holds (q n).1.chain (q n).1.T x → Holds c S x := fun h =>
    h.trans (hin _) fun _ hy => ⟨_, hy⟩
  -- a formula of a new layer is added when it comes up, or refuted
  have hdec : ∀ (x : Hyp σ), B.k ≤ x.1.focus → x.1.focus < B.k + B.m → x.1.layers.In c →
      ∀ n₀ : ℕ, (∃ n, n₀ ≤ n ∧ x ∈ (q (n + 1)).1.T ∧ (q (n + 1)).1.Done x) ∨
        Holds c S ⟨x.1, x.2.neg⟩ := fun x hk hf hx n₀ => by
    obtain ⟨n₁, hn₁⟩ := hconv hx
    obtain ⟨n, hn, hen⟩ := he (.inl x) (max n₀ n₁)
    have hxin := hn₁ n ((Nat.le_max_right _ _).trans hn)
    obtain ⟨h₁, h₂⟩ := hnx (q n) (e n) x hen hk hf hxin
    rcases h₁ with h₁ | ⟨Γ, hb⟩
    · exact Or.inl ⟨n, (Nat.le_max_left _ _).trans hn, h₁, h₂ h₁⟩
    · exact Or.inr (hlift (Holds.neg_of_bot hxin hb))
  have hsound : ∀ {Γ : Ctx} {φ : WFF σ Γ 0}, Holds c S ⟨Γ, φ⟩ → ¬ Holds c S ⟨Γ, φ.neg⟩ :=
    fun h h' => hcon _ (h'.map₂ h (.imp_elim (Proof.hyp List.mem_cons_self)
      (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hinl : ∀ x ∈ S, x.1.layers.In c := fun x ⟨n, hx⟩ => ((q n).2.1.inl x hx).trans (hin n)
  -- the world of each new layer: the layers up to it
  have hworld : ∀ f, B.k ≤ f → f < B.k + B.m → ∃ w : World σ, w.top = f ∧
      (∀ n, w.L n = (c.L n).take (f + 1)) ∧ ∀ x, x ∈ w.S ↔ x ∈ S ∧ x.1.layers.In w.toChain := by
    intro f hk hf
    let c' : Chain :=
      { top := f
        up := 0
        L := fun n => (c.L n).take (f + 1)
        len := fun n => by rw [List.length_take, hclen]; omega
        step := fun n => (c.step n).take _
        wf := fun n => ⟨Stack.BndBelow.take (c.wf n).1, Stack.OpenOk.take (c.wf n).2 _⟩ }
    have hcc : c'.Within c := fun n => ⟨n, Stack.take_le _ _⟩
    let S' : Set (Hyp σ) := {x | x ∈ S ∧ x.1.layers.In c'}
    have hup : ∀ {x : Hyp σ}, Holds c' S' x → Holds c S x := fun h =>
      h.trans hcc fun _ hx => hx.1
    -- a formula of the layer that holds over the whole stack is in the set
    have hmem : ∀ {Γ : Ctx} (φ : WFF σ Γ 0), Γ.focus = f → Γ.layers.In c' →
        Holds c S ⟨Γ, φ⟩ → Holds c' S' ⟨Γ, φ⟩ := fun {Γ} φ hΓf hΓ h => by
      rcases hdec ⟨Γ, φ⟩ (hΓf ▸ hk) (hΓf ▸ hf) (hΓ.trans hcc) 0 with ⟨n, -, hx, -⟩ | h'
      · exact Holds.of_mem ⟨⟨n + 1, hx⟩, hΓ⟩ hΓ
      · exact False.elim (hsound h h')
    have hat : ∀ n, ((q n).1.at_ f hf 0).layers = c.L n := fun _ => rfl
    have hle' : ∀ n, (c'.ctx n).Le ((q n).1.at_ f hf 0) := fun n => ⟨rfl, Stack.take_le _ _⟩
    refine ⟨{ toChain := c', S := S', flat := rfl, inl := fun x hx => hx.2,
              con := fun Γ h => hcon Γ (hup h), complete := ?_, henkin := ?_, cover := ?_,
              sat := ?_, opens := ?_ }, rfl, fun n => rfl, fun x => Iff.rfl⟩
    · intro Γ hΓf hΓ φ
      rcases hdec ⟨Γ, φ⟩ (hΓf ▸ hk) (hΓf ▸ hf) (hΓ.trans hcc) 0 with ⟨n, -, hx, -⟩ | h
      · exact Or.inl (Holds.of_mem ⟨⟨n + 1, hx⟩, hΓ⟩ hΓ)
      · exact Or.inr (hmem _ hΓf hΓ h)
    · intro n T φ h
      rcases hdec ⟨c'.ctx n, .ex T φ⟩ hk hf ⟨n, Stack.take_le _ _⟩ n with ⟨m, hm, hx, hd⟩ | h'
      · obtain ⟨hf', h₃, r, hr, ht⟩ := hd.1 _ _ _ rfl
        have hbig : Holds c S ⟨(q (m + 1)).1.at_ f hf 0, WFF.inst ((q (m + 1)).1.at_wf f hf 0).2
            ((q (m + 1)).1.at_wf f hf 0).1 (φ.mono (h₃.bind 0 T)) (Term.eta T _ hr)⟩ :=
          Holds.of_mem ⟨m + 1, ht⟩ ⟨m + 1, Stack.Le.refl _⟩
        have hn : n ≤ m + 1 := hm.trans (Nat.le_succ _)
        -- the name, at the layers up to this one
        have hr' : (c'.ctx (m + 1)).ty (.root r) = some T :=
          Ctx.ty_trunc (Γ := (q (m + 1)).1.at_ f hf 0) hr
        refine ⟨m + 1, hn, r, hr', hmem _ rfl (c'.ctx_in _) (Holds.of_mono (hle' (m + 1)) ?_)⟩
        have i := (Proof.inst_mono (hle' (m + 1)) (c'.ctx_wf (m + 1)) ((q (m + 1)).1.at_wf f hf 0)
          (φ.mono ((c'.ctx_le hn).bind 0 T)) (Term.eta T _ hr')).1
        rw [Term.mono_eta, WFF.mono_mono] at i
        exact hbig.map (.imp_elim (Proof.addHyps i fun _ h => by cases h)
          (Proof.hyp List.mem_cons_self))
      · exact False.elim (hsound (hup h) h')
    · intro d T U cv hd n t
      obtain ⟨m, hm, hem⟩ := he (.inr (.inl ⟨d, T, U, cv, c'.ctx n, t⟩)) n
      obtain ⟨hf', h₃, o, ho, hl, ht⟩ := hcv (q m) (e m) _ _ _ _ _ _ hem hk hf hd
        ⟨0, (Stack.take_le _ _).trans (hle hm)⟩
      have hbig : Holds c S ⟨(q (m + 1)).1.at_ f hf 0, cv.says o ho hl (Term.mono h₃ t)⟩ :=
        Holds.of_mem ⟨m + 1, ht⟩ ⟨m + 1, Stack.Le.refl _⟩
      have hl' : o.layer + d = f := hl
      have ho' : (c'.L (m + 1)).ref o = some T := Stack.ref_take ho (by omega)
      have hn : n ≤ m + 1 := hm.trans (Nat.le_succ _)
      refine ⟨m + 1, hn, o, ho', hl, hmem _ rfl (c'.ctx_in _) (Holds.of_mono (hle' (m + 1)) ?_)⟩
      rw [cv.says_mono (hle' (m + 1)) o ho' hl _ ho hl, Term.mono_mono]
      exact hbig
    · intro T U cv N ℓ hℓ F hF t
      have hlen : ∀ n, (c'.L n).length = f + 1 := fun n => c'.len n
      obtain ⟨m, hm, hem⟩ := he (.inr (.inr ⟨c'.ctx N, ℓ, F, T, U, cv, t⟩)) N
      obtain ⟨x, hx, hΓx, hxl, hor⟩ := hsv (q m) (e m) _ _ _ _ _ _ _ hem hk hf
        (hlen N).symm ⟨0, (Stack.take_le _ _).trans (hle hm)⟩ hℓ hF
      have hxl' : x.1.layers.length = f + 1 := hxl.symm.trans (hlen N)
      have hxf : x.1.focus = f := hΓx.focus.symm
      have hxc : Holds c S x := hlift (n := m + 1) hx
      have hxin : x.1.layers.In c' := by
        obtain ⟨n, hn⟩ := hxc.isIn
        refine ⟨n, ?_⟩
        have := hn.take (f + 1)
        rwa [← hxl', List.take_length, hxl'] at this
      have hxw := hmem x.2 hxf hxin hxc
      obtain ⟨n₁, hn₁, H₁, hH₁, hin₁, p₁⟩ := id hxw
      have l₁ := c'.mono (Nat.le_max_right N n₁)
      have hxM := hn₁.trans l₁
      rcases hor with ⟨⟨p⟩⟩ | ⟨o, ho, hol, hY⟩
      · refine Or.inl ⟨max N n₁, Nat.le_max_left _ _, H₁, hH₁, hin₁.mono l₁, ?_⟩
        have hle₁ : (Ctx.ontop x.1.layers ℓ).Le (Ctx.ontop (c'.L (max N n₁)) ℓ) :=
          Ctx.ontop_le hxM (hxl'.trans (hlen _).symm) (Layer.Le.refl _)
        have hF₁ : HypsIn F (x.1.layers ++ [ℓ]) :=
          hF.mono (hΓx.layers.append hxl (Stack.Le.refl _))
        have hM : (c'.L (max N n₁)).Le (c'.L (max N n₁) ++ [ℓ]) :=
          Stack.Le.of_prefix (List.prefix_append _ _)
        refine (Proof.weakTo hle₁ (hF₁.cons (Stack.Le.of_prefix (List.prefix_append _ _)))
          p).cutAll (fun y hy => ?_) fun y hy => ?_
        · rcases List.mem_append.mp hy with hy | hy
          · exact (hin₁ y hy).trans (l₁.trans hM)
          · exact (hF₁ y hy).trans hle₁.layers
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨hn₁.trans (l₁.trans hM), (Proves.up (l₁.trans hM) hn₁ hin₁ p₁).map fun p =>
              Proof.addHyps p fun _ h => List.mem_append_left _ h⟩
          · exact ⟨(hF₁ y hy).trans hle₁.layers, Supplied.of_mem (List.mem_append_right _ hy)
              ((hF₁ y hy).trans hle₁.layers)⟩
      · refine Or.inr ⟨max N n₁, Nat.le_max_left _ _, o, hxM.ref o ho, hol, fun m' hm' H hH hHin
          ho' hl' hle' p => ?_⟩
        have hxY : x.1.Le (c'.ctx m') := ⟨hxf, hxM.trans (c'.mono hm')⟩
        obtain ⟨q⟩ := hY (c'.ctx m') hxY (hlen m').symm (c'.ctx_wf m') H hHin ho' hl' hle' p
        have h₁ : Holds c' S' ⟨c'.ctx m', .neg (x.2.mono hxY)⟩ :=
          ⟨m', Stack.Le.refl _, H, hH, hHin, ⟨Proof.cast (WFF.mono_self _ _).symm q⟩⟩
        exact hcon _ (hup (h₁.map₂ (hxw.mono hxY (c'.ctx_in m')) (.imp_elim
          (Proof.hyp List.mem_cons_self)
          (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · intro Γ y hy φ hΓf h
      rcases hdec ⟨Γ, .optx y hy φ⟩ (hΓf ▸ hk) (hΓf ▸ hf) (h.isIn.trans hcc) 0 with
        ⟨m, -, hx, hd⟩ | h'
      · refine ⟨m + 1, ?_⟩
        change Stack.isOpened ((c.L (m + 1)).take (f + 1)) f y = true
        rw [Stack.isOpened_take (Nat.le_refl _)]
        have := hd.2 _ _ _ _ rfl
        rwa [hΓf] at this
      · exact False.elim (hsound (hup h) h')
  choose w hw using hworld
  exact ⟨c, S, w, fun n => ⟨_, _, rfl⟩, hclen, hin 0, fun x hx => ⟨0, hx⟩, hinl, hw⟩

end V13
