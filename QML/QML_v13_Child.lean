import QML.QML_v13_Henkin

/-!
# QML v13 — children and descendants

`w.Child v`: the world `v` adds one layer to `w`, keeping `w`'s language and theory below it.  So
`v` names `w`'s objects, and `□`-elimination into the new layer is all that `v` needs to respect
`w`'s necessities (`Child.box`).

* `World.Desc d w v`: `v` is a descendant, `d` children on.  Its stack has all of `w`'s layers, so
  `□`-elimination along an arrow of length `d` reads `w`'s necessities there (`Desc.box`).
* `World.box_iff`: `□φ` holds at `w` just when `φ` holds at every child.
* `World.optx_iff`: `◇⁰_y φ` holds just when `y` is opened and `φ` holds.
* `Child.up_iff`: `⇑ψ` holds at a child just when `ψ` holds at the parent.
* `World.exists_child`: with D, every world has a child.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- ⭐**`v` is a child of `w`.** -/
structure World.Child (w v : World σ) : Prop where
  top : v.top = w.top + 1
  up : w.toChain.Within v.toChain
  down : ∀ n, ∃ m, Stack.Le ((v.L n).take (w.top + 1)) (w.L m)
  th : ∀ x ∈ w.S, x ∈ v.S

namespace World

variable {w v : World σ}

theorem Child.holds (h : w.Child v) {Γ : Ctx} {φ : WFF σ Γ 0} (hφ : w.Th φ) : v.Th φ :=
  hφ.trans h.up h.th

/-- `□`'s body over the parent's language is in the child's. -/
theorem Child.push_in (h : w.Child v) {Γ : Ctx} (hf : Γ.focus = w.top)
    (hΓ : Γ.layers.In w.toChain) : Γ.push.layers.In v.toChain := by
  obtain ⟨m, hm⟩ := hΓ.trans h.up
  refine ⟨m, ?_⟩
  rw [Ctx.push_layers]
  refine Stack.Le.append_empty ((Stack.take_le _ _).trans hm) ?_
  rw [List.length_take, v.height, h.top, hf]
  omega

/-! ### Descendants -/

/-- ⭐**`v` is `d` children on from `w`.** -/
inductive Desc : ℕ → World σ → World σ → Prop where
  | refl (w : World σ) : Desc 0 w w
  | step {d : ℕ} {w u v : World σ} : Desc d w u → u.Child v → Desc (d + 1) w v

theorem Child.desc (h : w.Child v) : Desc 1 w v := .step (.refl w) h

theorem Desc.child (h : Desc 1 w v) : w.Child v := by
  cases h with
  | step h hc => cases h; exact hc

theorem Desc.trans {d e : ℕ} {u : World σ} (h : Desc d w u) (h' : Desc e u v) :
    Desc (d + e) w v := by
  induction h' with
  | refl => exact h
  | step _ hc ih => exact .step (ih h) hc

theorem Desc.top {d : ℕ} (h : Desc d w v) : v.top = w.top + d := by
  induction h with
  | refl => rfl
  | step _ hc ih => rw [hc.top, ih]; rfl

theorem Desc.up {d : ℕ} (h : Desc d w v) : w.toChain.Within v.toChain := by
  induction h with
  | refl w => exact Chain.Within.refl _
  | step _ hc ih =>
      intro n
      obtain ⟨m, hm⟩ := ih n
      obtain ⟨k, hk⟩ := hc.up m
      exact ⟨k, hm.trans hk⟩

theorem Desc.th {d : ℕ} (h : Desc d w v) : ∀ x ∈ w.S, x ∈ v.S := by
  induction h with
  | refl => exact fun _ h => h
  | step _ hc ih => exact fun x hx => hc.th x (ih x hx)

theorem Desc.down {d : ℕ} (h : Desc d w v) : ∀ n, ∃ m,
    Stack.Le ((v.L n).take (w.top + 1)) (w.L m) := by
  induction h with
  | refl => exact fun n => ⟨n, Stack.take_le _ _⟩
  | @step d w u v h hc ih =>
      intro n
      obtain ⟨m, hm⟩ := hc.down n
      obtain ⟨k, hk⟩ := ih m
      refine ⟨k, Stack.Le.trans ?_ hk⟩
      have := hm.take (w.top + 1)
      rwa [List.take_take, Nat.min_eq_left (by rw [h.top]; omega)] at this

theorem Desc.holds {d : ℕ} (h : Desc d w v) {Γ : Ctx} {φ : WFF σ Γ 0} (hφ : w.Th φ) : v.Th φ :=
  hφ.trans h.up h.th

/-- A context of the world's language has no slots. -/
theorem bnd (w : World σ) {Γ : Ctx} (hΓ : Γ.layers.In w.toChain) : Γ.layers.BndBelow 0 := by
  obtain ⟨n, hn⟩ := hΓ
  exact (w.wf n).1.anti hn

/-- ⭐**`□`'s body over the language of `w`, read at a descendant.** -/
theorem Desc.push_moves {d : ℕ} (h : Desc d w v) (hd : ModalSys.arr d = true) {Γ : Ctx}
    (hf : Γ.focus = w.top) (hΓ : Γ.layers.In w.toChain) :
    ∃ m, Γ.push.Moves (dropMap Γ.focus d) (v.ctx m) := by
  obtain ⟨m, hm⟩ := hΓ.trans h.up
  exact ⟨m, Ctx.push_moves hd (by rw [hf]; exact h.top) ((Stack.take_le _ _).trans hm)⟩

/-- ⭐**`□` along an arrow**: a necessity of `w` holds, moved, at each descendant with an arrow. -/
theorem Desc.box {d : ℕ} (h : Desc d w v) (hd : ModalSys.arr d = true) {Γ : Ctx}
    (hf : Γ.focus = w.top) {φ : WFF σ Γ.push 0} (hφ : w.Th (.box φ)) {m : ℕ}
    (hm : Γ.push.Moves (dropMap Γ.focus d) (v.ctx m)) (hs : Γ.push.layers.BndBelow 0) :
    v.Th (φ.move hm hs) := by
  obtain ⟨n, hn⟩ := hφ.isIn.trans h.up
  have l : (v.ctx m).Le (v.ctx (max m n)) := v.ctx_le (Nat.le_max_left _ _)
  have hn' : Γ.layers.Le (v.L (max m n)) := hn.trans (v.mono (Nat.le_max_right _ _))
  have hl : Γ.focus + d < (v.L (max m n)).length := by rw [v.height, h.top, hf]; omega
  let X : Ctx := ⟨v.L (max m n), Γ.focus, by omega⟩
  have hX : Γ.Le X := ⟨rfl, hn'⟩
  have h₁ : v.Th (.box (φ.mono hX.push)) := (h.holds hφ).mono hX ⟨_, Stack.Le.refl _⟩
  have h₂ := Holds.cut (c := v.toChain) (S := v.S) (H := [⟨X, .box (φ.mono hX.push)⟩])
    (Γ := X.raise d hl) ⟨_, Stack.Le.refl _⟩
    (fun _ hx => by rw [List.mem_singleton.mp hx]; exact Stack.Le.refl _)
    (fun _ hx => by rwa [List.mem_singleton.mp hx])
    (.box_elim (Γ := X) hd hl (v.wf _).1 (Proof.hyp List.mem_cons_self))
  have e : (X.raise d hl).Le (v.ctx (max m n)) :=
    ⟨by change Γ.focus + d = v.top; rw [h.top, hf], Stack.Le.refl _⟩
  have h₃ := h₂.mono e (v.ctx_in _)
  rw [WFF.move_mono φ _ _ hs, WFF.mono_move] at h₃
  refine Holds.of_mono l ?_
  rw [WFF.mono_move]
  exact h₃

theorem Child.box (h : w.Child v) {Γ : Ctx} (hf : Γ.focus = w.top) {φ : WFF σ Γ.push 0}
    (hφ : w.Th (.box φ)) : v.Th φ := by
  obtain ⟨m, hm⟩ := h.push_in hf hφ.isIn
  have hle : Γ.push.Le (v.ctx m) := ⟨by change Γ.focus + 1 = v.top; rw [h.top, hf], hm⟩
  have hs := (w.bnd hφ.isIn).push (Γ.focus + 1)
  have k : Γ.push.Moves (dropMap Γ.focus 1) (v.ctx m) :=
    Ctx.push_moves ModalSys.arr_one hle.focus.symm
      ((Stack.Le.of_prefix (List.prefix_append _ _)).trans hm)
  have := h.desc.box ModalSys.arr_one hf hφ k hs
  rw [WFF.move_id φ k hle hs fun l _ => dropMap_one _ l] at this
  exact this.of_mono hle

/-- The base for `w`'s children: `w`'s language. -/
def base (w : World σ) : Base where
  k := w.top + 1
  P := w.L
  len := w.height
  U := []
  step := w.step

theorem push_eq (w : World σ) (n : ℕ) : (w.ctx n).push.layers = w.L n ++ [Layer.empty] := by
  rw [Ctx.push_layers]
  change (w.L n).take (w.top + 1) ++ _ = _
  rw [← w.height n, List.take_length]

/-- The first stage of a child: `w`'s formulas and more. -/
def childStage (w : World σ) (T : Set (Hyp σ)) : Stage w.base σ where
  N := 0
  ℓ := Layer.empty
  T := T
  wf n _ := by
    have h := (w.ctx_wf n).push
    unfold Ctx.Wf at h
    rw [w.push_eq] at h
    exact h

theorem within_childStage (w : World σ) (T : Set (Hyp σ)) :
    w.toChain.Within (w.childStage T).chain := fun n =>
  ⟨n, (Stack.Le.of_prefix (List.prefix_append _ _)).trans
    ((w.mono (show n ≤ 0 + n by omega)).append_one (by rw [w.height, w.height]) (Layer.Le.refl _))⟩

theorem childStage_L (w : World σ) (T : Set (Hyp σ)) (n : ℕ) :
    (w.childStage T).chain.L n = (w.ctx n).push.layers := by
  rw [w.push_eq]
  change w.L (0 + n) ++ [Layer.empty] = _
  rw [Nat.zero_add]

/-- What `w`'s formulas prove one layer up, they prove at one of its stages. -/
theorem exists_push_proof (w : World σ) {T : Set (Hyp σ)} {x : Hyp σ}
    (h : Holds (w.childStage T).chain w.S x) : ∃ (n : ℕ) (hx : x.1.layers.Le (w.ctx n).push.layers)
      (H : List (Hyp σ)), (∀ y ∈ H, y ∈ w.S) ∧ HypsIn H (w.L n) ∧
        Proves ⟨(w.ctx n).push.layers, x.1.focus, Nat.lt_of_lt_of_le x.1.wf hx.length⟩ H
          (x.grow hx) := by
  obtain ⟨n, hx, H, hH, hin, p⟩ := h
  obtain ⟨m, hm, hin'⟩ := w.toChain.exists_stage H (fun y hy => w.inl y (hH y hy)) n
  have hle : ((w.childStage T).chain.L n).Le (w.ctx m).push.layers := by
    rw [← w.childStage_L T]; exact (w.childStage T).chain.mono hm
  exact ⟨m, hx.trans hle, H, hH, hin', Proves.up hle hx hin p⟩

theorem childStage_inl (w : World σ) {T : Set (Hyp σ)} {x : Hyp σ} (hx : x ∈ w.S) :
    x.1.layers.In (w.childStage T).chain := (w.inl x hx).trans (w.within_childStage T)

theorem child_of_stage [Countable σ.FuncSyms] [Countable σ.RelSyms] (w : World σ)
    {T : Set (Hyp σ)} (hT : ∀ x ∈ w.S, x ∈ T) (hs : (w.childStage T).Good) :
    ∃ v : World σ, w.Child v ∧ ∀ x ∈ T, x ∈ v.S := by
  obtain ⟨v, c, S, htop, hL, hc, hin, hTS, hSin, -, hvS⟩ := exists_world _ hs
  have hcv : ∀ {L : Stack}, L.In c → L.In v.toChain := fun ⟨n, hn⟩ => ⟨n, by
    rw [hc] at hn
    change Stack.Le _ (v.L n ++ []) at hn
    rwa [List.append_nil] at hn⟩
  have hTv : ∀ x ∈ T, x ∈ v.S := fun x hx => (hvS x).mpr ⟨hTS x hx, hcv (hSin x (hTS x hx))⟩
  refine ⟨v, ⟨htop, fun n => ?_, fun n => ?_, fun x hx => hTv x (hT x hx)⟩, hTv⟩
  · obtain ⟨m, hm⟩ := w.within_childStage T n
    obtain ⟨m', hm'⟩ := hin m
    exact hcv ⟨m', hm.trans hm'⟩
  · obtain ⟨m, ℓ, e⟩ := hL n
    refine ⟨m, ?_⟩
    rw [e]
    change Stack.Le ((w.L m ++ [ℓ]).take (w.top + 1)) _
    rw [← w.height m, List.take_left']
    · exact Stack.Le.refl _
    · rfl

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐**`□` at a world**: truth at every child. -/
theorem box_iff {Γ : Ctx} (hf : Γ.focus = w.top) (hΓ : Γ.layers.In w.toChain)
    {φ : WFF σ Γ.push 0} : w.Th (.box φ) ↔ ∀ v, w.Child v → v.Th φ := by
  refine ⟨fun h v hv => hv.box hf h, fun h => ?_⟩
  by_contra hn
  have hpush : Γ.push.layers.In (w.childStage (insert ⟨Γ.push, φ.neg⟩ w.S)).chain := by
    obtain ⟨n, hn⟩ := hΓ
    refine ⟨n, ?_⟩
    rw [w.childStage_L]
    exact (Ctx.Le.push (Γ' := w.ctx n) ⟨hf, hn⟩).layers
  obtain ⟨v, hv, hT⟩ := w.child_of_stage (T := insert ⟨Γ.push, φ.neg⟩ w.S) (fun _ h => Or.inr h)
    ⟨fun Δ hb => by
      have hb' := hb.neg_of_bot hpush
      obtain ⟨n, hx, H, hH, hin, p⟩ := w.exists_push_proof hb'
      obtain ⟨m, hm⟩ := hΓ
      have h₁ := w.mono (Nat.le_max_left n m)
      have hN : Γ.Le (w.ctx (max n m)) := ⟨hf, hm.trans (w.mono (Nat.le_max_right n m))⟩
      have hpp := (w.ctx_le (Nat.le_max_left n m)).push.layers
      have hin' : HypsIn H (w.ctx n).push.layers := fun y hy => (hin y hy).trans (by
        rw [w.push_eq]; exact Stack.Le.of_prefix (List.prefix_append _ _))
      have e : Γ.push.focus = (w.ctx (max n m)).push.focus := congrArg (· + 1) hf
      obtain ⟨q⟩ := Proves.eqCtx (Γ := ⟨(w.ctx (max n m)).push.layers, Γ.push.focus,
          e ▸ (w.ctx (max n m)).push.wf⟩) (Γ' := (w.ctx (max n m)).push) e rfl
        ⟨e, Stack.Le.refl _⟩ (Proves.up (x := ⟨Γ.push, φ.neg.neg⟩) hpp hx hin' p)
      have q' : Proof σ (w.ctx (max n m)).push H (.neg (.neg (φ.mono hN.push))) :=
        Proof.cast (WFF.mono_mono φ.neg.neg _ _) q
      have r : Proof σ (w.ctx (max n m)).push H (φ.mono hN.push) :=
        .or_elim (.lem (φ.mono hN.push)) (Proof.hyp List.mem_cons_self)
          (.bot_elim rfl _ (.imp_elim (Proof.lift q') (Proof.hyp List.mem_cons_self)))
      exact hn (Holds.of_mono hN ⟨max n m, Stack.Le.refl _, H, hH, hin.mono h₁,
        ⟨Proof.cast (WFF.mono_self _ _).symm (.box_intro (w.ctx_top _) r)⟩⟩), fun x hx => by
      rcases hx with rfl | hx
      · exact hpush
      · exact w.childStage_inl hx⟩
  exact v.con _ ((Holds.of_mem (hT _ (Or.inl rfl)) (hv.push_in hf hΓ)).map₂ (h v hv)
    (.imp_elim (Proof.hyp List.mem_cons_self)
      (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- ⭐**With D every world has a child.** -/
theorem exists_child (w : World σ) (hD : ModalSys.D = true) : ∃ v, w.Child v := by
  obtain ⟨v, hv, -⟩ := w.child_of_stage (T := w.S) (fun _ h => h) ⟨fun Δ hb => by
    obtain ⟨n, hx, H, hH, hin, ⟨p⟩⟩ := w.exists_push_proof hb
    have hL : (w.ctx n).push.layers = (w.ctx n).extendTop.layers := by
      rw [w.push_eq]; rfl
    refine w.con (w.ctx n) ⟨n, Stack.Le.refl _, H, hH, hin, ⟨Proof.cast (WFF.mono_self _ _).symm
      (.D_open hD (.bot_elim (Γ' := ⟨(w.ctx n).push.layers, Δ.focus,
        Nat.lt_of_lt_of_le Δ.wf hx.length⟩) hL _ p))⟩⟩,
    fun x hx => w.childStage_inl hx⟩
  exact ⟨v, hv⟩

omit [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- The witness `y` is opened at the world's top layer. -/
def Opened (w : World σ) (y : VarSymb) : Prop := ∃ n, (w.L n).isOpened w.top y = true

theorem Opened.later {y : VarSymb} (h : w.Opened y) (n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ (w.L n).isOpened w.top y = true := by
  obtain ⟨n, hn⟩ := h
  exact ⟨max n₀ n, Nat.le_max_left _ _, (w.mono (Nat.le_max_right _ _)).isOpened hn⟩

/-- An opened witness's body is in the language. -/
theorem Opened.openW_le {y : VarSymb} (h : w.Opened y) {Γ : Ctx} (hf : Γ.focus = w.top)
    (hΓ : Γ.layers.In w.toChain) : ∃ n, ∃ _ : Γ.Le (w.ctx n), (Γ.openW y).Le (w.ctx n) := by
  obtain ⟨n₀, hn₀⟩ := hΓ
  obtain ⟨n, hn, ho⟩ := h.later n₀
  have hle : Γ.Le (w.ctx n) := ⟨hf, hn₀.trans (w.mono hn)⟩
  exact ⟨n, hle, (hle.openW y).trans (Ctx.openW_le (Γ := w.ctx n) ho)⟩

/-- ⭐**`◇⁰` at a world**: the witness opened, and the body. -/
theorem optx_iff {Γ : Ctx} (hf : Γ.focus = w.top) (hΓ : Γ.layers.In w.toChain) {y : VarSymb}
    {hy : ∃ X, Γ.wit y = some X} {φ : WFF σ (Γ.openW y) 0} :
    w.Th (.optx y hy φ) ↔ w.Opened y ∧ w.Th φ := by
  constructor
  · intro h
    have ho : w.Opened y := w.opens hy φ hf h
    obtain ⟨n₀, hn₀⟩ := hΓ
    obtain ⟨n, hn, ho'⟩ := ho.later n₀
    have hle : Γ.Le (w.ctx n) := ⟨hf, hn₀.trans (w.mono hn)⟩
    have hle' := (hle.openW y).trans (Ctx.openW_le (Γ := w.ctx n) ho')
    refine ⟨ho, Holds.of_mono hle' ?_⟩
    exact (h.mono hle (w.ctx_in n)).map
      (Proof.optxOut hle (z := y) (hz := hy) ho' hle' (Proof.hyp List.mem_cons_self))
  · rintro ⟨ho, h⟩
    obtain ⟨n₀, hn₀⟩ := hΓ
    obtain ⟨n, hn, ho'⟩ := ho.later n₀
    have hle : Γ.Le (w.ctx n) := ⟨hf, hn₀.trans (w.mono hn)⟩
    have hle' := (hle.openW y).trans (Ctx.openW_le (Γ := w.ctx n) ho')
    refine Holds.of_mono hle ?_
    exact (h.mono hle' (w.ctx_in n)).map
      (Proof.optxIn hle hy ho' hle' (Proof.hyp List.mem_cons_self))

/-- The parent's language, below a child's. -/
theorem Child.down_in (h : w.Child v) {Γ : Ctx} (hf : Γ.focus = v.top)
    (hΓ : Γ.layers.In v.toChain) : Γ.down.trunc.layers.In w.toChain := by
  obtain ⟨n, hn⟩ := hΓ
  obtain ⟨m, hm⟩ := h.down n
  refine ⟨m, Stack.Le.trans ?_ hm⟩
  change Stack.Le (Γ.layers.take (Γ.focus - 1 + 1)) _
  rw [hf, h.top]
  exact hn.take _

/-- ⭐**`⇑` at a child**: truth at the parent. -/
theorem Child.up_iff (h : w.Child v) {Γ : Ctx} (hf : Γ.focus = v.top)
    (hΓ : Γ.layers.In v.toChain) (hh : 0 < Γ.focus) {ψ : WFF σ Γ.down 0} :
    v.Th (.up hh ψ) ↔ w.Th (WFF.restrict ψ) := by
  have hin := h.down_in hf hΓ
  have hfw : Γ.down.trunc.focus = w.top := by
    change Γ.focus - 1 = w.top
    rw [hf, h.top]; omega
  have key : ∀ χ : WFF σ Γ.down 0, w.Th (WFF.restrict χ) → v.Th χ := fun χ hχ => by
    have := (h.holds hχ).mono Γ.down.trunc_le (by exact hΓ)
    rwa [WFF.restrict_mono] at this
  constructor
  · intro hu
    by_contra hn
    have hn' : v.Th ψ.neg := key ψ.neg ((neg_iff hfw hin).mpr hn)
    have hψ : v.Th ψ := Holds.cut (H := [⟨Γ, .up hh ψ⟩]) (Γ := Γ.down) hΓ
      (fun _ hx => by rw [List.mem_singleton.mp hx]; exact Stack.Le.refl _)
      (fun _ hx => by rwa [List.mem_singleton.mp hx]) (.up_elim hh (Proof.hyp List.mem_cons_self))
    exact v.con _ (hn'.map₂ hψ (.imp_elim (Proof.hyp List.mem_cons_self)
      (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
  · intro hψ
    exact Holds.cut (H := [⟨Γ.down, ψ⟩]) hΓ
      (fun _ hx => by rw [List.mem_singleton.mp hx]; exact Stack.Le.refl _)
      (fun _ hx => by rw [List.mem_singleton.mp hx]; exact key ψ hψ)
      (.up_intro hh (Proof.hyp List.mem_cons_self))

end World

end V13
