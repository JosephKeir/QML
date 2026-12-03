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

/-! ### Building a child -/

/-- The base for `w`'s children: `w`'s language, and one new layer. -/
def base (w : World σ) : Base where
  k := w.top + 1
  P := w.L
  len := w.height
  step := w.step
  m := 1
  pos := Nat.one_pos

theorem push_eq (w : World σ) (n : ℕ) : (w.ctx n).push.layers = w.L n ++ [Layer.empty] := by
  rw [Ctx.push_layers]
  change (w.L n).take (w.top + 1) ++ _ = _
  rw [← w.height n, List.take_length]

/-- The first stage of a child: `w`'s formulas and more. -/
def childStage (w : World σ) (T : Set (Hyp σ)) : Stage w.base σ where
  N := 0
  M := [Layer.empty]
  hM := rfl
  T := T
  wf n _ := by
    have h := (w.ctx_wf n).push
    unfold Ctx.Wf at h
    rw [w.push_eq] at h
    exact h

theorem within_childStage (w : World σ) (T : Set (Hyp σ)) :
    w.toChain.Within (w.childStage T).chain := fun n =>
  ⟨n, (w.mono (show n ≤ 0 + n by omega)).trans (Stack.Le.of_prefix (List.prefix_append _ _))⟩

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

/-- The set is `w`'s formulas and finitely many more. -/
def Finite (w : World σ) (T : Set (Hyp σ)) : Prop :=
  ∃ F : List (Hyp σ), (∀ x ∈ F, x ∈ T) ∧ ∀ x ∈ T, x ∈ w.S ∨ x ∈ F

theorem Finite.insert {T : Set (Hyp σ)} (h : w.Finite T) (x : Hyp σ) :
    w.Finite (insert x T) := by
  obtain ⟨F, h₁, h₂⟩ := h
  refine ⟨x :: F, fun y hy => ?_, fun y hy => ?_⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr (h₁ y hy)
  · rcases hy with rfl | hy
    · exact Or.inr List.mem_cons_self
    · exact (h₂ y hy).imp_right fun h => List.mem_cons_of_mem _ h

theorem Finite.self (w : World σ) : w.Finite w.S :=
  ⟨[], fun _ h => (by cases h), fun _ h => Or.inl h⟩

/-- A stage on the way to a child: a built layer, and finitely many formulas more than `w`'s. -/
structure Partial (w : World σ) (s : Stage w.base σ) : Prop where
  layer : ∃ ℓ : Layer, s.M = [ℓ] ∧ ℓ.Built (w.L s.N)
  sub : ∀ x ∈ w.S, x ∈ s.T
  fin : w.Finite s.T

theorem Partial.later {s : Stage w.base σ} (hs : w.Partial s) {N : ℕ} (h : s.N ≤ N) :
    w.Partial (s.later N h) :=
  ⟨hs.layer.imp fun _ hℓ => ⟨hℓ.1, hℓ.2.mono (w.mono h) (by rw [w.height, w.height])⟩, hs.sub,
    hs.fin⟩

theorem Partial.add {s : Stage w.base σ} (hs : w.Partial s) (x : Hyp σ) : w.Partial (s.add x) :=
  ⟨hs.layer, fun x hx => Or.inr (hs.sub x hx), hs.fin.insert _⟩

theorem focus_eq (w : World σ) {f : ℕ} (hk : w.base.k ≤ f) (hf : f < w.base.k + w.base.m) :
    f = w.top + 1 :=
  Nat.le_antisymm (Nat.le_of_lt_succ hf) hk

theorem modL_one (w : World σ) {s : Stage w.base σ} {ℓ : Layer} (hM : s.M = [ℓ]) (g : Layer → Layer)
    {f : ℕ} (hf : f = w.top + 1) : s.modL g f = [g ℓ] := by
  unfold Stage.modL
  rw [hM, hf]
  change Stack.modifyAt g [ℓ] (w.top + 1 - (w.top + 1)) = _
  rw [Nat.sub_self]
  rfl

/-- ⭐**What a strong law asks of `w` for a child being built, `w` has** (`World.sat`). -/
theorem Partial.low {s : Stage w.base σ} (h : w.Partial s) (hs : s.Good) {T U : VarType}
    (c : Cover 1 T U) {Γ : Ctx} (n : Term σ Γ U) (hΓf : Γ.focus = w.top + 1)
    (hΓ : Γ.layers.In s.chain) :
    ∃ s' : Stage w.base σ, s.Ext s' ∧ s'.Good ∧ w.Partial s' ∧ s'.Covered c n := by
  obtain ⟨⟨ℓ, hM, hℓ⟩, hsub, F, hF₁, hF₂⟩ := id h
  obtain ⟨i, hi⟩ := hΓ
  obtain ⟨i', hii, hFin⟩ := s.chain.exists_stage F (fun x hx => hs.inl x (hF₁ x hx)) i
  have eL : ∀ j, s.chain.L j = w.L (s.N + j) ++ [ℓ] := fun j => by
    change w.L (s.N + j) ++ s.M = _; rw [hM]
  have eN : ∀ {N}, s.N ≤ N → s.chain.L (N - s.N) = w.L N ++ [ℓ] := fun h => by
    rw [eL, Nat.add_sub_cancel' h]
  have hF : HypsIn F (w.L (s.N + i') ++ [ℓ]) := by rwa [← eL]
  have hΓN : Γ.Le (Ctx.ontop (w.L (s.N + i')) ℓ) :=
    ⟨hΓf.trans (w.height _).symm, (hi.trans (s.chain.mono hii)).trans (by
      rw [eL]; exact Stack.Le.refl _)⟩
  have hℓ' := hℓ.mono (w.mono (Nat.le_add_right s.N i')) (by rw [w.height, w.height])
  rcases w.sat c (s.N + i') hℓ' F hF (Term.mono hΓN n) with ⟨m, hm, H, hH, hHin, p⟩ |
    ⟨m, hm, o, ho, hol, hno⟩
  · -- the stage would be inconsistent
    have hsm : s.N ≤ m := (Nat.le_add_right _ _).trans hm
    have hle : (Ctx.ontop (w.L m) ℓ).layers.Le (s.chain.L (m - s.N)) := by
      rw [eN hsm]; exact Stack.Le.refl _
    refine False.elim (hs.con (Ctx.ontop (w.L m) ℓ) ⟨m - s.N, hle, H ++ F, fun y hy => ?_,
      fun y hy => ?_, Proves.eqCtx (Γ := Ctx.ontop (w.L m) ℓ) (Γ' := ⟨s.chain.L (m - s.N), _, _⟩)
        (φ := .bot) rfl (eN hsm).symm ⟨rfl, hle⟩ p⟩)
    · exact (List.mem_append.mp hy).elim (fun h => hsub y (hH y h)) (hF₁ y)
    · rcases List.mem_append.mp hy with hy | hy
      · exact ((hHin y hy).trans (Stack.Le.of_prefix (List.prefix_append _ _))).trans hle
      · exact (hFin y hy).trans (s.chain.mono (by omega))
  · -- the term comes from `o`
    have hsm : s.N ≤ m := (Nat.le_add_right _ _).trans hm
    let s₁ := s.later m hsm
    have eL₁ : ∀ j, s₁.chain.L j = w.L (m + j) ++ [ℓ] := fun j => by
      change w.L (m + j) ++ s.M = _; rw [hM]
    have hf : Γ.focus < w.base.k + w.base.m := hΓf ▸ Nat.lt_succ_self _
    let X := s₁.at_ Γ.focus hf 0
    have hNX : (Ctx.ontop (w.L (s.N + i')) ℓ).Le X :=
      ⟨hΓN.focus.symm, by
        change Stack.Le _ (s₁.chain.L 0)
        rw [eL₁]
        exact (Ctx.ontop_le (w.mono hm) (by rw [w.height, w.height]) (Layer.Le.refl ℓ)).layers⟩
    have hoX : X.layers.ref o = some T := by
      change (s₁.chain.L 0).ref o = _
      rw [eL₁]
      exact (Stack.Le.of_prefix (List.prefix_append _ _)).ref o ho
    have hlX : o.layer + 1 = X.focus := (congrArg (· + 1) hol).trans hΓf.symm
    let x : Hyp σ := ⟨X, c.says o hoX hlX (Term.mono (hΓN.trans hNX) n)⟩
    have hx : x.1.layers.In s₁.chain := ⟨0, Stack.Le.refl _⟩
    have h₁ := hs.later m hsm
    have he : s.Ext (s₁.add x) := ⟨hsm, Stack.Le.refl _, fun _ h => Or.inr h⟩
    refine ⟨s₁.add x, he, ⟨fun Δ hb => ?_, fun y hy => ?_⟩, (h.later hsm).add x,
      hf, hΓN.trans hNX, o, hoX, hlX, Or.inl rfl⟩
    · obtain ⟨j, hj, G, hG, hGin, ⟨p⟩⟩ := Holds.neg_of_bot (c := s₁.chain) (S := s₁.T) hx hb
      classical
      obtain ⟨m', hm', hin'⟩ := w.toChain.exists_stage (G.filter fun y => y ∈ w.S)
        (fun y hy => w.inl y (of_decide_eq_true (List.mem_filter.mp hy).2)) (m + j)
      have hXY : X.Le (Ctx.ontop (w.L m') ℓ) := ⟨hΓf.trans (w.height _).symm, by
        change Stack.Le (s₁.chain.L 0) _
        rw [eL₁]
        exact (Ctx.ontop_le (w.mono (by omega)) (by rw [w.height, w.height])
          (Layer.Le.refl ℓ)).layers⟩
      have hjY : (⟨s₁.chain.L j, X.focus, Nat.lt_of_lt_of_le X.wf hj.length⟩ : Ctx).Le
          (Ctx.ontop (w.L m') ℓ) := ⟨hΓf.trans (w.height _).symm, by
        change Stack.Le (s₁.chain.L j) _
        rw [eL₁]
        exact (Ctx.ontop_le (w.mono hm') (by rw [w.height, w.height]) (Layer.Le.refl ℓ)).layers⟩
      refine hno m' (by omega) (G.filter fun y => y ∈ w.S)
        (fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2) hin'
        (hXY.layers.ref o hoX) (hlX.trans hXY.focus)
        (Ctx.ontop_le (w.mono (by omega)) (by rw [w.height, w.height]) (Layer.Le.refl ℓ))
        ⟨Proof.cast ?_ (Proof.addHyps (Proof.weakTo hjY hGin p) fun y hy => ?_)⟩
      · refine (WFF.mono_mono _ _ _).trans ?_
        change WFF.neg (WFF.mono _ (c.says o hoX hlX (Term.mono (hΓN.trans hNX) n))) = _
        rw [c.says_mono hXY o hoX hlX _ (hXY.layers.ref o hoX) (hlX.trans hXY.focus),
          Term.mono_mono, Term.mono_mono]
      · by_cases hyw : y ∈ w.S
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hy, decide_eq_true hyw⟩)
        · exact List.mem_append_right _ ((hF₂ y (hG y hy)).resolve_left hyw)
    · rcases hy with rfl | hy
      · exact hx
      · exact h₁.inl y hy

/-- ⭐**What every stage on the way to a child keeps.** -/
def childInv (w : World σ) : Inv w.base σ where
  ok := w.Partial
  later _ h hs := hs.later h
  add _ hs := hs.add _
  named hk hf T z _ hs := by
    obtain ⟨ℓ, hM, hℓ⟩ := hs.layer
    exact ⟨⟨_, w.modL_one hM _ (w.focus_eq hk hf), hℓ.decl T⟩,
      fun x hx => Or.inr (hs.sub x hx), hs.fin.insert z⟩
  opn {s f} hk hf y hy z _ hs := by
    obtain ⟨ℓ, hM, hℓ⟩ := hs.layer
    refine ⟨⟨_, w.modL_one hM _ (w.focus_eq hk hf), hℓ.opn (hy.imp fun X hX => ?_)⟩,
      fun x hx => Or.inr (hs.sub x hx), hs.fin.insert z⟩
    have e : s.at_ f hf 0 = Ctx.ontop (w.L s.N) ℓ := Ctx.eq_of (by
      change w.L (s.N + 0) ++ s.M = _; rw [hM]; rfl) ((w.focus_eq hk hf).trans (w.height _).symm)
    rwa [e] at hX
  low hs hg d T U c Γ n hk hf hd hl hΓ := by
    have hΓf := w.focus_eq hk hf
    obtain rfl : d = 1 := Nat.le_antisymm c.le_one (by
      change Γ.focus - d < w.top + 1 at hl; omega)
    exact hs.low hg c n hΓf hΓ

theorem childStage_partial {T : Set (Hyp σ)} (hT : ∀ x ∈ w.S, x ∈ T) (hF : w.Finite T) :
    w.Partial (w.childStage T) := ⟨⟨_, rfl, .empty⟩, hT, hF⟩

theorem child_of_stage [Countable σ.FuncSyms] [Countable σ.RelSyms] (w : World σ)
    {T : Set (Hyp σ)} (hT : ∀ x ∈ w.S, x ∈ T) (hF : w.Finite T) (hs : (w.childStage T).Good) :
    ∃ v : World σ, w.Child v ∧ ∀ x ∈ T, x ∈ v.S := by
  obtain ⟨c, S, v, hL, hlen, hin, hTS, hSin, hv⟩ :=
    exists_worlds w.childInv _ hs (childStage_partial hT hF)
  obtain ⟨htop, hvL, hvS⟩ := hv (w.top + 1) (Nat.le_refl _) (Nat.lt_succ_self _)
  generalize v (w.top + 1) (Nat.le_refl _) (Nat.lt_succ_self _) = v at htop hvL hvS
  have hvc : ∀ n, v.L n = c.L n := fun n => by
    rw [hvL, ← show (c.L n).length = w.top + 1 + 1 from hlen n, List.take_length]
  have hcv : ∀ {L : Stack}, L.In c → L.In v.toChain := fun ⟨n, hn⟩ => ⟨n, by rwa [hvc]⟩
  have hTv : ∀ x ∈ T, x ∈ v.S := fun x hx => (hvS x).mpr ⟨hTS x hx, hcv (hSin x (hTS x hx))⟩
  refine ⟨v, ⟨htop, fun n => ?_, fun n => ?_, fun x hx => hTv x (hT x hx)⟩, hTv⟩
  · obtain ⟨m, hm⟩ := w.within_childStage T n
    obtain ⟨m', hm'⟩ := hin m
    exact hcv ⟨m', hm.trans hm'⟩
  · obtain ⟨m, M, e⟩ := hL n
    refine ⟨m, ?_⟩
    rw [hvc, e]
    change Stack.Le ((w.L m ++ M).take (w.top + 1)) _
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
    (.insert (.self w) _) ⟨fun Δ hb => by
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
  obtain ⟨v, hv, -⟩ := w.child_of_stage (T := w.S) (fun _ h => h) (.self w) ⟨fun Δ hb => by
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
