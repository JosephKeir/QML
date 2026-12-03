import QML.QML_v13_SatAgree

/-!
# QML v13 — fitting environments, and the types of values

* The formers' environments fit the formers' stacks: `□`'s push (`Env.Fits.push`), an
  opening (`Env.Fits.openAt`), a fresh root (`Env.Fits.addEntry`), a slot (`Env.Fits.bindAt`),
  and D's fresh layer (`Env.Fits.extendTop`).
* A value has the term's type at the focus's world (`Term.interp_some`), and in a model proper
  every term has one (`Term.interp_typed`).
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

theorem Frame.exists_obj_of_eq {F : Frame.{u} σ} {T : VarType} {w w' : F.W} (hw : w = w')
    (x : F.Dom T w) : ∃ x' : F.Dom T w', (⟨w, T, x⟩ : F.Obj) = ⟨w', T, x'⟩ := by
  subst hw
  exact ⟨x, rfl⟩

theorem Frame.Obj.mk_inj {F : Frame.{u} σ} {w : F.W} {T : VarType} {a b : F.Dom T w}
    (h : (⟨w, T, a⟩ : F.Obj) = ⟨w, T, b⟩) : a = b := by
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
  exact h

/-- ⭐A necessary object with the given values is the value. -/
theorem Model.boxVal_eq {A : VarType} {w : M.frame.W} {I : M.frame.W → Option M.frame.Obj}
    (n : M.frame.Nec A w) (h : ∀ v (hv : M.frame.R w v), I v = some ⟨v, A, M.necEval n v hv⟩) :
    M.boxVal A w I = some ⟨w, .VTypeBox A, n⟩ := by
  have hex : ∃ n : M.frame.Nec A w, ∀ v (hv : M.frame.R w v),
      I v = some ⟨v, A, M.necEval n v hv⟩ := ⟨n, h⟩
  unfold Model.boxVal
  rw [dif_pos hex, show hex.choose = n from M.nec_inj fun v hv =>
    Frame.Obj.mk_inj (Option.some.inj ((hex.choose_spec v hv).symm.trans (h v hv)))]

/-- ⭐A possible object with the given extent and contents is the value. -/
theorem Model.diaVal_eq {A : VarType} {w : M.frame.W} {E : M.frame.W → Prop}
    {I : M.frame.W → Option M.frame.Obj} (q : M.frame.Pos A w)
    (he : ∀ v, M.posExt q v ↔ M.frame.R w v ∧ E v)
    (h : ∀ v (hv : M.posExt q v), I v = some ⟨v, A, M.posVal q v hv⟩) :
    M.diaVal A w E I = some ⟨w, .VTypeDia A, q⟩ := by
  have hex : ∃ q : M.frame.Pos A w, (∀ v, M.posExt q v ↔ M.frame.R w v ∧ E v) ∧
      ∀ v (hv : M.posExt q v), I v = some ⟨v, A, M.posVal q v hv⟩ := ⟨q, he, h⟩
  unfold Model.diaVal
  rw [dif_pos hex, show hex.choose = q from M.pos_inj
    (fun v => (hex.choose_spec.1 v).trans (he v).symm) fun v hp hq =>
      Frame.Obj.mk_inj (Option.some.inj ((hex.choose_spec.2 v hp).symm.trans (h v hq)))]

theorem Model.diaVal_some {A : VarType} {w : M.frame.W} {E : M.frame.W → Prop}
    {I : M.frame.W → Option M.frame.Obj} {o : M.frame.Obj} (h : M.diaVal A w E I = some o) :
    ∃ q : M.frame.Pos A w, o = ⟨w, .VTypeDia A, q⟩ ∧
      (∀ v, M.posExt q v ↔ M.frame.R w v ∧ E v) ∧
      ∀ v (hv : M.posExt q v), I v = some ⟨v, A, M.posVal q v hv⟩ := by
  unfold Model.diaVal at h
  split_ifs at h with hc
  cases h
  exact ⟨hc.choose, rfl, hc.choose_spec.1, hc.choose_spec.2⟩

/-! ## Objects along environment changes -/

/-- ⭐**A computed object reads no layer above its own**: the push keeps it. -/
theorem Env.get_push_of_some {η : Env M} {f : ℕ} (v : M.frame.W) :
    ∀ {y : VarSymb} {o : M.frame.Obj}, η.get y = some o → y.layer ≤ f →
      (η.push f v).get y = some o
  | .root r, o, h, hl => by
      have hl' : r.layer ≤ f := by simp only [VarSymb.layer] at hl; omega
      simp only [Env.get_root, Env.push, if_pos hl'] at h ⊢
      exact h
  | .step u s, o, h, hl => by
      rw [Env.get_step] at h ⊢
      cases hu : η.get u with
      | none => rw [hu] at h; cases h
      | some o₀ =>
          rw [hu, Option.bind_some] at h
          rw [VarSymb.layer_step] at hl
          rw [Env.get_push_of_some v hu (by omega), Option.bind_some]
          have hw : (η.push f v).world (VarSymb.step u s).layer =
              η.world (VarSymb.step u s).layer := by
            simp only [Env.push]
            rw [if_pos (by rw [VarSymb.layer_step]; omega)]
          rw [hw]
          exact h

/-- Setting a root changes nothing at an address on another root. -/
theorem Env.get_set_ne {η : Env M} {r : Root} {o : M.frame.Obj} :
    ∀ {y : VarSymb}, y.rt ≠ r → (η.set r o).get y = η.get y
  | .root r', h => by
      have h' : r' ≠ r := h
      simp only [Env.get_root, Env.set, if_neg h']
  | .step u s, h => by
      rw [Env.get_step, Env.get_step, Env.get_set_ne (y := u) h]
      rfl

/-! ## Typed roots -/

/-- The next free root of the focus is no root of the context. -/
theorem Ctx.nextName_fresh (Γ : Ctx) {U : VarType} :
    Γ.layers.decl ⟨Γ.focus, .free Γ.nextName⟩ ≠ some U ∧
      Γ.layers.wit (.root ⟨Γ.focus, .free Γ.nextName⟩) ≠ some U := by
  have hn : (Γ.layers[Γ.focus]'Γ.wf).entries[Γ.nextName]? = none :=
    List.getElem?_eq_none (le_refl _)
  constructor
  · simp only [Stack.decl, List.getElem?_eq_getElem Γ.wf, hn]
    exact fun h => by cases h
  · simp only [Stack.wit, List.getElem?_eq_getElem Γ.wf, hn]
    exact fun h => by cases h

theorem Ctx.addEntry_getElem? (Γ : Ctx) (e : Entry) (i : ℕ) :
    (Γ.addEntry e).layers[i]? =
      if i = Γ.focus then Γ.layers[i]?.map fun ℓ => { ℓ with entries := ℓ.entries ++ [e] }
      else Γ.layers[i]? := by
  rw [Ctx.addEntry_layers, Stack.getElem?_modifyAt]

/-- Adding an entry changes no other root's declaration. -/
theorem Ctx.decl_addEntry_ne (Γ : Ctx) (T : VarType) {r : Root}
    (hr : r ≠ ⟨Γ.focus, .free Γ.nextName⟩) :
    (Γ.addEntry (.decl T)).layers.decl r = Γ.layers.decl r := by
  obtain ⟨i, n | d⟩ := r
  · simp only [Stack.decl, Ctx.addEntry_getElem?]
    split_ifs with hi
    · subst hi
      rw [List.getElem?_eq_getElem Γ.wf]
      simp only [Option.map_some]
      have hn : n ≠ Γ.nextName := fun h => hr (by rw [h])
      by_cases hlt : n < (Γ.layers[Γ.focus]'Γ.wf).entries.length
      · rw [List.getElem?_append_left hlt]
      · have hnl : Γ.nextName = (Γ.layers[Γ.focus]'Γ.wf).entries.length := rfl
        rw [List.getElem?_append_right (by omega),
          List.getElem?_eq_none (l := [Entry.decl T]) (by simp only [List.length_singleton]; omega),
          List.getElem?_eq_none (l := (Γ.layers[Γ.focus]'Γ.wf).entries) (by omega)]
    · rfl
  · simp only [Stack.decl, Ctx.addEntry_getElem?]
    split_ifs with hi
    · subst hi
      rw [List.getElem?_eq_getElem Γ.wf]
      rfl
    · rfl

theorem Ctx.wit_root_addEntry_ne (Γ : Ctx) (T : VarType) {r : Root}
    (hr : r ≠ ⟨Γ.focus, .free Γ.nextName⟩) :
    (Γ.addEntry (.decl T)).layers.wit (.root r) = Γ.layers.wit (.root r) := by
  obtain ⟨i, n | d⟩ := r
  · simp only [Stack.wit, Ctx.addEntry_getElem?]
    split_ifs with hi
    · subst hi
      rw [List.getElem?_eq_getElem Γ.wf]
      simp only [Option.map_some]
      have hn : n ≠ Γ.nextName := fun h => hr (by rw [h])
      by_cases hlt : n < (Γ.layers[Γ.focus]'Γ.wf).entries.length
      · rw [List.getElem?_append_left hlt]
      · have hnl : Γ.nextName = (Γ.layers[Γ.focus]'Γ.wf).entries.length := rfl
        rw [List.getElem?_append_right (by omega),
          List.getElem?_eq_none (l := [Entry.decl T]) (by simp only [List.length_singleton]; omega),
          List.getElem?_eq_none (l := (Γ.layers[Γ.focus]'Γ.wf).entries) (by omega)]
    · rfl
  · rfl

theorem Ctx.wit_root_addEntry_self (Γ : Ctx) (T : VarType) :
    (Γ.addEntry (.decl T)).layers.wit (.root ⟨Γ.focus, .free Γ.nextName⟩) = none := by
  simp only [Stack.wit, Ctx.addEntry_getElem?, if_true, List.getElem?_eq_getElem Γ.wf,
    Option.map_some, Ctx.nextName, List.getElem?_concat_length]

/-! ## Fitting the formers' stacks -/

namespace Env.Fits

variable {η : Env M}

/-- ⭐**`□`'s environment fits `□`'s stack.** -/
theorem push {L : Stack} (h : η.Fits L) {f : ℕ} (hf : f < L.length) {v : M.frame.W}
    (hv : M.frame.R (η.world f) v) : (η.push f v).Fits (L.take (f + 1) ++ [Layer.empty]) := by
  have hw : ∀ i, i ≤ f → (η.push f v).world i = η.world i := fun i hi => by
    simp only [Env.push, if_pos hi]
  refine ⟨fun k hk => ?_, fun r T hd => ?_, fun r X hX o ho => ?_, fun y ho => ?_⟩
  · simp only [List.length_append, List.length_take, List.length_singleton] at hk
    rw [hw k (by omega)]
    by_cases hk' : k + 1 ≤ f
    · rw [hw _ hk']
      exact h.rel k (by omega)
    · have : k = f := by omega
      subst this
      simp only [Env.push, if_neg hk']
      exact hv
  · obtain ⟨hl, hd⟩ := Stack.decl_push hf hd
    obtain ⟨x, hx⟩ := h.decl r T hd
    obtain ⟨x', hx'⟩ := Frame.exists_obj_of_eq (hw _ hl).symm x
    refine ⟨x', ?_⟩
    change (if r.layer ≤ f then η.root r else none) = _
    rw [if_pos hl, hx, hx']
  · obtain ⟨hl, hX⟩ := Stack.wit_root_push hf hX
    simp only [Env.push, if_pos hl] at ho
    obtain ⟨x, rfl⟩ := h.wroot r X hX o ho
    exact Frame.exists_obj_of_eq (hw _ hl).symm x
  · obtain ⟨hm, ho⟩ := Stack.isOpened_push hf ho
    obtain ⟨o, hy⟩ := Option.isSome_iff_exists.mp (h.opened y ho)
    rw [Env.get_push_of_some v hy hm]
    rfl

/-- D's fresh layer: `□`'s push at the top. -/
theorem extendTop {L : Stack} (h : η.Fits L) {f : ℕ} (hf : f + 1 = L.length) {v : M.frame.W}
    (hv : M.frame.R (η.world f) v) : (η.push f v).Fits (L ++ [Layer.empty]) := by
  have := h.push (f := f) (by omega) hv
  rwa [List.take_of_length_le (by omega)] at this

/-- An opening of a present witness keeps the fit. -/
theorem openAt {L : Stack} (h : η.Fits L) {y : VarSymb} (hy : (η.get y).isSome) (j : ℕ) :
    η.Fits (L.openAt j y) := by
  refine ⟨fun k hk => h.rel k (by rwa [Stack.length_openAt] at hk), fun r T hd => ?_,
    fun r X hX => ?_, fun y' ho => ?_⟩
  · rw [Stack.decl_openAt] at hd; exact h.decl r T hd
  · rw [Stack.wit_root_openAt] at hX; exact h.wroot r X hX
  · rcases Stack.isOpened_openAt ho with ⟨-, rfl⟩ | ho
    · exact hy
    · exact h.opened y' ho

/-- ⭐**A fresh root with an object of its type keeps the fit.** -/
theorem addEntry {Γ : Ctx} (h : η.Fits Γ.layers) (ho : Γ.layers.OpenOk) {T : VarType}
    (x : M.frame.Dom T (η.world Γ.focus)) :
    (η.set ⟨Γ.focus, .free Γ.nextName⟩ ⟨_, T, x⟩).Fits (Γ.addEntry (.decl T)).layers := by
  set r₀ : Root := ⟨Γ.focus, .free Γ.nextName⟩
  have hne : ∀ {y : VarSymb} {X : VarType}, Γ.layers.wit y = some X → y.rt ≠ r₀ := by
    intro y X hy he
    obtain ⟨U, hU⟩ := Stack.wit_rt hy
    rw [he] at hU
    rcases hU with hU | hU
    · exact (Γ.nextName_fresh).1 hU
    · exact (Γ.nextName_fresh).2 hU
  refine ⟨fun k hk => h.rel k (by rwa [Ctx.addEntry_layers, Stack.length_modifyAt] at hk),
    fun r U hd => ?_, fun r X hX o hr => ?_, fun y hy => ?_⟩
  · by_cases hr : r = r₀
    · subst hr
      rw [Γ.decl_addEntry T] at hd
      cases hd
      exact ⟨x, by simp only [Env.set, if_true]; rfl⟩
    · rw [Γ.decl_addEntry_ne T hr] at hd
      simp only [Env.set, if_neg hr]
      exact h.decl r U hd
  · by_cases hr' : r = r₀
    · subst hr'
      rw [Γ.wit_root_addEntry_self T] at hX
      cases hX
    · rw [Γ.wit_root_addEntry_ne T hr'] at hX
      simp only [Env.set, if_neg hr'] at hr
      exact h.wroot r X hX o hr
  · rw [Ctx.addEntry_layers,
      Stack.isOpened_modifyAt (f := fun ℓ => { ℓ with entries := ℓ.entries ++ [Entry.decl T] })
        (fun _ => rfl)] at hy
    obtain ⟨X, hX⟩ := ho y hy
    rw [Env.get_set_ne (hne hX)]
    exact h.opened y hy

/-- A fresh slot with an object of its type keeps the fit. -/
theorem bindAt {L : Stack} (h : η.Fits L) (ho : L.OpenOk) {d : ℕ} (hs : L.BndBelow d) (j : ℕ)
    {T : VarType} (x : M.frame.Dom T (η.world j)) :
    (η.set ⟨j, .bnd d⟩ ⟨_, T, x⟩).Fits (L.bindAt j d T) := by
  refine ⟨fun k hk => h.rel k (by rwa [Stack.length_bindAt] at hk), fun r U hd => ?_,
    fun r X hX o hr => ?_, fun y hy => ?_⟩
  · by_cases hr : r = ⟨j, .bnd d⟩
    · subst hr
      by_cases hj : j < L.length
      · rw [Stack.decl_bindAt_self hj] at hd
        cases hd
        exact ⟨x, by simp only [Env.set, if_true]⟩
      · exfalso
        simp only [Stack.decl, Stack.bindAt, Stack.getElem?_modifyAt, if_true,
          List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.map_none, Option.bind_none] at hd
        cases hd
    · rw [Stack.decl_bindAt_ne hr] at hd
      simp only [Env.set, if_neg hr]
      exact h.decl r U hd
  · rw [Stack.wit_root_bindAt] at hX
    have hr' : r ≠ ⟨j, .bnd d⟩ := by rintro rfl; simp [Stack.wit] at hX
    simp only [Env.set, if_neg hr'] at hr
    exact h.wroot r X hX o hr
  · rw [Stack.isOpened_bindAt] at hy
    obtain ⟨X, hX⟩ := ho y hy
    have hne : y.rt ≠ ⟨j, .bnd d⟩ := fun he => absurd (hs.lt_of_wit hX he) (lt_irrefl d)
    rw [Env.get_set_ne hne]
    exact h.opened y hy

/-- A fitting environment fits every included stack. -/
theorem anti {L L' : Stack} (h : η.Fits L') (hle : L.Le L') : η.Fits L :=
  ⟨fun k hk => h.rel k (lt_of_lt_of_le hk hle.length),
    fun r T hd => h.decl r T (hle.decl hd),
    fun r X hX => h.wroot r X (hle.wit _ hX),
    fun y hy => h.opened y (hle.isOpened hy)⟩

end Env.Fits

/-! ## The types of values -/

mutual
  theorem Func.interp_some {η : Env M} {Γ : Ctx} :
      {n : ℕ} → (g : Func σ Γ n) → ∀ {G : M.frame.FObj n}, Func.interp η g = some G →
        G.1 = η.world Γ.focus
    | _, .F f, G, h => by simp only [Func.interp, Option.some.injEq] at h; rw [← h]
    | _, .eval g t, G, h => by
        simp only [Func.interp] at h
        cases hg : Func.interp η g with
        | none => rw [hg] at h; cases h
        | some G₀ =>
            rw [hg, Option.bind_some] at h
            obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
            exact Func.interp_some g hg

  /-- ⭐**A value has the term's type at the focus's world.** -/
  theorem Term.interp_some {η : Env M} {Γ : Ctx} (hη : η.Fits Γ.layers) :
      {T : VarType} → (t : Term σ Γ T) → ∀ {o : M.frame.Obj}, Term.interp η t = some o →
        o.1 = η.world Γ.focus ∧ o.2.1 = T
    | _, .var v hv, o, h => by
        obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp hv
        obtain ⟨x, hx⟩ := ((hη.get v).1 _ hr)
        change η.get v = some o at h
        rw [hx] at h
        cases h
        refine ⟨?_, rfl⟩
        change η.world v.layer = η.world Γ.focus
        rw [hl]
    | _, .func f, o, h => by
        simp only [Term.interp] at h
        obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨Func.interp_some f hG, rfl⟩
    | _, .unit, o, h => by
        simp only [Term.interp, Option.some.injEq] at h
        rw [← h]
        exact ⟨rfl, rfl⟩
    | _, .pair s t, o, h => by
        simp only [Term.interp] at h
        cases hs : Term.interp η s with
        | none => rw [hs] at h; cases h
        | some o₁ =>
            rw [hs, Option.bind_some] at h
            cases ht : Term.interp η t with
            | none => rw [ht] at h; cases h
            | some o₂ =>
                rw [ht, Option.bind_some] at h
                obtain ⟨h1, h2⟩ := Term.interp_some hη s hs
                obtain ⟨-, h4⟩ := Term.interp_some hη t ht
                simp only [Frame.Obj.pair] at h
                obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp h
                refine ⟨h1, ?_⟩
                change VarType.VTypeProd o₁.2.1 o₂.2.1 = _
                rw [h2, h4]
    | _, .boxtm t, o, h => by
        simp only [Term.interp, Model.boxVal] at h
        split_ifs at h
        cases h
        exact ⟨rfl, rfl⟩
    | _, .diatm x hx t, o, h => by
        simp only [Term.interp, Model.diaVal] at h
        split_ifs at h
        cases h
        exact ⟨rfl, rfl⟩
end

/-- ⭐**In a model proper, every term has a value of its type** at the focus's world. -/
theorem Term.interp_typed (hM : M.Full) {η : Env M} {Γ : Ctx}
    (hη : η.Fits Γ.layers) {T : VarType} (t : Term σ Γ T) :
    ∃ x : M.frame.Dom T (η.world Γ.focus), Term.interp η t = some ⟨_, T, x⟩ := by
  obtain ⟨⟨w, U, x⟩, ho⟩ := Option.isSome_iff_exists.mp (hM Γ T t η hη)
  obtain ⟨rfl, rfl⟩ := Term.interp_some hη t ho
  exact ⟨x, ho⟩

end V13
