import QML.QML_v13_SatAgree

/-!
# QML v13 — fitting environments, and the types of values

* The formers' environments fit the formers' trees: `□`'s push (`Env.Fits.push`), an opening
  (`Env.Fits.openW`), a fresh root (`Env.Fits.addEntry`), a slot (`Env.Fits.bind`), and a new branch
  (`Env.Fits.grow`).
* A value has the term's type at the focus's world (`Term.interp_some`), and in a model proper every
  term has one (`Term.interp_typed`).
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

/-- Setting a root changes nothing at an address on another root. -/
theorem Env.get_set_ne {η : Env M} {r : Root} {o : M.frame.Obj} :
    ∀ {y : VarSymb}, y.rt ≠ r → (η.set r o).get y = η.get y
  | .root r', h => by
      have h' : r' ≠ r := h
      simp only [Env.get_root, Env.set, if_neg h']
  | .step u s, h => by
      rw [Env.get_step, Env.get_step, Env.get_set_ne (y := u) h]
      rfl

/-! ## Fitting the formers' trees -/

namespace Env.Fits

variable {η : Env M}

/-- A fitting environment fits every included tree. -/
theorem anti {L L' : Tree} (h : η.Fits L') (hle : L.Le L') : η.Fits L := h.pull (.of_le hle)

/-- ⭐**A new position, sent to a successor of its parent's world.** -/
theorem add {L : Tree} {bd : ℕ} (hg : L.Good bd) (h : η.Fits L) {b : ℕ} {p : Pos} (hp : L.Has p)
    (hn : ¬ L.Has (b :: p)) (hc : ∀ c, ¬ L.Has (c :: b :: p)) (f : Bool) {v : M.frame.W}
    (hv : M.frame.R (η.world p) v) : (η.push (b :: p) v).Fits (L.add (b :: p) f) := by
  have ag : Env.Agree L (η.push (b :: p) v) η :=
    ⟨fun q hq => if_neg fun e => hn (by rw [← e]; exact hq),
      fun r hr => if_neg fun e => hn (by rw [← e]; exact hr.has)⟩
  refine ⟨fun q c hq hqc => ?_, fun r T hr => ?_, fun r X hr o ho => ?_, fun y hy => ?_⟩
  · rcases Tree.has_add hqc with e | hqc
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      rw [ag.world _ hp]
      simp only [Env.push]
      exact hv
    · rcases Tree.has_add hq with rfl | hq
      · exact absurd hqc (hc c)
      · rw [ag.world _ hq, ag.world _ hqc]
        exact h.up q c hq hqc
  · obtain ⟨-, hr⟩ := Tree.entry_add hr
    obtain ⟨x, hx⟩ := h.decl r T hr
    obtain ⟨x', hx'⟩ := Frame.exists_obj_of_eq (ag.world _ (Tree.Typed.has ⟨_, hr⟩)).symm x
    exact ⟨x', by rw [ag.root r ⟨_, hr⟩, hx, hx']⟩
  · obtain ⟨-, hr⟩ := Tree.entry_add hr
    rw [ag.root r ⟨_, hr⟩] at ho
    obtain ⟨x, rfl⟩ := h.wroot r X hr o ho
    exact Frame.exists_obj_of_eq (ag.world _ (Tree.Typed.has ⟨_, hr⟩)).symm x
  · obtain ⟨-, hy⟩ := Tree.opened_add hy
    obtain ⟨X, hX⟩ := hg.wit hy
    rw [Env.get_agree_wit ag hX]
    exact h.opened y hy

/-- ⭐**`□`'s environment fits `□`'s tree.** -/
theorem push {V : View} (h : η.Fits V.tree) (f : Bool) {v : M.frame.W}
    (hv : M.frame.R (η.world V.focus) v) : (η.push V.new v).Fits (V.push f).tree :=
  h.add V.good V.here V.not_has_new (fun _ hc => Nat.lt_irrefl _
    (V.good.boxes _ hc _ (List.mem_cons_of_mem _ List.mem_cons_self))) f hv

/-- D's new branch. -/
theorem grow {Γ : Ctx} (h : η.Fits Γ.tree) {p : Pos} (hp : Γ.tree.Has p) {v : M.frame.W}
    (hv : M.frame.R (η.world p) v) : (η.push (Γ.bd :: p) v).Fits (Γ.grow p hp).tree :=
  h.add Γ.good hp (Γ.not_has_bd p) (fun _ hc => Nat.lt_irrefl _
    (Γ.good.boxes _ hc _ (List.mem_cons_of_mem _ List.mem_cons_self))) false hv

/-- An opening of a present witness keeps the fit. -/
theorem openW {V : View} (h : η.Fits V.tree) {y : VarSymb} (hy : ∃ X, V.Wit y X)
    (hs : (η.get y).isSome) : η.Fits (V.openW y hy).tree := by
  refine ⟨fun p b hp hb => h.up p b (View.has_openW hp) (View.has_openW hb), fun r T hr => ?_,
    fun r X hr => ?_, fun z hz => ?_⟩
  · change Tree.entry (V.tree.modify _ _) _ = _ at hr
    rw [Tree.entry_openF] at hr
    exact h.decl r T hr
  · change Tree.entry (V.tree.modify _ _) _ = _ at hr
    rw [Tree.entry_openF] at hr
    exact h.wroot r X hr
  · rcases Tree.opened_openF hz with rfl | hz
    · exact hs
    · exact h.opened z hz

/-- ⭐**A fresh root with an object of its type keeps the fit.** -/
theorem addEntry {V : View} (h : η.Fits V.tree) {T : VarType}
    (x : M.frame.Dom T (η.world V.focus)) :
    (η.set V.newRoot ⟨_, T, x⟩).Fits (V.addEntry (.decl T)).tree := by
  have ag : Env.Agree V.tree (η.set V.newRoot ⟨_, T, x⟩) η :=
    ⟨fun _ _ => rfl, fun r hr => if_neg fun e => V.not_typed_newRoot (by rw [← e]; exact hr)⟩
  refine ⟨fun p b hp hb => h.up p b (View.addEntry_has hp) (View.addEntry_has hb),
    fun r U hr => ?_, fun r X hr o ho => ?_, fun y hy => ?_⟩
  · by_cases e : r = V.newRoot
    · subst e
      rw [V.entry_addEntry_self] at hr
      cases hr
      exact ⟨x, if_pos rfl⟩
    · rw [View.entry_addEntry_ne e] at hr
      rw [ag.root r ⟨_, hr⟩]
      exact h.decl r U hr
  · by_cases e : r = V.newRoot
    · subst e
      rw [V.entry_addEntry_self] at hr
      cases hr
    · rw [View.entry_addEntry_ne e] at hr
      rw [ag.root r ⟨_, hr⟩] at ho
      exact h.wroot r X hr o ho
  · have hy := View.opened_addEntry hy
    obtain ⟨X, hX⟩ := V.good.wit hy
    rw [Env.get_agree_wit ag hX]
    exact h.opened y hy

/-- A fresh slot with an object of its type keeps the fit. -/
theorem bind {Γ : Ctx} (h : η.Fits Γ.tree) {T : VarType} (x : M.frame.Dom T (η.world Γ.focus)) :
    (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, T, x⟩).Fits (Γ.bind T).tree := by
  have hn : ¬ Γ.tree.Typed ⟨Γ.focus, .bnd Γ.sd⟩ := fun ht => Γ.slots.ne ht Γ.focus rfl
  have ag : Env.Agree Γ.tree (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, T, x⟩) η :=
    ⟨fun _ _ => rfl, fun r hr => if_neg fun e => hn (by rw [← e]; exact hr)⟩
  refine ⟨fun p b hp hb => h.up p b (Ctx.has_bind hp) (Ctx.has_bind hb),
    fun r U hr => ?_, fun r X hr o ho => ?_, fun y hy => ?_⟩
  · by_cases e : r = ⟨Γ.focus, .bnd Γ.sd⟩
    · subst e
      change Tree.entry (Γ.tree.modify _ _) _ = _ at hr
      rw [Tree.entry_bindF_self Γ.here] at hr
      cases hr
      exact ⟨x, if_pos rfl⟩
    · change Tree.entry (Γ.tree.modify _ _) _ = _ at hr
      rw [Tree.entry_bindF_ne e] at hr
      rw [ag.root r ⟨_, hr⟩]
      exact h.decl r U hr
  · by_cases e : r = ⟨Γ.focus, .bnd Γ.sd⟩
    · subst e
      change Tree.entry (Γ.tree.modify _ _) _ = _ at hr
      rw [Tree.entry_bindF_self Γ.here] at hr
      cases hr
    · change Tree.entry (Γ.tree.modify _ _) _ = _ at hr
      rw [Tree.entry_bindF_ne e] at hr
      rw [ag.root r ⟨_, hr⟩] at ho
      exact h.wroot r X hr o ho
  · have hy := Tree.opened_bindF hy
    obtain ⟨X, hX⟩ := Γ.good.wit hy
    rw [Env.get_agree_wit ag hX]
    exact h.opened y hy

theorem bindAt {Γ : Ctx} (h : η.Fits Γ.tree) (i : ℕ) {T : VarType}
    (x : M.frame.Dom T (η.world (Γ.node i))) :
    (η.set ⟨Γ.node i, .bnd Γ.sd⟩ ⟨_, T, x⟩).Fits (Γ.bindAt i T).tree := by
  have hn : ¬ Γ.tree.Typed ⟨Γ.node i, .bnd Γ.sd⟩ := fun ht => Γ.slots.ne ht (Γ.node i) rfl
  have ag : Env.Agree Γ.tree (η.set ⟨Γ.node i, .bnd Γ.sd⟩ ⟨_, T, x⟩) η :=
    ⟨fun _ _ => rfl, fun r hr => if_neg fun e => hn (by rw [← e]; exact hr)⟩
  refine ⟨fun p b hp hb => h.up p b (Ctx.has_bindAt hp) (Ctx.has_bindAt hb),
    fun r U hr => ?_, fun r X hr o ho => ?_, fun y hy => ?_⟩
  · by_cases e : r = ⟨Γ.node i, .bnd Γ.sd⟩
    · subst e
      change Tree.entry (Γ.tree.modify _ _) _ = _ at hr
      rw [Tree.entry_bindF_self (Γ.has_node i)] at hr
      cases hr
      exact ⟨x, if_pos rfl⟩
    · change Tree.entry (Γ.tree.modify _ _) _ = _ at hr
      rw [Tree.entry_bindF_ne e] at hr
      rw [ag.root r ⟨_, hr⟩]
      exact h.decl r U hr
  · by_cases e : r = ⟨Γ.node i, .bnd Γ.sd⟩
    · subst e
      change Tree.entry (Γ.tree.modify _ _) _ = _ at hr
      rw [Tree.entry_bindF_self (Γ.has_node i)] at hr
      cases hr
    · change Tree.entry (Γ.tree.modify _ _) _ = _ at hr
      rw [Tree.entry_bindF_ne e] at hr
      rw [ag.root r ⟨_, hr⟩] at ho
      exact h.wroot r X hr o ho
  · have hy := Tree.opened_bindF hy
    obtain ⟨X, hX⟩ := Γ.good.wit hy
    rw [Env.get_agree_wit ag hX]
    exact h.opened y hy

end Env.Fits

/-! ## The types of values -/

mutual
  theorem Func.interp_some {η : Env M} {V : View} :
      {n : ℕ} → (g : Func σ V n) → ∀ {G : M.frame.FObj n}, Func.interp η g = some G →
        G.1 = η.world V.focus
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
  theorem Term.interp_some {η : Env M} {V : View} (hη : η.Fits V.tree) :
      {T : VarType} → (t : Term σ V T) → ∀ {o : M.frame.Obj}, Term.interp η t = some o →
        o.1 = η.world V.focus ∧ o.2.1 = T
    | _, .var v hv, o, h => by
        obtain ⟨x, hx⟩ := ((hη.get v).1 _ hv.2)
        change η.get v = some o at h
        rw [hx] at h
        cases h
        exact ⟨congrArg η.world hv.1, rfl⟩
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
theorem Term.interp_typed (hM : M.Full) {η : Env M} {V : View} (hη : η.Fits V.tree) {T : VarType}
    (t : Term σ V T) : ∃ x : M.frame.Dom T (η.world V.focus), Term.interp η t = some ⟨_, T, x⟩ := by
  obtain ⟨⟨w, U, x⟩, ho⟩ := Option.isSome_iff_exists.mp (hM V T t η hη)
  obtain ⟨rfl, rfl⟩ := Term.interp_some hη t ho
  exact ⟨x, ho⟩

end V13
