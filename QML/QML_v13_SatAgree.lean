import QML.QML_v13_Sat
import QML.QML_v13_SubstLaws

/-!
# QML v13 — agreement, weakening and moving, for satisfaction

* `Env.Agree L`: two environments give the tree's positions the same worlds and its roots the same
  objects.  Then they give the same objects (`Env.get_agree`), values (`Term.interp_agree`) and
  satisfaction (`sat_agree`).  Nothing is dropped at `□`, so there is no cut-off at the focus.
* A weakened term or formula means what it did (`Term.interp_mono`, `sat_mono`).
* ⭐Moving along a map of positions is pulling the environment back along it (`Env.pull`,
  `Term.interp_move`, `sat_move`), and a pulled-back environment fits (`Env.Fits.pull`).  This is
  what
  `□`-elimination and the weakening rule rest on.
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Agreement -/

/-- ⭐**Two environments agree on a tree.** -/
structure Env.Agree (L : Tree) (η η' : Env M) : Prop where
  world : ∀ p, L.Has p → η.world p = η'.world p
  root : ∀ r, L.Typed r → η.root r = η'.root r

namespace Env.Agree

variable {L : Tree} {η η' : Env M}

theorem refl (L : Tree) (η : Env M) : Env.Agree L η η := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem symm (h : Env.Agree L η η') : Env.Agree L η' η :=
  ⟨fun p hp => (h.world p hp).symm, fun r hr => (h.root r hr).symm⟩

theorem trans {η'' : Env M} (h : Env.Agree L η η') (h' : Env.Agree L η' η'') : Env.Agree L η η'' :=
  ⟨fun p hp => (h.world p hp).trans (h'.world p hp), fun r hr => (h.root r hr).trans (h'.root r hr)⟩

theorem anti {L₀ : Tree} (h : Env.Agree L η η') (hL : L₀.Le L) : Env.Agree L₀ η η' :=
  ⟨fun p hp => h.world p (hL.sk.has p hp), fun r hr => h.root r (hL.typed hr)⟩

/-- Into `□`: the new position goes to the same world. -/
theorem push {V : View} (h : Env.Agree V.tree η η') (f : Bool) (v : M.frame.W) :
    Env.Agree (V.push f).tree (η.push V.new v) (η'.push V.new v) := by
  refine ⟨fun p hp => ?_, fun r hr => ?_⟩
  · simp only [Env.push]
    split_ifs with e
    · rfl
    · exact h.world p ((Tree.has_add hp).resolve_left e)
  · have ht := View.typed_push hr
    simp only [Env.push, if_neg (V.ne_new ht.has)]
    exact h.root r ht

theorem openW {V : View} (h : Env.Agree V.tree η η') (y : VarSymb) (hy : ∃ X, V.Wit y X) :
    Env.Agree (V.openW y hy).tree η η' :=
  ⟨fun p hp => h.world p (View.has_openW hp), fun r hr => h.root r (View.typed_openW hr)⟩

theorem set {Γ : Ctx} (h : Env.Agree Γ.tree η η') (T : VarType) (o : M.frame.Obj) :
    Env.Agree (Γ.bind T).tree (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o) (η'.set ⟨Γ.focus, .bnd Γ.sd⟩ o) := by
  refine ⟨fun p hp => h.world p (Ctx.has_bind hp), fun r hr => ?_⟩
  simp only [Env.set]
  split_ifs with e
  · rfl
  · exact h.root r (Ctx.typed_bind hr e)

theorem setAt {Γ : Ctx} (h : Env.Agree Γ.tree η η') (i : ℕ) (T : VarType) (o : M.frame.Obj) :
    Env.Agree (Γ.bindAt i T).tree (η.set ⟨Γ.node i, .bnd Γ.sd⟩ o)
      (η'.set ⟨Γ.node i, .bnd Γ.sd⟩ o) := by
  refine ⟨fun p hp => h.world p (Ctx.has_bindAt hp), fun r hr => ?_⟩
  simp only [Env.set]
  split_ifs with e
  · rfl
  · exact h.root r (Ctx.typed_bindAt hr e)

end Env.Agree

/-- ⭐**Agreeing environments give the same objects.** -/
theorem Env.get_agree {L : Tree} {η η' : Env M} (h : Env.Agree L η η') :
    ∀ {v : VarSymb}, v.All L.Has → L.Typed v.rt → η.get v = η'.get v
  | .root r, _, ht => h.root r ht
  | .step u s, hp, ht => by
      rw [Env.get_step, Env.get_step, Env.get_agree h hp.1 ht, h.world _ hp.2]

theorem Env.get_agree_ref {L : Tree} {η η' : Env M} (h : Env.Agree L η η') {v : VarSymb}
    {T : VarType} (hv : L.Ref v T) : η.get v = η'.get v := Env.get_agree h hv.all hv.typed

theorem Env.get_agree_wit {L : Tree} {η η' : Env M} (h : Env.Agree L η η') {y : VarSymb}
    {X : VarType} (hy : L.Wit y X) : η.get y = η'.get y := Env.get_agree h hy.all hy.typed

/-- Objects of a world and type, as objects. -/
theorem Frame.forall_dom {F : Frame.{u} σ} {w : F.W} {T : VarType} {P : F.Obj → Prop} :
    (∀ x : F.Dom T w, P ⟨w, T, x⟩) ↔ ∀ o : F.Obj, o.1 = w → o.2.1 = T → P o := by
  constructor
  · rintro h ⟨w', T', x⟩ rfl rfl
    exact h x
  · exact fun h x => h _ rfl rfl

theorem Frame.exists_dom {F : Frame.{u} σ} {w : F.W} {T : VarType} {P : F.Obj → Prop} :
    (∃ x : F.Dom T w, P ⟨w, T, x⟩) ↔ ∃ o : F.Obj, o.1 = w ∧ o.2.1 = T ∧ P o := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, rfl, rfl, hx⟩
  · rintro ⟨⟨w', T', x⟩, rfl, rfl, hx⟩
    exact ⟨x, hx⟩

mutual
  theorem Func.interp_agree {V : View} {η η' : Env M} (h : Env.Agree V.tree η η') :
      {n : ℕ} → (g : Func σ V n) → Func.interp η g = Func.interp η' g
    | _, .F f => by simp only [Func.interp]; rw [h.world _ V.here]
    | _, .eval g t => by
        simp only [Func.interp, Func.interp_agree h g, Term.interp_agree h t]

  /-- ⭐**Agreeing environments give the same values.** -/
  theorem Term.interp_agree {V : View} {η η' : Env M} (h : Env.Agree V.tree η η') :
      {T : VarType} → (t : Term σ V T) → Term.interp η t = Term.interp η' t
    | _, .var v hv => Env.get_agree_ref h hv.2
    | _, .func f => by simp only [Term.interp, Func.interp_agree h f]
    | _, .unit => by simp only [Term.interp]; rw [h.world _ V.here]
    | _, .pair s t => by simp only [Term.interp, Term.interp_agree h s, Term.interp_agree h t]
    | _, .boxtm t => by
        have ih : ∀ v, Term.interp (η.push V.new v) t = Term.interp (η'.push V.new v) t :=
          fun v => Term.interp_agree (h.push true v) t
        simp only [Term.interp, ih]
        rw [h.world _ V.here]
    | _, .diatm y hy t => by
        have ih : ∀ v, Term.interp (η.push V.new v) t = Term.interp (η'.push V.new v) t :=
          fun v => Term.interp_agree ((h.push true v).openW y _) t
        have hg : ∀ v, (η.push V.new v).get y = (η'.push V.new v).get y := fun v =>
          hy.elim fun _ hX => Env.get_agree_wit (h.push true v) hX.1.2
        simp only [Term.interp, ih, hg]
        rw [h.world _ V.here]
end

theorem Rel.interp_agree {V : View} {η η' : Env M} (h : Env.Agree V.tree η η') :
    {n : ℕ} → (ρ : Rel σ V n) → Rel.interp η ρ = Rel.interp η' ρ
  | _, .R r => by simp only [Rel.interp]; rw [h.world _ V.here]
  | _, .eval ρ t => by simp only [Rel.interp, Rel.interp_agree h ρ, Term.interp_agree h t]

/-- ⭐**Agreeing environments satisfy the same formulas.** -/
theorem sat_agree {Γ : Ctx} (φ : WFF σ Γ) :
    ∀ {η η' : Env M}, Env.Agree Γ.tree η η' → (sat η φ ↔ sat η' φ) := by
  induction φ with
  | atom ρ => intro η η' h; simp only [sat, Rel.interp_agree h ρ]
  | eq s t => intro η η' h; simp only [sat, Term.interp_agree h s, Term.interp_agree h t]
  | top => intro _ _ _; exact Iff.rfl
  | bot => intro _ _ _; exact Iff.rfl
  | and φ ψ ihφ ihψ => intro η η' h; exact and_congr (ihφ h) (ihψ h)
  | or φ ψ ihφ ihψ => intro η η' h; exact or_congr (ihφ h) (ihψ h)
  | imp φ ψ ihφ ihψ => intro η η' h; exact imp_congr (ihφ h) (ihψ h)
  | @allAt Γ i hi T φ ih =>
      intro η η' h
      simp only [sat]
      rw [Frame.forall_dom (P := fun o => sat (η.set ⟨Γ.node i, .bnd Γ.sd⟩ o) φ),
        Frame.forall_dom (P := fun o => sat (η'.set ⟨Γ.node i, .bnd Γ.sd⟩ o) φ),
        h.world _ (Γ.has_node i)]
      exact forall_congr' fun o => imp_congr_right fun _ => imp_congr_right fun _ =>
        ih (h.setAt i T o)
  | @exAt Γ i hi T φ ih =>
      intro η η' h
      simp only [sat]
      rw [Frame.exists_dom (P := fun o => sat (η.set ⟨Γ.node i, .bnd Γ.sd⟩ o) φ),
        Frame.exists_dom (P := fun o => sat (η'.set ⟨Γ.node i, .bnd Γ.sd⟩ o) φ),
        h.world _ (Γ.has_node i)]
      exact exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ =>
        ih (h.setAt i T o)
  | @box Γ φ ih =>
      intro η η' h
      simp only [sat]
      rw [h.world _ Γ.here]
      exact forall_congr' fun v => imp_congr_right fun _ => ih (h.push false v)
  | optx y hy φ ih =>
      intro η η' h
      simp only [sat]
      rw [hy.elim fun _ hX => Env.get_agree_wit h hX.2]
      exact and_congr_right fun _ => ih (h.openW y hy)
  | up hh φ ih => intro η η' h; exact ih h

/-! ## Weakening -/

mutual
  theorem Func.interp_mono {V V' : View} (h : V.Le V') (η : Env M) :
      {n : ℕ} → (g : Func σ V n) → Func.interp η (Func.mono h g) = Func.interp η g
    | _, .F f => by simp only [Func.mono, Func.interp]; rw [h.focus]
    | _, .eval g t => by
        simp only [Func.mono, Func.interp, Func.interp_mono h η g, Term.interp_mono h η t]

  /-- ⭐**A weakened term has the same value.** -/
  theorem Term.interp_mono {V V' : View} (h : V.Le V') (η : Env M) :
      {T : VarType} → (t : Term σ V T) → Term.interp η (Term.mono h t) = Term.interp η t
    | _, .var v hv => rfl
    | _, .func f => by simp only [Term.mono, Term.interp, Func.interp_mono h η f]
    | _, .unit => by simp only [Term.mono, Term.interp]; rw [h.focus]
    | _, .pair s t => by
        simp only [Term.mono, Term.interp, Term.interp_mono h η s, Term.interp_mono h η t]
    | _, .boxtm t => by
        have ih : ∀ v, Term.interp (η.push V'.new v) (Term.mono (h.push fun h => h) t) =
            Term.interp (η.push V.new v) t := fun v => by
          rw [← h.new]; exact Term.interp_mono _ _ t
        simp only [Term.mono, Term.interp, ih]
        rw [h.focus]
    | _, .diatm y hy t => by
        have ih : ∀ v, Term.interp (η.push V'.new v)
            (Term.mono (h.pushW y hy (hy.imp fun _ => h.poss)) t) =
            Term.interp (η.push V.new v) t := fun v => by
          rw [← h.new]; exact Term.interp_mono _ _ t
        simp only [Term.mono, Term.interp, ih]
        rw [h.focus, h.new]
end

theorem Rel.interp_mono {V V' : View} (h : V.Le V') (η : Env M) :
    {n : ℕ} → (ρ : Rel σ V n) → Rel.interp η (Rel.mono h ρ) = Rel.interp η ρ
  | _, .R r => by simp only [Rel.mono, Rel.interp]; rw [h.focus]
  | _, .eval ρ t => by
      simp only [Rel.mono, Rel.interp, Rel.interp_mono h η ρ, Term.interp_mono h η t]

/-- ⭐**A weakened formula is satisfied where the formula is.** -/
theorem sat_mono {Γ : Ctx} (φ : WFF σ Γ) :
    ∀ {Γ' : Ctx} (h : Γ.Le Γ') (η : Env M), sat η (φ.mono h) ↔ sat η φ := by
  induction φ with
  | atom ρ => intro Γ' h η; simp only [WFF.mono, sat, Rel.interp_mono]
  | eq s t => intro Γ' h η; simp only [WFF.mono, sat, Term.interp_mono]
  | top => intro _ _ _; exact Iff.rfl
  | bot => intro _ _ _; exact Iff.rfl
  | and φ ψ ihφ ihψ => intro Γ' h η; exact and_congr (ihφ _ η) (ihψ _ η)
  | or φ ψ ihφ ihψ => intro Γ' h η; exact or_congr (ihφ _ η) (ihψ _ η)
  | imp φ ψ ihφ ihψ => intro Γ' h η; exact imp_congr (ihφ _ η) (ihψ _ η)
  | allAt i hi T φ ih =>
      intro Γ' h η
      simp only [WFF.mono, sat, ih]
      rw [h.node hi, h.sd]
  | exAt i hi T φ ih =>
      intro Γ' h η
      simp only [WFF.mono, sat, ih]
      rw [h.node hi, h.sd]
  | box φ ih =>
      intro Γ' h η
      simp only [WFF.mono, sat, ih]
      rw [h.view.focus, h.view.new]
  | optx y hy φ ih => intro Γ' h η; simp only [WFF.mono, sat, ih]
  | up hh φ ih => intro Γ' h η; simp only [WFF.mono, sat, ih]

/-! ## Moving -/

/-- ⭐**An environment pulled back along a map of positions.** -/
def Env.pull (η : Env M) (ρ : Pos → Pos) (ν : Root → Name := fun r => r.name) : Env M where
  world p := η.world (ρ p)
  root r := η.root ⟨ρ r.pos, ν r⟩

theorem Model.stepObj_move (w : M.frame.W) (o : M.frame.Obj) (ρ : Pos → Pos) (s : Step) :
    M.stepObj w o (s.move ρ) = M.stepObj w o s := by
  obtain ⟨w', T, x⟩ := o
  cases s <;> cases T <;> rfl

/-- ⭐**The object at a moved address** is the address's object in the pulled-back environment. -/
theorem Env.get_move (η : Env M) (ρ : Pos → Pos) {ν : Root → Name} :
    ∀ v : VarSymb, η.get (v.move ρ ν) = (η.pull ρ ν).get v
  | .root _ => rfl
  | .step u s => by
      simp only [VarSymb.move, Env.get_step, Env.get_move η ρ u, Model.stepObj_move]
      cases s with
      | fst => simp only [Step.move, Step.to, VarSymb.pos_move]; rfl
      | snd => simp only [Step.move, Step.to, VarSymb.pos_move]; rfl
      | box l => rfl
      | dia l => rfl

/-- ⭐**A pulled-back environment fits.** -/
theorem Env.Fits.pull {η : Env M} {L L' : Tree} {ρ : Pos → Pos} {ν : Root → Name} (h : η.Fits L')
    (hm : Tree.Moves ρ L L' ν) : (η.pull ρ ν).Fits L where
  up p b hp hb := h.arrow (hm.up p b hp hb)
  decl r T hr := h.decl _ T (hm.entry hr)
  wroot r X hr := h.wroot _ X (hm.entry hr)
  opened y hy := by rw [← Env.get_move]; exact h.opened _ (hm.opened hy)

/-- Into `□`: a pushed environment, pulled back, is the pulled-back one, pushed. -/
theorem Env.pull_push {V V' : View} {ρ : Pos → Pos} {ν : Root → Name}
    (h : Tree.Moves ρ V.tree V'.tree ν) (η : Env M)
    (f : Bool) (l : Pos) (hl : ¬ V'.tree.Has l) (v : M.frame.W) :
    Env.Agree (V.push f).tree ((η.push l v).pull (upd ρ V.new l) ν)
      ((η.pull ρ ν).push V.new v) := by
  refine ⟨fun p hp => ?_, fun r hr => ?_⟩
  · simp only [Env.pull, Env.push]
    by_cases e : p = V.new
    · rw [if_pos e, upd, if_pos e, if_pos rfl]
    · have hp' := (Tree.has_add hp).resolve_left e
      rw [if_neg e, upd_ne e, if_neg fun e' => hl (by rw [← e']; exact h.has hp')]
  · have ht := View.typed_push hr
    have hn := V.ne_new ht.has
    simp only [Env.pull, Env.push]
    rw [upd_ne hn, if_neg hn, if_neg fun e' => hl (by rw [← e']; exact h.has ht.has)]

mutual
  theorem Func.interp_move {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν) :
      ∀ (η : Env M) {n : ℕ} (g : Func σ V n), Func.interp η (Func.move h g) =
        Func.interp (η.pull ρ ν) g
    | η, _, .F f => by simp only [Func.move, Func.interp, Env.pull]; rw [h.focus]
    | η, _, .eval g t => by
        simp only [Func.move, Func.interp, Func.interp_move h η g, Term.interp_move h η t]

  /-- ⭐**A moved term's value** is the term's value in the pulled-back environment. -/
  theorem Term.interp_move {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν) :
      ∀ (η : Env M) {T : VarType} (t : Term σ V T), Term.interp η (Term.move h t) =
        Term.interp (η.pull ρ ν) t
    | η, _, .var v _ => Env.get_move η ρ v
    | η, _, .func f => by simp only [Term.move, Term.interp, Func.interp_move h η f]
    | η, _, .unit => by simp only [Term.move, Term.interp, Env.pull]; rw [h.focus]
    | η, _, .pair s t => by
        simp only [Term.move, Term.interp, Term.interp_move h η s, Term.interp_move h η t]
    | η, _, .boxtm t => by
        have ih : ∀ v, Term.interp (η.push V'.new v) (Term.move (h.push fun h => h) t) =
            Term.interp ((η.pull ρ ν).push V.new v) t := fun v => by
          rw [Term.interp_move _ (η.push V'.new v) t]
          exact Term.interp_agree (Env.pull_push h.tree η true _ V'.not_has_new v) t
        simp only [Term.move, Term.interp, ih, Env.pull]
        rw [h.focus]
    | η, _, .diatm y hy t => by
        have ag := fun v => Env.pull_push (f := true) h.tree η V'.new V'.not_has_new v
        have ih : ∀ v, Term.interp (η.push V'.new v)
            (Term.move (h.pushW y hy (hy.imp fun _ => h.poss)) t) =
            Term.interp ((η.pull ρ ν).push V.new v) t := fun v => by
          rw [Term.interp_move _ (η.push V'.new v) t]
          exact Term.interp_agree ((ag v).openW y _) t
        have hg : ∀ v, (η.push V'.new v).get (y.move (upd ρ V.new V'.new) ν) =
            ((η.pull ρ ν).push V.new v).get y := fun v => by
          rw [Env.get_move]
          exact hy.elim fun _ hX => Env.get_agree_wit (ag v) hX.1.2
        simp only [Term.move, Term.interp, ih, hg, Env.pull]
        rw [h.focus]
end

theorem Rel.interp_move {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν)
    (η : Env M) :
    {n : ℕ} → (r : Rel σ V n) → Rel.interp η (Rel.move h r) = Rel.interp (η.pull ρ ν) r
  | _, .R r => by simp only [Rel.move, Rel.interp, Env.pull]; rw [h.focus]
  | _, .eval r t => by
      simp only [Rel.move, Rel.interp, Rel.interp_move h η r, Term.interp_move h η t]

/-- A typed root renamed to a slot is that slot. -/
theorem Tree.Moves.name_bnd {ρ : Pos → Pos} {ν : Root → Name} {L L' : Tree}
    (h : Tree.Moves ρ L L' ν) {r : Root} (hr : L.Typed r) {d : ℕ} (e : ν r = .bnd d) :
    r.name = .bnd d := by
  obtain ⟨en, hen⟩ := hr
  obtain ⟨p, n | d'⟩ := r
  · simp only [Tree.entry] at hen
    cases hℓ : L.at p with
    | none => rw [hℓ] at hen; cases hen
    | some ℓ =>
        rw [hℓ] at hen
        simp only [Option.bind_some] at hen
        obtain ⟨ℓ', -, hm⟩ := h.layer p ℓ hℓ
        obtain ⟨m, hm', -⟩ := hm.entries n en hen
        rw [hm'] at e
        cases e
  · rw [h.bnd p d'] at e
    exact e

/-- Under a binder: setting the slot commutes with pulling back. -/
theorem Env.pull_set {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (h : Γ.Moves ρ Γ' ν)
    (η : Env M) (T : VarType) (o : M.frame.Obj) : Env.Agree (Γ.bind T).tree
      ((η.set ⟨Γ'.focus, .bnd Γ'.sd⟩ o).pull ρ ν) ((η.pull ρ ν).set ⟨Γ.focus, .bnd Γ.sd⟩ o) := by
  refine ⟨fun _ _ => rfl, fun r hr => ?_⟩
  simp only [Env.pull, Env.set]
  by_cases e : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · subst e
    rw [if_pos (by rw [h.view.focus, h.sd, h.view.tree.bnd]), if_pos rfl]
  · have ht := Ctx.typed_bind hr e
    rw [if_neg e, if_neg]
    intro e'
    have hn : r.name = .bnd Γ.sd := by
      rw [h.sd]; exact h.view.tree.name_bnd ht (Root.mk.inj e').2
    exact Γ.slots.ne ht r.pos (by rw [← hn])

theorem Env.pull_setAt {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (h : Γ.Moves ρ Γ' ν)
    {i : ℕ} (hi : i ≤ Γ.past.length) (η : Env M) (T : VarType) (o : M.frame.Obj) :
    Env.Agree (Γ.bindAt i T).tree ((η.set ⟨Γ'.node i, .bnd Γ'.sd⟩ o).pull ρ ν)
      ((η.pull ρ ν).set ⟨Γ.node i, .bnd Γ.sd⟩ o) := by
  refine ⟨fun _ _ => rfl, fun r hr => ?_⟩
  simp only [Env.pull, Env.set]
  by_cases e : r = ⟨Γ.node i, .bnd Γ.sd⟩
  · subst e
    rw [if_pos (by rw [← h.node hi, h.sd, h.view.tree.bnd]), if_pos rfl]
  · have ht := Ctx.typed_bindAt hr e
    rw [if_neg e, if_neg]
    intro e'
    have hn : r.name = .bnd Γ.sd := by
      rw [h.sd]; exact h.view.tree.name_bnd ht (Root.mk.inj e').2
    exact Γ.slots.ne ht r.pos (by rw [← hn])

/-- ⭐**A moved formula is satisfied** just when the formula is, in the pulled-back environment. -/
theorem sat_move {Γ : Ctx} (φ : WFF σ Γ) : ∀ {ρ : Pos → Pos} {ν : Root → Name} {Γ' : Ctx}
    (h : Γ.Moves ρ Γ' ν) (η : Env M), sat η (φ.move h) ↔ sat (η.pull ρ ν) φ := by
  induction φ with
  | atom r => intro ρ ν Γ' h η; simp only [WFF.move, sat, Rel.interp_move h.view η r]
  | eq s t => intro ρ ν Γ' h η; simp only [WFF.move, sat, Term.interp_move h.view η]
  | top => intros; exact Iff.rfl
  | bot => intros; exact Iff.rfl
  | and φ ψ i₁ i₂ => intro ρ ν Γ' h η; exact and_congr (i₁ h η) (i₂ h η)
  | or φ ψ i₁ i₂ => intro ρ ν Γ' h η; exact or_congr (i₁ h η) (i₂ h η)
  | imp φ ψ i₁ i₂ => intro ρ ν Γ' h η; exact imp_congr (i₁ h η) (i₂ h η)
  | @allAt Γ i hi T φ ih =>
      intro ρ ν Γ' h η
      simp only [WFF.move, sat]
      have e : η.world (Γ'.node i) = (η.pull ρ ν).world (Γ.node i) := by rw [← h.node hi]; rfl
      rw [e]
      exact forall_congr' fun x => (ih (h.bindAt hi T) _).trans
        (sat_agree φ (Env.pull_setAt h hi η T _))
  | @exAt Γ i hi T φ ih =>
      intro ρ ν Γ' h η
      simp only [WFF.move, sat]
      have e : η.world (Γ'.node i) = (η.pull ρ ν).world (Γ.node i) := by rw [← h.node hi]; rfl
      rw [e]
      exact exists_congr fun x => (ih (h.bindAt hi T) _).trans
        (sat_agree φ (Env.pull_setAt h hi η T _))
  | @box Γ φ ih =>
      intro ρ ν Γ' h η
      simp only [WFF.move, sat, Env.pull]
      rw [h.view.focus]
      exact forall_congr' fun v => imp_congr_right fun _ => (ih h.push _).trans
        (sat_agree φ (Env.pull_push h.view.tree η false _ Γ'.not_has_new v))
  | optx y hy φ ih =>
      intro ρ ν Γ' h η
      simp only [WFF.move, sat, Env.get_move]
      exact and_congr_right fun _ => ih _ η
  | up hh φ ih => intro ρ ν Γ' h η; exact ih _ η

end V13
