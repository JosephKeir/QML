import QML.QML_v14_Proof
import QML.QML_v14_SemSubst

/-!
# QML v14 — soundness: the lemmas

What `Proof.sound` (`QML_v14_Soundness`) uses, before `≡`'s meaning (`QML_v14_SemEqH`), which the
injectivity rule's case needs: weakening, hypotheses, instances, and `ν`-elimination's graft
(`Env.along_nuE`).
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Weakening and hypotheses -/

/-- A weakened formula means what it did. -/
theorem sat_wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') (φ : WFF σ Γ) (η : Env M) :
    sat η (φ.wk h) ↔ sat η φ :=
  sat_move h.moves φ ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Agreement on a tree, on a smaller one. -/
theorem Env.Agree.anti {L L' : Tree} {η η' : Env M} (h : Env.Agree L' η η') (hle : L.Le L') :
    Env.Agree L η η' :=
  h.mono (fun q hq => hle.sk.has q hq) (fun _ ⟨T, hr⟩ => ⟨T, hle.entry hr⟩)

/-- A fit to a tree, to a smaller one. -/
theorem Env.Fits.anti {η : Env M} {L L' : Tree} (h : η.Fits L') (hle : L.Le L') : η.Fits L :=
  ⟨fun p b hp hb => h.up p b (hle.sk.has _ hp) (hle.sk.has _ hb),
    fun r T hr => h.decl r T (hle.entry hr), fun y hy => h.opened y (hle.opened hy)⟩

/-- A hypothesis carried into a larger context means what it did. -/
theorem sat_hypWk {Γ Γ' : Ctx} (h : Γ.Inc Γ') (x : HypOn σ Γ.board) (η : Env M) :
    sat η (x.wk h).fml ↔ sat η x.fml :=
  sat_wk (h.at x.pos x.has) x.fml η

/-- Hypotheses carried into a larger context hold where they did. -/
theorem sat_hypsWk {Γ Γ' : Ctx} (h : Γ.Inc Γ') {H : List (HypOn σ Γ.board)} {η : Env M}
    (hH : ∀ x ∈ H, sat η x.fml) : ∀ x ∈ H.map (HypOn.wk h), sat η x.fml := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (sat_hypWk h y η).mpr (hH y hy)

/-- Hypotheses on a board, in an environment agreeing on its tree. -/
theorem hyps_agree {B : Board} {H : List (HypOn σ B)} {η η' : Env M} (ag : Env.Agree B.tree η η')
    (hH : ∀ x ∈ H, sat η x.fml) : ∀ x ∈ H, sat η' x.fml := fun x hx =>
  (sat_agree x.fml ag).mp (hH x hx)

theorem sat_cons {B : Board} {H : List (HypOn σ B)} {η : Env M} {y : HypOn σ B}
    (hy : sat η y.fml) (hH : ∀ x ∈ H, sat η x.fml) : ∀ x ∈ y :: H, sat η x.fml := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hH x hx

/-! ## The fresh root -/

/-- The fresh root is no root of the tree. -/
theorem Env.agree_newRootV (η : Env M) (V : View) (o : M.frame.Obj) :
    Env.Agree V.tree η (η.set V.newRoot o) :=
  ⟨fun _ _ => rfl, fun r hr =>
    (if_neg fun (e : r = V.newRoot) => V.not_hasRoot_newRoot (e ▸ hr)).symm⟩

/-- ⭐**A fresh root of a view given an object of its type.** -/
theorem Env.Fits.addEntryV {η : Env M} {V : View} (h : η.Fits V.tree) (T : Ty)
    (hT : V.WfTy T) (x : M.frame.Dom (η.world V.focus) (η.sem T)) :
    (η.set V.newRoot ⟨_, _, x⟩).Fits (V.addEntry T hT).tree := by
  have ha := Env.agree_newRootV η V ⟨_, _, x⟩
  have h' := h.agree V.good ha
  have hs := (Tree.sk_modify (Layer.addE T) V.tree V.focus).2
  refine ⟨fun p b hp hb => h'.up p b (hs.has _ hp) (hs.has _ hb), fun r U hr => ?_,
    fun y hy => h'.opened y (Tree.opened_modify (f := Layer.addE T) (fun _ => rfl) hy)⟩
  rcases View.entry_addEntry_cases V T hT hr with ⟨rfl, rfl⟩ | hr
  · have e : η.sem U =
        (η.set V.newRoot ⟨_, _, x⟩).sem U :=
      ha.sem (hT.supp V.good V.here)
    obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq rfl e x
    exact ⟨x', (if_pos rfl).trans (congrArg some hx')⟩
  · exact h'.decl r U hr


/-- The fresh root is no root of the tree. -/
theorem Env.agree_newRoot (η : Env M) (Γ : Ctx) (o : M.frame.Obj) :
    Env.Agree Γ.tree η (η.set Γ.newRoot o) :=
  η.agree_newRootV Γ.toView o

/-- ⭐**A fresh root given an object of its type.** -/
theorem Env.Fits.addEntry {η : Env M} {Γ : Ctx} (h : η.Fits Γ.tree) (T : Ty)
    (hT : Γ.toView.WfTy T) (x : M.frame.Dom (η.world Γ.focus) (η.sem T)) :
    (η.set Γ.newRoot ⟨_, _, x⟩).Fits (Γ.addEntry T hT).tree :=
  h.addEntryV T hT x

/-! ## Instantiation, semantically -/

/-- A term as an entry has the term's value. -/
theorem SubE.val_ent {η : Env M} {V : View} {T : Ty} (t : Term σ V T) :
    SubE.val η t.ent = Term.interp η t := rfl

/-- ⭐**Instantiation at an entry**: the slot gets the entry's value. -/
theorem sat_instE (hM : M.Full) {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} {η : Env M}
    (hη : η.Fits Γ.tree) (φ : WFF σ (Γ.bind T hT)) (e : SubE σ) (he : e.Fits Γ.tree Γ.focus T)
    {o : M.frame.Obj} (ho : SubE.val η e = some o) :
    sat η (φ.instE e he) ↔ sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o) φ := by
  unfold WFF.instE
  rw [sat_subst hM φ (Δ := Γ) _ hη]
  refine sat_agree φ ⟨fun _ _ => rfl, fun r _ => ?_⟩
  by_cases hr : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · subst hr
    have e₁ : (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).root ⟨Γ.focus, .bnd Γ.sd⟩ = some o := if_pos rfl
    rw [e₁]
    exact (congrArg (SubE.val η) (Subst.set_self Subst.id _ e)).trans ho
  · have e₁ : (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).root r = η.root r := if_neg hr
    rw [e₁]
    exact congrArg (SubE.val η) (Subst.set_ne (θ := Subst.id) (e := e) hr)

/-- ⭐**Instantiation at a term**: the slot gets the term's value. -/
theorem sat_inst (hM : M.Full) {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} {η : Env M}
    (hη : η.Fits Γ.tree) (φ : WFF σ (Γ.bind T hT)) (t : Term σ Γ.toView T)
    {o : M.frame.Obj} (ho : Term.interp η t = some o) :
    sat η (φ.inst t) ↔ sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o) φ :=
  sat_instE hM hη φ _ _ ((SubE.val_ent t).trans ho)

/-- ⭐**Instantiation at a fresh root** given an object: the slot gets the object. -/
theorem sat_instFresh (hM : M.Full) {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} {η : Env M}
    (hη : η.Fits Γ.tree) (φ : WFF σ (Γ.bind T hT))
    (x : M.frame.Dom (η.world Γ.focus) (η.sem T)) :
    sat (η.set Γ.newRoot ⟨_, _, x⟩) φ.instFresh ↔ sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩) φ := by
  unfold WFF.instFresh
  rw [sat_subst hM φ (Δ := Γ.addEntry T hT) _ (hη.addEntry T hT x)]
  refine sat_agree φ ⟨fun _ _ => rfl, fun r hr => ?_⟩
  by_cases e : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · subst e
    have e₁ : (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩).root ⟨Γ.focus, .bnd Γ.sd⟩ =
        some ⟨_, _, x⟩ := if_pos rfl
    have e₂ : (η.set Γ.newRoot ⟨_, _, x⟩).root Γ.newRoot = some ⟨_, _, x⟩ := if_pos rfl
    rw [e₁]
    exact (congrArg (SubE.val _) (Subst.set_self Subst.id _ _)).trans e₂
  · have hr' := (Ctx.hasRoot_bind hr).resolve_left e
    have e₂ : r ≠ Γ.newRoot := fun h' => Γ.not_hasRoot_newRoot (h' ▸ hr')
    have e₁ : (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩).root r = η.root r := if_neg e
    have e₃ : (η.set Γ.newRoot ⟨_, _, x⟩).root r = η.root r := if_neg e₂
    rw [e₁, ← e₃]
    exact congrArg (SubE.val _) (Subst.set_ne (θ := Subst.id) e)

/-! ## `ν`-elimination -/

/-- ⭐**`ν`'s graft, read back**: the new branch sent to `l` is the environment with that branch
    at `l`'s world. -/
theorem Env.along_nuE (η : Env M) (Γ : Ctx) (m : Pos) (hm : Γ.tree.Has m) (l : Pos) :
    Env.Along (upd (fun p => p) (Γ.newAt m) l) (fun r => r.name) (Γ.nu m hm).tree.Has
      (Γ.nu m hm).tree.HasRoot (η.push (Γ.newAt m) (η.world l)) η := by
  refine ⟨fun q _ => ?_, fun r hr => ?_⟩
  · by_cases e : q = Γ.newAt m
    · subst e
      rw [upd_self]
      exact (if_pos rfl).symm
    · rw [upd_ne e]
      exact (if_neg e).symm
  · have e : r.pos ≠ Γ.newAt m := Γ.toView.ne_newAt (Tree.hasRoot_add hr).has m
    rw [upd_ne e]
    exact (if_neg e).symm

/-- ⭐**The lift's move, read back**: `ν_m`'s new branch sent to `ν_t`'s, both at the same
    world. -/
theorem Env.along_liftE (η : Env M) (Γ : Ctx) (m : Pos) (hm : Γ.tree.Has m) (t : Pos)
    (v : M.frame.W) :
    Env.Along (upd (fun p => p) (Γ.newAt m) (Γ.newAt t)) (fun r => r.name) (Γ.nu m hm).tree.Has
      (Γ.nu m hm).tree.HasRoot (η.push (Γ.newAt m) v) (η.push (Γ.newAt t) v) := by
  refine ⟨fun q hq => ?_, fun r hr => ?_⟩
  · by_cases e : q = Γ.newAt m
    · subst e
      rw [upd_self]
      exact (if_pos rfl).trans (if_pos rfl).symm
    · have hq : Γ.tree.Has q := (Tree.has_add hq).resolve_left e
      rw [upd_ne e]
      exact (if_neg (Γ.toView.ne_newAt hq t)).trans (if_neg e).symm
  · have hr' := (Tree.hasRoot_add hr).has
    have e : r.pos ≠ Γ.newAt m := Γ.toView.ne_newAt hr' m
    rw [upd_ne e]
    exact (if_neg (Γ.toView.ne_newAt hr' t)).trans (if_neg e).symm

end V14
