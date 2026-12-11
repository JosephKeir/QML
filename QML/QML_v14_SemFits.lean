import QML.QML_v14_SemMoveTerm
import QML.QML_v14_Subst

/-!
# QML v14 — fitting environments, and typed values

* ⭐**Fits pass through the formers**: agreement (`Env.Fits.agree`), a new branch sent to a
  successor (`Env.Fits.push`), a binder's slot given an object of its type (`Env.Fits.set`), a
  present content opened (`Env.Fits.openW`), and pulled back along a map of trees
  (`Env.Fits.pull`).
* ⭐**A term's value has its type's meaning** at the focus (`Term.interp_typed`); in a full model
  every term has one (`Term.interp_some`).
* The values `ν`- and possible objects are built from (`Model.nuVal_some`, `Model.diaVal_some`), and
  their congruence.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Slots -/

/-- A binder's tree has the old entries and the slot. -/
theorem Tree.entry_bindF {L : Tree} {p : Pos} {d : ℕ} {T U : Ty} {r : Root}
    (hr : (L.modify (Layer.bindF d T) p).entry r = some U) :
    (r = ⟨p, .bnd d⟩ ∧ U = T) ∨ L.entry r = some U := by
  rcases Tree.entry_modify hr with hr' | ⟨ℓ, hℓ, ep, hU⟩
  · exact Or.inr hr'
  · rcases Layer.entryOf_bindF' hU with hU' | hn
    · exact Or.inr (by rw [Tree.entry_eq, ep, hℓ]; exact hU')
    · obtain ⟨q, n⟩ := r
      simp only at ep hn
      subst ep hn
      exact Or.inl ⟨rfl, Option.some.inj (hr.symm.trans (Tree.entry_bind_self ⟨ℓ, hℓ⟩ d T))⟩

/-! ## Pulling an environment back -/

/-- ⭐**An environment pulled back along a map**: each position the world of its image, each root
    the object of its image. -/
def Env.pull (η : Env M) (ρ : Pos → Pos) (ν : Root → Name) : Env M :=
  ⟨fun q => η.world (ρ q), fun r => η.root ⟨ρ r.pos, ν r⟩⟩

theorem Env.along_pull (η : Env M) (ρ : Pos → Pos) (ν : Root → Name) (P : Pos → Prop)
    (Q : Root → Prop) : Env.Along ρ ν P Q (η.pull ρ ν) η :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## Fits through the formers -/

namespace Env.Fits

variable {η η' : Env M} {L : Tree}

/-- ⭐**Agreement carries a fit.** -/
theorem agree (h : η.Fits L) {bd : ℕ} (hg : L.Good bd) (ha : Env.Agree L η η') : η'.Fits L := by
  refine ⟨fun p b hp hb => ?_, fun r T hr => ?_, fun y hy => ?_⟩
  · rw [← ha.world p hp, ← ha.world _ hb]
    exact h.up p b hp hb
  · obtain ⟨x, hx⟩ := h.decl r T hr
    have hw : η.world r.pos = η'.world r.pos := ha.world _ (Tree.HasRoot.has ⟨T, hr⟩)
    obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq (S' := η'.sem (η'.world r.pos) T) hw
      (by rw [← hw]; exact ha.sem (hg.supp r T hr)) x
    exact ⟨x', (ha.root r ⟨T, hr⟩).symm.trans (hx.trans (congrArg some hx'))⟩
  · obtain ⟨X, hX⟩ := hg.wit hy
    rw [← ha.get (hg.wit' hX).1]
    exact h.opened y hy

/-- ⭐**Into a new branch**, numbered by a fresh number, sent to a successor. -/
theorem pushB (h : η.Fits L) {bd : ℕ} (hg : L.Good bd) {m : Pos} (hm : L.Has m) {b : ℕ}
    (hb : L.FreshB b) (f : Bool) {v : M.frame.W} (hv : M.frame.R (η.world m) v) :
    (η.push (b :: m) v).Fits (L.add (b :: m) f) := by
  have hc : ¬ L.Has (b :: m) := fun h' => hb _ h' List.mem_cons_self
  have h' := h.agree hg (Env.Agree.push_self η hc v)
  refine ⟨fun p b' hp hb' => ?_, fun r T hr => h'.decl r T (Tree.entry_add hr),
    fun y hy => h'.opened y (Tree.opened_add hy)⟩
  rcases Tree.has_add hb' with e | hb'
  · have hpm : p = m := (List.cons.inj e).2
    rw [e, hpm]
    change M.frame.R (if m = b :: m then v else η.world m)
      (if b :: m = b :: m then v else η.world (b :: m))
    rw [if_neg (fun (e' : m = b :: m) => hc (e' ▸ hm)), if_pos rfl]
    exact hv
  · rcases Tree.has_add hp with rfl | hp
    · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) (hb _ hb')
    · exact h'.up p b' hp hb'

/-- ⭐**Into a new branch**, sent to a successor. -/
theorem push (h : η.Fits L) {bd : ℕ} (hg : L.Good bd) {m : Pos} (hm : L.Has m) (f : Bool)
    {v : M.frame.W} (hv : M.frame.R (η.world m) v) :
    (η.push (bd :: m) v).Fits (L.add (bd :: m) f) :=
  h.pushB hg hm (hg.freshB (Nat.le_refl _)) f hv

/-- ⭐**Opening a present content.** -/
theorem openW (h : η.Fits L) {y : Addr} (hs : (η.get η.ρ₀ y).isSome) : η.Fits (L.openW y) :=
  ⟨fun p b hp hb => h.up p b (Tree.has_openW hp) (Tree.has_openW hb),
    fun r T hr => h.decl r T (by rw [Tree.entry_openW] at hr; exact hr),
    fun z hz => (Tree.opened_openW hz).elim (h.opened z) (fun e => e ▸ hs)⟩

/-- ⭐**Evidence of presence is presence**: an opened content is present, and a held object of
    `◇⁰_y B` carries `y`'s presence. -/
theorem present (h : η.Fits L) {y : Addr} : L.Present y → (η.get η.ρ₀ y).isSome
  | .inl ho => h.opened y ho
  | .inr ⟨w, B, hw⟩ => by
      obtain ⟨x, -⟩ := Env.Fits.get h w (.opn y B) hw
      exact x.1

/-- The slot of the next bound name is no root, so setting it changes nothing on the tree. -/
theorem _root_.V14.Env.Agree.set_slot {Γ : Ctx} (η : Env M) (o : M.frame.Obj) :
    Env.Agree Γ.tree η (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o) :=
  ⟨fun _ _ => rfl, fun _ hr => (if_neg fun e =>
    Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ.tree) _ (e ▸ hr)).symm⟩

/-- ⭐**Under a binder**, the slot given an object of its type. -/
theorem set {Γ : Ctx} (h : η.Fits Γ.tree) (T : Ty) (hT : Γ.toView.WfTy T)
    (x : M.frame.Dom (η.world Γ.focus) (η.sem (η.world Γ.focus) T)) :
    (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩).Fits (Γ.bind T hT).tree := by
  have ha := Env.Agree.set_slot (Γ := Γ) η ⟨_, _, x⟩
  have h' := h.agree Γ.good ha
  have hs := (Tree.sk_modify (Layer.bindF Γ.sd T) (fun _ => rfl) Γ.tree Γ.focus).2
  refine ⟨fun p b hp hb => h'.up p b (hs.has _ hp) (hs.has _ hb), fun r U hr => ?_,
    fun y hy => h'.opened y (Tree.opened_modify (f := Layer.bindF Γ.sd T) (fun _ => rfl) hy)⟩
  rcases Tree.entry_bindF hr with ⟨rfl, rfl⟩ | hr
  · have e : η.sem (η.world Γ.focus) U =
        (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩).sem (η.world Γ.focus) U :=
        ha.sem (hT.supp Γ.good Γ.here)
    obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq rfl e x
    exact ⟨x', (if_pos rfl).trans (congrArg some hx')⟩
  · exact h'.decl r U hr

/-- ⭐**Pulled back along a map of trees.** -/
theorem pull (h : η.Fits L) {L₀ : Tree} {bd₀ : ℕ} (hg₀ : L₀.Good bd₀) {ρ : Pos → Pos}
    {ν : Root → Name} (hm : Tree.Moves ρ L₀ L ν) : (η.pull ρ ν).Fits L₀ := by
  have hal := η.along_pull ρ ν L₀.Has L₀.HasRoot
  refine ⟨fun p b hp hb => h.arrow (hm.up p b hp hb), fun r T hr => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := h.decl _ _ (hm.entry hr)
    obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq rfl (hal.sem0 (hg₀.supp r T hr)) x
    exact ⟨x', hx.trans (congrArg some hx')⟩
  · obtain ⟨X, hX⟩ := hg₀.wit hy
    rw [← hal.get0 (b' := η.ρ₀) (hg₀.wit' hX).1]
    exact h.opened _ (hm.opened hy)

end Env.Fits

/-! ## The values `ν`- and possible objects are built from -/

theorem Model.nuVal_some {w : M.frame.W} {G : M.Fam w}
    {I : M.frame.W → Option M.frame.Obj} {o : M.frame.Obj} (h : M.nuVal w G I = some o) :
    ∃ n : M.frame.Nec w G, o = ⟨w, .nu w G, n⟩ ∧
      ∀ v (hv : M.frame.R w v), I v = some ⟨w, G v hv, M.ev n v hv⟩ := by
  unfold Model.nuVal at h
  split_ifs at h with hc
  cases h
  exact ⟨hc.choose, rfl, hc.choose_spec⟩

theorem Model.diaVal_some {w : M.frame.W} {G : M.Fam w}
    {E : M.frame.W → Prop} {I : M.frame.W → Option M.frame.Obj} {o : M.frame.Obj}
    (h : M.diaVal w G E I = some o) :
    ∃ q : M.frame.Pos w G, o = ⟨w, .dia w G, q⟩ ∧ (∀ v, M.ext q v ↔ M.frame.R w v ∧ E v) ∧
      ∀ v (hv : M.ext q v), I v = some ⟨v, G v (M.ext_R q hv), M.cont q v hv⟩ := by
  unfold Model.diaVal at h
  split_ifs at h with hc
  cases h
  exact ⟨hc.choose, rfl, hc.choose_spec.1, hc.choose_spec.2⟩

/-- A `ν`-object's value depends on its values at the successors only. -/
theorem Model.nuVal_congr {w : M.frame.W} {G : M.Fam w}
    {I I' : M.frame.W → Option M.frame.Obj} (hI : ∀ v, M.frame.R w v → I v = I' v) :
    M.nuVal w G I = M.nuVal w G I' := by
  unfold Model.nuVal
  have e : (fun n : M.frame.Nec w G =>
      ∀ v (hv : M.frame.R w v), I v = some ⟨w, G v hv, M.ev n v hv⟩) =
      fun n => ∀ v (hv : M.frame.R w v), I' v = some ⟨w, G v hv, M.ev n v hv⟩ :=
    funext fun n => propext (forall_congr' fun v => forall_congr' fun hv => by rw [hI v hv])
  rw [e]

/-- A possible object's value depends on its extent and contents at the successors only. -/
theorem Model.diaVal_congr {w : M.frame.W} {G : M.Fam w}
    {E E' : M.frame.W → Prop} (hE : ∀ v, M.frame.R w v → (E v ↔ E' v))
    {I I' : M.frame.W → Option M.frame.Obj} (hI : ∀ v, M.frame.R w v → E v → I v = I' v) :
    M.diaVal w G E I = M.diaVal w G E' I' := by
  unfold Model.diaVal
  have e : (fun q : M.frame.Pos w G => (∀ v, M.ext q v ↔ M.frame.R w v ∧ E v) ∧
      ∀ v (hv : M.ext q v), I v = some ⟨v, G v (M.ext_R q hv), M.cont q v hv⟩) =
      fun q => (∀ v, M.ext q v ↔ M.frame.R w v ∧ E' v) ∧
        ∀ v (hv : M.ext q v), I' v = some ⟨v, G v (M.ext_R q hv), M.cont q v hv⟩ := by
    have hE' : ∀ v, (M.frame.R w v ∧ E v) ↔ (M.frame.R w v ∧ E' v) := fun v =>
      ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, (hE v h₁).mp h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, (hE v h₁).mpr h₂⟩⟩
    funext q
    refine propext ⟨fun ⟨h1, h2⟩ => ⟨fun v => (h1 v).trans (hE' v), fun v hv => ?_⟩,
      fun ⟨h1, h2⟩ => ⟨fun v => (h1 v).trans (hE' v).symm, fun v hv => ?_⟩⟩
    · rw [← hI v ((h1 v).mp hv).1 ((h1 v).mp hv).2]
      exact h2 v hv
    · have := (hE' v).mpr ((h1 v).mp hv)
      rw [hI v this.1 this.2]
      exact h2 v hv
  rw [e]

/-! ## Typed values -/

/-- A function application's predicate sits at the focus's world. -/
theorem Func.interp_world {η : Env M} : ∀ {V : View} {n : ℕ} (g : Func σ V n)
    {G : M.frame.FObj n}, Func.interp η g = some G → G.1 = η.world V.focus
  | _, _, .F _, _, h => by
      simp only [Func.interp] at h
      cases h
      rfl
  | _, _, .eval g _, _, h => by
      simp only [Func.interp] at h
      obtain ⟨G', hG', h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h'
      exact Func.interp_world g hG'

/-- ⭐**A term's value has its type's meaning** at the focus. -/
theorem Term.interp_typed {η : Env M} : ∀ {V : View} {T : Ty} (t : Term σ V T),
    η.Fits V.tree → ∀ {o : M.frame.Obj}, Term.interp η t = some o →
      ∃ x : M.frame.Dom (η.world V.focus) (η.sem (η.world V.focus) T), o = ⟨_, _, x⟩
  | V, _, .var v hv, hη, _, h => by
      obtain ⟨x, hx⟩ := Env.Fits.get hη v .base hv.2
      simp only [Term.interp] at h
      rw [hx] at h
      cases h
      have e : η.wsem η.ρ₀ v.pos = η.world V.focus := by rw [hv.1]; rfl
      exact Frame.Obj.eq_of_eq e (by rw [e]) x
  | V, _, .func f, _, _, h => by
      simp only [Term.interp] at h
      obtain ⟨⟨w, g⟩, hG, rfl⟩ := Option.map_eq_some_iff.mp h
      have e : w = η.world V.focus := Func.interp_world f hG
      subst e
      exact ⟨g Fin.elim0, rfl⟩
  | _, _, .unit, _, _, h => by
      simp only [Term.interp] at h
      cases h
      exact ⟨PUnit.unit, rfl⟩
  | _, _, .pair s t, hη, _, h => by
      simp only [Term.interp] at h
      obtain ⟨o₁, h₁, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨o₂, h₂, h''⟩ := Option.bind_eq_some_iff.mp h'
      obtain ⟨x₁, rfl⟩ := Term.interp_typed s hη h₁
      obtain ⟨x₂, rfl⟩ := Term.interp_typed t hη h₂
      simp only [Frame.Obj.pair, Frame.Obj.as_self, Option.map_some] at h''
      cases h''
      exact ⟨(x₁, x₂), rfl⟩
  | _, _, .nutm _, _, _, h => by
      simp only [Term.interp] at h
      obtain ⟨n, rfl, -⟩ := Model.nuVal_some h
      exact ⟨n, rfl⟩
  | _, _, .atm _ _ u, hη, _, h => by
      simp only [Term.interp] at h
      obtain ⟨o, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x, rfl⟩ := Term.interp_typed u hη hu
      exact ⟨x, rfl⟩
  | _, _, .opm y _ _ u, hη, _, h => by
      simp only [Term.interp] at h
      obtain ⟨o, hu, h'⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at h' with hs
      cases h'
      obtain ⟨x, rfl⟩ := Term.interp_typed u (hη.openW hs) hu
      exact ⟨⟨hs, x⟩, rfl⟩
  | _, _, .diatm _ _ _ _, _, _, h => by
      simp only [Term.interp] at h
      obtain ⟨q, rfl, -⟩ := Model.diaVal_some h
      exact ⟨q, rfl⟩

/-- ⭐**A pair of `◇⁰_y B` has a value when its body has one**: its evidence makes `y` present in
    every fitting environment (so fullness asks nothing of absent contents). -/
theorem Term.interp_opm {η : Env M} {V : View} {B : Ty} {y : Addr} {hy : ∃ X, V.tree.Wit y X}
    {hp : V.tree.Present y} (u : Term σ (V.openW y hy) B) (hη : η.Fits V.tree)
    (hu : (Term.interp η u).isSome) : (Term.interp η (Term.opm y hy hp u)).isSome := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hu
  simp only [Term.interp, ho, Option.bind_some, dif_pos (hη.present hp), Option.isSome_some]

/-- ⭐**In a full model every term has a value of its type.** -/
theorem Term.interp_some (hM : M.Full) {η : Env M} {V : View} {T : Ty} (t : Term σ V T)
    (hη : η.Fits V.tree) :
    ∃ x : M.frame.Dom (η.world V.focus) (η.sem (η.world V.focus) T),
      Term.interp η t = some ⟨_, _, x⟩ := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hM V T t η hη)
  obtain ⟨x, rfl⟩ := Term.interp_typed t hη ho
  exact ⟨x, ho⟩

end V14
