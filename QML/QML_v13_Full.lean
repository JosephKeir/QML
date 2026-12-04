import QML.QML_v13_Soundness

/-!
# QML v13 — every term has a value (`Model.full`)

Spec D15, §5.17.  A model interprets only the combinators; that every term has a value in every
fitting environment is a theorem, proved by **compiling** terms to combinators (`Term.compiles`).

* ⭐**Keeping** (`Tree.Keep`): a route along which a necessary or possible object of one position is
  read at another, with the same values at every successor.  A step is 4's duplication along a move,
  or 5's side operation against one.  `Tree.Keep.sem`: in every fitting environment, the kept object
  exists.
* ⭐`View.keep_of_arrow`: whatever moves up a term's own (frozen) branch keeps its objects to the
  focus.  B needs nothing: nothing moves back out of that branch.
* A **support** (`Supp`) is a tree of references with their types; a reference (`Rf`) is an address
  at the focus, or an object kept there (`Model.keepTo`).
* ⭐`View.Body.exit`: in a term's body every address of the new branch is a necessary object's value
  read from below, or the opened content, followed by steps that stay.  So the body's support is
  read off necessary objects of the focus (`BSupp`) and the content.
* `boxtm t` is `boxMap` of the body's combinator applied to the necessary tuple, and `diatm y t` the
  same with `strength` and `diaMap`, over the possible object kept at the focus (`View.Poss.base`).
* ⭐`Model.full`, hence soundness in every model (`Proof.sound_model`) and consistency
  (`Proof.consistent`); and no new extents (`Term.extent_held`, D18).
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Routes that keep objects -/

/-- ⭐**A route keeping objects from `p` to `r`**: duplication along a move (4), or the side
    operation against one (5). -/
inductive Tree.Keep (L : Tree) : Pos → Pos → Prop
  | refl (p : Pos) : Keep L p p
  | dup (h4 : ModalSys.Four = true) {p q r : Pos} : L.Arrow p q → Keep L q r → Keep L p r
  | side (h5 : ModalSys.Five = true) {p q r : Pos} : L.Arrow q p → Keep L q r → Keep L p r

theorem Tree.Keep.sk {L L' : Tree} (h : L.Sk L') {p q : Pos} (hk : L.Keep p q) : L'.Keep p q := by
  induction hk with
  | refl p => exact .refl p
  | dup h4 ha _ ih => exact .dup h4 (h.arrow ha) ih
  | side h5 ha _ ih => exact .side h5 (h.arrow ha) ih

namespace View

theorem free_push_ne {V : View} {p : Pos} (h : (V.push true).tree.Free p) : p ≠ V.new := by
  obtain ⟨ℓ, h, hf⟩ := h
  rintro rfl
  change Tree.at (V.tree.add V.new true) V.new = _ at h
  rw [Tree.at_add, if_pos rfl] at h
  cases h
  cases hf

/-- ⭐**Whatever moves up a term's own branch keeps its objects to the focus.** -/
theorem keep_of_arrow {V : View} {p : Pos} (h : (V.push true).tree.Arrow p V.new)
    (hp : p ≠ V.new) : V.tree.Keep p V.focus := by
  suffices ∀ a b, (V.push true).tree.Arrow a b → b = V.new → a ≠ V.new →
      V.tree.Keep a V.focus from this p _ h rfl hp
  intro a b hab
  induction hab with
  | @up p b _ _ =>
      intro e _
      obtain ⟨-, rfl⟩ := List.cons.inj e
      exact .refl _
  | refl _ _ => intro e h; exact absurd e h
  | symm _ _ hpq _ => intro e hq; exact absurd ((View.arrow_frozen hpq).2 e) hq
  | @trans h4 p q r hpq _ ih₁ ih₂ =>
      intro er hp
      by_cases hq : q = V.new
      · exact ih₁ hq hp
      · exact .dup h4 ((View.arrow_frozen hpq).1 hp hq) (ih₂ er hq)
  | @eucl h5 p q r _ hpq _ _ ih₂ =>
      intro er hqn
      have hp : p ≠ V.new := fun e => hqn ((View.arrow_frozen hpq).2 e)
      exact .side h5 ((View.arrow_frozen hpq).1 hp hqn) (ih₂ er hp)

/-- Staying at a term's own branch needs T. -/
theorem T_of_arrow_new {V : View} (h : (V.push true).tree.Arrow V.new V.new) :
    ModalSys.T = true := by
  suffices ∀ a b, (V.push true).tree.Arrow a b → a = V.new → b = V.new → ModalSys.T = true from
    this _ _ h rfl rfl
  intro a b hab
  induction hab with
  | @up p b _ _ =>
      intro ea eb
      subst ea
      exact absurd (congrArg List.length eb) (by simp)
  | refl hT _ => intro _ _; exact hT
  | symm _ hq _ _ => intro ea _; exact absurd ea (View.free_push_ne hq)
  | trans _ hpq _ ih₁ _ => intro ea _; exact ih₁ ea ((View.arrow_frozen hpq).2 ea)
  | eucl _ hq _ _ _ _ => intro ea _; exact absurd ea (View.free_push_ne hq)

/-- ⭐**A route up a term's own branch, from below**, needs 4, and keeps to the focus. -/
theorem keep_of_keep {V : View} {p : Pos} (h : (V.push true).tree.Keep p V.new) (hp : p ≠ V.new) :
    ModalSys.Four = true ∧ V.tree.Keep p V.focus := by
  suffices ∀ a b, (V.push true).tree.Keep a b → b = V.new → a ≠ V.new →
      ModalSys.Four = true ∧ V.tree.Keep a V.focus from this _ _ h rfl hp
  intro a b hab
  induction hab with
  | refl _ => intro e h; exact absurd e h
  | @dup h4 p q r hpq _ ih =>
      intro er hp
      by_cases hq : q = V.new
      · subst hq
        exact ⟨h4, View.keep_of_arrow hpq hp⟩
      · exact ⟨h4, .dup h4 ((View.arrow_frozen hpq).1 hp hq) (ih er hq).2⟩
  | @side h5 p q r hqp _ ih =>
      intro er hp
      by_cases hq : q = V.new
      · exact absurd ((View.arrow_frozen hqp).2 hq) hp
      · obtain ⟨h4, hk⟩ := ih er hq
        exact ⟨h4, .side h5 ((View.arrow_frozen hqp).1 hq hp) hk⟩

/-- ⭐**The tree of a term's body**: a frozen branch at the focus, with only `O` opened there. -/
structure Body (V : View) (L : Tree) (O : List VarSymb) : Prop where
  sk : L.Sk (V.push true).tree
  entry : ∀ r e, L.entry r = some e → (V.push true).tree.entry r = some e
  opened : ∀ z, L.Opened z → z ∈ O ∨ (z.pos ≠ V.new ∧ V.tree.Opened z)
  pos : ∀ z ∈ O, z.pos = V.new

/-- An address of a body, off its branch, is one of the old tree. -/
theorem Body.ref {V : View} {L : Tree} {O : List VarSymb} (hB : V.Body L O) :
    ∀ {v : VarSymb} {T : VarType}, L.Ref v T → v.pos ≠ V.new → V.tree.Ref v T
  | .root r, _, h, hp => by
      have hent : ∀ {e}, L.entry r = some e → V.tree.entry r = some e := fun he =>
        (Tree.entry_add (hB.entry _ _ he)).2
      rcases h with h | ⟨h, ho⟩
      · exact Or.inl (hent h)
      · refine Or.inr ⟨hent h, ?_⟩
        rcases hB.opened _ ho with hO | ⟨_, ho⟩
        · exact absurd (hB.pos _ hO) hp
        · exact ho
  | .step _ .fst, _, h, hp => h.imp fun _ h => hB.ref h hp
  | .step _ .snd, _, h, hp => h.imp fun _ h => hB.ref h hp
  | .step v (.box l), _, h, hp => by
      have ha := hB.sk.arrow h.2
      have hv : v.pos ≠ V.new := fun e => hp ((View.arrow_frozen ha).2 e)
      exact ⟨hB.ref h.1 hv, (View.arrow_frozen ha).1 hv hp⟩
  | .step v (.dia l), _, h, hp => by
      have ha := hB.sk.arrow h.2.1
      have hv : v.pos ≠ V.new := fun e => hp ((View.arrow_frozen ha).2 e)
      refine ⟨hB.ref h.1 hv, (View.arrow_frozen ha).1 hv hp, ?_⟩
      rcases hB.opened _ h.2.2 with hO | ⟨_, ho⟩
      · exact absurd (hB.pos _ hO) hp
      · exact ho

/-- `boxtm`'s body. -/
theorem body_push (V : View) : V.Body (V.push true).tree [] where
  sk := .refl _
  entry _ _ h := h
  opened _ hz := Or.inr ⟨(Tree.opened_add hz).1, (Tree.opened_add hz).2⟩
  pos _ h := by cases h

/-- `diatm`'s body. -/
theorem body_pushW (V : View) (y : VarSymb) (hy : ∃ X, V.Poss y X) :
    V.Body (V.pushW y hy).tree [y] where
  sk := (Tree.sk_modify (Layer.openF y) (fun _ => rfl) _ _).2
  entry r e h := by
    change Tree.entry ((V.push true).tree.modify (Layer.openF y) V.new) r = _ at h
    rw [Tree.entry_openF] at h
    exact h
  opened z hz := by
    rcases Tree.opened_openF hz with rfl | hz
    · exact Or.inl List.mem_cons_self
    · exact Or.inr ⟨(Tree.opened_add hz).1, (Tree.opened_add hz).2⟩
  pos z hz := by
    obtain rfl := List.mem_singleton.mp hz
    obtain ⟨X, hX⟩ := hy
    exact hX.1.1

end View

/-! ## Kept objects -/

/-- `m` at `w` keeps `n`: `w`'s successors are `n`'s world's, with the same values. -/
def Model.KeepsN (M : Model.{u} σ) {E : VarType} {w w' : M.frame.W} (m : M.frame.Nec E w)
    (n : M.frame.Nec E w') : Prop :=
  ∀ u (hu : M.frame.R w u), ∃ hp : M.frame.R w' u, M.necEval m u hu = M.necEval n u hp

/-- `m` at `w` keeps `q`: present at `w`'s successors where `q` is, with the same contents. -/
def Model.KeepsP (M : Model.{u} σ) {E : VarType} {w w' : M.frame.W} (m : M.frame.Pos E w)
    (q : M.frame.Pos E w') : Prop :=
  (∀ u, M.posExt m u ↔ M.frame.R w u ∧ M.posExt q u) ∧
    ∀ u hm hq, M.posVal m u hm = M.posVal q u hq

noncomputable section

open Classical in
/-- ⭐**An object kept at the world `w`**: the necessary object there with the same values, the
    possible object there with the same contents, if there is one. -/
def Model.keepTo (M : Model.{u} σ) (w : M.frame.W) : M.frame.Obj → Option M.frame.Obj
  | ⟨_, .VTypeBox E, n⟩ =>
      if h : ∃ m : M.frame.Nec E w, M.KeepsN m n then some ⟨w, .VTypeBox E, h.choose⟩ else none
  | ⟨_, .VTypeDia E, q⟩ =>
      if h : ∃ m : M.frame.Pos E w, M.KeepsP m q then some ⟨w, .VTypeDia E, h.choose⟩ else none
  | _ => none

end

theorem Model.keepTo_box {w w' : M.frame.W} {E : VarType} {n : M.frame.Nec E w'}
    {m : M.frame.Nec E w} (hm : M.KeepsN m n) :
    M.keepTo w ⟨w', .VTypeBox E, n⟩ = some ⟨w, .VTypeBox E, m⟩ := by
  have hex : ∃ m : M.frame.Nec E w, M.KeepsN m n := ⟨m, hm⟩
  have hc : hex.choose = m := M.nec_inj fun u hu => by
    obtain ⟨_, e₁⟩ := hex.choose_spec u hu
    obtain ⟨_, e₂⟩ := hm u hu
    exact e₁.trans e₂.symm
  simp only [Model.keepTo]
  rw [dif_pos hex, hc]

theorem Model.keepTo_dia {w w' : M.frame.W} {E : VarType} {q : M.frame.Pos E w'}
    {m : M.frame.Pos E w} (hm : M.KeepsP m q) :
    M.keepTo w ⟨w', .VTypeDia E, q⟩ = some ⟨w, .VTypeDia E, m⟩ := by
  have hex : ∃ m : M.frame.Pos E w, M.KeepsP m q := ⟨m, hm⟩
  have hc : hex.choose = m := M.pos_inj (fun u => (hex.choose_spec.1 u).trans (hm.1 u).symm)
    fun u h₁ h₂ => (hex.choose_spec.2 u h₁ ((hex.choose_spec.1 u).mp h₁).2).trans
      (hm.2 u h₂ ((hm.1 u).mp h₂).2).symm
  simp only [Model.keepTo]
  rw [dif_pos hex, hc]

theorem Model.keepTo_box_inv {w : M.frame.W} {o : M.frame.Obj} {E : VarType}
    {m : M.frame.Nec E w} (h : M.keepTo w o = some ⟨w, .VTypeBox E, m⟩) :
    ∃ (w' : M.frame.W) (n : M.frame.Nec E w'), o = ⟨w', .VTypeBox E, n⟩ ∧ M.KeepsN m n := by
  obtain ⟨w', T, n⟩ := o
  cases T with
  | VTypeBox E' =>
      simp only [Model.keepTo] at h
      by_cases hex : ∃ m : M.frame.Nec E' w, M.KeepsN m n
      · rw [dif_pos hex] at h
        have h' := Option.some.inj h
        obtain rfl : E' = E := VarType.VTypeBox.inj (congrArg (fun o : M.frame.Obj => o.2.1) h')
        refine ⟨w', n, rfl, ?_⟩
        rw [← Frame.Obj.mk_inj h']
        exact hex.choose_spec
      · rw [dif_neg hex] at h
        cases h
  | VTypeDia E' =>
      simp only [Model.keepTo] at h
      by_cases hex : ∃ m : M.frame.Pos E' w, M.KeepsP m n
      · rw [dif_pos hex] at h
        cases congrArg (fun o : M.frame.Obj => o.2.1) (Option.some.inj h)
      · rw [dif_neg hex] at h
        cases h
  | Var => cases h
  | VTypeOne => cases h
  | VTypeProd _ _ => cases h

theorem Model.keepTo_dia_inv {w : M.frame.W} {o : M.frame.Obj} {E : VarType}
    {m : M.frame.Pos E w} (h : M.keepTo w o = some ⟨w, .VTypeDia E, m⟩) :
    ∃ (w' : M.frame.W) (q : M.frame.Pos E w'), o = ⟨w', .VTypeDia E, q⟩ ∧ M.KeepsP m q := by
  obtain ⟨w', T, q⟩ := o
  cases T with
  | VTypeDia E' =>
      simp only [Model.keepTo] at h
      by_cases hex : ∃ m : M.frame.Pos E' w, M.KeepsP m q
      · rw [dif_pos hex] at h
        have h' := Option.some.inj h
        obtain rfl : E' = E := VarType.VTypeDia.inj (congrArg (fun o : M.frame.Obj => o.2.1) h')
        refine ⟨w', q, rfl, ?_⟩
        rw [← Frame.Obj.mk_inj h']
        exact hex.choose_spec
      · rw [dif_neg hex] at h
        cases h
  | VTypeBox E' =>
      simp only [Model.keepTo] at h
      by_cases hex : ∃ m : M.frame.Nec E' w, M.KeepsN m q
      · rw [dif_pos hex] at h
        cases congrArg (fun o : M.frame.Obj => o.2.1) (Option.some.inj h)
      · rw [dif_neg hex] at h
        cases h
  | Var => cases h
  | VTypeOne => cases h
  | VTypeProd _ _ => cases h

/-- ⭐**Along a route, objects are kept**, in every fitting environment. -/
theorem Tree.Keep.sem {L : Tree} {p f : Pos} (hk : L.Keep p f) {η : Env M} (hη : η.Fits L) :
    (∀ u, M.frame.R (η.world f) u → M.frame.R (η.world p) u) ∧
    (∀ {E : VarType} (n : M.frame.Nec E (η.world p)), ∃ m : M.frame.Nec E (η.world f),
      M.KeepsN m n) ∧
    (∀ {E : VarType} (q : M.frame.Pos E (η.world p)), ∃ m : M.frame.Pos E (η.world f),
      M.KeepsP m q) := by
  induction hk with
  | refl p =>
      exact ⟨fun _ h => h, fun n => ⟨n, fun _ hu => ⟨hu, rfl⟩⟩,
        fun q => ⟨q, fun _ => ⟨fun h => ⟨M.posExt_R q h, h⟩, And.right⟩, fun _ _ _ => rfl⟩⟩
  | @dup h4 p q r hpq _ ih =>
      have hR := hη.arrow hpq
      obtain ⟨hs, hn, hpo⟩ := ih
      refine ⟨fun u hu => M.frame.trans h4 hR (hs u hu), fun n => ?_, fun q₀ => ?_⟩
      · obtain ⟨m, hm⟩ := hn (M.necEval (M.ops.necDup h4 n) _ hR : M.frame.Nec _ _)
        refine ⟨m, fun u hu => ?_⟩
        obtain ⟨hp, e⟩ := hm u hu
        exact ⟨M.frame.trans h4 hR hp, e.trans (M.necDup_eval h4 n _ hR u hp)⟩
      · obtain ⟨m, he, hv⟩ := hpo (M.necEval (M.ops.posDup h4 q₀) _ hR : M.frame.Pos _ _)
        refine ⟨m, fun u => ?_, fun u h₁ h₂ => ?_⟩
        · rw [he u, M.posDup_ext h4 q₀ _ hR u]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs u h.1, h.2⟩⟩
        · have h₃ := (he u).mp h₁
          exact (hv u h₁ h₃.2).trans (M.posDup_val h4 q₀ _ hR u h₃.2 h₂)
  | @side h5 p q r hqp _ ih =>
      have hR := hη.arrow hqp
      obtain ⟨hs, hn, hpo⟩ := ih
      refine ⟨fun u hu => M.frame.eucl h5 hR (hs u hu), fun n => ?_, fun q₀ => ?_⟩
      · obtain ⟨m, hm⟩ := hn (M.ops.necSide h5 hR n)
        refine ⟨m, fun u hu => ?_⟩
        obtain ⟨hp, e⟩ := hm u hu
        exact ⟨M.frame.eucl h5 hR hp, e.trans (M.necSide_eval h5 hR n u hp)⟩
      · obtain ⟨m, he, hv⟩ := hpo (M.ops.posSide h5 hR q₀)
        refine ⟨m, fun u => ?_, fun u h₁ h₂ => ?_⟩
        · rw [he u, M.posSide_ext h5 hR q₀ u]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs u h.1, h.2⟩⟩
        · have h₃ := (he u).mp h₁
          exact (hv u h₁ h₃.2).trans (M.posSide_val h5 hR q₀ u h₃.2 h₂)

/-! ## Supports -/

/-- ⭐**A reference** at the focus: an address there, or a necessary or possible object kept
    there. -/
inductive Rf : Type where
  | addr (a : VarSymb)
  | kept (e : VarSymb)

/-- The object of a reference, at the world `w`. -/
noncomputable def Rf.get (η : Env M) (w : M.frame.W) : Rf → Option M.frame.Obj
  | .addr a => η.get a
  | .kept e => (η.get e).bind (M.keepTo w)

/-- The reference has its type at the position `f`. -/
def Rf.Typed (L : Tree) (f : Pos) : Rf → VarType → Prop
  | .addr a, A => a.pos = f ∧ L.Ref a A
  | .kept e, A => L.Ref e A ∧ L.Keep e.pos f ∧ ∃ E, A = .VTypeBox E ∨ A = .VTypeDia E

theorem Rf.get_kept {η : Env M} {w : M.frame.W} {e : VarSymb} {o' : M.frame.Obj}
    (h : (Rf.kept e).get η w = some o') : ∃ o, η.get e = some o ∧ M.keepTo w o = some o' :=
  Option.bind_eq_some_iff.mp h

/-- ⭐**A support**: the references a term reads, with their types. -/
inductive Supp : Type where
  | none
  | leaf (a : Rf) (A : VarType)
  | node (S₁ S₂ : Supp)

/-- The type of a support's values. -/
def Supp.ty : Supp → VarType
  | .none => .VTypeOne
  | .leaf _ A => A
  | .node S₁ S₂ => .VTypeProd S₁.ty S₂.ty

/-- Every reference of the support has its type at `f`. -/
def Supp.Typed (L : Tree) (f : Pos) : Supp → Prop
  | .none => True
  | .leaf a A => a.Typed L f A
  | .node S₁ S₂ => S₁.Typed L f ∧ S₂.Typed L f

noncomputable section

/-- ⭐**The support's values** at the world `w`. -/
def Supp.val (η : Env M) (w : M.frame.W) : (S : Supp) → Option (M.frame.Dom S.ty w)
  | .none => some PUnit.unit
  | .leaf a A => (a.get η w).bind (Frame.Obj.as w A)
  | .node S₁ S₂ => (Supp.val η w S₁).bind fun x => (Supp.val η w S₂).map fun y =>
      ((x, y) : M.frame.Dom S₁.ty w × M.frame.Dom S₂.ty w)

end

/-- A typed support has values in a fitting environment. -/
theorem Supp.val_some {η : Env M} {L : Tree} (hη : η.Fits L) {f : Pos} :
    ∀ {S : Supp}, S.Typed L f → ∃ x, Supp.val η (η.world f) S = some x
  | .none, _ => ⟨_, rfl⟩
  | .leaf (.addr a) A, ⟨hl, hr⟩ => by
      subst hl
      obtain ⟨x, hx⟩ := (hη.get a).1 A hr
      exact ⟨x, by simp only [Supp.val, Rf.get, hx, Option.bind_some, Frame.Obj.as_mk]⟩
  | .leaf (.kept e) A, ⟨hr, hk, E, hE⟩ => by
      obtain ⟨x, hx⟩ := (hη.get e).1 A hr
      obtain ⟨-, hn, hp⟩ := hk.sem hη
      rcases hE with rfl | rfl
      · obtain ⟨m, hm⟩ := hn x
        refine ⟨m, ?_⟩
        simp only [Supp.val, Rf.get, hx, Option.bind_some]
        rw [Model.keepTo_box hm, Option.bind_some, Frame.Obj.as_mk]
      · obtain ⟨m, hm⟩ := hp x
        refine ⟨m, ?_⟩
        simp only [Supp.val, Rf.get, hx, Option.bind_some]
        rw [Model.keepTo_dia hm, Option.bind_some, Frame.Obj.as_mk]
  | .node S₁ S₂, ⟨h₁, h₂⟩ => by
      obtain ⟨x, hx⟩ := Supp.val_some hη h₁
      obtain ⟨y, hy⟩ := Supp.val_some hη h₂
      refine ⟨((x, y) : M.frame.Dom S₁.ty _ × M.frame.Dom S₂.ty _), ?_⟩
      simp only [Supp.val, hx, hy, Option.bind_some, Option.map_some]

theorem Frame.Obj.as_some {F : Frame.{u} σ} {w : F.W} {T : VarType} {o : F.Obj}
    {x : F.Dom T w} (h : Frame.Obj.as w T o = some x) : o = ⟨w, T, x⟩ := by
  obtain ⟨w', T', y⟩ := o
  unfold Frame.Obj.as at h
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [Option.some.injEq, cast_eq] at h
  subst h
  rfl

theorem Supp.val_node_some {η : Env M} {w : M.frame.W} {S₁ S₂ : Supp}
    {x : M.frame.Dom (Supp.node S₁ S₂).ty w} (h : Supp.val η w (.node S₁ S₂) = some x) :
    Supp.val η w S₁ = some x.1 ∧ Supp.val η w S₂ = some x.2 := by
  simp only [Supp.val] at h
  cases h₁ : Supp.val η w S₁ with
  | none => rw [h₁] at h; cases h
  | some x₁ =>
      rw [h₁, Option.bind_some] at h
      cases h₂ : Supp.val η w S₂ with
      | none => rw [h₂] at h; cases h
      | some x₂ =>
          rw [h₂, Option.map_some, Option.some.injEq] at h
          subst h
          exact ⟨rfl, rfl⟩

/-- An object of a typed support leaf. -/
theorem Supp.val_leaf_some {η : Env M} {w : M.frame.W} {a : Rf} {A : VarType}
    {x : M.frame.Dom A w} (h : Supp.val η w (.leaf a A) = some x) :
    a.get η w = some ⟨w, A, x⟩ := by
  simp only [Supp.val] at h
  cases ha : a.get η w with
  | none => rw [ha] at h; cases h
  | some o =>
      rw [ha, Option.bind_some] at h
      rw [Frame.Obj.as_some h]

/-! ## Necessary tuples -/

/-- A support of necessary objects: each reference, through its map, gives an object of `□E`. -/
inductive BSupp (σ : Signature) : Type where
  | none
  | leaf (e : Rf) {A : VarType} (E : VarType) (K : Comb σ A (.VTypeBox E))
  | node (B₁ B₂ : BSupp σ)

/-- As a support. -/
def BSupp.toSupp : BSupp σ → Supp
  | .none => .none
  | .leaf e (A := A) _ _ => .leaf e A
  | .node B₁ B₂ => .node B₁.toSupp B₂.toSupp

/-- The type of the values inside. -/
def BSupp.uty : BSupp σ → VarType
  | .none => .VTypeOne
  | .leaf _ E _ => E
  | .node B₁ B₂ => .VTypeProd B₁.uty B₂.uty

/-- ⭐**The necessary tuple**: necessary objects paired into one (`boxPair`, `boxUnit`). -/
def BSupp.tuple : (B : BSupp σ) → Comb σ B.toSupp.ty (.VTypeBox B.uty)
  | .none => .boxUnit
  | .leaf _ _ K => K
  | .node B₁ B₂ => .comp (.boxPair _ _) (.pair (.comp B₁.tuple .fst) (.comp B₂.tuple .snd))

/-- The values inside necessary objects at a successor. -/
def BSupp.atv (M : Model.{u} σ) : (B : BSupp σ) → {w : M.frame.W} →
    M.frame.Dom B.toSupp.ty w → (v : M.frame.W) → M.frame.R w v → M.frame.Dom B.uty v
  | .none, _, _, _, _ => PUnit.unit
  | .leaf _ _ K, w, x, v, hv => M.necEval (Comb.eval M.frame M.ops K w x) v hv
  | .node B₁ B₂, _, x, v, hv =>
      ((BSupp.atv M B₁ (x : M.frame.Dom B₁.toSupp.ty _ × M.frame.Dom B₂.toSupp.ty _).1 v hv,
        BSupp.atv M B₂ (x : M.frame.Dom B₁.toSupp.ty _ × M.frame.Dom B₂.toSupp.ty _).2 v hv) :
        M.frame.Dom B₁.uty v × M.frame.Dom B₂.uty v)

/-- The necessary tuple's value at a successor is the tuple of values there. -/
theorem BSupp.tuple_eval (M : Model.{u} σ) :
    ∀ (B : BSupp σ) {w : M.frame.W} (x : M.frame.Dom B.toSupp.ty w) (v : M.frame.W)
      (hv : M.frame.R w v),
      M.necEval (Comb.eval M.frame M.ops B.tuple w x) v hv = B.atv M x v hv
  | .none, _, _, _, _ => rfl
  | .leaf _ _ _, _, _, _, _ => rfl
  | .node B₁ B₂, _, x, v, hv => by
      simp only [BSupp.tuple, Comb.eval]
      rw [M.necPair_eval, BSupp.tuple_eval M B₁, BSupp.tuple_eval M B₂]
      rfl

/-! ## A body's support, read off the focus -/

/-- ⭐**Where an address of a term's body comes from**: a necessary object's value read from below
    (kept at the focus), or the opened content, followed by steps that stay. -/
theorem View.Body.exit (M : Model.{u} σ) {V : View} {L : Tree} {O : List VarSymb} {X : VarType}
    (hB : V.Body L O) (hO : ∀ y ∈ O, L.Wit y X) :
    ∀ (c : VarSymb) {C : VarType}, L.Ref c C → c.pos = V.new →
      ∃ (B : BSupp σ) (P : Comb σ (.VTypeProd B.uty X) C),
        B.toSupp.Typed V.tree V.focus ∧
        ∀ (η : Env M) (x : M.frame.Dom B.toSupp.ty (η.world V.focus)),
          Supp.val η (η.world V.focus) B.toSupp = some x →
          ∀ v (hv : M.frame.R (η.world V.focus) v) (z : M.frame.Dom X v),
            (∀ y ∈ O, (η.push V.new v).get y = some ⟨v, X, z⟩) →
            (η.push V.new v).get c = some ⟨v, C, Comb.eval M.frame M.ops P v
              ((B.atv M x v hv, z) : M.frame.Dom B.uty v × M.frame.Dom X v)⟩
  | .root r, _, h, hp => by
      exfalso
      have hent : ∃ e, L.entry r = some e := by rcases h with h | ⟨h, -⟩ <;> exact ⟨_, h⟩
      obtain ⟨e, he⟩ := hent
      exact (Tree.entry_add (hB.entry _ _ he)).1 hp
  | .step u .fst, C, ⟨_, h⟩, hp => by
      obtain ⟨B, P, hB', e⟩ := hB.exit M hO u h hp
      refine ⟨B, .comp .fst P, hB', fun η x hx v hv z hz => ?_⟩
      rw [Env.get_step, e η x hx v hv z hz, Option.bind_some]
      rfl
  | .step u .snd, C, ⟨_, h⟩, hp => by
      obtain ⟨B, P, hB', e⟩ := hB.exit M hO u h hp
      refine ⟨B, .comp .snd P, hB', fun η x hx v hv z hz => ?_⟩
      rw [Env.get_step, e η x hx v hv z hz, Option.bind_some]
      rfl
  | .step u (.box l), C, ⟨h, ha⟩, hp => by
      change l = V.new at hp
      subst hp
      have ha' := hB.sk.arrow ha
      by_cases hu : u.pos = V.new
      · have hT := View.T_of_arrow_new (by rw [hu] at ha'; exact ha')
        obtain ⟨B, P, hB', e⟩ := hB.exit M hO u h hu
        refine ⟨B, .comp (.here hT C) P, hB', fun η x hx v hv z hz => ?_⟩
        rw [Env.get_step, e η x hx v hv z hz, Option.bind_some]
        simp only [Step.to]
        rw [Env.push_self, M.stepObj_box _ (M.frame.refl hT v)]
        simp only [Comb.eval]
        rw [M.necHere_eval]
      · have hk := View.keep_of_arrow ha' hu
        have hr := hB.ref h hu
        refine ⟨.leaf (.kept u) C (.id _), .fst, ⟨hr, hk, C, Or.inl rfl⟩,
          fun η x hx v hv z _ => ?_⟩
        obtain ⟨o, ho, hk'⟩ := Rf.get_kept (Supp.val_leaf_some hx)
        obtain ⟨w', n, rfl, hm⟩ := Model.keepTo_box_inv hk'
        obtain ⟨hp, e⟩ := hm v hv
        rw [Env.get_step, Env.get_push_old η v hr, ho, Option.bind_some]
        simp only [Step.to]
        rw [Env.push_self, M.stepObj_box n hp, ← e]
        rfl
  | .step u (.dia l), C, ⟨h, ha, ho⟩, hp => by
      change l = V.new at hp
      subst hp
      rcases hB.opened _ ho with hO' | ⟨hn, -⟩
      · obtain rfl : X = C := (hO _ hO').unique_ref ⟨h, ha, ho⟩
        exact ⟨.none, .snd, trivial, fun η x hx v hv z hz => hz _ hO'⟩
      · exact absurd rfl hn

/-- ⭐**A body's support, read off the focus**: necessary objects there, and the opened content. -/
theorem View.Body.supp (M : Model.{u} σ) {V : View} {L : Tree} {O : List VarSymb} {X : VarType}
    (hB : V.Body L O) (hO : ∀ y ∈ O, L.Wit y X) :
    ∀ (S' : Supp), S'.Typed L V.new →
      ∃ (B : BSupp σ) (P : Comb σ (.VTypeProd B.uty X) S'.ty),
        B.toSupp.Typed V.tree V.focus ∧
        ∀ (η : Env M) (x : M.frame.Dom B.toSupp.ty (η.world V.focus)),
          Supp.val η (η.world V.focus) B.toSupp = some x →
          ∀ v (hv : M.frame.R (η.world V.focus) v) (z : M.frame.Dom X v),
            (∀ y ∈ O, (η.push V.new v).get y = some ⟨v, X, z⟩) →
            Supp.val (η.push V.new v) v S' = some (Comb.eval M.frame M.ops P v
              ((B.atv M x v hv, z) : M.frame.Dom B.uty v × M.frame.Dom X v))
  | .none, _ => ⟨.none, .unit _, trivial, fun _ _ _ _ _ _ _ => rfl⟩
  | .node S₁ S₂, ⟨h₁, h₂⟩ => by
      obtain ⟨B₁, P₁, hB₁, e₁⟩ := hB.supp M hO S₁ h₁
      obtain ⟨B₂, P₂, hB₂, e₂⟩ := hB.supp M hO S₂ h₂
      refine ⟨.node B₁ B₂,
        .pair (.comp P₁ (.pair (.comp .fst .fst) .snd)) (.comp P₂ (.pair (.comp .snd .fst) .snd)),
        ⟨hB₁, hB₂⟩, fun η x hx v hv z hz => ?_⟩
      obtain ⟨hx₁, hx₂⟩ := Supp.val_node_some hx
      simp only [Supp.val, e₁ η _ hx₁ v hv z hz, e₂ η _ hx₂ v hv z hz, Option.bind_some,
        Option.map_some]
      rfl
  | .leaf (.addr c) C, ⟨hc, hr⟩ => by
      obtain ⟨B, P, hB', e⟩ := hB.exit M hO c hr hc
      refine ⟨B, P, hB', fun η x hx v hv z hz => ?_⟩
      simp only [Supp.val, Rf.get, e η x hx v hv z hz, Option.bind_some, Frame.Obj.as_mk]
  | .leaf (.kept c) C, ⟨hr, hk, E, hE⟩ => by
      by_cases hc : c.pos = V.new
      · obtain ⟨B, P, hB', e⟩ := hB.exit M hO c hr hc
        refine ⟨B, P, hB', fun η x hx v hv z hz => ?_⟩
        simp only [Supp.val, Rf.get, e η x hx v hv z hz, Option.bind_some]
        rcases hE with rfl | rfl
        · rw [Model.keepTo_box (fun _ hu => ⟨hu, rfl⟩), Option.bind_some, Frame.Obj.as_mk]
        · rw [Model.keepTo_dia ⟨fun _ => ⟨fun h => ⟨M.posExt_R _ h, h⟩, And.right⟩,
            fun _ _ _ => rfl⟩, Option.bind_some, Frame.Obj.as_mk]
      · obtain ⟨h4, hk'⟩ := View.keep_of_keep (hk.sk hB.sk) hc
        have hr' := hB.ref hr hc
        rcases hE with rfl | rfl
        · refine ⟨.leaf (.kept c) (.VTypeBox E) (.boxDup h4 E), .fst,
            ⟨hr', hk', E, Or.inl rfl⟩, fun η x hx v hv z _ => ?_⟩
          obtain ⟨o, ho, hk''⟩ := Rf.get_kept (Supp.val_leaf_some hx)
          obtain ⟨w', n, rfl, hm⟩ := Model.keepTo_box_inv hk''
          simp only [Supp.val, Rf.get, Env.get_push_old η v hr', ho, Option.bind_some]
          rw [Model.keepTo_box (m := (M.necEval (M.ops.necDup h4 x) v hv : M.frame.Nec E v))
            fun u hu => ?_, Option.bind_some, Frame.Obj.as_mk]
          · rfl
          · obtain ⟨hp, e⟩ := hm u (M.frame.trans h4 hv hu)
            exact ⟨hp, (M.necDup_eval h4 x v hv u hu).trans e⟩
        · refine ⟨.leaf (.kept c) (.VTypeDia E) (.diaDup h4 E), .fst,
            ⟨hr', hk', E, Or.inr rfl⟩, fun η x hx v hv z _ => ?_⟩
          obtain ⟨o, ho, hk''⟩ := Rf.get_kept (Supp.val_leaf_some hx)
          obtain ⟨w', q, rfl, he, hval⟩ := Model.keepTo_dia_inv hk''
          simp only [Supp.val, Rf.get, Env.get_push_old η v hr', ho, Option.bind_some]
          rw [Model.keepTo_dia (m := (M.necEval (M.ops.posDup h4 x) v hv : M.frame.Pos E v))
            ⟨fun u => ?_, fun u h₁ h₂ => ?_⟩, Option.bind_some, Frame.Obj.as_mk]
          · rfl
          · rw [M.posDup_ext h4 x v hv u, he u]
            exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, M.frame.trans h4 hv h.1, h.2⟩⟩
          · have h₃ := (M.posDup_ext h4 x v hv u).mp h₁
            exact (M.posDup_val h4 x v hv u h₁ h₃.2).trans (hval u h₃.2 h₂)

/-- ⭐**The possible object that a term is built on**, kept at the focus. -/
theorem View.Poss.base (M : Model.{u} σ) {V : View} {y : VarSymb} {X : VarType}
    (hy : V.Poss y X) : ∃ S : Rf, S.Typed V.tree V.focus (.VTypeDia X) ∧
      ∀ (η : Env M) (p : M.frame.Pos X (η.world V.focus)),
        Supp.val η (η.world V.focus) (.leaf S (.VTypeDia X)) = some p →
          ∀ v, M.frame.R (η.world V.focus) v →
            (((η.push V.new v).get y).isSome ↔ M.posExt p v) ∧
            ∀ he : M.posExt p v, (η.push V.new v).get y = some ⟨v, X, M.posVal p v he⟩ := by
  obtain ⟨x, rfl, hx, hr, ha⟩ := hy.held
  refine ⟨.kept x, ⟨hr, View.keep_of_arrow ha hx, X, Or.inr rfl⟩, fun η p hp v hv => ?_⟩
  obtain ⟨o, ho, hk⟩ := Rf.get_kept (Supp.val_leaf_some hp)
  obtain ⟨w', q, rfl, he, hval⟩ := Model.keepTo_dia_inv hk
  have hget : (η.push V.new v).get (.step x (.dia V.new)) =
      M.stepObj v ⟨w', .VTypeDia X, q⟩ (.dia V.new) := by
    rw [Env.get_step, Env.get_push_old η v hr, ho, Option.bind_some]
    simp only [Step.to]
    rw [Env.push_self]
  have hpq : M.posExt p v ↔ M.posExt q v := (he v).trans ⟨And.right, fun h => ⟨hv, h⟩⟩
  rw [hget]
  refine ⟨(Model.stepObj_dia_isSome q _).trans hpq.symm, fun hpe => ?_⟩
  rw [M.stepObj_dia_pos q (hpq.mp hpe), hval v hpe (hpq.mp hpe)]

/-! ## Compiling terms -/

mutual
  /-- Function applications compile: a support, and the combinator of the remaining arguments. -/
  theorem Func.compiles (M : Model.{u} σ) : ∀ {V : View} {n : ℕ}
      (g : Func σ V n), ∃ (S : Supp)
        (Φ : (B : VarType) → Comb σ B S.ty → (Fin n → Comb σ B .Var) → Comb σ B .Var),
        S.Typed V.tree V.focus ∧
        ∀ (η : Env M), η.Fits V.tree → ∀ (x : M.frame.Dom S.ty (η.world V.focus)),
          Supp.val η (η.world V.focus) S = some x →
          ∃ F : (Fin n → M.frame.D (η.world V.focus)) → M.frame.D (η.world V.focus),
            Func.interp η g = some ⟨_, F⟩ ∧
            ∀ (B : VarType) (k : Comb σ B S.ty) (args : Fin n → Comb σ B .Var)
              (y : M.frame.Dom B (η.world V.focus)),
              Comb.eval M.frame M.ops k _ y = x →
              Comb.eval M.frame M.ops (Φ B k args) _ y =
                F (fun i => Comb.eval M.frame M.ops (args i) _ y)
    | _, _, .F f => ⟨.none, fun _ _ args => .func f.1 fun i => args (Fin.cast f.2 i), trivial,
        fun _ _ _ _ => ⟨_, rfl, fun _ _ _ _ _ => rfl⟩⟩
    | _, _, .eval g t => by
        obtain ⟨S₁, Φ, h₁, e₁⟩ := Func.compiles M g
        obtain ⟨S₂, G, h₂, e₂⟩ := Term.compiles M t
        refine ⟨.node S₁ S₂, fun B k args => Φ B (.comp .fst k) (Fin.cons (.comp G (.comp .snd k))
          args), ⟨h₁, h₂⟩, fun η hη x hx => ?_⟩
        obtain ⟨hx₁, hx₂⟩ := Supp.val_node_some hx
        obtain ⟨F, hF, hev⟩ := e₁ η hη _ hx₁
        have ht := e₂ η hη _ _ rfl hx₂
        refine ⟨fun args => F (Fin.cons (Comb.eval M.frame M.ops G _ x.2) args), ?_,
          fun B k args y hy => ?_⟩
        · simp only [Func.interp, hF, ht, Option.bind_some, Frame.Obj.as_mk, Option.map_some]
        · rw [hev B (.comp .fst k) _ y (by simp only [Comb.eval, hy])]
          congr 1
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero, Comb.eval, hy]
          · simp only [Fin.cons_succ]

  /-- ⭐**Every term compiles**: a support at the focus, and a combinator, such that in every fitting
      environment the term's value is the combinator applied to the support's values. -/
  theorem Term.compiles (M : Model.{u} σ) : ∀ {V : View} {T : VarType}
      (t : Term σ V T), ∃ (S : Supp) (G : Comb σ S.ty T), S.Typed V.tree V.focus ∧
        ∀ (η : Env M), η.Fits V.tree → ∀ (w : M.frame.W) (x : M.frame.Dom S.ty w),
          w = η.world V.focus → Supp.val η w S = some x →
          Term.interp η t = some ⟨w, T, Comb.eval M.frame M.ops G w x⟩
    | _, _, .var v hv =>
        ⟨.leaf (.addr v) .Var, .id _, hv, fun _ _ _ _ _ hx => Supp.val_leaf_some hx⟩
    | V, _, .func f => by
        obtain ⟨S, Φ, hS, e⟩ := Func.compiles M f
        refine ⟨S, Φ S.ty (.id _) Fin.elim0, hS, fun η hη w x hw hx => ?_⟩
        subst hw
        obtain ⟨F, hF, hev⟩ := e η hη x hx
        simp only [Term.interp, hF, Option.map_some]
        rw [hev S.ty (.id _) Fin.elim0 x rfl]
        congr 3
        exact congrArg F (funext fun i => i.elim0)
    | V, _, .unit => ⟨.none, .unit _, trivial, fun η _ w x hw _ => by subst hw; rfl⟩
    | V, _, .pair s t => by
        obtain ⟨S₁, G₁, h₁, e₁⟩ := Term.compiles M s
        obtain ⟨S₂, G₂, h₂, e₂⟩ := Term.compiles M t
        refine ⟨.node S₁ S₂, .pair (.comp G₁ .fst) (.comp G₂ .snd), ⟨h₁, h₂⟩,
          fun η hη w x hw hx => ?_⟩
        obtain ⟨hx₁, hx₂⟩ := Supp.val_node_some hx
        simp only [Term.interp, e₁ η hη w _ hw hx₁, e₂ η hη w _ hw hx₂, Option.bind_some,
          Frame.Obj.pair, Frame.Obj.as_mk, Option.map_some]
        rfl
    | V, _, .boxtm (A := A) s => by
        obtain ⟨S', G', hS', e'⟩ := Term.compiles M s
        obtain ⟨B, P, hB, hex⟩ := (View.body_push V).supp M (X := .VTypeOne)
          (fun _ h => by cases h) S' hS'
        refine ⟨B.toSupp, .comp (.boxMap (.comp G' (.comp P (.pair (.id _) (.unit _))))) B.tuple,
          hB, fun η hη w x hw hx => ?_⟩
        subst hw
        set n₀ := Comb.eval M.frame M.ops
          (.comp (.boxMap (.comp G' (.comp P (.pair (.id _) (.unit _))))) B.tuple) _ x
        have key : ∀ v (hv : M.frame.R (η.world V.focus) v),
            Term.interp (η.push V.new v) s = some ⟨v, A, M.necEval n₀ v hv⟩ := by
          intro v hv
          rw [e' (η.push V.new v) (hη.push true hv) v _ (Env.push_self η _ v).symm
            (hex η x hx v hv PUnit.unit fun _ h => by cases h)]
          simp only [n₀, Comb.eval]
          rw [M.necMap_eval, BSupp.tuple_eval]
          rfl
        simp only [Term.interp]
        exact Model.boxVal_eq n₀ key
    | V, _, .diatm (A := A) y hy s => by
        obtain ⟨X, hyp⟩ := id hy
        obtain ⟨S', G', hS', e'⟩ := Term.compiles M s
        obtain ⟨S₀, hS₀, hQ⟩ := View.Poss.base M hyp
        obtain ⟨B, P, hB, hex⟩ := (View.body_pushW V y hy).supp M (X := X) (fun z hz => by
          obtain rfl := List.mem_singleton.mp hz
          exact (View.le_openW _ z _).tree.wit hyp.1.2) S' hS'
        refine ⟨.node B.toSupp (.leaf S₀ (.VTypeDia X)),
          .comp (.diaMap (.comp G' P)) (.comp (.strength _ _) (.pair (.comp B.tuple .fst) .snd)),
          ⟨hB, hS₀⟩, fun η hη w xx hw hxx => ?_⟩
        subst hw
        obtain ⟨hxb, hxp⟩ := Supp.val_node_some hxx
        have hp := hQ η _ hxp
        set p : M.frame.Pos X (η.world V.focus) := xx.2
        set q₀ := Comb.eval M.frame M.ops
          (.comp (.diaMap (.comp G' P)) (.comp (.strength _ _) (.pair (.comp B.tuple .fst) .snd)))
          _ xx
        have hext : ∀ v, M.posExt q₀ v ↔ M.posExt p v := fun v => by
          simp only [q₀, Comb.eval]
          rw [M.posMap_ext, M.posStrength_ext]
        have key : ∀ v (he : M.posExt p v), Term.interp (η.push V.new v) s =
            some ⟨v, A, Comb.eval M.frame M.ops G' v (Comb.eval M.frame M.ops P v
              ((B.atv M xx.1 v (M.posExt_R p he), M.posVal p v he) :
                M.frame.Dom B.uty v × M.frame.Dom X v))⟩ := by
          intro v he
          have hR := M.posExt_R p he
          have hfit : (η.push V.new v).Fits (V.pushW y hy).tree :=
            (hη.push true hR).openW _ ((hp v hR).1.mpr he)
          exact e' (η.push V.new v) hfit v _ (Env.push_self η _ v).symm
            (hex η xx.1 hxb v hR _ fun z hz => by
              obtain rfl := List.mem_singleton.mp hz
              exact (hp v hR).2 he)
        have hval : ∀ v (hv : M.posExt q₀ v), Term.interp (η.push V.new v) s =
            some ⟨v, A, M.posVal q₀ v hv⟩ := by
          intro v hv
          rw [key v ((hext v).mp hv)]
          simp only [q₀, Comb.eval]
          rw [M.posMap_val, Comb.eval, M.posStrength_val]
          simp only [BSupp.tuple_eval]
          rfl
        simp only [Term.interp]
        exact Model.diaVal_eq q₀ (fun v => (hext v).trans
          ⟨fun h => ⟨M.posExt_R p h, (hp v (M.posExt_R p h)).1.mpr h⟩,
            fun h => (hp v h.1).1.mp h.2⟩) hval
end

/-- ⭐**Every model gives every term a value** in every fitting environment: the combinators make
    `Model.Full` a theorem. -/
theorem Model.full (M : Model.{u} σ) : M.Full := by
  intro V T t η hη
  obtain ⟨S, G, hS, e⟩ := Term.compiles M t
  obtain ⟨x, hx⟩ := Supp.val_some hη hS
  rw [e η hη _ x rfl hx]
  rfl

/-- ⭐⭐**Soundness in every model**, for every choice of axioms. -/
theorem Proof.sound_model (M : Model.{u} σ) {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ}
    (p : Proof σ Γ H φ) : ∀ η : Env M, η.Fits Γ.tree → (∀ x ∈ H, x.1.tree.Le Γ.tree) →
      (∀ x ∈ H, sat η x.2) → sat η φ :=
  p.sound M.full

/-- ⭐**The calculus is consistent**, for every choice of axioms. -/
theorem Proof.consistent : ¬ Nonempty (Proof σ (Ctx.root []) [] .bot) :=
  Proof.consistent_of (Model.one σ).full

/-- ⭐**No new extents** (spec D18): a possible object that a term denotes is present just where one
    held in the tree, kept at the focus, is present, among the worlds accessible from here. -/
theorem Term.extent_held {η : Env M} {V : View} (hη : η.Fits V.tree) {A : VarType}
    (t : Term σ V (.VTypeDia A)) : ∃ (x : VarSymb) (X : VarType)
      (p : M.frame.Pos X (η.world x.pos)) (q : M.frame.Pos A (η.world V.focus)),
      V.tree.Ref x (.VTypeDia X) ∧ V.tree.Keep x.pos V.focus ∧
      η.get x = some ⟨_, .VTypeDia X, p⟩ ∧ Term.interp η t = some ⟨_, .VTypeDia A, q⟩ ∧
      ∀ v, M.posExt q v ↔ M.frame.R (η.world V.focus) v ∧ M.posExt p v := by
  cases t with
  | diatm y hy s =>
      obtain ⟨q, hq⟩ := Term.interp_typed M.full hη (Term.diatm y hy s)
      obtain ⟨X, hX⟩ := id hy
      obtain ⟨x, rfl, hx, hr, ha⟩ := hX.held
      obtain ⟨p, hp⟩ := (hη.get x).1 _ hr
      refine ⟨x, X, p, q, hr, View.keep_of_arrow ha hx, hp, hq, fun v => ?_⟩
      have h := hq
      simp only [Term.interp] at h
      obtain ⟨q', hq', he, -⟩ := Model.diaVal_some h
      obtain rfl := Frame.Obj.mk_inj hq'
      rw [he v, Env.get_step, Env.get_push_old η v hr, hp, Option.bind_some]
      simp only [Step.to]
      rw [Env.push_self, Model.stepObj_dia_isSome]

end V13
