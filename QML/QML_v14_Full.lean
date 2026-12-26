import QML.QML_v14_Soundness

/-!
# QML v14 — a full model, and consistency

As V13's `Model.one` and `Proof.consistent`.  `Model.Full` is a condition on models (plan §7.3's
fallback), so soundness says something only if some model meets it.

* `Env.sem_push`: a `ν`- or `◇`-body's type, in the environment sending the term's own branch to
  `v`, means the family at `v` (`Env.semTy_abst`).
* `Model.one`: one world, reflexive, one object of each type; every possible object present
  everywhere.  ⭐`Model.one_full`: every term has a value there, by induction on terms.
* ⭐`Proof.consistent`: `⊥` has no proof in the root context.
* ⭐`Term.extent_held` (D18): a term of `◇A` denotes a possible object present just where the
  object it is built on is.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- ⭐**A body's type at a successor**: in the environment sending the term's own branch to `v`,
    a type the child supports means the family closed over the branch, at `v`. -/
theorem Env.sem_push {M : Model.{u} σ} (η : Env M) (V : Ctx) {B : Ty}
    (hB : V.child.tree.SuppTy B) (v : M.frame.W) :
    (η.push V.c v).sem B = (η.semB η.ρ₀ (B.abst 0 V.c)).inst 0 v := by
  have ag := Env.Agree.push_self η (V.not_has_bd V.focus) v
  unfold Env.sem
  rw [Env.ρ₀_push η (List.cons_ne_nil _ _), Env.semB_inst]
  exact Env.semTy_abst (if_pos rfl)
    (fun q hq hp => ag.world q ((Tree.has_add hp).resolve_left hq)) _ hB

/-! ## One world -/

/-- One reflexive world with one object of each type: a frame for every choice of axioms. -/
def Frame.one (σ : Signature) : Frame.{0} σ where
  W := PUnit
  R _ _ := True
  D _ := PUnit
  Nec _ _ := PUnit
  Pos _ _ := PUnit
  serial _ w := ⟨w, trivial⟩
  refl _ _ := trivial
  trans _ := fun _ _ => trivial
  symm _ := fun _ => trivial
  eucl _ := fun _ _ => trivial

/-- Its one object of each type. -/
def Frame.one.pt : (S : SemTy (Frame.one σ).W) → (w : (Frame.one σ).W) →
    (Frame.one σ).Dom w S
  | .base, _ => PUnit.unit
  | .unit, _ => PUnit.unit
  | .prod S T, w => (Frame.one.pt S w, Frame.one.pt T w)
  | .nu _, _ => PUnit.unit
  | .at v S, _ => Frame.one.pt S v
  | .atB _ S, w => Frame.one.pt S w
  | .dia _, _ => PUnit.unit

theorem Frame.one.eq : ∀ {S : SemTy (Frame.one σ).W} {w : (Frame.one σ).W}
    (x y : (Frame.one σ).Dom w S), x = y
  | .base, _, _, _ => rfl
  | .unit, _, _, _ => rfl
  | .prod _ _, _, x, y => Prod.ext (Frame.one.eq x.1 y.1) (Frame.one.eq x.2 y.2)
  | .nu _, _, _, _ => rfl
  | .at v S, _, x, y => Frame.one.eq (S := S) (w := v) x y
  | .atB _ S, w, x, y => Frame.one.eq (S := S) (w := w) x y
  | .dia _, _, _, _ => rfl

/-- Two objects of the same type are the same. -/
theorem Frame.one.obj_eq {o o' : (Frame.one σ).Obj} (h : o.2.1 = o'.2.1) : o = o' := by
  obtain ⟨⟨⟩, S, x⟩ := o
  obtain ⟨⟨⟩, S', x'⟩ := o'
  dsimp only at h
  subst h
  rw [Frame.one.eq x x']

/-- ⭐**A model for every choice of axioms**: every possible object present everywhere. -/
def Model.one (σ : Signature) : Model.{0} σ where
  frame := Frame.one σ
  relInterp _ _ _ := True
  funcInterp _ _ _ := PUnit.unit
  ev _ _ _ := Frame.one.pt _ _
  ev_inj _ := rfl
  ext _ _ := True
  ext_R _ _ _ := trivial
  cont _ v _ := Frame.one.pt _ v
  pos_inj _ _ := rfl
  ev_injK _ _ _ := rfl
  cont_injK _ _ _ _ _ := rfl
  ev_liftK _ _ _ := rfl
  cont_liftK _ _ _ _ := rfl

/-- Pairing in the one-point model: every possible object is the one object, present
    everywhere. -/
theorem Model.one_pairAt (w v : (Model.one σ).frame.W) (G H : SemTy (Model.one σ).frame.W) :
    (Model.one σ).PairAt w v G H :=
  ⟨fun _ _ _ _ => ⟨(PUnit.unit : PUnit.{1}), fun _ _ _ => trivial,
    fun _ _ => ⟨trivial, Frame.one.eq _ _⟩, fun _ _ => ⟨trivial, Frame.one.eq _ _⟩⟩,
    (PUnit.unit : PUnit.{1}), fun _ _ => trivial⟩

/-- Extension in the one-point model: the one necessary object. -/
theorem Model.one_extAt (w v : (Model.one σ).frame.W) (G : SemTy (Model.one σ).frame.W) :
    (Model.one σ).ExtAt w v G :=
  fun _ _ => ⟨(PUnit.unit : PUnit.{1}), fun _ _ _ => Frame.one.eq _ _⟩

/-- The one-world model satisfies every strong law's condition: each type has one object. -/
theorem Model.one_laws : (Model.one σ).Laws :=
  ⟨fun _ _ _ _ _ _ _ _ _ => ⟨(PUnit.unit : PUnit.{1}), fun _ => Frame.one.eq _ _⟩,
    fun _ _ _ _ _ _ _ _ _ => ⟨(PUnit.unit : PUnit.{1}), trivial, Frame.one.eq _ _⟩,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨(PUnit.unit : PUnit.{1}), fun _ _ _ => Frame.one.eq _ _⟩,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨(PUnit.unit : PUnit.{1}), fun _ _ => ⟨Iff.rfl, fun _ _ =>
      Frame.one.eq _ _⟩⟩,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨(PUnit.unit : PUnit.{1}), fun _ _ _ => Frame.one.eq _ _⟩,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨(PUnit.unit : PUnit.{1}), fun _ _ => ⟨Iff.rfl, fun _ _ =>
      Frame.one.eq _ _⟩⟩,
    fun _ _ V _ ws _ _ => ⟨ws (.free V.focus), trivial, fun _ =>
      ⟨(PUnit.unit : PUnit.{1}), fun _ => Frame.one.eq _ _⟩⟩,
    fun _ _ V _ ws _ _ => ⟨ws (.free V.focus), trivial, fun _ =>
      ⟨(PUnit.unit : PUnit.{1}), trivial, Frame.one.eq _ _⟩⟩,
    fun _ _ V _ ws _ _ => ⟨ws (.free V.focus), trivial, fun _ _ _ => rfl⟩,
    fun _ _ V _ ws _ _ => ⟨ws (.free V.focus), trivial, fun _ _ _ _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ _ x _ _ _ _ => ⟨x, fun _ _ => ⟨trivial, Frame.one.eq _ _⟩,
      fun _ hu => ⟨hu, rfl⟩⟩,
    fun _ _ V _ ws _ _ => ⟨ws (.free V.focus), trivial, fun x _ _ _ _ =>
      ⟨x, fun _ _ => ⟨trivial, Frame.one.eq _ _⟩, fun _ hu => ⟨hu, rfl⟩⟩⟩,
    fun _ _ _ _ _ _ _ _ _ _ x _ _ _ _ => ⟨x, fun _ _ => ⟨trivial, Frame.one.eq _ _⟩,
      fun _ hu => ⟨hu, rfl⟩⟩,
    fun _ _ _ _ _ _ _ _ _ _ => Model.one_pairAt _ _ _ _,
    fun _ _ V _ _ ws _ _ _ => ⟨ws (.free V.focus), trivial, Model.one_pairAt _ _ _ _⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => Model.one_pairAt _ _ _ _,
    fun _ _ _ _ _ _ _ _ => Model.one_extAt _ _ _,
    fun _ _ V _ ws _ _ => ⟨ws (.free V.focus), trivial, Model.one_extAt _ _ _⟩,
    fun _ _ _ _ _ _ _ _ _ _ => Model.one_extAt _ _ _⟩

/-! ## Every term has a value there -/

mutual
  theorem Func.interp_one : ∀ {V : Ctx} {n : ℕ} (g : Func σ V n) (η : Env (Model.one σ)),
      η.Fits V.tree → (Func.interp η g).isSome
    | _, _, .F _, _, _ => rfl
    | _, _, .eval g t, η, hη => by
        obtain ⟨⟨w, G⟩, hG⟩ := Option.isSome_iff_exists.mp (Func.interp_one g η hη)
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (Term.interp_one t η hη)
        obtain ⟨d, rfl⟩ := Term.interp_typed t hη ho
        simp only [Func.interp, hG, ho, Option.bind_some, Option.isSome_map]
        rw [show (⟨_, _, d⟩ : (Model.one σ).frame.Obj) = ⟨w, .base, d⟩ from rfl,
          Frame.Obj.as_self]
        rfl

  theorem Term.interp_one : ∀ {V : Ctx} {T : Ty} (t : Term σ V T) (η : Env (Model.one σ)),
      η.Fits V.tree → (Term.interp η t).isSome
    | _, _, .var v hv, η, hη => by
        obtain ⟨x, hx⟩ := hη.get v .base hv.2
        simp only [Term.interp, hx]
        rfl
    | _, _, .func f, η, hη => by
        simp only [Term.interp, Option.isSome_map]
        exact Func.interp_one f η hη
    | _, _, .unit, _, _ => rfl
    | _, _, .pair s t, η, hη => by
        obtain ⟨o₁, h₁⟩ := Option.isSome_iff_exists.mp (Term.interp_one s η hη)
        obtain ⟨o₂, h₂⟩ := Option.isSome_iff_exists.mp (Term.interp_one t η hη)
        obtain ⟨a, rfl⟩ := Term.interp_typed s hη h₁
        obtain ⟨b, rfl⟩ := Term.interp_typed t hη h₂
        rw [Term.interp_pair h₁ h₂]
        rfl
    | V, _, .nutm t, η, hη => by
        simp only [Term.interp]
        unfold Model.nuVal
        split
        · rfl
        rename_i hn
        refine absurd ⟨PUnit.unit, fun v hv => ?_⟩ hn
        have hf := hη.push V.good V.here hv
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (Term.interp_one t _ hf)
        obtain ⟨x, rfl⟩ := Term.interp_typed t hf ho
        change Term.interp _ t = _
        rw [ho]
        exact congrArg some (Frame.one.obj_eq (Env.sem_push η V (Term.suppTy t) v))
    | _, _, .atm _ _ u, η, hη => by
        simp only [Term.interp, Option.isSome_map]
        exact Term.interp_one u η hη
    | V, _, .diatm x hx _ u, η, hη => by
        have present : ∀ v, ((η.push V.c v).get (V.contC x)).isSome := fun v => by
          obtain ⟨X, hX⟩ := hx
          obtain ⟨p, hp⟩ := hη.get x _ hX.2
          have eg : (η.push V.c v).get x = η.get x := by
            rw [(Env.Agree.push_self η (V.not_has_bd V.focus) v).get (V.good.ref hX.2).1]
          simp only [Env.get, eg, hp, Option.bind_some]
          exact Option.isSome_iff_exists.mpr ⟨_, Model.stepObj_dia _ p _ trivial⟩
        simp only [Term.interp]
        unfold Model.diaVal
        split
        · rfl
        rename_i hn
        refine absurd ⟨PUnit.unit, fun v => ⟨fun _ => ⟨trivial, present v⟩, fun _ => trivial⟩,
          fun v _ => ?_⟩ hn
        have hf := (hη.push V.good V.here (v := v) trivial).openW (y := V.contC x)
          (present v)
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (Term.interp_one u _ hf)
        obtain ⟨y, rfl⟩ := Term.interp_typed u hf ho
        change Term.interp _ u = _
        rw [ho]
        exact congrArg some (Frame.one.obj_eq
          (Env.sem_push η V (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u)) v))
end

/-- ⭐**The one-world model is full.** -/
theorem Model.one_full : (Model.one σ).Full := fun _ _ t η hη => Term.interp_one t η hη

/-! ## No new extents -/

/-- ⭐**No new extents** (D18): the possible object a term of `◇A` denotes is present just where
    the object it is built on is, among the worlds accessible from here. -/
theorem Term.extent_held {M : Model.{u} σ} {η : Env M} {V : Ctx} (hη : η.Fits V.tree) {A : Ty}
    (t : Term σ V (.dia A)) {o : M.frame.Obj} (ht : Term.interp η t = some o) :
    ∃ (q : M.frame.Pos (η.world V.focus) (η.semB η.ρ₀ A))
      (w : M.frame.W) (G : SemTy M.frame.W) (p : M.frame.Pos w G),
      o = ⟨η.world V.focus, .dia _, q⟩ ∧ η.get t.diaHeld = some ⟨w, .dia G, p⟩ ∧
      ∀ v, M.ext q v ↔ M.frame.R (η.world V.focus) v ∧ M.ext p v := by
  obtain ⟨X, hX⟩ := t.diaHeld_ty
  obtain ⟨p, hp⟩ := hη.get _ _ hX.2
  have hp' : η.get t.diaHeld = some ⟨_, .dia (η.semB η.ρ₀ X), p⟩ := hp
  rw [Term.interp_dia] at ht
  obtain ⟨q, rfl, he, -⟩ := Model.diaVal_some ht
  refine ⟨q, _, _, p, rfl, hp', fun v => (he v).trans (and_congr_right fun _ => ?_)⟩
  have eg : (η.push V.c v).get t.diaHeld = η.get t.diaHeld := by
    rw [(Env.Agree.push_self η (V.not_has_bd V.focus) v).get (V.good.ref hX.2).1]
  have hw : (η.push V.c v).world V.c = v := if_pos rfl
  simp only [Env.get, eg, hp', Option.bind_some]
  by_cases hpv : M.ext p v
  · rw [Model.stepObj_dia _ p _ (by rw [hw]; exact hpv)]
    simp [hpv]
  · rw [Model.stepObj_dia_neg _ p _ (by rw [hw]; exact hpv)]
    simp [hpv]

/-! ## Consistency -/

/-- The root context: one empty layer. -/
def Tree.root : Tree := [([], {})]

theorem Tree.at_root {p : Pos} {ℓ : Layer} (h : Tree.root.at p = some ℓ) : p = [] ∧ ℓ = {} := by
  simp only [Tree.root, Tree.at] at h
  split_ifs at h with e
  exact ⟨e, (Option.some.inj h).symm⟩

theorem Tree.entry_root (r : Root) : Tree.root.entry r = none := by
  obtain ⟨p, n | d⟩ := r <;> simp only [Tree.entry, Tree.root, Tree.at] <;> split_ifs <;> rfl

/-- ⭐**The root context**: one empty layer, the focus on it. -/
def Ctx.root : Ctx where
  tree := Tree.root
  bd := 0
  focus := []
  good :=
    { boxes := fun _ ⟨_, h⟩ d hd => by
        rw [(Tree.at_root h).1] at hd
        cases hd
      opened := fun _ _ h y hy => by
        rw [(Tree.at_root h).2] at hy
        cases hy
      supp := fun r T h => by rw [Tree.entry_root] at h; cases h
      wf := fun r T h => by rw [Tree.entry_root] at h; cases h
      root := ⟨{}, if_pos rfl⟩
      parent := fun _ _ ⟨_, h⟩ => absurd (Tree.at_root h).1 (List.cons_ne_nil _ _) }
  here := ⟨{}, if_pos rfl⟩

/-- ⭐**The calculus is consistent**: `⊥` has no proof from no hypotheses at the root. -/
theorem Proof.consistent : ¬ Nonempty (Proof σ Ctx.root [] .bot) := by
  rintro ⟨p⟩
  have hfit : (⟨fun _ => PUnit.unit, fun _ => none⟩ : Env (Model.one σ)).Fits Ctx.root.tree := by
    refine ⟨fun _ _ _ _ => trivial, fun r T h => ?_, fun y ⟨_, h, hy⟩ => ?_⟩
    · change Tree.root.entry r = some T at h
      rw [Tree.entry_root] at h
      cases h
    · rw [(Tree.at_root h).2] at hy
      cases hy
  exact Proof.sound Model.one_full Model.one_laws p _ hfit fun _ h => by cases h

end V14
