import QML.QML_v14_Completeness
import QML.QML_v14_Full

/-!
# QML v14 — conservativity over propositional modal logic

`docs/v12-metatheory-todo.md` §9 item 5; `docs/v14-plan.md` §8 item 4.  The propositional modal
formulas (`PForm`: atoms, `⊥`, `→`, `∧`, `∨`, `□`) are translated into V14 (`PForm.tr`): an atom
is a relation symbol of arity `0`, `□` is `WFF.box` (`ν` then `goto`), `◇` is `¬□¬`.  Read in
Kripke models whose frames satisfy the weak axioms' conditions of the flags in force (`KModel`):

* ⭐**Every V14 model is a Kripke model** (`Model.toK`), with the same worlds, arrows and atoms,
  and a translated formula holds in it just where it is satisfied (`PForm.sat_tr`).
* ⭐**Every Kripke model is a V14 model** (`Model.kripke`): one object of each type at each world,
  possible objects present at every successor.  It is full and satisfies every strong law
  (`Model.kripke_full`, `Model.kripke_laws`), whatever the flags.
* ⭐**Conservativity** (`PForm.proves_iff`): a translated formula is a theorem at the root just
  when it is valid on every Kripke frame of the flags' weak axioms.  So the propositional
  fragment of every system is ordinary propositional modal logic for its frames (K, D, T, B, 4,
  5 and their combinations; their completeness for those frames is the textbook result), and the
  strong laws add nothing to it.

Metatheory: classical.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Propositional modal logic -/

/-- ⭐**A Kripke model for the flags**: a frame with the weak axioms' conditions, and atoms. -/
structure KModel (σ : Signature) where
  W : Type u
  R : W → W → Prop
  serial : ModalSys.D = true → ∀ w, ∃ v, R w v
  refl : ModalSys.T = true → ∀ w, R w w
  trans : ModalSys.Four = true → ∀ {a b c : W}, R a b → R b c → R a c
  symm : ModalSys.B = true → ∀ {a b : W}, R a b → R b a
  eucl : ModalSys.Five = true → ∀ {a b c : W}, R a b → R a c → R b c
  val : {r : σ.RelSyms // σ.relArity r = 0} → W → Prop

/-- ⭐**Propositional modal formulas**, over the relation symbols of arity `0`. -/
inductive PForm (σ : Signature) : Type where
  | atom (p : {r : σ.RelSyms // σ.relArity r = 0})
  | bot
  | imp (φ ψ : PForm σ)
  | and (φ ψ : PForm σ)
  | or (φ ψ : PForm σ)
  | box (φ : PForm σ)

namespace PForm

/-- `¬φ`. -/
abbrev neg (φ : PForm σ) : PForm σ := .imp φ .bot

/-- `◇φ := ¬□¬φ`. -/
abbrev dia (φ : PForm σ) : PForm σ := .neg (.box φ.neg)

/-- ⭐**Truth at a world of a Kripke model.** -/
def holds (K : KModel.{u} σ) : PForm σ → K.W → Prop
  | .atom p, w => K.val p w
  | .bot, _ => False
  | .imp φ ψ, w => holds K φ w → holds K ψ w
  | .and φ ψ, w => holds K φ w ∧ holds K ψ w
  | .or φ ψ, w => holds K φ w ∨ holds K ψ w
  | .box φ, w => ∀ v, K.R w v → holds K φ v

/-- ⭐**The translation**: at any context, `□` as `WFF.box`. -/
def tr : PForm σ → (Γ : Ctx) → WFF σ Γ
  | .atom p, _ => .atom (.R p)
  | .bot, _ => .bot
  | .imp φ ψ, Γ => .imp (φ.tr Γ) (ψ.tr Γ)
  | .and φ ψ, Γ => .and (φ.tr Γ) (ψ.tr Γ)
  | .or φ ψ, Γ => .or (φ.tr Γ) (ψ.tr Γ)
  | .box φ, Γ => WFF.box (φ.tr (WFF.boxCtx Γ))

end PForm

/-! ## Every V14 model is a Kripke model -/

/-- ⭐**A V14 model's Kripke model**: its worlds, arrows and nullary relations. -/
def Model.toK (M : Model.{u} σ) : KModel.{u} σ where
  W := M.frame.W
  R := M.frame.R
  serial := M.frame.serial
  refl := M.frame.refl
  trans := M.frame.trans
  symm := M.frame.symm
  eucl := M.frame.eucl
  val p w := M.relInterp p.1 w fun i => Fin.elim0 (Fin.cast p.2 i)

/-- ⭐**A translated formula is satisfied just where it holds in the Kripke model.** -/
theorem PForm.sat_tr {M : Model.{u} σ} :
    ∀ (φ : PForm σ) {Γ : Ctx} (η : Env M), sat η (φ.tr Γ) ↔ φ.holds M.toK (η.world Γ.focus)
  | .atom p, Γ, η => by
      simp only [PForm.tr, sat, Rel.interp, Option.some.injEq, exists_eq_left', PForm.holds]
      rfl
  | .bot, _, _ => Iff.rfl
  | .imp φ ψ, _, η => imp_congr (φ.sat_tr η) (ψ.sat_tr η)
  | .and φ ψ, _, η => and_congr (φ.sat_tr η) (ψ.sat_tr η)
  | .or φ ψ, _, η => or_congr (φ.sat_tr η) (ψ.sat_tr η)
  | .box φ, Γ, η => by
      refine forall_congr' fun v => imp_congr Iff.rfl ?_
      refine (φ.sat_tr (η.push (Γ.newAt Γ.focus) v)).trans ?_
      have hw : (η.push (Γ.newAt Γ.focus) v).world (WFF.boxCtx Γ).focus = v := if_pos rfl
      rw [hw]

/-! ## Every Kripke model is a V14 model -/

/-- ⭐**A Kripke model's frame**: one object of each type at each world. -/
def Frame.kripke (K : KModel.{u} σ) : Frame.{u} σ where
  W := K.W
  R := K.R
  D _ := PUnit
  Nec _ _ := PUnit
  Pos _ _ := PUnit
  serial := K.serial
  refl := K.refl
  trans := K.trans
  symm := K.symm
  eucl := K.eucl

namespace Frame.kripke

variable {K : KModel.{u} σ}

/-- Its one object of each type. -/
def pt : (S : SemTy (Frame.kripke K).W) → (w : (Frame.kripke K).W) → (Frame.kripke K).Dom w S
  | .base, _ => PUnit.unit
  | .unit, _ => PUnit.unit
  | .prod S T, w => (pt S w, pt T w)
  | .nu _, _ => PUnit.unit
  | .at v S, _ => pt S v
  | .atB _ S, w => pt S w
  | .dia _, _ => PUnit.unit

theorem eq : ∀ {S : SemTy (Frame.kripke K).W} {w : (Frame.kripke K).W}
    (x y : (Frame.kripke K).Dom w S), x = y
  | .base, _, _, _ => rfl
  | .unit, _, _, _ => rfl
  | .prod _ _, _, x, y => Prod.ext (eq x.1 y.1) (eq x.2 y.2)
  | .nu _, _, _, _ => rfl
  | .at v S, _, x, y => eq (S := S) (w := v) x y
  | .atB _ S, w, x, y => eq (S := S) (w := w) x y
  | .dia _, _, _, _ => rfl

/-- Two objects of the same world and type are the same. -/
theorem obj_eq {w w' : (Frame.kripke K).W} {S S' : SemTy (Frame.kripke K).W}
    (x : (Frame.kripke K).Dom w S) (x' : (Frame.kripke K).Dom w' S') (hw : w = w')
    (hS : S = S') : (⟨w, S, x⟩ : (Frame.kripke K).Obj) = ⟨w', S', x'⟩ := by
  subst hw hS
  rw [eq x x']

end Frame.kripke

/-- ⭐**A Kripke model as a V14 model**: one object of each type at each world, every possible
    object present at every successor; the nullary relations its atoms. -/
def Model.kripke (K : KModel.{u} σ) : Model.{u} σ where
  frame := Frame.kripke K
  relInterp r w _ := ∃ h : σ.relArity r = 0, K.val ⟨r, h⟩ w
  funcInterp _ _ _ := PUnit.unit
  ev _ _ _ := Frame.kripke.pt _ _
  ev_inj _ := rfl
  ext {w} _ _ v := K.R w v
  ext_R _ _ h := h
  cont _ v _ := Frame.kripke.pt _ v
  pos_inj _ _ := rfl
  ev_injK _ _ _ := rfl
  cont_injK _ _ _ _ _ := rfl
  ev_liftK _ _ _ := rfl
  cont_liftK _ _ _ _ := rfl

/-- Its Kripke model is the one it came from. -/
theorem PForm.holds_kripke_toK (K : KModel.{u} σ) :
    ∀ (φ : PForm σ) (w : K.W), φ.holds (Model.kripke K).toK w ↔ φ.holds K w
  | .atom p, _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨p.2, h⟩⟩
  | .bot, _ => Iff.rfl
  | .imp φ ψ, w => imp_congr (holds_kripke_toK K φ w) (holds_kripke_toK K ψ w)
  | .and φ ψ, w => and_congr (holds_kripke_toK K φ w) (holds_kripke_toK K ψ w)
  | .or φ ψ, w => or_congr (holds_kripke_toK K φ w) (holds_kripke_toK K ψ w)
  | .box φ, _ => forall_congr' fun v => imp_congr Iff.rfl (holds_kripke_toK K φ v)

/-- Pairing in the Kripke model: every possible object is the one object, present at every
    successor. -/
theorem Model.kripke_pairAt (K : KModel.{u} σ) (w v : (Model.kripke K).frame.W)
    (G H : SemTy (Model.kripke K).frame.W) : (Model.kripke K).PairAt w v G H :=
  ⟨fun _ _ _ _ => ⟨PUnit.unit, fun _ hu _ => hu, fun _ hu => ⟨hu, Frame.kripke.eq _ _⟩,
    fun _ hu => ⟨hu, Frame.kripke.eq _ _⟩⟩, PUnit.unit, fun _ hu => hu⟩

/-- Extension in the Kripke model: the one necessary object. -/
theorem Model.kripke_extAt (K : KModel.{u} σ) (w v : (Model.kripke K).frame.W)
    (G : SemTy (Model.kripke K).frame.W) : (Model.kripke K).ExtAt w v G :=
  fun _ _ => ⟨PUnit.unit, fun _ _ _ => Frame.kripke.eq _ _⟩

/-- ⭐**The Kripke model satisfies every strong law's condition**: each type has one object, and
    possible objects are present at every successor. -/
theorem Model.kripke_laws (K : KModel.{u} σ) : (Model.kripke K).Laws := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _
    exact ⟨PUnit.unit, fun _ => Frame.kripke.eq _ _⟩
  · intro _ _ _ _ _ _ _ _ hk _
    exact ⟨PUnit.unit, hk.rel, Frame.kripke.eq _ _⟩
  · intro _ _ _ _ _ _ _ _ _ _
    exact ⟨PUnit.unit, fun _ _ _ => Frame.kripke.eq _ _⟩
  · intro _ V _ ws harr t hl _ _ _
    refine ⟨PUnit.unit, fun u hu => ⟨⟨fun _ => hu, fun _ => ?_⟩, fun _ _ => Frame.kripke.eq _ _⟩⟩
    exact K.trans hl.1 (harr (.free V.focus) (.free t) hl.2) hu
  · intro _ _ _ _ _ _ _ _ _ _
    exact ⟨PUnit.unit, fun _ _ _ => Frame.kripke.eq _ _⟩
  · intro _ V _ ws harr s hl _ _ _
    refine ⟨PUnit.unit, fun u hu => ⟨⟨fun _ => hu, fun _ => ?_⟩, fun _ _ => Frame.kripke.eq _ _⟩⟩
    exact K.eucl hl.1 (harr (.free V.focus) (.free s) hl.2) hu
  · intro hD _ V _ ws _ _
    obtain ⟨v, hv⟩ := K.serial hD (ws (.free V.focus))
    exact ⟨v, hv, fun _ => ⟨PUnit.unit, fun _ => Frame.kripke.eq _ _⟩⟩
  · intro hD _ V _ ws _ _
    obtain ⟨v, hv⟩ := K.serial hD (ws (.free V.focus))
    exact ⟨v, hv, fun _ => ⟨PUnit.unit, hv, Frame.kripke.eq _ _⟩⟩
  · intro hD _ V _ ws _ _
    obtain ⟨v, hv⟩ := K.serial hD (ws (.free V.focus))
    exact ⟨v, hv, fun _ _ _ => rfl⟩
  · intro hD _ V _ ws _ _
    obtain ⟨v, hv⟩ := K.serial hD (ws (.free V.focus))
    exact ⟨v, hv, fun _ _ _ _ _ => rfl⟩
  · intro _ _ _ _ _ _ _ _ _ x _ _ _ _
    exact ⟨x, fun _ hu => ⟨hu, Frame.kripke.eq _ _⟩, fun _ hu => ⟨hu, rfl⟩⟩
  · intro hD _ V _ ws _ _
    obtain ⟨v, hv⟩ := K.serial hD (ws (.free V.focus))
    exact ⟨v, hv, fun x _ _ _ _ =>
      ⟨x, fun _ hu => ⟨hu, Frame.kripke.eq _ _⟩, fun _ hu => ⟨hu, rfl⟩⟩⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ x _ _ _ _
    exact ⟨x, fun _ hu => ⟨hu, Frame.kripke.eq _ _⟩, fun _ hu => ⟨hu, rfl⟩⟩
  · intro _ _ _ _ _ _ _ _ _ _ _
    exact Model.kripke_pairAt K _ _ _ _
  · intro hD _ V _ _ ws _ _ _
    obtain ⟨v, hv⟩ := K.serial hD (ws (.free V.focus))
    exact ⟨v, hv, Model.kripke_pairAt K _ _ _ _⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact Model.kripke_pairAt K _ _ _ _
  · intro _ _ _ _ _ _ _ _ _
    exact Model.kripke_extAt K _ _ _
  · intro hD _ V _ ws _ _
    obtain ⟨v, hv⟩ := K.serial hD (ws (.free V.focus))
    exact ⟨v, hv, Model.kripke_extAt K _ _ _⟩
  · intro _ _ _ _ _ _ _ _ _ _ _
    exact Model.kripke_extAt K _ _ _

/-! ## Every term has a value there -/

mutual
  theorem Func.interp_kripke {K : KModel.{u} σ} : ∀ {V : Ctx} {n : ℕ} (g : Func σ V n)
      (η : Env (Model.kripke K)), η.Fits V.tree → (Func.interp η g).isSome
    | _, _, .F _, _, _ => rfl
    | _, _, .eval g t, η, hη => by
        obtain ⟨⟨w, G⟩, hG⟩ := Option.isSome_iff_exists.mp (Func.interp_kripke g η hη)
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (Term.interp_kripke t η hη)
        obtain ⟨d, rfl⟩ := Term.interp_typed t hη ho
        simp only [Func.interp, hG, ho, Option.bind_some, Option.isSome_map]
        rw [show (⟨_, _, d⟩ : (Model.kripke K).frame.Obj) = ⟨w, .base, PUnit.unit⟩ from
          Frame.kripke.obj_eq _ _ (Func.interp_world g hG).symm rfl, Frame.Obj.as_self]
        rfl

  theorem Term.interp_kripke {K : KModel.{u} σ} : ∀ {V : Ctx} {T : Ty} (t : Term σ V T)
      (η : Env (Model.kripke K)), η.Fits V.tree → (Term.interp η t).isSome
    | _, _, .var v hv, η, hη => by
        obtain ⟨x, hx⟩ := hη.get v .base hv.2
        simp only [Term.interp, hx]
        rfl
    | _, _, .func f, η, hη => by
        simp only [Term.interp, Option.isSome_map]
        exact Func.interp_kripke f η hη
    | _, _, .unit, _, _ => rfl
    | _, _, .pair s t, η, hη => by
        obtain ⟨o₁, h₁⟩ := Option.isSome_iff_exists.mp (Term.interp_kripke s η hη)
        obtain ⟨o₂, h₂⟩ := Option.isSome_iff_exists.mp (Term.interp_kripke t η hη)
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
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (Term.interp_kripke t _ hf)
        obtain ⟨x, rfl⟩ := Term.interp_typed t hf ho
        change Term.interp _ t = _
        rw [ho]
        have hw : (η.push V.c v).world V.child.focus = η.world V.focus :=
          if_neg fun e => List.cons_ne_self _ _ e.symm
        exact congrArg some (Frame.kripke.obj_eq _ _ hw
          (Env.sem_push η V (Term.suppTy t) v))
    | _, _, .atm _ _ u, η, hη => by
        simp only [Term.interp, Option.isSome_map]
        exact Term.interp_kripke u η hη
    | V, _, .diatm x hx _ u, η, hη => by
        have present : ∀ v, K.R (η.world V.focus) v →
            ((η.push V.c v).get (V.contC x)).isSome := fun v hv => by
          obtain ⟨X, hX⟩ := hx
          obtain ⟨p, hp⟩ := hη.get x _ hX.2
          have eg : (η.push V.c v).get x = η.get x := by
            rw [(Env.Agree.push_self η (V.not_has_bd V.focus) v).get (V.good.ref hX.2).1]
          simp only [Env.get, eg, hp, Option.bind_some]
          refine Option.isSome_iff_exists.mpr ⟨_, Model.stepObj_dia _ p _ ?_⟩
          change K.R (η.world x.pos) (if V.c = V.c then v else _)
          rw [if_pos rfl, hX.1]
          exact hv
        simp only [Term.interp]
        unfold Model.diaVal
        split
        · rfl
        rename_i hn
        refine absurd ⟨PUnit.unit, fun v => ⟨fun h => ⟨h, present v h⟩, fun h => h.1⟩,
          fun v hv => ?_⟩ hn
        have hf := (hη.push V.good V.here (v := v) hv).openW (y := V.contC x)
          (present v hv)
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (Term.interp_kripke u _ hf)
        obtain ⟨y, rfl⟩ := Term.interp_typed u hf ho
        change Term.interp _ u = _
        rw [ho]
        have hw : (η.push V.c v).world (V.diaBody x hx).focus = v := if_pos rfl
        exact congrArg some (Frame.kripke.obj_eq _ _ hw 
          (Env.sem_push η V (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u)) v))
end

/-- ⭐**The Kripke model is full.** -/
theorem Model.kripke_full (K : KModel.{u} σ) : (Model.kripke K).Full :=
  fun _ _ t η hη => Term.interp_kripke t η hη

/-! ## Conservativity -/

/-- ⭐**Soundness for Kripke frames**: a translated theorem at the root holds at every world of
    every Kripke model of the flags' weak axioms. -/
theorem PForm.holds_of_proof {φ : PForm σ} (p : Proof σ Ctx.root [] (φ.tr Ctx.root))
    (K : KModel.{u} σ) (w : K.W) : φ.holds K w := by
  let η : Env (Model.kripke K) := ⟨fun _ => w, fun _ => none⟩
  have hfit : η.Fits Ctx.root.tree := by
    refine ⟨fun _ _ _ ⟨_, h⟩ => absurd (Tree.at_root h).1 (List.cons_ne_nil _ _),
      fun r T h => ?_, fun y ⟨_, h, hy⟩ => ?_⟩
    · change Tree.root.entry r = some T at h
      rw [Tree.entry_root] at h
      cases h
    · rw [(Tree.at_root h).2] at hy
      cases hy
  have hs := p.sound (Model.kripke_full K) (Model.kripke_laws K) η hfit (fun _ h => by cases h)
  exact (PForm.holds_kripke_toK K φ w).mp ((PForm.sat_tr φ η).mp hs)

/-- ⭐**`□p → p` is not a theorem without T and B**: a frame of two worlds, every arrow into the
    second, satisfies D, 4 and 5, and `p` fails at the first only. -/
theorem PForm.not_proof_T (p : {r : σ.RelSyms // σ.relArity r = 0}) (hT : ModalSys.T = false)
    (hB : ModalSys.B = false) :
    ¬ Nonempty (Proof σ Ctx.root [] (((PForm.atom p).box.imp (.atom p)).tr Ctx.root)) := by
  rintro ⟨q⟩
  let K : KModel.{0} σ :=
    { W := Bool
      R := fun _ b => b = true
      serial := fun _ _ => ⟨true, rfl⟩
      refl := fun h => absurd (hT ▸ h) (by decide)
      trans := fun _ {_ _ _} _ h => h
      symm := fun h => absurd (hB ▸ h) (by decide)
      eucl := fun _ {_ _ _} _ h => h
      val := fun _ w => w = true }
  exact Bool.false_ne_true (PForm.holds_of_proof q K false fun _ hv => hv)

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐**Completeness for Kripke frames**, at any context: a formula valid on every Kripke frame
    of the flags' weak axioms has a translated proof. -/
theorem PForm.proof_of_valid {φ : PForm σ} (h : ∀ (K : KModel.{0} σ) (w : K.W), φ.holds K w)
    (Γ : Ctx) : Nonempty (Proof σ Γ [] (φ.tr Γ)) :=
  completeness fun M _ _ η _ => (φ.sat_tr η).mpr (h M.toK _)

/-- ⭐⭐**Conservativity over propositional modal logic**: a translated formula is a theorem at
    the root just when it is valid on every Kripke frame of the flags' weak axioms. -/
theorem PForm.proves_iff (φ : PForm σ) :
    Nonempty (Proof σ Ctx.root [] (φ.tr Ctx.root)) ↔ ∀ (K : KModel.{0} σ) (w : K.W), φ.holds K w :=
  ⟨fun ⟨p⟩ => PForm.holds_of_proof p, fun h => PForm.proof_of_valid h Ctx.root⟩

/-- ⭐**K's axiom is a theorem** at every context, whatever the flags. -/
theorem PForm.proof_K (φ ψ : PForm σ) (Γ : Ctx) :
    Nonempty (Proof σ Γ [] (((φ.imp ψ).box.imp (φ.box.imp ψ.box)).tr Γ)) :=
  PForm.proof_of_valid (φ := ((φ.imp ψ).box.imp (φ.box.imp ψ.box)))
    (fun _ _ h₁ h₂ v hv => h₁ v hv (h₂ v hv)) Γ

end V14
