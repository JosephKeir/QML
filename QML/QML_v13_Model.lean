import QML.QML_v13_Ctx

/-!
# QML v13 — frames, models and environments

Spec §5.6, D13, D15.  Relational frames; carriers as in v12m, without shapes, `Ind` or root
possibilities, and without the operation algebra (`GFunc`, `Ops`): a model proper is one in which
every term has a value (Henkin's condition, `Model.Full` in `QML_v13_Sat`).

**Environments** (spec P5) are untyped data: a world for every layer (`Env.world`) and, for every
root, its object if it has one (`Env.root`).  An object (`Frame.Obj`) carries its world and type.
Items and contents are computed step by step along `R` (`Env.get`): `u.box` is `u`'s value at the
next layer's world, `y.dia` is `y`'s content there if that world is in its extent.  So `□` (a
fresh successor on the truncated path, `Env.push`) and `⇑` (nothing) need no transport between
worlds.

Typing is a theorem: in an environment that fits the context (`Env.Fits`), every typed address has
an object of its type at its layer's world (`Env.Fits.get`, K's edges).
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Frames -/

/-- ⭐**A frame**: worlds, accessibility, and the carriers of base, necessary and possible objects
    at each world, with the axioms' frame conditions. -/
structure Frame (σ : Signature) where
  W : Type u
  R : W → W → Prop
  D : W → Type u
  Nec : VarType → W → Type u
  Pos : VarType → W → Type u
  funcInterp : (f : σ.FuncSyms) → (w : W) → (Fin (σ.funcArity f) → D w) → D w
  serial : ModalSys.D = true → ∀ w, ∃ v, R w v
  refl : ModalSys.T = true → ∀ w, R w w
  trans : ModalSys.Four = true → ∀ {a b c : W}, R a b → R b c → R a c
  symm : ModalSys.B = true → ∀ {a b : W}, R a b → R b a
  eucl : ModalSys.Five = true → ∀ {a b c : W}, R a b → R a c → R b c

namespace Frame

variable (F : Frame.{u} σ)

/-- The objects of a type at a world. -/
def Dom : VarType → F.W → Type u
  | .Var, w => F.D w
  | .VTypeOne, _ => PUnit
  | .VTypeProd A B, w => Dom A w × Dom B w
  | .VTypeBox A, w => F.Nec A w
  | .VTypeDia A, w => F.Pos A w

/-- ⭐**An object**: a world, a type, and an object of that type there. -/
abbrev Obj : Type u := Σ w : F.W, Σ T : VarType, F.Dom T w

/-- An object read at a world and a type, if it is one. -/
noncomputable def Obj.as {F : Frame.{u} σ} (w : F.W) (T : VarType) : F.Obj → Option (F.Dom T w)
  | ⟨w', T', x⟩ => by
      classical
      exact if h : w' = w ∧ T' = T then some (cast (by rw [h.1, h.2]) x) else none

theorem Obj.as_mk {F : Frame.{u} σ} {w : F.W} {T : VarType} (x : F.Dom T w) :
    Obj.as w T (⟨w, T, x⟩ : F.Obj) = some x := by
  simp [Obj.as]

end Frame

/-! ## Models -/

/-- ⭐**A model**: a frame, the relations, and what necessary and possible objects deliver: a
    necessary object a value at every successor, a possible one an extent (a set of successors)
    and a value at each world of it. -/
structure Model (σ : Signature) where
  frame : Frame.{u} σ
  relInterp : (r : σ.RelSyms) → (w : frame.W) → (Fin (σ.relArity r) → frame.D w) → Prop
  necEval : {A : VarType} → {w : frame.W} → frame.Nec A w → (v : frame.W) → frame.R w v →
    frame.Dom A v
  posExt : {A : VarType} → {w : frame.W} → frame.Pos A w → frame.W → Prop
  posExt_R : ∀ {A : VarType} {w : frame.W} (p : frame.Pos A w) {v : frame.W}, posExt p v →
    frame.R w v
  posVal : {A : VarType} → {w : frame.W} → (p : frame.Pos A w) → (v : frame.W) → posExt p v →
    frame.Dom A v

namespace Model

variable (M : Model.{u} σ)

/-- ⭐**A step from an object** to a world `w'` (K's steps): a component, a necessary object's
    value at `w'` (a successor), a possible object's content at `w'` (in its extent). -/
noncomputable def stepObj (w' : M.frame.W) : M.frame.Obj → Step → Option M.frame.Obj
  | ⟨w, .VTypeProd A _, x⟩, .fst => some ⟨w, A, (x : M.frame.Dom A w × _).1⟩
  | ⟨w, .VTypeProd _ B, x⟩, .snd => some ⟨w, B, (x : _ × M.frame.Dom B w).2⟩
  | ⟨w, .VTypeBox A, n⟩, .box => by
      classical
      exact if h : M.frame.R w w' then some ⟨w', A, M.necEval n w' h⟩ else none
  | ⟨_, .VTypeDia A, p⟩, .dia => by
      classical
      exact if h : M.posExt p w' then some ⟨w', A, M.posVal p w' h⟩ else none
  | _, _ => none

theorem stepObj_fst {w w' : M.frame.W} {A B : VarType} (a : M.frame.Dom A w)
    (b : M.frame.Dom B w) :
    M.stepObj w' ⟨w, .VTypeProd A B, ((a, b) : M.frame.Dom A w × M.frame.Dom B w)⟩ .fst =
      some ⟨w, A, a⟩ := rfl

theorem stepObj_snd {w w' : M.frame.W} {A B : VarType} (a : M.frame.Dom A w)
    (b : M.frame.Dom B w) :
    M.stepObj w' ⟨w, .VTypeProd A B, ((a, b) : M.frame.Dom A w × M.frame.Dom B w)⟩ .snd =
      some ⟨w, B, b⟩ := rfl

theorem stepObj_box {w w' : M.frame.W} {A : VarType} (n : M.frame.Nec A w)
    (h : M.frame.R w w') :
    M.stepObj w' ⟨w, .VTypeBox A, n⟩ .box = some ⟨w', A, M.necEval n w' h⟩ := by
  simp [stepObj, h]

theorem stepObj_dia_pos {w w' : M.frame.W} {A : VarType} (p : M.frame.Pos A w)
    (h : M.posExt p w') :
    M.stepObj w' ⟨w, .VTypeDia A, p⟩ .dia = some ⟨w', A, M.posVal p w' h⟩ := by
  simp [stepObj, h]

theorem stepObj_dia_neg {w w' : M.frame.W} {A : VarType} (p : M.frame.Pos A w)
    (h : ¬ M.posExt p w') : M.stepObj w' ⟨w, .VTypeDia A, p⟩ .dia = none := by
  simp [stepObj, h]

end Model

/-! ## Environments -/

/-- ⭐**An environment**: a world for every layer, and the objects of the roots that have one
    (spec P5: a path of worlds, with a world-local environment at each position). -/
structure Env (M : Model.{u} σ) where
  world : ℕ → M.frame.W
  root : Root → Option M.frame.Obj

namespace Env

variable {M : Model.{u} σ} (η : Env M)

/-- ⭐**The object at an address**, computed along its steps; a step goes to the world of its
    layer. -/
noncomputable def get : VarSymb → Option M.frame.Obj
  | .root r => η.root r
  | .step u s => (get u).bind fun o => M.stepObj (η.world (VarSymb.step u s).layer.toNat) o s

theorem get_root (r : Root) : η.get (.root r) = η.root r := rfl

theorem get_step (u : VarSymb) (s : Step) :
    η.get (.step u s) =
      (η.get u).bind fun o => M.stepObj (η.world (VarSymb.step u s).layer.toNat) o s := rfl

/-- ⭐**`□`'s environment**: the path truncated at `f`, extended by `v`; the roots above `f` gone. -/
def push (f : ℕ) (v : M.frame.W) : Env M where
  world i := if i ≤ f then η.world i else v
  root r := if r.layer ≤ f then η.root r else none

/-- A root given an object (a slot by a quantifier, a fresh root). -/
def set (r : Root) (o : M.frame.Obj) : Env M where
  world := η.world
  root r' := if r' = r then some o else η.root r'

/-- ⭐**An environment fits a stack**: consecutive worlds are related, declared roots have
    objects of their type at their layer's world, witness roots are absent or of their content
    type there, and opened witnesses are present. -/
structure Fits (L : Stack) : Prop where
  rel : ∀ k, k + 1 < L.length → M.frame.R (η.world k) (η.world (k + 1))
  decl : ∀ r T, L.decl r = some T → ∃ x : M.frame.Dom T (η.world r.layer),
    η.root r = some ⟨_, T, x⟩
  wroot : ∀ r X, L.wit (.root r) = some X → ∀ o, η.root r = some o →
    ∃ x : M.frame.Dom X (η.world r.layer), o = ⟨_, X, x⟩
  opened : ∀ y, L.isOpened y.layer y = true → (η.get y).isSome

end Env

/-! ## Typing -/

/-- Steps keep addresses at nonnegative layers. -/
theorem toNat_step_proj {u : VarSymb} {s : Step} (hs : s.levels = 0) :
    (VarSymb.step u s).layer.toNat = u.layer.toNat := by
  rw [VarSymb.layer_step, hs, add_zero]

theorem toNat_step_up {u : VarSymb} {s : Step} (hs : s.levels = 1) (h0 : 0 ≤ u.layer) :
    (VarSymb.step u s).layer.toNat = u.layer.toNat + 1 := by
  rw [VarSymb.layer_step, hs]
  omega

/-- ⭐**Well-typed addresses have objects of their type** at their layer's world, and witnesses
    have a content of their type or none (K's edges). -/
theorem Env.Fits.get [ModalSys.KEdges] {M : Model.{u} σ} {η : Env M} {L : Stack} (h : η.Fits L) :
    ∀ v : VarSymb,
      (∀ T, L.ref v = some T → ∃ x : M.frame.Dom T (η.world v.layer.toNat),
        η.get v = some ⟨_, T, x⟩) ∧
      (∀ X, L.wit v = some X → η.get v = none ∨
        ∃ x : M.frame.Dom X (η.world v.layer.toNat), η.get v = some ⟨_, X, x⟩)
  | .root r => by
      have hl : (VarSymb.root r).layer.toNat = r.layer := by simp [VarSymb.layer]
      refine ⟨fun T hT => ?_, fun X hX => ?_⟩
      · rw [hl]
        rcases Stack.ref_root hT with hd | ⟨hw, ho⟩
        · exact h.decl r T hd
        · obtain ⟨o, ho'⟩ := Option.isSome_iff_exists.mp (h.opened (.root r) ho)
          obtain ⟨x, rfl⟩ := h.wroot r T hw o ho'
          exact ⟨x, ho'⟩
      · rw [hl]
        cases ho : η.root r with
        | none => exact Or.inl ho
        | some o =>
            obtain ⟨x, rfl⟩ := h.wroot r X hX o ho
            exact Or.inr ⟨x, ho⟩
  | .step u s => by
      obtain ⟨ihr, -⟩ := Env.Fits.get h u
      refine ⟨fun T hT => ?_, fun X hX => ?_⟩
      · obtain ⟨U, hU, hs, hl, ho⟩ := Stack.ref_step_iff.mp hT
        have h0 := (Stack.layerAt_isSome (Stack.ref_layerAt hU)).1
        have hl' := Stack.layerAt_isSome hl
        obtain ⟨x, hx⟩ := ihr U hU
        rw [Env.get_step, hx, Option.bind_some]
        rcases VarType.step_kEdges hs with rfl | rfl | rfl | rfl
        · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
          cases hs
          rw [toNat_step_proj rfl]
          exact ⟨x.1, rfl⟩
        · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
          cases hs
          rw [toNat_step_proj rfl]
          exact ⟨x.2, rfl⟩
        · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
          cases hs
          rw [toNat_step_up rfl h0]
          have hR := h.rel u.layer.toNat (by simp only [Step.levels] at hl'; omega)
          exact ⟨_, M.stepObj_box x hR⟩
        · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
          cases hs
          have hsome := h.opened (.step u .dia) (ho _ rfl rfl)
          rw [Env.get_step, hx, Option.bind_some] at hsome
          rw [toNat_step_up rfl h0] at hsome ⊢
          by_cases he : M.posExt x (η.world (u.layer.toNat + 1))
          · exact ⟨_, M.stepObj_dia_pos x he⟩
          · rw [M.stepObj_dia_neg x he] at hsome
            cases hsome
      · obtain ⟨hc, hl, A, hA, hs⟩ := Stack.wit_step_iff.mp hX
        have h0 := (Stack.layerAt_isSome (Stack.ref_layerAt hA)).1
        obtain ⟨x, hx⟩ := ihr _ hA
        rw [Env.get_step, hx, Option.bind_some]
        rcases VarType.step_kEdges hs with rfl | rfl | rfl | rfl
        · cases hc
        · cases hc
        · cases hc
        · cases hs
          rw [toNat_step_up rfl h0]
          by_cases he : M.posExt x (η.world (u.layer.toNat + 1))
          · exact Or.inr ⟨_, M.stepObj_dia_pos x he⟩
          · exact Or.inl (M.stepObj_dia_neg x he)

end V13
