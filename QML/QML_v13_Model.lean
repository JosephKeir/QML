import QML.QML_v13_Cover

/-!
# QML v13 — frames, models and environments

Spec §5.6, D13, D15, §5.17.  Relational frames; carriers as in v12m.  A model interprets the
**combinators** (`Comb`, v12m's `GFunc`): the free algebra over the function symbols with the modal
formers `boxMap G`, `diaMap G`, `boxPair`, `boxUnit` and `strength`; T adds `here`, and 4 adds
`boxDup` and `diaDup`.  It gives each one an operation on the carriers (`Frame.Ops`) with its
evaluation law, and its evaluation is injective: an object *is* its values.  5 adds two operations
across an arrow (`necSide`, `posSide`): a necessary or possible object of a world `v` with `w → v`,
read at `w`'s successors (all of them `v`'s too).  B adds none: what a term reads in its own branch
comes from `w` (`View.arrow_frozen`).  The definition mentions no terms; that every term has a value
(`Model.Full`) is a theorem.

The strong laws (`Model.boxOnto`, …) hold along every arrow: B's and T's are one law.

**Environments** are untyped data: a world for every position of the tree (`Env.world`) and, for
every root, its object if it has one (`Env.root`).  Values along steps are computed (`Env.get`), and
typing is a theorem (`Env.Fits.get`).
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

/-! ## Combinators -/

/-- ⭐**The combinators** (v12m's `GFunc`): the maps a model must be closed under.
    Projections, pairing, the unit and the function symbols act at a world; the modal formers
    act on necessary and possible objects.  `□` and `◇` act on maps (there are no function
    types), so `boxMap G` and `diaMap G` are generators for every combinator `G`. -/
inductive Comb (σ : Signature) : VarType → VarType → Type where
  | id (A : VarType) : Comb σ A A
  | comp {A B C : VarType} : Comb σ B C → Comb σ A B → Comb σ A C
  | fst {A B : VarType} : Comb σ (.VTypeProd A B) A
  | snd {A B : VarType} : Comb σ (.VTypeProd A B) B
  | pair {A B C : VarType} : Comb σ A B → Comb σ A C → Comb σ A (.VTypeProd B C)
  | unit (A : VarType) : Comb σ A .VTypeOne
  | func {A : VarType} (f : σ.FuncSyms) : (Fin (σ.funcArity f) → Comb σ A .Var) → Comb σ A .Var
  /-- A map applied inside a necessary object. -/
  | boxMap {A B : VarType} : Comb σ A B → Comb σ (.VTypeBox A) (.VTypeBox B)
  /-- Two necessary objects make a necessary pair. -/
  | boxPair (A B : VarType) :
      Comb σ (.VTypeProd (.VTypeBox A) (.VTypeBox B)) (.VTypeBox (.VTypeProd A B))
  /-- The necessary unit. -/
  | boxUnit : Comb σ .VTypeOne (.VTypeBox .VTypeOne)
  /-- A map applied inside a possible object. -/
  | diaMap {A B : VarType} : Comb σ A B → Comb σ (.VTypeDia A) (.VTypeDia B)
  /-- A necessary object rides along inside a possible one. -/
  | strength (A B : VarType) :
      Comb σ (.VTypeProd (.VTypeBox A) (.VTypeDia B)) (.VTypeDia (.VTypeProd A B))
  /-- T: a necessary object's value here. -/
  | here (hT : ModalSys.T = true) (A : VarType) : Comb σ (.VTypeBox A) A
  /-- 4: a necessary object, kept at every successor. -/
  | boxDup (h4 : ModalSys.Four = true) (A : VarType) :
      Comb σ (.VTypeBox A) (.VTypeBox (.VTypeBox A))
  /-- 4: a possible object, kept at every successor. -/
  | diaDup (h4 : ModalSys.Four = true) (A : VarType) :
      Comb σ (.VTypeDia A) (.VTypeBox (.VTypeDia A))

/-- ⭐**The operations a model interprets the modal generators by.** -/
structure Frame.Ops (F : Frame.{u} σ) where
  necMap : {A B : VarType} → {w : F.W} → Comb σ A B → F.Nec A w → F.Nec B w
  necPair : {A B : VarType} → {w : F.W} → F.Nec A w → F.Nec B w → F.Nec (.VTypeProd A B) w
  necUnit : {w : F.W} → F.Nec .VTypeOne w
  posMap : {A B : VarType} → {w : F.W} → Comb σ A B → F.Pos A w → F.Pos B w
  posStrength : {A B : VarType} → {w : F.W} → F.Nec A w → F.Pos B w →
    F.Pos (.VTypeProd A B) w
  necHere : ModalSys.T = true → {A : VarType} → {w : F.W} → F.Nec A w → F.Dom A w
  necDup : ModalSys.Four = true → {A : VarType} → {w : F.W} → F.Nec A w → F.Nec (.VTypeBox A) w
  posDup : ModalSys.Four = true → {A : VarType} → {w : F.W} → F.Pos A w → F.Nec (.VTypeDia A) w
  /-- 5: a necessary object of `v`, with `w → v`, read at `w`'s successors. -/
  necSide : ModalSys.Five = true → {A : VarType} → {w v : F.W} → F.R w v → F.Nec A v → F.Nec A w
  /-- 5: a possible object of `v`, with `w → v`, among `w`'s successors. -/
  posSide : ModalSys.Five = true → {A : VarType} → {w v : F.W} → F.R w v → F.Pos A v → F.Pos A w

/-- ⭐**Combinators evaluate homomorphically**, at a world. -/
def Comb.eval (F : Frame.{u} σ) (ops : F.Ops) :
    {A B : VarType} → Comb σ A B → (w : F.W) → F.Dom A w → F.Dom B w
  | _, _, .id _, _, x => x
  | _, _, .comp g h, w, x => Comb.eval F ops g w (Comb.eval F ops h w x)
  | _, _, .fst (A := A) (B := B), w, x => (x : F.Dom A w × F.Dom B w).1
  | _, _, .snd (A := A) (B := B), w, x => (x : F.Dom A w × F.Dom B w).2
  | _, _, .pair g h, w, x =>
      ((Comb.eval F ops g w x, Comb.eval F ops h w x) : F.Dom _ w × F.Dom _ w)
  | _, _, .unit _, _, _ => PUnit.unit
  | _, _, .func f gs, w, x => F.funcInterp f w fun i => Comb.eval F ops (gs i) w x
  | _, _, .boxMap g, _, x => ops.necMap g x
  | _, _, .boxPair A B, w, x =>
      ops.necPair (x : F.Nec A w × F.Nec B w).1 (x : F.Nec A w × F.Nec B w).2
  | _, _, .boxUnit, _, _ => ops.necUnit
  | _, _, .diaMap g, _, x => ops.posMap g x
  | _, _, .strength A B, w, x =>
      ops.posStrength (x : F.Nec A w × F.Pos B w).1 (x : F.Nec A w × F.Pos B w).2
  | _, _, .here hT _, _, x => ops.necHere hT x
  | _, _, .boxDup h4 _, _, x => ops.necDup h4 x
  | _, _, .diaDup h4 _, _, x => ops.posDup h4 x

/-! ## Models -/

/-- ⭐**A model**: a frame, the relations, what necessary and possible objects deliver (a
    necessary object a value at every successor, a possible one an extent and a value at each
    world of it), **injectively**, the combinators' operations with their laws, and the strong
    axioms' laws. -/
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
  /-- A necessary object is its values. -/
  nec_inj : ∀ {A : VarType} {w : frame.W} {n m : frame.Nec A w},
    (∀ v (hv : frame.R w v), necEval n v hv = necEval m v hv) → n = m
  /-- A possible object is its extent and its values. -/
  pos_inj : ∀ {A : VarType} {w : frame.W} {p q : frame.Pos A w},
    (∀ v, posExt p v ↔ posExt q v) → (∀ v hp hq, posVal p v hp = posVal q v hq) → p = q
  ops : frame.Ops
  necMap_eval : ∀ {A B : VarType} {w : frame.W} (G : Comb σ A B) (n : frame.Nec A w) (v : frame.W)
    (hv : frame.R w v), necEval (ops.necMap G n) v hv = Comb.eval frame ops G v (necEval n v hv)
  necPair_eval : ∀ {A B : VarType} {w : frame.W} (a : frame.Nec A w) (b : frame.Nec B w)
    (v : frame.W) (hv : frame.R w v),
    necEval (ops.necPair a b) v hv = ((necEval a v hv, necEval b v hv) : frame.Dom A v × _)
  posMap_ext : ∀ {A B : VarType} {w : frame.W} (G : Comb σ A B) (p : frame.Pos A w) (v : frame.W),
    posExt (ops.posMap G p) v ↔ posExt p v
  posMap_val : ∀ {A B : VarType} {w : frame.W} (G : Comb σ A B) (p : frame.Pos A w) (v : frame.W)
    (hv : posExt (ops.posMap G p) v),
    posVal (ops.posMap G p) v hv = Comb.eval frame ops G v (posVal p v ((posMap_ext G p v).mp hv))
  posStrength_ext : ∀ {A B : VarType} {w : frame.W} (n : frame.Nec A w) (p : frame.Pos B w)
    (v : frame.W), posExt (ops.posStrength n p) v ↔ posExt p v
  posStrength_val : ∀ {A B : VarType} {w : frame.W} (n : frame.Nec A w) (p : frame.Pos B w)
    (v : frame.W) (hv : posExt (ops.posStrength n p) v),
    posVal (ops.posStrength n p) v hv =
      ((necEval n v (posExt_R p ((posStrength_ext n p v).mp hv)),
        posVal p v ((posStrength_ext n p v).mp hv)) : frame.Dom A v × frame.Dom B v)
  necHere_eval : ∀ (hT : ModalSys.T = true) {A : VarType} {w : frame.W} (n : frame.Nec A w),
    ops.necHere hT n = necEval n w (frame.refl hT w)
  necDup_eval : ∀ (h4 : ModalSys.Four = true) {A : VarType} {w : frame.W} (n : frame.Nec A w)
    (v : frame.W) (hv : frame.R w v) (u : frame.W) (hu : frame.R v u),
    necEval (necEval (ops.necDup h4 n) v hv : frame.Nec A v) u hu =
      necEval n u (frame.trans h4 hv hu)
  posDup_ext : ∀ (h4 : ModalSys.Four = true) {A : VarType} {w : frame.W} (p : frame.Pos A w)
    (v : frame.W) (hv : frame.R w v) (u : frame.W),
    posExt (necEval (ops.posDup h4 p) v hv : frame.Pos A v) u ↔ frame.R v u ∧ posExt p u
  posDup_val : ∀ (h4 : ModalSys.Four = true) {A : VarType} {w : frame.W} (p : frame.Pos A w)
    (v : frame.W) (hv : frame.R w v) (u : frame.W)
    (hu : posExt (necEval (ops.posDup h4 p) v hv : frame.Pos A v) u) (hu' : posExt p u),
    posVal (necEval (ops.posDup h4 p) v hv : frame.Pos A v) u hu = posVal p u hu'
  necSide_eval : ∀ (h5 : ModalSys.Five = true) {A : VarType} {w v : frame.W} (h : frame.R w v)
    (n : frame.Nec A v) (u : frame.W) (hu : frame.R w u),
    necEval (ops.necSide h5 h n) u hu = necEval n u (frame.eucl h5 h hu)
  posSide_ext : ∀ (h5 : ModalSys.Five = true) {A : VarType} {w v : frame.W} (h : frame.R w v)
    (p : frame.Pos A v) (u : frame.W), posExt (ops.posSide h5 h p) u ↔ frame.R w u ∧ posExt p u
  posSide_val : ∀ (h5 : ModalSys.Five = true) {A : VarType} {w v : frame.W} (h : frame.R w v)
    (p : frame.Pos A v) (u : frame.W) (hu : posExt (ops.posSide h5 h p) u) (hu' : posExt p u),
    posVal (ops.posSide h5 h p) u hu = posVal p u hu'
  /-- Strong T and B: along an arrow, every object at its target is a necessary object's value. -/
  boxOnto : ∀ {w v : frame.W}, ModalSys.onto ModalSys.TStrong ModalSys.BStrong w v →
    ∀ (h : frame.R w v) {A : VarType} (a : frame.Dom A v), ∃ n : frame.Nec A w, necEval n v h = a
  /-- The same for possible objects' contents. -/
  diaOnto : ∀ {w v : frame.W}, ModalSys.onto ModalSys.TStrongW ModalSys.BStrongW w v →
    frame.R w v → ∀ {A : VarType} (a : frame.Dom A v),
      ∃ (p : frame.Pos A w) (hp : posExt p v), posVal p v hp = a
  /-- Strong 4: along an arrow, every necessary object at its target is one of its source, kept. -/
  fBox : ∀ (h4 : ModalSys.Four = true) (_ : ModalSys.FourStrong = true) {A : VarType}
    {w v : frame.W} (hv : frame.R w v) (n : frame.Nec A v), ∃ m : frame.Nec A w,
      necEval (ops.necDup h4 m) v hv = n
  /-- Strong 4, witnessed: the same for possible objects. -/
  fDia : ∀ (h4 : ModalSys.Four = true) (_ : ModalSys.FourStrongW = true) {A : VarType}
    {w v : frame.W} (hv : frame.R w v) (p : frame.Pos A v), ∃ q : frame.Pos A w,
      necEval (ops.posDup h4 q) v hv = p
  /-- Strong 5: along an arrow, every necessary object at its source is one of its target, read
      along the sides. -/
  fSide : ∀ (h5 : ModalSys.Five = true) (_ : ModalSys.FiveStrong = true) {A : VarType}
    {w v : frame.W} (hv : frame.R w v) (m : frame.Nec A w), ∃ n : frame.Nec A v,
      ops.necSide h5 hv n = m
  /-- Strong 5, witnessed: the same for possible objects. -/
  fSideD : ∀ (h5 : ModalSys.Five = true) (_ : ModalSys.FiveStrongW = true) {A : VarType}
    {w v : frame.W} (hv : frame.R w v) (p : frame.Pos A w), ∃ q : frame.Pos A v,
      ops.posSide h5 hv q = p
  /-- Strong D: some possible object has a nonempty extent. -/
  someExt : ModalSys.DStrongW = true → ∀ w : frame.W, ∃ (p : frame.Pos .VTypeOne w) (v : frame.W),
    posExt p v

namespace Model

variable (M : Model.{u} σ)

/-- ⭐**A step from an object** to a world `w'`: a component, a necessary object's
    value at `w'` (a successor), a possible object's content at `w'` (in its extent). -/
noncomputable def stepObj (w' : M.frame.W) : M.frame.Obj → Step → Option M.frame.Obj
  | ⟨w, .VTypeProd A _, x⟩, .fst => some ⟨w, A, (x : M.frame.Dom A w × _).1⟩
  | ⟨w, .VTypeProd _ B, x⟩, .snd => some ⟨w, B, (x : _ × M.frame.Dom B w).2⟩
  | ⟨w, .VTypeBox A, n⟩, .box _ => by
      classical
      exact if h : M.frame.R w w' then some ⟨w', A, M.necEval n w' h⟩ else none
  | ⟨_, .VTypeDia A, p⟩, .dia _ => by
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

theorem stepObj_box {d : Pos} {w w' : M.frame.W} {A : VarType} (n : M.frame.Nec A w)
    (h : M.frame.R w w') :
    M.stepObj w' ⟨w, .VTypeBox A, n⟩ (.box d) = some ⟨w', A, M.necEval n w' h⟩ := by
  simp [stepObj, h]

theorem stepObj_dia_pos {d : Pos} {w w' : M.frame.W} {A : VarType} (p : M.frame.Pos A w)
    (h : M.posExt p w') :
    M.stepObj w' ⟨w, .VTypeDia A, p⟩ (.dia d) = some ⟨w', A, M.posVal p w' h⟩ := by
  simp [stepObj, h]

theorem stepObj_dia_neg {d : Pos} {w w' : M.frame.W} {A : VarType} (p : M.frame.Pos A w)
    (h : ¬ M.posExt p w') : M.stepObj w' ⟨w, .VTypeDia A, p⟩ (.dia d) = none := by
  simp [stepObj, h]

end Model

/-! ## Environments -/

/-- ⭐**An environment**: a world for every position, and the objects of the roots that have one. -/
structure Env (M : Model.{u} σ) where
  world : Pos → M.frame.W
  root : Root → Option M.frame.Obj

namespace Env

variable {M : Model.{u} σ} (η : Env M)

/-- ⭐**The object at an address**, computed along its steps; a step goes to the world of its end. -/
noncomputable def get : VarSymb → Option M.frame.Obj
  | .root r => η.root r
  | .step u s => (get u).bind fun o => M.stepObj (η.world (s.to u.pos)) o s

theorem get_root (r : Root) : η.get (.root r) = η.root r := rfl

theorem get_step (u : VarSymb) (s : Step) :
    η.get (.step u s) = (η.get u).bind fun o => M.stepObj (η.world (s.to u.pos)) o s := rfl

/-- ⭐**A new position sent to `v`**: `□`'s environment, the new position's roots none. -/
def push (p : Pos) (v : M.frame.W) : Env M where
  world q := if q = p then v else η.world q
  root r := if r.pos = p then none else η.root r

/-- A root given an object (a slot by a quantifier, a fresh root). -/
def set (r : Root) (o : M.frame.Obj) : Env M where
  world := η.world
  root r' := if r' = r then some o else η.root r'

/-- ⭐**An environment fits a tree**: going up a branch is an arrow of the frame, declared roots have
    objects of their type at their position's world, witness roots are absent or of their content
    type there, and opened witnesses are present. -/
structure Fits (L : Tree) : Prop where
  up : ∀ (p : Pos) (b : ℕ), L.Has p → L.Has (b :: p) → M.frame.R (η.world p) (η.world (b :: p))
  decl : ∀ r T, L.entry r = some (.decl T) → ∃ x : M.frame.Dom T (η.world r.pos),
    η.root r = some ⟨_, T, x⟩
  wroot : ∀ r X, L.entry r = some (.wit X) → ∀ o, η.root r = some o →
    ∃ x : M.frame.Dom X (η.world r.pos), o = ⟨_, X, x⟩
  opened : ∀ y, L.Opened y → (η.get y).isSome

end Env

/-! ## Typing -/

/-- ⭐**Every move is an arrow of the frame.** -/
theorem Env.Fits.arrow {M : Model.{u} σ} {η : Env M} {L : Tree} (h : η.Fits L) {p q : Pos}
    (ha : L.Arrow p q) : M.frame.R (η.world p) (η.world q) := by
  induction ha with
  | up hp hb => exact h.up _ _ hp hb
  | refl hT _ => exact M.frame.refl hT _
  | symm hB _ _ ih => exact M.frame.symm hB ih
  | trans h4 _ _ i₁ i₂ => exact M.frame.trans h4 i₁ i₂
  | eucl h5 _ _ _ i₁ i₂ => exact M.frame.eucl h5 i₁ i₂

/-- ⭐**Well-typed addresses have objects of their type** at their position's world, and witnesses
    have a content of their type or none. -/
theorem Env.Fits.get {M : Model.{u} σ} {η : Env M} {L : Tree} (h : η.Fits L) :
    ∀ v : VarSymb,
      (∀ T, L.Ref v T → ∃ x : M.frame.Dom T (η.world v.pos), η.get v = some ⟨_, T, x⟩) ∧
      (∀ X, L.Wit v X → η.get v = none ∨
        ∃ x : M.frame.Dom X (η.world v.pos), η.get v = some ⟨_, X, x⟩)
  | .root r => by
      refine ⟨fun T hT => ?_, fun X hX => ?_⟩
      · rcases hT with hd | ⟨hw, ho⟩
        · exact h.decl r T hd
        · obtain ⟨o, ho'⟩ := Option.isSome_iff_exists.mp (h.opened (.root r) ho)
          obtain ⟨x, rfl⟩ := h.wroot r T hw o ho'
          exact ⟨x, ho'⟩
      · cases ho : η.root r with
        | none => exact Or.inl ho
        | some o =>
            obtain ⟨x, rfl⟩ := h.wroot r X hX o ho
            exact Or.inr ⟨x, ho⟩
  | .step u s => by
      obtain ⟨ihr, -⟩ := Env.Fits.get h u
      refine ⟨fun T hT => ?_, fun X hX => ?_⟩
      · cases s with
        | fst =>
            obtain ⟨B, hU⟩ := hT
            obtain ⟨x, hx⟩ := ihr _ hU
            rw [Env.get_step, hx, Option.bind_some]
            exact ⟨x.1, rfl⟩
        | snd =>
            obtain ⟨A, hU⟩ := hT
            obtain ⟨x, hx⟩ := ihr _ hU
            rw [Env.get_step, hx, Option.bind_some]
            exact ⟨x.2, rfl⟩
        | box l =>
            obtain ⟨x, hx⟩ := ihr _ hT.1
            rw [Env.get_step, hx, Option.bind_some]
            exact ⟨_, M.stepObj_box x (h.arrow hT.2)⟩
        | dia l =>
            obtain ⟨x, hx⟩ := ihr _ hT.1
            have hsome := h.opened _ hT.2.2
            rw [Env.get_step, hx, Option.bind_some] at hsome ⊢
            by_cases he : M.posExt x (η.world l)
            · exact ⟨_, M.stepObj_dia_pos x he⟩
            · rw [show Step.to u.pos (.dia l) = l from rfl, M.stepObj_dia_neg x he] at hsome
              cases hsome
      · cases s with
        | dia l =>
            obtain ⟨x, hx⟩ := ihr _ hX.1
            rw [Env.get_step, hx, Option.bind_some]
            by_cases he : M.posExt x (η.world l)
            · exact Or.inr ⟨_, M.stepObj_dia_pos x he⟩
            · exact Or.inl (M.stepObj_dia_neg x he)
        | _ => exact hX.elim

end V13
