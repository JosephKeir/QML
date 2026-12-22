import QML.QML_v14_WFF

/-!
# QML v14 — models: the syntax mirrored, and satisfaction

`docs/v14-plan.md` §7.2–7.3: the model mirrors the syntax.

* **Semantic types** (`SemTy W`): the raw types with their positions resolved to worlds and
  their bound references kept (first-order binders, plan §7.2n).  A `ν`- or `◇`-type holds its
  body, whose `▢0` is the successor; `SemTy.inst k v` opens it.  So carriers are keyed by syntax
  over worlds, as V13's by syntax: types never share a carrier, even where a world has no
  successors (plan §7.2g's counterexample).
* **A frame**: worlds, accessibility with the flags' conditions, and opaque carriers: `D w` (base),
  `Nec w B` (`ν`-types with body `B`), `Pos w A` (`◇`-types with content type `A`).  `Dom w S` is
  by recursion on `S`: `@v S` has no carrier of its own (`Dom v S`).
* **A model**: a frame, relations and functions, and evaluation, injective: a `ν`-object's value
  at each successor, read where it is held (`ν` keeps the focus), and a possible object's extent and
  content.  The definition mentions no terms; that every term has a value (`Model.Full`) is a
  condition (§7.3's fallback, agreed).
* **Environments**: a world for every position and the roots' objects; bound worlds (inside types)
  are a separate list, `ρ`.  Types are interpreted (`Env.semTy`), addresses evaluated (`Env.get`),
  terms valued (`Term.interp`); typing is a theorem.

Classical reasoning is used freely here: this is the semantics.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Semantic types -/

/-- ⭐**Semantic types** over the worlds `W`: the raw types with their positions resolved to
    worlds, bound references kept. -/
inductive SemTy (W : Type u) : Type u where
  | base
  | unit
  | prod (S T : SemTy W)
  /-- The body's type, `▢0` the successor. -/
  | nu (B : SemTy W)
  /-- At a world. -/
  | at (v : W) (S : SemTy W)
  /-- At a bound world (inside a body). -/
  | atB (i : ℕ) (S : SemTy W)
  /-- The content's type, `▢0` the world of the content. -/
  | dia (A : SemTy W)

namespace SemTy

omit [ModalSys]

variable {W : Type u}

/-- At a bound index `i`, opened at `k` with `v`: `v` if `i = k`, one down above `k`. -/
def atInst (k : ℕ) (v : W) (i : ℕ) (S : SemTy W) : SemTy W :=
  if i = k then .at v S else if k < i then .atB (i - 1) S else .atB i S

/-- ⭐**Opening a body** at index `k` with the world `v` (as `Ty.inst`). -/
def inst (k : ℕ) (v : W) : SemTy W → SemTy W
  | .base => .base
  | .unit => .unit
  | .prod S T => .prod (S.inst k v) (T.inst k v)
  | .nu B => .nu (B.inst (k + 1) v)
  | .at u S => .at u (S.inst k v)
  | .atB i S => atInst k v i (S.inst k v)
  | .dia A => .dia (A.inst (k + 1) v)

/-- `@r S` under `k` binders: a bound index below `k` stays bound, every other reference goes to
    its world by `ws`. -/
def atRef (ws : WRef → W) (k : ℕ) (r : WRef) (S : SemTy W) : SemTy W :=
  match r with
  | .free p => .at (ws (.free p)) S
  | .bnd i => if i < k then .atB i S else .at (ws (.bnd (i - k))) S

/-- ⭐**A type's meaning along a map of references**, under `k` binders. -/
def ofTyK (ws : WRef → W) : ℕ → Ty → SemTy W
  | _, .base => .base
  | _, .unit => .unit
  | k, .prod A B => .prod (ofTyK ws k A) (ofTyK ws k B)
  | k, .nu B => .nu (ofTyK ws (k + 1) B)
  | k, .at r A => atRef ws k r (ofTyK ws k A)
  | k, .dia A => .dia (ofTyK ws (k + 1) A)

/-- ⭐**A type's meaning along a map of references**: `ofTyK` outside every binder, with `@r`
    sent straight to `r`'s world (so that `@u A`'s meaning is `@(ws u)` of `A`'s by definition). -/
def ofTy (ws : WRef → W) : Ty → SemTy W
  | .base => .base
  | .unit => .unit
  | .prod A B => .prod (ofTy ws A) (ofTy ws B)
  | .nu B => .nu (ofTyK ws 1 B)
  | .at r A => .at (ws r) (ofTy ws A)
  | .dia A => .dia (ofTyK ws 1 A)

/-- Outside every binder, `ofTyK` is `ofTy`. -/
theorem ofTyK_zero (ws : WRef → W) : ∀ A : Ty, ofTyK ws 0 A = ofTy ws A
  | .base => rfl
  | .unit => rfl
  | .prod A B => by rw [ofTyK, ofTy, ofTyK_zero ws A, ofTyK_zero ws B]
  | .nu _ => rfl
  | .at r A => by
      rw [ofTyK, ofTy, ofTyK_zero ws A]
      cases r with
      | free _ => rfl
      | bnd i => simp [atRef]
  | .dia _ => rfl

end SemTy

/-- A map of references under one more binder: `▢0` goes to `v`, the others down one. -/
def RefMap.cons {W : Type u} (v : W) (ws : WRef → W) : WRef → W
  | .free p => ws (.free p)
  | .bnd 0 => v
  | .bnd (i + 1) => ws (.bnd i)

namespace SemTy

omit [ModalSys]

variable {W : Type u}

theorem atRef_inst (ws : WRef → W) (v : W) (k : ℕ) (r : WRef) (S : SemTy W) :
    (atRef ws (k + 1) r S).inst k v = atRef (RefMap.cons v ws) k r (S.inst k v) := by
  cases r with
  | free p => rfl
  | bnd i =>
      simp only [atRef]
      by_cases h₁ : i < k
      · simp [h₁, show i < k + 1 by omega, inst, atInst, show i ≠ k by omega,
          show ¬ k < i by omega]
      · by_cases h₂ : i = k
        · subst h₂
          simp [inst, atInst, RefMap.cons]
        · obtain ⟨j, hj⟩ : ∃ j, i - k = j + 1 := ⟨i - k - 1, by omega⟩
          have : i - (k + 1) = j := by omega
          simp [h₁, show ¬ i < k + 1 by omega, inst, RefMap.cons, this, hj]

/-- ⭐**Opening commutes with meaning**: a body's meaning opened at `v` is the body's meaning with
    `▢0` sent to `v`. -/
theorem ofTyK_inst (ws : WRef → W) (v : W) :
    ∀ (k : ℕ) (A : Ty), (ofTyK ws (k + 1) A).inst k v = ofTyK (RefMap.cons v ws) k A
  | _, .base => rfl
  | _, .unit => rfl
  | k, .prod A B => by simp only [ofTyK, inst, ofTyK_inst ws v k A, ofTyK_inst ws v k B]
  | k, .nu B => by simp only [ofTyK, inst, ofTyK_inst ws v (k + 1) B]
  | k, .at r A => by simp only [ofTyK, atRef_inst, ofTyK_inst ws v k A]
  | k, .dia A => by simp only [ofTyK, inst, ofTyK_inst ws v (k + 1) A]

/-- A body's meaning opened at `v`. -/
theorem ofTyK_one_inst (ws : WRef → W) (v : W) (B : Ty) :
    (ofTyK ws 1 B).inst 0 v = ofTy (RefMap.cons v ws) B := by
  rw [ofTyK_inst, ofTyK_zero]

/-- The meaning depends only on the map. -/
theorem ofTyK_congr {ws ws' : WRef → W} (h : ∀ r, ws r = ws' r) (k : ℕ) (A : Ty) :
    ofTyK ws k A = ofTyK ws' k A := by
  rw [show ws = ws' from funext h]

theorem ofTy_congr {ws ws' : WRef → W} (h : ∀ r, ws r = ws' r) (A : Ty) :
    ofTy ws A = ofTy ws' A := by
  rw [show ws = ws' from funext h]

end SemTy

/-! ## Frames -/

/-- ⭐**A frame**: worlds, accessibility with the flags' conditions, and opaque carriers. -/
structure Frame (σ : Signature) where
  W : Type u
  R : W → W → Prop
  /-- Base objects. -/
  D : W → Type u
  /-- `ν`-objects held at `w`, with body `B` (`▢0` the successor). -/
  Nec : (w : W) → SemTy W → Type u
  /-- Possible objects held at `w`, with content type `A` (`▢0` the content's world). -/
  Pos : (w : W) → SemTy W → Type u
  serial : ModalSys.D = true → ∀ w, ∃ v, R w v
  refl : ModalSys.T = true → ∀ w, R w w
  trans : ModalSys.Four = true → ∀ {a b c : W}, R a b → R b c → R a c
  symm : ModalSys.B = true → ∀ {a b : W}, R a b → R b a
  eucl : ModalSys.Five = true → ∀ {a b c : W}, R a b → R a c → R b c

namespace Frame

variable (F : Frame.{u} σ)

/-- ⭐**The objects of a semantic type at a world.**  A bound `@` outside every body (never met
    by a type's meaning) is read at the world itself. -/
def Dom : F.W → SemTy F.W → Type u
  | w, .base => F.D w
  | _, .unit => PUnit
  | w, .prod S T => Dom w S × Dom w T
  | w, .nu B => F.Nec w B
  | _, .at v S => Dom v S
  | w, .atB _ S => Dom w S
  | w, .dia A => F.Pos w A

/-- ⭐**An object**, with its world and type. -/
abbrev Obj : Type u := Σ (w : F.W) (S : SemTy F.W), F.Dom w S

variable {F}

open Classical in
/-- An object read as one of the given world and type, if it is one. -/
noncomputable def Obj.as (w : F.W) (S : SemTy F.W) : F.Obj → Option (F.Dom w S)
  | ⟨w', S', x⟩ => if h : w' = w ∧ S' = S then some (cast (by rw [h.1, h.2]) x) else none

theorem Obj.as_self {w : F.W} {S : SemTy F.W} (x : F.Dom w S) :
    Obj.as w S ⟨w, S, x⟩ = some x := by
  simp [Obj.as]

/-- An object of equal world and type is one of the other's. -/
theorem Obj.eq_of_eq {w w' : F.W} {S S' : SemTy F.W} (hw : w = w') (hS : S = S')
    (x : F.Dom w S) : ∃ x' : F.Dom w' S', (⟨w, S, x⟩ : F.Obj) = ⟨w', S', x'⟩ := by
  subst hw hS
  exact ⟨x, rfl⟩

/-- Objects of one world and type are equal only if their values are. -/
theorem Obj.mk_inj {w : F.W} {S : SemTy F.W} {x y : F.Dom w S}
    (h : (⟨w, S, x⟩ : F.Obj) = ⟨w, S, y⟩) : x = y :=
  eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2

end Frame

/-- ⭐**The value pairs of an axiom in a frame**: the tree's (`Tree.ArrowK`), read on `R`. -/
def Frame.RelK (F : Frame.{u} σ) : Kind → F.W → F.W → Prop
  | .edge, w, v => F.R w v
  | .loop, w, v => ModalSys.T = true ∧ w = v ∧ F.R w w
  | .conv, w, v => ModalSys.B = true ∧ F.R w v ∧ F.R v w
  | .ser, _, _ => False
  | .comp, _, _ => False
  | .eucl, _, _ => False

/-- A value pair is an arrow. -/
theorem Frame.RelK.rel {F : Frame.{u} σ} : ∀ {k : Kind} {w v : F.W}, F.RelK k w v → F.R w v
  | .edge, _, _, h => h
  | .loop, _, _, ⟨_, rfl, h⟩ => h
  | .conv, _, _, h => h.2.1

/-- ⭐**The lift pairs of an axiom in a frame**: the tree's (`Tree.LiftK`), read on `R`. -/
def Frame.LiftK (F : Frame.{u} σ) : Kind → F.W → F.W → Prop
  | .comp, w, v => ModalSys.Four = true ∧ F.R w v
  | .eucl, w, v => ModalSys.Five = true ∧ F.R v w
  | .edge, _, _ => False
  | .loop, _, _ => False
  | .conv, _, _ => False
  | .ser, _, _ => False

/-- A lift pair's second world's successors are the first's. -/
theorem Frame.LiftK.succ {F : Frame.{u} σ} : ∀ {k : Kind} {w v u : F.W}, F.LiftK k w v →
    F.R v u → F.R w u
  | .comp, _, _, _, ⟨h4, h⟩, hu => F.trans h4 h hu
  | .eucl, _, _, _, ⟨h5, h⟩, hu => F.eucl h5 h hu

/-! ## Models -/

/-- ⭐**A model**: a frame, relations, and injective evaluation.  A `ν`-object's value at a
    successor `v` is read where the object is held; a possible object has an extent among the
    successors and a content at each world of it. -/
structure Model (σ : Signature) where
  frame : Frame.{u} σ
  relInterp : (r : σ.RelSyms) → (w : frame.W) → (Fin (σ.relArity r) → frame.D w) → Prop
  /-- The function symbols, world by world: in the model, not the frame, so that a model
      reading a symbol differently keeps its frame (`Frame.Dom` is not definitional under a
      frame update; as `relInterp`). -/
  funcInterp : (f : σ.FuncSyms) → (w : frame.W) → (Fin (σ.funcArity f) → frame.D w) →
    frame.D w
  ev : {w : frame.W} → {G : SemTy frame.W} →
    frame.Nec w G → (v : frame.W) → (h : frame.R w v) → frame.Dom w (G.inst 0 v)
  ev_inj : ∀ {w : frame.W} {G : SemTy frame.W}
    {a b : frame.Nec w G}, (∀ v (h : frame.R w v), ev a v h = ev b v h) → a = b
  ext : {w : frame.W} → {G : SemTy frame.W} →
    frame.Pos w G → frame.W → Prop
  ext_R : ∀ {w : frame.W} {G : SemTy frame.W}
    (p : frame.Pos w G) {v : frame.W}, ext p v → frame.R w v
  cont : {w : frame.W} → {G : SemTy frame.W} →
    (p : frame.Pos w G) → (v : frame.W) → (h : ext p v) → frame.Dom v (G.inst 0 v)
  pos_inj : ∀ {w : frame.W} {G : SemTy frame.W}
    {p q : frame.Pos w G},
    (∀ v, ext p v ↔ ext q v) → (∀ v hp hq, cont p v hp = cont q v hq) → p = q
  /-- ⭐**Injectivity of the value map** at the value pairs of an axiom whose flag is on (K, T,
      B; plan §7.2j, §7.2m): necessary objects with one value in common are the same. -/
  ev_injK : ∀ {k : Kind} {w v : frame.W} {G : SemTy frame.W} {a b : frame.Nec w G},
    ModalSys.inj .box k = true → ∀ hk : frame.RelK k w v, ev a v hk.rel = ev b v hk.rel → a = b
  /-- ⭐**Injectivity of the content map** at the value pairs of an axiom whose flag is on:
      possible objects present at one successor with one content there are the same. -/
  cont_injK : ∀ {k : Kind} {w v : frame.W} {G : SemTy frame.W} {p q : frame.Pos w G},
    ModalSys.inj .dia k = true → frame.RelK k w v → ∀ (hp : ext p v) (hq : ext q v),
    cont p v hp = cont q v hq → p = q
  /-- ⭐**Injectivity of the lift of necessary objects** at the lift pairs of an axiom whose flag
      is on (4, 5): necessary objects with the same values at every successor of `v` are the
      same. -/
  ev_liftK : ∀ {k : Kind} {w v : frame.W} {G : SemTy frame.W} {a b : frame.Nec w G},
    ModalSys.inj .box k = true → ∀ hk : frame.LiftK k w v,
    (∀ u (h : frame.R v u), ev a u (hk.succ h) = ev b u (hk.succ h)) → a = b
  /-- ⭐**Injectivity of the lift of possible objects**: possible objects with the same presence
      and contents at every successor of `v` are the same. -/
  cont_liftK : ∀ {k : Kind} {w v : frame.W} {G : SemTy frame.W}
    {p q : frame.Pos w G}, ModalSys.inj .dia k = true → frame.LiftK k w v →
    (∀ u, frame.R v u → (ext p u ↔ ext q u)) →
    (∀ u, frame.R v u → ∀ hp hq, cont p u hp = cont q u hq) → p = q

namespace Model

variable (M : Model.{u} σ)

/-- A product's first component. -/
def fstObj : M.frame.Obj → Option M.frame.Obj
  | ⟨w, .prod S _, x⟩ => some ⟨w, S, (x : M.frame.Dom w S × _).1⟩
  | _ => none

/-- A product's second component. -/
def sndObj : M.frame.Obj → Option M.frame.Obj
  | ⟨w, .prod _ T, x⟩ => some ⟨w, T, (x : _ × M.frame.Dom w T).2⟩
  | _ => none

open Classical in
/-- A `ν`-object's value at the successor `v`, held where the object is. -/
noncomputable def appObj : M.frame.Obj → M.frame.W → Option M.frame.Obj
  | ⟨w, .nu G, n⟩, v => if h : M.frame.R w v then some ⟨w, G.inst 0 v, M.ev n v h⟩ else none
  | _, _ => none

/-- An `@v` object read at `v`. -/
def atObj : M.frame.Obj → Option M.frame.Obj
  | ⟨_, .at v S, x⟩ => some ⟨v, S, x⟩
  | _ => none

open Classical in
/-- A possible object's content at `v`, where it is present. -/
noncomputable def diaObj : M.frame.Obj → M.frame.W → Option M.frame.Obj
  | ⟨_, .dia G, p⟩, v => if h : M.ext p v then some ⟨v, G.inst 0 v, M.cont p v h⟩ else none
  | _, _ => none

/-- ⭐**A step from an object**, given the worlds of positions: a component; a `ν`-object's
    value at a successor (held where it was); an `@v` object read at `v`; a possible object's
    content where present. -/
noncomputable def stepObj (ws : Pos → M.frame.W) (o : M.frame.Obj) : Step → Option M.frame.Obj
  | .fst => M.fstObj o
  | .snd => M.sndObj o
  | .app u => M.appObj o (ws u)
  | .at _ => M.atObj o
  | .dia u => M.diaObj o (ws u)

open Classical in
/-- ⭐**A `ν`-object from its values**: one held at `w` with body `G` whose value at each
    successor `v` is `I v`, if there is one. -/
noncomputable def nuVal (w : M.frame.W) (G : SemTy M.frame.W)
    (I : M.frame.W → Option M.frame.Obj) : Option M.frame.Obj :=
  if h : ∃ n : M.frame.Nec w G, ∀ v (hv : M.frame.R w v), I v = some ⟨w, G.inst 0 v, M.ev n v hv⟩
  then some ⟨w, .nu G, h.choose⟩ else none

open Classical in
/-- ⭐**A possible object from its contents**: one held at `w` present at the successors where `E`
    holds, with the content `I v` at each, if there is one. -/
noncomputable def diaVal (w : M.frame.W) (G : SemTy M.frame.W)
    (E : M.frame.W → Prop) (I : M.frame.W → Option M.frame.Obj) : Option M.frame.Obj :=
  if h : ∃ q : M.frame.Pos w G, (∀ v, M.ext q v ↔ M.frame.R w v ∧ E v) ∧
      ∀ v (hv : M.ext q v), I v = some ⟨v, G.inst 0 v, M.cont q v hv⟩
  then some ⟨w, .dia G, h.choose⟩ else none

end Model

/-! ## Environments -/

/-- ⭐**An environment**: a world for every position, and the objects of the roots that have one. -/
structure Env (M : Model.{u} σ) where
  world : Pos → M.frame.W
  root : Root → Option M.frame.Obj

/-- A world for each bound index, the innermost first. -/
def Bnd.cons {W : Type u} (v : W) (ρ : ℕ → W) : ℕ → W
  | 0 => v
  | i + 1 => ρ i

namespace Env

variable {M : Model.{u} σ} (η : Env M)

/-- The bound worlds outside every type: none is used by a closed type. -/
def ρ₀ : ℕ → M.frame.W := fun _ => η.world []

/-- ⭐**The world of a reference.** -/
def wsem (ρ : ℕ → M.frame.W) : WRef → M.frame.W
  | .free p => η.world p
  | .bnd i => ρ i

/-- ⭐**The object at an address**, computed along its steps. -/
noncomputable def get : Addr → Option M.frame.Obj
  | .root r => η.root r
  | .step v s => (get v).bind fun o => M.stepObj η.world o s

/-- ⭐**A type's meaning**: positions sent to their worlds, bound references outside every
    binder to `ρ`'s; `ν`'s and `◇`'s bodies keep their bound world. -/
abbrev semTy (ρ : ℕ → M.frame.W) (A : Ty) : SemTy M.frame.W := SemTy.ofTy (η.wsem ρ) A

/-- ⭐**A body's meaning** (one bound world, `▢0`). -/
abbrev semB (ρ : ℕ → M.frame.W) (B : Ty) : SemTy M.frame.W := SemTy.ofTyK (η.wsem ρ) 1 B

/-- A closed type's meaning. -/
abbrev sem (T : Ty) : SemTy M.frame.W := η.semTy η.ρ₀ T

theorem wsem_cons (ρ : ℕ → M.frame.W) (v : M.frame.W) :
    η.wsem (Bnd.cons v ρ) = RefMap.cons v (η.wsem ρ) := by
  funext r
  rcases r with p | (_ | i) <;> rfl

/-- ⭐**A body's meaning opened at `v`** is its meaning with `▢0` at `v`. -/
theorem semB_inst (ρ : ℕ → M.frame.W) (B : Ty) (v : M.frame.W) :
    (η.semB ρ B).inst 0 v = η.semTy (Bnd.cons v ρ) B := by
  rw [semB, SemTy.ofTyK_one_inst, semTy, wsem_cons]

/-- ⭐**A new position sent to `v`**: `ν`'s environment, the new position's roots none. -/
def push (p : Pos) (v : M.frame.W) : Env M where
  world q := if q = p then v else η.world q
  root r := if r.pos = p then none else η.root r

/-- A root given an object (a slot by a quantifier, a fresh root). -/
def set (r : Root) (o : M.frame.Obj) : Env M where
  world := η.world
  root r' := if r' = r then some o else η.root r'

/-- ⭐**An environment fits a tree**: going up a branch is an arrow of the frame, declared roots
    have objects of their type at their position's world, and opened contents are present. -/
structure Fits (L : Tree) : Prop where
  up : ∀ (p : Pos) (b : ℕ), L.Has p → L.Has (b :: p) → M.frame.R (η.world p) (η.world (b :: p))
  decl : ∀ r T, L.entry r = some T → ∃ x : M.frame.Dom (η.world r.pos) (η.sem T),
    η.root r = some ⟨_, _, x⟩
  opened : ∀ y, L.Opened y → (η.get y).isSome

end Env

/-- ⭐**Every move is an arrow of the frame.** -/
theorem Env.Fits.arrow {M : Model.{u} σ} {η : Env M} {L : Tree} (h : η.Fits L) {p q : Pos}
    (ha : L.Arrow p q) : M.frame.R (η.world p) (η.world q) := by
  induction ha with
  | up hp hb => exact h.up _ _ hp hb
  | refl hT _ => exact M.frame.refl hT _
  | symm hB _ _ ih => exact M.frame.symm hB ih
  | trans h4 _ _ i₁ i₂ => exact M.frame.trans h4 i₁ i₂
  | eucl h5 _ _ _ i₁ i₂ => exact M.frame.eucl h5 i₁ i₂

/-- ⭐**A map of positions sending moves to arrows sends value pairs to value pairs.** -/
theorem Frame.RelK.of_arrowK {F : Frame.{u} σ} {L : Tree} {f : V14.Pos → F.W}
    (hm : ∀ {p q : V14.Pos}, L.Arrow p q → F.R (f p) (f q)) :
    ∀ {k : Kind} {p q : V14.Pos}, L.ArrowK k p q → F.RelK k (f p) (f q)
  | .edge, _, _, h => hm h
  | .loop, _, _, ⟨hT, rfl, h⟩ => ⟨hT, rfl, hm h⟩
  | .conv, _, _, ⟨hB, h₁, h₂⟩ => ⟨hB, hm h₁, hm h₂⟩

/-- ⭐**Every value pair of the tree is one of the frame.** -/
theorem Env.Fits.arrowK {M : Model.{u} σ} {η : Env M} {L : Tree} (h : η.Fits L) {k : Kind}
    {p q : Pos} (ha : L.ArrowK k p q) : M.frame.RelK k (η.world p) (η.world q) :=
  Frame.RelK.of_arrowK h.arrow ha

/-- Every lift pair of the tree is one of the frame. -/
theorem Env.Fits.liftK {M : Model.{u} σ} {η : Env M} {L : Tree} (h : η.Fits L) :
    ∀ {k : Kind} {p q : Pos}, L.LiftK k p q → M.frame.LiftK k (η.world p) (η.world q)
  | .comp, _, _, ⟨h4, ha⟩ => ⟨h4, h.arrow ha⟩
  | .eucl, _, _, ⟨h5, ha⟩ => ⟨h5, h.arrow ha⟩

/-! ## Values of terms -/

/-- A function of `n` base arguments at some world. -/
abbrev Frame.FObj (F : Frame.{u} σ) (n : ℕ) : Type u := Σ w : F.W, (Fin n → F.D w) → F.D w

/-- A predicate of `n` base arguments at some world. -/
abbrev Frame.RObj (F : Frame.{u} σ) (n : ℕ) : Type u := Σ w : F.W, (Fin n → F.D w) → Prop

variable {M : Model.{u} σ}

noncomputable section

/-- A pair of two objects, at the first one's world. -/
def Frame.Obj.pair {F : Frame.{u} σ} (o₁ o₂ : F.Obj) : Option F.Obj :=
  (Frame.Obj.as o₁.1 o₂.2.1 o₂).map fun b =>
    ⟨o₁.1, .prod o₁.2.1 o₂.2.1, ((o₁.2.2, b) : F.Dom o₁.1 o₁.2.1 × F.Dom o₁.1 o₂.2.1)⟩

open Classical in
mutual
  /-- Function applications: the function of the remaining arguments, at the focus's world. -/
  def Func.interp : (η : Env M) → {V : View} → {n : ℕ} → Func σ V n → Option (M.frame.FObj n)
    | η, V, _, .F f =>
        some ⟨η.world V.focus, fun args =>
          M.funcInterp f.1 _ (fun i => args (Fin.cast f.2 i))⟩
    | η, _, _, .eval g t =>
        (Func.interp η g).bind fun G =>
          ((Term.interp η t).bind (Frame.Obj.as G.1 .base)).map fun d =>
            ⟨G.1, fun args => G.2 (Fin.cons d args)⟩

  /-- ⭐**The value of a term**, if it has one.  `nutm` is the `ν`-object whose value at each
      successor is the body's on the new branch sent there; `atm` re-reads the body's value as an
      `@` object; `diatm` is the possible object present where `x`'s
      content is, with the body's values as contents. -/
  def Term.interp : (η : Env M) → {V : View} → {T : Ty} → Term σ V T → Option M.frame.Obj
    | η, _, _, .var v _ => η.get v
    | η, _, _, .func f => (Func.interp η f).map fun G => ⟨G.1, .base, G.2 Fin.elim0⟩
    | η, V, _, .unit => some ⟨η.world V.focus, .unit, PUnit.unit⟩
    | η, _, _, .pair s t =>
        (Term.interp η s).bind fun o₁ => (Term.interp η t).bind fun o₂ => o₁.pair o₂
    | η, V, _, .nutm (B := B) t =>
        M.nuVal (η.world V.focus) (η.semB η.ρ₀ (B.abst 0 V.c))
          fun v => Term.interp (η.push V.c v) t
    | η, V, _, .atm _ _ u =>
        (Term.interp η u).map fun o => ⟨η.world V.focus, .at o.1 o.2.1, o.2.2⟩
    | η, V, _, .diatm (A := A) x _ _ u =>
        M.diaVal (η.world V.focus) (η.semB η.ρ₀ (A.abst 0 V.c))
          (fun v => ((η.push V.c v).get (V.contC x)).isSome)
          fun v => Term.interp (η.push V.c v) u
end

/-- Relation applications: the predicate of the remaining arguments, at the focus's world. -/
def Rel.interp (η : Env M) : {V : View} → {n : ℕ} → Rel σ V n → Option (M.frame.RObj n)
  | V, _, .R r =>
      some ⟨η.world V.focus, fun args => M.relInterp r.1 _ (fun i => args (Fin.cast r.2 i))⟩
  | _, _, .eval ρ t =>
      (Rel.interp η ρ).bind fun P =>
        ((Term.interp η t).bind (Frame.Obj.as P.1 .base)).map fun d =>
          ⟨P.1, fun args => P.2 (Fin.cons d args)⟩

/-- ⭐**Every term has a value** in every fitting environment: Henkin's condition (plan §7.3's
    fallback).  Soundness is proved for models with it. -/
def Model.Full (M : Model.{u} σ) : Prop :=
  ∀ (V : View) (T : Ty) (t : Term σ V T) (η : Env M), η.Fits V.tree → (Term.interp η t).isSome

/-- ⭐**Satisfaction** at the formula's focus.  `ν_m` sends its new branch to each successor of
    `m`'s world; `goto` keeps the environment (only the focus moves, and every position has its
    world already); `◇⁰_y` says `y` is present. -/
def sat : (η : Env M) → {Γ : Ctx} → WFF σ Γ → Prop
  | η, _, .atom ρ => ∃ P, Rel.interp η ρ = some P ∧ P.2 Fin.elim0
  | η, _, .eq s t => ∃ o, Term.interp η s = some o ∧ Term.interp η t = some o
  | _, _, .top => True
  | _, _, .bot => False
  | η, _, .and φ ψ => sat η φ ∧ sat η ψ
  | η, _, .or φ ψ => sat η φ ∨ sat η ψ
  | η, _, .imp φ ψ => sat η φ → sat η ψ
  | η, Γ, .all T _ φ =>
      ∀ x : M.frame.Dom (η.world Γ.focus) (η.sem T),
        sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩) φ
  | η, Γ, .ex T _ φ =>
      ∃ x : M.frame.Dom (η.world Γ.focus) (η.sem T),
        sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩) φ
  | η, Γ, .nu m _ φ => ∀ v, M.frame.R (η.world m) v → sat (η.push (Γ.newAt m) v) φ
  | η, _, .goto _ _ φ => sat η φ
  | η, _, .opn y _ φ => (η.get y).isSome ∧ sat η φ

end

end V14
