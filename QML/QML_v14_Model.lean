import QML.QML_v14_WFF

/-!
# QML v14 — models: the syntax mirrored, and satisfaction

`docs/v14-plan.md` §7.2–7.3: the model mirrors the syntax.

* **Semantic types** (`SemTy W R`): the raw types with their references resolved.  `ν` and `◇`
  name the world `w` they are formed at and take their bodies as families over its successors
  (`(v : W) → R w v → SemTy W R`), `@` names a world, and `◇⁰` carries its presence condition as a
  proposition, its body a family over the proofs of it.
* **A frame**: worlds, accessibility with the flags' conditions, and opaque carriers: `D w` (base),
  `Nec w F` (`ν`-types), `Pos w F` (`◇`-types).  `Dom w S` is by recursion on `S`: `@v S` has no
  carrier of its own (`Dom v S`), and `◇⁰_P S` is `P` with a `Dom w S`.
* **A model**: a frame, relations, and evaluation, injective: a `ν`-object's value at each
  successor, read where it is held (`ν` keeps the focus), and a possible object's extent and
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

/-- ⭐**Semantic types** over the worlds `W`: the raw types with their references resolved. -/
inductive SemTy (W : Type u) (R : W → W → Prop) : Type u where
  | base
  | unit
  | prod (S T : SemTy W R)
  /-- Formed at `w`: a family over the successors of `w`. -/
  | nu (w : W) (F : (v : W) → R w v → SemTy W R)
  | at (v : W) (S : SemTy W R)
  /-- The presence condition `P`, the body read only where it holds. -/
  | opn (P : Prop) (S : P → SemTy W R)
  /-- Formed at `w`: the content family over the successors of `w`. -/
  | dia (w : W) (F : (v : W) → R w v → SemTy W R)

/-- `◇⁰` types are equal when their conditions are and their bodies agree on the proofs. -/
theorem SemTy.opn_congr {W : Type u} {R : W → W → Prop} {P Q : Prop} {S : P → SemTy W R}
    {S' : Q → SemTy W R} (hP : P = Q) (hS : ∀ h h', S h = S' h') :
    SemTy.opn P S = SemTy.opn Q S' := by
  subst hP
  congr
  funext h
  exact hS h h

/-! ## Frames -/

/-- ⭐**A frame**: worlds, accessibility with the flags' conditions, and opaque carriers. -/
structure Frame (σ : Signature) where
  W : Type u
  R : W → W → Prop
  /-- Base objects. -/
  D : W → Type u
  /-- `ν`-objects held at `w`, of the family `F`. -/
  Nec : (w : W) → ((v : W) → R w v → SemTy W R) → Type u
  /-- Possible objects held at `w`, of the content family `F`. -/
  Pos : (w : W) → ((v : W) → R w v → SemTy W R) → Type u
  funcInterp : (f : σ.FuncSyms) → (w : W) → (Fin (σ.funcArity f) → D w) → D w
  serial : ModalSys.D = true → ∀ w, ∃ v, R w v
  refl : ModalSys.T = true → ∀ w, R w w
  trans : ModalSys.Four = true → ∀ {a b c : W}, R a b → R b c → R a c
  symm : ModalSys.B = true → ∀ {a b : W}, R a b → R b a
  eucl : ModalSys.Five = true → ∀ {a b c : W}, R a b → R a c → R b c

namespace Frame

variable (F : Frame.{u} σ)

/-- ⭐**The objects of a semantic type at a world.** -/
def Dom : F.W → SemTy F.W F.R → Type u
  | w, .base => F.D w
  | _, .unit => PUnit
  | w, .prod S T => Dom w S × Dom w T
  | _, .nu w G => F.Nec w G
  | _, .at v S => Dom v S
  | w, .opn P S => (h : P) ×' Dom w (S h)
  | _, .dia w G => F.Pos w G

/-- ⭐**An object**, with its world and type. -/
abbrev Obj : Type u := Σ (w : F.W) (S : SemTy F.W F.R), F.Dom w S

variable {F}

open Classical in
/-- An object read as one of the given world and type, if it is one. -/
noncomputable def Obj.as (w : F.W) (S : SemTy F.W F.R) : F.Obj → Option (F.Dom w S)
  | ⟨w', S', x⟩ => if h : w' = w ∧ S' = S then some (cast (by rw [h.1, h.2]) x) else none

theorem Obj.as_self {w : F.W} {S : SemTy F.W F.R} (x : F.Dom w S) :
    Obj.as w S ⟨w, S, x⟩ = some x := by
  simp [Obj.as]

/-- An object of equal world and type is one of the other's. -/
theorem Obj.eq_of_eq {w w' : F.W} {S S' : SemTy F.W F.R} (hw : w = w') (hS : S = S')
    (x : F.Dom w S) : ∃ x' : F.Dom w' S', (⟨w, S, x⟩ : F.Obj) = ⟨w', S', x'⟩ := by
  subst hw hS
  exact ⟨x, rfl⟩

end Frame

/-! ## Models -/

/-- ⭐**A model**: a frame, relations, and injective evaluation.  A `ν`-object's value at a
    successor `v` is read where the object is held; a possible object has an extent among the
    successors and a content at each world of it. -/
structure Model (σ : Signature) where
  frame : Frame.{u} σ
  relInterp : (r : σ.RelSyms) → (w : frame.W) → (Fin (σ.relArity r) → frame.D w) → Prop
  ev : {w : frame.W} → {G : (v : frame.W) → frame.R w v → SemTy frame.W frame.R} →
    frame.Nec w G → (v : frame.W) → (h : frame.R w v) → frame.Dom w (G v h)
  ev_inj : ∀ {w : frame.W} {G : (v : frame.W) → frame.R w v → SemTy frame.W frame.R}
    {a b : frame.Nec w G}, (∀ v (h : frame.R w v), ev a v h = ev b v h) → a = b
  ext : {w : frame.W} → {G : (v : frame.W) → frame.R w v → SemTy frame.W frame.R} →
    frame.Pos w G → frame.W → Prop
  ext_R : ∀ {w : frame.W} {G : (v : frame.W) → frame.R w v → SemTy frame.W frame.R}
    (p : frame.Pos w G) {v : frame.W}, ext p v → frame.R w v
  cont : {w : frame.W} → {G : (v : frame.W) → frame.R w v → SemTy frame.W frame.R} →
    (p : frame.Pos w G) → (v : frame.W) → (h : ext p v) → frame.Dom v (G v (ext_R p h))
  pos_inj : ∀ {w : frame.W} {G : (v : frame.W) → frame.R w v → SemTy frame.W frame.R}
    {p q : frame.Pos w G},
    (∀ v, ext p v ↔ ext q v) → (∀ v hp hq, cont p v hp = cont q v hq) → p = q

namespace Model

variable (M : Model.{u} σ)

open Classical in
/-- ⭐**A step from an object**, given how world references resolve: a component; a `ν`-object's
    value at a successor (held where it was); an `@v` object read at `v`; a possible object's
    content where present; a `◇⁰` object's value. -/
noncomputable def stepObj (ws : WRef → M.frame.W) : M.frame.Obj → Step → Option M.frame.Obj
  | ⟨w, .prod S _, x⟩, .fst => some ⟨w, S, (x : M.frame.Dom w S × _).1⟩
  | ⟨w, .prod _ T, x⟩, .snd => some ⟨w, T, (x : _ × M.frame.Dom w T).2⟩
  | ⟨_, .nu w G, n⟩, .app u =>
      if h : M.frame.R w (ws u) then some ⟨w, G (ws u) h, M.ev n (ws u) h⟩ else none
  | ⟨_, .at v S, x⟩, .at _ => some ⟨v, S, x⟩
  | ⟨_, .dia _ G, p⟩, .dia u =>
      if h : M.ext p (ws u) then some ⟨ws u, G (ws u) (M.ext_R p h), M.cont p (ws u) h⟩ else none
  | ⟨w, .opn P S, x⟩, .opn => some ⟨w, S (x : (h : P) ×' M.frame.Dom w (S h)).1, x.2⟩
  | _, _ => none

open Classical in
/-- ⭐**A `ν`-object from its values**: one held at `w` of the family `G` whose value at each
    successor `v` is `I v`, if there is one. -/
noncomputable def nuVal (w : M.frame.W)
    (G : (v : M.frame.W) → M.frame.R w v → SemTy M.frame.W M.frame.R)
    (I : M.frame.W → Option M.frame.Obj) : Option M.frame.Obj :=
  if h : ∃ n : M.frame.Nec w G, ∀ v (hv : M.frame.R w v), I v = some ⟨w, G v hv, M.ev n v hv⟩
  then some ⟨w, .nu w G, h.choose⟩ else none

open Classical in
/-- ⭐**A possible object from its contents**: one held at `w` present at the successors where `E`
    holds, with the content `I v` at each, if there is one. -/
noncomputable def diaVal (w : M.frame.W)
    (G : (v : M.frame.W) → M.frame.R w v → SemTy M.frame.W M.frame.R)
    (E : M.frame.W → Prop) (I : M.frame.W → Option M.frame.Obj) : Option M.frame.Obj :=
  if h : ∃ q : M.frame.Pos w G, (∀ v, M.ext q v ↔ M.frame.R w v ∧ E v) ∧
      ∀ v (hv : M.ext q v), I v = some ⟨v, G v (M.ext_R q hv), M.cont q v hv⟩
  then some ⟨w, .dia w G, h.choose⟩ else none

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
noncomputable def get (ρ : ℕ → M.frame.W) : Addr → Option M.frame.Obj
  | .root r => η.root r
  | .step v s => (get ρ v).bind fun o => M.stepObj (η.wsem ρ) o s

/-- ⭐**A type's meaning at the world `w`** where it is formed: references resolved; `ν`'s and `◇`'s
    bound world the family's argument, ranging over the successors of `w`; `@u A` formed at `u`'s
    world; `◇⁰_y` the presence of `y`'s value, its body read where `y` is present. -/
noncomputable def semTy (ρ : ℕ → M.frame.W) : M.frame.W → Ty → SemTy M.frame.W M.frame.R
  | _, .base => .base
  | _, .unit => .unit
  | w, .prod A B => .prod (semTy ρ w A) (semTy ρ w B)
  | w, .nu B => .nu w fun v _ => semTy (Bnd.cons v ρ) w B
  | _, .at u A => .at (η.wsem ρ u) (semTy ρ (η.wsem ρ u) A)
  | w, .opn y B => .opn ((η.get ρ y).isSome = true) fun _ => semTy ρ w B
  | w, .dia A => .dia w fun v _ => semTy (Bnd.cons v ρ) v A

/-- A closed type's meaning at `w`. -/
noncomputable abbrev sem (w : M.frame.W) (T : Ty) : SemTy M.frame.W M.frame.R := η.semTy η.ρ₀ w T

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
  decl : ∀ r T, L.entry r = some T → ∃ x : M.frame.Dom (η.world r.pos) (η.sem (η.world r.pos) T),
    η.root r = some ⟨_, _, x⟩
  opened : ∀ y, L.Opened y → (η.get η.ρ₀ y).isSome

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
          M.frame.funcInterp f.1 _ (fun i => args (Fin.cast f.2 i))⟩
    | η, _, _, .eval g t =>
        (Func.interp η g).bind fun G =>
          ((Term.interp η t).bind (Frame.Obj.as G.1 .base)).map fun d =>
            ⟨G.1, fun args => G.2 (Fin.cons d args)⟩

  /-- ⭐**The value of a term**, if it has one.  `nutm` is the `ν`-object whose value at each
      successor is the body's on the new branch sent there; `atm` re-reads the body's value as an
      `@` object; `opm` adds the presence; `diatm` is the possible object present where `x`'s
      content is, with the body's values as contents. -/
  def Term.interp : (η : Env M) → {V : View} → {T : Ty} → Term σ V T → Option M.frame.Obj
    | η, _, _, .var v _ => η.get η.ρ₀ v
    | η, _, _, .func f => (Func.interp η f).map fun G => ⟨G.1, .base, G.2 Fin.elim0⟩
    | η, V, _, .unit => some ⟨η.world V.focus, .unit, PUnit.unit⟩
    | η, _, _, .pair s t =>
        (Term.interp η s).bind fun o₁ => (Term.interp η t).bind fun o₂ => o₁.pair o₂
    | η, V, _, .nutm (B := B) t =>
        M.nuVal (η.world V.focus)
          (fun v _ => η.semTy (Bnd.cons v η.ρ₀) (η.world V.focus) (B.abst 0 V.c))
          fun v => Term.interp (η.push V.c v) t
    | η, V, _, .atm _ _ u =>
        (Term.interp η u).map fun o => ⟨η.world V.focus, .at o.1 o.2.1, o.2.2⟩
    | η, _, _, .opm y _ _ u =>
        (Term.interp η u).bind fun o =>
          if h : (η.get η.ρ₀ y).isSome = true then
            some ⟨o.1, .opn ((η.get η.ρ₀ y).isSome = true) fun _ => o.2.1,
              (⟨h, o.2.2⟩ : (_ : (η.get η.ρ₀ y).isSome = true) ×' M.frame.Dom o.1 o.2.1)⟩
          else none
    | η, V, _, .diatm (A := A) x _ _ u =>
        M.diaVal (η.world V.focus) (fun v _ => η.semTy (Bnd.cons v η.ρ₀) v (A.abst 0 V.c))
          (fun v => ((η.push V.c v).get η.ρ₀ (V.contC x)).isSome)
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
      ∀ x : M.frame.Dom (η.world Γ.focus) (η.sem (η.world Γ.focus) T),
        sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩) φ
  | η, Γ, .ex T _ φ =>
      ∃ x : M.frame.Dom (η.world Γ.focus) (η.sem (η.world Γ.focus) T),
        sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩) φ
  | η, Γ, .nu m _ φ => ∀ v, M.frame.R (η.world m) v → sat (η.push (Γ.newAt m) v) φ
  | η, _, .goto _ _ φ => sat η φ
  | η, _, .opn y _ φ => (η.get η.ρ₀ y).isSome ∧ sat η φ

end

end V14
