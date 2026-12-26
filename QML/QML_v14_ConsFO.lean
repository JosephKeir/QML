import QML.QML_v14_Completeness
import QML.QML_v14_Full

/-!
# QML v14 — conservativity over first-order logic

`docs/v12-metatheory-todo.md` §9 item 5; `docs/v14-plan.md` §8 item 4.  The **first-order
fragment** (`WFF.IsFO`): atoms, `=`, the connectives and `∀`/`∃` over the base type, with terms
built from variables (roots) and function symbols; no `𝟙`, pairs, modal types or modal formers.
It is read in first-order structures (`FOStruct`), **empty domains allowed**, by Tarski's
clauses (`WFF.foTrue`), assignments partial (`Root → Option dom`).

* ⭐**Every V14 model is a structure at each world** (`Model.structAt`), and a fragment formula is
  satisfied just when it is true there, under the environment's assignment (`WFF.sat_fo`).
* ⭐**Every structure is a one-world V14 model** (`Model.fo`): its domain the base objects, every
  necessary object a constant function, every possible object present with any content.  The
  carriers are full (`FDom`, by recursion on the semantic type), so the model is full and
  satisfies every strong law, whatever the flags (`Model.fo_full`, `Model.fo_laws`).
* ⭐**Conservativity** (`WFF.foProves_iff`): a fragment sentence is a theorem at the root just
  when it is true in every first-order structure, the empty one included.  So the fragment is
  first-order logic with empty domains allowed (equivalently, with explicit contexts): `∃x. ⊤` is
  not a theorem (`Proof.not_ex_top`).  With first-order completeness for that logic (cited, not
  formalised), V14 proves just the fragment's first-order theorems, in every system.

Metatheory: classical.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## First-order structures and the fragment -/

/-- ⭐**A first-order structure**: a domain, possibly empty, and the symbols' interpretations. -/
structure FOStruct (σ : Signature) where
  dom : Type u
  func : (f : σ.FuncSyms) → (Fin (σ.funcArity f) → dom) → dom
  rel : (r : σ.RelSyms) → (Fin (σ.relArity r) → dom) → Prop

/-- An assignment updated at a root. -/
def FOStruct.upd {S : FOStruct.{u} σ} (a : Root → Option S.dom) (r : Root) (d : S.dom) :
    Root → Option S.dom :=
  fun r' => if r' = r then some d else a r'

mutual
  /-- First-order function applications: function symbols applied to first-order terms. -/
  def Func.IsFO : {V : Ctx} → {n : ℕ} → Func σ V n → Prop
    | _, _, .F _ => True
    | _, _, .eval g t => Func.IsFO g ∧ Term.IsFO t

  /-- ⭐**First-order terms**: roots and function applications. -/
  def Term.IsFO : {V : Ctx} → {T : Ty} → Term σ V T → Prop
    | _, _, .var (.root _) _ => True
    | _, _, .func f => Func.IsFO f
    | _, _, _ => False
end

/-- First-order relation applications. -/
def Rel.IsFO : {V : Ctx} → {n : ℕ} → Rel σ V n → Prop
  | _, _, .R _ => True
  | _, _, .eval ρ t => Rel.IsFO ρ ∧ Term.IsFO t

/-- ⭐**The first-order fragment**: atoms, `=`, the connectives, `∀`/`∃` over the base type. -/
def WFF.IsFO : {Γ : Ctx} → WFF σ Γ → Prop
  | _, .atom ρ => ρ.IsFO
  | _, .eq s t => s.IsFO ∧ t.IsFO
  | _, .top => True
  | _, .bot => True
  | _, .and φ ψ => φ.IsFO ∧ ψ.IsFO
  | _, .or φ ψ => φ.IsFO ∧ ψ.IsFO
  | _, .imp φ ψ => φ.IsFO ∧ ψ.IsFO
  | _, .all .base _ φ => φ.IsFO
  | _, .ex .base _ φ => φ.IsFO
  | _, .all _ _ _ => False
  | _, .ex _ _ _ => False
  | _, .nu _ _ _ => False
  | _, .goto _ _ _ => False
  | _, .opn _ _ _ => False

mutual
  /-- Tarski's value of a function application. -/
  def Func.foVal (S : FOStruct.{u} σ) (a : Root → Option S.dom) :
      {V : Ctx} → {n : ℕ} → Func σ V n → Option ((Fin n → S.dom) → S.dom)
    | _, _, .F f => some fun args => S.func f.1 fun i => args (Fin.cast f.2 i)
    | _, _, .eval g t => (Func.foVal S a g).bind fun G =>
        (Term.foVal S a t).map fun d args => G (Fin.cons d args)

  /-- ⭐**Tarski's value of a term**: a root's under the assignment. -/
  def Term.foVal (S : FOStruct.{u} σ) (a : Root → Option S.dom) :
      {V : Ctx} → {T : Ty} → Term σ V T → Option S.dom
    | _, _, .var (.root r) _ => a r
    | _, _, .func f => (Func.foVal S a f).map fun G => G Fin.elim0
    | _, _, _ => none
end

/-- Tarski's value of a relation application. -/
def Rel.foVal (S : FOStruct.{u} σ) (a : Root → Option S.dom) :
    {V : Ctx} → {n : ℕ} → Rel σ V n → Option ((Fin n → S.dom) → Prop)
  | _, _, .R r => some fun args => S.rel r.1 fun i => args (Fin.cast r.2 i)
  | _, _, .eval ρ t => (Rel.foVal S a ρ).bind fun P =>
      (Term.foVal S a t).map fun d args => P (Fin.cons d args)

/-- ⭐**Tarski truth** of a fragment formula: a quantifier binds its slot at the focus. -/
def WFF.foTrue (S : FOStruct.{u} σ) : (Root → Option S.dom) → {Γ : Ctx} → WFF σ Γ → Prop
  | a, _, .atom ρ => ∃ P, Rel.foVal S a ρ = some P ∧ P Fin.elim0
  | a, _, .eq s t => ∃ d, s.foVal S a = some d ∧ t.foVal S a = some d
  | _, _, .top => True
  | _, _, .bot => False
  | a, _, .and φ ψ => foTrue S a φ ∧ foTrue S a ψ
  | a, _, .or φ ψ => foTrue S a φ ∨ foTrue S a ψ
  | a, _, .imp φ ψ => foTrue S a φ → foTrue S a ψ
  | a, Γ, .all _ _ φ => ∀ d : S.dom, foTrue S (FOStruct.upd a ⟨Γ.focus, .bnd Γ.sd⟩ d) φ
  | a, Γ, .ex _ _ φ => ∃ d : S.dom, foTrue S (FOStruct.upd a ⟨Γ.focus, .bnd Γ.sd⟩ d) φ
  | _, _, .nu _ _ _ => False
  | _, _, .goto _ _ _ => False
  | _, _, .opn _ _ _ => False

/-! ## Every V14 model is a structure at each world -/

/-- ⭐**A world's structure**: its base objects and the symbols there. -/
def Model.structAt (M : Model.{u} σ) (w : M.frame.W) : FOStruct.{u} σ where
  dom := M.frame.D w
  func f args := M.funcInterp f w args
  rel r args := M.relInterp r w args

/-- An environment's assignment at a world: the roots holding base objects there. -/
noncomputable def Env.assign {M : Model.{u} σ} (η : Env M) (w : M.frame.W) :
    Root → Option (M.frame.D w) :=
  fun r => (η.root r).bind (Frame.Obj.as w .base)

section Corr

variable {M : Model.{u} σ}

mutual
  theorem Func.interp_fo {η : Env M} : ∀ {V : Ctx} {n : ℕ} (g : Func σ V n), g.IsFO →
      η.Fits V.tree → Func.interp η g = (g.foVal (M.structAt (η.world V.focus))
        (η.assign (η.world V.focus))).map fun G => ⟨η.world V.focus, G⟩
    | _, _, .F _, _, _ => rfl
    | _, _, .eval g t, h, hη => by
        obtain ⟨hg, ht⟩ : Func.IsFO g ∧ Term.IsFO t := h
        simp only [Func.interp, Func.foVal, Func.interp_fo g hg hη, Term.interp_fo t ht hη]
        cases Func.foVal _ _ g <;> cases Term.foVal _ _ t <;>
          simp [Frame.Obj.as_self]
        rfl

  theorem Term.interp_fo {η : Env M} : ∀ {V : Ctx} {T : Ty} (t : Term σ V T), t.IsFO →
      η.Fits V.tree → Term.interp η t = (t.foVal (M.structAt (η.world V.focus))
        (η.assign (η.world V.focus))).map fun d => ⟨η.world V.focus, .base, d⟩
    | V, _, .var (.root r) hv, _, hη => by
        obtain ⟨x, hx⟩ := hη.get (.root r) .base hv.2
        have hw : η.world (Addr.root r).pos = η.world V.focus := by rw [hv.1]
        obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq hw
          (rfl : η.sem Ty.base = SemTy.base) x
        change η.root r = _ at hx
        rw [hx'] at hx
        change η.root r = ((η.root r).bind (Frame.Obj.as _ .base)).map _
        rw [hx, Option.bind_some]
        change some ⟨η.world V.focus, SemTy.base, x'⟩ = Option.map
          (fun d => (⟨η.world V.focus, SemTy.base, d⟩ : M.frame.Obj))
          (Frame.Obj.as (η.world V.focus) SemTy.base ⟨η.world V.focus, SemTy.base, x'⟩)
        rw [Frame.Obj.as_self]
        rfl
    | _, _, .func f, hf, hη => by
        simp only [Term.interp, Term.foVal, Func.interp_fo f hf hη, Option.map_map]
        rfl
    | _, _, .var (.step _ _) _, h, _ => False.elim h
    | _, _, .unit, h, _ => False.elim h
    | _, _, .pair _ _, h, _ => False.elim h
    | _, _, .nutm _, h, _ => False.elim h
    | _, _, .atm _ _ _, h, _ => False.elim h
    | _, _, .diatm _ _ _ _, h, _ => False.elim h
end

theorem Rel.interp_fo {η : Env M} : ∀ {V : Ctx} {n : ℕ} (ρ : Rel σ V n), ρ.IsFO →
    η.Fits V.tree → Rel.interp η ρ = (ρ.foVal (M.structAt (η.world V.focus))
      (η.assign (η.world V.focus))).map fun P => ⟨η.world V.focus, P⟩
  | _, _, .R _, _, _ => by simp only [Rel.interp, Rel.foVal, Option.map_some]; rfl
  | _, _, .eval ρ t, h, hη => by
      obtain ⟨hρ, ht⟩ : Rel.IsFO ρ ∧ Term.IsFO t := by simpa only [Rel.IsFO] using h
      simp only [Rel.interp, Rel.foVal, Rel.interp_fo ρ hρ hη, Term.interp_fo t ht hη]
      cases Rel.foVal _ _ ρ <;> cases Term.foVal _ _ t <;>
        simp [Frame.Obj.as_self]
      rfl

/-- The assignment of an environment with the slot set to a base object. -/
theorem Env.assign_set (η : Env M) (r : Root) (w : M.frame.W) (x : M.frame.D w) :
    (η.set r ⟨w, .base, x⟩).assign w = FOStruct.upd (S := M.structAt w) (η.assign w) r x := by
  funext r'
  change ((if r' = r then some _ else η.root r').bind _) = if r' = r then some x else _
  split_ifs
  · rw [Option.bind_some, Frame.Obj.as_self]
  · rfl

/-- ⭐**A fragment formula is satisfied just when it is true in the focus world's structure.** -/
theorem WFF.sat_fo : ∀ {Γ : Ctx} (φ : WFF σ Γ), φ.IsFO → ∀ (η : Env M), η.Fits Γ.tree →
    (sat η φ ↔ φ.foTrue (M.structAt (η.world Γ.focus)) (η.assign (η.world Γ.focus)))
  | _, .atom ρ, hρ, η, hη => by
      simp only [sat, WFF.foTrue, Rel.interp_fo ρ hρ hη]
      cases Rel.foVal _ _ ρ <;> simp
  | _, .eq s t, h, η, hη => by
      obtain ⟨hs, ht⟩ : s.IsFO ∧ t.IsFO := h
      simp only [sat, WFF.foTrue, Term.interp_fo s hs hη, Term.interp_fo t ht hη]
      cases Term.foVal _ _ s <;> cases Term.foVal _ _ t <;> simp
  | _, .top, _, _, _ => Iff.rfl
  | _, .bot, _, _, _ => Iff.rfl
  | _, .and φ ψ, h, η, hη =>
      and_congr (φ.sat_fo (And.left h) η hη) (ψ.sat_fo (And.right h) η hη)
  | _, .or φ ψ, h, η, hη => or_congr (φ.sat_fo (And.left h) η hη) (ψ.sat_fo (And.right h) η hη)
  | _, .imp φ ψ, h, η, hη =>
      imp_congr (φ.sat_fo (And.left h) η hη) (ψ.sat_fo (And.right h) η hη)
  | Γ, .all .base hT φ, hφ, η, hη => forall_congr' fun x => by
      rw [φ.sat_fo hφ _ (hη.set _ hT x)]
      exact iff_of_eq (congrArg (fun a => WFF.foTrue _ a φ) (η.assign_set _ _ x))
  | Γ, .ex .base hT φ, hφ, η, hη => exists_congr fun x => by
      rw [φ.sat_fo hφ _ (hη.set _ hT x)]
      exact iff_of_eq (congrArg (fun a => WFF.foTrue _ a φ) (η.assign_set _ _ x))
  | _, .all .unit _ _, h, _, _ => False.elim h
  | _, .all (.prod _ _) _ _, h, _, _ => False.elim h
  | _, .all (.nu _) _ _, h, _, _ => False.elim h
  | _, .all (.at _ _) _ _, h, _, _ => False.elim h
  | _, .all (.dia _) _ _, h, _, _ => False.elim h
  | _, .ex .unit _ _, h, _, _ => False.elim h
  | _, .ex (.prod _ _) _ _, h, _, _ => False.elim h
  | _, .ex (.nu _) _ _, h, _, _ => False.elim h
  | _, .ex (.at _ _) _ _, h, _, _ => False.elim h
  | _, .ex (.dia _) _ _, h, _, _ => False.elim h
  | _, .nu _ _ _, h, _, _ => False.elim h
  | _, .goto _ _ _, h, _, _ => False.elim h
  | _, .opn _ _ _, h, _, _ => False.elim h

end Corr

/-! ## Every structure is a one-world V14 model -/

/-- ⭐**Full carriers over one world**: the objects of a semantic type, by recursion; a `ν`- or
    `◇`-type's are its body's (one successor, the world itself). -/
def FDom (A : Type u) : SemTy PUnit.{u + 1} → Type u
  | .base => A
  | .unit => PUnit
  | .prod S T => FDom A S × FDom A T
  | .nu B => FDom A B
  | .at _ S => FDom A S
  | .atB _ S => FDom A S
  | .dia B => FDom A B

/-- Opening a body keeps the full carrier (there is one world). -/
theorem FDom_inst (A : Type u) :
    ∀ (S : SemTy PUnit.{u + 1}) (k : ℕ) (v : PUnit), FDom A (S.inst k v) = FDom A S
  | .base, _, _ => rfl
  | .unit, _, _ => rfl
  | .prod S T, k, v => congrArg₂ Prod (FDom_inst A S k v) (FDom_inst A T k v)
  | .nu B, k, v => FDom_inst A B (k + 1) v
  | .at _ S, k, v => FDom_inst A S k v
  | .atB i S, k, v => by
      change FDom A (SemTy.atInst k v i (S.inst k v)) = _
      unfold SemTy.atInst
      split_ifs <;> exact FDom_inst A S k v
  | .dia B, k, v => FDom_inst A B (k + 1) v

/-- ⭐**A structure's frame**: one world, related to itself, with full carriers. -/
def Frame.fo (S : FOStruct.{u} σ) : Frame.{u} σ where
  W := PUnit
  R _ _ := True
  D _ := S.dom
  Nec _ G := FDom S.dom G
  Pos _ G := FDom S.dom G
  serial _ w := ⟨w, trivial⟩
  refl _ _ := trivial
  trans _ := fun _ _ => trivial
  symm _ := fun _ => trivial
  eucl _ := fun _ _ => trivial

/-- Its objects are the full carriers'. -/
theorem Frame.fo.dom_eq (S : FOStruct.{u} σ) :
    ∀ (w : PUnit.{u + 1}) (T : SemTy PUnit.{u + 1}), (Frame.fo S).Dom w T = FDom S.dom T
  | _, .base => rfl
  | w, .prod T₁ T₂ => by
      change ((Frame.fo S).Dom w T₁ × (Frame.fo S).Dom w T₂) = _
      rw [dom_eq S w T₁, dom_eq S w T₂]
      rfl
  | _, .unit => rfl
  | _, .nu _ => rfl
  | _, .at v T => by
      change (Frame.fo S).Dom v T = _
      exact dom_eq S v T
  | w, .atB _ T => by
      change (Frame.fo S).Dom w T = _
      exact dom_eq S w T
  | _, .dia _ => rfl

/-- ⭐**A structure as a one-world V14 model**: a `ν`-object's value and a possible object's
    content are the carrier's element, every possible object present. -/
def Model.fo (S : FOStruct.{u} σ) : Model.{u} σ where
  frame := Frame.fo S
  relInterp r _ args := S.rel r args
  funcInterp f _ args := S.func f args
  ev {w G} n v _ := cast ((Frame.fo.dom_eq S w _).trans (FDom_inst S.dom G 0 v)).symm n
  ev_inj h := (cast_inj _).mp (h PUnit.unit trivial)
  ext _ _ := True
  ext_R _ _ _ := trivial
  cont {_ G} p v _ := cast ((Frame.fo.dom_eq S v _).trans (FDom_inst S.dom G 0 v)).symm p
  pos_inj _ h := (cast_inj _).mp (h PUnit.unit trivial trivial)
  ev_injK _ _ h := (cast_inj _).mp h
  cont_injK _ _ _ _ h := (cast_inj _).mp h
  ev_liftK _ _ h := (cast_inj _).mp (h PUnit.unit trivial)
  cont_liftK _ _ _ h := (cast_inj _).mp (h PUnit.unit trivial trivial trivial)

theorem cast_cast_self {α β : Type u} (h₁ : α = β) (h₂ : β = α) (x : α) :
    cast h₂ (cast h₁ x) = x := by
  rw [cast_cast, cast_eq]

/-- Two objects of the one-world model, of equal types, with values equal up to the types. -/
theorem Model.fo.obj_heq {S : FOStruct.{u} σ} {w w' : PUnit.{u + 1}} {T T' : SemTy PUnit}
    (hT : T = T') {x : (Frame.fo S).Dom w T} {y : (Frame.fo S).Dom w' T'} (h : HEq x y) :
    (⟨w, T, x⟩ : (Frame.fo S).Obj) = ⟨w', T', y⟩ := by
  cases w
  cases w'
  subst hT
  cases h
  rfl

theorem cast_prod_fst {α β γ δ : Type u} (e : (α × β) = (γ × δ)) (e₁ : α = γ) (e₂ : β = δ)
    (a : α) (b : β) : (cast e (a, b)).1 = cast e₁ a := by
  subst e₁ e₂
  rfl

theorem cast_prod_snd {α β γ δ : Type u} (e : (α × β) = (γ × δ)) (e₁ : α = γ) (e₂ : β = δ)
    (a : α) (b : β) : (cast e (a, b)).2 = cast e₂ b := by
  subst e₁ e₂
  rfl

/-- Pairing in the one-world model: the pair of the carriers' elements. -/
theorem Model.fo_pairAt (S : FOStruct.{u} σ) (w v : (Model.fo S).frame.W)
    (G H : SemTy (Model.fo S).frame.W) : (Model.fo S).PairAt w v G H :=
  ⟨fun x y _ _ => ⟨((x, y) : FDom S.dom G × FDom S.dom H), fun _ _ _ => trivial,
    fun u _ => ⟨trivial, (cast_prod_fst _ _
      ((Frame.fo.dom_eq S u _).trans (FDom_inst S.dom H 0 u)).symm x y).symm⟩,
    fun u _ => ⟨trivial, (cast_prod_snd _
      ((Frame.fo.dom_eq S u _).trans (FDom_inst S.dom G 0 u)).symm _ x y).symm⟩⟩,
    PUnit.unit, fun _ _ => trivial⟩

/-- Extension in the one-world model: the possible object's element, as a necessary object. -/
theorem Model.fo_extAt (S : FOStruct.{u} σ) (w v : (Model.fo S).frame.W)
    (G : SemTy (Model.fo S).frame.W) : (Model.fo S).ExtAt w v G :=
  fun x _ => ⟨(x : FDom S.dom G), fun _ _ _ => rfl⟩

/-- ⭐**The one-world model satisfies every strong law's condition**: its carriers are full. -/
theorem Model.fo_laws (S : FOStruct.{u} σ) : (Model.fo S).Laws := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ x
    exact ⟨cast ((Frame.fo.dom_eq S _ _).trans (FDom_inst _ _ 0 _)) x,
      fun _ => cast_cast_self _ _ x⟩
  · intro _ _ _ _ _ _ _ _ _ x
    exact ⟨cast ((Frame.fo.dom_eq S _ _).trans (FDom_inst _ _ 0 _)) x,
      trivial, cast_cast_self _ _ x⟩
  · intro _ _ _ _ _ _ _ _ _ x
    exact ⟨x, fun _ _ _ => rfl⟩
  · intro _ _ _ _ _ _ _ _ _ x
    exact ⟨x, fun _ _ => ⟨Iff.rfl, fun _ _ => rfl⟩⟩
  · intro _ _ _ _ _ _ _ _ _ x
    exact ⟨x, fun _ _ _ => rfl⟩
  · intro _ _ _ _ _ _ _ _ _ x
    exact ⟨x, fun _ _ => ⟨Iff.rfl, fun _ _ => rfl⟩⟩
  · intro _ _ _ _ _ _ _
    exact ⟨PUnit.unit, trivial, fun x =>
      ⟨cast ((Frame.fo.dom_eq S _ _).trans (FDom_inst _ _ 0 _)) x, fun _ => cast_cast_self _ _ x⟩⟩
  · intro _ _ _ _ _ _ _
    exact ⟨PUnit.unit, trivial, fun x =>
      ⟨cast ((Frame.fo.dom_eq S _ _).trans (FDom_inst _ _ 0 _)) x, trivial, cast_cast_self _ _ x⟩⟩
  · intro _ _ _ _ _ _ _
    exact ⟨PUnit.unit, trivial, fun _ _ h => (cast_inj _).mp h⟩
  · intro _ _ _ _ _ _ _
    exact ⟨PUnit.unit, trivial, fun _ _ _ _ h => (cast_inj _).mp h⟩
  · intro _ _ _ _ _ _ _ v _ x y _ _ h
    exact ⟨x, fun u _ => by cases u; cases v; exact ⟨trivial, h.symm⟩, fun _ hu => ⟨hu, rfl⟩⟩
  · intro _ _ _ _ _ _ _
    exact ⟨PUnit.unit, trivial, fun x y _ _ h =>
      ⟨x, fun u _ => by cases u; exact ⟨trivial, h.symm⟩, fun _ hu => ⟨hu, rfl⟩⟩⟩
  · intro _ _ _ _ _ _ _ _ _ v _ x y _ _ h
    exact ⟨x, fun u _ => by cases u; cases v; exact ⟨trivial, h.symm⟩, fun _ hu => ⟨hu, rfl⟩⟩
  · intro _ _ _ _ _ _ _ _ _ _ _
    exact Model.fo_pairAt S _ _ _ _
  · intro _ _ _ _ _ _ _ _ _
    exact ⟨PUnit.unit, trivial, Model.fo_pairAt S _ _ _ _⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact Model.fo_pairAt S _ _ _ _
  · intro _ _ _ _ _ _ _ _ _
    exact Model.fo_extAt S _ _ _
  · intro _ _ _ _ _ _ _
    exact ⟨PUnit.unit, trivial, Model.fo_extAt S _ _ _⟩
  · intro _ _ _ _ _ _ _ _ _ _ _
    exact Model.fo_extAt S _ _ _

/-! ## Every term has a value there -/

mutual
  theorem Func.interp_foM {S : FOStruct.{u} σ} : ∀ {V : Ctx} {n : ℕ} (g : Func σ V n)
      (η : Env (Model.fo S)), η.Fits V.tree → (Func.interp η g).isSome
    | _, _, .F _, _, _ => rfl
    | _, _, .eval g t, η, hη => by
        obtain ⟨⟨w, G⟩, hG⟩ := Option.isSome_iff_exists.mp (Func.interp_foM g η hη)
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (Term.interp_foM t η hη)
        obtain ⟨d, rfl⟩ := Term.interp_typed t hη ho
        simp only [Func.interp, hG, ho, Option.bind_some, Option.isSome_map]
        rw [show (⟨_, _, d⟩ : (Model.fo S).frame.Obj) = ⟨w, .base, d⟩ from rfl,
          Frame.Obj.as_self]
        rfl

  theorem Term.interp_foM {S : FOStruct.{u} σ} : ∀ {V : Ctx} {T : Ty} (t : Term σ V T)
      (η : Env (Model.fo S)), η.Fits V.tree → (Term.interp η t).isSome
    | _, _, .var v hv, η, hη => by
        obtain ⟨x, hx⟩ := hη.get v .base hv.2
        simp only [Term.interp, hx]
        rfl
    | _, _, .func f, η, hη => by
        simp only [Term.interp, Option.isSome_map]
        exact Func.interp_foM f η hη
    | _, _, .unit, _, _ => rfl
    | _, _, .pair s t, η, hη => by
        obtain ⟨o₁, h₁⟩ := Option.isSome_iff_exists.mp (Term.interp_foM s η hη)
        obtain ⟨o₂, h₂⟩ := Option.isSome_iff_exists.mp (Term.interp_foM t η hη)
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
        have hf := hη.push V.good V.here (v := PUnit.unit) trivial
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (Term.interp_foM t _ hf)
        obtain ⟨x, rfl⟩ := Term.interp_typed t hf ho
        have hT := Env.sem_push η V (Term.suppTy t) PUnit.unit
        refine absurd ⟨cast (((Frame.fo.dom_eq S _ _).trans (congrArg (FDom S.dom) hT)).trans
          (FDom_inst _ _ 0 _)) x,
          fun v hv => ?_⟩ hn
        cases v
        change Term.interp _ t = _
        rw [ho]
        exact congrArg some (Model.fo.obj_heq hT
          (((cast_heq _ _).trans (cast_heq _ _)).symm))
    | _, _, .atm _ _ u, η, hη => by
        simp only [Term.interp, Option.isSome_map]
        exact Term.interp_foM u η hη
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
        have hf := (hη.push V.good V.here (v := PUnit.unit) trivial).openW
          (y := V.contC x) (present _)
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (Term.interp_foM u _ hf)
        obtain ⟨y, rfl⟩ := Term.interp_typed u hf ho
        have hT := Env.sem_push η V (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u))
          PUnit.unit
        refine absurd ⟨cast (((Frame.fo.dom_eq S _ _).trans (congrArg (FDom S.dom) hT)).trans
          (FDom_inst _ _ 0 _)) y,
          fun v => ⟨fun _ => ⟨trivial, present v⟩, fun _ => trivial⟩, fun v hv => ?_⟩ hn
        cases v
        change Term.interp _ u = _
        rw [ho]
        exact congrArg some (Model.fo.obj_heq hT
          (((cast_heq _ _).trans (cast_heq _ _)).symm))
end

/-- ⭐**The one-world model is full.** -/
theorem Model.fo_full (S : FOStruct.{u} σ) : (Model.fo S).Full :=
  fun _ _ t η hη => Term.interp_foM t η hη

/-! ## Conservativity -/

/-- ⭐**A first-order context**: it declares only base variables, at the focus, and opens
    nothing (the root, and the root with base variables bound). -/
def Ctx.IsFO (Γ : Ctx) : Prop :=
  (∀ r T, Γ.tree.entry r = some T → T = .base ∧ r.pos = Γ.focus) ∧ ∀ y, ¬ Γ.tree.Opened y

/-- ⭐**An assignment fits a context**: every base variable at the focus has a value. -/
def FOStruct.Fits {S : FOStruct.{u} σ} (Γ : Ctx) (a : Root → Option S.dom) : Prop :=
  ∀ r, r.pos = Γ.focus → Γ.tree.entry r = some .base → (a r).isSome

/-- The root is a first-order context. -/
theorem Ctx.root_isFO : Ctx.root.IsFO := by
  refine ⟨fun r T h => ?_, fun _ ⟨_, h, hy⟩ => ?_⟩
  · change Tree.root.entry r = some T at h
    rw [Tree.entry_root] at h
    cases h
  · rw [(Tree.at_root h).2] at hy
    cases hy

/-- Every assignment fits the root. -/
theorem FOStruct.fits_root {S : FOStruct.{u} σ} (a : Root → Option S.dom) :
    FOStruct.Fits Ctx.root a := fun r _ h => by
  change Tree.root.entry r = some .base at h
  rw [Tree.entry_root] at h
  cases h

/-- ⭐**Soundness for first-order structures**: a fragment formula that is a theorem at a
    first-order context is true in every structure, the empty one included, under every
    assignment fitting the context. -/
theorem WFF.foTrue_of_proof {Γ : Ctx} (hΓ : Γ.IsFO) {φ : WFF σ Γ} (hφ : φ.IsFO)
    (p : Proof σ Γ [] φ) (S : FOStruct.{u} σ) (a : Root → Option S.dom)
    (ha : FOStruct.Fits Γ a) : φ.foTrue S a := by
  let η : Env (Model.fo S) := ⟨fun _ => PUnit.unit,
    fun r => (a r).map fun d => (⟨PUnit.unit, .base, d⟩ : (Model.fo S).frame.Obj)⟩
  have hfit : η.Fits Γ.tree := by
    refine ⟨fun _ _ _ _ => trivial, fun r T h => ?_, fun y hy => (hΓ.2 y hy).elim⟩
    obtain ⟨rfl, hr⟩ := hΓ.1 r T h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (ha r hr h)
    refine ⟨d, ?_⟩
    change (a r).map _ = _
    rw [hd]
    rfl
  have ha' : η.assign PUnit.unit = a := by
    funext r
    change ((a r).map _).bind _ = a r
    cases a r
    · rfl
    · exact Frame.Obj.as_self (F := Frame.fo S) (w := PUnit.unit) (S := .base) _
  have hs := p.sound (Model.fo_full S) (Model.fo_laws S) η hfit (fun _ h => by cases h)
  rw [WFF.sat_fo φ hφ η hfit, ha'] at hs
  exact hs

/-- ⭐**`∃x. ⊤` is not a theorem** at the root without constants: domains may be empty. -/
theorem Proof.not_ex_top (hc : ∀ f, σ.funcArity f ≠ 0) :
    ¬ Nonempty (Proof σ Ctx.root [] (.ex .base Tree.WfTy.base .top)) := fun ⟨p⟩ => by
  let S : FOStruct.{0} σ :=
    ⟨PEmpty, fun f args => (args ⟨0, Nat.pos_of_ne_zero (hc f)⟩).elim, fun _ _ => True⟩
  obtain ⟨d, -⟩ := WFF.foTrue_of_proof Ctx.root_isFO (φ := .ex .base Tree.WfTy.base .top)
    (by simp [WFF.IsFO]) p S (fun _ => none) (FOStruct.fits_root _)
  exact d.elim

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐**Completeness for first-order structures**, at any context: a fragment formula true in
    every structure under every assignment fitting the context has a proof. -/
theorem WFF.proof_of_foValid {Γ : Ctx} {φ : WFF σ Γ} (hφ : φ.IsFO)
    (h : ∀ (S : FOStruct.{0} σ) (a : Root → Option S.dom), FOStruct.Fits Γ a → φ.foTrue S a) :
    Nonempty (Proof σ Γ [] φ) := by
  refine completeness fun M _ _ η hη => (φ.sat_fo hφ η hη).mpr (h _ _ fun r hr he => ?_)
  obtain ⟨x, hx⟩ := hη.decl r .base he
  change ((η.root r).bind _).isSome
  rw [hx]
  have hw : η.world r.pos = η.world Γ.focus := by rw [hr]
  obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq hw
    (rfl : η.sem Ty.base = SemTy.base) x
  rw [hx', Option.bind_some]
  change (Frame.Obj.as (η.world Γ.focus) SemTy.base ⟨η.world Γ.focus, SemTy.base, x'⟩).isSome
  rw [Frame.Obj.as_self]
  rfl

/-- ⭐⭐**Conservativity over first-order logic**, with explicit contexts: at a first-order
    context, a fragment formula is a theorem just when it is true in every first-order
    structure, the empty one included, under every assignment fitting the context. -/
theorem WFF.foProves_iff {Γ : Ctx} (hΓ : Γ.IsFO) {φ : WFF σ Γ} (hφ : φ.IsFO) :
    Nonempty (Proof σ Γ [] φ) ↔
      ∀ (S : FOStruct.{0} σ) (a : Root → Option S.dom), FOStruct.Fits Γ a → φ.foTrue S a :=
  ⟨fun ⟨p⟩ => WFF.foTrue_of_proof hΓ hφ p, WFF.proof_of_foValid hφ⟩

/-- ⭐**For sentences**: a fragment sentence is a theorem at the root just when it is true in every
    first-order structure, the empty one included. -/
theorem WFF.foProves_iff_root {φ : WFF σ Ctx.root} (hφ : φ.IsFO) :
    Nonempty (Proof σ Ctx.root [] φ) ↔
      ∀ (S : FOStruct.{0} σ) (a : Root → Option S.dom), φ.foTrue S a :=
  (WFF.foProves_iff Ctx.root_isFO hφ).trans
    ⟨fun h S a => h S a (FOStruct.fits_root a), fun h S a _ => h S a⟩

end V14
