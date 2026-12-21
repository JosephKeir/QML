import QML.QML_v14_Completeness
import QML.QML_v14_Full

/-!
# QML v14 — the relation to flat K

`docs/v14-plan.md` §8 item 10, §7.2o.  The **flat language** (V12's K-only shape): one list of
variables, no tree; `□` and `◇_x` primitive.  Its types are V12's (`FTy`: base objects, the unit,
pairs, necessary objects `□A`, possible objects `◇A`).  Variables are named paths (`FPath`): a
root, its components, a necessary object's content inside `□` (`box q`), a possible object's
content inside `◇_x` (`dia x`).  A **view** (`FCtx`) types its own paths; `□`'s view sees the
necessary objects' contents and nothing else (V12's `boxIn`), `◇_x`'s also `x`'s content
(V12's `diaIn`).  Quantifiers bind roots by name, shadowing allowed, so nothing is substituted.

The flat formulas are read **directly** in the logic's models by Kripke's clauses (`FForm.holds`):
an assignment sends paths to objects; `□φ` holds at `w` when `φ` holds at every successor with
each necessary object's content read there; `◇_x φ` when `φ` holds at some successor where `x`
is present, with its content.

Metatheory: classical.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Types -/

/-- ⭐**The flat types** (V12's): base objects, the unit, pairs, necessary objects, possible
    objects. -/
inductive FTy : Type where
  | base
  | unit
  | prod (A B : FTy)
  | box (A : FTy)
  | dia (A : FTy)
  deriving DecidableEq

namespace FTy

/-- ⭐**A flat type in the logic**: `□A` as `ν.@▢0 A`; no positions. -/
def tr : FTy → Ty
  | base => .base
  | unit => .unit
  | prod A B => .prod A.tr B.tr
  | box A => A.tr.boxT
  | dia A => .dia A.tr

/-- A flat type's meaning, at any world. -/
def sem {W : Type u} : FTy → SemTy W
  | base => .base
  | unit => .unit
  | prod A B => .prod A.sem B.sem
  | box A => .nu (.atB 0 A.sem)
  | dia A => .dia A.sem

/-- A translated type mentions no position: opening it changes nothing. -/
theorem tr_inst (p : Pos) : ∀ (A : FTy) (k : ℕ), A.tr.inst k p = A.tr
  | base, _ => rfl
  | unit, _ => rfl
  | prod A B, k => by simp only [tr, Ty.inst, tr_inst p A k, tr_inst p B k]
  | box A, k => by
      simp only [tr, Ty.boxT, Ty.inst, tr_inst p A (k + 1), WRef.inst]
      rw [if_neg (by omega), if_neg (by omega)]
  | dia A, k => by simp only [tr, Ty.inst, tr_inst p A (k + 1)]

/-- A translated type means its flat meaning, under any binders and references. -/
theorem ofTyK_tr {W : Type u} (ws : WRef → W) : ∀ (A : FTy) (k : ℕ), SemTy.ofTyK ws k A.tr = A.sem
  | base, _ => rfl
  | unit, _ => rfl
  | prod A B, k => by simp only [tr, SemTy.ofTyK, ofTyK_tr ws A k, ofTyK_tr ws B k, sem]
  | box A, k => by
      simp only [tr, Ty.boxT, SemTy.ofTyK, SemTy.atRef, ofTyK_tr ws A (k + 1), sem]
      rw [if_pos (by omega)]
  | dia A, k => by simp only [tr, SemTy.ofTyK, ofTyK_tr ws A (k + 1), sem]

theorem ofTy_tr {W : Type u} (ws : WRef → W) (A : FTy) : SemTy.ofTy ws A.tr = A.sem := by
  rw [← SemTy.ofTyK_zero, ofTyK_tr]

/-- ⭐**A translated type is well formed at every position.** -/
theorem wfTy : ∀ (A : FTy) {L : Tree} {p : Pos}, L.Has p → L.WfTy p A.tr
  | base, _, _, _ => .base
  | unit, _, _, _ => .unit
  | prod A B, _, _, h => .prod (A.wfTy h) (B.wfTy h)
  | box A, L, p, h => .nu fun b hb f => by
      have hc : ¬ L.Has (b :: p) := fun hc => hb _ hc List.mem_cons_self
      have hp : (L.add (b :: p) f).Has p := (Tree.le_add hc f).sk.has _ h
      have hc' : (L.add (b :: p) f).Has (b :: p) := ⟨_, if_pos rfl⟩
      change Tree.WfTy _ p (.at ((WRef.bnd 0).inst 0 (b :: p)) (A.tr.inst 0 (b :: p)))
      rw [tr_inst]
      exact .at (.up hp hc') (A.wfTy hc')
  | dia A, L, p, h => .dia fun b hb f => by
      have hc : ¬ L.Has (b :: p) := fun hc => hb _ hc List.mem_cons_self
      rw [tr_inst]
      exact A.wfTy ⟨_, if_pos rfl⟩

end FTy

/-! ## Paths and views -/

/-- ⭐**Flat paths**: a named root, a component, a necessary object's content (inside `□`), a
    possible object's content (inside `◇_x`). -/
inductive FPath : Type where
  | root (n : ℕ)
  | fst (p : FPath)
  | snd (p : FPath)
  | box (p : FPath)
  | dia (p : FPath)
  deriving DecidableEq

/-- ⭐**A view**: the types of its own paths (roots, contents); components are computed. -/
abbrev FCtx : Type := FPath → Option FTy

namespace FCtx

/-- A path's type in a view. -/
def ty (Γ : FCtx) : FPath → Option FTy
  | .fst p => match Γ.ty p with
    | some (.prod A _) => some A
    | _ => none
  | .snd p => match Γ.ty p with
    | some (.prod _ B) => some B
    | _ => none
  | p => Γ p

/-- The empty view. -/
def empty : FCtx := fun _ => none

/-- A root named `n` of type `A`, shadowing any earlier one. -/
def ins (Γ : FCtx) (n : ℕ) (A : FTy) : FCtx := fun p => if p = .root n then some A else Γ p

/-- ⭐**`□`'s view**: the contents of the necessary objects outside. -/
def boxIn (Γ : FCtx) : FCtx
  | .box q => match Γ.ty q with
    | some (.box A) => some A
    | _ => none
  | _ => none

/-- ⭐**`◇_x`'s view**: `x`'s content, and the contents of the necessary objects outside. -/
def diaIn (Γ : FCtx) (x : FPath) : FCtx
  | .dia q => if q = x then
      match Γ.ty x with
      | some (.dia A) => some A
      | _ => none
    else none
  | p => Γ.boxIn p

end FCtx

/-! ## Formulas -/

mutual
  /-- Function applications on base terms. -/
  inductive FFunc (σ : Signature) : FCtx → ℕ → Type where
    | F {Γ : FCtx} {n : ℕ} (f : {f : σ.FuncSyms // σ.funcArity f = n}) : FFunc σ Γ n
    | eval {Γ : FCtx} {n : ℕ} : FFunc σ Γ (n + 1) → FTerm σ Γ → FFunc σ Γ n

  /-- ⭐**Flat base terms**: paths of base type and function applications. -/
  inductive FTerm (σ : Signature) : FCtx → Type where
    | var {Γ : FCtx} (p : FPath) (h : Γ.ty p = some .base) : FTerm σ Γ
    | func {Γ : FCtx} : FFunc σ Γ 0 → FTerm σ Γ
end

/-- Relation applications on base terms. -/
inductive FRel (σ : Signature) : FCtx → ℕ → Type where
  | R {Γ : FCtx} {n : ℕ} (r : {r : σ.RelSyms // σ.relArity r = n}) : FRel σ Γ n
  | eval {Γ : FCtx} {n : ℕ} : FRel σ Γ (n + 1) → FTerm σ Γ → FRel σ Γ n

/-- ⭐**Flat formulas** (V12's K-only shape): `□` and `◇_x` primitive. -/
inductive FForm (σ : Signature) : FCtx → Type where
  | atom {Γ : FCtx} : FRel σ Γ 0 → FForm σ Γ
  | eq {Γ : FCtx} : FTerm σ Γ → FTerm σ Γ → FForm σ Γ
  | bot {Γ : FCtx} : FForm σ Γ
  | imp {Γ : FCtx} : FForm σ Γ → FForm σ Γ → FForm σ Γ
  | and {Γ : FCtx} : FForm σ Γ → FForm σ Γ → FForm σ Γ
  | or {Γ : FCtx} : FForm σ Γ → FForm σ Γ → FForm σ Γ
  /-- `∀n:A φ`. -/
  | all {Γ : FCtx} (n : ℕ) (A : FTy) : FForm σ (Γ.ins n A) → FForm σ Γ
  /-- `∃n:A φ`. -/
  | ex {Γ : FCtx} (n : ℕ) (A : FTy) : FForm σ (Γ.ins n A) → FForm σ Γ
  /-- `□φ`: `φ` sees the necessary objects' contents. -/
  | box {Γ : FCtx} : FForm σ Γ.boxIn → FForm σ Γ
  /-- `◇_x φ`: `φ` sees `x`'s content and the necessary objects' contents. -/
  | dia {Γ : FCtx} (x : FPath) (hx : ∃ A, Γ.ty x = some (.dia A)) :
      FForm σ (Γ.diaIn x) → FForm σ Γ

/-! ## Kripke's clauses, in the logic's models -/

noncomputable section Holds

variable (M : Model.{u} σ)

/-- ⭐**A path's value**: its own paths assigned, components computed. -/
def FPath.val (α : FPath → Option M.frame.Obj) : FPath → Option M.frame.Obj
  | .fst p => (FPath.val α p).bind M.fstObj
  | .snd p => (FPath.val α p).bind M.sndObj
  | p => α p

/-- `□`'s assignment at the successor `v`: each necessary object's content there. -/
def FPath.boxAt (α : FPath → Option M.frame.Obj) (v : M.frame.W) :
    FPath → Option M.frame.Obj
  | .box q => ((FPath.val M α q).bind (M.appObj · v)).bind M.atObj
  | _ => none

/-- `◇_x`'s assignment at `v`: `x`'s content there, and the necessary objects' contents. -/
def FPath.diaAt (α : FPath → Option M.frame.Obj) (x : FPath) (v : M.frame.W) :
    FPath → Option M.frame.Obj
  | .dia q => if q = x then (FPath.val M α x).bind (M.diaObj · v) else none
  | p => FPath.boxAt M α v p

/-- An assignment updated at a root. -/
def FPath.upd (α : FPath → Option M.frame.Obj) (n : ℕ) (o : M.frame.Obj) :
    FPath → Option M.frame.Obj :=
  fun p => if p = .root n then some o else α p

mutual
  /-- A function application's value at `w`. -/
  def FFunc.interp (w : M.frame.W) (α : FPath → Option M.frame.Obj) :
      {Γ : FCtx} → {n : ℕ} → FFunc σ Γ n → Option (M.frame.FObj n)
    | _, _, .F f => some ⟨w, fun args => M.funcInterp f.1 _ (fun i => args (Fin.cast f.2 i))⟩
    | _, _, .eval g t =>
        (FFunc.interp w α g).bind fun G =>
          ((FTerm.interp w α t).bind (Frame.Obj.as G.1 .base)).map fun d =>
            ⟨G.1, fun args => G.2 (Fin.cons d args)⟩

  /-- ⭐**A flat term's value** at `w`. -/
  def FTerm.interp (w : M.frame.W) (α : FPath → Option M.frame.Obj) :
      {Γ : FCtx} → FTerm σ Γ → Option M.frame.Obj
    | _, .var p _ => FPath.val M α p
    | _, .func f => (FFunc.interp w α f).map fun G => ⟨G.1, .base, G.2 Fin.elim0⟩
end

/-- A relation application's value at `w`. -/
def FRel.interp (w : M.frame.W) (α : FPath → Option M.frame.Obj) :
    {Γ : FCtx} → {n : ℕ} → FRel σ Γ n → Option (M.frame.RObj n)
  | _, _, .R r => some ⟨w, fun args => M.relInterp r.1 _ (fun i => args (Fin.cast r.2 i))⟩
  | _, _, .eval ρ t =>
      (FRel.interp w α ρ).bind fun P =>
        ((FTerm.interp M w α t).bind (Frame.Obj.as P.1 .base)).map fun d =>
          ⟨P.1, fun args => P.2 (Fin.cons d args)⟩

/-- ⭐**Truth at a world** under an assignment, by Kripke's clauses. -/
def FForm.holds : (w : M.frame.W) → (α : FPath → Option M.frame.Obj) → {Γ : FCtx} →
    FForm σ Γ → Prop
  | w, α, _, .atom ρ => ∃ P, FRel.interp M w α ρ = some P ∧ P.2 Fin.elim0
  | w, α, _, .eq s t => ∃ o, FTerm.interp M w α s = some o ∧ FTerm.interp M w α t = some o
  | _, _, _, .bot => False
  | w, α, _, .imp φ ψ => FForm.holds w α φ → FForm.holds w α ψ
  | w, α, _, .and φ ψ => FForm.holds w α φ ∧ FForm.holds w α ψ
  | w, α, _, .or φ ψ => FForm.holds w α φ ∨ FForm.holds w α ψ
  | w, α, _, .all n A φ =>
      ∀ d : M.frame.Dom w A.sem, FForm.holds w (FPath.upd M α n ⟨w, _, d⟩) φ
  | w, α, _, .ex n A φ =>
      ∃ d : M.frame.Dom w A.sem, FForm.holds w (FPath.upd M α n ⟨w, _, d⟩) φ
  | w, α, _, .box φ => ∀ v, M.frame.R w v → FForm.holds v (FPath.boxAt M α v) φ
  | w, α, _, .dia x _ φ =>
      ∃ v, M.frame.R w v ∧ ((FPath.val M α x).bind (M.diaObj · v)).isSome ∧
        FForm.holds v (FPath.diaAt M α x v) φ

end Holds

/-! ## The translation -/

/-- ⭐**An embedding of a view into a context**: each of the view's own paths an address there,
    of the translated type. -/
structure FEmb (Γ : FCtx) (Δ : Ctx) where
  e : FPath → Addr
  ty : ∀ p A, Γ p = some A → Δ.toView.Ty (e p) A.tr

namespace FEmb

variable {Γ : FCtx} {Δ : Ctx}

/-- A path's address: its own path's, then the components. -/
def path (E : FEmb Γ Δ) : FPath → Addr
  | .fst p => .step (E.path p) .fst
  | .snd p => .step (E.path p) .snd
  | p => E.e p

/-- ⭐**A typed path's address has the translated type.** -/
theorem ty_path (E : FEmb Γ Δ) : ∀ {p : FPath} {A : FTy}, Γ.ty p = some A →
    Δ.toView.Ty (E.path p) A.tr
  | .root _, _, h => E.ty _ _ h
  | .box _, _, h => E.ty _ _ h
  | .dia _, _, h => E.ty _ _ h
  | .fst p, A, h => by
      simp only [FCtx.ty] at h
      cases hp : Γ.ty p with
      | none => rw [hp] at h; cases h
      | some C =>
          rw [hp] at h
          cases C with
          | prod A' B =>
              cases h
              exact ⟨(E.ty_path hp).1, B.tr, (E.ty_path hp).2⟩
          | _ => cases h
  | .snd p, A, h => by
      simp only [FCtx.ty] at h
      cases hp : Γ.ty p with
      | none => rw [hp] at h; cases h
      | some C =>
          rw [hp] at h
          cases C with
          | prod B A' =>
              cases h
              exact ⟨(E.ty_path hp).1, B.tr, (E.ty_path hp).2⟩
          | _ => cases h

/-- Under `∀n:A`: the root `n` at the new slot. -/
def ins (E : FEmb Γ Δ) (n : ℕ) (A : FTy) (hA : Δ.toView.WfTy A.tr) :
    FEmb (Γ.ins n A) (Δ.bind A.tr hA) where
  e p := if p = .root n then .root ⟨Δ.focus, .bnd Δ.sd⟩ else E.e p
  ty p B h := by
    simp only [FCtx.ins] at h
    split at h
    · cases h
      rw [if_pos ‹_›]
      exact Δ.ty_slot A.tr hA
    · rw [if_neg ‹_›]
      exact ⟨(E.ty p B h).1, (Δ.le_bind _ hA).ref (E.ty p B h).2⟩

/-- A necessary object's content at `□`'s branch: `(q.app c).at c`. -/
abbrev boxVal (E : FEmb Γ Δ) (q : FPath) : Addr :=
  .step (.step (E.path q) (.app (Δ.newAt Δ.focus))) (.at (Δ.newAt Δ.focus))

/-- The content is typed at `□`'s branch. -/
theorem ty_boxVal (E : FEmb Γ Δ) {q : FPath} {A : FTy} (h : Γ.ty q = some (.box A)) :
    (WFF.boxCtx Δ).toView.Ty (E.boxVal q) A.tr := by
  have hq := E.ty_path h
  refine ⟨rfl, .at (.bnd 0) A.tr, (Δ.inc_nu _ Δ.here).tree.ref hq.2, ?_, ?_⟩
  · change (Δ.nu _ Δ.here).tree.Arrow (E.path q).pos (Δ.newAt Δ.focus)
    rw [hq.1]
    exact Δ.arrow_nu _ Δ.here
  · simp only [Ty.inst, WRef.inst, if_pos, FTy.tr_inst]

/-- Into `□`'s view: the necessary objects' contents at `□`'s branch. -/
def box (E : FEmb Γ Δ) : FEmb Γ.boxIn (WFF.boxCtx Δ) where
  e p := match p with
    | .box q => E.boxVal q
    | p => E.e p
  ty p A h := by
    cases p with
    | box q =>
        simp only [FCtx.boxIn] at h
        split at h
        · rename_i B hq
          cases h
          exact E.ty_boxVal hq
        · cases h
    | _ => cases h

/-- A typed possible object, in the logic. -/
theorem dia_ty (E : FEmb Γ Δ) {x : FPath} (hx : ∃ A, Γ.ty x = some (.dia A)) :
    ∃ X, Δ.toView.Ty (E.path x) (.dia X) :=
  hx.elim fun A h => ⟨A.tr, E.ty_path h⟩

/-- `x`'s content at `□`'s branch is typed in `◇_x`'s body. -/
theorem ty_cont (E : FEmb Γ Δ) {x : FPath} {A : FTy} (h : Γ.ty x = some (.dia A)) :
    (WFF.diaXCtx Δ (E.path x) (E.dia_ty ⟨A, h⟩)).toView.Ty (Δ.cont (E.path x)) A.tr := by
  have hw : (Δ.nu Δ.focus Δ.here).tree.Wit (Δ.cont (E.path x)) A.tr := by
    obtain ⟨hp, hr⟩ := E.ty_path h
    refine ⟨A.tr, (Δ.inc_nu _ Δ.here).tree.ref hr, ?_, (FTy.tr_inst _ A 0).symm⟩
    rw [hp]
    exact Δ.arrow_nu _ Δ.here
  exact ⟨rfl, ((Tree.le_openW _ _).wit hw).ref hw.opened_openW⟩

/-- Into `◇_x`'s view: `x`'s content, and the necessary objects' contents. -/
def dia (E : FEmb Γ Δ) (x : FPath) (hx : ∃ A, Γ.ty x = some (.dia A)) :
    FEmb (Γ.diaIn x) (WFF.diaXCtx Δ (E.path x) (E.dia_ty hx)) where
  e p := match p with
    | .dia _ => Δ.cont (E.path x)
    | .box q => E.boxVal q
    | p => E.e p
  ty p A h := by
    cases p with
    | dia q =>
        simp only [FCtx.diaIn] at h
        split at h
        · subst q
          cases hq : Γ.ty x with
          | none => rw [hq] at h; cases h
          | some C =>
              rw [hq] at h
              cases C with
              | dia B =>
                  cases h
                  exact E.ty_cont hq
              | _ => cases h
        · cases h
    | box q =>
        have hb := (E.box).ty (.box q) A h
        exact ⟨hb.1, (Tree.le_openW _ _).ref hb.2⟩
    | _ => cases h

end FEmb

/-! ### Terms and formulas -/

section Tr

variable {Γ : FCtx} {Δ : Ctx}

mutual
  /-- A function application, translated. -/
  def FFunc.tr (E : FEmb Γ Δ) : {n : ℕ} → FFunc σ Γ n → Func σ Δ.toView n
    | _, .F f => .F f
    | _, .eval g t => .eval (FFunc.tr E g) (FTerm.tr E t)

  /-- ⭐**A flat term, translated**: paths as their addresses. -/
  def FTerm.tr (E : FEmb Γ Δ) : FTerm σ Γ → Term σ Δ.toView .base
    | .var p h => .var (E.path p) (E.ty_path h)
    | .func f => .func (FFunc.tr E f)
end

/-- A relation application, translated. -/
def FRel.tr (E : FEmb Γ Δ) : {n : ℕ} → FRel σ Γ n → Rel σ Δ.toView n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (FRel.tr E ρ) (FTerm.tr E t)

end Tr

/-- ⭐**A flat formula, translated** along an embedding: `□` as `WFF.box`, `◇_x` as
    `WFF.diaX`, `∀n:A` as `∀` with `n` at the new slot. -/
def FForm.tr : {Γ : FCtx} → FForm σ Γ → (Δ : Ctx) → FEmb Γ Δ → WFF σ Δ
  | _, .atom ρ, _, E => .atom (FRel.tr E ρ)
  | _, .eq s t, _, E => .eq (FTerm.tr E s) (FTerm.tr E t)
  | _, .bot, _, _ => .bot
  | _, .imp φ ψ, Δ, E => .imp (φ.tr Δ E) (ψ.tr Δ E)
  | _, .and φ ψ, Δ, E => .and (φ.tr Δ E) (ψ.tr Δ E)
  | _, .or φ ψ, Δ, E => .or (φ.tr Δ E) (ψ.tr Δ E)
  | _, .all n A φ, Δ, E =>
      .all A.tr (A.wfTy Δ.here) (φ.tr _ (E.ins n A (A.wfTy Δ.here)))
  | _, .ex n A φ, Δ, E =>
      .ex A.tr (A.wfTy Δ.here) (φ.tr _ (E.ins n A (A.wfTy Δ.here)))
  | _, .box φ, _, E => WFF.box (φ.tr _ E.box)
  | _, .dia x hx φ, _, E => WFF.diaX (E.path x) (E.dia_ty hx) (φ.tr _ (E.dia x hx))

/-! ## The translation means the same -/

section Sem

variable {M : Model.{u} σ}

/-- An assignment matching an environment along an embedding, on the view's own paths. -/
def FEmb.Matches {Γ : FCtx} {Δ : Ctx} (E : FEmb Γ Δ) (η : Env M)
    (α : FPath → Option M.frame.Obj) : Prop :=
  ∀ p A, Γ p = some A → α p = η.get (E.e p)

/-- ⭐**A typed path's value is its address's.** -/
theorem FEmb.val_path {Γ : FCtx} {Δ : Ctx} (E : FEmb Γ Δ) {η : Env M}
    {α : FPath → Option M.frame.Obj} (h : E.Matches η α) :
    ∀ {p : FPath} {A : FTy}, Γ.ty p = some A → FPath.val M α p = η.get (E.path p)
  | .root _, _, hp => h _ _ hp
  | .box _, _, hp => h _ _ hp
  | .dia _, _, hp => h _ _ hp
  | .fst p, _, hp => by
      simp only [FCtx.ty] at hp
      cases hq : Γ.ty p with
      | none => rw [hq] at hp; cases hp
      | some C =>
          simp only [FPath.val, E.val_path h hq]
          rfl
  | .snd p, _, hp => by
      simp only [FCtx.ty] at hp
      cases hq : Γ.ty p with
      | none => rw [hq] at hp; cases hp
      | some C =>
          simp only [FPath.val, E.val_path h hq]
          rfl

/-- A typed path's address is supported by the tree. -/
theorem FEmb.supp_path {Γ : FCtx} {Δ : Ctx} (E : FEmb Γ Δ) {p : FPath} {A : FTy}
    (hp : Γ.ty p = some A) : Δ.tree.SuppAddr (E.path p) :=
  (Δ.good.ref (E.ty_path hp).2).1

mutual
  theorem FFunc.interp_tr {Γ : FCtx} {Δ : Ctx} (E : FEmb Γ Δ) {η : Env M}
      {α : FPath → Option M.frame.Obj} (h : E.Matches η α) :
      ∀ {n : ℕ} (g : FFunc σ Γ n),
        FFunc.interp M (η.world Δ.focus) α g = Func.interp η (FFunc.tr E g)
    | _, .F _ => by simp only [FFunc.interp, Func.interp, FFunc.tr]
    | _, .eval g t => by
        simp only [FFunc.interp, Func.interp, FFunc.tr, FFunc.interp_tr E h g,
          FTerm.interp_tr E h t]

  /-- ⭐**A flat term's value is its translation's.** -/
  theorem FTerm.interp_tr {Γ : FCtx} {Δ : Ctx} (E : FEmb Γ Δ) {η : Env M}
      {α : FPath → Option M.frame.Obj} (h : E.Matches η α) :
      ∀ t : FTerm σ Γ, FTerm.interp M (η.world Δ.focus) α t = Term.interp η (FTerm.tr E t)
    | .var _ hp => by
        simp only [FTerm.interp, Term.interp, FTerm.tr]
        exact E.val_path h hp
    | .func f => by
        simp only [FTerm.interp, Term.interp, FTerm.tr, FFunc.interp_tr E h f]
end

theorem FRel.interp_tr {Γ : FCtx} {Δ : Ctx} (E : FEmb Γ Δ) {η : Env M}
    {α : FPath → Option M.frame.Obj} (h : E.Matches η α) :
    ∀ {n : ℕ} (ρ : FRel σ Γ n), FRel.interp M (η.world Δ.focus) α ρ = Rel.interp η (FRel.tr E ρ)
  | _, .R _ => by simp only [FRel.interp, Rel.interp, FRel.tr]
  | _, .eval ρ t => by
      simp only [FRel.interp, Rel.interp, FRel.tr, FRel.interp_tr E h ρ, FTerm.interp_tr E h t]

/-- Under `∀n:A`, the slot given `o`: the updated assignment matches. -/
theorem FEmb.matches_ins {Γ : FCtx} {Δ : Ctx} (E : FEmb Γ Δ) {η : Env M}
    {α : FPath → Option M.frame.Obj} (h : E.Matches η α) (n : ℕ) (A : FTy)
    (hA : Δ.toView.WfTy A.tr) (o : M.frame.Obj) :
    (E.ins n A hA).Matches (η.set ⟨Δ.focus, .bnd Δ.sd⟩ o) (FPath.upd M α n o) := by
  intro p B hp
  simp only [FPath.upd, FEmb.ins]
  split
  · rename_i e
    subst e
    exact (Env.set_root_eq η o rfl).symm
  · rename_i e
    simp only [FCtx.ins, if_neg e] at hp
    rw [h p B hp]
    exact (Env.Agree.set_slot (Γ := Δ) η o).get (Δ.good.ref (E.ty p B hp).2).1

/-- A necessary object's content at `□`'s branch, sent to `v`, is its value applied at `v`. -/
theorem FEmb.get_boxVal {Γ : FCtx} {Δ : Ctx} (E : FEmb Γ Δ) {η : Env M}
    {α : FPath → Option M.frame.Obj} (h : E.Matches η α) {q : FPath} {A : FTy}
    (hq : Γ.ty q = some (.box A)) (v : M.frame.W) :
    (η.push (Δ.newAt Δ.focus) v).get (E.boxVal q) = FPath.boxAt M α v (.box q) := by
  have hw : (η.push (Δ.newAt Δ.focus) v).world (Δ.newAt Δ.focus) = v := if_pos rfl
  change (((η.push (Δ.newAt Δ.focus) v).get (E.path q)).bind
    (M.stepObj (η.push (Δ.newAt Δ.focus) v).world · _)).bind
      (M.stepObj (η.push (Δ.newAt Δ.focus) v).world · _) = _
  rw [← (Env.Agree.push_self η (Δ.toView.not_has_bd Δ.focus) v).get (E.supp_path hq)]
  simp only [Model.stepObj, hw, FPath.boxAt, E.val_path h hq]

/-- Into `□`'s view, at the successor `v`: the assignment matches. -/
theorem FEmb.matches_box {Γ : FCtx} {Δ : Ctx} (E : FEmb Γ Δ) {η : Env M}
    {α : FPath → Option M.frame.Obj} (h : E.Matches η α) (v : M.frame.W) :
    E.box.Matches (η.push (Δ.newAt Δ.focus) v) (FPath.boxAt M α v) := by
  intro p B hp
  cases p with
  | box q =>
      simp only [FCtx.boxIn] at hp
      cases hq : Γ.ty q with
      | none => rw [hq] at hp; cases hp
      | some C =>
          rw [hq] at hp
          cases C with
          | box A => exact (E.get_boxVal h hq v).symm
          | _ => cases hp
  | _ => cases hp

/-- Into `◇_x`'s view, at the successor `v`: the assignment matches. -/
theorem FEmb.matches_dia {Γ : FCtx} {Δ : Ctx} (E : FEmb Γ Δ) {η : Env M}
    {α : FPath → Option M.frame.Obj} (h : E.Matches η α) (x : FPath)
    (hx : ∃ A, Γ.ty x = some (.dia A)) (v : M.frame.W) :
    (E.dia x hx).Matches (η.push (Δ.newAt Δ.focus) v) (FPath.diaAt M α x v) := by
  intro p B hp
  cases p with
  | dia q =>
      simp only [FCtx.diaIn] at hp
      split at hp
      · rename_i e
        subst e
        obtain ⟨A, hA⟩ := hx
        have hw : (η.push (Δ.newAt Δ.focus) v).world (Δ.newAt Δ.focus) = v := if_pos rfl
        simp only [FPath.diaAt, ↓reduceIte]
        change _ = ((η.push (Δ.newAt Δ.focus) v).get (E.path q)).bind
          (M.stepObj (η.push (Δ.newAt Δ.focus) v).world · _)
        rw [← (Env.Agree.push_self η (Δ.toView.not_has_bd Δ.focus) v).get (E.supp_path hA)]
        simp only [Model.stepObj, hw, E.val_path h hA]
      · cases hp
  | box q => exact E.matches_box h v (.box q) B hp
  | _ => cases hp

/-- ⭐⭐**The translation lemma**: a flat formula's translation is satisfied just when the
    formula holds by Kripke's clauses, at the focus's world, under a matching assignment. -/
theorem FForm.sat_tr : ∀ {Γ : FCtx} (φ : FForm σ Γ) {Δ : Ctx} (E : FEmb Γ Δ) (η : Env M)
    (α : FPath → Option M.frame.Obj), E.Matches η α →
    (sat η (φ.tr Δ E) ↔ φ.holds M (η.world Δ.focus) α)
  | _, .atom ρ, _, E, η, α, h => by
      simp only [FForm.tr, sat, FForm.holds, FRel.interp_tr E h ρ]
  | _, .eq s t, _, E, η, α, h => by
      simp only [FForm.tr, sat, FForm.holds, FTerm.interp_tr E h s, FTerm.interp_tr E h t]
  | _, .bot, _, _, _, _, _ => Iff.rfl
  | _, .imp φ ψ, _, E, η, α, h => imp_congr (φ.sat_tr E η α h) (ψ.sat_tr E η α h)
  | _, .and φ ψ, _, E, η, α, h => and_congr (φ.sat_tr E η α h) (ψ.sat_tr E η α h)
  | _, .or φ ψ, _, E, η, α, h => or_congr (φ.sat_tr E η α h) (ψ.sat_tr E η α h)
  | _, .all n A φ, Δ, E, η, α, h => by
      simp only [FForm.tr, sat, FForm.holds]
      have e : η.sem A.tr = A.sem := FTy.ofTy_tr _ A
      rw [e]
      exact forall_congr' fun d => φ.sat_tr _ _ _ (E.matches_ins h n A _ _)
  | _, .ex n A φ, Δ, E, η, α, h => by
      simp only [FForm.tr, sat, FForm.holds]
      have e : η.sem A.tr = A.sem := FTy.ofTy_tr _ A
      rw [e]
      exact exists_congr fun d => φ.sat_tr _ _ _ (E.matches_ins h n A _ _)
  | _, .box φ, Δ, E, η, α, h => by
      simp only [FForm.tr, FForm.holds]
      refine forall_congr' fun v => imp_congr Iff.rfl ?_
      have hw : (η.push (Δ.newAt Δ.focus) v).world (WFF.boxCtx Δ).focus = v := if_pos rfl
      have := φ.sat_tr _ _ _ (E.matches_box h v)
      rw [hw] at this
      exact this
  | _, .dia x hx φ, Δ, E, η, α, h => by
      simp only [FForm.tr, FForm.holds]
      have hw : ∀ v, (η.push (Δ.newAt Δ.focus) v).world (Δ.newAt Δ.focus) = v :=
        fun _ => if_pos rfl
      have key : ∀ v, ((η.push (Δ.newAt Δ.focus) v).get (Δ.cont (E.path x))) =
          (FPath.val M α x).bind (M.diaObj · v) := fun v => by
        have := E.matches_dia h x hx v (.dia x)
        obtain ⟨A, hA⟩ := hx
        simp only [FPath.diaAt, ↓reduceIte] at this
        exact (this A (by simp only [FCtx.diaIn, ↓reduceIte, hA])).symm
      constructor
      · intro hs
        by_contra hn
        refine hs fun v hv ⟨hy, hφ⟩ => hn ⟨v, hv, (key v) ▸ hy, ?_⟩
        have := (φ.sat_tr _ _ _ (E.matches_dia h x hx v)).mp hφ
        rwa [show (WFF.diaXCtx Δ (E.path x) (E.dia_ty hx)).focus = Δ.newAt Δ.focus from rfl,
          hw] at this
      · rintro ⟨v, hv, hy, hφ⟩ hs
        refine hs v hv ⟨(key v).symm ▸ hy, ?_⟩
        refine (φ.sat_tr _ _ _ (E.matches_dia h x hx v)).mpr ?_
        rwa [show (WFF.diaXCtx Δ (E.path x) (E.dia_ty hx)).focus = Δ.newAt Δ.focus from rfl,
          hw]

end Sem

/-! ## Conservativity at the root -/

section Root

/-- The empty view's embedding into the root context. -/
def FEmb.empty : FEmb FCtx.empty Ctx.root :=
  ⟨fun _ => .root ⟨[], .bnd 0⟩, fun _ _ h => by cases h⟩

/-- A closed flat formula's translation at the root. -/
def FForm.trRoot (φ : FForm σ FCtx.empty) : WFF σ Ctx.root := φ.tr Ctx.root FEmb.empty

/-- A closed flat formula's translation holds just when the formula does, under the empty
    assignment. -/
theorem FForm.sat_trRoot {M : Model.{u} σ} (φ : FForm σ FCtx.empty) (η : Env M) :
    sat η φ.trRoot ↔ φ.holds M (η.world Ctx.root.focus) (fun _ => none) :=
  φ.sat_tr FEmb.empty η _ fun _ _ h => by cases h

/-- ⭐**Soundness for the flat clauses**: a translated theorem at the root holds at every world
    of every full model of the flags' laws. -/
theorem FForm.holds_of_proof {φ : FForm σ FCtx.empty} (p : Proof σ Ctx.root [] φ.trRoot)
    {M : Model.{u} σ} (hM : M.Full) (hL : M.Laws) (w : M.frame.W) :
    φ.holds M w (fun _ => none) := by
  let η : Env M := ⟨fun _ => w, fun _ => none⟩
  have hfit : η.Fits Ctx.root.tree := by
    refine ⟨fun _ _ _ ⟨_, h⟩ => absurd (Tree.at_root h).1 (List.cons_ne_nil _ _),
      fun r T h => ?_, fun y ⟨_, h, hy⟩ => ?_⟩
    · change Tree.root.entry r = some T at h
      rw [Tree.entry_root] at h
      cases h
    · rw [(Tree.at_root h).2] at hy
      cases hy
  exact (φ.sat_trRoot η).mp (p.sound hM hL η hfit (fun _ h => by cases h))

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐**Completeness for the flat clauses**: a closed flat formula holding at every world of
    every full model of the flags' laws has a translated proof. -/
theorem FForm.proof_of_valid {φ : FForm σ FCtx.empty}
    (h : ∀ (M : Model.{0} σ), M.Full → M.Laws → ∀ w, φ.holds M w (fun _ => none)) :
    Nonempty (Proof σ Ctx.root [] φ.trRoot) :=
  completeness fun M hM hL η _ => (φ.sat_trRoot η).mpr (h M hM.full hL _)

/-- ⭐⭐**Conservativity over flat K**: a closed flat formula's translation is a theorem at the
    root just when the formula holds, by Kripke's clauses, at every world of every full model of
    the flags' laws. -/
theorem FForm.proves_iff (φ : FForm σ FCtx.empty) :
    Nonempty (Proof σ Ctx.root [] φ.trRoot) ↔
      ∀ (M : Model.{0} σ), M.Full → M.Laws → ∀ w, φ.holds M w (fun _ => none) :=
  ⟨fun ⟨p⟩ _ hM hL w => FForm.holds_of_proof p hM hL w, FForm.proof_of_valid⟩

/-- ⭐**K's axiom, flat**, is a theorem at the root whatever the flags. -/
theorem FForm.proof_K (φ ψ : FForm σ FCtx.empty.boxIn) :
    Nonempty (Proof σ Ctx.root [] (((φ.imp ψ).box).imp (φ.box.imp ψ.box)).trRoot) :=
  FForm.proof_of_valid fun _ _ _ _ h₁ h₂ v hv => h₁ v hv (h₂ v hv)

end Root

end V14
