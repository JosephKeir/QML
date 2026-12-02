import QML.QML_v13_Model
import QML.QML_v13_WFF

/-!
# QML v13 — values of terms and satisfaction

Spec §5.6, D15.  A term's value is an object (`Frame.Obj`, with its world and type), or none
(`Term.interp`).  `Model.Full` says every term has one in every fitting environment; every model
has this property (`Model.full`, by compiling to combinators, `QML_v13_Full`).  Values are
untyped data like environments, so environments that agree give equal values, with no transport
between worlds; that they have the term's type at the focus's world is a theorem.  At the modal
formers:
* `boxtm t` is a necessary object whose value at each successor `v` is `t`'s value on the path
  extended by `v`;
* `diatm x t` is a possible object with `x`'s extent whose content at each `v` of it is `t`'s
  value there (where `x`'s content is present).

Satisfaction (`sat`): `□` quantifies successors on the pushed environment, `◇⁰_y` says `y` is
present, `⇑` keeps the environment (the focus is the formula's own).
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-- An object of a type at a world. -/
abbrev Frame.obj {F : Frame.{u} σ} {w : F.W} (T : VarType) (x : F.Dom T w) : F.Obj := ⟨w, T, x⟩

/-- A function of `n` base arguments at some world. -/
abbrev Frame.FObj (F : Frame.{u} σ) (n : ℕ) : Type u := Σ w : F.W, (Fin n → F.D w) → F.D w

/-- A predicate of `n` base arguments at some world. -/
abbrev Frame.RObj (F : Frame.{u} σ) (n : ℕ) : Type u := Σ w : F.W, (Fin n → F.D w) → Prop

noncomputable section

/-- A pair of two objects, at the first one's world. -/
def Frame.Obj.pair {F : Frame.{u} σ} (o₁ o₂ : F.Obj) : Option F.Obj :=
  (Frame.Obj.as o₁.1 o₂.2.1 o₂).map fun b =>
    ⟨o₁.1, .VTypeProd o₁.2.1 o₂.2.1, ((o₁.2.2, b) : F.Dom o₁.2.1 o₁.1 × F.Dom o₂.2.1 o₁.1)⟩

open Classical in
/-- ⭐**A necessary object from its values**: one at `w` whose value at each successor `v` is
    `I v`, if there is one. -/
def Model.boxVal (A : VarType) (w : M.frame.W) (I : M.frame.W → Option M.frame.Obj) :
    Option M.frame.Obj :=
  if h : ∃ n : M.frame.Nec A w, ∀ v (hv : M.frame.R w v), I v = some ⟨v, A, M.necEval n v hv⟩
  then some ⟨w, .VTypeBox A, h.choose⟩ else none

open Classical in
/-- ⭐**A possible object from its contents**: one at `w` with the extent of the possible object
    `ox` and the content `I v` at each world `v` of it, if there is one. -/
def Model.diaVal (A : VarType) (w : M.frame.W) (ox : Option M.frame.Obj)
    (I : M.frame.W → Option M.frame.Obj) : Option M.frame.Obj :=
  match ox with
  | some ⟨_, .VTypeDia _, p⟩ =>
      if h : ∃ q : M.frame.Pos A w, (∀ v, M.posExt q v ↔ M.posExt p v) ∧
          ∀ v (hv : M.posExt q v), I v = some ⟨v, A, M.posVal q v hv⟩
      then some ⟨w, .VTypeDia A, h.choose⟩ else none
  | _ => none

open Classical in
mutual
  /-- Function applications: the function of the remaining arguments, at the focus's world. -/
  def Func.interp : (η : Env M) → {Γ : Ctx} → {n : ℕ} → Func σ Γ n → Option (M.frame.FObj n)
    | η, Γ, _, .F f =>
        some ⟨η.world Γ.focus, fun args =>
          M.frame.funcInterp f.1 _ (fun i => args (Fin.cast f.2 i))⟩
    | η, _, _, .eval g t =>
        (Func.interp η g).bind fun G =>
          ((Term.interp η t).bind (Frame.Obj.as G.1 .Var)).map fun d =>
            ⟨G.1, fun args => G.2 (Fin.cons d args)⟩

  /-- ⭐**The value of a term**, if it has one. -/
  def Term.interp : (η : Env M) → {Γ : Ctx} → {T : VarType} → Term σ Γ T → Option M.frame.Obj
    | η, _, _, .var v _ => η.get v
    | η, _, _, .func f => (Func.interp η f).map fun G => ⟨G.1, .Var, G.2 Fin.elim0⟩
    | η, Γ, _, .unit => some ⟨η.world Γ.focus, .VTypeOne, PUnit.unit⟩
    | η, _, _, .pair s t =>
        (Term.interp η s).bind fun o₁ => (Term.interp η t).bind fun o₂ => o₁.pair o₂
    | η, Γ, _, .boxtm (A := A) t =>
        Model.boxVal A (η.world Γ.focus) fun v => Term.interp (η.push Γ.focus v) t
    | η, Γ, _, .diatm (A := A) x _ t =>
        Model.diaVal A (η.world Γ.focus) (η.get x) fun v => Term.interp (η.push Γ.focus v) t
end

/-- Relation applications: the predicate of the remaining arguments, at the focus's world. -/
def Rel.interp (η : Env M) : {Γ : Ctx} → {n : ℕ} → Rel σ Γ n → Option (M.frame.RObj n)
  | Γ, _, .R r =>
      some ⟨η.world Γ.focus, fun args => M.relInterp r.1 _ (fun i => args (Fin.cast r.2 i))⟩
  | _, _, .eval ρ t =>
      (Rel.interp η ρ).bind fun P =>
        ((Term.interp η t).bind (Frame.Obj.as P.1 .Var)).map fun d =>
          ⟨P.1, fun args => P.2 (Fin.cons d args)⟩

/-- ⭐**Every term has a value** in every fitting environment (Henkin's condition).  Soundness is
    proved for every structure with it; every model has it (`Model.full`, spec D15). -/
def Model.Full (M : Model.{u} σ) : Prop :=
  ∀ (Γ : Ctx) (T : VarType) (t : Term σ Γ T) (η : Env M), η.Fits Γ.layers →
    (Term.interp η t).isSome

/-- ⭐**Satisfaction** at the formula's focus. -/
def sat : (η : Env M) → {Γ : Ctx} → {d : ℕ} → WFF σ Γ d → Prop
  | η, _, _, .atom ρ => ∃ P, Rel.interp η ρ = some P ∧ P.2 Fin.elim0
  | η, _, _, .eq s t => ∃ o, Term.interp η s = some o ∧ Term.interp η t = some o
  | _, _, _, .top => True
  | _, _, _, .bot => False
  | η, _, _, .and φ ψ => sat η φ ∧ sat η ψ
  | η, _, _, .or φ ψ => sat η φ ∨ sat η ψ
  | η, _, _, .imp φ ψ => sat η φ → sat η ψ
  | η, Γ, d, .all T φ =>
      ∀ x : M.frame.Dom T (η.world Γ.focus), sat (η.set ⟨Γ.focus, .bnd d⟩ ⟨_, T, x⟩) φ
  | η, Γ, d, .ex T φ =>
      ∃ x : M.frame.Dom T (η.world Γ.focus), sat (η.set ⟨Γ.focus, .bnd d⟩ ⟨_, T, x⟩) φ
  | η, Γ, _, .box φ => ∀ v, M.frame.R (η.world Γ.focus) v → sat (η.push Γ.focus v) φ
  | η, _, _, .optx y _ φ => (η.get y).isSome ∧ sat η φ
  | η, _, _, .up _ φ => sat η φ

end

end V13
