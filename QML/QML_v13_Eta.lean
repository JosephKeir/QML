import QML.QML_v13_Move
import QML.QML_v13_Entry

/-!
# QML v13 — η-expansion of addresses

Terms name objects of base type only (`Term.var`).  An address of any type is a term by
η-expansion (`Term.eta`): a pair of its components, `boxtm` of its value up the new branch, `diatm`
of its content there.  The quantifier rules instantiate a binder at the η-expanded fresh root, so
`WFF.inst` is the one instantiation of the calculus.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

namespace View

variable {V : View} {w : VarSymb} {A B : VarType}

theorem Ty.fst (h : V.Ty w (.VTypeProd A B)) : V.Ty (.step w .fst) A := ⟨h.1, B, h.2⟩

theorem Ty.snd (h : V.Ty w (.VTypeProd A B)) : V.Ty (.step w .snd) B := ⟨h.1, A, h.2⟩

/-- A necessary address's value, up the new branch. -/
theorem Ty.box (h : V.Ty w (.VTypeBox A)) (f : Bool) : (V.push f).Ty (.step w (.box V.new)) A :=
  ⟨rfl, (V.tree_push f).ref h.2, by rw [h.1]; exact V.arrow_push f⟩

/-- A possible address's content there is a witness. -/
theorem Ty.wit (h : V.Ty w (.VTypeDia A)) (f : Bool) : (V.push f).Wit (.step w (.dia V.new)) A :=
  ⟨rfl, (V.tree_push f).ref h.2, by rw [h.1]; exact V.arrow_push f⟩

theorem Ty.poss (h : V.Ty w (.VTypeDia A)) : V.Poss (.step w (.dia V.new)) A :=
  ⟨h.wit true, by change w.pos ≠ _; rw [h.1]; exact V.ne_new V.here⟩

/-- ⭐**A witness is a value once it is opened.** -/
theorem Wit.ty {y : VarSymb} {X : VarType} (h : V.Wit y X) (hy : ∃ X, V.Wit y X) :
    (V.openW y hy).Ty y X :=
  ⟨h.1, ((V.le_openW y hy).tree.wit h.2).ref (by
    change (V.tree.modify _ V.focus).Opened y
    rw [← h.1]
    exact Tree.opened_openF_self (h.1 ▸ V.here))⟩

end View

/-- ⭐**η-expansion**: an address of the focus as a term of its type. -/
def Term.eta : (T : VarType) → {V : View} → (w : VarSymb) → V.Ty w T → Term σ V T
  | .Var, _, w, h => .var w h
  | .VTypeOne, _, _, _ => .unit
  | .VTypeProd A B, _, _, h => .pair (Term.eta A _ h.fst) (Term.eta B _ h.snd)
  | .VTypeBox A, _, _, h => .boxtm (Term.eta A _ (h.box true))
  | .VTypeDia A, V, w, h => .diatm (.step w (.dia V.new)) ⟨A, h.poss⟩
      (Term.eta A _ ((h.wit true).ty _))

/-- Equal addresses. -/
theorem Term.eta_congr (T : VarType) {V : View} {w w' : VarSymb} (e : w = w') (h : V.Ty w T)
    (h' : V.Ty w' T) : (Term.eta T w h : Term σ V T) = Term.eta T w' h' := by
  subst e
  rfl

/-- Weakening an η-expansion is η-expanding in the larger view. -/
theorem Term.mono_eta : ∀ (T : VarType) {V V' : View} (h : V.Le V') (w : VarSymb) (hw : V.Ty w T),
    Term.mono h (Term.eta (σ := σ) T w hw) = Term.eta T w (h.ty hw)
  | .Var, _, _, _, _, _ => rfl
  | .VTypeOne, _, _, _, _, _ => rfl
  | .VTypeProd A B, _, _, h, _, _ => by
      simp only [Term.eta, Term.mono, Term.mono_eta A h, Term.mono_eta B h]
  | .VTypeBox A, V, V', h, w, _ => by
      simp only [Term.eta, Term.mono, Term.mono_eta A]
      exact congrArg _ (Term.eta_congr A (by rw [h.new]) _ _)
  | .VTypeDia A, V, V', h, w, hw => by
      simp only [Term.eta, Term.mono, Term.mono_eta A]
      refine Term.diatm_congr (by rw [h.new]) _ _ ?_
      rw [Term.mono_eta A]
      exact Term.eta_congr A (by rw [h.new]) _ _

/-- ⭐**Moving an η-expanded address** η-expands the moved address. -/
theorem Term.move_eta : ∀ (T : VarType) {ρ : Pos → Pos} {ν : Root → Name} {V V' : View}
    (h : V.Moves ρ V' ν) (w : VarSymb) (hw : V.Ty w T),
    Term.move h (Term.eta T w hw : Term σ V T) = Term.eta T (w.move ρ ν) (h.ty hw)
  | .Var, _, _, _, _, _, _, _ => rfl
  | .VTypeOne, _, _, _, _, _, _, _ => rfl
  | .VTypeProd A B, _, _, _, _, h, w, hw => by
      simp only [Term.eta, Term.move, Term.move_eta A, Term.move_eta B]
      rfl
  | .VTypeBox A, ρ, ν, V, V', h, w, hw => by
      simp only [Term.eta, Term.move, Term.move_eta A]
      refine congrArg _ (Term.eta_congr A ?_ _ _)
      simp only [VarSymb.move, Step.move, upd_self]
      rw [VarSymb.move_congr (hw.2.all.imp fun p hp => upd_ne (V.ne_new hp))]
  | .VTypeDia A, ρ, ν, V, V', h, w, hw => by
      have e : (VarSymb.step w (.dia V.new)).move (upd ρ V.new V'.new) ν =
          .step (w.move ρ ν) (.dia V'.new) := by
        simp only [VarSymb.move, Step.move, upd_self]
        rw [VarSymb.move_congr (hw.2.all.imp fun p hp => upd_ne (V.ne_new hp))]
      simp only [Term.eta, Term.move, Term.move_eta A]
      refine Term.diatm_congr e _ _ ?_
      rw [Term.mono_eta A]
      exact Term.eta_congr A e _ _

/-- The next free root of the focus, after it is added, has its type. -/
theorem View.ty_newRoot (V : View) (T : VarType) :
    (V.addEntry (.decl T)).Ty (.root V.newRoot) T := ⟨rfl, Or.inl (V.entry_addEntry_self _)⟩

end V13
