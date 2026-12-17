import QML.QML_v14_Onto

/-!
# QML v14 — how the flags depend on one another

The Lean check of the flag map (`docs/writeup-notes.md` §11, `docs/v14-plan.md` §8 item 1).  "X
gives Y" means that every model meeting the conditions of X's flags meets Y's; by completeness,
Y's laws are then theorems of X.  Where Y's law instances are X's outright, this module says so
syntactically as well.

**K's rows contain T's and B's** (§11 point 2).  A value pair of T (`p → p`, with T on) or of B
(`p → q` and back, with B on) is an arrow, and the value rows' laws (`LawInst.box`, `dia`,
`ontoBox`, `ontoDia`) use the pair only through its arrow.  So with K's row of a half on, the
same half's T and B rows add nothing.
* Syntactically: every instance of a value row at a pair of any kind is an instance of K's row
  (`LawInst.box_edge`, `dia_edge`, `ontoBox_edge`, `ontoDia_edge`).  Constructive.
* In models: K's conditions give every value-pair kind's (`Model.ev_injK_edge`,
  `cont_injK_edge`, `Model.Onto.box_edge`, `dia_edge`).
Under B every arrow is a value pair of B, so there B's rows and K's say the same.  D's rows
(`ser`) have no value pairs (their successor is the one `¬ν¬` provides) and are not covered here.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Syntactically: every value-row instance is one of K's row -/

/-- A value pair of any kind is a value pair of K (an arrow). -/
theorem Tree.ArrowK.edge {L : Tree} {k : Kind} {p q : Pos} (ha : L.ArrowK k p q) :
    L.ArrowK .edge p q :=
  ha.arrow

section Syntax

variable {Γ : Ctx} {k : Kind} {t : Pos} (ha : Γ.tree.ArrowK k Γ.focus t)
include ha

/-- ⭐**K's injectivity row for necessary objects contains T's and B's**: with `inj box edge`
    on, the `box` law at a value pair of any kind is an instance of K's. -/
theorem LawInst.box_edge (he : ModalSys.inj .box .edge = true) {B : Ty}
    (x y : Term σ Γ.toView (.nu B)) :
    LawInst Γ ((WFF.eqHNu x y).move (Γ.nuE Γ.focus Γ.here ha.arrow)) (WFF.eqH (.nu B) x y) :=
  .box he ha.edge x y

/-- ⭐**K's injectivity row for possible objects contains T's and B's.** -/
theorem LawInst.dia_edge (he : ModalSys.inj .dia .edge = true) {A : Ty}
    (x y : Term σ Γ.toView (.dia A)) :
    LawInst Γ ((WFF.goto _ (Γ.arrow_nu Γ.focus Γ.here) (WFF.eqHDiaBoth x y)).move
      (Γ.nuE Γ.focus Γ.here ha.arrow)) (WFF.eqH (.dia A) x y) :=
  .dia he ha.edge x y

/-- ⭐**K's onto row for necessary objects (comprehension) contains T's and B's.** -/
theorem LawInst.ontoBox_edge (he : ModalSys.onto .box .edge = true) {B : Ty}
    (hT : Γ.toView.WfTy (B.inst 0 t)) (hB : Γ.toView.WfTy (.nu B)) :
    LawInst Γ .top (WFF.ontoBox (σ := σ) Γ ha.arrow hT hB) :=
  .ontoBox he ha.edge hT hB

/-- ⭐**K's onto row for possible objects (naming) contains T's and B's.** -/
theorem LawInst.ontoDia_edge (he : ModalSys.onto .dia .edge = true) {A : Ty}
    (hT : Γ.toView.WfTy (.at (.free t) (A.inst 0 t))) (hA : Γ.toView.WfTy (.dia A)) :
    LawInst Γ .top (WFF.ontoDia (σ := σ) Γ ha.arrow hT hA) :=
  .ontoDia he ha.edge hT hA

end Syntax

/-! ## In models: K's conditions give every value-pair kind's -/

variable {M : Model.{u} σ}

/-- A value pair of any kind in a frame is one of K (an arrow). -/
theorem Frame.RelK.edge {F : Frame.{u} σ} {k : Kind} {w v : F.W} (hk : F.RelK k w v) :
    F.RelK .edge w v :=
  hk.rel

/-- K's injectivity condition for necessary objects gives every value-pair kind's. -/
theorem Model.ev_injK_edge (M : Model.{u} σ) (he : ModalSys.inj .box .edge = true) {k : Kind}
    {w v : M.frame.W} {G : M.frame.W → SemTy M.frame.W} {a b : M.frame.Nec w G}
    (hk : M.frame.RelK k w v) (e : M.ev a v hk.rel = M.ev b v hk.rel) : a = b :=
  M.ev_injK he hk.edge e

/-- K's injectivity condition for possible objects gives every value-pair kind's. -/
theorem Model.cont_injK_edge (M : Model.{u} σ) (he : ModalSys.inj .dia .edge = true) {k : Kind}
    {w v : M.frame.W} {G : M.frame.W → SemTy M.frame.W} {p q : M.frame.Pos w G}
    (hk : M.frame.RelK k w v) (hp : M.ext p v) (hq : M.ext q v)
    (e : M.cont p v hp = M.cont q v hq) : p = q :=
  M.cont_injK he hk.edge hp hq e

/-- K's onto condition for necessary objects gives every value-pair kind's. -/
theorem Model.Onto.box_edge (hO : M.Onto) (he : ModalSys.onto .box .edge = true) {k : Kind}
    (V : View) (B : Ty) (ws : WRef → M.frame.W)
    (hws : ∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) (hB : V.WfTy (.nu B))
    {v : M.frame.W} (hk : M.frame.RelK k (ws (.free V.focus)) v)
    (x : M.frame.Dom (ws (.free V.focus)) (SemTy.ofTy (RefMap.cons v ws) (ws (.free V.focus)) B)) :
    ∃ n : M.frame.Nec (ws (.free V.focus))
        (fun u => SemTy.ofTy (RefMap.cons u ws) (ws (.free V.focus)) B),
      ∀ h, M.ev n v h = x :=
  hO.box he V B ws hws hB hk.edge x

/-- K's onto condition for possible objects gives every value-pair kind's. -/
theorem Model.Onto.dia_edge (hO : M.Onto) (he : ModalSys.onto .dia .edge = true) {k : Kind}
    (V : View) (A : Ty) (ws : WRef → M.frame.W)
    (hws : ∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) (hA : V.WfTy (.dia A))
    {v : M.frame.W} (hk : M.frame.RelK k (ws (.free V.focus)) v)
    (x : M.frame.Dom v (SemTy.ofTy (RefMap.cons v ws) v A)) :
    ∃ p : M.frame.Pos (ws (.free V.focus)) (fun u => SemTy.ofTy (RefMap.cons u ws) u A),
      ∃ h : M.ext p v, M.cont p v h = x :=
  hO.dia he V A ws hws hA hk.edge x

end V14
