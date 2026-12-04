import QML.QML_v13_SubstLaws

/-!
# QML v13 — what the strong laws say

Spec §5.16, §5.17.  Each strong law says, for a move from `p` to `q`, that objects of some type at
one end come from objects at the other:

| law | `o`, at `p` | `n`, at `q` | `n` comes from `o` |
|---|---|---|---|
| T (`p = q`), B: `box` | `□A` | `A` | `o.box ≡ n` |
| T (`p = q`), B: `dia` | `◇A` | `A` | `◇⁰_{o.dia} (o.dia ≡ n)` |
| 4: `keepB` | `□A` | `□A` | `boxtm (o.box) ≡ n` |
| 4: `keepD` | `◇A` | `◇A` | `diatm (o.dia) (o.dia) ≡ n` |
| D (`p = q`): `ext` | `◇𝟙` | `𝟙` | `◇◇⁰_{o.dia} ⊤` (`n` says nothing) |

`Cover` lists the laws in force, and `Cover.says` is the last column, a formula at `q` that does not
look back.  The rule `Proof.cover` hands over a fresh `o` with it.

Strong 5 needs no law: a necessary object `n` of a position that `p` moves to, read at all that `p`
moves to, is a term at `p` (`boxtm (n.box)`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Objects read one move away -/

namespace View

variable {V : View} {o : VarSymb} {A : VarType}

/-- A necessary object's value, at the end of a move. -/
theorem ty_box (ho : V.tree.Ref o (.VTypeBox A)) (ha : V.tree.Arrow o.pos V.focus) :
    V.Ty (.step o (.box V.focus)) A := ⟨rfl, ho, ha⟩

/-- A possible object's content, at the end of a move. -/
theorem wit_dia (ho : V.tree.Ref o (.VTypeDia A)) (ha : V.tree.Arrow o.pos V.focus) :
    V.Wit (.step o (.dia V.focus)) A := ⟨rfl, ho, ha⟩

/-- Under 4, a move goes on up a new branch. -/
theorem arrow_on (h4 : ModalSys.Four = true) {p : Pos} (ha : V.tree.Arrow p V.focus) (f : Bool) :
    (V.push f).tree.Arrow p V.new := .trans h4 ((V.tree_push f).arrow ha) (V.arrow_push f)

theorem ty_keep (h4 : ModalSys.Four = true) (ho : V.tree.Ref o (.VTypeBox A))
    (ha : V.tree.Arrow o.pos V.focus) (f : Bool) : (V.push f).Ty (.step o (.box V.new)) A :=
  ⟨rfl, (V.tree_push f).ref ho, arrow_on h4 ha f⟩

theorem poss_keep (h4 : ModalSys.Four = true) (ho : V.tree.Ref o (.VTypeDia A))
    (ha : V.tree.Arrow o.pos V.focus) : V.Poss (.step o (.dia V.new)) A :=
  ⟨⟨rfl, (V.tree_push true).ref ho, arrow_on h4 ha true⟩, V.ne_new ho.all.pos⟩

end View

/-- ⭐**4: a necessary object, kept one move away.** -/
def Term.keepB (h4 : ModalSys.Four = true) {V : View} (o : VarSymb) {A : VarType}
    (ho : V.tree.Ref o (.VTypeBox A)) (ha : V.tree.Arrow o.pos V.focus) :
    Term σ V (.VTypeBox A) := .boxtm (Term.eta A _ (View.ty_keep h4 ho ha true))

/-- ⭐**4: a possible object, kept one move away.** -/
def Term.keepD (h4 : ModalSys.Four = true) {V : View} (o : VarSymb) {A : VarType}
    (ho : V.tree.Ref o (.VTypeDia A)) (ha : V.tree.Arrow o.pos V.focus) :
    Term σ V (.VTypeDia A) :=
  .diatm (.step o (.dia V.new)) ⟨A, View.poss_keep h4 ho ha⟩
    (Term.eta A _ ((View.poss_keep h4 ho ha).1.ty _))

/-! ## The laws -/

/-- T and B's strong law holds from `p` to `q`, with the flags `t` and `b`. -/
def ModalSys.onto (t b : Bool) {α : Sort*} (p q : α) : Prop :=
  (ModalSys.T = true ∧ t = true ∧ p = q) ∨ (ModalSys.B = true ∧ b = true)

/-- ⭐**The strong laws in force**, for a move from `p` to `q`: objects of type `U` at `q` come from
    objects of type `T` at `p`. -/
inductive Cover (L : Tree) (p q : Pos) : VarType → VarType → Type where
  /-- T and B: every object is a necessary object's value along the move. -/
  | box (hs : ModalSys.onto ModalSys.TStrong ModalSys.BStrong p q) (ha : L.Arrow p q) (A :
      VarType) :
      Cover L p q (.VTypeBox A) A
  /-- T and B, witnessed: every object is a possible object's content along the move. -/
  | dia (hs : ModalSys.onto ModalSys.TStrongW ModalSys.BStrongW p q) (ha : L.Arrow p q)
      (A : VarType) : Cover L p q (.VTypeDia A) A
  /-- 4: every necessary object at the end is one of the start, kept. -/
  | keepB (h4 : ModalSys.Four = true) (hs : ModalSys.FourStrong = true) (ha : L.Arrow p q)
      (A : VarType) : Cover L p q (.VTypeBox A) (.VTypeBox A)
  /-- 4, witnessed: the same for possible objects. -/
  | keepD (h4 : ModalSys.Four = true) (hs : ModalSys.FourStrongW = true) (ha : L.Arrow p q)
      (A : VarType) : Cover L p q (.VTypeDia A) (.VTypeDia A)
  /-- D: some possible object has a nonempty extent. -/
  | ext (hs : ModalSys.DStrongW = true) (e : p = q) : Cover L p q (.VTypeDia .VTypeOne) .VTypeOne

/-- The laws hold in a larger tree. -/
def Cover.mono {L L' : Tree} (h : L.Le L') {p q : Pos} {T U : VarType} : Cover L p q T U →
    Cover L' p q T U
  | .box hs ha A => .box hs (h.arrow ha) A
  | .dia hs ha A => .dia hs (h.arrow ha) A
  | .keepB h4 hs ha A => .keepB h4 hs (h.arrow ha) A
  | .keepD h4 hs ha A => .keepD h4 hs (h.arrow ha) A
  | .ext hs e => .ext hs e

/-- ⭐**`n` comes from `o`**, at the focus. -/
def Cover.says {Γ : Ctx} {p q : Pos} {T U : VarType} (c : Cover Γ.tree p q T U) (hq : q = Γ.focus)
    (o : VarSymb) (ho : Γ.tree.Ref o T) (hp : o.pos = p) (n : Term σ Γ.toView U) : WFF σ Γ :=
  match c, ho, n with
  | .box _ ha A, ho, n => WFF.eqH A (Term.eta A _ (View.ty_box ho (hp ▸ hq ▸ ha))) n
  | .dia _ ha A, ho, n =>
      have hy : ∃ X, Γ.Wit (.step o (.dia Γ.focus)) X := ⟨A, View.wit_dia ho (hp ▸ hq ▸ ha)⟩
      .optx (.step o (.dia Γ.focus)) hy
        (WFF.eqH A (Term.eta A _ ((View.wit_dia ho (hp ▸ hq ▸ ha)).ty hy))
          (Term.mono (Γ.le_openW _ hy).view n))
  | .keepB h4 _ ha A, ho, n => WFF.eqH (.VTypeBox A) (Term.keepB h4 o ho (hp ▸ hq ▸ ha)) n
  | .keepD h4 _ ha A, ho, n => WFF.eqH (.VTypeDia A) (Term.keepD h4 o ho (hp ▸ hq ▸ ha)) n
  | .ext _ e, ho, _ =>
      WFF.diaX o ⟨_, View.Ty.wit (V := Γ.toView) ⟨hp.trans (e.trans hq), ho⟩ false⟩ .top

/-! ## Weakening -/

theorem Term.mono_keepB {h4 : ModalSys.Four = true} {V V' : View} (h : V.Le V') {o : VarSymb}
    {A : VarType} (ho : V.tree.Ref o (.VTypeBox A)) (ha : V.tree.Arrow o.pos V.focus)
    (ho' : V'.tree.Ref o (.VTypeBox A)) (ha' : V'.tree.Arrow o.pos V'.focus) :
    Term.mono h (Term.keepB (σ := σ) h4 o ho ha) = Term.keepB h4 o ho' ha' := by
  simp only [Term.keepB, Term.mono, Term.mono_eta]
  exact congrArg _ (Term.eta_congr A (by rw [h.new]) _ _)

theorem Term.mono_keepD {h4 : ModalSys.Four = true} {V V' : View} (h : V.Le V') {o : VarSymb}
    {A : VarType} (ho : V.tree.Ref o (.VTypeDia A)) (ha : V.tree.Arrow o.pos V.focus)
    (ho' : V'.tree.Ref o (.VTypeDia A)) (ha' : V'.tree.Arrow o.pos V'.focus) :
    Term.mono h (Term.keepD (σ := σ) h4 o ho ha) = Term.keepD h4 o ho' ha' := by
  simp only [Term.keepD, Term.mono, Term.mono_eta]
  refine Term.diatm_congr (by rw [h.new]) _ _ ?_
  rw [Term.mono_eta]
  exact Term.eta_congr A (by rw [h.new]) _ _

/-- ⭐**Weakening commutes with the strong laws.** -/
theorem Cover.says_mono {Γ Γ' : Ctx} (h : Γ.Le Γ') {p q : Pos} {T U : VarType}
    (c : Cover Γ.tree p q T U) (hq : q = Γ.focus) (hq' : q = Γ'.focus) (o : VarSymb)
    (ho : Γ.tree.Ref o T) (ho' : Γ'.tree.Ref o T) (hp : o.pos = p) (n : Term σ Γ.toView U) :
    WFF.mono h (c.says hq o ho hp n) =
      (c.mono h.view.tree).says hq' o ho' hp (Term.mono h.view n) := by
  cases c with
  | box hs ha A =>
      simp only [Cover.says, Cover.mono]
      rw [WFF.eqH_mono, Term.mono_eta]
      exact congrArg (fun t => WFF.eqH _ t _) (Term.eta_congr _ (by rw [h.view.focus]) _ _)
  | dia hs ha A =>
      simp only [Cover.says, Cover.mono, WFF.mono]
      have e : VarSymb.step o (.dia Γ.focus) = .step o (.dia Γ'.focus) := by rw [h.view.focus]
      refine WFF.optx_congr e _ _ ?_
      rw [WFF.mono_mono, WFF.eqH_mono, Term.mono_eta, Term.mono_mono, Term.mono_mono]
      exact congrArg (fun t => WFF.eqH _ t _) (Term.eta_congr _ (by rw [h.view.focus]) _ _)
  | keepB h4 hs ha A =>
      simp only [Cover.says, Cover.mono]
      rw [WFF.eqH_mono, Term.mono_keepB h.view]
  | keepD h4 hs ha A =>
      simp only [Cover.says, Cover.mono]
      rw [WFF.eqH_mono, Term.mono_keepD h.view]
  | ext hs e =>
      simp only [Cover.says, Cover.mono, WFF.mono]
      have e : VarSymb.step o (.dia Γ.new) = .step o (.dia Γ'.new) := by rw [h.view.new]
      exact congrArg (fun φ => WFF.neg (.box (WFF.neg φ))) (WFF.optx_congr e _ _ rfl)

end V13
