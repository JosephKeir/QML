import QML.QML_v14_MoveComp
import QML.QML_v14_Derived

/-!
# QML v14 — hypotheses at their own contexts, read on a board

As HOML's (`HOML/V14/Limit.lean`).  A hypothesis `y : Hyp σ` (a formula at its own context, as the
sequents and the Henkin stages take it) whose tree lies within `C`'s is read on `C`'s board at its
focus (`Hyp.img`), and a list of them gives a proof's hypotheses there (`Hyps.img`).  Reading
commutes with carrying to a larger tree (`Hyps.img_up`, `Hyps.img_wk`), so a proof whose
hypotheses are read on its board keeps that form when a rule grows the tree.  A proof on a board is
carried to a larger tree by `use` (`Pf.up`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Hypotheses on a larger board -/

theorem HypOn.ext' {B : Board} {x y : HypOn σ B} (e : x.pos = y.pos) (ef : HEq x.fml y.fml) :
    x = y := by
  obtain ⟨p, hp, φ⟩ := x
  obtain ⟨q, hq, ψ⟩ := y
  dsimp only at e
  subst e
  have := eq_of_heq ef
  subst this
  rfl

/-- Where a context's focus lies in a larger tree. -/
theorem Ctx.In.has {Δ C : Ctx} (h : Δ.In C) : C.tree.Has Δ.focus := h.tree.sk.has _ Δ.here

/-- The same place, in a larger tree. -/
theorem Ctx.In.at {C C' : Ctx} (h : C.In C') (q : Pos) (hq : C.tree.Has q) :
    (C.board.at q hq).Inc (C'.board.at q (h.tree.sk.has q hq)) := ⟨h.tree, rfl, h.sd⟩

/-- ⭐**A hypothesis carried to a larger tree.** -/
def HypOn.up {C C' : Ctx} (h : C.In C') (x : HypOn σ C.board) : HypOn σ C'.board :=
  ⟨x.pos, h.tree.sk.has _ x.has, x.fml.wk (h.at x.pos x.has)⟩

/-- Weakening is carrying to a larger tree. -/
theorem HypOn.wk_eq_up {Γ Γ' : Ctx} (h : Γ.Inc Γ') (x : HypOn σ Γ.board) :
    x.wk h = x.up h.in := rfl

/-- ⭐**A proof carried to a larger tree**, at the same place: `use`. -/
def Pf.up {C C' : Ctx} (h : C.In C') {q : Pos} {hq : C.tree.Has q} {H : List (HypOn σ C.board)}
    {φ : WFF σ (C.board.at q hq)} (p : Pf σ C.board q hq H φ) :
    Pf σ C'.board q (h.tree.sk.has q hq) (H.map (HypOn.up h)) (φ.wk (h.at q hq)) :=
  .use (h.at q hq) (fun _ x hx =>
    .ax (x := x.up h) (List.mem_map_of_mem (List.mem_of_getElem? hx))) p

/-- A proof at a place, at an equal place. -/
def Pf.refocus {B : Board} {H : List (HypOn σ B)} {Δ : Ctx} {q q' : Pos} (e : q = q')
    {hq : B.tree.Has q} {hq' : B.tree.Has q'} {φ : WFF σ Δ} (k : Δ.Inc (B.at q hq))
    (k' : Δ.Inc (B.at q' hq')) (p : Pf σ B q hq H (φ.wk k)) : Pf σ B q' hq' H (φ.wk k') := by
  subst e
  exact p

/-! ## Hypotheses read on a board -/

/-- ⭐**Within a board's tree**: `Ctx.In`, read off the board alone, so that contexts on one board
    (refocused ones) have the same hypotheses' readings. -/
def Ctx.InB (Δ : Ctx) (B : Board) : Prop := Δ.tree.Le B.tree ∧ Δ.sd = B.tree.nextSlot

theorem Ctx.In.toB {Δ C : Ctx} (h : Δ.In C) : Δ.InB C.board := ⟨h.tree, h.sd⟩

/-- ⭐**A hypothesis on a board**: its formula, read at its focus there. -/
def Hyp.imgB (y : Hyp σ) {B : Board} (hy : y.1.InB B) : HypOn σ B :=
  ⟨y.1.focus, hy.1.sk.has _ y.1.here, y.2.wk ⟨hy.1, rfl, hy.2⟩⟩

/-- ⭐**A hypothesis read on a board** at its focus. -/
abbrev Hyp.img (y : Hyp σ) {C : Ctx} (hy : y.1.In C) : HypOn σ C.board := y.imgB hy.toB

theorem Hyp.img_up (y : Hyp σ) {C C' : Ctx} (hy : y.1.In C) (h : C.In C') :
    (y.img hy).up h = y.img (hy.trans h) :=
  HypOn.ext' rfl (heq_of_eq (WFF.wk_wk (Ctx.inc_on hy) (h.at _ hy.has) y.2))

/-- A formula at its own context, read there. -/
theorem Hyp.img_self (Γ : Ctx) (φ : WFF σ Γ) (h : Γ.In Γ) :
    Hyp.img (⟨Γ, φ⟩ : Hyp σ) h = ⟨Γ.focus, Γ.here, φ⟩ :=
  HypOn.ext' rfl (heq_of_eq (WFF.wk_self (Ctx.inc_on h) φ))

/-- A formula at a context's place on a larger tree, read there. -/
theorem Hyp.img_on {Γ C : Ctx} (hΓ : Γ.In C) (φ : WFF σ (Γ.on C hΓ)) (h : (Γ.on C hΓ).In C) :
    Hyp.img ⟨Γ.on C hΓ, φ⟩ h = ⟨Γ.focus, hΓ.has, φ⟩ :=
  HypOn.ext' rfl (heq_of_eq (WFF.wk_self (Ctx.inc_on h) φ))

/-- A hypothesis on a board, read at its own context and back, is itself. -/
theorem HypOn.img_toHyp {Γ : Ctx} (x : HypAt σ Γ) (h : x.toHyp.1.In Γ) : x.toHyp.img h = x :=
  HypOn.ext' rfl (heq_of_eq (WFF.wk_self (Ctx.inc_on h) x.fml))

theorem HypAt.toHyp_in {Γ : Ctx} (x : HypAt σ Γ) : x.toHyp.1.In Γ := ⟨Tree.Le.refl _, rfl⟩

/-- A context's hypotheses, at their own contexts, lie within it. -/
theorem HypsIn.toHyp {Γ : Ctx} (H : List (HypAt σ Γ)) : HypsIn (H.map HypOn.toHyp) Γ := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨Tree.Le.refl _, rfl⟩

/-- ⭐**Hypotheses on a board**, each read at its focus. -/
def Hyps.img (Hs : List (Hyp σ)) {C : Ctx} (h : ∀ y ∈ Hs, y.1.In C) : List (HypOn σ C.board) :=
  Hs.pmap (fun y hy => y.imgB hy) fun y hy => (h y hy).toB

namespace Hyps

theorem img_up (Hs : List (Hyp σ)) {C C' : Ctx} (hin : ∀ y ∈ Hs, y.1.In C) (h : C.In C') :
    (img Hs hin).map (HypOn.up h) = img Hs (fun y hy => (hin y hy).trans h) := by
  induction Hs with
  | nil => rfl
  | cons y Hs ih =>
      exact congrArg₂ List.cons (Hyp.img_up y (hin y List.mem_cons_self) h)
        (ih fun z hz => hin z (List.mem_cons_of_mem _ hz))

theorem img_wk (Hs : List (Hyp σ)) {Γ Γ' : Ctx} (hin : ∀ y ∈ Hs, y.1.In Γ) (h : Γ.Inc Γ') :
    (img Hs hin).map (HypOn.wk h) = img Hs (fun y hy => (hin y hy).trans h.in) :=
  img_up Hs hin h.in

theorem mem_img {Hs : List (Hyp σ)} {C : Ctx} (h : ∀ y ∈ Hs, y.1.In C) {y : Hyp σ}
    (hy : y ∈ Hs) {hy' : y.1.In C} : y.img hy' ∈ img Hs h :=
  List.mem_pmap.mpr ⟨y, hy, rfl⟩

/-- Fewer hypotheses, fewer images. -/
theorem img_sub {Hs Hs' : List (Hyp σ)} {C : Ctx} (h : ∀ y ∈ Hs, y.1.In C)
    (h' : ∀ y ∈ Hs', y.1.In C) (hs : ∀ y ∈ Hs, y ∈ Hs') : ∀ z ∈ img Hs h, z ∈ img Hs' h' := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_pmap.mp hz
  exact mem_img h' (hs y hy) (hy' := h' y (hs y hy))

theorem img_nil {C : Ctx} (h : ∀ y ∈ ([] : List (Hyp σ)), y.1.In C) : img [] h = [] := rfl

theorem img_cons (y : Hyp σ) (Hs : List (Hyp σ)) {C : Ctx} (h : ∀ z ∈ y :: Hs, z.1.In C) :
    img (y :: Hs) h = y.img (h y List.mem_cons_self) ::
      img Hs (fun z hz => h z (List.mem_cons_of_mem _ hz)) := rfl

/-- A proof's hypotheses, read at their own contexts and back, are themselves. -/
theorem img_map_toHyp {Γ : Ctx} (H : List (HypAt σ Γ)) (h : ∀ y ∈ H.map HypOn.toHyp, y.1.In Γ) :
    img (H.map HypOn.toHyp) h = H := by
  induction H with
  | nil => rfl
  | cons x H ih =>
      exact congrArg₂ List.cons (HypOn.img_toHyp x (h _ List.mem_cons_self))
        (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

end Hyps

/-- A proof of a hypothesis read on a board, carried to a larger tree. -/
def Pf.upImg {x : Hyp σ} {H : List (Hyp σ)} {C C' : Ctx} (hx : x.1.In C) (hC : C.In C')
    (hin : ∀ y ∈ H, y.1.In C)
    (p : Pf σ C.board x.1.focus hx.has (Hyps.img H hin) (x.2.wk (Ctx.inc_on hx))) :
    Pf σ C'.board x.1.focus (hx.trans hC).has (Hyps.img H fun y hy => (hin y hy).trans hC)
      (x.2.wk (Ctx.inc_on (hx.trans hC))) :=
  Pf.cast (Hyps.img_up H hin hC) (WFF.wk_wk _ _ _) (Pf.up hC p)

end V14
