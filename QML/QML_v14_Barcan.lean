import QML.QML_v14_Leibniz
import QML.QML_v14_SubstComp
import QML.QML_v14_MoveSubst
import QML.QML_v14_EqHLaws
import QML.QML_v14_WffEq

/-!
# QML v14 — the Barcan forms

Plan §8, item 1; write-up §12.  Base objects belong to their world, so the Barcan forms speak of
the two kinds of object that cross worlds: necessary objects `y : □A` (`ν.@▢0 A`, a value at
each successor) and possible objects `o : ◇A` (a content where present).  Each form is stated
for an arbitrary body `φ(x)` at `□`'s branch `c` from the focus.

* `WFF.cbfBox`: `□∀x:A[c] φ(x) → ∀y:□A □φ(y's value)`, the converse form for necessary objects;
* `WFF.bfBox`: its converse, the Barcan form for necessary objects;
* `WFF.cbfDia`: `(∃o:◇A ◇_o φ(o's content)) → ◇∃x:A[c] φ(x)`, the converse form for possible
  objects;
* `WFF.bfDia`: its converse, the possibilist Barcan form (strong surjective K for possible
  objects, naming).

The body at the binder's slot is carried to the other side by a substitution
(`Subst.OnC.inst`): the slot goes to `y`'s value at `c`, or to `o`'s content there, opened.
-/

namespace V14

variable [ModalSys] {σ : Signature}

/-- ⭐**Every term names an object**: `∃m:T. m ≡ t`, by `∃`-introduction at `t` and the
    reflexivity of `≡`. -/
def Proof.Img.name {Γ : Ctx} {H : List (Hyp σ)} {hin : HypsIn H Γ} {T : Ty} (hT : Γ.toView.WfTy T)
    (t : Term σ Γ.toView T) :
    Proof.Img σ Γ H (.ex T hT (WFF.eqH T (Term.eta T (.root ⟨Γ.focus, .bnd Γ.sd⟩) (Γ.ty_slot T hT)
      (hT.mono (Γ.le_bind T hT))) (Term.wkB hT t))) := by
  refine .ex_intro t (Proof.Img.cast ?_ (Proof.Img.thm' (Proof.Img.eqH_refl T t)))
  unfold WFF.inst WFF.instE
  have he : ((Subst.inst Γ t.ent).at (.root ⟨Γ.focus, .bnd Γ.sd⟩)).Fits Γ.tree Γ.focus T := by
    unfold Subst.inst
    simp only [Subst.at, Subst.set_self]
    exact t.ent_fits (.refl _)
  rw [WFF.subst_eqH, Term.subst_inst_wk, Term.subst_eta T _ _ _ _ he hT]
  have e : (Subst.inst Γ t.ent).at (.root ⟨Γ.focus, .bnd Γ.sd⟩) = t.ent := by
    unfold Subst.inst
    simp only [Subst.at, Subst.set_self]
  rw [eq_of_heq (SubE.toTermT_heq rfl e rfl he hT (t.ent_fits (.refl _)) hT),
    SubE.toTermT_ent]

/-! ## `□`'s branch and the value types there -/

/-- `□`'s branch from the focus. -/
abbrev Ctx.bx (Γ : Ctx) : Pos := Γ.newAt Γ.focus

/-- A `□A` object's value type at `□`'s branch is well formed there. -/
theorem Ctx.wfTy_boxVal (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy A.boxT) :
    (WFF.boxCtx Γ).toView.WfTy (A.inst 0 Γ.bx) :=
  (Tree.WfTy.at_inv (hA.nu_inv _ (Γ.toView.good.freshB (Nat.le_refl _)))).2

/-- A `◇A` object's content type at `□`'s branch is well formed there. -/
theorem Ctx.wfTy_diaVal (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy (.dia A)) :
    (WFF.boxCtx Γ).toView.WfTy (A.inst 0 Γ.bx) :=
  hA.dia_inv _ (Γ.toView.good.freshB (Nat.le_refl _))

/-! ## Derived rules -/

/-- A typed address, as a renaming entry. -/
theorem Ctx.ty_fits {Γ : Ctx} {w : Addr} {T : Ty} (hw : Γ.toView.Ty w T) :
    (SubE.ren w : SubE σ).Fits Γ.tree Γ.focus T := hw

/-- ⭐**`∀`-elimination at an address**: the body with its slot renamed to the address, by
    `∀`-elimination at the address's η-expansion and Leibniz (the two entries read as the same
    term, `SubE.toTermT_eta_ent`), as `Proof.Img.instEta_iff`. -/
def Proof.Img.all_elimR {Γ : Ctx} {H : List (Hyp σ)} {hin : HypsIn H Γ} {T : Ty}
    {hT : Γ.toView.WfTy T}
    {φ : WFF σ (Γ.bind T hT)} (w : Addr) (hw : Γ.toView.Ty w T)
    (p : Proof.Img σ Γ H (.all T hT φ)) : Proof.Img σ Γ H (φ.instE (.ren w) (Ctx.ty_fits hw)) :=
  have hη := (Term.eta (σ := σ) T w hw hT).ent_fits (.refl _)
  have hslot : ∀ {r : Root} {U : Ty}, (Γ.bind T hT).tree.entry r = some U →
      r = ⟨Γ.focus, .bnd Γ.sd⟩ → U = T := fun hr e => by
    subst e
    exact Option.some.inj (hr.symm.trans (Tree.entry_bind_self Γ.here Γ.sd T))
  have R : SubstRel [] (Subst.inst Γ (Term.eta (σ := σ) T w hw hT).ent)
      (Subst.inst Γ (.ren w)) (Γ.bind T hT).tree :=
    { decl := fun r U hr =>
        if hrs : r = ⟨Γ.focus, .bnd Γ.sd⟩ then by
          obtain rfl := hslot hr hrs
          subst hrs
          unfold Subst.inst
          rw [Subst.set_self, Subst.set_self]
          exact .same fun _ _ hU => SubE.toTermT_eta_ent _ _ _ _ _ hU
        else by
          unfold Subst.inst
          rw [Subst.set_ne hrs, Subst.set_ne hrs]
          exact .same fun _ _ _ => rfl
      opened := fun y X ho hw => by
        have ho' : Γ.tree.Opened y :=
          Tree.opened_modify (f := Layer.bindF Γ.sd T) (fun _ => rfl) ho
        have hrs : y.rt ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := fun e => by
          obtain ⟨X', hX'⟩ := Γ.good.wit ho'
          exact Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ.tree) Γ.focus
            (e ▸ (Γ.good.wit' hX').1.rt)
        unfold Subst.inst
        rw [Subst.at_set hrs, Subst.at_set hrs]
        exact .same fun _ _ _ => rfl }
  have S : Supply [] Γ ([] : List (Hyp σ)) HypsIn.empty :=
    fun _ _ hi _ => False.elim (by simp at hi)
  have hx : HypsIn ([] : List (Hyp σ)) Γ := fun _ h => by cases h
  have q := Proof.Img.leib φ _ _ Γ (Subst.OnC.inst (Tree.Le.refl _) rfl rfl hη)
    (Subst.OnC.inst (Tree.Le.refl _) rfl rfl (Ctx.ty_fits hw)) [] [] hx hx R S
  .imp_elim (Proof.Img.addHyps q.1 fun _ h => by cases h) (.all_elim _ p)

/-- ⭐**`□`, read at its own branch**: `ν` up its own new branch, then the move there. -/
def Proof.Img.box_up {Γ : Ctx} {H : List (Hyp σ)} {ψ : WFF σ (WFF.boxCtx Γ)} (hin : HypsIn H Γ)
    (p : Proof.Img σ Γ H (WFF.box ψ)) : Proof.Img σ (WFF.boxCtx Γ) H ψ :=
  .goto_elim (Proof.Img.nu_up hin p)

/-- The image's new branch is one move from the image's focus. -/
theorem Ctx.Moves.box_arrow {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Γ.Moves ρ Γ' ν) :
    (Γ'.nu (ρ Γ.focus) (M.has Γ.here)).tree.Arrow (Γ'.nu (ρ Γ.focus) (M.has Γ.here)).focus
      (upd ρ Γ.bx (Γ'.newAt (ρ Γ.focus)) Γ.bx) := by
  change (Γ'.nu (ρ Γ.focus) (M.has Γ.here)).tree.Arrow Γ'.focus _
  rw [upd_self, M.view.focus]
  exact Γ'.arrow_nu _ _

/-- ⭐**`□`'s context along a map**: its branch goes to the image's. -/
theorem Ctx.Moves.box {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (M : Γ.Moves ρ Γ' ν) :
    (WFF.boxCtx Γ).Moves (upd ρ Γ.bx (Γ'.newAt (ρ Γ.focus))) (WFF.boxCtx Γ') ν := by
  have ef : ρ Γ.focus = Γ'.focus := M.view.focus.symm
  have e : (Γ'.nu (ρ Γ.focus) (M.has Γ.here)).goto _ M.box_arrow = WFF.boxCtx Γ' :=
    Ctx.goto_congr' (Ctx.nu_congr ef _ _) ((upd_self _ _ _).trans (congrArg Γ'.newAt ef)) _ _
  exact e ▸ (M.nu Γ.focus Γ.here).goto _ (Γ.arrow_nu _ Γ.here) M.box_arrow

/-- The same move into equal contexts. -/
theorem WFF.move_tgt_heq {Γ K K' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (e : K = K')
    (M : Γ.Moves ρ K ν) (M' : Γ.Moves ρ K' ν) (φ : WFF σ Γ) : HEq (φ.move M) (φ.move M') := by
  subst e
  rfl

/-- ⭐**`□` along a map** is `□` of its body along `□`'s map. -/
theorem WFF.box_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (M : Γ.Moves ρ Γ' ν)
    (ψ : WFF σ (WFF.boxCtx Γ)) : (WFF.box ψ).move M = WFF.box (ψ.move M.box) := by
  have ef : ρ Γ.focus = Γ'.focus := M.view.focus.symm
  unfold WFF.box
  simp only [WFF.move]
  have key : ∀ (f : Pos) (ef : f = Γ'.focus) (hf : Γ'.tree.Has f) {t : Pos}
      (et : t = Γ'.newAt f) (ha : (Γ'.nu f hf).tree.Arrow (Γ'.nu f hf).focus t)
      (χ : WFF σ ((Γ'.nu f hf).goto t ha)) (χ' : WFF σ (WFF.boxCtx Γ')), HEq χ χ' →
      HEq (WFF.goto t ha χ) (WFF.goto (Γ'.newAt Γ'.focus) (Γ'.arrow_nu _ Γ'.here) χ') := by
    intro f ef hf t et ha χ χ' h
    subst ef et
    cases h
    rfl
  refine WFF.nu_congr ef _ _ (key _ ef _ (upd_self _ _ _) _ _ _ ?_)
  exact WFF.move_tgt_heq (Ctx.goto_congr' (Ctx.nu_congr ef _ _)
    ((upd_self _ _ _).trans (congrArg Γ'.newAt ef)) _ _) _ _ ψ

/-! ## The bound object's value and content at `□`'s branch -/

/-- The newest slot of a context: the bound object, in the binder's body. -/
abbrev Ctx.slotAddr (Γ : Ctx) : Addr := .root ⟨Γ.focus, .bnd Γ.sd⟩

/-- The bound necessary object's value at `□`'s branch: `(y.app c).at c`. -/
abbrev Ctx.boxVal (Γ : Ctx) : Addr :=
  .step (.step Γ.slotAddr (.app Γ.bx)) (.at Γ.bx)

/-- `□`'s context grows with a binder. -/
theorem Ctx.le_boxCtx_bind (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) :
    (WFF.boxCtx Γ).tree.Le (WFF.boxCtx (Γ.bind T hT)).tree :=
  Tree.Le.add (Γ.le_bind T hT) _

/-- The bound necessary object's value fits the value type at `□`'s branch. -/
theorem Ctx.boxVal_fits (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy A.boxT) :
    (SubE.ren Γ.boxVal : SubE σ).Fits (WFF.boxCtx (Γ.bind A.boxT hA)).tree
      (WFF.boxCtx Γ).focus (A.inst 0 Γ.bx) :=
  ⟨rfl, _, ((Γ.bind A.boxT hA).inc_nu _ (Γ.bind A.boxT hA).here).tree.ref
    (Γ.ty_slot A.boxT hA).2, (Γ.bind A.boxT hA).arrow_nu _ (Γ.bind A.boxT hA).here, rfl⟩

/-- ⭐**A body, read at the bound necessary object's value**: the slot of `φ(x)` (at `□`'s
    branch) sent to `y`'s value there, in `□`'s context under `y`'s binder. -/
def WFF.atBoxVal (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy A.boxT)
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_boxVal hA))) :
    WFF σ (WFF.boxCtx (Γ.bind A.boxT hA)) :=
  WFF.subst (Subst.OnC.inst (Γ.le_boxCtx_bind A.boxT hA) rfl rfl (Γ.boxVal_fits hA)) φ

/-! ## The Barcan forms for necessary objects -/

/-- ⭐**The converse Barcan form for necessary objects**:
    `□∀x:A[c] φ(x) → ∀y:□A □φ(y's value)`. -/
def WFF.cbfBox (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy A.boxT)
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_boxVal hA))) : WFF σ Γ :=
  (WFF.box (.all _ _ φ)).imp (.all A.boxT hA (WFF.box (WFF.atBoxVal Γ hA φ)))

/-- ⭐**The Barcan form for necessary objects**: `∀y:□A □φ(y's value) → □∀x:A[c] φ(x)`. -/
def WFF.bfBox (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy A.boxT)
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_boxVal hA))) : WFF σ Γ :=
  (WFF.all A.boxT hA (WFF.box (WFF.atBoxVal Γ hA φ))).imp (WFF.box (.all _ _ φ))

/-! ## The Barcan forms for possible objects -/

/-- The bound possible object, in its binder's body. -/
theorem Ctx.slot_dia (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy (.dia A)) :
    ∃ X, (Γ.bind (.dia A) hA).toView.Ty Γ.slotAddr (.dia X) :=
  ⟨A, Γ.ty_slot (.dia A) hA⟩

/-- The bound possible object's content at `□`'s branch is a possible content there. -/
theorem Ctx.wit_diaVal (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy (.dia A)) :
    (WFF.boxCtx (Γ.bind (.dia A) hA)).tree.Wit ((Γ.bind (.dia A) hA).cont Γ.slotAddr)
      (A.inst 0 Γ.bx) :=
  ⟨A, ((Γ.bind (.dia A) hA).inc_nu _ (Γ.bind (.dia A) hA).here).tree.ref
    (Γ.ty_slot (.dia A) hA).2, (Γ.bind (.dia A) hA).arrow_nu _ (Γ.bind (.dia A) hA).here, rfl⟩

/-- `◇_o`'s body context, under `o`'s binder: `□`'s branch with `o`'s content there opened. -/
abbrev Ctx.diaValCtx (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy (.dia A)) : Ctx :=
  WFF.diaXCtx (Γ.bind (.dia A) hA) Γ.slotAddr (Γ.slot_dia hA)

/-- `□`'s context grows into `◇_o`'s body context. -/
theorem Ctx.le_diaValCtx (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy (.dia A)) :
    (WFF.boxCtx Γ).tree.Le (Γ.diaValCtx hA).tree :=
  (Γ.le_boxCtx_bind (.dia A) hA).trans
    (Tree.le_openW (WFF.boxCtx (Γ.bind (.dia A) hA)).tree ((Γ.bind (.dia A) hA).cont Γ.slotAddr))

/-- The bound possible object's opened content fits the content type at `□`'s branch. -/
theorem Ctx.diaVal_fits (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy (.dia A)) :
    (SubE.ren ((Γ.bind (.dia A) hA).cont Γ.slotAddr) : SubE σ).Fits (Γ.diaValCtx hA).tree
      (WFF.boxCtx Γ).focus (A.inst 0 Γ.bx) :=
  ⟨rfl, ((Tree.le_openW _ _).wit (Γ.wit_diaVal hA)).ref (Γ.wit_diaVal hA).opened_openW⟩

/-- ⭐**A body, read at the bound possible object's content**: the slot of `φ(x)` (at `□`'s
    branch) sent to `o`'s content there, opened, in `◇_o`'s body under `o`'s binder. -/
def WFF.atDiaVal (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy (.dia A))
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_diaVal hA))) :
    WFF σ (Γ.diaValCtx hA) :=
  WFF.subst (Subst.OnC.inst (Γ.le_diaValCtx hA) rfl rfl (Γ.diaVal_fits hA)) φ

/-- ⭐**The converse Barcan form for possible objects**:
    `(∃o:◇A ◇_o φ(o's content)) → ◇∃x:A[c] φ(x)`. -/
def WFF.cbfDia (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy (.dia A))
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_diaVal hA))) : WFF σ Γ :=
  (WFF.ex (.dia A) hA (WFF.diaX _ (Γ.slot_dia hA) (WFF.atDiaVal Γ hA φ))).imp
    (WFF.dia (.ex _ _ φ))

/-- ⭐**The possibilist Barcan form** (what strong surjective K for possible objects, naming,
    gives; `docs/writeup-notes.md` §0):
    `◇∃x:A[c] φ(x) → ∃o:◇A ◇_o φ(o's content)`. -/
def WFF.bfDia (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy (.dia A))
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_diaVal hA))) : WFF σ Γ :=
  (WFF.dia (.ex _ _ φ)).imp
    (WFF.ex (.dia A) hA (WFF.diaX _ (Γ.slot_dia hA) (WFF.atDiaVal Γ hA φ)))

/-! ## Derivations -/

/-- The bound necessary object's value, at a fresh root in its place: `(y₀.app c).at c`. -/
abbrev Ctx.freshBoxVal (Γ : Ctx) : Addr :=
  .step (.step (.root ⟨Γ.focus, .free Γ.nextEntry⟩) (.app Γ.bx)) (.at Γ.bx)

/-- The fresh value has the value type at `□`'s branch. -/
theorem Ctx.ty_freshBoxVal (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy A.boxT) :
    (WFF.boxCtx (Γ.addEntry A.boxT hA)).toView.Ty Γ.freshBoxVal (A.inst 0 Γ.bx) :=
  ⟨rfl, _, ((Γ.addEntry A.boxT hA).inc_nu _ (Γ.addEntry A.boxT hA).here).tree.ref
    (Γ.entry_addEntry A.boxT hA), (Γ.addEntry A.boxT hA).arrow_nu _
      (Γ.addEntry A.boxT hA).here, rfl⟩

/-- A single hypothesis is within a larger context. -/
theorem HypsIn.single {Γ Γ' : Ctx} {φ : WFF σ Γ} (h : Γ.In Γ') : HypsIn [⟨Γ, φ⟩] Γ' :=
  fun y hy => by rw [List.mem_singleton.mp hy]; exact h

/-- ⭐**A `□` hypothesis, read at `□`'s branch** of a larger context. -/
def Proof.Img.box_hyp {Γ Γ' : Ctx} {H : List (Hyp σ)} {ψ : WFF σ (WFF.boxCtx Γ)}
    (hm : ⟨Γ, WFF.box ψ⟩ ∈ H) (inc : Γ.Inc Γ') (hin : HypsIn H Γ') :
    Proof.Img σ (WFF.boxCtx Γ') H (ψ.move inc.moves.box) :=
  Proof.Img.box_up hin (Proof.Img.cast (WFF.box_move inc.moves _) (Proof.Img.ax hm inc))

/-- ⭐**`□`'s branch sent to an existing successor**: `ν`'s move along the arrow, then `goto`. -/
theorem Ctx.boxE (Δ : Ctx) {t : Pos} (ha : Δ.tree.Arrow Δ.focus t) :
    (WFF.boxCtx Δ).Moves (upd (fun p => p) Δ.bx t) (Δ.goto t ha) (fun r => r.name) := by
  have ha' : Δ.tree.Arrow Δ.focus (upd (fun p => p) Δ.bx t Δ.bx) := by rw [upd_self]; exact ha
  have e : Δ.goto _ ha' = Δ.goto t ha := Ctx.goto_congr' rfl (upd_self _ _ _) _ _
  exact e ▸ (Δ.nuE Δ.focus Δ.here ha).goto Δ.bx (Δ.arrow_nu _ Δ.here) ha'

/-- ⭐**`□`, read at an existing successor** (`ν`-elimination along the arrow, then `goto`). -/
def Proof.Img.box_at {Δ : Ctx} {H : List (Hyp σ)} {hin : HypsIn H Δ} {χ : WFF σ (WFF.boxCtx Δ)}
    {t : Pos}
    (ha : Δ.tree.Arrow Δ.focus t) (p : Proof.Img σ Δ H (WFF.box χ)) :
    Proof.Img σ (Δ.goto t ha) H (χ.move (Δ.boxE ha)) := by
  refine .goto_elim (Proof.Img.cast ?_ (Proof.Img.nu_elim ha p))
  refine WFF.goto_congr (upd_self _ _ _) _ _ ?_
  exact WFF.move_tgt_heq (Ctx.goto_congr' rfl (upd_self _ _ _) _ _) _ _ χ

/-- The instance of a `∀□` body at an address of a larger context, read at `□`'s branch. -/
theorem Ctx.allBox_on {Γ Δ : Ctx} {T : Ty} (hT : Γ.toView.WfTy T) (inc : Γ.Inc Δ)
    {w : Addr} (hw : Δ.toView.Ty w T) (ha : Δ.tree.Arrow Δ.focus Γ.bx)
    (hb : Δ.bd = (WFF.boxCtx Γ).bd) :
    (Subst.inst Δ (SubE.ren w) : Subst σ).OnC (WFF.boxCtx (Γ.bind T hT)) (Δ.goto Γ.bx ha) :=
  have hT' : Δ.toView.WfTy T := inc.wfTy hT
  (((Subst.OnC.inst (σ := σ) (Γ := Δ) (hT := hT') (Tree.Le.refl _) rfl rfl
    (Ctx.ty_fits hw)).goto Γ.bx ((Δ.le_bind T hT').sk.arrow ha) ha)).restrict
    ((Ctx.bind_le hT hT' inc.tree inc.focus inc.sd.symm rfl).add_into
      ((Δ.le_bind T hT').sk.has _ ha.has.2)) rfl hb

/-- ⭐**A `∀□` hypothesis, instantiated and read at an existing successor**: from
    `∀y:T □ψ(y)` at `Γ`, in a larger context with an address `w : T` at the focus and a move to
    `Γ`'s `□` branch, `ψ(w)` there. -/
def Proof.Img.allBox_at {Γ Δ : Ctx} {H : List (Hyp σ)} {hin : HypsIn H Δ} {T : Ty}
    {hT : Γ.toView.WfTy T}
    {ψ : WFF σ (WFF.boxCtx (Γ.bind T hT))} (hm : ⟨Γ, .all T hT (WFF.box ψ)⟩ ∈ H)
    (inc : Γ.Inc Δ) {w : Addr} (hw : Δ.toView.Ty w T)
    (ha : Δ.tree.Arrow Δ.focus Γ.bx) (hb : Δ.bd = (WFF.boxCtx Γ).bd) :
    Proof.Img σ (Δ.goto Γ.bx ha) H (WFF.subst (Ctx.allBox_on hT inc hw ha hb) ψ) := by
  have hT₁ : Δ.toView.WfTy (T.move (fun p => p) (fun r => r.name)) := by
    rw [Ty.move_id]; exact inc.wfTy hT
  have Mb := inc.moves.bind T hT hT₁
  have p₁ : Proof.Img σ Δ H (.all _ hT₁ (WFF.box (ψ.move Mb.box))) := by
    refine Proof.Img.cast ?_ (Proof.Img.ax hm inc)
    change WFF.all _ _ ((WFF.box ψ).move Mb) = _
    rw [WFF.box_move]
  have p₂ := Proof.Img.box_at ha (Proof.Img.all_elimR w (by rw [Ty.move_id]; exact hw) p₁)
  refine Proof.Img.cast (eq_of_heq ?_) p₂
  have hab : (Δ.bind _ hT₁).tree.Arrow (Δ.bind _ hT₁).focus Γ.bx := (Δ.le_bind _ hT₁).sk.arrow ha
  have κ₂ := ((Subst.OnC.inst (σ := σ) (Γ := Δ) (hT := hT₁) (Tree.Le.refl _) rfl rfl
    (Ctx.ty_fits (by rw [Ty.move_id]; exact hw))).goto Γ.bx hab ha)
  have hle : (WFF.boxCtx (Γ.bind T hT)).tree.Le ((Δ.bind _ hT₁).goto Γ.bx hab).tree :=
    (Ctx.bind_le hT hT₁ inc.tree inc.focus inc.sd.symm (Ty.move_id T)).add_into
      ((Δ.le_bind _ hT₁).sk.has _ ha.has.2)
  have Minc : (WFF.boxCtx (Γ.bind T hT)).Inc ((Δ.bind _ hT₁).goto Γ.bx hab) :=
    ⟨hle, rfl, by ctx_simp; rw [inc.sd]⟩
  refine (WFF.move_subst _ κ₂ ((Δ.bind _ hT₁).boxE hab) (Δ.boxE ha) rfl (fun _ _ => rfl) ?_
    _).trans (HEq.trans ?_ (WFF.subst_moveFix Minc.moves (fun _ _ => rfl) κ₂ hle rfl hb ψ))
  · intro r hr
    have hr₀ : (Δ.bind _ hT₁).tree.HasRoot r := Tree.hasRoot_add hr
    have hp : upd (fun p => p) (Δ.bind _ hT₁).bx Γ.bx r.pos = r.pos :=
      upd_ne ((Δ.bind _ hT₁).toView.ne_newAt hr₀.has _)
    rw [hp]
    exact SubE.Moved.refl (fun q hq => upd_ne (Δ.toView.ne_newAt hq _))
      (κ₂.view.ok.rootIn (View.good _) hr₀)
  · refine heq_of_eq (congrArg (WFF.subst κ₂) (eq_of_heq ?_))
    refine WFF.move_move _ _ Minc.moves rfl (fun p hp => ?_) (fun _ _ => rfl) ψ
    have hΔ : (Δ.bind _ hT₁).tree.Has p := hle.sk.has _ hp
    unfold upd
    split_ifs with h₁ h₂ h₂
    · exact h₁.symm
    · exact absurd (congrArg ((Δ.bind _ hT₁).bd :: ·) inc.focus.symm) h₂
    · exact absurd h₂ ((Δ.bind _ hT₁).toView.ne_newAt hΔ _)
    · rfl

/-- ⭐**`∀`, weakened**: a `∀` in a larger context, its type kept. -/
def Proof.Img.all_wk {Γ Δ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
    {φ : WFF σ (Γ.bind T hT)} (inc : Γ.Inc Δ) (hin : HypsIn H Γ) (p : Proof.Img σ Γ H (.all T hT φ))
        :
    Proof.Img σ Δ H (.all T (inc.wfTy hT) (φ.move ((Ctx.bind_congr (Ty.move_id T) _ _) ▸
      inc.moves.bind T hT (by rw [Ty.move_id]; exact inc.wfTy hT)))) :=
  Proof.Img.cast (WFF.all_congr (Ty.move_id T) _ _ (WFF.move_tgt_heq (Ctx.bind_congr (Ty.move_id T)
    _ _) _ _ φ)) (Proof.Img.weakTo inc hin p)

/-- `m`'s content at `c`, for the body of `∀m:@c X. goto c ψ(m's content)`. -/
theorem Ctx.atUp_on {N : Ctx} {c : Pos} (ha : N.tree.Arrow N.focus c) {X : Ty}
    (hX : (N.goto c ha).toView.WfTy X) (hAX : N.toView.WfTy (.at (.free c) X)) :
    (Subst.inst (N.goto c ha) (SubE.ren (.step N.slotAddr (.at c))) : Subst σ).OnC
      ((N.goto c ha).bind X hX) ((N.bind _ hAX).goto c ((N.le_bind _ hAX).sk.arrow ha)) :=
  Subst.OnC.inst (Γ := N.goto c ha) (hT := hX)
    (Δ := (N.bind _ hAX).goto c ((N.le_bind _ hAX).sk.arrow ha)) (N.le_bind _ hAX) rfl rfl
    (Ctx.ty_fits (T := X) (w := .step N.slotAddr (.at c))
      (Γ := (N.bind _ hAX).goto c ((N.le_bind _ hAX).sk.arrow ha))
      ⟨rfl, (N.ty_slot _ hAX).2⟩)

/-- ⭐**`∀` over `@c X`, read at `c`**: `∀m:@c X. goto c ψ(m's content)` at the focus gives
    `goto c ∀x:X ψ(x)`: at `c`'s fresh root `x`, the `∀` instantiated at `x` seen from the focus
    (`atm c x`), whose content is `x` (as `Subst.at_atChain`); then `η`
    (`Proof.Img.instEta_iff`). -/
def Proof.Img.all_at {N : Ctx} {H : List (Hyp σ)} {c : Pos} (ha : N.tree.Arrow N.focus c) {X : Ty}
    {hX : (N.goto c ha).toView.WfTy X} {hAX : N.toView.WfTy (.at (.free c) X)}
    {ψ : WFF σ ((N.goto c ha).bind X hX)} (hin : HypsIn H N)
    (p : Proof.Img σ N H (.all _ hAX (.goto c _ (WFF.subst (Ctx.atUp_on ha hX hAX) ψ)))) :
    Proof.Img σ N H (.goto c ha (.all X hX ψ)) := by
  refine .goto_intro (.all_intro ((Proof.Img.instEta_iff ψ H).1 ?_))
  have hNC : N.In ((N.goto c ha).addEntry X hX) :=
    ⟨(N.goto c ha).le_addEntry X hX, (Ctx.sd_addEntry (N.goto c ha) X hX).symm⟩
  have q := Proof.Img.all_wk (Ctx.inc_on hNC) hin p
  have ha' : (N.on _ hNC).tree.Arrow (N.on _ hNC).focus c := hNC.tree.sk.arrow ha
  refine Proof.Img.cast ?_ (Proof.Img.goto_elim (Proof.Img.all_elim
    (.atm c ha' (Term.freshEta (σ := σ) (N.goto c ha) X hX)) q))
  wff_eq

/-- ⭐**The converse Barcan form for necessary objects is a theorem of K**: `□∀x:A[c] φ(x)`
    gives `φ` at every necessary object's value. -/
def Proof.cbfBox (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy A.boxT)
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_boxVal hA))) :
    Proof σ Γ [] (WFF.cbfBox Γ hA φ) := by
  change Proof.Img σ Γ [] _
  have inc := Γ.inc_addEntry A.boxT hA
  refine .imp_intro (.all_intro (.nu_intro (.goto_intro ?_)))
  have h := Proof.Img.box_hyp (ψ := .all _ _ φ) List.mem_cons_self inc (HypsIn.single inc.in)
  refine Proof.Img.cast ?_ (Proof.Img.all_elimR Γ.freshBoxVal ?_ h)
  · wff_eq
  · erw [Ty.move_upd_self]
    exact Γ.ty_freshBoxVal hA

/-- ⭐**Leibniz, the body in a smaller context**: from `v ≡ x` (as η-expansions) and `φ(v)`,
    `φ(x)`, where `φ`'s binder lies in a context `Γ₀` below `Δ` (same focus and next branch). -/
def Proof.Img.leibR {Γ₀ Δ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ₀.toView.WfTy T}
    (φ : WFF σ (Γ₀.bind T hT)) (hle : Γ₀.tree.Le Δ.tree) (hf : Δ.focus = Γ₀.focus)
    (hb : Δ.bd = Γ₀.bd) {v x : Addr} (hv : Δ.toView.Ty v T) (hx : Δ.toView.Ty x T)
    (hTΔ : Δ.toView.WfTy T) (hin : HypsIn H Δ)
    (e : Proof.Img σ Δ H (WFF.eqH T (Term.eta T v hv hTΔ) (Term.eta T x hx hTΔ)))
    (p : Proof.Img σ Δ H (WFF.subst (Subst.OnC.inst hle hf hb (hf ▸ Ctx.ty_fits hv)) φ)) :
    Proof.Img σ Δ H (WFF.subst (Subst.OnC.inst hle hf hb (hf ▸ Ctx.ty_fits hx)) φ) :=
  let y : Hyp σ := ⟨Δ, WFF.eqH T (Term.eta T v hv hTΔ) (Term.eta T x hx hTΔ)⟩
  have hslot : ∀ {r : Root} {U : Ty}, (Γ₀.bind T hT).tree.entry r = some U →
      r = ⟨Γ₀.focus, .bnd Γ₀.sd⟩ → U = T := fun hr e => by
    subst e
    exact Option.some.inj (hr.symm.trans (Tree.entry_bind_self Γ₀.here Γ₀.sd T))
  have R : SubstRel [y] (Subst.inst Γ₀ (.ren v)) (Subst.inst Γ₀ (.ren x)) (Γ₀.bind T hT).tree :=
    { decl := fun r U hr =>
        if hrs : r = ⟨Γ₀.focus, .bnd Γ₀.sd⟩ then by
          obtain rfl := hslot hr hrs
          subst hrs
          unfold Subst.inst
          rw [Subst.set_self, Subst.set_self]
          exact .fact 0 Δ hf hv hx hTΔ rfl
        else by
          unfold Subst.inst
          rw [Subst.set_ne hrs, Subst.set_ne hrs]
          exact .same fun _ _ _ => rfl
      opened := fun z X ho hw => by
        have ho' : Γ₀.tree.Opened z :=
          Tree.opened_modify (f := Layer.bindF Γ₀.sd T) (fun _ => rfl) ho
        have hrs : z.rt ≠ ⟨Γ₀.focus, .bnd Γ₀.sd⟩ := fun e => by
          obtain ⟨X', hX'⟩ := Γ₀.good.wit ho'
          exact Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ₀.tree) Γ₀.focus
            (e ▸ (Γ₀.good.wit' hX').1.rt)
        unfold Subst.inst
        rw [Subst.at_set hrs, Subst.at_set hrs]
        exact .same fun _ _ _ => rfl }
  have S : Supply [y] Δ H :=
    Supply.cons (fun _ _ hi _ => False.elim (by simp at hi)) y fun _ =>
      Proof.Img.cast (WFF.wk_self _ _).symm e
  have q := (Proof.Img.leib φ _ _ Δ (Subst.OnC.inst hle hf hb (hf ▸ Ctx.ty_fits hv))
    (Subst.OnC.inst hle hf hb (hf ▸ Ctx.ty_fits hx)) [y] H (HypsIn.single (Ctx.In.refl Δ)) hin
    R S).1
  .imp_elim q p

/-- ⭐**`≡` at `@c X`, η-expanded**: `≡` of the two contents at `c`. -/
theorem WFF.eqH_at_eta {Γ : Ctx} {c : Pos} {X : Ty} {v x : Addr}
    (hv : Γ.toView.Ty v (.at (.free c) X)) (hx : Γ.toView.Ty x (.at (.free c) X))
    (hT : Γ.toView.WfTy (.at (.free c) X)) :
    WFF.eqH (σ := σ) (.at (.free c) X) (Term.eta _ v hv hT) (Term.eta _ x hx hT) =
      .goto c hT.at_inv.1 (WFF.eqH X (Term.eta X (.step v (.at c)) ⟨rfl, hv.2⟩
        hT.at_inv.2) (Term.eta X (.step x (.at c)) ⟨rfl, hx.2⟩ hT.at_inv.2)) := by
  rw [Term.eta, Term.eta, WFF.eqH]

/-- The fact naming a term gives at a fresh root `m₀`: `m₀ ≡ t`. -/
abbrev WFF.nameFact (Δ : Ctx) {T : Ty} (hT : Δ.toView.WfTy T) (t : Term σ Δ.toView T) :
    WFF σ (Δ.addEntry T hT) :=
  WFF.eqH T (Term.eta T Δ.freshAddr (Δ.ty_fresh T hT) (hT.mono (Δ.le_addEntry T hT)))
    (Term.wkTo (V := Δ.toView) (W := (Δ.addEntry T hT).toView) rfl (Δ.le_addEntry T hT) t)

/-- ⭐**Naming a term** (`∃`-elimination on `Proof.Img.name`): a fresh root `m₀` with `m₀ ≡ t`
    (`WFF.nameFact`). -/
def Proof.Img.name_elim {Δ : Ctx} {H : List (Hyp σ)} {hin : HypsIn H Δ} {T : Ty}
    (hT : Δ.toView.WfTy T)
    (t : Term σ Δ.toView T) {χ : WFF σ Δ}
    (p : let F := WFF.nameFact Δ hT t
      Proof.Img σ (Δ.addEntry T hT) (⟨_, F⟩ :: H) F →
        Proof.Img σ (Δ.addEntry T hT) (⟨_, F⟩ :: H) (χ.wk (Δ.inc_addEntry T hT))) :
    Proof.Img σ Δ H χ := by
  refine .ex_elim (Proof.Img.name hT t) ?_
  rw [WFF.instFresh, WFF.subst_eqH, Term.subst_eta_ren _ _ _ (Δ.ty_fresh T hT) _ (by at_norm; rfl),
    Term.subst_inst_wkTo]
  exact p (Proof.Img.hyp List.mem_cons_self)

/-- The fact the box onto law gives at a fresh necessary object `y₀`: `y₀.app t ≡ m`. -/
abbrev WFF.ontoFact (Δ : Ctx) {t : Pos} (ha : Δ.tree.Arrow Δ.focus t) {B : Ty}
    (hT : Δ.toView.WfTy (B.inst 0 t)) (hB : Δ.toView.WfTy (.nu B)) {m : Addr}
    (hm : Δ.toView.Ty m (B.inst 0 t)) : WFF σ (Δ.addEntry (.nu B) hB) :=
  WFF.eqH (B.inst 0 t)
    (Term.eta _ (.step Δ.freshAddr (.app t))
      ⟨rfl, B, Δ.entry_addEntry _ hB, (Δ.le_addEntry _ hB).sk.arrow ha, rfl⟩
      (hT.mono (Δ.le_addEntry _ hB)))
    (Term.eta _ m ⟨hm.1, (Δ.le_addEntry _ hB).ref hm.2⟩ (hT.mono (Δ.le_addEntry _ hB)))

/-- ⭐**The box onto law, used** (`∃`-elimination on its instance): for an address `m : B[t]` at
    the focus, a fresh necessary object `y₀ : ν.B` with `y₀.app t ≡ m` (`WFF.ontoFact`). -/
def Proof.Img.onto_elim {k : Kind} (hs : ModalSys.onto .box k = true) {Δ : Ctx} {H : List (Hyp σ)}
    {hin : HypsIn H Δ}
    {t : Pos} (ha : Δ.tree.ArrowK k Δ.focus t) {B : Ty} {hT : Δ.toView.WfTy (B.inst 0 t)}
    (hB : Δ.toView.WfTy (.nu B)) {m : Addr} (hm : Δ.toView.Ty m (B.inst 0 t)) {χ : WFF σ Δ}
    (p : let F := WFF.ontoFact Δ ha.arrow hT hB hm
      Proof.Img σ (Δ.addEntry (.nu B) hB) (⟨_, F⟩ :: H) F →
        Proof.Img σ (Δ.addEntry (.nu B) hB) (⟨_, F⟩ :: H) (χ.wk (Δ.inc_addEntry _ hB))) :
    Proof.Img σ Δ H χ := by
  refine .ex_elim
      (Proof.Img.all_elimR m hm (Proof.Img.law (LawInst.ontoBox hs ha hT hB) .top_intro)) ?_
  have := (Δ.good.ref hm.2).1.rt
  rw [WFF.instFresh, WFF.subst_subst_eqH_ren _ _ ?_ ?_]
  · exact p (Proof.Img.hyp List.mem_cons_self)
  · comp_ren
  · comp_ren

/-- ⭐**The side goals of a derivation**: formula casts (`wff_eq`, `fact_eq`), trees, foci,
    bound names, typings, hypotheses and inclusions of built contexts. -/
macro "discharge" : tactic => `(tactic| first
  | tree_le
  | ty_tac
  | hyps_in
  | ctx_inc
  | wff_eq
  | (unfold WFF.atBoxVal; wff_eq)
  | (fact_eq; done)
  | rfl
  | (ctx_simp; done))

/-- ⭐**The Barcan form for necessary objects is a theorem of K with strong surjective K for
    necessary objects** (`onto box edge`, comprehension). -/
def Proof.bfBox (hs : ModalSys.onto .box .edge = true) (Γ : Ctx) {A : Ty}
    (hA : Γ.toView.WfTy A.boxT)
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_boxVal hA))) :
    Proof σ Γ [] (WFF.bfBox Γ hA φ) := by
  change Proof.Img σ Γ [] _
  have hc := Γ.arrow_nu _ Γ.here
  have hAX : (Γ.nu _ Γ.here).toView.WfTy (.at (.free Γ.bx) (A.inst 0 Γ.bx)) :=
    .at hc (Γ.wfTy_boxVal hA)
  refine .imp_intro (.nu_intro (Proof.Img.all_at hc (HypsIn.single (Γ.inc_nu _ Γ.here).in)
    (hAX := hAX) (.all_intro ?_)))
  have hle₁ := (Γ.nu _ Γ.here).le_addEntry _ hAX
  refine Proof.Img.onto_elim (k := .edge) (B := .at (.bnd 0) A) hs (hle₁.sk.arrow hc)
    (hT := hAX.mono hle₁) (hA.mono ((Γ.inc_nu _ Γ.here).tree.trans hle₁))
    ((Γ.nu _ Γ.here).ty_fresh _ hAX) fun e₀ => ?_
  have e₁ := Proof.Img.goto_elim (Proof.Img.cast (WFF.eqH_at_eta _ _ _) e₀)
  refine Proof.Img.cast ?_ (.goto_intro (Proof.Img.leibR φ ?_ ?_ ?_ _ _ _ ?_ e₁ (Proof.Img.cast ?_
    (Proof.Img.allBox_at (hin := ?_) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      (Ctx.ty_fresh _ _ _) _ ?_))))
  all_goals discharge

/-- ⭐**The Barcan form for necessary objects in B** (`onto box conv`), as the textbook proof
    goes: `∀`-introduction at `□`'s branch `c` (a fresh `x₀`); back to the focus along B's arrow;
    there `x₀` (at `c`) named `m₀ : @c A`, and `m₀` a necessary object `y₀`'s value at `c` (the
    onto law on the arrow and its converse); the hypothesis at `y₀`, read at `c`; Leibniz twice. -/
def Proof.bfBoxB (hB : ModalSys.B = true) (hs : ModalSys.onto .box .conv = true) (Γ : Ctx)
    {A : Ty} (hA : Γ.toView.WfTy A.boxT)
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_boxVal hA))) :
    Proof σ Γ [] (WFF.bfBox Γ hA φ) := by
  change Proof.Img σ Γ [] _
  refine .imp_intro (.nu_intro (.goto_intro (.all_intro ?_)))
  have hA' := Γ.wfTy_boxVal hA
  have hle := (WFF.boxCtx Γ).le_addEntry _ hA'
  have hfc : ((WFF.boxCtx Γ).addEntry _ hA').tree.Arrow Γ.focus Γ.bx :=
    hle.sk.arrow (Γ.arrow_nu _ Γ.here)
  have hback : ((WFF.boxCtx Γ).addEntry _ hA').tree.Arrow Γ.bx Γ.focus :=
    .symm hB hfc
  have hin₀ : HypsIn [⟨Γ, WFF.all A.boxT hA (WFF.atBoxVal Γ hA φ).box⟩]
      (((WFF.boxCtx Γ).addEntry _ hA').goto Γ.focus hback) :=
    HypsIn.single ⟨by tree_le, by ctx_simp⟩
  refine Proof.Img.goto_elim (Γ := ((WFF.boxCtx Γ).addEntry _ hA').goto Γ.focus hback) (ha := hfc)
    (hin := hin₀) ?_
  have hX : (((WFF.boxCtx Γ).addEntry _ hA').goto Γ.focus hback).toView.WfTy
      (.at (.free Γ.bx) (A.inst 0 Γ.bx)) := .at hfc (hA'.mono hle)
  refine Proof.Img.name_elim hX (.atm Γ.bx hfc (Term.eta _ (WFF.boxCtx Γ).freshAddr
    ((WFF.boxCtx Γ).ty_fresh _ hA') (hA'.mono hle))) fun _ => ?_
  have hleD := (((WFF.boxCtx Γ).addEntry _ hA').goto Γ.focus hback).le_addEntry _ hX
  refine Proof.Img.onto_elim (k := .conv) (B := .at (.bnd 0) A) hs
    ⟨hB, hleD.sk.arrow hfc, hleD.sk.arrow hback⟩ (hT := hX.mono hleD) (hA.mono (by tree_le))
    (Ctx.ty_fresh _ _ hX) fun e₀ => ?_
  have e₁ := Proof.Img.goto_elim (Proof.Img.cast (WFF.eqH_at_eta _ _ _) e₀)
  refine Proof.Img.cast ?_ (.goto_intro (Proof.Img.leibR φ ?_ ?_ ?_ (x := (WFF.boxCtx Γ).freshAddr)
    ?_ ?_ ?_ ?_
    (Proof.Img.goto_elim (Proof.Img.cast ?_
      (Proof.Img.ax (List.mem_cons_of_mem _ List.mem_cons_self) (Ctx.inc_addEntry _ _ _))))
    (Proof.Img.leibR φ ?_ ?_ ?_ _ _ _ ?_ e₁ (Proof.Img.cast ?_
      (Proof.Img.allBox_at (hin := ?_)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
        (Ctx.ty_fresh _ _ _) _ ?_)))))
  all_goals discharge

end V14
