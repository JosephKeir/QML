import QML.QML_v14_Leibniz
import QML.QML_v14_SubstComp
import QML.QML_v14_MoveSubst
import QML.QML_v14_EqHLaws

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
* `WFF.bfDia`: its converse, the possibilist Barcan form (naming).

The body at the binder's slot is carried to the other side by a substitution
(`Subst.OnC.inst`): the slot goes to `y`'s value at `c`, or to `o`'s content there, opened.
-/

namespace V14

variable [ModalSys] {σ : Signature}

/-- ⭐**Every term names an object**: `∃m:T. m ≡ t`, by `∃`-introduction at `t` and the
    reflexivity of `≡`. -/
def Proof.name {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} (hT : Γ.toView.WfTy T)
    (t : Term σ Γ.toView T) :
    Proof σ Γ H (.ex T hT (WFF.eqH T (Term.eta T (.root ⟨Γ.focus, .bnd Γ.sd⟩) (Γ.ty_slot T hT)
      (hT.mono (Γ.le_bind T hT))) (Term.wkB hT t))) := by
  refine .ex_intro t (Proof.cast ?_ (Proof.thm' (Proof.eqH_refl T t)))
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
  (Tree.WfTy.at_inv (hA.nu_inv _ (Γ.toView.good.freshB (Nat.le_refl _)) false)).2

/-- A `◇A` object's content type at `□`'s branch is well formed there. -/
theorem Ctx.wfTy_diaVal (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy (.dia A)) :
    (WFF.boxCtx Γ).toView.WfTy (A.inst 0 Γ.bx) :=
  hA.dia_inv _ (Γ.toView.good.freshB (Nat.le_refl _)) false

/-! ## Derived rules -/

/-- A typed address, as a renaming entry. -/
theorem Ctx.ty_fits {Γ : Ctx} {w : Addr} {T : Ty} (hw : Γ.toView.Ty w T) :
    (SubE.ren w : SubE σ).Fits Γ.tree Γ.focus T := hw

/-- ⭐**`∀`-elimination at an address**: the body with its slot renamed to the address, by
    `∀`-elimination at the address's η-expansion and Leibniz (the two entries read as the same
    term, `SubE.toTermT_eta_ent`), as `Proof.instEta_iff`. -/
def Proof.all_elimR {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
    {φ : WFF σ (Γ.bind T hT)} (w : Addr) (hw : Γ.toView.Ty w T)
    (p : Proof σ Γ H (.all T hT φ)) : Proof σ Γ H (φ.instE (.ren w) (Ctx.ty_fits hw)) :=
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
  have S : Supply [] Γ [] := fun _ _ hi _ => False.elim (by simp at hi)
  have hx : HypsIn ([] : List (Hyp σ)) Γ := fun _ h => by cases h
  have q := Proof.leib φ _ _ Γ (Subst.OnC.inst (Tree.Le.refl _) rfl rfl hη)
    (Subst.OnC.inst (Tree.Le.refl _) rfl rfl (Ctx.ty_fits hw)) [] [] hx hx R S
  .imp_elim (Proof.addHyps q.1 fun _ h => by cases h) (.all_elim _ p)

/-- ⭐**`□`, read at its own branch**: `ν` up its own new branch, then the move there. -/
def Proof.box_up {Γ : Ctx} {H : List (Hyp σ)} {ψ : WFF σ (WFF.boxCtx Γ)} (hin : HypsIn H Γ)
    (p : Proof σ Γ H (WFF.box ψ)) : Proof σ (WFF.boxCtx Γ) H ψ :=
  .goto_elim (Proof.nu_up hin p)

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
  .step (.step Γ.slotAddr (.app (.free Γ.bx))) (.at (.free Γ.bx))

/-- `□`'s branch in the binder's body is `□`'s branch outside it. -/
theorem Ctx.bx_bind (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) : (Γ.bind T hT).bx = Γ.bx := rfl

/-- `□`'s context grows with a binder. -/
theorem Ctx.le_boxCtx_bind (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) :
    (WFF.boxCtx Γ).tree.Le (WFF.boxCtx (Γ.bind T hT)).tree :=
  Tree.Le.add (Γ.le_bind T hT) _ fun h => h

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

/-! ## Derivations -/

/-- The bound necessary object's value, at a fresh root in its place: `(y₀.app c).at c`. -/
abbrev Ctx.freshBoxVal (Γ : Ctx) : Addr :=
  .step (.step (.root ⟨Γ.focus, .free Γ.nextEntry⟩) (.app (.free Γ.bx))) (.at (.free Γ.bx))

/-- ⭐**The converse Barcan form for necessary objects is a theorem of K**: `□∀x:A[c] φ(x)`
    gives `φ` at every necessary object's value. -/
def Proof.cbfBox (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy A.boxT)
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_boxVal hA))) :
    Proof σ Γ [] (WFF.cbfBox Γ hA φ) := by
  have inc := Γ.inc_addEntry A.boxT hA
  have hin : HypsIn [⟨Γ, WFF.box (.all _ _ φ)⟩] (Γ.addEntry A.boxT hA) := fun y hy => by
    rw [List.mem_singleton.mp hy]
    exact inc.in
  have h₁ : Proof σ (Γ.addEntry A.boxT hA) [⟨Γ, WFF.box (.all _ _ φ)⟩]
      ((WFF.box (.all _ _ φ)).wk inc) := Proof.ax List.mem_cons_self inc
  have h₂ := Proof.box_up hin (Proof.cast (WFF.box_move inc.moves _) h₁)
  have hfix : ∀ q, upd (fun p => p) Γ.bx ((Γ.addEntry A.boxT hA).newAt Γ.focus) q = q := by
    intro q
    unfold upd
    split_ifs with h
    · exact h.symm
    · rfl
  have hX : (A.inst 0 Γ.bx).move (upd (fun p => p) Γ.bx ((Γ.addEntry A.boxT hA).newAt Γ.focus))
      (fun r => r.name) = A.inst 0 Γ.bx :=
    (Ty.move_congr (ρ' := fun p => p) (ν' := fun r => r.name) (fun q _ => hfix q)
      (fun r _ => ⟨hfix _, rfl⟩) ((Γ.wfTy_boxVal hA).supp (WFF.boxCtx Γ).good
        (WFF.boxCtx Γ).here)).trans (Ty.move_id _)
  have hv₀ : (WFF.boxCtx (Γ.addEntry A.boxT hA)).toView.Ty Γ.freshBoxVal (A.inst 0 Γ.bx) :=
    ⟨rfl, _, ((Γ.addEntry A.boxT hA).inc_nu _ (Γ.addEntry A.boxT hA).here).tree.ref
      (Γ.entry_addEntry A.boxT hA), (Γ.addEntry A.boxT hA).arrow_nu _
        (Γ.addEntry A.boxT hA).here, rfl⟩
  have hv : (WFF.boxCtx (Γ.addEntry A.boxT hA)).toView.Ty Γ.freshBoxVal
      ((A.inst 0 Γ.bx).move (upd (fun p => p) Γ.bx ((Γ.addEntry A.boxT hA).newAt Γ.focus))
        (fun r => r.name)) := by
    rw [hX]
    exact hv₀
  have h₃ := Proof.all_elimR _ hv h₂
  have hθ := Subst.OnC.inst (Γ := WFF.boxCtx Γ) (Δ := WFF.boxCtx (Γ.addEntry A.boxT hA))
    (T := A.inst 0 Γ.bx) (hT := Γ.wfTy_boxVal hA)
    (Tree.Le.add (Γ.le_addEntry A.boxT hA) _ fun h => h) rfl rfl (Ctx.ty_fits (σ := σ) hv₀)
  refine .imp_intro (.all_intro (.nu_intro (.goto_intro (Proof.cast ?_ h₃))))
  refine eq_of_heq (HEq.trans ?_ (WFF.subst_subst φ _ _ hθ rfl
    (L' := (WFF.boxCtx (Γ.addEntry A.boxT hA)).tree) (fun _ hr => hr) ?_ ?_).symm)
  · refine HEq.trans (WFF.move_subst hθ _ _ (Ctx.Inc.refl _).moves rfl (fun p _ => hfix p)
      ?_ φ).symm (WFF.move_fix _ rfl (fun _ _ => rfl) _)
    intro r hr
    have er : (⟨upd (fun p => p) Γ.bx ((Γ.addEntry A.boxT hA).newAt Γ.focus) r.pos, r.name⟩ :
        Root) = r := by
      rw [hfix]
    have esd : (WFF.boxCtx (Γ.addEntry A.boxT hA)).sd = (WFF.boxCtx Γ).sd :=
      (((Γ.addEntry A.boxT hA).inc_nu _ (Γ.addEntry A.boxT hA).here).sd.symm.trans
        inc.sd.symm).trans (Γ.inc_nu _ Γ.here).sd
    have eθ : Subst.inst (WFF.boxCtx (Γ.addEntry A.boxT hA)) (SubE.ren Γ.freshBoxVal) =
        Subst.inst (σ := σ) (WFF.boxCtx Γ) (SubE.ren Γ.freshBoxVal) := by
      unfold Subst.inst
      rw [esd]
      rfl
    rw [er, eθ]
    exact SubE.Moved.refl (fun _ _ => rfl) (hθ.view.ok.rootIn (View.good _) hr)
  · intro r hr
    have hne : r ≠ ⟨(WFF.boxCtx Γ).focus, .bnd (WFF.boxCtx Γ).sd⟩ →
        r ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := fun hs e => by
      rcases Ctx.hasRoot_bind hr with h | h
      · exact hs h
      · subst e
        exact Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ.tree) Γ.focus
          (Tree.hasRoot_add h)
    unfold Subst.inst
    by_cases hs : r = ⟨(WFF.boxCtx Γ).focus, .bnd (WFF.boxCtx Γ).sd⟩
    · rw [hs, Subst.set_self, Subst.set_self]
      refine .ren _ ?_
      simp only [Subst.at, Subst.set_self]
      rfl
    · rw [Subst.set_ne hs, Subst.set_ne hs]
      refine .ren _ ?_
      simp only [Subst.at, Subst.set_ne (hne hs)]
  · intro r hr
    have hκ : (Subst.inst Γ (SubE.ren (.root ⟨Γ.focus, .free Γ.nextEntry⟩)) : Subst σ).OnC
        (Γ.bind A.boxT hA) (Γ.addEntry A.boxT hA) :=
      Subst.OnC.inst (Γ.le_addEntry _ _) rfl rfl ⟨rfl, Γ.entry_addEntry _ _⟩
    exact ((hκ.nu _ (Γ.bind A.boxT hA).here (Γ.addEntry A.boxT hA).here).goto _
      ((Γ.bind A.boxT hA).arrow_nu _ _) ((Γ.addEntry A.boxT hA).arrow_nu _ _)).view.ok.rootIn
        (View.good _) hr

end V14
