import QML.QML_v14_SeqMap
import QML.QML_v14_SubstComp
import QML.QML_v14_EqHLaws

/-!
# QML v14 — tree sequents under substitution

As V13's `QML_v13_SeqSubst`, without routes.  ⭐A derivation of `C ⊢ Δ ⇒ Θ` carries along a
substitution `θ` from `C`'s tree to `C'`'s, with the same positions (`Der.Raw.subst`): each
hypothesis
goes to its substituted image (`Hyp.Subst`).  A reading on the tree goes to a reading at the same
place of the target (`Hyp.Reads.subst`).  New roots the derivation adds go to the target's new
roots (`θ` extended by `ren`), new branches to the same branches.  It is cut's `∀`/`∃` case: the
eigenvariable replaced by a term, and the tree without it.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Substitutions on the trees -/

namespace Subst

variable {θ : Subst σ}

/-- ⭐**A new entry on both sides**: the new root goes to the new root. -/
theorem Ok.addEntry {Γ Γ' : Ctx} (h : θ.Ok Γ.tree Γ'.tree) (hf : Γ'.focus = Γ.focus) (T : Ty)
    (hT : Γ.WfTy T) (hT' : Γ'.WfTy T) :
    (θ.set Γ.newRoot (.ren (.root Γ'.newRoot))).Ok (Γ.addEntry T hT).tree
      (Γ'.addEntry T hT').tree := by
  have hle' := Γ'.le_addEntry T hT'
  have hroot : ∀ r, Γ.tree.HasRoot r →
      (θ.set Γ.newRoot (.ren (.root Γ'.newRoot))).root r = θ.root r := fun r hr =>
    Subst.set_ne fun e => Γ.not_hasRoot_newRoot (e ▸ hr)
  refine ⟨(Tree.sk_modify (Layer.addE T) Γ.tree Γ.focus).2.trans
    (h.sk.trans hle'.sk), fun r U hr => ?_, fun y hy => ?_⟩
  · rcases Ctx.entry_addEntry_cases Γ T hT hr with ⟨rfl, rfl⟩ | hr'
    · rw [Subst.set_self]
      refine ⟨?_, Γ'.entry_addEntry U hT'⟩
      change Γ'.focus = Γ.focus
      rw [hf]
    · rw [hroot r ⟨U, hr'⟩]
      exact (h.decl r U hr').mono hle'
  · obtain ⟨X, hX, hfi⟩ := h.opened y (Tree.opened_modify (f := Layer.addE T) (fun _ => rfl) hy)
    refine ⟨X, (Γ.le_addEntry T hT).wit hX, ?_⟩
    rw [Subst.at_set fun e => Γ.not_hasRoot_newRoot (by rw [← e]; exact (Γ.good.wit' hX).1.rt)]
    exact hfi.mono hle'

/-- A substitution from a place of the tree to the same place of the target. -/
theorem On.place {C C' Γ : Ctx} (OC : θ.Ok C.tree C'.tree) (hbd : C'.bd = C.bd)
    (hL : Γ.tree = C.tree) (hb : Γ.bd = C.bd) (hp : C'.tree.Has Γ.focus) :
    θ.On Γ (C'.place Γ.focus hp) :=
  ⟨rfl, hbd.trans hb.symm, hL ▸ OC⟩

end Subst

/-- ⭐**A formula's substitute depends only on its roots' entries.** -/
theorem WFF.subst_congr {θ θ' : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) (h' : θ'.On Γ Δ)
    (e : ∀ r, Γ.tree.HasRoot r → θ.root r = θ'.root r) (φ : WFF σ Γ) :
    WFF.subst h φ = WFF.subst h' φ := by
  have N := (Ctx.Inc.refl Γ).moves
  have M := (Ctx.Inc.refl Δ).moves
  have k := WFF.move_subst h h' N M rfl (fun _ _ => rfl) (fun r hr => by
    rw [e r hr]
    exact SubE.Moved.refl (fun _ _ => rfl) (h'.ok.rootIn Δ.good hr)) φ
  rw [eq_of_heq (WFF.move_fix N rfl (fun _ _ => rfl) φ)] at k
  exact eq_of_heq ((WFF.move_fix M rfl (fun _ _ => rfl) _).symm.trans k)

/-- ⭐**Taking the fresh root, η-expanded, commutes with substitution**, when the new root goes
    to the new root. -/
theorem WFF.subst_instEta {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {T : Ty}
    {hT : Γ.WfTy T} {hT' : Δ.WfTy T} (φ : WFF σ (Γ.bind T hT))
    (h₁ : (θ.set Γ.newRoot (.ren (.root Δ.newRoot))).On (Γ.addEntry T hT) (Δ.addEntry T hT')) :
    WFF.subst h₁ φ.instEta = (WFF.subst (h.bind T hT hT') φ).instEta := by
  have hfr : Term.subst h₁ (Term.freshEta (σ := σ) Γ T hT) = Term.freshEta Δ T hT' := by
    unfold Term.freshEta
    rw [Term.subst_eta T h₁ _ _ _ (h₁.fits (Γ.ty_fresh T hT))
      (hT'.mono (Δ.le_addEntry T hT'))]
    exact SubE.toTermT_congr (Subst.set_self _ _ _) _ _ _ _
  have hk' : (θ.set ⟨Γ.focus, .bnd Γ.sd⟩ (Term.freshEta (σ := σ) Δ T hT').ent).On
      (Γ.bind T hT) (Δ.addEntry T hT') :=
    (h.ok.mono (Δ.le_addEntry T hT')).setSlot Γ.good Γ.here (Tree.slotsBelow_nextSlot _)
      (by rw [← h.focus]; exact (Term.freshEta Δ T hT').ent_fits (.refl _)) |> fun ok =>
      ⟨h.focus, h.bd, ok⟩
  refine (eq_of_heq (WFF.subst_subst φ _ h₁ hk' rfl (L := (Γ.addEntry T hT).tree)
    (L' := (Δ.addEntry T hT').tree) (fun _ hr => hr) (fun r hr => ?_)
    fun r hr => h₁.ok.rootIn (Ctx.good _) hr)).trans (WFF.subst_instE h _ hk' φ).symm
  unfold Subst.inst
  by_cases hs : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · rw [hs, Subst.set_self, Subst.set_self, ← hfr]
    exact .tm _ h₁ (fun _ _ => rfl) (fun r hr => ⟨hr, rfl⟩) fun _ h => h
  · rw [Subst.set_ne hs, Subst.set_ne hs]
    refine .ren _ ?_
    change θ.root r = (θ.set Γ.newRoot _).root r
    have hr' : Γ.tree.HasRoot r := (Ctx.hasRoot_bind hr).resolve_left hs
    exact (Subst.set_ne fun e => Γ.not_hasRoot_newRoot (by rw [← e]; exact hr')).symm

/-- ⭐**Taking the fresh root commutes with substitution**, when the new root goes to the new
    root (`WFF.subst_instEta`, through `WFF.instEta_eq_instFresh`). -/
theorem WFF.subst_instFresh {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {T : Ty}
    {hT : Γ.WfTy T} {hT' : Δ.WfTy T} (φ : WFF σ (Γ.bind T hT))
    (h₁ : (θ.set Γ.newRoot (.ren (.root Δ.newRoot))).On (Γ.addEntry T hT) (Δ.addEntry T hT')) :
    WFF.subst h₁ φ.instFresh = (WFF.subst (h.bind T hT hT') φ).instFresh := by
  rw [← WFF.instEta_eq_instFresh, ← WFF.instEta_eq_instFresh]
  exact WFF.subst_instEta h φ h₁

/-! ## The injectivity laws under substitution -/

/-- Substituting in an η-expansion, its typings read along the substitution. -/
theorem Term.subst_eta' {θ : Subst σ} {T : Ty} {V W : Ctx} (h : θ.On V W) (w : Addr)
    (hw : V.Ty w T) (hT : V.tree.WfTy V.focus T) :
    Term.subst h (Term.eta (σ := σ) T w hw hT) = (θ.at w).toTermT (h.fits hw) (h.wfTy hT) :=
  Term.subst_eta T h w hw hT _ _

/-- ⭐**The box onto law under a substitution**: the slots go to the target's slots. -/
theorem WFF.ontoBox_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {B : Ty} {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (B.inst 0 t))
    (hB : Γ.WfTy (.nu B)) (ha' : Δ.tree.Arrow Δ.focus t)
    (hT' : Δ.WfTy (B.inst 0 t)) (hB' : Δ.WfTy (.nu B)) :
    WFF.subst h (WFF.ontoBox (σ := σ) Γ ha hT hB) = WFF.ontoBox Δ ha' hT' hB' := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (B.inst 0 t) hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  unfold WFF.ontoBox
  simp only [WFF.subst, WFF.subst_eqH]
  refine WFF.all_ex_eqH_congr rfl rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · refine (Term.subst_eta' _ _ _ _).trans
      (SubE.toTermT_congr (e' := .ren ((Δ.slotO hT').step (.app t))) ?_ _ _ _ _)
    refine (congrArg (fun e => SubE.proj e (.app t)) (Subst.set_self _ _ _)).trans ?_
    change SubE.ren (.step (.root ⟨Γ.focus, .bnd (Δ.bind (B.inst 0 t) _).sd⟩)
      (.app t)) = _
    rw [ef]
  · refine (Term.subst_eta' _ _ _ _).trans
      (SubE.toTermT_congr (e' := .ren Δ.slotN) ?_ _ _ _ _)
    refine (Subst.set_ne hne).trans ((Subst.set_self _ _ _).trans ?_)
    show SubE.ren (.root ⟨Γ.focus, .bnd Δ.sd⟩) = _
    rw [ef]

/-- ⭐**The box injectivity law under a substitution**: the slots go to the target's slots. -/
theorem WFF.injBox_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {B : Ty} {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (B.inst 0 t))
    (hB : Γ.WfTy (.nu B)) (ha' : Δ.tree.Arrow Δ.focus t)
    (hT' : Δ.WfTy (B.inst 0 t)) (hB' : Δ.WfTy (.nu B)) :
    WFF.subst h (WFF.injBox (σ := σ) Γ ha hT hB) = WFF.injBox Δ ha' hT' hB' := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (.nu B) hB).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  unfold WFF.injBox
  simp only [WFF.subst, WFF.subst_eqH]
  refine WFF.all_all_imp_eqH_congr rfl (heq_of_eq ?_) (heq_of_eq ?_) ?_ ?_
  · refine (Term.subst_eta' _ _ _ _).trans
      (SubE.toTermT_congr (e' := .ren ((Δ.slotO hB').step (.app t))) ?_ _ _ _ _)
    refine (congrArg (fun e => SubE.proj e (.app t)) (Subst.set_self _ _ _)).trans ?_
    change SubE.ren (.step (.root ⟨Γ.focus, .bnd (Δ.bind (.nu B) _).sd⟩)
      (.app t)) = _
    rw [ef]
  · refine (Term.subst_eta' _ _ _ _).trans
      (SubE.toTermT_congr (e' := .ren (Δ.slotN.step (.app t))) ?_ _ _ _ _)
    refine (congrArg (fun e => SubE.proj e (.app t))
      ((Subst.set_ne hne).trans (Subst.set_self _ _ _))).trans ?_
    change SubE.ren (.step (.root ⟨Γ.focus, .bnd Δ.sd⟩) (.app t)) = _
    rw [ef]
  · refine (Term.subst_eta' _ _ _ _).trans
      (SubE.toTermT_congr (e' := .ren (Δ.slotO hB')) ?_ _ _ _ _)
    refine (Subst.set_self _ _ _).trans ?_
    change SubE.ren (.root ⟨Γ.focus, .bnd (Δ.bind (.nu B) _).sd⟩) = _
    rw [ef]
  · refine (Term.subst_eta' _ _ _ _).trans
      (SubE.toTermT_congr (e' := .ren Δ.slotN) ?_ _ _ _ _)
    refine (Subst.set_ne hne).trans ((Subst.set_self _ _ _).trans ?_)
    show SubE.ren (.root ⟨Γ.focus, .bnd Δ.sd⟩) = _
    rw [ef]

/-- An entry renaming to an address, as a term in the dia onto law's body, is the address's
    η-expansion there, the opened content moved along. -/
theorem SubE.toTermT_dshape_heq {Γ : Ctx} {T U X : Ty} {t : Pos} {y y' w' : Addr} (ey : y = y')
    {e : SubE σ} (he : e = .ren w') {hT : Γ.WfTy T} {hU : (Γ.bind T hT).WfTy U}
    {ha : ((Γ.bind T hT).bind U hU).tree.Arrow ((Γ.bind T hT).bind U hU).focus t}
    {hy : ∃ Y, (((Γ.bind T hT).bind U hU).goto t ha).tree.Wit y Y}
    {hy' : ∃ Y, (((Γ.bind T hT).bind U hU).goto t ha).tree.Wit y' Y}
    {h : e.Fits (Γ.dshape hT hU ha hy).tree (Γ.dshape hT hU ha hy).focus X}
    {hX : (Γ.dshape hT hU ha hy).tree.WfTy (Γ.dshape hT hU ha hy).focus X}
    {hw' : (Γ.dshape hT hU ha hy').Ty w' X}
    {hX' : (Γ.dshape hT hU ha hy').tree.WfTy (Γ.dshape hT hU ha hy').focus X} :
    HEq (e.toTermT (W := (Γ.dshape hT hU ha hy)) h hX)
      (Term.eta (σ := σ) X w' hw' hX') := by
  subst ey he
  rfl

/-- ⭐**The dia onto law under a substitution**: the slots go to the target's slots. -/
theorem WFF.ontoDia_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A : Ty} {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (.at (.free t) (A.inst 0 t)))
    (hA : Γ.WfTy (.dia A)) (ha' : Δ.tree.Arrow Δ.focus t)
    (hT' : Δ.WfTy (.at (.free t) (A.inst 0 t))) (hA' : Δ.WfTy (.dia A)) :
    WFF.subst h (WFF.ontoDia (σ := σ) Γ ha hT hA) = WFF.ontoDia Δ ha' hT' hA' := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠
      ⟨Γ.focus, .bnd (Γ.bind (.at (.free t) (A.inst 0 t)) hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  unfold WFF.ontoDia
  simp only [WFF.subst, WFF.subst_eqH]
  have eO : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ =
      .ren (.root ⟨Δ.focus, .bnd (Δ.bind _ hT').sd⟩) →
      θ'.at (Γ.contO hT t) = .ren (Δ.contO hT' t) := fun θ' e => by
    change (θ'.root _).proj _ = _
    rw [e]
    rfl
  have hO : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ =
      .ren (.root ⟨Δ.focus, .bnd (Δ.bind _ hT').sd⟩) →
      θ'.wit (Γ.contO hT t) = Δ.contO hT' t := fun θ' e => by
    unfold Subst.wit
    rw [eO θ' e]
    rfl
  have hr : ∀ θ' : Subst σ, θ' = (θ.under Γ.focus Γ.sd Δ.sd).under
      (Γ.bind _ hT).focus (Γ.bind _ hT).sd (Δ.bind _ hT').sd →
      θ'.root ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ =
        .ren (.root ⟨Δ.focus, .bnd (Δ.bind _ hT').sd⟩) := fun θ' e => by
    subst e
    exact (Subst.set_self _ _ _).trans (by change SubE.ren (.root ⟨Γ.focus, _⟩) = _; rw [ef])
  refine WFF.dshape_congr rfl rfl rfl (hO _ (hr _ rfl)) rfl ?_ ?_
  · exact (heq_of_eq (Term.subst_eta' _ _ _ _)).trans
      (SubE.toTermT_dshape_heq (hO _ (hr _ rfl)) (eO _ (hr _ rfl)))
  · refine (heq_of_eq (Term.subst_eta' _ _ _ _)).trans
      (SubE.toTermT_dshape_heq (hO _ (hr _ rfl)) ?_)
    refine (congrArg (fun e => SubE.proj e (.at t))
      ((Subst.set_ne hne).trans (Subst.set_self _ _ _))).trans ?_
    change SubE.ren (.step (.root ⟨Γ.focus, .bnd Δ.sd⟩) (.at t)) = _
    rw [ef]

/-- An entry renaming to an address, as a term in the dia injectivity law's premise, is the
    address's η-expansion there, the opened contents moved along. -/
theorem SubE.toTermT_ishape_heq {Γ : Ctx} {T X : Ty} {t : Pos} {y y' z z' w' : Addr}
    (ey : y = y') (ez : z = z') {e : SubE σ} (he : e = .ren w')
    {hT : Γ.WfTy T} {hU : (Γ.bind T hT).WfTy T}
    {ha : ((Γ.bind T hT).bind T hU).tree.Arrow ((Γ.bind T hT).bind T hU).focus t}
    {hy : ∃ Y, (((Γ.bind T hT).bind T hU).goto t ha).tree.Wit y Y}
    {hy' : ∃ Y, (((Γ.bind T hT).bind T hU).goto t ha).tree.Wit y' Y}
    {hz : ∃ Z, ((((Γ.bind T hT).bind T hU).goto t ha).openW y hy).tree.Wit z Z}
    {hz' : ∃ Z, ((((Γ.bind T hT).bind T hU).goto t ha).openW y' hy').tree.Wit z' Z}
    {h : e.Fits (Γ.ishape hT hU ha hy hz).tree (Γ.ishape hT hU ha hy hz).focus X}
    {hX : (Γ.ishape hT hU ha hy hz).tree.WfTy (Γ.ishape hT hU ha hy hz).focus X}
    {hw' : (Γ.ishape hT hU ha hy' hz').Ty w' X}
    {hX' : (Γ.ishape hT hU ha hy' hz').tree.WfTy (Γ.ishape hT hU ha hy' hz').focus X} :
    HEq (e.toTermT (W := (Γ.ishape hT hU ha hy hz)) h hX)
      (Term.eta (σ := σ) X w' hw' hX') := by
  subst ey ez he
  rfl

/-- ⭐**The dia injectivity law under a substitution**: the slots go to the target's slots. -/
theorem WFF.injDia_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A : Ty} {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (.at (.free t) (A.inst 0 t)))
    (hA : Γ.WfTy (.dia A)) (ha' : Δ.tree.Arrow Δ.focus t)
    (hT' : Δ.WfTy (.at (.free t) (A.inst 0 t))) (hA' : Δ.WfTy (.dia A)) :
    WFF.subst h (WFF.injDia (σ := σ) Γ ha hT hA) = WFF.injDia Δ ha' hT' hA' := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  unfold WFF.injDia
  simp only [WFF.subst, WFF.subst_eqH]
  have eO : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd (Γ.bind _ hA).sd⟩ =
      .ren (.root ⟨Δ.focus, .bnd (Δ.bind _ hA').sd⟩) →
      θ'.at (Γ.contO hA t) = .ren (Δ.contO hA' t) := fun θ' e => by
    change (θ'.root _).proj _ = _
    rw [e]
    rfl
  have hO : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd (Γ.bind _ hA).sd⟩ =
      .ren (.root ⟨Δ.focus, .bnd (Δ.bind _ hA').sd⟩) →
      θ'.wit (Γ.contO hA t) = Δ.contO hA' t := fun θ' e => by
    unfold Subst.wit
    rw [eO θ' e]
    rfl
  have eN : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd Γ.sd⟩ = .ren (.root ⟨Δ.focus, .bnd Δ.sd⟩) →
      θ'.at (.step Γ.slotN (.dia t)) = .ren (.step Δ.slotN (.dia t)) :=
    fun θ' e => by
      change (θ'.root _).proj _ = _
      rw [e]
      rfl
  have hN : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd Γ.sd⟩ = .ren (.root ⟨Δ.focus, .bnd Δ.sd⟩) →
      θ'.wit (.step Γ.slotN (.dia t)) = .step Δ.slotN (.dia t) := fun θ' e => by
    unfold Subst.wit
    rw [eN θ' e]
    rfl
  have hr : ∀ θ' : Subst σ, θ' = (θ.under Γ.focus Γ.sd Δ.sd).under
      (Γ.bind _ hA).focus (Γ.bind _ hA).sd (Δ.bind _ hA').sd →
      θ'.root ⟨Γ.focus, .bnd (Γ.bind _ hA).sd⟩ =
        .ren (.root ⟨Δ.focus, .bnd (Δ.bind _ hA').sd⟩) := fun θ' e => by
    subst e
    exact (Subst.set_self _ _ _).trans (by change SubE.ren (.root ⟨Γ.focus, _⟩) = _; rw [ef])
  have hrN : ∀ θ' : Subst σ, θ' = (θ.under Γ.focus Γ.sd Δ.sd).under
      (Γ.bind _ hA).focus (Γ.bind _ hA).sd (Δ.bind _ hA').sd →
      θ'.root ⟨Γ.focus, .bnd Γ.sd⟩ = .ren (.root ⟨Δ.focus, .bnd Δ.sd⟩) := fun θ' e => by
    subst e
    exact (Subst.set_ne hne).trans ((Subst.set_self _ _ _).trans (by rw [ef]))
  refine WFF.ishape_congr rfl rfl (hO _ (hr _ rfl)) (hN _ (hrN _ rfl)) ?_ ?_ ?_ ?_
  · exact (heq_of_eq (Term.subst_eta' _ _ _ _)).trans
      (SubE.toTermT_ishape_heq (hO _ (hr _ rfl)) (hN _ (hrN _ rfl)) (eO _ (hr _ rfl)))
  · exact (heq_of_eq (Term.subst_eta' _ _ _ _)).trans
      (SubE.toTermT_ishape_heq (hO _ (hr _ rfl)) (hN _ (hrN _ rfl)) (eN _ (hrN _ rfl)))
  · refine (Term.subst_eta' _ _ _ _).trans
      (SubE.toTermT_congr (e' := .ren (Δ.slotO hA')) ?_ _ _ _ _)
    exact hr _ rfl
  · refine (Term.subst_eta' _ _ _ _).trans
      (SubE.toTermT_congr (e' := .ren Δ.slotN) ?_ _ _ _ _)
    exact hrN _ rfl

/-- ⭐**`⊑` under a substitution.** -/
theorem WFF.leDia_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A : Ty}
    (t s : Term σ Γ (.dia A)) :
    WFF.subst h (WFF.leDia t s) = WFF.leDia (Term.subst h t) (Term.subst h s) := by
  have e := WFF.subst_eqH (.dia A) h t s
  rw [WFF.eqH_dia_both, WFF.eqH_dia_both] at e
  simp only [WFF.box, WFF.subst] at e
  unfold WFF.leDia
  simp only [WFF.box, WFF.subst]
  exact WFF.nu_goto_imp_or_left e

/-- ⭐**The dia gluing law under a substitution**: the slots go to the target's slots. -/
theorem WFF.glueDia_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A : Ty} {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (.at (.free t) (A.inst 0 t)))
    (hA : Γ.WfTy (.dia A)) (ha' : Δ.tree.Arrow Δ.focus t)
    (hT' : Δ.WfTy (.at (.free t) (A.inst 0 t))) (hA' : Δ.WfTy (.dia A)) :
    WFF.subst h (WFF.glueDia (σ := σ) Γ ha hT hA) = WFF.glueDia Δ ha' hT' hA' := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hneO : (⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ : Root) ≠
      ⟨Γ.focus, .bnd (Γ.bind₂ hA hA).sd⟩ := by
    simp only [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hneN : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind₂ hA hA).sd⟩ := by
    simp only [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  unfold WFF.glueDia
  simp only [WFF.subst, WFF.subst_eqH, WFF.leDia_subst]
  have eO : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd (Γ.bind _ hA).sd⟩ =
      .ren (.root ⟨Δ.focus, .bnd (Δ.bind _ hA').sd⟩) →
      θ'.at (Γ.contO hA t) = .ren (Δ.contO hA' t) := fun θ' e => by
    change (θ'.root _).proj _ = _
    rw [e]
    rfl
  have hO : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd (Γ.bind _ hA).sd⟩ =
      .ren (.root ⟨Δ.focus, .bnd (Δ.bind _ hA').sd⟩) →
      θ'.wit (Γ.contO hA t) = Δ.contO hA' t := fun θ' e => by
    unfold Subst.wit
    rw [eO θ' e]
    rfl
  have eN : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd Γ.sd⟩ = .ren (.root ⟨Δ.focus, .bnd Δ.sd⟩) →
      θ'.at (.step Γ.slotN (.dia t)) = .ren (.step Δ.slotN (.dia t)) :=
    fun θ' e => by
      change (θ'.root _).proj _ = _
      rw [e]
      rfl
  have hN : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd Γ.sd⟩ = .ren (.root ⟨Δ.focus, .bnd Δ.sd⟩) →
      θ'.wit (.step Γ.slotN (.dia t)) = .step Δ.slotN (.dia t) := fun θ' e => by
    unfold Subst.wit
    rw [eN θ' e]
    rfl
  have hr : ∀ θ' : Subst σ, θ' = (θ.under Γ.focus Γ.sd Δ.sd).under
      (Γ.bind _ hA).focus (Γ.bind _ hA).sd (Δ.bind _ hA').sd →
      θ'.root ⟨Γ.focus, .bnd (Γ.bind _ hA).sd⟩ =
        .ren (.root ⟨Δ.focus, .bnd (Δ.bind _ hA').sd⟩) := fun θ' e => by
    subst e
    exact (Subst.set_self _ _ _).trans (by change SubE.ren (.root ⟨Γ.focus, _⟩) = _; rw [ef])
  have hrN : ∀ θ' : Subst σ, θ' = (θ.under Γ.focus Γ.sd Δ.sd).under
      (Γ.bind _ hA).focus (Γ.bind _ hA).sd (Δ.bind _ hA').sd →
      θ'.root ⟨Γ.focus, .bnd Γ.sd⟩ = .ren (.root ⟨Δ.focus, .bnd Δ.sd⟩) := fun θ' e => by
    subst e
    exact (Subst.set_ne hne).trans ((Subst.set_self _ _ _).trans (by rw [ef]))
  refine WFF.ishape_congr' rfl rfl (hO _ (hr _ rfl)) (hN _ (hrN _ rfl)) ?_ ?_ ?_
  · exact (heq_of_eq (Term.subst_eta' _ _ _ _)).trans
      (SubE.toTermT_ishape_heq (hO _ (hr _ rfl)) (hN _ (hrN _ rfl)) (eO _ (hr _ rfl)))
  · exact (heq_of_eq (Term.subst_eta' _ _ _ _)).trans
      (SubE.toTermT_ishape_heq (hO _ (hr _ rfl)) (hN _ (hrN _ rfl)) (eN _ (hrN _ rfl)))
  · congr 1
    congr 1 <;> congr 1
    all_goals refine (Term.subst_eta' _ _ _ _).trans (SubE.toTermT_congr (e' := .ren _) ?_ _ _ _ _)
    · exact (Subst.set_ne hneO).trans (hr _ rfl)
    · exact (Subst.set_self _ _ _).trans (congrArg (fun p => SubE.ren (.root ⟨p, _⟩)) ef)
    · exact (Subst.set_ne hneN).trans (hrN _ rfl)
    · exact (Subst.set_self _ _ _).trans (congrArg (fun p => SubE.ren (.root ⟨p, _⟩)) ef)

theorem Term.subst_fst {θ : Subst σ} {V W : Ctx} (h : θ.On V W) {A B : Ty}
    (p : Term σ V (.prod A B)) : Term.subst h (Term.fst p) = Term.fst (Term.subst h p) := by
  cases p
  rfl

/-- ⭐**A possible pair's projection substituted** is the substituted pair's. -/
theorem Term.diaFst_subst {θ : Subst σ} {V W : Ctx} (h : θ.On V W) {A B : Ty}
    (t : Term σ V (.dia (.prod A B))) :
    Term.subst h (Term.diaFst t) = Term.diaFst (Term.subst h t) := by
  have eW : (Term.subst h (Term.diaFst t)).diaHeld = (Term.subst h t).diaHeld := by
    rw [Term.diaHeld_subst, Term.diaHeld_subst, Term.diaFst_held]
  have hd₁ : θ.On (V.diaBody (Term.diaFst t).diaHeld (Term.diaHeld_ty _))
      (W.diaBody (Term.subst h (Term.diaFst t)).diaHeld (Term.diaHeld_ty _)) := by
    rw [Ctx.diaBody_congr (Term.diaHeld_subst h _) _ (h.held (Term.diaHeld_ty _))]
    exact h.diaBody _ _
  have hd₂ : θ.On (V.diaBody t.diaHeld t.diaHeld_ty)
      (W.diaBody (Term.subst h t).diaHeld (Term.diaHeld_ty _)) := by
    rw [Ctx.diaBody_congr (Term.diaHeld_subst h _) _ (h.held t.diaHeld_ty)]
    exact h.diaBody _ _
  refine Term.dia_ext (eW.trans (Term.diaFst_held _).symm) ?_
  refine (Term.diaBodyTm_subst h _ hd₁).trans ?_
  refine (Term.subst_src_heq (Ctx.diaBody_congr (Term.diaFst_held t) _ _)
    (Ctx.diaBody_congr eW _ _) hd₁ hd₂ rfl (Term.diaFst_body t)).trans ?_
  rw [Term.subst_fst]
  refine HEq.trans ?_ (Term.diaFst_body (Term.subst h t)).symm
  exact Term.fst_heq rfl (by rw [h.c]) (by rw [h.c]) (Term.diaBodyTm_subst h t hd₂).symm

theorem Term.subst_snd {θ : Subst σ} {V W : Ctx} (h : θ.On V W) {A B : Ty}
    (p : Term σ V (.prod A B)) : Term.subst h (Term.snd p) = Term.snd (Term.subst h p) := by
  cases p
  rfl

/-- ⭐**A possible pair's projection substituted** is the substituted pair's. -/
theorem Term.diaSnd_subst {θ : Subst σ} {V W : Ctx} (h : θ.On V W) {A B : Ty}
    (t : Term σ V (.dia (.prod A B))) :
    Term.subst h (Term.diaSnd t) = Term.diaSnd (Term.subst h t) := by
  have eW : (Term.subst h (Term.diaSnd t)).diaHeld = (Term.subst h t).diaHeld := by
    rw [Term.diaHeld_subst, Term.diaHeld_subst, Term.diaSnd_held]
  have hd₁ : θ.On (V.diaBody (Term.diaSnd t).diaHeld (Term.diaHeld_ty _))
      (W.diaBody (Term.subst h (Term.diaSnd t)).diaHeld (Term.diaHeld_ty _)) := by
    rw [Ctx.diaBody_congr (Term.diaHeld_subst h _) _ (h.held (Term.diaHeld_ty _))]
    exact h.diaBody _ _
  have hd₂ : θ.On (V.diaBody t.diaHeld t.diaHeld_ty)
      (W.diaBody (Term.subst h t).diaHeld (Term.diaHeld_ty _)) := by
    rw [Ctx.diaBody_congr (Term.diaHeld_subst h _) _ (h.held t.diaHeld_ty)]
    exact h.diaBody _ _
  refine Term.dia_ext (eW.trans (Term.diaSnd_held _).symm) ?_
  refine (Term.diaBodyTm_subst h _ hd₁).trans ?_
  refine (Term.subst_src_heq (Ctx.diaBody_congr (Term.diaSnd_held t) _ _)
    (Ctx.diaBody_congr eW _ _) hd₁ hd₂ rfl (Term.diaSnd_body t)).trans ?_
  rw [Term.subst_snd]
  refine HEq.trans ?_ (Term.diaSnd_body (Term.subst h t)).symm
  exact Term.snd_heq rfl (by rw [h.c]) (by rw [h.c]) (Term.diaBodyTm_subst h t hd₂).symm

/-- A possible object's presence at every successor, under a substitution. -/
theorem WFF.presDia_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A : Ty}
    (t : Term σ Γ (.dia A)) :
    WFF.subst h (WFF.box (WFF.presDia t)) = WFF.box (WFF.presDia (Term.subst h t)) := by
  have e := WFF.subst_eqH (.dia A) h t t
  rw [WFF.eqH_dia_both, WFF.eqH_dia_both] at e
  simp only [WFF.box, WFF.subst] at e
  simp only [WFF.box, WFF.subst]
  exact WFF.nu_goto_imp_or_left_left e

theorem WFF.boxPres_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A : Ty}
    (t : Term σ Γ (.dia A)) :
    WFF.subst h (WFF.boxPres t) = WFF.boxPres (Term.subst h t) :=
  WFF.presDia_subst h t

/-- ⭐**Presence in a meet, under a substitution.** -/
theorem WFF.meetDia_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A B C : Ty}
    (t : Term σ Γ (.dia A)) (s : Term σ Γ (.dia B)) (c : Term σ Γ (.dia C)) :
    WFF.subst h (WFF.meetDia t s c) =
      WFF.meetDia (Term.subst h t) (Term.subst h s) (Term.subst h c) := by
  have e₁ := WFF.presDia_subst h t
  have e₂ := WFF.presDia_subst h s
  have e₃ := WFF.presDia_subst h c
  simp only [WFF.box, WFF.subst] at e₁ e₂ e₃
  unfold WFF.meetDia
  simp only [WFF.box, WFF.subst]
  exact WFF.nu_goto_imp_and e₁ e₂ e₃

/-- ⭐**Binary pairing under a substitution**: the slots go to the target's slots. -/
theorem WFF.pairBin_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A B : Ty} {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) (hA : Γ.WfTy (.dia A)) (hB : Γ.WfTy (.dia B))
    (ha' : Δ.tree.Arrow Δ.focus t) (hA' : Δ.WfTy (.dia A)) (hB' : Δ.WfTy (.dia B)) :
    WFF.subst h (WFF.pairBin (σ := σ) Γ ha hA hB) = WFF.pairBin Δ ha' hA' hB' := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hneO : (⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ : Root) ≠
      ⟨Γ.focus, .bnd (Γ.bind₂ hA hB).sd⟩ := by
    simp only [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hneN : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind₂ hA hB).sd⟩ := by
    simp only [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  unfold WFF.pairBin
  simp only [WFF.subst, WFF.leDia_subst, WFF.meetDia_subst, Term.diaFst_subst,
    Term.diaSnd_subst]
  have eO : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd (Γ.bind _ hA).sd⟩ =
      .ren (.root ⟨Δ.focus, .bnd (Δ.bind _ hA').sd⟩) →
      θ'.at (Γ.contO hA t) = .ren (Δ.contO hA' t) := fun θ' e => by
    change (θ'.root _).proj _ = _
    rw [e]
    rfl
  have hO : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd (Γ.bind _ hA).sd⟩ =
      .ren (.root ⟨Δ.focus, .bnd (Δ.bind _ hA').sd⟩) →
      θ'.wit (Γ.contO hA t) = Δ.contO hA' t := fun θ' e => by
    unfold Subst.wit
    rw [eO θ' e]
    rfl
  have eN : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd Γ.sd⟩ = .ren (.root ⟨Δ.focus, .bnd Δ.sd⟩) →
      θ'.at (.step Γ.slotN (.dia t)) = .ren (.step Δ.slotN (.dia t)) :=
    fun θ' e => by
      change (θ'.root _).proj _ = _
      rw [e]
      rfl
  have hN : ∀ θ' : Subst σ, θ'.root ⟨Γ.focus, .bnd Γ.sd⟩ = .ren (.root ⟨Δ.focus, .bnd Δ.sd⟩) →
      θ'.wit (.step Γ.slotN (.dia t)) = .step Δ.slotN (.dia t) := fun θ' e => by
    unfold Subst.wit
    rw [eN θ' e]
    rfl
  have hr : ∀ θ' : Subst σ, θ' = (θ.under Γ.focus Γ.sd Δ.sd).under
      (Γ.bind _ hA).focus (Γ.bind _ hA).sd (Δ.bind _ hA').sd →
      θ'.root ⟨Γ.focus, .bnd (Γ.bind _ hA).sd⟩ =
        .ren (.root ⟨Δ.focus, .bnd (Δ.bind _ hA').sd⟩) := fun θ' e => by
    subst e
    exact (Subst.set_self _ _ _).trans (by change SubE.ren (.root ⟨Γ.focus, _⟩) = _; rw [ef])
  have hrN : ∀ θ' : Subst σ, θ' = (θ.under Γ.focus Γ.sd Δ.sd).under
      (Γ.bind _ hA).focus (Γ.bind _ hA).sd (Δ.bind _ hA').sd →
      θ'.root ⟨Γ.focus, .bnd Γ.sd⟩ = .ren (.root ⟨Δ.focus, .bnd Δ.sd⟩) := fun θ' e => by
    subst e
    exact (Subst.set_ne hne).trans ((Subst.set_self _ _ _).trans (by rw [ef]))
  refine WFF.pshape_congr rfl (hO _ (hr _ rfl)) (hN _ (hrN _ rfl)) ?_
  congr 1
  congr 1 <;> congr 1
  all_goals try refine congrArg₂ WFF.leDia ?_ ?_
  all_goals first
    | refine congrArg Term.diaFst ((Term.subst_eta' _ _ _ _).trans
        (SubE.toTermT_congr (e' := .ren _) ?_ _ _ _ _))
    | refine congrArg Term.diaSnd ((Term.subst_eta' _ _ _ _).trans
        (SubE.toTermT_congr (e' := .ren _) ?_ _ _ _ _))
    | refine (Term.subst_eta' _ _ _ _).trans (SubE.toTermT_congr (e' := .ren _) ?_ _ _ _ _)
  all_goals first
    | exact (Subst.set_ne hneN).trans (hrN _ rfl)
    | exact (Subst.set_ne hneO).trans (hr _ rfl)
    | exact (Subst.set_self _ _ _).trans (congrArg (fun p => SubE.ren (.root ⟨p, _⟩)) ef)

/-- ⭐**Nullary pairing under a substitution.** -/
theorem WFF.pairNull_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) :
    WFF.subst h (WFF.pairNull (σ := σ) Γ) = WFF.pairNull Δ := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  unfold WFF.pairNull
  simp only [WFF.subst, WFF.boxPres_subst]
  congr 1
  congr 1
  refine (Term.subst_eta' _ _ _ _).trans (SubE.toTermT_congr (e' := .ren _) ?_ _ _ _ _)
  exact (Subst.set_self _ _ _).trans (congrArg (fun p => SubE.ren (.root ⟨p, _⟩)) ef)

/-- ⭐**The pairing law under a substitution.** -/
theorem WFF.pairDia_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A B : Ty} {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) (hA : Γ.WfTy (.dia A)) (hB : Γ.WfTy (.dia B))
    (ha' : Δ.tree.Arrow Δ.focus t) (hA' : Δ.WfTy (.dia A)) (hB' : Δ.WfTy (.dia B)) :
    WFF.subst h (WFF.pairDia (σ := σ) Γ ha hA hB) = WFF.pairDia Δ ha' hA' hB' := by
  unfold WFF.pairDia
  simp only [WFF.subst]
  rw [WFF.pairBin_subst h ha hA hB ha' hA' hB', WFF.pairNull_subst]

/-- An entry renaming to an address, as a term in extension's body, is the address's
    η-expansion there. -/
theorem SubE.toTermT_eshape_heq {Δ : Ctx} {m m' c c' : Pos} {y y' w' : Addr} {X X' : Ty}
    (em : m = m') (ec : c = c') (ey : y = y') (eX : X = X') {e : SubE σ} (he : e = .ren w')
    {hm : Δ.tree.Has m} {hm' : Δ.tree.Has m'}
    {hc : (Δ.nu m hm).tree.Arrow (Δ.nu m hm).focus c}
    {hc' : (Δ.nu m' hm').tree.Arrow (Δ.nu m' hm').focus c'}
    {hy : ∃ Y, ((Δ.nu m hm).goto c hc).tree.Wit y Y}
    {hy' : ∃ Y, ((Δ.nu m' hm').goto c' hc').tree.Wit y' Y}
    {h : e.Fits (Δ.eshape hm hc hy).tree (Δ.eshape hm hc hy).focus X}
    {hX : (Δ.eshape hm hc hy).tree.WfTy (Δ.eshape hm hc hy).focus X}
    {hw' : (Δ.eshape hm' hc' hy').Ty w' X'}
    {hX' : (Δ.eshape hm' hc' hy').tree.WfTy (Δ.eshape hm' hc' hy').focus X'} :
    HEq (e.toTermT (W := Δ.eshape hm hc hy) h hX) (Term.eta (σ := σ) X' w' hw' hX') := by
  subst em ec ey eX he
  rfl

/-- ⭐**`n` extends `p`, under a substitution** sending the two slots to the target's. -/
theorem WFF.extLe_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A : Ty}
    (hA : Γ.WfTy (.dia A)) (hA' : Δ.WfTy (.dia A)) {θ' : Subst σ}
    (h₂ : θ'.On (Γ.extCtx hA) (Δ.extCtx hA'))
    (hN : θ'.root ⟨Γ.focus, .bnd Γ.sd⟩ = .ren (.root ⟨Δ.focus, .bnd Δ.sd⟩))
    (hO : θ'.root ⟨Γ.focus, .bnd (Γ.bind _ hA).sd⟩ =
      .ren (.root ⟨Δ.focus, .bnd (Δ.bind _ hA').sd⟩)) :
    WFF.subst h₂ (WFF.extLe (σ := σ) Γ hA) = WFF.extLe Δ hA' := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have hc : (Γ.extCtx hA).newAt Γ.focus = (Δ.extCtx hA').newAt Δ.focus := h.c.symm
  have eY : θ'.at ((Γ.extCtx hA).cont Γ.slotN) = .ren ((Δ.extCtx hA').cont Δ.slotN) := by
    change (θ'.root _).proj _ = _
    rw [hN]
    change SubE.ren (.step (.root ⟨Δ.focus, .bnd Δ.sd⟩) (.dia ((Γ.extCtx hA).newAt Γ.focus))) = _
    rw [hc]
    rfl
  have eYw : θ'.wit ((Γ.extCtx hA).cont Γ.slotN) = (Δ.extCtx hA').cont Δ.slotN := by
    unfold Subst.wit
    rw [eY]
    rfl
  have eV : θ'.at (Γ.extVal hA) = .ren (Δ.extVal hA') := by
    change ((θ'.root _).proj _).proj _ = _
    rw [hO]
    change SubE.ren (.step (.step (.root ⟨Δ.focus, .bnd (Δ.bind _ hA').sd⟩)
      (.app ((Γ.extCtx hA).newAt Γ.focus))) (.at ((Γ.extCtx hA).newAt Γ.focus))) = _
    rw [hc]
  have eX : A.inst 0 ((Γ.extCtx hA).newAt Γ.focus) = A.inst 0 ((Δ.extCtx hA').newAt Δ.focus) := by
    rw [hc]
  unfold WFF.extLe
  simp only [WFF.subst, WFF.subst_eqH]
  refine WFF.eshape_congr ef hc eYw eX ?_ ?_
  · exact (heq_of_eq (Term.subst_eta' _ _ _ _)).trans (SubE.toTermT_eshape_heq ef hc eYw eX eY)
  · exact (heq_of_eq (Term.subst_eta' _ _ _ _)).trans (SubE.toTermT_eshape_heq ef hc eYw eX eV)

/-- ⭐**The extension law under a substitution**: the slots go to the target's slots. -/
theorem WFF.extDia_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A : Ty} {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) (hA : Γ.WfTy (.dia A)) (ha' : Δ.tree.Arrow Δ.focus t)
    (hA' : Δ.WfTy (.dia A)) :
    WFF.subst h (WFF.extDia (σ := σ) Γ ha hA) = WFF.extDia Δ ha' hA' := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  unfold WFF.extDia
  simp only [WFF.subst]
  have hN₁ : (θ.under Γ.focus Γ.sd Δ.sd).root ⟨Γ.focus, .bnd Γ.sd⟩ =
      .ren (.root ⟨Δ.focus, .bnd Δ.sd⟩) :=
    (Subst.set_self _ _ _).trans (by rw [ef])
  have eN : (θ.under Γ.focus Γ.sd Δ.sd).at (.step Γ.slotN (.dia t)) =
      .ren (.step Δ.slotN (.dia t)) := by
    change ((θ.under Γ.focus Γ.sd Δ.sd).root _).proj _ = _
    rw [hN₁]
    rfl
  have ez : (θ.under Γ.focus Γ.sd Δ.sd).wit (.step Γ.slotN (.dia t)) = .step Δ.slotN (.dia t) := by
    unfold Subst.wit
    rw [eN]
    rfl
  refine WFF.xshape_congr ez (WFF.extLe_subst h hA hA' _ ?_ ?_)
  · exact (Subst.set_ne hne).trans ((Subst.set_self _ _ _).trans (by rw [ef]))
  · exact (Subst.set_self _ _ _).trans (by change SubE.ren (.root ⟨Γ.focus, _⟩) = _; rw [ef])

/-- An entry renaming to an address, as a term in the forward lift law's body, is the address's
    η-expansion there, the new branch's name read along. -/
theorem SubE.toTermT_lshape_heq {Γ : Ctx} {T U X X' : Ty} {m m' u u' : Pos} {w' : Addr}
    (em : m = m') (eu : u = u') (eX : X = X') {e : SubE σ} (he : e = .ren w')
    {hT : Γ.WfTy T} {hU : (Γ.bind T hT).WfTy U}
    {hm : ((Γ.bind T hT).bind U hU).tree.Has m} {hm' : ((Γ.bind T hT).bind U hU).tree.Has m'}
    {ha : (((Γ.bind T hT).bind U hU).nu m hm).tree.Arrow
      (((Γ.bind T hT).bind U hU).nu m hm).focus u}
    {ha' : (((Γ.bind T hT).bind U hU).nu m' hm').tree.Arrow
      (((Γ.bind T hT).bind U hU).nu m' hm').focus u'}
    {h : e.Fits (Γ.lshape hT hU hm ha).tree (Γ.lshape hT hU hm ha).focus X}
    {hX : (Γ.lshape hT hU hm ha).tree.WfTy (Γ.lshape hT hU hm ha).focus X}
    {hw' : (Γ.lshape hT hU hm' ha').Ty w' X'}
    {hX' : (Γ.lshape hT hU hm' ha').tree.WfTy (Γ.lshape hT hU hm' ha').focus X'} :
    HEq (e.toTermT (W := (Γ.lshape hT hU hm ha)) h hX)
      (Term.eta (σ := σ) X' w' hw' hX') := by
  subst em eu eX he
  rfl

/-- ⭐**The forward `□A` lift law under a substitution**: the slots go to the target's slots. -/
theorem WFF.ontoLiftB_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {k : Kind} {A : Ty}
    {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t) (hT : Γ.WfTy (.at (.free t) A.boxT))
    (hB : Γ.WfTy A.boxT) (hl' : Δ.tree.LiftK k Δ.focus t)
    (hT' : Δ.WfTy (.at (.free t) A.boxT)) (hB' : Δ.WfTy A.boxT) :
    WFF.subst h (WFF.ontoLiftB (σ := σ) Γ hl hT hB) = WFF.ontoLiftB Δ hl' hT' hB' := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have eb : Γ.bd = Δ.bd := h.bd.symm
  have eu : (Γ.bind₂ hT hB).newAt t = (Δ.bind₂ hT' hB').newAt t := by
    change Γ.bd :: t = Δ.bd :: t
    rw [eb]
  have eX : A.inst 0 ((Γ.bind₂ hT hB).newAt t) = A.inst 0 ((Δ.bind₂ hT' hB').newAt t) := by
    rw [eu]
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  unfold WFF.ontoLiftB
  simp only [WFF.subst, WFF.subst_eqH]
  refine WFF.lshape_congr rfl rfl rfl eu eX ?_ ?_
  · refine (heq_of_eq (Term.subst_eta' _ _ _ _)).trans (SubE.toTermT_lshape_heq rfl eu eX ?_)
    refine (congrArg (fun e => (SubE.proj e (.app ((Γ.bind₂ hT hB).newAt t))).proj
      (.at ((Γ.bind₂ hT hB).newAt t))) (Subst.set_self _ _ _)).trans ?_
    change SubE.ren (.step (.step (.root ⟨Γ.focus, .bnd (Δ.bind _ hT').sd⟩)
      (.app ((Γ.bind₂ hT hB).newAt t))) (.at ((Γ.bind₂ hT hB).newAt t))) = _
    rw [ef, eu]
  · refine (heq_of_eq (Term.subst_eta' _ _ _ _)).trans (SubE.toTermT_lshape_heq rfl eu eX ?_)
    refine (congrArg (fun e => ((SubE.proj e (.at t)).proj
      (.app ((Γ.bind₂ hT hB).newAt t))).proj (.at ((Γ.bind₂ hT hB).newAt t)))
      ((Subst.set_ne hne).trans (Subst.set_self _ _ _))).trans ?_
    change SubE.ren (.step (.step (.step (.root ⟨Γ.focus, .bnd Δ.sd⟩) (.at t))
      (.app ((Γ.bind₂ hT hB).newAt t))) (.at ((Γ.bind₂ hT hB).newAt t))) = _
    rw [ef, eu]

/-- An entry renaming to an address, as a term in the forward `◇A` lift law's body, is the
    address's η-expansion there. -/
theorem SubE.toTermT_ldshape_heq {Γ : Ctx} {T U X X' : Ty} {m m' u u' : Pos}
    {y₁ y₁' y₂ y₂' w' : Addr} (em : m = m') (eu : u = u') (e₁ : y₁ = y₁') (e₂ : y₂ = y₂')
    (eX : X = X') {e : SubE σ} (he : e = .ren w') {hT : Γ.WfTy T}
    {hU : (Γ.bind T hT).WfTy U} {hm : ((Γ.bind T hT).bind U hU).tree.Has m}
    {hm' : ((Γ.bind T hT).bind U hU).tree.Has m'}
    {ha : (((Γ.bind T hT).bind U hU).nu m hm).tree.Arrow
      (((Γ.bind T hT).bind U hU).nu m hm).focus u}
    {ha' : (((Γ.bind T hT).bind U hU).nu m' hm').tree.Arrow
      (((Γ.bind T hT).bind U hU).nu m' hm').focus u'}
    {h₁ : ∃ X, (Γ.lshape hT hU hm ha).tree.Wit y₁ X}
    {h₁' : ∃ X, (Γ.lshape hT hU hm' ha').tree.Wit y₁' X}
    {h₃ : ∃ X, ((Γ.lshape hT hU hm ha).openW y₁ h₁).tree.Wit y₂ X}
    {h₃' : ∃ X, ((Γ.lshape hT hU hm' ha').openW y₁' h₁').tree.Wit y₂' X}
    {h : e.Fits (Γ.ldshape hT hU hm ha h₁ h₃).tree (Γ.ldshape hT hU hm ha h₁ h₃).focus X}
    {hX : (Γ.ldshape hT hU hm ha h₁ h₃).tree.WfTy (Γ.ldshape hT hU hm ha h₁ h₃).focus X}
    {hw' : (Γ.ldshape hT hU hm' ha' h₁' h₃').Ty w' X'}
    {hX' : (Γ.ldshape hT hU hm' ha' h₁' h₃').tree.WfTy
      (Γ.ldshape hT hU hm' ha' h₁' h₃').focus X'} :
    HEq (e.toTermT (W := (Γ.ldshape hT hU hm ha h₁ h₃)) h hX)
      (Term.eta (σ := σ) X' w' hw' hX') := by
  subst em eu e₁ e₂ eX he
  rfl

/-- ⭐**The forward `◇A` lift law under a substitution**: the slots go to the target's. -/
theorem WFF.ontoLiftD_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {k : Kind} {A : Ty}
    {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t) (hT : Γ.WfTy (.at (.free t) (.dia A)))
    (hA : Γ.WfTy (.dia A)) (hl' : Δ.tree.LiftK k Δ.focus t)
    (hT' : Δ.WfTy (.at (.free t) (.dia A))) (hA' : Δ.WfTy (.dia A)) :
    WFF.subst h (WFF.ontoLiftD (σ := σ) Γ hl hT hA) = WFF.ontoLiftD Δ hl' hT' hA' := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have eb : Γ.bd = Δ.bd := h.bd.symm
  have eu : (Γ.bind₂ hT hA).newAt t = (Δ.bind₂ hT' hA').newAt t := by
    change Γ.bd :: t = Δ.bd :: t
    rw [eb]
  have eX : A.inst 0 ((Γ.bind₂ hT hA).newAt t) = A.inst 0 ((Δ.bind₂ hT' hA').newAt t) := by
    rw [eu]
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have eO : ((θ.under Γ.focus Γ.sd Δ.sd).under (Γ.bind _ hT).focus (Γ.bind _ hT).sd
      (Δ.bind _ hT').sd).at (Γ.liftDO hT ((Γ.bind₂ hT hA).newAt t)) =
      .ren (Δ.liftDO hT' ((Δ.bind₂ hT' hA').newAt t)) := by
    refine (congrArg (fun e => SubE.proj e (.dia ((Γ.bind₂ hT hA).newAt t)))
      (Subst.set_self _ _ _)).trans ?_
    change SubE.ren (.step (.root ⟨Γ.focus, .bnd (Δ.bind _ hT').sd⟩)
      (.dia ((Γ.bind₂ hT hA).newAt t))) = _
    rw [ef, eu]
  have eN : ((θ.under Γ.focus Γ.sd Δ.sd).under (Γ.bind _ hT).focus (Γ.bind _ hT).sd
      (Δ.bind _ hT').sd).at (Γ.liftDN t ((Γ.bind₂ hT hA).newAt t)) =
      .ren (Δ.liftDN t ((Δ.bind₂ hT' hA').newAt t)) := by
    refine (congrArg (fun e => (SubE.proj e (.at t)).proj
      (.dia ((Γ.bind₂ hT hA).newAt t)))
      ((Subst.set_ne hne).trans (Subst.set_self _ _ _))).trans ?_
    change SubE.ren (.step (.step (.root ⟨Γ.focus, .bnd Δ.sd⟩) (.at t))
      (.dia ((Γ.bind₂ hT hA).newAt t))) = _
    rw [ef, eu]
  have wO : ((θ.under Γ.focus Γ.sd Δ.sd).under (Γ.bind _ hT).focus (Γ.bind _ hT).sd
      (Δ.bind _ hT').sd).wit (Γ.liftDO hT ((Γ.bind₂ hT hA).newAt t)) =
      Δ.liftDO hT' ((Δ.bind₂ hT' hA').newAt t) := by
    unfold Subst.wit
    rw [eO]
    rfl
  have wN : ((θ.under Γ.focus Γ.sd Δ.sd).under (Γ.bind _ hT).focus (Γ.bind _ hT).sd
      (Δ.bind _ hT').sd).wit (Γ.liftDN t ((Γ.bind₂ hT hA).newAt t)) =
      Δ.liftDN t ((Δ.bind₂ hT' hA').newAt t) := by
    unfold Subst.wit
    rw [eN]
    rfl
  unfold WFF.ontoLiftD
  simp only [WFF.subst, WFF.subst_eqH]
  refine WFF.ldshape_congr rfl rfl rfl eu wO wN eX ?_ ?_
  · exact (heq_of_eq (Term.subst_eta' _ _ _ _)).trans (SubE.toTermT_ldshape_heq rfl eu wO wN eX eO)
  · exact (heq_of_eq (Term.subst_eta' _ _ _ _)).trans (SubE.toTermT_ldshape_heq rfl eu wO wN eX eN)

/-- ⭐**The backward `□A` lift law under a substitution**: the slots go to the target's. -/
theorem WFF.ontoLiftBE_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {k : Kind} {A : Ty}
    {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus) (hT : Γ.WfTy A.boxT)
    (hU : Γ.WfTy (.at (.free s) A.boxT)) (hl' : Δ.tree.LiftK k s Δ.focus)
    (hT' : Δ.WfTy A.boxT) (hU' : Δ.WfTy (.at (.free s) A.boxT)) :
    WFF.subst h (WFF.ontoLiftBE (σ := σ) Γ hl hT hU) = WFF.ontoLiftBE Δ hl' hT' hU' := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have eb : Γ.bd = Δ.bd := h.bd.symm
  have eu : (Γ.bind₂ hT hU).newAt Γ.focus = (Δ.bind₂ hT' hU').newAt Δ.focus := by
    change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
    rw [eb, ef]
  have eX : A.inst 0 ((Γ.bind₂ hT hU).newAt Γ.focus) =
      A.inst 0 ((Δ.bind₂ hT' hU').newAt Δ.focus) := by
    rw [eu]
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  unfold WFF.ontoLiftBE
  simp only [WFF.subst, WFF.subst_eqH]
  refine WFF.lshape_congr rfl rfl ef eu eX ?_ ?_
  · refine (heq_of_eq (Term.subst_eta' _ _ _ _)).trans (SubE.toTermT_lshape_heq ef eu eX ?_)
    refine (congrArg (fun e => ((SubE.proj e (.at s)).proj
      (.app ((Γ.bind₂ hT hU).newAt Γ.focus))).proj
        (.at ((Γ.bind₂ hT hU).newAt Γ.focus))) (Subst.set_self _ _ _)).trans ?_
    change SubE.ren (.step (.step (.step (.root ⟨Γ.focus, .bnd (Δ.bind _ hT').sd⟩)
      (.at s)) (.app ((Γ.bind₂ hT hU).newAt Γ.focus)))
        (.at ((Γ.bind₂ hT hU).newAt Γ.focus))) = _
    rw [eu, ef]
  · refine (heq_of_eq (Term.subst_eta' _ _ _ _)).trans (SubE.toTermT_lshape_heq ef eu eX ?_)
    refine (congrArg (fun e => (SubE.proj e (.app ((Γ.bind₂ hT hU).newAt Γ.focus))).proj
      (.at ((Γ.bind₂ hT hU).newAt Γ.focus)))
      ((Subst.set_ne hne).trans (Subst.set_self _ _ _))).trans ?_
    change SubE.ren (.step (.step (.root ⟨Γ.focus, .bnd Δ.sd⟩)
      (.app ((Γ.bind₂ hT hU).newAt Γ.focus))) (.at ((Γ.bind₂ hT hU).newAt Γ.focus)))
      = _
    rw [eu, ef]

/-- ⭐**The backward `◇A` lift law under a substitution**: the slots go to the target's. -/
theorem WFF.ontoLiftDE_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {k : Kind} {A : Ty}
    {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus) (hT : Γ.WfTy (.dia A))
    (hU : Γ.WfTy (.at (.free s) (.dia A))) (hl' : Δ.tree.LiftK k s Δ.focus)
    (hT' : Δ.WfTy (.dia A)) (hU' : Δ.WfTy (.at (.free s) (.dia A))) :
    WFF.subst h (WFF.ontoLiftDE (σ := σ) Γ hl hT hU) = WFF.ontoLiftDE Δ hl' hT' hU' := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have eb : Γ.bd = Δ.bd := h.bd.symm
  have eu : (Γ.bind₂ hT hU).newAt Γ.focus = (Δ.bind₂ hT' hU').newAt Δ.focus := by
    change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
    rw [eb, ef]
  have eX : A.inst 0 ((Γ.bind₂ hT hU).newAt Γ.focus) =
      A.inst 0 ((Δ.bind₂ hT' hU').newAt Δ.focus) := by
    rw [eu]
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have eO : ((θ.under Γ.focus Γ.sd Δ.sd).under (Γ.bind _ hT).focus (Γ.bind _ hT).sd
      (Δ.bind _ hT').sd).at (Γ.liftDOE hT s ((Γ.bind₂ hT hU).newAt Γ.focus)) =
      .ren (Δ.liftDOE hT' s ((Δ.bind₂ hT' hU').newAt Δ.focus)) := by
    refine (congrArg (fun e => (SubE.proj e (.at s)).proj
      (.dia ((Γ.bind₂ hT hU).newAt Γ.focus))) (Subst.set_self _ _ _)).trans ?_
    change SubE.ren (.step (.step (.root ⟨Γ.focus, .bnd (Δ.bind _ hT').sd⟩) (.at s))
      (.dia ((Γ.bind₂ hT hU).newAt Γ.focus))) = _
    rw [eu, ef]
  have eN : ((θ.under Γ.focus Γ.sd Δ.sd).under (Γ.bind _ hT).focus (Γ.bind _ hT).sd
      (Δ.bind _ hT').sd).at (Γ.liftDNE ((Γ.bind₂ hT hU).newAt Γ.focus)) =
      .ren (Δ.liftDNE ((Δ.bind₂ hT' hU').newAt Δ.focus)) := by
    refine (congrArg (fun e => SubE.proj e (.dia ((Γ.bind₂ hT hU).newAt Γ.focus)))
      ((Subst.set_ne hne).trans (Subst.set_self _ _ _))).trans ?_
    change SubE.ren (.step (.root ⟨Γ.focus, .bnd Δ.sd⟩)
      (.dia ((Γ.bind₂ hT hU).newAt Γ.focus))) = _
    rw [eu, ef]
  have wO : ((θ.under Γ.focus Γ.sd Δ.sd).under (Γ.bind _ hT).focus (Γ.bind _ hT).sd
      (Δ.bind _ hT').sd).wit (Γ.liftDOE hT s ((Γ.bind₂ hT hU).newAt Γ.focus)) =
      Δ.liftDOE hT' s ((Δ.bind₂ hT' hU').newAt Δ.focus) := by
    unfold Subst.wit
    rw [eO]
    rfl
  have wN : ((θ.under Γ.focus Γ.sd Δ.sd).under (Γ.bind _ hT).focus (Γ.bind _ hT).sd
      (Δ.bind _ hT').sd).wit (Γ.liftDNE ((Γ.bind₂ hT hU).newAt Γ.focus)) =
      Δ.liftDNE ((Δ.bind₂ hT' hU').newAt Δ.focus) := by
    unfold Subst.wit
    rw [eN]
    rfl
  unfold WFF.ontoLiftDE
  simp only [WFF.subst, WFF.subst_eqH]
  refine WFF.ldshape_congr rfl rfl ef eu wO wN eX ?_ ?_
  · exact (heq_of_eq (Term.subst_eta' _ _ _ _)).trans
      (SubE.toTermT_ldshape_heq ef eu wO wN eX eO)
  · exact (heq_of_eq (Term.subst_eta' _ _ _ _)).trans
      (SubE.toTermT_ldshape_heq ef eu wO wN eX eN)

/-- ⭐**D's box row under a substitution**: K's, under `ν`. -/
theorem WFF.ontoBoxD_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {B : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).WfTy (B.inst 0 (Γ.newAt Γ.focus)))
    (hB : (Γ.nu Γ.focus Γ.here).WfTy (.nu B))
    (hT' : (Δ.nu Δ.focus Δ.here).WfTy (B.inst 0 (Δ.newAt Δ.focus)))
    (hB' : (Δ.nu Δ.focus Δ.here).WfTy (.nu B)) :
    WFF.subst h (WFF.serD Γ (WFF.ontoBox (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hB)) =
      WFF.serD Δ (WFF.ontoBox _ (Δ.arrow_nu Δ.focus Δ.here) hT' hB') := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have et : Γ.newAt Γ.focus = Δ.newAt Δ.focus := by
    change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
    rw [h.bd, ef]
  have hm := h.ok.sk.has Γ.focus Γ.here
  have h' := h.nu Γ.focus Γ.here hm
  have ha'' : (Δ.nu Γ.focus hm).tree.Arrow (Δ.nu Γ.focus hm).focus (Γ.newAt Γ.focus) := by
    exact h'.arrow (Γ.arrow_nu Γ.focus Γ.here)
  simp only [WFF.serD, WFF.neg, WFF.subst]
  rw [WFF.ontoBox_subst h' _ hT hB ha'' (h'.wfTy hT) (h'.wfTy hB)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_ontoBox_congr ef et)

/-- ⭐**D's box injectivity row under a substitution**: K's, under `ν`. -/
theorem WFF.injBoxD_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {B : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).WfTy (B.inst 0 (Γ.newAt Γ.focus)))
    (hB : (Γ.nu Γ.focus Γ.here).WfTy (.nu B))
    (hT' : (Δ.nu Δ.focus Δ.here).WfTy (B.inst 0 (Δ.newAt Δ.focus)))
    (hB' : (Δ.nu Δ.focus Δ.here).WfTy (.nu B)) :
    WFF.subst h (WFF.serD Γ (WFF.injBox (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hB)) =
      WFF.serD Δ (WFF.injBox _ (Δ.arrow_nu Δ.focus Δ.here) hT' hB') := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have et : Γ.newAt Γ.focus = Δ.newAt Δ.focus := by
    change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
    rw [h.bd, ef]
  have hm := h.ok.sk.has Γ.focus Γ.here
  have h' := h.nu Γ.focus Γ.here hm
  have ha'' : (Δ.nu Γ.focus hm).tree.Arrow (Δ.nu Γ.focus hm).focus (Γ.newAt Γ.focus) := by
    exact h'.arrow (Γ.arrow_nu Γ.focus Γ.here)
  simp only [WFF.serD, WFF.neg, WFF.subst]
  rw [WFF.injBox_subst h' _ hT hB ha'' (h'.wfTy hT) (h'.wfTy hB)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_injBox_congr ef et)

/-- ⭐**D's dia row under a substitution**: K's, under `ν`. -/
theorem WFF.ontoDiaD_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).WfTy
      (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
    (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A))
    (hT' : (Δ.nu Δ.focus Δ.here).WfTy
      (.at (.free (Δ.newAt Δ.focus)) (A.inst 0 (Δ.newAt Δ.focus))))
    (hA' : (Δ.nu Δ.focus Δ.here).WfTy (.dia A)) :
    WFF.subst h (WFF.serD Γ (WFF.ontoDia (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hA)) =
      WFF.serD Δ (WFF.ontoDia _ (Δ.arrow_nu Δ.focus Δ.here) hT' hA') := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have et : Γ.newAt Γ.focus = Δ.newAt Δ.focus := by
    change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
    rw [h.bd, ef]
  have hm := h.ok.sk.has Γ.focus Γ.here
  have h' := h.nu Γ.focus Γ.here hm
  have ha'' : (Δ.nu Γ.focus hm).tree.Arrow (Δ.nu Γ.focus hm).focus (Γ.newAt Γ.focus) := by
    exact h'.arrow (Γ.arrow_nu Γ.focus Γ.here)
  simp only [WFF.serD, WFF.neg, WFF.subst]
  rw [WFF.ontoDia_subst h' _ hT hA ha'' (h'.wfTy hT) (h'.wfTy hA)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_ontoDia_congr ef et)

/-- ⭐**D's dia injectivity row under a substitution**: K's, under `ν`. -/
theorem WFF.injDiaD_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).WfTy
      (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
    (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A))
    (hT' : (Δ.nu Δ.focus Δ.here).WfTy
      (.at (.free (Δ.newAt Δ.focus)) (A.inst 0 (Δ.newAt Δ.focus))))
    (hA' : (Δ.nu Δ.focus Δ.here).WfTy (.dia A)) :
    WFF.subst h (WFF.serD Γ (WFF.injDia (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hA)) =
      WFF.serD Δ (WFF.injDia _ (Δ.arrow_nu Δ.focus Δ.here) hT' hA') := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have et : Γ.newAt Γ.focus = Δ.newAt Δ.focus := by
    change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
    rw [h.bd, ef]
  have hm := h.ok.sk.has Γ.focus Γ.here
  have h' := h.nu Γ.focus Γ.here hm
  have ha'' : (Δ.nu Γ.focus hm).tree.Arrow (Δ.nu Γ.focus hm).focus (Γ.newAt Γ.focus) := by
    exact h'.arrow (Γ.arrow_nu Γ.focus Γ.here)
  simp only [WFF.serD, WFF.neg, WFF.subst]
  rw [WFF.injDia_subst h' _ hT hA ha'' (h'.wfTy hT) (h'.wfTy hA)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_injDia_congr ef et)

/-- ⭐**D's gluing row under a substitution**: K's, under `ν`. -/
theorem WFF.glueDiaD_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).WfTy
      (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
    (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A))
    (hT' : (Δ.nu Δ.focus Δ.here).WfTy
      (.at (.free (Δ.newAt Δ.focus)) (A.inst 0 (Δ.newAt Δ.focus))))
    (hA' : (Δ.nu Δ.focus Δ.here).WfTy (.dia A)) :
    WFF.subst h (WFF.serD Γ (WFF.glueDia (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hA)) =
      WFF.serD Δ (WFF.glueDia _ (Δ.arrow_nu Δ.focus Δ.here) hT' hA') := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have et : Γ.newAt Γ.focus = Δ.newAt Δ.focus := by
    change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
    rw [h.bd, ef]
  have hm := h.ok.sk.has Γ.focus Γ.here
  have h' := h.nu Γ.focus Γ.here hm
  have ha'' : (Δ.nu Γ.focus hm).tree.Arrow (Δ.nu Γ.focus hm).focus (Γ.newAt Γ.focus) := by
    exact h'.arrow (Γ.arrow_nu Γ.focus Γ.here)
  simp only [WFF.serD, WFF.neg, WFF.subst]
  rw [WFF.glueDia_subst h' _ hT hA ha'' (h'.wfTy hT) (h'.wfTy hA)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_glueDia_congr ef et)

/-- ⭐**A lift gluing row under a substitution**: K's, under `ν_q`. -/
theorem WFF.glueDiaL_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {k : Kind} {q : Pos}
    (hl : Γ.tree.LiftK k Γ.focus q) (hl' : Δ.tree.LiftK k Δ.focus q) {A : Ty}
    (hT : (Γ.nu q hl.has).WfTy (.at (.free (Γ.newAt q)) (A.inst 0 (Γ.newAt q))))
    (hA : (Γ.nu q hl.has).WfTy (.dia A))
    (hT' : (Δ.nu q hl'.has).WfTy (.at (.free (Δ.newAt q)) (A.inst 0 (Δ.newAt q))))
    (hA' : (Δ.nu q hl'.has).WfTy (.dia A)) :
    WFF.subst h (WFF.nu q hl.has (WFF.glueDia (σ := σ) _ (Γ.liftArrow hl) hT hA)) =
      WFF.nu q hl'.has (WFF.glueDia _ (Δ.liftArrow hl') hT' hA') := by
  have et : Γ.newAt q = Δ.newAt q := by
    change Γ.bd :: q = Δ.bd :: q
    rw [h.bd]
  have h' := h.nu q hl.has hl'.has
  have ha'' : (Δ.nu q hl'.has).tree.Arrow (Δ.nu q hl'.has).focus (Γ.newAt q) :=
    h'.arrow (Γ.liftArrow hl)
  simp only [WFF.subst]
  rw [WFF.glueDia_subst h' _ hT hA ha'' (h'.wfTy hT) (h'.wfTy hA)]
  exact congrArg (WFF.nu _ _) (WFF.glueDia_congr et)

/-- ⭐**D's pairing row under a substitution**: K's at the new branch, under `¬ν¬`. -/
theorem WFF.pairDiaD_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A B : Ty}
    (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A)) (hB : (Γ.nu Γ.focus Γ.here).WfTy (.dia B))
    (hA' : (Δ.nu Δ.focus Δ.here).WfTy (.dia A)) (hB' : (Δ.nu Δ.focus Δ.here).WfTy (.dia B)) :
    WFF.subst h (WFF.serD Γ (WFF.pairDia (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hA hB)) =
      WFF.serD Δ (WFF.pairDia _ (Δ.arrow_nu Δ.focus Δ.here) hA' hB') := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have et : Γ.newAt Γ.focus = Δ.newAt Δ.focus := by
    change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
    rw [h.bd, ef]
  have hm := h.ok.sk.has Γ.focus Γ.here
  have h' := h.nu Γ.focus Γ.here hm
  have ha'' : (Δ.nu Γ.focus hm).tree.Arrow (Δ.nu Γ.focus hm).focus (Γ.newAt Γ.focus) := by
    exact h'.arrow (Γ.arrow_nu Γ.focus Γ.here)
  simp only [WFF.serD, WFF.neg, WFF.subst]
  rw [WFF.pairDia_subst h' _ hA hB ha'' (h'.wfTy hA) (h'.wfTy hB)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_pairDia_congr ef et)

/-- ⭐**A lift pairing row under a substitution**: K's, under `ν_q`. -/
theorem WFF.pairDiaL_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {k : Kind} {q : Pos}
    (hl : Γ.tree.LiftK k Γ.focus q) (hl' : Δ.tree.LiftK k Δ.focus q) {A B : Ty}
    (hA : (Γ.nu q hl.has).WfTy (.dia A)) (hB : (Γ.nu q hl.has).WfTy (.dia B))
    (hA' : (Δ.nu q hl'.has).WfTy (.dia A)) (hB' : (Δ.nu q hl'.has).WfTy (.dia B)) :
    WFF.subst h (WFF.nu q hl.has (WFF.pairDia (σ := σ) _ (Γ.liftArrow hl) hA hB)) =
      WFF.nu q hl'.has (WFF.pairDia _ (Δ.liftArrow hl') hA' hB') := by
  have et : Γ.newAt q = Δ.newAt q := by
    change Γ.bd :: q = Δ.bd :: q
    rw [h.bd]
  have h' := h.nu q hl.has hl'.has
  have ha'' : (Δ.nu q hl'.has).tree.Arrow (Δ.nu q hl'.has).focus (Γ.newAt q) :=
    h'.arrow (Γ.liftArrow hl)
  simp only [WFF.subst]
  rw [WFF.pairDia_subst h' _ hA hB ha'' (h'.wfTy hA) (h'.wfTy hB)]
  exact congrArg (WFF.nu _ _) (WFF.pairDia_congr et)

/-- ⭐**D's extension row under a substitution**: K's at the new branch, under `¬ν¬`. -/
theorem WFF.extDiaD_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {A : Ty}
    (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A)) (hA' : (Δ.nu Δ.focus Δ.here).WfTy (.dia A)) :
    WFF.subst h (WFF.serD Γ (WFF.extDia (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hA)) =
      WFF.serD Δ (WFF.extDia _ (Δ.arrow_nu Δ.focus Δ.here) hA') := by
  have ef : Γ.focus = Δ.focus := h.focus.symm
  have et : Γ.newAt Γ.focus = Δ.newAt Δ.focus := by
    change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
    rw [h.bd, ef]
  have hm := h.ok.sk.has Γ.focus Γ.here
  have h' := h.nu Γ.focus Γ.here hm
  have ha'' : (Δ.nu Γ.focus hm).tree.Arrow (Δ.nu Γ.focus hm).focus (Γ.newAt Γ.focus) := by
    exact h'.arrow (Γ.arrow_nu Γ.focus Γ.here)
  simp only [WFF.serD, WFF.neg, WFF.subst]
  rw [WFF.extDia_subst h' _ hA ha'' (h'.wfTy hA)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_extDia_congr ef et)

/-- ⭐**A lift extension row under a substitution**: K's, under `ν_q`. -/
theorem WFF.extDiaL_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {k : Kind} {q : Pos}
    (hl : Γ.tree.LiftK k Γ.focus q) (hl' : Δ.tree.LiftK k Δ.focus q) {A : Ty}
    (hA : (Γ.nu q hl.has).WfTy (.dia A)) (hA' : (Δ.nu q hl'.has).WfTy (.dia A)) :
    WFF.subst h (WFF.nu q hl.has (WFF.extDia (σ := σ) _ (Γ.liftArrow hl) hA)) =
      WFF.nu q hl'.has (WFF.extDia _ (Δ.liftArrow hl') hA') := by
  have et : Γ.newAt q = Δ.newAt q := by
    change Γ.bd :: q = Δ.bd :: q
    rw [h.bd]
  have h' := h.nu q hl.has hl'.has
  have ha'' : (Δ.nu q hl'.has).tree.Arrow (Δ.nu q hl'.has).focus (Γ.newAt q) :=
    h'.arrow (Γ.liftArrow hl)
  simp only [WFF.subst]
  rw [WFF.extDia_subst h' _ hA ha'' (h'.wfTy hA)]
  exact congrArg (WFF.nu _ _) (WFF.extDia_congr et)

/-- ⭐**A lift law's premise under a substitution**: the body substituted, taken at `t`. -/
theorem WFF.liftPre_subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {k : Kind} {t : Pos}
    (hl : Γ.tree.LiftK k Γ.focus t) (hl' : Δ.tree.LiftK k Δ.focus t)
    {ψ : WFF σ (Γ.nu Γ.focus Γ.here)} {ψ' : WFF σ (Δ.nu Δ.focus Δ.here)}
    (hm' : Δ.tree.Has Γ.focus)
    (hb : HEq (WFF.subst (h.nu Γ.focus Γ.here hm') ψ) ψ') :
    WFF.subst h (WFF.nu t hl.has (ψ.move (Γ.liftE Γ.focus Γ.here hl.has (Γ.liftArrow hl)))) =
      WFF.nu t hl'.has (ψ'.move (Δ.liftE Δ.focus Δ.here hl'.has (Δ.liftArrow hl'))) := by
  have em : Γ.focus = Δ.focus := h.focus.symm
  have ha'' : (Δ.nu t hl'.has).tree.Arrow Γ.focus (Δ.newAt t) := by
    rw [em]; exact Δ.liftArrow hl'
  have enf : Δ.newAt Γ.focus = Γ.newAt Γ.focus := by
    change Δ.bd :: Γ.focus = Γ.bd :: Γ.focus
    rw [h.bd]
  have ent : Δ.newAt t = Γ.newAt t := by
    change Δ.bd :: t = Γ.bd :: t
    rw [h.bd]
  have ex : WFF.move (Δ.liftE Γ.focus hm' hl'.has ha'') (WFF.subst (h.nu Γ.focus Γ.here hm') ψ) =
      WFF.subst (h.nu t hl.has hl'.has) (ψ.move (Γ.liftE Γ.focus Γ.here hl.has (Γ.liftArrow hl))) :=
    eq_of_heq (WFF.move_subst (h.nu Γ.focus Γ.here hm') (h.nu t hl.has hl'.has)
      (Γ.liftE Γ.focus Γ.here hl.has (Γ.liftArrow hl)) (Δ.liftE Γ.focus hm' hl'.has ha'') rfl
      (fun p _ => by rw [enf, ent]) (fun r hr => by
        have hr' := Tree.hasRoot_add hr
        change SubE.Moved _ _ (θ.root r)
          (θ.root ⟨upd (fun p => p) (Γ.newAt Γ.focus) (Γ.newAt t) r.pos, r.name⟩)
        rw [upd_ne (Γ.ne_newAt hr'.has Γ.focus)]
        exact SubE.Moved.refl (L := Δ.tree)
          (fun q hq => upd_ne (Δ.ne_newAt hq Γ.focus))
          (h.ok.rootIn (Ctx.good _) hr')) _)
  change WFF.nu t _ (WFF.subst (h.nu t hl.has _) _) = _
  rw [← ex, WFF.move_liftE_heq em ha'' (Δ.liftArrow hl') hb]

/-- ⭐**The injectivity laws carry along substitutions**: the premise as `νL`'s instance
    (`WFF.move_subst`), the conclusion as `≡` (`WFF.subst_eqH`). -/
theorem LawInst.subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {pre post : WFF σ Γ}
    (hL : LawInst Γ pre post) : LawInst Δ (WFF.subst h pre) (WFF.subst h post) := by
  cases hL with
  | @box k hs t ha B x y =>
    have ha' : Δ.tree.ArrowK k Δ.focus t := by
      rw [h.focus]; exact h.ok.sk.arrowK ha
    have hm' : Δ.tree.Has Γ.focus := h.ok.sk.has _ Γ.here
    have ha'' : Δ.tree.Arrow Γ.focus t := h.ok.sk.arrow ha.arrow
    have e₁ := WFF.subst_eqH (.nu B) h x y
    have e₂ : WFF.nu Γ.focus hm' (WFF.subst (h.nu Γ.focus Γ.here hm') (WFF.eqHNu x y)) =
        WFF.nu Δ.focus Δ.here (WFF.eqHNu (Term.subst h x) (Term.subst h y)) := by
      have := e₁
      rw [WFF.eqH_nu, WFF.eqH_nu] at this
      exact this
    injection e₂ with _ em hb
    have en : Δ.newAt Γ.focus = Γ.newAt Γ.focus := by
      change Δ.bd :: Γ.focus = Γ.bd :: Γ.focus
      rw [h.bd]
    have ex : WFF.move (Δ.nuE Γ.focus hm' ha'') (WFF.subst (h.nu Γ.focus Γ.here hm')
        (WFF.eqHNu x y)) = WFF.subst h ((WFF.eqHNu x y).move (Γ.nuE Γ.focus Γ.here ha.arrow)) :=
      eq_of_heq (WFF.move_subst (h.nu Γ.focus Γ.here hm') h (Γ.nuE Γ.focus Γ.here ha.arrow)
        (Δ.nuE Γ.focus hm' ha'') rfl (fun p _ => by rw [en]) (fun r hr => by
          have hr' := Tree.hasRoot_add hr
          change SubE.Moved _ _ (θ.root r)
            (θ.root ⟨upd (fun p => p) (Γ.newAt Γ.focus) t r.pos, r.name⟩)
          rw [upd_ne (Γ.ne_newAt hr'.has Γ.focus)]
          exact SubE.Moved.refl (L := Δ.tree)
            (fun q hq => upd_ne (Δ.ne_newAt hq Γ.focus))
            (h.ok.rootIn (Ctx.good _) hr')) _)
    rw [← ex, e₁, WFF.move_nuE_heq em ha'' ha'.arrow hb]
    exact LawInst.box hs ha' _ _
  | @dia k hs t ha A x y =>
    have ha' : Δ.tree.ArrowK k Δ.focus t := by
      rw [h.focus]; exact h.ok.sk.arrowK ha
    have hm' : Δ.tree.Has Γ.focus := h.ok.sk.has _ Γ.here
    have ha'' : Δ.tree.Arrow Γ.focus t := h.ok.sk.arrow ha.arrow
    have e₁ := WFF.subst_eqH (.dia A) h x y
    have e₂ := e₁
    rw [WFF.eqH_dia_both, WFF.eqH_dia_both] at e₂
    obtain ⟨em, hb⟩ := WFF.nu_goto_imp_heq e₂
    have hb' : HEq (WFF.subst (h.nu Γ.focus Γ.here hm') (WFF.goto (Γ.newAt Γ.focus)
        (Γ.arrow_nu Γ.focus Γ.here) (WFF.eqHDiaBoth x y)))
        (WFF.goto _ (Δ.arrow_nu Δ.focus Δ.here)
          (WFF.eqHDiaBoth (Term.subst h x) (Term.subst h y))) := hb
    have en : Δ.newAt Γ.focus = Γ.newAt Γ.focus := by
      change Δ.bd :: Γ.focus = Γ.bd :: Γ.focus
      rw [h.bd]
    have ex : WFF.move (Δ.nuE Γ.focus hm' ha'') (WFF.subst (h.nu Γ.focus Γ.here hm')
        (WFF.goto (Γ.newAt Γ.focus) (Γ.arrow_nu Γ.focus Γ.here) (WFF.eqHDiaBoth x y))) =
        WFF.subst h ((WFF.goto (Γ.newAt Γ.focus) (Γ.arrow_nu Γ.focus Γ.here)
          (WFF.eqHDiaBoth x y)).move (Γ.nuE Γ.focus Γ.here ha.arrow)) :=
      eq_of_heq (WFF.move_subst (h.nu Γ.focus Γ.here hm') h (Γ.nuE Γ.focus Γ.here ha.arrow)
        (Δ.nuE Γ.focus hm' ha'') rfl (fun p _ => by rw [en]) (fun r hr => by
          have hr' := Tree.hasRoot_add hr
          change SubE.Moved _ _ (θ.root r)
            (θ.root ⟨upd (fun p => p) (Γ.newAt Γ.focus) t r.pos, r.name⟩)
          rw [upd_ne (Γ.ne_newAt hr'.has Γ.focus)]
          exact SubE.Moved.refl (L := Δ.tree)
            (fun q hq => upd_ne (Δ.ne_newAt hq Γ.focus))
            (h.ok.rootIn (Ctx.good _) hr')) _)
    rw [← ex, e₁, WFF.move_nuE_heq em ha'' ha'.arrow hb']
    exact LawInst.dia hs ha' _ _
  | @liftB k hs t hl B x y =>
    have hl' : Δ.tree.LiftK k Δ.focus t := by
      rw [h.focus]; exact h.ok.sk.liftK hl
    have hm' : Δ.tree.Has Γ.focus := h.ok.sk.has _ Γ.here
    have e₁ := WFF.subst_eqH (.nu B) h x y
    have e₂ : WFF.nu Γ.focus hm' (WFF.subst (h.nu Γ.focus Γ.here hm') (WFF.eqHNu x y)) =
        WFF.nu Δ.focus Δ.here (WFF.eqHNu (Term.subst h x) (Term.subst h y)) := by
      have := e₁
      rw [WFF.eqH_nu, WFF.eqH_nu] at this
      exact this
    injection e₂ with _ _ hb
    rw [WFF.liftPre_subst h hl hl' hm' hb, e₁]
    exact LawInst.liftB hs hl' _ _
  | @liftD k hs t hl A x y =>
    have hl' : Δ.tree.LiftK k Δ.focus t := by
      rw [h.focus]; exact h.ok.sk.liftK hl
    have hm' : Δ.tree.Has Γ.focus := h.ok.sk.has _ Γ.here
    have e₁ := WFF.subst_eqH (.dia A) h x y
    have e₂ : WFF.nu Γ.focus hm' (WFF.subst (h.nu Γ.focus Γ.here hm') (WFF.eqHDiaNu x y)) =
        WFF.nu Δ.focus Δ.here (WFF.eqHDiaNu (Term.subst h x) (Term.subst h y)) := by
      have := e₁
      rw [WFF.eqH_dia_nu, WFF.eqH_dia_nu] at this
      exact this
    injection e₂ with _ _ hb
    rw [WFF.liftPre_subst h hl hl' hm' hb, e₁]
    exact LawInst.liftD hs hl' _ _
  | @ontoBox k hs t ha B hT hB =>
    have ha' : Δ.tree.ArrowK k Δ.focus t := by
      rw [h.focus]; exact h.ok.sk.arrowK ha
    have hT' : Δ.WfTy (B.inst 0 t) := h.wfTy hT
    have hB' : Δ.WfTy (.nu B) := h.wfTy hB
    rw [WFF.ontoBox_subst h ha.arrow hT hB ha'.arrow hT' hB']
    exact LawInst.ontoBox hs ha' hT' hB'
  | @ontoDia k hs t ha A hT hA =>
    have ha' : Δ.tree.ArrowK k Δ.focus t := by
      rw [h.focus]; exact h.ok.sk.arrowK ha
    have hT' : Δ.WfTy (.at (.free t) (A.inst 0 t)) := h.wfTy hT
    have hA' : Δ.WfTy (.dia A) := h.wfTy hA
    rw [WFF.ontoDia_subst h ha.arrow hT hA ha'.arrow hT' hA']
    exact LawInst.ontoDia hs ha' hT' hA'
  | @ontoBoxD hD hs B hT hB =>
    have et : Γ.newAt Γ.focus = Δ.newAt Δ.focus := by
      change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
      rw [h.bd, h.focus]
    have hm := h.ok.sk.has Γ.focus Γ.here
    have h' := h.nu Γ.focus Γ.here hm
    have hT' := h'.wfTy hT
    rw [et] at hT'
    have hT'' := Ctx.wfTy_nu_congr h.focus.symm (hm' := Δ.here) hT'
    have hB'' := Ctx.wfTy_nu_congr h.focus.symm (hm' := Δ.here) (h'.wfTy hB)
    rw [WFF.ontoBoxD_subst h hT hB hT'' hB'']
    exact LawInst.ontoBoxD hD hs hT'' hB''
  | @ontoDiaD hD hs A hT hA =>
    have et : Γ.newAt Γ.focus = Δ.newAt Δ.focus := by
      change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
      rw [h.bd, h.focus]
    have hm := h.ok.sk.has Γ.focus Γ.here
    have h' := h.nu Γ.focus Γ.here hm
    have hT' := h'.wfTy hT
    rw [et] at hT'
    have hT'' := Ctx.wfTy_nu_congr h.focus.symm (hm' := Δ.here) hT'
    have hA'' := Ctx.wfTy_nu_congr h.focus.symm (hm' := Δ.here) (h'.wfTy hA)
    rw [WFF.ontoDiaD_subst h hT hA hT'' hA'']
    exact LawInst.ontoDiaD hD hs hT'' hA''
  | @injBoxD hD hs B hT hB =>
    have et : Γ.newAt Γ.focus = Δ.newAt Δ.focus := by
      change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
      rw [h.bd, h.focus]
    have hm := h.ok.sk.has Γ.focus Γ.here
    have h' := h.nu Γ.focus Γ.here hm
    have hT' := h'.wfTy hT
    rw [et] at hT'
    have hT'' := Ctx.wfTy_nu_congr h.focus.symm (hm' := Δ.here) hT'
    have hB'' := Ctx.wfTy_nu_congr h.focus.symm (hm' := Δ.here) (h'.wfTy hB)
    rw [WFF.injBoxD_subst h hT hB hT'' hB'']
    exact LawInst.injBoxD hD hs hT'' hB''
  | @injDiaD hD hs A hT hA =>
    have et : Γ.newAt Γ.focus = Δ.newAt Δ.focus := by
      change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
      rw [h.bd, h.focus]
    have hm := h.ok.sk.has Γ.focus Γ.here
    have h' := h.nu Γ.focus Γ.here hm
    have hT' := h'.wfTy hT
    rw [et] at hT'
    have hT'' := Ctx.wfTy_nu_congr h.focus.symm (hm' := Δ.here) hT'
    have hA'' := Ctx.wfTy_nu_congr h.focus.symm (hm' := Δ.here) (h'.wfTy hA)
    rw [WFF.injDiaD_subst h hT hA hT'' hA'']
    exact LawInst.injDiaD hD hs hT'' hA''
  | @ontoLiftB hs t hl A hT hB =>
    have hl' : Δ.tree.LiftK .comp Δ.focus t := by
      rw [h.focus]; exact h.ok.sk.liftK hl
    have hT' : Δ.WfTy (.at (.free t) A.boxT) := h.wfTy hT
    have hB' : Δ.WfTy A.boxT := h.wfTy hB
    rw [WFF.ontoLiftB_subst h hl hT hB hl' hT' hB']
    exact LawInst.ontoLiftB hs hl' hT' hB'
  | @ontoLiftD hs t hl A hT hA =>
    have hl' : Δ.tree.LiftK .comp Δ.focus t := by
      rw [h.focus]; exact h.ok.sk.liftK hl
    have hT' : Δ.WfTy (.at (.free t) (.dia A)) := h.wfTy hT
    have hA' : Δ.WfTy (.dia A) := h.wfTy hA
    rw [WFF.ontoLiftD_subst h hl hT hA hl' hT' hA']
    exact LawInst.ontoLiftD hs hl' hT' hA'
  | @ontoLiftBE hs s hl A hT hU =>
    have hl' : Δ.tree.LiftK .eucl s Δ.focus := by
      rw [h.focus]; exact h.ok.sk.liftK hl
    have hT' : Δ.WfTy A.boxT := h.wfTy hT
    have hU' : Δ.WfTy (.at (.free s) A.boxT) := h.wfTy hU
    rw [WFF.ontoLiftBE_subst h hl hT hU hl' hT' hU']
    exact LawInst.ontoLiftBE hs hl' hT' hU'
  | @ontoLiftDE hs s hl A hT hU =>
    have hl' : Δ.tree.LiftK .eucl s Δ.focus := by
      rw [h.focus]; exact h.ok.sk.liftK hl
    have hT' : Δ.WfTy (.dia A) := h.wfTy hT
    have hU' : Δ.WfTy (.at (.free s) (.dia A)) := h.wfTy hU
    rw [WFF.ontoLiftDE_subst h hl hT hU hl' hT' hU']
    exact LawInst.ontoLiftDE hs hl' hT' hU'
  | @glue k hs t ha A hT hA =>
    have ha' : Δ.tree.ArrowK k Δ.focus t := by
      rw [h.focus]; exact h.ok.sk.arrowK ha
    have hT' : Δ.WfTy (.at (.free t) (A.inst 0 t)) := h.wfTy hT
    have hA' : Δ.WfTy (.dia A) := h.wfTy hA
    rw [WFF.glueDia_subst h ha.arrow hT hA ha'.arrow hT' hA']
    exact LawInst.glue hs ha' hT' hA'
  | @glueD hD hs A hT hA =>
    have et : Γ.newAt Γ.focus = Δ.newAt Δ.focus := by
      change Γ.bd :: Γ.focus = Δ.bd :: Δ.focus
      rw [h.bd, h.focus]
    have hm := h.ok.sk.has Γ.focus Γ.here
    have h' := h.nu Γ.focus Γ.here hm
    have hT' := h'.wfTy hT
    rw [et] at hT'
    have hT'' := Ctx.wfTy_nu_congr h.focus.symm (hm' := Δ.here) hT'
    have hA'' := Ctx.wfTy_nu_congr h.focus.symm (hm' := Δ.here) (h'.wfTy hA)
    rw [WFF.glueDiaD_subst h hT hA hT'' hA'']
    exact LawInst.glueD hD hs hT'' hA''
  | @glueL k hs q hl A hT hA =>
    have hl' : Δ.tree.LiftK k Δ.focus q := by
      rw [h.focus]; exact h.ok.sk.liftK hl
    have et : Γ.newAt q = Δ.newAt q := by
      change Γ.bd :: q = Δ.bd :: q
      rw [h.bd]
    have h' := h.nu q hl.has hl'.has
    have hT' := h'.wfTy hT
    rw [et] at hT'
    rw [WFF.glueDiaL_subst h hl hl' hT hA hT' (h'.wfTy hA)]
    exact LawInst.glueL hs hl' hT' (h'.wfTy hA)
  | @pair k hs t ha A B hA hB =>
    have ha' : Δ.tree.ArrowK k Δ.focus t := by
      rw [h.focus]; exact h.ok.sk.arrowK ha
    rw [WFF.pairDia_subst h ha.arrow hA hB ha'.arrow (h.wfTy hA) (h.wfTy hB)]
    exact LawInst.pair hs ha' (h.wfTy hA) (h.wfTy hB)
  | @pairD hD hs A B hA hB =>
    have hm := h.ok.sk.has Γ.focus Γ.here
    have h' := h.nu Γ.focus Γ.here hm
    have hA'' := Ctx.wfTy_nu_congr h.focus.symm (hm' := Δ.here) (h'.wfTy hA)
    have hB'' := Ctx.wfTy_nu_congr h.focus.symm (hm' := Δ.here) (h'.wfTy hB)
    rw [WFF.pairDiaD_subst h hA hB hA'' hB'']
    exact LawInst.pairD hD hs hA'' hB''
  | @pairL k hs q hl A B hA hB =>
    have hl' : Δ.tree.LiftK k Δ.focus q := by
      rw [h.focus]; exact h.ok.sk.liftK hl
    have h' := h.nu q hl.has hl'.has
    rw [WFF.pairDiaL_subst h hl hl' hA hB (h'.wfTy hA) (h'.wfTy hB)]
    exact LawInst.pairL hs hl' (h'.wfTy hA) (h'.wfTy hB)
  | @ext k hs t ha A hA =>
    have ha' : Δ.tree.ArrowK k Δ.focus t := by
      rw [h.focus]; exact h.ok.sk.arrowK ha
    rw [WFF.extDia_subst h ha.arrow hA ha'.arrow (h.wfTy hA)]
    exact LawInst.ext hs ha' (h.wfTy hA)
  | @extD hD hs A hA =>
    have hm := h.ok.sk.has Γ.focus Γ.here
    have h' := h.nu Γ.focus Γ.here hm
    have hA'' := Ctx.wfTy_nu_congr h.focus.symm (hm' := Δ.here) (h'.wfTy hA)
    rw [WFF.extDiaD_subst h hA hA'']
    exact LawInst.extD hD hs hA''
  | @extL k hs q hl A hA =>
    have hl' : Δ.tree.LiftK k Δ.focus q := by
      rw [h.focus]; exact h.ok.sk.liftK hl
    have h' := h.nu q hl.has hl'.has
    rw [WFF.extDiaL_subst h hl hl' hA (h'.wfTy hA)]
    exact LawInst.extL hs hl' (h'.wfTy hA)

/-! ## Hypotheses and their images -/

/-- ⭐**A hypothesis and its image under a substitution**: the formula substituted. -/
def Hyp.Subst (θ : Subst σ) (x x' : Hyp σ) : Prop :=
  ∃ h : θ.On x.1 x'.1, x'.2 = WFF.subst h x.2

/-- Every hypothesis of a list has an image in another. -/
def Hyps.Subst (θ : Subst σ) (H H' : List (Hyp σ)) : Prop :=
  ∀ x ∈ H, ∃ x' ∈ H', Hyp.Subst θ x x'

namespace Hyp.Subst

variable {θ : V14.Subst σ}

theorem mk {Γ Γ' : Ctx} (h : θ.On Γ Γ') (φ : WFF σ Γ) :
    Hyp.Subst θ ⟨Γ, φ⟩ ⟨Γ', WFF.subst h φ⟩ := ⟨h, rfl⟩

theorem of {Γ Γ' : Ctx} {φ : WFF σ Γ} {φ' : WFF σ Γ'} (h : θ.On Γ Γ')
    (e : φ' = WFF.subst h φ) : Hyp.Subst θ ⟨Γ, φ⟩ ⟨Γ', φ'⟩ := ⟨h, e⟩

/-- Only the hypothesis's roots' entries matter. -/
theorem congr {θ' : V14.Subst σ} {x x' : Hyp σ} (r : Hyp.Subst θ x x')
    (e : ∀ r, x.1.tree.HasRoot r → θ.root r = θ'.root r) : Hyp.Subst θ' x x' := by
  obtain ⟨h, he⟩ := r
  have h' : θ'.On x.1 x'.1 := h.congr e
  exact ⟨h', he.trans (WFF.subst_congr h h' e _)⟩

/-- A substitution that leaves a hypothesis's roots alone has it for its image. -/
theorem self (x : Hyp σ) (hid : ∀ r, x.1.tree.HasRoot r → θ.root r = .ren (.root r)) :
    Hyp.Subst θ x x := by
  have hok : θ.Ok x.1.tree x.1.tree :=
    (Subst.Ok.id (Tree.Le.refl _) x.1.good).congr x.1.good fun r hr => (hid r hr).symm
  have h : θ.On x.1 x.1 := ⟨rfl, rfl, hok⟩
  exact ⟨h, (eq_of_heq (WFF.subst_idOn x.2 h rfl fun r hr => hid r hr)).symm⟩

end Hyp.Subst

namespace Hyps.Subst

variable {θ : V14.Subst σ} {H H' : List (Hyp σ)}

theorem cons {x x' : Hyp σ} (hx : Hyp.Subst θ x x') (h : Hyps.Subst θ H H') :
    Hyps.Subst θ (x :: H) (x' :: H') := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨x', List.mem_cons_self, hx⟩
  · obtain ⟨y', hy', hm⟩ := h y hy
    exact ⟨y', List.mem_cons_of_mem _ hy', hm⟩

theorem cons₂ {x x' z z' : Hyp σ} (hx : Hyp.Subst θ x x') (hz : Hyp.Subst θ z z')
    (h : Hyps.Subst θ H H') : Hyps.Subst θ (x :: z :: H) (x' :: z' :: H') :=
  cons hx (cons hz h)

/-- ⭐**A hypothesis's image**, in substituted form. -/
theorem get (r : Hyps.Subst θ H H') {Γ : Ctx} {φ : WFF σ Γ} (h : ⟨Γ, φ⟩ ∈ H) :
    ∃ (Γ₁ : Ctx) (h₁ : θ.On Γ Γ₁), ⟨Γ₁, WFF.subst h₁ φ⟩ ∈ H' := by
  obtain ⟨⟨Γ₁, χ⟩, hm, h₁, he⟩ := r _ h
  dsimp only at h₁ he
  subst he
  exact ⟨Γ₁, h₁, hm⟩

/-- Only the roots of the tree matter. -/
theorem congr {θ' : V14.Subst σ} {C : Ctx} (r : Hyps.Subst θ H H') (hH : HypsIn H C)
    (e : ∀ r, C.tree.HasRoot r → θ.root r = θ'.root r) : Hyps.Subst θ' H H' := fun x hx =>
  (r x hx).imp fun _ hm =>
    ⟨hm.1, hm.2.congr fun r hr => e r ((Tree.Moves.of_le (hH x hx).tree).hasRoot hr)⟩

/-- Hypotheses whose roots a substitution leaves alone are their own images. -/
theorem self {C : Ctx} (hH : HypsIn H C)
    (hid : ∀ r, C.tree.HasRoot r → θ.root r = .ren (.root r)) : Hyps.Subst θ H H :=
  fun y hy => ⟨y, hy, Hyp.Subst.self y fun r hr =>
    hid r ((Tree.Moves.of_le (hH y hy).tree).hasRoot hr)⟩

end Hyps.Subst

/-- ⭐**Images given**: the data form of `Hyps.Subst`, for the substitution as an algorithm. -/
abbrev Hyps.SubstD (θ : V14.Subst σ) (H H' : List (Hyp σ)) : Type :=
  Hyps.ImgD (Hyp.Subst θ) H H'

namespace Hyps.SubstD

variable {θ : V14.Subst σ} {H H' : List (Hyp σ)}

/-- ⭐**A hypothesis's image**, in substituted form. -/
def get (r : Hyps.SubstD θ H H') {Γ : Ctx} {φ : WFF σ Γ} (h : ⟨Γ, φ⟩ ∈ H) :
    Σ' (Γ₁ : Ctx) (h₁ : θ.On Γ Γ₁), (⟨Γ₁, WFF.subst h₁ φ⟩ : Hyp σ) ∈ H' :=
  match r _ h with
  | ⟨⟨Γ₁, _⟩, hm, hS⟩ => ⟨Γ₁, Exists.fst hS, by rw [← Exists.snd hS]; exact hm⟩

/-- Only the roots of the tree matter. -/
def congr {θ' : V14.Subst σ} {C : Ctx} (r : Hyps.SubstD θ H H') (hH : HypsIn H C)
    (e : ∀ r, C.tree.HasRoot r → θ.root r = θ'.root r) : Hyps.SubstD θ' H H' :=
  Hyps.ImgD.mono r fun x _ hx hm =>
    hm.congr fun r hr => e r ((Tree.Moves.of_le (hH x hx).tree).hasRoot hr)

end Hyps.SubstD

/-- ⭐**Images that exist can be given**, inside a proof. -/
theorem Hyps.Subst.nonempty {θ : V14.Subst σ} {H H' : List (Hyp σ)} (h : Hyps.Subst θ H H') :
    Nonempty (Hyps.SubstD θ H H') :=
  Hyps.ImgD.nonempty h

/-! ## Readings under the substitution -/

namespace Hyp

variable {C C' : Ctx} {θ : V14.Subst σ}

/-- ⭐**A reading, under a substitution**: the image reads at the same place of the target as the
    reading substituted. -/
theorem Reads.subst (OC : θ.Ok C.tree C'.tree) (hbd : C'.bd = C.bd) {x x' : Hyp σ} {Γ : Ctx}
    {φ : WFF σ Γ} (r : Hyp.Reads C x ⟨Γ, φ⟩) (hx' : x'.1.In C') (rx : Hyp.Subst θ x x')
    (hp : C'.tree.Has Γ.focus) :
    Hyp.Reads C' x' ⟨C'.place Γ.focus hp, WFF.subst (Subst.On.place OC hbd r.tree r.bd hp) φ⟩ := by
  have hL := r.tree
  have hb := r.bd
  obtain ⟨hx, e⟩ := r
  obtain ⟨Γx, φx⟩ := x
  obtain ⟨Γx', φx'⟩ := x'
  obtain ⟨h, eφ⟩ := rx
  dsimp only at hx hx' h e eφ ⊢
  subst eφ
  obtain ⟨rfl, e⟩ := Sigma.mk.inj e
  subst e
  refine ⟨hx', ?_⟩
  have eC : Γx'.on C' hx' = C'.place Γx.focus hp := Ctx.on_place hx' hp h.focus
  refine Sigma.ext eC ?_
  exact WFF.move_subst h _ (Ctx.inc_on hx).moves (Ctx.inc_on hx').moves eC (fun _ _ => rfl)
    (fun r hr => SubE.Moved.refl (fun _ _ => rfl) (h.ok.rootIn Γx'.good hr)) φx

/-- ⭐**Reading the same, under a substitution.** -/
theorem Same.subst (OC : θ.Ok C.tree C'.tree) (hbd : C'.bd = C.bd) {x y x' y' : Hyp σ}
    (h : Hyp.Same C x y) (hx' : x'.1.In C') (hy' : y'.1.In C') (rx : Hyp.Subst θ x x')
    (ry : Hyp.Subst θ y y') : Hyp.Same C' x' y' := by
  have r₁ : Hyp.Reads C x (x.on C h.hx) := Hyp.reads_on x h.hx
  have hp : C'.tree.Has (x.1.on C h.hx).focus := OC.sk.has _ (h.hx.tree.sk.has _ x.1.here)
  exact Same.of_reads (r₁.subst OC hbd hx' rx hp) (h.reads.subst OC hbd hy' ry hp)

end Hyp

theorem WFF.IsAtom.subst {θ : Subst σ} {Γ Δ : Ctx} (h : θ.On Γ Δ) {φ : WFF σ Γ}
    (hφ : φ.IsAtom) : (WFF.subst h φ).IsAtom := by
  cases φ <;> first | exact hφ.elim | trivial

/-! ## Derivations under substitution -/

namespace Der.Raw

/-- ⭐⭐**Derivations carry along substitutions**, as an algorithm: a substitution from the
    sequent's tree to one with the same positions, and images of the hypotheses, give a derivation
    of the image sequent, no higher.  The substitution grows with the derivation: each new root
    goes to the target's new root. -/
def substHD {k : Bool} : ∀ {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ),
    ∀ {C' : Ctx} {θ : V14.Subst σ}, θ.Ok C.tree C'.tree → C'.bd = C.bd → C.sd = C'.sd →
    ∀ {Δ' Θ' : List (Hyp σ)}, HypsIn Δ C → HypsIn Θ C → HypsIn Δ' C' → HypsIn Θ' C' →
    Hyps.SubstD θ Δ Δ' → Hyps.SubstD θ Θ Θ' →
    {d' : Der.Raw σ k C' Δ' Θ' // d'.height ≤ d.height}
  | C, Δ, Θ, .ax hat hl hr e, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hm₁, r₁⟩ := rΔ _ hl
      obtain ⟨y', hm₂, r₂⟩ := rΘ _ hr
      have hat' : x'.2.IsAtom := by obtain ⟨H, e⟩ := r₁; rw [e]; exact hat.subst H
      exact ⟨.ax hat' hm₁ hm₂ (e.subst OC hbd (hΔ' _ hm₁) (hΘ' _ hm₂) r₁ r₂),
        by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .botL hl, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h₁, hm⟩ := rΔ.get hl
      exact ⟨.botL hm, by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .topR hr, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h₁, hm⟩ := rΘ.get hr
      exact ⟨.topR hm, by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .andL (Γ := Γ) (φ := φ) (ψ := ψ) h d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ, rΘ => by
      obtain ⟨Γ₁, h₁, hm⟩ := rΔ.get h
      have hx : Γ.In C := hΔ _ h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      obtain ⟨d', hd'⟩ := substHD d OC hbd hsd ((hΔ.cons hx).cons hx) hΘ ((hΔ'.cons hx₁).cons hx₁)
        hΘ' (rΔ.cons₂ (.mk h₁ φ) (.mk h₁ ψ)) rΘ
      exact ⟨.andL hm d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .andR (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h₁, hm⟩ := rΘ.get h
      have hx : Γ.In C := hΘ _ h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      obtain ⟨d₁', hd₁'⟩ := substHD d₁ OC hbd hsd hΔ (hΘ.cons hx) hΔ' (hΘ'.cons hx₁) rΔ
        (rΘ.cons (.mk h₁ φ))
      obtain ⟨d₂', hd₂'⟩ := substHD d₂ OC hbd hsd hΔ (hΘ.cons hx) hΔ' (hΘ'.cons hx₁) rΔ
        (rΘ.cons (.mk h₁ ψ))
      exact ⟨.andR hm d₁' d₂', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .orL (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h₁, hm⟩ := rΔ.get h
      have hx : Γ.In C := hΔ _ h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      obtain ⟨d₁', hd₁'⟩ := substHD d₁ OC hbd hsd (hΔ.cons hx) hΘ (hΔ'.cons hx₁) hΘ'
        (rΔ.cons (.mk h₁ φ)) rΘ
      obtain ⟨d₂', hd₂'⟩ := substHD d₂ OC hbd hsd (hΔ.cons hx) hΘ (hΔ'.cons hx₁) hΘ'
        (rΔ.cons (.mk h₁ ψ)) rΘ
      exact ⟨.orL hm d₁' d₂', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .orR (Γ := Γ) (φ := φ) (ψ := ψ) h d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ, rΘ => by
      obtain ⟨Γ₁, h₁, hm⟩ := rΘ.get h
      have hx : Γ.In C := hΘ _ h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      obtain ⟨d', hd'⟩ := substHD d OC hbd hsd hΔ ((hΘ.cons hx).cons hx) hΔ'
        ((hΘ'.cons hx₁).cons hx₁) rΔ (rΘ.cons₂ (.mk h₁ φ) (.mk h₁ ψ))
      exact ⟨.orR hm d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .impL (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h₁, hm⟩ := rΔ.get h
      have hx : Γ.In C := hΔ _ h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      obtain ⟨d₁', hd₁'⟩ := substHD d₁ OC hbd hsd hΔ (hΘ.cons hx) hΔ' (hΘ'.cons hx₁) rΔ
        (rΘ.cons (.mk h₁ φ))
      obtain ⟨d₂', hd₂'⟩ := substHD d₂ OC hbd hsd (hΔ.cons hx) hΘ (hΔ'.cons hx₁) hΘ'
        (rΔ.cons (.mk h₁ ψ)) rΘ
      exact ⟨.impL hm d₁' d₂', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .impR (Γ := Γ) (φ := φ) (ψ := ψ) h d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ, rΘ => by
      obtain ⟨Γ₁, h₁, hm⟩ := rΘ.get h
      have hx : Γ.In C := hΘ _ h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      obtain ⟨d', hd'⟩ := substHD d OC hbd hsd (hΔ.cons hx) (hΘ.cons hx) (hΔ'.cons hx₁)
        (hΘ'.cons hx₁) (rΔ.cons (.mk h₁ φ)) (rΘ.cons (.mk h₁ ψ))
      exact ⟨.impR hm d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .allL (Γ := Γ) (T := T) (hT := hT) (φ := φ) h r t d, C', θ, OC, hbd, hsd, Δ', Θ',
      hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hm, rx⟩ := rΔ _ h
      have hp : C'.tree.Has Γ.focus := OC.sk.has _ (r.tree ▸ Γ.here)
      have H := Subst.On.place OC hbd r.tree r.bd hp
      have hT' := H.wfTy hT
      have r' : Hyp.Reads C' x' ⟨_, .all T hT' (WFF.subst (H.bind T hT hT') φ)⟩ :=
        r.subst OC hbd (hΔ' _ hm) rx hp
      obtain ⟨d', hd'⟩ := substHD d OC hbd hsd (hΔ.cons r.in) hΘ (hΔ'.cons (Ctx.place_in _ _ hp))
        hΘ' (rΔ.cons (.of H (WFF.subst_inst' H φ t).symm)) rΘ
      exact ⟨.allL hm r' (Term.subst H t) d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .exR (Γ := Γ) (T := T) (hT := hT) (φ := φ) h r t d, C', θ, OC, hbd, hsd, Δ', Θ',
      hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hm, rx⟩ := rΘ _ h
      have hp : C'.tree.Has Γ.focus := OC.sk.has _ (r.tree ▸ Γ.here)
      have H := Subst.On.place OC hbd r.tree r.bd hp
      have hT' := H.wfTy hT
      have r' : Hyp.Reads C' x' ⟨_, .ex T hT' (WFF.subst (H.bind T hT hT') φ)⟩ :=
        r.subst OC hbd (hΘ' _ hm) rx hp
      obtain ⟨d', hd'⟩ := substHD d OC hbd hsd hΔ (hΘ.cons r.in) hΔ'
        (hΘ'.cons (Ctx.place_in _ _ hp)) rΔ (rΘ.cons (.of H (WFF.subst_inst' H φ t).symm))
      exact ⟨.exR hm r' (Term.subst H t) d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .allR (Γ := Γ) (T := T) (hT := hT) (φ := φ) h r d, C', θ, OC, hbd, hsd, Δ', Θ',
      hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hm, rx⟩ := rΘ _ h
      have hL := r.tree
      have hp : C'.tree.Has Γ.focus := OC.sk.has _ (hL ▸ Γ.here)
      have H := Subst.On.place OC hbd hL r.bd hp
      have hT' := H.wfTy hT
      have r' : Hyp.Reads C' x' ⟨_, .all T hT' (WFF.subst (H.bind T hT hT') φ)⟩ :=
        r.subst OC hbd (hΘ' _ hm) rx hp
      have H₁ : (θ.set Γ.newRoot (.ren (.root (C'.place _ hp).newRoot))).On (Γ.addEntry T hT)
          ((C'.place _ hp).addEntry T hT') :=
        ⟨rfl, H.bd, H.ok.addEntry rfl T hT hT'⟩
      have hC := Ctx.in_addEntry hL T hT
      have hC' := Ctx.in_addEntry (Γ := C'.place _ hp) (C := C') rfl _ hT'
      have en : ∀ r, C.tree.HasRoot r →
          θ.root r = (θ.set Γ.newRoot (.ren (.root (C'.place _ hp).newRoot))).root r :=
        fun r hr => (Subst.set_ne fun e => Γ.not_hasRoot_newRoot (by rw [← e, hL]; exact hr)).symm
      obtain ⟨d', hd'⟩ := substHD d H₁.ok H₁.bd (hC.sd.symm.trans (hsd.trans hC'.sd))
        (hΔ.mono hC) ((hΘ.mono hC).cons (.refl _)) (hΔ'.mono hC') ((hΘ'.mono hC').cons (.refl _))
        (rΔ.congr hΔ en) ((rΘ.congr hΘ en).cons (.of H₁ (WFF.subst_instFresh H φ H₁).symm))
      exact ⟨.allR hm r' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .exL (Γ := Γ) (T := T) (hT := hT) (φ := φ) h r d, C', θ, OC, hbd, hsd, Δ', Θ',
      hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hm, rx⟩ := rΔ _ h
      have hL := r.tree
      have hp : C'.tree.Has Γ.focus := OC.sk.has _ (hL ▸ Γ.here)
      have H := Subst.On.place OC hbd hL r.bd hp
      have hT' := H.wfTy hT
      have r' : Hyp.Reads C' x' ⟨_, .ex T hT' (WFF.subst (H.bind T hT hT') φ)⟩ :=
        r.subst OC hbd (hΔ' _ hm) rx hp
      have H₁ : (θ.set Γ.newRoot (.ren (.root (C'.place _ hp).newRoot))).On (Γ.addEntry T hT)
          ((C'.place _ hp).addEntry T hT') :=
        ⟨rfl, H.bd, H.ok.addEntry rfl T hT hT'⟩
      have hC := Ctx.in_addEntry hL T hT
      have hC' := Ctx.in_addEntry (Γ := C'.place _ hp) (C := C') rfl _ hT'
      have en : ∀ r, C.tree.HasRoot r →
          θ.root r = (θ.set Γ.newRoot (.ren (.root (C'.place _ hp).newRoot))).root r :=
        fun r hr => (Subst.set_ne fun e => Γ.not_hasRoot_newRoot (by rw [← e, hL]; exact hr)).symm
      obtain ⟨d', hd'⟩ := substHD d H₁.ok H₁.bd (hC.sd.symm.trans (hsd.trans hC'.sd))
        ((hΔ.mono hC).cons (.refl _)) (hΘ.mono hC) ((hΔ'.mono hC').cons (.refl _)) (hΘ'.mono hC')
        ((rΔ.congr hΔ en).cons (.of H₁ (WFF.subst_instFresh H φ H₁).symm)) (rΘ.congr hΘ en)
      exact ⟨.exL hm r' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .refl (Γ := Γ) hx t d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      have hp : C'.tree.Has Γ.focus := OC.sk.has _ (hx.tree.sk.has _ Γ.here)
      have hx₁ := Ctx.place_in C' _ hp
      have H : θ.On (Γ.on C hx) ((C'.place _ hp).on C' hx₁) :=
        Subst.On.place (Γ := Γ.on C hx) OC hbd rfl rfl hp
      obtain ⟨d', hd'⟩ := substHD d OC hbd hsd (hΔ.cons (Ctx.on_in Γ C hx)) hΘ
        (hΔ'.cons (Ctx.on_in _ C' hx₁)) hΘ' (rΔ.cons (.mk H (.eq t t))) rΘ
      exact ⟨.refl hx₁ (Term.subst H t) d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .repl (Γ := Γ) (φ := φ) hφ s t he ha re ra d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ,
      hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨e', he', rex⟩ := rΔ _ he
      obtain ⟨a', ha', rax⟩ := rΔ _ ha
      have hL := re.tree
      have hp : C'.tree.Has Γ.focus := OC.sk.has _ (hL ▸ Γ.here)
      have H := Subst.On.place OC hbd hL re.bd hp
      have H₁ := H.bind .base Tree.WfTy.base Tree.WfTy.base
      have re' := re.subst OC hbd (hΔ' _ he') rex hp
      have ra' := ra.subst OC hbd (hΔ' _ ha') rax hp
      rw [WFF.subst_inst' (hT' := Tree.WfTy.base) H φ s] at ra'
      obtain ⟨d', hd'⟩ := substHD d OC hbd hsd (hΔ.cons re.in) hΘ (hΔ'.cons (Ctx.place_in _ _ hp))
        hΘ' (rΔ.cons (.of H (WFF.subst_inst' (hT' := Tree.WfTy.base) H φ t).symm)) rΘ
      exact ⟨.repl (hφ.subst H₁) (Term.subst H s) (Term.subst H t) he' ha' re' ra' d',
        by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .nuR (Γ := Γ) (m := m) (hm := hm) (φ := φ) h r d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ,
      hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hmx, rx⟩ := rΘ _ h
      have hL := r.tree
      have hp : C'.tree.Has Γ.focus := OC.sk.has _ (hL ▸ Γ.here)
      have H := Subst.On.place OC hbd hL r.bd hp
      have hm' : (C'.place _ hp).tree.Has m := H.ok.sk.has m hm
      have H₁ := H.nu m hm hm'
      have r' : Hyp.Reads C' x' ⟨_, .nu m hm' (WFF.subst H₁ φ)⟩ :=
        r.subst OC hbd (hΘ' _ hmx) rx hp
      have hC := Ctx.in_nu hL m hm
      have hC' := Ctx.in_nu (Γ := C'.place _ hp) (C := C') rfl m hm'
      obtain ⟨d', hd'⟩ := substHD d H₁.ok H₁.bd (hC.sd.symm.trans (hsd.trans hC'.sd))
        (hΔ.mono hC) ((hΘ.mono hC).cons (.refl _)) (hΔ'.mono hC') ((hΘ'.mono hC').cons (.refl _))
        rΔ (rΘ.cons (.mk H₁ φ))
      exact ⟨.nuR hmx r' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .nuL (Γ := Γ) (m := m) (hm := hm) (φ := φ) (l := l) h r ha d, C', θ, OC, hbd, hsd,
      Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hmx, rx⟩ := rΔ _ h
      have hL := r.tree
      have hp : C'.tree.Has Γ.focus := OC.sk.has _ (hL ▸ Γ.here)
      have H := Subst.On.place OC hbd hL r.bd hp
      have hm' : (C'.place _ hp).tree.Has m := H.ok.sk.has m hm
      have H₁ := H.nu m hm hm'
      have r' : Hyp.Reads C' x' ⟨_, .nu m hm' (WFF.subst H₁ φ)⟩ :=
        r.subst OC hbd (hΔ' _ hmx) rx hp
      have ha' : (C'.place _ hp).tree.Arrow m l := H.ok.sk.arrow ha
      have en : (C'.place _ hp).newAt m = Γ.newAt m := by
        change C'.bd :: m = Γ.bd :: m
        rw [hbd, r.bd]
      have ex : WFF.move ((C'.place _ hp).nuE m hm' ha') (WFF.subst H₁ φ) =
          WFF.subst H (φ.move (Γ.nuE m hm ha)) :=
        eq_of_heq (WFF.move_subst H₁ H (Γ.nuE m hm ha) ((C'.place _ hp).nuE m hm' ha') rfl
          (fun p _ => by rw [en]) (fun r hr => by
            have hr' := Tree.hasRoot_add hr
            change SubE.Moved _ _ (θ.root r)
              (θ.root ⟨upd (fun p => p) (Γ.newAt m) l r.pos, r.name⟩)
            rw [upd_ne (Γ.ne_newAt hr'.has m)]
            exact SubE.Moved.refl (L := (C'.place _ hp).tree)
              (fun q hq => upd_ne ((C'.place _ hp).ne_newAt hq m))
              (H.ok.rootIn (Ctx.good _) hr')) φ)
      obtain ⟨d', hd'⟩ := substHD d OC hbd hsd (hΔ.cons r.in) hΘ (hΔ'.cons (Ctx.place_in _ _ hp))
        hΘ' (rΔ.cons (.of H ex)) rΘ
      exact ⟨.nuL hmx r' ha' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .gotoL (Γ := Γ) (t := t) (ha := ha) (φ := φ) h d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ,
      hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h₁, hm⟩ := rΔ.get h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      have ha' : Γ₁.tree.Arrow Γ₁.focus t := h₁.arrow ha
      have hm' : (⟨Γ₁, .goto t ha' (WFF.subst (h₁.goto t ha ha') φ)⟩ : Hyp σ) ∈ Δ' := hm
      obtain ⟨d', hd'⟩ := substHD d OC hbd hsd (hΔ.cons (Ctx.goto_in (hΔ _ h) t ha)) hΘ
        (hΔ'.cons (Ctx.goto_in hx₁ _ ha')) hΘ' (rΔ.cons (.mk (h₁.goto t ha ha') φ)) rΘ
      exact ⟨.gotoL hm' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .gotoR (Γ := Γ) (t := t) (ha := ha) (φ := φ) h d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ,
      hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h₁, hm⟩ := rΘ.get h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      have ha' : Γ₁.tree.Arrow Γ₁.focus t := h₁.arrow ha
      have hm' : (⟨Γ₁, .goto t ha' (WFF.subst (h₁.goto t ha ha') φ)⟩ : Hyp σ) ∈ Θ' := hm
      obtain ⟨d', hd'⟩ := substHD d OC hbd hsd hΔ (hΘ.cons (Ctx.goto_in (hΘ _ h) t ha)) hΔ'
        (hΘ'.cons (Ctx.goto_in hx₁ _ ha')) rΔ (rΘ.cons (.mk (h₁.goto t ha ha') φ))
      exact ⟨.gotoR hm' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .opnL (Γ := Γ) (y := y) (hy := hy) (φ := φ) h r d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ,
      hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hmx, rx⟩ := rΔ _ h
      have hL := r.tree
      have hp : C'.tree.Has Γ.focus := OC.sk.has _ (hL ▸ Γ.here)
      have H := Subst.On.place OC hbd hL r.bd hp
      have hy' := H.wit hy
      have H₁ := H.openW y hy rfl hy'
      have r' : Hyp.Reads C' x' ⟨_, .opn (θ.wit y) hy' (WFF.subst H₁ φ)⟩ :=
        r.subst OC hbd (hΔ' _ hmx) rx hp
      have hC := Ctx.in_openW hL y hy
      have hC' := Ctx.in_openW (Γ := C'.place _ hp) (C := C') rfl _ hy'
      obtain ⟨d', hd'⟩ := substHD d H₁.ok H₁.bd (hC.sd.symm.trans (hsd.trans hC'.sd))
        ((hΔ.mono hC).cons (.refl _)) (hΘ.mono hC) ((hΔ'.mono hC').cons (.refl _)) (hΘ'.mono hC')
        (rΔ.cons (.mk H₁ φ)) rΘ
      exact ⟨.opnL hmx r' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .opnR (Γ := Γ) (y := y) (hy := hy) (φ := φ) h r ho d, C', θ, OC, hbd, hsd, Δ', Θ',
      hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hmx, rx⟩ := rΘ _ h
      have hL := r.tree
      have hp : C'.tree.Has Γ.focus := OC.sk.has _ (hL ▸ Γ.here)
      have H := Subst.On.place OC hbd hL r.bd hp
      have hy' := H.wit hy
      have H₁ := H.openW y hy rfl hy'
      have r' : Hyp.Reads C' x' ⟨_, .opn (θ.wit y) hy' (WFF.subst H₁ φ)⟩ :=
        r.subst OC hbd (hΘ' _ hmx) rx hp
      have hC := Ctx.in_openW hL y hy
      have hC' := Ctx.in_openW (Γ := C'.place _ hp) (C := C') rfl _ hy'
      obtain ⟨d', hd'⟩ := substHD d H₁.ok H₁.bd (hC.sd.symm.trans (hsd.trans hC'.sd))
        (hΔ.mono hC) ((hΘ.mono hC).cons (.refl _)) (hΔ'.mono hC') ((hΘ'.mono hC').cons (.refl _))
        rΔ (rΘ.cons (.mk H₁ φ))
      exact ⟨.opnR hmx r' (H.ok.opened_wit (Ctx.good _) (Ctx.good _) ho) d',
        by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .serial (p := p) hD hp d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      have hp' : C'.tree.Has p := OC.sk.has p hp
      have OG : θ.Ok (C.nu p hp).tree (C'.nu p hp').tree := by
        change θ.Ok (C.tree.add (C.bd :: p)) (C'.tree.add (C'.bd :: p))
        rw [hbd]
        exact OC.add (C.not_has_bd p) (by rw [← hbd]; exact C'.not_has_bd p)
      have hC : C.In (C.nu p hp) := (C.inc_nu p hp).in
      have hC' : C'.In (C'.nu p hp') := (C'.inc_nu p hp').in
      obtain ⟨d', hd'⟩ := substHD (C' := C'.nu p hp') d OG (congrArg (· + 1) hbd)
        (hC.sd.symm.trans (hsd.trans hC'.sd)) (hΔ.mono hC) (hΘ.mono hC) (hΔ'.mono hC')
        (hΘ'.mono hC') rΔ rΘ
      exact ⟨.serial hD hp' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, @Der.Raw.law _ _ _ _ Γ _ _ hx pre post hL d₁ d₂, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ,
      hΔ', hΘ', rΔ, rΘ => by
      have hp : C'.tree.Has Γ.focus := OC.sk.has _ (hx.tree.sk.has _ Γ.here)
      have hx₁ := Ctx.place_in C' _ hp
      have H : θ.On (Γ.on C hx) ((C'.place _ hp).on C' hx₁) :=
        Subst.On.place (Γ := Γ.on C hx) OC hbd rfl rfl hp
      have ho := Ctx.on_in Γ C hx
      have ho₁ := Ctx.on_in _ C' hx₁
      obtain ⟨d₁', hd₁'⟩ := substHD d₁ OC hbd hsd hΔ (hΘ.cons ho) hΔ' (hΘ'.cons ho₁) rΔ
        (rΘ.cons (.mk H pre))
      obtain ⟨d₂', hd₂'⟩ := substHD d₂ OC hbd hsd (hΔ.cons ho) hΘ (hΔ'.cons ho₁) hΘ'
        (rΔ.cons (.mk H post)) rΘ
      exact ⟨.law hx₁ (hL.subst H) d₁' d₂', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, @Der.Raw.cut _ _ _ _ Γ _ _ hk hx φ d₁ d₂, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ',
      rΔ, rΘ => by
      have hp : C'.tree.Has Γ.focus := OC.sk.has _ (hx.tree.sk.has _ Γ.here)
      have hx₁ := Ctx.place_in C' _ hp
      have H : θ.On (Γ.on C hx) ((C'.place _ hp).on C' hx₁) :=
        Subst.On.place (Γ := Γ.on C hx) OC hbd rfl rfl hp
      have ho := Ctx.on_in Γ C hx
      have ho₁ := Ctx.on_in _ C' hx₁
      obtain ⟨d₁', hd₁'⟩ := substHD d₁ OC hbd hsd hΔ (hΘ.cons ho) hΔ' (hΘ'.cons ho₁) rΔ
        (rΘ.cons (.mk H φ))
      obtain ⟨d₂', hd₂'⟩ := substHD d₂ OC hbd hsd (hΔ.cons ho) hΘ (hΔ'.cons ho₁) hΘ'
        (rΔ.cons (.mk H φ)) rΘ
      exact ⟨.cut hk hx₁ d₁' d₂', by simp only [Der.Raw.height]; omega⟩

/-- ⭐⭐**Derivations carry along substitutions**, as an algorithm. -/
def substD {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ) {C' : Ctx}
    {θ : V14.Subst σ} (OC : θ.Ok C.tree C'.tree) (hbd : C'.bd = C.bd) (hsd : C.sd = C'.sd)
    {Δ' Θ' : List (Hyp σ)} (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (hΔ' : HypsIn Δ' C')
    (hΘ' : HypsIn Θ' C') (rΔ : Hyps.SubstD θ Δ Δ') (rΘ : Hyps.SubstD θ Θ Θ') :
    Der.Raw σ k C' Δ' Θ' :=
  (substHD d OC hbd hsd hΔ hΘ hΔ' hΘ' rΔ rΘ).1

/-- ⭐⭐**Derivations carry along substitutions.** -/
theorem subst {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ) {C' : Ctx}
    {θ : V14.Subst σ} (OC : θ.Ok C.tree C'.tree) (hbd : C'.bd = C.bd) (hsd : C.sd = C'.sd)
    {Δ' Θ' : List (Hyp σ)} (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (hΔ' : HypsIn Δ' C')
    (hΘ' : HypsIn Θ' C') (rΔ : Hyps.Subst θ Δ Δ') (rΘ : Hyps.Subst θ Θ Θ') :
    Nonempty (Der.Raw σ k C' Δ' Θ') :=
  rΔ.nonempty.elim fun rΔ => rΘ.nonempty.elim fun rΘ =>
    ⟨substD d OC hbd hsd hΔ hΘ hΔ' hΘ' rΔ rΘ⟩

end Der.Raw

end V14
