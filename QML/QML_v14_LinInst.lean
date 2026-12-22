import QML.QML_v14_LinQuant

/-!
# QML v14 — linear trees: the rules at a term

`∀L`, `∃R`, reflexivity and replacement keep the tree and add an instance at a term.  The term
strengthens to the packed context (`Term.toPath`), so the new leaf is the principal leaf's body
instantiated there (`docs/v14-plan.md` §7.2p, Stage A).  B and 5 off throughout.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Instances, weakened -/

theorem WFF.inst_congr' {Γ : Ctx} {T T' : Ty} (e : T = T') {hT : Γ.toView.WfTy T}
    {hT' : Γ.toView.WfTy T'} {φ : WFF σ (Γ.bind T hT)} {φ' : WFF σ (Γ.bind T' hT')}
    {t : Term σ Γ.toView T} {t' : Term σ Γ.toView T'} (hφ : HEq φ φ') (ht : HEq t t') :
    φ.inst t = φ'.inst t' := by
  subst e; cases hφ; cases ht; rfl

theorem Ctx.Inc.wfTyMv {P Γ' : Ctx} (hi : P.Inc Γ') {T : Ty} (hT : P.toView.WfTy T) :
    Γ'.toView.WfTy (T.move (fun p => p) (fun r => r.name)) := by
  have := hT.move hi.moves.view.tree P.good Γ'.good P.here
  rw [← hi.moves.view.focus] at this
  exact this

/-- ⭐**An instance, weakened**: the body weakened, at the term weakened. -/
theorem WFF.wk_inst_heq {P Γ' : Ctx} (hi : P.Inc Γ') {T : Ty} {hTy : P.toView.WfTy T}
    {hT : Γ'.toView.WfTy T} {φy : WFF σ (P.bind T hTy)} {φ : WFF σ (Γ'.bind T hT)}
    (hφ : HEq (φy.move (hi.moves.bind T hTy (hi.wfTyMv hTy))) φ) {t' : Term σ P.toView T}
    {t : Term σ Γ'.toView T} (ht : HEq (Term.move hi.moves.view t') t) :
    (φy.inst t').wk hi = φ.inst t :=
  (WFF.move_inst hi.moves (hi.wfTyMv hTy) φy t').trans (WFF.inst_congr' (Ty.move_id T) hφ ht)

theorem WFF.wk_inst_all {P Γ' : Ctx} (hi : P.Inc Γ') {T : Ty} {hTy : P.toView.WfTy T}
    {hT : Γ'.toView.WfTy T} {φy : WFF σ (P.bind T hTy)} {φ : WFF σ (Γ'.bind T hT)}
    (eA : (WFF.all T hTy φy).wk hi = .all T hT φ) {t' : Term σ P.toView T}
    {t : Term σ Γ'.toView T} (ht : HEq (Term.move hi.moves.view t') t) :
    (φy.inst t').wk hi = φ.inst t := by
  have e' : WFF.all (T.move (fun p => p) (fun r => r.name)) (hi.wfTyMv hTy)
      (φy.move (hi.moves.bind T hTy (hi.wfTyMv hTy))) = .all T hT φ := eA
  injection e' with _ _ hφ
  exact WFF.wk_inst_heq hi hφ ht

theorem WFF.wk_inst_ex {P Γ' : Ctx} (hi : P.Inc Γ') {T : Ty} {hTy : P.toView.WfTy T}
    {hT : Γ'.toView.WfTy T} {φy : WFF σ (P.bind T hTy)} {φ : WFF σ (Γ'.bind T hT)}
    (eA : (WFF.ex T hTy φy).wk hi = .ex T hT φ) {t' : Term σ P.toView T}
    {t : Term σ Γ'.toView T} (ht : HEq (Term.move hi.moves.view t') t) :
    (φy.inst t').wk hi = φ.inst t := by
  have e' : WFF.ex (T.move (fun p => p) (fun r => r.name)) (hi.wfTyMv hTy)
      (φy.move (hi.moves.bind T hTy (hi.wfTyMv hTy))) = .ex T hT φ := eA
  injection e' with _ _ hφ
  exact WFF.wk_inst_heq hi hφ ht

theorem WFF.Stk.inst {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)}
    (hs : φ.Stk) (t : Term σ Γ.toView T) : (φ.inst t).Stk :=
  WFF.Stk.subst _ φ hs

theorem WFF.Stk.of_atom {Γ : Ctx} {φ : WFF σ Γ} (h : φ.IsAtom) : φ.Stk := by
  cases φ <;> trivial

/-- A leaf of a hypothesis read on the tree. -/
theorem Emb.of_reads {C P Γ' : Ctx} {y : WFF σ P} {v : WFF σ Γ'} {x : Hyp σ}
    (r : Hyp.Reads C x ⟨Γ', v⟩) (h : P.Inc Γ') (e : y.wk h = v) : Emb C P y x := by
  obtain ⟨hx, ex⟩ := r
  obtain ⟨Γx, χx⟩ := x
  simp only [Hyp.on, Sigma.mk.inj_iff] at ex
  obtain ⟨rfl, ex⟩ := ex
  obtain rfl := eq_of_heq ex
  exact ⟨hx, h, e⟩

theorem Hyp.Reads.focus {C Γ' : Ctx} {v : WFF σ Γ'} {x : Hyp σ} (r : Hyp.Reads C x ⟨Γ', v⟩) :
    x.1.focus = Γ'.focus :=
  congrArg (fun z : Hyp σ => z.1.focus) r.eq

section Inst

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-! ## `∀L` and `∃R` -/

/-- ⭐⭐**`∀L`**: the new leaf is the `∀`'s leaf's body at the term, strengthened. -/
theorem Claim.allL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {T : Ty}
    {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (h : x ∈ Δ)
    (r : Hyp.Reads C x ⟨Γ, .all T hT φ⟩) (t : Term σ Γ.toView T) (hst : x.2.Stk)
    (hS : C.tree.StkRoots) (ih : Claim ⟨C, ⟨Γ, φ.inst t⟩ :: Δ, Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  obtain ⟨Γx, χ0⟩ := x
  obtain ⟨hx, e0⟩ := r
  simp only [Hyp.on, Sigma.mk.inj_iff] at e0
  obtain ⟨rfl, e0⟩ := e0
  have e1 := eq_of_heq e0
  have hs₀ : (WFF.all T hT φ).Stk := e1 ▸ hst.wk (Ctx.inc_on hx)
  have hzs : Hyp.strip (⟨Γx.on C hx, φ.inst t⟩ : Hyp σ) = ⟨_, φ.inst t⟩ :=
    WFF.strip_of_stk (hs₀.2.inst t)
  have hxs : Hyp.strip (⟨Γx, χ0⟩ : Hyp σ) = ⟨Γx, χ0⟩ := WFF.strip_of_stk hst
  refine Claim.same (p := Γx.focus) hx.has_focus [(⟨Γx.on C hx, φ.inst t⟩ :: Δ, Θ)]
    (fun D hD r hr => by
      obtain rfl := List.mem_singleton.mp hD
      exact Hyps.at_cons_ne _ _ (by rw [hzs]; exact fun e => hr e.symm))
    (fun D hD _ _ => by obtain rfl := List.mem_singleton.mp hD; rfl) ?_
    (fun D hD => by obtain rfl := List.mem_singleton.mp hD; exact ih)
  intro P ls rs bs hf hP hl hls hrs
  have hls' : List.Forall₂ (Emb C P) ls (Hyps.at Δ (Hyp.strip ⟨Γx, χ0⟩).1.focus) := by
    rw [hxs]; exact hls
  obtain ⟨y, hy, hE⟩ := leaf_of h hls'
  rw [hxs] at hE
  obtain ⟨_, hi, e2⟩ := hE
  have eA : y.wk hi = WFF.all T hT φ := e2.trans e1
  obtain ⟨hTy, φy, rfl⟩ := WFF.wk_eq_all eA
  have hl' : P.tree.at P.focus = C.tree.at P.focus := by rw [hf]; exact hl
  obtain ⟨t', ht'⟩ := Term.toPath (Γ := Γx.on C hx) hB h5 hP hl' rfl rfl hS hi hs₀.1 t
  have hz : Emb C P (φy.inst t') ⟨Γx.on C hx, φ.inst t⟩ :=
    Emb.of_wk (Ctx.on_in _ _ hx) hi (WFF.wk_inst_all hi eA ht')
  refine ⟨[([φy.inst t'], [])], .cons ⟨?_, hrs⟩ .nil, fun B _ hc hpr => ?_⟩
  · rw [Hyps.at_cons_of _ _ (by rw [hzs]; rfl), hzs]
    exact .cons hz hls
  · refine LinPr.imp_elim (hpr _ List.mem_cons_self) (LinPr.conj_app hc fun z hz => ?_)
    obtain rfl := List.mem_singleton.mp hz
    exact LinPr.all_elim t' (LinPr.conj_elim hc hy)

/-- ⭐⭐**`∃R`**: the new leaf is the `∃`'s leaf's body at the term, strengthened. -/
theorem Claim.exR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {T : Ty}
    {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (h : x ∈ Θ)
    (r : Hyp.Reads C x ⟨Γ, .ex T hT φ⟩) (t : Term σ Γ.toView T) (hst : x.2.Stk)
    (hS : C.tree.StkRoots) (ih : Claim ⟨C, Δ, ⟨Γ, φ.inst t⟩ :: Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  obtain ⟨Γx, χ0⟩ := x
  obtain ⟨hx, e0⟩ := r
  simp only [Hyp.on, Sigma.mk.inj_iff] at e0
  obtain ⟨rfl, e0⟩ := e0
  have e1 := eq_of_heq e0
  have hs₀ : (WFF.ex T hT φ).Stk := e1 ▸ hst.wk (Ctx.inc_on hx)
  have hzs : Hyp.strip (⟨Γx.on C hx, φ.inst t⟩ : Hyp σ) = ⟨_, φ.inst t⟩ :=
    WFF.strip_of_stk (hs₀.2.inst t)
  have hxs : Hyp.strip (⟨Γx, χ0⟩ : Hyp σ) = ⟨Γx, χ0⟩ := WFF.strip_of_stk hst
  refine Claim.same (p := Γx.focus) hx.has_focus [(Δ, ⟨Γx.on C hx, φ.inst t⟩ :: Θ)]
    (fun D hD _ _ => by obtain rfl := List.mem_singleton.mp hD; rfl)
    (fun D hD r hr => by
      obtain rfl := List.mem_singleton.mp hD
      exact Hyps.at_cons_ne _ _ (by rw [hzs]; exact fun e => hr e.symm)) ?_
    (fun D hD => by obtain rfl := List.mem_singleton.mp hD; exact ih)
  intro P ls rs bs hf hP hl hls hrs
  have hrs' : List.Forall₂ (Emb C P) rs (Hyps.at Θ (Hyp.strip ⟨Γx, χ0⟩).1.focus) := by
    rw [hxs]; exact hrs
  obtain ⟨y, hy, hE⟩ := leaf_of h hrs'
  rw [hxs] at hE
  obtain ⟨_, hi, e2⟩ := hE
  have eA : y.wk hi = WFF.ex T hT φ := e2.trans e1
  obtain ⟨hTy, φy, rfl⟩ := WFF.wk_eq_ex eA
  have hl' : P.tree.at P.focus = C.tree.at P.focus := by rw [hf]; exact hl
  obtain ⟨t', ht'⟩ := Term.toPath (Γ := Γx.on C hx) hB h5 hP hl' rfl rfl hS hi hs₀.1 t
  have hz : Emb C P (φy.inst t') ⟨Γx.on C hx, φ.inst t⟩ :=
    Emb.of_wk (Ctx.on_in _ _ hx) hi (WFF.wk_inst_ex hi eA ht')
  refine ⟨[([], [φy.inst t'])], .cons ⟨hls, ?_⟩ .nil, fun B hin hc hpr => ?_⟩
  · rw [Hyps.at_cons_of _ _ (by rw [hzs]; rfl), hzs]
    exact .cons hz hrs
  · refine LinPr.disj_app (R := [φy.inst t']) hin
      (LinPr.imp_elim (hpr _ List.mem_cons_self) hc) fun b hb => ?_
    obtain rfl := List.mem_singleton.mp hb
    exact LinPr.disj_intro (List.mem_append_left _ hy)
      (LinPr.ex_intro t' (LinPr.hyp hc.lin List.mem_cons_self))

/-! ## Reflexivity and replacement -/

/-- ⭐**Reflexivity**: the new leaf is the term, strengthened, equal to itself. -/
theorem Claim.refl {C Γ : Ctx} {Δ Θ : List (Hyp σ)} (hx : Γ.In C)
    (t : Term σ (Γ.on C hx).toView .base) (hS : C.tree.StkRoots)
    (ih : Claim ⟨C, ⟨Γ.on C hx, .eq t t⟩ :: Δ, Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  refine Claim.same (p := Γ.focus) hx.has_focus [(⟨Γ.on C hx, .eq t t⟩ :: Δ, Θ)]
    (fun D hD r hr => by
      obtain rfl := List.mem_singleton.mp hD
      exact Hyps.at_cons_ne _ _ (fun e => hr e.symm))
    (fun D hD _ _ => by obtain rfl := List.mem_singleton.mp hD; rfl) ?_
    (fun D hD => by obtain rfl := List.mem_singleton.mp hD; exact ih)
  intro P ls rs bs hf hP hl hls hrs
  have hl' : P.tree.at P.focus = C.tree.at P.focus := by rw [hf]; exact hl
  have hi : P.Inc (Γ.on C hx) := hP.inc hl' rfl hf.symm
  obtain ⟨t', ht'⟩ := Term.toPath (Γ := Γ.on C hx) hB h5 hP hl' rfl rfl hS hi .base t
  have hz : Emb C P (.eq t' t') ⟨Γ.on C hx, .eq t t⟩ :=
    Emb.of_wk (Ctx.on_in _ _ hx) hi (by
      change WFF.eq (Term.move hi.moves.view t') (Term.move hi.moves.view t') = _
      rw [eq_of_heq ht'])
  refine ⟨[([.eq t' t'], [])], .cons ⟨?_, hrs⟩ .nil, fun B _ hc hpr => ?_⟩
  · rw [Hyps.at_cons_of (q := Γ.focus) _ _ rfl]
    exact .cons hz hls
  · refine LinPr.imp_elim (hpr _ List.mem_cons_self) (LinPr.conj_app hc fun z hz => ?_)
    obtain rfl := List.mem_singleton.mp hz
    exact LinPr.eq_intro hc.lin t'

/-- ⭐**Replacement**: the atom's body strengthens to the packed context's binder, the terms to
    the packed context; the new leaf is the body at the second term. -/
theorem Claim.repl {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ : WFF σ (Γ.bind .base Tree.WfTy.base)}
    (hφ : φ.IsAtom) (s t : Term σ Γ.toView .base) {e a : Hyp σ} (he : e ∈ Δ) (ha : a ∈ Δ)
    (re : Hyp.Reads C e ⟨Γ, .eq s t⟩) (ra : Hyp.Reads C a ⟨Γ, φ.inst s⟩) (hste : e.2.Stk)
    (hsta : a.2.Stk) (hS : C.tree.StkRoots) (ih : Claim ⟨C, ⟨Γ, φ.inst t⟩ :: Δ, Θ⟩) :
    Claim ⟨C, Δ, Θ⟩ := by
  obtain ⟨Γe, χe⟩ := e
  obtain ⟨hxe, ee⟩ := re
  simp only [Hyp.on, Sigma.mk.inj_iff] at ee
  obtain ⟨rfl, ee⟩ := ee
  have ee1 := eq_of_heq ee
  have hst' : (φ.inst t).Stk := (WFF.Stk.of_atom hφ).inst t
  have hzs : Hyp.strip (⟨Γe.on C hxe, φ.inst t⟩ : Hyp σ) = ⟨_, φ.inst t⟩ :=
    WFF.strip_of_stk hst'
  have hes : Hyp.strip (⟨Γe, χe⟩ : Hyp σ) = ⟨Γe, χe⟩ := WFF.strip_of_stk hste
  have has : a.strip = a := WFF.strip_of_stk hsta
  have haf : a.1.focus = Γe.focus := ra.focus
  refine Claim.same (p := Γe.focus) hxe.has_focus [(⟨Γe.on C hxe, φ.inst t⟩ :: Δ, Θ)]
    (fun D hD r hr => by
      obtain rfl := List.mem_singleton.mp hD
      exact Hyps.at_cons_ne _ _ (by rw [hzs]; exact fun e => hr e.symm))
    (fun D hD _ _ => by obtain rfl := List.mem_singleton.mp hD; rfl) ?_
    (fun D hD => by obtain rfl := List.mem_singleton.mp hD; exact ih)
  intro P ls rs bs hf hP hl hls hrs
  have hl' : P.tree.at P.focus = C.tree.at P.focus := by rw [hf]; exact hl
  have hi : P.Inc (Γe.on C hxe) := hP.inc hl' rfl hf.symm
  -- the terms
  obtain ⟨s', hs'⟩ := Term.toPath (Γ := Γe.on C hxe) hB h5 hP hl' rfl rfl hS hi .base s
  obtain ⟨t', ht'⟩ := Term.toPath (Γ := Γe.on C hxe) hB h5 hP hl' rfl rfl hS hi .base t
  -- the body, at the bound contexts
  have hsdP : P.sd = (Γe.on C hxe).sd := hP.sd
  have hPb : PathOK ((Γe.on C hxe).bind .base Tree.WfTy.base) (P.bind .base Tree.WfTy.base) :=
    hP.grow (f := Layer.bindF C.sd .base)
      (by change P.tree.modify (Layer.bindF P.sd .base) P.focus = _; rw [hP.sd])
      (by change C.tree.modify (Layer.bindF C.sd .base) Γe.focus = _; rw [hf]) rfl
      (by rw [Ctx.sd_bind, Ctx.sd_bind, hsdP])
  have hlb : (P.bind .base Tree.WfTy.base).tree.at (P.bind .base Tree.WfTy.base).focus =
      ((Γe.on C hxe).bind .base Tree.WfTy.base).tree.at
        (P.bind .base Tree.WfTy.base).focus := by
    change (P.tree.modify (Layer.bindF P.sd .base) P.focus).at P.focus =
      (C.tree.modify (Layer.bindF C.sd .base) Γe.focus).at P.focus
    rw [Tree.at_modify, Tree.at_modify, if_pos rfl, if_pos hf, hl', hf, hP.sd]
  have hib : (P.bind .base Tree.WfTy.base).Inc ((Γe.on C hxe).bind .base Tree.WfTy.base) :=
    hPb.inc hlb rfl hf.symm
  have hSb : ((Γe.on C hxe).bind .base Tree.WfTy.base).tree.StkRoots :=
    hS.bindF .base _
  obtain ⟨φP, eφP⟩ := WFF.toPath hB h5 hPb hlb rfl rfl hib φ
    (WFF.within_of hB h5 φ (WFF.Stk.of_atom hφ) hSb (offPath_region _ _)
      (not_offPath (by change Γe.focus <:+ P.focus; rw [hf])))
  have hφP : HEq (φP.move (hi.moves.bind .base Tree.WfTy.base (hi.wfTyMv Tree.WfTy.base))) φ :=
    (WFF.move_heq_of _ _ rfl (fun _ _ => rfl) (fun _ _ => rfl) φP).trans (heq_of_eq eφP)
  -- the leaves
  have hls' : List.Forall₂ (Emb C P) ls (Hyps.at Δ (Hyp.strip ⟨Γe, χe⟩).1.focus) := by
    rw [hes]; exact hls
  obtain ⟨ye, hye, hEe⟩ := leaf_of he hls'
  rw [hes] at hEe
  have hle : Emb C P (.eq s' t') ⟨Γe, χe⟩ := ⟨hxe, hi, by
    change WFF.eq (Term.move hi.moves.view s') (Term.move hi.moves.view t') = _
    rw [ee1, eq_of_heq hs', eq_of_heq ht']⟩
  obtain rfl := Emb.inj_stk hB h5 hEe hle hste hP hl' hS
  have hlsa : List.Forall₂ (Emb C P) ls (Hyps.at Δ a.strip.1.focus) := by
    rw [has, haf]; exact hls
  obtain ⟨ya, hya, hEa⟩ := leaf_of ha hlsa
  rw [has] at hEa
  have hla : Emb C P (φP.inst s') a := Emb.of_reads ra hi (WFF.wk_inst_heq hi hφP hs')
  obtain rfl := Emb.inj_stk hB h5 hEa hla hsta hP hl' hS
  have hz : Emb C P (φP.inst t') ⟨Γe.on C hxe, φ.inst t⟩ :=
    Emb.of_wk (Ctx.on_in _ _ hxe) hi (WFF.wk_inst_heq hi hφP ht')
  refine ⟨[([φP.inst t'], [])], .cons ⟨?_, hrs⟩ .nil, fun B _ hc hpr => ?_⟩
  · rw [Hyps.at_cons_of _ _ (by rw [hzs]; rfl), hzs]
    exact .cons hz hls
  · refine LinPr.imp_elim (hpr _ List.mem_cons_self) (LinPr.conj_app hc fun z hz => ?_)
    obtain rfl := List.mem_singleton.mp hz
    exact LinPr.eq_elim s' t' (LinPr.conj_elim hc hye) (LinPr.conj_elim hc hya)

end Inst

end V14
