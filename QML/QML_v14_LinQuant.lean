import QML.QML_v14_LinGrow

/-!
# QML v14 — linear trees: the rules that grow a layer

`∀R` and `∃L` add an entry at the rule's place, `◇⁰L` and `◇⁰R` an opening.  The premise's
packing at a packed context `P` there is the conclusion's body stage with one more stage in
front (`∀` or `□⁰`), its leaves and boxes weakened to the grown context (`Packs.grow`) and the
rule's new leaf added (`docs/v14-plan.md` §7.2p, Stage A).

* ⭐`Claim.grow`: the step for a premise whose tree grows a layer at the rule's place.
* `Packs.body_grown`: the grown body packs the premise; `LinPr.grown`: from it, under the
  negated conclusion, the new right formulas.
* ⭐`Claim.allR`, `Claim.exL`, `Claim.opnL`, `Claim.opnR`.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Weakened binders, inverted -/

theorem WFF.wk_eq_all {Γ Γ' : Ctx} {h : Γ.Inc Γ'} {y : WFF σ Γ} {T : Ty}
    {hT : Γ'.toView.WfTy T} {φ : WFF σ (Γ'.bind T hT)} (e : y.wk h = .all T hT φ) :
    ∃ (hT' : Γ.toView.WfTy T) (φ' : WFF σ (Γ.bind T hT')), y = .all T hT' φ' := by
  cases y <;> try (cases e; done)
  case all T' hT' φ' =>
    injection e with _ e₁ _
    rw [Ty.move_id] at e₁
    subst e₁
    exact ⟨hT', φ', rfl⟩

theorem WFF.wk_eq_ex {Γ Γ' : Ctx} {h : Γ.Inc Γ'} {y : WFF σ Γ} {T : Ty}
    {hT : Γ'.toView.WfTy T} {φ : WFF σ (Γ'.bind T hT)} (e : y.wk h = .ex T hT φ) :
    ∃ (hT' : Γ.toView.WfTy T) (φ' : WFF σ (Γ.bind T hT')), y = .ex T hT' φ' := by
  cases y <;> try (cases e; done)
  case ex T' hT' φ' =>
    injection e with _ e₁ _
    rw [Ty.move_id] at e₁
    subst e₁
    exact ⟨hT', φ', rfl⟩

theorem WFF.wk_eq_opn {Γ Γ' : Ctx} {h : Γ.Inc Γ'} {w : WFF σ Γ} {y : Addr}
    {hy : ∃ X, Γ'.tree.Wit y X} {φ : WFF σ (Γ'.openW y hy)} (e : w.wk h = .opn y hy φ) :
    ∃ (hy' : ∃ X, Γ.tree.Wit y X) (φ' : WFF σ (Γ.openW y hy')), w = .opn y hy' φ' ∧
      φ'.wk (h.openW y hy' hy) = φ := by
  cases w <;> try (cases e; done)
  case opn y' hy' φ' =>
    have e' := e
    injection e with _ e₁ _
    rw [Addr.move_id] at e₁
    subst e₁
    refine ⟨hy', φ', rfl, ?_⟩
    rw [WFF.wk_opn h hy' hy] at e'
    injection e'

/-- ⭐**Weakening through `∃`**, the layers at the focus the same (as `WFF.wk_all`). -/
theorem WFF.wk_ex {Γ Γ' : Ctx} (h : Γ.Inc Γ') (e : Γ'.tree.at Γ'.focus = Γ.tree.at Γ.focus)
    {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT)) :
    ∃ (hT' : Γ'.toView.WfTy T) (χ : WFF σ (Γ'.bind T hT')),
      (WFF.ex T hT φ).wk h = .ex T hT' χ ∧
      ∀ h₂ : (Γ.addEntry T hT).Inc (Γ'.addEntry T hT'), φ.instFresh.wk h₂ = χ.instFresh := by
  have hT₀ : Γ'.toView.WfTy (T.move (fun p => p) (fun r => r.name)) := by
    have := hT.move h.moves.view.tree Γ.good Γ'.good Γ.here
    rw [← h.moves.view.focus] at this
    exact this
  have key : ∀ (T' : Ty) (eT : T.move (fun p => p) (fun r => r.name) = T')
      (hT' : Γ'.toView.WfTy T'), ∃ χ : WFF σ (Γ'.bind T' hT'),
        HEq ((WFF.ex T hT φ).wk h) (WFF.ex T' hT' χ) ∧
        ∀ h₂ : (Γ.addEntry T hT).Inc (Γ'.addEntry T' hT'),
          HEq (φ.instFresh.wk h₂) χ.instFresh := by
    intro T' eT hT'
    subst eT
    refine ⟨φ.move (h.moves.bind T hT hT'), HEq.rfl, fun h₂ => ?_⟩
    rw [← WFF.move_instFresh h.moves hT' φ]
    refine WFF.move_heq_of _ _ rfl (fun _ _ => rfl) (fun r _ => ?_) _
    unfold Ctx.freshNames
    split_ifs with hr
    · subst hr
      change Name.free Γ.nextEntry = Name.free Γ'.nextEntry
      rw [Ctx.nextEntry_eq e]
    · rfl
  have hT' : Γ'.toView.WfTy T := Ty.move_id T ▸ hT₀
  obtain ⟨χ, h₁, h₂⟩ := key T (Ty.move_id T) hT'
  exact ⟨hT', χ, eq_of_heq h₁, fun h' => eq_of_heq (h₂ h')⟩

/-! ## The step -/

/-- ⭐⭐**A step growing a layer**: the premise's tree is the conclusion's with the layer at `p`
    grown, its hypotheses the conclusion's off `p`; at each body at `p`, a packing of the
    premise at the same packed context, and a step from it to the conclusion's body. -/
theorem Claim.grow {S S' : Sq σ} {p : Pos} (hp : S.C.tree.Has p) {f : Layer → Layer}
    (hfl : ∀ ℓ : Layer, ℓ.Le (f ℓ)) (hT : S'.C.tree = S.C.tree.modify f p) (hsd : S.C.sd = S'.C.sd)
    (hΔ : ∀ r, r ≠ p → Hyps.at S'.Δ r = Hyps.at S.Δ r)
    (hΘ : ∀ r, r ≠ p → Hyps.at S'.Θ r = Hyps.at S.Θ r)
    (key : ∀ (P : Ctx) (ls rs bs : List (WFF σ P)), P.focus = p → PathOK S.C P →
      P.tree.at P.focus = S.C.tree.at P.focus → List.Forall₂ (Emb S.C P) ls (Hyps.at S.Δ p) →
      List.Forall₂ (Emb S.C P) rs (Hyps.at S.Θ p) → S.Boxes P (S.C.tree.kids p) bs →
      ∃ φ' : WFF σ P, S'.Packs P φ' ∧
        ∀ B : List (Hyp σ), HypsIn B P → AncOK S.C S.Δ B P → LinPr P B (WFF.conj ls) →
          LinPr P B φ' → LinPr P B (WFF.disj (rs ++ bs)))
    (ih : Claim S') : Claim S := by
  have hin : S.C.In S'.C := ⟨by rw [hT]; exact Tree.le_modify fun ℓ _ => hfl ℓ, hsd⟩
  have hnp : ∀ r, ¬ p <:+ r → r ≠ p := fun r hr e => hr (e ▸ List.suffix_refl _)
  refine Claim.step (Ss := [S']) hp (fun S'' hS'' => ?_) ?_ fun S'' hS'' => ?_
  · obtain rfl := List.mem_singleton.mp hS''
    exact ⟨hin, fun r hr => by rw [hT, Tree.at_modify, if_neg (hnp r hr)],
      fun r _ => by rw [hT, Tree.kids_modify],
      fun r hr => hΔ r (hnp r hr), fun r hr => hΘ r (hnp r hr)⟩
  · intro P ls rs bs hf hP hl hls hrs hbs
    obtain ⟨φ', hφ', hpr⟩ := key P ls rs bs hf hP (by rw [hf]; exact hl) hls hrs hbs
    refine ⟨[φ'], .cons hφ' .nil, fun H hinH hA => ?_⟩
    have hB : HypsIn (⟨P, WFF.conj ls⟩ :: (LinPr.here P [φ'] ++ H)) P :=
      (LinPr.hypsIn_here hinH).cons (Ctx.In.refl P)
    exact LinPr.imp_intro (hpr _ hB (hA.mono (Tree.Le.refl _) rfl rfl fun x hx =>
      List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      (LinPr.hyp hP.lin List.mem_cons_self)
      (LinPr.hyp hP.lin (List.mem_cons_of_mem _ List.mem_cons_self)))
  · obtain rfl := List.mem_singleton.mp hS''
    exact ih

/-! ## The grown body -/

theorem PathOK.grow {C C' P P' : Ctx} (h : PathOK C P) {f : Layer → Layer}
    (hP : P'.tree = P.tree.modify f P.focus) (hT : C'.tree = C.tree.modify f P.focus)
    (hf : P'.focus = P.focus) (hsd : P'.sd = C'.sd) : PathOK C' P' := by
  refine ⟨hP ▸ h.lin.modify _ _, hf ▸ hP ▸ h.top.modify _ _, fun q hq hne => ?_, hsd⟩
  have hne' : q ≠ P.focus := hf ▸ hne
  rw [hP, hT, Tree.at_modify, Tree.at_modify, if_neg hne', if_neg hne']
  exact h.agree q (Tree.has_modify_iff.mp (hP ▸ hq)) hne'

/-- ⭐**The grown body packs the premise**: the conclusion's leaves and boxes weakened, the new
    leaves in front. -/
theorem Packs.body_grown {S S' : Sq σ} {P P' : Ctx} (hi : P.Inc P') (hP' : PathOK S'.C P')
    (hl' : P'.tree.at P'.focus = S'.C.tree.at P'.focus)
    (hhas : ∀ q, P'.tree.Has q → P.tree.Has q) (hC : S.C.In S'.C)
    (hk : S'.C.tree.kids P.focus = S.C.tree.kids P.focus)
    (hA : ∀ b ∈ S.C.tree.kids P.focus, SeqAgree S.C S'.C S.Δ S.Θ S'.Δ S'.Θ (b :: P.focus))
    {ls rs bs : List (WFF σ P)} (hls : List.Forall₂ (Emb S.C P) ls (Hyps.at S.Δ P.focus))
    (hrs : List.Forall₂ (Emb S.C P) rs (Hyps.at S.Θ P.focus))
    (hbs : S.Boxes P (S.C.tree.kids P.focus) bs) {DL DR : List (Hyp σ)}
    {L R : List (WFF σ P')} (hL : List.Forall₂ (Emb S'.C P') L DL)
    (hR : List.Forall₂ (Emb S'.C P') R DR)
    (eΔ : Hyps.at S'.Δ P.focus = DL ++ Hyps.at S.Δ P.focus)
    (eΘ : Hyps.at S'.Θ P.focus = DR ++ Hyps.at S.Θ P.focus) :
    S'.Packs P' ((WFF.conj (L ++ ls.map (·.wk hi))).imp
      (WFF.disj ((R ++ rs.map (·.wk hi)) ++ bs.map (·.wk hi)))) := by
  have hle := hP'.le hl'
  refine .body hl' ?_ ?_ ?_
  · rw [hi.focus, eΔ]
    exact List.rel_append hL
      (List.forall₂_map_left_iff.mpr (hls.imp fun _ _ h => h.grow hi hC hle))
  · rw [hi.focus, eΘ]
    exact List.rel_append hR
      (List.forall₂_map_left_iff.mpr (hrs.imp fun _ _ h => h.grow hi hC hle))
  · rw [hi.focus, hk]
    exact Boxes.grow hbs hi hP' hl' hhas hA

/-- ⭐**The grown body, used**: under the negated conclusion, with the new left formulas, the
    premise's body gives one of its new right formulas. -/
theorem LinPr.grown {P P' : Ctx} (ι : P.Inc P') {B : List (Hyp σ)} (hin : HypsIn B P')
    {ls rs bs : List (WFF σ P)} {L R : List (WFF σ P')}
    (hprem : LinPr P' B ((WFF.conj (L ++ ls.map (·.wk ι))).imp
      (WFF.disj ((R ++ rs.map (·.wk ι)) ++ bs.map (·.wk ι)))))
    (hls : LinPr P' B ((WFF.conj ls).wk ι)) (hL : ∀ a ∈ L, LinPr P' B a)
    (hneg : LinPr P' B ((WFF.disj (rs ++ bs)).wk ι).neg) : LinPr P' B (WFF.disj R) := by
  have hL' := hprem.lin
  have hc : LinPr P' B (WFF.conj (L ++ ls.map (·.wk ι))) := by
    refine LinPr.conj_intro hL' _ fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact hL a ha
    · exact LinPr.conj_elim (hls.cast (WFF.wk_conj ι ls)) ha
  refine LinPr.disj_elim hin (LinPr.imp_elim hprem hc) fun δ hδ => ?_
  have hδ' : LinPr P' (⟨P', δ⟩ :: B) δ := LinPr.hyp hL' List.mem_cons_self
  have hout : δ ∈ (rs ++ bs).map (·.wk ι) → LinPr P' (⟨P', δ⟩ :: B) (WFF.disj R) := fun hm => by
    refine LinPr.bot_elim rfl _ (LinPr.imp_elim (LinPr.cons hin hneg) ?_)
    rw [WFF.wk_disj]
    exact LinPr.disj_intro hm hδ'
  rcases List.mem_append.mp hδ with hδ | hδ
  · rcases List.mem_append.mp hδ with hδ | hδ
    · exact LinPr.disj_intro hδ hδ'
    · exact hout (by rw [List.map_append]; exact List.mem_append_left _ hδ)
  · exact hout (by rw [List.map_append]; exact List.mem_append_right _ hδ)

/-! ## `∀R` -/

/-- ⭐⭐**`∀R`**: the premise's packing is the grown body under a `∀`; instantiated at the
    fresh entry, it gives the `∀`'s leaf at the fresh entry. -/
theorem Claim.allR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {T : Ty}
    {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (h : x ∈ Θ)
    (r : Hyp.Reads C x ⟨Γ, .all T hT φ⟩) (hst : x.2.Stk)
    (ih : Claim ⟨Γ.addEntry T hT, Δ, ⟨_, φ.instEta⟩ :: Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  obtain ⟨Γx, χ0⟩ := x
  obtain ⟨hx, e0⟩ := r
  simp only [Hyp.on, Sigma.mk.inj_iff] at e0
  obtain ⟨rfl, e0⟩ := e0
  have e1 := eq_of_heq e0
  have hφs : φ.Stk := ((e1 ▸ hst.wk (Ctx.inc_on hx)) : (WFF.all T hT φ).Stk).2
  have hzs : Hyp.strip (⟨(Γx.on C hx).addEntry T hT, φ.instEta⟩ : Hyp σ) =
      ⟨_, φ.instEta⟩ := by
    rw [WFF.instEta_eq_instFresh]; exact WFF.strip_of_stk hφs.instFresh
  have hxs : Hyp.strip (⟨Γx, χ0⟩ : Hyp σ) = ⟨Γx, χ0⟩ := WFF.strip_of_stk hst
  have hsd : C.sd = ((Γx.on C hx).addEntry T hT).sd := ((Γx.on C hx).inc_addEntry T hT).sd
  refine Claim.grow (S' := ⟨(Γx.on C hx).addEntry T hT, Δ, _⟩) hx.has_focus
    (f := Layer.addE T) (Layer.le_addE T) rfl hsd (fun _ _ => rfl)
    (fun r hr => Hyps.at_cons_ne _ _ (by rw [hzs]; exact fun e => hr e.symm)) ?_ ih
  intro P ls rs bs hf hP hl hls hrs hbs
  -- the `∀`'s leaf
  have hrs' : List.Forall₂ (Emb C P) rs (Hyps.at Θ (Hyp.strip ⟨Γx, χ0⟩).1.focus) := by
    rw [hxs]; exact hrs
  obtain ⟨y, hy, hE⟩ := leaf_of h hrs'
  rw [hxs] at hE
  obtain ⟨_, hi, e2⟩ := hE
  have eA : y.wk hi = WFF.all T hT φ := e2.trans e1
  obtain ⟨hTy, φy, rfl⟩ := WFF.wk_eq_all eA
  have hlay : (Γx.on C hx).tree.at (Γx.on C hx).focus = P.tree.at P.focus := by
    change C.tree.at Γx.focus = _
    rw [hl, hf]
  obtain ⟨hT', χ, eχ, efr⟩ := WFF.wk_all hi hlay φy
  have eχφ : HEq χ φ := by
    have := eχ.symm.trans eA
    injection this with _ _ h'
    exact heq_of_eq h'
  -- the grown packed context and the new leaf
  have ι := P.inc_addEntry T hTy
  have h₂ : (P.addEntry T hTy).Inc ((Γx.on C hx).addEntry T hT) := hi.addEntry hlay T hTy hT
  have hz : Emb ((Γx.on C hx).addEntry T hT) (P.addEntry T hTy) φy.instFresh
      ⟨_, φ.instEta⟩ := by
    refine Emb.of_wk (Ctx.In.refl _) h₂ ?_
    rw [efr h₂, WFF.instEta_eq_instFresh]
    cases eχφ
    rfl
  have hC : C.In ((Γx.on C hx).addEntry T hT) :=
    ⟨Tree.le_modify fun ℓ _ => Layer.le_addE T ℓ, hsd⟩
  have hP' : PathOK ((Γx.on C hx).addEntry T hT) (P.addEntry T hTy) :=
    hP.grow (f := Layer.addE T) rfl (by rw [hf]; rfl) rfl
      (ι.sd.symm.trans (hP.sd.trans hsd))
  have hl' : (P.addEntry T hTy).tree.at (P.addEntry T hTy).focus =
      ((Γx.on C hx).addEntry T hT).tree.at (P.addEntry T hTy).focus := by
    change (P.tree.modify (Layer.addE T) P.focus).at P.focus =
      (C.tree.modify (Layer.addE T) Γx.focus).at P.focus
    rw [Tree.at_modify, Tree.at_modify, if_pos rfl, if_pos hf, hl, hf]
  have hnp : ∀ b r, b :: P.focus <:+ r → r ≠ Γx.focus := fun b r hr e => by
    have := (e ▸ hr).length_le
    rw [hf] at this
    simp at this
  have hbody := Packs.body_grown (S := ⟨C, Δ, Θ⟩)
    (S' := ⟨(Γx.on C hx).addEntry T hT, Δ, ⟨_, φ.instEta⟩ :: Θ⟩) ι hP' hl'
    (fun q hq => Tree.has_modify_iff.mp hq) hC (Tree.kids_modify _ _ _ _)
    (fun b _ => ⟨hC, fun r hr => by
        change (C.tree.modify _ _).at r = _
        rw [Tree.at_modify, if_neg (show r ≠ (Γx.on C hx).focus from hnp b r hr)],
      fun r _ => Tree.kids_modify _ _ _ _, fun r _ => rfl,
      fun r hr => Hyps.at_cons_ne _ _ (by rw [hzs]; exact fun e => hnp b r hr e.symm)⟩)
    (hf ▸ hls) (hf ▸ hrs) (hf ▸ hbs) (L := []) (DL := []) .nil (.cons hz .nil) rfl
    (by rw [Hyps.at_cons_of _ _ (by rw [hzs]; exact hf.symm), hzs]; rfl)
  obtain ⟨ξ, eξ⟩ := WFF.abstract ((WFF.conj ([] ++ ls.map (·.wk ι))).imp
    (WFF.disj (([φy.instFresh] ++ rs.map (·.wk ι)) ++ bs.map (·.wk ι))))
  refine ⟨.all T hTy ξ, .ent (by rw [eξ]; exact hbody), fun B hin _ hls' hφ' => ?_⟩
  -- the step
  refine LinPr.byCases (WFF.disj (rs ++ bs)) (LinPr.hyp hP.lin List.mem_cons_self) ?_
  have hin₂ : HypsIn (⟨P, (WFF.disj (rs ++ bs)).neg⟩ :: B) P := hin.cons (Ctx.In.refl P)
  have hL' : (P.addEntry T hTy).tree.Linear := hP.lin.modify _ _
  refine LinPr.disj_intro (List.mem_append_left _ hy) (LinPr.all_intro ?_)
  have hprem := (LinPr.inst_fresh hin₂ (LinPr.cons hin hφ')).cast eξ
  have hd := LinPr.grown ι (hin₂.mono ι.in) hprem
    (LinPr.weakTo hL' ι hin₂ (LinPr.cons hin hls')) (fun a ha => by cases ha)
    (LinPr.ax hL' List.mem_cons_self ι)
  exact LinPr.or_elim hd (LinPr.hyp hL' List.mem_cons_self)
    (LinPr.bot_elim rfl _ (LinPr.hyp hL' List.mem_cons_self))

/-! ## `∃L` -/

/-- ⭐⭐**`∃L`**: as `∀R`, the new leaf on the left; under the negated conclusion the `∃`'s leaf
    is eliminated at the fresh entry. -/
theorem Claim.exL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {T : Ty}
    {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (h : x ∈ Δ)
    (r : Hyp.Reads C x ⟨Γ, .ex T hT φ⟩) (hst : x.2.Stk)
    (ih : Claim ⟨Γ.addEntry T hT, ⟨_, φ.instEta⟩ :: Δ, Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  obtain ⟨Γx, χ0⟩ := x
  obtain ⟨hx, e0⟩ := r
  simp only [Hyp.on, Sigma.mk.inj_iff] at e0
  obtain ⟨rfl, e0⟩ := e0
  have e1 := eq_of_heq e0
  have hφs : φ.Stk := ((e1 ▸ hst.wk (Ctx.inc_on hx)) : (WFF.ex T hT φ).Stk).2
  have hzs : Hyp.strip (⟨(Γx.on C hx).addEntry T hT, φ.instEta⟩ : Hyp σ) =
      ⟨_, φ.instEta⟩ := by
    rw [WFF.instEta_eq_instFresh]; exact WFF.strip_of_stk hφs.instFresh
  have hxs : Hyp.strip (⟨Γx, χ0⟩ : Hyp σ) = ⟨Γx, χ0⟩ := WFF.strip_of_stk hst
  have hsd : C.sd = ((Γx.on C hx).addEntry T hT).sd := ((Γx.on C hx).inc_addEntry T hT).sd
  refine Claim.grow (S' := ⟨(Γx.on C hx).addEntry T hT, _, Θ⟩) hx.has_focus
    (f := Layer.addE T) (Layer.le_addE T) rfl hsd
    (fun r hr => Hyps.at_cons_ne _ _ (by rw [hzs]; exact fun e => hr e.symm))
    (fun _ _ => rfl) ?_ ih
  intro P ls rs bs hf hP hl hls hrs hbs
  -- the `∃`'s leaf
  have hls' : List.Forall₂ (Emb C P) ls (Hyps.at Δ (Hyp.strip ⟨Γx, χ0⟩).1.focus) := by
    rw [hxs]; exact hls
  obtain ⟨y, hy, hE⟩ := leaf_of h hls'
  rw [hxs] at hE
  obtain ⟨_, hi, e2⟩ := hE
  have eA : y.wk hi = WFF.ex T hT φ := e2.trans e1
  obtain ⟨hTy, φy, rfl⟩ := WFF.wk_eq_ex eA
  have hlay : (Γx.on C hx).tree.at (Γx.on C hx).focus = P.tree.at P.focus := by
    change C.tree.at Γx.focus = _
    rw [hl, hf]
  obtain ⟨hT', χ, eχ, efr⟩ := WFF.wk_ex hi hlay φy
  have eχφ : HEq χ φ := by
    have := eχ.symm.trans eA
    injection this with _ _ h'
    exact heq_of_eq h'
  -- the grown packed context and the new leaf
  have ι := P.inc_addEntry T hTy
  have h₂ : (P.addEntry T hTy).Inc ((Γx.on C hx).addEntry T hT) := hi.addEntry hlay T hTy hT
  have hz : Emb ((Γx.on C hx).addEntry T hT) (P.addEntry T hTy) φy.instFresh
      ⟨_, φ.instEta⟩ := by
    refine Emb.of_wk (Ctx.In.refl _) h₂ ?_
    rw [efr h₂, WFF.instEta_eq_instFresh]
    cases eχφ
    rfl
  have hC : C.In ((Γx.on C hx).addEntry T hT) :=
    ⟨Tree.le_modify fun ℓ _ => Layer.le_addE T ℓ, hsd⟩
  have hP' : PathOK ((Γx.on C hx).addEntry T hT) (P.addEntry T hTy) :=
    hP.grow (f := Layer.addE T) rfl (by rw [hf]; rfl) rfl
      (ι.sd.symm.trans (hP.sd.trans hsd))
  have hl' : (P.addEntry T hTy).tree.at (P.addEntry T hTy).focus =
      ((Γx.on C hx).addEntry T hT).tree.at (P.addEntry T hTy).focus := by
    change (P.tree.modify (Layer.addE T) P.focus).at P.focus =
      (C.tree.modify (Layer.addE T) Γx.focus).at P.focus
    rw [Tree.at_modify, Tree.at_modify, if_pos rfl, if_pos hf, hl, hf]
  have hnp : ∀ b r, b :: P.focus <:+ r → r ≠ Γx.focus := fun b r hr e => by
    have := (e ▸ hr).length_le
    rw [hf] at this
    simp at this
  have hbody := Packs.body_grown (S := ⟨C, Δ, Θ⟩)
    (S' := ⟨(Γx.on C hx).addEntry T hT, ⟨_, φ.instEta⟩ :: Δ, Θ⟩) ι hP' hl'
    (fun q hq => Tree.has_modify_iff.mp hq) hC (Tree.kids_modify _ _ _ _)
    (fun b _ => ⟨hC, fun r hr => by
        change (C.tree.modify _ _).at r = _
        rw [Tree.at_modify, if_neg (show r ≠ (Γx.on C hx).focus from hnp b r hr)],
      fun r _ => Tree.kids_modify _ _ _ _,
      fun r hr => Hyps.at_cons_ne _ _ (by rw [hzs]; exact fun e => hnp b r hr e.symm),
      fun r _ => rfl⟩)
    (hf ▸ hls) (hf ▸ hrs) (hf ▸ hbs) (R := []) (DR := []) (.cons hz .nil) .nil
    (by rw [Hyps.at_cons_of _ _ (by rw [hzs]; exact hf.symm), hzs]; rfl) rfl
  obtain ⟨ξ, eξ⟩ := WFF.abstract ((WFF.conj ([φy.instFresh] ++ ls.map (·.wk ι))).imp
    (WFF.disj (([] ++ rs.map (·.wk ι)) ++ bs.map (·.wk ι))))
  refine ⟨.all T hTy ξ, .ent (by rw [eξ]; exact hbody), fun B hin _ hls' hφ' => ?_⟩
  -- the step
  refine LinPr.byCases (WFF.disj (rs ++ bs)) (LinPr.hyp hP.lin List.mem_cons_self) ?_
  have hin₂ : HypsIn (⟨P, (WFF.disj (rs ++ bs)).neg⟩ :: B) P := hin.cons (Ctx.In.refl P)
  have hL' : (P.addEntry T hTy).tree.Linear := hP.lin.modify _ _
  have hin₂' := hin₂.mono ι.in
  have hin₃ := hin₂'.cons (x := ⟨P.addEntry T hTy, φy.instFresh⟩) (Ctx.In.refl _)
  refine LinPr.bot_elim rfl _ (LinPr.ex_elim (LinPr.conj_elim (LinPr.cons hin hls') hy) ?_)
  have hprem := LinPr.cons (x := ⟨P.addEntry T hTy, φy.instFresh⟩) hin₂'
    ((LinPr.inst_fresh hin₂ (LinPr.cons hin hφ')).cast eξ)
  exact LinPr.grown ι hin₃ hprem
    (LinPr.cons (x := ⟨P.addEntry T hTy, φy.instFresh⟩) hin₂'
      (LinPr.weakTo hL' ι hin₂ (LinPr.cons hin hls')))
    (fun a ha => by
      obtain rfl := List.mem_singleton.mp ha
      exact LinPr.hyp hL' List.mem_cons_self)
    (LinPr.ax hL' (List.mem_cons_of_mem _ List.mem_cons_self) ι)

/-! ## `◇⁰` -/

theorem Tree.Opened.of_layer {L L' : Tree} {y : Addr} (h : L.Opened y)
    (e : L'.at y.pos = L.at y.pos) : L'.Opened y := by
  obtain ⟨ℓ, hℓ, hm⟩ := h
  exact ⟨ℓ, e.trans hℓ, hm⟩

/-- ⭐⭐**`◇⁰` on either side**: the premise's packing is the grown body under a `□⁰`; the
    `◇⁰`'s leaf, opened, is the new leaf.  `side = false`: on the left (`◇⁰L`), the leaf is
    eliminated under the negated conclusion; `side = true`: on the right (`◇⁰R`), introduced,
    the content opened already. -/
theorem Claim.opn {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {y : Addr}
    {hy : ∃ X, Γ.tree.Wit y X} {φ : WFF σ (Γ.openW y hy)} (side : Bool)
    (h : x ∈ if side then Θ else Δ) (r : Hyp.Reads C x ⟨Γ, .opn y hy φ⟩) (hst : x.2.Stk)
    (ho : side = true → Γ.tree.Opened y)
    (ih : Claim ⟨Γ.openW y hy, if side then Δ else ⟨_, φ⟩ :: Δ,
      if side then ⟨_, φ⟩ :: Θ else Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  obtain ⟨Γx, χ0⟩ := x
  obtain ⟨hx, e0⟩ := r
  simp only [Hyp.on, Sigma.mk.inj_iff] at e0
  obtain ⟨rfl, e0⟩ := e0
  have e1 := eq_of_heq e0
  have hs₀ : (WFF.opn y hy φ).Stk := e1 ▸ hst.wk (Ctx.inc_on hx)
  have hyf : y.pos = Γx.focus := hs₀.1
  have hzs : Hyp.strip (⟨(Γx.on C hx).openW y hy, φ⟩ : Hyp σ) = ⟨_, φ⟩ :=
    WFF.strip_of_stk hs₀.2
  have hxs : Hyp.strip (⟨Γx, χ0⟩ : Hyp σ) = ⟨Γx, χ0⟩ := WFF.strip_of_stk hst
  have hsd : C.sd = ((Γx.on C hx).openW y hy).sd := ((Γx.on C hx).inc_openW y hy).sd
  have hne : ∀ r, r ≠ Γx.focus → ∀ D : List (Hyp σ),
      Hyps.at (⟨(Γx.on C hx).openW y hy, φ⟩ :: D) r = Hyps.at D r := fun r hr D =>
    Hyps.at_cons_ne _ _ (by rw [hzs]; exact fun e => hr e.symm)
  have hTr : ((Γx.on C hx).openW y hy).tree = C.tree.modify (Layer.openF y) Γx.focus := by
    change C.tree.modify (Layer.openF y) y.pos = _
    rw [hyf]
  refine Claim.grow (S' := ⟨(Γx.on C hx).openW y hy, _, _⟩) hx.has_focus
    (f := Layer.openF y) (Layer.le_openF y) hTr hsd
    (fun r hr => by cases side <;> simp only [if_true, if_false, Bool.false_eq_true, hne r hr])
    (fun r hr => by cases side <;> simp only [if_true, if_false, Bool.false_eq_true, hne r hr])
    ?_ ih
  intro P ls rs bs hf hP hl hls hrs hbs
  -- the `◇⁰`'s leaf
  have hlr : ∃ w ∈ (if side then rs else ls), Emb C P w ⟨Γx, χ0⟩ := by
    cases side
    · have hls' : List.Forall₂ (Emb C P) ls (Hyps.at Δ (Hyp.strip ⟨Γx, χ0⟩).1.focus) := by
        rw [hxs]; exact hls
      obtain ⟨w, hw, hE⟩ := leaf_of h hls'
      rw [hxs] at hE
      exact ⟨w, hw, hE⟩
    · have hrs' : List.Forall₂ (Emb C P) rs (Hyps.at Θ (Hyp.strip ⟨Γx, χ0⟩).1.focus) := by
        rw [hxs]; exact hrs
      obtain ⟨w, hw, hE⟩ := leaf_of h hrs'
      rw [hxs] at hE
      exact ⟨w, hw, hE⟩
  obtain ⟨w, hw, _, hi, e2⟩ := hlr
  have eA : w.wk hi = WFF.opn y hy φ := e2.trans e1
  obtain ⟨hyw, φw, rfl, eφ⟩ := WFF.wk_eq_opn eA
  have hPy : P.focus = y.pos := hf.trans hyf.symm
  -- the grown packed context and the new leaf
  have ι := P.inc_openW y hyw
  have h₂ : (P.openW y hyw).Inc ((Γx.on C hx).openW y hy) := hi.openW y hyw hy
  have hz : Emb ((Γx.on C hx).openW y hy) (P.openW y hyw) φw ⟨_, φ⟩ :=
    Emb.of_wk (Ctx.In.refl _) h₂ eφ
  have hC : C.In ((Γx.on C hx).openW y hy) :=
    ⟨by rw [hTr]; exact Tree.le_modify fun ℓ _ => Layer.le_openF y ℓ, hsd⟩
  have hPt : (P.openW y hyw).tree = P.tree.modify (Layer.openF y) P.focus := by
    change P.tree.modify (Layer.openF y) y.pos = _
    rw [hPy]
  have hP' : PathOK ((Γx.on C hx).openW y hy) (P.openW y hyw) :=
    hP.grow hPt (by rw [hTr, hf]) rfl (ι.sd.symm.trans (hP.sd.trans hsd))
  have hl' : (P.openW y hyw).tree.at (P.openW y hyw).focus =
      ((Γx.on C hx).openW y hy).tree.at (P.openW y hyw).focus := by
    change (P.tree.openW y).at P.focus = (C.tree.openW y).at P.focus
    change (P.tree.modify (Layer.openF y) y.pos).at P.focus =
      (C.tree.modify (Layer.openF y) y.pos).at P.focus
    rw [Tree.at_modify, Tree.at_modify, if_pos hPy, if_pos hPy, ← hPy, hl]
  have hnp : ∀ b r, b :: P.focus <:+ r → r ≠ Γx.focus := fun b r hr e => by
    have := (e ▸ hr).length_le
    rw [hf] at this
    simp at this
  have hA : ∀ b ∈ C.tree.kids P.focus, SeqAgree C ((Γx.on C hx).openW y hy) Δ Θ
      (if side then Δ else ⟨_, φ⟩ :: Δ) (if side then ⟨_, φ⟩ :: Θ else Θ) (b :: P.focus) :=
    fun b _ => ⟨hC, fun r hr => by
        rw [hTr, Tree.at_modify, if_neg (hnp b r hr)],
      fun r _ => by rw [hTr, Tree.kids_modify],
      fun r hr => by
        cases side <;> simp only [if_true, if_false, Bool.false_eq_true, hne r (hnp b r hr)],
      fun r hr => by
        cases side <;> simp only [if_true, if_false, Bool.false_eq_true, hne r (hnp b r hr)]⟩
  have hk : ((Γx.on C hx).openW y hy).tree.kids P.focus = C.tree.kids P.focus := by
    rw [hTr, Tree.kids_modify]
  have eN : ∀ D : List (Hyp σ), Hyps.at (⟨(Γx.on C hx).openW y hy, φ⟩ :: D) P.focus =
      [⟨(Γx.on C hx).openW y hy, φ⟩] ++ Hyps.at D P.focus := fun D => by
    rw [Hyps.at_cons_of _ _ (by rw [hzs]; exact hf.symm), hzs]; rfl
  have hhas : ∀ q, (P.openW y hyw).tree.Has q → P.tree.Has q := fun q hq =>
    Tree.has_modify_iff.mp (hPt ▸ hq)
  have hL' : (P.openW y hyw).tree.Linear := hP.lin.openW y
  cases side
  · -- `◇⁰L`
    have hw' : WFF.opn y hyw φw ∈ ls := hw
    have hbody := Packs.body_grown (S := ⟨C, Δ, Θ⟩)
      (S' := ⟨(Γx.on C hx).openW y hy, ⟨_, φ⟩ :: Δ, Θ⟩) ι hP' hl' hhas hC hk hA
      (hf ▸ hls) (hf ▸ hrs) (hf ▸ hbs) (R := []) (DR := []) (.cons hz .nil) .nil (eN Δ) rfl
    refine ⟨WFF.boxW y hyw _, .opn hPy.symm hbody, fun B hin _ hls' hφ' => ?_⟩
    refine LinPr.byCases (WFF.disj (rs ++ bs)) (LinPr.hyp hP.lin List.mem_cons_self) ?_
    have hin₂ : HypsIn (⟨P, (WFF.disj (rs ++ bs)).neg⟩ :: B) P := hin.cons (Ctx.In.refl P)
    have hin₂' := hin₂.mono ι.in
    have hin₃ := hin₂'.cons (x := ⟨P.openW y hyw, φw⟩) (Ctx.In.refl _)
    refine LinPr.bot_elim rfl _
      (LinPr.opn_elim (LinPr.conj_elim (LinPr.cons hin hls') hw') ?_)
    have hprem := LinPr.cons (x := ⟨P.openW y hyw, φw⟩) hin₂'
      (LinPr.boxW_elim hin₂ (LinPr.cons hin hφ'))
    exact LinPr.grown ι hin₃ hprem
      (LinPr.cons (x := ⟨P.openW y hyw, φw⟩) hin₂'
        (LinPr.weakTo hL' ι hin₂ (LinPr.cons hin hls')))
      (fun a ha => by
        obtain rfl := List.mem_singleton.mp ha
        exact LinPr.hyp hL' List.mem_cons_self)
      (LinPr.ax hL' (List.mem_cons_of_mem _ List.mem_cons_self) ι)
  · -- `◇⁰R`
    have hw' : WFF.opn y hyw φw ∈ rs := hw
    have hbody := Packs.body_grown (S := ⟨C, Δ, Θ⟩)
      (S' := ⟨(Γx.on C hx).openW y hy, Δ, ⟨_, φ⟩ :: Θ⟩) ι hP' hl' hhas hC hk hA
      (hf ▸ hls) (hf ▸ hrs) (hf ▸ hbs) (L := []) (DL := []) .nil (.cons hz .nil) rfl (eN Θ)
    refine ⟨WFF.boxW y hyw _, .opn hPy.symm hbody, fun B hin _ hls' hφ' => ?_⟩
    refine LinPr.byCases (WFF.disj (rs ++ bs)) (LinPr.hyp hP.lin List.mem_cons_self) ?_
    have hin₂ : HypsIn (⟨P, (WFF.disj (rs ++ bs)).neg⟩ :: B) P := hin.cons (Ctx.In.refl P)
    have hoP : P.tree.Opened y := (ho rfl).of_layer (by rw [← hPy]; exact hl)
    refine LinPr.disj_intro (List.mem_append_left _ hw') (LinPr.opn_intro hoP ?_)
    have hd := LinPr.grown ι (hin₂.mono ι.in) (LinPr.boxW_elim hin₂ (LinPr.cons hin hφ'))
      (LinPr.weakTo hL' ι hin₂ (LinPr.cons hin hls')) (fun a ha => by cases ha)
      (LinPr.ax hL' List.mem_cons_self ι)
    exact LinPr.or_elim hd (LinPr.hyp hL' List.mem_cons_self)
      (LinPr.bot_elim rfl _ (LinPr.hyp hL' List.mem_cons_self))

/-- ⭐**`◇⁰L`.** -/
theorem Claim.opnL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {y : Addr}
    {hy : ∃ X, Γ.tree.Wit y X} {φ : WFF σ (Γ.openW y hy)} (h : x ∈ Δ)
    (r : Hyp.Reads C x ⟨Γ, .opn y hy φ⟩) (hst : x.2.Stk)
    (ih : Claim ⟨Γ.openW y hy, ⟨_, φ⟩ :: Δ, Θ⟩) : Claim ⟨C, Δ, Θ⟩ :=
  Claim.opn false h r hst (fun e => by cases e) ih

/-- ⭐**`◇⁰R`.** -/
theorem Claim.opnR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {y : Addr}
    {hy : ∃ X, Γ.tree.Wit y X} {φ : WFF σ (Γ.openW y hy)} (h : x ∈ Θ)
    (r : Hyp.Reads C x ⟨Γ, .opn y hy φ⟩) (ho : Γ.tree.Opened y) (hst : x.2.Stk)
    (ih : Claim ⟨Γ.openW y hy, Δ, ⟨_, φ⟩ :: Θ⟩) : Claim ⟨C, Δ, Θ⟩ :=
  Claim.opn true h r hst (fun _ => ho) ih

end V14
