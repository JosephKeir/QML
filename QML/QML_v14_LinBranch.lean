import QML.QML_v14_LinNu

/-!
# QML v14 — linear trees: the rules that add a branch (`νR`, D)

The premise's tree is the conclusion's with a new branch `c = C.bd :: p` at the rule's place `p`
(`docs/v14-plan.md` §7.2p, Stage A).  At a body at `p` the premise's packing has one more box,
for `c`, first among the children (`Claim.branch`); its body packs the hypotheses at `c`.

* D (`Claim.serial`): nothing at `c`, the box `□(⊤ → ⊥)`, refuted by D (`LinPr.pbox_bot`).
* ⭐`Claim.nuR`: the box's body at `c`; boxed, it is the principal box's leaf (`Ctx.pbox_wk`,
  `Emb.inj_stk`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Boxes, weakened -/

/-- Moves to equal contexts sending the tree's places and roots alike agree. -/
theorem WFF.move_heq_of {Γ Δ Δ' : Ctx} {ρ ρ' : Pos → Pos} {ν ν' : Root → Name}
    (N : Γ.Moves ρ Δ ν) (N' : Γ.Moves ρ' Δ' ν') (e : Δ = Δ')
    (hρ : ∀ p, Γ.tree.Has p → ρ p = ρ' p) (hν : ∀ r, Γ.tree.HasRoot r → ν r = ν' r)
    (φ : WFF σ Γ) : HEq (φ.move N) (φ.move N') := by
  subst e; exact heq_of_eq (WFF.move_congr' N N' hρ hν φ)

/-- `□`'s body contexts, for an inclusion keeping the next branch. -/
theorem Ctx.Inc.boxCtx {Γ Γ' : Ctx} (h : Γ.Inc Γ') (hbd : Γ.bd = Γ'.bd) :
    (WFF.boxCtx Γ).Inc (WFF.boxCtx Γ') :=
  ⟨by
    change (Γ.tree.add (Γ.bd :: Γ.focus) false).Le (Γ'.tree.add (Γ'.bd :: Γ'.focus) false)
    rw [hbd, h.focus]
    exact h.tree.add _ id, by
    change Γ'.bd :: Γ'.focus = Γ.bd :: Γ.focus
    rw [hbd, h.focus], h.sd⟩

/-- ⭐**A box, weakened** keeping the next branch, is the box of its body weakened. -/
theorem WFF.wk_box {Γ Γ' : Ctx} (h : Γ.Inc Γ') (hbd : Γ.bd = Γ'.bd)
    (ψ : WFF σ (WFF.boxCtx Γ)) : (WFF.box ψ).wk h = WFF.box (ψ.wk (h.boxCtx hbd)) := by
  have ef : Γ.focus = Γ'.focus := h.focus.symm
  refine WFF.nu_congr ef _ _ (WFF.goto_heq ?_ ?_ _ _
    (WFF.move_heq_of _ _ ?_ ?_ (fun _ _ => rfl) ψ))
  · refine Ctx.eq_of_parts ?_ rfl rfl
    change Γ'.tree.add (Γ'.bd :: Γ.focus) false = Γ'.tree.add (Γ'.bd :: Γ'.focus) false
    rw [ef]
  · rw [upd_self, ef]
  · refine Ctx.eq_of_parts ?_ rfl ?_
    · change Γ'.tree.add (Γ'.bd :: Γ.focus) false = Γ'.tree.add (Γ'.bd :: Γ'.focus) false
      rw [ef]
    · change upd (fun p => p) (Γ.bd :: Γ.focus) (Γ'.bd :: Γ.focus) (Γ.bd :: Γ.focus) =
        Γ'.bd :: Γ'.focus
      rw [upd_self, ef]
  · intro p _
    by_cases e : p = Γ.newAt Γ.focus
    · subst e
      rw [upd_self]
      change Γ'.bd :: Γ.focus = Γ.bd :: Γ.focus
      rw [hbd]
    · rw [upd_ne e]

/-- ⭐**A packed box, weakened** to a context with the box's branch. -/
theorem Ctx.pbox_wk {P Γ' : Ctx} {b : ℕ} {hb : P.tree.Good b}
    (ψ : WFF σ (WFF.boxCtx (P.withBd b hb))) (h : P.Inc Γ') (hbd : b = Γ'.bd) :
    (P.pbox b hb ψ).wk h =
      WFF.box (ψ.wk (((P.inc_withBd b hb).trans h).boxCtx hbd)) := by
  rw [WFF.wk_trans]
  exact WFF.wk_box _ hbd ψ

/-! ## New places -/

/-- Hypotheses within the tree say nothing about a new place. -/
theorem Hyps.at_fresh {C : Ctx} {Δ : List (Hyp σ)} (hΔ : HypsIn Δ C) {c : Pos}
    (hc : ¬ C.tree.Has c) : Hyps.at Δ c = [] := by
  refine List.filter_eq_nil_iff.mpr fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simp only [decide_eq_true_eq]
  exact fun e => hc (e ▸ (WFF.strip_in y.2 (hΔ y hy)).has_focus)

/-- A new branch has no children. -/
theorem Tree.kids_new {L : Tree} {bd : ℕ} (hg : L.Good bd) {b : ℕ} {m : Pos}
    (hc : ¬ L.Has (b :: m)) (f : Bool) : (L.add (b :: m) f).kids (b :: m) = [] := by
  rw [Tree.kids_add _ _ _ _ _ hc, if_neg (fun e => by simpa using congrArg List.length e)]
  exact List.eq_nil_iff_forall_not_mem.mpr fun d hd => hc (hg.parent d _ (Tree.mem_kids.mp hd))

/-- The new branch's body context is on the path through the premise's tree. -/
theorem PathOK.branch {C C' P : Ctx} (h : PathOK C P)
    (hl : P.tree.at P.focus = C.tree.at P.focus)
    (hT : C'.tree = C.tree.add (C.bd :: P.focus) false) (hsd : C.sd = C'.sd)
    (hb : P.tree.Good C.bd) : PathOK C' (WFF.boxCtx (P.withBd C.bd hb)) := by
  have h' := h.boxCtx hl C.bd hb
  refine ⟨h'.lin, h'.top, fun q hq hne => ?_, h'.sd.trans hsd⟩
  rw [h'.agree q hq hne, hT, Tree.at_add, if_neg (show q ≠ C.bd :: P.focus from hne)]

theorem PathOK.branch_at {C C' P : Ctx} (hT : C'.tree = C.tree.add (C.bd :: P.focus) false)
    (hb : P.tree.Good C.bd) :
    (WFF.boxCtx (P.withBd C.bd hb)).tree.at (WFF.boxCtx (P.withBd C.bd hb)).focus =
      C'.tree.at (WFF.boxCtx (P.withBd C.bd hb)).focus := by
  change (P.tree.add (C.bd :: P.focus) false).at (C.bd :: P.focus) =
    C'.tree.at (C.bd :: P.focus)
  rw [hT]
  simp [Tree.at_add]

/-! ## A step adding a branch -/

/-- ⭐⭐**A step adding a branch**: the premise's tree is the conclusion's with a new branch
    `C.bd :: p`, its hypotheses the conclusion's off it; at each body at `p`, a packing of the
    new box's body, and a step from the premise's body to the conclusion's. -/
theorem Claim.branch {S S' : Sq σ} {p : Pos} (hp : S.C.tree.Has p)
    (hT : S'.C.tree = S.C.tree.add (S.C.bd :: p) false) (hsd : S.C.sd = S'.C.sd)
    (hΔ : ∀ r, r ≠ S.C.bd :: p → Hyps.at S'.Δ r = Hyps.at S.Δ r)
    (hΘ : ∀ r, r ≠ S.C.bd :: p → Hyps.at S'.Θ r = Hyps.at S.Θ r)
    (key : ∀ (P : Ctx) (ls rs bs : List (WFF σ P)), P.focus = p → PathOK S.C P →
      P.tree.at P.focus = S.C.tree.at P.focus → List.Forall₂ (Emb S.C P) ls (Hyps.at S.Δ p) →
      List.Forall₂ (Emb S.C P) rs (Hyps.at S.Θ p) → ∀ hb : P.tree.Good S.C.bd,
      ∃ ψ, S'.Packs (WFF.boxCtx (P.withBd S.C.bd hb)) ψ ∧
        ∀ B : List (Hyp σ), HypsIn B P → AncOK S.C S.Δ B P → LinPr P B (WFF.conj ls) →
          LinPr P B (WFF.disj (rs ++ (P.pbox _ hb ψ :: bs))) →
          LinPr P B (WFF.disj (rs ++ bs)))
    (ih : Claim S') : Claim S := by
  have hc : ¬ S.C.tree.Has (S.C.bd :: p) := S.C.toView.not_has_bd p
  have hin : S.C.In S'.C := ⟨by rw [hT]; exact Tree.le_add hc false, hsd⟩
  have hnp : ∀ r, ¬ p <:+ r → r ≠ S.C.bd :: p := fun r hr e => hr (e ▸ List.suffix_cons _ _)
  have hlay : ∀ r, r ≠ S.C.bd :: p → S'.C.tree.at r = S.C.tree.at r := fun r hr => by
    rw [hT, Tree.at_add, if_neg hr]
  have hkids : ∀ r, r ≠ p → S'.C.tree.kids r = S.C.tree.kids r := fun r hr => by
    rw [hT, Tree.kids_add _ _ _ _ _ hc, if_neg (Ne.symm hr)]
    rfl
  refine Claim.step (Ss := [S']) hp (fun S'' hS'' => ?_) ?_ fun S'' hS'' => ?_
  · obtain rfl := List.mem_singleton.mp hS''
    exact ⟨hin, fun r hr => hlay r (hnp r hr),
      fun r hr => hkids r (fun e => hr (e ▸ List.suffix_refl _)),
      fun r hr => hΔ r (hnp r hr), fun r hr => hΘ r (hnp r hr)⟩
  · intro P ls rs bs hf hP hl hls hrs hbs
    have hl' : P.tree.at P.focus = S.C.tree.at P.focus := by rw [hf]; exact hl
    have hb := hP.good hl'
    obtain ⟨ψ, hψ, hpr⟩ := key P ls rs bs hf hP hl' hls hrs hb
    have hfc : P.focus ≠ S.C.bd :: p := fun e => by
      have := congrArg List.length e
      rw [hf] at this
      simp at this
    have hpc : p ≠ S.C.bd :: p := hf ▸ hfc
    refine ⟨[(WFF.conj ls).imp (WFF.disj (rs ++ (P.pbox _ hb ψ :: bs)))], .cons ?_ .nil,
      fun H hinH hA => ?_⟩
    · refine .body (by rw [hlay _ hfc]; exact hl') ?_ ?_ ?_
      · rw [hf, hΔ _ hpc]
        exact hls.imp fun _ _ h => Emb.mono h hin
      · rw [hf, hΘ _ hpc]
        exact hrs.imp fun _ _ h => Emb.mono h hin
      · rw [hT, hf, Tree.kids_add _ _ _ _ _ hc, if_pos rfl, List.singleton_append]
        refine .cons hb hψ (Boxes.mono' hbs fun d hd => ?_)
        have hne : ∀ r, d :: P.focus <:+ r → r ≠ S.C.bd :: p := fun r hr e => by
          subst e
          have := (hf ▸ hr : d :: p <:+ S.C.bd :: p).eq_of_length (by simp)
          exact hc ((List.cons.inj this).1 ▸ Tree.mem_kids.mp hd)
        have hnp' : ∀ r, d :: P.focus <:+ r → r ≠ p := fun r hr e => by
          have := (e ▸ hr).length_le
          rw [hf] at this
          simp at this
        exact ⟨hin, fun r hr => hlay r (hne r hr), fun r hr => hkids r (hnp' r hr),
          fun r hr => hΔ r (hne r hr), fun r hr => hΘ r (hne r hr)⟩
    · have hB : HypsIn (⟨P, WFF.conj ls⟩ :: (LinPr.here P
          [(WFF.conj ls).imp (WFF.disj (rs ++ (P.pbox _ hb ψ :: bs)))] ++ H)) P :=
        (LinPr.hypsIn_here hinH).cons (Ctx.In.refl P)
      refine LinPr.imp_intro (hpr _ hB (hA.mono (Tree.Le.refl _) rfl rfl fun x hx =>
        List.mem_cons_of_mem _ (List.mem_append_right _ hx))
        (LinPr.hyp hP.lin List.mem_cons_self) ?_)
      exact LinPr.imp_elim (LinPr.hyp hP.lin (List.mem_cons_of_mem _ List.mem_cons_self))
        (LinPr.hyp hP.lin List.mem_cons_self)
  · obtain rfl := List.mem_singleton.mp hS''
    exact ih

/-! ## Packed boxes -/

namespace LinPr

variable {P : Ctx} {B : List (Hyp σ)}

/-- A packed box's body, used. -/
theorem pbox_map {b : ℕ} {hb : P.tree.Good b} (ht : P.tree.Top P.focus) (hin : HypsIn B P)
    {ψ χ : WFF σ (WFF.boxCtx (P.withBd b hb))} (hx : LinPr P B (P.pbox b hb ψ))
    (h : LinPr (WFF.boxCtx (P.withBd b hb)) (⟨_, ψ⟩ :: B) χ) : LinPr P B (P.pbox b hb χ) :=
  discharge (A := [P.pbox b hb ψ]) hin (fun _ h => h) (fun a ha => by
    obtain rfl := List.mem_singleton.mp ha
    exact hx) (pbox_mono (A := [ψ]) ht hin h)

/-- ⭐**D**: a packed box of `⊥` refutes. -/
theorem pbox_bot (hD : ModalSys.D = true) {b : ℕ} {hb : P.tree.Good b}
    (ht : P.tree.Top P.focus) (hin : HypsIn B P) (h : LinPr P B (P.pbox b hb .bot))
    (φ : WFF σ P) : LinPr P B φ :=
  D_open hD P.here (bot_elim (by rfl) _ ((goto_elim (nu_up ht hin h)).cast rfl))

end LinPr

/-! ## D -/

/-- ⭐**D**: the new box packs nothing, and D refutes it. -/
theorem Claim.serial (hD : ModalSys.D = true) {C : Ctx} {Δ Θ : List (Hyp σ)} {p : Pos}
    (hp : C.tree.Has p) (hΔC : HypsIn Δ C) (hΘC : HypsIn Θ C)
    (ih : Claim ⟨C.nu p hp, Δ, Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  refine Claim.branch (S' := ⟨C.nu p hp, Δ, Θ⟩) hp rfl (C.inc_nu p hp).sd (fun _ _ => rfl)
    (fun _ _ => rfl) ?_ ih
  intro P ls rs bs hf hP hl _ _ hb
  have hc : ¬ C.tree.Has (C.bd :: P.focus) := hf ▸ C.toView.not_has_bd p
  have hT : (C.nu p hp).tree = C.tree.add (C.bd :: P.focus) false := by rw [hf]; rfl
  have eΔ : Hyps.at Δ (WFF.boxCtx (P.withBd C.bd hb)).focus = [] := Hyps.at_fresh hΔC hc
  have eΘ : Hyps.at Θ (WFF.boxCtx (P.withBd C.bd hb)).focus = [] := Hyps.at_fresh hΘC hc
  have ek : (C.nu p hp).tree.kids (WFF.boxCtx (P.withBd C.bd hb)).focus = [] := by
    rw [hT]; exact Tree.kids_new C.good hc false
  refine ⟨(WFF.conj []).imp (WFF.disj ([] ++ [])),
    .body (PathOK.branch_at hT hb) (by rw [eΔ]; exact .nil) (by rw [eΘ]; exact .nil)
      (by rw [ek]; exact .nil), fun B hin _ _ hd => ?_⟩
  refine LinPr.disj_elim hin hd fun δ hδ => ?_
  have hin' : HypsIn (⟨P, δ⟩ :: B) P := hin.cons (Ctx.In.refl P)
  have hδ' : LinPr P (⟨P, δ⟩ :: B) δ := LinPr.hyp hP.lin List.mem_cons_self
  rcases List.mem_append.mp hδ with h₁ | h₂
  · exact LinPr.disj_intro (List.mem_append_left _ h₁) hδ'
  · rcases List.mem_cons.mp h₂ with rfl | h₃
    · refine LinPr.pbox_bot hD hP.top hin' (LinPr.pbox_map hP.top hin' hδ' ?_) _
      have hL : (WFF.boxCtx (P.withBd C.bd hb)).tree.Linear := hP.lin.add_top hP.top _ _
      exact LinPr.imp_elim (LinPr.hyp hL List.mem_cons_self) (LinPr.top_intro hL)
    · exact LinPr.disj_intro (List.mem_append_right _ h₃) hδ'

/-! ## `νR` -/

section NuR

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-- ⭐⭐**`νR`**: the new box's body packs the box's body; boxed, it is the box's leaf. -/
theorem Claim.nuR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {m : Pos} {hm : Γ.tree.Has m}
    {φ : WFF σ (Γ.nu m hm)} (h : x ∈ Θ) (r : Hyp.Reads C x ⟨Γ, .nu m hm φ⟩)
    (hst : x.2.Stk) (hS : C.tree.StkRoots) (hΔC : HypsIn Δ C) (hΘC : HypsIn Θ C)
    (ih : Claim ⟨Γ.nu m hm, Δ, ⟨Γ.nu m hm, φ⟩ :: Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  obtain ⟨Γx, χ⟩ := x
  obtain ⟨hx, e0⟩ := r
  simp only [Hyp.on, Sigma.mk.inj_iff] at e0
  obtain ⟨rfl, e0⟩ := e0
  have e1 := eq_of_heq e0
  obtain ⟨hmf, t, ht, ψ, rfl, htn, hψ⟩ :=
    ((e1 ▸ hst.wk (Ctx.inc_on hx)) : (WFF.nu m hm φ).Stk).nu_inv
  subst hmf htn
  have hzs : Hyp.strip (⟨(Γx.on C hx).nu _ hm, WFF.goto _ ht ψ⟩ : Hyp σ) =
      ⟨((Γx.on C hx).nu _ hm).goto _ ht, ψ⟩ := WFF.strip_of_stk hψ
  have hxs : Hyp.strip (⟨Γx, χ⟩ : Hyp σ) = ⟨Γx, χ⟩ := WFF.strip_of_stk hst
  refine Claim.branch (S' := ⟨(Γx.on C hx).nu _ hm, Δ, _⟩) hx.has_focus rfl
    ((Γx.on C hx).inc_nu _ hm).sd (fun _ _ => rfl)
    (fun r hr => Hyps.at_cons_ne _ _ (by rw [hzs]; exact fun e => hr e.symm)) ?_ ih
  intro P ls rs bs hf hP hl _ hrs hb
  have hc : ¬ C.tree.Has (C.bd :: P.focus) := hf ▸ C.toView.not_has_bd Γx.focus
  have hT : ((Γx.on C hx).nu _ hm).tree = C.tree.add (C.bd :: P.focus) false := by
    rw [hf]; rfl
  have hsd : C.sd = ((Γx.on C hx).nu _ hm).sd := ((Γx.on C hx).inc_nu _ hm).sd
  have hPQ := hP.branch hl hT hsd hb
  have hlQ := PathOK.branch_at hT hb
  -- the new leaf, at the new box's body
  obtain ⟨z, hz⟩ := Emb.exists_of_stk hB h5 hPQ hlQ (hS.add _ _)
    (x := ⟨((Γx.on C hx).nu _ hm).goto _ ht, ψ⟩) ⟨Tree.Le.refl _, rfl⟩
    (by change C.bd :: Γx.focus = C.bd :: P.focus; rw [hf]) hψ
  have eΔ : Hyps.at Δ (WFF.boxCtx (P.withBd C.bd hb)).focus = [] := Hyps.at_fresh hΔC hc
  have eΘ : Hyps.at (⟨(Γx.on C hx).nu _ hm, WFF.goto _ ht ψ⟩ :: Θ)
      (WFF.boxCtx (P.withBd C.bd hb)).focus = [⟨((Γx.on C hx).nu _ hm).goto _ ht, ψ⟩] := by
    have e' : Hyps.at Θ (WFF.boxCtx (P.withBd C.bd hb)).focus = [] := Hyps.at_fresh hΘC hc
    rw [Hyps.at_cons_of _ _ (by rw [hzs]; change C.bd :: Γx.focus = C.bd :: P.focus; rw [hf]),
      hzs, e']
  have ek : ((Γx.on C hx).nu _ hm).tree.kids (WFF.boxCtx (P.withBd C.bd hb)).focus = [] := by
    rw [hT]; exact Tree.kids_new C.good hc false
  refine ⟨(WFF.conj []).imp (WFF.disj ([z] ++ [])),
    .body hlQ (by rw [eΔ]; exact .nil) (by rw [eΘ]; exact .cons hz .nil)
      (by rw [ek]; exact .nil), fun B hin _ _ hd => ?_⟩
  -- the box's leaf
  have hl' : P.tree.at P.focus = C.tree.at P.focus := hl
  have hrs' : List.Forall₂ (Emb C P) rs (Hyps.at Θ (Hyp.strip ⟨Γx, χ⟩).1.focus) := by
    rw [hxs]; exact hrs
  obtain ⟨y, hy, hE⟩ := leaf_of h hrs'
  rw [hxs] at hE
  obtain ⟨_, h₁, e₁⟩ := hz
  have hinc : P.Inc (Γx.on C hx) := hP.inc hl' rfl hf.symm
  have hzψ : z.wk (((P.inc_withBd C.bd hb).trans hinc).boxCtx rfl) = ψ :=
    e₁.trans (eq_of_heq (WFF.move_fix _ rfl (fun _ _ => rfl) ψ))
  have hpE : Emb C P (P.pbox C.bd hb z) ⟨Γx, χ⟩ :=
    ⟨hx, hinc, by rw [Ctx.pbox_wk z hinc rfl, hzψ, e1]⟩
  obtain rfl := Emb.inj_stk hB h5 hpE hE hst hP hl' hS
  refine LinPr.disj_elim hin hd fun δ hδ => ?_
  have hin' : HypsIn (⟨P, δ⟩ :: B) P := hin.cons (Ctx.In.refl P)
  have hδ' : LinPr P (⟨P, δ⟩ :: B) δ := LinPr.hyp hP.lin List.mem_cons_self
  rcases List.mem_append.mp hδ with h₁ | h₂
  · exact LinPr.disj_intro (List.mem_append_left _ h₁) hδ'
  · rcases List.mem_cons.mp h₂ with rfl | h₃
    · refine LinPr.disj_intro (List.mem_append_left _ hy)
        (LinPr.pbox_map hP.top hin' hδ' ?_)
      have hL : (WFF.boxCtx (P.withBd C.bd hb)).tree.Linear := hP.lin.add_top hP.top _ _
      refine LinPr.or_elim (LinPr.imp_elim (LinPr.hyp hL List.mem_cons_self)
        (LinPr.top_intro hL)) (LinPr.hyp hL List.mem_cons_self) ?_
      exact LinPr.bot_elim rfl _ (LinPr.hyp hL List.mem_cons_self)
    · exact LinPr.disj_intro (List.mem_append_right _ h₃) hδ'

end NuR

end V14
