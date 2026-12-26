import QML.QML_v14_LinInst
import QML.QML_v14_SeqCut

/-!
# QML v14 — linear trees: the main theorem, Stage A

For the weak systems without B and 5 (no strong laws), every packing of a cut-free derivation's
end sequent has a linear proof (`Der.Raw.claim`, by induction on the derivation, each rule's
claim from `LinProp`, `LinNu`, `LinBranch`, `LinQuant`, `LinInst`), under the invariants of the
stacked fragment (`Inv`).  ⭐`Proof.linear`: a stacked theorem at a one-place context with
stacked roots has a proof all of whose contexts are linear (`docs/v14-plan.md` §7.2p).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The fragment's invariants -/

/-- ⭐**No strong laws.** -/
def NoLaws : Prop := ∀ (m : Map) (k : Kind), ModalSys.onto m k = false ∧ ModalSys.inj m k = false ∧
  ModalSys.glue k = false ∧ ModalSys.pair k = false ∧ ModalSys.ext k = false

theorem NoLaws.not_inst (hN : NoLaws) {Γ : Ctx} {pre post : WFF σ Γ} (h : LawInst Γ pre post) :
    False := by
  have h1 : ∀ m k, ModalSys.onto m k = false := fun m k => (hN m k).1
  have h2 : ∀ m k, ModalSys.inj m k = false := fun m k => (hN m k).2.1
  have h3 : ∀ k, ModalSys.glue k = false := fun k => (hN .box k).2.2.1
  have h4 : ∀ k, ModalSys.pair k = false := fun k => (hN .box k).2.2.2.1
  have h5 : ∀ k, ModalSys.ext k = false := fun k => (hN .box k).2.2.2.2
  cases h <;> simp_all

/-- Not a `goto`. -/
def WFF.NotGoto {Γ : Ctx} : WFF σ Γ → Prop
  | .goto _ _ _ => False
  | _ => True

/-- A hypothesis read as a formula other than a `goto` is its own strip. -/
theorem Hyp.stk_of_reads {C Γ : Ctx} {v : WFF σ Γ} {x : Hyp σ} (r : Hyp.Reads C x ⟨Γ, v⟩)
    (hv : v.NotGoto) (hs : x.strip.2.Stk) : x.2.Stk := by
  obtain ⟨Γx, χ⟩ := x
  obtain ⟨hx, e⟩ := r
  simp only [Hyp.on, Sigma.mk.inj_iff] at e
  obtain ⟨rfl, e⟩ := e
  obtain rfl := eq_of_heq e
  cases χ <;> first | exact hs | exact absurd hv id

/-- The read formula, stacked. -/
theorem Hyp.Reads.stk {C Γ : Ctx} {v : WFF σ Γ} {x : Hyp σ} (r : Hyp.Reads C x ⟨Γ, v⟩)
    (hst : x.2.Stk) : v.Stk := by
  obtain ⟨Γx, χ⟩ := x
  obtain ⟨hx, e⟩ := r
  simp only [Hyp.on, Sigma.mk.inj_iff] at e
  obtain ⟨rfl, e⟩ := e
  exact eq_of_heq e ▸ hst.wk (Ctx.inc_on hx)

theorem WFF.stk_strip {Γ : Ctx} {φ : WFF σ Γ} (hs : φ.Stk) :
    (Hyp.strip (⟨Γ, φ⟩ : Hyp σ)).2.Stk := by
  change φ.strip.2.Stk
  rw [WFF.strip_of_stk hs]; exact hs

theorem WFF.IsAtom.notGoto_inst {Γ : Ctx} {T : Ty} {hT : Γ.WfTy T}
    {φ : WFF σ (Γ.bind T hT)} (h : φ.IsAtom) (t : Term σ Γ T) : (φ.inst t).NotGoto := by
  cases φ <;> trivial

/-- ⭐**The invariants**: hypotheses in the tree, stacked roots, stacked strips. -/
structure Inv (C : Ctx) (Δ Θ : List (Hyp σ)) : Prop where
  inΔ : HypsIn Δ C
  inΘ : HypsIn Θ C
  roots : C.tree.StkRoots
  stkΔ : ∀ x ∈ Δ, x.strip.2.Stk
  stkΘ : ∀ x ∈ Θ, x.strip.2.Stk

namespace Inv

variable {C : Ctx} {Δ Θ : List (Hyp σ)}

theorem consL (I : Inv C Δ Θ) (x : Hyp σ) (hx : x.1.In C) (hs : x.strip.2.Stk) :
    Inv C (x :: Δ) Θ :=
  ⟨I.inΔ.cons hx, I.inΘ, I.roots, fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hs)
    (I.stkΔ y), I.stkΘ⟩

theorem consR (I : Inv C Δ Θ) (x : Hyp σ) (hx : x.1.In C) (hs : x.strip.2.Stk) :
    Inv C Δ (x :: Θ) :=
  ⟨I.inΔ, I.inΘ.cons hx, I.roots, I.stkΔ, fun y hy => (List.mem_cons.mp hy).elim
    (fun e => e ▸ hs) (I.stkΘ y)⟩

theorem mono (I : Inv C Δ Θ) {C' : Ctx} (hC : C.In C') (hS : C'.tree.StkRoots) :
    Inv C' Δ Θ :=
  ⟨I.inΔ.mono hC, I.inΘ.mono hC, hS, I.stkΔ, I.stkΘ⟩

end Inv

/-- A tree with only its root is linear, with its root on top. -/
theorem Tree.linear_of_root {L : Tree} (h : ∀ q, L.Has q → q = []) : L.Linear :=
  fun p q hp hq => by rw [h p hp, h q hq]; exact Or.inl (List.suffix_refl _)

theorem Tree.kids_of_root {L : Tree} (h : ∀ q, L.Has q → q = []) : L.kids [] = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hd => nomatch h _ (Tree.mem_kids.mp hd)

/-- Stacked hypotheses at a place are their own strips. -/
theorem Hyps.at_here {Γ : Ctx} : ∀ {H : List (WFF σ Γ)}, (∀ ψ ∈ H, ψ.Stk) →
    Hyps.at (H.map fun ψ => (⟨Γ, ψ⟩ : Hyp σ)) Γ.focus = H.map fun ψ => (⟨Γ, ψ⟩ : Hyp σ)
  | [], _ => rfl
  | ψ :: H, hs => by
      have e : Hyp.strip (⟨Γ, ψ⟩ : Hyp σ) = ⟨Γ, ψ⟩ := WFF.strip_of_stk (hs ψ List.mem_cons_self)
      rw [List.map_cons, Hyps.at_cons_of _ _ (by rw [e]), e,
        Hyps.at_here fun χ hχ => hs χ (List.mem_cons_of_mem _ hχ)]

theorem Emb.here_all {C : Ctx} : ∀ (H : List (WFF σ C)),
    List.Forall₂ (Emb C C) H (H.map fun ψ => (⟨C, ψ⟩ : Hyp σ))
  | [] => .nil
  | ψ :: H => .cons (Emb.of_wk (Ctx.In.refl C) (Ctx.Inc.refl C) (WFF.wk_refl ψ)) (here_all H)

/-! ## The induction -/

section Main

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false) (hN : NoLaws)
include hB h5 hN

/-- ⭐⭐⭐**Every packing of a cut-free derivation's end sequent is linearly provable.** -/
theorem Der.Raw.claim {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ false C Δ Θ) :
    Inv C Δ Θ → Claim ⟨C, Δ, Θ⟩ := by
  induction d with
  | ax hat hl hr h =>
      intro I
      exact Claim.ax hB h5 hat hl hr h I.roots
  | botL hl =>
      intro I
      exact Claim.botL hl (I.inΔ _ hl)
  | topR hr =>
      intro I
      exact Claim.topR hr (I.inΘ _ hr)
  | @andL _ Γ _ _ φ ψ h _ ih =>
      intro I
      have hs : (WFF.and φ ψ).Stk := I.stkΔ _ h
      have hΓ := I.inΔ _ h
      exact Claim.andL h hΓ hs (ih (((I.consL ⟨Γ, ψ⟩ hΓ (WFF.stk_strip hs.2)).consL
        ⟨Γ, φ⟩ hΓ (WFF.stk_strip hs.1))))
  | @andR _ Γ _ _ φ ψ h _ _ ih₁ ih₂ =>
      intro I
      have hs : (WFF.and φ ψ).Stk := I.stkΘ _ h
      have hΓ := I.inΘ _ h
      exact Claim.andR h hΓ hs
        (ih₁ (I.consR ⟨Γ, φ⟩ hΓ (WFF.stk_strip hs.1)))
        (ih₂ (I.consR ⟨Γ, ψ⟩ hΓ (WFF.stk_strip hs.2)))
  | @orL _ Γ _ _ φ ψ h _ _ ih₁ ih₂ =>
      intro I
      have hs : (WFF.or φ ψ).Stk := I.stkΔ _ h
      have hΓ := I.inΔ _ h
      exact Claim.orL h hΓ hs
        (ih₁ (I.consL ⟨Γ, φ⟩ hΓ (WFF.stk_strip hs.1)))
        (ih₂ (I.consL ⟨Γ, ψ⟩ hΓ (WFF.stk_strip hs.2)))
  | @orR _ Γ _ _ φ ψ h _ ih =>
      intro I
      have hs : (WFF.or φ ψ).Stk := I.stkΘ _ h
      have hΓ := I.inΘ _ h
      exact Claim.orR h hΓ hs (ih ((I.consR ⟨Γ, ψ⟩ hΓ (WFF.stk_strip hs.2)).consR
        ⟨Γ, φ⟩ hΓ (WFF.stk_strip hs.1)))
  | @impL _ Γ _ _ φ ψ h _ _ ih₁ ih₂ =>
      intro I
      have hs : (WFF.imp φ ψ).Stk := I.stkΔ _ h
      have hΓ := I.inΔ _ h
      exact Claim.impL h hΓ hs
        (ih₁ (I.consR ⟨Γ, φ⟩ hΓ (WFF.stk_strip hs.1)))
        (ih₂ (I.consL ⟨Γ, ψ⟩ hΓ (WFF.stk_strip hs.2)))
  | @impR _ Γ _ _ φ ψ h _ ih =>
      intro I
      have hs : (WFF.imp φ ψ).Stk := I.stkΘ _ h
      have hΓ := I.inΘ _ h
      exact Claim.impR h hΓ hs (ih ((I.consR ⟨Γ, ψ⟩ hΓ (WFF.stk_strip hs.2)).consL
        ⟨Γ, φ⟩ hΓ (WFF.stk_strip hs.1)))
  | allL h r t _ ih =>
      intro I
      have hst := Hyp.stk_of_reads r trivial (I.stkΔ _ h)
      have hv := r.stk hst
      exact Claim.allL hB h5 h r t hst I.roots
        (ih (I.consL _ r.in (WFF.stk_strip (hv.2.inst t))))
  | exR h r t _ ih =>
      intro I
      have hst := Hyp.stk_of_reads r trivial (I.stkΘ _ h)
      have hv := r.stk hst
      exact Claim.exR hB h5 h r t hst I.roots
        (ih (I.consR _ r.in (WFF.stk_strip (hv.2.inst t))))
  | @allR _ Γ _ _ _ T hT φ h r _ ih =>
      intro I
      have hst := Hyp.stk_of_reads r trivial (I.stkΘ _ h)
      have hv := r.stk hst
      have hC := Ctx.in_addEntry r.tree T hT
      have hS : (Γ.addEntry T hT).tree.StkRoots := by
        change (Γ.tree.modify (Layer.addE T) Γ.focus).StkRoots
        rw [r.tree]; exact I.roots.addE hv.1 _
      have hz : (Hyp.strip (⟨_, φ.instFresh⟩ : Hyp σ)).2.Stk := by
        exact WFF.stk_strip hv.2.instFresh
      exact Claim.allR h r hst
        (ih ((I.mono hC hS).consR _ (Ctx.In.refl _) hz))
  | @exL _ Γ _ _ _ T hT φ h r _ ih =>
      intro I
      have hst := Hyp.stk_of_reads r trivial (I.stkΔ _ h)
      have hv := r.stk hst
      have hC := Ctx.in_addEntry r.tree T hT
      have hS : (Γ.addEntry T hT).tree.StkRoots := by
        change (Γ.tree.modify (Layer.addE T) Γ.focus).StkRoots
        rw [r.tree]; exact I.roots.addE hv.1 _
      have hz : (Hyp.strip (⟨_, φ.instFresh⟩ : Hyp σ)).2.Stk := by
        exact WFF.stk_strip hv.2.instFresh
      exact Claim.exL h r hst
        (ih ((I.mono hC hS).consL _ (Ctx.In.refl _) hz))
  | refl hx t _ ih =>
      intro I
      exact Claim.refl hB h5 hx t I.roots (ih (I.consL _ (Ctx.on_in _ _ hx) trivial))
  | repl hφ s t he ha re ra _ ih =>
      intro I
      have hste := Hyp.stk_of_reads re trivial (I.stkΔ _ he)
      have hsta := Hyp.stk_of_reads ra (hφ.notGoto_inst s) (I.stkΔ _ ha)
      exact Claim.repl hB h5 hφ s t he ha re ra hste hsta I.roots
        (ih (I.consL _ re.in
          (WFF.stk_strip ((WFF.Stk.of_atom hφ).inst t))))
  | @nuR _ Γ _ _ _ m hm φ h r _ ih =>
      intro I
      have hst := Hyp.stk_of_reads r trivial (I.stkΘ _ h)
      have hv := r.stk hst
      obtain ⟨_, t, ht, ψ, rfl, _, hψ⟩ := hv.nu_inv
      have hC := Ctx.in_nu r.tree m hm
      have hS : (Γ.nu m hm).tree.StkRoots := by
        change (Γ.tree.add _).StkRoots
        rw [r.tree]; exact I.roots.add _
      have hz : (Hyp.strip (⟨Γ.nu m hm, WFF.goto t ht ψ⟩ : Hyp σ)).2.Stk :=
        WFF.stk_strip (Γ := (Γ.nu m hm).goto t ht) hψ
      exact Claim.nuR hB h5 h r hst I.roots (I.inΔ) (I.inΘ)
        (ih ((I.mono hC hS).consR _ (Ctx.In.refl _) hz))
  | @nuL _ Γ _ _ _ m hm φ h r _ ha _ ih =>
      intro I
      have hst := Hyp.stk_of_reads r trivial (I.stkΔ _ h)
      have hv := r.stk hst
      obtain ⟨hmf, t, ht, ψ, rfl, htn, hψ⟩ := hv.nu_inv
      have hz := nuE_strip hψ ha hmf htn
      exact Claim.nuL hB h5 h r ha hst I.roots (ih (I.consL _ r.in (by
        rw [hz]; exact hψ.move _)))
  | @gotoL _ Γ _ _ t ha φ h _ ih =>
      intro I
      have hs := I.stkΔ _ h
      exact Claim.gotoL h (I.inΔ _ h) (ih (I.consL ⟨Γ.goto t ha, φ⟩
        (Ctx.goto_in (I.inΔ _ h) t ha) hs))
  | @gotoR _ Γ _ _ t ha φ h _ ih =>
      intro I
      have hs := I.stkΘ _ h
      exact Claim.gotoR h (I.inΘ _ h) (ih (I.consR ⟨Γ.goto t ha, φ⟩
        (Ctx.goto_in (I.inΘ _ h) t ha) hs))
  | @opnL _ Γ _ _ _ y hy φ h r _ ih =>
      intro I
      have hst := Hyp.stk_of_reads r trivial (I.stkΔ _ h)
      have hv := r.stk hst
      have hC := Ctx.in_openW r.tree y hy
      have hS : (Γ.openW y hy).tree.StkRoots := by
        change (Γ.tree.openW y).StkRoots
        rw [r.tree]; exact I.roots.openW y
      exact Claim.opnL h r hst
        (ih ((I.mono hC hS).consL _ (Ctx.In.refl _) (WFF.stk_strip hv.2)))
  | @opnR _ Γ _ _ _ y hy φ h r ho _ ih =>
      intro I
      have hst := Hyp.stk_of_reads r trivial (I.stkΘ _ h)
      have hv := r.stk hst
      have hC := Ctx.in_openW r.tree y hy
      have hS : (Γ.openW y hy).tree.StkRoots := by
        change (Γ.tree.openW y).StkRoots
        rw [r.tree]; exact I.roots.openW y
      exact Claim.opnR h r ho hst
        (ih ((I.mono hC hS).consR _ (Ctx.In.refl _) (WFF.stk_strip hv.2)))
  | @serial C _ _ hD _ hp _ ih =>
      intro I
      exact Claim.serial hD hp I.inΔ I.inΘ (ih (I.mono (C.inc_nu _ hp).in
        (I.roots.add _)))
  | law _ hL _ _ _ _ => exact fun _ => (hN.not_inst hL).elim
  | cut hk _ _ _ _ _ => exact absurd hk Bool.false_ne_true

/-! ## Stage A: one-place contexts -/

/-- ⭐⭐⭐**Linear proofs, Stage A, with hypotheses at the root.** -/
theorem Proof.Img.linear {Γ : Ctx} {H : List (WFF σ Γ)} {φ : WFF σ Γ}
    (hroot : ∀ q, Γ.tree.Has q → q = []) (hf : Γ.focus = []) (hS : Γ.tree.StkRoots)
    (hH : ∀ ψ ∈ H, ψ.Stk) (hφ : φ.Stk) {hin : HypsIn (H.map fun ψ => (⟨Γ, ψ⟩ : Hyp σ)) Γ}
    (p : Proof.Img σ Γ (H.map fun ψ => ⟨Γ, ψ⟩) φ hin) :
    LinPr Γ (H.map fun ψ => ⟨Γ, ψ⟩) φ := by
  obtain ⟨d⟩ := Proof.Img.toDer p
  obtain ⟨d⟩ := Der.Raw.cutElim d hin (fun x hx => by
    obtain rfl := List.mem_singleton.mp hx; exact Ctx.In.refl Γ)
  have hL := Tree.linear_of_root hroot
  have I : Inv Γ (H.map fun ψ => ⟨Γ, ψ⟩) [⟨Γ, φ⟩] := by
    refine ⟨hin, (fun x hx => ?_), hS, (fun x hx => ?_), (fun x hx => ?_)⟩
    · obtain rfl := List.mem_singleton.mp hx; exact Ctx.In.refl Γ
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hx; exact WFF.stk_strip (hH ψ hψ)
    · obtain rfl := List.mem_singleton.mp hx; exact WFF.stk_strip hφ
  have hc := Der.Raw.claim hB h5 hN d I
  have hst : Hyp.strip (⟨Γ, φ⟩ : Hyp σ) = ⟨Γ, φ⟩ := WFF.strip_of_stk hφ
  have hpk : Packs Γ (H.map fun ψ => ⟨Γ, ψ⟩) [⟨Γ, φ⟩] Γ
      ((WFF.conj H).imp (WFF.disj ([φ] ++ []))) := by
    refine .body rfl ?_ ?_ (by rw [hf, Tree.kids_of_root hroot]; exact .nil)
    · rw [Hyps.at_here hH]; exact Emb.here_all H
    · rw [Hyps.at_cons_of _ _ (by rw [hst]), hst]
      exact .cons (Emb.of_wk (Ctx.In.refl Γ) (Ctx.Inc.refl Γ) (WFF.wk_refl φ)) .nil
  have hP : PathOK Γ Γ := ⟨hL, fun q hq => by rw [hroot q hq]; exact List.nil_suffix,
    fun _ _ _ => rfl, rfl⟩
  have h0 := LinPr.addHyps (H' := H.map fun ψ => ⟨Γ, ψ⟩) (fun _ h => by cases h)
    (fun _ h => by cases h) (hc Γ _ hpk hP hf)
  have h1 := LinPr.imp_elim h0 (LinPr.conj_intro hL H fun ψ hψ =>
    LinPr.hyp hL (List.mem_map.mpr ⟨ψ, hψ, rfl⟩))
  refine LinPr.disj_elim hin h1 fun δ hδ => ?_
  simp only [List.append_nil, List.mem_singleton] at hδ
  subst hδ
  exact LinPr.hyp hL List.mem_cons_self

/-- ⭐⭐⭐**Linear proofs, Stage A, public form**: hypotheses at the root of a one-place context. -/
theorem Proof.linear_hyps {Γ : Ctx} {H : List (WFF σ Γ)} {φ : WFF σ Γ}
    (hroot : ∀ q, Γ.tree.Has q → q = []) (hf : Γ.focus = []) (hS : Γ.tree.StkRoots)
    (hH : ∀ ψ ∈ H, ψ.Stk) (hφ : φ.Stk) (p : Proof σ Γ (H.map HypAt.here) φ) :
    LinPr Γ (H.map fun ψ => ⟨Γ, ψ⟩) φ := by
  have e : (H.map HypAt.here).map HypOn.toHyp = H.map fun ψ => (⟨Γ, ψ⟩ : Hyp σ) := by
    rw [List.map_map]; rfl
  exact Proof.Img.linear hB h5 hN hroot hf hS hH hφ
    (p.toImg.addHyps (fun x hx => e ▸ hx) (e ▸ HypsIn.toHyp _))

/-- ⭐⭐⭐**Linear proofs, Stage A**: for the weak systems without B and 5, a stacked theorem at a
    one-place context with stacked roots has a proof all of whose contexts are linear. -/
theorem Proof.linear {Γ : Ctx} {φ : WFF σ Γ} (hroot : ∀ q, Γ.tree.Has q → q = [])
    (hf : Γ.focus = []) (hS : Γ.tree.StkRoots) (hφ : φ.Stk) (p : Proof σ Γ [] φ) :
    LinPr Γ [] φ :=
  Proof.Img.linear (H := []) hB h5 hN hroot hf hS (fun _ h => by cases h) hφ p.toImg

end Main

end V14
