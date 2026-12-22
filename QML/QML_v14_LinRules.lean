import QML.QML_v14_LinLeaf

/-!
# QML v14 — linear trees: the rules' local facts

* `Claim S`: every packing of `S` at a root packed context has a linear proof.
* ⭐`Claim.step`: a rule's conclusion has it when its premises do, given the local fact at the
  rule's place (`descent`).
* ⭐`localOK_same`: the local fact for a rule that keeps the tree and adds hypotheses about the
  rule's place only: the premises' packings add leaves there, and the local fact is a
  propositional step at the packed context.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The claim, and a step -/

/-- ⭐**The claim for a sequent**: every packing at a root packed context is linearly provable. -/
def Claim (S : Sq σ) : Prop :=
  ∀ (P₀ : Ctx) (φ : WFF σ P₀), S.Packs P₀ φ → PathOK S.C P₀ → P₀.focus = [] → LinPr P₀ [] φ

/-- A root packed context is on the path through any tree. -/
theorem PathOK.root {C C' P : Ctx} (h : PathOK C P) (h0 : P.focus = []) (hsd : C.sd = C'.sd) :
    PathOK C' P :=
  ⟨h.lin, h.top, fun q hq hne => absurd (List.suffix_nil.mp (h0 ▸ h.top q hq)) (h0 ▸ hne),
    h.sd.trans hsd⟩

/-- ⭐⭐**A step**: the claim for a rule's conclusion from its premises'. -/
theorem Claim.step {S : Sq σ} {Ss : List (Sq σ)} {p : Pos} (hp : S.C.tree.Has p)
    (hS : ∀ S' ∈ Ss, PremOK S S' p) (hloc : LocalOK S Ss p) (ih : ∀ S' ∈ Ss, Claim S') :
    Claim S := by
  intro P₀ φ hπ hP h0
  obtain ⟨φs, hF, hpr⟩ := descent hS hp hloc hπ hP (h0 ▸ List.nil_suffix)
  have hA : AncOK S.C S.Δ [] P₀ := fun m hm hne =>
    absurd (List.suffix_nil.mp (h0 ▸ hm)) (h0 ▸ hne)
  have q := hpr [] (fun _ h => by cases h) hA
  refine LinPr.discharge (H := []) (fun _ h => by cases h) (fun _ h => h) (fun a ha => ?_) q
  obtain ⟨S', hS', hpa⟩ := List.Forall₂.exists_of_mem_right hF ha
  exact ih S' hS' P₀ a hpa (hP.root h0 (hS S' hS').inc.sd) h0

/-! ## Rules on the same tree -/

theorem Hyps.mem_at {Δ : List (Hyp σ)} {x : Hyp σ} (hx : x ∈ Δ) {q : Pos}
    (hf : x.strip.1.focus = q) : x.strip ∈ Hyps.at Δ q :=
  List.mem_filter.mpr ⟨List.mem_map_of_mem hx, by simp [hf]⟩

/-- The premise on the same tree agrees off the place. -/
theorem PremOK.same {S : Sq σ} {Δ' Θ' : List (Hyp σ)} {p : Pos}
    (hΔ : ∀ r, r ≠ p → Hyps.at Δ' r = Hyps.at S.Δ r)
    (hΘ : ∀ r, r ≠ p → Hyps.at Θ' r = Hyps.at S.Θ r) : PremOK S ⟨S.C, Δ', Θ'⟩ p :=
  have hr : ∀ r, ¬ p <:+ r → r ≠ p := fun _ h e => h (e ▸ List.suffix_refl _)
  ⟨Ctx.In.refl _, fun _ _ => rfl, fun _ _ => rfl, fun r h => hΔ r (hr r h),
    fun r h => hΘ r (hr r h)⟩

/-- Boxes on the same tree, the hypotheses the same off the place. -/
theorem Boxes.same {C : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} {P : Ctx} {cs : List ℕ}
    {bs : List (WFF σ P)} (h : Boxes C Δ Θ P cs bs)
    (hΔ : ∀ r, r ≠ P.focus → Hyps.at Δ' r = Hyps.at Δ r)
    (hΘ : ∀ r, r ≠ P.focus → Hyps.at Θ' r = Hyps.at Θ r) : Boxes C Δ' Θ' P cs bs := by
  have hr : ∀ b r, b :: P.focus <:+ r → r ≠ P.focus := fun _ _ h e => by
    have := (e ▸ h).length_le
    simp at this
  exact Boxes.mono' h fun b _ => ⟨Ctx.In.refl _, fun _ _ => rfl, fun _ _ => rfl,
    fun r h => hΔ r (hr b r h), fun r h => hΘ r (hr b r h)⟩

/-- A premise on the same tree, its new leaves `L`, `R` in front. -/
abbrev premBody {P : Ctx} (ls rs bs : List (WFF σ P)) (LR : List (WFF σ P) × List (WFF σ P)) :
    WFF σ P :=
  (WFF.conj (LR.1 ++ ls)).imp (WFF.disj ((LR.2 ++ rs) ++ bs))

/-- ⭐⭐**The local fact for rules on the same tree**, the places above in view: each premise
    adds hypotheses about the rule's place only; at each body there, leaves for them (`L`, `R`)
    and a step from the premises' bodies (`premBody`) to the conclusion's, with the left formulas
    of the places above as hypotheses (`AncOK`). -/
theorem localOK_anc {S : Sq σ} {p : Pos} (prems : List (List (Hyp σ) × List (Hyp σ)))
    (hΔ : ∀ D ∈ prems, ∀ r, r ≠ p → Hyps.at D.1 r = Hyps.at S.Δ r)
    (hΘ : ∀ D ∈ prems, ∀ r, r ≠ p → Hyps.at D.2 r = Hyps.at S.Θ r)
    (key : ∀ (P : Ctx) (ls rs bs : List (WFF σ P)), P.focus = p → PathOK S.C P →
      P.tree.at p = S.C.tree.at p → List.Forall₂ (Emb S.C P) ls (Hyps.at S.Δ p) →
      List.Forall₂ (Emb S.C P) rs (Hyps.at S.Θ p) →
      ∃ LRs : List (List (WFF σ P) × List (WFF σ P)),
        List.Forall₂ (fun D (LR : List (WFF σ P) × List (WFF σ P)) =>
          List.Forall₂ (Emb S.C P) (LR.1 ++ ls) (Hyps.at D.1 p) ∧
          List.Forall₂ (Emb S.C P) (LR.2 ++ rs) (Hyps.at D.2 p)) prems LRs ∧
        ∀ B : List (Hyp σ), HypsIn B P → AncOK S.C S.Δ B P → LinPr P B (WFF.conj ls) →
          (∀ LR ∈ LRs, LinPr P B (premBody ls rs bs LR)) → LinPr P B (WFF.disj (rs ++ bs))) :
    LocalOK S (prems.map fun D => ⟨S.C, D.1, D.2⟩) p := by
  intro P ls rs bs hf hP hl hls hrs hbs
  obtain ⟨LRs, hF, hpr⟩ := key P ls rs bs hf hP hl hls hrs
  refine ⟨LRs.map (premBody ls rs bs), ?_, fun H hin hA => ?_⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_imp_mem hF fun D hD LR h => ?_
    refine .body (hf ▸ hl) (hf ▸ h.1) (hf ▸ h.2) ?_
    have hbs' : S.Boxes P (S.C.tree.kids P.focus) bs := hf ▸ hbs
    exact Boxes.same hbs' (fun r hr => hΔ D hD r (hf ▸ hr)) (fun r hr => hΘ D hD r (hf ▸ hr))
  · have hB : HypsIn (⟨P, WFF.conj ls⟩ :: (LinPr.here P (LRs.map (premBody ls rs bs)) ++ H)) P :=
      (LinPr.hypsIn_here hin).cons (Ctx.In.refl P)
    refine LinPr.imp_intro (hpr _ hB (hA.mono (Tree.Le.refl _) rfl rfl fun x hx =>
      List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      (LinPr.hyp hP.lin List.mem_cons_self) fun LR hLR => ?_)
    exact LinPr.hyp hP.lin (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨LR, hLR, rfl⟩, rfl⟩)))

/-- ⭐**The local fact for rules on the same tree**, a propositional step at the packed context
    (`localOK_anc` without the places above). -/
theorem localOK_same {S : Sq σ} {p : Pos} (prems : List (List (Hyp σ) × List (Hyp σ)))
    (hΔ : ∀ D ∈ prems, ∀ r, r ≠ p → Hyps.at D.1 r = Hyps.at S.Δ r)
    (hΘ : ∀ D ∈ prems, ∀ r, r ≠ p → Hyps.at D.2 r = Hyps.at S.Θ r)
    (key : ∀ (P : Ctx) (ls rs bs : List (WFF σ P)), P.focus = p → PathOK S.C P →
      P.tree.at p = S.C.tree.at p → List.Forall₂ (Emb S.C P) ls (Hyps.at S.Δ p) →
      List.Forall₂ (Emb S.C P) rs (Hyps.at S.Θ p) →
      ∃ LRs : List (List (WFF σ P) × List (WFF σ P)),
        List.Forall₂ (fun D (LR : List (WFF σ P) × List (WFF σ P)) =>
          List.Forall₂ (Emb S.C P) (LR.1 ++ ls) (Hyps.at D.1 p) ∧
          List.Forall₂ (Emb S.C P) (LR.2 ++ rs) (Hyps.at D.2 p)) prems LRs ∧
        ∀ B : List (Hyp σ), HypsIn B P → LinPr P B (WFF.conj ls) →
          (∀ LR ∈ LRs, LinPr P B (premBody ls rs bs LR)) → LinPr P B (WFF.disj (rs ++ bs))) :
    LocalOK S (prems.map fun D => ⟨S.C, D.1, D.2⟩) p :=
  localOK_anc prems hΔ hΘ fun P ls rs bs hf hP hl hls hrs =>
    let ⟨LRs, hF, hpr⟩ := key P ls rs bs hf hP hl hls hrs
    ⟨LRs, hF, fun B hin _ => hpr B hin⟩

end V14
