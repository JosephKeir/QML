import QML.QML_v14_LinRules

/-!
# QML v14 — linear trees: the propositional rules

The claim for the conclusion of each propositional rule and `goto` rule from its premises'
(`Claim.same`): the leaves of the principal formula's components, and a propositional step at
the packed context.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Rules on the same tree, as claims -/

/-- ⭐**A step on the same tree**, the places above in view. -/
theorem Claim.anc {S : Sq σ} {p : Pos} (hp : S.C.tree.Has p)
    (prems : List (List (Hyp σ) × List (Hyp σ)))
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
          (∀ LR ∈ LRs, LinPr P B (premBody ls rs bs LR)) → LinPr P B (WFF.disj (rs ++ bs)))
    (ih : ∀ D ∈ prems, Claim ⟨S.C, D.1, D.2⟩) : Claim S := by
  refine Claim.step hp (fun S' hS' => ?_) (localOK_anc prems hΔ hΘ key) fun S' hS' => ?_
  · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hS'
    exact PremOK.same (hΔ D hD) (hΘ D hD)
  · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hS'
    exact ih D hD

/-- ⭐**A step on the same tree.** -/
theorem Claim.same {S : Sq σ} {p : Pos} (hp : S.C.tree.Has p)
    (prems : List (List (Hyp σ) × List (Hyp σ)))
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
          (∀ LR ∈ LRs, LinPr P B (premBody ls rs bs LR)) → LinPr P B (WFF.disj (rs ++ bs)))
    (ih : ∀ D ∈ prems, Claim ⟨S.C, D.1, D.2⟩) : Claim S :=
  Claim.anc hp prems hΔ hΘ (fun P ls rs bs hf hP hl hls hrs =>
    let ⟨LRs, hF, hpr⟩ := key P ls rs bs hf hP hl hls hrs
    ⟨LRs, hF, fun B hin _ => hpr B hin⟩) ih

/-- Stacked hypotheses about one context, in front. -/
theorem Hyps.at_stk_list {Γ : Ctx} (L : List (WFF σ Γ)) (hL : ∀ φ ∈ L, φ.Stk)
    (Δ : List (Hyp σ)) (q : Pos) :
    Hyps.at (L.map (fun φ => (⟨Γ, φ⟩ : Hyp σ)) ++ Δ) q =
      (if Γ.focus = q then L.map (fun φ => (⟨Γ, φ⟩ : Hyp σ)) else []) ++ Hyps.at Δ q := by
  induction L with
  | nil => split_ifs <;> rfl
  | cons φ L ih =>
      rw [List.map_cons, List.cons_append, Hyps.at_cons_stk (hL φ List.mem_cons_self),
        ih fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ)]
      split_ifs <;> rfl

theorem Hyps.at_stk_ne {Γ : Ctx} (L : List (WFF σ Γ)) (hL : ∀ φ ∈ L, φ.Stk)
    (Δ : List (Hyp σ)) {q : Pos} (hq : q ≠ Γ.focus) :
    Hyps.at (L.map (fun φ => (⟨Γ, φ⟩ : Hyp σ)) ++ Δ) q = Hyps.at Δ q := by
  rw [Hyps.at_stk_list L hL, if_neg (Ne.symm hq)]
  rfl

theorem Hyps.at_stk_eq {Γ : Ctx} (L : List (WFF σ Γ)) (hL : ∀ φ ∈ L, φ.Stk)
    (Δ : List (Hyp σ)) :
    Hyps.at (L.map (fun φ => (⟨Γ, φ⟩ : Hyp σ)) ++ Δ) Γ.focus =
      L.map (fun φ => (⟨Γ, φ⟩ : Hyp σ)) ++ Hyps.at Δ Γ.focus := by
  rw [Hyps.at_stk_list L hL, if_pos rfl]

namespace LinPr

variable {Γ : Ctx} {B : List (Hyp σ)}

theorem conj_app {L ls : List (WFF σ Γ)} (hc : LinPr Γ B (WFF.conj ls))
    (hL : ∀ y ∈ L, LinPr Γ B y) : LinPr Γ B (WFF.conj (L ++ ls)) :=
  conj_intro hc.lin _ fun φ hφ => (List.mem_append.mp hφ).elim (hL φ) (conj_elim hc)

/-- ⭐**A disjunction with new disjuncts in front**: each new one gives the rest. -/
theorem disj_app (hin : HypsIn B Γ) {R M : List (WFF σ Γ)}
    (h : LinPr Γ B (WFF.disj (R ++ M))) (hR : ∀ z ∈ R, LinPr Γ (⟨Γ, z⟩ :: B) (WFF.disj M)) :
    LinPr Γ B (WFF.disj M) := by
  refine disj_elim hin h fun δ hδ => ?_
  rcases List.mem_append.mp hδ with hδ | hδ
  · exact hR δ hδ
  · exact disj_intro hδ (hyp h.lin List.mem_cons_self)

end LinPr

/-- The leaf of a principal hypothesis about the rule's place. -/
theorem leaf_of {C P : Ctx} {Δ : List (Hyp σ)} {ls : List (WFF σ P)} {x : Hyp σ} (hx : x ∈ Δ)
    (hls : List.Forall₂ (Emb C P) ls (Hyps.at Δ x.strip.1.focus)) :
    ∃ y ∈ ls, Emb C P y x.strip :=
  List.Forall₂.exists_of_mem_right hls (Hyps.mem_at hx rfl)

/-! ## The rules -/

/-- A hypothesis's strip lies in the tree with it. -/
theorem WFF.strip_in {C : Ctx} : ∀ {Γ : Ctx} (φ : WFF σ Γ), Γ.In C → φ.strip.1.In C
  | _, .goto _ _ φ, h => WFF.strip_in φ ⟨h.tree, h.sd⟩
  | _, .atom _, h => h
  | _, .eq _ _, h => h
  | _, .top, h => h
  | _, .bot, h => h
  | _, .and _ _, h => h
  | _, .or _ _, h => h
  | _, .imp _ _, h => h
  | _, .all _ _ _, h => h
  | _, .ex _ _ _, h => h
  | _, .nu _ _ _, h => h
  | _, .opn _ _ _, h => h

theorem Ctx.In.has_focus {Γ C : Ctx} (h : Γ.In C) : C.tree.Has Γ.focus :=
  h.tree.sk.has _ Γ.here

section Rules

variable {C Γ : Ctx} {Δ Θ : List (Hyp σ)}

/-- `∧L`. -/
theorem Claim.andL {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.and ψ⟩ ∈ Δ) (hΓ : Γ.In C) (hst : (φ.and ψ).Stk)
    (ih : Claim ⟨C, [φ, ψ].map (fun χ => (⟨Γ, χ⟩ : Hyp σ)) ++ Δ, Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  have hL : ∀ χ ∈ [φ, ψ], χ.Stk := by simpa using hst
  refine Claim.same (p := Γ.focus) hΓ.has_focus [([φ, ψ].map (fun χ => ⟨Γ, χ⟩) ++ Δ, Θ)]
    (fun D hD r hr => by
      obtain rfl := List.mem_singleton.mp hD
      exact Hyps.at_stk_ne _ hL Δ hr)
    (fun D hD _ _ => by obtain rfl := List.mem_singleton.mp hD; rfl) ?_
    (fun D hD => by obtain rfl := List.mem_singleton.mp hD; exact ih)
  intro P ls rs bs _ hP _ hls hrs
  obtain ⟨y, hy, hemb⟩ := leaf_of h hls
  obtain ⟨y₁, y₂, rfl, h₁, h₂⟩ := Emb.and hemb
  refine ⟨[([y₁, y₂], [])], .cons ⟨?_, hrs⟩ .nil, fun B _ hc hpr => ?_⟩
  · rw [Hyps.at_stk_eq _ hL]
    exact .cons h₁ (.cons h₂ hls)
  · have hyc := LinPr.conj_elim hc hy
    refine LinPr.imp_elim (hpr _ List.mem_cons_self) (LinPr.conj_app hc fun z hz => ?_)
    rcases List.mem_cons.mp hz with rfl | hz
    · exact LinPr.and_elim1 hyc
    · obtain rfl := List.mem_singleton.mp hz
      exact LinPr.and_elim2 hyc

/-- `∨L`. -/
theorem Claim.orL {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.or ψ⟩ ∈ Δ) (hΓ : Γ.In C) (hst : (φ.or ψ).Stk)
    (ih₁ : Claim ⟨C, [φ].map (fun χ => (⟨Γ, χ⟩ : Hyp σ)) ++ Δ, Θ⟩)
    (ih₂ : Claim ⟨C, [ψ].map (fun χ => (⟨Γ, χ⟩ : Hyp σ)) ++ Δ, Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  have hL₁ : ∀ χ ∈ [φ], χ.Stk := by simpa using hst.1
  have hL₂ : ∀ χ ∈ [ψ], χ.Stk := by simpa using hst.2
  refine Claim.same (p := Γ.focus) hΓ.has_focus
    [([φ].map (fun χ => ⟨Γ, χ⟩) ++ Δ, Θ), ([ψ].map (fun χ => ⟨Γ, χ⟩) ++ Δ, Θ)]
    (fun D hD r hr => by
      rcases List.mem_pair.mp hD with rfl | rfl
      · exact Hyps.at_stk_ne _ hL₁ Δ hr
      · exact Hyps.at_stk_ne _ hL₂ Δ hr)
    (fun D hD _ _ => by rcases List.mem_pair.mp hD with rfl | rfl <;> rfl) ?_
    (fun D hD => by rcases List.mem_pair.mp hD with rfl | rfl; exacts [ih₁, ih₂])
  intro P ls rs bs _ hP _ hls hrs
  obtain ⟨y, hy, hemb⟩ := leaf_of h hls
  obtain ⟨y₁, y₂, rfl, h₁, h₂⟩ := Emb.or hemb
  refine ⟨[([y₁], []), ([y₂], [])], .cons ⟨?_, hrs⟩ (.cons ⟨?_, hrs⟩ .nil),
    fun B hin hc hpr => ?_⟩
  · rw [Hyps.at_stk_eq _ hL₁]
    exact .cons h₁ hls
  · rw [Hyps.at_stk_eq _ hL₂]
    exact .cons h₂ hls
  · have hin' : ∀ z : WFF σ P, HypsIn (⟨P, z⟩ :: B) P := fun _ => hin.cons (Ctx.In.refl P)
    refine LinPr.or_elim (LinPr.conj_elim hc hy) ?_ ?_
    · exact LinPr.imp_elim (LinPr.cons hin (hpr _ List.mem_cons_self))
        (LinPr.conj_app (LinPr.cons hin hc) fun z hz => by
          obtain rfl := List.mem_singleton.mp hz
          exact LinPr.hyp hc.lin List.mem_cons_self)
    · exact LinPr.imp_elim (LinPr.cons hin (hpr _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (LinPr.conj_app (LinPr.cons hin hc) fun z hz => by
          obtain rfl := List.mem_singleton.mp hz
          exact LinPr.hyp hc.lin List.mem_cons_self)

/-- `→L`. -/
theorem Claim.impL {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.imp ψ⟩ ∈ Δ) (hΓ : Γ.In C) (hst : (φ.imp ψ).Stk)
    (ih₁ : Claim ⟨C, Δ, [φ].map (fun χ => (⟨Γ, χ⟩ : Hyp σ)) ++ Θ⟩)
    (ih₂ : Claim ⟨C, [ψ].map (fun χ => (⟨Γ, χ⟩ : Hyp σ)) ++ Δ, Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  have hL₁ : ∀ χ ∈ [φ], χ.Stk := by simpa using hst.1
  have hL₂ : ∀ χ ∈ [ψ], χ.Stk := by simpa using hst.2
  refine Claim.same (p := Γ.focus) hΓ.has_focus
    [(Δ, [φ].map (fun χ => ⟨Γ, χ⟩) ++ Θ), ([ψ].map (fun χ => ⟨Γ, χ⟩) ++ Δ, Θ)]
    (fun D hD r hr => by
      rcases List.mem_pair.mp hD with rfl | rfl
      · rfl
      · exact Hyps.at_stk_ne _ hL₂ Δ hr)
    (fun D hD r hr => by
      rcases List.mem_pair.mp hD with rfl | rfl
      · exact Hyps.at_stk_ne _ hL₁ Θ hr
      · rfl) ?_
    (fun D hD => by rcases List.mem_pair.mp hD with rfl | rfl; exacts [ih₁, ih₂])
  intro P ls rs bs _ hP _ hls hrs
  obtain ⟨y, hy, hemb⟩ := leaf_of h hls
  obtain ⟨y₁, y₂, rfl, h₁, h₂⟩ := Emb.imp hemb
  refine ⟨[([], [y₁]), ([y₂], [])], .cons ⟨hls, ?_⟩ (.cons ⟨?_, hrs⟩ .nil),
    fun B hin hc hpr => ?_⟩
  · rw [Hyps.at_stk_eq _ hL₁]
    exact .cons h₁ hrs
  · rw [Hyps.at_stk_eq _ hL₂]
    exact .cons h₂ hls
  · have hin' := hin.cons (x := ⟨P, y₁⟩) (Ctx.In.refl P)
    have hin'' := hin.cons (x := ⟨P, y₁.neg⟩) (Ctx.In.refl P)
    refine LinPr.byCases y₁ ?_ ?_
    · refine LinPr.imp_elim (LinPr.cons hin (hpr _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (LinPr.conj_app (LinPr.cons hin hc) fun z hz => ?_)
      obtain rfl := List.mem_singleton.mp hz
      exact LinPr.imp_elim (LinPr.conj_elim (LinPr.cons hin hc) hy)
        (LinPr.hyp hc.lin List.mem_cons_self)
    · refine LinPr.disj_app (R := [y₁]) hin''
        (LinPr.imp_elim (LinPr.cons hin (hpr _ List.mem_cons_self)) (LinPr.cons hin hc))
        fun z hz => ?_
      obtain rfl := List.mem_singleton.mp hz
      exact LinPr.bot_elim rfl _ (LinPr.imp_elim
        (LinPr.hyp hc.lin (List.mem_cons_of_mem _ List.mem_cons_self))
        (LinPr.hyp hc.lin List.mem_cons_self))

/-- `∧R`. -/
theorem Claim.andR {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.and ψ⟩ ∈ Θ) (hΓ : Γ.In C) (hst : (φ.and ψ).Stk)
    (ih₁ : Claim ⟨C, Δ, [φ].map (fun χ => (⟨Γ, χ⟩ : Hyp σ)) ++ Θ⟩)
    (ih₂ : Claim ⟨C, Δ, [ψ].map (fun χ => (⟨Γ, χ⟩ : Hyp σ)) ++ Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  have hL₁ : ∀ χ ∈ [φ], χ.Stk := by simpa using hst.1
  have hL₂ : ∀ χ ∈ [ψ], χ.Stk := by simpa using hst.2
  refine Claim.same (p := Γ.focus) hΓ.has_focus
    [(Δ, [φ].map (fun χ => ⟨Γ, χ⟩) ++ Θ), (Δ, [ψ].map (fun χ => ⟨Γ, χ⟩) ++ Θ)]
    (fun D hD _ _ => by rcases List.mem_pair.mp hD with rfl | rfl <;> rfl)
    (fun D hD r hr => by
      rcases List.mem_pair.mp hD with rfl | rfl
      · exact Hyps.at_stk_ne _ hL₁ Θ hr
      · exact Hyps.at_stk_ne _ hL₂ Θ hr) ?_
    (fun D hD => by rcases List.mem_pair.mp hD with rfl | rfl; exacts [ih₁, ih₂])
  intro P ls rs bs _ hP _ hls hrs
  obtain ⟨z, hz, hemb⟩ := leaf_of h hrs
  obtain ⟨z₁, z₂, rfl, h₁, h₂⟩ := Emb.and hemb
  refine ⟨[([], [z₁]), ([], [z₂])], .cons ⟨hls, ?_⟩ (.cons ⟨hls, ?_⟩ .nil),
    fun B hin hc hpr => ?_⟩
  · rw [Hyps.at_stk_eq _ hL₁]
    exact .cons h₁ hrs
  · rw [Hyps.at_stk_eq _ hL₂]
    exact .cons h₂ hrs
  · have hin₁ := hin.cons (x := ⟨P, z₁⟩) (Ctx.In.refl P)
    refine LinPr.disj_app (R := [z₁]) hin (LinPr.imp_elim (hpr _ List.mem_cons_self) hc)
      fun a ha => ?_
    obtain rfl := List.mem_singleton.mp ha
    refine LinPr.disj_app (R := [z₂]) hin₁ (LinPr.imp_elim (LinPr.cons hin
      (hpr _ (List.mem_cons_of_mem _ List.mem_cons_self))) (LinPr.cons hin hc)) fun b hb => ?_
    obtain rfl := List.mem_singleton.mp hb
    exact LinPr.disj_intro (List.mem_append_left _ hz)
      (LinPr.and_intro (LinPr.hyp hc.lin (List.mem_cons_of_mem _ List.mem_cons_self))
        (LinPr.hyp hc.lin List.mem_cons_self))

/-- `∨R`. -/
theorem Claim.orR {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.or ψ⟩ ∈ Θ) (hΓ : Γ.In C) (hst : (φ.or ψ).Stk)
    (ih : Claim ⟨C, Δ, [φ, ψ].map (fun χ => (⟨Γ, χ⟩ : Hyp σ)) ++ Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  have hL : ∀ χ ∈ [φ, ψ], χ.Stk := by simpa using hst
  refine Claim.same (p := Γ.focus) hΓ.has_focus [(Δ, [φ, ψ].map (fun χ => ⟨Γ, χ⟩) ++ Θ)]
    (fun D hD _ _ => by obtain rfl := List.mem_singleton.mp hD; rfl)
    (fun D hD r hr => by
      obtain rfl := List.mem_singleton.mp hD
      exact Hyps.at_stk_ne _ hL Θ hr) ?_
    (fun D hD => by obtain rfl := List.mem_singleton.mp hD; exact ih)
  intro P ls rs bs _ hP _ hls hrs
  obtain ⟨z, hz, hemb⟩ := leaf_of h hrs
  obtain ⟨z₁, z₂, rfl, h₁, h₂⟩ := Emb.or hemb
  refine ⟨[([], [z₁, z₂])], .cons ⟨hls, ?_⟩ .nil, fun B hin hc hpr => ?_⟩
  · rw [Hyps.at_stk_eq _ hL]
    exact .cons h₁ (.cons h₂ hrs)
  · refine LinPr.disj_app (R := [z₁, z₂]) hin (LinPr.imp_elim (hpr _ List.mem_cons_self) hc)
      fun a ha => ?_
    refine LinPr.disj_intro (List.mem_append_left _ hz) ?_
    rcases List.mem_pair.mp ha with rfl | rfl
    · exact LinPr.or_intro1 _ (LinPr.hyp hc.lin List.mem_cons_self)
    · exact LinPr.or_intro2 _ (LinPr.hyp hc.lin List.mem_cons_self)

/-- `→R`. -/
theorem Claim.impR {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.imp ψ⟩ ∈ Θ) (hΓ : Γ.In C) (hst : (φ.imp ψ).Stk)
    (ih : Claim ⟨C, [φ].map (fun χ => (⟨Γ, χ⟩ : Hyp σ)) ++ Δ,
      [ψ].map (fun χ => (⟨Γ, χ⟩ : Hyp σ)) ++ Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  have hL₁ : ∀ χ ∈ [φ], χ.Stk := by simpa using hst.1
  have hL₂ : ∀ χ ∈ [ψ], χ.Stk := by simpa using hst.2
  refine Claim.same (p := Γ.focus) hΓ.has_focus
    [([φ].map (fun χ => ⟨Γ, χ⟩) ++ Δ, [ψ].map (fun χ => ⟨Γ, χ⟩) ++ Θ)]
    (fun D hD r hr => by
      obtain rfl := List.mem_singleton.mp hD
      exact Hyps.at_stk_ne _ hL₁ Δ hr)
    (fun D hD r hr => by
      obtain rfl := List.mem_singleton.mp hD
      exact Hyps.at_stk_ne _ hL₂ Θ hr) ?_
    (fun D hD => by obtain rfl := List.mem_singleton.mp hD; exact ih)
  intro P ls rs bs _ hP _ hls hrs
  obtain ⟨z, hz, hemb⟩ := leaf_of h hrs
  obtain ⟨z₁, z₂, rfl, h₁, h₂⟩ := Emb.imp hemb
  refine ⟨[([z₁], [z₂])], .cons ⟨?_, ?_⟩ .nil, fun B hin hc hpr => ?_⟩
  · rw [Hyps.at_stk_eq _ hL₁]
    exact .cons h₁ hls
  · rw [Hyps.at_stk_eq _ hL₂]
    exact .cons h₂ hrs
  · have hin₁ := hin.cons (x := ⟨P, z₁⟩) (Ctx.In.refl P)
    refine LinPr.byCases z₁ ?_ ?_
    · refine LinPr.disj_app (R := [z₂]) hin₁ (LinPr.imp_elim
        (LinPr.cons hin (hpr _ List.mem_cons_self)) (LinPr.conj_app (LinPr.cons hin hc)
          fun a ha => by
            obtain rfl := List.mem_singleton.mp ha
            exact LinPr.hyp hc.lin List.mem_cons_self)) fun b hb => ?_
      obtain rfl := List.mem_singleton.mp hb
      refine LinPr.disj_intro (List.mem_append_left _ hz) (LinPr.imp_intro ?_)
      exact LinPr.hyp hc.lin (List.mem_cons_of_mem _ List.mem_cons_self)
    · refine LinPr.disj_intro (List.mem_append_left _ hz) (LinPr.imp_intro ?_)
      exact LinPr.bot_elim rfl _ (LinPr.imp_elim
        (LinPr.hyp hc.lin (List.mem_cons_of_mem _ List.mem_cons_self))
        (LinPr.hyp hc.lin List.mem_cons_self))

/-- `⊥L`. -/
theorem Claim.botL (h : ⟨Γ, (.bot : WFF σ Γ)⟩ ∈ Δ) (hΓ : Γ.In C) : Claim ⟨C, Δ, Θ⟩ := by
  refine Claim.same (p := Γ.focus) hΓ.has_focus [] (fun _ h => by cases h)
    (fun _ h => by cases h) ?_ (fun _ h => by cases h)
  intro P ls rs bs _ hP _ hls _
  obtain ⟨y, hy, hemb⟩ := leaf_of h hls
  obtain rfl := Emb.bot hemb
  exact ⟨[], .nil, fun B _ hc _ => LinPr.bot_elim rfl _ (LinPr.conj_elim hc hy)⟩

/-- `⊤R`. -/
theorem Claim.topR (h : ⟨Γ, (.top : WFF σ Γ)⟩ ∈ Θ) (hΓ : Γ.In C) : Claim ⟨C, Δ, Θ⟩ := by
  refine Claim.same (p := Γ.focus) hΓ.has_focus [] (fun _ h => by cases h)
    (fun _ h => by cases h) ?_ (fun _ h => by cases h)
  intro P ls rs bs _ hP _ _ hrs
  obtain ⟨z, hz, hemb⟩ := leaf_of h hrs
  obtain rfl := Emb.top hemb
  exact ⟨[], .nil, fun B _ hc _ => LinPr.disj_intro (List.mem_append_left _ hz)
    (LinPr.top_intro hc.lin)⟩

/-- `gotoL`: the new hypothesis has the principal's strip. -/
theorem Claim.gotoL {t : Pos} {ha : Γ.tree.Arrow Γ.focus t} {φ : WFF σ (Γ.goto t ha)}
    (h : ⟨Γ, .goto t ha φ⟩ ∈ Δ) (hΓ : Γ.In C)
    (ih : Claim ⟨C, ⟨Γ.goto t ha, φ⟩ :: Δ, Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  have hs : Hyp.strip (⟨Γ.goto t ha, φ⟩ : Hyp σ) = Hyp.strip (⟨Γ, .goto t ha φ⟩ : Hyp σ) := rfl
  refine Claim.same (p := (Hyp.strip (⟨Γ, .goto t ha φ⟩ : Hyp σ)).1.focus)
    (WFF.strip_in _ hΓ).has_focus [(⟨Γ.goto t ha, φ⟩ :: Δ, Θ)]
    (fun D hD r hr => by
      obtain rfl := List.mem_singleton.mp hD
      exact Hyps.at_cons_ne _ _ (hs ▸ fun e => hr e.symm))
    (fun D hD _ _ => by obtain rfl := List.mem_singleton.mp hD; rfl) ?_
    (fun D hD => by obtain rfl := List.mem_singleton.mp hD; exact ih)
  intro P ls rs bs _ hP _ hls hrs
  obtain ⟨y, hy, hemb⟩ := leaf_of h hls
  refine ⟨[([y], [])], .cons ⟨?_, hrs⟩ .nil, fun B _ hc hpr => ?_⟩
  · rw [Hyps.at_cons_of _ _ (hs ▸ rfl), hs]
    exact .cons hemb hls
  · refine LinPr.imp_elim (hpr _ List.mem_cons_self) (LinPr.conj_app hc fun z hz => ?_)
    obtain rfl := List.mem_singleton.mp hz
    exact LinPr.conj_elim hc hy

/-- `gotoR`. -/
theorem Claim.gotoR {t : Pos} {ha : Γ.tree.Arrow Γ.focus t} {φ : WFF σ (Γ.goto t ha)}
    (h : ⟨Γ, .goto t ha φ⟩ ∈ Θ) (hΓ : Γ.In C)
    (ih : Claim ⟨C, Δ, ⟨Γ.goto t ha, φ⟩ :: Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  have hs : Hyp.strip (⟨Γ.goto t ha, φ⟩ : Hyp σ) = Hyp.strip (⟨Γ, .goto t ha φ⟩ : Hyp σ) := rfl
  refine Claim.same (p := (Hyp.strip (⟨Γ, .goto t ha φ⟩ : Hyp σ)).1.focus)
    (WFF.strip_in _ hΓ).has_focus [(Δ, ⟨Γ.goto t ha, φ⟩ :: Θ)]
    (fun D hD _ _ => by obtain rfl := List.mem_singleton.mp hD; rfl)
    (fun D hD r hr => by
      obtain rfl := List.mem_singleton.mp hD
      exact Hyps.at_cons_ne _ _ (hs ▸ fun e => hr e.symm)) ?_
    (fun D hD => by obtain rfl := List.mem_singleton.mp hD; exact ih)
  intro P ls rs bs _ hP _ hls hrs
  obtain ⟨z, hz, hemb⟩ := leaf_of h hrs
  refine ⟨[([], [z])], .cons ⟨hls, ?_⟩ .nil, fun B hin hc hpr => ?_⟩
  · rw [Hyps.at_cons_of _ _ (hs ▸ rfl), hs]
    exact .cons hemb hrs
  · refine LinPr.disj_app (R := [z]) hin (LinPr.imp_elim (hpr _ List.mem_cons_self) hc)
      fun a ha => ?_
    obtain rfl := List.mem_singleton.mp ha
    exact LinPr.disj_intro (List.mem_append_left _ hz) (LinPr.hyp hc.lin List.mem_cons_self)

end Rules

/-! ## Identity on atoms -/

theorem WFF.IsAtom.stk_wk {Γ Γ' : Ctx} {φ : WFF σ Γ} (ha : φ.IsAtom) (h : Γ.Inc Γ') :
    (φ.wk h).Stk := by
  cases φ <;> trivial

theorem WFF.IsAtom.stk {Γ : Ctx} {φ : WFF σ Γ} (ha : φ.IsAtom) : φ.Stk := by
  cases φ <;> trivial

theorem WFF.IsAtom.wk {Γ Γ' : Ctx} {φ : WFF σ Γ} (h : Γ.Inc Γ') (ha : (φ.wk h).IsAtom) :
    φ.IsAtom := by
  cases φ <;> trivial

theorem WFF.IsAtom.wk_of {Γ Γ' : Ctx} {φ : WFF σ Γ} (ha : φ.IsAtom) (h : Γ.Inc Γ') :
    (φ.wk h).IsAtom := by
  cases φ <;> trivial

theorem WFF.IsAtom.heq {Γ Γ' : Ctx} (e : Γ = Γ') {φ : WFF σ Γ} {φ' : WFF σ Γ'} (h : HEq φ φ')
    (ha : φ.IsAtom) : φ'.IsAtom := by
  subst e; cases h; exact ha

section Ax

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-- ⭐**Leaves of atoms that read the same are the same.** -/
theorem Emb.inj_atom {C P : Ctx} {a b : WFF σ P} {x y : Hyp σ} (ha : Emb C P a x)
    (hb : Emb C P b y) (h : Hyp.Same C x y) (hat : x.2.IsAtom) (hP : PathOK C P)
    (hl : P.tree.at P.focus = C.tree.at P.focus) (hS : C.tree.StkRoots) : a = b := by
  obtain ⟨hx, h₁, e₁⟩ := ha
  obtain ⟨hy, h₂, e₂⟩ := hb
  have hs := h.eq
  simp only [Hyp.on, Sigma.mk.inj_iff] at hs
  obtain ⟨ec, eh⟩ := hs
  have hw : (a.wk h₁).Within (OffPath C P.focus) := by
    rw [e₁]
    exact WFF.within_of hB h5 _ (hat.stk_wk _) hS (offPath_region C P.focus)
      (not_offPath (h₁.focus ▸ List.suffix_refl _))
  have key : ∀ (Γ₂ : Ctx) (_ : x.1.on C hx = Γ₂) (h₂ : P.Inc Γ₂),
      HEq (a.wk h₁) (b.wk h₂) → a = b := by
    intro Γ₂ e h₂ he
    subst e
    exact WFF.wk_inj_path (Γ := x.1.on C hx) hB h5 hP hl rfl rfl h₁ h₂ (eq_of_heq he) hw
  exact key _ ec h₂ ((heq_of_eq e₁).trans (eh.trans (heq_of_eq e₂.symm)))

/-- ⭐**Identity on atoms.** -/
theorem Claim.ax {C : Ctx} {Δ Θ : List (Hyp σ)} {x y : Hyp σ} (hat : x.2.IsAtom) (hl : x ∈ Δ)
    (hr : y ∈ Θ) (h : Hyp.Same C x y) (hS : C.tree.StkRoots) : Claim ⟨C, Δ, Θ⟩ := by
  have hs := h.eq
  simp only [Hyp.on, Sigma.mk.inj_iff] at hs
  obtain ⟨ec, eh⟩ := hs
  have hyat : y.2.IsAtom := WFF.IsAtom.wk (Ctx.inc_on h.hy) (WFF.IsAtom.heq ec eh
    (hat.wk_of _))
  have hxs : Hyp.strip x = x := WFF.strip_of_stk hat.stk
  have hys : Hyp.strip y = y := WFF.strip_of_stk hyat.stk
  have hf := congrArg (fun Γ : Ctx => Γ.focus) ec.symm
  change y.1.focus = x.1.focus at hf
  refine Claim.same (p := x.1.focus) h.hx.has_focus [] (fun _ h => by cases h)
    (fun _ h => by cases h) ?_ (fun _ h => by cases h)
  intro P ls rs bs _ hP hl' hls hrs
  have hls' : List.Forall₂ (Emb C P) ls (Hyps.at Δ (Hyp.strip x).1.focus) := by
    rw [hxs]; exact hls
  have hrs' : List.Forall₂ (Emb C P) rs (Hyps.at Θ (Hyp.strip y).1.focus) := by
    rw [hys, hf]; exact hrs
  obtain ⟨a, ha, hea⟩ := leaf_of hl hls'
  obtain ⟨b, hb, heb⟩ := leaf_of hr hrs'
  rw [hxs] at hea
  rw [hys] at heb
  have hl'' : P.tree.at P.focus = C.tree.at P.focus := by
    rw [hea.focus]; exact hl'
  obtain rfl := Emb.inj_atom hB h5 hea heb h hat hP hl'' hS
  exact ⟨[], .nil, fun B _ hc _ => LinPr.disj_intro (List.mem_append_left _ hb)
    (LinPr.conj_elim hc ha)⟩

end Ax

end V14
