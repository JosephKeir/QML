import QML.QML_v12m_OBEdgeAbs

/-!
# QML v12m — an edge's theory: a complete type possible at the parent

D-b′ piece 4 (docs §12.101 3).  An edge's theory `Me` (in the edge's language, the child with the
parent as home) is ⭐`EdgeType`: complete, and every finite part of it is possible at the parent
(**(Refl)**: `◇∃t.(C ∧ κ⋀Δ) ∈ Mx`, with `C` the edge's commitments and `κ` the reading into the
parent's view, `edgePoss`).  No rule is applied at the edge's language to state it.

* ⭐`EdgeType.consistent`: an edge type is consistent (a derivation of `⊥` read through `κ` at the
  parent contradicts (Refl)).  So it is maximal consistent (⭐`EdgeType.isMCS`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

/-- The conjunction of a list. -/
def eConj {Γ : Ctx} : List (WFF σ Γ 0) → WFF σ Γ 0
  | [] => .top
  | φ :: Δ => φ.and (eConj Δ)

/-- A conjunction proves its members. -/
def Proof.ofEConj {Γ : Ctx} {E : List (WFF σ Γ 0)} :
    {Δ : List (WFF σ Γ 0)} → Proof σ Γ E (eConj Δ) → Proofs σ Γ E Δ
  | [], _ => .nil
  | _ :: _, p => .cons (.and_elim_l p) (Proof.ofEConj (.and_elim_r p))

/-- The reading keeps the parent's homes, the identity's. -/
theorem edgeKap_home (H : Ctx) (c : ℕ) (L : List Entry) (ed : ℕ → SubE σ (kTgt H c L))
    (pw : ℕ → Option VarSymb) : ∀ (l : List Entry) (hU : ModalSys.upOn = true),
      (edgeKap H c L ed pw l).home hU = SubstStack.id σ (kTgt H c L).home
  | [], _ => rfl
  | .decl _ :: l, hU => edgeKap_home H c L ed pw l hU
  | .wit _ :: l, hU => edgeKap_home H c L ed pw l hU

theorem ctxOfE_linked (l : List Entry) : (ctxOfE l).linked = false := by
  rw [ctxOfE_eq]
  exact ctxOfW_linked _ _

/-- ⭐**`Proof.subst`'s `⇑` conditions hold for the reading**: the parent is home on both sides,
    every level present. -/
theorem upOK_edgeKap {H : Ctx} [H.NoSlots] {c : ℕ} {L : List Entry}
    {ed : ℕ → SubE σ (kTgt H c L)} {pw : ℕ → Option VarSymb}
    (hU : ModalSys.upOn = true) :
    Subst.UpOK ((ctxOfE L).withHome H) (edgeKap H c L ed pw L) hU where
  T := ModalSys.noT_of_upOn hU
  F := ModalSys.noFour_of_upOn hU
  slots := Ctx.withHome_slotsFrom.homes hU
  fresh := Ctx.NoSlots.upFreshH hU
  present := by
    change Subst.PresentC H ((edgeKap H c L ed pw L).home hU)
    rw [edgeKap_home]
    exact Subst.presentC_id H H (Ctx.HomeIncl.refl H)
  linked := Subst.linkedSub_of_not (ctxOfE_linked L)

/-- ⭐**An edge type** (§12.101 3): complete, and every finite part possible at the parent. -/
structure EdgeType {H : Ctx} [H.NoSlots] {c : ℕ} (hc : H.boxIn.RootFresh (.free c))
    {L : List Entry} {ed : ℕ → SubE σ (kTgt H c L)} {pw : ℕ → Option VarSymb}
    (hP : PullOk H L c ed pw)
    (C : WFF σ (kTgt H c L) 0) (Mx : Set (WFF σ H 0))
    (Me : Set (WFF σ ((ctxOfE L).withHome H) 0)) : Prop where
  compl : ∀ φ, φ ∈ Me ∨ φ.neg ∈ Me
  refl : ∀ Δ : List (WFF σ ((ctxOfE L).withHome H) 0), (∀ φ ∈ Δ, φ ∈ Me) →
    edgePoss hc hP C (eConj Δ) ∈ Mx

section

variable {H : Ctx} [H.Presented] {c : ℕ} {hc : H.boxIn.RootFresh (.free c)} {L : List Entry}
  {ed : ℕ → SubE σ (kTgt H c L)} {pw : ℕ → Option VarSymb}
  {hP : PullOk H L c ed pw} {C : WFF σ (kTgt H c L) 0}
  {Mx : Set (WFF σ H 0)} {Me : Set (WFF σ ((ctxOfE L).withHome H) 0)}

/-- ⭐**What the edge proves is impossible at the parent**: a derivation of `⊥` from `Δ` at the
    edge makes `□∀t.¬(C ∧ κ⋀Δ)` a theorem of the parent. -/
noncomputable def Proof.edgeRefute (hU : ModalSys.upOn = true)
    {Δ : List (WFF σ ((ctxOfE L).withHome H) 0)}
    (p : Proof σ ((ctxOfE L).withHome H) Δ .bot) :
    Proof σ H [] (WFF.box (WFF.all (etup L)
      (WFF.bindFree c hc Ctx.NoSlots.slots (etup L) (C.and (edgeRead hP (eConj Δ)))).neg)) :=
  letI : (kTgt H c L).Presented := Ctx.Presented.insertFree inferInstance c hc (etup L)
  have p₁ : Proof σ _ [eConj Δ] .bot := Proof.dischargeAll p (Proof.ofEConj (Proof.ax _))
  have p₂ := Proof.subst p₁ (edgeKap H c L ed pw L) (ok_edgeKap hP L (List.suffix_refl L))
    (coh_edgeKap hP L (List.suffix_refl L)) Ctx.NoSlots.slots (fun hU' => upOK_edgeKap hU')
  have p₃ : Proof σ (kTgt H c L) [] (C.and (edgeRead hP (eConj Δ))).neg :=
    .imp_intro (Proof.dischargeAll p₂ (.cons (.and_elim_r (.ax _)) .nil))
  have _ := hU
  Proof.K_box (Δ := []) (Proof.all_intro (Δ := []) c (etup L) hc p₃)

/-- ⭐**An edge type is consistent.** -/
theorem EdgeType.consistent (hU : ModalSys.upOn = true) (hMx : Theory.IsMCS Mx)
    (hE : EdgeType hc hP C Mx Me) : Theory.Consistent Me := by
  rintro ⟨Δ, hΔ, ⟨p⟩⟩
  exact (hMx.neg_mem_iff.mp (hE.refl Δ hΔ))
    (hMx.closed ⟨[], fun _ h => absurd h List.not_mem_nil, ⟨Proof.edgeRefute hU p⟩⟩)

/-- ⭐**An edge type is maximal consistent.** -/
theorem EdgeType.isMCS (hU : ModalSys.upOn = true) (hMx : Theory.IsMCS Mx)
    (hE : EdgeType hc hP C Mx Me) : Theory.IsMCS Me :=
  ⟨hE.consistent hU hMx, fun φ hφ => (hE.compl φ).resolve_right fun hn =>
    hφ ⟨[φ, φ.neg], fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ
      · exact Set.mem_insert _ _
      · rw [List.mem_singleton.mp hψ]
        exact Set.mem_insert_of_mem _ hn,
      ⟨.imp_elim (Proof.lookup (x := φ.neg) (List.mem_cons_of_mem _ List.mem_cons_self))
        (Proof.lookup List.mem_cons_self)⟩⟩⟩

end

end OBArrow

end V12M
