import QML.QML_v12m_OBChain

/-!
# QML v12m — OB's chain is fair (docs §12.87)

What the limit needs of OB's chain (`obnet`), B's `FairChain` properties for OB's operations:

* ⭐`obnet_fwd_total`, ⭐`obnet_back_total`: every entry of a parent (of a child) is eventually
  committed along the forward (back) edge;
* ⭐`obnet_henk_ex`, `obnet_henk_negAll`: every existential, and every failing universal, of a
  node's theory eventually has a witness;
* ⭐`obnet_child_box`: every failing **up-local** `□ψ` of a node's theory eventually has a child
  refuting `ψ` (the fragment the network serves, §12.86 2).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

theorem OBNetSt.boxBody_box {Γ : Ctx} {ψ : WFF σ Γ.boxIn 0} (h : ψ.upReach = 0) :
    OBNetSt.boxBody (.box ψ) = some ψ := by
  simp [OBNetSt.boxBody, h]

section Fair

variable [Countable σ.FuncSyms] [Countable σ.RelSyms] [ModalSys.FourFalse] {l₀ : List Entry}
  {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (hU : ModalSys.upOn = true) (h₀ : Theory.IsMCS M₀)

include hU h₀

theorem obnet_live_mono {n m : ℕ} (hnm : n ≤ m) {k : Node} (h : (obnet M₀ n).Live k) :
    (obnet M₀ m).Live k :=
  (ext_obnet hU h₀ hnm).live k h

theorem obnet_lang_suffix {n m : ℕ} (hnm : n ≤ m) {k : Node} (h : (obnet M₀ n).Live k) :
    ((obnet M₀ n).st k).l <:+ ((obnet M₀ m).st k).l :=
  ((ext_obnet hU h₀ hnm).grows k h).suf

omit hU h₀ in
theorem realF_fcl (N : OBNetSt σ) (c : ℕ) (p : Node) :
    (N.realF (c :: p)).fcl (c :: p) =
      if (N.fcl (c :: p)).length < (N.st p).l.length then
        nextE (N.st p).l (N.fcl (c :: p)) :: N.fcl (c :: p)
      else N.fcl (c :: p) := by
  simp only [OBNetSt.realF]
  split_ifs
  · exact Function.update_self _ _ _
  · rfl

omit hU h₀ in
theorem realB_bcl (N : OBNetSt σ) (c : ℕ) (p : Node) :
    (N.realB (c :: p)).bcl (c :: p) =
      if (N.bcl (c :: p)).length < (N.st (c :: p)).l.length then
        nextE (N.st (c :: p)).l (N.bcl (c :: p)) :: N.bcl (c :: p)
      else N.bcl (c :: p) := by
  simp only [OBNetSt.realB]
  split_ifs
  · exact Function.update_self _ _ _
  · rfl

/-- ⭐**Every entry of a parent is eventually committed forward into a child.** -/
theorem obnet_fwd_total {n c : ℕ} {p : Node} (hk : (obnet M₀ n).Live (c :: p)) {r : ℕ}
    (hr : r < ((obnet M₀ n).st p).l.length) :
    ∃ m, n ≤ m ∧ r < ((obnet M₀ m).fcl (c :: p)).length := by
  have key : ∀ j, ∃ m, n ≤ m ∧ min j (r + 1) ≤ ((obnet M₀ m).fcl (c :: p)).length := by
    intro j
    induction j with
    | zero => exact ⟨n, le_rfl, by simp⟩
    | succ j ih =>
        obtain ⟨m, hnm, hm⟩ := ih
        by_cases hdone : r + 1 ≤ ((obnet M₀ m).fcl (c :: p)).length
        · exact ⟨m, hnm, (min_le_right _ _).trans hdone⟩
        obtain ⟨m', hm'm, hsch⟩ := obsched_after (σ := σ) (.inr (.inr (.inl (c :: p)))) m
        have hlm' := obnet_live_mono hU h₀ (hnm.trans hm'm) hk
        have hmono : ((obnet M₀ m).fcl (c :: p)).length ≤ ((obnet M₀ m').fcl (c :: p)).length :=
          ((ext_obnet hU h₀ hm'm).fcl _ (obnet_live_mono hU h₀ hnm hk)).length_le
        by_cases hdone' : r + 1 ≤ ((obnet M₀ m').fcl (c :: p)).length
        · exact ⟨m', hnm.trans hm'm, (min_le_right _ _).trans hdone'⟩
        have hlp : ((obnet M₀ n).st p).l.length ≤ ((obnet M₀ m').st p).l.length :=
          (obnet_lang_suffix hU h₀ (hnm.trans hm'm) hk.1).length_le
        have hlt : ((obnet M₀ m').fcl (c :: p)).length < ((obnet M₀ m').st p).l.length := by
          omega
        refine ⟨m' + 1, by omega, ?_⟩
        rw [obnet_succ_of hsch]
        simp only [OBNetSt.applyOp, if_pos hlm']
        rw [realF_fcl, if_pos hlt, List.length_cons]
        omega
  obtain ⟨m, hnm, hm⟩ := key (r + 1)
  exact ⟨m, hnm, by simp at hm; omega⟩

/-- ⭐**Every entry of a child is eventually committed back into its parent.** -/
theorem obnet_back_total {n c : ℕ} {p : Node} (hk : (obnet M₀ n).Live (c :: p)) {r : ℕ}
    (hr : r < ((obnet M₀ n).st (c :: p)).l.length) :
    ∃ m, n ≤ m ∧ r < ((obnet M₀ m).bcl (c :: p)).length := by
  have key : ∀ j, ∃ m, n ≤ m ∧ min j (r + 1) ≤ ((obnet M₀ m).bcl (c :: p)).length := by
    intro j
    induction j with
    | zero => exact ⟨n, le_rfl, by simp⟩
    | succ j ih =>
        obtain ⟨m, hnm, hm⟩ := ih
        by_cases hdone : r + 1 ≤ ((obnet M₀ m).bcl (c :: p)).length
        · exact ⟨m, hnm, (min_le_right _ _).trans hdone⟩
        obtain ⟨m', hm'm, hsch⟩ := obsched_after (σ := σ) (.inr (.inr (.inr (c :: p)))) m
        have hlm' := obnet_live_mono hU h₀ (hnm.trans hm'm) hk
        have hmono : ((obnet M₀ m).bcl (c :: p)).length ≤ ((obnet M₀ m').bcl (c :: p)).length :=
          ((ext_obnet hU h₀ hm'm).bcl _ (obnet_live_mono hU h₀ hnm hk)).length_le
        by_cases hdone' : r + 1 ≤ ((obnet M₀ m').bcl (c :: p)).length
        · exact ⟨m', hnm.trans hm'm, (min_le_right _ _).trans hdone'⟩
        have hlk : ((obnet M₀ n).st (c :: p)).l.length ≤ ((obnet M₀ m').st (c :: p)).l.length :=
          (obnet_lang_suffix hU h₀ (hnm.trans hm'm) hk).length_le
        have hlt :
            ((obnet M₀ m').bcl (c :: p)).length < ((obnet M₀ m').st (c :: p)).l.length := by
          omega
        refine ⟨m' + 1, by omega, ?_⟩
        rw [obnet_succ_of hsch]
        simp only [OBNetSt.applyOp, if_pos hlm']
        rw [realB_bcl, if_pos hlt, List.length_cons]
        omega
  obtain ⟨m, hnm, hm⟩ := key (r + 1)
  exact ⟨m, hnm, by simp at hm; omega⟩

/-- The Henkin round for an obligation whose existential is `∃A.χ`. -/
theorem obnet_henk_step {m : ℕ} {s : Node} (hlm : (obnet M₀ m).Live s) {l : List Entry}
    {φ : WFF σ (ctxOfE l) 0} (hsch : obsched m = .inl (s, ⟨l, φ⟩))
    (hsuf : l <:+ ((obnet M₀ m).st s).l)
    (hin : WFF.mono (ctxOfE_le_of_suffix hsuf) φ ∈ ((obnet M₀ m).st s).M) {A : VarType}
    {χ : WFF σ ((ctxOfE ((obnet M₀ m).st s).l).insert (.bnd 0) A) 1}
    (he : OBNetSt.exBody (WFF.mono (ctxOfE_le_of_suffix hsuf) φ) = some ⟨A, χ⟩) :
    (obnet M₀ (m + 1)).st s = ⟨.decl A :: ((obnet M₀ m).st s).l, complete
      (WFF.mono (ctxOfE_le_append [.decl A] ((obnet M₀ m).st s).l) '' ((obnet M₀ m).st s).M ∪
        {WFF.openFree ((obnet M₀ m).st s).l.length (ctxOfE_fresh le_rfl) Ctx.NoSlots.slots
          χ})⟩ := by
  rw [obnet_succ_of hsch]
  simp only [OBNetSt.applyOp, if_pos hlm, OBNetSt.henk, dif_pos hsuf, if_pos hin]
  rw [he]
  exact OBNetSt.setSt_self _ _ _

/-- ⭐**Every existential of a node's theory eventually has a witness.** -/
theorem obnet_henk_ex {n : ℕ} {s : Node} (hs : (obnet M₀ n).Live s) {A : VarType}
    {ψ : WFF σ ((ctxOfE ((obnet M₀ n).st s).l).insert (.bnd 0) A) 1}
    (hmem : WFF.ex A ψ ∈ ((obnet M₀ n).st s).M) :
    ∃ m, n ≤ m ∧ ∃ (hle : (ctxOfE ((obnet M₀ n).st s).l).Le (ctxOfE ((obnet M₀ m).st s).l))
      (c : ℕ) (hc : (ctxOfE ((obnet M₀ m).st s).l).ref (.root (.free c)) = some A),
      WFF.instantiate Ctx.NoSlots.slots (Term.eta (.root (.free c)) A hc)
        (WFF.mono (hle.insert _ A) ψ) ∈ ((obnet M₀ m).st s).M := by
  obtain ⟨m, hnm, hsch⟩ :=
    obsched_after (σ := σ) (.inl (s, ⟨((obnet M₀ n).st s).l, .ex A ψ⟩)) n
  have hlm := obnet_live_mono hU h₀ hnm hs
  have hsuf := obnet_lang_suffix hU h₀ hnm hs
  have hin : WFF.mono (ctxOfE_le_of_suffix hsuf) (WFF.ex A ψ) ∈ ((obnet M₀ m).st s).M :=
    ((ext_obnet hU h₀ hnm).grows s hs).sub _ hmem
  have hM := (good_obnet hU h₀ m).mcs s hlm
  obtain ⟨hS, -⟩ := complete_spec (henkin_consistent hM.1 (Theory.Derives.of_mem hin)
    (ctxOfE_fresh (l := ((obnet M₀ m).st s).l) le_rfl))
  have hst := obnet_henk_step hU h₀ hlm hsch hsuf hin
    (χ := WFF.mono ((ctxOfE_le_of_suffix hsuf).insert _ A) ψ) rfl
  refine ⟨m + 1, by omega, ?_⟩
  rw [hst]
  refine ⟨(ctxOfE_le_of_suffix hsuf).trans (ctxOfE_le_append [.decl A] _), _,
    Ctx.ref_insert_root _ _ A, ?_⟩
  refine hS (Or.inr ?_)
  rw [Set.mem_singleton_iff, ← WFF.instantiate_eta_openFree _ (ctxOfE_fresh le_rfl)
    Ctx.NoSlots.slots Ctx.NoSlots.slots, WFF.mono_mono]

/-- ⭐**Every failing universal of a node's theory eventually has a counter-instance.** -/
theorem obnet_henk_negAll {n : ℕ} {s : Node} (hs : (obnet M₀ n).Live s) {A : VarType}
    {ψ : WFF σ ((ctxOfE ((obnet M₀ n).st s).l).insert (.bnd 0) A) 1}
    (hmem : (WFF.all A ψ).neg ∈ ((obnet M₀ n).st s).M) :
    ∃ m, n ≤ m ∧ ∃ (hle : (ctxOfE ((obnet M₀ n).st s).l).Le (ctxOfE ((obnet M₀ m).st s).l))
      (a : Ann A) (t : Term σ (ctxOfE ((obnet M₀ m).st s).l) A a),
      (WFF.instantiate Ctx.NoSlots.slots t (WFF.mono (hle.insert _ A) ψ)).neg ∈
        ((obnet M₀ m).st s).M := by
  obtain ⟨m, hnm, hsch⟩ :=
    obsched_after (σ := σ) (.inl (s, ⟨((obnet M₀ n).st s).l, .imp (.all A ψ) .bot⟩)) n
  have hlm := obnet_live_mono hU h₀ hnm hs
  have hsuf := obnet_lang_suffix hU h₀ hnm hs
  have hin : WFF.mono (ctxOfE_le_of_suffix hsuf) (.imp (.all A ψ) .bot) ∈
      ((obnet M₀ m).st s).M :=
    ((ext_obnet hU h₀ hnm).grows s hs).sub _ hmem
  have hM := (good_obnet hU h₀ m).mcs s hlm
  have hex : Theory.Derives ((obnet M₀ m).st s).M
      (.ex A (WFF.mono ((ctxOfE_le_of_suffix hsuf).insert _ A) ψ).neg) :=
    ⟨[_], fun x hx => by rw [List.mem_singleton.mp hx]; exact hin, ⟨Proof.exNeg_of_negAll _⟩⟩
  obtain ⟨hS, -⟩ := complete_spec (henkin_consistent hM.1 hex
    (ctxOfE_fresh (l := ((obnet M₀ m).st s).l) le_rfl))
  have hst := obnet_henk_step hU h₀ hlm hsch hsuf hin
    (χ := (WFF.mono ((ctxOfE_le_of_suffix hsuf).insert _ A) ψ).neg) rfl
  refine ⟨m + 1, by omega, ?_⟩
  rw [hst]
  refine ⟨(ctxOfE_le_of_suffix hsuf).trans (ctxOfE_le_append [.decl A] _), _,
    Term.eta (.root (.free ((obnet M₀ m).st s).l.length)) A (Ctx.ref_insert_root _ _ A), ?_⟩
  refine hS (Or.inr ?_)
  rw [Set.mem_singleton_iff, ← WFF.instantiate_eta_openFree _ (ctxOfE_fresh le_rfl)
    Ctx.NoSlots.slots Ctx.NoSlots.slots]
  change _ = (WFF.instantiate _ _ (WFF.mono _ (WFF.mono _ ψ))).neg
  rw [WFF.mono_mono]

/-- ⭐**Every failing up-local `□ψ` of a node's theory eventually has a child refuting `ψ`.** -/
theorem obnet_child_box {n : ℕ} {s : Node} (hs : (obnet M₀ n).Live s)
    {ψ : WFF σ (ctxOfE ((obnet M₀ n).st s).l).boxIn 0} (hψu : ψ.upReach = 0)
    (hψ : WFF.box ψ ∉ ((obnet M₀ n).st s).M) :
    ∃ m, n ≤ m ∧ ∃ (hsuf : ((obnet M₀ n).st s).l <:+ ((obnet M₀ m).st s).l)
      (M' : Set (WFF σ (ctxOfE (childEB ((obnet M₀ m).st s).l)) 0)),
      ¬ (obnet M₀ m).Live ((obnet M₀ m).nch s :: s) ∧
      (obnet M₀ (m + 1)).Live ((obnet M₀ m).nch s :: s) ∧
      (obnet M₀ (m + 1)).st ((obnet M₀ m).nch s :: s) = ⟨childEB ((obnet M₀ m).st s).l, M'⟩ ∧
      (obnet M₀ (m + 1)).fcl ((obnet M₀ m).nch s :: s) = ((obnet M₀ m).st s).l ∧
      (obnet M₀ (m + 1)).fmap ((obnet M₀ m).nch s :: s) = ofRen obChildF ∧
      (obnet M₀ (m + 1)).fwit ((obnet M₀ m).nch s :: s) = birthWit ((obnet M₀ m).st s).l ∧
      obChildArrowW ((obnet M₀ m).st s).l
        (WFF.mono (ctxOfE_le_of_suffix hsuf).boxIn ψ).neg ∈ M' := by
  obtain ⟨m, hnm, hsch⟩ :=
    obsched_after (σ := σ) (.inr (.inl (s, ⟨((obnet M₀ n).st s).l, .box ψ⟩))) n
  have hlm := obnet_live_mono hU h₀ hnm hs
  have hsuf := obnet_lang_suffix hU h₀ hnm hs
  have hg := (ext_obnet hU h₀ hnm).grows s hs
  have hM := (good_obnet hU h₀ m).mcs s hlm
  have hnin : WFF.box (WFF.mono (ctxOfE_le_of_suffix hsuf).boxIn ψ) ∉ ((obnet M₀ m).st s).M :=
    fun h => hψ (mem_of_mono_mem _ ((good_obnet hU h₀ n).mcs s hs) hM hg.sub h)
  have hψu' : (WFF.mono (ctxOfE_le_of_suffix hsuf).boxIn ψ).upReach = 0 :=
    (WFF.upReach_mono _ ψ).trans hψu
  have hneg : (WFF.mono (ctxOfE_le_of_suffix hsuf).boxIn ψ).neg.upReach = 0 := by
    change max _ 0 = 0
    rw [hψu']
    rfl
  obtain ⟨hS, -⟩ := complete_spec (obchild_consistentW (ModalSys.noT_of_upOn hU) hM hneg
    (GNetSt.kDia_neg_of_not_box hM hnin))
  have hst : obnet M₀ (m + 1) = (obnet M₀ m).newChild s
      ⟨childEB ((obnet M₀ m).st s).l, complete (obSeed ((obnet M₀ m).st s).l
        ((obnet M₀ m).st s).M (WFF.mono (ctxOfE_le_of_suffix hsuf).boxIn ψ).neg)⟩
      (ofRen obChildF) (birthWit ((obnet M₀ m).st s).l) := by
    rw [obnet_succ_of hsch]
    simp only [OBNetSt.applyOp, if_pos hlm, OBNetSt.mkChild, dif_pos hsuf]
    rw [show WFF.mono (ctxOfE_le_of_suffix hsuf) (WFF.box ψ) =
      WFF.box (WFF.mono (ctxOfE_le_of_suffix hsuf).boxIn ψ) from rfl,
      OBNetSt.boxBody_box hψu']
    simp only [if_neg hnin]
  refine ⟨m, hnm, hsuf, _, OBNetSt.not_live_new s, ?_, ?_, ?_, ?_, ?_, hS (Or.inl rfl)⟩
  · rw [hst]
    exact (OBNetSt.live_newChild hlm _ _ _ _).mpr (Or.inr rfl)
  · rw [hst]
    exact Function.update_self _ _ _
  · rw [hst]
    exact Function.update_self _ _ _
  · rw [hst]
    exact Function.update_self _ _ _
  · rw [hst]
    exact Function.update_self _ _ _

end Fair

end OBArrow

end V12M
