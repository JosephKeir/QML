import QML.QML_v12m_OBOps
import QML.QML_v12m_GFair

/-!
# QML v12m — OB's chain of networks (docs §12.87)

A fair schedule of OB's operations (`obsched`: every operation recurs forever) applied from a
one-node network gives a chain of networks (`obnet`), each good (⭐`good_obnet`), later ones
extending earlier ones (⭐`ext_obnet`, `OBNetSt.Ext`): nodes stay live and grow, and both edges'
commitments only extend, keeping the maps on what they had committed.  G's `GFair` (the entry-list
chain) with B's two edges per child.

The limit's own requirements (B's `InjOk`, strong B's `BackXData`) are left to step E, whose
`BData` must first take witness maps and the up-local transfer (§12.86 3).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

/-! ## Committed declarations grow along suffixes -/

theorem ctxOfD_le_append : ∀ (l' l : List Entry), (ctxOfD l).Le (ctxOfD (l' ++ l))
  | [], l => Ctx.Le.refl _
  | e :: l', l => by
      refine (ctxOfD_le_append l' l).trans ?_
      cases e with
      | decl A => exact Ctx.le_insert (ctxOfD_fresh le_rfl).rf A
      | wit X => exact Ctx.Le.refl _

theorem ctxOfD_le_ofD {l l' : List Entry} (h : l <:+ l') : (ctxOfD l).Le (ctxOfD l') := by
  obtain ⟨e, rfl⟩ := h
  exact ctxOfD_le_append e l

/-- A committed declaration's root is older than the committed part's length. -/
theorem ctxOfD_rt_lt {cl : List Entry} {u : VarSymb} {U : VarType}
    (h : (ctxOfD cl).ref u = some U) :
    ∃ r, u.rt = .free r ∧ r < cl.length := by
  obtain ⟨r, R, hr, hR⟩ := ref_rtC (ctxOfD_flat cl) h
  refine ⟨r, hr, Nat.lt_of_not_le fun hge => ?_⟩
  rw [hr, (ctxOfD_fresh hge).ty _ rfl] at hR
  cases hR

/-- Committing the next entry keeps the map on the committed view's items. -/
theorem obrealMap_old {ts tt : GNodeSt σ} {cl : List Entry} {f : VarSymb → LEnt σ}
    {v : VarSymb} {T : VarType} (hv : (ctxOfD cl).boxIn v = some T) :
    obrealMap ts tt cl f v = f v := by
  obtain ⟨u, s, rfl, -, U, hU⟩ := boxIn_item (hf := ctxOfD_flat cl) hv
  unfold obrealMap
  cases nextE ts.l cl with
  | wit X => rfl
  | decl A =>
      obtain ⟨r, hr, hlt⟩ := ctxOfD_rt_lt hU
      refine obextF_old ?_ s
      rw [hr]
      exact fun h => by cases h; omega

/-- Committing the next entry keeps the witness map on the committed view's witnesses. -/
theorem obrealWit_old {ts tt : GNodeSt σ} {cl : List Entry} {fw : VarSymb → ℕ} {y : VarSymb}
    {X : VarType} (hy : (ctxOfD cl).boxIn.wit y = some X) : obrealWit ts tt cl fw y = fw y := by
  unfold obrealWit
  cases nextE ts.l cl with
  | wit X => rfl
  | decl A =>
      obtain ⟨r, hr, hlt⟩ := ctxOfD_rt_lt (Ctx.boxIn_wit.mp hy).2.2
      refine if_neg ?_
      rw [hr]
      exact fun h => by cases h; omega

namespace OBNetSt

/-! ## Extension -/

/-- ⭐`N'` extends `N`: live nodes stay live and grow, and both edges' commitments extend, keeping
    their maps on the committed declarations' view. -/
structure Ext (N N' : OBNetSt σ) : Prop where
  live : ∀ k, N.Live k → N'.Live k
  grows : ∀ k, N.Live k → GGrows (N.st k) (N'.st k)
  fcl : ∀ k, N.Live k → N.fcl k <:+ N'.fcl k
  fmap : ∀ k, N.Live k → ∀ v T, (ctxOfD (N.fcl k)).boxIn v = some T → N'.fmap k v = N.fmap k v
  fwit : ∀ k, N.Live k → ∀ y X, (ctxOfD (N.fcl k)).boxIn.wit y = some X →
    N'.fwit k y = N.fwit k y
  bcl : ∀ k, N.Live k → N.bcl k <:+ N'.bcl k
  bmap : ∀ k, N.Live k → ∀ v T, (ctxOfD (N.bcl k)).boxIn v = some T → N'.bmap k v = N.bmap k v
  bwit : ∀ k, N.Live k → ∀ y X, (ctxOfD (N.bcl k)).boxIn.wit y = some X →
    N'.bwit k y = N.bwit k y

theorem Ext.refl (N : OBNetSt σ) : Ext N N :=
  ⟨fun _ h => h, fun _ _ => GGrows.refl _, fun _ _ => List.suffix_refl _,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => List.suffix_refl _,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem Ext.trans {N N' N'' : OBNetSt σ} (h₁ : Ext N N') (h₂ : Ext N' N'') : Ext N N'' where
  live k hk := h₂.live k (h₁.live k hk)
  grows k hk := (h₁.grows k hk).trans (h₂.grows k (h₁.live k hk))
  fcl k hk := (h₁.fcl k hk).trans (h₂.fcl k (h₁.live k hk))
  fmap k hk v T hv :=
    (h₂.fmap k (h₁.live k hk) v T ((ctxOfD_le_ofD (h₁.fcl k hk)).boxIn v T hv)).trans
      (h₁.fmap k hk v T hv)
  fwit k hk y X hy :=
    (h₂.fwit k (h₁.live k hk) y X ((ctxOfD_le_ofD (h₁.fcl k hk)).boxIn.wit y X hy)).trans
      (h₁.fwit k hk y X hy)
  bcl k hk := (h₁.bcl k hk).trans (h₂.bcl k (h₁.live k hk))
  bmap k hk v T hv :=
    (h₂.bmap k (h₁.live k hk) v T ((ctxOfD_le_ofD (h₁.bcl k hk)).boxIn v T hv)).trans
      (h₁.bmap k hk v T hv)
  bwit k hk y X hy :=
    (h₂.bwit k (h₁.live k hk) y X ((ctxOfD_le_ofD (h₁.bcl k hk)).boxIn.wit y X hy)).trans
      (h₁.bwit k hk y X hy)

theorem Ext.setSt {N : OBNetSt σ} {s : Node} {t : GNodeSt σ} (hg : GGrows (N.st s) t) :
    Ext N (N.setSt s t) where
  live k hk := (live_setSt N s t k).mpr hk
  grows k _ := by
    by_cases hks : k = s
    · subst hks
      rw [setSt_self]
      exact hg
    · rw [setSt_ne _ _ hks]
      exact GGrows.refl _
  fcl _ _ := List.suffix_refl _
  fmap _ _ _ _ _ := rfl
  fwit _ _ _ _ _ := rfl
  bcl _ _ := List.suffix_refl _
  bmap _ _ _ _ _ := rfl
  bwit _ _ _ _ _ := rfl

/-- Recommitting a forward edge to an extension of its maps extends. -/
theorem Ext.setFwd {N : OBNetSt σ} {k : Node} {e : Entry} {f : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ}
    (hf : ∀ v T, (ctxOfD (N.fcl k)).boxIn v = some T → f v = N.fmap k v)
    (hfw : ∀ y X, (ctxOfD (N.fcl k)).boxIn.wit y = some X → fw y = N.fwit k y) :
    Ext N (N.setFwd k (e :: N.fcl k) f fw) where
  live k' hk := (live_setFwd _ _ _ _ _ k').mpr hk
  grows _ _ := GGrows.refl _
  fcl k' _ := by
    by_cases h : k' = k
    · subst h
      change N.fcl k' <:+ Function.update N.fcl k' _ k'
      rw [Function.update_self]
      exact List.suffix_cons _ _
    · change N.fcl k' <:+ Function.update N.fcl k _ k'
      rw [Function.update_of_ne h]
  fmap k' _ v T hv := by
    by_cases h : k' = k
    · subst h
      change Function.update N.fmap k' _ k' v = _
      rw [Function.update_self]
      exact hf v T hv
    · change Function.update N.fmap k _ k' v = _
      rw [Function.update_of_ne h]
  fwit k' _ y X hy := by
    by_cases h : k' = k
    · subst h
      change Function.update N.fwit k' _ k' y = _
      rw [Function.update_self]
      exact hfw y X hy
    · change Function.update N.fwit k _ k' y = _
      rw [Function.update_of_ne h]
  bcl _ _ := List.suffix_refl _
  bmap _ _ _ _ _ := rfl
  bwit _ _ _ _ _ := rfl

/-- Recommitting a back edge to an extension of its maps extends. -/
theorem Ext.setBack {N : OBNetSt σ} {k : Node} {e : Entry} {f : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ}
    (hf : ∀ v T, (ctxOfD (N.bcl k)).boxIn v = some T → f v = N.bmap k v)
    (hfw : ∀ y X, (ctxOfD (N.bcl k)).boxIn.wit y = some X → fw y = N.bwit k y) :
    Ext N (N.setBack k (e :: N.bcl k) f fw) where
  live k' hk := (live_setBack _ _ _ _ _ k').mpr hk
  grows _ _ := GGrows.refl _
  fcl _ _ := List.suffix_refl _
  fmap _ _ _ _ _ := rfl
  fwit _ _ _ _ _ := rfl
  bcl k' _ := by
    by_cases h : k' = k
    · subst h
      change N.bcl k' <:+ Function.update N.bcl k' _ k'
      rw [Function.update_self]
      exact List.suffix_cons _ _
    · change N.bcl k' <:+ Function.update N.bcl k _ k'
      rw [Function.update_of_ne h]
  bmap k' _ v T hv := by
    by_cases h : k' = k
    · subst h
      change Function.update N.bmap k' _ k' v = _
      rw [Function.update_self]
      exact hf v T hv
    · change Function.update N.bmap k _ k' v = _
      rw [Function.update_of_ne h]
  bwit k' _ y X hy := by
    by_cases h : k' = k
    · subst h
      change Function.update N.bwit k' _ k' y = _
      rw [Function.update_self]
      exact hfw y X hy
    · change Function.update N.bwit k _ k' y = _
      rw [Function.update_of_ne h]

theorem Ext.newChild {N : OBNetSt σ} {s : Node} (hs : N.Live s) (t : GNodeSt σ)
    (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) : Ext N (N.newChild s t f fw) := by
  have hold : ∀ k, N.Live k → k ≠ N.nch s :: s := fun k hk h => not_live_new s (h ▸ hk)
  refine ⟨fun k hk => (live_newChild hs t f fw k).mpr (Or.inl hk), fun k hk => ?_,
    fun k hk => ?_, fun k hk v _ _ => ?_, fun k hk y _ _ => ?_, fun k hk => ?_,
    fun k hk v _ _ => ?_, fun k hk y _ _ => ?_⟩
  · change GGrows (N.st k) (Function.update N.st _ t k)
    rw [Function.update_of_ne (hold k hk)]
    exact GGrows.refl _
  · change N.fcl k <:+ Function.update N.fcl _ _ k
    rw [Function.update_of_ne (hold k hk)]
  · change Function.update N.fmap _ _ k v = _
    rw [Function.update_of_ne (hold k hk)]
  · change Function.update N.fwit _ _ k y = _
    rw [Function.update_of_ne (hold k hk)]
  · change N.bcl k <:+ Function.update N.bcl _ _ k
    rw [Function.update_of_ne (hold k hk)]
  · change Function.update N.bmap _ _ k v = _
    rw [Function.update_of_ne (hold k hk)]
  · change Function.update N.bwit _ _ k y = _
    rw [Function.update_of_ne (hold k hk)]

/-! ## Each operation extends -/

theorem Ext.realF [ModalSys.FourFalse] (hwa : ModalSys.arrowWit = true) {N : OBNetSt σ}
    (hN : N.Good) {k : Node} (hk : N.Live k) : Ext N (N.realF k) := by
  match k with
  | [] => exact Ext.refl N
  | c :: p =>
      simp only [OBNetSt.realF]
      split_ifs with hlt
      · obtain ⟨_, hg, _⟩ :=
          obrealStep_ok hwa (hN.mcs p hk.1) (hN.mcs _ hk) (hN.fwd c p hk) hlt
        refine (Ext.setSt hg).trans (Ext.setFwd (fun v T hv => ?_) (fun y X hy => ?_))
        · exact obrealMap_old hv
        · exact obrealWit_old hy
      · exact Ext.refl N

theorem Ext.realB [ModalSys.FourFalse] (hwa : ModalSys.arrowWit = true) {N : OBNetSt σ}
    (hN : N.Good) {k : Node} (hk : N.Live k) : Ext N (N.realB k) := by
  match k with
  | [] => exact Ext.refl N
  | c :: p =>
      simp only [OBNetSt.realB]
      split_ifs with hlt
      · obtain ⟨_, hg, _⟩ :=
          obrealStep_ok hwa (hN.mcs _ hk) (hN.mcs p hk.1) (hN.back c p hk) hlt
        refine (Ext.setSt hg).trans (Ext.setBack (fun v T hv => ?_) (fun y X hy => ?_))
        · exact obrealMap_old hv
        · exact obrealWit_old hy
      · exact Ext.refl N

theorem Ext.henk {N : OBNetSt σ} (hN : N.Good) {s : Node} (hs : N.Live s) (o : OblE σ) :
    Ext N (N.henk s o) := by
  obtain ⟨l, φ⟩ := o
  simp only [OBNetSt.henk]
  split_ifs with h hm
  · split
    · rename_i A χ he
      exact Ext.setSt (GNetSt.henk_growE (hN.mcs s hs) (exBody_derives he hm)).2
    · exact Ext.refl N
  · exact Ext.refl N
  · exact Ext.refl N

theorem Ext.mkChild [ModalSys.FourFalse] {N : OBNetSt σ} {s : Node} (hs : N.Live s)
    (o : OblE σ) : Ext N (N.mkChild s o) := by
  obtain ⟨l, φ⟩ := o
  simp only [OBNetSt.mkChild]
  split_ifs with h
  · split
    · split_ifs
      · exact Ext.refl N
      · exact Ext.newChild hs _ _ _
    · exact Ext.refl N
  · exact Ext.refl N

/-! ## The operations, scheduled -/

/-- An operation: a Henkin witness or a child for an obligation at a node, or realising forward
    or back along a child's edges. -/
abbrev Op (σ : Signature) := (Node × OblE σ) ⊕ (Node × OblE σ) ⊕ Node ⊕ Node

instance : Nonempty (Op σ) := ⟨.inr (.inr (.inl []))⟩

open Classical in
/-- Perform one operation, at a live node only. -/
noncomputable def applyOp [ModalSys.FourFalse] (N : OBNetSt σ) : Op σ → OBNetSt σ
  | .inl (s, o) => if N.Live s then N.henk s o else N
  | .inr (.inl (s, o)) => if N.Live s then N.mkChild s o else N
  | .inr (.inr (.inl k)) => if N.Live k then N.realF k else N
  | .inr (.inr (.inr k)) => if N.Live k then N.realB k else N

theorem Good.applyOp [ModalSys.FourFalse] (hU : ModalSys.upOn = true) {N : OBNetSt σ}
    (hN : N.Good) (o : Op σ) : (N.applyOp o).Good := by
  have hwa := arrowWit_of_upOn hU
  rcases o with ⟨s, o⟩ | ⟨s, o⟩ | k | k
  · simp only [OBNetSt.applyOp]
    split_ifs with h
    · exact hN.henk h o
    · exact hN
  · simp only [OBNetSt.applyOp]
    split_ifs with h
    · exact hN.mkChild hU h o
    · exact hN
  · simp only [OBNetSt.applyOp]
    split_ifs with h
    · exact hN.realF hwa h
    · exact hN
  · simp only [OBNetSt.applyOp]
    split_ifs with h
    · exact hN.realB hwa h
    · exact hN

theorem Ext.applyOp [ModalSys.FourFalse] (hU : ModalSys.upOn = true) {N : OBNetSt σ}
    (hN : N.Good) (o : Op σ) : Ext N (N.applyOp o) := by
  have hwa := arrowWit_of_upOn hU
  rcases o with ⟨s, o⟩ | ⟨s, o⟩ | k | k
  · simp only [OBNetSt.applyOp]
    split_ifs with h
    · exact Ext.henk hN h o
    · exact Ext.refl N
  · simp only [OBNetSt.applyOp]
    split_ifs with h
    · exact Ext.mkChild h o
    · exact Ext.refl N
  · simp only [OBNetSt.applyOp]
    split_ifs with h
    · exact Ext.realF hwa hN h
    · exact Ext.refl N
  · simp only [OBNetSt.applyOp]
    split_ifs with h
    · exact Ext.realB hwa hN h
    · exact Ext.refl N

/-- The network of one world with theory `M₀`. -/
def init {l₀ : List Entry} (M₀ : Set (WFF σ (ctxOfE l₀) 0)) : OBNetSt σ where
  st := fun _ => ⟨l₀, M₀⟩
  nch := fun _ => 0
  fcl := fun _ => []
  fmap := fun _ _ => .inl (.root (.free 0))
  fwit := fun _ _ => 0
  bcl := fun _ => []
  bmap := fun _ _ => .inl (.root (.free 0))
  bwit := fun _ _ => 0

theorem init_live {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)} :
    ∀ {k : Node}, (init M₀).Live k → k = []
  | [], _ => rfl
  | _ :: _, h => absurd h.2 (Nat.not_lt_zero _)

theorem Good.init {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (h : Theory.IsMCS M₀) :
    (init M₀).Good :=
  ⟨fun _ _ => h, fun _ _ hk => absurd (init_live hk) (by simp),
    fun _ _ hk => absurd (init_live hk) (by simp)⟩

end OBNetSt

section Chain

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- An enumeration of the operations. -/
noncomputable def enumObOp : ℕ → OBNetSt.Op σ :=
  Classical.choose (exists_surjective_nat (OBNetSt.Op σ))

theorem enumObOp_surjective : Function.Surjective (enumObOp (σ := σ)) :=
  Classical.choose_spec (exists_surjective_nat (OBNetSt.Op σ))

/-- ⭐The schedule: round `n` performs operation `n.unpair.1`, so each recurs forever. -/
noncomputable def obsched (n : ℕ) : OBNetSt.Op σ := enumObOp n.unpair.1

theorem obsched_after (o : OBNetSt.Op σ) (m : ℕ) : ∃ n, m ≤ n ∧ obsched n = o := by
  obtain ⟨e, he⟩ := enumObOp_surjective o
  refine ⟨Nat.pair e m, Nat.right_le_pair e m, ?_⟩
  simp [obsched, Nat.unpair_pair, he]

variable [ModalSys.FourFalse]

/-- ⭐**The chain of OB networks** from a root theory `M₀`. -/
noncomputable def obnet {l₀ : List Entry} (M₀ : Set (WFF σ (ctxOfE l₀) 0)) : ℕ → OBNetSt σ
  | 0 => OBNetSt.init M₀
  | n + 1 => (obnet M₀ n).applyOp (obsched n)

/-- ⭐Every network of the chain is good. -/
theorem good_obnet (hU : ModalSys.upOn = true) {l₀ : List Entry}
    {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (h : Theory.IsMCS M₀) : ∀ n, (obnet M₀ n).Good
  | 0 => OBNetSt.Good.init h
  | n + 1 => (good_obnet hU h n).applyOp hU (obsched n)

/-- ⭐Along the chain, later networks extend earlier ones. -/
theorem ext_obnet (hU : ModalSys.upOn = true) {l₀ : List Entry}
    {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (h : Theory.IsMCS M₀) {n m : ℕ} (hnm : n ≤ m) :
    OBNetSt.Ext (obnet M₀ n) (obnet M₀ m) := by
  induction hnm with
  | refl => exact OBNetSt.Ext.refl _
  | step _ ih => exact ih.trans (OBNetSt.Ext.applyOp hU (good_obnet hU h _) _)

theorem obnet_succ_of {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)} {n : ℕ}
    {o : OBNetSt.Op σ} (h : obsched n = o) :
    obnet M₀ (n + 1) = (obnet M₀ n).applyOp o := by
  rw [← h]
  rfl

end Chain

end OBArrow

end V12M
