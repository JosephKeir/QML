import QML.QML_v12m_OBRealStep

/-!
# QML v12m — B's network on entry lists, with `◇⁰` and `⇑` (stage 4; docs §12.80, §12.84)

Weak B with `◇⁰` needs node languages with witness roots, as the growing tree has (`GNodeSt`,
`ctxOfE`).  B's own network (`BArrow.NetSt`) is shared with strong B, which keeps `◇⁰` off, so
weak B gets a **parallel network** (user, 2026-12-01; clean-up list): B's shape, a tree whose
every child has two edges, on G's nodes.

* `OBFwdData`: an OB edge.  Its source is the committed declarations `ctxOfD cl`
  (`QML_v12m_OBDecl`), its transfer up-local (`OBTransferW`, §12.81 2), its maps an item map
  and a witness map, as G's `□`-edges.  With `◇⁰` on, a `◇_x` obligation is met by a `□`-child
  and `x`'s witness root (§12.80), so every OB edge is a `□`-edge.
* It survives growth at either end (`OBFwdData.grow_tgt`, `grow_src`), and committing a witness
  entry changes nothing (⭐`OBFwdData.wit`).
* `OBNetSt`: nodes are `GNodeSt`; a child `k` of `p` has a **forward edge** `p → k` (`fcl`,
  `fmap`, `fwit`) and a **back edge** `k → p` (`bcl`, `bmap`, `bwit`).  Under B the converse of
  a `□`-arrow is one, so both are OB edges.
* `OBNetSt.Good`: maximal consistent theories at live nodes, and both edges at every live child.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

/-! ## The transfer under growth -/

/-- A growing target keeps the up-local transfer. -/
theorem OBTransferW.mono_tgt {Γ : Ctx} {M : Set (WFF σ Γ 0)} {Γs : Ctx} [Γs.Flat]
    {hle : Γs.Le Γ} {Γt Γt' : Ctx} [Γt.Flat] [Γt'.Flat] (h : Γt.Le Γt') {N : Set (WFF σ Γt 0)}
    {N' : Set (WFF σ Γt' 0)} (hN : ∀ φ ∈ N, WFF.mono h φ ∈ N')
    {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ} {hf : EntOk Γs.boxIn Γt f}
    {hw : WitOkE Γs Γt fw} (htr : OBTransferW M Γs hle N f fw hf hw) :
    OBTransferW M Γs hle N' f fw (hf.le h) (witOkE_le hw h) := by
  intro ψ hψu hψ
  have h' := hN _ (htr ψ hψu hψ)
  rw [WFF.mono_subst] at h'
  rwa [WFF.subst_congr _ _ _ (ok_eSW (hf.le h) (witOkE_le hw h)) _
    (coh_eSW (hf.le h) (witOkE_le hw h)) _ _ (sim_eSW_mono h hf) ψ] at h'

/-- A source growing conservatively keeps the up-local transfer. -/
theorem OBTransferW.mono_src {Γ Γ' : Ctx} (h : Γ.Le Γ') {M : Set (WFF σ Γ 0)}
    (hM : Theory.IsMCS M) {M' : Set (WFF σ Γ' 0)} (hM' : Theory.IsMCS M')
    (hsub : ∀ φ ∈ M, WFF.mono h φ ∈ M') {Γs : Ctx} [Γs.Flat] {hle : Γs.Le Γ} {Γt : Ctx}
    [Γt.Flat] {N : Set (WFF σ Γt 0)} {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ}
    {hf : EntOk Γs.boxIn Γt f} {hw : WitOkE Γs Γt fw} (htr : OBTransferW M Γs hle N f fw hf hw) :
    OBTransferW M' Γs (hle.trans h) N f fw hf hw := by
  intro ψ hψu hψ
  refine htr ψ hψu (mem_of_mono_mem h hM hM' hsub ?_)
  rwa [WFF.mono_mono]

/-! ## An OB edge -/

/-- ⭐**An OB edge** from `tp` to `tk`: `tp`'s entries `cl` are committed, their declarations
    (`ctxOfD cl`) by the item map `f`, the `□` view's witnesses at the target's witness roots
    `fw`, with the up-local transfer. -/
def OBFwdData (tp tk : GNodeSt σ) (cl : List Entry) (f : VarSymb → LEnt σ)
    (fw : VarSymb → ℕ) : Prop :=
  ∃ (hsuf : cl <:+ tp.l) (hf : EntOk (ctxOfD cl).boxIn (ctxOfE tk.l) f)
    (hw : WitOkE (ctxOfD cl) (ctxOfE tk.l) fw),
    OBTransferW tp.M (ctxOfD cl) (ctxOfD_le_of_suffix hsuf) tk.M f fw hf hw

theorem OBFwdData.grow_tgt {tp tk tk' : GNodeSt σ} {cl : List Entry} {f : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} (h : OBFwdData tp tk cl f fw) (hg : GGrows tk tk') :
    OBFwdData tp tk' cl f fw := by
  obtain ⟨hsuf, hf, hw, htr⟩ := h
  exact ⟨hsuf, _, _, OBTransferW.mono_tgt (ctxOfE_le_of_suffix hg.suf) hg.sub htr⟩

theorem OBFwdData.grow_src {tp tp' tk : GNodeSt σ} {cl : List Entry} {f : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} (hp : Theory.IsMCS tp.M) (hp' : Theory.IsMCS tp'.M)
    (h : OBFwdData tp tk cl f fw) (hg : GGrows tp tp') : OBFwdData tp' tk cl f fw := by
  obtain ⟨hsuf, hf, hw, htr⟩ := h
  exact ⟨hsuf.trans hg.suf, hf, hw,
    OBTransferW.mono_src (ctxOfE_le_of_suffix hg.suf) hp hp' hg.sub htr⟩

/-- ⭐**An OB edge commits a witness entry by nothing**: the committed declarations are the same. -/
theorem OBFwdData.wit {tp tk : GNodeSt σ} {cl : List Entry} {f : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} {X : VarType} (h : OBFwdData tp tk cl f fw)
    (hsuf : (.wit X :: cl) <:+ tp.l) : OBFwdData tp tk (.wit X :: cl) f fw := by
  obtain ⟨_, hf, hw, htr⟩ := h
  exact ⟨hsuf, hf, hw, htr⟩

/-! ## The network -/

/-- ⭐**B's network on entry lists**: G's nodes, and for each child a forward and a back edge. -/
structure OBNetSt (σ : Signature) where
  st : Node → GNodeSt σ
  /-- The number of children created so far. -/
  nch : Node → ℕ
  /-- The parent's entries with images in the child, the forward edge's item map and witness
      map. -/
  fcl : Node → List Entry
  fmap : Node → VarSymb → LEnt σ
  fwit : Node → VarSymb → ℕ
  /-- The child's entries with images in the parent, the back edge's item map and witness map. -/
  bcl : Node → List Entry
  bmap : Node → VarSymb → LEnt σ
  bwit : Node → VarSymb → ℕ

namespace OBNetSt

variable (N : OBNetSt σ)

/-- The nodes created so far: the root, and the children created of live nodes. -/
def Live : Node → Prop
  | [] => True
  | c :: p => Live p ∧ c < N.nch p

/-- The forward edge into the child `k` of `p`. -/
def FwdOk (k p : Node) : Prop := OBFwdData (N.st p) (N.st k) (N.fcl k) (N.fmap k) (N.fwit k)

/-- The back edge from the child `k` to its parent `p`. -/
def BackOk (k p : Node) : Prop := OBFwdData (N.st k) (N.st p) (N.bcl k) (N.bmap k) (N.bwit k)

/-- ⭐**The invariants of a network**: maximal consistent theories at live nodes, and both edges
    at every live child. -/
structure Good : Prop where
  mcs : ∀ s, N.Live s → Theory.IsMCS (N.st s).M
  fwd : ∀ c p, N.Live (c :: p) → N.FwdOk (c :: p) p
  back : ∀ c p, N.Live (c :: p) → N.BackOk (c :: p) p

theorem live_parent {c : ℕ} {p : Node} (h : N.Live (c :: p)) : N.Live p := h.1

end OBNetSt

end OBArrow

end V12M
