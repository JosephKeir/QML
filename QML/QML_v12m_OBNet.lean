import QML.QML_v12m_GFwd

/-!
# QML v12m — B's network on entry lists (stage 4, step A; docs §12.80)

Weak B with `◇⁰` needs node languages with witness roots, as the growing tree has (`GNodeSt`,
`ctxOfE`).  B's own network (`BArrow.NetSt`) is shared with strong B, which keeps `◇⁰` off, so
weak B gets a **parallel network** (user, 2026-12-01; clean-up list): B's shape, a tree whose
every child has two edges, built from G's 4-free nodes and edges.

* `OBNetSt`: nodes are `GNodeSt` (entries and theory); a child `k` of `p` has a **forward edge**
  `p → k` (`fcl`, `fmap`, `fwit`, of kind `kind k`) and a **back edge** `k → p` (`bcl`, `bmap`,
  `bwit`), both in `GArrow.FwdData`'s form.  The back edge is a `□`-edge (kind `none`): under B the
  converse of a `□`-arrow is one.
* `OBNetSt.Good`: maximal consistent theories at live nodes, and both edges' transfer at every
  live child.

Step A's scope is `NoArrowWit` (no witness entries are made, `witsOf_off`), where the network is
weak B's again; step B gives the edges their witnesses.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

/-- ⭐**B's network on entry lists**: G's nodes, and for each child a forward and a back edge. -/
structure OBNetSt (σ : Signature) where
  st : Node → GNodeSt σ
  /-- The number of children created so far. -/
  nch : Node → ℕ
  /-- The forward edge's kind: `none` for a child made for a failing `□φ`, `some x` for one made
      for `◇_x φ` (without arrow witnesses only; with them `◇_x` goes through `◇⁰_x`). -/
  kind : Node → Option VarSymb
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
def FwdOk (k p : Node) : Prop :=
  FwdData (N.st p) (N.st k) (N.kind k) (N.fcl k) (N.fmap k) (N.fwit k)

/-- The back edge from the child `k` to its parent `p`: a `□`-edge. -/
def BackOk (k p : Node) : Prop :=
  FwdData (N.st k) (N.st p) none (N.bcl k) (N.bmap k) (N.bwit k)

/-- ⭐**The invariants of a network**: maximal consistent theories at live nodes, and both edges'
    transfer at every live child. -/
structure Good : Prop where
  mcs : ∀ s, N.Live s → Theory.IsMCS (N.st s).M
  fwd : ∀ c p, N.Live (c :: p) → N.FwdOk (c :: p) p
  back : ∀ c p, N.Live (c :: p) → N.BackOk (c :: p) p

theorem live_parent {c : ℕ} {p : Node} (h : N.Live (c :: p)) : N.Live p := h.1

end OBNetSt

end OBArrow

end V12M
