import QML.QML_v12m_GKNTree

/-!
# QML v12m — the nested calculus `GKN` for K and KD

A **tree sequent** over the end sequent's context `Γ₀` and a tree `D` is a pair of lists of
formulas **at nodes**, `⟨τ, φ⟩` with `φ` over `D.ctxAt Γ₀ τ` (docs §12.49, representation (C)).

* The local rules are `GK`'s at any node.  An eigenvariable is **born** at its node
  (`Tree.addBirth`), tree-fresh, and the whole sequent is weakened node-wise (`Seq.mono`).
* ⭐The modal rules act along edges, as in the prototype `KBNestedProto`:
  * `boxR`: `□φ` on the right at `τ` makes a **vacant** `□`-child with `φ`;
  * `diaL`: `◇_x ψ` on the left at `τ` makes a vacant `◇_x`-child with `ψ`;
  * `boxL`: `□χ` on the left at `τ` puts `χ` at any child of `τ` — under 4 at any node `d + 1`
    edges below, shifted `d` times (`Tree.Below`, `WFF.shiftIter`; docs §12.60);
  * `diaR`: `◇_x θ` on the right at `τ` puts `θ` at any `◇_x`-child of `τ` (with `Opt`, or at
    any child where `x` is opened: `foldR` then `reopenR`, one rule so that relabelling keeps
    heights) — under 4 along a path, through `x.keepᵈ` (`WFF.shiftDiaIter`);
  * `serial` (D): a vacant `□`-child with nothing in it.
* ⭐With `Opt` (docs §12.50): `optL` opens a witness's view **at the node** (`Tree.addOpen`; no
  world crossed, the descendants see it too), `reopenR` is local, and `foldR`, the bridge
  `◇_x θ = ◇ ◇⁰_x θ`, puts `◇⁰_x θ` on the right at **any** child (`GK`'s folds).
* ⭐With T (and so `Opt`): `TL` and `diaT`, local at a node as in `GK` (the collapse onto the
  node, `WFF.collapse`).
* ⭐Strong D and strong T (docs §12.63): `exist` adds an existence formula `∃c:T. k c`
  (`ExistKind`: strong D's `◇_c⊤`, strong T's realisation, NecT's value) on the left at a
  reachable node, as `ref` adds `t ≡ t`; `exL` then names the object.
  A rule moving a formula into a child takes the inclusion of the parent's view in the child's
  context as an argument (a proposition, so any proof will do); `Tree` lemmas supply it.
* Height-bounded, G3-style (principal formulas stay), as `GK`.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GKN

variable {σ : Signature}

/-- A formula at a node of the tree. -/
abbrev LF (σ : Signature) (Γ₀ : Ctx) (D : Tree) : Type := Σ τ : Lab, WFF σ (D.ctxAt Γ₀ τ) 0

/-- A tree sequent's side. -/
abbrev Seq (σ : Signature) (Γ₀ : Ctx) (D : Tree) : Type := List (LF σ Γ₀ D)

/-- ⭐**Node-wise weakening** of a side along node-wise context inclusions. -/
def Seq.mono {Γ₀ : Ctx} {D D' : Tree} (h : ∀ τ, (D.ctxAt Γ₀ τ).Le (D'.ctxAt Γ₀ τ))
    (L : Seq σ Γ₀ D) : Seq σ Γ₀ D' :=
  L.map fun p => ⟨p.1, WFF.mono (h p.1) p.2⟩

/-- A node is **vacant**: no edge, birth, opening or formula at it or below it. -/
structure Vacant {Γ₀ : Ctx} (D : Tree) (c : Lab) (Δ Θ : Seq σ Γ₀ D) : Prop where
  edge : ∀ τ, c <:+ τ → D.edge τ = none
  births : ∀ b ∈ D.births, ¬ c <:+ b.1
  opens : ∀ o ∈ D.opens, ¬ c <:+ o.1
  left : ∀ p ∈ Δ, ¬ c <:+ p.1
  right : ∀ p ∈ Θ, ¬ c <:+ p.1

/-- ⭐**The fold of `◇_x θ`** (`GK`'s `WFF.optDia`): `◇⁰_x θ` in the `□` view, the bridge
    `◇_x θ = ◇ ◇⁰_x θ` as a copy. -/
def _root_.V12M.WFF.fold (hO : ModalSys.Opt = true) {Γ : Ctx} (x : VarSymb)
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (θ : WFF σ (Γ.diaIn x) 0)
    (hk : ModalSys.keepOpt = false := by keepopt_off) : WFF σ Γ.boxIn 0 :=
  WFF.optx hO .arrow x (hx.imp fun _ h => Ctx.boxIn_wit_mk hO h hk)
    (WFF.mono (hx.elim fun _ h => Ctx.le_diaIn_boxIn_optIn hO h hk) θ)

/-- The fold commutes with weakening. -/
theorem _root_.V12M.WFF.fold_mono (hO : ModalSys.Opt = true) {Γ Γ' : Ctx} (h : Γ.Le Γ')
    (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (hx' : ∃ X, Γ'.ref x = some (.VTypeDia X)) (θ : WFF σ (Γ.diaIn x) 0)
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    WFF.fold hO x hx' (WFF.mono (h.diaIn x) θ) hk = WFF.mono h.boxIn (WFF.fold hO x hx θ hk) := by
  unfold WFF.fold
  change _ = WFF.optx hO .arrow x _ (WFF.mono (h.boxIn.optInK .arrow x) _)
  rw [WFF.mono_mono, WFF.mono_mono]

/-- ⭐**The existence rules' hypotheses** (strong D and strong T, docs §12.63), for a birth of
    type `T`: strong D's possible object with a nonempty extent (`◇𝟙`), strong T's possible object
    realised here by `t` (`◇A`, `WFF.realHyp`) and NecT's necessary object with value `t` here
    (`□A`, `WFF.necHyp`).  Indexed by the birth's type, so that its transports keep it. -/
inductive ExistKind (σ : Signature) (Γ : Ctx) : VarType → Type where
  | poss (hDS : ModalSys.DStrongW = true) : ExistKind σ Γ (.VTypeDia .VTypeOne)
  | real (hT : ModalSys.T = true) (hS : ModalSys.TStrongW = true) (hO : ModalSys.Opt = true)
      (A : VarType) {a : Ann A} (t : Term σ Γ A a) : ExistKind σ Γ (.VTypeDia A)
  | nec (hT : ModalSys.T = true) (hS : ModalSys.TStrong = true) (hO : ModalSys.Opt = true)
      (A : VarType) {a : Ann A} (t : Term σ Γ A a) : ExistKind σ Γ (.VTypeBox A)

/-- The hypothesis for the fresh root `c`, in the context with `c` inserted. -/
def ExistKind.hyp {Γ : Ctx} : {T : VarType} → ExistKind σ Γ T → (c : ℕ) →
    Γ.RootFresh (.free c) → WFF σ (Γ.insert (.free c) T) 0
  | _, .poss _, c, _ =>
      .dia (.root (.free c)) ⟨.VTypeOne, Ctx.ref_insert_root Γ (.free c) _⟩ .top
  | _, .real hT _ hO A t, c, hc =>
      .optx hO .ident (.root (.free c))
        ⟨A, Ctx.witT_of hT hO (Ctx.ref_insert_root Γ (.free c) (.VTypeDia A))⟩
        (eqH hO A (Term.eta (.step (.root (.free c)) .at) A (Ctx.ref_optInT_content
          (Ctx.witT_of hT hO (Ctx.ref_insert_root Γ (.free c) (.VTypeDia A)))))
          (Term.mono (Ctx.le_optInT _ _) (Term.weaken hc.root (.VTypeDia A) t)))
  | _, .nec hT _ hO A t, c, hc =>
      WFF.necHyp hT hO (.root (.free c)) (Ctx.ref_insert_root Γ (.free c) (.VTypeBox A))
        (Term.weaken hc.root (.VTypeBox A) t)

/-- A kind weakened into a larger context. -/
def ExistKind.mono {Γ Γ' : Ctx} (h : Γ.Le Γ') : {T : VarType} → ExistKind σ Γ T →
    ExistKind σ Γ' T
  | _, .poss hDS => .poss hDS
  | _, .real hT hS hO A t => .real hT hS hO A (Term.mono h t)
  | _, .nec hT hS hO A t => .nec hT hS hO A (Term.mono h t)

/-- A kind under a substitution. -/
def ExistKind.subst {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) : {T : VarType} → ExistKind σ Γ T → ExistKind σ Δ T
  | _, .poss hDS => .poss hDS
  | _, .real hT hS hO A t => .real hT hS hO A (Term.subst ι θ hθ hc t)
  | _, .nec hT hS hO A t => .nec hT hS hO A (Term.subst ι θ hθ hc t)

/-- `◇_x ⊤` depends on its witness only. -/
theorem _root_.V12M.WFF.dia_top_congr {Γ : Ctx} {x x' : VarSymb} (e : x = x')
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hx' : ∃ X, Γ.ref x' = some (.VTypeDia X)) :
    (WFF.dia x hx .top : WFF σ Γ 0) = .dia x' hx' .top := by
  subst e
  rfl

/-- ⭐**The hypothesis is closed under substitution**, the fresh root renamed to a fresh one by its
    η-expansion (`Subst.renameTm`): strong T's by `WFF.subst_realHyp_renameTm` and
    `subst_necHyp_renameTm`, strong D's at the witness. -/
theorem ExistKind.subst_hyp {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u')) {T : VarType}
    (k : ExistKind σ Γ T) :
    WFF.subst (Subst.renameTmIdx σ ι u u' T hu'.root) (θ.renameTm u u' T hu'.root)
        (Subst.ok_renameTm hθ T hu'.root) (Subst.coh_renameTm hθ hc hu T hu'.root)
        (hΓ.insertFree u T) (hΔ.insertFree u' T) (k.hyp u hu) =
      (k.subst θ hθ hc).hyp u' hu' := by
  cases k with
  | poss hDS =>
      have hidx : ((θ.renameTm u u' (.VTypeDia .VTypeOne) hu'.root).at
          (.root (.free u))).idxAlong [] = .root (.free u') := by
        rw [Subst.at_renameTm_root]
        rfl
      exact WFF.dia_top_congr ((Subst.coh_renameTm hθ hc hu (.VTypeDia .VTypeOne) hu'.root _ _
        (Ctx.ref_insert_root Γ (.free u) _) [] (by up_free)).symm.trans hidx) _ _
  | real hT hS hO A t =>
      rw [show (ExistKind.real hT hS hO A t).hyp u hu = WFF.realHyp hT (.root (.free u))
          (Ctx.ref_insert_root Γ (.free u) (.VTypeDia A)) (Term.weaken hu.root (.VTypeDia A) t)
          from (WFF.realHyp_opt hT hO _ _ _).symm,
        show ((ExistKind.real hT hS hO A t).subst θ hθ hc).hyp u' hu' = WFF.realHyp hT
          (.root (.free u')) (Ctx.ref_insert_root Δ (.free u') (.VTypeDia A))
          (Term.weaken hu'.root (.VTypeDia A) (Term.subst ι θ hθ hc t))
          from (WFF.realHyp_opt hT hO _ _ _).symm]
      exact WFF.subst_realHyp_renameTm hT θ hθ hc hΓ hΔ hu hu' t
  | nec hT hS hO A t => exact WFF.subst_necHyp_renameTm hT hO θ hθ hc hΓ hΔ hu hu' t

/-- A kind collapsed (T). -/
def ExistKind.collapse {j : ℕ} {Γ₁ Γ₂ : Ctx} (h : Ctx.Collapses j Γ₁ Γ₂) :
    {T : VarType} → ExistKind σ Γ₁ T → ExistKind σ Γ₂ T
  | _, .poss hDS => .poss hDS
  | _, .real hT hS hO A t => .real hT hS hO A (Term.collapse h t)
  | _, .nec hT hS hO A t => .nec hT hS hO A (Term.collapse h t)

/-- ⭐**The hypothesis commutes with collapsing**: the fresh root and its `at`/`here` content are
    fixed by `VarSymb.collapse`, and the term collapses with its weakenings. -/
theorem ExistKind.collapse_hyp {j : ℕ} {Γ₁ Γ₂ : Ctx} (h : Ctx.Collapses j Γ₁ Γ₂)
    (hs : Γ₁.SlotsFrom 0) {T : VarType} (K : ExistKind σ Γ₁ T) (c : ℕ)
    (hc₁ : Γ₁.RootFresh (.free c)) (hc₂ : Γ₂.RootFresh (.free c)) :
    WFF.collapse (h.insert hc₁ T) (hs.insertFree c T) (K.hyp c hc₁) =
      (K.collapse h).hyp c hc₂ := by
  cases K with
  | poss => rfl
  | real hT hS hO A t =>
      have hw : ((Γ₁.insert (.free c) (.VTypeDia A))).witT (.root (.free c)) = some A :=
        Ctx.witT_of hT hO (Ctx.ref_insert_root Γ₁ (.free c) (.VTypeDia A))
      change WFF.optx hO .ident _ _ (WFF.collapse ((h.insert hc₁ _).optInT hw)
        ((hs.insertFree c _).optInT _) (eqH hO A _ _)) = _
      rw [WFF.collapse_eqH]
      refine congrArg (WFF.optx hO .ident _ _) (eqH_congr hO
        ((Term.collapse_eta _ _ A _).trans rfl) ?_)
      unfold Term.weaken
      rw [Term.mono_mono, Term.collapse_mono h ((h.insert hc₁ _).optInT hw) _
        ((Ctx.le_insert hc₂.root (.VTypeDia A)).trans (Ctx.le_optInT _ _)), Term.mono_mono]
  | nec hT hS hO A t =>
      change WFF.collapse (h.insert hc₁ _) (hs.insertFree c _) (eqH hO A _ _) = _
      rw [WFF.collapse_eqH]
      refine eqH_congr hO ((Term.collapse_eta _ _ A _).trans rfl) ?_
      unfold Term.weaken
      rw [Term.collapse_mono h (h.insert hc₁ _) _ (Ctx.le_insert hc₂.root (.VTypeBox A))]

/-- The hypothesis commutes with weakening. -/
theorem ExistKind.hyp_mono {Γ Γ' : Ctx} (h : Γ.Le Γ') {T : VarType} (k : ExistKind σ Γ T)
    (c : ℕ) (hc : Γ.RootFresh (.free c)) (hc' : Γ'.RootFresh (.free c)) :
    WFF.mono (h.insert (.free c) T) (k.hyp c hc) = (k.mono h).hyp c hc' := by
  cases k with
  | poss => rfl
  | real hT hS hO A t =>
      simp only [ExistKind.hyp, ExistKind.mono, Term.weaken]
      change WFF.optx hO .ident _ _ (WFF.mono _ (eqH hO A _ _)) = _
      rw [eqH_mono, Term.mono_eta]
      simp only [Term.mono_mono]
  | nec hT hS hO A t =>
      simp only [ExistKind.hyp, ExistKind.mono, Term.weaken, WFF.necHyp]
      rw [eqH_mono, Term.mono_eta]
      simp only [Term.mono_mono]

end GKN

open GKN

/-- ⭐**GKN**: `GKN σ Γ₀ n D Δ Θ` — the tree sequent `Δ ⇒ Θ` on the tree `D` over `Γ₀` has a
    cut-free derivation of height at most `n`. -/
inductive GKN (σ : Signature) (Γ₀ : Ctx) : ℕ → (D : Tree) → Seq σ Γ₀ D → Seq σ Γ₀ D → Prop
    where
  -- Axioms, at any height and any node
  | ax {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab)
      (P : WFF σ (D.ctxAt Γ₀ τ) 0) (hP : P.IsAtom) :
      ⟨τ, P⟩ ∈ Δ → ⟨τ, P⟩ ∈ Θ → GKN σ Γ₀ n D Δ Θ
  | botL {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab) :
      ⟨τ, .bot⟩ ∈ Δ → GKN σ Γ₀ n D Δ Θ
  | topR {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab) :
      ⟨τ, .top⟩ ∈ Θ → GKN σ Γ₀ n D Δ Θ
  -- Connectives, at a node
  | andL {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab)
      {φ ψ : WFF σ (D.ctxAt Γ₀ τ) 0} :
      ⟨τ, φ.and ψ⟩ ∈ Δ → GKN σ Γ₀ n D (⟨τ, φ⟩ :: ⟨τ, ψ⟩ :: Δ) Θ → GKN σ Γ₀ (n + 1) D Δ Θ
  | andR {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab)
      {φ ψ : WFF σ (D.ctxAt Γ₀ τ) 0} :
      ⟨τ, φ.and ψ⟩ ∈ Θ → GKN σ Γ₀ n D Δ (⟨τ, φ⟩ :: Θ) → GKN σ Γ₀ n D Δ (⟨τ, ψ⟩ :: Θ) →
      GKN σ Γ₀ (n + 1) D Δ Θ
  | orL {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab)
      {φ ψ : WFF σ (D.ctxAt Γ₀ τ) 0} :
      ⟨τ, φ.or ψ⟩ ∈ Δ → GKN σ Γ₀ n D (⟨τ, φ⟩ :: Δ) Θ → GKN σ Γ₀ n D (⟨τ, ψ⟩ :: Δ) Θ →
      GKN σ Γ₀ (n + 1) D Δ Θ
  | orR {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab)
      {φ ψ : WFF σ (D.ctxAt Γ₀ τ) 0} :
      ⟨τ, φ.or ψ⟩ ∈ Θ → GKN σ Γ₀ n D Δ (⟨τ, φ⟩ :: ⟨τ, ψ⟩ :: Θ) → GKN σ Γ₀ (n + 1) D Δ Θ
  | impL {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab)
      {φ ψ : WFF σ (D.ctxAt Γ₀ τ) 0} :
      ⟨τ, φ.imp ψ⟩ ∈ Δ → GKN σ Γ₀ n D Δ (⟨τ, φ⟩ :: Θ) → GKN σ Γ₀ n D (⟨τ, ψ⟩ :: Δ) Θ →
      GKN σ Γ₀ (n + 1) D Δ Θ
  | impR {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab)
      {φ ψ : WFF σ (D.ctxAt Γ₀ τ) 0} :
      ⟨τ, φ.imp ψ⟩ ∈ Θ → GKN σ Γ₀ n D (⟨τ, φ⟩ :: Δ) (⟨τ, ψ⟩ :: Θ) → GKN σ Γ₀ (n + 1) D Δ Θ
  -- Quantifiers, at a node; an eigenvariable is born there
  | allL {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab)
      (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0) (T : VarType)
      {φ : WFF σ ((D.ctxAt Γ₀ τ).insert (.bnd 0) T) 1} {a : Ann T}
      (t : Term σ (D.ctxAt Γ₀ τ) T a) :
      ⟨τ, .all T φ⟩ ∈ Δ → GKN σ Γ₀ n D (⟨τ, WFF.instantiate hs t φ⟩ :: Δ) Θ →
      GKN σ Γ₀ (n + 1) D Δ Θ
  | allR {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab)
      (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0) (u : ℕ) (T : VarType) (hu : D.Fresh Γ₀ (.free u))
      {φ : WFF σ ((D.ctxAt Γ₀ τ).insert (.free u) T) 0}
      (hle : ((D.ctxAt Γ₀ τ).insert (.free u) T).Le ((D.addBirth τ (.free u) T).ctxAt Γ₀ τ)) :
      ⟨τ, .all T (WFF.bindFree u (hu.at τ) hs T φ)⟩ ∈ Θ →
      GKN σ Γ₀ n (D.addBirth τ (.free u) T) (Seq.mono (Tree.ctxAt_addBirth hu τ T) Δ)
        (⟨τ, WFF.mono hle φ⟩ :: Seq.mono (Tree.ctxAt_addBirth hu τ T) Θ) →
      GKN σ Γ₀ (n + 1) D Δ Θ
  | exL {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab)
      (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0) (u : ℕ) (T : VarType) (hu : D.Fresh Γ₀ (.free u))
      {φ : WFF σ ((D.ctxAt Γ₀ τ).insert (.free u) T) 0}
      (hle : ((D.ctxAt Γ₀ τ).insert (.free u) T).Le ((D.addBirth τ (.free u) T).ctxAt Γ₀ τ)) :
      ⟨τ, .ex T (WFF.bindFree u (hu.at τ) hs T φ)⟩ ∈ Δ →
      GKN σ Γ₀ n (D.addBirth τ (.free u) T)
        (⟨τ, WFF.mono hle φ⟩ :: Seq.mono (Tree.ctxAt_addBirth hu τ T) Δ)
        (Seq.mono (Tree.ctxAt_addBirth hu τ T) Θ) →
      GKN σ Γ₀ (n + 1) D Δ Θ
  | exR {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab)
      (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0) (T : VarType)
      {φ : WFF σ ((D.ctxAt Γ₀ τ).insert (.bnd 0) T) 1} {a : Ann T}
      (t : Term σ (D.ctxAt Γ₀ τ) T a) :
      ⟨τ, .ex T φ⟩ ∈ Θ → GKN σ Γ₀ n D Δ (⟨τ, WFF.instantiate hs t φ⟩ :: Θ) →
      GKN σ Γ₀ (n + 1) D Δ Θ
  -- Equality, on atoms, at a node
  | ref {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab)
      (t : Term σ (D.ctxAt Γ₀ τ) .Var .var) :
      GKN σ Γ₀ n D (⟨τ, .eq t t⟩ :: Δ) Θ → GKN σ Γ₀ (n + 1) D Δ Θ
  | repl {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab)
      (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0)
      {P : WFF σ ((D.ctxAt Γ₀ τ).insert (.bnd 0) .Var) 1} (hP : P.IsAtom)
      (t s : Term σ (D.ctxAt Γ₀ τ) .Var .var) :
      ⟨τ, .eq t s⟩ ∈ Δ → ⟨τ, WFF.instantiate hs t P⟩ ∈ Δ →
      GKN σ Γ₀ n D (⟨τ, WFF.instantiate hs s P⟩ :: Δ) Θ → GKN σ Γ₀ (n + 1) D Δ Θ
  -- Modal: along edges
  /-- `boxR`: `□φ` on the right at `τ` makes a vacant `□`-child `k :: τ` with `φ` on the right. -/
  | boxR {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab) (k : ℕ)
      {φ : WFF σ (D.ctxAt Γ₀ τ).boxIn 0} (hv : Vacant D (k :: τ) Δ Θ)
      (hle : (D.ctxAt Γ₀ τ).boxIn.Le ((D.addEdge (k :: τ) .box).ctxAt Γ₀ (k :: τ))) :
      ⟨τ, WFF.box (Γ := D.ctxAt Γ₀ τ) φ⟩ ∈ Θ →
      GKN σ Γ₀ n (D.addEdge (k :: τ) .box)
        (Seq.mono (Tree.ctxAt_addEdge (hv.edge _ (List.suffix_refl _)) .box) Δ)
        (⟨k :: τ, WFF.mono hle φ⟩ ::
          Seq.mono (Tree.ctxAt_addEdge (hv.edge _ (List.suffix_refl _)) .box) Θ) →
      GKN σ Γ₀ (n + 1) D Δ Θ
  /-- `diaL`: `◇_x ψ` on the left at `τ` makes a vacant `◇_x`-child `k :: τ` with `ψ`. -/
  | diaL {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab) (k : ℕ) (x : VarSymb)
      (hx : ∃ X, (D.ctxAt Γ₀ τ).ref x = some (.VTypeDia X))
      {ψ : WFF σ ((D.ctxAt Γ₀ τ).diaIn x) 0} (hv : Vacant D (k :: τ) Δ Θ)
      (hle : ((D.ctxAt Γ₀ τ).diaIn x).Le ((D.addEdge (k :: τ) (.dia x)).ctxAt Γ₀ (k :: τ))) :
      ⟨τ, .dia x hx ψ⟩ ∈ Δ →
      GKN σ Γ₀ n (D.addEdge (k :: τ) (.dia x))
        (⟨k :: τ, WFF.mono hle ψ⟩ ::
          Seq.mono (Tree.ctxAt_addEdge (hv.edge _ (List.suffix_refl _)) (.dia x)) Δ)
        (Seq.mono (Tree.ctxAt_addEdge (hv.edge _ (List.suffix_refl _)) (.dia x)) Θ) →
      GKN σ Γ₀ (n + 1) D Δ Θ
  /-- `boxL`: `□χ` on the left at `τ` puts `χ` on the left at a node `d + 1` edges below `τ`,
      shifted `d` times: a child, or under 4 any node below (docs §12.60). -/
  | boxL {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ ν : Lab) (d : ℕ) (e : EdgeKind)
      (hb : D.Below τ ν d) (h4 : d ≠ 0 → ModalSys.Four = true) (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0)
      {χ : WFF σ (D.ctxAt Γ₀ τ).boxIn 0} (he : D.edge ν = some e)
      (hle : (Ctx.boxIter (d + 1) (D.ctxAt Γ₀ τ)).Le (D.ctxAt Γ₀ ν)) :
      ⟨τ, WFF.box (Γ := D.ctxAt Γ₀ τ) χ⟩ ∈ Δ →
      GKN σ Γ₀ n D (⟨ν, WFF.mono hle (WFF.shiftIter d h4 hs χ)⟩ :: Δ) Θ →
      GKN σ Γ₀ (n + 1) D Δ Θ
  /-- `diaR`: `◇_x θ` on the right at `τ` puts `θ` on the right at a node `d + 1` edges below
      that the kept `◇_{x.keepᵈ}` view fits — a `◇_x`-child, or (`Opt`) a child where `x` is
      opened; under 4 along a path, shifted `d` times (docs §12.60). -/
  | diaR {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ ν : Lab) (d : ℕ) (e : EdgeKind) (x : VarSymb)
      (hb : D.Below τ ν d) (h4 : d ≠ 0 → ModalSys.Four = true) (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0)
      (hx : ∃ X, (D.ctxAt Γ₀ τ).ref x = some (.VTypeDia X))
      {θ : WFF σ ((D.ctxAt Γ₀ τ).diaIn x) 0} (he : D.edge ν = some e)
      (hf : (EdgeKind.dia (VarSymb.keepIter d x)).Fits (D.ctxAt Γ₀ ν) e)
      (hle : ((Ctx.boxIter d (D.ctxAt Γ₀ τ)).diaIn (VarSymb.keepIter d x)).Le (D.ctxAt Γ₀ ν)) :
      ⟨τ, .dia x hx θ⟩ ∈ Θ →
      GKN σ Γ₀ n D Δ (⟨ν, WFF.mono hle (WFF.shiftDiaIter d h4 hs θ)⟩ :: Θ) →
      GKN σ Γ₀ (n + 1) D Δ Θ
  /-- `serial` (D): a vacant `□`-child with nothing in it. -/
  | serial {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (hD : ModalSys.D = true)
      (τ : Lab) (k : ℕ) (hv : Vacant D (k :: τ) Δ Θ) :
      GKN σ Γ₀ n (D.addEdge (k :: τ) .box)
        (Seq.mono (Tree.ctxAt_addEdge (hv.edge _ (List.suffix_refl _)) .box) Δ)
        (Seq.mono (Tree.ctxAt_addEdge (hv.edge _ (List.suffix_refl _)) .box) Θ) →
      GKN σ Γ₀ (n + 1) D Δ Θ
  -- The witness views (`Opt`, docs §12.50)
  /-- `optL`: `◇⁰_y ψ` on the left at `τ` opens `y`'s view at `τ` (`Tree.addOpen`), with `ψ` on
      the left there.  No world is crossed; the descendants see the opening. -/
  | optL {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (hO : ModalSys.Opt = true) (τ : Lab)
      (κ : WitKind) (y : VarSymb) (hy : ∃ X, (D.ctxAt Γ₀ τ).witK κ y = some X)
      {ψ : WFF σ ((D.ctxAt Γ₀ τ).optInK κ y) 0}
      (hle : ((D.ctxAt Γ₀ τ).optInK κ y).Le ((D.addOpen τ κ y).ctxAt Γ₀ τ)) :
      ⟨τ, .optx hO κ y hy ψ⟩ ∈ Δ →
      GKN σ Γ₀ n (D.addOpen τ κ y)
        (⟨τ, WFF.mono hle ψ⟩ :: Seq.mono (Tree.ctxAt_addOpen τ κ y) Δ)
        (Seq.mono (Tree.ctxAt_addOpen τ κ y) Θ) →
      GKN σ Γ₀ (n + 1) D Δ Θ
  /-- `reopenR`: where `y` is opened at `τ`, `◇⁰_y χ` on the right there is `χ`. -/
  | reopenR {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (hO : ModalSys.Opt = true) (τ : Lab)
      (κ : WitKind) (y : VarSymb) (hy : (D.ctxAt Γ₀ τ).Opened κ y)
      {χ : WFF σ (D.ctxAt Γ₀ τ) 0} :
      ⟨τ, .optx hO κ y (hy.imp fun _ h => h.1) (WFF.mono (Ctx.le_optInK _ κ y) χ)⟩ ∈ Θ →
      GKN σ Γ₀ n D Δ (⟨τ, χ⟩ :: Θ) → GKN σ Γ₀ (n + 1) D Δ Θ
  /-- `foldR`: `◇_x θ` on the right at `τ` puts its fold `◇⁰_x θ` on the right at a node
      `d + 1` edges below (`¬◇_x θ` is `□¬◇⁰_x θ`), shifted `d` times as `boxL`'s. -/
  | foldR {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (hO : ModalSys.Opt = true)
      (hkf : ModalSys.keepOpt = false) (τ ν : Lab) (d : ℕ)
      (e : EdgeKind) (x : VarSymb) (hb : D.Below τ ν d) (h4 : d ≠ 0 → ModalSys.Four = true)
      (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0) (hx : ∃ X, (D.ctxAt Γ₀ τ).ref x = some (.VTypeDia X))
      {θ : WFF σ ((D.ctxAt Γ₀ τ).diaIn x) 0} (he : D.edge ν = some e)
      (hle : (Ctx.boxIter (d + 1) (D.ctxAt Γ₀ τ)).Le (D.ctxAt Γ₀ ν)) :
      ⟨τ, .dia x hx θ⟩ ∈ Θ →
      GKN σ Γ₀ n D Δ (⟨ν, WFF.mono hle (WFF.shiftIter d h4 hs (WFF.fold hO x hx θ hkf))⟩ :: Θ) →
      GKN σ Γ₀ (n + 1) D Δ Θ
  -- Strong D and strong T (docs §12.63)
  /-- `exist`: strong D's and strong T's existence hypothesis `∃c:T. k c` added on the left at a
      reachable node (as `ref` adds `t ≡ t`); `exL` then names the object. -/
  | exist {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab) (hr : D.Reach τ)
      (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0) {T : VarType} (k : ExistKind σ (D.ctxAt Γ₀ τ) T)
      (u : ℕ) (hu : D.Fresh Γ₀ (.free u)) :
      GKN σ Γ₀ n D (⟨τ, .ex T (WFF.bindFree u (hu.at τ) hs T (k.hyp u (hu.at τ)))⟩ :: Δ) Θ →
      GKN σ Γ₀ (n + 1) D Δ Θ
  -- Weak T (docs §12.35, §12.50)
  /-- `TL`: `□φ` on the left at `τ` adds its collapse onto `τ` there. -/
  | TL {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (hT : ModalSys.T = true) (τ : Lab)
      (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0) {φ : WFF σ (D.ctxAt Γ₀ τ).boxIn 0} :
      ⟨τ, WFF.box (Γ := D.ctxAt Γ₀ τ) φ⟩ ∈ Δ →
      GKN σ Γ₀ n D (⟨τ, WFF.collapse (Ctx.collapses_boxIn_self hT _) hs.boxIn φ⟩ :: Δ) Θ →
      GKN σ Γ₀ (n + 1) D Δ Θ
  /-- `diaT`: `◇_x φ` on the right at `τ` from its body read at the identity arrow there
      (`WFF.diaId`). -/
  | diaT {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (hT : ModalSys.T = true)
      (hO : ModalSys.Opt = true) (τ : Lab) (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0) (x : VarSymb)
      (hx : ∃ X, (D.ctxAt Γ₀ τ).ref x = some (.VTypeDia X)) {φ : WFF σ ((D.ctxAt Γ₀ τ).diaIn x) 0} :
      ⟨τ, .dia x hx φ⟩ ∈ Θ →
      GKN σ Γ₀ n D Δ (⟨τ, WFF.optx hO .ident x (hx.imp fun _ h => Ctx.witT_of hT hO h)
        (WFF.collapse (hx.elim fun _ h => Ctx.collapses_diaIn_optInT hT hO _ h) (hs.diaIn x) φ)⟩
          :: Θ) →
      GKN σ Γ₀ (n + 1) D Δ Θ

namespace GKN

/-- Without 4 a path rule reaches a child only. -/
theorem depth_zero [ModalSys.NoFourO] {d : ℕ} (h4 : d ≠ 0 → ModalSys.Four = true) : d = 0 := by
  by_contra hd
  exact ModalSys.NoFourO.absurd (h4 hd)

theorem no_four_zero : (0 : ℕ) ≠ 0 → ModalSys.Four = true := fun h => absurd rfl h

/-- `boxL` into a child. -/
theorem boxL₁ {n : ℕ} {Γ₀ : Ctx} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab) (k : ℕ) (e : EdgeKind)
    (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0)
    {χ : WFF σ (D.ctxAt Γ₀ τ).boxIn 0} (he : D.edge (k :: τ) = some e)
    (hle : (D.ctxAt Γ₀ τ).boxIn.Le (D.ctxAt Γ₀ (k :: τ)))
    (h : ⟨τ, WFF.box (Γ := D.ctxAt Γ₀ τ) χ⟩ ∈ Δ)
    (p : GKN σ Γ₀ n D (⟨k :: τ, WFF.mono hle χ⟩ :: Δ) Θ) : GKN σ Γ₀ (n + 1) D Δ Θ :=
  .boxL τ (k :: τ) 0 e (.child he) no_four_zero hs he hle h p

/-- `diaR` into a child. -/
theorem diaR₁ {n : ℕ} {Γ₀ : Ctx} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (τ : Lab) (k : ℕ) (e : EdgeKind)
    (x : VarSymb) (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0)
    (hx : ∃ X, (D.ctxAt Γ₀ τ).ref x = some (.VTypeDia X))
    {θ : WFF σ ((D.ctxAt Γ₀ τ).diaIn x) 0} (he : D.edge (k :: τ) = some e)
    (hf : (EdgeKind.dia x).Fits (D.ctxAt Γ₀ (k :: τ)) e)
    (hle : ((D.ctxAt Γ₀ τ).diaIn x).Le (D.ctxAt Γ₀ (k :: τ)))
    (h : ⟨τ, .dia x hx θ⟩ ∈ Θ)
    (p : GKN σ Γ₀ n D Δ (⟨k :: τ, WFF.mono hle θ⟩ :: Θ)) : GKN σ Γ₀ (n + 1) D Δ Θ :=
  .diaR τ (k :: τ) 0 e x (.child he) no_four_zero hs hx he hf hle h p

/-- `foldR` into a child. -/
theorem foldR₁ {n : ℕ} {Γ₀ : Ctx} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (hO : ModalSys.Opt = true)
    (hkf : ModalSys.keepOpt = false) (τ : Lab) (k : ℕ) (e : EdgeKind) (x : VarSymb)
    (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0) (hx : ∃ X, (D.ctxAt Γ₀ τ).ref x = some (.VTypeDia X))
    {θ : WFF σ ((D.ctxAt Γ₀ τ).diaIn x) 0} (he : D.edge (k :: τ) = some e)
    (hle : (D.ctxAt Γ₀ τ).boxIn.Le (D.ctxAt Γ₀ (k :: τ)))
    (h : ⟨τ, .dia x hx θ⟩ ∈ Θ)
    (p : GKN σ Γ₀ n D Δ (⟨k :: τ, WFF.mono hle (WFF.fold hO x hx θ hkf)⟩ :: Θ)) :
    GKN σ Γ₀ (n + 1) D Δ Θ :=
  .foldR hO hkf τ (k :: τ) 0 e x (.child he) no_four_zero hs hx he hle h p

theorem Vacant.birthsAt {Γ₀ : Ctx} {D : Tree} {c : Lab} {Δ Θ : Seq σ Γ₀ D}
    (hv : Vacant D c Δ Θ) : D.birthsAt c = [] := by
  unfold Tree.birthsAt
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro b hb
  simp only [decide_eq_true_eq]
  intro he
  exact hv.births b hb (by rw [he])

theorem Vacant.opensAt {Γ₀ : Ctx} {D : Tree} {c : Lab} {Δ Θ : Seq σ Γ₀ D}
    (hv : Vacant D c Δ Θ) : D.opensAt c = [] := by
  unfold Tree.opensAt
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro o ho
  simp only [decide_eq_true_eq]
  intro he
  exact hv.opens o ho (by rw [he])

theorem Vacant.not_opensAt {Γ₀ : Ctx} {D : Tree} {c : Lab} {Δ Θ : Seq σ Γ₀ D}
    (hv : Vacant D c Δ Θ) {σ' : Lab} {o : WitKind × VarSymb} (ho : o ∈ D.opensAt σ') :
    ¬ c <:+ σ' := fun hs => by
  unfold Tree.opensAt at ho
  obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
  obtain ⟨hm', he⟩ := List.mem_filter.mp ho'
  have : o'.1 = σ' := by simpa using he
  exact hv.opens o' hm' (this ▸ hs)

end GKN

/-- A height bound can be raised. -/
theorem GKN.mono_height {n : ℕ} {Γ₀ : Ctx} {D : Tree} {Δ Θ : Seq σ Γ₀ D}
    (p : GKN σ Γ₀ n D Δ Θ) : ∀ {m : ℕ}, n ≤ m → GKN σ Γ₀ m D Δ Θ := by
  induction p with
  | ax τ P hP h₁ h₂ => exact fun _ => .ax τ P hP h₁ h₂
  | botL τ h => exact fun _ => .botL τ h
  | topR τ h => exact fun _ => .topR τ h
  | andL τ h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .andL τ h (ih (by omega))
  | andR τ h _ _ ih₁ ih₂ =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .andR τ h (ih₁ (by omega)) (ih₂ (by omega))
  | orL τ h _ _ ih₁ ih₂ =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .orL τ h (ih₁ (by omega)) (ih₂ (by omega))
  | orR τ h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .orR τ h (ih (by omega))
  | impL τ h _ _ ih₁ ih₂ =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .impL τ h (ih₁ (by omega)) (ih₂ (by omega))
  | impR τ h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .impR τ h (ih (by omega))
  | allL τ hs T t h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .allL τ hs T t h (ih (by omega))
  | allR τ hs u T hu hle h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .allR τ hs u T hu hle h (ih (by omega))
  | exL τ hs u T hu hle h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .exL τ hs u T hu hle h (ih (by omega))
  | exR τ hs T t h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .exR τ hs T t h (ih (by omega))
  | ref τ t _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .ref τ t (ih (by omega))
  | repl τ hs hP t s h₁ h₂ _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .repl τ hs hP t s h₁ h₂ (ih (by omega))
  | boxR τ k hv hle h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .boxR τ k hv hle h (ih (by omega))
  | diaL τ k x hx hv hle h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .diaL τ k x hx hv hle h (ih (by omega))
  | boxL τ ν d e hb h4 hs he hle h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .boxL τ ν d e hb h4 hs he hle h (ih (by omega))
  | diaR τ ν d e x hb h4 hs hx he hf hle h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .diaR τ ν d e x hb h4 hs hx he hf hle h (ih (by omega))
  | serial hD τ k hv _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .serial hD τ k hv (ih (by omega))
  | optL hO τ κ y hy hle h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .optL hO τ κ y hy hle h (ih (by omega))
  | reopenR hO τ κ y hy h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .reopenR hO τ κ y hy h (ih (by omega))
  | foldR hO hkf τ ν d e x hb h4 hs hx he hle h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .foldR hO hkf τ ν d e x hb h4 hs hx he hle h (ih (by omega))
  | TL hT τ hs h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .TL hT τ hs h (ih (by omega))
  | diaT hT hO τ hs x hx h _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .diaT hT hO τ hs x hx h (ih (by omega))
  | exist τ hr hs k u hu _ ih =>
      intro m hm; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact .exist τ hr hs k u hu (ih (by omega))

end V12M
