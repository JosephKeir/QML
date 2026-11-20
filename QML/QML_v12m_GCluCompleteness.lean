import QML.QML_v12m_GCluInd
import QML.QML_v12m_GFlat
import QML.QML_v12m_GHubTruth

/-!
# QML v12m — completeness for K45, KD45, KB5, KDB5 and S5: the cluster model

With 4, weak 5 and both lifts of 4 on (`CluFlags`; D, T and weak B in either combination, strong
B with weak B and T), the cluster model over a maximal consistent theory satisfies it at the root
(⭐`exists_canonC`), so a consistent set is satisfiable (`model_existenceC`), and every well-formed
presented context has the metatheorems: strong completeness (`strong_completenessC`), completeness
(⭐`completenessC_presented`) and compactness (`compactnessC`).  Presentations are flattened
into world languages by the growing tree's child edges (`CtxExpr.gchain`), as for 4.
-/

namespace V12M

-- The growing tree is built in the `◇⁰`-free language: `NoOpt` is a scope assumption, asked of
-- every declaration (4 with `Opt` reads it in 4c, docs §12.53)
set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoOpt]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐⭐**The cluster model over a maximal consistent theory**: its root satisfies, at its first
    stage, exactly its theory, which contains `M₀`. -/
theorem exists_canonC (hF : ModalSys.Four = true) (hX : CluFlags)
    {l₀ : List Entry}
    {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (hM₀ : Theory.IsMCS M₀) (hnh : ¬ GNetSt.HubOn M₀) :
    ∃ hle : (ctxOfE l₀).Le (ctxOfE (glat (groot hF M₀) 0)),
      (∀ φ : WFF σ (ctxOfE (glat (groot hF M₀) 0)) 0,
        (cmodel hF hM₀ hX).sat (ccanonEnv hM₀ hX (groot hF M₀) 0) φ ↔
          φ ∈ (gw hM₀ (groot hF M₀)).M 0) ∧
      ∀ ψ ∈ M₀, WFF.mono hle ψ ∈ (gw hM₀ (groot hF M₀)).M 0 := by
  have hst : (gnet hF M₀ 0).st [] = ⟨l₀, M₀⟩ :=
    GNetSt.init_st hnh []
  have hg := (ext_gnet hF hM₀ (Nat.zero_le (gbirth hF M₀ (groot hF M₀).2 + 0))).grows [] trivial
  rw [hst] at hg
  exact ⟨ctxOfE_le_of_suffix hg.suf, ctruth hX (groot hF M₀) 0, fun ψ hψ => hg.sub ψ hψ⟩

/-- Model existence at a world language: the cluster model over a maximal consistent extension
    satisfies the set at its root, or, with the hub, the cone over it at its apex
    (`exists_canonHub`).  `hNH`: with the hub, strong 5 comes with strong 4; without it strong 5
    is incomplete as ruled (docs, "K45 and KD45 without both lifts: the hub", 6). -/
theorem model_existenceC_ctxOf (hF : ModalSys.Four = true) (hX : CluFlags)
    (hNH : ModalSys.hubFlags = true → ModalSys.FiveStrong = true → ModalSys.FourStrong = true)
    {l₀ : List Entry}
    {S : Set (WFF σ (ctxOfE l₀) 0)} (hS : WFF.SetConsistent S) : WFF.SetSatisfiable S := by
  obtain ⟨hSM, hM₀⟩ := complete_spec (setConsistent_iff.mp hS)
  by_cases hh : GNetSt.HubOn (complete S)
  · exact ⟨hubCone hF hM₀ hX hh (hNH hh.1), Model.ConeData.cone_indInvariant _ _ _ _ _, none,
      hubE hF hM₀ hX hh (hNH hh.1) 0,
      fun ψ hψ => (exists_canonHub hM₀ hX hh (hNH hh.1) ψ).mpr (hSM hψ)⟩
  obtain ⟨hle, htruth, hmem₀⟩ := exists_canonC hF hX hM₀ hh
  have hag : Model.Env.Agree hle
      (fun v T hv => ccanonEnv hM₀ hX (groot hF _) 0 v T (hle v T hv))
      (ccanonEnv hM₀ hX (groot hF _) 0) := fun _ _ _ => rfl
  exact ⟨cmodel hF hM₀ hX, cmodel_indInvariant hM₀ hX hF, groot hF _,
    fun v T hv => ccanonEnv hM₀ hX (groot hF _) 0 v T (hle v T hv),
    fun ψ hψ => (Model.sat_mono hag ψ).mp ((htruth _).mpr (hmem₀ ψ (hSM hψ)))⟩

/-- ⭐**Model existence for K45, KD45 and S5** in every presented context whose presentation is
    well-formed. -/
theorem model_existenceC (hF : ModalSys.Four = true) (hX : CluFlags)
    (hNH : ModalSys.hubFlags = true → ModalSys.FiveStrong = true → ModalSys.FourStrong = true)
    (e : CtxExpr) (he : e.Wf)
    {S : Set (WFF σ e.denote 0)} (hS : WFF.SetConsistent S) : WFF.SetSatisfiable S :=
  letI : e.denote.Presented := ⟨e, he.1, rfl⟩
  ((e.gchain hF he.1 he.2).2.toFlat (Chain.tgtNTA_off _)).setSatisfiable
    (model_existenceC_ctxOf hF hX hNH
      (((e.gchain hF he.1 he.2).2.toFlat (Chain.tgtNTA_off _)).setConsistent hS))

/-- ⭐**Strong completeness for K45, KD45 and S5**: a formula true in every model, world and
    environment satisfying a set of premises is derivable from finitely many of them. -/
theorem strong_completenessC (hF : ModalSys.Four = true) (hX : CluFlags)
    (hNH : ModalSys.hubFlags = true → ModalSys.FiveStrong = true → ModalSys.FourStrong = true)
    (e : CtxExpr)
    (he : e.Wf) {S : Set (WFF σ e.denote 0)} {φ : WFF σ e.denote 0}
    (hval : ∀ (M : Model.{0, 0} σ), M.IndInvariant → ∀ {w : M.frame.W} (env : M.Env e.denote w),
      (∀ ψ ∈ S, M.sat env ψ) → M.sat env φ) :
    ∃ Δ : List (WFF σ e.denote 0), (∀ ψ ∈ Δ, ψ ∈ S) ∧ Provable Δ φ := by
  by_contra hno
  have hcons : WFF.SetConsistent (insert φ.neg S) := by
    intro Δ hΔ p
    refine hno ⟨Δ.filter (· ≠ φ.neg), fun ψ hψ => ?_, Provable.byContra (Provable.mono ?_ p)⟩
    · obtain ⟨hψΔ, hne⟩ := List.mem_filter.mp hψ
      exact (Set.mem_insert_iff.mp (hΔ ψ hψΔ)).resolve_left (by simpa using hne)
    · intro θ hθ
      by_cases h : θ = φ.neg
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hθ, by simpa using h⟩)
  obtain ⟨M, hM, w, env, hsat⟩ := model_existenceC hF hX hNH e he hcons
  exact hsat φ.neg (Set.mem_insert _ _)
    (hval M hM env fun ψ hψ => hsat ψ (Set.mem_insert_of_mem _ hψ))

/-- ⭐**Completeness for K45, KD45 and S5** in every presented context whose presentation is
    well-formed: a sequent valid in every model is provable. -/
theorem completenessC_presented (hF : ModalSys.Four = true) (hX : CluFlags)
    (hNH : ModalSys.hubFlags = true → ModalSys.FiveStrong = true → ModalSys.FourStrong = true)
    (e : CtxExpr)
    (he : e.Wf) {Δ : List (WFF σ e.denote 0)} {φ : WFF σ e.denote 0}
    (hval : ∀ (M : Model.{0, 0} σ), M.IndInvariant → ∀ {w : M.frame.W}
      (env : M.Env e.denote w),
      e.denote.NoProjLast → (∀ ψ ∈ Δ, M.sat env ψ) → M.sat env φ) :
    Provable Δ φ := by
  letI : e.denote.Presented := ⟨e, he.1, rfl⟩
  obtain ⟨Δ', hΔ', p⟩ := strong_completenessC hF hX hNH e he (S := {ψ | ψ ∈ Δ})
    fun M hM _ env hS => hval M hM env (Ctx.Presented.noProjLast _) hS
  exact Provable.mono hΔ' p

/-- ⭐**Compactness for K45, KD45 and S5**: a set of formulas is satisfiable when every finite subset
    is — in models of any universe. -/
theorem compactnessC (hF : ModalSys.Four = true) (hX : CluFlags)
    (hNH : ModalSys.hubFlags = true → ModalSys.FiveStrong = true → ModalSys.FourStrong = true)
    (e : CtxExpr) (he : e.Wf)
    {S : Set (WFF σ e.denote 0)}
    (hfin : ∀ Δ : List (WFF σ e.denote 0), (∀ ψ ∈ Δ, ψ ∈ S) →
      ∃ (M : Model.{u, v} σ) (_ : M.IndInvariant) (w : M.frame.W) (env : M.Env e.denote w),
        ∀ ψ ∈ Δ, M.sat env ψ) :
    WFF.SetSatisfiable S := by
  letI : e.denote.Presented := ⟨e, he.1, rfl⟩
  refine model_existenceC hF hX hNH e he fun Δ hΔ ⟨p⟩ => ?_
  obtain ⟨M, hM, w, env, hsat⟩ := hfin Δ hΔ
  exact Model.soundness p M hM env (Ctx.Presented.tame _) (Ctx.Presented.noProjLast _)
    env.openedT_noOpt hsat

end GArrow

end V12M
