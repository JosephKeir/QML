import QML.QML_v12m_GCompleteness
import QML.QML_v12m_GPair
import QML.QML_v12m_BCompactness

/-!
# QML v12m — the growing tree: every presented context, strong completeness, compactness

`completenessG` speaks of a world language `ctxOfE l`.  A presented context may show view items;
it is flattened into a world language as for B (`BFlat`), with the growing tree's child edge as
the pair for each view.

* `gpair`: the child edge and its pull-back (`sim_gchild_pull`), a `Pair` for the `□` view and for
  a `◇_x` view alike.  Under 4 a `□` view also shows kept items, which is why B's own pair
  (`pairBox`, 4 off) does not serve.
* `CtxExpr.gchain`: every well-formed presentation flattens into a world language.
* ⭐`completenessG_presented`, ⭐`model_existenceG`, ⭐`strong_completenessG`, ⭐`compactnessG`.
-/

namespace V12M

-- The growing tree is built in the `◇⁰`-free language: `NoOpt` is a scope assumption, asked of
-- every declaration (4 with `Opt` reads it in 4c, docs §12.53)
set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoOpt]

namespace GArrow

open BArrow

variable {σ : Signature}

/-- ⭐**Every well-formed presentation flattens into a world language**, as for B: a declared
    root by `Chain.insertRoot`, a view by the chain pushed under it and then the child edge. -/
noncomputable def _root_.V12M.CtxExpr.gchain (hF : ModalSys.Four = true) :
    (e : CtxExpr) → e.Fresh → e.Views → Σ l : List Entry, Chain σ e.denote (ctxOfE l)
  | .empty, _, _ => ⟨[], .nil ⟨.empty, trivial, rfl⟩⟩
  | .insertFree e u T, h, hv =>
      ⟨.decl T :: (e.gchain hF h.1 hv).1,
        (e.gchain hF h.1 hv).2.insertRoot T u (e.gchain hF h.1 hv).1.length h.2
          (ctxOfE_fresh le_rfl) noTopAt_off (Chain.tgtNTA_off _)⟩
  | .boxIn e, h, hv =>
      ⟨childE (e.gchain hF h hv).1 none .VTypeOne,
        ((e.gchain hF h hv).2.box).snoc
          (gpair hF _ none .VTypeOne (kContent_none _ _)) inferInstance⟩
  | .diaIn e _, h, hv =>
      ⟨childE (e.gchain hF h hv.1).1 (some _)
          ((e.gchain hF h hv.1).2.witness hv.2.choose_spec).choose,
        ((e.gchain hF h hv.1).2.dia hv.2.choose_spec).snoc
          (gpair hF _ (some _) _ ⟨fun _ e' => by
            cases e'
            exact ((e.gchain hF h hv.1).2.witness hv.2.choose_spec).choose_spec,
            fun _ _ => by keepopt_off⟩)
          inferInstance⟩
  | .optIn _ _ _, _, hv => absurd hv (CtxExpr.views_optIn_false ModalSys.NoOpt.noOpt)
  | .witAt _ _ _, _, hv => absurd hv.2.1 (by rw [ModalSys.NoOpt.noOpt]; decide)
  | .up _, h, _ => by up_scope h.2

/-! ## Completeness in every presented context -/

variable [Countable σ.FuncSyms] [Countable σ.RelSyms] [ModalSys.GrowSys]

/-- Completeness for 4 in any context flattened into a world language. -/
theorem completenessG_flat (hF : ModalSys.Four = true) {Γ : Ctx} {l : List Entry}
    (F : Flat σ Γ (ctxOfE l)) (hnp : Γ.NoProjLast) {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0}
    (hval : ∀ (M : Model.{0, 0} σ), M.IndInvariant → ∀ {w : M.frame.W}
      (env : M.Env Γ w), Γ.NoProjLast →
      (∀ ψ ∈ Δ, M.sat env ψ) → M.sat env φ) :
    Provable Δ φ := by
  refine F.prov (completenessG hF ?_)
  intro M hM w e _ hΔ
  rw [F.sat]
  exact hval M hM _ hnp fun ψ hψ => (F.sat e ψ).mp (hΔ _ (List.mem_map_of_mem hψ))

/-- ⭐**Completeness for 4 in every presented context** whose views are at declared witnesses
    (B off; T, D and strong 4 free). -/
theorem completenessG_presented (hF : ModalSys.Four = true) (e : CtxExpr) (he : e.Wf)
    {Δ : List (WFF σ e.denote 0)} {φ : WFF σ e.denote 0}
    (hval : ∀ (M : Model.{0, 0} σ), M.IndInvariant → ∀ {w : M.frame.W}
      (env : M.Env e.denote w),
      e.denote.NoProjLast → (∀ ψ ∈ Δ, M.sat env ψ) → M.sat env φ) :
    Provable Δ φ :=
  letI : e.denote.Presented := ⟨e, he.1, rfl⟩
  completenessG_flat hF ((e.gchain hF he.1 he.2).2.toFlat (Chain.tgtNTA_off _))
    (Ctx.Presented.noProjLast _) hval

/-! ## Model existence, strong completeness, compactness -/

/-- Model existence at a world language: the canonical model over a maximal consistent
    extension satisfies the set at its root. -/
theorem model_existenceG_ctxOf (hF : ModalSys.Four = true) {l₀ : List Entry}
    {S : Set (WFF σ (ctxOfE l₀) 0)} (hS : WFF.SetConsistent S) : WFF.SetSatisfiable S := by
  obtain ⟨hSM, hM₀⟩ := complete_spec (setConsistent_iff.mp hS)
  obtain ⟨hle, htruth, hmem₀⟩ := exists_canonG hF hM₀
  have hag : Model.Env.Agree hle (fun v T hv => gcanonEnv hM₀ (groot hF _) 0 v T (hle v T hv))
      (gcanonEnv hM₀ (groot hF _) 0) := fun _ _ _ => rfl
  exact ⟨gmodel hF hM₀, gmodel_indInvariant hM₀, groot hF _,
    fun v T hv => gcanonEnv hM₀ (groot hF _) 0 v T (hle v T hv),
    fun ψ hψ => (Model.sat_mono hag ψ).mp ((htruth _).mpr (hmem₀ ψ (hSM hψ)))⟩

/-- ⭐**Model existence** for 4 in every presented context whose presentation is
    well-formed. -/
theorem model_existenceG (hF : ModalSys.Four = true) (e : CtxExpr) (he : e.Wf)
    {S : Set (WFF σ e.denote 0)} (hS : WFF.SetConsistent S) : WFF.SetSatisfiable S :=
  letI : e.denote.Presented := ⟨e, he.1, rfl⟩
  ((e.gchain hF he.1 he.2).2.toFlat (Chain.tgtNTA_off _)).setSatisfiable
    (model_existenceG_ctxOf hF
      (((e.gchain hF he.1 he.2).2.toFlat (Chain.tgtNTA_off _)).setConsistent hS))

/-- ⭐**Strong completeness for 4**: a formula true in every model, world and environment
    satisfying a set of premises is derivable from finitely many of them. -/
theorem strong_completenessG (hF : ModalSys.Four = true) (e : CtxExpr) (he : e.Wf)
    {S : Set (WFF σ e.denote 0)} {φ : WFF σ e.denote 0}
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
  obtain ⟨M, hM, w, env, hsat⟩ := model_existenceG hF e he hcons
  exact hsat φ.neg (Set.mem_insert _ _)
    (hval M hM env fun ψ hψ => hsat ψ (Set.mem_insert_of_mem _ hψ))

/-- ⭐**Compactness for 4**: a set of formulas is satisfiable when every finite subset is — in
    models of any universe. -/
theorem compactnessG (hF : ModalSys.Four = true) (e : CtxExpr) (he : e.Wf)
    {S : Set (WFF σ e.denote 0)}
    (hfin : ∀ Δ : List (WFF σ e.denote 0), (∀ ψ ∈ Δ, ψ ∈ S) →
      ∃ (M : Model.{u, v} σ) (_ : M.IndInvariant) (w : M.frame.W) (env : M.Env e.denote w),
        ∀ ψ ∈ Δ, M.sat env ψ) :
    WFF.SetSatisfiable S := by
  letI : e.denote.Presented := ⟨e, he.1, rfl⟩
  refine model_existenceG hF e he fun Δ hΔ ⟨p⟩ => ?_
  obtain ⟨M, hM, w, env, hsat⟩ := hfin Δ hΔ
  exact Model.soundness p M hM env (Ctx.Presented.tame _) (Ctx.Presented.noProjLast _)
    env.openedT_noOpt hsat

end GArrow

end V12M
