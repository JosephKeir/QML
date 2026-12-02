import QML.QML_v12m_OBTruth
import QML.QML_v12m_OBLimit

/-!
# QML v12m — completeness for weak B with `◇⁰` and `⇑`, for `⇑`-free sequents (world languages)

With B weak, `Opt` on and `⇑` in force (`ModalSys.upOn`; so T, 4, 5 and strong B off; D in either
strength): ⭐`completenessOB`, a sequent of **`⇑`-free** formulas in a context of entries
(`ctxOfE l₀`, witness roots allowed) valid in every model is provable.  Its negation extends to a
maximal consistent theory `M₀`; OB's chain from `M₀` gives the canonical data (`obdata`) and model
(`obmodel`), a model proper (`ob_indInv`), whose root satisfies at its first stage exactly the
`⇑`-free members of the root's theory (`obtruth`), which contains `M₀` (⭐`exists_canonOB`).

The scope class the chain needs, `ModalSys.FourFalse` (4 off, nothing about `Opt`; docs §12.94),
is built from `upOn` here (`fourFalse_of_upOn`), so the construction is not vacuous.

The `⇑`-free restriction is §12.88 3's milestone; formulas with `⇑` need D's links (§12.82).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐With `⇑` in force, 4 is off: the chain's scope class holds. -/
theorem fourFalse_of_upOn (hU : ModalSys.upOn = true) : ModalSys.FourFalse :=
  ⟨ModalSys.noFour_of_upOn hU⟩

/-- ⭐⭐**OB's canonical model over a maximal consistent theory**: its root satisfies, at its first
    stage, exactly the `⇑`-free members of its theory, which contains `M₀`. -/
theorem exists_canonOB [ModalSys.FourFalse] (hU : ModalSys.upOn = true) {l₀ : List Entry}
    {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (hM₀ : Theory.IsMCS M₀) :
    ∃ hle : (ctxOfE l₀).Le (((obdata hU hM₀).w (obdata hU hM₀).actual).ctx 0),
      (∀ φ : WFF σ (((obdata hU hM₀).w (obdata hU hM₀).actual).ctx 0) 0, φ.upCount = 0 →
        ((obmodel (obdata hU hM₀) hU).sat
            (obcanonEnv (obdata hU hM₀) hU (obdata hU hM₀).actual 0) φ ↔
          φ ∈ ((obdata hU hM₀).w (obdata hU hM₀).actual).M 0)) ∧
      ∀ ψ ∈ M₀, WFF.mono hle ψ ∈ ((obdata hU hM₀).w (obdata hU hM₀).actual).M 0 := by
  have hg := (ext_obnet hU hM₀ (Nat.zero_le (obbirth M₀ (⟨0, trivial⟩ : OBBorn M₀ []) + 0))).grows
    [] trivial
  change GGrows ⟨l₀, M₀⟩ _ at hg
  exact ⟨ctxOfE_le_of_suffix hg.suf, fun φ hφ => obtruth _ _ φ hφ, fun ψ hψ => hg.sub ψ hψ⟩

/-- ⭐**Completeness for weak B with `◇⁰`, for `⇑`-free sequents** (T, 4 and 5 off; D either
    way): in a context of entries, a `⇑`-free sequent that holds in every model, at every world, in
    every environment, is provable. -/
theorem completenessOB (hU : ModalSys.upOn = true) {l₀ : List Entry}
    {Δ : List (WFF σ (ctxOfE l₀) 0)} {φ : WFF σ (ctxOfE l₀) 0}
    (hΔu : ∀ ψ ∈ Δ, ψ.upCount = 0) (hφu : φ.upCount = 0)
    (hval : ∀ (M : Model.{0, 0} σ), M.IndInvariant →
      ∀ {w : M.frame.W} (env : M.Env (ctxOfE l₀) w),
      (ctxOfE l₀).NoProjLast → (∀ ψ ∈ Δ, M.sat env ψ) → M.sat env φ) :
    Provable Δ φ := by
  haveI := fourFalse_of_upOn hU
  by_contra hnp
  let S : Set (WFF σ (ctxOfE l₀) 0) := {ψ | ψ ∈ Δ} ∪ {φ.neg}
  have hS : Theory.Consistent S := by
    rintro ⟨L, hL, p⟩
    refine hnp (Provable.byContra (Provable.mono (fun δ hδ => ?_) p))
    rcases hL δ hδ with h | h
    · exact List.mem_cons_of_mem _ h
    · rw [Set.mem_singleton_iff.mp h]
      exact List.mem_cons_self
  obtain ⟨hSM, hM₀⟩ := complete_spec hS
  obtain ⟨hle, htruth, hmem₀⟩ := exists_canonOB hU hM₀
  set D := obdata hU hM₀
  let env₀ : (obmodel D hU).Env (ctxOfE l₀) D.actual :=
    { val := fun v T hv => obcanonEnv D hU D.actual 0 v T (hle v T hv)
      wit := fun y X hy => (obcanonEnv D hU D.actual 0).wit y X (hle.wit y X hy)
      opened := fun z Z _ hv =>
        ((Ctx.Flat.noTopDia inferInstance) z .dia Z (Or.inl rfl) hv).elim
      up := fun _ => Frame.Stack.absentAll _ }
  have hag : Model.Env.Agree hle env₀ (obcanonEnv D hU D.actual 0) := fun _ _ _ => rfl
  have hwag : Model.Env.WitAgree hle env₀ (obcanonEnv D hU D.actual 0) := fun _ _ _ => rfl
  have hup : Model.Env.UpAgree hle env₀ (obcanonEnv D hU D.actual 0) :=
    upAgree_of_home_none (ctxOfE_home l₀)
  have hmem : ∀ ψ ∈ S, WFF.mono hle ψ ∈ (D.w D.actual).M 0 :=
    fun ψ hψ => hmem₀ ψ (hSM hψ)
  have hsat := hval (obmodel D hU) (ob_indInv D hU) env₀
    (Ctx.Presented.noProjLast _) fun ψ hψ =>
      (Model.sat_mono hag ψ (fun _ => hwag) hup).mp
        ((htruth _ (by rw [WFF.upCount_mono]; exact hΔu ψ hψ)).mpr (hmem ψ (Or.inl hψ)))
  have hφ := (htruth _ (by rw [WFF.upCount_mono]; exact hφu)).mp
    ((Model.sat_mono hag φ (fun _ => hwag) hup).mpr hsat)
  exact ((D.w D.actual).mcs 0).neg_mem_iff.mp (hmem φ.neg (Or.inr rfl)) hφ

/-- ⭐**Soundness and completeness for weak B with `◇⁰`, for `⇑`-free sequents**, in a context of
    entries. -/
theorem provable_iff_validOB (hU : ModalSys.upOn = true) {l₀ : List Entry}
    {Δ : List (WFF σ (ctxOfE l₀) 0)} {φ : WFF σ (ctxOfE l₀) 0}
    (hΔu : ∀ ψ ∈ Δ, ψ.upCount = 0) (hφu : φ.upCount = 0) :
    Provable Δ φ ↔ ∀ (M : Model.{0, 0} σ), M.IndInvariant →
      ∀ {w : M.frame.W} (env : M.Env (ctxOfE l₀) w),
      (ctxOfE l₀).NoProjLast → (∀ ψ ∈ Δ, M.sat env ψ) → M.sat env φ :=
  ⟨fun ⟨p⟩ M hM _ env hnp hΔ =>
    Model.soundness_up p M hM env (fun h => absurd hU (by rw [h]; decide)) hnp
      (fun z _ _ hv => (ctxOfE_noTopAt _ z _ hv).elim)
      (Model.homesOK_of_home_none _ (ctxOfE_home l₀)) hΔ,
    completenessOB hU hΔu hφu⟩

end OBArrow

end V12M
