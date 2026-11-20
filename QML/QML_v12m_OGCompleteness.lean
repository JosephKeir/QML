import QML.QML_v12m_OGTruth

/-!
# QML v12m — completeness for T and 4 with `◇⁰` on the growing tree (world languages)

With T, 4 and `Opt` on (`NoArrowWit`; D in either strength; strong T and strong 4 off,
`ModalSys.OGWeak`, until 4d): ⭐`completenessOG`, a sequent in a context of declared variables
(`ctxOfE l₀`, the root's starting language) valid in every model is provable.  Its negation extends
to a maximal consistent theory `M₀`; the growing tree from `M₀` gives the `◇⁰` canonical model
(`ogmodel`), a model proper (`og_indInv`), whose root satisfies at its first stage exactly the
root's theory (`ogtruth`), which contains `M₀` (⭐`exists_canonOG`).  T makes the root no hub.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms] [ModalSys.OGWeak]

/-- ⭐⭐**The `◇⁰` canonical model over a maximal consistent theory**: its root satisfies, at its
    first stage, exactly its theory, which contains `M₀`. -/
theorem exists_canonOG (hF : ModalSys.Four = true) (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}
    (hM₀ : Theory.IsMCS M₀) :
    ∃ hle : (ctxOfE l₀).Le (ctxOfE (glat (groot hF M₀) 0)),
      (∀ φ : WFF σ (ctxOfE (glat (groot hF M₀) 0)) 0,
        (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ (groot hF M₀) 0) φ ↔
          φ ∈ (gw hM₀ (groot hF M₀)).M 0) ∧
      ∀ ψ ∈ M₀, WFF.mono hle ψ ∈ (gw hM₀ (groot hF M₀)).M 0 := by
  have hst : (gnet hF M₀ 0).st [] = ⟨l₀, M₀⟩ :=
    GNetSt.init_st (GNetSt.not_hubOn_of_flags (by
      simp [ModalSys.hubFlags, ModalSys.axNeed, hT])) []
  have hg := (ext_gnet hF hM₀ (Nat.zero_le (gbirth hF M₀ (groot hF M₀).2 + 0))).grows [] trivial
  rw [hst] at hg
  exact ⟨ctxOfE_le_of_suffix hg.suf, ogtruth (groot hF M₀) 0, fun ψ hψ => hg.sub ψ hψ⟩

/-- ⭐**Completeness for T and 4 with `◇⁰`** (D free, strong T and 4 off): in a context of
    declared variables, a sequent that holds in every model, at every world, in every environment,
    is provable. -/
theorem completenessOG (hF : ModalSys.Four = true) (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) {l₀ : List Entry}
    {Δ : List (WFF σ (ctxOfE l₀) 0)} {φ : WFF σ (ctxOfE l₀) 0}
    (hval : ∀ (M : Model.{0, 0} σ), M.IndInvariant →
      ∀ {w : M.frame.W} (env : M.Env (ctxOfE l₀) w),
      (ctxOfE l₀).NoProjLast → (∀ ψ ∈ Δ, M.sat env ψ) → M.sat env φ) :
    Provable Δ φ := by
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
  obtain ⟨hle, htruth, hmem₀⟩ := exists_canonOG hF hT hO hM₀
  let env₀ : (ogmodel hF hT hO hM₀).Env (ctxOfE l₀) (groot hF _) := fun v T hv =>
    ogcanonEnv hT hO hM₀ (groot hF _) 0 v T (hle v T hv)
  have hag : Model.Env.Agree hle env₀ (ogcanonEnv hT hO hM₀ (groot hF _) 0) := fun _ _ _ => rfl
  have hmem : ∀ ψ ∈ S, WFF.mono hle ψ ∈ (gw hM₀ (groot hF _)).M 0 :=
    fun ψ hψ => hmem₀ ψ (hSM hψ)
  have hsat := hval (ogmodel hF hT hO hM₀) (og_indInv hF hT hO hM₀) env₀
    (Ctx.Presented.noProjLast _) fun ψ hψ =>
      (Model.sat_mono hag ψ (fun _ => og_witAgree _ _ _)).mp
        ((htruth _).mpr (hmem ψ (Or.inl hψ)))
  have hφ := (htruth _).mp ((Model.sat_mono hag φ (fun _ => og_witAgree _ _ _)).mpr hsat)
  exact ((gw hM₀ (groot hF _)).mcs 0).neg_mem_iff.mp (hmem φ.neg (Or.inr rfl)) hφ

/-- ⭐**Soundness and completeness for T and 4 with `◇⁰`**, in a context of declared
    variables. -/
theorem provable_iff_validOG (hF : ModalSys.Four = true) (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) {l₀ : List Entry}
    {Δ : List (WFF σ (ctxOfE l₀) 0)} {φ : WFF σ (ctxOfE l₀) 0} :
    Provable Δ φ ↔ ∀ (M : Model.{0, 0} σ), M.IndInvariant →
      ∀ {w : M.frame.W} (env : M.Env (ctxOfE l₀) w),
      (ctxOfE l₀).NoProjLast → (∀ ψ ∈ Δ, M.sat env ψ) → M.sat env φ :=
  ⟨fun ⟨p⟩ M hM _ env hnp =>
    Model.soundness p M hM env (Ctx.Presented.tame _) hnp
      (fun z _ _ hv => (ctxOfE_noTopAt _ z _ hv).elim),
    completenessOG hF hT hO⟩

end GArrow

end V12M
