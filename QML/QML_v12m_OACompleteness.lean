import QML.QML_v12m_OATruth

/-!
# QML v12m — completeness for K4 and KD4 with `◇⁰` (world languages)

With 4, `Opt` on and `keepOpt` off (arrow witnesses, `ModalSys.arrowWit`; so T off; D in either
strength; strong 4 off, `ModalSys.OAWeak`, until 4d): ⭐`completenessOA`, a sequent in a context
of entries (`ctxOfE l₀`, the root's starting language, witness roots allowed) valid in every model
is provable.  Its negation extends to a maximal consistent theory `M₀`; the growing tree from `M₀`
gives the canonical model with arrow witnesses (`oamodel`), a model proper (`oa_indInv`), whose root
satisfies at its first stage exactly the root's theory (`oatruth`), which contains `M₀`
(⭐`exists_canonOA`).  With `Opt` on 5 is off, so the root is no hub.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms] [ModalSys.OAWeak]

/-- ⭐⭐**The canonical model with arrow witnesses over a maximal consistent theory**: its root
    satisfies, at its first stage, exactly its theory, which contains `M₀`. -/
theorem exists_canonOA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (hM₀ : Theory.IsMCS M₀) :
    ∃ hle : (ctxOfE l₀).Le (ctxOfE (glat (groot hF M₀) 0)),
      (∀ φ : WFF σ (ctxOfE (glat (groot hF M₀) 0)) 0,
        (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ (groot hF M₀) 0) φ ↔
          φ ∈ (gw hM₀ (groot hF M₀)).M 0) ∧
      ∀ ψ ∈ M₀, WFF.mono hle ψ ∈ (gw hM₀ (groot hF M₀)).M 0 := by
  have hV : ModalSys.Five = false := by
    cases h : ModalSys.Five
    · rfl
    · exact (oa_absurd hwa (ModalSys.noOpt_of_Five h)).elim
  have hst : (gnet hF M₀ 0).st [] = ⟨l₀, M₀⟩ :=
    GNetSt.init_st (GNetSt.not_hubOn_of_flags (by
      simp [ModalSys.hubFlags, ModalSys.axNeed, ModalSys.liftsProved, hV])) []
  have hg := (ext_gnet hF hM₀ (Nat.zero_le (gbirth hF M₀ (groot hF M₀).2 + 0))).grows [] trivial
  rw [hst] at hg
  exact ⟨ctxOfE_le_of_suffix hg.suf, oatruth (groot hF M₀) 0, fun ψ hψ => hg.sub ψ hψ⟩

/-- ⭐**Completeness for K4 and KD4 with `◇⁰`** (D free, strong 4 off): in a context of entries, a
    sequent that holds in every model, at every world, in every environment, is provable. -/
theorem completenessOA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    {l₀ : List Entry} {Δ : List (WFF σ (ctxOfE l₀) 0)} {φ : WFF σ (ctxOfE l₀) 0}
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
  obtain ⟨hle, htruth, hmem₀⟩ := exists_canonOA hF hwa hM₀
  let env₀ : (oamodel hF hwa hM₀).Env (ctxOfE l₀) (groot hF _) :=
    { val := fun v T hv => oacanonEnv hwa hM₀ (groot hF _) 0 v T (hle v T hv)
      wit := fun y X hy => (oacanonEnv hwa hM₀ (groot hF _) 0).wit y X (hle.wit y X hy)
      opened := fun z Z _ hv =>
        ((Ctx.Flat.noTopDia inferInstance) z .dia Z (Or.inl rfl) hv).elim }
  have hag : Model.Env.Agree hle env₀ (oacanonEnv hwa hM₀ (groot hF _) 0) := fun _ _ _ => rfl
  have hwag : Model.Env.WitAgree hle env₀ (oacanonEnv hwa hM₀ (groot hF _) 0) :=
    fun _ _ _ => rfl
  have hmem : ∀ ψ ∈ S, WFF.mono hle ψ ∈ (gw hM₀ (groot hF _)).M 0 :=
    fun ψ hψ => hmem₀ ψ (hSM hψ)
  have hsat := hval (oamodel hF hwa hM₀) (oa_indInv hF hwa hM₀) env₀
    (Ctx.Presented.noProjLast _) fun ψ hψ =>
      (Model.sat_mono hag ψ (fun _ => hwag)).mp ((htruth _).mpr (hmem ψ (Or.inl hψ)))
  have hφ := (htruth _).mp ((Model.sat_mono hag φ (fun _ => hwag)).mpr hsat)
  exact ((gw hM₀ (groot hF _)).mcs 0).neg_mem_iff.mp (hmem φ.neg (Or.inr rfl)) hφ

/-- ⭐**Soundness and completeness for K4 and KD4 with `◇⁰`**, in a context of entries. -/
theorem provable_iff_validOA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    {l₀ : List Entry} {Δ : List (WFF σ (ctxOfE l₀) 0)} {φ : WFF σ (ctxOfE l₀) 0} :
    Provable Δ φ ↔ ∀ (M : Model.{0, 0} σ), M.IndInvariant →
      ∀ {w : M.frame.W} (env : M.Env (ctxOfE l₀) w),
      (ctxOfE l₀).NoProjLast → (∀ ψ ∈ Δ, M.sat env ψ) → M.sat env φ :=
  ⟨fun ⟨p⟩ M hM _ env hnp =>
    Model.soundness p M hM env (Ctx.Presented.tame _) hnp
      (fun z _ _ hv => (ctxOfE_noTopAt _ z _ hv).elim),
    completenessOA hF hwa⟩

end GArrow

end V12M
