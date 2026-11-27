import QML.QML_v12m_OGFlat
import QML.QML_v12m_TCanonOpenT
import QML.QML_v12m_OAFlat

/-!
# QML v12m — completeness with `◇⁰`, across the systems built so far

The `Opt` side of the cube dispatch (`QML_v12m_CubeComplete` is the `◇⁰`-free side).  With `Opt`
on, B and 5 are off (`ModalSys.optStage`); `ModalSys.OptSys` says which of the rest have a
canonical model so far:

* 4 off: K, KD, KT and KDT, strong T in either form or both — M2's tree (`OCanon`, route 2,
  `completenessO`);
* 4 on with T: KT4 and KDT4, every strong form of D, T and 4 (4d) — the `◇⁰` model on the
  growing tree (`GArrow.ogmodel`, `GArrow.completenessOG_presented`; the lifts by
  `GArrow.og_keepLift`, 4d-A; strong T by faithfulness, `GArrow.ogfaith`, 4d-B);
* 4 on without T: K4 and KD4, every strong form of D and 4 (4d-C) — the growing tree with arrow
  witnesses (4c-i: `GArrow.oamodel`, `GArrow.completenessOA_presented`; the lifts by
  `GArrow.oa_keepLift`).

So every system with `◇⁰` (B and 5 off) is complete.

⭐`completenessOpt`, ⭐`provable_iff_validOpt`: in a well-formed presented context, a sequent that
holds in every model, in every environment respecting its identity contents (`ValidO`), is
provable, and conversely; ⭐`model_existenceOpt`, ⭐`strong_completenessOpt`, ⭐`compactnessOpt`
(M2's side by `model_existenceT`, `model_existenceO`; the tree's by `model_existenceOG` and
`model_existenceOA`; through route 2 for sets, `satisfiable_optInT`, `satisfiable_optIn`).
-/

namespace V12M

/-! ## The systems with 4, named -/

/-- K4 with the box view of possible objects (arrow witnesses). -/
def ModalSys.K4Opt : ModalSys :=
  { T := false, Four := true, TStrongW := false, D := false, DStrongW := false, B := false,
    BStrong := false, BStrongW := false, FourStrong := false, FourStrongW := false,
    Five := false, FiveStrong := false, Opt := true }

/-- KD4 with the box view of possible objects (arrow witnesses). -/
def ModalSys.KD4Opt : ModalSys :=
  { T := false, Four := true, TStrongW := false, D := true, DStrongW := false, B := false,
    BStrong := false, BStrongW := false, FourStrong := false, FourStrongW := false,
    Five := false, FiveStrong := false, Opt := true }

/-- KD4 with strong D and the box view of possible objects (arrow witnesses). -/
def ModalSys.KDS4Opt : ModalSys :=
  { T := false, Four := true, TStrongW := false, D := true, DStrongW := true, B := false,
    BStrong := false, BStrongW := false, FourStrong := false, FourStrongW := false,
    Five := false, FiveStrong := false, Opt := true }

/-- KT4 (S4) with the box view of possible objects. -/
def ModalSys.KT4Opt : ModalSys :=
  { T := true, Four := true, TStrongW := false, D := false, DStrongW := false, B := false,
    BStrong := false, BStrongW := false, FourStrong := false, FourStrongW := false,
    Five := false, FiveStrong := false, Opt := true }

/-- KDT4 with the box view of possible objects. -/
def ModalSys.KDT4Opt : ModalSys :=
  { T := true, Four := true, TStrongW := false, D := true, DStrongW := false, B := false,
    BStrong := false, BStrongW := false, FourStrong := false, FourStrongW := false,
    Five := false, FiveStrong := false, Opt := true }

/-- KDT4 with strong D and the box view of possible objects. -/
def ModalSys.KDST4Opt : ModalSys :=
  { T := true, Four := true, TStrongW := false, D := true, DStrongW := true, B := false,
    BStrong := false, BStrongW := false, FourStrong := false, FourStrongW := false,
    Five := false, FiveStrong := false, Opt := true }

/-- S4 with every strong form of T and 4 (both lifts, strong T in both forms) and the box view of
    possible objects. -/
def ModalSys.KT4AllOpt : ModalSys :=
  { T := true, Four := true, TStrongW := true, D := false, DStrongW := false, B := false,
    BStrong := false, BStrongW := false, FourStrong := true, FourStrongW := true,
    Five := false, FiveStrong := false, Opt := true, TStrong := true }

/-- S4 with both of strong 4's lifts and the box view of possible objects. -/
def ModalSys.KT4LiftsOpt : ModalSys :=
  { T := true, Four := true, TStrongW := false, D := false, DStrongW := false, B := false,
    BStrong := false, BStrongW := false, FourStrong := true, FourStrongW := true,
    Five := false, FiveStrong := false, Opt := true }

variable [ModalSys]

/-- ⭐**The systems with `◇⁰` and a canonical model.**  Not a statement of what is coherent, but
    of what is built. -/
class ModalSys.OptSys [ModalSys] : Prop extends ModalSys.NoBO where
  opt : ModalSys.Opt = true

omit [ModalSys] in
theorem ModalSys.KT4Opt_optSys : @ModalSys.OptSys ModalSys.KT4Opt :=
  @ModalSys.OptSys.mk ModalSys.KT4Opt (@ModalSys.NoBO.mk ModalSys.KT4Opt rfl) rfl

omit [ModalSys] in
theorem ModalSys.KDT4Opt_optSys : @ModalSys.OptSys ModalSys.KDT4Opt :=
  @ModalSys.OptSys.mk ModalSys.KDT4Opt (@ModalSys.NoBO.mk ModalSys.KDT4Opt rfl) rfl

omit [ModalSys] in
theorem ModalSys.KDST4Opt_optSys : @ModalSys.OptSys ModalSys.KDST4Opt :=
  @ModalSys.OptSys.mk ModalSys.KDST4Opt (@ModalSys.NoBO.mk ModalSys.KDST4Opt rfl) rfl

omit [ModalSys] in
theorem ModalSys.KT4AllOpt_optSys : @ModalSys.OptSys ModalSys.KT4AllOpt :=
  @ModalSys.OptSys.mk ModalSys.KT4AllOpt (@ModalSys.NoBO.mk ModalSys.KT4AllOpt rfl) rfl

omit [ModalSys] in
theorem ModalSys.KT4LiftsOpt_optSys : @ModalSys.OptSys ModalSys.KT4LiftsOpt :=
  @ModalSys.OptSys.mk ModalSys.KT4LiftsOpt (@ModalSys.NoBO.mk ModalSys.KT4LiftsOpt rfl) rfl

/-- K4 with `◇⁰` and both of strong 4's lifts, D strong too (KD4 with every strong form). -/
def ModalSys.KD4AllOpt : ModalSys :=
  { T := false, Four := true, TStrongW := false, D := true, DStrongW := true, B := false,
    BStrong := false, BStrongW := false, FourStrong := true, FourStrongW := true,
    Five := false, FiveStrong := false, Opt := true }

omit [ModalSys] in
theorem ModalSys.KD4AllOpt_optSys : @ModalSys.OptSys ModalSys.KD4AllOpt :=
  @ModalSys.OptSys.mk ModalSys.KD4AllOpt (@ModalSys.NoBO.mk ModalSys.KD4AllOpt rfl) rfl

omit [ModalSys] in
theorem ModalSys.K4Opt_optSys : @ModalSys.OptSys ModalSys.K4Opt :=
  @ModalSys.OptSys.mk ModalSys.K4Opt (@ModalSys.NoBO.mk ModalSys.K4Opt rfl) rfl

omit [ModalSys] in
theorem ModalSys.KD4Opt_optSys : @ModalSys.OptSys ModalSys.KD4Opt :=
  @ModalSys.OptSys.mk ModalSys.KD4Opt (@ModalSys.NoBO.mk ModalSys.KD4Opt rfl) rfl

omit [ModalSys] in
theorem ModalSys.KDS4Opt_optSys : @ModalSys.OptSys ModalSys.KDS4Opt :=
  @ModalSys.OptSys.mk ModalSys.KDS4Opt (@ModalSys.NoBO.mk ModalSys.KDS4Opt rfl) rfl

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms] [ModalSys.OptSys]

/-- ⭐**Completeness with `◇⁰`** in every well-formed presented context, for every system of
    `ModalSys.OptSys`. -/
theorem completenessOpt (e : CtxExpr) (he : e.Wf) {Δ : List (WFF σ e.denote 0)}
    {φ : WFF σ e.denote 0} (hval : ValidO Δ φ) : Provable Δ φ := by
  have hO := ModalSys.OptSys.opt
  by_cases hF : ModalSys.Four = true
  · by_cases hT : ModalSys.T = true
    · haveI : ModalSys.NoArrowWit :=
        ⟨fun _ => by simp [ModalSys.keepOpt, ModalSys.keepOnly, hT, hF, hO]⟩
      exact GArrow.completenessOG_presented hF hT hO e he hval
    · have hwa : ModalSys.arrowWit = true := ModalSys.arrowWit_iff.mpr
        ⟨hO, ModalSys.keepOpt_false_of_noT (Bool.eq_false_iff.mpr hT)⟩
      exact GArrow.completenessOA_presented hF hwa e he hval
  · haveI : ModalSys.NoFourO := ⟨Bool.eq_false_iff.mpr hF⟩
    letI : e.denote.Presented := ⟨e, he.1, rfl⟩
    exact completenessO hO hval

/-- ⭐**Soundness and completeness with `◇⁰`** in every well-formed presented context. -/
theorem provable_iff_validOpt (e : CtxExpr) (he : e.Wf) {Δ : List (WFF σ e.denote 0)}
    {φ : WFF σ e.denote 0} : Provable Δ φ ↔ ValidO Δ φ :=
  letI : e.denote.Presented := ⟨e, he.1, rfl⟩
  ⟨fun ⟨p⟩ M hM _ env hnp hop hΔ =>
    Model.soundness p M hM env (Ctx.Presented.tame _) hnp hop hΔ,
    completenessOpt e he⟩

/-- ⭐**Model existence with `◇⁰`**: in a well-formed presented context a consistent set is
    satisfiable, in an environment respecting its identity contents. -/
theorem model_existenceOpt (e : CtxExpr) (he : e.Wf) {S : Set (WFF σ e.denote 0)}
    (hS : WFF.SetConsistent S) : WFF.SetSatisfiableO S := by
  have hO := ModalSys.OptSys.opt
  by_cases hF : ModalSys.Four = true
  · by_cases hT : ModalSys.T = true
    · haveI : ModalSys.NoArrowWit :=
        ⟨fun _ => by simp [ModalSys.keepOpt, ModalSys.keepOnly, hT, hF, hO]⟩
      exact GArrow.model_existenceOG hF hT hO e he hS
    · have hwa : ModalSys.arrowWit = true := ModalSys.arrowWit_iff.mpr
        ⟨hO, ModalSys.keepOpt_false_of_noT (Bool.eq_false_iff.mpr hT)⟩
      exact GArrow.model_existenceOA hF hwa e he hS
  · haveI : ModalSys.NoFourO := ⟨Bool.eq_false_iff.mpr hF⟩
    letI : e.denote.Presented := ⟨e, he.1, rfl⟩
    exact model_existenceO hO hS

/-- ⭐**Strong completeness with `◇⁰`**: a formula true in every model, world and environment
    respecting its identity contents that satisfy a set of premises is derivable from finitely
    many of them. -/
theorem strong_completenessOpt (e : CtxExpr) (he : e.Wf) {S : Set (WFF σ e.denote 0)}
    {φ : WFF σ e.denote 0}
    (hval : ∀ (M : Model.{0, 0} σ), M.IndInvariant → ∀ {w : M.frame.W} (env : M.Env e.denote w),
      env.OpenedT → (∀ ψ ∈ S, M.sat env ψ) → M.sat env φ) :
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
  obtain ⟨M, hM, w, env, hop, hsat⟩ := model_existenceOpt e he hcons
  exact hsat φ.neg (Set.mem_insert _ _)
    (hval M hM env hop fun ψ hψ => hsat ψ (Set.mem_insert_of_mem _ hψ))

/-- ⭐**Compactness with `◇⁰`**: a set of formulas is satisfiable (respecting identity contents)
    when every finite subset is — in models of any universe. -/
theorem compactnessOpt (e : CtxExpr) (he : e.Wf) {S : Set (WFF σ e.denote 0)}
    (hfin : ∀ Δ : List (WFF σ e.denote 0), (∀ ψ ∈ Δ, ψ ∈ S) →
      ∃ (M : Model.{u, v} σ) (_ : M.IndInvariant) (w : M.frame.W) (env : M.Env e.denote w),
        env.OpenedT ∧ ∀ ψ ∈ Δ, M.sat env ψ) :
    WFF.SetSatisfiableO S := by
  letI : e.denote.Presented := ⟨e, he.1, rfl⟩
  refine model_existenceOpt e he fun Δ hΔ ⟨p⟩ => ?_
  obtain ⟨M, hM, w, env, hop, hsat⟩ := hfin Δ hΔ
  exact Model.soundness p M hM env (Ctx.Presented.tame _) (Ctx.Presented.noProjLast _) hop hsat

end V12M
