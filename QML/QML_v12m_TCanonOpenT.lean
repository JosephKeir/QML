import QML.QML_v12m_TCanonKT
import QML.QML_v12m_Compactness
import QML.QML_v12m_CtxComm
import QML.QML_v12m_OpenT

/-!
# QML v12m — contexts with identity views opened at the top (route 2)

Completeness so far is for contexts declaring no address that ends in an identity reading
(`Ctx.NoTopAt`).  Here the rest (docs §12.36, route 2):

* **The steps of a presentation commute** with an identity opening: a free declaration and an arrow
  opening only add entries at other addresses (`Ctx.insert_optInT_comm`, `Ctx.optIn_optInT_comm`).
  So ⭐`CtxExpr.normT`: every presented context **is** `Γ'.optInTs L` with `Γ'` presented and
  `NoTopAt`, the identity openings that took effect moved to the end (one that did nothing where it
  stood is dropped).
* Then one reduction, iterated: a sequent over `C.optInT y` says what `◇⁰ᵀ_y ⊤` and `◇⁰ᵀ_y` of its
  formulas say over `C`.
-/

namespace V12M

set_option linter.unusedSectionVars false

-- `NoFourO` is a scope assumption (4 off with `Opt`, until 4c), asked of every declaration
set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoFourO] [ModalSys.NoBO]

open OCanon

/-! ## Contexts: extensionality and commutation -/

/-! ## The normal form of a presentation -/

theorem Ctx.noTopAt_empty : Ctx.empty.NoTopAt := fun _ _ h => by cases h

/-- ⭐**Identity openings move to the end of a presentation**: every presented context is a context
    with no identity reading at its top, presented, with the openings that took effect applied
    last. -/
theorem CtxExpr.normT : ∀ e : CtxExpr, e.Fresh → ∃ (e' : CtxExpr) (L : List VarSymb),
    e'.Fresh ∧ e'.denote.NoTopAt ∧ e'.denote.OptTEff L ∧ e.denote = e'.denote.optInTs L
  | .empty, _ => ⟨.empty, [], trivial, Ctx.noTopAt_empty, trivial, rfl⟩
  | .insertFree e u T, ⟨hf, hu⟩ => by
      obtain ⟨e', L, hf', hna, heff, heq⟩ := CtxExpr.normT e hf
      have hu' : e'.denote.RootFresh (.free u) := by
        refine ⟨fun v hv => ?_, fun y hy => ?_⟩
        · cases hd : e'.denote v with
          | none => rfl
          | some U =>
              have h₁ := Ctx.optInTs_ty_le e'.denote L hd
              rw [← heq, hu v hv] at h₁
              cases h₁
        · have h₁ := hu.wit y hy
          rwa [heq, Ctx.optInTs_wit] at h₁
      refine ⟨.insertFree e' u T, L, ⟨hf', hu'⟩, Ctx.NoTopAt.insert' hna _ _,
        heff.mono (Ctx.le_insert hu' T), ?_⟩
      change e.denote.insert (.free u) T = (e'.denote.insert (.free u) T).optInTs L
      rw [heq, Ctx.insert_optInTs_comm hu' T heff]
  | .boxIn e, hf => ⟨.boxIn e, [], hf, Ctx.noTopAt_boxIn _, trivial, rfl⟩
  | .diaIn e x, hf => ⟨.diaIn e x, [], hf, Ctx.noTopAt_diaIn _ x, trivial, rfl⟩
  | .optIn e .arrow z, hf => by
      obtain ⟨e', L, hf', hna, heff, heq⟩ := CtxExpr.normT e hf
      refine ⟨.optIn e' .arrow z, L, hf', Ctx.NoTopAt.optIn' hna z,
        heff.mono (Ctx.le_optIn _ z), ?_⟩
      change e.denote.optIn z = (e'.denote.optIn z).optInTs L
      rw [heq, Ctx.optIn_optInTs_comm z heff]
  | .witAt e u X, ⟨hf, hu⟩ => by
      obtain ⟨e', L, hf', hna, heff, heq⟩ := CtxExpr.normT e hf
      have hu' : e'.denote.RootFresh (.free u) := by
        refine ⟨fun v hv => ?_, fun y hy => ?_⟩
        · cases hd : e'.denote v with
          | none => rfl
          | some U =>
              have h₁ := Ctx.optInTs_ty_le e'.denote L hd
              rw [← heq, hu v hv] at h₁
              cases h₁
        · have h₁ := hu.wit y hy
          rwa [heq, Ctx.optInTs_wit] at h₁
      refine ⟨.witAt e' u X, L, ⟨hf', hu'⟩, fun v T hv => hna v T (Ctx.addWit_ty_some hv),
        heff.mono (Ctx.le_addWit hu' X), ?_⟩
      change e.denote.addWit u X = (e'.denote.addWit u X).optInTs L
      rw [heq, Ctx.addWit_optInTs_comm]
  | .optIn e .ident y, hf => by
      obtain ⟨e', L, hf', hna, heff, heq⟩ := CtxExpr.normT e hf
      change ∃ (e'' : CtxExpr) (L' : List VarSymb), e''.Fresh ∧ e''.denote.NoTopAt ∧
        e''.denote.OptTEff L' ∧ e.denote.optInT y = e''.denote.optInTs L'
      cases hw : e.denote.witT y with
      | none =>
          rw [Ctx.optInT_of_witT_none hw]
          exact ⟨e', L, hf', hna, heff, heq⟩
      | some X =>
          refine ⟨e', y :: L, hf', hna, ⟨heff, X, heq ▸ hw⟩, ?_⟩
          rw [heq]
          rfl
  | .up _, hf => by up_scope hf.2

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]

namespace OCanon

open Canon

variable (hO : ModalSys.Opt = true)

include hO in
/-- ⭐**Model existence with `Opt` on, T included**: a consistent set in a presented context
    declaring no identity reading is satisfiable — the construction of `completenessT` from the
    set. -/
theorem model_existenceT {Γ : Ctx} [Γ.Presented] (hΓ : Γ.NoTopAt) {S : Set (WFF σ Γ 0)}
    (hS : WFF.SetConsistent S) : WFF.SetSatisfiableO S := by
  have hfresh : ∀ d n, Γ.RootFresh (.free (Canon.names (Ctx.Presented.bound Γ) d n)) :=
    fun _ _ => Ctx.Presented.fresh_bound _ (Nat.le_add_right _ _)
  -- the first pass: the plain world refuting the sequent
  let L₀ : WorldLang := WorldLang.const Γ (fun _ => .VTypeOne)
    (Canon.names (Ctx.Presented.bound Γ) 0) (Canon.names_injective _ _) (hfresh 0)
  let S₀ : Set ((L₀.pre []).Sentence σ) := {s | ∃ ψ ∈ S, s = ⟨0, ψ⟩}
  have hS₀ : StageSys.Consistent S₀ := by
    rintro m ⟨Δ', hΔ', p⟩
    refine hS Δ' (fun δ hδ => ?_) p
    obtain ⟨s, ⟨ψ, hψ, rfl⟩, hle, rfl⟩ := hΔ' δ hδ
    convert hψ using 1
    exact WFF.mono_refl _ _
  let w₁ : Canon.World σ (Ctx.Presented.bound Γ) :=
    Canon.World.ofHenkin 0 L₀ (fun _ => rfl) (fun _ d n _ => hfresh d n) (fun _ _ _ => hΓ)
      S₀ hS₀ none
  -- presence, as the first pass decides it
  let P : VarSymb → Prop := fun y => ∃ hy : ∃ X, Γ.wit y = some X,
    (⟨(0, 0), WFF.optx hO .arrow y hy .top⟩ : w₁.L.sys.Sentence σ) ∈ w₁.T
  let Lr := witList Γ P
  have hlift : ∀ m : ℕ, ((0, 0) : ℕ × ℕ) ≤ (m, 0) := fun _ => ⟨Nat.zero_le _, le_rfl⟩
  -- the second pass: the present witnesses opened
  let L₁ : WorldLang := WorldLang.const (Γ.optIns Lr) (fun _ => .VTypeOne)
    (Canon.names (Ctx.Presented.bound Γ) 0) (Canon.names_injective _ _)
    (fun n => (hfresh 0 n).optIns Lr)
  let S₁ : Set ((L₁.pre []).Sentence σ) :=
    {s | ∃ ψ : WFF σ Γ 0, (⟨(s.1, 0), ψ⟩ : w₁.L.sys.Sentence σ) ∈ w₁.T ∧
      s.2 = WFF.mono (Ctx.le_optIns Γ Lr) ψ}
  have hS₁ : StageSys.Consistent S₁ := by
    intro m
    rintro ⟨Δ', hΔ', ⟨p⟩⟩
    have key : ∀ δ ∈ Δ', ∃ ψ : WFF σ Γ 0,
        (⟨(m, 0), ψ⟩ : w₁.L.sys.Sentence σ) ∈ w₁.T ∧
          WFF.mono (Ctx.le_optIns Γ Lr) ψ = δ := by
      intro δ hδ
      obtain ⟨s, ⟨ψ, hψ, hs⟩, hle, rfl⟩ := hΔ' δ hδ
      refine ⟨_, (World.mem_lift (w := w₁)
        (show ((s.1, 0) : ℕ × ℕ) ≤ (m, 0) from ⟨hle, le_rfl⟩)).mp hψ, ?_⟩
      rw [hs]
      change _ = WFF.mono _ (WFF.mono _ ψ)
      rw [WFF.mono_mono, WFF.mono_mono]
    obtain ⟨Δ₀, h₀, h₁⟩ := exists_list_map _ Δ' key
    obtain ⟨q⟩ := Provable.mono h₁ ⟨p⟩
    have q' := Proof.unopens hO (Γ := Γ) (Δ := Δ₀) Lr (fun y hy => (mem_witList.mp hy).1) q
    refine w₁.mcs.bot_not_mem (i := (m, 0))
      (World.mem_of_provable (w := w₁) (fun ψ hψ => ?_) ⟨q'⟩)
    rcases List.mem_append.mp hψ with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      obtain ⟨⟨X, hX⟩, ⟨_, hp⟩⟩ := mem_witList.mp hy
      rw [Proof.presence_eq hO hX]
      exact (World.mem_lift (w := w₁) (hlift m)).mp hp
    · exact h₀ ψ h
  let w₀ : Canon.World σ (Ctx.Presented.bound Γ) :=
    Canon.World.ofHenkin 0 L₁ (fun _ => rfl) (fun _ d n _ => (hfresh d n).optIns Lr)
      (fun _ _ _ => hΓ.optIns' Lr) S₁ hS₁ none
  have hfirst : ∀ {m : ℕ} {ψ : WFF σ Γ 0}, (⟨(m, 0), ψ⟩ : w₁.L.sys.Sentence σ) ∈ w₁.T →
      (⟨(m, 0), WFF.mono (Ctx.le_optIns Γ Lr) ψ⟩ : w₀.L.sys.Sentence σ) ∈ w₀.T :=
    fun h => WorldLang.subset_finalT S₁ ⟨_, h, rfl⟩
  -- the root decides its witnesses
  have hdec : DecidesO hO w₀ := by
    intro m y X hX
    have hXΓ : Γ.wit y = some X := (Ctx.optIns_wit Γ Lr y).symm.trans hX
    by_cases hp : P y
    · exact Or.inl (Ctx.optIns_content (mem_witList.mpr ⟨⟨X, hXΓ⟩, hp⟩) hXΓ)
    · right
      have hn : (⟨(m, 0), WFF.optx hO .arrow y ⟨X, hXΓ⟩ .top⟩ : w₁.L.sys.Sentence σ) ∉ w₁.T :=
        fun h => hp ⟨⟨X, hXΓ⟩, (World.mem_lift (w := w₁) (hlift m)).mpr h⟩
      exact hfirst (w₁.mcs.neg_mem_iff.mpr hn)
  -- the root declares no identity reading
  have hna : StagesNoAt w₀ := fun k =>
    Ctx.NoTopAt.stage' (Ctx.NoTopAt.optIns' hΓ Lr) _ _ k.2
  -- the canonical environment read back over `Γ`
  have hle : Γ.Le (w₀.L.ctx (0, 0)) := Ctx.le_optIns Γ Lr
  have hag := Model.Env.agree_restrict hle (canonEnvO hO w₀ w₀ (0, 0))
  have hwag : ModalSys.Opt = true → Model.Env.WitAgree hle
      ((canonEnvO hO w₀ w₀ (0, 0)).restrict hle) (canonEnvO hO w₀ w₀ (0, 0)) :=
    fun _ _ _ _ => rfl
  exact ⟨modelT hO w₀, indInvariantT hO w₀, w₀, (canonEnvO hO w₀ w₀ (0, 0)).restrict hle,
    fun z _ _ hv => (hΓ z _ hv).elim,
    fun ψ hψ => (Model.sat_mono hag ψ hwag).mp ((truth hO w₀ hdec hna (0, 0) _).mpr
      (hfirst (WorldLang.subset_finalT S₀ ⟨ψ, hψ, rfl⟩)))⟩


end OCanon

/-- Completeness over the opened contexts of a presented context with no identity reading at its
    top, by the reduction, one opening at a time. -/
theorem complete_optInTs (hO : ModalSys.Opt = true) (e : CtxExpr) (hf : e.Fresh)
    (hna : e.denote.NoTopAt) : ∀ (L : List VarSymb), e.denote.OptTEff L →
      ∀ {Δ : List (WFF σ (e.denote.optInTs L) 0)} {φ : WFF σ (e.denote.optInTs L) 0},
        ValidO Δ φ → Provable Δ φ
  | [], _, Δ, φ, hval => by
      haveI : e.denote.Presented := ⟨e, hf, rfl⟩
      exact OCanon.completenessT hO hna fun M hM w env hnp hΔ =>
        hval M hM env hnp (fun _ _ _ hv => (hna _ _ hv).elim) hΔ
  | y :: L, ⟨heff, _, hX⟩, _, _, hval => by
      haveI : ((e.denote.optInTs L).optInT y).Presented :=
        Ctx.presentedOptInTs e hf (y :: L)
      exact complete_optInT hX (complete_optInTs hO e hf hna L heff) hval

/-- ⭐**Completeness with `Opt` on, T included, for every presented context**: a sequent that holds
    in every model, in every environment respecting its identity contents, is provable. -/
theorem completenessO (hO : ModalSys.Opt = true) {Γ : Ctx} [hp : Γ.Presented]
    {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} (hval : ValidO Δ φ) : Provable Δ φ := by
  obtain ⟨e', L, hf', hna, heff, heq⟩ := CtxExpr.normT hp.expr hp.fresh
  have hΓ : Γ = e'.denote.optInTs L := hp.denote_eq.symm.trans heq
  subst hΓ
  exact complete_optInTs hO e' hf' hna L heff hval

/-- ⭐**Soundness and completeness with `Opt` on, T and strong T included**, for every presented
    context over a countable signature. -/
theorem provable_iff_validO (hO : ModalSys.Opt = true) {Γ : Ctx} [Γ.Presented]
    {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} : Provable Δ φ ↔ ValidO Δ φ :=
  ⟨fun ⟨p⟩ M hM _ env hnp hop hΔ =>
    Model.soundness p M hM env (Ctx.Presented.tame Γ) hnp hop hΔ,
    completenessO hO⟩

/-- Model existence over the opened contexts of a presented context with no identity reading
    at its top, by route 2 for sets, one opening at a time. -/
theorem satisfiable_optInTs (hO : ModalSys.Opt = true) (e : CtxExpr) (hf : e.Fresh)
    (hna : e.denote.NoTopAt) : ∀ (L : List VarSymb), e.denote.OptTEff L →
      ∀ S : Set (WFF σ (e.denote.optInTs L) 0), WFF.SetConsistent S → WFF.SetSatisfiableO S
  | [], _, S, hS => by
      haveI : e.denote.Presented := ⟨e, hf, rfl⟩
      exact OCanon.model_existenceT hO hna hS
  | y :: L, ⟨heff, _, hX⟩, S, hS => by
      haveI : ((e.denote.optInTs L).optInT y).Presented :=
        Ctx.presentedOptInTs e hf (y :: L)
      exact satisfiable_optInT hX (satisfiable_optInTs hO e hf hna L heff) hS

/-- ⭐**Model existence with `Opt` on, T included, for every presented context**: a consistent
    set is satisfiable in an environment respecting its identity contents. -/
theorem model_existenceO (hO : ModalSys.Opt = true) {Γ : Ctx} [hp : Γ.Presented]
    {S : Set (WFF σ Γ 0)} (hS : WFF.SetConsistent S) : WFF.SetSatisfiableO S := by
  obtain ⟨e', L, hf', hna, heff, heq⟩ := CtxExpr.normT hp.expr hp.fresh
  have hΓ : Γ = e'.denote.optInTs L := hp.denote_eq.symm.trans heq
  subst hΓ
  exact satisfiable_optInTs hO e' hf' hna L heff S hS

end V12M
