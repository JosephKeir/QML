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

variable [ModalSys] [ModalSys.NoFourO]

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
        heff.mono (Ctx.le_insert (hu' _ rfl) T), ?_⟩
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

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]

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
  ⟨fun ⟨p⟩ M hM _ env hnp hop => Model.soundness p M hM env (Ctx.Presented.tame Γ) hnp hop,
    completenessO hO⟩

end V12M
