import QML.QML_v14_CanonOnto
import QML.QML_v14_Soundness

/-!
# QML v14 — completeness, for closed models

As V13's `QML_v13_Completeness`, over **closed models** (`Model.Closed`: the carriers closed under
the typed combinators).  Closed models are full (`Model.Closed.full`), so the calculus is sound for
them; and a consistent set of hypotheses has a closed model (`exists_model`): the Henkin chain's
limit read by the canonical model (`Canon.model`, closed by `Canon.closed`), whose environment
satisfies just what holds (`Canon.truth`).  So the calculus is strongly complete
(`strong_completeness`), complete (`completeness`, `proves_iff`) and compact (`compactness`), for
every judgment context.  **Every weak system**: T, B, 4 and 5 close the tree's arrows (step 5a),
D's successors are `ν`-witnesses of `¬ν⊥` (`Henk.serial`, step 5b); the strong laws come with
step 5c.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- ⭐**Semantic consequence**, over closed models: every environment of every closed model that
    fits the judgment's tree and satisfies the hypotheses satisfies the formula. -/
def Entails {Γ : Ctx} (S : Set (HypAt σ Γ)) (φ : WFF σ Γ) : Prop :=
  ∀ (M : Model.{0} σ), M.Closed → M.Onto → ∀ η : Env M, η.Fits Γ.tree → (∀ x ∈ S, sat η x.fml) →
    sat η φ

/-- ⭐**Derivability from a set**: from finitely many of its members. -/
def Derives {Γ : Ctx} (S : Set (HypAt σ Γ)) (φ : WFF σ Γ) : Prop :=
  ∃ H : List (HypAt σ Γ), (∀ x ∈ H, x ∈ S) ∧ Nonempty (Proof σ Γ H φ)

/-- Soundness, for sets, over closed models. -/
theorem Derives.entails {Γ : Ctx} {S : Set (HypAt σ Γ)} {φ : WFF σ Γ} (h : Derives S φ) :
    Entails S φ := by
  obtain ⟨H, hH, ⟨p⟩⟩ := h
  exact fun M hM hO η hη hsat => p.sound (Model.Closed.full hM) hO η hη fun x hx => hsat x (hH x hx)

/-- A list of hypotheses at their own contexts, drawn from a set of hypotheses on `Γ`'s tree, is
    a list of the set's members read at their own contexts. -/
theorem HypAt.exists_list {Γ : Ctx} {S : Set (HypAt σ Γ)} :
    ∀ H : List (Hyp σ), (∀ x ∈ H, x ∈ HypAt.toHyp '' S) →
      ∃ H' : List (HypAt σ Γ), (∀ x ∈ H', x ∈ S) ∧ H'.map HypAt.toHyp = H
  | [], _ => ⟨[], fun _ h => (by cases h), rfl⟩
  | x :: H, h => by
      obtain ⟨y, hy, rfl⟩ := h x List.mem_cons_self
      obtain ⟨H', hH', e⟩ := exists_list H fun z hz => h z (List.mem_cons_of_mem _ hz)
      refine ⟨y :: H', fun z hz => ?_, by rw [List.map_cons, e]⟩
      rcases List.mem_cons.mp hz with rfl | hz
      exacts [hy, hH' z hz]

theorem HypAt.image_in {Γ : Ctx} (S : Set (HypAt σ Γ)) : ∀ x ∈ HypAt.toHyp '' S, x.1.In Γ := by
  rintro _ ⟨y, -, rfl⟩
  exact y.toHyp_in

/-- ⭐**Canonicity, for every flag combination**: the canonical model built from a Henkin chain is
    a model of the system — the frame laws of the weak axioms on (`Frame`'s fields: `Canon.Acc`'s
    `refl`, `trans`, `symm`, `eucl` and `serial`), the strong injective laws on (`Model`'s fields),
    the strong surjective laws on (`Model.Onto`, `Canon.onto`) — and closed (`Canon.closed`).  The
    sense of the metatheory list (`docs/v12-metatheory-todo.md` §9 item 4): the laws hold in the
    canonical model; not the frame-level sense (every interpretation over the canonical frame). -/
theorem Canon.canonical {g : Grow} {S : Set (Hyp σ)} (H : Henk g S) (hSer : Serial g) :
    (Canon.model g S H hSer).Closed ∧ (Canon.model g S H hSer).Onto :=
  ⟨Canon.closed H, Canon.onto H⟩

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐⭐**Model existence**: a consistent set of hypotheses at its own contexts within `Γ`'s tree
    has a closed model. -/
theorem exists_model {Γ : Ctx} {S₀ : Set (Hyp σ)} (hS : ∀ x ∈ S₀, x.1.In Γ)
    (hc : Cons Γ S₀) :
    ∃ M : Model.{0} σ, M.Closed ∧ M.Onto ∧ ∃ η : Env M, η.Fits Γ.tree ∧ ∀ x ∈ S₀, sat η x.2 := by
  let s₀ : Stage Γ σ := ⟨Γ, rfl, Tree.Le.refl _, S₀, hS, hc⟩
  haveI : Nonempty (Req σ) := ⟨⟨Γ, .top⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Req σ)
  have H := henk_grow s₀ he
  refine ⟨Canon.model _ _ H H.serial, Canon.closed H, Canon.onto H, Canon.env H H.serial,
    Canon.env_fits_lim H (lim_chain s₀ e 0), fun x hx => ?_⟩
  have hx' := holds_of_mem s₀ e (k := 0) hx
  exact (Canon.truth H hx'.lim x.2).mpr hx'

/-- ⭐⭐**Strong completeness**, for closed models. -/
theorem strong_completeness {Γ : Ctx} {S : Set (HypAt σ Γ)} {φ : WFF σ Γ} (h : Entails S φ) :
    Derives S φ := by
  by_contra hn
  have hc : Cons Γ (insert ⟨Γ, φ.neg⟩ (HypAt.toHyp '' S)) :=
    Cons.of_insert (Ctx.In.refl Γ) fun H hH _ p => by
      obtain ⟨H', hH', rfl⟩ := HypAt.exists_list H hH
      exact hn ⟨H', hH', ⟨Proof.Raw.raa p⟩⟩
  obtain ⟨M, hM, hO, η, hη, hsat⟩ := exists_model (fun x hx => (Set.mem_insert_iff.mp hx).elim
    (fun e => e ▸ Ctx.In.refl Γ) (HypAt.image_in S x)) hc
  exact hsat _ (Set.mem_insert _ _)
    (h M hM hO η hη fun x hx => hsat x.toHyp (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩))

theorem entails_iff {Γ : Ctx} {S : Set (HypAt σ Γ)} {φ : WFF σ Γ} : Entails S φ ↔ Derives S φ :=
  ⟨strong_completeness, Derives.entails⟩

/-- ⭐⭐**Completeness**, for closed models. -/
theorem completeness {Γ : Ctx} {φ : WFF σ Γ}
    (h : ∀ (M : Model.{0} σ), M.Closed → M.Onto → ∀ η : Env M, η.Fits Γ.tree → sat η φ) :
    Nonempty (Proof σ Γ [] φ) := by
  obtain ⟨H, hH, ⟨p⟩⟩ := strong_completeness (S := ∅) (fun M hM hO η hη _ => h M hM hO η hη)
  obtain rfl : H = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => hH x hx
  exact ⟨p⟩

/-- ⭐**Provable just when valid in every closed model**. -/
theorem proves_iff {Γ : Ctx} {φ : WFF σ Γ} :
    Nonempty (Proof σ Γ [] φ) ↔
      ∀ (M : Model.{0} σ), M.Closed → M.Onto → ∀ η : Env M, η.Fits Γ.tree → sat η φ :=
  ⟨fun ⟨p⟩ M hM hO η hη => p.sound (Model.Closed.full hM) hO η hη (fun _ h => by cases h),
    completeness⟩

/-- ⭐**Compactness**, for closed models. -/
theorem compactness {Γ : Ctx} {S : Set (HypAt σ Γ)} {φ : WFF σ Γ} (h : Entails S φ) :
    ∃ H : List (HypAt σ Γ), (∀ x ∈ H, x ∈ S) ∧ Entails {x | x ∈ H} φ := by
  obtain ⟨H, hH, hp⟩ := strong_completeness h
  exact ⟨H, hH, Derives.entails ⟨H, fun _ h => h, hp⟩⟩

end V14
