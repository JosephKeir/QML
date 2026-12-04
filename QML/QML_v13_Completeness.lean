import QML.QML_v13_CanonTruth

/-!
# QML v13 — completeness

Spec §5.17.  ⭐For every choice of the axioms and their strong forms (T, D, B, 4, 5): a consistent
set of hypotheses has a model (`exists_model`), so the calculus is strongly complete
(`strong_completeness`), complete (`completeness`, `proves_iff`) and compact (`compactness`), for
every judgment context.  One Henkin chain grows one tree, completed all at once; the canonical model
reads it (`Canon.cmodel`), and the canonical environment satisfies just what holds (`Canon.truth`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- ⭐**Semantic consequence**: every environment of every model that fits the judgment's tree and
    satisfies the hypotheses satisfies the formula. -/
def Entails (S₀ : Set (Hyp σ)) (Γ : Ctx) (φ : WFF σ Γ) : Prop :=
  ∀ (M : Model.{0} σ) (η : Env M), η.Fits Γ.tree → (∀ x ∈ S₀, sat η x.2) → sat η φ

/-- ⭐**Derivability from a set**: from finitely many of its members. -/
def Derives (S₀ : Set (Hyp σ)) (Γ : Ctx) (φ : WFF σ Γ) : Prop :=
  ∃ H : List (Hyp σ), (∀ x ∈ H, x ∈ S₀) ∧ Nonempty (Proof σ Γ H φ)

/-- Soundness, for sets. -/
theorem Derives.entails {Γ : Ctx} {S₀ : Set (Hyp σ)} (hS : ∀ x ∈ S₀, x.1.In Γ) {φ : WFF σ Γ}
    (h : Derives S₀ Γ φ) : Entails S₀ Γ φ := by
  obtain ⟨H, hH, ⟨p⟩⟩ := h
  exact fun M η hη hsat =>
    p.sound_model M η hη (fun x hx => (hS x (hH x hx)).tree) fun x hx => hsat x (hH x hx)

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐⭐**Model existence**: a consistent set of hypotheses has a model. -/
theorem exists_model {Γ : Ctx} {S₀ : Set (Hyp σ)} (hS : ∀ x ∈ S₀, x.1.In Γ) (hc : Cons Γ S₀) :
    ∃ (M : Model.{0} σ) (η : Env M), η.Fits Γ.tree ∧ ∀ x ∈ S₀, sat η x.2 := by
  let s₀ : Stage Γ σ := ⟨Γ, rfl, Tree.Le.refl _, S₀, hS, hc⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Req σ)
  have H := henk_grow s₀ he
  refine ⟨Canon.cmodel H, Canon.env H, Canon.env_fits_lim (lim_chain s₀ e 0), fun x hx => ?_⟩
  have hx' := holds_of_mem s₀ e (k := 0) hx
  exact (Canon.truth hx'.lim x.2).mpr hx'

/-- ⭐⭐**Strong completeness.** -/
theorem strong_completeness {Γ : Ctx} {S₀ : Set (Hyp σ)} (hS : ∀ x ∈ S₀, x.1.In Γ)
    {φ : WFF σ Γ} (h : Entails S₀ Γ φ) : Derives S₀ Γ φ := by
  by_contra hn
  have hc : Cons Γ (insert ⟨Γ, φ.neg⟩ S₀) :=
    Cons.of_insert (Ctx.In.refl Γ) fun H hH _ p => hn ⟨H, hH, ⟨Proof.raa p⟩⟩
  obtain ⟨M, η, hη, hsat⟩ := exists_model (fun x hx => (Set.mem_insert_iff.mp hx).elim
    (fun e => e ▸ Ctx.In.refl Γ) (hS x)) hc
  exact hsat _ (Set.mem_insert _ _) (h M η hη fun x hx => hsat x (Set.mem_insert_of_mem _ hx))

theorem entails_iff {Γ : Ctx} {S₀ : Set (Hyp σ)} (hS : ∀ x ∈ S₀, x.1.In Γ) {φ : WFF σ Γ} :
    Entails S₀ Γ φ ↔ Derives S₀ Γ φ :=
  ⟨strong_completeness hS, Derives.entails hS⟩

/-- ⭐⭐**Completeness.** -/
theorem completeness {Γ : Ctx} {φ : WFF σ Γ}
    (h : ∀ (M : Model.{0} σ) (η : Env M), η.Fits Γ.tree → sat η φ) :
    Nonempty (Proof σ Γ [] φ) := by
  obtain ⟨H, hH, ⟨p⟩⟩ := strong_completeness (S₀ := ∅) (fun _ h => h.elim)
    (fun M η hη _ => h M η hη)
  obtain rfl : H = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => hH x hx
  exact ⟨p⟩

/-- ⭐**Provable just when valid.** -/
theorem proves_iff {Γ : Ctx} {φ : WFF σ Γ} :
    Nonempty (Proof σ Γ [] φ) ↔ ∀ (M : Model.{0} σ) (η : Env M), η.Fits Γ.tree → sat η φ :=
  ⟨fun ⟨p⟩ M η hη => p.sound_model M η hη (fun _ h => by cases h) (fun _ h => by cases h),
    completeness⟩

/-- ⭐**Compactness.** -/
theorem compactness {Γ : Ctx} {S₀ : Set (Hyp σ)} (hS : ∀ x ∈ S₀, x.1.In Γ) {φ : WFF σ Γ}
    (h : Entails S₀ Γ φ) :
    ∃ H : List (Hyp σ), (∀ x ∈ H, x ∈ S₀) ∧ Entails {x | x ∈ H} Γ φ := by
  obtain ⟨H, hH, hp⟩ := strong_completeness hS h
  exact ⟨H, hH, Derives.entails (fun x hx => hS x (hH x hx)) ⟨H, fun _ h => h, hp⟩⟩

end V13
