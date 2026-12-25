import QML.QML_v14_NormalSeq
import QML.QML_v14_Subformula

/-!
# QML v14 — the subformula property for normal proofs

Plan §7.2q 4.  `Neutral.Raw.AllP P p` and `Normal.Raw.AllP P p`: every formula of the proof `p`,
the conclusion of each of its subproofs (supplies included), satisfies `P`.  The structural tools
keep it: more hypotheses, casts, and substitution, whose supplies need `P` only where their
hypothesis occurs (`Normal.Raw.allP_subst`).

⭐⭐The translation of a cut-free derivation of `Δ ⇒ Θ` (`Der.Raw.toNormal`) has every formula
**a subformula up to instances of the end sequent or of a seed** (`SubOf`, `QML_v14_Subformula`),
**`⊥`, or the negation of one** (`NGood`): the subformula property in the classical form of
Stålmarck and of von Plato and Siders.  So every proof has a normal proof with it
(`Proof.normal_subformula`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The formulas of a proof -/

/-- The conclusion, as a hypothesis. -/
abbrev Neutral.Raw.concl {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} (_ : Neutral.Raw σ Γ H φ) :
    Hyp σ := ⟨Γ, φ⟩

/-- The conclusion, as a hypothesis. -/
abbrev Normal.Raw.concl {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} (_ : Normal.Raw σ Γ H φ) :
    Hyp σ := ⟨Γ, φ⟩

mutual

/-- Every formula below the conclusion satisfies `P`. -/
def Neutral.Raw.BelowP (P : Hyp σ → Prop) : {Γ : Ctx} → {H : List (Hyp σ)} → {φ : WFF σ Γ} →
    Neutral.Raw σ Γ H φ → Prop
  | _, _, _, .ax _ _ => True
  | _, _, _, .refl _ => True
  | _, _, _, .use _ _ S p =>
      (P p.concl ∧ p.BelowP P) ∧ ∀ i x hi hx, P (S i x hi hx).concl ∧ (S i x hi hx).BelowP P
  | _, _, _, .and_elim1 p => P p.concl ∧ p.BelowP P
  | _, _, _, .and_elim2 p => P p.concl ∧ p.BelowP P
  | _, _, _, .imp_elim p q => (P p.concl ∧ p.BelowP P) ∧ (P q.concl ∧ q.BelowP P)
  | _, _, _, .all_elim _ p => P p.concl ∧ p.BelowP P
  | _, _, _, .eq_elim _ _ _ p q => (P p.concl ∧ p.BelowP P) ∧ (P q.concl ∧ q.BelowP P)
  | _, _, _, .nu_elim _ p => P p.concl ∧ p.BelowP P
  | _, _, _, .goto_elim p => P p.concl ∧ p.BelowP P
  | _, _, _, .law _ p => P p.concl ∧ p.BelowP P

/-- Every formula below the conclusion satisfies `P`. -/
def Normal.Raw.BelowP (P : Hyp σ → Prop) : {Γ : Ctx} → {H : List (Hyp σ)} → {φ : WFF σ Γ} →
    Normal.Raw σ Γ H φ → Prop
  | _, _, _, .ne p => p.BelowP P
  | _, _, _, .top_intro => True
  | _, _, _, .bot_elim _ _ p => P p.concl ∧ p.BelowP P
  | _, _, _, .raa _ p => P p.concl ∧ p.BelowP P
  | _, _, _, .and_intro p q => (P p.concl ∧ p.BelowP P) ∧ (P q.concl ∧ q.BelowP P)
  | _, _, _, .or_intro1 _ p => P p.concl ∧ p.BelowP P
  | _, _, _, .or_intro2 _ p => P p.concl ∧ p.BelowP P
  | _, _, _, .or_elim p q r =>
      (P p.concl ∧ p.BelowP P) ∧ (P q.concl ∧ q.BelowP P) ∧ (P r.concl ∧ r.BelowP P)
  | _, _, _, .imp_intro p => P p.concl ∧ p.BelowP P
  | _, _, _, .all_intro p => P p.concl ∧ p.BelowP P
  | _, _, _, .ex_intro _ p => P p.concl ∧ p.BelowP P
  | _, _, _, .ex_elim p q => (P p.concl ∧ p.BelowP P) ∧ (P q.concl ∧ q.BelowP P)
  | _, _, _, .nu_intro p => P p.concl ∧ p.BelowP P
  | _, _, _, .goto_intro p => P p.concl ∧ p.BelowP P
  | _, _, _, .opn_intro _ p => P p.concl ∧ p.BelowP P
  | _, _, _, .opn_elim p q => (P p.concl ∧ p.BelowP P) ∧ (P q.concl ∧ q.BelowP P)
  | _, _, _, .D_open _ _ p => P p.concl ∧ p.BelowP P

end

/-- ⭐**Every formula of a neutral proof satisfies `P`.** -/
def Neutral.Raw.AllP (P : Hyp σ → Prop) {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ}
    (p : Neutral.Raw σ Γ H φ) : Prop := P p.concl ∧ p.BelowP P

/-- ⭐**Every formula of a normal proof satisfies `P`.** -/
def Normal.Raw.AllP (P : Hyp σ → Prop) {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ}
    (p : Normal.Raw σ Γ H φ) : Prop := P p.concl ∧ p.BelowP P

variable {P Q : Hyp σ → Prop}

/-! ## Weaker predicates, more hypotheses, casts -/

mutual

theorem Neutral.Raw.belowP_mono (hPQ : ∀ z, P z → Q z) : ∀ {Γ : Ctx} {H : List (Hyp σ)}
    {φ : WFF σ Γ} (p : Neutral.Raw σ Γ H φ), p.BelowP P → p.BelowP Q
  | _, _, _, .ax _ _, _ => trivial
  | _, _, _, .refl _, _ => trivial
  | _, _, _, .use _ _ S p, h =>
      ⟨⟨hPQ _ h.1.1, p.belowP_mono hPQ h.1.2⟩,
        fun i x hi hx => ⟨hPQ _ (h.2 i x hi hx).1, (S i x hi hx).belowP_mono hPQ (h.2 i x hi hx).2⟩⟩
  | _, _, _, .and_elim1 p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .and_elim2 p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .imp_elim p q, h =>
      ⟨⟨hPQ _ h.1.1, p.belowP_mono hPQ h.1.2⟩, ⟨hPQ _ h.2.1, q.belowP_mono hPQ h.2.2⟩⟩
  | _, _, _, .all_elim _ p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .eq_elim _ _ _ p q, h =>
      ⟨⟨hPQ _ h.1.1, p.belowP_mono hPQ h.1.2⟩, ⟨hPQ _ h.2.1, q.belowP_mono hPQ h.2.2⟩⟩
  | _, _, _, .nu_elim _ p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .goto_elim p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .law _ p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩

theorem Normal.Raw.belowP_mono (hPQ : ∀ z, P z → Q z) : ∀ {Γ : Ctx} {H : List (Hyp σ)}
    {φ : WFF σ Γ} (p : Normal.Raw σ Γ H φ), p.BelowP P → p.BelowP Q
  | _, _, _, .ne p, h => p.belowP_mono hPQ h
  | _, _, _, .top_intro, _ => trivial
  | _, _, _, .bot_elim _ _ p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .raa _ p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .and_intro p q, h =>
      ⟨⟨hPQ _ h.1.1, p.belowP_mono hPQ h.1.2⟩, ⟨hPQ _ h.2.1, q.belowP_mono hPQ h.2.2⟩⟩
  | _, _, _, .or_intro1 _ p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .or_intro2 _ p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .or_elim p q r, h =>
      ⟨⟨hPQ _ h.1.1, p.belowP_mono hPQ h.1.2⟩, ⟨hPQ _ h.2.1.1, q.belowP_mono hPQ h.2.1.2⟩,
        ⟨hPQ _ h.2.2.1, r.belowP_mono hPQ h.2.2.2⟩⟩
  | _, _, _, .imp_intro p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .all_intro p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .ex_intro _ p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .ex_elim p q, h =>
      ⟨⟨hPQ _ h.1.1, p.belowP_mono hPQ h.1.2⟩, ⟨hPQ _ h.2.1, q.belowP_mono hPQ h.2.2⟩⟩
  | _, _, _, .nu_intro p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .goto_intro p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .opn_intro _ p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩
  | _, _, _, .opn_elim p q, h =>
      ⟨⟨hPQ _ h.1.1, p.belowP_mono hPQ h.1.2⟩, ⟨hPQ _ h.2.1, q.belowP_mono hPQ h.2.2⟩⟩
  | _, _, _, .D_open _ _ p, h => ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩

end

theorem Normal.Raw.allP_mono (hPQ : ∀ z, P z → Q z) {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ}
    {p : Normal.Raw σ Γ H φ} (h : p.AllP P) : p.AllP Q :=
  ⟨hPQ _ h.1, p.belowP_mono hPQ h.2⟩

mutual

theorem Neutral.Raw.belowP_addHyps : ∀ {Γ : Ctx} {H H' : List (Hyp σ)} {φ : WFF σ Γ}
    (p : Neutral.Raw σ Γ H φ) (hs : ∀ x ∈ H, x ∈ H'), p.BelowP P → (p.addHyps hs).BelowP P
  | _, _, _, _, .ax _ _, _, _ => trivial
  | _, _, _, _, .refl _, _, _ => trivial
  | _, _, _, _, .use _ _ S _, hs, h =>
      ⟨h.1, fun i x hi hx => ⟨(h.2 i x hi hx).1, (S i x hi hx).belowP_addHyps hs (h.2 i x hi hx).2⟩⟩
  | _, _, _, _, .and_elim1 p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩
  | _, _, _, _, .and_elim2 p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩
  | _, _, _, _, .imp_elim p q, hs, h =>
      ⟨⟨h.1.1, p.belowP_addHyps hs h.1.2⟩, ⟨h.2.1, q.belowP_addHyps hs h.2.2⟩⟩
  | _, _, _, _, .all_elim _ p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩
  | _, _, _, _, .eq_elim _ _ _ p q, hs, h =>
      ⟨⟨h.1.1, p.belowP_addHyps hs h.1.2⟩, ⟨h.2.1, q.belowP_addHyps hs h.2.2⟩⟩
  | _, _, _, _, .nu_elim _ p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩
  | _, _, _, _, .goto_elim p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩
  | _, _, _, _, .law _ p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩

theorem Normal.Raw.belowP_addHyps : ∀ {Γ : Ctx} {H H' : List (Hyp σ)} {φ : WFF σ Γ}
    (p : Normal.Raw σ Γ H φ) (hs : ∀ x ∈ H, x ∈ H'), p.BelowP P → (p.addHyps hs).BelowP P
  | _, _, _, _, .ne p, hs, h => p.belowP_addHyps hs h
  | _, _, _, _, .top_intro, _, _ => trivial
  | _, _, _, _, .bot_elim _ _ p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩
  | _, _, _, _, .raa _ p, _, h => ⟨h.1, p.belowP_addHyps _ h.2⟩
  | _, _, _, _, .and_intro p q, hs, h =>
      ⟨⟨h.1.1, p.belowP_addHyps hs h.1.2⟩, ⟨h.2.1, q.belowP_addHyps hs h.2.2⟩⟩
  | _, _, _, _, .or_intro1 _ p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩
  | _, _, _, _, .or_intro2 _ p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩
  | _, _, _, _, .or_elim p q r, hs, h =>
      ⟨⟨h.1.1, p.belowP_addHyps hs h.1.2⟩, ⟨h.2.1.1, q.belowP_addHyps _ h.2.1.2⟩,
        ⟨h.2.2.1, r.belowP_addHyps _ h.2.2.2⟩⟩
  | _, _, _, _, .imp_intro p, _, h => ⟨h.1, p.belowP_addHyps _ h.2⟩
  | _, _, _, _, .all_intro p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩
  | _, _, _, _, .ex_intro _ p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩
  | _, _, _, _, .ex_elim p q, hs, h =>
      ⟨⟨h.1.1, p.belowP_addHyps hs h.1.2⟩, ⟨h.2.1, q.belowP_addHyps _ h.2.2⟩⟩
  | _, _, _, _, .nu_intro p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩
  | _, _, _, _, .goto_intro p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩
  | _, _, _, _, .opn_intro _ p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩
  | _, _, _, _, .opn_elim p q, hs, h =>
      ⟨⟨h.1.1, p.belowP_addHyps hs h.1.2⟩, ⟨h.2.1, q.belowP_addHyps _ h.2.2⟩⟩
  | _, _, _, _, .D_open _ _ p, hs, h => ⟨h.1, p.belowP_addHyps hs h.2⟩

end

theorem Neutral.Raw.allP_addHyps {Γ : Ctx} {H H' : List (Hyp σ)} {φ : WFF σ Γ}
    {p : Neutral.Raw σ Γ H φ} (hs : ∀ x ∈ H, x ∈ H') (h : p.AllP P) : (p.addHyps hs).AllP P :=
  ⟨h.1, p.belowP_addHyps hs h.2⟩

theorem Normal.Raw.allP_addHyps {Γ : Ctx} {H H' : List (Hyp σ)} {φ : WFF σ Γ}
    {p : Normal.Raw σ Γ H φ} (hs : ∀ x ∈ H, x ∈ H') (h : p.AllP P) : (p.addHyps hs).AllP P :=
  ⟨h.1, p.belowP_addHyps hs h.2⟩

theorem Neutral.Raw.allP_cast {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} (e : φ = ψ)
    {p : Neutral.Raw σ Γ H φ} (h : p.AllP P) : (Neutral.Raw.cast e p).AllP P := by
  subst e; exact h

theorem Normal.Raw.allP_ne {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} {p : Neutral.Raw σ Γ H φ}
    (h : p.AllP P) : (Normal.Raw.ne p).AllP P := h

theorem Normal.Raw.allP_cast {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} (e : φ = ψ)
    {p : Normal.Raw σ Γ H φ} (h : p.AllP P) : (Normal.Raw.cast e p).AllP P := by
  subst e; exact h

theorem Neutral.Raw.allP_reread {H : List (Hyp σ)} {a b : Hyp σ} (e : a = b)
    {p : Neutral.Raw σ a.1 H a.2} (h : p.AllP P) : (Neutral.Raw.reread e p).AllP P := by
  subst e; exact h

/-! ## Substitution -/

/-- A supply whose proofs satisfy `P` wherever its hypothesis is used as `P` allows. -/
def NSupply.AllP (P : Hyp σ → Prop) {C : Ctx} {H : List (Hyp σ)} {x : Hyp σ}
    (s : NSupply C H x) : Prop :=
  ∀ Δ h hC, P ⟨Δ, x.2.wk h⟩ → (s Δ h hC).AllP P

/-- A substitution whose supplies satisfy `P`. -/
def NSubst.AllP (P : Hyp σ → Prop) {C : Ctx} {E H : List (Hyp σ)} (S : NSubst C E H) : Prop :=
  ∀ x hx, (S x hx).AllP P

theorem NSupply.allP_self {C : Ctx} {H : List (Hyp σ)} {x : Hyp σ} (hx : x ∈ H) :
    (NSupply.self (C := C) hx).AllP P := fun _ _ _ h => ⟨h, trivial⟩

theorem NSupply.allP_lift {C : Ctx} {H H' : List (Hyp σ)} {x : Hyp σ} {s : NSupply C H x}
    (hs : ∀ y ∈ H, y ∈ H') (h : s.AllP P) : (s.lift hs).AllP P := fun Δ h' hC hP =>
  Neutral.Raw.allP_addHyps hs (h Δ h' hC hP)

theorem NSubst.allP_id (C : Ctx) (E : List (Hyp σ)) : (NSubst.id C E).AllP P := fun _ hx =>
  NSupply.allP_self hx

theorem NSubst.allP_lift {C : Ctx} {E H H' : List (Hyp σ)} {S : NSubst C E H}
    (hs : ∀ y ∈ H, y ∈ H') (h : S.AllP P) : (S.lift hs).AllP P := fun x hx =>
  NSupply.allP_lift hs (h x hx)

theorem NSubst.allP_cons {C : Ctx} {E H : List (Hyp σ)} {S : NSubst C E H} (h : S.AllP P)
    (x : Hyp σ) : (S.cons x).AllP P := by
  intro y hy
  unfold NSubst.cons
  split
  · next e => subst e; exact NSupply.allP_self _
  · exact NSupply.allP_lift _ (h _ _)

theorem NSubst.allP_head {C : Ctx} {E H : List (Hyp σ)} {x : Hyp σ} {s : NSupply C H x}
    {S : NSubst C E H} (hs : s.AllP P) (h : S.AllP P) : (S.head s).AllP P := by
  intro y hy
  unfold NSubst.head
  split
  · next e => subst e; exact hs
  · exact h _ _

mutual

/-- ⭐**Substitution keeps `P`**, its supplies satisfying `P` where their hypotheses occur. -/
theorem Neutral.Raw.allP_subst {C : Ctx} {H : List (Hyp σ)} : ∀ {Γ : Ctx} {E : List (Hyp σ)}
    {φ : WFF σ Γ} (p : Neutral.Raw σ Γ E φ) (hC : C.In Γ) {S : NSubst C E H}, S.AllP P →
    p.AllP P → (p.subst hC S).AllP P
  | _, _, _, .ax hm h, hC, _, hS, hp => hS _ hm _ h hC hp.1
  | _, _, _, .refl _, _, _, _, hp => hp
  | _, _, _, .use _ _ S' _, hC, _, hS, hp =>
      ⟨hp.1, hp.2.1, fun i x hi hx =>
        (S' i x hi hx).allP_subst ⟨hC.tree, hC.sd⟩ hS (hp.2.2 i x hi hx)⟩
  | _, _, _, .and_elim1 p, hC, _, hS, hp => ⟨hp.1, p.allP_subst hC hS hp.2⟩
  | _, _, _, .and_elim2 p, hC, _, hS, hp => ⟨hp.1, p.allP_subst hC hS hp.2⟩
  | _, _, _, .imp_elim p q, hC, _, hS, hp =>
      ⟨hp.1, p.allP_subst hC hS hp.2.1, q.allP_subst hC hS hp.2.2⟩
  | _, _, _, .all_elim _ p, hC, _, hS, hp => ⟨hp.1, p.allP_subst hC hS hp.2⟩
  | _, _, _, .eq_elim _ _ _ p q, hC, _, hS, hp =>
      ⟨hp.1, p.allP_subst hC hS hp.2.1, q.allP_subst hC hS hp.2.2⟩
  | _, _, _, .nu_elim _ p, hC, _, hS, hp => ⟨hp.1, p.allP_subst hC hS hp.2⟩
  | _, _, _, .goto_elim p, hC, _, hS, hp => ⟨hp.1, p.allP_subst hC.goto_back hS hp.2⟩
  | _, _, _, .law _ p, hC, _, hS, hp => ⟨hp.1, p.allP_subst hC hS hp.2⟩

/-- ⭐**Substitution keeps `P`**, in normal proofs. -/
theorem Normal.Raw.allP_subst {C : Ctx} {H : List (Hyp σ)} : ∀ {Γ : Ctx} {E : List (Hyp σ)}
    {φ : WFF σ Γ} (p : Normal.Raw σ Γ E φ) (hC : C.In Γ) {S : NSubst C E H}, S.AllP P →
    p.AllP P → (p.subst hC S).AllP P
  | _, _, _, .ne p, hC, _, hS, hp => p.allP_subst hC hS hp
  | _, _, _, .top_intro, _, _, _, hp => hp
  | _, _, _, .bot_elim hL _ p, hC, _, hS, hp => ⟨hp.1, p.allP_subst (hC.same_tree hL) hS hp.2⟩
  | _, _, _, .raa hL p, hC, _, hS, hp =>
      ⟨hp.1, p.allP_subst (hC.same_tree hL) (NSubst.allP_cons hS _) hp.2⟩
  | _, _, _, .and_intro p q, hC, _, hS, hp =>
      ⟨hp.1, p.allP_subst hC hS hp.2.1, q.allP_subst hC hS hp.2.2⟩
  | _, _, _, .or_intro1 _ p, hC, _, hS, hp => ⟨hp.1, p.allP_subst hC hS hp.2⟩
  | _, _, _, .or_intro2 _ p, hC, _, hS, hp => ⟨hp.1, p.allP_subst hC hS hp.2⟩
  | _, _, _, .or_elim p q r, hC, _, hS, hp =>
      ⟨hp.1, p.allP_subst hC hS hp.2.1, q.allP_subst hC (NSubst.allP_cons hS _) hp.2.2.1,
        r.allP_subst hC (NSubst.allP_cons hS _) hp.2.2.2⟩
  | _, _, _, .imp_intro p, hC, _, hS, hp => ⟨hp.1, p.allP_subst hC (NSubst.allP_cons hS _) hp.2⟩
  | _, _, _, .all_intro (T := T) (hT := hT) p, hC, _, hS, hp =>
      ⟨hp.1, p.allP_subst (hC.trans (Ctx.inc_addEntry _ T hT).in) hS hp.2⟩
  | _, _, _, .ex_intro _ p, hC, _, hS, hp => ⟨hp.1, p.allP_subst hC hS hp.2⟩
  | _, _, _, .ex_elim (T := T) (hT := hT) p q, hC, _, hS, hp =>
      ⟨hp.1, p.allP_subst hC hS hp.2.1,
        q.allP_subst (hC.trans (Ctx.inc_addEntry _ T hT).in) (NSubst.allP_cons hS _) hp.2.2⟩
  | _, _, _, .nu_intro (m := m) (hm := hm) p, hC, _, hS, hp =>
      ⟨hp.1, p.allP_subst (hC.trans (Ctx.inc_nu _ m hm).in) hS hp.2⟩
  | _, _, _, .goto_intro (t := t) (ha := ha) p, hC, _, hS, hp =>
      ⟨hp.1, p.allP_subst (hC.goto' t ha) hS hp.2⟩
  | _, _, _, .opn_intro (y := y) (hy := hy) _ p, hC, _, hS, hp =>
      ⟨hp.1, p.allP_subst (hC.trans (Ctx.inc_openW _ y hy).in) hS hp.2⟩
  | _, _, _, .opn_elim (y := y) (hy := hy) p q, hC, _, hS, hp =>
      ⟨hp.1, p.allP_subst hC hS hp.2.1,
        q.allP_subst (hC.trans (Ctx.inc_openW _ y hy).in) (NSubst.allP_cons hS _) hp.2.2⟩
  | _, _, _, .D_open _ hm p, hC, _, hS, hp =>
      ⟨hp.1, p.allP_subst (hC.trans (Ctx.inc_nu _ _ hm).in) hS hp.2⟩

end

theorem Normal.Raw.allP_discharge {C Γ : Ctx} {E : List (Hyp σ)} {x : Hyp σ} {φ : WFF σ Γ}
    {hC : C.In Γ} {s : NSupply C E x} {p : Normal.Raw σ Γ (x :: E) φ} (hs : s.AllP P)
    (hp : p.AllP P) : (p.discharge hC s).AllP P :=
  p.allP_subst hC (NSubst.allP_head hs (NSubst.allP_id C E)) hp

/-! ## The supplies of the translation -/

theorem NSupply.allP_relocate {C Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} (hx : Γ.In C)
    (hm : ⟨Γ.on C hx, φ.wk (Ctx.inc_on hx)⟩ ∈ H) : (NSupply.relocate hx hm).AllP P := by
  intro Δ h hC hP
  exact Neutral.Raw.allP_cast _ ⟨(congrArg (fun ψ => P ⟨Δ, ψ⟩) (WFF.wk_wk _ _ φ)).mpr hP, trivial⟩

/-- Hypotheses whose readings satisfy `P`. -/
def HypsP (P : Hyp σ → Prop) (H : List (Hyp σ)) : Prop :=
  ∀ y ∈ H, ∀ (D : Ctx) (hy : y.1.In D), P ⟨y.1.on D hy, y.2.wk (Ctx.inc_on hy)⟩

theorem NSupply.allP_ofOn {C Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} (hx : Γ.In C)
    (hin : HypsIn H C) {q : Neutral.Raw σ (Γ.on C hx) H (φ.wk (Ctx.inc_on hx))}
    (hq : q.AllP P) (hH : HypsP P H) : (NSupply.ofOn hx hin q).AllP P := by
  intro Δ h hC hP
  exact Neutral.Raw.allP_cast _ ⟨(congrArg (fun ψ => P ⟨Δ, ψ⟩) (WFF.wk_wk _ _ φ)).mpr hP, hq,
    fun i y hi hy => ⟨hH y (List.mem_of_getElem? hi) _ hy, trivial⟩⟩

theorem NSupply.allP_ofBase {C Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} (hL : Γ.tree = C.tree)
    (hin : HypsIn H C) {q : Neutral.Raw σ Γ H φ} (hq : q.AllP P) (hH : HypsP P H) :
    (NSupply.ofBase hL hin q).AllP P := fun _ _ _ hP =>
  ⟨hP, hq, fun _ y hi hy => ⟨hH y (List.mem_of_getElem? hi) _ hy, trivial⟩⟩

theorem NSupply.allP_ofLocal {C : Ctx} {H E : List (Hyp σ)} {x : Hyp σ} (hin : HypsIn E x.1)
    (hs : ∀ y ∈ E, y ∈ H) {p : Neutral.Raw σ x.1 E x.2} (hp : p.AllP P) (hH : HypsP P H) :
    (NSupply.ofLocal (C := C) E hin hs p).AllP P := fun _ _ _ hP =>
  ⟨hP, hp, fun _ y hi hy => ⟨hH y (hs y (List.mem_of_getElem? hi)) _ hy, trivial⟩⟩

theorem HypsP.cons {H : List (Hyp σ)} (hH : HypsP P H) {x : Hyp σ}
    (hx : ∀ (D : Ctx) (hy : x.1.In D), P ⟨x.1.on D hy, x.2.wk (Ctx.inc_on hy)⟩) :
    HypsP P (x :: H) := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact hH y hy

theorem HypsP.sub {H H' : List (Hyp σ)} (hH : HypsP P H') (hs : ∀ y ∈ H, y ∈ H') : HypsP P H :=
  fun y hy => hH y (hs y hy)

namespace Normal.Raw

variable {C : Ctx} {H : List (Hyp σ)}

theorem allP_exfalsoAt {Γ Γ' : Ctx} {hL : Γ'.tree = Γ.tree} {φ : WFF σ Γ}
    {p : Normal.Raw σ Γ' H .bot} (h : P ⟨Γ, φ⟩) (hp : p.AllP P) : (exfalsoAt hL φ p).AllP P :=
  ⟨h, Normal.Raw.allP_addHyps _ hp⟩

theorem allP_relocate {Γ : Ctx} {φ : WFF σ Γ} {hx : Γ.In C} {p : Normal.Raw σ C (⟨Γ, φ⟩ :: H) .bot}
    (hp : p.AllP P) : (relocate hx p).AllP P :=
  p.allP_subst _ (NSubst.allP_head (NSupply.allP_relocate hx _)
    (NSubst.allP_lift _ (NSubst.allP_id C H))) hp

theorem allP_posOn {Γ : Ctx} {φ : WFF σ Γ} {hx : Γ.In C}
    {p : Normal.Raw σ C (⟨Γ, φ.neg⟩ :: H) .bot} (h : P ⟨Γ.on C hx, φ.wk (Ctx.inc_on hx)⟩)
    (hp : p.AllP P) : (posOn hx p).AllP P :=
  ⟨h, allP_relocate hp⟩

theorem allP_close {Γ : Ctx} {φ : WFF σ Γ} {hm : ⟨Γ, φ.neg⟩ ∈ H} {hx : Γ.In C}
    {p : Normal.Raw σ (Γ.on C hx) H (φ.wk (Ctx.inc_on hx))} (hb : ∀ D, P ⟨D, .bot⟩)
    (hn : P ⟨Γ.on C hx, φ.neg.wk (Ctx.inc_on hx)⟩) (hp : p.AllP P) : (close hm hx p).AllP P :=
  ⟨hb _, hb _, ⟨hn, trivial⟩, hp⟩

theorem allP_closeRead {x : Hyp σ} {Γ : Ctx} {φ : WFF σ Γ} {hm : x.neg ∈ H}
    {r : Hyp.Reads C x ⟨Γ, φ⟩} {p : Normal.Raw σ Γ H φ} (hb : ∀ D, P ⟨D, .bot⟩)
    (hn : P (Hyp.neg ⟨Γ, φ⟩)) (hp : p.AllP P) : (closeRead hm r p).AllP P :=
  ⟨hb _, hb _, Neutral.Raw.allP_reread _
    ⟨(congrArg (fun z => P (Hyp.neg z)) r.eq).mpr hn, trivial⟩, hp⟩

end Normal.Raw

/-! ## The property -/

/-- A subformula up to instances of the sequent or of a seed, or `⊥`. -/
def NBase (Δ Θ : List (Hyp σ)) (z : Hyp σ) : Prop := SubOf Δ Θ z ∨ z.2 = .bot

/-- ⭐**The formulas of a normal proof of the sequent**: a subformula up to instances of the
    sequent or of a seed, `⊥`, or the negation of one. -/
def NGood (Δ Θ : List (Hyp σ)) (z : Hyp σ) : Prop :=
  NBase Δ Θ z ∨ ∃ y, NBase Δ Θ y ∧ z = y.neg

namespace NGood

variable {Δ Θ : List (Hyp σ)}

theorem bot (D : Ctx) : NGood (σ := σ) Δ Θ ⟨D, .bot⟩ := .inl (.inr rfl)

theorem ofSub {z : Hyp σ} (h : SubOf Δ Θ z) : NGood Δ Θ z := .inl (.inl h)

theorem neg {z : Hyp σ} (h : SubOf Δ Θ z) : NGood Δ Θ z.neg := .inr ⟨z, .inl h, rfl⟩

theorem NBase.move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {φ : WFF σ Γ} (h : NBase Δ Θ ⟨Γ, φ⟩) : NBase Δ Θ ⟨Γ', φ.move N⟩ := by
  rcases h with h | h
  · exact .inl (SubOf.sub (Hyp.Step.move N φ).sub h)
  · change φ = .bot at h
    subst h
    exact .inr rfl

/-- ⭐**Moves keep the property**: readings and weakenings. -/
theorem move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν) {φ : WFF σ Γ}
    (h : NGood Δ Θ ⟨Γ, φ⟩) : NGood Δ Θ ⟨Γ', φ.move N⟩ := by
  rcases h with h | ⟨⟨Γy, ψ⟩, hy, e⟩
  · exact .inl (NBase.move N h)
  · cases e
    exact .inr ⟨⟨Γ', ψ.move N⟩, NBase.move N hy, rfl⟩

theorem wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') {φ : WFF σ Γ} (hg : NGood Δ Θ ⟨Γ, φ⟩) :
    NGood Δ Θ ⟨Γ', φ.wk h⟩ := move h.moves hg

theorem NBase.lift {A B : List (Hyp σ)} (hA : ∀ a ∈ A, SubOf Δ Θ a) (hB : ∀ b ∈ B, SubOf Δ Θ b)
    {z : Hyp σ} (h : NBase (A ++ Δ) (B ++ Θ) z) : NBase Δ Θ z :=
  h.imp (SubOf.lift hA hB) id

/-- A premise's end sequent, its new formulas subformulas of the conclusion's. -/
theorem lift {A B : List (Hyp σ)} (hA : ∀ a ∈ A, SubOf Δ Θ a) (hB : ∀ b ∈ B, SubOf Δ Θ b)
    {z : Hyp σ} (h : NGood (A ++ Δ) (B ++ Θ) z) : NGood Δ Θ z :=
  h.imp (NBase.lift hA hB) fun ⟨y, hy, e⟩ => ⟨y, NBase.lift hA hB hy, e⟩

/-- ⭐**The hypotheses of the translation**: the left formulas and the negated right. -/
theorem hyps : HypsP (NGood (σ := σ) Δ Θ) (Δ ++ Θ.map Hyp.neg) := by
  intro y hy D hD
  rcases List.mem_append.mp hy with h | h
  · exact wk _ (ofSub (SubOf.memL h))
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact wk _ (neg (SubOf.memR hx))

end NGood

namespace NGood

variable {Δ Θ : List (Hyp σ)}

theorem liftL1 {a z : Hyp σ} (ha : SubOf Δ Θ a) (h : NGood (a :: Δ) Θ z) : NGood Δ Θ z :=
  lift (A := [a]) (B := []) (fun x hx => by rw [List.mem_singleton.mp hx]; exact ha)
    (fun _ h => by cases h) h

theorem liftL2 {a b z : Hyp σ} (ha : SubOf Δ Θ a) (hb : SubOf Δ Θ b)
    (h : NGood (a :: b :: Δ) Θ z) : NGood Δ Θ z :=
  lift (A := [a, b]) (B := [])
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · rw [List.mem_singleton.mp hx]; exact hb)
    (fun _ h => by cases h) h

theorem liftR1 {b z : Hyp σ} (hb : SubOf Δ Θ b) (h : NGood Δ (b :: Θ) z) : NGood Δ Θ z :=
  lift (A := []) (B := [b]) (fun _ h => by cases h)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hb) h

theorem liftR2 {a b z : Hyp σ} (ha : SubOf Δ Θ a) (hb : SubOf Δ Θ b)
    (h : NGood Δ (a :: b :: Θ) z) : NGood Δ Θ z :=
  lift (A := []) (B := [a, b]) (fun _ h => by cases h)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · rw [List.mem_singleton.mp hx]; exact hb) h

theorem liftLR {a b z : Hyp σ} (ha : SubOf Δ Θ a) (hb : SubOf Δ Θ b)
    (h : NGood (a :: Δ) (b :: Θ) z) : NGood Δ Θ z :=
  lift (A := [a]) (B := [b]) (fun x hx => by rw [List.mem_singleton.mp hx]; exact ha)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hb) h

theorem subL {z y : Hyp σ} (hs : Hyp.Sub z y) (h : y ∈ Δ) : SubOf Δ Θ z :=
  SubOf.sub hs (SubOf.memL h)

theorem subR {z y : Hyp σ} (hs : Hyp.Sub z y) (h : y ∈ Θ) : SubOf Δ Θ z :=
  SubOf.sub hs (SubOf.memR h)

/-- A seed's formula. -/
theorem seed {e : Hyp σ} (he : e.Seed) : SubOf Δ Θ e := .inr ⟨e, he, .refl e⟩

theorem seedPre {D : Ctx} {pre post : WFF σ D} (hL : LawInst D pre post) :
    SubOf Δ Θ ⟨D, pre⟩ := seed (.inr (.inl ⟨post, hL⟩))

theorem seedPost {D : Ctx} {pre post : WFF σ D} (hL : LawInst D pre post) :
    SubOf Δ Θ ⟨D, post⟩ := seed (.inr (.inr ⟨pre, hL⟩))

end NGood

theorem Neutral.Raw.allP_readAx {C : Ctx} {H : List (Hyp σ)} {x : Hyp σ} {Γ : Ctx} {φ : WFF σ Γ}
    (hm : x ∈ H) (r : Hyp.Reads C x ⟨Γ, φ⟩) (hH : HypsP P H) : (readAx hm r).AllP P :=
  Neutral.Raw.allP_reread _ ⟨hH x hm C r.hx, trivial⟩

open NGood Normal.Raw in
/-- ⭐⭐**The subformula property of the translation**: every formula of the normal proof a
    cut-free derivation of `Δ ⇒ Θ` gives is a subformula up to instances of the sequent or of a
    seed, `⊥`, or the negation of one. -/
theorem Der.Raw.toNormal_good : ∀ {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ false C Δ Θ)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C), (d.toNormal hΔ hΘ).AllP (NGood Δ Θ)
  | _, _, _, .ax _ hl hr _, _, _ => by
      rw [Der.Raw.toNormal]
      refine ⟨bot _, bot _, ⟨hyps _ (memR hr) _ _, trivial⟩, ?_⟩
      refine Normal.Raw.allP_ne (Neutral.Raw.allP_reread _ ?_)
      exact ⟨hyps _ (memL hl) _ _, trivial⟩
  | _, _, _, .botL hl, _, _ => by
      rw [Der.Raw.toNormal]
      exact ⟨bot _, hyps _ (memL hl) _ _, trivial⟩
  | _, _, _, .topR hr, _, hΘ => by
      rw [Der.Raw.toNormal]
      refine allP_close bot (wk (Ctx.inc_on (hΘ _ hr)) (neg (SubOf.memR hr))) ?_
      · exact ⟨wk (Ctx.inc_on (hΘ _ hr)) (ofSub (SubOf.memR hr)), trivial⟩
  | C, Δ, Θ, .andL (Γ := Γ) (φ := φ) (ψ := ψ) h d, hΔ, hΘ => by
      have hx : Γ.In C := hΔ _ h
      have sφ : SubOf Δ Θ ⟨Γ, φ⟩ := subL (Hyp.Step.andl φ ψ).sub h
      have sψ : SubOf Δ Θ ⟨Γ, ψ⟩ := subL (Hyp.Step.andr φ ψ).sub h
      have IH := Der.Raw.toNormal_good d (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hΔ)) hΘ
      rw [Der.Raw.toNormal]
      refine allP_discharge (NSupply.allP_ofOn _ _ ?_ hyps) (allP_discharge (NSupply.allP_ofOn _ _
          ?_
          (hyps.cons fun _ hy => wk (Ctx.inc_on hy) (ofSub sψ))) (allP_mono (fun _ => liftL2 sφ sψ)
          IH))
      · exact ⟨wk (Ctx.inc_on hx) (ofSub sψ), wk (Ctx.inc_on hx) (ofSub (SubOf.memL h)), trivial⟩
      · exact ⟨wk (Ctx.inc_on hx) (ofSub sφ), wk (Ctx.inc_on hx) (ofSub (SubOf.memL h)), trivial⟩
  | C, Δ, Θ, .andR (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, hΔ, hΘ => by
      have hx : Γ.In C := hΘ _ h
      have sφ : SubOf Δ Θ ⟨Γ, φ⟩ := subR (Hyp.Step.andl φ ψ).sub h
      have sψ : SubOf Δ Θ ⟨Γ, ψ⟩ := subR (Hyp.Step.andr φ ψ).sub h
      have IH₁ := Der.Raw.toNormal_good d₁ hΔ (HypsIn.cons (hx := hx) hΘ)
      have IH₂ := Der.Raw.toNormal_good d₂ hΔ (HypsIn.cons (hx := hx) hΘ)
      rw [Der.Raw.toNormal]
      refine allP_close bot (wk (Ctx.inc_on hx) (neg (SubOf.memR h))) ?_
      · exact ⟨wk (Ctx.inc_on hx) (ofSub (SubOf.memR h)), allP_posOn (wk (Ctx.inc_on hx) (ofSub sφ))
            (allP_addHyps _ (allP_mono (fun _ => liftR1 sφ) IH₁)), allP_posOn (wk (Ctx.inc_on hx)
            (ofSub sψ)) (allP_addHyps _ (allP_mono (fun _ => liftR1 sψ) IH₂))⟩
  | C, Δ, Θ, .orL (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, hΔ, hΘ => by
      have hx : Γ.In C := hΔ _ h
      have sφ : SubOf Δ Θ ⟨Γ, φ⟩ := subL (Hyp.Step.orl φ ψ).sub h
      have sψ : SubOf Δ Θ ⟨Γ, ψ⟩ := subL (Hyp.Step.orr φ ψ).sub h
      have IH₁ := Der.Raw.toNormal_good d₁ (HypsIn.cons (hx := hx) hΔ) hΘ
      have IH₂ := Der.Raw.toNormal_good d₂ (HypsIn.cons (hx := hx) hΔ) hΘ
      rw [Der.Raw.toNormal]
      refine allP_exfalsoAt (bot _) ?_
      · refine ⟨bot _, ?_, allP_exfalsoAt (bot _) (allP_relocate (allP_mono (fun _ => liftL1 sφ)
            IH₁)),
            allP_exfalsoAt (bot _) (allP_relocate (allP_mono (fun _ => liftL1 sψ) IH₂))⟩
        · exact ⟨wk (Ctx.inc_on hx) (ofSub (SubOf.memL h)), trivial⟩
  | C, Δ, Θ, .orR (Γ := Γ) (φ := φ) (ψ := ψ) h d, hΔ, hΘ => by
      have hx : Γ.In C := hΘ _ h
      have sφ : SubOf Δ Θ ⟨Γ, φ⟩ := subR (Hyp.Step.orl φ ψ).sub h
      have sψ : SubOf Δ Θ ⟨Γ, ψ⟩ := subR (Hyp.Step.orr φ ψ).sub h
      have IH := Der.Raw.toNormal_good d hΔ (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hΘ))
      rw [Der.Raw.toNormal]
      refine allP_close bot (wk (Ctx.inc_on hx) (neg (SubOf.memR h))) ?_
      · refine ⟨wk (Ctx.inc_on hx) (ofSub (SubOf.memR h)), allP_posOn (wk (Ctx.inc_on hx) (ofSub
            sψ))
            (allP_close bot (wk (Ctx.inc_on hx) (neg (SubOf.memR h))) ?_)⟩
        · exact ⟨wk (Ctx.inc_on hx) (ofSub (SubOf.memR h)), allP_posOn (wk (Ctx.inc_on hx) (ofSub
              sφ))
              (allP_addHyps _ (allP_mono (fun _ => liftR2 sφ sψ) IH))⟩
  | C, Δ, Θ, .impL (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, hΔ, hΘ => by
      have hx : Γ.In C := hΔ _ h
      have sφ : SubOf Δ Θ ⟨Γ, φ⟩ := subL (Hyp.Step.impl φ ψ).sub h
      have sψ : SubOf Δ Θ ⟨Γ, ψ⟩ := subL (Hyp.Step.impr φ ψ).sub h
      have IH₁ := Der.Raw.toNormal_good d₁ hΔ (HypsIn.cons (hx := hx) hΘ)
      have IH₂ := Der.Raw.toNormal_good d₂ (HypsIn.cons (hx := hx) hΔ) hΘ
      rw [Der.Raw.toNormal]
      refine allP_discharge (NSupply.allP_ofOn _ _ ?_ hyps) (allP_mono (fun _ => liftL1 sψ) IH₂)
      · refine ⟨wk (Ctx.inc_on hx) (ofSub sψ), ?_, allP_posOn (wk (Ctx.inc_on hx) (ofSub sφ))
            (allP_addHyps _ (allP_mono (fun _ => liftR1 sφ) IH₁))⟩
        · exact ⟨wk (Ctx.inc_on hx) (ofSub (SubOf.memL h)), trivial⟩
  | C, Δ, Θ, .impR (Γ := Γ) (φ := φ) (ψ := ψ) h d, hΔ, hΘ => by
      have hx : Γ.In C := hΘ _ h
      have sφ : SubOf Δ Θ ⟨Γ, φ⟩ := subR (Hyp.Step.impl φ ψ).sub h
      have sψ : SubOf Δ Θ ⟨Γ, ψ⟩ := subR (Hyp.Step.impr φ ψ).sub h
      have IH := Der.Raw.toNormal_good d (HypsIn.cons (hx := hx) hΔ) (HypsIn.cons (hx := hx) hΘ)
      rw [Der.Raw.toNormal]
      refine allP_close bot (wk (Ctx.inc_on hx) (neg (SubOf.memR h))) ?_
      · exact ⟨wk (Ctx.inc_on hx) (ofSub (SubOf.memR h)), allP_posOn (wk (Ctx.inc_on hx) (ofSub sψ))
            (allP_addHyps _ (allP_relocate (allP_addHyps _ (allP_mono (fun _ => liftLR sφ sψ)
            IH))))⟩
  | C, Δ, Θ, .allL (Γ := Γ) (φ := φ) h r t d, hΔ, hΘ => by
      have sA : SubOf Δ Θ ⟨Γ, φ.inst t⟩ := subL (.step (.allInst φ t) r.sub) h
      have IH := Der.Raw.toNormal_good d (HypsIn.cons (hx := r.in) hΔ) hΘ
      rw [Der.Raw.toNormal]
      refine allP_discharge (NSupply.allP_ofBase _ _ ?_ hyps) (allP_mono (fun _ => liftL1 sA) IH)
      · exact ⟨ofSub sA, Neutral.Raw.allP_readAx _ r hyps⟩
  | C, Δ, Θ, .allR (Γ := Γ) (T := T) (hT := hT) (φ := φ) h r d, hΔ, hΘ => by
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      have sA : SubOf Δ Θ ⟨_, φ.instFresh⟩ := subR (.step (.allFresh φ) r.sub) h
      have IH := Der.Raw.toNormal_good d (HypsIn.mono hΔ hC) ((hΘ.mono hC).cons (Ctx.In.refl _))
      rw [Der.Raw.toNormal]
      refine allP_closeRead bot (neg (subR r.sub h)) ?_
      · exact ⟨ofSub (subR r.sub h), ofSub sA, allP_addHyps _ (allP_mono (fun _ => liftR1 sA) IH)⟩
  | C, Δ, Θ, .exL (Γ := Γ) (T := T) (hT := hT) (φ := φ) h r d, hΔ, hΘ => by
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      have sA : SubOf Δ Θ ⟨_, φ.instFresh⟩ := subL (.step (.exFresh φ) r.sub) h
      have IH := Der.Raw.toNormal_good d (HypsIn.cons (hx := (Ctx.In.refl _)) (HypsIn.mono hΔ hC))
        (HypsIn.mono hΘ hC)
      rw [Der.Raw.toNormal]
      refine allP_exfalsoAt (bot _) ?_
      · exact ⟨bot _, Neutral.Raw.allP_readAx _ r hyps, allP_mono (fun _ => liftL1 sA) IH⟩
  | C, Δ, Θ, .exR (φ := φ) h r t d, hΔ, hΘ => by
      have sA : SubOf Δ Θ ⟨_, φ.inst t⟩ := subR (.step (.exInst φ t) r.sub) h
      have IH := Der.Raw.toNormal_good d hΔ (HypsIn.cons (hx := r.in) hΘ)
      rw [Der.Raw.toNormal]
      refine allP_closeRead bot (neg (subR r.sub h)) ?_
      · exact ⟨ofSub (subR r.sub h), ofSub sA, allP_addHyps _ (allP_mono (fun _ => liftR1 sA) IH)⟩
  | C, Δ, Θ, .refl (Γ := Γ) hx t d, hΔ, hΘ => by
      have sA : SubOf Δ Θ ⟨Γ.on C hx, .eq t t⟩ := seed (.inl trivial)
      have IH := Der.Raw.toNormal_good d (HypsIn.cons (hx := (Ctx.on_in Γ C hx)) hΔ) hΘ
      rw [Der.Raw.toNormal]
      refine allP_discharge (NSupply.allP_ofLocal _ _ ?_ hyps) (allP_mono (fun _ => liftL1 sA) IH)
      · exact ⟨ofSub sA, trivial⟩
  | C, Δ, Θ, .repl (φ := φ) hφ s t he ha re ra d, hΔ, hΘ => by
      have sA : SubOf Δ Θ ⟨_, φ.inst t⟩ := subL (.step (.repl hφ s t) ra.sub) ha
      have IH := Der.Raw.toNormal_good d (HypsIn.cons (hx := re.in) hΔ) hΘ
      rw [Der.Raw.toNormal]
      refine allP_discharge (NSupply.allP_ofBase _ _ ?_ hyps) (allP_mono (fun _ => liftL1 sA) IH)
      · exact ⟨ofSub sA, Neutral.Raw.allP_readAx _ re hyps, Neutral.Raw.allP_readAx _ ra hyps⟩
  | C, Δ, Θ, .nuR (Γ := Γ) (m := m) (hm := hm) (φ := φ) h r d, hΔ, hΘ => by
      have hC : C.In (Γ.nu m hm) := Ctx.in_nu r.tree m hm
      have sA : SubOf Δ Θ ⟨_, φ⟩ := subR (.step (.nu φ) r.sub) h
      have IH := Der.Raw.toNormal_good d (HypsIn.mono hΔ hC) ((hΘ.mono hC).cons (Ctx.In.refl _))
      rw [Der.Raw.toNormal]
      refine allP_closeRead bot (neg (subR r.sub h)) ?_
      · exact ⟨ofSub (subR r.sub h), ofSub sA, allP_addHyps _ (allP_mono (fun _ => liftR1 sA) IH)⟩
  | C, Δ, Θ, .nuL (Γ := Γ) (m := m) (hm := hm) (φ := φ) h r ha d, hΔ, hΘ => by
      have sA : SubOf Δ Θ ⟨_, φ.move (Γ.nuE m hm ha)⟩ :=
        subL (.step (.move _ φ) (.step (.nu φ) r.sub)) h
      have IH := Der.Raw.toNormal_good d (HypsIn.cons (hx := r.in) hΔ) hΘ
      rw [Der.Raw.toNormal]
      refine allP_discharge (NSupply.allP_ofBase _ _ ?_ hyps) (allP_mono (fun _ => liftL1 sA) IH)
      · exact ⟨ofSub sA, Neutral.Raw.allP_readAx _ r hyps⟩
  | C, Δ, Θ, .gotoL (Γ := Γ) (t := t) (ha := ha) (φ := φ) h d, hΔ, hΘ => by
      have hx : Γ.In C := hΔ _ h
      have hd : (Γ.goto t ha).In C := Ctx.goto_in hx t ha
      have sA : SubOf Δ Θ ⟨Γ.goto t ha, φ⟩ := subL (Hyp.Step.goto φ).sub h
      have IH := Der.Raw.toNormal_good d (HypsIn.cons (hx := hd) hΔ) hΘ
      rw [Der.Raw.toNormal]
      refine allP_discharge (NSupply.allP_ofLocal _ _ ?_ hyps) (allP_mono (fun _ => liftL1 sA) IH)
      · refine ⟨ofSub sA, Neutral.Raw.allP_cast _ ?_⟩
        · exact ⟨wk (Ctx.Inc.refl Γ) (ofSub (SubOf.memL h)), trivial⟩
  | C, Δ, Θ, .gotoR (Γ := Γ) (t := t) (ha := ha) (φ := φ) h d, hΔ, hΘ => by
      have hx : Γ.In C := hΘ _ h
      have hd : (Γ.goto t ha).In C := Ctx.goto_in hx t ha
      have sA : SubOf Δ Θ ⟨Γ.goto t ha, φ⟩ := subR (Hyp.Step.goto φ).sub h
      have IH := Der.Raw.toNormal_good d hΔ (HypsIn.cons (hx := hd) hΘ)
      rw [Der.Raw.toNormal]
      refine allP_close bot (wk (Ctx.inc_on hx) (neg (SubOf.memR h))) ?_
      · exact ⟨wk (Ctx.inc_on hx) (ofSub (SubOf.memR h)), allP_posOn (wk (Ctx.inc_on hd) (ofSub sA))
            (allP_addHyps _ (allP_mono (fun _ => liftR1 sA) IH))⟩
  | C, Δ, Θ, .opnL (Γ := Γ) (y := y) (hy := hy) (φ := φ) h r d, hΔ, hΘ => by
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      have sA : SubOf Δ Θ ⟨_, φ⟩ := subL (.step (.opn φ) r.sub) h
      have IH := Der.Raw.toNormal_good d (HypsIn.cons (hx := (Ctx.In.refl _)) (HypsIn.mono hΔ hC))
        (HypsIn.mono hΘ hC)
      rw [Der.Raw.toNormal]
      refine allP_exfalsoAt (bot _) ?_
      · exact ⟨bot _, Neutral.Raw.allP_readAx _ r hyps, allP_mono (fun _ => liftL1 sA) IH⟩
  | C, Δ, Θ, .opnR (Γ := Γ) (y := y) (hy := hy) (φ := φ) h r ho d, hΔ, hΘ => by
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      have sA : SubOf Δ Θ ⟨_, φ⟩ := subR (.step (.opn φ) r.sub) h
      have IH := Der.Raw.toNormal_good d (HypsIn.mono hΔ hC) ((hΘ.mono hC).cons (Ctx.In.refl _))
      rw [Der.Raw.toNormal]
      refine allP_closeRead bot (neg (subR r.sub h)) ?_
      · exact ⟨ofSub (subR r.sub h), ofSub sA, allP_addHyps _ (allP_mono (fun _ => liftR1 sA) IH)⟩
  | C, Δ, Θ, .serial hD hp d, hΔ, hΘ => by
      have hC : C.In (C.nu _ hp) := (C.inc_nu _ hp).in
      rw [Der.Raw.toNormal]
      exact ⟨bot _, Der.Raw.toNormal_good d (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC)⟩
  | C, Δ, Θ, .law (Γ := Γ) hx hL d₁ d₂, hΔ, hΘ => by
      have hx' := Ctx.on_in Γ C hx
      have sPre := seedPre (Δ := Δ) (Θ := Θ) hL
      have sPost := seedPost (Δ := Δ) (Θ := Θ) hL
      have IH₁ := Der.Raw.toNormal_good d₁ hΔ (HypsIn.cons (hx := hx') hΘ)
      have IH₂ := Der.Raw.toNormal_good d₂ (HypsIn.cons (hx := hx') hΔ) hΘ
      rw [Der.Raw.toNormal]
      refine allP_discharge (NSupply.allP_ofBase _ _ ?_ hyps) (allP_mono (fun _ => liftL1 sPost)
          IH₂)
      · exact ⟨ofSub sPost, allP_cast _ (allP_posOn (wk _ (ofSub sPre))
          (allP_addHyps _ (allP_mono (fun _ => liftR1 sPre) IH₁)))⟩
  | _, _, _, .cut hk _ _ _, _, _ => nomatch hk

/-! ## Every proof has a normal proof with the subformula property -/

/-- The subformula property of normalisation, from hypotheses at their own contexts. -/
theorem Proof.Img.normalD_good {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} {hH : HypsIn H Γ}
    (p : Proof.Img σ Γ H φ hH) : p.normalD.AllP (NGood H [⟨Γ, φ⟩]) :=
  ⟨NGood.ofSub (SubOf.memR List.mem_cons_self),
    Normal.Raw.allP_addHyps _ (Der.Raw.toNormal_good _ _ _)⟩

/-- ⭐⭐**Every proof has a normal proof with the subformula property**: each of its formulas a
    subformula up to instances of a hypothesis, of the conclusion or of a seed, `⊥`, or the
    negation of one; computably (`Proof.normalD`). -/
theorem Proof.normal_subformula {Γ : Ctx} {H : List (HypAt σ Γ)} {φ : WFF σ Γ}
    (p : Proof σ Γ H φ) : (p.normalD).AllP (NGood (H.map HypOn.toHyp) [⟨Γ, φ⟩]) :=
  p.toImg.normalD_good

/-! ## Analytic in relation symbols -/

theorem NBase.occ {Δ Θ : List (Hyp σ)} {z : Hyp σ} (h : NBase Δ Θ z) {r : σ.RelSyms}
    (ho : z.2.Occ r) : Hyps.Occ r (Δ ++ Θ) := by
  obtain ⟨Γ, φ⟩ := z
  rcases h with (⟨x, hx, hs⟩ | ⟨e, he, hs⟩) | h
  · exact ⟨x, hx, hs.occ r ho⟩
  · exact (he.not_occ r (hs.occ r ho)).elim
  · change φ = .bot at h
    subst h
    exact ho.elim

/-- ⭐**Every relation symbol of such a formula occurs in the sequent.** -/
theorem NGood.occ {Δ Θ : List (Hyp σ)} {z : Hyp σ} (h : NGood Δ Θ z) {r : σ.RelSyms}
    (ho : z.2.Occ r) : Hyps.Occ r (Δ ++ Θ) := by
  rcases h with h | ⟨y, hy, rfl⟩
  · exact h.occ ho
  · rcases ho with ho | ho
    · exact hy.occ ho
    · exact ho.elim

/-- ⭐⭐**Normal proofs are analytic in relation symbols**: every relation symbol of a formula of
    the normal proof `Proof.normalD` gives occurs in a hypothesis or in the conclusion. -/
theorem Proof.normal_occ {Γ : Ctx} {H : List (HypAt σ Γ)} {φ : WFF σ Γ} (p : Proof σ Γ H φ) :
    p.normalD.AllP fun z => ∀ r, z.2.Occ r → Hyps.Occ r (H.map HypOn.toHyp ++ [⟨Γ, φ⟩]) :=
  Normal.Raw.allP_mono (fun _ h _ ho => NGood.occ h ho) p.normal_subformula

end V14
