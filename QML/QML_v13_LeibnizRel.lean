import QML.QML_v13_Derived

/-!
# QML v13 — related substitutions, for Leibniz

Spec §5.11.  Leibniz's induction compares two substitutions `θ₁`, `θ₂` whose entries are provably
`≡`.  An entry is read as a term of the target (`SubE.toTerm`: an address η-expanded, a term
weakened).

`SubstRel E` relates the substitutions root by root: the two entries are equal, or their `≡` is a
member of the list `E` (`EntRel`), recorded on the layers it needs, those up to the root's.  The
proofs of `E`'s members at the current stack are carried separately (`Supply`), so the relation
itself does not change when the stack or the hypotheses do.

`addrFact` derives `≡` at every address (`EqFact`), by one elimination per step: `∧`-elimination
for components and `□`-elimination for `□`'s values.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Entries as terms -/

/-- Weakening an η-expansion is η-expanding in the larger context. -/
theorem Term.mono_eta [ModalSys.KEdges] :
    ∀ (U : VarType) {Γ Γ' : Ctx} (h : Γ.Le Γ') (w : VarSymb) (hw : Γ.ty w = some U),
      Term.mono h (Term.eta (σ := σ) U w hw) = Term.eta U w (h.ty hw)
  | .Var, _, _, _, _, _ => rfl
  | .VTypeOne, _, _, _, _, _ => rfl
  | .VTypeProd A B, _, _, h, _, _ => by
      simp only [Term.eta, Term.mono, Term.mono_eta A h, Term.mono_eta B h]
  | .VTypeBox A, _, _, h, _, _ => by simp only [Term.eta, Term.mono, Term.mono_eta A h.push]
  | .VTypeDia A, _, _, h, _, _ => by
      simp only [Term.eta, Term.mono, Term.mono_eta A (h.push.openW _)]

/-- ⭐**An entry as a term of the target**: an address η-expanded, a term weakened. -/
def SubE.toTerm [ModalSys.KEdges] (Δ : Ctx) :
    (e : SubE σ) → (U : VarType) → e.Fits Δ.layers Δ.focus U → Term σ Δ U
  | .ren w, U, h => Term.eta U w (Ctx.ty_iff.mpr ⟨h.1, (Stack.take_le _ _).ref w h.2⟩)
  | .tm _ U' t, _, h =>
      match U', t, h with
      | _, t, ⟨rfl, hA⟩ => Term.mono ⟨hA.1, hA.2.trans (Stack.take_le _ _)⟩ t
  | .body _ _ U' t, _, h =>
      match U', t, h with
      | _, t, ⟨rfl, hA, _⟩ => Term.mono ⟨hA.1, hA.2.trans (Stack.take_le _ _)⟩ t
  | .hide, _, h => h.elim
  | .absent, _, h => h.elim

namespace SubE

theorem toTerm_congr [ModalSys.KEdges] {Δ : Ctx} {e e' : SubE σ} (he : e = e') {U : VarType}
    (h : e.Fits Δ.layers Δ.focus U) (h' : e'.Fits Δ.layers Δ.focus U) :
    e.toTerm Δ U h = e'.toTerm Δ U h' := by
  subst he
  rfl

/-- At base type, the entry's term is its base term. -/
theorem toTerm_var [ModalSys.KEdges] {Δ : Ctx} :
    ∀ (e : SubE σ) (h : e.Fits Δ.layers Δ.focus .Var), e.toTerm Δ .Var h = e.toVar Δ h
  | .ren _, _ => rfl
  | .tm _ _ _, ⟨rfl, _⟩ => rfl
  | .body _ _ _ _, ⟨rfl, _, _⟩ => rfl
  | .hide, h => h.elim
  | .absent, h => h.elim

/-- ⭐**Weakening an entry's term** is its term in the larger target. -/
theorem toTerm_mono [ModalSys.KEdges] {Δ Δ' : Ctx} (hle : Δ.Le Δ') :
    ∀ (e : SubE σ) (U : VarType) (h : e.Fits Δ.layers Δ.focus U)
      (h' : e.Fits Δ'.layers Δ'.focus U), Term.mono hle (e.toTerm Δ U h) = e.toTerm Δ' U h'
  | .ren _, U, _, _ => Term.mono_eta U hle _ _
  | .tm _ _ t, _, ⟨rfl, _⟩, ⟨_, _⟩ => Term.mono_mono _ _ t
  | .body _ _ _ t, _, ⟨rfl, _, _⟩, ⟨_, _, _⟩ => Term.mono_mono _ _ t
  | .hide, _, h, _ => h.elim
  | .absent, _, h, _ => h.elim

/-- A pair entry's term is the pair of its components' terms. -/
theorem toTerm_prod [ModalSys.KEdges] {Δ : Ctx} {A B : VarType} :
    ∀ (e : SubE σ) (h : e.Fits Δ.layers Δ.focus (.VTypeProd A B))
      (h₁ : (e.proj .fst).Fits Δ.layers Δ.focus A) (h₂ : (e.proj .snd).Fits Δ.layers Δ.focus B),
      e.toTerm Δ _ h = .pair ((e.proj .fst).toTerm Δ A h₁) ((e.proj .snd).toTerm Δ B h₂)
  | .ren _, _, _, _ => rfl
  | .tm _ _ t, ⟨rfl, _⟩, h₁, h₂ => by
      cases t with
      | pair a b =>
          obtain ⟨e₁, _⟩ := h₁
          obtain ⟨e₂, _⟩ := h₂
          cases e₁; cases e₂; rfl
  | .body _ _ _ t, ⟨rfl, _, _⟩, h₁, h₂ => by
      cases t with
      | pair a b =>
          obtain ⟨e₁, _⟩ := h₁
          obtain ⟨e₂, _⟩ := h₂
          cases e₁; cases e₂; rfl
  | .hide, h, _, _ => h.elim
  | .absent, h, _, _ => h.elim

/-- A `□` entry's term is `boxtm` of its value's term, in `□`'s body. -/
theorem toTerm_box [ModalSys.KEdges] {Δ : Ctx} {A : VarType} :
    ∀ (e : SubE σ) (h : e.Fits Δ.layers Δ.focus (.VTypeBox A))
      (h' : (e.proj .box).Fits Δ.push.layers Δ.push.focus A),
      e.toTerm Δ _ h = .boxtm ((e.proj .box).toTerm Δ.push A h')
  | .ren _, _, _ => rfl
  | .tm _ _ t, ⟨rfl, _⟩, h' => by
      cases t with
      | boxtm a =>
          obtain ⟨e', _⟩ := h'
          cases e'; rfl
  | .body _ _ _ t, ⟨rfl, _, _⟩, h' => by
      cases t with
      | boxtm a =>
          obtain ⟨e', _⟩ := h'
          cases e'; rfl
  | .hide, h, _ => h.elim
  | .absent, h, _ => h.elim

end SubE

/-! ## Facts -/

/-- **A fact**: `≡` between two entries' terms at layer `j`, proved at the stack `L'`. -/
def EqFact [ModalSys.KEdges] (H : List (Hyp σ)) (L' : Stack) (j : ℕ) (U : VarType)
    (e₁ e₂ : SubE σ) : Type :=
  ∀ (hj : j < L'.length) (h₁ : e₁.Fits L' j U) (h₂ : e₂.Fits L' j U),
    Proof σ ⟨L', j, hj⟩ H (WFF.eqH U (e₁.toTerm ⟨L', j, hj⟩ U h₁) (e₂.toTerm ⟨L', j, hj⟩ U h₂))

namespace EqFact

variable [ModalSys.KEdges] {H : List (Hyp σ)} {L' : Stack} {j : ℕ} {e₁ e₂ : SubE σ}

/-- The first components: `∧`-elimination. -/
def fst {A B : VarType} (F : EqFact H L' j (.VTypeProd A B) e₁ e₂)
    (k₁ : e₁.Fits L' j (.VTypeProd A B)) (k₂ : e₂.Fits L' j (.VTypeProd A B)) :
    EqFact H L' j A (e₁.proj .fst) (e₂.proj .fst) := fun hj h₁ h₂ =>
  Proof.and_elim1 (ψ := WFF.eqH B ((e₁.proj .snd).toTerm ⟨L', j, hj⟩ B k₁.proj_snd)
      ((e₂.proj .snd).toTerm ⟨L', j, hj⟩ B k₂.proj_snd))
    (Proof.cast (by
        rw [SubE.toTerm_prod e₁ k₁ h₁ k₁.proj_snd, SubE.toTerm_prod e₂ k₂ h₂ k₂.proj_snd]
        rfl)
      (F hj k₁ k₂))

/-- The second components: `∧`-elimination. -/
def snd {A B : VarType} (F : EqFact H L' j (.VTypeProd A B) e₁ e₂)
    (k₁ : e₁.Fits L' j (.VTypeProd A B)) (k₂ : e₂.Fits L' j (.VTypeProd A B)) :
    EqFact H L' j B (e₁.proj .snd) (e₂.proj .snd) := fun hj h₁ h₂ =>
  Proof.and_elim2 (φ := WFF.eqH A ((e₁.proj .fst).toTerm ⟨L', j, hj⟩ A k₁.proj_fst)
      ((e₂.proj .fst).toTerm ⟨L', j, hj⟩ A k₂.proj_fst))
    (Proof.cast (by
        rw [SubE.toTerm_prod e₁ k₁ k₁.proj_fst h₁, SubE.toTerm_prod e₂ k₂ k₂.proj_fst h₂]
        rfl)
      (F hj k₁ k₂))

/-- `□`'s values, one layer up: `□`-elimination. -/
def box {A : VarType} (F : EqFact H L' j (.VTypeBox A) e₁ e₂)
    (k₁ : e₁.Fits L' j (.VTypeBox A)) (k₂ : e₂.Fits L' j (.VTypeBox A)) :
    EqFact H L' (j + 1) A (e₁.proj .box) (e₂.proj .box) := fun hj h₁ h₂ =>
  have hj' : j < L'.length := by omega
  have hp : j + 1 < (Ctx.push ⟨L', j, hj'⟩).layers.length := by
    simp only [Ctx.push, List.length_append, List.length_take, List.length_singleton]; omega
  have q₁ : (e₁.proj .box).Fits (Ctx.push ⟨L', j, hj'⟩).layers (j + 1) A :=
    (k₁.mono (Stack.leTo_push le_rfl hj')).proj_box hp
  have q₂ : (e₂.proj .box).Fits (Ctx.push ⟨L', j, hj'⟩).layers (j + 1) A :=
    (k₂.mono (Stack.leTo_push le_rfl hj')).proj_box hp
  have p := F hj' k₁ k₂
  have p' := Proof.cast (by rw [SubE.toTerm_box e₁ k₁ q₁, SubE.toTerm_box e₂ k₂ q₂]; rfl) p
  Proof.cast (by
      rw [WFF.eqH_mono, SubE.toTerm_mono _ _ _ _ h₁, SubE.toTerm_mono _ _ _ _ h₂]; rfl)
    (Proof.box_elim (Γ := ⟨L', j, hj'⟩) hj p')

end EqFact

/-! ## Related entries -/

/-- ⭐**Related entries** at layer `j`: equal, or with their `≡` in `E`, recorded on the layers up
    to `j`. -/
inductive EntRel [ModalSys.KEdges] (E : List (Hyp σ)) (L' : Stack) (j : ℕ) (U : VarType)
    (e₁ e₂ : SubE σ) : Type where
  | refl (he : e₁ = e₂)
  | fact (i : ℕ) (X : Ctx) (hf : X.focus = j) (hX : X.layers.Le (L'.take (j + 1)))
      (h₁ : e₁.Fits X.layers X.focus U) (h₂ : e₂.Fits X.layers X.focus U)
      (hi : E[i]? = some ⟨X, WFF.eqH U (e₁.toTerm X U h₁) (e₂.toTerm X U h₂)⟩)

namespace EntRel

variable [ModalSys.KEdges] {E : List (Hyp σ)} {L' : Stack} {j : ℕ} {U : VarType}
  {e₁ e₂ : SubE σ}

/-- Related entries' `≡`, proved from the supply. -/
def toFact {H : List (Hyp σ)} (S : Supply E L' H) : EntRel E L' j U e₁ e₂ → EqFact H L' j U e₁ e₂
  | .refl he => fun _ _ _ => by
      subst he
      exact Proof.eqH_refl U _
  | .fact i X hf hX h₁ h₂ hi => fun hj k₁ k₂ => by
      subst hf
      refine Proof.cast ?_ (S i _ hi (hX.trans (Stack.take_le _ _)))
      unfold Hyp.grow
      rw [WFF.eqH_mono, SubE.toTerm_mono _ _ _ _ k₁, SubE.toTerm_mono _ _ _ _ k₂]

/-- Related entries stay related when the stack grows at the layers up to theirs, and the facts of
    those layers are kept. -/
def move {E₂ : List (Hyp σ)} {L'' : Stack} (hR : Stack.LeTo L' L'' j) (f : ℕ → ℕ)
    (hE : ∀ i x, E[i]? = some x → x.1.layers.length ≤ j + 1 → E₂[f i]? = some x) :
    EntRel E L' j U e₁ e₂ → EntRel E₂ L'' j U e₁ e₂
  | .refl he => .refl he
  | .fact i X hf hX h₁ h₂ hi => .fact (f i) X hf (hX.trans hR) h₁ h₂ (hE i _ hi (by
      have := hX.length
      rw [List.length_take] at this
      exact this.trans (Nat.min_le_left _ _)))

end EntRel

/-! ## Related substitutions -/

/-- ⭐**Related substitutions** from the source stack `L` to the target `L'`, with facts in `E`:
    related entries at every declared root and every opened witness, and the same entry at every
    witness root. -/
structure SubstRel [ModalSys.KEdges] (E : List (Hyp σ)) (L' : Stack) (θ₁ θ₂ : Subst σ)
    (L : Stack) : Type where
  decl : ∀ r U, L.decl r = some U → EntRel E L' r.layer U (θ₁.root r) (θ₂.root r)
  wroot : ∀ r X, L.wit (.root r) = some X → θ₁.root r = θ₂.root r
  opened : ∀ y X, L.isOpened y.layer y = true → L.wit y = some X →
    EntRel E L' y.layer.toNat X (θ₁.at y) (θ₂.at y)

/-! ## Facts at every address -/

theorem Stack.ref_rt_layer {L : Stack} {v : VarSymb} {U : VarType} (h : L.ref v = some U) :
    0 ≤ v.layer :=
  (Stack.layerAt_isSome (Stack.ref_layerAt h)).1

/-- ⭐**A fact at every address of the source**: by `∧`-elimination for components and
    `□`-elimination for `□`'s values, down to a root or an opened witness. -/
def addrFact [ModalSys.KEdges] {E H : List (Hyp σ)} {L' : Stack} {θ₁ θ₂ : Subst σ} {L : Stack}
    (hθ₁ : θ₁.Ok L L') (hθ₂ : θ₂.Ok L L') (R : SubstRel E L' θ₁ θ₂ L) (S : Supply E L' H) :
    (v : VarSymb) → (U : VarType) → L.ref v = some U →
      EqFact H L' v.layer.toNat U (θ₁.at v) (θ₂.at v)
  | .root r, U, hv =>
      if hd : L.decl r = some U then by
        rw [Subst.toNat_root]
        exact (R.decl r U hd).toFact S
      else
        have hw : L.wit (.root r) = some U ∧ L.isOpened r.layer (.root r) = true :=
          (Stack.ref_root hv).resolve_left hd
        (R.opened (.root r) U hw.2 hw.1).toFact S
  | .step w s, U, hv => by
      have hst := Stack.ref_step_iff.mp hv
      cases hU : L.ref w with
      | none =>
          exact False.elim (by obtain ⟨U', hU', -⟩ := hst; rw [hU] at hU'; cases hU')
      | some U' =>
          have hs : U'.step s = some U := by
            obtain ⟨U'', hU'', hs, -⟩ := hst
            rw [hU] at hU''
            cases hU''
            exact hs
          have F := addrFact hθ₁ hθ₂ R S w U' hU
          have hf₁ := (hθ₁.fits w).1 U' hU
          have hf₂ := (hθ₂.fits w).1 U' hU
          have h0 := Stack.ref_rt_layer hU
          cases s with
          | fst =>
              cases U' with
              | VTypeProd A B =>
                  cases hs
                  have e : (VarSymb.step w .fst).layer.toNat = w.layer.toNat := by
                    rw [VarSymb.layer_step]; simp [Step.levels]
                  rw [e]
                  exact F.fst hf₁ hf₂
              | _ => exact False.elim (by cases hs)
          | snd =>
              cases U' with
              | VTypeProd A B =>
                  cases hs
                  have e : (VarSymb.step w .snd).layer.toNat = w.layer.toNat := by
                    rw [VarSymb.layer_step]; simp [Step.levels]
                  rw [e]
                  exact F.snd hf₁ hf₂
              | _ => exact False.elim (by cases hs)
          | box =>
              cases U' with
              | VTypeBox A =>
                  cases hs
                  have e : (VarSymb.step w .box).layer.toNat = w.layer.toNat + 1 := by
                    rw [VarSymb.layer_step]; simp [Step.levels]; omega
                  rw [e]
                  exact F.box hf₁ hf₂
              | _ => exact False.elim (by cases hs)
          | dia =>
              cases U' with
              | VTypeDia A =>
                  cases hs
                  exact EntRel.toFact S <| R.opened (.step w .dia) U (by
                      obtain ⟨U'', hU'', -, -, ho⟩ := hst
                      rw [hU] at hU''
                      cases hU''
                      rw [VarSymb.layer_step]; exact ho U rfl rfl)
                    (Stack.wit_step_iff.mpr ⟨rfl, by
                      obtain ⟨-, -, -, hk, -⟩ := hst
                      exact hk, U, hU, rfl⟩)
              | _ => exact False.elim (by cases hs)
          | _ => exact False.elim (by
              rcases VarType.step_kEdges hs with h | h | h | h <;> cases h)

end V13
