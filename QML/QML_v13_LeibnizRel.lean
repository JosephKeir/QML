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

/-- ⭐**An entry as a term of the target**: an address η-expanded, a term weakened. -/
def SubE.toTerm (Δ : Ctx) :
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

theorem toTerm_congr {Δ : Ctx} {e e' : SubE σ} (he : e = e') {U : VarType}
    (h : e.Fits Δ.layers Δ.focus U) (h' : e'.Fits Δ.layers Δ.focus U) :
    e.toTerm Δ U h = e'.toTerm Δ U h' := by
  subst he
  rfl

/-- At base type, the entry's term is its base term. -/
theorem toTerm_var {Δ : Ctx} :
    ∀ (e : SubE σ) (h : e.Fits Δ.layers Δ.focus .Var), e.toTerm Δ .Var h = e.toVar Δ h
  | .ren _, _ => rfl
  | .tm _ _ _, ⟨rfl, _⟩ => rfl
  | .body _ _ _ _, ⟨rfl, _, _⟩ => rfl
  | .hide, h => h.elim
  | .absent, h => h.elim

/-- A term entry's term, in any larger target. -/
theorem toTerm_tm {Δ₀ Δ : Ctx} {U : VarType} (t : Term σ Δ₀ U) (hle : Δ₀.Le Δ) :
    ∀ h : (SubE.tm Δ₀ U t).Fits Δ.layers Δ.focus U, (SubE.tm Δ₀ U t).toTerm Δ U h = Term.mono hle t
  | ⟨_, _⟩ => rfl

theorem toTerm_body {Δ₀ Δ : Ctx} {U : VarType} (z : VarSymb) (t : Term σ Δ₀ U) (hle : Δ₀.Le Δ) :
    ∀ h : (SubE.body z Δ₀ U t).Fits Δ.layers Δ.focus U,
      (SubE.body z Δ₀ U t).toTerm Δ U h = Term.mono hle t
  | ⟨_, _, _⟩ => rfl

theorem _root_.V13.Ctx.At.le {Δ₀ Δ : Ctx} (h : Δ₀.At Δ.layers Δ.focus) : Δ₀.Le Δ :=
  ⟨h.1, h.2.trans (Stack.take_le _ _)⟩

/-- ⭐**Weakening an entry's term** is its term in the larger target. -/
theorem toTerm_mono {Δ Δ' : Ctx} (hle : Δ.Le Δ') :
    ∀ (e : SubE σ) (U : VarType) (h : e.Fits Δ.layers Δ.focus U)
      (h' : e.Fits Δ'.layers Δ'.focus U), Term.mono hle (e.toTerm Δ U h) = e.toTerm Δ' U h'
  | .ren _, U, _, _ => Term.mono_eta U hle _ _
  | .tm _ _ t, _, ⟨rfl, _⟩, ⟨_, _⟩ => Term.mono_mono _ _ t
  | .body _ _ _ t, _, ⟨rfl, _, _⟩, ⟨_, _, _⟩ => Term.mono_mono _ _ t
  | .hide, _, h, _ => h.elim
  | .absent, _, h, _ => h.elim

/-- A pair entry's term is the pair of its components' terms. -/
theorem toTerm_prod {Δ : Ctx} {A B : VarType} :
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

theorem proj_boxtm {Δ₀ : Ctx} {A : VarType} (a : Term σ Δ₀.push A) {d : ℕ}
    (hd : ModalSys.arr d = true) : SubE.projTm Δ₀ _ (.boxtm a) (.box d) =
      .tm (Δ₀.pushN d) A (Term.move (Δ₀.push_moves_pushN hd) a) := dif_pos hd

theorem proj_diatm {Δ₀ : Ctx} {A : VarType} (y : VarSymb) (hy : ∃ X, Δ₀.push.wit y = some X)
    (a : Term σ (Δ₀.push.openW y) A) {d : ℕ} (hd : ModalSys.arr d = true) :
    SubE.projTm Δ₀ _ (.diatm y hy a) (.dia d) = .body (y.move (dropMap Δ₀.focus d))
      ((Δ₀.pushN d).openW (y.move (dropMap Δ₀.focus d))) A
      (Term.move ((Δ₀.push_moves_pushN hd).openW y) a) := dif_pos hd

/-- A `□` entry's term is `boxtm` of its value's term, in `□`'s body. -/
theorem toTerm_box {Δ : Ctx} {A : VarType} :
    ∀ (e : SubE σ) (h : e.Fits Δ.layers Δ.focus (.VTypeBox A))
      (h' : (e.proj (.box 1)).Fits Δ.push.layers Δ.push.focus A),
      e.toTerm Δ _ h = .boxtm ((e.proj (.box 1)).toTerm Δ.push A h')
  | .ren _, _, _ => rfl
  | .tm Δ₀ _ t, ⟨rfl, hA⟩, h' => by
      cases t with
      | boxtm a =>
          have e₁ := proj_boxtm a ModalSys.arr_one
          have k : (SubE.tm (Δ₀.pushN 1) A (Term.move (Δ₀.push_moves_pushN ModalSys.arr_one) a) :
              SubE σ).Fits Δ.push.layers Δ.push.focus A := e₁ ▸ h'
          rw [toTerm_congr (e := (SubE.tm Δ₀ _ (Term.boxtm a)).proj (.box 1)) e₁ h' k,
            toTerm_tm _ k.2.le, Term.move_id _ (Ctx.Le.refl _) fun l _ => dropMap_one _ l,
            Term.mono_self]
          rfl
  | .body z Δ₀ _ t, ⟨rfl, hA, _⟩, h' => by
      cases t with
      | boxtm a =>
          have e₁ := proj_boxtm a ModalSys.arr_one
          have k : (SubE.tm (Δ₀.pushN 1) A (Term.move (Δ₀.push_moves_pushN ModalSys.arr_one) a) :
              SubE σ).Fits Δ.push.layers Δ.push.focus A := e₁ ▸ h'
          rw [toTerm_congr (e := (SubE.body z Δ₀ _ (Term.boxtm a)).proj (.box 1)) e₁ h' k,
            toTerm_tm _ k.2.le, Term.move_id _ (Ctx.Le.refl _) fun l _ => dropMap_one _ l,
            Term.mono_self]
          rfl
  | .hide, h, _ => h.elim
  | .absent, h, _ => h.elim

/-- A step out of the focus, moved along `□`-elimination's map. -/
theorem move_step_one {ρ : ℕ → ℕ} {f d : ℕ} (e : ∀ l, l ≤ f + 1 → ρ l = dropMap f d l)
    {w : VarSymb} (hw : w.layer = f) (s : ℕ → Step)
    (hs : ∀ k, (s k).move ρ f = s (ρ (f + k) - ρ f)) :
    (VarSymb.step w (s 1)).move ρ = .step w (s d) := by
  rw [VarSymb.move, hw, hs, e _ (Nat.le_refl _), e f (Nat.le_succ f), dropMap_succ,
    dropMap_le (Nat.le_refl f), Nat.add_sub_cancel_left,
    w.move_id fun l hl => (e l (by omega)).trans (dropMap_le (by omega))]

/-- ⭐**A `□` entry's value one layer up, moved, is its value along the arrow.** -/
theorem move_toTerm_box {Γ X : Ctx} {A : VarType} {d : ℕ} (hd : ModalSys.arr d = true)
    {ρ : ℕ → ℕ} (hX : Γ.push.Moves ρ X) (er : ∀ l, l ≤ Γ.focus + 1 → ρ l = dropMap Γ.focus d l) :
    ∀ (e : SubE σ) (_ : e.Fits Γ.layers Γ.focus (.VTypeBox A))
      (q : (e.proj (.box 1)).Fits Γ.push.layers Γ.push.focus A)
      (k : (e.proj (.box d)).Fits X.layers X.focus A),
      Term.move hX ((e.proj (.box 1)).toTerm Γ.push A q) = (e.proj (.box d)).toTerm X A k
  | .ren w, m, _, _ => (Term.move_eta A hX _ _).trans
      (Term.eta_congr A (move_step_one er m.1 .box fun _ => rfl) _ _)
  | .tm Δ₀ _ t, ⟨rfl, hA⟩, q, k => by
      cases t with
      | boxtm a =>
          have e₁ := proj_boxtm a ModalSys.arr_one
          have e₂ := proj_boxtm a hd
          have q' : (SubE.tm (Δ₀.pushN 1) A (Term.move (Δ₀.push_moves_pushN ModalSys.arr_one) a) :
              SubE σ).Fits Γ.push.layers Γ.push.focus A := e₁ ▸ q
          have k' : (SubE.tm (Δ₀.pushN d) A (Term.move (Δ₀.push_moves_pushN hd) a) :
              SubE σ).Fits X.layers X.focus A := e₂ ▸ k
          rw [toTerm_congr (e := (SubE.tm Δ₀ _ (Term.boxtm a)).proj (.box 1)) e₁ q q',
            toTerm_congr (e := (SubE.tm Δ₀ _ (Term.boxtm a)).proj (.box d)) e₂ k k',
            toTerm_tm _ q'.2.le, toTerm_tm _ k'.2.le]
          refine Term.move_square _ _ _ _ _ (fun l hl => ?_) a
          have hl' : l ≤ Γ.focus + 1 := hA.1 ▸ hl
          rw [dropMap_one, er l hl', hA.1]
  | .body z Δ₀ _ t, ⟨rfl, hA, _⟩, q, k => by
      cases t with
      | boxtm a =>
          have e₁ := proj_boxtm a ModalSys.arr_one
          have e₂ := proj_boxtm a hd
          have q' : (SubE.tm (Δ₀.pushN 1) A (Term.move (Δ₀.push_moves_pushN ModalSys.arr_one) a) :
              SubE σ).Fits Γ.push.layers Γ.push.focus A := e₁ ▸ q
          have k' : (SubE.tm (Δ₀.pushN d) A (Term.move (Δ₀.push_moves_pushN hd) a) :
              SubE σ).Fits X.layers X.focus A := e₂ ▸ k
          rw [toTerm_congr (e := (SubE.body z Δ₀ _ (Term.boxtm a)).proj (.box 1)) e₁ q q',
            toTerm_congr (e := (SubE.body z Δ₀ _ (Term.boxtm a)).proj (.box d)) e₂ k k',
            toTerm_tm _ q'.2.le, toTerm_tm _ k'.2.le]
          refine Term.move_square _ _ _ _ _ (fun l hl => ?_) a
          have hl' : l ≤ Γ.focus + 1 := hA.1 ▸ hl
          rw [dropMap_one, er l hl', hA.1]
  | .hide, h, _, _ => h.elim
  | .absent, h, _, _ => h.elim

end SubE

/-! ## Facts -/

/-- **A fact**: `≡` between two entries' terms at layer `j`, proved at the stack `L'`. -/
def EqFact (H : List (Hyp σ)) (L' : Stack) (j : ℕ) (U : VarType)
    (e₁ e₂ : SubE σ) : Type :=
  ∀ (hj : j < L'.length) (h₁ : e₁.Fits L' j U) (h₂ : e₂.Fits L' j U),
    Proof σ ⟨L', j, hj⟩ H (WFF.eqH U (e₁.toTerm ⟨L', j, hj⟩ U h₁) (e₂.toTerm ⟨L', j, hj⟩ U h₂))

namespace EqFact

variable {H : List (Hyp σ)} {L' : Stack} {j : ℕ} {e₁ e₂ : SubE σ}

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

/-- ⭐`□`'s values along an arrow: `□`-elimination. -/
def box {A : VarType} (F : EqFact H L' j (.VTypeBox A) e₁ e₂)
    (k₁ : e₁.Fits L' j (.VTypeBox A)) (k₂ : e₂.Fits L' j (.VTypeBox A)) (hb : L'.BndBelow 0)
    {d : ℕ} (hd : ModalSys.arr d = true) :
    EqFact H L' (j + d) A (e₁.proj (.box d)) (e₂.proj (.box d)) := fun hj h₁ h₂ =>
  have hj' : j < L'.length := Nat.lt_of_le_of_lt (Nat.le_add_right j d) hj
  have hp : j + 1 < (Ctx.push ⟨L', j, hj'⟩).layers.length := (Ctx.push ⟨L', j, hj'⟩).wf
  have q₁ : (e₁.proj (.box 1)).Fits (Ctx.push ⟨L', j, hj'⟩).layers (j + 1) A :=
    (k₁.mono (Stack.leTo_push le_rfl hj')).proj_box ModalSys.arr_one hp
  have q₂ : (e₂.proj (.box 1)).Fits (Ctx.push ⟨L', j, hj'⟩).layers (j + 1) A :=
    (k₂.mono (Stack.leTo_push le_rfl hj')).proj_box ModalSys.arr_one hp
  have p := F hj' k₁ k₂
  have p' := Proof.cast (by rw [SubE.toTerm_box e₁ k₁ q₁, SubE.toTerm_box e₂ k₂ q₂]; rfl) p
  Proof.cast (by
      rw [WFF.eqH_move]
      exact congrArg₂ (WFF.eqH A)
        (SubE.move_toTerm_box hd _ (fun _ _ => rfl) e₁ k₁ q₁ h₁)
        (SubE.move_toTerm_box hd _ (fun _ _ => rfl) e₂ k₂ q₂ h₂))
    (Proof.box_elim (Γ := ⟨L', j, hj'⟩) hd hj hb p')

end EqFact

/-! ## Related entries -/

/-- ⭐**Related entries** at layer `j`: equal, or with their `≡` in `E`, recorded on the layers up
    to `j`. -/
inductive EntRel (E : List (Hyp σ)) (L' : Stack) (j : ℕ) (U : VarType)
    (e₁ e₂ : SubE σ) : Type where
  | refl (he : e₁ = e₂)
  | fact (i : ℕ) (X : Ctx) (hf : X.focus = j) (hX : X.layers.Le (L'.take (j + 1)))
      (h₁ : e₁.Fits X.layers X.focus U) (h₂ : e₂.Fits X.layers X.focus U)
      (hi : E[i]? = some ⟨X, WFF.eqH U (e₁.toTerm X U h₁) (e₂.toTerm X U h₂)⟩)

namespace EntRel

variable {E : List (Hyp σ)} {L' : Stack} {j : ℕ} {U : VarType}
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
structure SubstRel (E : List (Hyp σ)) (L' : Stack) (θ₁ θ₂ : Subst σ)
    (L : Stack) : Type where
  decl : ∀ r U, L.decl r = some U → EntRel E L' r.layer U (θ₁.root r) (θ₂.root r)
  wroot : ∀ r X, L.wit (.root r) = some X → θ₁.root r = θ₂.root r
  opened : ∀ y X, L.isOpened y.layer y = true → L.wit y = some X →
    EntRel E L' y.layer X (θ₁.at y) (θ₂.at y)

/-! ## Facts at every address -/

/-- ⭐**A fact at every address of the source**: by `∧`-elimination for components and
    `□`-elimination for `□`'s values, down to a root or an opened witness. -/
def addrFact {E H : List (Hyp σ)} {L' : Stack} {θ₁ θ₂ : Subst σ} {L : Stack}
    (hθ₁ : θ₁.Ok L L') (hθ₂ : θ₂.Ok L L') (hb : L'.BndBelow 0)
    (R : SubstRel E L' θ₁ θ₂ L) (S : Supply E L' H) :
    (v : VarSymb) → (U : VarType) → L.ref v = some U →
      EqFact H L' v.layer U (θ₁.at v) (θ₂.at v)
  | .root r, U, hv =>
      if hd : L.decl r = some U then (R.decl r U hd).toFact S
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
          have F := addrFact hθ₁ hθ₂ hb R S w U' hU
          have hf₁ := (hθ₁.fits w).1 U' hU
          have hf₂ := (hθ₂.fits w).1 U' hU
          cases s with
          | fst =>
              cases U' with
              | VTypeProd A B =>
                  cases hs
                  exact F.fst hf₁ hf₂
              | _ => exact False.elim (by cases hs)
          | snd =>
              cases U' with
              | VTypeProd A B =>
                  cases hs
                  exact F.snd hf₁ hf₂
              | _ => exact False.elim (by cases hs)
          | box k =>
              have hk : ModalSys.arr k = true := by
                rcases VarType.step_cases hs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨d, h, hd, _⟩ | ⟨d, h, _⟩
                · cases h
                · cases h
                · cases h
                  exact hd
                · cases h
              cases U' with
              | VTypeBox A =>
                  obtain rfl : A = U := Option.some.inj ((VarType.step_box hk A).symm.trans hs)
                  exact F.box hf₁ hf₂ hb hk
              | _ => exact False.elim (by cases hs)
          | dia k =>
              cases U' with
              | VTypeDia A =>
                  exact EntRel.toFact S <| R.opened (.step w (.dia k)) U (by
                      obtain ⟨U'', hU'', -, -, ho⟩ := hst
                      rw [hU] at hU''
                      cases hU''
                      rw [VarSymb.layer_step]
                      exact ho A rfl rfl)
                    (Stack.wit_step_iff.mpr ⟨rfl, hst.elim fun _ h => h.2.2.1, A, hU, hs⟩)
              | _ => exact False.elim (by cases hs)

end V13
