import QML.QML_v13_EqHSubst

/-!
# QML v13 — cut, for hypotheses at any layer

A hypothesis carries its own context, which may be smaller than the judgment's and focused at any
layer.  `Proves.cut`: what follows from hypotheses that are themselves provable is provable.  The
only rule that could stand in the way is `weak`, whose premise may use only hypotheses of the
smaller stack: there the hypotheses are carried to the top of that stack as formulas
(`Proof.localise`).

Metatheory of completeness, so classical: `Proves` is the existence of a proof.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- There is a proof. -/
abbrev Proves (Γ : Ctx) (H : List (Hyp σ)) (φ : WFF σ Γ 0) : Prop :=
  Nonempty (Proof σ Γ H φ)

/-- Every hypothesis of `H` is provable from `H'`, at its own layer of the stack `L`. -/
def Supplied (H : List (Hyp σ)) (L : Stack) (H' : List (Hyp σ)) : Prop :=
  ∀ x ∈ H, ∃ hx : x.1.layers.Le L,
    Proves ⟨L, x.1.focus, Nat.lt_of_lt_of_le x.1.wf hx.length⟩ H' (x.grow hx)

namespace Supplied

variable {H H' : List (Hyp σ)} {L : Stack}

theorem mono (S : Supplied H L H') {L' : Stack} (hle : L.Le L') (hin : HypsIn H' L) :
    Supplied H L' H' := fun x hx => by
  obtain ⟨h, ⟨p⟩⟩ := S x hx
  refine ⟨h.trans hle, ⟨Proof.cast ?_ (Proof.weakTo (Ctx.leAt _ _ rfl hle) hin p)⟩⟩
  exact WFF.mono_mono x.2 (x.le_grow h) (Ctx.leAt _ _ rfl hle)

theorem sub (S : Supplied H L H') {H₂ : List (Hyp σ)} (hs : ∀ x ∈ H', x ∈ H₂) :
    Supplied H L H₂ := fun x hx => by
  obtain ⟨h, ⟨p⟩⟩ := S x hx
  exact ⟨h, ⟨Proof.addHyps p hs⟩⟩

/-- A hypothesis taken over. -/
theorem of_mem {x : Hyp σ} (hx : x ∈ H') (h : x.1.layers.Le L) :
    Proves ⟨L, x.1.focus, Nat.lt_of_lt_of_le x.1.wf h.length⟩ H' (x.grow h) :=
  ⟨.ax hx (x.le_grow h)⟩

/-- Both lists grown by the same hypothesis. -/
theorem cons (S : Supplied H L H') {x : Hyp σ} (h : x.1.layers.Le L) :
    Supplied (x :: H) L (x :: H') := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨h, of_mem List.mem_cons_self h⟩
  · exact (S.sub fun _ h => List.mem_cons_of_mem _ h) y hy

theorem refl (hin : HypsIn H L) : Supplied H L H := fun x hx => ⟨hin x hx, of_mem hx (hin x hx)⟩

/-- As data, by choice. -/
noncomputable def toSupply (S : Supplied H L H') : Supply H L H' := fun _ x hi _ =>
  Classical.choice (S x (List.mem_of_getElem? hi)).2

end Supplied

/-- A context focused at the top of its stack. -/
abbrev Ctx.topOf (Γ : Ctx) : Ctx := ⟨Γ.layers, Γ.layers.length - 1, by have := Γ.wf; omega⟩

/-- ⭐**Cut**: what follows from provable hypotheses is provable. -/
theorem Proof.cutAll {Γ : Ctx} {H : List (Hyp σ)} {χ : WFF σ Γ 0}
    (p : Proof σ Γ H χ) : ∀ {H' : List (Hyp σ)}, HypsIn H' Γ.layers → Supplied H Γ.layers H' →
      Proves Γ H' χ := by
  induction p with
  | @ax Γ Γ' H ψ hm h =>
      intro H' _ S
      obtain ⟨hx, ⟨p⟩⟩ := S _ hm
      exact ⟨Proof.cast (WFF.mono_mono ψ _ _) (Proof.refocus (hk := Γ.wf) h.focus p)⟩
  | top_intro => exact fun _ _ => ⟨.top_intro⟩
  | @bot_elim Γ Γ' H hl φ _ ih =>
      intro H' hin S
      obtain ⟨q⟩ := ih (hl ▸ hin) (hl ▸ S)
      exact ⟨.bot_elim hl φ q⟩
  | and_intro _ _ ih₁ ih₂ =>
      intro H' hin S
      obtain ⟨q₁⟩ := ih₁ hin S
      obtain ⟨q₂⟩ := ih₂ hin S
      exact ⟨.and_intro q₁ q₂⟩
  | and_elim1 _ ih => exact fun hin S => (ih hin S).map .and_elim1
  | and_elim2 _ ih => exact fun hin S => (ih hin S).map .and_elim2
  | or_intro1 ψ _ ih => exact fun hin S => (ih hin S).map (.or_intro1 ψ)
  | or_intro2 φ _ ih => exact fun hin S => (ih hin S).map (.or_intro2 φ)
  | or_elim _ _ _ ih₁ ih₂ ih₃ =>
      intro H' hin S
      obtain ⟨q₁⟩ := ih₁ hin S
      obtain ⟨q₂⟩ := ih₂ (hin.cons (Stack.Le.refl _)) (S.cons (Stack.Le.refl _))
      obtain ⟨q₃⟩ := ih₃ (hin.cons (Stack.Le.refl _)) (S.cons (Stack.Le.refl _))
      exact ⟨.or_elim q₁ q₂ q₃⟩
  | imp_intro _ ih =>
      exact fun hin S => (ih (hin.cons (Stack.Le.refl _)) (S.cons (Stack.Le.refl _))).map .imp_intro
  | imp_elim _ _ ih₁ ih₂ =>
      intro H' hin S
      obtain ⟨q₁⟩ := ih₁ hin S
      obtain ⟨q₂⟩ := ih₂ hin S
      exact ⟨.imp_elim q₁ q₂⟩
  | lem φ => exact fun _ _ => ⟨.lem φ⟩
  | @all_intro Γ H hw T φ _ ih =>
      intro H' hin S
      have hle := (Γ.le_addEntry (.decl T)).layers
      exact (ih (hin.mono hle) (S.mono hle hin)).map (.all_intro hw)
  | all_elim hw t _ ih => exact fun hin S => (ih hin S).map (.all_elim hw t)
  | ex_intro hw t _ ih => exact fun hin S => (ih hin S).map (.ex_intro hw t)
  | @ex_elim Γ H hw T φ χ _ _ ih₁ ih₂ =>
      intro H' hin S
      have hle := (Γ.le_addEntry (.decl T)).layers
      obtain ⟨q₁⟩ := ih₁ hin S
      obtain ⟨q₂⟩ := ih₂ ((hin.mono hle).cons (Stack.Le.refl _))
        ((S.mono hle hin).cons (Stack.Le.refl _))
      exact ⟨.ex_elim hw q₁ q₂⟩
  | eq_intro t => exact fun _ _ => ⟨.eq_intro t⟩
  | eq_elim hw s t _ _ ih₁ ih₂ =>
      intro H' hin S
      obtain ⟨q₁⟩ := ih₁ hin S
      obtain ⟨q₂⟩ := ih₂ hin S
      exact ⟨.eq_elim hw s t q₁ q₂⟩
  | @box_intro Γ H htop φ _ ih =>
      intro H' hin S
      have hle : Γ.layers.Le Γ.push.layers := by
        have e : Γ.layers = Γ.layers.take (Γ.focus + 1) := by rw [htop, List.take_length]
        rw [Ctx.push_layers]
        conv => lhs; rw [e]
        exact Stack.Le.of_prefix (List.prefix_append _ _)
      exact (ih (hin.mono hle) (S.mono hle hin)).map (.box_intro htop)
  | box_elim hd h hs _ ih => exact fun hin S => (ih hin S).map (.box_elim hd h hs)
  | up_intro hh _ ih => exact fun hin S => (ih hin S).map (.up_intro hh)
  | up_elim hh _ ih => exact fun hin S => (ih hin S).map (.up_elim hh)
  | optx_intro hy ho _ ih => exact fun hin S => (ih hin S).map (.optx_intro hy ho)
  | @optx_elim Γ H y hy φ χ _ _ ih₁ ih₂ =>
      intro H' hin S
      have hle := (Γ.le_openW y).layers
      obtain ⟨q₁⟩ := ih₁ hin S
      obtain ⟨q₂⟩ := ih₂ ((hin.mono hle).cons (Stack.Le.refl _))
        ((S.mono hle hin).cons (Stack.Le.refl _))
      exact ⟨.optx_elim q₁ q₂⟩
  | @weak Γ₁ Γ H H₁ h hsub hin₁ φ _ ih =>
      intro H' hin S
      have hb : HypsBelow H₁ Γ₁.topOf := fun x hx => ⟨hin₁ x hx, by
        have := x.1.wf
        have := (hin₁ x hx).length
        change x.1.focus ≤ Γ₁.layers.length - 1
        omega⟩
      obtain ⟨q⟩ := ih (Hyp.carryAll_in hb) fun x hx => by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
        exact ⟨hin₁ x hx, ⟨Proof.uncarry (Γ := Γ₁.topOf) (hb x hx)
          (Proof.hyp (Hyp.mem_carryAll hb hi (hb x hx)))⟩⟩
      obtain ⟨L₁, j, hj₁⟩ := Γ₁
      obtain ⟨L, k, hk⟩ := Γ
      obtain ⟨e, hL⟩ := h
      dsimp only at e hL
      subst e
      have hl := hL.length
      have ht : L₁.length - 1 < L.length := by omega
      have he : j + (L₁.length - 1 - j) = L₁.length - 1 := by omega
      have S' : Supplied H₁ L H' := fun x hx => S x (hsub x hx)
      have r := Proof.localise (Γ₀ := ⟨L₁, L₁.length - 1, by omega⟩) (Γ := ⟨L, _, ht⟩) ⟨rfl, hL⟩
        H₁ hb S'.toSupply (Proof.raise_intro _ he q)
      exact ⟨Proof.raise_elim _ he (Proof.cast (WFF.raise_mono _ hj₁ _ hk ht he hL φ) r)⟩
  | @D_open Γ H hD χ _ ih =>
      intro H' hin S
      have hle := Γ.le_extendTop.layers
      exact (ih (hin.mono hle) (S.mono hle hin)).map (.D_open hD)
  | @cover Γ H hw d T U c h n χ _ ih =>
      intro H' hin S
      have hle := (Γ.le_addEntry (.decl T)).layers
      exact (ih ((hin.mono hle).cons (Stack.Le.refl _))
        ((S.mono hle hin).cons (Stack.Le.refl _))).map (.cover hw c h n)

end V13
