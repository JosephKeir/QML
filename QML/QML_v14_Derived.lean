import QML.QML_v14_MoveLaws

/-!
# QML v14 — derived rules

As V13's `QML_v13_Derived`, without the walk (no `reroute`: a formula lives at one place).

* `Proof.Raw.cast`, `Proof.Raw.addHyps`, `Proof.Raw.hyp`, `Proof.Raw.lift`, `Proof.Raw.thm`: the
  structural rules;
* ⭐`Proof.Raw.cutAt`: a formula proved at another place of the tree, used here.  By excluded middle
  and
  the global `⊥`: no rule is needed.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- A proof of every member of `E`, at its own place in the tree of `Γ`. -/
def Supply (E : List (Hyp σ)) (Γ : Ctx) (H : List (Hyp σ)) : Type :=
  ∀ (i : ℕ) (x : Hyp σ), E[i]? = some x → ∀ hx : x.1.In Γ,
    Proof.Raw σ (x.1.on Γ hx) H (x.2.wk (Ctx.inc_on hx))

/-! ## Structural rules -/

/-- Change a conclusion along an equation. -/
def Proof.Raw.cast {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : φ = ψ) (p : Proof.Raw σ Γ H φ)
    :
    Proof.Raw σ Γ H ψ := h ▸ p

/-- ⭐**More hypotheses**: a proof uses its hypotheses only through membership. -/
def Proof.Raw.addHyps : {Γ : Ctx} → {H H' : List (Hyp σ)} → {φ : WFF σ Γ} → Proof.Raw σ Γ H φ →
    (∀ x ∈ H, x ∈ H') → Proof.Raw σ Γ H' φ
  | _, _, _, _, .ax hm h, hs => .ax (hs _ hm) h
  | _, _, _, _, .use h hin S p, hs => .use h hin
      (fun i x hi hx => Proof.Raw.addHyps (S i x hi hx) hs) p
  | _, _, _, _, .top_intro, _ => .top_intro
  | _, _, _, _, .bot_elim hL φ p, hs => .bot_elim hL φ (Proof.Raw.addHyps p hs)
  | _, _, _, _, .and_intro p q, hs => .and_intro (Proof.Raw.addHyps p hs) (Proof.Raw.addHyps q hs)
  | _, _, _, _, .and_elim1 p, hs => .and_elim1 (Proof.Raw.addHyps p hs)
  | _, _, _, _, .and_elim2 p, hs => .and_elim2 (Proof.Raw.addHyps p hs)
  | _, _, _, _, .or_intro1 ψ p, hs => .or_intro1 ψ (Proof.Raw.addHyps p hs)
  | _, _, _, _, .or_intro2 φ p, hs => .or_intro2 φ (Proof.Raw.addHyps p hs)
  | _, _, _, _, .or_elim p q r, hs =>
      .or_elim (Proof.Raw.addHyps p hs) (Proof.Raw.addHyps q (List.cons_subset_cons _ hs))
        (Proof.Raw.addHyps r (List.cons_subset_cons _ hs))
  | _, _, _, _, .imp_intro p, hs => .imp_intro (Proof.Raw.addHyps p (List.cons_subset_cons _ hs))
  | _, _, _, _, .imp_elim p q, hs => .imp_elim (Proof.Raw.addHyps p hs) (Proof.Raw.addHyps q hs)
  | _, _, _, _, .lem φ, _ => .lem φ
  | _, _, _, _, .all_intro p, hs => .all_intro (Proof.Raw.addHyps p hs)
  | _, _, _, _, .all_elim t p, hs => .all_elim t (Proof.Raw.addHyps p hs)
  | _, _, _, _, .ex_intro t p, hs => .ex_intro t (Proof.Raw.addHyps p hs)
  | _, _, _, _, .ex_elim p q, hs =>
      .ex_elim (Proof.Raw.addHyps p hs) (Proof.Raw.addHyps q (List.cons_subset_cons _ hs))
  | _, _, _, _, .eq_intro t, _ => .eq_intro t
  | _, _, _, _, .eq_elim s t p q, hs => .eq_elim s t (Proof.Raw.addHyps p hs)
      (Proof.Raw.addHyps q hs)
  | _, _, _, _, .nu_intro p, hs => .nu_intro (Proof.Raw.addHyps p hs)
  | _, _, _, _, .nu_elim ha p, hs => .nu_elim ha (Proof.Raw.addHyps p hs)
  | _, _, _, _, .goto_intro p, hs => .goto_intro (Proof.Raw.addHyps p hs)
  | _, _, _, _, .goto_elim p, hs => .goto_elim (Proof.Raw.addHyps p hs)
  | _, _, _, _, .opn_intro ho p, hs => .opn_intro ho (Proof.Raw.addHyps p hs)
  | _, _, _, _, .opn_elim p q, hs =>
      .opn_elim (Proof.Raw.addHyps p hs) (Proof.Raw.addHyps q (List.cons_subset_cons _ hs))
  | _, _, _, _, .D_open hD hm p, hs => .D_open hD hm (Proof.Raw.addHyps p hs)
  | _, _, _, _, .law hL p, hs => .law hL (Proof.Raw.addHyps p hs)

namespace Proof.Raw

variable {Γ : Ctx} {H : List (Hyp σ)}

/-- A hypothesis at the current context. -/
def hyp {φ : WFF σ Γ} (hm : ⟨Γ, φ⟩ ∈ H) : Proof.Raw σ Γ H φ :=
  cast (WFF.wk_self _ _) (.ax hm (Ctx.Inc.refl Γ))

def lift {φ : WFF σ Γ} {x : Hyp σ} (p : Proof.Raw σ Γ H φ) : Proof.Raw σ Γ (x :: H) φ :=
  p.addHyps fun _ h => List.mem_cons_of_mem _ h

/-- The hypotheses themselves. -/
def supply {E : List (Hyp σ)} (hs : ∀ x ∈ E, x ∈ H) : Supply E Γ H := fun _ _ hi hx =>
  .ax (hs _ (List.mem_of_getElem? hi)) (Ctx.inc_on hx)

/-- ⭐**Weakening** into a larger context, the hypotheses kept. -/
def weakTo {Γ' : Ctx} (h : Γ.Inc Γ') (hin : HypsIn H Γ) {φ : WFF σ Γ} (p : Proof.Raw σ Γ H φ) :
    Proof.Raw σ Γ' H (φ.wk h) := .use h hin (supply fun _ h => h) p

/-- A theorem, in any larger context. -/
def thm {Γ' : Ctx} (h : Γ.Inc Γ') {φ : WFF σ Γ} (p : Proof.Raw σ Γ [] φ) : Proof.Raw σ Γ' H
    (φ.wk h) :=
  .use h (fun _ h => by cases h) (fun _ _ hi => by cases hi) p

/-- A theorem at the same context. -/
def thm' {φ : WFF σ Γ} (p : Proof.Raw σ Γ [] φ) : Proof.Raw σ Γ H φ := p.addHyps fun _ h => by cases
    h

/-- Anything from `⊥`. -/
def exfalso {φ : WFF σ Γ} (p : Proof.Raw σ Γ H .bot) : Proof.Raw σ Γ H φ := .bot_elim rfl φ p

/-- Reductio. -/
def raa {φ : WFF σ Γ} (p : Proof.Raw σ Γ (⟨Γ, φ.neg⟩ :: H) .bot) : Proof.Raw σ Γ H φ :=
  .or_elim (.lem φ) (hyp List.mem_cons_self) (exfalso p)

/-- ⭐**Cut across the tree**: `ψ`, at another place, used here. -/
def cutAt {Δ : Ctx} (hL : Δ.tree = Γ.tree) {ψ : WFF σ Δ} {φ : WFF σ Γ} (p : Proof.Raw σ Δ H ψ)
    (q : Proof.Raw σ Γ (⟨Δ, ψ⟩ :: H) φ) : Proof.Raw σ Γ H φ :=
  raa (.bot_elim hL .bot (.imp_elim (.imp_intro (.bot_elim (Γ := Δ) (Γ' := Γ) hL.symm .bot
    (.imp_elim (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (q.addHyps fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))) p.lift))

end Proof.Raw

end V14
