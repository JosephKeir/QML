import QML.QML_v13_Proof

/-!
# QML v13 — derived rules

* `Proof.cast`, `Proof.addHyps`, `Proof.hyp`, `Proof.weakTo`: the structural rules;
* `Tree.newBr`: a fresh branch at any position, and `Proof.box_fresh`, `□`-introduction there;
* ⭐`Proof.cutAt`: a formula proved at another place of the tree, used here.  By excluded middle and
  the global `⊥`: no rule is needed;
* ⭐`Proof.reroute`: a formula that does not look back holds at one visit just when it does at
  another;
* `Proof.eqH_refl`: reflexivity of `≡`.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- A proof of every member of `E`, at its own place in the tree of `Γ`. -/
def Supply (E : List (Hyp σ)) (Γ : Ctx) (H : List (Hyp σ)) : Type :=
  ∀ (i : ℕ) (x : Hyp σ), E[i]? = some x → ∀ hx : x.1.In Γ,
    Proof σ (x.1.on Γ hx) H (x.2.wk (Ctx.inc_on hx))

/-! ## Structural rules -/

/-- Change a conclusion along an equation. -/
def Proof.cast {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : φ = ψ) (p : Proof σ Γ H φ) :
    Proof σ Γ H ψ := h ▸ p

/-- ⭐**More hypotheses**: a proof uses its hypotheses only through membership. -/
def Proof.addHyps : {Γ : Ctx} → {H H' : List (Hyp σ)} → {φ : WFF σ Γ} → Proof σ Γ H φ →
    (∀ x ∈ H, x ∈ H') → Proof σ Γ H' φ
  | _, _, _, _, .ax hm h, hs => .ax (hs _ hm) h
  | _, _, _, _, .use h hin S p, hs => .use h hin (fun i x hi hx => Proof.addHyps (S i x hi hx) hs) p
  | _, _, _, _, .top_intro, _ => .top_intro
  | _, _, _, _, .bot_elim hL φ p, hs => .bot_elim hL φ (Proof.addHyps p hs)
  | _, _, _, _, .and_intro p q, hs => .and_intro (Proof.addHyps p hs) (Proof.addHyps q hs)
  | _, _, _, _, .and_elim1 p, hs => .and_elim1 (Proof.addHyps p hs)
  | _, _, _, _, .and_elim2 p, hs => .and_elim2 (Proof.addHyps p hs)
  | _, _, _, _, .or_intro1 ψ p, hs => .or_intro1 ψ (Proof.addHyps p hs)
  | _, _, _, _, .or_intro2 φ p, hs => .or_intro2 φ (Proof.addHyps p hs)
  | _, _, _, _, .or_elim p q r, hs =>
      .or_elim (Proof.addHyps p hs) (Proof.addHyps q (List.cons_subset_cons _ hs))
        (Proof.addHyps r (List.cons_subset_cons _ hs))
  | _, _, _, _, .imp_intro p, hs => .imp_intro (Proof.addHyps p (List.cons_subset_cons _ hs))
  | _, _, _, _, .imp_elim p q, hs => .imp_elim (Proof.addHyps p hs) (Proof.addHyps q hs)
  | _, _, _, _, .lem φ, _ => .lem φ
  | _, _, _, _, .all_introAt p, hs => .all_introAt (Proof.addHyps p hs)
  | _, _, _, _, .all_elimAt t p, hs => .all_elimAt t (Proof.addHyps p hs)
  | _, _, _, _, .ex_introAt t p, hs => .ex_introAt t (Proof.addHyps p hs)
  | _, _, _, _, .ex_elimAt p q, hs =>
      .ex_elimAt (Proof.addHyps p hs) (Proof.addHyps q (List.cons_subset_cons _ hs))
  | _, _, _, _, .eq_intro t, _ => .eq_intro t
  | _, _, _, _, .eq_elim s t p q, hs => .eq_elim s t (Proof.addHyps p hs) (Proof.addHyps q hs)
  | _, _, _, _, .box_intro p, hs => .box_intro (Proof.addHyps p hs)
  | _, _, _, _, .box_elim ha p, hs => .box_elim ha (Proof.addHyps p hs)
  | _, _, _, _, .up_intro hh p, hs => .up_intro hh (Proof.addHyps p hs)
  | _, _, _, _, .up_elim hh p, hs => .up_elim hh (Proof.addHyps p hs)
  | _, _, _, _, .optx_intro hy ho p, hs => .optx_intro hy ho (Proof.addHyps p hs)
  | _, _, _, _, .optx_elim p q, hs =>
      .optx_elim (Proof.addHyps p hs) (Proof.addHyps q (List.cons_subset_cons _ hs))
  | _, _, _, _, .D_open hD hp p, hs => .D_open hD hp (Proof.addHyps p hs)
  | _, _, _, _, .cover c hq n p, hs =>
      .cover c hq n (Proof.addHyps p (List.cons_subset_cons _ hs))

namespace Proof

variable {Γ : Ctx} {H : List (Hyp σ)}

/-- A hypothesis at the current context. -/
def hyp {φ : WFF σ Γ} (hm : ⟨Γ, φ⟩ ∈ H) : Proof σ Γ H φ :=
  cast (WFF.wk_self _ _) (.ax hm (Ctx.Inc.refl Γ))

def lift {φ : WFF σ Γ} {x : Hyp σ} (p : Proof σ Γ H φ) : Proof σ Γ (x :: H) φ :=
  p.addHyps fun _ h => List.mem_cons_of_mem _ h

/-- The hypotheses themselves. -/
def supply {E : List (Hyp σ)} (hs : ∀ x ∈ E, x ∈ H) : Supply E Γ H := fun _ _ hi hx =>
  .ax (hs _ (List.mem_of_getElem? hi)) (Ctx.inc_on hx)

/-- ⭐**Weakening** by a larger context. -/
def weakTo {Γ' : Ctx} (h : Γ.Le Γ') (hin : HypsIn H Γ) {φ : WFF σ Γ} (p : Proof σ Γ H φ) :
    Proof σ Γ' H (φ.mono h) := cast (WFF.wk_le h φ) (.use h.inc hin (supply fun _ h => h) p)

/-- A theorem, in any larger context. -/
def thm {Γ' : Ctx} (h : Γ.Inc Γ') {φ : WFF σ Γ} (p : Proof σ Γ [] φ) : Proof σ Γ' H (φ.wk h) :=
  .use h (fun _ h => by cases h) (fun _ _ hi => by cases hi) p

/-- A theorem at the same context. -/
def thm' {φ : WFF σ Γ} (p : Proof σ Γ [] φ) : Proof σ Γ H φ := p.addHyps fun _ h => by cases h

/-- Anything from `⊥`. -/
def exfalso {φ : WFF σ Γ} (p : Proof σ Γ H .bot) : Proof σ Γ H φ := .bot_elim rfl φ p

/-- Reductio. -/
def raa {φ : WFF σ Γ} (p : Proof σ Γ (⟨Γ, φ.neg⟩ :: H) .bot) : Proof σ Γ H φ :=
  .or_elim (.lem φ) (hyp List.mem_cons_self) (exfalso p)

/-- ⭐**Cut across the tree**: `ψ`, at another place, used here. -/
def cutAt {Δ : Ctx} (hL : Δ.tree = Γ.tree) {ψ : WFF σ Δ} {φ : WFF σ Γ} (p : Proof σ Δ H ψ)
    (q : Proof σ Γ (⟨Δ, ψ⟩ :: H) φ) : Proof σ Γ H φ :=
  raa (.bot_elim hL .bot (.imp_elim (.imp_intro (.bot_elim (Γ := Δ) (Γ' := Γ) hL.symm .bot
    (.imp_elim (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (q.addHyps fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))) p.lift))

/-- ⭐**Another visit**: a formula that holds at a longer route, and lives at a shorter one, holds at
    the shorter one. -/
def reroute {Δ : Ctx} (h : Γ.Le Δ) (hL : Δ.tree = Γ.tree) {φ : WFF σ Γ}
    (p : Proof σ Δ H (φ.mono h)) : Proof σ Γ H φ :=
  raa (.bot_elim hL .bot (.imp_elim (cast (WFF.wk_le h φ.neg)
    (.ax (ψ := φ.neg) List.mem_cons_self h.inc)) p.lift))

end Proof

namespace Proof

variable {Γ : Ctx} {H : List (Hyp σ)}

/-- ⭐**Reflexivity of `≡`.** -/
def eqH_refl : (T : VarType) → {Γ : Ctx} → {H : List (Hyp σ)} → (t : Term σ Γ.toView T) →
    Proof σ Γ H (WFF.eqH T t t)
  | .Var, _, _, t => .eq_intro t
  | .VTypeOne, _, _, _ => .top_intro
  | .VTypeProd A B, _, _, .pair t₁ t₂ => .and_intro (eqH_refl A t₁) (eqH_refl B t₂)
  | .VTypeBox A, _, _, .boxtm t => .box_intro (eqH_refl A _)
  | .VTypeDia A, Γ, H, .diatm y hy t => by
      refine .box_intro (.imp_intro ?_)
      have ho := Γ.push.opened_openW y (View.Poss.witF hy)
      refine .or_elim (hyp List.mem_cons_self) ?_ ?_ <;>
        refine .optx_elim (hyp List.mem_cons_self) (.optx_intro _ ho (.optx_intro _ ?_ (cast ?_
          (eqH_refl A (Term.mono (Γ.toView.thaw.openW y _ (View.Poss.witF hy)) t)))))
      all_goals first | exact ho | simp only [WFF.eqH_mono, Term.mono_mono]

end Proof

end V13
