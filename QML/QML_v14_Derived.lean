import QML.QML_v14_MoveLaws

/-!
# QML v14 — derived rules

As V13's `QML_v13_Derived`, without the walk (no `reroute`: a formula lives at one place), over
the one proof type (`Pf`, hypotheses at places of the board).

* `Pf.hyp`, `Pf.lift`, `Pf.thm'`, `Proof.thm`, `Pf.supply`, `Pf.weakTo`: the structural rules
  (`Pf.cast`, `Pf.addHyps`, `Proof.hyp`, `Proof.wk` are in `QML_v14_Proof`);
* `Pf.exfalso`, `Pf.raa`;
* ⭐`Pf.cutAt`: a formula proved at another place of the board, used here.  By excluded middle and
  the global `⊥`: no rule is needed.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- ⭐**A supply for `use`**: a proof of every member of `E`, at its own place in the larger
    context `Γ'`. -/
def Pf.Supply {B : Board} {p : Pos} {hp : B.tree.Has p} {Γ' : Ctx} (h : (B.at p hp).Inc Γ')
    (E : List (HypOn σ B)) (H : List (HypOn σ Γ'.board)) : Type :=
  ∀ (i : ℕ) (x : HypOn σ B), E[i]? = some x →
    Pf σ Γ'.board x.pos (h.tree.sk.has _ x.has) H (x.fml.wk (Ctx.Inc.at h x.pos x.has))

namespace Pf

variable {B : Board} {p : Pos} {hp : B.tree.Has p} {H : List (HypOn σ B)}

/-- A hypothesis at the place. -/
def hyp {φ : WFF σ (B.at p hp)} (hm : (⟨p, hp, φ⟩ : HypOn σ B) ∈ H) : Pf σ B p hp H φ :=
  .ax hm

/-- One more hypothesis. -/
def lift {φ : WFF σ (B.at p hp)} {x : HypOn σ B} (q : Pf σ B p hp H φ) :
    Pf σ B p hp (x :: H) φ :=
  q.addHyps fun _ h => List.mem_cons_of_mem _ h

/-- A theorem, from any hypotheses. -/
def thm' {φ : WFF σ (B.at p hp)} (q : Pf σ B p hp [] φ) : Pf σ B p hp H φ :=
  q.addHyps fun _ h => by cases h

/-- The hypotheses themselves, carried into the larger context. -/
def supply {Γ' : Ctx} (h : (B.at p hp).Inc Γ') {E : List (HypOn σ B)}
    {H' : List (HypOn σ Γ'.board)} (hs : ∀ x ∈ E, x.wk h ∈ H') : Supply h E H' :=
  fun _ x hx => .ax (x := x.wk h) (hs x (List.mem_of_getElem? hx))

/-- ⭐**Weakening** into a larger context, the hypotheses carried along. -/
def weakTo {Γ' : Ctx} (h : (B.at p hp).Inc Γ') {φ : WFF σ (B.at p hp)} (q : Pf σ B p hp H φ) :
    Pf σ Γ'.board Γ'.focus Γ'.here (H.map (HypOn.wk h)) (φ.wk h) :=
  .use h (supply h fun _ hx => List.mem_map_of_mem hx) q

/-- Anything from `⊥`. -/
def exfalso {φ : WFF σ (B.at p hp)} (q : Pf σ B p hp H .bot) : Pf σ B p hp H φ :=
  .bot_elim hp φ q

/-- Reductio. -/
def raa {φ : WFF σ (B.at p hp)} (q : Pf σ B p hp (⟨p, hp, φ.neg⟩ :: H) .bot) :
    Pf σ B p hp H φ :=
  .or_elim (.lem φ) (hyp List.mem_cons_self) (exfalso q)

/-- ⭐**Cut across the board**: `ψ`, at another place, used here. -/
def cutAt {q : Pos} {hq : B.tree.Has q} {ψ : WFF σ (B.at q hq)} {φ : WFF σ (B.at p hp)}
    (r : Pf σ B q hq H ψ) (s : Pf σ B p hp (⟨q, hq, ψ⟩ :: H) φ) : Pf σ B p hp H φ :=
  raa (.bot_elim hq .bot (.imp_elim (.imp_intro (.bot_elim hp .bot
    (.imp_elim (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (s.addHyps fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))) r.lift))

end Pf

/-- A theorem, in any larger context. -/
def Proof.thm {Γ Γ' : Ctx} {H : List (HypAt σ Γ')} (h : Γ.Inc Γ') {φ : WFF σ Γ}
    (p : Proof σ Γ [] φ) : Proof σ Γ' H (φ.wk h) :=
  .use h (fun _ _ hi => by cases hi) p

end V14
