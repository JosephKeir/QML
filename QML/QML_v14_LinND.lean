import QML.QML_v14_LinPack
import QML.QML_v14_SeqMap

/-!
# QML v14 — linear trees: proofs all of whose contexts are linear

* `Tree.Linear`: the places of a tree form one path (any two, one below the other).
* ⭐`Pf.Lin`: every board of the proof is linear.
* ⭐`LinPr Γ H φ`: a linear proof exists (`Proof.Img`, however the hypotheses are read).  One
  combinator per rule; the ones that add a branch (`ν`-introduction, `D_open`) ask for it at the
  top of the path.  Classical (`use`'s supply is
  chosen), as metatheory.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Linear trees -/

/-- ⭐**A linear tree**: of any two places, one is below the other. -/
def Tree.Linear (L : Tree) : Prop := ∀ p q, L.Has p → L.Has q → p <:+ q ∨ q <:+ p

/-- The top of a tree: every place is below it. -/
def Tree.Top (L : Tree) (m : Pos) : Prop := ∀ q, L.Has q → q <:+ m

theorem Tree.Linear.modify {L : Tree} (h : L.Linear) (f : Layer → Layer) (p : Pos) :
    (L.modify f p).Linear := fun a b ha hb =>
  h a b (Tree.has_modify_iff.mp ha) (Tree.has_modify_iff.mp hb)

theorem Tree.Linear.of_le {L L' : Tree} (h : L'.Linear) (hle : L.Le L') : L.Linear :=
  fun a b ha hb => h a b (hle.sk.has a ha) (hle.sk.has b hb)

/-- ⭐**A branch at the top keeps a tree linear.** -/
theorem Tree.Linear.add_top {L : Tree} (h : L.Linear) {m : Pos} (ht : L.Top m) (b : ℕ)
    : (L.add (b :: m)).Linear := by
  intro p q hp hq
  rcases Tree.has_add hp with rfl | hp <;> rcases Tree.has_add hq with rfl | hq
  · exact .inl (List.suffix_refl _)
  · exact .inr ((ht q hq).trans (List.suffix_cons b m))
  · exact .inl ((ht p hp).trans (List.suffix_cons b m))
  · exact h p q hp hq

theorem Tree.Top.modify {L : Tree} {m : Pos} (h : L.Top m) (f : Layer → Layer) (p : Pos) :
    (L.modify f p).Top m := fun q hq => h q (Tree.has_modify_iff.mp hq)

/-- The new branch at the top is the new top. -/
theorem Tree.Top.add {L : Tree} {m : Pos} (h : L.Top m) (b : ℕ) :
    (L.add (b :: m)).Top (b :: m) := fun q hq => by
  rcases Tree.has_add hq with rfl | hq
  · exact List.suffix_refl _
  · exact (h q hq).trans (List.suffix_cons b m)

/-! ## Linear proofs -/

/-- A proof's board is linear. -/
abbrev Pf.Here {B : Board} {p : Pos} {hp : B.tree.Has p} {H : List (HypOn σ B)}
    {φ : WFF σ (B.at p hp)} (_ : Pf σ B p hp H φ) : Prop :=
  B.tree.Linear

/-- Every board of a proof's subproofs is linear. -/
def Pf.LinSub : {B : Board} → {p : Pos} → {hp : B.tree.Has p} → {H : List (HypOn σ B)} →
    {φ : WFF σ (B.at p hp)} → Pf σ B p hp H φ → Prop
  | _, _, _, _, _, .ax _ => True
  | _, _, _, _, _, .use _ S p =>
      (∀ i x hi, (S i x hi).Here ∧ (S i x hi).LinSub) ∧ p.Here ∧ p.LinSub
  | _, _, _, _, _, .top_intro => True
  | _, _, _, _, _, .bot_elim _ _ p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .and_intro p q => (p.Here ∧ p.LinSub) ∧ q.Here ∧ q.LinSub
  | _, _, _, _, _, .and_elim1 p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .and_elim2 p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .or_intro1 _ p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .or_intro2 _ p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .or_elim p q r =>
      (p.Here ∧ p.LinSub) ∧ (q.Here ∧ q.LinSub) ∧ r.Here ∧ r.LinSub
  | _, _, _, _, _, .imp_intro p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .imp_elim p q => (p.Here ∧ p.LinSub) ∧ q.Here ∧ q.LinSub
  | _, _, _, _, _, .lem _ => True
  | _, _, _, _, _, .all_intro p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .all_elim _ p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .ex_intro _ p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .ex_elim p q => (p.Here ∧ p.LinSub) ∧ q.Here ∧ q.LinSub
  | _, _, _, _, _, .eq_intro _ => True
  | _, _, _, _, _, .eq_elim _ _ p q => (p.Here ∧ p.LinSub) ∧ q.Here ∧ q.LinSub
  | _, _, _, _, _, .nu_intro p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .nu_elim _ p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .goto_intro p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .goto_elim p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .opn_intro _ p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .opn_elim p q => (p.Here ∧ p.LinSub) ∧ q.Here ∧ q.LinSub
  | _, _, _, _, _, .D_open _ _ p => p.Here ∧ p.LinSub
  | _, _, _, _, _, .law _ p => p.Here ∧ p.LinSub

/-- ⭐⭐**A linear proof**: every board of it is linear. -/
def Pf.Lin {B : Board} {p : Pos} {hp : B.tree.Has p} {H : List (HypOn σ B)}
    {φ : WFF σ (B.at p hp)} (q : Pf σ B p hp H φ) : Prop :=
  q.Here ∧ q.LinSub

namespace Pf

variable {B : Board} {p : Pos} {hp : B.tree.Has p} {H : List (HypOn σ B)}

theorem lin_cast {H' : List (HypOn σ B)} {φ φ' : WFF σ (B.at p hp)} (eH : H = H')
    (eφ : φ = φ') (q : Pf σ B p hp H φ) : (Pf.cast eH eφ q).Lin ↔ q.Lin := by
  subst eH eφ; rfl

theorem lin_refocus {Δ : Ctx} {q q' : Pos} (e : q = q') {hq : B.tree.Has q}
    {hq' : B.tree.Has q'} {φ : WFF σ Δ} (k : Δ.Inc (B.at q hq)) (k' : Δ.Inc (B.at q' hq'))
    (r : Pf σ B q hq H (φ.wk k)) : (Pf.refocus e k k' r).Lin ↔ r.Lin := by
  subst e; rfl

theorem lin_up {C C' : Ctx} (h : C.In C') {q : Pos} {hq : C.tree.Has q}
    {H : List (HypOn σ C.board)} {φ : WFF σ (C.board.at q hq)} (hL : C'.tree.Linear)
    {r : Pf σ C.board q hq H φ} (hr : r.Lin) : (Pf.up h r).Lin :=
  ⟨hL, fun _ _ _ => ⟨hL, trivial⟩, hr⟩

end Pf

/-- ⭐⭐**A linear proof exists**: the context is linear, and however the hypotheses are read on
    its tree there is a linear proof. -/
def LinPr (Γ : Ctx) (H : List (Hyp σ)) (φ : WFF σ Γ) : Prop :=
  Γ.tree.Linear ∧ ∀ hin : HypsIn H Γ, ∃ p : Proof.Img σ Γ H φ hin, Pf.Lin p

/-- Weakening along the identity. -/
theorem WFF.wk_refl {Γ : Ctx} (φ : WFF σ Γ) : φ.wk (Ctx.Inc.refl Γ) = φ :=
  eq_of_heq (WFF.move_fix _ rfl (fun _ _ => rfl) φ)

namespace LinPr

variable {Γ : Ctx} {H : List (Hyp σ)}

theorem lin {φ : WFF σ Γ} (h : LinPr Γ H φ) : Γ.tree.Linear := h.1

theorem cast {φ φ' : WFF σ Γ} (e : φ = φ') (h : LinPr Γ H φ) : LinPr Γ H φ' := e ▸ h

theorem ax (hL : Γ.tree.Linear) {Γ' : Ctx} {ψ : WFF σ Γ'} (hm : ⟨Γ', ψ⟩ ∈ H) (h : Γ'.Inc Γ) :
    LinPr Γ H (ψ.wk h) :=
  ⟨hL, fun hin => ⟨.ax hm h hin, (Pf.lin_refocus _ _ _ _).mpr ⟨hL, trivial⟩⟩⟩

/-- A hypothesis at the context itself. -/
theorem hyp (hL : Γ.tree.Linear) {ψ : WFF σ Γ} (hm : ⟨Γ, ψ⟩ ∈ H) : LinPr Γ H ψ :=
  (ax hL hm (Ctx.Inc.refl Γ)).cast (WFF.wk_refl ψ)

theorem top_intro (hL : Γ.tree.Linear) : LinPr Γ H .top :=
  ⟨hL, fun hin => ⟨.top_intro hin, hL, trivial⟩⟩

theorem bot_elim {Γ' : Ctx} (hL : Γ'.tree = Γ.tree) (φ : WFF σ Γ) (h : LinPr Γ' H .bot) :
    LinPr Γ H φ :=
  have hΓ : Γ.tree.Linear := hL ▸ h.lin
  ⟨hΓ, fun hin => (h.2 (hin.base hL)).elim fun p hp =>
    ⟨.bot_elim hL φ p, hΓ, (Pf.lin_cast _ _ _).mpr (Pf.lin_up _ hΓ hp)⟩⟩

theorem and_intro {φ ψ : WFF σ Γ} (h : LinPr Γ H φ) (h' : LinPr Γ H ψ) : LinPr Γ H (φ.and ψ) :=
  ⟨h.1, fun hin => (h.2 hin).elim fun p hp => (h'.2 hin).elim fun q hq =>
    ⟨.and_intro p q, h.1, hp, hq⟩⟩

theorem and_elim1 {φ ψ : WFF σ Γ} (h : LinPr Γ H (φ.and ψ)) : LinPr Γ H φ :=
  ⟨h.1, fun hin => (h.2 hin).elim fun p hp => ⟨.and_elim1 p, h.1, hp⟩⟩

theorem and_elim2 {φ ψ : WFF σ Γ} (h : LinPr Γ H (φ.and ψ)) : LinPr Γ H ψ :=
  ⟨h.1, fun hin => (h.2 hin).elim fun p hp => ⟨.and_elim2 p, h.1, hp⟩⟩

theorem or_intro1 {φ : WFF σ Γ} (ψ : WFF σ Γ) (h : LinPr Γ H φ) : LinPr Γ H (φ.or ψ) :=
  ⟨h.1, fun hin => (h.2 hin).elim fun p hp => ⟨.or_intro1 ψ p, h.1, hp⟩⟩

theorem or_intro2 (φ : WFF σ Γ) {ψ : WFF σ Γ} (h : LinPr Γ H ψ) : LinPr Γ H (φ.or ψ) :=
  ⟨h.1, fun hin => (h.2 hin).elim fun p hp => ⟨.or_intro2 φ p, h.1, hp⟩⟩

theorem or_elim {φ ψ χ : WFF σ Γ} (h : LinPr Γ H (φ.or ψ)) (h₁ : LinPr Γ (⟨Γ, φ⟩ :: H) χ)
    (h₂ : LinPr Γ (⟨Γ, ψ⟩ :: H) χ) : LinPr Γ H χ :=
  ⟨h.1, fun hin => (h.2 hin).elim fun p hp => (h₁.2 (hin.cons (Ctx.In.refl Γ))).elim
    fun q hq => (h₂.2 (hin.cons (Ctx.In.refl Γ))).elim fun r hr =>
      ⟨.or_elim p q r, h.1, hp, (Pf.lin_cast _ _ _).mpr hq, (Pf.lin_cast _ _ _).mpr hr⟩⟩

theorem imp_intro {φ ψ : WFF σ Γ} (h : LinPr Γ (⟨Γ, φ⟩ :: H) ψ) : LinPr Γ H (φ.imp ψ) :=
  ⟨h.1, fun hin => (h.2 (hin.cons (Ctx.In.refl Γ))).elim fun p hp =>
    ⟨.imp_intro p, h.1, (Pf.lin_cast _ _ _).mpr hp⟩⟩

theorem imp_elim {φ ψ : WFF σ Γ} (h : LinPr Γ H (φ.imp ψ)) (h' : LinPr Γ H φ) : LinPr Γ H ψ :=
  ⟨h.1, fun hin => (h.2 hin).elim fun p hp => (h'.2 hin).elim fun q hq =>
    ⟨.imp_elim p q, h.1, hp, hq⟩⟩

theorem lem (hL : Γ.tree.Linear) (φ : WFF σ Γ) : LinPr Γ H (φ.or φ.neg) :=
  ⟨hL, fun hin => ⟨.lem φ hin, hL, trivial⟩⟩

theorem all_intro {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)}
    (h : LinPr (Γ.addEntry T hT) H φ.instFresh) : LinPr Γ H (.all T hT φ) :=
  have hΓ : Γ.tree.Linear := h.lin.of_le (Γ.le_addEntry T hT)
  ⟨hΓ, fun hin => (h.2 (hin.inc (Γ.inc_addEntry T hT))).elim fun p hp =>
    ⟨.all_intro p, hΓ, (Pf.lin_cast _ _ _).mpr hp⟩⟩

theorem all_elim {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (t : Term σ Γ.toView T)
    (h : LinPr Γ H (.all T hT φ)) : LinPr Γ H (φ.inst t) :=
  ⟨h.1, fun hin => (h.2 hin).elim fun p hp => ⟨.all_elim t p, h.1, hp⟩⟩

theorem ex_intro {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (t : Term σ Γ.toView T)
    (h : LinPr Γ H (φ.inst t)) : LinPr Γ H (.ex T hT φ) :=
  ⟨h.1, fun hin => (h.2 hin).elim fun p hp => ⟨.ex_intro t p, h.1, hp⟩⟩

theorem ex_elim {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} {χ : WFF σ Γ}
    (h : LinPr Γ H (.ex T hT φ))
    (h' : LinPr (Γ.addEntry T hT) (⟨_, φ.instFresh⟩ :: H) (χ.wk (Γ.inc_addEntry T hT))) :
    LinPr Γ H χ :=
  ⟨h.1, fun hin => (h.2 hin).elim fun p hp =>
    (h'.2 ((hin.inc (Γ.inc_addEntry T hT)).cons (Ctx.In.refl _))).elim fun q hq =>
      ⟨.ex_elim p q, h.1, hp, (Pf.lin_cast _ _ _).mpr hq⟩⟩

theorem eq_intro (hL : Γ.tree.Linear) (t : Term σ Γ.toView .base) : LinPr Γ H (.eq t t) :=
  ⟨hL, fun hin => ⟨.eq_intro t hin, hL, trivial⟩⟩

theorem eq_elim {φ : WFF σ (Γ.bind .base Tree.WfTy.base)} (s t : Term σ Γ.toView .base)
    (h : LinPr Γ H (.eq s t)) (h' : LinPr Γ H (φ.inst s)) : LinPr Γ H (φ.inst t) :=
  ⟨h.1, fun hin => (h.2 hin).elim fun p hp => (h'.2 hin).elim fun q hq =>
    ⟨.eq_elim s t p q, h.1, hp, hq⟩⟩

/-- ⭐**`ν`-introduction**, linear when the branch is at the top. -/
theorem nu_intro {m : Pos} {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)}
    (h : LinPr (Γ.nu m hm) H φ) : LinPr Γ H (.nu m hm φ) :=
  have hΓ : Γ.tree.Linear := h.lin.of_le (Γ.inc_nu m hm).tree
  ⟨hΓ, fun hin => (h.2 (hin.inc (Γ.inc_nu m hm))).elim fun p hp =>
    ⟨.nu_intro p, hΓ, (Pf.lin_cast _ _ _).mpr hp⟩⟩

theorem nu_elim {m : Pos} {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)} {l : Pos}
    (ha : Γ.tree.Arrow m l) (h : LinPr Γ H (.nu m hm φ)) :
    LinPr Γ H (φ.move (Γ.nuE m hm ha)) :=
  ⟨h.1, fun hin => (h.2 hin).elim fun p hp => ⟨.nu_elim ha p, h.1, hp⟩⟩

theorem goto_intro {t : Pos} {ha : Γ.tree.Arrow Γ.focus t} {φ : WFF σ (Γ.goto t ha)}
    (h : LinPr (Γ.goto t ha) H φ) : LinPr Γ H (.goto t ha φ) :=
  ⟨h.1, fun hin => (h.2 (hin.base rfl)).elim fun p hp => ⟨.goto_intro p, h.1, hp⟩⟩

theorem goto_elim {t : Pos} {ha : Γ.tree.Arrow Γ.focus t} {φ : WFF σ (Γ.goto t ha)}
    (h : LinPr Γ H (.goto t ha φ)) : LinPr (Γ.goto t ha) H φ :=
  ⟨h.1, fun hin => (h.2 (hin.base (C := Γ.goto t ha) rfl)).elim fun p hp =>
    ⟨.goto_elim p, h.1, hp⟩⟩

theorem opn_intro {y : Addr} {hy : ∃ X, Γ.tree.Wit y X} (ho : Γ.tree.Opened y)
    {φ : WFF σ (Γ.openW y hy)} (h : LinPr (Γ.openW y hy) H φ) : LinPr Γ H (.opn y hy φ) :=
  have hΓ : Γ.tree.Linear := h.lin.of_le (Γ.inc_openW y hy).tree
  ⟨hΓ, fun hin => (h.2 (hin.inc (Γ.inc_openW y hy))).elim fun p hp =>
    ⟨.opn_intro ho p, hΓ, (Pf.lin_cast _ _ _).mpr hp⟩⟩

theorem opn_elim {y : Addr} {hy : ∃ X, Γ.tree.Wit y X} {φ : WFF σ (Γ.openW y hy)} {χ : WFF σ Γ}
    (h : LinPr Γ H (.opn y hy φ))
    (h' : LinPr (Γ.openW y hy) (⟨_, φ⟩ :: H) (χ.wk (Γ.inc_openW y hy))) : LinPr Γ H χ :=
  ⟨h.1, fun hin => (h.2 hin).elim fun p hp =>
    (h'.2 ((hin.inc (Γ.inc_openW y hy)).cons (Ctx.In.refl _))).elim fun q hq =>
      ⟨.opn_elim p q, h.1, hp, (Pf.lin_cast _ _ _).mpr hq⟩⟩

/-- ⭐**D's new branch**, linear when at the top. -/
theorem D_open (hD : ModalSys.D = true) {m : Pos} (hm : Γ.tree.Has m) {χ : WFF σ Γ}
    (h : LinPr (Γ.nu m hm) H (χ.wk (Γ.inc_nu m hm))) : LinPr Γ H χ :=
  have hΓ : Γ.tree.Linear := h.lin.of_le (Γ.inc_nu m hm).tree
  ⟨hΓ, fun hin => (h.2 (hin.inc (Γ.inc_nu m hm))).elim fun p hp =>
    ⟨.D_open hD hm p, hΓ, (Pf.lin_cast _ _ _).mpr hp⟩⟩

/-- ⭐**A linear proof used in a larger linear context**, its hypotheses proved there. -/
theorem use {Γ' : Ctx} {H' : List (Hyp σ)} (hL : Γ'.tree.Linear) (h : Γ.Inc Γ')
    (hin : HypsIn H' Γ)
    (S : ∀ (i : ℕ) (x : Hyp σ), H'[i]? = some x → ∀ hx : x.1.In Γ',
      LinPr (x.1.on Γ' hx) H (x.2.wk (Ctx.inc_on hx))) {φ : WFF σ Γ}
    (hp : LinPr Γ H' φ) : LinPr Γ' H (φ.wk h) := by
  classical
  refine ⟨hL, fun hinH => ?_⟩
  obtain ⟨p, hp⟩ := hp.2 hin
  have key : ∀ (i : ℕ) (x : HypOn σ Γ.board), (Hyps.img H' hin)[i]? = some x →
      ∃ q : Pf σ Γ'.board x.pos (h.tree.sk.has _ x.has) (Hyps.img H hinH)
        (x.fml.wk (Ctx.Inc.at h x.pos x.has)), q.Lin := by
    intro i x hx
    obtain ⟨y, hy, rfl⟩ := Hyps.getElem?_img hin hx
    have hyH : y ∈ H' := List.mem_of_getElem? hy
    obtain ⟨q, hq⟩ := (S i y hy ((hin y hyH).trans h.in)).2 (hinH.on _)
    exact ⟨Pf.cast rfl (WFF.wk_wk (Ctx.inc_on (hin y hyH)) _ _).symm q,
      (Pf.lin_cast _ _ _).mpr hq⟩
  refine ⟨Pf.use (B := Γ.board) (p := Γ.focus) (hp := Γ.here) h
    (fun i x hx => (key i x hx).choose) p, hL, ?_⟩
  simp only [Pf.LinSub]
  exact ⟨fun i x hx => (key i x hx).choose_spec, hp⟩
/-- ⭐**More hypotheses.** -/
theorem addHyps {H' : List (Hyp σ)} {φ : WFF σ Γ} (hin : HypsIn H Γ) (hs : ∀ x ∈ H, x ∈ H')
    (hp : LinPr Γ H φ) : LinPr Γ H' φ :=
  (use hp.lin (Ctx.Inc.refl Γ) hin (fun _ x hi hx =>
      ax (Γ := x.1.on Γ hx) hp.lin (hs x (List.mem_of_getElem? hi)) (Ctx.inc_on hx)) hp).cast
    (WFF.wk_refl φ)

/-- ⭐**Weakening**, the hypotheses kept. -/
theorem weakTo {Γ' : Ctx} {φ : WFF σ Γ} (hL : Γ'.tree.Linear) (h : Γ.Inc Γ') (hin : HypsIn H Γ)
    (hp : LinPr Γ H φ) : LinPr Γ' H (φ.wk h) :=
  use hL h hin (fun _ x hi hx => ax (Γ := x.1.on Γ' hx) hL (List.mem_of_getElem? hi)
    (Ctx.inc_on hx)) hp

end LinPr

end V14
