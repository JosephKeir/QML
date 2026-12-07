import QML.QML_v13_SeqRepl

/-!
# QML v13 — natural deduction into tree sequents

Spec §5.19, step 2.  ⭐An ND proof of `φ` at `Γ` from `H` gives a derivation, with cut, of the tree
sequent `Γ ⊢ H ⇒ ⟨Γ, φ⟩` (`Proof.toDer`).  Introductions are right rules; eliminations are a cut on
the major premise and a left rule closed by identity.  Where the context changes but the tree
does not, or grows, a derivation is carried along the inclusion (`Der.retree`, from `Der.map`), and
a formula on the right is exchanged for one that reads the same on the tree (`Der.relabelR`, a cut
and identity).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- A hypothesis's reading on the tree is its image along the identity. -/
theorem Hyp.Moved.on {C : Ctx} (x : Hyp σ) (hx : x.1.In C) :
    Hyp.Moved (fun p => p) (fun r => r.name) x ⟨x.1.on C hx, x.2.wk (Ctx.inc_on hx)⟩ :=
  ⟨(Ctx.inc_on hx).moves, (List.map_id' _).symm, rfl⟩

/-- Every hypothesis is its own image along the identity. -/
theorem Hyp.Moved.self (x : Hyp σ) : Hyp.Moved (fun p => p) (fun r => r.name) x x :=
  ⟨(Ctx.Inc.refl x.1).moves, (List.map_id' _).symm, (WFF.wk_self (Ctx.Inc.refl x.1) x.2).symm⟩

namespace Der

variable {k : Bool}

/-- ⭐**Weakening, and a larger tree**: a derivation carried along an inclusion of trees, with
    more hypotheses. -/
theorem retree {C C' : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} (d : Der σ k C Δ Θ)
    (hL : C.tree.Le C'.tree) (hsd : C.sd = C'.sd) (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C)
    (sΔ : Δ ⊆ Δ') (sΘ : Θ ⊆ Θ') (hΔ' : HypsIn Δ' C') (hΘ' : HypsIn Θ' C') :
    Nonempty (Der σ k C' Δ' Θ') :=
  Der.map d (.of_le hL) hsd hΔ hΘ hΔ' hΘ' (fun x hx => ⟨x, sΔ hx, .self x⟩)
    (fun x hx => ⟨x, sΘ hx, .self x⟩)

/-- Weakening. -/
theorem wkn {C : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} (d : Der σ k C Δ Θ) (sΔ : Δ ⊆ Δ')
    (sΘ : Θ ⊆ Θ') (hΔ' : HypsIn Δ' C) (hΘ' : HypsIn Θ' C) : Nonempty (Der σ k C Δ' Θ') :=
  retree d (.refl _) rfl (fun x hx => hΔ' x (sΔ hx)) (fun x hx => hΘ' x (sΘ hx)) sΔ sΘ hΔ' hΘ'

/-- ⭐**A formula on the right, exchanged for one that reads the same on the tree**: a cut and
    identity. -/
theorem relabelR {C Γ Γ' : Ctx} {Δ Θ : List (Hyp σ)} {ψ : WFF σ Γ} {ψ' : WFF σ Γ'}
    (hx : Γ.In C) (hx' : Γ'.In C) (h : (Γ'.on C hx').Inc (Γ.on C hx))
    (e : (ψ'.wk (Ctx.inc_on hx')).wk h = ψ.wk (Ctx.inc_on hx))
    (d : Der σ true C Δ (⟨Γ', ψ'⟩ :: Θ)) (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) :
    Nonempty (Der σ true C Δ (⟨Γ, ψ⟩ :: Θ)) := by
  have ho := Proof.on_in Γ' hx'
  obtain ⟨d₁⟩ := Der.map (Δ' := Δ)
    (Θ' := ⟨Γ'.on C hx', ψ'.wk (Ctx.inc_on hx')⟩ :: ⟨Γ, ψ⟩ :: Θ) d (.of_le (.refl _)) rfl hΔ
    (HypsIn.cons hx' hΘ) hΔ (HypsIn.cons ho (HypsIn.cons hx hΘ))
    (fun y hy => ⟨y, hy, .self y⟩)
    (Hyps.Moved.cons (.on ⟨Γ', ψ'⟩ hx') fun y hy =>
      ⟨y, List.mem_cons_of_mem _ hy, .self y⟩)
  exact (Der.idExt (k := true) (x := ⟨Γ'.on C hx', ψ'.wk (Ctx.inc_on hx')⟩) (y := ⟨Γ, ψ⟩)
    (Δ := ⟨Γ'.on C hx', ψ'.wk (Ctx.inc_on hx')⟩ :: Δ) (Θ := ⟨Γ, ψ⟩ :: Θ) ⟨ho, hx, h,
    by rw [WFF.wk_wk] at e; dsimp only; rw [WFF.wk_wk, WFF.wk_wk]; exact e⟩
    List.mem_cons_self List.mem_cons_self).elim fun dI => ⟨.cut rfl hx' d₁ dI⟩

/-- `relabelR`, for a formula weakened from the one wanted. -/
theorem relabelR_wk {C Γ Γ' : Ctx} {Δ Θ : List (Hyp σ)} {ψ : WFF σ Γ} (g : Γ.Inc Γ')
    (hx : Γ.In C) (hx' : Γ'.In C) (h : (Γ'.on C hx').Inc (Γ.on C hx))
    (d : Der σ true C Δ (⟨Γ', ψ.wk g⟩ :: Θ)) (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) :
    Nonempty (Der σ true C Δ (⟨Γ, ψ⟩ :: Θ)) :=
  relabelR hx hx' h (by rw [WFF.wk_wk, WFF.wk_wk]) d hΔ hΘ

/-- Cut away a list of hypotheses, each proved from the rest. -/
theorem cutAll {C : Ctx} {H Θ : List (Hyp σ)} : ∀ (L : List (Hyp σ)), HypsIn L C →
    (∀ x ∈ L, Nonempty (Der σ true C H (x :: Θ))) → HypsIn H C → HypsIn Θ C →
    Nonempty (Der σ true C (L ++ H) Θ) → Nonempty (Der σ true C H Θ)
  | [], _, _, _, _, d => d
  | x :: L, hL, hs, hH, hΘ, ⟨d⟩ => by
      have hx : x.1.In C := hL x List.mem_cons_self
      have hL' : HypsIn L C := fun y hy => hL y (List.mem_cons_of_mem _ hy)
      have hLH : HypsIn (L ++ H) C := fun y hy =>
        (List.mem_append.mp hy).elim (hL' y) (hH y)
      have ho := Proof.on_in x.1 hx
      obtain ⟨d₁⟩ := hs x List.mem_cons_self
      obtain ⟨d₁'⟩ := Der.map (Δ' := L ++ H)
        (Θ' := ⟨x.1.on C hx, x.2.wk (Ctx.inc_on hx)⟩ :: Θ) d₁ (.of_le (.refl _)) rfl hH
        (HypsIn.cons hx hΘ) hLH (HypsIn.cons ho hΘ)
        (fun y hy => ⟨y, List.mem_append_right _ hy, .self y⟩)
        (Hyps.Moved.cons (.on x hx) fun y hy => ⟨y, hy, .self y⟩)
      obtain ⟨d'⟩ := Der.map (Δ' := ⟨x.1.on C hx, x.2.wk (Ctx.inc_on hx)⟩ :: (L ++ H)) (Θ' := Θ)
        d (.of_le (.refl _)) rfl (HypsIn.cons hx hLH) hΘ (HypsIn.cons ho hLH) hΘ
        (Hyps.Moved.cons (.on x hx) fun y hy => ⟨y, hy, .self y⟩) (fun y hy => ⟨y, hy, .self y⟩)
      exact cutAll L hL' (fun y hy => hs y (List.mem_cons_of_mem _ hy)) hH hΘ
        ⟨.cut rfl hx d₁' d'⟩

end Der

/-- Inclusion of short lists. -/
macro "subs" : tactic => `(tactic| (intro x hx; simp only [List.mem_cons, List.mem_append,
  List.not_mem_nil, or_false] at hx ⊢; tauto))

namespace Proof

open Der

/-- A context's place, read on its own tree after a change that keeps the place and the route. -/
theorem inc_self {Γ C : Ctx} (hx : Γ.In C) (hf : C.focus = Γ.focus) (hp : C.past = Γ.past) :
    C.Inc (Γ.on C hx) := ⟨⟨.refl _, hf⟩, rfl, by rw [hp]; exact List.prefix_refl _⟩

set_option maxHeartbeats 400000 in
-- One match over the 27 rules of natural deduction; elaborating it takes about twice the default.
/-- ⭐⭐**Natural deduction into tree sequents with cut**: a proof of `φ` at `Γ` from `H` gives
    `Γ ⊢ H ⇒ ⟨Γ, φ⟩`. -/
theorem toDer : ∀ {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ}, Proof σ Γ H φ → HypsIn H Γ →
    Nonempty (Der σ true Γ H [⟨Γ, φ⟩])
  | Γ, H, _, .ax hm h, _ => Der.axInc hm h List.mem_cons_self (.refl Γ)
  | Γ', H, _, .use (Γ := Γ) (H' := H') (φ := φ) h hin S p, hH => by
      obtain ⟨d₀⟩ := toDer p hin
      have hin' : HypsIn H' Γ' := fun x hx => (hin x hx).trans h.in
      have hHH : HypsIn (H' ++ H) Γ' := fun y hy => (List.mem_append.mp hy).elim (hin' y) (hH y)
      obtain ⟨d₁⟩ := retree (Δ' := H' ++ H) (Θ' := [⟨Γ, φ⟩]) d₀ h.view.tree h.sd hin
        (in_one (.refl Γ)) (List.subset_append_left _ _) (List.Subset.refl _) hHH (in_one h.in)
      have hS : ∀ x ∈ H', Nonempty (Der σ true Γ' H (x :: [⟨Γ, φ⟩])) := fun x hx => by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
        have hx' : x.1.In Γ' := hin' x hx
        have hHo : HypsIn H (x.1.on Γ' hx') := fun y hy => ⟨(hH y hy).tree, (hH y hy).sd⟩
        obtain ⟨d⟩ := toDer (S i x hi hx') hHo
        obtain ⟨d'⟩ := retree (C' := Γ') (Δ' := H)
          (Θ' := ⟨x.1.on Γ' hx', x.2.wk (Ctx.inc_on hx')⟩ :: [⟨Γ, φ⟩]) d (.refl _) rfl hHo
          (in_one (.refl _)) (List.Subset.refl _)
          (List.cons_subset_cons _ (List.nil_subset _)) hH
          (HypsIn.cons (on_in _ hx') (in_one h.in))
        exact relabelR_wk (C := Γ') (Γ := x.1) (ψ := x.2) (Ctx.inc_on hx') hx' (on_in _ hx')
          (.refl _) d' hH (in_one h.in)
      obtain ⟨d₂⟩ := cutAll H' hin' hS hH (in_one h.in) ⟨d₁⟩
      exact relabelR (Γ' := Γ) (ψ' := φ) (.refl Γ') h.in ⟨⟨.refl _, h.view.focus⟩, rfl, h.past⟩
        (by rw [WFF.wk_wk, WFF.wk_wk]) d₂ hH (fun _ h => by cases h)
  | Γ, H, _, .top_intro, _ => ⟨.topR List.mem_cons_self⟩
  | Γ, H, _, .bot_elim (Γ' := Γ') hL φ p, hH => by
      have hsd : Γ'.sd = Γ.sd := by unfold Ctx.sd; rw [hL]
      have hH' : HypsIn H Γ' := fun x hx => ⟨by rw [hL]; exact (hH x hx).tree,
        (hH x hx).sd.trans hsd.symm⟩
      obtain ⟨d⟩ := toDer p hH'
      exact retree (Θ := []) (.cut rfl (.refl _) d (.botL List.mem_cons_self))
        (by rw [hL]; exact .refl _)
        hsd hH' (fun _ h => by cases h) (List.Subset.refl _) (List.nil_subset _) hH
        (in_one (.refl Γ))
  | Γ, H, _, .and_intro (φ := φ) (ψ := ψ) p q, hH => by
      obtain ⟨d₁⟩ := toDer p hH
      obtain ⟨d₂⟩ := toDer q hH
      have hx : Γ.In Γ := .refl Γ
      obtain ⟨d₁'⟩ := wkn (Θ' := [⟨Γ, φ⟩, ⟨Γ, φ.and ψ⟩]) d₁ (List.Subset.refl _) (by subs) hH
        (HypsIn.cons hx (in_one hx))
      obtain ⟨d₂'⟩ := wkn (Θ' := [⟨Γ, ψ⟩, ⟨Γ, φ.and ψ⟩]) d₂ (List.Subset.refl _) (by subs) hH
        (HypsIn.cons hx (in_one hx))
      exact ⟨.andR List.mem_cons_self d₁' d₂'⟩
  | Γ, H, _, .and_elim1 (φ := φ) (ψ := ψ) p, hH => by
      obtain ⟨d⟩ := toDer p hH
      have hx : Γ.In Γ := .refl Γ
      obtain ⟨d₁⟩ := wkn (Θ' := [⟨Γ, φ.and ψ⟩, ⟨Γ, φ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons hx (in_one hx))
      exact (axSame List.mem_cons_self List.mem_cons_self hx).elim fun dI =>
        ⟨.cut rfl hx d₁ (.andL List.mem_cons_self dI)⟩
  | Γ, H, _, .and_elim2 (φ := φ) (ψ := ψ) p, hH => by
      obtain ⟨d⟩ := toDer p hH
      have hx : Γ.In Γ := .refl Γ
      obtain ⟨d₁⟩ := wkn (Θ' := [⟨Γ, φ.and ψ⟩, ⟨Γ, ψ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons hx (in_one hx))
      exact (axSame (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hx).elim
        fun dI => ⟨.cut rfl hx d₁ (.andL List.mem_cons_self dI)⟩
  | Γ, H, _, .or_intro1 (φ := φ) ψ p, hH => by
      obtain ⟨d⟩ := toDer p hH
      have hx : Γ.In Γ := .refl Γ
      obtain ⟨d'⟩ := wkn (Θ' := [⟨Γ, φ⟩, ⟨Γ, ψ⟩, ⟨Γ, φ.or ψ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons hx (HypsIn.cons hx (in_one hx)))
      exact ⟨.orR List.mem_cons_self d'⟩
  | Γ, H, _, .or_intro2 φ (ψ := ψ) p, hH => by
      obtain ⟨d⟩ := toDer p hH
      have hx : Γ.In Γ := .refl Γ
      obtain ⟨d'⟩ := wkn (Θ' := [⟨Γ, φ⟩, ⟨Γ, ψ⟩, ⟨Γ, φ.or ψ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons hx (HypsIn.cons hx (in_one hx)))
      exact ⟨.orR List.mem_cons_self d'⟩
  | Γ, H, _, .or_elim (φ := φ) (ψ := ψ) (χ := χ) p q r, hH => by
      have hx : Γ.In Γ := .refl Γ
      obtain ⟨d⟩ := toDer p hH
      obtain ⟨dq⟩ := toDer q (HypsIn.cons hx hH)
      obtain ⟨dr⟩ := toDer r (HypsIn.cons hx hH)
      obtain ⟨d₁⟩ := wkn (Θ' := [⟨Γ, φ.or ψ⟩, ⟨Γ, χ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons hx (in_one hx))
      obtain ⟨dq'⟩ := wkn (Δ' := ⟨Γ, φ⟩ :: ⟨Γ, φ.or ψ⟩ :: H) dq (by subs) (List.Subset.refl _)
        (HypsIn.cons hx (HypsIn.cons hx hH)) (in_one hx)
      obtain ⟨dr'⟩ := wkn (Δ' := ⟨Γ, ψ⟩ :: ⟨Γ, φ.or ψ⟩ :: H) dr (by subs) (List.Subset.refl _)
        (HypsIn.cons hx (HypsIn.cons hx hH)) (in_one hx)
      exact ⟨.cut rfl hx d₁ (.orL List.mem_cons_self dq' dr')⟩
  | Γ, H, _, .imp_intro (φ := φ) (ψ := ψ) p, hH => by
      have hx : Γ.In Γ := .refl Γ
      obtain ⟨d⟩ := toDer p (HypsIn.cons hx hH)
      obtain ⟨d'⟩ := wkn (Θ' := [⟨Γ, ψ⟩, ⟨Γ, φ.imp ψ⟩]) d (List.Subset.refl _) (by subs)
        (HypsIn.cons hx hH) (HypsIn.cons hx (in_one hx))
      exact ⟨.impR List.mem_cons_self d'⟩
  | Γ, H, _, .imp_elim (φ := φ) (ψ := ψ) p q, hH => by
      have hx : Γ.In Γ := .refl Γ
      obtain ⟨d⟩ := toDer p hH
      obtain ⟨dq⟩ := toDer q hH
      obtain ⟨d₁⟩ := wkn (Θ' := [⟨Γ, φ.imp ψ⟩, ⟨Γ, ψ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons hx (in_one hx))
      obtain ⟨dq'⟩ := wkn (Δ' := ⟨Γ, φ.imp ψ⟩ :: H) (Θ' := [⟨Γ, φ⟩, ⟨Γ, ψ⟩]) dq (by subs)
        (by subs) (HypsIn.cons hx hH) (HypsIn.cons hx (in_one hx))
      exact (axSame List.mem_cons_self List.mem_cons_self hx).elim fun dI =>
        ⟨.cut rfl hx d₁ (.impL List.mem_cons_self dq' dI)⟩
  | Γ, H, _, .lem φ, hH => by
      have hx : Γ.In Γ := .refl Γ
      exact (axSame List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hx).elim
        fun dI => ⟨.orR List.mem_cons_self (.impR (List.mem_cons_of_mem _ List.mem_cons_self) dI)⟩
  | Γ, H, _, .all_introAt (i := i) (hi := hi) (T := T) (φ := φ) p, hH => by
      have hx : Γ.In Γ := .refl Γ
      have hC : Γ.In (Γ.addEntryAt i (.decl T)) := (Γ.le_addEntryAt i _).inc.in
      obtain ⟨d⟩ := toDer p (HypsIn.mono hH hC)
      have e : φ.move ((Ctx.inc_on hx).moves.bindAt hi T) = φ :=
        (WFF.move_id φ _ (.refl _) fun _ _ => rfl).trans (WFF.mono_self _ _)
      obtain ⟨d'⟩ := wkn (Θ' := [⟨_, φ.instFreshAt⟩, ⟨Γ, .allAt i hi T φ⟩]) d (List.Subset.refl _)
        (by subs) (HypsIn.mono hH hC) (HypsIn.cons (.refl _) (in_one hC))
      exact ⟨.allR List.mem_cons_self hx (by rw [e]; exact d')⟩
  | Γ, H, _, .all_elimAt (i := i) (hi := hi) (T := T) (φ := φ) t p, hH => by
      have hx : Γ.In Γ := .refl Γ
      have e : φ.move ((Ctx.inc_on hx).moves.bindAt hi T) = φ :=
        (WFF.move_id φ _ (.refl _) fun _ _ => rfl).trans (WFF.mono_self _ _)
      obtain ⟨d⟩ := toDer p hH
      obtain ⟨d₁⟩ := wkn (Θ' := [⟨Γ, .allAt i hi _ φ⟩, ⟨Γ, φ.instAt t⟩]) d (List.Subset.refl _)
        (by subs) hH (HypsIn.cons hx (in_one hx))
      obtain ⟨dI⟩ : Nonempty (Der σ true Γ (⟨Γ, φ.instAt t⟩ :: ⟨Γ, .allAt i hi T φ⟩ :: H)
          [⟨Γ, φ.instAt t⟩]) :=
        axSame List.mem_cons_self List.mem_cons_self hx
      exact ⟨.cut rfl hx d₁ (.allL List.mem_cons_self hx t (by rw [e]; exact dI))⟩
  | Γ, H, _, .ex_introAt (i := i) (hi := hi) (T := T) (φ := φ) t p, hH => by
      have hx : Γ.In Γ := .refl Γ
      have e : φ.move ((Ctx.inc_on hx).moves.bindAt hi T) = φ :=
        (WFF.move_id φ _ (.refl _) fun _ _ => rfl).trans (WFF.mono_self _ _)
      obtain ⟨d⟩ := toDer p hH
      obtain ⟨d'⟩ := wkn (Θ' := [⟨Γ, φ.instAt t⟩, ⟨Γ, .exAt i hi _ φ⟩]) d (List.Subset.refl _)
        (by subs) hH (HypsIn.cons hx (in_one hx))
      exact ⟨.exR List.mem_cons_self hx t (by rw [e]; exact d')⟩
  | Γ, H, _, .ex_elimAt (i := i) (hi := hi) (T := T) (φ := φ) (χ := χ) p q, hH => by
      have hx : Γ.In Γ := .refl Γ
      have hC : Γ.In (Γ.addEntryAt i (.decl T)) := (Γ.le_addEntryAt i _).inc.in
      obtain ⟨d⟩ := toDer p hH
      obtain ⟨dq⟩ := toDer q (HypsIn.cons (.refl _) (HypsIn.mono hH hC))
      rw [← WFF.wk_le] at dq
      obtain ⟨dq₁⟩ := relabelR_wk (Θ := []) (Γ := Γ) (ψ := χ) _ hC (.refl _)
        (inc_self hC rfl rfl) dq (HypsIn.cons (.refl _) (HypsIn.mono hH hC)) (fun _ h => by cases h)
      have e : φ.move ((Ctx.inc_on hx).moves.bindAt hi T) = φ :=
        (WFF.move_id φ _ (.refl _) fun _ _ => rfl).trans (WFF.mono_self _ _)
      obtain ⟨dq₂⟩ := wkn (Δ' := ⟨_, φ.instFreshAt⟩ :: ⟨Γ, .exAt i hi T φ⟩ :: H) dq₁ (by subs)
        (List.Subset.refl _) (HypsIn.cons (.refl _) (HypsIn.cons hC (HypsIn.mono hH hC)))
        (in_one hC)
      obtain ⟨d₁⟩ := wkn (Θ' := [⟨Γ, .exAt i hi T φ⟩, ⟨Γ, χ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons hx (in_one hx))
      exact ⟨.cut rfl hx d₁ (.exL List.mem_cons_self hx (by rw [e]; exact dq₂))⟩
  | Γ, H, _, .eq_intro t, hH => by
      have hx : Γ.In Γ := .refl Γ
      exact (axSame List.mem_cons_self List.mem_cons_self hx).elim fun dI => ⟨.refl hx t dI⟩
  | Γ, H, _, .eq_elim (φ := φ) s t p q, hH => by
      have hx : Γ.In Γ := .refl Γ
      obtain ⟨dp⟩ := toDer p hH
      obtain ⟨dq⟩ := toDer q hH
      obtain ⟨d₀⟩ := Der.replGen (k := true) φ s t
      obtain ⟨d₃⟩ := wkn (Δ' := ⟨Γ, φ.inst s⟩ :: ⟨Γ, .eq s t⟩ :: H)
        (Θ' := [⟨Γ, φ.inst t⟩]) d₀ (by subs) (List.Subset.refl _)
        (HypsIn.cons hx (HypsIn.cons hx hH)) (in_one hx)
      obtain ⟨dq'⟩ := wkn (Δ' := ⟨Γ, .eq s t⟩ :: H) (Θ' := [⟨Γ, φ.inst s⟩, ⟨Γ, φ.inst t⟩]) dq
        (by subs) (by subs) (HypsIn.cons hx hH) (HypsIn.cons hx (in_one hx))
      obtain ⟨dp'⟩ := wkn (Θ' := [⟨Γ, .eq s t⟩, ⟨Γ, φ.inst t⟩]) dp (List.Subset.refl _) (by subs)
        hH (HypsIn.cons hx (in_one hx))
      exact ⟨.cut rfl hx dp' (.cut rfl hx dq' d₃)⟩
  | Γ, H, _, .box_intro (φ := φ) p, hH => by
      have hx : Γ.In Γ := .refl Γ
      have hC : Γ.In Γ.push := ⟨Γ.toView.tree_push false, rfl⟩
      obtain ⟨d⟩ := toDer p (HypsIn.mono hH hC)
      have e : φ.move ((Ctx.inc_on hx).moves.push) = φ :=
        (WFF.move_id φ _ (.refl _) fun p _ => upd_id _ p).trans (WFF.mono_self _ _)
      obtain ⟨d'⟩ := wkn (Θ' := [⟨_, φ⟩, ⟨Γ, .box φ⟩]) d (List.Subset.refl _) (by subs)
        (HypsIn.mono hH hC) (HypsIn.cons (.refl _) (in_one hC))
      exact ⟨.boxR List.mem_cons_self hx (by rw [e]; exact d')⟩
  | _, H, _, @Proof.box_elim _ _ Γ _ l ha φ p, hH => by
      have hx : Γ.In Γ := .refl Γ
      have hg : (Γ.go l ha).In Γ := ⟨.refl _, rfl⟩
      have hH' : HypsIn H Γ := fun y hy => ⟨(hH y hy).tree, (hH y hy).sd⟩
      obtain ⟨d⟩ := toDer p hH'
      obtain ⟨d₁⟩ := wkn (Θ' := [⟨Γ, .box φ⟩, ⟨Γ.go l ha, φ.goto (.refl Γ) ha
        (Γ.thawed l ha.has.2)⟩]) d (List.Subset.refl _) (by subs) hH' (HypsIn.cons hx (in_one hg))
      obtain ⟨dI⟩ := axSame (k := true) (C := Γ)
        (Δ := ⟨Γ.go l ha, φ.goto (.refl Γ) ha (Γ.thawed l ha.has.2)⟩ :: ⟨Γ, .box φ⟩ :: H)
        (Θ := [⟨Γ.go l ha, φ.goto (.refl Γ) ha (Γ.thawed l ha.has.2)⟩])
        List.mem_cons_self List.mem_cons_self hg
      have d₂ := Der.cut rfl hx d₁ (.boxL List.mem_cons_self hx ha dI)
      exact retree d₂ (.refl _) rfl hH' (in_one hg) (List.Subset.refl _) (List.Subset.refl _) hH
        (in_one (.refl _))
  | Γ, H, _, @Proof.up_intro _ _ _ _ hh φ p, hH => by
      have hd : (Γ.down hh).In Γ := ⟨.refl _, rfl⟩
      have hH' : HypsIn H (Γ.down hh) := fun y hy => ⟨(hH y hy).tree, (hH y hy).sd⟩
      obtain ⟨d⟩ := toDer p hH'
      obtain ⟨d'⟩ := retree (C' := Γ) (Δ' := H) (Θ' := [⟨Γ.down hh, φ⟩, ⟨Γ, .up hh φ⟩]) d
        (.refl _) rfl hH'
        (in_one (.refl _)) (List.Subset.refl _) (by subs) hH (HypsIn.cons hd (in_one (.refl _)))
      exact ⟨.upR hh List.mem_cons_self d'⟩
  | _, H, _, @Proof.up_elim _ _ Γ _ hh φ p, hH => by
      have hx : Γ.In Γ := .refl Γ
      have hd : (Γ.down hh).In Γ := ⟨.refl _, rfl⟩
      have hH' : HypsIn H Γ := fun y hy => ⟨(hH y hy).tree, (hH y hy).sd⟩
      obtain ⟨d⟩ := toDer p hH'
      obtain ⟨d₁⟩ := wkn (Θ' := [⟨Γ, .up hh φ⟩, ⟨Γ.down hh, φ⟩]) d (List.Subset.refl _) (by subs)
        hH' (HypsIn.cons hx (in_one hd))
      obtain ⟨dI⟩ := axSame (k := true) (C := Γ)
        (Δ := ⟨Γ.down hh, φ⟩ :: ⟨Γ, .up hh φ⟩ :: H) (Θ := [⟨Γ.down hh, φ⟩])
        List.mem_cons_self List.mem_cons_self hd
      have d₂ := Der.cut rfl hx d₁ (.upL hh List.mem_cons_self dI)
      exact retree d₂ (.refl _) rfl hH' (in_one hd) (List.Subset.refl _) (List.Subset.refl _) hH
        (in_one (.refl _))
  | Γ, H, _, @Proof.optx_intro _ _ _ _ y hy ho φ p, hH => by
      have hx : Γ.In Γ := .refl Γ
      obtain ⟨d⟩ := toDer p hH
      have hy' : ∃ X, (Γ.on Γ hx).Wit (y.move fun p => p) X := by
        rw [VarSymb.move_self]; exact hy
      have ho' : (Γ.on Γ hx).tree.Opened (y.move fun p => p) := by
        rw [VarSymb.move_self]; exact ho
      have e : (φ.move ((Ctx.inc_on hx).moves.openW y hy hy')).mono (Ctx.openW_le hy' ho') =
          φ.mono (Ctx.openW_le hy ho) := by
        rw [WFF.mono_move, ← WFF.move_id φ _ _ fun _ _ => rfl]
      obtain ⟨d'⟩ := wkn (Θ' := [⟨Γ, φ.mono (Ctx.openW_le hy ho)⟩, ⟨Γ, .optx y hy φ⟩]) d
        (List.Subset.refl _) (by subs) hH (HypsIn.cons hx (in_one hx))
      exact ⟨.optR List.mem_cons_self hx hy' ho' (by rw [e]; exact d')⟩
  | Γ, H, _, .optx_elim (y := y) (hy := hy) (φ := φ) (χ := χ) p q, hH => by
      have hx : Γ.In Γ := .refl Γ
      have hC : Γ.In (Γ.openW y hy) := (Γ.le_openW y hy).inc.in
      obtain ⟨d⟩ := toDer p hH
      obtain ⟨dq⟩ := toDer q (HypsIn.cons (.refl _) (HypsIn.mono hH hC))
      rw [← WFF.wk_le] at dq
      obtain ⟨dq₁⟩ := relabelR_wk (Θ := []) (Γ := Γ) (ψ := χ) _ hC (.refl _)
        (inc_self hC rfl rfl) dq (HypsIn.cons (.refl _) (HypsIn.mono hH hC)) (fun _ h => by cases h)
      obtain ⟨dq₂⟩ := wkn (Δ' := ⟨_, φ⟩ :: ⟨Γ, .optx y hy φ⟩ :: H) dq₁ (by subs)
        (List.Subset.refl _) (HypsIn.cons (.refl _) (HypsIn.cons hC (HypsIn.mono hH hC)))
        (in_one hC)
      have hy' : ∃ X, (Γ.on Γ hx).Wit (y.move fun p => p) X := by
        rw [VarSymb.move_self]; exact hy
      have Lε := Γ.openW_le_of_eq (VarSymb.move_self y).symm hy hy'
      have hC' : Γ.In ((Γ.on Γ hx).openW _ hy') := ((Γ.on Γ hx).le_openW _ hy').inc.in
      obtain ⟨dq₃⟩ := Der.map dq₂ (.of_le Lε.view.tree) Lε.sd
        (HypsIn.cons (.refl _) (HypsIn.cons hC (HypsIn.mono hH hC))) (in_one hC)
        (Δ' := ⟨_, φ.move ((Ctx.inc_on hx).moves.openW y hy hy')⟩ :: ⟨Γ, .optx y hy φ⟩ :: H)
        (Θ' := [⟨Γ, χ⟩]) (HypsIn.cons (.refl _) (HypsIn.cons hC' (HypsIn.mono hH hC')))
        (in_one hC')
        (Hyps.Moved.cons (.mk ((Ctx.inc_on hx).moves.openW y hy hy') (List.map_id' _).symm φ)
          fun x hx => ⟨x, hx, .self x⟩)
        (fun x hx => ⟨x, hx, .self x⟩)
      obtain ⟨d₁⟩ := wkn (Θ' := [⟨Γ, .optx y hy φ⟩, ⟨Γ, χ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons hx (in_one hx))
      exact ⟨.cut rfl hx d₁ (.optL List.mem_cons_self hx hy' dq₃)⟩
  | Γ, H, _, @Proof.D_open _ _ _ _ hD p hp χ q, hH => by
      have hC : Γ.In (Γ.grow p hp) := (Γ.inc_grow p hp).in
      obtain ⟨d⟩ := toDer q (HypsIn.mono hH hC)
      obtain ⟨d'⟩ := relabelR_wk (Θ := []) (Γ := Γ) (ψ := χ) _ hC (.refl _)
        (inc_self hC rfl rfl) d (HypsIn.mono hH hC) (fun _ h => by cases h)
      exact ⟨.serial hD hp d'⟩
  | Γ, H, _, @Proof.cover _ _ _ _ _ T _ c hq n χ p, hH => by
      have hC : Γ.In (Γ.addEntry (.decl T)) := (Γ.le_addEntry _).inc.in
      have hf : (Cover.fact c hq n).1.In (Γ.addEntry (.decl T)) := ⟨.refl _, rfl⟩
      obtain ⟨d⟩ := toDer p (HypsIn.cons hf (HypsIn.mono hH hC))
      rw [← WFF.wk_le] at d
      obtain ⟨d'⟩ := relabelR_wk (Θ := []) (Γ := Γ) (ψ := χ) _ hC (.refl _)
        (inc_self hC rfl rfl) d (HypsIn.cons hf (HypsIn.mono hH hC)) (fun _ h => by cases h)
      have hC' : Γ.In ((Γ.lone Γ.focus Γ.here).addEntry (.decl T)) :=
        ⟨((Γ.lone Γ.focus Γ.here).le_addEntry _).view.tree,
          ((Γ.lone Γ.focus Γ.here).le_addEntry (.decl T)).sd⟩
      have hf' : (Cover.fact c hq n).1.In ((Γ.lone Γ.focus Γ.here).addEntry (.decl T)) :=
        ⟨.refl _, rfl⟩
      obtain ⟨d''⟩ := retree (C' := (Γ.lone Γ.focus Γ.here).addEntry (.decl T)) d' (.refl _) rfl
        (HypsIn.cons hf (HypsIn.mono hH hC)) (in_one hC) (List.Subset.refl _)
        (List.Subset.refl _) (HypsIn.cons hf' (HypsIn.mono hH hC')) (in_one hC')
      exact ⟨.cover Γ.here c hq n d''⟩

end Proof

/-- ⭐⭐**Natural deduction and tree sequents with cut prove the same.** -/
theorem Der.nd_iff {Γ : Ctx} {φ : WFF σ Γ} :
    Nonempty (Proof σ Γ [] φ) ↔ Nonempty (Der σ true Γ [] [⟨Γ, φ⟩]) :=
  ⟨fun ⟨p⟩ => p.toDer (fun _ h => by cases h), fun ⟨d⟩ =>
    ⟨Proof.raa (d.toND (fun _ h => by cases h) (Proof.in_one (.refl Γ)))⟩⟩

end V13
