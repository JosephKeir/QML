import QML.QML_v14_SeqId
import QML.QML_v14_SeqSubst

/-!
# QML v14 — replacement in tree sequents

As V13's `QML_v13_SeqRepl`.  `repl` replaces in atoms only; replacement in every formula is
derived, cut-free, by an algorithm (`Der.Raw.replGenD`): two substitutions that differ only at one
slot of the base type (`s` on one side, `t` on the other) send a formula to two hypotheses that
are derivable from each other, given `s = t`.  The induction keeps a **virtual target** `Δ`:
both sides are the substituted formula moved into the sequent's tree along the same map, to the
same context `X` (V13 needed two;
here a reading of a place at the same place is that place, so one does).  Each rule's step is a
step of the formula, and only atoms meet the equation (`repl`, then `ax`).  An atom away from the
slot's world does not see it (`Term.subst_away`): an atom's terms are of the base type, built from
variables at its own world and function symbols.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## A base slot away from the focus is unused -/

/-- An address on a root of the base type is the root itself. -/
theorem Tree.Ref.base {L : Tree} {r₀ : Root} (hr₀ : ∀ T, L.entry r₀ = some T → T = .base) :
    ∀ {v : Addr} {T : Ty}, L.Ref v T → v.rt = r₀ → v = .root r₀ ∧ T = .base
  | .root r, T, h, e => by
      change r = r₀ at e
      subst e
      exact ⟨rfl, hr₀ T h⟩
  | .step v .fst, _, ⟨_, h⟩, e => by cases (Tree.Ref.base hr₀ h e).2
  | .step v .snd, _, ⟨_, h⟩, e => by cases (Tree.Ref.base hr₀ h e).2
  | .step v (.app _), _, ⟨_, h, _⟩, e => by cases (Tree.Ref.base hr₀ h e).2
  | .step v (.at _), _, h, e => by cases (Tree.Ref.base hr₀ (v := v) h e).2
  | .step v (.dia _), _, ⟨_, h, _⟩, e => by cases (Tree.Ref.base hr₀ h e).2

/-- A possible content is not on a root of the base type. -/
theorem Tree.Wit.rt_ne {L : Tree} {r₀ : Root} (hr₀ : ∀ T, L.entry r₀ = some T → T = .base) :
    ∀ {y : Addr} {X : Ty}, L.Wit y X → y.rt ≠ r₀
  | .step v (.dia _), _, ⟨_, h, _⟩, e => by cases (Tree.Ref.base hr₀ h e).2
  | .root _, _, h, _ => h.elim
  | .step _ .fst, _, h, _ => h.elim
  | .step _ .snd, _, h, _ => h.elim
  | .step _ (.app _), _, h, _ => h.elim
  | .step _ (.at _), _, h, _ => h.elim

mutual
  theorem Func.subst_away {θ θ' : Subst σ} {r₀ : Root}
      (e : ∀ r, r ≠ r₀ → θ.root r = θ'.root r) :
      ∀ {V W : View} (h : θ.On V W) (h' : θ'.On V W),
        (∀ T, V.tree.entry r₀ = some T → T = .base) → r₀.pos ≠ V.focus →
        ∀ {n : ℕ} (g : Func σ V n), Func.subst h g = Func.subst h' g
    | _, _, _, _, _, _, _, .F _ => rfl
    | _, _, h, h', hr₀, hq, _, .eval g t => by
        simp only [Func.subst]
        rw [Func.subst_away e h h' hr₀ hq g, Term.subst_away e h h' hr₀ hq t rfl]

  /-- ⭐**A base term away from the slot's world does not see it.** -/
  theorem Term.subst_away {θ θ' : Subst σ} {r₀ : Root}
      (e : ∀ r, r ≠ r₀ → θ.root r = θ'.root r) :
      ∀ {V W : View} (h : θ.On V W) (h' : θ'.On V W),
        (∀ T, V.tree.entry r₀ = some T → T = .base) → r₀.pos ≠ V.focus →
        ∀ {T : Ty} (t : Term σ V T), T = .base → Term.subst h t = Term.subst h' t
    | _, _, _, _, hr₀, hq, _, .var v hv, _ => by
        have hne : v.rt ≠ r₀ := fun er => by
          obtain ⟨rfl, -⟩ := Tree.Ref.base hr₀ hv.2 er
          exact hq hv.1
        exact SubE.toTerm_congr (Subst.at_congr v (e _ hne)) _ _
    | _, _, h, h', hr₀, hq, _, .func g, _ => by
        simp only [Term.subst]
        rw [Func.subst_away e h h' hr₀ hq g]
    | _, _, _, _, _, _, _, .unit, eT => nomatch eT
    | _, _, _, _, _, _, _, .pair _ _, eT => nomatch eT
    | _, _, _, _, _, _, _, .nutm _, eT => nomatch eT
    | _, _, _, _, _, _, _, .atm _ _ _, eT => nomatch eT
    | _, _, _, _, _, _, _, .diatm _ _ _ _, eT => nomatch eT
end

theorem Rel.subst_away {θ θ' : Subst σ} {r₀ : Root} {V W : View} (h : θ.On V W)
    (h' : θ'.On V W) (hr₀ : ∀ T, V.tree.entry r₀ = some T → T = .base)
    (hq : r₀.pos ≠ V.focus) (e : ∀ r, r ≠ r₀ → θ.root r = θ'.root r) :
    ∀ {n : ℕ} (ρ : Rel σ V n), Rel.subst h ρ = Rel.subst h' ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.subst]
      rw [Rel.subst_away h h' hr₀ hq e ρ, Term.subst_away e h h' hr₀ hq t rfl]

/-! ## Helpers -/

/-- The newest slot of a context: replacement's variable. -/
abbrev Ctx.slot (Γ : Ctx) : Root := ⟨Γ.focus, .bnd Γ.sd⟩

/-- A substitution with a base root's entry reset. -/
theorem Subst.Ok.reset {θ : Subst σ} {L L' : Tree} (h : θ.Ok L L') {r₀ : Root}
    (hr₀ : ∀ T, L.entry r₀ = some T → T = .base) {e : SubE σ}
    (he : e.Fits L' r₀.pos .base) : (θ.set r₀ e).Ok L L' := by
  refine ⟨h.sk, fun r T hr => ?_, fun y hy => ?_⟩
  · by_cases e' : r = r₀
    · subst e'
      obtain rfl := hr₀ T hr
      rw [Subst.set_self]
      exact he
    · rw [Subst.set_ne e']
      exact h.decl r T hr
  · obtain ⟨X, hw, hf⟩ := h.opened y hy
    exact ⟨X, hw, by rw [Subst.at_set (Tree.Wit.rt_ne hr₀ hw)]; exact hf⟩

/-- A move into a context, read on a tree that includes it. -/
theorem Ctx.Moves.toOn {Δ X C : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Δ.Moves ρ X ν)
    (hX : X.In C) : Δ.Moves ρ (X.on C hX) ν :=
  ⟨⟨N.view.focus, N.view.tree.trans_le hX.tree⟩, N.sd.trans hX.sd⟩

/-- ⭐**Hypotheses moved from one formula along the same map read the same.** -/
theorem Hyp.Same.moved {C Δ X₁ X₂ : Ctx} {ρ : Pos → Pos} {ν : Root → Name} {φ : WFF σ Δ}
    (hX₁ : X₁.In C) (hX₂ : X₂.In C) (N₁ : Δ.Moves ρ X₁ ν) (N₂ : Δ.Moves ρ X₂ ν) :
    Hyp.Same C ⟨X₁, φ.move N₁⟩ ⟨X₂, φ.move N₂⟩ := by
  have hp : C.tree.Has X₂.focus := hX₂.tree.sk.has _ X₂.here
  have e₁ : X₁.on C hX₁ = C.place X₂.focus hp :=
    Ctx.on_place hX₁ hp (N₁.view.focus.trans N₂.view.focus.symm)
  have e₂ : X₂.on C hX₂ = C.place X₂.focus hp := Ctx.on_place hX₂ hp rfl
  have K := N₂.toOn hX₂
  refine ⟨hX₁, hX₂, Sigma.ext (e₁.trans e₂.symm) ?_⟩
  exact (WFF.move_move N₁ (Ctx.inc_on hX₁).moves K e₁ (fun _ _ => rfl) (fun _ _ => rfl) φ).trans
    (WFF.move_move N₂ (Ctx.inc_on hX₂).moves K rfl (fun _ _ => rfl) (fun _ _ => rfl) φ).symm

/-- An equation, across equal contexts. -/
theorem Hyp.eq_ext {Γ Γ' : Ctx} (e : Γ = Γ') {s t : Term σ Γ.toView .base}
    {s' t' : Term σ Γ'.toView .base} (hs : HEq s s') (ht : HEq t t') :
    (⟨Γ, .eq s t⟩ : Hyp σ) = ⟨Γ', .eq s' t'⟩ := by
  subst e
  cases hs
  cases ht
  rfl

/-! ## Atoms -/

namespace Der.Raw

/-- ⭐**Replacement at an atom**: substitutions that differ only at the slot, by `u` on the left
    and `v` on the right, with a hypothesis reading as `u = v`. -/
def replAtomD {k : Bool} {Γ₀ : Ctx} (u v : Term σ Γ₀.toView .base) {C : Ctx} (hΓ : Γ₀.In C)
    {L R : List (Hyp σ)} {E : Hyp σ} (hE : E ∈ L) (qE : Hyp.Same C E ⟨Γ₀, .eq u v⟩)
    {Ξ : Ctx} (a : WFF σ Ξ) (ha : a.IsAtom) {θ₁ θ₂ : Subst σ}
    (hag : ∀ r, r ≠ Γ₀.slot → θ₁.root r = θ₂.root r) (hu : θ₁.root Γ₀.slot = u.ent)
    (hv : θ₂.root Γ₀.slot = v.ent)
    (hren : ∀ r, Ξ.tree.HasRoot r → r ≠ Γ₀.slot → ∃ w, θ₁.root r = .ren w)
    (hslot : Ξ.tree.entry Γ₀.slot = some .base)
    {Δ : Ctx} (h₁ : θ₁.OnC Ξ Δ) (h₂ : θ₂.OnC Ξ Δ) {ρ : Pos → Pos} {ν : Root → Name}
    (hρ : ∀ p, Γ₀.tree.Has p → ρ p = p) (hν : ∀ r, Γ₀.tree.HasRoot r → ν r = r.name)
    {X : Ctx} (N : Δ.Moves ρ X ν) (hX : X.In C)
    (hl : ⟨X, (WFF.subst h₁ a).move N⟩ ∈ L) (hr : ⟨X, (WFF.subst h₂ a).move N⟩ ∈ R) :
    Der.Raw σ k C L R := by
  have hr₀ : ∀ T, Ξ.tree.entry Γ₀.slot = some T → T = .base := fun T h => by
    rw [hslot] at h
    exact (Option.some.inj h).symm
  by_cases hq : Δ.focus = Γ₀.focus
  · -- the slot's terms, read at the virtual target
    have hfit := h₁.view.ok.decl _ _ hslot
    rw [hu] at hfit
    have MV : Γ₀.toView.Moves (fun p => p) Δ.toView (fun r => r.name) := ⟨hq, hfit.moves⟩
    -- the slot's entry may be read at the target
    have swap : ∀ (θ : Subst σ) (hθ : θ.OnC Ξ Δ) (w : Term σ Γ₀.toView .base),
        θ.root Γ₀.slot = w.ent → ∃ hθ' : (θ.set Γ₀.slot (Term.move MV w).ent).OnC Ξ Δ,
          WFF.subst hθ a = WFF.subst hθ' a := by
      intro θ hθ w hw
      have hθ' : (θ.set Γ₀.slot (Term.move MV w).ent).OnC Ξ Δ :=
        ⟨⟨hθ.view.focus, hθ.view.bd, hθ.view.ok.reset hr₀ (by
          have := (Term.move MV w).ent_fits (Tree.Le.refl Δ.tree)
          rwa [hq] at this)⟩⟩
      refine ⟨hθ', ?_⟩
      have idΞ := (Ctx.Inc.refl Ξ).moves
      have idΔ := (Ctx.Inc.refl Δ).moves
      have key := WFF.move_subst hθ hθ' idΞ idΔ rfl (fun _ _ => rfl) (fun r hr => by
        change SubE.Moved (fun p => p) (fun r => r.name) (θ.root r)
          ((θ.set Γ₀.slot (Term.move MV w).ent).root r)
        by_cases e : r = Γ₀.slot
        · rw [e, hw, Subst.set_self]
          exact .tm w MV (fun _ _ => rfl) (fun _ _ => rfl)
        · rw [Subst.set_ne e]
          exact SubE.Moved.refl (fun _ _ => rfl) (hθ.view.ok.rootIn Δ.good hr)) a
      rw [eq_of_heq (WFF.move_fix idΞ rfl (fun _ _ => rfl) a)] at key
      exact eq_of_heq ((WFF.move_fix idΔ rfl (fun _ _ => rfl) _).symm.trans key)
    -- the atom with the slot abstracted, at the virtual target
    have hs : (θ₁.set Γ₀.slot (.ren (.root ⟨Δ.focus, .bnd Δ.sd⟩))).OnC Ξ
        (Δ.bind .base Tree.WfTy.base) :=
      ⟨⟨h₁.view.focus, h₁.view.bd, (h₁.view.ok.mono (Ctx.le_bind Δ .base .base)).reset hr₀
        ⟨by change Δ.focus = Γ₀.focus; rw [hq],
          (Δ.ty_slot .base .base).2⟩⟩⟩
    have comp : ∀ (θ : Subst σ) (hθ : θ.OnC Ξ Δ) (w : Term σ Δ.toView .base),
        θ.root Γ₀.slot = w.ent → (∀ r, r ≠ Γ₀.slot → θ.root r = θ₁.root r) →
        (WFF.subst hs a).inst w = WFF.subst hθ a := by
      intro θ hθ w hw hagr
      have hκ : (Subst.inst Δ w.ent).OnC (Δ.bind .base Tree.WfTy.base) Δ :=
        Subst.OnC.inst (Tree.Le.refl _) rfl rfl (w.ent_fits (.refl _))
      refine eq_of_heq (WFF.subst_subst a hs hκ hθ rfl (L := (Δ.bind .base .base).tree)
        (L' := Δ.tree) (fun _ hr => hr) (fun r hr => ?_)
        fun r hr => hκ.view.ok.rootIn Δ.good hr)
      by_cases e : r = Γ₀.slot
      · rw [e]
        unfold Subst.inst
        rw [Subst.set_self, hw]
        exact .ren _ (Subst.set_self _ _ _).symm
      · obtain ⟨x, hx⟩ := hren r hr e
        rw [Subst.set_ne e, hagr r e, hx]
        refine .ren x ?_
        obtain ⟨T, hT⟩ := hr
        have hf := h₁.view.ok.decl r T hT
        rw [hx] at hf
        have ht : Δ.tree.HasRoot x.rt := (Δ.good.ref hf.2).1.rt
        unfold Subst.inst
        rw [Subst.at_set fun e' => Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot _) Δ.focus
          (e' ▸ ht), Subst.at_id]
    have hc₁ := (swap θ₁ h₁ u hu).fst
    have ec₁ := (swap θ₁ h₁ u hu).snd
    have hc₂ := (swap θ₂ h₂ v hv).fst
    have ec₂ := (swap θ₂ h₂ v hv).snd
    have q₁ : (WFF.subst hs a).inst (Term.move MV u) = WFF.subst h₁ a := by
      rw [ec₁]
      exact comp _ hc₁ _ (Subst.set_self _ _ _) fun r e => Subst.set_ne e
    have q₂ : (WFF.subst hs a).inst (Term.move MV v) = WFF.subst h₂ a := by
      rw [ec₂]
      exact comp _ hc₂ _ (Subst.set_self _ _ _) fun r e => (Subst.set_ne e).trans (hag r e).symm
    -- carried to the sequent's tree, at the place of `X`
    have hp : C.tree.Has X.focus := hX.tree.sk.has _ X.here
    have K : Δ.Moves ρ (C.place X.focus hp) ν := N.toOn hX
    have e₁ : ((WFF.subst hs a).move (K.bind .base Tree.WfTy.base Tree.WfTy.base)).inst
        (Term.move K.view (Term.move MV u)) = (WFF.subst h₁ a).move K := by
      rw [← q₁, WFF.move_inst K (T := .base) (hT := Tree.WfTy.base) Tree.WfTy.base]
    have e₂ : ((WFF.subst hs a).move (K.bind .base Tree.WfTy.base Tree.WfTy.base)).inst
        (Term.move K.view (Term.move MV v)) = (WFF.subst h₂ a).move K := by
      rw [← q₂, WFF.move_inst K (T := .base) (hT := Tree.WfTy.base) Tree.WfTy.base]
    have hfX : X.focus = Γ₀.focus := N.view.focus.trans ((congrArg ρ hq).trans (hρ _ Γ₀.here))
    have eΓ : Γ₀.on C hΓ = C.place X.focus hp := Ctx.on_place hΓ hp hfX.symm
    have tm : ∀ w : Term σ Γ₀.toView .base, HEq (Term.move (Ctx.inc_on hΓ).moves.view w)
        (Term.move K.view (Term.move MV w)) := fun w =>
      (Term.move_move MV K.view (Ctx.inc_on hΓ).moves.view (congrArg Ctx.toView eΓ.symm)
        (fun p hp => hρ p hp) (fun r hr => hν r hr) w).symm
    have re : Hyp.Reads C E ⟨C.place X.focus hp,
        .eq (Term.move K.view (Term.move MV u)) (Term.move K.view (Term.move MV v))⟩ := by
      refine ⟨qE.hx, qE.eq.trans ?_⟩
      exact Hyp.eq_ext eΓ (tm u) (tm v)
    have ra : Hyp.Reads C ⟨X, (WFF.subst h₁ a).move N⟩ ⟨C.place X.focus hp,
        ((WFF.subst hs a).move (K.bind .base Tree.WfTy.base Tree.WfTy.base)).inst
          (Term.move K.view (Term.move MV u))⟩ := by
      rw [e₁]
      exact ⟨hX, Sigma.ext rfl (WFF.move_move N (Ctx.inc_on hX).moves K rfl (fun _ _ => rfl)
        (fun _ _ => rfl) _)⟩
    have d : Der.Raw σ k C (⟨C.place X.focus hp,
        ((WFF.subst hs a).move (K.bind .base Tree.WfTy.base Tree.WfTy.base)).inst
          (Term.move K.view (Term.move MV v))⟩ :: L) R := by
      rw [e₂]
      exact .ax ((ha.subst h₂).move K) List.mem_cons_self hr
        (Hyp.Same.moved (Ctx.place_in C _ hp) hX K N)
    exact .repl ((ha.subst hs).move _) _ _ hE hl re ra d
  · have hq' : Γ₀.slot.pos ≠ Ξ.toView.focus := fun e => hq (h₁.view.focus.trans e.symm)
    have eqa : WFF.subst h₁ a = WFF.subst h₂ a := by
      cases a with
      | atom ρa =>
          simp only [WFF.subst]
          rw [Rel.subst_away h₁.view h₂.view hr₀ hq' hag ρa]
      | eq a₁ a₂ =>
          simp only [WFF.subst]
          rw [Term.subst_away hag h₁.view h₂.view hr₀ hq' a₁ rfl,
            Term.subst_away hag h₁.view h₂.view hr₀ hq' a₂ rfl]
      | _ => exact ha.elim
    rw [eqa] at hl
    exact .ax ((ha.subst h₂).move N) hl hr (Hyp.Same.refl hX)

end Der.Raw

/-! ## The induction -/

/-- A hypothesis moved into a context reads as moved into its place on the tree. -/
theorem Hyp.reads_move {Δ X C : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Δ.Moves ρ X ν)
    (hX : X.In C) (F : WFF σ Δ) :
    Hyp.Reads C ⟨X, F.move N⟩ ⟨X.on C hX, F.move (N.toOn hX)⟩ :=
  ⟨hX, Sigma.ext rfl (WFF.move_move N (Ctx.inc_on hX).moves (N.toOn hX) rfl (fun _ _ => rfl)
    (fun _ _ => rfl) F)⟩

/-- Every hypothesis is its own image along the identity. -/
theorem Hyp.Moved.self (x : Hyp σ) : Hyp.Moved (fun p => p) (fun r => r.name) x x :=
  ⟨(Ctx.Inc.refl x.1).moves,
    (eq_of_heq (WFF.move_fix (Ctx.Inc.refl x.1).moves rfl (fun _ _ => rfl) x.2)).symm⟩

theorem Hyps.Moved.self (H : List (Hyp σ)) : Hyps.Moved (fun p => p) (fun r => r.name) H H :=
  fun x hx => ⟨x, hx, Hyp.Moved.self x⟩

/-- Every hypothesis is its own image along the identity, given. -/
def Hyps.MovedD.self (H : List (Hyp σ)) : Hyps.MovedD (fun p => p) (fun r => r.name) H H :=
  fun x hx => ⟨x, hx, Hyp.Moved.self x⟩

/-- ⭐**The invariant of replacement**: two substitutions that agree off the slot, the first
    sending the other roots to addresses; the slot of the base type in the source; the original
    context in the virtual target, and the map from the target into the sequent's tree fixing it;
    the original context and the target's image on the tree. -/
structure ReplInv (Γ₀ Ξ Δ C X : Ctx) (θ₁ θ₂ : Subst σ) (ρ : Pos → Pos) (ν : Root → Name) :
    Prop where
  agree : ∀ r, r ≠ Γ₀.slot → θ₁.root r = θ₂.root r
  ren : ∀ r, Ξ.tree.HasRoot r → r ≠ Γ₀.slot → ∃ w, θ₁.root r = .ren w
  slot : Ξ.tree.entry Γ₀.slot = some .base
  sub : Tree.Moves (fun p => p) Γ₀.tree Δ.tree (fun r => r.name)
  hρ : ∀ p, Γ₀.tree.Has p → ρ p = p
  hν : ∀ r, Γ₀.tree.HasRoot r → ν r = r.name
  hΓ : Γ₀.In C
  hX : X.In C

namespace ReplInv

variable {Γ₀ Ξ Δ C X : Ctx} {θ₁ θ₂ : Subst σ} {ρ : Pos → Pos} {ν : Root → Name}

theorem swap (I : ReplInv Γ₀ Ξ Δ C X θ₁ θ₂ ρ ν) : ReplInv Γ₀ Ξ Δ C X θ₂ θ₁ ρ ν :=
  ⟨fun r e => (I.agree r e).symm,
    fun r hr e => (I.ren r hr e).imp fun _ h => (I.agree r e).symm.trans h,
    I.slot, I.sub, I.hρ, I.hν, I.hΓ, I.hX⟩

end ReplInv

/-- The pair of entries at the slot: `s` and `t`, either way round, saying which (data, so that
    replacement is an algorithm). -/
def ReplPair {Γ₀ : Ctx} (s t : Term σ Γ₀.toView .base) (θ₁ θ₂ : Subst σ) : Type :=
  PSum (θ₁.root Γ₀.slot = s.ent ∧ θ₂.root Γ₀.slot = t.ent)
    (θ₁.root Γ₀.slot = t.ent ∧ θ₂.root Γ₀.slot = s.ent)

def ReplPair.swap {Γ₀ : Ctx} {s t : Term σ Γ₀.toView .base} {θ₁ θ₂ : Subst σ}
    (h : ReplPair s t θ₁ θ₂) : ReplPair s t θ₂ θ₁ :=
  match h with
  | .inl h => .inr ⟨h.2, h.1⟩
  | .inr h => .inl ⟨h.2, h.1⟩

/-- The slot is not a new free root. -/
theorem Ctx.slot_ne_newRoot (Γ₀ Ξ : Ctx) : Γ₀.slot ≠ Ξ.newRoot := fun e => by
  have := congrArg Root.name e
  cases this

def ReplPair.newRoot {Γ₀ : Ctx} {s t : Term σ Γ₀.toView .base} {θ₁ θ₂ : Subst σ}
    (P : ReplPair s t θ₁ θ₂) (Ξ : Ctx) {e e' : SubE σ} :
    ReplPair s t (θ₁.set Ξ.newRoot e) (θ₂.set Ξ.newRoot e') := by
  unfold ReplPair
  rw [Subst.set_ne (Ctx.slot_ne_newRoot Γ₀ Ξ), Subst.set_ne (Ctx.slot_ne_newRoot Γ₀ Ξ)]
  exact P

/-- The invariant under a new free root, on both sides. -/
theorem ReplInv.newRoot {Γ₀ Ξ Δ C X : Ctx} {θ₁ θ₂ : Subst σ} {ρ : Pos → Pos} {ν : Root → Name}
    (I : ReplInv Γ₀ Ξ Δ C X θ₁ θ₂ ρ ν) {T : Ty} (hT : Ξ.toView.WfTy T)
    (hTΔ : Δ.toView.WfTy T) {Λ : Ctx} {T' : Ty} (hTK : Λ.toView.WfTy T')
    (hCD : C.In (Λ.addEntry T' hTK)) :
    ReplInv Γ₀ (Ξ.addEntry T hT) (Δ.addEntry T hTΔ) (Λ.addEntry T' hTK) (Λ.addEntry T' hTK)
      (θ₁.set Ξ.newRoot (.ren (.root Δ.newRoot))) (θ₂.set Ξ.newRoot (.ren (.root Δ.newRoot)))
      ρ (Δ.freshNames Λ ν) := by
  refine ⟨fun r e => ?_, fun r hr e => ?_, (Ξ.le_addEntry T hT).entry I.slot,
    I.sub.trans_le (Δ.le_addEntry T hTΔ), I.hρ,
    fun r hr => (Ctx.freshNames_ne (Γ' := Λ) (ν := ν) (r := r) (I.sub.hasRoot hr)).trans
      (I.hν r hr), I.hΓ.trans hCD, Ctx.In.refl _⟩
  · by_cases e' : r = Ξ.newRoot
    · rw [e', Subst.set_self, Subst.set_self]
    · rw [Subst.set_ne e', Subst.set_ne e', I.agree r e]
  · by_cases e' : r = Ξ.newRoot
    · exact ⟨_, by rw [e', Subst.set_self]⟩
    · rw [Subst.set_ne e']
      refine I.ren r ?_ e
      obtain ⟨U, hU⟩ := hr
      rcases Ctx.entry_addEntry_cases Ξ T hT hU with ⟨rfl, -⟩ | h
      · exact absurd rfl e'
      · exact ⟨U, h⟩

namespace Der.Raw

/-- Replacement at an atom, either way round: the equation is turned round by reflexivity and
    replacement first. -/
def replAtomPD {k : Bool} {Γ₀ : Ctx} (s t : Term σ Γ₀.toView .base) {Ξ Δ C X : Ctx}
    (a : WFF σ Ξ) (ha : a.IsAtom) {θ₁ θ₂ : Subst σ} {ρ : Pos → Pos} {ν : Root → Name}
    (h₁ : θ₁.OnC Ξ Δ) (h₂ : θ₂.OnC Ξ Δ) (N : Δ.Moves ρ X ν)
    {L R : List (Hyp σ)} (I : ReplInv Γ₀ Ξ Δ C X θ₁ θ₂ ρ ν) (P : ReplPair s t θ₁ θ₂)
    (he : ⟨Γ₀, .eq s t⟩ ∈ L) (hl : ⟨X, (WFF.subst h₁ a).move N⟩ ∈ L)
    (hr : ⟨X, (WFF.subst h₂ a).move N⟩ ∈ R) : Der.Raw σ k C L R := by
  rcases P with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact replAtomD s t I.hΓ he (Hyp.Same.refl I.hΓ) a ha I.agree hu hv I.ren I.slot h₁ h₂
      I.hρ I.hν N I.hX hl hr
  · have hΓ := I.hΓ
    have ho := Ctx.on_in Γ₀ C hΓ
    have self : ∀ φ : WFF σ (Γ₀.on C hΓ), Hyp.Reads C ⟨Γ₀.on C hΓ, φ⟩ ⟨Γ₀.on C hΓ, φ⟩ :=
      fun φ => ⟨ho, Sigma.ext rfl (heq_of_eq (WFF.wk_self (Ctx.inc_on ho) φ))⟩
    let s' := Term.move (Ctx.inc_on hΓ).moves.view s
    let t' := Term.move (Ctx.inc_on hΓ).moves.view t
    have d := replAtomD (k := k) t s hΓ
      (L := ⟨Γ₀.on C hΓ, .eq t' s'⟩ :: ⟨Γ₀.on C hΓ, .eq s' s'⟩ :: L)
      List.mem_cons_self ⟨ho, hΓ, (self _).eq⟩ a ha I.agree hu hv I.ren I.slot h₁ h₂ I.hρ I.hν
      N I.hX (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl)) hr
    have d' : Der.Raw σ k C (⟨Γ₀.on C hΓ, (WFF.eqSlotL (Γ₀.on C hΓ) s').inst t'⟩ ::
        ⟨Γ₀.on C hΓ, .eq s' s'⟩ :: L) R := by rw [WFF.inst_eqSlotL]; exact d
    exact .refl hΓ s' (.repl (Γ := Γ₀.on C hΓ) (φ := WFF.eqSlotL (Γ₀.on C hΓ) s') trivial s' t'
      (List.mem_cons_of_mem _ he) List.mem_cons_self ⟨hΓ, rfl⟩
      (by rw [WFF.inst_eqSlotL]; exact self _) d')

/-- ⭐⭐**Replacement, by induction on the formula**: hypotheses that substitute `s` and `t` at
    the slot on either side, with `s = t` among the hypotheses. -/
def replAuxD {k : Bool} {Γ₀ : Ctx} (s t : Term σ Γ₀.toView .base) : ∀ (n : ℕ) {Ξ Δ C X : Ctx}
    (ψ : WFF σ Ξ) {θ₁ θ₂ : Subst σ} {ρ : Pos → Pos} {ν : Root → Name} (h₁ : θ₁.OnC Ξ Δ)
    (h₂ : θ₂.OnC Ξ Δ) (N : Δ.Moves ρ X ν) {L R : List (Hyp σ)},
    ψ.sz < n → ReplInv Γ₀ Ξ Δ C X θ₁ θ₂ ρ ν → ReplPair s t θ₁ θ₂ → HypsIn L C → HypsIn R C →
    ⟨Γ₀, .eq s t⟩ ∈ L → ⟨X, (WFF.subst h₁ ψ).move N⟩ ∈ L → ⟨X, (WFF.subst h₂ ψ).move N⟩ ∈ R →
    Der.Raw σ k C L R
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, _, _, _, _, _, _, _ =>
      absurd hn (Nat.not_lt_zero _)
  | n + 1, Ξ, Δ, C, X, ψ, θ₁, θ₂, ρ, ν, h₁, h₂, N, L, R, hn, I, P, hL, hR, he, hl, hr => by
      have hX := I.hX
      cases ψ with
      | atom ρa => exact replAtomPD s t (.atom ρa) trivial h₁ h₂ N I P he hl hr
      | eq a₁ a₂ => exact replAtomPD s t (.eq a₁ a₂) trivial h₁ h₂ N I P he hl hr
      | top => exact .topR hr
      | bot => exact .botL hl
      | and a c =>
          have hsz : a.sz < n ∧ c.sz < n := by
            simp only [WFF.sz] at hn; exact ⟨by omega, by omega⟩
          have d₁ := replAuxD (k := k) s t n a h₁ h₂ N
            (L := ⟨X, (WFF.subst h₁ a).move N⟩ :: ⟨X, (WFF.subst h₁ c).move N⟩ :: L)
            (R := ⟨X, (WFF.subst h₂ a).move N⟩ :: R) hsz.1 I P ((hL.cons hX).cons hX)
            (hR.cons hX) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)) List.mem_cons_self
            List.mem_cons_self
          have d₂ := replAuxD (k := k) s t n c h₁ h₂ N
            (L := ⟨X, (WFF.subst h₁ a).move N⟩ :: ⟨X, (WFF.subst h₁ c).move N⟩ :: L)
            (R := ⟨X, (WFF.subst h₂ c).move N⟩ :: R) hsz.2 I P ((hL.cons hX).cons hX)
            (hR.cons hX) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          exact .andR hr (.andL hl d₁) (.andL hl d₂)
      | or a c =>
          have hsz : a.sz < n ∧ c.sz < n := by
            simp only [WFF.sz] at hn; exact ⟨by omega, by omega⟩
          have d₁ := replAuxD (k := k) s t n a h₁ h₂ N
            (L := ⟨X, (WFF.subst h₁ a).move N⟩ :: L)
            (R := ⟨X, (WFF.subst h₂ a).move N⟩ :: ⟨X, (WFF.subst h₂ c).move N⟩ :: R) hsz.1 I P
            (hL.cons hX) ((hR.cons hX).cons hX) (List.mem_cons_of_mem _ he) List.mem_cons_self
            List.mem_cons_self
          have d₂ := replAuxD (k := k) s t n c h₁ h₂ N
            (L := ⟨X, (WFF.subst h₁ c).move N⟩ :: L)
            (R := ⟨X, (WFF.subst h₂ a).move N⟩ :: ⟨X, (WFF.subst h₂ c).move N⟩ :: R) hsz.2 I P
            (hL.cons hX) ((hR.cons hX).cons hX) (List.mem_cons_of_mem _ he) List.mem_cons_self
            (List.mem_cons_of_mem _ List.mem_cons_self)
          exact .orR hr (.orL hl d₁ d₂)
      | imp a c =>
          have hsz : a.sz < n ∧ c.sz < n := by
            simp only [WFF.sz] at hn; exact ⟨by omega, by omega⟩
          have d₁ := replAuxD (k := k) s t n a h₂ h₁ N
            (L := ⟨X, (WFF.subst h₂ a).move N⟩ :: L)
            (R := ⟨X, (WFF.subst h₁ a).move N⟩ :: ⟨X, (WFF.subst h₂ c).move N⟩ :: R) hsz.1
            I.swap P.swap (hL.cons hX) ((hR.cons hX).cons hX) (List.mem_cons_of_mem _ he)
            List.mem_cons_self List.mem_cons_self
          have d₂ := replAuxD (k := k) s t n c h₁ h₂ N
            (L := ⟨X, (WFF.subst h₁ c).move N⟩ :: ⟨X, (WFF.subst h₂ a).move N⟩ :: L)
            (R := ⟨X, (WFF.subst h₂ c).move N⟩ :: R) hsz.2 I P ((hL.cons hX).cons hX)
            (hR.cons hX) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)) List.mem_cons_self
            List.mem_cons_self
          exact .impR hr (.impL (List.mem_cons_of_mem _ hl) d₁ d₂)
      | goto t₀ ha φ =>
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          have ha₁ : Δ.tree.Arrow Δ.focus t₀ := h₁.view.arrow ha
          have ha' : X.tree.Arrow X.focus (ρ t₀) := N.view.focus ▸ N.view.tree.arrow ha₁
          have hXg := Ctx.goto_in hX _ ha'
          have I' : ReplInv Γ₀ (Ξ.goto t₀ ha) (Δ.goto t₀ ha₁) C (X.goto (ρ t₀) ha') θ₁ θ₂ ρ ν :=
            ⟨I.agree, I.ren, I.slot, I.sub, I.hρ, I.hν, I.hΓ, hXg⟩
          have d := replAuxD (k := k) s t n φ (h₁.goto t₀ ha ha₁) (h₂.goto t₀ ha ha₁)
            (N.goto t₀ ha₁ ha')
            (L := ⟨X.goto (ρ t₀) ha', (WFF.subst (h₁.goto t₀ ha ha₁) φ).move
              (N.goto t₀ ha₁ ha')⟩ :: L)
            (R := ⟨X.goto (ρ t₀) ha', (WFF.subst (h₂.goto t₀ ha ha₁) φ).move
              (N.goto t₀ ha₁ ha')⟩ :: R)
            hsz I' P (hL.cons hXg) (hR.cons hXg) (List.mem_cons_of_mem _ he) List.mem_cons_self
            List.mem_cons_self
          exact .gotoR hr (.gotoL hl d)
      | all T hT φ =>
          have hsz : φ.instEta.sz < n := by
            rw [WFF.sz_instEta]; simp only [WFF.sz] at hn; omega
          have K := N.toOn hX
          have hTΔ : Δ.toView.WfTy T := h₁.view.wfTy hT
          have hTK := K.wfTy hTΔ
          have hCD : C.In ((X.on C hX).addEntry _ hTK) :=
            Ctx.in_addEntry (Γ := X.on C hX) (C := C) rfl _ hTK
          have hXD := hX.trans hCD
          have KD := N.toOn hXD
          have K' := K.addEntry T hTΔ hTK
          have h₁' : (θ₁.set Ξ.newRoot (.ren (.root Δ.newRoot))).OnC (Ξ.addEntry T hT)
              (Δ.addEntry T hTΔ) :=
            ⟨⟨h₁.view.focus, h₁.view.bd, h₁.view.ok.addEntry h₁.view.focus T hT hTΔ⟩⟩
          have h₂' : (θ₂.set Ξ.newRoot (.ren (.root Δ.newRoot))).OnC (Ξ.addEntry T hT)
              (Δ.addEntry T hTΔ) :=
            ⟨⟨h₂.view.focus, h₂.view.bd, h₂.view.ok.addEntry h₂.view.focus T hT hTΔ⟩⟩
          have eR : ((WFF.subst (h₂.bind T hT hTΔ) φ).move (K.bind T hTΔ hTK)).instFresh =
              (WFF.subst h₂' φ.instEta).move K' := by
            rw [← WFF.instEta_eq_instFresh, WFF.subst_instEta h₂ φ h₂', WFF.move_instEta K hTK]
          have eL : ((WFF.subst (h₁.bind T hT hTΔ) φ).move (KD.bind T hTΔ (KD.wfTy hTΔ))).inst
              (Term.freshEta (σ := σ) (X.on C hX) _ hTK) =
              (WFF.subst h₁' φ.instEta).move K' := by
            rw [WFF.subst_instEta h₁ φ h₁',
              WFF.move_instEta_inst K hTK (KD.bind T hTΔ (KD.wfTy hTΔ))]
          have I' := I.newRoot hT hTΔ hTK hCD
          have d := replAuxD (k := k) s t n φ.instEta h₁' h₂' K'
            (L := ⟨_, (WFF.subst h₁' φ.instEta).move K'⟩ :: L)
            (R := ⟨_, (WFF.subst h₂' φ.instEta).move K'⟩ :: R) hsz I' (P.newRoot Ξ)
            ((hL.mono hCD).cons (Ctx.In.refl _)) ((hR.mono hCD).cons (Ctx.In.refl _))
            (List.mem_cons_of_mem _ he) List.mem_cons_self List.mem_cons_self
          have d₁ : Der.Raw σ k ((X.on C hX).addEntry _ hTK) (⟨X.on _ hXD,
              ((WFF.subst (h₁.bind T hT hTΔ) φ).move (KD.bind T hTΔ (KD.wfTy hTΔ))).inst
                (Term.freshEta (σ := σ) (X.on C hX) _ hTK)⟩ :: L)
              (⟨_, ((WFF.subst (h₂.bind T hT hTΔ) φ).move (K.bind T hTΔ hTK)).instFresh⟩ :: R) := by
            rw [eL, eR]; exact d
          exact .allR hr (Hyp.reads_move N hX (WFF.subst h₂ (.all T hT φ)))
            (.allL hl (Hyp.reads_move N hXD (WFF.subst h₁ (.all T hT φ))) _ d₁)
      | ex T hT φ =>
          have hsz : φ.instEta.sz < n := by
            rw [WFF.sz_instEta]; simp only [WFF.sz] at hn; omega
          have K := N.toOn hX
          have hTΔ : Δ.toView.WfTy T := h₁.view.wfTy hT
          have hTK := K.wfTy hTΔ
          have hCD : C.In ((X.on C hX).addEntry _ hTK) :=
            Ctx.in_addEntry (Γ := X.on C hX) (C := C) rfl _ hTK
          have hXD := hX.trans hCD
          have KD := N.toOn hXD
          have K' := K.addEntry T hTΔ hTK
          have h₁' : (θ₁.set Ξ.newRoot (.ren (.root Δ.newRoot))).OnC (Ξ.addEntry T hT)
              (Δ.addEntry T hTΔ) :=
            ⟨⟨h₁.view.focus, h₁.view.bd, h₁.view.ok.addEntry h₁.view.focus T hT hTΔ⟩⟩
          have h₂' : (θ₂.set Ξ.newRoot (.ren (.root Δ.newRoot))).OnC (Ξ.addEntry T hT)
              (Δ.addEntry T hTΔ) :=
            ⟨⟨h₂.view.focus, h₂.view.bd, h₂.view.ok.addEntry h₂.view.focus T hT hTΔ⟩⟩
          have eL : ((WFF.subst (h₁.bind T hT hTΔ) φ).move (K.bind T hTΔ hTK)).instFresh =
              (WFF.subst h₁' φ.instEta).move K' := by
            rw [← WFF.instEta_eq_instFresh, WFF.subst_instEta h₁ φ h₁', WFF.move_instEta K hTK]
          have eR : ((WFF.subst (h₂.bind T hT hTΔ) φ).move (KD.bind T hTΔ (KD.wfTy hTΔ))).inst
              (Term.freshEta (σ := σ) (X.on C hX) _ hTK) =
              (WFF.subst h₂' φ.instEta).move K' := by
            rw [WFF.subst_instEta h₂ φ h₂',
              WFF.move_instEta_inst K hTK (KD.bind T hTΔ (KD.wfTy hTΔ))]
          have I' := I.newRoot hT hTΔ hTK hCD
          have d := replAuxD (k := k) s t n φ.instEta h₁' h₂' K'
            (L := ⟨_, (WFF.subst h₁' φ.instEta).move K'⟩ :: L)
            (R := ⟨_, (WFF.subst h₂' φ.instEta).move K'⟩ :: R) hsz I' (P.newRoot Ξ)
            ((hL.mono hCD).cons (Ctx.In.refl _)) ((hR.mono hCD).cons (Ctx.In.refl _))
            (List.mem_cons_of_mem _ he) List.mem_cons_self List.mem_cons_self
          have d₁ : Der.Raw σ k ((X.on C hX).addEntry _ hTK)
              (⟨_, ((WFF.subst (h₁.bind T hT hTΔ) φ).move (K.bind T hTΔ hTK)).instFresh⟩ :: L)
              (⟨X.on _ hXD,
              ((WFF.subst (h₂.bind T hT hTΔ) φ).move (KD.bind T hTΔ (KD.wfTy hTΔ))).inst
                (Term.freshEta (σ := σ) (X.on C hX) _ hTK)⟩ :: R) := by
            rw [eL, eR]; exact d
          exact .exL hl (Hyp.reads_move N hX (WFF.subst h₁ (.ex T hT φ)))
            (.exR hr (Hyp.reads_move N hXD (WFF.subst h₂ (.ex T hT φ))) _ d₁)
      | nu m hm φ =>
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          have K := N.toOn hX
          have hmΔ : Δ.tree.Has m := h₁.view.ok.sk.has m hm
          have hmK : (X.on C hX).tree.Has (ρ m) := K.has hmΔ
          have hCD : C.In ((X.on C hX).nu (ρ m) hmK) :=
            Ctx.in_nu (Γ := X.on C hX) (C := C) rfl _ hmK
          have hXD := hX.trans hCD
          have KD := N.toOn hXD
          have K' := K.nu m hmΔ
          have ha := (X.on C hX).arrow_nu (ρ m) hmK
          have eq : ((WFF.subst (h₁.nu m hm hmΔ) φ).move (KD.nu m hmΔ)).move
              ((X.on _ hXD).nuE (ρ m) (KD.has hmΔ) ha) =
              (WFF.subst (h₁.nu m hm hmΔ) φ).move K' := by
            refine eq_of_heq (WFF.move_move _ _ _ rfl (fun p hp => ?_) (fun _ _ => rfl) _)
            rcases Tree.has_add hp with rfl | hp
            · rw [upd_self, upd_self, upd_self]
            · have e₁ := Δ.toView.ne_newAt hp m
              have e₂ := (X.on _ hXD).toView.ne_newAt (KD.has hp) (ρ m)
              rw [upd_ne e₁, upd_ne e₁, upd_ne e₂]
          have I' : ReplInv Γ₀ (Ξ.nu m hm) (Δ.nu m hmΔ) ((X.on C hX).nu (ρ m) hmK)
              ((X.on C hX).nu (ρ m) hmK) θ₁ θ₂ (upd ρ (Δ.newAt m) ((X.on C hX).newAt (ρ m))) ν :=
            ⟨I.agree, fun r hr e => I.ren r (Tree.hasRoot_add hr) e,
              (Ξ.inc_nu m hm).tree.entry I.slot, I.sub.trans_le (Δ.inc_nu m hmΔ).tree,
              fun p hp => (upd_ne (Δ.toView.ne_newAt (I.sub.has hp) m)).trans (I.hρ p hp),
              I.hν, I.hΓ.trans hCD, Ctx.In.refl _⟩
          have d := replAuxD (k := k) s t n φ (h₁.nu m hm hmΔ) (h₂.nu m hm hmΔ) K'
            (L := ⟨X.on _ hXD, ((WFF.subst (h₁.nu m hm hmΔ) φ).move (KD.nu m hmΔ)).move
              ((X.on _ hXD).nuE (ρ m) (KD.has hmΔ) ha)⟩ :: L)
            (R := ⟨_, (WFF.subst (h₂.nu m hm hmΔ) φ).move K'⟩ :: R) hsz I' P
            ((hL.mono hCD).cons (Ctx.on_in _ _ hXD)) ((hR.mono hCD).cons (Ctx.In.refl _))
            (List.mem_cons_of_mem _ he) (by rw [← eq]; exact List.mem_cons_self)
            List.mem_cons_self
          exact .nuR hr (Hyp.reads_move N hX (WFF.subst h₂ (.nu m hm φ)))
            (.nuL hl (Hyp.reads_move N hXD (WFF.subst h₁ (.nu m hm φ))) ha d)
      | opn y hy φ =>
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          have hr₀ : ∀ T, Ξ.tree.entry Γ₀.slot = some T → T = .base := fun T h => by
            rw [I.slot] at h
            exact (Option.some.inj h).symm
          have ew : θ₁.wit y = θ₂.wit y := by
            obtain ⟨Z, hZ⟩ := hy
            exact congrArg SubE.wIdx (Subst.at_congr y (I.agree _ (Tree.Wit.rt_ne hr₀ hZ)))
          have hw : ∃ Z, Δ.tree.Wit (θ₁.wit y) Z := h₁.view.wit hy
          have h₁o : θ₁.OnC (Ξ.openW y hy) (Δ.openW _ hw) := h₁.openW y hy hw
          have h₂o : θ₂.OnC (Ξ.openW y hy) (Δ.openW _ hw) := ⟨h₂.view.openW y hy ew.symm hw⟩
          have e₂ : WFF.subst h₂ (.opn y hy φ) = .opn _ hw (WFF.subst h₂o φ) := by
            have key : ∀ (w : Addr) (e : θ₂.wit y = w) (hw' : ∃ Z, Δ.tree.Wit w Z)
                (h' : θ₂.OnC (Ξ.openW y hy) (Δ.openW w hw')),
                WFF.subst h₂ (.opn y hy φ) = .opn w hw' (WFF.subst h' φ) := by
              intro w e hw' h'
              subst e
              rfl
            exact key _ ew.symm hw h₂o
          rw [e₂] at hr
          have K := N.toOn hX
          have hwK : ∃ Z, (X.on C hX).tree.Wit ((θ₁.wit y).move ρ ν) Z :=
            hw.elim fun _ hZ => ⟨_, K.view.tree.wit hZ⟩
          have hCD : C.In ((X.on C hX).openW _ hwK) :=
            Ctx.in_openW (Γ := X.on C hX) (C := C) rfl _ hwK
          have hXD := hX.trans hCD
          have KD := N.toOn hXD
          have hwD : ∃ Z, (X.on _ hXD).tree.Wit ((θ₁.wit y).move ρ ν) Z :=
            hw.elim fun _ hZ => ⟨_, KD.view.tree.wit hZ⟩
          have ho : (X.on _ hXD).tree.Opened ((θ₁.wit y).move ρ ν) :=
            hwK.elim fun _ hZ => hZ.opened_openW
          have K' := K.openW _ hw hwK
          have KE := KD.openW _ hw hwD
          have iDE := (X.on _ hXD).inc_openW _ hwD
          have hDE : ((X.on C hX).openW _ hwK).In ((X.on _ hXD).openW _ hwD) := iDE.in
          have I' : ReplInv Γ₀ (Ξ.openW y hy) (Δ.openW _ hw) ((X.on C hX).openW _ hwK)
              ((X.on C hX).openW _ hwK) θ₁ θ₂ ρ ν :=
            ⟨I.agree, fun r hr e => I.ren r (Tree.hasRoot_openW hr) e,
              (Tree.le_openW _ _).entry I.slot, I.sub.trans_le (Tree.le_openW _ _), I.hρ, I.hν,
              I.hΓ.trans hCD, Ctx.In.refl _⟩
          have hL' : HypsIn (⟨_, (WFF.subst h₁o φ).move K'⟩ :: L) ((X.on C hX).openW _ hwK) :=
            (hL.mono hCD).cons (Ctx.In.refl _)
          have hR' : HypsIn (⟨_, (WFF.subst h₂o φ).move K'⟩ :: R) ((X.on C hX).openW _ hwK) :=
            (hR.mono hCD).cons (Ctx.In.refl _)
          have d := replAuxD (k := k) s t n φ h₁o h₂o K' hsz I' P hL' hR'
            (List.mem_cons_of_mem _ he) List.mem_cons_self List.mem_cons_self
          -- the right side opened again: the derivation carried into the larger tree
          have d' := Der.Raw.mapD d (Tree.Moves.of_le (Tree.le_openW _ _)) hDE.sd hL' hR'
            (hL'.mono hDE) (((hR.mono hCD).mono hDE).cons (Ctx.In.refl _))
            (Hyps.MovedD.self _)
            (Hyps.ImgD.cons (Hyp.Moved.of iDE.moves (eq_of_heq (WFF.move_move K' iDE.moves KE
              rfl (fun _ _ => rfl) (fun _ _ => rfl) (WFF.subst h₂o φ))).symm)
              (Hyps.MovedD.self R))
          exact .opnL hl (Hyp.reads_move N hX (WFF.subst h₁ (.opn y hy φ)))
            (.opnR hr (Hyp.reads_move N hXD (.opn _ hw (WFF.subst h₂o φ))) ho d')

/-- ⭐⭐**Replacement at every formula, cut-free**, as an algorithm: from `φ(s)` and `s = t`,
    `φ(t)`. -/
def replGenD {k : Bool} {Γ : Ctx} (φ : WFF σ (Γ.bind .base Tree.WfTy.base))
    (s t : Term σ Γ.toView .base) :
    Der.Raw σ k Γ [⟨Γ, φ.inst s⟩, ⟨Γ, .eq s t⟩] [⟨Γ, φ.inst t⟩] := by
  have idM : Γ.Moves (fun p => p) Γ (fun r => r.name) := (Ctx.Inc.refl Γ).moves
  have e : ∀ u : Term σ Γ.toView .base, (φ.inst u).move idM = φ.inst u := fun u =>
    eq_of_heq (WFF.move_fix idM rfl (fun _ _ => rfl) _)
  have I : ReplInv Γ (Γ.bind .base Tree.WfTy.base) Γ Γ Γ (Subst.inst Γ s.ent)
      (Subst.inst Γ t.ent) (fun p => p) (fun r => r.name) :=
    ⟨fun r e => by unfold Subst.inst; rw [Subst.set_ne e, Subst.set_ne e],
      fun r _ e => ⟨.root r, by unfold Subst.inst; rw [Subst.set_ne e]; rfl⟩,
      (Γ.ty_slot .base Tree.WfTy.base).2, Tree.Moves.of_le (Tree.Le.refl _), fun _ _ => rfl,
      fun _ _ => rfl, Ctx.In.refl _, Ctx.In.refl _⟩
  have hR : HypsIn [(⟨Γ, φ.inst t⟩ : Hyp σ)] Γ := fun x hx => by
    rw [List.mem_singleton.mp hx]
    exact Ctx.In.refl _
  exact replAuxD s t _ φ (Subst.OnC.inst (Tree.Le.refl _) rfl rfl (s.ent_fits (.refl _)))
    (Subst.OnC.inst (Tree.Le.refl _) rfl rfl (t.ent_fits (.refl _))) idM (Nat.lt_succ_self _) I
    (.inl ⟨Subst.set_self _ _ _, Subst.set_self _ _ _⟩) HypsIn.pair hR
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (by change (⟨Γ, (φ.inst s).move idM⟩ : Hyp σ) ∈ _; rw [e]; exact List.mem_cons_self)
    (by change (⟨Γ, (φ.inst t).move idM⟩ : Hyp σ) ∈ _; rw [e]; exact List.mem_cons_self)

/-- ⭐⭐**Replacement at every formula, cut-free**: from `φ(s)` and `s = t`, `φ(t)`. -/
theorem replGen {k : Bool} {Γ : Ctx} (φ : WFF σ (Γ.bind .base Tree.WfTy.base))
    (s t : Term σ Γ.toView .base) :
    Nonempty (Der.Raw σ k Γ [⟨Γ, φ.inst s⟩, ⟨Γ, .eq s t⟩] [⟨Γ, φ.inst t⟩]) :=
  ⟨replGenD φ s t⟩

end Der.Raw

end V14
