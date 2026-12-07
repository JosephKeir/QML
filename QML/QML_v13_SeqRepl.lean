import QML.QML_v13_SeqId
import QML.QML_v13_SeqSubst
import QML.QML_v13_LeibCong

/-!
# QML v13 — replacement in tree sequents

Spec §5.19, step 4.  `repl` replaces in atoms only; replacement in every formula is derived,
cut-free (`Der.replGen`), as natural deduction's Leibniz is (`Proof.leib`): two substitutions that
differ only at one slot of the base type (`s` on the left, `t` on the right) send a formula to two
hypotheses that are derivable from each other, given `s = t`.  The induction keeps a **virtual
target**: both sides are the substituted formula moved into the sequent's tree along the same map
of positions, so each rule's step is a step of the formula, and only atoms meet the equation
(`repl`, then `ax`; an atom away from the slot's world does not see it, `Term.subst_away`).  The
equation is read at the atom's place through the place with no route (`Ctx.lone`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## A base slot away from the focus is unused -/

/-- An address on a root of the base type is the root itself. -/
theorem Tree.Ref.base {L : Tree} {r₀ : Root} (hr₀ : ∀ e, L.entry r₀ = some e → e = .decl .Var) :
    ∀ {v : VarSymb} {T : VarType}, L.Ref v T → v.rt = r₀ → v = .root r₀ ∧ T = .Var
  | .root r, T, h, e => by
      subst e
      rcases h with h | ⟨h, -⟩
      · cases hr₀ _ h; exact ⟨rfl, rfl⟩
      · cases hr₀ _ h
  | .step v .fst, _, ⟨_, h⟩, e => absurd (Tree.Ref.base hr₀ h e).2 (by simp)
  | .step v .snd, _, ⟨_, h⟩, e => absurd (Tree.Ref.base hr₀ h e).2 (by simp)
  | .step v (.box _), _, h, e => absurd (Tree.Ref.base hr₀ h.1 e).2 (by simp)
  | .step v (.dia _), _, h, e => absurd (Tree.Ref.base hr₀ h.1 e).2 (by simp)

/-- A root's entry, after a new branch. -/
theorem View.entry_push_of {V : View} {f : Bool} {r : Root} {e : Entry}
    (h : (V.push f).tree.entry r = some e) : V.tree.entry r = some e := (Tree.entry_add h).2

/-- A root's entry, after a witness is opened. -/
theorem View.entry_openW_of {V : View} {y : VarSymb} {hy : ∃ X, V.Wit y X} {r : Root} {e : Entry}
    (h : (V.openW y hy).tree.entry r = some e) : V.tree.entry r = some e := by
  change Tree.entry (V.tree.modify _ _) _ = _ at h
  rwa [Tree.entry_openF] at h

mutual
  theorem Func.subst_away {θ θ' : Subst σ} {r₀ : Root} {V V' W W' : View} (hA : V.Le V')
      (hB : W.Le W') (h : θ.On V W) (h' : θ'.On V' W')
      (hr₀ : ∀ e, V.tree.entry r₀ = some e → e = .decl .Var)
      (hq : V.tree.Typed r₀ → r₀.pos ≠ V.focus) (e : ∀ r, r ≠ r₀ → θ.root r = θ'.root r) :
      {n : ℕ} → (g : Func σ V n) →
        Func.mono hB (Func.subst θ h g) = Func.subst θ' h' (Func.mono hA g)
    | _, .F _ => rfl
    | _, .eval g t => by
        simp only [Func.mono, Func.subst, Func.subst_away hA hB h h' hr₀ hq e g,
          Term.subst_away hA hB h h' hr₀ hq e t]

  /-- ⭐**A slot of the base type away from the focus is unused**: substitutions that differ only
      there agree. -/
  theorem Term.subst_away {θ θ' : Subst σ} {r₀ : Root} {V V' W W' : View} (hA : V.Le V')
      (hB : W.Le W') (h : θ.On V W) (h' : θ'.On V' W')
      (hr₀ : ∀ e, V.tree.entry r₀ = some e → e = .decl .Var)
      (hq : V.tree.Typed r₀ → r₀.pos ≠ V.focus) (e : ∀ r, r ≠ r₀ → θ.root r = θ'.root r) :
      {T : VarType} → (t : Term σ V T) →
        Term.mono hB (Term.subst θ h t) = Term.subst θ' h' (Term.mono hA t)
    | _, .var v hv => by
        have hne : v.rt ≠ r₀ := fun hv₀ => by
          obtain ⟨rfl, -⟩ := Tree.Ref.base hr₀ hv.2 hv₀
          exact hq (hv₀ ▸ hv.2.typed) hv.1
        exact SubE.mono_toTerm hB (Subst.at_congr v (e _ hne)) _ _
    | _, .func f => by
        simp only [Term.subst, Term.mono, Func.subst_away hA hB h h' hr₀ hq e f]
    | _, .unit => rfl
    | _, .pair s t => by
        simp only [Term.subst, Term.mono, Term.subst_away hA hB h h' hr₀ hq e s,
          Term.subst_away hA hB h h' hr₀ hq e t]
    | _, .boxtm t => by
        simp only [Term.subst, Term.mono]
        exact congrArg _ (Term.subst_away _ _ _ _ (fun _ h => hr₀ _ (View.entry_push_of h))
          (fun ht => V.ne_new (View.typed_push ht).has) e t)
    | _, .diatm y hy t => by
        have hne : y.rt ≠ r₀ := fun hy₀ => by
          obtain ⟨X, hw, -⟩ := hy
          have hw' := hw.2
          cases y with
          | root r =>
              cases hy₀
              obtain ⟨_, hX⟩ := hw'.typed
              cases hr₀ _ (View.entry_push_of (by exact hw'))
          | step w s =>
              cases s with
              | dia l =>
                  obtain ⟨hwr, -⟩ := hw'
                  have := (Tree.Ref.base (fun _ h => hr₀ _ (View.entry_push_of h)) hwr hy₀).2
                  cases this
              | _ => exact hw'.elim
        have ey : (θ.at y).wIdx = (θ'.at y).wIdx := by rw [Subst.at_congr y (e _ hne)]
        simp only [Term.subst, Term.mono]
        refine Term.diatm_congr ey _ _ ?_
        rw [Term.mono_mono]
        exact Term.subst_away _ _ _ _
          (fun _ h => hr₀ _ (View.entry_push_of (View.entry_openW_of h)))
          (fun ht => V.ne_new (View.typed_push (View.typed_openW ht)).has) e t
end

theorem Rel.subst_away {θ θ' : Subst σ} {r₀ : Root} {V V' W W' : View} (hA : V.Le V')
    (hB : W.Le W') (h : θ.On V W) (h' : θ'.On V' W')
    (hr₀ : ∀ e, V.tree.entry r₀ = some e → e = .decl .Var)
    (hq : V.tree.Typed r₀ → r₀.pos ≠ V.focus) (e : ∀ r, r ≠ r₀ → θ.root r = θ'.root r) :
    {n : ℕ} → (ρ : Rel σ V n) → Rel.mono hB (Rel.subst θ h ρ) = Rel.subst θ' h' (Rel.mono hA ρ)
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.mono, Rel.subst, Rel.subst_away hA hB h h' hr₀ hq e ρ,
        Term.subst_away hA hB h h' hr₀ hq e t]

/-! ## Helpers -/

/-- The newest slot of a context: replacement's variable. -/
abbrev Ctx.slot (Γ : Ctx) : Root := ⟨Γ.focus, .bnd Γ.sd⟩

/-- A witness is not on a root of the base type. -/
theorem Tree.Wit.rt_ne {L : Tree} {r₀ : Root} (hr₀ : ∀ e, L.entry r₀ = some e → e = .decl .Var) :
    ∀ {y : VarSymb} {X : VarType}, L.Wit y X → y.rt ≠ r₀
  | .root r, _, h, e => by
      change r = r₀ at e
      subst e
      cases hr₀ _ h
  | .step w (.dia _), _, h, e => absurd (Tree.Ref.base hr₀ h.1 e).2 (by simp)
  | .step _ .fst, _, h, _ => h.elim
  | .step _ .snd, _, h, _ => h.elim
  | .step _ (.box _), _, h, _ => h.elim

/-- A substitution with a base root's entry reset. -/
theorem Subst.Ok.reset {θ : Subst σ} {L L' : Tree} (h : θ.Ok L L') {r₀ : Root}
    (hr₀ : ∀ e, L.entry r₀ = some e → e = .decl .Var) {e : SubE σ}
    (he : e.Fits L' r₀.pos .Var) : (θ.set r₀ e).Ok L L' := by
  refine ⟨h.sk, fun r T hr => ?_, fun r X hr => ?_, fun y hy => ?_⟩
  · by_cases e' : r = r₀
    · subst e'
      cases hr₀ _ hr
      rw [Subst.set_self]; exact he
    · rw [Subst.set_ne e']; exact h.decl r T hr
  · have e' : r ≠ r₀ := by rintro rfl; cases hr₀ _ hr
    rw [Subst.set_ne e']; exact h.wroot r X hr
  · obtain ⟨X, hw, hf⟩ := h.opened y hy
    exact ⟨X, hw, by rw [Subst.at_set (Tree.Wit.rt_ne hr₀ hw)]; exact hf⟩

/-- An address entry's root is in the target. -/
theorem Subst.Ok.ren_typed {θ : Subst σ} {L L' : Tree} (h : θ.Ok L L') {r : Root} (hr : L.Typed r)
    {w : VarSymb} (hw : θ.root r = .ren w) : L'.Typed w.rt := by
  obtain ⟨e, he⟩ := hr
  cases e with
  | decl T => have := h.decl r T he; rw [hw] at this; exact this.2.typed
  | wit X => have := h.wroot r X he; rw [hw] at this; exact this.2.typed

/-- A move into a context, read on a tree that includes it. -/
theorem Ctx.Moves.toOn {Δ X C : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Δ.Moves ρ X ν)
    (hX : X.In C) : Δ.Moves ρ (X.on C hX) ν :=
  ⟨⟨N.view.focus, N.view.tree.trans_le hX.tree⟩, N.sd.trans hX.sd, N.past⟩

/-- A moved formula, weakened: one move. -/
theorem WFF.move_wk {Γ Γ' Γ'' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (φ : WFF σ Γ)
    (N : Γ.Moves ρ Γ' ν) (i : Γ'.Inc Γ'') (N' : Γ.Moves ρ Γ'' ν) : (φ.move N).wk i = φ.move N' :=
  WFF.move_move₂ φ N i.moves N' (fun _ _ => rfl) fun _ _ => rfl

/-- Two moves of a term, as one. -/
theorem Term.move_comp {V V' V'' : View} {ρ ρ' : Pos → Pos} {ν ν' : Root → Name}
    (h : V.Moves ρ V' ν) (h' : V'.Moves ρ' V'' ν') {T : VarType} (t : Term σ V T) :
    Term.move h' (Term.move h t) = Term.move (h.comp' h') t :=
  Term.move_move₂ h h' (h.comp' h') (fun _ _ => rfl) (fun _ _ => rfl) t

/-- A move that fixes a term's positions and names is a weakening. -/
theorem Term.move_eq_wk {V W : View} {ρ : Pos → Pos} {ν : Root → Name} (h : V.Moves ρ W ν)
    (i : V.Inc W) (e : ∀ p, V.tree.Has p → ρ p = p) (en : ∀ r, V.tree.Typed r → ν r = r.name)
    {T : VarType} (t : Term σ V T) : Term.move h t = Term.wk i t :=
  Term.move_congr₂ h i.moves e en t

/-- Hypotheses moved from one formula along the same map read the same. -/
theorem Hyp.Ext.moved {C Δ X₁ X₂ : Ctx} {ρ : Pos → Pos} {ν : Root → Name} {φ : WFF σ Δ}
    (hX₁ : X₁.In C) (hX₂ : X₂.In C) (N₁ : Δ.Moves ρ X₁ ν) (N₂ : Δ.Moves ρ X₂ ν)
    (hp : X₁.past <+: X₂.past) : Hyp.Ext C ⟨X₁, φ.move N₁⟩ ⟨X₂, φ.move N₂⟩ :=
  ⟨hX₁, hX₂, ⟨⟨Tree.Le.refl _, N₁.view.focus.trans N₂.view.focus.symm⟩, rfl, hp⟩, by
    dsimp only
    rw [WFF.wk_wk, WFF.move_wk φ N₁ _ (N₂.toOn hX₂), WFF.move_wk φ N₂ _ (N₂.toOn hX₂)]⟩

/-! ## Atoms -/

namespace Der

/-- ⭐**Replacement at an atom**: substitutions that differ only at the slot, by `u` on the left
    and `v` on the right, with `u = v` among the hypotheses. -/
theorem replAtom {k : Bool} {Γ₀ : Ctx} (u v : Term σ Γ₀.toView .Var) {C : Ctx} (hΓ : Γ₀.In C)
    {L R : List (Hyp σ)} {E : Hyp σ} (hE : E ∈ L)
    (qE : Nonempty (Hyp.Equiv C E ⟨Γ₀.on C hΓ,
      .eq (Term.wk (Ctx.inc_on hΓ).view u) (Term.wk (Ctx.inc_on hΓ).view v)⟩))
    {Ξ : Ctx} (a : WFF σ Ξ) (ha : a.IsAtom) {θ₁ θ₂ : Subst σ}
    (hag : ∀ r, r ≠ Γ₀.slot → θ₁.root r = θ₂.root r) (hu : θ₁.root Γ₀.slot = u.ent)
    (hv : θ₂.root Γ₀.slot = v.ent)
    (hren : ∀ r, Ξ.tree.Typed r → r ≠ Γ₀.slot → ∃ w, θ₁.root r = .ren w)
    (hslot : Ξ.tree.entry Γ₀.slot = some (.decl .Var))
    {Δ : Ctx} (h₁ : θ₁.OnC Ξ Δ) (h₂ : θ₂.OnC Ξ Δ) {ρ : Pos → Pos} {ν : Root → Name}
    (hρ : ∀ p, Γ₀.tree.Has p → ρ p = p) (hν : ∀ r, Γ₀.tree.Typed r → ν r = r.name)
    {X₁ X₂ : Ctx} (N₁ : Δ.Moves ρ X₁ ν) (N₂ : Δ.Moves ρ X₂ ν) (hX₁ : X₁.In C) (hX₂ : X₂.In C)
    (hp : X₁.past = X₂.past)
    (hl : ⟨X₁, (a.subst θ₁ h₁).move N₁⟩ ∈ L) (hr : ⟨X₂, (a.subst θ₂ h₂).move N₂⟩ ∈ R) :
    Nonempty (Der σ k C L R) := by
  have hr₀ : ∀ e, Ξ.tree.entry Γ₀.slot = some e → e = .decl .Var := fun e h => by
    rw [hslot] at h; exact (Option.some.inj h).symm
  by_cases hq : Δ.focus = Γ₀.focus
  · -- the slot's terms, read at the virtual target
    have hfit := h₁.view.ok.decl _ _ hslot
    rw [hu] at hfit
    obtain ⟨-, -, K₀⟩ := hfit
    have MV : Γ₀.toView.Moves (fun p => p) Δ.toView := ⟨hq, K₀⟩
    -- the slot's entry may be read at the target
    have swap : ∀ (θ : Subst σ) (hθ : θ.OnC Ξ Δ) (w : Term σ Γ₀.toView .Var),
        θ.root Γ₀.slot = w.ent → ∃ hθ' : (θ.set Γ₀.slot (Term.move MV w).ent).OnC Ξ Δ,
          a.subst θ hθ = a.subst _ hθ' := by
      intro θ hθ w hw
      have hθ' : (θ.set Γ₀.slot (Term.move MV w).ent).OnC Ξ Δ :=
        ⟨⟨hθ.view.focus, hθ.view.bd, hθ.view.ok.reset hr₀ (by
          have := (Term.move MV w).ent_fits (View.Le.refl Δ.toView)
          rwa [hq] at this)⟩, hθ.past⟩
      refine ⟨hθ', ?_⟩
      have idΞ : Ξ.Moves (fun p => p) Ξ := (Ctx.Le.refl Ξ).inc.moves
      have idΔ : Δ.Moves (fun p => p) Δ := (Ctx.Le.refl Δ).inc.moves
      have key := WFF.move_subst a hθ hθ' idΞ idΔ (fun _ _ => rfl) fun r hr => by
        change SubE.Moved _ _ (θ.root r) ((θ.set _ _).root r)
        by_cases e : r = Γ₀.slot
        · subst e
          rw [hw, Subst.set_self]
          exact .tm w MV (fun _ _ => rfl) fun _ _ => rfl
        · rw [Subst.set_ne e]
          exact SubE.Moved.refl (fun _ _ => rfl) (hθ.view.ok.rootIn hr)
      rwa [WFF.move_id _ idΔ (.refl _) (fun _ _ => rfl), WFF.mono_self,
        WFF.move_id a idΞ (.refl _) (fun _ _ => rfl), WFF.mono_self] at key
    -- the atom with the slot abstracted, at the virtual target
    have hsΔ : ∀ r, Δ.tree.Typed r → r ≠ ⟨Δ.focus, .bnd Δ.sd⟩ := fun r hr => Δ.slots.ne hr Δ.focus
    have hs : (θ₁.set Γ₀.slot (.ren (.root ⟨Δ.focus, .bnd Δ.sd⟩))).OnC Ξ (Δ.bind .Var) :=
      ⟨⟨h₁.view.focus, h₁.view.bd, (h₁.view.ok.mono (Δ.le_bindV .Var).tree).reset hr₀
        ⟨hq, (Δ.ty_slot .Var).2⟩⟩, h₁.past⟩
    have comp : ∀ (θ : Subst σ) (hθ : θ.OnC Ξ Δ) (w : Term σ Δ.toView .Var),
        θ.root Γ₀.slot = w.ent → (∀ r, r ≠ Γ₀.slot → θ.root r = θ₁.root r) →
        (a.subst _ hs).inst w = a.subst θ hθ := by
      intro θ hθ w hw hagr
      unfold WFF.inst
      refine WFF.subst_subst a hs (.inst (.refl Δ) (w.ent_fits (.refl _))) hθ
        (L := (Δ.bind .Var).tree) (L' := Δ.tree) (Tree.Le.refl _) (fun r hr => ?_)
        (fun r hr => (Subst.OnC.inst (.refl Δ) (w.ent_fits (.refl _))).view.ok.rootIn hr)
      by_cases e : r = Γ₀.slot
      · subst e
        rw [Subst.set_self, hw]
        exact .ren _ (Subst.set_self _ _ _).symm
      · obtain ⟨x, hx⟩ := hren r hr e
        rw [Subst.set_ne e, hagr r e, hx]
        refine .ren x ?_
        have ht := h₁.view.ok.ren_typed hr hx
        unfold Subst.inst
        rw [Subst.at_set (hsΔ _ ht), Subst.at_id]
    obtain ⟨hc₁, ec₁⟩ := swap θ₁ h₁ u hu
    obtain ⟨hc₂, ec₂⟩ := swap θ₂ h₂ v hv
    have q₁ : (a.subst _ hs).inst (Term.move MV u) = a.subst θ₁ h₁ := by
      rw [ec₁]; exact comp _ hc₁ _ (Subst.set_self _ _ _) fun r e => Subst.set_ne e
    have q₂ : (a.subst _ hs).inst (Term.move MV v) = a.subst θ₂ h₂ := by
      rw [ec₂]
      exact comp _ hc₂ _ (Subst.set_self _ _ _) fun r e => (Subst.set_ne e).trans (hag r e).symm
    -- carried to the sequent's tree
    have K₁ := N₁.toOn hX₁
    have e₁ : ((a.subst _ hs).move (K₁.bind .Var)).inst (Term.move K₁.view (Term.move MV u)) =
        (a.subst θ₁ h₁).move K₁ := by rw [← q₁, WFF.move_inst]
    have e₂ : ((a.subst _ hs).move (K₁.bind .Var)).inst (Term.move K₁.view (Term.move MV v)) =
        (a.subst θ₂ h₂).move K₁ := by rw [← q₂, WFF.move_inst]
    have ho := Proof.on_in X₁ hX₁
    obtain ⟨qe₀⟩ := qE
    -- the equation, read at the atom's place through the place without a route
    have hqC : C.tree.Has Γ₀.focus := hΓ.tree.sk.has _ Γ₀.here
    have hΛ : (C.lone Γ₀.focus hqC).In C := ⟨Tree.Le.refl _, rfl⟩
    have vΛ : Γ₀.toView.Inc (C.lone Γ₀.focus hqC).toView := ⟨hΓ.tree, rfl⟩
    have hfX : X₁.focus = Γ₀.focus := N₁.view.focus.trans ((congrArg ρ hq).trans (hρ _ Γ₀.here))
    have E₁ : Hyp.Ext C ⟨C.lone Γ₀.focus hqC, .eq (Term.wk vΛ u) (Term.wk vΛ v)⟩
        ⟨Γ₀.on C hΓ, .eq (Term.wk (Ctx.inc_on hΓ).view u) (Term.wk (Ctx.inc_on hΓ).view v)⟩ :=
      ⟨hΛ, Proof.on_in _ hΓ, ⟨⟨Tree.Le.refl _, rfl⟩, rfl, List.nil_prefix⟩, by
        simp only [WFF.wk, WFF.move, Term.wk, Term.move_comp]⟩
    have E₂ : Hyp.Ext C ⟨C.lone Γ₀.focus hqC, .eq (Term.wk vΛ u) (Term.wk vΛ v)⟩
        ⟨X₁.on C hX₁, .eq (Term.move K₁.view (Term.move MV u))
          (Term.move K₁.view (Term.move MV v))⟩ :=
      ⟨hΛ, ho, ⟨⟨Tree.Le.refl _, hfX.symm⟩, rfl, List.nil_prefix⟩, by
        simp only [WFF.wk, WFF.move, Term.wk, Term.move_comp]
        congr 1 <;> exact Term.move_congr₂ _ _ (fun p hp => (hρ p hp).symm)
          (fun r hr => (hν r hr).symm) _⟩
    have qe : Hyp.Equiv C E ⟨X₁.on C hX₁, .eq (Term.move K₁.view (Term.move MV u))
        (Term.move K₁.view (Term.move MV v))⟩ := .trans qe₀ (.trans (.symm (.ext E₁)) (.ext E₂))
    have qa : Hyp.Equiv C ⟨X₁, (a.subst θ₁ h₁).move N₁⟩
        ⟨X₁.on C hX₁, ((a.subst _ hs).move (K₁.bind .Var)).inst
          (Term.move K₁.view (Term.move MV u))⟩ := by
      rw [e₁]; exact .ext (Hyp.Ext.moved hX₁ ho N₁ K₁ (List.prefix_refl _))
    have d : Der σ k C (⟨X₁.on C hX₁, ((a.subst _ hs).move (K₁.bind .Var)).inst
        (Term.move K₁.view (Term.move MV v))⟩ :: L) R := by
      rw [e₂]
      exact .ax ((ha.subst h₂).move K₁) List.mem_cons_self hr
        (.ext (Hyp.Ext.moved ho hX₂ K₁ N₂ (hp ▸ List.prefix_refl _)))
    exact ⟨.repl hX₁ (φ := (a.subst _ hs).move (K₁.bind .Var)) ((ha.subst hs).move _) _ _ hE hl
      qe qa d⟩
  · have eqa : a.subst θ₁ h₁ = a.subst θ₂ h₂ := by
      have hq' : Ξ.tree.Typed Γ₀.slot → Γ₀.slot.pos ≠ Ξ.toView.focus := fun _ e =>
        hq (h₁.view.focus.symm.trans e.symm)
      cases a with
      | atom ρa =>
          have := Rel.subst_away (.refl _) (.refl _) h₁.view h₂.view hr₀ hq' hag ρa
          rw [Rel.mono_self, Rel.mono_self] at this
          simp only [WFF.subst, this]
      | eq a₁ a₂ =>
          have e₁ := Term.subst_away (.refl _) (.refl _) h₁.view h₂.view hr₀ hq' hag a₁
          have e₂ := Term.subst_away (.refl _) (.refl _) h₁.view h₂.view hr₀ hq' hag a₂
          rw [Term.mono_self, Term.mono_self] at e₁ e₂
          simp only [WFF.subst, e₁, e₂]
      | _ => exact ha.elim
    rw [eqa] at hl
    exact ⟨.ax ((ha.subst h₂).move N₁) hl hr
      (.ext (Hyp.Ext.moved hX₁ hX₂ N₁ N₂ (hp ▸ List.prefix_refl _)))⟩

end Der

/-! ## The induction -/

/-- ⭐**The invariant of replacement**: two substitutions that agree off the slot, the first
    sending the other roots to addresses; the slot of the base type in the source; the map from the
    virtual target into the sequent's tree fixing the original context; both hypotheses on the tree,
    along the target's route. -/
structure ReplInv (Γ₀ Ξ Δ C X₁ X₂ : Ctx) (θ₁ θ₂ : Subst σ) (ρ : Pos → Pos) (ν : Root → Name) :
    Prop where
  agree : ∀ r, r ≠ Γ₀.slot → θ₁.root r = θ₂.root r
  ren : ∀ r, Ξ.tree.Typed r → r ≠ Γ₀.slot → ∃ w, θ₁.root r = .ren w
  slot : Ξ.tree.entry Γ₀.slot = some (.decl .Var)
  hρ : ∀ p, Γ₀.tree.Has p → ρ p = p
  hν : ∀ r, Γ₀.tree.Typed r → ν r = r.name
  hΓ : Γ₀.In C
  in₁ : X₁.In C
  in₂ : X₂.In C
  p₁ : X₁.past = Δ.past.map ρ
  p₂ : X₂.past = Δ.past.map ρ

namespace ReplInv

variable {Γ₀ Ξ Δ C X₁ X₂ : Ctx} {θ₁ θ₂ : Subst σ} {ρ : Pos → Pos} {ν : Root → Name}

theorem swap (I : ReplInv Γ₀ Ξ Δ C X₁ X₂ θ₁ θ₂ ρ ν) : ReplInv Γ₀ Ξ Δ C X₂ X₁ θ₂ θ₁ ρ ν :=
  ⟨fun r e => (I.agree r e).symm,
    fun r hr e => (I.ren r hr e).imp fun _ h => (I.agree r e).symm.trans h,
    I.slot, I.hρ, I.hν, I.hΓ, I.in₂, I.in₁, I.p₂, I.p₁⟩

end ReplInv

/-- The pair of entries at the slot: `s` and `t`, either way round. -/
def ReplPair {Γ₀ : Ctx} (s t : Term σ Γ₀.toView .Var) (θ₁ θ₂ : Subst σ) : Prop :=
  (θ₁.root Γ₀.slot = s.ent ∧ θ₂.root Γ₀.slot = t.ent) ∨
    (θ₁.root Γ₀.slot = t.ent ∧ θ₂.root Γ₀.slot = s.ent)

theorem ReplPair.swap {Γ₀ : Ctx} {s t : Term σ Γ₀.toView .Var} {θ₁ θ₂ : Subst σ}
    (h : ReplPair s t θ₁ θ₂) : ReplPair s t θ₂ θ₁ :=
  h.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩

/-- The original context sits in the virtual target. -/
theorem ReplPair.moves {Γ₀ Ξ Δ : Ctx} {s t : Term σ Γ₀.toView .Var} {θ₁ θ₂ : Subst σ}
    (h : ReplPair s t θ₁ θ₂) (h₁ : θ₁.OnC Ξ Δ) (hslot : Ξ.tree.entry Γ₀.slot = some (.decl .Var)) :
    Tree.Moves (fun p => p) Γ₀.tree Δ.tree := by
  have hf := h₁.view.ok.decl _ _ hslot
  rcases h with ⟨hu, -⟩ | ⟨hu, -⟩ <;> rw [hu] at hf <;> exact hf.2.2

/-- An extension of a hypothesis to itself. -/
theorem Hyp.Ext.self {C : Ctx} {x : Hyp σ} (hx : x.1.In C) : Hyp.Ext C x x :=
  ⟨hx, hx, ⟨⟨Tree.Le.refl _, rfl⟩, rfl, List.prefix_refl _⟩, by rw [WFF.wk_wk]⟩

/-- The equation, read on the tree. -/
theorem Hyp.Ext.eqOn {C Γ₀ : Ctx} (hΓ : Γ₀.In C) (s t : Term σ Γ₀.toView .Var) :
    Hyp.Ext C ⟨Γ₀, .eq s t⟩ ⟨Γ₀.on C hΓ,
      .eq (Term.wk (Ctx.inc_on hΓ).view s) (Term.wk (Ctx.inc_on hΓ).view t)⟩ :=
  ⟨hΓ, Proof.on_in _ hΓ, ⟨⟨Tree.Le.refl _, rfl⟩, rfl, List.prefix_refl _⟩, by
    simp only [WFF.wk, WFF.move, Term.wk, Term.move_comp]⟩

namespace Der

/-- Replacement at an atom, either way round: the equation is turned round by reflexivity and
    replacement first. -/
theorem replAtomP {k : Bool} {Γ₀ : Ctx} (s t : Term σ Γ₀.toView .Var) {Ξ Δ C X₁ X₂ : Ctx}
    (a : WFF σ Ξ) (ha : a.IsAtom) {θ₁ θ₂ : Subst σ} {ρ : Pos → Pos} {ν : Root → Name}
    (h₁ : θ₁.OnC Ξ Δ) (h₂ : θ₂.OnC Ξ Δ) (N₁ : Δ.Moves ρ X₁ ν) (N₂ : Δ.Moves ρ X₂ ν)
    {L R : List (Hyp σ)} (I : ReplInv Γ₀ Ξ Δ C X₁ X₂ θ₁ θ₂ ρ ν) (P : ReplPair s t θ₁ θ₂)
    (he : ⟨Γ₀, .eq s t⟩ ∈ L) (hl : ⟨X₁, (a.subst θ₁ h₁).move N₁⟩ ∈ L)
    (hr : ⟨X₂, (a.subst θ₂ h₂).move N₂⟩ ∈ R) : Nonempty (Der σ k C L R) := by
  rcases P with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact replAtom s t I.hΓ he ⟨.ext (Hyp.Ext.eqOn I.hΓ s t)⟩ a ha I.agree hu hv I.ren I.slot
      h₁ h₂ I.hρ I.hν N₁ N₂ I.in₁ I.in₂ (I.p₁.trans I.p₂.symm) hl hr
  · have hΓ := I.hΓ
    have ho := Proof.on_in Γ₀ hΓ
    obtain ⟨d⟩ := replAtom t s hΓ
      (L := ⟨Γ₀.on C hΓ, .eq (Term.wk (Ctx.inc_on hΓ).view t) (Term.wk (Ctx.inc_on hΓ).view s)⟩ ::
        ⟨Γ₀.on C hΓ, .eq (Term.wk (Ctx.inc_on hΓ).view s) (Term.wk (Ctx.inc_on hΓ).view s)⟩ :: L)
      List.mem_cons_self ⟨.ext (Hyp.Ext.self ho)⟩ a ha I.agree hu hv I.ren I.slot h₁ h₂ I.hρ I.hν
      N₁ N₂ I.in₁ I.in₂ (I.p₁.trans I.p₂.symm)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl)) hr
    have d' : Der σ k C (⟨Γ₀.on C hΓ, (WFF.eqSlotL (Γ₀.on C hΓ)
        (Term.wk (Ctx.inc_on hΓ).view s)).inst (Term.wk (Ctx.inc_on hΓ).view t)⟩ ::
        ⟨Γ₀.on C hΓ, .eq (Term.wk (Ctx.inc_on hΓ).view s) (Term.wk (Ctx.inc_on hΓ).view s)⟩ :: L)
        R := by rw [WFF.inst_eqSlotL]; exact d
    exact ⟨.refl hΓ _ (.repl hΓ (φ := WFF.eqSlotL (Γ₀.on C hΓ) (Term.wk (Ctx.inc_on hΓ).view s))
      trivial _ _ (List.mem_cons_of_mem _ he) List.mem_cons_self (.ext (Hyp.Ext.eqOn hΓ s t))
      (by rw [WFF.inst_eqSlotL]; exact .ext (Hyp.Ext.self ho)) d')⟩

/-- ⭐⭐**Replacement, by induction on the formula**: hypotheses that substitute `s` and `t` at
    the slot on either side, with `s = t` among the hypotheses. -/
theorem replAux {k : Bool} {Γ₀ : Ctx} (s t : Term σ Γ₀.toView .Var) : ∀ (n : ℕ) {Ξ Δ C X₁ X₂ : Ctx}
    (ψ : WFF σ Ξ) {θ₁ θ₂ : Subst σ} {ρ : Pos → Pos} {ν : Root → Name} (h₁ : θ₁.OnC Ξ Δ)
    (h₂ : θ₂.OnC Ξ Δ) (N₁ : Δ.Moves ρ X₁ ν) (N₂ : Δ.Moves ρ X₂ ν) {L R : List (Hyp σ)},
    ψ.sz < n → ReplInv Γ₀ Ξ Δ C X₁ X₂ θ₁ θ₂ ρ ν → ReplPair s t θ₁ θ₂ → ⟨Γ₀, .eq s t⟩ ∈ L →
    ⟨X₁, (ψ.subst θ₁ h₁).move N₁⟩ ∈ L → ⟨X₂, (ψ.subst θ₂ h₂).move N₂⟩ ∈ R →
    Nonempty (Der σ k C L R)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, _, _, _, _, _ =>
      absurd hn (Nat.not_lt_zero _)
  | n + 1, Ξ, Δ, C, X₁, X₂, ψ, θ₁, θ₂, ρ, ν, h₁, h₂, N₁, N₂, L, R, hn, I, P, he, hl, hr => by
      cases ψ with
      | atom ρa => exact replAtomP s t (.atom ρa) trivial h₁ h₂ N₁ N₂ I P he hl hr
      | eq a₁ a₂ => exact replAtomP s t (.eq a₁ a₂) trivial h₁ h₂ N₁ N₂ I P he hl hr
      | top => exact ⟨.topR hr⟩
      | bot => exact ⟨.botL hl⟩
      | and a c =>
          have hsz : a.sz < n ∧ c.sz < n := by simp only [WFF.sz] at hn; omega
          obtain ⟨d₁⟩ := replAux s t n a h₁ h₂ N₁ N₂
            (L := ⟨X₁, (a.subst θ₁ h₁).move N₁⟩ :: ⟨X₁, (c.subst θ₁ h₁).move N₁⟩ :: L)
            (R := ⟨X₂, (a.subst θ₂ h₂).move N₂⟩ :: R) hsz.1 I P
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)) List.mem_cons_self
            List.mem_cons_self
          obtain ⟨d₂⟩ := replAux s t n c h₁ h₂ N₁ N₂
            (L := ⟨X₁, (a.subst θ₁ h₁).move N₁⟩ :: ⟨X₁, (c.subst θ₁ h₁).move N₁⟩ :: L)
            (R := ⟨X₂, (c.subst θ₂ h₂).move N₂⟩ :: R) hsz.2 I P
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          exact ⟨.andR hr (.andL hl d₁) (.andL hl d₂)⟩
      | or a c =>
          have hsz : a.sz < n ∧ c.sz < n := by simp only [WFF.sz] at hn; omega
          obtain ⟨d₁⟩ := replAux s t n a h₁ h₂ N₁ N₂
            (L := ⟨X₁, (a.subst θ₁ h₁).move N₁⟩ :: L)
            (R := ⟨X₂, (a.subst θ₂ h₂).move N₂⟩ :: ⟨X₂, (c.subst θ₂ h₂).move N₂⟩ :: R) hsz.1 I P
            (List.mem_cons_of_mem _ he) List.mem_cons_self List.mem_cons_self
          obtain ⟨d₂⟩ := replAux s t n c h₁ h₂ N₁ N₂
            (L := ⟨X₁, (c.subst θ₁ h₁).move N₁⟩ :: L)
            (R := ⟨X₂, (a.subst θ₂ h₂).move N₂⟩ :: ⟨X₂, (c.subst θ₂ h₂).move N₂⟩ :: R) hsz.2 I P
            (List.mem_cons_of_mem _ he) List.mem_cons_self
            (List.mem_cons_of_mem _ List.mem_cons_self)
          exact ⟨.orR hr (.orL hl d₁ d₂)⟩
      | imp a c =>
          have hsz : a.sz < n ∧ c.sz < n := by simp only [WFF.sz] at hn; omega
          obtain ⟨d₁⟩ := replAux s t n a h₂ h₁ N₂ N₁
            (L := ⟨X₂, (a.subst θ₂ h₂).move N₂⟩ :: L)
            (R := ⟨X₁, (a.subst θ₁ h₁).move N₁⟩ :: ⟨X₂, (c.subst θ₂ h₂).move N₂⟩ :: R) hsz.1
            I.swap P.swap (List.mem_cons_of_mem _ he) List.mem_cons_self List.mem_cons_self
          obtain ⟨d₂⟩ := replAux s t n c h₁ h₂ N₁ N₂
            (L := ⟨X₁, (c.subst θ₁ h₁).move N₁⟩ :: ⟨X₂, (a.subst θ₂ h₂).move N₂⟩ :: L)
            (R := ⟨X₂, (c.subst θ₂ h₂).move N₂⟩ :: R) hsz.2 I P
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)) List.mem_cons_self
            List.mem_cons_self
          exact ⟨.impR hr (.impL (List.mem_cons_of_mem _ hl) d₁ d₂)⟩
      | up hh φ =>
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          have hhΔ := h₁.past_ne hh
          have hh₁ := N₁.past_ne hhΔ
          have hh₂ := N₂.past_ne hhΔ
          have I' : ReplInv Γ₀ (Ξ.down hh) (Δ.down hhΔ) C (X₁.down hh₁) (X₂.down hh₂) θ₁ θ₂ ρ ν :=
            ⟨I.agree, I.ren, I.slot, I.hρ, I.hν, I.hΓ, ⟨I.in₁.tree, I.in₁.sd⟩,
              ⟨I.in₂.tree, I.in₂.sd⟩, by
                change X₁.past.tail = Δ.past.tail.map ρ
                rw [I.p₁]; cases Δ.past <;> rfl, by
                change X₂.past.tail = Δ.past.tail.map ρ
                rw [I.p₂]; cases Δ.past <;> rfl⟩
          obtain ⟨d⟩ := replAux s t n φ (h₁.down hh hhΔ) (h₂.down hh hhΔ)
            (N₁.down hhΔ hh₁) (N₂.down hhΔ hh₂)
            (L := ⟨X₁.down hh₁, (φ.subst θ₁ (h₁.down hh hhΔ)).move (N₁.down hhΔ hh₁)⟩ :: L)
            (R := ⟨X₂.down hh₂, (φ.subst θ₂ (h₂.down hh hhΔ)).move (N₂.down hhΔ hh₂)⟩ :: R)
            hsz I' P (List.mem_cons_of_mem _ he) List.mem_cons_self List.mem_cons_self
          exact ⟨.upR hh₂ hr (.upL hh₁ hl d)⟩
      | allAt m hm T φ =>
          have hsz : φ.instFreshAt.sz < n := by
            rw [WFF.sz_instFreshAt]; simp only [WFF.sz] at hn; omega
          have hX₁ := I.in₁
          have hX₂ := I.in₂
          have hmΔ : m ≤ Δ.past.length := hm.trans h₁.past.length_le
          have hmX₁ : m ≤ X₁.past.length := hmΔ.trans N₁.length_le
          have hmX₂ : m ≤ X₂.past.length := hmΔ.trans N₂.length_le
          have K₀ := P.moves h₁ I.slot
          have K₂ := N₂.toOn hX₂
          let D := (X₂.on C hX₂).addEntryAt m (.decl T)
          have hCD : C.In D :=
            ⟨((X₂.on C hX₂).le_addEntryAt m _).view.tree, ((X₂.on C hX₂).le_addEntryAt m _).sd⟩
          have hxD : X₁.In D := hX₁.trans hCD
          have N₂' := K₂.addEntryAt hmΔ (.decl T)
          have N₁' : (Δ.addEntryAt m (.decl T)).Moves ρ (X₁.on D hxD)
              ((Δ.nodeView m).extName ((X₂.on C hX₂).nodeView m) ν) :=
            ⟨⟨N₁.view.focus, N₂'.view.tree⟩, N₂'.sd, I.p₁ ▸ List.prefix_refl _⟩
          have hsl : Γ₀.slot ≠ (Ξ.nodeView m).newRoot := fun e =>
            (Ξ.nodeView m).not_typed_newRoot (e ▸ ⟨_, I.slot⟩)
          have h₁' : (θ₁.set (Ξ.nodeView m).newRoot (.ren (.root (Δ.nodeView m).newRoot))).OnC
              (Ξ.addEntryAt m (.decl T)) (Δ.addEntryAt m (.decl T)) :=
            ⟨⟨h₁.view.focus, h₁.view.bd,
              Subst.Ok.addEntry (V := Ξ.nodeView m) (V' := Δ.nodeView m)
              h₁.view.ok (h₁.node hm) T⟩, h₁.past⟩
          have h₂' : (θ₂.set (Ξ.nodeView m).newRoot (.ren (.root (Δ.nodeView m).newRoot))).OnC
              (Ξ.addEntryAt m (.decl T)) (Δ.addEntryAt m (.decl T)) :=
            ⟨⟨h₂.view.focus, h₂.view.bd,
              Subst.Ok.addEntry (V := Ξ.nodeView m) (V' := Δ.nodeView m)
              h₂.view.ok (h₂.node hm) T⟩, h₂.past⟩
          let τ : Term σ ((X₁.on D hxD).toView.at ((X₁.on D hxD).node m)
              ((X₁.on D hxD).has_node m)) T :=
            Term.move (N₁'.atNode hmΔ) (Ctx.freshTm Δ m T)
          have eL : (((φ.subst _ (h₁.bindAt hm T)).move (N₁.bindAt hmΔ T)).move
              ((Ctx.inc_on hxD).moves.bindAt hmX₁ T)).instAt τ =
              (φ.instFreshAt.subst _ h₁').move N₁' := by
            rw [WFF.subst_instFreshAt h₁ hm φ h₁']
            unfold WFF.instFreshAt
            rw [WFF.move_instAt (Γ := Δ.addEntryAt m (.decl T)) N₁' hmΔ _ (Ctx.freshTm Δ m T),
              WFF.move_mono]
            congr 1
            refine (WFF.move_move₂ _ (N₁.bindAt hmΔ T) ((Ctx.inc_on hxD).moves.bindAt hmX₁ T)
              ((N₁.toOn hxD).bindAt hmΔ T) (fun _ _ => rfl) fun _ _ => rfl).trans ?_
            exact WFF.move_congr₂ _ _ _ (fun _ _ => rfl) fun r hr =>
              (if_neg (Ctx.ne_newRoot_of_bindAt hr)).symm
          have eR : (((φ.subst _ (h₂.bindAt hm T)).move (N₂.bindAt hmΔ T)).move
              ((Ctx.inc_on hX₂).moves.bindAt hmX₂ T)).instFreshAt =
              (φ.instFreshAt.subst _ h₂').move N₂' := by
            rw [WFF.subst_instFreshAt h₂ hm φ h₂', WFF.move_instFreshAt K₂ hmΔ]
            exact congrArg WFF.instFreshAt
              (WFF.move_move₂ _ _ _ _ (fun _ _ => rfl) fun _ _ => rfl)
          have I' : ReplInv Γ₀ (Ξ.addEntryAt m (.decl T)) (Δ.addEntryAt m (.decl T)) D
              (X₁.on D hxD) D
              (θ₁.set (Ξ.nodeView m).newRoot (.ren (.root (Δ.nodeView m).newRoot)))
              (θ₂.set (Ξ.nodeView m).newRoot (.ren (.root (Δ.nodeView m).newRoot))) ρ
              ((Δ.nodeView m).extName ((X₂.on C hX₂).nodeView m) ν) :=
            ⟨fun r e => by
                by_cases e' : r = (Ξ.nodeView m).newRoot
                · rw [e', Subst.set_self, Subst.set_self]
                · rw [Subst.set_ne e', Subst.set_ne e', I.agree r e],
              fun r hr e => by
                by_cases e' : r = (Ξ.nodeView m).newRoot
                · exact ⟨_, by rw [e', Subst.set_self]⟩
                · rw [Subst.set_ne e']
                  refine I.ren r ?_ e
                  obtain ⟨x, hx⟩ := hr
                  exact ⟨x, (View.entry_addEntry_ne (V := Ξ.nodeView m) (e := .decl T)
                    e').symm.trans
                    hx⟩,
              (View.entry_addEntry_ne (V := Ξ.nodeView m) (e := .decl T) hsl).trans I.slot,
              I.hρ, fun r hr => by
                obtain ⟨x, hx⟩ := hr
                exact (View.extName_of_typed (V := (Δ.nodeView m)) ⟨x, K₀.entry hx⟩).trans
                  (I.hν r ⟨x, hx⟩),
              I.hΓ.trans hCD, Proof.on_in _ hxD, Ctx.In.refl _, I.p₁, I.p₂⟩
          have P' : ReplPair s t
              (θ₁.set (Ξ.nodeView m).newRoot (.ren (.root (Δ.nodeView m).newRoot)))
              (θ₂.set (Ξ.nodeView m).newRoot (.ren (.root (Δ.nodeView m).newRoot))) := by
            unfold ReplPair; rw [Subst.set_ne hsl, Subst.set_ne hsl]; exact P
          obtain ⟨d⟩ := replAux s t n φ.instFreshAt h₁' h₂' N₁' N₂'
            (L := ⟨X₁.on D hxD, (φ.instFreshAt.subst _ h₁').move N₁'⟩ :: L)
            (R := ⟨D, (φ.instFreshAt.subst _ h₂').move N₂'⟩ :: R) hsz I' P'
            (List.mem_cons_of_mem _ he) List.mem_cons_self List.mem_cons_self
          have d₁ : Der σ k D (⟨X₁.on D hxD,
              (((φ.subst _ (h₁.bindAt hm T)).move (N₁.bindAt hmΔ T)).move
              ((Ctx.inc_on hxD).moves.bindAt hmX₁ T)).instAt τ⟩ :: L)
              (⟨D, (((φ.subst _ (h₂.bindAt hm T)).move (N₂.bindAt hmΔ T)).move
                ((Ctx.inc_on hX₂).moves.bindAt hmX₂ T)).instFreshAt⟩ :: R) := by
            rw [eL, eR]; exact d
          exact ⟨.allR hr hX₂ (.allL hl hxD τ d₁)⟩
      | exAt m hm T φ =>
          have hsz : φ.instFreshAt.sz < n := by
            rw [WFF.sz_instFreshAt]; simp only [WFF.sz] at hn; omega
          have hX₁ := I.in₁
          have hX₂ := I.in₂
          have hmΔ : m ≤ Δ.past.length := hm.trans h₁.past.length_le
          have hmX₁ : m ≤ X₁.past.length := hmΔ.trans N₁.length_le
          have hmX₂ : m ≤ X₂.past.length := hmΔ.trans N₂.length_le
          have K₀ := P.moves h₁ I.slot
          have K₁ := N₁.toOn hX₁
          let D := (X₁.on C hX₁).addEntryAt m (.decl T)
          have hCD : C.In D :=
            ⟨((X₁.on C hX₁).le_addEntryAt m _).view.tree, ((X₁.on C hX₁).le_addEntryAt m _).sd⟩
          have hyD : X₂.In D := hX₂.trans hCD
          have N₁' := K₁.addEntryAt hmΔ (.decl T)
          have N₂' : (Δ.addEntryAt m (.decl T)).Moves ρ (X₂.on D hyD)
              ((Δ.nodeView m).extName ((X₁.on C hX₁).nodeView m) ν) :=
            ⟨⟨N₂.view.focus, N₁'.view.tree⟩, N₁'.sd, I.p₂ ▸ List.prefix_refl _⟩
          have hsl : Γ₀.slot ≠ (Ξ.nodeView m).newRoot := fun e =>
            (Ξ.nodeView m).not_typed_newRoot (e ▸ ⟨_, I.slot⟩)
          have h₁' : (θ₁.set (Ξ.nodeView m).newRoot (.ren (.root (Δ.nodeView m).newRoot))).OnC
              (Ξ.addEntryAt m (.decl T)) (Δ.addEntryAt m (.decl T)) :=
            ⟨⟨h₁.view.focus, h₁.view.bd,
              Subst.Ok.addEntry (V := Ξ.nodeView m) (V' := Δ.nodeView m)
              h₁.view.ok (h₁.node hm) T⟩, h₁.past⟩
          have h₂' : (θ₂.set (Ξ.nodeView m).newRoot (.ren (.root (Δ.nodeView m).newRoot))).OnC
              (Ξ.addEntryAt m (.decl T)) (Δ.addEntryAt m (.decl T)) :=
            ⟨⟨h₂.view.focus, h₂.view.bd,
              Subst.Ok.addEntry (V := Ξ.nodeView m) (V' := Δ.nodeView m)
              h₂.view.ok (h₂.node hm) T⟩, h₂.past⟩
          let τ : Term σ ((X₂.on D hyD).toView.at ((X₂.on D hyD).node m)
              ((X₂.on D hyD).has_node m)) T :=
            Term.move (N₂'.atNode hmΔ) (Ctx.freshTm Δ m T)
          have eL : (((φ.subst _ (h₁.bindAt hm T)).move (N₁.bindAt hmΔ T)).move
              ((Ctx.inc_on hX₁).moves.bindAt hmX₁ T)).instFreshAt =
              (φ.instFreshAt.subst _ h₁').move N₁' := by
            rw [WFF.subst_instFreshAt h₁ hm φ h₁', WFF.move_instFreshAt K₁ hmΔ]
            exact congrArg WFF.instFreshAt
              (WFF.move_move₂ _ _ _ _ (fun _ _ => rfl) fun _ _ => rfl)
          have eR : (((φ.subst _ (h₂.bindAt hm T)).move (N₂.bindAt hmΔ T)).move
              ((Ctx.inc_on hyD).moves.bindAt hmX₂ T)).instAt τ =
              (φ.instFreshAt.subst _ h₂').move N₂' := by
            rw [WFF.subst_instFreshAt h₂ hm φ h₂']
            unfold WFF.instFreshAt
            rw [WFF.move_instAt (Γ := Δ.addEntryAt m (.decl T)) N₂' hmΔ _ (Ctx.freshTm Δ m T),
              WFF.move_mono]
            congr 1
            refine (WFF.move_move₂ _ (N₂.bindAt hmΔ T) ((Ctx.inc_on hyD).moves.bindAt hmX₂ T)
              ((N₂.toOn hyD).bindAt hmΔ T) (fun _ _ => rfl) fun _ _ => rfl).trans ?_
            exact WFF.move_congr₂ _ _ _ (fun _ _ => rfl) fun r hr =>
              (if_neg (Ctx.ne_newRoot_of_bindAt hr)).symm
          have I' : ReplInv Γ₀ (Ξ.addEntryAt m (.decl T)) (Δ.addEntryAt m (.decl T)) D D
              (X₂.on D hyD)
              (θ₁.set (Ξ.nodeView m).newRoot (.ren (.root (Δ.nodeView m).newRoot)))
              (θ₂.set (Ξ.nodeView m).newRoot (.ren (.root (Δ.nodeView m).newRoot))) ρ
              ((Δ.nodeView m).extName ((X₁.on C hX₁).nodeView m) ν) :=
            ⟨fun r e => by
                by_cases e' : r = (Ξ.nodeView m).newRoot
                · rw [e', Subst.set_self, Subst.set_self]
                · rw [Subst.set_ne e', Subst.set_ne e', I.agree r e],
              fun r hr e => by
                by_cases e' : r = (Ξ.nodeView m).newRoot
                · exact ⟨_, by rw [e', Subst.set_self]⟩
                · rw [Subst.set_ne e']
                  refine I.ren r ?_ e
                  obtain ⟨x, hx⟩ := hr
                  exact ⟨x, (View.entry_addEntry_ne (V := Ξ.nodeView m) (e := .decl T)
                    e').symm.trans
                    hx⟩,
              (View.entry_addEntry_ne (V := Ξ.nodeView m) (e := .decl T) hsl).trans I.slot,
              I.hρ, fun r hr => by
                obtain ⟨x, hx⟩ := hr
                exact (View.extName_of_typed (V := (Δ.nodeView m)) ⟨x, K₀.entry hx⟩).trans
                  (I.hν r ⟨x, hx⟩),
              I.hΓ.trans hCD, Ctx.In.refl _, Proof.on_in _ hyD, I.p₁, I.p₂⟩
          have P' : ReplPair s t
              (θ₁.set (Ξ.nodeView m).newRoot (.ren (.root (Δ.nodeView m).newRoot)))
              (θ₂.set (Ξ.nodeView m).newRoot (.ren (.root (Δ.nodeView m).newRoot))) := by
            unfold ReplPair; rw [Subst.set_ne hsl, Subst.set_ne hsl]; exact P
          obtain ⟨d⟩ := replAux s t n φ.instFreshAt h₁' h₂' N₁' N₂'
            (L := ⟨D, (φ.instFreshAt.subst _ h₁').move N₁'⟩ :: L)
            (R := ⟨X₂.on D hyD, (φ.instFreshAt.subst _ h₂').move N₂'⟩ :: R) hsz I' P'
            (List.mem_cons_of_mem _ he) List.mem_cons_self List.mem_cons_self
          have d₁ : Der σ k D (⟨D, (((φ.subst _ (h₁.bindAt hm T)).move (N₁.bindAt hmΔ T)).move
              ((Ctx.inc_on hX₁).moves.bindAt hmX₁ T)).instFreshAt⟩ :: L)
              (⟨X₂.on D hyD, (((φ.subst _ (h₂.bindAt hm T)).move (N₂.bindAt hmΔ T)).move
                ((Ctx.inc_on hyD).moves.bindAt hmX₂ T)).instAt τ⟩ :: R) := by
            rw [eL, eR]; exact d
          exact ⟨.exL hl hX₁ (.exR hr hyD τ d₁)⟩
      | box φ =>
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          have hX₁ := I.in₁
          have hX₂ := I.in₂
          have K₀ := P.moves h₁ I.slot
          have K₂ := N₂.toOn hX₂
          let C₁ := (X₂.on C hX₂).push
          have N₂' : Δ.push.Moves (upd ρ Δ.new (X₂.on C hX₂).new) C₁ ν := K₂.push
          have hC : C.In C₁ := ⟨(X₂.on C hX₂).toView.tree_push false, rfl⟩
          have hx₁ : X₁.In C₁ := hX₁.trans hC
          have hf : X₁.focus = X₂.focus := N₁.view.focus.trans N₂.view.focus.symm
          have ha : C₁.tree.Arrow X₁.focus C₁.focus := by
            rw [hf]; exact (X₂.on C hX₂).toView.arrow_push false
          have pe : (Δ.push.past).map (upd ρ Δ.new (X₂.on C hX₂).new) =
              ρ Δ.focus :: Δ.past.map ρ := by
            change (Δ.focus :: Δ.past).map _ = _
            rw [List.map_cons, upd_ne (Δ.ne_new Δ.here),
              List.map_congr_left fun q hq => upd_ne (Δ.ne_new (Δ.visited q hq))]
          let Lc := (X₁.on C₁ hx₁).go C₁.focus ha
          have pL : Lc.past = (Δ.push.past).map (upd ρ Δ.new (X₂.on C hX₂).new) := by
            rw [pe]; change X₁.focus :: X₁.past = _; rw [N₁.view.focus, I.p₁]
          have pC : C₁.past = (Δ.push.past).map (upd ρ Δ.new (X₂.on C hX₂).new) := by
            rw [pe]; change X₂.focus :: X₂.past = _; rw [N₂.view.focus, I.p₂]
          have N₁' : Δ.push.Moves (upd ρ Δ.new (X₂.on C hX₂).new) Lc ν :=
            ⟨⟨(upd_self _ _ _).symm, N₂'.view.tree⟩, N₂'.sd, pL ▸ List.prefix_refl _⟩
          have eL : ((φ.subst θ₁ h₁.push).move N₁.push).goto (Ctx.inc_on hx₁) ha
              (C₁.thawed _ ha.has.2) = (φ.subst θ₁ h₁.push).move N₁' := by
            unfold WFF.goto
            refine WFF.move_move₂ _ _ _ _ (fun p hp => ?_) fun _ _ => rfl
            rcases Tree.has_add hp with rfl | hp
            · rw [upd_self, upd_self, upd_self]; rfl
            · rw [upd_ne (Δ.ne_new hp), upd_ne (X₁.ne_new (N₁.view.tree.has hp)),
                upd_ne (Δ.ne_new hp)]
          have eR : ((φ.subst θ₂ h₂.push).move N₂.push).move ((Ctx.inc_on hX₂).moves.push) =
              (φ.subst θ₂ h₂.push).move N₂' := by
            refine WFF.move_move₂ _ _ _ _ (fun p hp => ?_) fun _ _ => rfl
            rcases Tree.has_add hp with rfl | hp
            · rw [upd_self, upd_self, upd_self]
            · rw [upd_ne (Δ.ne_new hp), upd_ne (X₂.ne_new (N₂.view.tree.has hp)),
                upd_ne (Δ.ne_new hp)]
          have I' : ReplInv Γ₀ Ξ.push Δ.push C₁ Lc C₁ θ₁ θ₂ (upd ρ Δ.new (X₂.on C hX₂).new) ν :=
            ⟨I.agree, fun r hr e => I.ren r (View.typed_push hr) e,
              (Ξ.toView.tree_push false).entry I.slot,
              fun p hp => (upd_ne (Δ.ne_new (K₀.has hp))).trans (I.hρ p hp), I.hν,
              I.hΓ.trans hC, ⟨Tree.Le.refl _, rfl⟩, Ctx.In.refl _, pL, pC⟩
          obtain ⟨d⟩ := replAux s t n φ h₁.push h₂.push N₁' N₂'
            (L := ⟨Lc, (φ.subst θ₁ h₁.push).move N₁'⟩ :: L)
            (R := ⟨C₁, (φ.subst θ₂ h₂.push).move N₂'⟩ :: R) hsz I' P
            (List.mem_cons_of_mem _ he) List.mem_cons_self List.mem_cons_self
          have d₁ : Der σ k C₁ (⟨Lc, ((φ.subst θ₁ h₁.push).move N₁.push).goto (Ctx.inc_on hx₁) ha
              (C₁.thawed _ ha.has.2)⟩ :: L)
              (⟨C₁, ((φ.subst θ₂ h₂.push).move N₂.push).move
                ((Ctx.inc_on hX₂).moves.push)⟩ :: R) := by
            rw [eL, eR]; exact d
          exact ⟨.boxR hr hX₂ (.boxL hl hx₁ ha d₁)⟩
      | optx y hy φ =>
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          have hX₁ := I.in₁
          have hX₂ := I.in₂
          have hr₀ : ∀ e, Ξ.tree.entry Γ₀.slot = some e → e = .decl .Var := fun e h => by
            rw [I.slot] at h; exact (Option.some.inj h).symm
          have ew : (θ₁.at y).wIdx = (θ₂.at y).wIdx := by
            obtain ⟨X, -, hX⟩ := hy
            rw [Subst.at_congr y (I.agree _ (Tree.Wit.rt_ne hr₀ hX))]
          have hw : ∃ X, Δ.Wit (θ₁.at y).wIdx X := h₁.view.wit hy
          have h₁o : θ₁.OnC (Ξ.openW y hy) (Δ.openW _ hw) := h₁.openW y hy hw
          have h₂o : θ₂.OnC (Ξ.openW y hy) (Δ.openW _ hw) :=
            (h₂.openW y hy (h₂.view.wit hy)).mono (Δ.openW_le_of_eq ew.symm _ _)
          have e₂ : WFF.subst θ₂ h₂ (.optx y hy φ) = .optx _ hw (φ.subst θ₂ h₂o) :=
            WFF.optx_congr ew.symm _ _ (WFF.mono_subst φ _ _ _)
          rw [e₂] at hr
          have hwx₁ : ∃ X, X₁.Wit ((θ₁.at y).wIdx.move ρ ν) X := hw.imp fun _ => N₁.view.wit
          have hwx₂ : ∃ X, X₂.Wit ((θ₁.at y).wIdx.move ρ ν) X := hw.imp fun _ => N₂.view.wit
          have hy₁ : ∃ X, (X₁.on C hX₁).Wit (((θ₁.at y).wIdx.move ρ ν).move fun p => p) X :=
            hwx₁.imp fun _ => (Ctx.inc_on hX₁).moves.view.wit
          let D := (X₁.on C hX₁).openW _ hy₁
          have hCD : C.In D :=
            ⟨((X₁.on C hX₁).le_openW _ hy₁).view.tree, ((X₁.on C hX₁).le_openW _ hy₁).sd⟩
          have hyD : X₂.In D := hX₂.trans hCD
          have hy₂ : ∃ X, (X₂.on D hyD).Wit (((θ₁.at y).wIdx.move ρ ν).move fun p => p) X :=
            hwx₂.imp fun _ => (Ctx.inc_on hyD).moves.view.wit
          have ho : (X₂.on D hyD).tree.Opened (((θ₁.at y).wIdx.move ρ ν).move fun p => p) :=
            (X₁.on C hX₁).opened_openW _ hy₁
          have hk : ∃ X, (X₁.on C hX₁).Wit ((θ₁.at y).wIdx.move ρ ν) X :=
            hw.imp fun _ => (N₁.toOn hX₁).view.wit
          have N₁' : (Δ.openW _ hw).Moves ρ D ν :=
            ((N₁.toOn hX₁).openW _ hw hk).trans_le
              ((X₁.on C hX₁).openW_le_of_eq (VarSymb.move_self _).symm hk hy₁)
          have N₂' : (Δ.openW _ hw).Moves ρ (X₂.on D hyD) ν :=
            ⟨⟨N₂.view.focus, N₁'.view.tree⟩, N₁'.sd, I.p₂ ▸ List.prefix_refl _⟩
          have eL : ((φ.subst θ₁ h₁o).move (N₁.openW _ hw hwx₁)).move
              ((Ctx.inc_on hX₁).moves.openW _ hwx₁ hy₁) = (φ.subst θ₁ h₁o).move N₁' :=
            WFF.move_move₂ _ _ _ _ (fun _ _ => rfl) fun _ _ => rfl
          have eR : (((φ.subst θ₂ h₂o).move (N₂.openW _ hw hwx₂)).move
              ((Ctx.inc_on hyD).moves.openW _ hwx₂ hy₂)).mono (Ctx.openW_le hy₂ ho) =
              (φ.subst θ₂ h₂o).move N₂' := by
            rw [WFF.mono_move]
            exact WFF.move_move₂ _ _ _ _ (fun _ _ => rfl) fun _ _ => rfl
          have I' : ReplInv Γ₀ (Ξ.openW y hy) (Δ.openW _ hw) D D (X₂.on D hyD) θ₁ θ₂ ρ ν :=
            ⟨I.agree, fun r hr e => I.ren r (View.typed_openW (hy := hy) hr) e,
              (Ξ.le_openW y hy).view.tree.entry I.slot, I.hρ, I.hν, I.hΓ.trans hCD,
              Ctx.In.refl _, Proof.on_in _ hyD, I.p₁, I.p₂⟩
          obtain ⟨d⟩ := replAux s t n φ h₁o h₂o N₁' N₂'
            (L := ⟨D, (φ.subst θ₁ h₁o).move N₁'⟩ :: L)
            (R := ⟨X₂.on D hyD, (φ.subst θ₂ h₂o).move N₂'⟩ :: R) hsz I' P
            (List.mem_cons_of_mem _ he) List.mem_cons_self List.mem_cons_self
          have d₁ : Der σ k D (⟨D, ((φ.subst θ₁ h₁o).move (N₁.openW _ hw hwx₁)).move
              ((Ctx.inc_on hX₁).moves.openW _ hwx₁ hy₁)⟩ :: L)
              (⟨X₂.on D hyD, (((φ.subst θ₂ h₂o).move (N₂.openW _ hw hwx₂)).move
                ((Ctx.inc_on hyD).moves.openW _ hwx₂ hy₂)).mono (Ctx.openW_le hy₂ ho)⟩ :: R) := by
            rw [eL, eR]; exact d
          exact ⟨.optL hl hX₁ hy₁ (.optR hr hyD hy₂ ho d₁)⟩

/-- ⭐⭐**Replacement at every formula, cut-free**: from `φ(s)` and `s = t`, `φ(t)`. -/
theorem replGen {k : Bool} {Γ : Ctx} (φ : WFF σ (Γ.bind .Var)) (s t : Term σ Γ.toView .Var) :
    Nonempty (Der σ k Γ [⟨Γ, φ.inst s⟩, ⟨Γ, .eq s t⟩] [⟨Γ, φ.inst t⟩]) := by
  have idM : Γ.Moves (fun p => p) Γ := (Ctx.Le.refl Γ).inc.moves
  have e : ∀ u : Term σ Γ.toView .Var, (φ.inst u).move idM = φ.inst u := fun u => by
    rw [WFF.move_id _ idM (.refl _) (fun _ _ => rfl), WFF.mono_self]
  have I : ReplInv Γ (Γ.bind .Var) Γ Γ Γ Γ (Subst.inst Γ s.ent) (Subst.inst Γ t.ent)
      (fun p => p) (fun r => r.name) :=
    ⟨fun r e => by unfold Subst.inst; rw [Subst.set_ne e, Subst.set_ne e],
      fun r _ e => ⟨.root r, by unfold Subst.inst; rw [Subst.set_ne e]; rfl⟩,
      Tree.entry_bindF_self Γ.here _ _, fun _ _ => rfl, fun _ _ => rfl, Ctx.In.refl _,
      Ctx.In.refl _, Ctx.In.refl _, (List.map_id' _).symm, (List.map_id' _).symm⟩
  exact replAux s t _ φ (.inst (.refl Γ) (s.ent_fits (.refl _)))
    (.inst (.refl Γ) (t.ent_fits (.refl _))) idM idM (Nat.lt_succ_self _) I
    (.inl ⟨Subst.set_self _ _ _, Subst.set_self _ _ _⟩)
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (by change (⟨Γ, (φ.inst s).move idM⟩ : Hyp σ) ∈ _; rw [e]; exact List.mem_cons_self)
    (by change (⟨Γ, (φ.inst t).move idM⟩ : Hyp σ) ∈ _; rw [e]; exact List.mem_cons_self)

end Der

end V13
