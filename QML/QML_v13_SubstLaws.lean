import QML.QML_v13_Subst
import QML.QML_v13_EqH

/-!
# QML v13 — the laws of substitution

* `Term.subst_mono_both`, `WFF.subst_mono_both`: substitution commutes with weakening, and depends
  on the entries of the source's roots.
* ⭐`Term.subst_move_id`: a substitution that leaves a moved term's roots alone leaves the term
  alone.
* ⭐`WFF.subst_comp`: substituting by `θ` and then by `κ` is substituting by `κ` after `θ`
  (`Subst.CompOn`), read entry by entry (`SubE.Comp`).  An address goes to `κ`'s entry; a term
  stays, where `κ` leaves its roots alone.  This covers what the quantifiers need: a binder
  instantiated after a substitution under it (`WFF.instFresh_subst`).
* `Term.subst_eta`: an η-expanded address goes to its entry's term.
* `WFF.subst_eqH`: substitution commutes with `≡`.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Weakening -/

/-- The entries of the source's addresses depend on its roots'. -/
theorem Subst.at_agree {θ θ' : Subst σ} {L : Tree} (e : ∀ r, L.Typed r → θ.root r = θ'.root r)
    {v : VarSymb} (hv : L.Typed v.rt) : θ.at v = θ'.at v := Subst.at_congr v (e _ hv)

/-- An entry's term, weakened, is its term in the larger target. -/
theorem SubE.mono_toTerm {W W' : View} (h : W.Le W') {T : VarType} {e e' : SubE σ} (he : e = e')
    (hf : e.Fits W.tree W.focus T) (hf' : e'.Fits W'.tree W'.focus T) :
    Term.mono h (e.toTerm W T hf) = e'.toTerm W' T hf' := by
  subst he
  cases e with
  | ren w => exact Term.mono_eta T h w hf
  | tm V U t ρ ν => obtain ⟨rfl, _, _⟩ := hf; obtain ⟨_, _, _⟩ := hf'; exact Term.mono_move _ h t
  | body z V U t ρ ν =>
      obtain ⟨rfl, _, _, _⟩ := hf; obtain ⟨_, _, _, _⟩ := hf'; exact Term.mono_move _ h t
  | hide => exact hf.elim

theorem SubE.toTerm_congr {W : View} {T : VarType} {e e' : SubE σ} (he : e = e')
    (hf : e.Fits W.tree W.focus T) (hf' : e'.Fits W.tree W.focus T) :
    e.toTerm W T hf = e'.toTerm W T hf' := by
  subst he
  rfl

theorem View.typed_push {V : View} {f : Bool} {r : Root} (h : (V.push f).tree.Typed r) :
    V.tree.Typed r := h.imp fun _ h => (Tree.entry_add h).2

theorem View.typed_openW {V : View} {y : VarSymb} {hy : ∃ X, V.Wit y X} {r : Root}
    (h : (V.openW y hy).tree.Typed r) : V.tree.Typed r := h.imp fun _ h => by
  change Tree.entry (V.tree.modify _ _) _ = _ at h
  rwa [Tree.entry_openF] at h

theorem Ctx.typed_bind {Γ : Ctx} {T : VarType} {r : Root} (h : (Γ.bind T).tree.Typed r)
    (hr : r ≠ ⟨Γ.focus, .bnd Γ.sd⟩) : Γ.tree.Typed r := h.imp fun _ h => by
  change Tree.entry (Γ.tree.modify _ _) _ = _ at h
  rwa [Tree.entry_bindF_ne hr] at h

theorem Ctx.typed_bindAt {Γ : Ctx} {i : ℕ} {T : VarType} {r : Root}
    (h : (Γ.bindAt i T).tree.Typed r) (hr : r ≠ ⟨Γ.node i, .bnd Γ.sd⟩) : Γ.tree.Typed r :=
  h.imp fun _ h => by
    change Tree.entry (Γ.tree.modify _ _) _ = _ at h
    rwa [Tree.entry_bindF_ne hr] at h

mutual
  theorem Func.subst_mono_both {θ θ' : Subst σ} {V V' W W' : View} (hA : V.Le V') (hB : W.Le W')
      (h : θ.On V W) (h' : θ'.On V' W') (e : ∀ r, V.tree.Typed r → θ.root r = θ'.root r) :
      {n : ℕ} → (g : Func σ V n) →
        Func.mono hB (Func.subst θ h g) = Func.subst θ' h' (Func.mono hA g)
    | _, .F _ => rfl
    | _, .eval g t => by
        simp only [Func.mono, Func.subst, Func.subst_mono_both hA hB h h' e g,
          Term.subst_mono_both hA hB h h' e t]

  /-- ⭐**Substitution commutes with weakening**, and depends on the source's roots. -/
  theorem Term.subst_mono_both {θ θ' : Subst σ} {V V' W W' : View} (hA : V.Le V') (hB : W.Le W')
      (h : θ.On V W) (h' : θ'.On V' W') (e : ∀ r, V.tree.Typed r → θ.root r = θ'.root r) :
      {T : VarType} → (t : Term σ V T) →
        Term.mono hB (Term.subst θ h t) = Term.subst θ' h' (Term.mono hA t)
    | _, .var v hv => SubE.mono_toTerm hB (Subst.at_agree e hv.2.typed) _ _
    | _, .func f => by
        simp only [Term.subst, Term.mono, Func.subst_mono_both hA hB h h' e f]
    | _, .unit => rfl
    | _, .pair s t => by
        simp only [Term.subst, Term.mono, Term.subst_mono_both hA hB h h' e s,
          Term.subst_mono_both hA hB h h' e t]
    | _, .boxtm t => by
        simp only [Term.subst, Term.mono]
        exact congrArg _ (Term.subst_mono_both _ _ _ _ (fun r hr => e r (View.typed_push hr)) t)
    | _, .diatm y hy t => by
        have ey : (θ.at y).wIdx = (θ'.at y).wIdx := by
          rw [Subst.at_agree e (hy.elim fun _ h => View.typed_push h.1.2.typed)]
        simp only [Term.subst, Term.mono]
        refine Term.diatm_congr ey _ _ ?_
        rw [Term.mono_mono]
        exact Term.subst_mono_both _ _ _ _
          (fun r hr => e r (View.typed_push (View.typed_openW (hy := View.Poss.wit hy) hr))) t
end

theorem Rel.subst_mono_both {θ θ' : Subst σ} {V V' W W' : View} (hA : V.Le V') (hB : W.Le W')
    (h : θ.On V W) (h' : θ'.On V' W') (e : ∀ r, V.tree.Typed r → θ.root r = θ'.root r) :
    {n : ℕ} → (ρ : Rel σ V n) → Rel.mono hB (Rel.subst θ h ρ) = Rel.subst θ' h' (Rel.mono hA ρ)
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.mono, Rel.subst, Rel.subst_mono_both hA hB h h' e ρ,
        Term.subst_mono_both hA hB h h' e t]

/-- The slot's entries agree under a binder. -/
theorem Subst.under_agree {θ θ' : Subst σ} {Γ Γ' Δ Δ' : Ctx} (hA : Γ.Le Γ') (hB : Δ.Le Δ')
    (e : ∀ r, Γ.tree.Typed r → θ.root r = θ'.root r) (T : VarType) :
    ∀ r, (Γ.bind T).tree.Typed r → (θ.under Γ Δ).root r = (θ'.under Γ' Δ').root r := fun r hr => by
  unfold Subst.under
  rw [← hA.view.focus, ← hA.sd, ← hB.view.focus, ← hB.sd]
  by_cases h : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · rw [h, Subst.set_self, Subst.set_self]
  · rw [Subst.set_ne h, Subst.set_ne h, e r (Ctx.typed_bind hr h)]

/-- The slot's entries agree under a binder at a walk node. -/
theorem Subst.underAt_agree {θ θ' : Subst σ} {Γ Γ' Δ Δ' : Ctx} (hA : Γ.Le Γ') (hB : Δ.Le Δ')
    {i : ℕ} (hi : i ≤ Γ.past.length) (hi' : i ≤ Δ.past.length)
    (e : ∀ r, Γ.tree.Typed r → θ.root r = θ'.root r) (T : VarType) :
    ∀ r, (Γ.bindAt i T).tree.Typed r →
      (θ.underAt Γ Δ i).root r = (θ'.underAt Γ' Δ' i).root r := fun r hr => by
  unfold Subst.underAt
  rw [← hA.node hi, ← hA.sd, ← hB.node hi', ← hB.sd]
  by_cases h : r = ⟨Γ.node i, .bnd Γ.sd⟩
  · rw [h, Subst.set_self, Subst.set_self]
  · rw [Subst.set_ne h, Subst.set_ne h, e r (Ctx.typed_bindAt hr h)]

/-- ⭐**Substitution in formulas commutes with weakening**, and depends on the source's roots. -/
theorem WFF.subst_mono_both {Γ : Ctx} (φ : WFF σ Γ) : ∀ {θ θ' : Subst σ} {Γ' Δ Δ' : Ctx}
    (hA : Γ.Le Γ') (hB : Δ.Le Δ') (h : θ.OnC Γ Δ) (h' : θ'.OnC Γ' Δ')
    (_ : ∀ r, Γ.tree.Typed r → θ.root r = θ'.root r),
    WFF.mono hB (WFF.subst θ h φ) = WFF.subst θ' h' (WFF.mono hA φ) := by
  induction φ with
  | atom ρ =>
      intro θ θ' Γ' Δ Δ' hA hB h h' e
      simp only [WFF.subst, WFF.mono, Rel.subst_mono_both hA.view hB.view h.view h'.view e]
  | eq s t =>
      intro θ θ' Γ' Δ Δ' hA hB h h' e
      simp only [WFF.subst, WFF.mono, Term.subst_mono_both hA.view hB.view h.view h'.view e]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ =>
      intro θ θ' Γ' Δ Δ' hA hB h h' e
      simp only [WFF.subst, WFF.mono, i₁ hA hB h h' e, i₂ hA hB h h' e]
  | or φ ψ i₁ i₂ =>
      intro θ θ' Γ' Δ Δ' hA hB h h' e
      simp only [WFF.subst, WFF.mono, i₁ hA hB h h' e, i₂ hA hB h h' e]
  | imp φ ψ i₁ i₂ =>
      intro θ θ' Γ' Δ Δ' hA hB h h' e
      simp only [WFF.subst, WFF.mono, i₁ hA hB h h' e, i₂ hA hB h h' e]
  | allAt i hi T φ ih =>
      intro θ θ' Γ' Δ Δ' hA hB h h' e
      simp only [WFF.subst, WFF.mono]
      exact congrArg _ (ih _ _ _ _
        (Subst.underAt_agree hA hB hi (hi.trans h.past.length_le) e T))
  | exAt i hi T φ ih =>
      intro θ θ' Γ' Δ Δ' hA hB h h' e
      simp only [WFF.subst, WFF.mono]
      exact congrArg _ (ih _ _ _ _
        (Subst.underAt_agree hA hB hi (hi.trans h.past.length_le) e T))
  | box φ ih =>
      intro θ θ' Γ' Δ Δ' hA hB h h' e
      simp only [WFF.subst, WFF.mono]
      exact congrArg _ (ih _ _ _ _ fun r hr => e r (View.typed_push (f := false) hr))
  | optx y hy φ ih =>
      intro θ θ' Γ' Δ Δ' hA hB h h' e
      have ey : (θ.at y).wIdx = (θ'.at y).wIdx := by
        rw [Subst.at_agree e (hy.elim fun _ h => h.2.typed)]
      simp only [WFF.subst, WFF.mono]
      refine WFF.optx_congr ey _ _ ?_
      rw [WFF.mono_mono]
      exact ih _ _ _ _ fun r hr => e r (View.typed_openW (hy := hy) hr)
  | up hh φ ih =>
      intro θ θ' Γ' Δ Δ' hA hB h h' e
      simp only [WFF.subst, WFF.mono]
      exact congrArg _ (ih _ _ _ _ e)

/-- ⭐**Substituting, then weakening, is substituting into the larger target.** -/
theorem WFF.mono_subst {Γ : Ctx} (φ : WFF σ Γ) {θ : Subst σ} {Δ Δ' : Ctx} (hB : Δ.Le Δ')
    (h : θ.OnC Γ Δ) (h' : θ.OnC Γ Δ') : WFF.mono hB (WFF.subst θ h φ) = WFF.subst θ h' φ := by
  rw [WFF.subst_mono_both φ (.refl _) hB h h' (fun _ _ => rfl), WFF.mono_self]

theorem WFF.subst_congr {Γ : Ctx} (φ : WFF σ Γ) {θ θ' : Subst σ} {Δ : Ctx} (h : θ.OnC Γ Δ)
    (h' : θ'.OnC Γ Δ) (e : ∀ r, Γ.tree.Typed r → θ.root r = θ'.root r) :
    WFF.subst θ h φ = WFF.subst θ' h' φ := by
  have := WFF.subst_mono_both φ (.refl _) (.refl _) h h' e
  rwa [WFF.mono_self, WFF.mono_self] at this

/-! ## Leaving a term alone -/

/-- ⭐**The substitution leaves the tree's roots alone**, once they are moved along `ρ`. -/
def Subst.IdOn (θ : Subst σ) (ρ : Pos → Pos) (L : Tree) (ν : Root → Name := fun r => r.name) :
    Prop :=
  ∀ r, L.Typed r → θ.root ⟨ρ r.pos, ν r⟩ = .ren (.root ⟨ρ r.pos, ν r⟩)

theorem Subst.IdOn.at {θ : Subst σ} {ρ : Pos → Pos} {ν : Root → Name} {L : Tree}
    (h : θ.IdOn ρ L ν) : ∀ {v : VarSymb}, L.Typed v.rt → θ.at (v.move ρ ν) = .ren (v.move ρ ν)
  | .root r, hr => h r hr
  | .step v s, hr => by
      change (θ.at (v.move ρ ν)).proj (s.move ρ) = _
      rw [Subst.IdOn.at h (v := v) hr]
      rfl

theorem Subst.IdOn.push {θ : Subst σ} {ρ : Pos → Pos} {ν : Root → Name} {V : View}
    (h : θ.IdOn ρ V.tree ν) (f : Bool)
    (l : Pos) : θ.IdOn (upd ρ V.new l) (V.push f).tree ν := fun r hr => by
  have ht := View.typed_push hr
  rw [upd_ne (V.ne_new ht.has)]
  exact h r ht

theorem Subst.IdOn.openW {θ : Subst σ} {ρ : Pos → Pos} {ν : Root → Name} {V : View}
    (h : θ.IdOn ρ V.tree ν) (y : VarSymb)
    (hy : ∃ X, V.Wit y X) : θ.IdOn ρ (V.openW y hy).tree ν := fun r hr => h r (View.typed_openW hr)

mutual
  theorem Func.subst_move_id {θ : Subst σ} {ρ : Pos → Pos} {ν : Root → Name} {V₀ V W : View}
      (h₁ : V₀.Moves ρ V ν) (h₂ : V₀.Moves ρ W ν) (h : θ.On V W) (hid : θ.IdOn ρ V₀.tree ν) :
      {n : ℕ} → (g : Func σ V₀ n) → Func.subst θ h (Func.move h₁ g) = Func.move h₂ g
    | _, .F _ => rfl
    | _, .eval g t => by
        simp only [Func.move, Func.subst, Func.subst_move_id h₁ h₂ h hid g,
          Term.subst_move_id h₁ h₂ h hid t]

  /-- ⭐**A substitution that leaves a moved term's roots alone leaves the term alone.** -/
  theorem Term.subst_move_id {θ : Subst σ} {ρ : Pos → Pos} {ν : Root → Name} {V₀ V W : View}
      (h₁ : V₀.Moves ρ V ν) (h₂ : V₀.Moves ρ W ν) (h : θ.On V W) (hid : θ.IdOn ρ V₀.tree ν) :
      {T : VarType} → (t : Term σ V₀ T) → Term.subst θ h (Term.move h₁ t) = Term.move h₂ t
    | _, .var v hv => by
        simp only [Term.move, Term.subst]
        exact SubE.toTerm_congr (hid.at hv.2.typed) _ (h₂.ty hv)
    | _, .func f => by simp only [Term.move, Term.subst, Func.subst_move_id h₁ h₂ h hid f]
    | _, .unit => rfl
    | _, .pair s t => by
        simp only [Term.move, Term.subst, Term.subst_move_id h₁ h₂ h hid s,
          Term.subst_move_id h₁ h₂ h hid t]
    | _, .boxtm t => by
        simp only [Term.move, Term.subst]
        have k : (V₀.push true).Moves (upd ρ V₀.new V.new) (W.push true) ν := by
          rw [h.new]; exact h₂.push fun h => h
        rw [Term.subst_move_id _ k _ (hid.push true _) t]
        exact congrArg _ (Term.move_congr _ _ (fun p _ => by rw [h.new]) t)
    | _, .diatm y hy t => by
        have ey : (θ.at (y.move (upd ρ V₀.new V.new) ν)).wIdx = y.move (upd ρ V₀.new W.new) ν := by
          rw [(hid.push true V.new).at (hy.elim fun _ h => h.1.2.typed), h.new]
          rfl
        have hy₁ : ∃ X, V.Poss (y.move (upd ρ V₀.new V.new) ν) X := hy.imp fun _ => h₁.poss
        have hy₂ : ∃ X, W.Poss (y.move (upd ρ V₀.new W.new) ν) X := hy.imp fun _ => h₂.poss
        have k : (V₀.pushW y hy).Moves (upd ρ V₀.new V.new) (W.pushW _ (h.poss hy₁)) ν :=
          ((h₂.pushW y hy hy₂).trans_le ((W.push true).openW_le_of_eq ey.symm (View.Poss.wit hy₂)
            (View.Poss.wit (h.poss hy₁)))).congr fun p _ => by rw [h.new]
        simp only [Term.move, Term.subst]
        rw [Term.subst_move_id _ k _ ((hid.push true _).openW y _) t]
        refine Term.diatm_congr ey _ _ ?_
        rw [Term.mono_move]
        exact Term.move_congr _ _ (fun p _ => by rw [h.new]) t
end

/-- A substitution that leaves a term's roots alone. -/
theorem Term.subst_mono_id {θ : Subst σ} {V₀ V W : View} (h₁ : V₀.Le V) (h₂ : V₀.Le W)
    (h : θ.On V W) (hid : θ.IdOn (fun p => p) V₀.tree) {T : VarType} (t : Term σ V₀ T) :
    Term.subst θ h (Term.mono h₁ t) = Term.mono h₂ t := by
  rw [← Term.move_le (.of_le h₁) h₁, ← Term.move_le (.of_le h₂) h₂]
  exact Term.subst_move_id _ _ h hid t

/-! ## Composition -/

/-- ⭐**`e'` is `κ` after `e`.** -/
def SubE.Comp (κ : Subst σ) : SubE σ → SubE σ → Prop
  | .ren w, e' => e' = κ.at w
  | .tm V T t ρ ν, e' => e' = .tm V T t ρ ν ∧ κ.IdOn ρ V.tree ν
  | .body z V T t ρ ν, e' => e' = .body z V T t ρ ν ∧ κ.IdOn ρ V.tree ν ∧ κ.at z = .ren z
  | .hide, e' => e' = .hide

/-- ⭐**`θ'` is `κ` after `θ`** on the tree's roots. -/
def Subst.CompOn (κ θ θ' : Subst σ) (L : Tree) : Prop :=
  ∀ r, L.Typed r → SubE.Comp κ (θ.root r) (θ'.root r)

/-- A term's steps keep "`κ` after". -/
theorem SubE.comp_projTm {κ : Subst σ} {V : View} {ρ : Pos → Pos} {ν : Root → Name}
    (hid : κ.IdOn ρ V.tree ν) {T : VarType} (t : Term σ V T) (s : Step) :
    SubE.Comp κ (SubE.projTm V ρ ν T t s) (SubE.projTm V ρ ν T t s) := by
  unfold SubE.projTm
  split
  · exact ⟨rfl, hid⟩
  · exact ⟨rfl, hid⟩
  · exact ⟨rfl, hid.push true _⟩
  · rename_i y hy _ l
    exact ⟨rfl, (hid.push true _).openW _ _, (hid.push true _).at
      (hy.elim fun _ h => h.1.2.typed)⟩
  · rfl

/-- ⭐**Steps keep "`κ` after".** -/
theorem SubE.Comp.proj {κ : Subst σ} {e e' : SubE σ} (h : SubE.Comp κ e e') (s : Step) :
    SubE.Comp κ (e.proj s) (e'.proj s) := by
  cases e with
  | ren w => rw [show e' = κ.at w from h]; rfl
  | tm V T t ρ ν => obtain ⟨rfl, hid⟩ := h; exact SubE.comp_projTm hid t s
  | body z V T t ρ ν => obtain ⟨rfl, hid, -⟩ := h; exact SubE.comp_projTm hid t s
  | hide => rw [show e' = .hide from h]; rfl

/-- "`κ` after", at every address. -/
theorem Subst.CompOn.at {κ θ θ' : Subst σ} {L : Tree} (hc : κ.CompOn θ θ' L) :
    ∀ {v : VarSymb}, L.Typed v.rt → SubE.Comp κ (θ.at v) (θ'.at v)
  | .root r, hr => hc r hr
  | .step v s, hr => (Subst.CompOn.at hc (v := v) hr).proj s

/-- An entry's term, substituted, is the composed entry's. -/
theorem SubE.Comp.toTerm {κ : Subst σ} {W X : View} (hκ : κ.On W X) {e e' : SubE σ}
    (hc : SubE.Comp κ e e') (he : e.Fits W.tree W.focus .Var) (he' : e'.Fits X.tree X.focus .Var) :
    Term.subst κ hκ (e.toTerm W .Var he) = e'.toTerm X .Var he' := by
  cases e with
  | ren w => exact SubE.toTerm_congr (Eq.symm hc) _ _
  | tm V U t ρ ν =>
      obtain ⟨rfl, hid⟩ := hc
      obtain ⟨rfl, _, _⟩ := he
      obtain ⟨_, _, _⟩ := he'
      exact Term.subst_move_id _ _ hκ hid t
  | body z V U t ρ ν =>
      obtain ⟨rfl, hid, -⟩ := hc
      obtain ⟨rfl, _, _, _⟩ := he
      obtain ⟨_, _, _, _⟩ := he'
      exact Term.subst_move_id _ _ hκ hid t
  | hide => exact he.elim

/-- The composed witness. -/
theorem SubE.Comp.wIdx {κ : Subst σ} {e e' : SubE σ} (h : SubE.Comp κ e e') {L : Tree} {p : Pos}
    {X : VarType} (he : e.FitsW L p X) : (κ.at e.wIdx).wIdx = e'.wIdx := by
  cases e with
  | ren w => rw [show e' = κ.at w from h]; rfl
  | body z V U t ρ ν =>
      obtain ⟨rfl, -, hz⟩ := h
      change (κ.at z).wIdx = z
      rw [hz]
      rfl
  | tm _ _ _ _ _ => exact he.elim
  | hide => exact he.elim

mutual
  theorem Func.subst_comp {κ θ θ' : Subst σ} {V W X : View} (hθ : θ.On V W) (hκ : κ.On W X)
      (hθ' : θ'.On V X) (hc : κ.CompOn θ θ' V.tree) :
      {n : ℕ} → (g : Func σ V n) → Func.subst κ hκ (Func.subst θ hθ g) = Func.subst θ' hθ' g
    | _, .F _ => rfl
    | _, .eval g t => by
        simp only [Func.subst, Func.subst_comp hθ hκ hθ' hc g, Term.subst_comp hθ hκ hθ' hc t]

  /-- ⭐**Substituting by `θ` then `κ` is substituting by `κ` after `θ`.** -/
  theorem Term.subst_comp {κ θ θ' : Subst σ} {V W X : View} (hθ : θ.On V W) (hκ : κ.On W X)
      (hθ' : θ'.On V X) (hc : κ.CompOn θ θ' V.tree) :
      {T : VarType} → (t : Term σ V T) → Term.subst κ hκ (Term.subst θ hθ t) = Term.subst θ' hθ' t
    | _, .var v hv => (hc.at hv.2.typed).toTerm hκ _ _
    | _, .func f => by simp only [Term.subst, Func.subst_comp hθ hκ hθ' hc f]
    | _, .unit => rfl
    | _, .pair s t => by
        simp only [Term.subst, Term.subst_comp hθ hκ hθ' hc s, Term.subst_comp hθ hκ hθ' hc t]
    | _, .boxtm t => by
        simp only [Term.subst]
        exact congrArg _ (Term.subst_comp _ _ _ (fun r hr => hc r (View.typed_push hr)) t)
    | _, .diatm y hy t => by
        have hcp : κ.CompOn θ θ' (V.push true).tree := fun r hr => hc r (View.typed_push hr)
        have hw : (κ.at (θ.at y).wIdx).wIdx = (θ'.at y).wIdx := hy.elim fun _ h =>
          (hcp.at h.1.2.typed).wIdx ((hθ.push true).ok.fitsW h.1.2)
        have hy₁ := hθ.poss hy
        have k : θ'.On (V.pushW y hy) (X.pushW _ (hκ.poss hy₁)) :=
          (hθ'.pushW y hy (hθ'.poss hy)).mono ((X.push true).openW_le_of_eq hw.symm _ _)
        simp only [Term.subst]
        rw [Term.subst_comp _ _ k
          (fun r hr => hcp r (View.typed_openW (hy := View.Poss.wit hy) hr)) t]
        refine Term.diatm_congr hw _ _ ?_
        rw [Term.subst_mono_both (.refl _) _ k (hθ'.pushW y hy (hθ'.poss hy)) (fun _ _ => rfl),
          Term.mono_self]
end

theorem Rel.subst_comp {κ θ θ' : Subst σ} {V W X : View} (hθ : θ.On V W) (hκ : κ.On W X)
    (hθ' : θ'.On V X) (hc : κ.CompOn θ θ' V.tree) :
    {n : ℕ} → (ρ : Rel σ V n) → Rel.subst κ hκ (Rel.subst θ hθ ρ) = Rel.subst θ' hθ' ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.subst, Rel.subst_comp hθ hκ hθ' hc ρ, Term.subst_comp hθ hκ hθ' hc t]

/-! ### Under a binder -/

/-- An entry that fits a tree keeps "`κ` after" where `κ` changes only at a root that is new. -/
theorem SubE.Comp.set {κ : Subst σ} {L : Tree} {r₀ : Root} (hn : ¬ L.Typed r₀) {e e' : SubE σ}
    (hc : SubE.Comp κ e e') {p : Pos} {T : VarType} (hf : e.Fits L p T ∨ e.FitsW L p T) (e₀ : SubE
        σ) :
    SubE.Comp (κ.set r₀ e₀) e e' := by
  have idOn : ∀ {V : View} {ρ : Pos → Pos} {ν : Root → Name} {L' : Tree},
      Tree.Moves ρ V.tree L' ν → (∀ r, L'.Typed r → L.Typed r) → κ.IdOn ρ V.tree ν →
        (κ.set r₀ e₀).IdOn ρ V.tree ν :=
    fun hm hL hid r hr => by
      have : L.Typed ⟨_, _⟩ := hL _ (hr.imp fun _ => hm.entry)
      rw [Subst.set_ne fun e => hn (by rw [← e]; exact this)]
      exact hid r hr
  cases e with
  | ren w =>
      rw [show e' = κ.at w from hc]
      refine (Subst.at_set fun e => hn ?_).symm
      rw [← e]
      exact hf.elim (fun h => h.2.typed) fun h => h.2.typed
  | tm V U t ρ ν =>
      obtain ⟨rfl, hid⟩ := hc
      exact ⟨rfl, idOn (hf.elim (fun h => h.2.2) fun h => h.elim) (fun _ h => h) hid⟩
  | body z V U t ρ ν =>
      obtain ⟨rfl, hid, hz⟩ := hc
      have hz' : L.Typed z.rt → (κ.set r₀ e₀).at z = .ren z := fun h => by
        rw [Subst.at_set fun e => hn (by rw [← e]; exact h)]; exact hz
      rcases hf with ⟨rfl, rfl, hm, ⟨Z, hZ⟩, -⟩ | ⟨hp, ⟨Z, hZ⟩, rfl, rfl, hm⟩
      · exact ⟨rfl, idOn hm (fun _ h => h) hid, hz' hZ.typed⟩
      · refine ⟨rfl, idOn hm (fun r hr => ?_) hid, hz' hZ.typed⟩
        exact hr.imp fun _ h => by rwa [Tree.entry_openF] at h
  | hide => exact hc

/-- Every root's entry fits. -/
theorem Subst.Ok.typed {θ : Subst σ} {L L' : Tree} (h : θ.Ok L L') {r : Root} (hr : L.Typed r) :
    ∃ T, (θ.root r).Fits L' r.pos T ∨ (θ.root r).FitsW L' r.pos T := by
  obtain ⟨e, he⟩ := hr
  cases e with
  | decl T => exact ⟨T, Or.inl (h.decl r T he)⟩
  | wit X => exact ⟨X, Or.inr (h.wroot r X he)⟩

/-- ⭐**"`κ` after" passes under a binder.** -/
theorem Subst.CompOn.bind {κ θ θ' : Subst σ} {Γ Δ Ω : Ctx} (hθ : θ.OnC Γ Δ)
    (hc : κ.CompOn θ θ' Γ.tree) (T : VarType) :
    (κ.under Δ Ω).CompOn (θ.under Γ Δ) (θ'.under Γ Ω) (Γ.bind T).tree := fun r hr => by
  by_cases h : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · unfold Subst.under
    rw [h, Subst.set_self, Subst.set_self]
    exact (Subst.set_self _ _ _).symm
  · have ht := Ctx.typed_bind hr h
    unfold Subst.under
    rw [Subst.set_ne h, Subst.set_ne h]
    obtain ⟨U, hU⟩ := hθ.view.ok.typed ht
    exact (hc r ht).set (L := Δ.tree) (fun ht => Δ.slots.ne ht Δ.focus rfl) hU _

/-- "`κ` after" passes under a binder at a walk node. -/
theorem Subst.CompOn.bindAt {κ θ θ' : Subst σ} {Γ Δ Ω : Ctx} (hθ : θ.OnC Γ Δ)
    (hc : κ.CompOn θ θ' Γ.tree) {i : ℕ} (hi : i ≤ Γ.past.length) (T : VarType) :
    (κ.underAt Δ Ω i).CompOn (θ.underAt Γ Δ i) (θ'.underAt Γ Ω i) (Γ.bindAt i T).tree :=
  fun r hr => by
  have hn : Γ.node i = Δ.node i := hθ.node hi
  by_cases h : r = ⟨Γ.node i, .bnd Γ.sd⟩
  · unfold Subst.underAt
    rw [h, Subst.set_self, ← hn, Subst.set_self]
    exact (Subst.set_self _ _ _).symm
  · have ht := Ctx.typed_bindAt hr h
    unfold Subst.underAt
    rw [Subst.set_ne h, Subst.set_ne h]
    obtain ⟨U, hU⟩ := hθ.view.ok.typed ht
    exact (hc r ht).set (L := Δ.tree) (fun ht => Δ.slots.ne ht (Δ.node i) rfl) hU _

/-- ⭐**Substituting a formula by `θ` then `κ` is substituting it by `κ` after `θ`.** -/
theorem WFF.subst_comp {Γ : Ctx} (φ : WFF σ Γ) : ∀ {κ θ θ' : Subst σ} {Δ Ω : Ctx} (hθ : θ.OnC Γ Δ)
    (hκ : κ.OnC Δ Ω) (hθ' : θ'.OnC Γ Ω), κ.CompOn θ θ' Γ.tree →
    WFF.subst κ hκ (WFF.subst θ hθ φ) = WFF.subst θ' hθ' φ := by
  induction φ with
  | atom ρ =>
      intro κ θ θ' Δ Ω hθ hκ hθ' hc
      simp only [WFF.subst, Rel.subst_comp hθ.view hκ.view hθ'.view hc]
  | eq s t =>
      intro κ θ θ' Δ Ω hθ hκ hθ' hc
      simp only [WFF.subst, Term.subst_comp hθ.view hκ.view hθ'.view hc]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ =>
      intro κ θ θ' Δ Ω hθ hκ hθ' hc
      simp only [WFF.subst, i₁ hθ hκ hθ' hc, i₂ hθ hκ hθ' hc]
  | or φ ψ i₁ i₂ =>
      intro κ θ θ' Δ Ω hθ hκ hθ' hc
      simp only [WFF.subst, i₁ hθ hκ hθ' hc, i₂ hθ hκ hθ' hc]
  | imp φ ψ i₁ i₂ =>
      intro κ θ θ' Δ Ω hθ hκ hθ' hc
      simp only [WFF.subst, i₁ hθ hκ hθ' hc, i₂ hθ hκ hθ' hc]
  | allAt i hi T φ ih =>
      intro κ θ θ' Δ Ω hθ hκ hθ' hc
      simp only [WFF.subst]
      exact congrArg _ (ih _ _ _ (hc.bindAt hθ hi T))
  | exAt i hi T φ ih =>
      intro κ θ θ' Δ Ω hθ hκ hθ' hc
      simp only [WFF.subst]
      exact congrArg _ (ih _ _ _ (hc.bindAt hθ hi T))
  | box φ ih =>
      intro κ θ θ' Δ Ω hθ hκ hθ' hc
      simp only [WFF.subst]
      exact congrArg _ (ih _ _ _ fun r hr => hc r (View.typed_push (f := false) hr))
  | optx y hy φ ih =>
      intro κ θ θ' Δ Ω hθ hκ hθ' hc
      have hw : (κ.at (θ.at y).wIdx).wIdx = (θ'.at y).wIdx := hy.elim fun _ h =>
        (hc.at h.2.typed).wIdx (hθ.view.ok.fitsW h.2)
      have hy₁ := hθ.view.wit hy
      have hy₂ := hθ'.view.wit hy
      have k : θ'.OnC (_ : Ctx) (Ω.openW _ (hκ.view.wit hy₁)) :=
        (hθ'.openW y hy hy₂).mono (Ω.openW_le_of_eq hw.symm _ _)
      simp only [WFF.subst]
      rw [ih _ _ k fun r hr => hc r (View.typed_openW (hy := hy) hr)]
      refine WFF.optx_congr hw _ _ ?_
      exact WFF.mono_subst φ _ k (hθ'.openW y hy hy₂)
  | up hh φ ih =>
      intro κ θ θ' Δ Ω hθ hκ hθ' hc
      simp only [WFF.subst]
      exact congrArg _ (ih _ _ _ hc)

/-! ## A binder instantiated after a substitution under it -/

/-- ⭐**The slot sent to an entry** that fits the focus. -/
theorem Subst.OnC.set {θ : Subst σ} {Γ Δ : Ctx} (h : θ.OnC Γ Δ) {T : VarType} {e : SubE σ}
    (he : e.Fits Δ.tree Δ.focus T) : (θ.set ⟨Γ.focus, .bnd Γ.sd⟩ e).OnC (Γ.bind T) Δ :=
  ⟨⟨h.view.focus, h.view.bd, h.view.ok.declare (fun ht => Γ.slots.ne ht Γ.focus rfl)
    (Γ.toView.le_bind Γ.sd Γ.slots T).tree
    (Tree.sk_modify (Layer.bindF Γ.sd T) (fun _ => by rfl) Γ.tree Γ.focus).2
    (Tree.entry_bindF_self Γ.here _ _) (fun _ hr => Tree.entry_bindF_ne hr)
    (fun _ => Tree.opened_bindF)
    (by change e.Fits _ Γ.focus T; rw [h.view.focus]; exact he)⟩, h.past⟩

theorem SubE.comp_id (e : SubE σ) : SubE.Comp Subst.id e e := by
  cases e with
  | ren w => exact (Subst.at_id w).symm
  | tm V U t ρ ν => exact ⟨rfl, fun _ _ => rfl⟩
  | body z V U t ρ ν => exact ⟨rfl, fun _ _ => rfl, Subst.at_id z⟩
  | hide => rfl

/-- ⭐**The binder equation**: instantiating after substituting under the binder is substituting with
    the slot sent to the term. -/
theorem WFF.subst_inst {θ : Subst σ} {Γ Δ Δ' : Ctx} (h : θ.OnC Γ Δ) (hB : Δ.Le Δ') {T : VarType}
    (ψ : WFF σ (Γ.bind T)) (t : Term σ Δ'.toView T) :
    WFF.inst (WFF.mono (hB.bind T) (WFF.subst (θ.under Γ Δ) (h.bind T) ψ)) t =
      WFF.subst (θ.set ⟨Γ.focus, .bnd Γ.sd⟩ t.ent)
        ((h.mono hB).set (t.ent_fits (.refl _))) ψ := by
  have e : θ.under Γ Δ = θ.under Γ Δ' := by
    unfold Subst.under
    rw [hB.view.focus, hB.sd]
  have k : (θ.under Γ Δ).OnC (Γ.bind T) (Δ'.bind T) := by rw [e]; exact (h.mono hB).bind T
  unfold WFF.inst
  rw [WFF.mono_subst ψ _ _ k]
  refine WFF.subst_comp ψ k _ _ fun r hr => ?_
  by_cases hr' : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · rw [e]
    unfold Subst.under Subst.inst
    rw [hr', Subst.set_self, Subst.set_self]
    exact (Subst.set_self _ _ _).symm
  · have ht := Ctx.typed_bind hr hr'
    unfold Subst.under
    rw [Subst.set_ne hr', Subst.set_ne hr']
    obtain ⟨U, hU⟩ := (h.mono hB).view.ok.typed ht
    exact (SubE.comp_id _).set (L := Δ'.tree) (fun ht => Δ'.slots.ne ht Δ'.focus rfl) hU _

/-- ⭐**A walk-node slot sent to an entry** that fits that node. -/
theorem Subst.OnC.setAt {θ : Subst σ} {Γ Δ : Ctx} (h : θ.OnC Γ Δ) {i : ℕ} (hi : i ≤ Γ.past.length)
    {T : VarType} {e : SubE σ} (he : e.Fits Δ.tree (Δ.node i) T) :
    (θ.set ⟨Γ.node i, .bnd Γ.sd⟩ e).OnC (Γ.bindAt i T) Δ :=
  ⟨⟨h.view.focus, h.view.bd, h.view.ok.declare (fun ht => Γ.slots.ne ht (Γ.node i) rfl)
    (Γ.toView.le_bindAt (Γ.node i) Γ.sd Γ.slots T).tree
    (Tree.sk_modify (Layer.bindF Γ.sd T) (fun _ => by rfl) Γ.tree (Γ.node i)).2
    (Tree.entry_bindF_self (Γ.has_node i) _ _) (fun _ hr => Tree.entry_bindF_ne hr)
    (fun _ => Tree.opened_bindF)
    (by rw [h.node hi]; exact he)⟩, h.past⟩

/-- ⭐**The binder equation at a walk node.** -/
theorem WFF.subst_instAt {θ : Subst σ} {Γ Δ Δ' : Ctx} (h : θ.OnC Γ Δ) (hB : Δ.Le Δ') {i : ℕ}
    (hi : i ≤ Γ.past.length) {T : VarType} (ψ : WFF σ (Γ.bindAt i T))
    (t : Term σ (Δ'.toView.at (Δ'.node i) (Δ'.has_node i)) T) :
    WFF.instAt (WFF.mono (hB.bindAt (hi.trans h.past.length_le) T)
        (WFF.subst (θ.underAt Γ Δ i) (h.bindAt hi T) ψ)) t =
      WFF.subst (θ.set ⟨Γ.node i, .bnd Γ.sd⟩ t.ent)
        ((h.mono hB).setAt hi (t.ent_fits (.refl _))) ψ := by
  have hi' : i ≤ Δ.past.length := hi.trans h.past.length_le
  have e : θ.underAt Γ Δ i = θ.underAt Γ Δ' i := by
    unfold Subst.underAt
    rw [hB.node hi', hB.sd]
  have k : (θ.underAt Γ Δ i).OnC (Γ.bindAt i T) (Δ'.bindAt i T) := by
    rw [e]; exact (h.mono hB).bindAt hi T
  unfold WFF.instAt
  rw [WFF.mono_subst ψ _ _ k]
  refine WFF.subst_comp ψ k _ _ fun r hr => ?_
  by_cases hr' : r = ⟨Γ.node i, .bnd Γ.sd⟩
  · rw [e]
    unfold Subst.underAt Subst.instAt
    rw [hr', Subst.set_self, Subst.set_self]
    exact (Subst.set_self _ _ _).symm
  · have ht := Ctx.typed_bindAt hr hr'
    unfold Subst.underAt
    rw [Subst.set_ne hr', Subst.set_ne hr']
    obtain ⟨U, hU⟩ := (h.mono hB).view.ok.typed ht
    exact (SubE.comp_id _).set (L := Δ'.tree) (fun ht => Δ'.slots.ne ht (Δ'.node i) rfl) hU _

/-! ## η-expansions and `≡` -/

/-- ⭐**Substituting an η-expanded address** gives its entry's term. -/
theorem Term.subst_eta (θ : Subst σ) : ∀ (U : VarType) {V W : View} (h : θ.On V W) (v : VarSymb)
    (hv : V.Ty v U), Term.subst θ h (Term.eta U v hv) = (θ.at v).toTerm W U (h.fits hv)
  | .Var, _, _, _, _, _ => rfl
  | .VTypeOne, _, W, h, v, hv => by
      generalize (θ.at v).toTerm W .VTypeOne (h.fits hv) = t
      cases t
      rfl
  | .VTypeProd A B, _, W, h, v, hv => by
      simp only [Term.eta, Term.subst, Term.subst_eta θ A, Term.subst_eta θ B]
      have key : ∀ (e : SubE σ) (he : e.Fits W.tree W.focus (.VTypeProd A B)),
          Term.pair ((e.proj .fst).toTerm W A he.fst) ((e.proj .snd).toTerm W B he.snd) =
            e.toTerm W (.VTypeProd A B) he := fun e he => by
        cases e with
        | ren w => rfl
        | tm V U t ρ ν => obtain ⟨rfl, _, _⟩ := he; cases t; rfl
        | body z V U t ρ ν => obtain ⟨rfl, _, _, _⟩ := he; cases t; rfl
        | hide => exact he.elim
      exact key _ (h.fits hv)
  | .VTypeBox A, V, W, h, v, hv => by
      simp only [Term.eta, Term.subst, Term.subst_eta θ A]
      have key : ∀ (e : SubE σ) (he : e.Fits W.tree W.focus (.VTypeBox A)) (l : Pos) (hl : l =
          W.new)
          (hk : (e.proj (.box l)).Fits (W.push true).tree W.new A),
          Term.boxtm ((e.proj (.box l)).toTerm (W.push true) A hk) =
            e.toTerm W (.VTypeBox A) he := fun e he l hl hk => by
        subst hl
        cases e with
        | ren w => rfl
        | tm V U t ρ ν => obtain ⟨rfl, _, _⟩ := he; cases t; rfl
        | body z V U t ρ ν => obtain ⟨rfl, _, _, _⟩ := he; cases t; rfl
        | hide => exact he.elim
      exact key _ (h.fits hv) V.new h.new _
  | .VTypeDia A, V, W, h, v, hv => by
      simp only [Term.eta, Term.subst, Term.subst_eta θ A]
      have key : ∀ (e : SubE σ) (he : e.Fits W.tree W.focus (.VTypeDia A)) (l : Pos) (hl : l =
          W.new)
          (hy : ∃ X, W.Poss (e.proj (.dia l)).wIdx X)
          (hk : (e.proj (.dia l)).Fits (W.pushW _ hy).tree W.new A),
          Term.diatm (e.proj (.dia l)).wIdx hy ((e.proj (.dia l)).toTerm (W.pushW _ hy) A hk) =
            e.toTerm W (.VTypeDia A) he := fun e he l hl hy hk => by
        subst hl
        cases e with
        | ren w => rfl
        | tm V U t ρ ν => obtain ⟨rfl, _, _⟩ := he; cases t; rfl
        | body z V U t ρ ν => obtain ⟨rfl, _, _, _⟩ := he; cases t; rfl
        | hide => exact he.elim
      exact key _ (h.fits hv) V.new h.new _ _

/-- ⭐**Substitution commutes with `≡`.** -/
theorem WFF.subst_eqH (θ : Subst σ) : ∀ (U : VarType) {Γ Δ : Ctx} (h : θ.OnC Γ Δ)
    (t s : Term σ Γ.toView U), WFF.subst θ h (WFF.eqH U t s) =
      WFF.eqH U (Term.subst θ h.view t) (Term.subst θ h.view s)
  | .Var, _, _, _, _, _ => rfl
  | .VTypeOne, _, _, _, _, _ => rfl
  | .VTypeProd A B, _, _, h, .pair t₁ t₂, .pair s₁ s₂ => by
      simp only [WFF.eqH, WFF.subst, Term.subst, WFF.subst_eqH θ A, WFF.subst_eqH θ B]
  | .VTypeBox A, Γ, Δ, h, .boxtm t, .boxtm s => by
      simp only [WFF.eqH, WFF.subst, Term.subst, WFF.subst_eqH θ A]
      rw [Term.subst_mono_both Γ.toView.thaw Δ.toView.thaw (h.view.push true) h.push.view
        (fun _ _ => rfl) t, Term.subst_mono_both Γ.toView.thaw Δ.toView.thaw (h.view.push true)
        h.push.view (fun _ _ => rfl) s]
  | .VTypeDia A, Γ, Δ, h, .diatm y hy t, .diatm y' hy' s => by
      simp only [WFF.eqH, WFF.subst, Term.subst, WFF.subst_eqH θ A]
      have z := h.view.poss hy
      have z' := h.view.poss hy'
      have k : θ.On (Γ.pushWW y y' hy hy').toView
          (Δ.pushWW (θ.at y).wIdx (θ.at y').wIdx z z').toView :=
        ((h.push.openW y (View.Poss.witF hy) (View.Poss.witF z)).openW y' (Ctx.witF₂ hy hy')
          (Ctx.witF₂ z z')).view
      rw [Term.subst_mono_both (Γ.le_pushWW₁ y y' hy hy') (Δ.le_pushWW₁ _ _ z z')
          (h.view.pushW y hy z) k (fun _ _ => rfl) t,
        Term.subst_mono_both (Γ.le_pushWW₂ y y' hy hy') (Δ.le_pushWW₂ _ _ z z')
          (h.view.pushW y' hy' z') k (fun _ _ => rfl) s]

end V13
