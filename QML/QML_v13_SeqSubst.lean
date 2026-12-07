import QML.QML_v13_SeqMap
import QML.QML_v13_SubstComp

/-!
# QML v13 — tree sequents under substitution

Spec §5.19, `Der.subst`.  ⭐A derivation of `C ⊢ Δ ⇒ Θ` carries along a substitution `θ` from `C`'s
tree to `C'`'s, with the same positions (`Der.subst`): each hypothesis goes to its substituted
image at a context with the same route (`Hyp.Subst`).  New roots the derivation adds go to the
target's new roots (`θ` extended by `ren`), new branches to the same branches.  It is cut's `∀`/`∃`
case: the eigenvariable replaced by a term, and the tree without it.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Contexts and formulas, read on the target -/

/-- The place and route of `Γ`, on a tree with the same positions. -/
def Ctx.onSk (Γ C' : Ctx) (hS : Γ.tree.Sk C'.tree) : Ctx where
  tree := C'.tree
  bd := C'.bd
  focus := Γ.focus
  good := C'.good
  here := hS.has _ Γ.here
  past := Γ.past
  walk := Γ.walk.sk hS
  thawed := C'.thawed

theorem Ctx.onSk_in (Γ C' : Ctx) (hS : Γ.tree.Sk C'.tree) : (Γ.onSk C' hS).In C' := ⟨.refl _, rfl⟩

namespace Subst

variable {θ : Subst σ}

/-- A substitution between the readings on the trees. -/
theorem OnC.on {C C' Γ Γ₁ : Ctx} (OC : θ.Ok C.tree C'.tree) (hbd : C.bd = C'.bd)
    (h : θ.OnC Γ Γ₁) (hx : Γ.In C) (hx₁ : Γ₁.In C') : θ.OnC (Γ.on C hx) (Γ₁.on C' hx₁) :=
  ⟨⟨h.view.focus, hbd, OC⟩, h.past⟩

/-- A substitution from a reading on the tree to the same place and route on the target. -/
theorem OnC.onSk {C C' Γ : Ctx} (OC : θ.Ok C.tree C'.tree) (hbd : C.bd = C'.bd) (hx : Γ.In C) :
    θ.OnC (Γ.on C hx) (Γ.onSk C' (hx.tree.sk.trans OC.sk)) :=
  ⟨⟨rfl, hbd, OC⟩, List.prefix_refl _⟩

/-- ⭐**A new entry on both sides**: the new root goes to the new root. -/
theorem Ok.addEntry {V V' : View} (h : θ.Ok V.tree V'.tree) (hf : V.focus = V'.focus)
    (T : VarType) : (θ.set V.newRoot (.ren (.root V'.newRoot))).Ok (V.addEntry (.decl T)).tree
      (V'.addEntry (.decl T)).tree :=
  (h.mono (V'.le_addEntry _).tree).declare V.not_typed_newRoot (V.le_addEntry _).tree
    (Tree.sk_modify (Layer.addE (.decl T)) (fun _ => rfl) V.tree V.focus).2
    (V.entry_addEntry_self _)
    (fun _ hr => View.entry_addEntry_ne hr) (fun _ hy => View.opened_addEntry hy)
    ⟨by change V'.focus = V.focus; exact hf.symm, Or.inl (V'.entry_addEntry_self _)⟩

end Subst

/-- Substitution commutes with a move that fixes the target's entries. -/
theorem WFF.subst_move_fix {θ : Subst σ} {Γ Δ Γ' Δ' : Ctx} {π ρ : Pos → Pos} (φ : WFF σ Γ)
    (h : θ.OnC Γ Δ) (h' : θ.OnC Γ' Δ') (N : Γ.Moves π Γ') (M : Δ.Moves ρ Δ')
    (e : ∀ p, Γ.tree.Has p → π p = ρ p) (L : Tree)
    (hin : ∀ r, Γ.tree.Typed r → (θ.root r).In L) (hρ : ∀ q, L.Has q → ρ q = q)
    (hπ : ∀ r, Γ.tree.Typed r → π r.pos = r.pos) :
    WFF.move M (WFF.subst θ h φ) = WFF.subst θ h' (WFF.move N φ) :=
  WFF.move_subst φ h h' N M e fun r hr => by
    rw [show (⟨π r.pos, (fun r : Root => r.name) r⟩ : Root) = r by rw [hπ r hr]]
    exact SubE.Moved.refl hρ (hin r hr)

/-- Substitution commutes with weakening. -/
theorem WFF.subst_wk {θ : Subst σ} {Γ Δ Γ' Δ' : Ctx} (φ : WFF σ Γ) (h : θ.OnC Γ Δ)
    (h' : θ.OnC Γ' Δ') (g : Γ.Inc Γ') (g' : Δ.Inc Δ') :
    (φ.subst θ h).wk g' = (φ.wk g).subst θ h' :=
  WFF.subst_move_fix φ h h' g.moves g'.moves (fun _ _ => rfl) Δ.tree
    (fun _ hr => h.view.ok.rootIn hr) (fun _ _ => rfl) fun _ _ => rfl

/-- ⭐**Opening a binder at a fresh root commutes with substitution**, when the new root goes to
    the new root. -/
theorem WFF.subst_instFresh {θ : Subst σ} {Γ Δ : Ctx} (h : θ.OnC Γ Δ) {T : VarType}
    (ψ : WFF σ (Γ.bind T))
    (h₁ : (θ.set Γ.toView.newRoot (.ren (.root Δ.toView.newRoot))).OnC (Γ.addEntry (.decl T))
      (Δ.addEntry (.decl T))) :
    WFF.subst _ h₁ ψ.instFresh = (WFF.subst (θ.under Γ Δ) (h.bind T) ψ).instFresh := by
  unfold WFF.instFresh
  rw [WFF.subst_inst']
  congr 1
  · refine (WFF.subst_mono_both ψ _ _ (h.bind T) (h₁.bind T) fun r hr => ?_).symm
    unfold Subst.under
    rw [Ctx.sd_addEntry, Ctx.sd_addEntry]
    dsimp only [Ctx.addEntry, View.addEntry, View.addEntryAt]
    by_cases hs : r = ⟨Γ.focus, .bnd Γ.sd⟩
    · rw [hs, Subst.set_self, Subst.set_self]
    · rw [Subst.set_ne hs, Subst.set_ne hs, Subst.set_ne (Ctx.ne_newRoot_of_bind hr)]
  · rw [Term.subst_eta]
    exact SubE.toTerm_congr (Subst.set_self _ _ _) _ _

/-- ⭐**Opening a walk-node binder at a fresh root commutes with substitution**, when the new root
    goes to the new root. -/
theorem WFF.subst_instFreshAt {θ : Subst σ} {Γ Δ : Ctx} (h : θ.OnC Γ Δ) {i : ℕ}
    (hi : i ≤ Γ.past.length) {T : VarType} (ψ : WFF σ (Γ.bindAt i T))
    (h₁ : (θ.set (Γ.toView.at (Γ.node i) (Γ.has_node i)).newRoot
      (.ren (.root (Δ.toView.at (Δ.node i) (Δ.has_node i)).newRoot))).OnC
        (Γ.addEntryAt i (.decl T)) (Δ.addEntryAt i (.decl T))) :
    WFF.subst _ h₁ ψ.instFreshAt = (WFF.subst (θ.underAt Γ Δ i) (h.bindAt hi T) ψ).instFreshAt := by
  unfold WFF.instFreshAt
  rw [WFF.subst_instAt' (Γ := Γ.addEntryAt i (.decl T)) _ hi]
  congr 1
  · refine (WFF.subst_mono_both ψ _ _ (h.bindAt hi T) (h₁.bindAt hi T) fun r hr => ?_).symm
    unfold Subst.underAt
    rw [Ctx.sd_addEntryAt, Ctx.sd_addEntryAt, Ctx.node_addEntryAt, Ctx.node_addEntryAt]
    by_cases hs : r = ⟨Γ.node i, .bnd Γ.sd⟩
    · rw [hs, Subst.set_self, Subst.set_self]
    · rw [Subst.set_ne hs, Subst.set_ne hs, Subst.set_ne (Ctx.ne_newRoot_of_bindAt hr)]
  · rw [Term.subst_eta]
    exact SubE.toTerm_congr (Subst.set_self _ _ _) _ _

/-! ## Hypotheses and their images -/

/-- ⭐**A hypothesis and its image under a substitution**: the formula substituted, at a context
    with the same route. -/
def Hyp.Subst (θ : Subst σ) (x x' : Hyp σ) : Prop :=
  ∃ h : θ.OnC x.1 x'.1, x'.1.past = x.1.past ∧ x'.2 = x.2.subst θ h

theorem Hyp.Subst.mk {θ : V13.Subst σ} {Γ Γ' : Ctx} (h : θ.OnC Γ Γ') (hp : Γ'.past = Γ.past)
    (φ : WFF σ Γ) : Hyp.Subst θ ⟨Γ, φ⟩ ⟨Γ', φ.subst θ h⟩ := ⟨h, hp, rfl⟩

theorem Hyp.Subst.of {θ : V13.Subst σ} {Γ Γ' : Ctx} {φ : WFF σ Γ} {φ' : WFF σ Γ'} (h : θ.OnC Γ Γ')
    (hp : Γ'.past = Γ.past) (e : φ' = φ.subst θ h) : Hyp.Subst θ ⟨Γ, φ⟩ ⟨Γ', φ'⟩ := ⟨h, hp, e⟩

/-- Every hypothesis of a list has an image in another. -/
def Hyps.Subst (θ : Subst σ) (H H' : List (Hyp σ)) : Prop :=
  ∀ x ∈ H, ∃ x' ∈ H', Hyp.Subst θ x x'

namespace Hyps.Subst

variable {θ θ' : V13.Subst σ} {H H' : List (Hyp σ)}

theorem cons {x x' : Hyp σ} (hx : Hyp.Subst θ x x') (h : Hyps.Subst θ H H') :
    Hyps.Subst θ (x :: H) (x' :: H') := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨x', List.mem_cons_self, hx⟩
  · obtain ⟨y', hy', hm⟩ := h y hy
    exact ⟨y', List.mem_cons_of_mem _ hy', hm⟩

/-- ⭐**A hypothesis's image**, in substituted form. -/
theorem get (r : Hyps.Subst θ H H') {Γ : Ctx} {φ : WFF σ Γ} (h : ⟨Γ, φ⟩ ∈ H) :
    ∃ (Γ₁ : Ctx) (hs : θ.OnC Γ Γ₁), Γ₁.past = Γ.past ∧ ⟨Γ₁, φ.subst θ hs⟩ ∈ H' := by
  obtain ⟨⟨Γ₁, χ⟩, hm, hs, hp, he⟩ := r _ h
  dsimp only at hs hp he
  subst he
  exact ⟨Γ₁, hs, hp, hm⟩

/-- Entries of roots outside the tree may change. -/
theorem congr {C : Ctx} (r : Hyps.Subst θ H H') (hH : HypsIn H C)
    (e : ∀ r, C.tree.Typed r → θ.root r = θ'.root r) : Hyps.Subst θ' H H' := fun x hx => by
  obtain ⟨x', hm, hs, hp, he⟩ := r x hx
  have e' : ∀ r, x.1.tree.Typed r → θ.root r = θ'.root r := fun r hr =>
    e r ((hH x hx).tree.typed hr)
  have hs' : θ'.OnC x.1 x'.1 := ⟨hs.view.congr e', hs.past⟩
  exact ⟨x', hm, hs', hp, he.trans (WFF.subst_congr _ _ _ e')⟩

end Hyps.Subst

/-! ## The strong laws under substitution -/

/-- The strong laws in force, on a tree with the same positions. -/
def Cover.sk {L L' : Tree} (h : L.Sk L') {p q : Pos} {T U : VarType} :
    Cover L p q T U → Cover L' p q T U
  | .box hs ha A => .box hs (h.arrow ha) A
  | .dia hs ha A => .dia hs (h.arrow ha) A
  | .liftB hs A => .liftB (hs.imp (fun h' => ⟨h'.1, h'.2.1, h.arrow h'.2.2⟩)
      fun h' => ⟨h'.1, h'.2.1, h.arrow h'.2.2⟩) A
  | .liftD hs A => .liftD (hs.imp (fun h' => ⟨h'.1, h'.2.1, h.arrow h'.2.2⟩)
      fun h' => ⟨h'.1, h'.2.1, h.arrow h'.2.2⟩) A
  | .ext hs e => .ext hs e

theorem Cover.sk_mono {L L' L₁ L₁' : Tree} (S : L.Sk L') (S₁ : L₁.Sk L₁') (h : L.Le L₁)
    (h' : L'.Le L₁') {p q : Pos} {T U : VarType} (c : Cover L p q T U) :
    (c.mono h).sk S₁ = (c.sk S).mono h' := by
  cases c <;> rfl

/-- ⭐**Substitution commutes with the strong laws**, when `o` goes to an address. -/
theorem Cover.says_subst {θ : Subst σ} {Γ Γ' : Ctx} (h : θ.OnC Γ Γ') {p q : Pos} {T U : VarType}
    (c : Cover Γ.tree p q T U) (hq : q = Γ.focus) (hq' : q = Γ'.focus) {o o' : VarSymb}
    (ho : Γ.tree.Ref o T) (ho' : Γ'.tree.Ref o' T) (hp : o.pos = p) (hp' : o'.pos = p)
    (hθ : θ.at o = .ren o') (n : Term σ Γ.toView U) :
    WFF.subst θ h (c.says hq o ho hp n) =
      (c.sk h.view.ok.sk).says hq' o' ho' hp' (Term.subst θ h.view n) := by
  have ef : Γ.focus = Γ'.focus := h.view.focus
  have en : Γ.new = Γ'.new := h.view.new
  have est : ∀ s : Step, θ.at (.step o s) = .ren (.step o' s) := fun s => by
    change (θ.at o).proj s = _
    rw [hθ]
    rfl
  cases c with
  | box hs ha A =>
      simp only [Cover.says, Cover.sk]
      rw [WFF.subst_eqH, Term.subst_eta]
      refine congrArg (fun t => WFF.eqH _ t _) ?_
      exact SubE.toTerm_congr (e' := .ren (.step o' (.box Γ'.focus))) (by rw [est, ef]) _ _
  | dia hs ha A =>
      have ew : (θ.at (.step o (.dia Γ.focus))).wIdx = .step o' (.dia Γ'.focus) := by
        rw [est, ef]
        rfl
      simp only [Cover.says, Cover.sk, WFF.subst]
      refine WFF.optx_congr ew _ _ ?_
      have hy : ∃ X, Γ.Wit (.step o (.dia Γ.focus)) X := ⟨_, View.wit_dia ho (hp ▸ hq ▸ ha)⟩
      rw [WFF.mono_subst _ _ _ ((h.openW _ hy (h.view.wit hy)).mono (Γ'.openW_le_of_eq ew _ _)),
        WFF.subst_eqH, Term.subst_eta, ← Term.subst_mono_both _ _ _ _ (fun _ _ => rfl)]
      exact congrArg (fun t => WFF.eqH _ t _)
        (SubE.toTerm_congr (e' := .ren (.step o' (.dia Γ'.focus))) (by rw [est, ef]) _ _)
  | liftB hs A =>
      simp only [Cover.says, Cover.sk]
      rw [WFF.subst_eqH]
      refine congrArg (fun t => WFF.eqH _ t _) ?_
      simp only [Term.liftB, Term.subst]
      rw [Term.subst_eta]
      exact congrArg _
        (SubE.toTerm_congr (e' := .ren (.step o' (.box Γ'.new))) (by rw [est, en]) _ _)
  | liftD hs A =>
      simp only [Cover.says, Cover.sk]
      rw [WFF.subst_eqH]
      refine congrArg (fun t => WFF.eqH _ t _) ?_
      have ew : (θ.at (.step o (.dia Γ.new))).wIdx = .step o' (.dia Γ'.new) := by
        rw [est, en]
        rfl
      simp only [Term.liftD, Term.subst]
      refine Term.diatm_congr ew _ _ ?_
      rw [Term.subst_eta]
      exact SubE.mono_toTerm _ (e' := .ren (.step o' (.dia Γ'.new))) (by rw [est, en]) _ _
  | ext hs e =>
      have ew : (θ.at (.step o (.dia Γ.new))).wIdx = .step o' (.dia Γ'.new) := by
        rw [est, en]
        rfl
      simp only [Cover.says, Cover.sk, WFF.subst]
      exact congrArg (fun φ => WFF.neg (.box (WFF.neg φ))) (WFF.optx_congr ew _ _ rfl)

/-- ⭐**The strong laws' fact, and its image**: the new root goes to the new root. -/
theorem Cover.fact_subst {θ : Subst σ} {C C' : Ctx} (OC : θ.Ok C.tree C'.tree)
    (hbd : C.bd = C'.bd) {p q : Pos} {T U : VarType} (hp : C.tree.Has p)
    (c : Cover (C.lone p hp).tree p q T U) (hq : C.tree.Has q)
    (n : Term σ ((C.lone p hp).toView.at q hq) U) :
    Hyp.Subst (θ.set (C.lone p hp).toView.newRoot
        (.ren (.root (C'.lone p (OC.sk.has p hp)).toView.newRoot)))
      (c.fact hq n) (Cover.fact (Γ := C'.lone p (OC.sk.has p hp)) (c.sk OC.sk) (OC.sk.has q hq)
        (Term.subst θ (V := (C.lone p hp).toView.at q hq)
          (W := (C'.lone p (OC.sk.has p hp)).toView.at q (OC.sk.has q hq)) ⟨rfl, hbd, OC⟩ n)) := by
  have O := Subst.Ok.addEntry (V := (C.lone p hp).toView)
    (V' := (C'.lone p (OC.sk.has p hp)).toView) OC rfl T
  have hq₁ := (((C.lone p hp).le_addEntry (.decl T)).view.tree).sk.has q hq
  have hq₂ := (((C'.lone p (OC.sk.has p hp)).le_addEntry (.decl T)).view.tree).sk.has q
    (OC.sk.has q hq)
  have H₁ : (θ.set (C.lone p hp).toView.newRoot
      (.ren (.root (C'.lone p (OC.sk.has p hp)).toView.newRoot))).OnC
      (((C.lone p hp).addEntry (.decl T)).lone q hq₁)
      (((C'.lone p (OC.sk.has p hp)).addEntry (.decl T)).lone q hq₂) :=
    ⟨⟨rfl, hbd, O⟩, List.prefix_refl _⟩
  refine ⟨H₁, rfl, ?_⟩
  simp only [Cover.fact]
  rw [Cover.says_subst H₁ (o := .root (C.lone p hp).toView.newRoot)
    (o' := .root (C'.lone p (OC.sk.has p hp)).toView.newRoot) _ rfl rfl _
    ((C'.lone p (OC.sk.has p hp)).toView.ty_newRoot T).2 rfl rfl (Subst.set_self _ _ _)]
  refine Cover.says_congr (Cover.sk_mono _ _ _ _ c).symm rfl rfl _ _ _ _ ?_
  refine (Term.subst_mono_both _ _ _ _ (fun r hr => ?_) n)
  exact (Subst.set_ne fun e => (C.lone p hp).toView.not_typed_newRoot (by rw [← e]; exact hr)).symm

/-- An opened witness's image is opened. -/
theorem Subst.Ok.opened_wIdx {θ : Subst σ} {L L' : Tree} (h : θ.Ok L L') {y : VarSymb}
    (hy : L.Opened y) : L'.Opened (θ.at y).wIdx := by
  obtain ⟨X, hX, hf⟩ := h.opened y hy
  have hw := h.fitsW hX
  generalize θ.at y = e at hf hw
  cases e with
  | ren z =>
      obtain ⟨-, hr⟩ := hf
      obtain ⟨-, hz⟩ := hw
      change L'.Opened z
      match z, hr, hz with
      | .root _, .inl hd, hw' => exact absurd (hd.symm.trans hw') (by simp)
      | .root _, .inr ⟨_, ho⟩, _ => exact ho
      | .step _ (.dia _), hr, _ => exact hr.2.2
  | body z _ _ _ _ _ => exact hf.2.2.2.2
  | tm _ _ _ _ _ => exact hw.elim
  | hide => exact hw.elim

/-! ## A substitution that leaves a formula alone -/

theorem Rel.subst_mono_id {θ : Subst σ} {V₀ V W : View} (h₁ : V₀.Le V) (h₂ : V₀.Le W)
    (h : θ.On V W) (hid : θ.IdOn (fun p => p) V₀.tree) :
    {n : ℕ} → (r : Rel σ V₀ n) → Rel.subst θ h (Rel.mono h₁ r) = Rel.mono h₂ r
  | _, .R _ => rfl
  | _, .eval r t => by
      simp only [Rel.mono, Rel.subst, Rel.subst_mono_id h₁ h₂ h hid r,
        Term.subst_mono_id h₁ h₂ h hid t]

/-- Leaving roots alone passes under a binder. -/
theorem Subst.IdOn.under {θ : Subst σ} {Γ Δ : Ctx} (hid : θ.IdOn (fun p => p) Γ.tree)
    (hL : Γ.Le Δ) (T : VarType) : (θ.under Γ Δ).IdOn (fun p => p) (Γ.bind T).tree := fun r hr => by
  change (θ.under Γ Δ).root r = .ren (.root r)
  unfold Subst.under
  by_cases hs : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · rw [hs, Subst.set_self, ← hL.view.focus, ← hL.sd]
  · rw [Subst.set_ne hs]
    exact hid r (Ctx.typed_bind hr hs)

theorem Subst.IdOn.underAt {θ : Subst σ} {Γ Δ : Ctx} (hid : θ.IdOn (fun p => p) Γ.tree)
    (hL : Γ.Le Δ) {i : ℕ} (hi : i ≤ Γ.past.length) (T : VarType) :
    (θ.underAt Γ Δ i).IdOn (fun p => p) (Γ.bindAt i T).tree := fun r hr => by
  change (θ.underAt Γ Δ i).root r = .ren (.root r)
  unfold Subst.underAt
  by_cases hs : r = ⟨Γ.node i, .bnd Γ.sd⟩
  · rw [hs, Subst.set_self, ← hL.node hi, ← hL.sd]
  · rw [Subst.set_ne hs]
    exact hid r (Ctx.typed_bindAt hr hs)

/-- ⭐**A substitution that leaves a formula's roots alone leaves the formula alone.** -/
theorem WFF.subst_idOn {Γ : Ctx} (φ : WFF σ Γ) : ∀ {θ : Subst σ} {Δ : Ctx} (h : θ.OnC Γ Δ)
    (hL : Γ.Le Δ), θ.IdOn (fun p => p) Γ.tree → WFF.subst θ h φ = φ.mono hL := by
  induction φ with
  | atom r =>
      intro θ Δ h hL hid
      have := Rel.subst_mono_id (.refl _) hL.view h.view hid r
      rw [Rel.mono_self] at this
      simp only [WFF.subst, WFF.mono, this]
  | eq s t =>
      intro θ Δ h hL hid
      have e₁ := Term.subst_mono_id (.refl _) hL.view h.view hid s
      have e₂ := Term.subst_mono_id (.refl _) hL.view h.view hid t
      rw [Term.mono_self] at e₁ e₂
      simp only [WFF.subst, WFF.mono, e₁, e₂]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ =>
      intro θ Δ h hL hid
      simp only [WFF.subst, WFF.mono, i₁ h hL hid, i₂ h hL hid]
  | or φ ψ i₁ i₂ =>
      intro θ Δ h hL hid
      simp only [WFF.subst, WFF.mono, i₁ h hL hid, i₂ h hL hid]
  | imp φ ψ i₁ i₂ =>
      intro θ Δ h hL hid
      simp only [WFF.subst, WFF.mono, i₁ h hL hid, i₂ h hL hid]
  | allAt i hi T φ ih =>
      intro θ Δ h hL hid
      simp only [WFF.subst, WFF.mono]
      exact congrArg _ (ih _ (hL.bindAt hi T) (hid.underAt hL hi T))
  | exAt i hi T φ ih =>
      intro θ Δ h hL hid
      simp only [WFF.subst, WFF.mono]
      exact congrArg _ (ih _ (hL.bindAt hi T) (hid.underAt hL hi T))
  | box φ ih =>
      intro θ Δ h hL hid
      simp only [WFF.subst, WFF.mono]
      exact congrArg _ (ih _ hL.push fun r hr => hid r (View.typed_push (f := false) hr))
  | optx y hy φ ih =>
      intro θ Δ h hL hid
      have hw : (θ.at y).wIdx = y := by
        have := hid.at (v := y) (hy.elim fun _ h => h.2.typed)
        rw [VarSymb.move_self] at this
        rw [this]
        rfl
      have hy₁ := h.view.wit hy
      have hy₂ : ∃ X, Δ.Wit y X := hy.imp fun _ => hL.view.wit
      simp only [WFF.subst, WFF.mono]
      refine WFF.optx_congr hw _ _ ?_
      rw [ih _ ((hL.openW y hy hy₂).trans (Δ.openW_le_of_eq hw.symm _ _)) (hid.openW y hy),
        WFF.mono_mono]
  | up hh φ ih =>
      intro θ Δ h hL hid
      simp only [WFF.subst, WFF.mono]
      exact congrArg _ (ih _ (hL.down hh _) hid)

/-- A substitution that leaves a hypothesis's roots alone has it for its image. -/
theorem Hyp.Subst.self {θ : V13.Subst σ} (x : Hyp σ)
    (hid : ∀ r, x.1.tree.Typed r → θ.root r = .ren (.root r)) : Hyp.Subst θ x x := by
  have hok : θ.Ok x.1.tree x.1.tree :=
    (Subst.Ok.id x.1.good (.refl _)).congr fun r hr => (hid r hr).symm
  have h : θ.OnC x.1 x.1 := ⟨⟨rfl, rfl, hok⟩, List.prefix_refl _⟩
  refine ⟨h, rfl, ?_⟩
  rw [WFF.subst_idOn x.2 h (.refl _) fun r hr => hid r hr, WFF.mono_self]

/-- A binder's body, substituted and read on the tree, is the reading substituted. -/
theorem WFF.subst_bind_on {θ : V13.Subst σ} {C C' Γ Γ₁ : Ctx} (OC : θ.Ok C.tree C'.tree)
    (hbd : C.bd = C'.bd) (h : θ.OnC Γ Γ₁) (hx : Γ.In C) (hx₁ : Γ₁.In C') {T : VarType}
    (φ : WFF σ (Γ.bind T)) :
    (φ.subst (θ.under Γ Γ₁) (h.bind T)).move ((Ctx.inc_on hx₁).moves.bind T) =
      (φ.move ((Ctx.inc_on hx).moves.bind T)).subst (θ.under (Γ.on C hx) (Γ₁.on C' hx₁))
        ((Subst.OnC.on OC hbd h hx hx₁).bind T) := by
  have eu : θ.under (Γ.on C hx) (Γ₁.on C' hx₁) = θ.under Γ Γ₁ := by
    unfold Subst.under
    rw [show (Γ.on C hx).sd = Γ.sd from hx.sd.symm,
      show (Γ₁.on C' hx₁).sd = Γ₁.sd from hx₁.sd.symm]
    rfl
  have hb : (θ.under Γ Γ₁).OnC ((Γ.on C hx).bind T) ((Γ₁.on C' hx₁).bind T) :=
    eu ▸ (Subst.OnC.on OC hbd h hx hx₁).bind T
  rw [WFF.subst_move_fix φ (h.bind T) hb _ _ (fun _ _ => rfl) _
    (fun r hr => (h.bind T).view.ok.rootIn hr) (fun _ _ => rfl) fun _ _ => rfl]
  exact WFF.subst_congr _ _ _ fun r _ => by rw [eu]

theorem WFF.subst_bindAt_on {θ : V13.Subst σ} {C C' Γ Γ₁ : Ctx} (OC : θ.Ok C.tree C'.tree)
    (hbd : C.bd = C'.bd) (h : θ.OnC Γ Γ₁) (hx : Γ.In C) (hx₁ : Γ₁.In C') {i : ℕ}
    (hi : i ≤ Γ.past.length) {T : VarType} (φ : WFF σ (Γ.bindAt i T)) :
    (φ.subst (θ.underAt Γ Γ₁ i) (h.bindAt hi T)).move
        ((Ctx.inc_on hx₁).moves.bindAt (hi.trans h.past.length_le) T) =
      (φ.move ((Ctx.inc_on hx).moves.bindAt hi T)).subst
        (θ.underAt (Γ.on C hx) (Γ₁.on C' hx₁) i)
        ((Subst.OnC.on OC hbd h hx hx₁).bindAt hi T) := by
  have eu : θ.underAt (Γ.on C hx) (Γ₁.on C' hx₁) i = θ.underAt Γ Γ₁ i := by
    unfold Subst.underAt
    rw [show (Γ.on C hx).sd = Γ.sd from hx.sd.symm,
      show (Γ₁.on C' hx₁).sd = Γ₁.sd from hx₁.sd.symm]
    rfl
  have hb : (θ.underAt Γ Γ₁ i).OnC ((Γ.on C hx).bindAt i T) ((Γ₁.on C' hx₁).bindAt i T) :=
    eu ▸ (Subst.OnC.on OC hbd h hx hx₁).bindAt hi T
  rw [WFF.subst_move_fix φ (h.bindAt hi T) hb _ _ (fun _ _ => rfl) _
    (fun r hr => (h.bindAt hi T).view.ok.rootIn hr) (fun _ _ => rfl) fun _ _ => rfl]
  exact WFF.subst_congr _ _ _ fun r _ => by rw [eu]

/-- A hypothesis's image under a substitution, read on the trees. -/
def Hyp.SubstR (θ : V13.Subst σ) (C C' : Ctx) (x x' : Hyp σ) : Prop :=
  ∃ (hx : x.1.In C) (hx' : x'.1.In C') (H : θ.OnC (x.1.on C hx) (x'.1.on C' hx')),
    x'.1.past = x.1.past ∧ x'.2.wk (Ctx.inc_on hx') = (x.2.wk (Ctx.inc_on hx)).subst θ H

theorem Hyp.Subst.toR {θ : V13.Subst σ} {C C' : Ctx} (OC : θ.Ok C.tree C'.tree)
    (hbd : C.bd = C'.bd) {x x' : Hyp σ} (r : Hyp.Subst θ x x') (hx : x.1.In C)
    (hx' : x'.1.In C') : Hyp.SubstR θ C C' x x' := by
  obtain ⟨h, hp, e⟩ := r
  refine ⟨hx, hx', Subst.OnC.on OC hbd h hx hx', hp, ?_⟩
  rw [e]
  exact WFF.subst_wk _ h _ _ _

/-- ⭐**Route extension, under a substitution.** -/
theorem Hyp.Ext.subst {θ : V13.Subst σ} {C C' : Ctx} {x y x' y' : Hyp σ} (E : Hyp.Ext C x y)
    (rx : Hyp.SubstR θ C C' x x') (ry : Hyp.SubstR θ C C' y y') : Hyp.Ext C' x' y' := by
  obtain ⟨hx, hx', Hx, hpx, ex⟩ := rx
  obtain ⟨hy, hy', Hy, hpy, ey⟩ := ry
  have inc' : (x'.1.on C' hx').Inc (y'.1.on C' hy') := ⟨⟨.refl _, by
      change x'.1.focus = y'.1.focus
      have a : x.1.focus = x'.1.focus := Hx.view.focus
      have b : y.1.focus = y'.1.focus := Hy.view.focus
      rw [← a, ← b]
      exact E.inc.view.focus⟩, rfl, by
    change x'.1.past <+: y'.1.past
    rw [hpx, hpy]
    exact E.inc.past⟩
  refine ⟨hx', hy', inc', ?_⟩
  rw [ex, WFF.subst_wk _ Hx Hy E.inc inc', E.eq, ← ey]

/-- The image of a hypothesis's reading, on the target tree. -/
def Hyp.imgS {θ : V13.Subst σ} {C C' : Ctx} (OC : θ.Ok C.tree C'.tree) (hbd : C.bd = C'.bd)
    (z : Hyp σ) (hz : z.1.In C) : Hyp σ :=
  ⟨z.1.onSk C' (hz.tree.sk.trans OC.sk),
    (z.2.wk (Ctx.inc_on hz)).subst θ (Subst.OnC.onSk OC hbd hz)⟩

theorem Hyp.imgS_R {θ : V13.Subst σ} {C C' : Ctx} (OC : θ.Ok C.tree C'.tree) (hbd : C.bd = C'.bd)
    (z : Hyp σ) (hz : z.1.In C) : Hyp.SubstR θ C C' z (Hyp.imgS OC hbd z hz) :=
  ⟨hz, Ctx.onSk_in _ _ (hz.tree.sk.trans OC.sk), Subst.OnC.onSk OC hbd hz, rfl,
    WFF.wk_self (Ctx.inc_on (Ctx.onSk_in z.1 C' (hz.tree.sk.trans OC.sk))) _⟩

/-- ⭐**Equivalence, under a substitution.** -/
def Hyp.Equiv.subst {θ : V13.Subst σ} {C C' : Ctx} (OC : θ.Ok C.tree C'.tree)
    (hbd : C.bd = C'.bd) : {x y : Hyp σ} → Hyp.Equiv C x y → {x' y' : Hyp σ} →
      Hyp.SubstR θ C C' x x' → Hyp.SubstR θ C C' y y' → Hyp.Equiv C' x' y'
  | _, _, .ext E, _, _, rx, ry => .ext (E.subst rx ry)
  | _, _, .symm e, _, _, rx, ry => .symm (Hyp.Equiv.subst OC hbd e ry rx)
  | _, _, .trans e₁ e₂, _, _, rx, ry =>
      have hz := (Hyp.Equiv.ends e₁).2
      .trans (Hyp.Equiv.subst OC hbd e₁ rx (Hyp.imgS_R OC hbd _ hz))
        (Hyp.Equiv.subst OC hbd e₂ (Hyp.imgS_R OC hbd _ hz) ry)

theorem WFF.IsAtom.subst {θ : V13.Subst σ} {Γ Δ : Ctx} (h : θ.OnC Γ Δ) {φ : WFF σ Γ}
    (hφ : φ.IsAtom) : (φ.subst θ h).IsAtom := by
  cases φ <;> first | exact hφ.elim | trivial

/-! ## Derivations under substitution -/

namespace Der

/-- ⭐⭐**Derivations carry along substitutions**: a substitution from the sequent's tree to one with
    the same positions, and images of the hypotheses, give a derivation of the image sequent.  The
    substitution grows with the derivation: each new root goes to the target's new root. -/
theorem substH {k : Bool} : ∀ {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der σ k C Δ Θ),
    ∀ {C' : Ctx} {θ : V13.Subst σ}, θ.Ok C.tree C'.tree → C.bd = C'.bd → C.sd = C'.sd →
    ∀ {Δ' Θ' : List (Hyp σ)}, HypsIn Δ C → HypsIn Θ C → HypsIn Δ' C' → HypsIn Θ' C' →
    Hyps.Subst θ Δ Δ' → Hyps.Subst θ Θ Θ' → ∃ d' : Der σ k C' Δ' Θ', d'.height ≤ d.height
  | C, Δ, Θ, .ax hat hl hr e, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hm₁, r₁⟩ := rΔ _ hl
      obtain ⟨y', hm₂, r₂⟩ := rΘ _ hr
      have hat' : x'.2.IsAtom := by obtain ⟨H, -, e⟩ := r₁; rw [e]; exact hat.subst H
      exact ⟨.ax hat' hm₁ hm₂ (e.subst OC hbd (r₁.toR OC hbd (hΔ _ hl) (hΔ' _ hm₁))
        (r₂.toR OC hbd (hΘ _ hr) (hΘ' _ hm₂))), by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .botL hl, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h, -, hm⟩ := rΔ.get hl
      exact ⟨.botL hm, by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .topR hr, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h, -, hm⟩ := rΘ.get hr
      exact ⟨.topR hm, by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .andL (Γ := Γ) (φ := φ) (ψ := ψ) hh d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ, rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΔ.get hh
      have hx : Γ.In C := hΔ _ hh
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      obtain ⟨d', hd'⟩ := substH d OC hbd hsd (HypsIn.cons hx (HypsIn.cons hx hΔ)) hΘ
        (HypsIn.cons hx₁ (HypsIn.cons hx₁ hΔ')) hΘ' ((rΔ.cons (.mk h hp ψ)).cons (.mk h hp φ)) rΘ
      exact ⟨.andL hm d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .andR (Γ := Γ) (φ := φ) (ψ := ψ) hh d₁ d₂, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΘ.get hh
      have hx : Γ.In C := hΘ _ hh
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      obtain ⟨d₁', hd₁'⟩ := substH d₁ OC hbd hsd hΔ (HypsIn.cons hx hΘ) hΔ' (HypsIn.cons hx₁ hΘ') rΔ
        (rΘ.cons (.mk h hp φ))
      obtain ⟨d₂', hd₂'⟩ := substH d₂ OC hbd hsd hΔ (HypsIn.cons hx hΘ) hΔ' (HypsIn.cons hx₁ hΘ') rΔ
        (rΘ.cons (.mk h hp ψ))
      exact ⟨.andR hm d₁' d₂', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .orL (Γ := Γ) (φ := φ) (ψ := ψ) hh d₁ d₂, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΔ.get hh
      have hx : Γ.In C := hΔ _ hh
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      obtain ⟨d₁', hd₁'⟩ := substH d₁ OC hbd hsd (HypsIn.cons hx hΔ) hΘ (HypsIn.cons hx₁ hΔ') hΘ'
        (rΔ.cons (.mk h hp φ)) rΘ
      obtain ⟨d₂', hd₂'⟩ := substH d₂ OC hbd hsd (HypsIn.cons hx hΔ) hΘ (HypsIn.cons hx₁ hΔ') hΘ'
        (rΔ.cons (.mk h hp ψ)) rΘ
      exact ⟨.orL hm d₁' d₂', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .orR (Γ := Γ) (φ := φ) (ψ := ψ) hh d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ, rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΘ.get hh
      have hx : Γ.In C := hΘ _ hh
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      obtain ⟨d', hd'⟩ := substH d OC hbd hsd hΔ (HypsIn.cons hx (HypsIn.cons hx hΘ)) hΔ'
        (HypsIn.cons hx₁ (HypsIn.cons hx₁ hΘ')) rΔ ((rΘ.cons (.mk h hp ψ)).cons (.mk h hp φ))
      exact ⟨.orR hm d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .impL (Γ := Γ) (φ := φ) (ψ := ψ) hh d₁ d₂, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΔ.get hh
      have hx : Γ.In C := hΔ _ hh
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      obtain ⟨d₁', hd₁'⟩ := substH d₁ OC hbd hsd hΔ (HypsIn.cons hx hΘ) hΔ' (HypsIn.cons hx₁ hΘ') rΔ
        (rΘ.cons (.mk h hp φ))
      obtain ⟨d₂', hd₂'⟩ := substH d₂ OC hbd hsd (HypsIn.cons hx hΔ) hΘ (HypsIn.cons hx₁ hΔ') hΘ'
        (rΔ.cons (.mk h hp ψ)) rΘ
      exact ⟨.impL hm d₁' d₂', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .impR (Γ := Γ) (φ := φ) (ψ := ψ) hh d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ, rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΘ.get hh
      have hx : Γ.In C := hΘ _ hh
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      obtain ⟨d', hd'⟩ := substH d OC hbd hsd (HypsIn.cons hx hΔ) (HypsIn.cons hx hΘ)
        (HypsIn.cons hx₁ hΔ') (HypsIn.cons hx₁ hΘ') (rΔ.cons (.mk h hp φ)) (rΘ.cons (.mk h hp ψ))
      exact ⟨.impR hm d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .allL (Γ := Γ) (i := i) (hi := hi) (T := T) (φ := φ) hh hx t d, C', θ, OC, hbd,
      hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΔ.get hh
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      have Hon := Subst.OnC.on OC hbd h hx hx₁
      obtain ⟨d', hd'⟩ := substH d OC hbd hsd (HypsIn.cons (Proof.on_in Γ hx) hΔ) hΘ
        (HypsIn.cons (Proof.on_in Γ₁ hx₁) hΔ') hΘ'
        (rΔ.cons (.of (φ' := ((φ.subst (θ.underAt Γ Γ₁ i) (h.bindAt hi T)).move
            ((Ctx.inc_on hx₁).moves.bindAt (hi.trans h.past.length_le) T)).instAt
              (t.subst θ (Hon.atNode hi))) Hon hp (by
          rw [WFF.subst_instAt' Hon hi, WFF.subst_bindAt_on OC hbd h hx hx₁ hi]))) rΘ
      exact ⟨.allL hm hx₁ (t.subst θ (Hon.atNode hi)) d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .exR (Γ := Γ) (i := i) (hi := hi) (T := T) (φ := φ) hh hx t d, C', θ, OC, hbd,
      hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΘ.get hh
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      have Hon := Subst.OnC.on OC hbd h hx hx₁
      obtain ⟨d', hd'⟩ := substH d OC hbd hsd hΔ (HypsIn.cons (Proof.on_in Γ hx) hΘ) hΔ'
        (HypsIn.cons (Proof.on_in Γ₁ hx₁) hΘ') rΔ
        (rΘ.cons (.of (φ' := ((φ.subst (θ.underAt Γ Γ₁ i) (h.bindAt hi T)).move
            ((Ctx.inc_on hx₁).moves.bindAt (hi.trans h.past.length_le) T)).instAt
              (t.subst θ (Hon.atNode hi))) Hon hp (by
          rw [WFF.subst_instAt' Hon hi, WFF.subst_bindAt_on OC hbd h hx hx₁ hi])))
      exact ⟨.exR hm hx₁ (t.subst θ (Hon.atNode hi)) d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .allR (Γ := Γ) (i := i) (hi := hi) (T := T) (φ := φ) hh hx d, C', θ, OC, hbd,
      hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΘ.get hh
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      have Hon := Subst.OnC.on OC hbd h hx hx₁
      have O₁ := Subst.Ok.addEntry
        (V := (Γ.on C hx).toView.at ((Γ.on C hx).node i) ((Γ.on C hx).has_node i))
        (V' := (Γ₁.on C' hx₁).toView.at ((Γ₁.on C' hx₁).node i) ((Γ₁.on C' hx₁).has_node i)) OC
        (Hon.node hi) T
      have H₁ : (θ.set ((Γ.on C hx).toView.at ((Γ.on C hx).node i)
            ((Γ.on C hx).has_node i)).newRoot
          (.ren (.root ((Γ₁.on C' hx₁).toView.at ((Γ₁.on C' hx₁).node i)
            ((Γ₁.on C' hx₁).has_node i)).newRoot))).OnC
          ((Γ.on C hx).addEntryAt i (.decl T)) ((Γ₁.on C' hx₁).addEntryAt i (.decl T)) :=
        ⟨⟨h.view.focus, hbd, O₁⟩, h.past⟩
      have hC : C.In ((Γ.on C hx).addEntryAt i (.decl T)) :=
        ⟨((Γ.on C hx).le_addEntryAt i _).view.tree, ((Γ.on C hx).le_addEntryAt i _).sd⟩
      have hC' : C'.In ((Γ₁.on C' hx₁).addEntryAt i (.decl T)) :=
        ⟨((Γ₁.on C' hx₁).le_addEntryAt i _).view.tree, ((Γ₁.on C' hx₁).le_addEntryAt i _).sd⟩
      have en : ∀ r, C.tree.Typed r → θ.root r = (θ.set ((Γ.on C hx).toView.at
          ((Γ.on C hx).node i) ((Γ.on C hx).has_node i)).newRoot
          (.ren (.root ((Γ₁.on C' hx₁).toView.at ((Γ₁.on C' hx₁).node i)
            ((Γ₁.on C' hx₁).has_node i)).newRoot))).root r := fun r hr =>
        (Subst.set_ne fun e => ((Γ.on C hx).toView.at ((Γ.on C hx).node i)
          ((Γ.on C hx).has_node i)).not_typed_newRoot (by rw [← e]; exact hr)).symm
      have key : ((φ.subst (θ.underAt Γ Γ₁ i) (h.bindAt hi T)).move
          ((Ctx.inc_on hx₁).moves.bindAt (hi.trans h.past.length_le) T)).instFreshAt =
          ((φ.move ((Ctx.inc_on hx).moves.bindAt hi T)).instFreshAt).subst _ H₁ := by
        rw [WFF.subst_instFreshAt Hon hi _ H₁]
        congr 1
        exact WFF.subst_bindAt_on OC hbd h hx hx₁ hi φ
      obtain ⟨d', hd'⟩ := substH (C' := (Γ₁.on C' hx₁).addEntryAt i (.decl T)) d H₁.view.ok hbd
        (by rw [Ctx.sd_addEntryAt, Ctx.sd_addEntryAt]; exact hsd)
        (HypsIn.mono hΔ hC) (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC))
        (HypsIn.mono hΔ' hC') (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ' hC'))
        (rΔ.congr hΔ en) (Hyps.Subst.cons (.of H₁ hp key) (rΘ.congr hΘ en))
      exact ⟨.allR hm hx₁ d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .exL (Γ := Γ) (i := i) (hi := hi) (T := T) (φ := φ) hh hx d, C', θ, OC, hbd,
      hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΔ.get hh
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      have Hon := Subst.OnC.on OC hbd h hx hx₁
      have O₁ := Subst.Ok.addEntry
        (V := (Γ.on C hx).toView.at ((Γ.on C hx).node i) ((Γ.on C hx).has_node i))
        (V' := (Γ₁.on C' hx₁).toView.at ((Γ₁.on C' hx₁).node i) ((Γ₁.on C' hx₁).has_node i)) OC
        (Hon.node hi) T
      have H₁ : (θ.set ((Γ.on C hx).toView.at ((Γ.on C hx).node i)
            ((Γ.on C hx).has_node i)).newRoot
          (.ren (.root ((Γ₁.on C' hx₁).toView.at ((Γ₁.on C' hx₁).node i)
            ((Γ₁.on C' hx₁).has_node i)).newRoot))).OnC
          ((Γ.on C hx).addEntryAt i (.decl T)) ((Γ₁.on C' hx₁).addEntryAt i (.decl T)) :=
        ⟨⟨h.view.focus, hbd, O₁⟩, h.past⟩
      have hC : C.In ((Γ.on C hx).addEntryAt i (.decl T)) :=
        ⟨((Γ.on C hx).le_addEntryAt i _).view.tree, ((Γ.on C hx).le_addEntryAt i _).sd⟩
      have hC' : C'.In ((Γ₁.on C' hx₁).addEntryAt i (.decl T)) :=
        ⟨((Γ₁.on C' hx₁).le_addEntryAt i _).view.tree, ((Γ₁.on C' hx₁).le_addEntryAt i _).sd⟩
      have en : ∀ r, C.tree.Typed r → θ.root r = (θ.set ((Γ.on C hx).toView.at
          ((Γ.on C hx).node i) ((Γ.on C hx).has_node i)).newRoot
          (.ren (.root ((Γ₁.on C' hx₁).toView.at ((Γ₁.on C' hx₁).node i)
            ((Γ₁.on C' hx₁).has_node i)).newRoot))).root r := fun r hr =>
        (Subst.set_ne fun e => ((Γ.on C hx).toView.at ((Γ.on C hx).node i)
          ((Γ.on C hx).has_node i)).not_typed_newRoot (by rw [← e]; exact hr)).symm
      have key : ((φ.subst (θ.underAt Γ Γ₁ i) (h.bindAt hi T)).move
          ((Ctx.inc_on hx₁).moves.bindAt (hi.trans h.past.length_le) T)).instFreshAt =
          ((φ.move ((Ctx.inc_on hx).moves.bindAt hi T)).instFreshAt).subst _ H₁ := by
        rw [WFF.subst_instFreshAt Hon hi _ H₁]
        congr 1
        exact WFF.subst_bindAt_on OC hbd h hx hx₁ hi φ
      obtain ⟨d', hd'⟩ := substH (C' := (Γ₁.on C' hx₁).addEntryAt i (.decl T)) d H₁.view.ok hbd
        (by rw [Ctx.sd_addEntryAt, Ctx.sd_addEntryAt]; exact hsd)
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ' hC')) (HypsIn.mono hΘ' hC')
        (Hyps.Subst.cons (.of H₁ hp key) (rΔ.congr hΔ en)) (rΘ.congr hΘ en)
      exact ⟨.exL hm hx₁ d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .refl (Γ := Γ) hx t d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      have HS := Subst.OnC.onSk (θ := θ) OC hbd hx
      have hI := Ctx.onSk_in Γ C' (hx.tree.sk.trans OC.sk)
      obtain ⟨d', hd'⟩ := substH d OC hbd hsd (HypsIn.cons (Proof.on_in Γ hx) hΔ) hΘ
        (HypsIn.cons (Proof.on_in _ hI) hΔ') hΘ' (rΔ.cons (.mk HS rfl (.eq t t))) rΘ
      exact ⟨.refl hI (t.subst θ HS.view) d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, @Der.repl _ _ _ _ Γ _ _ hx φ hφ s t e a he ha ee ea d, C', θ, OC, hbd, hsd, Δ', Θ',
      hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨e', he', re⟩ := rΔ _ he
      obtain ⟨a', ha', ra⟩ := rΔ _ ha
      have HS := Subst.OnC.onSk (θ := θ) OC hbd hx
      have hI := Ctx.onSk_in Γ C' (hx.tree.sk.trans OC.sk)
      have ho := Proof.on_in Γ hx
      obtain ⟨d', hd'⟩ := substH d OC hbd hsd (HypsIn.cons ho hΔ) hΘ
        (HypsIn.cons (Proof.on_in _ hI) hΔ') hΘ'
        (rΔ.cons (.of HS rfl (WFF.subst_inst' HS φ t).symm)) rΘ
      exact ⟨.repl hI (hφ.subst _) (s.subst θ HS.view) (t.subst θ HS.view) he' ha'
        (ee.subst OC hbd (re.toR OC hbd (hΔ _ he) (hΔ' _ he'))
          ⟨ho, Proof.on_in _ hI, HS, rfl, (WFF.wk_self _ _).trans (by rw [WFF.wk_self]; rfl)⟩)
        (ea.subst OC hbd (ra.toR OC hbd (hΔ _ ha) (hΔ' _ ha'))
          ⟨ho, Proof.on_in _ hI, HS, rfl, (WFF.wk_self _ _).trans (by
            rw [WFF.wk_self, WFF.subst_inst' HS φ s])⟩) d',
        by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .boxR (Γ := Γ) (φ := φ) hh hx d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ,
      rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΘ.get hh
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      have Hon := Subst.OnC.on OC hbd h hx hx₁
      have Hp := Hon.push
      have hC : C.In (Γ.on C hx).push := ⟨(Γ.on C hx).toView.tree_push false, rfl⟩
      have hC' : C'.In (Γ₁.on C' hx₁).push := ⟨(Γ₁.on C' hx₁).toView.tree_push false, rfl⟩
      have key : (φ.subst θ h.push).move ((Ctx.inc_on hx₁).moves.push) =
          (φ.move ((Ctx.inc_on hx).moves.push)).subst θ Hp :=
        WFF.subst_move_fix φ h.push Hp _ _ (fun _ _ => by rw [h.view.new, Hon.view.new]) Γ₁.tree
          (fun r hr => h.view.ok.rootIn (View.typed_push hr)) (fun q hq => upd_ne (Γ₁.ne_new hq))
          fun r hr => upd_ne (View.typed_push_ne hr).2
      obtain ⟨d', hd'⟩ := substH (C' := (Γ₁.on C' hx₁).push) d Hp.view.ok (congrArg (· + 1) hbd) hsd
        (HypsIn.mono hΔ hC)
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC)) (HypsIn.mono hΔ' hC')
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ' hC')) rΔ
        (Hyps.Subst.cons (.of Hp (by
          change Γ₁.focus :: Γ₁.past = Γ.focus :: Γ.past
          rw [hp, ← h.view.focus]) key) rΘ)
      exact ⟨.boxR hm hx₁ d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .boxL (Γ := Γ) (φ := φ) (l := l) hh hx ha d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ,
      hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΔ.get hh
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      have ha' : C'.tree.Arrow Γ₁.focus l := by rw [← h.view.focus]; exact OC.sk.arrow ha
      have G : θ.OnC ((Γ.on C hx).go l ha) ((Γ₁.on C' hx₁).go l ha') :=
        ⟨⟨rfl, hbd, OC⟩, by
          change Γ.focus :: Γ.past <+: Γ₁.focus :: Γ₁.past
          rw [hp, ← h.view.focus]⟩
      have key : (φ.subst θ h.push).goto (Ctx.inc_on hx₁) ha' (C'.thawed _ ha'.has.2) =
          (φ.goto (Ctx.inc_on hx) ha (C.thawed _ ha.has.2)).subst θ G := by
        unfold WFF.goto
        exact WFF.subst_move_fix φ h.push G _ _ (fun _ _ => by rw [h.view.new]) Γ₁.tree
          (fun r hr => h.view.ok.rootIn (View.typed_push hr)) (fun q hq => upd_ne (Γ₁.ne_new hq))
          fun r hr => upd_ne (View.typed_push_ne hr).2
      obtain ⟨d', hd'⟩ := substH d OC hbd hsd (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ hΔ) hΘ
        (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ hΔ') hΘ'
        (rΔ.cons (.of G (by
          change Γ₁.focus :: Γ₁.past = Γ.focus :: Γ.past
          rw [hp, ← h.view.focus]) key)) rΘ
      exact ⟨.boxL hm hx₁ ha' d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, @Der.upL _ _ _ _ Γ _ _ hh φ hm₀ d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ,
      rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΔ.get hm₀
      have hx : Γ.In C := hΔ _ hm₀
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      have hh₁ : Γ₁.past ≠ [] := by rw [hp]; exact hh
      obtain ⟨d', hd'⟩ := substH d OC hbd hsd (HypsIn.cons ⟨hx.tree, hx.sd⟩ hΔ) hΘ
        (HypsIn.cons ⟨hx₁.tree, hx₁.sd⟩ hΔ') hΘ'
        (rΔ.cons (.of (φ' := φ.subst θ (h.down hh hh₁)) (h.down hh hh₁)
          (by change Γ₁.past.tail = Γ.past.tail; rw [hp]) rfl)) rΘ
      exact ⟨.upL hh₁ hm d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, @Der.upR _ _ _ _ Γ _ _ hh φ hm₀ d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ,
      rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΘ.get hm₀
      have hx : Γ.In C := hΘ _ hm₀
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      have hh₁ : Γ₁.past ≠ [] := by rw [hp]; exact hh
      obtain ⟨d', hd'⟩ := substH d OC hbd hsd hΔ (HypsIn.cons ⟨hx.tree, hx.sd⟩ hΘ) hΔ'
        (HypsIn.cons ⟨hx₁.tree, hx₁.sd⟩ hΘ') rΔ
        (rΘ.cons (.of (φ' := φ.subst θ (h.down hh hh₁)) (h.down hh hh₁)
          (by change Γ₁.past.tail = Γ.past.tail; rw [hp]) rfl))
      exact ⟨.upR hh₁ hm d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .optL (Γ := Γ) (y := y) (hy := hy) (φ := φ) hh hx hy' d, C', θ, OC, hbd, hsd, Δ', Θ',
      hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΔ.get hh
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      have Hon := Subst.OnC.on OC hbd h hx hx₁
      have hyW := h.view.wit hy
      have hy₁ : ∃ X, (Γ₁.on C' hx₁).Wit (((θ.at y).wIdx).move fun p => p) X :=
        hyW.imp fun _ => (Ctx.inc_on hx₁).moves.view.wit
      have ey : (θ.at (y.move fun p => p)).wIdx = ((θ.at y).wIdx).move fun p => p := by
        rw [VarSymb.move_self, VarSymb.move_self]
      have O₁ : θ.OnC ((Γ.on C hx).openW _ hy') ((Γ₁.on C' hx₁).openW _ hy₁) :=
        (Hon.openW _ hy' (ey ▸ hy₁)).mono ((Γ₁.on C' hx₁).openW_le_of_eq ey _ hy₁)
      have hC : C.In ((Γ.on C hx).openW _ hy') :=
        ⟨((Γ.on C hx).le_openW _ hy').view.tree, ((Γ.on C hx).le_openW _ hy').sd⟩
      have hC' : C'.In ((Γ₁.on C' hx₁).openW _ hy₁) :=
        ⟨((Γ₁.on C' hx₁).le_openW _ hy₁).view.tree, ((Γ₁.on C' hx₁).le_openW _ hy₁).sd⟩
      have key : (φ.subst θ (h.openW y hy hyW)).move ((Ctx.inc_on hx₁).moves.openW _ hyW hy₁) =
          (φ.move ((Ctx.inc_on hx).moves.openW y hy hy')).subst θ O₁ :=
        WFF.subst_move_fix φ (h.openW y hy hyW) O₁ _ _ (fun _ _ => rfl) Γ₁.tree
          (fun r hr => h.view.ok.rootIn (View.typed_openW (hy := hy) hr)) (fun _ _ => rfl)
          fun _ _ => rfl
      obtain ⟨d', hd'⟩ := substH (C' := (Γ₁.on C' hx₁).openW _ hy₁) d O₁.view.ok hbd
        (by rw [Ctx.sd_openW, Ctx.sd_openW]; exact hsd)
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ' hC')) (HypsIn.mono hΘ' hC')
        (rΔ.cons (.of O₁ hp key)) rΘ
      exact ⟨.optL hm hx₁ hy₁ d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .optR (Γ := Γ) (y := y) (hy := hy) (φ := φ) hh hx hy' ho d, C', θ, OC, hbd, hsd, Δ',
      Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, h, hp, hm⟩ := rΘ.get hh
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      have Hon := Subst.OnC.on OC hbd h hx hx₁
      have hyW := h.view.wit hy
      have hy₁ : ∃ X, (Γ₁.on C' hx₁).Wit (((θ.at y).wIdx).move fun p => p) X :=
        hyW.imp fun _ => (Ctx.inc_on hx₁).moves.view.wit
      have ho₁ : (Γ₁.on C' hx₁).tree.Opened (((θ.at y).wIdx).move fun p => p) := by
        rw [VarSymb.move_self]
        rw [VarSymb.move_self] at ho
        exact OC.opened_wIdx ho
      have key : ((φ.subst θ (h.openW y hy hyW)).move
          ((Ctx.inc_on hx₁).moves.openW _ hyW hy₁)).mono (Ctx.openW_le hy₁ ho₁) =
          ((φ.move ((Ctx.inc_on hx).moves.openW y hy hy')).mono (Ctx.openW_le hy' ho)).subst θ
            Hon := by
        rw [WFF.mono_move, WFF.mono_move]
        exact WFF.subst_move_fix φ (h.openW y hy hyW) Hon _ _ (fun _ _ => rfl) Γ₁.tree
          (fun r hr => h.view.ok.rootIn (View.typed_openW (hy := hy) hr)) (fun _ _ => rfl)
          fun _ _ => rfl
      obtain ⟨d', hd'⟩ := substH d OC hbd hsd hΔ (HypsIn.cons (Proof.on_in Γ hx) hΘ) hΔ'
        (HypsIn.cons (Proof.on_in Γ₁ hx₁) hΘ') rΔ (rΘ.cons (.of Hon hp key))
      exact ⟨.optR hm hx₁ hy₁ ho₁ d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .serial (p := p) hD hp d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      have hp' : C'.tree.Has p := OC.sk.has p hp
      have OG : θ.Ok (C.grow p hp).tree (C'.grow p hp').tree := by
        change θ.Ok (C.tree.add (C.bd :: p) false) (C'.tree.add (C'.bd :: p) false)
        rw [← hbd]
        exact OC.add (C.not_has_bd p) (by rw [hbd]; exact C'.not_has_bd p) false
      have hC : C.In (C.grow p hp) := (Ctx.inc_grow C p hp).in
      have hC' : C'.In (C'.grow p hp') := (Ctx.inc_grow C' p hp').in
      obtain ⟨d', hd'⟩ := substH (C' := C'.grow p hp') d OG (congrArg (· + 1) hbd) hsd
        (HypsIn.mono hΔ hC)
        (HypsIn.mono hΘ hC) (HypsIn.mono hΔ' hC') (HypsIn.mono hΘ' hC') rΔ rΘ
      exact ⟨.serial hD hp' d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .cover (T := T) hp c hq n d, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ,
      rΘ => by
      have hp' := OC.sk.has _ hp
      have O₁ := Subst.Ok.addEntry (V := (C.lone _ hp).toView) (V' := (C'.lone _ hp').toView) OC
        rfl T
      have hC : C.In ((C.lone _ hp).addEntry (.decl T)) :=
        ⟨((C.lone _ hp).le_addEntry _).view.tree, ((C.lone _ hp).le_addEntry _).sd⟩
      have hC' : C'.In ((C'.lone _ hp').addEntry (.decl T)) :=
        ⟨((C'.lone _ hp').le_addEntry _).view.tree, ((C'.lone _ hp').le_addEntry _).sd⟩
      have en : ∀ r, C.tree.Typed r → θ.root r = (θ.set (C.lone _ hp).toView.newRoot
          (.ren (.root (C'.lone _ hp').toView.newRoot))).root r := fun r hr =>
        (Subst.set_ne fun e => (C.lone _ hp).toView.not_typed_newRoot (by rw [← e]; exact hr)).symm
      obtain ⟨d', hd'⟩ := substH (C := (C.lone _ hp).addEntry (.decl T))
        (C' := (C'.lone _ hp').addEntry (.decl T)) d O₁ hbd
        (by rw [Ctx.sd_addEntry, Ctx.sd_addEntry]; exact hsd)
        (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ (HypsIn.mono hΔ' hC')) (HypsIn.mono hΘ' hC')
        (Hyps.Subst.cons (Cover.fact_subst OC hbd hp c hq n) (rΔ.congr hΔ en))
        (rΘ.congr hΘ en)
      exact ⟨.cover hp' (c.sk OC.sk) (OC.sk.has _ hq) _ d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, @Der.cut _ _ _ _ Γ _ _ hk hx φ d₁ d₂, C', θ, OC, hbd, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ, rΘ => by
      have HS := Subst.OnC.onSk (θ := θ) OC hbd hx
      have hI := Ctx.onSk_in Γ C' (hx.tree.sk.trans OC.sk)
      have ho := Proof.on_in Γ hx
      have ho₁ := Proof.on_in _ hI
      obtain ⟨d₁', hd₁'⟩ := substH d₁ OC hbd hsd hΔ (HypsIn.cons ho hΘ) hΔ' (HypsIn.cons ho₁ hΘ') rΔ
        (rΘ.cons (.mk HS rfl φ))
      obtain ⟨d₂', hd₂'⟩ := substH d₂ OC hbd hsd (HypsIn.cons ho hΔ) hΘ (HypsIn.cons ho₁ hΔ') hΘ'
        (rΔ.cons (.mk HS rfl φ)) rΘ
      exact ⟨.cut hk hI d₁' d₂', by simp only [Der.height]; omega⟩


/-- ⭐⭐**Derivations carry along substitutions.** -/
theorem subst {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der σ k C Δ Θ) {C' : Ctx}
    {θ : V13.Subst σ} (OC : θ.Ok C.tree C'.tree) (hbd : C.bd = C'.bd) (hsd : C.sd = C'.sd)
    {Δ' Θ' : List (Hyp σ)} (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (hΔ' : HypsIn Δ' C')
    (hΘ' : HypsIn Θ' C') (rΔ : Hyps.Subst θ Δ Δ') (rΘ : Hyps.Subst θ Θ Θ') :
    Nonempty (Der σ k C' Δ' Θ') :=
  let ⟨d', _⟩ := substH d OC hbd hsd hΔ hΘ hΔ' hΘ' rΔ rΘ
  ⟨d'⟩
end Der

end V13
