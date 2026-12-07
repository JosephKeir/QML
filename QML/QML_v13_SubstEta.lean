import QML.QML_v13_SubstComp
import QML.QML_v13_SeqRepl
import QML.QML_v13_Lower

/-!
# QML v13 — a root sent to its own η-expansion

Spec §5.19, step 5 (Craig, A5).  A substitution that sends a root of a local type (no `□` or `◇`
step leads out of it) to its own η-expanded term acts as the identity on it
(`WFF.subst_etaAgree`): along every component the term entry and the renaming read the same at the
base type, and such a root has no witnesses.  With it, ⭐`WFF.abstractFresh`: a formula at a fresh
root's context, the root turned into a bound slot, gives the formula back when the binder is opened
at the fresh root (`WFF.instFresh_abstractFresh`).  Craig binds an interpolant's pieces at a new
root this way.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## A root of a local type -/

/-- ⭐**An address on a root of a local type has a local type.** -/
theorem Tree.ref_localRoot {L : Tree} {r₀ : Root} {T : VarType}
    (he : L.entry r₀ = some (.decl T)) (hT : T.Local) :
    ∀ {v : VarSymb} {U : VarType}, L.Ref v U → v.rt = r₀ → U.Local
  | .root r, U, h, hrt => by
      change r = r₀ at hrt
      subst hrt
      rcases h with h | ⟨h, -⟩
      · rw [he] at h
        injection h with h
        injection h with h
        exact h ▸ hT
      · rw [he] at h; cases h
  | .step v .fst, _, ⟨_, h⟩, hrt => (Tree.ref_localRoot he hT h hrt).1
  | .step v .snd, _, ⟨_, h⟩, hrt => (Tree.ref_localRoot he hT h hrt).2
  | .step v (.box _), _, h, hrt => (Tree.ref_localRoot he hT h.1 hrt).elim
  | .step v (.dia _), _, h, hrt => (Tree.ref_localRoot he hT h.1 hrt).elim

/-- ⭐**No witness lies on a root of a local type.** -/
theorem Tree.wit_localRoot {L : Tree} {r₀ : Root} {T : VarType}
    (he : L.entry r₀ = some (.decl T)) (hT : T.Local) :
    ∀ {y : VarSymb} {X : VarType}, L.Wit y X → y.rt ≠ r₀
  | .root r, _, h, hrt => by
      change r = r₀ at hrt
      subst hrt
      change L.entry r = _ at h
      rw [he] at h; cases h
  | .step v (.dia _), _, h, hrt => (Tree.ref_localRoot he hT h.1 hrt).elim
  | .step _ .fst, _, h, _ => h.elim
  | .step _ .snd, _, h, _ => h.elim
  | .step _ (.box _), _, h, _ => h.elim

/-- A substitution with the entry of a root of a local type reset. -/
theorem Subst.Ok.resetL {θ : Subst σ} {L L' : Tree} (h : θ.Ok L L') {r₀ : Root} {T : VarType}
    (he₀ : L.entry r₀ = some (.decl T)) (hT : T.Local) {e : SubE σ}
    (he : e.Fits L' r₀.pos T) : (θ.set r₀ e).Ok L L' := by
  refine ⟨h.sk, fun r U hr => ?_, fun r X hr => ?_, fun y hy => ?_⟩
  · by_cases e' : r = r₀
    · subst e'
      rw [he₀] at hr
      cases hr
      rw [Subst.set_self]; exact he
    · rw [Subst.set_ne e']; exact h.decl r U hr
  · have e' : r ≠ r₀ := by rintro rfl; rw [he₀] at hr; cases hr
    rw [Subst.set_ne e']; exact h.wroot r X hr
  · obtain ⟨X, hw, hf⟩ := h.opened y hy
    exact ⟨X, hw, by rw [Subst.at_set (Tree.wit_localRoot he₀ hT hw)]; exact hf⟩

/-! ## Two substitutions that differ only at such a root -/

/-- ⭐**`θ` leaves `r₀` alone, `θ'` sends it to its η-expansion**, and they agree elsewhere; `r₀`
    is a root of a local type. -/
structure Subst.EtaAgree (θ θ' : Subst σ) (L : Tree) (r₀ : Root) : Prop where
  away : ∀ r, L.Typed r → r ≠ r₀ → θ.root r = θ'.root r
  ren : θ.root r₀ = .ren (.root r₀)
  eta : ∃ (T : VarType) (V : View) (hw : V.Ty (.root r₀) T), L.entry r₀ = some (.decl T) ∧
    T.Local ∧ θ'.root r₀ = (Term.eta T (.root r₀) hw : Term σ V T).ent

namespace Subst.EtaAgree

variable {θ θ' : Subst σ} {r₀ : Root}

theorem typed (E : θ.EtaAgree θ' L r₀) : L.Typed r₀ :=
  let ⟨_, _, _, he, _⟩ := E.eta; ⟨_, he⟩

theorem push {V : View} (E : θ.EtaAgree θ' V.tree r₀) (f : Bool) :
    θ.EtaAgree θ' (V.push f).tree r₀ :=
  ⟨fun r hr hne => E.away r (View.typed_push hr) hne, E.ren,
    let ⟨T, U, hw, he, hT, h⟩ := E.eta; ⟨T, U, hw, (V.tree_push f).entry he, hT, h⟩⟩

theorem openW {V : View} (E : θ.EtaAgree θ' V.tree r₀) (y : VarSymb) (hy : ∃ X, V.Wit y X) :
    θ.EtaAgree θ' (V.openW y hy).tree r₀ :=
  ⟨fun r hr hne => E.away r (View.typed_openW hr) hne, E.ren,
    let ⟨T, U, hw, he, hT, h⟩ := E.eta; ⟨T, U, hw, by
      change Tree.entry (V.tree.modify _ _) _ = _
      rw [Tree.entry_openF]; exact he, hT, h⟩⟩

theorem under {Γ Δ : Ctx} (E : θ.EtaAgree θ' Γ.tree r₀) (T : VarType) :
    (θ.under Γ Δ).EtaAgree (θ'.under Γ Δ) (Γ.bind T).tree r₀ := by
  have hne : r₀ ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := Γ.slots.ne E.typed Γ.focus
  obtain ⟨U, V, hw, he, hU, h₂⟩ := E.eta
  refine ⟨fun r hr hr₀ => ?_, ?_, ⟨U, V, hw, ?_, hU, ?_⟩⟩
  · unfold Subst.under
    by_cases h : r = ⟨Γ.focus, .bnd Γ.sd⟩
    · rw [h, Subst.set_self, Subst.set_self]
    · rw [Subst.set_ne h, Subst.set_ne h, E.away r (Ctx.typed_bind hr h) hr₀]
  · unfold Subst.under; rw [Subst.set_ne hne, E.ren]
  · change Tree.entry (Γ.tree.modify _ _) _ = _
    rw [Tree.entry_bindF_ne hne]; exact he
  · unfold Subst.under; rw [Subst.set_ne hne, h₂]

theorem underAt {Γ Δ : Ctx} (E : θ.EtaAgree θ' Γ.tree r₀) (i : ℕ) (T : VarType) :
    (θ.underAt Γ Δ i).EtaAgree (θ'.underAt Γ Δ i) (Γ.bindAt i T).tree r₀ := by
  have hne : r₀ ≠ ⟨Γ.node i, .bnd Γ.sd⟩ := Γ.slots.ne E.typed (Γ.node i)
  obtain ⟨U, V, hw, he, hU, h₂⟩ := E.eta
  refine ⟨fun r hr hr₀ => ?_, ?_, ⟨U, V, hw, ?_, hU, ?_⟩⟩
  · unfold Subst.underAt
    by_cases h : r = ⟨Γ.node i, .bnd Γ.sd⟩
    · rw [h, Subst.set_self, Subst.set_self]
    · rw [Subst.set_ne h, Subst.set_ne h, E.away r (Ctx.typed_bindAt hr h) hr₀]
  · unfold Subst.underAt; rw [Subst.set_ne hne, E.ren]
  · change Tree.entry (Γ.tree.modify _ _) _ = _
    rw [Tree.entry_bindF_ne hne]; exact he
  · unfold Subst.underAt; rw [Subst.set_ne hne, h₂]

/-- Away from `r₀`, the two agree at every address. -/
theorem at_away (E : θ.EtaAgree θ' L r₀) {v : VarSymb} (hv : L.Typed v.rt) (hne : v.rt ≠ r₀) :
    θ.at v = θ'.at v :=
  Subst.at_congr v (E.away _ hv hne)

/-- ⭐**On `r₀`, every address is left alone by `θ` and η-expanded by `θ'`.** -/
theorem at_root (E : θ.EtaAgree θ' L r₀) : ∀ {v : VarSymb} {U : VarType}, L.Ref v U →
    v.rt = r₀ → θ.at v = .ren v ∧
      ∃ (V : View) (hv : V.Ty v U), θ'.at v = (Term.eta U v hv : Term σ V U).ent
  | .root r, U, h, hrt => by
      change r = r₀ at hrt
      subst hrt
      obtain ⟨T, V, hw, he, -, h₂⟩ := E.eta
      have : U = T := by
        rcases h with h | ⟨h, -⟩
        · rw [he] at h; injection h with h; injection h with h; exact h.symm
        · rw [he] at h; cases h
      subst this
      exact ⟨E.ren, V, hw, h₂⟩
  | .step v .fst, U, ⟨B, h⟩, hrt => by
      obtain ⟨h₁, V, hv, h₂⟩ := at_root E h hrt
      refine ⟨by change (θ.at v).proj .fst = _; rw [h₁]; rfl, V, hv.fst, ?_⟩
      change (θ'.at v).proj .fst = _
      rw [h₂]; rfl
  | .step v .snd, U, ⟨A, h⟩, hrt => by
      obtain ⟨h₁, V, hv, h₂⟩ := at_root E h hrt
      refine ⟨by change (θ.at v).proj .snd = _; rw [h₁]; rfl, V, hv.snd, ?_⟩
      change (θ'.at v).proj .snd = _
      rw [h₂]; rfl
  | .step v (.box _), _, h, hrt => by
      obtain ⟨T, _, _, he, hT, -⟩ := E.eta
      exact (Tree.ref_localRoot he hT h.1 hrt).elim
  | .step v (.dia _), _, h, hrt => by
      obtain ⟨T, _, _, he, hT, -⟩ := E.eta
      exact (Tree.ref_localRoot he hT h.1 hrt).elim

/-- No witness lies on `r₀`. -/
theorem wit_ne (E : θ.EtaAgree θ' L r₀) {y : VarSymb} {X : VarType} (hy : L.Wit y X) :
    y.rt ≠ r₀ :=
  let ⟨_, _, _, he, hT, _⟩ := E.eta; Tree.wit_localRoot he hT hy

end Subst.EtaAgree

/-- The renaming and the variable term read the same. -/
theorem SubE.toTerm_ren_var {W V : View} {w : VarSymb} (hw : V.Ty w .Var) {e e' : SubE σ}
    (he : e = .ren w) (he' : e' = (Term.var w hw : Term σ V .Var).ent)
    (hf : e.Fits W.tree W.focus .Var) (hf' : e'.Fits W.tree W.focus .Var) :
    e.toTerm W .Var hf = e'.toTerm W .Var hf' := by
  subst he he'
  exact Term.var_congr (VarSymb.move_self w).symm _ _

mutual
  theorem Func.subst_etaAgree {θ θ' : Subst σ} {V W : View} (h : θ.On V W) (h' : θ'.On V W)
      {r₀ : Root} (E : θ.EtaAgree θ' V.tree r₀) :
      {n : ℕ} → (g : Func σ V n) → Func.subst θ h g = Func.subst θ' h' g
    | _, .F _ => rfl
    | _, .eval g t => by
        simp only [Func.subst, Func.subst_etaAgree h h' E g, Term.subst_etaAgree h h' E t]

  /-- ⭐**A root sent to its variable term, or renamed: the same substitution.** -/
  theorem Term.subst_etaAgree {θ θ' : Subst σ} {V W : View} (h : θ.On V W) (h' : θ'.On V W)
      {r₀ : Root} (E : θ.EtaAgree θ' V.tree r₀) :
      {T : VarType} → (t : Term σ V T) → Term.subst θ h t = Term.subst θ' h' t
    | _, .var v hv => by
        simp only [Term.subst]
        by_cases hr : v.rt = r₀
        · obtain ⟨h₁, U, hw, h₂⟩ := E.at_root hv.2 hr
          exact SubE.toTerm_ren_var hw h₁ h₂ _ _
        · exact SubE.toTerm_congr (E.at_away hv.2.typed hr) _ _
    | _, .func f => by simp only [Term.subst, Func.subst_etaAgree h h' E f]
    | _, .unit => rfl
    | _, .pair s t => by
        simp only [Term.subst, Term.subst_etaAgree h h' E s, Term.subst_etaAgree h h' E t]
    | _, .boxtm t => by
        simp only [Term.subst]
        exact congrArg _ (Term.subst_etaAgree _ _ (E.push true) t)
    | _, .diatm y hy t => by
        have hne : y.rt ≠ r₀ := hy.elim fun _ hX =>
          (E.push true).wit_ne hX.1.2
        have ey : (θ.at y).wIdx = (θ'.at y).wIdx := by
          rw [E.at_away (hy.elim fun _ hX => View.typed_push hX.1.2.typed) hne]
        have hz : ∀ z hz', (θ.at y).wIdx = z → θ.On (V.pushW y hy) (W.pushW z hz') := by
          rintro z hz' rfl; exact h.pushW y hy hz'
        simp only [Term.subst]
        refine Term.diatm_congr ey _ _ ?_
        rw [Term.subst_mono_both (.refl _) _ _ (hz _ _ ey) (fun _ _ => rfl), Term.mono_self]
        exact Term.subst_etaAgree _ _ ((E.push true).openW y _) t
end

theorem Rel.subst_etaAgree {θ θ' : Subst σ} {V W : View} (h : θ.On V W) (h' : θ'.On V W)
    {r₀ : Root} (E : θ.EtaAgree θ' V.tree r₀) :
    {n : ℕ} → (ρ : Rel σ V n) → Rel.subst θ h ρ = Rel.subst θ' h' ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.subst, Rel.subst_etaAgree h h' E ρ, Term.subst_etaAgree h h' E t]

/-- ⭐**A root sent to its variable term, or renamed: the same substitution**, in formulas. -/
theorem WFF.subst_etaAgree {Γ : Ctx} (φ : WFF σ Γ) : ∀ {θ θ' : Subst σ} {Δ : Ctx}
    (h : θ.OnC Γ Δ) (h' : θ'.OnC Γ Δ) {r₀ : Root}, θ.EtaAgree θ' Γ.tree r₀ →
    WFF.subst θ h φ = WFF.subst θ' h' φ := by
  induction φ with
  | atom ρ =>
      intro θ θ' Δ h h' r₀ E
      simp only [WFF.subst, Rel.subst_etaAgree h.view h'.view E ρ]
  | eq s t =>
      intro θ θ' Δ h h' r₀ E
      simp only [WFF.subst, Term.subst_etaAgree h.view h'.view E s,
        Term.subst_etaAgree h.view h'.view E t]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ =>
      intro θ θ' Δ h h' r₀ E
      simp only [WFF.subst, i₁ h h' E, i₂ h h' E]
  | or φ ψ i₁ i₂ =>
      intro θ θ' Δ h h' r₀ E
      simp only [WFF.subst, i₁ h h' E, i₂ h h' E]
  | imp φ ψ i₁ i₂ =>
      intro θ θ' Δ h h' r₀ E
      simp only [WFF.subst, i₁ h h' E, i₂ h h' E]
  | allAt i hi T φ ih =>
      intro θ θ' Δ h h' r₀ E
      simp only [WFF.subst]
      exact congrArg _ (ih _ _ (E.underAt i T))
  | exAt i hi T φ ih =>
      intro θ θ' Δ h h' r₀ E
      simp only [WFF.subst]
      exact congrArg _ (ih _ _ (E.underAt i T))
  | box φ ih =>
      intro θ θ' Δ h h' r₀ E
      simp only [WFF.subst]
      exact congrArg _ (ih _ _ (E.push false))
  | optx y hy φ ih =>
      intro θ θ' Δ h h' r₀ E
      have hne : y.rt ≠ r₀ := hy.elim fun _ hX => E.wit_ne hX.2
      have ey : (θ.at y).wIdx = (θ'.at y).wIdx := by
        rw [E.at_away (hy.elim fun _ hX => hX.2.typed) hne]
      have hz : ∀ z hz', (θ.at y).wIdx = z → θ.OnC (Ctx.openW _ y hy) (Δ.openW z hz') := by
        rintro z hz' rfl; exact h.openW y hy hz'
      simp only [WFF.subst]
      refine WFF.optx_congr ey _ _ ?_
      rw [WFF.mono_subst _ _ _ (hz _ _ ey)]
      exact ih _ _ (E.openW y hy)
  | up hh φ ih =>
      intro θ θ' Δ h h' r₀ E
      simp only [WFF.subst]
      exact congrArg _ (ih _ _ E)

/-! ## A fresh root abstracted -/

/-- The fresh root renamed to the newest slot. -/
theorem Subst.OnC.abstract (Γ₀ : Ctx) (T : VarType) :
    (Subst.id.set Γ₀.toView.newRoot (.ren (.root ⟨Γ₀.focus, .bnd Γ₀.sd⟩)) : Subst σ).OnC
      (Γ₀.addEntry (.decl T)) (Γ₀.bind T) :=
  ⟨⟨rfl, rfl, (Subst.Ok.id Γ₀.good (Γ₀.le_bindV T).tree).declare
    Γ₀.toView.not_typed_newRoot (Γ₀.toView.le_addEntry _).tree
    (Tree.sk_modify (Layer.addE (.decl T)) (fun _ => rfl) Γ₀.tree Γ₀.focus).2
    (Γ₀.toView.entry_addEntry_self _) (fun _ hr => View.entry_addEntry_ne hr)
    (fun _ hy => View.opened_addEntry hy) (Subst.fits_ren (Γ₀.ty_slot T).2)⟩,
    List.prefix_refl _⟩

/-- ⭐**A formula at a fresh root's context, the root abstracted**: its body under `∀`/`∃`. -/
def WFF.abstractFresh {Γ₀ : Ctx} {T : VarType} (χ : WFF σ (Γ₀.addEntry (.decl T))) :
    WFF σ (Γ₀.bind T) :=
  χ.subst _ (Subst.OnC.abstract Γ₀ T)

/-- ⭐⭐**Opening the abstracted binder at the fresh root gives the formula back**, for a root of a
    local type. -/
theorem WFF.instFresh_abstractFresh {Γ₀ : Ctx} {T : VarType} (hT : T.Local)
    (χ : WFF σ (Γ₀.addEntry (.decl T))) : χ.abstractFresh.instFresh = χ := by
  let Γ' := Γ₀.addEntry (.decl T)
  let θa : Subst σ := Subst.id.set Γ₀.toView.newRoot (.ren (.root ⟨Γ₀.focus, .bnd Γ₀.sd⟩))
  let t := Term.eta (σ := σ) T _ (Γ₀.toView.ty_newRoot T)
  let θc : Subst σ := Subst.id.set Γ₀.toView.newRoot t.ent
  have hθa : θa.OnC Γ' (Γ'.bind T) :=
    ⟨⟨rfl, rfl, (Subst.OnC.abstract Γ₀ T).view.ok.mono
      ((Γ₀.le_addEntry (.decl T)).bind T).view.tree⟩, List.prefix_refl _⟩
  have hκ : (Subst.inst Γ' t.ent).OnC (Γ'.bind T) Γ' :=
    .inst (.refl Γ') (t.ent_fits (.refl _))
  have hθc : θc.OnC Γ' Γ' :=
    ⟨⟨rfl, rfl, (Subst.Ok.id Γ'.good (Tree.Le.refl _)).resetL
      (Γ₀.toView.entry_addEntry_self _) hT (t.ent_fits (.refl _))⟩, List.prefix_refl _⟩
  have hid : (Subst.id : Subst σ).OnC Γ' Γ' :=
    ⟨⟨rfl, rfl, Subst.Ok.id Γ'.good (Tree.Le.refl _)⟩, List.prefix_refl _⟩
  unfold WFF.instFresh WFF.inst WFF.abstractFresh
  rw [WFF.mono_subst χ _ _ hθa]
  refine (WFF.subst_subst χ hθa hκ hθc (L := (Γ'.bind T).tree) (L' := Γ'.tree)
    (Tree.Le.refl _) (fun r hr => ?_) (fun r hr => hκ.view.ok.rootIn hr)).trans ?_
  rotate_left
  · exact (WFF.subst_etaAgree χ hid hθc ⟨fun r _ hne => (Subst.set_ne hne).symm, rfl,
      ⟨T, _, Γ₀.toView.ty_newRoot T, Γ₀.toView.entry_addEntry_self _, hT,
        Subst.set_self _ _ _⟩⟩).symm.trans
      ((WFF.subst_idOn χ hid (.refl _) (fun _ _ => rfl)).trans (WFF.mono_self _ _))
  · by_cases e : r = Γ₀.toView.newRoot
    · subst e
      rw [Subst.set_self, Subst.set_self]
      refine .ren _ ?_
      change t.ent = (Subst.id.set ⟨Γ'.focus, .bnd Γ'.sd⟩ t.ent).root ⟨Γ₀.focus, .bnd Γ₀.sd⟩
      rw [Ctx.sd_addEntry]
      exact (Subst.set_self _ _ _).symm
    · change SubE.CompT _ _ _ (θa.root _) (θc.root _)
      rw [Subst.set_ne e, Subst.set_ne e]
      refine .ren _ ?_
      change _ = (Subst.id.set ⟨Γ'.focus, .bnd Γ'.sd⟩ t.ent).root r
      rw [Subst.set_ne (Γ'.slots.ne hr Γ'.focus)]

end V13
