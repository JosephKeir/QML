import QML.QML_v13_Restrict

/-!
# QML v13 — packing a finite layer into a formula of the layer below

Spec §5.16, for strong 4.  A child of a world adds one layer.  While it is being built that layer
has finitely many names and openings (`Layer.Built`), and what a formula `ψ` there says of them can
be said one layer down, by a `□` formula: the openings come off as `□⁰`, the names as `∀` (`pack`).

* `WFF.abs`: a formula with its newest free root made into a slot, the inverse of instantiation at a
  fresh name, up to provable equivalence (`Proof.abs_iff`).
* `pack`: `ψ₀` on the empty layer, provable from the layers below just when `ψ` is, in every growth
  of the layers below.
* `exists_request`: what a world is asked, so that a necessary object of a child can be one of its
  own.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The identity on a formula's roots -/

theorem Rel.subst_mono_id {θ : Subst σ} {Γ₀ Γ Δ : Ctx} (h : Γ₀.Le Γ) (h' : Γ₀.Le Δ)
    (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (hid : θ.IdOn Γ₀.layers) :
    {n : ℕ} → (ρ : Rel σ Γ₀ n) → Rel.subst θ hf hθ (Rel.mono h ρ) = Rel.mono h' ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.mono, Rel.subst, Rel.subst_mono_id h h' hf hθ hid ρ,
        Term.subst_mono_id h h' hf hθ hid t]

theorem Subst.IdOn.bind {θ : Subst σ} {Γ : Ctx} (h : θ.IdOn Γ.layers) (d : ℕ) (T : VarType) :
    (θ.under Γ.focus d d).IdOn (Γ.bind d T).layers := fun r hr => by
  by_cases e : r = ⟨Γ.focus, .bnd d⟩
  · subst e
    simp only [Subst.under, if_true]
  · simp only [Subst.under, if_neg e]
    obtain ⟨U, hU⟩ := hr
    rw [Ctx.bind_layers, Stack.decl_bindAt_ne e, Stack.wit_root_bindAt] at hU
    exact h r ⟨U, hU⟩

/-- ⭐**A substitution that sends every root of a formula to itself** leaves the formula as it
    was. -/
theorem WFF.subst_idOn {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) : ∀ {θ : Subst σ} {Δ : Ctx}
    (h : Γ.Le Δ) (hθ : θ.Ok Γ.layers Δ.layers) (hs : Γ.layers.BndBelow d)
    (ht : Δ.layers.BndBelow d), θ.IdOn Γ.layers → WFF.subst θ h.focus hθ hs ht φ = φ.mono h := by
  induction φ with
  | atom ρ =>
      intro θ Δ h hθ hs ht hid
      have := Rel.subst_mono_id (Ctx.Le.refl _) h h.focus hθ hid ρ
      rw [Rel.mono_self] at this
      simp only [WFF.subst, WFF.mono, this]
  | eq s t =>
      intro θ Δ h hθ hs ht hid
      have h₁ := Term.subst_mono_id (Ctx.Le.refl _) h h.focus hθ hid s
      have h₂ := Term.subst_mono_id (Ctx.Le.refl _) h h.focus hθ hid t
      rw [Term.mono_self] at h₁ h₂
      simp only [WFF.subst, WFF.mono, h₁, h₂]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ ih₁ ih₂ =>
      intro θ Δ h hθ hs ht hid
      simp only [WFF.subst, WFF.mono, ih₁ h hθ hs ht hid, ih₂ h hθ hs ht hid]
  | or φ ψ ih₁ ih₂ =>
      intro θ Δ h hθ hs ht hid
      simp only [WFF.subst, WFF.mono, ih₁ h hθ hs ht hid, ih₂ h hθ hs ht hid]
  | imp φ ψ ih₁ ih₂ =>
      intro θ Δ h hθ hs ht hid
      simp only [WFF.subst, WFF.mono, ih₁ h hθ hs ht hid, ih₂ h hθ hs ht hid]
  | all T φ ih =>
      intro θ Δ h hθ hs ht hid
      simp only [WFF.subst, WFF.mono]
      exact congrArg _ (ih (h.bind _ T) _ _ _ (hid.bind _ T))
  | ex T φ ih =>
      intro θ Δ h hθ hs ht hid
      simp only [WFF.subst, WFF.mono]
      exact congrArg _ (ih (h.bind _ T) _ _ _ (hid.bind _ T))
  | box φ ih =>
      intro θ Δ h hθ hs ht hid
      simp only [WFF.subst, WFF.mono]
      exact congrArg _ (ih h.push _ _ _ hid.push)
  | @optx Γ d y hy φ ih =>
      intro θ Δ h hθ hs ht hid
      obtain ⟨X, hX⟩ := id hy
      have he : θ.at y = .ren y := hid.at ⟨X, Or.inr (Ctx.wit_iff.mp hX).2⟩
      have hi : (θ.at y).wIdx = y := by rw [he]; rfl
      have ok : θ.Ok (Γ.openW y).layers (Δ.openW (θ.at y).wIdx).layers :=
        hθ.ctxOpenW h.focus hX (by rw [he]; rfl)
      have ok' : θ.Ok (Γ.openW y).layers (Δ.openW y).layers := by rw [hi] at ok; exact ok
      rw [WFF.subst_optx_wit θ h.focus hθ hs ht y hy φ
        (by rw [hi]; exact ⟨X, h.witF hX⟩) ok (Or.inl (by rw [he]; rfl))]
      simp only [WFF.mono]
      refine WFF.optx_congr hi _ _ ?_
      rw [WFF.mono_subst φ θ (Δ.openW_le_of_eq hi) h.focus ok (hs.openAt _ _) (ht.openAt _ _)
        h.focus ok' (ht.openAt _ _)]
      exact ih (h.openW y) ok' _ _ (hid.openW y)
  | up hh φ ih =>
      intro θ Δ h hθ hs ht hid
      simp only [WFF.subst, WFF.mono]
      exact congrArg _ (ih h.down _ _ _ hid)

/-! ## One root changed -/

/-- The substitution that changes the root `r₀` only. -/
def Subst.at1 (r₀ : Root) (e : SubE σ) : Subst σ := ⟨fun r => if r = r₀ then e else .ren (.root r)⟩

theorem Subst.at1_self (r₀ : Root) (e : SubE σ) : (Subst.at1 r₀ e).root r₀ = e := if_pos rfl

theorem Subst.at1_ne {r₀ r : Root} (e : SubE σ) (h : r ≠ r₀) :
    (Subst.at1 r₀ e).root r = .ren (.root r) := if_neg h

theorem Subst.at1_at {r₀ : Root} (e : SubE σ) {y : VarSymb} (h : y.rt ≠ r₀) :
    (Subst.at1 r₀ e).at y = .ren y :=
  (Subst.at_congr y (θ' := Subst.id) (Subst.at1_ne e h)).trans (Subst.at_id y)

/-- A declared root is no witness root. -/
theorem Stack.wit_of_decl {L : Stack} {r : Root} {T : VarType} (h : L.decl r = some T) :
    L.wit (.root r) = none := by
  obtain ⟨j, n | d⟩ := r
  · simp only [Stack.decl] at h
    simp only [Stack.wit]
    cases hℓ : L[j]? with
    | none => rfl
    | some ℓ =>
        rw [hℓ] at h
        dsimp only at h ⊢
        cases he : ℓ.entries[n]? with
        | none => rfl
        | some e =>
            rw [he] at h
            cases e with
            | decl _ => rfl
            | wit _ => cases h
  · rfl

theorem Subst.Ok.at1 {L L' : Stack} {r₀ : Root} {e : SubE σ} {T : VarType}
    (hlen : L.length = L'.length) (hd : L.decl r₀ = some T) (he : e.Fits L' r₀.layer T)
    (hr : ∀ r U, r ≠ r₀ → L.decl r = some U → L'.decl r = some U)
    (hw : ∀ r X, L.wit (.root r) = some X → L'.wit (.root r) = some X)
    (ho : ∀ y, L.isOpened y.layer y = true →
      ∃ X, L.wit y = some X ∧ L'.ref y = some X ∧ y.rt ≠ r₀) : (Subst.at1 r₀ e).Ok L L' := by
  refine ⟨hlen, fun r U hU => ?_, fun r X hX => ?_, fun y hy => ?_⟩
  · by_cases h : r = r₀
    · subst h
      rw [hd] at hU
      cases hU
      rw [Subst.at1_self]
      exact he
    · rw [Subst.at1_ne e h]
      exact Subst.fits_ren (Stack.ref_of_decl (hr r U h hU))
  · have h : r ≠ r₀ := by
      rintro rfl
      rw [Stack.wit_of_decl hd] at hX
      cases hX
    rw [Subst.at1_ne e h]
    exact ⟨rfl, Stack.wit_take (hw r X hX) (Nat.le_refl _)⟩
  · obtain ⟨X, h₁, h₂, h₃⟩ := ho y hy
    exact ⟨X, h₁, by rw [Subst.at1_at e h₃]; exact Subst.fits_ren h₂⟩

/-! ## Abstraction -/

section Abs

variable {Γ : Ctx} {T : VarType}

/-- The next free root of the focus. -/
abbrev Ctx.newRoot (Γ : Ctx) : Root := ⟨Γ.focus, .free Γ.nextName⟩

theorem Ctx.opened_addEntry (hw : Γ.Wf) {y : VarSymb}
    (hy : (Γ.addEntry (.decl T)).layers.isOpened y.layer y = true) :
    Γ.layers.isOpened y.layer y = true ∧ ∃ X, Γ.layers.wit y = some X ∧ y.rt ≠ Γ.newRoot := by
  have hy' : Γ.layers.isOpened y.layer y = true := by
    rw [Ctx.addEntry_layers, Stack.isOpened_modifyAt] at hy
    · exact hy
    · exact fun _ => rfl
  obtain ⟨X, hX⟩ := hw.2 y hy'
  refine ⟨hy', X, hX, fun e => ?_⟩
  obtain ⟨U, hU⟩ := Stack.wit_rt hX
  rw [e] at hU
  exact hU.elim Γ.nextName_fresh.1 Γ.nextName_fresh.2

theorem Subst.Ok.abs (hw : Γ.Wf) (T : VarType) :
    (Subst.at1 Γ.newRoot (.ren (.root ⟨Γ.focus, .bnd 0⟩)) : Subst σ).Ok
      (Γ.addEntry (.decl T)).layers (Γ.bind 0 T).layers := by
  have hb : Γ.layers.Le (Γ.bind 0 T).layers := (Ctx.le_bind hw.1 T).layers
  refine Subst.Ok.at1 ?_ (Γ.decl_addEntry T)
    (Subst.fits_ren (Stack.ref_of_decl (Stack.decl_bindAt_self Γ.wf 0 T)))
    (fun r U h hU => hb.decl (by rwa [Ctx.decl_addEntry_ne Γ T h] at hU)) (fun r X hX => ?_)
    fun y hy => ?_
  · rw [Ctx.addEntry_layers, Ctx.bind_layers, Stack.length_modifyAt, Stack.length_bindAt]
  · have h : r ≠ Γ.newRoot := by
      rintro rfl
      rw [Stack.wit_of_decl (Γ.decl_addEntry T)] at hX
      cases hX
    rw [Ctx.wit_root_addEntry_ne Γ T h] at hX
    exact hb.wit _ hX
  · obtain ⟨hy', X, hX, hr⟩ := Ctx.opened_addEntry hw hy
    exact ⟨X, (Γ.le_addEntry _).layers.wit y hX,
      hb.ref y (Stack.ref_of_wit hX hy'), hr⟩

/-- A change of the new root only, within its own context. -/
theorem Subst.Ok.newRoot (hw : Γ.Wf) {e : SubE σ}
    (he : e.Fits (Γ.addEntry (.decl T)).layers Γ.focus T) : (Subst.at1 Γ.newRoot e).Ok
      (Γ.addEntry (.decl T)).layers (Γ.addEntry (.decl T)).layers := by
  refine Subst.Ok.at1 rfl (Γ.decl_addEntry T) he (fun _ _ _ h => h) (fun _ _ h => h)
    fun y hy => ?_
  obtain ⟨hy', X, hX, hr⟩ := Ctx.opened_addEntry hw hy
  have hX' := (Γ.le_addEntry (.decl T)).layers.wit y hX
  exact ⟨X, hX', Stack.ref_of_wit hX' hy, hr⟩

/-- ⭐**Abstraction**: the newest free root of the focus made into a slot. -/
def WFF.abs (hw : Γ.Wf) (ψ : WFF σ (Γ.addEntry (.decl T)) 0) : WFF σ (Γ.bind 0 T) 1 :=
  WFF.subst (Subst.at1 Γ.newRoot (.ren (.root ⟨Γ.focus, .bnd 0⟩)))
    (Γ := Γ.addEntry (.decl T)) (Δ := Γ.bind 0 T) rfl (.abs hw T) (hw.1.addEntry _)
    (hw.1.bindAt _ T) ψ

/-- ⭐**Abstraction undone**: instantiating at the same name gives the formula back, up to provable
    equivalence (the name comes back η-expanded). -/
theorem Proof.abs_iff (hw : Γ.Wf) (ψ : WFF σ (Γ.addEntry (.decl T)) 0) :
    Proves (Γ.addEntry (.decl T)) [] (.imp (WFF.instFresh hw (WFF.abs hw ψ)) ψ) ∧
      Proves (Γ.addEntry (.decl T)) [] (.imp ψ (WFF.instFresh hw (WFF.abs hw ψ))) := by
  let Γ' := Γ.addEntry (.decl T)
  have hw' : Γ'.Wf := hw.addEntry _
  let t : Term σ Γ' T := Term.eta T _ (Γ.ty_addEntry T)
  have f₁ : (SubE.tm Γ'.trunc T t.restrict : SubE σ).Fits Γ'.layers Γ.focus T :=
    ⟨rfl, Γ'.trunc_at⟩
  have f₂ : (SubE.ren (.root Γ.newRoot) : SubE σ).Fits Γ'.layers Γ.focus T :=
    Subst.fits_ren (Stack.ref_of_decl (Γ.decl_addEntry T))
  have ok₁ := Subst.Ok.newRoot hw f₁
  have ok₂ := Subst.Ok.newRoot hw f₂
  have e₁ : WFF.instFresh hw (WFF.abs hw ψ) =
      WFF.subst (Subst.at1 Γ.newRoot (.tm Γ'.trunc T t.restrict)) (Γ := Γ') (Δ := Γ') rfl ok₁
        hw'.1 hw'.1 ψ := by
    have hle : (Γ.bind 0 T).Le (Γ'.bind 0 T) := (Γ.le_addEntry _).bind 0 T
    have ok₃ : (Subst.at1 Γ.newRoot (.ren (.root ⟨Γ.focus, .bnd 0⟩)) : Subst σ).Ok Γ'.layers
        (Γ'.bind 0 T).layers := (Subst.Ok.abs hw T).target hle.layers (by
      rw [Ctx.bind_layers, Ctx.bind_layers, Stack.length_bindAt, Stack.length_bindAt,
        Ctx.addEntry_layers, Stack.length_modifyAt])
    unfold WFF.instFresh WFF.inst WFF.abs
    rw [WFF.mono_subst ψ _ hle rfl _ _ _ rfl ok₃ (hw'.1.bindAt _ T)]
    refine WFF.subst_comp ψ _ _ _ _ _ _ _ _ _ fun r hr => ?_
    by_cases h : r = Γ.newRoot
    · subst h
      rw [Subst.at1_self, Subst.at1_self]
      exact (if_pos rfl).symm
    · rw [Subst.at1_ne _ h, Subst.at1_ne _ h]
      change _ = (Subst.inst _ 0 _).root r
      rw [Subst.inst_idOn hw'.1 _ _ r hr]
  have e₂ : WFF.subst (Subst.at1 Γ.newRoot (.ren (.root Γ.newRoot))) (Γ := Γ') (Δ := Γ') rfl ok₂
      hw'.1 hw'.1 ψ = ψ := by
    refine (WFF.subst_idOn ψ (Ctx.Le.refl _) ok₂ hw'.1 hw'.1 fun r _ => ?_).trans
      (WFF.mono_self ψ _)
    by_cases h : r = Γ.newRoot
    · subst h
      exact Subst.at1_self _ _
    · exact Subst.at1_ne _ h
  -- the two substitutions agree up to `≡` at the new root
  have g₁ : (SubE.tm Γ'.trunc T t.restrict : SubE σ).Fits Γ'.trunc.layers Γ'.trunc.focus T :=
    ⟨rfl, Γ'.trunc_at.mono (Stack.leTo_take (Nat.lt_succ_self _))⟩
  have g₂ : (SubE.ren (.root Γ.newRoot) : SubE σ).Fits Γ'.trunc.layers Γ'.trunc.focus T :=
    f₂.mono (Stack.leTo_take (Nat.lt_succ_self _))
  have R : SubstRel [⟨Γ'.trunc, WFF.eqH T (SubE.toTerm Γ'.trunc _ T g₁)
        (SubE.toTerm Γ'.trunc _ T g₂)⟩] Γ'.layers
      (Subst.at1 Γ.newRoot (.tm Γ'.trunc T t.restrict))
      (Subst.at1 Γ.newRoot (.ren (.root Γ.newRoot))) Γ'.layers :=
    { decl := fun r U hd =>
        if hr : r = Γ.newRoot then by
          subst hr
          rw [Γ.decl_addEntry T] at hd
          cases hd
          rw [Subst.at1_self, Subst.at1_self]
          exact .fact 0 Γ'.trunc rfl (Stack.Le.refl _) g₁ g₂ rfl
        else .refl (by rw [Subst.at1_ne _ hr, Subst.at1_ne _ hr])
      wroot := fun r X hX => by
        have hr : r ≠ Γ.newRoot := by
          rintro rfl
          rw [Stack.wit_of_decl (Γ.decl_addEntry T)] at hX
          cases hX
        rw [Subst.at1_ne _ hr, Subst.at1_ne _ hr]
      opened := fun y X ho _ => .refl (by
        obtain ⟨-, -, -, hr⟩ := Ctx.opened_addEntry hw ho
        rw [Subst.at1_at _ hr, Subst.at1_at _ hr]) }
  have S₀ : Supply ([] : List (Hyp σ)) Γ'.layers [] := fun _ _ hi _ => False.elim (by cases hi)
  have p := Proof.leib hw'.1 ψ _ _ Γ' rfl ok₁ ok₂ hw' _ []
    (fun h hm => by rw [List.mem_singleton.mp hm]; exact Stack.take_le _ _)
    (fun h hm => by cases hm) R
    (S₀.cons _ fun _ => Proof.cast (by
        unfold Hyp.grow
        rw [WFF.eqH_mono, SubE.toTerm_mono _ _ _ _ f₁, SubE.toTerm_mono _ _ _ _ f₂,
          SubE.toTerm_tm _ Γ'.trunc_le, Term.restrict_mono]
        rfl)
      (Proof.eqH_refl T t))
  exact ⟨⟨Proof.cast (by rw [e₁, e₂]) p.1⟩, ⟨Proof.cast (by rw [e₁, e₂]) p.2⟩⟩

end Abs

/-! ## One layer on top -/

theorem Stack.modifyAt_append (g : Layer → Layer) (M : Stack) {f : ℕ} : ∀ {P : Stack},
    P.length ≤ f → Stack.modifyAt g (P ++ M) f = P ++ Stack.modifyAt g M (f - P.length)
  | [], _ => rfl
  | a :: P, h => by
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by
        simp only [List.length_cons] at h; omega⟩
      change a :: Stack.modifyAt g (P ++ M) f = _
      rw [Stack.modifyAt_append g M (by simp only [List.length_cons] at h; omega),
        List.length_cons, Nat.add_sub_add_right]
      rfl

theorem Stack.Le.append {A B M M' : Stack} (h : A.Le B) (hl : A.length = B.length)
    (hM : M.Le M') : Stack.Le (A ++ M) (B ++ M') := by
  refine Stack.Le.of_getElem? ?_ fun i ℓ hi => ?_
  · simp only [List.length_append, hl]
    exact Nat.add_le_add_left hM.length _
  · by_cases hlt : i < A.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.getElem?_append_left (hl ▸ hlt)]
      exact h.getElem? hi
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
      rw [List.getElem?_append_right (hl ▸ Nat.le_of_not_lt hlt), ← hl]
      exact hM.getElem? hi

theorem Ctx.eq_of {Γ Γ' : Ctx} (hL : Γ.layers = Γ'.layers) (hf : Γ.focus = Γ'.focus) : Γ = Γ' := by
  obtain ⟨L, j, hj⟩ := Γ
  obtain ⟨L', j', hj'⟩ := Γ'
  dsimp only at hL hf
  subst hL hf
  rfl

/-- A new declared name. -/
def Layer.declF (T : VarType) (ℓ : Layer) : Layer := { ℓ with entries := ℓ.entries ++ [.decl T] }

theorem Layer.le_declF (T : VarType) (ℓ : Layer) : ℓ.Le (ℓ.declF T) :=
  ⟨List.prefix_append _ _, fun _ _ h => h, fun _ h => h⟩

/-- A binder opened at the fresh name, weakened first or afterwards. -/
theorem WFF.instFresh_mono_eq {X Y : Ctx} {T : VarType} (h : X.Le Y)
    (h' : (X.addEntry (.decl T)).Le (Y.addEntry (.decl T))) (hn : X.nextName = Y.nextName)
    (hwY : Y.Wf) (φ : WFF σ (X.bind 0 T) 1) :
    WFF.instFresh hwY (φ.mono (h.bind 0 T)) =
      WFF.inst (hwY.addEntry (.decl T)).2 (hwY.addEntry (.decl T)).1
        (WFF.mono (h'.bind 0 T) (WFF.mono ((X.le_addEntry _).bind 0 T) φ))
        (Term.mono h' (Term.eta T _ (X.ty_addEntry T))) := by
  unfold WFF.instFresh
  rw [WFF.mono_mono, WFF.mono_mono, Term.mono_eta]
  exact congrArg _ (Term.eta_congr T (by rw [h.focus, hn]) _ _)

/-- A proof at an equal context. -/
theorem Proves.eqCtx {Γ Γ' : Ctx} (hf : Γ.focus = Γ'.focus) (hL : Γ.layers = Γ'.layers)
    (h : Γ.Le Γ') {H : List (Hyp σ)} {φ : WFF σ Γ 0} (p : Proves Γ H φ) :
    Proves Γ' H (φ.mono h) := by
  obtain ⟨L, j, hj⟩ := Γ
  obtain ⟨L', j', hj'⟩ := Γ'
  dsimp only at hf hL
  subst hf hL
  rwa [WFF.mono_self]

/-- A layer on top of a stack, in focus. -/
def Ctx.ontop (L : Stack) (ℓ : Layer) : Ctx :=
  ⟨L ++ [ℓ], L.length, by rw [List.length_append]; exact Nat.lt_succ_self _⟩

theorem Ctx.ontop_le {L L' : Stack} {ℓ ℓ' : Layer} (h : L.Le L') (hl : L.length = L'.length)
    (hℓ : ℓ.Le ℓ') : (Ctx.ontop L ℓ).Le (Ctx.ontop L' ℓ') :=
  ⟨hl, h.append hl ⟨Nat.le_refl _, fun i hi => by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact hℓ⟩⟩

theorem Ctx.ontop_addEntry (L : Stack) (ℓ : Layer) (T : VarType) :
    (Ctx.ontop L ℓ).addEntry (.decl T) = Ctx.ontop L (ℓ.declF T) :=
  Ctx.eq_of ((Stack.modifyAt_append (Layer.declF T) [ℓ] (Nat.le_refl _)).trans (by
    rw [Nat.sub_self]; rfl)) rfl

theorem Ctx.ontop_openW (L : Stack) (ℓ : Layer) (y : VarSymb) :
    (Ctx.ontop L ℓ).openW y = Ctx.ontop L (ℓ.openF y) :=
  Ctx.eq_of ((Stack.modifyAt_append (Layer.openF y) [ℓ] (Nat.le_refl _)).trans (by
    rw [Nat.sub_self]; rfl)) rfl

theorem Ctx.ontop_nextName (L : Stack) (ℓ : Layer) :
    (Ctx.ontop L ℓ).nextName = ℓ.entries.length := by
  have h : (L ++ [ℓ])[L.length]? = some ℓ := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.mp h
  exact congrArg (fun ℓ : Layer => ℓ.entries.length) e

/-- ⭐**A layer built over a stack**, one name or one opened witness at a time. -/
inductive Layer.Built (L : Stack) : Layer → Prop where
  | empty : Layer.Built L Layer.empty
  | decl {ℓ : Layer} (T : VarType) : Layer.Built L ℓ → Layer.Built L (ℓ.declF T)
  | opn {ℓ : Layer} {y : VarSymb} (hy : ∃ X, (Ctx.ontop L ℓ).wit y = some X) :
      Layer.Built L ℓ → Layer.Built L (ℓ.openF y)

theorem Layer.Built.mono {L L' : Stack} (h : L.Le L') (hl : L.length = L'.length) {ℓ : Layer}
    (hℓ : ℓ.Built L) : ℓ.Built L' := by
  induction hℓ with
  | empty => exact .empty
  | decl T _ ih => exact .decl T ih
  | opn hy _ ih =>
      exact .opn (hy.imp fun _ hX => (Ctx.ontop_le h hl (Layer.Le.refl _)).witF hX) ih

theorem Layer.Built.wf {L : Stack} (hL : (Ctx.ontop L Layer.empty).Wf) {ℓ : Layer}
    (hℓ : ℓ.Built L) : (Ctx.ontop L ℓ).Wf := by
  induction hℓ with
  | empty => exact hL
  | decl T _ ih => rw [← Ctx.ontop_addEntry]; exact ih.addEntry _
  | opn hy _ ih => rw [← Ctx.ontop_openW]; exact ih.openW hy

theorem Layer.Built.empty_le {L : Stack} {ℓ : Layer} : (Ctx.ontop L Layer.empty).Le
    (Ctx.ontop L ℓ) := Ctx.ontop_le (Stack.Le.refl _) rfl (Layer.empty_le _)

/-! ## Packing -/

/-- A proof moved along an equality of contexts. -/
theorem Proves.castCtx {Γ Γ' : Ctx} (e : Γ = Γ') (h : Γ.Le Γ') {H : List (Hyp σ)} {φ : WFF σ Γ 0} :
    Proves Γ H φ ↔ Proves Γ' H (φ.mono h) := by
  subst e
  rw [WFF.mono_self]

/-- ⭐**What a built layer makes a formula say is said by one on the empty layer**: in every growth
    `L'` of the layers below, it is provable from them just when the formula is. -/
theorem pack {L : Stack} (hL : (Ctx.ontop L Layer.empty).Wf) {ℓ : Layer} (hℓ : ℓ.Built L) :
    ∀ ψ : WFF σ (Ctx.ontop L ℓ) 0, ∃ ψ₀ : WFF σ (Ctx.ontop L Layer.empty) 0,
      ∀ {L' : Stack} (h : L.Le L') (hl : L.length = L'.length),
        (Ctx.ontop L' Layer.empty).Wf →
        (∀ H : List (Hyp σ), HypsIn H L' →
          Proves (Ctx.ontop L' ℓ) H (ψ.mono (Ctx.ontop_le h hl (Layer.Le.refl _))) →
          Proves (Ctx.ontop L' Layer.empty) H
            (ψ₀.mono (Ctx.ontop_le h hl (Layer.Le.refl _)))) ∧
        (∀ (H : List (Hyp σ)) (Y : Ctx) (hY : (Ctx.ontop L' ℓ).Le Y), Y.Wf →
          Proves Y H (ψ₀.mono ((Ctx.ontop_le h hl (Layer.empty_le ℓ)).trans hY)) →
          Proves Y H (ψ.mono ((Ctx.ontop_le h hl (Layer.Le.refl _)).trans hY))) := by
  induction hℓ with
  | empty =>
      exact fun ψ => ⟨ψ, fun h hl _ => ⟨fun _ _ p => p, fun _ _ _ _ p => p⟩⟩
  | @decl ℓ T hℓ ih =>
      intro ψ
      have hwΓ := hℓ.wf hL
      have e := Ctx.ontop_addEntry L ℓ T
      have le₁ : (Ctx.ontop L (ℓ.declF T)).Le ((Ctx.ontop L ℓ).addEntry (.decl T)) :=
        e ▸ Ctx.Le.refl _
      let ψ' : WFF σ ((Ctx.ontop L ℓ).addEntry (.decl T)) 0 := ψ.mono le₁
      obtain ⟨ψ₀, hψ₀⟩ := ih (.all T (WFF.abs hwΓ ψ'))
      obtain ⟨⟨a₁⟩, ⟨a₂⟩⟩ := Proof.abs_iff hwΓ ψ'
      refine ⟨ψ₀, fun {L'} h hl hL' => ⟨fun H hH p => ?_, fun H Y hY hwY p => ?_⟩⟩
      · refine (hψ₀ h hl hL').1 H hH ?_
        have hΓ := Ctx.ontop_le h hl (Layer.Le.refl ℓ)
        have hwΓ' := (hℓ.mono h hl).wf hL'
        have e' := Ctx.ontop_addEntry L' ℓ T
        have hΓa : ((Ctx.ontop L ℓ).addEntry (.decl T)).Le
            ((Ctx.ontop L' ℓ).addEntry (.decl T)) := by
          rw [e, e']; exact Ctx.ontop_le h hl (Layer.Le.refl _)
        have p' : Proves ((Ctx.ontop L' ℓ).addEntry (.decl T)) H (ψ'.mono hΓa) := by
          have := (Proves.castCtx e'.symm (e' ▸ Ctx.Le.refl _)).mp p
          rw [WFF.mono_mono] at this
          rw [WFF.mono_mono]
          exact this
        obtain ⟨p'⟩ := p'
        have i := (Proof.inst_mono hΓa (hwΓ.addEntry _) (hwΓ'.addEntry _)
          (WFF.mono (((Ctx.ontop L ℓ).le_addEntry _).bind 0 T) (WFF.abs hwΓ ψ'))
          (Term.eta T _ ((Ctx.ontop L ℓ).ty_addEntry T))).2
        have ei := WFF.instFresh_mono_eq hΓ hΓa
          (by rw [Ctx.ontop_nextName, Ctx.ontop_nextName]) hwΓ' (WFF.abs hwΓ ψ')
        have a₂' := Proof.weakTo hΓa (fun _ h => by cases h) a₂
        exact ⟨.all_intro hwΓ' (Proof.cast ei.symm (.imp_elim
          (Proof.addHyps i fun _ h => by cases h)
          (.imp_elim (Proof.addHyps a₂' fun _ h => by cases h) p')))⟩
      · have hY₀ : (Ctx.ontop L' ℓ).Le Y :=
          (Ctx.ontop_le (Stack.Le.refl _) rfl (Layer.le_declF T ℓ)).trans hY
        obtain ⟨q⟩ := (hψ₀ h hl hL').2 H Y hY₀ hwY p
        have hΓa : ((Ctx.ontop L ℓ).addEntry (.decl T)).Le Y := by
          rw [e]; exact (Ctx.ontop_le h hl (Layer.Le.refl _)).trans hY
        have q₁ := Proof.all_elim hwY (Term.mono hΓa (Term.eta T _
          ((Ctx.ontop L ℓ).ty_addEntry T))) (φ := (WFF.abs hwΓ ψ').mono
            (((Ctx.ontop_le h hl (Layer.Le.refl ℓ)).trans hY₀).bind 0 T)) q
        have i := (Proof.inst_mono hΓa (hwΓ.addEntry _) hwY
          (WFF.mono (((Ctx.ontop L ℓ).le_addEntry _).bind 0 T) (WFF.abs hwΓ ψ'))
          (Term.eta T _ ((Ctx.ontop L ℓ).ty_addEntry T))).1
        rw [WFF.mono_mono] at i
        have a₁' := Proof.weakTo hΓa (fun _ h => by cases h) a₁
        have r := Proof.imp_elim (Proof.addHyps a₁' fun _ h => by cases h)
          (.imp_elim (Proof.addHyps i fun _ h => by cases h) q₁)
        exact ⟨Proof.cast (WFF.mono_mono ψ le₁ hΓa) r⟩
  | @opn ℓ y hy hℓ ih =>
      intro ψ
      have e := Ctx.ontop_openW L ℓ y
      have le₁ : (Ctx.ontop L (ℓ.openF y)).Le ((Ctx.ontop L ℓ).openW y) := e ▸ Ctx.Le.refl _
      let ψ' : WFF σ ((Ctx.ontop L ℓ).openW y) 0 := ψ.mono le₁
      obtain ⟨ψ₀, hψ₀⟩ := ih (.neg (.optx y hy ψ'.neg))
      refine ⟨ψ₀, fun {L'} h hl hL' => ⟨fun H hH p => ?_, fun H Y hY hwY p => ?_⟩⟩
      · refine (hψ₀ h hl hL').1 H hH ?_
        have hΓ := Ctx.ontop_le h hl (Layer.Le.refl ℓ)
        have e' := Ctx.ontop_openW L' ℓ y
        have p' : Proves ((Ctx.ontop L' ℓ).openW y) H (ψ'.mono (hΓ.openW y)) := by
          have := (Proves.castCtx e'.symm (e' ▸ Ctx.Le.refl _)).mp p
          rw [WFF.mono_mono] at this
          rw [WFF.mono_mono]
          exact this
        obtain ⟨p'⟩ := p'
        exact ⟨.imp_intro (.optx_elim (φ := (ψ'.mono (hΓ.openW y)).neg)
          (Proof.hyp List.mem_cons_self) (.imp_elim (Proof.hyp List.mem_cons_self)
            (Proof.lift (Proof.lift p'))))⟩
      · have hY₀ : (Ctx.ontop L' ℓ).Le Y :=
          (Ctx.ontop_le (Stack.Le.refl _) rfl (Layer.le_openF y ℓ)).trans hY
        obtain ⟨q⟩ := (hψ₀ h hl hL').2 H Y hY₀ hwY p
        have hΓY := (Ctx.ontop_le h hl (Layer.Le.refl ℓ)).trans hY₀
        have hΓa : ((Ctx.ontop L ℓ).openW y).Le Y := by
          rw [e]; exact (Ctx.ontop_le h hl (Layer.Le.refl _)).trans hY
        have ho : Y.layers.isOpened Y.focus y = true := by
          rw [← hΓa.focus]
          exact hΓa.layers.isOpened ((Ctx.ontop L ℓ).isOpened_openW_self y)
        have r : Proof σ Y H (ψ'.mono hΓa) := .or_elim (.lem (ψ'.mono hΓa))
          (Proof.hyp List.mem_cons_self) (.bot_elim rfl _ (.imp_elim (Proof.lift q)
            (Proof.optxIn (φ := ψ'.neg) hΓY hy ho hΓa (Proof.hyp List.mem_cons_self))))
        exact ⟨Proof.cast (WFF.mono_mono ψ le₁ hΓa) r⟩

/-! ## Facts as premises -/

/-- The facts of `E`, each carried to the focus, as premises of a formula. -/
def Hyp.impAll (Γ : Ctx) : (E : List (Hyp σ)) → HypsBelow E Γ → WFF σ Γ 0 → WFF σ Γ 0
  | [], _, θ => θ
  | x :: E, h, θ => .imp (Hyp.carry Γ x (h x List.mem_cons_self))
      (Hyp.impAll Γ E (fun y hy => h y (List.mem_cons_of_mem _ hy)) θ)

theorem Hyp.impAll_mono {Γ₀ Γ : Ctx} (hle : Γ₀.Le Γ) : ∀ (E : List (Hyp σ)) (h : HypsBelow E Γ₀)
    (h' : HypsBelow E Γ) (θ : WFF σ Γ₀ 0),
    WFF.mono hle (Hyp.impAll Γ₀ E h θ) = Hyp.impAll Γ E h' (θ.mono hle)
  | [], _, _, _ => rfl
  | x :: E, h, h', θ => by
      simp only [Hyp.impAll, WFF.mono]
      rw [Hyp.carry_mono hle x _ (h' x List.mem_cons_self), Hyp.impAll_mono hle E]

theorem Proves.impAll_elim {Γ : Ctx} {H : List (Hyp σ)} : ∀ {E : List (Hyp σ)}
    {h : HypsBelow E Γ} {θ : WFF σ Γ 0}, Supplied E Γ.layers H →
    Proves Γ H (Hyp.impAll Γ E h θ) → Proves Γ H θ
  | [], _, _, _, p => p
  | x :: E, h, _, S, ⟨p⟩ => by
      obtain ⟨hx, ⟨q⟩⟩ := S x List.mem_cons_self
      exact Proves.impAll_elim (E := E) (fun y hy => S y (List.mem_cons_of_mem _ hy))
        ⟨.imp_elim p (Proof.raise_intro _ _ q)⟩

theorem Proves.impAll_intro {Γ : Ctx} : ∀ {E H : List (Hyp σ)} {h : HypsBelow E Γ}
    {θ : WFF σ Γ 0}, HypsIn H Γ.layers → Proves Γ (H ++ E) θ → Proves Γ H (Hyp.impAll Γ E h θ)
  | [], H, _, _, _, p => by rwa [List.append_nil] at p
  | x :: E, H, h, θ, hH, ⟨p⟩ => by
      have hx := h x List.mem_cons_self
      have hE : HypsBelow E Γ := fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hH' : HypsIn (⟨Γ, Hyp.carry Γ x hx⟩ :: H) Γ.layers := hH.cons (Stack.Le.refl _)
      obtain ⟨q⟩ := Proves.impAll_intro (E := E) (H := ⟨Γ, Hyp.carry Γ x hx⟩ :: H) (h := hE) hH'
        (p.cutAll (H' := (⟨Γ, Hyp.carry Γ x hx⟩ :: H) ++ E) (fun y hy => by
          rcases List.mem_append.mp hy with hy | hy
          · exact hH' y hy
          · exact (hE y hy).1) fun y hy => by
          rcases List.mem_append.mp hy with hy | hy
          · exact ⟨hH y hy, Supplied.of_mem
              (List.mem_append_left _ (List.mem_cons_of_mem _ hy)) (hH y hy)⟩
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact ⟨hx.1, ⟨Proof.uncarry hx
                (Proof.hyp (List.mem_append_left _ List.mem_cons_self))⟩⟩
            · exact ⟨(hE y hy).1, Supplied.of_mem (List.mem_append_right _ hy) (hE y hy).1⟩)
      exact ⟨.imp_intro q⟩

/-! ## What a world is asked -/

theorem Stack.modifyAt_append_left (g : Layer → Layer) (M : Stack) : ∀ {P : Stack} {f : ℕ}
    (_ : f < P.length), Stack.modifyAt g (P ++ M) f = Stack.modifyAt g P f ++ M
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | a :: _, _ + 1, h => congrArg (a :: ·)
      (Stack.modifyAt_append_left g M (Nat.lt_of_succ_lt_succ h))

/-- Over its top layer, `□`'s body stack is the stack with an empty layer on top. -/
theorem Ctx.push_top {Γ : Ctx} (htop : Γ.focus + 1 = Γ.layers.length) :
    Γ.push = Ctx.ontop Γ.layers Layer.empty :=
  Ctx.eq_of (by rw [Ctx.push_layers, htop, List.take_length]; rfl) htop

/-- A world's context, below a layer put on top of it. -/
def Ctx.belowTop (Γ : Ctx) (ℓ : Layer) : Ctx :=
  ⟨Γ.layers ++ [ℓ], Γ.focus, by rw [List.length_append]; exact Nat.lt_succ_of_lt Γ.wf⟩

theorem Ctx.le_belowTop (Γ : Ctx) (ℓ : Layer) : Γ.Le (Γ.belowTop ℓ) :=
  ⟨rfl, Stack.Le.of_prefix (List.prefix_append _ _)⟩

theorem HypsIn.below {Γ : Ctx} {ℓ : Layer} {F : List (Hyp σ)} (hF : HypsIn F (Γ.layers ++ [ℓ])) :
    HypsBelow F (Ctx.ontop Γ.layers ℓ) := fun x hx =>
  ⟨hF x hx, by
    have h₁ := x.1.wf
    have h₂ := (hF x hx).length
    rw [List.length_append] at h₂
    exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h₁ h₂)⟩

/-- ⭐**What the world below is asked**: `∃x φ` says that the child's finite layer `ℓ`, with the
    formulas `F`, stays consistent when `n` comes from `x`.
    (i) If there is no such `x`, the layer is inconsistent already (`Proof.cover`).
    (ii) If the fresh name is such an `x`, `n` may come from it. -/
theorem exists_request {Γ : Ctx} (hw : Γ.Wf) (htop : Γ.focus + 1 = Γ.layers.length) {ℓ : Layer}
    (hℓ : ℓ.Built Γ.layers) {F : List (Hyp σ)} (hF : HypsIn F (Γ.layers ++ [ℓ])) {T U : VarType}
    (c : Cover 1 T U) (n : Term σ (Ctx.ontop Γ.layers ℓ) U) :
    ∃ φ : WFF σ (Γ.bind 0 T) 1,
      Proves (Ctx.ontop Γ.layers ℓ) (⟨Γ, .neg (.ex T φ)⟩ :: F) .bot ∧
      ∀ (Y : Ctx) (h : (Γ.addEntry (.decl T)).Le Y) (_ : Y.focus + 1 = Y.layers.length)
        (_ : Y.Wf) (H : List (Hyp σ)) (_ : HypsIn H Y.layers)
        (ho : (Ctx.ontop Y.layers ℓ).layers.ref (.root Γ.newRoot) = some T)
        (hl : Γ.focus + 1 = (Ctx.ontop Y.layers ℓ).focus)
        (hle : (Ctx.ontop Γ.layers ℓ).Le (Ctx.ontop Y.layers ℓ)),
        Proves (Ctx.ontop Y.layers ℓ) (H ++ F)
          (.neg (c.says (.root Γ.newRoot) ho hl (Term.mono hle n))) →
        Proves Y H (.neg ((WFF.instFresh hw φ).mono h)) := by
  let X := Γ.addEntry (.decl T)
  have hwX : X.Wf := hw.addEntry _
  have hXlen : Γ.layers.length = X.layers.length := by
    rw [Ctx.addEntry_layers, Stack.length_modifyAt]
  have htopX : X.focus + 1 = X.layers.length := htop.trans hXlen
  have hΓX : Γ.Le X := Γ.le_addEntry _
  have hΔ : (Ctx.ontop Γ.layers ℓ).Le (Ctx.ontop X.layers ℓ) :=
    Ctx.ontop_le hΓX.layers hXlen (Layer.Le.refl _)
  have hoX : (Ctx.ontop X.layers ℓ).layers.ref (.root Γ.newRoot) = some T :=
    (X.le_belowTop ℓ).layers.ref _ (Ctx.ty_iff.mp (Γ.ty_addEntry T)).2
  have hFX : HypsBelow F (Ctx.ontop X.layers ℓ) :=
    HypsIn.below (hF.mono hΔ.layers)
  let sy : WFF σ (Ctx.ontop X.layers ℓ) 0 :=
    c.says (.root Γ.newRoot) hoX htopX (Term.mono hΔ n)
  have hpe := Ctx.push_top htopX
  have hwE : (Ctx.ontop X.layers Layer.empty).Wf := hpe ▸ hwX.push
  obtain ⟨ψ₀, hψ₀⟩ := pack hwE (hℓ.mono hΓX.layers hXlen) (Hyp.impAll _ F hFX sy.neg)
  have hp : (Ctx.ontop X.layers Layer.empty).Le X.push := hpe ▸ Ctx.Le.refl _
  let bx : WFF σ X 0 := .neg (.box (ψ₀.mono hp))
  obtain ⟨⟨a₁⟩, ⟨a₂⟩⟩ := Proof.abs_iff hw bx
  refine ⟨WFF.abs hw bx, ?_, fun Y hY htopY hwY H hH ho hl hle p => ?_⟩
  · -- `cover` at the world's layer
    let W := Γ.belowTop ℓ
    have hW : W.focus + 1 < W.layers.length := by
      change Γ.focus + 1 < (Γ.layers ++ [ℓ]).length
      rw [List.length_append, htop]; exact Nat.lt_succ_self _
    have hwW : W.Wf := by
      have := hℓ.wf (Ctx.push_top htop ▸ hw.push)
      exact this
    have hr : (Ctx.ontop Γ.layers ℓ).Le (W.raise 1 hW) := ⟨htop.symm, Stack.Le.refl _⟩
    let Z := W.addEntry (.decl T)
    have hwZ : Z.Wf := hwW.addEntry _
    have eZ : Z.layers = X.layers ++ [ℓ] :=
      Stack.modifyAt_append_left (Layer.declF T) [ℓ] Γ.wf
    have hXZ : X.Le Z := ⟨rfl, by rw [eZ]; exact (X.le_belowTop ℓ).layers⟩
    have hΓZ : Γ.Le Z := hΓX.trans hXZ
    let V := Z.raise 1 (Ctx.raise_addEntry_lt hW _)
    have hwV : V.Wf := hwZ
    have hV : (Ctx.ontop X.layers ℓ).Le V :=
      ⟨htopX.symm, by change Stack.Le _ Z.layers; rw [eZ]; exact Stack.Le.refl _⟩
    have eN : W.nextName = Γ.nextName := by
      have h : (Γ.layers ++ [ℓ])[Γ.focus]? = Γ.layers[Γ.focus]? :=
        List.getElem?_append_left Γ.wf
      have h' := (List.getElem?_eq_getElem W.wf).symm.trans
        (h.trans (List.getElem?_eq_getElem Γ.wf))
      exact congrArg (fun ℓ : Layer => ℓ.entries.length) (Option.some.inj h')
    have efact : c.fact hW (Term.mono hr n) = sy.mono hV := by
      have hoV := hV.layers.ref _ hoX
      rw [c.says_mono hV _ _ _ _ hoV rfl, Term.mono_mono]
      have gen : ∀ (N : ℕ) (_ : N = W.nextName)
          (ho : V.layers.ref (.root ⟨Γ.focus, .free N⟩) = some T),
          c.fact hW (Term.mono hr n) = c.says (Δ := V) (.root ⟨Γ.focus, .free N⟩) ho rfl
            (Term.mono (hΔ.trans hV) n) := by
        rintro _ rfl ho
        unfold Cover.fact
        rw [Term.mono_mono]
        rfl
      exact gen _ eN.symm hoV
    let G : List (Hyp σ) := ⟨V, c.fact hW (Term.mono hr n)⟩ ::
      ⟨Γ, .neg (.ex T (WFF.abs hw bx))⟩ :: F
    have hFV : HypsBelow F V := fun x hx =>
      ⟨(hFX x hx).1.trans hV.layers, hV.focus ▸ (hFX x hx).2⟩
    -- the fresh name is as asked
    have r : Proves Z G (bx.mono hXZ) := by
      let G' : List (Hyp σ) := ⟨Z, .box ((ψ₀.mono hp).mono hXZ.push)⟩ :: G
      have q := Proof.box_elim_one (Γ := Z) (H := G') (Ctx.raise_addEntry_lt hW _) hwZ.1
        (Proof.hyp List.mem_cons_self)
      have q' := (hψ₀ (Stack.Le.refl _) rfl hwE).2 G' V hV hwV
        ⟨Proof.cast (by rw [WFF.mono_mono, WFF.mono_mono]) q⟩
      rw [Hyp.impAll_mono _ F hFX hFV] at q'
      obtain ⟨q'⟩ := q'.impAll_elim fun x hx => ⟨(hFX x hx).1.trans hV.layers, Supplied.of_mem
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) _⟩
      exact ⟨.imp_intro (.bot_elim (Γ := Z) (Γ' := V) rfl .bot (.imp_elim q' (Proof.cast
        (efact.trans (by rfl)) (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))))⟩
    obtain ⟨r⟩ := r
    have a₂' := Proof.weakTo hXZ (fun _ h => by cases h) a₂
    have i := (Proof.inst_mono hXZ hwX hwZ (WFF.mono (hΓX.bind 0 T) (WFF.abs hw bx))
      (Term.eta T _ (Γ.ty_addEntry T))).2
    rw [WFF.mono_mono] at i
    have r' := Proof.ex_intro hwZ _ (Proof.imp_elim (Proof.addHyps i fun _ h => by cases h)
      (.imp_elim (Proof.addHyps a₂' fun _ h => by cases h) r))
    have b : Proof σ W (⟨Γ, .neg (.ex T (WFF.abs hw bx))⟩ :: F) .bot :=
      .cover hwW c hW (Term.mono hr n) (.imp_elim
        (.ax (List.mem_cons_of_mem _ List.mem_cons_self) hΓZ) r')
    exact ⟨.bot_elim (Γ := Ctx.ontop Γ.layers ℓ) (Γ' := W) rfl .bot b⟩
  · have hXl : X.layers.length = Y.layers.length :=
      htopX.symm.trans ((congrArg (· + 1) hY.focus).trans htopY)
    have hΔY : (Ctx.ontop X.layers ℓ).Le (Ctx.ontop Y.layers ℓ) :=
      Ctx.ontop_le hY.layers hXl (Layer.Le.refl _)
    have hpY := Ctx.push_top htopY
    have e : sy.neg.mono hΔY = .neg (c.says (.root Γ.newRoot) ho hl (Term.mono hle n)) := by
      change WFF.neg (sy.mono hΔY) = _
      rw [c.says_mono hΔY _ _ _ _ ho hl, Term.mono_mono]
    have q := (hψ₀ hY.layers hXl (hpY ▸ hwY.push)).1 H hH (by
      rw [Hyp.impAll_mono _ F hFX (fun x hx => ⟨(hFX x hx).1.trans hΔY.layers,
        hΔY.focus ▸ (hFX x hx).2⟩)]
      refine Proves.impAll_intro (hH.mono (Y.le_belowTop ℓ).layers) ?_
      rw [← e] at p
      exact p)
    have hb : (Ctx.ontop Y.layers Layer.empty).Le Y.push := hpY ▸ Ctx.Le.refl _
    obtain ⟨q⟩ := (Proves.castCtx hpY.symm hb).mp q
    have q' : Proof σ Y H (.box ((ψ₀.mono hp).mono hY.push)) :=
      .box_intro htopY (Proof.cast (by rw [WFF.mono_mono, WFF.mono_mono]) q)
    have a₁' := Proof.weakTo hY (fun _ h => by cases h) a₁
    exact ⟨.imp_intro (.imp_elim (.imp_elim (Proof.addHyps a₁' fun _ h => by cases h)
      (Proof.hyp List.mem_cons_self)) (Proof.lift q'))⟩

end V13
