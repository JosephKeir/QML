import QML.QML_v13_SubstId
import QML.QML_v13_Eta

/-!
# QML v13 — composing substitutions

⭐`WFF.subst_comp`: substituting by `θ` and then by `κ` is substituting by `θ'`, when `θ'` is `κ`
after `θ` on every typed root (`Subst.CompOn`).  "`κ` after `θ`" is read entry by entry
(`SubE.Comp`): an address `w` goes to `κ`'s entry at `w`; a term (or a witness read through a body)
stays, where `κ` is the identity on its context (`Subst.IdOn`).  That covers what the quantifier
cases of Leibniz need: a binder instantiated after a substitution under it.

As v12m's `subst_comp`, without homes, annotations or witness entries.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- A root of a stack with a type (declared, or a witness root). -/
def Stack.RootTyped (L : Stack) (r : Root) : Prop :=
  ∃ U, L.decl r = some U ∨ L.wit (.root r) = some U

/-- `κ` sends every typed root of the stack to itself. -/
def Subst.IdOn (κ : Subst σ) (L : Stack) : Prop :=
  ∀ r : Root, L.RootTyped r → κ.root r = .ren (.root r)

/-- ⭐**`e'` is `κ` after `e`.** -/
def SubE.Comp (κ : Subst σ) : SubE σ → SubE σ → Prop
  | .ren w, e' => e' = κ.at w
  | .tm Δ₀ T t, e' => e' = .tm Δ₀ T t ∧ κ.IdOn Δ₀.layers
  | .body z Δ₀ T b, e' => e' = .body z Δ₀ T b ∧ κ.IdOn Δ₀.layers ∧ κ.at z = .ren z
  | .absent, e' => e' = .absent
  | .hide, e' => e' = .hide

/-- ⭐**`θ'` is `κ` after `θ`** on the typed roots of the stack. -/
def Subst.CompOn (κ θ θ' : Subst σ) (L : Stack) : Prop :=
  ∀ r : Root, L.RootTyped r → SubE.Comp κ (θ.root r) (θ'.root r)

/-! ## Typed roots under the formers -/

theorem Stack.RootTyped.of_push {L : Stack} {f : ℕ} (hf : f < L.length) {r : Root}
    (h : Stack.RootTyped (L.take (f + 1) ++ [Layer.empty]) r) : L.RootTyped r := by
  obtain ⟨U, hU | hU⟩ := h
  · exact ⟨U, Or.inl (Stack.decl_push hf hU).2⟩
  · exact ⟨U, Or.inr (Stack.wit_root_push hf hU).2⟩

theorem Stack.RootTyped.of_openAt {L : Stack} {j : ℕ} {y : VarSymb} {r : Root}
    (h : (L.openAt j y).RootTyped r) : L.RootTyped r := by
  obtain ⟨U, hU⟩ := h
  rw [Stack.decl_openAt, Stack.wit_root_openAt] at hU
  exact ⟨U, hU⟩

theorem Stack.RootTyped.of_le {L L' : Stack} (hle : L.Le L') {r : Root} (h : L.RootTyped r) :
    L'.RootTyped r := by
  obtain ⟨U, hU | hU⟩ := h
  · exact ⟨U, Or.inl (hle.decl hU)⟩
  · exact ⟨U, Or.inr (hle.wit _ hU)⟩

/-- Fresh layers declare nothing. -/
theorem Stack.RootTyped.of_append {L : Stack} {d : ℕ} {r : Root}
    (h : Stack.RootTyped (L ++ List.replicate d Layer.empty) r) : L.RootTyped r := by
  have key : ∀ j : ℕ, (L ++ List.replicate d Layer.empty)[j]? = L[j]? ∨
      ∀ ℓ, (L ++ List.replicate d Layer.empty)[j]? = some ℓ → ℓ = Layer.empty := fun j => by
    by_cases hj : j < L.length
    · exact Or.inl (List.getElem?_append_left hj)
    · refine Or.inr fun ℓ hℓ => ?_
      rw [List.getElem?_append_right (Nat.le_of_not_lt hj), List.getElem?_replicate] at hℓ
      split_ifs at hℓ
      exact (Option.some.inj hℓ).symm
  obtain ⟨j, n | e⟩ := r <;> obtain ⟨U, hU⟩ := h <;> refine ⟨U, ?_⟩ <;>
    simp only [Stack.decl, Stack.wit] at hU ⊢ <;> rcases key j with hk | hk
  · rwa [hk] at hU
  · cases hℓ : (L ++ List.replicate d Layer.empty)[j]? with
    | none => rw [hℓ] at hU; simp at hU
    | some ℓ => rw [hℓ, hk ℓ hℓ] at hU; simp [Layer.empty] at hU
  · rwa [hk] at hU
  · cases hℓ : (L ++ List.replicate d Layer.empty)[j]? with
    | none => rw [hℓ] at hU; simp at hU
    | some ℓ => rw [hℓ, hk ℓ hℓ] at hU; simp [Layer.empty] at hU

theorem Subst.IdOn.pushN {κ : Subst σ} {Γ : Ctx} (h : κ.IdOn Γ.layers) (d : ℕ) :
    κ.IdOn (Γ.pushN d).layers :=
  fun _ hr => h _ (Stack.RootTyped.of_le (Stack.take_le _ _) (Stack.RootTyped.of_append hr))

theorem Subst.IdOn.push {κ : Subst σ} {Γ : Ctx} (h : κ.IdOn Γ.layers) : κ.IdOn Γ.push.layers :=
  fun r hr => h r (by rw [Ctx.push_layers] at hr; exact hr.of_push Γ.wf)

theorem Subst.IdOn.openW {κ : Subst σ} {Γ : Ctx} (h : κ.IdOn Γ.layers) (y : VarSymb) :
    κ.IdOn (Γ.openW y).layers :=
  fun r hr => h r (by rw [Ctx.openW_layers] at hr; exact hr.of_openAt)

theorem Subst.IdOn.at {κ : Subst σ} {L : Stack} (h : κ.IdOn L) {v : VarSymb}
    (hv : ∃ T, L.ref v = some T ∨ L.wit v = some T) : κ.at v = .ren v :=
  Subst.at_eq_ren h hv

/-! ## Steps keep the composition -/

/-- A term's steps keep "`κ` after": they are terms (or bodies) of contexts built from its own. -/
theorem SubE.comp_projTm {κ : Subst σ} {Δ₀ : Ctx} (hid : κ.IdOn Δ₀.layers) {T : VarType}
    (t : Term σ Δ₀ T) (s : Step) :
    SubE.Comp κ (SubE.projTm Δ₀ T t s) (SubE.projTm Δ₀ T t s) := by
  unfold SubE.projTm
  split
  · exact ⟨rfl, hid⟩
  · exact ⟨rfl, hid⟩
  · split_ifs
    · exact ⟨rfl, hid.pushN _⟩
    · rfl
  · rename_i y hy _ d
    split_ifs with hd
    · obtain ⟨X, hX⟩ := hy
      exact ⟨rfl, (hid.pushN _).openW _, (hid.pushN d).at
        ⟨_, Or.inr (Ctx.wit_iff.mp ((Δ₀.push_moves_pushN hd).witF hX)).2⟩⟩
    · rfl
  · rfl

/-- ⭐**Steps keep "`κ` after".** -/
theorem SubE.Comp.proj {κ : Subst σ} {e e' : SubE σ} (h : SubE.Comp κ e e') (s : Step) :
    SubE.Comp κ (e.proj s) (e'.proj s) := by
  cases e with
  | ren w => rw [show e' = κ.at w from h]; rfl
  | tm Δ₀ T t => obtain ⟨rfl, hid⟩ := h; exact SubE.comp_projTm hid t s
  | body z Δ₀ T t => obtain ⟨rfl, hid, -⟩ := h; exact SubE.comp_projTm hid t s
  | absent => rw [show e' = .absent from h]; rfl
  | hide => rw [show e' = .hide from h]; rfl

/-- "`κ` after", at every typed address. -/
theorem Subst.CompOn.at {κ θ θ' : Subst σ} {L : Stack} (hc : κ.CompOn θ θ' L) :
    ∀ (v : VarSymb), (∃ T, L.ref v = some T ∨ L.wit v = some T) →
      SubE.Comp κ (θ.at v) (θ'.at v)
  | .root r, ⟨T, hT⟩ => hc r (by
      rcases hT with hT | hT
      · exact Stack.ref_rt hT
      · exact Stack.wit_rt hT)
  | .step u s, ⟨T, hT⟩ => by
      have hu : ∃ U, L.ref u = some U := by
        rcases hT with hT | hT
        · obtain ⟨U, hU, -⟩ := Stack.ref_step_iff.mp hT
          exact ⟨U, hU⟩
        · obtain ⟨-, -, A, hA, -⟩ := Stack.wit_step_iff.mp hT
          exact ⟨_, hA⟩
      obtain ⟨U, hU⟩ := hu
      exact (hc.at u ⟨U, Or.inl hU⟩).proj s

/-! ## Base terms -/

/-- ⭐**A value entry's base term, substituted, is the composed entry's.** -/
theorem SubE.comp_toVar {κ : Subst σ} {Δ Ω : Ctx} (hf : Δ.focus = Ω.focus)
    (hκ : κ.Ok Δ.layers Ω.layers) :
    ∀ (e e' : SubE σ), SubE.Comp κ e e' → ∀ (he : e.Fits Δ.layers Δ.focus .Var)
      (he' : e'.Fits Ω.layers Ω.focus .Var),
      Term.subst κ hf hκ (e.toVar Δ he) = e'.toVar Ω he'
  | .ren w, e', hc, he, he' => by
      change e' = κ.at w at hc
      subst hc
      exact SubE.toVar_congr rfl _ _
  | .tm Δ₀ U t, e', hc, he, he' => by
      obtain ⟨rfl, hid⟩ := hc
      obtain ⟨rfl, hA⟩ := he
      obtain ⟨_, hA'⟩ := he'
      exact Term.subst_mono_id ⟨hA.1, hA.2.trans (Stack.take_le _ _)⟩
        ⟨hA'.1, hA'.2.trans (Stack.take_le _ _)⟩ hf hκ hid t
  | .body z Δ₀ U t, e', hc, he, he' => by
      obtain ⟨rfl, hid, -⟩ := hc
      obtain ⟨rfl, hA, -⟩ := he
      obtain ⟨_, hA', _⟩ := he'
      exact Term.subst_mono_id ⟨hA.1, hA.2.trans (Stack.take_le _ _)⟩
        ⟨hA'.1, hA'.2.trans (Stack.take_le _ _)⟩ hf hκ hid t
  | .absent, _, _, he, _ => he.elim
  | .hide, _, _, he, _ => he.elim

/-- `diatm` depends on its witness as a function of it. -/
theorem Term.diatm_congr {Ω : Ctx} {A : VarType} {W₁ W₂ : VarSymb} (hw : W₁ = W₂)
    (p₁ : ∃ X, Ω.push.wit W₁ = some X) (p₂ : ∃ X, Ω.push.wit W₂ = some X)
    (G : (W : VarSymb) → W = W₂ → Term σ (Ω.push.openW W) A) :
    Term.diatm W₁ p₁ (G W₁ hw) = Term.diatm W₂ p₂ (G W₂ rfl) := by
  subst hw
  rfl

/-- The composed witness. -/
theorem SubE.Comp.wIdx {κ : Subst σ} {e e' : SubE σ} (h : SubE.Comp κ e e')
    (he : e.isWit = true) : (κ.at e.wIdx).wIdx = e'.wIdx := by
  cases e with
  | ren w => change e' = κ.at w at h; rw [h]; rfl
  | body z Δ₀ U t =>
      obtain ⟨rfl, -, hz⟩ := h
      change (κ.at z).wIdx = z
      rw [hz]
      rfl
  | tm _ _ _ => cases he
  | absent => cases he
  | hide => cases he

/-! ## Terms -/

mutual
  theorem Func.subst_comp {κ θ θ' : Subst σ} {Γ Δ Ω : Ctx}
      (hf₁ : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (hf₂ : Δ.focus = Ω.focus)
      (hκ : κ.Ok Δ.layers Ω.layers) (hf₃ : Γ.focus = Ω.focus) (hθ' : θ'.Ok Γ.layers Ω.layers)
      (hc : κ.CompOn θ θ' Γ.layers) :
      {n : ℕ} → (g : Func σ Γ n) →
        Func.subst κ hf₂ hκ (Func.subst θ hf₁ hθ g) = Func.subst θ' hf₃ hθ' g
    | _, .F _ => rfl
    | _, .eval g t => by
        simp only [Func.subst]
        rw [Func.subst_comp hf₁ hθ hf₂ hκ hf₃ hθ' hc g, Term.subst_comp hf₁ hθ hf₂ hκ hf₃ hθ' hc t]

  /-- ⭐**Substituting by `θ` then `κ` is substituting by `κ` after `θ`.** -/
  theorem Term.subst_comp {κ θ θ' : Subst σ} {Γ Δ Ω : Ctx}
      (hf₁ : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (hf₂ : Δ.focus = Ω.focus)
      (hκ : κ.Ok Δ.layers Ω.layers) (hf₃ : Γ.focus = Ω.focus) (hθ' : θ'.Ok Γ.layers Ω.layers)
      (hc : κ.CompOn θ θ' Γ.layers) :
      {T : VarType} → (t : Term σ Γ T) →
        Term.subst κ hf₂ hκ (Term.subst θ hf₁ hθ t) = Term.subst θ' hf₃ hθ' t
    | _, .var v hv =>
        SubE.comp_toVar hf₂ hκ _ _ (hc.at v ⟨_, Or.inl (Ctx.ty_iff.mp hv).2⟩) _ _
    | _, .func f => by
        simp only [Term.subst]
        rw [Func.subst_comp hf₁ hθ hf₂ hκ hf₃ hθ' hc f]
    | _, .unit => rfl
    | _, .pair s t => by
        simp only [Term.subst]
        rw [Term.subst_comp hf₁ hθ hf₂ hκ hf₃ hθ' hc s, Term.subst_comp hf₁ hθ hf₂ hκ hf₃ hθ' hc t]
    | _, .boxtm t => by
        simp only [Term.subst]
        congr 1
        exact Term.subst_comp _ (hθ.ctxPush hf₁) _ (hκ.ctxPush hf₂) _ (hθ'.ctxPush hf₃)
          (fun r hr => hc r (by rw [Ctx.push_layers] at hr; exact hr.of_push Γ.wf)) t
    | _, .diatm y hy t => by
        obtain ⟨X, hX⟩ := hy
        have hcp : κ.CompOn θ θ' Γ.push.layers := fun r hr => hc r (by
          rw [Ctx.push_layers] at hr; exact hr.of_push Γ.wf)
        have hw : (κ.at (θ.at y).wIdx).wIdx = (θ'.at y).wIdx :=
          (hcp.at y ⟨_, Or.inr (Ctx.wit_iff.mp hX).2⟩).wIdx (hθ.isWit_push hf₁ hX)
        simp only [Term.subst]
        have hc' : κ.CompOn θ θ' (Γ.push.openW y).layers := fun r hr => hc r (by
          rw [Ctx.openW_layers, Ctx.push_layers] at hr
          exact hr.of_openAt.of_push Γ.wf)
        refine (congrArg (Term.diatm _ _) (Term.subst_comp _ _ _ _ _ ?_ hc' t)).trans
          (Term.diatm_congr hw _ _ fun W hW => Term.subst θ' (Δ := Ω.push.openW W)
            (by simp only [Ctx.openW, Ctx.modifyFocus, Ctx.push, hf₃])
            (by subst hW; exact hθ'.ctxDia hf₃ ⟨X, hX⟩) t)
        · rw [hw]; exact hθ'.ctxDia hf₃ ⟨X, hX⟩
end

theorem Rel.subst_comp {κ θ θ' : Subst σ} {Γ Δ Ω : Ctx}
    (hf₁ : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (hf₂ : Δ.focus = Ω.focus)
    (hκ : κ.Ok Δ.layers Ω.layers) (hf₃ : Γ.focus = Ω.focus) (hθ' : θ'.Ok Γ.layers Ω.layers)
    (hc : κ.CompOn θ θ' Γ.layers) :
    {n : ℕ} → (ρ : Rel σ Γ n) → Rel.subst κ hf₂ hκ (Rel.subst θ hf₁ hθ ρ) = Rel.subst θ' hf₃ hθ' ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.subst]
      rw [Rel.subst_comp hf₁ hθ hf₂ hκ hf₃ hθ' hc ρ, Term.subst_comp hf₁ hθ hf₂ hκ hf₃ hθ' hc t]

/-! ## `◇⁰` by the kind of the witness's entry -/

/-- `◇⁰_y` on a witness's image (a witness, or one read through a body): kept. -/
theorem WFF.subst_optx_wit (θ : Subst σ) {Γ Δ : Ctx} {d d' : ℕ}
    (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (hs : Γ.layers.BndBelow d)
    (ht : Δ.layers.BndBelow d') (y : VarSymb) (hy : ∃ X, Γ.wit y = some X)
    (φ : WFF σ (Γ.openW y) d) {z : VarSymb} (hz : ∃ X, Δ.wit z = some X)
    (hθ' : θ.Ok (Γ.openW y).layers (Δ.openW z).layers)
    (he : θ.at y = .ren z ∨ ∃ Δ₀ U b, θ.at y = .body z Δ₀ U b) :
    WFF.subst θ hf hθ hs ht (.optx y hy φ) =
      .optx z hz (WFF.subst θ (Γ := Γ.openW y) (Δ := Δ.openW z) hf hθ' (hs.openAt _ _)
        (ht.openAt _ _) φ) := by
  rw [WFF.subst]
  split <;> rename_i he' <;> rcases he with he | ⟨Δ₀, U, b, he⟩ <;> rw [he] at he' <;>
    first | (cases he'; rfl) | (cases he')

/-- `◇⁰_y` on a present value: dropped. -/
theorem WFF.subst_optx_val (θ : Subst σ) {Γ Δ : Ctx} {d d' : ℕ}
    (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (hs : Γ.layers.BndBelow d)
    (ht : Δ.layers.BndBelow d') (y : VarSymb) (hy : ∃ X, Γ.wit y = some X)
    (φ : WFF σ (Γ.openW y) d) (hθ' : θ.Ok (Γ.openW y).layers Δ.layers)
    (he : ∃ Δ₀ U t, θ.at y = .tm Δ₀ U t) :
    WFF.subst θ hf hθ hs ht (.optx y hy φ) =
      WFF.subst θ (Γ := Γ.openW y) (Δ := Δ) hf hθ' (hs.openAt _ _) ht φ := by
  obtain ⟨Δ₀, U, t, he⟩ := he
  rw [WFF.subst]
  split <;> rename_i he' <;> rw [he] at he' <;> cases he'

/-- `◇⁰_y` on an absent value: `⊥`. -/
theorem WFF.subst_optx_absent (θ : Subst σ) {Γ Δ : Ctx} {d d' : ℕ}
    (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (hs : Γ.layers.BndBelow d)
    (ht : Δ.layers.BndBelow d') (y : VarSymb) (hy : ∃ X, Γ.wit y = some X)
    (φ : WFF σ (Γ.openW y) d) (he : θ.at y = .absent) :
    WFF.subst θ hf hθ hs ht (.optx y hy φ) = .bot := by
  rw [WFF.subst]
  split <;> rename_i he' <;> rw [he] at he' <;> cases he'

/-- Into `◇⁰_y` where `y`'s image is a given witness entry. -/
theorem Subst.Ok.ctxOpenW_eq {θ : Subst σ} {Γ Δ : Ctx}
    (hθ : θ.Ok Γ.layers Δ.layers) (hf : Γ.focus = Δ.focus) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) {e : SubE σ}
    (he : θ.at y = e) (hw : e.isWit = true) :
    θ.Ok (Γ.openW y).layers (Δ.openW e.wIdx).layers := by
  subst he
  exact hθ.ctxOpenW hf hy hw

/-! ## Composition under the formers -/

/-- A typed root of a stack with slots below `d'` is not the slot `d'`, so `κ.under` agrees with
    `κ` there. -/
theorem Subst.under_root_typed {κ : Subst σ} {L : Stack} {d' : ℕ} (ht : L.BndBelow d')
    {r : Root} (hr : L.RootTyped r) (j d'' : ℕ) : (κ.under j d' d'').root r = κ.root r := by
  simp only [Subst.under]
  rw [if_neg (ht.ne_slot hr j)]

theorem Subst.under_at_typed {κ : Subst σ} {L : Stack} {d' : ℕ} (ht : L.BndBelow d')
    {v : VarSymb} (hv : ∃ T, L.ref v = some T ∨ L.wit v = some T) (j d'' : ℕ) :
    (κ.under j d' d'').at v = κ.at v := by
  refine Subst.at_congr v (Subst.under_root_typed ht ?_ j d'')
  obtain ⟨T, hT | hT⟩ := hv
  · exact Stack.ref_rt hT
  · exact Stack.wit_rt hT

/-- "`κ` after" survives a binder at the target, for entries fitting the target. -/
theorem SubE.Comp.under {κ : Subst σ} {L : Stack} {d' : ℕ} (ht : L.BndBelow d') {j : ℕ}
    {e e' : SubE σ} (hc : SubE.Comp κ e e') {T : VarType} (hfit : e.Fits L j T ∨ e.FitsW L j T)
    (i d'' : ℕ) : SubE.Comp (κ.under i d' d'') e e' := by
  have idOn : ∀ {Δ₀ : Ctx}, Stack.Le Δ₀.layers L → κ.IdOn Δ₀.layers →
      (κ.under i d' d'').IdOn Δ₀.layers := fun hle hid r hr => by
    rw [Subst.under_root_typed ht (hr.of_le hle)]
    exact hid r hr
  cases e with
  | ren w =>
      change e' = κ.at w at hc
      change e' = (κ.under i d' d'').at w
      rw [hc, Subst.under_at_typed ht (j := i) (d'' := d'')]
      rcases hfit with ⟨-, hw⟩ | ⟨-, hw⟩
      · exact ⟨T, Or.inl ((Stack.take_le L _).ref w hw)⟩
      · exact ⟨T, Or.inr ((Stack.take_le L _).wit w hw)⟩
  | tm Δ₀ U t =>
      obtain ⟨rfl, hid⟩ := hc
      refine ⟨rfl, idOn ?_ hid⟩
      rcases hfit with ⟨-, hA⟩ | ⟨-, hA⟩ <;> exact hA.2.trans (Stack.take_le _ _)
  | body z Δ₀ U t =>
      obtain ⟨rfl, hid, hz⟩ := hc
      rcases hfit with ⟨-, hA, Z, hZ⟩ | ⟨-, -, ⟨Z, hZ⟩, hA⟩
      · refine ⟨rfl, idOn (hA.2.trans (Stack.take_le _ _)) hid, ?_⟩
        rw [Subst.under_at_typed ht ⟨Z, Or.inl ((Stack.take_le _ _).ref z hZ)⟩]
        exact hz
      · refine ⟨rfl, fun r hr => ?_, ?_⟩
        · have hle := hA.2.trans (Stack.take_le _ _)
          rw [Subst.under_root_typed ht (hr.of_le hle).of_openAt]
          exact hid r hr
        · rw [Subst.under_at_typed ht ⟨Z, Or.inr ((Stack.take_le _ _).wit z hZ)⟩]
          exact hz
  | absent => exact hc
  | hide => exact hc

/-- ⭐**"`κ` after" passes under a binder.** -/
theorem Subst.CompOn.under {κ θ θ' : Subst σ} {Γ Δ : Ctx} (hf₁ : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) (hc : κ.CompOn θ θ' Γ.layers) {d d' d'' : ℕ} (T : VarType)
    (ht : Δ.layers.BndBelow d') :
    (κ.under Δ.focus d' d'').CompOn (θ.under Γ.focus d d') (θ'.under Γ.focus d d'')
      (Γ.bind d T).layers := by
  intro r hr
  by_cases hrs : r = ⟨Γ.focus, .bnd d⟩
  · subst hrs
    simp only [Subst.under, if_true]
    change SubE.ren (.root ⟨Γ.focus, .bnd d''⟩) = (κ.under Δ.focus d' d'').root _
    simp only [Subst.under, hf₁, if_true]
  · simp only [Subst.under, if_neg hrs]
    obtain ⟨U, hU⟩ := hr
    rw [Ctx.bind_layers, Stack.decl_bindAt_ne hrs, Stack.wit_root_bindAt] at hU
    have hc' := hc r ⟨U, hU⟩
    rcases hU with hU | hU
    · exact SubE.Comp.under ht hc' (Or.inl (hθ.decl r U hU)) Δ.focus d''
    · exact SubE.Comp.under ht hc' (Or.inr (hθ.wroot r U hU)) Δ.focus d''

/-- ⭐**Substituting a formula by `θ` then `κ` is substituting it by `κ` after `θ`.** -/
theorem WFF.subst_comp {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    ∀ {κ θ θ' : Subst σ} {Δ Ω : Ctx} {d' d'' : ℕ} (hf₁ : Γ.focus = Δ.focus)
      (hθ : θ.Ok Γ.layers Δ.layers) (hf₂ : Δ.focus = Ω.focus) (hκ : κ.Ok Δ.layers Ω.layers)
      (hf₃ : Γ.focus = Ω.focus) (hθ' : θ'.Ok Γ.layers Ω.layers) (hs : Γ.layers.BndBelow d)
      (ht : Δ.layers.BndBelow d') (hu : Ω.layers.BndBelow d''),
      κ.CompOn θ θ' Γ.layers →
      WFF.subst κ hf₂ hκ ht hu (WFF.subst θ hf₁ hθ hs ht φ) = WFF.subst θ' hf₃ hθ' hs hu φ := by
  induction φ with
  | atom ρ =>
      intro κ θ θ' Δ Ω d' d'' hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc
      simp only [WFF.subst]
      rw [Rel.subst_comp hf₁ hθ hf₂ hκ hf₃ hθ' hc]
  | eq s t =>
      intro κ θ θ' Δ Ω d' d'' hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc
      simp only [WFF.subst]
      rw [Term.subst_comp hf₁ hθ hf₂ hκ hf₃ hθ' hc, Term.subst_comp hf₁ hθ hf₂ hκ hf₃ hθ' hc]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ ihφ ihψ =>
      intro κ θ θ' Δ Ω d' d'' hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc
      simp only [WFF.subst]
      rw [ihφ hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc, ihψ hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc]
  | or φ ψ ihφ ihψ =>
      intro κ θ θ' Δ Ω d' d'' hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc
      simp only [WFF.subst]
      rw [ihφ hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc, ihψ hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc]
  | imp φ ψ ihφ ihψ =>
      intro κ θ θ' Δ Ω d' d'' hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc
      simp only [WFF.subst]
      rw [ihφ hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc, ihψ hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc]
  | @all Γ d T φ ih =>
      intro κ θ θ' Δ Ω d' d'' hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc
      simp only [WFF.subst]
      congr 1
      exact ih _ (hθ.ctxUnder hf₁ T hs ht) _ (hκ.ctxUnder hf₂ T ht hu) _
        (hθ'.ctxUnder hf₃ T hs hu) _ _ _ (hc.under hf₁ hθ T ht)
  | @ex Γ d T φ ih =>
      intro κ θ θ' Δ Ω d' d'' hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc
      simp only [WFF.subst]
      congr 1
      exact ih _ (hθ.ctxUnder hf₁ T hs ht) _ (hκ.ctxUnder hf₂ T ht hu) _
        (hθ'.ctxUnder hf₃ T hs hu) _ _ _ (hc.under hf₁ hθ T ht)
  | @box Γ d φ ih =>
      intro κ θ θ' Δ Ω d' d'' hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc
      simp only [WFF.subst]
      congr 1
      exact ih _ (hθ.ctxPush hf₁) _ (hκ.ctxPush hf₂) _ (hθ'.ctxPush hf₃) _ _ _
        (fun r hr => hc r (by rw [Ctx.push_layers] at hr; exact hr.of_push Γ.wf))
  | @optx Γ d y hy φ ih =>
      intro κ θ θ' Δ Ω d' d'' hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc
      obtain ⟨X, hX⟩ := hy
      have hc' : κ.CompOn θ θ' (Γ.openW y).layers := fun r hr =>
        hc r (by rw [Ctx.openW_layers] at hr; exact hr.of_openAt)
      have hcy := hc.at y ⟨X, Or.inr (Ctx.wit_iff.mp hX).2⟩
      have hfw := hθ.fitsW_wit hf₁ hX
      have wit_of : ∀ {z : VarSymb} {Z : VarType}, z.layer = Δ.focus →
          Stack.wit (Δ.layers.take (Δ.focus + 1)) z = some Z → Δ.wit z = some Z :=
        fun hzl hz => Ctx.wit_iff.mpr ⟨hzl, (Stack.take_le _ _).wit _ hz⟩
      cases hθy : θ.at y with
      | ren z =>
          rw [hθy] at hfw hcy
          obtain ⟨hzl, hz⟩ := hfw
          have hzΔ : Δ.wit z = some X := wit_of hzl hz
          change θ'.at y = κ.at z at hcy
          have hθo : θ.Ok (Γ.openW y).layers (Δ.openW z).layers :=
            hθ.ctxOpenW_eq hf₁ hX hθy rfl
          rw [WFF.subst_optx_wit θ hf₁ hθ hs ht y ⟨X, hX⟩ φ ⟨X, hzΔ⟩ hθo (Or.inl hθy)]
          have hkw := hκ.fitsW_wit hf₂ hzΔ
          cases hκz : κ.at z with
          | ren z' =>
              rw [hκz] at hkw hcy
              obtain ⟨hzl', hz'⟩ := hkw
              have hzΩ : Ω.wit z' = some X :=
                Ctx.wit_iff.mpr ⟨hzl', (Stack.take_le _ _).wit _ hz'⟩
              have hκo : κ.Ok (Δ.openW z).layers (Ω.openW z').layers :=
                hκ.ctxOpenW_eq hf₂ hzΔ hκz rfl
              have hθ'o : θ'.Ok (Γ.openW y).layers (Ω.openW z').layers :=
                hθ'.ctxOpenW_eq hf₃ hX hcy rfl
              rw [WFF.subst_optx_wit κ hf₂ hκ ht hu z ⟨X, hzΔ⟩ _ ⟨X, hzΩ⟩ hκo (Or.inl hκz),
                WFF.subst_optx_wit θ' hf₃ hθ' hs hu y ⟨X, hX⟩ φ ⟨X, hzΩ⟩ hθ'o (Or.inl hcy)]
              congr 1
              exact ih _ hθo _ hκo _ hθ'o _ _ _ hc'
          | body z' Δ₁ U b =>
              rw [hκz] at hkw hcy
              obtain ⟨-, hzl', ⟨Z, hz'⟩, -⟩ := hkw
              have hzΩ : Ω.wit z' = some Z :=
                Ctx.wit_iff.mpr ⟨hzl', (Stack.take_le _ _).wit _ hz'⟩
              have hκo : κ.Ok (Δ.openW z).layers (Ω.openW z').layers :=
                hκ.ctxOpenW_eq hf₂ hzΔ hκz rfl
              have hθ'o : θ'.Ok (Γ.openW y).layers (Ω.openW z').layers :=
                hθ'.ctxOpenW_eq hf₃ hX hcy rfl
              rw [WFF.subst_optx_wit κ hf₂ hκ ht hu z ⟨X, hzΔ⟩ _ ⟨Z, hzΩ⟩ hκo
                  (Or.inr ⟨_, _, _, hκz⟩),
                WFF.subst_optx_wit θ' hf₃ hθ' hs hu y ⟨X, hX⟩ φ ⟨Z, hzΩ⟩ hθ'o
                  (Or.inr ⟨_, _, _, hcy⟩)]
              congr 1
              exact ih _ hθo _ hκo _ hθ'o _ _ _ hc'
          | tm Δ₁ U t =>
              rw [hκz] at hkw hcy
              have hκo : κ.Ok (Δ.openW z).layers Ω.layers :=
                hκ.ctxOpenVal hf₂ hzΔ (by rw [hκz]; exact hkw)
              have hθ'o : θ'.Ok (Γ.openW y).layers Ω.layers := by
                refine hθ'.ctxOpenVal hf₃ hX ?_
                have h := hθ'.fitsW_wit hf₃ hX
                rw [hcy] at h ⊢
                exact h
              rw [WFF.subst_optx_val κ hf₂ hκ ht hu z ⟨X, hzΔ⟩ _ hκo ⟨_, _, _, hκz⟩,
                WFF.subst_optx_val θ' hf₃ hθ' hs hu y ⟨X, hX⟩ φ hθ'o ⟨_, _, _, hcy⟩]
              exact ih _ hθo _ hκo _ hθ'o _ _ _ hc'
          | absent =>
              rw [hκz] at hcy
              rw [WFF.subst_optx_absent κ hf₂ hκ ht hu z ⟨X, hzΔ⟩ _ hκz,
                WFF.subst_optx_absent θ' hf₃ hθ' hs hu y ⟨X, hX⟩ φ hcy]
          | hide => rw [hκz] at hkw; exact hkw.elim
      | body z Δ₀ U b =>
          rw [hθy] at hfw hcy
          obtain ⟨hcy, hid, hκz⟩ := hcy
          obtain ⟨-, hzl, ⟨Z, hz⟩, -⟩ := hfw
          have hzΔ : Δ.wit z = some Z := wit_of hzl hz
          have hθo : θ.Ok (Γ.openW y).layers (Δ.openW z).layers :=
            hθ.ctxOpenW_eq hf₁ hX hθy rfl
          have hkw := hκ.fitsW_wit hf₂ hzΔ
          rw [hκz] at hkw
          have hzΩ : Ω.wit z = some Z :=
            Ctx.wit_iff.mpr ⟨hkw.1, (Stack.take_le _ _).wit _ hkw.2⟩
          have hκo : κ.Ok (Δ.openW z).layers (Ω.openW z).layers :=
            hκ.ctxOpenW_eq hf₂ hzΔ hκz rfl
          have hθ'o : θ'.Ok (Γ.openW y).layers (Ω.openW z).layers :=
            hθ'.ctxOpenW_eq hf₃ hX hcy rfl
          rw [WFF.subst_optx_wit θ hf₁ hθ hs ht y ⟨X, hX⟩ φ ⟨Z, hzΔ⟩ hθo
              (Or.inr ⟨_, _, _, hθy⟩),
            WFF.subst_optx_wit κ hf₂ hκ ht hu z ⟨Z, hzΔ⟩ _ ⟨Z, hzΩ⟩ hκo (Or.inl hκz),
            WFF.subst_optx_wit θ' hf₃ hθ' hs hu y ⟨X, hX⟩ φ ⟨Z, hzΩ⟩ hθ'o
              (Or.inr ⟨_, _, _, hcy⟩)]
          congr 1
          exact ih _ hθo _ hκo _ hθ'o _ _ _ hc'
      | tm Δ₀ U t =>
          rw [hθy] at hfw hcy
          obtain ⟨hcy, hid⟩ := hcy
          have hθo : θ.Ok (Γ.openW y).layers Δ.layers :=
            hθ.ctxOpenVal hf₁ hX (by rw [hθy]; exact hfw)
          have hθ'o : θ'.Ok (Γ.openW y).layers Ω.layers := by
            refine hθ'.ctxOpenVal hf₃ hX ?_
            have h := hθ'.fitsW_wit hf₃ hX
            rw [hcy] at h ⊢
            exact h
          rw [WFF.subst_optx_val θ hf₁ hθ hs ht y ⟨X, hX⟩ φ hθo ⟨_, _, _, hθy⟩,
            WFF.subst_optx_val θ' hf₃ hθ' hs hu y ⟨X, hX⟩ φ hθ'o ⟨_, _, _, hcy⟩]
          exact ih _ hθo _ hκ _ hθ'o _ _ _ hc'
      | absent =>
          rw [hθy] at hcy
          rw [WFF.subst_optx_absent θ hf₁ hθ hs ht y ⟨X, hX⟩ φ hθy,
            WFF.subst_optx_absent θ' hf₃ hθ' hs hu y ⟨X, hX⟩ φ hcy]
          rfl
      | hide => rw [hθy] at hfw; exact hfw.elim
  | up hh φ ih =>
      intro κ θ θ' Δ Ω d' d'' hf₁ hθ hf₂ hκ hf₃ hθ' hs ht hu hc
      simp only [WFF.subst]
      congr 1
      exact ih (Δ := Δ.down) (Ω := Ω.down) _ hθ _ hκ _ hθ' _ _ _ hc

/-! ## A binder instantiated after a substitution under it -/

/-- A substitution with the slot `d` at layer `j` sent to the entry `e`. -/
def Subst.extend (θ : Subst σ) (j d : ℕ) (e : SubE σ) : Subst σ where
  root r := if r = ⟨j, .bnd d⟩ then e else θ.root r

/-- ⭐**An extended substitution fits**, into any target growing the old one. -/
theorem Subst.Ok.extend {θ : Subst σ} {L L' L'' : Stack} (h : θ.Ok L L') (hle : L'.Le L'')
    (hlen : L''.length = L'.length) {j d : ℕ} (hs : L.BndBelow d) (hj : j < L.length)
    {T : VarType} {e : SubE σ} (he : e.Fits L'' j T) :
    (θ.extend j d e).Ok (L.bindAt j d T) L'' := by
  refine ⟨by rw [Stack.length_bindAt, hlen, h.length], fun r U hd => ?_, fun r X hw => ?_,
    fun y hy => ?_⟩
  · by_cases hr : r = ⟨j, .bnd d⟩
    · subst hr
      rw [Stack.decl_bindAt_self hj] at hd
      cases hd
      simp only [Subst.extend, if_true]
      exact he
    · rw [Stack.decl_bindAt_ne hr] at hd
      simp only [Subst.extend, if_neg hr]
      exact (h.decl r U hd).mono (hle.leTo _)
  · rw [Stack.wit_root_bindAt] at hw
    have hr : r ≠ ⟨j, .bnd d⟩ := by rintro rfl; simp [Stack.wit] at hw
    simp only [Subst.extend, if_neg hr]
    exact (h.wroot r X hw).mono (hle.leTo _)
  · rw [Stack.isOpened_bindAt] at hy
    obtain ⟨X, hX, hfit⟩ := h.opened y hy
    have hr : θ.root y.rt = (θ.extend j d e).root y.rt := by
      simp only [Subst.extend]
      rw [if_neg]
      intro he'
      exact absurd (hs.lt_of_wit hX he') (lt_irrefl d)
    refine ⟨X, (Stack.le_bindAt hs j T).wit y hX, ?_⟩
    rw [← Subst.at_congr y hr]
    exact hfit.mono (hle.leTo _)

/-- A fitting substitution fits a target grown from its own. -/
theorem Subst.Ok.target {θ : Subst σ} {L L' L'' : Stack} (h : θ.Ok L L') (hle : L'.Le L'')
    (hlen : L''.length = L'.length) : θ.Ok L L'' :=
  ⟨by rw [hlen, h.length], fun r T hd => (h.decl r T hd).mono (hle.leTo _),
    fun r X hw => (h.wroot r X hw).mono (hle.leTo _), fun y hy => by
      obtain ⟨X, hX, hfit⟩ := h.opened y hy
      exact ⟨X, hX, hfit.mono (hle.leTo _)⟩⟩

/-- An instantiation of the slot `0` is the identity on a stack without slots. -/
theorem Subst.inst_idOn {L : Stack} (hL : L.BndBelow 0) (j : ℕ) (e : SubE σ) :
    (Subst.inst j 0 e).IdOn L := fun r hr => by
  simp only [Subst.inst]
  rw [if_neg (hL.ne_slot hr j)]

/-- An entry fitting a stack where `κ` is the identity is `κ` after itself. -/
theorem SubE.comp_self_of_idOn {κ : Subst σ} {L : Stack} (hid : κ.IdOn L) {e : SubE σ} {j : ℕ}
    {T : VarType} (hfit : e.Fits L j T ∨ e.FitsW L j T) : SubE.Comp κ e e := by
  cases e with
  | ren w =>
      change SubE.ren w = κ.at w
      rcases hfit with ⟨-, hw⟩ | ⟨-, hw⟩
      · rw [hid.at ⟨T, Or.inl ((Stack.take_le L _).ref w hw)⟩]
      · rw [hid.at ⟨T, Or.inr ((Stack.take_le L _).wit w hw)⟩]
  | tm Δ₀ U t =>
      refine ⟨rfl, fun r hr => hid r (hr.of_le ?_)⟩
      rcases hfit with ⟨-, hA⟩ | ⟨-, hA⟩ <;> exact hA.2.trans (Stack.take_le _ _)
  | body z Δ₀ U t =>
      rcases hfit with ⟨-, hA, Z, hZ⟩ | ⟨-, -, ⟨Z, hZ⟩, hA⟩
      · exact ⟨rfl, fun r hr => hid r (hr.of_le (hA.2.trans (Stack.take_le _ _))),
          hid.at ⟨Z, Or.inl ((Stack.take_le _ _).ref z hZ)⟩⟩
      · exact ⟨rfl, fun r hr => hid r ((hr.of_le (hA.2.trans (Stack.take_le _ _))).of_openAt),
          hid.at ⟨Z, Or.inr ((Stack.take_le _ _).wit z hZ)⟩⟩
  | absent => rfl
  | hide => rfl

/-- The entry `WFF.instFresh` gives its slot. -/
abbrev SubE.fresh (Δ : Ctx) (T : VarType) : SubE σ :=
  .tm (Δ.addEntry (.decl T)).trunc T (Term.eta T _ (Δ.ty_addEntry T)).restrict

theorem SubE.fresh_fits (Δ : Ctx) (T : VarType) :
    (SubE.fresh (σ := σ) Δ T).Fits (Δ.addEntry (.decl T)).layers Δ.focus T :=
  ⟨rfl, (Δ.addEntry (.decl T)).trunc_at⟩

/-- The substitution under a binder, its slot instantiated at the fresh root. -/
abbrev Subst.freshUnder (θ : Subst σ) (Δ : Ctx) (j d : ℕ) (T : VarType) :
    Subst σ :=
  θ.extend j d (SubE.fresh Δ T)

theorem Subst.Ok.freshUnder {θ : Subst σ} {Γ Δ : Ctx}
    (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) {d : ℕ} (hs : Γ.layers.BndBelow d)
    (T : VarType) :
    (θ.freshUnder Δ Γ.focus d T).Ok (Γ.bind d T).layers (Δ.addEntry (.decl T)).layers := by
  rw [Ctx.bind_layers]
  refine hθ.extend (Δ.le_addEntry _).layers (Stack.length_modifyAt _ _ _) hs Γ.wf ?_
  rw [hf]
  exact SubE.fresh_fits Δ T

/-- ⭐**The binder equation**: instantiating at the fresh root after substituting under the binder
    is substituting with the slot sent to the fresh root. -/
theorem WFF.instFresh_subst {θ : Subst σ} {Γ Δ : Ctx}
    (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (hw : Δ.Wf) {d : ℕ}
    (hs : Γ.layers.BndBelow d) {T : VarType} (ψ : WFF σ (Γ.bind d T) (d + 1)) :
    WFF.instFresh hw (WFF.subst (θ.under Γ.focus d 0) (Γ := Γ.bind d T) (Δ := Δ.bind 0 T) hf
        (hθ.ctxUnder hf T hs hw.1)
        (hs.bindAt _ T) (hw.1.bindAt _ T) ψ) =
      WFF.subst (θ.freshUnder Δ Γ.focus d T) (Γ := Γ.bind d T) (Δ := Δ.addEntry (.decl T)) hf
        (hθ.freshUnder hf hs T) (hs.bindAt _ T) (hw.1.addEntry _) ψ := by
  have hw' := hw.addEntry (.decl T)
  have hle : (Δ.bind 0 T).Le ((Δ.addEntry (.decl T)).bind 0 T) := (Δ.le_addEntry _).bind 0 T
  have hθ'' : (θ.under Γ.focus d 0).Ok (Γ.bind d T).layers
      ((Δ.addEntry (.decl T)).bind 0 T).layers :=
    (hθ.target (Δ.le_addEntry _).layers (Stack.length_modifyAt _ _ _)).ctxUnder
      (Δ := Δ.addEntry (.decl T)) hf T hs hw'.1
  unfold WFF.instFresh WFF.inst
  rw [WFF.mono_subst ψ _ hle _ _ _ _ hf hθ'' (hw'.1.bindAt _ T)]
  refine WFF.subst_comp ψ _ _ _ _ _ _ _ _ _ ?_
  intro r hr
  by_cases hrs : r = ⟨Γ.focus, .bnd d⟩
  · subst hrs
    simp only [Subst.under, Subst.extend, if_true]
    change _ = (Subst.inst _ 0 _).root _
    simp only [Subst.inst, hf]
    exact (if_pos rfl).symm
  · simp only [Subst.under, Subst.extend, if_neg hrs]
    obtain ⟨U, hU⟩ := hr
    rw [Ctx.bind_layers, Stack.decl_bindAt_ne hrs, Stack.wit_root_bindAt] at hU
    refine SubE.comp_self_of_idOn (Subst.inst_idOn hw.1 _ _) (j := r.layer) (T := U) ?_
    rcases hU with hU | hU
    · exact Or.inl (hθ.decl r U hU)
    · exact Or.inr (hθ.wroot r U hU)

end V13
