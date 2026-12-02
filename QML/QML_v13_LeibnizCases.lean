import QML.QML_v13_LeibnizCong

/-!
# QML v13 — Leibniz: the induction's statement and its plain cases

Spec §5.11.  `LeibAt`: two related substitutions (`SubstRel`) send a formula to formulas that imply
each other, both ways, at every **top-focused** target (the focus is the stack's top layer, so
every hypothesis lies within the layers up to the focus, as `□`-introduction needs).  Here:
* top-focused contexts, and related substitutions under each former (`SubstRel.push`, `extend`,
  `openAt`, `take`);
* `diaFact`: a possible object's `≡`, read one layer up;
* the cases of atoms and `=` (congruence), the connectives, `□` (`□`-elimination into its body,
  then `□`-introduction), and `∀`, `∃` (the binder equation, the slot sent to the fresh root on
  both sides).

The cases `◇⁰` and `⇑`, the recursion and Leibniz itself are in `QML_v13_Leibniz`.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Contexts whose focus is the top -/

theorem Ctx.Wf.push [ModalSys.KEdges] {Δ : Ctx} (hw : Δ.Wf) : Δ.push.Wf :=
  ⟨hw.1.push _, hw.2.push Δ.wf⟩

theorem Ctx.Wf.openW {Δ : Ctx} (hw : Δ.Wf) {z : VarSymb} (hz : ∃ X, Δ.wit z = some X) :
    (Δ.openW z).Wf :=
  ⟨hw.1.openAt _ _, hz.elim fun _ h => hw.2.openAt (Ctx.wit_iff.mp h).2⟩

theorem Stack.BndBelow.take {L : Stack} {d : ℕ} (h : L.BndBelow d) (k : ℕ) :
    Stack.BndBelow (L.take k) d :=
  fun ℓ hℓ p hp => h ℓ (List.mem_of_mem_take hℓ) p hp

theorem Stack.OpenOk.take [ModalSys.KEdges] {L : Stack} (h : L.OpenOk) (k : ℕ) :
    Stack.OpenOk (L.take k) := by
  intro y hy
  unfold Stack.isOpened at hy
  have hs : (Stack.layerAt (L.take k) y.layer).isSome := by
    cases hl : Stack.layerAt (L.take k) y.layer with
    | none => rw [hl] at hy; cases hy
    | some _ => rfl
  obtain ⟨h0, hk⟩ := Stack.lt_of_layerAt_take hs
  rw [Stack.layerAt_take' h0 hk] at hy
  obtain ⟨X, hX⟩ := h y hy
  refine ⟨X, ?_⟩
  have e : k = (k - 1) + 1 := by omega
  rw [e]
  exact Stack.wit_take hX (by omega)

theorem Ctx.Wf.trunc [ModalSys.KEdges] {Δ : Ctx} (hw : Δ.Wf) : Δ.trunc.Wf :=
  ⟨hw.1.take _, hw.2.take _⟩

/-- The focus is the stack's top layer. -/
abbrev Ctx.Top (Δ : Ctx) : Prop := Δ.focus + 1 = Δ.layers.length

theorem Ctx.top_push (Δ : Ctx) : Δ.push.Top := by
  change Δ.focus + 1 + 1 = _
  rw [Ctx.push_layers, Ctx.length_push_aux]

theorem Ctx.top_trunc (Δ : Ctx) : Δ.trunc.Top := by
  have := Δ.wf
  change Δ.focus + 1 = (Δ.layers.take (Δ.focus + 1)).length
  rw [List.length_take]; omega

theorem Ctx.Top.modifyFocus {Δ : Ctx} (h : Δ.Top) (g : Layer → Layer) : (Δ.modifyFocus g).Top := by
  change Δ.focus + 1 = (Stack.modifyAt g Δ.layers Δ.focus).length
  rw [Stack.length_modifyAt]; exact h

theorem Ctx.Top.le_push {Δ : Ctx} (h : Δ.Top) : Δ.layers.Le Δ.push.layers := by
  have hl : Δ.layers = Δ.layers.take (Δ.focus + 1) := by rw [h, List.take_length]
  rw [Ctx.push_layers]
  conv => lhs; rw [hl]
  exact Stack.Le.of_prefix (List.prefix_append _ _)

theorem HypsIn.mono {E : List (Hyp σ)} {L L' : Stack} (h : HypsIn E L) (hle : L.Le L') :
    HypsIn E L' :=
  fun x hx => (h x hx).trans hle

theorem HypsIn.cons {E : List (Hyp σ)} {L : Stack} (h : HypsIn E L) {x : Hyp σ}
    (hx : x.1.layers.Le L) : HypsIn (x :: E) L := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact h y hy

/-! ## Related substitutions under the formers -/

theorem Stack.wit_eq_of_le {L L₂ : Stack} (hle : L.Le L₂) {y : VarSymb} {X X' : VarType}
    (h : L.wit y = some X') (h₂ : L₂.wit y = some X) : L.wit y = some X := by
  have := hle.wit y h
  rw [h₂] at this
  cases this
  exact h

namespace SubstRel

variable [ModalSys.KEdges] {E : List (Hyp σ)} {L' : Stack} {θ₁ θ₂ : Subst σ} {L : Stack}

/-- Into `□`: both stacks truncated at the focus, a fresh layer on top. -/
def push (R : SubstRel E L' θ₁ θ₂ L) (hθ₁ : θ₁.Ok L L') {f : ℕ} (hf : f < L.length)
    (hf' : f < L'.length) :
    SubstRel E (L'.take (f + 1) ++ [Layer.empty]) θ₁ θ₂ (L.take (f + 1) ++ [Layer.empty]) where
  decl r U hd :=
    (R.decl r U (Stack.decl_push hf hd).2).target (Stack.leTo_push (Stack.decl_push hf hd).1 hf')
  wroot r X hw := R.wroot r X (Stack.wit_root_push hf hw).2
  opened y X ho hw :=
    have h := Stack.isOpened_push hf ho
    (R.opened y X h.2 (by
      obtain ⟨X', hX', -⟩ := hθ₁.opened y h.2
      have h2 := (Stack.Le.of_prefix (List.prefix_append (L.take (f + 1)) [Layer.empty])).wit y
        (Stack.wit_take hX' h.1)
      rw [hw] at h2
      cases h2
      exact hX')).target (Stack.leTo_push (by omega) hf')

/-- Under a binder at the focus, the slot sent to the same entry on both sides. -/
def extend (R : SubstRel E L' θ₁ θ₂ L) (hθ₁ : θ₁.Ok L L') {d : ℕ} (hs : L.BndBelow d)
    {L'' : Stack} (hle : L'.Le L'') (f : ℕ) (T : VarType) (e : SubE σ) :
    SubstRel E L'' (θ₁.extend f d e) (θ₂.extend f d e) (L.bindAt f d T) where
  decl r U hd :=
    if hr : r = ⟨f, .bnd d⟩ then
      EqFact.refl (by simp only [Subst.extend, hr, if_true])
    else by
      rw [Stack.decl_bindAt_ne hr] at hd
      simp only [Subst.extend, if_neg hr]
      exact (R.decl r U hd).target (hle.leTo _)
  wroot r X hw := by
    rw [Stack.wit_root_bindAt] at hw
    have hr : r ≠ ⟨f, .bnd d⟩ := by rintro rfl; simp [Stack.wit] at hw
    simp only [Subst.extend, if_neg hr]
    exact R.wroot r X hw
  opened y X ho hw := by
    rw [Stack.isOpened_bindAt] at ho
    have hw' : L.wit y = some X := by
      obtain ⟨X', hX', -⟩ := hθ₁.opened y ho
      exact Stack.wit_eq_of_le (Stack.le_bindAt hs f T) hX' hw
    have hrt : y.rt ≠ ⟨f, .bnd d⟩ := fun h => absurd (hs.lt_of_wit hw' h) (lt_irrefl d)
    have e₁ : (θ₁.extend f d e).at y = θ₁.at y :=
      Subst.at_congr y (by simp only [Subst.extend, if_neg hrt])
    have e₂ : (θ₂.extend f d e).at y = θ₂.at y :=
      Subst.at_congr y (by simp only [Subst.extend, if_neg hrt])
    rw [e₁, e₂]
    exact (R.opened y X ho hw').target (hle.leTo _)

/-- Into `◇⁰_y`: the source opens `y`, whose fact is given; the target and the hypotheses grow. -/
def openAt (R : SubstRel E L' θ₁ θ₂ L) (hθ₁ : θ₁.Ok L L') {L'' : Stack} (hle : L'.Le L'')
    {E₂ : List (Hyp σ)} (hE : ∀ h ∈ E, h ∈ E₂) {f : ℕ} {y : VarSymb} (hyl : y.layer = f)
    {X : VarType} (hy : L.wit y = some X) (F : EqFact E₂ L'' f X (θ₁.at y) (θ₂.at y)) :
    SubstRel E₂ L'' θ₁ θ₂ (L.openAt f y) where
  decl r U hd :=
    ((R.decl r U (by rwa [Stack.decl_openAt] at hd)).target (hle.leTo _)).hyps
      (HypsUpTo.of_sub hE _)
  wroot r X hw := R.wroot r X (by rwa [Stack.wit_root_openAt] at hw)
  opened y' X' ho hw :=
    if hyy : y' = y then by
      subst hyy
      have hX : X' = X := by
        have := (Stack.le_openAt L f y').wit y' hy
        rw [hw] at this
        cases this
        rfl
      subst hX
      have e : y'.layer.toNat = f := by rw [hyl, Int.toNat_natCast]
      rw [e]
      exact F
    else by
      have ho' : L.isOpened y'.layer y' = true := by
        rcases Stack.isOpened_openAt ho with ⟨-, h⟩ | h
        · exact absurd h hyy
        · exact h
      have hw' : L.wit y' = some X' := by
        obtain ⟨X'', hX'', -⟩ := hθ₁.opened y' ho'
        exact Stack.wit_eq_of_le (Stack.le_openAt L f y) hX'' hw
      exact ((R.opened y' X' ho' hw').target (hle.leTo _)).hyps (HypsUpTo.of_sub hE _)

/-- Into the layers below `k`: the hypotheses of the layers left behind dropped. -/
def take (R : SubstRel E L' θ₁ θ₂ L) (k : ℕ) {E₂ : List (Hyp σ)}
    (hE : ∀ h ∈ E, h.1.layers.length ≤ k → h ∈ E₂) :
    SubstRel E₂ (L'.take k) θ₁ θ₂ (L.take k) where
  decl r U hd :=
    have hk := Stack.decl_take_lt hd
    ((R.decl r U (by rwa [Stack.decl_take hk] at hd)).target (Stack.leTo_take hk)).hyps
      fun h hm hl => hE h hm (by omega)
  wroot r X hw := R.wroot r X (Stack.wit_root_take_lt hw).2
  opened y X ho hw :=
    have hs : (Stack.layerAt (L.take k) y.layer).isSome := by
      unfold Stack.isOpened at ho
      cases hl : Stack.layerAt (L.take k) y.layer with
      | none => rw [hl] at ho; cases ho
      | some _ => rfl
    have hk := Stack.lt_of_layerAt_take hs
    ((R.opened y X (by unfold Stack.isOpened at ho ⊢; rwa [Stack.layerAt_take' hk.1 hk.2] at ho)
      ((Stack.take_le L k).wit y hw)).target (Stack.leTo_take hk.2)).hyps
      fun h hm hl => hE h hm (by omega)

end SubstRel

/-! ## Derived rules -/

/-- `◇⁰_y` where `y` is already opened: its body, by `◇⁰`-elimination. -/
def Proof.optx_out [ModalSys.KEdges] {Γ : Ctx} {H : List (Hyp σ)} {y : VarSymb}
    {hy : ∃ X, Γ.wit y = some X} (ho : Γ.layers.isOpened Γ.focus y = true)
    {φ : WFF σ (Γ.openW y) 0} (p : Proof σ Γ H (.optx y hy φ)) :
    Proof σ Γ H (φ.mono (Ctx.openW_le ho)) :=
  Proof.optx_elim p (Proof.cast (by rw [WFF.mono_mono, WFF.mono_self])
    (Proof.hyp List.mem_cons_self))

/-- ⭐A weakened `◇⁰_z` where `z` is already opened: its body. -/
def Proof.optxOut [ModalSys.KEdges] {Δ Δ' : Ctx} {H : List (Hyp σ)} (h : Δ.Le Δ') {z : VarSymb}
    {hz : ∃ X, Δ.wit z = some X} (ho : Δ'.layers.isOpened Δ'.focus z = true)
    (h' : (Δ.openW z).Le Δ') {φ : WFF σ (Δ.openW z) 0}
    (p : Proof σ Δ' H (WFF.mono h (.optx z hz φ))) : Proof σ Δ' H (WFF.mono h' φ) :=
  Proof.cast (WFF.mono_mono φ (h.openW z) (Ctx.openW_le ho)) (Proof.optx_out ho p)

/-- ⭐A weakened `◇⁰_z` where `z` is already opened, from its body. -/
def Proof.optxIn [ModalSys.KEdges] {Δ Δ' : Ctx} {H : List (Hyp σ)} (h : Δ.Le Δ') {z : VarSymb}
    (hz : ∃ X, Δ.wit z = some X) (ho : Δ'.layers.isOpened Δ'.focus z = true)
    (h' : (Δ.openW z).Le Δ') {φ : WFF σ (Δ.openW z) 0} (p : Proof σ Δ' H (WFF.mono h' φ)) :
    Proof σ Δ' H (WFF.mono h (.optx z hz φ)) :=
  Proof.optx_intro (hz.imp fun _ hX => h.witF hX) ho
    (Proof.cast (WFF.mono_mono φ (h.openW z) (Ctx.openW_le ho)).symm p)

/-- A hypothesis list grown at its head. -/
def Proof.lift [ModalSys.KEdges] {Γ : Ctx} {H : List (Hyp σ)} {x : Hyp σ} {φ : WFF σ Γ 0}
    (p : Proof σ Γ H φ) : Proof σ Γ (x :: H) φ :=
  Proof.addHyps p fun _ h => List.mem_cons_of_mem _ h

/-! ## `◇`'s fact, one layer up -/

theorem SubE.FitsW.wit_wIdx {e : SubE σ} {L : Stack} {j : ℕ} {X : VarType}
    (h : e.FitsW L j X) (hw : e.isWit = true) :
    e.wIdx.layer = j ∧ ∃ Z, L.wit e.wIdx = some Z := by
  cases e with
  | ren z => exact ⟨h.1, X, (Stack.take_le _ _).wit z h.2⟩
  | body z _ _ _ =>
      obtain ⟨-, hzl, ⟨Z, hZ⟩, -⟩ := h
      exact ⟨hzl, Z, (Stack.take_le _ _).wit z hZ⟩
  | tm _ _ _ => cases hw
  | hide => cases hw
  | absent => cases hw

/-- A possible-object entry's content is a witness on its possible object's content. -/
theorem SubE.Fits.proj_dia_shape {e : SubE σ} {L : Stack} {j : ℕ} {A : VarType}
    (h : e.Fits L j (.VTypeDia A)) :
    e.proj .dia = .ren (.step e.dIdx .dia) ∨
      ∃ Δ₀ U b, e.proj .dia = .body (.step e.dIdx .dia) Δ₀ U b := by
  cases e with
  | ren w => exact Or.inl rfl
  | tm Δ₀ U t =>
      obtain ⟨rfl, -⟩ := h
      cases t with
      | diatm x hx t => exact Or.inr ⟨_, _, t, rfl⟩
  | body _ Δ₀ U t =>
      obtain ⟨rfl, -, -⟩ := h
      cases t with
      | diatm x hx t => exact Or.inr ⟨_, _, t, rfl⟩
  | hide => exact h.elim
  | absent => exact h.elim

/-- A possible-object entry's term is `diatm` of its content's term. -/
theorem SubE.toTerm_dia [ModalSys.KEdges] {Δ : Ctx} {A : VarType} :
    ∀ (e : SubE σ) (h : e.Fits Δ.layers Δ.focus (.VTypeDia A))
      (hx : ∃ X, Δ.ty e.dIdx = some (.VTypeDia X))
      (h' : (e.proj .dia).Fits (Δ.push.openW (.step e.dIdx .dia)).layers
        (Δ.push.openW (.step e.dIdx .dia)).focus A),
      e.toTerm Δ _ h =
        .diatm e.dIdx hx ((e.proj .dia).toTerm (Δ.push.openW (.step e.dIdx .dia)) A h')
  | .ren _, _, _, _ => rfl
  | .tm _ _ t, ⟨rfl, _⟩, _, h' => by
      cases t with
      | diatm x hx a =>
          obtain ⟨e', _, _⟩ := h'
          cases e'; rfl
  | .body _ _ _ t, ⟨rfl, _, _⟩, _, h' => by
      cases t with
      | diatm x hx a =>
          obtain ⟨e', _, _⟩ := h'
          cases e'; rfl
  | .hide, h, _, _ => h.elim
  | .absent, h, _, _ => h.elim

/-- The two witnesses opened, at the layer above. -/
abbrev Ctx.open₂ (Δ : Ctx) (z₁ z₂ : VarSymb) : Ctx := (Δ.openW z₁).openW z₂

theorem Ctx.le_open₂ (Δ : Ctx) (z₁ z₂ : VarSymb) : Δ.Le (Δ.open₂ z₁ z₂) :=
  (Δ.le_openW z₁).trans ((Δ.openW z₁).le_openW z₂)

theorem Ctx.le_open₂' (Δ : Ctx) (z₁ z₂ : VarSymb) : (Δ.openW z₂).Le (Δ.open₂ z₁ z₂) :=
  (Δ.le_openW z₁).openW z₂

/-- ⭐**`◇`'s fact, read one layer up**: if either content is present, both are, and `≡`. -/
def diaFact [ModalSys.KEdges] {E : List (Hyp σ)} {L' : Stack} {j : ℕ} {A : VarType}
    {e₁ e₂ : SubE σ} (F : EqFact E L' j (.VTypeDia A) e₁ e₂)
    (hf₁ : e₁.Fits L' j (.VTypeDia A)) (hf₂ : e₂.Fits L' j (.VTypeDia A)) (Δ : Ctx)
    (hj : Δ.focus = j + 1) (hin : HypsIn E Δ.layers) (hR : Stack.LeTo L' Δ.layers j)
    (hz₁ : ∃ Z, Δ.wit (.step e₁.dIdx .dia) = some Z)
    (hz₂ : ∃ Z, Δ.wit (.step e₂.dIdx .dia) = some Z)
    (hz₂' : ∃ Z, (Δ.openW (.step e₁.dIdx .dia)).wit (.step e₂.dIdx .dia) = some Z)
    (k₁ : (e₁.proj .dia).Fits (Δ.open₂ (.step e₁.dIdx .dia) (.step e₂.dIdx .dia)).layers
      Δ.focus A)
    (k₂ : (e₂.proj .dia).Fits (Δ.open₂ (.step e₁.dIdx .dia) (.step e₂.dIdx .dia)).layers
      Δ.focus A) :
    Proof σ Δ E (.imp (.or (.optx _ hz₁ .top) (.optx _ hz₂ .top))
      (.optx _ hz₁ (.optx _ hz₂' (WFF.eqH A
        ((e₁.proj .dia).toTerm (Δ.open₂ (.step e₁.dIdx .dia) (.step e₂.dIdx .dia)) A k₁)
        ((e₂.proj .dia).toTerm (Δ.open₂ (.step e₁.dIdx .dia) (.step e₂.dIdx .dia)) A k₂))))) :=
  have hjl : j + 1 < Δ.layers.length := hj ▸ Δ.wf
  have hj' : j < Δ.layers.length := by omega
  have m₁ := hf₁.mono hR
  have m₂ := hf₂.mono hR
  have hp : j + 1 < (Ctx.push ⟨Δ.layers, j, hj'⟩).layers.length := by
    simp only [Ctx.push, List.length_append, List.length_take, List.length_singleton]; omega
  have hx₁ : ∃ X, (⟨Δ.layers, j, hj'⟩ : Ctx).ty e₁.dIdx = some (.VTypeDia X) := by
    obtain ⟨X, hl, hr⟩ := m₁.dIdx
    exact ⟨X, Ctx.ty_iff.mpr ⟨hl, (Stack.take_le _ _).ref _ hr⟩⟩
  have hx₂ : ∃ X, (⟨Δ.layers, j, hj'⟩ : Ctx).ty e₂.dIdx = some (.VTypeDia X) := by
    obtain ⟨X, hl, hr⟩ := m₂.dIdx
    exact ⟨X, Ctx.ty_iff.mpr ⟨hl, (Stack.take_le _ _).ref _ hr⟩⟩
  have q₁ := (m₁.mono (Stack.leTo_push le_rfl hj')).proj_dia hp
  have q₂ := (m₂.mono (Stack.leTo_push le_rfl hj')).proj_dia hp
  have w₁ := (m₁.mono (Stack.leTo_push le_rfl hj')).wIdx_dia
  have w₂ := (m₂.mono (Stack.leTo_push le_rfl hj')).wIdx_dia
  have r₁ : (e₁.proj .dia).Fits (Ctx.push ⟨Δ.layers, j, hj'⟩ |>.openW (.step e₁.dIdx .dia)).layers
      (j + 1) A := by
    have := q₁.fits_openAt w₁.2 hp
    rwa [w₁.1] at this
  have r₂ : (e₂.proj .dia).Fits (Ctx.push ⟨Δ.layers, j, hj'⟩ |>.openW (.step e₂.dIdx .dia)).layers
      (j + 1) A := by
    have := q₂.fits_openAt w₂.2 hp
    rwa [w₂.1] at this
  have p := F Δ.layers hj' E (fun _ h _ => h) hin hR m₁ m₂
  have p' : Proof σ ⟨Δ.layers, j, hj'⟩ E (WFF.eqH (.VTypeDia A)
      (.diatm e₁.dIdx hx₁ ((e₁.proj .dia).toTerm _ A r₁))
      (.diatm e₂.dIdx hx₂ ((e₂.proj .dia).toTerm _ A r₂))) :=
    Proof.cast (by rw [SubE.toTerm_dia e₁ m₁ hx₁ r₁, SubE.toTerm_dia e₂ m₂ hx₂ r₂]) p
  have hle : (Ctx.raise ⟨Δ.layers, j, hj'⟩ hjl).Le Δ := ⟨hj.symm, Stack.Le.refl _⟩
  Proof.cast (by
      simp only [WFF.mono, WFF.eqH_mono, Term.mono_mono]
      rw [SubE.toTerm_mono _ _ _ _ k₁, SubE.toTerm_mono _ _ _ _ k₂])
    (Proof.weakTo hle hin (Proof.box_elim hjl p'))

/-! ## The induction's statement -/

/-- ⭐**Leibniz at a formula**: related substitutions send it to formulas that imply each other,
    both ways, at every top-focused judgment target. -/
def LeibAt [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} (hs : Γ.layers.BndBelow d) (φ : WFF σ Γ d) : Type :=
  ∀ (θ₁ θ₂ : Subst σ) (Δ : Ctx) (hf : Γ.focus = Δ.focus) (hθ₁ : θ₁.Ok Γ.layers Δ.layers)
    (hθ₂ : θ₂.Ok Γ.layers Δ.layers) (hw : Δ.Wf), Δ.Top → (E : List (Hyp σ)) →
    HypsIn E Δ.layers → SubstRel E Δ.layers θ₁ θ₂ Γ.layers →
    Proof σ Δ E (.imp (WFF.subst θ₁ hf hθ₁ hs hw.1 φ) (WFF.subst θ₂ hf hθ₂ hs hw.1 φ)) ×
    Proof σ Δ E (.imp (WFF.subst θ₂ hf hθ₂ hs hw.1 φ) (WFF.subst θ₁ hf hθ₁ hs hw.1 φ))

namespace LeibAt

variable [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} (hs : Γ.layers.BndBelow d)

/-- The first hypothesis. -/
abbrev hyp0 {Δ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Δ 0} : Proof σ Δ (⟨Δ, φ⟩ :: H) φ :=
  Proof.hyp List.mem_cons_self

/-- The second hypothesis. -/
abbrev hyp1 {Δ : Ctx} {H : List (Hyp σ)} {x : Hyp σ} {φ : WFF σ Δ 0} :
    Proof σ Δ (x :: ⟨Δ, φ⟩ :: H) φ :=
  Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)

def atom (ρ : Rel σ Γ 0) : LeibAt hs (.atom ρ) := fun _ _ _ hf hθ₁ hθ₂ hw _ _ hin R =>
  have heq := Proof.termEq hf hθ₁ hθ₂ hw hin R
  (.imp_intro (Proof.relCong hf hθ₁ hθ₂ hw heq ρ .nil),
    .imp_intro (Proof.relCong hf hθ₂ hθ₁ hw (fun u => Proof.eq_symm hw (heq u)) ρ .nil))

def eq (s t : Term σ Γ .Var) : LeibAt hs (.eq s t) := fun _ _ _ hf hθ₁ hθ₂ hw _ _ hin R =>
  have heq := Proof.termEq hf hθ₁ hθ₂ hw hin R
  (.imp_intro (Proof.eq_trans hw (Proof.eq_symm hw (Proof.lift (heq s)))
      (Proof.eq_trans hw hyp0 (Proof.lift (heq t)))),
    .imp_intro (Proof.eq_trans hw (Proof.lift (heq s))
      (Proof.eq_trans hw hyp0 (Proof.eq_symm hw (Proof.lift (heq t))))))

def top : LeibAt hs (.top : WFF σ Γ d) := fun _ _ _ _ _ _ _ _ _ _ _ =>
  (.imp_intro .top_intro, .imp_intro .top_intro)

def bot : LeibAt hs (.bot : WFF σ Γ d) := fun _ _ _ _ _ _ _ _ _ _ _ =>
  (.imp_intro hyp0, .imp_intro hyp0)

def and {φ ψ : WFF σ Γ d} (ih₁ : LeibAt hs φ) (ih₂ : LeibAt hs ψ) : LeibAt hs (.and φ ψ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R =>
    have p := ih₁ θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R
    have q := ih₂ θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R
    (.imp_intro (.and_intro (.imp_elim (Proof.lift p.1) (.and_elim1 hyp0))
        (.imp_elim (Proof.lift q.1) (.and_elim2 hyp0))),
      .imp_intro (.and_intro (.imp_elim (Proof.lift p.2) (.and_elim1 hyp0))
        (.imp_elim (Proof.lift q.2) (.and_elim2 hyp0))))

def or {φ ψ : WFF σ Γ d} (ih₁ : LeibAt hs φ) (ih₂ : LeibAt hs ψ) : LeibAt hs (.or φ ψ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R =>
    have p := ih₁ θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R
    have q := ih₂ θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R
    (.imp_intro (.or_elim hyp0 (.or_intro1 _ (.imp_elim (Proof.lift (Proof.lift p.1)) hyp0))
        (.or_intro2 _ (.imp_elim (Proof.lift (Proof.lift q.1)) hyp0))),
      .imp_intro (.or_elim hyp0 (.or_intro1 _ (.imp_elim (Proof.lift (Proof.lift p.2)) hyp0))
        (.or_intro2 _ (.imp_elim (Proof.lift (Proof.lift q.2)) hyp0))))

def imp {φ ψ : WFF σ Γ d} (ih₁ : LeibAt hs φ) (ih₂ : LeibAt hs ψ) : LeibAt hs (.imp φ ψ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R =>
    have p := ih₁ θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R
    have q := ih₂ θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R
    (.imp_intro (.imp_intro (.imp_elim (Proof.lift (Proof.lift q.1))
        (.imp_elim hyp1 (.imp_elim (Proof.lift (Proof.lift p.2)) hyp0)))),
      .imp_intro (.imp_intro (.imp_elim (Proof.lift (Proof.lift q.2))
        (.imp_elim hyp1 (.imp_elim (Proof.lift (Proof.lift p.1)) hyp0)))))

/-- The related substitutions in `□`'s body. -/
def relPush {E : List (Hyp σ)} {θ₁ θ₂ : Subst σ} {Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ₁ : θ₁.Ok Γ.layers Δ.layers) (R : SubstRel E Δ.layers θ₁ θ₂ Γ.layers) :
    SubstRel E Δ.push.layers θ₁ θ₂ Γ.push.layers := by
  have R' := R.push hθ₁ Γ.wf (f := Γ.focus) (hf ▸ Δ.wf)
  rwa [show Δ.push.layers = Δ.layers.take (Γ.focus + 1) ++ [Layer.empty] by rw [hf]; rfl]

def box {ψ : WFF σ Γ.push d} (ih : LeibAt (hs.push _) ψ) : LeibAt hs (.box ψ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R =>
    have p := ih θ₁ θ₂ Δ.push (by simp only [Ctx.push, hf]) (hθ₁.ctxPush hf) (hθ₂.ctxPush hf)
      hw.push Δ.top_push E (hin.mono ht.le_push) (relPush hf hθ₁ R)
    (.imp_intro (.box_intro ht (.imp_elim (Proof.lift p.1)
        (Proof.box_elim_top ht (hin.cons (Stack.Le.refl _)) hyp0))),
      .imp_intro (.box_intro ht (.imp_elim (Proof.lift p.2)
        (Proof.box_elim_top ht (hin.cons (Stack.Le.refl _)) hyp0))))

def all {T : VarType} {φ : WFF σ (Γ.bind d T) (d + 1)} (ih : LeibAt (hs.bindAt _ T) φ) :
    LeibAt hs (.all T φ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R =>
    have hle := Δ.le_addEntry (.decl T)
    have p := ih (θ₁.freshUnder Δ Γ.focus d T) (θ₂.freshUnder Δ Γ.focus d T)
      (Δ.addEntry (.decl T)) hf (hθ₁.freshUnder hf hs T) (hθ₂.freshUnder hf hs T)
      (hw.addEntry _) (ht.modifyFocus _) E (hin.mono hle.layers)
      (R.extend hθ₁ hs hle.layers Γ.focus T (SubE.fresh Δ T))
    have e₁ := WFF.instFresh_subst hf hθ₁ hw hs φ
    have e₂ := WFF.instFresh_subst hf hθ₂ hw hs φ
    (.imp_intro (.all_intro hw (Proof.cast e₂.symm (.imp_elim (Proof.lift p.1)
        (Proof.cast e₁ (.all_elim (hw.addEntry _) _ (.ax List.mem_cons_self hle)))))),
      .imp_intro (.all_intro hw (Proof.cast e₁.symm (.imp_elim (Proof.lift p.2)
        (Proof.cast e₂ (.all_elim (hw.addEntry _) _ (.ax List.mem_cons_self hle)))))))

def ex {T : VarType} {φ : WFF σ (Γ.bind d T) (d + 1)} (ih : LeibAt (hs.bindAt _ T) φ) :
    LeibAt hs (.ex T φ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R =>
    have hle := Δ.le_addEntry (.decl T)
    have p := ih (θ₁.freshUnder Δ Γ.focus d T) (θ₂.freshUnder Δ Γ.focus d T)
      (Δ.addEntry (.decl T)) hf (hθ₁.freshUnder hf hs T) (hθ₂.freshUnder hf hs T)
      (hw.addEntry _) (ht.modifyFocus _) E (hin.mono hle.layers)
      (R.extend hθ₁ hs hle.layers Γ.focus T (SubE.fresh Δ T))
    have e₁ := WFF.instFresh_subst hf hθ₁ hw hs φ
    have e₂ := WFF.instFresh_subst hf hθ₂ hw hs φ
    (.imp_intro (.ex_elim hw hyp0 (.ex_intro (hw.addEntry _) _ (Proof.cast e₂.symm
        (.imp_elim (Proof.lift (Proof.lift p.1)) (Proof.cast e₁ hyp0))))),
      .imp_intro (.ex_elim hw hyp0 (.ex_intro (hw.addEntry _) _ (Proof.cast e₁.symm
        (.imp_elim (Proof.lift (Proof.lift p.2)) (Proof.cast e₂ hyp0))))))

end LeibAt

end V13
