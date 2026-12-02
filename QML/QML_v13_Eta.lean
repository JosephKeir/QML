import QML.QML_v13_Subst

/-!
# QML v13 — η-expansion of addresses

Terms name objects of base type only (`Term.var`).  An address of any type is a term by
η-expansion (`Term.eta`): a pair of its components, `boxtm` of its value one layer up, `diatm` of
its content.  The quantifier rules instantiate a binder at the η-expanded fresh root
(`Proof.all_intro`, `Proof.ex_elim`), so `WFF.inst` is the one instantiation of the calculus.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

theorem Ctx.le_openW (Γ : Ctx) (y : VarSymb) : Γ.Le (Γ.openW y) :=
  ⟨rfl, Stack.le_openAt _ _ _⟩

/-- A product address's first component. -/
theorem Ctx.ty_fst {Γ : Ctx} {w : VarSymb} {A B : VarType}
    (h : Γ.ty w = some (.VTypeProd A B)) : Γ.ty (.step w .fst) = some A := by
  obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp h
  refine Ctx.ty_iff.mpr ⟨by rw [VarSymb.layer_step, hl]; simp [Step.levels], ?_⟩
  refine Stack.ref_step_iff.mpr ⟨_, hr, rfl, ?_, fun _ hA => by cases hA⟩
  rw [show w.layer + Step.levels .fst = w.layer by simp [Step.levels]]
  exact Stack.ref_layerAt hr

/-- A product address's second component. -/
theorem Ctx.ty_snd {Γ : Ctx} {w : VarSymb} {A B : VarType}
    (h : Γ.ty w = some (.VTypeProd A B)) : Γ.ty (.step w .snd) = some B := by
  obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp h
  refine Ctx.ty_iff.mpr ⟨by rw [VarSymb.layer_step, hl]; simp [Step.levels], ?_⟩
  refine Stack.ref_step_iff.mpr ⟨_, hr, rfl, ?_, fun _ hA => by cases hA⟩
  rw [show w.layer + Step.levels .snd = w.layer by simp [Step.levels]]
  exact Stack.ref_layerAt hr

/-- An address of the focus is typed in `□`'s body stack (K's edges). -/
theorem Ctx.push_ref [ModalSys.KEdges] {Γ : Ctx} {w : VarSymb} {T : VarType}
    (h : Γ.ty w = some T) : Γ.push.layers.ref w = some T := by
  obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp h
  rw [Ctx.push_layers]
  exact (Stack.Le.of_prefix (List.prefix_append _ _)).ref w (Stack.ref_take hr (Int.le_of_eq hl))

theorem Ctx.push_layer_succ (Γ : Ctx) {w : VarSymb} (hl : w.layer = Γ.focus) (s : Step)
    (hs : s.levels = 1) : (VarSymb.step w s).layer = Γ.push.focus := by
  rw [VarSymb.layer_step, hl, hs]
  change (Γ.focus : ℤ) + 1 = ((Γ.focus + 1 : ℕ) : ℤ)
  omega

theorem Ctx.push_layerAt (Γ : Ctx) :
    (Γ.push.layers.layerAt ((Γ.focus : ℤ) + 1)).isSome := by
  have := Stack.layerAt_lt (L := Γ.push.layers) (j := Γ.focus + 1)
    (by rw [Ctx.push_layers, Ctx.length_push_aux]; omega)
  have e : ((Γ.focus + 1 : ℕ) : ℤ) = (Γ.focus : ℤ) + 1 := by push_cast; rfl
  rw [e] at this
  exact this

/-- A necessary address's value, in `□`'s body (K's edges). -/
theorem Ctx.ty_box [ModalSys.KEdges] {Γ : Ctx} {w : VarSymb} {A : VarType}
    (h : Γ.ty w = some (.VTypeBox A)) : Γ.push.ty (.step w .box) = some A := by
  obtain ⟨hl, -⟩ := Ctx.ty_iff.mp h
  refine Ctx.ty_iff.mpr ⟨Γ.push_layer_succ hl .box rfl, ?_⟩
  refine Stack.ref_step_iff.mpr ⟨_, Ctx.push_ref h, rfl, ?_, fun _ hA => by cases hA⟩
  rw [hl]
  exact Γ.push_layerAt

/-- A possible object's content is a witness of `□`'s body (K's edges). -/
theorem Ctx.push_wit_dia [ModalSys.KEdges] {Γ : Ctx} {x : VarSymb} {X : VarType}
    (hx : Γ.ty x = some (.VTypeDia X)) : Γ.push.wit (.step x .dia) = some X := by
  obtain ⟨hl, -⟩ := Ctx.ty_iff.mp hx
  refine Ctx.wit_iff.mpr ⟨Γ.push_layer_succ hl .dia rfl, ?_⟩
  refine Stack.wit_step_iff.mpr ⟨rfl, ?_, X, Ctx.push_ref hx, rfl⟩
  rw [hl]
  exact Γ.push_layerAt

/-- A possible address's content, in its own `◇`-body (K's edges). -/
theorem Ctx.ty_dia [ModalSys.KEdges] {Γ : Ctx} {x : VarSymb} {X : VarType}
    (hx : Γ.ty x = some (.VTypeDia X)) :
    (Γ.push.openW (.step x .dia)).ty (.step x .dia) = some X := by
  have hw := Ctx.wit_iff.mp ((Γ.push.le_openW (.step x .dia)).witF (Ctx.push_wit_dia hx))
  refine Ctx.ty_iff.mpr ⟨hw.1, Stack.ref_of_wit hw.2 ?_⟩
  rw [hw.1, Ctx.openW_layers]
  exact Stack.isOpened_openAt_self (by
    rw [Ctx.push_layers, Ctx.length_push_aux]; change Γ.focus + 1 < Γ.focus + 2; omega) _

/-- ⭐**η-expansion**: an address of the focus as a term of its type (K's edges). -/
def Term.eta [ModalSys.KEdges] : (T : VarType) → {Γ : Ctx} → (w : VarSymb) →
    Γ.ty w = some T → Term σ Γ T
  | .Var, _, w, h => .var w h
  | .VTypeOne, _, _, _ => .unit
  | .VTypeProd A B, _, _, h => .pair (Term.eta A _ (Ctx.ty_fst h)) (Term.eta B _ (Ctx.ty_snd h))
  | .VTypeBox A, _, _, h => .boxtm (Term.eta A _ (Ctx.ty_box h))
  | .VTypeDia A, _, w, h => .diatm w ⟨A, h⟩ (Term.eta A _ (Ctx.ty_dia h))

/-- The next free root of the focus, after it is added, has its type. -/
theorem Ctx.ty_addEntry (Γ : Ctx) (T : VarType) :
    (Γ.addEntry (.decl T)).ty (.root ⟨Γ.focus, .free Γ.nextName⟩) = some T :=
  Ctx.ty_iff.mpr ⟨rfl, Stack.ref_of_decl (Γ.decl_addEntry T)⟩

/-- A judgment context with a fresh entry is a judgment context. -/
theorem Ctx.Wf.addEntry {Γ : Ctx} (hw : Γ.Wf) (e : Entry) : (Γ.addEntry e).Wf :=
  ⟨hw.1.addEntry e, hw.2.addEntry e⟩

/-- ⭐**A binder opened at a fresh root**: the newest binder at the focus, instantiated at the
    η-expanded next free root (`∀`-introduction, `∃`-elimination). -/
def WFF.instFresh [ModalSys.KEdges] {Γ : Ctx} {T : VarType} (hw : Γ.Wf)
    (φ : WFF σ (Γ.bind 0 T) 1) : WFF σ (Γ.addEntry (.decl T)) 0 :=
  WFF.inst (hw.addEntry (.decl T)).2 (hw.addEntry (.decl T)).1
    (WFF.mono ((Γ.le_addEntry _).bind 0 T) φ) (Term.eta T _ (Γ.ty_addEntry T))

end V13
