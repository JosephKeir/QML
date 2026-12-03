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

/-- An address of the focus is typed in `□`'s body stack. -/
theorem Ctx.push_ref {Γ : Ctx} {w : VarSymb} {T : VarType}
    (h : Γ.ty w = some T) : Γ.push.layers.ref w = some T := by
  obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp h
  rw [Ctx.push_layers]
  exact (Stack.Le.of_prefix (List.prefix_append _ _)).ref w (Stack.ref_take hr (Nat.le_of_eq hl))

theorem Ctx.push_layerAt (Γ : Ctx) : (Γ.push.layers.layerAt (Γ.focus + 1)).isSome :=
  Stack.layerAt_lt Γ.push.wf

/-- A necessary address's value, in `□`'s body. -/
theorem Ctx.ty_box {Γ : Ctx} {w : VarSymb} {A : VarType}
    (h : Γ.ty w = some (.VTypeBox A)) : Γ.push.ty (.step w (.box 1)) = some A := by
  obtain ⟨hl, -⟩ := Ctx.ty_iff.mp h
  refine Ctx.ty_iff.mpr ⟨by rw [VarSymb.layer_step, hl]; rfl, ?_⟩
  refine Stack.ref_step_iff.mpr ⟨_, Ctx.push_ref h, rfl, ?_, fun _ hA => by cases hA⟩
  rw [hl]
  exact Γ.push_layerAt

/-- A possible object's content is a witness of `□`'s body. -/
theorem Ctx.push_wit_dia {Γ : Ctx} {x : VarSymb} {X : VarType}
    (hx : Γ.ty x = some (.VTypeDia X)) : Γ.push.wit (.step x (.dia 1)) = some X := by
  obtain ⟨hl, -⟩ := Ctx.ty_iff.mp hx
  refine Ctx.wit_iff.mpr ⟨by rw [VarSymb.layer_step, hl]; rfl, ?_⟩
  refine Stack.wit_step_iff.mpr ⟨rfl, ?_, X, Ctx.push_ref hx, rfl⟩
  rw [hl]
  exact Γ.push_layerAt

/-- A possible address's content, in its own `◇`-body. -/
theorem Ctx.ty_dia {Γ : Ctx} {x : VarSymb} {X : VarType}
    (hx : Γ.ty x = some (.VTypeDia X)) :
    (Γ.push.openW (.step x (.dia 1))).ty (.step x (.dia 1)) = some X := by
  have hw := Ctx.wit_iff.mp ((Γ.push.le_openW (.step x (.dia 1))).witF (Ctx.push_wit_dia hx))
  refine Ctx.ty_iff.mpr ⟨hw.1, Stack.ref_of_wit hw.2 ?_⟩
  rw [hw.1, Ctx.openW_layers]
  exact Stack.isOpened_openAt_self (by
    rw [Ctx.push_layers, Ctx.length_push_aux]; change Γ.focus + 1 < Γ.focus + 2; omega) _

/-- ⭐**η-expansion**: an address of the focus as a term of its type. -/
def Term.eta : (T : VarType) → {Γ : Ctx} → (w : VarSymb) →
    Γ.ty w = some T → Term σ Γ T
  | .Var, _, w, h => .var w h
  | .VTypeOne, _, _, _ => .unit
  | .VTypeProd A B, _, _, h => .pair (Term.eta A _ (Ctx.ty_fst h)) (Term.eta B _ (Ctx.ty_snd h))
  | .VTypeBox A, _, _, h => .boxtm (Term.eta A _ (Ctx.ty_box h))
  | .VTypeDia A, _, w, h =>
      .diatm (.step w (.dia 1)) ⟨A, Ctx.push_wit_dia h, Nat.le_of_eq (Ctx.ty_iff.mp h).1⟩
        (Term.eta A _ (Ctx.ty_dia h))

/-- Weakening an η-expansion is η-expanding in the larger context. -/
theorem Term.mono_eta :
    ∀ (U : VarType) {Γ Γ' : Ctx} (h : Γ.Le Γ') (w : VarSymb) (hw : Γ.ty w = some U),
      Term.mono h (Term.eta (σ := σ) U w hw) = Term.eta U w (h.ty hw)
  | .Var, _, _, _, _, _ => rfl
  | .VTypeOne, _, _, _, _, _ => rfl
  | .VTypeProd A B, _, _, h, _, _ => by
      simp only [Term.eta, Term.mono, Term.mono_eta A h, Term.mono_eta B h]
  | .VTypeBox A, _, _, h, _, _ => by simp only [Term.eta, Term.mono, Term.mono_eta A h.push]
  | .VTypeDia A, _, _, h, _, _ => by
      simp only [Term.eta, Term.mono, Term.mono_eta A (h.push.openW _)]

theorem Term.eta_congr (T : VarType) {Γ : Ctx} {w w' : VarSymb} (e : w = w')
    (h : Γ.ty w = some T) (h' : Γ.ty w' = some T) :
    (Term.eta T w h : Term σ Γ T) = Term.eta T w' h' := by
  subst e
  rfl

/-- A step one layer up, moved with the map continued above the focus. -/
theorem VarSymb.move_up {ρ : ℕ → ℕ} {w : VarSymb} {f : ℕ} (hw : w.layer = f) (s : ℕ → Step)
    (hs : ∀ d, (s d).move (upMap ρ f) f = s (upMap ρ f (f + d) - upMap ρ f f)) :
    (VarSymb.step w (s 1)).move (upMap ρ f) = .step (w.move ρ) (s 1) := by
  rw [VarSymb.move, hw, hs, upMap_succ, upMap_le (Nat.le_refl f), Nat.add_sub_cancel_left,
    w.move_congr fun l hl => upMap_le (hw ▸ hl)]

/-- ⭐**Moving an η-expanded address** η-expands the moved address. -/
theorem Term.move_eta {ρ : ℕ → ℕ} : ∀ (T : VarType) {Γ Γ' : Ctx} (h : Γ.Moves ρ Γ')
    (w : VarSymb) (hw : Γ.ty w = some T),
    Term.move h (Term.eta T w hw : Term σ Γ T) = Term.eta T (w.move ρ) (h.ty hw)
  | .Var, _, _, _, _, _ => rfl
  | .VTypeOne, _, _, _, _, _ => rfl
  | .VTypeProd A B, _, _, h, w, hw => by
      simp only [Term.eta, Term.move]
      rw [Term.move_eta A, Term.move_eta B]
      rfl
  | .VTypeBox A, Γ, Γ', h, w, hw => by
      simp only [Term.eta, Term.move]
      rw [Term.move_eta A]
      exact congrArg _ (Term.eta_congr A (VarSymb.move_up (Ctx.ty_iff.mp hw).1 .box
        fun _ => rfl) _ _)
  | .VTypeDia A, Γ, Γ', h, w, hw => by
      simp only [Term.eta, Term.move]
      have e := VarSymb.move_up (ρ := ρ) (Ctx.ty_iff.mp hw).1 .dia fun _ => rfl
      refine Term.diatm_congr_wit e _ _ ?_
      rw [Term.move_eta A, Term.mono_eta]
      exact Term.eta_congr A e _ _

/-- The next free root of the focus, after it is added, has its type. -/
theorem Ctx.ty_addEntry (Γ : Ctx) (T : VarType) :
    (Γ.addEntry (.decl T)).ty (.root ⟨Γ.focus, .free Γ.nextName⟩) = some T :=
  Ctx.ty_iff.mpr ⟨rfl, Stack.ref_of_decl (Γ.decl_addEntry T)⟩

/-- A judgment context with a fresh entry is a judgment context. -/
theorem Ctx.Wf.addEntry {Γ : Ctx} (hw : Γ.Wf) (e : Entry) : (Γ.addEntry e).Wf :=
  ⟨hw.1.addEntry e, hw.2.addEntry e⟩

/-- ⭐**A binder opened at a fresh root**: the newest binder at the focus, instantiated at the
    η-expanded next free root (`∀`-introduction, `∃`-elimination). -/
def WFF.instFresh {Γ : Ctx} {T : VarType} (hw : Γ.Wf)
    (φ : WFF σ (Γ.bind 0 T) 1) : WFF σ (Γ.addEntry (.decl T)) 0 :=
  WFF.inst (hw.addEntry (.decl T)).2 (hw.addEntry (.decl T)).1
    (WFF.mono ((Γ.le_addEntry _).bind 0 T) φ) (Term.eta T _ (Γ.ty_addEntry T))

end V13
