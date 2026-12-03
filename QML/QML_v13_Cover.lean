import QML.QML_v13_EqH

/-!
# QML v13 — what the strong forms of T, 4 and D say

Spec §5.16.  Each strong law says that objects of some type at layer `i + d` come from objects at
layer `i`, along the arrow between them:

| law | `d` | `o`, at `i` | `n`, at `i + d` | `n` comes from `o` |
|---|---|---|---|---|
| `tBox` | 0 | `□A` | `A` | `o.box 0 ≡ n` |
| `tDia` | 0 | `◇A` | `A` | `◇⁰_{o.dia 0} (o.dia 0 ≡ n)` |
| `fBox` | 1 | `□A` | `□A` | `boxtm (o.box 2) ≡ n` |
| `fDia` | 1 | `◇A` | `◇A` | `diatm (o.dia 2) (o.dia 2) ≡ n` |
| `dExt` | 0 | `◇𝟙` | `𝟙` | `◇◇⁰_{o.dia 1} ⊤` (`n` says nothing) |

`Cover` lists the laws in force, and `Cover.says` is the last column, a formula of layer `i + d`.
The rule `Proof.cover` hands over a fresh `o` with it.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Objects of lower layers, read here -/

/-- A necessary object's value along an arrow. -/
theorem Ctx.ty_boxD {Δ : Ctx} {o : VarSymb} {A : VarType} {d : ℕ}
    (ho : Δ.layers.ref o = some (.VTypeBox A)) (hl : o.layer + d = Δ.focus)
    (hd : ModalSys.arr d = true) : Δ.ty (.step o (.box d)) = some A :=
  Ctx.ty_iff.mpr ⟨hl, Stack.ref_step_iff.mpr ⟨_, ho, VarType.step_box hd A,
    by change (Δ.layers.layerAt (o.layer + d)).isSome; rw [hl]; exact Stack.layerAt_lt Δ.wf,
    fun _ h => by cases h⟩⟩

/-- A possible object's content along an arrow, as a witness. -/
theorem Ctx.wit_diaD {Δ : Ctx} {o : VarSymb} {A : VarType} {d : ℕ}
    (ho : Δ.layers.ref o = some (.VTypeDia A)) (hl : o.layer + d = Δ.focus)
    (hd : ModalSys.arr d = true) : Δ.wit (.step o (.dia d)) = some A :=
  Ctx.wit_iff.mpr ⟨hl, Stack.wit_step_iff.mpr ⟨rfl,
    by change (Δ.layers.layerAt (o.layer + d)).isSome; rw [hl]; exact Stack.layerAt_lt Δ.wf,
    A, ho, VarType.step_dia hd A⟩⟩

/-- A witness is a value once it is opened. -/
theorem Ctx.ty_opened {Δ : Ctx} {y : VarSymb} {A : VarType} (hy : Δ.wit y = some A) :
    (Δ.openW y).ty y = some A := by
  have hw := Ctx.wit_iff.mp ((Δ.le_openW y).witF hy)
  refine Ctx.ty_iff.mpr ⟨hw.1, Stack.ref_of_wit hw.2 ?_⟩
  rw [hw.1, Ctx.openW_layers]
  exact Stack.isOpened_openAt_self Δ.wf _

/-- An address of the layers up to the focus, in `□`'s body stack. -/
theorem Ctx.push_ref_le {Δ : Ctx} {o : VarSymb} {T : VarType} (ho : Δ.layers.ref o = some T)
    (hl : o.layer ≤ Δ.focus) : Δ.push.layers.ref o = some T := by
  rw [Ctx.push_layers]
  exact (Stack.Le.of_prefix (List.prefix_append _ _)).ref o (Stack.ref_take ho hl)

/-- ⭐**A necessary object of a lower layer, kept here**: `boxtm` of its value one layer up. -/
def Term.keepBox {Δ : Ctx} (o : VarSymb) {A : VarType} {d : ℕ}
    (ho : Δ.layers.ref o = some (.VTypeBox A)) (hl : o.layer + d = Δ.focus)
    (hd : ModalSys.arr (d + 1) = true) : Term σ Δ (.VTypeBox A) :=
  .boxtm (Term.eta A (.step o (.box (d + 1))) (Ctx.ty_boxD (Δ := Δ.push)
    (Ctx.push_ref_le ho (hl ▸ Nat.le_add_right _ _)) (congrArg (· + 1) hl) hd))

theorem Ctx.poss_diaD {Δ : Ctx} {o : VarSymb} {A : VarType} {d : ℕ}
    (ho : Δ.layers.ref o = some (.VTypeDia A)) (hl : o.layer + d = Δ.focus)
    (hd : ModalSys.arr (d + 1) = true) : Δ.Poss (.step o (.dia (d + 1))) A :=
  have hle : o.layer ≤ Δ.focus := hl ▸ Nat.le_add_right _ _
  ⟨Ctx.wit_diaD (Δ := Δ.push) (Ctx.push_ref_le ho hle) (congrArg (· + 1) hl) hd, hle⟩

/-- ⭐**A possible object of a lower layer, kept here**: built on its content one layer up. -/
def Term.keepDia {Δ : Ctx} (o : VarSymb) {A : VarType} {d : ℕ}
    (ho : Δ.layers.ref o = some (.VTypeDia A)) (hl : o.layer + d = Δ.focus)
    (hd : ModalSys.arr (d + 1) = true) : Term σ Δ (.VTypeDia A) :=
  .diatm (.step o (.dia (d + 1))) ⟨A, Ctx.poss_diaD ho hl hd⟩
    (Term.eta A _ (Ctx.ty_opened (Ctx.poss_diaD ho hl hd).1))

/-! ## The laws -/

/-- ⭐**The strong laws in force**: objects of type `U` at layer `i + d` come from objects of
    type `T` at layer `i`. -/
inductive Cover : ℕ → VarType → VarType → Type where
  /-- Strong T: every object is a necessary object's value here. -/
  | tBox (hT : ModalSys.T = true) (hS : ModalSys.TStrong = true) (A : VarType) :
      Cover 0 (.VTypeBox A) A
  /-- Strong T, witnessed: every object is a possible object's content here. -/
  | tDia (hT : ModalSys.T = true) (hS : ModalSys.TStrongW = true) (A : VarType) :
      Cover 0 (.VTypeDia A) A
  /-- Strong 4: every necessary object one layer up is one of this layer, kept. -/
  | fBox (h4 : ModalSys.Four = true) (hS : ModalSys.FourStrong = true) (A : VarType) :
      Cover 1 (.VTypeBox A) (.VTypeBox A)
  /-- Strong 4, witnessed: the same for possible objects. -/
  | fDia (h4 : ModalSys.Four = true) (hS : ModalSys.FourStrongW = true) (A : VarType) :
      Cover 1 (.VTypeDia A) (.VTypeDia A)
  /-- Strong D: some possible object has a nonempty extent. -/
  | dExt (hS : ModalSys.DStrongW = true) : Cover 0 (.VTypeDia .VTypeOne) .VTypeOne

/-- ⭐**`n` comes from `o`.** -/
def Cover.says {d : ℕ} {T U : VarType} (c : Cover d T U) {Δ : Ctx} (o : VarSymb)
    (ho : Δ.layers.ref o = some T) (hl : o.layer + d = Δ.focus) (n : Term σ Δ U) : WFF σ Δ 0 :=
  match c, ho, hl, n with
  | .tBox hT _ A, ho, hl, n => WFF.eqH A (Term.eta A _ (Ctx.ty_boxD ho hl (ModalSys.arr_zero hT))) n
  | .tDia hT _ A, ho, hl, n =>
      .optx (.step o (.dia 0)) ⟨A, Ctx.wit_diaD ho hl (ModalSys.arr_zero hT)⟩
        (WFF.eqH A (Term.eta A _ (Ctx.ty_opened (Ctx.wit_diaD ho hl (ModalSys.arr_zero hT))))
          (Term.mono (Δ.le_openW _) n))
  | .fBox h4 _ A, ho, hl, n =>
      WFF.eqH (.VTypeBox A) (Term.keepBox o ho hl (ModalSys.arr_two h4 (Nat.le_refl 2))) n
  | .fDia h4 _ A, ho, hl, n =>
      WFF.eqH (.VTypeDia A) (Term.keepDia o ho hl (ModalSys.arr_two h4 (Nat.le_refl 2))) n
  | .dExt _, ho, hl, _ =>
      WFF.diaX o ⟨_, Ctx.push_wit_dia (Ctx.ty_iff.mpr ⟨hl, ho⟩)⟩ .top

/-! ## Weakening -/

theorem Term.mono_keepBox {Δ Δ' : Ctx} (h : Δ.Le Δ') (o : VarSymb) {A : VarType} {d : ℕ}
    (ho : Δ.layers.ref o = some (.VTypeBox A)) (hl : o.layer + d = Δ.focus)
    (hd : ModalSys.arr (d + 1) = true) (ho' : Δ'.layers.ref o = some (.VTypeBox A))
    (hl' : o.layer + d = Δ'.focus) :
    Term.mono h (Term.keepBox (σ := σ) o ho hl hd) = Term.keepBox o ho' hl' hd := by
  simp only [Term.keepBox, Term.mono, Term.mono_eta]

theorem Term.mono_keepDia {Δ Δ' : Ctx} (h : Δ.Le Δ') (o : VarSymb) {A : VarType} {d : ℕ}
    (ho : Δ.layers.ref o = some (.VTypeDia A)) (hl : o.layer + d = Δ.focus)
    (hd : ModalSys.arr (d + 1) = true) (ho' : Δ'.layers.ref o = some (.VTypeDia A))
    (hl' : o.layer + d = Δ'.focus) :
    Term.mono h (Term.keepDia (σ := σ) o ho hl hd) = Term.keepDia o ho' hl' hd := by
  simp only [Term.keepDia, Term.mono, Term.mono_eta]

/-- ⭐**Weakening commutes with the strong laws.** -/
theorem Cover.says_mono {d : ℕ} {T U : VarType} (c : Cover d T U) {Δ Δ' : Ctx} (h : Δ.Le Δ')
    (o : VarSymb) (ho : Δ.layers.ref o = some T) (hl : o.layer + d = Δ.focus) (n : Term σ Δ U)
    (ho' : Δ'.layers.ref o = some T) (hl' : o.layer + d = Δ'.focus) :
    WFF.mono h (c.says o ho hl n) = c.says o ho' hl' (Term.mono h n) := by
  cases c with
  | tBox hT hS A =>
      simp only [Cover.says]
      rw [WFF.eqH_mono, Term.mono_eta]
  | tDia hT hS A =>
      simp only [Cover.says, WFF.mono]
      rw [WFF.eqH_mono, Term.mono_eta, Term.mono_mono, Term.mono_mono]
  | fBox h4 hS A =>
      simp only [Cover.says]
      rw [WFF.eqH_mono, Term.mono_keepBox h o ho hl _ ho' hl']
  | fDia h4 hS A =>
      simp only [Cover.says]
      rw [WFF.eqH_mono, Term.mono_keepDia h o ho hl _ ho' hl']
  | dExt hS => rfl

/-- The strong laws relate a layer to itself or to the next. -/
theorem Cover.le_one {d : ℕ} {T U : VarType} (c : Cover d T U) : d ≤ 1 := by
  cases c
  · exact Nat.zero_le 1
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1
  · exact Nat.le_refl 1
  · exact Nat.zero_le 1

end V13
