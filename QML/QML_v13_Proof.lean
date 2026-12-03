import QML.QML_v13_Cover

/-!
# QML v13 — the stacked natural deduction (K, D, T, 4 with `◇⁰` and `⇑`)

Spec §1.4, §3.1, §5.5.  A judgment `Proof σ Γ H φ` has the open layers `Γ.layers`, the focus
`Γ.focus`, the conclusion `φ` at the focus, and hypotheses `H`, each **with its own context**
(`Hyp`): a hypothesis is a formula at some layer, and it holds or not in an environment whatever
the focus.  So moving the focus (`⇑`, `□`-elimination, global `⊥`) leaves `H` alone, and `ax` takes
a hypothesis at any context included in the current one.  Exchange, contraction and weakening of
hypotheses are admissible (membership), not rules.

The modal primitives (spec §3.1):
* `box_intro` closes the **top** layer: the conclusion one layer down, with `□` added;
* ⭐`box_elim` reads a `□`-body at an open layer along an arrow (spec D16): the next one always, the
  same one under T, the later ones under 4.  It is the one rule that T and 4 change;
* `up_intro`, `up_elim` move the focus one layer down or up;
* `bot_elim` is global: `⊥` at any open layer gives anything at any other;
* `optx_intro`, `optx_elim`: `◇⁰` is an edit of the focus's layer (the witness opened);
* `weak`: a derivation carries over to a larger context, with the hypotheses that lie within the
  smaller stack (spec §5.5), so `□` can be introduced below the top;
* `D_open` (D): a fresh layer above the top;
* ⭐`cover` (strong T, 4 and D, spec §5.16): an object of layer `i + d` comes from a fresh object
  of layer `i`.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- ⭐**A hypothesis**: a formula with its own context. -/
abbrev Hyp (σ : Signature) := Σ Γ : Ctx, WFF σ Γ 0

/-- The focus `d` layers up, the stack unchanged. -/
def Ctx.raise (Γ : Ctx) (d : ℕ) (h : Γ.focus + d < Γ.layers.length) : Ctx :=
  ⟨Γ.layers, Γ.focus + d, h⟩

/-- The hypotheses' contexts lie within the stack. -/
def HypsIn (H : List (Hyp σ)) (L : Stack) : Prop := ∀ h ∈ H, h.1.layers.Le L

/-- A fresh layer above the top, the focus unchanged. -/
def Ctx.extendTop (Γ : Ctx) : Ctx :=
  ⟨Γ.layers ++ [Layer.empty], Γ.focus, by
    have := Γ.wf; simp only [List.length_append, List.length_singleton]; omega⟩

theorem Ctx.push_moves_raise (Γ : Ctx) {d : ℕ} (hd : ModalSys.arr d = true)
    (h : Γ.focus + d < Γ.layers.length) : Γ.push.Moves (dropMap Γ.focus d) (Γ.raise d h) :=
  Ctx.push_moves hd rfl (Stack.take_le _ _)

theorem Ctx.push_le_raise (Γ : Ctx) (h : Γ.focus + 1 < Γ.layers.length) :
    Γ.push.Le (Γ.raise 1 h) :=
  ⟨rfl, Stack.Le.append_empty (Stack.take_le _ _)
    (by change _ < Γ.layers.length; rw [List.length_take]; omega)⟩

theorem Ctx.openW_le {Γ : Ctx} {y : VarSymb} (ho : Γ.layers.isOpened Γ.focus y = true) :
    (Γ.openW y).Le Γ := by
  refine ⟨rfl, Stack.Le.of_getElem? (by rw [Ctx.openW_layers, Stack.length_openAt])
    fun i ℓ hi => ?_⟩
  rw [Ctx.openW_layers, Stack.openAt, Stack.getElem?_modifyAt] at hi
  split_ifs at hi with he
  · subst he
    cases hℓ : Γ.layers[Γ.focus]? with
    | none => rw [hℓ] at hi; cases hi
    | some ℓ₀ =>
        rw [hℓ] at hi
        cases hi
        refine ⟨ℓ₀, rfl, List.prefix_refl _, fun _ _ h => h, fun z hz => ?_⟩
        simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hz
        · unfold Stack.isOpened at ho
          rw [Stack.layerAt_eq, hℓ] at ho
          exact of_decide_eq_true ho
  · exact ⟨ℓ, hi, Layer.Le.refl ℓ⟩

theorem Ctx.le_extendTop (Γ : Ctx) : Γ.Le Γ.extendTop :=
  ⟨rfl, Stack.Le.of_prefix (List.prefix_append _ _)⟩

theorem Ctx.raise_addEntry_lt {Γ : Ctx} {d : ℕ} (h : Γ.focus + d < Γ.layers.length) (e : Entry) :
    (Γ.addEntry e).focus + d < (Γ.addEntry e).layers.length := by
  rw [Ctx.addEntry_layers, Stack.length_modifyAt]
  exact h

theorem Ctx.raise_le_addEntry {Γ : Ctx} {d : ℕ} (h : Γ.focus + d < Γ.layers.length) (e : Entry) :
    (Γ.raise d h).Le ((Γ.addEntry e).raise d (Ctx.raise_addEntry_lt h e)) :=
  ⟨rfl, (Γ.le_addEntry e).layers⟩

/-- ⭐**The fact `cover` hands over**: `n` comes from the fresh root of the focus. -/
def Cover.fact {d : ℕ} {T U : VarType} (c : Cover d T U) {Γ : Ctx}
    (h : Γ.focus + d < Γ.layers.length) (n : Term σ (Γ.raise d h) U) :
    WFF σ ((Γ.addEntry (.decl T)).raise d (Ctx.raise_addEntry_lt h _)) 0 :=
  c.says (.root ⟨Γ.focus, .free Γ.nextName⟩) (Ctx.ty_iff.mp (Γ.ty_addEntry T)).2 rfl
    (Term.mono (Ctx.raise_le_addEntry h _) n)

/-- ⭐**The stacked natural deduction** (K, D, T and 4, with `◇⁰` and `⇑`). -/
inductive Proof (σ : Signature) : (Γ : Ctx) → List (Hyp σ) → WFF σ Γ 0 → Type
    where
  /-- A hypothesis, at any context included in the current one. -/
  | ax {Γ Γ' : Ctx} {H : List (Hyp σ)} {ψ : WFF σ Γ' 0} (hm : ⟨Γ', ψ⟩ ∈ H) (h : Γ'.Le Γ) :
      Proof σ Γ H (ψ.mono h)
  | top_intro {Γ : Ctx} {H : List (Hyp σ)} : Proof σ Γ H .top
  /-- ⭐**`⊥` is global**: at any open layer it gives anything at any other. -/
  | bot_elim {Γ Γ' : Ctx} {H : List (Hyp σ)} (hl : Γ'.layers = Γ.layers) (φ : WFF σ Γ 0) :
      Proof σ Γ' H .bot → Proof σ Γ H φ
  | and_intro {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ 0} :
      Proof σ Γ H φ → Proof σ Γ H ψ → Proof σ Γ H (φ.and ψ)
  | and_elim1 {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ 0} :
      Proof σ Γ H (φ.and ψ) → Proof σ Γ H φ
  | and_elim2 {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ 0} :
      Proof σ Γ H (φ.and ψ) → Proof σ Γ H ψ
  | or_intro1 {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ 0} (ψ : WFF σ Γ 0) :
      Proof σ Γ H φ → Proof σ Γ H (φ.or ψ)
  | or_intro2 {Γ : Ctx} {H : List (Hyp σ)} (φ : WFF σ Γ 0) {ψ : WFF σ Γ 0} :
      Proof σ Γ H ψ → Proof σ Γ H (φ.or ψ)
  | or_elim {Γ : Ctx} {H : List (Hyp σ)} {φ ψ χ : WFF σ Γ 0} :
      Proof σ Γ H (φ.or ψ) → Proof σ Γ (⟨Γ, φ⟩ :: H) χ → Proof σ Γ (⟨Γ, ψ⟩ :: H) χ →
      Proof σ Γ H χ
  | imp_intro {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ 0} :
      Proof σ Γ (⟨Γ, φ⟩ :: H) ψ → Proof σ Γ H (φ.imp ψ)
  | imp_elim {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ 0} :
      Proof σ Γ H (φ.imp ψ) → Proof σ Γ H φ → Proof σ Γ H ψ
  | lem {Γ : Ctx} {H : List (Hyp σ)} (φ : WFF σ Γ 0) : Proof σ Γ H (φ.or φ.neg)
  /-- `∀`-introduction: the slot instantiated at the (η-expanded) next free root of the focus. -/
  | all_intro {Γ : Ctx} {H : List (Hyp σ)} (hw : Γ.Wf) {T : VarType}
      {φ : WFF σ (Γ.bind 0 T) 1} :
      Proof σ (Γ.addEntry (.decl T)) H (WFF.instFresh hw φ) → Proof σ Γ H (.all T φ)
  | all_elim {Γ : Ctx} {H : List (Hyp σ)} (hw : Γ.Wf) {T : VarType} {φ : WFF σ (Γ.bind 0 T) 1}
      (t : Term σ Γ T) : Proof σ Γ H (.all T φ) → Proof σ Γ H (WFF.inst hw.2 hw.1 φ t)
  | ex_intro {Γ : Ctx} {H : List (Hyp σ)} (hw : Γ.Wf) {T : VarType} {φ : WFF σ (Γ.bind 0 T) 1}
      (t : Term σ Γ T) : Proof σ Γ H (WFF.inst hw.2 hw.1 φ t) → Proof σ Γ H (.ex T φ)
  | ex_elim {Γ : Ctx} {H : List (Hyp σ)} (hw : Γ.Wf) {T : VarType} {φ : WFF σ (Γ.bind 0 T) 1}
      {χ : WFF σ Γ 0} :
      Proof σ Γ H (.ex T φ) →
      Proof σ (Γ.addEntry (.decl T)) (⟨_, WFF.instFresh hw φ⟩ :: H)
        (χ.mono (Γ.le_addEntry _)) →
      Proof σ Γ H χ
  | eq_intro {Γ : Ctx} {H : List (Hyp σ)} (t : Term σ Γ .Var) : Proof σ Γ H (.eq t t)
  | eq_elim {Γ : Ctx} {H : List (Hyp σ)} (hw : Γ.Wf) {φ : WFF σ (Γ.bind 0 .Var) 1}
      (s t : Term σ Γ .Var) :
      Proof σ Γ H (.eq s t) → Proof σ Γ H (WFF.inst hw.2 hw.1 φ s) →
      Proof σ Γ H (WFF.inst hw.2 hw.1 φ t)
  /-- ⭐**`□`-introduction closes the top layer.** -/
  | box_intro {Γ : Ctx} {H : List (Hyp σ)} (htop : Γ.focus + 1 = Γ.layers.length)
      {φ : WFF σ Γ.push 0} : Proof σ Γ.push H φ → Proof σ Γ H (.box φ)
  /-- ⭐**`□`-elimination along an arrow**: the body, read at an open layer `d` up. -/
  | box_elim {Γ : Ctx} {H : List (Hyp σ)} {d : ℕ} (hd : ModalSys.arr d = true)
      (h : Γ.focus + d < Γ.layers.length) (hs : Γ.layers.BndBelow 0) {φ : WFF σ Γ.push 0} :
      Proof σ Γ H (.box φ) →
      Proof σ (Γ.raise d h) H (φ.move (Γ.push_moves_raise hd h) (hs.push _))
  | up_intro {Γ : Ctx} {H : List (Hyp σ)} (hh : 0 < Γ.focus) {φ : WFF σ Γ.down 0} :
      Proof σ Γ.down H φ → Proof σ Γ H (.up hh φ)
  | up_elim {Γ : Ctx} {H : List (Hyp σ)} (hh : 0 < Γ.focus) {φ : WFF σ Γ.down 0} :
      Proof σ Γ H (.up hh φ) → Proof σ Γ.down H φ
  /-- `◇⁰`-introduction where the witness is already opened. -/
  | optx_intro {Γ : Ctx} {H : List (Hyp σ)} {y : VarSymb} (hy : ∃ X, Γ.wit y = some X)
      (ho : Γ.layers.isOpened Γ.focus y = true) {φ : WFF σ (Γ.openW y) 0} :
      Proof σ Γ H (φ.mono (Ctx.openW_le ho)) → Proof σ Γ H (.optx y hy φ)
  /-- ⭐**`◇⁰`-elimination: the focus's layer edited**, the witness opened. -/
  | optx_elim {Γ : Ctx} {H : List (Hyp σ)} {y : VarSymb} {hy : ∃ X, Γ.wit y = some X}
      {φ : WFF σ (Γ.openW y) 0} {χ : WFF σ Γ 0} :
      Proof σ Γ H (.optx y hy φ) → Proof σ (Γ.openW y) (⟨_, φ⟩ :: H) (χ.mono (Γ.le_openW y)) →
      Proof σ Γ H χ
  /-- ⭐**Weakening by a larger context** (spec §5.5: open layers above the focus, more entries):
      the hypotheses used must lie within the smaller stack. -/
  | weak {Γ Γ' : Ctx} {H H' : List (Hyp σ)} (h : Γ.Le Γ') (hsub : ∀ x ∈ H', x ∈ H)
      (hin : HypsIn H' Γ.layers) {φ : WFF σ Γ 0} : Proof σ Γ H' φ → Proof σ Γ' H (φ.mono h)
  /-- D: a fresh layer above the top. -/
  | D_open {Γ : Ctx} {H : List (Hyp σ)} (hD : ModalSys.D = true) {χ : WFF σ Γ 0} :
      Proof σ Γ.extendTop H (χ.mono Γ.le_extendTop) → Proof σ Γ H χ
  /-- ⭐**The strong laws of T, 4 and D**, as an `∃`-elimination across layers: `n`, at layer
      `i + d`, comes from a fresh `o` at layer `i`. -/
  | cover {Γ : Ctx} {H : List (Hyp σ)} (hw : Γ.Wf) {d : ℕ} {T U : VarType} (c : Cover d T U)
      (h : Γ.focus + d < Γ.layers.length) (n : Term σ (Γ.raise d h) U) {χ : WFF σ Γ 0} :
      Proof σ (Γ.addEntry (.decl T)) (⟨_, c.fact h n⟩ :: H) (χ.mono (Γ.le_addEntry _)) →
      Proof σ Γ H χ

end V13
