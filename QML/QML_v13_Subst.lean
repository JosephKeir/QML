import QML.QML_v13_Move

/-!
# QML v13 — substitution

Spec §5.7.  A substitution gives an **entry** to every root of the source stack; the entries of
items and contents are computed along the steps (`Subst.at`), with modal β at `boxtm` (`u.box` of
`boxtm t` is `t`) and `diatm` (`u.dia` of `diatm y t` is the witness `y`, read through `t`).

* **Entries carry their own context** (`SubE.tm Δ₀ T t`): weakening a substitution costs nothing,
  and an entry is weakened only where it is used (`SubE.toVar`).
* ⭐**The invariant** (`SubE.Fits`): the image of an address at layer `j` lives on the target's
  layers up to `j`.  So `□`'s truncation keeps every entry (`Subst.Ok.push`), and `⇑` changes
  nothing.  There are no substitution stacks and no homes.
* **Witnesses** (`SubE.FitsW`) go to witnesses (`ren z`, or `body z b`: the witness `z` read
  through `b`), or to present (`tm`) or absent (`absent`) values (spec §3.5).  `◇⁰_y` follows its
  witness's image: it is kept for a witness, dropped for a present value, `⊥` for an absent one.
* **`Ok`** checks the declared roots, the witness roots and the openings; `Subst.Ok.fits` gives
  every address its fit.

Modal β is one operation for every axiom (spec §5.13): the step `box d` into `boxtm t` is `t`, moved
from the layer above to the layer `d` up (`SubE.projTm`, `Term.move`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Entries -/

/-- ⭐**An entry**: nothing (`hide`), an address of the target (`ren`), a term with its own
    context (`tm`), a witness read through a body (`body z b`: present where `z`'s content is,
    with content `b`), or an absent value (`absent`, for witnesses only). -/
inductive SubE (σ : Signature) : Type where
  | hide
  | ren (w : VarSymb)
  | tm (Δ₀ : Ctx) (T : VarType) (t : Term σ Δ₀ T)
  | body (z : VarSymb) (Δ₀ : Ctx) (T : VarType) (b : Term σ Δ₀ T)
  | absent

namespace SubE

/-- A step into a term: components of a pair; the value of `boxtm t` `d` layers up (`t`, moved
    there); the content of `diatm y t` `d` layers up (the witness `y`, read through `t`, both
    moved). -/
def projTm (Δ₀ : Ctx) : (T : VarType) → Term σ Δ₀ T → Step → SubE σ
  | _, .pair t _, .fst => .tm Δ₀ _ t
  | _, .pair _ t, .snd => .tm Δ₀ _ t
  | _, .boxtm t, .box d =>
      if hd : ModalSys.arr d = true then .tm (Δ₀.pushN d) _ (Term.move (Δ₀.push_moves_pushN hd) t)
      else .hide
  | _, .diatm y _ t, .dia d =>
      if hd : ModalSys.arr d = true then
        .body (y.move (dropMap Δ₀.focus d)) ((Δ₀.pushN d).openW (y.move (dropMap Δ₀.focus d))) _
          (Term.move ((Δ₀.push_moves_pushN hd).openW y) t)
      else .hide
  | _, _, _ => .hide

/-- ⭐**A step into an entry.** -/
def proj : SubE σ → Step → SubE σ
  | .ren w, s => .ren (.step w s)
  | .tm Δ₀ T t, s => projTm Δ₀ T t s
  | .body _ Δ₀ T t, s => projTm Δ₀ T t s
  | _, _ => .hide

/-- The witness a witness entry lands on. -/
def wIdx : SubE σ → VarSymb
  | .ren z => z
  | .body z _ _ _ => z
  | _ => .root ⟨0, .free 0⟩

/-- The entry lands on a witness of the target: `◇⁰` survives. -/
def isWit : SubE σ → Bool
  | .ren _ => true
  | .body _ _ _ _ => true
  | _ => false

end SubE

/-! ## Substitutions -/

/-- ⭐**A substitution**: an entry for every root. -/
structure Subst (σ : Signature) where
  root : Root → SubE σ

namespace Subst

/-- ⭐**The entry at an address**, computed along its steps. -/
def «at» (θ : Subst σ) : VarSymb → SubE σ
  | .root r => θ.root r
  | .step v s => (θ.at v).proj s

/-- The entry at an address depends only on its root's. -/
theorem at_congr {θ θ' : Subst σ} :
    ∀ v : VarSymb, θ.root v.rt = θ'.root v.rt → θ.at v = θ'.at v
  | .root _, h => h
  | .step v s, h => by
      change (θ.at v).proj s = (θ'.at v).proj s
      rw [at_congr v h]

/-- The identity. -/
def id : Subst σ := ⟨fun r => .ren (.root r)⟩

theorem at_id : ∀ v : VarSymb, (Subst.id : Subst σ).at v = .ren v
  | .root _ => rfl
  | .step v s => by
      change ((Subst.id : Subst σ).at v).proj s = _
      rw [at_id v]
      rfl

/-- Under a binder at layer `j`: the source slot `d` goes to the target slot `d'`. -/
def under (θ : Subst σ) (j d d' : ℕ) : Subst σ where
  root r := if r = ⟨j, .bnd d⟩ then .ren (.root ⟨j, .bnd d'⟩) else θ.root r

end Subst

/-! ## Fitting the target -/

/-- ⭐**A context at layer `j` of a target stack**: focused at `j`, within the layers up to `j`. -/
def Ctx.At (Δ₀ : Ctx) (L : Stack) (j : ℕ) : Prop :=
  Δ₀.focus = j ∧ Stack.Le Δ₀.layers (L.take (j + 1))

/-- The target grows at the layers up to `j`. -/
def Stack.LeTo (L L' : Stack) (j : ℕ) : Prop := Stack.Le (L.take (j + 1)) (L'.take (j + 1))

namespace SubE

/-- ⭐**An entry fits a value** of type `T` at layer `j` of the target `L`: an address of the
    layers up to `j`, or a term whose context sits at layer `j` of `L`. -/
def Fits (L : Stack) (j : ℕ) : SubE σ → VarType → Prop
  | .ren w, T => w.layer = j ∧ Stack.ref (L.take (j + 1)) w = some T
  | .tm Δ₀ U _, T => U = T ∧ Δ₀.At L j
  | .body z Δ₀ U _, T => U = T ∧ Δ₀.At L j ∧ ∃ Z, Stack.ref (L.take (j + 1)) z = some Z
  | _, _ => False

/-- ⭐**An entry fits a witness** with content type `X` at layer `j`: a witness of the target, a
    witness read through a body whose context has it opened, a present value, or absent. -/
def FitsW (L : Stack) (j : ℕ) : SubE σ → VarType → Prop
  | .ren z, X => z.layer = j ∧ Stack.wit (L.take (j + 1)) z = some X
  | .tm Δ₀ U _, X => U = X ∧ Δ₀.At L j
  | .body z Δ₀ U _, X => U = X ∧ z.layer = j ∧ (∃ Z, Stack.wit (L.take (j + 1)) z = some Z) ∧
      Δ₀.At (L.openAt j z) j
  | .absent, _ => True
  | .hide, _ => False

end SubE

/-! ### Growing the target -/

theorem Stack.Le.leTo {L L' : Stack} (h : L.Le L') (j : ℕ) : Stack.LeTo L L' j := h.take _

theorem Stack.take_push {L : Stack} {j f : ℕ} (hj : j ≤ f) (hf : f < L.length) :
    (L.take (f + 1) ++ [Layer.empty]).take (j + 1) = L.take (j + 1) := by
  rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
    Nat.min_eq_left (by omega)]

theorem Stack.leTo_push {L : Stack} {j f : ℕ} (hj : j ≤ f) (hf : f < L.length) :
    Stack.LeTo L (L.take (f + 1) ++ [Layer.empty]) j := by
  unfold Stack.LeTo
  rw [Stack.take_push hj hf]
  exact Stack.Le.refl _

theorem Stack.LeTo.openAt {L L' : Stack} {j : ℕ} (h : Stack.LeTo L L' j) (z : VarSymb) :
    Stack.LeTo (L.openAt j z) (L'.openAt j z) j := by
  unfold Stack.LeTo
  rw [Stack.take_openAt L (Nat.lt_succ_self j), Stack.take_openAt L' (Nat.lt_succ_self j)]
  exact Stack.Le.openAt h j z

theorem Ctx.At.mono {Δ₀ : Ctx} {L L' : Stack} {j : ℕ} (h : Δ₀.At L j) (hR : Stack.LeTo L L' j) :
    Δ₀.At L' j :=
  ⟨h.1, h.2.trans hR⟩

theorem SubE.Fits.mono {e : SubE σ} {L L' : Stack} {j : ℕ} {T : VarType} (h : e.Fits L j T)
    (hR : Stack.LeTo L L' j) : e.Fits L' j T := by
  cases e with
  | ren w => exact ⟨h.1, hR.ref w h.2⟩
  | tm _ _ _ => exact ⟨h.1, h.2.mono hR⟩
  | body _ _ _ _ =>
      obtain ⟨h1, h2, Z, hZ⟩ := h
      exact ⟨h1, h2.mono hR, Z, hR.ref _ hZ⟩
  | hide => exact h.elim
  | absent => exact h.elim

theorem SubE.FitsW.mono {e : SubE σ} {L L' : Stack} {j : ℕ} {X : VarType} (h : e.FitsW L j X)
    (hR : Stack.LeTo L L' j) : e.FitsW L' j X := by
  cases e with
  | ren z => exact ⟨h.1, hR.wit z h.2⟩
  | tm _ _ _ => exact ⟨h.1, h.2.mono hR⟩
  | body z _ _ _ =>
      obtain ⟨h1, h2, ⟨Z, hZ⟩, h4⟩ := h
      exact ⟨h1, h2, ⟨Z, hR.wit z hZ⟩, h4.mono (hR.openAt z)⟩
  | hide => exact h.elim
  | absent => trivial

/-! ### Steps into entries -/

/-- Fresh layers above a context at layer `j` fit within the layers there. -/
theorem Ctx.At.pushN {Δ₀ : Ctx} {L : Stack} {j d : ℕ} (h : Δ₀.At L j) (hj : j + d < L.length) :
    (Δ₀.pushN d).At L (j + d) := by
  have hl : j + d < (L.take (j + d + 1)).length := by rw [List.length_take]; omega
  have := Ctx.pushN_le (Γ := Δ₀) (Δ := ⟨L.take (j + d + 1), j + d, hl⟩) (d := d)
    (by rw [h.1]) ((Stack.take_le _ _).trans (h.2.trans (Stack.take_le_take L (by omega))))
  exact ⟨this.focus, this.layers⟩

/-- `□`'s body context sits one layer up. -/
theorem Ctx.At.push {Δ₀ : Ctx} {L : Stack} {j : ℕ} (h : Δ₀.At L j) (hj : j + 1 < L.length) :
    Δ₀.push.At L (j + 1) := h.pushN hj

/-- `◇⁰`'s body context opens the witness at the same layer. -/
theorem Ctx.At.openW {Δ₀ : Ctx} {L : Stack} {j : ℕ} (h : Δ₀.At L j) (z : VarSymb) :
    (Δ₀.openW z).At (L.openAt j z) j := by
  refine ⟨h.1, ?_⟩
  rw [Ctx.openW_layers, h.1, Stack.take_openAt L (Nat.lt_succ_self j)]
  exact h.2.openAt j z

theorem Stack.layerAt_lt {L : Stack} {j : ℕ} (hj : j < L.length) : (L.layerAt j).isSome := by
  rw [Stack.layerAt_eq, List.getElem?_eq_getElem hj]
  rfl

theorem SubE.Fits.proj_fst {e : SubE σ} {L : Stack} {j : ℕ} {A B : VarType}
    (h : e.Fits L j (.VTypeProd A B)) : (e.proj .fst).Fits L j A := by
  cases e with
  | ren w =>
      refine ⟨by rw [VarSymb.layer_step, h.1]; rfl, Stack.ref_step_iff.mpr
        ⟨_, h.2, rfl, ?_, fun _ hA => by cases hA⟩⟩
      rw [show w.layer + Step.levels .fst = w.layer from by simp [Step.levels]]
      exact Stack.ref_layerAt h.2
  | tm Δ₀ U t =>
      obtain ⟨rfl, hA⟩ := h
      cases t with
      | pair a _ => exact ⟨rfl, hA⟩
  | body _ Δ₀ U t =>
      obtain ⟨rfl, hA, -⟩ := h
      cases t with
      | pair a _ => exact ⟨rfl, hA⟩
  | hide => exact h.elim
  | absent => exact h.elim

theorem SubE.Fits.proj_snd {e : SubE σ} {L : Stack} {j : ℕ} {A B : VarType}
    (h : e.Fits L j (.VTypeProd A B)) : (e.proj .snd).Fits L j B := by
  cases e with
  | ren w =>
      refine ⟨by rw [VarSymb.layer_step, h.1]; rfl, Stack.ref_step_iff.mpr
        ⟨_, h.2, rfl, ?_, fun _ hA => by cases hA⟩⟩
      rw [show w.layer + Step.levels .snd = w.layer from by simp [Step.levels]]
      exact Stack.ref_layerAt h.2
  | tm Δ₀ U t =>
      obtain ⟨rfl, hA⟩ := h
      cases t with
      | pair _ b => exact ⟨rfl, hA⟩
  | body _ Δ₀ U t =>
      obtain ⟨rfl, hA, -⟩ := h
      cases t with
      | pair _ b => exact ⟨rfl, hA⟩
  | hide => exact h.elim
  | absent => exact h.elim

/-- An address of the layers up to `j` steps up into the layers up to `j + d`. -/
theorem Stack.ref_up {L : Stack} {j : ℕ} {w : VarSymb} {U : VarType} (d : ℕ)
    (h : Stack.ref (L.take (j + 1)) w = some U) : Stack.ref (L.take (j + d + 1)) w = some U :=
  (Stack.take_le_take L (by omega)).ref w h

theorem Stack.layerAt_up {L : Stack} {j : ℕ} (hj : j < L.length) :
    (Stack.layerAt (L.take (j + 1)) j).isSome :=
  Stack.layerAt_lt (by rw [List.length_take]; omega)

/-- ⭐**A necessary-object entry's value along an arrow.** -/
theorem SubE.Fits.proj_box {e : SubE σ} {L : Stack} {j d : ℕ} {A : VarType}
    (h : e.Fits L j (.VTypeBox A)) (hd : ModalSys.arr d = true) (hj : j + d < L.length) :
    (e.proj (.box d)).Fits L (j + d) A := by
  cases e with
  | ren w =>
      obtain ⟨rfl, hw⟩ := h
      exact ⟨rfl, Stack.ref_step_iff.mpr ⟨_, Stack.ref_up d hw, VarType.step_box hd A,
        Stack.layerAt_up hj, fun _ hA => by cases hA⟩⟩
  | tm Δ₀ U t =>
      obtain ⟨rfl, hA⟩ := h
      cases t with
      | boxtm t =>
          simp only [SubE.proj, SubE.projTm, dif_pos hd]
          exact ⟨rfl, hA.pushN hj⟩
  | body _ Δ₀ U t =>
      obtain ⟨rfl, hA, -⟩ := h
      cases t with
      | boxtm t =>
          simp only [SubE.proj, SubE.projTm, dif_pos hd]
          exact ⟨rfl, hA.pushN hj⟩
  | hide => exact h.elim
  | absent => exact h.elim

/-- A witness of `□`'s body, moved along an arrow, from a context at layer `j`. -/
theorem Ctx.At.moveWit {Δ₀ : Ctx} {L : Stack} {j d : ℕ} (h : Δ₀.At L j)
    (hd : ModalSys.arr d = true) (hj : j + d < L.length) {y : VarSymb} {X : VarType}
    (hy : Δ₀.push.wit y = some X) : (y.move (dropMap Δ₀.focus d)).layer = j + d ∧
      Stack.wit (L.take (j + d + 1)) (y.move (dropMap Δ₀.focus d)) = some X := by
  obtain ⟨hl, hw⟩ := Ctx.wit_iff.mp ((Δ₀.push_moves_pushN hd).witF hy)
  have hp := h.pushN hj
  exact ⟨by rw [hl, hp.1], hp.2.wit _ hw⟩

/-- ⭐**A possible-object entry's content along an arrow.** -/
theorem SubE.Fits.proj_dia {e : SubE σ} {L : Stack} {j d : ℕ} {A : VarType}
    (h : e.Fits L j (.VTypeDia A)) (hd : ModalSys.arr d = true) (hj : j + d < L.length) :
    (e.proj (.dia d)).FitsW L (j + d) A := by
  cases e with
  | ren w =>
      obtain ⟨rfl, hw⟩ := h
      exact ⟨rfl, Stack.wit_step_iff.mpr ⟨rfl, Stack.layerAt_up hj, A, Stack.ref_up d hw,
        VarType.step_dia hd A⟩⟩
  | tm Δ₀ U t =>
      obtain ⟨rfl, hA⟩ := h
      cases t with
      | diatm y hy t =>
          obtain ⟨X, hX⟩ := hy
          obtain ⟨h1, h2⟩ := hA.moveWit hd hj hX.1
          simp only [SubE.proj, SubE.projTm, dif_pos hd]
          exact ⟨rfl, h1, ⟨X, h2⟩, (hA.pushN hj).openW _⟩
  | body _ Δ₀ U t =>
      obtain ⟨rfl, hA, -⟩ := h
      cases t with
      | diatm y hy t =>
          obtain ⟨X, hX⟩ := hy
          obtain ⟨h1, h2⟩ := hA.moveWit hd hj hX.1
          simp only [SubE.proj, SubE.projTm, dif_pos hd]
          exact ⟨rfl, h1, ⟨X, h2⟩, (hA.pushN hj).openW _⟩
  | hide => exact h.elim
  | absent => exact h.elim

/-- The witness of a possible-object entry's content, `d` layers up. -/
abbrev SubE.dw (e : SubE σ) (d : ℕ) : VarSymb := (e.proj (.dia d)).wIdx

/-- The content of a possible-object entry lands on a witness. -/
theorem SubE.Fits.isWit_dia {e : SubE σ} {L : Stack} {j d : ℕ} {A : VarType}
    (h : e.Fits L j (.VTypeDia A)) (hd : ModalSys.arr d = true) :
    (e.proj (.dia d)).isWit = true := by
  cases e with
  | ren w => rfl
  | tm Δ₀ U t =>
      obtain ⟨rfl, -⟩ := h
      cases t with
      | diatm y hy t => simp only [SubE.proj, SubE.projTm, dif_pos hd, SubE.isWit]
  | body _ Δ₀ U t =>
      obtain ⟨rfl, -, -⟩ := h
      cases t with
      | diatm y hy t => simp only [SubE.proj, SubE.projTm, dif_pos hd, SubE.isWit]
  | hide => exact h.elim
  | absent => exact h.elim

/-- The witness of a possible-object entry's content belongs to a possible object of its layer or
    below. -/
theorem SubE.Fits.base_dia {e : SubE σ} {L : Stack} {j d : ℕ} {A : VarType}
    (h : e.Fits L j (.VTypeDia A)) (hd : ModalSys.arr d = true) : (e.dw d).base ≤ j := by
  have key : ∀ {Δ₀ : Ctx} (_ : Δ₀.focus = j) (y : VarSymb) (_ : y.base ≤ Δ₀.focus),
      (y.move (dropMap Δ₀.focus d)).base ≤ j := fun {Δ₀} hf y hy => by
    rw [VarSymb.base_move (ArrMap.drop _ hd), dropMap_le hy, ← hf]
    exact hy
  cases e with
  | ren w => exact Nat.le_of_eq h.1
  | tm Δ₀ U t =>
      obtain ⟨rfl, hA⟩ := h
      cases t with
      | diatm y hy t =>
          simp only [SubE.dw, SubE.proj, SubE.projTm, dif_pos hd, SubE.wIdx]
          exact key hA.1 y (hy.elim fun _ h => h.2)
  | body _ Δ₀ U t =>
      obtain ⟨rfl, hA, -⟩ := h
      cases t with
      | diatm y hy t =>
          simp only [SubE.dw, SubE.proj, SubE.projTm, dif_pos hd, SubE.wIdx]
          exact key hA.1 y (hy.elim fun _ h => h.2)
  | hide => exact h.elim
  | absent => exact h.elim

/-- ⭐**Opening a witness's image**: a witness entry fits a value once its witness is opened. -/
theorem SubE.FitsW.fits_openAt {e : SubE σ} {L : Stack} {j : ℕ} {X : VarType}
    (h : e.FitsW L j X) (hw : e.isWit = true) (hj : j < L.length) :
    e.Fits (L.openAt j e.wIdx) j X := by
  cases e with
  | ren z =>
      refine ⟨h.1, ?_⟩
      rw [Stack.take_openAt L (Nat.lt_succ_self j)]
      refine Stack.ref_of_wit ((Stack.le_openAt _ j z).wit z h.2) ?_
      rw [h.1]
      exact Stack.isOpened_openAt_self (by rw [List.length_take]; omega) z
  | body z Δ₀ U t =>
      obtain ⟨h1, hzl, ⟨Z, hZ⟩, h4⟩ := h
      refine ⟨h1, h4, Z, ?_⟩
      rw [Stack.take_openAt L (Nat.lt_succ_self j)]
      refine Stack.ref_of_wit ((Stack.le_openAt _ j z).wit z hZ) ?_
      rw [hzl]
      exact Stack.isOpened_openAt_self (by rw [List.length_take]; omega) z
  | tm _ _ _ => cases hw
  | hide => cases hw
  | absent => cases hw

/-! ## Fitting substitutions -/

/-! ## Truncated stacks -/

theorem Stack.getElem?_push {L : Stack} {f j : ℕ} (hf : f < L.length) :
    (L.take (f + 1) ++ [Layer.empty])[j]? =
      if j ≤ f then L[j]? else if j = f + 1 then some Layer.empty else none := by
  have hl : (L.take (f + 1)).length = f + 1 := by rw [List.length_take]; omega
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
  · rw [List.getElem?_append_right (by omega), hl, h2, Nat.sub_self]; rfl
  · rw [List.getElem?_append_right (by omega), hl]
    exact List.getElem?_eq_none (by simp only [List.length_singleton]; omega)

theorem Stack.decl_push {L : Stack} {f : ℕ} (hf : f < L.length) {r : Root} {T : VarType}
    (h : Stack.decl (L.take (f + 1) ++ [Layer.empty]) r = some T) :
    r.layer ≤ f ∧ L.decl r = some T := by
  obtain ⟨j, n | d⟩ := r
  · simp only [Stack.decl] at h
    rw [Stack.getElem?_push hf] at h
    by_cases h1 : j ≤ f
    · rw [if_pos h1] at h; exact ⟨h1, h⟩
    · rw [if_neg h1] at h
      by_cases h2 : j = f + 1
      · rw [if_pos h2] at h; simp [Layer.empty] at h
      · rw [if_neg h2] at h; cases h
  · simp only [Stack.decl] at h
    rw [Stack.getElem?_push hf] at h
    by_cases h1 : j ≤ f
    · rw [if_pos h1] at h; exact ⟨h1, h⟩
    · rw [if_neg h1] at h
      by_cases h2 : j = f + 1
      · rw [if_pos h2] at h; simp [Layer.empty] at h
      · rw [if_neg h2] at h; cases h

theorem Stack.wit_root_push {L : Stack} {f : ℕ} (hf : f < L.length) {r : Root} {X : VarType}
    (h : Stack.wit (L.take (f + 1) ++ [Layer.empty]) (.root r) = some X) :
    r.layer ≤ f ∧ L.wit (.root r) = some X := by
  obtain ⟨j, n | d⟩ := r
  · simp only [Stack.wit] at h
    rw [Stack.getElem?_push hf] at h
    by_cases h1 : j ≤ f
    · rw [if_pos h1] at h; exact ⟨h1, h⟩
    · rw [if_neg h1] at h
      by_cases h2 : j = f + 1
      · rw [if_pos h2] at h; simp [Layer.empty] at h
      · rw [if_neg h2] at h; cases h
  · simp [Stack.wit] at h

theorem Stack.isOpened_push {L : Stack} {f : ℕ} (hf : f < L.length) {m : ℕ} {y : VarSymb}
    (h : Stack.isOpened (L.take (f + 1) ++ [Layer.empty]) m y = true) :
    m ≤ f ∧ L.isOpened m y = true := by
  unfold Stack.isOpened Stack.layerAt at h ⊢
  rw [Stack.getElem?_push hf] at h
  by_cases h1 : m ≤ f
  · rw [if_pos h1] at h; exact ⟨h1, h⟩
  · rw [if_neg h1] at h
    by_cases h2 : m = f + 1
    · rw [if_pos h2] at h; simp [Layer.empty] at h
    · rw [if_neg h2] at h; cases h

namespace Subst

/-- ⭐**A substitution fits** from the source stack `L` to the target `L'`: as many layers, the
    declared roots and the witness roots fit, and every opening is a witness whose entry fits a
    value. -/
structure Ok (θ : Subst σ) (L L' : Stack) : Prop where
  length : L.length = L'.length
  decl : ∀ r T, L.decl r = some T → (θ.root r).Fits L' r.layer T
  wroot : ∀ r X, L.wit (.root r) = some X → (θ.root r).FitsW L' r.layer X
  opened : ∀ y, L.isOpened y.layer y = true →
    ∃ X, L.wit y = some X ∧ (θ.at y).Fits L' y.layer X

/-- ⭐**Every address fits.** -/
theorem Ok.fits {θ : Subst σ} {L L' : Stack} (h : θ.Ok L L') :
    ∀ v : VarSymb, (∀ T, L.ref v = some T → (θ.at v).Fits L' v.layer T) ∧
      (∀ X, L.wit v = some X → (θ.at v).FitsW L' v.layer X)
  | .root r => by
      refine ⟨fun T hT => ?_, fun X hX => h.wroot r X hX⟩
      rcases Stack.ref_root hT with hd | ⟨hw, ho⟩
      · exact h.decl r T hd
      · obtain ⟨X, hX, hf⟩ := h.opened (.root r) ho
        rw [hw] at hX
        cases hX
        exact hf
  | .step u s => by
      obtain ⟨ihr, -⟩ := Ok.fits h u
      refine ⟨fun T hT => ?_, fun X hX => ?_⟩
      · obtain ⟨U, hU, hs, hl, ho⟩ := Stack.ref_step_iff.mp hT
        have hl' := Stack.layerAt_isSome hl
        rw [h.length] at hl'
        have hf := ihr U hU
        rcases VarType.step_cases hs with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨d, rfl, hd, rfl⟩ |
          ⟨d, rfl, hd, rfl⟩
        · exact hf.proj_fst
        · exact hf.proj_snd
        · exact hf.proj_box hd hl'
        · obtain ⟨X, hX, hf'⟩ := h.opened (.step u (.dia d)) (ho _ rfl rfl)
          rw [Stack.wit_step_iff.mpr ⟨rfl, hl, _, hU, hs⟩] at hX
          cases hX
          exact hf'
      · obtain ⟨hc, hl, A, hA, hs⟩ := Stack.wit_step_iff.mp hX
        have hl' := Stack.layerAt_isSome hl
        rw [h.length] at hl'
        rcases VarType.step_cases hs with ⟨rfl, _, hU⟩ | ⟨rfl, _, hU⟩ | ⟨d, rfl, hd, hU⟩ |
          ⟨d, rfl, hd, hU⟩
        · cases hU
        · cases hU
        · cases hU
        · cases hU
          exact (ihr _ hA).proj_dia hd hl'

/-! ### Through the formers -/

/-- ⭐**Into `□`**: the same entries fit the truncated stacks. -/
theorem Ok.push {θ : Subst σ} {L L' : Stack} (h : θ.Ok L L') {f : ℕ}
    (hf : f < L.length) :
    θ.Ok (L.take (f + 1) ++ [Layer.empty]) (L'.take (f + 1) ++ [Layer.empty]) := by
  have hf' : f < L'.length := h.length ▸ hf
  refine ⟨by simp only [List.length_append, List.length_take, List.length_singleton, h.length],
    fun r T hd => ?_, fun r X hw => ?_, fun y ho => ?_⟩
  · obtain ⟨hr, hd⟩ := Stack.decl_push hf hd
    exact (h.decl r T hd).mono (Stack.leTo_push hr hf')
  · obtain ⟨hr, hw⟩ := Stack.wit_root_push hf hw
    exact (h.wroot r X hw).mono (Stack.leTo_push hr hf')
  · obtain ⟨hm, ho⟩ := Stack.isOpened_push hf ho
    obtain ⟨X, hX, hfit⟩ := h.opened y ho
    refine ⟨X, (Stack.Le.of_prefix (List.prefix_append _ _)).wit y (Stack.wit_take hX hm), ?_⟩
    exact hfit.mono (Stack.leTo_push hm hf')

/-- ⭐**Into `◇⁰`**: opening the witness `y` at layer `j` of the source, with a target `L''` that
    grows `L'` and where `y`'s entry fits a value. -/
theorem Ok.openAt {θ : Subst σ} {L L' L'' : Stack} (h : θ.Ok L L') {y : VarSymb} {j : ℕ}
    {X : VarType} (hy : L.wit y = some X) (hyj : y.layer = j) (hle : L'.Le L'')
    (hlen : L''.length = L'.length) (hnew : (θ.at y).Fits L'' j X) :
    θ.Ok (L.openAt j y) L'' := by
  refine ⟨by rw [Stack.length_openAt, hlen, h.length], fun r T hd => ?_, fun r X' hw => ?_,
    fun y' ho => ?_⟩
  · rw [Stack.decl_openAt] at hd
    exact (h.decl r T hd).mono (hle.leTo _)
  · rw [Stack.wit_root_openAt] at hw
    exact (h.wroot r X' hw).mono (hle.leTo _)
  · rcases Stack.isOpened_openAt ho with ⟨-, hy'⟩ | ho
    · rw [hy']
      refine ⟨X, (Stack.le_openAt L j y).wit y hy, ?_⟩
      rw [hyj]
      simpa using hnew
    · obtain ⟨X', hX', hfit⟩ := h.opened y' ho
      exact ⟨X', (Stack.le_openAt L j y).wit y' hX', hfit.mono (hle.leTo _)⟩

/-- ⭐**Under a binder**: the new slot goes to the target's new slot. -/
theorem Ok.under {θ : Subst σ} {L L' : Stack} (h : θ.Ok L L') {j d d' : ℕ} (T : VarType)
    (hs : L.BndBelow d) (ht : L'.BndBelow d') (hj : j < L.length) :
    (θ.under j d d').Ok (L.bindAt j d T) (L'.bindAt j d' T) := by
  have hj' : j < L'.length := h.length ▸ hj
  have hle := Stack.le_bindAt ht j T
  refine ⟨by rw [Stack.length_bindAt, Stack.length_bindAt, h.length], fun r U hd => ?_,
    fun r X hw => ?_, fun y ho => ?_⟩
  · by_cases hr : r = ⟨j, .bnd d⟩
    · subst hr
      rw [Stack.decl_bindAt_self hj] at hd
      cases hd
      simp only [Subst.under, if_true]
      refine ⟨rfl, Stack.ref_of_decl ?_⟩
      rw [Stack.decl_take (Nat.lt_succ_self j)]
      exact Stack.decl_bindAt_self hj' d' T
    · rw [Stack.decl_bindAt_ne hr] at hd
      simp only [Subst.under, if_neg hr]
      exact (h.decl r U hd).mono (hle.leTo _)
  · rw [Stack.wit_root_bindAt] at hw
    have hr : r ≠ ⟨j, .bnd d⟩ := by rintro rfl; simp [Stack.wit] at hw
    simp only [Subst.under, if_neg hr]
    exact (h.wroot r X hw).mono (hle.leTo _)
  · rw [Stack.isOpened_bindAt] at ho
    obtain ⟨X, hX, hfit⟩ := h.opened y ho
    have hr : θ.root y.rt = (θ.under j d d').root y.rt := by
      simp only [Subst.under]
      rw [if_neg]
      intro he
      exact absurd (hs.lt_of_wit hX he) (lt_irrefl d)
    refine ⟨X, (Stack.le_bindAt hs j T).wit y hX, ?_⟩
    rw [← at_congr y hr]
    exact hfit.mono (hle.leTo _)

/-! ### On contexts -/

theorem Ok.fits_ty {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {v : VarSymb} {T : VarType} (hv : Γ.ty v = some T) :
    (θ.at v).Fits Δ.layers Δ.focus T := by
  obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp hv
  have := (hθ.fits v).1 T hr
  rwa [hl, hf] at this

theorem Ok.fitsW_wit {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X) :
    (θ.at y).FitsW Δ.layers Δ.focus X := by
  obtain ⟨hl, hr⟩ := Ctx.wit_iff.mp hy
  have := (hθ.fits y).2 X hr
  rwa [hl, hf] at this

theorem Ok.ctxPush {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) : θ.Ok Γ.push.layers Δ.push.layers := by
  rw [Ctx.push_layers, Ctx.push_layers, ← hf]
  exact hθ.push Γ.wf

theorem Ok.ctxUnder {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {d d' : ℕ} (T : VarType) (hs : Γ.layers.BndBelow d)
    (ht : Δ.layers.BndBelow d') :
    (θ.under Γ.focus d d').Ok (Γ.bind d T).layers (Δ.bind d' T).layers := by
  rw [Ctx.bind_layers, Ctx.bind_layers, ← hf]
  exact hθ.under T hs ht Γ.wf

/-- Into `◇⁰_y` where `y`'s image is a witness: the target opens it. -/
theorem Ok.ctxOpenW {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (hw : (θ.at y).isWit = true) :
    θ.Ok (Γ.openW y).layers (Δ.openW (θ.at y).wIdx).layers := by
  obtain ⟨hl, hr⟩ := Ctx.wit_iff.mp hy
  rw [Ctx.openW_layers, Ctx.openW_layers, ← hf]
  refine hθ.openAt hr hl (Stack.le_openAt _ _ _) (Stack.length_openAt _ _ _)
    ?_
  have := (hθ.fitsW_wit hf hy).fits_openAt hw (by rw [← hf, ← hθ.length]; exact Γ.wf)
  rwa [← hf] at this

/-- Into `◇⁰_y` where `y`'s image is a present value: the target is unchanged. -/
theorem Ok.ctxOpenVal {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (hnew : (θ.at y).Fits Δ.layers Δ.focus X) : θ.Ok (Γ.openW y).layers Δ.layers := by
  obtain ⟨hl, hr⟩ := Ctx.wit_iff.mp hy
  rw [Ctx.openW_layers]
  exact hθ.openAt hr hl (Stack.Le.refl _) rfl (by rw [hf]; exact hnew)

end Subst

/-! ## Substitution in terms and formulas -/

/-- ⭐**A value entry at the focus, as a base term**: the address, or the entry's term weakened
    into the target. -/
def SubE.toVar (Δ : Ctx) : (e : SubE σ) → e.Fits Δ.layers Δ.focus .Var → Term σ Δ .Var
  | .ren w, h => .var w (Ctx.ty_iff.mpr ⟨h.1, (Stack.take_le _ _).ref w h.2⟩)
  | .tm _ U t, h =>
      match U, t, h with
      | _, t, ⟨rfl, hA⟩ => Term.mono ⟨hA.1, hA.2.trans (Stack.take_le _ _)⟩ t
  | .body _ _ U t, h =>
      match U, t, h with
      | _, t, ⟨rfl, hA, _⟩ => Term.mono ⟨hA.1, hA.2.trans (Stack.take_le _ _)⟩ t
  | .hide, h => h.elim
  | .absent, h => h.elim

/-- A witness of the next layer is a possible object's content. -/
theorem Ctx.push_wit_step {Γ : Ctx} {y : VarSymb} {X : VarType} (h : Γ.push.wit y = some X) :
    ∃ x s A, y = .step x s ∧ s.isContent = true ∧ Γ.push.layers.ref x = some (.VTypeDia A) ∧
      (VarType.VTypeDia A).step s = some X := by
  obtain ⟨hl, hw⟩ := Ctx.wit_iff.mp h
  cases y with
  | root r =>
      have h1 := (Stack.wit_root_push Γ.wf hw).1
      have h2 : r.layer = Γ.focus + 1 := hl
      exact False.elim (by omega)
  | step x s =>
      obtain ⟨hc, -, A, hA, hs⟩ := Stack.wit_step_iff.mp hw
      exact ⟨x, s, A, rfl, hc, hA, hs⟩

/-- The image of a witness of the next layer is a witness. -/
theorem Subst.Ok.isWit_push {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {y : VarSymb} {X : VarType} (hy : Γ.push.wit y = some X) :
    (θ.at y).isWit = true := by
  obtain ⟨x, s, A, rfl, hc, hA, hs⟩ := Ctx.push_wit_step hy
  rcases VarType.step_cases hs with ⟨rfl, _, hU⟩ | ⟨rfl, _, hU⟩ | ⟨d, rfl, hd, hU⟩ |
    ⟨d, rfl, hd, hU⟩
  · cases hU
  · cases hU
  · cases hU
  · exact (((hθ.ctxPush hf).fits x).1 _ hA).isWit_dia hd

/-- The witness a possible object's witness is sent to. -/
theorem Subst.wIdx_wit {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {y : VarSymb} (hy : ∃ X, Γ.push.wit y = some X) :
    ∃ X, Δ.push.wit (θ.at y).wIdx = some X := by
  obtain ⟨X, hX⟩ := hy
  have hfp : Γ.push.focus = Δ.push.focus := by simp only [Ctx.push, hf]
  have hw := (hθ.ctxPush hf).fitsW_wit hfp hX
  have hi := hθ.isWit_push hf hX
  cases he : θ.at y with
  | ren z =>
      rw [he] at hw
      exact ⟨X, Ctx.wit_iff.mpr ⟨hw.1, (Stack.take_le _ _).wit z hw.2⟩⟩
  | body z _ _ _ =>
      rw [he] at hw
      obtain ⟨-, hzl, ⟨Z, hZ⟩, -⟩ := hw
      exact ⟨Z, Ctx.wit_iff.mpr ⟨hzl, (Stack.take_le _ _).wit z hZ⟩⟩
  | tm _ _ _ => rw [he] at hi; cases hi
  | hide => rw [he] at hi; cases hi
  | absent => rw [he] at hi; cases hi

/-- ⭐**A possible object held at the source is held at the target.** -/
theorem Subst.wIdx_poss {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {y : VarSymb} (hy : ∃ X, Γ.Poss y X) :
    ∃ X, Δ.Poss (θ.at y).wIdx X := by
  obtain ⟨X, hX, hb⟩ := hy
  obtain ⟨Z, hZ⟩ := Subst.wIdx_wit hf hθ ⟨X, hX⟩
  refine ⟨Z, hZ, ?_⟩
  obtain ⟨x, s, A, rfl, hc, hA, hs⟩ := Ctx.push_wit_step hX
  rcases VarType.step_cases hs with ⟨rfl, _, hU⟩ | ⟨rfl, _, hU⟩ | ⟨d, rfl, hd, hU⟩ |
    ⟨d, rfl, hd, hU⟩
  · cases hU
  · cases hU
  · cases hU
  · exact (((((hθ.ctxPush hf).fits x).1 _ hA).base_dia hd).trans hb).trans (Nat.le_of_eq hf)

/-- The body of `diatm y t`: the witness opened one layer up, on both sides. -/
theorem Subst.Ok.ctxDia {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {y : VarSymb} (hy : ∃ X, Γ.push.wit y = some X) :
    θ.Ok (Γ.push.openW y).layers (Δ.push.openW (θ.at y).wIdx).layers := by
  obtain ⟨X, hX⟩ := hy
  exact (hθ.ctxPush hf).ctxOpenW (by simp only [Ctx.push, hf]) hX (hθ.isWit_push hf hX)

mutual
  /-- Substitution in function applications. -/
  def Func.subst (θ : Subst σ) {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
      (hθ : θ.Ok Γ.layers Δ.layers) : {n : ℕ} → Func σ Γ n → Func σ Δ n
    | _, .F f => .F f
    | _, .eval g t => .eval (Func.subst θ hf hθ g) (Term.subst θ hf hθ t)

  /-- ⭐**Substitution in terms.** -/
  def Term.subst (θ : Subst σ) {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
      (hθ : θ.Ok Γ.layers Δ.layers) : {T : VarType} → Term σ Γ T → Term σ Δ T
    | _, .var v hv => (θ.at v).toVar Δ (hθ.fits_ty hf hv)
    | _, .func f => .func (Func.subst θ hf hθ f)
    | _, .unit => .unit
    | _, .pair s t => .pair (Term.subst θ hf hθ s) (Term.subst θ hf hθ t)
    | _, .boxtm t => .boxtm (Term.subst θ (by simp only [Ctx.push, hf]) (hθ.ctxPush hf) t)
    | _, .diatm y hy t =>
        .diatm (θ.at y).wIdx (Subst.wIdx_poss hf hθ hy)
          (Term.subst θ (by simp only [Ctx.openW, Ctx.modifyFocus, Ctx.push, hf])
            (hθ.ctxDia hf (hy.imp fun _ h => h.1)) t)
end

/-- Substitution in relation applications. -/
def Rel.subst (θ : Subst σ) {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) : {n : ℕ} → Rel σ Γ n → Rel σ Δ n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (Rel.subst θ hf hθ ρ) (Term.subst θ hf hθ t)

/-- ⭐**Substitution in formulas.**  `◇⁰_y` follows `y`'s image: kept on a witness, dropped on a
    present value, `⊥` on an absent one.  `⇑` changes nothing. -/
def WFF.subst : (θ : Subst σ) → {Γ Δ : Ctx} → {d d' : ℕ} →
    Γ.focus = Δ.focus → θ.Ok Γ.layers Δ.layers → Γ.layers.BndBelow d → Δ.layers.BndBelow d' →
    WFF σ Γ d → WFF σ Δ d'
  | θ, _, _, _, _, hf, hθ, _, _, .atom ρ => .atom (Rel.subst θ hf hθ ρ)
  | θ, _, _, _, _, hf, hθ, _, _, .eq s t => .eq (Term.subst θ hf hθ s) (Term.subst θ hf hθ t)
  | _, _, _, _, _, _, _, _, _, .top => .top
  | _, _, _, _, _, _, _, _, _, .bot => .bot
  | θ, _, _, _, _, hf, hθ, hs, ht, .and φ ψ =>
      .and (WFF.subst θ hf hθ hs ht φ) (WFF.subst θ hf hθ hs ht ψ)
  | θ, _, _, _, _, hf, hθ, hs, ht, .or φ ψ =>
      .or (WFF.subst θ hf hθ hs ht φ) (WFF.subst θ hf hθ hs ht ψ)
  | θ, _, _, _, _, hf, hθ, hs, ht, .imp φ ψ =>
      .imp (WFF.subst θ hf hθ hs ht φ) (WFF.subst θ hf hθ hs ht ψ)
  | θ, Γ, Δ, d, d', hf, hθ, hs, ht, .all T φ =>
      .all T (WFF.subst (θ.under Γ.focus d d') (Γ := Γ.bind d T) (Δ := Δ.bind d' T) hf
        (hθ.ctxUnder hf T hs ht) (hs.bindAt _ T) (ht.bindAt _ T) φ)
  | θ, Γ, Δ, d, d', hf, hθ, hs, ht, .ex T φ =>
      .ex T (WFF.subst (θ.under Γ.focus d d') (Γ := Γ.bind d T) (Δ := Δ.bind d' T) hf
        (hθ.ctxUnder hf T hs ht) (hs.bindAt _ T) (ht.bindAt _ T) φ)
  | θ, Γ, Δ, _, _, hf, hθ, hs, ht, .box φ =>
      .box (WFF.subst θ (Γ := Γ.push) (Δ := Δ.push) (by simp only [Ctx.push, hf])
        (hθ.ctxPush hf) (hs.push _) (ht.push _) φ)
  | θ, Γ, Δ, _, _, hf, hθ, hs, ht, .optx y hy φ =>
      match he : θ.at y with
      | .ren z =>
          have hz : ∃ X, Δ.wit z = some X := hy.elim fun X hX => by
            have h := hθ.fitsW_wit hf hX
            rw [he] at h
            exact ⟨X, Ctx.wit_iff.mpr ⟨h.1, (Stack.take_le _ _).wit z h.2⟩⟩
          have hθ' : θ.Ok (Γ.openW y).layers (Δ.openW z).layers := hy.elim fun X hX => by
            have h := hθ.ctxOpenW hf hX (by rw [he]; rfl)
            rw [he] at h
            exact h
          .optx z hz (WFF.subst θ (Γ := Γ.openW y) (Δ := Δ.openW z) hf hθ'
            (hs.openAt _ _) (ht.openAt _ _) φ)
      | .body z _ _ _ =>
          have hz : ∃ X, Δ.wit z = some X := hy.elim fun X hX => by
            have h := hθ.fitsW_wit hf hX
            rw [he] at h
            obtain ⟨-, hzl, ⟨Z, hZ⟩, -⟩ := h
            exact ⟨Z, Ctx.wit_iff.mpr ⟨hzl, (Stack.take_le _ _).wit z hZ⟩⟩
          have hθ' : θ.Ok (Γ.openW y).layers (Δ.openW z).layers := hy.elim fun X hX => by
            have h := hθ.ctxOpenW hf hX (by rw [he]; rfl)
            rw [he] at h
            exact h
          .optx z hz (WFF.subst θ (Γ := Γ.openW y) (Δ := Δ.openW z) hf hθ'
            (hs.openAt _ _) (ht.openAt _ _) φ)
      | .tm _ _ _ =>
          have hθ' : θ.Ok (Γ.openW y).layers Δ.layers := hy.elim fun X hX =>
            hθ.ctxOpenVal hf hX (by
              have h := hθ.fitsW_wit hf hX
              rw [he] at h ⊢
              exact h)
          WFF.subst θ (Γ := Γ.openW y) (Δ := Δ) hf hθ' (hs.openAt _ _) ht φ
      | .absent => .bot
      | .hide => False.elim (hy.elim fun X hX => by
          have h := hθ.fitsW_wit hf hX
          rw [he] at h
          exact h)
  | θ, Γ, Δ, _, _, hf, hθ, hs, ht, .up hh φ =>
      .up (hf ▸ hh) (WFF.subst θ (Γ := Γ.down) (Δ := Δ.down) (by simp only [Ctx.down, hf]) hθ hs
        ht φ)

/-! ## Instantiation

The quantifier rules substitute a term for the newest binder at the focus (`WFF.inst`); for
`∀`-introduction and `∃`-elimination the term is the η-expanded fresh root (`WFF.instFresh`,
`QML_v13_Eta`).  Instantiation rests on `Stack.OpenOk`: every opening is a witness, which `◇⁰`
guarantees of the contexts it builds. -/

/-- ⭐**Every opening is a witness.** -/
def Stack.OpenOk (L : Stack) : Prop :=
  ∀ y, L.isOpened y.layer y = true → ∃ X, L.wit y = some X

/-- Changing a layer without touching its openings keeps the openings. -/
theorem Stack.isOpened_modifyAt {f : Layer → Layer} (hf : ∀ ℓ, (f ℓ).opened = ℓ.opened)
    (L : Stack) (j : ℕ) (k : ℕ) (y : VarSymb) :
    (Stack.modifyAt f L j).isOpened k y = L.isOpened k y := by
  unfold Stack.isOpened Stack.layerAt
  rw [Stack.getElem?_modifyAt]
  split_ifs
  · cases L[k]? with
    | none => rfl
    | some ℓ => simp only [Option.map_some, hf]
  · rfl

theorem Stack.OpenOk.openAt {L : Stack} (h : L.OpenOk) {y : VarSymb} {j : ℕ} {X : VarType}
    (hy : L.wit y = some X) : (L.openAt j y).OpenOk := by
  intro y' ho
  rcases Stack.isOpened_openAt ho with ⟨-, rfl⟩ | ho
  · exact ⟨X, (Stack.le_openAt L j _).wit _ hy⟩
  · obtain ⟨X', hX'⟩ := h y' ho
    exact ⟨X', (Stack.le_openAt L j y).wit y' hX'⟩

theorem Stack.OpenOk.bindAt {L : Stack} (h : L.OpenOk) {d : ℕ} (hs : L.BndBelow d) (j : ℕ)
    (T : VarType) : (L.bindAt j d T).OpenOk := by
  intro y ho
  rw [Stack.isOpened_bindAt] at ho
  obtain ⟨X, hX⟩ := h y ho
  exact ⟨X, (Stack.le_bindAt hs j T).wit y hX⟩

theorem Stack.OpenOk.push {L : Stack} (h : L.OpenOk) {f : ℕ}
    (hf : f < L.length) : Stack.OpenOk (L.take (f + 1) ++ [Layer.empty]) := by
  intro y ho
  obtain ⟨hm, ho⟩ := Stack.isOpened_push hf ho
  obtain ⟨X, hX⟩ := h y ho
  exact ⟨X, (Stack.Le.of_prefix (List.prefix_append _ _)).wit y (Stack.wit_take hX hm)⟩

theorem Ctx.addEntry_layers (Γ : Ctx) (e : Entry) :
    (Γ.addEntry e).layers =
      Stack.modifyAt (fun ℓ => { ℓ with entries := ℓ.entries ++ [e] }) Γ.layers Γ.focus := rfl

theorem Stack.OpenOk.addEntry {Γ : Ctx} (h : Γ.layers.OpenOk) (e : Entry) :
    (Γ.addEntry e).layers.OpenOk := by
  intro y ho
  rw [Ctx.addEntry_layers,
    Stack.isOpened_modifyAt (f := fun ℓ => { ℓ with entries := ℓ.entries ++ [e] }) (fun _ => rfl)]
    at ho
  obtain ⟨X, hX⟩ := h y ho
  exact ⟨X, (Γ.le_addEntry e).layers.wit y hX⟩

theorem Stack.BndBelow.addEntry {Γ : Ctx} {d : ℕ} (h : Γ.layers.BndBelow d) (e : Entry) :
    (Γ.addEntry e).layers.BndBelow d := by
  intro ℓ hℓ p hp
  rw [Ctx.addEntry_layers] at hℓ
  rcases Stack.mem_modifyAt hℓ with hℓ | ⟨ℓ₀, hℓ₀, rfl⟩
  · exact h ℓ hℓ p hp
  · exact h ℓ₀ hℓ₀ p hp

/-- The next free root of the focus has the declared type. -/
theorem Ctx.decl_addEntry (Γ : Ctx) (T : VarType) :
    (Γ.addEntry (.decl T)).layers.decl ⟨Γ.focus, .free Γ.nextName⟩ = some T := by
  rw [Ctx.addEntry_layers]
  simp only [Stack.decl, Stack.getElem?_modifyAt, if_true, List.getElem?_eq_getElem Γ.wf,
    Option.map_some, Ctx.nextName, List.getElem?_concat_length]

/-- A judgment context: no slots, and every opening a witness. -/
def Ctx.Wf (Γ : Ctx) : Prop := Γ.layers.BndBelow 0 ∧ Γ.layers.OpenOk

namespace Subst

/-- An address of the target fits at its own layer. -/
theorem fits_ren {L : Stack} {v : VarSymb} {T : VarType} (hv : L.ref v = some T) :
    (SubE.ren v : SubE σ).Fits L v.layer T :=
  ⟨rfl, Stack.ref_take hv (Nat.le_refl _)⟩

/-- Instantiation: the slot `d` at layer `j` goes to `e`, every other root to itself. -/
def inst (j d : ℕ) (e : SubE σ) : Subst σ where
  root r := if r = ⟨j, .bnd d⟩ then e else .ren (.root r)

/-- ⭐**Instantiation fits**, into any target that grows the source. -/
theorem Ok.inst {L L' : Stack} (hle : L.Le L') (hlen : L'.length = L.length)
    (ho : L.OpenOk) {j d : ℕ} (hs : L.BndBelow d) (hj : j < L.length) {T : VarType}
    {e : SubE σ} (he : e.Fits L' j T) : (Subst.inst j d e).Ok (L.bindAt j d T) L' := by
  refine ⟨by rw [Stack.length_bindAt, hlen], fun r U hd => ?_, fun r X hw => ?_,
    fun y hy => ?_⟩
  · by_cases hr : r = ⟨j, .bnd d⟩
    · subst hr
      rw [Stack.decl_bindAt_self hj] at hd
      cases hd
      simp only [Subst.inst, if_true]
      exact he
    · rw [Stack.decl_bindAt_ne hr] at hd
      simp only [Subst.inst, if_neg hr]
      have := fits_ren (σ := σ) (hle.ref _ (Stack.ref_of_decl hd))
      exact this
  · rw [Stack.wit_root_bindAt] at hw
    have hr : r ≠ ⟨j, .bnd d⟩ := by rintro rfl; simp [Stack.wit] at hw
    simp only [Subst.inst, if_neg hr]
    exact ⟨rfl, Stack.wit_take (hle.wit _ hw) (Nat.le_refl _)⟩
  · rw [Stack.isOpened_bindAt] at hy
    obtain ⟨X, hX⟩ := ho y hy
    have hr : (Subst.inst j d e).root y.rt = (Subst.id : Subst σ).root y.rt := by
      simp only [Subst.inst]
      rw [if_neg]
      · rfl
      · intro he'
        exact absurd (hs.lt_of_wit hX he') (lt_irrefl d)
    refine ⟨X, (Stack.le_bindAt hs j T).wit y hX, ?_⟩
    rw [at_congr y hr, at_id]
    exact fits_ren (hle.ref _ (Stack.ref_of_wit hX hy))

end Subst

/-- ⭐**The layers up to the focus**: where a term of the focus lives. -/
def Ctx.trunc (Γ : Ctx) : Ctx :=
  ⟨Γ.layers.take (Γ.focus + 1), Γ.focus, by have := Γ.wf; simp only [List.length_take]; omega⟩

theorem Ctx.trunc_at (Γ : Ctx) : Γ.trunc.At Γ.layers Γ.focus := ⟨rfl, Stack.Le.refl _⟩

theorem Ctx.trunc_le (Γ : Ctx) : Γ.trunc.Le Γ := ⟨rfl, Stack.take_le _ _⟩

theorem Ctx.push_le_trunc (Γ : Ctx) : Γ.push.Le Γ.trunc.push := by
  refine ⟨rfl, ?_⟩
  change Stack.Le (Γ.layers.take (Γ.focus + 1) ++ [Layer.empty])
    ((Γ.layers.take (Γ.focus + 1)).take (Γ.focus + 1) ++ [Layer.empty])
  rw [List.take_take, Nat.min_self]
  exact Stack.Le.refl _

theorem Ctx.ty_trunc {Γ : Ctx} {v : VarSymb} {T : VarType}
    (hv : Γ.ty v = some T) : Γ.trunc.ty v = some T := by
  obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp hv
  exact Ctx.ty_iff.mpr ⟨hl, Stack.ref_take hr (Nat.le_of_eq hl)⟩

mutual
  /-- Function applications at the layers up to the focus. -/
  def Func.restrict {Γ : Ctx} : {n : ℕ} → Func σ Γ n → Func σ Γ.trunc n
    | _, .F f => .F f
    | _, .eval g t => .eval (Func.restrict g) (Term.restrict t)

  /-- ⭐**A term of the focus, at the layers up to the focus** (no term reads a layer
      above its own). -/
  def Term.restrict {Γ : Ctx} : {T : VarType} → Term σ Γ T → Term σ Γ.trunc T
    | _, .var v hv => .var v (Ctx.ty_trunc hv)
    | _, .func f => .func (Func.restrict f)
    | _, .unit => .unit
    | _, .pair s t => .pair (Term.restrict s) (Term.restrict t)
    | _, .boxtm t => .boxtm (Term.mono Γ.push_le_trunc t)
    | _, .diatm y hy t =>
        .diatm y (hy.imp fun _ hX => ⟨Γ.push_le_trunc.witF hX.1, hX.2⟩)
          (Term.mono (Γ.push_le_trunc.openW _) t)
end

/-- ⭐**Instantiation**: the newest binder at the focus, by a term of the focus. -/
def WFF.inst {Γ : Ctx} {d : ℕ} {T : VarType} (ho : Γ.layers.OpenOk)
    (hs : Γ.layers.BndBelow d) (φ : WFF σ (Γ.bind d T) (d + 1)) (t : Term σ Γ T) : WFF σ Γ d :=
  WFF.subst (Subst.inst Γ.focus d (.tm Γ.trunc T t.restrict)) (Γ := Γ.bind d T) (Δ := Γ) rfl
    (Subst.Ok.inst (Stack.Le.refl _) rfl ho hs Γ.wf ⟨rfl, Γ.trunc_at⟩) (hs.bindAt _ T) hs φ

/-! ## The next free root -/

/-- The next free root of the focus is no root of the context. -/
theorem Ctx.nextName_fresh (Γ : Ctx) {U : VarType} :
    Γ.layers.decl ⟨Γ.focus, .free Γ.nextName⟩ ≠ some U ∧
      Γ.layers.wit (.root ⟨Γ.focus, .free Γ.nextName⟩) ≠ some U := by
  have hn : (Γ.layers[Γ.focus]'Γ.wf).entries[Γ.nextName]? = none :=
    List.getElem?_eq_none (le_refl _)
  constructor
  · simp only [Stack.decl, List.getElem?_eq_getElem Γ.wf, hn]
    exact fun h => by cases h
  · simp only [Stack.wit, List.getElem?_eq_getElem Γ.wf, hn]
    exact fun h => by cases h

theorem Ctx.addEntry_getElem? (Γ : Ctx) (e : Entry) (i : ℕ) :
    (Γ.addEntry e).layers[i]? =
      if i = Γ.focus then Γ.layers[i]?.map fun ℓ => { ℓ with entries := ℓ.entries ++ [e] }
      else Γ.layers[i]? := by
  rw [Ctx.addEntry_layers, Stack.getElem?_modifyAt]

/-- Adding an entry changes no other root's declaration. -/
theorem Ctx.decl_addEntry_ne (Γ : Ctx) (T : VarType) {r : Root}
    (hr : r ≠ ⟨Γ.focus, .free Γ.nextName⟩) :
    (Γ.addEntry (.decl T)).layers.decl r = Γ.layers.decl r := by
  obtain ⟨i, n | d⟩ := r
  · simp only [Stack.decl, Ctx.addEntry_getElem?]
    split_ifs with hi
    · subst hi
      rw [List.getElem?_eq_getElem Γ.wf]
      simp only [Option.map_some]
      have hn : n ≠ Γ.nextName := fun h => hr (by rw [h])
      by_cases hlt : n < (Γ.layers[Γ.focus]'Γ.wf).entries.length
      · rw [List.getElem?_append_left hlt]
      · have hnl : Γ.nextName = (Γ.layers[Γ.focus]'Γ.wf).entries.length := rfl
        rw [List.getElem?_append_right (by omega),
          List.getElem?_eq_none (l := [Entry.decl T]) (by simp only [List.length_singleton]; omega),
          List.getElem?_eq_none (l := (Γ.layers[Γ.focus]'Γ.wf).entries) (by omega)]
    · rfl
  · simp only [Stack.decl, Ctx.addEntry_getElem?]
    split_ifs with hi
    · subst hi
      rw [List.getElem?_eq_getElem Γ.wf]
      rfl
    · rfl

theorem Ctx.wit_root_addEntry_ne (Γ : Ctx) (T : VarType) {r : Root}
    (hr : r ≠ ⟨Γ.focus, .free Γ.nextName⟩) :
    (Γ.addEntry (.decl T)).layers.wit (.root r) = Γ.layers.wit (.root r) := by
  obtain ⟨i, n | d⟩ := r
  · simp only [Stack.wit, Ctx.addEntry_getElem?]
    split_ifs with hi
    · subst hi
      rw [List.getElem?_eq_getElem Γ.wf]
      simp only [Option.map_some]
      have hn : n ≠ Γ.nextName := fun h => hr (by rw [h])
      by_cases hlt : n < (Γ.layers[Γ.focus]'Γ.wf).entries.length
      · rw [List.getElem?_append_left hlt]
      · have hnl : Γ.nextName = (Γ.layers[Γ.focus]'Γ.wf).entries.length := rfl
        rw [List.getElem?_append_right (by omega),
          List.getElem?_eq_none (l := [Entry.decl T]) (by simp only [List.length_singleton]; omega),
          List.getElem?_eq_none (l := (Γ.layers[Γ.focus]'Γ.wf).entries) (by omega)]
    · rfl
  · rfl

theorem Ctx.wit_root_addEntry_self (Γ : Ctx) (T : VarType) :
    (Γ.addEntry (.decl T)).layers.wit (.root ⟨Γ.focus, .free Γ.nextName⟩) = none := by
  simp only [Stack.wit, Ctx.addEntry_getElem?, if_true, List.getElem?_eq_getElem Γ.wf,
    Option.map_some, Ctx.nextName, List.getElem?_concat_length]

end V13
