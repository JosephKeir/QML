import QML.QML_v13_Mono

/-!
# QML v13 — substitution

Spec §5.7.  A substitution gives an **entry** to every root of the source stack; the entries of
items and contents are computed along the steps (`Subst.at`), with modal β at `boxtm` (`u.box` of
`boxtm t` is `t`) and `diatm` (`y.dia` of `diatm x t` is `x.dia`, read through `t`).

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

The heart lemma (`Subst.Ok.fits`) is proved for K's edges (`ModalSys.KEdges`, spec S0): each edge
kind adds its own β for terms (T's collapse, 4's `keep`, B's way back, 5's side).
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

/-- A step into a term: components of a pair, the value of `boxtm t` (`t`), the content of
    `diatm x t` (the witness `x.dia`, read through `t`). -/
def projTm (Δ₀ : Ctx) : (T : VarType) → Term σ Δ₀ T → Step → SubE σ
  | _, .pair t _, .fst => .tm Δ₀ _ t
  | _, .pair _ t, .snd => .tm Δ₀ _ t
  | _, .boxtm t, .box => .tm Δ₀.push _ t
  | _, .diatm x _ t, .dia => .body (.step x .dia) (Δ₀.push.openW (.step x .dia)) _ t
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

/-- The possible object a possible-object entry is built on. -/
def dIdx : SubE σ → VarSymb
  | .ren w => w
  | .tm _ _ (.diatm x _ _) => x
  | .body _ _ _ (.diatm x _ _) => x
  | _ => .root ⟨0, .free 0⟩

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

theorem Stack.take_le_take (L : Stack) {a b : ℕ} (h : a ≤ b) :
    Stack.Le (L.take a) (L.take b) := by
  have e : L.take a = (L.take b).take a := by rw [List.take_take, Nat.min_eq_left h]
  rw [e]
  exact Stack.take_le _ _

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

/-- `□`'s body context sits one layer up. -/
theorem Ctx.At.push {Δ₀ : Ctx} {L : Stack} {j : ℕ} (h : Δ₀.At L j) (hj : j + 1 < L.length) :
    Δ₀.push.At L (j + 1) := by
  refine ⟨by simp only [Ctx.push, h.1], ?_⟩
  rw [Ctx.push_layers, h.1]
  refine Stack.Le.append_empty
    ((Stack.take_le _ _).trans (h.2.trans (Stack.take_le_take L (by omega)))) ?_
  simp only [List.length_take]
  omega

/-- `◇⁰`'s body context opens the witness at the same layer. -/
theorem Ctx.At.openW {Δ₀ : Ctx} {L : Stack} {j : ℕ} (h : Δ₀.At L j) (z : VarSymb) :
    (Δ₀.openW z).At (L.openAt j z) j := by
  refine ⟨h.1, ?_⟩
  rw [Ctx.openW_layers, h.1, Stack.take_openAt L (Nat.lt_succ_self j)]
  exact h.2.openAt j z

theorem Stack.layerAt_lt {L : Stack} {j : ℕ} (hj : j < L.length) : (L.layerAt j).isSome := by
  rw [Stack.layerAt_natCast, List.getElem?_eq_getElem hj]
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

/-- An address of the layers up to `j` steps up into the layers up to `j + 1`. -/
theorem Stack.ref_up {L : Stack} {j : ℕ} {w : VarSymb} {U : VarType}
    (h : Stack.ref (L.take (j + 1)) w = some U) : Stack.ref (L.take (j + 1 + 1)) w = some U :=
  (Stack.take_le_take L (by omega)).ref w h

theorem Stack.layerAt_up {L : Stack} {j : ℕ} (hj : j + 1 < L.length) :
    (Stack.layerAt (L.take (j + 1 + 1)) ((j : ℤ) + 1)).isSome := by
  have := Stack.layerAt_lt (L := L.take (j + 1 + 1)) (j := j + 1)
    (by rw [List.length_take]; omega)
  simpa using this

theorem SubE.Fits.proj_box {e : SubE σ} {L : Stack} {j : ℕ} {A : VarType}
    (h : e.Fits L j (.VTypeBox A)) (hj : j + 1 < L.length) : (e.proj .box).Fits L (j + 1) A := by
  cases e with
  | ren w =>
      refine ⟨by rw [VarSymb.layer_step, h.1]; simp [Step.levels], Stack.ref_step_iff.mpr
        ⟨_, Stack.ref_up h.2, rfl, ?_, fun _ hA => by cases hA⟩⟩
      rw [h.1]
      exact Stack.layerAt_up hj
  | tm Δ₀ U t =>
      obtain ⟨rfl, hA⟩ := h
      cases t with
      | boxtm t => exact ⟨rfl, hA.push hj⟩
  | body _ Δ₀ U t =>
      obtain ⟨rfl, hA, -⟩ := h
      cases t with
      | boxtm t => exact ⟨rfl, hA.push hj⟩
  | hide => exact h.elim
  | absent => exact h.elim

/-- A possible object's content, from the term of a context at layer `j`. -/
theorem Ctx.At.diaWit {Δ₀ : Ctx} {L : Stack} {j : ℕ} (h : Δ₀.At L j) (hj : j + 1 < L.length)
    {x : VarSymb} {X : VarType} (hx : Δ₀.ty x = some (.VTypeDia X)) :
    (VarSymb.step x .dia).layer = (j + 1 : ℕ) ∧
      Stack.wit (L.take (j + 1 + 1)) (.step x .dia) = some X := by
  obtain ⟨hxl, hxr⟩ := Ctx.ty_iff.mp hx
  rw [h.1] at hxl
  refine ⟨by rw [VarSymb.layer_step, hxl]; simp [Step.levels], Stack.wit_step_iff.mpr
    ⟨rfl, ?_, X, Stack.ref_up (h.2.ref x hxr), rfl⟩⟩
  rw [hxl]
  exact Stack.layerAt_up hj

theorem SubE.Fits.proj_dia {e : SubE σ} {L : Stack} {j : ℕ} {A : VarType}
    (h : e.Fits L j (.VTypeDia A)) (hj : j + 1 < L.length) :
    (e.proj .dia).FitsW L (j + 1) A := by
  cases e with
  | ren w =>
      refine ⟨by rw [VarSymb.layer_step, h.1]; simp [Step.levels], Stack.wit_step_iff.mpr
        ⟨rfl, ?_, A, Stack.ref_up h.2, rfl⟩⟩
      rw [h.1]
      exact Stack.layerAt_up hj
  | tm Δ₀ U t =>
      obtain ⟨rfl, hA⟩ := h
      cases t with
      | diatm x hx t =>
          obtain ⟨X, hX⟩ := hx
          obtain ⟨h1, h2⟩ := hA.diaWit hj hX
          exact ⟨rfl, by exact_mod_cast h1, ⟨X, h2⟩, (hA.push hj).openW _⟩
  | body _ Δ₀ U t =>
      obtain ⟨rfl, hA, -⟩ := h
      cases t with
      | diatm x hx t =>
          obtain ⟨X, hX⟩ := hx
          obtain ⟨h1, h2⟩ := hA.diaWit hj hX
          exact ⟨rfl, by exact_mod_cast h1, ⟨X, h2⟩, (hA.push hj).openW _⟩
  | hide => exact h.elim
  | absent => exact h.elim

/-- The possible object under a possible-object entry. -/
theorem SubE.Fits.dIdx {e : SubE σ} {L : Stack} {j : ℕ} {A : VarType}
    (h : e.Fits L j (.VTypeDia A)) :
    ∃ X, e.dIdx.layer = j ∧ Stack.ref (L.take (j + 1)) e.dIdx = some (.VTypeDia X) := by
  cases e with
  | ren w => exact ⟨A, h⟩
  | tm Δ₀ U t =>
      obtain ⟨rfl, hA⟩ := h
      cases t with
      | diatm x hx t =>
          obtain ⟨X, hX⟩ := hx
          obtain ⟨hxl, hxr⟩ := Ctx.ty_iff.mp hX
          exact ⟨X, by rw [← hA.1]; exact hxl, hA.2.ref x hxr⟩
  | body _ Δ₀ U t =>
      obtain ⟨rfl, hA, -⟩ := h
      cases t with
      | diatm x hx t =>
          obtain ⟨X, hX⟩ := hx
          obtain ⟨hxl, hxr⟩ := Ctx.ty_iff.mp hX
          exact ⟨X, by rw [← hA.1]; exact hxl, hA.2.ref x hxr⟩
  | hide => exact h.elim
  | absent => exact h.elim

/-- The content of a possible-object entry lands on its possible object's content. -/
theorem SubE.Fits.wIdx_dia {e : SubE σ} {L : Stack} {j : ℕ} {A : VarType}
    (h : e.Fits L j (.VTypeDia A)) :
    (e.proj .dia).wIdx = .step e.dIdx .dia ∧ (e.proj .dia).isWit = true := by
  cases e with
  | ren w => exact ⟨rfl, rfl⟩
  | tm Δ₀ U t =>
      obtain ⟨rfl, -⟩ := h
      cases t with
      | diatm x hx t => exact ⟨rfl, rfl⟩
  | body _ Δ₀ U t =>
      obtain ⟨rfl, -, -⟩ := h
      cases t with
      | diatm x hx t => exact ⟨rfl, rfl⟩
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

theorem Stack.isOpened_push {L : Stack} {f : ℕ} (hf : f < L.length) {m : ℤ} {y : VarSymb}
    (h : Stack.isOpened (L.take (f + 1) ++ [Layer.empty]) m y = true) :
    m ≤ f ∧ L.isOpened m y = true := by
  unfold Stack.isOpened Stack.layerAt at h ⊢
  by_cases h0 : 0 ≤ m
  · rw [if_pos h0] at h ⊢
    rw [Stack.getElem?_push hf] at h
    by_cases h1 : m.toNat ≤ f
    · rw [if_pos h1] at h; exact ⟨by omega, h⟩
    · rw [if_neg h1] at h
      by_cases h2 : m.toNat = f + 1
      · rw [if_pos h2] at h; simp [Layer.empty] at h
      · rw [if_neg h2] at h; cases h
  · rw [if_neg h0] at h; cases h

namespace Subst

/-- ⭐**A substitution fits** from the source stack `L` to the target `L'`: as many layers, the
    declared roots and the witness roots fit, and every opening is a witness whose entry fits a
    value. -/
structure Ok (θ : Subst σ) (L L' : Stack) : Prop where
  length : L.length = L'.length
  decl : ∀ r T, L.decl r = some T → (θ.root r).Fits L' r.layer T
  wroot : ∀ r X, L.wit (.root r) = some X → (θ.root r).FitsW L' r.layer X
  opened : ∀ y, L.isOpened y.layer y = true →
    ∃ X, L.wit y = some X ∧ (θ.at y).Fits L' y.layer.toNat X

theorem toNat_root (r : Root) : (VarSymb.root r).layer.toNat = r.layer := by
  simp [VarSymb.layer]

/-- ⭐**Every address fits** (K's edges). -/
theorem Ok.fits [ModalSys.KEdges] {θ : Subst σ} {L L' : Stack} (h : θ.Ok L L') :
    ∀ v : VarSymb, (∀ T, L.ref v = some T → (θ.at v).Fits L' v.layer.toNat T) ∧
      (∀ X, L.wit v = some X → (θ.at v).FitsW L' v.layer.toNat X)
  | .root r => by
      refine ⟨fun T hT => ?_, fun X hX => ?_⟩
      · rcases Stack.ref_root hT with hd | ⟨hw, ho⟩
        · rw [toNat_root]; exact h.decl r T hd
        · obtain ⟨X, hX, hf⟩ := h.opened (.root r) ho
          rw [hw] at hX
          cases hX
          exact hf
      · rw [toNat_root]; exact h.wroot r X hX
  | .step u s => by
      obtain ⟨ihr, -⟩ := Ok.fits h u
      refine ⟨fun T hT => ?_, fun X hX => ?_⟩
      · obtain ⟨U, hU, hs, hl, ho⟩ := Stack.ref_step_iff.mp hT
        have h0 := (Stack.layerAt_isSome (Stack.ref_layerAt hU)).1
        have hl' := Stack.layerAt_isSome hl
        rw [h.length] at hl'
        have hf := ihr U hU
        change (SubE.Fits L' _ ((θ.at u).proj s) T)
        rcases VarType.step_kEdges hs with rfl | rfl | rfl | rfl
        · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
          cases hs
          rw [show (VarSymb.step u .fst).layer.toNat = u.layer.toNat by
            simp [VarSymb.layer_step, Step.levels]]
          exact hf.proj_fst
        · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
          cases hs
          rw [show (VarSymb.step u .snd).layer.toNat = u.layer.toNat by
            simp [VarSymb.layer_step, Step.levels]]
          exact hf.proj_snd
        · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
          cases hs
          rw [show (VarSymb.step u .box).layer.toNat = u.layer.toNat + 1 by
            simp only [VarSymb.layer_step, Step.levels]; omega]
          exact hf.proj_box (by simp only [Step.levels] at hl'; omega)
        · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
          cases hs
          have hw : L.wit (.step u .dia) = some T :=
            Stack.wit_step_iff.mpr ⟨rfl, hl, _, hU, rfl⟩
          obtain ⟨X, hX, hf'⟩ := h.opened (.step u .dia) (ho _ rfl rfl)
          rw [hw] at hX
          cases hX
          exact hf'
      · obtain ⟨hc, hl, A, hA, hs⟩ := Stack.wit_step_iff.mp hX
        have h0 := (Stack.layerAt_isSome (Stack.ref_layerAt hA)).1
        have hl' := Stack.layerAt_isSome hl
        rw [h.length] at hl'
        have hf := ihr _ hA
        change (SubE.FitsW L' _ ((θ.at u).proj s) X)
        rcases VarType.step_kEdges hs with rfl | rfl | rfl | rfl
        · cases hc
        · cases hc
        · cases hc
        · cases hs
          rw [show (VarSymb.step u .dia).layer.toNat = u.layer.toNat + 1 by
            simp only [VarSymb.layer_step, Step.levels]; omega]
          exact hf.proj_dia (by simp only [Step.levels] at hl'; omega)

/-! ### Through the formers -/

/-- ⭐**Into `□`**: the same entries fit the truncated stacks (K's edges). -/
theorem Ok.push [ModalSys.KEdges] {θ : Subst σ} {L L' : Stack} (h : θ.Ok L L') {f : ℕ}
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
    have h0 := (Stack.layerAt_isSome (Stack.wit_layerAt hX)).1
    refine ⟨X, (Stack.Le.of_prefix (List.prefix_append _ _)).wit y (Stack.wit_take hX hm), ?_⟩
    exact hfit.mono (Stack.leTo_push (by omega) hf')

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

theorem Ok.fits_ty [ModalSys.KEdges] {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {v : VarSymb} {T : VarType} (hv : Γ.ty v = some T) :
    (θ.at v).Fits Δ.layers Δ.focus T := by
  obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp hv
  have := (hθ.fits v).1 T hr
  rwa [hl, Int.toNat_natCast, hf] at this

theorem Ok.fitsW_wit [ModalSys.KEdges] {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X) :
    (θ.at y).FitsW Δ.layers Δ.focus X := by
  obtain ⟨hl, hr⟩ := Ctx.wit_iff.mp hy
  have := (hθ.fits y).2 X hr
  rwa [hl, Int.toNat_natCast, hf] at this

theorem Ok.ctxPush [ModalSys.KEdges] {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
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
theorem Ok.ctxOpenW [ModalSys.KEdges] {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (hw : (θ.at y).isWit = true) :
    θ.Ok (Γ.openW y).layers (Δ.openW (θ.at y).wIdx).layers := by
  obtain ⟨hl, hr⟩ := Ctx.wit_iff.mp hy
  rw [Ctx.openW_layers, Ctx.openW_layers, ← hf]
  refine hθ.openAt hr (by exact_mod_cast hl) (Stack.le_openAt _ _ _) (Stack.length_openAt _ _ _)
    ?_
  have := (hθ.fitsW_wit hf hy).fits_openAt hw (by rw [← hf, ← hθ.length]; exact Γ.wf)
  rwa [← hf] at this

/-- Into `◇⁰_y` where `y`'s image is a present value: the target is unchanged. -/
theorem Ok.ctxOpenVal [ModalSys.KEdges] {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (hnew : (θ.at y).Fits Δ.layers Δ.focus X) : θ.Ok (Γ.openW y).layers Δ.layers := by
  obtain ⟨hl, hr⟩ := Ctx.wit_iff.mp hy
  rw [Ctx.openW_layers]
  exact hθ.openAt hr (by exact_mod_cast hl) (Stack.Le.refl _) rfl (by rw [hf]; exact hnew)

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

theorem Subst.dIdx_ty [ModalSys.KEdges] {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {x : VarSymb} (hx : ∃ X, Γ.ty x = some (.VTypeDia X)) :
    ∃ X, Δ.ty (θ.at x).dIdx = some (.VTypeDia X) := by
  obtain ⟨X, hX⟩ := hx
  obtain ⟨X', hl, hr⟩ := (hθ.fits_ty hf hX).dIdx
  exact ⟨X', Ctx.ty_iff.mpr ⟨hl, (Stack.take_le _ _).ref _ hr⟩⟩

/-- The body of `diatm x t`: `x`'s content opened one layer up, on both sides. -/
theorem Subst.Ok.ctxDia [ModalSys.KEdges] {θ : Subst σ} {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {x : VarSymb} (hx : ∃ X, Γ.ty x = some (.VTypeDia X)) :
    θ.Ok (Γ.push.openW (.step x .dia)).layers
      (Δ.push.openW (.step (θ.at x).dIdx .dia)).layers := by
  obtain ⟨X, hX⟩ := hx
  have hp := hθ.ctxPush hf
  have hfp : Γ.push.focus = Δ.push.focus := by simp only [Ctx.push, hf]
  have hfit := hθ.fits_ty hf hX
  have hy : Γ.push.wit (.step x .dia) = some X := by
    obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp hX
    refine Ctx.wit_iff.mpr ⟨by
      rw [VarSymb.layer_step, hl]; change (Γ.focus : ℤ) + 1 = ((Γ.focus + 1 : ℕ) : ℤ); omega, ?_⟩
    refine Stack.wit_step_iff.mpr ⟨rfl, ?_, X, ?_, rfl⟩
    · rw [hl]
      have := Stack.layerAt_lt (L := Γ.push.layers) (j := Γ.focus + 1)
        (by rw [Ctx.push_layers, Ctx.length_push_aux]; omega)
      have e : (Γ.focus : ℤ) + Step.levels .dia = ((Γ.focus + 1 : ℕ) : ℤ) := by
        change (Γ.focus : ℤ) + 1 = ((Γ.focus + 1 : ℕ) : ℤ); omega
      rw [e]
      exact this
    · rw [Ctx.push_layers]
      exact (Stack.Le.of_prefix (List.prefix_append _ _)).ref x
        (Stack.ref_take hr (Int.le_of_eq hl))
  obtain ⟨hwi, hw⟩ := hfit.wIdx_dia
  have := hp.ctxOpenW hfp hy hw
  rwa [show θ.at (.step x .dia) = (θ.at x).proj .dia from rfl, hwi] at this

mutual
  /-- Substitution in function applications. -/
  def Func.subst [ModalSys.KEdges] (θ : Subst σ) {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
      (hθ : θ.Ok Γ.layers Δ.layers) : {n : ℕ} → Func σ Γ n → Func σ Δ n
    | _, .F f => .F f
    | _, .eval g t => .eval (Func.subst θ hf hθ g) (Term.subst θ hf hθ t)

  /-- ⭐**Substitution in terms.** -/
  def Term.subst [ModalSys.KEdges] (θ : Subst σ) {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
      (hθ : θ.Ok Γ.layers Δ.layers) : {T : VarType} → Term σ Γ T → Term σ Δ T
    | _, .var v hv => (θ.at v).toVar Δ (hθ.fits_ty hf hv)
    | _, .func f => .func (Func.subst θ hf hθ f)
    | _, .unit => .unit
    | _, .pair s t => .pair (Term.subst θ hf hθ s) (Term.subst θ hf hθ t)
    | _, .boxtm t => .boxtm (Term.subst θ (by simp only [Ctx.push, hf]) (hθ.ctxPush hf) t)
    | _, .diatm x hx t =>
        .diatm (θ.at x).dIdx (Subst.dIdx_ty hf hθ hx)
          (Term.subst θ (by simp only [Ctx.openW, Ctx.modifyFocus, Ctx.push, hf])
            (hθ.ctxDia hf hx) t)
end

/-- Substitution in relation applications. -/
def Rel.subst [ModalSys.KEdges] (θ : Subst σ) {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) : {n : ℕ} → Rel σ Γ n → Rel σ Δ n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (Rel.subst θ hf hθ ρ) (Term.subst θ hf hθ t)

/-- ⭐**Substitution in formulas.**  `◇⁰_y` follows `y`'s image: kept on a witness, dropped on a
    present value, `⊥` on an absent one.  `⇑` changes nothing. -/
def WFF.subst [ModalSys.KEdges] : (θ : Subst σ) → {Γ Δ : Ctx} → {d d' : ℕ} →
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

The quantifier rules substitute for the newest binder at the focus: a term (`WFF.inst`, for
`∀`-elimination and `∃`-introduction) or the next free root (`WFF.instFree`, for `∀`-introduction
and `∃`-elimination).  Both rest on `Stack.OpenOk`: every opening is a witness, which `◇⁰`
guarantees of the contexts it builds. -/

/-- ⭐**Every opening is a witness.** -/
def Stack.OpenOk (L : Stack) : Prop :=
  ∀ y, L.isOpened y.layer y = true → ∃ X, L.wit y = some X

/-- Changing a layer without touching its openings keeps the openings. -/
theorem Stack.isOpened_modifyAt {f : Layer → Layer} (hf : ∀ ℓ, (f ℓ).opened = ℓ.opened)
    (L : Stack) (j : ℕ) (k : ℤ) (y : VarSymb) :
    (Stack.modifyAt f L j).isOpened k y = L.isOpened k y := by
  unfold Stack.isOpened Stack.layerAt
  split_ifs
  · rw [Stack.getElem?_modifyAt]
    split_ifs
    · cases L[k.toNat]? with
      | none => rfl
      | some ℓ => simp only [Option.map_some, hf]
    · rfl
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

theorem Stack.OpenOk.push [ModalSys.KEdges] {L : Stack} (h : L.OpenOk) {f : ℕ}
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

/-- An address of the target fits at its own layer (K's edges). -/
theorem fits_ren [ModalSys.KEdges] {L : Stack} {v : VarSymb} {T : VarType}
    (hv : L.ref v = some T) : (SubE.ren v : SubE σ).Fits L v.layer.toNat T := by
  have h0 := (Stack.layerAt_isSome (Stack.ref_layerAt hv)).1
  exact ⟨(Int.toNat_of_nonneg h0).symm,
    Stack.ref_take hv (Int.le_of_eq (Int.toNat_of_nonneg h0).symm)⟩

/-- Instantiation: the slot `d` at layer `j` goes to `e`, every other root to itself. -/
def inst (j d : ℕ) (e : SubE σ) : Subst σ where
  root r := if r = ⟨j, .bnd d⟩ then e else .ren (.root r)

/-- ⭐**Instantiation fits**, into any target that grows the source. -/
theorem Ok.inst [ModalSys.KEdges] {L L' : Stack} (hle : L.Le L') (hlen : L'.length = L.length)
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
      rwa [toNat_root] at this
  · rw [Stack.wit_root_bindAt] at hw
    have hr : r ≠ ⟨j, .bnd d⟩ := by rintro rfl; simp [Stack.wit] at hw
    simp only [Subst.inst, if_neg hr]
    exact ⟨rfl, Stack.wit_take (hle.wit _ hw) (Int.le_refl _)⟩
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

/-- ⭐**The layers up to the focus**: where a term of the focus lives (K's edges). -/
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

theorem Ctx.ty_trunc [ModalSys.KEdges] {Γ : Ctx} {v : VarSymb} {T : VarType}
    (hv : Γ.ty v = some T) : Γ.trunc.ty v = some T := by
  obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp hv
  exact Ctx.ty_iff.mpr ⟨hl, Stack.ref_take hr (Int.le_of_eq hl)⟩

mutual
  /-- Function applications at the layers up to the focus. -/
  def Func.restrict [ModalSys.KEdges] {Γ : Ctx} : {n : ℕ} → Func σ Γ n → Func σ Γ.trunc n
    | _, .F f => .F f
    | _, .eval g t => .eval (Func.restrict g) (Term.restrict t)

  /-- ⭐**A term of the focus, at the layers up to the focus** (K's edges: no term reads a layer
      above its own). -/
  def Term.restrict [ModalSys.KEdges] {Γ : Ctx} : {T : VarType} → Term σ Γ T → Term σ Γ.trunc T
    | _, .var v hv => .var v (Ctx.ty_trunc hv)
    | _, .func f => .func (Func.restrict f)
    | _, .unit => .unit
    | _, .pair s t => .pair (Term.restrict s) (Term.restrict t)
    | _, .boxtm t => .boxtm (Term.mono Γ.push_le_trunc t)
    | _, .diatm x hx t =>
        .diatm x (hx.imp fun _ hX => Ctx.ty_trunc hX) (Term.mono (Γ.push_le_trunc.openW _) t)
end

/-- ⭐**Instantiation**: the newest binder at the focus, by a term of the focus. -/
def WFF.inst [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} {T : VarType} (ho : Γ.layers.OpenOk)
    (hs : Γ.layers.BndBelow d) (φ : WFF σ (Γ.bind d T) (d + 1)) (t : Term σ Γ T) : WFF σ Γ d :=
  WFF.subst (Subst.inst Γ.focus d (.tm Γ.trunc T t.restrict)) (Γ := Γ.bind d T) (Δ := Γ) rfl
    (Subst.Ok.inst (Stack.Le.refl _) rfl ho hs Γ.wf ⟨rfl, Γ.trunc_at⟩) (hs.bindAt _ T) hs φ

/-- ⭐**A binder opened at a fresh root**: the newest binder at the focus, by the next free root of
    the focus. -/
def WFF.instFree [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} {T : VarType} (ho : Γ.layers.OpenOk)
    (hs : Γ.layers.BndBelow d) (φ : WFF σ (Γ.bind d T) (d + 1)) :
    WFF σ (Γ.addEntry (.decl T)) d :=
  WFF.subst (Subst.inst Γ.focus d (.ren (.root ⟨Γ.focus, .free Γ.nextName⟩)))
    (Γ := Γ.bind d T) (Δ := Γ.addEntry (.decl T)) rfl
    (Subst.Ok.inst (Γ.le_addEntry _).layers (Stack.length_modifyAt _ _ _) ho hs Γ.wf (by
      have := Subst.fits_ren (σ := σ) (Stack.ref_of_decl (Γ.decl_addEntry T))
      rwa [Subst.toNat_root] at this))
    (hs.bindAt _ T) (hs.addEntry _) φ

end V13
