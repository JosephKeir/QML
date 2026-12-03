import QML.QML_v13_Mono

/-!
# QML v13 — moving terms and formulas along layer maps

Spec §5.13 (D16).  `□φ`'s body `φ` sits on a fresh layer above the focus `i`.  An axiom lets it be
read at another open layer `i + d` (T: `d = 0`, 4: `d ≥ 2`): its own layer is taken there, with the
layers above it, and the layers up to `i` stay.

* ⭐`ArrMap ρ`: a layer map sends neighbouring layers along an arrow.  Then it sends every arrow
  along an arrow (`ArrMap.arrow`).  The eliminations' maps are `dropMap i d`.
* `VarSymb.move`: an address's root is taken to its new layer, and each modal step to the step
  between the new layers.
* `Ctx.Moves ρ Γ Γ'`: `Γ'` has at `ρ i` everything that `Γ` has at `i`.  It passes through every
  former; into `□` the map continues one layer at a time (`upMap`).
* ⭐`Term.move`, `WFF.move`.  `⇑` becomes `⇑ⁿ` (`WFF.raise`), with `n` the distance between the new
  layers: it disappears where T merges two layers, and is repeated along 4's arrows.
* Laws: a map that is the identity weakens (`Term.move_id`, `WFF.move_id`); moving commutes with
  weakening (`Term.move_mono_both`, `WFF.move_mono_both`); moving a term twice is moving it once
  (`Term.move_move`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Layer maps -/

/-- ⭐**A layer map**: neighbouring layers are sent along an arrow. -/
def ArrMap (ρ : ℕ → ℕ) : Prop := ∀ l, ∃ e, ρ (l + 1) = ρ l + e ∧ ModalSys.arr e = true

theorem ArrMap.le {ρ : ℕ → ℕ} (h : ArrMap ρ) {l m : ℕ} (hlm : l ≤ m) : ρ l ≤ ρ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlm
  clear hlm
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
      obtain ⟨e, he, -⟩ := h (l + k)
      exact ih.trans (by rw [← Nat.add_assoc, he]; exact Nat.le_add_right _ _)

/-- ⭐**A layer map sends arrows along arrows.** -/
theorem ArrMap.arrow {ρ : ℕ → ℕ} (h : ArrMap ρ) (l : ℕ) {d : ℕ} (hd : ModalSys.arr d = true) :
    ModalSys.arr (ρ (l + d) - ρ l) = true := by
  have key : ∀ k, ModalSys.Four = true → ∃ e, ρ (l + (k + 1)) = ρ l + e ∧
      ModalSys.arr e = true := fun k h4 => by
    induction k with
    | zero => exact h l
    | succ k ih =>
        obtain ⟨e, he, hea⟩ := ih
        obtain ⟨e', he', hea'⟩ := h (l + (k + 1))
        exact ⟨e + e', by rw [← Nat.add_assoc, he', he, Nat.add_assoc],
          ModalSys.arr_add h4 hea hea'⟩
  rcases ModalSys.arr_iff.mp hd with rfl | ⟨hT, rfl⟩ | ⟨h4, h2⟩
  · obtain ⟨e, he, hea⟩ := h l
    rwa [he, Nat.add_sub_cancel_left]
  · rw [Nat.add_zero, Nat.sub_self]
    exact hd
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    obtain ⟨e, he, hea⟩ := key k h4
    rwa [he, Nat.add_sub_cancel_left]

theorem ArrMap.id : ArrMap (fun l => l) := fun _ => ⟨1, rfl, ModalSys.arr_one⟩

theorem ArrMap.comp {ρ ρ' : ℕ → ℕ} (h : ArrMap ρ) (h' : ArrMap ρ') : ArrMap fun l => ρ' (ρ l) :=
  fun l => by
    obtain ⟨e, he, hea⟩ := h l
    refine ⟨ρ' (ρ l + e) - ρ' (ρ l), ?_, h'.arrow _ hea⟩
    have := h'.le (Nat.le_add_right (ρ l) e)
    change ρ' (ρ (l + 1)) = ρ' (ρ l) + _
    rw [he]
    omega

/-- The map above a layer `f`: one layer at a time. -/
def upMap (ρ : ℕ → ℕ) (f : ℕ) : ℕ → ℕ := fun l => if l ≤ f then ρ l else ρ f + (l - f)

theorem upMap_le {ρ : ℕ → ℕ} {f l : ℕ} (h : l ≤ f) : upMap ρ f l = ρ l := if_pos h

theorem upMap_succ (ρ : ℕ → ℕ) (f : ℕ) : upMap ρ f (f + 1) = ρ f + 1 := by
  unfold upMap
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem ArrMap.up {ρ : ℕ → ℕ} (h : ArrMap ρ) (f : ℕ) : ArrMap (upMap ρ f) := fun l => by
  rcases Nat.lt_trichotomy l f with hl | rfl | hl
  · rw [upMap_le hl, upMap_le (Nat.le_of_lt hl)]
    exact h l
  · rw [upMap_succ, upMap_le (Nat.le_refl _)]
    exact ⟨1, rfl, ModalSys.arr_one⟩
  · refine ⟨1, ?_, ModalSys.arr_one⟩
    unfold upMap
    rw [if_neg (by omega), if_neg (by omega)]
    omega

theorem upMap_self (f l : ℕ) : upMap (fun l => l) f l = l := by
  unfold upMap
  split_ifs with h
  · rfl
  · exact Nat.add_sub_of_le (Nat.le_of_not_le h)

/-- Maps that agree up to `f` agree above it. -/
theorem upMap_congr {ρ ρ' : ℕ → ℕ} {f : ℕ} (e : ∀ l, l ≤ f → ρ l = ρ' l) (l : ℕ) :
    upMap ρ f l = upMap ρ' f l := by
  unfold upMap
  split_ifs with h
  · exact e l h
  · rw [e f (Nat.le_refl _)]

/-- Maps in turn, above a layer. -/
theorem upMap_upMap {ρ ρ' ρ'' : ℕ → ℕ} (h : ArrMap ρ) {f f' : ℕ} (hf : f' = ρ f)
    (e : ∀ l, l ≤ f → ρ' (ρ l) = ρ'' l) (l : ℕ) :
    upMap ρ' f' (upMap ρ f l) = upMap ρ'' f l := by
  subst hf
  by_cases hl : l ≤ f
  · rw [upMap_le hl, upMap_le hl, upMap_le (h.le hl), e l hl]
  · have hf := e f (Nat.le_refl f)
    unfold upMap
    rw [if_neg hl, if_neg hl, if_neg (by omega), hf]
    omega

/-- ⭐**`□`-elimination's map**: `□`'s layer `i + 1` is read at `i + d`; the layers up to `i`
    stay. -/
def dropMap (i d : ℕ) : ℕ → ℕ := fun l => if l ≤ i then l else l - 1 + d

theorem dropMap_le {i d l : ℕ} (h : l ≤ i) : dropMap i d l = l := if_pos h

theorem dropMap_succ (i d : ℕ) : dropMap i d (i + 1) = i + d := by
  unfold dropMap
  rw [if_neg (by omega), Nat.add_sub_cancel]

theorem ArrMap.drop (i : ℕ) {d : ℕ} (hd : ModalSys.arr d = true) : ArrMap (dropMap i d) :=
  fun l => by
    rcases Nat.lt_trichotomy l i with hl | rfl | hl
    · rw [dropMap_le hl, dropMap_le (Nat.le_of_lt hl)]
      exact ⟨1, rfl, ModalSys.arr_one⟩
    · rw [dropMap_succ, dropMap_le (Nat.le_refl _)]
      exact ⟨d, rfl, hd⟩
    · refine ⟨1, ?_, ModalSys.arr_one⟩
      unfold dropMap
      rw [if_neg (by omega), if_neg (by omega)]
      omega

theorem dropMap_one (i l : ℕ) : dropMap i 1 l = l := by
  unfold dropMap
  split_ifs <;> omega

theorem dropMap_one_eq (i : ℕ) : dropMap i 1 = fun l => l := funext (dropMap_one i)

/-- Two arrows on from a layer. -/
theorem dropMap_dropMap (i d e l : ℕ) (hl : l ≤ i + 1) :
    dropMap (i + d) e (upMap (dropMap i d) (i + 1) (dropMap i 2 l)) = dropMap i (d + e) l := by
  unfold upMap dropMap
  split_ifs <;> omega

/-! ## Moving addresses -/

/-- A step from layer `l`, moved. -/
def Step.move (ρ : ℕ → ℕ) (l : ℕ) : Step → Step
  | .box d => .box (ρ (l + d) - ρ l)
  | .dia d => .dia (ρ (l + d) - ρ l)
  | .fst => .fst
  | .snd => .snd

/-- ⭐**An address, moved**: its root at its new layer, its steps between the new layers. -/
def VarSymb.move (ρ : ℕ → ℕ) : VarSymb → VarSymb
  | .root r => .root ⟨ρ r.layer, r.name⟩
  | .step v s => .step (v.move ρ) (s.move ρ v.layer)

theorem Step.levels_move {ρ : ℕ → ℕ} (h : ArrMap ρ) (l : ℕ) (s : Step) :
    ρ l + (s.move ρ l).levels = ρ (l + s.levels) := by
  cases s with
  | fst => rfl
  | snd => rfl
  | box d => exact Nat.add_sub_of_le (h.le (Nat.le_add_right l d))
  | dia d => exact Nat.add_sub_of_le (h.le (Nat.le_add_right l d))

/-- ⭐**A moved address lives at its moved layer.** -/
theorem VarSymb.layer_move {ρ : ℕ → ℕ} (h : ArrMap ρ) :
    ∀ v : VarSymb, (v.move ρ).layer = ρ v.layer
  | .root _ => rfl
  | .step v s => by
      rw [VarSymb.move, VarSymb.layer_step, VarSymb.layer_move h v, VarSymb.layer_step,
        Step.levels_move h]

theorem VarSymb.base_move {ρ : ℕ → ℕ} (h : ArrMap ρ) : ∀ v : VarSymb, (v.move ρ).base = ρ v.base
  | .root _ => rfl
  | .step v _ => VarSymb.layer_move h v

theorem Step.move_congr {ρ ρ' : ℕ → ℕ} {l : ℕ} (s : Step)
    (e : ∀ k, k ≤ l + s.levels → ρ k = ρ' k) : s.move ρ l = s.move ρ' l := by
  cases s with
  | fst => rfl
  | snd => rfl
  | box d => exact congrArg Step.box (congrArg₂ (· - ·) (e _ (Nat.le_refl _))
      (e l (Nat.le_add_right _ _)))
  | dia d => exact congrArg Step.dia (congrArg₂ (· - ·) (e _ (Nat.le_refl _))
      (e l (Nat.le_add_right _ _)))

/-- A moved address depends on the map up to its layer. -/
theorem VarSymb.move_congr {ρ ρ' : ℕ → ℕ} :
    ∀ (v : VarSymb), (∀ l, l ≤ v.layer → ρ l = ρ' l) → v.move ρ = v.move ρ'
  | .root r, e => by
      simp only [VarSymb.move]
      rw [e r.layer (Nat.le_refl _)]
  | .step v s, e => by
      simp only [VarSymb.move]
      rw [VarSymb.move_congr v fun l hl => e l (hl.trans (Nat.le_add_right _ _)),
        Step.move_congr s e]

theorem VarSymb.move_self : ∀ v : VarSymb, v.move (fun l => l) = v
  | .root _ => rfl
  | .step v s => by
      rw [VarSymb.move, VarSymb.move_self v]
      cases s with
      | fst => rfl
      | snd => rfl
      | box d => exact congrArg (fun k => v.step (.box k)) (Nat.add_sub_cancel_left _ _)
      | dia d => exact congrArg (fun k => v.step (.dia k)) (Nat.add_sub_cancel_left _ _)

/-- Where the map is the identity an address stays. -/
theorem VarSymb.move_id {ρ : ℕ → ℕ} (v : VarSymb) (e : ∀ l, l ≤ v.layer → ρ l = l) :
    v.move ρ = v :=
  (v.move_congr e).trans v.move_self

/-- Moving an address twice. -/
theorem VarSymb.move_move {ρ ρ' : ℕ → ℕ} (h : ArrMap ρ) :
    ∀ v : VarSymb, (v.move ρ).move ρ' = v.move fun l => ρ' (ρ l)
  | .root _ => rfl
  | .step v s => by
      simp only [VarSymb.move]
      rw [VarSymb.move_move h v, VarSymb.layer_move h v]
      have hl := fun d => h.le (Nat.le_add_right v.layer d)
      cases s with
      | fst => rfl
      | snd => rfl
      | box d => simp only [Step.move]; rw [Nat.add_sub_of_le (hl d)]
      | dia d => simp only [Step.move]; rw [Nat.add_sub_of_le (hl d)]

theorem VarType.step_move {ρ : ℕ → ℕ} (h : ArrMap ρ) (l : ℕ) {U T : VarType} {s : Step}
    (hs : U.step s = some T) : U.step (s.move ρ l) = some T := by
  rcases VarType.step_cases hs with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨d, rfl, hd, rfl⟩ |
    ⟨d, rfl, hd, rfl⟩
  · rfl
  · rfl
  · exact VarType.step_box (h.arrow l hd) _
  · exact VarType.step_dia (h.arrow l hd) _

theorem Step.isContent_move (ρ : ℕ → ℕ) (l : ℕ) (s : Step) :
    (s.move ρ l).isContent = s.isContent := by
  cases s <;> rfl

/-- Two pairs of moves of an address agree when their maps do. -/
theorem VarSymb.move_comm {ρ₁ ρ₁' ρ₂ ρ₂' : ℕ → ℕ} (h₁ : ArrMap ρ₁) (h₂ : ArrMap ρ₂) (v : VarSymb)
    (e : ∀ l, l ≤ v.layer → ρ₁' (ρ₁ l) = ρ₂' (ρ₂ l)) :
    (v.move ρ₁).move ρ₁' = (v.move ρ₂).move ρ₂' := by
  rw [v.move_move h₁, v.move_move h₂, v.move_congr e]

/-! ## Moving stacks and contexts -/

/-- A layer `ℓ` at `i`, found within a layer of the target. -/
structure Layer.Moves (ρ : ℕ → ℕ) (i : ℕ) (ℓ ℓ' : Layer) : Prop where
  entries : ℓ.entries <+: ℓ'.entries
  slots : ∀ d T, ℓ.slots.lookup d = some T → ℓ'.slots.lookup d = some T
  opened : ∀ y : VarSymb, y.layer = i → y ∈ ℓ.opened → y.move ρ ∈ ℓ'.opened

theorem Layer.empty_moves (ρ : ℕ → ℕ) (i : ℕ) (ℓ' : Layer) : Layer.empty.Moves ρ i ℓ' :=
  ⟨List.nil_prefix, fun _ _ h => by simp [Layer.empty] at h,
    fun _ _ h => by simp [Layer.empty] at h⟩

theorem Layer.Moves.congr {ρ ρ' : ℕ → ℕ} {i : ℕ} {ℓ ℓ' : Layer} (h : ℓ.Moves ρ i ℓ')
    (e : ∀ l, l ≤ i → ρ l = ρ' l) : ℓ.Moves ρ' i ℓ' :=
  ⟨h.entries, h.slots, fun y hy ho => by
    rw [← y.move_congr (hy ▸ e)]; exact h.opened y hy ho⟩

/-- ⭐**A stack moved into another**: each layer is found at its new place. -/
def Stack.Moves (ρ : ℕ → ℕ) (L L' : Stack) : Prop :=
  ∀ (i : ℕ) (ℓ : Layer), L[i]? = some ℓ → ∃ ℓ', L'[ρ i]? = some ℓ' ∧ ℓ.Moves ρ i ℓ'

theorem Stack.Moves.layerAt {ρ : ℕ → ℕ} {L L' : Stack} (h : Stack.Moves ρ L L') {k : ℕ}
    (hk : (L.layerAt k).isSome) : (L'.layerAt (ρ k)).isSome := by
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨ℓ', hℓ', -⟩ := h k ℓ hℓ
  exact Option.isSome_iff_exists.mpr ⟨ℓ', hℓ'⟩

theorem Stack.Moves.isOpened {ρ : ℕ → ℕ} {L L' : Stack} (h : Stack.Moves ρ L L') {y : VarSymb}
    (hy : L.isOpened y.layer y = true) : L'.isOpened (ρ y.layer) (y.move ρ) = true := by
  unfold Stack.isOpened at hy ⊢
  rw [Stack.layerAt_eq] at hy ⊢
  cases hℓ : L[y.layer]? with
  | none => rw [hℓ] at hy; cases hy
  | some ℓ =>
      rw [hℓ] at hy
      obtain ⟨ℓ', hℓ', hm⟩ := h _ ℓ hℓ
      rw [hℓ']
      exact decide_eq_true (hm.opened y rfl (of_decide_eq_true hy))

theorem Stack.Moves.decl {ρ : ℕ → ℕ} {L L' : Stack} (h : Stack.Moves ρ L L') {r : Root}
    {T : VarType} (hr : L.decl r = some T) : L'.decl ⟨ρ r.layer, r.name⟩ = some T := by
  obtain ⟨j, n | d⟩ := r
  · simp only [Stack.decl] at hr ⊢
    cases hℓ : L[j]? with
    | none => rw [hℓ] at hr; cases hr
    | some ℓ =>
        rw [hℓ] at hr
        obtain ⟨ℓ', hℓ', hm⟩ := h j ℓ hℓ
        rw [hℓ']
        dsimp only at hr ⊢
        cases he : ℓ.entries[n]? with
        | none => rw [he] at hr; cases hr
        | some e =>
            rw [he] at hr
            obtain ⟨t, ht⟩ := hm.entries
            rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1, he]
            exact hr
  · simp only [Stack.decl] at hr ⊢
    cases hℓ : L[j]? with
    | none => rw [hℓ] at hr; cases hr
    | some ℓ =>
        rw [hℓ] at hr
        obtain ⟨ℓ', hℓ', hm⟩ := h j ℓ hℓ
        rw [hℓ']
        exact hm.slots d T hr

theorem Stack.Moves.wit_root {ρ : ℕ → ℕ} {L L' : Stack} (h : Stack.Moves ρ L L') {r : Root}
    {X : VarType} (hr : L.wit (.root r) = some X) :
    L'.wit (.root ⟨ρ r.layer, r.name⟩) = some X := by
  obtain ⟨j, n | d⟩ := r
  · simp only [Stack.wit] at hr ⊢
    cases hℓ : L[j]? with
    | none => rw [hℓ] at hr; cases hr
    | some ℓ =>
        rw [hℓ] at hr
        obtain ⟨ℓ', hℓ', hm⟩ := h j ℓ hℓ
        rw [hℓ']
        dsimp only at hr ⊢
        cases he : ℓ.entries[n]? with
        | none => rw [he] at hr; cases hr
        | some e =>
            rw [he] at hr
            obtain ⟨t, ht⟩ := hm.entries
            rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1, he]
            exact hr
  · simp [Stack.wit] at hr

/-- ⭐**The lookup moves along.** -/
theorem Stack.Moves.ref {ρ : ℕ → ℕ} {L L' : Stack} (h : Stack.Moves ρ L L') (hρ : ArrMap ρ) :
    ∀ (v : VarSymb) {T : VarType}, L.ref v = some T → L'.ref (v.move ρ) = some T
  | .root r, T, hv => by
      rcases Stack.ref_root hv with hd | ⟨hw, ho⟩
      · exact Stack.ref_of_decl (h.decl hd)
      · exact Stack.ref_of_wit (h.wit_root hw) (h.isOpened (y := .root r) ho)
  | .step v s, T, hv => by
      obtain ⟨U, hU, hs, hl, ho⟩ := Stack.ref_step_iff.mp hv
      have e : (v.move ρ).layer + (s.move ρ v.layer).levels = ρ (v.layer + s.levels) := by
        rw [VarSymb.layer_move hρ, Step.levels_move hρ]
      refine Stack.ref_step_iff.mpr ⟨U, h.ref hρ v hU, VarType.step_move hρ _ hs, ?_,
        fun A hA hc => ?_⟩
      · rw [e]
        exact h.layerAt hl
      · rw [e]
        rw [Step.isContent_move] at hc
        exact h.isOpened (y := .step v s) (ho A hA hc)

/-- ⭐**Witnesses move along.** -/
theorem Stack.Moves.wit {ρ : ℕ → ℕ} {L L' : Stack} (h : Stack.Moves ρ L L') (hρ : ArrMap ρ) :
    ∀ (y : VarSymb) {X : VarType}, L.wit y = some X → L'.wit (y.move ρ) = some X
  | .root _, _, hy => h.wit_root hy
  | .step v s, X, hy => by
      obtain ⟨hc, hl, A, hA, hs⟩ := Stack.wit_step_iff.mp hy
      refine Stack.wit_step_iff.mpr ⟨by rw [Step.isContent_move]; exact hc, ?_, A, h.ref hρ v hA,
        VarType.step_move hρ _ hs⟩
      rw [VarSymb.layer_move hρ, Step.levels_move hρ]
      exact h.layerAt hl

/-- ⭐**A context moved into another.** -/
structure Ctx.Moves (ρ : ℕ → ℕ) (Γ Γ' : Ctx) : Prop where
  arr : ArrMap ρ
  focus : Γ'.focus = ρ Γ.focus
  layers : Stack.Moves ρ Γ.layers Γ'.layers

namespace Ctx.Moves

variable {ρ : ℕ → ℕ} {Γ Γ' : Ctx}

theorem ty (h : Γ.Moves ρ Γ') {v : VarSymb} {T : VarType} (hv : Γ.ty v = some T) :
    Γ'.ty (v.move ρ) = some T := by
  obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp hv
  exact Ctx.ty_iff.mpr ⟨by rw [VarSymb.layer_move h.arr, hl, h.focus], h.layers.ref h.arr v hr⟩

theorem witF (h : Γ.Moves ρ Γ') {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X) :
    Γ'.wit (y.move ρ) = some X := by
  obtain ⟨hl, hr⟩ := Ctx.wit_iff.mp hy
  exact Ctx.wit_iff.mpr ⟨by rw [VarSymb.layer_move h.arr, hl, h.focus], h.layers.wit h.arr y hr⟩

/-- ⭐**Into `□`**: the map continues one layer at a time. -/
theorem push (h : Γ.Moves ρ Γ') : Γ.push.Moves (upMap ρ Γ.focus) Γ'.push := by
  have w := Γ.wf
  have w' := Γ'.wf
  refine ⟨h.arr.up _, ?_, fun i ℓ hi => ?_⟩
  · change Γ'.focus + 1 = upMap ρ Γ.focus (Γ.focus + 1)
    rw [upMap_succ, h.focus]
  · rw [Ctx.push_layers] at hi ⊢
    have hl : (Γ.layers.take (Γ.focus + 1)).length = Γ.focus + 1 := by
      rw [List.length_take]; omega
    have hl' : (Γ'.layers.take (Γ'.focus + 1)).length = Γ'.focus + 1 := by
      rw [List.length_take]; omega
    by_cases hif : i ≤ Γ.focus
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)] at hi
      obtain ⟨ℓ', hℓ', hm⟩ := h.layers i ℓ hi
      have := h.arr.le hif
      refine ⟨ℓ', ?_, hm.congr fun l hl => (upMap_le (hl.trans hif)).symm⟩
      rw [upMap_le hif, List.getElem?_append_left (by rw [hl', h.focus]; omega),
        List.getElem?_take_of_lt (by rw [h.focus]; omega)]
      exact hℓ'
    · rw [List.getElem?_append_right (by omega), hl] at hi
      obtain rfl : i = Γ.focus + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_singleton] at this
        omega
      rw [Nat.sub_self] at hi
      cases hi
      refine ⟨Layer.empty, ?_, Layer.empty_moves _ _ _⟩
      rw [upMap_succ, List.getElem?_append_right (by rw [hl', h.focus]), hl', h.focus,
        Nat.sub_self]
      rfl

/-- A possible object held here stays held where its layer goes. -/
theorem poss (h : Γ.Moves ρ Γ') {y : VarSymb} {X : VarType} (hy : Γ.Poss y X) :
    Γ'.Poss (y.move (upMap ρ Γ.focus)) X :=
  ⟨h.push.witF hy.1, by
    rw [VarSymb.base_move (h.arr.up _), upMap_le hy.2, h.focus]
    exact h.arr.le hy.2⟩

/-- Into a change of the focus's layer. -/
theorem modifyFocus (h : Γ.Moves ρ Γ') {f f' : Layer → Layer}
    (hf : ∀ ℓ ℓ' : Layer, Γ.layers[Γ.focus]? = some ℓ → ℓ.Moves ρ Γ.focus ℓ' →
      (f ℓ).Moves ρ Γ.focus (f' ℓ'))
    (hg : ∀ (i : ℕ) (ℓ ℓ' : Layer), Γ.layers[i]? = some ℓ → ℓ.Moves ρ i ℓ' → ℓ.Moves ρ i (f' ℓ')) :
    (Γ.modifyFocus f).Moves ρ (Γ'.modifyFocus f') := by
  refine ⟨h.arr, h.focus, fun i ℓ hi => ?_⟩
  change (Stack.modifyAt f Γ.layers Γ.focus)[i]? = some ℓ at hi
  change ∃ ℓ', (Stack.modifyAt f' Γ'.layers Γ'.focus)[ρ i]? = some ℓ' ∧ _
  rw [Stack.getElem?_modifyAt] at hi ⊢
  by_cases e : i = Γ.focus
  · subst e
    rw [if_pos rfl] at hi
    rw [if_pos h.focus.symm]
    cases hℓ : Γ.layers[Γ.focus]? with
    | none => rw [hℓ] at hi; cases hi
    | some ℓ₀ =>
        rw [hℓ] at hi
        cases hi
        obtain ⟨ℓ', hℓ', hm⟩ := h.layers _ ℓ₀ hℓ
        rw [hℓ']
        exact ⟨_, rfl, hf _ _ hℓ hm⟩
  · rw [if_neg e] at hi
    obtain ⟨ℓ', hℓ', hm⟩ := h.layers _ ℓ hi
    rw [hℓ']
    split_ifs
    · exact ⟨_, rfl, hg i _ _ hi hm⟩
    · exact ⟨_, rfl, hm⟩

/-- Into `◇⁰`. -/
theorem openW (h : Γ.Moves ρ Γ') (y : VarSymb) :
    (Γ.openW y).Moves ρ (Γ'.openW (y.move ρ)) :=
  h.modifyFocus (fun _ _ _ hm => ⟨hm.entries, hm.slots, fun z hz ho => by
      simp only [List.mem_append, List.mem_singleton] at ho ⊢
      exact ho.imp (hm.opened z hz) fun e => by rw [e]⟩)
    fun _ _ _ _ hm => ⟨hm.entries, hm.slots, fun z hz ho => by
      simp only [List.mem_append, List.mem_singleton]
      exact Or.inl (hm.opened z hz ho)⟩

/-- Under a binder: the slots below are at smaller depths. -/
theorem bind (h : Γ.Moves ρ Γ') {d : ℕ} (hs : Γ.layers.BndBelow d) (T : VarType) :
    (Γ.bind d T).Moves ρ (Γ'.bind d T) :=
  h.modifyFocus (fun _ _ _ hm => ⟨hm.entries, fun e U he => by
      simp only [List.lookup_cons] at he ⊢
      split at he
      · exact he
      · exact hm.slots e U he, hm.opened⟩)
    fun _ ℓ _ hi hm => ⟨hm.entries, fun e U he => by
      simp only [List.lookup_cons]
      split
      · rename_i hb
        obtain ⟨p, hp, rfl⟩ := lookup_some_mem he
        have := hs ℓ (List.mem_of_getElem? hi) p hp
        simp only [beq_iff_eq] at hb
        omega
      · exact hm.slots e U he, hm.opened⟩

theorem below_lt (h : Γ.Moves ρ Γ') : ρ (Γ.focus - 1) < Γ'.layers.length :=
  Nat.lt_of_le_of_lt (h.focus ▸ h.arr.le (Nat.sub_le _ _)) Γ'.wf

/-- Into `⇑`: the layer below, at its new place. -/
theorem down (h : Γ.Moves ρ Γ') : Γ.down.Moves ρ ⟨Γ'.layers, ρ (Γ.focus - 1), h.below_lt⟩ :=
  ⟨h.arr, rfl, h.layers⟩

/-- Moves in turn. -/
theorem comp {ρ' : ℕ → ℕ} {Γ'' : Ctx} (h : Γ.Moves ρ Γ') (h' : Γ'.Moves ρ' Γ'') :
    Γ.Moves (fun l => ρ' (ρ l)) Γ'' :=
  ⟨h.arr.comp h'.arr, by rw [h'.focus, h.focus], fun i ℓ hi => by
    obtain ⟨ℓ', hℓ', hm⟩ := h.layers i ℓ hi
    obtain ⟨ℓ'', hℓ'', hm'⟩ := h'.layers _ ℓ' hℓ'
    exact ⟨ℓ'', hℓ'', hm.entries.trans hm'.entries, fun d T hd => hm'.slots d T (hm.slots d T hd),
      fun y hy ho => by
        rw [← y.move_move h.arr]
        exact hm'.opened _ (by rw [VarSymb.layer_move h.arr, hy]) (hm.opened y hy ho)⟩⟩

/-- The target grows. -/
theorem trans_le {Γ'' : Ctx} (h : Γ.Moves ρ Γ') (h' : Γ'.Le Γ'') : Γ.Moves ρ Γ'' :=
  ⟨h.arr, h'.focus ▸ h.focus, fun i ℓ hi => by
    obtain ⟨ℓ', hℓ', hm⟩ := h.layers i ℓ hi
    obtain ⟨ℓ'', hℓ'', hle⟩ := h'.layers.getElem? hℓ'
    exact ⟨ℓ'', hℓ'', hm.entries.trans hle.entries, fun d T hd => hle.slots d T (hm.slots d T hd),
      fun y hy ho => hle.opened _ (hm.opened y hy ho)⟩⟩

/-- The source shrinks. -/
theorem le_trans {Γ₀ : Ctx} (h₀ : Γ₀.Le Γ) (h : Γ.Moves ρ Γ') : Γ₀.Moves ρ Γ' :=
  ⟨h.arr, h₀.focus ▸ h.focus, fun i ℓ hi => by
    obtain ⟨ℓ₁, hℓ₁, hle⟩ := h₀.layers.getElem? hi
    obtain ⟨ℓ', hℓ', hm⟩ := h.layers i ℓ₁ hℓ₁
    exact ⟨ℓ', hℓ', hle.entries.trans hm.entries, fun d T hd => hm.slots d T (hle.slots d T hd),
      fun y hy ho => hm.opened y hy (hle.opened y ho)⟩⟩

/-- A map that is the identity is an inclusion. -/
theorem of_le (h : Γ.Le Γ') : Γ.Moves (fun l => l) Γ' :=
  ⟨ArrMap.id, h.focus.symm, fun i ℓ hi => by
    obtain ⟨ℓ', hℓ', hle⟩ := h.layers.getElem? hi
    exact ⟨ℓ', hℓ', hle.entries, hle.slots, fun y _ ho => by
      rw [VarSymb.move_self]; exact hle.opened y ho⟩⟩

theorem of_le_drop (h : Γ.Le Γ') (f : ℕ) : Γ.Moves (dropMap f 1) Γ' := by
  rw [dropMap_one_eq]
  exact of_le h

end Ctx.Moves

/-! ### `□`'s body, read along an arrow -/

/-- ⭐**`□`'s body moves to every open layer `d` up with an arrow.** -/
theorem Ctx.push_moves {Γ Δ : Ctx} {d : ℕ} (hd : ModalSys.arr d = true)
    (hf : Δ.focus = Γ.focus + d) (hL : Stack.Le (Γ.layers.take (Γ.focus + 1)) Δ.layers) :
    Γ.push.Moves (dropMap Γ.focus d) Δ := by
  refine ⟨ArrMap.drop _ hd, by rw [hf]; exact (dropMap_succ _ _).symm, fun i ℓ hi => ?_⟩
  have w := Γ.wf
  have hl : (Γ.layers.take (Γ.focus + 1)).length = Γ.focus + 1 := by rw [List.length_take]; omega
  rw [Ctx.push_layers] at hi
  by_cases hif : i ≤ Γ.focus
  · rw [List.getElem?_append_left (by omega)] at hi
    obtain ⟨ℓ', hℓ', hle⟩ := hL.getElem? hi
    refine ⟨ℓ', by rw [dropMap_le hif]; exact hℓ', hle.entries, hle.slots, fun y hy ho => ?_⟩
    rw [y.move_id fun l hl => dropMap_le (hl.trans (hy ▸ hif))]
    exact hle.opened y ho
  · rw [List.getElem?_append_right (by omega), hl] at hi
    obtain rfl : i = Γ.focus + 1 := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_singleton] at this
      omega
    rw [Nat.sub_self] at hi
    cases hi
    rw [dropMap_succ, ← hf]
    exact ⟨_, List.getElem?_eq_getElem Δ.wf, Layer.empty_moves _ _ _⟩

/-- T: `□`'s body, read here. -/
theorem Ctx.push_moves_here (hT : ModalSys.T = true) (Γ : Ctx) :
    Γ.push.Moves (dropMap Γ.focus 0) Γ :=
  Ctx.push_moves (ModalSys.arr_zero hT) rfl (Stack.take_le _ _)

/-- 4: `□`'s body, read one layer further up. -/
theorem Ctx.push_moves_two (h4 : ModalSys.Four = true) (Γ : Ctx) :
    Γ.push.Moves (dropMap Γ.focus 2) Γ.push.push :=
  Ctx.push_moves (ModalSys.arr_two h4 (Nat.le_refl 2)) rfl (by
    rw [Ctx.push_layers Γ.push, Ctx.push_layers Γ]
    refine Stack.Le.trans ?_ (Stack.Le.of_prefix (List.prefix_append _ _))
    have e : Γ.layers.take (Γ.focus + 1) =
        (Γ.layers.take (Γ.focus + 1) ++ [Layer.empty]).take (Γ.focus + 1) := by
      rw [List.take_append_of_le_length (by rw [List.length_take]; have := Γ.wf; omega),
        List.take_take, Nat.min_self]
    conv => lhs; rw [e]
    exact Stack.take_le_take _ (by change Γ.focus + 1 ≤ Γ.focus + 1 + 1; omega))

/-- `d` fresh layers above the focus, the focus on top (`□`'s body at `d = 1`, the stack up to the
    focus at `d = 0`). -/
def Ctx.pushN (Γ : Ctx) (d : ℕ) : Ctx :=
  ⟨Γ.layers.take (Γ.focus + 1) ++ List.replicate d Layer.empty, Γ.focus + d, by
    have := Γ.wf
    simp only [List.length_append, List.length_take, List.length_replicate]
    omega⟩

theorem Ctx.push_moves_pushN (Γ : Ctx) {d : ℕ} (hd : ModalSys.arr d = true) :
    Γ.push.Moves (dropMap Γ.focus d) (Γ.pushN d) :=
  Ctx.push_moves hd rfl (Stack.Le.of_prefix (List.prefix_append _ _))

/-- Fresh layers fit within any layers. -/
theorem Ctx.pushN_le {Γ Δ : Ctx} {d : ℕ} (hf : Δ.focus = Γ.focus + d)
    (hL : Stack.Le (Γ.layers.take (Γ.focus + 1)) Δ.layers) : (Γ.pushN d).Le Δ := by
  have w := Γ.wf
  have w' := Δ.wf
  have hl : (Γ.layers.take (Γ.focus + 1)).length = Γ.focus + 1 := by rw [List.length_take]; omega
  refine ⟨hf.symm, Stack.Le.of_getElem? ?_ fun i ℓ hi => ?_⟩
  · simp only [Ctx.pushN, List.length_append, hl, List.length_replicate]
    omega
  · simp only [Ctx.pushN] at hi
    by_cases hif : i ≤ Γ.focus
    · rw [List.getElem?_append_left (by omega)] at hi
      exact hL.getElem? hi
    · have hi' := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_append, hl, List.length_replicate] at hi'
      rw [List.getElem?_append_right (by omega), hl, List.getElem?_replicate] at hi
      split_ifs at hi
      cases hi
      exact ⟨_, List.getElem?_eq_getElem (by omega), Layer.empty_le _⟩

/-! ## Moving terms -/

mutual
  /-- Moving function applications. -/
  def Func.move {ρ : ℕ → ℕ} {Γ Γ' : Ctx} (h : Γ.Moves ρ Γ') : {n : ℕ} → Func σ Γ n → Func σ Γ' n
    | _, .F f => .F f
    | _, .eval f t => .eval (Func.move h f) (Term.move h t)

  /-- ⭐**Moving terms.** -/
  def Term.move {ρ : ℕ → ℕ} {Γ Γ' : Ctx} (h : Γ.Moves ρ Γ') : {T : VarType} → Term σ Γ T →
      Term σ Γ' T
    | _, .var v hv => .var (v.move ρ) (h.ty hv)
    | _, .func f => .func (Func.move h f)
    | _, .unit => .unit
    | _, .pair t s => .pair (Term.move h t) (Term.move h s)
    | _, .boxtm t => .boxtm (Term.move h.push t)
    | _, .diatm y hy t => .diatm (y.move (upMap ρ Γ.focus)) (hy.imp fun _ hX => h.poss hX)
        (Term.move (h.push.openW y) t)
end

/-- Two variables with the same address. -/
theorem Term.var_congr {Γ : Ctx} {v v' : VarSymb} (e : v = v') (hv : Γ.ty v = some .Var)
    (hv' : Γ.ty v' = some .Var) : (Term.var v hv : Term σ Γ .Var) = .var v' hv' := by
  subst e
  rfl

theorem Ctx.openW_le_of_eq (Γ : Ctx) {y y' : VarSymb} (e : y = y') : (Γ.openW y).Le (Γ.openW y') :=
  e ▸ Ctx.Le.refl _

/-- Two possible objects on the same witness. -/
theorem Term.diatm_congr_wit {Γ : Ctx} {A : VarType} {y y' : VarSymb} (e : y = y')
    (hy : ∃ X, Γ.Poss y X) (hy' : ∃ X, Γ.Poss y' X)
    {t : Term σ (Γ.push.openW y) A} {t' : Term σ (Γ.push.openW y') A}
    (h : Term.mono (Γ.push.openW_le_of_eq e) t = t') :
    Term.diatm y hy t = .diatm y' hy' t' := by
  subst e
  rw [Term.mono_self] at h
  rw [h]

mutual
  theorem Func.move_mono_both {ρ ρ' : ℕ → ℕ} {Γ₁ Γ₂ Δ₁ Δ₂ : Ctx} (hA : Γ₁.Le Γ₂)
      (hB : Δ₁.Le Δ₂) (h₁ : Γ₁.Moves ρ Δ₁) (h₂ : Γ₂.Moves ρ' Δ₂)
      (e : ∀ l, l ≤ Γ₁.focus → ρ l = ρ' l) :
      {n : ℕ} → (f : Func σ Γ₁ n) →
        Func.mono hB (Func.move h₁ f) = Func.move h₂ (Func.mono hA f)
    | _, .F _ => rfl
    | _, .eval f t => by
        simp only [Func.move, Func.mono, Func.move_mono_both hA hB h₁ h₂ e f,
          Term.move_mono_both hA hB h₁ h₂ e t]

  /-- ⭐**Moving commutes with weakening**, and depends on the map up to the focus only. -/
  theorem Term.move_mono_both {ρ ρ' : ℕ → ℕ} {Γ₁ Γ₂ Δ₁ Δ₂ : Ctx} (hA : Γ₁.Le Γ₂)
      (hB : Δ₁.Le Δ₂) (h₁ : Γ₁.Moves ρ Δ₁) (h₂ : Γ₂.Moves ρ' Δ₂)
      (e : ∀ l, l ≤ Γ₁.focus → ρ l = ρ' l) :
      {T : VarType} → (t : Term σ Γ₁ T) →
        Term.mono hB (Term.move h₁ t) = Term.move h₂ (Term.mono hA t)
    | _, .var v hv => by
        simp only [Term.move, Term.mono]
        exact Term.var_congr (v.move_congr fun l hl => e l (by
          rwa [(Ctx.ty_iff.mp hv).1] at hl)) _ _
    | _, .func f => by
        simp only [Term.move, Term.mono, Func.move_mono_both hA hB h₁ h₂ e f]
    | _, .unit => rfl
    | _, .pair t s => by
        simp only [Term.move, Term.mono, Term.move_mono_both hA hB h₁ h₂ e t,
          Term.move_mono_both hA hB h₁ h₂ e s]
    | _, .boxtm t => by
        simp only [Term.move, Term.mono]
        exact congrArg _ (Term.move_mono_both hA.push hB.push h₁.push h₂.push (fun l _ => by
          rw [upMap_congr e, hA.focus]) t)
    | _, .diatm y hy t => by
        have e' : ∀ l, upMap ρ Γ₁.focus l = upMap ρ' Γ₂.focus l := fun l => by
          rw [upMap_congr e, hA.focus]
        have ey : y.move (upMap ρ Γ₁.focus) = y.move (upMap ρ' Γ₂.focus) :=
          y.move_congr fun l _ => e' l
        simp only [Term.move, Term.mono]
        refine Term.diatm_congr_wit ey _ _ ?_
        rw [Term.mono_mono]
        exact Term.move_mono_both (hA.push.openW y) _ (h₁.push.openW y) (h₂.push.openW y)
          (fun l _ => e' l) t
end

mutual
  theorem Func.move_le {Γ Γ' : Ctx} (h : Γ.Moves (fun l => l) Γ') (h' : Γ.Le Γ') :
      {n : ℕ} → (f : Func σ Γ n) → Func.move h f = Func.mono h' f
    | _, .F _ => rfl
    | _, .eval f t => by simp only [Func.move, Func.mono, Func.move_le h h' f, Term.move_le h h' t]

  theorem Term.move_le {Γ Γ' : Ctx} (h : Γ.Moves (fun l => l) Γ') (h' : Γ.Le Γ') :
      {T : VarType} → (t : Term σ Γ T) → Term.move h t = Term.mono h' t
    | _, .var v _ => Term.var_congr v.move_self _ _
    | _, .func f => by simp only [Term.move, Term.mono, Func.move_le h h' f]
    | _, .unit => rfl
    | _, .pair t s => by simp only [Term.move, Term.mono, Term.move_le h h' t, Term.move_le h h' s]
    | _, .boxtm t => by
        simp only [Term.move, Term.mono]
        refine congrArg _ ?_
        have e := upMap_self Γ.focus
        have k : Γ.push.Moves (fun l => l) Γ'.push := .of_le h'.push
        have := Term.move_mono_both (Ctx.Le.refl _) (Ctx.Le.refl _) h.push k (fun l _ => e l) t
        rw [Term.mono_self, Term.mono_self] at this
        rw [this, Term.move_le k h'.push t]
    | _, .diatm y hy t => by
        simp only [Term.move, Term.mono]
        have e := upMap_self Γ.focus
        have ey : y.move (upMap (fun l => l) Γ.focus) = y := y.move_id fun l _ => e l
        have k : (Γ.push.openW y).Moves (fun l => l) (Γ'.push.openW y) := .of_le (h'.push.openW y)
        refine Term.diatm_congr_wit ey _ _ ?_
        rw [Term.move_mono_both (Ctx.Le.refl _) _ (h.push.openW y) k (fun l _ => e l) t,
          Term.mono_self, Term.move_le k (h'.push.openW y) t]
end

/-- ⭐**A map that is the identity up to the focus is weakening.** -/
theorem Term.move_id {ρ : ℕ → ℕ} {Γ Γ' : Ctx} (h : Γ.Moves ρ Γ') (h' : Γ.Le Γ')
    (e : ∀ l, l ≤ Γ.focus → ρ l = l) {T : VarType} (t : Term σ Γ T) :
    Term.move h t = Term.mono h' t := by
  have := Term.move_mono_both (Ctx.Le.refl _) (Ctx.Le.refl _) h (.of_le h') e t
  rw [Term.mono_self, Term.mono_self] at this
  rw [this, Term.move_le (.of_le h') h' t]

/-- The same move, by two maps. -/
theorem Term.move_congr {ρ ρ' : ℕ → ℕ} {Γ Γ' : Ctx} (h : Γ.Moves ρ Γ') (h' : Γ.Moves ρ' Γ')
    (e : ∀ l, l ≤ Γ.focus → ρ l = ρ' l) {T : VarType} (t : Term σ Γ T) :
    Term.move h t = Term.move h' t := by
  have := Term.move_mono_both (Ctx.Le.refl _) (Ctx.Le.refl _) h h' e t
  rwa [Term.mono_self, Term.mono_self] at this

mutual
  theorem Func.move_move {ρ ρ' ρ'' : ℕ → ℕ} {Γ Γ' Γ'' : Ctx} (h : Γ.Moves ρ Γ')
      (h' : Γ'.Moves ρ' Γ'') (h'' : Γ.Moves ρ'' Γ'')
      (e : ∀ l, l ≤ Γ.focus → ρ' (ρ l) = ρ'' l) :
      {n : ℕ} → (f : Func σ Γ n) → Func.move h' (Func.move h f) = Func.move h'' f
    | _, .F _ => rfl
    | _, .eval f t => by
        simp only [Func.move, Func.move_move h h' h'' e f, Term.move_move h h' h'' e t]

  /-- ⭐**Moving twice is moving once.** -/
  theorem Term.move_move {ρ ρ' ρ'' : ℕ → ℕ} {Γ Γ' Γ'' : Ctx} (h : Γ.Moves ρ Γ')
      (h' : Γ'.Moves ρ' Γ'') (h'' : Γ.Moves ρ'' Γ'')
      (e : ∀ l, l ≤ Γ.focus → ρ' (ρ l) = ρ'' l) :
      {T : VarType} → (t : Term σ Γ T) → Term.move h' (Term.move h t) = Term.move h'' t
    | _, .var v hv => by
        simp only [Term.move]
        refine Term.var_congr ((v.move_move h.arr).trans (v.move_congr fun l hl => e l ?_)) _ _
        rwa [(Ctx.ty_iff.mp hv).1] at hl
    | _, .func f => by simp only [Term.move, Func.move_move h h' h'' e f]
    | _, .unit => rfl
    | _, .pair t s => by
        simp only [Term.move, Term.move_move h h' h'' e t, Term.move_move h h' h'' e s]
    | _, .boxtm t => by
        simp only [Term.move]
        exact congrArg _ (Term.move_move h.push h'.push h''.push
          (fun l _ => upMap_upMap h.arr h.focus e l) t)
    | _, .diatm y hy t => by
        simp only [Term.move]
        have e' := upMap_upMap h.arr h.focus e
        have ey : (y.move (upMap ρ Γ.focus)).move (upMap ρ' Γ'.focus) =
            y.move (upMap ρ'' Γ.focus) :=
          (y.move_move (h.arr.up _)).trans (y.move_congr fun l _ => e' l)
        refine Term.diatm_congr_wit ey _ _ ?_
        have k : (Γ'.push.openW (y.move (upMap ρ Γ.focus))).Moves (upMap ρ' Γ'.focus)
            (Γ''.push.openW (y.move (upMap ρ'' Γ.focus))) :=
          (h'.push.openW _).trans_le (Γ''.push.openW_le_of_eq ey)
        rw [Term.move_mono_both (Ctx.Le.refl _) _ (h'.push.openW _) k (fun _ _ => rfl),
          Term.mono_self]
        exact Term.move_move (h.push.openW y) k (h''.push.openW y) (fun l _ => e' l) t
end

/-- ⭐**Two pairs of moves to one place agree** when their maps do. -/
theorem Term.move_comm {ρ₁ ρ₁' ρ₂ ρ₂' : ℕ → ℕ} {Γ Γ₁ Γ₂ Γ' : Ctx} (h₁ : Γ.Moves ρ₁ Γ₁)
    (h₁' : Γ₁.Moves ρ₁' Γ') (h₂ : Γ.Moves ρ₂ Γ₂) (h₂' : Γ₂.Moves ρ₂' Γ')
    (e : ∀ l, l ≤ Γ.focus → ρ₁' (ρ₁ l) = ρ₂' (ρ₂ l)) {T : VarType} (t : Term σ Γ T) :
    Term.move h₁' (Term.move h₁ t) = Term.move h₂' (Term.move h₂ t) := by
  rw [Term.move_move h₁ h₁' (h₂.comp h₂') e, Term.move_move h₂ h₂' (h₂.comp h₂') fun _ _ => rfl]

/-- Weakening after moving is moving. -/
theorem Term.mono_move {ρ : ℕ → ℕ} {Γ Γ' Γ'' : Ctx} (h : Γ.Moves ρ Γ') (h' : Γ'.Le Γ'')
    {T : VarType} (t : Term σ Γ T) :
    Term.mono h' (Term.move h t) = Term.move (h.trans_le h') t := by
  rw [Term.move_mono_both (Ctx.Le.refl _) h' h (h.trans_le h') (fun _ _ => rfl), Term.mono_self]

/-- Moving after weakening is moving. -/
theorem Term.move_mono {ρ : ℕ → ℕ} {Γ₀ Γ Γ' : Ctx} (h₀ : Γ₀.Le Γ) (h : Γ.Moves ρ Γ')
    {T : VarType} (t : Term σ Γ₀ T) :
    Term.move h (Term.mono h₀ t) = Term.move (h.le_trans h₀) t := by
  rw [← Term.move_mono_both h₀ (Ctx.Le.refl _) (h.le_trans h₀) h (fun _ _ => rfl), Term.mono_self]

/-- ⭐**Two ways to move a term to one place agree**: moved and weakened on one side, moved, weakened
    and moved again on the other. -/
theorem Term.move_square {ρ₁ ρ ρ₂ : ℕ → ℕ} {Γ Γ₁ Y Γ₂ X : Ctx} (h₁ : Γ.Moves ρ₁ Γ₁)
    (g₁ : Γ₁.Le Y) (h : Y.Moves ρ X) (h₂ : Γ.Moves ρ₂ Γ₂) (g₂ : Γ₂.Le X)
    (e : ∀ l, l ≤ Γ.focus → ρ (ρ₁ l) = ρ₂ l) {T : VarType} (t : Term σ Γ T) :
    Term.move h (Term.mono g₁ (Term.move h₁ t)) = Term.mono g₂ (Term.move h₂ t) := by
  rw [Term.mono_move, Term.mono_move, Term.move_move (h₁.trans_le g₁) h (h₂.trans_le g₂) e]

/-! ## A formula of a lower layer -/

theorem Ctx.leAt {L L' : Stack} {j k : ℕ} (hj : j < L.length) (hk : k < L'.length) (e : j = k)
    (hL : L.Le L') : Ctx.Le ⟨L, j, hj⟩ ⟨L', k, hk⟩ := ⟨e, hL⟩

/-- ⭐**`⇑ⁿφ`**: a formula of layer `j`, as one of layer `k = j + n`. -/
def WFF.raise {d : ℕ} : (n : ℕ) → {L : Stack} → {j k : ℕ} → (hj : j < L.length) →
    (hk : k < L.length) → j + n = k → WFF σ ⟨L, j, hj⟩ d → WFF σ ⟨L, k, hk⟩ d
  | 0, _, _, _, hj, hk, e, φ => φ.mono (Ctx.leAt hj hk e (Stack.Le.refl _))
  | n + 1, _, _, k, hj, hk, e, φ =>
      .up (by change 0 < k; omega) (WFF.raise n hj (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hk)
        (by omega) φ)

theorem WFF.raise_mono {d : ℕ} : ∀ (n : ℕ) {L L' : Stack} {j k : ℕ} (hj : j < L.length)
    (hk : k < L.length) (hj' : j < L'.length) (hk' : k < L'.length) (e : j + n = k)
    (hle : L.Le L') (φ : WFF σ ⟨L, j, hj⟩ d),
    WFF.mono (Ctx.leAt hk hk' rfl hle) (WFF.raise n hj hk e φ) =
      WFF.raise n hj' hk' e (WFF.mono (Ctx.leAt hj hj' rfl hle) φ)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [WFF.raise, WFF.mono_mono]
  | n + 1, _, _, _, _, hj, _, hj', _, _, hle, φ => by
      simp only [WFF.raise, WFF.mono]
      exact congrArg _ (WFF.raise_mono n hj _ hj' _ _ hle φ)

/-! ## Moving formulas -/

/-- Moving relation applications. -/
def Rel.move {ρ : ℕ → ℕ} {Γ Γ' : Ctx} (h : Γ.Moves ρ Γ') : {n : ℕ} → Rel σ Γ n → Rel σ Γ' n
  | _, .R r => .R r
  | _, .eval S t => .eval (Rel.move h S) (Term.move h t)

/-- ⭐**Moving formulas.** -/
def WFF.move : {Γ : Ctx} → {d : ℕ} → {ρ : ℕ → ℕ} → {Γ' : Ctx} → Γ.Moves ρ Γ' →
    Γ.layers.BndBelow d → WFF σ Γ d → WFF σ Γ' d
  | _, _, _, _, h, _, .atom R => .atom (Rel.move h R)
  | _, _, _, _, h, _, .eq t s => .eq (Term.move h t) (Term.move h s)
  | _, _, _, _, _, _, .top => .top
  | _, _, _, _, _, _, .bot => .bot
  | _, _, _, _, h, hs, .and φ ψ => .and (WFF.move h hs φ) (WFF.move h hs ψ)
  | _, _, _, _, h, hs, .or φ ψ => .or (WFF.move h hs φ) (WFF.move h hs ψ)
  | _, _, _, _, h, hs, .imp φ ψ => .imp (WFF.move h hs φ) (WFF.move h hs ψ)
  | _, _, _, _, h, hs, .all T φ => .all T (WFF.move (h.bind hs T) (hs.bindAt _ T) φ)
  | _, _, _, _, h, hs, .ex T φ => .ex T (WFF.move (h.bind hs T) (hs.bindAt _ T) φ)
  | _, _, _, _, h, hs, .box φ => .box (WFF.move h.push (hs.push _) φ)
  | _, _, ρ, _, h, hs, .optx y hy φ =>
      .optx (y.move ρ) (hy.imp fun _ hX => h.witF hX) (WFF.move (h.openW y) (hs.openAt _ _) φ)
  | Γ, _, ρ, Γ', h, hs, .up _ φ =>
      WFF.raise (Γ'.focus - ρ (Γ.focus - 1)) h.below_lt Γ'.wf
        (Nat.add_sub_of_le (h.focus ▸ h.arr.le (Nat.sub_le _ _))) (WFF.move h.down hs φ)

theorem Rel.move_mono_both {ρ ρ' : ℕ → ℕ} {Γ₁ Γ₂ Δ₁ Δ₂ : Ctx} (hA : Γ₁.Le Γ₂)
    (hB : Δ₁.Le Δ₂) (h₁ : Γ₁.Moves ρ Δ₁) (h₂ : Γ₂.Moves ρ' Δ₂)
    (e : ∀ l, l ≤ Γ₁.focus → ρ l = ρ' l) :
    {n : ℕ} → (S : Rel σ Γ₁ n) → Rel.mono hB (Rel.move h₁ S) = Rel.move h₂ (Rel.mono hA S)
  | _, .R _ => rfl
  | _, .eval S t => by
      simp only [Rel.move, Rel.mono, Rel.move_mono_both hA hB h₁ h₂ e S,
        Term.move_mono_both hA hB h₁ h₂ e t]

theorem Rel.move_id {ρ : ℕ → ℕ} {Γ Γ' : Ctx} (h : Γ.Moves ρ Γ') (h' : Γ.Le Γ')
    (e : ∀ l, l ≤ Γ.focus → ρ l = l) :
    {n : ℕ} → (S : Rel σ Γ n) → Rel.move h S = Rel.mono h' S
  | _, .R _ => rfl
  | _, .eval S t => by
      simp only [Rel.move, Rel.mono, Rel.move_id h h' e S, Term.move_id h h' e t]

theorem WFF.optx_congr {Γ : Ctx} {d : ℕ} {y y' : VarSymb} (e : y = y')
    (hy : ∃ X, Γ.wit y = some X) (hy' : ∃ X, Γ.wit y' = some X)
    {φ : WFF σ (Γ.openW y) d} {φ' : WFF σ (Γ.openW y') d}
    (h : WFF.mono (Γ.openW_le_of_eq e) φ = φ') : WFF.optx y hy φ = .optx y' hy' φ' := by
  subst e
  rw [WFF.mono_self] at h
  rw [h]

/-- `⇑ⁿ` depends on its layers up to equality. -/
theorem WFF.raise_congr {d : ℕ} {n n' : ℕ} {L : Stack} {j j' k k' : ℕ} {hj : j < L.length}
    {hk : k < L.length} {hj' : j' < L.length} {hk' : k' < L.length} {e : j + n = k}
    {e' : j' + n' = k'} (ej : j = j') (ek : k = k') {φ : WFF σ ⟨L, j, hj⟩ d}
    {φ' : WFF σ ⟨L, j', hj'⟩ d}
    (h : WFF.mono (Ctx.leAt hj hj' ej (Stack.Le.refl _)) φ = φ') :
    WFF.mono (Ctx.leAt hk hk' ek (Stack.Le.refl _)) (WFF.raise n hj hk e φ) =
      WFF.raise n' hj' hk' e' φ' := by
  subst ej ek
  obtain rfl : n = n' := by omega
  rw [WFF.mono_self] at h ⊢
  rw [h]

/-- ⭐**Moving a formula commutes with weakening**, and depends on the map up to the focus only. -/
theorem WFF.move_mono_both {Γ₁ : Ctx} {d : ℕ} (φ : WFF σ Γ₁ d) :
    ∀ {ρ ρ' : ℕ → ℕ} {Γ₂ Δ₁ Δ₂ : Ctx} (hA : Γ₁.Le Γ₂) (hB : Δ₁.Le Δ₂) (h₁ : Γ₁.Moves ρ Δ₁)
      (h₂ : Γ₂.Moves ρ' Δ₂) (hs₁ : Γ₁.layers.BndBelow d) (hs₂ : Γ₂.layers.BndBelow d)
      (_ : ∀ l, l ≤ Γ₁.focus → ρ l = ρ' l),
      WFF.mono hB (WFF.move h₁ hs₁ φ) = WFF.move h₂ hs₂ (WFF.mono hA φ) := by
  induction φ with
  | atom S =>
      intro ρ ρ' Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ hs₁ hs₂ e
      simp only [WFF.move, WFF.mono]
      rw [Rel.move_mono_both hA hB h₁ h₂ e]
  | eq s t =>
      intro ρ ρ' Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ hs₁ hs₂ e
      simp only [WFF.move, WFF.mono]
      rw [Term.move_mono_both hA hB h₁ h₂ e, Term.move_mono_both hA hB h₁ h₂ e]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ ih₁ ih₂ =>
      intro ρ ρ' Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ hs₁ hs₂ e
      simp only [WFF.move, WFF.mono]
      rw [ih₁ hA hB h₁ h₂ hs₁ hs₂ e, ih₂ hA hB h₁ h₂ hs₁ hs₂ e]
  | or φ ψ ih₁ ih₂ =>
      intro ρ ρ' Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ hs₁ hs₂ e
      simp only [WFF.move, WFF.mono]
      rw [ih₁ hA hB h₁ h₂ hs₁ hs₂ e, ih₂ hA hB h₁ h₂ hs₁ hs₂ e]
  | imp φ ψ ih₁ ih₂ =>
      intro ρ ρ' Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ hs₁ hs₂ e
      simp only [WFF.move, WFF.mono]
      rw [ih₁ hA hB h₁ h₂ hs₁ hs₂ e, ih₂ hA hB h₁ h₂ hs₁ hs₂ e]
  | all T φ ih =>
      intro ρ ρ' Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ hs₁ hs₂ e
      simp only [WFF.move, WFF.mono]
      exact congrArg _ (ih (hA.bind _ T) (hB.bind _ T) _ _ _ _ e)
  | ex T φ ih =>
      intro ρ ρ' Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ hs₁ hs₂ e
      simp only [WFF.move, WFF.mono]
      exact congrArg _ (ih (hA.bind _ T) (hB.bind _ T) _ _ _ _ e)
  | box φ ih =>
      intro ρ ρ' Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ hs₁ hs₂ e
      simp only [WFF.move, WFF.mono]
      exact congrArg _ (ih hA.push hB.push _ _ _ _ fun l _ => by rw [upMap_congr e, hA.focus])
  | optx y hy φ ih =>
      intro ρ ρ' Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ hs₁ hs₂ e
      simp only [WFF.move, WFF.mono]
      have ey : y.move ρ = y.move ρ' := y.move_congr fun l hl => e l (by
        obtain ⟨X, hX⟩ := hy
        rwa [(Ctx.wit_iff.mp hX).1] at hl)
      refine WFF.optx_congr ey _ _ ?_
      rw [WFF.mono_mono]
      exact ih (hA.openW y) _ _ _ _ _ e
  | @up Γ₁ d hh φ ih =>
      intro ρ ρ' Γ₂ Δ₁ Δ₂ hA hB h₁ h₂ hs₁ hs₂ e
      simp only [WFF.move, WFF.mono]
      have ej : ρ (Γ₁.focus - 1) = ρ' (Γ₂.focus - 1) := by
        rw [e _ (Nat.sub_le _ _), hA.focus]
      have hl := h₁.below_lt
      have hl' : ρ (Γ₁.focus - 1) < Δ₂.layers.length := Nat.lt_of_lt_of_le hl hB.layers.length
      have hk : Δ₁.focus < Δ₂.layers.length := Nat.lt_of_lt_of_le Δ₁.wf hB.layers.length
      have m := WFF.raise_mono (Δ₁.focus - ρ (Γ₁.focus - 1)) hl Δ₁.wf hl' hk
        (Nat.add_sub_of_le (h₁.focus ▸ h₁.arr.le (Nat.sub_le _ _))) hB.layers
        (WFF.move h₁.down hs₁ φ)
      rw [← WFF.mono_mono _ (Ctx.leAt Δ₁.wf hk rfl hB.layers)
        (Ctx.leAt hk Δ₂.wf hB.focus (Stack.Le.refl _))]
      refine (congrArg _ m).trans (WFF.raise_congr ej hB.focus ?_)
      rw [WFF.mono_mono]
      exact ih hA.down _ _ _ _ _ fun l hl => e l (hl.trans (Nat.sub_le _ _))

/-- Weakening after moving is moving. -/
theorem WFF.mono_move {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) {ρ : ℕ → ℕ} {Γ' Γ'' : Ctx}
    (h : Γ.Moves ρ Γ') (h' : Γ'.Le Γ'') (hs : Γ.layers.BndBelow d) :
    WFF.mono h' (WFF.move h hs φ) = WFF.move (h.trans_le h') hs φ := by
  rw [WFF.move_mono_both φ (Ctx.Le.refl _) h' h (h.trans_le h') hs hs (fun _ _ => rfl),
    WFF.mono_self]

/-- Moving after weakening is moving. -/
theorem WFF.move_mono {Γ₀ : Ctx} {d : ℕ} (φ : WFF σ Γ₀ d) {ρ : ℕ → ℕ} {Γ Γ' : Ctx}
    (h₀ : Γ₀.Le Γ) (h : Γ.Moves ρ Γ') (hs₀ : Γ₀.layers.BndBelow d) (hs : Γ.layers.BndBelow d) :
    WFF.move h hs (WFF.mono h₀ φ) = WFF.move (h.le_trans h₀) hs₀ φ := by
  rw [← WFF.move_mono_both φ h₀ (Ctx.Le.refl _) (h.le_trans h₀) h hs₀ hs (fun _ _ => rfl),
    WFF.mono_self]

/-- ⭐**A map that is the identity up to the focus is weakening.** -/
theorem WFF.move_id {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) : ∀ {ρ : ℕ → ℕ} {Γ' : Ctx}
    (h : Γ.Moves ρ Γ') (h' : Γ.Le Γ') (hs : Γ.layers.BndBelow d)
    (_ : ∀ l, l ≤ Γ.focus → ρ l = l), WFF.move h hs φ = WFF.mono h' φ := by
  induction φ with
  | atom S =>
      intro ρ Γ' h h' hs e
      simp only [WFF.move, WFF.mono]
      rw [Rel.move_id h h' e]
  | eq s t =>
      intro ρ Γ' h h' hs e
      simp only [WFF.move, WFF.mono]
      rw [Term.move_id h h' e, Term.move_id h h' e]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ ih₁ ih₂ =>
      intro ρ Γ' h h' hs e
      simp only [WFF.move, WFF.mono]
      rw [ih₁ h h' hs e, ih₂ h h' hs e]
  | or φ ψ ih₁ ih₂ =>
      intro ρ Γ' h h' hs e
      simp only [WFF.move, WFF.mono]
      rw [ih₁ h h' hs e, ih₂ h h' hs e]
  | imp φ ψ ih₁ ih₂ =>
      intro ρ Γ' h h' hs e
      simp only [WFF.move, WFF.mono]
      rw [ih₁ h h' hs e, ih₂ h h' hs e]
  | all T φ ih =>
      intro ρ Γ' h h' hs e
      simp only [WFF.move, WFF.mono]
      exact congrArg _ (ih _ _ _ e)
  | ex T φ ih =>
      intro ρ Γ' h h' hs e
      simp only [WFF.move, WFF.mono]
      exact congrArg _ (ih _ _ _ e)
  | box φ ih =>
      intro ρ Γ' h h' hs e
      simp only [WFF.move, WFF.mono]
      exact congrArg _ (ih _ _ _ fun l _ => (upMap_congr e l).trans (upMap_self _ l))
  | optx y hy φ ih =>
      intro ρ Γ' h h' hs e
      simp only [WFF.move, WFF.mono]
      have ey : y.move ρ = y := y.move_id fun l hl => e l (by
        obtain ⟨X, hX⟩ := hy
        rwa [(Ctx.wit_iff.mp hX).1] at hl)
      refine WFF.optx_congr ey _ _ ?_
      rw [ih (h.openW y) ((h'.openW y).trans (Γ'.openW_le_of_eq ey.symm)) _ e, WFF.mono_mono]
  | @up Γ d hh φ ih =>
      intro ρ Γ' h h' hs e
      simp only [WFF.move, WFF.mono]
      have ej : ρ (Γ.focus - 1) = Γ'.focus - 1 := by
        rw [e _ (Nat.sub_le _ _), h'.focus]
      have hp : 0 < Γ'.focus := h'.focus ▸ hh
      have hj : Γ'.focus - 1 < Γ'.layers.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) Γ'.wf
      have m := WFF.raise_congr (n := Γ'.focus - ρ (Γ.focus - 1)) (n' := 1) (hj := h.below_lt)
        (hk := Γ'.wf) (hj' := hj) (hk' := Γ'.wf)
        (e := Nat.add_sub_of_le (h.focus ▸ h.arr.le (Nat.sub_le _ _))) (e' := by omega) ej rfl
        (φ := WFF.move h.down hs φ) rfl
      rw [WFF.mono_self] at m
      rw [m]
      simp only [WFF.raise, WFF.mono_mono]
      refine congrArg _ ?_
      have k : Γ.down.Le ⟨Γ'.layers, ρ (Γ.focus - 1), h.below_lt⟩ :=
        ⟨(e _ (Nat.sub_le _ _)).symm, h'.layers⟩
      rw [ih h.down k hs fun l hl => e l (hl.trans (Nat.sub_le _ _)), WFF.mono_mono]

end V13
