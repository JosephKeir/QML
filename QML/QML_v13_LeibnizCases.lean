import QML.QML_v13_LeibnizCong

/-!
# QML v13 — Leibniz: the induction's statement and its plain cases

Spec §5.11.  `LeibAt`: two related substitutions (`SubstRel`) send a formula to formulas that imply
each other, both ways, at every target, given a proof of each fact they rest on (`Supply`).  Here:
* related substitutions under each former (`SubstRel.push`, `extend`, `openAt`);
* `diaFact`: a possible object's `≡`, read along an arrow;
* the cases of atoms and `=` (congruence), the connectives, and `∀`, `∃` (the binder equation, the
  slot sent to the fresh root on both sides);
* ⭐`□`: its body lives on the layers up to the focus, whatever the system, so the implication is
  proved there, from the facts recorded on those layers, and brought back (`Proof.localise`).

The cases `◇⁰` and `⇑`, the recursion and Leibniz itself are in `QML_v13_Leibniz`.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Contexts and hypotheses -/

theorem Ctx.Wf.push {Δ : Ctx} (hw : Δ.Wf) : Δ.push.Wf :=
  ⟨hw.1.push _, hw.2.push Δ.wf⟩

theorem Ctx.Wf.openW {Δ : Ctx} (hw : Δ.Wf) {z : VarSymb} (hz : ∃ X, Δ.wit z = some X) :
    (Δ.openW z).Wf :=
  ⟨hw.1.openAt _ _, hz.elim fun _ h => hw.2.openAt (Ctx.wit_iff.mp h).2⟩

theorem Ctx.top_trunc (Δ : Ctx) : Δ.trunc.focus + 1 = Δ.trunc.layers.length := by
  have := Δ.wf
  change Δ.focus + 1 = (Δ.layers.take (Δ.focus + 1)).length
  rw [List.length_take]; omega

theorem Stack.leTo_take {L : Stack} {j k : ℕ} (h : j < k) : Stack.LeTo L (L.take k) j := by
  unfold Stack.LeTo
  rw [List.take_take, Nat.min_eq_left (by omega)]
  exact Stack.Le.refl _

theorem HypsIn.mono {E : List (Hyp σ)} {L L' : Stack} (h : HypsIn E L) (hle : L.Le L') :
    HypsIn E L' :=
  fun x hx => (h x hx).trans hle

theorem HypsIn.cons {E : List (Hyp σ)} {L : Stack} (h : HypsIn E L) {x : Hyp σ}
    (hx : x.1.layers.Le L) : HypsIn (x :: E) L := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact h y hy

/-! ## Supplies -/

namespace Supply

variable {E H : List (Hyp σ)} {L : Stack}

/-- The proofs, in a larger stack. -/
def mono (S : Supply E L H) {L' : Stack} (hle : L.Le L') (hE : HypsIn E L) (hin : HypsIn H L) :
    Supply E L' H := fun i x hi hx' =>
  have hx := hE x (List.mem_of_getElem? hi)
  Proof.cast (WFF.mono_mono x.2 (x.le_grow hx)
      (Ctx.leAt (Nat.lt_of_lt_of_le x.1.wf hx.length) (Nat.lt_of_lt_of_le x.1.wf hx'.length) rfl
        hle))
    (Proof.weakTo _ hin (S i x hi hx))

/-- The proofs, under more hypotheses. -/
def sub (S : Supply E L H) {H' : List (Hyp σ)} (hs : ∀ x ∈ H, x ∈ H') : Supply E L H' :=
  fun i x hi hx => Proof.addHyps (S i x hi hx) hs

/-- One more fact, with its proof. -/
def cons (S : Supply E L H) (x : Hyp σ)
    (p : (hx : x.1.layers.Le L) →
      Proof σ ⟨L, x.1.focus, Nat.lt_of_lt_of_le x.1.wf hx.length⟩ H (x.grow hx)) :
    Supply (x :: E) L H
  | 0, _, hi, hx => by
      cases hi
      exact p hx
  | i + 1, y, hi, hx => S i y hi hx

end Supply

/-- A fact as it is under `□`: kept if it lives on the layers up to the focus, else forgotten. -/
def Hyp.keep (Δ : Ctx) (x : Hyp σ) : Hyp σ :=
  if x.1.layers.length ≤ Δ.focus + 1 then x else ⟨Δ.trunc, .top⟩

theorem HypsIn.keep {E : List (Hyp σ)} {Δ : Ctx} (h : HypsIn E Δ.layers) :
    HypsBelow (E.map (Hyp.keep Δ)) Δ.trunc := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  unfold Hyp.keep
  split
  · rename_i hl
    refine ⟨?_, Nat.le_of_lt_succ (Nat.lt_of_lt_of_le y.1.wf hl)⟩
    have := (h y hy).take (Δ.focus + 1)
    rwa [List.take_of_length_le hl] at this
  · exact ⟨Stack.Le.refl _, Nat.le_refl _⟩

theorem Hyp.keep_get {E : List (Hyp σ)} {Δ : Ctx} {i : ℕ} {x : Hyp σ} (hi : E[i]? = some x)
    (hl : x.1.layers.length ≤ Δ.focus + 1) : (E.map (Hyp.keep Δ))[i]? = some x := by
  rw [List.getElem?_map, hi]
  exact congrArg some (if_pos hl)

/-- The kept facts' proofs. -/
def Supply.keep {E H : List (Hyp σ)} {L : Stack} (S : Supply E L H) (Δ : Ctx) :
    Supply (E.map (Hyp.keep Δ)) L H := fun i x hi hx => by
  cases hy : E[i]? with
  | none =>
      rw [List.getElem?_map, hy] at hi
      exact False.elim (by cases hi)
  | some y =>
      rw [List.getElem?_map, hy] at hi
      have e : Hyp.keep Δ y = x := Option.some.inj hi
      exact if hl : y.1.layers.length ≤ Δ.focus + 1 then by
        have e' : Hyp.keep Δ y = y := if_pos hl
        rw [e'] at e
        subst e
        exact S i y hy hx
      else by
        have e' : Hyp.keep Δ y = ⟨Δ.trunc, .top⟩ := if_neg hl
        rw [e'] at e
        subst e
        exact .top_intro

/-! ## Related substitutions under the formers -/

theorem Stack.wit_eq_of_le {L L₂ : Stack} (hle : L.Le L₂) {y : VarSymb} {X X' : VarType}
    (h : L.wit y = some X') (h₂ : L₂.wit y = some X) : L.wit y = some X := by
  have := hle.wit y h
  rw [h₂] at this
  cases this
  exact h

namespace SubstRel

variable {E : List (Hyp σ)} {L' : Stack} {θ₁ θ₂ : Subst σ} {L : Stack}

/-- Into `□`: both stacks truncated at the focus, a fresh layer on top. -/
def push (R : SubstRel E L' θ₁ θ₂ L) (hθ₁ : θ₁.Ok L L') {f : ℕ} (hf : f < L.length)
    (hf' : f < L'.length) {E₂ : List (Hyp σ)}
    (hE : ∀ (i : ℕ) (x : Hyp σ), E[i]? = some x → x.1.layers.length ≤ f + 1 →
      E₂[i]? = some x) :
    SubstRel E₂ (L'.take (f + 1) ++ [Layer.empty]) θ₁ θ₂ (L.take (f + 1) ++ [Layer.empty]) where
  decl r U hd :=
    have hl := (Stack.decl_push hf hd).1
    (R.decl r U (Stack.decl_push hf hd).2).move (Stack.leTo_push hl hf') id
      fun i x hi hx => hE i x hi (by omega)
  wroot r X hw := R.wroot r X (Stack.wit_root_push hf hw).2
  opened y X ho hw :=
    have h := Stack.isOpened_push hf ho
    (R.opened y X h.2 (by
      obtain ⟨X', hX', -⟩ := hθ₁.opened y h.2
      have h2 := (Stack.Le.of_prefix (List.prefix_append (L.take (f + 1)) [Layer.empty])).wit y
        (Stack.wit_take hX' h.1)
      rw [hw] at h2
      cases h2
      exact hX')).move (Stack.leTo_push (by omega) hf') id
      fun i x hi hx => hE i x hi (by have := h.1; omega)

/-- Under a binder at the focus, the slot sent to the same entry on both sides. -/
def extend (R : SubstRel E L' θ₁ θ₂ L) (hθ₁ : θ₁.Ok L L') {d : ℕ} (hs : L.BndBelow d)
    {L'' : Stack} (hle : L'.Le L'') (f : ℕ) (T : VarType) (e : SubE σ) :
    SubstRel E L'' (θ₁.extend f d e) (θ₂.extend f d e) (L.bindAt f d T) where
  decl r U hd :=
    if hr : r = ⟨f, .bnd d⟩ then
      .refl (by simp only [Subst.extend, hr, if_true])
    else by
      rw [Stack.decl_bindAt_ne hr] at hd
      simp only [Subst.extend, if_neg hr]
      exact (R.decl r U hd).move (hle.leTo _) id fun _ _ h _ => h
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
    exact (R.opened y X ho hw').move (hle.leTo _) id fun _ _ h _ => h

/-- Into `◇⁰_y`: the source opens `y`, whose fact is given; the target and the hypotheses grow. -/
def openAt (R : SubstRel E L' θ₁ θ₂ L) (hθ₁ : θ₁.Ok L L') {L'' : Stack} (hle : L'.Le L'')
    {E₂ : List (Hyp σ)} (g : ℕ → ℕ)
    (hE : ∀ i x, E[i]? = some x → E₂[g i]? = some x) {f : ℕ} {y : VarSymb} (hyl : y.layer = f)
    {X : VarType} (hy : L.wit y = some X) (F : EntRel E₂ L'' f X (θ₁.at y) (θ₂.at y)) :
    SubstRel E₂ L'' θ₁ θ₂ (L.openAt f y) where
  decl r U hd :=
    (R.decl r U (by rwa [Stack.decl_openAt] at hd)).move (hle.leTo _) g fun i x h _ => hE i x h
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
      have e : y'.layer = f := hyl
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
      exact (R.opened y' X' ho' hw').move (hle.leTo _) g fun i x h _ => hE i x h

end SubstRel

/-! ## Derived rules -/

/-- `◇⁰_y` where `y` is already opened: its body, by `◇⁰`-elimination. -/
def Proof.optx_out {Γ : Ctx} {H : List (Hyp σ)} {y : VarSymb}
    {hy : ∃ X, Γ.wit y = some X} (ho : Γ.layers.isOpened Γ.focus y = true)
    {φ : WFF σ (Γ.openW y) 0} (p : Proof σ Γ H (.optx y hy φ)) :
    Proof σ Γ H (φ.mono (Ctx.openW_le ho)) :=
  Proof.optx_elim p (Proof.cast (by rw [WFF.mono_mono, WFF.mono_self])
    (Proof.hyp List.mem_cons_self))

/-- ⭐A weakened `◇⁰_z` where `z` is already opened: its body. -/
def Proof.optxOut {Δ Δ' : Ctx} {H : List (Hyp σ)} (h : Δ.Le Δ') {z : VarSymb}
    {hz : ∃ X, Δ.wit z = some X} (ho : Δ'.layers.isOpened Δ'.focus z = true)
    (h' : (Δ.openW z).Le Δ') {φ : WFF σ (Δ.openW z) 0}
    (p : Proof σ Δ' H (WFF.mono h (.optx z hz φ))) : Proof σ Δ' H (WFF.mono h' φ) :=
  Proof.cast (WFF.mono_mono φ (h.openW z) (Ctx.openW_le ho)) (Proof.optx_out ho p)

/-- ⭐A weakened `◇⁰_z` where `z` is already opened, from its body. -/
def Proof.optxIn {Δ Δ' : Ctx} {H : List (Hyp σ)} (h : Δ.Le Δ') {z : VarSymb}
    (hz : ∃ X, Δ.wit z = some X) (ho : Δ'.layers.isOpened Δ'.focus z = true)
    (h' : (Δ.openW z).Le Δ') {φ : WFF σ (Δ.openW z) 0} (p : Proof σ Δ' H (WFF.mono h' φ)) :
    Proof σ Δ' H (WFF.mono h (.optx z hz φ)) :=
  Proof.optx_intro (hz.imp fun _ hX => h.witF hX) ho
    (Proof.cast (WFF.mono_mono φ (h.openW z) (Ctx.openW_le ho)).symm p)

/-- A hypothesis list grown at its head. -/
def Proof.lift {Γ : Ctx} {H : List (Hyp σ)} {x : Hyp σ} {φ : WFF σ Γ 0}
    (p : Proof σ Γ H φ) : Proof σ Γ (x :: H) φ :=
  Proof.addHyps p fun _ h => List.mem_cons_of_mem _ h

/-! ## `◇`'s fact, along an arrow -/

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

/-- A witness entry is an address or a body on its witness. -/
theorem SubE.wit_shape {e : SubE σ} (hw : e.isWit = true) :
    e = .ren e.wIdx ∨ ∃ Δ₀ U b, e = .body e.wIdx Δ₀ U b := by
  cases e with
  | ren z => exact Or.inl rfl
  | body z Δ₀ U b => exact Or.inr ⟨Δ₀, U, b, rfl⟩
  | tm _ _ _ => cases hw
  | hide => cases hw
  | absent => cases hw

/-- The witness of a possible-object entry's content is one of the layer above. -/
theorem SubE.Fits.dw_wit {e : SubE σ} {Γ : Ctx} {A : VarType}
    (h : e.Fits Γ.layers Γ.focus (.VTypeDia A)) : ∃ Z, Γ.push.wit (e.dw 1) = some Z := by
  have h' : e.Fits Γ.push.layers Γ.focus (.VTypeDia A) :=
    h.mono (Stack.leTo_push le_rfl Γ.wf)
  have := (h'.proj_dia ModalSys.arr_one Γ.push.wf).wit_wIdx (h'.isWit_dia ModalSys.arr_one)
  exact this.2.imp fun _ hZ => Ctx.wit_iff.mpr ⟨this.1, hZ⟩

/-- The same witness, for an entry known up to equality. -/
theorem SubE.toTerm_diatm {Δ₀ Δ : Ctx} {A : VarType} (y : VarSymb)
    (hy : ∃ X, Δ₀.push.wit y = some X) (a : Term σ (Δ₀.push.openW y) A) (hle : Δ₀.Le Δ)
    {e : SubE σ} (he : e = SubE.projTm Δ₀ _ (.diatm y hy a) (.dia 1))
    (hy' : ∃ X, Δ.push.wit e.wIdx = some X)
    (h' : e.Fits (Δ.push.openW e.wIdx).layers (Δ.push.openW e.wIdx).focus A) :
    Term.mono hle (.diatm y hy a) = .diatm e.wIdx hy' (e.toTerm (Δ.push.openW e.wIdx) A h') := by
  rw [SubE.proj_diatm y hy a ModalSys.arr_one] at he
  subst he
  have ey : y = y.move (dropMap Δ₀.focus 1) := (y.move_id fun l _ => dropMap_one _ l).symm
  obtain ⟨_, hA, _⟩ := id h'
  rw [SubE.toTerm_body _ _ hA.le]
  simp only [Term.mono]
  refine Term.diatm_congr_wit ey _ _ ?_
  rw [Term.mono_mono, Term.mono_move]
  exact (Term.move_id _ _ (fun l _ => dropMap_one _ l) a).symm

/-- A possible-object entry's term is `diatm` of its content's term. -/
theorem SubE.toTerm_dia {Δ : Ctx} {A : VarType} :
    ∀ (e : SubE σ) (h : e.Fits Δ.layers Δ.focus (.VTypeDia A))
      (hy : ∃ X, Δ.push.wit (e.dw 1) = some X)
      (h' : (e.proj (.dia 1)).Fits (Δ.push.openW (e.dw 1)).layers
        (Δ.push.openW (e.dw 1)).focus A),
      e.toTerm Δ _ h = .diatm (e.dw 1) hy ((e.proj (.dia 1)).toTerm (Δ.push.openW (e.dw 1)) A h')
  | .ren _, _, _, _ => rfl
  | .tm Δ₀ _ t, ⟨rfl, hA⟩, hy', h' => by
      cases t with
      | diatm y hy a => exact SubE.toTerm_diatm y hy a hA.le rfl hy' h'
  | .body z Δ₀ _ t, ⟨rfl, hA, _⟩, hy', h' => by
      cases t with
      | diatm y hy a => exact SubE.toTerm_diatm y hy a hA.le rfl hy' h'
  | .hide, h, _, _ => h.elim
  | .absent, h, _, _ => h.elim

/-- ⭐**A `◇` entry's content one layer up, moved, is its content along the arrow**: its witness. -/
theorem SubE.move_dw {Γ : Ctx} {A : VarType} {d : ℕ} (hd : ModalSys.arr d = true) :
    ∀ (e : SubE σ) (_ : e.Fits Γ.layers Γ.focus (.VTypeDia A)),
      (e.dw 1).move (dropMap Γ.focus d) = e.dw d
  | .ren w, m => SubE.move_step_one (fun _ _ => rfl) m.1 .dia fun _ => rfl
  | .tm Δ₀ _ t, ⟨rfl, hA⟩ => by
      cases t with
      | diatm y hy a =>
          change (SubE.projTm Δ₀ _ (Term.diatm y hy a) (.dia 1)).wIdx.move _ =
            (SubE.projTm Δ₀ _ (Term.diatm y hy a) (.dia d)).wIdx
          rw [SubE.proj_diatm y hy a ModalSys.arr_one, SubE.proj_diatm y hy a hd]
          exact (y.move_move (ArrMap.drop _ ModalSys.arr_one)).trans
            (y.move_congr fun l _ => by rw [dropMap_one, hA.1])
  | .body z Δ₀ _ t, ⟨rfl, hA, _⟩ => by
      cases t with
      | diatm y hy a =>
          change (SubE.projTm Δ₀ _ (Term.diatm y hy a) (.dia 1)).wIdx.move _ =
            (SubE.projTm Δ₀ _ (Term.diatm y hy a) (.dia d)).wIdx
          rw [SubE.proj_diatm y hy a ModalSys.arr_one, SubE.proj_diatm y hy a hd]
          exact (y.move_move (ArrMap.drop _ ModalSys.arr_one)).trans
            (y.move_congr fun l _ => by rw [dropMap_one, hA.1])
  | .hide, h => h.elim
  | .absent, h => h.elim

theorem SubE.move_toTerm_diatm {Γ X Δ₀ : Ctx} {A : VarType} {d : ℕ} (hd : ModalSys.arr d = true)
    (hf : Δ₀.focus = Γ.focus) (y : VarSymb) (hy : ∃ X, Δ₀.push.wit y = some X)
    (a : Term σ (Δ₀.push.openW y) A) {e₁ e₂ : SubE σ}
    (h₁ : e₁ = SubE.projTm Δ₀ _ (.diatm y hy a) (.dia 1))
    (h₂ : e₂ = SubE.projTm Δ₀ _ (.diatm y hy a) (.dia d))
    (hX : (Γ.push.openW e₁.wIdx).Moves (dropMap Γ.focus d) X)
    (q : e₁.Fits (Γ.push.openW e₁.wIdx).layers (Γ.push.openW e₁.wIdx).focus A)
    (k : e₂.Fits X.layers X.focus A) : Term.move hX (e₁.toTerm _ A q) = e₂.toTerm X A k := by
  rw [SubE.proj_diatm y hy a ModalSys.arr_one] at h₁
  rw [SubE.proj_diatm y hy a hd] at h₂
  subst h₁ h₂
  obtain ⟨_, hA₁, _⟩ := id q
  obtain ⟨_, hA₂, _⟩ := id k
  rw [SubE.toTerm_body _ _ hA₁.le, SubE.toTerm_body _ _ hA₂.le]
  exact Term.move_square _ _ _ _ _ (fun l _ => by rw [dropMap_one, hf]) a

/-- ⭐**A `◇` entry's content one layer up, moved, is its content along the arrow**: its term. -/
theorem SubE.move_toTerm_dia {Γ X : Ctx} {A : VarType} {d : ℕ} (hd : ModalSys.arr d = true) :
    ∀ (e : SubE σ) (hX : (Γ.push.openW (e.dw 1)).Moves (dropMap Γ.focus d) X)
      (_ : e.Fits Γ.layers Γ.focus (.VTypeDia A))
      (q : (e.proj (.dia 1)).Fits (Γ.push.openW (e.dw 1)).layers (Γ.push.openW (e.dw 1)).focus A)
      (k : (e.proj (.dia d)).Fits X.layers X.focus A),
      Term.move hX ((e.proj (.dia 1)).toTerm (Γ.push.openW (e.dw 1)) A q) =
        (e.proj (.dia d)).toTerm X A k
  | .ren w, hX, m, _, _ => (Term.move_eta A hX _ _).trans
      (Term.eta_congr A (SubE.move_step_one (fun _ _ => rfl) m.1 .dia fun _ => rfl) _ _)
  | .tm Δ₀ _ t, hX, ⟨rfl, hA⟩, q, k => by
      cases t with
      | diatm y hy a => exact SubE.move_toTerm_diatm hd hA.1 y hy a rfl rfl hX q k
  | .body z Δ₀ _ t, hX, ⟨rfl, hA, _⟩, q, k => by
      cases t with
      | diatm y hy a => exact SubE.move_toTerm_diatm hd hA.1 y hy a rfl rfl hX q k
  | .hide, _, h, _, _ => h.elim
  | .absent, _, h, _, _ => h.elim

/-- The two witnesses opened, at the layer above. -/
abbrev Ctx.open₂ (Δ : Ctx) (z₁ z₂ : VarSymb) : Ctx := (Δ.openW z₁).openW z₂

theorem Ctx.le_open₂ (Δ : Ctx) (z₁ z₂ : VarSymb) : Δ.Le (Δ.open₂ z₁ z₂) :=
  (Δ.le_openW z₁).trans ((Δ.openW z₁).le_openW z₂)

theorem Ctx.le_open₂' (Δ : Ctx) (z₁ z₂ : VarSymb) : (Δ.openW z₂).Le (Δ.open₂ z₁ z₂) :=
  (Δ.le_openW z₁).openW z₂

/-- ⭐**`◇`'s fact, read along an arrow**: if either content is present, both are, and `≡`. -/
def diaFact {H : List (Hyp σ)} {Δ : Ctx} {j d : ℕ} {A : VarType} {e₁ e₂ : SubE σ}
    (F : EqFact H Δ.layers j (.VTypeDia A) e₁ e₂) (m₁ : e₁.Fits Δ.layers j (.VTypeDia A))
    (m₂ : e₂.Fits Δ.layers j (.VTypeDia A)) (hd : ModalSys.arr d = true) (hj : Δ.focus = j + d)
    (hb : Δ.layers.BndBelow 0)
    (hz₁ : ∃ Z, Δ.wit (e₁.dw d) = some Z) (hz₂ : ∃ Z, Δ.wit (e₂.dw d) = some Z)
    (hz₂' : ∃ Z, (Δ.openW (e₁.dw d)).wit (e₂.dw d) = some Z)
    (k₁ : (e₁.proj (.dia d)).Fits (Δ.open₂ (e₁.dw d) (e₂.dw d)).layers Δ.focus A)
    (k₂ : (e₂.proj (.dia d)).Fits (Δ.open₂ (e₁.dw d) (e₂.dw d)).layers Δ.focus A) :
    Proof σ Δ H (.imp (.or (.optx _ hz₁ .top) (.optx _ hz₂ .top))
      (.optx _ hz₁ (.optx _ hz₂' (WFF.eqH A
        ((e₁.proj (.dia d)).toTerm (Δ.open₂ (e₁.dw d) (e₂.dw d)) A k₁)
        ((e₂.proj (.dia d)).toTerm (Δ.open₂ (e₁.dw d) (e₂.dw d)) A k₂))))) :=
  have hjl : j + d < Δ.layers.length := hj ▸ Δ.wf
  have hj' : j < Δ.layers.length := Nat.lt_of_le_of_lt (Nat.le_add_right j d) hjl
  let Γ : Ctx := ⟨Δ.layers, j, hj'⟩
  have n₁ := m₁.mono (Stack.leTo_push le_rfl hj')
  have n₂ := m₂.mono (Stack.leTo_push le_rfl hj')
  have hx₁ := SubE.Fits.dw_wit (Γ := Γ) m₁
  have hx₂ := SubE.Fits.dw_wit (Γ := Γ) m₂
  have r₁ : (e₁.proj (.dia 1)).Fits (Γ.push.openW (e₁.dw 1)).layers (j + 1) A :=
    (n₁.proj_dia ModalSys.arr_one Γ.push.wf).fits_openAt (n₁.isWit_dia ModalSys.arr_one) Γ.push.wf
  have r₂ : (e₂.proj (.dia 1)).Fits (Γ.push.openW (e₂.dw 1)).layers (j + 1) A :=
    (n₂.proj_dia ModalSys.arr_one Γ.push.wf).fits_openAt (n₂.isWit_dia ModalSys.arr_one) Γ.push.wf
  have p : Proof σ Γ H (WFF.eqH (.VTypeDia A)
      (.diatm (e₁.dw 1) hx₁ ((e₁.proj (.dia 1)).toTerm _ A r₁))
      (.diatm (e₂.dw 1) hx₂ ((e₂.proj (.dia 1)).toTerm _ A r₂))) :=
    Proof.cast (by rw [SubE.toTerm_dia e₁ m₁ hx₁ r₁, SubE.toTerm_dia e₂ m₂ hx₂ r₂]) (F hj' m₁ m₂)
  have y₁ := SubE.move_dw (Γ := Γ) hd e₁ m₁
  have y₂ := SubE.move_dw (Γ := Γ) hd e₂ m₂
  Proof.cast (by
      simp only [WFF.move, WFF.mono]
      refine congrArg₂ WFF.imp (congrArg₂ WFF.or (WFF.optx_congr y₁ _ _ rfl)
        (WFF.optx_congr y₂ _ _ rfl)) (WFF.optx_congr y₁ _ _ ?_)
      simp only [WFF.mono]
      refine WFF.optx_congr y₂ _ _ ?_
      rw [WFF.eqH_move, WFF.eqH_mono, WFF.eqH_mono, WFF.eqH_mono]
      refine congrArg₂ (WFF.eqH A) ?_ ?_
      · rw [Term.move_mono, Term.mono_move, Term.mono_move, Term.mono_move]
        exact SubE.move_toTerm_dia hd e₁ _ m₁ r₁ k₁
      · rw [Term.move_mono, Term.mono_move, Term.mono_move, Term.mono_move]
        exact SubE.move_toTerm_dia hd e₂ _ m₂ r₂ k₂)
    (Proof.refocus (hk := Δ.wf) hj.symm (Proof.box_elim (Γ := Γ) hd hjl hb p))

/-! ## The induction's statement -/

/-- ⭐**Leibniz at a formula**: related substitutions send it to formulas that imply each other,
    both ways, at every judgment target, given the proofs of their facts. -/
def LeibAt {Γ : Ctx} {d : ℕ} (hs : Γ.layers.BndBelow d) (φ : WFF σ Γ d) : Type :=
  ∀ (θ₁ θ₂ : Subst σ) (Δ : Ctx) (hf : Γ.focus = Δ.focus) (hθ₁ : θ₁.Ok Γ.layers Δ.layers)
    (hθ₂ : θ₂.Ok Γ.layers Δ.layers) (hw : Δ.Wf) (E H : List (Hyp σ)),
    HypsIn E Δ.layers → HypsIn H Δ.layers → SubstRel E Δ.layers θ₁ θ₂ Γ.layers →
    Supply E Δ.layers H →
    Proof σ Δ H (.imp (WFF.subst θ₁ hf hθ₁ hs hw.1 φ) (WFF.subst θ₂ hf hθ₂ hs hw.1 φ)) ×
    Proof σ Δ H (.imp (WFF.subst θ₂ hf hθ₂ hs hw.1 φ) (WFF.subst θ₁ hf hθ₁ hs hw.1 φ))

namespace LeibAt

variable {Γ : Ctx} {d : ℕ} (hs : Γ.layers.BndBelow d)

/-- The first hypothesis. -/
abbrev hyp0 {Δ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Δ 0} : Proof σ Δ (⟨Δ, φ⟩ :: H) φ :=
  Proof.hyp List.mem_cons_self

/-- The second hypothesis. -/
abbrev hyp1 {Δ : Ctx} {H : List (Hyp σ)} {x : Hyp σ} {φ : WFF σ Δ 0} :
    Proof σ Δ (x :: ⟨Δ, φ⟩ :: H) φ :=
  Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)

def atom (ρ : Rel σ Γ 0) : LeibAt hs (.atom ρ) := fun _ _ _ hf hθ₁ hθ₂ hw _ _ _ _ R S =>
  have heq := Proof.termEq hf hθ₁ hθ₂ hw R S
  (.imp_intro (Proof.relCong hf hθ₁ hθ₂ hw heq ρ .nil),
    .imp_intro (Proof.relCong hf hθ₂ hθ₁ hw (fun u => Proof.eq_symm hw (heq u)) ρ .nil))

def eq (s t : Term σ Γ .Var) : LeibAt hs (.eq s t) := fun _ _ _ hf hθ₁ hθ₂ hw _ _ _ _ R S =>
  have heq := Proof.termEq hf hθ₁ hθ₂ hw R S
  (.imp_intro (Proof.eq_trans hw (Proof.eq_symm hw (Proof.lift (heq s)))
      (Proof.eq_trans hw hyp0 (Proof.lift (heq t)))),
    .imp_intro (Proof.eq_trans hw (Proof.lift (heq s))
      (Proof.eq_trans hw hyp0 (Proof.eq_symm hw (Proof.lift (heq t))))))

def top : LeibAt hs (.top : WFF σ Γ d) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  (.imp_intro .top_intro, .imp_intro .top_intro)

def bot : LeibAt hs (.bot : WFF σ Γ d) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  (.imp_intro hyp0, .imp_intro hyp0)

def and {φ ψ : WFF σ Γ d} (ih₁ : LeibAt hs φ) (ih₂ : LeibAt hs ψ) : LeibAt hs (.and φ ψ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw E H hE hin R S =>
    have p := ih₁ θ₁ θ₂ Δ hf hθ₁ hθ₂ hw E H hE hin R S
    have q := ih₂ θ₁ θ₂ Δ hf hθ₁ hθ₂ hw E H hE hin R S
    (.imp_intro (.and_intro (.imp_elim (Proof.lift p.1) (.and_elim1 hyp0))
        (.imp_elim (Proof.lift q.1) (.and_elim2 hyp0))),
      .imp_intro (.and_intro (.imp_elim (Proof.lift p.2) (.and_elim1 hyp0))
        (.imp_elim (Proof.lift q.2) (.and_elim2 hyp0))))

def or {φ ψ : WFF σ Γ d} (ih₁ : LeibAt hs φ) (ih₂ : LeibAt hs ψ) : LeibAt hs (.or φ ψ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw E H hE hin R S =>
    have p := ih₁ θ₁ θ₂ Δ hf hθ₁ hθ₂ hw E H hE hin R S
    have q := ih₂ θ₁ θ₂ Δ hf hθ₁ hθ₂ hw E H hE hin R S
    (.imp_intro (.or_elim hyp0 (.or_intro1 _ (.imp_elim (Proof.lift (Proof.lift p.1)) hyp0))
        (.or_intro2 _ (.imp_elim (Proof.lift (Proof.lift q.1)) hyp0))),
      .imp_intro (.or_elim hyp0 (.or_intro1 _ (.imp_elim (Proof.lift (Proof.lift p.2)) hyp0))
        (.or_intro2 _ (.imp_elim (Proof.lift (Proof.lift q.2)) hyp0))))

def imp {φ ψ : WFF σ Γ d} (ih₁ : LeibAt hs φ) (ih₂ : LeibAt hs ψ) : LeibAt hs (.imp φ ψ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw E H hE hin R S =>
    have p := ih₁ θ₁ θ₂ Δ hf hθ₁ hθ₂ hw E H hE hin R S
    have q := ih₂ θ₁ θ₂ Δ hf hθ₁ hθ₂ hw E H hE hin R S
    (.imp_intro (.imp_intro (.imp_elim (Proof.lift (Proof.lift q.1))
        (.imp_elim hyp1 (.imp_elim (Proof.lift (Proof.lift p.2)) hyp0)))),
      .imp_intro (.imp_intro (.imp_elim (Proof.lift (Proof.lift q.2))
        (.imp_elim hyp1 (.imp_elim (Proof.lift (Proof.lift p.1)) hyp0)))))

/-- ⭐`□`, at any focus: proved on the layers up to the focus, from the facts recorded there, and
    brought back. -/
def box {ψ : WFF σ Γ.push d} (ih : LeibAt (hs.push _) ψ) : LeibAt hs (.box ψ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw E H hE _ R S =>
    have hb := hE.keep
    have hpre : Δ.trunc.layers.Le Δ.push.layers := Stack.Le.of_prefix (List.prefix_append _ _)
    have hk : Δ.focus < Δ.push.layers.length := by
      rw [Ctx.push_layers, Ctx.length_push_aux]; omega
    have hin₀ := Hyp.carryAll_in hb
    have S₀ : Supply (E.map (Hyp.keep Δ)) Δ.push.layers (Hyp.carryAll Δ.trunc _ hb) :=
      fun i x hi hx =>
        have hm := hb x (List.mem_of_getElem? hi)
        have hle : Δ.trunc.Le ⟨Δ.push.layers, Δ.focus, hk⟩ := ⟨rfl, hpre⟩
        Proof.uncarry (Γ := ⟨Δ.push.layers, Δ.focus, hk⟩) ⟨hx, hm.2⟩
          (Proof.cast (Hyp.carry_mono hle x hm _) (.ax (Hyp.mem_carryAll hb hi hm) hle))
    have R₀ : SubstRel (E.map (Hyp.keep Δ)) Δ.push.layers θ₁ θ₂ Γ.push.layers := by
      have R' := R.push hθ₁ Γ.wf (f := Γ.focus) (hf ▸ Δ.wf) (E₂ := E.map (Hyp.keep Δ))
        fun i x hi hl => Hyp.keep_get hi (hf ▸ hl)
      rwa [show Δ.push.layers = Δ.layers.take (Γ.focus + 1) ++ [Layer.empty] by rw [hf]; rfl]
    have p := ih θ₁ θ₂ Δ.push (by simp only [Ctx.push, hf]) (hθ₁.ctxPush hf) (hθ₂.ctxPush hf)
      hw.push _ _ (fun x hx => (hb x hx).1.trans hpre) (hin₀.mono hpre) R₀ S₀
    have back : ∀ {a b : WFF σ Δ.push 0}, Proof σ Δ.push (Hyp.carryAll Δ.trunc _ hb) (.imp a b) →
        Proof σ Δ H (.imp (.box a) (.box b)) := fun {a b} q =>
      Proof.cast (by simp only [WFF.mono, WFF.mono_mono, WFF.mono_self])
        (Proof.localise Δ.trunc_le _ hb (S.keep Δ)
          (θ := .imp (.box (a.mono Δ.push_le_trunc)) (.box (b.mono Δ.push_le_trunc)))
          (.imp_intro (.box_intro Δ.top_trunc (.imp_elim
            (Proof.lift (Proof.weakTo Δ.push_le_trunc (hin₀.mono hpre) q))
            (Proof.box_elim_top Δ.top_trunc hw.1.take (hin₀.cons (Stack.Le.refl _)) hyp0)))))
    (back p.1, back p.2)

def all {T : VarType} {φ : WFF σ (Γ.bind d T) (d + 1)} (ih : LeibAt (hs.bindAt _ T) φ) :
    LeibAt hs (.all T φ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw E H hE hin R S =>
    have hle := Δ.le_addEntry (.decl T)
    have p := ih (θ₁.freshUnder Δ Γ.focus d T) (θ₂.freshUnder Δ Γ.focus d T)
      (Δ.addEntry (.decl T)) hf (hθ₁.freshUnder hf hs T) (hθ₂.freshUnder hf hs T)
      (hw.addEntry _) E H (hE.mono hle.layers) (hin.mono hle.layers)
      (R.extend hθ₁ hs hle.layers Γ.focus T (SubE.fresh Δ T)) (S.mono hle.layers hE hin)
    have e₁ := WFF.instFresh_subst hf hθ₁ hw hs φ
    have e₂ := WFF.instFresh_subst hf hθ₂ hw hs φ
    (.imp_intro (.all_intro hw (Proof.cast e₂.symm (.imp_elim (Proof.lift p.1)
        (Proof.cast e₁ (.all_elim (hw.addEntry _) _ (.ax List.mem_cons_self hle)))))),
      .imp_intro (.all_intro hw (Proof.cast e₁.symm (.imp_elim (Proof.lift p.2)
        (Proof.cast e₂ (.all_elim (hw.addEntry _) _ (.ax List.mem_cons_self hle)))))))

def ex {T : VarType} {φ : WFF σ (Γ.bind d T) (d + 1)} (ih : LeibAt (hs.bindAt _ T) φ) :
    LeibAt hs (.ex T φ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw E H hE hin R S =>
    have hle := Δ.le_addEntry (.decl T)
    have p := ih (θ₁.freshUnder Δ Γ.focus d T) (θ₂.freshUnder Δ Γ.focus d T)
      (Δ.addEntry (.decl T)) hf (hθ₁.freshUnder hf hs T) (hθ₂.freshUnder hf hs T)
      (hw.addEntry _) E H (hE.mono hle.layers) (hin.mono hle.layers)
      (R.extend hθ₁ hs hle.layers Γ.focus T (SubE.fresh Δ T)) (S.mono hle.layers hE hin)
    have e₁ := WFF.instFresh_subst hf hθ₁ hw hs φ
    have e₂ := WFF.instFresh_subst hf hθ₂ hw hs φ
    (.imp_intro (.ex_elim hw hyp0 (.ex_intro (hw.addEntry _) _ (Proof.cast e₂.symm
        (.imp_elim (Proof.lift (Proof.lift p.1)) (Proof.cast e₁ hyp0))))),
      .imp_intro (.ex_elim hw hyp0 (.ex_intro (hw.addEntry _) _ (Proof.cast e₁.symm
        (.imp_elim (Proof.lift (Proof.lift p.2)) (Proof.cast e₂ hyp0))))))

end LeibAt

end V13
