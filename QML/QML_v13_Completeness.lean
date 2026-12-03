import QML.QML_v13_Truth

/-!
# QML v13 — ⭐⭐completeness for K, D, T, K4, D4 and S4, with `◇⁰` and `⇑`

For every judgment, whatever its stack and focus (`Ctx.Wf`: no slots, and every opening a witness),
over a countable signature:
* `exists_model`: a consistent set of formulas at the layers of a stack is satisfied in an
  environment that fits the stack;
* ⭐`strong_completeness`: what follows semantically from a set follows from finitely many of its
  members by proof;
* ⭐`completeness`, `proves_iff`: for lists of hypotheses, with soundness;
* `compactness`.

One proof for every choice of D, T and 4, with B and 5 off (`ModalSys.UpArrows`).  The flags for
strong axioms have no rules here yet, and change nothing.

The stack's layers are completed one at a time, from the bottom (`exists_over`): each gives a child
of the world before, and the last world's path is the environment.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.UpArrows] {σ : Signature} [Countable σ.FuncSyms]
  [Countable σ.RelSyms]

namespace Over

variable {η : CEnv σ} {w : World σ}

/-- The environment is over every world of its path. -/
theorem below : ∀ (d : ℕ) {w : World σ}, Over η w → ∀ j, j + d = w.top →
    Over η (η.wd j) ∧ (η.wd j).toChain.Within w.toChain ∧
      ∀ {Γ : Ctx} {φ : WFF σ Γ 0}, (η.wd j).Th φ → w.Th φ
  | 0, w, h, j, e => by
      obtain rfl : j = w.top := by omega
      rw [h.last]
      exact ⟨h, Chain.Within.refl _, fun h => h⟩
  | d + 1, w, h, j, e => by
      obtain ⟨hp, hc⟩ := h.parent (by omega)
      have ht := h.top (w.top - 1) (Nat.sub_le _ _)
      obtain ⟨h₁, h₂, h₃⟩ := below d hp j (by omega)
      exact ⟨h₁, fun n => (h₂ n).elim fun m hm => (hc.up m).imp fun _ h => hm.trans h,
        fun hφ => hc.holds (h₃ hφ)⟩

/-- ⭐**A world's formulas are true**, at every layer. -/
theorem sat_of_mem (h : Over η w) {x : Hyp σ} (hx : x ∈ w.S) (hf : x.1.focus ≤ w.top) :
    sat η x.2 := by
  obtain ⟨Γ, φ⟩ := x
  have hin := w.inl _ hx
  obtain ⟨n, hn⟩ := hin
  obtain ⟨hu, -, hup⟩ := below (w.top - Γ.focus) h Γ.focus (Nat.add_sub_cancel' hf)
  have ht := h.top Γ.focus hf
  obtain ⟨m, hm⟩ := h.lower _ Γ.focus (Nat.add_sub_cancel' hf) n
  have hle : Γ.trunc.Le ((η.wd Γ.focus).ctx m) := ⟨ht.symm, (hn.take _).trans hm⟩
  have hinT : Γ.trunc.layers.In (η.wd Γ.focus).toChain := ⟨m, hle.layers⟩
  have key : ∀ χ : WFF σ Γ 0, (η.wd Γ.focus).Th (WFF.restrict χ) → w.Th χ := fun χ hχ => by
    have := (hup hχ).mono Γ.trunc_le ⟨n, hn⟩
    rwa [WFF.restrict_mono] at this
  have hr : (η.wd Γ.focus).Th (WFF.restrict φ) := by
    by_contra hno
    have hneg := key φ.neg ((World.neg_iff (Γ := Γ.trunc) ht.symm hinT).mpr hno)
    exact w.con _ (hneg.map₂ (Holds.of_mem hx ⟨n, hn⟩) (.imp_elim (Proof.hyp List.mem_cons_self)
      (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hs := (Over.truth (WFF.restrict φ) hu hle).mpr hr
  have := (sat_mono (WFF.restrict φ) Γ.trunc_le η).mpr hs
  change sat η φ
  rwa [WFF.restrict_mono] at this

end Over

/-! ## The layers of a stack, one at a time -/

/-- ⭐**The rest of a stack**: over a world completing its lower layers, the layers above are
    completed too. -/
theorem exists_over : ∀ (U : Stack) (w : World σ) (η : CEnv σ), Over η w → ∀ (c : Chain)
    (S : Set (Hyp σ)), (∀ n, c.L n = w.L n ++ U) →
      (∀ x, x ∈ w.S ↔ x ∈ S ∧ x.1.layers.In w.toChain) → (∀ x ∈ S, x.1.layers.In c) →
      (∀ Γ, ¬ Holds c S ⟨Γ, .bot⟩) →
      ∃ (v : World σ) (η' : CEnv σ), Over η' v ∧ v.top = w.top + U.length ∧
        c.Within v.toChain ∧ ∀ x ∈ S, x ∈ v.S
  | [], w, η, h, c, S, hc, hw, hS, _ => by
      have hcw : c.Within w.toChain := fun n =>
        ⟨n, by rw [hc, List.append_nil]; exact Stack.Le.refl _⟩
      exact ⟨w, η, h, rfl, hcw, fun x hx => (hw x).mpr ⟨hx, (hS x hx).trans hcw⟩⟩
  | ℓ :: U, w, η, h, c, S, hc, hw, hS, hcon => by
      let B : Base := ⟨w.top + 1, w.L, w.height, U, w.step⟩
      let s : Stage B σ := ⟨0, ℓ, S, fun n _ => by
        have := c.wf n
        rwa [hc] at this⟩
      have hL : ∀ n, s.chain.L n = c.L n := fun n => by
        rw [hc]
        change w.L (0 + n) ++ ℓ :: U = _
        rw [Nat.zero_add]
      have hsc : s.chain.Within c := fun n => ⟨n, by rw [hL]; exact Stack.Le.refl _⟩
      have hcs : c.Within s.chain := fun n => ⟨n, by rw [hL]; exact Stack.Le.refl _⟩
      obtain ⟨v, c', S', htop, hvL, hc', hin, hSS, hS', hcon', hv⟩ := exists_world s
        ⟨fun Γ hb => hcon Γ (hb.trans hsc fun _ h => h), fun x hx => (hS x hx).trans hcs⟩
      have htop' : v.top = w.top + 1 := htop
      have hwv : w.toChain.Within v.toChain := fun n => by
        obtain ⟨m, hm⟩ := hcs n
        obtain ⟨m', hm'⟩ := hin m
        refine ⟨m', ?_⟩
        have h₁ : (w.L n).Le (c'.L m') := by
          refine Stack.Le.trans ?_ (hm.trans hm')
          rw [hc]
          exact Stack.Le.of_prefix (List.prefix_append _ _)
        have h₂ := h₁.take (w.top + 1)
        rw [hc', List.take_append_of_le_length (by rw [v.height, htop']; omega)] at h₂
        rw [← w.height n, List.take_length, w.height] at h₂
        exact h₂.trans (Stack.take_le _ _)
      have hchild : w.Child v := ⟨htop', hwv, fun n => by
          obtain ⟨m, ℓ', e⟩ := hvL n
          refine ⟨m, ?_⟩
          rw [e]
          change Stack.Le ((w.L m ++ [ℓ']).take (w.top + 1)) _
          rw [← w.height m, List.take_left']
          · exact Stack.Le.refl _
          · rfl, fun x hx => (hv x).mpr ⟨hSS x ((hw x).mp hx).1, (w.inl x hx).trans hwv⟩⟩
      obtain ⟨u, η', hu, hut, huc, huS⟩ := exists_over U v _ (h.ext hchild) c' S' hc' hv hS' hcon'
      refine ⟨u, η', hu, by rw [hut, htop', List.length_cons]; omega, fun n => ?_,
        fun x hx => huS x (hSS x hx)⟩
      obtain ⟨m, hm⟩ := hcs n
      obtain ⟨m', hm'⟩ := hin m
      obtain ⟨m'', hm''⟩ := huc m'
      exact ⟨m'', hm.trans (hm'.trans hm'')⟩

/-! ## The theorems -/

/-- A stack that does not grow. -/
def Ctx.const (Γ : Ctx) (hw : Γ.Wf) : Chain where
  top := Γ.focus
  up := Γ.layers.length - (Γ.focus + 1)
  L _ := Γ.layers
  len _ := by have := Γ.wf; omega
  step _ := Stack.Le.refl _
  wf _ := hw

/-- What holds over a fixed stack has a proof there. -/
theorem Holds.const {Γ : Ctx} {hw : Γ.Wf} {S : Set (Hyp σ)} {φ : WFF σ Γ 0}
    (h : Holds (Γ.const hw) S ⟨Γ, φ⟩) :
    ∃ H : List (Hyp σ), (∀ y ∈ H, y ∈ S) ∧ HypsIn H Γ.layers ∧ Proves Γ H φ := by
  obtain ⟨_, hx, H, hH, hin, p⟩ := h
  exact ⟨H, hH, hin, p.map fun p => Proof.cast (WFF.mono_self _ _) p⟩

/-- ⭐⭐**Model existence**: a consistent set at the layers of a stack is satisfied. -/
theorem exists_model {Γ : Ctx} (hw : Γ.Wf) {S : Set (Hyp σ)} (hS : ∀ x ∈ S, x.1.layers.Le Γ.layers)
    (hcon : ¬ ∃ H : List (Hyp σ), (∀ y ∈ H, y ∈ S) ∧ Proves Γ H .bot) :
    ∃ η : Env (cmodel σ), η.Fits Γ.layers ∧ ∀ x ∈ S, sat η x.2 := by
  have hcon' : ∀ Δ, ¬ Holds (Γ.const hw) S ⟨Δ, .bot⟩ := fun Δ hb => by
    obtain ⟨H, hH, -, p⟩ := (hb.exfalso (Γ' := Γ) ⟨0, Stack.Le.refl _⟩ .bot).const
    exact hcon ⟨H, hH, p⟩
  obtain ⟨L, f, hf⟩ := Γ
  cases L with
  | nil => exact absurd hf (Nat.not_lt_zero _)
  | cons ℓ U =>
      let B : Base := ⟨0, fun _ => [], fun _ => rfl, U, fun _ => Stack.Le.refl _⟩
      let s : Stage B σ := ⟨0, ℓ, S, fun _ _ => hw⟩
      obtain ⟨w, c, S', htop, -, hc, hin, hSS, hS', hc', hwS⟩ := exists_world s
        ⟨fun Δ hb => hcon' Δ (hb.trans (fun _ => ⟨0, Stack.Le.refl _⟩) fun _ h => h),
          fun x hx => ⟨0, hS x hx⟩⟩
      have htop' : w.top = 0 := htop
      let η₀ : CEnv σ := ⟨fun _ => w, w.nameOb⟩
      have h₀ : Over η₀ w := ⟨fun j hj => by
          change w.top = j
          omega, rfl, fun j hj => by omega, fun _ _ => World.named_nameOb fun _ _ => rfl⟩
      obtain ⟨v, η, hv, hvt, hcv, hvS⟩ := exists_over U w η₀ h₀ c S' hc hwS hS' hc'
      obtain ⟨n, hn⟩ := hin 0
      obtain ⟨m, hm⟩ := hcv n
      have hle : Stack.Le (ℓ :: U) (v.L m) := Stack.Le.trans (hn) hm
      refine ⟨η, (hv.fits m).anti hle, fun x hx => hv.sat_of_mem (hvS x (hSS x hx)) ?_⟩
      have h₁ := x.1.wf
      have h₂ := (hS x hx).length
      change _ ≤ (ℓ :: U).length at h₂
      rw [List.length_cons] at h₂
      omega

/-- ⭐**Semantic consequence** at a judgment context: in every model, in every environment that fits
    the stack. -/
def Consequence (S : Set (Hyp σ)) (Γ : Ctx) (φ : WFF σ Γ 0) : Prop :=
  ∀ (M : Model.{0} σ) (η : Env M), η.Fits Γ.layers → (∀ x ∈ S, sat η x.2) → sat η φ

/-- ⭐⭐**Strong completeness**, at every judgment. -/
theorem strong_completeness {Γ : Ctx} (hw : Γ.Wf) {S : Set (Hyp σ)}
    (hS : ∀ x ∈ S, x.1.layers.Le Γ.layers) {φ : WFF σ Γ 0} (h : Consequence S Γ φ) :
    ∃ H : List (Hyp σ), (∀ y ∈ H, y ∈ S) ∧ Proves Γ H φ := by
  by_contra hno
  have hin : Γ.layers.In (Γ.const hw) := ⟨0, Stack.Le.refl _⟩
  obtain ⟨η, hη, hsat⟩ := exists_model hw (S := insert ⟨Γ, φ.neg⟩ S) (fun x hx => by
      rcases hx with rfl | hx
      · exact Stack.Le.refl _
      · exact hS x hx) fun ⟨H, hH, p⟩ => by
    have hHin : HypsIn H Γ.layers := fun x hx => by
      rcases hH x hx with rfl | hx
      · exact Stack.Le.refl _
      · exact hS x hx
    have hb : Holds (Γ.const hw) (insert ⟨Γ, φ.neg⟩ S) ⟨Γ, .bot⟩ :=
      ⟨0, Stack.Le.refl _, H, hH, hHin, p.map fun p => Proof.cast (WFF.mono_self _ _).symm p⟩
    have hφ := (hb.neg_of_bot hin).map (ψ := φ) (.or_elim (.lem φ) (Proof.hyp List.mem_cons_self)
      (.bot_elim rfl _ (.imp_elim (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
        (Proof.hyp List.mem_cons_self))))
    obtain ⟨H', hH', -, p'⟩ := hφ.const
    exact hno ⟨H', hH', p'⟩
  exact hsat _ (Or.inl rfl) (h _ η hη fun x hx => hsat x (Or.inr hx))

/-- ⭐⭐**Completeness**, at every judgment. -/
theorem completeness {Γ : Ctx} (hw : Γ.Wf) {H : List (Hyp σ)} (hH : HypsIn H Γ.layers)
    {φ : WFF σ Γ 0} (h : Consequence {x | x ∈ H} Γ φ) : Proves Γ H φ := by
  obtain ⟨H', hH', p⟩ := strong_completeness hw (S := {x | x ∈ H}) hH h
  exact p.map fun p => Proof.addHyps p hH'

/-- ⭐**Soundness and completeness**. -/
theorem proves_iff {Γ : Ctx} (hw : Γ.Wf) {H : List (Hyp σ)} (hH : HypsIn H Γ.layers)
    {φ : WFF σ Γ 0} : Proves Γ H φ ↔ Consequence {x | x ∈ H} Γ φ :=
  ⟨fun ⟨p⟩ M η hη hsat => p.sound_model M η hη hH hsat, completeness hw hH⟩

/-- ⭐**Compactness**: a set is satisfied over a stack if its finite parts are. -/
theorem compactness {Γ : Ctx} (hw : Γ.Wf) {S : Set (Hyp σ)} (hS : ∀ x ∈ S, x.1.layers.Le Γ.layers)
    (h : ∀ H : List (Hyp σ), (∀ y ∈ H, y ∈ S) → ∃ (M : Model.{0} σ) (η : Env M),
      η.Fits Γ.layers ∧ ∀ x ∈ H, sat η x.2) :
    ∃ (M : Model.{0} σ) (η : Env M), η.Fits Γ.layers ∧ ∀ x ∈ S, sat η x.2 := by
  refine ⟨cmodel σ, exists_model hw hS fun ⟨H, hH, ⟨p⟩⟩ => ?_⟩
  obtain ⟨M, η, hη, hsat⟩ := h H hH
  exact p.sound_model M η hη (fun x hx => hS x (hH x hx)) hsat

end V13

/-! ## S4, as an instance -/

namespace V13

section S4

/-- The ambient system is S4. -/
local instance : ModalSys := .S4

/-- ⭐**Soundness and completeness for S4.** -/
theorem proves_iff_S4 {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms] {Γ : Ctx}
    (hw : Γ.Wf) {H : List (Hyp σ)} (hH : HypsIn H Γ.layers) {φ : WFF σ Γ 0} :
    Proves Γ H φ ↔ Consequence {x | x ∈ H} Γ φ :=
  haveI : ModalSys.UpArrows := ⟨rfl, rfl⟩
  proves_iff hw hH

end S4

end V13
