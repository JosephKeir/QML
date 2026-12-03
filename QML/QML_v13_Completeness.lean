import QML.QML_v13_Truth

/-!
# QML v13 — ⭐⭐completeness for K, D, T, K4, D4 and S4, weak and strong, with `◇⁰` and `⇑`

For every judgment, whatever its stack and focus (`Ctx.Wf`: no slots, and every opening a witness),
over a countable signature:
* `exists_model`: a consistent set of formulas at the layers of a stack is satisfied in an
  environment that fits the stack;
* ⭐`strong_completeness`: what follows semantically from a set follows from finitely many of its
  members by proof;
* ⭐`completeness`, `proves_iff`: for lists of hypotheses, with soundness;
* `compactness`.

One proof for every choice of D, T and 4, each weak or strong, with B and 5 off
(`ModalSys.UpArrows`).

The stack's layers are completed together (`exists_worlds`): each gives a world, a child of the one
below, and this path of worlds is the environment.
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

/-! ## The layers of a stack together -/

/-- Nothing below the stack. -/
def Base.bottom (m : ℕ) (hm : 0 < m) : Base where
  k := 0
  P _ := []
  len _ := rfl
  step _ := Stack.Le.refl _
  m := m
  pos := hm

/-- With nothing below, the strong laws ask for nothing there. -/
def Inv.bottom (m : ℕ) (hm : 0 < m) : Inv (Base.bottom m hm) σ where
  ok _ := True
  later _ _ _ := trivial
  add _ _ := trivial
  named _ _ _ _ _ _ := trivial
  opn _ _ _ _ _ _ _ := trivial
  low _ _ _ _ _ _ _ _ _ _ _ hl _ := absurd hl (Nat.not_lt_zero _)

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
  have hm : 0 < Γ.layers.length := Nat.lt_of_le_of_lt (Nat.zero_le _) Γ.wf
  let s : Stage (Base.bottom Γ.layers.length hm) σ := ⟨0, Γ.layers, rfl, S, fun _ _ => hw⟩
  obtain ⟨c, S', w, -, hlen, hin, hSS, hS', hv⟩ := exists_worlds (.bottom _ hm) s
    ⟨fun Δ hb => hcon' Δ (hb.trans (fun _ => ⟨0, Stack.Le.refl _⟩) fun _ h => h),
      fun x hx => ⟨0, hS x hx⟩⟩ trivial
  have hlen' : ∀ n, (c.L n).length = Γ.layers.length := fun n => (hlen n).trans (Nat.zero_add _)
  have hb : ∀ {f}, f < Γ.layers.length → f < 0 + Γ.layers.length := fun h => by omega
  let W : ℕ → World σ := fun f => if h : f < Γ.layers.length then w f (Nat.zero_le _) (hb h) else
    w 0 (Nat.zero_le _) (hb hm)
  have hW : ∀ f, f < Γ.layers.length → (W f).top = f ∧ (∀ n, (W f).L n = (c.L n).take (f + 1)) ∧
      ∀ x, x ∈ (W f).S ↔ x ∈ S' ∧ x.1.layers.In (W f).toChain := fun f h => by
    have e : W f = w f (Nat.zero_le _) (hb h) := dif_pos h
    rw [e]
    exact hv f _ _
  have hchild : ∀ f, f + 1 < Γ.layers.length → (W f).Child (W (f + 1)) := fun f h => by
    obtain ⟨t₁, l₁, s₁⟩ := hW f (Nat.lt_of_succ_lt h)
    obtain ⟨t₂, l₂, s₂⟩ := hW (f + 1) h
    have hup : (W f).toChain.Within (W (f + 1)).toChain := fun n => ⟨n, by
      rw [l₁, l₂]; exact Stack.take_le_take _ (Nat.le_succ _)⟩
    refine ⟨by rw [t₁, t₂], hup, fun n => ⟨n, ?_⟩, fun x hx => (s₂ x).mpr
      ⟨((s₁ x).mp hx).1, ((s₁ x).mp hx).2.trans hup⟩⟩
    rw [l₁, l₂, t₁, List.take_take, Nat.min_eq_left (by omega)]
    exact Stack.Le.refl _
  -- the path of worlds, every name its own object
  let η : CEnv σ := ⟨W, fun r => (W r.layer).nameOb r⟩
  let m := Γ.layers.length - 1
  have hml : m < Γ.layers.length := by change Γ.layers.length - 1 < _; omega
  have htop := (hW m hml).1
  have hη : Over η (W m) := by
    refine ⟨fun j hj => (hW j (by omega)).1, congrArg W htop, fun j hj => hchild j (by omega),
      fun j hj => World.named_nameOb fun r hr => ?_⟩
    rw [(hW j (by omega)).1] at hr
    change (W r.layer).nameOb r = _
    rw [hr]
  have hL : ∀ n, (W m).L n = c.L n := fun n => by
    rw [(hW m hml).2.1, show m + 1 = (c.L n).length by rw [hlen' n]; omega, List.take_length]
  obtain ⟨n, hn⟩ := hin 0
  have hn' : Γ.layers.Le ((W m).L n) := by rw [hL]; exact hn
  refine ⟨η, (hη.fits n).anti hn', fun x hx => hη.sat_of_mem (((hW m hml).2.2 x).mpr
    ⟨hSS x hx, n, (hS x hx).trans hn'⟩) ?_⟩
  have h₁ := x.1.wf
  have h₂ := (hS x hx).length
  rw [htop]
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

section S4Strong

/-- The ambient system is S4 with every strong law. -/
local instance : ModalSys := .S4Strong

/-- ⭐**Soundness and completeness for S4 with every strong law of T, D and 4.** -/
theorem proves_iff_S4Strong {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms] {Γ : Ctx}
    (hw : Γ.Wf) {H : List (Hyp σ)} (hH : HypsIn H Γ.layers) {φ : WFF σ Γ 0} :
    Proves Γ H φ ↔ Consequence {x | x ∈ H} Γ φ :=
  haveI : ModalSys.UpArrows := ⟨rfl, rfl⟩
  proves_iff hw hH

end S4Strong

end V13
