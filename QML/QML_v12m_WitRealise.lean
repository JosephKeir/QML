import QML.QML_v12m_WitSplitW

/-!
# QML v12m — realising a list of witnesses at fresh witness roots

The child side of a realisation (docs §12.57, step 3 (C), "(C4)"): the child's context gains one
witness root per witness of the parent's new root (`Ctx.addWits`, outermost first), and the
edge's translation sends each witness to its root (`Subst.buildR`).  A refutation there of a
translated formula is a refutation, without the roots, of the translated case split
(`Proof.realWits`): each root is read away, outermost first, absent and at a fresh name
(`Proof.fillWit`, lemmas (a) and (b) of `QML_v12m_WitRead`).
-/

namespace V12M

variable [ModalSys] {σ : Signature}

/-- Witnesses realised at witness roots: `(y, Y, u)`, the witness `y` of content `Y` at the root
    `free u`, outermost first. -/
abbrev WitReal := List (VarSymb × VarType × ℕ)

/-- The witnesses of a realisation. -/
def WitReal.wits (R : WitReal) : List (VarSymb × VarType) := R.map fun t => (t.1, t.2.1)

/-- The context with a realisation's witness roots. -/
def Ctx.addWits (Δ : Ctx) : WitReal → Ctx
  | [] => Δ
  | (_, Y, u) :: R => (Δ.addWits R).addWit u Y

/-- The witness roots are fresh for the base and pairwise distinct. -/
def WitReal.Fresh (Δ : Ctx) (R : WitReal) : Prop :=
  (∀ t ∈ R, Δ.RootFresh (.free t.2.2)) ∧ (R.map fun t => t.2.2).Nodup

omit [ModalSys] in
theorem WitReal.Fresh.tail {Δ : Ctx} {t : VarSymb × VarType × ℕ} {R : WitReal}
    (h : WitReal.Fresh Δ (t :: R)) : R.Fresh Δ :=
  ⟨fun t' ht' => h.1 t' (List.mem_cons_of_mem _ ht'), (List.nodup_cons.mp h.2).2⟩

/-- A root fresh for the base and none of the witness roots is fresh with them. -/
theorem Ctx.RootFresh.addWits {Δ : Ctx} {e : ℕ} (he : Δ.RootFresh (.free e)) :
    ∀ (R : WitReal), (∀ t ∈ R, t.2.2 ≠ e) → (Δ.addWits R).RootFresh (.free e)
  | [], _ => he
  | (_, Y, u) :: R, hne =>
      (Ctx.RootFresh.addWits he R fun t ht => hne t (List.mem_cons_of_mem _ ht)).addWit
        (fun h => hne (_, Y, u) List.mem_cons_self (Root.free.inj h).symm) Y

/-- The head witness root is fresh where it is declared. -/
theorem WitReal.Fresh.head {Δ : Ctx} {y : VarSymb} {Y : VarType} {u : ℕ} {R : WitReal}
    (h : WitReal.Fresh Δ ((y, Y, u) :: R)) : (Δ.addWits R).RootFresh (.free u) :=
  (h.1 _ List.mem_cons_self).addWits R fun t ht e => by
    have hn := (List.nodup_cons.mp h.2).1
    exact hn (List.mem_map.mpr ⟨t, ht, e⟩)

theorem Ctx.le_addWits (Δ : Ctx) : ∀ (R : WitReal), R.Fresh Δ → Δ.Le (Δ.addWits R)
  | [], _ => Ctx.Le.refl Δ
  | (_, Y, _) :: R, hR => (Ctx.le_addWits Δ R hR.tail).trans (Ctx.le_addWit hR.head Y)

/-- The context with the witness roots is presented. -/
noncomputable def Ctx.addWitsPres (Δ : Ctx) [h : Δ.Presented] :
    (R : WitReal) → R.Fresh Δ → (Δ.addWits R).Presented
  | [], _ => h
  | (_, Y, u) :: R, hR => Ctx.Presented.witAt (Ctx.addWitsPres Δ R hR.tail) u hR.head Y

/-- A root fresh with the witness roots differs from them, with arrow witnesses in force. -/
theorem Ctx.RootFresh.ne_addWits {Δ : Ctx} {e : ℕ} (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) :
    ∀ (R : WitReal), R.Fresh Δ → (Δ.addWits R).RootFresh (.free e) →
      ∀ t ∈ R, t.2.2 ≠ e
  | [], _, _, _, ht => by cases ht
  | (y, Y, u) :: R, hR, h, t, ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · intro he
        have := h.wit (.root (.free u)) (by rw [← he]; rfl)
        change ((Δ.addWits R).addWit u Y).wit _ = none at this
        rw [Ctx.addWit_wit_of hO hk hR.head] at this
        cases this
      · exact Ctx.RootFresh.ne_addWits hO hk R hR.tail
          (h.of_le (Ctx.le_addWit hR.head Y)) t ht

omit [ModalSys] in
/-- The witness roots stay fresh over a base with a fresh name declared. -/
theorem WitReal.Fresh.insert {Δ : Ctx} {e : ℕ} {R : WitReal} (hR : R.Fresh Δ)
    (hne : ∀ t ∈ R, t.2.2 ≠ e) (Y : VarType) : R.Fresh (Δ.insert (.free e) Y) :=
  ⟨fun t ht => (hR.1 t ht).insert_ne (fun h => hne t ht (Root.free.inj h).symm) Y, hR.2⟩

/-- Weakening the base weakens the context with the witness roots. -/
theorem Ctx.Le.addWits {Δ Δ' : Ctx} (hle : Δ.Le Δ') :
    ∀ (R : WitReal), R.Fresh Δ → R.Fresh Δ' → (Δ.addWits R).Le (Δ'.addWits R)
  | [], _, _ => hle
  | (_, Y, u) :: R, hR, hR' => by
      have ih := Ctx.Le.addWits hle R hR.tail hR'.tail
      refine ⟨fun v T hv => ?_, fun z Z hz => ?_, ih.home⟩
      · change ((Δ'.addWits R).addWit u Y) v = some T
        change ((Δ.addWits R).addWit u Y) v = some T at hv
        by_cases h₁ : v.rt = .free u
        · rw [Ctx.addWit_apply, if_pos h₁] at hv; cases hv
        · rw [Ctx.addWit_ty_ne h₁] at hv ⊢; exact ih v T hv
      change ((Δ'.addWits R).addWit u Y).wit z = some Z
      change ((Δ.addWits R).addWit u Y).wit z = some Z at hz
      rcases Ctx.addWit_wit hz with hz | ⟨rfl, rfl⟩
      · by_cases hrt : z.rt = .free u
        · rw [hR.head.wit z hrt] at hz
          cases hz
        · rw [Ctx.addWit_wit_ne _ hrt]
          exact ih.wit z Z hz
      · change (if _ then _ else _) = _
        change (if _ then _ else _) = _ at hz
        rw [if_pos (show (VarSymb.root (.free u)).rt = .free u from rfl)] at hz ⊢
        exact hz

/-! ## The witnesses' side conditions -/

/-- **Nothing else reaches a witness's paths**: no declared address and no other witness of `Γ`
    extends to `y.ext q` for a witness path `q` — `Ctx.ContentFree`, and `y` itself. -/
def Ctx.WitFree (Γ : Ctx) (y : VarSymb) : Prop :=
  ∀ w, ((∃ T, Γ.ref w = some T) ∨ ((∃ Y, Γ.wit w = some Y) ∧ w ≠ y)) →
    ∀ p q, WitPath q → w.ext p ≠ y.ext q

theorem Ctx.WitFree.contentFree {Γ : Ctx} {y : VarSymb} (h : Γ.WitFree y) : Γ.ContentFree y :=
  fun w hw p q => h w hw p (.dia :: q) trivial

theorem Ctx.WitFree.landsFree_ren {Γ : Ctx} {y : VarSymb} (h : Γ.WitFree y) {Δ : Ctx}
    (z : VarSymb) : Γ.LandsFree y (WitE.ren (σ := σ) (Δ := Δ) z) :=
  fun w hw p q hq => h w hw p q hq

theorem Ctx.WitFree.insert {Γ : Ctx} {y : VarSymb} (h : Γ.WitFree y) {c : ℕ}
    (hc : Γ.RootFresh (.free c)) {X : VarType} (hy : Γ.wit y = some X) (Y : VarType) :
    (Γ.insert (.free c) Y).WitFree y := by
  have hyc : y.rt ≠ .free c := fun e => by rw [hc.wit y e] at hy; cases hy
  intro w hw p q hq he
  by_cases hwc : w.rt = .free c
  · have e := congrArg VarSymb.rt he
    rw [VarSymb.ext_rt, VarSymb.ext_rt, hwc] at e
    exact hyc e.symm
  · rcases hw with ⟨T, hT⟩ | hw
    · rw [Ctx.ref_insert_ne Y hwc] at hT
      exact h w (.inl ⟨T, hT⟩) p q hq he
    · exact h w (.inr ⟨hw.1.imp fun _ h => Ctx.insert_wit_some h, hw.2⟩) p q hq he

/-- The realisation's witnesses are witnesses of `Γ`, each free of other declarations. -/
def WitReal.OK (Γ : Ctx) (R : WitReal) : Prop :=
  ∀ t ∈ R, Γ.wit t.1 = some t.2.1 ∧ Γ.WitFree t.1

theorem WitReal.OK.tail {Γ : Ctx} {t : VarSymb × VarType × ℕ} {R : WitReal}
    (h : WitReal.OK Γ (t :: R)) : R.OK Γ := fun t' ht' => h t' (List.mem_cons_of_mem _ ht')

theorem WitReal.OK.insert {Γ : Ctx} {R : WitReal} (h : R.OK Γ) {c : ℕ}
    (hc : Γ.RootFresh (.free c)) (Y : VarType) : R.OK (Γ.insert (.free c) Y) :=
  fun t ht => ⟨(Ctx.le_insert hc.rf Y).wit _ _ (h t ht).1, (h t ht).2.insert hc (h t ht).1 Y⟩

theorem WitReal.OK.witsOK {Γ : Ctx} {R : WitReal} (h : R.OK Γ) : Γ.WitsOK (WitReal.wits R) := by
  intro yY hm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  exact ⟨(h t ht).1, (h t ht).2.contentFree⟩

/-! ## The translation with the witness roots -/

namespace Subst

/-- ⭐**The translation with the witness roots**: `θ₀` weakened, each realised witness sent to its
    root. -/
noncomputable def buildR {Δ : Ctx} (θ₀ : Subst σ Δ) :
    (R : WitReal) → R.Fresh Δ → Subst σ (Δ.addWits R)
  | [], _ => θ₀
  | (y, Y, u) :: R, hR => ((buildR θ₀ R hR.tail).mono (Ctx.le_addWit hR.head Y)).updWit y
      (.ren (.root (.free u)))

/-- Adding witness roots keeps the home. -/
theorem _root_.V12M.Ctx.addWits_home (Δ : Ctx) : ∀ R : WitReal, (Δ.addWits R).home = Δ.home
  | [] => rfl
  | _ :: R => Ctx.addWits_home Δ R

/-- ⭐**The realising substitution has its base's homes**: it only weakens along witness roots,
    which keep the home. -/
theorem buildR_home {Δ : Ctx} (θ₀ : Subst σ Δ) : ∀ (R : WitReal) (hR : R.Fresh Δ)
    (hU : ModalSys.upOn = true), HEq ((buildR θ₀ R hR).home hU) (θ₀.home hU)
  | [], _, _ => HEq.rfl
  | (_, Y, _) :: R, hR, hU =>
      (Subst.mono_home_self (buildR θ₀ R hR.tail) (Ctx.le_addWit hR.head Y) rfl hU).trans
        (buildR_home θ₀ R hR.tail hU)

/-- Its index map. -/
noncomputable def buildIdx (σ : Signature) {Δ : Ctx} (ι₀ : VarSymb → VarSymb) :
    (R : WitReal) → R.Fresh Δ → VarSymb → VarSymb
  | [], _ => ι₀
  | (y, Y, u) :: R, hR => updIdx (buildIdx σ ι₀ R hR.tail) y
      (WitE.ren (σ := σ) (Δ := (Δ.addWits R).addWit u Y) (.root (.free u)))

theorem ok_buildR (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) {Γ Δ : Ctx}
    {θ₀ : Subst σ Δ} (hθ₀ : Ok Γ θ₀) :
    ∀ (R : WitReal) (hR : R.Fresh Δ), R.OK Γ → Ok Γ (buildR θ₀ R hR)
  | [], _, _ => hθ₀
  | (_, _, _) :: R, hR, hok =>
      ok_updWit (ok_mono (ok_buildR hO hk hθ₀ R hR.tail hok.tail) _)
        (hok _ List.mem_cons_self).1 (Ctx.addWit_wit_of hO hk hR.head)

theorem coh_buildR (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) {Γ Δ : Ctx}
    {ι₀ : VarSymb → VarSymb} {θ₀ : Subst σ Δ} (hθ₀ : Ok Γ θ₀) (hc₀ : Coh ι₀ Γ θ₀) :
    ∀ (R : WitReal) (hR : R.Fresh Δ), R.OK Γ →
      Coh (buildIdx σ ι₀ R hR) Γ (buildR θ₀ R hR)
  | [], _, _ => hc₀
  | (_, _, _) :: R, hR, hok =>
      coh_updWit (ok_mono (ok_buildR hO hk hθ₀ R hR.tail hok.tail) _)
        (coh_mono (coh_buildR hO hk hθ₀ hc₀ R hR.tail hok.tail) _)
        (hok _ List.mem_cons_self).1 (hok _ List.mem_cons_self).2.contentFree
        (Ctx.addWit_wit_of hO hk hR.head) ((hok _ List.mem_cons_self).2.landsFree_ren _)

/-- No witness entry is a content read at a witness (`.tm`). -/
def NoTm {Δ : Ctx} (θ : Subst σ Δ) : Prop :=
  ∀ y, (θ.wit y).isWit = true → ∃ w, θ.wit y = .ren w

theorem NoTm.mono {Δ Δ' : Ctx} {θ : Subst σ Δ} (h : θ.NoTm) (hle : Δ.Le Δ') :
    (θ.mono hle).NoTm := fun y hy => by
  change ((θ.wit y).mono hle).isWit = true at hy
  rw [WitE.isWit_mono] at hy
  obtain ⟨w, hw⟩ := h y hy
  exact ⟨w, by change (θ.wit y).mono hle = _; rw [hw]; rfl⟩

theorem NoTm.updWit {Δ : Ctx} {θ : Subst σ Δ} (h : θ.NoTm) (y : VarSymb) (z : VarSymb) :
    (θ.updWit y (.ren z)).NoTm := fun y' hy => by
  by_cases e : y' = y
  · subst e
    exact ⟨z, updWit_wit_self _ _ _⟩
  · rw [updWit_wit_ne _ _ e] at hy ⊢
    exact h y' hy

theorem NoTm.buildR {Δ : Ctx} {θ₀ : Subst σ Δ} (h : θ₀.NoTm) :
    ∀ (R : WitReal) (hR : R.Fresh Δ), (buildR θ₀ R hR).NoTm
  | [], _ => h
  | (y, _, _) :: R, hR => ((NoTm.buildR h R hR.tail).mono _).updWit y _

/-! ## Agreeing translations -/

theorem sim_rfl {Γ Δ : Ctx} (θ : Subst σ Δ) : Sim Γ θ θ :=
  sim_of (fun _ _ _ _ => .refl _) (fun _ _ _ _ => .refl _)

theorem Sim.mono' {Γ Δ Δ' : Ctx} {θ θ' : Subst σ Δ} (h : Sim Γ θ θ') (hle : Δ.Le Δ') :
    Sim Γ (θ.mono hle) (θ'.mono hle) := by
  refine { ty := fun v T hv => ?_, wit := fun hO y X hy => (h.wit hO y X hy).mono hle }
  rw [at_mono, at_mono]
  exact (h.ty v T hv).mono hle

theorem Sim.updWit' {Γ Δ : Ctx} {θ θ' : Subst σ Δ} (h : Sim Γ θ θ') (y : VarSymb)
    {e e' : WitE σ Δ} (he : ∀ X, Γ.wit y = some X → WitE.Sim X e e') :
    Sim Γ (θ.updWit y e) (θ'.updWit y e') := by
  refine { ty := fun v T hv => ?_, wit := fun hO y' X hy' => ?_ }
  · rw [at_updWit, at_updWit]
    exact h.ty v T hv
  · by_cases ey : y' = y
    · subst ey
      rw [updWit_wit_self, updWit_wit_self]
      exact he X hy'
    · rw [updWit_wit_ne _ _ ey, updWit_wit_ne _ _ ey]
      exact h.wit hO y' X hy'

theorem sim_buildR_congr {Γ Δ : Ctx} {θ θ' : Subst σ Δ} (h : Sim Γ θ θ') :
    ∀ (R : WitReal) (hR : R.Fresh Δ), Sim Γ (buildR θ R hR) (buildR θ' R hR)
  | [], _ => h
  | (y, _, _) :: R, hR => ((sim_buildR_congr h R hR.tail).mono' _).updWit' y fun _ _ => .refl _

/-- Weakening the base and building commute. -/
theorem sim_buildR_mono {Γ Δ Δ' : Ctx} (θ₀ : Subst σ Δ) (h₀ : Δ.Le Δ') :
    ∀ (R : WitReal) (hR : R.Fresh Δ) (hR' : R.Fresh Δ'),
      Sim Γ ((buildR θ₀ R hR).mono (Ctx.Le.addWits h₀ R hR hR')) (buildR (θ₀.mono h₀) R hR')
  | [], _, _ => sim_rfl _
  | (y, Y, u) :: R, hR, hR' => by
      have ih := sim_buildR_mono (Γ := Γ) θ₀ h₀ R hR.tail hR'.tail
      refine ⟨fun v T hv => ?_, fun hO y' X hy' => ?_⟩
      · change SubE.Sim T (((((buildR θ₀ R hR.tail).mono _).updWit y _).mono _).at v)
          ((((buildR (θ₀.mono h₀) R hR'.tail).mono _).updWit y _).at v)
        rw [at_mono, at_updWit, at_updWit, at_mono, at_mono, SubE.mono_mono]
        have e := (ih.ty v T hv).mono (Ctx.le_addWit hR'.head Y)
        rw [at_mono, SubE.mono_mono] at e
        exact e
      · change WitE.Sim X ((((buildR θ₀ R hR.tail).mono _).updWit y _).wit y' |>.mono _)
          ((((buildR (θ₀.mono h₀) R hR'.tail).mono _).updWit y _).wit y')
        by_cases ey : y' = y
        · subst ey
          rw [updWit_wit_self, updWit_wit_self]
          exact .refl _
        · rw [updWit_wit_ne _ _ ey, updWit_wit_ne _ _ ey]
          change WitE.Sim X ((((buildR θ₀ R hR.tail).wit y').mono _).mono _)
            (((buildR (θ₀.mono h₀) R hR'.tail).wit y').mono _)
          rw [WitE.mono_mono]
          have e := (ih.wit hO y' X hy').mono (Ctx.le_addWit hR'.head Y)
          change WitE.Sim X ((((buildR θ₀ R hR.tail).wit y').mono _).mono _) _ at e
          rw [WitE.mono_mono] at e
          exact e

end Subst

theorem Ctx.SlotsFrom.addWits {Δ : Ctx} {d : ℕ} (h : Δ.SlotsFrom d) :
    ∀ R : WitReal, (Δ.addWits R).SlotsFrom d
  | [] => h
  | (_, Y, u) :: R => (Ctx.SlotsFrom.addWits h R).addWit u Y

theorem Subst.at_buildR {Δ : Ctx} (θ₀ : Subst σ Δ) :
    ∀ (R : WitReal) (hR : R.Fresh Δ) (v : VarSymb),
      (Subst.buildR θ₀ R hR).at v = (θ₀.at v).mono (Ctx.le_addWits Δ R hR)
  | [], _, v => (SubE.mono_refl _ _).symm
  | (y, Y, u) :: R, hR, v => by
      change ((((Subst.buildR θ₀ R hR.tail).mono _).updWit y _).at v) = _
      rw [Subst.at_updWit, Subst.at_mono, Subst.at_buildR θ₀ R hR.tail v, SubE.mono_mono]

theorem WitE.Sim.symm {Δ : Ctx} {X : VarType} {e e' : WitE σ Δ} (h : WitE.Sim X e e') :
    WitE.Sim X e' e := by
  cases h with
  | refl => exact .refl _
  | eta_ren w h => exact .ren_eta w h
  | ren_eta w h => exact .eta_ren w h

theorem Subst.Sim.symm {Γ Δ : Ctx} {θ θ' : Subst σ Δ} (h : Subst.Sim Γ θ θ') :
    Subst.Sim Γ θ' θ :=
  { ty := fun v T hv => (h.ty v T hv).symm, wit := fun hO y X hy => (h.wit hO y X hy).symm }

/-! ## The child side -/

/-- ⭐**Reading the witness roots away** (docs §12.57, step 3 (C4)).  A refutation over the context
    with the witness roots, from the translation of `ψ` (each realised witness sent to its root)
    and the `Δ`-hypotheses `N`, gives a refutation over `Δ` from the translation of `ψ`'s case split
    over the witnesses.  Outermost root first: read absent, and at a fresh name (weakened in under
    the roots); `Proof.fillWit`, lemmas (b) and (a), the induction hypothesis, `ex_elim`. -/
noncomputable def Proof.realWits (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) :
    (R : WitReal) → {Γ : Ctx} → [Γ.Presented] → {Δ : Ctx} → [Δ.Presented] →
    (hR : R.Fresh Δ) → (hok : R.OK Γ) → {ι₀ : VarSymb → VarSymb} → (θ₀ : Subst σ Δ) →
    (hθ₀ : Subst.Ok Γ θ₀) → (hc₀ : Subst.Coh ι₀ Γ θ₀) → θ₀.NoTm →
    (N : List (WFF σ Δ 0)) → (ψ : WFF σ Γ 0) →
    Proof σ (Δ.addWits R)
      (WFF.subst (Subst.buildIdx σ ι₀ R hR) (Subst.buildR θ₀ R hR)
        (Subst.ok_buildR hO hk hθ₀ R hR hok) (Subst.coh_buildR hO hk hθ₀ hc₀ R hR hok)
        Ctx.NoSlots.slots ((Ctx.NoSlots.slots (Γ := Δ)).addWits R) ψ ::
        N.map (WFF.mono (Ctx.le_addWits Δ R hR))) .bot →
    Proof σ Δ (WFF.subst ι₀ θ₀ hθ₀ hc₀ Ctx.NoSlots.slots Ctx.NoSlots.slots
      (WFF.split Γ (WitReal.wits R) hok.witsOK ψ) :: N) .bot
  | [], Γ, _, Δ, _, hR, hok, ι₀, θ₀, hθ₀, hc₀, _, N, ψ, p => by
      have e : N.map (WFF.mono (Ctx.le_addWits Δ [] hR)) = N := by
        rw [show N.map (WFF.mono (Ctx.le_addWits Δ [] hR)) = N.map id from
          List.map_congr_left fun φ _ => WFF.mono_refl _ φ, List.map_id]
      exact Proof.castHyps (congrArg (_ :: ·) e) p
  | (y, Y, u) :: R, Γ, _, Δ, _, hR, hok, ι₀, θ₀, hθ₀, hc₀, hNT, N, ψ, p => by
      have hu := hR.head
      have hy := (hok _ List.mem_cons_self).1
      have hwf := (hok _ List.mem_cons_self).2
      have hcf := hwf.contentFree
      have hB := Subst.ok_buildR hO hk hθ₀ R hR.tail hok.tail
      have hcB := Subst.coh_buildR hO hk hθ₀ hc₀ R hR.tail hok.tail
      letI : (Δ.addWits R).Presented := Ctx.addWitsPres Δ R hR.tail
      have hNTB := Subst.NoTm.buildR hNT R hR.tail
      have hmapN : ∀ {Δ₁ Δ₂ Δ₃ : Ctx} (h₁ : Δ₁.Le Δ₂) (h₂ : Δ₂.Le Δ₃) (L : List (WFF σ Δ₁ 0)),
          L.map (WFF.mono (h₁.trans h₂)) = (L.map (WFF.mono h₁)).map (WFF.mono h₂) := by
        intro _ _ _ h₁ h₂ L
        rw [List.map_map]
        exact List.map_congr_left fun φ _ => (WFF.mono_mono h₁ h₂ φ).symm
      refine .or_elim (Proof.lookup List.mem_cons_self) ?_ ?_
      · -- absent
        have q₁ := Proof.fillWit (Δ := Δ.addWits R) hu (e := .absent) trivial [_] (φ := .bot)
          (Proof.castHyps (congrArg (_ :: ·) (hmapN (Ctx.le_addWits Δ R hR.tail)
            (Ctx.le_addWit hu Y) N)) p)
        have e₁ := WFF.fillWit_subst hO hk hu (Subst.buildR θ₀ R hR.tail) hB hcB hy hcf
          (hwf.landsFree_ren _) (fun y' _ h => hNTB y' h) (e := .absent) trivial
          (Ctx.landsFree_of_contentFree hcf rfl) Ctx.NoSlots.slots
          ((Ctx.NoSlots.slots (Γ := Δ)).addWits R) ψ
        have e₂ := WFF.subst_setWit_comp (Ctx.Le.refl Γ) (Subst.buildR θ₀ R hR.tail) hB hcB hy hcf
          (fun _ hw => Ctx.landsFree_of_contentFree hcf hw) (e := .absent) trivial rfl
          Ctx.NoSlots.slots Ctx.NoSlots.slots ((Ctx.NoSlots.slots (Γ := Δ)).addWits R) ψ
        have q₂ := Proof.castHyps (congrArg (· :: _) (e₁.trans e₂.symm)) q₁
        exact Proof.ofSubset (fun φ h => by
            rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
          (Proof.realWits hO hk R hR.tail hok.tail θ₀ hθ₀ hc₀ hNT N _ q₂)
      · -- present, at a fresh name `e` weakened in under the witness roots
        have hc : Γ.RootFresh (.free (Ctx.Presented.bound Γ)) := Ctx.Presented.fresh_bound _ le_rfl
        letI : (Γ.insert (.free (Ctx.Presented.bound Γ)) Y).Presented :=
          Ctx.Presented.insertFree inferInstance _ hc Y
        letI : (Δ.addWits ((y, Y, u) :: R)).Presented := Ctx.addWitsPres Δ _ hR
        have he' : (Δ.addWits ((y, Y, u) :: R)).RootFresh
            (.free (Ctx.Presented.bound (Δ.addWits ((y, Y, u) :: R)))) :=
          Ctx.Presented.fresh_bound _ le_rfl
        generalize Ctx.Presented.bound (Δ.addWits ((y, Y, u) :: R)) = e at he'
        have he := he'.of_le (Ctx.le_addWits Δ _ hR)
        have hR' := hR.insert (Ctx.RootFresh.ne_addWits hO hk _ hR he') Y
        have h₀ := Ctx.le_insert he.rf Y
        letI : (Δ.insert (.free e) Y).Presented := Ctx.Presented.insertFree inferInstance _ he Y
        letI := Ctx.addWitsPres (Δ.insert (.free e) Y) _ hR'
        letI := Ctx.addWitsPres (Δ.insert (.free e) Y) R hR'.tail
        have hL := Ctx.Le.addWits h₀ _ hR hR'
        -- weaken, and rebuild the translation over the larger base
        have hθ' := Subst.ok_mono hθ₀ h₀
        have hc' := Subst.coh_mono hc₀ h₀
        have eH : WFF.mono hL (WFF.subst (Subst.buildIdx σ ι₀ _ hR) (Subst.buildR θ₀ _ hR)
            (Subst.ok_buildR hO hk hθ₀ _ hR hok) (Subst.coh_buildR hO hk hθ₀ hc₀ _ hR hok)
            Ctx.NoSlots.slots ((Ctx.NoSlots.slots (Γ := Δ)).addWits _) ψ) =
            WFF.subst (Subst.buildIdx σ ι₀ _ hR') (Subst.buildR (θ₀.mono h₀) _ hR')
            (Subst.ok_buildR hO hk hθ' _ hR' hok) (Subst.coh_buildR hO hk hθ' hc' _ hR' hok)
            Ctx.NoSlots.slots ((Ctx.NoSlots.slots (Γ := Δ.insert (.free e) Y)).addWits _) ψ := by
          rw [WFF.mono_subst]
          exact WFF.subst_congr _ _ _ _ _ _ _ _ (Subst.sim_buildR_mono θ₀ h₀ _ hR hR') ψ
            (Subst.SimHomes.of_eq fun hU => eq_of_heq
              ((Subst.mono_home_self _ hL ((Ctx.addWits_home _ _).trans
                (Ctx.addWits_home Δ _).symm) hU).trans
              ((Subst.buildR_home θ₀ _ hR hU).trans
              ((Subst.mono_home_self θ₀ h₀ rfl hU).symm.trans
              (Subst.buildR_home _ _ hR' hU).symm))))
        have eN : (N.map (WFF.mono (Ctx.le_addWits Δ _ hR))).map (WFF.mono hL) =
            ((N.map (WFF.mono h₀)).map (WFF.mono (Ctx.le_addWits (Δ.insert (.free e) Y) R
              hR'.tail))).map (WFF.mono (Ctx.le_addWit hR'.head Y)) := by
          simp only [List.map_map]
          exact List.map_congr_left fun φ _ => by
            simp only [Function.comp, WFF.mono_mono]
        have pm := Proof.castHyps (by rw [List.map_cons, eH, eN]) (Proof.mono hL p)
        -- read the outermost root at the name
        have hB' := Subst.ok_buildR hO hk hθ' R hR'.tail hok.tail
        have hcB' := Subst.coh_buildR hO hk hθ' hc' R hR'.tail hok.tail
        have hwt : ((Δ.insert (.free e) Y).addWits R).ref (.root (.free e)) = some Y :=
          (Ctx.le_addWits _ R hR'.tail).ref (Ctx.ref_insert_root Δ (.free e) Y)
        have q₁ := Proof.fillWit (Δ := (Δ.insert (.free e) Y).addWits R) hR'.head
          (e := .val (Term.eta (.root (.free e)) Y hwt)) rfl [_] (φ := .bot) pm
        have e₁ := WFF.fillWit_subst hO hk hR'.head (Subst.buildR (θ₀.mono h₀) R hR'.tail) hB'
          hcB' hy hcf (hwf.landsFree_ren _)
          (fun y' _ h => Subst.NoTm.buildR (hNT.mono h₀) R hR'.tail y' h)
          (e := .val (Term.eta (.root (.free e)) Y hwt)) rfl
          (Ctx.landsFree_of_contentFree hcf rfl) Ctx.NoSlots.slots
          ((Ctx.NoSlots.slots (Γ := Δ.insert (.free e) Y)).addWits R) ψ
        -- the same as reading the parent's witness at `c`, then translating with `c ↦ e`
        have hθP := Subst.ok_rename hθ₀ Y he.rf (u := Ctx.Presented.bound Γ)
        have hcP := Subst.coh_rename hθ₀ hc₀ hc Y he.rf
        have hNTP : (θ₀.rename (Ctx.Presented.bound Γ) e Y he.rf).NoTm := hNT.mono h₀
        have hokP := hok.tail.insert hc Y
        have hBP := Subst.ok_buildR hO hk hθP R hR'.tail hokP
        have hcBP := Subst.coh_buildR hO hk hθP hcP R hR'.tail hokP
        have e₂ := WFF.subst_setWit_comp (Ctx.le_insert hc.rf Y)
          (Subst.buildR (θ₀.rename (Ctx.Presented.bound Γ) e Y he.rf) R hR'.tail) hBP hcBP hy
          hcf (fun _ hw => Ctx.landsFree_of_contentFree hcf hw)
          (e := .val (Term.freeEta (σ := σ) (Γ := Γ) _ Y)) rfl rfl Ctx.NoSlots.slots
          Ctx.NoSlots.slots ((Ctx.NoSlots.slots (Γ := Δ.insert (.free e) Y)).addWits R) ψ
        have hat : (Subst.buildR (θ₀.rename (Ctx.Presented.bound Γ) e Y he.rf) R hR'.tail).at
            (.root (.free (Ctx.Presented.bound Γ))) = .ren (.root (.free e)) := by
          rw [Subst.at_buildR]
          change SubE.mono _ (θ₀.rename _ e Y he.rf (.root (.free _))) = _
          rw [Subst.rename_root]
          rfl
        have hs := Term.subst_eta_renAt _ hBP hcBP Y (.root (.free (Ctx.Presented.bound Γ)))
          (.root (.free e)) (Ctx.ref_insert_root Γ _ Y) hwt hat
        have q₂ : Proof σ ((Δ.insert (.free e) Y).addWits R)
            (WFF.subst (Subst.buildIdx σ (VarSymb.renameIdx ι₀ (Ctx.Presented.bound Γ) e) R
              hR'.tail) (Subst.buildR (θ₀.rename (Ctx.Presented.bound Γ) e Y he.rf) R hR'.tail)
              hBP hcBP Ctx.NoSlots.slots ((Ctx.NoSlots.slots (Γ := Δ.insert (.free e) Y)).addWits R)
              (WFF.atVal hc hy hcf ψ) ::
              (N.map (WFF.mono h₀)).map (WFF.mono (Ctx.le_addWits _ R hR'.tail))) .bot := by
          refine Proof.castHyps (congrArg (· :: _) (e₁.trans (Eq.trans ?_ e₂.symm))) q₁
          refine WFF.subst_congr _ _ _ _ _ _ _ _
            (((Subst.sim_buildR_congr (Subst.sim_rename_mono hc Y he.rf) R
              hR'.tail).symm).updWit' y fun _ _ => ?_) ψ
            (Subst.SimHomes.of_eq fun hU => eq_of_heq
              ((Subst.buildR_home _ R hR'.tail hU).trans
                (Subst.buildR_home (θ₀.rename (Ctx.Presented.bound Γ) e Y he.rf) R hR'.tail
                  hU).symm))
          change WitE.Sim _ _ (.val (Term.subst _ _ hBP hcBP (Term.freeEta _ Y)))
          rw [WitE.val_eq_of_sig hs]
          exact .refl _
        have ih := Proof.realWits hO hk R hR'.tail hokP _ hθP hcP hNTP (N.map (WFF.mono h₀))
          (WFF.atVal hc hy hcf ψ) q₂
        -- close the name
        have hb := congrArg (WFF.ex Y) (WFF.subst_bindFree θ₀ hθ₀ hc₀ Ctx.NoSlots.slots
          Ctx.NoSlots.slots hc he Y
          (WFF.split _ (WitReal.wits R) hokP.witsOK (WFF.atVal hc hy hcf ψ)))
        refine Proof.castHyps (congrArg (· :: _) hb.symm)
          (.ex_elim e Y he (Proof.lookup List.mem_cons_self) (Proof.ofSubset (fun φ h => ?_) ih))
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp h
          exact List.mem_cons_of_mem _ (List.mem_map_of_mem
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ₀)))

end V12M
