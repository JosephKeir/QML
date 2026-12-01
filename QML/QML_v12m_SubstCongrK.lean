import QML.QML_v12m_UpComm

/-!
# QML v12m — substitution of formulas of bounded reach depends only on the homes they reach

`WFF.subst_congr` asks two substitutions' homes to agree at every home level of the source
(`SimHomes`).  A formula that returns at most `k` levels out (`φ.upReach ≤ k`) reads only the
first `k`: `WFF.subst_congrK` asks agreement there only (`SimHomesK k`).  In particular an
up-local formula (`upReach = 0`) is substituted alike by substitutions agreeing on their entries
whatever their homes — so it survives a trip through a flat language and back (OB's birth, docs
§12.85).

* `SimHomesCK`, `SimHomesK`: agreement on the first `k` levels; `SimHomes.toK`.
* `simHomesK_push`/`_box`/`_dia`, `SimHomesK.top`/`absent`/`absent'`, `Subst.sim_upK`,
  `simHomesK_up`: the depth-bounded forms of `SubstCongr`'s lemmas.
* ⭐`WFF.subst_congrK`.
-/

namespace V12M

variable [ModalSys]

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- Two home stacks agree on their first `k` levels above `G`, level by level, up to the first
    absent level (`SimHomesC`, bounded). -/
def SimHomesCK : ℕ → (G : Ctx) → {o : Option Ctx} → SubstStack σ o → SubstStack σ o → Prop
  | 0, _, _, _, _ => True
  | _ + 1, _, none, _, _ => True
  | _ + 1, G@⟨_, _, _, _, none, _⟩, some _, st, st' => SimLv G st.top st'.top
  | k + 1, G@⟨_, _, _, _, some G₀, _⟩, some _, st, st' =>
      SimLv G st.top st'.top ∧ (st.top.isSome = true → SimHomesCK k G₀ st.rest st'.rest)

/-- ⭐**Two substitutions' homes agree on the first `k` levels** of the source's homes. -/
def SimHomesK (k : ℕ) (Γ : Ctx) (θ θ' : Subst σ Δ) : Prop :=
  ∀ hU : ModalSys.upOn = true,
    match Γ.home with
    | none => True
    | some G => SimHomesCK k G (θ.home hU) (θ'.home hU)

theorem simHomesCK_of : ∀ (k : ℕ) (G : Ctx) {o : Option Ctx} (st st' : SubstStack σ o),
    SimHomesC G st st' → SimHomesCK k G st st'
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, none, _, _, _ => trivial
  | _ + 1, ⟨_, _, _, _, none, _⟩, some _, _, _, h => h
  | k + 1, ⟨_, _, _, _, some G₀, _⟩, some _, st, st', h =>
      ⟨h.1, fun ht => simHomesCK_of k G₀ st.rest st'.rest (h.2 ht)⟩

/-- Agreement at every level is agreement on the first `k`. -/
theorem SimHomes.toK {Γ : Ctx} {θ θ' : Subst σ Δ} (h : SimHomes Γ θ θ') (k : ℕ) :
    SimHomesK k Γ θ θ' := fun hU => by
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · trivial
  · exact simHomesCK_of k G _ _ (h hU)

/-- Into a view, the homes agree on one more level, the level pushed agreeing as the
    substitutions do. -/
theorem simHomesK_push {Γ : Ctx} {θ θ' : Subst σ Δ} {k : ℕ} (hs : Sim Γ θ θ')
    (hsh : SimHomesK k Γ θ θ') (hU : ModalSys.upOn = true) :
    SimHomesCK (k + 1) Γ (SubstStack.push (some ⟨θ.ty, θ.wit⟩) (θ.home hU))
      (SubstStack.push (some ⟨θ'.ty, θ'.wit⟩) (θ'.home hU)) := by
  have hl : SimLv Γ (some (⟨θ.ty, θ.wit⟩ : SubstLevel σ Δ)) (some ⟨θ'.ty, θ'.wit⟩) :=
    ⟨SimT.congr (θ₁ := θ) (θ₂ := θ') rfl rfl hs.ty, hs.wit⟩
  rcases Γ with ⟨_, _, _, _, _ | G₀, _⟩ <;> rcases Δ with ⟨_, _, _, _, _ | _, _⟩
  · exact hl
  · exact hl
  · exact ⟨hl, fun _ => hsh hU⟩
  · exact ⟨hl, fun _ => hsh hU⟩

theorem simHomesK_box {Γ : Ctx} {θ θ' : Subst σ Δ} {k : ℕ} (hs : Sim Γ θ θ')
    (hsh : SimHomesK k Γ θ θ') : SimHomesK (k + 1) Γ.boxIn θ.box θ'.box :=
  fun hU => simHomesK_push hs hsh hU

theorem simHomesK_dia {Γ : Ctx} {θ θ' : Subst σ Δ} {k : ℕ} (hs : Sim Γ θ θ')
    (hsh : SimHomesK k Γ θ θ') (x ιx : VarSymb) :
    SimHomesK (k + 1) (Γ.diaIn x) (θ.dia x ιx) (θ'.dia x ιx) :=
  fun hU => simHomesK_push hs hsh hU

/-- The top home levels of substitutions agreeing on `k + 1` levels agree, and so do the next
    `k`. -/
theorem SimHomesK.top {Γ : Ctx} {θ θ' : Subst σ Δ} {k : ℕ} (hs : SimHomesK (k + 1) Γ θ θ')
    (hU : ModalSys.upOn = true)
    (hh : Γ.home.isSome = true) {l l' : SubstLevel σ Δ.homeD} (hl : (θ.home hU).topD = some l)
    (hl' : (θ'.home hU).topD = some l') :
    (SimT Γ.homeD l.toSubstA l'.toSubstA ∧
      (ModalSys.Opt = true → ∀ y X, Γ.homeD.wit y = some X → WitE.Sim X (l.wit y) (l'.wit y))) ∧
    (match Γ.homeD.home with
      | none => True
      | some G₀ => SimHomesCK k G₀ (θ.home hU).restD (θ'.home hU).restD) := by
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · cases hh
  rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · cases hl
  have h := hs hU
  change (θ.home hU).top = some l at hl
  change (θ'.home hU).top = some l' at hl'
  rcases G with ⟨_, _, _, _, _ | G₀, _⟩
  · change SimLv _ (θ.home hU).top (θ'.home hU).top at h
    rw [hl, hl'] at h
    exact ⟨h, trivial⟩
  · change SimLv _ (θ.home hU).top (θ'.home hU).top ∧ _ at h
    have hr := h.2 (by rw [hl]; rfl)
    rw [hl, hl'] at h
    exact ⟨h.1, hr⟩

theorem SimHomesK.absent {Γ : Ctx} {θ θ' : Subst σ Δ} {k : ℕ} (hs : SimHomesK (k + 1) Γ θ θ')
    (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true) {l : SubstLevel σ Δ.homeD}
    (hl : (θ.home hU).topD = some l) (hl' : (θ'.home hU).topD = none) : False := by
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · cases hh
  rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · cases hl
  have h := hs hU
  change (θ.home hU).top = some l at hl
  change (θ'.home hU).top = none at hl'
  rcases G with ⟨_, _, _, _, _ | G₀, _⟩
  · change SimLv _ (θ.home hU).top (θ'.home hU).top at h
    rw [hl, hl'] at h
    exact h
  · change SimLv _ (θ.home hU).top (θ'.home hU).top ∧ _ at h
    rw [hl, hl'] at h
    exact h.1

theorem SimHomesK.absent' {Γ : Ctx} {θ θ' : Subst σ Δ} {k : ℕ} (hs : SimHomesK (k + 1) Γ θ θ')
    (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true) {l : SubstLevel σ Δ.homeD}
    (hl : (θ.home hU).topD = none) (hl' : (θ'.home hU).topD = some l) : False := by
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · cases hh
  rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · cases hl'
  have h := hs hU
  change (θ.home hU).top = none at hl
  change (θ'.home hU).top = some l at hl'
  rcases G with ⟨_, _, _, _, _ | G₀, _⟩
  · change SimLv _ (θ.home hU).top (θ'.home hU).top at h
    rw [hl, hl'] at h
    exact h
  · change SimLv _ (θ.home hU).top (θ'.home hU).top ∧ _ at h
    rw [hl, hl'] at h
    exact h.1

/-- ⭐**Substitutions agreeing on their entries and their top home level agree one level out**
    (`sim_up`, reading only the top level). -/
theorem sim_upK {Γ : Ctx} {θ θ' : Subst σ Δ} {k : ℕ} (hs : Sim Γ θ θ')
    (hsh : SimHomesK (k + 1) Γ θ θ') (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hfr hfr' : Δ.UpFresh) (hh : Γ.home.isSome = true)
    {l l' : SubstLevel σ Δ.homeD} (hl : (θ.home hU).topD = some l)
    (hl' : (θ'.home hU).topD = some l') {ι₁ ι₂ : VarSymb → VarSymb}
    (hlo : Ok Γ.homeD l.toSubstA) (hlc : CohL ι₁ Γ.homeD l.toSubstA)
    (hlo' : Ok Γ.homeD l'.toSubstA) (hlc' : CohL ι₂ Γ.homeD l'.toSubstA) :
    Sim Γ.up (θ.up Γ hU hF hfr l) (θ'.up Γ hU hF hfr' l') := by
  obtain ⟨⟨hlT, hlW⟩, -⟩ := hsh.top hU hh hl hl'
  refine sim_of (fun v T hlp hv => ?_) (fun hO y X hy => ?_)
  · rcases Ctx.upFrom_cases (Γ := Γ) (H := Γ.homeD) hv with ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
    · rw [up_ty_shift, up_ty_shift]
      have hlp' := VarSymb.lastProj_of_upShift hlp
      have h₁ := hlT v' T ((Ctx.ref_nonproj _ hlp').trans hv')
      rw [at_nonproj _ hlp', at_nonproj _ hlp'] at h₁
      exact h₁.upShiftE _
    · rw [up_ty_back, up_ty_back]
      exact (hs n _ (Ctx.backTy_ref hn).2).backUp hU hF hfr
  · change (Γ.upFrom Γ.homeD).wit y = some X at hy
    rw [Ctx.upFrom_wit] at hy
    cases hb : y.backOf with
    | some x =>
        rw [hb] at hy
        obtain rfl := VarSymb.eq_of_backOf hb
        rw [up_wit_backW, up_wit_backW]
        exact (hs x _ (Ctx.backWit_ref hy).2).toBackWit hU hF hfr
    | none =>
        rw [hb] at hy
        cases hu : y.upUnshift with
        | none => rw [hu] at hy; cases hy
        | some y₀ =>
            rw [hu, Option.bind_some] at hy
            obtain rfl := VarSymb.eq_upShift_of_upUnshift hu
            rw [up_wit_shift, up_wit_shift]
            split_ifs with ho
            · have hyd : Γ.homeD (.step y₀ .dia) = some X := by
                rcases Γ.homeD.wit_dia y₀ X hy with h | h
                · rw [h] at ho; cases ho
                · exact h
              have ht := hlT (.step y₀ .dia) X ((Ctx.ref_nonproj _ rfl).trans hyd)
              rw [at_nonproj _ rfl, at_nonproj _ rfl] at ht
              exact WitE.Sim.witOpened _ hlo hlc hlo' hlc' hO hy hyd (hlW hO y₀ X hy) ht
            · exact (hlW hO y₀ X hy).upShiftW _

/-- Homes agreeing on `k + 1` levels agree on `k` one level out. -/
theorem simHomesK_up {Γ : Ctx} {θ θ' : Subst σ Δ} {k : ℕ} (hsh : SimHomesK (k + 1) Γ θ θ')
    (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false) (hfr hfr' : Δ.UpFresh)
    (hh : Γ.home.isSome = true) {l l' : SubstLevel σ Δ.homeD} (hl : (θ.home hU).topD = some l)
    (hl' : (θ'.home hU).topD = some l') :
    SimHomesK k Γ.up (θ.up Γ hU hF hfr l) (θ'.up Γ hU hF hfr' l') := by
  obtain ⟨-, hrest⟩ := hsh.top hU hh hl hl'
  intro hU'
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · cases hh
  rcases G with ⟨_, _, _, _, _ | G₀, _⟩
  · trivial
  · exact hrest

end Subst

section CongrK

variable {σ : Signature}

omit [ModalSys] in
theorem upReach_le_left {a b k : ℕ} (h : max a b ≤ k) : a ≤ k := le_trans (le_max_left a b) h

omit [ModalSys] in
theorem upReach_le_right {a b k : ℕ} (h : max a b ≤ k) : b ≤ k :=
  le_trans (le_max_right a b) h

omit [ModalSys] in
theorem upReach_le_succ {a k : ℕ} (h : a - 1 ≤ k) : a ≤ k + 1 := by omega

/-- ⭐**Substitution of a formula of bounded reach depends only on the homes it reaches**:
    `WFF.subst_congr` with agreement on the first `φ.upReach` home levels only. -/
theorem WFF.subst_congrK : {ι ι' : VarSymb → VarSymb} → {Γ Δ : Ctx} → {d d' : ℕ} →
    (θ θ' : Subst σ Δ) → (hθ : Subst.Ok Γ θ) → (hθ' : Subst.Ok Γ θ') →
    (hc : Subst.Coh ι Γ θ) → (hc' : Subst.Coh ι' Γ θ') → (hΓ : Γ.SlotsFrom d) →
    (hΔ : Δ.SlotsFrom d') → (hs : Subst.Sim Γ θ θ') → (k : ℕ) → (φ : WFF σ Γ d) →
    φ.upReach ≤ k → Subst.SimHomesK k Γ θ θ' →
    WFF.subst ι θ hθ hc hΓ hΔ φ = WFF.subst ι' θ' hθ' hc' hΓ hΔ φ
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', _, _, hs, _, .atom ρ, _, _ =>
      congrArg WFF.atom (Rel.subst_congr θ θ' hθ hθ' hc hc' hs ρ)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', _, _, hs, _, .eq t s, _, _ =>
      congrArg₂ WFF.eq (Term.subst_congr_var θ θ' hθ hθ' hc hc' hs t)
        (Term.subst_congr_var θ θ' hθ hθ' hc hc' hs s)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .top, _, _ => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .bot, _, _ => rfl
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .and φ ψ, hk, hsh =>
      congrArg₂ WFF.and
        (WFF.subst_congrK θ θ' hθ hθ' hc hc' hΓ hΔ hs k φ (upReach_le_left hk) hsh)
        (WFF.subst_congrK θ θ' hθ hθ' hc hc' hΓ hΔ hs k ψ (upReach_le_right hk) hsh)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .or φ ψ, hk, hsh =>
      congrArg₂ WFF.or
        (WFF.subst_congrK θ θ' hθ hθ' hc hc' hΓ hΔ hs k φ (upReach_le_left hk) hsh)
        (WFF.subst_congrK θ θ' hθ hθ' hc hc' hΓ hΔ hs k ψ (upReach_le_right hk) hsh)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .imp φ ψ, hk, hsh =>
      congrArg₂ WFF.imp
        (WFF.subst_congrK θ θ' hθ hθ' hc hc' hΓ hΔ hs k φ (upReach_le_left hk) hsh)
        (WFF.subst_congrK θ θ' hθ hθ' hc hc' hΓ hΔ hs k ψ (upReach_le_right hk) hsh)
  | _, _, _, _, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .all T φ, hk, hsh =>
      congrArg (WFF.all T) (WFF.subst_congrK
          (θ.under d d' T hΔ.rf) (θ'.under d d' T hΔ.rf)
        (Subst.ok_under hθ T hΔ.rf) (Subst.ok_under hθ' T hΔ.rf)
        (Subst.coh_under hθ hc hΓ T hΔ.rf) (Subst.coh_under hθ' hc' hΓ T hΔ.rf)
        (hΓ.insert T) (hΔ.insert T) (Subst.sim_under hs T hΔ.rf) k φ hk hsh)
  | _, _, _, _, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .ex T φ, hk, hsh =>
      congrArg (WFF.ex T) (WFF.subst_congrK
          (θ.under d d' T hΔ.rf) (θ'.under d d' T hΔ.rf)
        (Subst.ok_under hθ T hΔ.rf) (Subst.ok_under hθ' T hΔ.rf)
        (Subst.coh_under hθ hc hΓ T hΔ.rf) (Subst.coh_under hθ' hc' hΓ T hΔ.rf)
        (hΓ.insert T) (hΔ.insert T) (Subst.sim_under hs T hΔ.rf) k φ hk hsh)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .box φ, hk, hsh =>
      congrArg WFF.box (WFF.subst_congrK θ.box θ'.box (Subst.ok_box hθ) (Subst.ok_box hθ')
        (Subst.coh_box hθ hc) (Subst.coh_box hθ' hc') hΓ.boxIn hΔ.boxIn (Subst.sim_box hs)
        (k + 1) φ (upReach_le_succ hk) (Subst.simHomesK_box hs hsh))
  | ι, ι', Γ, Δ, _, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .dia x hx φ, hk, hsh => by
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have key : ∀ (y : VarSymb) (_hy : y = ι x) (P : ∃ Y, Δ.ref y = some (.VTypeDia Y))
          (p : Subst.Ok (Γ.diaIn x) (θ'.dia x y)) (q : Subst.Coh ι' (Γ.diaIn x) (θ'.dia x y))
          (hΔy : (Δ.diaIn y).SlotsFrom d'),
          WFF.subst ι θ hθ hc hΓ hΔ (.dia x hx φ) =
            .dia y P (WFF.subst ι' (θ'.dia x y) p q (hΓ.diaIn x) hΔy φ) := by
        intro y hy P p q hΔy
        subst hy
        exact congrArg (WFF.dia (ι x) _) (WFF.subst_congrK
            (θ.dia x (ι x)) (θ'.dia x (ι x))
          (Subst.ok_dia hθ hx hw) p (Subst.coh_dia hθ hc hx) q (hΓ.diaIn x) hΔy
          (Subst.sim_dia hs hw) (k + 1) φ (upReach_le_succ hk)
          (Subst.simHomesK_dia hs hsh x (ι x)))
      exact key (ι' x) (Subst.idx_eq hc hc' hs hx) _ _ _ _
  | ι, ι', Γ, Δ, _, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .optx hO .arrow y hy φ, hk,
      hsh => by
      obtain ⟨X, hX⟩ := hy
      have hsw := hs.wit hO y X hX
      by_cases hwt : (θ.wit y).isWit = true
      · have hwt' : (θ'.wit y).isWit = true := hsw.isWit ▸ hwt
        have hw : (θ.wit y).idxAlong [] = ι y := hc.wit hO y X hX [] (WitE.lands_nil hwt)
            (by up_free)
        have hy' : ι' y = ι y :=
          ((hc'.wit hO y X hX [] (WitE.lands_nil hwt')
              (by up_free)).symm.trans hsw.idx.symm).trans hw
        have key : ∀ (z : VarSymb) (_hz : z = ι y) (P : ∃ Z, Δ.wit z = some Z)
            (p : Subst.Ok (Γ.optIn y) (θ'.optIn y z))
            (q : Subst.Coh ι' (Γ.optIn y) (θ'.optIn y z)) (hΔz : (Δ.optIn z).SlotsFrom d'),
            WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .arrow y ⟨X, hX⟩ φ) =
              .optx hO .arrow z P (WFF.subst ι' (θ'.optIn y z) p q (hΓ.optIn y) hΔz φ) := by
          intro z hz P p q hΔz
          subst hz
          rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ φ hwt]
          exact congrArg (WFF.optx hO .arrow (ι y) _) (WFF.subst_congrK
              (θ.optIn y (ι y))
            (θ'.optIn y (ι y)) (Subst.ok_optIn hθ hO hX hw hwt) p
            (Subst.coh_optIn hθ hc hO hX hwt) q (hΓ.optIn y) hΔz (Subst.sim_optIn hs hO hX hw)
            k φ hk hsh)
        rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ φ hwt']
        exact key (ι' y) hy' _ _ _ _
      · have hwt₀ : (θ.wit y).isWit = false := Bool.eq_false_iff.mpr hwt
        have hwt' : (θ'.wit y).isWit = false := hsw.isWit ▸ hwt₀
        by_cases hv : (θ.wit y).isVal = true
        · have hv' : (θ'.wit y).isVal = true := hsw.isVal ▸ hv
          rw [WFF.subst_optx_val _ _ _ _ _ _ hO y _ φ hwt₀ hv,
            WFF.subst_optx_val _ _ _ _ _ _ hO y _ φ hwt' hv']
          exact WFF.subst_congrK _ _ _ _ _ _ _ _ (Subst.sim_optVal hs hO hX hv) k φ hk hsh
        · have hv₀ : (θ.wit y).isVal = false := Bool.eq_false_iff.mpr hv
          have hv' : (θ'.wit y).isVal = false := hsw.isVal ▸ hv₀
          rw [WFF.subst_optx_absent _ _ _ _ _ _ hO y _ φ hwt₀ hv₀,
            WFF.subst_optx_absent _ _ _ _ _ _ hO y _ φ hwt' hv']
  | _, _, Γ, Δ, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .up hU hh φ, hk, hsh => by
      by_cases hTF : ModalSys.T = false ∧ ModalSys.Four = false
      · cases k with
        | zero => exact absurd hk (by change ¬ φ.upReach + 1 ≤ 0; omega)
        | succ k =>
          have hk' : φ.upReach ≤ k := by
            change φ.upReach + 1 ≤ k + 1 at hk
            omega
          cases hl : (θ.home hU).topD with
          | none =>
              cases hl' : (θ'.home hU).topD with
              | none =>
                  rw [WFF.subst_up_none _ _ _ _ _ hU hh φ hl,
                    WFF.subst_up_none _ _ _ _ _ hU hh φ hl']
              | some l' => exact (Subst.SimHomesK.absent' hsh hU hh hl hl').elim
          | some l =>
              cases hl' : (θ'.home hU).topD with
              | none => exact (Subst.SimHomesK.absent hsh hU hh hl hl').elim
              | some l' =>
                  rw [WFF.subst_up_of _ _ _ _ _ hU hh φ hTF.1 hTF.2 hl,
                    WFF.subst_up_of _ _ _ _ _ hU hh φ hTF.1 hTF.2 hl']
                  obtain ⟨⟨_, hlo, hlc⟩, hrest, -⟩ := Subst.up_data hc hU hh hl
                  obtain ⟨⟨_, hlo', hlc'⟩, hrest', -⟩ := Subst.up_data hc' hU hh hl'
                  exact congrArg (WFF.up hU _) (WFF.subst_congrK _ _ _ _ _ _ _ _
                    (Subst.sim_upK hs hsh hU hTF.2 _ _ hh hl hl' hlo hlc hlo' hlc') k φ hk'
                    (Subst.simHomesK_up hsh hU hTF.2 _ _ hh hl hl'))
      · rw [WFF.subst_up_TF _ _ _ _ _ hU hh φ hTF, WFF.subst_up_TF _ _ _ _ _ hU hh φ hTF]
  | ι, ι', Γ, Δ, _, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .optx hO .ident y hy φ, hk,
      hsh => by
      obtain ⟨X, hX⟩ := hy
      have hr := (Ctx.witT_spec hX).2.2
      have hw : (θ.at y).idxAlong [] = ι y := hc y _ hr [] (by up_free)
      have hy' : ι' y = ι y := Subst.idx_eq hc hc' hs ⟨X, hr⟩
      have key : ∀ (z : VarSymb) (_hz : z = ι y) (P : ∃ Z, Δ.witT z = some Z)
          (p : Subst.Ok (Γ.optInT y) (θ'.optInT y z))
          (q : Subst.Coh ι' (Γ.optInT y) (θ'.optInT y z)) (hΔz : (Δ.optInT z).SlotsFrom d'),
          WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .ident y ⟨X, hX⟩ φ) =
            .optx hO .ident z P (WFF.subst ι' (θ'.optInT y z) p q (hΓ.optInT y) hΔz φ) := by
        intro z hz P p q hΔz
        subst hz
        exact congrArg (WFF.optx hO .ident (ι y) _) (WFF.subst_congrK
            (θ.optInT y (ι y))
          (θ'.optInT y (ι y)) (Subst.ok_optInT hθ hX hw) p (Subst.coh_optInT hθ hc hX) q
          (hΓ.optInT y) hΔz (Subst.sim_optInT hs hX hw) k φ hk hsh)
      exact key (ι' y) hy' _ _ _ _
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', _, _, hs, _, .here hT s t hO, _, _ =>
      WFF.here_congr hT (Term.subst_congr θ θ' hθ hθ' hc hc' hs s)
        (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', _, _, hs, _, .back hB L s t, _, _ =>
      WFF.back_congr hB L (Term.subst_congr θ θ' hθ hθ' hc hc' hs s)
        (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
  | _, _, _, _, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .retS hB S t Φ, hk, hsh =>
      WFF.retS_congr hB S (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
        (WFF.subst_congrK
            (θ.box.under d d' _ hΔ.boxIn.rf) (θ'.box.under d d' _ hΔ.boxIn.rf)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.rf)
          (Subst.ok_under (Subst.ok_box hθ') _ hΔ.boxIn.rf)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.rf)
          (Subst.coh_under (Subst.ok_box hθ') (Subst.coh_box hθ' hc') hΓ.boxIn _ hΔ.boxIn.rf)
          (hΓ.boxIn.insert _) (hΔ.boxIn.insert _)
          (Subst.sim_under (Subst.sim_box hs) _ hΔ.boxIn.rf)
          (k + 1) Φ (upReach_le_succ hk) (Subst.simHomesK_box hs hsh))
  | ι, ι', Γ, Δ, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .retxS hB y hy S t Φ, hk,
      hsh => by
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have key : ∀ (z : VarSymb) (_hz : z = ι y) (P : ∃ Y, Δ.ref z = some (.VTypeDia Y))
          (hΔz : (Δ.diaIn z).SlotsFrom d')
          (p : Subst.Ok ((Γ.diaIn y).insert (.bnd d) S.ty)
            ((θ'.dia y z).under d d' _ hΔz.rf))
          (q : Subst.Coh (VarSymb.shiftSlot ι' d d') ((Γ.diaIn y).insert (.bnd d) S.ty)
            ((θ'.dia y z).under d d' _ hΔz.rf)),
          WFF.subst ι θ hθ hc hΓ hΔ (.retxS hB y hy S t Φ) =
            .retxS hB z P S (Term.subst ι' θ' hθ' hc' t)
              (WFF.subst (VarSymb.shiftSlot ι' d d') ((θ'.dia y z).under d d' _ hΔz.rf) p q
                ((hΓ.diaIn y).insert _) (hΔz.insert _) Φ) := by
        intro z hz P hΔz p q
        subst hz
        exact WFF.retxS_congr hB _ _ S (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
          (WFF.subst_congrK
              _ _ (Subst.ok_under (Subst.ok_dia hθ hy hw) _ hΔz.rf) p
            (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _
              hΔz.rf) q ((hΓ.diaIn y).insert _) (hΔz.insert _)
            (Subst.sim_under (Subst.sim_dia hs hw) _ hΔz.rf) (k + 1) Φ (upReach_le_succ hk)
            (Subst.simHomesK_dia hs hsh y (ι y)))
      exact key (ι' y) (Subst.idx_eq hc hc' hs hy) _ (hΔ.diaIn _) _ _
  | _, _, _, _, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .link hV hF t Φ, hk, hsh =>
      WFF.link_congr hV hF (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
        (WFF.subst_congrK
            (θ.box.under d d' _ hΔ.boxIn.rf) (θ'.box.under d d' _ hΔ.boxIn.rf)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.rf)
          (Subst.ok_under (Subst.ok_box hθ') _ hΔ.boxIn.rf)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.rf)
          (Subst.coh_under (Subst.ok_box hθ') (Subst.coh_box hθ' hc') hΓ.boxIn _ hΔ.boxIn.rf)
          (hΓ.boxIn.insert _) (hΔ.boxIn.insert _)
          (Subst.sim_under (Subst.sim_box hs) _ hΔ.boxIn.rf)
          (k + 1) Φ (upReach_le_succ hk) (Subst.simHomesK_box hs hsh))
  | ι, ι', Γ, Δ, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, k, .linkx hV hF y hy (D := D) t Φ,
      hk, hsh => by
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have key : ∀ (z : VarSymb) (_hz : z = ι y) (P : ∃ Y, Δ.ref z = some (.VTypeDia Y))
          (hΔz : (Δ.diaIn z).SlotsFrom d')
          (p : Subst.Ok ((Γ.diaIn y).insert (.bnd d) D.ty)
            ((θ'.dia y z).under d d' _ hΔz.rf))
          (q : Subst.Coh (VarSymb.shiftSlot ι' d d') ((Γ.diaIn y).insert (.bnd d) D.ty)
            ((θ'.dia y z).under d d' _ hΔz.rf)),
          WFF.subst ι θ hθ hc hΓ hΔ (.linkx hV hF y hy t Φ) =
            .linkx hV hF z P (Term.subst ι' θ' hθ' hc' t)
              (WFF.subst (VarSymb.shiftSlot ι' d d') ((θ'.dia y z).under d d' _ hΔz.rf) p q
                ((hΓ.diaIn y).insert _) (hΔz.insert _) Φ) := by
        intro z hz P hΔz p q
        subst hz
        exact WFF.linkx_congr hV hF _ _ (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
          (WFF.subst_congrK
              _ _ (Subst.ok_under (Subst.ok_dia hθ hy hw) _ hΔz.rf) p
            (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _
              hΔz.rf) q ((hΓ.diaIn y).insert _) (hΔz.insert _)
            (Subst.sim_under (Subst.sim_dia hs hw) _ hΔz.rf) (k + 1) Φ (upReach_le_succ hk)
            (Subst.simHomesK_dia hs hsh y (ι y)))
      exact key (ι' y) (Subst.idx_eq hc hc' hs hy) _ (hΔ.diaIn _) _ _

end CongrK

end V12M
