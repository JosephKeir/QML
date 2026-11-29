import QML.QML_v12m_LeibnizQuant
import QML.QML_v12m_Stages

/-!
# QML v12m — opening a quantifier body at a fresh variable

For Henkin witnesses: the body `ψ` of `∃x ψ` is opened at a fresh free variable `u`
(`WFF.openFree`).  Binding `u` back gives `ψ` (`bindFree_openFree`), so `∃`-elimination applies to
`∃x ψ` itself; and the opened body is the instantiation at the η-expanded variable
(`instantiate_eta_openFree`).

* `WFF.subst_ren`: a substitution renaming every visible address to itself acts as weakening.
-/

namespace V12M

variable [ModalSys]

namespace Subst

variable {σ : Signature} {Δ : Ctx}

theorem ren_under {Γ : Ctx} {θ : Subst σ Δ} (hid : ∀ v T, Γ.ref v = some T → θ.at v = .ren v)
    {d : ℕ} (T : VarType) (h : Δ (.root (.bnd d)) = none) :
    ∀ v U, (Γ.insert (.bnd d) T).ref v = some U → (θ.under d d T h).at v = .ren v :=
  at_ren_of fun v U hlp hv => by
    by_cases hvr : v = .root (.bnd d)
    · subst hvr
      exact if_pos rfl
    · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
      rw [show θ.under d d T h v = (θ v).mono (Ctx.le_insert h T) from if_neg hvr,
        ← Subst.at_nonproj θ hlp, hid v U ((Ctx.ref_nonproj Γ hlp).trans hv')]
      rfl

/-- The renaming fixes every witness too (read only by `◇⁰`). -/
abbrev RenW (Γ : Ctx) (θ : Subst σ Δ) : Prop :=
  ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → θ.wit y = .ren y

theorem renW_box {Γ : Ctx} {θ : Subst σ Δ} (hid : ∀ v T, Γ.ref v = some T → θ.at v = .ren v) :
    RenW Γ.boxIn θ.box := fun _ y _ hy => by
  obtain ⟨_, -, hu⟩ := Ctx.boxIn_wit.mp hy
  change (θ.at y).toWit = _
  rw [hid y _ hu]
  rfl

theorem renW_dia {Γ : Ctx} {θ : Subst σ Δ} (hid : ∀ v T, Γ.ref v = some T → θ.at v = .ren v)
    (x : VarSymb) : RenW (Γ.diaIn x) (θ.dia x x) := fun hO y X hy => by
  change (θ.box.wit y).mono (Ctx.le_boxIn_diaIn Δ x) = _
  rw [renW_box hid hO y X hy]
  rfl

theorem renW_under {Γ : Ctx} {θ : Subst σ Δ} (hw : RenW Γ θ) {d : ℕ} (T : VarType)
    (h : Δ (.root (.bnd d)) = none) : RenW (Γ.insert (.bnd d) T) (θ.under d d T h) :=
  fun hO y X hy => by
    change (θ.wit y).mono (Ctx.le_insert h T) = _
    rw [hw hO y X hy]
    rfl

theorem renW_optIn {Γ : Ctx} {θ : Subst σ Δ} (hw : RenW Γ θ) (y : VarSymb) :
    RenW (Γ.optIn y) (θ.optIn y y) := fun hO y' X hy => by
  change (θ.wit y').mono (Ctx.le_optIn Δ y) = _
  rw [hw hO y' X hy]
  rfl

theorem renW_optInT {Γ : Ctx} {θ : Subst σ Δ} (hw : RenW Γ θ) (y : VarSymb) :
    RenW (Γ.optInT y) (θ.optInT y y) := fun hO y' X hy => by
  change (θ.wit y').mono (Ctx.le_optInT Δ y) = _
  rw [hw hO y' X hy]
  rfl

theorem ren_optInT {Γ : Ctx} {θ : Subst σ Δ} (hid : ∀ v T, Γ.ref v = some T → θ.at v = .ren v)
    {y : VarSymb} {X : VarType} (hy : Γ.witT y = some X) :
    ∀ v U, (Γ.optInT y).ref v = some U → (θ.optInT y y).at v = .ren v :=
  at_ren_of fun v U hlp hv => by
    by_cases hc : v = .step y .at
    · subst hc
      rw [optInT_content, hid y _ (Ctx.witT_spec hy).2.2]
      rfl
    · rw [Ctx.optInT_ne hc] at hv
      rw [optInT_ne θ y hc, ← Subst.at_nonproj θ hlp, hid v U ((Ctx.ref_nonproj Γ hlp).trans hv)]
      rfl

theorem ren_optIn {Γ : Ctx} {θ : Subst σ Δ} (hid : ∀ v T, Γ.ref v = some T → θ.at v = .ren v)
    (hw : RenW Γ θ) (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) :
    ∀ v U, (Γ.optIn y).ref v = some U → (θ.optIn y y).at v = .ren v :=
  at_ren_of fun v U hlp hv => by
    by_cases hc : v = .step y .dia
    · subst hc
      rw [optIn_content, hw hO y X hy]
      rfl
    · rw [Ctx.optIn_ne hc] at hv
      rw [optIn_ne θ y hc, ← Subst.at_nonproj θ hlp, hid v U ((Ctx.ref_nonproj Γ hlp).trans hv)]
      rfl

/-- A home level that renames every address and witness of `G` to itself (present). -/
def RenLv {H : Ctx} (G : Ctx) : Option (SubstLevel σ H) → Prop
  | none => False
  | some l => (∀ v T, G.ref v = some T → l.toSubstA.at v = .ren v) ∧ RenW G l.toSubstA

/-- Every home level above `G` present and a renaming to itself. -/
def RenHomesC : (G : Ctx) → {o : Option Ctx} → SubstStack σ o → Prop
  | _, none, _ => False
  | G@⟨_, _, _, _, none, _⟩, some _, st => RenLv G st.top
  | G@⟨_, _, _, _, some G₀, _⟩, some _, st => RenLv G st.top ∧ RenHomesC G₀ st.rest
termination_by structural G => G

/-- ⭐**The homes of a renaming are renamings** (`⇑` in force; docs §12.67, 3g part 7): what
    `WFF.subst_ren` needs to read `⇑` as weakening. -/
def RenHomes (Γ : Ctx) (θ : Subst σ Δ) : Prop :=
  ∀ hU : ModalSys.upOn = true,
    match Γ.home with
    | none => True
    | some G => RenHomesC G (θ.home hU)

theorem renHomesC_push {Γ : Ctx} {θ : Subst σ Δ} {a : Option (SubstLevel σ Δ)}
    (hl : RenLv Γ a) (hr : RenHomes Γ θ) (hU : ModalSys.upOn = true) :
    RenHomesC Γ (SubstStack.push a (θ.home hU)) := by
  rcases Γ with ⟨_, _, _, _, _ | G₀, _⟩ <;> rcases Δ with ⟨_, _, _, _, _ | _, _⟩
  · exact hl
  · exact hl
  · exact ⟨hl, hr hU⟩
  · exact ⟨hl, hr hU⟩

theorem renHomes_box {Γ : Ctx} {θ : Subst σ Δ}
    (hid : ∀ v T, Γ.ref v = some T → θ.at v = .ren v) (hw : RenW Γ θ) (hr : RenHomes Γ θ) :
    RenHomes Γ.boxIn θ.box := fun hU =>
  renHomesC_push (a := some ⟨θ.ty, θ.wit⟩)
    ⟨fun v T hv => (congrFun (at_congr (θ := (⟨θ.ty, θ.wit⟩ : SubstLevel σ Δ).toSubstA)
      (θ' := θ) rfl) v).trans (hid v T hv), hw⟩ hr hU

theorem renHomes_dia {Γ : Ctx} {θ : Subst σ Δ}
    (hid : ∀ v T, Γ.ref v = some T → θ.at v = .ren v) (hw : RenW Γ θ) (hr : RenHomes Γ θ)
    (x y : VarSymb) : RenHomes (Γ.diaIn x) (θ.dia x y) := fun hU =>
  renHomesC_push (a := some ⟨θ.ty, θ.wit⟩)
    ⟨fun v T hv => (congrFun (at_congr (θ := (⟨θ.ty, θ.wit⟩ : SubstLevel σ Δ).toSubstA)
      (θ' := θ) rfl) v).trans (hid v T hv), hw⟩ hr hU

/-- The top home level of a renaming's homes, a renaming, and the levels above it, renamings. -/
theorem RenHomes.top {Γ : Ctx} {θ : Subst σ Δ} (hr : RenHomes Γ θ) (hU : ModalSys.upOn = true)
    (hh : Γ.home.isSome = true) :
    ∃ l : SubstLevel σ Δ.homeD, (θ.home hU).topD = some l ∧
      (∀ v T, Γ.homeD.ref v = some T → l.toSubstA.at v = .ren v) ∧ RenW Γ.homeD l.toSubstA ∧
      ∀ (hF : ModalSys.Four = false) (hfr : Δ.UpFresh), RenHomes Γ.up (θ.up Γ hU hF hfr l) := by
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · cases hh
  have h := hr hU
  rcases Δ with ⟨_, _, _, _, _ | H, _⟩
  · rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> exact (h : False).elim
  rcases G with ⟨_, _, _, _, _ | G₀, _⟩
  · change RenLv _ (θ.home hU).top at h
    cases ht : (θ.home hU).top with
    | none => rw [ht] at h; exact h.elim
    | some l =>
        rw [ht] at h
        exact ⟨l, ht, h.1, h.2, fun _ _ _ => trivial⟩
  · change RenLv _ (θ.home hU).top ∧ RenHomesC G₀ (θ.home hU).rest at h
    cases ht : (θ.home hU).top with
    | none => rw [ht] at h; exact h.1.elim
    | some l =>
        rw [ht] at h
        exact ⟨l, ht, h.1.1, h.1.2, fun _ _ _ => h.2⟩



/-- The identity's homes rename every home level to itself, over included homes. -/
theorem renHomesC_id : (G H : Ctx) → Ctx.HomeIncl G (some H) →
    RenHomesC G (SubstStack.id σ (some H))
  | ⟨_, _, _, _, none, _⟩, ⟨_, _, _, _, hH, _⟩, _ => by
      rcases hH with _ | _ <;>
        exact ⟨fun v _ _ => (congrFun (at_congr (θ := (SubstLevel.id σ _).toSubstA)
          (θ' := idRen _) rfl) v).trans (at_idRen v), fun _ _ _ _ => rfl⟩
  | ⟨_, _, _, _, some _, _⟩, ⟨_, _, _, _, none, _⟩, hg =>
      (Ctx.HomeIncl.none_false _ (Ctx.HomeIncl.some_iff.mp hg).2.2.2).elim
  | ⟨_, _, _, _, some G₀, _⟩, ⟨_, _, _, _, some H₀, _⟩, hg =>
      ⟨⟨fun v _ _ => (congrFun (at_congr (θ := (SubstLevel.id σ _).toSubstA)
          (θ' := idRen _) rfl) v).trans (at_idRen v), fun _ _ _ _ => rfl⟩,
        renHomesC_id G₀ H₀ (Ctx.HomeIncl.some_iff.mp hg).2.2.2⟩
termination_by structural G => G

/-- ⭐**A substitution with the identity's homes has renaming homes**, over a source included in
    the target. -/
theorem renHomes_of_id {Γ : Ctx} {θ : Subst σ Δ} (hle : Γ.Le Δ)
    (hθ : ∀ hU, HEq (θ.home hU) (SubstStack.id σ Δ.home)) : RenHomes Γ θ := by
  intro hU
  have hr := hle.home hU
  rw [eq_of_heq (hθ hU)]
  replace hr := hr.incl
  revert hr
  cases Γ.home with
  | none => intro _; trivial
  | some G =>
      cases Δ.home with
      | none => intro hr; exact (Ctx.HomeIncl.none_false _ hr).elim
      | some H => intro hr; exact renHomesC_id G H hr

end Subst

theorem Rel.subst_ren {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (hle : Γ.Le Δ)
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hid : ∀ v T, Γ.ref v = some T → θ.at v = .ren v) :
    ∀ {n : ℕ} (ρ : Rel σ Γ n), Rel.subst ι θ hθ hc ρ = Rel.mono hle ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      change Rel.eval (Rel.subst ι θ hθ hc ρ) (Term.subst ι θ hθ hc t) =
        Rel.eval (Rel.mono hle ρ) (Term.mono hle t)
      rw [Rel.subst_ren hle θ hθ hc hid ρ,
        eq_of_heq (Sigma.mk.inj (Term.subst_ren hle θ hθ hc hid t)).2]

/-- ⭐A substitution renaming every visible address to itself acts on formulas as weakening. -/
theorem WFF.subst_ren {σ : Signature} : {ι : VarSymb → VarSymb} → {Γ Δ : Ctx} → {d : ℕ} →
    (hle : Γ.Le Δ) → (θ : Subst σ Δ) → (hθ : Subst.Ok Γ θ) → (hc : Subst.Coh ι Γ θ) →
    (hΓ : Γ.SlotsFrom d) → (hΔ : Δ.SlotsFrom d) →
    (∀ v T, Γ.ref v = some T → θ.at v = .ren v) → (φ : WFF σ Γ d) →
    (_hw : Subst.RenW Γ θ := by wit_triv) →
    (_hTF : ∀ _ : ModalSys.upOn = true, ModalSys.T = false ∧ ModalSys.Four = false := by
      tf_off) →
    (_hr : Subst.RenHomes Γ θ := by renhomes_triv) →
    WFF.subst ι θ hθ hc hΓ hΔ φ = WFF.mono hle φ
  | _, _, _, _, hle, θ, hθ, hc, _, _, hid, .atom ρ, hw, hTF, hr =>
      congrArg WFF.atom (Rel.subst_ren hle θ hθ hc hid ρ)
  | _, _, _, _, hle, θ, hθ, hc, _, _, hid, .eq t s, hw, hTF, hr =>
      congrArg₂ WFF.eq (eq_of_heq (Sigma.mk.inj (Term.subst_ren hle θ hθ hc hid t)).2)
        (eq_of_heq (Sigma.mk.inj (Term.subst_ren hle θ hθ hc hid s)).2)
  | _, _, _, _, _, _, _, _, _, _, _, .top, _, hTF, hr => rfl
  | _, _, _, _, _, _, _, _, _, _, _, .bot, _, hTF, hr => rfl
  | _, _, _, _, hle, θ, hθ, hc, hΓ, hΔ, hid, .and φ ψ, hw, hTF, hr =>
      congrArg₂ WFF.and (WFF.subst_ren (_hTF := hTF) (_hr := hr) hle θ hθ hc hΓ hΔ hid φ hw)
        (WFF.subst_ren (_hTF := hTF) (_hr := hr) hle θ hθ hc hΓ hΔ hid ψ hw)
  | _, _, _, _, hle, θ, hθ, hc, hΓ, hΔ, hid, .or φ ψ, hw, hTF, hr =>
      congrArg₂ WFF.or (WFF.subst_ren (_hTF := hTF) (_hr := hr) hle θ hθ hc hΓ hΔ hid φ hw)
        (WFF.subst_ren (_hTF := hTF) (_hr := hr) hle θ hθ hc hΓ hΔ hid ψ hw)
  | _, _, _, _, hle, θ, hθ, hc, hΓ, hΔ, hid, .imp φ ψ, hw, hTF, hr =>
      congrArg₂ WFF.imp (WFF.subst_ren (_hTF := hTF) (_hr := hr) hle θ hθ hc hΓ hΔ hid φ hw)
        (WFF.subst_ren (_hTF := hTF) (_hr := hr) hle θ hθ hc hΓ hΔ hid ψ hw)
  | _, _, _, _, hle, θ, hθ, hc, hΓ, hΔ, hid, .all T φ, hw, hTF, hr =>
      congrArg (WFF.all T) (WFF.subst_ren (_hTF := hTF) (_hr := hr) (hle.insert _ T) _ _ _ _ _
        (Subst.ren_under hid T hΔ.root) φ (Subst.renW_under hw T hΔ.root))
  | _, _, _, _, hle, θ, hθ, hc, hΓ, hΔ, hid, .ex T φ, hw, hTF, hr =>
      congrArg (WFF.ex T) (WFF.subst_ren (_hTF := hTF) (_hr := hr) (hle.insert _ T) _ _ _ _ _
        (Subst.ren_under hid T hΔ.root) φ (Subst.renW_under hw T hΔ.root))
  | _, _, _, _, hle, θ, hθ, hc, hΓ, hΔ, hid, .box φ, hw, hTF, hr =>
      congrArg WFF.box (WFF.subst_ren (_hTF := hTF) (_hr := Subst.renHomes_box hid hw hr)
          hle.boxIn θ.box _ _ _ _ (Subst.ren_box hid) φ
        (Subst.renW_box hid))
  | ι, Γ, Δ, d, hle, θ, hθ, hc, hΓ, hΔ, hid, .dia x hx φ, hw, hTF, hr => by
      have key : ∀ (y : VarSymb) (_hy : x = y) (P : ∃ Y, Δ.ref y = some (.VTypeDia Y))
          (p : Subst.Ok (Γ.diaIn x) (θ.dia x y)) (q : Subst.Coh ι (Γ.diaIn x) (θ.dia x y))
          (hΔ' : (Δ.diaIn y).SlotsFrom d),
          WFF.dia y P (WFF.subst ι (θ.dia x y) p q (hΓ.diaIn x) hΔ' φ) =
            WFF.mono hle (WFF.dia x hx φ) := by
        intro y hy P p q hΔ'
        subst hy
        exact congrArg (WFF.dia x _)
          (WFF.subst_ren (_hTF := hTF) (_hr := Subst.renHomes_dia hid hw hr x x)
              (hle.diaIn x) (θ.dia x x) p q _ _ (Subst.ren_dia hid x) φ
            (Subst.renW_dia hid x))
      exact key (ι x) (Subst.idx_ren hc hid hx).symm _ _ _ _
  | ι, Γ, Δ, d, hle, θ, hθ, hc, hΓ, hΔ, hid, .optx hO .arrow y hy φ, hw, hTF, hr => by
      obtain ⟨X, hX⟩ := hy
      have hwt : (θ.wit y).isWit = true := by rw [hw hO y X hX]; rfl
      have hιy : ι y = y := by
        have h₁ := hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)
        rw [hw hO y X hX] at h₁
        exact h₁.symm
      have key : ∀ (z : VarSymb) (_hz : y = z) (P : ∃ Z, Δ.wit z = some Z)
          (p : Subst.Ok (Γ.optIn y) (θ.optIn y z)) (q : Subst.Coh ι (Γ.optIn y) (θ.optIn y z))
          (hΔ' : (Δ.optIn z).SlotsFrom d),
          WFF.optx hO .arrow z P (WFF.subst ι (θ.optIn y z) p q (hΓ.optIn y) hΔ' φ) =
            WFF.mono hle (WFF.optx hO .arrow y ⟨X, hX⟩ φ) := by
        intro z hz P p q hΔ'
        subst hz
        exact congrArg (WFF.optx hO .arrow y _)
          (WFF.subst_ren (_hTF := hTF) (_hr := hr)
              (hle.optIn y) (θ.optIn y y) p q _ _ (Subst.ren_optIn hid hw hO hX) φ
            (Subst.renW_optIn hw y))
      rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ φ hwt]
      exact key (ι y) hιy.symm _ _ _ _
  | _, Γ, _, _, hle, θ, hθ, hc, hΓ, hΔ, hid, .up hU hh φ, hw, hTF, hr => by
      obtain ⟨l, hl, hlid, hlw, hrup⟩ := Subst.RenHomes.top hr hU hh
      obtain ⟨⟨_, hlo, hlc⟩, -, -⟩ := Subst.up_data hc hU hh hl
      rw [WFF.subst_up_of _ _ _ _ _ hU hh φ (hTF hU).1 (hTF hU).2 hl]
      refine congrArg (WFF.up hU _) (WFF.subst_ren (_hTF := hTF) (_hr := hrup _ _) (hle.up hU)
        _ _ _ _ _ (Subst.at_ren_of fun v T hlp hv => ?_) φ (fun hO y X hy => ?_))
      · rcases Ctx.upFrom_cases (Γ := Γ) (H := Γ.homeD) hv with ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
        · have hlp' := VarSymb.lastProj_of_upShift hlp
          have e := hlid v' T ((Ctx.ref_nonproj _ hlp').trans hv')
          rw [Subst.at_nonproj _ hlp'] at e
          rw [Subst.up_ty_shift]
          change (l.ty v').upShiftE _ = _
          rw [show l.ty v' = .ren v' from e]
          rfl
        · rw [Subst.up_ty_back, hid n _ (Ctx.backTy_ref hn).2]
          rfl
      · change (Γ.upFrom Γ.homeD).wit y = some X at hy
        rw [Ctx.upFrom_wit] at hy
        cases hb : y.backOf with
        | some x =>
            rw [hb] at hy
            obtain rfl := VarSymb.eq_of_backOf hb
            rw [Subst.up_wit_backW, hid x _ (Ctx.backWit_ref hy).2]
            rfl
        | none =>
            rw [hb] at hy
            cases hu : y.upUnshift with
            | none => rw [hu] at hy; cases hy
            | some y₀ =>
                rw [hu, Option.bind_some] at hy
                obtain rfl := VarSymb.eq_upShift_of_upUnshift hu
                rw [Subst.up_wit_shift_of θ Γ hU (hTF hU).2 _ l hlo hlc hO hy,
                  show l.wit y₀ = .ren y₀ from hlw hO y₀ X hy]
                rfl
  | ι, Γ, Δ, d, hle, θ, hθ, hc, hΓ, hΔ, hid, .optx hO .ident y hy φ, hw, hTF, hr => by
      obtain ⟨X, hX⟩ := hy
      have hrX := (Ctx.witT_spec hX).2.2
      have hιy : ι y = y := by
        have h₁ := hc y _ hrX [] (by up_free)
        rw [hid y _ hrX] at h₁
        exact h₁.symm
      have key : ∀ (z : VarSymb) (_hz : y = z) (P : ∃ Z, Δ.witT z = some Z)
          (p : Subst.Ok (Γ.optInT y) (θ.optInT y z))
          (q : Subst.Coh ι (Γ.optInT y) (θ.optInT y z)) (hΔ' : (Δ.optInT z).SlotsFrom d),
          WFF.optx hO .ident z P (WFF.subst ι (θ.optInT y z) p q (hΓ.optInT y) hΔ' φ) =
            WFF.mono hle (WFF.optx hO .ident y ⟨X, hX⟩ φ) := by
        intro z hz P p q hΔ'
        subst hz
        exact congrArg (WFF.optx hO .ident y _)
          (WFF.subst_ren (_hTF := hTF) (_hr := hr)
              (hle.optInT y) (θ.optInT y y) p q _ _ (Subst.ren_optInT hid hX) φ
            (Subst.renW_optInT hw y))
      exact key (ι y) hιy.symm _ _ _ _
  | _, _, _, _, hle, θ, hθ, hc, _, _, hid, .here hT s t _, hw, hTF, hr =>
      WFF.here_congr hT (Term.subst_ren hle θ hθ hc hid s)
        (Term.subst_ren hle θ hθ hc hid t)
  | _, _, _, _, hle, θ, hθ, hc, _, _, hid, .back hB L s t, hw, hTF, hr =>
      WFF.back_congr hB L (Term.subst_ren hle θ hθ hc hid s)
        (Term.subst_ren hle θ hθ hc hid t)
  | _, _, _, _, hle, θ, hθ, hc, hΓ, hΔ, hid, .retS hB S t Φ, hw, hTF, hr =>
      WFF.retS_congr hB S (Term.subst_ren hle θ hθ hc hid t)
        (WFF.subst_ren (_hTF := hTF) (_hr := Subst.renHomes_box hid hw hr)
            (hle.boxIn.insert _ _) _ _ _ _ _
          (Subst.ren_under (Subst.ren_box hid) _ hΔ.boxIn.root) Φ
          (Subst.renW_under (Subst.renW_box hid) _ hΔ.boxIn.root))
  | ι, Γ, Δ, d, hle, θ, hθ, hc, hΓ, hΔ, hid, .retxS hB y hy S t Φ, hw, hTF, hr => by
      have key : ∀ (z : VarSymb) (_hz : y = z) (P : ∃ Y, Δ.ref z = some (.VTypeDia Y))
          (hΔz : (Δ.diaIn z).SlotsFrom d)
          (p : Subst.Ok ((Γ.diaIn y).insert (.bnd d) S.ty)
            ((θ.dia y z).under d d _ hΔz.root))
          (q : Subst.Coh (VarSymb.shiftSlot ι d d) ((Γ.diaIn y).insert (.bnd d) S.ty)
            ((θ.dia y z).under d d _ hΔz.root)),
          WFF.retxS hB z P S (Term.subst ι θ hθ hc t)
              (WFF.subst (VarSymb.shiftSlot ι d d) ((θ.dia y z).under d d _ hΔz.root) p q
                ((hΓ.diaIn y).insert _) (hΔz.insert _) Φ) =
            WFF.mono hle (WFF.retxS hB y hy S t Φ) := by
        intro z hz P hΔz p q
        subst hz
        exact WFF.retxS_congr hB y _ S (Term.subst_ren hle θ hθ hc hid t)
          (WFF.subst_ren (_hTF := hTF) (_hr := Subst.renHomes_dia hid hw hr y y)
              ((hle.diaIn y).insert _ _) _ p q _ _
            (Subst.ren_under (Subst.ren_dia hid y) _ hΔz.root) Φ
            (Subst.renW_under (Subst.renW_dia hid y) _ hΔz.root))
      exact key (ι y) (Subst.idx_ren hc hid hy).symm _ (hΔ.diaIn _) _ _
  | _, _, _, _, hle, θ, hθ, hc, hΓ, hΔ, hid, .link hV hF t Φ, hw, hTF, hr =>
      WFF.link_congr hV hF (Term.subst_ren hle θ hθ hc hid t)
        (WFF.subst_ren (_hTF := hTF) (_hr := Subst.renHomes_box hid hw hr)
            (hle.boxIn.insert _ _) _ _ _ _ _
          (Subst.ren_under (Subst.ren_box hid) _ hΔ.boxIn.root) Φ
          (Subst.renW_under (Subst.renW_box hid) _ hΔ.boxIn.root))
  | ι, Γ, Δ, d, hle, θ, hθ, hc, hΓ, hΔ, hid, .linkx hV hF y hy (D := D) t Φ, hw, hTF, hr => by
      have key : ∀ (z : VarSymb) (_hz : y = z) (P : ∃ Y, Δ.ref z = some (.VTypeDia Y))
          (hΔz : (Δ.diaIn z).SlotsFrom d)
          (p : Subst.Ok ((Γ.diaIn y).insert (.bnd d) D.ty)
            ((θ.dia y z).under d d _ hΔz.root))
          (q : Subst.Coh (VarSymb.shiftSlot ι d d) ((Γ.diaIn y).insert (.bnd d) D.ty)
            ((θ.dia y z).under d d _ hΔz.root)),
          WFF.linkx hV hF z P (Term.subst ι θ hθ hc t)
              (WFF.subst (VarSymb.shiftSlot ι d d) ((θ.dia y z).under d d _ hΔz.root) p q
                ((hΓ.diaIn y).insert _) (hΔz.insert _) Φ) =
            WFF.mono hle (WFF.linkx hV hF y hy t Φ) := by
        intro z hz P hΔz p q
        subst hz
        exact WFF.linkx_congr hV hF y _ (Term.subst_ren hle θ hθ hc hid t)
          (WFF.subst_ren (_hTF := hTF) (_hr := Subst.renHomes_dia hid hw hr y y)
              ((hle.diaIn y).insert _ _) _ p q _ _
            (Subst.ren_under (Subst.ren_dia hid y) _ hΔz.root) Φ
            (Subst.renW_under (Subst.renW_dia hid y) _ hΔz.root))
      exact key (ι y) (Subst.idx_ren hc hid hy).symm _ (hΔ.diaIn _) _ _

section Open

variable {σ : Signature} {Γ : Ctx} {T : VarType}

/-- The body of a quantifier opened at a fresh free variable. -/
def WFF.openFree (u : ℕ) (hu : Γ.RootFresh (.free u)) (hs : Γ.SlotsFrom 0)
    (ψ : WFF σ (Γ.insert (.bnd 0) T) 1) : WFF σ (Γ.insert (.free u) T) 0 :=
  WFF.subst (VarSymb.slotToFree id 0 u) ((Subst.idRen Γ).toFree 0 u T hu.root)
    (Subst.ok_toFree Subst.ok_idRen T hu.root)
    (Subst.coh_toFree Subst.ok_idRen Subst.coh_idRen hs T hu.root) (hs.insert T)
    (hs.insertFree u T) ψ

theorem idRen_under_ren (hs : Γ.SlotsFrom 0) :
    ∀ v U, (Γ.insert (.bnd 0) T).ref v = some U →
      ((Subst.idRen (σ := σ) Γ).under 0 0 T hs.root).at v = .ren v :=
  Subst.ren_under (fun v _ _ => Subst.at_idRen v) T hs.root

/-- ⭐Binding the variable back gives the body. -/
theorem WFF.bindFree_openFree (u : ℕ) (hu : Γ.RootFresh (.free u)) (hs : Γ.SlotsFrom 0)
    (ψ : WFF σ (Γ.insert (.bnd 0) T) 1) :
    WFF.bindFree u hu hs T (WFF.openFree u hu hs ψ) = ψ :=
  (WFF.bindFree_toFree (Subst.idRen Γ) Subst.ok_idRen Subst.coh_idRen hs hs u hu T ψ).trans
    ((WFF.subst_ren (Ctx.Le.refl _) _ _ _ _ _ (idRen_under_ren hs) ψ
      (Subst.renW_under (fun _ _ _ _ => rfl) T hs.root)).trans
      (WFF.mono_refl _ ψ))

/-- ⭐The opened body is the instantiation at the η-expanded variable. -/
theorem WFF.instantiate_eta_openFree (u : ℕ) (hu : Γ.RootFresh (.free u)) (hs : Γ.SlotsFrom 0)
    (hs' : (Γ.insert (.free u) T).SlotsFrom 0) (ψ : WFF σ (Γ.insert (.bnd 0) T) 1) :
    WFF.instantiate hs' (Term.eta (.root (.free u)) T (Ctx.ref_insert_root Γ _ T))
        (WFF.mono ((Ctx.le_insert hu.root T).insert (.bnd 0) T) ψ) =
      WFF.openFree u hu hs ψ := by
  have h := WFF.instantiate_toFree (Subst.idRen Γ) Subst.ok_idRen Subst.coh_idRen hs hs u hu T hs' ψ
  rw [WFF.subst_ren (Ctx.Le.refl _) _ _ _ _ _ (idRen_under_ren hs) ψ
    (Subst.renW_under (fun _ _ _ _ => rfl) T hs.root), WFF.mono_mono] at h
  exact h

/-- Opening commutes with negation. -/
theorem WFF.openFree_neg (u : ℕ) (hu : Γ.RootFresh (.free u)) (hs : Γ.SlotsFrom 0)
    (ψ : WFF σ (Γ.insert (.bnd 0) T) 1) :
    WFF.openFree u hu hs ψ.neg = (WFF.openFree u hu hs ψ).neg :=
  rfl

/-- ⭐Opening a bound body at its own eigenvariable gives the body back (`bindFree_openFree`'s
    converse): renaming the variable to the slot and the slot back to the variable composes to the
    identity renaming. -/
theorem WFF.openFree_bindFree (u : ℕ) (hu : Γ.RootFresh (.free u)) (hs : Γ.SlotsFrom 0)
    (φ : WFF σ (Γ.insert (.free u) T) 0) :
    WFF.openFree u hu hs (WFF.bindFree u hu hs T φ) = φ := by
  unfold WFF.openFree WFF.bindFree WFF.renameRoot
  rw [WFF.subst_comp _ _ (Subst.idRen _) _ _ _ _ Subst.ok_idRen Subst.coh_idRen _ _ _ ?_ φ]
  · exact (WFF.subst_ren (Ctx.Le.refl _) _ _ _ _ _ (fun v _ _ => Subst.at_idRen v) φ
      (fun _ _ _ _ => rfl)).trans (WFF.mono_refl _ φ)
  refine Subst.sim_of ?_ fun _ _ _ _ => .refl _
  intro v U hlp hv
  by_cases hvr : v = .root (.free u)
  · subst hvr
    change SubE.Sim U (.ren _) ((Subst.single (σ := σ) (.free u) (.ren (.root (.bnd 0)))
      (.root (.free u))).comp _ _ _)
    rw [show Subst.single (σ := σ) (Δ := Γ.insert (.bnd 0) T) (.free u) (.ren (.root (.bnd 0)))
      (.root (.free u)) = .ren (.root (.bnd 0)) from if_pos rfl]
    change SubE.Sim U _ (((Subst.idRen Γ).toFree 0 u T hu.root) (.root (.bnd 0)))
    rw [Subst.toFree_slot]
    exact .refl _
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    have hvb : v ≠ .root (.bnd 0) := fun h => by
      rw [h, hs.root] at hv'
      cases hv'
    change SubE.Sim U (.ren _) ((Subst.single (σ := σ) (.free u) (.ren (.root (.bnd 0))) v).comp
      _ _ _)
    rw [show Subst.single (σ := σ) (Δ := Γ.insert (.bnd 0) T) (.free u) (.ren (.root (.bnd 0)))
      v = .ren v from if_neg hvr]
    change SubE.Sim U _ (((Subst.idRen Γ).toFree 0 u T hu.root).at v)
    rw [Subst.at_nonproj _ hlp,
      show (Subst.idRen (σ := σ) Γ).toFree 0 u T hu.root v =
        ((Subst.idRen Γ) v).mono (Ctx.le_insert hu.root T) from if_neg hvb]
    exact .refl _

end Open

end V12M
