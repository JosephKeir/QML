import QML.QML_v12m_SubstUp

/-!
# QML v12m — substitution in formulas

`WFF.subst`, and the substitutions of one root (`Subst.single`) the proof rules use.  Moved out of
`QML_v12m_Subst` so that `⇑`'s case can use `Subst.up` (`QML_v12m_SubstUp`, docs §12.67 3c).
-/

namespace V12M

variable [ModalSys]

/-- ⭐**`⇑`'s context conditions on `WFF.subst`** (docs §12.67, 3c): no home of the context has a
    slot from `d` (`Ctx.HomeSlots`, so that `⇑`'s view has none either).  A class so that partial
    applications of `WFF.subst` keep their type; the low-priority instance dismisses it while `⇑`
    is off. -/
class Ctx.HomeSlotsI (Γ : Ctx) (d : ℕ) : Prop where
  slots : ModalSys.upOn = true → Γ.HomeSlots d

/-- The target is up-fresh at every home, without 4 (`Ctx.UpFreshH`, what `ret` needs). -/
class Ctx.UpFreshI (Δ : Ctx) : Prop where
  fresh : ModalSys.upOn = true → ModalSys.Four = false → Δ.UpFreshH

instance (priority := low) Ctx.HomeSlotsI.off {Γ : Ctx} {d : ℕ} : Γ.HomeSlotsI d :=
  ⟨fun hU => by up_off hU⟩

instance (priority := low) Ctx.UpFreshI.off {Δ : Ctx} : Δ.UpFreshI :=
  ⟨fun hU => by up_off hU⟩

/-- ⭐Substitution in formulas.  With `⇑` in force it also carries that no home of the source or
    the target has a slot from `d`, `d'`, and, without 4, that the target is up-fresh at every home
    (`Ctx.HomeSlotsI`, `Ctx.UpFreshI`). -/
def WFF.subst {σ : Signature} : (ι : VarSymb → VarSymb) → {Γ Δ : Ctx} → {d d' : ℕ} →
    (θ : Subst σ Δ) → Subst.Ok Γ θ → Subst.Coh ι Γ θ → Γ.SlotsFrom d → Δ.SlotsFrom d' →
    [_sΓ : Γ.HomeSlotsI d] → [_sΔ : Δ.HomeSlotsI d'] → [_fΔ : Δ.UpFreshI] →
    WFF σ Γ d → WFF σ Δ d'
  | ι, _, _, _, _, θ, hθ, hc, _, _, _, _, _, .atom ρ => .atom (Rel.subst ι θ hθ hc ρ)
  | ι, _, _, _, _, θ, hθ, hc, _, _, _, _, _, .eq t s =>
      .eq (Term.subst ι θ hθ hc t) (Term.subst ι θ hθ hc s)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .top => .top
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .bot => .bot
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, .and φ ψ =>
      .and (WFF.subst ι θ hθ hc hΓ hΔ (_sΓ := sΓ) (_sΔ := sΔ) (_fΔ := fΔ) φ)
        (WFF.subst ι θ hθ hc hΓ hΔ (_sΓ := sΓ) (_sΔ := sΔ) (_fΔ := fΔ) ψ)
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, .or φ ψ =>
      .or (WFF.subst ι θ hθ hc hΓ hΔ (_sΓ := sΓ) (_sΔ := sΔ) (_fΔ := fΔ) φ)
        (WFF.subst ι θ hθ hc hΓ hΔ (_sΓ := sΓ) (_sΔ := sΔ) (_fΔ := fΔ) ψ)
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, .imp φ ψ =>
      .imp (WFF.subst ι θ hθ hc hΓ hΔ (_sΓ := sΓ) (_sΔ := sΔ) (_fΔ := fΔ) φ)
        (WFF.subst ι θ hθ hc hΓ hΔ (_sΓ := sΓ) (_sΔ := sΔ) (_fΔ := fΔ) ψ)
  | ι, _, _, d, d', θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, .all T φ =>
      .all T (WFF.subst (VarSymb.shiftSlot ι d d') (θ.under d d' T hΔ.root)
        (Subst.ok_under hθ T hΔ.root) (Subst.coh_under hθ hc hΓ T hΔ.root)
        (hΓ.insert T) (hΔ.insert T) (_sΓ := ⟨fun hU => (sΓ.slots hU).insert _ T⟩)
        (_sΔ := ⟨fun hU => (sΔ.slots hU).insert _ T⟩) φ)
  | ι, _, _, d, d', θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, .ex T φ =>
      .ex T (WFF.subst (VarSymb.shiftSlot ι d d') (θ.under d d' T hΔ.root)
        (Subst.ok_under hθ T hΔ.root) (Subst.coh_under hθ hc hΓ T hΔ.root)
        (hΓ.insert T) (hΔ.insert T) (_sΓ := ⟨fun hU => (sΓ.slots hU).insert _ T⟩)
        (_sΔ := ⟨fun hU => (sΔ.slots hU).insert _ T⟩) φ)
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, .box φ =>
      .box (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn
        (_sΓ := ⟨fun hU => Ctx.HomeSlots.boxIn hΓ (sΓ.slots hU)⟩)
        (_sΔ := ⟨fun hU => Ctx.HomeSlots.boxIn hΔ (sΔ.slots hU)⟩)
        (_fΔ := ⟨fun hU hF => (fΔ.fresh hU hF).boxIn hF⟩) φ)
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, .dia x hx φ =>
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      .dia (ι x) (hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw)
        (WFF.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
          (hΓ.diaIn x) (hΔ.diaIn (ι x)) (_sΓ := ⟨fun hU => Ctx.HomeSlots.diaIn hΓ (sΓ.slots hU) x⟩)
          (_sΔ := ⟨fun hU => Ctx.HomeSlots.diaIn hΔ (sΔ.slots hU) (ι x)⟩)
          (_fΔ := ⟨fun hU hF => (fΔ.fresh hU hF).diaIn hF (ι x)⟩) φ)
  | ι, _, _, _, _, θ, hθ, hc, _, _, _, _, _, .here hT s t hO =>
      .here hT (Term.subst ι θ hθ hc s) (Term.subst ι θ hθ hc t)
  | ι, _, _, _, _, θ, hθ, hc, _, _, _, _, _, .back hB L s t =>
      .back hB L (Term.subst ι θ hθ hc s) (Term.subst ι θ hθ hc t)
  | ι, _, _, d, d', θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, .retS hB S t Φ =>
      .retS hB S (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d') (θ.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
          (hΓ.boxIn.insert _) (hΔ.boxIn.insert _)
          (_sΓ := ⟨fun hU => (Ctx.HomeSlots.boxIn hΓ (sΓ.slots hU)).insert _ _⟩)
          (_sΔ := ⟨fun hU => (Ctx.HomeSlots.boxIn hΔ (sΔ.slots hU)).insert _ _⟩) Φ)
  | ι, _, _, d, d', θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, .retxS hB y hy S t Φ =>
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      .retxS hB (ι y) (hy.elim fun _ hY => SubE.ref_witness (Subst.okRef_at hθ hY) hw) S
        (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d') ((θ.dia y (ι y)).under d d' _ (hΔ.diaIn (ι y)).root)
          (Subst.ok_under (Subst.ok_dia hθ hy hw) _ (hΔ.diaIn (ι y)).root)
          (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _
            (hΔ.diaIn (ι y)).root)
          ((hΓ.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _)
          (_sΓ := ⟨fun hU => (Ctx.HomeSlots.diaIn hΓ (sΓ.slots hU) y).insert _ _⟩)
          (_sΔ := ⟨fun hU => (Ctx.HomeSlots.diaIn hΔ (sΔ.slots hU) (ι y)).insert _ _⟩) Φ)
  | ι, _, _, d, d', θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, .link hV hF t Φ =>
      .link hV hF (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d') (θ.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
          (hΓ.boxIn.insert _) (hΔ.boxIn.insert _)
          (_sΓ := ⟨fun hU => (Ctx.HomeSlots.boxIn hΓ (sΓ.slots hU)).insert _ _⟩)
          (_sΔ := ⟨fun hU => (Ctx.HomeSlots.boxIn hΔ (sΔ.slots hU)).insert _ _⟩) Φ)
  | ι, _, _, d, d', θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, .linkx hV hF y hy t Φ =>
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      .linkx hV hF (ι y) (hy.elim fun _ hY => SubE.ref_witness (Subst.okRef_at hθ hY) hw)
        (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d') ((θ.dia y (ι y)).under d d' _ (hΔ.diaIn (ι y)).root)
          (Subst.ok_under (Subst.ok_dia hθ hy hw) _ (hΔ.diaIn (ι y)).root)
          (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _
            (hΔ.diaIn (ι y)).root)
          ((hΓ.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _)
          (_sΓ := ⟨fun hU => (Ctx.HomeSlots.diaIn hΓ (sΓ.slots hU) y).insert _ _⟩)
          (_sΔ := ⟨fun hU => (Ctx.HomeSlots.diaIn hΔ (sΔ.slots hU) (ι y)).insert _ _⟩) Φ)
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, .optx hO .arrow y hy φ =>
      if hwt : (θ.wit y).isWit = true then
        .optx hO .arrow (ι y)
          (hy.elim fun X hX => WitE.wit_of (hθ.wit hO y X hX) hwt
            (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)))
          (WFF.subst ι (θ.optIn y (ι y))
            (hy.elim fun X hX => Subst.ok_optIn hθ hO hX
              (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)) hwt)
            (hy.elim fun _ hX => Subst.coh_optIn hθ hc hO hX hwt) (hΓ.optIn y) (hΔ.optIn (ι y))
            (_sΓ := ⟨fun hU => (sΓ.slots hU).optIn y⟩)
            (_sΔ := ⟨fun hU => (sΔ.slots hU).optIn (ι y)⟩) φ)
      else if hv : (θ.wit y).isVal = true then
        WFF.subst ι (θ.optVal y) (hy.elim fun _ hX => Subst.ok_optVal hθ hO hX hv)
          (hy.elim fun _ hX => Subst.coh_optVal hθ hc hO hX hv) (hΓ.optIn y) hΔ
          (_sΓ := ⟨fun hU => (sΓ.slots hU).optIn y⟩) (_sΔ := sΔ) (_fΔ := fΔ) φ
      else .bot
  /- ⭐**`⇑`** (docs §12.67, 3c): with the substitution's home level present, substitute into
     `⇑`'s view by `Subst.up`; with it absent (`ret`'s levels), or under T or 4, junk. -/
  | ι, Γ, Δ, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, .up hU hh φ =>
      if hTF : ModalSys.T = false ∧ ModalSys.Four = false then
        match hl : (θ.home hU).topD with
        | some l =>
            have hD := Subst.up_data hc hU hh hl
            .up hU hD.2.2 (WFF.subst (Subst.upIdx θ Γ l)
              (θ.up Γ hU hTF.2 (fΔ.fresh hU hTF.2).self l)
              (by obtain ⟨⟨_, hl', hlc⟩, -⟩ := hD; exact Subst.ok_up hθ hl' hlc)
              (by
                obtain ⟨⟨_, hl', hlc⟩, hrest, -⟩ := hD
                exact Subst.coh_up hθ hTF.1 hl' hlc hrest)
              (hΓ.up (sΓ.slots hU)) (hΔ.up (sΔ.slots hU))
              (_sΓ := ⟨fun _ => (sΓ.slots hU).up⟩) (_sΔ := ⟨fun _ => (sΔ.slots hU).up⟩)
              (_fΔ := ⟨fun _ _ => (fΔ.fresh hU hTF.2).up⟩) φ)
        | none => .bot
      else .bot
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, .optx hO .ident y hy φ =>
      .optx hO .ident (ι y)
        (hy.elim fun X hX => by
          obtain ⟨hT, hO', hr⟩ := Ctx.witT_spec hX
          obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ hr) (hc y _ hr [] (by up_free))
          exact ⟨Y, Ctx.witT_of hT hO' hY⟩)
        (WFF.subst ι (θ.optInT y (ι y))
          (hy.elim fun X hX => Subst.ok_optInT hθ hX (hc y _ (Ctx.witT_spec hX).2.2 []
              (by up_free)))
          (hy.elim fun _ hX => Subst.coh_optInT hθ hc hX) (hΓ.optInT y) (hΔ.optInT (ι y))
          (_sΓ := ⟨fun hU => (sΓ.slots hU).optInT y⟩)
          (_sΔ := ⟨fun hU => (sΔ.slots hU).optInT (ι y)⟩) φ)

/-! ## Substituting one root -/

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- `r ↦ e`, every other address to itself. -/
def single (r : Root) (e : SubE σ Δ) : Subst σ Δ where
  ty v := if v = .root r then e else .ren v
  wit y := .ren y
  home _ := SubstStack.id σ Δ.home

/-- ⭐**No witness entry is an optional value**: every `◇⁰` survives the substitution, so it
    keeps a formula's shape (`WFF.size_subst`).  Found by instance search for the substitutions
    the machinery builds. -/
class NoOptVal (θ : Subst σ Δ) : Prop where
  noOpt : ∀ y, (θ.wit y).isWit = true ∨ θ.wit y = .hide

theorem _root_.V12M.SubE.toWit_noOpt : ∀ e : SubE σ Δ, e.toWit.isWit = true ∨ e.toWit = .hide
  | .ren _ => Or.inl rfl
  | .hide => Or.inr rfl
  | .tm (.diatm z hz b) => by
      change (if hO : ModalSys.Opt = true ∧ ModalSys.keepOpt = false then _
        else WitE.hide).isWit = true ∨ (if hO : ModalSys.Opt = true ∧ ModalSys.keepOpt = false
          then _ else WitE.hide) = .hide
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
  | .tm (.var _ _) => Or.inr rfl
  | .tm (.func _) => Or.inr rfl
  | .tm .unit => Or.inr rfl
  | .tm (.pair _ _) => Or.inr rfl
  | .tm (.boxtm _) => Or.inr rfl

theorem _root_.V12M.WitE.noOpt_mono {Δ' : Ctx} (h : Δ.Le Δ') {e : WitE σ Δ}
    (he : e.isWit = true ∨ e = .hide) : (e.mono h).isWit = true ∨ e.mono h = .hide := by
  rcases he with he | he
  · exact Or.inl ((WitE.isWit_mono h e).trans he)
  · subst he
    exact Or.inr rfl

instance noOptVal_box (θ : Subst σ Δ) : θ.box.NoOptVal := ⟨fun _ => SubE.toWit_noOpt _⟩

instance noOptVal_dia (θ : Subst σ Δ) (x ιx : VarSymb) : (θ.dia x ιx).NoOptVal :=
  ⟨fun _ => WitE.noOpt_mono _ (SubE.toWit_noOpt _)⟩

instance noOptVal_under (θ : Subst σ Δ) [hθ : θ.NoOptVal] (d d' : ℕ) (T : VarType)
    (h : Δ (.root (.bnd d')) = none) : (θ.under d d' T h).NoOptVal :=
  ⟨fun y => WitE.noOpt_mono _ (hθ.noOpt y)⟩

instance noOptVal_optIn (θ : Subst σ Δ) [hθ : θ.NoOptVal] (y z : VarSymb) :
    (θ.optIn y z).NoOptVal :=
  ⟨fun y' => WitE.noOpt_mono _ (hθ.noOpt y')⟩

instance noOptVal_optInT (θ : Subst σ Δ) [hθ : θ.NoOptVal] (y z : VarSymb) :
    (θ.optInT y z).NoOptVal :=
  ⟨fun y' => WitE.noOpt_mono _ (hθ.noOpt y')⟩

instance noOptVal_optVal (θ : Subst σ Δ) [hθ : θ.NoOptVal] (y : VarSymb) :
    (θ.optVal y).NoOptVal := ⟨hθ.noOpt⟩

/-- Without optional values, an entry that fits lands on a witness. -/
theorem NoOptVal.isWit {Γ : Ctx} {θ : Subst σ Δ} [hθ : θ.NoOptVal] (hθ' : Ok Γ θ)
    (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X) :
    (θ.wit y).isWit = true := by
  rcases hθ.noOpt y with h | h
  · exact h
  · have := hθ'.wit hO y X hy
    rw [h] at this
    exact this.elim

instance noOptVal_single (r : Root) (e : SubE σ Δ) : (single r e).NoOptVal :=
  ⟨fun _ => Or.inl rfl⟩

theorem single_self (r : Root) (e : SubE σ Δ) : single r e (.root r) = e :=
  if_pos (e := SubE.ren (.root r)) rfl

/-- A substitution's entry at the root it sets, by that construction's lemma (more constructions
    add rules: `toFree_slot`, `set_root`). -/
syntax "slot_rfl" : tactic
macro_rules | `(tactic| slot_rfl) => `(tactic| exact if_pos rfl)
macro_rules | `(tactic| slot_rfl) => `(tactic| exact Subst.under_slot _ _ _ _ _)
macro_rules | `(tactic| slot_rfl) => `(tactic| exact Subst.single_self _ _)

def singleIdx (r : Root) (e : SubE σ Δ) : VarSymb → VarSymb :=
  fun i => if i.rt = r then e.idxAlong i.path else i

theorem ok_single {Γ : Ctx} {r : Root} {T : VarType} {e : SubE σ Δ} (hle : Γ.Le Δ)
    (he : e.OkRef T) : Ok (Γ.insert r T) (single r e) := by
  refine ⟨fun v U hlp hv => ?_, fun _ y X hy => hle.wit y X hy⟩
  by_cases hvr : v = .root r
  · subst hvr
    have hTU : T = U := by simpa [Ctx.insert] using hv
    subst hTU
    rw [show single r e (.root r) = e from if_pos rfl]
    exact he
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    rw [show single r e v = .ren v from if_neg hvr]
    exact (Ctx.ref_nonproj Δ hlp).trans (hle v U hv')

/-- Away from the replaced root, a single-root substitution is the identity renaming. -/
theorem at_single_of_rt_ne {r : Root} {e : SubE σ Δ} :
    ∀ {v : VarSymb}, v.rt ≠ r → (single r e).at v = .ren v
  | .root r', h => by
      change (if (VarSymb.root r') = .root r then e else SubE.ren (.root r')) = _
      exact if_neg (fun he => h (VarSymb.root.inj he))
  | .step v s, h => by
      change (if s.isStruct then ((single r e).at v).proj s else single r e (.step v s)) = _
      by_cases hs : s.isStruct = true
      · rw [if_pos hs, at_single_of_rt_ne (v := v) h]
        rfl
      · rw [if_neg hs]
        change (if (VarSymb.step v s) = .root r then e else SubE.ren (.step v s)) = _
        exact if_neg (fun he => by cases he)

/-- Every address to itself. -/
def idRen (Δ : Ctx) : Subst σ Δ where
  ty v := .ren v
  wit y := .ren y
  home _ := SubstStack.id σ Δ.home

instance noOptVal_idRen (Δ : Ctx) : (idRen (σ := σ) Δ).NoOptVal := ⟨fun _ => Or.inl rfl⟩

theorem at_idRen {Δ : Ctx} : ∀ v, (idRen (σ := σ) Δ).at v = .ren v
  | .root _ => rfl
  | .step v s => by
      change (if s.isStruct then ((idRen (σ := σ) Δ).at v).proj s else SubE.ren (.step v s)) = _
      rw [at_idRen v]
      split_ifs <;> rfl

theorem ok_idRen {Δ : Ctx} : Ok Δ (idRen (σ := σ) Δ) := by
  refine ⟨fun v T hlp hv => ?_, fun _ _ _ hy => hy⟩
  change Δ.ref v = some T
  rw [Ctx.ref_nonproj Δ hlp]
  exact hv

theorem cohL_idRen {Δ : Ctx} : CohL id Δ (idRen (σ := σ) Δ) := by
  refine ⟨fun v _ _ p _ => ?_, fun _ _ _ _ _ _ _ => rfl, fun _ y _ z _ _ hz => ?_,
    fun _ y X z hy hyd hz _ => ?_, fun y _ z _ _ hz => ?_, fun y X z hy hyd hz => ?_⟩
  · rw [at_idRen]
    rfl
  · have hz' : y = z := hz
    subst hz'
    rfl
  · have hz' : y = z := hz
    subst hz'
    exact ⟨X, hy, hyd⟩
  · rw [at_idRen] at hz ⊢
    have hz' : y = z := hz
    subst hz'
    rfl
  · rw [at_idRen] at hz
    have hz' : y = z := hz
    subst hz'
    exact ⟨X, hy, hyd⟩


/-- ⭐**The identity's homes fit**: every level is its home's identity. -/
theorem homesFitC_id : (G : Ctx) → HomesFitC G (some G) (SubstStack.id σ (some G))
  | ⟨_, _, _, _, none, _⟩ =>
      ⟨id, ⟨ok_idRen.ty, ok_idRen.wit⟩, CohL.congr (θ := idRen _) rfl rfl cohL_idRen⟩
  | ⟨_, _, _, _, some G₀, _⟩ =>
      ⟨⟨id, ⟨ok_idRen.ty, ok_idRen.wit⟩, CohL.congr (θ := idRen _) rfl rfl cohL_idRen⟩,
        homesFitC_id G₀⟩
termination_by structural G => G

/-- The identity of a level, restricted to a smaller context there. -/
theorem ok_idRen_le {G H : Ctx} (hle : G.Le H) : Ok G (idRen (σ := σ) H) :=
  ⟨fun v T hlp hv => (ok_idRen (Δ := H)).ty v T hlp (hle v T hv),
    fun hO y X hy => (ok_idRen (Δ := H)).wit hO y X (hle.wit y X hy)⟩

theorem cohL_idRen_le {G H : Ctx} (hle : G.Le H) : CohL id G (idRen (σ := σ) H) :=
  have hc := cohL_idRen (σ := σ) (Δ := H)
  ⟨fun v T hv p hp => hc.ty v T (hle.ref hv) p hp,
    fun hO y X hy p hp hp' => hc.wit hO y X (hle.wit y X hy) p hp hp',
    fun hO y X z hy hyd hz => hc.opened hO y X z (hle.wit y X hy) (hle _ _ hyd) hz,
    fun hO y X z hy hyd hz => hc.openedTo hO y X z (hle.wit y X hy) (hle _ _ hyd) hz,
    fun y X z hy hyd hz => hc.openedT y X z (hle.witT hy) (hle _ _ hyd) hz,
    fun y X z hy hyd hz => hc.openedToT y X z (hle.witT hy) (hle _ _ hyd) hz⟩

theorem _root_.V12M.Ctx.HomeIncl.toLe {G H : Ctx} (h : Ctx.HomeIncl G (some H)) : G.Le H :=
  ⟨(Ctx.HomeIncl.some_iff.mp h).1, (Ctx.HomeIncl.some_iff.mp h).2.1,
    fun _ => (Ctx.HomeIncl.some_iff.mp h).2.2⟩

/-- ⭐**The identity's homes fit included homes**: level by level, the identity of the larger
    home restricted to the smaller. -/
theorem homesFitC_id_incl : (G : Ctx) → {o : Option Ctx} → Ctx.HomeIncl G o →
    HomesFitC G o (SubstStack.id σ o)
  | G, none, _ => by rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> trivial
  | ⟨_, _, _, _, none, _⟩, some ⟨_, _, _, _, none, _⟩, h =>
      ⟨id, ⟨(ok_idRen_le h.toLe).ty, (ok_idRen_le h.toLe).wit⟩,
        CohL.congr (θ := idRen _) rfl rfl (cohL_idRen_le h.toLe)⟩
  | ⟨_, _, _, _, none, _⟩, some ⟨_, _, _, _, some _, _⟩, h =>
      ⟨id, ⟨(ok_idRen_le h.toLe).ty, (ok_idRen_le h.toLe).wit⟩,
        CohL.congr (θ := idRen _) rfl rfl (cohL_idRen_le h.toLe)⟩
  | ⟨_, _, _, _, some _, _⟩, some ⟨_, _, _, _, none, _⟩, h =>
      (Ctx.HomeIncl.none_false _ (Ctx.HomeIncl.some_iff.mp h).2.2.2).elim
  | ⟨_, _, _, _, some G₀, _⟩, some ⟨_, _, _, _, some _, _⟩, h =>
      ⟨⟨id, ⟨(ok_idRen_le h.toLe).ty, (ok_idRen_le h.toLe).wit⟩,
        CohL.congr (θ := idRen _) rfl rfl (cohL_idRen_le h.toLe)⟩,
        homesFitC_id_incl G₀ (Ctx.HomeIncl.some_iff.mp h).2.2.2⟩
termination_by structural G => G

/-- ⭐**The identity's homes fit a source included in the target** (`Ctx.Le`): what a
    substitution into a weakening (`Subst.single`, …) has. -/
theorem homesFit_of_le {Γ Δ : Ctx} {θ : Subst σ Δ} (hle : Γ.Le Δ)
    (hθ : ∀ hU, HEq (θ.home hU) (SubstStack.id σ Δ.home)) : HomesFit Γ θ := by
  intro hU
  have hr := hle.home hU
  have e := eq_of_heq (hθ hU)
  rw [e]
  unfold Ctx.HomeRel at hr
  revert hr
  cases Γ.home with
  | none => intro _; trivial
  | some G => intro hr; exact homesFitC_id_incl G hr.2

theorem homesFit_id {Γ Δ : Ctx} {θ : Subst σ Δ} (hh : Δ.home = Γ.home)
    (hθ : ∀ hU, HEq (θ.home hU) (SubstStack.id σ Γ.home)) : HomesFit Γ θ := by
  intro hU
  have h := hθ hU
  revert h
  generalize θ.home hU = st
  revert st
  rw [hh]
  intro st h
  cases eq_of_heq h
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · trivial
  · exact homesFitC_id G

theorem coh_single {Γ : Ctx} {r : Root} {T : VarType} {e : SubE σ Δ} (hr : Γ.RootFresh r)
    (hle : Γ.Le Δ) (he : e.OkRef T) : Coh (singleIdx r e) (Γ.insert r T) (single r e) := by
  have hT' : ∀ {y : VarSymb} {X : VarType}, (Γ.insert r T).witT y = some X →
      (Γ.insert r T) (.step y .at) = some X →
      Γ.witT y = some X ∧ Γ (.step y .at) = some X ∧ y.rt ≠ r := by
    intro y X hy hyd
    obtain ⟨hT, hO, -⟩ := Ctx.witT_spec hy
    have hyd' := Ctx.insert_ne_some hyd (fun he => by cases he)
    have hrt : y.rt ≠ r := by
      intro he
      have h₀ := hr.ty (.step y .at) he
      rw [h₀] at hyd'
      cases hyd'
    exact ⟨Ctx.witT_of_at hT hO hyd', hyd', hrt⟩
  refine coh_of (ok_single hle he)
    (hhome := fun hU => homesFit_of_le (θ := single r e) hle (fun _ => HEq.rfl) hU) ?_ ?_ ?_ ?_
    (fun y X z hy hyd hz => by
      obtain ⟨-, -, hrt⟩ := hT' hy hyd
      rw [at_single_of_rt_ne hrt] at hz ⊢
      have hz' : y = z := hz
      subst hz'
      rw [show single r e (.step y .at) = .ren (.step y .at) from if_neg (t := e)
        (show VarSymb.step y .at ≠ .root r from fun he => by cases he)]
      rfl)
    (fun y X z hy hyd hz => by
      obtain ⟨hy', hyd', hrt⟩ := hT' hy hyd
      rw [at_single_of_rt_ne hrt] at hz
      have hz' : y = z := hz
      subst hz'
      exact ⟨X, hle.witT hy', hle.ty _ _ hyd'⟩)
  rotate_left
  · intro _ y X hy p _ _
    have hrt : y.rt ≠ r := fun he' => by
      change Γ.wit y = some X at hy
      rw [hr.wit y he'] at hy; cases hy
    change y.ext p = if (y.ext p).rt = r then _ else y.ext p
    rw [VarSymb.ext_rt, if_neg hrt]
  · intro _ y X z _ _ hz
    have hz' : y = z := hz
    subst hz'
    have hne : VarSymb.step y .dia ≠ .root r := fun he => by cases he
    rw [show single r e (.step y .dia) = .ren (.step y .dia) from if_neg (t := e) hne]
    rfl
  · intro _ y X z hy hyd hz _
    have hz' : y = z := hz
    subst hz'
    change Γ.wit y = some X at hy
    replace hyd := Ctx.insert_ne_some hyd (fun he => by cases he)
    exact ⟨X, hle.wit y X hy, hle.ty _ _ hyd⟩
  intro v U hlp hv p _
  by_cases hvr : v = .root r
  · subst hvr
    rw [show single r e (.root r) = e from if_pos rfl]
    change e.idxAlong p = if ((VarSymb.root r).ext p).rt = r then
      e.idxAlong ((VarSymb.root r).ext p).path else _
    simp only [VarSymb.ext_rt, VarSymb.ext_path, VarSymb.rt, VarSymb.path, List.nil_append,
      if_true]
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    have hrt : v.rt ≠ r := fun he' => by
      rw [hr v he'] at hv'
      cases hv'
    rw [show single r e v = .ren v from if_neg hvr]
    change v.ext p = if (v.ext p).rt = r then _ else v.ext p
    rw [VarSymb.ext_rt, if_neg hrt]

end Subst

/-! ### The three readings of `◇⁰_y` under a substitution -/

theorem WFF.subst_optx_wit {σ : Signature} (ι : VarSymb → VarSymb) {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom d') (hO : ModalSys.Opt = true) (y : VarSymb) (hy : ∃ X, Γ.wit y = some X)
    (φ : WFF σ (Γ.optIn y) d) (hwt : (θ.wit y).isWit = true) :
    WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .arrow y hy φ) =
      .optx hO .arrow (ι y)
        (hy.elim fun X hX => WitE.wit_of (hθ.wit hO y X hX) hwt
          (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)))
        (WFF.subst ι (θ.optIn y (ι y))
          (hy.elim fun X hX => Subst.ok_optIn hθ hO hX
            (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)) hwt)
          (hy.elim fun _ hX => Subst.coh_optIn hθ hc hO hX hwt) (hΓ.optIn y) (hΔ.optIn (ι y)) φ) :=
  by rw [WFF.subst, dif_pos hwt]

theorem WFF.subst_optx_val {σ : Signature} (ι : VarSymb → VarSymb) {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom d') (hO : ModalSys.Opt = true) (y : VarSymb) (hy : ∃ X, Γ.wit y = some X)
    (φ : WFF σ (Γ.optIn y) d) (hwt : (θ.wit y).isWit = false) (hv : (θ.wit y).isVal = true) :
    WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .arrow y hy φ) =
      WFF.subst ι (θ.optVal y) (hy.elim fun _ hX => Subst.ok_optVal hθ hO hX hv)
        (hy.elim fun _ hX => Subst.coh_optVal hθ hc hO hX hv) (hΓ.optIn y) hΔ φ := by
  rw [WFF.subst, dif_neg (by rw [hwt]; decide), dif_pos hv]

theorem WFF.subst_optx_absent {σ : Signature} (ι : VarSymb → VarSymb) {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom d') (hO : ModalSys.Opt = true) (y : VarSymb) (hy : ∃ X, Γ.wit y = some X)
    (φ : WFF σ (Γ.optIn y) d) (hwt : (θ.wit y).isWit = false) (hv : (θ.wit y).isVal = false) :
    WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .arrow y hy φ) = .bot := by
  rw [WFF.subst, dif_neg (by rw [hwt]; decide), dif_neg (by rw [hv]; decide)]

/-- ⭐Substituting a term for a root. -/
def WFF.substRoot {σ : Signature} {Γ : Ctx} {d d' : ℕ} (r : Root) {T : VarType}
    (hr : Γ.RootFresh r) (hs : Γ.SlotsFrom d) (hs' : (Γ.insert r T).SlotsFrom d') {a : Ann T}
    (s : Term σ Γ T a) (φ : WFF σ (Γ.insert r T) d') : WFF σ Γ d :=
  WFF.subst (Subst.singleIdx r (.tm s)) (Subst.single r (.tm s))
    (Subst.ok_single (Ctx.Le.refl Γ) rfl) (Subst.coh_single hr (Ctx.Le.refl Γ) rfl) hs' hs φ

/-- ⭐Instantiating the slot `bnd d` (for `∀`-elimination / `∃`-introduction). -/
def WFF.instantiate {σ : Signature} {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) {T : VarType}
    {a : Ann T} (s : Term σ Γ T a) (φ : WFF σ (Γ.insert (.bnd d) T) (d + 1)) : WFF σ Γ d :=
  WFF.substRoot (.bnd d) (hs.rootFresh le_rfl) hs (hs.insert T) s φ

/-- Substituting a term for a free variable (for `=`-elimination). -/
def WFF.substFree {σ : Signature} {Γ : Ctx} {d : ℕ} (u : ℕ) (hu : Γ.RootFresh (.free u))
    (hs : Γ.SlotsFrom d) {T : VarType} {a : Ann T} (s : Term σ Γ T a)
    (φ : WFF σ (Γ.insert (.free u) T) d) : WFF σ Γ d :=
  WFF.substRoot (.free u) hu hs (hs.insertFree u T) s φ

/-- Renaming a fresh root `r` to the address `w` of the target. -/
def WFF.renameRoot {σ : Signature} {Γ Δ : Ctx} {d d' : ℕ} (r : Root) {T : VarType}
    (hr : Γ.RootFresh r) (hle : Γ.Le Δ) (w : VarSymb) (hw : Δ.ref w = some T)
    (hs : (Γ.insert r T).SlotsFrom d) (hs' : Δ.SlotsFrom d') (φ : WFF σ (Γ.insert r T) d) :
    WFF σ Δ d' :=
  WFF.subst (Subst.singleIdx r (.ren w)) (Subst.single r (.ren w))
    (Subst.ok_single (σ := σ) hle hw) (Subst.coh_single hr hle hw) hs hs' φ

/-- ⭐Binding a free variable to the slot `bnd d` (for `∀`-introduction / `∃`-elimination). -/
def WFF.bindFree {σ : Signature} {Γ : Ctx} {d : ℕ} (u : ℕ) (hu : Γ.RootFresh (.free u))
    (hs : Γ.SlotsFrom d) (T : VarType) (φ : WFF σ (Γ.insert (.free u) T) d) :
    WFF σ (Γ.insert (.bnd d) T) (d + 1) :=
  WFF.renameRoot (.free u) hu (Ctx.le_insert hs.root T) (.root (.bnd d))
    (Ctx.ref_insert_root Γ _ T) (hs.insertFree u T) (hs.insert T) φ

/-- ⭐Pair elimination: the components `u₁`, `u₂` become `z.fst`, `z.snd`. -/
def WFF.bindPair {σ : Signature} {Γ : Ctx} {d : ℕ} (u₁ u₂ z : ℕ) (hu : u₁ ≠ u₂)
    (hz₁ : z ≠ u₁) (hu₁ : Γ.RootFresh (.free u₁)) (hu₂ : Γ.RootFresh (.free u₂))
    (hzf : Γ.RootFresh (.free z)) (hs : Γ.SlotsFrom d) (A B : VarType)
    (φ : WFF σ ((Γ.insert (.free u₁) A).insert (.free u₂) B) d) :
    WFF σ (Γ.insert (.free z) (.VTypeProd A B)) d :=
  have hne₁₂ : Root.free u₁ ≠ Root.free u₂ := fun h => hu (Root.free.inj h)
  have hne_z₁ : Root.free z ≠ Root.free u₁ := fun h => hz₁ (Root.free.inj h)
  -- `u₂ ↦ z.snd`, over `Γ, u₁ : A`
  have φ₁ : WFF σ ((Γ.insert (.free u₁) A).insert (.free z) (.VTypeProd A B)) d :=
    WFF.renameRoot (.free u₂) (hu₂.insert_ne hne₁₂ A)
      (Ctx.le_insert (hzf.insert_ne hne_z₁.symm A).root _) (.step (.root (.free z)) .snd)
      (Ctx.ref_insert_snd _ _ A B) ((hs.insertFree u₁ A).insertFree u₂ B)
      ((hs.insertFree u₁ A).insertFree z _) φ
  -- reorder, then `u₁ ↦ z.fst`, over `Γ, z : A × B`
  WFF.renameRoot (.free u₁) (hu₁.insert_ne hne_z₁ _) (Ctx.Le.refl _)
    (.step (.root (.free z)) .fst) (Ctx.ref_insert_fst _ _ A B)
    ((hs.insertFree z _).insertFree u₁ A) (hs.insertFree z _)
    (WFF.mono (Ctx.insert_swap_le hne_z₁.symm _ _) φ₁)

/-- ⭐Substitution commutes with equality at a `◇`-free type: `eqRec` is structural there, so each
    clause is the corresponding clause of `WFF.subst`.  `◇`-free is exactly where `Proof.here_fun`
    states it (§2d), and it is what makes the clauses available: at a `◇` the equality is a `□_x`,
    whose substitution would have to be matched against the witness's own image. -/
theorem WFF.subst_eqRec {σ : Signature} {ι : VarSymb → VarSymb} :
    {Γ Δ : Ctx} → {d d' : ℕ} → (θ : Subst σ Δ) → (hθ : Subst.Ok Γ θ) → (hc : Subst.Coh ι Γ θ) →
    (hΓ : Γ.SlotsFrom d) → (hΔ : Δ.SlotsFrom d') → (T : VarType) → T.diaFree = true →
    {a : Ann T} → (t : Term σ Γ T a) → (s : Term σ Γ T a) →
    WFF.subst ι θ hθ hc hΓ hΔ (eqRec T t s : WFF σ Γ d) =
      eqRec T (Term.subst ι θ hθ hc t) (Term.subst ι θ hθ hc s)
  | _, _, _, _, _, _, _, _, _, .Var, _, .var, t, s => by
      have e : ∀ {Γ' : Ctx} {e' : ℕ} (u v : Term σ Γ' .Var .var),
          (eqRec .Var u v : WFF σ Γ' e') = .eq u v := by
        intro _ _ u v
        cases u <;> cases v <;> rfl
      rw [e t s, e _ _]
      rfl
  | _, _, _, _, _, _, _, _, _, .VTypeOne, _, .one, .unit, .unit => rfl
  | _, _, _, _, θ, hθ, hc, hΓ, hΔ, .VTypeProd A B, hdf, .prod _ _,
      .pair t₁ t₂, .pair s₁ s₂ => by
      simp only [VarType.diaFree, Bool.and_eq_true] at hdf
      change WFF.and (WFF.subst ι θ hθ hc hΓ hΔ (eqRec A t₁ s₁))
        (WFF.subst ι θ hθ hc hΓ hΔ (eqRec B t₂ s₂)) = _
      rw [WFF.subst_eqRec θ hθ hc hΓ hΔ A hdf.1 t₁ s₁,
        WFF.subst_eqRec θ hθ hc hΓ hΔ B hdf.2 t₂ s₂]
      rfl
  | _, _, _, _, θ, hθ, hc, hΓ, hΔ, .VTypeBox A, hdf, .box _, .boxtm t, .boxtm s => by
      change WFF.box (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc)
        hΓ.boxIn hΔ.boxIn (eqRec A t s)) = _
      rw [WFF.subst_eqRec θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn A hdf t s]
      rfl


namespace Subst

/-- At the replaced root it is the entry. -/
theorem at_single_root {σ : Signature} {Δ : Ctx} (r : Root) (e : SubE σ Δ) :
    (single r e).at (.root r) = e := by
  change (if (VarSymb.root r) = .root r then e else SubE.ren (.root r)) = _
  exact if_pos rfl

/-- At a projection of the replaced root, a pair entry gives that component.  This is what a hole
    term built from the slot's own `.fst` / `.snd` address reads off (`Proof.here_fst`). -/
theorem at_single_fst {σ : Signature} {Δ : Ctx} (r : Root) {A B : VarType} {a : Ann A} {b : Ann B}
    (s : Term σ Δ A a) (t : Term σ Δ B b) :
    (single r (.tm (Term.pair s t))).at (.step (.root r) .fst) = .tm s := by
  change (if Step.fst.isProj then ((single r (SubE.tm (Term.pair s t))).at (.root r)).proj .fst
    else _) = _
  rw [if_pos (show Step.fst.isProj = true from rfl), at_single_root]
  rfl

theorem at_single_snd {σ : Signature} {Δ : Ctx} (r : Root) {A B : VarType} {a : Ann A} {b : Ann B}
    (s : Term σ Δ A a) (t : Term σ Δ B b) :
    (single r (.tm (Term.pair s t))).at (.step (.root r) .snd) = .tm t := by
  change (if Step.snd.isProj then ((single r (SubE.tm (Term.pair s t))).at (.root r)).proj .snd
    else _) = _
  rw [if_pos (show Step.snd.isProj = true from rfl), at_single_root]
  rfl

end Subst

/-! ## The identity, and U2's shift one level out -/

namespace Subst

variable {σ : Signature}

theorem coh_idRen {Δ : Ctx} : Coh id Δ (idRen (σ := σ) Δ) :=
  ⟨cohL_idRen, homesFit_id rfl fun _ => HEq.rfl⟩

/-- ⭐**Home is home, one level out** (U2's `φ°`, docs §12.66 item 2): from `Γ` into the up view of
    its `□` view, every address and witness to its shift.  The homes are the identity: `Γ` and
    `Γ.boxIn.up` share theirs. -/
def homeShift (Γ : Ctx) : Subst σ Γ.boxIn.up where
  ty v := .ren v.upShift
  wit y := .ren y.upShift
  home _ := SubstStack.id σ Γ.home

theorem ok_homeShift {Γ : Ctx} : Ok Γ (homeShift (σ := σ) Γ) :=
  ⟨(ok_shiftS (ShiftFits.upFrom Γ.boxIn Γ)).ty, (ok_shiftS (ShiftFits.upFrom Γ.boxIn Γ)).wit⟩

theorem coh_homeShift {Γ : Ctx} : Coh VarSymb.upShift Γ (homeShift (σ := σ) Γ) :=
  ⟨CohL.congr (θ := shiftS Γ.boxIn.up) rfl rfl (cohL_shiftS (ShiftFits.upFrom Γ.boxIn Γ)),
    homesFit_id rfl fun _ => HEq.rfl⟩

end Subst

/-- The `□` view's up view has no slot from 0, where the context and its homes have none. -/
theorem Ctx.slotsFrom_boxIn_up {Γ : Ctx} [Γ.NoSlots] [sΓ : Γ.HomeSlotsI 0]
    (hU : ModalSys.upOn = true) : Γ.boxIn.up.SlotsFrom 0 :=
  Ctx.NoSlots.slots.boxIn.up (Ctx.HomeSlots.boxIn Ctx.NoSlots.slots (sΓ.slots hU))


/-- The up view has no slot from 0, where the context and its homes have none. -/
theorem Ctx.slotsFrom_up' {Γ : Ctx} [Γ.NoSlots] [sΓ : Γ.HomeSlotsI 0]
    (hU : ModalSys.upOn = true) : Γ.up.SlotsFrom 0 :=
  Ctx.NoSlots.slots.up (sΓ.slots hU)

/-! ## `⇑` through substitution: the equation, and present homes (docs §12.67, 3g) -/

/-- ⭐**`WFF.subst` through `⇑`**, with the home level present and T and 4 off: substitute into
    `⇑`'s view by `θ.up`. -/
theorem WFF.subst_up_of {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom d') [sΓ : Γ.HomeSlotsI d] [sΔ : Δ.HomeSlotsI d'] [fΔ : Δ.UpFreshI]
    (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true) (φ : WFF σ Γ.up d)
    (hT : ModalSys.T = false) (hF : ModalSys.Four = false) {l : SubstLevel σ Δ.homeD}
    (hl : (θ.home hU).topD = some l) :
    WFF.subst ι θ hθ hc hΓ hΔ (.up hU hh φ) =
      .up hU (Subst.up_data hc hU hh hl).2.2 (WFF.subst (Subst.upIdx θ Γ l)
        (θ.up Γ hU hF (fΔ.fresh hU hF).self l)
        (by obtain ⟨⟨_, hl', hlc⟩, -⟩ := Subst.up_data hc hU hh hl; exact Subst.ok_up hθ hl' hlc)
        (by obtain ⟨⟨_, hl', hlc⟩, hrest, -⟩ := Subst.up_data hc hU hh hl
            exact Subst.coh_up hθ hT hl' hlc hrest)
        (hΓ.up (sΓ.slots hU)) (hΔ.up (sΔ.slots hU)) (_sΓ := ⟨fun _ => (sΓ.slots hU).up⟩)
        (_sΔ := ⟨fun _ => (sΔ.slots hU).up⟩) (_fΔ := ⟨fun _ _ => (fΔ.fresh hU hF).up⟩) φ) := by
  simp only [WFF.subst, dif_pos (show ModalSys.T = false ∧ ModalSys.Four = false from ⟨hT, hF⟩)]
  split
  · rename_i l' hl'
    rw [hl] at hl'
    cases hl'
    rfl
  · rename_i hl'
    rw [hl] at hl'
    cases hl'

/-- `WFF.subst` through `⇑` with the home level absent is junk. -/
theorem WFF.subst_up_none {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom d') [Γ.HomeSlotsI d] [Δ.HomeSlotsI d'] [Δ.UpFreshI]
    (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true) (φ : WFF σ Γ.up d)
    (hl : (θ.home hU).topD = none) : WFF.subst ι θ hθ hc hΓ hΔ (.up hU hh φ) = .bot := by
  simp only [WFF.subst]
  split
  · split
    · rename_i l' hl'
      rw [hl] at hl'
      cases hl'
    · rfl
  · rfl

/-- `WFF.subst` through `⇑` under T or 4 is junk (docs §12.67, 3c). -/
theorem WFF.subst_up_TF {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom d') [Γ.HomeSlotsI d] [Δ.HomeSlotsI d'] [Δ.UpFreshI]
    (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true) (φ : WFF σ Γ.up d)
    (hTF : ¬ (ModalSys.T = false ∧ ModalSys.Four = false)) :
    WFF.subst ι θ hθ hc hΓ hΔ (.up hU hh φ) = .bot := by
  simp only [WFF.subst, dif_neg hTF]

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- A substitution's homes are **present** above the source's home `G`: every level there exists,
    over a target home. -/
def PresentC : (G : Ctx) → {o : Option Ctx} → SubstStack σ o → Prop
  | _, none, _ => False
  | ⟨_, _, _, _, none, _⟩, some _, st => st.top.isSome = true
  | ⟨_, _, _, _, some G₀, _⟩, some _, st => st.top.isSome = true ∧ PresentC G₀ st.rest
termination_by structural G => G

/-- ⭐**A substitution's homes are present** above the source's (`⇑` in force): what `Proof.subst`
    needs to send `⇑` through (an absent level sends `⇑φ` to `⊥`). -/
def HomesPresent (Γ : Ctx) (θ : Subst σ Δ) (hU : ModalSys.upOn = true) : Prop :=
  match Γ.home with
  | none => True
  | some G => PresentC G (θ.home hU)

theorem HomesPresent.topD {Γ : Ctx} {θ : Subst σ Δ} {hU : ModalSys.upOn = true}
    (hp : HomesPresent Γ θ hU) (hh : Γ.home.isSome = true) :
    ∃ l, (θ.home hU).topD = some l := by
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · cases hh
  rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> exact (hp : False).elim
  · rcases G with ⟨_, _, _, _, _ | G₀, _⟩
    · exact Option.isSome_iff_exists.mp hp
    · exact Option.isSome_iff_exists.mp hp.1

theorem HomesPresent.box {Γ : Ctx} {θ : Subst σ Δ} {hU : ModalSys.upOn = true}
    (hp : HomesPresent Γ θ hU) : HomesPresent Γ.boxIn θ.box hU := by
  change PresentC Γ (SubstStack.push (some ⟨θ.ty, θ.wit⟩) (θ.home hU))
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩ <;> rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · rfl
  · rfl
  · exact ⟨rfl, hp⟩
  · exact ⟨rfl, hp⟩

theorem HomesPresent.dia {Γ : Ctx} {θ : Subst σ Δ} {hU : ModalSys.upOn = true}
    (hp : HomesPresent Γ θ hU) (x y : VarSymb) : HomesPresent (Γ.diaIn x) (θ.dia x y) hU := by
  change PresentC Γ (SubstStack.push (some ⟨θ.ty, θ.wit⟩) (θ.home hU))
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩ <;> rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · rfl
  · rfl
  · exact ⟨rfl, hp⟩
  · exact ⟨rfl, hp⟩

theorem HomesPresent.up {Γ : Ctx} {θ : Subst σ Δ} {hU : ModalSys.upOn = true}
    (hp : HomesPresent Γ θ hU) {hF : ModalSys.Four = false} {hfr : Δ.UpFresh}
    {l : SubstLevel σ Δ.homeD} : HomesPresent Γ.up (θ.up Γ hU hF hfr l) hU := by
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · trivial
  rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> exact (hp : False).elim
  · rcases G with ⟨_, _, _, _, _ | G₀, _⟩
    · trivial
    · exact hp.2

/-- ⭐**A linked substitution** (docs §12.77): from a linked source (`Ctx.linked`, its items its
    home's objects along the arrow in), to a linked target containing its home's `□` view, with
    the items' entries the `□` view of the home level's.  What keeps `Proof.loopP`'s forward values
    forward values.  `θ.box` is linked by construction (`Subst.linkedSub_box`). -/
def LinkedSub (Γ : Ctx) (θ : Subst σ Δ) (hU : ModalSys.upOn = true) : Prop :=
  Γ.linked = true → Γ.home.isSome = true → Δ.linked = true ∧ Δ.homeD.boxIn.Le Δ ∧
    ∀ (h : Δ.homeD.boxIn.Le Δ) (l : SubstLevel σ Δ.homeD), (θ.home hU).topD = some l →
      ∀ (v : VarSymb) (T : VarType), v.lastProj = false → Γ.homeD.boxIn v = some T →
        θ v = (l.toSubstA.box v).mono h

/-- An unflagged source asks nothing. -/
theorem linkedSub_of_not {Γ : Ctx} {θ : Subst σ Δ} {hU : ModalSys.upOn = true}
    (h : Γ.linked = false) : LinkedSub Γ θ hU := fun hl => by rw [h] at hl; cases hl

/-- Nor does a source without a home. -/
theorem linkedSub_of_home_none {Γ : Ctx} {θ : Subst σ Δ} {hU : ModalSys.upOn = true}
    (h : Γ.home = none) : LinkedSub Γ θ hU := fun _ hh => by rw [h] at hh; cases hh

/-- ⭐**`Proof.subst`'s `⇑` conditions** (docs §12.67, 3g): T and 4 off (`WFF.subst`'s junk
    there), no slot at the source's homes, the target up-fresh at every home, the
    substitution's homes present, and the substitution linked at a linked source (§12.77). -/
structure UpOK (Γ : Ctx) (θ : Subst σ Δ) (hU : ModalSys.upOn = true) : Prop where
  T : ModalSys.T = false
  F : ModalSys.Four = false
  slots : Γ.HomeSlots 0
  fresh : Δ.UpFreshH
  present : HomesPresent Γ θ hU
  linked : LinkedSub Γ θ hU

end Subst

end V12M
