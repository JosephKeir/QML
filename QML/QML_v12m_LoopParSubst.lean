import QML.QML_v12m_Eq
import QML.QML_v12m_Open
import QML.QML_v12m_SubstId
import QML.QML_v12m_LoopHatSubst
import QML.QML_v12m_UpComm
import QML.QML_v12m_SubstAddWit

/-!
# The loop rule's parameters under substitution (docs §12.77)

`Proof.loopP`'s two sides, `WFF.loopHomeEx` and `WFF.loopCopyEx`, bind one slot per home
parameter.  Substitution goes under all of them at once (`Subst.underSlots`), fixes the slots,
and sends each parameter to its image by the home level (`TermList.subst`): on the home side by
the shift's naturality (`Term.subst_shift_natural`), on the loop side by linkage
(`Subst.LinkedSub`, read as agreement of the `□` view's top level with the home level).
-/

namespace V12M

variable [ModalSys]

variable {σ : Signature}

theorem SubE.mono_refl {Δ : Ctx} (h : Δ.Le Δ) : ∀ e : SubE σ Δ, e.mono h = e
  | .hide => rfl
  | .ren _ => rfl
  | .tm s => congrArg SubE.tm (Term.mono_refl h s)

/-- A reachable address is not rooted at a fresh name. -/
theorem Ctx.RootFresh.rt_ne {Δ : Ctx} {r : Root} (hfr : Δ.RootFresh r) :
    ∀ {w : VarSymb} {T : VarType}, Δ.ref w = some T → w.rt ≠ r
  | .root r', T, h, he => by
      change Δ (.root r') = some T at h
      have hrr : r' = r := he
      subst hrr
      rw [hfr.root] at h
      cases h
  | .step w s, T, h, he => by
      simp only [Ctx.ref] at h
      split_ifs at h with hs
      · cases hU : Δ.ref w with
        | none => rw [hU] at h; cases h
        | some U => exact Ctx.RootFresh.rt_ne hfr hU he
      · rw [hfr _ he] at h
        cases h

/-- Under a binder, the slot goes to the target slot. -/
theorem Subst.under_at_slot {Δ : Ctx} (θ : Subst σ Δ) (d d' : ℕ) (T : VarType)
    (h : Δ (.root (.bnd d')) = none) :
    (θ.under d d' T h).at (.root (.bnd d)) = .ren (.root (.bnd d')) := by
  change (θ.under d d' T h) (.root (.bnd d)) = _
  exact Subst.under_slot _ _ _ _ _

/-- `≡` between terms equal up to their annotations. -/
theorem eqH_sigma_congr (hO : ModalSys.Opt = true) {Γ : Ctx} {d : ℕ}
    {T : VarType} {a a' b b' : Ann T} {t : Term σ Γ T a} {t' : Term σ Γ T a'}
    {s : Term σ Γ T b} {s' : Term σ Γ T b'}
    (ht : (⟨a, t⟩ : Σ a, Term σ Γ T a) = ⟨a', t'⟩) (hs : (⟨b, s⟩ : Σ b, Term σ Γ T b) = ⟨b', s'⟩) :
    (eqH hO T t s : WFF σ Γ d) = eqH hO T t' s' := by
  cases ht
  cases hs
  rfl

/-- Substitute into each parameter. -/
def TermList.subst {K K' : Ctx} (ι : VarSymb → VarSymb) (θ : Subst σ K') (hθ : Subst.Ok K θ)
    (hc : Subst.Coh ι K θ) : {Bs : List VarType} → TermList σ K Bs → TermList σ K' Bs
  | _, .nil => .nil
  | _, .cons t ts => .cons (Term.subst ι θ hθ hc t) (TermList.subst ι θ hθ hc ts)

/-- `θ` under the slots of `Bs` (`Ctx.insertSlots`), as `WFF.subst` goes under their binders. -/
def Subst.underSlots {Δ : Ctx} (θ : Subst σ Δ) (hΔ : Δ.SlotsFrom 0) :
    (Bs : List VarType) → Subst σ (Δ.insertSlots 0 Bs)
  | [] => θ
  | B :: Bs => (θ.underSlots hΔ Bs).under (0 + Bs.length) (0 + Bs.length) (.VTypeBox B)
      (hΔ.insertSlots Bs).root

/-- The index map under the slots of `Bs`. -/
def VarSymb.shiftSlots (ι : VarSymb → VarSymb) : List VarType → VarSymb → VarSymb
  | [] => ι
  | _ :: Bs => VarSymb.shiftSlot (VarSymb.shiftSlots ι Bs) (0 + Bs.length) (0 + Bs.length)

theorem Subst.ok_underSlots {Γ Δ : Ctx} {θ : Subst σ Δ} (hθ : Subst.Ok Γ θ)
    (hΔ : Δ.SlotsFrom 0) : ∀ Bs, Subst.Ok (Γ.insertSlots 0 Bs) (θ.underSlots hΔ Bs)
  | [] => hθ
  | _ :: Bs => Subst.ok_under (Subst.ok_underSlots hθ hΔ Bs) _ _

theorem Subst.coh_underSlots {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {θ : Subst σ Δ}
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0) :
    ∀ Bs, Subst.Coh (VarSymb.shiftSlots ι Bs) (Γ.insertSlots 0 Bs) (θ.underSlots hΔ Bs)
  | [] => hc
  | _ :: Bs => Subst.coh_under (Subst.ok_underSlots hθ hΔ Bs)
      (Subst.coh_underSlots hθ hc hΓ hΔ Bs) (hΓ.insertSlots Bs) _ _

/-- Away from the slots, `θ` under them is `θ`, weakened. -/
theorem Subst.underSlots_at_ne {Δ : Ctx} (θ : Subst σ Δ) (hΔ : Δ.SlotsFrom 0) :
    ∀ (Bs : List VarType) {v : VarSymb}, (∀ n, v.rt ≠ .bnd n) →
      (θ.underSlots hΔ Bs).at v = (θ.at v).mono (Ctx.le_insertSlots hΔ Bs)
  | [], _, _ => (SubE.mono_refl _ _).symm
  | _ :: Bs, _, hv => by
      change (Subst.under _ _ _ _ _).at _ = _
      rw [Subst.at_under_ne _ _ _ (hv _), Subst.underSlots_at_ne θ hΔ Bs hv, SubE.mono_mono']

/-- The slots go to themselves. -/
theorem Subst.underSlots_fix {Δ : Ctx} (θ : Subst σ Δ) (hΔ : Δ.SlotsFrom 0) :
    ∀ (Bs : List VarType) (v : VarSymb) (T : VarType),
      (Ctx.empty.insertSlots 0 Bs) v = some T → θ.underSlots hΔ Bs v = .ren v
  | [], _, _, h => nomatch h
  | _ :: Bs, v, T, h => by
      by_cases hvr : v = .root (.bnd (0 + Bs.length))
      · subst hvr
        exact Subst.under_slot _ _ _ _ _
      · change (if v = _ then _ else _) = _
        rw [if_neg hvr, Subst.underSlots_fix θ hΔ Bs v T (Ctx.insert_ne_some h hvr)]
        rfl

/-- Under the slots, the top home level is the one outside them. -/
theorem Subst.underSlots_topD {Δ : Ctx} (θ : Subst σ Δ) (hΔ : Δ.SlotsFrom 0)
    (hU : ModalSys.upOn = true) {l₀ : SubstLevel σ Δ.homeD} (h₀ : (θ.home hU).topD = some l₀) :
    ∀ Bs, ∃ lk : SubstLevel σ (Δ.insertSlots 0 Bs).homeD,
      ((θ.underSlots hΔ Bs).home hU).topD = some lk ∧ HEq lk l₀
  | [] => ⟨l₀, h₀, HEq.rfl⟩
  | _ :: Bs => Subst.underSlots_topD θ hΔ hU h₀ Bs

omit [ModalSys] in
theorem Ctx.insertSlots_homeD (X : Ctx) (d : ℕ) (Bs : List VarType) :
    (X.insertSlots d Bs).homeD = X.homeD :=
  congrArg (fun o => Option.getD o Ctx.empty) (Ctx.insertSlots_home X d Bs)

/-- Agreement with a level carries over to an equal level of an equal context. -/
theorem SubstLevel.simT_heq {E E' K K' : Ctx} (e : E = E') {lk : SubstLevel σ E}
    {l₀ : SubstLevel σ E'} (h : HEq lk l₀) (m : Subst σ K') (hK : K'.Le E) (hK₀ : K'.Le E')
    (hs : Subst.SimT K l₀.toSubstA (m.mono hK₀)) : Subst.SimT K lk.toSubstA (m.mono hK) := by
  subst e
  cases h
  exact hs

/-- A term of `X` weakened under the slots, substituted under them, is the term substituted and
    weakened. -/
theorem Term.subst_underSlots_mono {X X' : Ctx} (θ : Subst σ X') {ι : VarSymb → VarSymb}
    (hθ : Subst.Ok X θ) (hc : Subst.Coh ι X θ) (hX : X.SlotsFrom 0) (hX' : X'.SlotsFrom 0)
    (Bs : List VarType) (hle : X.Le (X.insertSlots 0 Bs)) (hle' : X'.Le (X'.insertSlots 0 Bs))
    {T : VarType} {a : Ann T} (s : Term σ X T a) :
    (⟨_, Term.subst (VarSymb.shiftSlots ι Bs) (θ.underSlots hX' Bs)
        (Subst.ok_underSlots hθ hX' Bs) (Subst.coh_underSlots hθ hc hX hX' Bs)
        (Term.mono hle s)⟩ : Σ b, Term σ _ T b) =
      ⟨_, Term.mono hle' (Term.subst ι θ hθ hc s)⟩ := by
  rw [Term.subst_mono, Term.mono_subst]
  refine Term.subst_congr _ _ _ _ _ _ (fun v U hv => ?_) s
  rw [Subst.underSlots_at_ne θ hX' Bs
    (fun n => Ctx.RootFresh.rt_ne (hX.rootFresh (Nat.zero_le n)) hv), Subst.at_mono]
  exact .refl _

/-- Substitution fixes a formula of a context without witnesses or a home whose declarations it
    fixes, weakened into the source. -/
theorem WFF.subst_mono_fix {ι : VarSymb → VarSymb} {C Γ Δ : Ctx} {d : ℕ} (h : C.Le Γ)
    (h' : C.Le Δ) (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d) (hC : C.SlotsFrom d)
    (hr : ∀ v T, C v = some T → θ v = .ren v) (hw : ∀ y X, C.wit y = some X → False)
    (hh : C.home = none) (φ : WFF σ C d) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.mono h φ) = WFF.mono h' φ := by
  have hs : Subst.Sim C θ ((Subst.idS σ C).mono h') :=
    Subst.sim_of (fun v T _ hv => by rw [hr v T hv]; exact .refl _)
      (fun _ y X hy => (hw y X hy).elim)
  have hsh : Subst.SimHomes C θ ((Subst.idS σ C).mono h') := by
    intro hU
    simp only [hh]
  have e := (WFF.subst_mono h θ hθ hc hC hΓ hΔ φ).trans
    ((WFF.subst_congr θ ((Subst.idS σ C).mono h') (hθ.restrict h) (Subst.ok_mono Subst.ok_idS h')
      (hc.restrict h) (Subst.coh_mono Subst.coh_idS h') hC hΔ hs φ hsh).trans
      (WFF.mono_subst h' (Subst.idS σ C) Subst.ok_idS Subst.coh_idS hC hC hΔ φ).symm)
  rw [WFF.subst_id] at e
  exact e

omit [ModalSys] in
/-- The slots of `Ctx.empty.insertSlots` are its only declarations. -/
theorem Ctx.empty_insertSlots_slots (Bs : List VarType) :
    (Ctx.empty.insertSlots 0 Bs).SlotsFrom (0 + Bs.length) :=
  Ctx.SlotsFrom.insertSlots ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ Bs

/-- ⭐**The home side under substitution**: each parameter's equation goes to its image's, by the
    shift's naturality, given that `θ` one level out is the home level `l` (`hat`). -/
theorem WFF.subst_loopHomeEx {G G' X X' : Ctx} (hO : ModalSys.Opt = true)
    (hS : Subst.ShiftFits G X) (hS' : Subst.ShiftFits G' X') (hX : X.SlotsFrom 0)
    (hX' : X'.SlotsFrom 0) (θ : Subst σ X') {ι : VarSymb → VarSymb} (hθ : Subst.Ok X θ)
    (hc : Subst.Coh ι X θ) (l : Subst σ G') {ιl : VarSymb → VarSymb} (hl : Subst.Ok G l)
    (hlc : Subst.Coh ιl G l) (hT : ModalSys.T = false)
    (hat : ∀ v T, G.ref v = some T → θ.at v.upShift = (l.at v).upShiftE hS') :
    ∀ {Bs : List VarType} (ps : TermList σ G.boxIn Bs)
      (φ : WFF σ (X.insertSlots 0 Bs) (0 + Bs.length))
      (φ' : WFF σ (X'.insertSlots 0 Bs) (0 + Bs.length)),
      WFF.subst (VarSymb.shiftSlots ι Bs) (θ.underSlots hX' Bs) (Subst.ok_underSlots hθ hX' Bs)
        (Subst.coh_underSlots hθ hc hX hX' Bs) (hX.insertSlots Bs) (hX'.insertSlots Bs) φ = φ' →
      WFF.subst ι θ hθ hc hX hX' (WFF.loopHomeEx hO hS hX ps φ) =
        WFF.loopHomeEx hO hS' hX' (ps.subst ιl l.box (Subst.ok_box hl) (Subst.coh_box hl hlc)) φ'
  | _, .nil, _, _, h => h
  | _, .cons (B := B) (Bs := Bs) t ps, φ, φ', h => by
      refine WFF.subst_loopHomeEx hO hS hS' hX hX' θ hθ hc l hl hlc hT hat ps _ _ ?_
      refine congrArg (WFF.ex _) (congrArg₂ WFF.and ?_ h)
      rw [WFF.subst_eqH]
      refine eqH_sigma_congr hO ?_ ?_
      · exact Term.subst_eta_renAt _ _ _ _ _ _ _ _ (Subst.under_at_slot _ _ _ _ _)
      · have hle' : X'.Le (X'.insertSlots 0 (B :: Bs)) :=
          (Ctx.le_insertSlots hX' _).trans (Ctx.le_insert (hX'.insertSlots _).root _)
        refine (Term.subst_underSlots_mono θ hθ hc hX hX' (B :: Bs) _ hle' _).trans ?_
        exact congrArg (fun p : Σ b, Term σ X' (.VTypeBox B) b =>
            (⟨p.1, Term.mono hle' p.2⟩ : Σ b, Term σ (X'.insertSlots 0 (B :: Bs)) (.VTypeBox B) b))
          (Term.subst_shift_natural hS hS' θ l hθ hc hl hlc hT hat (Term.boxtm t))

/-- ⭐**The loop side under substitution**: each copy's equation goes to its image's, given that
    `θ`'s top home level agrees on `K` with `m`, weakened (`hs`: linkage). -/
theorem WFF.subst_loopCopyEx {K K' H H' X X' : Ctx} (hU : ModalSys.upOn = true)
    (hO : ModalSys.Opt = true) (hX : X.SlotsFrom 0) (hX' : X'.SlotsFrom 0)
    (hXh : X.home = some H) (hXh' : X'.home = some H') (hle : K.Le H) (hle' : K'.Le H')
    (θ : Subst σ X') {ι : VarSymb → VarSymb} (hθ : Subst.Ok X θ) (hc : Subst.Coh ι X θ)
    (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
    {l₀ : SubstLevel σ X'.homeD} (h₀ : (θ.home hU).topD = some l₀)
    (m : Subst σ K') {ιm : VarSymb → VarSymb} (hm : Subst.Ok K m) (hmc : Subst.Coh ιm K m)
    (hK₀ : K'.Le X'.homeD) (hs : Subst.SimT K l₀.toSubstA (m.mono hK₀)) :
    ∀ {Bs : List VarType} (ps : TermList σ K Bs)
      (φ : WFF σ (X.insertSlots 0 Bs) (0 + Bs.length))
      (φ' : WFF σ (X'.insertSlots 0 Bs) (0 + Bs.length)),
      WFF.subst (VarSymb.shiftSlots ι Bs) (θ.underSlots hX' Bs) (Subst.ok_underSlots hθ hX' Bs)
        (Subst.coh_underSlots hθ hc hX hX' Bs) (hX.insertSlots Bs) (hX'.insertSlots Bs) φ = φ' →
      WFF.subst ι θ hθ hc hX hX' (WFF.loopCopyEx hU hO hX hXh hle ps φ) =
        WFF.loopCopyEx hU hO hX' hXh' hle' (ps.subst ιm m hm hmc) φ'
  | _, .nil, _, _, h => h
  | _, .cons (B := B) (Bs := Bs) t ps, φ, φ', h => by
      refine WFF.subst_loopCopyEx hU hO hX hX' hXh hXh' hle hle' θ hθ hc hT hF h₀ m hm hmc hK₀ hs
        ps _ _ ?_
      refine congrArg (WFF.ex _) (congrArg₂ WFF.and ?_ h)
      have hC : (X.insertSlots 0 (B :: Bs)).home = some H := (Ctx.insertSlots_home X 0 _).trans hXh
      have hC' : (X'.insertSlots 0 (B :: Bs)).home = some H' :=
        (Ctx.insertSlots_home X' 0 _).trans hXh'
      obtain ⟨lk, hlk, elk⟩ := Subst.underSlots_topD θ hX' hU h₀ (B :: Bs)
      refine (WFF.subst_up_of _ _ _ _ _ hU _ _ hT hF hlk).trans (congrArg (WFF.up hU _) ?_)
      rw [WFF.subst_eqH]
      refine eqH_sigma_congr hO ?_ ?_
      · refine Term.subst_eta_renAt _ _ _ B _ _ _ _ ?_
        rw [Subst.at_nonproj _ rfl, Subst.up_ty_back, Subst.at_nonproj _ rfl]
        rw [show (θ.underSlots hX' (B :: Bs)).ty (.root (.bnd (0 + Bs.length))) =
          .ren (.root (.bnd (0 + Bs.length))) from Subst.under_slot _ _ _ _ _]
        rfl
      · have hK : K'.Le (X'.insertSlots 0 (B :: Bs)).homeD :=
          hle'.trans (Ctx.le_of_eq (congrArg (fun o => Option.getD o Ctx.empty) hC').symm)
        have hsk := SubstLevel.simT_heq (Ctx.insertSlots_homeD X' 0 (B :: Bs)) elk m hK hK₀ hs
        have hd := Subst.up_data (Subst.coh_underSlots hθ hc hX hX' (B :: Bs)) hU
          (by rw [hC]; rfl) hlk
        refine (Term.subst_shift_natural (Subst.ShiftFits.upFrom _ _)
          (Subst.ShiftFits.upFrom _ _) _ lk.toSubstA _ _ (Subst.okA hd.1) (Subst.cohA hd.1) hT
          (fun v _ _ => Subst.at_up_shift _ _ hU hF _ lk hT v) _).trans ?_
        have e : (⟨_, Term.subst _ lk.toSubstA (Subst.okA hd.1) (Subst.cohA hd.1)
            (Term.mono (hle.trans
              (Ctx.le_of_eq (congrArg (fun o => Option.getD o Ctx.empty) hC).symm)) t)⟩ :
              Σ b, Term σ (X'.insertSlots 0 (B :: Bs)).homeD B b) =
            ⟨_, Term.mono hK (Term.subst ιm m hm hmc t)⟩ := by
          rw [Term.subst_mono, Term.mono_subst]
          exact Term.subst_congr _ _ _ _ _ _ hsk t
        exact congrArg (fun p : Σ b, Term σ (X'.insertSlots 0 (B :: Bs)).homeD B b =>
          (⟨_, Term.subst VarSymb.upShift (Subst.shiftS _)
            (Subst.ok_shiftS (Subst.ShiftFits.upFrom _ _))
            (Subst.coh_shiftS (Subst.ShiftFits.upFrom _ _)) p.2⟩ :
              Σ b, Term σ (X'.insertSlots 0 (B :: Bs)).up B b)) e

end V12M
