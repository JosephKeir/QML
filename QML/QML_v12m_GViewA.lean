import QML.QML_v12m_GViewSubst
import QML.QML_v12m_GEdgeWit

/-!
# QML v12m — the growing tree: strong 4's pull-backs with arrow witnesses

`GView`'s and `GViewSubst`'s pull-backs for K4 and KD4 with `◇⁰` (arrow witnesses, `keepOpt`
off; docs §12.58, 4d-C).  The views pulled back have witnesses.  In a `□` view none is opened, so
every witness goes to `.absent`.  In `z`'s `◇` view `z` is opened, so it goes to the lifted root's
witness: by a renaming when `x` is lifted to `η z` (`pullDA`), by a term entry when `x` is lifted to
`z`'s view tuple (`pullSA`; `Subst.Coh.opened` asks for the content's entry as the witness's body,
so the content goes to the term `η(x.dia.fst)`).  The composite with the edge needs only the
item part (`Term.subst_comp_sig` asks `SimT`), so the arguments are `GViewSubst`'s.

* `Subst.atShiftW`: `atShift` with witness entries, read at the shifted witness (`shiftW`); its
  index map `Subst.shiftIdxW` reads a witness's own index there.
* `pullBoxSA`, `pullDA`, `pullSA`, with `Ok` and `Coh`.
* ⭐`subst_shift_pullBoxA`, `subst_shift_pullDA`, `subst_shift_pullSA`: a pulled-back term kept
  along the edge is itself.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

open BArrow

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- `atShift` with witness entries: a witness read at its shifted witness. -/
def atShiftW (Ψ : Subst σ Δ) : Subst σ Δ where
  ty v := Ψ.at (v.shift 0)
  wit y := Ψ.wit (y.shiftW 0)

theorem at_atShiftW (Ψ : Subst σ Δ) : ∀ v : VarSymb, (atShiftW Ψ).at v = Ψ.at (v.shift 0)
  | .root _ => rfl
  | .step v s => by
      by_cases hs : s.isStruct = true
      · change (if s.isStruct then ((atShiftW Ψ).at v).proj s else _) = _
        rw [if_pos hs, at_atShiftW Ψ v, VarSymb.shift_proj (Step.isProj_of_isStruct hs)]
        change _ = (if s.isStruct then (Ψ.at (v.shift 0)).proj s else _)
        rw [if_pos hs]
      · rw [at_nonproj _ (show (VarSymb.step v s).lastProj = false from
          Bool.eq_false_iff.mpr hs)]
        rfl

/-- `atShift`'s index map, a witness's own index (a level-free address) at its shifted witness. -/
def shiftIdxW (ι : VarSymb → VarSymb) (y : VarSymb) : VarSymb :=
  if Step.levels y.path = 0 then ι (y.shiftW 0) else ι (y.shift (Step.levels y.path - 1))

theorem ok_atShiftW {Γ Γ' : Ctx} (C : Ctx.Shifts 0 Γ Γ') {Ψ : Subst σ Δ} (hΨ : Ok Γ' Ψ) :
    Ok Γ (atShiftW Ψ) :=
  ⟨fun v T hlp hv => okRef_at hΨ (C v T ((Ctx.ref_nonproj Γ hlp).trans hv)),
    fun hO y X h => hΨ.2 hO _ X (C.wit y X h)⟩

/-- A shift sends a witness's content to its shifted witness's. -/
theorem _root_.V12M.Ctx.Shifts.dia_shiftW {Γ Γ' : Ctx} (C : Ctx.Shifts 0 Γ Γ') {y : VarSymb}
    {X : VarType}
    (h : Γ (.step y .dia) = some X) : Γ' (.step (y.shiftW 0) .dia) = some X := by
  have := C.ty _ _ ((Ctx.ref_nonproj Γ rfl).trans h)
  rw [VarSymb.shift_dia_shiftW] at this
  exact (Ctx.ref_nonproj Γ' rfl).symm.trans this

/-- ⭐**`atShift` with witnesses is coherent**: items as `coh_atShift`; a witness's own paths land
    at its shifted witness's (`shift_dia_shiftW`). -/
theorem coh_atShiftW {Γ Γ' : Ctx} (C : Ctx.Shifts 0 Γ Γ') {Ψ : Subst σ Δ} (hΨ : Ok Γ' Ψ)
    {ι : VarSymb → VarSymb} (hc : Coh ι Γ' Ψ)
    (hlv : ∀ v T, v.lastProj = false → Γ v = some T → Step.levels v.path = 1)
    (hwp : ∀ y X, Γ.wit y = some X → Step.levels y.path = 0)
    (hat : ∀ y X, Γ (.step y .at) = some X → False := by noat_triv) :
    Coh (shiftIdxW ι) Γ (atShiftW Ψ) := by
  refine coh_of (ok_atShiftW C hΨ) (fun v T hlp hv p => ?_) (fun hO y X hy p hp => ?_)
    (fun hO y X z hy hd hz => ?_) (fun hO y X z hy hd hz hw => ?_)
    (fun y X _ _ h => (hat y X h).elim) (fun y X _ _ h => (hat y X h).elim)
  · change (Ψ.at (v.shift 0)).idxAlong p = _
    rw [hc _ _ (C v T ((Ctx.ref_nonproj Γ hlp).trans hv)) p]
    unfold shiftIdxW
    rw [VarSymb.ext_path, Step.levels_append, hlv v T hlp hv, if_neg (by omega),
      show 1 + Step.levels p - 1 = 0 + Step.levels p by omega, VarSymb.shift_ext]
  · change (Ψ.wit (y.shiftW 0)).Lands p at hp
    change (Ψ.wit (y.shiftW 0)).idxAlong p = _
    rw [hc.wit hO _ X (C.wit y X hy) p hp]
    have hl0 := hwp y X hy
    rcases p with _ | ⟨s, k⟩
    · unfold shiftIdxW
      rw [if_pos (by simpa using hl0)]
      rfl
    · obtain rfl := WitE.lands_cons hp
      unfold shiftIdxW
      have hlk : Step.levels (y.ext (.dia :: k)).path = 1 + Step.levels k := by
        rw [VarSymb.ext_path, Step.levels_append, hl0, Step.levels_cons, if_neg (by decide)]
        omega
      rw [hlk, if_neg (by omega), show 1 + Step.levels k - 1 = 0 + Step.levels k by omega]
      change ι ((VarSymb.step (y.shiftW 0) .dia).ext k) =
        ι (((VarSymb.step y .dia).ext k).shift (0 + Step.levels k))
      rw [VarSymb.shift_ext, VarSymb.shift_dia_shiftW]
  · change (Ψ.at ((VarSymb.step y .dia).shift 0)).mono _ = (Ψ.wit (y.shiftW 0)).optBody z
    rw [VarSymb.shift_dia_shiftW, Subst.at_nonproj _ rfl]
    exact hc.opened hO (y.shiftW 0) X z (C.wit y X hy) (C.dia_shiftW hd) hz
  · exact hc.openedTo hO (y.shiftW 0) X z (C.wit y X hy) (C.dia_shiftW hd) hz hw

theorem preShift_atShiftW (Γ : Ctx) (Ψ : Subst σ Δ) : PreShift 0 Γ Ψ (atShiftW Ψ) :=
  fun v _ _ => by
    rw [at_atShiftW]
    exact .refl _

end Subst

variable {σ : Signature}

/-- A world language's witnesses have level-free addresses. -/
theorem levels_wit_ctxOf {Γ : Ctx} [hf : Γ.Flat] {y : VarSymb} {X : VarType}
    (hy : Γ.boxIn.wit y = some X) : Step.levels y.path = 0 :=
  levels_ppath (hf.addr (Ctx.boxIn_wit.mp hy).2.2).1

namespace GArrow

/-! ## The `□` view -/

/-- The `□` pull-back with witness entries: every witness absent (none is opened). -/
def pullBoxSA {Δ : Ctx} (l : List Entry) (r : VarSymb) : Subst σ Δ :=
  { pullBoxS (σ := σ) (Δ := Δ) l r with wit := fun _ => .absent }

theorem ok_pullBoxSA (hF : ModalSys.Four = true) {Γ : Ctx} {l : List Entry}
    {r : VarSymb} (hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l)))) :
    Subst.Ok (ctxOfE l).boxIn (pullBoxSA (σ := σ) (Δ := Γ.boxIn) l r) :=
  ⟨okTy_pullBoxS hF hr, fun _ _ _ _ => trivial⟩

theorem coh_pullBoxSA (hF : ModalSys.Four = true) {Γ : Ctx} {l : List Entry}
    {r : VarSymb} (hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l)))) :
    Subst.Coh (pullBoxIdx l r) (ctxOfE l).boxIn (pullBoxSA (σ := σ) (Δ := Γ.boxIn) l r) :=
  Subst.coh_of (ok_pullBoxSA hF hr) (cohTy_pullBoxS hF hr)
    (fun _ _ _ _ _ hp => (hp : False).elim)
    (fun _ y X _ _ hyd _ => by rw [boxIn_dia_none] at hyd; cases hyd)
    (fun _ y X _ _ hyd _ _ => by rw [boxIn_dia_none] at hyd; cases hyd)
    (fun y X _ _ hyd _ => by rw [boxIn_at_none] at hyd; cases hyd)
    (fun y X _ _ hyd _ => by rw [boxIn_at_none] at hyd; cases hyd)

/-- ⭐**Keeping a pulled-back `□`-view term along a `□` view tuple's edge gives it back**, with
    arrow witnesses. -/
theorem subst_shift_pullBoxA (hF : ModalSys.Four = true) {l l' : List Entry} {Δ : Ctx}
    (hle : (ctxOfE l).Le Δ) {r : VarSymb}
    (hr : (ctxOfE l').ref r = some (.VTypeBox (itemsTy (boxItems l))))
    {ι : VarSymb → VarSymb} (E : Subst σ Δ) (hE : Subst.Ok (ctxOfE l').boxIn E)
    (hcE : Subst.Coh ι (ctxOfE l').boxIn E)
    (hent : E.at (.step r .keep) = .tm (Term.mono hle (GArrow.boxTuple (σ := σ) hF l).2.2.2))
    {A : VarType} {a : Ann A} (b : Term σ (ctxOfE l).boxIn A a) :
    (⟨_, Term.subst ι E.box (Subst.ok_box hE) (Subst.coh_box hE hcE)
        (Term.shift (Ctx.shifts_boxIn_boxIn hF (ctxOfE l'))
          (Term.subst (pullBoxIdx l r) (pullBoxSA l r) (ok_pullBoxSA hF hr) (coh_pullBoxSA hF hr)
            b))⟩ : Σ c, Term σ Δ.boxIn A c) =
      ⟨_, Term.mono hle.boxIn b⟩ := by
  have C := Ctx.shifts_boxIn_boxIn hF (ctxOfE l')
  have okA := Subst.ok_atShiftW C (Subst.ok_box hE)
  have cohA := Subst.coh_atShiftW C (Subst.ok_box hE) (Subst.coh_box hE hcE) levels_boxIn_ctxOf
    (fun _ _ hy => levels_wit_ctxOf hy) (fun y X h => by rw [boxIn_at_none] at h; cases h)
  have hsim : Subst.SimT (ctxOfE l).boxIn (Subst.idS σ Δ.boxIn)
      ((pullBoxSA l r).comp (Subst.atShiftW E.box) okA cohA) := by
    refine Subst.simT_of fun v T _ hb => ?_
    change SubE.Sim T (.ren v) ((pullBoxS l r v).comp _ okA cohA)
    have hm := mem_boxItems hb
    have hany : (boxItems l).any (·.1 == v) = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
    have hlt := findIdx_lt_boxItems hm
    rw [pullBoxS_item hany]
    change SubE.Sim T (.ren _) ((Subst.atShiftW E.box).at _)
    rw [Subst.at_atShiftW, shift_ext_ppath _ (itemPath_ppath _), Subst.at_ext_ppath _ _ _
      (itemPath_ppath _), at_inner_boxTuple hF hle E hent, projs_itemsTm _ _ _ hlt]
    refine SubE.sim_ren_eta' _ (getElem_findIdx_boxItems hm) ?_
    have e := boxItems_spec hF l _ (List.getElem_mem hlt)
    rw [getElem_findIdx_boxItems hm, hb] at e
    exact (Option.some.inj e).symm
  exact (Term.subst_shift C _ _ _ _ okA cohA (Subst.preShift_atShiftW _ _) _).trans
    ((Term.subst_comp_sig (pullBoxSA l r) _ (Subst.idS σ Δ.boxIn) (ok_pullBoxSA hF hr)
      (coh_pullBoxSA hF hr) okA cohA (Subst.ok_idS_le hle.boxIn)
      (Subst.coh_idS_le hle.boxIn) hsim b).trans
      (Term.subst_idS_mono hle.boxIn _ _ b))


/-! ## Both lifts: `x` lifted to `η z`, `r` to the `□` view tuple -/

/-- An address with a level step, extended, is not a level-free one. -/
theorem ext_ne_of_levels {v w : VarSymb} (p : List Step) (hv : Step.levels v.path = 1)
    (hw : Step.levels w.path = 0) : v.ext p ≠ w := fun e => by
  have := congrArg (fun a : VarSymb => Step.levels a.path) e
  simp only [VarSymb.ext_path, Step.levels_append, hv, hw] at this
  omega

/-- A level-free address's content path is not the address. -/
theorem ext_dia_ne {y : VarSymb} (hy : Step.levels y.path = 0) (k : List Step) :
    y.ext (.dia :: k) ≠ y := fun e => by
  have := congrArg (fun a : VarSymb => Step.levels a.path) e
  simp only [VarSymb.ext_path, Step.levels_append, hy, Step.levels_cons] at this
  rw [if_neg (by decide)] at this
  omega

/-- The pull-back of `z`'s view to `x` lifted to `η z`, with witness entries: `z ↦ x`, every
    other witness absent. -/
def pullDA {Δ : Ctx} (l : List Entry) (z x r : VarSymb) : Subst σ Δ :=
  { pullD (σ := σ) (Δ := Δ) l z x r with wit := fun y => if y = z then .ren x else .absent }

/-- Its index map: `z` itself at `x`. -/
def pullDIdxA (l : List Entry) (z x r : VarSymb) (a : VarSymb) : VarSymb :=
  if a = z then x else pullDIdx l z x r a

theorem pullDIdx_dia (l : List Entry) {z x r : VarSymb} (hzp : PPath z.path) (q : List Step) :
    pullDIdx l z x r ((VarSymb.step z .dia).ext q) = x.ext (.dia :: q) := by
  unfold pullDIdx
  rw [VarSymb.ext_path, VarSymb.ext_rt,
    show (VarSymb.step z .dia).path ++ q = z.path ++ .dia :: q by
      change (z.path ++ [.dia]) ++ q = _
      simp,
    Step.splitLvl_append hzp rfl q]
  simp only [VarSymb.rt, ← eq_root_ext, if_true]

theorem ok_pullDA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true) {Γ : Ctx}
    {l : List Entry} {z x r : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : Γ.ref x = some (.VTypeDia Z))
    (hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l)))) (hk : ModalSys.keepOpt = false) :
    Subst.Ok ((ctxOfE l).diaIn z) (pullDA (σ := σ) (Δ := Γ.diaIn x) l z x r) := by
  refine ⟨okTy_pullD hF hz hx hr hk, fun _ y X hy => ?_⟩
  change (if y = z then WitE.ren x else .absent).OkW X
  split_ifs with hyz
  · subst hyz
    obtain ⟨-, -, hyX⟩ := Ctx.boxIn_wit.mp hy
    rw [hz] at hyX
    cases hyX
    exact Ctx.boxIn_wit.mpr ⟨(ModalSys.arrowWit_iff.mp hwa).1, (ModalSys.arrowWit_iff.mp hwa).2,
      hx⟩
  · trivial

theorem coh_pullDA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true) {Γ : Ctx}
    {l : List Entry} {z x r : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : Γ.ref x = some (.VTypeDia Z))
    (hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l)))) (hk : ModalSys.keepOpt = false) :
    Subst.Coh (pullDIdxA l z x r) ((ctxOfE l).diaIn z)
      (pullDA (σ := σ) (Δ := Γ.diaIn x) l z x r) := by
  have hzp : PPath z.path := (reach_ppathC inferInstance hz).1
  refine Subst.coh_of (ok_pullDA hF hwa hz hx hr hk) (fun v T hl hv p => ?_)
    (fun _ y X _ p hp => ?_) (fun _ y X w _ hd hw => ?_) (fun _ y X w _ hd hw _ => ?_)
    (hopenT := (fun y X _ _ h _ => absurd (Ctx.diaIn_at h).1 (by rw [hk]; decide)))
    (hopenToT := (fun y X _ _ h _ => absurd (Ctx.diaIn_at h).1 (by rw [hk]; decide)))
  · change ((pullD l z x r) v).idxAlong p = _
    rw [cohTy_pullD hF hz hx hr hk v T hl hv p]
    unfold pullDIdxA
    rw [if_neg (ext_ne_of_levels p (levels_diaIn_ctxOf hz hk v T hl hv) (levels_ppath hzp))]
  · change (if y = z then WitE.ren x else .absent).Lands p at hp
    change (if y = z then WitE.ren x else .absent).idxAlong p = _
    split_ifs at hp ⊢ with hyz
    · subst hyz
      rcases p with _ | ⟨s, k⟩
      · exact (if_pos rfl).symm
      · obtain rfl := WitE.lands_cons hp
        unfold pullDIdxA
        rw [if_neg (ext_dia_ne (levels_ppath hzp) k)]
        exact (pullDIdx_dia l hzp k).symm
    · exact (hp : False).elim
  · obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hd
    change (if y = y then WitE.ren x else .absent).idxAlong [] = w at hw
    rw [if_pos rfl] at hw
    change x = w at hw
    subst hw
    change ((pullD l y x r) (.step y .dia)).mono _ =
      (if y = y then WitE.ren x else .absent).optBody x
    rw [pullD_dia, if_pos rfl]
    rfl
  · obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hd
    change (if y = y then WitE.ren x else .absent).idxAlong [] = w at hw
    rw [if_pos rfl] at hw
    change x = w at hw
    subst hw
    exact ⟨Z, Ctx.boxIn_wit.mpr ⟨(ModalSys.arrowWit_iff.mp hwa).1,
      (ModalSys.arrowWit_iff.mp hwa).2, hx⟩,
      (Ctx.ref_nonproj _ rfl).symm.trans (Ctx.ref_diaIn_of hx hk)⟩

/-- ⭐**Keeping a pulled-back view term along the lift edges gives it back** (D-H3), with arrow
    witnesses: `subst_shift_pullD`'s argument. -/
theorem subst_shift_pullDA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    (hk : ModalSys.keepOpt = false) {l l' : List Entry} {Δ : Ctx}
    (hle : (ctxOfE l).Le Δ) {z x r : VarSymb} {Z : VarType}
    (hz : (ctxOfE l).ref z = some (.VTypeDia Z)) (hx : (ctxOfE l').ref x = some (.VTypeDia Z))
    (hr : (ctxOfE l').ref r = some (.VTypeBox (itemsTy (boxItems l))))
    {ι : VarSymb → VarSymb} (E : Subst σ Δ) (hE : Subst.Ok (ctxOfE l').boxIn E)
    (hcE : Subst.Coh ι (ctxOfE l').boxIn E)
    (hentx : E.at (.step x .keep) = .tm (Term.mono hle (GArrow.etaTerm (σ := σ) l z Z hz).2.2.2))
    (hentr : E.at (.step r .keep) =
      .tm (Term.mono hle (GArrow.boxTuple (σ := σ) hF l).2.2.2))
    {A : VarType} {a : Ann A} (u : Term σ ((ctxOfE l).diaIn z) A a) :
    (⟨_, Term.subst ι E hE hcE (Term.diatm (.step x .keep) (Ctx.exists_keep_dia hF ⟨_, hx⟩)
        (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE l') x)
          (Term.subst (pullDIdxA l z x r) (pullDA l z x r) (ok_pullDA hF hwa hz hx hr hk)
            (coh_pullDA hF hwa hz hx hr hk) u)))⟩ : Σ b, Term σ Δ (.VTypeDia A) b) =
      ⟨_, Term.mono hle (Term.diatm z ⟨Z, hz⟩ u)⟩ := by
  have hxk : (ctxOfE l').boxIn.ref (.step x .keep) = some (.VTypeDia Z) :=
    Ctx.ref_keep_of' hF hx VarType.keepable_dia
  have hwz : ι (.step x .keep) = z := by
    have := hcE _ _ hxk []
    rw [hentx] at this
    exact this.symm
  have C := Ctx.shifts_diaIn_keep hF (ctxOfE l') x
  have hlv := levels_diaIn_ctxOf hx hk
  have key : ∀ (y : VarSymb) (_hy : y = z) (P : ∃ Y, Δ.ref y = some (.VTypeDia Y))
      (p : Subst.Ok ((ctxOfE l').boxIn.diaIn (.step x .keep)) (E.dia (.step x .keep) y))
      (q : Subst.Coh ι ((ctxOfE l').boxIn.diaIn (.step x .keep)) (E.dia (.step x .keep) y)),
      (⟨_, Term.diatm y P (Term.subst ι (E.dia (.step x .keep) y) p q
          (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE l') x)
            (Term.subst (pullDIdxA l z x r) (pullDA l z x r) (ok_pullDA hF hwa hz hx hr hk)
              (coh_pullDA hF hwa hz hx hr hk) u)))⟩ : Σ b, Term σ Δ (.VTypeDia A) b) =
        ⟨_, Term.mono hle (Term.diatm z ⟨Z, hz⟩ u)⟩ := by
    intro y hy P p q
    cases hy
    refine sig_diatm ?_
    have okA := Subst.ok_atShiftW C p
    have cohA := Subst.coh_atShiftW C p q hlv (fun _ _ hy => levels_wit_ctxOf hy)
      (fun _ _ h => absurd (Ctx.diaIn_at h).1 (by rw [hk]; decide))
    have hsim : Subst.SimT ((ctxOfE l).diaIn z) (Subst.idS σ (Δ.diaIn z))
        ((pullDA l z x r).comp (Subst.atShiftW (E.dia (.step x .keep) z)) okA cohA) := by
      refine Subst.simT_of fun v T _ hv => ?_
      change SubE.Sim T (.ren v) ((pullD l z x r v).comp _ okA cohA)
      by_cases hvz : v = .step z .dia
      · subst hvz
        rw [pullD_dia]
        change SubE.Sim T (.ren _) ((Subst.atShiftW (E.dia (.step x .keep) z)).at _)
        rw [Subst.at_atShiftW,
          show (VarSymb.step x .dia).shift 0 = VarSymb.step (.step x .keep) .dia from rfl,
          Subst.at_nonproj _ rfl]
        change SubE.Sim T (.ren _) (if VarSymb.step x .keep = VarSymb.step x .keep then
          (E.at (.step x .keep)).diaBody z else .hide)
        rw [if_pos rfl, hentx]
        change SubE.Sim T (.ren _) ((SubE.tm (Term.diatm z _
          (Term.mono (hle.diaIn z) (Term.eta z.content Z (Ctx.ref_diaIn_content hz))))).diaBody z)
        rw [SubE.diaBody_diatm, Term.mono_eta]
        have hZ : Z = T := by
          obtain ⟨-, -, hv'⟩ := Ctx.diaIn_dia hv
          rw [hz] at hv'
          cases hv'
          rfl
        exact SubE.sim_ren_eta' _ (VarSymb.content_dia hk) hZ
      · have hb := diaIn_boxIn_of_ne' hv hvz hk
        have hm := mem_boxItems hb
        have hany : (boxItems l).any (·.1 == v) = true :=
          List.any_eq_true.mpr ⟨_, hm, by simp⟩
        have hlt := findIdx_lt_boxItems hm
        rw [pullD_item hvz hany]
        change SubE.Sim T (.ren _) ((Subst.atShiftW (E.dia (.step x .keep) z)).at _)
        rw [Subst.at_atShiftW, shift_ext_ppath _ (itemPath_ppath _),
          Subst.at_ext_ppath _ _ _ (itemPath_ppath _),
          at_inner_boxTuple_dia hF hle E x z hentr, projs_itemsTm _ _ _ hlt]
        refine SubE.sim_ren_eta' _ (getElem_findIdx_boxItems hm) ?_
        have e := boxItems_spec hF l _ (List.getElem_mem hlt)
        rw [getElem_findIdx_boxItems hm, hb] at e
        exact (Option.some.inj e).symm
    exact (Term.subst_shift C _ p q _ okA cohA (Subst.preShift_atShiftW _ _) _).trans
      ((Term.subst_comp_sig (pullDA l z x r) _ (Subst.idS σ (Δ.diaIn z))
        (ok_pullDA hF hwa hz hx hr hk) (coh_pullDA hF hwa hz hx hr hk) okA cohA
        (Subst.ok_idS_le (hle.diaIn z)) (Subst.coh_idS_le (hle.diaIn z)) hsim u).trans
        (Term.subst_idS_mono (hle.diaIn z) _ _ u))
  exact key _ hwz _ _ _

/-! ## The `◇`-lift alone: `x` lifted to `z`'s view tuple -/

/-- The pull-back of `z`'s view to `x` lifted to `z`'s view tuple, with witness entries: `z ↦ x`
    with body `η(x.dia.fst)`, the content to that body (`Subst.Coh.opened`), the items as `pullS`,
    every other witness absent. -/
def pullSA {Δ : Ctx} (l : List Entry) (z x : VarSymb) (Z : VarType)
    (hxd : Δ.ref (x.ext [.dia, .fst]) = some Z) : Subst σ Δ where
  ty v := if v = .step z .dia then .tm (Term.eta (x.ext [.dia, .fst]) Z hxd)
    else pullS (σ := σ) (Δ := Δ) l z x v
  wit y := if y = z then .tm x (Term.mono (Ctx.le_optIn Δ x) (Term.eta (x.ext [.dia, .fst]) Z hxd))
    else .absent

/-- Its index map: `z` at `x`, below `z.dia` along the body's annotation, else `pullIdx`'s. -/
def pullIdxSA (l : List Entry) (z x : VarSymb) (Z : VarType) (a : VarSymb) : VarSymb :=
  if a = z then x else
    match Step.splitLvl a.path with
    | some (pre, s, q) =>
        if s = .dia ∧ (VarSymb.root a.rt).ext pre = z then
          (Ann.eta (x.ext [.dia, .fst]) Z).idxAt q
        else pullIdx l z x a
    | none => pullIdx l z x a

theorem pullIdxSA_dia (l : List Entry) {z x : VarSymb} (Z : VarType) (hzp : PPath z.path)
    (q : List Step) :
    pullIdxSA l z x Z ((VarSymb.step z .dia).ext q) = (Ann.eta (x.ext [.dia, .fst]) Z).idxAt q := by
  unfold pullIdxSA
  rw [if_neg (show (VarSymb.step z .dia).ext q ≠ z from ext_dia_ne (levels_ppath hzp) q)]
  rw [VarSymb.ext_path, VarSymb.ext_rt,
    show (VarSymb.step z .dia).path ++ q = z.path ++ .dia :: q by
      change (z.path ++ [.dia]) ++ q = _
      simp,
    Step.splitLvl_append hzp rfl q]
  simp only [VarSymb.rt, ← eq_root_ext, true_and, if_true]

/-- Away from `z` and its content, `pullIdxSA` is `pullIdx`. -/
theorem pullIdxSA_item (l : List Entry) {z x : VarSymb} (Z : VarType) {u : VarSymb} {s : Step}
    (hu : PPath u.path) (hs : s.isProj = false) (hsd : s ≠ .dia) (hzp : PPath z.path)
    (p : List Step) :
    pullIdxSA l z x Z ((VarSymb.step u s).ext p) = pullIdx l z x ((VarSymb.step u s).ext p) := by
  have hl1 : Step.levels (VarSymb.step u s).path = 1 := by
    change Step.levels (u.path ++ [s]) = 1
    rw [Step.levels_append, levels_ppath hu]
    simp [Step.levels, hs]
  unfold pullIdxSA
  rw [if_neg (ext_ne_of_levels p hl1 (levels_ppath hzp))]
  rw [VarSymb.ext_path, VarSymb.ext_rt,
    show (VarSymb.step u s).path ++ p = u.path ++ s :: p by
      change (u.path ++ [s]) ++ p = _
      simp,
    Step.splitLvl_append hu hs p]
  simp only [hsd, false_and, if_false]

theorem ok_pullSA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true) {Γ : Ctx}
    {l : List Entry} {z x : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : Γ.ref x = some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems l)))))
    (hk : ModalSys.keepOpt = false) :
    Subst.Ok ((ctxOfE l).diaIn z) (pullSA (σ := σ) (Δ := Γ.diaIn x) l z x Z
      (Ctx.ref_fst_of (Ctx.ref_diaIn_of hx hk))) := by
  refine ⟨fun v T hl hv => ?_, fun _ y X hy => ?_⟩
  · change (if v = .step z .dia then SubE.tm (Term.eta (x.ext [.dia, .fst]) Z _)
      else pullS l z x v).OkRef T
    split_ifs with hvz
    · subst hvz
      obtain ⟨-, -, hv'⟩ := Ctx.diaIn_dia hv
      rw [hz] at hv'
      cases hv'
      rfl
    · exact okTy_pullS hF hz hx hk v T hl hv
  · change (if y = z then WitE.tm x (Term.mono (Ctx.le_optIn _ x)
      (Term.eta (x.ext [.dia, .fst]) Z _)) else .absent).OkW X
    split_ifs with hyz
    · subst hyz
      obtain ⟨-, -, hyX⟩ := Ctx.boxIn_wit.mp hy
      rw [hz] at hyX
      cases hyX
      exact ⟨⟨_, Ctx.boxIn_wit.mpr ⟨(ModalSys.arrowWit_iff.mp hwa).1,
        (ModalSys.arrowWit_iff.mp hwa).2, hx⟩⟩, rfl⟩
    · trivial

theorem coh_pullSA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true) {Γ : Ctx}
    {l : List Entry} {z x : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : Γ.ref x = some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems l)))))
    (hk : ModalSys.keepOpt = false) :
    Subst.Coh (pullIdxSA l z x Z) ((ctxOfE l).diaIn z) (pullSA (σ := σ) (Δ := Γ.diaIn x) l z x Z
      (Ctx.ref_fst_of (Ctx.ref_diaIn_of hx hk))) := by
  have hzp : PPath z.path := (reach_ppathC inferInstance hz).1
  refine Subst.coh_of (ok_pullSA hF hwa hz hx hk) (fun v T hl hv p => ?_)
    (fun _ y X _ p hp => ?_) (fun _ y X w _ hd hw => ?_) (fun _ y X w _ hd hw _ => ?_)
    (hopenT := (fun y X _ _ h _ => absurd (Ctx.diaIn_at h).1 (by rw [hk]; decide)))
    (hopenToT := (fun y X _ _ h _ => absurd (Ctx.diaIn_at h).1 (by rw [hk]; decide)))
  · change (if v = .step z .dia then SubE.tm (Term.eta (x.ext [.dia, .fst]) Z _)
      else pullS l z x v).idxAlong p = _
    split_ifs with hvz
    · subst hvz
      exact (pullIdxSA_dia l Z hzp p).symm
    · rw [cohTy_pullS hF hz hx hk v T hl hv p]
      have hb := diaIn_boxIn_of_ne' hv hvz hk
      obtain ⟨u, s, rfl, hs, hsd, hu⟩ : ∃ u s, v = .step u s ∧ s.isProj = false ∧ s ≠ .dia ∧
          PPath u.path := by
        match v, hb with
        | .step u .keep, hb =>
            exact ⟨u, .keep, rfl, rfl, by decide, (reach_ppathC inferInstance (Ctx.boxIn_keep
                hb).2.1).1⟩
        | .step u .box, hb =>
            exact ⟨u, .box, rfl, rfl, by decide,
              (reach_ppathC inferInstance (Ctx.boxIn_box hb).2).1⟩
        | .root _, hb => cases hb
        | .step _ .fst, hb => cases hb
        | .step _ .snd, hb => cases hb
        | .step _ .dia, hb => cases hb
        | .step _ .here, hb => cases hb
      exact (pullIdxSA_item l Z hu hs hsd hzp p).symm
  · change (if y = z then WitE.tm x (Term.mono (Ctx.le_optIn _ x)
      (Term.eta (x.ext [.dia, .fst]) Z _)) else .absent).Lands p at hp
    change (if y = z then WitE.tm x (Term.mono (Ctx.le_optIn _ x)
      (Term.eta (x.ext [.dia, .fst]) Z _)) else .absent).idxAlong p = _
    split_ifs at hp ⊢ with hyz
    · subst hyz
      rcases p with _ | ⟨s, k⟩
      · exact (if_pos rfl).symm
      · obtain rfl := WitE.lands_cons hp
        exact (pullIdxSA_dia l Z hzp k).symm
    · exact (hp : False).elim
  · obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hd
    change (if y = y then WitE.tm x (Term.mono (Ctx.le_optIn _ x)
      (Term.eta (x.ext [.dia, .fst]) Z _)) else .absent).idxAlong [] = w at hw
    rw [if_pos rfl] at hw
    change x = w at hw
    subst hw
    change (if VarSymb.step y .dia = .step y .dia then SubE.tm (Term.eta (x.ext [.dia, .fst]) Z _)
      else pullS l y x _).mono _ = (if y = y then WitE.tm x (Term.mono (Ctx.le_optIn _ x)
        (Term.eta (x.ext [.dia, .fst]) Z _)) else .absent).optBody x
    rw [if_pos rfl, if_pos rfl]
    change SubE.tm (Term.mono _ _) = (if h : x = x then SubE.tm (Term.mono _ _) else .hide)
    rw [dif_pos rfl, Term.mono_mono]
  · obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hd
    change (if y = y then WitE.tm x (Term.mono (Ctx.le_optIn _ x)
      (Term.eta (x.ext [.dia, .fst]) Z _)) else .absent).idxAlong [] = w at hw
    rw [if_pos rfl] at hw
    change x = w at hw
    subst hw
    exact ⟨_, Ctx.boxIn_wit.mpr ⟨(ModalSys.arrowWit_iff.mp hwa).1,
      (ModalSys.arrowWit_iff.mp hwa).2, hx⟩,
      (Ctx.ref_nonproj _ rfl).symm.trans (Ctx.ref_diaIn_of hx hk)⟩

/-- ⭐**Keeping a pulled-back view term along a view tuple's edge gives it back**, with arrow
    witnesses: `subst_shift_pullS`'s argument, the content through its η-term. -/
theorem subst_shift_pullSA (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    (hk : ModalSys.keepOpt = false) {l l' : List Entry} {Δ : Ctx}
    (hle : (ctxOfE l).Le Δ) {z x : VarSymb} {Z : VarType}
    (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : (ctxOfE l').ref x = some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems l)))))
    {ι : VarSymb → VarSymb} (E : Subst σ Δ) (hE : Subst.Ok (ctxOfE l').boxIn E)
    (hcE : Subst.Coh ι (ctxOfE l').boxIn E)
    (hent : E.at (.step x .keep) =
      .tm (Term.mono hle (GArrow.viewTuple (σ := σ) hF l z Z hz hk).2.2.2))
    {A : VarType} {a : Ann A} (u : Term σ ((ctxOfE l).diaIn z) A a) :
    (⟨_, Term.subst ι E hE hcE (Term.diatm (.step x .keep) (Ctx.exists_keep_dia hF ⟨_, hx⟩)
        (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE l') x)
          (Term.subst (pullIdxSA l z x Z) (pullSA l z x Z (Ctx.ref_fst_of (Ctx.ref_diaIn_of hx hk)))
            (ok_pullSA hF hwa hz hx hk) (coh_pullSA hF hwa hz hx hk) u)))⟩ :
          Σ b, Term σ Δ (.VTypeDia A) b) =
      ⟨_, Term.mono hle (Term.diatm z ⟨Z, hz⟩ u)⟩ := by
  have hxk : (ctxOfE l').boxIn.ref (.step x .keep) =
      some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems l)))) :=
    Ctx.ref_keep_of' hF hx VarType.keepable_dia
  have hwz : ι (.step x .keep) = z := by
    have := hcE _ _ hxk []
    rw [hent] at this
    exact this.symm
  have C := Ctx.shifts_diaIn_keep hF (ctxOfE l') x
  have hlv := levels_diaIn_ctxOf hx hk
  have hxd := Ctx.ref_fst_of (Ctx.ref_diaIn_of hx hk)
  have key : ∀ (y : VarSymb) (_hy : y = z) (P : ∃ Y, Δ.ref y = some (.VTypeDia Y))
      (p : Subst.Ok ((ctxOfE l').boxIn.diaIn (.step x .keep)) (E.dia (.step x .keep) y))
      (q : Subst.Coh ι ((ctxOfE l').boxIn.diaIn (.step x .keep)) (E.dia (.step x .keep) y)),
      (⟨_, Term.diatm y P (Term.subst ι (E.dia (.step x .keep) y) p q
          (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE l') x)
            (Term.subst (pullIdxSA l z x Z) (pullSA l z x Z hxd) (ok_pullSA hF hwa hz hx hk)
              (coh_pullSA hF hwa hz hx hk) u)))⟩ : Σ b, Term σ Δ (.VTypeDia A) b) =
        ⟨_, Term.mono hle (Term.diatm z ⟨Z, hz⟩ u)⟩ := by
    intro y hy P p q
    cases hy
    refine sig_diatm ?_
    have okA := Subst.ok_atShiftW C p
    have cohA := Subst.coh_atShiftW C p q hlv (fun _ _ hy => levels_wit_ctxOf hy)
      (fun _ _ h => absurd (Ctx.diaIn_at h).1 (by rw [hk]; decide))
    have hsim : Subst.SimT ((ctxOfE l).diaIn z) (Subst.idS σ (Δ.diaIn z))
        ((pullSA l z x Z hxd).comp (Subst.atShiftW (E.dia (.step x .keep) z)) okA cohA) := by
      refine Subst.simT_of fun v T _ hv => ?_
      change SubE.Sim T (.ren v) ((if v = .step z .dia then
        SubE.tm (Term.eta (x.ext [.dia, .fst]) Z hxd) else pullS l z x v).comp _ okA cohA)
      by_cases hvz : v = .step z .dia
      · subst hvz
        rw [if_pos rfl]
        have hZ : Z = T := by
          obtain ⟨-, -, hv'⟩ := Ctx.diaIn_dia hv
          rw [hz] at hv'
          cases hv'
          rfl
        subst hZ
        have hat : (Subst.atShiftW (E.dia (.step x .keep) z)).at (x.ext [.dia, .fst]) =
            .tm (Term.eta (.step z .dia) Z (Ctx.ref_diaIn_of (hle.ref hz) hk)) := by
          rw [Subst.at_atShiftW,
            show (x.ext [.dia, .fst]).shift 0 = (VarSymb.step (.step x .keep) .dia).ext [.fst] from
              rfl,
            Subst.at_ext_ppath _ _ _ (fun s hs => by rw [List.mem_singleton.mp hs]; rfl),
            at_keep_dia_viewTuple hF hle hz hk E hent]
          rfl
        change SubE.Sim Z (.ren _) (SubE.tm (Term.subst _ _ okA cohA
          (Term.eta (x.ext [.dia, .fst]) Z hxd)))
        rw [show SubE.tm (Term.subst _ _ okA cohA (Term.eta (x.ext [.dia, .fst]) Z hxd)) =
            SubE.tm (Term.eta (.step z .dia) Z (Ctx.ref_diaIn_of (hle.ref hz) hk)) from
          SubE.tm_sigma (Term.subst_eta_tm _ okA cohA Z _ hxd _ hat)]
        exact .ren_eta _ _
      · rw [if_neg hvz]
        have hb := diaIn_boxIn_of_ne' hv hvz hk
        have hm := mem_boxItems hb
        have hany : (boxItems l).any (·.1 == v) = true :=
          List.any_eq_true.mpr ⟨_, hm, by simp⟩
        have hlt := findIdx_lt_boxItems hm
        rw [pullS_item hvz hany]
        change SubE.Sim T (.ren _) ((Subst.atShiftW (E.dia (.step x .keep) z)).at _)
        have hq : PPath (.snd :: itemPath ((boxItems l).findIdx (·.1 == v))) :=
          fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ rfl) (itemPath_ppath _ s)
        rw [Subst.at_atShiftW,
          show x.ext (.dia :: .snd :: itemPath ((boxItems l).findIdx (·.1 == v))) =
            (VarSymb.step x .dia).ext (.snd :: itemPath ((boxItems l).findIdx (·.1 == v)))
            from rfl,
          shift_ext_ppath _ hq, show (VarSymb.step x .dia).shift 0 =
            VarSymb.step (.step x .keep) .dia from rfl,
          Subst.at_ext_ppath _ _ _ hq, at_keep_dia_viewTuple hF hle hz hk E hent]
        change SubE.Sim T (.ren v) ((SubE.tm (itemsTm (σ := σ) (boxItems l) _).2).projs
          (itemPath _))
        rw [projs_itemsTm _ _ _ hlt]
        refine SubE.sim_ren_eta' _ (getElem_findIdx_boxItems hm) ?_
        have e := boxItems_spec hF l _ (List.getElem_mem hlt)
        rw [getElem_findIdx_boxItems hm, hb] at e
        exact (Option.some.inj e).symm
    exact (Term.subst_shift C _ p q _ okA cohA (Subst.preShift_atShiftW _ _) _).trans
      ((Term.subst_comp_sig (pullSA l z x Z hxd) _ (Subst.idS σ (Δ.diaIn z))
        (ok_pullSA hF hwa hz hx hk) (coh_pullSA hF hwa hz hx hk) okA cohA
        (Subst.ok_idS_le (hle.diaIn z)) (Subst.coh_idS_le (hle.diaIn z)) hsim u).trans
        (Term.subst_idS_mono (hle.diaIn z) _ _ u))
  exact key _ hwz _ _ _

end GArrow

end V12M
