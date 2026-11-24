import QML.QML_v12m_SemSubst

/-!
# QML v12m — substitution into `⇑`'s view, semantically (docs §12.67, 3d)

`WFF.subst`'s `⇑` case substitutes into `⇑`'s view by `Subst.up θ`: a home address one level out
to its home level's entry one level out (`SubE.upShiftE`, `WitE.upShiftW`), and B's back entries
to the back images of `θ`'s entries (`SubE.backUp`, `SubE.toBackWit`, through `ret`).  Here their
values:

* one level out, an entry is worth in `⇑`'s environment what it is worth in the home's
  (`entryVal_upShiftE`, `substWit_upShiftW`);
* a back image is worth B's reading at home of the entry's value (`entryVal_backUp`,
  `substWit_toBackWit`), where the home level is **genuine** (its back maps are the readings along
  an arrow from home, `Model.HomeGenuine`).

Values depend only on the objects (`interp_congr_val`), so the stacks play no part here.
-/

namespace V12M

variable [ModalSys]

theorem VarSymb.lastProj_upShift_of {v : VarSymb} (h : v.lastProj = false) :
    v.upShift.lastProj = false := by
  cases v with
  | root => exact h
  | step u st =>
      change st.upShift.isStruct = false
      rw [Step.isStruct_upShift]
      exact h

omit [ModalSys] in
theorem Ctx.NoProjLast.insert {Γ : Ctx} (h : Γ.NoProjLast) (r : Root) (T : VarType) :
    (Γ.insert r T).NoProjLast := by
  intro v U hv
  by_cases hvr : v = .root r
  · subst hvr
    rfl
  · exact h v U (Ctx.insert_ne_some hv hvr)

omit [ModalSys] in
theorem Ctx.NoProjLast.optIn {Γ : Ctx} (h : Γ.NoProjLast) (y : VarSymb) :
    (Γ.optIn y).NoProjLast := by
  intro v T hv
  by_cases hc : v = .step y .dia
  · subst hc
    rfl
  · rw [Ctx.optIn_ne hc] at hv
    exact h v T hv

theorem Ctx.NoProjLast.optInT {Γ : Ctx} (h : Γ.NoProjLast) (y : VarSymb) :
    (Γ.optInT y).NoProjLast := by
  intro v T hv
  by_cases hc : v = .step y .at
  · subst hc
    rfl
  · rw [Ctx.optInT_ne hc] at hv
    exact h v T hv

/-! ## The up view against the home -/

namespace Ctx

/-- The up view declares no projection last where its home does not: its back entries end in an
    up step. -/
theorem noProjLast_upFrom {Γ H : Ctx} (hH : H.NoProjLast) : (Γ.upFrom H).NoProjLast := by
  intro v T hv
  rcases upFrom_cases hv with ⟨v', rfl, hv'⟩ | ⟨n, rfl, -⟩
  · cases v' with
    | root => rfl
    | step u st =>
        change st.upShift.isStruct = false
        rw [Step.isStruct_upShift]
        exact hH _ _ hv'
  · rfl

/-- ⭐**A home and every home above it declare no projection last**, level by level. -/
def HomeNPL : Ctx → Prop
  | ⟨ty, wit, wd, ac, none⟩ => NoProjLast ⟨ty, wit, wd, ac, none⟩
  | ⟨ty, wit, wd, ac, some H⟩ => NoProjLast ⟨ty, wit, wd, ac, some H⟩ ∧ HomeNPL H
termination_by structural H => H

/-- ⭐**Every home above `Γ` declares no projection last.** -/
def HomesNPL (Γ : Ctx) : Prop :=
  match Γ.home with
  | none => True
  | some H => H.HomeNPL

omit [ModalSys] in
theorem homeNPL_iff {Γ : Ctx} : Γ.HomeNPL ↔ Γ.NoProjLast ∧ Γ.HomesNPL := by
  rcases Γ with ⟨_, _, _, _, _ | _⟩
  · simp [HomeNPL, HomesNPL]
  · exact Iff.rfl

theorem HomesNPL.boxIn {Γ : Ctx} (hnp : Γ.NoProjLast) (h : Γ.HomesNPL) : Γ.boxIn.HomesNPL :=
  homeNPL_iff.mpr ⟨hnp, h⟩

theorem HomesNPL.diaIn {Γ : Ctx} (hnp : Γ.NoProjLast) (h : Γ.HomesNPL) (x : VarSymb) :
    (Γ.diaIn x).HomesNPL :=
  homeNPL_iff.mpr ⟨hnp, h⟩

/-- The up view's homes are its home's. -/
theorem HomesNPL.upFrom {Γ H : Ctx} (h : H.HomeNPL) : (Γ.upFrom H).HomesNPL :=
  (homeNPL_iff.mp h).2

end Ctx

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

omit [ModalSys] in
theorem part_get_eq {α : Type*} {p q : Part α} (h : p = q) (hp : p.Dom) :
    p.get hp = q.get (h ▸ hp) := by
  subst h
  rfl

/-- ⭐**A home level is genuine**: under B its back maps are the readings along the way home of
    an arrow from the home (`Frame.conv`), as `Env.boxPush` makes them.  The level cannot store
    the arrow (`Env` is `Type u`, arrows `Sort v`), so soundness carries this (docs §12.67). -/
def HomeGenuine {H : Ctx} {w : M.frame.W} (d : M.frame.HomeData H w) : Prop :=
  ∀ hB : ModalSys.B = true, ∃ a : M.frame.R d.w₀ w,
    (∀ {A : VarType} (n : M.frame.Dom (.VTypeBox A) w),
      d.back n = M.necEval n ⟨d.w₀, ⟨M.frame.conv hB a⟩⟩) ∧
    (∀ {X : VarType} (x : M.frame.Dom (.VTypeDia X) w),
      d.backPos x = posPart x ⟨d.w₀, ⟨M.frame.conv hB a⟩⟩)


/-- ⭐**The up environment reads the home's addresses one level out as the home does.** -/
theorem Env.upEnvOf_ref_upShift {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (d : M.frame.HomeData H w) (s : M.frame.Stack H.home d.w₀) :
    ∀ (v : VarSymb) {T : VarType} (h : (Γ.upFrom H).ref v.upShift = some T)
      (h' : H.ref v = some T),
      (env.upEnvOf d s).ref v.upShift h = Env.ref (M := M) (d.toEnv s) v h'
  | .root r, T, h, _ => Env.upVal_shift env d (.root r) T h
  | .step v st, T, h, h' => by
      by_cases hs : st.isStruct = true
      · cases st with
        | fst =>
            change (env.upEnvOf d s).ref (.step v.upShift .fst) h = _
            rw [Env.ref, Env.ref, dif_pos hs, dif_pos hs]
            split
            · rename_i U hU
              split
              · rename_i U' hU'
                have hUU : U' = U := by
                  rw [← Ctx.upFrom_ref_upShift Γ H v, hU] at hU'
                  exact (Option.some.inj hU').symm
                subst hUU
                rw [Env.upEnvOf_ref_upShift env d s v hU hU']
              · rename_i hU'
                exfalso
                rw [← Ctx.upFrom_ref_upShift Γ H v, hU] at hU'
                cases hU'
            · rename_i hU
              exfalso
              change (Γ.upFrom H).ref (.step v.upShift .fst) = some T at h
              rw [Ctx.ref_step_proj _ _ hs, hU] at h
              cases h
        | snd =>
            change (env.upEnvOf d s).ref (.step v.upShift .snd) h = _
            rw [Env.ref, Env.ref, dif_pos hs, dif_pos hs]
            split
            · rename_i U hU
              split
              · rename_i U' hU'
                have hUU : U' = U := by
                  rw [← Ctx.upFrom_ref_upShift Γ H v, hU] at hU'
                  exact (Option.some.inj hU').symm
                subst hUU
                rw [Env.upEnvOf_ref_upShift env d s v hU hU']
              · rename_i hU'
                exfalso
                rw [← Ctx.upFrom_ref_upShift Γ H v, hU] at hU'
                cases hU'
            · rename_i hU
              exfalso
              change (Γ.upFrom H).ref (.step v.upShift .snd) = some T at h
              rw [Ctx.ref_step_proj _ _ hs, hU] at h
              cases h
        | here =>
            change (env.upEnvOf d s).ref (.step v.upShift .here) h = _
            rw [Env.ref, Env.ref, dif_pos hs, dif_pos hs]
            split
            · rename_i U hU
              split
              · rename_i U' hU'
                have hUU : U' = U := by
                  rw [← Ctx.upFrom_ref_upShift Γ H v, hU] at hU'
                  exact (Option.some.inj hU').symm
                subst hUU
                rw [Env.upEnvOf_ref_upShift env d s v hU hU']
              · rename_i hU'
                exfalso
                rw [← Ctx.upFrom_ref_upShift Γ H v, hU] at hU'
                cases hU'
            · rename_i hU
              exfalso
              change (Γ.upFrom H).ref (.step v.upShift .here) = some T at h
              rw [Ctx.ref_step_proj _ _ hs, hU] at h
              cases h
        | _ => cases hs
      · change (env.upEnvOf d s).ref (.step v.upShift st.upShift) h = _
        rw [Env.ref, Env.ref, dif_neg (by rw [Step.isStruct_upShift]; exact hs), dif_neg hs]
        have h₀ : (Γ.upFrom H).ref (.step v.upShift st.upShift) = some T := h
        rw [Ctx.ref_step_nonproj _ _ (by rwa [Step.isStruct_upShift])] at h₀
        exact Env.upVal_shift env d (.step v st) T h₀

/-- ⭐**Values depend only on the objects.** -/
theorem interp_congr_val {Γ : Ctx} {w : M.frame.W} {e₁ e₂ : M.Env Γ w}
    (h : ∀ v T (hv : Γ v = some T), e₁ v T hv = e₂ v T hv) {T : VarType} {a : Ann T}
    (t : Term σ Γ T a) : interp e₁ t = interp e₂ t := by
  have := interp_mono (h := Ctx.Le.refl Γ) (env := e₂) (env' := e₁)
    (fun v T hv => (h v T hv).symm) t
  rwa [Term.mono_refl] at this

/-! ## One level out -/

/-- Two environments **agree one level out**: an address's shift is worth in the first what the
    address is worth in the second. -/
def UpShiftAgree {Δ' H : Ctx} {w : M.frame.W} (E' : M.Env Δ' w) (E : M.Env H w) : Prop :=
  ∀ v T (hv : H v = some T) (hv' : Δ' v.upShift = some T), E' v.upShift T hv' = E v T hv

/-- ⭐A term one level out is worth what the term is worth, where the environments agree one level
    out. -/
theorem interp_shiftS {Δ' H : Ctx} {w : M.frame.W} {E' : M.Env Δ' w} {E : M.Env H w}
    (hS : Subst.ShiftFits H Δ') (hnp : H.NoProjLast) (hag : UpShiftAgree E' E) {T : VarType}
    {a : Ann T} (t : Term σ H T a) :
    interp E' (Term.subst VarSymb.upShift (Subst.shiftS Δ') (Subst.ok_shiftS hS)
      (Subst.coh_shiftS hS) t) = interp E t := by
  rw [interp_subst _ _ _ hnp]
  refine interp_congr_val (fun v U hv => ?_) t
  have hlp := hnp v U hv
  have h₁ : Δ'.ref v.upShift = some U := hS.ty v U hlp hv
  change E'.ref v.upShift _ = E v U hv
  rw [Env.ref_of_nonproj E' (VarSymb.lastProj_upShift_of hlp) h₁
    (by rwa [Ctx.ref_nonproj _ (VarSymb.lastProj_upShift_of hlp)] at h₁)]
  exact hag v U hv _

/-- `⇑`'s environment agrees one level out with the home's. -/
theorem Env.upEnvOf_shiftAgree {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (d : M.frame.HomeData H w) (s : M.frame.Stack H.home d.w₀) :
    UpShiftAgree (env.upEnvOf d s) (d.toEnv s) :=
  fun v T _ hv' => Env.upVal_shift env d v T hv'

/-- Opening a witness one level out keeps the agreement. -/
theorem UpShiftAgree.optPush {Δ' H : Ctx} {w : M.frame.W} {E' : M.Env Δ' w} {E : M.Env H w}
    (hag : UpShiftAgree E' E) {z : VarSymb} {Z : VarType} (hz' : Δ'.wit z.upShift = some Z)
    (hz : H.wit z = some Z) (hd' : (E'.wit z.upShift Z hz').Dom) (hd : (E.wit z Z hz).Dom)
    (hw : E'.wit z.upShift Z hz' = E.wit z Z hz) :
    UpShiftAgree (E'.optPush z.upShift hz' hd') (E.optPush z hz hd) := by
  intro v T hv hv'
  by_cases hvz : v = .step z .dia
  · subst hvz
    have hZT : Z = T := by
      rw [Ctx.optIn_content hz] at hv
      exact Option.some.inj hv
    subst hZT
    change (if h : VarSymb.step z.upShift .dia = .step z.upShift .dia then _ else _) =
      (if h : VarSymb.step z .dia = .step z .dia then _ else _)
    rw [dif_pos rfl, dif_pos rfl]
    exact part_get_eq hw hd'
  · have hne : v.upShift ≠ .step z.upShift .dia := fun h => hvz (by
      have := congrArg VarSymb.upUnshift h
      rw [VarSymb.upUnshift_upShift] at this
      change some v = (VarSymb.step z .dia).upShift.upUnshift at this
      rw [VarSymb.upUnshift_upShift] at this
      exact Option.some.inj this)
    change (if h : v.upShift = .step z.upShift .dia then _ else _) =
      (if h : v = .step z .dia then _ else _)
    rw [dif_neg hne, dif_neg hvz]
    exact hag v T _ _

/-- ⭐**An entry one level out** is worth, in `⇑`'s environment, the entry in the home's. -/
theorem entryVal_upShiftE {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (d : M.frame.HomeData H w) (s : M.frame.Stack H.home d.w₀) (hnp : H.NoProjLast) :
    ∀ {e : SubE σ H} {T : VarType} (he : e.OkRef T),
      entryVal (env.upEnvOf d s) (e.upShiftE (Subst.ShiftFits.upFrom Γ H))
        (SubE.okRef_upShiftE _ he) = entryVal (d.toEnv s) e he
  | .ren v, _, he => Env.upEnvOf_ref_upShift env d s v _ he
  | .tm t, _, he => by
      cases he
      exact interp_shiftS (Subst.ShiftFits.upFrom Γ H) hnp (Env.upEnvOf_shiftAgree env d s) t
  | .hide, _, he => he.elim

/-- ⭐**A witness entry one level out** is worth, in `⇑`'s environment, the entry in the home's. -/
theorem substWit_upShiftW {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (d : M.frame.HomeData H w) (s : M.frame.Stack H.home d.w₀) (hnp : H.NoProjLast) :
    ∀ {e : WitE σ H} {X : VarType}, e.OkW X →
      substWit (env.upEnvOf d s) (e.upShiftW (Subst.ShiftFits.upFrom Γ H)) X =
        substWit (d.toEnv s) e X
  | .ren z, X, h => by
      change substWit _ (.ren z.upShift) X = _
      rw [substWit_of _ (show (WitE.ren z.upShift : WitE σ (Γ.upFrom H)).OkW X from
          (Subst.ShiftFits.upFrom Γ H).wit z X h), substWit_of _ h]
      exact Env.upWit_shift env d z X (by rw [Ctx.upFrom_wit_upShift]; exact h)
  | .tm z (A := A) b, X, h => by
      obtain ⟨⟨Z, hZ⟩, hAX⟩ := h
      subst hAX
      have hZ' : (Γ.upFrom H).wit z.upShift = some Z := by rw [Ctx.upFrom_wit_upShift]; exact hZ
      have hok' : (WitE.tm z.upShift (Term.subst VarSymb.upShift
          (Subst.shiftS ((Γ.upFrom H).optIn z.upShift))
          (Subst.ok_shiftS ((Subst.ShiftFits.upFrom Γ H).optIn z))
          (Subst.coh_shiftS ((Subst.ShiftFits.upFrom Γ H).optIn z)) b) :
          WitE σ (Γ.upFrom H)).OkW A := ⟨⟨Z, hZ'⟩, rfl⟩
      change substWit _ (WitE.tm z.upShift (Term.subst VarSymb.upShift
          (Subst.shiftS ((Γ.upFrom H).optIn z.upShift))
          (Subst.ok_shiftS ((Subst.ShiftFits.upFrom Γ H).optIn z))
          (Subst.coh_shiftS ((Subst.ShiftFits.upFrom Γ H).optIn z)) b)) A = _
      rw [substWit_of _ hok', substWit_of _ (show (WitE.tm z b).OkW A from ⟨⟨Z, hZ⟩, rfl⟩)]
      rw [witVal_tm _ hZ', witVal_tm _ hZ]
      have hw : (env.upEnvOf d s).wit z.upShift Z hZ' = (d.toEnv s).wit z Z hZ :=
        Env.upWit_shift env d z Z hZ'
      apply Part.ext'
      · change ((env.upEnvOf d s).wit z.upShift Z hZ').Dom ↔ ((d.toEnv s).wit z Z hZ).Dom
        rw [hw]
      · intro h₁ h₂
        exact interp_shiftS ((Subst.ShiftFits.upFrom Γ H).optIn z) (hnp.optIn z)
          ((Env.upEnvOf_shiftAgree env d s).optPush hZ' hZ h₁ h₂ hw) b
  | .absent, X, h => by
      change substWit _ .absent X = _
      rw [substWit_of _ (show (WitE.absent : WitE σ (Γ.upFrom H)).OkW X from trivial),
        substWit_of _ h]
      rfl
  | .val (A := A) t, X, h => by
      subst h
      change substWit _ (.val (Term.subst VarSymb.upShift (Subst.shiftS (Γ.upFrom H))
        (Subst.ok_shiftS (Subst.ShiftFits.upFrom Γ H))
        (Subst.coh_shiftS (Subst.ShiftFits.upFrom Γ H)) t)) A = _
      rw [substWit_of _ (show (WitE.val (Term.subst VarSymb.upShift (Subst.shiftS (Γ.upFrom H))
          (Subst.ok_shiftS (Subst.ShiftFits.upFrom Γ H))
          (Subst.coh_shiftS (Subst.ShiftFits.upFrom Γ H)) t)).OkW A from rfl),
        substWit_of _ (show (WitE.val t).OkW A from rfl)]
      change Part.some _ = Part.some _
      rw [interp_shiftS (Subst.ShiftFits.upFrom Γ H) hnp (Env.upEnvOf_shiftAgree env d s) t]
  | .hide, _, h => h.elim

/-! ## B's back images -/

section Back

variable {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) (d : M.frame.HomeData Δ.homeD w)
  (s : M.frame.Stack Δ.homeD.home d.w₀) (hU : ModalSys.upOn = true)
  (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) (a : M.frame.R d.w₀ w)

/-- Back home along the arrow's converse. -/
abbrev backAcc : M.frame.Acc w := ⟨d.w₀, ⟨M.frame.conv (ModalSys.B_of_upOn hU) a⟩⟩

/-- ⭐**`ret` in a genuine home**: B's back entries, read in `⇑`'s environment, are the `□` view's
    objects at home. -/
theorem retS_agree
    (hback : ∀ {A : VarType} (n : M.frame.Dom (.VTypeBox A) w),
      d.back n = M.necEval n (backAcc d hU a)) :
    ∀ v T (hv : Δ.boxIn v = some T),
      substVal (Subst.retS Δ.up) (Subst.ok_retS_box hU hF) (Ctx.noProjLast_boxIn Δ)
        (env.upEnvOf d s) v T hv = env.boxPush (backAcc d hU a) v T hv := by
  intro v T hv
  match v with
  | .step u .box =>
      have hu := Ctx.boxIn_step_box hv
      change (env.upEnvOf d s).ref (.step u (.up .back 0)) (Subst.up_ref_back hU hu) =
        M.necEval (env.ref u hu) (backAcc d hU a)
      have h₁ : Δ.up (.step u (.up .back 0)) = some T := by
        have := Subst.up_ref_back hU hu
        rwa [Ctx.ref_nonproj _ rfl] at this
      rw [Env.ref_of_nonproj _ rfl _ h₁]
      change env.upVal d _ T h₁ = _
      rw [Env.upVal_back, hback]
  | .step u .keep =>
      have := (Ctx.boxIn_keep hv).1
      rw [hF] at this
      cases this
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv

/-- ⭐**A back image** is worth B's reading at home of the entry's value, in a genuine home. -/
theorem entryVal_backUp
    (hback : ∀ {A : VarType} (n : M.frame.Dom (.VTypeBox A) w),
      d.back n = M.necEval n (backAcc d hU a)) :
    ∀ {e : SubE σ Δ} {A : VarType} (he : e.OkRef (.VTypeBox A)),
      entryVal (env.upEnvOf d s) (e.backUp hU hF hfr) (SubE.okRef_backUp hU hF hfr he) =
        d.back (entryVal env e he)
  | .ren m, A, he => by
      have h₁ : Δ.up (.step m (.up .back 0)) = some A := by
        have := Subst.up_ref_back hU he
        rwa [Ctx.ref_nonproj _ rfl] at this
      change (env.upEnvOf d s).ref (.step m (.up .back 0)) (Subst.up_ref_back hU he) =
        d.back (env.ref m he)
      rw [Env.ref_of_nonproj _ rfl _ h₁]
      exact Env.upVal_back env d m A h₁
  | .tm (.boxtm t), A, he => by
      cases he
      change interp (env.upEnvOf d s) (Term.subst (Subst.retIdx Δ) (Subst.retS Δ.up)
        (Subst.ok_retS_box hU hF) (Subst.coh_retS_box hU hF hfr) t) =
          d.back (interp env (Term.boxtm t))
      rw [interp_subst _ _ _ (Ctx.noProjLast_boxIn Δ),
        interp_congr_val (retS_agree env d s hU hF a hback) t, hback, box_beta]
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.diatm _ _ _), _, he => nomatch he
  | .hide, _, he => he.elim

/-- ⭐**A back witness image** is worth B's reading at home of the entry's value, in a genuine
    home: the possible object's content there, present where the way home is in its extent. -/
theorem substWit_toBackWit
    (hback : ∀ {A : VarType} (n : M.frame.Dom (.VTypeBox A) w),
      d.back n = M.necEval n (backAcc d hU a))
    (hbackPos : ∀ {X : VarType} (x : M.frame.Dom (.VTypeDia X) w),
      d.backPos x = posPart x (backAcc d hU a)) :
    ∀ {e : SubE σ Δ} {X : VarType} (he : e.OkRef (.VTypeDia X)),
      substWit (env.upEnvOf d s) (e.toBackWit hU hF hfr) X = d.backPos (entryVal env e he)
  | .ren m, X, he => by
      rw [substWit_of _ (SubE.okW_toBackWit hU hF hfr he)]
      exact Env.upWit_back env d m X (Subst.up_wit_back hU he)
  | .tm (.diatm z hz b), X, he => by
      obtain ⟨Z, hZ⟩ := hz
      cases he
      have hk : ModalSys.keepOpt = false :=
        ModalSys.keepOpt_false_of_keepOnly (by simp [ModalSys.keepOnly, hF])
      have hz' : Δ.up.wit (.step z (.up .back 0)) = some Z := Subst.up_wit_back hU hZ
      rw [substWit_of _ (SubE.okW_toBackWit hU hF hfr (e := .tm (.diatm z ⟨Z, hZ⟩ b)) rfl)]
      change witVal _ (WitE.tm _ _) _ = _
      rw [witVal_tm _ hz', hbackPos]
      have hW : (env.upEnvOf d s).wit (.step z (.up .back 0)) Z hz' =
          posPart (env.ref z hZ) (backAcc d hU a) := by
        rw [Env.upEnvOf_wit, Env.upWit_back, hbackPos]
      have H := dia_beta env ⟨Z, hZ⟩ hZ b
      apply Part.ext'
      · change ((env.upEnvOf d s).wit _ Z hz').Dom ↔
          backAcc d hU a ∈ (M.posEval (interp env (Term.diatm z ⟨Z, hZ⟩ b))).1
        rw [hW, H]
        exact Iff.rfl
      · intro h₁ h₂
        have hm : backAcc d hU a ∈ (M.posEval (env.ref z hZ)).1 := by
          have := h₁
          change ((env.upEnvOf d s).wit _ Z hz').Dom at this
          rw [hW] at this
          exact this
        change interp ((env.upEnvOf d s).optPush _ hz' h₁) (Term.subst (Subst.retIdx Δ)
          (Subst.retS (Δ.up.optIn (.step z (.up .back 0)))) (Subst.ok_retS_dia hU hF ⟨Z, hZ⟩)
          (Subst.coh_retS_dia hU hF hfr ⟨Z, hZ⟩) b) =
          (M.posEval (interp env (Term.diatm z ⟨Z, hZ⟩ b))).2 ⟨_, h₂⟩
        rw [sec_apply H ⟨_, h₂⟩ hm, interp_subst _ _ _ (Ctx.noProjLast_diaIn Δ z)]
        refine interp_congr_val (fun v T hv => ?_) b
        match v with
        | .step u .dia =>
            obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hv
            have hXT := Ctx.diaIn_step_dia hZ hv
            subst hXT
            have h₃ : (Δ.up.optIn (.step u (.up .back 0)))
                (.step (.step u (.up .back 0)) .dia) = some Z := by
              rw [Ctx.optIn_content hz']
            change ((env.upEnvOf d s).optPush _ hz' h₁).ref
              (.step (.step u (.up .back 0)) .dia) (by rw [Ctx.ref_nonproj _ rfl]; exact h₃) = _
            rw [Env.ref_of_nonproj _ rfl _ h₃]
            change (if h : VarSymb.step (.step u (.up .back 0)) .dia =
              .step (.step u (.up .back 0)) .dia then _ else _) = _
            rw [dif_pos rfl]
            exact part_get_eq hW h₁
        | .step u .at =>
            have := (Ctx.diaIn_at hv).1
            rw [hk] at this
            cases this
        | .step u .box =>
            have hu := Ctx.boxIn_step_box (Γ := Δ) hv
            have h₃ : (Δ.up.optIn (.step z (.up .back 0))) (.step u (.up .back 0)) = some T := by
              rw [Ctx.optIn_ne (fun h => by cases h)]
              have := Subst.up_ref_back hU hu
              rwa [Ctx.ref_nonproj _ rfl] at this
            change ((env.upEnvOf d s).optPush _ hz' h₁).ref (.step u (.up .back 0))
              (by rw [Ctx.ref_nonproj _ rfl]; exact h₃) = M.necEval (env.ref u hu) (backAcc d hU a)
            rw [Env.ref_of_nonproj _ rfl _ h₃]
            change (if h : VarSymb.step u (.up .back 0) = .step (.step z (.up .back 0)) .dia
              then _ else _) = _
            rw [dif_neg (fun h => by cases h), Env.upEnvOf_val, Env.upVal_back, hback]
        | .step u .keep =>
            have := (Ctx.boxIn_keep (Γ := Δ) hv).1
            rw [hF] at this
            cases this
        | .root _ => cases hv
        | .step _ .fst => cases hv
        | .step _ .snd => cases hv
        | .step _ .here => cases hv
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.boxtm _), _, he => nomatch he
  | .hide, _, he => he.elim

/-- ⭐**`ret`'s witnesses in a genuine home**: B's back witnesses, read in `⇑`'s environment, are
    the `□` view's witnesses at home. -/
theorem retS_witAgree
    (hbackPos : ∀ {X : VarType} (x : M.frame.Dom (.VTypeDia X) w),
      d.backPos x = posPart x (backAcc d hU a)) :
    ∀ y X (h : Δ.boxIn.wit y = some X),
      (env.boxPush (backAcc d hU a)).wit y X h =
        (substEnv (Subst.retS Δ.up) (Subst.ok_retS_box hU hF) (Ctx.noProjLast_boxIn Δ)
          (env.upEnvOf d s)).wit y X h := by
  intro y X hy
  have hr := (Ctx.boxIn_wit.mp hy).2.2
  rw [substEnv_wit_substWit _ _ _ _ hy (fun h => by cases h),
    substWit_of _ (e := (Subst.retS (σ := σ) Δ.up).wit y) (Subst.up_wit_back hU hr)]
  change posPart (env.ref y hr) (backAcc d hU a) = (env.upEnvOf d s).wit _ X _
  rw [Env.upEnvOf_wit, Env.upWit_back, hbackPos]

end Back

/-! ## Genuine stacks -/

/-- ⭐**Every present home on a stack above `H` is genuine** (an absent one asks nothing). -/
def StackGenC : (H : Ctx) → {w : M.frame.W} → M.frame.StackC H w → Prop
  | ⟨_, _, _, _, none⟩, _, s =>
      match s with
      | none => True
      | some P => HomeGenuine P.1
  | ⟨_, _, _, _, some H⟩, _, s =>
      match s with
      | none => True
      | some P => HomeGenuine P.1 ∧ StackGenC H P.2
termination_by structural H => H

/-- ⭐**Every present home on a stack is genuine**: what `sat_subst`'s `⇑` case reads B's back
    maps through. -/
def StackGen : {o : Option Ctx} → {w : M.frame.W} → M.frame.Stack o w → Prop
  | none, _, _ => True
  | some H, _, s => StackGenC H s

theorem stackGen_push {H : Ctx} {w : M.frame.W} (d : M.frame.HomeData H w)
    (s : M.frame.Stack H.home d.w₀) :
    StackGen (Frame.Stack.push d s) ↔ HomeGenuine d ∧ StackGen s := by
  rcases H with ⟨_, _, _, _, _ | _⟩
  · exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  · exact Iff.rfl

/-- Into a `□`, the pushed home is genuine: its back maps are read along the arrow taken. -/
theorem Env.stackGen_boxPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (w' : M.frame.Acc w)
    (hU : ModalSys.upOn = true) (h : StackGen (env.up hU)) : StackGen ((env.boxPush w').up hU) :=
  (stackGen_push _ _).mpr ⟨fun _ => ⟨w'.2.down, fun _ => rfl, fun _ => rfl⟩, h⟩

/-! ## The substituted environment in `⇑`'s view -/

/-- ⭐**Substituting into `⇑`'s view, semantically** (docs §12.67, 3d): the environment `θ.up`
    induces on `⇑`'s view, from `⇑`'s environment of a genuine home, is `⇑`'s environment of the
    environment `θ` induces, over the home level's substituted data. -/
theorem substEnv_up_eq {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) (l : SubstLevel σ Δ.homeD)
    (hl : Subst.Ok Γ.homeD l.toSubstA) (hnpG : Γ.homeD.NoProjLast) (hnpD : Δ.homeD.NoProjLast)
    (hok : Subst.Ok Γ.up (θ.up Γ hU hF hfr l)) (d : M.frame.HomeData Δ.homeD w)
    (s : M.frame.Stack Δ.homeD.home d.w₀) (a : M.frame.R d.w₀ w)
    (hback : ∀ {A : VarType} (n : M.frame.Dom (.VTypeBox A) w),
      d.back n = M.necEval n (backAcc d hU a))
    (hbackPos : ∀ {X : VarType} (x : M.frame.Dom (.VTypeDia X) w),
      d.backPos x = posPart x (backAcc d hU a)) :
    substEnv (θ.up Γ hU hF hfr l) hok (Ctx.noProjLast_upFrom hnpG) (env.upEnvOf d s) =
      (substEnv θ hθ hnp env).upEnvOf (substData l.toSubstA hl hnpG d s)
        (substStack Γ.homeD.home ((θ.home hU).restD) s) := by
  refine Env.ext_val (fun v T hv => ?_) (fun y X hy hn => ?_) (fun _ => rfl)
  · rcases Ctx.upFrom_cases (Γ := Γ) (H := Γ.homeD) hv with ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
    · rw [Env.upEnvOf_val, Env.upVal_shift, substEnv_val,
        entryVal_congr _ (Subst.up_ty_shift θ Γ hU hF hfr l v') _
          (SubE.okRef_upShiftE _ (hl.ty v' T (hnpG v' T hv') hv'))]
      exact entryVal_upShiftE env d s hnpD _
    · obtain ⟨-, hr⟩ := Ctx.backTy_ref hn
      rw [Env.upEnvOf_val, Env.upVal_back, substEnv_val,
        entryVal_congr _ (Subst.up_ty_back θ Γ hU hF hfr l n) _
          (SubE.okRef_backUp hU hF hfr (Subst.okRef_at hθ hr)),
        entryVal_backUp env d s hU hF hfr a hback (Subst.okRef_at hθ hr), substEnv_ref]
      rfl
  · have hO := ModalSys.Opt_of_upOn hU
    rw [substEnv_wit_substWit _ _ _ _ hy hn]
    rcases Ctx.upFrom_wit_cases (Γ := Γ) (H := Γ.homeD) hy with ⟨y', rfl, hy'⟩ | hb
    · have h0 : Γ.homeD (.step y' .dia) = none := by
        rcases Γ.homeD.wit_dia y' X hy' with h | h
        · exact h
        · exact absurd (by rw [← Ctx.upFrom_upShift Γ Γ.homeD (.step y' .dia)] at h; exact h) hn
      rw [Subst.up_wit_shift, if_neg (by rw [h0]; decide),
        substWit_upShiftW env d s hnpD (show (l.wit y').OkW X from hl.wit hO y' X hy'),
        Env.upEnvOf_wit, Env.upWit_shift]
      simp only [substData, substWitF, h0, reduceCtorEq, dite_false]
      rfl
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hb
      obtain rfl := VarSymb.eq_of_backOf hx
      have hr := (Ctx.backWit_ref hy).2
      rw [Subst.up_wit_backW, substWit_toBackWit env d s hU hF hfr a hback hbackPos
        (Subst.okRef_at hθ hr), Env.upEnvOf_wit, Env.upWit_back, substEnv_ref]
      rfl

/-- A home absent from the substitution's levels is absent from the substituted stack. -/
theorem substEnv_upView_none {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) (hU : ModalSys.upOn = true)
    (hl : (θ.home hU).topD = none) : (substEnv θ hθ hnp env).upView hU = none := by
  rcases Γ with ⟨ty, wit, wd, ac, _ | G⟩
  · rfl
  rcases Δ with ⟨ty', wit', wd', ac', _ | H'⟩
  · change (substEnv θ hθ hnp env).upPair (substStackC G (θ.home hU) (env.up hU)) = none
    rw [substStackC_none, Env.upPair_absent]
  · change (substEnv θ hθ hnp env).upPair (substStackC G (θ.home hU) (env.up hU)) = none
    rw [substStackC_absentL G _ _ hl, Env.upPair_absent]

omit [ModalSys] in
theorem _root_.V12M.Ctx.HomesNPL.homeD {Γ : Ctx} (h : Γ.HomesNPL) : Γ.homeD.NoProjLast := by
  rcases Γ with ⟨ty, wit, wd, ac, _ | G⟩
  · intro v T hv
    cases hv
  · exact (Ctx.homeNPL_iff.mp h).1

theorem _root_.V12M.Ctx.HomesNPL.up {Γ : Ctx} (h : Γ.HomesNPL) : Γ.up.HomesNPL := by
  rcases Γ with ⟨ty, wit, wd, ac, _ | G⟩
  · trivial
  · exact Ctx.HomesNPL.upFrom h

/-- ⭐**`sat_subst`'s `⇑` case** (docs §12.67, 3d): with the substitution's home level present, the
    substituted formula holds at the target's home exactly when the formula holds at the
    substituted home, given the substitution lemma one level out (`ih`); both are false where
    the target's home is absent. -/
theorem sat_subst_up {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d₁ d₂ : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hnp : Γ.NoProjLast) (hnpH : Γ.HomesNPL)
    (hnpD : Δ.homeD.NoProjLast) {w : M.frame.W} (env : M.Env Δ w) (hU : ModalSys.upOn = true)
    (hh : Γ.home.isSome = true)
    (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) (hg : StackGen (env.up hU))
    {l : SubstLevel σ Δ.homeD} (hl : (θ.home hU).topD = some l)
    (hok : Subst.Ok Γ.up (θ.up Γ hU hF hfr l)) (φ : WFF σ Γ.up d₁) (ψ : WFF σ Δ.up d₂)
    (ih : ∀ {w₀ : M.frame.W} (E : M.Env Δ.up w₀), (∀ hU', StackGen (E.up hU')) →
      (M.sat E ψ ↔ M.sat (substEnv (θ.up Γ hU hF hfr l) hok (Ctx.noProjLast_upFrom hnpH.homeD)
        E) φ)) :
    M.satUpOf (env.upView hU) ψ ↔ M.satUpOf ((substEnv θ hθ hnp env).upView hU) φ := by
  rcases Γ with ⟨ty, wit, wd, ac, _ | G⟩
  · cases hh
  rcases Δ with ⟨ty', wit', wd', ac', _ | H'⟩
  · cases hl
  have hnpG : G.NoProjLast := hnpH.homeD
  obtain ⟨⟨ι', hlok, -⟩, -⟩ := Subst.homesFitC_topD (hc.home hU) hl
  have hst : θ.home hU = SubstStack.push (some l) (θ.home hU).rest := by
    conv_lhs => rw [← SubstStack.push_top_rest (θ.home hU)]
    change SubstStack.push ((θ.home hU).topD) _ = _
    rw [hl]
  change M.satUpOf (env.upPair (env.up hU)) ψ ↔
    M.satUpOf ((substEnv θ hθ hnp env).upPair (substStackC G (θ.home hU) (env.up hU))) φ
  have key := Frame.Stack.eq_of_view (env.up hU)
  rcases hv : (env.up hU).view with _ | ⟨d, s⟩
  · rw [hv] at key
    change env.up hU = Frame.Stack.absent at key
    rw [key, substStackC_absentR, Env.upPair_absent, Env.upPair_absent]
    exact Iff.rfl
  · rw [hv] at key
    change env.up hU = Frame.Stack.push d s at key
    rw [key] at hg
    obtain ⟨hgd, hgs⟩ := (stackGen_push d s).mp hg
    obtain ⟨a, hback, hbackPos⟩ := hgd (ModalSys.B_of_upOn hU)
    rw [key, hst, substStackC_push G l _ d s ⟨⟨hlok.ty, hlok.wit⟩, hnpG⟩, Env.upPair_push,
      Env.upPair_push, satUpOf_some, satUpOf_some, ih _ (fun _ => hgs)]
    exact iff_of_eq (congrArg (fun e => M.sat e φ)
      (substEnv_up_eq θ hθ hnp env hU hF hfr l hlok hnpG hnpD hok d s a hback hbackPos))

end Model

end V12M
