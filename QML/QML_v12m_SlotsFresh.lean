import QML.QML_v12m_UpFresh

/-!
# QML v12m — the slot condition with `⇑`'s invariants (docs §12.78 5)

`Ctx.SlotsFrom Γ d`, the condition every substitution and every rule carries: no quantifier slot
from `d` is visible (the fields of `Ctx.SlotsAt`), and, with `⇑` in force, the two invariants
`⇑`'s substitution needs (formerly the classes `HomeSlotsI` and `UpFreshI`):
* `homes`: no home has a slot from `d` (`Ctx.HomeSlots`);
* `fresh`: the context and every home are up-fresh with every witness's content declared
  (`Ctx.UpFreshWH`, over the completion `Ctx.full`); `⇑` is in force only with T and 4 off.

Both are gated on `ModalSys.upOn` and proved for real by every construction (no default
dismissal).  `Ctx.NoSlots` and its instances live here too.
-/

namespace V12M

variable [ModalSys]

namespace Ctx

/-! ## The completion: every same-layer content declared -/

/-- Whether an address is a content address `z.dia`, decided constructively (so that the case
    splits below stay free of choice). -/
instance VarSymb.decDia : (v : VarSymb) → Decidable (∃ z, v = .step z .dia)
  | .step z .dia => isTrue ⟨z, rfl⟩
  | .root _ => isFalse fun ⟨_, h⟩ => by cases h
  | .step _ .fst => isFalse fun ⟨_, h⟩ => by cases h
  | .step _ .snd => isFalse fun ⟨_, h⟩ => by cases h
  | .step _ .box => isFalse fun ⟨_, h⟩ => by cases h
  | .step _ .here => isFalse fun ⟨_, h⟩ => by cases h
  | .step _ .keep => isFalse fun ⟨_, h⟩ => by cases h
  | .step _ .at => isFalse fun ⟨_, h⟩ => by cases h
  | .step _ (.up _ _) => isFalse fun ⟨_, h⟩ => by cases h

/-- The declarations of the completion: each witness's content `y.dia`, where not declared
    already (`wit_dia` makes the types agree).  Identity contents are not needed: `⇑` is in force
    only with T off (`ModalSys.noT_of_upOn`), where there are none. -/
def fullTy (Γ : Ctx) : VarSymb → Option VarType
  | .step y .dia => match Γ.wit y with
      | some X => some X
      | none => Γ (.step y .dia)
  | v => Γ v

omit [ModalSys] in
/-- What `Γ` declares, its completion declares. -/
theorem fullTy_le (Γ : Ctx) : ∀ (v : VarSymb) {U : VarType}, Γ v = some U → Γ.fullTy v = some U
  | .root _, _, h => h
  | .step y .dia, U, h => by
      change (match Γ.wit y with | some X => some X | none => Γ (.step y .dia)) = some U
      cases hw : Γ.wit y with
      | none => exact h
      | some X =>
          rcases Γ.wit_dia y X hw with h' | h'
          · rw [h'] at h; cases h
          · rw [h'] at h; exact h
  | .step _ .at, _, h => h
  | .step _ .fst, _, h => h
  | .step _ .snd, _, h => h
  | .step _ .box, _, h => h
  | .step _ .here, _, h => h
  | .step _ .keep, _, h => h
  | .step _ (.up _ _), _, h => h

omit [ModalSys] in
theorem fullTy_ne {Γ : Ctx} {v : VarSymb} (h : ∀ y, v ≠ .step y .dia) : Γ.fullTy v = Γ v := by
  match v with
  | .step y .dia => exact absurd rfl (h y)
  | .root _ => rfl
  | .step _ .at => rfl
  | .step _ .fst => rfl
  | .step _ .snd => rfl
  | .step _ .box => rfl
  | .step _ .here => rfl
  | .step _ .keep => rfl
  | .step _ (.up _ _) => rfl

omit [ModalSys] in
theorem fullTy_dia (Γ : Ctx) (y : VarSymb) :
    Γ.fullTy (.step y .dia) = match Γ.wit y with
      | some X => some X
      | none => Γ (.step y .dia) := rfl

/-- ⭐**The completion** of a context: every content a `◇⁰_y` view could declare at this layer,
    declared.  `Γ.optIn y` lies between `Γ` and `Γ.full`. -/
def full (Γ : Ctx) : Ctx where
  ty := Γ.fullTy
  wit := Γ.wit
  home := Γ.home
  linked := Γ.linked
  wit_dia y X h := by
    right
    change (match Γ.wit y with | some X => some X | none => Γ (.step y .dia)) = some X
    rw [h]
  at_coh y T h :=
    VarSymb.refAll_mono (fun v U hv => fullTy_le Γ v hv) y (Γ.at_coh y T h)

/-- ⭐**Up-freshness with the contents declared** (docs §12.78 5): the completion is up-fresh.  It
    gives up-freshness at `Γ` and `Γ.optIn y` (both below the completion), and it contains "no
    witness is a declared `◇`-address". -/
def UpFreshW (Γ : Ctx) : Prop := Γ.full.UpFresh

/-- `UpFreshW` at a context and every home above it. -/
def UpFreshWH : Ctx → Prop
  | ⟨ty, wit, wd, ac, none, lk⟩ => UpFreshW ⟨ty, wit, wd, ac, none, lk⟩
  | ⟨ty, wit, wd, ac, some H, lk⟩ => UpFreshW ⟨ty, wit, wd, ac, some H, lk⟩ ∧ UpFreshWH H
termination_by structural H => H

theorem UpFreshWH.self {Δ : Ctx} (h : Δ.UpFreshWH) : Δ.UpFreshW := by
  rcases Δ with ⟨_, _, _, _, _ | _, _⟩
  · exact h
  · exact h.1

theorem UpFreshWH.home {Δ H : Ctx} (h : Δ.UpFreshWH) (hH : Δ.home = some H) : H.UpFreshWH := by
  rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · cases hH
  · cases hH
    exact h.2

theorem UpFreshWH.mk {Δ : Ctx} (h : Δ.UpFreshW) (hH : ∀ H, Δ.home = some H → H.UpFreshWH) :
    Δ.UpFreshWH := by
  rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · exact h
  · exact ⟨h, hH H' rfl⟩

/-! ## Up-freshness is antitone in the declarations -/

/-- ⭐Fewer declarations, fewer items and fewer extensions: up-freshness passes down. -/
theorem UpFresh.of_ty {Δ Δ' : Ctx} (hle : ∀ v T, Δ v = some T → Δ' v = some T)
    (h : Δ'.UpFresh) : Δ.UpFresh := by
  intro Y t q T hY hq hT
  refine h Y t q T ?_ hq (ref_of_ty hle hT)
  cases t <;> first
    | exact (hY : False).elim
    | (obtain ⟨A, hA⟩ := hY; exact ⟨A, ref_of_ty hle hA⟩)

theorem UpFreshW.upFresh {Δ : Ctx} (h : Δ.UpFreshW) : Δ.UpFresh :=
  UpFresh.of_ty (fun v _ hv => fullTy_le Δ v hv) h

theorem UpFreshWH.upFreshH {Δ : Ctx} (h : Δ.UpFreshWH) : Δ.UpFreshH :=
  UpFreshH.mk h.self.upFresh fun _ hH => UpFreshWH.upFreshH (h.home hH)
termination_by sizeOf Δ
decreasing_by exact sizeOf_home hH

omit [ModalSys] in
/-- A witness's view lies below the completion. -/
theorem optIn_le_full (Γ : Ctx) (y : VarSymb) :
    ∀ v T, Γ.optIn y v = some T → Γ.fullTy v = some T := by
  intro v T hv
  by_cases hc : v = .step y .dia
  · subst hc
    rw [optIn_apply, if_pos rfl] at hv
    rw [fullTy_dia]
    cases hw : Γ.wit y with
    | none => rw [hw] at hv; exact hv
    | some X => rw [hw] at hv; exact hv
  · rw [optIn_ne hc] at hv
    exact fullTy_le Γ v hv

theorem UpFreshW.optIn_upFresh {Δ : Ctx} (h : Δ.UpFreshW) (y : VarSymb) : (Δ.optIn y).UpFresh :=
  UpFresh.of_ty (optIn_le_full Δ y) h

omit [ModalSys] in
/-- A witness's view has the same completion. -/
theorem fullTy_optIn (Γ : Ctx) (y : VarSymb) : (Γ.optIn y).fullTy = Γ.fullTy := by
  funext v
  by_cases hd : ∃ z, v = .step z .dia
  · obtain ⟨z, rfl⟩ := hd
    rw [fullTy_dia, fullTy_dia]
    change (match Γ.wit z with | some X => some X | none => Γ.optIn y (.step z .dia)) = _
    cases hw : Γ.wit z with
    | some X => rfl
    | none =>
        change Γ.optIn y (.step z .dia) = Γ (.step z .dia)
        rw [optIn_apply]
        split_ifs with hc
        · obtain rfl : z = y := (VarSymb.step.inj hc).1
          rw [hw]
        · rfl
  · have hne : ∀ z, v ≠ .step z .dia := fun z he => hd ⟨z, he⟩
    rw [fullTy_ne hne, fullTy_ne hne, optIn_ne (hne y)]

theorem UpFreshW.optIn {Δ : Ctx} (h : Δ.UpFreshW) (y : VarSymb) : (Δ.optIn y).UpFreshW := by
  unfold UpFreshW
  exact UpFresh.of_ty (fun v T hv => by
    change (Δ.optIn y).fullTy v = some T at hv
    rw [fullTy_optIn] at hv
    exact hv) h

theorem UpFreshWH.optIn {Δ : Ctx} (h : Δ.UpFreshWH) (y : VarSymb) : (Δ.optIn y).UpFreshWH :=
  UpFreshWH.mk (h.self.optIn y) fun _ hH => h.home hH

/-! ## Declaring a root -/

/-- ⭐**Declaring a root keeps up-freshness**, fresh or not: everything else at the root is hidden
    (`Ctx.insert`), so the new root's items have no declared extension, and other roots are as
    they were. -/
theorem UpFresh.insert {Δ : Ctx} (h : Δ.UpFresh) (r : Root) (T : VarType) :
    (Δ.insert r T).UpFresh := by
  intro Y t q U hY hq hU
  by_cases hYr : Y.rt = r
  · obtain ⟨d, U', hd, π, he, -, hπ⟩ := ref_decomp _ _ hU
    have hdr : d.rt = r := by
      have := congrArg VarSymb.rt he
      rw [VarSymb.ext_rt, VarSymb.ext_rt] at this
      exact this.symm.trans hYr
    have hd0 : d = .root r := by
      by_contra hne
      rw [insert_below hne hdr] at hd
      cases hd
    subst hd0
    have hp := congrArg VarSymb.path he
    rw [VarSymb.ext_path, VarSymb.ext_path] at hp
    have ht : t ∈ π := by
      have : t ∈ (VarSymb.root r).path ++ π := by
        rw [← hp]; simp [VarSymb.path]
      simpa [VarSymb.path] using this
    have := hπ t ht
    rcases hY.step with rfl | rfl <;> cases this
  · have hcongr : ∀ w : VarSymb, w.rt = Y.rt → Δ.insert r T w = Δ w := fun w hw =>
      insert_ne_rt (by rw [hw]; exact hYr)
    have hY' : Δ.ItemAt Y t := by
      cases t <;> first
        | exact (hY : False).elim
        | (obtain ⟨A, hA⟩ := hY; exact ⟨A, (ref_congr_rt Y hcongr).symm.trans hA⟩)
    refine h Y t q U hY' hq ((ref_congr_rt _ fun w hw => hcongr w ?_).symm.trans hU)
    rw [hw, VarSymb.ext_rt]
    rfl

omit [ModalSys] in
/-- The completion of a declaration lies below the declaration in the completion. -/
theorem fullTy_insert_le (Γ : Ctx) (r : Root) (T : VarType) :
    ∀ v U, (Γ.insert r T).fullTy v = some U → Γ.full.insert r T v = some U := by
  intro v U hv
  by_cases hd : ∃ z, v = .step z .dia
  · obtain ⟨z, rfl⟩ := hd
    rw [fullTy_dia] at hv
    have hne : VarSymb.step z .dia ≠ .root r := fun he => by cases he
    by_cases hz : z.rt = r
    · change (match (if z.rt = r then none else Γ.wit z) with
        | some X => some X | none => Γ.insert r T (.step z .dia)) = some U at hv
      rw [if_pos hz, insert_below hne hz] at hv
      cases hv
    · have hz' : (VarSymb.step z .dia).rt ≠ r := hz
      change (match (if z.rt = r then none else Γ.wit z) with
        | some X => some X | none => Γ.insert r T (.step z .dia)) = some U at hv
      rw [if_neg hz, insert_ne_rt hz'] at hv
      rw [insert_ne_rt hz']
      exact hv
  · have hne : ∀ z, v ≠ .step z .dia := fun z he => hd ⟨z, he⟩
    rw [fullTy_ne hne] at hv
    rw [insert_apply] at hv ⊢
    split_ifs at hv ⊢
    all_goals first
      | exact hv
      | (change Γ.fullTy v = some U; rw [fullTy_ne hne]; exact hv)

theorem UpFreshW.insert {Δ : Ctx} (h : Δ.UpFreshW) (r : Root) (T : VarType) :
    (Δ.insert r T).UpFreshW :=
  UpFresh.of_ty (fullTy_insert_le Δ r T) (UpFresh.insert h r T)

theorem UpFreshWH.insert {Δ : Ctx} (h : Δ.UpFreshWH) (r : Root) (T : VarType) :
    (Δ.insert r T).UpFreshWH :=
  UpFreshWH.mk (h.self.insert r T) fun _ hH => h.home hH

/-! ## The views -/

/-- A context whose declarations are all items of an up-fresh context, read one step on, is
    up-fresh. -/
theorem UpFresh.of_decl {Δ Δ' : Ctx} (h : Δ.UpFresh)
    (hd : ∀ d U, Δ' d = some U → ∃ Y t, d = .step Y t ∧ Δ.ItemAt Y t) : Δ'.UpFresh :=
  h.of_items fun v _ hv => by
    obtain ⟨d, U, hdU, π, rfl, -, hπ⟩ := ref_decomp _ v hv
    obtain ⟨Y, t, rfl, hY⟩ := hd d U hdU
    exact ⟨Y, t, π, rfl, hπ, hY⟩

/-- The completion of the `□` view declares items of the context: the `□`-items `u.box` and the
    witnesses' contents `y.dia`. -/
theorem full_boxIn_decl {Δ : Ctx} (hF : ModalSys.Four = false) {d : VarSymb} {U : VarType}
    (h : Δ.boxIn.fullTy d = some U) : ∃ Y t, d = .step Y t ∧ Δ.ItemAt Y t := by
  by_cases hdz : ∃ z, d = .step z .dia
  · obtain ⟨z, rfl⟩ := hdz
    rw [fullTy_dia] at h
    cases hw : Δ.boxIn.wit z with
    | some X => exact ⟨z, .dia, rfl, X, (boxIn_wit.mp hw).2.2⟩
    | none =>
        rw [hw] at h
        exact boxIn_decl hF h
  · rw [fullTy_ne fun z he => hdz ⟨z, he⟩] at h
    exact boxIn_decl hF h

/-- The same for the `◇_x` view, which adds `x`'s content. -/
theorem full_diaIn_decl {Δ : Ctx} (hF : ModalSys.Four = false) (x : VarSymb) {d : VarSymb}
    {U : VarType} (h : (Δ.diaIn x).fullTy d = some U) : ∃ Y t, d = .step Y t ∧ Δ.ItemAt Y t := by
  by_cases hdz : ∃ z, d = .step z .dia
  · obtain ⟨z, rfl⟩ := hdz
    rw [fullTy_dia] at h
    cases hw : (Δ.diaIn x).wit z with
    | some X => exact ⟨z, .dia, rfl, X, (boxIn_wit.mp hw).2.2⟩
    | none =>
        rw [hw] at h
        obtain ⟨-, rfl, hz⟩ := diaIn_dia h
        exact ⟨z, .dia, rfl, U, hz⟩
  · rw [fullTy_ne fun z he => hdz ⟨z, he⟩] at h
    match d, h with
    | .step u .at, h =>
        exfalso
        have := (diaIn_at h).1
        rw [ModalSys.keepOpt_false_of_keepOnly (by simp [ModalSys.keepOnly, hF])] at this
        cases this
    | .step u .dia, _ => exact absurd ⟨u, rfl⟩ hdz
    | .root _, h => exact boxIn_decl hF h
    | .step _ .fst, h => exact boxIn_decl hF h
    | .step _ .snd, h => exact boxIn_decl hF h
    | .step _ .box, h => exact boxIn_decl hF h
    | .step _ .here, h => exact boxIn_decl hF h
    | .step _ .keep, h => exact boxIn_decl hF h
    | .step _ (.up _ _), h => exact boxIn_decl hF h

/-- ⭐**The `□` view keeps the invariant** (4 off). -/
theorem UpFreshW.boxIn {Δ : Ctx} (hF : ModalSys.Four = false) (h : Δ.UpFreshW) :
    Δ.boxIn.UpFreshW :=
  UpFresh.of_decl h.upFresh fun _ _ hd => full_boxIn_decl hF hd

/-- ⭐**The `◇_x` view keeps the invariant** (4 off). -/
theorem UpFreshW.diaIn {Δ : Ctx} (hF : ModalSys.Four = false) (h : Δ.UpFreshW) (x : VarSymb) :
    (Δ.diaIn x).UpFreshW :=
  UpFresh.of_decl h.upFresh fun _ _ hd => full_diaIn_decl hF x hd

theorem UpFreshWH.boxIn {Δ : Ctx} (hF : ModalSys.Four = false) (h : Δ.UpFreshWH) :
    Δ.boxIn.UpFreshWH :=
  UpFreshWH.mk (h.self.boxIn hF) fun _ hH => by cases hH; exact h

theorem UpFreshWH.diaIn {Δ : Ctx} (hF : ModalSys.Four = false) (h : Δ.UpFreshWH) (x : VarSymb) :
    (Δ.diaIn x).UpFreshWH :=
  UpFreshWH.mk (h.self.diaIn hF x) fun _ hH => by cases hH; exact h

/-! ## `⇑`'s view -/

omit [ModalSys] in
theorem upShift_eq_dia {v z : VarSymb} (h : v.upShift = .step z .dia) :
    ∃ z', v = .step z' .dia ∧ z = z'.upShift := by
  match v, h with
  | .step z' .dia, h =>
      exact ⟨z', rfl, (VarSymb.step.inj h).1.symm⟩
  | .root _, h => cases h
  | .step _ .fst, h => cases h
  | .step _ .snd, h => cases h
  | .step _ .box, h => cases h
  | .step _ .here, h => cases h
  | .step _ .keep, h => cases h
  | .step _ .at, h => cases h
  | .step _ (.up _ _), h => cases h

/-- The completion of `⇑`'s view at its home's addresses is the home's completion. -/
theorem fullTy_upFrom_upShift (Γ H : Ctx) (v : VarSymb) :
    (Γ.upFrom H).fullTy v.upShift = H.fullTy v := by
  by_cases hd : ∃ z, v = .step z .dia
  · obtain ⟨z, rfl⟩ := hd
    change (Γ.upFrom H).fullTy (.step z.upShift .dia) = _
    rw [fullTy_dia, fullTy_dia, upFrom_wit_upShift]
    cases H.wit z with
    | some _ => rfl
    | none => exact upFrom_upShift Γ H (.step z .dia)
  · have hne : ∀ z, v.upShift ≠ .step z .dia := fun z he => by
      obtain ⟨z', rfl, -⟩ := upShift_eq_dia he
      exact hd ⟨z', rfl⟩
    rw [fullTy_ne hne, fullTy_ne fun z he => hd ⟨z, he⟩]
    exact upFrom_upShift Γ H v

/-- What the completion of `⇑`'s view declares: the home's completion one level out, the back
    entries, and the back witnesses' contents. -/
theorem full_upFrom_cases {Γ H : Ctx} {v : VarSymb} {T : VarType}
    (h : (Γ.upFrom H).fullTy v = some T) :
    (∃ v', v = v'.upShift ∧ H.fullTy v' = some T) ∨
      (∃ n, v = .step n (.up .back 0) ∧ Γ.backTy n = some T) ∨
      (∃ x, v = .step (.step x (.up .back 0)) .dia ∧ Γ.backWit x = some T) := by
  by_cases hd : ∃ z, v = .step z .dia
  · obtain ⟨z, rfl⟩ := hd
    rw [fullTy_dia] at h
    cases hw : (Γ.upFrom H).wit z with
    | some X =>
        rw [hw] at h
        cases h
        rw [upFrom_wit] at hw
        cases hb : z.backOf with
        | some x =>
            rw [hb] at hw
            dsimp only at hw
            obtain rfl := VarSymb.eq_of_backOf hb
            exact .inr (.inr ⟨x, rfl, hw⟩)
        | none =>
            rw [hb] at hw
            dsimp only at hw
            cases hu : z.upUnshift with
            | none => rw [hu] at hw; cases hw
            | some z' =>
                rw [hu, Option.bind_some] at hw
                obtain rfl := VarSymb.eq_upShift_of_upUnshift hu
                refine .inl ⟨.step z' .dia, rfl, ?_⟩
                rw [fullTy_dia, hw]
    | none =>
        rw [hw] at h
        rcases upFrom_cases h with ⟨v', hv', hH⟩ | ⟨n, hn, -⟩
        · exact .inl ⟨v', hv', fullTy_le H v' hH⟩
        · cases hn
  · rw [fullTy_ne fun z he => hd ⟨z, he⟩] at h
    rcases upFrom_cases h with ⟨v', rfl, hH⟩ | ⟨n, rfl, hn⟩
    · exact .inl ⟨v', rfl, fullTy_le H v' hH⟩
    · exact .inr (.inl ⟨n, rfl, hn⟩)

/-- The completion of `⇑`'s view reaches the home's completion one level out. -/
theorem full_upFrom_ref_upShift (Γ H : Ctx) :
    ∀ v : VarSymb, (Γ.upFrom H).full.ref v.upShift = H.full.ref v
  | .root r => fullTy_upFrom_upShift Γ H (.root r)
  | .step v st => by
      by_cases hs : st.isStruct = true
      · cases st with
        | fst =>
            change (Γ.upFrom H).full.ref (.step v.upShift .fst) = _
            rw [ref_step_proj _ _ rfl, ref_step_proj _ _ rfl, full_upFrom_ref_upShift Γ H v]
        | snd =>
            change (Γ.upFrom H).full.ref (.step v.upShift .snd) = _
            rw [ref_step_proj _ _ rfl, ref_step_proj _ _ rfl, full_upFrom_ref_upShift Γ H v]
        | here =>
            change (Γ.upFrom H).full.ref (.step v.upShift .here) = _
            rw [ref_step_proj _ _ rfl, ref_step_proj _ _ rfl, full_upFrom_ref_upShift Γ H v]
        | _ => cases hs
      · change (Γ.upFrom H).full.ref (.step v.upShift st.upShift) = _
        rw [ref_step_nonproj _ _ (by rwa [Step.isStruct_upShift]), ref_step_nonproj _ _ hs]
        exact fullTy_upFrom_upShift Γ H (.step v st)

/-- What the completion of `⇑`'s view reaches: a home address one level out, or a back address
    followed by projections, a back witness's content with `dia` first. -/
theorem full_upFrom_ref_cases {Γ H : Ctx} {v : VarSymb} {T : VarType}
    (h : (Γ.upFrom H).full.ref v = some T) :
    (∃ v' : VarSymb, v = v'.upShift) ∨
      (∃ n π, v = (VarSymb.step n (.up .back 0)).ext π ∧ (∀ s ∈ π, s.isStruct = true) ∧
        ∃ A, Γ.backTy n = some A) ∨
      (∃ x π, v = (VarSymb.step x (.up .back 0)).ext (.dia :: π) ∧
        (∀ s ∈ π, s.isStruct = true) ∧ ∃ X, Γ.backWit x = some X) := by
  obtain ⟨d, U, hd, π, rfl, -, hπ⟩ := ref_decomp _ v h
  rcases full_upFrom_cases hd with ⟨d', rfl, -⟩ | ⟨n, rfl, hn⟩ | ⟨x, rfl, hx⟩
  · exact .inl ⟨d'.ext π, (VarSymb.upShift_ext d' fun k i hm => by cases hπ _ hm).symm⟩
  · exact .inr (.inl ⟨n, π, rfl, hπ, _, hn⟩)
  · exact .inr (.inr ⟨x, π, rfl, hπ, _, hx⟩)

theorem itemAt_full_upShift {Δ H : Ctx} {v : VarSymb} {t : Step}
    (h : (Δ.upFrom H).full.ItemAt v.upShift t) : H.full.ItemAt v t := by
  cases t <;> (simp only [ItemAt, full_upFrom_ref_upShift] at h ⊢; try exact h)

/-- A back address reached in the completion of `⇑`'s view: a back entry followed by
    projections, or a back witness's content followed by projections. -/
theorem full_upFrom_back {Δ H : Ctx} {n : VarSymb} {π : List Step} {T : VarType}
    (hπ : Step.UpFree π)
    (hr : (Δ.upFrom H).full.ref ((VarSymb.step n (.up .back 0)).ext π) = some T) :
    ((∀ s ∈ π, s.isStruct = true) ∧ ∃ A, Δ.backTy n = some A) ∨
      (∃ π', π = .dia :: π' ∧ (∀ s ∈ π', s.isStruct = true) ∧ ∃ X, Δ.backWit n = some X) := by
  rcases full_upFrom_ref_cases hr with ⟨v', hv'⟩ | ⟨n', π', hv', hπ', hn⟩ |
      ⟨x, π', hv', hπ', hx⟩
  · have h₁ := VarSymb.upUnshift_back n π
    rw [hv', VarSymb.upUnshift_upShift] at h₁
    cases h₁
  · have h₁ := VarSymb.lastUp_up n .back 0 hπ
    rw [hv', VarSymb.lastUp_up n' .back 0 (fun k i hm => by cases hπ' _ hm)] at h₁
    simp only [Option.some.injEq, Prod.mk.injEq] at h₁
    obtain ⟨rfl, -, -, rfl⟩ := h₁
    exact .inl ⟨hπ', hn⟩
  · have h₁ := VarSymb.lastUp_up n .back 0 hπ
    rw [hv', VarSymb.lastUp_up x .back 0 (p := .dia :: π')
      (Step.UpFree.cons (fun _ _ e => nomatch e) (fun k i hm => by cases hπ' _ hm))] at h₁
    simp only [Option.some.injEq, Prod.mk.injEq] at h₁
    obtain ⟨rfl, -, -, rfl⟩ := h₁
    exact .inr ⟨π', rfl, hπ', hx⟩

/-- ⭐**`⇑`'s view keeps the invariant when its home has it.**  As `UpFresh.upFrom`, with the back
    witnesses' contents: a back address is a `□`-address's (a back entry) or a `◇`-address's (a
    back witness), never both, so a content extends no back entry's item, and nothing declared
    extends a content's item. -/
theorem UpFreshW.upFrom {Δ H : Ctx} (h : H.UpFreshW) : (Δ.upFrom H).UpFreshW := by
  intro u t q T hu hq hT
  have htn : ∀ k i, t ≠ .up k i := by
    rcases hu.step with rfl | rfl <;> exact fun _ _ e => nomatch e
  have hts : t.isStruct = false := by rcases hu.step with rfl | rfl <;> rfl
  obtain ⟨U, hU⟩ := hu.ref
  rcases full_upFrom_ref_cases hU with ⟨u', rfl⟩ | ⟨n, π, rfl, hπ, A, hn⟩ |
      ⟨x, π, rfl, hπ, X, hx⟩
  · have hq' : Step.UpFree (t :: q) := Step.UpFree.cons htn hq
    have e : (VarSymb.step u'.upShift t).ext q = ((VarSymb.step u' t).ext q).upShift :=
      (VarSymb.upShift_ext u' hq').symm
    rw [e, full_upFrom_ref_upShift] at hT
    exact h u' t q T (itemAt_full_upShift hu) hq hT
  · have hfree : Step.UpFree (π ++ t :: q) :=
      Step.UpFree.append (fun k i hm => by cases hπ _ hm) (Step.UpFree.cons htn hq)
    rw [show (VarSymb.step ((VarSymb.step n (.up .back 0)).ext π) t).ext q =
      (VarSymb.step n (.up .back 0)).ext (π ++ t :: q) by rw [VarSymb.ext_append]; rfl] at hT
    rcases full_upFrom_back hfree hT with ⟨hπ', -⟩ | ⟨π', hp, -, X, hx⟩
    · have := hπ' t (by simp)
      rw [hts] at this
      cases this
    · cases π with
      | cons s π₀ =>
          have hs := hπ s (by simp)
          simp only [List.cons_append, List.cons.injEq] at hp
          rw [hp.1] at hs
          cases hs
      | nil =>
          have hb₁ := (backTy_ref hn).2
          have hb₂ := (backWit_ref hx).2
          rw [hb₁] at hb₂
          cases hb₂
  · have hfree : Step.UpFree (.dia :: (π ++ t :: q)) :=
      Step.UpFree.cons (fun _ _ e => nomatch e)
        (Step.UpFree.append (fun k i hm => by cases hπ _ hm) (Step.UpFree.cons htn hq))
    rw [show (VarSymb.step ((VarSymb.step x (.up .back 0)).ext (.dia :: π)) t).ext q =
      (VarSymb.step x (.up .back 0)).ext ((.dia :: π) ++ t :: q) by
        rw [VarSymb.ext_append]; rfl] at hT
    rcases full_upFrom_back hfree hT with ⟨hπ', -⟩ | ⟨π', hp, hπ', -⟩
    · have := hπ' .dia (by simp)
      cases this
    · simp only [List.cons.injEq] at hp
      have := hπ' t (by rw [← hp.2]; simp)
      rw [hts] at this
      cases this

theorem UpFreshWH.upFrom {Δ H : Ctx} (h : H.UpFreshWH) : (Δ.upFrom H).UpFreshWH :=
  UpFreshWH.mk h.self.upFrom fun _ hH' => h.home hH'

omit [ModalSys] in
theorem full_empty (v : VarSymb) : Ctx.empty.full v = none := by
  cases v with
  | root _ => rfl
  | step v s => cases s <;> rfl

/-- The empty context has the invariant. -/
theorem UpFreshWH.empty : Ctx.empty.UpFreshWH :=
  UpFreshWH.mk (fun _ _ _ _ _ _ hT => by
    obtain ⟨d, _, hd, -⟩ := ref_decomp _ _ hT
    rw [full_empty] at hd
    cases hd) fun _ h => by cases h

theorem UpFreshWH.up {Δ : Ctx} (h : Δ.UpFreshWH) : Δ.up.UpFreshWH := by
  change (Δ.upFrom (Δ.home.getD Ctx.empty)).UpFreshWH
  cases hH : Δ.home with
  | none => exact UpFreshWH.empty.upFrom
  | some H => exact (h.home hH).upFrom

/-! ## Smaller contexts -/

omit [ModalSys] in
/-- More declarations and witnesses, more in the completion. -/
theorem fullTy_mono {Γ Γ' : Ctx} (hty : ∀ v T, Γ v = some T → Γ' v = some T)
    (hwit : ∀ y X, Γ.wit y = some X → Γ'.wit y = some X) :
    ∀ v U, Γ.fullTy v = some U → Γ'.fullTy v = some U := by
  intro v U hv
  by_cases hd : ∃ z, v = .step z .dia
  · obtain ⟨z, rfl⟩ := hd
    rw [fullTy_dia] at hv ⊢
    cases hw : Γ.wit z with
    | some X =>
        rw [hw] at hv
        rw [hwit z X hw]
        exact hv
    | none =>
        rw [hw] at hv
        have h₁ := fullTy_le Γ' _ (hty _ _ hv)
        rw [fullTy_dia] at h₁
        exact h₁
  · rw [fullTy_ne fun z he => hd ⟨z, he⟩] at hv ⊢
    exact hty v U hv

theorem UpFreshW.of_incl {Γ Γ' : Ctx} (hty : ∀ v T, Γ v = some T → Γ' v = some T)
    (hwit : ∀ y X, Γ.wit y = some X → Γ'.wit y = some X) (h : Γ'.UpFreshW) : Γ.UpFreshW :=
  UpFresh.of_ty (Δ' := Γ'.full) (fullTy_mono hty hwit) h

/-- Homes included in a chain with the invariant have it. -/
theorem UpFreshWH.of_homeIncl : (G H : Ctx) → HomeIncl G (some H) → H.UpFreshWH →
    G.UpFreshWH
  | ⟨_, _, _, _, none, _⟩, _, hg, h => UpFreshW.of_incl hg.1 hg.2.1 h.self
  | ⟨_, _, _, _, some _, _⟩, ⟨_, _, _, _, none, _⟩, hg, _ =>
      (HomeIncl.none_false _ (HomeIncl.some_iff.mp hg).2.2.2).elim
  | ⟨_, _, _, _, some G₀, _⟩, ⟨_, _, _, _, some H₀, _⟩, hg, h =>
      ⟨UpFreshW.of_incl hg.1 hg.2.1 h.1,
        UpFreshWH.of_homeIncl G₀ H₀ (HomeIncl.some_iff.mp hg).2.2.2 h.2⟩
termination_by structural G => G

/-- ⭐**A smaller context keeps the invariant** (its homes included level by level). -/
theorem UpFreshWH.of_le {Γ Γ' : Ctx} (h : Γ.Le Γ') (hU : ModalSys.upOn = true)
    (h' : Γ'.UpFreshWH) : Γ.UpFreshWH := by
  have hr := h.home hU
  rcases Γ with ⟨ty, wit, wd, ac, _ | H, lk⟩
  · exact UpFreshW.of_incl h.ty h.wit h'.self
  · rcases Γ' with ⟨ty', wit', wd', ac', _ | H', lk'⟩
    · exact (HomeIncl.none_false _ hr.2).elim
    · exact ⟨UpFreshW.of_incl h.ty h.wit h'.self, UpFreshWH.of_homeIncl H H' hr.2 h'.2⟩

/-! ## The slot condition -/

/-- ⭐**No slot at or above `d` is visible**, as an address or as a witness; with `⇑` in force
    also none at any home (`homes`), and the context and its homes are up-fresh with their
    contents (`fresh`). -/
structure SlotsFrom (Γ : Ctx) (d : ℕ) : Prop where
  ty : ∀ v n, v.rt = .bnd n → d ≤ n → Γ v = none
  wit : ∀ y n, y.rt = .bnd n → d ≤ n → Γ.wit y = none
  homes : ModalSys.upOn = true → Γ.HomeSlots d
  fresh : ModalSys.upOn = true → Γ.UpFreshWH

instance {Γ : Ctx} {d : ℕ} :
    CoeFun (Γ.SlotsFrom d) (fun _ => ∀ v n, v.rt = .bnd n → d ≤ n → Γ v = none) :=
  ⟨SlotsFrom.ty⟩

theorem SlotsFrom.toSlotsAt {Γ : Ctx} {d : ℕ} (h : Γ.SlotsFrom d) : Γ.SlotsAt d :=
  ⟨h.ty, h.wit⟩

theorem SlotsFrom.root {Γ : Ctx} {d : ℕ} (h : Γ.SlotsFrom d) : Γ (.root (.bnd d)) = none :=
  h.toSlotsAt.root

theorem SlotsFrom.rootFresh {Γ : Ctx} {d n : ℕ} (h : Γ.SlotsFrom d) (hn : d ≤ n) :
    Γ.RootFresh (.bnd n) :=
  h.toSlotsAt.rootFresh hn

/-- The fresh root a slot condition gives (`le_insert`'s hypothesis). -/
theorem SlotsFrom.rf {Γ : Ctx} {d : ℕ} (h : Γ.SlotsFrom d) : Γ.RootFresh (.bnd d) :=
  h.rootFresh le_rfl

/-- With T off an identity view declares nothing new. -/
theorem fullTy_optInT_le {Γ : Ctx} (hT : ModalSys.T = false) (y : VarSymb) :
    ∀ v U, (Γ.optInT y).fullTy v = some U → Γ.fullTy v = some U := by
  have hw : Γ.witT y = none := by unfold witT; rw [hT]; simp
  have hty : ∀ v, Γ.optInT y v = Γ v := fun v => by
    by_cases hv : v = .step y .at
    · subst hv; exact optInT_content_none hw
    · exact optInT_ne hv
  intro v U hv
  by_cases hd : ∃ z, v = .step z .dia
  · obtain ⟨z, rfl⟩ := hd
    rw [fullTy_dia] at hv ⊢
    change (match Γ.wit z with | some X => some X | none => Γ.optInT y (.step z .dia)) = _ at hv
    rw [hty] at hv
    exact hv
  · rw [fullTy_ne fun z he => hd ⟨z, he⟩] at hv ⊢
    rw [← hty]
    exact hv

theorem UpFreshWH.optInT {Γ : Ctx} (hT : ModalSys.T = false) (h : Γ.UpFreshWH) (y : VarSymb) :
    (Γ.optInT y).UpFreshWH :=
  UpFreshWH.mk (UpFresh.of_ty (Δ' := Γ.full) (fullTy_optInT_le (Γ := Γ) hT y) h.self)
    fun _ hH => h.home hH

theorem SlotsFrom.mono' {Γ : Ctx} {d e : ℕ} (h : Γ.SlotsFrom d) (hde : d ≤ e) :
    Γ.SlotsFrom e :=
  ⟨(h.toSlotsAt.mono' hde).ty, (h.toSlotsAt.mono' hde).wit,
    fun hU => HomeSlots.mono _ (h.homes hU) hde, h.fresh⟩

theorem SlotsFrom.insert {Γ : Ctx} {d : ℕ} (h : Γ.SlotsFrom d) (T : VarType) :
    (Γ.insert (.bnd d) T).SlotsFrom (d + 1) :=
  ⟨(h.toSlotsAt.insert T).ty, (h.toSlotsAt.insert T).wit,
    fun hU => (h.homes hU).insert _ T, fun hU => (h.fresh hU).insert _ T⟩

theorem SlotsFrom.insertFree {Γ : Ctx} {d : ℕ} (h : Γ.SlotsFrom d) (u : ℕ) (T : VarType) :
    (Γ.insert (.free u) T).SlotsFrom d :=
  ⟨(h.toSlotsAt.insertFree u T).ty, (h.toSlotsAt.insertFree u T).wit,
    fun hU => HomeSlots.mk fun _ hH => (h.homes hU).of_home hH,
    fun hU => (h.fresh hU).insert _ T⟩

theorem SlotsFrom.boxIn {Γ : Ctx} {d : ℕ} (h : Γ.SlotsFrom d) : Γ.boxIn.SlotsFrom d :=
  ⟨h.toSlotsAt.boxIn.ty, h.toSlotsAt.boxIn.wit,
    fun hU => HomeSlots.boxIn h.toSlotsAt (h.homes hU),
    fun hU => (h.fresh hU).boxIn (ModalSys.noFour_of_upOn hU)⟩

theorem SlotsFrom.diaIn {Γ : Ctx} {d : ℕ} (h : Γ.SlotsFrom d) (x : VarSymb) :
    (Γ.diaIn x).SlotsFrom d :=
  ⟨(h.toSlotsAt.diaIn x).ty, (h.toSlotsAt.diaIn x).wit,
    fun hU => HomeSlots.diaIn h.toSlotsAt (h.homes hU) x,
    fun hU => (h.fresh hU).diaIn (ModalSys.noFour_of_upOn hU) x⟩

theorem SlotsFrom.optIn {Γ : Ctx} {d : ℕ} (h : Γ.SlotsFrom d) (y : VarSymb) :
    (Γ.optIn y).SlotsFrom d :=
  ⟨(h.toSlotsAt.optIn y).ty, (h.toSlotsAt.optIn y).wit,
    fun hU => (h.homes hU).optIn y, fun hU => (h.fresh hU).optIn y⟩

theorem SlotsFrom.optInT {Γ : Ctx} {d : ℕ} (h : Γ.SlotsFrom d) (y : VarSymb) :
    (Γ.optInT y).SlotsFrom d :=
  ⟨(h.toSlotsAt.optInT y).ty, (h.toSlotsAt.optInT y).wit,
    fun hU => (h.homes hU).optInT y,
    fun hU => (h.fresh hU).optInT (ModalSys.noT_of_upOn hU) y⟩

theorem SlotsFrom.optInK {Γ : Ctx} {d : ℕ} (h : Γ.SlotsFrom d) :
    ∀ (k : WitKind) (y : VarSymb), (Γ.optInK k y).SlotsFrom d
  | .arrow, y => h.optIn y
  | .ident, y => h.optInT y

/-- ⭐**`⇑`'s view has no slot from `d`** where the context and its homes have none, and keeps
    the invariants. -/
theorem SlotsFrom.up {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) (h : Γ.HomeSlots d) :
    Γ.up.SlotsFrom d :=
  ⟨(hs.toSlotsAt.up h).ty, (hs.toSlotsAt.up h).wit,
    fun _ => h.up, fun hU => (hs.fresh hU).up⟩

/-- The empty context: no slot, no home, nothing to be up-fresh about. -/
theorem SlotsFrom.empty (d : ℕ) : Ctx.empty.SlotsFrom d :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => trivial, fun _ => UpFreshWH.empty⟩

/-! ## Contexts without slots -/

/-- No quantifier slot is visible: the contexts proofs live in.  Found by instance search. -/
class NoSlots (Γ : Ctx) : Prop where
  slots : Γ.SlotsFrom 0

instance : Ctx.empty.NoSlots := ⟨SlotsFrom.empty 0⟩

/-- With `⇑` in force a context without slots has none at its homes either. -/
theorem NoSlots.homes {Γ : Ctx} [Γ.NoSlots] (hU : ModalSys.upOn = true) : Γ.HomeSlots 0 :=
  NoSlots.slots.homes hU

/-- With `⇑` in force a context without slots is up-fresh at every home. -/
theorem NoSlots.upFreshH {Γ : Ctx} [Γ.NoSlots] (hU : ModalSys.upOn = true) : Γ.UpFreshH :=
  (NoSlots.slots.fresh hU).upFreshH

instance {Γ : Ctx} [h : Γ.NoSlots] {u : ℕ} {T : VarType} : (Γ.insert (.free u) T).NoSlots :=
  ⟨h.slots.insertFree u T⟩

instance {Γ : Ctx} [h : Γ.NoSlots] : Γ.boxIn.NoSlots := ⟨h.slots.boxIn⟩

instance {Γ : Ctx} [h : Γ.NoSlots] {x : VarSymb} : (Γ.diaIn x).NoSlots := ⟨h.slots.diaIn x⟩

instance {Γ : Ctx} [h : Γ.NoSlots] {y : VarSymb} : (Γ.optIn y).NoSlots := ⟨h.slots.optIn y⟩

instance {Γ : Ctx} [h : Γ.NoSlots] {y : VarSymb} : (Γ.optInT y).NoSlots := ⟨h.slots.optInT y⟩

instance {Γ : Ctx} [h : Γ.NoSlots] {k : WitKind} {y : VarSymb} : (Γ.optInK k y).NoSlots :=
  ⟨h.slots.optInK k y⟩

end Ctx

end V12M
