import QML.QML_v12m_SemShift
import QML.QML_v12m_SubstTwice

/-!
# QML v12m — semantics of substitution (terms)

A substitution `θ` over `Δ` and an environment over `Δ` give an environment over the source `Γ`
(`substEnv`): each address gets the value of its entry — an address its value, a term its value.
Then ⭐`interp_subst`: substituting and then evaluating is evaluating in the substituted
environment.

`Subst.Ok` only speaks about addresses whose last step is not a projection, so the source context
is required to have no such visible address (`Ctx.NoProjLast`); every context built from roots and
modal views qualifies.

The modal cases use the β laws and extensionality: the substituted environment pushed into a `□`
or `◇` view is the substituted environment of the view (`substEnv_box`, `substEnv_dia`).
-/

namespace V12M

variable [ModalSys]

/-- No visible address ends in a projection. -/
def Ctx.NoProjLast (Γ : Ctx) : Prop := ∀ v T, Γ v = some T → v.lastProj = false

theorem Ctx.noProjLast_boxIn (Γ : Ctx) : Γ.boxIn.NoProjLast := by
  intro v T hv
  match v with
  | .step _ .box => rfl
  | .step _ .keep => rfl
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv

theorem Ctx.noProjLast_diaIn (Γ : Ctx) (x : VarSymb) : (Γ.diaIn x).NoProjLast := by
  intro v T hv
  match v with
  | .step _ .dia => rfl
  | .step _ .at => rfl
  | .step _ .box => rfl
  | .step _ .keep => rfl
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv

namespace Model

variable {σ : Signature} {F : Arrows.{u, v} σ} {Root : F.W → Type u}
  [Arrows.RootKeep F Root]

/-! ## Shapes: reading a `□` view at the current world, and keeping it -/

/-- Under T, the `□` view collapsed at the current level agrees with the environment across the
    collapse — the shape counterpart of `Env.collapseAgree_self`. -/
theorem ShEnv.collapseAgree_self [Arrows.RootKeepLaws F Root] (hT : ModalSys.T = true)
    {Γ : Ctx} {w : F.W}
    (ρ : ShEnv F Root Γ w) (j : ℕ) :
    ShEnv.CollapseAgree (Ctx.collapses_boxIn_self hT Γ)
      ((ρ.boxPush j).mapLeaves (Arrows.Leaf.collapse hT j)) ρ j := by
  refine ShEnv.CollapseAgree.of_raw ?_
  intro v T _ hv
  match v with
  | .step u .box =>
      have hu := Ctx.boxIn_step_box hv
      rw [ShEnv.ref_congr ρ j
        (VarSymb.collapse_level_zero (s := .box) rfl (by decide) (by decide)) _
        (Ctx.ref_here_of hT hu), ShEnv.ref_proj ρ j (rfl : Step.here.isStruct = true) hu]
      rfl
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep hv
      rw [ShEnv.ref_congr ρ j (VarSymb.collapse_keep_zero (v := u)) _ hu]
      cases T with
      | VTypeBox A =>
          change Shp.map (Arrows.Leaf.collapse hT j)
              (Shp.box ((ρ.ref j u hu).inner.map (Arrows.Leaf.shift hF j))) = ρ.ref j u hu
          simp only [Shp.map, Shp.map_map]
          rw [Shp.map_congr (g := Arrows.Leaf.collapse hT j ∘ Arrows.Leaf.shift hF j) (g' := id)
            (fun ℓ => Arrows.Leaf.collapse_shift_self hT hF j ℓ), Shp.map_id]
          exact (Shp.box_eta _).symm
      | VTypeDia A =>
          change Shp.map (Arrows.Leaf.collapse hT j)
              (Shp.dia (Arrows.Leaf.dk hF j (ρ.ref j u hu).label)
                ((ρ.ref j u hu).body.map (Arrows.Leaf.dkB hF j))) = ρ.ref j u hu
          simp only [Shp.map, Shp.map_map]
          rw [Shp.map_congr (g := Arrows.Leaf.collapse hT j ∘ Arrows.Leaf.dkB hF j) (g' := id)
            (fun ℓ => Arrows.Leaf.collapse_dkB_self hT hF j ℓ), Shp.map_id,
            Arrows.Leaf.collapse_dk_self hT hF j]
          exact (Shp.dia_eta _).symm
      | _ => cases hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

/-- Under 4, the `□` view kept and pushed once more agrees, across the shift, with the `□` view
    shifted at its level — the shape counterpart of `Env.shiftAgree_twoBox`. -/
theorem ShEnv.shiftAgree_twoBox [Arrows.RootKeepLaws F Root] (hF : ModalSys.Four = true)
    {Γ : Ctx} {w : F.W}
    (ρ : ShEnv F Root Γ w) (j : ℕ) :
    ShEnv.ShiftAgree (Ctx.shifts_boxIn_boxIn hF Γ)
      ((ρ.boxPush j).mapLeaves (Arrows.Leaf.shift hF j)) ((ρ.boxPush j).boxPush (j + 1))
      (j + 2) := by
  refine ShEnv.ShiftAgree.of_raw ?_
  intro x T _ hx
  match x with
  | .step u .box =>
      obtain ⟨hk, hu⟩ := Ctx.boxIn_box hx
      rw [ShEnv.ref_congr _ _ (VarSymb.shift_level_zero (s := .box) rfl) _
        (Ctx.ref_boxIn_of hk (Ctx.ref_keep_of hF hu)),
        ShEnv.ref_nonproj _ _ (by decide : ¬ Step.box.isStruct = true)]
      change (ρ.ref j u hu).inner.map (Arrows.Leaf.shift hF j) =
        ((ρ.boxPush j).ref (j + 1) (.step u .keep) (Ctx.ref_keep_of hF hu)).inner
      rw [ShEnv.ref_nonproj _ _ (by decide : ¬ Step.keep.isStruct = true)]
      rfl
  | .step u .keep =>
      obtain ⟨_, hu, hk⟩ := Ctx.boxIn_keep hx
      cases T with
      | VTypeDia A =>
          -- ⭐A kept possibility kept again: `shift_dk`, by the root action's composition law.
          rw [ShEnv.ref_congr _ _ (VarSymb.shift_level_zero (s := .keep) rfl) _
            (Ctx.ref_keep_of' hF (Ctx.ref_keep_of' hF hu hk) hk),
            ShEnv.ref_nonproj _ _ (by decide : ¬ Step.keep.isStruct = true)]
          change Shp.map (Arrows.Leaf.shift hF j)
              (Shp.dia (Arrows.Leaf.dk hF j (ρ.ref j u hu).label)
                ((ρ.ref j u hu).body.map (Arrows.Leaf.dkB hF j))) =
            (GFunc.shp (GFunc.keep (σ := σ) hF hk) (j + 1)
              ((ρ.boxPush j).ref (j + 1) (.step u .keep) (Ctx.ref_keep_of' hF hu hk))).inner
          rw [ShEnv.ref_nonproj _ _ (by decide : ¬ Step.keep.isStruct = true)]
          change _ = Shp.dia (Arrows.Leaf.dk hF (j + 1) (Arrows.Leaf.dk hF j (ρ.ref j u hu).label))
            (((ρ.ref j u hu).body.map (Arrows.Leaf.dkB hF j)).map (Arrows.Leaf.dkB hF (j + 1)))
          simp only [Shp.map, Shp.map_map]
          rw [Arrows.Leaf.shift_dk hF j]
          exact congrArg _ (Shp.map_congr (fun ℓ => Arrows.Leaf.shift_dkB hF j ℓ) _)
      | VTypeBox A =>
      rw [ShEnv.ref_congr _ _ (VarSymb.shift_level_zero (s := .keep) rfl) _
        (Ctx.ref_keep_of hF (Ctx.ref_keep_of hF hu)),
        ShEnv.ref_nonproj _ _ (by decide : ¬ Step.keep.isStruct = true)]
      change Shp.map (Arrows.Leaf.shift hF j)
          (Shp.box ((ρ.ref j u hu).inner.map (Arrows.Leaf.shift hF j))) =
        (GFunc.shp (GFunc.dup (σ := σ) hF) (j + 1)
          ((ρ.boxPush j).ref (j + 1) (.step u .keep) (Ctx.ref_keep_of hF hu))).inner
      rw [ShEnv.ref_nonproj _ _ (by decide : ¬ Step.keep.isStruct = true)]
      change Shp.box (((ρ.ref j u hu).inner.map (Arrows.Leaf.shift hF j)).map
          (Arrows.Leaf.shift hF j)) =
        Shp.box (((ρ.ref j u hu).inner.map (Arrows.Leaf.shift hF j)).map
          (Arrows.Leaf.shift hF (j + 1)))
      rw [Shp.map_map, Shp.map_map]
      exact congrArg Shp.box
        (Shp.map_congr (fun ℓ => (Arrows.Leaf.shift_shift_self hF j ℓ).symm) _)
      | _ => cases hk
  | .root _ => cases hx
  | .step _ .fst => cases hx
  | .step _ .snd => cases hx
  | .step _ .dia => cases hx
  | .step _ .here => cases hx

/-- ⭐A term read in the `□` view and collapsed to the current level has the view's shape,
    collapsed at the current level. -/
theorem termShp_collapse_self [Arrows.RootKeepLaws F Root] (hT : ModalSys.T = true)
    {Γ : Ctx} {w : F.W} (ρ : ShEnv F Root Γ w) (j : ℕ) {lw : List Bool}
    (hj : lw.length = j) (hwf : ModalSys.Four = true → ρ.WF lw)
    {A : VarType} {a : Ann A} (t : Term σ Γ.boxIn A a) :
    termShp ρ j (Term.collapse (Ctx.collapses_boxIn_self hT Γ) t) =
      (termShp (ρ.boxPush j) (j + 1) t).map (Arrows.Leaf.collapse hT j) := by
  rw [termShp_collapse (ShEnv.collapseAgree_self hT ρ j)]
  exact termShp_mapCollapse hT j (ρ.boxPush j) 0 (lw := lw) (q := []) hj rfl
    (fun hF => ShEnv.wf_boxPush' (hwf hF) hj) t

/-- ⭐A term of the `□` view, shifted into the `□□` view, has the view's shape shifted at its
    level. -/
theorem termShp_shift_twoBox [Arrows.RootKeepLaws F Root] (hF : ModalSys.Four = true)
    {Γ : Ctx} {w : F.W}
    (ρ : ShEnv F Root Γ w) (j : ℕ) {A : VarType} {a : Ann A} (t : Term σ Γ.boxIn A a) :
    termShp ((ρ.boxPush j).boxPush (j + 1)) (j + 2)
        (Term.shift (Ctx.shifts_boxIn_boxIn hF Γ) t) =
      (termShp (ρ.boxPush j) (j + 1) t).map (Arrows.Leaf.shift hF j) := by
  rw [termShp_shift (ShEnv.shiftAgree_twoBox hF ρ j)]
  exact termShp_mapShift hF j (ρ.boxPush j) 0 t

/-- ⭐Under 4 without shapes, the `◇_y` view kept inside at its level agrees, across the shift,
    with the `◇_{y.keep}` view of the `□` view: `y`'s content is kept inside by definition of
    `GFunc.shp dkeep`, and the `□` part is shifted (`ShEnv.shiftAgree_twoBox`), which on a
    well-formed leaf under a `□` is what keeping inside does (`shWF_dkB_eq_shift`). -/
theorem ShEnv.shiftAgree_diaKeep [Arrows.RootKeepLaws F Root] (hF : ModalSys.Four = true)
 {Γ : Ctx} {w : F.W} {lw : List Bool}
    (ρ : ShEnv F Root Γ w) (hρ : ρ.WF lw) {y : VarSymb} {Y : VarType}
    (hy : Γ.ref y = some (.VTypeDia Y)) (hyk : Γ.boxIn.ref (.step y .keep) = some (.VTypeDia Y)) :
    ShEnv.ShiftAgree (Ctx.shifts_diaIn_keep hF Γ y)
      ((ρ.diaPush lw.length y hy).mapLeaves (Arrows.Leaf.dkB hF lw.length))
      ((ρ.boxPush lw.length).diaPush (lw.length + 1) (.step y .keep) hyk) (lw.length + 2) := by
  refine ShEnv.ShiftAgree.of_raw ?_
  intro x T hlp hx
  match x with
  | .step u .dia =>
      obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hx
      have hXT := Ctx.diaIn_step_dia hy hx
      subst hXT
      rw [ShEnv.ref_congr _ _ (VarSymb.shift_level_zero (s := .dia) rfl) _
          (Ctx.ref_diaIn_of hyk (Ctx.diaIn_dia hx).1),
        ShEnv.ref_nonproj _ _ (by decide : ¬ Step.dia.isStruct = true)]
      rfl
  | .step u .at =>
      obtain ⟨hk, rfl, -⟩ := Ctx.diaIn_at hx
      have hXT := Ctx.diaIn_step_at hy hx
      subst hXT
      have hc := Ctx.ref_diaIn_content hyk
      rw [VarSymb.content_keepOpt hk] at hc
      rw [ShEnv.ref_congr _ _ (show (VarSymb.step (.step y .keep) .at).shift 0 =
          .step (.step (.step y .keep) .keep) .at by
            rw [VarSymb.shift_proj rfl, VarSymb.shift_level_zero rfl]) _ hc,
        ShEnv.ref_nonproj _ _ (by decide : ¬ Step.at.isStruct = true)]
      rfl
  | .step u .box =>
      have hx' : Γ.boxIn (.step u .box) = some T := hx
      have h2 := ShEnv.shiftAgree_twoBox hF ρ lw.length (.step u .box) T
        ((Ctx.ref_nonproj _ hlp).trans hx')
      rw [ShEnv.ref_nonproj _ _ (by decide : ¬ Step.box.isStruct = true)] at h2
      exact (shWF_dkB_eq_shift hF lw _ (ShEnv.wf_boxPush hρ _ T hx')).trans h2
  | .step u .keep =>
      have hx' : Γ.boxIn (.step u .keep) = some T := hx
      have h2 := ShEnv.shiftAgree_twoBox hF ρ lw.length (.step u .keep) T
        ((Ctx.ref_nonproj _ hlp).trans hx')
      rw [ShEnv.ref_nonproj _ _ (by decide : ¬ Step.keep.isStruct = true)] at h2
      exact (shWF_dkB_eq_shift hF lw _ (ShEnv.wf_boxPush hρ _ T hx')).trans h2
  | .root _ => cases hx
  | .step _ .fst => cases hx
  | .step _ .snd => cases hx
  | .step _ .here => cases hx

/-- ⭐A term of the `◇_y` view, shifted into the `◇_{y.keep}` view of the `□` view, has the view's
    shape kept inside at its level. -/
theorem termShp_shift_diaKeep [Arrows.RootKeepLaws F Root] (hF : ModalSys.Four = true)
 {Γ : Ctx} {w : F.W} {lw : List Bool}
    (ρ : ShEnv F Root Γ w) (hρ : ρ.WF lw) {y : VarSymb} {Y : VarType}
    (hy : Γ.ref y = some (.VTypeDia Y)) (hyk : Γ.boxIn.ref (.step y .keep) = some (.VTypeDia Y))
    {A : VarType} {a : Ann A} (t : Term σ (Γ.diaIn y) A a) :
    termShp ((ρ.boxPush lw.length).diaPush (lw.length + 1) (.step y .keep) hyk) (lw.length + 2)
        (Term.shift (Ctx.shifts_diaIn_keep hF Γ y) t) =
      (termShp (ρ.diaPush lw.length y hy) (lw.length + 1) t).map
        (Arrows.Leaf.dkB hF lw.length) := by
  rw [termShp_shift (ShEnv.shiftAgree_diaKeep hF ρ hρ hy hyk)]
  exact termShp_mapDkB hF lw.length (ρ.diaPush lw.length y hy) 0 (q := []) rfl rfl
    (ShEnv.wf_diaPush hρ hy) t

/-! ## Shapes under substitution -/

/-- The shape of a substitution entry. -/
def entryShp {Δ : Ctx} {w : F.W} (ρ : ShEnv F Root Δ w) (j : ℕ) :
    (e : SubE σ Δ) → {T : VarType} → e.OkRef T → Shape F Root w T
  | .ren v, _, h => ρ.ref j v h
  | .tm s, _, h => h ▸ termShp ρ j s
  | .hide, _, h => False.elim h

/-- The shape environment a substitution induces on its source. -/
def substShEnv {Γ Δ : Ctx} {w : F.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hnp : Γ.NoProjLast) (ρ : ShEnv F Root Δ w) (j : ℕ)
    : ShEnv F Root Γ w :=
  fun v T hv => entryShp ρ j (θ v) (hθ v T (hnp v T hv) hv)

theorem entryShp_congr {Δ : Ctx} {w : F.W} (ρ : ShEnv F Root Δ w) (j : ℕ)
    {e e' : SubE σ Δ}
    {T : VarType} (he : e = e') (h : e.OkRef T) (h' : e'.OkRef T) :
    entryShp ρ j e h = entryShp ρ j e' h' := by
  subst he
  rfl

theorem entryShp_proj [Arrows.RootKeepLaws F Root] {Δ : Ctx} {w : F.W}
    (ρ : ShEnv F Root Δ w) (j : ℕ) {lw : List Bool}
    (hj : lw.length = j) (hwf : ModalSys.Four = true → ρ.WF lw) :
    ∀ {e : SubE σ Δ} {U T : VarType} {s : Step} (he : e.OkRef U) (hs : s.isStruct = true)
      (hst : U.step s = some T),
      entryShp ρ j (e.proj s) (SubE.okRef_proj he hs hst) =
        GFunc.shp (GFunc.proj (σ := σ) hs hst) j (entryShp ρ j e he)
  | .ren v, U, T, s, he, hs, hst => by
      change ρ.ref j (.step v s) (SubE.okRef_proj he hs hst) = _
      rw [ShEnv.ref_proj ρ j hs he]
      rfl
  | .hide, _, _, _, he, _, _ => False.elim he
  | .tm (T := U') s₀, U, T, s, he, hs, hst => by
      have hU : U' = U := he
      subst hU
      cases s with
      | fst =>
          cases s₀ <;> (try cases hst)
          rfl
      | snd =>
          cases s₀ <;> (try cases hst)
          rfl
      | box => cases hs
      | dia => cases hs
      | keep => cases hs
      | up _ _ => cases hs
      | «at» => cases hs
      | here =>
          cases s₀ with
          | boxtm t =>
              obtain ⟨hT, hAT⟩ := VarType.step_here hst
              subst hAT
              rw [entryShp_congr ρ j (SubE.proj_boxtm_here t hT) _ rfl]
              change termShp ρ j (Term.collapse _ t) =
                (termShp (ρ.boxPush j) (j + 1) t).map (Arrows.Leaf.collapse hT j)
              exact termShp_collapse_self hT ρ j hj hwf t
          | _ => cases hst

/-- The substituted shape environment at any reachable address is that address's entry. -/
theorem substShEnv_ref [Arrows.RootKeepLaws F Root] {Γ Δ : Ctx} {w : F.W} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hnp : Γ.NoProjLast) (ρ : ShEnv F Root Δ w) (j : ℕ) {lw : List Bool}
    (hj : lw.length = j) (hwf : ModalSys.Four = true → ρ.WF lw) :
    ∀ (v : VarSymb) {T : VarType} (hv : Γ.ref v = some T),
      (substShEnv θ hθ hnp ρ j).ref j v hv = entryShp ρ j (θ.at v) (Subst.okRef_at hθ hv)
  | .root _, _, _ => rfl
  | .step v s, T, hv => by
      by_cases hs : s.isStruct = true
      · obtain ⟨U, hU⟩ : ∃ U, Γ.ref v = some U := by
          rw [Ctx.ref_step_proj Γ v hs] at hv
          cases hU : Γ.ref v with
          | none => rw [hU] at hv; cases hv
          | some U => exact ⟨U, rfl⟩
        rw [ShEnv.ref_proj _ j hs hU hv, substShEnv_ref θ hθ hnp ρ j hj hwf v hU]
        have hat : θ.at (.step v s) = (θ.at v).proj s := by
          change (if s.isStruct then _ else _) = _
          rw [if_pos hs]
        have hst : U.step s = some T := by
          rw [Ctx.ref_step_proj Γ v hs, hU] at hv
          exact hv
        rw [entryShp_congr ρ j hat _ (SubE.okRef_proj (Subst.okRef_at hθ hU) hs hst),
          entryShp_proj ρ j hj hwf]
      · rw [ShEnv.ref_nonproj _ j hs hv]
        exact entryShp_congr ρ j (Subst.at_nonproj θ (v := .step v s)
          (show (VarSymb.step v s).lastProj = false from Bool.eq_false_iff.mpr hs)).symm _ _

theorem entryShp_mono {Δ Δ' : Ctx} {h : Δ.Le Δ'} {w : F.W} {ρ : ShEnv F Root Δ w}
    {ρ' : ShEnv F Root Δ' w} (hag : ShEnv.Agree h ρ ρ') (j : ℕ) :
    ∀ (e : SubE σ Δ) {T : VarType} (he : e.OkRef T),
      entryShp ρ' j (e.mono h) (SubE.okRef_mono h he) = entryShp ρ j e he
  | .ren v, _, he => (ShEnv.ref_agree hag j v he).symm
  | .tm s, _, he => by
      cases he
      exact termShp_mono hag j s
  | .hide, _, he => False.elim he

theorem entryShp_unbox {Δ : Ctx} {w : F.W} (ρ : ShEnv F Root Δ w) (j : ℕ)
    (hk : ModalSys.keepOnly = false) :
    ∀ {e : SubE σ Δ} {A : VarType} (he : e.OkRef (.VTypeBox A)),
      entryShp (ρ.boxPush j) (j + 1) e.unbox (SubE.okRef_unbox he) = (entryShp ρ j e he).inner
  | .ren u, _, he => by
      change (ρ.boxPush j).ref (j + 1) u.inner _ = (ρ.ref j u he).inner
      rw [ShEnv.ref_congr _ _ (VarSymb.inner_box hk) _ (Ctx.ref_boxIn_of hk he),
        ShEnv.ref_nonproj _ _ (by decide : ¬ Step.box.isStruct = true)]
      rfl
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s with
      | boxtm t => rfl
  | .hide, _, he => False.elim he

theorem entryShp_keepE [Arrows.RootKeepLaws F Root] {Δ : Ctx} {w : F.W}
    (ρ : ShEnv F Root Δ w) (j : ℕ) (hF : ModalSys.Four = true) :
    ∀ {e : SubE σ Δ} {A : VarType} (he : e.OkRef (.VTypeBox A)),
      entryShp (ρ.boxPush j) (j + 1) e.keepE (SubE.okRef_keepE hF he) =
        (GFunc.shp (GFunc.dup (σ := σ) hF) j (entryShp ρ j e he)).inner
  | .ren u, _, he => by
      change (ρ.boxPush j).ref (j + 1) (.step u .keep) (SubE.okRef_keepE hF he) = _
      rw [ShEnv.ref_nonproj _ _ (by decide : ¬ Step.keep.isStruct = true)]
      rfl
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s with
      | boxtm t =>
          rw [entryShp_congr _ _ (SubE.keepE_tm t hF) _ rfl]
          change Shp.box (termShp ((ρ.boxPush j).boxPush (j + 1)) (j + 2)
              (Term.shift (Ctx.shifts_boxIn_boxIn hF Δ) t)) =
            Shp.box ((termShp (ρ.boxPush j) (j + 1) t).map (Arrows.Leaf.shift hF j))
          rw [termShp_shift_twoBox hF ρ j t]
  | .hide, _, he => False.elim he

/-- ⭐**Keeping a possible entry keeps its shape**: the kept entry's shape is the entry's kept by
    `GFunc.shp dkeep` — its label by the root action, its inside by `dkB`
    (`termShp_shift_diaKeep`). -/
theorem entryShp_keepE_dia [Arrows.RootKeepLaws F Root] {Δ : Ctx} {w : F.W} {lw : List Bool}
    (ρ : ShEnv F Root Δ w) (hρ : ρ.WF lw) (hF : ModalSys.Four = true)
 :
    ∀ {e : SubE σ Δ} {X : VarType} (he : e.OkRef (.VTypeDia X)),
      entryShp (ρ.boxPush lw.length) (lw.length + 1) e.keepE
          (SubE.okRef_keepE' hF VarType.keepable_dia he) =
        (GFunc.shp (GFunc.dkeep (σ := σ) hF) lw.length (entryShp ρ lw.length e he)).inner
  | .ren u, _, he => by
      change (ρ.boxPush lw.length).ref (lw.length + 1) (.step u .keep)
        (SubE.okRef_keepE' hF VarType.keepable_dia he) = _
      rw [ShEnv.ref_nonproj _ _ (by decide : ¬ Step.keep.isStruct = true)]
      rfl
  | .tm (T := U) s, X, he => by
      have hU : U = .VTypeDia X := he
      subst hU
      cases s with
      | diatm y hy t =>
          obtain ⟨Y, hr⟩ := id hy
          have hyk : Δ.boxIn.ref (.step y .keep) = some (.VTypeDia Y) :=
            Ctx.ref_keep_of' hF hr VarType.keepable_dia
          rw [entryShp_congr _ _ (SubE.keepE_dia y hy t hF) _ rfl]
          change termShp (ρ.boxPush lw.length) (lw.length + 1)
              (Term.diatm (.step y .keep) _ (Term.shift (Ctx.shifts_diaIn_keep hF Δ y) t)) =
            (GFunc.shp (GFunc.dkeep (σ := σ) hF) lw.length
              (termShp ρ lw.length (Term.diatm y hy t))).inner
          rw [termShp_diatm _ _ hyk, termShp_diatm _ _ hr,
            termShp_shift_diaKeep hF ρ hρ hr hyk t,
            ShEnv.ref_nonproj _ _ (by decide : ¬ Step.keep.isStruct = true)]
          rfl
  | .hide, _, he => False.elim he

theorem substShEnv_box [Arrows.RootKeepLaws F Root] {Γ Δ : Ctx} {w : F.W} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hnp : Γ.NoProjLast) (ρ : ShEnv F Root Δ w) (j : ℕ) {lw : List Bool}
    (hj : lw.length = j) (hwf : ModalSys.Four = true → ρ.WF lw) :
    substShEnv θ.box (Subst.ok_box hθ) (Ctx.noProjLast_boxIn Γ) (ρ.boxPush j) (j + 1) =
      (substShEnv θ hθ hnp ρ j).boxPush j := by
  funext v T hv
  match v with
  | .step u .box =>
      obtain ⟨hk, hu⟩ := Ctx.boxIn_box hv
      change entryShp (ρ.boxPush j) (j + 1) ((θ.at u).unbox) _ =
        ((substShEnv θ hθ hnp ρ j).ref j u (Ctx.boxIn_step_box hv)).inner
      rw [substShEnv_ref θ hθ hnp ρ j hj hwf,
        entryShp_unbox ρ j hk (Subst.okRef_at hθ (Ctx.boxIn_step_box hv))]
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep hv
      cases T with
      | VTypeBox A =>
          change entryShp (ρ.boxPush j) (j + 1) ((θ.at u).keepE) _ =
            (GFunc.shp (GFunc.dup (σ := σ) hF) j ((substShEnv θ hθ hnp ρ j).ref j u hu)).inner
          rw [substShEnv_ref θ hθ hnp ρ j hj hwf, entryShp_keepE ρ j hF (Subst.okRef_at hθ hu)]
      | VTypeDia A =>
          subst hj
          change entryShp (ρ.boxPush lw.length) (lw.length + 1) ((θ.at u).keepE) _ =
            (GFunc.shp (GFunc.dkeep (σ := σ) hF) lw.length
              ((substShEnv θ hθ hnp ρ lw.length).ref lw.length u hu)).inner
          rw [substShEnv_ref θ hθ hnp ρ lw.length rfl hwf,
            entryShp_keepE_dia ρ (hwf hF) hF (Subst.okRef_at hθ hu)]
      | _ => cases hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem ShEnv.box_dia_agree {Δ : Ctx} {w : F.W} (ρ : ShEnv F Root Δ w) (j : ℕ)
    {x : VarSymb}
    {X : VarType} (hr : Δ.ref x = some (.VTypeDia X)) :
    ShEnv.Agree (Ctx.le_boxIn_diaIn Δ x) (ρ.boxPush j) (ρ.diaPush j x hr) := by
  intro v T hv
  match v with
  | .step _ .box => rfl
  | .step _ .keep => rfl
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

/-- A possible entry has the label of the new witness. -/
theorem entryShp_dia_label {Δ : Ctx} {w : F.W} (ρ : ShEnv F Root Δ w) (j : ℕ)
    {ιx : VarSymb}
    {X Y : VarType} :
    ∀ {e : SubE σ Δ} (he : e.OkRef (.VTypeDia X)) (_hw : e.idxAlong [] = ιx)
      (hr₁ : Δ.ref ιx = some (.VTypeDia Y)),
      (entryShp ρ j e he).label = (ρ.ref j ιx hr₁).label
  | .ren v, he, hw, hr₁ => by
      have hv : v = ιx := hw
      subst hv
      have hXY : X = Y := by
        rw [he] at hr₁
        cases hr₁
        rfl
      subst hXY
      rfl
  | .tm (.diatm y hy u), he, hw, hr₁ => by
      have hy' : y = ιx := hw
      subst hy'
      cases he
      change (termShp ρ j (Term.diatm y hy u)).label = _
      rw [termShp_diatm ρ j hr₁]
      rfl
  | .tm (.var _ _), he, _, _ => nomatch he
  | .tm (.func _), he, _, _ => nomatch he
  | .tm .unit, he, _, _ => nomatch he
  | .tm (.pair _ _), he, _, _ => nomatch he
  | .tm (.boxtm _), he, _, _ => nomatch he
  | .hide, he, _, _ => False.elim he

/-- A possible entry's content shape is its body's. -/
theorem entryShp_dia_body {Δ : Ctx} {w : F.W} (ρ : ShEnv F Root Δ w) (j : ℕ)
    {ιx : VarSymb}
    {X Y : VarType} (hk : ModalSys.keepOpt = false) :
    ∀ {e : SubE σ Δ} (he : e.OkRef (.VTypeDia X)) (hw : e.idxAlong [] = ιx)
      (hr₁ : Δ.ref ιx = some (.VTypeDia Y)),
      entryShp (ρ.diaPush j ιx hr₁) (j + 1) (e.diaBody ιx) (SubE.okRef_diaBody hk he hw) =
        (entryShp ρ j e he).body
  | .ren v, he, hw, hr₁ => by
      have hv : v = ιx := hw
      subst hv
      have hXY : X = Y := by
        rw [he] at hr₁
        cases hr₁
        rfl
      subst hXY
      rfl
  | .tm (.diatm y hy u), he, hw, hr₁ => by
      have hy' : y = ιx := hw
      subst hy'
      cases he
      rw [entryShp_congr _ _ (SubE.diaBody_diatm y hy u) _ rfl]
      change termShp (ρ.diaPush j y hr₁) (j + 1) u = (termShp ρ j (Term.diatm y hy u)).body
      rw [termShp_diatm ρ j hr₁]
      rfl
  | .tm (.var _ _), he, _, _ => nomatch he
  | .tm (.func _), he, _, _ => nomatch he
  | .tm .unit, he, _, _ => nomatch he
  | .tm (.pair _ _), he, _, _ => nomatch he
  | .tm (.boxtm _), he, _, _ => nomatch he
  | .hide, he, _, _ => False.elim he

theorem substShEnv_dia [Arrows.RootKeepLaws F Root] {Γ Δ : Ctx} {ι : VarSymb → VarSymb}
    {w : F.W} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hnp : Γ.NoProjLast) (ρ : ShEnv F Root Δ w) (j : ℕ) {lw : List Bool}
    (hj : lw.length = j) (hwf : ModalSys.Four = true → ρ.WF lw)
    {x : VarSymb}
    {X Y : VarType} (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hr : Γ.ref x = some (.VTypeDia X))
    (hr₁ : Δ.ref (ι x) = some (.VTypeDia Y)) (hw : (θ.at x).idxAlong [] = ι x)
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    substShEnv (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Ctx.noProjLast_diaIn Γ x)
        (ρ.diaPush j (ι x) hr₁) (j + 1) =
      (substShEnv θ hθ hnp ρ j).diaPush j x hr := by
  funext v T hv
  match v with
  | .step u .at =>
      have := (Ctx.diaIn_at hv).1
      rw [hk] at this
      cases this
  | .step u .dia =>
      obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hv
      have hXT := Ctx.diaIn_step_dia hr hv
      subst hXT
      change entryShp (ρ.diaPush j (ι u) hr₁) (j + 1)
        (if u = u then (θ.at u).diaBody (ι u) else .hide) _ = _
      rw [entryShp_congr _ _ (if_pos rfl) _ (SubE.okRef_diaBody hk (Subst.okRef_at hθ hr) hw),
        entryShp_dia_body ρ j hk (Subst.okRef_at hθ hr) hw hr₁]
      simp only [ShEnv.diaPush]
      rw [substShEnv_ref θ hθ hnp ρ j hj hwf u hr]
  | .step u .box =>
      obtain ⟨hk, hu⟩ := Ctx.boxIn_box (Γ := Γ) hv
      change entryShp (ρ.diaPush j (ι x) hr₁) (j + 1) (((θ.at u).unbox).mono _) _ =
        ((substShEnv θ hθ hnp ρ j).ref j u (Ctx.boxIn_step_box hv)).inner
      rw [entryShp_mono (ShEnv.box_dia_agree ρ j hr₁) _ _
          (SubE.okRef_unbox (Subst.okRef_at hθ (Ctx.boxIn_step_box hv))),
        entryShp_unbox ρ j hk, substShEnv_ref θ hθ hnp ρ j hj hwf]
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep (Γ := Γ) hv
      cases T with
      | VTypeBox A =>
          change entryShp (ρ.diaPush j (ι x) hr₁) (j + 1) (((θ.at u).keepE).mono _) _ =
            (GFunc.shp (GFunc.dup (σ := σ) hF) j ((substShEnv θ hθ hnp ρ j).ref j u hu)).inner
          rw [entryShp_mono (ShEnv.box_dia_agree ρ j hr₁) _ _
              (SubE.okRef_keepE hF (Subst.okRef_at hθ hu)),
            entryShp_keepE ρ j hF, substShEnv_ref θ hθ hnp ρ j hj hwf]
      | VTypeDia A =>
          subst hj
          change entryShp (ρ.diaPush lw.length (ι x) hr₁) (lw.length + 1)
              (((θ.at u).keepE).mono _) _ =
            (GFunc.shp (GFunc.dkeep (σ := σ) hF) lw.length
              ((substShEnv θ hθ hnp ρ lw.length).ref lw.length u hu)).inner
          rw [entryShp_mono (ShEnv.box_dia_agree ρ lw.length hr₁) _ _
              (SubE.okRef_keepE' hF hk (Subst.okRef_at hθ hu)),
            entryShp_keepE_dia ρ (hwf hF) hF, substShEnv_ref θ hθ hnp ρ lw.length rfl hwf]
      | _ => cases hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

/-- ⭐**Substitution lemma for shapes**, in an environment well-formed under 4 (a model's always
    is, `envShape_wf`). -/
theorem termShp_subst [Arrows.RootKeepLaws F Root] {ι : VarSymb → VarSymb}
    (hk : ModalSys.keepOpt = false) :
    ∀ {Γ Δ : Ctx} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
      (hnp : Γ.NoProjLast) {w : F.W} (ρ : ShEnv F Root Δ w) (j : ℕ) {lw : List Bool}
      (_hj : lw.length = j) (_hwf : ModalSys.Four = true → ρ.WF lw)
      {T : VarType} {a : Ann T} (t : Term σ Γ T a),
      termShp ρ j (Term.subst ι θ hθ hc t) = termShp (substShEnv θ hθ hnp ρ j) j t
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .var _ _ => shp_var_eq _ _
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .func _ => shp_var_eq _ _
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .unit => rfl
  | _, _, θ, hθ, hc, hnp, _, ρ, j, _, hj, hwf, _, _, .pair s t => by
      change Shp.prod (termShp ρ j (Term.subst ι θ hθ hc s))
          (termShp ρ j (Term.subst ι θ hθ hc t)) = _
      rw [termShp_subst hk θ hθ hc hnp ρ j hj hwf s, termShp_subst hk θ hθ hc hnp ρ j hj hwf t]
      rfl
  | Γ, _, θ, hθ, hc, hnp, _, ρ, j, lw, hj, hwf, _, _, .boxtm t => by
      change Shp.box (termShp (ρ.boxPush j) (j + 1)
          (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) t)) = _
      rw [termShp_subst hk θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc)
          (Ctx.noProjLast_boxIn Γ) (ρ.boxPush j) (j + 1) (lw := lw ++ [true]) (by simp [hj])
          (fun hF => by subst hj; exact ShEnv.wf_boxPush (hwf hF)) t,
        substShEnv_box θ hθ hnp ρ j hj hwf]
      rfl
  | Γ, _, θ, hθ, hc, hnp, _, ρ, j, lw, hj, hwf, _, _, .diatm x hx t => by
      have hx' := hx
      obtain ⟨X, hr⟩ := hx'
      have hw : (θ.at x).idxAlong [] = ι x := hc x _ hr [] (by up_free)
      obtain ⟨Y, hr₁⟩ := SubE.ref_witness (Subst.okRef_at hθ hr) hw
      change termShp ρ j (Term.diatm (ι x) _ (Term.subst ι (θ.dia x (ι x))
        (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) t)) = _
      rw [termShp_diatm ρ j hr₁, termShp_diatm _ j hr,
        termShp_subst hk (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
          (Ctx.noProjLast_diaIn Γ x) (ρ.diaPush j (ι x) hr₁) (j + 1) (lw := lw ++ [false])
          (by simp [hj]) (fun hF => by subst hj; exact ShEnv.wf_diaPush (hwf hF) hr₁) t,
        substShEnv_dia θ hθ hnp ρ j hj hwf hx hr hr₁ hw hk, substShEnv_ref θ hθ hnp ρ j hj hwf x hr,
        entryShp_dia_label ρ j (Subst.okRef_at hθ hr) hw hr₁]

end Model

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-! ## Entry values and the substituted environment -/

/-- The value of a substitution entry. -/
def entryVal {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) :
    (e : SubE σ Δ) → {T : VarType} → e.OkRef T → M.frame.Dom T w
  | .ren v, _, h => env.ref v h
  | .tm s, _, h => h ▸ interp env s
  | .hide, _, h => False.elim h

/-- A body read in the view of the witness `z`: present where `z` is, the body's value there. -/
def witPart {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) (z : VarSymb) {Z : VarType}
    (hz : Δ.wit z = some Z) {A : VarType} {a : Ann A} (b : Term σ (Δ.optIn z) A a) :
    Part (M.frame.Dom A w) :=
  ⟨(env.wit z Z hz).Dom, fun hd => interp (env.optPush z hz hd) b⟩

/-- ⭐The value of a witness entry: a witness's own value, or a body read through it. -/
def witVal {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) :
    (e : WitE σ Δ) → {X : VarType} → e.OkW X → Part (M.frame.Dom X w)
  | .ren z, X, h => env.wit z X h
  | .tm z (A := A) b, X, h =>
      (h.2 : A = X) ▸ (if hz : (Δ.wit z).isSome then
        witPart env z (Option.some_get hz).symm b else Part.none)
  | .absent, _, _ => Part.none
  | .val (A := A) t, X, h => (h : A = X) ▸ Part.some (interp env t)
  | .hide, _, h => False.elim h

theorem witVal_tm {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) {z : VarSymb} {Z : VarType}
    (hz : Δ.wit z = some Z) {A : VarType} {a : Ann A} (b : Term σ (Δ.optIn z) A a)
    (h : (WitE.tm z b).OkW A) : witVal env (.tm z b) h = witPart env z hz b := by
  have hs : (Δ.wit z).isSome = true := by rw [hz]; rfl
  change (if hz' : (Δ.wit z).isSome then witPart env z (Option.some_get hz').symm b
    else Part.none) = _
  rw [dif_pos hs]
  have hZ : (Δ.wit z).get hs = Z := Option.some.inj ((Option.some_get hs).trans hz)
  subst hZ
  rfl

open Classical in
/-- A witness entry's value where it fits (`witVal`), and absent elsewhere. -/
noncomputable def substWit {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) (e : WitE σ Δ)
    (X : VarType) : Part (M.frame.Dom X w) :=
  if h : e.OkW X then witVal env e h else Part.none

theorem substWit_of {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) {e : WitE σ Δ} {X : VarType}
    (h : e.OkW X) : substWit env e X = witVal env e h :=
  dif_pos h

/-- The objects a substitution induces on its source. -/
def substVal {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) : ∀ v T, Γ v = some T → M.frame.Dom T w :=
  fun v T hv => entryVal env (θ v) (hθ v T (hnp v T hv) hv)

/-- The witnesses a substitution induces on its source: the witness entries' values, an opened
    one read off its content (so that they respect the opened witnesses; under coherence the two
    agree, `substEnv_wit`). -/
noncomputable def substWitF {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (env : M.Env Δ w) : ∀ y X, Γ.wit y = some X → Part (M.frame.Dom X w) :=
  fun y X _ =>
    if hv : Γ (.step y .dia) = some X then
      Part.some (entryVal env (θ (.step y .dia)) (hθ _ X rfl hv))
    else substWit env (θ.wit y) X

theorem substWitF_opened {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) :
    ∀ z Z (hz : Γ.wit z = some Z) (hv : Γ (.step z .dia) = some Z),
      ∃ hd : (substWitF θ hθ env z Z hz).Dom,
        substVal θ hθ hnp env (.step z .dia) Z hv = (substWitF θ hθ env z Z hz).get hd := by
  intro z Z _ hv
  unfold substWitF
  split
  · exact ⟨trivial, rfl⟩
  · contradiction

/-- ⭐**A home level's substituted data** (docs §12.67, 3d): at the target level's home world,
    the level's objects and witnesses read in the target's home environment, and the target's
    back maps (B's readings along the way home do not depend on the context). -/
noncomputable def substData {G H' : Ctx} {w : M.frame.W} (θ : Subst σ H') (hθ : Subst.Ok G θ)
    (hnp : G.NoProjLast) (d' : M.frame.HomeData H' w) (s' : M.frame.Stack H'.home d'.w₀) :
    M.frame.HomeData G w where
  w₀ := d'.w₀
  val := substVal θ hθ hnp (d'.toEnv s')
  wit := substWitF θ hθ (d'.toEnv s')
  opened := substWitF_opened θ hθ hnp (d'.toEnv s')
  back := d'.back
  backPos := d'.backPos

open Classical in
/-- ⭐**A substitution's homes on the target's stack** (docs §12.67, 3d), above the source's home
    `G`: where the substitution's level and the target's level are both present, and the level fits
    `G` (`Ok`, no projection last; decided classically), the level's substituted data on the
    rest; otherwise absent (and so everything above). -/
noncomputable def substStackC : (G : Ctx) → {o : Option Ctx} → SubstStack σ o → {w : M.frame.W} →
    M.frame.Stack o w → M.frame.Stack (some G) w
  | ⟨_, _, _, _, _, _⟩, none, _, _, _ => Frame.Stack.absent
  | ⟨ty, wit, wd, ac, none, lk⟩, some _, st, _, s =>
      match st.top, s.view with
      | some l, some P =>
          if h : Subst.Ok ⟨ty, wit, wd, ac, none, lk⟩ (st.toSubst l) ∧
              Ctx.NoProjLast ⟨ty, wit, wd, ac, none, lk⟩ then
            Frame.Stack.push (substData (st.toSubst l) h.1 h.2 P.1 P.2) PUnit.unit
          else Frame.Stack.absent
      | _, _ => Frame.Stack.absent
  | ⟨ty, wit, wd, ac, some G₀, lk⟩, some _, st, _, s =>
      match st.top, s.view with
      | some l, some P =>
          if h : Subst.Ok ⟨ty, wit, wd, ac, some G₀, lk⟩ (st.toSubst l) ∧
              Ctx.NoProjLast ⟨ty, wit, wd, ac, some G₀, lk⟩ then
            Frame.Stack.push (substData (st.toSubst l) h.1 h.2 P.1 P.2)
              (substStackC G₀ st.rest P.2)
          else Frame.Stack.absent
      | _, _ => Frame.Stack.absent
termination_by structural G => G

/-- ⭐**A substitution's homes on the target's stack**, for the source's homes `o`. -/
noncomputable def substStack : (o : Option Ctx) → {o' : Option Ctx} → SubstStack σ o' →
    {w : M.frame.W} → M.frame.Stack o' w → M.frame.Stack o w
  | none, _, _, _, _ => PUnit.unit
  | some G, _, st, _, s => substStackC G st s

/-- The environment a substitution induces on its source: its objects and witnesses
    (`substVal`, `substWitF`), and, with `⇑` in force, its homes on the target's stack
    (`substStack`). -/
noncomputable def substEnv {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) : M.Env Γ w where
  val := substVal θ hθ hnp env
  wit := substWitF θ hθ env
  opened := substWitF_opened θ hθ hnp env
  up hU := substStack Γ.home (θ.home hU) (env.up hU)

theorem substStackC_push (G : Ctx) {H' : Ctx} (l : SubstLevel σ H') (st : SubstStack σ H'.home)
    {w : M.frame.W} (d' : M.frame.HomeData H' w) (s' : M.frame.Stack H'.home d'.w₀)
    (h : Subst.Ok G ((SubstStack.push (some l) st).toSubst l) ∧ G.NoProjLast) :
    substStackC G (SubstStack.push (some l) st) (Frame.Stack.push d' s') =
      Frame.Stack.push (substData _ h.1 h.2 d' s') (substStack G.home st s') := by
  rcases G with ⟨ty, wit, wd, ac, _ | G₀⟩ <;> rcases H' with ⟨_, _, _, _, _ | _, _⟩ <;>
    simp only [substStackC, SubstStack.top_push, Frame.Stack.view_push, dif_pos h] <;> rfl

theorem substStackC_absentL (G : Ctx) {H' : Ctx} (st : SubstStack σ (some H')) {w : M.frame.W}
    (s : M.frame.Stack (some H') w) (h : st.top = none) :
    substStackC G st s = Frame.Stack.absent := by
  rcases G with ⟨ty, wit, wd, ac, _ | G₀⟩ <;> simp only [substStackC, h]

theorem substStackC_absentR (G : Ctx) {H' : Ctx} (st : SubstStack σ (some H')) {w : M.frame.W} :
    substStackC G st (Frame.Stack.absent : M.frame.Stack (some H') w) = Frame.Stack.absent := by
  rcases G with ⟨ty, wit, wd, ac, _ | G₀⟩ <;> simp only [substStackC, Frame.Stack.view_absent] <;>
    split <;> first | rfl | simp_all

theorem substStackC_none (G : Ctx) {st : SubstStack σ none} {w : M.frame.W}
    {s : M.frame.Stack none w} : substStackC G st s = Frame.Stack.absent := by
  rcases G with ⟨ty, wit, wd, ac, _ | G₀⟩ <;> rfl

theorem substEnv_val {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) (v : VarSymb) (T : VarType) (hv : Γ v = some T) :
    (substEnv θ hθ hnp env).val v T hv = entryVal env (θ v) (hθ v T (hnp v T hv) hv) :=
  rfl

/-- A witness whose content is not in view is read off its entry. -/
theorem substEnv_wit_substWit {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (hn : Γ (.step y .dia) ≠ some X) :
    (substEnv θ hθ hnp env).wit y X hy = substWit env (θ.wit y) X :=
  dif_neg hn

/-- A witness whose content is not in view is its entry's value. -/
theorem substEnv_wit_of_not {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (hn : Γ (.step y .dia) ≠ some X) (h : (θ.wit y).OkW X) :
    (substEnv θ hθ hnp env).wit y X hy = witVal env (θ.wit y) h := by
  change dite _ _ _ = _
  rw [dif_neg hn]
  exact substWit_of env h

theorem witVal_congr {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) {e e' : WitE σ Δ}
    {X : VarType} (he : e = e') (h : e.OkW X) (h' : e'.OkW X) :
    witVal env e h = witVal env e' h' := by
  subst he
  rfl

theorem entryVal_congr {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) {e e' : SubE σ Δ}
    {T : VarType} (he : e = e') (h : e.OkRef T) (h' : e'.OkRef T) :
    entryVal env e h = entryVal env e' h' := by
  subst he
  rfl

theorem entryVal_proj {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) :
    ∀ {e : SubE σ Δ} {U T : VarType} {s : Step} (he : e.OkRef U) (hs : s.isStruct = true)
      (hst : U.step s = some T),
      entryVal env (e.proj s) (SubE.okRef_proj he hs hst) = M.stepObj hs hst (entryVal env e he)
  | .ren v, U, T, s, he, hs, hst => by
      change env.ref (.step v s) (SubE.okRef_proj he hs hst) = M.stepObj hs hst (env.ref v he)
      rw [Env.ref, dif_pos hs]
      split
      · rename_i U' hU'
        have hUU : U' = U := Option.some.inj (hU'.symm.trans he)
        subst hUU
        rfl
      · rename_i hU'
        exfalso
        rw [he] at hU'
        cases hU'
  | .hide, _, _, _, he, _, _ => False.elim he
  | .tm (T := U') s₀, U, T, s, he, hs, hst => by
      have hU : U' = U := he
      subst hU
      cases s with
      | fst =>
          cases s₀ <;> (try cases hst)
          rfl
      | snd =>
          cases s₀ <;> (try cases hst)
          rfl
      | box => cases hs
      | dia => cases hs
      | keep => cases hs
      | up _ _ => cases hs
      | «at» => cases hs
      | here =>
          cases s₀ with
          | boxtm t =>
              obtain ⟨hT, hAT⟩ := VarType.step_here hst
              subst hAT
              rw [entryVal_congr env (SubE.proj_boxtm_here t hT) _ rfl]
              change interp env (Term.collapse _ t) =
                M.necEval (interp env (Term.boxtm t)) ⟨w, ⟨M.frame.refl hT w⟩⟩
              rw [interp_collapse (Env.collapseAgree_self hT env), box_beta]
          | _ => cases hst

/-- The substituted environment's value at any reachable address is that address's entry. -/
theorem substEnv_ref {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) :
    ∀ (v : VarSymb) {T : VarType} (hv : Γ.ref v = some T),
      (substEnv θ hθ hnp env).ref v hv = entryVal env (θ.at v) (Subst.okRef_at hθ hv)
  | .root _, _, _ => rfl
  | .step v s, T, hv => by
      by_cases hs : s.isStruct = true
      · rw [Env.ref, dif_pos hs]
        split
        · rename_i U hU
          rw [substEnv_ref θ hθ hnp env v hU]
          have hat : θ.at (.step v s) = (θ.at v).proj s := by
            change (if s.isStruct then _ else _) = _
            rw [if_pos hs]
          have hst : U.step s = some T := by
            rw [Ctx.ref_step_proj Γ v hs, hU] at hv
            exact hv
          rw [entryVal_congr env hat _ (SubE.okRef_proj (Subst.okRef_at hθ hU) hs hst),
            entryVal_proj]
        · rename_i hU
          exfalso
          rw [Ctx.ref_step_proj Γ v hs, hU] at hv
          cases hv
      · rw [Env.ref, dif_neg hs]
        exact entryVal_congr env (Subst.at_nonproj θ (v := .step v s)
          (show (VarSymb.step v s).lastProj = false from Bool.eq_false_iff.mpr hs)).symm _ _

theorem interp_toVar {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) :
    ∀ (e : SubE σ Δ) (h : e.OkRef .Var), interp env (e.toVar h) = entryVal env e h
  | .ren _, _ => rfl
  | .tm (.var _ _), _ => rfl
  | .tm (.func _), _ => rfl
  | .tm .unit, h => nomatch h
  | .tm (.pair _ _), h => nomatch h
  | .tm (.boxtm _), h => nomatch h
  | .tm (.diatm _ _ _), h => nomatch h
  | .hide, h => False.elim h

theorem entryVal_mono {Δ Δ' : Ctx} {h : Δ.Le Δ'} {w : M.frame.W} {env : M.Env Δ w}
    {env' : M.Env Δ' w} (hag : Env.Agree h env env') :
    ∀ (e : SubE σ Δ) {T : VarType} (he : e.OkRef T),
      entryVal env' (e.mono h) (SubE.okRef_mono h he) = entryVal env e he
  | .ren v, _, he => (Env.ref_agree hag v he).symm
  | .tm s, _, he => by
      cases he
      exact interp_mono hag s
  | .hide, _, he => False.elim he

/-! ## The `□` view -/

theorem entryVal_unbox {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) (w' : M.frame.Acc w)
    {c : M.frame.Back w'} :
    ∀ {e : SubE σ Δ} {A : VarType} (he : e.OkRef (.VTypeBox A)),
      entryVal (env.boxPush w' c) e.unbox (SubE.okRef_unbox he) =
        M.necEval (entryVal env e he) w'
  | .ren _, _, he => Env.ref_inner env w' he _
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s with
      | boxtm t => exact (box_beta env t w' c).symm
  | .hide, _, he => False.elim he

theorem entryVal_keepE {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) (w' : M.frame.Acc w)
    (hF : ModalSys.Four = true) :
    ∀ {e : SubE σ Δ} {A : VarType} (he : e.OkRef (.VTypeBox A)),
      entryVal (env.boxPush w') e.keepE (SubE.okRef_keepE hF he) =
        M.necEval (M.ops.necDup hF (entryVal env e he)) w'
  | .ren _, _, _ => rfl
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s with
      | boxtm t =>
          rw [entryVal_congr _ (SubE.keepE_tm t hF) _ rfl]
          apply M.nec_inj
          funext s
          change M.necEval (interp (env.boxPush w')
              (Term.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF Δ) t))) s =
            M.necEval (M.necEval (M.ops.necDup hF (interp env (Term.boxtm t))) w') s
          rw [box_beta, M.necDup_eval, box_beta]
          exact interp_shift (Env.shiftAgree_twoBox hF env w' s) t
  | .hide, _, he => False.elim he

/-! ## The `◇` view -/

theorem sec_apply {A : VarType} {w : M.frame.W} {S : M.frame.PosSec A w}
    {E : Set (M.frame.Acc w)} {f : (w' : E) → M.frame.Dom A w'.1.1} (H : S = ⟨E, f⟩)
    (w₂ : S.1) (hm : w₂.1 ∈ E) : S.2 w₂ = f ⟨w₂.1, hm⟩ := by
  subst H
  rfl

theorem posSec_ext_set {A : VarType} {w : M.frame.W} {E₁ E₂ : Set (M.frame.Acc w)}
    (hE : E₁ = E₂) (f : (w' : E₁) → M.frame.Dom A w'.1.1) (g : (w' : E₂) → M.frame.Dom A w'.1.1)
    (hfg : ∀ w' : E₁, f w' = g ⟨w'.1, hE ▸ w'.2⟩) :
    (⟨E₁, f⟩ : M.frame.PosSec A w) = ⟨E₂, g⟩ := by
  subst hE
  exact congrArg (Sigma.mk _) (funext hfg)

/-- ⭐Under 4, the `◇_y` view at the end of a composite arrow agrees, across the shift, with
    the `◇_{y.keep}` view through the intermediate world: `y.dia` is the content of `y`'s
    restriction there (`Model.posKeep_full`), and the `□` part is `Env.shiftAgree_twoBox`. -/
theorem Env.shiftAgree_diaKeep (hF : ModalSys.Four = true)
    {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) {y : VarSymb} {Y : VarType}
    (hy : Γ.ref y = some (.VTypeDia Y)) (v : M.frame.Acc w) (b : M.frame.Acc v.1)
    (hb : (⟨b.1, ⟨M.frame.trans hF v.2.down b.2.down⟩⟩ : M.frame.Acc w) ∈
      (M.posEval (env.ref y hy)).1)
    (hyk : Γ.boxIn.ref (.step y .keep) = some (.VTypeDia Y))
    (hb' : b ∈ (M.posEval ((env.boxPush v).ref (.step y .keep) hyk)).1) :
    Env.ShiftAgree (Ctx.shifts_diaIn_keep hF Γ y)
      (env.diaPush y hy ⟨_, hb⟩) ((env.boxPush v).diaPush (.step y .keep) hyk ⟨b, hb'⟩) := by
  refine Env.ShiftAgree.of_raw ?_ fun hO y' X hw =>
    (Env.shiftAgree_twoBox hF env v b).wit hO y' X hw
  intro x T hlp hx
  match x with
  | .step u .dia =>
      obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hx
      have hXT := Ctx.diaIn_step_dia hy hx
      subst hXT
      rw [Env.ref_congr _ (VarSymb.shift_level_zero (s := .dia) rfl) _
          (Ctx.ref_diaIn_of hyk (Ctx.diaIn_dia hx).1),
        Env.ref, dif_neg (by decide : ¬ Step.dia.isStruct = true)]
      simp only [Env.diaPush]
      have H := congrArg Prod.fst (M.posKeep_full hF (env.ref u hy) v)
      exact (sec_apply H ⟨b, hb'⟩ hb).symm
  | .step u .at =>
      obtain ⟨hk, rfl, -⟩ := Ctx.diaIn_at hx
      have hXT := Ctx.diaIn_step_at hy hx
      subst hXT
      have hc := Ctx.ref_diaIn_content hyk
      rw [VarSymb.content_keepOpt hk] at hc
      rw [Env.ref_congr _ (show (VarSymb.step (.step y .keep) .at).shift 0 =
          .step (.step (.step y .keep) .keep) .at by
            rw [VarSymb.shift_proj rfl, VarSymb.shift_level_zero rfl]) _ hc,
        Env.ref, dif_neg (by decide : ¬ Step.at.isStruct = true)]
      simp only [Env.diaPush]
      have H := congrArg Prod.fst (M.posKeep_full hF (env.ref y hy) v)
      exact (sec_apply H ⟨b, hb'⟩ hb).symm
  | .step u .box =>
      exact Env.shiftAgree_twoBox hF env v b (.step u .box) T ((Ctx.ref_nonproj _ hlp).trans hx)
  | .step u .keep =>
      exact Env.shiftAgree_twoBox hF env v b (.step u .keep) T ((Ctx.ref_nonproj _ hlp).trans hx)
  | .root _ => cases hx
  | .step _ .fst => cases hx
  | .step _ .snd => cases hx
  | .step _ .here => cases hx

/-- ⭐**Substituting a kept possible entry** (unshaped, docs §3 4): the entry's restriction along
    the arrow — for a term `◇_y t`, the term `◇_{y.keep}(shift t)` denotes it. -/
theorem entryVal_keepE_dia {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) (w' : M.frame.Acc w)
    (hF : ModalSys.Four = true) :
    ∀ {e : SubE σ Δ} {X : VarType} (he : e.OkRef (.VTypeDia X)),
      entryVal (env.boxPush w') e.keepE
          (SubE.okRef_keepE' hF VarType.keepable_dia he) =
        M.necEval (M.ops.posKeep hF (entryVal env e he)) w'
  | .ren _, _, _ => rfl
  | .tm (T := U) s, X, he => by
      have hU : U = .VTypeDia X := he
      subst hU
      cases s with
      | diatm y hy t =>
          have hy' := hy
          obtain ⟨Y, hr⟩ := hy'
          have hyk : Δ.boxIn.ref (.step y .keep) = some (.VTypeDia Y) :=
            Ctx.ref_keep_of' hF hr VarType.keepable_dia
          rw [entryVal_congr _ (SubE.keepE_dia y hy t hF) _ rfl]
          change interp (env.boxPush w') (Term.diatm (.step y .keep) _
              (Term.shift (Ctx.shifts_diaIn_keep hF Δ y) t)) =
            M.necEval (M.ops.posKeep hF (interp env (Term.diatm y hy t))) w'
          refine M.pos_inj ?_ fun hSh => ?_
          swap
          · -- the shapes, read back through the transposition at `w`
            set D := Term.diatm y hy t
            set D' := Term.diatm (.step y .keep) (Ctx.exists_keep_dia hF hy)
              (Term.shift (Ctx.shifts_diaIn_keep hF Δ y) t)
            have key : (fun s : M.frame.Acc w => M.shape hSh
                (interp (env.boxPush s (M.frame.someBack s)) D')) =
                fun s => (M.shape hSh (interp env D)).map
                  (Arrows.Leaf.keepAlong (F := M.frame.toArrows) (Root := M.RootPoss) hF s) := by
              apply transposeShp_inj
              have h₁ : (Arrows.transposeShp fun s : M.frame.Acc w =>
                  M.shape hSh (interp (env.boxPush s (M.frame.someBack s)) D')) =
                  termShp ((envShape hSh env).boxPush 0) 1 D' := by
                rw [termShp_transpose _
                  (fun s => envShape hSh (env.boxPush s (M.frame.someBack s))) 0
                  (boxPush_envShape hSh env)]
                exact congrArg Arrows.transposeShp
                  (funext fun s => domSh_interp hSh (env.boxPush s (M.frame.someBack s)) D')
              have h₂ := entryShp_keepE_dia (envShape hSh env) (envShape_wf hSh env) hF
                (e := .tm D) (X := X) rfl
              rw [entryShp_congr _ _ (SubE.keepE_dia y hy t hF) _ rfl] at h₂
              change termShp ((envShape hSh env).boxPush 0) 1 D' =
                (GFunc.shp (GFunc.dkeep (σ := σ) hF) 0 (termShp (envShape hSh env) 0 D)).inner
                at h₂
              rw [h₁, h₂, transpose_map_const, ← domSh_interp hSh env D]
              change Shp.dia (Arrows.Leaf.dk hF 0 (M.shape hSh (interp env D)).label)
                ((M.shape hSh (interp env D)).body.map (Arrows.Leaf.dkB hF 0)) = _
              conv_rhs => rw [Shp.dia_eta (M.shape hSh (interp env D))]
              rfl
            change M.shape hSh (interp (env.boxPush w') D') =
              (M.posFull (M.necEval (M.ops.posKeep hF (interp env D)) w')).2 hSh
            rw [M.posKeep_full, interp_boxPush_back env w' _ (M.frame.someBack w')]
            exact congrFun key w'
          have H₁ : M.posEval (M.necEval (M.ops.posKeep hF (env.ref y hr)) w') = _ :=
            congrArg Prod.fst (M.posKeep_full hF (env.ref y hr) w')
          have H₂ : M.posEval (M.necEval (M.ops.posKeep hF
              (interp env (Term.diatm y hy t))) w') = _ :=
            congrArg Prod.fst (M.posKeep_full hF (interp env (Term.diatm y hy t)) w')
          dsimp only at H₁ H₂
          have H₃ := dia_beta env hy hr t
          rw [dia_beta _ _ hyk]
          change (⟨(M.posEval (M.necEval (M.ops.posKeep hF (env.ref y hr)) w')).1, _⟩ :
            M.frame.PosSec _ _) = _
          rw [H₂]
          have hE : (M.posEval (M.necEval (M.ops.posKeep hF (env.ref y hr)) w')).1 =
              {b : M.frame.Acc w'.1 | (⟨b.1, ⟨M.frame.trans hF w'.2.down b.2.down⟩⟩ :
                M.frame.Acc w) ∈ (M.posEval (interp env (Term.diatm y hy t))).1} := by
            rw [H₁, H₃]
          refine posSec_ext_set hE _ _ (fun b => ?_)
          have hm : (⟨b.1.1, ⟨M.frame.trans hF w'.2.down b.1.2.down⟩⟩ : M.frame.Acc w) ∈
              (M.posEval (env.ref y hr)).1 :=
            (congrArg (fun S : M.frame.PosSec _ _ => (b.1 : M.frame.Acc w'.1) ∈ S.1) H₁).mp b.2
          rw [sec_apply H₃ _ hm]
          exact interp_shift (Env.shiftAgree_diaKeep hF env hr w' b.1 hm hyk b.2) t
  | .hide, _, he => False.elim he

/-- ⭐The witness entry of a possible entry, one view in, is worth the entry read along the arrow. -/
theorem witVal_toWit {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) (w' : M.frame.Acc w)
    (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) :
    ∀ {c : M.frame.Back w'} {e : SubE σ Δ} {X : VarType} (he : e.OkRef (.VTypeDia X)),
      witVal (env.boxPush w' c) e.toWit (SubE.okW_toWit hO hk he) =
        posPart (entryVal env e he) w'
  | _, .ren _, _, _ => rfl
  | c, .tm (.diatm z hz b), X, he => by
      obtain ⟨Z, hZ⟩ := hz
      cases he
      have hzb : Δ.boxIn.wit z = some Z := Ctx.boxIn_wit.mpr ⟨hO, hk, hZ⟩
      have hok : (WitE.tm z (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hZ) b) :
          WitE σ Δ.boxIn).OkW _ := ⟨⟨Z, hzb⟩, rfl⟩
      rw [witVal_congr (env.boxPush w' c) (show (SubE.tm (Term.diatm z ⟨Z, hZ⟩ b)).toWit =
          WitE.tm z (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hZ) b) from dif_pos ⟨hO, hk⟩) _ hok,
        witVal_tm _ hzb]
      have H := dia_beta env ⟨Z, hZ⟩ hZ b (fun w₂ => M.frame.someBack w₂.1)
      apply Part.ext'
      · change w' ∈ (M.posEval (env.ref z hZ)).1 ↔
          w' ∈ (M.posEval (interp env (Term.diatm z ⟨Z, hZ⟩ b))).1
        rw [H]
      · intro h₁ h₂
        change interp ((env.boxPush w' c).optPush z hzb h₁)
            (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hZ) b) =
          (M.posEval (interp env (Term.diatm z ⟨Z, hZ⟩ b))).2 ⟨w', h₂⟩
        rw [sec_apply H ⟨w', h₂⟩ h₁]
        refine interp_mono ?_ b
        intro v T hv
        match v with
        | .step u .at =>
            have := (Ctx.diaIn_at hv).1
            rw [hk] at this
            cases this
        | .step u .dia =>
            obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hv
            have hXT := Ctx.diaIn_step_dia hZ hv
            subst hXT
            change _ = (if hv' : VarSymb.step u .dia = .step u .dia then _ else _)
            rw [dif_pos rfl]
            rfl
        | .step u .box =>
            change _ = (if hv' : VarSymb.step u .box = .step z .dia then _ else _)
            rw [dif_neg (fun h => by cases h)]
            rfl
        | .step u .keep =>
            change _ = (if hv' : VarSymb.step u .keep = .step z .dia then _ else _)
            rw [dif_neg (fun h => by cases h)]
            rfl
        | .root _ => cases hv
        | .step _ .fst => cases hv
        | .step _ .snd => cases hv
        | .step _ .here => cases hv
  | _, .tm (.var _ _), _, he => nomatch he
  | _, .tm (.func _), _, he => nomatch he
  | _, .tm .unit, _, he => nomatch he
  | _, .tm (.pair _ _), _, he => nomatch he
  | _, .tm (.boxtm _), _, he => nomatch he
  | _, .hide, _, he => False.elim he

/-- Into a `□`, the substituted stack is the substituted environment's, pushed. -/
theorem substEnv_box_up {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) (w' : M.frame.Acc w) {c : M.frame.Back w'}
    (hU : ModalSys.upOn = true) :
    (substEnv θ.box (Subst.ok_box hθ) (Ctx.noProjLast_boxIn Γ) (env.boxPush w' c)).up hU =
      ((substEnv θ hθ hnp env).boxPush w' c).up hU := by
  change substStackC Γ (SubstStack.push (some ⟨θ.ty, θ.wit⟩) (θ.home hU))
      (Frame.Stack.push (H := Δ) (⟨w, env.val, env.wit, env.opened,
        fun n => M.necEval n ⟨w, ⟨c hU⟩⟩, fun x => posPart x ⟨w, ⟨c hU⟩⟩⟩ :
          M.frame.HomeData Δ w'.1) (env.up hU)) = _
  rw [substStackC_push Γ ⟨θ.ty, θ.wit⟩ (θ.home hU) _ _ ⟨⟨hθ.ty, hθ.wit⟩, hnp⟩]
  rfl

theorem substEnv_box {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) (w' : M.frame.Acc w) {c : M.frame.Back w'} :
    substEnv θ.box (Subst.ok_box hθ) (Ctx.noProjLast_boxIn Γ) (env.boxPush w' c) =
      (substEnv θ hθ hnp env).boxPush w' c := by
  refine Env.ext_val (fun v T hv => ?_) (fun y X hy hn => ?_)
    (fun hU => substEnv_box_up θ hθ hnp env w' hU)
  swap
  · obtain ⟨hO, hk, hu⟩ := Ctx.boxIn_wit.mp hy
    rw [substEnv_wit_substWit _ _ _ _ hy hn]
    change substWit (env.boxPush w' c) ((θ.at y).toWit) X =
      posPart ((substEnv θ hθ hnp env).ref y hu) w'
    rw [substWit_of _ (SubE.okW_toWit hO hk (Subst.okRef_at hθ hu)),
      witVal_toWit env w' hO hk (Subst.okRef_at hθ hu), substEnv_ref]
  match v with
  | .step u .box =>
      change entryVal (env.boxPush w' c) ((θ.at u).unbox) _ =
        M.necEval ((substEnv θ hθ hnp env).ref u (Ctx.boxIn_step_box hv)) w'
      rw [substEnv_ref, entryVal_unbox env w' (Subst.okRef_at hθ (Ctx.boxIn_step_box hv))]
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep hv
      back_off c
      cases T with
      | VTypeBox A =>
          change entryVal (env.boxPush w') ((θ.at u).keepE) _ =
            M.necEval (M.ops.necDup hF ((substEnv θ hθ hnp env).ref u hu)) w'
          rw [substEnv_ref, entryVal_keepE env w' hF (Subst.okRef_at hθ hu)]
      | VTypeDia A =>
          change entryVal (env.boxPush w') ((θ.at u).keepE) _ =
            M.necEval (M.ops.posKeep hF ((substEnv θ hθ hnp env).ref u hu)) w'
          rw [substEnv_ref, entryVal_keepE_dia env w' hF (Subst.okRef_at hθ hu)]
      | _ => cases hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv

theorem Env.box_dia_agree {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) {x : VarSymb}
    {X : VarType} (hr : Δ.ref x = some (.VTypeDia X)) (w' : (M.posEval (env.ref x hr)).1)
    {c c' : M.frame.Back w'.1} :
    Env.Agree (Ctx.le_boxIn_diaIn Δ x) (env.boxPush w'.1 c) (env.diaPush x hr w' c') := by
  intro v T hv
  match v with
  | .step _ .box => rfl
  | .step _ .keep => rfl
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv

/-- ⭐The bridge, semantically: into a `◇_x` is into the `□` and then into the view of the witness
    `x` there, present because the arrow is in the extent of `x`. -/
theorem Env.diaPush_agree_optPush {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w)
    (hO : ModalSys.Opt = true) {x : VarSymb} {X : VarType} (hr : Δ.ref x = some (.VTypeDia X))
    (w' : (M.posEval (env.ref x hr)).1) {c c' : M.frame.Back w'.1}
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    Env.Agree (Ctx.le_diaIn_boxIn_optIn hO hr hk) (env.diaPush x hr w' c)
      ((env.boxPush w'.1 c').optPush x (Ctx.boxIn_wit.mpr ⟨hO, hk, hr⟩) w'.2) := by
  intro v T hv
  match v with
  | .step u .at =>
      have := (Ctx.diaIn_at hv).1
      rw [hk] at this
      cases this
  | .step u .dia =>
      obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hv
      obtain rfl := Ctx.diaIn_step_dia hr hv
      change _ = dite _ _ _
      rw [dif_pos rfl]
      rfl
  | .step u .box =>
      change _ = dite _ _ _
      rw [dif_neg (by intro h; cases h)]
      rfl
  | .step u .keep =>
      change _ = dite _ _ _
      rw [dif_neg (by intro h; cases h)]
      rfl
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

/-- A possible entry has the extent of the new witness. -/
theorem entryVal_dia_ext {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) {ιx : VarSymb}
    {X Y : VarType} :
    ∀ {e : SubE σ Δ} (he : e.OkRef (.VTypeDia X)) (_hw : e.idxAlong [] = ιx)
      (hr₁ : Δ.ref ιx = some (.VTypeDia Y)),
      (M.posEval (entryVal env e he)).1 = (M.posEval (env.ref ιx hr₁)).1
  | .ren v, he, hw, hr₁ => by
      have hv : v = ιx := hw
      subst hv
      have hXY : X = Y := by
        rw [he] at hr₁
        cases hr₁
        rfl
      subst hXY
      rfl
  | .tm (.diatm y hy u), he, hw, hr₁ => by
      have hy' : y = ιx := hw
      subst hy'
      cases he
      exact congrArg Sigma.fst (dia_beta env hy hr₁ u (fun w₂ => M.frame.someBack w₂.1))
  | .tm (.var _ _), he, _, _ => nomatch he
  | .tm (.func _), he, _, _ => nomatch he
  | .tm .unit, he, _, _ => nomatch he
  | .tm (.pair _ _), he, _, _ => nomatch he
  | .tm (.boxtm _), he, _, _ => nomatch he
  | .hide, he, _, _ => False.elim he

/-- A possible entry's content at a world of the new witness's extent. -/
theorem entryVal_dia_content {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) {ιx : VarSymb}
    {X Y : VarType} (hk : ModalSys.keepOpt = false) :
    ∀ {e : SubE σ Δ} (he : e.OkRef (.VTypeDia X)) (hw : e.idxAlong [] = ιx)
      (hr₁ : Δ.ref ιx = some (.VTypeDia Y)) (w' : (M.posEval (env.ref ιx hr₁)).1)
      {c : M.frame.Back w'.1},
      entryVal (env.diaPush ιx hr₁ w' c) (e.diaBody ιx) (SubE.okRef_diaBody hk he hw) =
        (M.posEval (entryVal env e he)).2
          ⟨w'.1, by rw [entryVal_dia_ext env he hw hr₁]; exact w'.2⟩
  | .ren v, he, hw, hr₁, w', _ => by
      have hv : v = ιx := hw
      subst hv
      have hXY : X = Y := by
        rw [he] at hr₁
        cases hr₁
        rfl
      subst hXY
      rfl
  | .tm (.diatm y hy u), he, hw, hr₁, w', c => by
      have hy' : y = ιx := hw
      subst hy'
      cases he
      rw [entryVal_congr _ (SubE.diaBody_diatm y hy u) _ rfl]
      symm
      exact (sec_apply (dia_beta env hy hr₁ u (fun w₂ => M.frame.someBack w₂.1)) _ w'.2).trans
        (interp_diaPush_back env hr₁ w' _ c u)
  | .tm (.var _ _), he, _, _, _, _ => nomatch he
  | .tm (.func _), he, _, _, _, _ => nomatch he
  | .tm .unit, he, _, _, _, _ => nomatch he
  | .tm (.pair _ _), he, _, _, _, _ => nomatch he
  | .tm (.boxtm _), he, _, _, _, _ => nomatch he
  | .hide, he, _, _, _, _ => False.elim he

/-- Witness values are unchanged by weakening, for environments agreeing in objects and
    witnesses. -/
theorem witVal_mono {Δ Δ' : Ctx} {h : Δ.Le Δ'} {w : M.frame.W} {env : M.Env Δ w}
    {env' : M.Env Δ' w} (hag : Env.Agree h env env') (hwa : Env.WitAgree h env env') :
    ∀ (e : WitE σ Δ) {X : VarType} (he : e.OkW X),
      witVal env' (e.mono h) (WitE.okW_mono h he) = witVal env e he
  | .ren z, _, he => (hwa z _ he).symm
  | .tm z b, _, he => by
      obtain ⟨⟨Z, hZ⟩, rfl⟩ := he
      change witVal env' (WitE.tm z (Term.mono (h.optIn z) b)) ⟨⟨Z, h.wit z Z hZ⟩, rfl⟩ = _
      rw [witVal_tm _ (h.wit z Z hZ), witVal_tm _ hZ]
      have he := hwa z Z hZ
      apply Part.ext'
      · change (env'.wit z Z _).Dom ↔ (env.wit z Z hZ).Dom
        rw [he]
      · intro h₁ h₂
        have hc : (env'.wit z Z (h.wit z Z hZ)).get h₁ = (env.wit z Z hZ).get h₂ :=
          Part.get_eq_of_mem (he ▸ Part.get_mem (show (env.wit z Z hZ).Dom from h₂))
            (show (env'.wit z Z (h.wit z Z hZ)).Dom from h₁)
        exact interp_mono (Env.optPush_agree hag hZ h₂ h₁ hc) b
  | .absent, _, _ => rfl
  | .val t, _, he => by
      obtain rfl := he
      change Part.some (interp env' (Term.mono h t)) = Part.some (interp env t)
      rw [interp_mono hag t]
  | .hide, _, he => False.elim he

theorem WitE.okW_of_mono {Δ Δ' : Ctx} {h : Δ.Le Δ'} (hwit : ∀ z, Δ'.wit z = Δ.wit z) :
    ∀ {e : WitE σ Δ} {X : VarType}, (e.mono h).OkW X → e.OkW X
  | .ren z, _, he => (hwit z).symm.trans he
  | .tm z _, _, he => ⟨he.1.imp fun _ hZ => (hwit z).symm.trans hZ, he.2⟩
  | .absent, _, he => he
  | .val _, _, he => he
  | .hide, _, he => he

/-- Witness values are unchanged by a weakening that keeps the witnesses. -/
theorem substWit_mono {Δ Δ' : Ctx} {h : Δ.Le Δ'} {w : M.frame.W} {env : M.Env Δ w}
    {env' : M.Env Δ' w} (hag : Env.Agree h env env') (hwa : Env.WitAgree h env env')
    (hwit : ∀ z, Δ'.wit z = Δ.wit z) (e : WitE σ Δ) (X : VarType) :
    substWit env' (e.mono h) X = substWit env e X := by
  by_cases he : e.OkW X
  · rw [substWit_of _ (WitE.okW_mono h he), substWit_of _ he]
    exact witVal_mono hag hwa e he
  · have he' : ¬ (e.mono h).OkW X := fun h' => he (WitE.okW_of_mono hwit h')
    unfold substWit
    rw [dif_neg he', dif_neg he]

/-- Under T and 4 with `Opt`, `◇_y`'s view at `w'` is the identity view of `y.keep` in the `□`
    view at `w'`, read through `Ctx.le_optInT_diaIn` (docs §12.53). -/
theorem Env.agree_optPushT_diaPush {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w)
    (hk : ModalSys.keepOpt = true) {y : VarSymb} {Y : VarType} (hr : Δ.ref y = some (.VTypeDia Y))
    (w' : (M.posEval (env.ref y hr)).1) {c : M.frame.Back w'.1}
    (hwT : Δ.boxIn.witT (.step y .keep) = some Y)
    (hd : ((env.boxPush w'.1 c).witT (.step y .keep) hwT).Dom)
    (hW : (env.boxPush w'.1 c).witT (.step y .keep) hwT = posPart (env.ref y hr) w'.1) :
    Env.Agree (Ctx.le_optInT_diaIn hk Δ y) ((env.boxPush w'.1 c).optPushT (.step y .keep) hwT hd)
      (env.diaPush y hr w' c) := by
  intro v T hv
  by_cases hc : v = .step (.step y .keep) .at
  · subst hc
    rw [Ctx.optInT_content hwT] at hv
    cases hv
    change (if hv' : VarSymb.step (.step y .keep) .at = .step (.step y .keep) .at then _
      else _) = _
    rw [dif_pos rfl]
    have e : ((env.boxPush w'.1 c).witT (.step y .keep) hwT).get hd =
        (posPart (env.ref y hr) w'.1).get (hW ▸ hd) := by
      congr 1
    simp only [e]
    rfl
  · change (if hv' : v = .step (.step y .keep) .at then _ else _) = _
    rw [dif_neg hc]
    have hv' : Δ.boxIn v = some T := by rwa [Ctx.optInT_ne hc] at hv
    match v, hv', hc with
    | .step u .box, _, _ => rfl
    | .step u .keep, _, _ => rfl
    | .root _, h, _ => cases h
    | .step _ .fst, h, _ => cases h
    | .step _ .snd, h, _ => cases h
    | .step _ .dia, h, _ => cases h
    | .step _ .here, h, _ => cases h
    | .step _ .at, h, _ => cases h

/-- ⭐**The kept identity content denotes the content** (T and 4 with `Opt`, docs §12.53): at a
    world `w'` of the new witness's extent, a possible entry's `SubE.keptAt` (the kept body
    collapsed at the identity) is worth the entry's content at `w'` — keep along the identity. -/
theorem entryVal_keptAt {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) {ιx : VarSymb}
    {X Y : VarType} (hk : ModalSys.keepOpt = true) :
    ∀ {e : SubE σ Δ} (he : e.OkRef (.VTypeDia X)) (hw : e.idxAlong [] = ιx)
      (hr₁ : Δ.ref ιx = some (.VTypeDia Y)) (w' : (M.posEval (env.ref ιx hr₁)).1)
      {c : M.frame.Back w'.1},
      entryVal (env.diaPush ιx hr₁ w' c) (e.keptAt hk ιx) (SubE.okRef_keptAt hk he hw) =
        (M.posEval (entryVal env e he)).2
          ⟨w'.1, by rw [entryVal_dia_ext env he hw hr₁]; exact w'.2⟩
  | .ren v, he, hw, hr₁, w', _ => by
      have hv : v = ιx := hw
      subst hv
      have hXY : X = Y := by
        rw [he] at hr₁
        cases hr₁
        rfl
      subst hXY
      rfl
  | .tm (.diatm y hy u), he, hw, hr₁, w', c => by
      have hy' : y = ιx := hw
      subst hy'
      cases he
      obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
      obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk'
      back_off c
      have hyk : Δ.boxIn.ref (.step y .keep) = some (.VTypeDia _) :=
        Ctx.ref_keep_of' hF hr₁ VarType.keepable_dia
      have hwT : Δ.boxIn.witT (.step y .keep) = some _ := Ctx.witT_of hT hO hyk
      have hW : (env.boxPush w'.1).witT (.step y .keep) hwT = posPart (env.ref y hr₁) w'.1 :=
        Env.witT_diaPush_keep env hr₁ w' hk ((Ctx.le_boxIn_diaIn Δ y).witT hwT)
          (c := M.frame.someBack _)
      have hd : ((env.boxPush w'.1).witT (.step y .keep) hwT).Dom := by rw [hW]; exact w'.2
      have hm' : M.frame.reflAcc hT w'.1.1 ∈
          (M.posEval ((env.boxPush w'.1).ref (.step y .keep) hyk)).1 := hd
      have CA := Env.collapseAgree_diaIn_optInT hT hO (env.boxPush w'.1)
        (Env.openedT_boxPush env w'.1) hyk hm' hd
      have AG := Env.agree_optPushT_diaPush env hk hr₁ w' hwT hd hW
      have hC := Ctx.collapses_diaIn_optInT' (Γ := Δ.boxIn) (x := .step y .keep)
        ⟨hT, hO, rfl⟩ (Ctx.exists_keep_dia hF hy)
      have hS := Ctx.shifts_diaIn_keep hF Δ y
      have hkt : SubE.keptAt hk y (SubE.tm (Term.diatm y hy u)) = SubE.tm (Term.mono
          (Ctx.le_optInT_diaIn hk Δ y) (Term.collapse hC (Term.shift hS u))) := by
        unfold SubE.keptAt
        rw [SubE.keepE_dia _ _ _ hF]
        change (if h : ModalSys.T = true ∧ ModalSys.Opt = true ∧
            VarSymb.step y .keep = .step y .keep then
          SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' h (Ctx.exists_keep_dia hF hy))
            (Term.shift hS u)) else .hide).mono _ = _
        rw [dif_pos ⟨hT, hO, rfl⟩]
        rfl
      rw [entryVal_congr _ hkt _ rfl]
      obtain ⟨⟨v, ⟨a⟩⟩, hw'⟩ := w'
      have hb : (⟨v, ⟨M.frame.trans hF a (M.frame.refl hT v)⟩⟩ : M.frame.Acc w) ∈
          (M.posEval (env.ref y hr₁)).1 := by rw [M.frame.trans_refl hT hF]; exact hw'
      have SA := Env.shiftAgree_diaKeep hF env hr₁ ⟨v, ⟨a⟩⟩ (M.frame.reflAcc hT v) hb hyk hm'
      have key : ∀ (c : M.frame.R w v) (_ : c = a)
          (h : (⟨v, ⟨c⟩⟩ : M.frame.Acc w) ∈ (M.posEval (env.ref y hr₁)).1),
          interp (env.diaPush y hr₁ ⟨⟨v, ⟨c⟩⟩, h⟩) u =
            interp (env.diaPush y hr₁ ⟨⟨v, ⟨a⟩⟩, hw'⟩) u := by
        intro c hc h
        subst hc
        rfl
      change interp _ (Term.mono _ (Term.collapse _ (Term.shift _ u))) = _
      rw [interp_mono AG, interp_collapse CA, interp_shift SA,
        key _ (M.frame.trans_refl hT hF a) hb]
      exact (sec_apply (dia_beta env hy hr₁ u)
        ⟨⟨v, ⟨a⟩⟩, by rw [dia_beta env hy hr₁ u]; exact hw'⟩ hw').symm
  | .tm (.var _ _), he, _, _, _, _ => nomatch he
  | .tm (.func _), he, _, _, _, _ => nomatch he
  | .tm .unit, he, _, _, _, _ => nomatch he
  | .tm (.pair _ _), he, _, _, _, _ => nomatch he
  | .tm (.boxtm _), he, _, _, _, _ => nomatch he
  | .hide, he, _, _, _, _ => False.elim he

theorem substEnv_dia {Γ Δ : Ctx} {ι : VarSymb → VarSymb} {w : M.frame.W} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hnp : Γ.NoProjLast) (env : M.Env Δ w) {x : VarSymb} {X Y : VarType}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hr : Γ.ref x = some (.VTypeDia X))
    (hr₁ : Δ.ref (ι x) = some (.VTypeDia Y)) (hw : (θ.at x).idxAlong [] = ι x)
    (w' : (M.posEval (env.ref (ι x) hr₁)).1)
    (hm : w'.1 ∈ (M.posEval ((substEnv θ hθ hnp env).ref x hr)).1) {c : M.frame.Back w'.1} :
    substEnv (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Ctx.noProjLast_diaIn Γ x)
        (env.diaPush (ι x) hr₁ w' c) =
      (substEnv θ hθ hnp env).diaPush x hr ⟨w'.1, hm⟩ c := by
  refine Env.ext_val (fun v T hv => ?_) (fun y X' hy hn => ?_)
    (fun hU => substEnv_box_up θ hθ hnp env w'.1 hU)
  swap
  · obtain ⟨hO, hk, hu⟩ := Ctx.boxIn_wit.mp hy
    rw [substEnv_wit_substWit _ _ _ _ hy hn]
    change substWit (env.diaPush (ι x) hr₁ w' c)
      (((θ.at y).toWit).mono (Ctx.le_boxIn_diaIn Δ (ι x))) X' =
      posPart ((substEnv θ hθ hnp env).ref y hu) w'.1
    rw [substWit_of _ (WitE.okW_mono _ (SubE.okW_toWit hO hk (Subst.okRef_at hθ hu))),
      witVal_mono (Env.box_dia_agree env hr₁ w' (c := c) (c' := c)) (fun _ _ _ => rfl) _
      (SubE.okW_toWit hO hk (Subst.okRef_at hθ hu)),
      witVal_toWit env w'.1 hO hk (Subst.okRef_at hθ hu), substEnv_ref]
  match v with
  | .step u .dia =>
      obtain ⟨hk, rfl, -⟩ := Ctx.diaIn_dia hv
      have hXT := Ctx.diaIn_step_dia hr hv
      subst hXT
      change entryVal (env.diaPush (ι u) hr₁ w' c)
        (if u = u then (θ.at u).diaBody (ι u) else .hide) _ = _
      rw [entryVal_congr _ (if_pos rfl) _ (SubE.okRef_diaBody hk (Subst.okRef_at hθ hr) hw),
        entryVal_dia_content env hk (Subst.okRef_at hθ hr) hw hr₁ w']
      exact posEval_snd_congr (substEnv_ref θ hθ hnp env u hr).symm _ hm
  | .step u .at =>
      obtain ⟨hk, rfl, -⟩ := Ctx.diaIn_at hv
      have hXT := Ctx.diaIn_step_at hr hv
      subst hXT
      change entryVal (env.diaPush (ι x) hr₁ w' c)
        (if h : ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
          (θ.at x).keptAt h.1 (ι x) else .hide) _ = _
      rw [entryVal_congr _ (dif_pos ⟨hk, rfl⟩) _ (SubE.okRef_keptAt hk (Subst.okRef_at hθ hr) hw),
        entryVal_keptAt env hk (Subst.okRef_at hθ hr) hw hr₁ w']
      exact posEval_snd_congr (substEnv_ref θ hθ hnp env x hr).symm _ hm
  | .step u .box =>
      change entryVal (env.diaPush (ι x) hr₁ w' c) (((θ.at u).unbox).mono _) _ =
        M.necEval ((substEnv θ hθ hnp env).ref u (Ctx.boxIn_step_box hv)) w'.1
      rw [entryVal_mono (Env.box_dia_agree env hr₁ w' (c := c) (c' := c)) _
          (SubE.okRef_unbox (Subst.okRef_at hθ (Ctx.boxIn_step_box hv))),
        entryVal_unbox, substEnv_ref]
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep (Γ := Γ) hv
      back_off c
      cases T with
      | VTypeBox A =>
          change entryVal (env.diaPush (ι x) hr₁ w') (((θ.at u).keepE).mono _) _ =
            M.necEval (M.ops.necDup hF ((substEnv θ hθ hnp env).ref u hu)) w'.1
          rw [entryVal_mono (Env.box_dia_agree env hr₁ w') _
              (SubE.okRef_keepE hF (Subst.okRef_at hθ hu)),
            entryVal_keepE, substEnv_ref]
      | VTypeDia A =>
          change entryVal (env.diaPush (ι x) hr₁ w') (((θ.at u).keepE).mono _) _ =
            M.necEval (M.ops.posKeep hF ((substEnv θ hθ hnp env).ref u hu)) w'.1
          rw [entryVal_mono (Env.box_dia_agree env hr₁ w') _
              (SubE.okRef_keepE' hF hk (Subst.okRef_at hθ hu)),
            entryVal_keepE_dia env w'.1 hF, substEnv_ref]
      | _ => cases hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv

end Model

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-- The shape of an entry's value is the entry's shape. -/
theorem domSh_entryVal (hSh : ModalSys.shaped = true) {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) :
    ∀ (e : SubE σ Δ) {T : VarType} (he : e.OkRef T),
      domSh hSh (entryVal env e he) = entryShp (envShape hSh env) 0 e he
  | .ren v, _, he => (ref_envShape hSh env v he).symm
  | .tm s, _, he => by
      cases he
      exact domSh_interp hSh env s
  | .hide, _, he => False.elim he

/-- The shapes of a substituted environment are the substituted shapes. -/
theorem envShape_substEnv (hSh : ModalSys.shaped = true) {Γ Δ : Ctx} {w : M.frame.W}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hnp : Γ.NoProjLast) (env : M.Env Δ w) :
    envShape hSh (substEnv θ hθ hnp env) = substShEnv θ hθ hnp (envShape hSh env) 0 := by
  funext v T hv
  exact domSh_entryVal hSh env (θ v) _

/-! ## The substitution lemma for terms -/

mutual
  theorem interpFunc_subst {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
      (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hnp : Γ.NoProjLast) {w : M.frame.W}
      (env : M.Env Δ w) :
      ∀ {n : ℕ} (g : Func σ Γ n) (args : Fin n → M.frame.D w),
        interpFunc env (Func.subst ι θ hθ hc g) args =
          interpFunc (substEnv θ hθ hnp env) g args
    | _, .F _, _ => rfl
    | _, .eval g t, args => by
        change interpFunc env (Func.subst ι θ hθ hc g)
            (Fin.cons (interp env (Term.subst ι θ hθ hc t)) args) =
          interpFunc (substEnv θ hθ hnp env) g (Fin.cons (interp (substEnv θ hθ hnp env) t) args)
        rw [interp_subst θ hθ hc hnp env t, interpFunc_subst θ hθ hc hnp env g]

  /-- ⭐**Substitution lemma** for terms. -/
  theorem interp_subst {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
      (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hnp : Γ.NoProjLast) {w : M.frame.W}
      (env : M.Env Δ w) :
      ∀ {T : VarType} {a : Ann T} (t : Term σ Γ T a),
        interp env (Term.subst ι θ hθ hc t) = interp (substEnv θ hθ hnp env) t
    | _, _, .var v hv =>
        (interp_toVar env _ _).trans (substEnv_ref θ hθ hnp env v hv).symm
    | _, _, .func f => interpFunc_subst θ hθ hc hnp env f Fin.elim0
    | _, _, .unit => rfl
    | _, _, .pair s t => by
        change (interp env (Term.subst ι θ hθ hc s), interp env (Term.subst ι θ hθ hc t)) =
          (interp (substEnv θ hθ hnp env) s, interp (substEnv θ hθ hnp env) t)
        rw [interp_subst θ hθ hc hnp env s, interp_subst θ hθ hc hnp env t]
    | _, _, .boxtm t => by
        apply M.nec_inj
        funext w'
        change M.necEval (interp env (Term.boxtm
          (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) t))) w' = _
        rw [box_beta env _ w' (M.frame.someBack w'),
          box_beta (substEnv θ hθ hnp env) t w' (M.frame.someBack w'),
          interp_subst θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) (Ctx.noProjLast_boxIn Γ)
            (env.boxPush w' (M.frame.someBack w')) t,
          substEnv_box θ hθ hnp env w']
    | _, _, .diatm x hx t => by
        have hx' := hx
        obtain ⟨X, hr⟩ := hx'
        have hw : (θ.at x).idxAlong [] = ι x := hc x _ hr [] (by up_free)
        obtain ⟨Y, hr₁⟩ := SubE.ref_witness (Subst.okRef_at hθ hr) hw
        refine M.pos_inj ?_ fun hSh => ?_
        swap
        · change domSh hSh (interp env (Term.subst ι θ hθ hc (Term.diatm x hx t))) =
            domSh hSh (interp (substEnv θ hθ hnp env) (Term.diatm x hx t))
          rw [domSh_interp, domSh_interp,
            termShp_subst (by keepopt_off) θ hθ hc hnp _ 0 (lw := []) rfl
              (fun _ => envShape_wf hSh env),
            envShape_substEnv]
        change M.posEval (interp env (Term.diatm (ι x) _ (Term.subst ι (θ.dia x (ι x))
          (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) t))) = _
        rw [dia_beta env _ hr₁ _ (fun w₂ => M.frame.someBack w₂.1),
          dia_beta (substEnv θ hθ hnp env) hx hr _ (fun w₂ => M.frame.someBack w₂.1)]
        have hE : (M.posEval (env.ref (ι x) hr₁)).1 =
            (M.posEval ((substEnv θ hθ hnp env).ref x hr)).1 := by
          rw [substEnv_ref θ hθ hnp env x hr, entryVal_dia_ext env _ hw hr₁]
        refine posSec_ext_set hE
          (fun w' => interp (env.diaPush (ι x) hr₁ w' (M.frame.someBack w'.1))
            (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) t))
          (fun w₂ => interp ((substEnv θ hθ hnp env).diaPush x hr w₂ (M.frame.someBack w₂.1)) t)
          (fun w' => ?_)
        dsimp only
        rw [interp_subst (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
            (Ctx.noProjLast_diaIn Γ x) (env.diaPush (ι x) hr₁ w' (M.frame.someBack w'.1)) t,
          substEnv_dia θ hθ hnp env hx hr hr₁ hw w' _]
end

end Model

end V12M
