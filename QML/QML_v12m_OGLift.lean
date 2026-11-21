import QML.QML_v12m_OGFunc
import QML.QML_v12m_GViewK

/-!
# QML v12m — the `◇⁰` model on the growing tree: strong 4's lift

`GCanonLift`'s argument for `ogden` (docs §12.58, 4d-A): the network lifts without arrow
witnesses (`GArrow.lift`, `gllift`), so a definable object at a child is a kept object of its
parent, kept from a term pulled back through the lifted root.

* `ograwEval_keep_comp`, `ograwEval_keep_refl`: keeping composes along paths, and is the identity
  along the world's own arrow.
* ⭐`ogkeep_edge`: along one edge.  A necessary object `⟦□b⟧` of the child is kept from `□ b'`,
  `b'` read through the root lifted to the `□` view tuple (`subst_shift_pullBox`); a possible one
  `⟦◇_z u⟧` from `◇_x u'`, through `QML_v12m_GViewK`'s pull-backs for the `◇` view under T and 4
  with `Opt`, whose content is `z.keep.at` (`subst_shift_pullDK` with both lifts,
  `subst_shift_pullSK` with the `◇`-lift alone).
* ⭐`og_keepLift`: along any arrow, by induction on its path.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable {hT : ModalSys.T = true} {hO : ModalSys.Opt = true} {hM₀ : Theory.IsMCS M₀}

/-- With `Opt` on, 5 is off. -/
theorem og_noFive (hO : ModalSys.Opt = true) : ModalSys.Five = false := by
  cases h : ModalSys.Five
  · rfl
  · have := ModalSys.noOpt_of_Five h
    rw [hO] at this
    cases this

/-- Keeping along a composite arrow is keeping twice. -/
theorem ograwEval_keep_comp : ∀ {T : VarType} (hk : T.keepable = true) {s u t : GW hF M₀}
    (e : GR s u) (q : GR u t) (m : OGRDom hM₀ T s),
    ograwEval hM₀ (GFunc.keep hF hk) s m ⟨t, ⟨gtrans e q⟩⟩ =
      ograwEval hM₀ (GFunc.keep hF hk) u (ograwEval hM₀ (GFunc.keep hF hk) s m ⟨u, ⟨e⟩⟩)
        ⟨t, ⟨q⟩⟩
  | .VTypeBox _, _, _, _, _, _, _, _ => rfl
  | .VTypeDia _, _, _, _, _, _, _, _ => og_pos_ext_E rfl (fun _ _ _ => rfl)
  | .Var, hk, _, _, _, _, _, _ => (Bool.false_ne_true hk).elim
  | .VTypeOne, hk, _, _, _, _, _, _ => (Bool.false_ne_true hk).elim
  | .VTypeProd _ _, hk, _, _, _, _, _, _ => (Bool.false_ne_true hk).elim

/-- Under T keeping along the world's own arrow is the object itself. -/
theorem ograwEval_keep_refl : ∀ {T : VarType} (hk : T.keepable = true)
    {s : GW hF M₀} (hR : GR s s) (m : OGRDom hM₀ T s),
    ograwEval hM₀ (GFunc.keep hF hk) s m ⟨s, ⟨hR⟩⟩ = m
  | .VTypeBox _, _, _, _, _ => funext fun _ => rfl
  | .VTypeDia _, _, _, hR, m => ogkeep_refl m hR
  | .Var, hk, _, _, _ => (Bool.false_ne_true hk).elim
  | .VTypeOne, hk, _, _, _ => (Bool.false_ne_true hk).elim
  | .VTypeProd _ _, hk, _, _, _ => (Bool.false_ne_true hk).elim

/-- ⭐**Strong 4 along an edge**: every definable object of a liftable type at a child is a kept
    object of its parent, kept from a pulled-back term: a necessary one `⟦□b⟧` from `□ b'`, `b'`
    read through the root lifted to the `□` view tuple (`subst_shift_pullBox`); a possible one
    `⟦◇_z u⟧` from `◇_x u'`, with both lifts `x` lifted to `η z` (`subst_shift_pullDK`), with the
    `◇`-lift alone to `z`'s view tuple (`subst_shift_pullSK`; both under `keepOpt`, §12.58). -/
theorem ogkeep_edge {T : VarType} (hl : T.liftable = true)
    {s t : GW hF M₀} (c : ℕ)
    (hc : t.1 = c :: s.1) (o : OGRDom hM₀ T t) (ho : OGDefinable hT hO hM₀ T t o) :
    ∃ m, OGDefinable hT hO hM₀ T s m ∧
      ograwEval hM₀ (GFunc.keep hF (VarType.keepable_of_liftable hl)) s m
        ⟨t, ⟨⟨[c], pathOk_cons, hc⟩⟩⟩ = o := by
  have hV := og_noFive hO
  obtain ⟨j, a, u, rfl⟩ := ho
  cases T with
  | VTypeBox A =>
      match a, u with
      | _, .boxtm b =>
          obtain ⟨i, r, hr, hroot, L, hL, hfm, hLsuf⟩ := gllift hM₀ ⟨c, hc⟩ j
            (GArrow.boxTuple (σ := σ) hF (glat t j)).2.2.2 (by simpa [VarType.liftable] using hl)
            (liftAdm_boxTuple hF _) hV
          have hR : (ctxOfE (glat s i)).ref (.root (.free r)) =
              some (.VTypeBox (itemsTy (boxItems (glat t j)))) := by
            exact (Ctx.ref_nonproj _ rfl).trans (Ctx.root_of_rootTy hroot (fun h => by cases h))
          refine ⟨ogden hT hO hM₀ s i (Ctx.Le.refl _) (.boxtm
            (Term.subst (pullBoxIdx (glat t j) (.root (.free r)))
              (pullBoxS (glat t j) (.root (.free r))) (ok_pullBoxS hF hR)
              (coh_pullBoxS hF hR) b)), ogdefinable_den _ _, ?_⟩
          rw [← ogden_applyG]
          change ogden hT hO hM₀ s i (Ctx.Le.refl _) (.boxtm (.boxtm
            (Term.shift (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i))) _))) _ = _
          rw [ogden_boxtm_path (Ctx.Le.refl _) _ t _ [c] hc (pathOk_cons), Term.mono_refl]
          have hle : (ctxOfE (glat t j)).Le (ctxOfE (glat t (glstg s t i))) :=
            (ctxOfE_le_of_suffix hL).trans (ctxOfE_le_of_suffix hLsuf)
          have hat : (eS σ (ctxOfE (glat t (glstg s t i))) (fmapL hF M₀ t.1)).at
              (.step (.root (.free r)) .keep) =
                .tm (Term.mono hle (GArrow.boxTuple (σ := σ) hF (glat t j)).2.2.2) := by
            rw [Subst.at_nonproj _ rfl, eS_item _ rfl, hfm, entOf_tm (ctxOfE_le_of_suffix hLsuf),
              Term.mono_mono]
          refine (ogden_sigma (Ctx.Le.refl _)
            (sig_boxtm (subst_shift_pullBox hF hle hR _ (ok_eS_kView (gentOk_box hM₀ ⟨c, hc⟩ i))
              (coh_eS_kView (gentOk_box hM₀ ⟨c, hc⟩ i)) hat b))).trans ?_
          change ogden hT hO hM₀ t _ _ (Term.mono hle (.boxtm b)) = _
          rw [ogden_mono]
          exact ogden_congr _ _ _ _ _ _
  | VTypeDia A =>
      have hk : ModalSys.keepOpt = true := by
        simp [ModalSys.keepOpt, ModalSys.keepOnly, hT, hF, hO]
      match a, u with
      | _, .diatm z hz u' =>
          obtain ⟨Z, hzZ⟩ := hz
          by_cases hS : ModalSys.FourStrong = true
          · -- D-H3: `z` and the `□` view's items are lifted separately.
            obtain ⟨i₁, x, hx₁, hroot₁, L₁, hL₁, hfm₁, hLsuf₁⟩ := gllift hM₀ ⟨c, hc⟩ j
              (GArrow.etaTerm (σ := σ) (glat t j) z Z hzZ).2.2.2
              (by simpa [VarType.liftable] using hl) (liftAdm_etaTerm hF _ z Z hzZ) hV
            obtain ⟨i₂, r, hr₂, hroot₂, L₂, hL₂, hfm₂, hLsuf₂⟩ := gllift hM₀ ⟨c, hc⟩ j
              (GArrow.boxTuple (σ := σ) hF (glat t j)).2.2.2
              (by simp [VarType.liftable, GArrow.boxTuple, ModalSys.fourL, hS])
              (liftAdm_boxTuple hF _) hV
            have hX : (ctxOfE (glat s (max i₁ i₂))).ref (.root (.free x)) = some (.VTypeDia Z) :=
              ((gw hM₀ s).le (le_max_left i₁ i₂)).ref
                (show (ctxOfE (glat s i₁)).ref (.root (.free x)) = some (.VTypeDia Z) by
                  exact (Ctx.ref_nonproj _ rfl).trans (Ctx.root_of_rootTy hroot₁ (fun h => by cases
                      h)))
            have hR : (ctxOfE (glat s (max i₁ i₂))).ref (.root (.free r)) =
                some (.VTypeBox (itemsTy (boxItems (glat t j)))) :=
              ((gw hM₀ s).le (le_max_right i₁ i₂)).ref
                (show (ctxOfE (glat s i₂)).ref (.root (.free r)) =
                    some (.VTypeBox (itemsTy (boxItems (glat t j)))) by
                  exact (Ctx.ref_nonproj _ rfl).trans (Ctx.root_of_rootTy hroot₂ (fun h => by cases
                      h)))
            refine ⟨ogden hT hO hM₀ s (max i₁ i₂) (Ctx.Le.refl _) (.diatm (.root (.free x)) ⟨_, hX⟩
              (Term.subst (pullDIdxK (glat t j) z (.root (.free x)) (.root (.free r)))
                (pullDK (glat t j) z (.root (.free x)) (.root (.free r)))
                (ok_pullDK hF hzZ hX hR hk)
                (coh_pullDK hF hzZ hX hR hk) u')), ogdefinable_den _ _, ?_⟩
            rw [← ogden_applyG]
            change ogden hT hO hM₀ s _ (Ctx.Le.refl _) (.boxtm (.diatm _ _
              (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s (max i₁ i₂))) _) _))) _ = _
            rw [ogden_boxtm_path (Ctx.Le.refl _) _ t _ [c] hc (pathOk_cons), Term.mono_refl]
            have hst₁ : (ctxOfE (glat t (glstg s t i₁))).Le
                (ctxOfE (glat t (glstg s t (max i₁ i₂)))) :=
              (gw hM₀ t).le (glstg_monotone hM₀ ⟨c, hc⟩ (le_max_left i₁ i₂))
            have hst₂ : (ctxOfE (glat t (glstg s t i₂))).Le
                (ctxOfE (glat t (glstg s t (max i₁ i₂)))) :=
              (gw hM₀ t).le (glstg_monotone hM₀ ⟨c, hc⟩ (le_max_right i₁ i₂))
            have hle : (ctxOfE (glat t j)).Le (ctxOfE (glat t (glstg s t (max i₁ i₂)))) :=
              (ctxOfE_le_of_suffix hL₁).trans ((ctxOfE_le_of_suffix hLsuf₁).trans hst₁)
            have hatx : (eS σ (ctxOfE (glat t (glstg s t (max i₁ i₂)))) (fmapL hF M₀ t.1)).at
                (.step (.root (.free x)) .keep) =
                  .tm (Term.mono hle (GArrow.etaTerm (σ := σ) (glat t j) z Z hzZ).2.2.2) := by
              rw [Subst.at_nonproj _ rfl, eS_item _ rfl, hfm₁,
                entOf_tm ((ctxOfE_le_of_suffix hLsuf₁).trans hst₁), Term.mono_mono]
            have hatr : (eS σ (ctxOfE (glat t (glstg s t (max i₁ i₂)))) (fmapL hF M₀ t.1)).at
                (.step (.root (.free r)) .keep) =
                  .tm (Term.mono hle (GArrow.boxTuple (σ := σ) hF (glat t j)).2.2.2) := by
              rw [Subst.at_nonproj _ rfl, eS_item _ rfl, hfm₂,
                entOf_tm ((ctxOfE_le_of_suffix hLsuf₂).trans hst₂), Term.mono_mono]
            refine (ogden_sigma (Ctx.Le.refl _)
              (subst_shift_pullDK hF hk hle hzZ hX hR _ _ _ hatx hatr u')).trans ?_
            rw [ogden_mono]
            exact ogden_congr _ _ _ _ _ _
          have hvt := liftAdm_viewTupleK (σ := σ) hF (Bool.eq_false_iff.mpr hS) hk (glat t j) z Z
            hzZ
          obtain ⟨i, r, hr, hroot, L, hL, hfm, hLsuf⟩ := gllift hM₀ ⟨c, hc⟩ j
            (GArrow.viewTupleK (σ := σ) hF (glat t j) z Z hzZ).2.2.2
            (by simpa [VarType.liftable] using hl) hvt hV
          have hR : (ctxOfE (glat s i)).ref (.root (.free r)) =
              some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems (glat t j))))) := by
            exact (Ctx.ref_nonproj _ rfl).trans (Ctx.root_of_rootTy hroot (fun h => by cases h))
          refine ⟨ogden hT hO hM₀ s i (Ctx.Le.refl _) (.diatm (.root (.free r)) ⟨_, hR⟩
            (Term.subst (pullIdxK hF (glat t j) z (.root (.free r)) hR)
              (pullSK hF (glat t j) z (.root (.free r)) hR) (ok_pullSK hF hR hzZ hk)
              (coh_pullSK hF hR hzZ hk) u')), ogdefinable_den _ _, ?_⟩
          rw [← ogden_applyG]
          change ogden hT hO hM₀ s i (Ctx.Le.refl _) (.boxtm (.diatm _ _
            (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s i)) _) _))) _ = _
          rw [ogden_boxtm_path (Ctx.Le.refl _) _ t _ [c] hc (pathOk_cons), Term.mono_refl]
          have hle : (ctxOfE (glat t j)).Le (ctxOfE (glat t (glstg s t i))) :=
            (ctxOfE_le_of_suffix hL).trans (ctxOfE_le_of_suffix hLsuf)
          have hat : (eS σ (ctxOfE (glat t (glstg s t i))) (fmapL hF M₀ t.1)).at
              (.step (.root (.free r)) .keep) =
                .tm (Term.mono hle (GArrow.viewTupleK (σ := σ) hF (glat t j) z Z hzZ).2.2.2) := by
            rw [Subst.at_nonproj _ rfl, eS_item _ rfl, hfm, entOf_tm (ctxOfE_le_of_suffix hLsuf),
              Term.mono_mono]
          refine (ogden_sigma (Ctx.Le.refl _)
            (subst_shift_pullSK hF hk hle hzZ hR _ _ _ hat u')).trans
            ?_
          rw [ogden_mono]
          exact ogden_congr _ _ _ _ _ _
  | Var => exact absurd hl (by simp [VarType.liftable])
  | VTypeOne => exact absurd hl (by simp [VarType.liftable])
  | VTypeProd _ _ => exact absurd hl (by simp [VarType.liftable])

/-- Strong 4 along a path. -/
theorem ogkeepLift_path {T : VarType} (hl : T.liftable = true) :
    ∀ (P : List ℕ) (s t : GW hF M₀)
    (_ : t.1 = nodeOf s.1 P) (_ : PathOk P) (o : OGRDom hM₀ T t)
    (_ : OGDefinable hT hO hM₀ T t o) (hR : GR s t),
    ∃ m, OGDefinable hT hO hM₀ T s m ∧
      ograwEval hM₀ (GFunc.keep hF (VarType.keepable_of_liftable hl)) s m ⟨t, ⟨hR⟩⟩ = o
  | [], s, t, h, hP, o, ho, hR => by
      obtain rfl : t = s := gw_eq h
      exact ⟨o, ho, ograwEval_keep_refl _ hR o⟩
  | [c], _, _, h, _, o, ho, _ => ogkeep_edge hl c h o ho
  | c :: c' :: P, s, t, h, _, o, ho, _ => by
      have hb := born_step h
      have q : GR (stepW s c hb) t := ⟨c' :: P, pathOk_cons, h⟩
      obtain ⟨m', hm', e'⟩ :=
        ogkeepLift_path hl (c' :: P) (stepW s c hb) t h (pathOk_cons) o ho q
      obtain ⟨m, hm, e⟩ := ogkeep_edge hl (s := s) (t := stepW s c hb) c rfl m' hm'
      refine ⟨m, hm, ?_⟩
      subst e' e
      exact ograwEval_keep_comp _ ⟨[c], pathOk_cons, rfl⟩ q m

/-- ⭐**Strong 4 on raw objects**: along any arrow, every definable object of a liftable type at its
    target is a kept definable object of its source. -/
theorem og_keepLift {T : VarType} (hl : T.liftable = true)
    (s : GW hF M₀) (a : GAcc hF M₀ s)
    (o : OGRDom hM₀ T a.1) (ho : OGDefinable hT hO hM₀ T a.1 o) :
    ∃ m, OGDefinable hT hO hM₀ T s m ∧
      ograwEval hM₀ (GFunc.keep hF (VarType.keepable_of_liftable hl)) s m a = o := by
  obtain ⟨t, ⟨hR⟩⟩ := a
  exact ogkeepLift_path hl (pathOf hR) s t (pathOf_eq hR) (pathOf_ok hR) o ho hR

end GArrow

end V12M
