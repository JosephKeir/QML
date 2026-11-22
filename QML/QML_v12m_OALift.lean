import QML.QML_v12m_OAFunc
import QML.QML_v12m_GViewA

/-!
# QML v12m — the model for K4 and KD4 with `◇⁰`: strong 4's lift

`OGLift`'s argument for `oaden` (docs §12.58, 4d-C): the network lifts with arrow witnesses too
(`GArrow.liftEW`, `gllift`), so a definable object at a child is a kept object of its parent, kept
from a term pulled back through the lifted root — by `QML_v12m_GViewA`'s pull-backs, which send
the views' witnesses along (absent in a `□` view, `z` to the lifted root's witness in `z`'s `◇`
view).

* `oarawEval_keep_comp`: keeping composes along paths.
* ⭐`oakeep_edge`: along one edge.  A necessary object `⟦□b⟧` of the child is kept from `□ b'`,
  `b'` read through the root lifted to the `□` view tuple (`subst_shift_pullBoxA`); a possible one
  `⟦◇_z u⟧` from `◇_x u'`, with both lifts through `x` lifted to `η z` (`subst_shift_pullDA`),
  with the `◇`-lift alone through `z`'s view tuple (`subst_shift_pullSA`).
* ⭐`oa_keepLift`: along any arrow, by induction on its path (T is off: paths are nonempty).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable {hwa : ModalSys.arrowWit = true} {hM₀ : Theory.IsMCS M₀}

/-- With arrow witnesses, 5 is off. -/
theorem oa_noFive (hwa : ModalSys.arrowWit = true) : ModalSys.Five = false := by
  cases h : ModalSys.Five
  · rfl
  · have := ModalSys.noOpt_of_Five h
    rw [(ModalSys.arrowWit_iff.mp hwa).1] at this
    cases this

/-- Keeping along a composite arrow is keeping twice. -/
theorem oarawEval_keep_comp : ∀ {T : VarType} (hk : T.keepable = true) {s u t : GW hF M₀}
    (e : GR s u) (q : GR u t) (m : OARDom hM₀ T s),
    oarawEval hwa hM₀ (GFunc.keep hF hk) s m ⟨t, ⟨gtrans e q⟩⟩ =
      oarawEval hwa hM₀ (GFunc.keep hF hk) u
        (oarawEval hwa hM₀ (GFunc.keep hF hk) s m ⟨u, ⟨e⟩⟩) ⟨t, ⟨q⟩⟩
  | .VTypeBox _, _, _, _, _, _, _, _ => rfl
  | .VTypeDia _, _, _, _, _, _, _, _ => oa_pos_ext_E rfl (fun _ _ _ => rfl)
  | .Var, hk, _, _, _, _, _, _ => (Bool.false_ne_true hk).elim
  | .VTypeOne, hk, _, _, _, _, _, _ => (Bool.false_ne_true hk).elim
  | .VTypeProd _ _, hk, _, _, _, _, _, _ => (Bool.false_ne_true hk).elim

/-- The edge into `t` with witnesses, read at a kept item: the item's entry. -/
theorem eSW_at_keep {Δ : Ctx} (g : VarSymb → LEnt σ) (fw : VarSymb → ℕ) (r : VarSymb) :
    (eSW σ Δ g fw).at (.step r .keep) = entOf Δ (g (.step r .keep)) := by
  rw [eSW_at, Subst.at_nonproj _ rfl, eS_item _ rfl]

/-- ⭐**Strong 4 along an edge, with arrow witnesses**: every definable object of a liftable type
    at a child is a kept object of its parent, kept from a pulled-back term — a necessary one
    `⟦□b⟧` from `□ b'` (`subst_shift_pullBoxA`); a possible one `⟦◇_z u⟧` from `◇_x u'`, with both
    lifts `x` lifted to `η z` (`subst_shift_pullDA`), with the `◇`-lift alone to `z`'s view tuple
    (`subst_shift_pullSA`). -/
theorem oakeep_edge {T : VarType} (hl : T.liftable = true)
    {s t : GW hF M₀} (c : ℕ)
    (hc : t.1 = c :: s.1) (o : OARDom hM₀ T t) (ho : OADefinable hwa hM₀ T t o) :
    ∃ m, OADefinable hwa hM₀ T s m ∧
      oarawEval hwa hM₀ (GFunc.keep hF (VarType.keepable_of_liftable hl)) s m
        ⟨t, ⟨⟨[c], pathOk_cons, hc⟩⟩⟩ = o := by
  have hV := oa_noFive hwa
  have hk : ModalSys.keepOpt = false := (ModalSys.arrowWit_iff.mp hwa).2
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
          refine ⟨oaden hwa hM₀ s i (Ctx.Le.refl _) (.boxtm
            (Term.subst (pullBoxIdx (glat t j) (.root (.free r)))
              (pullBoxSA (glat t j) (.root (.free r))) (ok_pullBoxSA hF hR)
              (coh_pullBoxSA hF hR) b)), oadefinable_den _ _, ?_⟩
          rw [← oaden_applyG]
          change oaden hwa hM₀ s i (Ctx.Le.refl _) (.boxtm (.boxtm
            (Term.shift (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i))) _))) _ = _
          rw [oaden_boxtm_path (Ctx.Le.refl _) _ t _ [c] hc (pathOk_cons), Term.mono_refl]
          have hle : (ctxOfE (glat t j)).Le (ctxOfE (glat t (glstg s t i))) :=
            (ctxOfE_le_of_suffix hL).trans (ctxOfE_le_of_suffix hLsuf)
          have hat : (eSW σ (ctxOfE (glat t (glstg s t i))) (fmapL hF M₀ t.1)
              (fwitL hF M₀ t.1)).at (.step (.root (.free r)) .keep) =
                .tm (Term.mono hle (GArrow.boxTuple (σ := σ) hF (glat t j)).2.2.2) := by
            rw [eSW_at_keep, hfm, entOf_tm (ctxOfE_le_of_suffix hLsuf), Term.mono_mono]
          refine (oaden_sigma (Ctx.Le.refl _)
            (sig_boxtm (subst_shift_pullBoxA hF hle hR _ (okA hwa hM₀ ⟨c, hc⟩ i)
              (cohA hwa hM₀ ⟨c, hc⟩ i) hat b))).trans ?_
          change oaden hwa hM₀ t _ _ (Term.mono hle (.boxtm b)) = _
          rw [oaden_mono]
          exact oaden_congr _ _ _ _ _ _
  | VTypeDia A =>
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
                  exact (Ctx.ref_nonproj _ rfl).trans
                    (Ctx.root_of_rootTy hroot₁ (fun h => by cases h)))
            have hR : (ctxOfE (glat s (max i₁ i₂))).ref (.root (.free r)) =
                some (.VTypeBox (itemsTy (boxItems (glat t j)))) :=
              ((gw hM₀ s).le (le_max_right i₁ i₂)).ref
                (show (ctxOfE (glat s i₂)).ref (.root (.free r)) =
                    some (.VTypeBox (itemsTy (boxItems (glat t j)))) by
                  exact (Ctx.ref_nonproj _ rfl).trans
                    (Ctx.root_of_rootTy hroot₂ (fun h => by cases h)))
            refine ⟨oaden hwa hM₀ s (max i₁ i₂) (Ctx.Le.refl _) (.diatm (.root (.free x))
              ⟨_, hX⟩ (Term.subst (pullDIdxA (glat t j) z (.root (.free x)) (.root (.free r)))
                (pullDA (glat t j) z (.root (.free x)) (.root (.free r)))
                (ok_pullDA hF hwa hzZ hX hR hk)
                (coh_pullDA hF hwa hzZ hX hR hk) u')), oadefinable_den _ _, ?_⟩
            rw [← oaden_applyG]
            change oaden hwa hM₀ s _ (Ctx.Le.refl _) (.boxtm (.diatm _ _
              (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s (max i₁ i₂))) _) _))) _ = _
            rw [oaden_boxtm_path (Ctx.Le.refl _) _ t _ [c] hc (pathOk_cons), Term.mono_refl]
            have hst₁ : (ctxOfE (glat t (glstg s t i₁))).Le
                (ctxOfE (glat t (glstg s t (max i₁ i₂)))) :=
              (gw hM₀ t).le (glstg_monotone hM₀ ⟨c, hc⟩ (le_max_left i₁ i₂))
            have hst₂ : (ctxOfE (glat t (glstg s t i₂))).Le
                (ctxOfE (glat t (glstg s t (max i₁ i₂)))) :=
              (gw hM₀ t).le (glstg_monotone hM₀ ⟨c, hc⟩ (le_max_right i₁ i₂))
            have hle : (ctxOfE (glat t j)).Le (ctxOfE (glat t (glstg s t (max i₁ i₂)))) :=
              (ctxOfE_le_of_suffix hL₁).trans ((ctxOfE_le_of_suffix hLsuf₁).trans hst₁)
            have hatx : (eSW σ (ctxOfE (glat t (glstg s t (max i₁ i₂)))) (fmapL hF M₀ t.1)
                (fwitL hF M₀ t.1)).at (.step (.root (.free x)) .keep) =
                  .tm (Term.mono hle (GArrow.etaTerm (σ := σ) (glat t j) z Z hzZ).2.2.2) := by
              rw [eSW_at_keep, hfm₁, entOf_tm ((ctxOfE_le_of_suffix hLsuf₁).trans hst₁),
                Term.mono_mono]
            have hatr : (eSW σ (ctxOfE (glat t (glstg s t (max i₁ i₂)))) (fmapL hF M₀ t.1)
                (fwitL hF M₀ t.1)).at (.step (.root (.free r)) .keep) =
                  .tm (Term.mono hle (GArrow.boxTuple (σ := σ) hF (glat t j)).2.2.2) := by
              rw [eSW_at_keep, hfm₂, entOf_tm ((ctxOfE_le_of_suffix hLsuf₂).trans hst₂),
                Term.mono_mono]
            refine (oaden_sigma (Ctx.Le.refl _)
              (subst_shift_pullDA hF hwa hk hle hzZ hX hR _ (okA hwa hM₀ ⟨c, hc⟩ _)
                (cohA hwa hM₀ ⟨c, hc⟩ _) hatx hatr u')).trans ?_
            rw [oaden_mono]
            exact oaden_congr _ _ _ _ _ _
          have hvt := liftAdm_viewTuple (σ := σ) hF (Bool.eq_false_iff.mpr hS) (glat t j) z Z
            hzZ hk
          obtain ⟨i, r, hr, hroot, L, hL, hfm, hLsuf⟩ := gllift hM₀ ⟨c, hc⟩ j
            (GArrow.viewTuple (σ := σ) hF (glat t j) z Z hzZ hk).2.2.2
            (by simpa [VarType.liftable] using hl) hvt hV
          have hR : (ctxOfE (glat s i)).ref (.root (.free r)) =
              some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems (glat t j))))) := by
            exact (Ctx.ref_nonproj _ rfl).trans (Ctx.root_of_rootTy hroot (fun h => by cases h))
          refine ⟨oaden hwa hM₀ s i (Ctx.Le.refl _) (.diatm (.root (.free r)) ⟨_, hR⟩
            (Term.subst (pullIdxSA (glat t j) z (.root (.free r)) Z)
              (pullSA (glat t j) z (.root (.free r)) Z (Ctx.ref_fst_of (Ctx.ref_diaIn_of hR hk)))
              (ok_pullSA hF hwa hzZ hR hk) (coh_pullSA hF hwa hzZ hR hk) u')),
            oadefinable_den _ _, ?_⟩
          rw [← oaden_applyG]
          change oaden hwa hM₀ s i (Ctx.Le.refl _) (.boxtm (.diatm _ _
            (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s i)) _) _))) _ = _
          rw [oaden_boxtm_path (Ctx.Le.refl _) _ t _ [c] hc (pathOk_cons), Term.mono_refl]
          have hle : (ctxOfE (glat t j)).Le (ctxOfE (glat t (glstg s t i))) :=
            (ctxOfE_le_of_suffix hL).trans (ctxOfE_le_of_suffix hLsuf)
          have hat : (eSW σ (ctxOfE (glat t (glstg s t i))) (fmapL hF M₀ t.1)
              (fwitL hF M₀ t.1)).at (.step (.root (.free r)) .keep) =
                .tm (Term.mono hle (GArrow.viewTuple (σ := σ) hF (glat t j) z Z hzZ hk).2.2.2) := by
            rw [eSW_at_keep, hfm, entOf_tm (ctxOfE_le_of_suffix hLsuf), Term.mono_mono]
          refine (oaden_sigma (Ctx.Le.refl _)
            (subst_shift_pullSA hF hwa hk hle hzZ hR _ (okA hwa hM₀ ⟨c, hc⟩ i)
              (cohA hwa hM₀ ⟨c, hc⟩ i) hat u')).trans ?_
          rw [oaden_mono]
          exact oaden_congr _ _ _ _ _ _
  | Var => exact absurd hl (by simp [VarType.liftable])
  | VTypeOne => exact absurd hl (by simp [VarType.liftable])
  | VTypeProd _ _ => exact absurd hl (by simp [VarType.liftable])

/-- Strong 4 along a path, with arrow witnesses. -/
theorem oakeepLift_path {T : VarType} (hl : T.liftable = true) :
    ∀ (P : List ℕ) (s t : GW hF M₀)
    (_ : t.1 = nodeOf s.1 P) (_ : PathOk P) (o : OARDom hM₀ T t)
    (_ : OADefinable hwa hM₀ T t o) (hR : GR s t),
    ∃ m, OADefinable hwa hM₀ T s m ∧
      oarawEval hwa hM₀ (GFunc.keep hF (VarType.keepable_of_liftable hl)) s m ⟨t, ⟨hR⟩⟩ = o
  | [], _, _, _, hP, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | [c], _, _, h, _, o, ho, _ => oakeep_edge hl c h o ho
  | c :: c' :: P, s, t, h, _, o, ho, _ => by
      have hb := born_step h
      have q : GR (stepW s c hb) t := ⟨c' :: P, pathOk_cons, h⟩
      obtain ⟨m', hm', e'⟩ :=
        oakeepLift_path hl (c' :: P) (stepW s c hb) t h (pathOk_cons) o ho q
      obtain ⟨m, hm, e⟩ := oakeep_edge hl (s := s) (t := stepW s c hb) c rfl m' hm'
      refine ⟨m, hm, ?_⟩
      subst e' e
      exact oarawEval_keep_comp _ ⟨[c], pathOk_cons, rfl⟩ q m

/-- ⭐**Strong 4 on raw objects, with arrow witnesses**: along any arrow, every definable object of
    a liftable type at its target is a kept definable object of its source. -/
theorem oa_keepLift {T : VarType} (hl : T.liftable = true)
    (s : GW hF M₀) (a : GAcc hF M₀ s)
    (o : OARDom hM₀ T a.1) (ho : OADefinable hwa hM₀ T a.1 o) :
    ∃ m, OADefinable hwa hM₀ T s m ∧
      oarawEval hwa hM₀ (GFunc.keep hF (VarType.keepable_of_liftable hl)) s m a = o := by
  obtain ⟨t, ⟨hR⟩⟩ := a
  exact oakeepLift_path hl (pathOf hR) s t (pathOf_eq hR) (pathOf_ok hR) o ho hR

end GArrow

end V12M
