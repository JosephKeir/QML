import QML.QML_v12m_OGFunc
import QML.QML_v12m_GViewSubst

/-!
# QML v12m — the `◇⁰` model on the growing tree: strong 4's lift

`GCanonLift`'s argument for `ogden` (docs §12.58, 4d-A): the network lifts without arrow
witnesses (`GArrow.lift`, `gllift`), so a definable object at a child is a kept object of its
parent, kept from a term pulled back through the lifted root.

* `ograwEval_keep_comp`, `ograwEval_keep_refl`: keeping composes along paths, and is the identity
  along the world's own arrow.
* ⭐`ogkeep_edge`: along one edge.  A necessary object `⟦□b⟧` of the child is kept from `□ b'`,
  `b'` read through the root lifted to the `□` view tuple (`subst_shift_pullBox`).
* ⭐`og_keepLift`: along any arrow, by induction on its path.

The `◇`-lift (`FourStrongW`) is not yet covered: its view tuple reads `z.dia`, and under T and 4
with `Opt` the content of `◇_z`'s view is `z.keep.at` (4d-A2).  Until then the edge lemma takes
`FourStrongW = false`.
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
    object of its parent: a necessary one `⟦□b⟧` from `□ b'`, `b'` read through the root lifted to
    the `□` view tuple (`subst_shift_pullBox`).  The `◇`-lift is 4d-A2 (`hW`). -/
theorem ogkeep_edge (hW : ModalSys.FourStrongW = false) {T : VarType} (hl : T.liftable = true)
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
      exact absurd hl (by simp [VarType.liftable, ModalSys.fourLW, ModalSys.liftsProved, hW, hV])
  | Var => exact absurd hl (by simp [VarType.liftable])
  | VTypeOne => exact absurd hl (by simp [VarType.liftable])
  | VTypeProd _ _ => exact absurd hl (by simp [VarType.liftable])

/-- Strong 4 along a path. -/
theorem ogkeepLift_path (hW : ModalSys.FourStrongW = false) {T : VarType}
    (hl : T.liftable = true) :
    ∀ (P : List ℕ) (s t : GW hF M₀)
    (_ : t.1 = nodeOf s.1 P) (_ : PathOk P) (o : OGRDom hM₀ T t)
    (_ : OGDefinable hT hO hM₀ T t o) (hR : GR s t),
    ∃ m, OGDefinable hT hO hM₀ T s m ∧
      ograwEval hM₀ (GFunc.keep hF (VarType.keepable_of_liftable hl)) s m ⟨t, ⟨hR⟩⟩ = o
  | [], s, t, h, hP, o, ho, hR => by
      obtain rfl : t = s := gw_eq h
      exact ⟨o, ho, ograwEval_keep_refl _ hR o⟩
  | [c], _, _, h, _, o, ho, _ => ogkeep_edge hW hl c h o ho
  | c :: c' :: P, s, t, h, _, o, ho, _ => by
      have hb := born_step h
      have q : GR (stepW s c hb) t := ⟨c' :: P, pathOk_cons, h⟩
      obtain ⟨m', hm', e'⟩ :=
        ogkeepLift_path hW hl (c' :: P) (stepW s c hb) t h (pathOk_cons) o ho q
      obtain ⟨m, hm, e⟩ := ogkeep_edge hW hl (s := s) (t := stepW s c hb) c rfl m' hm'
      refine ⟨m, hm, ?_⟩
      subst e' e
      exact ograwEval_keep_comp _ ⟨[c], pathOk_cons, rfl⟩ q m

/-- ⭐**Strong 4 on raw objects**: along any arrow, every definable object of a liftable type at its
    target is a kept definable object of its source. -/
theorem og_keepLift (hW : ModalSys.FourStrongW = false) {T : VarType} (hl : T.liftable = true)
    (s : GW hF M₀) (a : GAcc hF M₀ s)
    (o : OGRDom hM₀ T a.1) (ho : OGDefinable hT hO hM₀ T a.1 o) :
    ∃ m, OGDefinable hT hO hM₀ T s m ∧
      ograwEval hM₀ (GFunc.keep hF (VarType.keepable_of_liftable hl)) s m a = o := by
  obtain ⟨t, ⟨hR⟩⟩ := a
  exact ogkeepLift_path hW hl (pathOf hR) s t (pathOf_eq hR) (pathOf_ok hR) o ho hR

end GArrow

end V12M
