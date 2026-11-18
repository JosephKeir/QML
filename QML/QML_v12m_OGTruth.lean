import QML.QML_v12m_OGTerm
import QML.QML_v12m_GPathW
import QML.QML_v12m_Completeness
import QML.QML_v12m_SemEqH

/-!
# QML v12m — the `◇⁰` canonical model on the growing tree: the truth lemma

* Along one edge the canonical environment pushed into `□` **is** the target's read through the
  edge (`ogcanon_boxPush_edge`), so along a path the `□` view satisfies a formula exactly when the
  end satisfies its translation (⭐`ogsat_boxPush_path`).
* ⭐`og_identCase`, `◇⁰ᵀ_y χ` (M2's `identCase`): where `y` is identity-present at the world, its
  identity view is read at the name (`TCanon.optT_named`, `TCanon.named_optT`), the semantic side
  following by **soundness** of those derivations, the name sentence being true in the canonical
  environment (`og_sat_nameSent`, `og_selfContent`).  Where it is not, both sides are false.
* `◇_x χ` **through the bridge** (`dia_opt`, `opt_dia`): `◇_x χ` is `¬□¬◇⁰ᵀ_{x.keep} χ`, so no
  `◇_x` child is needed — the `□` case for `¬◇⁰ᵀ_{x.keep} χ` (`og_boxCase`), whose translations
  along paths are identity formulas (`pTrW_ident`) of the body's size, so `og_identCase` decides
  them.
* ⭐`ogtruth`: the truth lemma.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List VarType} {M₀ : Set (WFF σ (ctxOf l₀) 0)}

variable {hT : ModalSys.T = true} {hO : ModalSys.Opt = true} {hM₀ : Theory.IsMCS M₀}

omit [ModalSys.NoArrowWit] [Countable σ.FuncSyms] [Countable σ.RelSyms] in
/-- A world's language has no witnesses: witness agreement into it is vacuous. -/
theorem og_witAgree {l : List VarType} {Γ' : Ctx} (h : (ctxOf l).Le Γ') {M : Model σ}
    {w : M.frame.W} (env : M.Env (ctxOf l) w) (env' : M.Env Γ' w) :
    Model.Env.WitAgree h env env' :=
  fun y X hy => absurd hy (by rw [ctxOf_wit]; exact nofun)

omit [ModalSys.NoArrowWit] [Countable σ.FuncSyms] [Countable σ.RelSyms] in
/-- … and into a binder of it. -/
theorem og_witAgree_ins {l : List VarType} {Γ' : Ctx} {r : Root} {A : VarType}
    (h : ((ctxOf l).insert r A).Le Γ') {M : Model σ} {w : M.frame.W}
    (env : M.Env ((ctxOf l).insert r A) w) (env' : M.Env Γ' w) :
    Model.Env.WitAgree h env env' :=
  fun y X hy => absurd (show (ctxOf l).wit y = some X from hy) (by rw [ctxOf_wit]; exact nofun)

omit [ModalSys.NoArrowWit] [Countable σ.FuncSyms] [Countable σ.RelSyms] in
/-- `optNameT`'s sentence weakened (M2's `nameSent_mono`). -/
theorem og_nameSent_mono {Γ Γ' : Ctx} (h : Γ.Le Γ') {x : VarSymb} {A : VarType}
    (hx : Γ.ref x = some (.VTypeDia A)) {a : Ann A} (t : Term σ Γ A a) :
    WFF.mono h (TCanon.nameSent hT hO hx t) = TCanon.nameSent hT hO (h.ref hx) (Term.mono h t) := by
  change WFF.optx hO .ident x _ (WFF.mono (h.optInK .ident x) (eqH hO A _ _)) =
    WFF.optx hO .ident x _ (eqH hO A (Term.eta (.step x .at) A _)
      (Term.mono (Ctx.le_optInT Γ' x) (Term.mono h t)))
  rw [eqH_mono, Term.mono_eta, Term.mono_mono, Term.mono_mono]

omit [ModalSys.NoArrowWit] [Countable σ.FuncSyms] [Countable σ.RelSyms] in
theorem og_sig_readNames {ν : VarSymb → Option VarSymb} {k : ℕ} {Γ₁ Γ₂ : Ctx}
    (h : Ctx.ReadsNames ν k Γ₁ Γ₂) {T : VarType} {p q : Σ b : Ann T, Term σ Γ₁ T b}
    (e : p = q) :
    (⟨_, Term.readNames h p.2⟩ : Σ b, Term σ Γ₂ T b) = ⟨_, Term.readNames h q.2⟩ := by
  subst e
  rfl

variable [ModalSys.OGWeak]

/-! ## The canonical environments -/

variable (hF hT hO hM₀) in
/-- The model is a model proper: its `Ind` is equality. -/
theorem og_indInv : (ogmodel hF hT hO hM₀).IndInvariant :=
  Model.indInvariant_of_eq (fun _ _ h => h)
    fun hS => (og_absurd hO (ModalSys.noOpt_of_BStrong hS)).elim

/-- A world's language declares no identity reading, so its canonical environment respects its
    identity contents, vacuously. -/
theorem ogcanonEnv_openedT (s : GW hF M₀) (i : ℕ) : (ogcanonEnv hT hO hM₀ s i).OpenedT :=
  fun z _ _ hv => (ctxOf_noTopAt _ z _ hv).elim

/-- ⭐**Soundness at a canonical environment.** -/
theorem og_sound {s : GW hF M₀} {j : ℕ} {Δ : List (WFF σ (ctxOf (glat s j)) 0)}
    {φ : WFF σ (ctxOf (glat s j)) 0} (p : Proof σ _ Δ φ)
    (hΔ : ∀ ψ ∈ Δ, (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ s j) ψ) :
    (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ s j) φ :=
  Model.soundness p (ogmodel hF hT hO hM₀) (og_indInv hF hT hO hM₀) (ogcanonEnv hT hO hM₀ s j)
    (Ctx.Presented.tame _) (Ctx.Presented.noProjLast _) (ogcanonEnv_openedT s j) hΔ

/-- The canonical environment at a later stage agrees with the one at an earlier stage. -/
theorem ogcanonEnv_le (s : GW hF M₀) {i j : ℕ} (hij : i ≤ j) :
    Model.Env.Agree ((gw hM₀ s).le hij) (ogcanonEnv hT hO hM₀ s i) (ogcanonEnv hT hO hM₀ s j) :=
  fun v T hv => ogtoDom_congr (by
    rw [show Term.eta (σ := σ) v T _ = Term.mono ((gw hM₀ s).le hij) (Term.eta v T _) from
      (Term.mono_eta _ v T _).symm, ogden_mono]
    exact ogden_congr _ _ _ _ _ _) _ _

/-- A denotable object is the value of a term at a later stage. -/
theorem oginterp_lift {A : VarType} {s : GW hF M₀} {i i' : ℕ} {a : Ann A}
    {t' : Term σ (ctxOf (glat s i')) A a} {o : (ogframe hF hT hO hM₀).Dom A s}
    (ht' : ogden hT hO hM₀ s i' (Ctx.Le.refl _) t' = ogfromDom hT hO hM₀ A s o) (hK : i' ≤ i) :
    Model.interp (ogcanonEnv hT hO hM₀ s i) ((gw hM₀ s).liftT hK t') = o :=
  (interp_ogcanon _ (Model.Env.Agree.refl' _)).trans
    ((ogtoDom_congr ((ogden_mono _ t' s _ _).trans ((ogden_congr t' s _ i' _ _).trans ht')) _
      _).trans (ogtoDom_fromDom hT hO hM₀ A s o))

/-! ## Views along a path -/

/-- An environment agreeing with a substitution's chain is the substituted canonical
    environment. -/
theorem eq_substEnv_of_ogagree {Γ : Ctx} [Γ.NoSlots] (hnp : Γ.NoProjLast) {t : GW hF M₀}
    {j : ℕ} {ι : VarSymb → VarSymb} (θ : Subst σ (ctxOf (glat t j))) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) (env : (ogmodel hF hT hO hM₀).Env Γ t)
    (hag : OGAgree hT hO hM₀ (.sub θ hθ hc (.nil _)) env) (hw : ∀ y X, Γ.wit y = some X → False) :
    env = Model.substEnv θ hθ hnp (ogcanonEnv hT hO hM₀ t j) := by
  refine Model.Env.ext' (fun v T hv => ?_) fun y X h => (hw y X h).elim
  have hlp := hnp v T hv
  have href : Γ.ref v = some T := (Ctx.ref_nonproj Γ hlp).trans hv
  rw [← Model.Env.ref_of_nonproj env hlp href hv, hag v T href,
    ← Model.Env.ref_of_nonproj (Model.substEnv θ hθ hnp (ogcanonEnv hT hO hM₀ t j)) hlp href hv,
    ← Model.interp_eta, ← Model.interp_subst θ hθ hc,
    interp_ogcanon _ (Model.Env.Agree.refl' _)]
  rfl

/-- Agreement into `□` along an arrow, for any path to its end. -/
theorem ogagree_boxPush_path {Γ : Ctx} {w : GW hF M₀} {k : ℕ} (C : GTr σ Γ (ctxOf (glat w k)))
    (env : (ogmodel hF hT hO hM₀).Env Γ w) (hag : OGAgree hT hO hM₀ C env) (t : GW hF M₀)
    (hR : GR w t) (P : List ℕ) (h : t.1 = nodeOf w.1 P) (hP : PathOk P) :
    OGAgree hT hO hM₀ (C.box.comp (ptrC hM₀ w t P h hP k)) (env.boxPush ⟨t, ⟨hR⟩⟩) := by
  obtain rfl := pathOf_of hR h
  exact ogagree_boxPush C env hag ⟨t, ⟨hR⟩⟩

/-- ⭐**Along an edge, the canonical environment pushed into `□` is the target's read through
    the edge.** -/
theorem ogcanon_boxPush_edge (s t : GW hF M₀) (c : ℕ) (h : t.1 = nodeOf s.1 [c]) (i : ℕ)
    (hR : GR s t) :
    (ogcanonEnv hT hO hM₀ s i).boxPush ⟨t, ⟨hR⟩⟩ =
      Model.substEnv (eS σ _ (fmapL hF M₀ t.1)) (ok_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i))
        (Ctx.noProjLast_boxIn _) (ogcanonEnv hT hO hM₀ t (glstg s t i)) := by
  have hag := ogagree_boxPush_path (.nil _) _
    (ogagree_canon (hT := hT) (hO := hO) (hM₀ := hM₀) s i) t hR [c] h pathOk_cons
  exact eq_substEnv_of_ogagree _ _ _ (coh_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)) _ hag
    (fun y _ h => by
      change (ctxOf (glat s i)).boxIn.wit y = _ at h
      rw [Ctx.boxIn_noWit] at h
      cases h)

/-- ⭐**Along a path, the `□` view satisfies a formula exactly when the end satisfies its
    translation.** -/
theorem ogsat_boxPush_path : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P)
    (hP : PathOk P) (i : ℕ) (hR : GR s t) (φ : WFF σ ((ctxOf (glat s i)).kView none) 0),
    (ogmodel hF hT hO hM₀).sat ((ogcanonEnv hT hO hM₀ s i).boxPush ⟨t, ⟨hR⟩⟩) φ ↔
      (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ t (pstg s t P h i))
        (pTrW hM₀ s t P h hP i φ)
  | s, t, [], h, hP, i, hR, φ => by
      obtain rfl : t = s := gw_eq h
      change _ ↔ (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ t i)
        (WFF.mono (glat_le_of_eq h i)
          (WFF.collapse (Ctx.collapses_boxIn_self hT _) Ctx.NoSlots.slots φ))
      rw [Model.sat_mono (env := ogcanonEnv hT hO hM₀ t i) (env' := ogcanonEnv hT hO hM₀ t i)
        (fun _ _ _ => rfl) _ (fun _ => og_witAgree _ _ _)]
      exact (Model.sat_collapse Ctx.NoSlots.slots (Model.Env.collapseAgree_self hT _) φ
        (fun _ => Model.Env.collapseOpt_self hT _ (ogcanonEnv_openedT t i)
          Ctx.NoSlots.slots)).symm
  | s, t, [c], h, _, i, hR, φ => by
      rw [ogcanon_boxPush_edge s t c h i hR]
      exact (Model.sat_subst _ _ (coh_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)) Ctx.NoSlots.slots
        Ctx.NoSlots.slots _ _ φ (fun _ _ => ogcanonEnv_openedT _ _)).symm
  | s, t, c :: c' :: P, h, _, i, hR, φ => by
      have hb := born_step h
      have e : GR s (stepW s c hb) := ⟨[c], pathOk_cons, rfl⟩
      have q : GR (stepW s c hb) t := ⟨c' :: P, pathOk_cons, h⟩
      have hθ := ok_eS_kView (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i)
      have hc := coh_eS_kView (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i)
      refine (Model.sat_shift_twoBox hF (ogcanonEnv hT hO hM₀ s i) Ctx.NoSlots.slots φ
        ⟨_, ⟨e⟩⟩ ⟨t, ⟨q⟩⟩).symm.trans ?_
      rw [ogcanon_boxPush_edge s (stepW s c hb) c rfl i e, ← Model.substEnv_box _ hθ]
      refine (Model.sat_subst _ _ (Subst.coh_box hθ hc) Ctx.NoSlots.slots Ctx.NoSlots.slots _ _
        _ (fun _ _ z _ _ hv => by cases hv)).symm.trans ?_
      exact ogsat_boxPush_path (stepW s c hb) t (c' :: P) h (pathOk_cons) _ q _

/-- ⭐**The `□` case**, given the truth lemma at the formula's translations along every path. -/
theorem og_boxCase (s : GW hF M₀) (i : ℕ) (χ : WFF σ ((ctxOf (glat s i)).kView none) 0)
    (H : ∀ (t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P),
      (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ t (pstg s t P h i))
        (pTrW hM₀ s t P h hP i χ) ↔ pTrW hM₀ s t P h hP i χ ∈ (gw hM₀ t).M (pstg s t P h i)) :
    (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ s i) (.box χ) ↔
      .box χ ∈ (gw hM₀ s).M i := by
  change (∀ a : GAcc hF M₀ s,
    (ogmodel hF hT hO hM₀).sat ((ogcanonEnv hT hO hM₀ s i).boxPush a) χ) ↔ _
  constructor
  · intro hsat
    by_contra hnot
    obtain ⟨t, ⟨c, hc⟩, -, hneg⟩ := glex hM₀ s i χ hnot
    have hR : GR s t := ⟨[c], pathOk_cons, hc⟩
    have h1 := (ogsat_boxPush_path s t [c] hc (pathOk_cons) i hR χ).mp (hsat ⟨t, ⟨hR⟩⟩)
    have h2 := (H t [c] hc pathOk_cons).mp h1
    exact ((gw hM₀ t).mcs _).neg_mem_iff.mp hneg h2
  · intro hmem a
    obtain ⟨t, ⟨hR⟩⟩ := a
    refine (ogsat_boxPush_path s t _ (pathOf_eq hR) (pathOf_ok hR) i hR χ).mpr ?_
    exact (H t _ (pathOf_eq hR) (pathOf_ok hR)).mpr
      (box_mem_path hM₀ s t _ (pathOf_eq hR) (pathOf_ok hR) i χ hmem)

/-! ## The identity case -/

/-- An identity name read at the content of its witness's η-expansion is the name. -/
theorem og_readAt_eta {w : BWorld σ} {x : VarSymb} (d : BWorld.IdName hT hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) :
    d.readAt hj (Term.eta x.content d.A (Ctx.ref_diaIn_content (d.decl hj))) =
      ⟨_, Term.eta (.root (.free d.c)) d.A (d.declName hj)⟩ :=
  (og_sig_readNames _ (Term.collapse_eta _ _ _ _)).trans ((Term.readNames_eta _ _ _ _).trans
    (Term.eta_congr (by rw [VarSymb.collapse_content_zero_opt hO,
      VarSymb.readNames_at_named (TCanon.nameAt_self x _)]) _ _ _))

/-- Along the empty path, an identity-present witness's content is its name. -/
theorem og_content_self {t : GW hF M₀} {y : VarSymb} (hp : BWorld.IdPres hT hO (gw hM₀ t) y)
    {j : ℕ} (hj : hp.name.i₀ ≤ j) (hx : ∃ X, (ctxOf (glat t j)).ref y = some (.VTypeDia X)) :
    ogden hT hO hM₀ t (max j hp.name.i₀) (Ctx.Le.refl _)
        (ogContent (s := t) (P := []) (h := rfl) hp hx
          (Term.eta y.content hp.name.A (Ctx.ref_diaIn_content (hp.name.decl hj)))).2 =
      ogden hT hO hM₀ t j (Ctx.Le.refl _)
        (Term.eta (.root (.free hp.name.c)) hp.name.A (hp.name.declName hj)) := by
  have e : ogContent (s := t) (P := []) (h := rfl) hp hx
      (Term.eta y.content hp.name.A (Ctx.ref_diaIn_content (hp.name.decl hj))) =
      ⟨_, Term.eta (.root (.free hp.name.c)) hp.name.A (hp.name.declName (le_max_right _ _))⟩ := by
    unfold ogContent
    simp only [pTrXK, Term.mono_eta]
    exact og_readAt_eta hp.name (le_max_right _ _)
  rw [ogden_sigma _ e,
    ← Term.mono_eta (gle hM₀ t (le_max_left j hp.name.i₀)) _ _ (hp.name.declName hj),
    ogden_mono]
  exact ogden_congr (Term.eta (.root (.free hp.name.c)) hp.name.A (hp.name.declName hj)) t
    (max j hp.name.i₀) j _ _

/-- ⭐**An identity-present witness has, at the world's own arrow, the value of its name**: its
    η-expansion's content kept along the empty path, collapsed and read at the name, is the
    name's η-expansion. -/
theorem og_selfContent {t : GW hF M₀} {y : VarSymb} (hp : BWorld.IdPres hT hO (gw hM₀ t) y)
    {j : ℕ} (hj : hp.name.i₀ ≤ j)
    (hm : (⟨t, ⟨grefl hT t⟩⟩ : GAcc hF M₀ t) ∈ ((ogmodel hF hT hO hM₀).posEval
      ((ogcanonEnv hT hO hM₀ t j).ref y (hp.name.decl hj))).1) :
    ((ogmodel hF hT hO hM₀).posEval ((ogcanonEnv hT hO hM₀ t j).ref y (hp.name.decl hj))).2
        ⟨_, hm⟩ =
      (ogcanonEnv hT hO hM₀ t j).ref (.root (.free hp.name.c)) (hp.name.declName hj) := by
  have hpq : (ogcanonEnv hT hO hM₀ t j).ref y (hp.name.decl hj) =
      ogtoDom hT hO hM₀ _ t (ogden hT hO hM₀ t j (Ctx.Le.refl _)
        (Term.eta y _ (hp.name.decl hj))) (ogdefinable_den _ _) :=
    ogagree_canon (hT := hT) (hO := hO) (hM₀ := hM₀) t j y _ (hp.name.decl hj)
  have hm' : (⟨t, ⟨grefl hT t⟩⟩ : GAcc hF M₀ t) ∈ ((ogmodel hF hT hO hM₀).posEval
      (ogtoDom hT hO hM₀ _ t (ogden hT hO hM₀ t j (Ctx.Le.refl _)
        (Term.eta y _ (hp.name.decl hj))) (ogdefinable_den _ _))).1 := by
    rw [← hpq]
    exact hm
  have hn : (ogcanonEnv hT hO hM₀ t j).ref (.root (.free hp.name.c)) (hp.name.declName hj) =
      ogtoDom hT hO hM₀ _ t (ogden hT hO hM₀ t j (Ctx.Le.refl _)
        (Term.eta (.root (.free hp.name.c)) _ (hp.name.declName hj))) (ogdefinable_den _ _) :=
    ogagree_canon (hT := hT) (hO := hO) (hM₀ := hM₀) t j (.root (.free hp.name.c)) _
      (hp.name.declName hj)
  refine (Model.posEval_snd_congr hpq ⟨_, hm⟩ hm').trans ?_
  rw [hn]
  refine ogtoDom_congr ?_ _ _
  refine (ogden_diatm_cont (Ctx.Le.refl _) y _ (Term.eta y.content _ _) t (grefl hT t) []
    rfl hm').trans ?_
  rw [Term.mono_eta]
  exact og_content_self hp hj _

/-- The world's own arrow is in a canonical possible address's extent exactly when the address
    is identity-present. -/
theorem og_refl_mem {t : GW hF M₀} {j : ℕ} {y : VarSymb} {X : VarType}
    (hr : (ctxOf (glat t j)).ref y = some (.VTypeDia X)) :
    (⟨t, ⟨grefl hT t⟩⟩ : GAcc hF M₀ t) ∈
        ((ogmodel hF hT hO hM₀).posEval ((ogcanonEnv hT hO hM₀ t j).ref y hr)).1 ↔
      BWorld.IdPres hT hO (gw hM₀ t) y := by
  rw [ogagree_canon (hT := hT) (hO := hO) (hM₀ := hM₀) t j y _ hr]
  exact ogden_diatm_mem (Ctx.Le.refl _) y _ (Term.eta y.content _ _) t (grefl hT t) [] rfl

/-- ⭐**The name sentence is true**: at a stage past the name, `y` is present at the world's own
    arrow with its content `≡` to the name. -/
theorem og_sat_nameSent {t : GW hF M₀} {y : VarSymb} (hp : BWorld.IdPres hT hO (gw hM₀ t) y)
    {j : ℕ} (hj : hp.name.i₀ ≤ j) :
    (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ t j)
      (TCanon.nameSent hT hO (hp.name.decl hj)
        (Term.eta (.root (.free hp.name.c)) hp.name.A (hp.name.declName hj))) := by
  have hxT := Ctx.witT_of hT hO (hp.name.decl hj)
  have hm := (og_refl_mem (hT := hT) (hO := hO) (hM₀ := hM₀) (hp.name.decl hj)).mpr hp
  have hd : ((ogcanonEnv hT hO hM₀ t j).witT y hxT).Dom := hm
  refine ⟨hp.name.A, hxT, hd, ?_⟩
  rw [Model.sat_eqH hO]
  have hop := ogcanonEnv_openedT (hT := hT) (hO := hO) (hM₀ := hM₀) t j
  rw [Model.interp_eta, Model.interp_mono (Model.Env.agree_optPushT _ hop hxT hd),
    Model.interp_eta]
  refine Eq.trans ?_ (og_selfContent hp hj hm)
  rw [Model.Env.ref_of_nonproj _ rfl _ (Ctx.optInT_content hxT)]
  change (if hv' : VarSymb.step y .at = .step y .at then _ else _) = _
  rw [dif_pos rfl]
  rfl

/-- ⭐**The identity case of the truth lemma**, given the truth lemma at the world below a size
    bound. -/
theorem og_identCase (n : ℕ) (t : GW hF M₀)
    (IH : ∀ (j : ℕ) (φ : WFF σ (ctxOf (glat t j)) 0), φ.size < n →
      ((ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ t j) φ ↔ φ ∈ (gw hM₀ t).M j))
    (i : ℕ) {y : VarSymb} (hy : ∃ X, (ctxOf (glat t i)).witK .ident y = some X)
    (χ : WFF σ ((ctxOf (glat t i)).optInT y) 0) (hχ : χ.size < n) :
    (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ t i) (.optx hO .ident y hy χ) ↔
      .optx hO .ident y hy χ ∈ (gw hM₀ t).M i := by
  obtain ⟨X, hyT⟩ := hy
  obtain ⟨-, -, hr⟩ := Ctx.witT_spec hyT
  by_cases hs : BWorld.IdPres hT hO (gw hM₀ t) y
  swap
  · constructor
    · rintro ⟨X', h', hd, -⟩
      obtain rfl : X' = X := by
        have h₁ := (Ctx.witT_spec h').2.2
        rw [hr] at h₁
        cases h₁
        rfl
      exact (hs ((og_refl_mem hr).mp hd)).elim
    · intro hmem
      refine (hs ⟨i, X, hr, BWorld.mem_of_provable (Δ := [_])
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hmem) ⟨?_⟩⟩).elim
      exact Proof.K_opt hO .ident y ⟨X, hyT⟩ (Δ₁ := []) (Δ₂ := []) (φ := .top) (ψ := χ)
        .top_intro
  -- `y` is present here: read its identity view at the name
  have hK : i ≤ i ⊔ hs.name.i₀ := le_sup_left
  have hle := (gw hM₀ t).le hK
  have hrK : ((gw hM₀ t).ctx (i ⊔ hs.name.i₀)).ref y = some (.VTypeDia X) := hle.ref hr
  have hXA : X = hs.name.A := by
    have h₁ := hs.name.decl (le_sup_right : hs.name.i₀ ≤ i ⊔ hs.name.i₀)
    rw [hrK] at h₁
    cases h₁
    rfl
  subst hXA
  have hc' := ctxOf_fresh (l := glat t (i ⊔ hs.name.i₀)) le_rfl
  have hfree := ctxOf_noTopAt (glat t (i ⊔ hs.name.i₀))
  set tm := Term.eta (σ := σ) (.root (.free hs.name.c)) hs.name.A
    (hs.name.declName le_sup_right)
  set χK := WFF.mono (hle.optInT y) χ
  have hns := og_sat_nameSent (hT := hT) (hO := hO) (hM₀ := hM₀) hs
    (le_sup_right : hs.name.i₀ ≤ i ⊔ hs.name.i₀)
  have hnsm : TCanon.nameSent hT hO (hs.name.decl le_sup_right) tm ∈
      (gw hM₀ t).M (i ⊔ hs.name.i₀) := by
    have h₀ := (BWorld.mem_lift (w := gw hM₀ t) (le_sup_right : hs.name.i₀ ≤ i ⊔ hs.name.i₀)).mp
      hs.name.nameSent_mem
    rw [og_nameSent_mono, Term.mono_eta] at h₀
    exact h₀
  have hxT := Ctx.witT_of hT hO (hs.name.decl (le_sup_right : hs.name.i₀ ≤ i ⊔ hs.name.i₀))
  set Φt := WFF.instantiate Ctx.NoSlots.slots tm
    (TCanon.readSlot hT hO hfree (hs.name.decl le_sup_right) hc' χK) with hΦt
  have hsz : Φt.size < n := by
    simp only [hΦt, TCanon.readSlot, WFF.bindFree, WFF.renameRoot, WFF.size_instantiate,
      WFF.size_subst, WFF.size_readNames, χK, WFF.size_mono]
    exact hχ
  have hpre : ∀ φ : WFF σ (ctxOf (glat t (i ⊔ hs.name.i₀))) 0,
      (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ t (i ⊔ hs.name.i₀)) φ →
      ∀ ψ ∈ [TCanon.nameSent hT hO (hs.name.decl le_sup_right) tm, φ],
        (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ t (i ⊔ hs.name.i₀)) ψ := by
    intro φ hφ ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hψ
    · exact hns
    · rw [List.mem_singleton.mp hψ]
      exact hφ
  have hmpre : ∀ φ : WFF σ (ctxOf (glat t (i ⊔ hs.name.i₀))) 0,
      φ ∈ (gw hM₀ t).M (i ⊔ hs.name.i₀) →
      ∀ ψ ∈ [TCanon.nameSent hT hO (hs.name.decl le_sup_right) tm, φ],
        ψ ∈ (gw hM₀ t).M (i ⊔ hs.name.i₀) := by
    intro φ hφ ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hψ
    · exact hnsm
    · rw [List.mem_singleton.mp hψ]
      exact hφ
  calc (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ t i) (.optx hO .ident y ⟨_, hyT⟩ χ)
      ↔ (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ t (i ⊔ hs.name.i₀))
          (.optx hO .ident y ⟨_, hxT⟩ χK) :=
        (Model.sat_mono (ogcanonEnv_le t hK) (.optx hO .ident y ⟨_, hyT⟩ χ)
          (fun _ => og_witAgree _ _ _)).symm
    _ ↔ (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ t (i ⊔ hs.name.i₀)) Φt :=
        ⟨fun h => og_sound (TCanon.optT_named hT hO hfree (hs.name.decl le_sup_right) hc' χK tm)
            (hpre _ h),
          fun h => og_sound (TCanon.named_optT hT hO hfree (hs.name.decl le_sup_right) hc' χK tm)
            (hpre _ h)⟩
    _ ↔ Φt ∈ (gw hM₀ t).M (i ⊔ hs.name.i₀) := IH _ _ hsz
    _ ↔ .optx hO .ident y ⟨_, hxT⟩ χK ∈ (gw hM₀ t).M (i ⊔ hs.name.i₀) :=
        ⟨fun h => BWorld.mem_of_provable (w := gw hM₀ t) (i := i ⊔ hs.name.i₀)
            (φ := .optx hO .ident y ⟨_, hxT⟩ χK) (hmpre _ h) ⟨by
              rw [hΦt]
              exact TCanon.named_optT hT hO hfree (hs.name.decl le_sup_right) hc' χK tm⟩,
          fun h => BWorld.mem_of_provable (w := gw hM₀ t) (i := i ⊔ hs.name.i₀) (φ := Φt)
            (hmpre _ h) ⟨by
              rw [hΦt]
              exact TCanon.optT_named hT hO hfree (hs.name.decl le_sup_right) hc' χK tm⟩⟩
    _ ↔ .optx hO .ident y ⟨_, hyT⟩ χ ∈ (gw hM₀ t).M i := by
        rw [BWorld.mem_lift (w := gw hM₀ t) hK]
        exact Iff.rfl

/-! ## The truth lemma -/

/-- The truth lemma for atoms. -/
theorem relSat_ogcanon : ∀ {Γ : Ctx} {n : ℕ} (ρ : Rel σ Γ n) {s : GW hF M₀} {i : ℕ}
    {e : Γ.Le (ctxOf (glat s i))} {env : (ogmodel hF hT hO hM₀).Env Γ s},
    Model.Env.Agree e env (ogcanonEnv hT hO hM₀ s i) →
    ∀ (args : Fin n → (gw hM₀ s).D) (ts : Fin n → Term σ Γ .Var .var),
      (∀ k, args k = (gw hM₀ s).cls i (Term.mono e (ts k))) →
      (Model.relSat env ρ args ↔
        WFF.mono e (.atom ((Spine.ofFn ts).fillR ρ)) ∈ (gw hM₀ s).M i)
  | _, _, .R ⟨r, rfl⟩, s, i, e, _, _, args, ts, hts => by
      change (gw hM₀ s).canonRel r (fun k => args (Fin.cast rfl k)) ↔ _
      rw [WFF.mono_fillR, Spine.mono_ofFn,
        show (fun k => args (Fin.cast rfl k)) = fun k => (gw hM₀ s).cls i (Term.mono e (ts k)) from
          funext fun k => hts k,
        BWorld.canonRel_cls]
      rfl
  | _, _, .eval ρ t, s, i, e, env, hag, args, ts, hts => by
      change Model.relSat env ρ (Fin.cons (Model.interp env t) args) ↔ _
      have h0 : Model.interp env t = (gw hM₀ s).cls i (Term.mono e t) :=
        (interp_ogcanon t hag).trans (ogden_var_mono e t)
      rw [relSat_ogcanon ρ hag (Fin.cons (Model.interp env t) args) (Fin.cons t ts)
        (fun k => by cases k using Fin.cases <;> simp [h0, hts]), Spine.ofFn_cons]
      rfl

theorem ogtruth_lt :
    ∀ (n : ℕ) (s : GW hF M₀) (i : ℕ) (φ : WFF σ (ctxOf (glat s i)) 0), φ.size < n →
    ((ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ s i) φ ↔ φ ∈ (gw hM₀ s).M i)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, s, i, φ, hφ => by
      cases φ with
      | atom ρ =>
          change Model.relSat (ogcanonEnv hT hO hM₀ s i) ρ Fin.elim0 ↔ _
          rw [relSat_ogcanon ρ (Model.Env.Agree.refl' _) Fin.elim0 Fin.elim0 (fun k => k.elim0)]
          change WFF.mono (Ctx.Le.refl _) (.atom ρ) ∈ (gw hM₀ s).M i ↔ _
          rw [WFF.mono_refl]
      | eq t u =>
          change Model.interp (ogcanonEnv hT hO hM₀ s i) t =
            Model.interp (ogcanonEnv hT hO hM₀ s i) u ↔ _
          rw [interp_ogcanon t (Model.Env.Agree.refl' _),
            interp_ogcanon u (Model.Env.Agree.refl' _)]
          change ogden hT hO hM₀ s i (Ctx.Le.refl _) t = ogden hT hO hM₀ s i (Ctx.Le.refl _) u ↔ _
          rw [ogden_var_cls, ogden_var_cls, BWorld.cls_eq_iff (le_refl i) (le_refl i)]
          change WFF.eq (Term.mono ((gw hM₀ s).le (le_refl i)) t)
            (Term.mono ((gw hM₀ s).le (le_refl i)) u) ∈ (gw hM₀ s).M i ↔ _
          rw [Term.mono_refl, Term.mono_refl]
      | top => exact ⟨fun _ => ((gw hM₀ s).mcs i).top_mem, fun _ => trivial⟩
      | bot => exact ⟨False.elim, fun h => ((gw hM₀ s).mcs i).bot_not_mem h⟩
      | here _ _ _ hO'' => exact (og_absurd hO hO'').elim
      | back hB _ _ _ => exact (og_absurd hO (ModalSys.noOpt_of_BStrong hB)).elim
      | retS hB _ _ _ => exact (og_absurd hO (ModalSys.noOpt_of_BStrong hB)).elim
      | retxS hB _ _ _ _ _ => exact (og_absurd hO (ModalSys.noOpt_of_BStrong hB)).elim
      | link hV _ _ _ => exact (og_absurd hO (ModalSys.noOpt_of_Five hV)).elim
      | linkx hV _ _ _ _ _ => exact (og_absurd hO (ModalSys.noOpt_of_Five hV)).elim
      | optx hO' k y hy χ =>
          have hχs : χ.size < n := by simp only [WFF.size] at hφ; omega
          cases k
          case ident =>
            exact og_identCase n s (fun j ψ hψ => ogtruth_lt n s j ψ hψ) i hy χ hχs
          obtain ⟨X, h⟩ := hy
          exact absurd (show (ctxOf (glat s i)).wit y = some X from h)
            (by rw [ctxOf_wit]; exact nofun)
      | and φ ψ =>
          have h₁ : φ.size < n := by simp only [WFF.size] at hφ; omega
          have h₂ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          change _ ∧ _ ↔ _
          rw [ogtruth_lt n s i φ h₁, ogtruth_lt n s i ψ h₂, ((gw hM₀ s).mcs i).and_mem_iff]
      | or φ ψ =>
          have h₁ : φ.size < n := by simp only [WFF.size] at hφ; omega
          have h₂ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          change _ ∨ _ ↔ _
          rw [ogtruth_lt n s i φ h₁, ogtruth_lt n s i ψ h₂, ((gw hM₀ s).mcs i).or_mem_iff]
      | imp φ ψ =>
          have h₁ : φ.size < n := by simp only [WFF.size] at hφ; omega
          have h₂ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          change (_ → _) ↔ _
          rw [ogtruth_lt n s i φ h₁, ogtruth_lt n s i ψ h₂, ((gw hM₀ s).mcs i).imp_mem_iff]
      | all A ψ =>
          have hψ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          change (∀ o : (ogframe hF hT hO hM₀).Dom A s,
            (ogmodel hF hT hO hM₀).sat ((ogcanonEnv hT hO hM₀ s i).extend (.bnd 0) o) ψ) ↔ _
          constructor
          · intro hsat
            by_contra hnot
            obtain ⟨i', hi, a, t, hmem⟩ :=
              (gw hM₀ s).allW (((gw hM₀ s).mcs i).neg_mem_iff.mpr hnot)
            have hs₁ := (Model.sat_mono (Model.Env.extend_agree (ogcanonEnv_le s hi) (.bnd 0)
              (Model.interp (ogcanonEnv hT hO hM₀ s i') t)) ψ
              (fun _ => og_witAgree_ins _ _ _)).mpr (hsat _)
            have hs₂ := (Model.sat_instantiate (ogcanonEnv hT hO hM₀ s i')
              (Ctx.Presented.noProjLast _) Ctx.NoSlots.slots t _
              (fun _ _ => ogcanonEnv_openedT _ _)).mpr hs₁
            have hs₃ := (ogtruth_lt n s i' _
              (by rw [WFF.size_instantiate, WFF.size_mono]; exact hψ)).mp hs₂
            exact (((gw hM₀ s).mcs i').neg_mem_iff.mp hmem) hs₃
          · intro hmem o
            obtain ⟨i', a, t', ht'⟩ := ogdefinable_fromDom hT hO hM₀ A s o
            have hK : i ≤ i ⊔ i' := le_sup_left
            have hK' : i' ≤ i ⊔ i' := le_sup_right
            have hinst : WFF.instantiate Ctx.NoSlots.slots ((gw hM₀ s).liftT hK' t')
                (WFF.mono (((gw hM₀ s).le hK).insert (.bnd 0) A) ψ) ∈ (gw hM₀ s).M (i ⊔ i') :=
              BWorld.mem_of_provable
                (Δ := [WFF.all A (WFF.mono (((gw hM₀ s).le hK).insert (.bnd 0) A) ψ)])
                (fun χ hχ => by
                  rw [List.mem_singleton.mp hχ]
                  exact (BWorld.mem_lift hK).mp hmem)
                ⟨Proof.all_elim A ((gw hM₀ s).liftT hK' t') (Proof.lookup List.mem_cons_self)⟩
            have hs := (ogtruth_lt n s (i ⊔ i') _
              (by rw [WFF.size_instantiate, WFF.size_mono]; exact hψ)).mpr hinst
            have hs₁ := (Model.sat_instantiate (ogcanonEnv hT hO hM₀ s (i ⊔ i'))
              (Ctx.Presented.noProjLast _) Ctx.NoSlots.slots ((gw hM₀ s).liftT hK' t') _
              (fun _ _ => ogcanonEnv_openedT _ _)).mp hs
            rw [oginterp_lift ht' hK'] at hs₁
            exact (Model.sat_mono (Model.Env.extend_agree (ogcanonEnv_le s hK) (.bnd 0) o)
              ψ (fun _ => og_witAgree_ins _ _ _)).mp hs₁
      | ex A ψ =>
          have hψ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          change (∃ o : (ogframe hF hT hO hM₀).Dom A s,
            (ogmodel hF hT hO hM₀).sat ((ogcanonEnv hT hO hM₀ s i).extend (.bnd 0) o) ψ) ↔ _
          constructor
          · rintro ⟨o, hsat⟩
            obtain ⟨i', a, t', ht'⟩ := ogdefinable_fromDom hT hO hM₀ A s o
            have hK : i ≤ i ⊔ i' := le_sup_left
            have hK' : i' ≤ i ⊔ i' := le_sup_right
            have hs₁ := (Model.sat_mono (Model.Env.extend_agree (ogcanonEnv_le s hK) (.bnd 0) o)
              ψ (fun _ => og_witAgree_ins _ _ _)).mpr hsat
            rw [← oginterp_lift ht' hK'] at hs₁
            have hs₂ := (Model.sat_instantiate (ogcanonEnv hT hO hM₀ s (i ⊔ i'))
              (Ctx.Presented.noProjLast _) Ctx.NoSlots.slots ((gw hM₀ s).liftT hK' t') _
              (fun _ _ => ogcanonEnv_openedT _ _)).mpr hs₁
            have hmemK := (ogtruth_lt n s (i ⊔ i') _
              (by rw [WFF.size_instantiate, WFF.size_mono]; exact hψ)).mp hs₂
            exact (BWorld.mem_lift hK).mpr (BWorld.mem_of_provable
              (Δ := [WFF.instantiate Ctx.NoSlots.slots ((gw hM₀ s).liftT hK' t')
                (WFF.mono (((gw hM₀ s).le hK).insert (.bnd 0) A) ψ)])
              (fun χ hχ => by
                rw [List.mem_singleton.mp hχ]
                exact hmemK)
              ⟨Proof.ex_intro A ((gw hM₀ s).liftT hK' t') (Proof.lookup List.mem_cons_self)⟩)
          · intro hmem
            obtain ⟨i', hi, a, t, hmem'⟩ := (gw hM₀ s).exW_term hmem
            refine ⟨Model.interp (ogcanonEnv hT hO hM₀ s i') t, ?_⟩
            have hs := (ogtruth_lt n s i' _
              (by rw [WFF.size_instantiate, WFF.size_mono]; exact hψ)).mpr hmem'
            have hs₁ := (Model.sat_instantiate (ogcanonEnv hT hO hM₀ s i')
              (Ctx.Presented.noProjLast _) Ctx.NoSlots.slots t _
              (fun _ _ => ogcanonEnv_openedT _ _)).mp hs
            exact (Model.sat_mono (Model.Env.extend_agree (ogcanonEnv_le s hi) (.bnd 0) _)
              ψ (fun _ => og_witAgree_ins _ _ _)).mp hs₁
      | box χ =>
          have hχs : χ.size < n := by simp only [WFF.size] at hφ; omega
          exact og_boxCase s i χ fun t P h hP =>
            ogtruth_lt n t _ _ (by rw [size_pTrW]; exact hχs)
      | dia x hx χ =>
          -- through the bridge: `◇_x χ` is `¬□¬◇⁰ᵀ_{x.keep} χ`
          have hχs : χ.size < n := by simp only [WFF.size] at hφ; omega
          have hk : ModalSys.keepOpt = true := by
            simp [ModalSys.keepOpt, ModalSys.keepOnly, hT, hF, hO]
          have hbr := WFF.diaOpt_ident hO hk x hx χ
          set Φ := WFF.optx hO .ident (.step x .keep) (Ctx.boxIn_witT_keep hk hx)
            (WFF.mono (Ctx.le_diaIn_optInT hk (ctxOf (glat s i)) x) χ) with hΦ
          have hsat : (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ s i) (.dia x hx χ) ↔
              (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ s i) (WFF.box Φ.neg).neg := by
            rw [← hbr]
            exact ⟨fun h => og_sound (Proof.dia_opt hO x hx (Proof.lookup List.mem_cons_self))
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact h),
              fun h => og_sound (Proof.opt_dia hO x hx (Proof.lookup List.mem_cons_self))
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact h)⟩
          have hmem : .dia x hx χ ∈ (gw hM₀ s).M i ↔ (WFF.box Φ.neg).neg ∈ (gw hM₀ s).M i := by
            rw [← hbr]
            exact ⟨fun h => BWorld.mem_of_provable (Δ := [_])
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact h)
                ⟨Proof.dia_opt hO x hx (Proof.lookup List.mem_cons_self)⟩,
              fun h => BWorld.mem_of_provable (Δ := [_])
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact h)
                ⟨Proof.opt_dia hO x hx (Proof.lookup List.mem_cons_self)⟩⟩
          have hbox := og_boxCase s i Φ.neg fun t P h hP => by
            rw [pTrW_neg]
            obtain ⟨y', hy', ψ', e, hsz⟩ := pTrW_ident hM₀ s t P h hP i hO _
              (Ctx.boxIn_witT_keep hk hx)
              (WFF.mono (Ctx.le_diaIn_optInT hk (ctxOf (glat s i)) x) χ)
            rw [e]
            exact not_congr (og_identCase n t (fun j ψ hψ => ogtruth_lt n t j ψ hψ) _ hy' ψ'
              (by rw [hsz, WFF.size_mono]; exact hχs)) |>.trans
                ((gw hM₀ t).mcs _).neg_mem_iff.symm
          rw [hsat, hmem, ((gw hM₀ s).mcs i).neg_mem_iff, ← hbox]
          exact Iff.rfl

/-- ⭐**The truth lemma** for the `◇⁰` canonical model on the growing tree. -/
theorem ogtruth (s : GW hF M₀) (i : ℕ) (φ : WFF σ (ctxOf (glat s i)) 0) :
    (ogmodel hF hT hO hM₀).sat (ogcanonEnv hT hO hM₀ s i) φ ↔ φ ∈ (gw hM₀ s).M i :=
  ogtruth_lt (φ.size + 1) s i φ (Nat.lt_succ_self _)

end GArrow

end V12M
