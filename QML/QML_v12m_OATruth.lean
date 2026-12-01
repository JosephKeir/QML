import QML.QML_v12m_OATerm
import QML.QML_v12m_Completeness
import QML.QML_v12m_SemEqH

/-!
# QML v12m — the model for K4 and KD4 with `◇⁰`: the truth lemma

As `OGTruth`, with arrow witnesses (docs §12.57, step 4):
* ⭐Along one edge the canonical environment pushed into `□` **is** the target's read through the
  edge along `eSW` (`oacanon_boxPush_edge`) — on witnesses too: a possible address read along the
  edge is present exactly when its witness root is, with the root's name as content
  (`oa_posPart_edge`).  So along a path the `□` view satisfies a formula exactly when the end
  satisfies its translation (⭐`oasat_boxPush_path`).
* ⭐`oa_arrowCase`, `◇⁰_y χ` at a witness root: where the arrow witness is present, its view is read
  at the name (`TCanon.opt_namedD`, `TCanon.named_optD`), the semantic side by soundness, the name
  sentence true in the canonical environment (`oa_sat_nameSent`).  Where it is not, both sides are
  false.
* `◇_x χ` **through the bridge**: `◇_x χ` is `¬□¬◇⁰_x χ` (`diaOpt_arrow`), so no `◇_x` child is
  needed — the `□` case for `¬◇⁰_x χ`, whose translations along paths are arrow formulas
  (`pTrWA_arrow`) of the body's size, so `oa_arrowCase` decides them.
* ⭐`oatruth`: the truth lemma.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable {hwa : ModalSys.arrowWit = true} {hM₀ : Theory.IsMCS M₀}

omit [Countable σ.FuncSyms] [Countable σ.RelSyms] in
theorem oa_sig_readNamesD {ν : VarSymb → Option VarSymb} {k : ℕ} {Γ₁ Γ₂ : Ctx}
    (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) {T : VarType} {p q : Σ b : Ann T, Term σ Γ₁ T b}
    (e : p = q) :
    (⟨_, Term.readNamesD h p.2⟩ : Σ b, Term σ Γ₂ T b) = ⟨_, Term.readNamesD h q.2⟩ := by
  subst e
  rfl


/-! ## The canonical environments -/

variable (hF hwa hM₀) in
/-- The model is a model proper: its `Ind` is equality. -/
theorem oa_indInv : (oamodel hF hwa hM₀).IndInvariant :=
  Model.indInvariant_of_eq (fun _ _ h => h)
    fun hS => (oa_absurd hwa (ModalSys.noOpt_of_BStrong hS)).elim

/-- A world's language declares no identity reading, so its canonical environment respects its
    identity contents, vacuously. -/
theorem oacanonEnv_openedT (s : GW hF M₀) (i : ℕ) : (oacanonEnv hwa hM₀ s i).OpenedT :=
  fun z _ _ hv => (ctxOfE_noTopAt _ z _ hv).elim

/-- ⭐**Soundness at a canonical environment.** -/
theorem oa_sound {s : GW hF M₀} {j : ℕ} {Δ : List (WFF σ (ctxOfE (glat s j)) 0)}
    {φ : WFF σ (ctxOfE (glat s j)) 0} (p : Proof σ _ Δ φ)
    (hΔ : ∀ ψ ∈ Δ, (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ s j) ψ) :
    (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ s j) φ :=
  Model.soundness p (oamodel hF hwa hM₀) (oa_indInv hF hwa hM₀) (oacanonEnv hwa hM₀ s j)
    (Ctx.Presented.tame _) (Ctx.Presented.noProjLast _) (oacanonEnv_openedT s j) hΔ

/-- The canonical environment at a later stage agrees with the one at an earlier stage. -/
theorem oacanonEnv_le (s : GW hF M₀) {i j : ℕ} (hij : i ≤ j) :
    Model.Env.Agree ((gw hM₀ s).le hij) (oacanonEnv hwa hM₀ s i) (oacanonEnv hwa hM₀ s j) :=
  fun v T hv => oatoDom_congr (by
    rw [show Term.eta (σ := σ) v T _ = Term.mono ((gw hM₀ s).le hij) (Term.eta v T _) from
      (Term.mono_eta _ v T _).symm, oaden_mono]
    exact oaden_congr _ _ _ _ _ _) _ _

/-- A witness root's canonical value depends only on the root. -/
theorem oacanonWit_congr {s : GW hF M₀} {i : ℕ} {y y' : VarSymb} {X : VarType} (e : y = y')
    (hy : (ctxOfE (glat s i)).wit y = some X) (hy' : (ctxOfE (glat s i)).wit y' = some X) :
    oacanonWit hwa hM₀ s i y X hy = oacanonWit hwa hM₀ s i y' X hy' := by
  subst e
  rfl

/-- ⭐**The witnesses agree across stages**: presence is stage-free, and the name's denotation
    does not depend on the stage. -/
theorem oacanonEnv_witAgree (s : GW hF M₀) {i j : ℕ} (hij : i ≤ j) :
    Model.Env.WitAgree ((gw hM₀ s).le hij) (oacanonEnv hwa hM₀ s i) (oacanonEnv hwa hM₀ s j) :=
  fun y X hy => Part.ext' Iff.rfl fun h₁ h₂ => by
    obtain rfl : h₁ = h₂ := rfl
    refine oatoDom_congr ?_ _ _
    have hK : max i h₁.name.i₀ ≤ max j h₁.name.i₀ := max_le_max hij le_rfl
    rw [show Term.eta (σ := σ) (.root (.free h₁.name.c)) X
        (oacanonWit_ref (hwa := hwa) ((gw hM₀ s).le hij |>.wit _ _ hy) h₁.name) =
      Term.mono (gle hM₀ s hK) (Term.eta (.root (.free h₁.name.c)) X
        (oacanonWit_ref (hwa := hwa) hy h₁.name)) from (Term.mono_eta _ _ X _).symm,
      oaden_mono]
    exact oaden_congr _ _ _ _ _ _

/-- … and into a binder. -/
theorem oacanonEnv_witAgree_ins (s : GW hF M₀) {i j : ℕ} (hij : i ≤ j) (r : Root)
    {A : VarType} (o : (oaframe hF hwa hM₀).Dom A s) (o' : (oaframe hF hwa hM₀).Dom A s) :
    Model.Env.WitAgree (((gw hM₀ s).le hij).insert r A) ((oacanonEnv hwa hM₀ s i).extend r o)
      ((oacanonEnv hwa hM₀ s j).extend r o') :=
  fun y X hy => oacanonEnv_witAgree s hij y X (Ctx.insert_wit_some hy)

/-- A denotable object is the value of a term at a later stage. -/
theorem oainterp_lift {A : VarType} {s : GW hF M₀} {i i' : ℕ} {a : Ann A}
    {t' : Term σ (ctxOfE (glat s i')) A a} {o : (oaframe hF hwa hM₀).Dom A s}
    (ht' : oaden hwa hM₀ s i' (Ctx.Le.refl _) t' = oafromDom hwa hM₀ A s o) (hK : i' ≤ i) :
    Model.interp (oacanonEnv hwa hM₀ s i) ((gw hM₀ s).liftT hK t') = o :=
  (interp_oacanon _ (Model.Env.Agree.refl' _)).trans
    ((oatoDom_congr ((oaden_mono _ t' s _ _).trans ((oaden_congr t' s _ i' _ _).trans ht')) _
      _).trans (oatoDom_fromDom hwa hM₀ A s o))

/-! ## One edge: values and witnesses -/

/-- An environment agreeing with a substitution's chain has the substituted canonical
    environment's values. -/
theorem val_substEnv_of_oaagree {Γ : Ctx} [Γ.NoSlots] (hnp : Γ.NoProjLast) {t : GW hF M₀}
    {j : ℕ} {ι : VarSymb → VarSymb} (θ : Subst σ (ctxOfE (glat t j))) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) (env : (oamodel hF hwa hM₀).Env Γ t)
    (hag : OAAgree hwa hM₀ (.sub θ hθ hc (.nil _)) env) (v : VarSymb) (T : VarType)
    (hv : Γ v = some T) :
    env v T hv = Model.substEnv θ hθ hnp (oacanonEnv hwa hM₀ t j) v T hv := by
  have hlp := hnp v T hv
  have href : Γ.ref v = some T := (Ctx.ref_nonproj Γ hlp).trans hv
  rw [← Model.Env.ref_of_nonproj env hlp href hv, hag v T href,
    ← Model.Env.ref_of_nonproj (Model.substEnv θ hθ hnp (oacanonEnv hwa hM₀ t j)) hlp href hv,
    ← Model.interp_eta, ← Model.interp_subst θ hθ hc,
    interp_oacanon _ (Model.Env.Agree.refl' _)]
  rfl

/-- Along one edge the arrow witness of a possible address is a witness root of its content
    type. -/
theorem awt_wit_edge (hwa : ModalSys.arrowWit = true) (hM₀ : Theory.IsMCS M₀) {s t : GW hF M₀}
    {c : ℕ} (h : t.1 = nodeOf s.1 [c]) (i : ℕ) {y : VarSymb} {X : VarType}
    (hr : (ctxOfE (glat s i)).ref y = some (.VTypeDia X)) :
    (ctxOfE (glat t (glstg s t i))).wit (awt s t [c] h y) = some X := by
  have hwx := boxIn_wit_of hwa hr
  have e : VarSymb.root (.free (fwitL hF M₀ t.1 y)) =
      eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1) y :=
    (cohA hwa hM₀ ⟨c, h⟩ i).wit (oaO hwa) y X hwx [] (WitE.lands_nil rfl) (by up_free)
  change (ctxOfE (glat t (glstg _ t i))).wit
    (eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1) y) = some X
  rw [← e]
  exact gwitOk hM₀ ⟨c, h⟩ (lkd_none hM₀ hwa ⟨c, h⟩) i y X hwx

/-- ⭐**Along one edge a possible address's η-expansion, translated into the arrow view and read at
    the name, is the name.** -/
theorem oaContent_eta_edge {s t : GW hF M₀} {c : ℕ} {h : t.1 = nodeOf s.1 [c]} {y : VarSymb}
    (hm : OAMem hwa hM₀ s t [c] h y) {i : ℕ} {X : VarType}
    (hr : (ctxOfE (glat s i)).ref y = some (.VTypeDia X)) :
    oaContent hwa hm pathOk_cons ⟨X, hr⟩ (Term.eta y.content X (Ctx.ref_diaIn_content hr)) =
      ⟨_, Term.eta (.root (.free hm.name.c)) X
        (oacanonWit_ref (hwa := hwa) (awt_wit_edge hwa hM₀ h i hr) hm.name)⟩ := by
  have hO := oaO hwa
  have hk := (ModalSys.arrowWit_iff.mp hwa).2
  have hz := Ctx.ref_optIn_content (awt_wit_edge hwa hM₀ h i hr)
  have hat : ((eSW σ (ctxOfE (glat t (glstg s t i))) (fmapL hF M₀ t.1) (fwitL hF M₀ t.1)).optIn
      y (eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1) y)).at (.step y .dia) =
      .ren (.step (eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1) y) .dia) := by
    rw [Subst.at_nonproj _ rfl, Subst.optIn_content]
    rfl
  have e1 : pTrXA hwa hM₀ s t [c] h pathOk_cons i y ⟨X, hr⟩
      (Term.eta y.content X (Ctx.ref_diaIn_content hr)) =
      ⟨_, Term.eta (.step (awt s t [c] h y) .dia) X hz⟩ := by
    change (⟨_, Term.subst _ _ _ _ (Term.mono _ (Term.eta y.content X _))⟩ :
      Σ b, Term σ _ X b) = _
    rw [Term.mono_eta]
    refine (sig_subst _ _ _ (Term.eta_congr (VarSymb.content_dia hk) X _
      (Ctx.ref_optIn_content (boxIn_wit_of hwa hr)))).trans ?_
    exact Term.subst_eta_renAt _ _ _ X _ _ _ hz hat
  unfold oaContent
  rw [e1]
  simp only [BWorld.ArrName.readAt]
  rw [Term.mono_eta]
  exact (Term.readNamesD_eta _ _ X _).trans
    (Term.eta_congr (VarSymb.readNamesD_dia_named (TCanon.nameAt_self _ _)) X _ _)

/-- ⭐**A possible address read along one edge is its witness root's canonical value**: present
    exactly when the arrow witness is (the extent's definition), with the name as content. -/
theorem oa_posPart_edge (s t : GW hF M₀) (c : ℕ) (h : t.1 = nodeOf s.1 [c]) (i : ℕ)
    (hR : GR s t) {y : VarSymb} {X : VarType}
    (hr : (ctxOfE (glat s i)).ref y = some (.VTypeDia X)) :
    Model.posPart (M := oamodel hF hwa hM₀) ((oacanonEnv hwa hM₀ s i).ref y hr) ⟨t, ⟨hR⟩⟩ =
      oacanonWit hwa hM₀ t (glstg s t i) (awt s t [c] h y) X (awt_wit_edge hwa hM₀ h i hr) := by
  rw [oaagree_canon (hwa := hwa) (hM₀ := hM₀) s i y _ hr]
  refine Part.ext' ?_ fun h₁ h₂ => ?_
  · exact oaden_diatm_mem (hwa := hwa) (Ctx.Le.refl _) y ⟨X, hr⟩
      (Term.eta y.content X (Ctx.ref_diaIn_content hr)) t hR [c] h
  · change oatoDom hwa hM₀ X t ((oaden hwa hM₀ s i (Ctx.Le.refl _)
      (Term.diatm y ⟨X, hr⟩ (Term.eta y.content X (Ctx.ref_diaIn_content hr)))).c
        ⟨⟨t, ⟨hR⟩⟩, h₁⟩) _ = _
    refine oatoDom_congr ?_ _ _
    refine (oaden_diatm_cont (Ctx.Le.refl _) y ⟨X, hr⟩
      (Term.eta y.content X (Ctx.ref_diaIn_content hr)) t hR [c] h pathOk_cons h₁).trans ?_
    rw [Term.mono_eta]
    exact oaden_sigma _ (oaContent_eta_edge _ hr)

/-- Agreement into `□` along an arrow, for any path to its end. -/
theorem oaagree_boxPush_path {Γ : Ctx} {w : GW hF M₀} {k : ℕ} (C : GTr σ Γ (ctxOfE (glat w k)))
    (env : (oamodel hF hwa hM₀).Env Γ w) (hag : OAAgree hwa hM₀ C env) (t : GW hF M₀)
    (hR : GR w t) (P : List ℕ) (h : t.1 = nodeOf w.1 P) (hP : PathOk P) :
    OAAgree hwa hM₀ (C.box.comp (ptrCA hwa hM₀ w t P h hP k)) (env.boxPush ⟨t, ⟨hR⟩⟩) := by
  obtain rfl := pathOf_of hR h
  exact oaagree_boxPush C env hag ⟨t, ⟨hR⟩⟩

/-- ⭐**Along an edge, the canonical environment pushed into `□` is the target's read through the
    edge along `eSW`** — values and witnesses. -/
theorem oacanon_boxPush_edge (s t : GW hF M₀) (c : ℕ) (h : t.1 = nodeOf s.1 [c]) (i : ℕ)
    (hR : GR s t) :
    (oacanonEnv hwa hM₀ s i).boxPush ⟨t, ⟨hR⟩⟩ =
      Model.substEnv (eSW σ _ (fmapL hF M₀ t.1) (fwitL hF M₀ t.1)) (okA hwa hM₀ ⟨c, h⟩ i)
        (Ctx.noProjLast_boxIn _) (oacanonEnv hwa hM₀ t (glstg s t i)) := by
  have hag : OAAgree hwa hM₀ (.sub (eSW σ _ (fmapL hF M₀ t.1) (fwitL hF M₀ t.1))
      (okA hwa hM₀ ⟨c, h⟩ i) (cohA hwa hM₀ ⟨c, h⟩ i) (.nil _))
      ((oacanonEnv hwa hM₀ s i).boxPush ⟨t, ⟨hR⟩⟩) :=
    oaagree_boxPush_path (.nil _) _ (oaagree_canon (hwa := hwa) (hM₀ := hM₀) s i) t hR [c] h
      pathOk_cons
  refine Model.Env.ext' (fun v T hv =>
    val_substEnv_of_oaagree _ _ _ (cohA hwa hM₀ ⟨c, h⟩ i) _ hag v T hv) fun y X hy => ?_
  obtain ⟨-, -, hr⟩ := Ctx.boxIn_wit.mp hy
  have hn : (ctxOfE (glat s i)).boxIn (.step y .dia) ≠ some X := by
    rw [boxIn_dia_none]
    exact nofun
  rw [Model.substEnv_wit_of_not _ _ _ _ hy hn ((okA hwa hM₀ ⟨c, h⟩ i).wit (oaO hwa) y X hy)]
  change Model.posPart (M := oamodel hF hwa hM₀)
    ((oacanonEnv hwa hM₀ s i).ref y (Ctx.boxIn_wit.mp hy).2.2) ⟨t, ⟨hR⟩⟩ =
    oacanonWit hwa hM₀ t (glstg s t i) (.root (.free (fwitL hF M₀ t.1 y))) X
      ((okA hwa hM₀ ⟨c, h⟩ i).wit (oaO hwa) y X hy)
  rw [oa_posPart_edge s t c h i hR hr]
  have e : VarSymb.root (.free (fwitL hF M₀ t.1 y)) =
      eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1) y :=
    (cohA hwa hM₀ ⟨c, h⟩ i).wit (oaO hwa) y X hy [] (WitE.lands_nil rfl) (by up_free)
  exact oacanonWit_congr e.symm _ _

/-- ⭐**Along a path, the `□` view satisfies a formula exactly when the end satisfies its
    translation.** -/
theorem oasat_boxPush_path : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P)
    (hP : PathOk P) (i : ℕ) (hR : GR s t) (φ : WFF σ (ctxOfE (glat s i)).boxIn 0),
    (oamodel hF hwa hM₀).sat ((oacanonEnv hwa hM₀ s i).boxPush ⟨t, ⟨hR⟩⟩) φ ↔
      (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ t (pstg s t P h i))
        (pTrWA hwa hM₀ s t P h hP i φ)
  | _, _, [], _, hP, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | s, t, [c], h, _, i, hR, φ => by
      rw [oacanon_boxPush_edge s t c h i hR]
      exact (Model.sat_subst _ _ (cohA hwa hM₀ ⟨c, h⟩ i) Ctx.NoSlots.slots Ctx.NoSlots.slots _ _
        φ (fun hT => (oa_absurdT hwa hF hT).elim)).symm
  | s, t, c :: c' :: P, h, _, i, hR, φ => by
      have hb := born_step h
      have e : GR s (stepW s c hb) := ⟨[c], pathOk_cons, rfl⟩
      have q : GR (stepW s c hb) t := ⟨c' :: P, pathOk_cons, h⟩
      have hθ := okA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i
      have hc := cohA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i
      refine (Model.sat_shift_twoBox hF (oacanonEnv hwa hM₀ s i) Ctx.NoSlots.slots φ
        ⟨_, ⟨e⟩⟩ ⟨t, ⟨q⟩⟩).symm.trans ?_
      rw [oacanon_boxPush_edge s (stepW s c hb) c rfl i e, ← Model.substEnv_box _ hθ]
      refine (Model.sat_subst _ _ (Subst.coh_box hθ hc) Ctx.NoSlots.slots Ctx.NoSlots.slots _ _
        _ (fun hT => (oa_absurdT hwa hF hT).elim)).symm.trans ?_
      exact oasat_boxPush_path (stepW s c hb) t (c' :: P) h pathOk_cons _ q _

/-- ⭐**The `□` case**, given the truth lemma at the formula's translations along every path. -/
theorem oa_boxCase (s : GW hF M₀) (i : ℕ) (χ : WFF σ (ctxOfE (glat s i)).boxIn 0)
    (H : ∀ (t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P),
      (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ t (pstg s t P h i))
        (pTrWA hwa hM₀ s t P h hP i χ) ↔
        pTrWA hwa hM₀ s t P h hP i χ ∈ (gw hM₀ t).M (pstg s t P h i)) :
    (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ s i) (.box χ) ↔
      .box χ ∈ (gw hM₀ s).M i := by
  rw [Model.sat_box_off _ _]
  change (∀ a : GAcc hF M₀ s,
    (oamodel hF hwa hM₀).sat ((oacanonEnv hwa hM₀ s i).boxPush a) χ) ↔ _
  constructor
  · intro hsat
    by_contra hnot
    obtain ⟨t, ⟨c, hc⟩, hkd, hneg⟩ := glexW hM₀ s i χ hnot
    have hR : GR s t := ⟨[c], pathOk_cons, hc⟩
    have h1 := (oasat_boxPush_path s t [c] hc pathOk_cons i hR χ).mp (hsat ⟨t, ⟨hR⟩⟩)
    have h2 := (H t [c] hc pathOk_cons).mp h1
    exact ((gw hM₀ t).mcs _).neg_mem_iff.mp hneg h2
  · intro hmem a
    obtain ⟨t, ⟨hR⟩⟩ := a
    refine (oasat_boxPush_path s t _ (pathOf_eq hR) (pathOf_ok hR) i hR χ).mpr ?_
    exact (H t _ (pathOf_eq hR) (pathOf_ok hR)).mpr
      (box_mem_pathA hwa hM₀ s t _ (pathOf_eq hR) (pathOf_ok hR) i χ hmem)

/-! ## The arrow-witness case -/

omit [Countable σ.FuncSyms] [Countable σ.RelSyms] in
/-- `opt_name`'s sentence weakened. -/
theorem oa_nameSent_mono (hO : ModalSys.Opt = true) {Γ Γ' : Ctx} (h : Γ.Le Γ') {x : VarSymb}
    {A : VarType} (hx : Γ.wit x = some A) {a : Ann A} (t : Term σ Γ A a) :
    WFF.mono h (TCanon.nameSentD hO hx t) =
      TCanon.nameSentD hO (h.wit _ _ hx) (Term.mono h t) := by
  change WFF.optx hO .arrow x _ (WFF.mono (h.optInK .arrow x) (eqH hO A _ _)) =
    WFF.optx hO .arrow x _ (eqH hO A (Term.eta (.step x .dia) A _)
      (Term.mono (Ctx.le_optIn Γ' x) (Term.mono h t)))
  rw [eqH_mono, Term.mono_eta, Term.mono_mono, Term.mono_mono]

/-- ⭐**The name sentence is true**: at a stage past the name, the witness root is present with
    its content `≡` to the name. -/
theorem oa_sat_nameSent {t : GW hF M₀} {y : VarSymb}
    (hp : BWorld.ArrPres (oaO hwa) (gw hM₀ t) y) {j : ℕ} (hj : hp.name.i₀ ≤ j) :
    (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ t j)
      (TCanon.nameSentD (oaO hwa) (hp.name.decl hj)
        (Term.eta (.root (.free hp.name.c)) hp.name.A (hp.name.declName hj))) := by
  have hd : ((oacanonEnv hwa hM₀ t j).wit y hp.name.A (hp.name.decl hj)).Dom := hp
  refine ⟨hp.name.A, hp.name.decl hj, hd, ?_⟩
  rw [Model.sat_eqH (oaO hwa)]
  rw [Model.interp_eta, Model.interp_mono (Model.Env.agree_optPush _ (hp.name.decl hj) hd),
    Model.interp_eta]
  rw [Model.Env.ref_of_nonproj _ rfl _ (Ctx.optIn_content (hp.name.decl hj))]
  change (if hv' : VarSymb.step y .dia = .step y .dia then _ else _) = _
  rw [dif_pos rfl]
  change oatoDom hwa hM₀ _ t (oaden hwa hM₀ t (max j hp.name.i₀) (Ctx.Le.refl _)
      (Term.eta (.root (.free hp.name.c)) hp.name.A _)) _ =
    oatoDom hwa hM₀ _ t (oaden hwa hM₀ t j (Ctx.Le.refl _)
      (Term.eta (.root (.free hp.name.c)) hp.name.A _)) _
  refine oatoDom_congr ?_ _ _
  rw [show Term.eta (σ := σ) (.root (.free hp.name.c)) hp.name.A _ =
      Term.mono (gle hM₀ t (le_max_left j hp.name.i₀))
        (Term.eta _ _ (hp.name.declName hj)) from (Term.mono_eta _ _ _ _).symm, oaden_mono]
  exact oaden_congr _ _ _ _ _ _

/-- ⭐**The arrow-witness case of the truth lemma**, given the truth lemma at the world below a
    size bound. -/
theorem oa_arrowCase (n : ℕ) (t : GW hF M₀)
    (IH : ∀ (j : ℕ) (φ : WFF σ (ctxOfE (glat t j)) 0), φ.size < n →
      ((oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ t j) φ ↔ φ ∈ (gw hM₀ t).M j))
    (i : ℕ) {y : VarSymb} (hy : ∃ X, (ctxOfE (glat t i)).witK .arrow y = some X)
    (χ : WFF σ ((ctxOfE (glat t i)).optIn y) 0) (hχ : χ.size < n) :
    (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ t i) (.optx (oaO hwa) .arrow y hy χ) ↔
      .optx (oaO hwa) .arrow y hy χ ∈ (gw hM₀ t).M i := by
  haveI := ModalSys.UpOff.ofFour hF
  have hO := oaO hwa
  obtain ⟨X, hyX⟩ := hy
  change (ctxOfE (glat t i)).wit y = some X at hyX
  by_cases hs : BWorld.ArrPres hO (gw hM₀ t) y
  swap
  · constructor
    · rintro ⟨X', h', hd, -⟩
      exact (hs hd).elim
    · intro hmem
      refine (hs ⟨i, X, hyX, BWorld.mem_of_provable (Δ := [_])
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hmem) ⟨?_⟩⟩).elim
      exact Proof.K_opt hO .arrow y ⟨X, hyX⟩ (Δ₁ := []) (Δ₂ := []) (φ := .top) (ψ := χ)
        .top_intro
  -- `y` is present: read its arrow view at the name
  have hK : i ≤ i ⊔ hs.name.i₀ := le_sup_left
  have hle := (gw hM₀ t).le hK
  have hyK : ((gw hM₀ t).ctx (i ⊔ hs.name.i₀)).wit y = some X := hle.wit _ _ hyX
  have hXA : X = hs.name.A := by
    have h₁ := hs.name.decl (le_sup_right : hs.name.i₀ ≤ i ⊔ hs.name.i₀)
    rw [hyK] at h₁
    cases h₁
    rfl
  subst hXA
  have hc' := ctxOfE_fresh (l := glat t (i ⊔ hs.name.i₀)) le_rfl
  have hfree : (ctxOfE (glat t (i ⊔ hs.name.i₀))).NoTopDia := Ctx.Flat.noTopDia inferInstance
  set tm := Term.eta (σ := σ) (.root (.free hs.name.c)) hs.name.A
    (hs.name.declName le_sup_right)
  set χK := WFF.mono (hle.optIn y) χ
  have hns := oa_sat_nameSent (hwa := hwa) (hM₀ := hM₀) hs
    (le_sup_right : hs.name.i₀ ≤ i ⊔ hs.name.i₀)
  have hnsm : TCanon.nameSentD hO (hs.name.decl le_sup_right) tm ∈
      (gw hM₀ t).M (i ⊔ hs.name.i₀) := by
    have h₀ := (BWorld.mem_lift (w := gw hM₀ t) (le_sup_right : hs.name.i₀ ≤ i ⊔ hs.name.i₀)).mp
      hs.name.nameSent_mem
    rw [oa_nameSent_mono, Term.mono_eta] at h₀
    exact h₀
  set Φt := WFF.instantiate Ctx.NoSlots.slots tm
    (TCanon.readSlotD hfree (hs.name.decl le_sup_right) hc' χK) with hΦt
  have hsz : Φt.size < n := by
    simp only [hΦt, TCanon.readSlotD, WFF.bindFree, WFF.renameRoot, WFF.size_instantiate,
      WFF.size_subst, WFF.size_readNamesD, χK, WFF.size_mono]
    exact hχ
  have hpre : ∀ φ : WFF σ (ctxOfE (glat t (i ⊔ hs.name.i₀))) 0,
      (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ t (i ⊔ hs.name.i₀)) φ →
      ∀ ψ ∈ [TCanon.nameSentD hO (hs.name.decl le_sup_right) tm, φ],
        (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ t (i ⊔ hs.name.i₀)) ψ := by
    intro φ hφ ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hψ
    · exact hns
    · rw [List.mem_singleton.mp hψ]
      exact hφ
  have hmpre : ∀ φ : WFF σ (ctxOfE (glat t (i ⊔ hs.name.i₀))) 0,
      φ ∈ (gw hM₀ t).M (i ⊔ hs.name.i₀) →
      ∀ ψ ∈ [TCanon.nameSentD hO (hs.name.decl le_sup_right) tm, φ],
        ψ ∈ (gw hM₀ t).M (i ⊔ hs.name.i₀) := by
    intro φ hφ ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hψ
    · exact hnsm
    · rw [List.mem_singleton.mp hψ]
      exact hφ
  calc (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ t i) (.optx hO .arrow y ⟨_, hyX⟩ χ)
      ↔ (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ t (i ⊔ hs.name.i₀))
          (.optx hO .arrow y ⟨_, hyK⟩ χK) :=
        (Model.sat_mono (oacanonEnv_le t hK) (.optx hO .arrow y ⟨_, hyX⟩ χ)
          (fun _ => oacanonEnv_witAgree t hK)).symm
    _ ↔ (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ t (i ⊔ hs.name.i₀)) Φt :=
        ⟨fun h => oa_sound (TCanon.opt_namedD hO hfree (hs.name.decl le_sup_right) hc' χK tm)
            (hpre _ h),
          fun h => oa_sound (TCanon.named_optD hO hfree (hs.name.decl le_sup_right) hc' χK tm)
            (hpre _ h)⟩
    _ ↔ Φt ∈ (gw hM₀ t).M (i ⊔ hs.name.i₀) := IH _ _ hsz
    _ ↔ .optx hO .arrow y ⟨_, hyK⟩ χK ∈ (gw hM₀ t).M (i ⊔ hs.name.i₀) :=
        ⟨fun h => BWorld.mem_of_provable (w := gw hM₀ t) (i := i ⊔ hs.name.i₀)
            (φ := .optx hO .arrow y ⟨_, hyK⟩ χK) (hmpre _ h) ⟨by
              rw [hΦt]
              exact TCanon.named_optD hO hfree (hs.name.decl le_sup_right) hc' χK tm⟩,
          fun h => BWorld.mem_of_provable (w := gw hM₀ t) (i := i ⊔ hs.name.i₀) (φ := Φt)
            (hmpre _ h) ⟨by
              rw [hΦt]
              exact TCanon.opt_namedD hO hfree (hs.name.decl le_sup_right) hc' χK tm⟩⟩
    _ ↔ .optx hO .arrow y ⟨_, hyX⟩ χ ∈ (gw hM₀ t).M i := by
        rw [BWorld.mem_lift (w := gw hM₀ t) hK]
        exact Iff.rfl

/-! ## The truth lemma -/

/-- The truth lemma for atoms. -/
theorem relSat_oacanon : ∀ {Γ : Ctx} {n : ℕ} (ρ : Rel σ Γ n) {s : GW hF M₀} {i : ℕ}
    {e : Γ.Le (ctxOfE (glat s i))} {env : (oamodel hF hwa hM₀).Env Γ s},
    Model.Env.Agree e env (oacanonEnv hwa hM₀ s i) →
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
        (interp_oacanon t hag).trans (oaden_var_mono e t)
      rw [relSat_oacanon ρ hag (Fin.cons (Model.interp env t) args) (Fin.cons t ts)
        (fun k => by cases k using Fin.cases <;> simp [h0, hts]), Spine.ofFn_cons]
      rfl

theorem oatruth_lt :
    ∀ (n : ℕ) (s : GW hF M₀) (i : ℕ) (φ : WFF σ (ctxOfE (glat s i)) 0), φ.size < n →
    ((oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ s i) φ ↔ φ ∈ (gw hM₀ s).M i)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, s, i, φ, hφ => by
      haveI := ModalSys.UpOff.ofFour hF
      cases φ with
      | atom ρ =>
          change Model.relSat (oacanonEnv hwa hM₀ s i) ρ Fin.elim0 ↔ _
          rw [relSat_oacanon ρ (Model.Env.Agree.refl' _) Fin.elim0 Fin.elim0 (fun k => k.elim0)]
          change WFF.mono (Ctx.Le.refl _) (.atom ρ) ∈ (gw hM₀ s).M i ↔ _
          rw [WFF.mono_refl]
      | eq t u =>
          change Model.interp (oacanonEnv hwa hM₀ s i) t =
            Model.interp (oacanonEnv hwa hM₀ s i) u ↔ _
          rw [interp_oacanon t (Model.Env.Agree.refl' _),
            interp_oacanon u (Model.Env.Agree.refl' _)]
          change oaden hwa hM₀ s i (Ctx.Le.refl _) t = oaden hwa hM₀ s i (Ctx.Le.refl _) u ↔ _
          rw [oaden_var_cls, oaden_var_cls, BWorld.cls_eq_iff (le_refl i) (le_refl i)]
          change WFF.eq (Term.mono ((gw hM₀ s).le (le_refl i)) t)
            (Term.mono ((gw hM₀ s).le (le_refl i)) u) ∈ (gw hM₀ s).M i ↔ _
          rw [Term.mono_refl, Term.mono_refl]
      | top => exact ⟨fun _ => ((gw hM₀ s).mcs i).top_mem, fun _ => trivial⟩
      | bot => exact ⟨False.elim, fun h => ((gw hM₀ s).mcs i).bot_not_mem h⟩
      | here _ _ _ hO'' => exact (oa_absurd hwa hO'').elim
      | back hB _ _ _ => exact (oa_absurd hwa (ModalSys.noOpt_of_BStrong hB)).elim
      | retS hB _ _ _ => exact (oa_absurd hwa (ModalSys.noOpt_of_BStrong hB)).elim
      | retxS hB _ _ _ _ _ => exact (oa_absurd hwa (ModalSys.noOpt_of_BStrong hB)).elim
      | link hV _ _ _ => exact (oa_absurd hwa (ModalSys.noOpt_of_Five hV)).elim
      | linkx hV _ _ _ _ _ => exact (oa_absurd hwa (ModalSys.noOpt_of_Five hV)).elim
      | optx hO' k y hy χ =>
          have hχs : χ.size < n := by simp only [WFF.size] at hφ; omega
          cases k
          case arrow =>
            exact oa_arrowCase n s (fun j ψ hψ => oatruth_lt n s j ψ hψ) i hy χ hχs
          obtain ⟨X, h⟩ := hy
          exact (oa_absurdT hwa hF (Ctx.witT_spec h).1).elim
      | up hU _ _ => up_off hU
      | and φ ψ =>
          have h₁ : φ.size < n := by simp only [WFF.size] at hφ; omega
          have h₂ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          change _ ∧ _ ↔ _
          rw [oatruth_lt n s i φ h₁, oatruth_lt n s i ψ h₂, ((gw hM₀ s).mcs i).and_mem_iff]
      | or φ ψ =>
          have h₁ : φ.size < n := by simp only [WFF.size] at hφ; omega
          have h₂ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          change _ ∨ _ ↔ _
          rw [oatruth_lt n s i φ h₁, oatruth_lt n s i ψ h₂, ((gw hM₀ s).mcs i).or_mem_iff]
      | imp φ ψ =>
          have h₁ : φ.size < n := by simp only [WFF.size] at hφ; omega
          have h₂ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          change (_ → _) ↔ _
          rw [oatruth_lt n s i φ h₁, oatruth_lt n s i ψ h₂, ((gw hM₀ s).mcs i).imp_mem_iff]
      | all A ψ =>
          have hψ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          change (∀ o : (oaframe hF hwa hM₀).Dom A s,
            (oamodel hF hwa hM₀).sat ((oacanonEnv hwa hM₀ s i).extend (.bnd 0) o) ψ) ↔ _
          constructor
          · intro hsat
            by_contra hnot
            obtain ⟨i', hi, a, t, hmem⟩ :=
              (gw hM₀ s).allW (((gw hM₀ s).mcs i).neg_mem_iff.mpr hnot)
            have hs₁ := (Model.sat_mono (Model.Env.extend_agree (oacanonEnv_le s hi) (.bnd 0)
              (Model.interp (oacanonEnv hwa hM₀ s i') t)) ψ
              (fun _ => oacanonEnv_witAgree_ins s hi _ _ _)).mpr (hsat _)
            have hs₂ := (Model.sat_instantiate (oacanonEnv hwa hM₀ s i')
              (Ctx.Presented.noProjLast _) Ctx.NoSlots.slots t _
              (fun hT => (oa_absurdT hwa hF hT).elim)).mpr hs₁
            have hs₃ := (oatruth_lt n s i' _
              (by rw [WFF.size_instantiate, WFF.size_mono]; exact hψ)).mp hs₂
            exact (((gw hM₀ s).mcs i').neg_mem_iff.mp hmem) hs₃
          · intro hmem o
            obtain ⟨i', a, t', ht'⟩ := oadefinable_fromDom hwa hM₀ A s o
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
            have hs := (oatruth_lt n s (i ⊔ i') _
              (by rw [WFF.size_instantiate, WFF.size_mono]; exact hψ)).mpr hinst
            have hs₁ := (Model.sat_instantiate (oacanonEnv hwa hM₀ s (i ⊔ i'))
              (Ctx.Presented.noProjLast _) Ctx.NoSlots.slots ((gw hM₀ s).liftT hK' t') _
              (fun hT => (oa_absurdT hwa hF hT).elim)).mp hs
            rw [oainterp_lift ht' hK'] at hs₁
            exact (Model.sat_mono (Model.Env.extend_agree (oacanonEnv_le s hK) (.bnd 0) o)
              ψ (fun _ => oacanonEnv_witAgree_ins s hK _ _ _)).mp hs₁
      | ex A ψ =>
          have hψ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          change (∃ o : (oaframe hF hwa hM₀).Dom A s,
            (oamodel hF hwa hM₀).sat ((oacanonEnv hwa hM₀ s i).extend (.bnd 0) o) ψ) ↔ _
          constructor
          · rintro ⟨o, hsat⟩
            obtain ⟨i', a, t', ht'⟩ := oadefinable_fromDom hwa hM₀ A s o
            have hK : i ≤ i ⊔ i' := le_sup_left
            have hK' : i' ≤ i ⊔ i' := le_sup_right
            have hs₁ := (Model.sat_mono (Model.Env.extend_agree (oacanonEnv_le s hK) (.bnd 0) o)
              ψ (fun _ => oacanonEnv_witAgree_ins s hK _ _ _)).mpr hsat
            rw [← oainterp_lift ht' hK'] at hs₁
            have hs₂ := (Model.sat_instantiate (oacanonEnv hwa hM₀ s (i ⊔ i'))
              (Ctx.Presented.noProjLast _) Ctx.NoSlots.slots ((gw hM₀ s).liftT hK' t') _
              (fun hT => (oa_absurdT hwa hF hT).elim)).mpr hs₁
            have hmemK := (oatruth_lt n s (i ⊔ i') _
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
            refine ⟨Model.interp (oacanonEnv hwa hM₀ s i') t, ?_⟩
            have hs := (oatruth_lt n s i' _
              (by rw [WFF.size_instantiate, WFF.size_mono]; exact hψ)).mpr hmem'
            have hs₁ := (Model.sat_instantiate (oacanonEnv hwa hM₀ s i')
              (Ctx.Presented.noProjLast _) Ctx.NoSlots.slots t _
              (fun hT => (oa_absurdT hwa hF hT).elim)).mp hs
            exact (Model.sat_mono (Model.Env.extend_agree (oacanonEnv_le s hi) (.bnd 0) _)
              ψ (fun _ => oacanonEnv_witAgree_ins s hi _ _ _)).mp hs₁
      | box χ =>
          have hχs : χ.size < n := by simp only [WFF.size] at hφ; omega
          exact oa_boxCase s i χ fun t P h hP =>
            oatruth_lt n t _ _ (by rw [size_pTrWA]; exact hχs)
      | dia x hx χ =>
          -- through the bridge: `◇_x χ` is `¬□¬◇⁰_x χ`
          have hO := oaO hwa
          have hk := (ModalSys.arrowWit_iff.mp hwa).2
          have hχs : χ.size < n := by simp only [WFF.size] at hφ; omega
          have hbr := WFF.diaOpt_arrow hO x hx χ hk
          set Φ := WFF.optx hO .arrow x
            (hx.imp fun _ h => Ctx.boxIn_wit.mpr ⟨hO, hk, h⟩)
            (WFF.mono (hx.elim fun _ h => Ctx.le_diaIn_boxIn_optIn hO h hk) χ) with hΦ
          have hsat : (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ s i) (.dia x hx χ) ↔
              (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ s i) (WFF.box Φ.neg).neg := by
            rw [← hbr]
            exact ⟨fun h => oa_sound (Proof.dia_opt hO x hx (Proof.lookup List.mem_cons_self))
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact h),
              fun h => oa_sound (Proof.opt_dia hO x hx (Proof.lookup List.mem_cons_self))
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact h)⟩
          have hmem : .dia x hx χ ∈ (gw hM₀ s).M i ↔ (WFF.box Φ.neg).neg ∈ (gw hM₀ s).M i := by
            rw [← hbr]
            exact ⟨fun h => BWorld.mem_of_provable (Δ := [_])
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact h)
                ⟨Proof.dia_opt hO x hx (Proof.lookup List.mem_cons_self)⟩,
              fun h => BWorld.mem_of_provable (Δ := [_])
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact h)
                ⟨Proof.opt_dia hO x hx (Proof.lookup List.mem_cons_self)⟩⟩
          have hbox := oa_boxCase s i Φ.neg fun t P h hP => by
            rw [pTrWA_neg]
            obtain ⟨y', hy', ψ', e, hsz⟩ := pTrWA_arrow hwa hM₀ s t P h hP i hO _
              (hx.imp fun _ h => Ctx.boxIn_wit.mpr ⟨hO, hk, h⟩)
              (WFF.mono (hx.elim fun _ h => Ctx.le_diaIn_boxIn_optIn hO h hk) χ)
            rw [e]
            exact not_congr (oa_arrowCase n t (fun j ψ hψ => oatruth_lt n t j ψ hψ) _ hy' ψ'
              (by rw [hsz, WFF.size_mono]; exact hχs)) |>.trans
                ((gw hM₀ t).mcs _).neg_mem_iff.symm
          rw [hsat, hmem, ((gw hM₀ s).mcs i).neg_mem_iff, ← hbox]
          exact Iff.rfl

/-- ⭐**The truth lemma** for the canonical model with arrow witnesses (K4 and KD4 with `◇⁰`). -/
theorem oatruth (s : GW hF M₀) (i : ℕ) (φ : WFF σ (ctxOfE (glat s i)) 0) :
    (oamodel hF hwa hM₀).sat (oacanonEnv hwa hM₀ s i) φ ↔ φ ∈ (gw hM₀ s).M i :=
  oatruth_lt (φ.size + 1) s i φ (Nat.lt_succ_self _)

end GArrow

end V12M
