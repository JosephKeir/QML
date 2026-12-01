import QML.QML_v12m_SemShape
import QML.QML_v12m_Eq

/-!
# QML v12m — semantics: weakening, and equality means equality

* `interp_mono` / `sat_mono`: values and satisfaction are unchanged by weakening, for
  environments that agree on the smaller context (`Env.Agree`).
* ⭐`sat_eqRec`: the defined equality `eqRec T t s` holds exactly when `t` and `s` have the same
  value.  At `□A` and `◇A` this is extensionality of the carriers (`nec_inj`, `pos_inj`) together
  with the β laws; at `◇A` the classical reading of `□_x = ¬◇_x¬` is used.

The modal cases never look inside the compilation: only the β laws are used.
-/

namespace V12M

variable [ModalSys]

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-! ## Agreeing environments -/

/-- Two environments agree along an inclusion of contexts. -/
def Env.Agree {Γ Γ' : Ctx} (h : Γ.Le Γ') {w : M.frame.W} (env : M.Env Γ w)
    (env' : M.Env Γ' w) : Prop :=
  ∀ v T (hv : Γ v = some T), env v T hv = env' v T (h v T hv)

theorem Env.ref_agree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') :
    ∀ (v : VarSymb) {T : VarType} (hv : Γ.ref v = some T), env.ref v hv = env'.ref v (h.ref hv)
  | .root r, _, hv => hag (.root r) _ hv
  | .step v s, T, hv => by
      by_cases hs : s.isStruct = true
      · rw [Env.ref, Env.ref, dif_pos hs, dif_pos hs]
        split
        · rename_i U hU
          split
          · rename_i U' hU'
            have hUU : U' = U := Option.some.inj (hU'.symm.trans (h.ref hU))
            subst hUU
            rw [Env.ref_agree hag v hU]
          · rename_i hU'
            exfalso
            rw [h.ref hU] at hU'
            cases hU'
        · rename_i hU
          exfalso
          rw [Ctx.ref_step_proj Γ v hs, hU] at hv
          cases hv
      · rw [Env.ref, Env.ref, dif_neg hs, dif_neg hs]
        exact hag _ _ _

theorem Env.boxPush_agree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') (w' : M.frame.Acc w)
    {c c' : M.frame.Back w'} :
    Env.Agree h.boxIn (env.boxPush w' c) (env'.boxPush w' c') := by
  intro v T hv
  match v with
  | .step u .box =>
      change M.necEval (env.ref u (Ctx.boxIn_step_box hv)) w' =
        M.necEval (env'.ref u (h.ref (Ctx.boxIn_step_box hv))) w'
      rw [Env.ref_agree hag u (Ctx.boxIn_step_box hv)]
  | .step u .keep =>
      have hk := Ctx.boxIn_keep hv
      change M.necEval (GFunc.eval M.ops (GFunc.keep (σ := σ) hk.1 hk.2.2) w (env.ref u hk.2.1))
          w' =
        M.necEval (GFunc.eval M.ops (GFunc.keep (σ := σ) hk.1 hk.2.2) w
          (env'.ref u (h.ref hk.2.1))) w'
      rw [Env.ref_agree hag u hk.2.1]
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv

theorem Env.extend_agree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') (r : Root) {T : VarType}
    (o : M.frame.Dom T w) : Env.Agree (h.insert r T) (env.extend r o) (env'.extend r o) := by
  intro v U hv
  by_cases hvr : v = .root r
  · change (if hvr : v = .root r then _ else _) = (if hvr : v = .root r then _ else _)
    rw [dif_pos hvr, dif_pos hvr]
  · change (if hvr : v = .root r then _ else _) = (if hvr : v = .root r then _ else _)
    rw [dif_neg hvr, dif_neg hvr]
    exact hag _ _ _

theorem posEval_snd_congr {A : VarType} {w : M.frame.W} {p q : M.frame.Pos A w} (hpq : p = q)
    (w₁ : (M.posEval p).1) (hm : w₁.1 ∈ (M.posEval q).1) :
    (M.posEval p).2 w₁ = (M.posEval q).2 ⟨w₁.1, hm⟩ := by
  subst hpq
  rfl

theorem Env.diaPush_agree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') {x : VarSymb} {X : VarType}
    (hr : Γ.ref x = some (.VTypeDia X)) (w₁ : (M.posEval (env.ref x hr)).1)
    (hm : w₁.1 ∈ (M.posEval (env'.ref x (h.ref hr))).1) {c c' : M.frame.Back w₁.1} :
    Env.Agree (h.diaIn x) (env.diaPush x hr w₁ c) (env'.diaPush x (h.ref hr) ⟨w₁.1, hm⟩ c') := by
  intro v T hv
  match v with
  | .step u .dia =>
      simp only [Env.diaPush]
      have hXT := Ctx.diaIn_step_dia hr hv
      subst hXT
      exact posEval_snd_congr (Env.ref_agree hag x hr) w₁ hm
  | .step u .at =>
      simp only [Env.diaPush]
      have hXT := Ctx.diaIn_step_at hr hv
      subst hXT
      exact posEval_snd_congr (Env.ref_agree hag x hr) w₁ hm
  | .step u .box => exact Env.boxPush_agree hag w₁.1 (c := c) (c' := c') (.step u .box) T hv
  | .step u .keep => exact Env.boxPush_agree hag w₁.1 (c := c) (c' := c') (.step u .keep) T hv
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv

theorem posSec_ext {X A : VarType} {w : M.frame.W} {p q : M.frame.Pos X w} (hpq : p = q)
    (f : (w' : (M.posEval p).1) → M.frame.Dom A w'.1.1)
    (g : (w' : (M.posEval q).1) → M.frame.Dom A w'.1.1)
    (hfg : ∀ w' : (M.posEval p).1, f w' = g ⟨w'.1, hpq ▸ w'.2⟩) :
    (⟨(M.posEval p).1, f⟩ : M.frame.PosSec A w) = ⟨(M.posEval q).1, g⟩ := by
  subst hpq
  exact congrArg (Sigma.mk _) (funext hfg)

/-- Two environments' witnesses agree along an inclusion of contexts. -/
def Env.WitAgree {Γ Γ' : Ctx} (h : Γ.Le Γ') {w : M.frame.W} (env : M.Env Γ w)
    (env' : M.Env Γ' w) : Prop :=
  ∀ y X (hy : Γ.wit y = some X), env.wit y X hy = env'.wit y X (h.wit y X hy)

theorem posPart_congr {X : VarType} {w : M.frame.W} {p q : M.frame.Dom (.VTypeDia X) w}
    (hpq : p = q) (w' : M.frame.Acc w) :
    (⟨w' ∈ (M.posEval p).1, fun hm => (M.posEval p).2 ⟨w', hm⟩⟩ : Part (M.frame.Dom X w'.1)) =
      ⟨w' ∈ (M.posEval q).1, fun hm => (M.posEval q).2 ⟨w', hm⟩⟩ := by
  subst hpq
  rfl

/-- Into a `□` the witnesses are read off the possible objects, so they agree when these do. -/
theorem Env.boxPush_witAgree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') (w' : M.frame.Acc w)
    {c c' : M.frame.Back w'} :
    Env.WitAgree h.boxIn (env.boxPush w' c) (env'.boxPush w' c') := fun y _ hy =>
  posPart_congr (Env.ref_agree hag y (Ctx.boxIn_wit.mp hy).2.2) w'

/-- Extending by a root keeps the witnesses (a root is never one). -/
theorem Env.extend_witAgree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hw : Env.WitAgree h env env') (r : Root) {T : VarType}
    (o : M.frame.Dom T w) : Env.WitAgree (h.insert r T) (env.extend r o) (env'.extend r o) :=
  fun y X hy => hw y X (Ctx.insert_wit_some hy)

theorem Env.diaPush_witAgree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') {x : VarSymb} {X : VarType}
    (hr : Γ.ref x = some (.VTypeDia X)) (w₁ : (M.posEval (env.ref x hr)).1)
    (hm : w₁.1 ∈ (M.posEval (env'.ref x (h.ref hr))).1) {c c' : M.frame.Back w₁.1} :
    Env.WitAgree (h.diaIn x) (env.diaPush x hr w₁ c) (env'.diaPush x (h.ref hr) ⟨w₁.1, hm⟩ c') :=
  Env.boxPush_witAgree hag w₁.1 (c := c) (c' := c')

theorem Env.optPush_agree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) (hd : (env.wit y X hy).Dom) (hd' : (env'.wit y X (h.wit y X hy)).Dom)
    (hc : (env'.wit y X (h.wit y X hy)).get hd' = (env.wit y X hy).get hd) :
    Env.Agree (h.optIn y) (env.optPush y hy hd) (env'.optPush y (h.wit y X hy) hd') := by
  intro v T hv
  by_cases hvy : v = .step y .dia
  · subst hvy
    change (if hv' : VarSymb.step y .dia = .step y .dia then _ else _) =
      (if hv' : VarSymb.step y .dia = .step y .dia then _ else _)
    rw [dif_pos rfl, dif_pos rfl]
    have hXT : X = T := by rw [Ctx.optIn_content hy] at hv; exact Option.some.inj hv
    subst hXT
    exact hc.symm
  · change (if hv' : v = .step y .dia then _ else _) = (if hv' : v = .step y .dia then _ else _)
    rw [dif_neg hvy, dif_neg hvy]
    exact hag _ _ _

/-- An identity witness's value agrees across agreeing environments. -/
theorem Env.witT_agree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') {y : VarSymb} {X : VarType}
    (hy : Γ.witT y = some X) (hy' : Γ'.witT y = some X) : env'.witT y hy' = env.witT y hy := by
  unfold Env.witT
  rw [← Env.ref_agree hag y (Ctx.witT_spec hy).2.2]

/-- Into the identity view, agreeing environments with the same content there agree. -/
theorem Env.optPushT_agree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') {y : VarSymb} {X : VarType}
    (hy : Γ.witT y = some X) (hd : (env.witT y hy).Dom) (hd' : (env'.witT y (h.witT hy)).Dom)
    (hc : (env'.witT y (h.witT hy)).get hd' = (env.witT y hy).get hd) :
    Env.Agree (h.optInT y) (env.optPushT y hy hd) (env'.optPushT y (h.witT hy) hd') := by
  intro v T hv
  by_cases hvy : v = .step y .at
  · subst hvy
    change (if hv' : VarSymb.step y .at = .step y .at then _ else _) =
      (if hv' : VarSymb.step y .at = .step y .at then _ else _)
    rw [dif_pos rfl, dif_pos rfl]
    have hXT : X = T := by rw [Ctx.optInT_content hy] at hv; exact Option.some.inj hv
    subst hXT
    exact hc.symm
  · change (if hv' : v = .step y .at then _ else _) = (if hv' : v = .step y .at then _ else _)
    rw [dif_neg hvy, dif_neg hvy]
    exact hag _ _ _

/-- An identity content the smaller context declares too is respected in the larger. -/
theorem Env.OpenedT.of_agree_at {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') (hop : env.OpenedT) {z : VarSymb}
    {Z : VarType} (hz : Γ'.witT z = some Z) (hv : Γ' (.step z .at) = some Z)
    (hv' : Γ (.step z .at) = some Z) :
    ∃ hd : (env'.witT z hz).Dom, env' (.step z .at) Z hv = (env'.witT z hz).get hd := by
  obtain ⟨hT, hO, -⟩ := Ctx.witT_spec hz
  have hz₀ := Ctx.witT_of_at hT hO hv'
  obtain ⟨hd, he⟩ := hop z Z hz₀ hv'
  have he' := Env.witT_agree hag hz₀ hz
  have hd' : (env'.witT z hz).Dom := he' ▸ hd
  exact ⟨hd', ((hag _ _ hv').symm.trans he).trans
    (Part.get_eq_of_mem (he' ▸ Part.get_mem hd') hd)⟩

/-- Respecting identity contents passes along agreement, when the larger context declares no
    new identity content. -/
theorem Env.OpenedT.of_agree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env')
    (hat : ∀ z Z, Γ' (.step z .at) = some Z → Γ (.step z .at) = some Z) (hop : env.OpenedT) :
    env'.OpenedT := fun _ _ hz hv => hop.of_agree_at hag hz hv (hat _ _ hv)

/-- Respecting identity contents passes to a smaller agreeing environment. -/
theorem Env.OpenedT.mono {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') (hop : env'.OpenedT) : env.OpenedT := by
  intro z Z hz hv
  obtain ⟨hd, he⟩ := hop z Z (h.witT hz) (h _ _ hv)
  have he' := Env.witT_agree hag hz (h.witT hz)
  exact ⟨he' ▸ hd,
    ((hag _ _ hv).trans he).trans (Part.get_eq_of_mem (he' ▸ Part.get_mem hd) _).symm⟩

/-! ## Weakening -/

mutual
  theorem interpFunc_mono {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
      {env' : M.Env Γ' w} (hag : Env.Agree h env env') :
      ∀ {n : ℕ} (g : Func σ Γ n) (args : Fin n → M.frame.D w),
        interpFunc env' (Func.mono h g) args = interpFunc env g args
    | _, .F _, _ => rfl
    | _, .eval g t, args => by
        change interpFunc env' (Func.mono h g) (Fin.cons (interp env' (Term.mono h t)) args) =
          interpFunc env g (Fin.cons (interp env t) args)
        rw [interp_mono hag t, interpFunc_mono hag g]

  /-- ⭐Values are unchanged by weakening. -/
  theorem interp_mono {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
      {env' : M.Env Γ' w} (hag : Env.Agree h env env') :
      ∀ {T : VarType} {a : Ann T} (t : Term σ Γ T a), interp env' (Term.mono h t) = interp env t
    | _, _, .var v hv => (Env.ref_agree hag v hv).symm
    | _, _, .func f => interpFunc_mono hag f Fin.elim0
    | _, _, .unit => rfl
    | _, _, .pair s t => by
        change (interp env' (Term.mono h s), interp env' (Term.mono h t)) =
          (interp env s, interp env t)
        rw [interp_mono hag s, interp_mono hag t]
    | _, _, .boxtm t => by
        apply M.nec_inj
        funext w'
        change M.necEval (interp env' (Term.boxtm (Term.mono h.boxIn t))) w' = _
        rw [box_beta env' _ w' (M.frame.someBack w'), box_beta env t w' (M.frame.someBack w'),
          interp_mono (Env.boxPush_agree hag w') t]
    | _, _, .diatm x hx t => by
        obtain ⟨X, hr⟩ := hx
        refine M.pos_inj ?_ fun hSh => ?_
        · change M.posEval (interp env' (Term.diatm x _ (Term.mono (h.diaIn x) t))) = _
          rw [dia_beta env' _ (h.ref hr) _ (fun w₂ => M.frame.someBack w₂.1),
            dia_beta env _ hr _ (fun w₁ => M.frame.someBack w₁.1)]
          symm
          exact posSec_ext (Env.ref_agree hag x hr)
            (fun w₁ => interp (env.diaPush x hr w₁ (M.frame.someBack w₁.1)) t)
            (fun w₂ => interp (env'.diaPush x (h.ref hr) w₂ (M.frame.someBack w₂.1))
              (Term.mono (h.diaIn x) t))
            (fun w₁ => (interp_mono (Env.diaPush_agree hag hr w₁ _) t).symm)
        · change domSh hSh (interp env' (Term.mono h (Term.diatm x _ t))) =
            domSh hSh (interp env (Term.diatm x _ t))
          rw [domSh_interp, domSh_interp]
          exact termShp_mono (fun v T hv => congrArg (domSh hSh) (hag v T hv)) 0 _
end

/-- ⭐**Values read no stack**: environments whose objects agree give every term the same
    value. -/
theorem interp_of_agree {Γ : Ctx} {w : M.frame.W} {e₁ e₂ : M.Env Γ w}
    (hag : Env.Agree (Ctx.Le.refl Γ) e₁ e₂) {T : VarType} {a : Ann T} (t : Term σ Γ T a) :
    interp e₁ t = interp e₂ t :=
  (interp_mono hag t).symm.trans (interp_mono (h := Ctx.Le.refl Γ) (fun _ _ _ => rfl) t)

/-- A term's value in a `□` view is the same along every arrow back (`interp_of_agree`). -/
theorem interp_boxPush_back {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (w' : M.frame.Acc w)
    (c c' : M.frame.Back w') {T : VarType} {a : Ann T} (t : Term σ Γ.boxIn T a) :
    interp (env.boxPush w' c) t = interp (env.boxPush w' c') t :=
  interp_of_agree (e₁ := env.boxPush w' c) (e₂ := env.boxPush w' c') (fun _ _ _ => rfl) t

/-- A term's value in a `◇_x` view is the same along every arrow back. -/
theorem interp_diaPush_back {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) {x : VarSymb}
    {X : VarType} (hr : Γ.ref x = some (.VTypeDia X)) (w' : (M.posEval (env.ref x hr)).1)
    (c c' : M.frame.Back w'.1) {T : VarType} {a : Ann T} (t : Term σ (Γ.diaIn x) T a) :
    interp (env.diaPush x hr w' c) t = interp (env.diaPush x hr w' c') t :=
  interp_of_agree (e₁ := env.diaPush x hr w' c) (e₂ := env.diaPush x hr w' c')
    (fun _ _ _ => rfl) t

/-! ## Agreeing stacks (`⇑`, docs §12.65) -/

/-- ⭐Two environments' **stacks agree** along an inclusion: the smaller one's is the larger one's
    restricted (`Frame.Stack.restrict`).  Only with `⇑` in force. -/
def Env.UpAgree {Γ Γ' : Ctx} (h : Γ.Le Γ') {w : M.frame.W} (env : M.Env Γ w)
    (env' : M.Env Γ' w) : Prop :=
  ∀ hU : ModalSys.upOn = true, env.up hU = Frame.Stack.restrict (h.home hU).incl (env'.up hU)

theorem Env.extend_upAgree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hu : Env.UpAgree h env env') (r : Root) {T : VarType}
    (o : M.frame.Dom T w) : Env.UpAgree (h.insert r T) (env.extend r o) (env'.extend r o) :=
  fun hU => hu hU

/-- Into a `□`, agreeing environments push agreeing homes on agreeing stacks. -/
theorem Env.boxPush_upAgree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env')
    (hw : ModalSys.Opt = true → Env.WitAgree h env env') (hu : Env.UpAgree h env env')
    (w' : M.frame.Acc w) {c : M.frame.Back w'} :
    Env.UpAgree h.boxIn (env.boxPush w' c) (env'.boxPush w' c) := by
  intro hU
  change Frame.Stack.push _ _ = Frame.Stack.restrict _ (Frame.Stack.push _ _)
  rw [Frame.Stack.restrict_push]
  refine Frame.Stack.push_congr (Frame.HomeData.mk_congr ?_ ?_) (heq_of_eq (hu hU))
  · funext v T hv
    exact hag v T hv
  · funext y X hy
    exact hw (ModalSys.Opt_of_upOn hU) y X hy

theorem Env.diaPush_upAgree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env')
    (hw : ModalSys.Opt = true → Env.WitAgree h env env') (hu : Env.UpAgree h env env')
    {x : VarSymb} {X : VarType} (hr : Γ.ref x = some (.VTypeDia X))
    (w₁ : (M.posEval (env.ref x hr)).1) (hm : w₁.1 ∈ (M.posEval (env'.ref x (h.ref hr))).1)
    {c : M.frame.Back w₁.1} :
    Env.UpAgree (h.diaIn x) (env.diaPush x hr w₁ c) (env'.diaPush x (h.ref hr) ⟨w₁.1, hm⟩ c) :=
  Env.boxPush_upAgree hag hw hu w₁.1 (c := c)

theorem Env.optPush_upAgree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hu : Env.UpAgree h env env') {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) (hd : (env.wit y X hy).Dom) (hd' : (env'.wit y X (h.wit y X hy)).Dom) :
    Env.UpAgree (h.optIn y) (env.optPush y hy hd) (env'.optPush y (h.wit y X hy) hd') :=
  fun hU => hu hU

theorem Env.optPushT_upAgree {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hu : Env.UpAgree h env env') {y : VarSymb} {X : VarType}
    (hy : Γ.witT y = some X) (hd : (env.witT y hy).Dom) (hd' : (env'.witT y (h.witT hy)).Dom) :
    Env.UpAgree (h.optInT y) (env.optPushT y hy hd) (env'.optPushT y (h.witT hy) hd') :=
  fun hU => hu hU

/-- `⇑`'s environments over restricted homes agree: the home's objects are the same, and the back
    values are read off agreeing environments. -/
theorem Env.upEnvOf_agree {Γ Γ' H H' : Ctx} {h : Γ.Le Γ'} (hH : Ctx.HomeIncl H (some H'))
    {w : M.frame.W} {env : M.Env Γ w} {env' : M.Env Γ' w} (hag : Env.Agree h env env')
    (d : M.frame.HomeData H' w) (s : M.frame.Stack H.home d.w₀)
    (s' : M.frame.Stack H'.home d.w₀) :
    Env.Agree (h.upFrom hH)
      (env.upEnvOf (d.restrict (Ctx.HomeIncl.some_iff.mp hH).1 (Ctx.HomeIncl.some_iff.mp hH).2.1) s)
      (env'.upEnvOf d s') := by
  intro v T hv
  rcases Ctx.upFrom_cases hv with ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
  · rw [Env.upEnvOf_val, Env.upEnvOf_val, Env.upVal_shift, Env.upVal_shift]
    rfl
  · rw [Env.upEnvOf_val, Env.upEnvOf_val, Env.upVal_back, Env.upVal_back]
    change d.back _ = d.back _
    rw [Env.ref_agree hag n (Ctx.backTy_ref hv).2]

theorem Env.upEnvOf_witAgree {Γ Γ' H H' : Ctx} {h : Γ.Le Γ'} (hH : Ctx.HomeIncl H (some H'))
    {w : M.frame.W} {env : M.Env Γ w} {env' : M.Env Γ' w} (hag : Env.Agree h env env')
    (d : M.frame.HomeData H' w) (s : M.frame.Stack H.home d.w₀)
    (s' : M.frame.Stack H'.home d.w₀) :
    Env.WitAgree (h.upFrom hH)
      (env.upEnvOf (d.restrict (Ctx.HomeIncl.some_iff.mp hH).1 (Ctx.HomeIncl.some_iff.mp hH).2.1) s)
      (env'.upEnvOf d s') := by
  intro y X hy
  rcases Ctx.upFrom_wit_cases hy with ⟨y', rfl, hy'⟩ | hb
  · rw [Env.upEnvOf_wit, Env.upEnvOf_wit, Env.upWit_shift, Env.upWit_shift]
    rfl
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hb
    obtain rfl := VarSymb.eq_of_backOf hx
    rw [Env.upEnvOf_wit, Env.upEnvOf_wit, Env.upWit_back, Env.upWit_back]
    change d.backPos _ = d.backPos _
    rw [Env.ref_agree hag x (Ctx.backWit_ref hy).2]

/-! ## Stacks agreeing on the homes a formula reads (docs §12.67, 3f) -/

/-- ⭐Two stacks **agree on their first `k` levels**: both absent there, or both present with the
    same data, and so on below. -/
def StackEq : ℕ → {o : Option Ctx} → {w₁ w₂ : M.frame.W} → M.frame.Stack o w₁ →
    M.frame.Stack o w₂ → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, none, _, _, _, _ => True
  | k + 1, some _, _, _, s₁, s₂ =>
      match s₁.view, s₂.view with
      | none, none => True
      | some P₁, some P₂ => HEq P₁.1 P₂.1 ∧ StackEq k P₁.2 P₂.2
      | _, _ => False

theorem stackEq_refl : ∀ (k : ℕ) {o : Option Ctx} {w : M.frame.W} (s : M.frame.Stack o w),
    StackEq k s s
  | 0, _, _, _ => trivial
  | _ + 1, none, _, _ => trivial
  | k + 1, some _, _, s => by
      unfold StackEq
      rcases s.view with _ | P
      · trivial
      · exact ⟨HEq.rfl, stackEq_refl k P.2⟩

theorem stackEq_push {H : Ctx} {w₁ w₂ : M.frame.W} {k : ℕ} (d₁ : M.frame.HomeData H w₁)
    (d₂ : M.frame.HomeData H w₂) (r₁ : M.frame.Stack H.home d₁.w₀)
    (r₂ : M.frame.Stack H.home d₂.w₀) :
    StackEq (k + 1) (Frame.Stack.push d₁ r₁) (Frame.Stack.push d₂ r₂) ↔
      HEq d₁ d₂ ∧ StackEq k r₁ r₂ := by
  simp only [StackEq, Frame.Stack.view_push]

theorem not_stackEq_push_absent {H : Ctx} {w₁ w₂ : M.frame.W} {k : ℕ}
    (d₁ : M.frame.HomeData H w₁) (r₁ : M.frame.Stack H.home d₁.w₀) :
    ¬ StackEq (k + 1) (Frame.Stack.push d₁ r₁)
      (Frame.Stack.absent : M.frame.Stack (some H) w₂) := by
  unfold StackEq
  rw [Frame.Stack.view_push, Frame.Stack.view_absent]
  exact id

theorem not_stackEq_absent_push {H : Ctx} {w₁ w₂ : M.frame.W} {k : ℕ}
    (d₂ : M.frame.HomeData H w₂) (r₂ : M.frame.Stack H.home d₂.w₀) :
    ¬ StackEq (k + 1) (Frame.Stack.absent : M.frame.Stack (some H) w₁)
      (Frame.Stack.push d₂ r₂) := by
  unfold StackEq
  rw [Frame.Stack.view_push, Frame.Stack.view_absent]
  exact id

/-- ⭐Two environments' **stacks agree on the first `k` homes** along an inclusion: the smaller
    one's and the larger one's restricted (`Env.UpAgree` is every `k`). -/
def Env.UpAgreeK (k : ℕ) {Γ Γ' : Ctx} (h : Γ.Le Γ') {w : M.frame.W} (env : M.Env Γ w)
    (env' : M.Env Γ' w) : Prop :=
  ∀ hU : ModalSys.upOn = true,
    StackEq k (env.up hU) (Frame.Stack.restrict (h.home hU).incl (env'.up hU))

theorem Env.UpAgree.toK {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hu : Env.UpAgree h env env') (k : ℕ) : Env.UpAgreeK k h env env' :=
  fun hU => by rw [hu hU]; exact stackEq_refl k _

theorem Env.upAgreeK_zero {Γ Γ' : Ctx} (h : Γ.Le Γ') {w : M.frame.W} (env : M.Env Γ w)
    (env' : M.Env Γ' w) : Env.UpAgreeK 0 h env env' :=
  fun _ => trivial

theorem Env.extend_upAgreeK {k : ℕ} {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hu : Env.UpAgreeK k h env env') (r : Root) {T : VarType}
    (o : M.frame.Dom T w) : Env.UpAgreeK k (h.insert r T) (env.extend r o) (env'.extend r o) :=
  fun hU => hu hU

/-- Into a `□`, agreeing environments push the same home on stacks agreeing one level less. -/
theorem Env.boxPush_upAgreeK {k : ℕ} {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W}
    {env : M.Env Γ w} {env' : M.Env Γ' w} (hag : Env.Agree h env env')
    (hw : ModalSys.Opt = true → Env.WitAgree h env env') (hu : Env.UpAgreeK k h env env')
    (w' : M.frame.Acc w) {c : M.frame.Back w'} :
    Env.UpAgreeK (k + 1) h.boxIn (env.boxPush w' c) (env'.boxPush w' c) := by
  intro hU
  change StackEq (k + 1) (Frame.Stack.push _ _) (Frame.Stack.restrict _ (Frame.Stack.push _ _))
  rw [Frame.Stack.restrict_push, stackEq_push]
  refine ⟨heq_of_eq (Frame.HomeData.mk_congr ?_ ?_), hu hU⟩
  · funext v T hv
    exact hag v T hv
  · funext y X hy
    exact hw (ModalSys.Opt_of_upOn hU) y X hy

theorem Env.diaPush_upAgreeK {k : ℕ} {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W}
    {env : M.Env Γ w} {env' : M.Env Γ' w} (hag : Env.Agree h env env')
    (hw : ModalSys.Opt = true → Env.WitAgree h env env') (hu : Env.UpAgreeK k h env env')
    {x : VarSymb} {X : VarType} (hr : Γ.ref x = some (.VTypeDia X))
    (w₁ : (M.posEval (env.ref x hr)).1) (hm : w₁.1 ∈ (M.posEval (env'.ref x (h.ref hr))).1)
    {c : M.frame.Back w₁.1} :
    Env.UpAgreeK (k + 1) (h.diaIn x) (env.diaPush x hr w₁ c)
      (env'.diaPush x (h.ref hr) ⟨w₁.1, hm⟩ c) :=
  Env.boxPush_upAgreeK hag hw hu w₁.1 (c := c)

theorem Env.optPush_upAgreeK {k : ℕ} {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W}
    {env : M.Env Γ w} {env' : M.Env Γ' w} (hu : Env.UpAgreeK k h env env') {y : VarSymb}
    {X : VarType} (hy : Γ.wit y = some X) (hd : (env.wit y X hy).Dom)
    (hd' : (env'.wit y X (h.wit y X hy)).Dom) :
    Env.UpAgreeK k (h.optIn y) (env.optPush y hy hd) (env'.optPush y (h.wit y X hy) hd') :=
  fun hU => hu hU

theorem Env.optPushT_upAgreeK {k : ℕ} {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W}
    {env : M.Env Γ w} {env' : M.Env Γ' w} (hu : Env.UpAgreeK k h env env') {y : VarSymb}
    {X : VarType} (hy : Γ.witT y = some X) (hd : (env.witT y hy).Dom)
    (hd' : (env'.witT y (h.witT hy)).Dom) :
    Env.UpAgreeK k (h.optInT y) (env.optPushT y hy hd) (env'.optPushT y (h.witT hy) hd') :=
  fun hU => hu hU

/-- ⭐**`sat_mono`'s `⇑` case**: agreeing environments whose stacks agree on the first `j + 1`
    homes have agreeing `⇑` environments at the same home world, or both an absent home. -/
theorem sat_up_monoK {Γ Γ' : Ctx} (h : Γ.Le Γ') (hU : ModalSys.upOn = true)
    (hh : Γ.home.isSome = true) {d : ℕ} {w : M.frame.W} {env : M.Env Γ w} {env' : M.Env Γ' w}
    (j : ℕ) (hag : Env.Agree h env env') (hw : ModalSys.Opt = true → Env.WitAgree h env env')
    (hu : Env.UpAgreeK (j + 1) h env env') (φ : WFF σ Γ.up d)
    (ih : ∀ {w₀ : M.frame.W} {E : M.Env Γ.up w₀} {E' : M.Env Γ'.up w₀},
      Env.Agree (h.up hU) E E' → (ModalSys.Opt = true → Env.WitAgree (h.up hU) E E') →
        Env.UpAgreeK j (h.up hU) E E' → (M.sat E' (WFF.mono (h.up hU) φ) ↔ M.sat E φ)) :
    M.sat env' (WFF.mono h (.up hU hh φ)) ↔ M.sat env (.up hU hh φ) := by
  rcases Γ with ⟨ty, wit, wd, ac, _ | H⟩
  · cases hh
  rcases Γ' with ⟨ty', wit', wd', ac', _ | H'⟩
  · exact (Ctx.HomeIncl.none_false _ (h.home hU).2).elim
  have hH : Ctx.HomeIncl H (some H') := (h.home hU).2
  change M.sat env' (.up hU (h.home_isSome hU hh) (WFF.mono (h.up hU) φ)) ↔ _
  rw [sat_up, sat_up]
  change satUpOf (env'.upPair (env'.up hU)) _ ↔ satUpOf (env.upPair (env.up hU)) _
  have hs := hu hU
  have key' := Frame.Stack.eq_of_view (env'.up hU)
  have key := Frame.Stack.eq_of_view (env.up hU)
  rcases hv' : (env'.up hU).view with _ | ⟨d', r'⟩ <;> rw [hv'] at key' <;>
    rcases hv : (env.up hU).view with _ | ⟨d₁, r₁⟩ <;> rw [hv] at key
  · change env'.up hU = Frame.Stack.absent at key'
    change env.up hU = Frame.Stack.absent at key
    rw [key', key, Env.upPair_absent, Env.upPair_absent]
    exact Iff.rfl
  · change env'.up hU = Frame.Stack.absent at key'
    change env.up hU = Frame.Stack.push d₁ r₁ at key
    rw [key', key, Frame.Stack.restrict_absent] at hs
    exact (not_stackEq_push_absent _ _ hs).elim
  · change env'.up hU = Frame.Stack.push d' r' at key'
    change env.up hU = Frame.Stack.absent at key
    rw [key', key, Frame.Stack.restrict_push] at hs
    exact (not_stackEq_absent_push _ _ hs).elim
  · change env'.up hU = Frame.Stack.push d' r' at key'
    change env.up hU = Frame.Stack.push d₁ r₁ at key
    rw [key', key, Frame.Stack.restrict_push, stackEq_push] at hs
    obtain ⟨hd, hr⟩ := hs
    obtain rfl := eq_of_heq hd
    rw [key', key, Env.upPair_push, Env.upPair_push]
    exact ih (Env.upEnvOf_agree hH hag _ _ _) (fun hO => Env.upEnvOf_witAgree hH hag _ _ _)
      (fun _ => hr)

theorem relSat_mono {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') :
    ∀ {n : ℕ} (ρ : Rel σ Γ n) (args : Fin n → M.frame.D w),
      relSat env' (Rel.mono h ρ) args ↔ relSat env ρ args
  | _, .R _, _ => Iff.rfl
  | _, .eval ρ t, args => by
      change relSat env' (Rel.mono h ρ) (Fin.cons (interp env' (Term.mono h t)) args) ↔
        relSat env ρ (Fin.cons (interp env t) args)
      rw [interp_mono hag t]
      exact relSat_mono hag ρ _

/-- ⭐**Satisfaction is unchanged by weakening**, given stacks agreeing on the homes the formula
    reads (`WFF.upReach`, docs §12.67 3f).  At `k = 0` it says an up-local formula does not read
    the stack at all. -/
theorem sat_monoK : ∀ {Γ Γ' : Ctx} {h : Γ.Le Γ'} {d : ℕ} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (k : ℕ), Env.Agree h env env' → (φ : WFF σ Γ d) → φ.upReach ≤ k →
    (ModalSys.Opt = true → Env.WitAgree h env env') → Env.UpAgreeK k h env env' →
    (M.sat env' (WFF.mono h φ) ↔ M.sat env φ)
  | _, _, _, _, _, _, _, _, hag, .atom ρ, _, _, _ => relSat_mono hag ρ Fin.elim0
  | _, _, _, _, _, _, _, _, hag, .eq t s, _, _, _ => by
      change interp _ (Term.mono _ t) = interp _ (Term.mono _ s) ↔ _
      rw [interp_mono hag t, interp_mono hag s]
      exact Iff.rfl
  | _, _, _, _, _, _, _, _, _, .top, _, _, _ => Iff.rfl
  | _, _, _, _, _, _, _, _, _, .bot, _, _, _ => Iff.rfl
  | _, _, _, _, _, _, _, k, hag, .and φ ψ, hk, hw, hu =>
      and_congr (sat_monoK k hag φ (le_trans (le_max_left _ _) hk) hw hu)
        (sat_monoK k hag ψ (le_trans (le_max_right _ _) hk) hw hu)
  | _, _, _, _, _, _, _, k, hag, .or φ ψ, hk, hw, hu =>
      or_congr (sat_monoK k hag φ (le_trans (le_max_left _ _) hk) hw hu)
        (sat_monoK k hag ψ (le_trans (le_max_right _ _) hk) hw hu)
  | _, _, _, _, _, _, _, k, hag, .imp φ ψ, hk, hw, hu =>
      imp_congr (sat_monoK k hag φ (le_trans (le_max_left _ _) hk) hw hu)
        (sat_monoK k hag ψ (le_trans (le_max_right _ _) hk) hw hu)
  | _, _, _, d, _, _, _, k, hag, .all _ φ, hk, hw, hu =>
      forall_congr' fun o => sat_monoK k (Env.extend_agree hag (.bnd d) o) φ hk
        (fun hO => Env.extend_witAgree (hw hO) _ o) (Env.extend_upAgreeK hu (.bnd d) o)
  | _, _, _, d, _, _, _, k, hag, .ex _ φ, hk, hw, hu =>
      exists_congr fun o => sat_monoK k (Env.extend_agree hag (.bnd d) o) φ hk
        (fun hO => Env.extend_witAgree (hw hO) _ o) (Env.extend_upAgreeK hu (.bnd d) o)
  | _, _, _, _, _, _, _, k, hag, .box φ, hk, hw, hu =>
      forall_congr' fun w' => forall_congr' fun c =>
        sat_monoK (k + 1) (Env.boxPush_agree hag w' (c := c) (c' := c)) φ
          (Nat.sub_le_iff_le_add.mp hk) (fun _ => Env.boxPush_witAgree hag w' (c := c) (c' := c))
          (Env.boxPush_upAgreeK hag hw hu w' (c := c))
  | _, _, h, _, _, env, env', k, hag, .dia x hx φ, hk, hw, hu => by
      have hk' : φ.upReach ≤ k + 1 := Nat.sub_le_iff_le_add.mp hk
      constructor
      · rintro ⟨X, h', w₂, c, hsat⟩
        obtain ⟨X₀, hr⟩ := hx
        have hXX : X₀ = X := by
          have h₂ := h.ref hr
          rw [h'] at h₂
          cases h₂
          rfl
        subst hXX
        have href := Env.ref_agree hag x hr
        refine ⟨X₀, hr, ⟨w₂.1, by rw [href]; exact w₂.2⟩, c, ?_⟩
        exact (sat_monoK (k + 1) (Env.diaPush_agree hag hr ⟨w₂.1, _⟩ w₂.2 (c := c) (c' := c)) φ
          hk' (fun _ => Env.diaPush_witAgree hag hr _ _ (c := c) (c' := c))
          (Env.diaPush_upAgreeK hag hw hu hr _ _)).mp hsat
      · rintro ⟨X, hr, w₁, c, hsat⟩
        have href := Env.ref_agree hag x hr
        exact ⟨X, h.ref hr, ⟨w₁.1, by rw [← href]; exact w₁.2⟩, c,
          (sat_monoK (k + 1) (Env.diaPush_agree hag hr w₁ _ (c := c) (c' := c)) φ hk'
          (fun _ => Env.diaPush_witAgree hag hr _ _ (c := c) (c' := c))
          (Env.diaPush_upAgreeK hag hw hu hr _ _ (c := c))).mpr hsat⟩
  | _, _, h, _, _, env, env', k, hag, .optx hO .arrow y hy φ, hk, hw, hu => by
      have hw' := hw hO
      obtain ⟨X₀, hy₀⟩ := hy
      constructor
      · rintro ⟨X, h', hd, hsat⟩
        have hXX : X₀ = X := by
          have h₂ := h.wit y X₀ hy₀
          rw [h'] at h₂
          cases h₂
          rfl
        subst hXX
        have he := hw' y X₀ hy₀
        have hd₀ : (env.wit y X₀ hy₀).Dom := by rw [he]; exact hd
        have hc : (env'.wit y X₀ h').get hd = (env.wit y X₀ hy₀).get hd₀ :=
          Part.get_eq_of_mem (he ▸ Part.get_mem hd₀) hd
        exact ⟨X₀, hy₀, hd₀,
          (sat_monoK k (Env.optPush_agree hag hy₀ hd₀ hd hc) φ hk (fun _ => hw')
            (Env.optPush_upAgreeK hu _ _ _)).mp hsat⟩
      · rintro ⟨X, hy', hd, hsat⟩
        have he := hw' y X hy'
        have hd' : (env'.wit y X (h.wit y X hy')).Dom := by rw [← he]; exact hd
        refine ⟨X, h.wit y X hy', hd', ?_⟩
        have hc : (env'.wit y X (h.wit y X hy')).get hd' = (env.wit y X hy').get hd :=
          Part.get_eq_of_mem (he ▸ Part.get_mem hd) hd'
        exact (sat_monoK k (Env.optPush_agree hag hy' hd hd' hc) φ hk (fun _ => hw')
          (Env.optPush_upAgreeK hu _ _ _)).mpr hsat
  | _, _, h, _, _, _, _, 0, _, .up hU hh φ, hk, _, _ => absurd hk (by simp [WFF.upReach])
  | _, _, h, _, _, _, _, j + 1, hag, .up hU hh φ, hk, hw, hu =>
      sat_up_monoK h hU hh j hag hw hu φ
        (fun hag' hw' hu' => sat_monoK j hag' φ (Nat.le_of_succ_le_succ hk) hw' hu')
  | _, _, h, _, _, env, env', k, hag, .optx hO .ident y hy φ, hk, hw, hu => by
      obtain ⟨X₀, hy₀⟩ := hy
      have he := (Env.witT_agree hag hy₀ (h.witT hy₀)).symm
      constructor
      · rintro ⟨X, h', hd, hsat⟩
        have hXX : X₀ = X := by
          have h₂ := h.witT hy₀
          rw [h'] at h₂
          cases h₂
          rfl
        subst hXX
        have hd₀ : (env.witT y hy₀).Dom := by rw [he]; exact hd
        have hc : (env'.witT y (h.witT hy₀)).get hd = (env.witT y hy₀).get hd₀ :=
          Part.get_eq_of_mem (he ▸ Part.get_mem hd₀) hd
        exact ⟨X₀, hy₀, hd₀,
          (sat_monoK k (Env.optPushT_agree hag hy₀ hd₀ hd hc) φ hk hw
            (Env.optPushT_upAgreeK hu _ _ _)).mp hsat⟩
      · rintro ⟨X, hy', hd, hsat⟩
        obtain rfl : X₀ = X := Option.some.inj (hy₀.symm.trans hy')
        have hd' : (env'.witT y (h.witT hy₀)).Dom := by rw [← he]; exact hd
        refine ⟨X₀, h.witT hy₀, hd', ?_⟩
        have hc : (env'.witT y (h.witT hy₀)).get hd' = (env.witT y hy₀).get hd :=
          Part.get_eq_of_mem (he ▸ Part.get_mem hd) hd'
        exact (sat_monoK k (Env.optPushT_agree hag hy₀ hd hd' hc) φ hk hw
          (Env.optPushT_upAgreeK hu _ _ _)).mpr hsat
  | _, _, _, _, _, _, _, _, hag, .here hT s t _, _, _, _ => by
      change Model.Realised hT (interp _ (Term.mono _ s)) (interp _ (Term.mono _ t)) ↔ _
      rw [interp_mono hag s, interp_mono hag t]
      exact Iff.rfl
  | _, _, _, _, _, _, _, _, hag, .back hB L s t, _, _, _ => by
      change Model.Backs L (interp _ (Term.mono _ s)) (interp _ (Term.mono _ t)) ↔ _
      rw [interp_mono hag s, interp_mono hag t]
      exact Iff.rfl
  | _, _, _, d, _, _, _, k, hag, .retS hB S t Φ, hk, hw, hu =>
      exists_congr fun a => exists_congr fun c => exists_congr fun e =>
        and_congr (sat_monoK (k + 1)
          (Env.extend_agree (Env.boxPush_agree hag a (c := c) (c' := c)) (.bnd d) e) Φ
          (Nat.sub_le_iff_le_add.mp hk) (fun _ => Env.extend_witAgree
            (Env.boxPush_witAgree hag a (c := c) (c' := c)) _ e)
          (Env.extend_upAgreeK (Env.boxPush_upAgreeK hag hw hu a (c := c)) (.bnd d) e))
          (by rw [interp_mono hag t])
  | _, _, h, d, _, env, env', k, hag, .retxS hB y hy S t Φ, hk, hw, hu => by
      have hk' : Φ.upReach ≤ k + 1 := Nat.sub_le_iff_le_add.mp hk
      constructor
      · rintro ⟨Y, h', a, c, e, hsat, hr⟩
        obtain ⟨Y₀, hy₀⟩ := hy
        have hYY : Y₀ = Y := by
          have h₂ := h.ref hy₀
          rw [h'] at h₂
          cases h₂
          rfl
        subst hYY
        have href := Env.ref_agree hag y hy₀
        refine ⟨Y₀, hy₀, ⟨a.1, by rw [href]; exact a.2⟩, c, e, ?_, ?_⟩
        · exact (sat_monoK (k + 1)
            (Env.extend_agree (Env.diaPush_agree hag hy₀ ⟨a.1, _⟩ a.2 (c := c) (c' := c))
              (.bnd d) e) Φ hk'
            (fun _ => Env.extend_witAgree (Env.diaPush_witAgree hag hy₀ _ _ (c := c) (c' := c)) _ e)
            (Env.extend_upAgreeK (Env.diaPush_upAgreeK hag hw hu hy₀ _ _)
              (.bnd d) e)).mp hsat
        · rw [interp_mono hag t] at hr
          exact hr
      · rintro ⟨Y, hr', a, c, e, hsat, hr⟩
        have href := Env.ref_agree hag y hr'
        refine ⟨Y, h.ref hr', ⟨a.1, by rw [← href]; exact a.2⟩, c, e,
          (sat_monoK (k + 1)
            (Env.extend_agree (Env.diaPush_agree hag hr' a _ (c := c) (c' := c)) (.bnd d) e) Φ hk'
            (fun _ => Env.extend_witAgree (Env.diaPush_witAgree hag hr' _ _ (c := c) (c' := c)) _ e)
            (Env.extend_upAgreeK (Env.diaPush_upAgreeK hag hw hu hr' a _ (c := c))
              (.bnd d) e)).mpr hsat,
          ?_⟩
        rw [interp_mono hag t]
        exact hr
  | _, _, _, d, _, _, _, k, hag, .link hV hF t Φ, hk, hw, hu =>
      forall_congr' fun a => forall_congr' fun c => by
        rw [interp_mono hag t]
        exact sat_monoK (k + 1)
          (Env.extend_agree (Env.boxPush_agree hag a (c := c) (c' := c)) (.bnd d) _) Φ
          (Nat.sub_le_iff_le_add.mp hk) (fun _ => Env.extend_witAgree
            (Env.boxPush_witAgree hag a (c := c) (c' := c)) _ _)
          (Env.extend_upAgreeK (Env.boxPush_upAgreeK hag hw hu a (c := c)) (.bnd d) _)
  | _, _, h, d, _, env, env', k, hag, .linkx hV hF y hy t Φ, hk, hw, hu => by
      have hk' : Φ.upReach ≤ k + 1 := Nat.sub_le_iff_le_add.mp hk
      constructor
      · rintro ⟨Y, h', a, c, hsat⟩
        obtain ⟨Y₀, hy₀⟩ := hy
        have hYY : Y₀ = Y := by
          have h₂ := h.ref hy₀
          rw [h'] at h₂
          cases h₂
          rfl
        subst hYY
        have href := Env.ref_agree hag y hy₀
        refine ⟨Y₀, hy₀, ⟨a.1, by rw [href]; exact a.2⟩, c, ?_⟩
        rw [interp_mono hag t] at hsat
        exact (sat_monoK (k + 1)
          (Env.extend_agree (Env.diaPush_agree hag hy₀ ⟨a.1, _⟩ a.2 (c := c) (c' := c))
            (.bnd d) _) Φ hk'
          (fun _ => Env.extend_witAgree (Env.diaPush_witAgree hag hy₀ _ _ (c := c) (c' := c)) _
            (M.sideOf hV _ (interp env t) a.1))
          (Env.extend_upAgreeK (Env.diaPush_upAgreeK hag hw hu hy₀ _ _)
            (.bnd d) _)).mp hsat
      · rintro ⟨Y, hr', a, c, hsat⟩
        have href := Env.ref_agree hag y hr'
        refine ⟨Y, h.ref hr', ⟨a.1, by rw [← href]; exact a.2⟩, c, ?_⟩
        rw [interp_mono hag t]
        exact (sat_monoK (k + 1)
          (Env.extend_agree (Env.diaPush_agree hag hr' a _ (c := c) (c' := c)) (.bnd d) _) Φ
          hk' (fun _ => Env.extend_witAgree
            (Env.diaPush_witAgree hag hr' _ _ (c := c) (c' := c)) _ _)
          (Env.extend_upAgreeK (Env.diaPush_upAgreeK hag hw hu hr' a _ (c := c))
            (.bnd d) _)).mpr hsat

/-- ⭐Satisfaction is unchanged by weakening. -/
theorem sat_mono {Γ Γ' : Ctx} {h : Γ.Le Γ'} {d : ℕ} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') (φ : WFF σ Γ d)
    (_hw : ModalSys.Opt = true → Env.WitAgree h env env' := by wit_triv)
    (_hu : Env.UpAgree h env env' := by
      first | (intro _; exact (Frame.Stack.restrict_self _ _ _).symm) | up_triv) :
    M.sat env' (WFF.mono h φ) ↔ M.sat env φ :=
  sat_monoK φ.upReach hag φ le_rfl _hw (_hu.toK _)

/-- ⭐**An up-local formula does not read the stack**: environments with the same objects and
    witnesses agree on it, whatever their homes. -/
theorem sat_upLocal {Γ : Ctx} {d : ℕ} {w : M.frame.W} {env env' : M.Env Γ w}
    (hv : ∀ v T (h : Γ v = some T), env v T h = env' v T h)
    (hw : ∀ y X (h : Γ.wit y = some X), env.wit y X h = env'.wit y X h) (φ : WFF σ Γ d)
    (hφ : φ.upReach = 0) : M.sat env' (WFF.mono (Ctx.Le.refl Γ) φ) ↔ M.sat env φ :=
  sat_monoK 0 (h := Ctx.Le.refl Γ) hv φ hφ.le (fun _ => hw) (Env.upAgreeK_zero _ _ _)

/-! ## Equality -/

/-! ## With `⇑` off, the arrow back drops out -/

/-- With `⇑` off, a quantifier over arrows out and arrows back is one over arrows out. -/
theorem forall_back_off {w : M.frame.W} {P : (a : M.frame.Acc w) → M.frame.Back a → Prop}
    (hU : ModalSys.upOn = false := by up_false_scope) :
    (∀ a c, P a c) ↔ ∀ a, P a (M.frame.someBack a) :=
  ⟨fun h a => h a _, fun h a c => by rw [Frame.Back.eq_some _ hU c]; exact h a⟩

/-- With `⇑` off, an arrow out and an arrow back are an arrow out. -/
theorem exists_back_off {w : M.frame.W} {P : (a : M.frame.Acc w) → M.frame.Back a → Prop}
    (hU : ModalSys.upOn = false := by up_false_scope) :
    (∃ a c, P a c) ↔ ∃ a, P a (M.frame.someBack a) :=
  ⟨fun ⟨a, c, h⟩ => ⟨a, by rwa [Frame.Back.eq_some _ hU c] at h⟩, fun ⟨a, h⟩ => ⟨a, _, h⟩⟩

/-- ⭐**`□` with `⇑` off** ranges over the arrows out alone: every arrow back is the default
    (`Frame.Back.eq_some`). -/
theorem sat_box_off {Γ : Ctx} {d : ℕ} {w : M.frame.W} (env : M.Env Γ w) (φ : WFF σ Γ.boxIn d)
    (hU : ModalSys.upOn = false := by up_false_scope) :
    M.sat env (.box φ) ↔ ∀ w' : M.frame.Acc w, M.sat (env.boxPush w') φ :=
  ⟨fun h w' => h w' _, fun h w' c => by rw [Frame.Back.eq_some _ hU c]; exact h w'⟩

/-- ⭐**`◇_x` with `⇑` off** is witnessed by an arrow out of `x`'s extent alone. -/
theorem sat_dia_off {Γ : Ctx} {d : ℕ} {w : M.frame.W} (env : M.Env Γ w) (x : VarSymb)
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (φ : WFF σ (Γ.diaIn x) d)
    (hU : ModalSys.upOn = false := by up_false_scope) :
    M.sat env (.dia x hx φ) ↔ ∃ (X : VarType) (h : Γ.ref x = some (.VTypeDia X))
      (w' : (M.posEval (env.ref x h)).1), M.sat (env.diaPush x h w') φ :=
  ⟨fun ⟨X, h, w', c, hs⟩ => ⟨X, h, w', by rwa [Frame.Back.eq_some _ hU c] at hs⟩,
    fun ⟨X, h, w', hs⟩ => ⟨X, h, w', _, hs⟩⟩

/-- ⭐The defined equality holds exactly when the values are equal. -/
theorem sat_eqRec : ∀ {Γ : Ctx} {d : ℕ} {w : M.frame.W} (env : M.Env Γ w) (T : VarType)
    {a : Ann T} (t s : Term σ Γ T a),
    M.sat env (eqRec T t s : WFF σ Γ d) ↔ interp env t = interp env s
  | _, _, _, env, .Var, .var, t, s => iff_of_eq (congrArg (M.sat env) (eqRec_Var t s))
  | _, _, _, _, .VTypeOne, .one, .unit, .unit => ⟨fun _ => rfl, fun _ => trivial⟩
  | _, _, _, env, .VTypeProd A B, .prod _ _, .pair t₁ t₂, .pair s₁ s₂ => by
      change M.sat env (eqRec A t₁ s₁) ∧ M.sat env (eqRec B t₂ s₂) ↔
        (interp env t₁, interp env t₂) = (interp env s₁, interp env s₂)
      rw [sat_eqRec env A t₁ s₁, sat_eqRec env B t₂ s₂, Prod.mk.injEq]
  | _, _, w, env, .VTypeBox A, .box _, .boxtm t, .boxtm s => by
      change (∀ (w' : M.frame.Acc w) (c : M.frame.Back w'),
        M.sat (env.boxPush w' c) (eqRec A t s)) ↔ _
      rw [forall_congr' fun w' => forall_congr' fun c => sat_eqRec (env.boxPush w' c) A t s]
      constructor
      · intro hall
        apply M.nec_inj
        funext w'
        rw [box_beta env t w' (M.frame.someBack w'), box_beta env s w' (M.frame.someBack w')]
        exact hall w' _
      · intro heq w' c
        rw [← box_beta env t w' c, ← box_beta env s w' c, heq]
  | _, _, _, env, .VTypeDia A, .dia x _, .diatm _ hx t, .diatm _ _ s => by
      obtain ⟨X, hr⟩ := hx
      constructor
      · intro hno
        refine M.pos_inj ?_ fun hSh => ?_
        · rw [dia_beta env _ hr _ (fun w' => M.frame.someBack w'.1),
            dia_beta env _ hr _ (fun w' => M.frame.someBack w'.1)]
          refine Sigma.ext rfl (heq_of_eq (funext fun w' => ?_))
          by_contra hne
          exact hno ⟨X, hr, w', M.frame.someBack w'.1,
            fun hsat => hne ((sat_eqRec _ A t s).mp hsat)⟩
        · change domSh hSh (interp env (Term.diatm x _ t)) =
            domSh hSh (interp env (Term.diatm x _ s))
          rw [domSh_interp, domSh_interp]
          exact termShp_ann _ 0 _ _
      · rintro heq ⟨X', hr', w', c, hneg⟩
        apply hneg
        have hpos := congrArg M.posEval heq
        rw [dia_beta env _ hr' _ (fun w' => M.frame.someBack w'.1),
          dia_beta env _ hr' _ (fun w' => M.frame.someBack w'.1)] at hpos
        refine (sat_eqRec _ A t s).mpr ?_
        rw [interp_diaPush_back env hr' w' c (M.frame.someBack w'.1) t,
          interp_diaPush_back env hr' w' c (M.frame.someBack w'.1) s]
        exact congrFun (eq_of_heq (Sigma.mk.inj hpos).2) w'
end Model

end V12M
