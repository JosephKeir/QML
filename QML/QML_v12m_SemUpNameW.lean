import QML.QML_v12m_SemUpName

/-!
# QML v12m — (N◇), a back witness is a home witness, semantically

`Proof.up_nameW` (docs §12.72): from `◇⇑ψ`, a fresh witness root `u` at home with
`◇⇑(ψ ∧ q ≈ u°)`.  Sound because `⇑` returns to the home world itself: the successor where `⇑ψ`
holds reads the witness `q` as an optional object of the home's own domain, so `u` can be it.

* ⭐`Env.addWit`: a fresh witness root with an optional value; `sat_weakenW`: weakening along it.
* ⭐`sat_witEq_val`: a witness is the optional object `(z, c)` (`witEq` against its own content)
  exactly when it is present where `z` is, with content `c`'s value.
* ⭐`sat_up_nameW`: (N◇)'s semantic content.
-/

namespace V12M

variable [ModalSys]

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-! ## A witness root with an optional value -/

section AddWit

variable {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) {u : ℕ} (hu : Γ.RootFresh (.free u))
  (X : VarType) (P : Part (M.frame.Dom X w))

/-- ⭐**Declare a witness root with an optional value** (`Ctx.addWit`): the objects, the stack and
    the other witnesses as they were, the root `free u` with `P`. -/
def Env.addWit : M.Env (Γ.addWit u X) w where
  val v T h := env.val v T (Ctx.addWit_ty_some h)
  wit y Y h :=
    if hy : y = .root (.free u) then
      cast (congrArg (fun T => Part (M.frame.Dom T w))
        ((Ctx.addWit_wit h).resolve_left fun h' => by
          rw [hu.wit y (by rw [hy]; rfl)] at h'
          cases h').2.symm) P
    else env.wit y Y ((Ctx.addWit_wit h).resolve_right fun h' => hy h'.1)
  opened z Z hz hv := by
    have hzr : z ≠ .root (.free u) := fun he => by
      subst he
      have h₀ := Ctx.addWit_ty_some hv
      rw [hu.ty _ rfl] at h₀
      cases h₀
    obtain ⟨hd, he⟩ :=
      env.opened z Z ((Ctx.addWit_wit hz).resolve_right fun h' => hzr h'.1) (Ctx.addWit_ty_some hv)
    simp only [dif_neg hzr]
    exact ⟨hd, he⟩
  up := env.up

/-- Soundness's home hypothesis through a witness root: the objects are as they were. -/
theorem Env.hup_addWit
    (hup : ∀ hU : ModalSys.upOn = true, Γ.HomesNPL ∧ StackOT (env.up hU) ∧ env.Linked hU) :
    ∀ hU : ModalSys.upOn = true, (Γ.addWit u X).HomesNPL ∧
      StackOT ((env.addWit hu X P).up hU) ∧ (env.addWit hu X P).Linked hU :=
  fun hU => ⟨(hup hU).1, (hup hU).2.1, fun hl H hH d s hs => by
    obtain ⟨a, ha⟩ := (hup hU).2.2 hl H hH d s hs
    exact ⟨a, fun u' A hu' hv => ha u' A hu' (Ctx.addWit_ty_some hv)⟩⟩

theorem Env.addWit_wit_self (h : (Γ.addWit u X).wit (.root (.free u)) = some X) :
    (env.addWit hu X P).wit (.root (.free u)) X h = P := by
  change dite _ _ _ = P
  rw [dif_pos rfl]
  exact cast_eq _ _

theorem Env.addWit_wit_ne {y : VarSymb} {Y : VarType} (h : (Γ.addWit u X).wit y = some Y)
    (hy : y ≠ .root (.free u)) (h' : Γ.wit y = some Y) :
    (env.addWit hu X P).wit y Y h = env.wit y Y h' := by
  change dite _ _ _ = _
  rw [dif_neg hy]

theorem Env.agree_addWit : Env.Agree (Ctx.le_addWit hu X) env (env.addWit hu X P) :=
  fun _ _ _ => rfl

theorem Env.witAgree_addWit : Env.WitAgree (Ctx.le_addWit hu X) env (env.addWit hu X P) :=
  fun y Y hy => by
    have hy' : y ≠ .root (.free u) := fun he => by
      subst he
      rw [hu.wit _ rfl] at hy
      cases hy
    exact (Env.addWit_wit_ne env hu X P _ hy' hy).symm

theorem Env.upAgree_addWit : Env.UpAgree (Ctx.le_addWit hu X) env (env.addWit hu X P) :=
  fun hU => (Frame.Stack.restrict_self Γ.home _ (env.up hU)).symm

/-- ⭐**Weakening by a witness root**: a formula without it holds as before. -/
theorem sat_weakenW {d : ℕ} (φ : WFF σ Γ d) :
    M.sat (env.addWit hu X P) (WFF.mono (Ctx.le_addWit hu X) φ) ↔ M.sat env φ :=
  sat_mono (Env.agree_addWit env hu X P) φ (fun _ => Env.witAgree_addWit env hu X P)
    (Env.upAgree_addWit env hu X P)

end AddWit

/-! ## Two witnesses are equal -/

/-- In the view of a present witness its content address holds its content. -/
theorem Env.optPush_ref_content {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) {y : VarSymb}
    {X : VarType} (hy : Γ.wit y = some X) (hd : (env.wit y X hy).Dom)
    (h : (Γ.optIn y).ref (.step y .dia) = some X) :
    (env.optPush y hy hd).ref (.step y .dia) h = (env.wit y X hy).get hd := by
  rw [Env.ref_of_nonproj _ rfl h (Ctx.optIn_content hy)]
  change (if hv : VarSymb.step y .dia = .step y .dia then _ else _) = _
  rw [dif_pos rfl]

/-- ⭐**A witness is the optional object `(z, c)`** (`witEq` against its own content) exactly when
    it is present where `z` is, with content `c`'s value there. -/
theorem sat_witEq_val (hO : ModalSys.Opt = true) {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    {X Y : VarType} {z z' : VarSymb} (hz : Γ.wit z = some Y) (hz' : Γ.wit z' = some X)
    {a : Ann X} (c : Term σ (Γ.optIn z) X a) :
    M.sat env (witEq hO X ⟨Y, hz⟩ ⟨X, hz'⟩ c
        (Term.eta (.step z' .dia) X (Ctx.ref_optIn_content hz')) : WFF σ Γ 0) ↔
      env.wit z' X hz' = ⟨(env.wit z Y hz).Dom, fun hd => interp (env.optPush z hz hd) c⟩ := by
  have hz₂ : (Γ.optIn z).wit z' = some X := (Ctx.le_optIn Γ z).wit z' X hz'
  -- the two contents, read two views in
  have key : ∀ (hd : (env.wit z Y hz).Dom) (hd' : (env.wit z' X hz').Dom),
      M.sat ((env.optPush z hz hd).optPush z' hz₂ hd')
        (eqH hO X (Term.mono (Ctx.le_optIn _ z') c)
          (Term.mono ((Ctx.le_optIn Γ z).optIn z')
            (Term.eta (.step z' .dia) X (Ctx.ref_optIn_content hz'))) : WFF σ _ 0) ↔
        interp (env.optPush z hz hd) c = (env.wit z' X hz').get hd' := by
    intro hd hd'
    rw [sat_eqH hO,
      interp_mono (Env.agree_optPush (env.optPush z hz hd) hz₂ hd'),
      interp_mono (Env.optPush_agree (Env.agree_optPush env hz hd) hz' hd' hd' rfl),
      interp_eta, Env.optPush_ref_content]
  constructor
  · intro H
    have both : ∀ (hd : (env.wit z Y hz).Dom ∨ (env.wit z' X hz').Dom),
        ∃ (hd₁ : (env.wit z Y hz).Dom) (hd₂ : (env.wit z' X hz').Dom),
          interp (env.optPush z hz hd₁) c = (env.wit z' X hz').get hd₂ := by
      intro hor
      obtain ⟨X₁, h₁, hd₁, X₂, h₂, hd₂, hs⟩ := H (hor.elim
        (fun hd => Or.inl ⟨Y, hz, hd, trivial⟩) (fun hd' => Or.inr ⟨X, hz', hd', trivial⟩))
      obtain rfl : Y = X₁ := Option.some.inj (hz.symm.trans h₁)
      obtain rfl : X = X₂ := Option.some.inj (hz₂.symm.trans h₂)
      exact ⟨hd₁, hd₂, (key hd₁ hd₂).mp hs⟩
    refine Part.ext' ⟨fun hd' => (both (.inr hd')).1, fun hd => (both (.inl hd)).2.1⟩
      fun hd' hd => ?_
    exact (both (.inl hd)).2.2.symm
  · intro he hor
    have hdz : (env.wit z Y hz).Dom ↔ (env.wit z' X hz').Dom := by rw [he]
    have hd : (env.wit z Y hz).Dom := by
      rcases hor with ⟨X₁, h₁, hd₁, -⟩ | ⟨X₁, h₁, hd₁, -⟩
      · obtain rfl : Y = X₁ := Option.some.inj (hz.symm.trans h₁)
        exact hd₁
      · obtain rfl : X = X₁ := Option.some.inj (hz'.symm.trans h₁)
        exact hdz.mpr hd₁
    have hd' : (env.wit z' X hz').Dom := hdz.mp hd
    refine ⟨Y, hz, hd, X, hz₂, hd', (key hd hd').mpr ?_⟩
    have e := Part.get_eq_get_of_eq _ hd' he
    exact e.symm

/-! ## (N◇) -/

section UpNameW

variable {Γ : Ctx} (hU : ModalSys.upOn = true) {w : M.frame.W} (env : M.Env Γ w) {u : ℕ}
  (hu : Γ.RootFresh (.free u)) {X : VarType} (P : Part (M.frame.Dom X w)) (w' : M.frame.Acc w)
  (c : M.frame.Back w')

/-- `⇑`'s environment from a successor, before and after a witness root is added at home: the
    objects agree. -/
theorem Env.upEnvOf_boxPush_addWit_agree :
    Env.Agree (Ctx.le_up_boxIn_addWit hU hu X)
      ((env.boxPush w' c).upEnvOf (env.boxHome w' (c hU)) (env.up hU))
      (((env.addWit hu X P).boxPush w' c).upEnvOf ((env.addWit hu X P).boxHome w' (c hU))
        ((env.addWit hu X P).up hU)) := by
  intro v T hv
  rcases Ctx.upFrom_cases hv with ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
  · rw [Env.upEnvOf_val, Env.upEnvOf_val, Env.upVal_shift, Env.upVal_shift]
    rfl
  · rw [Env.upEnvOf_val, Env.upEnvOf_val, Env.upVal_back, Env.upVal_back]
    rw [Env.ref_agree (Env.boxPush_agree (Env.agree_addWit env hu X P) w' (c := c) (c' := c)) n
      (Ctx.backTy_ref hv).2]
    rfl

/-- The same for the witnesses. -/
theorem Env.upEnvOf_boxPush_addWit_witAgree :
    Env.WitAgree (Ctx.le_up_boxIn_addWit hU hu X)
      ((env.boxPush w' c).upEnvOf (env.boxHome w' (c hU)) (env.up hU))
      (((env.addWit hu X P).boxPush w' c).upEnvOf ((env.addWit hu X P).boxHome w' (c hU))
        ((env.addWit hu X P).up hU)) := by
  intro y Y hy
  rcases Ctx.upFrom_wit_cases hy with ⟨y', rfl, hy'⟩ | hb
  · rw [Env.upEnvOf_wit, Env.upEnvOf_wit, Env.upWit_shift, Env.upWit_shift]
    exact Env.witAgree_addWit env hu X P y' Y hy'
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hb
    obtain rfl := VarSymb.eq_of_backOf hx
    rw [Env.upEnvOf_wit, Env.upEnvOf_wit, Env.upWit_back, Env.upWit_back]
    rw [Env.ref_agree (Env.boxPush_agree (Env.agree_addWit env hu X P) w' (c := c) (c' := c)) x
      (Ctx.backWit_ref hy).2]
    rfl

/-- The same for the stacks: adding a witness root at home changes no home. -/
theorem Env.upEnvOf_boxPush_addWit_upAgree :
    Env.UpAgree (Ctx.le_up_boxIn_addWit hU hu X)
      ((env.boxPush w' c).upEnvOf (env.boxHome w' (c hU)) (env.up hU))
      (((env.addWit hu X P).boxPush w' c).upEnvOf ((env.addWit hu X P).boxHome w' (c hU))
        ((env.addWit hu X P).up hU)) :=
  fun _ => (Frame.Stack.restrict_self Γ.home _ (env.up hU)).symm

/-- ⭐**(N◇), semantically**: where `◇⇑ψ` holds, some optional object at home, as the fresh witness
    root `u`, makes `◇⇑(ψ ∧ q ≈ u°)` hold: the one `q` reads along the witnessing pair. -/
theorem sat_up_nameW {Y : VarType} (q : VarSymb) (hq : Γ.boxIn.up.wit q = some Y) {a : Ann X}
    (c : Term σ (Γ.boxIn.up.optIn q) X a) (ψ : WFF σ Γ.boxIn.up 0)
    (h : M.sat env (WFF.posUp hU ψ)) :
    ∃ P : Part (M.frame.Dom X w), M.sat (env.addWit hu X P) (WFF.upNamedW hU u hu q hq c ψ) := by
  have key : ∀ {Γ₀ : Ctx} (E : M.Env Γ₀ w) (w' : M.frame.Acc w) (c : M.frame.Back w')
      (χ : WFF σ Γ₀.boxIn.up 0), M.sat (E.boxPush w' c) (.up hU rfl χ) ↔
        M.sat ((E.boxPush w' c).upEnvOf (E.boxHome w' (c hU)) (E.up hU)) χ := by
    intro Γ₀ E w' c χ
    rw [sat_up]
    change M.satUpOf ((E.boxPush w' c).upPair
      (Frame.Stack.push (E.boxHome w' (c hU)) (E.up hU))) _ ↔ _
    rw [Env.upPair_push, satUpOf_some]
  have hex : ∃ (w' : M.frame.Acc w) (c : M.frame.Back w'),
      M.sat (env.boxPush w' c) (.up hU rfl ψ) := by
    by_contra hne
    exact h fun w' c hw' => hne ⟨w', c, hw'⟩
  obtain ⟨w₁, c₁, hw'⟩ := hex
  rw [key] at hw'
  set U := (env.boxPush w₁ c₁).upEnvOf (env.boxHome w₁ (c₁ hU)) (env.up hU)
  set P : Part (M.frame.Dom X w) := ⟨(U.wit q Y hq).Dom, fun hd => interp (U.optPush q hq hd) c⟩
  refine ⟨P, ?_⟩
  intro hall
  refine hall w₁ c₁ ((key _ w₁ c₁ _).mpr ?_)
  change M.sat _ _ ∧ M.sat _ _
  refine ⟨?_, ?_⟩
  · exact (sat_mono (Env.upEnvOf_boxPush_addWit_agree hU env hu _ w₁ c₁) ψ
      (fun _ => Env.upEnvOf_boxPush_addWit_witAgree hU env hu _ w₁ c₁)
      (Env.upEnvOf_boxPush_addWit_upAgree hU env hu _ w₁ c₁)).mpr hw'
  · rw [sat_witEq_val (ModalSys.Opt_of_upOn hU) _ ((Ctx.le_up_boxIn_addWit hU hu X).wit q Y hq)
      (Ctx.wit_up_boxIn_addWit hU hu X)]
    have hw := Env.upEnvOf_boxPush_addWit_witAgree hU env hu P w₁ c₁ q Y hq
    refine ((Env.upWit_shift ((env.addWit hu X P).boxPush w₁ c₁)
      ((env.addWit hu X P).boxHome w₁ (c₁ hU)) (.root (.free u)) X
      (Ctx.wit_up_boxIn_addWit hU hu X)).trans
        (Env.addWit_wit_self env hu X P (Ctx.wit_up_boxIn_addWit hU hu X))).trans ?_
    refine Part.ext' (by change (U.wit q Y hq).Dom ↔ _; rw [hw]) fun h₁ h₂ => ?_
    exact (interp_mono (Env.optPush_agree (Env.upEnvOf_boxPush_addWit_agree hU env hu P w₁ c₁)
      hq h₁ h₂ (Part.get_eq_get_of_eq (U.wit q Y hq) h₁ hw).symm) c).symm

end UpNameW

end Model

end V12M
