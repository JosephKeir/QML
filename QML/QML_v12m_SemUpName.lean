import QML.QML_v12m_SemUp
import QML.QML_v12m_SemEqH
import QML.QML_v12m_SemCollapse

/-!
# QML v12m — (N), a round-trip value is a home object, semantically

`Proof.up_name` (docs §12.68, 3b-3d): from `◇⇑ψ`, a fresh root `z` at home with `◇⇑(ψ ∧ b ≡ z°)`.
Sound because `⇑` returns to the home world itself: the successor where `⇑ψ` holds reads `b` in
the home's own domain, so `z` can be that object.

* `Frame.Stack.restrict_self`: restricting a stack to the same homes changes nothing.
* `Model.Env.upEnvOf_boxPush_extend_agree` (and `_witAgree`, `_upAgree`): adding a root at home
  leaves `⇑`'s environment from a successor as it was.
* ⭐`Model.sat_up_name`.
-/

namespace V12M

variable [ModalSys]

/-- Restricting a stack to the same homes changes nothing. -/
theorem Frame.StackC.restrict_self {σ : Signature} {F : Frame.{u, v} σ} :
    (H : Ctx) → (h : Ctx.HomeIncl H (some H)) → {w : F.W} → (s : F.StackC H w) →
      Frame.StackC.restrict H H h s = s
  | ⟨_, _, _, _, none⟩, _, _, s => by
      rcases s with _ | ⟨d, ⟨⟩⟩ <;> rfl
  | ⟨_, _, _, _, some H₀⟩, h, _, s => by
      rcases s with _ | ⟨d, s₀⟩
      · rfl
      · simp only [Frame.StackC.restrict, Frame.StackC.restrict_self H₀ h.2.2 s₀]
        rfl

theorem Frame.Stack.restrict_self {σ : Signature} {F : Frame.{u, v} σ} :
    (o : Option Ctx) → (h : match o with | none => True | some H => Ctx.HomeIncl H o) →
      {w : F.W} → (s : F.Stack o w) → Frame.Stack.restrict (o := o) (o' := o) h s = s
  | none, _, _, _ => rfl
  | some H, h, _, s => Frame.StackC.restrict_self H h s

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

section UpName

variable {Γ : Ctx} (hU : ModalSys.upOn = true) {w : M.frame.W} (env : M.Env Γ w) {u : ℕ}
  (hu : Γ (.root (.free u)) = none) {A : VarType} (o : M.frame.Dom A w) (w' : M.frame.Acc w)
  (c : M.frame.Back w')

/-- `⇑`'s environment from a successor, before and after a root is added at home: the objects
    agree. -/
theorem Env.upEnvOf_boxPush_extend_agree :
    Env.Agree (Ctx.le_up_boxIn_insert hU hu A)
      ((env.boxPush w' c).upEnvOf (env.boxHome w' (c hU)) (env.up hU))
      (((env.extend (.free u) o).boxPush w' c).upEnvOf ((env.extend (.free u) o).boxHome w' (c hU))
        ((env.extend (.free u) o).up hU)) := by
  intro v T hv
  rcases Ctx.upFrom_cases hv with ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
  · rw [Env.upEnvOf_val, Env.upEnvOf_val, Env.upVal_shift, Env.upVal_shift]
    exact Env.agree_extend env hu o v' T _
  · rw [Env.upEnvOf_val, Env.upEnvOf_val, Env.upVal_back, Env.upVal_back]
    rw [Env.ref_agree (Env.boxPush_agree (Env.agree_extend env hu o) w' (c := c) (c' := c)) n
      (Ctx.backTy_ref hv).2]
    rfl

/-- The same for the witnesses. -/
theorem Env.upEnvOf_boxPush_extend_witAgree :
    Env.WitAgree (Ctx.le_up_boxIn_insert hU hu A)
      ((env.boxPush w' c).upEnvOf (env.boxHome w' (c hU)) (env.up hU))
      (((env.extend (.free u) o).boxPush w' c).upEnvOf ((env.extend (.free u) o).boxHome w' (c hU))
        ((env.extend (.free u) o).up hU)) := by
  intro y X hy
  rcases Ctx.upFrom_wit_cases hy with ⟨y', rfl, hy'⟩ | hb
  · rw [Env.upEnvOf_wit, Env.upEnvOf_wit, Env.upWit_shift, Env.upWit_shift]
    rfl
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hb
    obtain rfl := VarSymb.eq_of_backOf hx
    rw [Env.upEnvOf_wit, Env.upEnvOf_wit, Env.upWit_back, Env.upWit_back]
    rw [Env.ref_agree (Env.boxPush_agree (Env.agree_extend env hu o) w' (c := c) (c' := c)) x
      (Ctx.backWit_ref hy).2]
    rfl

/-- The same for the stacks: adding a root at home changes no home. -/
theorem Env.upEnvOf_boxPush_extend_upAgree :
    Env.UpAgree (Ctx.le_up_boxIn_insert hU hu A)
      ((env.boxPush w' c).upEnvOf (env.boxHome w' (c hU)) (env.up hU))
      (((env.extend (.free u) o).boxPush w' c).upEnvOf ((env.extend (.free u) o).boxHome w' (c hU))
        ((env.extend (.free u) o).up hU)) :=
  fun _ => (Frame.Stack.restrict_self Γ.home _ (env.up hU)).symm

/-- ⭐**(N), semantically**: where `◇⇑ψ` holds, some home object `o`, as the fresh root `z`, makes
    `◇⇑(ψ ∧ b ≡ z°)` hold. -/
theorem sat_up_name (b : Term σ Γ.boxIn.up A a) (ψ : WFF σ Γ.boxIn.up 0)
    (h : M.sat env (WFF.posUp hU ψ)) :
    ∃ o : M.frame.Dom A w, M.sat (env.extend (.free u) o) (WFF.upNamed hU u hu b ψ) := by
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
  obtain ⟨w', c, hw'⟩ := hex
  rw [key] at hw'
  refine ⟨interp ((env.boxPush w' c).upEnvOf (env.boxHome w' (c hU)) (env.up hU)) b, ?_⟩
  intro hall
  refine hall w' c ((key _ w' c _).mpr ?_)
  change M.sat _ _ ∧ M.sat _ _
  refine ⟨?_, ?_⟩
  · exact (sat_mono (Env.upEnvOf_boxPush_extend_agree hU env hu _ w' c) ψ
      (fun _ => Env.upEnvOf_boxPush_extend_witAgree hU env hu _ w' c)
      (Env.upEnvOf_boxPush_extend_upAgree hU env hu _ w' c)).mpr hw'
  · rw [sat_eqH, interp_mono (Env.upEnvOf_boxPush_extend_agree hU env hu _ w' c), interp_eta]
    exact (Env.extend_root env _ _ (Ctx.ref_insert_root Γ (.free u) A)).symm

end UpName

end Model

end V12M
