import QML.QML_v12m_ReadNameD
import QML.QML_v12m_ReadNamesFunc

/-!
# QML v12m — reading arrow contents at names: the function algebra

The sibling of `QML_v12m_ReadNamesFunc` for `readNamesD` (docs §12.57, (N)), without T (no
`extract`, so no collapse):

* `Ctx.RefFixD`: every reachable address is fixed by the reading; with no content at the top it
  holds at level 0 (`RefFixD.of_noTopDia`) and passes into views.  ⭐`Term.readNamesD_noDia`: the
  reading then fixes a term (up to weakening).
* `Term.readNamesD_eta`; ⭐`Term.readNamesD_shift` (reading commutes with 4's shift below the
  names' level).
* ⭐`applyG_readNamesD`: applying a definable map commutes with the reading.
* `WFF.size_readNamesD`.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

/-! ## Reading at names fixes a term with no `at` step -/

/-- Every address the context reaches is fixed by reading at names at level `k`. -/
def Ctx.RefFixD (ν : VarSymb → Option VarSymb) (k : ℕ) (Γ : Ctx) : Prop :=
  ∀ v T, Γ.ref v = some T → v.readNamesD ν k = v

/-- ⭐With no top-level identity reading, every reachable address is fixed at level 0. -/
theorem Ctx.RefFixD.of_noTopDia {ν : VarSymb → Option VarSymb} {Γ : Ctx} (h : Γ.NoTopDia) :
    Γ.RefFixD ν 0 := by
  intro v
  induction v with
  | root _ => intro _ _; rfl
  | step u s ih =>
      intro T hv
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ _ hs] at hv
        cases hU : Γ.ref u with
        | none => rw [hU] at hv; cases hv
        | some U => rw [VarSymb.readNamesD_struct hs, ih U hU]
      · rw [Ctx.ref_step_nonproj _ _ hs] at hv
        exact VarSymb.readNamesD_raw h (Bool.eq_false_iff.mpr hs) hv

theorem Ctx.RefFixD.boxIn {ν : VarSymb → Option VarSymb} {k : ℕ} {Γ : Ctx} (h : Γ.RefFixD ν k) :
    Γ.boxIn.RefFixD ν (k + 1) := by
  intro v
  induction v with
  | root _ => intro _ _; rfl
  | step u s ih =>
      intro T hv
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ _ hs] at hv
        cases hU : Γ.boxIn.ref u with
        | none => rw [hU] at hv; cases hv
        | some U => rw [VarSymb.readNamesD_struct hs, ih U hU]
      · rw [Ctx.ref_step_nonproj _ _ hs] at hv
        have hl := Ctx.boxIn_level hv
        rw [VarSymb.readNamesD_level_succ hl]
        cases s with
        | box => rw [h u _ (Ctx.boxIn_box hv).2]
        | keep => rw [h u _ (Ctx.boxIn_keep hv).2.1]
        | dia => cases (show (none : Option VarType) = some T from hv)
        | up _ _ => cases hv
        | _ => cases hl

theorem Ctx.RefFixD.diaIn {ν : VarSymb → Option VarSymb} {k : ℕ} {Γ : Ctx} (h : Γ.RefFixD ν k)
    (x : VarSymb) : (Γ.diaIn x).RefFixD ν (k + 1) := by
  intro v
  induction v with
  | root _ => intro _ _; rfl
  | step u s ih =>
      intro T hv
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ _ hs] at hv
        cases hU : (Γ.diaIn x).ref u with
        | none => rw [hU] at hv; cases hv
        | some U => rw [VarSymb.readNamesD_struct hs, ih U hU]
      · rw [Ctx.ref_step_nonproj _ _ hs] at hv
        by_cases hat : s = .at
        · -- T and 4 with `Opt`: the kept content `x.keep.at`, a level below the names
          subst hat
          obtain ⟨-, rfl, hX⟩ := Ctx.diaIn_at hv
          rw [VarSymb.readNamesD_proj (s := .at) rfl,
            VarSymb.readNamesD_level_succ (s := .keep) rfl, h x _ hX]
        have hl : s.isProj = false := by
          cases s <;> first | rfl | exact absurd rfl hat | exact absurd rfl hs
        rw [VarSymb.readNamesD_level_succ hl]
        cases s with
        | dia =>
            obtain ⟨-, rfl, hv⟩ := Ctx.diaIn_dia hv
            cases hx : Γ.ref u with
            | none => rw [hx] at hv; cases hv
            | some U => rw [h u U hx]
        | box => rw [h u _ (Ctx.boxIn_box (Γ := Γ) hv).2]
        | keep => rw [h u _ (Ctx.boxIn_keep (Γ := Γ) hv).2.1]
        | up _ _ => cases hv
        | _ => cases hl

mutual
  theorem Func.readNamesD_noDia {σ : Signature} {ν : VarSymb → Option VarSymb} {k : ℕ}
      {Γ₁ Γ₂ : Ctx} (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) (l : Γ₁.Le Γ₂) (hna : Γ₁.RefFixD ν k) :
      {n : ℕ} → (f : Func σ Γ₁ n) → Func.readNamesD h f = Func.mono l f
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.readNamesD h g) (Term.readNamesD h t) =
          Func.eval (Func.mono l g) (Term.mono l t)
        rw [Func.readNamesD_noDia h l hna g,
          eq_of_heq (Sigma.mk.inj (Term.readNamesD_noDia h l hna t)).2]
    termination_by structural _ f => f

  /-- ⭐Reading at names fixes a term whose context reaches no `at` step. -/
  theorem Term.readNamesD_noDia {σ : Signature} {ν : VarSymb → Option VarSymb} {k : ℕ}
      {Γ₁ Γ₂ : Ctx} (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) (l : Γ₁.Le Γ₂) (hna : Γ₁.RefFixD ν k) :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ₁ T a) →
      (⟨_, Term.readNamesD h t⟩ : Σ b, Term σ Γ₂ T b) = ⟨_, Term.mono l t⟩
    | _, _, .var v hv => sig_var (hna v _ hv) _ _
    | _, _, .func f => by
        change (⟨_, Term.func (Func.readNamesD h f)⟩ : Σ b, Term σ Γ₂ .Var b) =
          ⟨_, Term.func (Func.mono l f)⟩
        rw [Func.readNamesD_noDia h l hna f]
    | _, _, .unit => rfl
    | _, _, .pair s t =>
        sig_pair (Term.readNamesD_noDia h l hna s) (Term.readNamesD_noDia h l hna t)
    | _, _, .boxtm t => sig_boxtm (Term.readNamesD_noDia h.boxIn l.boxIn hna.boxIn t)
    | _, _, .diatm x hx t => by
        have hxe : x.readNamesD ν k = x := by
          obtain ⟨X, hX⟩ := hx
          exact hna x _ hX
        have key : ∀ (y : VarSymb) (_hy : x = y) (P : ∃ X, Γ₂.ref y = some (.VTypeDia X))
            (h' : Ctx.ReadsNamesD ν (k + 1) (Γ₁.diaIn x) (Γ₂.diaIn y)),
            (⟨_, Term.diatm y P (Term.readNamesD h' t)⟩ : Σ b, Term σ Γ₂ _ b) =
              ⟨_, Term.mono l (Term.diatm x hx t)⟩ := by
          intro y hy P h'
          subst hy
          exact sig_diatm (Term.readNamesD_noDia h' (l.diaIn x) (hna.diaIn x) t)
        exact key _ hxe.symm _ _
    termination_by structural _ _ t => t
end

/-! ## Reading an η-expansion -/

theorem VarSymb.inner_readNamesD_succ {ν : VarSymb → Option VarSymb} {k : ℕ} (w : VarSymb) :
    w.inner.readNamesD ν (k + 1) = (w.readNamesD ν k).inner := by
  by_cases hk : ModalSys.keepOnly = true
  · rw [VarSymb.inner_keepOnly hk, VarSymb.inner_keepOnly hk,
      VarSymb.readNamesD_proj (s := .here) rfl,
      VarSymb.readNamesD_level_succ (s := .keep) rfl]
  · have hk' : ModalSys.keepOnly = false := Bool.eq_false_iff.mpr hk
    rw [VarSymb.inner_box hk', VarSymb.inner_box hk', VarSymb.readNamesD_level_succ (s := .box) rfl]

/-- A possible object's content read at names one level in is the renamed object's content: the
    `at` of `x.keep.at` sits a level below the names. -/
theorem VarSymb.content_readNamesD_succ {ν : VarSymb → Option VarSymb} {k : ℕ} (w : VarSymb) :
    w.content.readNamesD ν (k + 1) = (w.readNamesD ν k).content := by
  by_cases hk : ModalSys.keepOpt = true
  · rw [VarSymb.content_keepOpt hk, VarSymb.content_keepOpt hk,
      VarSymb.readNamesD_proj (s := .at) rfl,
      VarSymb.readNamesD_level_succ (s := .keep) rfl]
  · have hk : ModalSys.keepOpt = false := Bool.eq_false_iff.mpr hk
    rw [VarSymb.content_dia hk, VarSymb.content_dia hk]
    exact VarSymb.readNamesD_level_succ (s := .dia) rfl

/-- Reading an η-expansion at names expands the renamed address. -/
theorem Term.readNamesD_eta {σ : Signature} {ν : VarSymb → Option VarSymb} :
    ∀ {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) (w : VarSymb) (T : VarType)
      (hw : Γ₁.ref w = some T),
    (⟨_, Term.readNamesD h (Term.eta (σ := σ) w T hw)⟩ : Σ b, Term σ Γ₂ T b) =
      ⟨_, Term.eta (w.readNamesD ν k) T (h w T hw)⟩
  | _, _, _, _, _, .Var, _ => rfl
  | _, _, _, _, _, .VTypeOne, _ => rfl
  | _, _, _, h, w, .VTypeProd A B, hw =>
      sig_pair
        ((Term.readNamesD_eta h (.step w .fst) A (Ctx.ref_fst_of hw)).trans
          (Term.eta_congr (VarSymb.readNamesD_proj (s := .fst) rfl) A _ _))
        ((Term.readNamesD_eta h (.step w .snd) B (Ctx.ref_snd_of hw)).trans
          (Term.eta_congr (VarSymb.readNamesD_proj (s := .snd) rfl) B _ _))
  | _, _, _, h, w, .VTypeBox A, hw =>
      sig_boxtm ((Term.readNamesD_eta h.boxIn w.inner A (Ctx.ref_inner hw)).trans
        (Term.eta_congr (VarSymb.inner_readNamesD_succ w) A _ _))
  | _, _, _, h, w, .VTypeDia A, hw =>
      sig_diatm ((Term.readNamesD_eta (h.diaIn w) w.content A (Ctx.ref_diaIn_content hw)).trans
        (Term.eta_congr (VarSymb.content_readNamesD_succ w) A _ _))

/-! ## Reading at names commutes with 4's shift -/

/-- ⭐**Reading at names at a level above a shift commutes with it**: the inserted `keep` lands
    below the `at` steps read at level `j + m + 1`, which are read one level further, at
    `j + m + 2`. -/
theorem VarSymb.readNamesD_shift {ν : VarSymb → Option VarSymb} (j : ℕ) :
    ∀ (v : VarSymb) (m : ℕ),
      (v.readNamesD ν (j + m + 1)).shift m = (v.shift m).readNamesD ν (j + m + 2)
  | .root _, _ => rfl
  | .step v s, m => by
      by_cases hs : s.isProj = true
      · rw [VarSymb.readNamesD_proj hs, VarSymb.shift_proj hs,
          VarSymb.shift_proj hs, VarSymb.readNamesD_proj hs,
          VarSymb.readNamesD_shift j v m]
      · have hs : s.isProj = false := Bool.eq_false_iff.mpr hs
        rw [show j + m + 1 = (j + m) + 1 from rfl, VarSymb.readNamesD_level_succ hs]
        cases m with
        | zero =>
            rw [VarSymb.shift_level_zero hs, VarSymb.shift_level_zero hs,
              show j + 0 + 2 = (j + 1) + 1 from rfl, VarSymb.readNamesD_level_succ hs,
              VarSymb.readNamesD_level_succ (s := .keep) rfl]
            rfl
        | succ m =>
            rw [VarSymb.shift_level_succ hs, VarSymb.shift_level_succ hs,
              show j + (m + 1) + 2 = (j + m + 2) + 1 from rfl, VarSymb.readNamesD_level_succ hs,
              show j + (m + 1) = j + m + 1 from rfl, VarSymb.readNamesD_shift j v m]

mutual
  theorem Func.readNamesD_shift {σ : Signature} {ν : VarSymb → Option VarSymb} {j m : ℕ}
      {Γa Γb Γc Γd : Ctx} (hA : Ctx.ReadsNamesD ν (j + m + 1) Γa Γb)
      (D₁ : Ctx.Shifts m Γa Γc) (D₂ : Ctx.Shifts m Γb Γd)
      (hB : Ctx.ReadsNamesD ν (j + m + 2) Γc Γd) :
      {n : ℕ} → (f : Func σ Γa n) →
      Func.shift D₂ (Func.readNamesD hA f) = Func.readNamesD hB (Func.shift D₁ f)
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.shift D₂ (Func.readNamesD hA g))
            (Term.shift D₂ (Term.readNamesD hA t)) =
          Func.eval (Func.readNamesD hB (Func.shift D₁ g))
            (Term.readNamesD hB (Term.shift D₁ t))
        rw [Func.readNamesD_shift hA D₁ D₂ hB g,
          eq_of_heq (Sigma.mk.inj (Term.readNamesD_shift hA D₁ D₂ hB t)).2]
    termination_by structural _ f => f

  /-- ⭐**Reading at names commutes with 4's shift** below the names' level. -/
  theorem Term.readNamesD_shift {σ : Signature} {ν : VarSymb → Option VarSymb} {j m : ℕ}
      {Γa Γb Γc Γd : Ctx} (hA : Ctx.ReadsNamesD ν (j + m + 1) Γa Γb)
      (D₁ : Ctx.Shifts m Γa Γc) (D₂ : Ctx.Shifts m Γb Γd)
      (hB : Ctx.ReadsNamesD ν (j + m + 2) Γc Γd) :
      {T : VarType} → {a : Ann T} → (t : Term σ Γa T a) →
      (⟨_, Term.shift D₂ (Term.readNamesD hA t)⟩ : Σ b, Term σ Γd T b) =
        ⟨_, Term.readNamesD hB (Term.shift D₁ t)⟩
    | _, _, .var v _ => sig_var (VarSymb.readNamesD_shift j v m) _ _
    | _, _, .func f => by
        change (⟨_, Term.func (Func.shift D₂ (Func.readNamesD hA f))⟩ :
            Σ b, Term σ Γd .Var b) = ⟨_, Term.func (Func.readNamesD hB (Func.shift D₁ f))⟩
        rw [Func.readNamesD_shift hA D₁ D₂ hB f]
    | _, _, .unit => rfl
    | _, _, .pair s t =>
        sig_pair (Term.readNamesD_shift hA D₁ D₂ hB s) (Term.readNamesD_shift hA D₁ D₂ hB t)
    | _, _, .boxtm t =>
        sig_boxtm (Term.readNamesD_shift (m := m + 1) hA.boxIn D₁.boxIn D₂.boxIn hB.boxIn t)
    | _, _, .diatm y hy t => by
        have key : ∀ (z : VarSymb) (_hz : (y.readNamesD ν (j + m + 1)).shift m = z)
            (P : ∃ X, Γd.ref z = some (.VTypeDia X))
            (h' : Ctx.ReadsNamesD ν (j + (m + 1) + 2) (Γc.diaIn (y.shift m)) (Γd.diaIn z)),
            (⟨_, Term.shift D₂ (Term.readNamesD hA (Term.diatm y hy t))⟩ :
              Σ b, Term σ Γd _ b) =
              ⟨_, Term.diatm z P (Term.readNamesD h' (Term.shift (D₁.diaIn y) t))⟩ := by
          intro z hz P h'
          subst hz
          exact sig_diatm (Term.readNamesD_shift (m := m + 1) (hA.diaIn y) (D₁.diaIn y)
            (D₂.diaIn _) h' t)
        exact key _ (VarSymb.readNamesD_shift j y m) _ _
    termination_by structural _ _ t => t
end

/-! ## Applying a definable map commutes with reading at names -/

section Apply

open Canon

variable {σ : Signature}

/-- A spine read at names. -/
def Spine.readNamesD {ν : VarSymb → Option VarSymb} {k : ℕ} {Γ₁ Γ₂ : Ctx}
    (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) : {n : ℕ} → Spine σ Γ₁ n → Spine σ Γ₂ n
  | _, .nil => .nil
  | _, .cons t S => .cons (Term.readNamesD h t) (S.readNamesD h)

theorem Func.readNamesD_fill {ν : VarSymb → Option VarSymb} {k : ℕ} {Γ₁ Γ₂ : Ctx}
    (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) :
    ∀ {n : ℕ} (S : Spine σ Γ₁ n) (f : Func σ Γ₁ n),
      Func.readNamesD h (S.fill f) = (S.readNamesD h).fill (Func.readNamesD h f)
  | _, .nil, _ => rfl
  | _, .cons t S, f => Func.readNamesD_fill h S (.eval f t)

theorem Spine.readNamesD_ofFn {ν : VarSymb → Option VarSymb} {k : ℕ} {Γ₁ Γ₂ : Ctx}
    (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) :
    ∀ {n : ℕ} (ts : Fin n → Term σ Γ₁ .Var .var),
      (Spine.ofFn ts).readNamesD h = Spine.ofFn (fun k => Term.readNamesD h (ts k))
  | 0, _ => rfl
  | _ + 1, ts => congrArg (Spine.cons _) (Spine.readNamesD_ofFn h (fun k => ts k.succ))

theorem varTerm_readNamesD {ν : VarSymb → Option VarSymb} {k : ℕ} {Γ₁ Γ₂ : Ctx}
    (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) :
    ∀ p : (Σ b : Ann .Var, Term σ Γ₁ .Var b),
      varTerm (⟨p.1.readNamesD ν k, Term.readNamesD h p.2⟩ : Σ b : Ann .Var, Term σ Γ₂ .Var b) =
        Term.readNamesD h (varTerm p)
  | ⟨.var, _⟩ => rfl

/-- ⭐**Applying a definable map commutes with reading arrow contents at names** (with `Opt` on
    and T off, so no `extract`): under 4, `dup` and `dkeep` by `Term.readNamesD_shift`. -/
theorem applyG_readNamesD (hO : ModalSys.Opt = true) (hnT : ModalSys.T = false) :
    ∀ {A B : VarType} (g : GFunc σ A B) {ν : VarSymb → Option VarSymb} {k : ℕ} {Γ₁ Γ₂ : Ctx}
      (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) {a : Ann A} (t : Term σ Γ₁ A a),
    applyG g (Term.readNamesD h t) =
      ⟨(applyG g t).1.readNamesD ν k, Term.readNamesD h (applyG g t).2⟩
  | _, _, .id _, _, _, _, _, _, _, _ => rfl
  | _, _, .comp g f, _, _, _, _, h, _, t => by
      have hf := applyG_readNamesD hO hnT f h t
      simp only [applyG]
      rw [hf]
      exact applyG_readNamesD hO hnT g h _
  | _, _, .fst, _, _, _, _, _, _, .pair _ _ => rfl
  | _, _, .snd, _, _, _, _, _, _, .pair _ _ => rfl
  | _, _, .pair f g, _, _, _, _, h, _, t => by
      have hf := applyG_readNamesD hO hnT f h t
      have hg := applyG_readNamesD hO hnT g h t
      simp only [applyG, Term.readNamesD]
      rw [hf, hg]
      rfl
  | _, _, .unit _, _, _, _, _, _, _, _ => rfl
  | _, _, .func f args, _, _, _, _, h, _, t => by
      have hj : ∀ j, varTerm (applyG (args j) (Term.readNamesD h t)) =
          Term.readNamesD h (varTerm (applyG (args j) t)) := fun j => by
        rw [applyG_readNamesD hO hnT (args j) h t]
        exact varTerm_readNamesD h _
      simp only [applyG, Term.readNamesD]
      rw [Func.readNamesD_fill, Spine.readNamesD_ofFn]
      simp only [hj]
      rfl
  | _, _, .boxMap f, _, _, _, _, h, _, .boxtm b => by
      have hf := applyG_readNamesD hO hnT f h.boxIn b
      simp only [applyG, Term.readNamesD]
      rw [hf]
      rfl
  | _, _, .boxPair _ _, _, _, _, _, _, _, .pair (.boxtm _) (.boxtm _) => rfl
  | _, _, .boxUnit, _, _, _, _, _, _, .unit => rfl
  | _, _, .diaMap f, _, _, _, _, h, _, .diatm x _ c => by
      have hf := applyG_readNamesD hO hnT f (h.diaIn x) c
      simp only [applyG, Term.readNamesD]
      rw [hf]
      rfl
  | _, _, .strength _ _, _, _, Γ₁, Γ₂, h, _, .pair (.boxtm b) (.diatm x _ c) => by
      simp only [applyG, Term.readNamesD]
      rw [Term.readNamesD_mono h.boxIn (h.diaIn x) (Ctx.le_boxIn_diaIn Γ₁ x)
        (Ctx.le_boxIn_diaIn Γ₂ _) b]
      rfl
  | _, _, .extract hT, _, _, _, _, _, _, _ => absurd hT (by rw [hnT]; decide)
  | _, _, .dup hF, _, k, Γ₁, Γ₂, h, _, .boxtm b => by
      simp only [applyG, Term.readNamesD]
      exact sig_boxtm (sig_boxtm (Term.readNamesD_shift (j := k) (m := 0) h.boxIn
        (Ctx.shifts_boxIn_boxIn hF Γ₁) (Ctx.shifts_boxIn_boxIn hF Γ₂) h.boxIn.boxIn b))
  | _, _, .dkeep hF, _, k, Γ₁, Γ₂, h, _, .diatm x _ c => by
      simp only [applyG, Term.readNamesD]
      exact sig_boxtm (sig_diatm (Term.readNamesD_shift (j := k) (m := 0) (h.diaIn x)
        (Ctx.shifts_diaIn_keep hF Γ₁ x) (Ctx.shifts_diaIn_keep hF Γ₂ _) (h.boxIn.diaIn _) c))

end Apply

end V12M

namespace V12M

variable [ModalSys]

/-- Reading at names keeps a formula's size. -/
theorem WFF.size_readNamesD {σ : Signature} {ν : VarSymb → Option VarSymb}
    (hν : ∀ y n, ν y = some n → ∀ e, n.rt ≠ .bnd e) :
    ∀ {k : ℕ} {Γ₁ Γ₂ : Ctx} {d : ℕ} (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) (hs : Γ₁.SlotsFrom d)
      (φ : WFF σ Γ₁ d), (WFF.readNamesD hν h hs φ).size = φ.size
  | _, _, _, _, _, _, .atom _ => rfl
  | _, _, _, _, _, _, .eq _ _ => rfl
  | _, _, _, _, _, _, .top => rfl
  | _, _, _, _, _, _, .bot => rfl
  | _, _, _, _, h, hs, .and φ ψ =>
      congrArg₂ (· + · + 1) (WFF.size_readNamesD hν h hs φ) (WFF.size_readNamesD hν h hs ψ)
  | _, _, _, _, h, hs, .or φ ψ =>
      congrArg₂ (· + · + 1) (WFF.size_readNamesD hν h hs φ) (WFF.size_readNamesD hν h hs ψ)
  | _, _, _, _, h, hs, .imp φ ψ =>
      congrArg₂ (· + · + 1) (WFF.size_readNamesD hν h hs φ) (WFF.size_readNamesD hν h hs ψ)
  | _, _, _, _, _, _, .all _ φ => congrArg (· + 1) (WFF.size_readNamesD hν _ _ φ)
  | _, _, _, _, _, _, .ex _ φ => congrArg (· + 1) (WFF.size_readNamesD hν _ _ φ)
  | _, _, _, _, _, _, .box φ => congrArg (· + 1) (WFF.size_readNamesD hν _ _ φ)
  | _, _, _, _, _, _, .dia _ _ φ => congrArg (· + 1) (WFF.size_readNamesD hν _ _ φ)
  | _, _, _, _, _, _, .here _ _ _ _ => rfl
  | _, _, _, _, _, _, .back _ _ _ _ => rfl
  | _, _, _, _, _, _, .retS _ S _ Φ =>
      congrArg (· + S.flat.eqRecSize + 1) (WFF.size_readNamesD hν _ _ Φ)
  | _, _, _, _, _, _, .retxS _ _ _ S _ Φ =>
      congrArg (· + S.flat.eqRecSize + 1) (WFF.size_readNamesD hν _ _ Φ)
  | _, _, _, _, _, _, .link _ _ _ Φ => congrArg (· + 1) (WFF.size_readNamesD hν _ _ Φ)
  | _, _, _, _, _, _, .linkx _ _ _ _ _ Φ => congrArg (· + 1) (WFF.size_readNamesD hν _ _ Φ)
  | _, _, _, _, _, _, .optx _ .arrow _ _ φ => congrArg (· + 1) (WFF.size_readNamesD hν _ _ φ)
  | _, _, _, _, _, _, .up hU _ _ => by up_off hU
  | _, _, _, _, _, _, .optx _ .ident _ _ φ => congrArg (· + 1) (WFF.size_readNamesD hν _ _ φ)

end V12M
