import QML.QML_v12m_Collapse

/-!
# QML v12m — shifting a level (weak 4)

Under 4 a necessary object is kept, restricted, inside a `□` (`u.keep`).  Syntactically this moves
a term or formula written in a `□` view one view further in: every address that descends through
the shifted level is reached through a `keep` first (`u.box ↦ u.keep.box`,
`u.keep ↦ u.keep.keep`).  Inside the moved syntax there are further views, so the shifted step is
the level step with exactly `k` level steps after it (`VarSymb.shift k`).

* `Ctx.Shifts k Γ₁ Γ₂`: everything `Γ₁` reaches, `Γ₂` reaches after shifting.  It holds for
  `Γ.boxIn` and `Γ.boxIn.boxIn` under 4 (`Ctx.shifts_boxIn_boxIn`) and passes into views and
  binders.
* `Term.shift`, `WFF.shift`: the syntactic operations.
-/

namespace V12M

/-! ## Shifting addresses -/

namespace VarSymb

/-- A shift outside another shift commutes with it (the outer one moves out by one). -/
theorem shift_shift : ∀ (v : VarSymb) (k m : ℕ),
    (v.shift (k + 1 + m)).shift m = (v.shift m).shift (k + 2 + m)
  | root _, _, _ => rfl
  | step v s, k, m => by
      by_cases hs : s.isProj = true
      · simp only [shift_proj hs, shift_shift v k m]
      · have hs' : s.isProj = false := Bool.eq_false_iff.mpr hs
        cases m with
        | zero =>
            simp only [Nat.add_zero, shift_level_succ hs', shift_level_zero hs',
              shift_level_succ (s := Step.keep) rfl]
        | succ m =>
            rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega,
              show k + 2 + (m + 1) = (k + 2 + m) + 1 by omega]
            simp only [shift_level_succ hs']
            rw [shift_shift v k m]

/-- Shifting twice at the same level inserts two adjacent `keep`s, in either order. -/
theorem shift_shift_same : ∀ (v : VarSymb) (m : ℕ),
    (v.shift m).shift m = (v.shift m).shift (m + 1)
  | root _, _ => rfl
  | step v s, m => by
      by_cases hs : s.isProj = true
      · simp only [shift_proj hs, shift_shift_same v m]
      · have hs' : s.isProj = false := Bool.eq_false_iff.mpr hs
        cases m with
        | zero =>
            simp only [shift_level_zero hs', shift_level_succ hs',
              shift_level_zero (s := Step.keep) rfl]
        | succ m =>
            simp only [shift_level_succ hs']
            rw [shift_shift_same v m]

/-- A shift outside a collapse commutes with it (the shift moves in by one). -/
theorem shift_collapse [ModalSys] : ∀ (v : VarSymb) (k m : ℕ),
    (v.shift (k + 1 + m)).collapse m = (v.collapse m).shift (k + m)
  | root _, _, _ => rfl
  | step v s, k, m => by
      by_cases hs : s.isProj = true
      · simp only [shift_proj hs, collapse_proj hs, shift_collapse v k m]
      · have hs' : s.isProj = false := Bool.eq_false_iff.mpr hs
        cases m with
        | zero =>
            by_cases hk : s = .keep
            · subst hk
              simp only [Nat.add_zero, shift_level_succ (s := Step.keep) rfl, collapse_keep_zero]
            · by_cases hd : s = .dia
              · subst hd
                simp only [Nat.add_zero, shift_level_succ (s := Step.dia) rfl, collapse_dia_zero,
                  shift_proj Step.diaZero_isProj]
              · simp only [Nat.add_zero, shift_level_succ hs', collapse_level_zero hs' hk hd,
                  shift_proj (s := Step.here) rfl]
        | succ m =>
            rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega,
              show k + (m + 1) = (k + m) + 1 by omega]
            simp only [shift_level_succ hs', collapse_level_succ hs']
            rw [shift_collapse v k m]

/-- Collapsing just outside a shift removes the inserted `keep`. -/
theorem collapse_shift_self [ModalSys] : ∀ (v : VarSymb) (m : ℕ), (v.shift m).collapse (m + 1) = v
  | root _, _ => rfl
  | step v s, m => by
      by_cases hs : s.isProj = true
      · simp only [shift_proj hs, collapse_proj hs, collapse_shift_self v m]
      · have hs' : s.isProj = false := Bool.eq_false_iff.mpr hs
        cases m with
        | zero =>
            simp only [shift_level_zero hs', collapse_level_succ hs', collapse_keep_zero]
        | succ m =>
            simp only [shift_level_succ hs', collapse_level_succ hs', collapse_shift_self v m]

theorem shift_ext : ∀ (w : VarSymb) (p : List Step) (k : ℕ),
    (w.ext p).shift (k + Step.levels p) = (w.shift k).ext p
  | _, [], _ => rfl
  | w, s :: p, k => by
      change ((VarSymb.step w s).ext p).shift _ = (VarSymb.step (w.shift k) s).ext p
      by_cases hs : s.isProj = true
      · rw [Step.levels_cons, if_pos hs, Nat.zero_add, VarSymb.shift_ext (.step w s) p k,
          VarSymb.shift_proj hs]
      · rw [Step.levels_cons, if_neg hs, show k + (1 + Step.levels p) = (k + 1) + Step.levels p
          by omega, VarSymb.shift_ext (.step w s) p (k + 1),
          VarSymb.shift_level_succ (Bool.eq_false_iff.mpr hs)]

/-- ⭐**The witness a shift sends `y` to** (4 with `Opt`, docs §12.53): at the shifted level the
    parent's `y` is seen as the kept `y.keep`; further out, it is shifted. -/
def shiftW : ℕ → VarSymb → VarSymb
  | 0, y => .step y .keep
  | k + 1, y => y.shift k

/-- A witness's content address shifts to its shifted witness's content address. -/
theorem shift_dia_shiftW (y : VarSymb) : ∀ k, (VarSymb.step y .dia).shift k =
    .step (y.shiftW k) .dia
  | 0 => shift_level_zero rfl
  | _ + 1 => shift_level_succ rfl

theorem shiftW_rt (y : VarSymb) : ∀ k, (y.shiftW k).rt = y.rt
  | 0 => rfl
  | k + 1 => shift_rt k y

/-- `shift_shift_same` for witnesses. -/
theorem shiftW_shiftW_same (y : VarSymb) : ∀ m, (y.shiftW m).shiftW m = (y.shiftW m).shiftW (m + 1)
  | 0 => (shift_level_zero (v := y) (s := .keep) rfl).symm
  | m + 1 => shift_shift_same y m

end VarSymb

variable [ModalSys]

/-- Shifting a level further out keeps a contents address a contents address. -/
theorem VarSymb.inner_shift_succ (u : VarSymb) (k : ℕ) :
    u.inner.shift (k + 1) = (u.shift k).inner := by
  unfold VarSymb.inner
  split_ifs
  · rw [VarSymb.shift_proj (s := .here) rfl, VarSymb.shift_level_succ (s := .keep) rfl]
  · rw [VarSymb.shift_level_succ (s := .box) rfl]

/-- Shifting the view of a contents address gives the contents of the kept object. -/
theorem VarSymb.inner_shift_zero (u : VarSymb) :
    u.inner.shift 0 = (VarSymb.step u .keep).inner := by
  unfold VarSymb.inner
  split_ifs
  · rw [VarSymb.shift_proj (s := .here) rfl, VarSymb.shift_level_zero (s := .keep) rfl]
  · rw [VarSymb.shift_level_zero (s := .box) rfl]

/-- Shifting a level further out keeps a possible object's content its content (docs §12.53). -/
theorem VarSymb.shift_content_succ (x : VarSymb) (k : ℕ) :
    x.content.shift (k + 1) = (x.shift k).content := by
  unfold VarSymb.content
  split_ifs
  · rw [VarSymb.shift_proj (s := .at) rfl, VarSymb.shift_level_succ (s := .keep) rfl]
  · rw [VarSymb.shift_level_succ (s := .dia) rfl]

/-- Shifting a possible object's content gives the content of the kept object. -/
theorem VarSymb.shift_content_zero (x : VarSymb) :
    x.content.shift 0 = (VarSymb.step x .keep).content := by
  unfold VarSymb.content
  split_ifs
  · rw [VarSymb.shift_proj (s := .at) rfl, VarSymb.shift_level_zero (s := .keep) rfl]
  · rw [VarSymb.shift_level_zero (s := .dia) rfl]

/-! ## Shifting contexts -/

namespace Ctx

/-- `Γ₂` reaches everything `Γ₁` reaches, with a level inserted below the level `k`. -/
structure Shifts (k : ℕ) (Γ₁ Γ₂ : Ctx) : Prop where
  /-- Shifting is 4's, and carries it. -/
  hF : ModalSys.Four = true
  ty : ∀ v T, Γ₁.ref v = some T → Γ₂.ref (v.shift k) = some T
  /-- ⭐**Witnesses** (4 with `Opt`, docs §12.53): at the shifted level the parent's witness `y`
      is the kept `y.keep`, one level further out the shifted `y` (`VarSymb.shiftW`), as
      `Collapses.wit` turned the other way. -/
  wit : ∀ y X, Γ₁.wit y = some X → Γ₂.wit (y.shiftW k) = some X

instance {k : ℕ} {Γ₁ Γ₂ : Ctx} :
    CoeFun (Shifts k Γ₁ Γ₂) (fun _ => ∀ v T, Γ₁.ref v = some T → Γ₂.ref (v.shift k) = some T) :=
  ⟨Shifts.ty⟩

/-- It suffices to check the visible non-projection addresses. -/
theorem Shifts.of_raw {k : ℕ} {Γ₁ Γ₂ : Ctx} (hF : ModalSys.Four = true)
    (h : ∀ v T, v.lastProj = false → Γ₁ v = some T → Γ₂.ref (v.shift k) = some T)
    (hwit : ∀ y X, Γ₁.wit y = some X → Γ₂.wit (y.shiftW k) = some X := by
      intro _ _ h; cases h) :
    Shifts k Γ₁ Γ₂ := by
  refine ⟨hF, ?_, hwit⟩
  intro v
  induction v with
  | root r => intro T hv; exact h _ _ rfl hv
  | step v s ih =>
      intro T hv
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ _ hs] at hv
        rw [VarSymb.shift_proj (Step.isProj_of_isStruct hs), Ctx.ref_step_proj _ _ hs]
        cases hU : Γ₁.ref v with
        | none => rw [hU] at hv; cases hv
        | some U => rw [hU] at hv; rw [ih U hU]; exact hv
      · exact h _ _ (show s.isStruct = false from Bool.eq_false_iff.mpr hs)
          (by rwa [Ctx.ref_step_nonproj _ _ hs] at hv)

/-- Under 4, a reachable necessary address is kept inside `□`. -/
theorem ref_keep_of {Γ : Ctx} (hF : ModalSys.Four = true) {w : VarSymb} {A : VarType}
    (h : Γ.ref w = some (.VTypeBox A)) : Γ.boxIn.ref (.step w .keep) = some (.VTypeBox A) :=
  (Ctx.ref_nonproj Γ.boxIn (v := .step w .keep) rfl).trans (boxIn_keep_of hF h)

/-- Under 4, a reachable keepable address (necessary or possible) is kept inside `□`. -/
theorem ref_keep_of' {Γ : Ctx} (hF : ModalSys.Four = true) {w : VarSymb} {T : VarType}
    (h : Γ.ref w = some T) (hk : T.keepable = true) : Γ.boxIn.ref (.step w .keep) = some T :=
  (Ctx.ref_nonproj Γ.boxIn (v := .step w .keep) rfl).trans (boxIn_keep_of' hF h hk)

/-- Under 4, a possible address is kept inside `□` as a possible address. -/
theorem exists_keep_dia {Γ : Ctx} (hF : ModalSys.Four = true)
    {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) :
    ∃ X, Γ.boxIn.ref (.step x .keep) = some (.VTypeDia X) :=
  hx.elim fun X h => ⟨X, ref_keep_of' hF h VarType.keepable_dia⟩

/-- The contents address of a reachable necessary address is reachable inside `□`. -/
theorem ref_inner {Γ : Ctx} {w : VarSymb} {A : VarType} (h : Γ.ref w = some (.VTypeBox A)) :
    Γ.boxIn.ref w.inner = some A := by
  cases hk : ModalSys.keepOnly with
  | true =>
      obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk
      rw [VarSymb.inner_keepOnly hk, Ctx.ref_step_proj _ _ rfl, ref_keep_of hF h]
      simp only [Option.bind_some, VarType.step, hT, if_true]
  | false =>
      rw [VarSymb.inner_box hk, Ctx.ref_nonproj _ rfl]
      exact boxIn_box_of hk h

/-- ⭐Under 4 the `□` view shifts one view further in. -/
theorem shifts_boxIn_boxIn (hF : ModalSys.Four = true) (Γ : Ctx) :
    Shifts 0 Γ.boxIn Γ.boxIn.boxIn := by
  refine Shifts.of_raw hF ?_ fun y X hy => ?_
  swap
  · obtain ⟨hO, hk, hr⟩ := boxIn_wit.mp hy
    exact boxIn_wit.mpr ⟨hO, hk, ref_keep_of' hF hr VarType.keepable_dia⟩
  intro v T _ hv
  match v with
  | .step u .box =>
      obtain ⟨hk, hu⟩ := boxIn_box hv
      rw [VarSymb.shift_level_zero rfl, Ctx.ref_nonproj _ rfl]
      exact boxIn_box_of hk (ref_keep_of hF hu)
  | .step u .keep =>
      obtain ⟨_, hu, hk⟩ := boxIn_keep hv
      rw [VarSymb.shift_level_zero rfl, Ctx.ref_nonproj _ rfl]
      exact boxIn_keep_of' hF (ref_keep_of' hF hu hk) hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

/-- ⭐Under 4 the `◇_x` view shifts into the `◇_{x.keep}` view one level further in: `x.dia` is
    reached as `x.keep.dia`, and the `□` view as in `shifts_boxIn_boxIn`. -/
theorem shifts_diaIn_keep (hF : ModalSys.Four = true) (Γ : Ctx)
    (x : VarSymb) :
    Shifts 0 (Γ.diaIn x) (Γ.boxIn.diaIn (.step x .keep)) := by
  refine Shifts.of_raw hF ?_ fun y X hy => ?_
  swap
  · obtain ⟨hO, hk, hr⟩ := (boxIn_wit (Γ := Γ)).mp hy
    exact (boxIn_wit (Γ := Γ.boxIn)).mpr ⟨hO, hk, ref_keep_of' hF hr VarType.keepable_dia⟩
  intro v T _ hv
  match v with
  | .step u .dia =>
      obtain ⟨hk, rfl, hx⟩ := diaIn_dia hv
      rw [VarSymb.shift_level_zero rfl]
      exact ref_diaIn_of (ref_keep_of' hF hx VarType.keepable_dia) hk
  | .step u .at =>
      obtain ⟨hk, rfl, hx⟩ := diaIn_at hv
      have hc := ref_diaIn_content (ref_keep_of' hF hx VarType.keepable_dia)
      rw [VarSymb.content_keepOpt hk] at hc
      rwa [VarSymb.shift_proj rfl, VarSymb.shift_level_zero rfl]
  | .step u .box =>
      exact (Ctx.le_boxIn_diaIn _ _).ref (shifts_boxIn_boxIn hF Γ (.step u .box) T
        ((Ctx.ref_nonproj _ rfl).trans hv))
  | .step u .keep =>
      exact (Ctx.le_boxIn_diaIn _ _).ref (shifts_boxIn_boxIn hF Γ (.step u .keep) T
        ((Ctx.ref_nonproj _ rfl).trans hv))
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

theorem Shifts.boxIn {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Shifts k Γ₁ Γ₂) :
    Shifts (k + 1) Γ₁.boxIn Γ₂.boxIn := by
  refine Shifts.of_raw h.hF ?_ fun y X hy => ?_
  swap
  · obtain ⟨hO, hk, hr⟩ := boxIn_wit.mp hy
    exact boxIn_wit.mpr ⟨hO, hk, h y _ hr⟩
  intro v T _ hv
  match v with
  | .step u .box =>
      obtain ⟨hk, hu⟩ := boxIn_box hv
      rw [VarSymb.shift_level_succ rfl, Ctx.ref_nonproj _ rfl]
      exact boxIn_box_of hk (h u _ hu)
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := boxIn_keep hv
      rw [VarSymb.shift_level_succ rfl, Ctx.ref_nonproj _ rfl]
      exact boxIn_keep_of' hF (h u _ hu) hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem Shifts.diaIn {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Shifts k Γ₁ Γ₂) (x : VarSymb) :
    Shifts (k + 1) (Γ₁.diaIn x) (Γ₂.diaIn (x.shift k)) := by
  refine Shifts.of_raw h.hF ?_ fun y X hy => ?_
  swap
  · obtain ⟨hO, hk, hr⟩ := (boxIn_wit (Γ := Γ₁)).mp hy
    exact (boxIn_wit (Γ := Γ₂)).mpr ⟨hO, hk, h y _ hr⟩
  intro v T _ hv
  match v with
  | .step u .dia =>
      obtain ⟨hk, rfl, hx⟩ := diaIn_dia hv
      rw [VarSymb.shift_level_succ rfl]
      exact ref_diaIn_of (h u _ hx) hk
  | .step u .at =>
      obtain ⟨hk, rfl, hx⟩ := diaIn_at hv
      have hc := ref_diaIn_content (h x _ hx)
      rw [VarSymb.content_keepOpt hk] at hc
      rwa [VarSymb.shift_proj rfl, VarSymb.shift_level_succ rfl]
  | .step u .box =>
      obtain ⟨hk, hu⟩ := boxIn_box (Γ := Γ₁) hv
      rw [VarSymb.shift_level_succ rfl, Ctx.ref_nonproj _ rfl]
      exact boxIn_box_of (Γ := Γ₂) hk (h u _ hu)
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := boxIn_keep (Γ := Γ₁) hv
      rw [VarSymb.shift_level_succ rfl, Ctx.ref_nonproj _ rfl]
      exact boxIn_keep_of' hF (h u _ hu) hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

theorem Shifts.insert {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Shifts k Γ₁ Γ₂) {r : Root}
    (hr : Γ₁.RootFresh r) (T : VarType) : Shifts k (Γ₁.insert r T) (Γ₂.insert r T) := by
  refine Shifts.of_raw h.hF ?_ fun y X hy => by
    rw [Ctx.insert_wit_ne (by rw [VarSymb.shiftW_rt]; exact Ctx.insert_wit_rt hy)]
    exact h.wit y X (Ctx.insert_wit_some hy)
  intro v U hlp hv
  by_cases hvr : v = .root r
  · subst hvr
    have hTU : T = U := by simpa [Ctx.insert] using hv
    subst hTU
    exact ref_insert_root Γ₂ r T
  · have hv' : Γ₁ v = some U := Ctx.insert_ne_some hv hvr
    have hrt : v.rt ≠ r := fun he => by rw [hr v he] at hv'; cases hv'
    rw [ref_insert_ne T (by rwa [VarSymb.shift_rt])]
    exact h v U ((Ctx.ref_nonproj Γ₁ hlp).trans hv')

/-- Identity witnesses map along: they are read off the context (`Ctx.witT`). -/
theorem Shifts.witT {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Shifts k Γ₁ Γ₂) {y : VarSymb} {X : VarType}
    (hy : Γ₁.witT y = some X) : Γ₂.witT (y.shift k) = some X := by
  obtain ⟨hT, hO, hr⟩ := witT_spec hy
  exact witT_of hT hO (h y _ hr)

/-- ⭐A witness's view shifts into the view of the shifted witness (`VarSymb.shiftW`). -/
theorem Shifts.optIn {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Shifts k Γ₁ Γ₂) {y : VarSymb} {X : VarType}
    (hy : Γ₁.wit y = some X) : Shifts k (Γ₁.optIn y) (Γ₂.optIn (y.shiftW k)) := by
  refine Shifts.of_raw h.hF ?_ fun z Z hz => (le_optIn Γ₂ _).wit _ _ (h.wit z Z hz)
  intro v T hlp hv
  by_cases hc : v = .step y .dia
  · subst hc
    rw [optIn_content hy] at hv
    cases hv
    rw [VarSymb.shift_dia_shiftW, Ctx.ref_nonproj _ rfl]
    exact optIn_content (h.wit y _ hy)
  · rw [optIn_ne hc] at hv
    exact (le_optIn Γ₂ _).ref (h v T ((Ctx.ref_nonproj Γ₁ hlp).trans hv))

/-- An identity view shifts into the identity view of the shifted witness. -/
theorem Shifts.optInT {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Shifts k Γ₁ Γ₂) {y : VarSymb} {X : VarType}
    (hy : Γ₁.witT y = some X) : Shifts k (Γ₁.optInT y) (Γ₂.optInT (y.shift k)) := by
  refine Shifts.of_raw h.hF ?_ fun z Z hz => (le_optInT Γ₂ _).wit _ _ (h.wit z Z hz)
  intro v T hlp hv
  by_cases hc : v = .step y .at
  · subst hc
    rw [optInT_content hy] at hv
    cases hv
    rw [VarSymb.shift_proj (s := Step.at) rfl, Ctx.ref_nonproj _ rfl]
    exact optInT_content (h.witT hy)
  · rw [optInT_ne hc] at hv
    exact (le_optInT Γ₂ _).ref (h v T ((Ctx.ref_nonproj Γ₁ hlp).trans hv))

end Ctx

/-! ## Shifting terms and formulas -/

mutual
  def Func.shift {σ : Signature} {k : ℕ} : {Γ₁ Γ₂ : Ctx} → Ctx.Shifts k Γ₁ Γ₂ →
      {n : ℕ} → Func σ Γ₁ n → Func σ Γ₂ n
    | _, _, _, _, .F f => .F f
    | _, _, h, _, .eval g t => .eval (Func.shift h g) (Term.shift h t)

  /-- ⭐Moving a term one view further in. -/
  def Term.shift {σ : Signature} {k : ℕ} : {Γ₁ Γ₂ : Ctx} → Ctx.Shifts k Γ₁ Γ₂ →
      {T : VarType} → {a : Ann T} → Term σ Γ₁ T a → Term σ Γ₂ T (a.shift k)
    | _, _, h, _, _, .var v hv => .var (v.shift k) (h v _ hv)
    | _, _, h, _, _, .func f => .func (Func.shift h f)
    | _, _, _, _, _, .unit => .unit
    | _, _, h, _, _, .pair s t => .pair (Term.shift h s) (Term.shift h t)
    | _, _, h, _, _, .boxtm t => .boxtm (Term.shift h.boxIn t)
    | _, _, h, _, _, .diatm x hx t =>
        .diatm (x.shift k) (hx.imp fun _ hX => h x _ hX) (Term.shift (h.diaIn x) t)
end

def Rel.shift {σ : Signature} {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Ctx.Shifts k Γ₁ Γ₂) :
    {n : ℕ} → Rel σ Γ₁ n → Rel σ Γ₂ n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (Rel.shift h ρ) (Term.shift h t)

/-- ⭐Moving a formula one view further in. -/
def WFF.shift {σ : Signature} : {k : ℕ} → {Γ₁ Γ₂ : Ctx} → {d : ℕ} →
    Ctx.Shifts k Γ₁ Γ₂ → Γ₁.SlotsFrom d → WFF σ Γ₁ d → WFF σ Γ₂ d
  | _, _, _, _, h, _, .atom ρ => .atom (Rel.shift h ρ)
  | _, _, _, _, h, _, .eq t s => .eq (Term.shift h t) (Term.shift h s)
  | _, _, _, _, _, _, .top => .top
  | _, _, _, _, _, _, .bot => .bot
  | _, _, _, _, h, hs, .and φ ψ => .and (WFF.shift h hs φ) (WFF.shift h hs ψ)
  | _, _, _, _, h, hs, .or φ ψ => .or (WFF.shift h hs φ) (WFF.shift h hs ψ)
  | _, _, _, _, h, hs, .imp φ ψ => .imp (WFF.shift h hs φ) (WFF.shift h hs ψ)
  | _, _, _, _, h, hs, .all T φ =>
      .all T (WFF.shift (h.insert (hs.rootFresh le_rfl) T) (hs.insert T) φ)
  | _, _, _, _, h, hs, .ex T φ =>
      .ex T (WFF.shift (h.insert (hs.rootFresh le_rfl) T) (hs.insert T) φ)
  | _, _, _, _, h, hs, .box φ => .box (WFF.shift h.boxIn hs.boxIn φ)
  | k, _, _, _, h, hs, .dia x hx φ =>
      .dia (x.shift k) (hx.imp fun _ hX => h x _ hX) (WFF.shift (h.diaIn x) (hs.diaIn x) φ)
  | _, _, _, _, h, _, .here hT s t hO => .here hT (Term.shift h s) (Term.shift h t)
  | _, _, _, _, h, _, .back hB L s t => .back hB L (Term.shift h s) (Term.shift h t)
  | _, _, _, _, h, hs, .retS hB S t Φ =>
      .retS hB S (Term.shift h t)
        (WFF.shift (h.boxIn.insert (hs.boxIn.rootFresh le_rfl) _) (hs.boxIn.insert _) Φ)
  | k, _, _, _, h, hs, .retxS hB y hy S t Φ =>
      .retxS hB (y.shift k) (hy.imp fun _ hY => h y _ hY) S (Term.shift h t)
        (WFF.shift ((h.diaIn y).insert ((hs.diaIn y).rootFresh le_rfl) _)
          ((hs.diaIn y).insert _) Φ)
  | _, _, _, _, h, hs, .link hV hF t Φ =>
      .link hV hF (Term.shift h t)
        (WFF.shift (h.boxIn.insert (hs.boxIn.rootFresh le_rfl) _) (hs.boxIn.insert _) Φ)
  | k, _, _, _, h, hs, .linkx hV hF y hy t Φ =>
      .linkx hV hF (y.shift k) (hy.imp fun _ hY => h y _ hY) (Term.shift h t)
        (WFF.shift ((h.diaIn y).insert ((hs.diaIn y).rootFresh le_rfl) _)
          ((hs.diaIn y).insert _) Φ)
  | k, _, _, _, h, hs, .optx hO .arrow y hy φ =>
      .optx hO .arrow (y.shiftW k) (hy.imp fun _ hX => h.wit y _ hX)
        (WFF.shift (hy.elim fun _ hX => h.optIn hX) (hs.optIn y) φ)
  | _, _, _, _, h, _, .up hU _ _ => absurd h.hF (by rw [ModalSys.noFour_of_upOn hU]; decide)
  | k, _, _, _, h, hs, .optx hO .ident y hy φ =>
      .optx hO .ident (y.shift k) (hy.imp fun _ hX => h.witT hX)
        (WFF.shift (hy.elim fun _ hX => h.optInT hX) (hs.optInT y) φ)


/-- ⭐Shifting commutes with equality at every type, as `eqRec_collapse` does for collapsing: what a
    `□`-equation gives at a proper successor, one step in. -/
theorem eqRec_shift {σ : Signature} {k : ℕ} {d : ℕ} : {Γ₁ Γ₂ : Ctx} →
    (h : Ctx.Shifts k Γ₁ Γ₂) → (hs : Γ₁.SlotsFrom d) → (T : VarType) → {a : Ann T} →
    (t s : Term σ Γ₁ T a) →
    WFF.shift h hs (eqRec T t s : WFF σ Γ₁ d) = eqRec T (Term.shift h t) (Term.shift h s)
  | _, _, h, hs, .Var, .var, t, s =>
      (congrArg (WFF.shift h hs) (eqRec_Var t s)).trans (eqRec_Var _ _).symm
  | _, _, _, _, .VTypeOne, .one, .unit, .unit => rfl
  | _, _, h, hs, .VTypeProd A B, .prod _ _, .pair t₁ t₂, .pair s₁ s₂ => by
      change WFF.and (WFF.shift h hs (eqRec A t₁ s₁)) (WFF.shift h hs (eqRec B t₂ s₂)) = _
      rw [eqRec_shift h hs A, eqRec_shift h hs B]
      rfl
  | _, _, h, hs, .VTypeBox A, .box _, .boxtm t, .boxtm s => by
      change WFF.box (WFF.shift h.boxIn hs.boxIn (eqRec A t s)) = _
      rw [eqRec_shift h.boxIn hs.boxIn A]
      rfl
  | _, _, h, hs, .VTypeDia A, .dia x _, .diatm _ _ t, .diatm _ _ s => by
      change WFF.imp (WFF.dia _ _ (WFF.imp (WFF.shift (h.diaIn x) (hs.diaIn x)
        (eqRec A t s)) .bot)) .bot = _
      rw [eqRec_shift (h.diaIn x) (hs.diaIn x) A]
      rfl

end V12M
