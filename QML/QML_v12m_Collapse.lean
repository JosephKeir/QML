import QML.QML_v12m_WFF

/-!
# QML v12m — collapsing a level (weak T)

Under T a necessary object can be read at the current world.  Syntactically this moves a term or
formula written in a `□` view down to the current level: every address that descends through the
collapsed `box` reads `here` instead, and one that keeps an object through it (`keep`, under 4)
reads the object itself.  Inside the moved syntax there are further views, so the collapsed step
is the level step with exactly `k` level steps after it, `k` being the number of views entered
since (`VarSymb.collapse k`).

* `Ctx.Collapses k Γ₁ Γ₂`: everything `Γ₁` reaches, `Γ₂` reaches after collapsing.  It holds for
  `Γ.boxIn` and `Γ` under T (`Ctx.collapses_boxIn_self`) and passes into views and binders.
* `Term.collapse`, `WFF.collapse`: the syntactic operations.  Annotations collapse with the level
  they sit at (`Ann.collapse`), consistently with `Ann.idxAt` (`Ann.idxAt_collapse`).
-/

namespace V12M

/-! ## Collapsing addresses -/

namespace VarSymb

theorem collapse_proj [ModalSys] {k : ℕ} {v : VarSymb} {s : Step} (hs : s.isProj = true) :
    (step v s).collapse k = step (v.collapse k) s := by
  simp only [collapse, if_pos hs]

theorem collapse_level_zero [ModalSys] {v : VarSymb} {s : Step} (hs : s.isProj = false)
    (hk : s ≠ .keep) (hd : s ≠ .dia) : (step v s).collapse 0 = step v .here := by
  simp only [collapse, hs, Bool.false_eq_true, if_false, if_neg hk, if_neg hd]

/-- A content collapsed onto the identity arrow: with `Opt` on, the content read there. -/
theorem collapse_dia_zero [ModalSys] {v : VarSymb} :
    (step v .dia).collapse 0 = step v Step.diaZero := rfl

theorem _root_.V12M.Step.diaZero_isProj [ModalSys] : Step.diaZero.isProj = true := by
  unfold Step.diaZero; split <;> rfl

theorem collapse_dia_zero_opt [ModalSys] {v : VarSymb} (hO : ModalSys.Opt = true) :
    (step v .dia).collapse 0 = step v .at := by
  rw [collapse_dia_zero, Step.diaZero, if_pos hO]

theorem collapse_dia_zero_noOpt [ModalSys] {v : VarSymb} (hO : ModalSys.Opt = false) :
    (step v .dia).collapse 0 = step v .here := by
  rw [collapse_dia_zero, Step.diaZero, if_neg (by rw [hO]; decide)]

/-- With `Opt` off every level step but `keep` collapses to `here`, as before `Opt`. -/
theorem collapse_level_zero_noOpt [ModalSys] {v : VarSymb} {s : Step} (hs : s.isProj = false)
    (hk : s ≠ .keep) (hO : ModalSys.Opt = false) : (step v s).collapse 0 = step v .here := by
  by_cases hd : s = .dia
  · subst hd; exact collapse_dia_zero_noOpt hO
  · exact collapse_level_zero hs hk hd

theorem collapse_at [ModalSys] {k : ℕ} {v : VarSymb} :
    (step v .at).collapse k = step (v.collapse k) .at :=
  collapse_proj rfl

theorem collapse_keep_zero [ModalSys] {v : VarSymb} : (step v .keep).collapse 0 = v := rfl

/-- With `Opt`, a possible object's content collapses to its identity content (docs §12.53). -/
theorem collapse_content_zero_opt [ModalSys] (hO : ModalSys.Opt = true) (x : VarSymb) :
    x.content.collapse 0 = step x .at := by
  unfold content
  split_ifs
  · rw [collapse_proj rfl]
    rfl
  · exact collapse_dia_zero_opt hO

/-- A content one level further in collapses to the content (docs §12.53). -/
theorem collapse_content_succ [ModalSys] {k : ℕ} (x : VarSymb) :
    x.content.collapse (k + 1) = (x.collapse k).content := by
  unfold content
  split_ifs
  · rw [collapse_proj rfl]
    simp only [collapse, Step.isProj, Bool.false_eq_true, if_false]
  · simp only [collapse, Step.isProj, Bool.false_eq_true, if_false]

theorem collapse_level_succ [ModalSys] {k : ℕ} {v : VarSymb} {s : Step} (hs : s.isProj = false) :
    (step v s).collapse (k + 1) = step (v.collapse k) s := by
  simp only [collapse, hs, Bool.false_eq_true, if_false]

theorem shift_proj {k : ℕ} {v : VarSymb} {s : Step} (hs : s.isProj = true) :
    (step v s).shift k = step (v.shift k) s := by
  simp only [shift, if_pos hs]

theorem shift_level_zero {v : VarSymb} {s : Step} (hs : s.isProj = false) :
    (step v s).shift 0 = step (step v .keep) s := by
  simp only [shift, hs, Bool.false_eq_true, if_false]

theorem shift_level_succ {k : ℕ} {v : VarSymb} {s : Step} (hs : s.isProj = false) :
    (step v s).shift (k + 1) = step (v.shift k) s := by
  simp only [shift, hs, Bool.false_eq_true, if_false]

/-- Collapses at two levels commute (the outer one shifts by one). -/
theorem collapse_collapse [ModalSys] : ∀ (v : VarSymb) (k m : ℕ),
    (v.collapse (k + 1 + m)).collapse m = (v.collapse m).collapse (k + m)
  | root _, _, _ => rfl
  | step v s, k, m => by
      by_cases hs : s.isProj = true
      · rw [collapse_proj hs, collapse_proj hs, collapse_proj hs, collapse_proj hs,
          collapse_collapse v k m]
      · have hs' : s.isProj = false := Bool.eq_false_iff.mpr hs
        cases m with
        | zero =>
            by_cases hk : s = .keep
            · subst hk
              simp only [Nat.add_zero, collapse_level_succ (s := Step.keep) rfl, collapse_keep_zero]
            · by_cases hd : s = .dia
              · subst hd
                simp only [Nat.add_zero, collapse_level_succ (s := Step.dia) rfl, collapse_dia_zero,
                  collapse_proj Step.diaZero_isProj]
              · simp only [Nat.add_zero, collapse_level_succ hs', collapse_level_zero hs' hk hd,
                  collapse_proj (s := Step.here) rfl]
        | succ m =>
            rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega,
              show k + (m + 1) = (k + m) + 1 by omega]
            simp only [collapse_level_succ hs']
            rw [collapse_collapse v k m]

/-- A collapse outside a shift commutes with it (the collapse moves out by one). -/
theorem collapse_shift [ModalSys] : ∀ (v : VarSymb) (k m : ℕ),
    (v.collapse (k + 1 + m)).shift m = (v.shift m).collapse (k + 2 + m)
  | root _, _, _ => rfl
  | step v s, k, m => by
      by_cases hs : s.isProj = true
      · rw [collapse_proj hs, shift_proj hs, shift_proj hs, collapse_proj hs, collapse_shift v k m]
      · have hs' : s.isProj = false := Bool.eq_false_iff.mpr hs
        cases m with
        | zero =>
            simp only [Nat.add_zero, collapse_level_succ hs', shift_level_zero hs',
              collapse_level_succ (s := Step.keep) rfl]
        | succ m =>
            rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega,
              show k + 2 + (m + 1) = (k + 2 + m) + 1 by omega]
            simp only [collapse_level_succ hs', shift_level_succ hs']
            rw [collapse_shift v k m]

end VarSymb

theorem Step.levels_cons (s : Step) (p : List Step) :
    Step.levels (s :: p) = (if s.isProj then 0 else 1) + Step.levels p := rfl

/-- A collapse outside a shift commutes with it, on annotations. -/
theorem Ann.collapse_shift [ModalSys] : ∀ {T : VarType} (a : Ann T) (k m : ℕ),
    (a.collapse (k + 1 + m)).shift m = (a.shift m).collapse (k + 2 + m)
  | _, .var, _, _ => rfl
  | _, .one, _, _ => rfl
  | _, .prod a b, k, m => by
      change Ann.prod _ _ = Ann.prod _ _
      rw [Ann.collapse_shift a k m, Ann.collapse_shift b k m]
  | _, .box a, k, m => by
      change Ann.box ((a.collapse (k + 1 + m + 1)).shift (m + 1)) =
        Ann.box ((a.shift (m + 1)).collapse (k + 2 + m + 1))
      rw [show k + 1 + m + 1 = k + 1 + (m + 1) by omega,
        show k + 2 + m + 1 = k + 2 + (m + 1) by omega, Ann.collapse_shift a k (m + 1)]
  | _, .dia i a, k, m => by
      change Ann.dia ((i.collapse (k + 1 + m)).shift m)
          ((a.collapse (k + 1 + m + 1)).shift (m + 1)) =
        Ann.dia ((i.shift m).collapse (k + 2 + m)) ((a.shift (m + 1)).collapse (k + 2 + m + 1))
      rw [show k + 1 + m + 1 = k + 1 + (m + 1) by omega,
        show k + 2 + m + 1 = k + 2 + (m + 1) by omega, Ann.collapse_shift a k (m + 1),
        VarSymb.collapse_shift i k m]

/-- The index a path reaches in a collapsed annotation. -/
theorem Ann.idxAt_collapse [ModalSys] : ∀ {T : VarType} (a : Ann T) (k : ℕ) (p : List Step),
    (a.collapse k).idxAt p = (a.idxAt p).collapse (k + Step.levels p)
  | _, .var, _, [] => rfl
  | _, .var, _, _ :: _ => rfl
  | _, .one, _, [] => rfl
  | _, .one, _, _ :: _ => rfl
  | _, .prod _ _, _, [] => rfl
  | _, .prod a _, k, .fst :: p => by
      change (a.collapse k).idxAt p = (a.idxAt p).collapse (k + (0 + Step.levels p))
      rw [Ann.idxAt_collapse a k p, Nat.zero_add]
  | _, .prod _ b, k, .snd :: p => by
      change (b.collapse k).idxAt p = (b.idxAt p).collapse (k + (0 + Step.levels p))
      rw [Ann.idxAt_collapse b k p, Nat.zero_add]
  | _, .prod _ _, _, .box :: _ => rfl
  | _, .prod _ _, _, .dia :: _ => rfl
  | _, .prod _ _, _, .here :: _ => rfl
  | _, .prod _ _, _, .keep :: _ => rfl
  | _, .prod _ _, _, (.up _ _) :: _ => rfl
  | _, .box _, _, [] => rfl
  | _, .box a, k, .box :: p => by
      change (a.collapse (k + 1)).idxAt p = _
      rw [Ann.idxAt_collapse a (k + 1) p]
      change _ = (a.idxAt p).collapse (k + (1 + Step.levels p))
      rw [Nat.add_assoc]
  | _, .box a, k, .here :: p => by
      change ((a.collapse (k + 1)).idxAt p).collapse (Step.levels p) =
        ((a.idxAt p).collapse (Step.levels p)).collapse (k + (0 + Step.levels p))
      rw [Ann.idxAt_collapse a (k + 1) p, Nat.zero_add, VarSymb.collapse_collapse]
  | _, .box a, k, .keep :: p => by
      change (Ann.box ((a.collapse (k + 1)).shift 0)).idxAt p =
        ((Ann.box (a.shift 0)).idxAt p).collapse (k + (1 + Step.levels p))
      rw [← Nat.add_assoc, ← Ann.idxAt_collapse (Ann.box (a.shift 0)) (k + 1) p]
      change (Ann.box ((a.collapse (k + 1 + 0)).shift 0)).idxAt p =
        (Ann.box ((a.shift 0).collapse (k + 2 + 0))).idxAt p
      rw [Ann.collapse_shift a k 0]
  | _, .box _, _, .fst :: _ => rfl
  | _, .box _, _, .snd :: _ => rfl
  | _, .box _, _, .dia :: _ => rfl
  | _, .box _, _, .at :: _ => rfl
  | _, .box _, _, (.up _ _) :: _ => rfl
  | _, .dia _ _, _, [] => rfl
  | _, .dia _ a, k, .dia :: p => by
      change (a.collapse (k + 1)).idxAt p = _
      rw [Ann.idxAt_collapse a (k + 1) p]
      change _ = (a.idxAt p).collapse (k + (1 + Step.levels p))
      rw [Nat.add_assoc]
  | _, .dia _ _, _, .fst :: _ => rfl
  | _, .dia _ _, _, .snd :: _ => rfl
  | _, .dia _ _, _, .box :: _ => rfl
  | _, .dia _ _, _, .here :: _ => rfl
  | _, .dia _ _, _, (.up _ _) :: _ => rfl
  | _, .dia _ a, k, .at :: p => by
      change ((a.collapse (k + 1)).idxAt p).collapse (Step.levels p) =
        ((a.idxAt p).collapse (Step.levels p)).collapse (k + (0 + Step.levels p))
      rw [Ann.idxAt_collapse a (k + 1) p, Nat.zero_add, VarSymb.collapse_collapse]
  | _, .dia i a, k, .keep :: p => by
      change (Ann.dia (.step (i.collapse k) .keep) ((a.collapse (k + 1)).shift 0)).idxAt p =
        ((Ann.dia (.step i .keep) (a.shift 0)).idxAt p).collapse (k + (1 + Step.levels p))
      rw [← Nat.add_assoc, ← Ann.idxAt_collapse (Ann.dia (.step i .keep) (a.shift 0)) (k + 1) p]
      change (Ann.dia (.step (i.collapse k) .keep) ((a.collapse (k + 1 + 0)).shift 0)).idxAt p =
        (Ann.dia ((VarSymb.step i .keep).collapse (k + 1))
          ((a.shift 0).collapse (k + 2 + 0))).idxAt p
      rw [Ann.collapse_shift a k 0, VarSymb.collapse_level_succ (s := .keep) rfl]
  | _, .prod _ _, _, .at :: _ => rfl

variable [ModalSys]

/-- Collapsing a level further out keeps a contents address a contents address. -/
theorem VarSymb.inner_collapse_succ (u : VarSymb) (k : ℕ) :
    u.inner.collapse (k + 1) = (u.collapse k).inner := by
  unfold VarSymb.inner
  split_ifs
  · rw [VarSymb.collapse_proj (s := .here) rfl, VarSymb.collapse_level_succ (s := .keep) rfl]
  · rw [VarSymb.collapse_level_succ (s := .box) rfl]

/-- Collapsing the view of a contents address reads the object here. -/
theorem VarSymb.inner_collapse_zero (u : VarSymb) : u.inner.collapse 0 = .step u .here := by
  unfold VarSymb.inner
  split_ifs
  · rw [VarSymb.collapse_proj (s := .here) rfl, VarSymb.collapse_keep_zero]
  · exact VarSymb.collapse_level_zero (s := .box) rfl (by decide) (by decide)

/-! ## Collapsing contexts -/

namespace Ctx

theorem boxIn_step_box {Γ : Ctx} {u : VarSymb} {T : VarType}
    (h : Γ.boxIn (.step u .box) = some T) : Γ.ref u = some (.VTypeBox T) :=
  (boxIn_box h).2

theorem ref_insert_ne {Γ : Ctx} {r : Root} (T : VarType) :
    ∀ {v : VarSymb}, v.rt ≠ r → (Γ.insert r T).ref v = Γ.ref v
  | .root r', h => Ctx.insert_ne_rt h
  | .step v s, h => by
      simp only [Ctx.ref]
      split_ifs
      · rw [ref_insert_ne T (v := v) h]
      · exact Ctx.insert_ne_rt h

/-- `Γ₂` reaches everything `Γ₁` reaches, with the level `k` below collapsed.  Collapsing is T's,
    and carries it. -/
structure Collapses (k : ℕ) (Γ₁ Γ₂ : Ctx) : Prop where
  hT : ModalSys.T = true
  ty : ∀ v T, Γ₁.ref v = some T → Γ₂.ref (v.collapse k) = some T
  /-- ⭐**Witnesses** (M2, docs §12.30): one along the collapsed arrow becomes an identity witness
      (`◇⁰_y` collapses to `◇⁰ᵀ_y`, as `y.dia` collapses to `y.at`); one further in maps along. -/
  wit : ∀ y X, Γ₁.wit y = some X →
    (k = 0 → Γ₂.witT y = some X) ∧ (∀ k', k = k' + 1 → Γ₂.wit (y.collapse k') = some X)

instance {k : ℕ} {Γ₁ Γ₂ : Ctx} :
    CoeFun (Collapses k Γ₁ Γ₂)
      (fun _ => ∀ v T, Γ₁.ref v = some T → Γ₂.ref (v.collapse k) = some T) :=
  ⟨Collapses.ty⟩

/-- It suffices to check the visible non-projection addresses. -/
theorem Collapses.of_raw {k : ℕ} {Γ₁ Γ₂ : Ctx} (hT : ModalSys.T = true)
    (h : ∀ v T, v.lastProj = false → Γ₁ v = some T → Γ₂.ref (v.collapse k) = some T)
    (hwit : ∀ y X, Γ₁.wit y = some X →
      (k = 0 → Γ₂.witT y = some X) ∧ (∀ k', k = k' + 1 → Γ₂.wit (y.collapse k') = some X) := by
      intro _ _ h; cases h) :
    Collapses k Γ₁ Γ₂ := by
  refine ⟨hT, ?_, hwit⟩
  intro v
  induction v with
  | root r => intro T hv; exact h _ _ rfl hv
  | step v s ih =>
      intro T hv
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ _ hs] at hv
        rw [VarSymb.collapse_proj (Step.isProj_of_isStruct hs), Ctx.ref_step_proj _ _ hs]
        cases hU : Γ₁.ref v with
        | none => rw [hU] at hv; cases hv
        | some U => rw [hU] at hv; rw [ih U hU]; exact hv
      · exact h _ _ (show s.isStruct = false from Bool.eq_false_iff.mpr hs)
          (by rwa [Ctx.ref_step_nonproj _ _ hs] at hv)

/-- ⭐Under T the `□` view collapses onto the current level. -/
theorem collapses_boxIn_self (hT : ModalSys.T = true) (Γ : Ctx) : Collapses 0 Γ.boxIn Γ := by
  refine Collapses.of_raw hT ?_ fun y X hy => ?_
  swap
  · obtain ⟨hO, -, hr⟩ := boxIn_wit.mp hy
    exact ⟨fun _ => witT_of hT hO hr, fun _ h => absurd h (by omega)⟩
  intro v T _ hv
  match v with
  | .step u .box =>
      rw [VarSymb.collapse_level_zero rfl (by decide) (by decide), Ctx.ref_step_proj _ _ rfl,
        boxIn_step_box hv]
      simp only [Option.bind_some, VarType.step, hT, if_true]
  | .step u .keep =>
      rw [VarSymb.collapse_keep_zero]
      exact (boxIn_keep hv).2.1
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem Collapses.boxIn {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Collapses k Γ₁ Γ₂) :
    Collapses (k + 1) Γ₁.boxIn Γ₂.boxIn := by
  refine Collapses.of_raw h.hT ?_ fun y X hy => ?_
  swap
  · obtain ⟨hO, hk, hr⟩ := boxIn_wit.mp hy
    exact ⟨fun h0 => absurd h0 (by omega), fun k' hk' => by
      obtain rfl : k = k' := by omega
      exact boxIn_wit.mpr ⟨hO, hk, h y _ hr⟩⟩
  intro v T _ hv
  match v with
  | .step u .box =>
      obtain ⟨hk, hu⟩ := boxIn_box hv
      rw [VarSymb.collapse_level_succ rfl, Ctx.ref_nonproj _ rfl]
      exact boxIn_box_of hk (h u _ hu)
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := boxIn_keep hv
      rw [VarSymb.collapse_level_succ rfl, Ctx.ref_nonproj _ rfl]
      exact boxIn_keep_of' hF (h u _ hu) hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem Collapses.diaIn {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Collapses k Γ₁ Γ₂) (x : VarSymb) :
    Collapses (k + 1) (Γ₁.diaIn x) (Γ₂.diaIn (x.collapse k)) := by
  refine Collapses.of_raw h.hT ?_ fun y X hy => ?_
  swap
  · obtain ⟨hO, hk, hr⟩ := (boxIn_wit (Γ := Γ₁)).mp hy
    exact ⟨fun h0 => absurd h0 (by omega), fun k' hk' => by
      obtain rfl : k = k' := by omega
      exact (boxIn_wit (Γ := Γ₂)).mpr ⟨hO, hk, h y _ hr⟩⟩
  intro v T _ hv
  match v with
  | .step u .dia =>
      obtain ⟨hk, rfl, hx⟩ := diaIn_dia hv
      have hc := ref_diaIn_content (h u _ hx)
      rwa [VarSymb.content_dia hk, ← VarSymb.collapse_level_succ (k := k) rfl] at hc
  | .step u .at =>
      obtain ⟨hk, rfl, hx⟩ := diaIn_at hv
      have hc := ref_diaIn_content (h x _ hx)
      rw [VarSymb.content_keepOpt hk] at hc
      rwa [VarSymb.collapse_proj rfl, VarSymb.collapse_level_succ rfl]
  | .step u .box =>
      obtain ⟨hk, hu⟩ := boxIn_box (Γ := Γ₁) hv
      rw [VarSymb.collapse_level_succ rfl, Ctx.ref_nonproj _ rfl]
      exact boxIn_box_of (Γ := Γ₂) hk (h u _ hu)
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := boxIn_keep (Γ := Γ₁) hv
      rw [VarSymb.collapse_level_succ rfl, Ctx.ref_nonproj _ rfl]
      exact boxIn_keep_of' hF (h u _ hu) hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

theorem Collapses.insert {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Collapses k Γ₁ Γ₂) {r : Root}
    (hr : Γ₁.RootFresh r) (T : VarType) : Collapses k (Γ₁.insert r T) (Γ₂.insert r T) := by
  refine Collapses.of_raw h.hT ?_ fun y X hy => ?_
  swap
  · have hrt : y.rt ≠ r := Ctx.insert_wit_rt hy
    replace hy := Ctx.insert_wit_some hy
    obtain ⟨h₀, hs⟩ := h.wit y X hy
    refine ⟨fun hk => ?_, fun k' hk => ?_⟩
    · obtain ⟨hT, hO, hy'⟩ := witT_spec (h₀ hk)
      exact witT_of hT hO (by rw [ref_insert_ne T hrt]; exact hy')
    · rw [Ctx.insert_wit_ne (by rwa [VarSymb.collapse_rt])]
      exact hs k' hk
  intro v U hlp hv
  by_cases hvr : v = .root r
  · subst hvr
    have hTU : T = U := by simpa [Ctx.insert] using hv
    subst hTU
    exact ref_insert_root Γ₂ r T
  · have hv' : Γ₁ v = some U := Ctx.insert_ne_some hv hvr
    have hrt : v.rt ≠ r := fun he => by rw [hr v he] at hv'; cases hv'
    rw [ref_insert_ne T (by rwa [VarSymb.collapse_rt])]
    exact h v U ((Ctx.ref_nonproj Γ₁ hlp).trans hv')

/-- Identity witnesses map along: they are read off the context (`Ctx.witT`). -/
theorem Collapses.witT {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Collapses k Γ₁ Γ₂) {y : VarSymb} {X : VarType}
    (hy : Γ₁.witT y = some X) : Γ₂.witT (y.collapse k) = some X := by
  obtain ⟨hT, hO, hr⟩ := witT_spec hy
  exact witT_of hT hO (h y _ hr)

/-- ⭐**`T_box`'s collapse of a witness's view** (M2, docs §12.25): at level 0, the view of a
    witness along the collapsed arrow collapses onto its identity view — `y.dia` to `y.at`. -/
theorem Collapses.optIn_zero {Γ₁ Γ₂ : Ctx} (h : Collapses 0 Γ₁ Γ₂) (hO : ModalSys.Opt = true)
    {y : VarSymb} {X : VarType} (hy : Γ₁.wit y = some X) :
    Collapses 0 (Γ₁.optIn y) (Γ₂.optInT y) := by
  refine Collapses.of_raw h.hT ?_ fun z Z hz => ?_
  swap
  · obtain ⟨h₀, hs⟩ := h.wit z Z hz
    exact ⟨fun hk => (le_optInT Γ₂ y).witT (h₀ hk),
      fun k' hk => (le_optInT Γ₂ y).wit _ _ (hs k' hk)⟩
  intro v T hlp hv
  by_cases hc : v = .step y .dia
  · subst hc
    rw [optIn_content hy] at hv
    cases hv
    rw [VarSymb.collapse_dia_zero_opt hO, Ctx.ref_nonproj _ rfl]
    exact optInT_content ((h.wit y _ hy).1 rfl)
  · rw [optIn_ne hc] at hv
    exact (le_optInT Γ₂ y).ref (h v T ((Ctx.ref_nonproj Γ₁ hlp).trans hv))

/-- A witness's view further in collapses onto the view of the collapsed witness. -/
theorem Collapses.optIn_succ {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Collapses (k + 1) Γ₁ Γ₂) {y : VarSymb}
    {X : VarType} (hy : Γ₁.wit y = some X) :
    Collapses (k + 1) (Γ₁.optIn y) (Γ₂.optIn (y.collapse k)) := by
  refine Collapses.of_raw h.hT ?_ fun z Z hz => ?_
  swap
  · obtain ⟨h₀, hs⟩ := h.wit z Z hz
    exact ⟨fun hk => (le_optIn Γ₂ _).witT (h₀ hk),
      fun k' hk => (le_optIn Γ₂ _).wit _ _ (hs k' hk)⟩
  intro v T hlp hv
  by_cases hc : v = .step y .dia
  · subst hc
    rw [optIn_content hy] at hv
    cases hv
    rw [VarSymb.collapse_level_succ rfl, Ctx.ref_nonproj _ rfl]
    exact optIn_content ((h.wit y _ hy).2 k rfl)
  · rw [optIn_ne hc] at hv
    exact (le_optIn Γ₂ _).ref (h v T ((Ctx.ref_nonproj Γ₁ hlp).trans hv))

/-- An identity view collapses onto the identity view of the collapsed witness. -/
theorem Collapses.optInT {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Collapses k Γ₁ Γ₂) {y : VarSymb}
    {X : VarType} (hy : Γ₁.witT y = some X) :
    Collapses k (Γ₁.optInT y) (Γ₂.optInT (y.collapse k)) := by
  refine Collapses.of_raw h.hT ?_ fun z Z hz => ?_
  swap
  · obtain ⟨h₀, hs⟩ := h.wit z Z hz
    exact ⟨fun hk => (le_optInT Γ₂ _).witT (h₀ hk),
      fun k' hk => (le_optInT Γ₂ _).wit _ _ (hs k' hk)⟩
  intro v T hlp hv
  by_cases hc : v = .step y .at
  · subst hc
    rw [optInT_content hy] at hv
    cases hv
    rw [VarSymb.collapse_at, Ctx.ref_nonproj _ rfl]
    exact optInT_content (h.witT hy)
  · rw [optInT_ne hc] at hv
    exact (le_optInT Γ₂ _).ref (h v T ((Ctx.ref_nonproj Γ₁ hlp).trans hv))

/-- ⭐Under T with `Opt`, the `◇_x` view collapses onto `x`'s identity view: `x.dia` to `x.at` and
    `u.box` to `u.here`.  A possible term's body, read at the identity arrow (docs §12.30). -/
theorem collapses_diaIn_optInT (hT : ModalSys.T = true) (hO : ModalSys.Opt = true) (Γ : Ctx)
    {x : VarSymb} {X : VarType} (hx : Γ.ref x = some (.VTypeDia X)) :
    Collapses 0 (Γ.diaIn x) (Γ.optInT x) := by
  refine Collapses.of_raw hT ?_ fun y Y hy => ?_
  swap
  · obtain ⟨hO', -, hr⟩ := (boxIn_wit (Γ := Γ)).mp hy
    exact ⟨fun _ => (le_optInT Γ x).witT (witT_of hT hO' hr), fun _ h => absurd h (by omega)⟩
  intro v T _ hv
  match v with
  | .step u .dia =>
      obtain ⟨-, rfl, hu⟩ := diaIn_dia hv
      rw [hx] at hu
      cases hu
      rw [VarSymb.collapse_dia_zero_opt hO, Ctx.ref_nonproj _ rfl]
      exact optInT_content (witT_of hT hO hx)
  | .step u .at =>
      obtain ⟨-, rfl, hu⟩ := diaIn_at hv
      rw [hx] at hu
      cases hu
      rw [VarSymb.collapse_at, VarSymb.collapse_keep_zero, Ctx.ref_nonproj _ rfl]
      exact optInT_content (witT_of hT hO hx)
  | .step u .box =>
      rw [VarSymb.collapse_level_zero rfl (by decide) (by decide), Ctx.ref_step_proj _ _ rfl,
        (le_optInT Γ x).ref (boxIn_step_box (Γ := Γ) hv)]
      simp only [Option.bind_some, VarType.step, hT, if_true]
  | .step u .keep =>
      rw [VarSymb.collapse_keep_zero]
      exact (le_optInT Γ x).ref (boxIn_keep (Γ := Γ) hv).2.1
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

/-- `collapses_diaIn_optInT` at a named identity witness. -/
theorem collapses_diaIn_optInT' {Γ : Ctx} {x z : VarSymb}
    (h : ModalSys.T = true ∧ ModalSys.Opt = true ∧ x = z)
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) : Collapses 0 (Γ.diaIn x) (Γ.optInT z) := by
  obtain ⟨hT, hO, rfl⟩ := h
  obtain ⟨X, hX⟩ := hx
  exact collapses_diaIn_optInT hT hO Γ hX

end Ctx

/-! ## Collapsing terms and formulas -/

mutual
  def Func.collapse {σ : Signature} {k : ℕ} : {Γ₁ Γ₂ : Ctx} → Ctx.Collapses k Γ₁ Γ₂ →
      {n : ℕ} → Func σ Γ₁ n → Func σ Γ₂ n
    | _, _, _, _, .F f => .F f
    | _, _, h, _, .eval g t => .eval (Func.collapse h g) (Term.collapse h t)

  /-- ⭐Moving a term down a collapsed level. -/
  def Term.collapse {σ : Signature} {k : ℕ} : {Γ₁ Γ₂ : Ctx} → Ctx.Collapses k Γ₁ Γ₂ →
      {T : VarType} → {a : Ann T} → Term σ Γ₁ T a → Term σ Γ₂ T (a.collapse k)
    | _, _, h, _, _, .var v hv => .var (v.collapse k) (h v _ hv)
    | _, _, h, _, _, .func f => .func (Func.collapse h f)
    | _, _, _, _, _, .unit => .unit
    | _, _, h, _, _, .pair s t => .pair (Term.collapse h s) (Term.collapse h t)
    | _, _, h, _, _, .boxtm t => .boxtm (Term.collapse h.boxIn t)
    | _, _, h, _, _, .diatm x hx t =>
        .diatm (x.collapse k) (hx.imp fun _ hX => h x _ hX) (Term.collapse (h.diaIn x) t)
end

def Rel.collapse {σ : Signature} {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Ctx.Collapses k Γ₁ Γ₂) :
    {n : ℕ} → Rel σ Γ₁ n → Rel σ Γ₂ n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (Rel.collapse h ρ) (Term.collapse h t)

/-- ⭐Moving a formula down a collapsed level. -/
def WFF.collapse {σ : Signature} : {k : ℕ} → {Γ₁ Γ₂ : Ctx} → {d : ℕ} →
    Ctx.Collapses k Γ₁ Γ₂ → Γ₁.SlotsFrom d → WFF σ Γ₁ d → WFF σ Γ₂ d
  | _, _, _, _, h, _, .atom ρ => .atom (Rel.collapse h ρ)
  | _, _, _, _, h, _, .eq t s => .eq (Term.collapse h t) (Term.collapse h s)
  | _, _, _, _, _, _, .top => .top
  | _, _, _, _, _, _, .bot => .bot
  | _, _, _, _, h, hs, .and φ ψ => .and (WFF.collapse h hs φ) (WFF.collapse h hs ψ)
  | _, _, _, _, h, hs, .or φ ψ => .or (WFF.collapse h hs φ) (WFF.collapse h hs ψ)
  | _, _, _, _, h, hs, .imp φ ψ => .imp (WFF.collapse h hs φ) (WFF.collapse h hs ψ)
  | _, _, _, _, h, hs, .all T φ =>
      .all T (WFF.collapse (h.insert (hs.rootFresh le_rfl) T) (hs.insert T) φ)
  | _, _, _, _, h, hs, .ex T φ =>
      .ex T (WFF.collapse (h.insert (hs.rootFresh le_rfl) T) (hs.insert T) φ)
  | _, _, _, _, h, hs, .box φ => .box (WFF.collapse h.boxIn hs.boxIn φ)
  | k, _, _, _, h, hs, .dia x hx φ =>
      .dia (x.collapse k) (hx.imp fun _ hX => h x _ hX) (WFF.collapse (h.diaIn x) (hs.diaIn x) φ)
  | _, _, _, _, h, _, .here hT s t hO => .here hT (Term.collapse h s) (Term.collapse h t)
  | _, _, _, _, h, _, .back hB L s t => .back hB L (Term.collapse h s) (Term.collapse h t)
  | _, _, _, _, h, hs, .retS hB S t Φ =>
      .retS hB S (Term.collapse h t)
        (WFF.collapse (h.boxIn.insert (hs.boxIn.rootFresh le_rfl) _) (hs.boxIn.insert _) Φ)
  | k, _, _, _, h, hs, .retxS hB y hy S t Φ =>
      .retxS hB (y.collapse k) (hy.imp fun _ hY => h y _ hY) S (Term.collapse h t)
        (WFF.collapse ((h.diaIn y).insert ((hs.diaIn y).rootFresh le_rfl) _)
          ((hs.diaIn y).insert _) Φ)
  | _, _, _, _, h, hs, .link hV hF t Φ =>
      .link hV hF (Term.collapse h t)
        (WFF.collapse (h.boxIn.insert (hs.boxIn.rootFresh le_rfl) _) (hs.boxIn.insert _) Φ)
  | k, _, _, _, h, hs, .linkx hV hF y hy t Φ =>
      .linkx hV hF (y.collapse k) (hy.imp fun _ hY => h y _ hY) (Term.collapse h t)
        (WFF.collapse ((h.diaIn y).insert ((hs.diaIn y).rootFresh le_rfl) _)
          ((hs.diaIn y).insert _) Φ)
  | 0, _, _, _, h, hs, .optx hO .arrow y hy φ =>
      .optx hO .ident y (hy.imp fun _ hX => (h.wit y _ hX).1 rfl)
        (WFF.collapse (hy.elim fun _ hX => h.optIn_zero hO hX) (hs.optIn y) φ)
  | _, _, _, _, h, _, .up hU _ _ => absurd h.hT (by rw [ModalSys.noT_of_upOn hU]; decide)
  | k + 1, _, _, _, h, hs, .optx hO .arrow y hy φ =>
      .optx hO .arrow (y.collapse k) (hy.imp fun _ hX => (h.wit y _ hX).2 k rfl)
        (WFF.collapse (hy.elim fun _ hX => h.optIn_succ hX) (hs.optIn y) φ)
  | k, _, _, _, h, hs, .optx hO .ident y hy φ =>
      .optx hO .ident (y.collapse k) (hy.imp fun _ hX => h.witT hX)
        (WFF.collapse (hy.elim fun _ hX => h.optInT hX) (hs.optInT y) φ)


/-- ⭐Collapsing commutes with equality at every type — `eqRec` is structural, so each clause is the
    corresponding clause of `WFF.collapse`.  Needed where a `□`-equation is read at the world itself
    (`Proof.T_box`), which is the self branch of a necessary term's denotation. -/
theorem eqRec_collapse {σ : Signature} {k : ℕ} {d : ℕ} : {Γ₁ Γ₂ : Ctx} →
    (h : Ctx.Collapses k Γ₁ Γ₂) → (hs : Γ₁.SlotsFrom d) → (T : VarType) → {a : Ann T} →
    (t s : Term σ Γ₁ T a) →
    WFF.collapse h hs (eqRec T t s : WFF σ Γ₁ d) =
      eqRec T (Term.collapse h t) (Term.collapse h s)
  | _, _, h, hs, .Var, .var, t, s =>
      (congrArg (WFF.collapse h hs) (eqRec_Var t s)).trans (eqRec_Var _ _).symm
  | _, _, _, _, .VTypeOne, .one, .unit, .unit => rfl
  | _, _, h, hs, .VTypeProd A B, .prod _ _, .pair t₁ t₂, .pair s₁ s₂ => by
      change WFF.and (WFF.collapse h hs (eqRec A t₁ s₁)) (WFF.collapse h hs (eqRec B t₂ s₂)) = _
      rw [eqRec_collapse h hs A, eqRec_collapse h hs B]
      rfl
  | _, _, h, hs, .VTypeBox A, .box _, .boxtm t, .boxtm s => by
      change WFF.box (WFF.collapse h.boxIn hs.boxIn (eqRec A t s)) = _
      rw [eqRec_collapse h.boxIn hs.boxIn A]
      rfl
  | _, _, h, hs, .VTypeDia A, .dia x _, .diatm _ _ t, .diatm _ _ s => by
      change WFF.imp (WFF.dia _ _ (WFF.imp (WFF.collapse (h.diaIn x) (hs.diaIn x)
        (eqRec A t s)) .bot)) .bot = _
      rw [eqRec_collapse (h.diaIn x) (hs.diaIn x) A]
      rfl

/-! ## Collapsing commutes with weakening -/

mutual
  theorem Func.collapse_mono {σ : Signature} {k : ℕ} {Γ₁ Γ₂ Γ₁' Γ₂' : Ctx}
      (h : Ctx.Collapses k Γ₁ Γ₂) (h' : Ctx.Collapses k Γ₁' Γ₂') (l₁ : Γ₁.Le Γ₁')
      (l₂ : Γ₂.Le Γ₂') :
      {n : ℕ} → (f : Func σ Γ₁ n) →
      Func.collapse h' (Func.mono l₁ f) = Func.mono l₂ (Func.collapse h f)
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.collapse h' (Func.mono l₁ g)) (Term.collapse h' (Term.mono l₁ t)) = _
        rw [Func.collapse_mono h h' l₁ l₂ g, Term.collapse_mono h h' l₁ l₂ t]
        rfl
    termination_by structural _ f => f

  theorem Term.collapse_mono {σ : Signature} {k : ℕ} {Γ₁ Γ₂ Γ₁' Γ₂' : Ctx}
      (h : Ctx.Collapses k Γ₁ Γ₂) (h' : Ctx.Collapses k Γ₁' Γ₂') (l₁ : Γ₁.Le Γ₁')
      (l₂ : Γ₂.Le Γ₂') :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ₁ T a) →
      Term.collapse h' (Term.mono l₁ t) = Term.mono l₂ (Term.collapse h t)
    | _, _, .var _ _ => rfl
    | _, _, .func f => by
        change Term.func (Func.collapse h' (Func.mono l₁ f)) = _
        rw [Func.collapse_mono h h' l₁ l₂ f]
        rfl
    | _, _, .unit => rfl
    | _, _, .pair s t => by
        change Term.pair (Term.collapse h' (Term.mono l₁ s)) (Term.collapse h' (Term.mono l₁ t)) = _
        rw [Term.collapse_mono h h' l₁ l₂ s, Term.collapse_mono h h' l₁ l₂ t]
        rfl
    | _, _, .boxtm t => by
        change Term.boxtm (Term.collapse h'.boxIn (Term.mono l₁.boxIn t)) = _
        rw [Term.collapse_mono h.boxIn h'.boxIn l₁.boxIn l₂.boxIn t]
        rfl
    | _, _, .diatm x _ t => by
        change Term.diatm _ _ (Term.collapse (h'.diaIn x) (Term.mono (l₁.diaIn x) t)) = _
        rw [Term.collapse_mono (h.diaIn x) (h'.diaIn x) (l₁.diaIn x) (l₂.diaIn _) t]
        rfl
    termination_by structural _ _ t => t
end

end V12M
