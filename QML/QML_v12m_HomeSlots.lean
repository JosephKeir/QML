import QML.QML_v12m_Symbols

/-!
# QML v12m — the homes of a context: slots (docs §12.67)

`Ctx.homeD` (the home a context's up view is entered from), and `Ctx.HomeSlots`: no home has a
slot from `d`, so `⇑`'s view has none either (`Ctx.SlotsFrom.up`).  Upstream of `Presented`, whose
up views need it.
-/

namespace V12M

variable [ModalSys]

namespace Ctx

/-- The home a context's up view is entered from (the empty context where it has none). -/
abbrev homeD (Γ : Ctx) : Ctx := Γ.home.getD Ctx.empty

end Ctx

/-! ## Slots at the homes -/

namespace Ctx

omit [ModalSys] in
/-- ⭐**No slot from `d` at any home** (docs §12.67, 3c): a home's slots are bound outside, so
    `⇑`'s view has none from `d` either (`SlotsFrom.up`).  What `WFF.subst` carries alongside
    `SlotsFrom` while `⇑` is in force. -/
def HomeSlots : Ctx → ℕ → Prop
  | ⟨_, _, _, _, none, _⟩, _ => True
  | ⟨_, _, _, _, some H, _⟩, d => H.SlotsFrom d ∧ HomeSlots H d
termination_by structural Γ => Γ

omit [ModalSys] in
theorem HomeSlots.of_home {Γ H : Ctx} {d : ℕ} (h : Γ.HomeSlots d) (hH : Γ.home = some H) :
    H.SlotsFrom d ∧ H.HomeSlots d := by
  rcases Γ with ⟨_, _, _, _, _ | H', _⟩
  · cases hH
  · cases hH
    exact h

omit [ModalSys] in
theorem HomeSlots.mk {Γ : Ctx} {d : ℕ}
    (h : ∀ H, Γ.home = some H → H.SlotsFrom d ∧ H.HomeSlots d) : Γ.HomeSlots d := by
  rcases Γ with ⟨_, _, _, _, _ | H', _⟩
  · trivial
  · exact h H' rfl

omit [ModalSys] in
theorem SlotsFrom.mono' {Γ : Ctx} {d e : ℕ} (h : Γ.SlotsFrom d) (hde : d ≤ e) :
    Γ.SlotsFrom e :=
  ⟨fun v n hv hn => h v n hv (le_trans hde hn), fun y n hy hn => h.wit y n hy (le_trans hde hn)⟩

omit [ModalSys] in
theorem HomeSlots.mono : ∀ (Γ : Ctx) {d e : ℕ}, Γ.HomeSlots d → d ≤ e → Γ.HomeSlots e
  | ⟨_, _, _, _, none, _⟩, _, _, _, _ => trivial
  | ⟨_, _, _, _, some H, _⟩, _, _, h, hde => ⟨h.1.mono' hde, HomeSlots.mono H h.2 hde⟩

theorem HomeSlots.boxIn {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) (h : Γ.HomeSlots d) :
    Γ.boxIn.HomeSlots d :=
  HomeSlots.mk fun H hH => by cases hH; exact ⟨hs, h⟩

theorem HomeSlots.diaIn {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) (h : Γ.HomeSlots d)
    (x : VarSymb) : (Γ.diaIn x).HomeSlots d :=
  HomeSlots.mk fun H hH => by cases hH; exact ⟨hs, h⟩

omit [ModalSys] in
theorem HomeSlots.insert {Γ : Ctx} {d : ℕ} (h : Γ.HomeSlots d) (r : Root) (T : VarType) :
    (Γ.insert r T).HomeSlots (d + 1) :=
  HomeSlots.mk fun _ hH => by
    obtain ⟨h₁, h₂⟩ := h.of_home hH
    exact ⟨h₁.mono' (by omega), HomeSlots.mono _ h₂ (by omega)⟩

omit [ModalSys] in
theorem HomeSlots.optIn {Γ : Ctx} {d : ℕ} (h : Γ.HomeSlots d) (y : VarSymb) :
    (Γ.optIn y).HomeSlots d :=
  HomeSlots.mk fun _ hH => h.of_home hH

theorem HomeSlots.optInT {Γ : Ctx} {d : ℕ} (h : Γ.HomeSlots d) (y : VarSymb) :
    (Γ.optInT y).HomeSlots d :=
  HomeSlots.mk fun _ hH => h.of_home hH

/-- `⇑`'s view: the homes above the home. -/
theorem HomeSlots.up {Γ : Ctx} {d : ℕ} (h : Γ.HomeSlots d) : Γ.up.HomeSlots d := by
  refine HomeSlots.mk fun H hH => ?_
  cases hG : Γ.home with
  | none =>
      change (Γ.home.getD Ctx.empty).home = some H at hH
      rw [hG] at hH
      cases hH
  | some G =>
      change (Γ.home.getD Ctx.empty).home = some H at hH
      rw [hG] at hH
      exact (h.of_home hG).2.of_home hH

omit [ModalSys] in
theorem rt_upShift : ∀ v : VarSymb, v.upShift.rt = v.rt
  | .root _ => rfl
  | .step v _ => rt_upShift v

/-- ⭐**`⇑`'s view has no slot from `d`** where the context and its home have none. -/
theorem SlotsFrom.up {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) (h : Γ.HomeSlots d) :
    Γ.up.SlotsFrom d := by
  have hG : Γ.homeD.SlotsFrom d := by
    cases hG : Γ.home with
    | none =>
        change (Γ.home.getD Ctx.empty).SlotsFrom d
        rw [hG]
        exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    | some G =>
        change (Γ.home.getD Ctx.empty).SlotsFrom d
        rw [hG]
        exact (h.of_home hG).1
  refine ⟨fun v n hv hn => ?_, fun y n hy hn => ?_⟩
  · cases he : Γ.up v with
    | none => rfl
    | some T =>
        exfalso
        rcases upFrom_cases he with ⟨v', rfl, hv'⟩ | ⟨m, rfl, hm⟩
        · rw [rt_upShift] at hv
          rw [hG v' n hv hn] at hv'
          cases hv'
        · have := (backTy_ref hm).2
          rw [ref_none_of_rt (fun w hw => hs w n hw hn) m hv] at this
          cases this
  · cases he : Γ.up.wit y with
    | none => rfl
    | some X =>
        exfalso
        change (Γ.upFrom Γ.homeD).wit y = some X at he
        rw [upFrom_wit] at he
        cases hb : y.backOf with
        | some x =>
            rw [hb] at he
            rw [VarSymb.eq_of_backOf hb] at hy
            have := (backWit_ref he).2
            rw [ref_none_of_rt (fun w hw => hs w n hw hn) x hy] at this
            cases this
        | none =>
            rw [hb] at he
            cases hu : y.upUnshift with
            | none => rw [hu] at he; cases he
            | some y₀ =>
                rw [hu, Option.bind_some] at he
                rw [VarSymb.eq_upShift_of_upUnshift hu, rt_upShift] at hy
                rw [hG.wit y₀ n hy hn] at he
                cases he

end Ctx


/-! ## Up views of presentations -/

namespace Ctx

theorem optInK_home {Γ : Ctx} (k : WitKind) (y : VarSymb) : (Γ.optInK k y).home = Γ.home := by
  cases k <;> rfl

/-- `⇑`'s view declares no name its home and its context leave free: its roots are the home's,
    and its back entries hang off the context's addresses. -/
theorem RootFresh.upFrom {Γ H : Ctx} {r : Root} (hΓ : Γ.RootFresh r) (hH : H.RootFresh r) :
    (Γ.upFrom H).RootFresh r := by
  refine ⟨fun v hv => ?_, fun y hy => ?_⟩
  · cases he : Γ.upFrom H v with
    | none => rfl
    | some T =>
        exfalso
        rcases upFrom_cases he with ⟨v', rfl, hv'⟩ | ⟨m, rfl, hm⟩
        · rw [rt_upShift] at hv
          rw [hH.ty v' hv] at hv'
          cases hv'
        · have := (backTy_ref hm).2
          rw [ref_none_of_rt (fun w hw => hΓ.ty w hw) m hv] at this
          cases this
  · cases he : (Γ.upFrom H).wit y with
    | none => rfl
    | some X =>
        exfalso
        rw [upFrom_wit] at he
        cases hb : y.backOf with
        | some x =>
            rw [hb] at he
            rw [VarSymb.eq_of_backOf hb] at hy
            have := (backWit_ref he).2
            rw [ref_none_of_rt (fun w hw => hΓ.ty w hw) x hy] at this
            cases this
        | none =>
            rw [hb] at he
            cases hu : y.upUnshift with
            | none => rw [hu] at he; cases he
            | some y₀ =>
                rw [hu, Option.bind_some] at he
                rw [VarSymb.eq_upShift_of_upUnshift hu, rt_upShift] at hy
                rw [hH.wit y₀ hy] at he
                cases he

/-- Without B's back witnesses, `⇑`'s view has the home's witnesses only. -/
theorem upFrom_wit_none {Γ H : Ctx} (hBO : ¬ (ModalSys.B = true ∧ ModalSys.Opt = true))
    (hH : ∀ y, H.wit y = none) (y : VarSymb) : (Γ.upFrom H).wit y = none := by
  rw [upFrom_wit]
  cases hb : y.backOf with
  | some x => exact if_neg hBO
  | none =>
      cases hu : y.upUnshift with
      | none => rfl
      | some y₀ => exact hH y₀

end Ctx


/-! ## Properties at every home -/

namespace Ctx

omit [ModalSys] in
/-- ⭐**A property at every home above a context** (docs §12.67, `CtxExpr.up`).  An up view reads its
    home's declarations, so a property proved of presentations constructor by constructor is
    proved of every home as well. -/
def OnHomes (P : Ctx → Prop) : Ctx → Prop
  | ⟨_, _, _, _, none, _⟩ => True
  | ⟨_, _, _, _, some H, _⟩ => P H ∧ OnHomes P H
termination_by structural Γ => Γ

omit [ModalSys] in
theorem onHomes_iff {P : Ctx → Prop} {Γ : Ctx} :
    OnHomes P Γ ↔ match Γ.home with
      | none => True
      | some H => P H ∧ OnHomes P H := by
  rcases Γ with ⟨_, _, _, _, _ | _, _⟩ <;> exact Iff.rfl

omit [ModalSys] in
theorem OnHomes.of_home_eq {P : Ctx → Prop} {Γ Γ' : Ctx} (hh : Γ'.home = Γ.home)
    (h : OnHomes P Γ) : OnHomes P Γ' := by
  rw [onHomes_iff, hh]
  exact onHomes_iff.mp h

omit [ModalSys] in
theorem OnHomes.empty (P : Ctx → Prop) : OnHomes P Ctx.empty := trivial

theorem OnHomes.boxIn {P : Ctx → Prop} {Γ : Ctx} (hP : P Γ) (h : OnHomes P Γ) :
    OnHomes P Γ.boxIn :=
  onHomes_iff.mpr ⟨hP, h⟩

theorem OnHomes.diaIn {P : Ctx → Prop} {Γ : Ctx} (hP : P Γ) (h : OnHomes P Γ) (x : VarSymb) :
    OnHomes P (Γ.diaIn x) :=
  onHomes_iff.mpr ⟨hP, h⟩

omit [ModalSys] in
/-- The home itself has the property (the empty context where there is none). -/
theorem OnHomes.homeD {P : Ctx → Prop} {Γ : Ctx} (h : OnHomes P Γ) (h₀ : P Ctx.empty) :
    P Γ.homeD := by
  rcases Γ with ⟨_, _, _, _, _ | _, _⟩
  · exact h₀
  · exact h.1

/-- `⇑`'s view: the homes above the home. -/
theorem OnHomes.up {P : Ctx → Prop} {Γ : Ctx} (h : OnHomes P Γ) : OnHomes P Γ.up := by
  rcases Γ with ⟨_, _, _, _, _ | H, _⟩
  · trivial
  · exact OnHomes.of_home_eq (Γ := H) rfl h.2

end Ctx

end V12M
