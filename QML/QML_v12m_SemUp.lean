import QML.QML_v12m_SemSubst
import QML.QML_v12m_SemLemmas
import QML.QML_v12m_SatInst

/-!
# QML v12m — `⇑`'s view against soundness's invariants (docs §12.65, stage 2)

Soundness carries, along with an environment, that its context declares no projection last
(`Ctx.NoProjLast`) and that the environment respects its identity contents (`Env.OpenedT`).  Under
`⇑` the up view must have both, so they are carried for every home as well:

* `Ctx.HomesNPL`: every home above the context declares no projection last, level by level;
* `Model.StackOT`: every home environment on the stack respects its identity contents.

`⇑`'s view and environment inherit both from the home (`Ctx.noProjLast_upFrom`,
`Env.upEnvOf_openedT`), through `Env.upEnvOf_ref_upShift`: the up environment reads the home's
addresses one level out exactly as the home environment reads them.
-/

namespace V12M

variable [ModalSys]

/-! ## The up view against the home -/

namespace Ctx

/-- The up view reaches the home's types at its addresses one level out. -/
theorem upFrom_ref_upShift (Γ H : Ctx) : ∀ v : VarSymb, (Γ.upFrom H).ref v.upShift = H.ref v
  | .root r => upFrom_upShift Γ H (.root r)
  | .step v st => by
      by_cases hs : st.isStruct = true
      · cases st with
        | fst =>
            change (Γ.upFrom H).ref (.step v.upShift .fst) = _
            rw [ref_step_proj _ _ rfl, ref_step_proj _ _ rfl, upFrom_ref_upShift Γ H v]
        | snd =>
            change (Γ.upFrom H).ref (.step v.upShift .snd) = _
            rw [ref_step_proj _ _ rfl, ref_step_proj _ _ rfl, upFrom_ref_upShift Γ H v]
        | here =>
            change (Γ.upFrom H).ref (.step v.upShift .here) = _
            rw [ref_step_proj _ _ rfl, ref_step_proj _ _ rfl, upFrom_ref_upShift Γ H v]
        | _ => cases hs
      · change (Γ.upFrom H).ref (.step v.upShift st.upShift) = _
        rw [ref_step_nonproj _ _ (by rwa [Step.isStruct_upShift]), ref_step_nonproj _ _ hs]
        exact upFrom_upShift Γ H (.step v st)

/-- The up view declares no projection last where its home does not: its back entries end in an
    up step. -/
theorem noProjLast_upFrom {Γ H : Ctx} (hH : H.NoProjLast) : (Γ.upFrom H).NoProjLast := by
  intro v T hv
  rcases upFrom_cases hv with ⟨v', rfl, hv'⟩ | ⟨n, rfl, -⟩
  · cases v' with
    | root => rfl
    | step u st =>
        change st.upShift.isStruct = false
        rw [Step.isStruct_upShift]
        exact hH _ _ hv'
  · rfl

/-- ⭐**A home and every home above it declare no projection last**, level by level. -/
def HomeNPL : Ctx → Prop
  | ⟨ty, wit, wd, ac, none⟩ => NoProjLast ⟨ty, wit, wd, ac, none⟩
  | ⟨ty, wit, wd, ac, some H⟩ => NoProjLast ⟨ty, wit, wd, ac, some H⟩ ∧ HomeNPL H
termination_by structural H => H

/-- ⭐**Every home above `Γ` declares no projection last.** -/
def HomesNPL (Γ : Ctx) : Prop :=
  match Γ.home with
  | none => True
  | some H => H.HomeNPL

omit [ModalSys] in
theorem homeNPL_iff {Γ : Ctx} : Γ.HomeNPL ↔ Γ.NoProjLast ∧ Γ.HomesNPL := by
  rcases Γ with ⟨_, _, _, _, _ | _⟩
  · simp [HomeNPL, HomesNPL]
  · exact Iff.rfl

theorem HomesNPL.boxIn {Γ : Ctx} (hnp : Γ.NoProjLast) (h : Γ.HomesNPL) : Γ.boxIn.HomesNPL :=
  homeNPL_iff.mpr ⟨hnp, h⟩

theorem HomesNPL.diaIn {Γ : Ctx} (hnp : Γ.NoProjLast) (h : Γ.HomesNPL) (x : VarSymb) :
    (Γ.diaIn x).HomesNPL :=
  homeNPL_iff.mpr ⟨hnp, h⟩

/-- The up view's homes are its home's. -/
theorem HomesNPL.upFrom {Γ H : Ctx} (h : H.HomeNPL) : (Γ.upFrom H).HomesNPL :=
  (homeNPL_iff.mp h).2

end Ctx

/-- A home's data with the rest of the stack, as an environment of the home. -/
def Frame.HomeData.toEnv {σ : Signature} {F : Frame.{u, v} σ} {H : Ctx} {w : F.W}
    (d : F.HomeData H w) (s : F.Stack H.home d.w₀) : F.Env H d.w₀ where
  val := d.val
  wit := d.wit
  opened := d.opened
  up _ := s

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-- ⭐**A home level is genuine**: under B its back maps are the readings along the way home of
    an arrow from the home (`Frame.conv`), as `Env.boxPush` makes them.  The level cannot store
    the arrow (`Env` is `Type u`, arrows `Sort v`), so soundness carries this (docs §12.67). -/
def HomeGenuine {H : Ctx} {w : M.frame.W} (d : M.frame.HomeData H w) : Prop :=
  ∀ hB : ModalSys.B = true, ∃ a : M.frame.R d.w₀ w,
    (∀ {A : VarType} (n : M.frame.Dom (.VTypeBox A) w),
      d.back n = M.necEval n ⟨d.w₀, ⟨M.frame.conv hB a⟩⟩) ∧
    (∀ {X : VarType} (x : M.frame.Dom (.VTypeDia X) w),
      d.backPos x = posPart x ⟨d.w₀, ⟨M.frame.conv hB a⟩⟩)

/-- ⭐**Every home on a stack above `H` is sound**: its environment respects its identity
    contents, and the level is genuine. -/
def StackOTC : (H : Ctx) → {w : M.frame.W} → M.frame.StackC H w → Prop
  | ⟨_, _, _, _, none⟩, _, s =>
      Env.OpenedT ((Sigma.fst s).toEnv (Sigma.snd s)) ∧ HomeGenuine (Sigma.fst s)
  | ⟨_, _, _, _, some H⟩, _, s =>
      (Env.OpenedT ((Sigma.fst s).toEnv (Sigma.snd s)) ∧ HomeGenuine (Sigma.fst s)) ∧
        StackOTC H (Sigma.snd s)
termination_by structural H => H

/-- ⭐**Every home environment on a stack respects its identity contents.** -/
def StackOT : {o : Option Ctx} → {w : M.frame.W} → M.frame.Stack o w → Prop
  | none, _, _ => True
  | some H, _, s => StackOTC H s

theorem stackOT_push {H : Ctx} {w : M.frame.W} (d : M.frame.HomeData H w)
    (s : M.frame.Stack H.home d.w₀) :
    StackOT (Frame.Stack.push d s) ↔ (Env.OpenedT (d.toEnv s) ∧ HomeGenuine d) ∧ StackOT s := by
  rcases H with ⟨_, _, _, _, _ | _⟩
  · exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  · exact Iff.rfl

theorem stackOT_top {H : Ctx} {w : M.frame.W} (s : M.frame.Stack (some H) w) (h : StackOT s) :
    (Env.OpenedT (s.top.toEnv s.rest) ∧ HomeGenuine s.top) ∧ StackOT s.rest := by
  rcases H with ⟨_, _, _, _, _ | _⟩
  · exact ⟨h, trivial⟩
  · exact h

/-- Into a `□`, the environment pushed is the current one, so the stack stays respectful. -/
theorem Env.stackOT_boxPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hop : env.OpenedT)
    (w' : M.frame.Acc w) (hU : ModalSys.upOn = true) (h : StackOT (env.up hU)) :
    StackOT ((env.boxPush w').up hU) :=
  (stackOT_push _ _).mpr ⟨⟨hop, fun _ => ⟨w'.2.down, fun _ => rfl, fun _ => rfl⟩⟩, h⟩

/-- ⭐**The up environment reads the home's addresses one level out as the home does.** -/
theorem Env.upEnvOf_ref_upShift {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (d : M.frame.HomeData H w) (s : M.frame.Stack H.home d.w₀) :
    ∀ (v : VarSymb) {T : VarType} (h : (Γ.upFrom H).ref v.upShift = some T)
      (h' : H.ref v = some T),
      (env.upEnvOf d s).ref v.upShift h = Env.ref (M := M) (d.toEnv s) v h'
  | .root r, T, h, _ => Env.upVal_shift env d (.root r) T h
  | .step v st, T, h, h' => by
      by_cases hs : st.isStruct = true
      · cases st with
        | fst =>
            change (env.upEnvOf d s).ref (.step v.upShift .fst) h = _
            rw [Env.ref, Env.ref, dif_pos hs, dif_pos hs]
            split
            · rename_i U hU
              split
              · rename_i U' hU'
                have hUU : U' = U := by
                  rw [← Ctx.upFrom_ref_upShift Γ H v, hU] at hU'
                  exact (Option.some.inj hU').symm
                subst hUU
                rw [Env.upEnvOf_ref_upShift env d s v hU hU']
              · rename_i hU'
                exfalso
                rw [← Ctx.upFrom_ref_upShift Γ H v, hU] at hU'
                cases hU'
            · rename_i hU
              exfalso
              change (Γ.upFrom H).ref (.step v.upShift .fst) = some T at h
              rw [Ctx.ref_step_proj _ _ hs, hU] at h
              cases h
        | snd =>
            change (env.upEnvOf d s).ref (.step v.upShift .snd) h = _
            rw [Env.ref, Env.ref, dif_pos hs, dif_pos hs]
            split
            · rename_i U hU
              split
              · rename_i U' hU'
                have hUU : U' = U := by
                  rw [← Ctx.upFrom_ref_upShift Γ H v, hU] at hU'
                  exact (Option.some.inj hU').symm
                subst hUU
                rw [Env.upEnvOf_ref_upShift env d s v hU hU']
              · rename_i hU'
                exfalso
                rw [← Ctx.upFrom_ref_upShift Γ H v, hU] at hU'
                cases hU'
            · rename_i hU
              exfalso
              change (Γ.upFrom H).ref (.step v.upShift .snd) = some T at h
              rw [Ctx.ref_step_proj _ _ hs, hU] at h
              cases h
        | here =>
            change (env.upEnvOf d s).ref (.step v.upShift .here) h = _
            rw [Env.ref, Env.ref, dif_pos hs, dif_pos hs]
            split
            · rename_i U hU
              split
              · rename_i U' hU'
                have hUU : U' = U := by
                  rw [← Ctx.upFrom_ref_upShift Γ H v, hU] at hU'
                  exact (Option.some.inj hU').symm
                subst hUU
                rw [Env.upEnvOf_ref_upShift env d s v hU hU']
              · rename_i hU'
                exfalso
                rw [← Ctx.upFrom_ref_upShift Γ H v, hU] at hU'
                cases hU'
            · rename_i hU
              exfalso
              change (Γ.upFrom H).ref (.step v.upShift .here) = some T at h
              rw [Ctx.ref_step_proj _ _ hs, hU] at h
              cases h
        | _ => cases hs
      · change (env.upEnvOf d s).ref (.step v.upShift st.upShift) h = _
        rw [Env.ref, Env.ref, dif_neg (by rw [Step.isStruct_upShift]; exact hs), dif_neg hs]
        have h₀ : (Γ.upFrom H).ref (.step v.upShift st.upShift) = some T := h
        rw [Ctx.ref_step_nonproj _ _ (by rwa [Step.isStruct_upShift])] at h₀
        exact Env.upVal_shift env d (.step v st) T h₀

/-- ⭐**`⇑`'s environment respects its identity contents** where the home environment does: its
    identity contents are the home's, one level out (a back entry has none). -/
theorem Env.upEnvOf_openedT {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (d : M.frame.HomeData H w) (s : M.frame.Stack H.home d.w₀) (h : Env.OpenedT (d.toEnv s)) :
    Env.OpenedT (env.upEnvOf d s) := by
  intro z Z hz hv
  rcases Ctx.upFrom_cases hv with ⟨v', hve, hv'⟩ | ⟨n, he, -⟩
  · cases v' with
    | root => cases hve
    | step z' st =>
        have hzs : z = z'.upShift := (VarSymb.step.inj hve).1
        have hst : st = .at := by
          have := (VarSymb.step.inj hve).2
          cases st <;> first | rfl | cases this
        subst hzs hst
        have hzT : H.witT z' = some Z := by
          unfold Ctx.witT at hz ⊢
          rwa [Ctx.upFrom_ref_upShift] at hz
        obtain ⟨hd, he⟩ := h z' Z hzT hv'
        have hw : (env.upEnvOf d s).witT z'.upShift hz =
            Env.witT (M := M) (d.toEnv s) z' hzT := by
          unfold Env.witT
          rw [Env.upEnvOf_ref_upShift env d s z' _ (Ctx.witT_spec hzT).2.2]
        refine ⟨hw ▸ hd, ?_⟩
        change env.upVal d (VarSymb.step z' .at).upShift Z hv = _
        rw [Env.upVal_shift]
        refine he.trans ?_
        congr 1
        exact hw.symm
  · cases he

/-- An inclusion of homes as an inclusion of contexts. -/
theorem _root_.V12M.Ctx.HomeIncl.le {H H' : Ctx} (h : Ctx.HomeIncl H (some H')) : H.Le H' :=
  ⟨(Ctx.HomeIncl.some_iff.mp h).1, (Ctx.HomeIncl.some_iff.mp h).2.1,
    fun _ => (Ctx.HomeIncl.some_iff.mp h).2.2⟩

/-- Restricting a stack keeps its homes respectful. -/
theorem stackOTC_restrict : (H H' : Ctx) → (h : Ctx.HomeIncl H (some H')) → {w : M.frame.W} →
    (s : M.frame.StackC H' w) → StackOTC H' s → StackOTC H (Frame.StackC.restrict H H' h s)
  | ⟨_, _, _, _, none⟩, ⟨_, _, _, _, none⟩, h, _, _, hs =>
      ⟨Env.OpenedT.mono (h := h.le) (fun _ _ _ => rfl) hs.1, hs.2⟩
  | ⟨_, _, _, _, none⟩, ⟨_, _, _, _, some _⟩, h, _, _, hs =>
      ⟨Env.OpenedT.mono (h := h.le) (fun _ _ _ => rfl) hs.1.1, hs.1.2⟩
  | ⟨_, _, _, _, some _⟩, ⟨_, _, _, _, none⟩, h, _, _, _ =>
      (Ctx.HomeIncl.none_false _ h.2.2).elim
  | ⟨_, _, _, _, some H₀⟩, ⟨_, _, _, _, some H₁⟩, h, _, s, hs =>
      ⟨⟨Env.OpenedT.mono (h := h.le) (fun _ _ _ => rfl) hs.1.1, hs.1.2⟩,
        stackOTC_restrict H₀ H₁ h.2.2 (Sigma.snd s) hs.2⟩
termination_by structural H => H

theorem stackOT_restrict : {o o' : Option Ctx} →
    (h : match o with | none => True | some H => Ctx.HomeIncl H o') → {w : M.frame.W} →
    (s : M.frame.Stack o' w) → StackOT s → StackOT (Frame.Stack.restrict h s)
  | none, _, _, _, _, _ => trivial
  | some _, none, h, _, _, _ => (Ctx.HomeIncl.none_false _ h).elim
  | some H, some H', h, _, s, hs => stackOTC_restrict H H' h s hs

/-! ### Soundness's hypothesis on homes, along the environment operations -/

theorem Env.hup_boxPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (hop : env.OpenedT) (hup : ∀ hU : ModalSys.upOn = true, Γ.HomesNPL ∧ StackOT (env.up hU))
    (w' : M.frame.Acc w) :
    ∀ hU : ModalSys.upOn = true, Γ.boxIn.HomesNPL ∧ StackOT ((env.boxPush w').up hU) :=
  fun hU => ⟨Ctx.HomesNPL.boxIn hnp (hup hU).1, Env.stackOT_boxPush env hop w' hU (hup hU).2⟩

theorem Env.hup_diaPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (hop : env.OpenedT) (hup : ∀ hU : ModalSys.upOn = true, Γ.HomesNPL ∧ StackOT (env.up hU))
    (x : VarSymb) {X : VarType} (hr : Γ.ref x = some (.VTypeDia X))
    (w' : (M.posEval (env.ref x hr)).1) :
    ∀ hU : ModalSys.upOn = true, (Γ.diaIn x).HomesNPL ∧ StackOT ((env.diaPush x hr w').up hU) :=
  fun hU => ⟨Ctx.HomesNPL.diaIn hnp (hup hU).1 x, Env.stackOT_boxPush env hop w'.1 hU (hup hU).2⟩

theorem Env.hup_restrict {Γ Γ' : Ctx} (h : Γ.Le Γ') (hh : Γ.home = Γ'.home) {w : M.frame.W}
    (env : M.Env Γ' w) (hup : ∀ hU : ModalSys.upOn = true, Γ'.HomesNPL ∧ StackOT (env.up hU)) :
    ∀ hU : ModalSys.upOn = true, Γ.HomesNPL ∧ StackOT ((env.restrict h).up hU) :=
  fun hU => ⟨by unfold Ctx.HomesNPL; rw [hh]; exact (hup hU).1,
    stackOT_restrict (h.home hU) (env.up hU) (hup hU).2⟩

/-- ⭐**`⇑`'s view and environment have soundness's invariants**, from the home's. -/
theorem Env.upEnv_inv {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hU : ModalSys.upOn = true)
    (hh : Γ.home.isSome = true)
    (hup : ∀ hU : ModalSys.upOn = true, Γ.HomesNPL ∧ StackOT (env.up hU)) :
    Γ.up.NoProjLast ∧ (env.upEnv hU hh).OpenedT ∧
      ∀ hU' : ModalSys.upOn = true, Γ.up.HomesNPL ∧ StackOT ((env.upEnv hU hh).up hU') := by
  rcases Γ with ⟨ty, wit, wd, ac, _ | H⟩
  · cases hh
  obtain ⟨hNPL, hS⟩ := hup hU
  obtain ⟨hnpH, hhH⟩ := Ctx.homeNPL_iff.mp hNPL
  obtain ⟨⟨hot, -⟩, hrest⟩ := stackOT_top (env.up hU) hS
  exact ⟨Ctx.noProjLast_upFrom hnpH, Env.upEnvOf_openedT env _ _ hot, fun _ => ⟨hhH, hrest⟩⟩

end Model

end V12M
