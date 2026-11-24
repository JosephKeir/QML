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


namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-- ⭐**Every home on a stack above `H` is present and sound**: its environment respects its
    identity contents, and the level is genuine. -/
def StackOTC : (H : Ctx) → {w : M.frame.W} → M.frame.StackC H w → Prop
  | ⟨_, _, _, _, none⟩, _, s =>
      match s with
      | none => False
      | some P => Env.OpenedT (P.1.toEnv P.2) ∧ HomeGenuine P.1
  | ⟨_, _, _, _, some H⟩, _, s =>
      match s with
      | none => False
      | some P => (Env.OpenedT (P.1.toEnv P.2) ∧ HomeGenuine P.1) ∧ StackOTC H P.2
termination_by structural H => H

/-- ⭐**Every home environment on a stack is present and respects its identity contents.** -/
def StackOT : {o : Option Ctx} → {w : M.frame.W} → M.frame.Stack o w → Prop
  | none, _, _ => True
  | some H, _, s => StackOTC H s

theorem stackOT_push {H : Ctx} {w : M.frame.W} (d : M.frame.HomeData H w)
    (s : M.frame.Stack H.home d.w₀) :
    StackOT (Frame.Stack.push d s) ↔ (Env.OpenedT (d.toEnv s) ∧ HomeGenuine d) ∧ StackOT s := by
  rcases H with ⟨_, _, _, _, _ | _⟩
  · exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  · exact Iff.rfl

theorem stackOT_absent {H : Ctx} {w : M.frame.W} :
    ¬ StackOT (Frame.Stack.absent : M.frame.Stack (some H) w) := by
  rcases H with ⟨_, _, _, _, _ | _⟩ <;> exact id

/-- A sound stack's top is present, and sound. -/
theorem stackOT_top {H : Ctx} {w : M.frame.W} (s : M.frame.Stack (some H) w) (h : StackOT s) :
    ∃ d r, s = Frame.Stack.push d r ∧
      (Env.OpenedT (d.toEnv r) ∧ HomeGenuine d) ∧ StackOT r := by
  have key := Frame.Stack.eq_of_view s
  rcases hv : s.view with _ | ⟨d, r⟩
  · rw [hv] at key
    change s = Frame.Stack.absent at key
    subst key
    exact (stackOT_absent h).elim
  · rw [hv] at key
    change s = Frame.Stack.push d r at key
    subst key
    exact ⟨d, r, rfl, (stackOT_push d r).mp h⟩

/-- Into a `□`, the environment pushed is the current one, so the stack stays respectful. -/
theorem Env.stackOT_boxPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hop : env.OpenedT)
    (w' : M.frame.Acc w) (hU : ModalSys.upOn = true) (h : StackOT (env.up hU)) :
    StackOT ((env.boxPush w').up hU) :=
  (stackOT_push _ _).mpr ⟨⟨hop, fun _ => ⟨w'.2.down, fun _ => rfl, fun _ => rfl⟩⟩, h⟩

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

/-- Restricting a stack keeps its homes present and respectful. -/
theorem stackOTC_restrict : (H H' : Ctx) → (h : Ctx.HomeIncl H (some H')) → {w : M.frame.W} →
    (s : M.frame.StackC H' w) → StackOTC H' s → StackOTC H (Frame.StackC.restrict H H' h s)
  | ⟨_, _, _, _, none⟩, ⟨_, _, _, _, none⟩, h, _, some _, hs =>
      ⟨Env.OpenedT.mono (h := h.le) (fun _ _ _ => rfl) hs.1, hs.2⟩
  | ⟨_, _, _, _, none⟩, ⟨_, _, _, _, some _⟩, h, _, some _, hs =>
      ⟨Env.OpenedT.mono (h := h.le) (fun _ _ _ => rfl) hs.1.1, hs.1.2⟩
  | ⟨_, _, _, _, some _⟩, ⟨_, _, _, _, none⟩, h, _, _, _ =>
      (Ctx.HomeIncl.none_false _ h.2.2).elim
  | ⟨_, _, _, _, some H₀⟩, ⟨_, _, _, _, some H₁⟩, h, _, some P, hs =>
      ⟨⟨Env.OpenedT.mono (h := h.le) (fun _ _ _ => rfl) hs.1.1, hs.1.2⟩,
        stackOTC_restrict H₀ H₁ h.2.2 P.2 hs.2⟩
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

/-- ⭐**`⇑`'s view and environment have soundness's invariants**, from the home's: under them the
    home is present. -/
theorem Env.upView_inv {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hU : ModalSys.upOn = true)
    (hh : Γ.home.isSome = true)
    (hup : ∀ hU : ModalSys.upOn = true, Γ.HomesNPL ∧ StackOT (env.up hU)) :
    ∃ P, env.upView hU = some P ∧ Γ.up.NoProjLast ∧ P.2.OpenedT ∧
      ∀ hU' : ModalSys.upOn = true, Γ.up.HomesNPL ∧ StackOT (P.2.up hU') := by
  rcases Γ with ⟨ty, wit, wd, ac, _ | H⟩
  · cases hh
  obtain ⟨hNPL, hS⟩ := hup hU
  obtain ⟨hnpH, hhH⟩ := Ctx.homeNPL_iff.mp hNPL
  obtain ⟨d, r, e, ⟨hot, -⟩, hrest⟩ := stackOT_top (env.up hU) hS
  refine ⟨⟨d.w₀, env.upEnvOf d r⟩, ?_, Ctx.noProjLast_upFrom hnpH, Env.upEnvOf_openedT env _ _ hot,
    fun _ => ⟨hhH, hrest⟩⟩
  change env.upPair (env.up hU) = _
  rw [e, Env.upPair_push]

end Model

end V12M
