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

/-- Restricting a stack to the same homes changes nothing. -/
theorem Frame.StackC.restrict_self {σ : Signature} {F : Frame.{u, v} σ} :
    (H : Ctx) → (h : Ctx.HomeIncl H (some H)) → {w : F.W} → (s : F.StackC H w) →
      Frame.StackC.restrict H H h s = s
  | ⟨_, _, _, _, none, _⟩, _, _, s => by
      rcases s with _ | ⟨d, ⟨⟩⟩ <;> rfl
  | ⟨_, _, _, _, some H₀, _⟩, h, _, s => by
      rcases s with _ | ⟨d, s₀⟩
      · rfl
      · simp only [Frame.StackC.restrict, Frame.StackC.restrict_self H₀ h.2.2.2 s₀]
        rfl

theorem Frame.Stack.restrict_self {σ : Signature} {F : Frame.{u, v} σ} :
    (o : Option Ctx) → (h : match o with | none => True | some H => Ctx.HomeIncl H o) →
      {w : F.W} → (s : F.Stack o w) → Frame.Stack.restrict (o := o) (o' := o) h s = s
  | none, _, _, _ => rfl
  | some H, h, _, s => Frame.StackC.restrict_self H h s

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-- ⭐**Every home on a stack above `H` is present and sound**: its environment respects its
    identity contents, and the level is genuine. -/
def StackOTC : (H : Ctx) → {w : M.frame.W} → M.frame.StackC H w → Prop
  | ⟨_, _, _, _, none, _⟩, _, s =>
      match s with
      | none => False
      | some P => Env.OpenedT (P.1.toEnv P.2) ∧ HomeGenuine P.1
  | ⟨_, _, _, _, some H, _⟩, _, s =>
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
  rcases H with ⟨_, _, _, _, _ | _, _⟩
  · exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  · exact Iff.rfl

theorem stackOT_absent {H : Ctx} {w : M.frame.W} :
    ¬ StackOT (Frame.Stack.absent : M.frame.Stack (some H) w) := by
  rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> exact id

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
    (w' : M.frame.Acc w) {c : M.frame.Back w'} (hU : ModalSys.upOn = true)
    (h : StackOT (env.up hU)) : StackOT ((env.boxPush w' c).up hU) :=
  (stackOT_push _ _).mpr ⟨⟨hop, fun _ => ⟨w'.2.down, c hU, fun _ => rfl, fun _ => rfl⟩⟩, h⟩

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

/-- Restricting a stack keeps its homes present and respectful. -/
theorem stackOTC_restrict : (H H' : Ctx) → (h : Ctx.HomeIncl H (some H')) → {w : M.frame.W} →
    (s : M.frame.StackC H' w) → StackOTC H' s → StackOTC H (Frame.StackC.restrict H H' h s)
  | ⟨_, _, _, _, none, _⟩, ⟨_, _, _, _, none, _⟩, h, _, some _, hs =>
      ⟨Env.OpenedT.mono (h := h.le) (fun _ _ _ => rfl) hs.1, hs.2⟩
  | ⟨_, _, _, _, none, _⟩, ⟨_, _, _, _, some _, _⟩, h, _, some _, hs =>
      ⟨Env.OpenedT.mono (h := h.le) (fun _ _ _ => rfl) hs.1.1, hs.1.2⟩
  | ⟨_, _, _, _, some _, _⟩, ⟨_, _, _, _, none, _⟩, h, _, _, _ =>
      (Ctx.HomeIncl.none_false _ h.2.2.2).elim
  | ⟨_, _, _, _, some H₀, _⟩, ⟨_, _, _, _, some H₁, _⟩, h, _, some P, hs =>
      ⟨⟨Env.OpenedT.mono (h := h.le) (fun _ _ _ => rfl) hs.1.1, hs.1.2⟩,
        stackOTC_restrict H₀ H₁ h.2.2.2 P.2 hs.2⟩
termination_by structural H => H

theorem stackOT_restrict : {o o' : Option Ctx} →
    (h : match o with | none => True | some H => Ctx.HomeIncl H o') → {w : M.frame.W} →
    (s : M.frame.Stack o' w) → StackOT s → StackOT (Frame.Stack.restrict h s)
  | none, _, _, _, _, _ => trivial
  | some _, none, h, _, _, _ => (Ctx.HomeIncl.none_false _ h).elim
  | some H, some H', h, _, s, hs => stackOTC_restrict H H' h s hs

/-! ### Linked views (docs §12.70 19 (a), §12.75) -/

/-- ⭐**A linked view's items are its home's objects along an arrow in.**  Wherever the context is
    flagged (`Ctx.linked`, set by `boxIn` and `diaIn`) and its stack's top is present, some arrow
    `a` from the top's world here reads each item `u.box` as the home's `u` along `a`: the view is
    its home's push, as `Env.boxPush` makes it.  U2′ and (Loop) read it.  Only `□`-items for now;
    witnesses would join if a witness form of (Loop) needs them. -/
def Env.Linked {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hU : ModalSys.upOn = true) : Prop :=
  Γ.linked = true → ∀ (H : Ctx) (_ : Γ.home = some H) (d : M.frame.HomeData H w)
    (s : M.frame.Stack H.home d.w₀), HEq (env.up hU) (Frame.Stack.push d s) →
    ∃ a : M.frame.R d.w₀ w, ∀ (u : VarSymb) (A : VarType) (hu : H.ref u = some (.VTypeBox A))
      (hv : Γ (.step u .box) = some A),
      env (.step u .box) A hv = M.necEval (Env.ref (M := M) (d.toEnv s) u hu) ⟨w, ⟨a⟩⟩

/-- An unflagged context claims nothing. -/
theorem Env.linked_of_not {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (h : Γ.linked = false)
    (hU : ModalSys.upOn = true) : env.Linked hU := fun hl => by
  rw [h] at hl
  cases hl

/-- Nor does a context without a home. -/
theorem Env.linked_of_home_none {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (h : Γ.home = none) (hU : ModalSys.upOn = true) : env.Linked hU := fun _ H hH => by
  rw [h] at hH
  cases hH

/-- A push's top is the pushed level. -/
theorem Frame.Stack.push_heq_inj {σ : Signature} {F : Frame.{u, v} σ} {H H' : Ctx} {w : F.W}
    (hH : H = H') {d : F.HomeData H w} {s : F.Stack H.home d.w₀} {d' : F.HomeData H' w}
    {s' : F.Stack H'.home d'.w₀} (h : HEq (Frame.Stack.push d s) (Frame.Stack.push d' s')) :
    HEq d d' ∧ HEq s s' := by
  subst hH
  have h' := congrArg Frame.Stack.view (eq_of_heq h)
  rw [Frame.Stack.view_push, Frame.Stack.view_push] at h'
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj (Option.some.inj h')
  exact ⟨heq_of_eq h₁, h₂⟩

/-- The pushed level reads the pushing environment's objects. -/
theorem Env.ref_toEnv_boxHome {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (w' : M.frame.Acc w)
    (r : M.frame.R w'.1 w) (s : M.frame.Stack Γ.home w) {u : VarSymb} {T : VarType}
    (hu : Γ.ref u = some T) : Env.ref (M := M) ((env.boxHome w' r).toEnv s) u hu = env.ref u hu :=
  Env.ref_agree (h := Ctx.Le.refl Γ) (env := (env.boxHome w' r).toEnv s) (env' := env)
    (fun _ _ _ => rfl) u hu

/-- ⭐**Every push is linked**, along its own arrow out. -/
theorem Env.linked_boxPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (w' : M.frame.Acc w)
    (c : M.frame.Back w') (hU : ModalSys.upOn = true) : (env.boxPush w' c).Linked hU := by
  intro _ H hH d s hs
  obtain rfl : Γ = H := Option.some.inj hH
  obtain ⟨hd, hs'⟩ := Frame.Stack.push_heq_inj rfl hs
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hs'
  exact ⟨w'.2.down, fun u A hu hv => by rw [Env.ref_toEnv_boxHome]; rfl⟩

theorem Env.linked_diaPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (x : VarSymb)
    {X : VarType} (hx : Γ.ref x = some (.VTypeDia X)) (w' : (M.posEval (env.ref x hx)).1)
    (c : M.frame.Back w'.1) (hU : ModalSys.upOn = true) : (env.diaPush x hx w' c).Linked hU := by
  intro _ H hH d s hs
  obtain rfl : Γ = H := Option.some.inj hH
  obtain ⟨hd, hs'⟩ := Frame.Stack.push_heq_inj rfl hs
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hs'
  exact ⟨w'.1.2.down, fun u A hu hv => by rw [Env.ref_toEnv_boxHome]; rfl⟩

/-- ⭐**Linkage carries over** to an environment with the same flag, home and stack whose items
    are the old environment's (an insertion, a `◇⁰` view, a witness root, a restriction). -/
theorem Env.linked_transfer {Γ Γ' : Ctx} {w : M.frame.W} {env : M.Env Γ w} {env' : M.Env Γ' w}
    {hU : ModalSys.upOn = true} (hl : Γ'.linked = Γ.linked) (hh : Γ'.home = Γ.home)
    (hs : HEq (env'.up hU) (env.up hU))
    (hv : ∀ u A (h' : Γ' (.step u .box) = some A),
      ∃ h : Γ (.step u .box) = some A, env' (.step u .box) A h' = env (.step u .box) A h)
    (hL : env.Linked hU) : env'.Linked hU := by
  intro hl' H hH d s hds
  obtain ⟨a, ha⟩ := hL (hl ▸ hl') H (hh ▸ hH) d s (hs.symm.trans hds)
  refine ⟨a, fun u A hu h' => ?_⟩
  obtain ⟨h, he⟩ := hv u A h'
  rw [he, ha u A hu h]

/-! ### Soundness's hypothesis on homes, along the environment operations -/

theorem Env.hup_boxPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (hop : env.OpenedT)
    (hup : ∀ hU : ModalSys.upOn = true, Γ.HomesNPL ∧ StackOT (env.up hU) ∧ env.Linked hU)
    (w' : M.frame.Acc w) {c : M.frame.Back w'} :
    ∀ hU : ModalSys.upOn = true, Γ.boxIn.HomesNPL ∧ StackOT ((env.boxPush w' c).up hU) ∧
      (env.boxPush w' c).Linked hU :=
  fun hU => ⟨Ctx.HomesNPL.boxIn hnp (hup hU).1, Env.stackOT_boxPush env hop w' hU (hup hU).2.1,
    env.linked_boxPush w' c hU⟩

theorem Env.hup_diaPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (hop : env.OpenedT)
    (hup : ∀ hU : ModalSys.upOn = true, Γ.HomesNPL ∧ StackOT (env.up hU) ∧ env.Linked hU)
    (x : VarSymb) {X : VarType} (hr : Γ.ref x = some (.VTypeDia X))
    (w' : (M.posEval (env.ref x hr)).1) {c : M.frame.Back w'.1} :
    ∀ hU : ModalSys.upOn = true, (Γ.diaIn x).HomesNPL ∧
      StackOT ((env.diaPush x hr w' c).up hU) ∧ (env.diaPush x hr w' c).Linked hU :=
  fun hU => ⟨Ctx.HomesNPL.diaIn hnp (hup hU).1 x,
    Env.stackOT_boxPush env hop w'.1 hU (hup hU).2.1, env.linked_diaPush x hr w' c hU⟩

/-- Declaring a root keeps a view linked: its items are its home's objects as before. -/
theorem Env.Linked.extend {Γ : Ctx} {w : M.frame.W} {env : M.Env Γ w}
    {hU : ModalSys.upOn = true} (h : env.Linked hU) (r : Root) {T : VarType}
    (o : M.frame.Dom T w) : (env.extend r o).Linked hU := by
  intro hl H hH d s hs
  obtain ⟨a, ha⟩ := h hl H hH d s hs
  refine ⟨a, fun u A hu hv => ?_⟩
  have hne : VarSymb.step u .box ≠ .root r := fun he => by cases he
  rw [Env.extend_ne env r o hv hne (Ctx.insert_ne_some hv hne)]
  exact ha u A hu (Ctx.insert_ne_some hv hne)

theorem Env.hup_extend {Γ : Ctx} {w : M.frame.W} {env : M.Env Γ w}
    (hup : ∀ hU : ModalSys.upOn = true, Γ.HomesNPL ∧ StackOT (env.up hU) ∧ env.Linked hU)
    (r : Root) {T : VarType} (o : M.frame.Dom T w) :
    ∀ hU : ModalSys.upOn = true, (Γ.insert r T).HomesNPL ∧ StackOT ((env.extend r o).up hU) ∧
      (env.extend r o).Linked hU :=
  fun hU => ⟨(hup hU).1, (hup hU).2.1, (hup hU).2.2.extend r o⟩

/-- Restricting a stack to the same homes is the stack, heterogeneously. -/
theorem Frame.Stack.restrict_heq {σ : Signature} {F : Frame.{u, v} σ} {o o' : Option Ctx}
    (h : match o with | none => True | some H => Ctx.HomeIncl H o') (e : o = o') {w : F.W}
    (s : F.Stack o' w) : HEq (Frame.Stack.restrict h s) s := by
  subst e
  rw [Frame.Stack.restrict_self]

theorem Env.linked_restrict {Γ Γ' : Ctx} (h : Γ.Le Γ') (hh : Γ.home = Γ'.home)
    (hl : Γ.linked = Γ'.linked) {w : M.frame.W} (env : M.Env Γ' w) {hU : ModalSys.upOn = true}
    (hL : env.Linked hU) : (env.restrict h).Linked hU :=
  Env.linked_transfer hl hh (Frame.Stack.restrict_heq _ hh _) (fun _ _ h' => ⟨h _ _ h', rfl⟩) hL

theorem Env.linked_extend {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (r : Root) {T : VarType}
    (o : M.frame.Dom T w) {hU : ModalSys.upOn = true} (hL : env.Linked hU) :
    (env.extend r o).Linked hU := by
  refine Env.linked_transfer (env := env) rfl rfl HEq.rfl (fun u A h' => ?_) hL
  have hne : VarSymb.step u .box ≠ .root r := fun he => by cases he
  exact ⟨Ctx.insert_ne_some h' hne, by simp only [Env.extend, dif_neg hne]⟩

theorem Env.linked_optPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) {y : VarSymb}
    {X : VarType} (hy : Γ.wit y = some X) (hd : (env.wit y X hy).Dom)
    {hU : ModalSys.upOn = true} (hL : env.Linked hU) : (env.optPush y hy hd).Linked hU := by
  refine Env.linked_transfer (env := env) rfl rfl HEq.rfl (fun u A h' => ?_) hL
  have hne : VarSymb.step u .box ≠ .step y .dia := fun he => by cases he
  exact ⟨by rwa [Ctx.optIn_ne hne] at h', dif_neg hne⟩

theorem Env.linked_optPushT {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) {y : VarSymb}
    {X : VarType} (hy : Γ.witT y = some X) (hd : (env.witT y hy).Dom)
    {hU : ModalSys.upOn = true} (hL : env.Linked hU) : (env.optPushT y hy hd).Linked hU := by
  refine Env.linked_transfer (env := env) rfl rfl HEq.rfl (fun u A h' => ?_) hL
  have hne : VarSymb.step u .box ≠ .step y .at := fun he => by cases he
  exact ⟨by rwa [Ctx.optInT_ne hne] at h', dif_neg hne⟩

theorem Env.hup_restrict {Γ Γ' : Ctx} (h : Γ.Le Γ') (hh : Γ.home = Γ'.home)
    (hl : Γ.linked = Γ'.linked) {w : M.frame.W} (env : M.Env Γ' w)
    (hup : ∀ hU : ModalSys.upOn = true, Γ'.HomesNPL ∧ StackOT (env.up hU) ∧ env.Linked hU) :
    ∀ hU : ModalSys.upOn = true, Γ.HomesNPL ∧ StackOT ((env.restrict h).up hU) ∧
      (env.restrict h).Linked hU :=
  fun hU => ⟨by unfold Ctx.HomesNPL; rw [hh]; exact (hup hU).1,
    stackOT_restrict (h.home hU).incl (env.up hU) (hup hU).2.1,
    Env.linked_transfer hl hh (Frame.Stack.restrict_heq _ hh _)
      (fun _ _ h' => ⟨h _ _ h', rfl⟩) (hup hU).2.2⟩

/-- ⭐**`⇑`'s view and environment have soundness's invariants**, from the home's: under them the
    home is present. -/
theorem Env.upView_inv {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hU : ModalSys.upOn = true)
    (hh : Γ.home.isSome = true)
    (hup : ∀ hU : ModalSys.upOn = true, Γ.HomesNPL ∧ StackOT (env.up hU) ∧ env.Linked hU) :
    ∃ P, env.upView hU = some P ∧ Γ.up.NoProjLast ∧ P.2.OpenedT ∧
      ∀ hU' : ModalSys.upOn = true, Γ.up.HomesNPL ∧ StackOT (P.2.up hU') ∧ P.2.Linked hU' := by
  rcases Γ with ⟨ty, wit, wd, ac, _ | H⟩
  · cases hh
  obtain ⟨hNPL, hS, -⟩ := hup hU
  obtain ⟨hnpH, hhH⟩ := Ctx.homeNPL_iff.mp hNPL
  obtain ⟨d, r, e, ⟨hot, -⟩, hrest⟩ := stackOT_top (env.up hU) hS
  refine ⟨⟨d.w₀, env.upEnvOf d r⟩, ?_, Ctx.noProjLast_upFrom hnpH, Env.upEnvOf_openedT env _ _ hot,
    fun hU' => ⟨hhH, hrest, Env.linked_of_not _ rfl hU'⟩⟩
  change env.upPair (env.up hU) = _
  rw [e, Env.upPair_push]

/-! ## Home is home (U2, docs §12.66, §12.67 3e) -/

theorem stackGenC_of_stackOTC : (H : Ctx) → {w : M.frame.W} → (s : M.frame.StackC H w) →
    StackOTC H s → StackGenC H s
  | ⟨_, _, _, _, none, _⟩, _, none, h => h.elim
  | ⟨_, _, _, _, none, _⟩, _, some _, h => h.2
  | ⟨_, _, _, _, some _, _⟩, _, none, h => h.elim
  | ⟨_, _, _, _, some H₀, _⟩, _, some P, h => ⟨h.1.2, stackGenC_of_stackOTC H₀ P.2 h.2⟩
termination_by structural H => H

/-- A sound stack is genuine. -/
theorem stackGen_of_stackOT : {o : Option Ctx} → {w : M.frame.W} → (s : M.frame.Stack o w) →
    StackOT s → StackGen s
  | none, _, _, _ => trivial
  | some H, _, s, h => stackGenC_of_stackOTC H s h

/-- The home `□` pushes, with the stack below, is the environment it was pushed from. -/
theorem Env.boxHome_toEnv {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (w' : M.frame.Acc w)
    (r : M.frame.R w'.1 w) (hU : ModalSys.upOn = true) :
    (env.boxHome w' r).toEnv (env.up hU) = env :=
  Env.ext' (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)

/-- A level substituted by a renaming of every address and witness to itself is the level. -/
theorem substData_ren {G : Ctx} {w : M.frame.W} (θ : Subst σ G) (hty : ∀ v, θ.ty v = .ren v)
    (hwit : ∀ y, θ.wit y = .ren y) (hθ : Subst.Ok G θ) (hnp : G.NoProjLast)
    (d : M.frame.HomeData G w) (s : M.frame.Stack G.home d.w₀) : substData θ hθ hnp d s = d := by
  obtain ⟨w₀, val, wit, op, b, p⟩ := d
  unfold substData
  refine Frame.HomeData.mk_congr (funext fun v => funext fun T => funext fun hv => ?_)
    (funext fun y => funext fun X => funext fun hy => ?_)
  · unfold substVal
    have hr : G.ref v = some T := (Ctx.ref_nonproj G (hnp v T hv)).trans hv
    rw [entryVal_congr _ (hty v) _ hr]
    exact Env.ref_of_nonproj _ (hnp v T hv) hr hv
  · unfold substWitF
    split
    · rename_i hv
      have hr : G.ref (.step y .dia) = some X := (Ctx.ref_nonproj G rfl).trans hv
      rw [entryVal_congr _ (hty _) _ hr]
      change Part.some (Env.ref (M := M) (Frame.HomeData.toEnv ⟨w₀, val, wit, op, b, p⟩ s) _ hr) = _
      rw [Env.ref_of_nonproj _ rfl hr hv]
      obtain ⟨hd, he⟩ := op y X hy hv
      change Part.some (val _ X hv) = wit y X hy
      rw [he]
      exact Part.some_get hd
    · rw [substWit_of _ (show (θ.wit y).OkW X by rw [hwit]; exact hy),
        witVal_congr _ (hwit y) _ hy]
      rfl

theorem SubstStack.id_some {σ : Signature} (G : Ctx) :
    SubstStack.id σ (some G) =
      SubstStack.push (some (SubstLevel.id σ G)) (SubstStack.id σ G.home) := by
  rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

/-- ⭐**The identity's homes leave a stack as it is**, where the homes declare no projection
    last. -/
theorem substStackC_id : (G : Ctx) → G.HomeNPL → {w : M.frame.W} →
    (s : M.frame.Stack (some G) w) → substStackC G (SubstStack.id σ (some G)) s = s
  | ⟨ty, wit, wd, ac, none, lk⟩, h, _, s => by
      have key := Frame.Stack.eq_of_view s
      rcases hv : s.view with _ | ⟨d, r⟩
      · rw [hv] at key
        change s = Frame.Stack.absent at key
        rw [key]
        exact substStackC_absentR _ _
      · rw [hv] at key
        change s = Frame.Stack.push d r at key
        rw [key, SubstStack.id_some,
          substStackC_push _ _ _ d r ⟨⟨Subst.ok_idRen.ty, Subst.ok_idRen.wit⟩, h⟩]
        exact Frame.Stack.push_congr
          (substData_ren _ (fun _ => rfl) (fun _ => rfl) _ _ d r) HEq.rfl
  | ⟨ty, wit, wd, ac, some G₀, lk⟩, h, _, s => by
      have key := Frame.Stack.eq_of_view s
      rcases hv : s.view with _ | ⟨d, r⟩
      · rw [hv] at key
        change s = Frame.Stack.absent at key
        rw [key]
        exact substStackC_absentR _ _
      · rw [hv] at key
        change s = Frame.Stack.push d r at key
        rw [key, SubstStack.id_some,
          substStackC_push _ _ _ d r ⟨⟨Subst.ok_idRen.ty, Subst.ok_idRen.wit⟩, h.1⟩]
        exact Frame.Stack.push_congr
          (substData_ren _ (fun _ => rfl) (fun _ => rfl) _ _ d r)
          (heq_of_eq (substStackC_id G₀ h.2 r))
termination_by structural G => G

theorem substStack_id : (o : Option Ctx) →
    (match o with | none => True | some G => G.HomeNPL) → {w : M.frame.W} →
    (s : M.frame.Stack o w) → substStack o (SubstStack.id σ o) s = s
  | none, _, _, _ => rfl
  | some G, h, _, s => substStackC_id G h s

/-- ⭐**U2's shift, semantically**: the environment `homeShift` induces, from `⇑`'s environment
    of a home, is the home's environment. -/
theorem substEnv_homeShift {Γ : Ctx} {w₁ : M.frame.W} (env' : M.Env Γ.boxIn w₁)
    (d : M.frame.HomeData Γ w₁) (s : M.frame.Stack Γ.home d.w₀) (hnp : Γ.NoProjLast)
    (hnpH : Γ.HomesNPL) :
    substEnv (Subst.homeShift Γ) Subst.ok_homeShift hnp (env'.upEnvOf d s) = d.toEnv s := by
  refine Env.ext_val (fun v T hv => ?_) (fun y X hy hn => ?_) (fun _ => substStack_id Γ.home hnpH s)
  · have hlp := hnp v T hv
    have hr : Γ.ref v = some T := (Ctx.ref_nonproj Γ hlp).trans hv
    rw [substEnv_val]
    exact (Env.upEnvOf_ref_upShift env' d s v _ hr).trans (Env.ref_of_nonproj _ hlp hr hv)
  · rw [substEnv_wit_substWit _ _ _ _ hy hn, substWit_of _ (show ((Subst.homeShift (σ := σ) Γ).wit
      y).OkW X from (Subst.ShiftFits.upFrom Γ.boxIn Γ).wit y X hy)]
    exact Env.upWit_shift env' d y X (by rw [Ctx.upFrom_wit_upShift]; exact hy)

/-- ⭐**Home is home** (U2), semantically: `⇑φ°` holds at every successor exactly when `φ` holds
    here. -/
theorem sat_up_home {Γ : Ctx} [Γ.NoSlots] [sΓ : Γ.HomeSlotsI 0] [fΓ : Γ.UpFreshI]
    (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
    {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (hup : Γ.HomesNPL ∧ StackOT (env.up hU)) (w' : M.frame.Acc w) {c : M.frame.Back w'}
    (φ : WFF σ Γ 0) :
    M.sat (env.boxPush w' c) (.up hU rfl (WFF.subst VarSymb.upShift (Subst.homeShift Γ)
      Subst.ok_homeShift Subst.coh_homeShift Ctx.NoSlots.slots (Ctx.slotsFrom_boxIn_up hU) φ)) ↔
      M.sat env φ := by
  rw [sat_up]
  change M.satUpOf ((env.boxPush w' c).upPair
    (Frame.Stack.push (env.boxHome w' (c hU)) (env.up hU))) _ ↔ _
  rw [Env.upPair_push, satUpOf_some]
  refine (sat_substG
    (_sΔ := ⟨fun _ => Ctx.HomeSlots.up (Ctx.HomeSlots.boxIn Ctx.NoSlots.slots (sΓ.slots hU))⟩)
    (_fΔ := ⟨fun _ _ => ((fΓ.fresh hU hF).boxIn hF).up⟩) (Subst.homeShift Γ) Subst.ok_homeShift
    Subst.coh_homeShift Ctx.NoSlots.slots (Ctx.slotsFrom_boxIn_up hU) hnp _ φ
    (fun hT' _ => absurd hT' (by rw [hT]; decide)) (fun _ => ⟨hT, hF⟩)
    (fun _ => stackGen_of_stackOT _ hup.2) (fun _ => hup.1)
    (fun _ => ⟨Ctx.noProjLast_upFrom hnp,
      Ctx.HomesNPL.upFrom (Ctx.homeNPL_iff.mpr ⟨hnp, hup.1⟩)⟩)).trans ?_
  rw [substEnv_homeShift _ _ _ hnp hup.1, Env.boxHome_toEnv]

end Model

end V12M
