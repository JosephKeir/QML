import QML.QML_v13_SatFits
import QML.QML_v13_SatMove

/-!
# QML v13 — the substitution lemma

A substitution `θ` into a target environment `η` induces a source environment (`Subst.env`): the
same worlds, and each root's object the value of its entry in `η` (`SubE.val`).  Then:

* ⭐`Subst.env_get`: the induced environment computes every typed address as its entry's value
  (items and contents by modal β: `u.box d` of `boxtm t` is the moved `t`'s value, `u.dia d` of
  `diatm y t` is the moved `t`'s value where the moved `y`'s content is present);
* ⭐`Term.interp_subst`: a substituted term's value is the term's value in the induced environment;
* ⭐`sat_subst`: a substituted formula holds in `η` iff the formula holds in the induced one.

All in a model proper (`Model.Full`).
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

noncomputable section

/-! ## Values of entries -/

/-- ⭐**The object an entry stands for** in a target environment: an address's object, a term's
    value, a witness's content read through a body where the witness is present; none for an
    absent value. -/
def SubE.val (η : Env M) : SubE σ → Option M.frame.Obj
  | .ren w => η.get w
  | .tm _ _ t => Term.interp η t
  | .body z _ _ b => if (η.get z).isSome then Term.interp η b else none
  | .absent => none
  | .hide => none

/-- ⭐**The source environment a substitution induces**: the target's worlds, and each root's
    object its entry's value. -/
def Subst.env (θ : Subst σ) (η : Env M) : Env M := ⟨η.world, fun r => SubE.val η (θ.root r)⟩

theorem Subst.at_step (θ : Subst σ) (u : VarSymb) (s : Step) :
    θ.at (.step u s) = (θ.at u).proj s := rfl

/-! ## The modal formers' values -/

theorem Model.boxVal_some {A : VarType} {w : M.frame.W} {I : M.frame.W → Option M.frame.Obj}
    {o : M.frame.Obj} (h : M.boxVal A w I = some o) :
    ∃ n : M.frame.Nec A w, o = ⟨w, .VTypeBox A, n⟩ ∧
      ∀ v (hv : M.frame.R w v), I v = some ⟨v, A, M.necEval n v hv⟩ := by
  unfold Model.boxVal at h
  split_ifs at h with hc
  cases h
  exact ⟨hc.choose, rfl, hc.choose_spec⟩

theorem Model.diaVal_some {A : VarType} {w : M.frame.W} {E : M.frame.W → Prop}
    {I : M.frame.W → Option M.frame.Obj} {o : M.frame.Obj} (h : M.diaVal A w E I = some o) :
    ∃ q : M.frame.Pos A w, o = ⟨w, .VTypeDia A, q⟩ ∧
      (∀ v, M.posExt q v ↔ M.frame.R w v ∧ E v) ∧
      ∀ v (hv : M.posExt q v), I v = some ⟨v, A, M.posVal q v hv⟩ := by
  unfold Model.diaVal at h
  split_ifs at h with hc
  cases h
  exact ⟨hc.choose, rfl, hc.choose_spec.1, hc.choose_spec.2⟩

theorem Model.boxVal_congr {A : VarType} {w : M.frame.W} {I I' : M.frame.W → Option M.frame.Obj}
    (hI : ∀ v, M.frame.R w v → I v = I' v) : M.boxVal A w I = M.boxVal A w I' := by
  unfold Model.boxVal
  have e : (fun n : M.frame.Nec A w =>
      ∀ v (hv : M.frame.R w v), I v = some ⟨v, A, M.necEval n v hv⟩) =
      fun n => ∀ v (hv : M.frame.R w v), I' v = some ⟨v, A, M.necEval n v hv⟩ :=
    funext fun n => propext (forall_congr' fun v => forall_congr' fun hv => by rw [hI v hv])
  rw [e]

/-- A possible object's value depends on its extent and contents at the successors only. -/
theorem Model.diaVal_congr {A : VarType} {w : M.frame.W} {E E' : M.frame.W → Prop}
    (hE : ∀ v, M.frame.R w v → (E v ↔ E' v)) {I I' : M.frame.W → Option M.frame.Obj}
    (hI : ∀ v, M.frame.R w v → E v → I v = I' v) : M.diaVal A w E I = M.diaVal A w E' I' := by
  unfold Model.diaVal
  have e : (fun q : M.frame.Pos A w => (∀ v, M.posExt q v ↔ M.frame.R w v ∧ E v) ∧
      ∀ v (hv : M.posExt q v), I v = some ⟨v, A, M.posVal q v hv⟩) =
      fun q => (∀ v, M.posExt q v ↔ M.frame.R w v ∧ E' v) ∧
        ∀ v (hv : M.posExt q v), I' v = some ⟨v, A, M.posVal q v hv⟩ := by
    have hE' : ∀ v, (M.frame.R w v ∧ E v) ↔ (M.frame.R w v ∧ E' v) := fun v =>
      and_congr_right (hE v)
    funext q
    refine propext ⟨fun ⟨h1, h2⟩ => ⟨fun v => (h1 v).trans (hE' v), fun v hv => ?_⟩,
      fun ⟨h1, h2⟩ => ⟨fun v => (h1 v).trans (hE' v).symm, fun v hv => ?_⟩⟩
    · rw [← hI v ((h1 v).mp hv).1 ((h1 v).mp hv).2]; exact h2 v hv
    · have := (hE' v).mpr ((h1 v).mp hv)
      rw [hI v this.1 this.2]; exact h2 v hv
  rw [e]

/-- A context at layer `j` of a stack. -/
def Ctx.atL (L : Stack) (j : ℕ) (hj : j < L.length) : Ctx := ⟨L, j, hj⟩

/-- Agreement on a stack up to `j` passes to the contexts at layer `j` of it. -/
theorem Env.Agree.of_at {L : Stack} {j : ℕ} {hj : j < L.length} {η η' : Env M}
    (h : Env.Agree (Ctx.atL L j hj) η η') {Δ₀ : Ctx} (hA : Δ₀.At L j) : Env.Agree Δ₀ η η' := by
  have hle := hA.2.trans (Stack.take_le L (j + 1))
  refine ⟨fun i hi => h.world i (by rw [hA.1] at hi; exact hi), fun r hr ⟨T, hT⟩ =>
    h.root r (by rw [hA.1] at hr; exact hr) ⟨T, ?_⟩⟩
  rcases hT with hT | hT
  · exact Or.inl (hle.decl hT)
  · exact Or.inr (hle.wit _ hT)

/-! ## Entries' values -/

/-- A term entry's (or a body's) value, in a fitting environment, is its term's. -/
theorem SubE.val_body {η : Env M} {L : Stack} (hη : η.Fits L) {j : ℕ}
    {z : VarSymb} {Δ₀ : Ctx} {U T : VarType} {b : Term σ Δ₀ U}
    (h : (SubE.body z Δ₀ U b).Fits L j T) : SubE.val η (.body z Δ₀ U b) = Term.interp η b := by
  obtain ⟨-, -, Z, hZ⟩ := h
  obtain ⟨x, hx⟩ := (hη.get z).1 Z ((Stack.take_le L (j + 1)).ref z hZ)
  simp only [SubE.val, hx, Option.isSome_some, if_true]

/-- ⭐**Entries fitting up to layer `j` are read off the target up to `j`.** -/
theorem SubE.val_agree {L : Stack} {j : ℕ} {hj : j < L.length}
    {η η' : Env M} (h : Env.Agree (Ctx.atL L j hj) η η') {e : SubE σ} :
    (∃ T, e.Fits L j T ∨ e.FitsW L j T) → SubE.val η e = SubE.val η' e := by
  rintro ⟨T, he⟩
  cases e with
  | ren w =>
      simp only [SubE.val]
      rcases he with ⟨hl, hw⟩ | ⟨hl, hw⟩
      · exact Env.get_agree h w ⟨T, Or.inl ((Stack.take_le L (j + 1)).ref w hw)⟩ (le_of_eq hl)
      · exact Env.get_agree h w ⟨T, Or.inr ((Stack.take_le L (j + 1)).wit w hw)⟩ (le_of_eq hl)
  | tm Δ₀ U t =>
      simp only [SubE.val]
      rcases he with ⟨-, hA⟩ | ⟨-, hA⟩ <;> exact Term.interp_agree (h.of_at hA) t
  | body z Δ₀ U b =>
      simp only [SubE.val]
      rcases he with ⟨-, hA, Z, hZ⟩ | ⟨-, hzl, ⟨Z, hZ⟩, hA⟩
      · have hl := (Stack.layerAt_isSome (Stack.ref_layerAt hZ))
        rw [List.length_take] at hl
        rw [Env.get_agree h z ⟨Z, Or.inl ((Stack.take_le L (j + 1)).ref z hZ)⟩
            (by change z.layer ≤ j; omega),
          Term.interp_agree (h.of_at hA) b]
      · have h' : Env.Agree (Ctx.atL (L.openAt j z) j (by rw [Stack.length_openAt]; exact hj))
            η η' :=
          ⟨h.world, fun r hr ⟨U', hU'⟩ => h.root r hr ⟨U', by
            simpa only [Ctx.atL, Stack.decl_openAt, Stack.wit_root_openAt] using hU'⟩⟩
        rw [Env.get_agree h z ⟨Z, Or.inr ((Stack.take_le L (j + 1)).wit z hZ)⟩ (le_of_eq hzl),
          Term.interp_agree (h'.of_at hA) b]
  | hide => rfl
  | absent => rfl

/-! ## Modal β in values -/

/-- ⭐**The value of a term entry's step**, by modal β. -/
theorem SubE.val_projTm (hM : M.Full) {η : Env M} {L : Stack} (hη : η.Fits L)
    {j : ℕ} {Δ₀ : Ctx} (hA : Δ₀.At L j) {U T : VarType} (t : Term σ Δ₀ U) {s : Step}
    (hs : U.step s = some T) (hj : j + s.levels < L.length) :
    SubE.val η (SubE.projTm Δ₀ U t s) =
      (Term.interp η t).bind fun o => M.stepObj (η.world (j + s.levels)) o s := by
  have hη₀ : η.Fits Δ₀.layers := hη.anti (hA.2.trans (Stack.take_le L (j + 1)))
  obtain rfl : Δ₀.focus = j := hA.1
  rcases VarType.step_cases hs with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨d, rfl, hd, rfl⟩ |
    ⟨d, rfl, hd, rfl⟩
  · cases t with
    | pair a b =>
        obtain ⟨a', ha⟩ := Term.interp_typed hM hη₀ a
        obtain ⟨b', hb⟩ := Term.interp_typed hM hη₀ b
        simp only [SubE.projTm, SubE.val, Term.interp, ha, hb, Option.bind_some, Frame.Obj.pair,
          Frame.Obj.as_mk, Option.map_some]
        rfl
  · cases t with
    | pair a b =>
        obtain ⟨a', ha⟩ := Term.interp_typed hM hη₀ a
        obtain ⟨b', hb⟩ := Term.interp_typed hM hη₀ b
        simp only [SubE.projTm, SubE.val, Term.interp, ha, hb, Option.bind_some, Frame.Obj.pair,
          Frame.Obj.as_mk, Option.map_some]
        rfl
  · cases t with
    | boxtm t' =>
        obtain ⟨n', hn'⟩ := Term.interp_typed hM hη₀ (Term.boxtm t')
        have hb := hn'
        simp only [Term.interp] at hb
        obtain ⟨n, hno, hspec⟩ := Model.boxVal_some hb
        have hR := hη.rel_arr hd hj
        rw [hn', hno, Option.bind_some]
        refine Eq.trans ?_ (M.stepObj_box n hR).symm
        simp only [SubE.projTm, dif_pos hd, SubE.val]
        rw [← hspec _ hR, Term.interp_move]
        exact (Term.interp_agree (Env.Agree.push_drop Δ₀ η d) t').symm
  · cases t with
    | diatm y hy t' =>
        obtain ⟨q', hq'⟩ := Term.interp_typed hM hη₀ (Term.diatm y hy t')
        have hq := hq'
        simp only [Term.interp] at hq
        obtain ⟨q, hqo, hext, hspec⟩ := Model.diaVal_some hq
        obtain ⟨X₀, hX₀⟩ := hy
        obtain ⟨hyl, hyr⟩ := Ctx.wit_iff.mp hX₀
        have hR : M.frame.R _ (η.world (Δ₀.focus + d)) := hη.rel_arr hd hj
        have hg : (η.push Δ₀.focus (η.world (Δ₀.focus + d))).get y =
            η.get (y.move (dropMap Δ₀.focus d)) :=
          (Env.get_agree (Env.Agree.push_drop Δ₀ η d) y ⟨_, Or.inr hyr⟩ (le_of_eq hyl)).trans
            (Env.get_pull η (ArrMap.drop _ hd) y)
        rw [hq', hqo, Option.bind_some]
        simp only [SubE.projTm, dif_pos hd, SubE.val]
        change _ = M.stepObj (η.world (Δ₀.focus + d)) _ _
        by_cases he : M.posExt q (η.world (Δ₀.focus + d))
        · have hp := ((hext _).mp he).2
          rw [hg] at hp
          rw [M.stepObj_dia_pos q he, if_pos hp, ← hspec _ he, Term.interp_move]
          exact (Term.interp_agree ((Env.Agree.push_drop Δ₀ η d).openW _) t').symm
        · have hp : ¬ (η.get (y.move (dropMap Δ₀.focus d))).isSome := fun hp =>
            he ((hext _).mpr ⟨hR, by rw [hg]; exact hp⟩)
          rw [M.stepObj_dia_neg q he, if_neg hp]

/-- ⭐**Modal β**: an entry's step is valued as the step of its value. -/
theorem SubE.val_proj (hM : M.Full) {η : Env M} {L : Stack} (hη : η.Fits L)
    {j : ℕ} {e : SubE σ} {U T : VarType} {s : Step} (he : e.Fits L j U)
    (hs : U.step s = some T) (hj : j + s.levels < L.length) :
    SubE.val η (e.proj s) =
      (SubE.val η e).bind fun o => M.stepObj (η.world (j + s.levels)) o s := by
  cases e with
  | ren w =>
      simp only [SubE.proj, SubE.val, Env.get_step]
      obtain ⟨rfl, -⟩ := he
      rfl
  | tm Δ₀ U' t =>
      obtain ⟨rfl, hA⟩ := he
      exact SubE.val_projTm hM hη hA t hs hj
  | body z Δ₀ U' t =>
      have hv := SubE.val_body hη he
      obtain ⟨rfl, hA, -⟩ := he
      rw [hv]
      exact SubE.val_projTm hM hη hA t hs hj
  | hide => exact he.elim
  | absent => exact he.elim

/-- ⭐**The induced environment computes every typed address as its entry's value.** -/
theorem Subst.env_get (hM : M.Full) {θ : Subst σ} {L L' : Stack}
    (hθ : θ.Ok L L') {η : Env M} (hη : η.Fits L') :
    ∀ v : VarSymb, (∃ T, L.ref v = some T ∨ L.wit v = some T) →
      (θ.env η).get v = SubE.val η (θ.at v)
  | .root _, _ => rfl
  | .step u s, ⟨T, hT⟩ => by
      have key : ∃ U, L.ref u = some U ∧ U.step s = some T ∧
          (L.layerAt (u.layer + s.levels)).isSome := by
        rcases hT with hT | hT
        · obtain ⟨U, hU, hs, hk, -⟩ := Stack.ref_step_iff.mp hT
          exact ⟨U, hU, hs, hk⟩
        · obtain ⟨-, hk, A, hA, hs⟩ := Stack.wit_step_iff.mp hT
          exact ⟨_, hA, hs, hk⟩
      obtain ⟨U, hU, hs, hk⟩ := key
      have hk' := Stack.layerAt_isSome hk
      rw [Env.get_step, Subst.env_get hM hθ hη u ⟨U, Or.inl hU⟩, Subst.at_step,
        SubE.val_proj hM hη ((hθ.fits u).1 U hU) hs (by rw [← hθ.length]; exact hk')]
      rfl

/-! ## Inducing commutes with the formers' environments -/

theorem Stack.decl_lt {L : Stack} {r : Root} {T : VarType} (h : L.decl r = some T) :
    r.layer < L.length := by
  have := Stack.layerAt_isSome (Stack.ref_layerAt (Stack.ref_of_decl h))
  simp only [VarSymb.layer] at this
  omega

theorem Stack.wit_root_lt {L : Stack} {r : Root} {X : VarType} (h : L.wit (.root r) = some X) :
    r.layer < L.length := by
  have := Stack.layerAt_isSome (Stack.wit_layerAt h)
  simp only [VarSymb.layer] at this
  omega

/-- A typed root's entry fits the target at its layer. -/
theorem Subst.Ok.root_fits {θ : Subst σ} {L L' : Stack} (hθ : θ.Ok L L') {r : Root}
    (hr : ∃ T, L.decl r = some T ∨ L.wit (.root r) = some T) :
    r.layer < L'.length ∧ ∃ T, (θ.root r).Fits L' r.layer T ∨ (θ.root r).FitsW L' r.layer T := by
  obtain ⟨T, hT | hT⟩ := hr
  · exact ⟨hθ.length ▸ Stack.decl_lt hT, T, Or.inl (hθ.decl r T hT)⟩
  · exact ⟨hθ.length ▸ Stack.wit_root_lt hT, T, Or.inr (hθ.wroot r T hT)⟩

/-- ⭐**Inducing, then pushing, is pushing, then inducing.** -/
theorem Subst.env_push_agree {θ : Subst σ} {Γ Δ : Ctx}
    (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (η : Env M) (v : M.frame.W) :
    Env.Agree Γ.push (θ.env (η.push Δ.focus v)) ((θ.env η).push Γ.focus v) := by
  refine ⟨fun i _ => by simp only [Subst.env, Env.push, hf], fun r hr ⟨T, hT⟩ => ?_⟩
  rw [Ctx.push_layers] at hT
  have key : r.layer ≤ Γ.focus ∧ ∃ U, Γ.layers.decl r = some U ∨ Γ.layers.wit (.root r) = some U :=
    by
    rcases hT with hT | hT
    · obtain ⟨hl, hd⟩ := Stack.decl_push Γ.wf hT
      exact ⟨hl, T, Or.inl hd⟩
    · obtain ⟨hl, hw⟩ := Stack.wit_root_push Γ.wf hT
      exact ⟨hl, T, Or.inr hw⟩
  obtain ⟨hl, hty⟩ := key
  obtain ⟨hlt, hfit⟩ := hθ.root_fits hty
  simp only [Subst.env, Env.push, if_pos hl]
  refine SubE.val_agree (L := Δ.layers) (j := r.layer) (hj := hlt) ?_ hfit
  refine ⟨fun i hi => ?_, fun r' hr' _ => ?_⟩
  · simp only [Ctx.atL] at hi
    simp only [if_pos (show i ≤ Δ.focus by omega)]
  · simp only [Ctx.atL] at hr'
    simp only [if_pos (show r'.layer ≤ Δ.focus by omega)]

/-- ⭐**Inducing under a binder, then setting the target slot, is setting the source slot.** -/
theorem Subst.env_set_agree {θ : Subst σ} {Γ Δ : Ctx}
    (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) {d d' : ℕ}
    (ht : Δ.layers.BndBelow d') (T : VarType) (η : Env M) (o : M.frame.Obj) :
    Env.Agree (Γ.bind d T) ((θ.under Γ.focus d d').env (η.set ⟨Δ.focus, .bnd d'⟩ o))
      ((θ.env η).set ⟨Γ.focus, .bnd d⟩ o) := by
  refine ⟨fun i _ => rfl, fun r hr ⟨U, hU⟩ => ?_⟩
  by_cases hrs : r = ⟨Γ.focus, .bnd d⟩
  · subst hrs
    simp only [Subst.env, Subst.under, Env.set, if_true, SubE.val, Env.get_root, hf]
  · rw [Ctx.bind_layers, Stack.decl_bindAt_ne hrs, Stack.wit_root_bindAt] at hU
    obtain ⟨hlt, hfit⟩ := hθ.root_fits ⟨U, hU⟩
    simp only [Subst.env, Subst.under, Env.set, if_neg hrs]
    refine SubE.val_agree (L := Δ.layers) (j := r.layer) (hj := hlt) ?_ hfit
    refine ⟨fun i _ => rfl, fun r' _ hr' => ?_⟩
    simp only [if_neg (ht.ne_slot hr' Δ.focus)]

/-! ## Values of substituted terms -/

/-- A value entry, as a base term, has the entry's value. -/
theorem SubE.interp_toVar {η : Env M} {Δ : Ctx} (hη : η.Fits Δ.layers)
    (e : SubE σ) (h : e.Fits Δ.layers Δ.focus .Var) :
    Term.interp η (e.toVar Δ h) = SubE.val η e := by
  cases e with
  | ren w => rfl
  | tm Δ₀ U t =>
      obtain ⟨rfl, hA⟩ := h
      exact Term.interp_mono _ η t
  | body z Δ₀ U t =>
      rw [SubE.val_body hη h]
      obtain ⟨rfl, hA, Z, hZ⟩ := h
      exact Term.interp_mono _ η t
  | hide => exact h.elim
  | absent => exact h.elim

/-- A body entry's value is present exactly where its witness is (in a model proper). -/
theorem SubE.val_body_isSome (hM : M.Full) {η : Env M} {L : Stack}
    (hη : η.Fits L) {j : ℕ} {z : VarSymb} {Δ₀ : Ctx} {U X : VarType} {b : Term σ Δ₀ U}
    (h : (SubE.body z Δ₀ U b).FitsW L j X) :
    (SubE.val η (.body z Δ₀ U b)).isSome = (η.get z).isSome := by
  obtain ⟨-, -, -, hA⟩ := h
  simp only [SubE.val]
  by_cases hz : (η.get z).isSome
  · rw [if_pos hz, hz]
    have hη₀ : η.Fits Δ₀.layers :=
      (hη.openAt hz j).anti (hA.2.trans (Stack.take_le _ (j + 1)))
    exact hM Δ₀ U b η hη₀
  · rw [if_neg hz]
    rw [Bool.not_eq_true] at hz
    rw [hz]
    rfl

/-- ⭐A witness entry's value is present exactly where its witness is. -/
theorem SubE.val_wIdx (hM : M.Full) {η : Env M} {L : Stack} (hη : η.Fits L)
    {j : ℕ} {e : SubE σ} {X : VarType} (h : e.FitsW L j X) (hw : e.isWit = true) :
    (SubE.val η e).isSome = (η.get e.wIdx).isSome := by
  cases e with
  | ren w => rfl
  | body z Δ₀ U b => exact SubE.val_body_isSome hM hη h
  | tm _ _ _ => cases hw
  | hide => cases hw
  | absent => cases hw

mutual
  theorem Func.interp_subst (hM : M.Full) {θ : Subst σ} {Γ Δ : Ctx}
      (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) {η : Env M}
      (hη : η.Fits Δ.layers) (hΔ : Δ.layers.OpenOk) :
      {n : ℕ} → (g : Func σ Γ n) → Func.interp η (Func.subst θ hf hθ g) = Func.interp (θ.env η) g
    | _, .F f => by
        simp only [Func.subst, Func.interp]
        rw [hf]
        rfl
    | _, .eval g t => by
        simp only [Func.subst, Func.interp, Func.interp_subst hM hf hθ hη hΔ g,
          Term.interp_subst hM hf hθ hη hΔ t]

  /-- ⭐**A substituted term's value is the term's value in the induced environment.** -/
  theorem Term.interp_subst (hM : M.Full) {θ : Subst σ} {Γ Δ : Ctx}
      (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) {η : Env M}
      (hη : η.Fits Δ.layers) (hΔ : Δ.layers.OpenOk) :
      {T : VarType} → (t : Term σ Γ T) → Term.interp η (Term.subst θ hf hθ t) =
        Term.interp (θ.env η) t
    | _, .var v hv => by
        obtain ⟨-, hr⟩ := Ctx.ty_iff.mp hv
        simp only [Term.subst]
        rw [SubE.interp_toVar hη]
        exact (Subst.env_get hM hθ hη v ⟨_, Or.inl hr⟩).symm
    | _, .func f => by simp only [Term.subst, Term.interp, Func.interp_subst hM hf hθ hη hΔ f]
    | _, .unit => by
        simp only [Term.subst, Term.interp]
        rw [hf]
        rfl
    | _, .pair s t => by
        simp only [Term.subst, Term.interp, Term.interp_subst hM hf hθ hη hΔ s,
          Term.interp_subst hM hf hθ hη hΔ t]
    | _, .boxtm t => by
        simp only [Term.subst, Term.interp]
        rw [show (θ.env η).world Γ.focus = η.world Δ.focus by rw [hf]; rfl]
        refine Model.boxVal_congr fun v hv => ?_
        have hpush : (η.push Δ.focus v).Fits Δ.push.layers := by
          rw [Ctx.push_layers]; exact hη.push Δ.wf hv
        rw [Term.interp_subst hM _ (hθ.ctxPush hf) hpush (hΔ.push Δ.wf) t]
        exact Term.interp_agree (Subst.env_push_agree hf hθ η v) t
    | _, .diatm y hy t => by
        obtain ⟨X, hX⟩ := hy
        have hfp : Γ.push.focus = Δ.push.focus := by simp only [Ctx.push, hf]
        have hi := hθ.isWit_push hf hX
        obtain ⟨hyl, hyr⟩ := Ctx.wit_iff.mp hX
        obtain ⟨Z, hZ⟩ := Subst.wIdx_wit hf hθ ⟨X, hX⟩
        simp only [Term.subst, Term.interp]
        rw [show (θ.env η).world Γ.focus = η.world Δ.focus by rw [hf]; rfl]
        have hpush : ∀ v, M.frame.R (η.world Δ.focus) v →
            (η.push Δ.focus v).Fits Δ.push.layers := fun v hv => by
          rw [Ctx.push_layers]; exact hη.push Δ.wf hv
        have hpres : ∀ v, M.frame.R (η.world Δ.focus) v →
            (((η.push Δ.focus v).get (θ.at y).wIdx).isSome ↔
              (((θ.env η).push Γ.focus v).get y).isSome) := fun v hv => by
          rw [← Env.get_agree (Subst.env_push_agree hf hθ η v) y ⟨_, Or.inr hyr⟩ (le_of_eq hyl),
            Subst.env_get hM (hθ.ctxPush hf) (hpush v hv) y ⟨_, Or.inr hyr⟩,
            SubE.val_wIdx hM (hpush v hv) ((hθ.ctxPush hf).fitsW_wit hfp hX) hi]
        refine Model.diaVal_congr hpres fun v hv he => ?_
        have hopen : (η.push Δ.focus v).Fits (Δ.push.openW (θ.at y).wIdx).layers := by
          rw [Ctx.openW_layers]
          exact (hpush v hv).openAt he _
        have hΔ' : (Δ.push.openW (θ.at y).wIdx).layers.OpenOk := by
          rw [Ctx.openW_layers]
          exact Stack.OpenOk.openAt (by rw [Ctx.push_layers]; exact hΔ.push Δ.wf)
            (Ctx.wit_iff.mp hZ).2
        rw [Term.interp_subst hM _ (hθ.ctxDia hf ⟨X, hX⟩) hopen hΔ' t]
        exact Term.interp_agree ((Subst.env_push_agree hf hθ η v).openW _) t
end

theorem Rel.interp_subst (hM : M.Full) {θ : Subst σ} {Γ Δ : Ctx}
    (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) {η : Env M}
    (hη : η.Fits Δ.layers) (hΔ : Δ.layers.OpenOk) :
    {n : ℕ} → (ρ : Rel σ Γ n) → Rel.interp η (Rel.subst θ hf hθ ρ) = Rel.interp (θ.env η) ρ
  | _, .R r => by
      simp only [Rel.subst, Rel.interp]
      rw [hf]
      rfl
  | _, .eval ρ t => by
      simp only [Rel.subst, Rel.interp, Rel.interp_subst hM hf hθ hη hΔ ρ,
        Term.interp_subst hM hf hθ hη hΔ t]

/-! ## Satisfaction of substituted formulas -/

/-- ⭐**The substitution lemma**: a substituted formula holds in the target environment iff the
    formula holds in the induced one. -/
theorem sat_subst (hM : M.Full) {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    ∀ {θ : Subst σ} {Δ : Ctx} {d' : ℕ} (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers)
      (hs : Γ.layers.BndBelow d) (ht : Δ.layers.BndBelow d') {η : Env M},
      η.Fits Δ.layers → Δ.layers.OpenOk →
      (sat η (WFF.subst θ hf hθ hs ht φ) ↔ sat (θ.env η) φ) := by
  induction φ with
  | atom ρ =>
      intro θ Δ d' hf hθ hs ht η hη hΔ
      simp only [WFF.subst, sat, Rel.interp_subst hM hf hθ hη hΔ]
  | eq s t =>
      intro θ Δ d' hf hθ hs ht η hη hΔ
      simp only [WFF.subst, sat, Term.interp_subst hM hf hθ hη hΔ]
  | top => intros; exact Iff.rfl
  | bot => intros; exact Iff.rfl
  | and φ ψ ihφ ihψ =>
      intro θ Δ d' hf hθ hs ht η hη hΔ
      exact and_congr (ihφ hf hθ hs ht hη hΔ) (ihψ hf hθ hs ht hη hΔ)
  | or φ ψ ihφ ihψ =>
      intro θ Δ d' hf hθ hs ht η hη hΔ
      exact or_congr (ihφ hf hθ hs ht hη hΔ) (ihψ hf hθ hs ht hη hΔ)
  | imp φ ψ ihφ ihψ =>
      intro θ Δ d' hf hθ hs ht η hη hΔ
      exact imp_congr (ihφ hf hθ hs ht hη hΔ) (ihψ hf hθ hs ht hη hΔ)
  | @all Γ d T φ ih =>
      intro θ Δ d' hf hθ hs ht η hη hΔ
      rcases Δ with ⟨LΔ, fΔ, wfΔ⟩
      dsimp only at hf
      subst hf
      simp only [WFF.subst, sat]
      refine forall_congr' fun x => ?_
      refine (ih (θ := θ.under Γ.focus d d') (Δ := Ctx.bind ⟨LΔ, Γ.focus, wfΔ⟩ d' T) rfl
        (Subst.Ok.ctxUnder (Γ := Γ) (Δ := ⟨LΔ, Γ.focus, wfΔ⟩) rfl hθ T hs ht) (hs.bindAt _ T)
        (ht.bindAt _ T) (hη.bindAt hΔ ht Γ.focus x) (hΔ.bindAt ht Γ.focus T)).trans ?_
      exact sat_agree φ
        (Subst.env_set_agree (Γ := Γ) (Δ := ⟨LΔ, Γ.focus, wfΔ⟩) rfl hθ ht T η _)
  | @ex Γ d T φ ih =>
      intro θ Δ d' hf hθ hs ht η hη hΔ
      rcases Δ with ⟨LΔ, fΔ, wfΔ⟩
      dsimp only at hf
      subst hf
      simp only [WFF.subst, sat]
      refine exists_congr fun x => ?_
      refine (ih (θ := θ.under Γ.focus d d') (Δ := Ctx.bind ⟨LΔ, Γ.focus, wfΔ⟩ d' T) rfl
        (Subst.Ok.ctxUnder (Γ := Γ) (Δ := ⟨LΔ, Γ.focus, wfΔ⟩) rfl hθ T hs ht) (hs.bindAt _ T)
        (ht.bindAt _ T) (hη.bindAt hΔ ht Γ.focus x) (hΔ.bindAt ht Γ.focus T)).trans ?_
      exact sat_agree φ
        (Subst.env_set_agree (Γ := Γ) (Δ := ⟨LΔ, Γ.focus, wfΔ⟩) rfl hθ ht T η _)
  | @box Γ d φ ih =>
      intro θ Δ d' hf hθ hs ht η hη hΔ
      rcases Δ with ⟨LΔ, fΔ, wfΔ⟩
      dsimp only at hf
      subst hf
      simp only [WFF.subst, sat]
      refine forall_congr' fun v => imp_congr_right fun hv => ?_
      have hpush : (η.push Γ.focus v).Fits (Ctx.push ⟨LΔ, Γ.focus, wfΔ⟩).layers := by
        rw [Ctx.push_layers]; exact hη.push wfΔ hv
      refine (ih (θ := θ) (Δ := Ctx.push ⟨LΔ, Γ.focus, wfΔ⟩) rfl
        (Subst.Ok.ctxPush (Γ := Γ) (Δ := ⟨LΔ, Γ.focus, wfΔ⟩) rfl hθ) (hs.push _)
        (ht.push _) hpush (hΔ.push wfΔ)).trans ?_
      exact sat_agree φ (Subst.env_push_agree (Γ := Γ) (Δ := ⟨LΔ, Γ.focus, wfΔ⟩) rfl hθ η v)
  | @optx Γ d y hy φ ih =>
      intro θ Δ d' hf hθ hs ht η hη hΔ
      obtain ⟨X, hX⟩ := hy
      have hget : (θ.env η).get y = SubE.val η (θ.at y) :=
        Subst.env_get hM hθ hη y ⟨X, Or.inr (Ctx.wit_iff.mp hX).2⟩
      have hfw := hθ.fitsW_wit hf hX
      rw [WFF.subst]
      split
      · rename_i z he
        rw [he] at hfw
        have hval : (θ.env η).get y = η.get z := by rw [hget, he]; rfl
        simp only [sat]
        rw [hval]
        refine and_congr_right fun hz => ?_
        exact ih (Δ := Δ.openW z) hf _ (hs.openAt _ _) (ht.openAt _ _) (hη.openAt hz _)
          (hΔ.openAt ((Stack.take_le _ _).wit z hfw.2))
      · rename_i z Δ₀ U b he
        rw [he] at hfw
        have hbs := SubE.val_body_isSome hM hη hfw
        obtain ⟨-, -, ⟨Z, hZ⟩, -⟩ := hfw
        have hval : ((θ.env η).get y).isSome = (η.get z).isSome := by rw [hget, he, hbs]
        simp only [sat]
        rw [hval]
        refine and_congr_right fun hz => ?_
        exact ih (Δ := Δ.openW z) hf _ (hs.openAt _ _) (ht.openAt _ _) (hη.openAt hz _)
          (hΔ.openAt ((Stack.take_le _ _).wit z hZ))
      · rename_i Δ₀ U t he
        rw [he] at hfw
        obtain ⟨rfl, hA⟩ := hfw
        have hsome : (Term.interp η t).isSome :=
          hM Δ₀ _ t η (hη.anti (hA.2.trans (Stack.take_le _ _)))
        have hval : ((θ.env η).get y).isSome = true := by rw [hget, he]; exact hsome
        simp only [sat]
        simp only [hval, true_and]
        exact ih hf _ (hs.openAt _ _) ht hη hΔ
      · rename_i he
        have hval : (θ.env η).get y = none := by rw [hget, he]; rfl
        simp only [sat, false_iff, not_and]
        rw [hval]
        simp
      · rename_i he
        rw [he] at hfw
        exact hfw.elim
  | up hh φ ih =>
      intro θ Δ d' hf hθ hs ht η hη hΔ
      simp only [WFF.subst, sat]
      exact ih (Δ := Δ.down) (by simp only [Ctx.down, hf]) hθ hs ht hη hΔ

/-! ## Instantiation -/

mutual
  theorem Func.interp_restrict {Γ : Ctx} (η : Env M) :
      {n : ℕ} → (g : Func σ Γ n) → Func.interp η (Func.restrict g) = Func.interp η g
    | _, .F f => rfl
    | _, .eval g t => by
        simp only [Func.restrict, Func.interp, Func.interp_restrict η g, Term.interp_restrict η t]

  /-- A restricted term has the same value. -/
  theorem Term.interp_restrict {Γ : Ctx} (η : Env M) :
      {T : VarType} → (t : Term σ Γ T) → Term.interp η (Term.restrict t) = Term.interp η t
    | _, .var v hv => rfl
    | _, .func f => by simp only [Term.restrict, Term.interp, Func.interp_restrict η f]
    | _, .unit => rfl
    | _, .pair s t => by
        simp only [Term.restrict, Term.interp, Term.interp_restrict η s,
          Term.interp_restrict η t]
    | _, .boxtm t => by
        simp only [Term.restrict, Term.interp]
        congr 1
        funext v
        exact Term.interp_mono _ _ t
    | _, .diatm y hy t => by
        simp only [Term.restrict, Term.interp]
        congr 1
        funext v
        exact Term.interp_mono _ _ t
end

/-- ⭐**Instantiation**: the instance holds iff the body holds with the slot at the term's value. -/
theorem sat_inst (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.layers)
    (hw : Γ.Wf) {T : VarType} (φ : WFF σ (Γ.bind 0 T) 1) (t : Term σ Γ T) {o : M.frame.Obj}
    (ho : Term.interp η t = some o) :
    sat η (WFF.inst hw.2 hw.1 φ t) ↔ sat (η.set ⟨Γ.focus, .bnd 0⟩ o) φ := by
  refine (sat_subst hM φ (Δ := Γ) rfl _ _ _ hη hw.2).trans (sat_agree φ ⟨fun _ _ => rfl, ?_⟩)
  intro r _ _
  by_cases hr : r = ⟨Γ.focus, .bnd 0⟩
  · subst hr
    simp only [Subst.env, Subst.inst, if_true, SubE.val, Term.interp_restrict, ho, Env.set]
  · simp only [Subst.env, Subst.inst, if_neg hr, SubE.val, Env.get_root, Env.set]

end

end V13
