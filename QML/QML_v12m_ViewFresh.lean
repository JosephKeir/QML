import QML.QML_v12m_Presented

/-!
# QML v12m — an address belongs to one view depth

`Ctx.diaIn x` inherits `Ctx.boxIn` wholesale, so if `x` were *itself* visible in `Γ.boxIn` the view
`Γ.diaIn x` would re-expose `x`, and then the one address `x.dia` would mean two things: the inner
content (the `.dia` branch of `Ctx.diaIn`) and — one level further in — the outer content, inherited
as a `□`-view entry.  That is a **co-naming**, not a co-extension: two addresses may perfectly well
denote the same object, but one address may not stand for two positions.  It is what blocks
abstracting a `◇` view at an arbitrary address (§2d, §9), and only an address of the shape
`VarSymb.inner u` for `u : □◇A` — the value, one view in, of a *necessarily possible*
object — can do it.

The naming discipline already rules it out, and this file says how.  ⭐`Ctx.LevelDepth d Γ`: every
declared address has exactly as many **level** steps as its root's depth `d` prescribes.  A view
adds one to every depth, a fresh declaration starts a root at zero, so a presentation always has one
(`Ctx.Presented.levelDepth`).  ⭐`Ctx.ViewFresh` — nothing the `□` view shows, nor any extension of
it, is visible in the context — then follows by arithmetic: the view's addresses carry `d + 1` level
steps and the context's carry `d`, and an extension only adds more.
-/

namespace V12M

variable [ModalSys]

omit [ModalSys] in
theorem Step.levels_le_ext : ∀ (v : VarSymb) (p : List Step),
    Step.levels v.path ≤ Step.levels (v.ext p).path
  | _, [] => le_rfl
  | v, s :: p => by
      refine le_trans ?_ (Step.levels_le_ext (.step v s) p)
      change Step.levels v.path ≤ Step.levels (v.path ++ [s])
      rw [Step.levels_append]
      omega

omit [ModalSys] in
theorem Step.levels_step_of_proj {v : VarSymb} {s : Step} (hs : s.isProj = true) :
    Step.levels (VarSymb.step v s).path = Step.levels v.path := by
  change Step.levels (v.path ++ [s]) = _
  rw [Step.levels_append]
  simp [Step.levels, hs]

omit [ModalSys] in
theorem Step.levels_step_of_level {v : VarSymb} {s : Step} (hs : s.isProj = false) :
    Step.levels (VarSymb.step v s).path = Step.levels v.path + 1 := by
  change Step.levels (v.path ++ [s]) = _
  rw [Step.levels_append]
  simp [Step.levels, hs]

namespace Ctx

/-- ⭐**One view depth per address**: a declared address has exactly as many level steps as its
    root's depth prescribes.  A view raises every depth by one and a fresh declaration starts a root
    at zero, so this is what a presentation maintains. -/
def LevelDepth (d : Root → ℕ) (Γ : Ctx) : Prop :=
  ∀ (v : VarSymb) (T : VarType), Γ.ref v = some T → Step.levels v.path = d v.rt

/-- ⭐Nothing the `□` view makes visible, nor any extension of it, is visible in the context. -/
def ViewFresh (Γ : Ctx) : Prop :=
  ∀ (v : VarSymb) (p : List Step), Γ.boxIn.ref v ≠ none → Γ.ref (v.ext p) = none

/-- The box view's addresses carry one more level step than the context's. -/
theorem levelDepth_boxIn {d : Root → ℕ} {Γ : Ctx} (h : LevelDepth d Γ) :
    LevelDepth (fun r => d r + 1) Γ.boxIn := by
  intro v T hv
  match v with
  | .root _ => cases hv
  | .step u .box =>
      obtain ⟨_, hu⟩ := Ctx.boxIn_box hv
      rw [Step.levels_step_of_level (s := Step.box) rfl, h u _ hu]
      rfl
  | .step u .keep =>
      obtain ⟨_, hu, _⟩ := Ctx.boxIn_keep hv
      rw [Step.levels_step_of_level (s := Step.keep) rfl, h u _ hu]
      rfl
  | .step u .dia => cases hv
  | .step u .fst =>
      change ((Γ.boxIn.ref u).bind (·.step .fst)) = some T at hv
      cases hu : Γ.boxIn.ref u with
      | none => rw [hu] at hv; cases hv
      | some U =>
          rw [Step.levels_step_of_proj (s := Step.fst) rfl]
          exact levelDepth_boxIn h u U hu
  | .step u .snd =>
      change ((Γ.boxIn.ref u).bind (·.step .snd)) = some T at hv
      cases hu : Γ.boxIn.ref u with
      | none => rw [hu] at hv; cases hv
      | some U =>
          rw [Step.levels_step_of_proj (s := Step.snd) rfl]
          exact levelDepth_boxIn h u U hu
  | .step u .here =>
      change ((Γ.boxIn.ref u).bind (·.step .here)) = some T at hv
      cases hu : Γ.boxIn.ref u with
      | none => rw [hu] at hv; cases hv
      | some U =>
          rw [Step.levels_step_of_proj (s := Step.here) rfl]
          exact levelDepth_boxIn h u U hu

/-- ⭐**Nothing below a declared address's level step is declared.**  A level step goes one view in,
    so everything under it carries more level steps than the context allows.  With `s = .dia` this
    is what abstracting a `◇` view needs about the content address; with `s = .box` or `.keep` it is
    `ViewFresh` itself. -/
theorem LevelDepth.not_below {d : Root → ℕ} {Γ : Ctx} (h : LevelDepth d Γ) {x : VarSymb}
    {X : VarType} (hx : Γ.ref x = some X) {s : Step} (hs : s.isProj = false) (p : List Step) :
    Γ.ref ((VarSymb.step x s).ext p) = none := by
  cases hw : Γ.ref ((VarSymb.step x s).ext p) with
  | none => rfl
  | some T =>
      exfalso
      have h₁ : Step.levels x.path = d x.rt := h x X hx
      have h₂ : Step.levels ((VarSymb.step x s).ext p).path =
          d ((VarSymb.step x s).ext p).rt := h _ _ hw
      have h₃ : ((VarSymb.step x s).ext p).rt = x.rt := by
        rw [VarSymb.ext_rt]
        rfl
      have h₄ : Step.levels (VarSymb.step x s).path ≤
          Step.levels ((VarSymb.step x s).ext p).path := Step.levels_le_ext _ p
      rw [Step.levels_step_of_level hs] at h₄
      rw [h₃] at h₂
      omega

/-- ⭐And so nothing is visible at two depths: `ViewFresh`. -/
theorem LevelDepth.viewFresh {d : Root → ℕ} {Γ : Ctx} (h : LevelDepth d Γ) : ViewFresh Γ := by
  intro v p hv
  cases hw : Γ.ref (v.ext p) with
  | none => rfl
  | some T =>
      exfalso
      obtain ⟨U, hU⟩ : ∃ U, Γ.boxIn.ref v = some U := Option.ne_none_iff_exists'.mp hv
      have h₁ : Step.levels v.path = d v.rt + 1 := levelDepth_boxIn h v U hU
      have h₂ : Step.levels (v.ext p).path = d (v.ext p).rt := h _ _ hw
      have h₃ : (v.ext p).rt = v.rt := VarSymb.ext_rt v p
      have h₄ : Step.levels v.path ≤ Step.levels (v.ext p).path := Step.levels_le_ext v p
      rw [h₃] at h₂
      omega


/-- Nothing is visible in the empty context. -/
theorem ref_empty : ∀ v : VarSymb, Ctx.empty.ref v = none
  | .root _ => rfl
  | .step v s => by
      change (if s.isStruct then (Ctx.empty.ref v).bind (·.step s)
        else Ctx.empty (.step v s)) = none
      split_ifs with hs
      · rw [ref_empty v]
        rfl
      · rfl

theorem levelDepth_empty (d : Root → ℕ) : LevelDepth d Ctx.empty := by
  intro v T hv
  rw [ref_empty v] at hv
  cases hv

/-- The `◇_x` view: the content address is one level in, and the rest is the `□` view. -/
theorem levelDepth_diaIn {d : Root → ℕ} {Γ : Ctx} (h : LevelDepth d Γ) (x : VarSymb) :
    LevelDepth (fun r => d r + 1) (Γ.diaIn x) := by
  intro v T hv
  match v with
  | .root _ => cases hv
  | .step u .dia =>
      obtain ⟨-, rfl, hU⟩ := Ctx.diaIn_dia hv
      rw [Step.levels_step_of_level (s := Step.dia) rfl, h u _ hU]
      rfl
  | .step u .at =>
      obtain ⟨-, rfl, hU⟩ := Ctx.diaIn_at hv
      rw [Step.levels_step_of_proj (s := Step.at) rfl,
        Step.levels_step_of_level (s := Step.keep) rfl, h x _ hU]
      rfl
  | .step u .box =>
      obtain ⟨_, hu⟩ := Ctx.boxIn_box (Γ := Γ) hv
      rw [Step.levels_step_of_level (s := Step.box) rfl, h u _ hu]
      rfl
  | .step u .keep =>
      obtain ⟨_, hu, _⟩ := Ctx.boxIn_keep (Γ := Γ) hv
      rw [Step.levels_step_of_level (s := Step.keep) rfl, h u _ hu]
      rfl
  | .step u .fst =>
      change (((Γ.diaIn x).ref u).bind (·.step .fst)) = some T at hv
      cases hu : (Γ.diaIn x).ref u with
      | none => rw [hu] at hv; cases hv
      | some U =>
          rw [Step.levels_step_of_proj (s := Step.fst) rfl]
          exact levelDepth_diaIn h x u U hu
  | .step u .snd =>
      change (((Γ.diaIn x).ref u).bind (·.step .snd)) = some T at hv
      cases hu : (Γ.diaIn x).ref u with
      | none => rw [hu] at hv; cases hv
      | some U =>
          rw [Step.levels_step_of_proj (s := Step.snd) rfl]
          exact levelDepth_diaIn h x u U hu
  | .step u .here =>
      change (((Γ.diaIn x).ref u).bind (·.step .here)) = some T at hv
      cases hu : (Γ.diaIn x).ref u with
      | none => rw [hu] at hv; cases hv
      | some U =>
          rw [Step.levels_step_of_proj (s := Step.here) rfl]
          exact levelDepth_diaIn h x u U hu


/-- Declaring a root leaves the addresses rooted elsewhere alone. -/
theorem ref_insert_of_rt_ne {Γ : Ctx} {r : Root} {T : VarType} :
    ∀ (v : VarSymb), v.rt ≠ r → (Γ.insert r T).ref v = Γ.ref v
  | .root r', hrt => by
      exact Ctx.insert_ne_rt hrt
  | .step u s, hrt => by
      simp only [Ctx.ref]
      split_ifs with hs
      · rw [ref_insert_of_rt_ne u hrt]
      · exact Ctx.insert_ne_rt hrt

/-- An address at a fresh root is visible only as the root itself and its projections, so it has no
    level steps. -/
theorem levels_zero_of_insert {Γ : Ctx} {r : Root} {T : VarType} (hr : Γ.RootFresh r) :
    ∀ (v : VarSymb) (S : VarType), (Γ.insert r T).ref v = some S → v.rt = r →
      Step.levels v.path = 0
  | .root _, _, _, _ => rfl
  | .step u s, S, hv, hrt => by
      by_cases hs : s.isStruct = true
      · simp only [Ctx.ref, if_pos hs] at hv
        cases hu : (Γ.insert r T).ref u with
        | none => rw [hu] at hv; cases hv
        | some U =>
            rw [Step.levels_step_of_proj (Step.isProj_of_isStruct hs)]
            exact levels_zero_of_insert hr u U hu hrt
      · exfalso
        have hraw : (Γ.insert r T) (.step u s) = some S := by
          simp only [Ctx.ref, if_neg hs] at hv
          exact hv
        rw [show (Γ.insert r T) (.step u s) = Γ (.step u s) from
          Ctx.insert_ne_of_fresh (fun hcon => by cases hcon) hr.root, hr _ hrt] at hraw
        cases hraw

/-- Declaring a fresh root: that root starts at depth zero and the rest is unchanged. -/
theorem levelDepth_insert {d : Root → ℕ} {Γ : Ctx} (h : LevelDepth d Γ) {r : Root}
    (hr : Γ.RootFresh r) (T : VarType) :
    LevelDepth (Function.update d r 0) (Γ.insert r T) := by
  intro v S hv
  by_cases hrt : v.rt = r
  · rw [hrt, Function.update_self]
    exact levels_zero_of_insert hr v S hv hrt
  · rw [Function.update_of_ne hrt]
    refine h v S ?_
    rwa [ref_insert_of_rt_ne v hrt] at hv

end Ctx

/-! ## Witnesses at their depth -/

namespace Ctx

/-- ⭐**A witness's content sits at its root's depth**: what its view (`Ctx.optIn`) declares is at
    one view depth with the rest.  Every witness arises from a `□` view, where this holds
    (`Ctx.witDepth_boxIn`). -/
def WitDepth (d : Root → ℕ) (Γ : Ctx) : Prop :=
  ∀ (y : VarSymb) (X : VarType), Γ.wit y = some X → Step.levels (VarSymb.step y .dia).path = d y.rt

omit [ModalSys] in
theorem witDepth_empty (d : Root → ℕ) : WitDepth d Ctx.empty := fun _ _ h => by cases h

omit [ModalSys] in
theorem witDepth_insert {d : Root → ℕ} {Γ : Ctx} (h : WitDepth d Γ) {r : Root}
    (hr : Γ.RootFresh r) (T : VarType) : WitDepth (Function.update d r 0) (Γ.insert r T) := by
  intro y X hy
  have hrt : y.rt ≠ r := fun he => by
    change Γ.wit y = some X at hy
    rw [hr.wit y he] at hy
    cases hy
  rw [Function.update_of_ne hrt]
  exact h y X hy

theorem witDepth_boxIn {d : Root → ℕ} {Γ : Ctx} (h : LevelDepth d Γ) :
    WitDepth (fun r => d r + 1) Γ.boxIn := by
  intro y X hy
  obtain ⟨_, -, hu⟩ := Ctx.boxIn_wit.mp hy
  rw [Step.levels_step_of_level rfl, h y _ hu]

theorem witDepth_diaIn {d : Root → ℕ} {Γ : Ctx} (h : LevelDepth d Γ) (x : VarSymb) :
    WitDepth (fun r => d r + 1) (Γ.diaIn x) :=
  witDepth_boxIn (Γ := Γ) h

theorem witDepth_mono {d : Root → ℕ} {Γ Γ' : Ctx} (hle : Γ.Le Γ') (h : WitDepth d Γ') :
    WitDepth d Γ := fun y X hy => h y X (hle.wit y X hy)

omit [ModalSys] in
theorem witDepth_optIn {d : Root → ℕ} {Γ : Ctx} (h : WitDepth d Γ) (y : VarSymb) :
    WitDepth d (Γ.optIn y) := h

/-- ⭐The view of a witness keeps the view depth: its content is at the witness's depth. -/
theorem levelDepth_optIn {d : Root → ℕ} {Γ : Ctx} (h : LevelDepth d Γ) (hw : WitDepth d Γ)
    (y : VarSymb) : LevelDepth d (Γ.optIn y) := by
  intro v
  induction v with
  | root r =>
      intro T hv
      rw [show (Γ.optIn y).ref (.root r) = Γ (.root r) from
        Ctx.optIn_ne (fun he => by cases he)] at hv
      exact h _ T hv
  | step v s ih =>
      intro T hv
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ v hs] at hv
        cases hU : (Γ.optIn y).ref v with
        | none => rw [hU] at hv; cases hv
        | some U =>
            rw [Step.levels_step_of_proj (Step.isProj_of_isStruct hs)]
            exact ih U hU
      · rw [Ctx.ref_step_nonproj _ v hs] at hv
        by_cases hc : VarSymb.step v s = .step y .dia
        · rw [hc] at hv ⊢
          cases hX : Γ.wit y with
          | some X => exact hw y X hX
          | none =>
              rw [Ctx.optIn_content_none hX] at hv
              exact h _ T ((Ctx.ref_step_nonproj Γ y (by decide)).trans hv)
        · rw [Ctx.optIn_ne hc] at hv
          exact h _ T ((Ctx.ref_step_nonproj Γ v hs).trans hv)

/-- The identity view keeps the view depth: its content is at its possible object's depth. -/
theorem levelDepth_optInT {d : Root → ℕ} {Γ : Ctx} (h : LevelDepth d Γ) (y : VarSymb) :
    LevelDepth d (Γ.optInT y) := by
  intro v
  induction v with
  | root r =>
      intro T hv
      rw [show (Γ.optInT y).ref (.root r) = Γ (.root r) from
        Ctx.optInT_ne (fun he => by cases he)] at hv
      exact h _ T hv
  | step v s ih =>
      intro T hv
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ v hs] at hv
        cases hU : (Γ.optInT y).ref v with
        | none => rw [hU] at hv; cases hv
        | some U =>
            rw [Step.levels_step_of_proj (Step.isProj_of_isStruct hs)]
            exact ih U hU
      · rw [Ctx.ref_step_nonproj _ v hs] at hv
        by_cases hc : VarSymb.step v s = .step y .at
        · rw [hc] at hv ⊢
          cases hX : Γ.witT y with
          | some X =>
              rw [Step.levels_step_of_proj rfl]
              exact h y _ (Ctx.witT_spec hX).2.2
          | none =>
              rw [Ctx.optInT_content_none hX] at hv
              exact h _ T ((Ctx.ref_step_nonproj Γ y (by decide)).trans hv)
        · rw [Ctx.optInT_ne hc] at hv
          exact h _ T ((Ctx.ref_step_nonproj Γ v hs).trans hv)

theorem witDepth_optInT {d : Root → ℕ} {Γ : Ctx} (h : WitDepth d Γ) (y : VarSymb) :
    WitDepth d (Γ.optInT y) := h

/-- A witness declared at a fresh root sits one level out, as a `□` view's witnesses do: its root
    has depth one, its content's. -/
theorem levelDepth_addWit {d : Root → ℕ} {Γ : Ctx} (h : LevelDepth d Γ) {u : ℕ}
    (hu : Γ.RootFresh (.free u)) (X : VarType) :
    LevelDepth (Function.update d (.free u) 1) (Γ.addWit u X) := by
  intro v S hv
  rw [Ctx.addWit_ref] at hv
  have hrt : v.rt ≠ .free u := fun he => by
    rw [Ctx.ref_none_of_rootFresh hu.ty v he] at hv; cases hv
  rw [Function.update_of_ne hrt]
  exact h v S hv

theorem witDepth_addWit {d : Root → ℕ} {Γ : Ctx} (h : WitDepth d Γ) {u : ℕ}
    (hu : Γ.RootFresh (.free u)) (X : VarType) :
    WitDepth (Function.update d (.free u) 1) (Γ.addWit u X) := by
  intro y Y hy
  rcases Ctx.addWit_wit hy with hy' | ⟨rfl, -⟩
  · have hrt : y.rt ≠ .free u := fun he => by rw [hu.wit y he] at hy'; cases hy'
    rw [Function.update_of_ne hrt]
    exact h y Y hy'
  · exact (Function.update_self (Root.free u) 1 d).symm

end Ctx

/-- ⭐**A presentation has a depth assignment**, by induction on how it is built: the empty context
    takes any, a fresh declaration starts its root at zero, and a view raises every depth by one.
    This is the whole content of "an address belongs to one view depth" — and it is read off the
    naming discipline the user already owes (`CtxExpr.Fresh`), not assumed. -/
theorem CtxExpr.levelDepthU : ∀ (e : CtxExpr), e.Fresh → ModalSys.upOn = false →
    ∃ d : Root → ℕ, Ctx.LevelDepth d e.denote ∧ Ctx.WitDepth d e.denote
  | .empty, _, _ => ⟨fun _ => 0, Ctx.levelDepth_empty _, Ctx.witDepth_empty _⟩
  | .insertFree e u T, hf, hU => by
      obtain ⟨d, hd, hw⟩ := CtxExpr.levelDepthU e hf.1 hU
      exact ⟨Function.update d (.free u) 0, Ctx.levelDepth_insert hd hf.2 T,
        Ctx.witDepth_insert hw hf.2 T⟩
  | .boxIn e, hf, hU => by
      obtain ⟨d, hd, -⟩ := CtxExpr.levelDepthU e hf hU
      exact ⟨fun r => d r + 1, Ctx.levelDepth_boxIn hd, Ctx.witDepth_boxIn hd⟩
  | .diaIn e x, hf, hU => by
      obtain ⟨d, hd, -⟩ := CtxExpr.levelDepthU e hf hU
      exact ⟨fun r => d r + 1, Ctx.levelDepth_diaIn hd x, Ctx.witDepth_diaIn hd x⟩
  | .optIn e .arrow y, hf, hU => by
      obtain ⟨d, hd, hw⟩ := CtxExpr.levelDepthU e hf hU
      exact ⟨d, Ctx.levelDepth_optIn hd hw y, Ctx.witDepth_optIn hw y⟩
  | .optIn e .ident y, hf, hU => by
      obtain ⟨d, hd, hw⟩ := CtxExpr.levelDepthU e hf hU
      exact ⟨d, Ctx.levelDepth_optInT hd y, Ctx.witDepth_optInT hw y⟩
  | .witAt e u X, hf, hU => by
      obtain ⟨d, hd, hw⟩ := CtxExpr.levelDepthU e hf.1 hU
      exact ⟨Function.update d (.free u) 1, Ctx.levelDepth_addWit hd hf.2 X,
        Ctx.witDepth_addWit hw hf.2 X⟩
  | .up _, hf, hU => absurd hf.2 (by rw [hU]; decide)

/-- A presentation has a depth assignment while `⇑` is off: an up view's back entries sit one level
    below their home's addresses under the same roots (docs §12.67, `CtxExpr.up`). -/
theorem CtxExpr.levelDepth (e : CtxExpr) (hf : e.Fresh)
    (hU : ModalSys.upOn = false := by exact ModalSys.upOn_false) :
    ∃ d : Root → ℕ, Ctx.LevelDepth d e.denote ∧ Ctx.WitDepth d e.denote :=
  CtxExpr.levelDepthU e hf hU

/-- ⭐**So a presented context never names an address at two view depths.**  This is what the
    abstraction of a `◇` view at an arbitrary address needs, and it comes from the presentation
    rather than from a side condition (§2d, §9). -/
theorem Ctx.Presented.viewFresh {Γ : Ctx} (h : Γ.Presented)
    (hU : ModalSys.upOn = false := by exact ModalSys.upOn_false) : Γ.ViewFresh := by
  obtain ⟨d, hd, -⟩ := h.expr.levelDepth h.fresh hU
  rw [← h.denote_eq] at *
  exact hd.viewFresh

namespace Ctx

/-- ⭐The same off a presentation: nothing below a declared address's level step is declared. -/
theorem Presented.not_below {Γ : Ctx} (h : Γ.Presented) {x : VarSymb} {X : VarType}
    (hx : Γ.ref x = some X) {s : Step} (hs : s.isProj = false) (p : List Step)
    (hU : ModalSys.upOn = false := by exact ModalSys.upOn_false) :
    Γ.ref ((VarSymb.step x s).ext p) = none := by
  obtain ⟨d, hd, -⟩ := h.expr.levelDepth h.fresh hU
  rw [← h.denote_eq] at *
  exact hd.not_below hx hs p

/-- The two readings the generalised abstraction consumes: a declared address is not itself a view
    entry, and no prefix of one is either. -/
theorem ViewFresh.not_boxIn {Γ : Ctx} (h : Γ.ViewFresh) {v : VarSymb} {T : VarType}
    (hv : Γ.ref v = some T) : Γ.boxIn.ref v = none := by
  cases hb : Γ.boxIn.ref v with
  | none => rfl
  | some U =>
      exfalso
      have hnone := h v [] (by rw [hb]; exact fun hcon => by cases hcon)
      rw [show VarSymb.ext v [] = v from rfl, hv] at hnone
      cases hnone

theorem ViewFresh.not_prefix {Γ : Ctx} (h : Γ.ViewFresh) {v w : VarSymb} {T : VarType}
    (p : List Step) (hvw : w = v.ext p) (hw : Γ.ref w = some T) : Γ.boxIn.ref v = none := by
  cases hb : Γ.boxIn.ref v with
  | none => rfl
  | some U =>
      exfalso
      have hnone := h v p (by rw [hb]; exact fun hcon => by cases hcon)
      rw [← hvw, hw] at hnone
      cases hnone

end Ctx

end V12M
