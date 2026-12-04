import QML.QML_v13_CanonLaws

/-!
# QML v13 — the canonical environment

Spec §5.17.  The canonical environment sends each position of the limit tree to itself (`wd`), and
each root that is a value somewhere in the limit (a declared root, an opened witness root) to the
object of its address (`rootObj`).  ⭐Every typed address then has the object of its address
(`get_ref`): `□`'s step is `boxAt_eta`, `◇`'s is `diaAt_eta`, at a world where the witness is
opened.  A witness is present just where it is opened at some stage (`get_wit`), and the
environment fits every tree of the limit (`env_fits`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)} {H : Henk g S}

/-! ## Worlds -/

variable (g) in
open Classical in
/-- ⭐**The world of a position**: itself, where the limit has it. -/
noncomputable def wd (p : Pos) : g.World :=
  if h : ∃ n, (g.L n).Has p then ⟨p, h⟩ else ⟨g.root, 0, g.has⟩

theorem wd_eq {n : ℕ} {p : Pos} (h : (g.L n).Has p) : wd g p = ⟨p, n, h⟩ := dif_pos ⟨n, h⟩

theorem wd_pos {n : ℕ} {p : Pos} (h : (g.L n).Has p) : (wd g p).1 = p := by rw [wd_eq h]

theorem wd_world (w : g.World) : wd g w.1 = w := by
  obtain ⟨p, n, h⟩ := w
  exact wd_eq h

theorem wd_has {n : ℕ} {p : Pos} (h : (g.L n).Has p) : (g.L n).Has (wd g p).1 := by
  rw [wd_pos h]; exact h

/-- An object moved to an equal world. -/
theorem val_world {w w' : g.World} (e : w = w') (T : VarType) {n : ℕ} {h : (g.L n).Has w.1}
    {h' : (g.L n).Has w'.1} (t : Term σ (g.cx n w.1 h).toView T)
    (hi : (g.cx n w.1 h).toView.Inc (g.cx n w'.1 h').toView) :
    (⟨w, T, val H w T t⟩ : (cframe H).Obj) = ⟨w', T, val H w' T (Term.wk hi t)⟩ := by
  subst e
  rw [Term.wk_self]

/-- An address's object does not depend on the stage. -/
theorem val_eta_stage (w : g.World) (T : VarType) (v : VarSymb) {n m : ℕ} {h : (g.L n).Has w.1}
    {h' : (g.L m).Has w.1} (hv : (g.cx n w.1 h).toView.Ty v T)
    (hv' : (g.cx m w.1 h').toView.Ty v T) :
    val H w T (Term.eta T v hv) = val H w T (Term.eta T v hv') := by
  have hk := Grow.has_up (Nat.le_max_left n m) h
  rw [← val_wk w T (Nat.le_max_left n m) (h' := hk), ← val_wk w T (Nat.le_max_right n m) (h' := hk),
    Term.wk, Term.wk, Term.move_eta, Term.move_eta]

/-- An address's object at an equal world. -/
theorem val_eta_world {w w' : g.World} (e : w = w') (T : VarType) (v : VarSymb) {n : ℕ}
    {h : (g.L n).Has w.1} {h' : (g.L n).Has w'.1} (hv : (g.cx n w.1 h).toView.Ty v T)
    (hv' : (g.cx n w'.1 h').toView.Ty v T) :
    (⟨w, T, val H w T (Term.eta T v hv)⟩ : (cframe H).Obj) =
      ⟨w', T, val H w' T (Term.eta T v hv')⟩ := by
  rw [val_world e T _ ⟨Tree.Le.refl _, congrArg Subtype.val e⟩, wk_eta]

/-! ## Roots -/

variable (H) in
open Classical in
/-- ⭐**A root's object**: its address's, where it is a value in the limit. -/
noncomputable def rootObj (r : Root) : Option (cframe H).Obj :=
  if h : ∃ n T, (g.L n).Ref (.root r) T then
    some ⟨wd g r.pos, _, val H (wd g r.pos) h.choose_spec.choose (n := h.choose)
      (h := wd_has h.choose_spec.choose_spec.all) (Term.eta _ (.root r)
        ⟨(wd_pos h.choose_spec.choose_spec.all).symm, h.choose_spec.choose_spec⟩)⟩
  else none

theorem rootObj_eq {r : Root} {n : ℕ} {T : VarType} (hv : (g.L n).Ref (.root r) T)
    (w : g.World) (hw : r.pos = w.1) (h : (g.L n).Has w.1) :
    rootObj H r = some ⟨w, T, val H w T (n := n) (h := h) (Term.eta T (.root r) ⟨hw, hv⟩)⟩ := by
  have key : ∀ m T' (hv' : (g.L m).Ref (.root r) T'),
      (⟨wd g r.pos, T', val H (wd g r.pos) T' (n := m) (h := wd_has hv'.all)
        (Term.eta T' (.root r) ⟨(wd_pos hv'.all).symm, hv'⟩)⟩ : (cframe H).Obj) =
        ⟨w, T, val H w T (n := n) (h := h) (Term.eta T (.root r) ⟨hw, hv⟩)⟩ := by
    intro m T' hv'
    obtain rfl : T = T' := Tree.Ref.unique ((g.mono (Nat.le_max_right m n)).ref hv)
      ((g.mono (Nat.le_max_left m n)).ref hv')
    have e : wd g r.pos = w := by rw [hw]; exact wd_world w
    rw [val_eta_world (H := H) e T (.root r) (n := m) (h' := hw ▸ hv'.all) _ ⟨hw, hv'⟩,
      val_eta_stage]
  have hex : ∃ n T, (g.L n).Ref (.root r) T := ⟨n, T, hv⟩
  rw [rootObj, dif_pos hex]
  exact congrArg some (key _ _ hex.choose_spec.choose_spec)

variable (H) in
/-- ⭐⭐**The canonical environment.** -/
noncomputable def env : Env (cmodel H) := ⟨wd g, rootObj H⟩

/-! ## Addresses -/

theorem env_world (w : g.World) : (env H).world w.1 = w := wd_world w

/-- ⭐**Every typed address has the object of its address.** -/
theorem get_ref : ∀ (v : VarSymb) {n : ℕ} {T : VarType} (hv : (g.L n).Ref v T) (w : g.World)
    (hw : v.pos = w.1) (h : (g.L n).Has w.1),
    (env H).get v = some ⟨w, T, val H w T (n := n) (h := h) (Term.eta T v ⟨hw, hv⟩)⟩
  | .root r, _, _, hv, w, hw, h => rootObj_eq hv w hw h
  | .step u .fst, _, _, hv, w, hw, h => by
      obtain ⟨B, hu⟩ := id hv
      rw [Env.get_step, get_ref u hu w hw h, Option.bind_some]
      rfl
  | .step u .snd, _, _, hv, w, hw, h => by
      obtain ⟨A, hu⟩ := id hv
      rw [Env.get_step, get_ref u hu w hw h, Option.bind_some]
      rfl
  | .step u (.box l), n, T, hv, w, hw, h => by
      have hup := hv.1.all.pos
      rw [Env.get_step, get_ref u hv.1 (wd g u.pos) (wd_pos hup).symm (wd_has hup),
        Option.bind_some]
      have hl : l = w.1 := hw
      have ew : (env H).world (Step.to u.pos (.box l)) = w := by
        change wd g l = w
        rw [hl]
        exact wd_world w
      have ha' : (g.L n).Arrow (wd g u.pos).1 w.1 := by rw [wd_pos hup, ← hl]; exact hv.2
      have har : (g.L n).Arrow u.pos w.1 := hl ▸ hv.2
      have hty : (g.cx n (wd g u.pos).1 (wd_has hup)).toView.Ty u (.VTypeBox T) :=
        ⟨(wd_pos hup).symm, hv.1⟩
      rw [ew]
      refine ((cmodel H).stepObj_box (d := l) (ob (Term.eta (σ := σ) _ u hty))
        (⟨n, ha'⟩ : Acc g _ _)).trans ?_
      change some (⟨w, T, necVal H (ob _) (⟨n, ha'⟩ : Acc g _ _)⟩ : (cframe H).Obj) = _
      rw [necVal_ob _ _ (le_refl n) h ha',
        boxAt_eta _ _ _ _ (⟨rfl, hv.1, har⟩ : (g.cx n w.1 h).toView.Ty (.step u (.box w.1)) T)]
      exact congrArg (fun x => some (⟨w, T, x⟩ : (cframe H).Obj))
        (congrArg (val H w T) (Term.eta_congr T (by rw [hl]) _ _))
  | .step u (.dia l), n, T, hv, w, hw, h => by
      have hup := hv.1.all.pos
      rw [Env.get_step, get_ref u hv.1 (wd g u.pos) (wd_pos hup).symm (wd_has hup),
        Option.bind_some]
      have hl : l = w.1 := hw
      have ew : (env H).world (Step.to u.pos (.dia l)) = w := by
        change wd g l = w
        rw [hl]
        exact wd_world w
      have ha' : (g.L n).Arrow (wd g u.pos).1 w.1 := by rw [wd_pos hup, ← hl]; exact hv.2.1
      have hty : (g.cx n (wd g u.pos).1 (wd_has hup)).toView.Ty u (.VTypeDia T) :=
        ⟨(wd_pos hup).symm, hv.1⟩
      have ho' : (g.L n).Opened (diaY (Term.eta (σ := σ) (.VTypeDia T) u hty) w.1) := by
        rw [diaY_eta, ← hl]; exact hv.2.2
      have hP : posExt g S (v := w.1) (ob (Term.eta (σ := σ) (.VTypeDia T) u hty)) :=
        (posExt_ob _ (le_refl n) h ha').mpr (Holds.thm (Grow.cx_lim h)
          (.optx_intro (Γ := g.cx n w.1 h) (diaY_wit (le_refl n) h ha' _) ho' .top_intro))
      rw [ew]
      refine ((cmodel H).stepObj_dia_pos (d := l) (ob (Term.eta (σ := σ) _ u hty)) hP).trans ?_
      change some (⟨w, T, posVal H (ob _) hP⟩ : (cframe H).Obj) = _
      have har : (g.L n).Arrow u.pos w.1 := hl ▸ hv.2.1
      have hop : (g.L n).Opened (.step u (.dia w.1)) := hl ▸ hv.2.2
      rw [posVal_ob _ hP (le_refl n) h ha' ho', diaAt_eta (le_refl n) h ha' hty ho'
        (⟨rfl, hv.1, har, hop⟩ : (g.cx n w.1 h).toView.Ty (.step u (.dia w.1)) T)]
      exact congrArg (fun x => some (⟨w, T, x⟩ : (cframe H).Obj))
        (congrArg (val H w T) (Term.eta_congr T (by rw [hl]) _ _))

/-- ⭐**A possible object is present just where its witness is opened**, at some stage. -/
theorem pres_iff_opened (H : Henk g S) {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w}
    (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : VarType}
    (t : Term σ (g.cx n w h).toView (.VTypeDia A)) :
    Pres g S hm hv ha t ↔ ∃ K, (g.L K).Opened (diaY t v) := by
  constructor
  · intro hp
    obtain ⟨K, -, ho⟩ := pres_opened H hm hv ha hp
    exact ⟨K, ho⟩
  · rintro ⟨K, ho⟩
    have l := Nat.le_max_right K m
    have hv' := Grow.has_up l hv
    have ha' := arrow_of_le l ha
    refine (pres_stage hm (hm.trans l) hv hv' ha ha' t).mpr ?_
    exact Holds.thm (Grow.cx_lim hv') (.optx_intro (Γ := g.cx _ v hv')
      (diaY_wit (hm.trans l) hv' ha' t) ((g.mono (Nat.le_max_left K m)).opened ho) .top_intro)

/-- ⭐**A witness is present just where it is opened**, at some stage. -/
theorem get_wit : ∀ (y : VarSymb) {n : ℕ} {X : VarType}, (g.L n).Wit y X →
    (((env H).get y).isSome ↔ ∃ m, (g.L m).Opened y)
  | .root r, n, X, hy => by
      change (rootObj H r).isSome ↔ _
      constructor
      · intro hs
        by_cases hex : ∃ m T, (g.L m).Ref (.root r) T
        · obtain ⟨m, T, hv⟩ := hex
          have hw' : (g.L (max m n)).entry r = some (.wit X) :=
            (g.mono (Nat.le_max_right m n)).entry hy
          rcases (g.mono (Nat.le_max_left m n)).ref hv with hd | ⟨-, ho⟩
          · cases hd.symm.trans hw'
          · exact ⟨_, ho⟩
        · rw [rootObj, dif_neg hex] at hs
          cases hs
      · rintro ⟨m, ho⟩
        have hw' : (g.L (max m n)).entry r = some (.wit X) :=
          (g.mono (Nat.le_max_right m n)).entry hy
        have hv : (g.L (max m n)).Ref (.root r) X :=
          Or.inr ⟨hw', (g.mono (Nat.le_max_left m n)).opened ho⟩
        rw [rootObj_eq hv (wd g r.pos) (wd_pos hv.all).symm (wd_has hv.all)]
        rfl
  | .step u (.dia l), n, X, hy => by
      have hup := hy.1.all.pos
      have hl : (g.L n).Has l := hy.2.has.2
      have ha' : (g.L n).Arrow (wd g u.pos).1 (wd g l).1 := by
        rw [wd_pos hup, wd_pos hl]; exact hy.2
      have hty : (g.cx n (wd g u.pos).1 (wd_has hup)).toView.Ty u (.VTypeDia X) :=
        ⟨(wd_pos hup).symm, hy.1⟩
      rw [Env.get_step, get_ref u hy.1 (wd g u.pos) (wd_pos hup).symm (wd_has hup),
        Option.bind_some]
      change ((cmodel H).stepObj (wd g l)
        ⟨wd g u.pos, .VTypeDia X, ob (Term.eta (σ := σ) _ u hty)⟩ (.dia l)).isSome ↔ _
      have key : posExt g S (v := (wd g l).1) (ob (Term.eta (σ := σ) (.VTypeDia X) u hty)) ↔
          ∃ m, (g.L m).Opened (.step u (.dia l)) := by
        rw [posExt_ob _ (le_refl n) (wd_has hl) ha', pres_iff_opened H, diaY_eta hty, wd_pos hl]
      by_cases he : posExt g S (v := (wd g l).1) (ob (Term.eta (σ := σ) (.VTypeDia X) u hty))
      · rw [(cmodel H).stepObj_dia_pos _ he]
        exact ⟨fun _ => key.mp he, fun _ => rfl⟩
      · rw [(cmodel H).stepObj_dia_neg _ he]
        exact ⟨fun h => absurd h (by simp), fun h => absurd (key.mpr h) he⟩
  | .step _ .fst, _, _, hy => hy.elim
  | .step _ .snd, _, _, hy => hy.elim
  | .step _ (.box _), _, _, hy => hy.elim

/-- ⭐**The canonical environment fits every stage's tree.** -/
theorem env_fits (n : ℕ) : (env H).Fits (g.L n) where
  up p b hp hb := ⟨n, by rw [env, wd_pos hp, wd_pos hb]; exact .up hp hb⟩
  decl r T hr := by
    have hv : (g.L n).Ref (.root r) T := Or.inl hr
    exact ⟨_, rootObj_eq hv (wd g r.pos) (wd_pos hv.all).symm (wd_has hv.all)⟩
  wroot r X hr o ho := by
    change rootObj H r = some o at ho
    by_cases hex : ∃ m T, (g.L m).Ref (.root r) T
    · obtain ⟨m, T, hv⟩ := hex
      have hv' := (g.mono (Nat.le_max_left m n)).ref hv
      obtain rfl : X = T := Tree.Wit.unique_ref (y := .root r)
        ((g.mono (Nat.le_max_right m n)).entry hr) hv'
      rw [rootObj_eq hv' (wd g r.pos) (wd_pos hv'.all).symm (wd_has hv'.all)] at ho
      cases ho
      exact ⟨_, rfl⟩
    · rw [rootObj, dif_neg hex] at ho
      cases ho
  opened y hy := by
    obtain ⟨X, hX⟩ := (g.C n).good.wit hy
    exact (get_wit y hX).mpr ⟨n, hy⟩

/-! ## Values of terms -/

/-- Into `□`, at a world: the pushed environment is the pulled-back one, its new position sent
    where that world is. -/
theorem push_agree {M : Model.{0} σ} (η : Env M) (ρ : Pos → Pos) {V : View} (f : Bool) {l : Pos}
    {v : M.frame.W} (hv : η.world l = v) :
    Env.Agree (V.push f).tree ((η.pull ρ).push V.new v) (η.pull (upd ρ V.new l)) := by
  refine ⟨fun p hp => ?_, fun r hr => ?_⟩
  · simp only [Env.pull, Env.push]
    by_cases e : p = V.new
    · rw [if_pos e, e, upd_self]; exact hv.symm
    · rw [if_neg e, upd_ne e]
  · have hn := V.ne_new (View.typed_push hr).has
    simp only [Env.pull, Env.push]
    rw [if_neg hn, upd_ne hn]

theorem Spine.ofFn_cons_fill {V : View} {k : ℕ} (a : Term σ V .Var) (ss : Fin k → Term σ V .Var)
    (f : Func σ V (k + 1)) :
    (Spine.ofFn (Fin.cons a ss : Fin (k + 1) → Term σ V .Var)).fill f =
      (Spine.ofFn ss).fill (.eval f a) := by
  simp only [Spine.ofFn, Spine.fill, Fin.cons_zero, Fin.cons_succ]

/-- The new branch sent to `v`, after the move of the rest. -/
theorem upd_after {V W : View} {ρ : Pos → Pos} (M : V.Moves ρ W) {f : Bool} (v : Pos) :
    ∀ p, (V.push f).tree.Has p →
      upd ρ V.new v p = upd (fun p => p) W.new v (upd ρ V.new W.new p) := fun p hp => by
  rcases Tree.has_add hp with rfl | hp
  · rw [upd_self, upd_self, upd_self]
  · have hn : ρ p ≠ W.new := fun e => W.not_has_new (e ▸ M.tree.has hp)
    rw [upd_ne (V.ne_new hp), upd_ne (V.ne_new hp), upd_ne hn]

mutual
  /-- ⭐**A function application's value**, along a move into a stage. -/
  theorem Func.interp_canon {V : View} {k : ℕ} :
      (f : Func σ V k) → {ρ : Pos → Pos} → {n : ℕ} → {w : g.World} → {h : (g.L n).Has w.1} →
      (M : V.Moves ρ (g.cx n w.1 h).toView) →
      ∃ G : (Fin k → Obj (σ := σ) g S w.1 .Var) → Obj (σ := σ) g S w.1 .Var,
        Func.interp ((env H).pull ρ) f = some ⟨w, G⟩ ∧
        ∀ ss : Fin k → Term σ (g.cx n w.1 h).toView .Var,
          G (fun i => ob (ss i)) = ob (.func ((Spine.ofFn ss).fill (Func.move M f)))
    | .F f, ρ, n, w, h, M => by
        obtain ⟨f, rfl⟩ := f
        refine ⟨fun args => funcObj w f args, ?_, fun ss => funcObj_ob w f ss⟩
        have e : ((env H).pull ρ).world V.focus = w := by
          change wd g (ρ V.focus) = w; rw [← M.focus]; exact wd_world w
        simp only [Func.interp]
        rw [e]
        rfl
    | .eval f t, ρ, n, w, h, M => by
        obtain ⟨G, hG, hss⟩ := Func.interp_canon f M
        refine ⟨fun args => G (Fin.cons (ob (Term.move M t)) args), ?_, fun ss => ?_⟩
        · simp only [Func.interp, hG, Option.bind_some, Term.interp_canon t M]
          change ((Frame.Obj.as w .Var (⟨w, .Var, ob (Term.move M t)⟩ : (cframe H).Obj)).map _) = _
          rw [Frame.Obj.as_mk, Option.map_some]
          rfl
        · have := hss (Fin.cons (Term.move M t) ss)
          have e : (fun i => ob (S := S) ((Fin.cons (Term.move M t) ss :
              Fin (k + 1) → Term σ (g.cx n w.1 h).toView .Var) i)) =
              Fin.cons (ob (Term.move M t)) (fun i => ob (ss i)) := by
            funext i
            refine Fin.cases ?_ (fun i => ?_) i
            · simp only [Fin.cons_zero]
            · simp only [Fin.cons_succ]
          rw [e, Spine.ofFn_cons_fill] at this
          exact this

  /-- ⭐**A term's value**, along a move into a stage: the object of the moved term. -/
  theorem Term.interp_canon {V : View} {T : VarType} :
      (t : Term σ V T) → {ρ : Pos → Pos} → {n : ℕ} → {w : g.World} → {h : (g.L n).Has w.1} →
      (M : V.Moves ρ (g.cx n w.1 h).toView) →
      Term.interp ((env H).pull ρ) t = some ⟨w, T, val H w T (Term.move M t)⟩
    | .var v hv, ρ, n, w, h, M => by
        simp only [Term.interp]
        rw [← Env.get_move, get_ref (v.move ρ) (M.ty hv).2 w (M.ty hv).1 h]
        rfl
    | .func f, ρ, n, w, h, M => by
        obtain ⟨G, hG, hss⟩ := Func.interp_canon f M
        simp only [Term.interp, hG, Option.map_some]
        have e : (Fin.elim0 : Fin 0 → Obj (σ := σ) g S w.1 .Var) =
            fun i => ob (Fin.elim0 i : Term σ (g.cx n w.1 h).toView .Var) :=
          funext fun i => i.elim0
        rw [e, hss]
        rfl
    | .unit, ρ, n, w, h, M => by
        have e : ((env H).pull ρ).world V.focus = w := by
          change wd g (ρ V.focus) = w; rw [← M.focus]; exact wd_world w
        simp only [Term.interp]
        rw [e]
        rfl
    | .pair s t, ρ, n, w, h, M => by
        simp only [Term.interp, Term.interp_canon s M, Term.interp_canon t M, Option.bind_some,
          Frame.Obj.pair, Frame.Obj.as_mk, Option.map_some]
        rfl
    | .boxtm (A := A) t, ρ, n, w, h, M => by
        have e : ((env H).pull ρ).world V.focus = w := by
          change wd g (ρ V.focus) = w; rw [← M.focus]; exact wd_world w
        simp only [Term.interp]
        rw [e]
        refine (cmodel H).boxVal_eq (ob (Term.move M (.boxtm t))) fun v hv => ?_
        obtain ⟨K, hK, ha⟩ := hv.at_stage n
        have M' : (V.push true).Moves (upd ρ V.new v.1) (g.cx K v.1 ha.has.2).toView :=
          View.Moves.fresh (V' := (g.cx K v.1 ha.has.2).toView) (f := true)
            (M.tree.trans_le (g.mono hK)) (by rw [← M.focus]; exact ha)
            (fun e => absurd e (by decide))
        rw [Term.interp_agree (push_agree (env H) ρ (V := V) true (env_world v)) t,
          Term.interp_canon t M']
        change _ = some (⟨v, A, necVal H (ob (Term.move M (.boxtm t))) hv⟩ : (cframe H).Obj)
        rw [necVal_ob hv _ hK ha.has.2 ha]
        refine congrArg (fun x => some (⟨v, A, x⟩ : (cframe H).Obj)) ?_
        unfold boxAt
        change val H v A (Term.move M' t) = val H v A (Term.move _ (Term.move _ t))
        rw [Term.move_comp]
        exact val_move v A _ _ (upd_after M v.1) t
    | .diatm (A := A) y hy t, ρ, n, w, h, M => by
        have e : ((env H).pull ρ).world V.focus = w := by
          change wd g (ρ V.focus) = w; rw [← M.focus]; exact wd_world w
        simp only [Term.interp]
        rw [e]
        have hy₁ : ∃ X, (V.push true).Wit y X := View.Poss.wit hy
        have ey : ∀ v : Pos, diaY (Term.move M (.diatm y hy t)) v = y.move (upd ρ V.new v) :=
          fun v => by
            change (y.move _).move _ = _
            rw [VarSymb.move_move]
            obtain ⟨X, hX⟩ := hy₁
            exact VarSymb.move_congr (hX.2.all.imp fun p hp => (upd_after M v p hp).symm)
        have stage : ∀ (v : g.World) {K : ℕ} (hK : n ≤ K) (ha : (g.L K).Arrow w.1 v.1),
            (V.push true).Moves (upd ρ V.new v.1) (g.cx K v.1 ha.has.2).toView :=
          fun v K hK ha => View.Moves.fresh (V' := (g.cx K v.1 ha.has.2).toView) (f := true)
            (M.tree.trans_le (g.mono hK)) (by rw [← M.focus]; exact ha)
            (fun e => absurd e (by decide))
        have present : ∀ v : g.World, Acc g w.1 v.1 →
            (posExt g S (v := v.1) (ob (Term.move M (.diatm y hy t))) ↔
              ((((env H).pull ρ).push V.new v).get y).isSome) := fun v hv => by
          obtain ⟨K, hK, ha⟩ := hv.at_stage n
          obtain ⟨X, hX⟩ := hy₁
          rw [Env.get_agree_wit (push_agree (env H) ρ (V := V) true (env_world v)) hX.2,
            ← Env.get_move, get_wit _ ((stage v hK ha).wit hX).2, posExt_ob _ hK ha.has.2 ha,
            pres_iff_opened H, ey]
        refine (cmodel H).diaVal_eq (ob (Term.move M (.diatm y hy t))) (fun v => ?_)
          (fun v hp => ?_)
        · exact ⟨fun hp => ⟨posExt_acc hp, (present v (posExt_acc hp)).mp hp⟩,
            fun ⟨hv, hs⟩ => (present v hv).mpr hs⟩
        · obtain ⟨K, -, hK, hv, ha, ho⟩ := opened_stage H hp n
          have M' := stage v hK ha
          have hy₂ : ∃ X, (g.cx K v.1 hv).toView.Wit (y.move (upd ρ V.new v.1)) X :=
            hy₁.imp fun _ h => M'.wit h
          have ho₂ : (g.L K).Opened (y.move (upd ρ V.new v.1)) := by rw [← ey]; exact ho
          have M'' : (V.pushW y hy).Moves (upd ρ V.new v.1) (g.cx K v.1 hv).toView :=
            (M'.openW y hy₁ hy₂).trans_le (Ctx.openW_le (Γ := g.cx K v.1 hv) hy₂ ho₂).view
          rw [Term.interp_agree ((push_agree (env H) ρ (V := V) true (env_world v)).openW y hy₁) t,
            Term.interp_canon t M'']
          change _ = some (⟨v, A, posVal H (ob (Term.move M (.diatm y hy t))) hp⟩ :
            (cframe H).Obj)
          rw [posVal_ob _ hp hK hv ha ho]
          refine congrArg (fun x => some (⟨v, A, x⟩ : (cframe H).Obj)) ?_
          unfold diaAt
          change val H v A (Term.move M'' t) = val H v A (Term.move _ (Term.move _ t))
          rw [Term.move_comp]
          exact val_move v A _ _ (fun p hp => upd_after M v.1 p (View.has_openW hp)) t
end

end Canon

end V13
