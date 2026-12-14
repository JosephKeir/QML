import QML.QML_v14_CanonClosed

/-!
# QML v14 — the canonical environment

`docs/v14-plan.md` §7.2g, as V13's `QML_v13_CanonEnv`.  The canonical environment sends each
position to its world (`wd`) and each root declared in the limit to its η-expansion's object
(`rootObj`).  ⭐Every typed address then has its η-expansion's object (`get_ref`): a `ν`-family's
value at a successor is the graft (`Term.graft_eta`), a possible object's content the opened one
(`Term.diaAt_eta`), where presence is openness.  The environment fits every stage (`env_fits`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## η-expansions, grafted and opened -/

/-- An address applied at a successor, η-expanded: the graft of its η-expansion. -/
theorem Term.graft_eta {V : View} {B : Ty} (w : Addr) (h : V.Ty w (.nu B))
    (hT : V.tree.WfTy V.focus (.nu B)) {l : Pos} (ha : V.tree.Arrow V.focus l)
    (h' : V.Ty (.step w (.app (.free l))) (B.inst 0 l))
    (hT' : V.tree.WfTy V.focus (B.inst 0 l)) :
    (Term.eta (σ := σ) (.nu B) w h hT).graft ha =
      Term.eta (B.inst 0 l) (.step w (.app (.free l))) h' hT' := by
  have hs := V.good.ref h.2
  have hB := hT.nu_inv V.bd (V.good.freshB (Nat.le_refl _)) true
  have M := V.graftMoves ha
  have ew : (Addr.step w (.app (.free V.c))).move (upd (fun q => q) V.c l) (fun r => r.name) =
      .step w (.app (.free l)) := by
    simp only [Addr.move, Step.move, WRef.move, upd_self]
    rw [Addr.move_fix (fun q hq => upd_ne (V.ne_newAt hq V.focus)) hs.1]
  refine eq_of_heq ((Term.graft_heq _ ha).trans ((Term.move_heq M rfl
    (Term.eta_nuBody w h hT)).trans ((Term.move_eta _ M _ _ hB (M.ty (View.ty_app h))
      (M.wfTy hB)).trans (Term.eta_heq (Ty.inst_c_move hs.2 l) ew _ _ _ _))))

/-- A possible address's content at `l`, η-expanded: the content of its η-expansion there. -/
theorem Term.diaAt_eta {V W : View} {A : Ty} (w : Addr) (h : V.Ty w (.dia A))
    (hT : V.tree.WfTy V.focus (.dia A)) {l : Pos} (hle : V.tree.Le W.tree)
    (ha : W.tree.Arrow V.focus l) (hW : W.focus = l)
    (ho : W.tree.Opened ((Term.eta (σ := σ) (.dia A) w h hT).diaY l))
    (h' : W.Ty (.step w (.dia (.free l))) (A.inst 0 l))
    (hT' : W.tree.WfTy W.focus (A.inst 0 l)) :
    (Term.eta (σ := σ) (.dia A) w h hT).diaAt hle ha hW ho =
      Term.eta (A.inst 0 l) (.step w (.dia (.free l))) h' hT' := by
  have hs := V.good.ref h.2
  have hA := (hT.dia_inv V.bd (V.good.freshB (Nat.le_refl _)) true).mono
    (Tree.le_openW V.child.tree (V.contC w))
  set t := Term.eta (σ := σ) (.dia A) w h hT
  have ev : V.diaBody t.diaHeld t.diaHeld_ty = V.diaBody w ⟨A, h⟩ :=
    View.diaBody_congr (Term.eta_diaHeld w h hT) _ _
  have M : (V.diaBody w ⟨A, h⟩).Moves (upd (fun q => q) V.c l) W (fun r => r.name) :=
    ev ▸ t.diaMoves hle ha hW ho
  have ew : (V.contC w).move (upd (fun q => q) V.c l) (fun r => r.name) =
      .step w (.dia (.free l)) := by
    rw [Canon.View.contC_move_upd h, Addr.move_id]
  refine eq_of_heq ((Term.diaAt_heq _ hle ha hW ho).trans ((Canon.Term.move_heq_view ev rfl
    (Term.eta_diaBodyTm w h hT) _ M).trans ((Term.move_eta _ M _ _ hA (M.ty (View.ty_contC h))
      (M.wfTy hA)).trans (Term.eta_heq (Ty.inst_c_move hs.2 l) ew _ _ _ _))))

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)} {hSer : Serial g}

/-! ## Addresses of a stage -/

/-- A typed address of a stage, at its position: its η-expansion. -/
noncomputable def etaAt {n : ℕ} {p : Pos} (h : (g.L n).Has p) {v : Addr} {T : Ty}
    (hp : v.pos = .free p) (hv : (g.L n).Ref v T) : Term σ (g.cx n p h).toView T :=
  Term.eta T v ⟨hp, hv⟩ (by have := (g.C n).good.wfTy_ref hv; rwa [hp] at this)

/-- A typed address's position is in the tree. -/
theorem pos_of_ref {L : Tree} {bd : ℕ} (hg : L.Good bd) {v : Addr} {T : Ty} (hv : L.Ref v T) :
    ∃ p, v.pos = .free p ∧ L.Has p := by
  have hs := (hg.ref hv).1
  suffices k : ∀ {v : Addr}, L.SuppAddr v → ∃ p, v.pos = .free p ∧ L.Has p from k hs
  intro v hv
  induction v with
  | root r => exact ⟨r.pos, rfl, hv.has⟩
  | step u s ih =>
      obtain ⟨p, hp, hpL⟩ := ih hv.1
      cases s with
      | fst => exact ⟨p, by simp only [Addr.pos, Step.to, hp], hpL⟩
      | snd => exact ⟨p, by simp only [Addr.pos, Step.to, hp], hpL⟩
      | app _ => exact ⟨p, by simp only [Addr.pos, Step.to, hp], hpL⟩
      | «at» w =>
          cases w with
          | free q => exact ⟨q, rfl, hv.2⟩
          | bnd i => exact absurd hv.2 (Nat.not_lt_zero i)
      | dia w =>
          cases w with
          | free q => exact ⟨q, rfl, hv.2⟩
          | bnd i => exact absurd hv.2 (Nat.not_lt_zero i)

/-- An address's η-expansion, weakened: the η-expansion. -/
theorem etaAt_wk {n m : ℕ} (hm : n ≤ m) {p : Pos} (h : (g.L n).Has p) (h' : (g.L m).Has p)
    {v : Addr} {T : Ty} (hp : v.pos = .free p) (hv : (g.L n).Ref v T) (hv' : (g.L m).Ref v T) :
    (etaAt (σ := σ) h hp hv).wk (Grow.cx_inc hm h h') = etaAt h' hp hv' := by
  have M := (Grow.cx_inc hm h h').moves.view
  have hT : (g.L n).WfTy p T := by have := (g.C n).good.wfTy_ref hv; rwa [hp] at this
  have hw' : (g.cx m p h').toView.Ty (v.move (fun q => q) (fun r => r.name))
      (T.move (fun q => q) (fun r => r.name)) := by
    rw [Addr.move_id, Ty.move_id]; exact ⟨hp, hv'⟩
  exact eq_of_heq ((Term.wk_heq _ _).trans ((Term.move_eta T M v ⟨hp, hv⟩ hT hw'
    (M.wfTy hT)).trans (Term.eta_heq (Ty.move_id T) (Addr.move_id v) _ _ _ _)))

/-- An address's object does not depend on the stage. -/
theorem tob_etaAt {n m : ℕ} {p : Pos} (h : (g.L n).Has p) (h' : (g.L m).Has p) {v : Addr}
    {T : Ty} (hp : v.pos = .free p) (hv : (g.L n).Ref v T) (hv' : (g.L m).Ref v T) :
    tob (S := S) (hSer := hSer) (etaAt (σ := σ) h hp hv) = tob (etaAt (σ := σ) h' hp hv') := by
  have l₁ := Nat.le_max_left n m
  have l₂ := Nat.le_max_right n m
  have hk := Grow.has_up l₁ h
  have hvk := (g.mono l₁).ref hv
  rw [← tob_wk l₁ (h' := hk), ← tob_wk l₂ (h' := hk), etaAt_wk l₁ h hk hp hv hvk,
    etaAt_wk l₂ h' hk hp hv' hvk]

/-! ## The environment -/

variable (S) (hSer) in
open Classical in
/-- ⭐**A root's object**: its η-expansion's, where it is declared in the limit. -/
noncomputable def rootObj (r : Root) : Option (frame g S hSer).Obj :=
  if h : ∃ n T, (g.L n).entry r = some T then
    some (tob (S := S) (hSer := hSer) (etaAt (σ := σ) (Tree.HasRoot.has (L := g.L h.choose)
      ⟨_, h.choose_spec.choose_spec⟩) (v := .root r) rfl h.choose_spec.choose_spec))
  else none

theorem rootObj_eq {r : Root} {n : ℕ} {T : Ty} (hr : (g.L n).entry r = some T) :
    rootObj S hSer r = some (tob (S := S) (hSer := hSer)
      (etaAt (σ := σ) (Tree.HasRoot.has (L := g.L n) ⟨_, hr⟩) (v := .root r) rfl hr)) := by
  have hex : ∃ n T, (g.L n).entry r = some T := ⟨n, T, hr⟩
  rw [rootObj, dif_pos hex]
  have hr' := hex.choose_spec.choose_spec
  obtain rfl : T = hex.choose_spec.choose :=
    Tree.Ref.unique (v := .root r) ((g.mono (Nat.le_max_right _ n)).entry hr)
      ((g.mono (Nat.le_max_left _ n)).entry hr')
  exact congrArg some (tob_etaAt _ _ rfl _ _)

/-- ⭐⭐**The canonical environment.** -/
noncomputable def env (H : Henk g S) (hSer : Serial g) : Env (model g S H hSer) :=
  ⟨wd g, rootObj S hSer⟩

theorem env_wsem (H : Henk g S) : (env H hSer).wsem (env H hSer).ρ₀ = ws₀ g := by
  funext u
  cases u <;> rfl

/-! ## Addresses' objects -/

theorem etaAt_base {n : ℕ} {p : Pos} (h : (g.L n).Has p) {u : Addr}
    (hp : u.pos = .free p) (hu : (g.L n).Ref u .base) :
    etaAt (σ := σ) h hp hu = .var u ⟨hp, hu⟩ := by
  unfold etaAt
  rw [Term.eta]

theorem etaAt_prod {n : ℕ} {p : Pos} (h : (g.L n).Has p) {u : Addr} {A B : Ty}
    (hp : u.pos = .free p) (hu : (g.L n).Ref u (.prod A B)) :
    etaAt (σ := σ) h hp hu = .pair (etaAt h (v := .step u .fst) hp ⟨B, hu⟩)
      (etaAt h (v := .step u .snd) hp ⟨A, hu⟩) := by
  unfold etaAt
  rw [Term.eta]

theorem val_etaAt_at {n : ℕ} {q t : Pos} (hq : (g.L n).Has q) {u : Addr} {A : Ty}
    (hp : u.pos = .free q) (hu : (g.L n).Ref u (.at (.free t) A)) (ht : (g.L n).Has t) :
    val (S := S) (hSer := hSer) (.at (.free t) A) (w := ⟨q, n, hq⟩) (etaAt (σ := σ) hq hp hu) =
      cast (dom_eq (S := S) (hSer := hSer) ht A)
        (val A (w := ⟨t, n, ht⟩) (etaAt (σ := σ) ht (v := .step u (.at (.free t))) rfl hu)) := by
  unfold etaAt
  rw [Term.eta]
  rfl

theorem etaAt_diaY {n : ℕ} {p : Pos} (h : (g.L n).Has p) {u : Addr} {A : Ty}
    (hp : u.pos = .free p) (hu : (g.L n).Ref u (.dia A)) (l : Pos) :
    (etaAt (σ := σ) h hp hu).diaY l = .step u (.dia (.free l)) := by
  unfold etaAt
  rw [Term.diaY, Term.eta_diaHeld]

/-- ⭐**Every typed address has its η-expansion's object.** -/
theorem get_ref (H : Henk g S) : ∀ (v : Addr) {n : ℕ} {T : Ty} (hv : (g.L n).Ref v T) {p : Pos}
    (hp : v.pos = .free p) (h : (g.L n).Has p),
    (env H hSer).get (env H hSer).ρ₀ v = some (tob (S := S) (hSer := hSer) (etaAt (σ := σ) h hp hv))
  | .root r, n, T, hv, p, hp, h => by
      have hp' : WRef.free r.pos = .free p := hp
      obtain rfl : r.pos = p := WRef.free.inj hp'
      exact rootObj_eq hv
  | .step u .fst, n, T, ⟨B, hu⟩, p, hp, h => by
      change ((env H hSer).get _ u).bind _ = _
      rw [get_ref H u hu hp h, Option.bind_some, tob, etaAt_prod h (u := u) hp hu]
      rfl
  | .step u .snd, n, T, ⟨A, hu⟩, p, hp, h => by
      change ((env H hSer).get _ u).bind _ = _
      rw [get_ref H u hu hp h, Option.bind_some, tob, etaAt_prod h (u := u) hp hu]
      rfl
  | .step u (.app (.free l)), n, _, ⟨B, hu, ha, rfl⟩, p, hp, h => by
      have hp' : u.pos = .free p := hp
      have ha' : (g.L n).Arrow p l := by rw [hp'] at ha; exact ha
      have hl := ha'.has.2
      change ((env H hSer).get _ u).bind _ = _
      rw [get_ref H u hu hp' h, Option.bind_some]
      refine (Model.stepObj_app_eq (model g S H hSer) _ (w := ⟨p, n, h⟩) _ _ _
        (⟨l, n, hl⟩ : g.World) (wd_stage hl) ⟨n, ha'⟩).trans ?_
      refine congrArg some (obj_eq (F := frame g S hSer) (csem_inst _ _ B).symm ?_)
      rw [model_ev]
      refine (heq_of_eq (ev_val (S := S) (hSer := hSer) (w := ⟨p, n, h⟩) rfl _
        (⟨l, n, hl⟩ : g.World) ⟨n, ha'⟩ ha')).trans ((cast_heq _ _).trans
          (val_heq rfl (heq_of_eq ?_)))
      exact Term.graft_eta _ _ _ _ _ _
  | .step _ (.app (.bnd _)), _, _, hv, _, _, _ => hv.elim
  | .step u (.at (.free t)), n, T, hv, p, hp, h => by
      have hp' : WRef.free t = .free p := hp
      obtain rfl : t = p := WRef.free.inj hp'
      obtain ⟨q, hpu, hq⟩ := pos_of_ref (g.C n).good (v := u) hv
      change ((env H hSer).get _ u).bind _ = _
      rw [get_ref H u hv hpu hq, Option.bind_some, tob]
      change some (⟨wd g t, csem g (wd g t) T,
        val (S := S) (hSer := hSer) (.at (.free t) T) (w := ⟨q, n, hq⟩)
          (etaAt (σ := σ) hq hpu hv)⟩ :
          (frame g S hSer).Obj) = _
      rw [val_etaAt_at hq hpu hv h]
      exact congrArg some (obj_wd h T _)
  | .step u (.at (.bnd i)), n, T, hv, p, hp, h => by
      have hp' : WRef.bnd i = .free p := hp
      cases hp'
  | .step u (.dia (.free l)), n, _, ⟨A, hu, ha, rfl, ho⟩, p, hp, h => by
      have hp' : WRef.free l = .free p := hp
      obtain rfl : l = p := WRef.free.inj hp'
      obtain ⟨q, hpu, hq⟩ := pos_of_ref (g.C n).good (v := u) hu
      have ha' : (g.L n).Arrow q l := by rw [hpu] at ha; exact ha
      set s := etaAt (σ := σ) hq hpu hu with hs
      have ho' : (g.L n).Opened (s.diaY l) := by rw [hs, etaAt_diaY]; exact ho
      have hpe : posExt g S (ob s) l := (posExt_ob s le_rfl h ha').mpr
        (Holds.thm (Grow.cx_lim h) (.opn_intro (Γ := g.cx n l h) ho' .top_intro))
      change ((env H hSer).get _ u).bind _ = _
      rw [get_ref H u hu hpu hq, Option.bind_some, ← hs,
        stepObj_dia_some' H s _ (.free l) (v := ⟨l, n, h⟩) (wd_stage h) hpe]
      refine congrArg some (obj_eq (F := frame g S hSer) (csem_inst _ _ A).symm ?_)
      erw [cont_ob H (hSer := hSer) (w := ⟨q, n, hq⟩) rfl s ⟨l, n, h⟩ hpe le_rfl h ha' ho']
      refine (cast_heq _ _).trans (val_heq rfl (heq_of_eq ?_))
      exact Term.diaAt_eta _ _ _ _ _ _ _ _ _
  | .step _ (.dia (.bnd _)), _, _, hv, _, _, _ => hv.elim

theorem env_world (H : Henk g S) (w : g.World) : (env H hSer).world w.1 = w := wd_world w

theorem env_sem (H : Henk g S) (w : g.World) (T : Ty) : (env H hSer).sem w T = csem g w T := by
  change (env H hSer).semTy (env H hSer).ρ₀ w T = _
  rw [Env.semTy_ofTy, env_wsem]

/-- A typed address has a value. -/
theorem get_isSome (H : Henk g S) {n : ℕ} {v : Addr} {T : Ty} (hv : (g.L n).Ref v T) :
    ((env H hSer).get (env H hSer).ρ₀ v).isSome := by
  obtain ⟨p, hp, h⟩ := pos_of_ref (g.C n).good hv
  rw [get_ref H v hv hp h]
  rfl

/-- ⭐**The canonical environment fits every stage.** -/
theorem env_fits (H : Henk g S) (n : ℕ) : (env H hSer).Fits (g.L n) where
  up p b hp hb := ⟨n, by
    change (g.L n).Arrow (wd g p).1 (wd g (b :: p)).1
    rw [wd_stage hp, wd_stage hb]
    exact .up hp hb⟩
  decl r T hr := by
    have hp := Tree.HasRoot.has (L := g.L n) ⟨_, hr⟩
    refine ⟨cast (congrArg _ (env_sem H _ T).symm)
      (cast (dom_eq (S := S) (hSer := hSer) hp T)
        (val T (etaAt (σ := σ) hp (v := .root r) rfl hr))),
      ?_⟩
    change rootObj S hSer r = _
    rw [rootObj_eq hr]
    refine congrArg some ((obj_wd (S := S) (hSer := hSer) hp T _).symm.trans
      (obj_eq (F := frame g S hSer) (env_sem H _ T).symm (cast_heq _ _).symm))
  opened y hy := by
    obtain ⟨X, hX⟩ := (g.C n).good.wit hy
    exact get_isSome H (hX.ref hy)

/-- The canonical environment fits every context of the limit. -/
theorem env_fits_lim (H : Henk g S) {Δ : Ctx} (hl : Δ.Lim g) : (env H hSer).Fits Δ.tree := by
  obtain ⟨n, hin⟩ := hl
  exact (env_fits H n).anti hin.tree

/-! ## Values of terms -/

theorem Spine.ofFn_cons_fill {V : View} {k : ℕ} (a : Term σ V .base)
    (ss : Fin k → Term σ V .base) (f : Func σ V (k + 1)) :
    (Spine.ofFn (Fin.cons a ss : Fin (k + 1) → Term σ V .base)).fill f =
      (Spine.ofFn ss).fill (.eval f a) := by
  simp only [Spine.ofFn, Spine.fill, Fin.cons_zero, Fin.cons_succ]

/-- A body with its new branch abstracted, moved and opened at `l`: the branch sent to `l`. -/
theorem Ty.abst_move_inst {V : View} {B : Ty}
    (hX : (B.abst 0 V.c).Supp V.tree.Has V.tree.HasRoot 1) (ρ : Pos → Pos) (ν : Root → Name)
    (l : Pos) : ((B.abst 0 V.c).move ρ ν).inst 0 l = B.move (upd ρ V.c l) ν := by
  conv_rhs => rw [← Ty.inst_abst 0 V.c B]
  rw [Ty.inst_move, upd_self]
  congr 1
  exact Ty.move_congr_pos (fun q hq => (upd_ne (V.ne_newAt hq V.focus)).symm) hX

/-- A family of the pulled-back environment: the canonical one of the moved body. -/
theorem fam_pull (H : Henk g S) {V : View} {ρ : Pos → Pos} {ν : Root → Name} {X : Ty}
    (hX : X.Supp V.tree.Has V.tree.HasRoot 1) (v w : g.World) :
    ((env H hSer).pull ρ ν).semTy (Bnd.cons v ((env H hSer).pull ρ ν).ρ₀) w X =
      SemTy.ofTy (RefMap.cons v (ws₀ g)) w (X.move ρ ν) := by
  have hb : ∀ i, i < 1 →
      Bnd.cons v ((env H hSer).pull ρ ν).ρ₀ i = Bnd.cons v (env H hSer).ρ₀ i := by
    intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  rw [Env.semTy_congr (P := V.tree.Has) (Q := V.tree.HasRoot) (η' := (env H hSer).pull ρ ν)
      (fun _ _ => rfl) (fun _ _ => rfl) hb hX,
    ← Env.semTy_move (Env.along_pull (env H hSer) ρ ν V.tree.Has V.tree.HasRoot) _ _ hX,
    Env.semTy_ofTy, Env.wsem_cons, env_wsem]

/-- The pulled-back environment with a new branch sent to `v`: pulled back along the branch sent
    to `v`. -/
theorem push_agree (H : Henk g S) (V : View) (ρ : Pos → Pos) (ν : Root → Name) (f : Bool)
    (v : g.World) : Env.Agree (V.tree.add V.c f) (((env H hSer).pull ρ ν).push V.c v)
      ((env H hSer).pull (upd ρ V.c v.1) ν) := by
  refine ⟨fun q _ => ?_, fun r hr => ?_⟩
  · simp only [Env.push, Env.pull]
    by_cases e : q = V.c
    · rw [if_pos e, e, upd_self]
      exact (env_world H v).symm
    · rw [if_neg e, upd_ne e]
  · have e : r.pos ≠ V.c := V.ne_newAt (Tree.hasRoot_add hr).has V.focus
    simp only [Env.push, Env.pull]
    rw [if_neg e, upd_ne e]

/-- The pulled-back environment's world of the focus. -/
theorem pull_world (H : Henk g S) {ρ : Pos → Pos} {ν : Root → Name} {n : ℕ} {p : Pos}
    (h : (g.L n).Has (ρ p)) : ((env H hSer).pull ρ ν).world p = ⟨ρ p, n, h⟩ := wd_stage h

mutual
  /-- ⭐**A function application's value**, along a move into a stage. -/
  theorem Func.interp_canon (H : Henk g S) : ∀ {V : View} {k : ℕ} (f : Func σ V k)
      {ρ : Pos → Pos} {ν : Root → Name} {n : ℕ} (N : Tree.Moves ρ V.tree (g.L n) ν),
      ∃ G : (Fin k → (frame g S hSer).D (wd g (ρ V.focus))) → (frame g S hSer).D (wd g (ρ V.focus)),
        Func.interp ((env H hSer).pull ρ ν) f = some ⟨wd g (ρ V.focus), G⟩ ∧
        ∀ (ss : Fin k → Term σ (stageAt g n (ρ V.focus) (N.has V.here)) .base) ds,
          (∀ i, (⟨_, .base, ds i⟩ : (frame g S hSer).Obj) = tob (ss i)) →
          (⟨_, .base, G ds⟩ : (frame g S hSer).Obj) = tob (.func ((Spine.ofFn ss).fill
            (Func.move (⟨rfl, N⟩ : V.Moves ρ (stageAt g n (ρ V.focus) (N.has V.here)) ν) f)))
    | V, _, .F f, ρ, ν, n, N => by
        obtain ⟨f, rfl⟩ := f
        exact ⟨fun args => (frame g S hSer).funcInterp f _ args, rfl,
          fun ss ds hd => func_obj (N.has V.here) f ss _ (wd_stage (N.has V.here)) ds hd⟩
    | V, _, .eval f t, ρ, ν, n, N => by
        obtain ⟨G, hG, hss⟩ := Func.interp_canon H f N
        refine ⟨fun args => G (Fin.cons (gm (S := S) (hSer := hSer) N (GT.ofTerm t)) args), ?_,
          fun ss ds hd => ?_⟩
        · simp only [Func.interp, hG, Option.bind_some, Term.interp_canon H t N]
          change Option.map _ (Frame.Obj.as _ SemTy.base
            (⟨wd g (ρ V.focus), SemTy.base, (gm (S := S) (hSer := hSer) N (GT.ofTerm t) :
              (frame g S hSer).D (wd g (ρ V.focus)))⟩ : (frame g S hSer).Obj)) = _
          rw [Frame.Obj.as_self]
          rfl
        · have := hss (Fin.cons (Term.move (⟨rfl, N⟩ : V.Moves ρ
              (stageAt g n (ρ V.focus) (N.has V.here)) ν) t) ss)
            (Fin.cons (gm (S := S) (hSer := hSer) N (GT.ofTerm t)) ds) (fun i => by
              refine Fin.cases ?_ (fun i => ?_) i
              · simp only [Fin.cons_zero]
                exact gom_ofTerm N t
              · simp only [Fin.cons_succ]
                exact hd i)
          rw [Spine.ofFn_cons_fill] at this
          exact this

  /-- ⭐⭐**A term's value**, along a move into a stage: its moved term's object. -/
  theorem Term.interp_canon (H : Henk g S) : ∀ {V : View} {T : Ty} (t : Term σ V T)
      {ρ : Pos → Pos} {ν : Root → Name} {n : ℕ} (N : Tree.Moves ρ V.tree (g.L n) ν),
      Term.interp ((env H hSer).pull ρ ν) t =
        some (gom (S := S) (hSer := hSer) (L := V.tree) (bd := V.bd) (hg := V.good) N (GT.ofTerm t))
    | V, _, .var v hv, ρ, ν, n, N => by
        have M : V.Moves ρ (stageAt g n (ρ V.focus) (N.has V.here)) ν := ⟨rfl, N⟩
        have hv' : (stageAt g n (ρ V.focus) (N.has V.here)).Ty (v.move ρ ν) .base := M.ty hv
        change ((env H hSer).pull ρ ν).get _ v = _
        rw [← (Env.along_pull (env H hSer) ρ ν V.tree.Has V.tree.HasRoot).get0
          (b' := (env H hSer).ρ₀) (V.good.ref hv.2).1, get_ref H _ hv'.2 hv'.1 (N.has V.here),
          gom_piece N V.here (Term.var (V := V) v hv) _ rfl, etaAt_base]
        rfl
    | V, _, .func f, ρ, ν, n, N => by
        obtain ⟨G, hG, hss⟩ := Func.interp_canon H f N
        simp only [Term.interp, hG, Option.map_some]
        rw [gom_piece N V.here (Term.func (V := V) f) _ rfl]
        exact congrArg some (hss Fin.elim0 Fin.elim0 fun i => i.elim0)
    | V, _, .unit, ρ, ν, n, N => rfl
    | V, _, .pair a b, ρ, ν, n, N => by
        simp only [Term.interp, Term.interp_canon H a N, Term.interp_canon H b N, Option.bind_some]
        exact gom_pair N (GT.ofTerm (Term.pair a b))
    | V, _, .atm q ha u, ρ, ν, n, N => by
        simp only [Term.interp, Term.interp_canon H u N, Option.map_some]
        rfl
    | V, _, .nutm (B := B) b, ρ, ν, n, N => by
        have hpn : (g.L n).Has (ρ V.focus) := N.has V.here
        have M : V.Moves ρ (stageAt g n (ρ V.focus) hpn) ν := ⟨rfl, N⟩
        have hX : (B.abst 0 V.c).Supp V.tree.Has V.tree.HasRoot 1 :=
          Tree.suppTy_abst_add (f := true) (Term.suppTy b)
        have hF : (fun v => SemTy.ofTy (RefMap.cons v (ws₀ g)) (⟨ρ V.focus, n, hpn⟩ : g.World)
            ((B.abst 0 V.c).move ρ ν)) = fun v => ((env H hSer).pull ρ ν).semTy
              (Bnd.cons v ((env H hSer).pull ρ ν).ρ₀) ⟨ρ V.focus, n, hpn⟩ (B.abst 0 V.c) :=
          funext fun v => (fam_pull H hX v _).symm
        simp only [Term.interp]
        rw [pull_world H hpn, gom_piece N V.here (Term.nutm (V := V) b) _ rfl]
        refine (Model.nuVal_eq (model g S H hSer) (w := ⟨ρ V.focus, n, hpn⟩)
          (⟨⟨_, hF⟩, ob (Term.move M (Term.nutm b))⟩ : (frame g S hSer).Nec _ _) ?_).trans
          (congrArg some ((nec_mk hF _).trans rfl))
        intro v hv
        obtain ⟨m, hnm, ham⟩ := Acc.at_stage (g := g) hv n
        have hpm : (g.L m).Has (ρ V.focus) := Grow.has_up hnm hpn
        have N'' : Tree.Moves (upd ρ V.c v.1) V.child.tree (g.L m) ν :=
          (stage_moves hnm N).graft V.good V.here ham (fun e => by cases e)
        rw [Term.interp_agree b (push_agree H V ρ ν true v), Term.interp_canon H b N'',
          gom_ofTerm N'' b]
        refine congrArg some ?_
        rw [← ob_wk hnm (h' := hpm) (Term.move M _)]
        rw [model_ev]
        erw [ev_val (S := S) (hSer := hSer) hF _ v hv ham]
        have M₃ : View.Moves (upd ρ V.c v.1) V.child (stageAt g m (ρ V.focus) hpm) ν :=
          ⟨(upd_ne (V.ne_newAt V.here V.focus)).symm, N''⟩
        have N₁ : (stageAt g n (ρ V.focus) hpn).child.Moves
            (upd (fun q => q) (stageAt g n (ρ V.focus) hpn).c v.1) (stageAt g m (ρ V.focus) hpm)
            (fun r => r.name) :=
          ⟨(upd_ne (ρ := fun q => q) (b := v.1)
            ((stageAt g n _ hpn).ne_newAt (stageAt g n _ hpn).here _)).symm,
            (Grow.cx_inc hnm hpn hpm).moves.view.tree.graft (stageAt g n _ hpn).good
              (stageAt g n _ hpn).here ham (fun e => by cases e)⟩
        refine (tob_move_pos (upd_ne (V.ne_newAt V.here V.focus)) _ M₃ _).trans
          ((tob_heq rfl (Ty.abst_move_inst hX ρ ν v.1).symm ?_).trans
            (tob_eq _ ((csem_inst _ v _).trans (congrFun hF v))))
        refine (Term.move_move M.child N₁ M₃ rfl (fun q hq => ?_) (fun _ _ => rfl) b).symm.trans
          ((Term.move_heq N₁ (Ty.abst_move_inst hX ρ ν _).symm ((Term.nuBody_move M
            (Term.nutm b)).trans (Term.move_heq M.child (Ty.inst_abst 0 V.c B)
              (Term.nuBody_cast_nutm rfl b))).symm).trans
            (Term.graft_of_move (Grow.cx_inc hnm hpn hpm) (Term.move M (Term.nutm b)) ham N₁
              (fun _ _ => rfl) (fun _ _ => rfl)))
        change upd (fun q => q) _ v.1 (upd ρ V.c _ q) = upd ρ V.c v.1 q
        by_cases e : q = V.c
        · subst e
          simp only [upd_self]
        · have hq' : V.tree.Has q := (Tree.has_add hq).resolve_left e
          rw [upd_ne e, upd_ne e, upd_ne ((stageAt g n _ hpn).ne_newAt (N.has hq') _)]
    | V, _, .diatm (A := A) x hx hA u, ρ, ν, n, N => by
        have hpn : (g.L n).Has (ρ V.focus) := N.has V.here
        have M : V.Moves ρ (stageAt g n (ρ V.focus) hpn) ν := ⟨rfl, N⟩
        have hX : (A.abst 0 V.c).Supp V.tree.Has V.tree.HasRoot 1 :=
          Tree.suppTy_abst_add (f := true) (Tree.openW_le _ (V.contC x) (Term.suppTy u))
        have hF : (fun v => SemTy.ofTy (RefMap.cons v (ws₀ g)) v ((A.abst 0 V.c).move ρ ν)) =
            fun v => ((env H hSer).pull ρ ν).semTy (Bnd.cons v ((env H hSer).pull ρ ν).ρ₀) v
              (A.abst 0 V.c) :=
          funext fun v => (fam_pull H hX v v).symm
        obtain ⟨Xd, hXd⟩ := id hx
        have hx' : (stageAt g n (ρ V.focus) hpn).Ty (x.move ρ ν) (.dia (Xd.move ρ ν)) := M.ty hXd
        have hheld : (Term.move M (Term.diatm x hx hA u)).diaHeld =
            (etaAt (σ := σ) hpn hx'.1 hx'.2).diaHeld := by
          rw [Term.diaHeld_move]
          exact (Term.eta_diaHeld _ _ _).symm
        have hy : V.child.tree.SuppAddr (V.contC x) := (V.child.good.wit' (View.wit_contC hXd)).1
        have hE : ∀ v : g.World, ((((env H hSer).pull ρ ν).push V.c v).get
            ((env H hSer).pull ρ ν).ρ₀ (V.contC x)).isSome ↔
              posExt g S (ob (etaAt (σ := σ) hpn hx'.1 hx'.2)) v.1 := by
          intro v
          rw [Env.get_congr (push_agree H V ρ ν true v).world (push_agree H V ρ ν true v).root
            (ρ' := ((env H hSer).pull (upd ρ V.c v.1) ν).ρ₀)
            (fun i hi => absurd hi (Nat.not_lt_zero _)) hy,
            ← (Env.along_pull (env H hSer) (upd ρ V.c v.1) ν _ _).get0 (b' := (env H hSer).ρ₀) hy,
            View.contC_move_upd hXd]
          change (((env H hSer).get _ (x.move ρ ν)).bind _).isSome ↔ _
          rw [get_ref H _ hx'.2 hx'.1 hpn, Option.bind_some, stepObj_dia_isSome H]
          change posExt g S _ (wd g v.1).1 ↔ _
          rw [wd_world]
        simp only [Term.interp]
        rw [pull_world H hpn, gom_piece N V.here (Term.diatm (V := V) x hx hA u) _ rfl]
        refine (Model.diaVal_eq (model g S H hSer) (w := ⟨ρ V.focus, n, hpn⟩)
          (⟨⟨_, hF⟩, ob (Term.move M (Term.diatm x hx hA u))⟩ : (frame g S hSer).Pos _ _)
          (fun v => ?_) (fun v hv => ?_)).trans (congrArg some ((pos_mk hF _).trans rfl))
        · change posExt g S (ob (Term.move M (Term.diatm x hx hA u))) v.1 ↔
            Acc g (ρ V.focus) v.1 ∧ _
          rw [hE v]
          exact (posExt_held _ _ hheld v.1).trans ⟨fun h => ⟨posExt_acc h, h⟩, fun h => h.2⟩
        have hv' : posExt g S (ob (Term.move M (Term.diatm x hx hA u))) v.1 := hv
        obtain ⟨m, hnm, ham⟩ := (posExt_acc hv').at_stage n
        obtain ⟨K, hmK, hoK⟩ := pres_opened H hnm ((posExt_ob _ hnm ham.has.2 ham).mp hv')
        have hnK := hnm.trans hmK
        have hvK : (g.L K).Has v.1 := Grow.has_up hmK ham.has.2
        have haK : (g.L K).Arrow (ρ V.focus) v.1 := arrow_of_le hmK ham
        have hoC : (g.L K).Opened ((V.contC x).move (upd ρ V.c v.1) ν) := by
          have e : (Term.move M (Term.diatm x hx hA u)).diaY v.1 =
              .step (x.move ρ ν) (.dia (.free v.1)) := by
            rw [Term.diaY, Term.diaHeld_move]
            rfl
          rw [View.contC_move_upd hXd, ← e]
          exact hoK
        have N'' : Tree.Moves (upd ρ V.c v.1) (V.diaBody x hx).tree (g.L K) ν :=
          ((stage_moves hnK N).graft V.good V.here haK (fun e => by cases e)).openW_into _ hoC
        have Mo : (V.diaBody x hx).Moves (upd ρ V.c v.1) (stageAt g K v.1 hvK) ν :=
          ⟨(upd_self _ _ _).symm, N''⟩
        have hagree : ∀ q, V.child.tree.Has q →
            upd (fun q => q) (stageAt g n _ hpn).c v.1 (upd ρ V.c (stageAt g n _ hpn).c q) =
              upd ρ V.c v.1 q := by
          intro q hq
          by_cases e : q = V.c
          · subst e
            simp only [upd_self]
          · have hq' : V.tree.Has q := (Tree.has_add hq).resolve_left e
            rw [upd_ne e, upd_ne e, upd_ne ((stageAt g n _ hpn).ne_newAt (N.has hq') _)]
        rw [Term.interp_agree u ((push_agree H V ρ ν true v).openW (V.contC x)),
          Term.interp_canon H u N'', gom_ofTerm N'' u]
        refine congrArg some ?_
        rw [model_cont, cont_ob H (hSer := hSer) (w := ⟨ρ V.focus, n, hpn⟩) hF
          (Term.move M (Term.diatm x hx hA u)) v hv hnK hvK haK hoK]
        exact (tob_move_pos (upd_self _ _ _) _ Mo u).trans ((tob_heq rfl
          (Ty.abst_move_inst hX ρ ν v.1).symm
          ((Term.diaAt_move_of (Term.diatm x hx hA u) M (W := (g.cx K v.1 hvK).toView)
            (g.mono hnK) haK rfl hoK Mo
            fun q hq => hagree q (Tree.has_openW (L := V.child.tree) (y := V.contC x) hq)).trans
            (Term.move_heq Mo (Ty.inst_abst 0 V.c A) (Term.cast_heq _ _))).symm).trans
          (tob_eq _ ((csem_inst _ v _).trans (congrFun hF v))))
end

theorem Spine.ofFn_cons_fillR {V : View} {k : ℕ} (a : Term σ V .base)
    (ss : Fin k → Term σ V .base) (r : Rel σ V (k + 1)) :
    (Spine.ofFn (Fin.cons a ss : Fin (k + 1) → Term σ V .base)).fillR r =
      (Spine.ofFn ss).fillR (.eval r a) := by
  simp only [Spine.ofFn, Spine.fillR, Fin.cons_zero, Fin.cons_succ]

/-- A relation symbol holds of objects of terms just when its atom of them holds. -/
theorem rel_obj {n : ℕ} {p : Pos} (h : (g.L n).Has p) (r : σ.RelSyms)
    (ts : Fin (σ.relArity r) → Term σ (g.cx n p h).toView .base) (w : g.World)
    (hw : w = ⟨p, n, h⟩) (ds : Fin (σ.relArity r) → (frame g S hSer).D w)
    (hd : ∀ i, (⟨w, .base, ds i⟩ : (frame g S hSer).Obj) = tob (ts i)) :
    relObj w r ds ↔ Holds g S ⟨g.cx n p h, WFF.app r ts⟩ := by
  subst hw
  have e : ds = fun i => ob (ts i) := funext fun i => obj_dom (F := frame g S hSer) (hd i)
  subst e
  exact relObj_ob (w := ⟨p, n, h⟩) r ts

/-- ⭐**A relation application's predicate**, along a move into a stage. -/
theorem Rel.interp_canon (H : Henk g S) : ∀ {V : View} {k : ℕ} (r : Rel σ V k)
    {ρ : Pos → Pos} {ν : Root → Name} {n : ℕ} (N : Tree.Moves ρ V.tree (g.L n) ν),
    ∃ P : (Fin k → (frame g S hSer).D (wd g (ρ V.focus))) → Prop,
      Rel.interp ((env H hSer).pull ρ ν) r = some ⟨wd g (ρ V.focus), P⟩ ∧
      ∀ (ss : Fin k → Term σ (stageAt g n (ρ V.focus) (N.has V.here)) .base) ds,
        (∀ i, (⟨_, .base, ds i⟩ : (frame g S hSer).Obj) = tob (ss i)) →
        (P ds ↔ Holds g S ⟨g.cx n (ρ V.focus) (N.has V.here), .atom ((Spine.ofFn ss).fillR
          (Rel.move (⟨rfl, N⟩ : V.Moves ρ (stageAt g n (ρ V.focus) (N.has V.here)) ν) r))⟩)
  | V, _, .R r, ρ, ν, n, N => by
      obtain ⟨r, rfl⟩ := r
      refine ⟨fun args => relObj (S := S) (wd g (ρ V.focus)) r args, ?_, fun ss ds hd => ?_⟩
      · simp only [Rel.interp]
        rfl
      exact rel_obj (N.has V.here) r ss _ (wd_stage (N.has V.here)) ds hd
  | V, _, .eval r t, ρ, ν, n, N => by
      obtain ⟨P, hP, hss⟩ := Rel.interp_canon H r N
      refine ⟨fun args => P (Fin.cons (gm (S := S) (hSer := hSer) N (GT.ofTerm t)) args), ?_,
        fun ss ds hd => ?_⟩
      · simp only [Rel.interp, hP, Option.bind_some, Term.interp_canon H t N]
        change Option.map _ (Frame.Obj.as _ SemTy.base
          (⟨wd g (ρ V.focus), SemTy.base, (gm (S := S) (hSer := hSer) N (GT.ofTerm t) :
            (frame g S hSer).D (wd g (ρ V.focus)))⟩ : (frame g S hSer).Obj)) = _
        rw [Frame.Obj.as_self]
        rfl
      · have := hss (Fin.cons (Term.move (⟨rfl, N⟩ : V.Moves ρ
            (stageAt g n (ρ V.focus) (N.has V.here)) ν) t) ss)
          (Fin.cons (gm (S := S) (hSer := hSer) N (GT.ofTerm t)) ds) (fun i => by
            refine Fin.cases ?_ (fun i => ?_) i
            · simp only [Fin.cons_zero]
              exact gom_ofTerm N t
            · simp only [Fin.cons_succ]
              exact hd i)
        rw [Spine.ofFn_cons_fillR] at this
        exact this

end Canon

end V14
