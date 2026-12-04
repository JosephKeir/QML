import QML.QML_v13_CanonPos

/-!
# QML v13 — the combinators on terms

A combinator applies to a term (`Comb.tm`): projections and pairs componentwise, `□` and `◇`'s maps
inside the body, T's `here` reads the body here, and 4's duplications read it one branch further up.
⭐Moving commutes with them (`Comb.tm_move`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

open Canon

namespace View

variable (V : View)

/-- T: a term's own branch, read here. -/
theorem push_here (hT : ModalSys.T = true) :
    (V.push true).Moves (upd (fun p => p) V.new V.focus) V :=
  View.push_moves (V := V) (W := V) (Tree.Le.refl _) (.refl hT V.here)
    (fun e => absurd e (by decide))

/-- 4: a term's own branch, read one branch further up. -/
theorem push_two (h4 : ModalSys.Four = true) :
    (V.push true).Moves (upd (fun p => p) V.new (V.push true).new) ((V.push true).push true) :=
  View.push_moves (V := V) (W := (V.push true).push true)
    ((V.tree_push true).trans ((V.push true).tree_push true))
    (.trans h4 (((V.push true).tree_push true).arrow (V.arrow_push true))
      ((V.push true).arrow_push true)) (fun e => absurd e (by decide))

/-- 4: a possible object held here is held one branch up. -/
theorem poss_two (h4 : ModalSys.Four = true) {y : VarSymb} {X : VarType} (h : V.Poss y X) :
    (V.push true).Poss (y.move (upd (fun p => p) V.new (V.push true).new)) X := by
  refine ⟨(V.push_two h4).wit h.1, ?_⟩
  obtain ⟨x, rfl, hx, hr, -⟩ := h.held
  rw [VarSymb.base_move]
  change upd (fun p => p) V.new (V.push true).new x.pos ≠ _
  rw [upd_ne hx]
  exact (V.push true).ne_new ((V.tree_push true).sk.has _ hr.all.pos)

end View

/-- ⭐**A combinator applied to a term.** -/
def Comb.tm : {A B : VarType} → Comb σ A B → {V : View} → Term σ V A → Term σ V B
  | _, _, .id _, _, t => t
  | _, _, .comp g h, _, t => g.tm (h.tm t)
  | _, _, .fst, _, t => t.fstT
  | _, _, .snd, _, t => t.sndT
  | _, _, .pair g h, _, t => .pair (g.tm t) (h.tm t)
  | _, _, .unit _, _, _ => .unit
  | _, _, .func f gs, _, t => Term.app f fun i => (gs i).tm t
  | _, _, .boxMap g, _, t => .boxtm (g.tm t.boxBody)
  | _, _, .boxPair _ _, _, t => .boxtm (.pair t.fstT.boxBody t.sndT.boxBody)
  | _, _, .boxUnit, _, _ => .boxtm .unit
  | _, _, .diaMap g, _, t => .diatm t.diaIdx t.diaIdx_wit (g.tm t.diaBody)
  | _, _, .strength _ _, V, t => .diatm t.sndT.diaIdx t.sndT.diaIdx_wit
      (.pair (Term.mono ((V.push true).le_openW _ _) t.fstT.boxBody) t.sndT.diaBody)
  | _, _, .here hT _, V, t => Term.move (V.push_here hT) t.boxBody
  | _, _, .boxDup h4 _, V, t => .boxtm (.boxtm (Term.move (V.push_two h4) t.boxBody))
  | _, _, .diaDup h4 _, V, t =>
      .boxtm (.diatm _ (t.diaIdx_wit.imp fun _ h => V.poss_two h4 h)
        (Term.move ((V.push_two h4).openW _ (View.Poss.wit t.diaIdx_wit) _) t.diaBody))

/-- Two maps into `□`'s branch, composed. -/
theorem upd_comp_two {V V' : View} {ρ : Pos → Pos} (h : V.Moves ρ V') {a a' : Pos}
    (ha : ¬ V.tree.Has a) (ha' : ¬ V'.tree.Has a') {f : Bool} :
    ∀ p, (V.push f).tree.Has p → upd (upd ρ V.new V'.new) a a' (upd (fun p => p) V.new a p) =
      upd (fun p => p) V'.new a' (upd ρ V.new V'.new p) := fun p hp => by
  rcases Tree.has_add hp with rfl | hp
  · rw [upd_self, upd_self, upd_self, upd_self]
  · have h₁ : p ≠ a := fun e => ha (e ▸ hp)
    have h₂ : ρ p ≠ a' := fun e => ha' (e ▸ h.tree.has hp)
    rw [upd_ne (V.ne_new hp), upd_ne h₁, upd_ne (V.ne_new hp), upd_ne (V'.ne_new (h.tree.has hp))]

/-- ⭐**Moving commutes with the combinators.** -/
theorem Comb.tm_move : ∀ {A B : VarType} (G : Comb σ A B) {ρ : Pos → Pos} {V V' : View}
    (h : V.Moves ρ V') (t : Term σ V A), Term.move h (G.tm t) = G.tm (Term.move h t)
  | _, _, .id _, _, _, _, _, _ => rfl
  | _, _, .comp g k, _, _, _, h, t => by simp only [Comb.tm]; rw [g.tm_move, k.tm_move]
  | _, _, .fst, _, _, _, h, t => (Term.fstT_move h t).symm
  | _, _, .snd, _, _, _, h, t => (Term.sndT_move h t).symm
  | _, _, .pair g k, _, _, _, h, t => by
      simp only [Comb.tm, Term.move]; rw [g.tm_move, k.tm_move]
  | _, _, .unit _, _, _, _, _, _ => rfl
  | _, _, .func f gs, _, _, _, h, t => by
      simp only [Comb.tm]
      rw [Term.app_move]
      exact congrArg _ (funext fun i => (gs i).tm_move h t)
  | _, _, .boxMap g, _, _, _, h, t => by
      simp only [Comb.tm, Term.move]
      rw [g.tm_move, Term.boxBody_move]
  | _, _, .boxPair _ _, _, _, _, h, t => by
      simp only [Comb.tm, Term.move]
      rw [← Term.boxBody_move, ← Term.boxBody_move, Term.fstT_move, Term.sndT_move]
  | _, _, .boxUnit, _, _, _, _, _ => rfl
  | _, _, .diaMap g, _, _, _, h, .diatm y hy t => by
      simp only [Comb.tm, Term.move, Term.diaIdx, Term.diaBody]
      rw [g.tm_move]
  | _, _, .strength _ _, _, _, _, h, .pair (.boxtm a) (.diatm y hy b) => by
      simp only [Comb.tm, Term.move, Term.fstT, Term.sndT, Term.boxBody, Term.diaIdx, Term.diaBody]
      rw [Term.move_mono, Term.mono_move]
  | _, _, .here hT _, ρ, V, V', h, .boxtm a => by
      simp only [Comb.tm, Term.move, Term.boxBody]
      rw [Term.move_comp, Term.move_comp]
      refine Term.move_congr _ _ (fun p hp => ?_) a
      rcases Tree.has_add hp with rfl | hp
      · rw [upd_self, upd_self, upd_self, h.focus]
      · rw [upd_ne (V.ne_new hp), upd_ne (V.ne_new hp), upd_ne (V'.ne_new (h.tree.has hp))]
  | _, _, .boxDup h4 _, ρ, V, V', h, .boxtm a => by
      have ha : ¬ V.tree.Has (V.push true).new := fun hh =>
        (V.push true).not_has_new ((V.tree_push true).sk.has _ hh)
      have ha' : ¬ V'.tree.Has (V'.push true).new := fun hh =>
        (V'.push true).not_has_new ((V'.tree_push true).sk.has _ hh)
      simp only [Comb.tm, Term.move, Term.boxBody]
      rw [Term.move_comp, Term.move_comp]
      exact congrArg _ (congrArg _ (Term.move_congr _ _ (upd_comp_two h ha ha') a))
  | _, _, .diaDup h4 _, ρ, V, V', h, .diatm y hy b => by
      have ha : ¬ V.tree.Has (V.push true).new := fun hh =>
        (V.push true).not_has_new ((V.tree_push true).sk.has _ hh)
      have ha' : ¬ V'.tree.Has (V'.push true).new := fun hh =>
        (V'.push true).not_has_new ((V'.tree_push true).sk.has _ hh)
      have e := upd_comp_two (f := true) h ha ha'
      simp only [Comb.tm, Term.move, Term.diaIdx, Term.diaBody]
      refine congrArg _ (Term.diatm_congr ?_ _ _ ?_)
      · rw [VarSymb.move_move, VarSymb.move_move]
        obtain ⟨X, hX⟩ := hy
        exact VarSymb.move_congr (hX.1.2.all.imp e)
      · rw [Term.mono_move, Term.move_comp, Term.move_comp]
        exact Term.move_congr _ _ (fun p hp => e p (View.has_openW hp)) b

/-! ## The operations on objects -/

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)}

/-- 5: `□`'s branch at `v`, read at the successors of `w`, for `w → v`. -/
theorem push_side (h5 : ModalSys.Five = true) {n m : ℕ} (hm : n ≤ m) {w v : Pos}
    {hv : (g.L n).Has v} (hw : (g.L m).Has w) (ha : (g.L m).Arrow w v) :
    ((g.cx n v hv).toView.push true).Moves (upd (fun p => p) (g.cx n v hv).new (g.cx m w hw).new)
      ((g.cx m w hw).toView.push true) :=
  View.push_moves (V := (g.cx n v hv).toView) (W := (g.cx m w hw).toView.push true)
    ((g.mono hm).trans ((g.cx m w hw).toView.tree_push true))
    (.eucl h5 (((g.cx m w hw).toView.tree_push true).sk.free v ((g.C m).thawed v ha.has.2))
      (((g.cx m w hw).toView.tree_push true).arrow ha) ((g.cx m w hw).toView.arrow_push true))
    (fun e => absurd e (by decide))

theorem poss_side (h5 : ModalSys.Five = true) {n m : ℕ} (hm : n ≤ m) {w v : Pos}
    {hv : (g.L n).Has v} (hw : (g.L m).Has w) (ha : (g.L m).Arrow w v) {y : VarSymb} {X : VarType}
    (hy : (g.cx n v hv).Poss y X) :
    (g.cx m w hw).Poss (y.move (upd (fun p => p) (g.cx n v hv).new (g.cx m w hw).new)) X := by
  refine ⟨(push_side h5 hm hw ha).wit hy.1, ?_⟩
  obtain ⟨x, rfl, hx, hr, -⟩ := hy.held
  rw [VarSymb.base_move]
  change upd (fun p => p) (g.cx n v hv).new (g.cx m w hw).new x.pos ≠ _
  rw [upd_ne hx]
  exact (g.cx m w hw).toView.ne_new ((g.mono hm).sk.has _ hr.all.pos)

/-- A stage where an arrow is. -/
noncomputable def accStage {w v : Pos} (hR : Acc g w v) (n : ℕ) : ℕ :=
  Classical.choose (hR.at_stage n)

theorem accStage_spec {w v : Pos} (hR : Acc g w v) (n : ℕ) :
    n ≤ accStage hR n ∧ (g.L (accStage hR n)).Arrow w v :=
  Classical.choose_spec (hR.at_stage n)

/-- 5: a necessary object of `v`, for `w → v`, read at `w`'s successors. -/
noncomputable def sideNec (h5 : ModalSys.Five = true) {w v : Pos} (hR : Acc g w v) {A : VarType}
    (q : Obj (σ := σ) g S v (.VTypeBox A)) : Obj (σ := σ) g S w (.VTypeBox A) :=
  have r := Classical.choice (Rep.nonempty q)
  have k := accStage_spec hR r.n
  ob (h := k.2.has.1) (.boxtm (Term.move (push_side h5 k.1 k.2.has.1 k.2) r.t.boxBody))

/-- 5: a possible object of `v`, for `w → v`, among `w`'s successors. -/
noncomputable def sidePos (h5 : ModalSys.Five = true) {w v : Pos} (hR : Acc g w v) {A : VarType}
    (q : Obj (σ := σ) g S v (.VTypeDia A)) : Obj (σ := σ) g S w (.VTypeDia A) :=
  have r := Classical.choice (Rep.nonempty q)
  have k := accStage_spec hR r.n
  ob (h := k.2.has.1) (.diatm _ (r.t.diaIdx_wit.imp fun _ hy => poss_side h5 k.1 k.2.has.1 k.2 hy)
    (Term.move ((push_side h5 k.1 k.2.has.1 k.2).openW _ (View.Poss.wit r.t.diaIdx_wit) _)
      r.t.diaBody))

/-- A combinator on an object, by a term for it. -/
noncomputable def mapOb {w : Pos} {A B : VarType} (G : Comb σ A B)
    (q : Obj (σ := σ) g S w A) : Obj (σ := σ) g S w B :=
  have r := Classical.choice (Rep.nonempty q)
  ob (G.tm r.t)

theorem mapOb_spec {w : Pos} {A B : VarType} (G : Comb σ A B) (q : Obj (σ := σ) g S w A) :
    ∃ (n : ℕ) (h : (g.L n).Has w) (t : Term σ (g.cx n w h).toView A),
      q = ob t ∧ mapOb G q = ob (G.tm t) :=
  ⟨_, _, _, (Classical.choice (Rep.nonempty q)).eq, rfl⟩

/-- Terms at one stage for two objects. -/
structure Rep₂ {w : Pos} {A B : VarType} (p : Obj (σ := σ) g S w A)
    (q : Obj (σ := σ) g S w B) : Type where
  n : ℕ
  h : (g.L n).Has w
  t : Term σ (g.cx n w h).toView A
  s : Term σ (g.cx n w h).toView B
  eqp : p = ob t
  eqq : q = ob s

theorem Rep₂.nonempty {w : Pos} {A B : VarType} (p : Obj (σ := σ) g S w A)
    (q : Obj (σ := σ) g S w B) : Nonempty (Rep₂ p q) := by
  obtain ⟨n, h, t, s, e, e'⟩ := exists_ob₂ p q
  exact ⟨⟨n, h, t, s, e, e'⟩⟩

/-- A combinator on two objects. -/
noncomputable def mapOb₂ {w : Pos} {A B C : VarType} (G : Comb σ (.VTypeProd A B) C)
    (p : Obj (σ := σ) g S w A) (q : Obj (σ := σ) g S w B) : Obj (σ := σ) g S w C :=
  have r := Classical.choice (Rep₂.nonempty p q)
  ob (G.tm (.pair r.t r.s))

theorem mapOb₂_spec {w : Pos} {A B C : VarType} (G : Comb σ (.VTypeProd A B) C)
    (p : Obj (σ := σ) g S w A) (q : Obj (σ := σ) g S w B) :
    ∃ (n : ℕ) (h : (g.L n).Has w) (t : Term σ (g.cx n w h).toView A)
      (s : Term σ (g.cx n w h).toView B), p = ob t ∧ q = ob s ∧ mapOb₂ G p q = ob (G.tm (.pair t
          s)) :=
  ⟨_, _, _, _, (Classical.choice (Rep₂.nonempty p q)).eqp,
    (Classical.choice (Rep₂.nonempty p q)).eqq, rfl⟩

variable (H : Henk g S)

/-- ⭐**The canonical operations.** -/
noncomputable def cops : (cframe H).Ops where
  necMap G q := mapOb (.boxMap G) q
  necPair {A B _} p q := mapOb₂ (.boxPair A B) p q
  necUnit {w} := ob (h := w.2.choose_spec) (.boxtm .unit)
  posMap G q := mapOb (.diaMap G) q
  posStrength {A B _} p q := mapOb₂ (.strength A B) p q
  necHere hT {_ w} q := necVal H q ((cframe H).refl hT w)
  necDup h4 {A _} q := mapOb (.boxDup h4 A) q
  posDup h4 {A _} q := mapOb (.diaDup h4 A) q
  necSide h5 {_ _ _} hR q := sideNec h5 hR q
  posSide h5 {_ _ _} hR q := sidePos h5 hR q

variable {H}

/-- `posExt` of a term, by its witness alone. -/
theorem posExt_congr {w v : Pos} {A B : VarType} {n : ℕ} {h : (g.L n).Has w}
    {t : Term σ (g.cx n w h).toView (.VTypeDia A)} {t' : Term σ (g.cx n w h).toView (.VTypeDia B)}
    (e : t.diaIdx = t'.diaIdx) : posExt g S (v := v) (ob t) ↔ posExt g S (v := v) (ob t') := by
  constructor
  · intro hp
    obtain ⟨m, hm, ha⟩ := hp.1.at_stage n
    refine (posExt_ob t' hm ha.has.2 ha).mpr ?_
    have := (posExt_ob t hm ha.has.2 ha).mp hp
    have ed : diaY t v = diaY t' v := by unfold diaY; rw [e]
    unfold Pres at this ⊢
    rw [WFF.optx_congr ed _ (diaY_wit hm ha.has.2 ha t') rfl] at this
    exact this
  · intro hp
    obtain ⟨m, hm, ha⟩ := hp.1.at_stage n
    refine (posExt_ob t hm ha.has.2 ha).mpr ?_
    have := (posExt_ob t' hm ha.has.2 ha).mp hp
    have ed : diaY t' v = diaY t v := by unfold diaY; rw [e]
    unfold Pres at this ⊢
    rw [WFF.optx_congr ed _ (diaY_wit hm ha.has.2 ha t) rfl] at this
    exact this

/-- 4's duplication, then two moves, is one move. -/
theorem dup_agree {n m k : ℕ} (hm : n ≤ m) (hk : m ≤ k) {w v u : Pos} {h : (g.L n).Has w}
    (hv : (g.L m).Has v) (hu : (g.L k).Has u) :
    ∀ p, ((g.cx n w h).toView.push true).tree.Has p →
      upd (fun p => p) (g.cx m v hv).new u
        (upd (upd (fun p => p) (g.cx n w h).new v) ((g.cx n w h).toView.push true).new
          (g.cx m v hv).new (upd (fun p => p) (g.cx n w h).new ((g.cx n w h).toView.push true).new
              p)) =
      upd (fun p => p) (g.cx n w h).new u p := fun p hp => by
  rcases Tree.has_add hp with rfl | hp
  · rw [upd_self, upd_self, upd_self, upd_self]
  · have h₁ : p ≠ ((g.cx n w h).toView.push true).new := fun e =>
      ((g.cx n w h).toView.push true).not_has_new (e ▸ ((g.cx n w h).toView.tree_push true).sk.has _
          hp)
    have h₂ : p ≠ (g.cx m v hv).new := fun e =>
      (g.cx m v hv).toView.not_has_new (e ▸ (g.mono hm).sk.has _ hp)
    rw [upd_ne ((g.cx n w h).toView.ne_new hp), upd_ne h₁, upd_ne ((g.cx n w h).toView.ne_new hp),
      upd_ne h₂, upd_ne ((g.cx n w h).toView.ne_new hp)]

/-- 4: a necessary object kept, read two moves on. -/
theorem dupB_val (h4 : ModalSys.Four = true) {n m k : ℕ} (hm : n ≤ m) (hk : m ≤ k) {w v : Pos}
    (u : g.World) {h : (g.L n).Has w} {A : VarType} (hv : (g.L m).Has v) (hu : (g.L k).Has u.1)
    (ha : (g.L m).Arrow w v) (hb : (g.L k).Arrow v u.1) (hwu : (g.L k).Arrow w u.1)
    (t : Term σ (g.cx n w h).toView (.VTypeBox A)) :
    val H u A (boxAt hk hu hb (boxAt hm hv ha ((Comb.boxDup h4 A).tm t))) =
      val H u A (boxAt (hm.trans hk) hu hwu t) := by
  change val H u A (Term.move _ (Term.move _ (Term.move _ t.boxBody))) =
    val H u A (Term.move _ t.boxBody)
  rw [Term.move_comp, Term.move_comp]
  exact val_move u A _ _ (dup_agree hm hk hv hu) t.boxBody

/-- 4: the witness of a possible object kept, read two moves on. -/
theorem dupD_idx (h4 : ModalSys.Four = true) {n m k : ℕ} (hm : n ≤ m) (hk : m ≤ k) {w v u : Pos}
    {h : (g.L n).Has w} {A : VarType} (hv : (g.L m).Has v) (hu : (g.L k).Has u)
    (ha : (g.L m).Arrow w v) (t : Term σ (g.cx n w h).toView (.VTypeDia A)) :
    diaY (boxAt hm hv ha ((Comb.diaDup h4 A).tm t)) u = diaY t u := by
  change ((t.diaIdx.move _).move _).move _ = t.diaIdx.move _
  rw [VarSymb.move_move, VarSymb.move_move]
  obtain ⟨X, hX⟩ := t.diaIdx_wit
  exact VarSymb.move_congr (hX.1.2.all.imp (dup_agree hm hk hv hu))

/-- 4: a possible object kept, present two moves on just where it is. -/
theorem dupD_pres (h4 : ModalSys.Four = true) {n m k : ℕ} (hm : n ≤ m) (hk : m ≤ k) {w v u : Pos}
    {h : (g.L n).Has w} {A : VarType} (hv : (g.L m).Has v) (hu : (g.L k).Has u)
    (ha : (g.L m).Arrow w v) (hb : (g.L k).Arrow v u) (hwu : (g.L k).Arrow w u)
    (t : Term σ (g.cx n w h).toView (.VTypeDia A)) :
    Pres g S hk hu hb (boxAt hm hv ha ((Comb.diaDup h4 A).tm t)) ↔
      Pres g S (hm.trans hk) hu hwu t := by
  unfold Pres
  rw [WFF.optx_congr (dupD_idx h4 hm hk hv hu ha t) _ (diaY_wit (hm.trans hk) hu hwu t) rfl]
  exact Iff.rfl

/-- 4: a possible object kept, its content two moves on. -/
theorem dupD_val (h4 : ModalSys.Four = true) {n m k : ℕ} (hm : n ≤ m) (hk : m ≤ k) {w v : Pos}
    (u : g.World) {h : (g.L n).Has w} {A : VarType} (hv : (g.L m).Has v) (hu : (g.L k).Has u.1)
    (ha : (g.L m).Arrow w v) (hb : (g.L k).Arrow v u.1) (hwu : (g.L k).Arrow w u.1)
    (t : Term σ (g.cx n w h).toView (.VTypeDia A))
    (ho : (g.L k).Opened (diaY (boxAt hm hv ha ((Comb.diaDup h4 A).tm t)) u.1))
    (ho' : (g.L k).Opened (diaY t u.1)) :
    val H u A (diaAt hk hu hb (boxAt hm hv ha ((Comb.diaDup h4 A).tm t)) ho) =
      val H u A (diaAt (hm.trans hk) hu hwu t ho') := by
  change val H u A (Term.move _ (Term.move _ (Term.move _ t.diaBody))) =
    val H u A (Term.move _ t.diaBody)
  rw [Term.move_comp, Term.move_comp]
  exact val_move u A _ _ (fun p hp => dup_agree hm hk hv hu p (View.has_openW hp)) t.diaBody

/-- ⭐**The combinators act on objects as on terms.** -/
theorem eval_val : ∀ {A B : VarType} (G : Comb σ A B) (w : g.World) {n : ℕ}
    {h : (g.L n).Has w.1} (t : Term σ (g.cx n w.1 h).toView A),
    Comb.eval (cframe H) (cops H) G w (val H w A t) = val H w B (G.tm t)
  | _, _, .id _, _, _, _, _ => rfl
  | _, _, .comp g k, w, _, _, t => by
      simp only [Comb.eval, Comb.tm]
      rw [eval_val k, eval_val g]
  | _, _, .fst, _, _, _, _ => rfl
  | _, _, .snd, _, _, _, _ => rfl
  | _, _, .pair g k, w, _, _, t => by
      simp only [Comb.eval, Comb.tm]
      rw [eval_val g, eval_val k]
      rfl
  | _, _, .unit _, _, _, _, _ => rfl
  | _, _, .func f gs, w, _, _, t => by
      simp only [Comb.eval, Comb.tm]
      exact (congrArg (funcObj w f) (funext fun i => eval_val (gs i) w t)).trans (funcObj_ob w f _)
  | _, _, .boxMap g, w, n, h, t => by
      change mapOb (.boxMap g) (ob t) = ob _
      obtain ⟨n', h', t', e', hm⟩ := mapOb_spec (.boxMap g) (ob (S := S) t)
      rw [hm]
      refine nec_ext (H := H) fun v hR => ?_
      obtain ⟨m, hmn, ha⟩ := hR.at_stage (max n n')
      have hv := ha.has.2
      have l₁ := (Nat.le_max_left n n').trans hmn
      have l₂ := (Nat.le_max_right n n').trans hmn
      rw [necVal_ob hR _ l₂ hv ha, necVal_ob hR _ l₁ hv ha]
      have k := val_boxAt_eq (H := H) v e'.symm l₂ l₁ hv hv ha ha
      change val H v _ (Term.move _ (g.tm t'.boxBody)) = val H v _ (Term.move _ (g.tm t.boxBody))
      rw [Comb.tm_move, Comb.tm_move, ← eval_val g v, ← eval_val g v]
      exact congrArg _ k
  | _, _, .boxPair A B, w, n, h, t => by
      change mapOb₂ (.boxPair A B) (ob t.fstT) (ob t.sndT) = ob _
      obtain ⟨n', h', t₁, s₁, e₁, e₂, hm⟩ :=
        mapOb₂_spec (.boxPair A B) (ob (S := S) t.fstT) (ob (S := S) t.sndT)
      rw [hm]
      refine nec_ext (H := H) fun v hR => ?_
      obtain ⟨m, hmn, ha⟩ := hR.at_stage (max n n')
      have hv := ha.has.2
      have l₁ := (Nat.le_max_left n n').trans hmn
      have l₂ := (Nat.le_max_right n n').trans hmn
      rw [necVal_ob hR _ l₂ hv ha, necVal_ob hR _ l₁ hv ha]
      exact Prod.ext (val_boxAt_eq (H := H) v e₁.symm l₂ l₁ hv hv ha ha)
        (val_boxAt_eq (H := H) v e₂.symm l₂ l₁ hv hv ha ha)
  | _, _, .boxUnit, w, n, h, t => nec_ext (H := H) fun v hR => rfl
  | _, _, .here hT A, w, n, h, t => necVal_ob ((cframe H).refl hT w) t le_rfl h (.refl hT h)
  | _, _, .diaMap c, w, n, h, t => by
      change mapOb (.diaMap c) (ob t) = ob _
      obtain ⟨n', h', t', e', hm⟩ := mapOb_spec (.diaMap c) (ob (S := S) t)
      rw [hm]
      have hE : ∀ v : g.World, posExt g S (v := v.1) (ob ((Comb.diaMap c).tm t')) ↔
          posExt g S (v := v.1) (ob ((Comb.diaMap c).tm t)) := fun v => by
        rw [posExt_congr (t := (Comb.diaMap c).tm t') (t' := t') rfl,
          posExt_congr (t := (Comb.diaMap c).tm t) (t' := t) rfl, e']
      refine pos_ext (H := H) hE fun v hp hq => ?_
      obtain ⟨m, hmn, ha⟩ := hp.1.at_stage (max n n')
      have l₁ := (Nat.le_max_left n n').trans hmn
      have l₂ := (Nat.le_max_right n n').trans hmn
      obtain ⟨K₁, hK₁, o₁⟩ := pres_opened H l₂ ha.has.2 ha ((posExt_ob _ l₂ ha.has.2 ha).mp hp)
      obtain ⟨K₂, hK₂, o₂⟩ := pres_opened H l₁ ha.has.2 ha ((posExt_ob _ l₁ ha.has.2 ha).mp hq)
      have hmK : m ≤ max K₁ K₂ := hK₁.trans (Nat.le_max_left _ _)
      have hvK := Grow.has_up hmK ha.has.2
      have haK := arrow_of_le hmK ha
      have o₁' := (g.mono (Nat.le_max_left K₁ K₂)).opened o₁
      have o₂' := (g.mono (Nat.le_max_right K₁ K₂)).opened o₂
      rw [posVal_ob _ hp (l₂.trans hmK) hvK haK o₁', posVal_ob _ hq (l₁.trans hmK) hvK haK o₂']
      change val H v _ (Term.move _ (c.tm t'.diaBody)) = val H v _ (Term.move _ (c.tm t.diaBody))
      rw [Comb.tm_move, Comb.tm_move, ← eval_val c v, ← eval_val c v]
      exact congrArg _ (diaAt_val_eq v e'.symm (l₂.trans hmK) (l₁.trans hmK) hvK hvK haK haK o₁'
          o₂')
  | _, _, .strength A B, w, n, h, t => by
      change mapOb₂ (.strength A B) (ob t.fstT) (ob t.sndT) = ob _
      obtain ⟨n', h', t₁, s₁, e₁, e₂, hm⟩ :=
        mapOb₂_spec (.strength A B) (ob (S := S) t.fstT) (ob (S := S) t.sndT)
      rw [hm]
      have hE : ∀ v : g.World, posExt g S (v := v.1) (ob ((Comb.strength A B).tm (.pair t₁ s₁))) ↔
          posExt g S (v := v.1) (ob ((Comb.strength A B).tm t)) := fun v => by
        rw [posExt_congr (t := (Comb.strength A B).tm (.pair t₁ s₁)) (t' := s₁) rfl,
          posExt_congr (t := (Comb.strength A B).tm t) (t' := t.sndT) rfl, e₂]
      refine pos_ext (H := H) hE fun v hp hq => ?_
      obtain ⟨m, hmn, ha⟩ := hp.1.at_stage (max n n')
      have l₁ := (Nat.le_max_left n n').trans hmn
      have l₂ := (Nat.le_max_right n n').trans hmn
      obtain ⟨K₁, hK₁, o₁⟩ := pres_opened H l₂ ha.has.2 ha ((posExt_ob _ l₂ ha.has.2 ha).mp hp)
      obtain ⟨K₂, hK₂, o₂⟩ := pres_opened H l₁ ha.has.2 ha ((posExt_ob _ l₁ ha.has.2 ha).mp hq)
      have hmK : m ≤ max K₁ K₂ := hK₁.trans (Nat.le_max_left _ _)
      have hvK := Grow.has_up hmK ha.has.2
      have haK := arrow_of_le hmK ha
      have o₁' := (g.mono (Nat.le_max_left K₁ K₂)).opened o₁
      have o₂' := (g.mono (Nat.le_max_right K₁ K₂)).opened o₂
      rw [posVal_ob _ hp (l₂.trans hmK) hvK haK o₁', posVal_ob _ hq (l₁.trans hmK) hvK haK o₂']
      refine Prod.ext ?_ ?_
      · change val H v A (Term.move _ (Term.mono _ t₁.boxBody)) =
          val H v A (Term.move _ (Term.mono _ t.fstT.boxBody))
        rw [Term.move_mono, Term.move_mono,
          val_move v A _ (pm (l₂.trans hmK) hvK haK) (fun _ _ => rfl),
          val_move v A _ (pm (l₁.trans hmK) hvK haK) (fun _ _ => rfl)]
        exact val_boxAt_eq (H := H) v e₁.symm (l₂.trans hmK) (l₁.trans hmK) hvK hvK haK haK
      · exact diaAt_val_eq v e₂.symm (l₂.trans hmK) (l₁.trans hmK) hvK hvK haK haK o₁' o₂'
  | _, _, .boxDup h4 A, w, n, h, t => by
      change mapOb (.boxDup h4 A) (ob t) = ob _
      obtain ⟨n', h', t', e', hm⟩ := mapOb_spec (.boxDup h4 A) (ob (S := S) t)
      rw [hm]
      refine nec_ext (H := H) fun v hR => ?_
      obtain ⟨m, hmn, ha⟩ := hR.at_stage (max n n')
      have l₁ := (Nat.le_max_left n n').trans hmn
      have l₂ := (Nat.le_max_right n n').trans hmn
      have hv := ha.has.2
      rw [necVal_ob hR _ l₂ hv ha, necVal_ob hR _ l₁ hv ha]
      change ob _ = ob _
      refine nec_ext (H := H) fun u hu => ?_
      obtain ⟨k, hkm, hb⟩ := hu.at_stage m
      have hwu : (g.L k).Arrow w.1 u.1 := .trans h4 (arrow_of_le hkm ha) hb
      rw [necVal_ob hu _ hkm hb.has.2 hb, necVal_ob hu _ hkm hb.has.2 hb,
        dupB_val h4 l₂ hkm u hv hb.has.2 ha hb hwu, dupB_val h4 l₁ hkm u hv hb.has.2 ha hb hwu]
      exact val_boxAt_eq (H := H) u e'.symm _ _ _ _ _ _
  | _, _, .diaDup h4 A, w, n, h, t => by
      change mapOb (.diaDup h4 A) (ob t) = ob _
      obtain ⟨n', h', t', e', hm⟩ := mapOb_spec (.diaDup h4 A) (ob (S := S) t)
      rw [hm]
      refine nec_ext (H := H) fun v hR => ?_
      obtain ⟨m, hmn, ha⟩ := hR.at_stage (max n n')
      have l₁ := (Nat.le_max_left n n').trans hmn
      have l₂ := (Nat.le_max_right n n').trans hmn
      have hv := ha.has.2
      rw [necVal_ob hR _ l₂ hv ha, necVal_ob hR _ l₁ hv ha]
      change ob _ = ob _
      have key : ∀ u : g.World,
          posExt g S (v := u.1) (ob (S := S) (boxAt l₂ hv ha ((Comb.diaDup h4 A).tm t'))) ↔
          posExt g S (v := u.1) (ob (S := S) (boxAt l₁ hv ha ((Comb.diaDup h4 A).tm t))) := by
        intro u
        constructor
        · intro hp
          obtain ⟨k, hkm, hb⟩ := hp.1.at_stage m
          have hwu : (g.L k).Arrow w.1 u.1 := .trans h4 (arrow_of_le hkm ha) hb
          rw [posExt_ob _ hkm hb.has.2 hb, dupD_pres h4 l₂ hkm hv hb.has.2 ha hb hwu] at hp
          rw [posExt_ob _ hkm hb.has.2 hb, dupD_pres h4 l₁ hkm hv hb.has.2 ha hb hwu]
          exact (pres_ob e'.symm _ _ _ _ _ _).mp hp
        · intro hp
          obtain ⟨k, hkm, hb⟩ := hp.1.at_stage m
          have hwu : (g.L k).Arrow w.1 u.1 := .trans h4 (arrow_of_le hkm ha) hb
          rw [posExt_ob _ hkm hb.has.2 hb, dupD_pres h4 l₁ hkm hv hb.has.2 ha hb hwu] at hp
          rw [posExt_ob _ hkm hb.has.2 hb, dupD_pres h4 l₂ hkm hv hb.has.2 ha hb hwu]
          exact (pres_ob e' _ _ _ _ _ _).mp hp
      refine pos_ext (H := H) key fun u hp hq => ?_
      obtain ⟨k₀, hkm₀, hb₀⟩ := hp.1.at_stage m
      obtain ⟨K₁, hK₁, o₁⟩ := pres_opened H hkm₀ hb₀.has.2 hb₀
        ((posExt_ob _ hkm₀ hb₀.has.2 hb₀).mp hp)
      obtain ⟨K₂, hK₂, o₂⟩ := pres_opened H hkm₀ hb₀.has.2 hb₀
        ((posExt_ob _ hkm₀ hb₀.has.2 hb₀).mp hq)
      have hmK : m ≤ max K₁ K₂ := hkm₀.trans (hK₁.trans (Nat.le_max_left _ _))
      have hkK : k₀ ≤ max K₁ K₂ := hK₁.trans (Nat.le_max_left _ _)
      have huK := Grow.has_up hkK hb₀.has.2
      have hbK := arrow_of_le hkK hb₀
      have hwuK : (g.L (max K₁ K₂)).Arrow w.1 u.1 := .trans h4 (arrow_of_le hmK ha) hbK
      have o₁' := (g.mono (Nat.le_max_left K₁ K₂)).opened o₁
      have o₂' := (g.mono (Nat.le_max_right K₁ K₂)).opened o₂
      rw [posVal_ob _ hp hmK huK hbK o₁', posVal_ob _ hq hmK huK hbK o₂']
      have q₁ : (g.L (max K₁ K₂)).Opened (diaY t' u.1) := by
        rw [← dupD_idx h4 l₂ hmK hv huK ha t']; exact o₁'
      have q₂ : (g.L (max K₁ K₂)).Opened (diaY t u.1) := by
        rw [← dupD_idx h4 l₁ hmK hv huK ha t]; exact o₂'
      rw [dupD_val h4 l₂ hmK u hv huK ha hbK hwuK t' o₁' q₁,
        dupD_val h4 l₁ hmK u hv huK ha hbK hwuK t o₂' q₂]
      exact diaAt_val_eq u e'.symm _ _ _ _ _ _ q₁ q₂

end Canon

end V13
