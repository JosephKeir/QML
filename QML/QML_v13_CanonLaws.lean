import QML.QML_v13_CanonOps

/-!
# QML v13 — the canonical model's laws

The operations' laws (`Model.necMap_eval`, …) follow from `eval_val`: an operation on an object is
the combinator on a term for it, and the combinator commutes with moving (`Comb.tm_move`).  5's side
operations read the body along a move, and a move composed with a side move is the move from the far
world (`side_agree`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)} {H : Henk g S}

/-! ## Relations -/

/-- The relation symbols on objects: they hold of terms for them. -/
def relObj (g : Grow) (S : Set (Hyp σ)) (w : Pos) (r : σ.RelSyms)
    (d : Fin (σ.relArity r) → Obj (σ := σ) g S w .Var) : Prop :=
  ∃ (n : ℕ) (h : (g.L n).Has w) (ts : Fin (σ.relArity r) → Term σ (g.cx n w h).toView .Var),
    d = (fun i => ob (ts i)) ∧ Holds g S ⟨g.cx n w h, WFF.app r ts⟩

theorem relObj_ob {w : Pos} (r : σ.RelSyms) {n : ℕ} {h : (g.L n).Has w}
    (ts : Fin (σ.relArity r) → Term σ (g.cx n w h).toView .Var) :
    relObj g S w r (fun i => ob (ts i)) ↔ Holds g S ⟨g.cx n w h, WFF.app r ts⟩ := by
  refine ⟨fun ⟨m, hm, ss, e, hr⟩ => ?_, fun hr => ⟨n, h, ts, rfl, hr⟩⟩
  have l₁ := Nat.le_max_left m n
  have l₂ := Nat.le_max_right m n
  have hk := Grow.has_up l₁ hm
  have h₁ := (Holds.wk_iff (Grow.cx_inc l₁ hm hk) (Grow.cx_lim hk)).mpr hr
  rw [← Holds.wk_iff (Grow.cx_inc l₂ h hk) (Grow.cx_lim hk)]
  rw [WFF.wk, WFF.app_move] at h₁ ⊢
  refine Holds.rel_cong _ _ (fun i => ?_) _ h₁
  have := congrFun e i
  rw [← ob_wk l₁ (h' := hk) (ss i), ← ob_wk l₂ (h' := hk) (ts i), ob_eq_iff] at this
  exact Holds.map this (Proof.eqH_symm (Proof.hyp List.mem_cons_self))

/-! ## The operations' laws -/

theorem posVal_eq_of {w v : g.World} {A : VarType} {q q' : Obj (σ := σ) g S w.1 (.VTypeDia A)}
    (e : q = q') (hp : posExt g S (v := v.1) q) (hp' : posExt g S (v := v.1) q') :
    posVal H q hp = posVal H q' hp' := by
  subst e
  rfl

/-- A stage where a present witness is opened. -/
theorem opened_stage (H : Henk g S) {w v : g.World} {A : VarType} {n : ℕ} {h : (g.L n).Has w.1}
    {t : Term σ (g.cx n w.1 h).toView (.VTypeDia A)} (hp : posExt g S (v := v.1) (ob t))
    (n₀ : ℕ) : ∃ K, n₀ ≤ K ∧ ∃ hK : n ≤ K, ∃ hv : (g.L K).Has v.1, ∃ ha : (g.L K).Arrow w.1 v.1,
      (g.L K).Opened (diaY t v.1) := by
  obtain ⟨m, hm, ha⟩ := hp.1.at_stage (max n₀ n)
  have l := (Nat.le_max_right n₀ n).trans hm
  obtain ⟨K, hK, ho⟩ := pres_opened H l ha.has.2 ha ((posExt_ob t l ha.has.2 ha).mp hp)
  exact ⟨K, (Nat.le_max_left n₀ n).trans (hm.trans hK), l.trans hK, Grow.has_up hK ha.has.2,
    arrow_of_le hK ha, ho⟩

theorem necMap_eval {w v : g.World} {A B : VarType} (G : Comb σ A B)
    (q : Obj (σ := σ) g S w.1 (.VTypeBox A)) (hv : Acc g w.1 v.1) :
    necVal H ((cops H).necMap G q) hv = Comb.eval (cframe H) (cops H) G v (necVal H q hv) := by
  obtain ⟨n, h, t, rfl⟩ := exists_ob q
  have e : (cops H).necMap G (ob t) = ob ((Comb.boxMap G).tm t) := eval_val (.boxMap G) w t
  rw [e]
  obtain ⟨m, hm, ha⟩ := hv.at_stage n
  rw [necVal_ob hv _ hm ha.has.2 ha, necVal_ob hv _ hm ha.has.2 ha]
  change val H v B (Term.move _ (G.tm t.boxBody)) = _
  rw [Comb.tm_move, ← eval_val G v]
  rfl

theorem necPair_eval {w v : g.World} {A B : VarType} (a : Obj (σ := σ) g S w.1 (.VTypeBox A))
    (b : Obj (σ := σ) g S w.1 (.VTypeBox B)) (hv : Acc g w.1 v.1) :
    necVal H ((cops H).necPair a b) hv =
      ((necVal H a hv, necVal H b hv) : (cframe H).Dom A v × (cframe H).Dom B v) := by
  obtain ⟨n, h, t, s, rfl, rfl⟩ := exists_ob₂ a b
  have e : (cops H).necPair (ob t) (ob s) = ob ((Comb.boxPair A B).tm (.pair t s)) :=
    eval_val (.boxPair A B) w (.pair t s)
  rw [e]
  obtain ⟨m, hm, ha⟩ := hv.at_stage n
  rw [necVal_ob hv _ hm ha.has.2 ha, necVal_ob hv _ hm ha.has.2 ha, necVal_ob hv _ hm ha.has.2 ha]
  rfl

theorem posMap_ext {w v : g.World} {A B : VarType} (G : Comb σ A B)
    (p : Obj (σ := σ) g S w.1 (.VTypeDia A)) :
    posExt g S (v := v.1) ((cops H).posMap G p) ↔ posExt g S (v := v.1) p := by
  obtain ⟨n, h, t, rfl⟩ := exists_ob p
  have e : (cops H).posMap G (ob t) = ob ((Comb.diaMap G).tm t) := eval_val (.diaMap G) w t
  rw [e]
  exact posExt_congr rfl

theorem posMap_val {w v : g.World} {A B : VarType} (G : Comb σ A B)
    (p : Obj (σ := σ) g S w.1 (.VTypeDia A)) (hv : posExt g S (v := v.1) ((cops H).posMap G p)) :
    posVal H ((cops H).posMap G p) hv =
      Comb.eval (cframe H) (cops H) G v (posVal H p ((posMap_ext G p).mp hv)) := by
  obtain ⟨n, h, t, rfl⟩ := exists_ob p
  have e : (cops H).posMap G (ob t) = ob ((Comb.diaMap G).tm t) := eval_val (.diaMap G) w t
  have hv' := (posMap_ext (H := H) G (ob t)).mp hv
  rw [posVal_eq_of e hv ((posExt_congr (t := (Comb.diaMap G).tm t) (t' := t) rfl).mpr hv')]
  obtain ⟨K, -, hK, hvK, haK, ho⟩ := opened_stage H hv' 0
  rw [posVal_ob ((Comb.diaMap G).tm t) _ hK hvK haK ho, posVal_ob t _ hK hvK haK ho]
  change val H v B (Term.move _ (G.tm t.diaBody)) = _
  rw [Comb.tm_move, ← eval_val G v]
  rfl

theorem posStrength_ext {w v : g.World} {A B : VarType} (a : Obj (σ := σ) g S w.1 (.VTypeBox A))
    (p : Obj (σ := σ) g S w.1 (.VTypeDia B)) :
    posExt g S (v := v.1) ((cops H).posStrength a p) ↔ posExt g S (v := v.1) p := by
  obtain ⟨n, h, t, s, rfl, rfl⟩ := exists_ob₂ a p
  have e : (cops H).posStrength (ob t) (ob s) = ob ((Comb.strength A B).tm (.pair t s)) :=
    eval_val (.strength A B) w (.pair t s)
  rw [e]
  exact posExt_congr rfl

theorem posStrength_val {w v : g.World} {A B : VarType} (a : Obj (σ := σ) g S w.1 (.VTypeBox A))
    (p : Obj (σ := σ) g S w.1 (.VTypeDia B))
    (hv : posExt g S (v := v.1) ((cops H).posStrength a p)) :
    posVal H ((cops H).posStrength a p) hv =
      ((necVal H a (posExt_acc ((posStrength_ext a p).mp hv)),
        posVal H p ((posStrength_ext a p).mp hv)) : (cframe H).Dom A v × (cframe H).Dom B v) := by
  obtain ⟨n, h, t, s, rfl, rfl⟩ := exists_ob₂ a p
  have e : (cops H).posStrength (ob t) (ob s) = ob ((Comb.strength A B).tm (.pair t s)) :=
    eval_val (.strength A B) w (.pair t s)
  have hv' := (posStrength_ext (H := H) (ob t) (ob s)).mp hv
  rw [posVal_eq_of e hv
    ((posExt_congr (t := (Comb.strength A B).tm (.pair t s)) (t' := s) rfl).mpr hv')]
  obtain ⟨K, -, hK, hvK, haK, ho⟩ := opened_stage H hv' 0
  rw [posVal_ob ((Comb.strength A B).tm (.pair t s)) _ hK hvK haK ho, posVal_ob s _ hK hvK haK ho,
    necVal_ob (posExt_acc hv') t hK hvK haK]
  refine Prod.ext ?_ rfl
  change val H v A (Term.move _ (Term.mono _ t.boxBody)) = _
  rw [Term.move_mono]
  exact val_move v A _ _ (fun _ _ => rfl) _

theorem necDup_eval (h4 : ModalSys.Four = true) {w v u : g.World} {A : VarType}
    (q : Obj (σ := σ) g S w.1 (.VTypeBox A)) (hv : Acc g w.1 v.1) (hu : Acc g v.1 u.1) :
    necVal H (necVal H ((cops H).necDup h4 q) hv : Obj (σ := σ) g S v.1 (.VTypeBox A)) hu =
      necVal H q ((cframe H).trans h4 hv hu) := by
  obtain ⟨n, h, t, rfl⟩ := exists_ob q
  have e : (cops H).necDup h4 (ob t) = ob ((Comb.boxDup h4 A).tm t) := eval_val (.boxDup h4 A) w t
  rw [e]
  obtain ⟨m, hm, ha⟩ := hv.at_stage n
  rw [necVal_ob hv _ hm ha.has.2 ha]
  obtain ⟨k, hk, hb⟩ := hu.at_stage m
  have hwu : (g.L k).Arrow w.1 u.1 := .trans h4 (arrow_of_le hk ha) hb
  change necVal H (ob (boxAt hm ha.has.2 ha ((Comb.boxDup h4 A).tm t))) hu = _
  rw [necVal_ob hu _ hk hb.has.2 hb, dupB_val h4 hm hk u ha.has.2 hb.has.2 ha hb hwu,
    necVal_ob _ t (hm.trans hk) hb.has.2 hwu]

theorem posDup_ext (h4 : ModalSys.Four = true) {w v u : g.World} {A : VarType}
    (q : Obj (σ := σ) g S w.1 (.VTypeDia A)) (hv : Acc g w.1 v.1) :
    posExt g S (v := u.1) (necVal H ((cops H).posDup h4 q) hv : Obj (σ := σ) g S v.1 (.VTypeDia
        A)) ↔
      Acc g v.1 u.1 ∧ posExt g S (v := u.1) q := by
  obtain ⟨n, h, t, rfl⟩ := exists_ob q
  have e : (cops H).posDup h4 (ob t) = ob ((Comb.diaDup h4 A).tm t) := eval_val (.diaDup h4 A) w t
  rw [e]
  obtain ⟨m, hm, ha⟩ := hv.at_stage n
  rw [necVal_ob hv _ hm ha.has.2 ha]
  change posExt g S (ob (boxAt hm ha.has.2 ha ((Comb.diaDup h4 A).tm t))) ↔ _
  constructor
  · intro hp
    obtain ⟨k, hk, hb⟩ := hp.1.at_stage m
    have hwu : (g.L k).Arrow w.1 u.1 := .trans h4 (arrow_of_le hk ha) hb
    rw [posExt_ob _ hk hb.has.2 hb, dupD_pres h4 hm hk ha.has.2 hb.has.2 ha hb hwu] at hp
    exact ⟨⟨k, hb⟩, (posExt_ob t (hm.trans hk) hb.has.2 hwu).mpr hp⟩
  · rintro ⟨hb', hp⟩
    obtain ⟨k, hk, hb⟩ := hb'.at_stage m
    have hwu : (g.L k).Arrow w.1 u.1 := .trans h4 (arrow_of_le hk ha) hb
    rw [posExt_ob _ hk hb.has.2 hb, dupD_pres h4 hm hk ha.has.2 hb.has.2 ha hb hwu]
    exact (posExt_ob t (hm.trans hk) hb.has.2 hwu).mp hp

theorem posDup_val (h4 : ModalSys.Four = true) {w v u : g.World} {A : VarType}
    (q : Obj (σ := σ) g S w.1 (.VTypeDia A)) (hv : Acc g w.1 v.1)
    (hu : posExt g S (v := u.1)
      (necVal H ((cops H).posDup h4 q) hv : Obj (σ := σ) g S v.1 (.VTypeDia A)))
    (hu' : posExt g S (v := u.1) q) :
    posVal H (necVal H ((cops H).posDup h4 q) hv : Obj (σ := σ) g S v.1 (.VTypeDia A)) hu =
      posVal H q hu' := by
  obtain ⟨n, h, t, rfl⟩ := exists_ob q
  obtain ⟨m, hm, ha⟩ := hv.at_stage n
  have E : (necVal H ((cops H).posDup h4 (ob t)) hv : Obj (σ := σ) g S v.1 (.VTypeDia A)) =
      ob (boxAt hm ha.has.2 ha ((Comb.diaDup h4 A).tm t)) := by
    have e : (cops H).posDup h4 (ob t) = ob ((Comb.diaDup h4 A).tm t) :=
      eval_val (.diaDup h4 A) w t
    rw [e, necVal_ob hv _ hm ha.has.2 ha]
    rfl
  have hY : posExt g S (v := u.1) (ob (S := S) (boxAt hm ha.has.2 ha ((Comb.diaDup h4 A).tm t))) :=
    E ▸ hu
  rw [posVal_eq_of E hu hY]
  obtain ⟨K, hmK, -, huK, hbK, ho⟩ := opened_stage H hY m
  have hwuK : (g.L K).Arrow w.1 u.1 := .trans h4 (arrow_of_le hmK ha) hbK
  have ho' : (g.L K).Opened (diaY t u.1) := by rw [← dupD_idx h4 hm hmK ha.has.2 huK ha t]; exact ho
  rw [posVal_ob _ hY hmK huK hbK ho, dupD_val h4 hm hmK u ha.has.2 huK ha hbK hwuK t ho ho',
    posVal_ob t hu' (hm.trans hmK) huK hwuK ho']

/-! ## 5's side operations -/

theorem side_free {k : ℕ} {w v : Pos} (hw : (g.L k).Has w) (hv : (g.L k).Has v) :
    ((g.cx k w hw).toView.push true).tree.Free v :=
  ((g.cx k w hw).toView.tree_push true).sk.free v ((g.C k).thawed v hv)

theorem side_nec (h5 : ModalSys.Five = true) {n k : ℕ} (hk : n ≤ k) {w v u : g.World}
    {hv : (g.L n).Has v.1} (hw : (g.L k).Has w.1) (ha : (g.L k).Arrow w.1 v.1) {A : VarType}
    (t : Term σ (g.cx n v.1 hv).toView (.VTypeBox A)) (hu : Acc g w.1 u.1)
    (hvu : Acc g v.1 u.1) :
    necVal H (ob (.boxtm (Term.move (push_side h5 hk hw ha) t.boxBody))) hu = necVal H (ob
        t) hvu := by
  obtain ⟨K, hK, hb⟩ := hu.at_stage k
  have hvuK : (g.L K).Arrow v.1 u.1 :=
    .eucl h5 ((g.C K).thawed _ ((g.mono hK).sk.has _ ha.has.2)) (arrow_of_le hK ha) hb
  rw [necVal_ob hu _ hK hb.has.2 hb, necVal_ob hvu t (hk.trans hK) hb.has.2 hvuK]
  change val H u A (Term.move _ (Term.move _ t.boxBody)) = val H u A (Term.move _ t.boxBody)
  rw [Term.move_comp]
  exact val_move u A _ _ (upd_comp_new (V := (g.cx n v.1 hv).toView) (f := true)
    (fun hb' => (g.cx k w.1 hw).toView.not_has_new ((g.mono hk).sk.has _ hb'))) t.boxBody

theorem necSide_eval (h5 : ModalSys.Five = true) {w v u : g.World} (hR : Acc g w.1 v.1)
    {A : VarType} (q : Obj (σ := σ) g S v.1 (.VTypeBox A)) (hu : Acc g w.1 u.1) :
    necVal H ((cops H).necSide h5 hR q) hu = necVal H q ((cframe H).eucl h5 hR hu) := by
  change necVal H (sideNec h5 hR q) hu = _
  unfold sideNec
  refine (side_nec h5 (accStage_spec hR _).1 (accStage_spec hR _).2.has.1 (accStage_spec hR _).2
    _ hu ((cframe H).eucl h5 hR hu)).trans ?_
  rw [← (Classical.choice (Rep.nonempty q)).eq]

/-- 5: a possible object of `v`, as a term at `w`. -/
noncomputable def sideTm (h5 : ModalSys.Five = true) {n k : ℕ} (hk : n ≤ k) {w v : Pos}
    {hv : (g.L n).Has v} (hw : (g.L k).Has w) (ha : (g.L k).Arrow w v) {A : VarType}
    (t : Term σ (g.cx n v hv).toView (.VTypeDia A)) : Term σ (g.cx k w hw).toView (.VTypeDia A) :=
  .diatm _ (t.diaIdx_wit.imp fun _ hy => poss_side h5 hk hw ha hy)
    (Term.move ((push_side h5 hk hw ha).openW _ (View.Poss.wit t.diaIdx_wit) _) t.diaBody)

theorem side_agree {n k : ℕ} (hk : n ≤ k) {w v u : Pos} {hv : (g.L n).Has v}
    (hw : (g.L k).Has w) :
    ∀ p, ((g.cx n v hv).toView.push true).tree.Has p →
      upd (fun p => p) (g.cx k w hw).new u (upd (fun p => p) (g.cx n v hv).new (g.cx k w hw).new
          p) =
      upd (fun p => p) (g.cx n v hv).new u p :=
  upd_comp_new (V := (g.cx n v hv).toView) (f := true)
    (fun hb' => (g.cx k w hw).toView.not_has_new ((g.mono hk).sk.has _ hb'))

theorem side_idx (h5 : ModalSys.Five = true) {n k : ℕ} (hk : n ≤ k) {w v u : Pos}
    {hv : (g.L n).Has v} (hw : (g.L k).Has w) (ha : (g.L k).Arrow w v) {A : VarType}
    (t : Term σ (g.cx n v hv).toView (.VTypeDia A)) :
    diaY (sideTm h5 hk hw ha t) u = diaY t u := by
  change (t.diaIdx.move _).move _ = t.diaIdx.move _
  rw [VarSymb.move_move]
  obtain ⟨X, hX⟩ := t.diaIdx_wit
  exact VarSymb.move_congr (hX.1.2.all.imp (side_agree hk hw))

theorem side_pres (h5 : ModalSys.Five = true) {n k K : ℕ} (hk : n ≤ k) (hK : k ≤ K) {w v u : Pos}
    {hv : (g.L n).Has v} (hw : (g.L k).Has w) (ha : (g.L k).Arrow w v) (hu : (g.L K).Has u)
    (hb : (g.L K).Arrow w u) (hvu : (g.L K).Arrow v u) {A : VarType}
    (t : Term σ (g.cx n v hv).toView (.VTypeDia A)) :
    Pres g S hK hu hb (sideTm h5 hk hw ha t) ↔ Pres g S (hk.trans hK) hu hvu t := by
  unfold Pres
  rw [WFF.optx_congr (side_idx h5 hk hw ha t) _ (diaY_wit (hk.trans hK) hu hvu t) rfl]
  exact Iff.rfl

theorem side_val (h5 : ModalSys.Five = true) {n k K : ℕ} (hk : n ≤ k) (hK : k ≤ K) {w v : Pos}
    (u : g.World) {hv : (g.L n).Has v} (hw : (g.L k).Has w) (ha : (g.L k).Arrow w v)
    (hu : (g.L K).Has u.1) (hb : (g.L K).Arrow w u.1) (hvu : (g.L K).Arrow v u.1) {A : VarType}
    (t : Term σ (g.cx n v hv).toView (.VTypeDia A))
    (ho : (g.L K).Opened (diaY (sideTm h5 hk hw ha t) u.1)) (ho' : (g.L K).Opened (diaY t u.1)) :
    val H u A (diaAt hK hu hb (sideTm h5 hk hw ha t) ho) =
      val H u A (diaAt (hk.trans hK) hu hvu t ho') := by
  change val H u A (Term.move _ (Term.move _ t.diaBody)) = val H u A (Term.move _ t.diaBody)
  rw [Term.move_comp]
  exact val_move u A _ _ (fun p hp => side_agree hk hw p (View.has_openW hp)) t.diaBody

theorem side_eucl (h5 : ModalSys.Five = true) {k K : ℕ} (hK : k ≤ K) {w v u : Pos}
    (ha : (g.L k).Arrow w v) (hb : (g.L K).Arrow w u) : (g.L K).Arrow v u :=
  .eucl h5 ((g.C K).thawed _ ((g.mono hK).sk.has _ ha.has.2)) (arrow_of_le hK ha) hb

theorem side_ext (h5 : ModalSys.Five = true) {n k : ℕ} (hk : n ≤ k) {w v u : Pos}
    {hv : (g.L n).Has v} (hw : (g.L k).Has w) (ha : (g.L k).Arrow w v) {A : VarType}
    (t : Term σ (g.cx n v hv).toView (.VTypeDia A)) :
    posExt g S (v := u) (ob (sideTm h5 hk hw ha t)) ↔ Acc g w u ∧ posExt g S (v := u) (ob t) := by
  constructor
  · intro hp
    have hwu := hp.1
    obtain ⟨K, hK, hb⟩ := hwu.at_stage k
    rw [posExt_ob _ hK hb.has.2 hb, side_pres h5 hk hK hw ha hb.has.2 hb (side_eucl h5 hK ha hb)]
      at hp
    exact ⟨hwu, (posExt_ob t (hk.trans hK) hb.has.2 (side_eucl h5 hK ha hb)).mpr hp⟩
  · rintro ⟨hwu, hp⟩
    obtain ⟨K, hK, hb⟩ := hwu.at_stage k
    rw [posExt_ob _ hK hb.has.2 hb, side_pres h5 hk hK hw ha hb.has.2 hb (side_eucl h5 hK ha hb)]
    exact (posExt_ob t (hk.trans hK) hb.has.2 (side_eucl h5 hK ha hb)).mp hp

theorem side_posVal (h5 : ModalSys.Five = true) {n k : ℕ} (hk : n ≤ k) {w v u : g.World}
    {hv : (g.L n).Has v.1} (hw : (g.L k).Has w.1) (ha : (g.L k).Arrow w.1 v.1) {A : VarType}
    (t : Term σ (g.cx n v.1 hv).toView (.VTypeDia A))
    (hp : posExt g S (v := u.1) (ob (sideTm h5 hk hw ha t))) (hp' : posExt g S (v := u.1) (ob t)) :
    posVal H (ob (sideTm h5 hk hw ha t)) hp = posVal H (ob t) hp' := by
  obtain ⟨K, hkK, -, huK, hbK, ho⟩ := opened_stage H hp k
  have ho' : (g.L K).Opened (diaY t u.1) := by rw [← side_idx h5 hk hw ha t]; exact ho
  rw [posVal_ob _ hp hkK huK hbK ho, side_val h5 hk hkK u hw ha huK hbK (side_eucl h5 hkK ha hbK)
    t ho ho', posVal_ob t hp' (hk.trans hkK) huK (side_eucl h5 hkK ha hbK) ho']

theorem posSide_ext (h5 : ModalSys.Five = true) {w v : g.World} (hR : Acc g w.1 v.1)
    {A : VarType} (q : Obj (σ := σ) g S v.1 (.VTypeDia A)) (u : g.World) :
    posExt g S (v := u.1) ((cops H).posSide h5 hR q) ↔ Acc g w.1 u.1 ∧ posExt g S (v := u.1) q := by
  have e := (Classical.choice (Rep.nonempty q)).eq
  refine (side_ext h5 (accStage_spec hR _).1 (accStage_spec hR _).2.has.1 (accStage_spec hR _).2
    (Classical.choice (Rep.nonempty q)).t).trans ?_
  rw [← e]

theorem posSide_val (h5 : ModalSys.Five = true) {w v : g.World} (hR : Acc g w.1 v.1)
    {A : VarType} (q : Obj (σ := σ) g S v.1 (.VTypeDia A)) (u : g.World)
    (hu : posExt g S (v := u.1) ((cops H).posSide h5 hR q)) (hu' : posExt g S (v := u.1) q) :
    posVal H ((cops H).posSide h5 hR q) hu = posVal H q hu' := by
  have e := (Classical.choice (Rep.nonempty q)).eq
  have hu'' : posExt g S (v := u.1) (ob (Classical.choice (Rep.nonempty q)).t) := by
    rw [← e]; exact hu'
  exact (side_posVal h5 (accStage_spec hR _).1 (accStage_spec hR _).2.has.1
    (accStage_spec hR _).2 (Classical.choice (Rep.nonempty q)).t hu hu'').trans
    (posVal_eq_of e.symm _ _)

/-! ## The strong laws -/

/-- An address of a tree stays put where a map fixes the tree. -/
theorem move_fix {ρ : Pos → Pos} {L : Tree} {o : VarSymb} {T : VarType} (ho : L.Ref o T)
    (h : ∀ p, L.Has p → ρ p = p) : o.move ρ = o :=
  (VarSymb.move_congr (ho.all.imp h)).trans (VarSymb.move_self o)

/-- A necessary address, read along a move: the value it names there. -/
theorem boxAt_eta {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w} (hv : (g.L m).Has v)
    (ha : (g.L m).Arrow w v) {A : VarType} {o : VarSymb}
    (ho : (g.cx n w h).toView.Ty o (.VTypeBox A))
    (ho' : (g.cx m v hv).toView.Ty (.step o (.box v)) A) :
    boxAt hm hv ha (Term.eta (σ := σ) (.VTypeBox A) o ho) = Term.eta A _ ho' := by
  unfold boxAt
  simp only [Term.eta, Term.boxBody]
  rw [Term.move_eta]
  refine Term.eta_congr A ?_ _ _
  change VarSymb.step (o.move _) (.box (upd _ _ v _)) = _
  rw [upd_self, move_fix ho.2 (fun p hp => upd_ne ((g.cx n w h).toView.ne_new hp))]

/-- An address, weakened. -/
theorem wk_eta {V V' : View} (hi : V.Inc V') (T : VarType) {o : VarSymb} (ho : V.Ty o T)
    (ho' : V'.Ty o T) : Term.wk hi (Term.eta (σ := σ) T o ho) = Term.eta T o ho' := by
  rw [Term.wk, Term.move_eta]
  exact Term.eta_congr T (VarSymb.move_self o) _ _

theorem onto_pos {w v : g.World} {t b : Bool} (h : ModalSys.onto t b w v) :
    ModalSys.onto t b w.1 v.1 :=
  h.imp (fun h => ⟨h.1, h.2.1, congrArg Subtype.val h.2.2⟩) id

theorem boxOnto {w v : g.World} (hs : ModalSys.onto ModalSys.TStrong ModalSys.BStrong w v)
    (hR : Acc g w.1 v.1) {A : VarType} (a : (cframe H).Dom A v) :
    ∃ q : Obj (σ := σ) g S w.1 (.VTypeBox A), necVal H q hR = a := by
  obtain ⟨n₀, h₀, t, rfl⟩ := exists_val (H := H) v A a
  obtain ⟨n, hn, ha⟩ := hR.at_stage n₀
  obtain ⟨k, hk, hp', hq', hf⟩ := H.cover (.box (onto_pos hs) ha A) ha.has.1 ha.has.2
    (Term.wk (Grow.cx_inc hn h₀ ha.has.2).view t)
  obtain ⟨K₀, hx, -⟩ := id hf
  have hKk : k ≤ max K₀ k := Nat.le_max_right _ _
  have hin := hx.up (Nat.le_max_left K₀ k)
  have hwK := Grow.has_up hKk hp'
  have hvK := Grow.has_up hKk hq'
  have haK := arrow_of_le (hk.trans hKk) ha
  have hty : (g.cx (max K₀ k) w.1 hwK).toView.Ty (.root ((g.C k).lone w.1 hp').newRoot)
      (.VTypeBox A) :=
    ⟨rfl, hin.tree.ref (((g.C k).lone w.1 hp').toView.ty_newRoot (.VTypeBox A)).2⟩
  have hty' : (g.cx (max K₀ k) v.1 hvK).toView.Ty
      (.step (.root ((g.C k).lone w.1 hp').newRoot) (.box v.1)) A :=
    ⟨rfl, hty.2, haK⟩
  refine ⟨ob (Term.eta _ _ hty), ?_⟩
  rw [necVal_ob hR _ (le_refl _) hvK haK, boxAt_eta _ _ _ hty hty']
  have E := (val_eq_iff (H := H) v A).mpr
    ((eqH_at (Δ := _) (k := max K₀ k) ⟨hin.tree, hin.sd⟩ hvK _ _ ⟨hin.tree, rfl⟩).mp hf)
  refine Eq.trans ?_ (E.trans ?_)
  · exact congrArg (val H v A) (wk_eta _ _ _ hty').symm
  · rw [← Term.wk_le, Term.wk_wk, Term.wk_wk, Term.wk_wk]
    exact val_wk v A ((hn.trans hk).trans hKk) t

/-- A possible address's witness, read at `v`. -/
theorem diaY_eta {n : ℕ} {w : Pos} {h : (g.L n).Has w} {A : VarType} {o : VarSymb}
    (ho : (g.cx n w h).toView.Ty o (.VTypeDia A)) (v : Pos) :
    diaY (Term.eta (σ := σ) (.VTypeDia A) o ho) v = .step o (.dia v) := by
  change VarSymb.step (o.move _) (.dia (upd _ _ v _)) = _
  rw [upd_self, move_fix ho.2 (fun p hp => upd_ne ((g.cx n w h).toView.ne_new hp))]

/-- A possible address's content, read at `v`: the content it names there. -/
theorem diaAt_eta {n K : ℕ} (hK : n ≤ K) {w v : Pos} {h : (g.L n).Has w}
    (hv : (g.L K).Has v) (ha : (g.L K).Arrow w v) {A : VarType} {o : VarSymb}
    (ho : (g.cx n w h).toView.Ty o (.VTypeDia A))
    (hop : (g.L K).Opened (diaY (Term.eta (σ := σ) (.VTypeDia A) o ho) v))
    (ho' : (g.cx K v hv).toView.Ty (.step o (.dia v)) A) :
    diaAt hK hv ha _ hop = Term.eta A _ ho' := by
  unfold diaAt
  simp only [Term.eta, Term.diaBody]
  rw [Term.move_eta]
  refine Term.eta_congr A ?_ _ _
  change VarSymb.step (o.move _) (.dia (upd _ _ v _)) = _
  rw [upd_self, move_fix ho.2 (fun p hp => upd_ne ((g.cx n w h).toView.ne_new hp))]

theorem diaOnto {w v : g.World} (hs : ModalSys.onto ModalSys.TStrongW ModalSys.BStrongW w v)
    (hR : Acc g w.1 v.1) {A : VarType} (a : (cframe H).Dom A v) :
    ∃ (q : Obj (σ := σ) g S w.1 (.VTypeDia A)) (hp : posExt g S (v := v.1) q),
      posVal H q hp = a := by
  obtain ⟨n₀, h₀, t, rfl⟩ := exists_val (H := H) v A a
  obtain ⟨n, hn, ha⟩ := hR.at_stage n₀
  obtain ⟨k, hk, hp', hq', hf⟩ := H.cover (.dia (onto_pos hs) ha A) ha.has.1 ha.has.2
    (Term.wk (Grow.cx_inc hn h₀ ha.has.2).view t)
  obtain ⟨K₀, hx, -⟩ := id hf
  have hKk : k ≤ max K₀ k := Nat.le_max_right _ _
  have hin := hx.up (Nat.le_max_left K₀ k)
  have hwK := Grow.has_up hKk hp'
  have hvK := Grow.has_up hKk hq'
  have haK := arrow_of_le (hk.trans hKk) ha
  have hty : (g.cx (max K₀ k) w.1 hwK).toView.Ty (.root ((g.C k).lone w.1 hp').newRoot)
      (.VTypeDia A) :=
    ⟨rfl, hin.tree.ref (((g.C k).lone w.1 hp').toView.ty_newRoot (.VTypeDia A)).2⟩
  have hy : ∃ X, (g.cx (max K₀ k) v.1 hvK).Wit
      (.step (.root ((g.C k).lone w.1 hp').newRoot) (.dia v.1)) X := ⟨A, rfl, hty.2, haK⟩
  have hP : posExt g S (v := v.1) (ob (Term.eta (σ := σ) (.VTypeDia A) _ hty)) := by
    refine (posExt_ob _ (le_refl _) hvK haK).mpr ?_
    have h1 := hf.map (Proof.optx_top (Proof.hyp List.mem_cons_self))
    have h2 := (Holds.optx_top_iff (Δ' := g.cx (max K₀ k) v.1 hvK)
      ⟨⟨hin.tree, rfl⟩, hin.sd, List.nil_prefix⟩ (Grow.cx_lim hvK) _ hy).mpr h1
    unfold Pres
    rw [WFF.optx_congr (diaY_eta hty v.1) _ hy rfl]
    exact h2
  refine ⟨_, hP, ?_⟩
  obtain ⟨K₂, -, hK₂, hv₂, ha₂, ho⟩ := opened_stage H hP (max K₀ k)
  have ho₂ : (g.L K₂).Opened (.step (.root ((g.C k).lone w.1 hp').newRoot) (.dia v.1)) := by
    rw [← diaY_eta hty v.1]; exact ho
  rw [posVal_ob _ hP hK₂ hv₂ ha₂ ho,
    diaAt_eta hK₂ hv₂ ha₂ hty ho ⟨rfl, (g.mono hK₂).ref hty.2, ha₂, ho₂⟩]
  have inc₂ := (⟨⟨(hin.up hK₂).tree, rfl⟩, (hin.up hK₂).sd, List.nil_prefix⟩ :
    Ctx.Inc _ (g.cx K₂ v.1 hv₂))
  have h3 := (Holds.wk_iff inc₂ (Grow.cx_lim hv₂)).mpr hf
  have h4 := h3.map (Proof.optx_open (Δ := g.cx K₂ v.1 hv₂) ho₂ (Proof.hyp List.mem_cons_self))
  rw [WFF.eqH_move, WFF.eqH_mono] at h4
  have E := (val_eq_iff (H := H) v A).mpr
    ((eqH_at (Δ := g.cx K₂ v.1 hv₂) ⟨Tree.Le.refl _, rfl⟩ hv₂ _ _ (View.Inc.refl _)).mp h4)
  rw [Term.wk_self, Term.wk_self, Term.move_eta, Term.mono_eta] at E
  refine Eq.trans ?_ (E.trans ?_)
  · exact congrArg (val H v A) (Term.eta_congr A (VarSymb.move_self _).symm _ _)
  · rw [Term.mono_mono, Term.move_mono, Term.mono_move, Term.wk, Term.wk, Term.move_comp,
      Term.move_comp]
    exact (val_move v A _ (Grow.cx_inc (((hn.trans hk).trans hKk).trans hK₂) h₀ hv₂).view.moves
      (fun _ _ => rfl) t).trans (val_wk v A (((hn.trans hk).trans hKk).trans hK₂) t)

/-- 4: a necessary address, duplicated and read along a move: the address kept. -/
theorem boxAt_dup_eta (h4 : ModalSys.Four = true) {n m : ℕ} (hm : n ≤ m) {w v : Pos}
    {h : (g.L n).Has w} (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : VarType}
    {o : VarSymb} (ho : (g.cx n w h).toView.Ty o (.VTypeBox A))
    (ho' : (g.cx m v hv).toView.tree.Ref o (.VTypeBox A))
    (ha' : ((g.cx m v hv).toView.push true).tree.Arrow o.pos (g.cx m v hv).toView.new) :
    boxAt hm hv ha ((Comb.boxDup (σ := σ) h4 A).tm (Term.eta (.VTypeBox A) o ho)) =
      Term.liftB o ho' ha' := by
  simp only [boxAt, Comb.tm, Term.eta, Term.boxBody, Term.liftB, Term.move, Term.move_eta]
  refine congrArg Term.boxtm (Term.eta_congr A ?_ _ _)
  simp only [VarSymb.move, Step.move, upd_self]
  have hfix : ∀ p, (g.L n).Has p → p ≠ (g.cx n w h).new ∧
      p ≠ ((g.cx n w h).toView.push true).new := fun p hp =>
    ⟨(g.cx n w h).toView.ne_new hp,
      ((g.cx n w h).toView.push true).ne_new (((g.cx n w h).toView.tree_push true).sk.has _ hp)⟩
  rw [move_fix ho.2 (fun p hp => upd_ne (hfix p hp).1),
    move_fix ho.2 (fun p hp => by rw [upd_ne (hfix p hp).2, upd_ne (hfix p hp).1])]

/-- An address read one move on, weakened. -/
theorem wk_liftB {V V' : View} (hi : V.Inc V') {A : VarType}
    {o : VarSymb} (ho : V.tree.Ref o (.VTypeBox A)) (ha : (V.push true).tree.Arrow o.pos V.new)
    (ho' : V'.tree.Ref o (.VTypeBox A)) (ha' : (V'.push true).tree.Arrow o.pos V'.new) :
    Term.wk hi (Term.liftB (σ := σ) o ho ha) = Term.liftB o ho' ha' := by
  simp only [Term.wk, Term.liftB, Term.move, Term.move_eta]
  refine congrArg Term.boxtm (Term.eta_congr A ?_ _ _)
  simp only [VarSymb.move, Step.move, upd_self]
  rw [move_fix ho (fun p hp => upd_ne (V.ne_new hp))]

theorem fBox (h4 : ModalSys.Four = true) (hs : ModalSys.FourStrong = true) {A : VarType}
    {w v : g.World} (hR : Acc g w.1 v.1) (q : Obj (σ := σ) g S v.1 (.VTypeBox A)) :
    ∃ m : Obj (σ := σ) g S w.1 (.VTypeBox A),
      (necVal H ((cops H).necDup h4 m) hR : Obj (σ := σ) g S v.1 (.VTypeBox A)) = q := by
  obtain ⟨n₀, h₀, t, rfl⟩ := exists_ob q
  obtain ⟨n, hn, ha⟩ := hR.at_stage n₀
  obtain ⟨k, hk, hp', hq', hf⟩ := H.cover (.liftB (Or.inl ⟨h4, hs, ha⟩) A) ha.has.1 ha.has.2
    (Term.wk (Grow.cx_inc hn h₀ ha.has.2).view t)
  obtain ⟨K₀, hx, -⟩ := id hf
  have hKk : k ≤ max K₀ k := Nat.le_max_right _ _
  have hin := hx.up (Nat.le_max_left K₀ k)
  have hwK := Grow.has_up hKk hp'
  have hvK := Grow.has_up hKk hq'
  have haK := arrow_of_le (hk.trans hKk) ha
  have hty : (g.cx (max K₀ k) w.1 hwK).toView.Ty (.root ((g.C k).lone w.1 hp').newRoot)
      (.VTypeBox A) :=
    ⟨rfl, hin.tree.ref (((g.C k).lone w.1 hp').toView.ty_newRoot (.VTypeBox A)).2⟩
  refine ⟨ob (Term.eta _ _ hty), ?_⟩
  have e : (cops H).necDup h4 (ob (Term.eta _ _ hty)) =
      ob ((Comb.boxDup h4 A).tm (Term.eta (σ := σ) _ _ hty)) :=
    eval_val (H := H) (.boxDup h4 A) w (Term.eta (.VTypeBox A) _ hty)
  rw [e, necVal_ob hR _ (le_refl _) hvK haK]
  change ob (boxAt _ hvK haK _) = _
  rw [boxAt_dup_eta h4 _ hvK haK hty hty.2 (View.arrow_on h4 (hty.1 ▸ haK) true)]
  have E := (val_eq_iff (H := H) v (.VTypeBox A)).mpr
    ((eqH_at (Δ := _) (k := max K₀ k) ⟨hin.tree, hin.sd⟩ hvK _ _ ⟨hin.tree, rfl⟩).mp hf)
  refine Eq.trans ?_ (E.trans ?_)
  · exact congrArg (ob (S := S)) (wk_liftB _ _ _ _ _).symm
  · change ob _ = ob t
    rw [← Term.wk_le, Term.wk_wk, Term.wk_wk, Term.wk_wk]
    exact ob_wk ((hn.trans hk).trans hKk) t

/-- 4, witnessed: a possible address, duplicated and read along a move: the address kept. -/
theorem boxAt_dupD_eta (h4 : ModalSys.Four = true) {n m : ℕ} (hm : n ≤ m) {w v : Pos}
    {h : (g.L n).Has w} (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : VarType}
    {o : VarSymb} (ho : (g.cx n w h).toView.Ty o (.VTypeDia A))
    (ho' : (g.cx m v hv).toView.tree.Ref o (.VTypeDia A))
    (ha' : ((g.cx m v hv).toView.push true).tree.Arrow o.pos (g.cx m v hv).toView.new) :
    boxAt hm hv ha ((Comb.diaDup (σ := σ) h4 A).tm (Term.eta (.VTypeDia A) o ho)) =
      Term.liftD o ho' ha' := by
  have hfix : ∀ p, (g.L n).Has p → p ≠ (g.cx n w h).new ∧
      p ≠ ((g.cx n w h).toView.push true).new := fun p hp =>
    ⟨(g.cx n w h).toView.ne_new hp,
      ((g.cx n w h).toView.push true).ne_new (((g.cx n w h).toView.tree_push true).sk.has _ hp)⟩
  have ey : ((VarSymb.step o (.dia (g.cx n w h).new)).move
      (upd (fun p => p) (g.cx n w h).new ((g.cx n w h).toView.push true).new)).move
      (upd (upd (fun p => p) (g.cx n w h).new v) ((g.cx n w h).toView.push true).new
        (g.cx m v hv).new) = .step o (.dia (g.cx m v hv).new) := by
    simp only [VarSymb.move, Step.move, upd_self]
    rw [move_fix ho.2 (fun p hp => upd_ne (hfix p hp).1),
      move_fix ho.2 (fun p hp => by rw [upd_ne (hfix p hp).2, upd_ne (hfix p hp).1])]
  simp only [boxAt, Comb.tm, Term.eta, Term.boxBody, Term.liftD, Term.move, Term.diaIdx,
    Term.diaBody]
  refine Term.diatm_congr ey _ _ ?_
  rw [Term.move_eta, Term.move_eta, Term.mono_eta]
  exact Term.eta_congr A ey _ _

/-- A possible address read one move on, weakened. -/
theorem wk_liftD {V V' : View} (hi : V.Inc V') {A : VarType}
    {o : VarSymb} (ho : V.tree.Ref o (.VTypeDia A)) (ha : (V.push true).tree.Arrow o.pos V.new)
    (ho' : V'.tree.Ref o (.VTypeDia A)) (ha' : (V'.push true).tree.Arrow o.pos V'.new) :
    Term.wk hi (Term.liftD (σ := σ) o ho ha) = Term.liftD o ho' ha' := by
  have ey : (VarSymb.step o (.dia V.new)).move (upd (fun p => p) V.new V'.new) =
      .step o (.dia V'.new) := by
    simp only [VarSymb.move, Step.move, upd_self]
    rw [move_fix ho (fun p hp => upd_ne (V.ne_new hp))]
  simp only [Term.wk, Term.liftD, Term.move]
  refine Term.diatm_congr ey _ _ ?_
  rw [Term.move_eta, Term.mono_eta]
  exact Term.eta_congr A ey _ _

theorem fDia (h4 : ModalSys.Four = true) (hs : ModalSys.FourStrongW = true) {A : VarType}
    {w v : g.World} (hR : Acc g w.1 v.1) (q : Obj (σ := σ) g S v.1 (.VTypeDia A)) :
    ∃ m : Obj (σ := σ) g S w.1 (.VTypeDia A),
      (necVal H ((cops H).posDup h4 m) hR : Obj (σ := σ) g S v.1 (.VTypeDia A)) = q := by
  obtain ⟨n₀, h₀, t, rfl⟩ := exists_ob q
  obtain ⟨n, hn, ha⟩ := hR.at_stage n₀
  obtain ⟨k, hk, hp', hq', hf⟩ := H.cover (.liftD (Or.inl ⟨h4, hs, ha⟩) A) ha.has.1 ha.has.2
    (Term.wk (Grow.cx_inc hn h₀ ha.has.2).view t)
  obtain ⟨K₀, hx, -⟩ := id hf
  have hKk : k ≤ max K₀ k := Nat.le_max_right _ _
  have hin := hx.up (Nat.le_max_left K₀ k)
  have hwK := Grow.has_up hKk hp'
  have hvK := Grow.has_up hKk hq'
  have haK := arrow_of_le (hk.trans hKk) ha
  have hty : (g.cx (max K₀ k) w.1 hwK).toView.Ty (.root ((g.C k).lone w.1 hp').newRoot)
      (.VTypeDia A) :=
    ⟨rfl, hin.tree.ref (((g.C k).lone w.1 hp').toView.ty_newRoot (.VTypeDia A)).2⟩
  refine ⟨ob (Term.eta _ _ hty), ?_⟩
  have e : (cops H).posDup h4 (ob (Term.eta _ _ hty)) =
      ob ((Comb.diaDup h4 A).tm (Term.eta (σ := σ) _ _ hty)) :=
    eval_val (H := H) (.diaDup h4 A) w (Term.eta (.VTypeDia A) _ hty)
  rw [e, necVal_ob hR _ (le_refl _) hvK haK]
  change ob (boxAt _ hvK haK _) = _
  rw [boxAt_dupD_eta h4 _ hvK haK hty hty.2 (View.arrow_on h4 (hty.1 ▸ haK) true)]
  have E := (val_eq_iff (H := H) v (.VTypeDia A)).mpr
    ((eqH_at (Δ := _) (k := max K₀ k) ⟨hin.tree, hin.sd⟩ hvK _ _ ⟨hin.tree, rfl⟩).mp hf)
  refine Eq.trans ?_ (E.trans ?_)
  · exact congrArg (ob (S := S)) (wk_liftD _ _ _ _ _).symm
  · change ob _ = ob t
    rw [← Term.wk_le, Term.wk_wk, Term.wk_wk, Term.wk_wk]
    exact ob_wk ((hn.trans hk).trans hKk) t

/-- `◇◇⁰_{o.dia} ⊤` in the limit: a move along which `o`'s content is present. -/
theorem diaX_top (H : Henk g S) {Δ : Ctx} {o : VarSymb}
    {hy : ∃ X, Δ.push.Wit (.step o (.dia Δ.new)) X}
    (hf : Holds g S ⟨Δ, WFF.diaX o hy .top⟩) {X : VarType} (ho : Δ.toView.Ty o (.VTypeDia X)) :
    ∃ K u, ∃ hu : (g.L K).Has u, (g.L K).Arrow Δ.focus u ∧ Δ.tree.Le (g.L K) ∧
      ∃ hyu : (∃ Y, (g.cx K u hu).Wit (.step o (.dia u)) Y),
        Holds g S ⟨g.cx K u hu, .optx (.step o (.dia u)) hyu .top⟩ := by
  obtain ⟨k', hx, hk'⟩ := H.box hf
  obtain ⟨K₀, hK₀⟩ := hk'.lim
  have hDK : (Δ.on (g.C k') hx).push.In (g.C (max K₀ k')) :=
    ⟨(hK₀.up (Nat.le_max_left K₀ k')).tree, (hK₀.up (Nat.le_max_left K₀ k')).sd⟩
  have hu : (g.L (max K₀ k')).Has (Δ.on (g.C k') hx).new :=
    hDK.tree.sk.has _ (Δ.on (g.C k') hx).push.here
  have harr : (g.L (max K₀ k')).Arrow Δ.focus (Δ.on (g.C k') hx).new :=
    hDK.tree.arrow ((Δ.on (g.C k') hx).toView.arrow_push false)
  have hle : Δ.tree.Le (g.L (max K₀ k')) := hx.tree.trans (g.mono (Nat.le_max_right K₀ k'))
  have wit : ∀ V : View, V.focus = (Δ.on (g.C k') hx).new → Δ.tree.Le V.tree →
      V.tree.Arrow Δ.focus (Δ.on (g.C k') hx).new →
      ∃ Y, V.Wit (.step o (.dia (Δ.on (g.C k') hx).new)) Y :=
    fun V hf hl ha => ⟨X, hf.symm, hl.ref ho.2, ho.1 ▸ ha⟩
  have hyM : ∃ Y, (Δ.on (g.C k') hx).push.Wit
      ((VarSymb.step o (.dia Δ.new)).move (upd (fun p => p) Δ.new (Δ.on (g.C k') hx).new)) Y :=
    hy.imp fun _ => ((Ctx.inc_on hx).moves.push).view.wit
  have h2 : Holds g S ⟨(Δ.on (g.C k') hx).push, .optx _ hyM .top⟩ := by
    by_contra hn
    exact (Holds.neg_iff H.cons H.comp hk'.lim).mp hk' ((Holds.neg_iff H.cons H.comp hk'.lim).mpr
        hn)
  have e : (VarSymb.step o (.dia Δ.new)).move (upd (fun p => p) Δ.new (Δ.on (g.C k') hx).new) =
      .step o (.dia (Δ.on (g.C k') hx).new) := by
    simp only [VarSymb.move, Step.move, upd_self]
    rw [move_fix ho.2 (fun p hp => upd_ne (Δ.toView.ne_new hp))]
  have hyD := wit _ rfl (hx.tree.trans ((Δ.on (g.C k') hx).toView.tree_push false))
    ((Δ.on (g.C k') hx).toView.arrow_push false)
  rw [WFF.optx_congr e hyM hyD rfl] at h2
  have hon : ((Δ.on (g.C k') hx).push.on (g.C (max K₀ k')) hDK).Lim g :=
    ⟨max K₀ k', ⟨Tree.Le.refl _, rfl⟩⟩
  have hl₂ : (g.cx (max K₀ k') _ hu).Le ((Δ.on (g.C k') hx).push.on (g.C (max K₀ k')) hDK) :=
    ⟨⟨.refl _, rfl, rfl⟩, rfl, List.nil_prefix⟩
  have hyO := wit ((Δ.on (g.C k') hx).push.on (g.C (max K₀ k')) hDK).toView rfl hle harr
  have hyC := wit (g.cx (max K₀ k') _ hu).toView rfl hle harr
  have h3 := (Holds.optx_top_iff (Ctx.inc_on hDK) hon hyD hyO).mpr h2
  exact ⟨_, _, hu, harr, hle, hyC, (Holds.optx_top_iff hl₂.inc hon hyC hyO).mp h3⟩

theorem someExt (H : Henk g S) (hs : ModalSys.DStrongW = true) (w : g.World) :
    ∃ (q : Obj (σ := σ) g S w.1 (.VTypeDia .VTypeOne)) (v : g.World), posExt g S (v := v.1) q := by
  obtain ⟨n, h⟩ := w.2
  obtain ⟨k, hk, hp', hq', hf⟩ := H.cover (.ext hs rfl : Cover (g.L n) w.1 w.1 _ _) h h .unit
  obtain ⟨K, u, hu, harr, hle, hyu, hpres⟩ := diaX_top H hf
    ⟨rfl, (((g.C k).lone w.1 hp').toView.ty_newRoot (.VTypeDia .VTypeOne)).2⟩
  have hty : (g.cx K w.1 harr.has.1).toView.Ty (.root ((g.C k).lone w.1 hp').newRoot)
      (.VTypeDia .VTypeOne) :=
    ⟨rfl, hle.ref (((g.C k).lone w.1 hp').toView.ty_newRoot (.VTypeDia .VTypeOne)).2⟩
  refine ⟨ob (Term.eta _ _ hty), ⟨u, K, hu⟩, (posExt_ob _ (le_refl K) hu harr).mpr ?_⟩
  unfold Pres
  rw [WFF.optx_congr (diaY_eta hty u) _ hyu rfl]
  exact hpres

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

/-! ## Strong 5 -/

/-- A necessary address read one move on, read along a further move: the address's value there. -/
theorem boxAt_liftB {n m : ℕ} (hm : n ≤ m) {w u : Pos} {h : (g.L n).Has w} (hu : (g.L m).Has u)
    (ha : (g.L m).Arrow w u) {A : VarType} {o : VarSymb}
    (ho : (g.cx n w h).toView.tree.Ref o (.VTypeBox A))
    (har : ((g.cx n w h).toView.push true).tree.Arrow o.pos (g.cx n w h).toView.new)
    (ho' : (g.cx m u hu).toView.Ty (.step o (.box u)) A) :
    boxAt hm hu ha (Term.liftB (σ := σ) o ho har) = Term.eta A _ ho' := by
  unfold boxAt
  simp only [Term.liftB, Term.boxBody]
  rw [Term.move_eta]
  refine Term.eta_congr A ?_ _ _
  change VarSymb.step (o.move _) (.box (upd _ _ u _)) = _
  rw [upd_self, move_fix ho (fun p hp => upd_ne ((g.cx n w h).toView.ne_new hp))]

/-- A possible address read one move on: its witness, read at `u`. -/
theorem diaY_liftD {n : ℕ} {w : Pos} {h : (g.L n).Has w} {A : VarType} {o : VarSymb}
    (ho : (g.cx n w h).toView.tree.Ref o (.VTypeDia A))
    (har : ((g.cx n w h).toView.push true).tree.Arrow o.pos (g.cx n w h).toView.new) (u : Pos) :
    diaY (Term.liftD (σ := σ) o ho har) u = .step o (.dia u) := by
  change VarSymb.step (o.move _) (.dia (upd _ _ u _)) = _
  rw [upd_self, move_fix ho (fun p hp => upd_ne ((g.cx n w h).toView.ne_new hp))]

theorem diaAt_liftD {n K : ℕ} (hK : n ≤ K) {w u : Pos} {h : (g.L n).Has w}
    (hu : (g.L K).Has u) (ha : (g.L K).Arrow w u) {A : VarType} {o : VarSymb}
    (ho : (g.cx n w h).toView.tree.Ref o (.VTypeDia A))
    (har : ((g.cx n w h).toView.push true).tree.Arrow o.pos (g.cx n w h).toView.new)
    (hop : (g.L K).Opened (diaY (Term.liftD (σ := σ) o ho har) u))
    (ho' : (g.cx K u hu).toView.Ty (.step o (.dia u)) A) :
    diaAt hK hu ha _ hop = Term.eta A _ ho' := by
  unfold diaAt
  simp only [Term.liftD, Term.diaBody]
  rw [Term.move_eta]
  refine Term.eta_congr A ?_ _ _
  change VarSymb.step (o.move _) (.dia (upd _ _ u _)) = _
  rw [upd_self, move_fix ho (fun p hp => upd_ne ((g.cx n w h).toView.ne_new hp))]

/-- Where a possible object is present: the worlds it reaches where its witness is opened. -/
theorem posExt_iff_opened (H : Henk g S) {n : ℕ} {x : Pos} {h : (g.L n).Has x} {A : VarType}
    (t : Term σ (g.cx n x h).toView (.VTypeDia A)) (u : Pos) :
    posExt g S (v := u) (ob t) ↔ Acc g x u ∧ ∃ K, (g.L K).Opened (diaY t u) := by
  constructor
  · intro hp
    obtain ⟨m, hm, ha⟩ := hp.1.at_stage n
    exact ⟨hp.1, (pres_iff_opened H hm ha.has.2 ha t).mp ((posExt_ob t hm ha.has.2 ha).mp hp)⟩
  · rintro ⟨hx, ho⟩
    obtain ⟨m, hm, ha⟩ := hx.at_stage n
    exact (posExt_ob t hm ha.has.2 ha).mpr ((pres_iff_opened H hm ha.has.2 ha t).mpr ho)

theorem fSide (h5 : ModalSys.Five = true) (hs : ModalSys.FiveStrong = true) {A : VarType}
    {w v : g.World} (hR : Acc g w.1 v.1) (q : Obj (σ := σ) g S w.1 (.VTypeBox A)) :
    ∃ m : Obj (σ := σ) g S v.1 (.VTypeBox A), (cops H).necSide h5 hR m = q := by
  obtain ⟨n₀, h₀, t, rfl⟩ := exists_ob q
  obtain ⟨n, hn, ha⟩ := hR.at_stage n₀
  obtain ⟨k, hk, hp', hq', hf⟩ := H.cover (.liftB (Or.inr ⟨h5, hs, ha⟩) A) ha.has.2 ha.has.1
    (Term.wk (Grow.cx_inc hn h₀ ha.has.1).view t)
  obtain ⟨K₀, hx, -⟩ := id hf
  have hKk : k ≤ max K₀ k := Nat.le_max_right _ _
  have hin := hx.up (Nat.le_max_left K₀ k)
  have hvK := Grow.has_up hKk hp'
  have hwK := Grow.has_up hKk hq'
  have haK := arrow_of_le (hk.trans hKk) ha
  have hty : (g.cx (max K₀ k) v.1 hvK).toView.Ty (.root ((g.C k).lone v.1 hp').newRoot)
      (.VTypeBox A) :=
    ⟨rfl, hin.tree.ref (((g.C k).lone v.1 hp').toView.ty_newRoot (.VTypeBox A)).2⟩
  have har := ModalSys.lifts.arrow (Γ := g.cx (max K₀ k) w.1 hwK)
    (f := ModalSys.FourStrong) (Or.inr ⟨h5, hs, haK⟩) rfl
    (o := .root ((g.C k).lone v.1 hp').newRoot) rfl
  have E := (val_eq_iff (H := H) w (.VTypeBox A)).mpr
    ((eqH_at (Δ := _) (k := max K₀ k) ⟨hin.tree, hin.sd⟩ hwK _ _ ⟨hin.tree, rfl⟩).mp hf)
  have e1 : ob (S := S) (Term.liftB (σ := σ) (V := (g.cx (max K₀ k) w.1 hwK).toView) _ hty.2
      har) = ob t := by
    refine Eq.trans ?_ (E.trans ?_)
    · exact congrArg (ob (S := S)) (wk_liftB _ _ _ _ _).symm
    · change ob _ = ob t
      rw [← Term.wk_le, Term.wk_wk, Term.wk_wk, Term.wk_wk]
      exact ob_wk ((hn.trans hk).trans hKk) t
  refine ⟨ob (Term.eta _ _ hty), nec_ext (H := H) fun u hu => ?_⟩
  rw [necSide_eval h5 hR _ hu, ← e1]
  obtain ⟨K', hKK', hb⟩ := hu.at_stage (max K₀ k)
  have hvu : (g.L K').Arrow v.1 u.1 := side_eucl h5 hKK' haK hb
  have ty' : (g.cx K' u.1 hb.has.2).toView.Ty
      (.step (.root ((g.C k).lone v.1 hp').newRoot) (.box u.1)) A :=
    ⟨rfl, (g.mono hKK').ref hty.2, hvu⟩
  rw [necVal_ob _ _ hKK' hb.has.2 hvu, necVal_ob _ _ hKK' hb.has.2 hb,
    boxAt_eta _ _ _ hty ty', boxAt_liftB _ _ _ _ _ ty']

theorem fSideD (h5 : ModalSys.Five = true) (hs : ModalSys.FiveStrongW = true) {A : VarType}
    {w v : g.World} (hR : Acc g w.1 v.1) (q : Obj (σ := σ) g S w.1 (.VTypeDia A)) :
    ∃ m : Obj (σ := σ) g S v.1 (.VTypeDia A), (cops H).posSide h5 hR m = q := by
  obtain ⟨n₀, h₀, t, rfl⟩ := exists_ob q
  obtain ⟨n, hn, ha⟩ := hR.at_stage n₀
  obtain ⟨k, hk, hp', hq', hf⟩ := H.cover (.liftD (Or.inr ⟨h5, hs, ha⟩) A) ha.has.2 ha.has.1
    (Term.wk (Grow.cx_inc hn h₀ ha.has.1).view t)
  obtain ⟨K₀, hx, -⟩ := id hf
  have hKk : k ≤ max K₀ k := Nat.le_max_right _ _
  have hin := hx.up (Nat.le_max_left K₀ k)
  have hvK := Grow.has_up hKk hp'
  have hwK := Grow.has_up hKk hq'
  have haK := arrow_of_le (hk.trans hKk) ha
  have hty : (g.cx (max K₀ k) v.1 hvK).toView.Ty (.root ((g.C k).lone v.1 hp').newRoot)
      (.VTypeDia A) :=
    ⟨rfl, hin.tree.ref (((g.C k).lone v.1 hp').toView.ty_newRoot (.VTypeDia A)).2⟩
  have har := ModalSys.lifts.arrow (Γ := g.cx (max K₀ k) w.1 hwK)
    (f := ModalSys.FourStrongW) (Or.inr ⟨h5, hs, haK⟩) rfl
    (o := .root ((g.C k).lone v.1 hp').newRoot) rfl
  have E := (val_eq_iff (H := H) w (.VTypeDia A)).mpr
    ((eqH_at (Δ := _) (k := max K₀ k) ⟨hin.tree, hin.sd⟩ hwK _ _ ⟨hin.tree, rfl⟩).mp hf)
  have e1 : ob (S := S) (Term.liftD (σ := σ) (V := (g.cx (max K₀ k) w.1 hwK).toView) _ hty.2
      har) = ob t := by
    refine Eq.trans ?_ (E.trans ?_)
    · exact congrArg (ob (S := S)) (wk_liftD _ _ _ _ _).symm
    · change ob _ = ob t
      rw [← Term.wk_le, Term.wk_wk, Term.wk_wk, Term.wk_wk]
      exact ob_wk ((hn.trans hk).trans hKk) t
  refine ⟨ob (Term.eta _ _ hty), ?_⟩
  rw [← e1]
  refine pos_ext (H := H) (fun u => ?_) (fun u hp hq => ?_)
  · rw [posSide_ext h5 hR _ u, posExt_iff_opened H, posExt_iff_opened H,
      diaY_eta, diaY_liftD]
    exact ⟨fun ⟨hwu, _, ho⟩ => ⟨hwu, ho⟩, fun ⟨hwu, ho⟩ => ⟨hwu, (cframe H).eucl h5 hR hwu, ho⟩⟩
  · have hpN := ((posSide_ext (H := H) h5 hR _ u).mp hp).2
    rw [posSide_val h5 hR _ u hp hpN]
    obtain ⟨K', -, hKK', -, -, ho⟩ := opened_stage H hpN (max K₀ k)
    obtain ⟨K'', hK'', hwu⟩ := (posExt_acc hq).at_stage K'
    have hm := hKK'.trans hK''
    have hvu := side_eucl h5 hm haK hwu
    have ho₁ : (g.L K'').Opened (.step (.root ((g.C k).lone v.1 hp').newRoot) (.dia u.1)) := by
      rw [← diaY_eta hty u.1]; exact (g.mono hK'').opened ho
    have ty' : (g.cx K'' u.1 hwu.has.2).toView.Ty
        (.step (.root ((g.C k).lone v.1 hp').newRoot) (.dia u.1)) A :=
      ⟨rfl, (g.mono hm).ref hty.2, hvu, ho₁⟩
    rw [posVal_ob _ hpN hm hwu.has.2 hvu (by rw [diaY_eta]; exact ho₁),
      posVal_ob _ hq hm hwu.has.2 hwu (by rw [diaY_liftD]; exact ho₁),
      diaAt_eta hm _ _ hty _ ty', diaAt_liftD hm _ _ _ _ _ ty']

/-! ## The canonical model -/

variable (H) in
/-- ⭐⭐**The canonical model**: the limit tree's positions, objects as terms up to `≡`. -/
noncomputable def cmodel : Model.{0} σ where
  frame := cframe H
  relInterp r w d := relObj g S w.1 r d
  necEval q v hv := necVal H q hv
  posExt q v := posExt g S (v := v.1) q
  posExt_R := fun {_ _} _ {_} h => posExt_acc h
  posVal q v hp := posVal H q hp
  nec_inj he := nec_ext he
  pos_inj hE hV := pos_ext hE hV
  ops := cops H
  necMap_eval G q _ hv := necMap_eval G q hv
  necPair_eval a b _ hv := necPair_eval a b hv
  posMap_ext G p _ := posMap_ext G p
  posMap_val G p _ hv := posMap_val G p hv
  posStrength_ext a p _ := posStrength_ext a p
  posStrength_val a p _ hv := posStrength_val a p hv
  necHere_eval := fun _ {_ _} _ => rfl
  necDup_eval := fun h4 {_ _} q _ hv _ hu => necDup_eval h4 q hv hu
  posDup_ext := fun h4 {_ _} p _ hv _ => posDup_ext h4 p hv
  posDup_val := fun h4 {_ _} p _ hv _ hu hu' => posDup_val h4 p hv hu hu'
  necSide_eval := fun h5 {_ _ _} hR q _ hu => necSide_eval h5 hR q hu
  posSide_ext := fun h5 {_ _ _} hR p u => posSide_ext h5 hR p u
  posSide_val := fun h5 {_ _ _} hR p u hu hu' => posSide_val h5 hR p u hu hu'
  boxOnto := fun {_ _} hs hR {_} a => boxOnto hs hR a
  diaOnto := fun {_ _} hs hR {_} a => diaOnto hs hR a
  fBox := fun h4 hs {_ _ _} hv q => fBox h4 hs hv q
  fDia := fun h4 hs {_ _ _} hv q => fDia h4 hs hv q
  fSide := fun h5 hs {_ _ _} hv q => fSide h5 hs hv q
  fSideD := fun h5 hs {_ _ _} hv q => fSideD h5 hs hv q
  someExt := fun hs w => someExt H hs w

end Canon

end V13
