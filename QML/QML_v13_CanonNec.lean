import QML.QML_v13_CanonFrame

/-!
# QML v13 — the canonical model's necessary objects

Spec §5.17.  A necessary object `boxtm s` of `w`, read at an accessible `v`, is its body `s` with
the new branch sent to `v` (`boxAt`): `□`-elimination along the move (`Holds.box_at`) makes this
independent of the term chosen (`necVal_ob`).  ⭐A necessary object is its values (`nec_ext`): if two
differ, a fresh branch says so (`Henk.box`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)}

/-- ⭐**`≡` at any context of the limit** is `≡` at a stage, at the same position. -/
theorem eqH_at {Δ : Ctx} {k : ℕ} (hk : Δ.In (g.C k)) (hf : (g.L k).Has Δ.focus) {A : VarType}
    (a b : Term σ Δ.toView A) (hinc : Δ.toView.Inc (g.cx k Δ.focus hf).toView) :
    Holds g S ⟨Δ, WFF.eqH A a b⟩ ↔ EqAt g S (Term.wk hinc a) (Term.wk hinc b) := by
  have hΔk : (Δ.on (g.C k) hk).Lim g := ⟨k, ⟨Tree.Le.refl _, rfl⟩⟩
  have hle : (g.cx k Δ.focus hf).Le (Δ.on (g.C k) hk) :=
    ⟨⟨.refl _, rfl, rfl⟩, rfl, List.nil_prefix⟩
  have e : WFF.wk (Ctx.inc_on hk) (WFF.eqH A a b) =
      WFF.mono hle (WFF.eqH A (Term.wk hinc a) (Term.wk hinc b)) := by
    rw [WFF.wk, WFF.eqH_move, WFF.eqH_mono, Term.wk, Term.wk, Term.mono_move, Term.mono_move]
  unfold EqAt
  rw [← Holds.wk_iff (Ctx.inc_on hk) hΔk, e, Holds.mono_iff hle hΔk]

/-- ⭐**`□`-elimination in the limit**: a necessary fact at `w`, read at `v` along a move. -/
theorem Holds.box_at {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w}
    (hw : (g.L m).Has w) (ha : (g.L m).Arrow w v) {φ : WFF σ (g.cx n w h).push}
    (hb : Holds g S ⟨g.cx n w h, .box φ⟩)
    (M : (g.cx n w h).push.Moves (upd (fun p => p) (g.cx n w h).new v)
      ((g.cx m w hw).go v ha)) :
    Holds g S ⟨(g.cx m w hw).go v ha, φ.move M⟩ := by
  have inc := Grow.cx_inc hm h hw
  have hin : HypsIn [⟨g.cx n w h, .box φ⟩] ((g.cx m w hw).go v ha) := fun x hx => by
    rw [List.mem_singleton.mp hx]
    exact ⟨g.mono hm, (g.ctx_in hm).sd⟩
  refine Holds.cut (Δ := (g.cx m w hw).go v ha) ⟨m, ⟨Tree.Le.refl _, rfl⟩⟩ hin (fun x hx => by
    rw [List.mem_singleton.mp hx]; exact hb) (Proof.cast ?_ (Proof.box_elim (Γ := g.cx m w hw) ha
      (.ax (Γ' := g.cx n w h) (ψ := .box φ) (List.mem_singleton_self _) inc)))
  unfold WFF.goto
  refine WFF.move_move φ _ _ M fun p hp => ?_
  rcases Tree.has_add hp with rfl | hp
  · rw [upd_self, upd_self, upd_self]
  · rw [upd_ne ((g.cx n w h).toView.ne_new hp), upd_ne ((g.cx n w h).toView.ne_new hp),
      upd_ne ((g.cx m w hw).toView.ne_new ((g.mono hm).sk.has _ hp))]

/-! ## A necessary object's values -/

/-- ⭐**A necessary object's value along a move**: its body, the new branch sent to the end. -/
noncomputable def boxAt {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w}
    (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : VarType}
    (t : Term σ (g.cx n w h).toView (.VTypeBox A)) : Term σ (g.cx m v hv).toView A :=
  Term.move (View.push_moves (V := (g.cx n w h).toView) (W := (g.cx m v hv).toView) (g.mono hm) ha
    (fun e => absurd e (by decide))) t.boxBody

/-- ⭐**`≡` necessary objects have `≡` values** along every move. -/
theorem eqAt_boxAt {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w}
    (hw : (g.L m).Has w) (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : VarType}
    {t t' : Term σ (g.cx n w h).toView (.VTypeBox A)} (he : EqAt g S t t') :
    EqAt g S (boxAt hm hv ha t) (boxAt hm hv ha t') := by
  rw [t.box_eta, t'.box_eta] at he
  have M := Ctx.push_moves (Grow.cx_inc hm h hw) ha ((g.C m).thawed _ ha.has.2)
  have hb := Holds.box_at hm hw ha he M
  have hinc : ((g.cx m w hw).go v ha).toView.Inc (g.cx m v hv).toView := ⟨Tree.Le.refl _, rfl⟩
  rw [WFF.eqH_move] at hb
  have hb' := (eqH_at (Δ := (g.cx m w hw).go v ha) (k := m) ⟨Tree.Le.refl _, rfl⟩ hv _ _ hinc).mp hb
  have M' : ((g.cx n w h).toView.push true).Moves (upd (fun p => p) (g.cx n w h).new v)
      (g.cx m v hv).toView := (M.view.comp hinc.moves).le_trans (g.cx n w h).toView.thaw
  have key : ∀ s : Term σ ((g.cx n w h).toView.push true) A,
      Term.wk hinc (Term.move M.view (Term.mono (g.cx n w h).toView.thaw s)) = Term.move M' s :=
    fun s => by
      rw [Term.move_mono, Term.wk]
      exact Term.move_move (M.view.le_trans (g.cx n w h).toView.thaw) hinc.moves M'
        (fun _ _ => rfl) s
  have kb : ∀ u : Term σ (g.cx n w h).toView (.VTypeBox A),
      boxAt hm hv ha u = Term.move M' u.boxBody := fun u => Term.move_congr _ _ (fun _ _ => rfl) _
  rw [kb, kb]
  rwa [key, key] at hb'

theorem upd_comp_new {V : View} {f : Bool} {b v : Pos} (hb : ¬ V.tree.Has b) :
    ∀ p, (V.push f).tree.Has p → upd (fun p => p) b v (upd (fun p => p) V.new b p) =
      upd (fun p => p) V.new v p := fun p hp => by
  rcases Tree.has_add hp with rfl | hp
  · rw [upd_self, upd_self, upd_self]
  · rw [upd_ne (V.ne_new hp), upd_ne (V.ne_new hp), upd_ne (by rintro rfl; exact hb hp)]

theorem Term.boxBody_move {V V' : View} {ρ : Pos → Pos} (h : V.Moves ρ V') {A : VarType}
    (t : Term σ V (.VTypeBox A)) :
    (Term.move h t).boxBody = Term.move (h.push fun h => h) t.boxBody := by
  cases t
  rfl

variable {H : Henk g S}

/-- The value along a move does not depend on the stages. -/
theorem val_boxAt {n n' m m' : ℕ} (hn : n ≤ n') (hm : n ≤ m) (hm' : n' ≤ m') {w : Pos}
    (vw : g.World) {h : (g.L n).Has w} {h' : (g.L n').Has w} (hv : (g.L m).Has vw.1)
    (hv' : (g.L m').Has vw.1) (ha : (g.L m).Arrow w vw.1) (ha' : (g.L m').Arrow w vw.1)
    {A : VarType} (t : Term σ (g.cx n w h).toView (.VTypeBox A)) :
    val H vw A (boxAt hm' hv' ha' (Term.wk (Grow.cx_inc hn h h').view t)) =
      val H vw A (boxAt hm hv ha t) := by
  have M := (View.push_moves (V := (g.cx n' w h').toView) (W := (g.cx m' vw.1 hv').toView)
    (f := true) (g.mono hm') ha' (fun e => absurd e (by decide)))
  unfold boxAt
  rw [Term.wk, Term.boxBody_move, Term.move_move _ M
    (((Grow.cx_inc hn h h').view.moves.push fun h => h).comp M) (fun _ _ => rfl)]
  exact val_move vw A _ _ (upd_comp_new (V := (g.cx n w h).toView) (f := true)
    (fun hb => (g.cx n' w h').toView.not_has_new ((g.mono hn).sk.has _ hb))) _

/-- A term for an object. -/
structure Rep {w : Pos} {T : VarType} (q : Obj (σ := σ) g S w T) : Type where
  n : ℕ
  h : (g.L n).Has w
  t : Term σ (g.cx n w h).toView T
  eq : q = ob t

theorem Rep.nonempty {w : Pos} {T : VarType} (q : Obj (σ := σ) g S w T) : Nonempty (Rep q) := by
  obtain ⟨n, h, t, e⟩ := exists_ob q
  exact ⟨⟨n, h, t, e⟩⟩

variable (H)

/-- ⭐**A necessary object's value at an accessible world.** -/
noncomputable def necVal {w v : g.World} {A : VarType} (q : Obj (σ := σ) g S w.1 (.VTypeBox A))
    (hR : Acc g w.1 v.1) : (cframe H).Dom A v :=
  have r := Classical.choice (Rep.nonempty q)
  have hk := Classical.choose_spec (hR.at_stage r.n)
  val H v A (boxAt hk.1 hk.2.has.2 hk.2 r.t)

variable {H}

/-- Two terms of one object along a move. -/
theorem val_boxAt_eq {w : Pos} (vw : g.World) {A : VarType} {n n' m m' : ℕ}
    {h : (g.L n).Has w} {h' : (g.L n').Has w} {t : Term σ (g.cx n w h).toView (.VTypeBox A)}
    {t' : Term σ (g.cx n' w h').toView (.VTypeBox A)} (e : ob (S := S) t = ob t')
    (hm : n ≤ m) (hm' : n' ≤ m') (hv : (g.L m).Has vw.1) (hv' : (g.L m').Has vw.1)
    (ha : (g.L m).Arrow w vw.1) (ha' : (g.L m').Arrow w vw.1) :
    val H vw A (boxAt hm hv ha t) = val H vw A (boxAt hm' hv' ha' t') := by
  have l₁ := Nat.le_max_left n n'
  have l₂ := Nat.le_max_right n n'
  have hK := Grow.has_up l₁ h
  have hM₁ : max n n' ≤ max m m' := max_le_max hm hm'
  have hvM := Grow.has_up (Nat.le_max_left m m') hv
  have haM := arrow_of_le (Nat.le_max_left m m') ha
  have hwM := Grow.has_up hM₁ hK
  have hs := (same_iff (S := S) (a := ⟨n, h, t⟩) (b := ⟨n', h', t'⟩) l₁ l₂).mp (Quotient.eq.mp e)
  have hb := eqAt_boxAt hM₁ hwM hvM haM hs
  rw [← val_boxAt l₁ hm hM₁ vw (h' := hK) hv hvM ha haM t,
    ← val_boxAt l₂ hm' hM₁ vw (h' := hK) hv' hvM ha' haM t']
  exact (val_eq_iff vw A).mpr hb

/-- ⭐**A necessary object's value, by any term for it.** -/
theorem necVal_ob {w v : g.World} {A : VarType} (hR : Acc g w.1 v.1) {n m : ℕ}
    {h : (g.L n).Has w.1} (t : Term σ (g.cx n w.1 h).toView (.VTypeBox A)) (hm : n ≤ m)
    (hv : (g.L m).Has v.1) (ha : (g.L m).Arrow w.1 v.1) :
    necVal H (ob t) hR = val H v A (boxAt hm hv ha t) := by
  unfold necVal
  generalize Classical.choice (Rep.nonempty (ob (S := S) t)) = r
  exact val_boxAt_eq v r.eq.symm _ _ _ _ _ _

/-- ⭐**A necessary object is its values.** -/
theorem nec_ext {w : g.World} {A : VarType} {p q : Obj (σ := σ) g S w.1 (.VTypeBox A)}
    (he : ∀ (v : g.World) (hR : Acc g w.1 v.1), necVal H p hR = necVal H q hR) : p = q := by
  obtain ⟨n, h, t, t', rfl, rfl⟩ := exists_ob₂ p q
  rw [ob_eq_iff]
  by_contra hne
  have hn : Holds g S ⟨g.cx n w.1 h, (WFF.eqH (.VTypeBox A) t t').neg⟩ :=
    (H.comp _ (Grow.cx_lim h) _).resolve_left hne
  rw [t.box_eta, t'.box_eta] at hn
  obtain ⟨k, hx, hk⟩ := H.box hn
  obtain ⟨K₀, hK₀⟩ := hk.lim
  have hDK : ((g.cx n w.1 h).on (g.C k) hx).push.In (g.C (max K₀ n)) :=
    ⟨(hK₀.up (Nat.le_max_left K₀ n)).tree, (hK₀.up (Nat.le_max_left K₀ n)).sd⟩
  have hvK : (g.L (max K₀ n)).Has ((g.cx n w.1 h).on (g.C k) hx).new :=
    hDK.tree.sk.has _ ((g.cx n w.1 h).on (g.C k) hx).push.here
  have haK : (g.L (max K₀ n)).Arrow w.1 ((g.cx n w.1 h).on (g.C k) hx).new :=
    hDK.tree.arrow (((g.cx n w.1 h).on (g.C k) hx).toView.arrow_push false)
  have e := he ⟨_, _, hvK⟩ ⟨_, haK⟩
  rw [necVal_ob _ t (Nat.le_max_right K₀ n) hvK haK,
    necVal_ob _ t' (Nat.le_max_right K₀ n) hvK haK] at e
  have hq := (val_eq_iff _ A).mp e
  have hinc : ((g.cx n w.1 h).on (g.C k) hx).push.toView.Inc
      (g.cx (max K₀ n) ((g.cx n w.1 h).on (g.C k) hx).new hvK).toView := ⟨hDK.tree, rfl⟩
  have M := ((Ctx.inc_on hx).moves.push : (g.cx n w.1 h).push.Moves _ _)
  have M' : ((g.cx n w.1 h).toView.push true).Moves
      (upd (fun p => p) (g.cx n w.1 h).new ((g.cx n w.1 h).on (g.C k) hx).new)
      (g.cx (max K₀ n) _ hvK).toView := (M.view.comp hinc.moves).le_trans (g.cx n w.1 h).toView.thaw
  have key : ∀ s : Term σ ((g.cx n w.1 h).toView.push true) A,
      Term.wk hinc (Term.move M.view (Term.mono (g.cx n w.1 h).toView.thaw s)) =
        Term.move M' s := fun s => by
    rw [Term.move_mono, Term.wk]
    exact Term.move_move (M.view.le_trans (g.cx n w.1 h).toView.thaw) hinc.moves M'
      (fun _ _ => rfl) s
  have kb : ∀ u : Term σ (g.cx n w.1 h).toView (.VTypeBox A),
      boxAt (Nat.le_max_right K₀ n) hvK haK u = Term.move M' u.boxBody :=
    fun u => Term.move_congr _ _ (fun _ _ => rfl) _
  rw [kb, kb, ← key, ← key] at hq
  have hψ := (eqH_at hDK hvK _ _ hinc).mpr hq
  rw [WFF.eqH_move] at hk
  exact Holds.not_both H.cons hψ hk

end Canon

end V13
