import QML.QML_v13_CanonNec

/-!
# QML v13 — the canonical model's possible objects

Spec §5.17.  A possible object `diatm y s` of `w` is present at an accessible `v` when its witness
`y`, read at `v` (`diaY`), is (`◇⁰_y ⊤`), and its content there is `s` with the new branch sent to
`v` and the witness opened (`diaAt`).  ⭐`≡` at `◇`, read along a move (`Holds.dia_at`), makes both
independent of the term chosen, and a possible object is its extent and its contents (`pos_ext`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)}

/-- `□`'s body at a stage, along a move to `v`. -/
theorem pm {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w} (hv : (g.L m).Has v)
    (ha : (g.L m).Arrow w v) :
    ((g.cx n w h).toView.push true).Moves (upd (fun p => p) (g.cx n w h).new v)
      (g.cx m v hv).toView :=
  View.push_moves (V := (g.cx n w h).toView) (W := (g.cx m v hv).toView) (g.mono hm) ha
    (fun e => absurd e (by decide))

/-- ⭐**A possible object's witness, read at `v`.** -/
abbrev diaY {n : ℕ} {w : Pos} {h : (g.L n).Has w} {A : VarType}
    (t : Term σ (g.cx n w h).toView (.VTypeDia A)) (v : Pos) : VarSymb :=
  t.diaIdx.move (upd (fun p => p) (g.cx n w h).new v)

theorem diaY_wit {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w} (hv : (g.L m).Has v)
    (ha : (g.L m).Arrow w v) {A : VarType} (t : Term σ (g.cx n w h).toView (.VTypeDia A)) :
    ∃ X, (g.cx m v hv).Wit (diaY t v) X :=
  t.diaIdx_wit.imp fun _ hX => (pm hm hv ha).wit hX.1

/-- The content of a possible object at `v`, with both witnesses opened. -/
noncomputable def diaAt₁ {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w}
    (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : VarType}
    (t : Term σ (g.cx n w h).toView (.VTypeDia A)) {z : VarSymb}
    (hz : ∃ X, ((g.cx m v hv).openW _ (diaY_wit hm hv ha t)).Wit z X) :
    Term σ (((g.cx m v hv).openW _ (diaY_wit hm hv ha t)).openW z hz).toView A :=
  Term.move (((pm hm hv ha).openW t.diaIdx (View.Poss.wit t.diaIdx_wit) (diaY_wit hm hv ha
      t)).trans_le
    (((g.cx m v hv).openW _ (diaY_wit hm hv ha t)).le_openW z hz).view) t.diaBody

/-- The content of the second possible object, with both witnesses opened. -/
noncomputable def diaAt₂ {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w}
    (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : VarType}
    (t' : Term σ (g.cx n w h).toView (.VTypeDia A)) {z : VarSymb}
    (hz : ∃ X, (g.cx m v hv).Wit z X)
    (hz' : ∃ X, ((g.cx m v hv).openW z hz).Wit (diaY t' v) X) :
    Term σ (((g.cx m v hv).openW z hz).openW _ hz').toView A :=
  Term.move (((pm hm hv ha).trans_le ((g.cx m v hv).le_openW z hz).view).openW t'.diaIdx
    (View.Poss.wit t'.diaIdx_wit) hz') t'.diaBody

theorem wit₂ {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w} (hv : (g.L m).Has v)
    (ha : (g.L m).Arrow w v) {A : VarType} (t t' : Term σ (g.cx n w h).toView (.VTypeDia A)) :
    ∃ X, ((g.cx m v hv).openW _ (diaY_wit hm hv ha t)).Wit (diaY t' v) X :=
  (diaY_wit hm hv ha t').imp fun _ => ((g.cx m v hv).le_openW _ _).view.wit

/-- ⭐**`≡` at `◇`, read along a move**: either content present only if both are, and then `≡`. -/
theorem Holds.dia_at {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w}
    (hw : (g.L m).Has w) (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : VarType}
    {t t' : Term σ (g.cx n w h).toView (.VTypeDia A)} (he : EqAt g S t t') :
    Holds g S ⟨g.cx m v hv, WFF.diaShape (g.cx m v hv) (diaY t v) (diaY t' v)
      (diaY_wit hm hv ha t) (diaY_wit hm hv ha t') (wit₂ hm hv ha t t') A
      (diaAt₁ hm hv ha t (wit₂ hm hv ha t t')) (diaAt₂ hm hv ha t' _ (wit₂ hm hv ha t t'))⟩ := by
  rw [t.dia_eta, t'.dia_eta] at he
  have M := Ctx.push_moves (Grow.cx_inc hm h hw) ha ((g.C m).thawed _ ha.has.2)
  have hb := Holds.box_at hm hw ha he M
  rw [WFF.diaShape_move] at hb
  have hle : (g.cx m v hv).Le ((g.cx m w hw).go v ha) := ⟨⟨.refl _, rfl, rfl⟩, rfl, List.nil_prefix⟩
  refine (Holds.mono_iff hle ⟨m, ⟨Tree.Le.refl _, rfl⟩⟩).mp ?_
  rw [WFF.diaShape_mono]
  refine Eq.subst (motive := fun φ => Holds g S ⟨_, φ⟩) ?_ hb
  refine WFF.diaShape_eq rfl rfl fun L => ⟨?_, ?_⟩
  · rw [Term.mono_move, Term.move_mono]
    unfold diaAt₁
    rw [Term.mono_move]
  · rw [Term.mono_move, Term.move_mono]
    unfold diaAt₂
    rw [Term.mono_move]

/-! ## Presence -/

/-- `◇⁰_y ⊤` holds just when its weakening does. -/
theorem Holds.optx_top_iff {Δ Δ' : Ctx} (inc : Δ.Inc Δ') (hl : Δ'.Lim g) {y : VarSymb}
    (hy : ∃ X, Δ.Wit y X) (hy' : ∃ X, Δ'.Wit y X) :
    Holds g S ⟨Δ', .optx y hy' .top⟩ ↔ Holds g S ⟨Δ, .optx y hy .top⟩ := by
  rw [← Holds.wk_iff inc hl]
  have e : WFF.wk inc (WFF.optx y hy .top : WFF σ Δ) = WFF.optx y hy' .top :=
    WFF.optx_congr (VarSymb.move_self y) _ _ rfl
  rw [e]

/-- ⭐**A possible object is present at `v`**, at a stage. -/
def Pres (g : Grow) (S : Set (Hyp σ)) {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w}
    (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : VarType}
    (t : Term σ (g.cx n w h).toView (.VTypeDia A)) : Prop :=
  Holds g S ⟨g.cx m v hv, .optx (diaY t v) (diaY_wit hm hv ha t) .top⟩

theorem pres_stage {n m m' : ℕ} (hm : n ≤ m) (hm' : n ≤ m') {w v : Pos} {h : (g.L n).Has w}
    (hv : (g.L m).Has v) (hv' : (g.L m').Has v) (ha : (g.L m).Arrow w v)
    (ha' : (g.L m').Arrow w v) {A : VarType} (t : Term σ (g.cx n w h).toView (.VTypeDia A)) :
    Pres g S hm hv ha t ↔ Pres g S hm' hv' ha' t := by
  have hK := Grow.has_up (Nat.le_max_left m m') hv
  unfold Pres
  rw [← Holds.optx_top_iff (Grow.cx_inc (Nat.le_max_left m m') hv hK) (Grow.cx_lim hK) _
      (diaY_wit (hm.trans (Nat.le_max_left m m')) hK (arrow_of_le (Nat.le_max_left m m') ha) t),
    ← Holds.optx_top_iff (Grow.cx_inc (Nat.le_max_right m m') hv' hK) (Grow.cx_lim hK) _
      (diaY_wit (hm.trans (Nat.le_max_left m m')) hK (arrow_of_le (Nat.le_max_left m m') ha) t)]

/-- `◇`'s fact gives presence both ways. -/
theorem pres_of_eq {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w}
    (hw : (g.L m).Has w) (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : VarType}
    {t t' : Term σ (g.cx n w h).toView (.VTypeDia A)} (he : EqAt g S t t') :
    Pres g S hm hv ha t ↔ Pres g S hm hv ha t' := by
  have hd := Holds.dia_at hm hw hv ha he
  constructor
  · intro hp
    exact hd.map₂ hp (.optx_elim (.imp_elim (Proof.hyp List.mem_cons_self)
      (.or_intro1 _ (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
      (Proof.optx_top (Proof.hyp List.mem_cons_self)))
  · intro hp
    exact hd.map₂ hp (Proof.optx_top (.imp_elim (Proof.hyp List.mem_cons_self)
      (.or_intro2 _ (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))))

/-- A present witness is opened at a later stage. -/
theorem pres_opened (H : Henk g S) {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w}
    (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : VarType}
    {t : Term σ (g.cx n w h).toView (.VTypeDia A)} (hp : Pres g S hm hv ha t) :
    ∃ K, m ≤ K ∧ (g.L K).Opened (diaY t v) := by
  obtain ⟨k, hx, hy', hk⟩ := H.optx hp
  obtain ⟨K, hK⟩ := hk.lim
  refine ⟨max K m, Nat.le_max_right _ _, ?_⟩
  have ho := ((g.cx m v hv).on (g.C k) hx).opened_openW _ hy'
  rw [← VarSymb.move_self (diaY t v)]
  exact (hK.up (Nat.le_max_left K m)).tree.opened ho

theorem Term.diaIdx_move {V V' : View} {ρ : Pos → Pos} (h : V.Moves ρ V') {A : VarType}
    (t : Term σ V (.VTypeDia A)) :
    (Term.move h t).diaIdx = t.diaIdx.move (upd ρ V.new V'.new) := by
  cases t
  rfl

/-- The witness read at `v` does not depend on the stage of the term. -/
theorem diaY_wk {n n' : ℕ} (hn : n ≤ n') {w v : Pos} {h : (g.L n).Has w}
    {h' : (g.L n').Has w} {A : VarType} (t : Term σ (g.cx n w h).toView (.VTypeDia A)) :
    diaY (Term.wk (Grow.cx_inc hn h h').view t) v = diaY t v := by
  unfold diaY
  rw [Term.wk, Term.diaIdx_move, VarSymb.move_move]
  obtain ⟨X, hX⟩ := t.diaIdx_wit
  refine VarSymb.move_congr (hX.1.2.all.imp fun p hp => ?_)
  exact upd_comp_new (V := (g.cx n w h).toView) (f := true)
    (fun hb => (g.cx n' w h').toView.not_has_new ((g.mono hn).sk.has _ hb)) p hp

theorem pres_wk {n n' m : ℕ} (hn : n ≤ n') (hm : n' ≤ m) {w v : Pos} {h : (g.L n).Has w}
    {h' : (g.L n').Has w} (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : VarType}
    (t : Term σ (g.cx n w h).toView (.VTypeDia A)) :
    Pres g S hm hv ha (Term.wk (Grow.cx_inc hn h h').view t) ↔ Pres g S (hn.trans hm) hv ha t := by
  unfold Pres
  rw [WFF.optx_congr (diaY_wk hn t) _ (diaY_wit (hn.trans hm) hv ha t) rfl]
  exact Iff.rfl

/-- Terms of one object are present at the same worlds. -/
theorem pres_ob {w v : Pos} {A : VarType} {n n' m m' : ℕ} {h : (g.L n).Has w}
    {h' : (g.L n').Has w} {t : Term σ (g.cx n w h).toView (.VTypeDia A)}
    {t' : Term σ (g.cx n' w h').toView (.VTypeDia A)} (e : ob (S := S) t = ob t')
    (hm : n ≤ m) (hm' : n' ≤ m') (hv : (g.L m).Has v) (hv' : (g.L m').Has v)
    (ha : (g.L m).Arrow w v) (ha' : (g.L m').Arrow w v) :
    Pres g S hm hv ha t ↔ Pres g S hm' hv' ha' t' := by
  have l₁ := Nat.le_max_left n n'
  have l₂ := Nat.le_max_right n n'
  have hN := Grow.has_up l₁ h
  have hs := (same_iff (S := S) (a := ⟨n, h, t⟩) (b := ⟨n', h', t'⟩) l₁ l₂).mp (Quotient.eq.mp e)
  have hM : max n n' ≤ max (max m m') (max n n') := Nat.le_max_right _ _
  have hmM : m ≤ max (max m m') (max n n') := (Nat.le_max_left m m').trans (Nat.le_max_left _ _)
  have hm'M : m' ≤ max (max m m') (max n n') := (Nat.le_max_right m m').trans (Nat.le_max_left _ _)
  have hvM := Grow.has_up hmM hv
  have haM := arrow_of_le hmM ha
  have hwM := Grow.has_up hM hN
  have k := pres_of_eq hM hwM hvM haM hs
  rw [Nm.at, Nm.at, pres_wk l₁ hM hvM haM t, pres_wk l₂ hM hvM haM t'] at k
  rw [pres_stage hm (l₁.trans hM) hv hvM ha haM, pres_stage hm' (l₂.trans hM) hv' hvM ha' haM]
  exact k

variable (g S) in
/-- ⭐**Where a possible object is present**: the accessible worlds whose witness it is. -/
def posExt {w v : Pos} {A : VarType} (q : Obj (σ := σ) g S w (.VTypeDia A)) : Prop :=
  Acc g w v ∧ ∃ (r : Rep q) (m : ℕ) (hm : r.n ≤ m) (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v),
    Pres g S hm hv ha r.t

/-- ⭐**Presence, by any term and stage.** -/
theorem posExt_ob {w v : Pos} {A : VarType} {n m : ℕ} {h : (g.L n).Has w}
    (t : Term σ (g.cx n w h).toView (.VTypeDia A)) (hm : n ≤ m) (hv : (g.L m).Has v)
    (ha : (g.L m).Arrow w v) : posExt g S (v := v) (ob t) ↔ Pres g S hm hv ha t := by
  constructor
  · rintro ⟨-, r, m', hm', hv', ha', hp⟩
    exact (pres_ob r.eq.symm hm' hm hv' hv ha' ha).mp hp
  · intro hp
    exact ⟨⟨m, ha⟩, ⟨n, h, t, rfl⟩, m, hm, hv, ha, hp⟩

/-! ## Contents -/

/-- ⭐**A possible object's content at `v`**, where its witness is opened. -/
noncomputable def diaAt {n K : ℕ} (hK : n ≤ K) {w v : Pos} {h : (g.L n).Has w}
    (hv : (g.L K).Has v) (ha : (g.L K).Arrow w v) {A : VarType}
    (t : Term σ (g.cx n w h).toView (.VTypeDia A)) (ho : (g.L K).Opened (diaY t v)) :
    Term σ (g.cx K v hv).toView A :=
  Term.move (((pm hK hv ha).openW t.diaIdx (View.Poss.wit t.diaIdx_wit)
    (diaY_wit hK hv ha t)).trans_le
      (Ctx.openW_le (Γ := g.cx K v hv) (diaY_wit hK hv ha t) ho).view) t.diaBody

variable {H : Henk g S}

theorem val_move_move (vw : g.World) (A : VarType) {ρ ρ' ρ'' : Pos → Pos} {V V' : View} {n m : ℕ}
    {h : (g.L n).Has vw.1} {h' : (g.L m).Has vw.1} (M₀ : V.Moves ρ V')
    (M₂ : V'.Moves ρ' (g.cx n vw.1 h).toView) (M₁ : V.Moves ρ'' (g.cx m vw.1 h').toView)
    (e : ∀ p, V.tree.Has p → ρ' (ρ p) = ρ'' p) (s : Term σ V A) :
    val H vw A (Term.move M₂ (Term.move M₀ s)) = val H vw A (Term.move M₁ s) := by
  rw [Term.move_move M₀ M₂ (M₀.comp M₂) (fun _ _ => rfl)]
  exact val_move vw A _ _ e s

/-- The content does not depend on the stages. -/
theorem val_diaAt {n n' K K' : ℕ} (hn : n ≤ n') (hK : n ≤ K) (hK' : n' ≤ K') {w : Pos}
    (vw : g.World) {h : (g.L n).Has w} {h' : (g.L n').Has w} (hv : (g.L K).Has vw.1)
    (hv' : (g.L K').Has vw.1) (ha : (g.L K).Arrow w vw.1) (ha' : (g.L K').Arrow w vw.1)
    {A : VarType} (t : Term σ (g.cx n w h).toView (.VTypeDia A))
    (ho : (g.L K).Opened (diaY t vw.1))
    (ho' : (g.L K').Opened (diaY (Term.wk (Grow.cx_inc hn h h').view t) vw.1)) :
    val H vw A (diaAt hK' hv' ha' (Term.wk (Grow.cx_inc hn h h').view t) ho') =
      val H vw A (diaAt hK hv ha t ho) := by
  cases t with
  | diatm y hy s =>
      unfold diaAt
      exact val_move_move vw A _ _ _ (fun p hp => upd_comp_new (V := (g.cx n w h).toView) (f :=
          true)
        (fun hb => (g.cx n' w h').toView.not_has_new ((g.mono hn).sk.has _ hb)) p
        (View.has_openW hp)) s

/-- ⭐**`≡` possible objects have `≡` contents** where both are present. -/
theorem eqAt_diaAt {n K : ℕ} (hK : n ≤ K) {w v : Pos} {h : (g.L n).Has w}
    (hw : (g.L K).Has w) (hv : (g.L K).Has v) (ha : (g.L K).Arrow w v) {A : VarType}
    {t t' : Term σ (g.cx n w h).toView (.VTypeDia A)} (he : EqAt g S t t')
    (ho : (g.L K).Opened (diaY t v)) (ho' : (g.L K).Opened (diaY t' v)) :
    EqAt g S (diaAt hK hv ha t ho) (diaAt hK hv ha t' ho') := by
  have hd := Holds.dia_at hK hw hv ha he
  have hpres : Holds g S ⟨g.cx K v hv, .optx (diaY t v) (diaY_wit hK hv ha t) .top⟩ :=
    Holds.thm (Grow.cx_lim hv) (.optx_intro (Γ := g.cx K v hv) (diaY_wit hK hv ha t) ho .top_intro)
  have h2 := hd.map₂ hpres (.imp_elim (Proof.hyp List.mem_cons_self)
    (.or_intro1 _ (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
  have h3 := h2.map (Proof.optx_open (Δ := g.cx K v hv) ho (Proof.hyp List.mem_cons_self))
  have h4 := h3.map (Proof.optx_open (Δ := g.cx K v hv) ho' (Proof.hyp List.mem_cons_self))
  rw [WFF.eqH_mono, WFF.eqH_mono, Term.mono_mono, Term.mono_mono] at h4
  unfold diaAt₁ diaAt₂ at h4
  rw [Term.mono_move, Term.mono_move] at h4
  exact h4

/-- ⭐**Terms of one object have one content.** -/
theorem diaAt_val_eq {w : Pos} (vw : g.World) {A : VarType} {n n' K K' : ℕ}
    {h : (g.L n).Has w} {h' : (g.L n').Has w} {t : Term σ (g.cx n w h).toView (.VTypeDia A)}
    {t' : Term σ (g.cx n' w h').toView (.VTypeDia A)} (e : ob (S := S) t = ob t')
    (hK : n ≤ K) (hK' : n' ≤ K') (hv : (g.L K).Has vw.1) (hv' : (g.L K').Has vw.1)
    (ha : (g.L K).Arrow w vw.1) (ha' : (g.L K').Arrow w vw.1)
    (ho : (g.L K).Opened (diaY t vw.1)) (ho' : (g.L K').Opened (diaY t' vw.1)) :
    val H vw A (diaAt hK hv ha t ho) = val H vw A (diaAt hK' hv' ha' t' ho') := by
  have l₁ := Nat.le_max_left n n'
  have l₂ := Nat.le_max_right n n'
  have hN := Grow.has_up l₁ h
  have hs := (same_iff (S := S) (a := ⟨n, h, t⟩) (b := ⟨n', h', t'⟩) l₁ l₂).mp (Quotient.eq.mp e)
  have hM : max n n' ≤ max (max K K') (max n n') := Nat.le_max_right _ _
  have hKM : K ≤ max (max K K') (max n n') := (Nat.le_max_left K K').trans (Nat.le_max_left _ _)
  have hK'M : K' ≤ max (max K K') (max n n') := (Nat.le_max_right K K').trans (Nat.le_max_left _ _)
  have hvM := Grow.has_up hKM hv
  have haM := arrow_of_le hKM ha
  have hwM := Grow.has_up hM hN
  have ho₁ : (g.L (max (max K K') (max n n'))).Opened (diaY (Nm.at ⟨n, h, t⟩ l₁) vw.1) := by
    rw [Nm.at, diaY_wk l₁]; exact (g.mono hKM).opened ho
  have ho₂ : (g.L (max (max K K') (max n n'))).Opened (diaY (Nm.at ⟨n', h', t'⟩ l₂) vw.1) := by
    rw [Nm.at, diaY_wk l₂]; exact (g.mono hK'M).opened ho'
  have k := (val_eq_iff (H := H) vw A).mpr (eqAt_diaAt hM hwM hvM haM hs ho₁ ho₂)
  rw [val_diaAt l₁ hK hM vw hv hvM ha haM t ho,
    val_diaAt l₂ hK' hM vw hv' hvM ha' haM t' ho'] at k
  exact k

/-- Where a possible object is present, its witness is opened at some stage. -/
theorem posVal_exists (H : Henk g S) {w v : g.World} {A : VarType}
    {q : Obj (σ := σ) g S w.1 (.VTypeDia A)} (hp : posExt g S (v := v.1) q) (r : Rep q) :
    ∃ K, ∃ hK : r.n ≤ K, ∃ hv : (g.L K).Has v.1, ∃ ha : (g.L K).Arrow w.1 v.1,
      (g.L K).Opened (diaY r.t v.1) := by
  obtain ⟨-, r', m, hm, hv, ha, hpr⟩ := hp
  have hm₂ : r.n ≤ max m r.n := Nat.le_max_right _ _
  have hv₂ := Grow.has_up (Nat.le_max_left m r.n) hv
  have ha₂ := arrow_of_le (Nat.le_max_left m r.n) ha
  have hp₂ := (pres_ob (r'.eq.symm.trans r.eq) hm hm₂ hv hv₂ ha ha₂).mp hpr
  obtain ⟨K, hK, ho⟩ := pres_opened H hm₂ hv₂ ha₂ hp₂
  exact ⟨K, hm₂.trans hK, Grow.has_up hK hv₂, arrow_of_le hK ha₂, ho⟩

variable (H) in
/-- ⭐**A possible object's content where it is present.** -/
noncomputable def posVal {w v : g.World} {A : VarType} (q : Obj (σ := σ) g S w.1 (.VTypeDia A))
    (hp : posExt g S (v := v.1) q) : (cframe H).Dom A v :=
  have r := Classical.choice (Rep.nonempty q)
  have e := posVal_exists H hp r
  val H v A (diaAt e.choose_spec.choose e.choose_spec.choose_spec.choose
    e.choose_spec.choose_spec.choose_spec.choose r.t
    e.choose_spec.choose_spec.choose_spec.choose_spec)

/-- ⭐**A possible object's content, by any term and stage.** -/
theorem posVal_ob {w v : g.World} {A : VarType} {n K : ℕ} {h : (g.L n).Has w.1}
    (t : Term σ (g.cx n w.1 h).toView (.VTypeDia A)) (hp : posExt g S (v := v.1) (ob t))
    (hK : n ≤ K) (hv : (g.L K).Has v.1) (ha : (g.L K).Arrow w.1 v.1)
    (ho : (g.L K).Opened (diaY t v.1)) :
    posVal H (ob t) hp = val H v A (diaAt hK hv ha t ho) := by
  unfold posVal
  exact diaAt_val_eq v (Classical.choice (Rep.nonempty (ob (S := S) t))).eq.symm _ _ _ _ _ _ _ _

theorem posExt_acc {w v : Pos} {A : VarType} {q : Obj (σ := σ) g S w (.VTypeDia A)}
    (h : posExt g S (v := v) q) : Acc g w v := h.1

theorem Term.move_comp {ρ ρ' : Pos → Pos} {V V' V'' : View} (h : V.Moves ρ V')
    (h' : V'.Moves ρ' V'') {T : VarType} (t : Term σ V T) :
    Term.move h' (Term.move h t) = Term.move (h.comp h') t :=
  Term.move_move _ _ _ (fun _ _ => rfl) t

theorem _root_.V13.Ctx.Inc.wit {Γ Γ' : Ctx} (h : Γ.Inc Γ') {y : VarSymb} {X : VarType} (hy : Γ.Wit y
    X) :
    Γ'.Wit y X := ⟨hy.1.trans h.view.focus, h.view.tree.wit hy.2⟩

/-- ⭐**A possible object is its extent and its contents.** -/
theorem pos_ext {w : g.World} {A : VarType} {p q : Obj (σ := σ) g S w.1 (.VTypeDia A)}
    (hE : ∀ v : g.World, posExt g S (v := v.1) p ↔ posExt g S (v := v.1) q)
    (hV : ∀ (v : g.World) (hp : posExt g S (v := v.1) p) (hq : posExt g S (v := v.1) q),
      posVal H p hp = posVal H q hq) : p = q := by
  obtain ⟨n, h, t, t', rfl, rfl⟩ := exists_ob₂ p q
  rw [ob_eq_iff]
  by_contra hne
  have hn : Holds g S ⟨g.cx n w.1 h, (WFF.eqH (.VTypeDia A) t t').neg⟩ :=
    (H.comp _ (Grow.cx_lim h) _).resolve_left hne
  rw [t.dia_eta, t'.dia_eta] at hn
  obtain ⟨k, hx, hk⟩ := H.box hn
  rw [WFF.diaShape_move] at hk
  have hl := hk.lim
  rw [Holds.neg_iff H.cons H.comp hl, Holds.imp_iff H.cons H.comp hl] at hk
  obtain ⟨hX, hY⟩ := Classical.not_imp.mp hk
  rw [Holds.or_iff H.cons H.comp hl] at hX
  obtain ⟨K₀, hK₀⟩ := hl
  have hΩK : ((g.cx n w.1 h).on (g.C k) hx).push.In (g.C (max K₀ n)) :=
    ⟨(hK₀.up (Nat.le_max_left K₀ n)).tree, (hK₀.up (Nat.le_max_left K₀ n)).sd⟩
  have hvK : (g.L (max K₀ n)).Has ((g.cx n w.1 h).on (g.C k) hx).new :=
    hΩK.tree.sk.has _ ((g.cx n w.1 h).on (g.C k) hx).push.here
  have haK : (g.L (max K₀ n)).Arrow w.1 ((g.cx n w.1 h).on (g.C k) hx).new :=
    hΩK.tree.arrow (((g.cx n w.1 h).on (g.C k) hx).toView.arrow_push false)
  have hl' : (((g.cx n w.1 h).on (g.C k) hx).push.on (g.C (max K₀ n)) hΩK).Lim g :=
    ⟨max K₀ n, ⟨Tree.Le.refl _, rfl⟩⟩
  have i₂ : (g.cx (max K₀ n) _ hvK).Inc (((g.cx n w.1 h).on (g.C k) hx).push.on (g.C (max K₀ n))
      hΩK) :=
    ⟨⟨Tree.Le.refl _, rfl⟩, rfl, List.nil_prefix⟩
  have pres_of : ∀ (u : Term σ (g.cx n w.1 h).toView (.VTypeDia A))
      (hy : ∃ X, ((g.cx n w.1 h).on (g.C k) hx).push.Wit (diaY u ((g.cx n w.1 h).on (g.C k) hx).new)
          X),
      Holds g S ⟨((g.cx n w.1 h).on (g.C k) hx).push, .optx _ hy .top⟩ →
        Pres g S (Nat.le_max_right K₀ n) hvK haK u := fun u hy hh => by
    unfold Pres
    rw [← Holds.optx_top_iff i₂ hl' _ (hy.imp fun _ => (Ctx.inc_on hΩK).wit)]
    exact (Holds.optx_top_iff (Ctx.inc_on hΩK) hl' hy _).mpr hh
  let v : g.World := ⟨_, _, hvK⟩
  have both : Pres g S (Nat.le_max_right K₀ n) hvK haK t ∧ Pres g S (Nat.le_max_right K₀
      n) hvK haK t' := by
    rcases hX with hX | hX
    · have pt := pres_of t _ hX
      exact ⟨pt, (posExt_ob t' _ hvK haK).mp ((hE v).mp ((posExt_ob t _ hvK haK).mpr pt))⟩
    · have pt' := pres_of t' _ hX
      exact ⟨(posExt_ob t _ hvK haK).mp ((hE v).mpr ((posExt_ob t' _ hvK haK).mpr pt')), pt'⟩
  obtain ⟨K₁, hK₁, ho₁⟩ := pres_opened H _ hvK haK both.1
  obtain ⟨K₂, hK₂, ho₂⟩ := pres_opened H _ hvK haK both.2
  have hn₁ : n ≤ max K₁ K₂ := (Nat.le_max_right K₀ n).trans (hK₁.trans (Nat.le_max_left _ _))
  have hk₁ : max K₀ n ≤ max K₁ K₂ := hK₁.trans (Nat.le_max_left _ _)
  have hv₁ := Grow.has_up hk₁ hvK
  have ha₁ := arrow_of_le hk₁ haK
  have ho₁' := (g.mono (Nat.le_max_left K₁ K₂)).opened ho₁
  have ho₂' := (g.mono (Nat.le_max_right K₁ K₂)).opened ho₂
  have e := hV v ((posExt_ob t _ hvK haK).mpr both.1) ((posExt_ob t' _ hvK haK).mpr both.2)
  rw [posVal_ob t _ hn₁ hv₁ ha₁ ho₁', posVal_ob t' _ hn₁ hv₁ ha₁ ho₂'] at e
  have hq := (val_eq_iff v A).mp e
  apply hY
  have hΩ' : ((g.cx n w.1 h).on (g.C k) hx).push.In (g.C (max K₁ K₂)) := hΩK.trans
    ⟨g.mono hk₁, (g.ctx_in hk₁).sd⟩
  rw [← Holds.wk_iff (Ctx.inc_on hΩ') ⟨_, ⟨Tree.Le.refl _, rfl⟩⟩]
  have i₃ : (g.cx (max K₁ K₂) _ hv₁).Inc (((g.cx n w.1 h).on (g.C k) hx).push.on (g.C _) hΩ') :=
    ⟨⟨Tree.Le.refl _, rfl⟩, rfl, List.nil_prefix⟩
  refine Holds.cut (Δ := ((g.cx n w.1 h).on (g.C k) hx).push.on (g.C (max K₁ K₂)) hΩ')
    ⟨_, ⟨Tree.Le.refl _, rfl⟩⟩ (H₀ := [⟨_, WFF.eqH A (diaAt hn₁ hv₁ ha₁ t ho₁')
      (diaAt hn₁ hv₁ ha₁ t' ho₂')⟩]) (fun x hx => by rw [List.mem_singleton.mp hx]; exact i₃.in)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hq) ?_
  rw [← VarSymb.move_self (diaY t _)] at ho₁'
  rw [← VarSymb.move_self (diaY t' _)] at ho₂'
  refine .optx_intro (Γ := ((g.cx n w.1 h).on (g.C k) hx).push.on (g.C (max K₁ K₂)) hΩ') _ ho₁'
    (.optx_intro (Γ := ((g.cx n w.1 h).on (g.C k) hx).push.on (g.C (max K₁ K₂)) hΩ') _ ho₂'
      (Proof.cast ?_ (.ax (List.mem_singleton_self _) i₃)))
  rw [WFF.wk, WFF.eqH_move, WFF.mono_mono, WFF.eqH_move, WFF.eqH_mono]
  unfold diaAt
  simp only [Term.move_comp, Term.mono_move, Term.move_mono]

end Canon

end V13
