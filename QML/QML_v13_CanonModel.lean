import QML.QML_v13_CanonObj

/-!
# QML v13 — the canonical model

A descendant names its ancestor's objects.  So what a necessary object delivers there is its term's
body, moved to the descendant's layer (`World.necVal`), and a possible object is present where its
moved witness is opened, with its moved body for content (`World.posVal`).  Both are injective
because `≡` at `□` and at `◇` is a `□` formula, and `□` is truth at every child.  The combinators
act on terms (`Comb.tm`), homomorphically (`World.eval_val`): T's by moving a body down to the layer
it was built at, 4's by moving it one layer further up.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Combinators on terms -/

/-- ⭐**A combinator applied to a term.** -/
def Comb.tm : {A B : VarType} → Comb σ A B → {Γ : Ctx} → Term σ Γ A → Term σ Γ B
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
  | _, _, .strength _ _, Γ, t => .diatm t.sndT.diaIdx t.sndT.diaIdx_wit
      (.pair (Term.mono (Γ.push.le_openW _) t.fstT.boxBody) t.sndT.diaBody)
  | _, _, .here hT _, Γ, t => Term.move (Γ.push_moves_here hT) t.boxBody
  | _, _, .diaHere hT _, Γ, t =>
      .diatm (t.boxBody.diaIdx.move (dropMap Γ.push.focus 0))
        (t.boxBody.diaIdx_wit.imp fun _ h => (Γ.push.push_moves_here hT).witF h)
        (Term.move ((Γ.push.push_moves_here hT).openW _) t.boxBody.diaBody)
  | _, _, .boxDup h4 _, Γ, t => .boxtm (.boxtm (Term.move (Γ.push_moves_two h4) t.boxBody))
  | _, _, .diaDup h4 _, Γ, t =>
      .boxtm (.diatm (t.diaIdx.move (dropMap Γ.focus 2))
        (t.diaIdx_wit.imp fun _ h => (Γ.push_moves_two h4).witF h)
        (Term.move ((Γ.push_moves_two h4).openW _) t.diaBody))

/-- T's map commutes with every map. -/
theorem dropMap_zero_comm {ρ : ℕ → ℕ} (h : ArrMap ρ) (f l : ℕ) (hl : l ≤ f + 1) :
    ρ (dropMap f 0 l) = dropMap (ρ f) 0 (upMap ρ f l) := by
  by_cases h' : l ≤ f
  · rw [dropMap_le h', upMap_le h', dropMap_le (h.le h')]
  · obtain rfl : l = f + 1 := by omega
    rw [upMap_succ, dropMap_succ, dropMap_succ]
    rfl

/-- 4's map commutes with every map. -/
theorem dropMap_two_comm {ρ : ℕ → ℕ} (h : ArrMap ρ) (f l : ℕ) (hl : l ≤ f + 1) :
    upMap (upMap ρ f) (f + 1) (dropMap f 2 l) = dropMap (ρ f) 2 (upMap ρ f l) := by
  by_cases h' : l ≤ f
  · rw [dropMap_le h', upMap_le (by omega), upMap_le h', dropMap_le (h.le h')]
  · obtain rfl : l = f + 1 := by omega
    have e := upMap_succ ρ f
    rw [dropMap_succ f 2, e, dropMap_succ]
    change upMap (upMap ρ f) (f + 1) (f + 1 + 1) = _
    rw [upMap_succ, e]

/-- ⭐**Moving commutes with the combinators.** -/
theorem Comb.tm_move : ∀ {A B : VarType} (G : Comb σ A B) {ρ : ℕ → ℕ} {Γ Γ' : Ctx}
    (h : Γ.Moves ρ Γ') (t : Term σ Γ A), Term.move h (G.tm t) = G.tm (Term.move h t)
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
  | _, _, .here hT _, _, Γ, Γ', h, .boxtm a => by
      simp only [Comb.tm, Term.move, Term.boxBody]
      refine Term.move_comm _ _ _ _ (fun l hl => ?_) a
      rw [h.focus]
      exact dropMap_zero_comm h.arr Γ.focus l hl
  | _, _, .diaHere hT _, ρ, Γ, Γ', h, .boxtm (.diatm y hy b) => by
      simp only [Comb.tm, Term.move, Term.boxBody, Term.diaIdx, Term.diaBody]
      have e : ∀ l, l ≤ Γ.push.focus + 1 → upMap ρ Γ.focus (dropMap Γ.push.focus 0 l) =
          dropMap Γ'.push.focus 0 (upMap (upMap ρ Γ.focus) Γ.push.focus l) := fun l hl => by
        rw [h.push.focus]
        exact dropMap_zero_comm h.push.arr Γ.push.focus l hl
      have hl : y.layer = Γ.push.focus + 1 := hy.elim fun _ h => (Ctx.wit_iff.mp h).1
      refine Term.diatm_congr_wit (VarSymb.move_comm (ArrMap.drop _ (ModalSys.arr_zero hT))
        (h.push.arr.up _) y fun l h => e l (hl ▸ h)) _ _ ?_
      rw [Term.mono_move]
      exact Term.move_comm _ _ _ _ e b
  | _, _, .boxDup h4 _, ρ, Γ, Γ', h, .boxtm a => by
      simp only [Comb.tm, Term.move, Term.boxBody]
      refine congrArg _ (congrArg _ (Term.move_comm _ _ _ _ (fun l hl => ?_) a))
      rw [h.focus]
      exact dropMap_two_comm h.arr Γ.focus l hl
  | _, _, .diaDup h4 _, ρ, Γ, Γ', h, .diatm y hy b => by
      simp only [Comb.tm, Term.move, Term.diaIdx, Term.diaBody]
      have e : ∀ l, l ≤ Γ.focus + 1 → upMap (upMap ρ Γ.focus) Γ.push.focus (dropMap Γ.focus 2 l) =
          dropMap Γ'.focus 2 (upMap ρ Γ.focus l) := fun l hl => by
        rw [h.focus]
        exact dropMap_two_comm h.arr Γ.focus l hl
      have hl : y.layer = Γ.focus + 1 := hy.elim fun _ h => (Ctx.wit_iff.mp h).1
      refine congrArg _ (Term.diatm_congr_wit (VarSymb.move_comm
        (ArrMap.drop _ (ModalSys.arr_two h4 (Nat.le_refl 2))) (h.arr.up _) y
        fun l h => e l (hl ▸ h)) _ _ ?_)
      rw [Term.mono_move]
      exact Term.move_comm _ _ _ _ e b

theorem Term.boxBody_mono {Γ Γ' : Ctx} {A : VarType} (h : Γ.Le Γ') (t : Term σ Γ (.VTypeBox A)) :
    (Term.mono h t).boxBody = Term.mono h.push t.boxBody := by
  cases t
  rfl

variable [ModalSys.UpArrows] [Countable σ.FuncSyms] [Countable σ.RelSyms]

namespace World

variable {w v : World σ}

/-! ## Necessary objects at a descendant -/

/-- `≡` necessary objects deliver the same value. -/
theorem necVal_eq {d : ℕ} (hd : ModalSys.arr d = true) (hv : Desc d w v) {A : VarType} {n n' : ℕ}
    {t : Term σ (w.ctx n) (.VTypeBox A)} {s : Term σ (w.ctx n') (.VTypeBox A)}
    (e : w.ob t = w.ob s) {m m' : ℕ} (h : (w.ctx n).push.Moves (dropMap w.top d) (v.ctx m))
    (h' : (w.ctx n').push.Moves (dropMap w.top d) (v.ctx m')) :
    v.val A (Term.move h t.boxBody) = v.val A (Term.move h' s.boxBody) := by
  have l := w.ctx_le (Nat.le_max_left n n')
  have l' := w.ctx_le (Nat.le_max_right n n')
  rw [← ob_mono (Nat.le_max_left n n') t, ← ob_mono (Nat.le_max_right n n') s, ob_eq_iff,
    (Term.mono l t).box_eta, (Term.mono l' s).box_eta] at e
  obtain ⟨M, hM⟩ := hv.push_moves hd (Γ := w.ctx (max n n')) rfl (w.ctx_in _)
  have hb := hv.box hd (Γ := w.ctx (max n n')) rfl e hM ((w.ctx_wf _).1.push _)
  rw [WFF.eqH_move, Term.boxBody_mono, Term.boxBody_mono, Term.move_mono, Term.move_mono] at hb
  exact (v.val_move' A h _ (fun _ _ => rfl) _).trans
    (((val_eq_iff A).mpr hb).trans (v.val_move' A _ h' (fun _ _ => rfl) _))

theorem exists_necVal (hv : w.Acc v) {A : VarType} (q : w.Obj (.VTypeBox A)) :
    ∃ x : (cframe σ).Dom A v, ∀ (d : ℕ), ModalSys.arr d = true → Desc d w v →
      ∀ (n : ℕ) (t : Term σ (w.ctx n) (.VTypeBox A)), q = w.ob t →
      ∀ (m : ℕ) (h : (w.ctx n).push.Moves (dropMap w.top d) (v.ctx m)),
        x = v.val A (Term.move h t.boxBody) := by
  obtain ⟨d, hd, hv⟩ := hv
  obtain ⟨n, t, rfl⟩ := exists_ob q
  obtain ⟨m, h⟩ := hv.push_moves hd (Γ := w.ctx n) rfl (w.ctx_in _)
  refine ⟨v.val A (Term.move h t.boxBody), fun d' hd' hv' n' s e m' h' => ?_⟩
  obtain rfl : d = d' := Nat.add_left_cancel (hv.top.symm.trans hv'.top)
  exact necVal_eq hd hv e h h'

/-- ⭐**A necessary object's value at an accessible world**: its body, moved there. -/
noncomputable def necVal {A : VarType} (q : w.Obj (.VTypeBox A)) (hv : w.Acc v) :
    (cframe σ).Dom A v := (exists_necVal hv q).choose

theorem necVal_ob {d : ℕ} (hd : ModalSys.arr d = true) (hv : Desc d w v) (ha : w.Acc v)
    {A : VarType} {n : ℕ} (t : Term σ (w.ctx n) (.VTypeBox A)) {m : ℕ}
    (h : (w.ctx n).push.Moves (dropMap w.top d) (v.ctx m)) :
    necVal (w.ob t) ha = v.val A (Term.move h t.boxBody) :=
  (exists_necVal ha (w.ob t)).choose_spec d hd hv n t rfl m h

/-- At a child the body needs no move. -/
theorem necVal_child (hv : w.Child v) (ha : w.Acc v) {A : VarType} {n : ℕ}
    (t : Term σ (w.ctx n) (.VTypeBox A)) {m : ℕ} (h : (w.ctx n).push.Le (v.ctx m)) :
    necVal (w.ob t) ha = v.val A (Term.mono h t.boxBody) :=
  (necVal_ob ModalSys.arr_one hv.desc ha t (.of_le_drop h _)).trans
    (congrArg _ (Term.move_id _ h (fun l _ => dropMap_one _ l) _))

theorem Child.push_le (hv : w.Child v) {Γ : Ctx} (hf : Γ.focus = w.top)
    (hΓ : Γ.layers.In w.toChain) : ∃ m, Γ.push.Le (v.ctx m) := by
  obtain ⟨m, hm⟩ := hv.push_in hf hΓ
  exact ⟨m, by change Γ.focus + 1 = v.top; rw [hf, hv.top], hm⟩

/-- ⭐**A necessary object is its values.** -/
theorem nec_ext {A : VarType} {p q : w.Obj (.VTypeBox A)}
    (h : ∀ v (hv : w.Acc v), necVal p hv = necVal q hv) : p = q := by
  obtain ⟨n₁, t₁, rfl⟩ := exists_ob p
  obtain ⟨n₂, t₂, rfl⟩ := exists_ob q
  rw [← ob_mono (Nat.le_max_left n₁ n₂) t₁, ← ob_mono (Nat.le_max_right n₁ n₂) t₂] at h ⊢
  generalize Term.mono (w.ctx_le (Nat.le_max_left n₁ n₂)) t₁ = t at h ⊢
  generalize Term.mono (w.ctx_le (Nat.le_max_right n₁ n₂)) t₂ = s at h ⊢
  rw [ob_eq_iff, t.box_eta, s.box_eta]
  refine (box_iff (Γ := w.ctx _) rfl (w.ctx_in _)).mpr fun v hv => ?_
  obtain ⟨m, hm⟩ := hv.push_le (Γ := w.ctx (max n₁ n₂)) rfl (w.ctx_in _)
  have := h v hv.acc
  rw [necVal_child hv _ t hm, necVal_child hv _ s hm, val_eq_iff, ← WFF.eqH_mono] at this
  exact this.of_mono hm

/-! ## Possible objects at a descendant -/

theorem Opened.le (h : v.Opened (y : VarSymb)) {Γ : Ctx} (hf : Γ.focus = v.top)
    (hΓ : Γ.layers.In v.toChain) : ∃ n, (Γ.openW y).Le (v.ctx n) := by
  obtain ⟨n, -, hn⟩ := h.openW_le hf hΓ
  exact ⟨n, hn⟩

theorem Opened.top_in {y : VarSymb} (h : v.Opened y) {Γ : Ctx} (hf : Γ.focus = v.top)
    (hΓ : Γ.layers.In v.toChain) : (Γ.openW y).layers.In v.toChain := by
  obtain ⟨m, hm⟩ := h.le hf hΓ
  exact ⟨m, hm.layers⟩

/-- `◇⁰`'s body over the language of `w`, read at a descendant where the witness is opened. -/
theorem Desc.open_moves {d : ℕ} (hd : ModalSys.arr d = true) (hv : Desc d w v) {n : ℕ}
    {y : VarSymb} (ho : v.Opened (y.move (dropMap w.top d))) :
    ∃ m, ((w.ctx n).push.openW y).Moves (dropMap w.top d) (v.ctx m) := by
  obtain ⟨m, hm⟩ := hv.push_moves hd (Γ := w.ctx n) rfl (w.ctx_in _)
  obtain ⟨m', h'⟩ := ho.le (Γ := v.ctx m) rfl (v.ctx_in m)
  exact ⟨m', (hm.openW y).trans_le h'⟩

/-- `◇⁰_y ⊤` at a world: the witness is opened. -/
theorem optx_top_iff {Γ : Ctx} (hf : Γ.focus = v.top) (hΓ : Γ.layers.In v.toChain) {y : VarSymb}
    {hy : ∃ X, Γ.wit y = some X} : v.Th (.optx y hy .top) ↔ v.Opened y :=
  (optx_iff hf hΓ).trans ⟨fun h => h.1, fun h => ⟨h, .thm (h.top_in hf hΓ) .top_intro⟩⟩

/-- ⭐**`≡` at `◇`, at the children**: where either content is present, both are, and `≡`. -/
theorem dia_iff {A : VarType} {n : ℕ} {t s : Term σ (w.ctx n) (.VTypeDia A)} :
    w.Th (WFF.eqH (.VTypeDia A) t s) ↔ ∀ v, w.Child v → v.Opened t.diaIdx ∨ v.Opened s.diaIdx →
      v.Opened t.diaIdx ∧ v.Opened s.diaIdx ∧ v.Th (WFF.eqH A
        (Term.mono ((w.ctx n).push.openW _ |>.le_openW s.diaIdx) t.diaBody)
        (Term.mono ((w.ctx n).push.le_openW_swap t.diaIdx _) s.diaBody)) := by
  rcases t with _ | _ | _ | _ | _ | ⟨y, hy, a⟩
  rcases s with _ | _ | _ | _ | _ | ⟨y', hy', b⟩
  refine (box_iff (Γ := w.ctx n) rfl (w.ctx_in n)).trans
    (forall_congr' fun v => forall_congr' fun hv => ?_)
  have hf : (w.ctx n).push.focus = v.top := hv.top.symm
  have hin := hv.push_in (Γ := w.ctx n) rfl (w.ctx_in n)
  exact (imp_iff hf hin).trans (imp_congr ((or_iff hf hin).trans
    (or_congr (optx_top_iff hf hin) (optx_top_iff hf hin)))
    ((optx_iff hf hin).trans (and_congr_right fun ho =>
      optx_iff (Γ := (w.ctx n).push.openW y) hf (ho.top_in hf hin))))

/-- ⭐**`≡` possible objects at a descendant**: present together, with the same content. -/
theorem posVal_eq {d : ℕ} (hd : ModalSys.arr d = true) (hv : Desc d w v) {A : VarType} {n n' : ℕ}
    {t : Term σ (w.ctx n) (.VTypeDia A)} {s : Term σ (w.ctx n') (.VTypeDia A)}
    (e : w.ob t = w.ob s) : (v.Opened (t.diaIdx.move (dropMap w.top d)) ↔
        v.Opened (s.diaIdx.move (dropMap w.top d))) ∧
      ∀ {m m' : ℕ} (h : ((w.ctx n).push.openW t.diaIdx).Moves (dropMap w.top d) (v.ctx m))
        (h' : ((w.ctx n').push.openW s.diaIdx).Moves (dropMap w.top d) (v.ctx m')),
        v.val A (Term.move h t.diaBody) = v.val A (Term.move h' s.diaBody) := by
  have l := w.ctx_le (Nat.le_max_left n n')
  have l' := w.ctx_le (Nat.le_max_right n n')
  rw [← ob_mono (Nat.le_max_left n n') t, ← ob_mono (Nat.le_max_right n n') s, ob_eq_iff] at e
  rcases t with _ | _ | _ | _ | _ | ⟨y, hy, a⟩
  rcases s with _ | _ | _ | _ | _ | ⟨y', hy', b⟩
  obtain ⟨M, hM⟩ := hv.push_moves hd (Γ := w.ctx (max n n')) rfl (w.ctx_in _)
  have hb := hv.box hd (Γ := w.ctx (max n n')) rfl e hM ((w.ctx_wf _).1.push _)
  simp only [WFF.move] at hb
  have key := fun ho : v.Opened (y.move (dropMap w.top d)) ∨
      v.Opened (y'.move (dropMap w.top d)) =>
    (optx_iff (Γ := v.ctx M) rfl (v.ctx_in M)).mp
      ((imp_iff (Γ := v.ctx M) rfl (v.ctx_in M)).mp hb ((or_iff (Γ := v.ctx M) rfl
        (v.ctx_in M)).mpr (ho.imp (optx_top_iff (Γ := v.ctx M) rfl (v.ctx_in M)).mpr
          (optx_top_iff (Γ := v.ctx M) rfl (v.ctx_in M)).mpr)))
  have key' := fun ho : v.Opened (y.move (dropMap w.top d)) ∨
      v.Opened (y'.move (dropMap w.top d)) =>
    (optx_iff (Γ := (v.ctx M).openW (y.move (dropMap w.top d))) rfl
      ((key ho).1.top_in rfl (v.ctx_in M))).mp (key ho).2
  simp only [Term.diaIdx, Term.diaBody]
  refine ⟨⟨fun h => (key' (Or.inl h)).1, fun h => (key (Or.inr h)).1⟩, fun {m m'} h h' => ?_⟩
  have hyl : y.layer = w.top + 1 := hy.elim fun _ h => (Ctx.wit_iff.mp h).1
  have ho : v.Opened (y.move (dropMap w.top d)) := by
    have h₀ : ((w.ctx n).push.openW y).layers.isOpened y.layer y = true := by
      rw [hyl]
      exact (w.ctx n).push.isOpened_openW_self y
    have h₁ := h.layers.isOpened h₀
    rw [hyl, dropMap_succ, ← hv.top] at h₁
    exact ⟨m, h₁⟩
  obtain ⟨ho', hE⟩ := key' (Or.inl ho)
  rw [WFF.eqH_move] at hE
  obtain ⟨K, hK⟩ := ho'.le (Γ := (v.ctx M).openW (y.move (dropMap w.top d))) rfl
    (ho.top_in rfl (v.ctx_in M))
  have hE' := hE.mono hK (v.ctx_in K)
  rw [WFF.eqH_mono, Term.mono_move, Term.mono_move, Term.move_mono, Term.move_mono, Term.move_mono,
    Term.move_mono] at hE'
  exact (v.val_move' A h _ (fun _ _ => rfl) a).trans
    (((val_eq_iff A).mpr hE').trans (v.val_move' A _ h' (fun _ _ => rfl) b))

/-- ⭐**Where a possible object is present**: at the accessible worlds that open its witness, moved
    there. -/
def posExt {A : VarType} (q : w.Obj (.VTypeDia A)) (v : World σ) : Prop :=
  ∃ d, ModalSys.arr d = true ∧ Desc d w v ∧ ∃ (n : ℕ) (t : Term σ (w.ctx n) (.VTypeDia A)),
    q = w.ob t ∧ v.Opened (t.diaIdx.move (dropMap w.top d))

theorem posExt_acc {A : VarType} {q : w.Obj (.VTypeDia A)} (h : posExt q v) : w.Acc v :=
  h.imp fun _ h => ⟨h.1, h.2.1⟩

theorem posExt_ob {d : ℕ} (hd : ModalSys.arr d = true) (hv : Desc d w v) {A : VarType} {n : ℕ}
    (t : Term σ (w.ctx n) (.VTypeDia A)) :
    posExt (w.ob t) v ↔ v.Opened (t.diaIdx.move (dropMap w.top d)) := by
  refine ⟨fun ⟨d', _, hv', _, _, e, ho⟩ => ?_, fun ho => ⟨d, hd, hv, n, t, rfl, ho⟩⟩
  obtain rfl : d = d' := Nat.add_left_cancel (hv.top.symm.trans hv'.top)
  exact (posVal_eq hd hv e).1.mpr ho

/-- Possible objects on the same witness are present together. -/
theorem posExt_congr {A B : VarType} {n : ℕ} {t : Term σ (w.ctx n) (.VTypeDia A)}
    {s : Term σ (w.ctx n) (.VTypeDia B)} (e : t.diaIdx = s.diaIdx) :
    posExt (w.ob t) v ↔ posExt (w.ob s) v := by
  constructor <;> intro h <;> obtain ⟨d, hd, hv⟩ := id (posExt_acc h)
  · exact (posExt_ob hd hv s).mpr (e ▸ (posExt_ob hd hv t).mp h)
  · exact (posExt_ob hd hv t).mpr (e ▸ (posExt_ob hd hv s).mp h)

theorem exists_posVal {A : VarType} (q : w.Obj (.VTypeDia A)) (hp : posExt q v) :
    ∃ x : (cframe σ).Dom A v, ∀ (d : ℕ), ModalSys.arr d = true → Desc d w v →
      ∀ (n : ℕ) (t : Term σ (w.ctx n) (.VTypeDia A)), q = w.ob t →
      ∀ (m : ℕ) (h : ((w.ctx n).push.openW t.diaIdx).Moves (dropMap w.top d) (v.ctx m)),
        x = v.val A (Term.move h t.diaBody) := by
  obtain ⟨d, hd, hv, n, t, rfl, ho⟩ := hp
  obtain ⟨m, h⟩ := hv.open_moves hd (n := n) ho
  refine ⟨v.val A (Term.move h t.diaBody), fun d' _ hv' n' s e m' h' => ?_⟩
  obtain rfl : d = d' := Nat.add_left_cancel (hv.top.symm.trans hv'.top)
  exact (posVal_eq hd hv e).2 h h'

/-- ⭐**A possible object's content where it is present**: its body, moved there. -/
noncomputable def posVal {A : VarType} (q : w.Obj (.VTypeDia A)) (hp : posExt q v) :
    (cframe σ).Dom A v := (exists_posVal q hp).choose

theorem posVal_ob {d : ℕ} (hd : ModalSys.arr d = true) (hv : Desc d w v) {A : VarType} {n : ℕ}
    (t : Term σ (w.ctx n) (.VTypeDia A)) (hp : posExt (w.ob t) v) {m : ℕ}
    (h : ((w.ctx n).push.openW t.diaIdx).Moves (dropMap w.top d) (v.ctx m)) :
    posVal (w.ob t) hp = v.val A (Term.move h t.diaBody) :=
  (exists_posVal (w.ob t) hp).choose_spec d hd hv n t rfl m h

theorem posExt_child (hv : w.Child v) {A : VarType} {n : ℕ} (t : Term σ (w.ctx n) (.VTypeDia A)) :
    posExt (w.ob t) v ↔ v.Opened t.diaIdx := by
  rw [posExt_ob ModalSys.arr_one hv.desc, dropMap_one_eq, VarSymb.move_self]

theorem posVal_child (hv : w.Child v) {A : VarType} {n : ℕ} (t : Term σ (w.ctx n) (.VTypeDia A))
    (hp : posExt (w.ob t) v) {m : ℕ} (h : ((w.ctx n).push.openW t.diaIdx).Le (v.ctx m)) :
    posVal (w.ob t) hp = v.val A (Term.mono h t.diaBody) :=
  (posVal_ob ModalSys.arr_one hv.desc t hp (.of_le_drop h _)).trans
    (congrArg _ (Term.move_id _ h (fun l _ => dropMap_one _ l) _))

/-- ⭐**A possible object is its extent and its contents.** -/
theorem pos_ext {A : VarType} {p q : w.Obj (.VTypeDia A)}
    (he : ∀ v, posExt p v ↔ posExt q v)
    (h : ∀ v (hp : posExt p v) (hq : posExt q v), posVal p hp = posVal q hq) : p = q := by
  obtain ⟨n₁, t₁, rfl⟩ := exists_ob p
  obtain ⟨n₂, t₂, rfl⟩ := exists_ob q
  rw [← ob_mono (Nat.le_max_left n₁ n₂) t₁, ← ob_mono (Nat.le_max_right n₁ n₂) t₂] at h he ⊢
  generalize Term.mono (w.ctx_le (Nat.le_max_left n₁ n₂)) t₁ = t at h he ⊢
  generalize Term.mono (w.ctx_le (Nat.le_max_right n₁ n₂)) t₂ = s at h he ⊢
  rw [ob_eq_iff]
  refine dia_iff.mpr fun v hv ho => ?_
  have hiff : v.Opened t.diaIdx ↔ v.Opened s.diaIdx := by
    rw [← posExt_child hv, ← posExt_child hv]
    exact he v
  have ht : v.Opened t.diaIdx := ho.elim id hiff.mpr
  have hs := hiff.mp ht
  refine ⟨ht, hs, ?_⟩
  have hf : (w.ctx (max n₁ n₂)).push.focus = v.top := hv.top.symm
  have hin := hv.push_in (Γ := w.ctx (max n₁ n₂)) rfl (w.ctx_in _)
  obtain ⟨M, hM⟩ := hs.le (Γ := (w.ctx (max n₁ n₂)).push.openW t.diaIdx) hf (ht.top_in hf hin)
  refine Holds.of_mono hM ?_
  rw [WFF.eqH_mono]
  refine (val_eq_iff A).mp ?_
  rw [Term.mono_mono, Term.mono_mono]
  have := h v ((posExt_child hv t).mpr ht) ((posExt_child hv s).mpr hs)
  rwa [posVal_child hv t _ ((((w.ctx _).push.openW _).le_openW _).trans hM),
    posVal_child hv s _ (((w.ctx _).push.le_openW_swap _ _).trans hM)] at this

/-! ## The combinators -/

theorem exists_ob₂ {A B : VarType} (p : w.Obj A) (q : w.Obj B) : ∃ (n : ℕ)
    (t : Term σ (w.ctx n) A) (s : Term σ (w.ctx n) B), p = w.ob t ∧ q = w.ob s := by
  obtain ⟨n₁, t, rfl⟩ := exists_ob p
  obtain ⟨n₂, s, rfl⟩ := exists_ob q
  exact ⟨max n₁ n₂, Term.mono (w.ctx_le (Nat.le_max_left _ _)) t,
    Term.mono (w.ctx_le (Nat.le_max_right _ _)) s, (ob_mono (Nat.le_max_left n₁ n₂) t).symm,
    (ob_mono (Nat.le_max_right n₁ n₂) s).symm⟩

/-- A combinator on an object, by a term for it. -/
noncomputable def mapOb {A B : VarType} (G : Comb σ A B) (q : w.Obj A) : w.Obj B :=
  w.ob (G.tm (exists_ob q).choose_spec.choose)

theorem mapOb_spec {A B : VarType} (G : Comb σ A B) (q : w.Obj A) :
    ∃ (n : ℕ) (t : Term σ (w.ctx n) A), q = w.ob t ∧ mapOb G q = w.ob (G.tm t) :=
  ⟨_, _, (exists_ob q).choose_spec.choose_spec, rfl⟩

/-- A combinator on two objects. -/
noncomputable def mapOb₂ {A B C : VarType} (G : Comb σ (.VTypeProd A B) C) (p : w.Obj A)
    (q : w.Obj B) : w.Obj C :=
  w.ob (G.tm (.pair (exists_ob₂ p q).choose_spec.choose
    (exists_ob₂ p q).choose_spec.choose_spec.choose))

theorem mapOb₂_spec {A B C : VarType} (G : Comb σ (.VTypeProd A B) C) (p : w.Obj A)
    (q : w.Obj B) : ∃ (n : ℕ) (t : Term σ (w.ctx n) A) (s : Term σ (w.ctx n) B),
      p = w.ob t ∧ q = w.ob s ∧ mapOb₂ G p q = w.ob (G.tm (.pair t s)) := by
  have h := (exists_ob₂ p q).choose_spec.choose_spec.choose_spec
  exact ⟨_, _, _, h.1, h.2, rfl⟩

end World

/-- The canonical operations. -/
noncomputable def cops (σ : Signature) [Countable σ.FuncSyms] [Countable σ.RelSyms] :
    (cframe σ).Ops where
  necMap G q := World.mapOb (.boxMap G) q
  necPair {A B _} p q := World.mapOb₂ (.boxPair A B) p q
  necUnit {w} := World.ob w (n := 0) (.boxtm .unit)
  posMap G q := World.mapOb (.diaMap G) q
  posStrength {A B _} p q := World.mapOb₂ (.strength A B) p q
  necHere hT {_ w} q := World.necVal q ((cframe σ).refl hT w)
  posHere hT {A _} q := World.mapOb (.diaHere hT A) q
  necDup h4 {A _} q := World.mapOb (.boxDup h4 A) q
  posDup h4 {A _} q := World.mapOb (.diaDup h4 A) q

namespace World

variable {w v : World σ}

/-- The values of a map applied inside, given the map is a homomorphism. -/
theorem necVal_map {A B : VarType} (g : Comb σ A B)
    (hg : ∀ (v : World σ) {n : ℕ} (t : Term σ (v.ctx n) A),
      Comb.eval (cframe σ) (cops σ) g v (v.val A t) = v.val B (g.tm t))
    (q : w.Obj (.VTypeBox A)) (ha : w.Acc v) :
    necVal (mapOb (.boxMap g) q) ha = Comb.eval (cframe σ) (cops σ) g v (necVal q ha) := by
  obtain ⟨d, hd, hv⟩ := id ha
  obtain ⟨n, t, rfl, e⟩ := mapOb_spec (.boxMap g) q
  obtain ⟨m, hm⟩ := hv.push_moves hd (Γ := w.ctx n) rfl (w.ctx_in _)
  rw [e, necVal_ob hd hv ha _ hm, necVal_ob hd hv ha t hm, hg, ← g.tm_move]
  rfl

theorem posExt_map {A B : VarType} (g : Comb σ A B) (q : w.Obj (.VTypeDia A)) :
    posExt (mapOb (.diaMap g) q) v ↔ posExt q v := by
  obtain ⟨n, t, rfl, e⟩ := mapOb_spec (.diaMap g) q
  rw [e]
  exact posExt_congr rfl

/-- A possible object known by a term. -/
theorem posVal_of_eq {A : VarType} {p : w.Obj (.VTypeDia A)} (hp : posExt p v) {d : ℕ}
    (hd : ModalSys.arr d = true) (hv : Desc d w v) {n : ℕ} {t : Term σ (w.ctx n) (.VTypeDia A)}
    (e : p = w.ob t) {m : ℕ}
    (h : ((w.ctx n).push.openW t.diaIdx).Moves (dropMap w.top d) (v.ctx m)) :
    posVal p hp = v.val A (Term.move h t.diaBody) := by
  subst e
  exact posVal_ob hd hv t hp h

theorem posVal_map {A B : VarType} (g : Comb σ A B)
    (hg : ∀ (v : World σ) {n : ℕ} (t : Term σ (v.ctx n) A),
      Comb.eval (cframe σ) (cops σ) g v (v.val A t) = v.val B (g.tm t))
    (q : w.Obj (.VTypeDia A)) (hp : posExt (mapOb (.diaMap g) q) v) (hq : posExt q v) :
    posVal (mapOb (.diaMap g) q) hp = Comb.eval (cframe σ) (cops σ) g v (posVal q hq) := by
  obtain ⟨n, t, rfl, e⟩ := mapOb_spec (.diaMap g) q
  obtain ⟨d, hd, hv⟩ := id (posExt_acc hq)
  obtain ⟨m, hm⟩ := hv.open_moves hd (n := n) ((posExt_ob hd hv t).mp hq)
  rw [posVal_of_eq hp hd hv e hm, posVal_ob hd hv t hq hm, hg, ← g.tm_move]
  rfl

theorem necVal_pair {A B : VarType} (p : w.Obj (.VTypeBox A)) (q : w.Obj (.VTypeBox B))
    (ha : w.Acc v) : necVal (mapOb₂ (.boxPair A B) p q) ha =
      ((necVal p ha, necVal q ha) : (cframe σ).Dom A v × (cframe σ).Dom B v) := by
  obtain ⟨d, hd, hv⟩ := id ha
  obtain ⟨n, t, s, rfl, rfl, e⟩ := mapOb₂_spec (.boxPair A B) p q
  obtain ⟨m, hm⟩ := hv.push_moves hd (Γ := w.ctx n) rfl (w.ctx_in _)
  rw [e, necVal_ob hd hv ha _ hm, necVal_ob hd hv ha t hm, necVal_ob hd hv ha s hm]
  rfl

theorem posExt_strength {A B : VarType} (p : w.Obj (.VTypeBox A)) (q : w.Obj (.VTypeDia B)) :
    posExt (mapOb₂ (.strength A B) p q) v ↔ posExt q v := by
  obtain ⟨n, t, s, rfl, rfl, e⟩ := mapOb₂_spec (.strength A B) p q
  rw [e]
  exact posExt_congr rfl

theorem posVal_strength {A B : VarType} (p : w.Obj (.VTypeBox A)) (q : w.Obj (.VTypeDia B))
    (hp : posExt (mapOb₂ (.strength A B) p q) v) (hq : posExt q v) (ha : w.Acc v) :
    posVal (mapOb₂ (.strength A B) p q) hp =
      ((necVal p ha, posVal q hq) : (cframe σ).Dom A v × (cframe σ).Dom B v) := by
  obtain ⟨n, t, s, rfl, rfl, e⟩ := mapOb₂_spec (.strength A B) p q
  obtain ⟨d, hd, hv⟩ := id ha
  obtain ⟨m, hm⟩ := hv.open_moves hd (n := n) ((posExt_ob hd hv s).mp hq)
  rw [posVal_of_eq hp hd hv e hm, posVal_ob hd hv s hq hm,
    necVal_ob hd hv ha t (hm.le_trans ((w.ctx n).push.le_openW _))]
  refine Prod.ext ?_ rfl
  exact congrArg (v.val A) (Term.move_mono _ _ _)

/-! ### T's and 4's -/

theorem diaHere_spec (hT : ModalSys.T = true) {A : VarType} {n : ℕ}
    (t : Term σ (w.ctx n) (.VTypeBox (.VTypeDia A))) (ha : w.Acc v) :
    (posExt (w.ob ((Comb.diaHere hT A).tm t)) v ↔
      posExt (w := v) (necVal (w.ob t) ha : (cframe σ).Dom (.VTypeDia A) v) v) ∧
    ∀ (hp : posExt (w.ob ((Comb.diaHere hT A).tm t)) v)
      (hq : posExt (w := v) (necVal (w.ob t) ha : (cframe σ).Dom (.VTypeDia A) v) v),
      posVal _ hp = posVal (w := v) _ hq := by
  obtain ⟨d, hd, hv⟩ := id ha
  obtain ⟨m, hm⟩ := hv.push_moves hd (Γ := w.ctx n) rfl (w.ctx_in _)
  have h0 := ModalSys.arr_zero hT
  have hr : Desc 0 v v := .refl v
  rcases t with _ | _ | _ | _ | ⟨b⟩ | _
  rcases b with _ | _ | _ | _ | _ | ⟨y, hy, b⟩
  have hyl : y.layer = w.top + 1 + 1 := hy.elim fun _ h => (Ctx.wit_iff.mp h).1
  let t' : Term σ (w.ctx n) (.VTypeDia A) :=
    (Comb.diaHere hT A).tm (Term.boxtm (Term.diatm y hy b))
  let s : Term σ (v.ctx m) (.VTypeDia A) := Term.move hm (Term.diatm y hy b)
  have en : necVal (w.ob (Term.boxtm (Term.diatm y hy b))) ha = v.ob s :=
    necVal_ob hd hv ha (Term.boxtm (Term.diatm y hy b)) hm
  have em : ∀ l, l ≤ w.top + 1 + 1 → dropMap w.top d (dropMap (w.top + 1) 0 l) =
      dropMap v.top 0 (upMap (dropMap w.top d) (w.top + 1) l) := fun l hl => by
    have := dropMap_zero_comm (ArrMap.drop w.top hd) (w.top + 1) l hl
    rwa [dropMap_succ, ← hv.top] at this
  have hi : t'.diaIdx.move (dropMap w.top d) = s.diaIdx.move (dropMap v.top 0) :=
    VarSymb.move_comm (ArrMap.drop _ h0) ((ArrMap.drop w.top hd).up _) y fun l hl => em l (hyl ▸ hl)
  have hiff : posExt (w.ob t') v ↔ posExt (v.ob s) v := by
    rw [posExt_ob hd hv t', posExt_ob h0 hr s, hi]
  refine ⟨hiff.trans (by rw [en]), fun hp hq => ?_⟩
  obtain ⟨k, hk⟩ := hr.open_moves h0 (n := m) ((posExt_ob h0 hr s).mp (hiff.mp hp))
  obtain ⟨k', hk'⟩ := hv.open_moves hd (n := n) ((posExt_ob hd hv t').mp hp)
  rw [posVal_of_eq hq h0 hr en hk]
  refine (posVal_ob hd hv t' hp hk').trans ?_
  have e₁ := Term.move_move ((Ctx.push_moves_here hT (w.ctx n).push).openW y) hk'
    (((Ctx.push_moves_here hT (w.ctx n).push).openW y).comp hk') (fun _ _ => rfl) b
  have e₂ := Term.move_move (hm.push.openW y) hk ((hm.push.openW y).comp hk) (fun _ _ => rfl) b
  exact (congrArg (v.val A) e₁).trans
    ((v.val_move' A _ _ em b).trans (congrArg (v.val A) e₂).symm)

theorem boxDup_spec (h4 : ModalSys.Four = true) {A : VarType} {n : ℕ}
    (t : Term σ (w.ctx n) (.VTypeBox A)) {u : World σ} (ha : w.Acc v) (hb : v.Acc u)
    (hc : w.Acc u) : necVal (w := v) (necVal (w.ob ((Comb.boxDup h4 A).tm t)) ha :
      (cframe σ).Dom (.VTypeBox A) v) hb = necVal (w.ob t) hc := by
  obtain ⟨d, hd, hv⟩ := id ha
  obtain ⟨e, he, hu⟩ := id hb
  have hde := ModalSys.arr_add h4 hd he
  obtain ⟨m, hm⟩ := hv.push_moves hd (Γ := w.ctx n) rfl (w.ctx_in _)
  obtain ⟨k, hk⟩ := hu.push_moves he (Γ := v.ctx m) rfl (v.ctx_in _)
  obtain ⟨k', hk'⟩ := (hv.trans hu).push_moves hde (Γ := w.ctx n) rfl (w.ctx_in _)
  rcases t with _ | _ | _ | _ | ⟨b⟩ | _
  let s : Term σ (v.ctx m) (.VTypeBox A) :=
    Term.move hm (.boxtm (Term.move ((w.ctx n).push_moves_two h4) b))
  have en : necVal (w.ob ((Comb.boxDup h4 A).tm (Term.boxtm b))) ha = v.ob s :=
    necVal_ob hd hv ha ((Comb.boxDup h4 A).tm (Term.boxtm b)) hm
  have m₁ := ((w.ctx n).push_moves_two h4).comp hm.push
  have e₁ := Term.move_move ((w.ctx n).push_moves_two h4) hm.push m₁ (fun _ _ => rfl) b
  have e₂ := Term.move_move m₁ hk (m₁.comp hk) (fun _ _ => rfl) b
  refine (congrArg (fun q : v.Obj (.VTypeBox A) => necVal q hb) en).trans
    ((necVal_ob he hu hb s hk).trans ?_)
  refine (congrArg (u.val A) ((congrArg (Term.move hk) e₁).trans e₂)).trans ?_
  refine Eq.trans ?_ (necVal_ob hde (hv.trans hu) hc (Term.boxtm b) hk').symm
  refine u.val_move' A _ _ (fun l hl => ?_) b
  have := dropMap_dropMap w.top d e l hl
  rwa [← hv.top] at this

theorem diaDup_spec (h4 : ModalSys.Four = true) {A : VarType} {n : ℕ}
    (t : Term σ (w.ctx n) (.VTypeDia A)) {u : World σ} (ha : w.Acc v) :
    (posExt (w := v) (necVal (w.ob ((Comb.diaDup h4 A).tm t)) ha :
        (cframe σ).Dom (.VTypeDia A) v) u ↔ v.Acc u ∧ posExt (w.ob t) u) ∧
    ∀ (hp : posExt (w := v) (necVal (w.ob ((Comb.diaDup h4 A).tm t)) ha :
        (cframe σ).Dom (.VTypeDia A) v) u) (hq : posExt (w.ob t) u),
      posVal (w := v) _ hp = posVal _ hq := by
  obtain ⟨d, hd, hv⟩ := id ha
  obtain ⟨m, hm⟩ := hv.push_moves hd (Γ := w.ctx n) rfl (w.ctx_in _)
  rcases t with _ | _ | _ | _ | _ | ⟨y, hy, b⟩
  have hyl : y.layer = w.top + 1 := hy.elim fun _ h => (Ctx.wit_iff.mp h).1
  have m₂ := (w.ctx n).push_moves_two h4
  let s : Term σ (v.ctx m) (.VTypeDia A) :=
    Term.move hm ((Comb.diaDup h4 A).tm (Term.diatm y hy b)).boxBody
  have en : necVal (w.ob ((Comb.diaDup h4 A).tm (Term.diatm y hy b))) ha = v.ob s :=
    necVal_ob hd hv ha ((Comb.diaDup h4 A).tm (Term.diatm y hy b)) hm
  have em : ∀ (e l : ℕ), l ≤ w.top + 1 → dropMap v.top e
      (upMap (dropMap w.top d) (w.top + 1) (dropMap w.top 2 l)) = dropMap w.top (d + e) l :=
    fun e l hl => by
      have := dropMap_dropMap w.top d e l hl
      rwa [← hv.top] at this
  have key : ∀ e : ℕ, s.diaIdx.move (dropMap v.top e) = y.move (dropMap w.top (d + e)) :=
    fun e => ((congrArg (VarSymb.move (dropMap v.top e)) (y.move_move m₂.arr)).trans
      (y.move_move (m₂.arr.comp hm.push.arr))).trans (y.move_congr fun l hl => em e l (hyl ▸ hl))
  have hiff : ∀ {e : ℕ} (he : ModalSys.arr e = true) (hu : Desc e v u),
      posExt (v.ob s) u ↔ posExt (w.ob (Term.diatm y hy b)) u := fun {e} he hu => by
    rw [posExt_ob he hu s, posExt_ob (ModalSys.arr_add h4 hd he) (hv.trans hu), key e]
    exact Iff.rfl
  refine ⟨?_, fun hp hq => ?_⟩
  · rw [en]
    exact ⟨fun h => ⟨posExt_acc h, (posExt_acc h).elim fun e he => (hiff he.1 he.2).mp h⟩,
      fun ⟨⟨e, he, hu⟩, h⟩ => (hiff he hu).mpr h⟩
  · have hp' : posExt (v.ob s) u := en ▸ hp
    obtain ⟨e, he, hu⟩ := id (posExt_acc hp')
    have hde := ModalSys.arr_add h4 hd he
    obtain ⟨k, hk⟩ := hu.open_moves he (n := m) ((posExt_ob he hu s).mp hp')
    obtain ⟨k', hk'⟩ := (hv.trans hu).open_moves hde (n := n)
      ((posExt_ob hde (hv.trans hu) (Term.diatm y hy b)).mp hq)
    have m₃ := (m₂.openW y).comp (hm.push.openW (y.move (dropMap w.top 2)))
    have e₁ := Term.move_move (m₂.openW y) (hm.push.openW (y.move (dropMap w.top 2))) m₃
      (fun _ _ => rfl) b
    have e₂ := Term.move_move m₃ hk (m₃.comp hk) (fun _ _ => rfl) b
    refine (posVal_of_eq hp he hu en hk).trans
      ((congrArg (u.val A) ((congrArg (Term.move hk) e₁).trans e₂)).trans ?_)
    refine Eq.trans ?_ (posVal_ob hde (hv.trans hu) (Term.diatm y hy b) hq hk').symm
    exact u.val_move' A _ _ (em e) b

/-- ⭐**The combinators act on objects as on terms.** -/
theorem eval_val : ∀ {A B : VarType} (G : Comb σ A B) (w : World σ) {n : ℕ}
    (t : Term σ (w.ctx n) A), Comb.eval (cframe σ) (cops σ) G w (w.val A t) = w.val B (G.tm t)
  | _, _, .id _, _, _, _ => rfl
  | _, _, .comp g h, w, _, t => by
      simp only [Comb.eval, Comb.tm]
      rw [eval_val h, eval_val g]
  | _, _, .fst, _, _, _ => rfl
  | _, _, .snd, _, _, _ => rfl
  | _, _, .pair g h, w, _, t => by
      simp only [Comb.eval, Comb.tm]
      rw [eval_val g, eval_val h]
      rfl
  | _, _, .unit _, _, _, _ => rfl
  | _, _, .func f gs, w, _, t => by
      simp only [Comb.eval, Comb.tm]
      refine Eq.trans (congrArg (w.funcObj f) (funext fun i => eval_val (gs i) w t)) ?_
      exact funcObj_ob f _
  | _, _, .boxMap g, w, n, t => by
      refine nec_ext fun v ha => ?_
      obtain ⟨d, hd, hv⟩ := id ha
      obtain ⟨m, hm⟩ := hv.push_moves hd (Γ := w.ctx n) rfl (w.ctx_in _)
      refine (necVal_map g (eval_val g) (w.ob t) ha).trans ?_
      refine Eq.trans ?_ (necVal_ob hd hv ha ((Comb.boxMap g).tm t) hm).symm
      rw [necVal_ob hd hv ha t hm, eval_val g, ← g.tm_move]
      rfl
  | _, _, .boxPair A B, w, n, t => by
      refine nec_ext fun v ha => ?_
      obtain ⟨d, hd, hv⟩ := id ha
      obtain ⟨m, hm⟩ := hv.push_moves hd (Γ := w.ctx n) rfl (w.ctx_in _)
      refine (necVal_pair (w.ob t.fstT) (w.ob t.sndT) ha).trans ?_
      refine Eq.trans ?_ (necVal_ob hd hv ha ((Comb.boxPair A B).tm t) hm).symm
      rw [necVal_ob hd hv ha _ hm, necVal_ob hd hv ha _ hm]
      rfl
  | _, _, .boxUnit, w, _, _ => nec_ext fun _ _ => rfl
  | _, _, .diaMap g, w, n, t => by
      have he : ∀ v, posExt (w.ob ((Comb.diaMap g).tm t)) v ↔ posExt (w.ob t) v :=
        fun v => posExt_congr rfl
      refine pos_ext (fun v => (posExt_map g (w.ob t)).trans (he v).symm) fun v hp hq => ?_
      have hq' := (he v).mp hq
      obtain ⟨d, hd, hv⟩ := id (posExt_acc hq')
      obtain ⟨m, hm⟩ := hv.open_moves hd (n := n) ((posExt_ob hd hv t).mp hq')
      refine (posVal_map g (eval_val g) (w.ob t) hp hq').trans ?_
      refine Eq.trans ?_ (posVal_ob hd hv ((Comb.diaMap g).tm t) hq hm).symm
      rw [posVal_ob hd hv t hq' hm, eval_val g, ← g.tm_move]
      rfl
  | _, _, .strength A B, w, n, t => by
      have he : ∀ v, posExt (w.ob ((Comb.strength A B).tm t)) v ↔ posExt (w.ob t.sndT) v :=
        fun v => posExt_congr rfl
      refine pos_ext (fun v => (posExt_strength (w.ob t.fstT) (w.ob t.sndT)).trans (he v).symm)
        fun v hp hq => ?_
      have hq' := (he v).mp hq
      have ha := posExt_acc hq'
      obtain ⟨d, hd, hv⟩ := id ha
      obtain ⟨m, hm⟩ := hv.open_moves hd (n := n) ((posExt_ob hd hv t.sndT).mp hq')
      refine (posVal_strength (w.ob t.fstT) (w.ob t.sndT) hp hq' ha).trans ?_
      refine Eq.trans ?_ (posVal_ob hd hv ((Comb.strength A B).tm t) hq hm).symm
      rw [posVal_ob hd hv t.sndT hq' hm,
        necVal_ob hd hv ha t.fstT (hm.le_trans ((w.ctx n).push.le_openW _))]
      refine Prod.ext ?_ rfl
      exact congrArg (v.val A) (Term.move_mono _ _ _).symm
  | _, _, .here hT A, w, n, t =>
      necVal_ob (ModalSys.arr_zero hT) (.refl w) ((cframe σ).refl hT w) t
        ((w.ctx n).push_moves_here hT)
  | _, _, .diaHere hT A, w, n, t => by
      obtain ⟨n', t', e', e⟩ := mapOb_spec (.diaHere hT A) (w.ob t)
      have key : w.ob ((Comb.diaHere hT A).tm t') = w.ob ((Comb.diaHere hT A).tm t) := ?_
      · exact e.trans key
      refine pos_ext (fun v => ?_) fun v hp hq => ?_
      · constructor <;> intro h <;> have ha := posExt_acc h
        · exact (diaHere_spec hT t ha).1.mpr (by rw [e']; exact (diaHere_spec hT t' ha).1.mp h)
        · exact (diaHere_spec hT t' ha).1.mpr (by rw [← e']; exact (diaHere_spec hT t ha).1.mp h)
      · have ha := posExt_acc hq
        have k := (diaHere_spec hT t ha).1.mp hq
        have k' := (diaHere_spec hT t' ha).1.mp hp
        rw [(diaHere_spec hT t ha).2 hq k, (diaHere_spec hT t' ha).2 hp k']
        simp only [e']
  | _, _, .boxDup h4 A, w, n, t => by
      obtain ⟨n', t', e', e⟩ := mapOb_spec (.boxDup h4 A) (w.ob t)
      have key : w.ob ((Comb.boxDup h4 A).tm t') = w.ob ((Comb.boxDup h4 A).tm t) := ?_
      · exact e.trans key
      refine nec_ext fun v ha => nec_ext (w := v) fun u hb => ?_
      have hc : w.Acc u := (cframe σ).trans h4 ha hb
      rw [boxDup_spec h4 t' ha hb hc, boxDup_spec h4 t ha hb hc, e']
  | _, _, .diaDup h4 A, w, n, t => by
      obtain ⟨n', t', e', e⟩ := mapOb_spec (.diaDup h4 A) (w.ob t)
      have key : w.ob ((Comb.diaDup h4 A).tm t') = w.ob ((Comb.diaDup h4 A).tm t) := ?_
      · exact e.trans key
      refine nec_ext fun v ha => pos_ext (w := v) (fun u => ?_) fun u hp hq => ?_
      · rw [(diaDup_spec h4 t' ha).1, (diaDup_spec h4 t ha).1, e']
      · have k := ((diaDup_spec h4 t ha).1.mp hq).2
        have k' := ((diaDup_spec h4 t' ha).1.mp hp).2
        rw [(diaDup_spec h4 t ha).2 hq k, (diaDup_spec h4 t' ha).2 hp k']
        simp only [e']

/-- The relation symbols on objects: they hold of terms for them. -/
def relObj (w : World σ) (r : σ.RelSyms) (d : Fin (σ.relArity r) → w.Obj .Var) : Prop :=
  ∃ (n : ℕ) (ts : Fin (σ.relArity r) → Term σ (w.ctx n) .Var), d = (fun i => w.ob (ts i)) ∧
    w.Th (Γ := w.ctx n) (.atom ((Spine.ofFn ts).fillR (.R ⟨r, rfl⟩)))

theorem relObj_ob (r : σ.RelSyms) {n : ℕ} (ts : Fin (σ.relArity r) → Term σ (w.ctx n) .Var) :
    w.relObj r (fun i => w.ob (ts i)) ↔
      w.Th (Γ := w.ctx n) (.atom ((Spine.ofFn ts).fillR (.R ⟨r, rfl⟩))) := by
  refine ⟨fun ⟨m, ss, e, h⟩ => ?_, fun h => ⟨n, ts, rfl, h⟩⟩
  have l := w.ctx_le (Nat.le_max_left m n)
  have l' := w.ctx_le (Nat.le_max_right m n)
  refine Holds.of_mono l' ?_
  have h' := h.mono l (w.ctx_in _)
  simp only [WFF.mono, Spine.fillR_mono, Spine.ofFn_mono, Rel.mono] at h' ⊢
  refine Holds.rel_cong (w.ctx_wf _) (w.ctx_in _) _ _ (fun i => ?_) _ h'
  have := congrFun e i
  rw [← ob_mono (Nat.le_max_left m n) (ss i), ← ob_mono (Nat.le_max_right m n) (ts i)] at this
  exact ob_eq_iff.mp this.symm

end World

/-- ⭐**The canonical model.** -/
noncomputable def cmodel (σ : Signature) [Countable σ.FuncSyms] [Countable σ.RelSyms] :
    Model.{0} σ where
  frame := cframe σ
  relInterp r w d := World.relObj w r d
  necEval q _ hv := World.necVal q hv
  posExt q v := World.posExt q v
  posExt_R _ _ hp := World.posExt_acc hp
  posVal q _ hp := World.posVal q hp
  nec_inj h := World.nec_ext h
  pos_inj he h := World.pos_ext he h
  ops := cops σ
  necMap_eval G q _ hv := World.necVal_map G (World.eval_val G) q hv
  necPair_eval p q _ hv := World.necVal_pair p q hv
  posMap_ext G q _ := World.posExt_map G q
  posMap_val G q _ hp := World.posVal_map G (World.eval_val G) q hp _
  posStrength_ext p q _ := World.posExt_strength p q
  posStrength_val p q _ hp := World.posVal_strength p q hp _ _
  necHere_eval _ _ _ _ := rfl
  posHere_ext hT {A w} q v := by
    obtain ⟨n, t, rfl, e⟩ := World.mapOb_spec (.diaHere hT A) q
    change World.posExt (World.mapOb (.diaHere hT A) (w.ob t)) v ↔ _
    rw [e]
    exact ⟨fun h => ⟨World.posExt_acc h, (World.diaHere_spec hT t (World.posExt_acc h)).1.mp h⟩,
      fun ⟨ha, h⟩ => (World.diaHere_spec hT t ha).1.mpr h⟩
  posHere_val hT {A w} q v hp ha hq := by
    obtain ⟨n, t, rfl, e⟩ := World.mapOb_spec (.diaHere hT A) q
    have key : ∀ (p : w.Obj (.VTypeDia A)) (hp : World.posExt p v),
        p = w.ob ((Comb.diaHere hT A).tm t) → World.posVal p hp = World.posVal (w := v) _ hq := by
      rintro _ hp rfl
      exact (World.diaHere_spec hT t ha).2 hp hq
    exact key _ hp e
  necDup_eval h4 {A w} q v ha u hb := by
    obtain ⟨n, t, rfl, e⟩ := World.mapOb_spec (.boxDup h4 A) q
    change World.necVal (w := v) (World.necVal (World.mapOb (.boxDup h4 A) (w.ob t)) ha) hb = _
    rw [e]
    exact World.boxDup_spec h4 t ha hb _
  posDup_ext h4 {A w} q v ha u := by
    obtain ⟨n, t, rfl, e⟩ := World.mapOb_spec (.diaDup h4 A) q
    change World.posExt (w := v) (World.necVal (World.mapOb (.diaDup h4 A) (w.ob t)) ha) u ↔ _
    rw [e]
    exact (World.diaDup_spec h4 t ha).1
  posDup_val h4 {A w} q v ha u hp hq := by
    obtain ⟨n, t, rfl, e⟩ := World.mapOb_spec (.diaDup h4 A) q
    have key : ∀ (p : w.Obj (.VTypeBox (.VTypeDia A)))
        (hp : World.posExt (w := v) (World.necVal p ha : (cframe σ).Dom (.VTypeDia A) v) u),
        p = w.ob ((Comb.diaDup h4 A).tm t) → World.posVal (w := v) _ hp = World.posVal _ hq := by
      rintro _ hp rfl
      exact (World.diaDup_spec h4 t ha).2 hp hq
    exact key _ hp e

end V13
