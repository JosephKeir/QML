import QML.QML_v13_CanonObj

/-!
# QML v13 — the canonical model

A child names its parent's objects, so what a necessary object delivers there is its term's body,
read in the child's language (`World.necVal`), and a possible object is present where its witness
is opened, with its body for content (`World.posVal`).  Both are injective because `≡` at `□` and at
`◇` is a `□` formula, and `□` is truth at every child.  The combinators act on terms (`Comb.tm`),
homomorphically (`World.eval_val`).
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
  | _, _, .diaMap g, _, t => .diatm t.diaIdx t.diaIdx_ty (g.tm t.diaBody)
  | _, _, .strength _ _, Γ, t => .diatm t.sndT.diaIdx t.sndT.diaIdx_ty
      (.pair (Term.mono (Γ.push.le_openW _) t.fstT.boxBody) t.sndT.diaBody)

theorem Term.boxBody_mono {Γ Γ' : Ctx} {A : VarType} (h : Γ.Le Γ') (t : Term σ Γ (.VTypeBox A)) :
    (Term.mono h t).boxBody = Term.mono h.push t.boxBody := by
  cases t
  rfl

/-- Weakening commutes with the combinators. -/
theorem Comb.tm_mono [ModalSys.KEdges] : ∀ {A B : VarType} (G : Comb σ A B) {Γ Γ' : Ctx}
    (h : Γ.Le Γ') (t : Term σ Γ A), Term.mono h (G.tm t) = G.tm (Term.mono h t)
  | _, _, .id _, _, _, _, _ => rfl
  | _, _, .comp g k, _, _, h, t => by simp only [Comb.tm]; rw [g.tm_mono, k.tm_mono]
  | _, _, .fst, _, _, h, t => (Term.fstT_mono h t).symm
  | _, _, .snd, _, _, h, t => (Term.sndT_mono h t).symm
  | _, _, .pair g k, _, _, h, t => by simp only [Comb.tm, Term.mono]; rw [g.tm_mono, k.tm_mono]
  | _, _, .unit _, _, _, _, _ => rfl
  | _, _, .func f gs, _, _, h, t => by
      simp only [Comb.tm]
      rw [Term.app_mono]
      exact congrArg _ (funext fun i => (gs i).tm_mono h t)
  | _, _, .boxMap g, _, _, h, t => by
      simp only [Comb.tm, Term.mono]
      rw [g.tm_mono, Term.boxBody_mono]
  | _, _, .boxPair _ _, _, _, h, t => by
      simp only [Comb.tm, Term.mono]
      rw [← Term.boxBody_mono, ← Term.boxBody_mono, Term.fstT_mono, Term.sndT_mono]
  | _, _, .boxUnit, _, _, _, _ => rfl
  | _, _, .diaMap g, _, _, h, .diatm x hx t => by
      simp only [Comb.tm, Term.mono, Term.diaIdx, Term.diaBody]
      rw [g.tm_mono]
  | _, _, .strength _ _, _, _, h, .pair (.boxtm a) (.diatm x hx b) => by
      simp only [Comb.tm, Term.mono, Term.fstT, Term.sndT, Term.boxBody, Term.diaIdx, Term.diaBody]
      rw [Term.mono_mono, Term.mono_mono]

variable [ModalSys.KEdges] [Countable σ.FuncSyms] [Countable σ.RelSyms]

namespace World

variable {w v : World σ}

/-! ## Necessary objects at a child -/

theorem Child.push_le (hv : w.Child v) {Γ : Ctx} (hf : Γ.focus = w.top)
    (hΓ : Γ.layers.In w.toChain) : ∃ m, Γ.push.Le (v.ctx m) := by
  obtain ⟨m, hm⟩ := hv.push_in hf hΓ
  exact ⟨m, by change Γ.focus + 1 = v.top; rw [hf, hv.top], hm⟩

/-- `≡` necessary objects deliver the same value. -/
theorem necVal_eq (hv : w.Child v) {A : VarType} {n n' : ℕ} {t : Term σ (w.ctx n) (.VTypeBox A)}
    {s : Term σ (w.ctx n') (.VTypeBox A)} (e : w.ob t = w.ob s) {m m' : ℕ}
    (h : (w.ctx n).push.Le (v.ctx m)) (h' : (w.ctx n').push.Le (v.ctx m')) :
    v.val A (Term.mono h t.boxBody) = v.val A (Term.mono h' s.boxBody) := by
  have l := w.ctx_le (Nat.le_max_left n n')
  have l' := w.ctx_le (Nat.le_max_right n n')
  rw [← ob_mono (Nat.le_max_left n n') t, ← ob_mono (Nat.le_max_right n n') s, ob_eq_iff] at e
  have hb : v.Th (WFF.eqH A (Term.mono l.push t.boxBody) (Term.mono l'.push s.boxBody)) := by
    rw [(Term.mono l t).box_eta, (Term.mono l' s).box_eta] at e
    rw [← Term.boxBody_mono l, ← Term.boxBody_mono l']
    exact hv.box (Γ := w.ctx (max n n')) rfl e
  obtain ⟨M, hM⟩ := hv.push_le (Γ := w.ctx (max n n')) rfl (w.ctx_in _)
  have hb' := hb.mono hM (v.ctx_in M)
  rw [WFF.eqH_mono, Term.mono_mono, Term.mono_mono] at hb'
  rw [v.val_mono' A h (l.push.trans hM), (val_eq_iff A).mpr hb',
    v.val_mono' A h' (l'.push.trans hM)]

theorem exists_necVal (hv : w.Child v) {A : VarType} (q : w.Obj (.VTypeBox A)) :
    ∃ x : (cframe σ).Dom A v, ∀ (n : ℕ) (t : Term σ (w.ctx n) (.VTypeBox A)), q = w.ob t →
      ∀ (m : ℕ) (h : (w.ctx n).push.Le (v.ctx m)), x = v.val A (Term.mono h t.boxBody) := by
  obtain ⟨n, t, rfl⟩ := exists_ob q
  obtain ⟨m, h⟩ := hv.push_le (Γ := w.ctx n) rfl (w.ctx_in _)
  exact ⟨_, fun n' s e m' h' => necVal_eq hv e h h'⟩

/-- ⭐**A necessary object's value at a child**: its body, in the child's language. -/
noncomputable def necVal {A : VarType} (q : w.Obj (.VTypeBox A)) (hv : w.Child v) :
    (cframe σ).Dom A v := (exists_necVal hv q).choose

theorem necVal_ob (hv : w.Child v) {A : VarType} {n : ℕ} (t : Term σ (w.ctx n) (.VTypeBox A))
    {m : ℕ} (h : (w.ctx n).push.Le (v.ctx m)) :
    necVal (w.ob t) hv = v.val A (Term.mono h t.boxBody) :=
  (exists_necVal hv (w.ob t)).choose_spec n t rfl m h

/-- ⭐**A necessary object is its values.** -/
theorem nec_ext {A : VarType} {p q : w.Obj (.VTypeBox A)}
    (h : ∀ v (hv : w.Child v), necVal p hv = necVal q hv) : p = q := by
  obtain ⟨n₁, t₁, rfl⟩ := exists_ob p
  obtain ⟨n₂, t₂, rfl⟩ := exists_ob q
  rw [← ob_mono (Nat.le_max_left n₁ n₂) t₁, ← ob_mono (Nat.le_max_right n₁ n₂) t₂] at h ⊢
  generalize Term.mono (w.ctx_le (Nat.le_max_left n₁ n₂)) t₁ = t at h ⊢
  generalize Term.mono (w.ctx_le (Nat.le_max_right n₁ n₂)) t₂ = s at h ⊢
  rw [ob_eq_iff, t.box_eta, s.box_eta]
  refine (box_iff (Γ := w.ctx _) rfl (w.ctx_in _)).mpr fun v hv => ?_
  obtain ⟨m, hm⟩ := hv.push_le (Γ := w.ctx (max n₁ n₂)) rfl (w.ctx_in _)
  have := h v hv
  rw [necVal_ob hv t hm, necVal_ob hv s hm, val_eq_iff, ← WFF.eqH_mono] at this
  exact this.of_mono hm

/-! ## Possible objects at a child -/

theorem Opened.le (h : v.Opened (y : VarSymb)) {Γ : Ctx} (hf : Γ.focus = v.top)
    (hΓ : Γ.layers.In v.toChain) : ∃ n, (Γ.openW y).Le (v.ctx n) := by
  obtain ⟨n, -, hn⟩ := h.openW_le hf hΓ
  exact ⟨n, hn⟩

/-- ⭐**`≡` at `◇`, at the children**: where either content is present, both are, and `≡`. -/
theorem dia_iff {A : VarType} {n : ℕ} {t s : Term σ (w.ctx n) (.VTypeDia A)} :
    w.Th (WFF.eqH (.VTypeDia A) t s) ↔ ∀ v, w.Child v →
      v.Opened (.step t.diaIdx .dia) ∨ v.Opened (.step s.diaIdx .dia) →
      v.Opened (.step t.diaIdx .dia) ∧ v.Opened (.step s.diaIdx .dia) ∧
        v.Th (WFF.eqH A
          (Term.mono ((w.ctx n).push.openW _ |>.le_openW (.step s.diaIdx .dia)) t.diaBody)
          (Term.mono ((w.ctx n).push.le_openW_swap (.step t.diaIdx .dia) _) s.diaBody)) := by
  rcases t with _ | _ | _ | _ | _ | ⟨x, hx, a⟩
  rcases s with _ | _ | _ | _ | _ | ⟨x', hx', b⟩
  refine (box_iff (Γ := w.ctx n) rfl (w.ctx_in n)).trans
    (forall_congr' fun v => forall_congr' fun hv => ?_)
  have hf : (w.ctx n).push.focus = v.top := hv.top.symm
  have hin := hv.push_in (Γ := w.ctx n) rfl (w.ctx_in n)
  have htop : ∀ {Γ : Ctx}, Γ.layers.In v.toChain → v.Th (Γ := Γ) .top := fun h => .thm h .top_intro
  refine (imp_iff hf hin).trans (imp_congr ((or_iff hf hin).trans (or_congr ?_ ?_))
    ((optx_iff hf hin).trans (and_congr_right fun ho => ?_)))
  · exact (optx_iff hf hin).trans ⟨fun h => h.1, fun h => ⟨h, htop (by
      obtain ⟨m, hm⟩ := h.le hf hin; exact ⟨m, hm.layers⟩)⟩⟩
  · exact (optx_iff hf hin).trans ⟨fun h => h.1, fun h => ⟨h, htop (by
      obtain ⟨m, hm⟩ := h.le hf hin; exact ⟨m, hm.layers⟩)⟩⟩
  · obtain ⟨m, hm⟩ := ho.le hf hin
    exact optx_iff (Γ := (w.ctx n).push.openW (.step x .dia)) hf ⟨m, hm.layers⟩

/-- The content of `t` where it is present, in the child's language. -/
theorem posVal_eq (hv : w.Child v) {A : VarType} {n n' : ℕ} {t : Term σ (w.ctx n) (.VTypeDia A)}
    {s : Term σ (w.ctx n') (.VTypeDia A)} (e : w.ob t = w.ob s) :
    (v.Opened (.step t.diaIdx .dia) ↔ v.Opened (.step s.diaIdx .dia)) ∧
      ∀ {m m' : ℕ} (h : ((w.ctx n).push.openW (.step t.diaIdx .dia)).Le (v.ctx m))
        (h' : ((w.ctx n').push.openW (.step s.diaIdx .dia)).Le (v.ctx m')),
        v.val A (Term.mono h t.diaBody) = v.val A (Term.mono h' s.diaBody) := by
  have l := w.ctx_le (Nat.le_max_left n n')
  have l' := w.ctx_le (Nat.le_max_right n n')
  rw [← ob_mono (Nat.le_max_left n n') t, ← ob_mono (Nat.le_max_right n n') s, ob_eq_iff] at e
  rcases t with _ | _ | _ | _ | _ | ⟨x, hx, a⟩
  rcases s with _ | _ | _ | _ | _ | ⟨x', hx', b⟩
  have key := dia_iff.mp e v hv
  simp only [Term.mono, Term.diaIdx, Term.diaBody] at key ⊢
  refine ⟨⟨fun h => (key (Or.inl h)).2.1, fun h => (key (Or.inr h)).1⟩, fun {m m'} h h' => ?_⟩
  have ho : v.Opened (.step x .dia) := by
    have h₀ := (w.ctx n).push.isOpened_openW_self (.step x .dia)
    have e₀ : ((w.ctx n).push.openW (.step x .dia)).focus = v.top := hv.top.symm
    rw [e₀] at h₀
    exact ⟨m, h.layers.isOpened h₀⟩
  obtain ⟨-, ho', hE⟩ := key (Or.inl ho)
  have hf : (w.ctx (max n n')).push.focus = v.top := hv.top.symm
  obtain ⟨m₁, h₁⟩ := ho.le hf (hv.push_in (Γ := w.ctx (max n n')) rfl (w.ctx_in _))
  obtain ⟨M, hM⟩ := ho'.le (Γ := (w.ctx (max n n')).push.openW (.step x .dia)) hf ⟨m₁, h₁.layers⟩
  have hE' := hE.mono hM (v.ctx_in M)
  rw [WFF.eqH_mono] at hE'
  have hE'' := (val_eq_iff A).mpr hE'
  simp only [Term.mono_mono] at hE''
  exact (v.val_mono' A _ _ a).trans (hE''.trans (v.val_mono' A _ _ b))

/-- ⭐**Where a possible object is present**: at the children that open its witness. -/
def posExt {A : VarType} (q : w.Obj (.VTypeDia A)) (v : World σ) : Prop :=
  w.Child v ∧ ∃ (n : ℕ) (t : Term σ (w.ctx n) (.VTypeDia A)), q = w.ob t ∧
    v.Opened (.step t.diaIdx .dia)

theorem posExt_ob {A : VarType} {n : ℕ} (t : Term σ (w.ctx n) (.VTypeDia A)) :
    posExt (w.ob t) v ↔ w.Child v ∧ v.Opened (.step t.diaIdx .dia) :=
  and_congr_right fun hv => ⟨fun ⟨_, _, e, ho⟩ => (posVal_eq hv e).1.mpr ho,
    fun ho => ⟨n, t, rfl, ho⟩⟩

theorem exists_posVal {A : VarType} (q : w.Obj (.VTypeDia A)) (hp : posExt q v) :
    ∃ x : (cframe σ).Dom A v, ∀ (n : ℕ) (t : Term σ (w.ctx n) (.VTypeDia A)), q = w.ob t →
      ∀ (m : ℕ) (h : ((w.ctx n).push.openW (.step t.diaIdx .dia)).Le (v.ctx m)),
        x = v.val A (Term.mono h t.diaBody) := by
  obtain ⟨hv, n, t, rfl, ho⟩ := hp
  obtain ⟨m, h⟩ := ho.le (Γ := (w.ctx n).push) hv.top.symm
    (hv.push_in (Γ := w.ctx n) rfl (w.ctx_in _))
  exact ⟨_, fun n' s e m' h' => (posVal_eq hv e).2 h h'⟩

/-- ⭐**A possible object's content at a child where it is present.** -/
noncomputable def posVal {A : VarType} (q : w.Obj (.VTypeDia A)) (hp : posExt q v) :
    (cframe σ).Dom A v := (exists_posVal q hp).choose

theorem posVal_ob {A : VarType} {n : ℕ} (t : Term σ (w.ctx n) (.VTypeDia A))
    (hp : posExt (w.ob t) v) {m : ℕ}
    (h : ((w.ctx n).push.openW (.step t.diaIdx .dia)).Le (v.ctx m)) :
    posVal (w.ob t) hp = v.val A (Term.mono h t.diaBody) :=
  (exists_posVal (w.ob t) hp).choose_spec n t rfl m h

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
  have hiff : v.Opened (.step t.diaIdx .dia) ↔ v.Opened (.step s.diaIdx .dia) := by
    have := he v
    rw [posExt_ob, posExt_ob] at this
    exact ⟨fun h => (this.mp ⟨hv, h⟩).2, fun h => (this.mpr ⟨hv, h⟩).2⟩
  have ht : v.Opened (.step t.diaIdx .dia) := ho.elim id hiff.mpr
  have hs := hiff.mp ht
  refine ⟨ht, hs, ?_⟩
  have hf : (w.ctx (max n₁ n₂)).push.focus = v.top := hv.top.symm
  obtain ⟨m₁, h₁⟩ := ht.le hf (hv.push_in (Γ := w.ctx (max n₁ n₂)) rfl (w.ctx_in _))
  obtain ⟨M, hM⟩ := hs.le (Γ := (w.ctx (max n₁ n₂)).push.openW (.step t.diaIdx .dia)) hf
    ⟨m₁, h₁.layers⟩
  refine Holds.of_mono hM ?_
  rw [WFF.eqH_mono]
  refine (val_eq_iff A).mp ?_
  rw [Term.mono_mono, Term.mono_mono]
  have := h v ((posExt_ob t).mpr ⟨hv, ht⟩) ((posExt_ob s).mpr ⟨hv, hs⟩)
  rwa [posVal_ob t _ ((((w.ctx _).push.openW _).le_openW _).trans hM),
    posVal_ob s _ (((w.ctx _).push.le_openW_swap _ _).trans hM)] at this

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

namespace World

variable {w v : World σ}

/-- The values of a map applied inside, given the map is a homomorphism. -/
theorem necVal_map {A B : VarType} (g : Comb σ A B)
    (hg : ∀ (v : World σ) {n : ℕ} (t : Term σ (v.ctx n) A),
      Comb.eval (cframe σ) (cops σ) g v (v.val A t) = v.val B (g.tm t))
    (q : w.Obj (.VTypeBox A)) (hv : w.Child v) :
    necVal (mapOb (.boxMap g) q) hv = Comb.eval (cframe σ) (cops σ) g v (necVal q hv) := by
  obtain ⟨n, t, rfl, e⟩ := mapOb_spec (.boxMap g) q
  obtain ⟨m, hm⟩ := hv.push_le (Γ := w.ctx n) rfl (w.ctx_in _)
  rw [e, necVal_ob hv _ hm, necVal_ob hv t hm, hg, ← g.tm_mono]
  rfl

theorem posExt_map {A B : VarType} (g : Comb σ A B) (q : w.Obj (.VTypeDia A)) :
    posExt (mapOb (.diaMap g) q) v ↔ posExt q v := by
  obtain ⟨n, t, rfl, e⟩ := mapOb_spec (.diaMap g) q
  rw [e, posExt_ob, posExt_ob]
  rfl

theorem posVal_map {A B : VarType} (g : Comb σ A B)
    (hg : ∀ (v : World σ) {n : ℕ} (t : Term σ (v.ctx n) A),
      Comb.eval (cframe σ) (cops σ) g v (v.val A t) = v.val B (g.tm t))
    (q : w.Obj (.VTypeDia A)) (hp : posExt (mapOb (.diaMap g) q) v) (hq : posExt q v) :
    posVal (mapOb (.diaMap g) q) hp = Comb.eval (cframe σ) (cops σ) g v (posVal q hq) := by
  obtain ⟨n, t, rfl, e⟩ := mapOb_spec (.diaMap g) q
  obtain ⟨hv, ho⟩ := (posExt_ob t).mp hq
  obtain ⟨m, hm⟩ := ho.le (Γ := (w.ctx n).push) hv.top.symm
    (hv.push_in (Γ := w.ctx n) rfl (w.ctx_in _))
  have key : ∀ (p : w.Obj (.VTypeDia B)) (hp : posExt p v), p = w.ob ((Comb.diaMap g).tm t) →
      posVal p hp = Comb.eval (cframe σ) (cops σ) g v (posVal (w.ob t) hq) := by
    rintro _ hp rfl
    rw [posVal_ob ((Comb.diaMap g).tm t) hp hm, posVal_ob t hq hm, hg, ← g.tm_mono]
    rfl
  exact key _ hp e

theorem necVal_pair {A B : VarType} (p : w.Obj (.VTypeBox A)) (q : w.Obj (.VTypeBox B))
    (hv : w.Child v) : necVal (mapOb₂ (.boxPair A B) p q) hv =
      ((necVal p hv, necVal q hv) : (cframe σ).Dom A v × (cframe σ).Dom B v) := by
  obtain ⟨n, t, s, rfl, rfl, e⟩ := mapOb₂_spec (.boxPair A B) p q
  obtain ⟨m, hm⟩ := hv.push_le (Γ := w.ctx n) rfl (w.ctx_in _)
  rw [e, necVal_ob hv _ hm, necVal_ob hv t hm, necVal_ob hv s hm]
  rfl

theorem posExt_strength {A B : VarType} (p : w.Obj (.VTypeBox A)) (q : w.Obj (.VTypeDia B)) :
    posExt (mapOb₂ (.strength A B) p q) v ↔ posExt q v := by
  obtain ⟨n, t, s, rfl, rfl, e⟩ := mapOb₂_spec (.strength A B) p q
  rw [e, posExt_ob, posExt_ob]
  rfl

theorem posVal_strength {A B : VarType} (p : w.Obj (.VTypeBox A)) (q : w.Obj (.VTypeDia B))
    (hp : posExt (mapOb₂ (.strength A B) p q) v) (hq : posExt q v) :
    posVal (mapOb₂ (.strength A B) p q) hp =
      ((necVal p hq.1, posVal q hq) : (cframe σ).Dom A v × (cframe σ).Dom B v) := by
  obtain ⟨n, t, s, rfl, rfl, e⟩ := mapOb₂_spec (.strength A B) p q
  obtain ⟨hv, ho⟩ := (posExt_ob s).mp hq
  obtain ⟨m, hm⟩ := ho.le (Γ := (w.ctx n).push) hv.top.symm
    (hv.push_in (Γ := w.ctx n) rfl (w.ctx_in _))
  have key : ∀ (r : w.Obj (.VTypeDia (.VTypeProd A B))) (hp : posExt r v),
      r = w.ob ((Comb.strength A B).tm (.pair t s)) → posVal r hp =
        ((necVal (w.ob t) hq.1, posVal (w.ob s) hq) : (cframe σ).Dom A v × (cframe σ).Dom B v) := by
    rintro _ hp rfl
    rw [posVal_ob ((Comb.strength A B).tm (.pair t s)) hp hm, posVal_ob s hq hm,
      necVal_ob hq.1 t (((w.ctx n).push.le_openW _).trans hm)]
    refine Prod.ext ?_ rfl
    exact congrArg (v.val A) (Term.mono_mono _ _ _)
  exact key _ hp e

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
  | _, _, .boxMap g, w, _, t => by
      refine nec_ext fun v hv => ?_
      obtain ⟨m, hm⟩ := hv.push_le (Γ := w.ctx _) rfl (w.ctx_in _)
      refine (necVal_map g (eval_val g) (w.ob t) hv).trans ?_
      refine Eq.trans ?_ (necVal_ob hv ((Comb.boxMap g).tm t) hm).symm
      rw [necVal_ob hv t hm, eval_val g, ← g.tm_mono]
      rfl
  | _, _, .boxPair A B, w, _, t => by
      refine nec_ext fun v hv => ?_
      obtain ⟨m, hm⟩ := hv.push_le (Γ := w.ctx _) rfl (w.ctx_in _)
      refine (necVal_pair (w.ob t.fstT) (w.ob t.sndT) hv).trans ?_
      refine Eq.trans ?_ (necVal_ob hv ((Comb.boxPair A B).tm t) hm).symm
      rw [necVal_ob hv _ hm, necVal_ob hv _ hm]
      rfl
  | _, _, .boxUnit, w, _, _ => nec_ext fun _ _ => rfl
  | _, _, .diaMap g, w, n, t => by
      have he : ∀ v, posExt (w.ob ((Comb.diaMap g).tm t)) v ↔ posExt (w.ob t) v := fun v => by
        rw [posExt_ob, posExt_ob]; rfl
      refine pos_ext (fun v => (posExt_map g (w.ob t)).trans (he v).symm) fun v hp hq => ?_
      have hq' := (he v).mp hq
      obtain ⟨hv, ho⟩ := (posExt_ob t).mp hq'
      obtain ⟨m, hm⟩ := ho.le (Γ := (w.ctx n).push) hv.top.symm
        (hv.push_in (Γ := w.ctx n) rfl (w.ctx_in _))
      refine (posVal_map g (eval_val g) (w.ob t) hp hq').trans ?_
      refine Eq.trans ?_ (posVal_ob ((Comb.diaMap g).tm t) hq hm).symm
      rw [posVal_ob t hq' hm, eval_val g, ← g.tm_mono]
      rfl
  | _, _, .strength A B, w, n, t => by
      have he : ∀ v, posExt (w.ob ((Comb.strength A B).tm t)) v ↔ posExt (w.ob t.sndT) v :=
        fun v => by rw [posExt_ob, posExt_ob]; rfl
      refine pos_ext (fun v => (posExt_strength (w.ob t.fstT) (w.ob t.sndT)).trans (he v).symm)
        fun v hp hq => ?_
      have hq' := (he v).mp hq
      obtain ⟨hv, ho⟩ := (posExt_ob t.sndT).mp hq'
      obtain ⟨m, hm⟩ := ho.le (Γ := (w.ctx n).push) hv.top.symm
        (hv.push_in (Γ := w.ctx n) rfl (w.ctx_in _))
      refine (posVal_strength (w.ob t.fstT) (w.ob t.sndT) hp hq').trans ?_
      refine Eq.trans ?_ (posVal_ob ((Comb.strength A B).tm t) hq hm).symm
      rw [posVal_ob t.sndT hq' hm, necVal_ob hq'.1 t.fstT (((w.ctx n).push.le_openW _).trans hm)]
      refine Prod.ext ?_ rfl
      exact congrArg (v.val A) (Term.mono_mono _ _ _).symm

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
  posExt_R _ _ hp := hp.1
  posVal q _ hp := World.posVal q hp
  nec_inj h := World.nec_ext h
  pos_inj he h := World.pos_ext he h
  ops := cops σ
  necMap_eval G q _ hv := World.necVal_map G (World.eval_val G) q hv
  necPair_eval p q _ hv := World.necVal_pair p q hv
  posMap_ext G q _ := World.posExt_map G q
  posMap_val G q _ hp := World.posVal_map G (World.eval_val G) q hp _
  posStrength_ext p q _ := World.posExt_strength p q
  posStrength_val p q _ hp := World.posVal_strength p q hp _

end V13
