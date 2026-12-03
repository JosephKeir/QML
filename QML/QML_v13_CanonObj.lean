import QML.QML_v13_Child
import QML.QML_v13_SemEqH

/-!
# QML v13 — the canonical frame and its objects

The base, necessary and possible objects of a world are the terms of those types in its language, up
to provable `≡` (`World.Obj`).  `val n t` is the object of a term of any type, componentwise at
products.  Two terms have the same object just when they are `≡` in the world's theory
(`val_eq_iff`), and every object is a term's (`exists_val`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Parts of terms -/

namespace Term

variable {Γ : Ctx} {A B : VarType}

def fstT : Term σ Γ (.VTypeProd A B) → Term σ Γ A
  | .pair a _ => a

def sndT : Term σ Γ (.VTypeProd A B) → Term σ Γ B
  | .pair _ b => b

theorem pair_eta (t : Term σ Γ (.VTypeProd A B)) : t = .pair t.fstT t.sndT := by
  cases t
  rfl

def boxBody : Term σ Γ (.VTypeBox A) → Term σ Γ.push A
  | .boxtm t => t

theorem box_eta (t : Term σ Γ (.VTypeBox A)) : t = .boxtm t.boxBody := by
  cases t
  rfl

def diaIdx : Term σ Γ (.VTypeDia A) → VarSymb
  | .diatm y _ _ => y

theorem diaIdx_wit : (t : Term σ Γ (.VTypeDia A)) → ∃ X, Γ.push.wit t.diaIdx = some X
  | .diatm _ hy _ => hy

def diaBody : (t : Term σ Γ (.VTypeDia A)) → Term σ (Γ.push.openW t.diaIdx) A
  | .diatm _ _ t => t

theorem dia_eta (t : Term σ Γ (.VTypeDia A)) : t = .diatm t.diaIdx t.diaIdx_wit t.diaBody := by
  cases t
  rfl

theorem fstT_move {Γ' : Ctx} {ρ : ℕ → ℕ} (h : Γ.Moves ρ Γ') (t : Term σ Γ (.VTypeProd A B)) :
    (Term.move h t).fstT = Term.move h t.fstT := by
  cases t
  rfl

theorem sndT_move {Γ' : Ctx} {ρ : ℕ → ℕ} (h : Γ.Moves ρ Γ') (t : Term σ Γ (.VTypeProd A B)) :
    (Term.move h t).sndT = Term.move h t.sndT := by
  cases t
  rfl

theorem boxBody_move {Γ' : Ctx} {ρ : ℕ → ℕ} (h : Γ.Moves ρ Γ') (t : Term σ Γ (.VTypeBox A)) :
    (Term.move h t).boxBody = Term.move h.push t.boxBody := by
  cases t
  rfl

theorem fstT_mono {Γ' : Ctx} (h : Γ.Le Γ') (t : Term σ Γ (.VTypeProd A B)) :
    (Term.mono h t).fstT = Term.mono h t.fstT := by
  cases t
  rfl

theorem sndT_mono {Γ' : Ctx} (h : Γ.Le Γ') (t : Term σ Γ (.VTypeProd A B)) :
    (Term.mono h t).sndT = Term.mono h t.sndT := by
  cases t
  rfl

end Term

/-! ## Applications -/

/-- The spine of a family of arguments. -/
def Spine.ofFn {Δ : Ctx} : {n : ℕ} → (Fin n → Term σ Δ .Var) → Spine σ Δ n
  | 0, _ => .nil
  | _ + 1, ts => .cons (ts 0) (Spine.ofFn fun i => ts i.succ)

theorem Spine.ofFn_mono {Δ Δ' : Ctx} (h : Δ.Le Δ') : ∀ {n : ℕ} (ts : Fin n → Term σ Δ .Var),
    (Spine.ofFn ts).mono h = Spine.ofFn fun i => Term.mono h (ts i)
  | 0, _ => rfl
  | _ + 1, ts => congrArg (Spine.cons _) (Spine.ofFn_mono h fun i => ts i.succ)

theorem Spine.ofFn_move {Δ Δ' : Ctx} {ρ : ℕ → ℕ} (h : Δ.Moves ρ Δ') :
    ∀ {n : ℕ} (ts : Fin n → Term σ Δ .Var) (g : Func σ Δ n),
      Func.move h ((Spine.ofFn ts).fill g) =
        (Spine.ofFn fun i => Term.move h (ts i)).fill (Func.move h g)
  | 0, _, _ => rfl
  | _ + 1, ts, g => Spine.ofFn_move h (fun i => ts i.succ) (.eval g (ts 0))

theorem Spine.fill_mono {Δ Δ' : Ctx} (h : Δ.Le Δ') : ∀ {n : ℕ} (S : Spine σ Δ n) (g : Func σ Δ n),
    Func.mono h (S.fill g) = (S.mono h).fill (Func.mono h g)
  | _, .nil, _ => rfl
  | _, .cons _ S, _ => Spine.fill_mono h S _

theorem Spine.fillR_mono {Δ Δ' : Ctx} (h : Δ.Le Δ') : ∀ {n : ℕ} (S : Spine σ Δ n) (ρ : Rel σ Δ n),
    Rel.mono h (S.fillR ρ) = (S.mono h).fillR (Rel.mono h ρ)
  | _, .nil, _ => rfl
  | _, .cons _ S, _ => Spine.fillR_mono h S _

/-- A function symbol applied to terms. -/
def Term.app {Γ : Ctx} (f : σ.FuncSyms) (ts : Fin (σ.funcArity f) → Term σ Γ .Var) :
    Term σ Γ .Var :=
  .func ((Spine.ofFn ts).fill (.F ⟨f, rfl⟩))

theorem Term.app_move {Γ Γ' : Ctx} {ρ : ℕ → ℕ} (h : Γ.Moves ρ Γ') (f : σ.FuncSyms)
    (ts : Fin (σ.funcArity f) → Term σ Γ .Var) :
    Term.move h (Term.app f ts) = Term.app f fun i => Term.move h (ts i) :=
  congrArg _ (Spine.ofFn_move h ts _)

theorem Term.app_mono {Γ Γ' : Ctx} (h : Γ.Le Γ') (f : σ.FuncSyms)
    (ts : Fin (σ.funcArity f) → Term σ Γ .Var) :
    Term.mono h (Term.app f ts) = Term.app f fun i => Term.mono h (ts i) := by
  unfold Term.app
  rw [Term.mono, Spine.fill_mono, Spine.ofFn_mono]
  rfl


/-- Provably equal arguments give provably equal applications. -/
theorem Holds.func_cong {c : Chain} {S : Set (Hyp σ)} {Γ : Ctx} (hw : Γ.Wf) (hΓ : Γ.layers.In c) :
    ∀ {n : ℕ} (ts ss : Fin n → Term σ Γ .Var), (∀ i, Holds c S ⟨Γ, .eq (ts i) (ss i)⟩) →
      ∀ g : Func σ Γ n, Holds c S ⟨Γ, .eq (.func ((Spine.ofFn ts).fill g))
        (.func ((Spine.ofFn ss).fill g))⟩
  | 0, _, _, _, _ => .thm hΓ (.eq_intro _)
  | n + 1, ts, ss, h, g => by
      have h₁ := Holds.func_cong hw hΓ (fun i => ts i.succ) (fun i => ss i.succ)
        (fun i => h i.succ) (.eval g (ts 0))
      have h₂ := (h 0).map (Proof.cast (WFF.inst_funcHole hw
          (.func ((Spine.ofFn fun i => ss i.succ).fill (.eval g (ts 0)))) _ g (ss 0))
        (.eq_elim hw _ _ (Proof.hyp List.mem_cons_self)
          (Proof.cast (WFF.inst_funcHole hw _ _ g (ts 0)).symm (.eq_intro _))))
      exact h₁.map₂ h₂ (Proof.eq_trans hw (Proof.hyp List.mem_cons_self)
        (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Provably equal arguments give equivalent atoms. -/
theorem Holds.rel_cong {c : Chain} {S : Set (Hyp σ)} {Γ : Ctx} (hw : Γ.Wf) (hΓ : Γ.layers.In c) :
    ∀ {n : ℕ} (ts ss : Fin n → Term σ Γ .Var), (∀ i, Holds c S ⟨Γ, .eq (ts i) (ss i)⟩) →
      ∀ ρ : Rel σ Γ n, Holds c S ⟨Γ, .atom ((Spine.ofFn ts).fillR ρ)⟩ →
        Holds c S ⟨Γ, .atom ((Spine.ofFn ss).fillR ρ)⟩
  | 0, _, _, _, _, h => h
  | n + 1, ts, ss, h, ρ, ha => by
      have h₁ := Holds.rel_cong hw hΓ (fun i => ts i.succ) (fun i => ss i.succ)
        (fun i => h i.succ) (.eval ρ (ts 0)) ha
      exact (h 0).map₂ h₁ (Proof.cast (WFF.inst_relHole hw _ ρ (ss 0))
        (.eq_elim hw _ _ (Proof.hyp List.mem_cons_self)
          (Proof.cast (WFF.inst_relHole hw _ ρ (ts 0)).symm
            (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))))

/-! ## Objects -/

namespace World

/-- A term in the world's language. -/
structure Nm (w : World σ) (T : VarType) : Type where
  n : ℕ
  t : Term σ (w.ctx n) T

/-- The same object: provably `≡` at a common stage. -/
def Same (w : World σ) {T : VarType} (a b : w.Nm T) : Prop :=
  w.Th (WFF.eqH T (Term.mono (w.ctx_le (Nat.le_max_left a.n b.n)) a.t)
    (Term.mono (w.ctx_le (Nat.le_max_right a.n b.n)) b.t))

variable {w : World σ} {T : VarType}

theorem same_iff {a b : w.Nm T} {m : ℕ} (ha : a.n ≤ m) (hb : b.n ≤ m) :
    w.Same a b ↔ w.Th (WFF.eqH T (Term.mono (w.ctx_le ha) a.t) (Term.mono (w.ctx_le hb) b.t)) := by
  refine (Holds.mono_iff (w.ctx_le (Nat.max_le.mpr ⟨ha, hb⟩)) (w.ctx_in m)).symm.trans ?_
  rw [WFF.eqH_mono, Term.mono_mono, Term.mono_mono]

instance objSetoid (w : World σ) (T : VarType) : Setoid (w.Nm T) where
  r := w.Same
  iseqv :=
    { refl := fun a => (same_iff (Nat.le_refl _) (Nat.le_refl _)).mpr
        (.thm (w.ctx_in _) (Proof.eqH_refl T _))
      symm := fun {a b} h => by
        have h := (same_iff (Nat.le_max_left a.n b.n) (Nat.le_max_right a.n b.n)).mp h
        exact (same_iff (Nat.le_max_right a.n b.n) (Nat.le_max_left a.n b.n)).mpr
          (h.map (Proof.eqH_symm (w.ctx_wf _) (Proof.hyp List.mem_cons_self)))
      trans := fun {a b c} h h' => by
        have l₁ : a.n ≤ max a.n (max b.n c.n) := Nat.le_max_left _ _
        have l₂ : b.n ≤ max a.n (max b.n c.n) := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
        have l₃ : c.n ≤ max a.n (max b.n c.n) := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
        exact (same_iff l₁ l₃).mpr (((same_iff l₁ l₂).mp h).map₂ ((same_iff l₂ l₃).mp h')
          (Proof.eqH_trans (w.ctx_wf _) (Proof.hyp List.mem_cons_self)
            (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))) }

/-- ⭐**The objects of a type at a world**: terms up to provable `≡`. -/
def Obj (w : World σ) (T : VarType) : Type := Quotient (w.objSetoid T)

/-- The object of a term. -/
def ob (w : World σ) {n : ℕ} (t : Term σ (w.ctx n) T) : w.Obj T := Quotient.mk _ ⟨n, t⟩

theorem exists_ob (q : w.Obj T) : ∃ (n : ℕ) (t : Term σ (w.ctx n) T), q = w.ob t := by
  obtain ⟨⟨n, t⟩, rfl⟩ := Quotient.exists_rep q
  exact ⟨n, t, rfl⟩

theorem ob_eq_iff {n : ℕ} {t s : Term σ (w.ctx n) T} :
    w.ob t = w.ob s ↔ w.Th (WFF.eqH T t s) := by
  refine Quotient.eq.trans ((same_iff (a := ⟨n, t⟩) (b := ⟨n, s⟩) (Nat.le_refl n)
    (Nat.le_refl n)).trans ?_)
  rw [Term.mono_self, Term.mono_self]

theorem ob_mono {n m : ℕ} (h : n ≤ m) (t : Term σ (w.ctx n) T) :
    w.ob (Term.mono (w.ctx_le h) t) = w.ob t := by
  refine Quotient.sound ((same_iff (Nat.le_refl m) h).mpr ?_)
  rw [Term.mono_self]
  exact .thm (w.ctx_in m) (Proof.eqH_refl T _)

/-! ## The canonical frame -/

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- A stage where finitely many objects have terms. -/
theorem exists_obs : ∀ {k : ℕ} (d : Fin k → w.Obj T) (n₀ : ℕ), ∃ (n : ℕ) (_ : n₀ ≤ n)
    (ts : Fin k → Term σ (w.ctx n) T), d = fun i => w.ob (ts i)
  | 0, _, n₀ => ⟨n₀, Nat.le_refl _, Fin.elim0, funext fun i => i.elim0⟩
  | k + 1, d, n₀ => by
      obtain ⟨n₁, h₁, ts, e⟩ := exists_obs (fun i => d i.succ) n₀
      obtain ⟨n₂, t, e'⟩ := exists_ob (d 0)
      refine ⟨max n₁ n₂, h₁.trans (Nat.le_max_left _ _),
        Fin.cons (Term.mono (w.ctx_le (Nat.le_max_right _ _)) t)
          fun i => Term.mono (w.ctx_le (Nat.le_max_left _ _)) (ts i), funext fun i => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [e', Fin.cons_zero, ob_mono (Nat.le_max_right n₁ n₂)]
      · rw [Fin.cons_succ, ob_mono (Nat.le_max_left n₁ n₂)]
        exact congrFun e i

open Classical in
/-- The function symbols on objects: applied to any terms for them. -/
noncomputable def funcObj (w : World σ) (f : σ.FuncSyms) (d : Fin (σ.funcArity f) → w.Obj .Var) :
    w.Obj .Var :=
  w.ob (Term.app f (exists_obs d 0).choose_spec.choose_spec.choose)

theorem funcObj_ob (f : σ.FuncSyms) {n : ℕ} (ts : Fin (σ.funcArity f) → Term σ (w.ctx n) .Var) :
    w.funcObj f (fun i => w.ob (ts i)) = w.ob (Term.app f ts) := by
  unfold funcObj
  generalize_proofs h₁ h₂
  obtain e := h₂.choose_spec
  generalize h₂.choose = ss at e ⊢
  generalize h₁.choose = m at ss e ⊢
  rw [← ob_mono (Nat.le_max_left m n), ← ob_mono (Nat.le_max_right m n), Term.app_mono,
    Term.app_mono, ob_eq_iff]
  refine Holds.func_cong (w.ctx_wf _) (w.ctx_in _) _ _ (fun i => ?_) _
  have := congrFun e i
  rw [← ob_mono (Nat.le_max_left m n) (ss i), ← ob_mono (Nat.le_max_right m n) (ts i)] at this
  exact (ob_eq_iff.mp this.symm)

end World

/-- ⭐**Accessibility**: a descendant with an arrow of that length (a child; with T the world itself;
    with 4 every descendant). -/
def World.Acc (w v : World σ) : Prop := ∃ d, ModalSys.arr d = true ∧ World.Desc d w v

theorem World.Child.acc {w v : World σ} (h : w.Child v) : w.Acc v := ⟨1, ModalSys.arr_one, h.desc⟩

/-- ⭐**The canonical frame** (B and 5 off). -/
noncomputable def cframe (σ : Signature) [ModalSys.UpArrows] [Countable σ.FuncSyms]
    [Countable σ.RelSyms] :
    Frame.{0} σ where
  W := World σ
  R := World.Acc
  D w := w.Obj .Var
  Nec A w := w.Obj (.VTypeBox A)
  Pos A w := w.Obj (.VTypeDia A)
  funcInterp f w d := w.funcObj f d
  serial hD w := (w.exists_child hD).imp fun _ h => h.acc
  refl hT w := ⟨0, ModalSys.arr_zero hT, .refl w⟩
  trans h4 := fun ⟨_, hd, h⟩ ⟨_, he, h'⟩ => ⟨_, ModalSys.arr_add h4 hd he, h.trans h'⟩
  symm h := absurd h (by rw [ModalSys.UpArrows.b_off]; decide)
  eucl h := absurd h (by rw [ModalSys.UpArrows.five_off]; decide)

namespace World

variable [ModalSys.UpArrows] [Countable σ.FuncSyms] [Countable σ.RelSyms] {w : World σ}

/-- ⭐**The object of a term** of any type. -/
noncomputable def val (w : World σ) : (T : VarType) → {n : ℕ} → Term σ (w.ctx n) T →
    (cframe σ).Dom T w
  | .Var, _, t => w.ob t
  | .VTypeOne, _, _ => PUnit.unit
  | .VTypeProd A B, _, t => (val w A t.fstT, val w B t.sndT)
  | .VTypeBox _, _, t => w.ob t
  | .VTypeDia _, _, t => w.ob t

/-- ⭐**Terms have the same object just when they are `≡`.** -/
theorem val_eq_iff : ∀ (T : VarType) {n : ℕ} {t s : Term σ (w.ctx n) T},
    w.val T t = w.val T s ↔ w.Th (WFF.eqH T t s)
  | .Var, _, _, _ => ob_eq_iff
  | .VTypeOne, _, _, _ => ⟨fun _ => .thm (w.ctx_in _) .top_intro, fun _ => rfl⟩
  | .VTypeProd A B, _, t, s => by
      rw [t.pair_eta, s.pair_eta]
      refine Prod.ext_iff.trans ((and_congr (val_eq_iff A) (val_eq_iff B)).trans and_iff.symm)
  | .VTypeBox _, _, _, _ => ob_eq_iff
  | .VTypeDia _, _, _, _ => ob_eq_iff

theorem val_mono : ∀ (T : VarType) {n m : ℕ} (h : n ≤ m) (t : Term σ (w.ctx n) T),
    w.val T (Term.mono (w.ctx_le h) t) = w.val T t
  | .Var, _, _, h, t => ob_mono h t
  | .VTypeOne, _, _, _, _ => rfl
  | .VTypeProd A B, _, _, h, t => by
      simp only [val]
      rw [Term.fstT_mono, Term.sndT_mono, val_mono A h, val_mono B h]
  | .VTypeBox _, _, _, h, t => ob_mono h t
  | .VTypeDia _, _, _, h, t => ob_mono h t

/-- The same object at another context between two stages. -/
theorem val_mono' (T : VarType) {n m : ℕ} {Γ : Ctx} (h : Γ.Le (w.ctx n)) (h' : Γ.Le (w.ctx m))
    (t : Term σ Γ T) : w.val T (Term.mono h t) = w.val T (Term.mono h' t) := by
  rw [← val_mono T (Nat.le_max_left n m), ← val_mono T (Nat.le_max_right n m), Term.mono_mono,
    Term.mono_mono]

/-- The same object, moved to two stages by maps that agree. -/
theorem val_move' (T : VarType) {ρ ρ' : ℕ → ℕ} {n m : ℕ} {Γ : Ctx} (h : Γ.Moves ρ (w.ctx n))
    (h' : Γ.Moves ρ' (w.ctx m)) (e : ∀ l, l ≤ Γ.focus → ρ l = ρ' l) (t : Term σ Γ T) :
    w.val T (Term.move h t) = w.val T (Term.move h' t) := by
  rw [← val_mono T (Nat.le_max_left n m), ← val_mono T (Nat.le_max_right n m), Term.mono_move,
    Term.mono_move]
  exact congrArg _ (Term.move_congr _ _ e t)

/-- ⭐**Every object is a term's.** -/
theorem exists_val : ∀ (T : VarType) (x : (cframe σ).Dom T w), ∃ (n : ℕ) (t : Term σ (w.ctx n) T),
    x = w.val T t
  | .Var, x => exists_ob x
  | .VTypeOne, _ => ⟨0, .unit, rfl⟩
  | .VTypeProd A B, (a, b) => by
      obtain ⟨n, t, rfl⟩ := exists_val A a
      obtain ⟨m, s, rfl⟩ := exists_val B b
      refine ⟨max n m, .pair (Term.mono (w.ctx_le (Nat.le_max_left _ _)) t)
        (Term.mono (w.ctx_le (Nat.le_max_right _ _)) s), ?_⟩
      simp only [val, Term.fstT, Term.sndT]
      rw [val_mono A (Nat.le_max_left n m), val_mono B (Nat.le_max_right n m)]
  | .VTypeBox _, x => exists_ob x
  | .VTypeDia _, x => exists_ob x

end World

end V13
