import QML.QML_v13_HenkinChain

/-!
# QML v13 — the canonical objects

Spec §5.17.  The worlds of the canonical model are the positions of the limit tree.  The objects of
a type at a world are the terms of that type there, at any stage, up to provable `≡` (`Obj`).  A
term of a stage is the same object at every later stage (`ob_wk`).  Two terms at one stage have the
same object just when they are `≡` (`ob_eq_iff`), and every object is a term's.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Parts of terms -/

namespace Term

variable {V : View} {A B : VarType}

def fstT : Term σ V (.VTypeProd A B) → Term σ V A
  | .pair a _ => a

def sndT : Term σ V (.VTypeProd A B) → Term σ V B
  | .pair _ b => b

theorem pair_eta (t : Term σ V (.VTypeProd A B)) : t = .pair t.fstT t.sndT := by
  cases t
  rfl

def boxBody : Term σ V (.VTypeBox A) → Term σ (V.push true) A
  | .boxtm t => t

theorem box_eta (t : Term σ V (.VTypeBox A)) : t = .boxtm t.boxBody := by
  cases t
  rfl

def diaIdx : Term σ V (.VTypeDia A) → VarSymb
  | .diatm y _ _ => y

theorem diaIdx_wit : (t : Term σ V (.VTypeDia A)) → ∃ X, V.Poss t.diaIdx X
  | .diatm _ hy _ => hy

def diaBody : (t : Term σ V (.VTypeDia A)) → Term σ (V.pushW t.diaIdx t.diaIdx_wit) A
  | .diatm _ _ t => t

theorem dia_eta (t : Term σ V (.VTypeDia A)) : t = .diatm t.diaIdx t.diaIdx_wit t.diaBody := by
  cases t
  rfl

theorem fstT_move {V' : View} {ρ : Pos → Pos} (h : V.Moves ρ V') (t : Term σ V (.VTypeProd A B)) :
    (Term.move h t).fstT = Term.move h t.fstT := by
  cases t
  rfl

theorem sndT_move {V' : View} {ρ : Pos → Pos} (h : V.Moves ρ V') (t : Term σ V (.VTypeProd A B)) :
    (Term.move h t).sndT = Term.move h t.sndT := by
  cases t
  rfl

theorem fstT_mono {V' : View} (h : V.Le V') (t : Term σ V (.VTypeProd A B)) :
    (Term.mono h t).fstT = Term.mono h t.fstT := by
  cases t
  rfl

theorem sndT_mono {V' : View} (h : V.Le V') (t : Term σ V (.VTypeProd A B)) :
    (Term.mono h t).sndT = Term.mono h t.sndT := by
  cases t
  rfl

end Term

/-! ## Applications -/

/-- The spine of a family of arguments. -/
def Spine.ofFn {V : View} : {n : ℕ} → (Fin n → Term σ V .Var) → Spine σ V n
  | 0, _ => .nil
  | _ + 1, ts => .cons (ts 0) (Spine.ofFn fun i => ts i.succ)

theorem Spine.ofFn_move {V V' : View} {ρ : Pos → Pos} (h : V.Moves ρ V') :
    ∀ {n : ℕ} (ts : Fin n → Term σ V .Var) (g : Func σ V n),
      Func.move h ((Spine.ofFn ts).fill g) =
        (Spine.ofFn fun i => Term.move h (ts i)).fill (Func.move h g)
  | 0, _, _ => rfl
  | _ + 1, ts, g => Spine.ofFn_move h (fun i => ts i.succ) (.eval g (ts 0))

theorem Spine.ofFn_moveR {V V' : View} {ρ : Pos → Pos} (h : V.Moves ρ V') :
    ∀ {n : ℕ} (ts : Fin n → Term σ V .Var) (r : Rel σ V n),
      Rel.move h ((Spine.ofFn ts).fillR r) =
        (Spine.ofFn fun i => Term.move h (ts i)).fillR (Rel.move h r)
  | 0, _, _ => rfl
  | _ + 1, ts, r => Spine.ofFn_moveR h (fun i => ts i.succ) (.eval r (ts 0))

/-- A function symbol applied to terms. -/
def Term.app {V : View} (f : σ.FuncSyms) (ts : Fin (σ.funcArity f) → Term σ V .Var) :
    Term σ V .Var :=
  .func ((Spine.ofFn ts).fill (.F ⟨f, rfl⟩))

theorem Term.app_move {V V' : View} {ρ : Pos → Pos} (h : V.Moves ρ V') (f : σ.FuncSyms)
    (ts : Fin (σ.funcArity f) → Term σ V .Var) :
    Term.move h (Term.app f ts) = Term.app f fun i => Term.move h (ts i) :=
  congrArg _ (Spine.ofFn_move h ts _)

/-- A relation symbol applied to terms. -/
def WFF.app {Γ : Ctx} (r : σ.RelSyms) (ts : Fin (σ.relArity r) → Term σ Γ.toView .Var) :
    WFF σ Γ :=
  .atom ((Spine.ofFn ts).fillR (.R ⟨r, rfl⟩))

theorem WFF.app_move {Γ Γ' : Ctx} {ρ : Pos → Pos} (h : Γ.Moves ρ Γ') (r : σ.RelSyms)
    (ts : Fin (σ.relArity r) → Term σ Γ.toView .Var) :
    WFF.move h (WFF.app r ts) = WFF.app r fun i => Term.move h.view (ts i) :=
  congrArg _ (Spine.ofFn_moveR h.view ts _)

section Cong

variable {g : Grow} {S : Set (Hyp σ)}

/-- Provably equal arguments give provably equal applications. -/
theorem Holds.func_cong {Γ : Ctx} (hΓ : Γ.Lim g) :
    ∀ {n : ℕ} (ts ss : Fin n → Term σ Γ.toView .Var), (∀ i, Holds g S ⟨Γ, .eq (ts i) (ss i)⟩) →
      ∀ f : Func σ Γ.toView n, Holds g S ⟨Γ, .eq (.func ((Spine.ofFn ts).fill f))
        (.func ((Spine.ofFn ss).fill f))⟩
  | 0, _, _, _, _ => .thm hΓ (.eq_intro _)
  | n + 1, ts, ss, h, f => by
      have h₁ := Holds.func_cong hΓ (fun i => ts i.succ) (fun i => ss i.succ)
        (fun i => h i.succ) (.eval f (ts 0))
      have h₂ := (h 0).map (Proof.cast (WFF.inst_funcHole
          (.func ((Spine.ofFn fun i => ss i.succ).fill (.eval f (ts 0)))) _ f (ss 0))
        (.eq_elim _ _ (Proof.hyp List.mem_cons_self)
          (Proof.cast (WFF.inst_funcHole _ _ f (ts 0)).symm (.eq_intro _))))
      exact h₁.map₂ h₂ (Proof.eq_trans (Proof.hyp List.mem_cons_self)
        (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Provably equal arguments give equivalent atoms. -/
theorem Holds.rel_cong {Γ : Ctx} :
    ∀ {n : ℕ} (ts ss : Fin n → Term σ Γ.toView .Var), (∀ i, Holds g S ⟨Γ, .eq (ts i) (ss i)⟩) →
      ∀ ρ : Rel σ Γ.toView n, Holds g S ⟨Γ, .atom ((Spine.ofFn ts).fillR ρ)⟩ →
        Holds g S ⟨Γ, .atom ((Spine.ofFn ss).fillR ρ)⟩
  | 0, _, _, _, _, h => h
  | n + 1, ts, ss, h, ρ, ha => by
      have h₁ := Holds.rel_cong (fun i => ts i.succ) (fun i => ss i.succ)
        (fun i => h i.succ) (.eval ρ (ts 0)) ha
      exact (h 0).map₂ h₁ (Proof.cast (WFF.inst_relHole _ ρ (ss 0))
        (.eq_elim _ _ (Proof.hyp List.mem_cons_self)
          (Proof.cast (WFF.inst_relHole _ ρ (ts 0)).symm
            (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))))

end Cong

/-! ## Places of the limit -/

namespace Grow

variable (g : Grow)

/-- ⭐**A world of the canonical model**: a position of the limit tree. -/
def World : Type := {p : Pos // ∃ n, (g.L n).Has p}

/-- The context at a position of a stage, with no route. -/
abbrev cx (n : ℕ) (w : Pos) (h : (g.L n).Has w) : Ctx := (g.C n).lone w h

variable {g}

theorem cx_lim {n : ℕ} {w : Pos} (h : (g.L n).Has w) : (g.cx n w h).Lim g :=
  ⟨n, ⟨Tree.Le.refl _, rfl⟩⟩

/-- A later stage, at the same position. -/
theorem cx_inc {n m : ℕ} (hm : n ≤ m) {w : Pos} (h : (g.L n).Has w) (h' : (g.L m).Has w) :
    (g.cx n w h).Inc (g.cx m w h') := ⟨⟨g.mono hm, rfl⟩, (g.ctx_in hm).sd, List.prefix_refl _⟩

theorem has_up {n m : ℕ} (hm : n ≤ m) {w : Pos} (h : (g.L n).Has w) : (g.L m).Has w :=
  (g.mono hm).sk.has _ h

end Grow

/-! ## Objects -/

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)}

/-- `≡` of two terms at a stage, in the limit. -/
def EqAt (g : Grow) (S : Set (Hyp σ)) {T : VarType} {n : ℕ} {w : Pos} {h : (g.L n).Has w}
    (s t : Term σ (g.cx n w h).toView T) : Prop :=
  Holds g S ⟨g.cx n w h, WFF.eqH T s t⟩

/-- ⭐**`≡` does not depend on the stage.** -/
theorem eqAt_wk {T : VarType} {n m : ℕ} (hm : n ≤ m) {w : Pos} {h : (g.L n).Has w}
    {h' : (g.L m).Has w} (s t : Term σ (g.cx n w h).toView T) :
    EqAt g S (Term.wk (Grow.cx_inc hm h h').view s) (Term.wk (Grow.cx_inc hm h h').view t) ↔
      EqAt g S s t := by
  unfold EqAt
  rw [← Holds.wk_iff (Grow.cx_inc hm h h') (Grow.cx_lim h'), WFF.wk, WFF.eqH_move]

/-- A term of a stage, at a position. -/
structure Nm (g : Grow) (w : Pos) (T : VarType) : Type where
  n : ℕ
  h : (g.L n).Has w
  t : Term σ (g.cx n w h).toView T

/-- The term at a later stage. -/
abbrev Nm.at {w : Pos} {T : VarType} (a : Nm (σ := σ) g w T) {m : ℕ} (hm : a.n ≤ m) :
    Term σ (g.cx m w (Grow.has_up hm a.h)).toView T :=
  Term.wk (Grow.cx_inc hm a.h _).view a.t

theorem Nm.at_at {w : Pos} {T : VarType} (a : Nm (σ := σ) g w T) {m k : ℕ} (hm : a.n ≤ m)
    (hk : m ≤ k) : Term.wk (Grow.cx_inc hk _ (Grow.has_up (hm.trans hk) a.h)).view (a.at hm) =
      a.at (hm.trans hk) :=
  Term.wk_wk _ _ _

/-- The same object: `≡` at a common stage. -/
def Same {w : Pos} {T : VarType} (a b : Nm (σ := σ) g w T) : Prop :=
  EqAt g S (a.at (Nat.le_max_left a.n b.n)) (b.at (Nat.le_max_right a.n b.n))

theorem same_iff {w : Pos} {T : VarType} {a b : Nm (σ := σ) g w T} {m : ℕ} (ha : a.n ≤ m)
    (hb : b.n ≤ m) : Same (S := S) a b ↔ EqAt g S (a.at ha) (b.at hb) := by
  have hm := Nat.max_le.mpr ⟨ha, hb⟩
  refine (eqAt_wk (h' := Grow.has_up ha a.h) hm _ _).symm.trans ?_
  rw [Nm.at_at _ _ hm, Nm.at_at _ _ hm]

instance objSetoid (g : Grow) (S : Set (Hyp σ)) (w : Pos) (T : VarType) :
    Setoid (Nm (σ := σ) g w T) where
  r := Same (S := S)
  iseqv :=
    { refl := fun a => (same_iff (Nat.le_refl _) (Nat.le_refl _)).mpr
        (.thm (Grow.cx_lim _) (Proof.eqH_refl T _))
      symm := fun {a b} h => by
        have h := (same_iff (Nat.le_max_left a.n b.n) (Nat.le_max_right a.n b.n)).mp h
        exact (same_iff (Nat.le_max_right a.n b.n) (Nat.le_max_left a.n b.n)).mpr
          (h.map (Proof.eqH_symm (Proof.hyp List.mem_cons_self)))
      trans := fun {a b c} h h' => by
        have l₁ : a.n ≤ max a.n (max b.n c.n) := Nat.le_max_left _ _
        have l₂ : b.n ≤ max a.n (max b.n c.n) := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
        have l₃ : c.n ≤ max a.n (max b.n c.n) := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
        exact (same_iff l₁ l₃).mpr (((same_iff l₁ l₂).mp h).map₂ ((same_iff l₂ l₃).mp h')
          (Proof.eqH_trans (Proof.hyp List.mem_cons_self)
            (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))) }

/-- ⭐**The objects of a type at a position**: terms up to provable `≡`. -/
def Obj (g : Grow) (S : Set (Hyp σ)) (w : Pos) (T : VarType) : Type :=
  Quotient (objSetoid (σ := σ) g S w T)

/-- The object of a term. -/
def ob {n : ℕ} {w : Pos} {h : (g.L n).Has w} {T : VarType} (t : Term σ (g.cx n w h).toView T) :
    Obj g S w T :=
  Quotient.mk _ ⟨n, h, t⟩

variable {w : Pos} {T : VarType}

theorem exists_ob (q : Obj (σ := σ) g S w T) :
    ∃ (n : ℕ) (h : (g.L n).Has w) (t : Term σ (g.cx n w h).toView T), q = ob t := by
  obtain ⟨⟨n, h, t⟩, rfl⟩ := Quotient.exists_rep q
  exact ⟨n, h, t, rfl⟩

theorem ob_eq_iff {n : ℕ} {h : (g.L n).Has w} {t s : Term σ (g.cx n w h).toView T} :
    ob (S := S) t = ob s ↔ EqAt g S t s := by
  refine Quotient.eq.trans ((same_iff (a := ⟨n, h, t⟩) (b := ⟨n, h, s⟩) (Nat.le_refl n)
    (Nat.le_refl n)).trans ?_)
  rw [Nm.at, Nm.at, Term.wk_self, Term.wk_self]

theorem ob_wk {n m : ℕ} (hm : n ≤ m) {h : (g.L n).Has w} {h' : (g.L m).Has w}
    (t : Term σ (g.cx n w h).toView T) :
    ob (S := S) (Term.wk (Grow.cx_inc hm h h').view t) = ob t := by
  refine Quotient.sound ((same_iff (a := ⟨m, h', _⟩) (b := ⟨n, h, t⟩) (Nat.le_refl m) hm).mpr ?_)
  rw [Nm.at, Term.wk_self]
  exact .thm (Grow.cx_lim _) (Proof.eqH_refl T _)

/-- Two objects at one stage. -/
theorem exists_ob₂ {A B : VarType} (p : Obj (σ := σ) g S w A) (q : Obj (σ := σ) g S w B) :
    ∃ (n : ℕ) (h : (g.L n).Has w) (t : Term σ (g.cx n w h).toView A)
      (s : Term σ (g.cx n w h).toView B), p = ob t ∧ q = ob s := by
  obtain ⟨n₁, h₁, t, rfl⟩ := exists_ob p
  obtain ⟨n₂, h₂, s, rfl⟩ := exists_ob q
  exact ⟨max n₁ n₂, Grow.has_up (Nat.le_max_left _ _) h₁, _, _,
    (ob_wk (Nat.le_max_left _ _) t).symm, (ob_wk (Nat.le_max_right _ _) s).symm⟩

/-- Finitely many objects at one stage. -/
theorem exists_obs : ∀ {k : ℕ} (d : Fin k → Obj (σ := σ) g S w T) (n₀ : ℕ) (h₀ : (g.L n₀).Has w),
    ∃ (n : ℕ) (_ : n₀ ≤ n) (h : (g.L n).Has w) (ts : Fin k → Term σ (g.cx n w h).toView T),
      d = fun i => ob (ts i)
  | 0, _, n₀, h₀ => ⟨n₀, Nat.le_refl _, h₀, Fin.elim0, funext fun i => i.elim0⟩
  | k + 1, d, n₀, h₀ => by
      obtain ⟨n₁, h₁, hn₁, ts, e⟩ := exists_obs (fun i => d i.succ) n₀ h₀
      obtain ⟨n₂, hn₂, t, e'⟩ := exists_ob (d 0)
      refine ⟨max n₁ n₂, h₁.trans (Nat.le_max_left _ _), Grow.has_up (Nat.le_max_left _ _) hn₁,
        Fin.cons (Term.wk (Grow.cx_inc (Nat.le_max_right _ _) hn₂ _).view t)
          fun i => Term.wk (Grow.cx_inc (Nat.le_max_left _ _) hn₁ _).view (ts
              i), funext fun i => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [e', Fin.cons_zero, ob_wk (Nat.le_max_right _ _)]
      · rw [Fin.cons_succ, ob_wk (Nat.le_max_left _ _)]
        exact congrFun e i

end Canon

end V13
