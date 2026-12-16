import QML.QML_v14_HenkinChain

/-!
# QML v14 — the canonical objects

As V13's `QML_v13_CanonObj`.  The worlds of the canonical model are the positions of the limit
tree.  The objects of a type at a world are the terms of that type there, at any stage, up to
provable `≡` (`Obj`).  A term of a stage is the same object at every later stage (`ob_wk`).  Two
terms at one stage have the same object just when they are `≡` (`ob_eq_iff`), and every object is
a term's.

A stage's context is used at a position as it is (`Ctx.place`): no walk, so no `lone`.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Terms in a larger context -/

/-- ⭐**A term in a larger context**, the focus kept. -/
def Term.wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') {T : Ty} (t : Term σ Γ.toView T) : Term σ Γ'.toView T :=
  Term.wkTo h.focus h.tree t

theorem Term.wk_heq {Γ Γ' : Ctx} (h : Γ.Inc Γ') {T : Ty} (t : Term σ Γ.toView T) :
    HEq (t.wk h) (Term.move h.moves.view t) :=
  Term.wkTo_heq _ _ t

theorem Term.wk_wk {Γ Γ' Γ'' : Ctx} (h : Γ.Inc Γ') (h' : Γ'.Inc Γ'') {T : Ty}
    (t : Term σ Γ.toView T) : (t.wk h).wk h' = t.wk (h.trans h') :=
  eq_of_heq ((Term.wk_heq h' _).trans ((Term.move_heq _ (Ty.move_id T).symm (Term.wk_heq h t)).trans
    ((Term.move_move h.moves.view h'.moves.view (h.trans h').moves.view rfl (fun _ _ => rfl)
      (fun _ _ => rfl) t).trans (Term.wk_heq _ t).symm)))

theorem Term.wk_self {Γ : Ctx} (h : Γ.Inc Γ) {T : Ty} (t : Term σ Γ.toView T) : t.wk h = t :=
  eq_of_heq ((Term.wk_heq h t).trans (Term.move_fix h.moves.view rfl (fun _ _ => rfl) t))

/-- ⭐**`≡` weakened is `≡` of the weakened terms.** -/
theorem WFF.eqH_wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') (T : Ty) (t s : Term σ Γ.toView T) :
    (WFF.eqH T t s).wk h = WFF.eqH T (t.wk h) (s.wk h) :=
  (WFF.eqH_move T h.moves t s).trans
    (eq_of_heq (WFF.eqH_heq rfl (Ty.move_id T) (Term.wk_heq h t).symm (Term.wk_heq h s).symm))

/-! ## Places of the limit -/

namespace Grow

variable (g : Grow)

/-- ⭐**A world of the canonical model**: a position of the limit tree. -/
def World : Type := {p : Pos // ∃ n, (g.L n).Has p}

/-- The stage's context at a position of its tree. -/
abbrev cx (n : ℕ) (w : Pos) (h : (g.L n).Has w) : Ctx := (g.C n).place w h

variable {g}

theorem cx_lim {n : ℕ} {w : Pos} (h : (g.L n).Has w) : (g.cx n w h).Lim g :=
  ⟨n, Ctx.place_in _ _ _⟩

theorem has_up {n m : ℕ} (hm : n ≤ m) {w : Pos} (h : (g.L n).Has w) : (g.L m).Has w :=
  (g.mono hm).sk.has _ h

/-- A later stage, at the same position. -/
theorem cx_inc {n m : ℕ} (hm : n ≤ m) {w : Pos} (h : (g.L n).Has w) (h' : (g.L m).Has w) :
    (g.cx n w h).Inc (g.cx m w h') := ⟨g.mono hm, rfl, (g.mono_in hm).sd⟩

end Grow

/-! ## Objects -/

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)}

/-- `≡` of two terms at a stage, in the limit. -/
def EqAt (g : Grow) (S : Set (Hyp σ)) {T : Ty} {n : ℕ} {w : Pos} {h : (g.L n).Has w}
    (s t : Term σ (g.cx n w h).toView T) : Prop :=
  Holds g S ⟨g.cx n w h, WFF.eqH T s t⟩

/-- ⭐**`≡` does not depend on the stage.** -/
theorem eqAt_wk {T : Ty} {n m : ℕ} (hm : n ≤ m) {w : Pos} {h : (g.L n).Has w}
    {h' : (g.L m).Has w} (s t : Term σ (g.cx n w h).toView T) :
    EqAt g S (s.wk (Grow.cx_inc hm h h')) (t.wk (Grow.cx_inc hm h h')) ↔ EqAt g S s t := by
  unfold EqAt
  rw [← Holds.wk_iff (Grow.cx_inc hm h h') (Grow.cx_lim h'), WFF.eqH_wk]

/-- A term of a stage, at a position. -/
structure Nm (g : Grow) (w : Pos) (T : Ty) : Type where
  n : ℕ
  h : (g.L n).Has w
  t : Term σ (g.cx n w h).toView T

/-- The term at a later stage. -/
abbrev Nm.at {w : Pos} {T : Ty} (a : Nm (σ := σ) g w T) {m : ℕ} (hm : a.n ≤ m) :
    Term σ (g.cx m w (Grow.has_up hm a.h)).toView T :=
  a.t.wk (Grow.cx_inc hm a.h _)

theorem Nm.at_at {w : Pos} {T : Ty} (a : Nm (σ := σ) g w T) {m k : ℕ} (hm : a.n ≤ m)
    (hk : m ≤ k) : (a.at hm).wk (Grow.cx_inc hk _ (Grow.has_up (hm.trans hk) a.h)) =
      a.at (hm.trans hk) :=
  Term.wk_wk _ _ _

/-- The same object: `≡` at a common stage. -/
def Same {w : Pos} {T : Ty} (a b : Nm (σ := σ) g w T) : Prop :=
  EqAt g S (a.at (Nat.le_max_left a.n b.n)) (b.at (Nat.le_max_right a.n b.n))

theorem same_iff {w : Pos} {T : Ty} {a b : Nm (σ := σ) g w T} {m : ℕ} (ha : a.n ≤ m)
    (hb : b.n ≤ m) : Same (S := S) a b ↔ EqAt g S (a.at ha) (b.at hb) := by
  have hm := Nat.max_le.mpr ⟨ha, hb⟩
  refine (eqAt_wk (h' := Grow.has_up ha a.h) hm _ _).symm.trans ?_
  rw [Nm.at_at _ _ hm, Nm.at_at _ _ hm]

instance objSetoid (g : Grow) (S : Set (Hyp σ)) (w : Pos) (T : Ty) :
    Setoid (Nm (σ := σ) g w T) where
  r := Same (S := S)
  iseqv :=
    { refl := fun a => (same_iff (Nat.le_refl _) (Nat.le_refl _)).mpr
        (.thm (Grow.cx_lim _) (Proof.Raw.eqH_refl T _))
      symm := fun {a b} h => by
        have h := (same_iff (Nat.le_max_left a.n b.n) (Nat.le_max_right a.n b.n)).mp h
        exact (same_iff (Nat.le_max_right a.n b.n) (Nat.le_max_left a.n b.n)).mpr
          (h.map (Proof.Raw.eqH_symm (Proof.Raw.hyp List.mem_cons_self)))
      trans := fun {a b c} h h' => by
        have l₁ : a.n ≤ max a.n (max b.n c.n) := Nat.le_max_left _ _
        have l₂ : b.n ≤ max a.n (max b.n c.n) := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
        have l₃ : c.n ≤ max a.n (max b.n c.n) := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
        exact (same_iff l₁ l₃).mpr (((same_iff l₁ l₂).mp h).map₂ ((same_iff l₂ l₃).mp h')
          (Proof.Raw.eqH_trans (Proof.Raw.hyp List.mem_cons_self)
            (Proof.Raw.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))) }

/-- ⭐**The objects of a type at a position**: terms up to provable `≡`. -/
def Obj (g : Grow) (S : Set (Hyp σ)) (w : Pos) (T : Ty) : Type :=
  Quotient (objSetoid (σ := σ) g S w T)

/-- The object of a term. -/
def ob {n : ℕ} {w : Pos} {h : (g.L n).Has w} {T : Ty} (t : Term σ (g.cx n w h).toView T) :
    Obj g S w T :=
  Quotient.mk _ ⟨n, h, t⟩

variable {w : Pos} {T : Ty}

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
    ob (S := S) (t.wk (Grow.cx_inc hm h h')) = ob t := by
  refine Quotient.sound ((same_iff (a := ⟨m, h', _⟩) (b := ⟨n, h, t⟩) (Nat.le_refl m) hm).mpr ?_)
  rw [Nm.at, Term.wk_self]
  exact .thm (Grow.cx_lim _) (Proof.Raw.eqH_refl T _)

/-- Two objects at one stage. -/
theorem exists_ob₂ {A B : Ty} (p : Obj (σ := σ) g S w A) (q : Obj (σ := σ) g S w B) :
    ∃ (n : ℕ) (h : (g.L n).Has w) (t : Term σ (g.cx n w h).toView A)
      (s : Term σ (g.cx n w h).toView B), p = ob t ∧ q = ob s := by
  obtain ⟨n₁, h₁, t, rfl⟩ := exists_ob p
  obtain ⟨n₂, h₂, s, rfl⟩ := exists_ob q
  exact ⟨max n₁ n₂, Grow.has_up (Nat.le_max_left _ _) h₁, _, _,
    (ob_wk (Nat.le_max_left _ _) t).symm, (ob_wk (Nat.le_max_right _ _) s).symm⟩

/-- An object, at any stage from some stage on. -/
theorem exists_ob_ge (q : Obj (σ := σ) g S w T) (n₀ : ℕ) :
    ∃ (n : ℕ) (_ : n₀ ≤ n) (h : (g.L n).Has w) (t : Term σ (g.cx n w h).toView T), q = ob t := by
  obtain ⟨n, h, t, rfl⟩ := exists_ob q
  exact ⟨max n₀ n, Nat.le_max_left _ _, Grow.has_up (Nat.le_max_right _ _) h, _,
    (ob_wk (Nat.le_max_right _ _) t).symm⟩

/-- Finitely many objects at one stage. -/
theorem exists_obs : ∀ {k : ℕ} (d : Fin k → Obj (σ := σ) g S w T) (n₀ : ℕ) (_ : (g.L n₀).Has w),
    ∃ (n : ℕ) (_ : n₀ ≤ n) (h : (g.L n).Has w) (ts : Fin k → Term σ (g.cx n w h).toView T),
      d = fun i => ob (ts i)
  | 0, _, n₀, h₀ => ⟨n₀, Nat.le_refl _, h₀, Fin.elim0, funext fun i => i.elim0⟩
  | k + 1, d, n₀, h₀ => by
      obtain ⟨n₁, h₁, hn₁, ts, e⟩ := exists_obs (fun i => d i.succ) n₀ h₀
      obtain ⟨n₂, hn₂, t, e'⟩ := exists_ob (d 0)
      refine ⟨max n₁ n₂, h₁.trans (Nat.le_max_left _ _), Grow.has_up (Nat.le_max_left _ _) hn₁,
        Fin.cons (t.wk (Grow.cx_inc (Nat.le_max_right _ _) hn₂ _))
          fun i => (ts i).wk (Grow.cx_inc (Nat.le_max_left _ _) hn₁ _), funext fun i => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [e', Fin.cons_zero, ob_wk (Nat.le_max_right _ _)]
      · rw [Fin.cons_succ, ob_wk (Nat.le_max_left _ _)]
        exact congrFun e i

end Canon

end V14
