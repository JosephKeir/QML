import QML.QML_v13_CanonObj
import QML.QML_v13_Full

/-!
# QML v13 — the canonical frame

Spec §5.17.  ⭐**The frame conditions hold by definition**: accessibility is the moves of the limit
tree (`Tree.Arrow`, which the axioms close), and D's successors come from the Henkin construction.
The facts the canonical model needs of the limit are bundled in `Henk`.  `val` is the object of a
term of any type, componentwise at products; two terms have the same object just when they are `≡`
(`val_eq_iff`), and every object is a term's (`exists_val`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- ⭐**What the limit gives the canonical model**: consistency, completeness, and the witnesses. -/
structure Henk (g : Grow) (S : Set (Hyp σ)) : Prop where
  cons : Consistent g S
  comp : Complete g S
  ex : ∀ {Δ : Ctx} {i : ℕ} {hi : i ≤ Δ.past.length} {T : VarType} {ψ : WFF σ (Δ.bindAt i T)},
    Holds g S ⟨Δ, .exAt i hi T ψ⟩ →
    ∃ k, ∃ hx : Δ.In (g.C k), Holds g S
      ⟨(Δ.on _ hx).addEntryAt i (.decl T),
        (ψ.move ((Ctx.inc_on hx).moves.bindAt hi T)).instFreshAt⟩
  optx : ∀ {Δ : Ctx} {y : VarSymb} {hy : ∃ X, Δ.Wit y X} {ψ : WFF σ (Δ.openW y hy)},
    Holds g S ⟨Δ, .optx y hy ψ⟩ →
    ∃ k, ∃ hx : Δ.In (g.C k), ∃ hy' : ∃ X, (Δ.on _ hx).Wit (y.move fun p => p) X,
      Holds g S ⟨(Δ.on _ hx).openW _ hy', ψ.move ((Ctx.inc_on hx).moves.openW y hy hy')⟩
  box : ∀ {Δ : Ctx} {ψ : WFF σ Δ.push}, Holds g S ⟨Δ, (WFF.box ψ).neg⟩ →
    ∃ k, ∃ hx : Δ.In (g.C k), Holds g S
      ⟨(Δ.on _ hx).push, (ψ.move ((Ctx.inc_on hx).moves.push)).neg⟩
  serial : ModalSys.D = true → ∀ {n : ℕ} {p : Pos}, (g.L n).Has p → ∃ k q, (g.L k).Arrow p q
  cover : ∀ {n : ℕ} {p q : Pos} {T U : VarType} (c : Cover (g.L n) p q T U)
    (hp : (g.L n).Has p) (hq : (g.L n).Has q) (t : Term σ ((g.C n).toView.at q hq) U),
    ∃ k, ∃ hk : n ≤ k, ∃ hp' : (g.L k).Has p, ∃ hq' : (g.L k).Has q,
      Holds g S (Cover.fact (Γ := (g.C k).lone p hp') (c.mono (g.mono hk)) hq'
        (Term.wk (V := (g.C n).toView.at q hq) (V' := (g.C k).toView.at q hq')
          ⟨g.mono hk, rfl⟩ t))

/-- ⭐**The Henkin chain's limit has everything.** -/
theorem henk_grow {Γ₀ : Ctx} (s₀ : Stage Γ₀ σ) {e : ℕ → Req σ} (he : Function.Surjective e)
    [Countable σ.FuncSyms] : Henk (grow s₀ e) (Sinf s₀ e) where
  cons := consistent s₀ e
  comp := complete s₀ e he
  ex h := henk_ex s₀ e he h
  optx h := henk_optx s₀ e he h
  box h := henk_box s₀ e he h
  serial hD _ _ hp := henk_serial s₀ e he hD hp
  cover c hp hq t := henk_cover s₀ e he c hp hq t

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)}

/-- The moves of the limit tree. -/
def Acc (g : Grow) (w v : Pos) : Prop := ∃ n, (g.L n).Arrow w v

theorem Acc.at_stage {w v : Pos} (h : Acc g w v) (n₀ : ℕ) : ∃ n, n₀ ≤ n ∧ (g.L n).Arrow w v :=
  h.elim fun n h => ⟨max n₀ n, Nat.le_max_left _ _, (g.mono (Nat.le_max_right _ _)).arrow h⟩

theorem arrow_of_le {n m : ℕ} (hm : n ≤ m) {w v : Pos} (h : (g.L n).Arrow w v) :
    (g.L m).Arrow w v := (g.mono hm).arrow h

/-- Terms at one stage for finitely many objects. -/
structure Reps (g : Grow) (S : Set (Hyp σ)) (w : Pos) {k : ℕ} (T : VarType)
    (d : Fin k → Obj (σ := σ) g S w T) : Type where
  n : ℕ
  h : (g.L n).Has w
  ts : Fin k → Term σ (g.cx n w h).toView T
  eq : d = fun i => ob (ts i)

theorem Reps.nonempty (w : g.World) {k : ℕ} {T : VarType} (d : Fin k → Obj (σ := σ) g S w.1 T) :
    Nonempty (Reps g S w.1 T d) := by
  obtain ⟨n₀, h₀⟩ := w.2
  obtain ⟨n, -, h, ts, e⟩ := exists_obs d n₀ h₀
  exact ⟨⟨n, h, ts, e⟩⟩

/-- The function symbols on objects: applied to terms for them. -/
noncomputable def funcObj (w : g.World) (f : σ.FuncSyms) (d : Fin (σ.funcArity f) →
    Obj (σ := σ) g S w.1 .Var) : Obj (σ := σ) g S w.1 .Var :=
  ob (Term.app f (Classical.choice (Reps.nonempty w d)).ts)

theorem funcObj_reps (w : g.World) (f : σ.FuncSyms) {n : ℕ} {h : (g.L n).Has w.1}
    (ts : Fin (σ.funcArity f) → Term σ (g.cx n w.1 h).toView .Var)
    (r : Reps g S w.1 .Var fun i => ob (ts i)) : ob (S := S) (Term.app f r.ts) = ob (Term.app f
        ts) := by
  obtain ⟨m, hm, ss, e⟩ := r
  have l₁ := Nat.le_max_left m n
  have l₂ := Nat.le_max_right m n
  have hk := Grow.has_up l₁ hm
  rw [← ob_wk l₁ (h' := hk), ← ob_wk l₂ (h' := hk), Term.wk, Term.wk, Term.app_move, Term.app_move,
    ob_eq_iff]
  refine Holds.func_cong (Grow.cx_lim hk) _ _ (fun i => ?_) _
  have := congrFun e i
  rw [← ob_wk l₁ (h' := hk) (ss i), ← ob_wk l₂ (h' := hk) (ts i), ob_eq_iff] at this
  exact Holds.map this (Proof.eqH_symm (Proof.hyp List.mem_cons_self))

theorem funcObj_ob (w : g.World) (f : σ.FuncSyms) {n : ℕ} {h : (g.L n).Has w.1}
    (ts : Fin (σ.funcArity f) → Term σ (g.cx n w.1 h).toView .Var) :
    funcObj (S := S) w f (fun i => ob (ts i)) = ob (Term.app f ts) :=
  funcObj_reps w f ts _

/-- ⭐**The canonical frame.** -/
noncomputable def cframe (H : Henk g S) : Frame.{0} σ where
  W := g.World
  R w v := Acc g w.1 v.1
  D w := Obj (σ := σ) g S w.1 .Var
  Nec A w := Obj (σ := σ) g S w.1 (.VTypeBox A)
  Pos A w := Obj (σ := σ) g S w.1 (.VTypeDia A)
  funcInterp f w d := funcObj w f d
  serial hD w := by
    obtain ⟨n, hn⟩ := w.2
    obtain ⟨k, q, hq⟩ := H.serial hD hn
    exact ⟨⟨q, k, hq.has.2⟩, k, hq⟩
  refl hT w := w.2.elim fun n h => ⟨n, .refl hT h⟩
  trans h4 := fun {_ _ _} ⟨n₁, a⟩ ⟨n₂, b⟩ =>
    ⟨max n₁ n₂, .trans h4 (arrow_of_le (Nat.le_max_left _ _) a)
      (arrow_of_le (Nat.le_max_right _ _) b)⟩
  symm hB := fun {_ _} ⟨n, a⟩ => ⟨n, .symm hB ((g.C n).thawed _ a.has.2) a⟩
  eucl h5 := fun {_ _ _} ⟨n₁, a⟩ ⟨n₂, b⟩ =>
    have a' := arrow_of_le (Nat.le_max_left n₁ n₂) a
    ⟨max n₁ n₂, .eucl h5 ((g.C _).thawed _ a'.has.2) a' (arrow_of_le (Nat.le_max_right _ _) b)⟩

/-- ⭐**The object of a term** of any type. -/
noncomputable def val (H : Henk g S) (w : g.World) : (T : VarType) → {n : ℕ} → {h : (g.L n).Has
    w.1} →
    Term σ (g.cx n w.1 h).toView T → (cframe H).Dom T w
  | .Var, _, _, t => ob t
  | .VTypeOne, _, _, _ => PUnit.unit
  | .VTypeProd A B, _, _, t => (val H w A t.fstT, val H w B t.sndT)
  | .VTypeBox _, _, _, t => ob t
  | .VTypeDia _, _, _, t => ob t

variable {H : Henk g S}

/-- ⭐**Terms have the same object just when they are `≡`.** -/
theorem val_eq_iff (w : g.World) : ∀ (T : VarType) {n : ℕ} {h : (g.L n).Has w.1}
    {t s : Term σ (g.cx n w.1 h).toView T}, val H w T t = val H w T s ↔ EqAt g S t s
  | .Var, _, _, _, _ => ob_eq_iff
  | .VTypeOne, _, _, _, _ => ⟨fun _ => Holds.thm (Grow.cx_lim _) .top_intro, fun _ => rfl⟩
  | .VTypeProd A B, n, h, t, s => by
      have e : ∀ u : Term σ (g.cx n w.1 h).toView (.VTypeProd A B),
          val H w _ u = (val H w A u.fstT, val H w B u.sndT) := fun _ => rfl
      rw [e, e, Prod.ext_iff, val_eq_iff w A, val_eq_iff w B]
      conv_rhs => rw [t.pair_eta, s.pair_eta]
      exact (Holds.and_iff (g := g) (S := S)).symm
  | .VTypeBox _, _, _, _, _ => ob_eq_iff
  | .VTypeDia _, _, _, _, _ => ob_eq_iff

theorem val_wk (w : g.World) : ∀ (T : VarType) {n m : ℕ} (hm : n ≤ m) {h : (g.L n).Has w.1}
    {h' : (g.L m).Has w.1} (t : Term σ (g.cx n w.1 h).toView T),
    val H w T (Term.wk (Grow.cx_inc hm h h').view t) = val H w T t
  | .Var, _, _, hm, _, _, t => ob_wk hm t
  | .VTypeOne, _, _, _, _, _, _ => rfl
  | .VTypeProd A B, _, _, hm, _, _, t => Prod.ext
      ((congrArg (val H w A) (Term.fstT_move _ t)).trans (val_wk w A hm t.fstT))
      ((congrArg (val H w B) (Term.sndT_move _ t)).trans (val_wk w B hm t.sndT))
  | .VTypeBox _, _, _, hm, _, _, t => ob_wk hm t
  | .VTypeDia _, _, _, hm, _, _, t => ob_wk hm t

/-- The same object, by two moves into stages of maps that agree. -/
theorem val_move (w : g.World) (T : VarType) {ρ ρ' : Pos → Pos} {n m : ℕ} {V : View}
    {h : (g.L n).Has w.1} {h' : (g.L m).Has w.1} (hv : V.Moves ρ (g.cx n w.1 h).toView)
    (hv' : V.Moves ρ' (g.cx m w.1 h').toView) (e : ∀ p, V.tree.Has p → ρ p = ρ' p)
    (t : Term σ V T) : val H w T (Term.move hv t) = val H w T (Term.move hv' t) := by
  have hk := Grow.has_up (Nat.le_max_left n m) h
  rw [← val_wk w T (Nat.le_max_left n m) (h' := hk), ← val_wk w T (Nat.le_max_right n m) (h' := hk),
    Term.wk, Term.wk,
    Term.move_move hv (Grow.cx_inc (Nat.le_max_left n m) h hk).view.moves
      (hv.comp (Grow.cx_inc (Nat.le_max_left n m) h hk).view.moves) (fun _ _ => rfl),
    Term.move_move hv' (Grow.cx_inc (Nat.le_max_right n m) h' hk).view.moves
      (hv'.comp (Grow.cx_inc (Nat.le_max_right n m) h' hk).view.moves) (fun _ _ => rfl)]
  exact congrArg _ (Term.move_congr _ _ e t)

/-- ⭐**Every object is a term's.** -/
theorem exists_val (w : g.World) : ∀ (T : VarType) (x : (cframe H).Dom T w),
    ∃ (n : ℕ) (h : (g.L n).Has w.1) (t : Term σ (g.cx n w.1 h).toView T), x = val H w T t
  | .Var, x => exists_ob x
  | .VTypeOne, _ => w.2.elim fun n h => ⟨n, h, .unit, rfl⟩
  | .VTypeProd A B, (a, b) => by
      obtain ⟨n, h, t, rfl⟩ := exists_val w A a
      obtain ⟨m, h', s, rfl⟩ := exists_val w B b
      have hk := Grow.has_up (Nat.le_max_left n m) h
      refine ⟨max n m, hk, .pair (Term.wk (Grow.cx_inc (Nat.le_max_left _ _) h hk).view t)
        (Term.wk (Grow.cx_inc (Nat.le_max_right _ _) h' hk).view s), ?_⟩
      exact Prod.ext (val_wk w A (Nat.le_max_left _ _) t).symm (val_wk w B (Nat.le_max_right _ _)
          s).symm
  | .VTypeBox _, x => exists_ob x
  | .VTypeDia _, x => exists_ob x

end Canon

end V13
