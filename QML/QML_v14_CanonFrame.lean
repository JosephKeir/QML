import QML.QML_v14_CanonTy
import QML.QML_v14_Compile

/-!
# QML v14 — the canonical frame

As V13's `QML_v13_CanonFrame`.  ⭐**The frame conditions hold by definition**: accessibility is
the moves of the limit tree, which the axioms in force close, as every stage's tree; under D every
world has a successor, the `ν`-witness of the theorem `¬ν⊥` (`Acc.serial`).  The facts the
canonical model needs of the limit are bundled in `Henk`.

The carriers are **keyed by syntactic types**: `Nec w F` holds, for the one type `ν.B` whose
canonical family is `F` (`csem_inj`), the classes of its terms at `w`; `Pos w F` likewise.  `val`
is the object of a term of any type, read along the type (`@` is transparent: an `atm`'s body at
its world).  Two terms have the same object just when they are `≡` (`val_eq_iff`), and every
object of a well-formed type is a term's (`exists_val`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}


/-! ## Terms in a larger context, through their introductions -/

theorem Term.wk_pair {Γ Γ' : Ctx} (h : Γ.Inc Γ') {A B : Ty} (a : Term σ Γ.toView A)
    (b : Term σ Γ.toView B) : (Term.pair a b).wk h = .pair (a.wk h) (b.wk h) :=
  eq_of_heq ((Term.wk_heq h _).trans (Term.pair_heq (Ty.move_id A) (Ty.move_id B)
    (Term.wk_heq h a).symm (Term.wk_heq h b).symm))

theorem Term.wk_atm {Γ Γ' : Ctx} (h : Γ.Inc Γ') {A : Ty} {p : Pos} (ha : Γ.tree.Arrow Γ.focus p)
    (ha' : Γ'.tree.Arrow Γ'.focus p) (u : Term σ (Γ.goto p ha).toView A) :
    (Term.atm p ha u).wk h =
      .atm p ha' (u.wk (Γ := Γ.goto p ha) (Γ' := Γ'.goto p ha') ⟨h.tree, rfl, h.sd⟩) :=
  eq_of_heq ((Term.wk_heq h _).trans (Term.atm_heq rfl (Ty.move_id A) _ _
    (Term.wk_heq (Γ := Γ.goto p ha) (Γ' := Γ'.goto p ha') ⟨h.tree, rfl, h.sd⟩ u).symm))

/-! ## Applications -/

/-- The spine of a family of arguments. -/
def Spine.ofFn {V : View} : {n : ℕ} → (Fin n → Term σ V .base) → Spine σ V n
  | 0, _ => .nil
  | _ + 1, ts => .cons (ts 0) (Spine.ofFn fun i => ts i.succ)

theorem Spine.ofFn_move {V V' : View} {ρ : Pos → Pos} {ν : Root → Name} (h : V.Moves ρ V' ν) :
    ∀ {n : ℕ} (ts : Fin n → Term σ V .base) (g : Func σ V n),
      Func.move h ((Spine.ofFn ts).fill g) =
        (Spine.ofFn fun i => Term.move h (ts i)).fill (Func.move h g)
  | 0, _, _ => rfl
  | _ + 1, ts, g => Spine.ofFn_move h (fun i => ts i.succ) (.eval g (ts 0))

/-- A function symbol applied to terms. -/
def Term.app {V : View} (f : σ.FuncSyms) (ts : Fin (σ.funcArity f) → Term σ V .base) :
    Term σ V .base :=
  .func ((Spine.ofFn ts).fill (.F ⟨f, rfl⟩))

theorem Term.app_wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') (f : σ.FuncSyms)
    (ts : Fin (σ.funcArity f) → Term σ Γ.toView .base) :
    (Term.app f ts).wk h = Term.app f fun i => (ts i).wk h :=
  congrArg Term.func (Spine.ofFn_move h.moves.view ts _)

/-- A relation symbol applied to terms. -/
def WFF.app {Γ : Ctx} (r : σ.RelSyms) (ts : Fin (σ.relArity r) → Term σ Γ.toView .base) :
    WFF σ Γ :=
  .atom ((Spine.ofFn ts).fillR (.R ⟨r, rfl⟩))

section Cong

variable {g : Grow} {S : Set (Hyp σ)}

/-- Provably equal arguments give provably equal applications. -/
theorem Holds.func_cong {Γ : Ctx} (hΓ : Γ.Lim g) :
    ∀ {n : ℕ} (ts ss : Fin n → Term σ Γ.toView .base), (∀ i, Holds g S ⟨Γ, .eq (ts i) (ss i)⟩) →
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
    ∀ {n : ℕ} (ts ss : Fin n → Term σ Γ.toView .base), (∀ i, Holds g S ⟨Γ, .eq (ts i) (ss i)⟩) →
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

/-- ⭐**`goto` holds just when its body does.** -/
theorem Holds.goto_iff {Γ : Ctx} (hΓ : Γ.Lim g) {t : Pos} {ha : Γ.tree.Arrow Γ.focus t}
    {φ : WFF σ (Γ.goto t ha)} : Holds g S ⟨Γ, .goto t ha φ⟩ ↔ Holds g S ⟨Γ.goto t ha, φ⟩ := by
  have hin : Γ.In (Γ.goto t ha) := ⟨.refl _, rfl⟩
  have hin' : (Γ.goto t ha).In Γ := ⟨.refl _, rfl⟩
  constructor
  · intro h
    exact Holds.cut (hΓ.of_in hin') (Proof.in_one hin) (fun x hx => by
      rw [List.mem_singleton.mp hx]; exact h) (.goto_elim (Proof.hyp List.mem_cons_self))
  · intro h
    exact Holds.cut hΓ (Proof.in_one hin') (fun x hx => by
      rw [List.mem_singleton.mp hx]; exact h) (.goto_intro (Proof.hyp List.mem_cons_self))

end Cong

/-! ## What the limit gives -/

/-- ⭐**What the limit gives the canonical model**: consistency, completeness, the witnesses, and
    new positions. -/
structure Henk (g : Grow) (S : Set (Hyp σ)) : Prop where
  cons : Consistent g S
  comp : Complete g S
  ex : ∀ {Δ : Ctx} {T : Ty} {hT : Δ.toView.WfTy T} {ψ : WFF σ (Δ.bind T hT)},
    Holds g S ⟨Δ, .ex T hT ψ⟩ →
    ∃ k, ∃ hx : Δ.In (g.C k), ∀ (T' : Ty) (hT' : (Δ.on _ hx).toView.WfTy T')
      (ψ' : WFF σ ((Δ.on _ hx).bind T' hT')), (WFF.ex T hT ψ).wk (Ctx.inc_on hx) = .ex T' hT' ψ' →
      Holds g S ⟨(Δ.on _ hx).addEntry T' hT', ψ'.instFresh⟩
  opn : ∀ {Δ : Ctx} {y : Addr} {hy : ∃ X, Δ.tree.Wit y X} {ψ : WFF σ (Δ.openW y hy)},
    Holds g S ⟨Δ, .opn y hy ψ⟩ →
    ∃ k, ∃ hx : Δ.In (g.C k), ∀ (y' : Addr) (hy' : ∃ X, (Δ.on _ hx).tree.Wit y' X)
      (ψ' : WFF σ ((Δ.on _ hx).openW y' hy')),
      (WFF.opn y hy ψ).wk (Ctx.inc_on hx) = .opn y' hy' ψ' →
      Holds g S ⟨(Δ.on _ hx).openW y' hy', ψ'⟩
  nu : ∀ {Δ : Ctx} {m : Pos} {hm : Δ.tree.Has m} {ψ : WFF σ (Δ.nu m hm)},
    Holds g S ⟨Δ, (WFF.nu m hm ψ).neg⟩ →
    ∃ k, ∃ hx : Δ.In (g.C k), ∀ (m' : Pos) (hm' : (Δ.on _ hx).tree.Has m')
      (ψ' : WFF σ ((Δ.on _ hx).nu m' hm')), (WFF.nu m hm ψ).wk (Ctx.inc_on hx) = .nu m' hm' ψ' →
      Holds g S ⟨(Δ.on _ hx).nu m' hm', ψ'.neg⟩
  fresh : g.Fresh

/-- ⭐**The Henkin chain's limit has everything.** -/
theorem henk_grow {Γ₀ : Ctx} (s₀ : Stage Γ₀ σ) {e : ℕ → Req σ} (he : Function.Surjective e) :
    Henk (grow s₀ e) (Sinf s₀ e) where
  cons := consistent s₀ e
  comp := complete s₀ e he
  ex h := henk_ex s₀ e he h
  opn h := henk_opn s₀ e he h
  nu h := henk_nu s₀ e he h
  fresh := fresh_pos s₀ e

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)}

/-- The moves of the limit tree. -/
def Acc (g : Grow) (w v : Pos) : Prop := ∃ n, (g.L n).Arrow w v

theorem arrow_of_le {n m : ℕ} (hm : n ≤ m) {w v : Pos} (h : (g.L n).Arrow w v) :
    (g.L m).Arrow w v := (g.mono hm).sk.arrow h

theorem Acc.refl (hT : ModalSys.T = true) (w : g.World) : Acc g w.1 w.1 :=
  w.2.elim fun n h => ⟨n, .refl hT h⟩

theorem Acc.trans (h4 : ModalSys.Four = true) {a b c : Pos} (h₁ : Acc g a b) (h₂ : Acc g b c) :
    Acc g a c := by
  obtain ⟨n, h₁⟩ := h₁
  obtain ⟨m, h₂⟩ := h₂
  exact ⟨max n m, .trans h4 (arrow_of_le (Nat.le_max_left _ _) h₁)
    (arrow_of_le (Nat.le_max_right _ _) h₂)⟩

theorem Acc.symm (hB : ModalSys.B = true) {a b : Pos} (h : Acc g a b) : Acc g b a :=
  h.elim fun n h => ⟨n, .symm hB ((g.C n).thawed _ h.has.2) h⟩

theorem Acc.eucl (h5 : ModalSys.Five = true) {a b c : Pos} (h₁ : Acc g a b) (h₂ : Acc g a c) :
    Acc g b c := by
  obtain ⟨n, h₁⟩ := h₁
  obtain ⟨m, h₂⟩ := h₂
  have h₁' := arrow_of_le (Nat.le_max_left n m) h₁
  exact ⟨max n m, .eucl h5 ((g.C _).thawed _ h₁'.has.2) h₁'
    (arrow_of_le (Nat.le_max_right _ _) h₂)⟩

/-- ⭐**D: every world has a successor**: `¬ν_m ⊥` is a theorem (`Proof.not_nu_bot`), so it
    holds, and its `ν`-witness is a new branch at a later stage. -/
theorem Acc.serial {S : Set (Hyp σ)} (H : Henk g S) (hD : ModalSys.D = true) (w : g.World) :
    ∃ v : g.World, Acc g w.1 v.1 := by
  obtain ⟨p, n, hp⟩ := w
  obtain ⟨k, hx, hk⟩ := H.nu (Holds.thm (Grow.cx_lim hp) (Proof.not_nu_bot hD (g.cx n p hp).here))
  obtain ⟨n', hin, -⟩ := hk p (hx.tree.sk.has _ (g.cx n p hp).here) .bot rfl
  have ha := hin.tree.sk.arrow (Ctx.arrow_nu _ p (hx.tree.sk.has _ (g.cx n p hp).here))
  exact ⟨⟨_, n', ha.has.2⟩, n', ha⟩

theorem Acc.at_stage {w v : Pos} (h : Acc g w v) (n₀ : ℕ) : ∃ n, n₀ ≤ n ∧ (g.L n).Arrow w v :=
  h.elim fun n h => ⟨max n₀ n, Nat.le_max_left _ _, arrow_of_le (Nat.le_max_right _ _) h⟩

/-- Terms at one stage for finitely many objects. -/
structure Reps (g : Grow) (S : Set (Hyp σ)) (w : Pos) {k : ℕ} (T : Ty)
    (d : Fin k → Obj (σ := σ) g S w T) : Type where
  n : ℕ
  h : (g.L n).Has w
  ts : Fin k → Term σ (g.cx n w h).toView T
  eq : d = fun i => ob (ts i)

theorem Reps.nonempty (w : g.World) {k : ℕ} {T : Ty} (d : Fin k → Obj (σ := σ) g S w.1 T) :
    Nonempty (Reps g S w.1 T d) := by
  obtain ⟨n₀, h₀⟩ := w.2
  obtain ⟨n, -, h, ts, e⟩ := exists_obs d n₀ h₀
  exact ⟨⟨n, h, ts, e⟩⟩

/-- The function symbols on objects: applied to terms for them. -/
noncomputable def funcObj (w : g.World) (f : σ.FuncSyms)
    (d : Fin (σ.funcArity f) → Obj (σ := σ) g S w.1 .base) : Obj (σ := σ) g S w.1 .base :=
  ob (Term.app f (Classical.choice (Reps.nonempty w d)).ts)

theorem funcObj_reps (w : g.World) (f : σ.FuncSyms) {n : ℕ} {h : (g.L n).Has w.1}
    (ts : Fin (σ.funcArity f) → Term σ (g.cx n w.1 h).toView .base)
    (r : Reps g S w.1 .base fun i => ob (ts i)) :
    ob (S := S) (Term.app f r.ts) = ob (Term.app f ts) := by
  obtain ⟨m, hm, ss, e⟩ := r
  have l₁ := Nat.le_max_left m n
  have l₂ := Nat.le_max_right m n
  have hk := Grow.has_up l₁ hm
  rw [← ob_wk l₁ (h' := hk), ← ob_wk l₂ (h' := hk), Term.app_wk, Term.app_wk, ob_eq_iff]
  unfold EqAt
  rw [WFF.eqH]
  refine Holds.func_cong (Grow.cx_lim hk) _ _ (fun i => ?_) _
  have := congrFun e i
  rw [← ob_wk l₁ (h' := hk) (ss i), ← ob_wk l₂ (h' := hk) (ts i), ob_eq_iff] at this
  have h' := Holds.map this (Proof.eqH_symm (Proof.hyp List.mem_cons_self))
  rw [WFF.eqH] at h'
  exact h'

theorem funcObj_ob (w : g.World) (f : σ.FuncSyms) {n : ℕ} {h : (g.L n).Has w.1}
    (ts : Fin (σ.funcArity f) → Term σ (g.cx n w.1 h).toView .base) :
    funcObj (S := S) w f (fun i => ob (ts i)) = ob (Term.app f ts) :=
  funcObj_reps w f ts _

/-- **Seriality where D asks for it**: every world has a successor (`Henk.serial`). -/
def Serial (g : Grow) : Prop := ModalSys.D = true → ∀ w : g.World, ∃ v : g.World, Acc g w.1 v.1

theorem _root_.V14.Henk.serial {S : Set (Hyp σ)} (H : Henk g S) : Serial g :=
  fun hD => Acc.serial H hD

variable (g S)

/-- ⭐**The canonical frame**: its arrows are the limit tree's, D's successors its `ν`-witnesses
    (`Serial`). -/
noncomputable def frame (hSer : Serial g) : Frame.{0} σ where
  W := g.World
  R w v := Acc g w.1 v.1
  D w := Obj (σ := σ) g S w.1 .base
  Nec w F := Σ B : {B : Ty // (fun v => SemTy.ofTy (RefMap.cons v (ws₀ g)) w B) = F},
    Obj (σ := σ) g S w.1 (.nu B.1)
  Pos w F := Σ A : {A : Ty // (fun v => SemTy.ofTy (RefMap.cons v (ws₀ g)) v A) = F},
    Obj (σ := σ) g S w.1 (.dia A.1)
  funcInterp f w d := funcObj w f d
  serial := hSer
  refl hT w := Acc.refl hT w
  trans h4 := Acc.trans h4
  symm hB := Acc.symm hB
  eucl h5 := Acc.eucl h5

variable {g S} {hSer : Serial g}

/-- ⭐**The canonical arrows of a kind are a stage's**: finitely many moves, at a common
    stage. -/
theorem relK_stage {k : Kind} {w v : g.World} (h : (frame g S hSer).RelK k w v) :
    ∃ n, (g.L n).ArrowK k w.1 v.1 := by
  cases k with
  | edge => exact h
  | loop =>
      obtain ⟨rfl, n, h⟩ := h
      exact ⟨n, rfl, h⟩
  | conv =>
      obtain ⟨⟨n, h₁⟩, ⟨m, h₂⟩⟩ := h
      exact ⟨max n m, arrow_of_le (Nat.le_max_left _ _) h₁,
        arrow_of_le (Nat.le_max_right _ _) h₂⟩
  | comp =>
      obtain ⟨⟨n, h⟩, u, ⟨m, h₁⟩, ⟨l, h₂⟩⟩ := h
      exact ⟨max n (max m l), arrow_of_le (Nat.le_max_left _ _) h, u.1,
        arrow_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) h₁,
        arrow_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) h₂⟩
  | eucl =>
      obtain ⟨⟨n, h⟩, u, ⟨m, h₁⟩, ⟨l, h₂⟩⟩ := h
      exact ⟨max n (max m l), arrow_of_le (Nat.le_max_left _ _) h, u.1,
        arrow_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) h₁,
        arrow_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) h₂⟩

/-- A canonical lift pair of a kind is a stage's. -/
theorem liftK_stage {k : Kind} {w v : g.World} (h : (frame g S hSer).LiftK k w v) :
    ∃ n, (g.L n).LiftK k w.1 v.1 := by
  cases k with
  | comp => obtain ⟨h4, n, h⟩ := h; exact ⟨n, h4, h⟩
  | eucl => obtain ⟨h5, n, h⟩ := h; exact ⟨n, h5, h⟩
  | edge => exact h.elim
  | loop => exact h.elim
  | conv => exact h.elim

/-- An object of a world of a stage position is one of its own world. -/
theorem dom_eq {n : ℕ} {p : Pos} (hp : (g.L n).Has p) (A : Ty) :
    (frame g S hSer).Dom ⟨p, n, hp⟩ (csem g ⟨p, n, hp⟩ A) =
      (frame g S hSer).Dom (wd g p) (csem g (wd g p) A) := by
  rw [wd_stage hp]

/-- ⭐**The object of a term** of any type: componentwise at products, at its world at `@`. -/
noncomputable def val : (T : Ty) → {n : ℕ} → {w : g.World} → {h : (g.L n).Has w.1} →
    Term σ (g.cx n w.1 h).toView T → (frame g S hSer).Dom w (csem g w T)
  | .base, _, _, _, t => ob t
  | .unit, _, _, _, _ => PUnit.unit
  | .prod A B, _, _, _, .pair a b => (val A a, val B b)
  | .nu B, _, _, _, t => ⟨⟨B, rfl⟩, ob t⟩
  | .at _ A, n, _, _, .atm p ha u =>
      cast (dom_eq (S := S) (hSer := hSer) ha.has.2 A) (val A (w := ⟨p, n, ha.has.2⟩) u)
  | .dia A, _, _, _, t => ⟨⟨A, rfl⟩, ob t⟩

/-- ⭐**Terms have the same object just when they are `≡`.** -/
theorem val_eq_iff : ∀ (T : Ty) {n : ℕ} {w : g.World} {h : (g.L n).Has w.1}
    {t s : Term σ (g.cx n w.1 h).toView T},
    val (S := S) (hSer := hSer) T t = val T s ↔ EqAt g S t s
  | .base, _, _, _, _, _ => ob_eq_iff
  | .unit, _, _, _, _, _ => by
      unfold EqAt
      rw [WFF.eqH]
      exact ⟨fun _ => Holds.top (Grow.cx_lim _), fun _ => rfl⟩
  | .prod A B, _, _, _, .pair a b, .pair c d => by
      unfold EqAt
      rw [WFF.eqH]
      change (val A a, val B b) = (val A c, val B d) ↔ _
      rw [Prod.ext_iff, val_eq_iff A, val_eq_iff B]
      exact Holds.and_iff.symm
  | .nu B, _, w, _, t, s =>
      ⟨fun e => ob_eq_iff.mp (eq_of_heq (Sigma.mk.inj e).2), fun e => by
        change (⟨⟨B, rfl⟩, ob t⟩ : (frame g S hSer).Nec w _) = ⟨⟨B, rfl⟩, ob s⟩
        rw [ob_eq_iff.mpr e]⟩
  | .at _ A, n, _, h, .atm p ha u, .atm _ _ v => by
      unfold EqAt
      rw [WFF.eqH]
      change cast _ (val (n := n) (w := ⟨p, n, ha.has.2⟩) (h := ha.has.2) A u) =
        cast _ (val (n := n) (w := ⟨p, n, ha.has.2⟩) (h := ha.has.2) A v) ↔ _
      rw [cast_inj, val_eq_iff A]
      exact (Holds.goto_iff (Grow.cx_lim h)).symm
  | .dia A, _, w, _, t, s =>
      ⟨fun e => ob_eq_iff.mp (eq_of_heq (Sigma.mk.inj e).2), fun e => by
        change (⟨⟨A, rfl⟩, ob t⟩ : (frame g S hSer).Pos w _) = ⟨⟨A, rfl⟩, ob s⟩
        rw [ob_eq_iff.mpr e]⟩

/-- ⭐**A term's object does not depend on the stage.** -/
theorem val_wk : ∀ (T : Ty) {n m : ℕ} (hm : n ≤ m) {w : g.World} {h : (g.L n).Has w.1}
    {h' : (g.L m).Has w.1} (t : Term σ (g.cx n w.1 h).toView T),
    val (S := S) (hSer := hSer) T (t.wk (Grow.cx_inc hm h h')) = val T t
  | .base, _, _, hm, _, _, _, t => ob_wk hm t
  | .unit, _, _, _, _, _, _, _ => rfl
  | .prod A B, _, _, hm, _, _, _, .pair a b => by
      rw [Term.wk_pair]
      exact Prod.ext (val_wk A hm a) (val_wk B hm b)
  | .nu B, _, _, hm, w, _, _, t => by
      change (⟨⟨B, rfl⟩, ob (t.wk _)⟩ : (frame g S hSer).Nec w _) = ⟨⟨B, rfl⟩, ob t⟩
      rw [ob_wk hm]
  | .at _ A, _, _, hm, _, _, _, .atm p ha u => by
      rw [Term.wk_atm (Grow.cx_inc hm _ _) ha (arrow_of_le hm ha)]
      exact congrArg (cast _) (val_wk A hm (w := ⟨p, _, ha.has.2⟩) (h := ha.has.2) u)
  | .dia A, _, _, hm, w, _, _, t => by
      change (⟨⟨A, rfl⟩, ob (t.wk _)⟩ : (frame g S hSer).Pos w _) = ⟨⟨A, rfl⟩, ob t⟩
      rw [ob_wk hm]

/-- A term of a stage, and its object, at a later stage. -/
theorem val_up {T : Ty} {n : ℕ} {w : g.World} {h : (g.L n).Has w.1}
    (t : Term σ (g.cx n w.1 h).toView T) (n₀ : ℕ) :
    ∃ (m : ℕ) (_ : n₀ ≤ m) (h' : (g.L m).Has w.1) (t' : Term σ (g.cx m w.1 h').toView T),
      val (S := S) (hSer := hSer) T t' = val T t :=
  ⟨max n₀ n, Nat.le_max_left _ _, Grow.has_up (Nat.le_max_right _ _) h, _,
    val_wk T (Nat.le_max_right _ _) t⟩

/-- ⭐**Every object of a well-formed type is a term's.** -/
theorem exists_val (hf : g.Fresh) : ∀ (T : Ty) {n₀ : ℕ} {w : g.World} (_ : (g.L n₀).Has w.1),
    (g.L n₀).WfTy w.1 T → ∀ x : (frame g S hSer).Dom w (csem g w T),
    ∃ (n : ℕ) (h : (g.L n).Has w.1) (t : Term σ (g.cx n w.1 h).toView T), x = val T t
  | .base, _, _, _, _, x => exists_ob x
  | .unit, _, _, hw, _, _ => ⟨_, hw, .unit, rfl⟩
  | .prod A B, n₀, w, hw, hT, (a, b) => by
      cases hT with
      | prod hA hB =>
          obtain ⟨n, h, t, rfl⟩ := exists_val hf A hw hA a
          obtain ⟨m, h', s, rfl⟩ := exists_val hf B hw hB b
          have hk := Grow.has_up (Nat.le_max_left n m) h
          refine ⟨max n m, hk, .pair (t.wk (Grow.cx_inc (Nat.le_max_left _ _) h hk))
            (s.wk (Grow.cx_inc (Nat.le_max_right _ _) h' hk)), ?_⟩
          exact Prod.ext (val_wk A (Nat.le_max_left _ _) t).symm
            (val_wk B (Nat.le_max_right _ _) s).symm
  | .nu B, n₀, w, hw, hT, ⟨⟨B', hB'⟩, q⟩ => by
      obtain ⟨n, h, t, rfl⟩ := exists_ob q
      have e : csem g w (.nu B') = csem g w (.nu B) := congrArg (SemTy.nu w) hB'
      have hs : (g.L (max n n₀)).SuppTy (.nu B') :=
        (g.mono (Nat.le_max_left _ _)).suppTy ((Term.wfTy t).supp (g.C n).good h)
      have hs' : (g.L (max n n₀)).SuppTy (.nu B) :=
        (g.mono (Nat.le_max_right _ _)).suppTy (hT.supp (g.C n₀).good hw)
      obtain rfl : B' = B := by injection csem_inj hf hs hs' e
      exact ⟨n, h, t, rfl⟩
  | .at _ A, n₀, w, hw, hT, x => by
      cases hT with
      | «at» ha hA =>
          obtain ⟨n, h, s, hs⟩ := exists_val hf A ha.has.2 hA (cast (dom_eq ha.has.2 A).symm x)
          have hk := Grow.has_up (Nat.le_max_left n₀ n) hw
          refine ⟨max n₀ n, hk, .atm _ (arrow_of_le (Nat.le_max_left _ _) ha)
            (s.wk (Γ := g.cx n _ h) (Γ' := g.cx (max n₀ n) _ (Grow.has_up
              (Nat.le_max_right _ _) h)) (Grow.cx_inc (Nat.le_max_right _ _) h _)), ?_⟩
          change x = cast _ (val A _)
          rw [val_wk A (Nat.le_max_right _ _) s, ← hs, cast_cast, cast_eq]
  | .dia A, n₀, w, hw, hT, ⟨⟨A', hA'⟩, q⟩ => by
      obtain ⟨n, h, t, rfl⟩ := exists_ob q
      have e : csem g w (.dia A') = csem g w (.dia A) := congrArg (SemTy.dia w) hA'
      have hs : (g.L (max n n₀)).SuppTy (.dia A') :=
        (g.mono (Nat.le_max_left _ _)).suppTy ((Term.wfTy t).supp (g.C n).good h)
      have hs' : (g.L (max n n₀)).SuppTy (.dia A) :=
        (g.mono (Nat.le_max_right _ _)).suppTy (hT.supp (g.C n₀).good hw)
      obtain rfl : A' = A := by injection csem_inj hf hs hs' e
      exact ⟨n, h, t, rfl⟩

end Canon

end V14
