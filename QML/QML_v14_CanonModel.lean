import QML.QML_v14_CanonPos

/-!
# QML v14 — the canonical model

As V13's `QML_v13_CanonFrame` (the model part).  A relation symbol holds of objects just when its
atom holds of terms for them (`Canon.relObj_ob`, by `Holds.rel_cong`); with the `ν`-values
(`Canon.ev`) and the possible objects' extents and contents (`Canon.posExt`, `Canon.cont`), this is
⭐`Canon.model`, the canonical model.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

theorem Spine.ofFn_moveR {V V' : View} {ρ : Pos → Pos} {ν : Root → Name} (h : V.Moves ρ V' ν) :
    ∀ {n : ℕ} (ts : Fin n → Term σ V .base) (r : Rel σ V n),
      Rel.move h ((Spine.ofFn ts).fillR r) =
        (Spine.ofFn fun i => Term.move h (ts i)).fillR (Rel.move h r)
  | 0, _, _ => rfl
  | _ + 1, ts, r => Spine.ofFn_moveR h (fun i => ts i.succ) (.eval r (ts 0))

theorem WFF.app_wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') (r : σ.RelSyms)
    (ts : Fin (σ.relArity r) → Term σ Γ.toView .base) :
    (WFF.app r ts).wk h = WFF.app r fun i => (ts i).wk h :=
  congrArg WFF.atom (Spine.ofFn_moveR h.moves.view ts _)

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)}

/-- Atoms of terms for the same objects hold together. -/
theorem rel_iff (r : σ.RelSyms) {w : Pos} {n m : ℕ} {h : (g.L n).Has w} {h' : (g.L m).Has w}
    (ts : Fin (σ.relArity r) → Term σ (g.cx n w h).toView .base)
    (ss : Fin (σ.relArity r) → Term σ (g.cx m w h').toView .base)
    (e : (fun i => ob (S := S) (ts i)) = fun i => ob (ss i)) :
    Holds g S ⟨g.cx n w h, WFF.app r ts⟩ ↔ Holds g S ⟨g.cx m w h', WFF.app r ss⟩ := by
  have l₁ := Nat.le_max_left n m
  have l₂ := Nat.le_max_right n m
  have hk := Grow.has_up l₁ h
  rw [← Holds.wk_iff (Grow.cx_inc l₁ h hk) (Grow.cx_lim hk),
    ← Holds.wk_iff (Grow.cx_inc l₂ h' hk) (Grow.cx_lim hk), WFF.app_wk, WFF.app_wk]
  have eqs : ∀ (a b : Fin (σ.relArity r) → Obj (σ := σ) g S w .base)
      (us : Fin (σ.relArity r) → Term σ (g.cx (max n m) w hk).toView .base)
      (vs : Fin (σ.relArity r) → Term σ (g.cx (max n m) w hk).toView .base),
      a = b → (∀ i, a i = ob (us i)) → (∀ i, b i = ob (vs i)) →
        ∀ i, Holds g S ⟨g.cx (max n m) w hk, .eq (us i) (vs i)⟩ := fun a b us vs e ea eb i => by
    have k := (ea i).symm.trans ((congrFun e i).trans (eb i))
    rw [ob_eq_iff] at k
    unfold EqAt at k
    rw [WFF.eqH] at k
    exact k
  have ea : ∀ i, ob (S := S) (ts i) = ob ((ts i).wk (Grow.cx_inc l₁ h hk)) := fun i =>
    (ob_wk l₁ _).symm
  have eb : ∀ i, ob (S := S) (ss i) = ob ((ss i).wk (Grow.cx_inc l₂ h' hk)) := fun i =>
    (ob_wk l₂ _).symm
  exact ⟨Holds.rel_cong _ _ (eqs _ _ _ _ e ea eb) _,
    Holds.rel_cong _ _ (eqs _ _ _ _ e.symm eb ea) _⟩

/-- The relation symbols on objects: their atoms of terms for them. -/
noncomputable def relObj (w : g.World) (r : σ.RelSyms)
    (d : Fin (σ.relArity r) → Obj (σ := σ) g S w.1 .base) : Prop :=
  Holds g S ⟨g.cx _ w.1 (Classical.choice (Reps.nonempty w d)).h,
    WFF.app r (Classical.choice (Reps.nonempty w d)).ts⟩

/-- ⭐**A relation symbol holds of objects just when its atom of terms for them holds.** -/
theorem relObj_ob (w : g.World) (r : σ.RelSyms) {n : ℕ} {h : (g.L n).Has w.1}
    (ts : Fin (σ.relArity r) → Term σ (g.cx n w.1 h).toView .base) :
    relObj (S := S) w r (fun i => ob (ts i)) ↔ Holds g S ⟨g.cx n w.1 h, WFF.app r ts⟩ :=
  rel_iff r _ ts (Classical.choice (Reps.nonempty w _)).eq.symm

variable (g S) in
/-- ⭐**The canonical model**. -/
noncomputable def model (H : Henk g S) (hSer : Serial g) : Model.{0} σ where
  frame := frame g S hSer
  relInterp r w d := relObj w r d
  funcInterp f w d := funcObj w f d
  ev x v hv := ev x v hv
  ev_inj h := ev_inj H h
  ext x v := posExt g S x.2 v.1
  ext_R := @fun _ _ _ _ h => posExt_acc h
  cont x v h := cont H x v h
  pos_inj hE hV := pos_inj H hE hV
  ev_injK := fun hs hk e => ev_injK H hs hk e
  cont_injK := fun hs hk hp hq e => cont_injK H hs hk hp hq e
  ev_liftK := fun hs hk e => ev_liftK H hs hk e
  cont_liftK := fun hs hk hE hV => cont_liftK H hs hk hE hV

end Canon

end V14
