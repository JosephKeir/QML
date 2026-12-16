import QML.QML_v14_CanonFrame

/-!
# QML v14 — the canonical `ν`-objects

As V13's `QML_v13_CanonNec`.  A `ν`-object's value at a successor `v` (`Canon.ev`) is its term's
body with the new branch sent to `v` (`Term.graft`, `ν`-elimination's move), at a stage with the
arrow.  It does not depend on the term chosen (`≡` grafts: `Proof.Raw.eqH_graft`) or the stage
(`Term.graft_wk`).  ⭐`Canon.ev_inj`: objects with the same values are the same, by `henk_nu` — a
witness of `¬≡` is a new branch, a successor where the values differ.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Moves that agree -/

/-- The identity move of a view. -/
theorem View.movesId (W : View) : W.Moves (fun p => p) W (fun r => r.name) :=
  ⟨rfl, Tree.Moves.of_le (Tree.Le.refl _)⟩

/-- ⭐**Two moves agreeing on the tree move a term alike.** -/
theorem Term.move_agree {V W : View} {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} (N : V.Moves ρ W ν)
    (N' : V.Moves ρ' W ν') (e : ∀ p, V.tree.Has p → ρ p = ρ' p)
    (en : ∀ r, V.tree.HasRoot r → ν r = ν' r) {T : Ty} (t : Term σ V T) :
    HEq (Term.move N t) (Term.move N' t) :=
  (Term.move_fix W.movesId rfl (fun _ _ => rfl) (Term.move N t)).symm.trans
    (Term.move_move N W.movesId N' rfl e en t)

/-! ## Grafting -/

/-- ⭐**A `ν`-term's value one move away**: its body, the new branch sent there. -/
def Term.graft {V : View} {B : Ty} (t : Term σ V (.nu B)) {l : Pos}
    (ha : V.tree.Arrow V.focus l) : Term σ V (B.inst 0 l) :=
  Ty.inst_c_move (V := V) (show B.Supp _ _ 1 from (Term.wfTy t).supp V.good V.here) l ▸
    Term.move (V.graftMoves ha) t.nuBody

theorem Term.graft_heq {V : View} {B : Ty} (t : Term σ V (.nu B)) {l : Pos}
    (ha : V.tree.Arrow V.focus l) : HEq (t.graft ha) (Term.move (V.graftMoves ha) t.nuBody) :=
  Term.cast_heq _ _

/-- ⭐**`≡` grafts**: `ν`-elimination. -/
def Proof.Raw.eqH_graft {Γ : Ctx} {H : List (Hyp σ)} {B : Ty} {t t' : Term σ Γ.toView (.nu B)}
    {l : Pos} (ha : Γ.tree.Arrow Γ.focus l) (p : Proof.Raw σ Γ H (WFF.eqH (.nu B) t t')) :
    Proof.Raw σ Γ H (WFF.eqH (B.inst 0 l) (t.graft ha) (t'.graft ha)) :=
  have P := Proof.Raw.nu_elim ha (φ := WFF.eqH (B.inst 0 Γ.toView.c)
    (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
      (Tree.le_add_thaw _ _) t.nuBody)
    (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
      (Tree.le_add_thaw _ _) t'.nuBody))
    (Proof.Raw.cast (by rw [WFF.eqH]) p)
  have side : ∀ s : Term σ Γ.toView (.nu B),
      HEq (Term.move (Γ.nuE Γ.focus Γ.here ha).view
          (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
            (Tree.le_add_thaw _ _) s.nuBody))
        (s.graft ha) := fun s =>
    (Term.move_heq _ (Ty.move_id _).symm (Term.wkTo_heq _ _ _)).trans
      ((Term.move_move _ _ (Γ.toView.graftMoves ha) rfl (fun _ _ => rfl) (fun _ _ => rfl)
        _).trans (Term.graft_heq s ha).symm)
  Proof.Raw.cast ((WFF.eqH_move _ _ _ _).trans (eq_of_heq (WFF.eqH_heq rfl
    (Ty.inst_c_move (V := Γ.toView) (show B.Supp _ _ 1 from (Term.wfTy t).supp Γ.good Γ.here) l)
    (side t) (side t')))) P

/-- ⭐**Grafting does not depend on the context**: in a larger one, the same graft. -/
theorem Term.graft_wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') {B : Ty} (t : Term σ Γ.toView (.nu B))
    {l : Pos} (ha : Γ.tree.Arrow Γ.focus l) (ha' : Γ'.tree.Arrow Γ'.focus l) :
    (t.wk h).graft ha' = (t.graft ha).wk h := by
  have hB : B.Supp Γ.tree.Has Γ.tree.HasRoot 1 := (Term.wfTy t).supp Γ.good Γ.here
  have N : Γ.toView.child.Moves (upd (fun q => q) Γ.toView.c l) Γ'.toView (fun r => r.name) :=
    ⟨h.focus.trans (Γ.toView.graftMoves ha).focus,
      (Γ.toView.graftMoves ha).tree.comp h.moves.view.tree⟩
  refine eq_of_heq (((Term.graft_heq _ ha').trans ?_).trans (Term.wk_heq h _).symm)
  have e₁ : B.inst 0 Γ'.toView.c =
      (B.inst 0 Γ.toView.c).move (upd (fun q => q) Γ.toView.c Γ'.toView.c) (fun r => r.name) :=
    (Ty.inst_c_move hB _).symm
  refine (Term.move_heq _ e₁ ((Term.nuBody_heq (Ty.move_id B).symm (Term.wk_heq h t)).trans
    (Term.nuBody_move _ t))).trans ?_
  refine (Term.move_move _ _ N rfl (fun p hp => ?_) (fun _ _ => rfl) _).trans ?_
  · by_cases e : p = Γ.toView.c
    · subst e
      simp only [upd_self]
    · rw [upd_ne e, upd_ne e]
      exact upd_ne fun e' => Γ'.toView.not_has_bd _ (e' ▸ h.tree.sk.has _
        ((Tree.has_add hp).resolve_left e))
  · refine HEq.symm ((Term.move_heq _ (Ty.inst_c_move hB l).symm (Term.graft_heq t ha)).trans ?_)
    exact Term.move_move (Γ.toView.graftMoves ha) h.moves.view N rfl (fun _ _ => rfl)
      (fun _ _ => rfl) _

/-- ⭐**A `ν`-body moved to a successor in a larger context is a graft.** -/
theorem Term.graft_of_move {Γ Γ' : Ctx} (h : Γ.Inc Γ') {B : Ty} (t : Term σ Γ.toView (.nu B))
    {l : Pos} (ha' : Γ'.tree.Arrow Γ'.focus l) {ρ : Pos → Pos} {ν : Root → Name}
    (N : Γ.toView.child.Moves ρ Γ'.toView ν)
    (e : ∀ p, Γ.toView.child.tree.Has p → ρ p = upd (fun q => q) Γ.toView.c l p)
    (en : ∀ r, Γ.toView.child.tree.HasRoot r → ν r = r.name) :
    HEq (Term.move N t.nuBody) ((t.wk h).graft ha') := by
  have hB : B.Supp Γ.tree.Has Γ.tree.HasRoot 1 := (Term.wfTy t).supp Γ.good Γ.here
  have e₁ : B.inst 0 Γ'.toView.c =
      (B.inst 0 Γ.toView.c).move (upd (fun q => q) Γ.toView.c Γ'.toView.c) (fun r => r.name) :=
    (Ty.inst_c_move hB _).symm
  refine HEq.symm ((Term.graft_heq _ ha').trans ?_)
  refine (Term.move_heq _ e₁ ((Term.nuBody_heq (Ty.move_id B).symm (Term.wk_heq h t)).trans
    (Term.nuBody_move _ t))).trans ?_
  refine Term.move_move _ _ N rfl (fun p hp => ?_) (fun r hr => (en r hr).symm) _
  rw [e p hp]
  by_cases e : p = Γ.toView.c
  · subst e
    simp only [upd_self]
  · rw [upd_ne e, upd_ne e]
    exact upd_ne fun e' => Γ'.toView.not_has_bd _ (e' ▸ h.tree.sk.has _
      ((Tree.has_add hp).resolve_left e))

/-- `ν`'s move into a larger context, its new branch sent to a successor there. -/
theorem Ctx.nuE_inc {Γ Γ' : Ctx} (h : Γ.Inc Γ') {l : Pos} (ha : Γ'.tree.Arrow Γ'.focus l) :
    (Γ.nu Γ.focus Γ.here).Moves (upd (fun p => p) (Γ.newAt Γ.focus) l) Γ' (fun r => r.name) := by
  refine ⟨⟨?_, (Tree.Moves.of_le h.tree).graft Γ.good Γ.here (h.focus ▸ ha)
    (fun _ => Γ'.thawed l ha.has.2)⟩, h.sd⟩
  change Γ'.focus = upd (fun p => p) (Γ.newAt Γ.focus) l Γ.focus
  rw [upd_ne (Γ.toView.ne_newAt Γ.here Γ.focus), h.focus]

/-- `ν_m`'s move into a larger context, its new branch sent to a successor of `m` there. -/
theorem Ctx.nuE_inc_at {Γ Γ' : Ctx} (h : Γ.Inc Γ') {m : Pos} (hm : Γ.tree.Has m) {l : Pos}
    (ha : Γ'.tree.Arrow m l) :
    (Γ.nu m hm).Moves (upd (fun p => p) (Γ.newAt m) l) Γ' (fun r => r.name) := by
  refine ⟨⟨?_, (Tree.Moves.of_le h.tree).graft Γ.good hm ha
    (fun _ => Γ'.thawed l ha.has.2)⟩, h.sd⟩
  change Γ'.focus = upd (fun p => p) (Γ.newAt m) l Γ.focus
  rw [upd_ne (Γ.toView.ne_newAt Γ.here m), h.focus]

/-- ⭐**The lift, then `ν`'s move at `t`, is `ν`'s move at the focus.** -/
theorem WFF.move_liftE_nuE {Γ Γ' : Ctx} (h : Γ.Inc Γ') {t : Pos} (ht : Γ.tree.Has t)
    (ha : (Γ.nu t ht).tree.Arrow Γ.focus (Γ.newAt t)) {l : Pos} (hl : Γ'.tree.Arrow t l)
    (hl' : Γ'.tree.Arrow Γ'.focus l) (φ : WFF σ (Γ.nu Γ.focus Γ.here)) :
    (φ.move (Γ.liftE Γ.focus Γ.here ht ha)).move (Ctx.nuE_inc_at h ht hl) =
      φ.move (Ctx.nuE_inc h hl') :=
  eq_of_heq (WFF.move_move _ _ _ rfl (fun p hp => by
    by_cases e : p = Γ.newAt Γ.focus
    · subst e
      simp only [upd_self]
    · have hp' : Γ.tree.Has p := (Tree.has_add hp).resolve_left e
      rw [upd_ne e, upd_ne e, upd_ne (Γ.toView.ne_newAt hp' t)]) (fun _ _ => rfl) φ)

/-- ⭐**`≡`'s `ν`-body, moved to a successor, is `≡` of the grafts.** -/
theorem WFF.eqH_nu_move {Γ Γ' : Ctx} (h : Γ.Inc Γ') {B : Ty} (t s : Term σ Γ.toView (.nu B))
    {l : Pos} (ha : Γ'.tree.Arrow Γ'.focus l) :
    (WFF.eqH (B.inst 0 Γ.toView.c)
      (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
        (Tree.le_add_thaw _ _) t.nuBody)
      (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
        (Tree.le_add_thaw _ _) s.nuBody)).move (Ctx.nuE_inc h ha) =
    WFF.eqH (B.inst 0 l) ((t.wk h).graft ha) ((s.wk h).graft ha) := by
  have hB : B.Supp Γ.tree.Has Γ.tree.HasRoot 1 := (Term.wfTy t).supp Γ.good Γ.here
  have N : Γ.toView.child.Moves (upd (fun q => q) Γ.toView.c l) Γ'.toView (fun r => r.name) :=
    ⟨(Ctx.nuE_inc h ha).view.focus,
      (Tree.Moves.of_le (Tree.le_add_thaw _ _)).comp (Ctx.nuE_inc h ha).view.tree⟩
  have side : ∀ u : Term σ Γ.toView (.nu B),
      HEq (Term.move (Ctx.nuE_inc h ha).view
          (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
            (Tree.le_add_thaw _ _) u.nuBody))
        ((u.wk h).graft ha) := fun u =>
    (Term.move_heq _ (Ty.move_id _).symm (Term.wkTo_heq _ _ _)).trans
      ((Term.move_move _ _ N rfl (fun _ _ => rfl) (fun _ _ => rfl) _).trans
        (Term.graft_of_move h u ha N (fun _ _ => rfl) (fun _ _ => rfl)))
  exact (WFF.eqH_move _ _ _ _).trans
    (eq_of_heq (WFF.eqH_heq rfl (Ty.inst_c_move (V := Γ.toView) hB l) (side t) (side s)))

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)} {hSer : Serial g}

/-! ## Values of `ν`-objects -/

/-- A type opened at a world means the family at it. -/
theorem csem_inst (w v : g.World) (B : Ty) :
    csem g w (B.inst 0 v.1) = SemTy.ofTy (RefMap.cons v (ws₀ g)) w B := by
  change SemTy.ofTy (ws₀ g) w (B.inst 0 v.1) = _
  rw [← Ty.instW_free, SemTy.ofTy_instW_zero]
  change SemTy.ofTy (RefMap.cons (wd g v.1) (ws₀ g)) w B = _
  rw [wd_world]

/-- A `ν`-object's grafts at one successor have the same object, whatever its term and stage. -/
theorem val_graft {B : Ty} {w : g.World} {v : Pos} {n n' : ℕ} {h : (g.L n).Has w.1}
    {h' : (g.L n').Has w.1} (t : Term σ (g.cx n w.1 h).toView (.nu B))
    (t' : Term σ (g.cx n' w.1 h').toView (.nu B)) (ha : (g.L n).Arrow w.1 v)
    (ha' : (g.L n').Arrow w.1 v) (e : ob (S := S) t = ob t') :
    val (S := S) (hSer := hSer) _ (t.graft ha) = val _ (t'.graft ha') := by
  have l₁ := Nat.le_max_left n n'
  have l₂ := Nat.le_max_right n n'
  have hk := Grow.has_up l₁ h
  rw [← val_wk _ l₁ (h' := hk), ← val_wk _ l₂ (h' := hk),
    ← Term.graft_wk (Grow.cx_inc l₁ h hk) t ha (arrow_of_le l₁ ha),
    ← Term.graft_wk (Grow.cx_inc l₂ h' hk) t' ha' (arrow_of_le l₂ ha'), val_eq_iff]
  rw [← ob_wk l₁ (h' := hk), ← ob_wk l₂ (h' := hk), ob_eq_iff] at e
  exact e.map (Proof.Raw.eqH_graft _ (Proof.Raw.hyp List.mem_cons_self))

/-- Terms for a `ν`-object at a stage with a move to `v`. -/
structure NuRep (w : g.World) {B : Ty} (q : Obj (σ := σ) g S w.1 (.nu B)) (v : Pos) : Type where
  n : ℕ
  h : (g.L n).Has w.1
  t : Term σ (g.cx n w.1 h).toView (.nu B)
  eq : q = ob t
  ha : (g.L n).Arrow w.1 v

theorem NuRep.nonempty (w : g.World) {B : Ty} (q : Obj (σ := σ) g S w.1 (.nu B)) {v : Pos}
    (hv : Acc g w.1 v) : Nonempty (NuRep w q v) := by
  obtain ⟨n₀, h₀, t₀, rfl⟩ := exists_ob q
  obtain ⟨n, hn, ha⟩ := hv.at_stage n₀
  exact ⟨⟨n, Grow.has_up hn h₀, _, (ob_wk hn t₀).symm, ha⟩⟩

/-- ⭐**A `ν`-object's value at a successor**: its term's graft there. -/
noncomputable def ev {w : g.World} {F : g.World → SemTy g.World} (x : (frame g S hSer).Nec w F)
    (v : g.World) (hv : Acc g w.1 v.1) : (frame g S hSer).Dom w (F v) :=
  let r := Classical.choice (NuRep.nonempty w x.2 hv)
  cast (congrArg ((frame g S hSer).Dom w) ((csem_inst w v x.1.1).trans (congrFun x.1.2 v)))
    (val (S := S) (hSer := hSer) _ (r.t.graft r.ha))

/-- ⭐**The value of a term's `ν`-object** is its graft's. -/
theorem ev_val {w : g.World} {B : Ty} {F : g.World → SemTy g.World}
    (hB : (fun v => SemTy.ofTy (RefMap.cons v (ws₀ g)) w B) = F)
    {n : ℕ} {h : (g.L n).Has w.1} (t : Term σ (g.cx n w.1 h).toView (.nu B)) (v : g.World)
    (hv : Acc g w.1 v.1) (ha : (g.L n).Arrow w.1 v.1) :
    ev (S := S) (hSer := hSer) (⟨⟨B, hB⟩, ob t⟩ : (frame g S hSer).Nec w F) v hv =
      cast (congrArg ((frame g S hSer).Dom w) ((csem_inst w v B).trans (congrFun hB v)))
        (val (S := S) (hSer := hSer) _ (t.graft ha)) := by
  unfold ev
  exact congrArg (cast _) (val_graft _ _ _ _
    (Classical.choice (NuRep.nonempty (S := S) w (ob t) hv)).eq.symm)

/-- ⭐**A witness of `¬ν`**: a new branch `l`, a successor at every later stage, where the body,
    moved there, fails (`henk_nu`). -/
theorem nu_witness (H : Henk g S) {n : ℕ} {w : Pos} {h : (g.L n).Has w}
    {ψ : WFF σ ((g.cx n w h).nu w h)}
    (h₂ : Holds g S ⟨g.cx n w h, (WFF.nu (Γ := g.cx n w h) w h ψ).neg⟩) :
    ∃ (l : Pos) (N₀ : ℕ), ∀ N, N₀ ≤ N → ∃ (hn : n ≤ N) (hw : (g.L N).Has w)
      (ha : (g.L N).Arrow w l),
      Holds g S ⟨g.cx N w hw, (ψ.move (Ctx.nuE_inc (Grow.cx_inc hn h hw) ha)).neg⟩ := by
  obtain ⟨k, hx, hk⟩ := H.nu h₂
  have h₃ := hk _ _ _ rfl
  obtain ⟨N₀, hN₀⟩ := h₃.lim
  refine ⟨((g.cx n w h).on (g.C k) hx).newAt w, max N₀ n, fun N hN => ?_⟩
  have hn : n ≤ N := (Nat.le_max_right _ _).trans hN
  have hN' := hN₀.up ((Nat.le_max_left _ _).trans hN)
  have hw := Grow.has_up hn h
  have h₄ : Holds g S ⟨g.cx _ w hw, _⟩ := (Holds.wk_iff (Ctx.inc_on hN') (Grow.cx_lim hw)).mpr h₃
  have ha := hN'.tree.sk.arrow (Ctx.arrow_nu _ _ _)
  refine ⟨hn, hw, ha, ?_⟩
  rw [← eq_of_heq (WFF.move_move ((Ctx.inc_on hx).moves.nu _ _) (Ctx.inc_on hN').moves _ rfl
    (fun _ _ => rfl) (fun _ _ => rfl) _)]
  exact h₄

/-- ⭐**A witness of `¬ν_m`**, at any held `m`: a new branch `l` of `m`, a successor at every
    later stage, where the body, moved there, fails (`henk_nu`). -/
theorem nu_witness_at (H : Henk g S) {n : ℕ} {w m : Pos} {h : (g.L n).Has w}
    {hm : (g.cx n w h).tree.Has m} {ψ : WFF σ ((g.cx n w h).nu m hm)}
    (h₂ : Holds g S ⟨g.cx n w h, (WFF.nu (Γ := g.cx n w h) m hm ψ).neg⟩) :
    ∃ (l : Pos) (N₀ : ℕ), ∀ N, N₀ ≤ N → ∃ (hn : n ≤ N) (hw : (g.L N).Has w)
      (ha : (g.L N).Arrow m l),
      Holds g S ⟨g.cx N w hw, (ψ.move (Ctx.nuE_inc_at (Grow.cx_inc hn h hw) hm ha)).neg⟩ := by
  obtain ⟨k, hx, hk⟩ := H.nu h₂
  have h₃ := hk _ _ _ rfl
  obtain ⟨N₀, hN₀⟩ := h₃.lim
  refine ⟨((g.cx n w h).on (g.C k) hx).newAt m, max N₀ n, fun N hN => ?_⟩
  have hn : n ≤ N := (Nat.le_max_right _ _).trans hN
  have hN' := hN₀.up ((Nat.le_max_left _ _).trans hN)
  have hw := Grow.has_up hn h
  have h₄ : Holds g S ⟨g.cx _ w hw, _⟩ := (Holds.wk_iff (Ctx.inc_on hN') (Grow.cx_lim hw)).mpr h₃
  have ha := hN'.tree.sk.arrow (Ctx.arrow_nu _ _ _)
  refine ⟨hn, hw, ha, ?_⟩
  rw [← eq_of_heq (WFF.move_move ((Ctx.inc_on hx).moves.nu _ _) (Ctx.inc_on hN').moves _ rfl
    (fun _ _ => rfl) (fun _ _ => rfl) _)]
  exact h₄

/-- ⭐**`≡` at `ν` from `≡` of the grafts**, by `henk_nu`: a witness of `¬≡` is a new branch. -/
theorem eqAt_nu (H : Henk g S) {n : ℕ} {w : Pos} {h : (g.L n).Has w} {B : Ty}
    (t s : Term σ (g.cx n w h).toView (.nu B))
    (hv : ∀ (N : ℕ) (hn : n ≤ N) (hN : (g.L N).Has w) (l : Pos) (ha : (g.L N).Arrow w l),
      EqAt g S ((t.wk (Grow.cx_inc hn h hN)).graft ha)
        ((s.wk (Grow.cx_inc hn h hN)).graft ha)) :
    EqAt g S t s := by
  refine (H.comp _ (Grow.cx_lim h) (WFF.eqH (.nu B) t s)).resolve_right fun h₂ => ?_
  rw [WFF.eqH] at h₂
  obtain ⟨l, N₀, hf⟩ := nu_witness H h₂
  obtain ⟨hn, hw, ha, h₅⟩ := hf N₀ le_rfl
  rw [WFF.eqH_nu_move (Grow.cx_inc hn h hw) t s ha] at h₅
  exact Holds.not_both H.cons (hv _ hn hw _ ha) h₅

/-- ⭐**`ν`-objects with the same values are the same.** -/
theorem ev_inj (H : Henk g S) {w : g.World} {F : g.World → SemTy g.World}
    {a b : (frame g S hSer).Nec w F} (e : ∀ v hv, ev a v hv = ev b v hv) : a = b := by
  obtain ⟨⟨B, hB⟩, qa⟩ := a
  obtain ⟨⟨B', hB'⟩, qb⟩ := b
  obtain ⟨n, h, t, s, rfl, rfl⟩ := exists_ob₂ qa qb
  obtain rfl : B = B' := by
    have hs : (g.L n).SuppTy (.nu B) := (Term.wfTy t).supp (g.C n).good h
    have hs' : (g.L n).SuppTy (.nu B') := (Term.wfTy s).supp (g.C n).good h
    have e' : csem g w (.nu B) = csem g w (.nu B') := congrArg (SemTy.nu w) (hB.trans hB'.symm)
    injection csem_inj H.fresh hs hs' e'
  refine congrArg (fun q => (⟨⟨B, hB⟩, q⟩ : (frame g S hSer).Nec w F))
    (ob_eq_iff.mpr (eqAt_nu H t s fun N hn hN l ha => ?_))
  have e' := e ⟨l, N, ha.has.2⟩ ⟨N, ha⟩
  rw [← ob_wk hn (h' := hN) t, ← ob_wk hn (h' := hN) s, ev_val hB _ _ _ ha,
    ev_val hB _ _ _ ha, cast_inj, val_eq_iff] at e'
  exact e'

/-- ⭐**Injectivity of the canonical value map** (plan §7.2j): one value in common is `≡` of the
    grafts at a stage with the arrow, and the injectivity rule gives `≡`. -/
theorem ev_injK (H : Henk g S) {k : Kind} (hs : ModalSys.inj .box k = true) {w v : g.World}
    (hk : (frame g S hSer).RelK k w v) {F : g.World → SemTy g.World}
    {a b : (frame g S hSer).Nec w F} (e : ev a v hk.rel = ev b v hk.rel) : a = b := by
  obtain ⟨⟨B, hB⟩, qa⟩ := a
  obtain ⟨⟨B', hB'⟩, qb⟩ := b
  obtain ⟨n, h, t, s, rfl, rfl⟩ := exists_ob₂ qa qb
  obtain rfl : B = B' := by
    have hs₁ : (g.L n).SuppTy (.nu B) := (Term.wfTy t).supp (g.C n).good h
    have hs₂ : (g.L n).SuppTy (.nu B') := (Term.wfTy s).supp (g.C n).good h
    have e' : csem g w (.nu B) = csem g w (.nu B') := congrArg (SemTy.nu w) (hB.trans hB'.symm)
    injection csem_inj H.fresh hs₁ hs₂ e'
  obtain ⟨N₀, hK⟩ := relK_stage hk
  have hn : n ≤ max n N₀ := Nat.le_max_left _ _
  have hN : (g.L (max n N₀)).Has w.1 := (g.mono hn).sk.has _ h
  have hK' : (g.L (max n N₀)).ArrowK k w.1 v.1 := (g.mono (Nat.le_max_right _ _)).sk.arrowK hK
  have ha := hK'.arrow
  refine congrArg (fun q => (⟨⟨B, hB⟩, q⟩ : (frame g S hSer).Nec w F)) ?_
  have e' := e
  rw [← ob_wk hn (h' := hN) t, ← ob_wk hn (h' := hN) s, ev_val hB _ _ _ ha,
    ev_val hB _ _ _ ha, cast_inj, val_eq_iff] at e'
  rw [← ob_wk hn (h' := hN) t, ← ob_wk hn (h' := hN) s]
  refine ob_eq_iff.mpr ?_
  unfold EqAt at e' ⊢
  have hpre : Holds g S ⟨g.cx _ w.1 hN, (WFF.eqHNu (t.wk (Grow.cx_inc hn h hN))
      (s.wk (Grow.cx_inc hn h hN))).move ((g.cx _ w.1 hN).nuE _ (g.cx _ w.1 hN).here ha)⟩ := by
    rw [WFF.eqH_nu_move (Ctx.Inc.refl _) _ _ ha, Term.wk_self, Term.wk_self]
    exact e'
  exact Holds.map hpre (.law (.box hs hK' _ _) (Proof.Raw.hyp List.mem_cons_self))

/-- ⭐**The lift law's premise from `≡` of the grafts** at every successor of `v`, by
    `henk_nu` at `v`: a witness of its failure is a new branch of `v`, one of the focus's. -/
theorem holds_liftB (H : Henk g S) {n : ℕ} {w v : Pos} {h : (g.L n).Has w} {k : Kind}
    (hK : (g.L n).LiftK k w v) {B : Ty} (t s : Term σ (g.cx n w h).toView (.nu B))
    (hv : ∀ (N : ℕ) (hn : n ≤ N) (hN : (g.L N).Has w) (l : Pos), (g.L N).Arrow v l →
      ∀ ha : (g.L N).Arrow w l, EqAt g S ((t.wk (Grow.cx_inc hn h hN)).graft ha)
        ((s.wk (Grow.cx_inc hn h hN)).graft ha)) :
    Holds g S ⟨g.cx n w h, .nu (Γ := g.cx n w h) v hK.has ((WFF.eqHNu t s).move
      ((g.cx n w h).liftE _ (g.cx n w h).here hK.has ((g.cx n w h).liftArrow hK)))⟩ := by
  refine (H.comp _ (Grow.cx_lim h) _).resolve_right fun h₂ => ?_
  obtain ⟨l, N₀, hf⟩ := nu_witness_at H h₂
  obtain ⟨hn, hw, ha, h₅⟩ := hf N₀ le_rfl
  have haw : (g.L N₀).Arrow w l :=
    Tree.LiftK.succ ((g.cx N₀ w hw).thawed _ hw) ((g.mono hn).sk.liftK hK) ha
  rw [WFF.move_liftE_nuE (Grow.cx_inc hn h hw) hK.has ((g.cx n w h).liftArrow hK) ha haw,
    WFF.eqH_nu_move (Grow.cx_inc hn h hw) t s haw] at h₅
  exact Holds.not_both H.cons (hv _ hn hw _ ha haw) h₅

/-- ⭐**Injectivity of the canonical lift of necessary objects** (plan §7.2j): the same values at
    every successor of `v` give the lift law's premise, and the law gives `≡`. -/
theorem ev_liftK (H : Henk g S) {k : Kind} (hs : ModalSys.inj .box k = true) {w v : g.World}
    (hk : (frame g S hSer).LiftK k w v) {F : g.World → SemTy g.World}
    {a b : (frame g S hSer).Nec w F}
    (e : ∀ u (hu : (frame g S hSer).R v u), ev a u (hk.succ hu) = ev b u (hk.succ hu)) :
    a = b := by
  obtain ⟨⟨B, hB⟩, qa⟩ := a
  obtain ⟨⟨B', hB'⟩, qb⟩ := b
  obtain ⟨n, h, t, s, rfl, rfl⟩ := exists_ob₂ qa qb
  obtain rfl : B = B' := by
    have hs₁ : (g.L n).SuppTy (.nu B) := (Term.wfTy t).supp (g.C n).good h
    have hs₂ : (g.L n).SuppTy (.nu B') := (Term.wfTy s).supp (g.C n).good h
    have e' : csem g w (.nu B) = csem g w (.nu B') := congrArg (SemTy.nu w) (hB.trans hB'.symm)
    injection csem_inj H.fresh hs₁ hs₂ e'
  obtain ⟨N₀, hK⟩ := liftK_stage hk
  have hn : n ≤ max n N₀ := Nat.le_max_left _ _
  have hN : (g.L (max n N₀)).Has w.1 := (g.mono hn).sk.has _ h
  have hK' : (g.L (max n N₀)).LiftK k w.1 v.1 := (g.mono (Nat.le_max_right _ _)).sk.liftK hK
  refine congrArg (fun q => (⟨⟨B, hB⟩, q⟩ : (frame g S hSer).Nec w F)) ?_
  rw [← ob_wk hn (h' := hN) t, ← ob_wk hn (h' := hN) s]
  refine ob_eq_iff.mpr ?_
  unfold EqAt
  refine Holds.map (holds_liftB H hK' _ _ fun N hn' hN' l hvl ha => ?_)
    (.law (.liftB hs hK' _ _) (Proof.Raw.hyp List.mem_cons_self))
  have e' := e ⟨l, N, ha.has.2⟩ ⟨N, hvl⟩
  rw [← ob_wk (hn.trans hn') (h' := hN') t, ← ob_wk (hn.trans hn') (h' := hN') s,
    ev_val hB _ _ _ ha, ev_val hB _ _ _ ha, cast_inj, val_eq_iff] at e'
  rw [Term.wk_wk, Term.wk_wk]
  exact e'

end Canon

end V14
