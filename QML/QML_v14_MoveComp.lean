import QML.QML_v14_MoveLaws

/-!
# QML v14 — moving twice is moving once

As V13's `Term.move_move` (in `QML_v13_Move`), with both moves free to rename roots.

* ⭐`Term.move_move`, `WFF.move_move`: two moves in a row are one move, when the composite map
  agrees with the direct one on the tree's positions and roots.  Stated as `HEq` with the target
  free up to equality (as `Term.move_fix`), since a moved term's type is the moved type and the
  formers' targets depend on where things go.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Raw syntax -/

theorem WRef.move_move {ρ ρ' ρ'' : Pos → Pos} {P : Pos → Prop}
    (e : ∀ q, P q → ρ' (ρ q) = ρ'' q) {k : ℕ} :
    ∀ {w : WRef}, w.Supp P k → (w.move ρ).move ρ' = w.move ρ''
  | .free q, hw => congrArg WRef.free (e q hw)
  | .bnd _, _ => rfl

theorem Step.move_move {ρ ρ' ρ'' : Pos → Pos} {P : Pos → Prop}
    (e : ∀ q, P q → ρ' (ρ q) = ρ'' q) :
    ∀ {s : Step}, s.Supp P → (s.move ρ).move ρ' = s.move ρ''
  | .fst, _ => rfl
  | .snd, _ => rfl
  | .app _, hs => congrArg Step.app (e _ hs)
  | .at _, hs => congrArg Step.at (e _ hs)
  | .dia _, hs => congrArg Step.dia (e _ hs)

/-- ⭐**An address moved twice**, the roots renamed twice. -/
theorem Addr.move_move {ρ ρ' ρ'' : Pos → Pos} {ν ν' ν'' : Root → Name} {P : Pos → Prop}
    {Q : Root → Prop} (e : ∀ q, P q → ρ' (ρ q) = ρ'' q)
    (en : ∀ r, Q r → ρ' (ρ r.pos) = ρ'' r.pos ∧ ν' ⟨ρ r.pos, ν r⟩ = ν'' r) :
    ∀ {v : Addr}, v.Supp P Q → (v.move ρ ν).move ρ' ν' = v.move ρ'' ν''
  | .root r, hv => by
      simp only [Addr.move, (en r hv).1, (en r hv).2]
  | .step _ _, hv => by
      simp only [Addr.move, Addr.move_move e en hv.1, Step.move_move e hv.2]

/-- ⭐**A type moved twice.** -/
theorem Ty.move_move {ρ ρ' ρ'' : Pos → Pos} {ν ν' ν'' : Root → Name} {P : Pos → Prop}
    {Q : Root → Prop} (e : ∀ q, P q → ρ' (ρ q) = ρ'' q) :
    ∀ {k : ℕ} {A : Ty}, A.Supp P Q k → (A.move ρ ν).move ρ' ν' = A.move ρ'' ν''
  | _, .base, _ => rfl
  | _, .unit, _ => rfl
  | _, .prod _ _, hA => by
      simp only [Ty.move, Ty.move_move (ν := ν) (ν' := ν') (ν'' := ν'') e hA.1,
        Ty.move_move (ν := ν) (ν' := ν') (ν'' := ν'') e hA.2]
  | k, .nu _, hA => by
      simp only [Ty.move, Ty.move_move (ν := ν) (ν' := ν') (ν'' := ν'') (k := k + 1) e hA]
  | _, .at _ _, hA => by
      simp only [Ty.move, WRef.move_move e hA.1,
        Ty.move_move (ν := ν) (ν' := ν') (ν'' := ν'') e hA.2]
  | k, .dia _, hA => by
      simp only [Ty.move, Ty.move_move (ν := ν) (ν' := ν') (ν'' := ν'') (k := k + 1) e hA]

/-! ## Maps agreeing on a new branch -/

/-- Two maps sending a new branch to new branches compose as the direct one does. -/
theorem upd_comp {L L' : Tree} {ρ ρ' ρ'' : Pos → Pos} (hm : ∀ p, L.Has p → L'.Has (ρ p))
    {c c' c'' : Pos} (hc' : ¬ L'.Has c') (e : ∀ p, L.Has p → ρ' (ρ p) = ρ'' p) (f : Bool) :
    ∀ p, (L.add c f).Has p → upd ρ' c' c'' (upd ρ c c' p) = upd ρ'' c c'' p := fun p hp => by
  by_cases hpc : p = c
  · subst hpc
    rw [upd_self, upd_self, upd_self]
  · have hp' := (Tree.has_add hp).resolve_left hpc
    rw [upd_ne hpc, upd_ne hpc, upd_ne (fun h => hc' (by rw [← h]; exact hm p hp')), e p hp']

/-- The roots of a tree with a new branch, renamed through the updated maps. -/
theorem upd_comp_root {L L' : Tree} {ρ ρ' ρ'' : Pos → Pos} {ν ν' ν'' : Root → Name}
    (hm : ∀ p, L.Has p → L'.Has (ρ p)) {c c' c'' : Pos} (hc : ¬ L.Has c) (hc' : ¬ L'.Has c')
    (e : ∀ p, L.Has p → ρ' (ρ p) = ρ'' p)
    (en : ∀ r, L.HasRoot r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r) (f : Bool) :
    ∀ r, (L.add c f).HasRoot r → upd ρ' c' c'' (upd ρ c c' r.pos) = upd ρ'' c c'' r.pos ∧
      ν' ⟨upd ρ c c' r.pos, ν r⟩ = ν'' r := fun r hr => by
  have hr' := Tree.hasRoot_add hr
  have hne : r.pos ≠ c := fun h => hc (h ▸ hr'.has)
  refine ⟨upd_comp hm hc' e f r.pos ((Tree.le_add hc f).sk.has _ hr'.has), ?_⟩
  rw [upd_ne hne]
  exact en r hr'

/-! ## Terms -/

theorem Term.move_cast_heq {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν)
    {T T' : Ty} (e : T = T') (t : Term σ V T) : HEq (Term.move h (e ▸ t)) (Term.move h t) := by
  subst e
  rfl

mutual
  theorem Func.move_move :
      ∀ {V V' W W' : View} {ρ ρ' ρ'' : Pos → Pos} {ν ν' ν'' : Root → Name}
        (h : V.Moves ρ V' ν) (h' : V'.Moves ρ' W ν') (h'' : V.Moves ρ'' W' ν''), W = W' →
        (∀ p, V.tree.Has p → ρ' (ρ p) = ρ'' p) →
        (∀ r, V.tree.HasRoot r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r) →
        ∀ {n : ℕ} (g : Func σ V n), HEq (Func.move h' (Func.move h g)) (Func.move h'' g)
    | _, _, _, _, _, _, _, _, _, _, _, _, _, eW, _, _, _, .F _ => by subst eW; rfl
    | _, _, _, _, _, _, _, _, _, _, h, h', h'', eW, e, en, _, .eval g t => by
        subst eW
        have h₁ := eq_of_heq (Func.move_move h h' h'' rfl e en g)
        have h₂ := eq_of_heq (Term.move_move h h' h'' rfl e en t)
        simp only [Func.move]
        rw [h₁, h₂]

  /-- ⭐**Moving twice is moving once.** -/
  theorem Term.move_move :
      ∀ {V V' W W' : View} {ρ ρ' ρ'' : Pos → Pos} {ν ν' ν'' : Root → Name}
        (h : V.Moves ρ V' ν) (h' : V'.Moves ρ' W ν') (h'' : V.Moves ρ'' W' ν''), W = W' →
        (∀ p, V.tree.Has p → ρ' (ρ p) = ρ'' p) →
        (∀ r, V.tree.HasRoot r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r) →
        ∀ {T : Ty} (t : Term σ V T), HEq (Term.move h' (Term.move h t)) (Term.move h'' t)
    | V, _, _, _, _, _, _, _, _, _, _, _, _, eW, e, en, _, .var v hv => by
        subst eW
        exact heq_of_eq (Term.var_congr (Addr.move_move e
          (fun r hr => ⟨e _ hr.has, en r hr⟩) (V.good.ref hv.2).1) _ _)
    | _, _, _, _, _, _, _, _, _, _, h, h', h'', eW, e, en, _, .func g => by
        subst eW
        have h₁ := eq_of_heq (Func.move_move h h' h'' rfl e en g)
        simp only [Term.move]
        rw [h₁]
    | _, _, _, _, _, _, _, _, _, _, _, _, _, eW, _, _, _, .unit => by subst eW; rfl
    | _, _, _, _, _, _, _, _, _, _, h, h', h'', eW, e, en, _, .pair t s => by
        subst eW
        exact Term.pair_heq (Ty.move_move e (Term.suppTy t)) (Ty.move_move e (Term.suppTy s))
          (Term.move_move h h' h'' rfl e en t) (Term.move_move h h' h'' rfl e en s)
    | V, V', W, _, ρ, ρ', ρ'', _, _, _, h, h', h'', eW, e, en, _, .nutm (B := B) t => by
        subst eW
        have e' := upd_comp (c := V.c) (c' := V'.c) (c'' := W.c)
          (fun _ => h.tree.has) (V'.not_has_bd V'.focus) e true
        have en' := upd_comp_root (c := V.c) (c' := V'.c) (c'' := W.c) (fun _ => h.tree.has)
          (V.not_has_bd V.focus) (V'.not_has_bd V'.focus) e en true
        simp only [Term.move]
        refine (Term.move_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.nutm_heq ?_ (Term.move_move h.child h'.child h''.child rfl e'
            (fun r hr => (en' r hr).2) t)).trans (Term.cast_heq _ _).symm))
        exact Ty.move_move e' (Term.suppTy t)
    | V, _, _, _, ρ, ρ', ρ'', _, _, _, h, h', h'', eW, e, en, _, .atm t ha u => by
        subst eW
        have et := e t ha.has.2
        simp only [Term.move]
        exact Term.atm_heq et (Ty.move_move e (Term.suppTy (V := V.at t ha.has.2) u)) _ _
          (Term.move_move (V := V.at t ha.has.2) _ _ _ (View.at_congr et _ _) e en u)
    | V, V', W, _, ρ, ρ', ρ'', ν, ν', ν'', h, h', h'', eW, e, en, _,
        .diatm (A := A) x hx hA u => by
        subst eW
        have e' := upd_comp (c := V.c) (c' := V'.c) (c'' := W.c)
          (fun _ => h.tree.has) (V'.not_has_bd V'.focus) e true
        have en' := upd_comp_root (c := V.c) (c' := V'.c) (c'' := W.c) (ν' := ν')
          (fun _ => h.tree.has)
          (V.not_has_bd V.focus) (V'.not_has_bd V'.focus) e en true
        have ex : (x.move ρ ν).move ρ' ν' = x.move ρ'' ν'' :=
          Addr.move_move e (fun r hr => ⟨e _ hr.has, en r hr⟩)
            (hx.elim fun _ hX => (V.good.ref hX.2).1)
        simp only [Term.move]
        refine (Term.move_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.diatm_heq ex ?_ _ _ _ _
            (Term.move_move (V := V.diaBody x hx) _ _ _ (View.diaBody_congr ex _ _)
              (fun p hp => e' p (Tree.has_openW (L := V.child.tree) (y := V.contC x) hp))
              (fun r hr => (en' r (Tree.hasRoot_openW (L := V.child.tree) (y := V.contC x) hr)).2)
              u)).trans
            (Term.cast_heq _ _).symm))
        exact Ty.move_move e' (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u))
end

/-! ## Formulas -/

theorem Rel.move_move :
    ∀ {V V' W W' : View} {ρ ρ' ρ'' : Pos → Pos} {ν ν' ν'' : Root → Name}
      (h : V.Moves ρ V' ν) (h' : V'.Moves ρ' W ν') (h'' : V.Moves ρ'' W' ν''), W = W' →
      (∀ p, V.tree.Has p → ρ' (ρ p) = ρ'' p) →
      (∀ r, V.tree.HasRoot r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r) →
      ∀ {n : ℕ} (r : Rel σ V n), HEq (Rel.move h' (Rel.move h r)) (Rel.move h'' r)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, eW, _, _, _, .R _ => by subst eW; rfl
  | _, _, _, _, _, _, _, _, _, _, h, h', h'', eW, e, en, _, .eval r t => by
      subst eW
      have h₁ := eq_of_heq (Rel.move_move h h' h'' rfl e en r)
      have h₂ := eq_of_heq (Term.move_move h h' h'' rfl e en t)
      simp only [Rel.move]
      rw [h₁, h₂]

/-- Roots of a binder's body, renamed twice: the slot keeps its name. -/
theorem bind_root {Γ Γ' : Ctx} {ρ ρ' ρ'' : Pos → Pos} {ν ν' ν'' : Root → Name} {T : Ty}
    {hT : Γ.toView.WfTy T} (h : Γ.Moves ρ Γ' ν) {L'' : Tree} (h' : Tree.Moves ρ' Γ'.tree L'' ν')
    (h'' : Tree.Moves ρ'' Γ.tree L'' ν'')
    (en : ∀ r, Γ.tree.HasRoot r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r) :
    ∀ r, (Γ.bind T hT).tree.HasRoot r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r := fun r hr => by
  rcases Ctx.hasRoot_bind hr with rfl | hr
  · simp only
    rw [h.view.tree.bnd, h'.bnd, h''.bnd]
  · exact en r hr

/-- ⭐**Moving a formula twice is moving it once.** -/
theorem WFF.move_move :
    ∀ {Γ Γ' Ω Ω' : Ctx} {ρ ρ' ρ'' : Pos → Pos} {ν ν' ν'' : Root → Name}
      (h : Γ.Moves ρ Γ' ν) (h' : Γ'.Moves ρ' Ω ν') (h'' : Γ.Moves ρ'' Ω' ν''), Ω = Ω' →
      (∀ p, Γ.tree.Has p → ρ' (ρ p) = ρ'' p) →
      (∀ r, Γ.tree.HasRoot r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r) →
      ∀ φ : WFF σ Γ, HEq ((φ.move h).move h') (φ.move h'')
  | _, _, _, _, _, _, _, _, _, _, h, h', h'', eΩ, e, en, .atom r => by
      subst eΩ
      simp only [WFF.move]
      rw [eq_of_heq (Rel.move_move h.view h'.view h''.view rfl e en r)]
  | _, _, _, _, _, _, _, _, _, _, h, h', h'', eΩ, e, en, .eq s t => by
      subst eΩ
      simp only [WFF.move]
      rw [eq_of_heq (Term.move_move h.view h'.view h''.view rfl e en s),
        eq_of_heq (Term.move_move h.view h'.view h''.view rfl e en t)]
  | _, _, _, _, _, _, _, _, _, _, _, _, _, eΩ, _, _, .top => by subst eΩ; rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, eΩ, _, _, .bot => by subst eΩ; rfl
  | _, _, _, _, _, _, _, _, _, _, h, h', h'', eΩ, e, en, .and φ ψ => by
      subst eΩ
      simp only [WFF.move]
      rw [eq_of_heq (WFF.move_move h h' h'' rfl e en φ),
        eq_of_heq (WFF.move_move h h' h'' rfl e en ψ)]
  | _, _, _, _, _, _, _, _, _, _, h, h', h'', eΩ, e, en, .or φ ψ => by
      subst eΩ
      simp only [WFF.move]
      rw [eq_of_heq (WFF.move_move h h' h'' rfl e en φ),
        eq_of_heq (WFF.move_move h h' h'' rfl e en ψ)]
  | _, _, _, _, _, _, _, _, _, _, h, h', h'', eΩ, e, en, .imp φ ψ => by
      subst eΩ
      simp only [WFF.move]
      rw [eq_of_heq (WFF.move_move h h' h'' rfl e en φ),
        eq_of_heq (WFF.move_move h h' h'' rfl e en ψ)]
  | Γ, _, _, _, _, _, _, ν, ν', ν'', h, h', h'', eΩ, e, en, .all T hT φ => by
      subst eΩ
      have eT := Ty.move_move (ν := ν) (ν' := ν') (ν'' := ν'') e (hT.supp Γ.good Γ.here)
      simp only [WFF.move]
      exact heq_of_eq (WFF.all_congr eT _ _ ((WFF.move_move _ _ _
        (Ctx.bind_congr eT _ _) (fun p hp => e p ((Tree.sk_modify (Layer.bindF Γ.sd T)
          (fun _ => rfl) Γ.tree Γ.focus).2.has p hp))
        (bind_root h h'.view.tree h''.view.tree en) φ)))
  | Γ, _, _, _, _, _, _, ν, ν', ν'', h, h', h'', eΩ, e, en, .ex T hT φ => by
      subst eΩ
      have eT := Ty.move_move (ν := ν) (ν' := ν') (ν'' := ν'') e (hT.supp Γ.good Γ.here)
      simp only [WFF.move]
      exact heq_of_eq (WFF.ex_congr eT _ _ ((WFF.move_move _ _ _
        (Ctx.bind_congr eT _ _) (fun p hp => e p ((Tree.sk_modify (Layer.bindF Γ.sd T)
          (fun _ => rfl) Γ.tree Γ.focus).2.has p hp))
        (bind_root h h'.view.tree h''.view.tree en) φ)))
  | Γ, Γ', Ω, _, ρ, ρ', ρ'', _, ν', _, h, h', h'', eΩ, e, en, .nu m hm φ => by
      subst eΩ
      have em := e m hm
      have e' := upd_comp (c := Γ.newAt m) (c' := Γ'.newAt (ρ m)) (c'' := Ω.newAt (ρ' (ρ m)))
        (fun _ => h.view.tree.has) (Γ'.toView.not_has_bd _) e false
      have en' := upd_comp_root (c := Γ.newAt m) (c' := Γ'.newAt (ρ m))
        (c'' := Ω.newAt (ρ' (ρ m))) (ν' := ν') (fun _ => h.view.tree.has)
        (Γ.toView.not_has_bd _) (Γ'.toView.not_has_bd _) e en false
      have hc : Ω.newAt (ρ' (ρ m)) = Ω.newAt (ρ'' m) := by rw [em]
      simp only [WFF.move]
      exact heq_of_eq (WFF.nu_congr em _ _ ((WFF.move_move _ _ _
        (Ctx.nu_congr em _ _) (fun p hp => (e' p hp).trans (by rw [hc]))
        (fun r hr => (en' r hr).2) φ)))
  | Γ, _, _, _, _, _, _, _, _, _, h, h', h'', eΩ, e, en, .goto t ha φ => by
      subst eΩ
      have et := e t ha.has.2
      simp only [WFF.move]
      exact heq_of_eq (WFF.goto_congr et _ _
        ((WFF.move_move (Γ := Γ.goto t ha) _ _ _ (Ctx.goto_congr et _ _) e en φ)))
  | Γ, _, _, _, _, _, _, _, _, _, h, h', h'', eΩ, e, en, .opn y hy φ => by
      subst eΩ
      have ey := Addr.move_move e (fun r hr => ⟨e _ hr.has, en r hr⟩)
        (hy.elim fun _ hX => (Γ.good.wit' hX).1)
      simp only [WFF.move]
      exact heq_of_eq (WFF.opn_congr ey _ _
        ((WFF.move_move _ _ _ (Ctx.openW_congr ey _ _)
          (fun p hp => e p (Tree.has_openW hp)) (fun r hr => en r (Tree.hasRoot_openW hr)) φ)))

/-- Weakening twice is weakening once. -/
theorem WFF.wk_wk {Γ Γ' Γ'' : Ctx} (h : Γ.Inc Γ') (h' : Γ'.Inc Γ'') (φ : WFF σ Γ) :
    (φ.wk h).wk h' = φ.wk (h.trans h') :=
  eq_of_heq (WFF.move_move h.moves h'.moves (h.trans h').moves rfl (fun _ _ => rfl)
    (fun _ _ => rfl) φ)

/-! ## Well-formed binder types from the next branch

`Tree.WfTy`'s `ν` and `◇` cases quantify over every fresh branch; the body at the next branch `bd`
alone suffices, moved to any other as `Tree.WfTy.move` does. -/

/-- `ν.B` well formed from its body at the next branch `bd` alone, the body supported in `L`. -/
theorem Tree.WfTy.nu_of_bd {L : Tree} {bd : ℕ} (hg : L.Good bd) {p : Pos} (hp : L.Has p) {B : Ty}
    (hs : B.Supp L.Has L.HasRoot 1) (h : ∀ f, (L.add (bd :: p) f).WfTy p (B.inst 0 (bd :: p))) :
    L.WfTy p (.nu B) := by
  refine .nu fun b' hb' f => ?_
  have hc : ¬ L.Has (bd :: p) := fun h' => hg.freshB (Nat.le_refl _) _ h' List.mem_cons_self
  have hold : ∀ q, L.Has q → upd (fun q => q) (bd :: p) (b' :: p) q = q := fun q hq =>
    upd_ne fun e => hc (e ▸ hq)
  have ih' := (h f).move ((Tree.Moves.of_le (Tree.Le.refl L)).addFreshB hg hb' hp (f := f)
    (f' := f) (fun e => e)) (hg.addB hp (Nat.le_refl _) f) (hg.addF hp hb' f)
    ((Tree.le_add hc f).sk.has _ hp)
  rw [hold p hp, Ty.inst_move, upd_self, Ty.move_congr (ρ' := fun q => q)
    (ν' := fun r => r.name) hold (fun r hr => ⟨hold _ hr.has, rfl⟩) hs, Ty.move_id] at ih'
  exact ih'

/-- `◇A` well formed from its body at the next branch `bd` alone (the body read at the branch). -/
theorem Tree.WfTy.dia_of_bd {L : Tree} {bd : ℕ} (hg : L.Good bd) {p : Pos} (hp : L.Has p) {A : Ty}
    (hs : A.Supp L.Has L.HasRoot 1)
    (h : ∀ f, (L.add (bd :: p) f).WfTy (bd :: p) (A.inst 0 (bd :: p))) : L.WfTy p (.dia A) := by
  refine .dia fun b' hb' f => ?_
  have hc : ¬ L.Has (bd :: p) := fun h' => hg.freshB (Nat.le_refl _) _ h' List.mem_cons_self
  have hold : ∀ q, L.Has q → upd (fun q => q) (bd :: p) (b' :: p) q = q := fun q hq =>
    upd_ne fun e => hc (e ▸ hq)
  have ih' := (h f).move ((Tree.Moves.of_le (Tree.Le.refl L)).addFreshB hg hb' hp (f := f)
    (f' := f) (fun e => e)) (hg.addB hp (Nat.le_refl _) f) (hg.addF hp hb' f)
    ⟨Layer.new f, if_pos rfl⟩
  rw [upd_self, Ty.inst_move, upd_self, Ty.move_congr (ρ' := fun q => q)
    (ν' := fun r => r.name) hold (fun r hr => ⟨hold _ hr.has, rfl⟩) hs, Ty.move_id] at ih'
  exact ih'

end V14
