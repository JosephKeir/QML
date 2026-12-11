import QML.QML_v14_SemMove
import QML.QML_v14_MoveWFF

/-!
# QML v14 — moved terms and formulas mean the same

If `η'` gives each image position the world `η` gives the original, and each renamed root the
original's object (`Env.Along` on the tree), then a moved term has the original's value
(`Term.interp_move`) and a moved formula the original's truth (`sat_move`).

The map passes into every former with the environments: a new branch sent to the same world on
both sides (`Env.Along.push`), a binder's slot given the same object (`Env.Along.set`).  The casts
`Term.move` makes at the introductions that close are invisible to values (`Term.interp_cast`).
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

namespace Env.Along

variable {ρ : Pos → Pos} {ν : Root → Name} {P P' : Pos → Prop} {Q Q' : Root → Prop}
  {η η' : Env M}

theorem mono (h : Along ρ ν P Q η η') (hP : ∀ q, P' q → P q) (hQ : ∀ r, Q' r → Q r) :
    Along ρ ν P' Q' η η' :=
  ⟨fun q hq => h.world q (hP q hq), fun r hr => h.root r (hQ r hr)⟩

/-- A moved address of depth 0 has the original's value, whatever the bound worlds. -/
theorem get0 (h : Along ρ ν P Q η η') {b b' : ℕ → M.frame.W} {v : Addr} (hv : v.Supp P Q 0) :
    η'.get b' (v.move ρ ν) = η.get b v := by
  rw [Env.get_move h b' hv]
  exact Env.get_congr (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _)) hv

/-- A moved closed type has the original's meaning. -/
theorem sem0 (h : Along ρ ν P Q η η') {w : M.frame.W} {T : Ty} (hT : T.Supp P Q 0) :
    η'.sem w (T.move ρ ν) = η.sem w T := by
  change η'.semTy η'.ρ₀ w (T.move ρ ν) = η.semTy η.ρ₀ w T
  rw [Env.semTy_move h η'.ρ₀ w hT]
  exact Env.semTy_congr (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _)) hT

/-- A moved family (one bound world) has the original's meaning. -/
theorem semTy1 (h : Along ρ ν P Q η η') (v w : M.frame.W) {T : Ty} (hT : T.Supp P Q 1) :
    η'.semTy (Bnd.cons v η'.ρ₀) w (T.move ρ ν) = η.semTy (Bnd.cons v η.ρ₀) w T := by
  rw [Env.semTy_move h _ w hT]
  exact Env.semTy_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun i hi => by
    cases i with
    | zero => rfl
    | succ i => exact absurd hi (by omega)) hT

/-- ⭐**Into a new branch**, sent to the same world on both sides. -/
theorem push {L L' : Tree} (h : Along ρ ν L.Has L.HasRoot η η') {c c' : Pos} (hc : ¬ L.Has c)
    (hc' : ¬ L'.Has c') (hm : ∀ q, L.Has q → L'.Has (ρ q)) (f : Bool) (v : M.frame.W) :
    Along (upd ρ c c') ν (L.add c f).Has (L.add c f).HasRoot (η.push c v) (η'.push c' v) := by
  have hne : ∀ q, L.Has q → ρ q ≠ c' := fun q hq (e : ρ q = c') => hc' (e ▸ hm q hq)
  have hold : ∀ q, L.Has q → upd ρ c c' q = ρ q := fun q hq =>
    upd_ne fun (e : q = c) => hc (e ▸ hq)
  refine ⟨fun q hq => ?_, fun r hr => ?_⟩
  · rcases Tree.has_add hq with e | hq
    · subst e
      change (if upd ρ q c' q = c' then v else _) = (if q = q then v else _)
      rw [upd_self, if_pos rfl, if_pos rfl]
    · simp only [Env.push]
      rw [hold q hq, if_neg (hne q hq), if_neg (fun (e : q = c) => hc (e ▸ hq))]
      exact h.world q hq
  · have hr := Tree.hasRoot_add hr
    simp only [Env.push]
    rw [hold _ hr.has, if_neg (hne _ hr.has), if_neg (fun (e : r.pos = c) => hc (e ▸ hr.has))]
    exact h.root r hr

/-- ⭐**Under a binder**, the slot given the same object on both sides. -/
theorem set {Γ Γ' : Ctx} (hm : Γ.Moves ρ Γ' ν) (h : Along ρ ν Γ.tree.Has Γ.tree.HasRoot η η')
    (T : Ty) (hT : Γ.toView.WfTy T) (o : M.frame.Obj) :
    Along ρ ν (Γ.bind T hT).tree.Has (Γ.bind T hT).tree.HasRoot
      (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o) (η'.set ⟨Γ'.focus, .bnd Γ'.sd⟩ o) := by
  refine ⟨fun q hq => h.world q ?_, fun r hr => ?_⟩
  · exact (Tree.sk_modify (Layer.bindF Γ.sd T) (fun _ => rfl) _ _).2.has q hq
  · simp only [Env.set]
    rcases Ctx.hasRoot_bind hr with rfl | hr
    · rw [if_pos rfl, if_pos]
      rw [hm.view.tree.bnd, hm.view.focus, hm.sd]
    · have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ r := fun e =>
        Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ.tree) _ (e ▸ hr)
      rw [if_neg (Ne.symm hne), if_neg]
      · exact h.root r hr
      · intro e
        have h' := hm.view.tree.hasRoot hr
        rw [e] at h'
        exact Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ'.tree) _ h'

end Env.Along

/-- A cast of a term's type changes nothing of its value. -/
theorem Term.interp_cast {η : Env M} {V : View} {T T' : Ty} (e : T = T') (t : Term σ V T) :
    Term.interp η (e ▸ t : Term σ V T') = Term.interp η t := by
  subst e
  rfl

/-! ## Moved terms have the original's values -/

mutual
  theorem Func.interp_move {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν)
      {η η' : Env M}
      (hη : Env.Along ρ ν V.tree.Has V.tree.HasRoot η η') :
      ∀ {n : ℕ} (g : Func σ V n), Func.interp η' (Func.move h g) = Func.interp η g
    | _, .F f => by
        simp only [Func.move, Func.interp]
        rw [h.focus, hη.world _ V.here]
    | _, .eval g t => by
        simp only [Func.move, Func.interp, Func.interp_move h hη g, Term.interp_move h hη t]

  /-- ⭐**A moved term has the original's value.** -/
  theorem Term.interp_move {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν)
      {η η' : Env M}
      (hη : Env.Along ρ ν V.tree.Has V.tree.HasRoot η η') :
      ∀ {T : Ty} (t : Term σ V T), Term.interp η' (Term.move h t) = Term.interp η t
    | _, .var v hv => by
        simp only [Term.move, Term.interp]
        exact hη.get0 (V.good.ref hv.2).1
    | _, .func f => by simp only [Term.move, Term.interp, Func.interp_move h hη f]
    | _, .unit => by
        simp only [Term.move, Term.interp]
        rw [h.focus, hη.world _ V.here]
    | _, .pair s t => by
        simp only [Term.move, Term.interp, Term.interp_move h hη s, Term.interp_move h hη t]
    | _, .nutm (B := B) t => by
        simp only [Term.move]
        rw [Term.interp_cast]
        simp only [Term.interp]
        rw [h.focus, hη.world _ V.here]
        congr 1
        · funext v _
          rw [h.close (Term.suppTy t)]
          exact hη.semTy1 v _ (Tree.suppTy_abst_add (Term.suppTy t))
        · funext v
          exact Term.interp_move h.child
            (hη.push (V.not_has_bd _) (V'.not_has_bd _) (fun _ => h.tree.has) true v) t
    | _, .atm t ha u => by
        simp only [Term.move, Term.interp]
        rw [Term.interp_move (h.at t ha.has.2 _) hη u, h.focus, hη.world _ V.here]
    | _, .opm y hy _ u => by
        have hs : V.tree.SuppAddr y := hy.elim fun _ hX => (V.good.wit' hX).1
        simp only [Term.move, Term.interp]
        rw [Term.interp_move (h.openW y hy _)
          (hη.mono (fun _ => Tree.has_openW) (fun _ => Tree.hasRoot_openW)) u, hη.get0 hs]
    | _, .diatm (A := A) x hx _ u => by
        have hp := fun v => hη.push (V.not_has_bd V.focus) (V'.not_has_bd V'.focus)
          (fun _ => h.tree.has) true v
        have hy : V.child.tree.SuppAddr (V.contC x) :=
          hx.elim fun _ hX => (V.child.good.wit' (View.wit_contC hX)).1
        simp only [Term.move]
        rw [Term.interp_cast]
        simp only [Term.interp]
        rw [h.focus, hη.world _ V.here]
        congr 1
        · funext v _
          rw [h.close (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u))]
          exact hη.semTy1 v v
            (Tree.suppTy_abst_add (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u)))
        · funext v
          rw [← hx.elim fun _ hX => h.contC_move hX, (hp v).get0 hy]
        · funext v
          exact Term.interp_move _ ((hp v).mono
            (fun _ h => Tree.has_openW (L := V.child.tree) (y := V.contC x) h)
            (fun _ h => Tree.hasRoot_openW (L := V.child.tree) (y := V.contC x) h)) u
end

theorem Rel.interp_move {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν)
      {η η' : Env M}
    (hη : Env.Along ρ ν V.tree.Has V.tree.HasRoot η η') :
    ∀ {n : ℕ} (r : Rel σ V n), Rel.interp η' (Rel.move h r) = Rel.interp η r
  | _, .R r => by
      simp only [Rel.move, Rel.interp]
      rw [h.focus, hη.world _ V.here]
  | _, .eval r t => by
      simp only [Rel.move, Rel.interp, Rel.interp_move h hη r, Term.interp_move h hη t]

/-! ## Moved formulas have the original's truth -/

/-- ⭐**A moved formula has the original's truth.** -/
theorem sat_move : ∀ {Γ : Ctx} {ρ : Pos → Pos} {ν : Root → Name} {Γ' : Ctx}
    (h : Γ.Moves ρ Γ' ν) (φ : WFF σ Γ) {η η' : Env M},
    Env.Along ρ ν Γ.tree.Has Γ.tree.HasRoot η η' → (sat η' (WFF.move h φ) ↔ sat η φ)
  | _, _, _, _, h, .atom r, _, _, hη => by
      simp only [WFF.move, sat, Rel.interp_move h.view hη r]
  | _, _, _, _, h, .eq s t, _, _, hη => by
      simp only [WFF.move, sat, Term.interp_move h.view hη s, Term.interp_move h.view hη t]
  | _, _, _, _, _, .top, _, _, _ => Iff.rfl
  | _, _, _, _, _, .bot, _, _, _ => Iff.rfl
  | _, _, _, _, h, .and φ ψ, _, _, hη => and_congr (sat_move h φ hη) (sat_move h ψ hη)
  | _, _, _, _, h, .or φ ψ, _, _, hη => or_congr (sat_move h φ hη) (sat_move h ψ hη)
  | _, _, _, _, h, .imp φ ψ, _, _, hη => imp_congr (sat_move h φ hη) (sat_move h ψ hη)
  | Γ, _, _, Γ', h, .all T hT φ, η, η', hη => by
      have hs := hT.supp Γ.good Γ.here
      have hw : η'.world Γ'.focus = η.world Γ.focus := by
        rw [h.view.focus]; exact hη.world _ Γ.here
      simp only [WFF.move, sat]
      rw [hw, hη.sem0 hs]
      exact forall_congr' fun _ => sat_move _ φ (hη.set h T hT _)
  | Γ, _, _, Γ', h, .ex T hT φ, η, η', hη => by
      have hs := hT.supp Γ.good Γ.here
      have hw : η'.world Γ'.focus = η.world Γ.focus := by
        rw [h.view.focus]; exact hη.world _ Γ.here
      simp only [WFF.move, sat]
      rw [hw, hη.sem0 hs]
      exact exists_congr fun _ => sat_move _ φ (hη.set h T hT _)
  | Γ, _, _, Γ', h, .nu m hm φ, _, _, hη => by
      simp only [WFF.move, sat]
      rw [hη.world _ hm]
      exact forall_congr' fun v => imp_congr Iff.rfl (sat_move _ φ
        (hη.push (Γ.toView.not_has_bd _) (Γ'.toView.not_has_bd _) (fun _ => h.has) false v))
  | _, _, _, _, h, .goto _ _ φ, _, _, hη => by
      simp only [WFF.move, sat]
      exact sat_move _ φ hη
  | Γ, _, _, _, h, .opn y hy φ, _, _, hη => by
      have hs : Γ.tree.SuppAddr y := hy.elim fun _ hX => (Γ.good.wit' hX).1
      simp only [WFF.move, sat]
      rw [hη.get0 hs]
      exact and_congr Iff.rfl
        (sat_move _ φ (hη.mono (fun _ => Tree.has_openW) (fun _ => Tree.hasRoot_openW)))

end V14
