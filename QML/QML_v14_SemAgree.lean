import QML.QML_v14_SemTyping

/-!
# QML v14 — agreement: meaning depends only on what is mentioned

* ⭐**Congruence under support** (`Env.semTy_congr`, `Env.get_congr`): environments that agree on
  the positions and roots a type or address mentions, and bound worlds that agree below its depth,
  give it the same meaning.
* ⭐**Closing** (`Env.semTy_abst`): a body closed over a fresh branch means, at `v`, what the body
  means with the branch sent to `v`.  This is what ties `nutm`'s and `diatm`'s families to their
  bodies.
* ⭐**Agreement on a tree** (`Env.Agree`): terms and formulas over the tree have the same values
  and truth in environments that agree on its positions and roots (`Term.interp_agree`,
  `sat_agree`).
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Congruence under support -/

namespace Env

theorem wsem_congr {P : Pos → Prop} {k : ℕ} {η η' : Env M} {ρ ρ' : ℕ → M.frame.W}
    (hw : ∀ q, P q → η.world q = η'.world q) (hρ : ∀ i, i < k → ρ i = ρ' i) :
    ∀ {w : WRef}, w.Supp P k → η.wsem ρ w = η'.wsem ρ' w
  | .free q, h => hw q h
  | .bnd i, h => hρ i h

theorem stepObj_congr {ws ws' : WRef → M.frame.W} (o : M.frame.Obj) :
    ∀ (s : Step), (∀ u, (s = .app u ∨ s = .dia u) → ws u = ws' u) →
      M.stepObj ws o s = M.stepObj ws' o s
  | .app u, h => by
      have e := h u (Or.inl rfl)
      calc M.stepObj ws o (.app u) = M.stepObj (fun _ => ws u) o (.app u) := by
            obtain ⟨w, S, x⟩ := o; cases S <;> rfl
        _ = M.stepObj (fun _ => ws' u) o (.app u) := by rw [e]
        _ = M.stepObj ws' o (.app u) := by obtain ⟨w, S, x⟩ := o; cases S <;> rfl
  | .dia u, h => by
      have e := h u (Or.inr rfl)
      calc M.stepObj ws o (.dia u) = M.stepObj (fun _ => ws u) o (.dia u) := by
            obtain ⟨w, S, x⟩ := o; cases S <;> rfl
        _ = M.stepObj (fun _ => ws' u) o (.dia u) := by rw [e]
        _ = M.stepObj ws' o (.dia u) := by obtain ⟨w, S, x⟩ := o; cases S <;> rfl
  | .fst, _ => by obtain ⟨w, S, x⟩ := o; cases S <;> rfl
  | .snd, _ => by obtain ⟨w, S, x⟩ := o; cases S <;> rfl
  | .at _, _ => by obtain ⟨w, S, x⟩ := o; cases S <;> rfl
  | .opn, _ => by obtain ⟨w, S, x⟩ := o; cases S <;> rfl

/-- ⭐**An address's value depends only on what it mentions.** -/
theorem get_congr {P : Pos → Prop} {Q : Root → Prop} {k : ℕ} {η η' : Env M}
    {ρ ρ' : ℕ → M.frame.W} (hw : ∀ q, P q → η.world q = η'.world q)
    (hr : ∀ r, Q r → η.root r = η'.root r) (hρ : ∀ i, i < k → ρ i = ρ' i) :
    ∀ {v : Addr}, v.Supp P Q k → η.get ρ v = η'.get ρ' v
  | .root r, h => hr r h
  | .step v s, h => by
      simp only [get, get_congr hw hr hρ h.1]
      congr 1
      funext o
      refine stepObj_congr o s fun u hu => ?_
      rcases hu with rfl | rfl
      · exact wsem_congr hw hρ h.2
      · exact wsem_congr hw hρ h.2

/-- ⭐**A type's meaning depends only on what it mentions.** -/
theorem semTy_congr {P : Pos → Prop} {Q : Root → Prop} {η η' : Env M}
    (hw : ∀ q, P q → η.world q = η'.world q) (hr : ∀ r, Q r → η.root r = η'.root r) :
    ∀ {k : ℕ} {ρ ρ' : ℕ → M.frame.W} {A : Ty}, (∀ i, i < k → ρ i = ρ' i) → A.Supp P Q k →
      η.semTy ρ A = η'.semTy ρ' A
  | _, _, _, .base, _, _ => rfl
  | _, _, _, .unit, _, _ => rfl
  | _, _, _, .prod _ _, hρ, h => by
      simp only [semTy, semTy_congr hw hr hρ h.1, semTy_congr hw hr hρ h.2]
  | k, ρ, ρ', .nu B, hρ, h => by
      simp only [semTy]
      congr 1
      funext v
      refine semTy_congr hw hr (k := k + 1) (fun i hi => ?_) h
      cases i with
      | zero => rfl
      | succ i => exact hρ i (Nat.lt_of_succ_lt_succ hi)
  | _, _, _, .at _ _, hρ, h => by
      simp only [semTy, wsem_congr hw hρ h.1, semTy_congr hw hr hρ h.2]
  | _, _, _, .opn _ _, hρ, h => by
      simp only [semTy, get_congr hw hr hρ h.1, semTy_congr hw hr hρ h.2]
  | k, ρ, ρ', .dia A, hρ, h => by
      simp only [semTy]
      congr 1
      funext v
      refine semTy_congr hw hr (k := k + 1) (fun i hi => ?_) h
      cases i with
      | zero => rfl
      | succ i => exact hρ i (Nat.lt_of_succ_lt_succ hi)

/-- ⭐**Closing**: a closed type `B` in an environment sending `c` to `v` means what `B` closed
    over `c` means at `v`, in any environment agreeing elsewhere on what `B` mentions. -/
theorem semTy_abst {P : Pos → Prop} {Q : Root → Prop} {η η' : Env M} {c : Pos} {v : M.frame.W}
    (hc : η'.world c = v) (hw : ∀ q, q ≠ c → P q → η.world q = η'.world q)
    (hr : ∀ r, Q r → η.root r = η'.root r) (ρ : ℕ → M.frame.W) {B : Ty} (hB : B.Supp P Q 0) :
    η'.semTy ρ B = η.semTy (Bnd.cons v ρ) (B.abst 0 c) := by
  conv_lhs => rw [← Ty.inst_abst 0 c B]
  rw [semTy_inst, Bnd.ins_zero, hc]
  exact (semTy_congr (fun q hq => hw q hq.1 hq.2) hr (fun _ _ => rfl)
    (Ty.Supp.abst (Nat.le_refl 0) hB)).symm

end Env

/-! ## Agreement on a tree -/

/-- ⭐**Environments agreeing on a tree**: on its positions' worlds and its roots' objects. -/
structure Env.Agree (L : Tree) (η η' : Env M) : Prop where
  world : ∀ q, L.Has q → η.world q = η'.world q
  root : ∀ r, L.HasRoot r → η.root r = η'.root r

namespace Env.Agree

theorem refl (L : Tree) (η : Env M) : Env.Agree L η η := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Agreement on a tree with no more positions or roots. -/
theorem mono {L L' : Tree} {η η' : Env M} (h : Env.Agree L η η') (hh : ∀ q, L'.Has q → L.Has q)
    (hr : ∀ r, L'.HasRoot r → L.HasRoot r) : Env.Agree L' η η' :=
  ⟨fun q hq => h.world q (hh q hq), fun r hr' => h.root r (hr r hr')⟩

/-- A type supported by the tree has one meaning. -/
theorem sem {L : Tree} {η η' : Env M} (h : Env.Agree L η η') {T : Ty} (hT : L.SuppTy T) :
    η.sem T = η'.sem T :=
  Env.semTy_congr h.world h.root (fun _ h => absurd h (Nat.not_lt_zero _)) hT

/-- An address supported by the tree has one value. -/
theorem get {L : Tree} {η η' : Env M} (h : Env.Agree L η η') {v : Addr} (hv : L.SuppAddr v) :
    η.get η.ρ₀ v = η'.get η'.ρ₀ v :=
  Env.get_congr h.world h.root (fun _ h => absurd h (Nat.not_lt_zero _)) hv

end Env.Agree

theorem Tree.hasRoot_openW {L : Tree} {y : Addr} {r : Root} (h : (L.openW y).HasRoot r) :
    L.HasRoot r := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U, ?_⟩
  unfold Tree.openW at hU
  split at hU
  · rcases Tree.entry_modify hU with hU | ⟨ℓ, hℓ, e, hU⟩
    · exact hU
    · rw [Tree.entry_eq, e, hℓ]
      rw [Layer.entryOf_openF] at hU
      exact hU
  · exact hU

theorem Tree.has_openW {L : Tree} {y : Addr} {q : Pos} (h : (L.openW y).Has q) : L.Has q := by
  unfold Tree.openW at h
  split at h
  · exact (Tree.sk_modify (Layer.openF y) (fun _ => rfl) _ _).2.has q h
  · exact h

namespace Env.Agree

/-- Agreement passes to a tree with a content opened. -/
theorem openW {L : Tree} {η η' : Env M} (h : Env.Agree L η η') (y : Addr) :
    Env.Agree (L.openW y) η η' :=
  h.mono (fun _ => Tree.has_openW) fun _ => Tree.hasRoot_openW

/-- ⭐**Agreement passes into a new branch** sent to the same world. -/
theorem push {L : Tree} {η η' : Env M} (h : Env.Agree L η η') (c : Pos) (f : Bool)
    (v : M.frame.W) : Env.Agree (L.add c f) (η.push c v) (η'.push c v) := by
  refine ⟨fun q hq => ?_, fun r hr => ?_⟩
  · simp only [Env.push]
    split_ifs with e
    · rfl
    · exact h.world q ((Tree.has_add hq).resolve_left e)
  · simp only [Env.push]
    split_ifs with e
    · rfl
    · exact h.root r (Tree.hasRoot_add hr)

/-- ⭐**A fresh branch changes nothing on the tree.** -/
theorem push_self {L : Tree} (η : Env M) {c : Pos} (hc : ¬ L.Has c) (v : M.frame.W) :
    Env.Agree L η (η.push c v) := by
  refine ⟨fun q hq => ?_, fun r hr => ?_⟩
  · simp only [Env.push]
    rw [if_neg (fun e => hc (by rw [← e]; exact hq))]
  · simp only [Env.push]
    rw [if_neg (fun e => hc (by rw [← e]; exact hr.has))]

end Env.Agree

theorem Layer.entryOf_bindF' {d : ℕ} {T U : Ty} {ℓ : Layer} {n : Name}
    (h : (ℓ.bindF d T).entryOf n = some U) : ℓ.entryOf n = some U ∨ n = .bnd d := by
  cases n with
  | free n => exact Or.inl h
  | bnd e =>
      simp only [Layer.entryOf, Layer.bindF, List.lookup_cons] at h ⊢
      split at h
      · rename_i hb
        exact Or.inr (by rw [of_decide_eq_true hb])
      · exact Or.inl h

/-- A binder's tree has one new root, its slot. -/
theorem Ctx.hasRoot_bind {Γ : Ctx} {T : Ty} {hT : Γ.tree.SuppTy T} {r : Root}
    (h : (Γ.bind T hT).tree.HasRoot r) : r = ⟨Γ.focus, .bnd Γ.sd⟩ ∨ Γ.tree.HasRoot r := by
  obtain ⟨U, hU⟩ := h
  rcases Tree.entry_modify hU with hU | ⟨ℓ, hℓ, e, hU⟩
  · exact Or.inr ⟨U, hU⟩
  · rcases Layer.entryOf_bindF' hU with hU | hn
    · refine Or.inr ⟨U, ?_⟩
      rw [Tree.entry_eq, e, hℓ]
      exact hU
    · obtain ⟨p, n⟩ := r
      simp only at e hn
      subst e hn
      exact Or.inl rfl

/-- ⭐**Agreement passes under a binder**, the slot given the same object. -/
theorem Env.Agree.bind {Γ : Ctx} {η η' : Env M} (h : Env.Agree Γ.tree η η') (T : Ty)
    (hT : Γ.tree.SuppTy T) (o : M.frame.Obj) :
    Env.Agree (Γ.bind T hT).tree (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o)
      (η'.set ⟨Γ.focus, .bnd Γ.sd⟩ o) := by
  refine ⟨fun q hq => h.world q ?_, fun r hr => ?_⟩
  · exact (Tree.sk_modify (Layer.bindF Γ.sd T) (fun _ => rfl) _ _).2.has q hq
  · simp only [Env.set]
    split_ifs with e
    · rfl
    · exact h.root r ((Ctx.hasRoot_bind hr).resolve_left e)

/-! ## Agreement of values and truth -/

mutual
  theorem Func.interp_agree {η η' : Env M} : ∀ {V : View} {n : ℕ} (g : Func σ V n),
      Env.Agree V.tree η η' → Func.interp η g = Func.interp η' g
    | V, _, .F f, h => by simp only [Func.interp]; rw [h.world _ V.here]
    | _, _, .eval g t, h => by
        simp only [Func.interp, Func.interp_agree g h, Term.interp_agree t h]

  /-- ⭐**A term has one value in environments agreeing on its tree.** -/
  theorem Term.interp_agree {η η' : Env M} : ∀ {V : View} {T : Ty} (t : Term σ V T),
      Env.Agree V.tree η η' → Term.interp η t = Term.interp η' t
    | V, _, .var v hv, h => by
        simp only [Term.interp]
        exact h.get (V.good.ref hv.2).1
    | _, _, .func f, h => by simp only [Term.interp, Func.interp_agree f h]
    | V, _, .unit, h => by simp only [Term.interp]; rw [h.world _ V.here]
    | _, _, .pair s t, h => by simp only [Term.interp, Term.interp_agree s h, Term.interp_agree t h]
    | V, _, .nutm (B := B) t, h => by
        have hB := Tree.suppTy_abst_add (f := true) (Term.suppTy t)
        simp only [Term.interp, h.world _ V.here]
        congr 1
        · funext v
          exact Env.semTy_congr h.world h.root (k := 1) (fun i hi => by
            cases i with
            | zero => rfl
            | succ i => exact absurd hi (by omega)) hB
        · funext v
          exact Term.interp_agree t (h.push _ true v)
    | V, _, .atm _ _ u, h => by
        simp only [Term.interp]
        rw [h.world _ V.here, Term.interp_agree u h]
    | V, _, .opm y hy u, h => by
        have hs : V.tree.SuppAddr y := hy.elim fun _ hX => (V.good.wit' hX).1
        simp only [Term.interp]
        rw [Term.interp_agree u (h.openW y), h.get hs]
    | V, _, .diatm (A := A) x hx u, h => by
        have hA := Tree.suppTy_abst_add (f := true)
          (Tree.openW_le _ (V.contC x) (Term.suppTy u))
        have hy : V.child.tree.SuppAddr (V.contC x) :=
          hx.elim fun _ hX => (V.child.good.wit' (View.wit_contC hX)).1
        simp only [Term.interp, h.world _ V.here]
        congr 1
        · funext v
          exact Env.semTy_congr h.world h.root (k := 1) (fun i hi => by
            cases i with
            | zero => rfl
            | succ i => exact absurd hi (by omega)) hA
        · funext v
          rw [Env.get_congr (h.push V.c true v).world (h.push V.c true v).root
            (fun _ h => absurd h (Nat.not_lt_zero _)) hy]
        · funext v
          exact Term.interp_agree u ((h.push V.c true v).openW (V.contC x))
end

theorem Rel.interp_agree {η η' : Env M} : ∀ {V : View} {n : ℕ} (ρ : Rel σ V n),
    Env.Agree V.tree η η' → Rel.interp η ρ = Rel.interp η' ρ
  | V, _, .R r, h => by simp only [Rel.interp]; rw [h.world _ V.here]
  | _, _, .eval ρ t, h => by simp only [Rel.interp, Rel.interp_agree ρ h, Term.interp_agree t h]

/-- ⭐**A formula has one truth value in environments agreeing on its tree.** -/
theorem sat_agree {η η' : Env M} : ∀ {Γ : Ctx} (φ : WFF σ Γ), Env.Agree Γ.tree η η' →
    (sat η φ ↔ sat η' φ)
  | _, .atom ρ, h => by simp only [sat, Rel.interp_agree ρ h]
  | _, .eq s t, h => by simp only [sat, Term.interp_agree s h, Term.interp_agree t h]
  | _, .top, _ => Iff.rfl
  | _, .bot, _ => Iff.rfl
  | _, .and φ ψ, h => and_congr (sat_agree φ h) (sat_agree ψ h)
  | _, .or φ ψ, h => or_congr (sat_agree φ h) (sat_agree ψ h)
  | _, .imp φ ψ, h => imp_congr (sat_agree φ h) (sat_agree ψ h)
  | Γ, .all T hT φ, h => by
      simp only [sat]
      rw [h.world _ Γ.here, h.sem (hT.supp Γ.good Γ.here)]
      exact forall_congr' fun x => sat_agree φ (h.bind T _ _)
  | Γ, .ex T hT φ, h => by
      simp only [sat]
      rw [h.world _ Γ.here, h.sem (hT.supp Γ.good Γ.here)]
      exact exists_congr fun x => sat_agree φ (h.bind T _ _)
  | Γ, .nu m hm φ, h => by
      simp only [sat]
      rw [h.world _ hm]
      exact forall_congr' fun v => imp_congr Iff.rfl (sat_agree φ (h.push _ false v))
  | _, .goto _ _ φ, h => sat_agree φ h
  | Γ, .opn y hy φ, h => by
      have hs : Γ.tree.SuppAddr y := hy.elim fun _ hX => (Γ.good.wit' hX).1
      simp only [sat]
      rw [h.get hs]
      exact and_congr Iff.rfl (sat_agree φ (h.openW y))

end V14
