import QML.QML_v14_SemAgree
import QML.QML_v14_MoveSyn

/-!
# QML v14 — moved syntax means the same along the map

If an environment `η'` gives each position `ρ q` the world `η` gives `q`, and each renamed root
the object `η` gives the root, then a moved address, type, term or formula means in `η'` what the
original means in `η`.  This file has the raw-syntax half (`Env.semTy_move`); terms and formulas
follow the maps of views.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

namespace Env

/-- ⭐**`η'` along `ρ` and `ν`, on `P` and `Q`.** -/
structure Along (ρ : Pos → Pos) (ν : Root → Name) (P : Pos → Prop) (Q : Root → Prop)
    (η η' : Env M) : Prop where
  world : ∀ q, P q → η'.world (ρ q) = η.world q
  root : ∀ r, Q r → η'.root ⟨ρ r.pos, ν r⟩ = η.root r

variable {ρ : Pos → Pos} {ν : Root → Name} {P : Pos → Prop} {Q : Root → Prop} {η η' : Env M}

theorem wsem_move (h : Along ρ ν P Q η η') (b : ℕ → M.frame.W) {k : ℕ} :
    ∀ {w : WRef}, w.Supp P k → η'.wsem b (w.move ρ) = η.wsem b w
  | .free q, hw => h.world q hw
  | .bnd _, _ => rfl

theorem stepObj_move (ws : WRef → M.frame.W) (o : M.frame.Obj) :
    ∀ s : Step, M.stepObj ws o (s.move ρ) = M.stepObj (fun w => ws (w.move ρ)) o s
  | .app _ => by obtain ⟨w, S, x⟩ := o; cases S <;> rfl
  | .dia _ => by obtain ⟨w, S, x⟩ := o; cases S <;> rfl
  | .at _ => by obtain ⟨w, S, x⟩ := o; cases S <;> rfl
  | .fst => by obtain ⟨w, S, x⟩ := o; cases S <;> rfl
  | .snd => by obtain ⟨w, S, x⟩ := o; cases S <;> rfl
  | .opn => by obtain ⟨w, S, x⟩ := o; cases S <;> rfl

/-- ⭐**A moved address has the original's value.** -/
theorem get_move (h : Along ρ ν P Q η η') (b : ℕ → M.frame.W) {k : ℕ} :
    ∀ {v : Addr}, v.Supp P Q k → η'.get b (v.move ρ ν) = η.get b v
  | .root r, hv => h.root r hv
  | .step v s, hv => by
      simp only [Addr.move, get, get_move h b hv.1, stepObj_move]
      congr 1
      funext o
      refine stepObj_congr o s fun u hu => ?_
      rcases hu with rfl | rfl
      · exact wsem_move h b hv.2
      · exact wsem_move h b hv.2

/-- ⭐**A moved type has the original's meaning.** -/
theorem semTy_move (h : Along ρ ν P Q η η') :
    ∀ {k : ℕ} (b : ℕ → M.frame.W) (w : M.frame.W) {A : Ty}, A.Supp P Q k →
      η'.semTy b w (A.move ρ ν) = η.semTy b w A
  | _, _, _, .base, _ => rfl
  | _, _, _, .unit, _ => rfl
  | _, b, w, .prod _ _, hA => by
      simp only [Ty.move, semTy, semTy_move h b w hA.1, semTy_move h b w hA.2]
  | k, b, w, .nu _, hA => by
      simp only [Ty.move, semTy]
      congr 1
      funext v _
      exact semTy_move (k := k + 1) h _ w hA
  | _, b, _, .at _ _, hA => by
      simp only [Ty.move, semTy, wsem_move h b hA.1, semTy_move h b _ hA.2]
  | _, b, w, .opn _ _, hA =>
      SemTy.opn_congr (by rw [get_move h b hA.1]) fun _ _ => semTy_move h b w hA.2
  | k, b, w, .dia _, hA => by
      simp only [Ty.move, semTy]
      congr 1
      funext v _
      exact semTy_move (k := k + 1) h _ v hA

end Env

end V14
