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

/-- A move is a mapped type. -/
theorem _root_.V14.Ty.move_mapR (ρ : Pos → Pos) (ν : Root → Name) :
    ∀ (j : ℕ) (A : Ty), A.move ρ ν = A.mapR (fun _ => WRef.move ρ) j
  | _, .base => rfl
  | _, .unit => rfl
  | j, .prod A B => by simp only [Ty.move, Ty.mapR, Ty.move_mapR ρ ν j A, Ty.move_mapR ρ ν j B]
  | j, .nu B => by simp only [Ty.move, Ty.mapR, Ty.move_mapR ρ ν (j + 1) B]
  | j, .at _ A => by simp only [Ty.move, Ty.mapR, Ty.move_mapR ρ ν j A]
  | j, .dia A => by simp only [Ty.move, Ty.mapR, Ty.move_mapR ρ ν (j + 1) A]

/-- ⭐**A moved type has the original's meaning.** -/
theorem semTy_move (h : Along ρ ν P Q η η') {k : ℕ} (b : ℕ → M.frame.W) {A : Ty}
    (hA : A.Supp P Q k) : η'.semTy b (A.move ρ ν) = η.semTy b A := by
  rw [semTy, semTy, Ty.move_mapR ρ ν 0]
  refine SemTy.ofTy_mapR _ (P := fun j r => r.Supp P (k + j)) (fun j r S hr => ?_) A
    (Ty.Supp.refsOn 0 A hA)
  cases r with
  | free q => exact congrArg (SemTy.at · S) (h.world q hr)
  | bnd i => rfl

/-- A moved body has the original's meaning. -/
theorem semB_move (h : Along ρ ν P Q η η') {k : ℕ} (b : ℕ → M.frame.W) {A : Ty}
    (hA : A.Supp P Q (k + 1)) : η'.semB b (A.move ρ ν) = η.semB b A := by
  rw [semB, semB, Ty.move_mapR ρ ν 1]
  refine SemTy.ofTyK_mapR _ (P := fun j r => r.Supp P (k + j)) (fun j r S hr => ?_) 1 A
    (Ty.Supp.refsOn 1 A hA)
  cases r with
  | free q => exact congrArg (SemTy.at · S) (h.world q hr)
  | bnd i => rfl

end Env

end V14
