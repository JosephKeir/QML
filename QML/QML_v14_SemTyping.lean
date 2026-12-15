import QML.QML_v14_Model

/-!
# QML v14 — opening commutes with meaning; typing of addresses

* ⭐**Opening commutes with meaning** (`Env.semTy_inst`): a type opened at `p` means what the type
  means with `p`'s world inserted among the bound ones.  This is what makes `ν`'s and `◇`'s bodies
  agree with their families (`docs/v14-plan.md` §7.2, "substitution reduces to interpretation
  commuting with it").
* ⭐**Typing** (`Env.Fits.get`): in a fitting environment, a well-typed address has an object of
  its type's meaning at its world.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Inserting a bound world -/

open Classical in
/-- `ρ` with `w` inserted at index `k`. -/
noncomputable def Bnd.ins {W : Type u} (k : ℕ) (w : W) (ρ : ℕ → W) : ℕ → W := fun i =>
  if i < k then ρ i else if i = k then w else ρ (i - 1)

theorem Bnd.ins_zero {W : Type u} (w : W) (ρ : ℕ → W) : Bnd.ins 0 w ρ = Bnd.cons w ρ := by
  funext i
  cases i with
  | zero => simp [Bnd.ins, Bnd.cons]
  | succ i => simp [Bnd.ins, Bnd.cons]

theorem Bnd.ins_succ {W : Type u} (k : ℕ) (w v : W) (ρ : ℕ → W) :
    Bnd.ins (k + 1) w (Bnd.cons v ρ) = Bnd.cons v (Bnd.ins k w ρ) := by
  funext i
  cases i with
  | zero => simp [Bnd.ins, Bnd.cons]
  | succ i =>
      simp only [Bnd.ins, Bnd.cons, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
      split_ifs <;> first | rfl | (cases i <;> simp_all)

namespace Env

variable (η : Env M)

theorem wsem_inst (ρ : ℕ → M.frame.W) (k : ℕ) (p : Pos) (w : WRef) :
    η.wsem ρ (w.inst k p) = η.wsem (Bnd.ins k (η.world p) ρ) w := by
  cases w with
  | free q => rfl
  | bnd i =>
      simp only [WRef.inst]
      by_cases h₁ : i = k
      · subst h₁
        simp [wsem, Bnd.ins]
      · by_cases h₂ : k < i
        · simp [wsem, Bnd.ins, h₁, h₂, show ¬ i < k by omega]
        · simp [wsem, Bnd.ins, h₁, h₂, show i < k by omega]

theorem stepObj_inst (ws : WRef → M.frame.W) (k : ℕ) (p : Pos) (o : M.frame.Obj) (s : Step) :
    M.stepObj ws o (s.inst k p) = M.stepObj (fun w => ws (w.inst k p)) o s := by
  obtain ⟨w, S, x⟩ := o
  cases s <;> cases S <;> rfl

/-- ⭐**Opening commutes with evaluating an address.** -/
theorem get_inst (ρ : ℕ → M.frame.W) (k : ℕ) (p : Pos) :
    ∀ y : Addr, η.get ρ (y.inst k p) = η.get (Bnd.ins k (η.world p) ρ) y
  | .root _ => rfl
  | .step v s => by
      simp only [Addr.inst, get, get_inst ρ k p v, stepObj_inst]
      congr 1
      funext o
      congr 1
      funext w
      exact η.wsem_inst ρ k p w

/-- ⭐**Opening commutes with meaning.** -/
theorem semTy_inst : ∀ (ρ : ℕ → M.frame.W) (k : ℕ) (p : Pos) (w : M.frame.W) (A : Ty),
    η.semTy ρ w (A.inst k p) = η.semTy (Bnd.ins k (η.world p) ρ) w A
  | _, _, _, _, .base => rfl
  | _, _, _, _, .unit => rfl
  | ρ, k, p, w, .prod A B => by
      simp only [Ty.inst, semTy, semTy_inst ρ k p w A, semTy_inst ρ k p w B]
  | ρ, k, p, w, .nu B => by
      simp only [Ty.inst, semTy]
      congr 1
      funext v
      rw [semTy_inst _ (k + 1) p w B, Bnd.ins_succ]
  | ρ, k, p, _, .at u A => by
      simp only [Ty.inst, semTy, wsem_inst, semTy_inst ρ k p _ A]
  | ρ, k, p, w, .dia A => by
      simp only [Ty.inst, semTy]
      congr 1
      funext v
      rw [semTy_inst _ (k + 1) p v A, Bnd.ins_succ]

/-- A body opened at `l` means the family at `l`'s world. -/
theorem sem_inst_zero (w : M.frame.W) (B : Ty) (l : Pos) :
    η.sem w (B.inst 0 l) = η.semTy (Bnd.cons (η.world l) η.ρ₀) w B := by
  rw [Env.sem, semTy_inst, Bnd.ins_zero]

end Env

/-! ## Steps on objects -/

/-- A family of types over the worlds, read as `w`'s successors. -/
abbrev Model.Fam (M : Model.{u} σ) (_w : M.frame.W) : Type u :=
  M.frame.W → SemTy M.frame.W

theorem Model.stepObj_app (ws : WRef → M.frame.W) {w w' : M.frame.W} {G : M.Fam w}
    (n : M.frame.Nec w G) (u : WRef) (h : M.frame.R w (ws u)) :
    M.stepObj ws ⟨w', .nu w G, n⟩ (.app u) = some ⟨w, G (ws u), M.ev n (ws u) h⟩ := by
  simp [Model.stepObj, h]

/-- A `ν`-object's value at a reference whose world is known. -/
theorem Model.stepObj_app_eq (M : Model.{u} σ) (ws : WRef → M.frame.W) {w : M.frame.W}
    {G : M.frame.W → SemTy M.frame.W} (o : M.frame.Nec w G) (w₀ : M.frame.W) (u : WRef)
    (v : M.frame.W) (hv : ws u = v) (h : M.frame.R w v) :
    M.stepObj ws ⟨w₀, .nu w G, o⟩ (.app u) = some ⟨w, G v, M.ev o v h⟩ := by
  subst hv
  simp [Model.stepObj, h]

theorem Model.stepObj_dia (ws : WRef → M.frame.W) {w w' : M.frame.W}
    {G : M.Fam w} (p : M.frame.Pos w G) (u : WRef) (h : M.ext p (ws u)) :
    M.stepObj ws ⟨w', .dia w G, p⟩ (.dia u) =
      some ⟨ws u, G (ws u), M.cont p (ws u) h⟩ := by
  simp [Model.stepObj, h]

theorem Model.stepObj_dia_neg (ws : WRef → M.frame.W) {w w' : M.frame.W}
    {G : M.Fam w} (p : M.frame.Pos w G) (u : WRef) (h : ¬ M.ext p (ws u)) :
    M.stepObj ws ⟨w', .dia w G, p⟩ (.dia u) = none := by
  simp [Model.stepObj, h]

/-! ## Typing -/

/-- ⭐**Well-typed addresses have objects of their type's meaning** at their world. -/
theorem Env.Fits.get {η : Env M} {L : Tree} (h : η.Fits L) :
    ∀ (v : Addr) (T : Ty), L.Ref v T →
      ∃ x : M.frame.Dom (η.wsem η.ρ₀ v.pos) (η.sem (η.wsem η.ρ₀ v.pos) T),
        η.get η.ρ₀ v = some ⟨_, _, x⟩
  | .root r, T, hT => h.decl r T hT
  | .step v .fst, T, ⟨B, hv⟩ => by
      obtain ⟨x, hx⟩ := Env.Fits.get h v _ hv
      exact ⟨x.1, by simp only [Env.get, hx, Option.bind_some]; rfl⟩
  | .step v .snd, T, ⟨A, hv⟩ => by
      obtain ⟨x, hx⟩ := Env.Fits.get h v _ hv
      exact ⟨x.2, by simp only [Env.get, hx, Option.bind_some]; rfl⟩
  | .step v (.app (.free l)), T, ⟨B, hv, ha, e⟩ => by
      subst e
      obtain ⟨x, hx⟩ := Env.Fits.get h v _ hv
      obtain ⟨q, hq⟩ : ∃ q, v.pos = .free q := by
        cases hp : v.pos with
        | free q => exact ⟨q, rfl⟩
        | bnd _ => rw [hp] at ha; exact ha.elim
      have hR : M.frame.R (η.wsem η.ρ₀ v.pos) (η.world l) := by
        rw [hq] at ha ⊢
        exact h.arrow ha
      have hs : (Addr.step v (.app (.free l))).pos = v.pos := rfl
      rw [hs, η.sem_inst_zero _ B l]
      refine ⟨M.ev x (η.world l) hR, ?_⟩
      simp only [Env.get, hx, Option.bind_some]
      exact M.stepObj_app (η.wsem η.ρ₀) x (.free l) hR
  | .step v (.app (.bnd _)), _, hT => hT.elim
  | .step v (.at u), T, hv => by
      obtain ⟨x, hx⟩ := Env.Fits.get h v _ hv
      exact ⟨x, by simp only [Env.get, hx, Option.bind_some]; rfl⟩
  | .step v (.dia (.free u)), T, ⟨A, hv, _, e, ho⟩ => by
      subst e
      obtain ⟨x, hx⟩ := Env.Fits.get h v _ hv
      have hsome := h.opened _ ho
      have hs : (Addr.step v (.dia (.free u))).pos = .free u := rfl
      rw [hs, η.sem_inst_zero _ A u]
      simp only [Env.get, hx, Option.bind_some] at hsome ⊢
      by_cases he : M.ext x (η.world u)
      · exact ⟨M.cont x (η.world u) he, M.stepObj_dia (η.wsem η.ρ₀) x (.free u) he⟩
      · have hn := M.stepObj_dia_neg (w' := η.wsem η.ρ₀ v.pos) (η.wsem η.ρ₀) x (.free u) he
        change (M.stepObj (η.wsem η.ρ₀) ⟨_, .dia _ _, x⟩ _).isSome = true at hsome
        rw [hn] at hsome
        cases hsome
  | .step v (.dia (.bnd _)), _, hT => hT.elim

end V14
