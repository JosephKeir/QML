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

/-- ⭐**Opening a type commutes with its meaning** under `j` binders. -/
theorem SemTy.ofTyK_tyInst {W : Type u} (ws : WRef → W) (k : ℕ) (p : Pos) :
    ∀ (j : ℕ) (A : Ty), SemTy.ofTyK ws j (A.inst (k + j) p) =
      SemTy.ofTyK (fun r => ws (WRef.inst k p r)) j A
  | _, .base => rfl
  | _, .unit => rfl
  | j, .prod A B => by
      simp only [Ty.inst, SemTy.ofTyK, SemTy.ofTyK_tyInst ws k p j A,
        SemTy.ofTyK_tyInst ws k p j B]
  | j, .nu B => by
      simp only [Ty.inst, SemTy.ofTyK]
      rw [← SemTy.ofTyK_tyInst ws k p (j + 1) B]
      rfl
  | j, .dia A => by
      simp only [Ty.inst, SemTy.ofTyK]
      rw [← SemTy.ofTyK_tyInst ws k p (j + 1) A]
      rfl
  | j, .at r A => by
      simp only [Ty.inst, SemTy.ofTyK, SemTy.ofTyK_tyInst ws k p j A]
      cases r with
      | free q => rfl
      | bnd i =>
          simp only [WRef.inst, SemTy.atRef]
          by_cases h₁ : i < j
          · simp [h₁, show i ≠ k + j by omega, show ¬ k + j < i by omega]
          · by_cases h₂ : i = k + j
            · subst h₂
              simp
            · by_cases h₃ : k + j < i
              · simp [h₂, h₃, show ¬ i - 1 < j by omega,
                  show i - j ≠ k by omega, show k < i - j by omega,
                  show i - 1 - j = i - j - 1 by omega, show j ≤ i by omega]
              · simp [h₁, h₂, h₃, show i - j ≠ k by omega,
                  show ¬ k < i - j by omega]

/-! ## Types with their references mapped -/

/-- ⭐**A type with each reference mapped**, by its depth: `g k` at `k` binders.  Every operation
    on types (`shift`, `inst`, `abst`, `instW`, moves, renamings) is one. -/
def Ty.mapR (g : ℕ → WRef → WRef) : ℕ → Ty → Ty
  | _, .base => .base
  | _, .unit => .unit
  | k, .prod A B => .prod (Ty.mapR g k A) (Ty.mapR g k B)
  | k, .nu B => .nu (Ty.mapR g (k + 1) B)
  | k, .at r A => .at (g k r) (Ty.mapR g k A)
  | k, .dia A => .dia (Ty.mapR g (k + 1) A)

/-- The identity map of references. -/
theorem Ty.mapR_id : ∀ (k : ℕ) (A : Ty), A.mapR (fun _ r => r) k = A
  | _, .base => rfl
  | _, .unit => rfl
  | k, .prod A B => by rw [Ty.mapR, Ty.mapR_id k A, Ty.mapR_id k B]
  | k, .nu B => by rw [Ty.mapR, Ty.mapR_id (k + 1) B]
  | k, .at _ A => by rw [Ty.mapR, Ty.mapR_id k A]
  | k, .dia A => by rw [Ty.mapR, Ty.mapR_id (k + 1) A]

/-- Every reference of a type satisfies `P` at its depth. -/
def Ty.RefsOn (P : ℕ → WRef → Prop) : ℕ → Ty → Prop
  | _, .base => True
  | _, .unit => True
  | k, .prod A B => Ty.RefsOn P k A ∧ Ty.RefsOn P k B
  | k, .nu B => Ty.RefsOn P (k + 1) B
  | k, .at r A => P k r ∧ Ty.RefsOn P k A
  | k, .dia A => Ty.RefsOn P (k + 1) A

theorem Ty.RefsOn.true : ∀ (k : ℕ) (A : Ty), Ty.RefsOn (fun _ _ => True) k A
  | _, .base => trivial
  | _, .unit => trivial
  | k, .prod A B => ⟨Ty.RefsOn.true k A, Ty.RefsOn.true k B⟩
  | k, .nu B => Ty.RefsOn.true (k + 1) B
  | k, .at _ A => ⟨trivial, Ty.RefsOn.true k A⟩
  | k, .dia A => Ty.RefsOn.true (k + 1) A

/-- A supported type's references are supported at their depth. -/
theorem Ty.Supp.refsOn {P : Pos → Prop} {Q : Root → Prop} {k : ℕ} :
    ∀ (j : ℕ) (A : Ty), A.Supp P Q (k + j) → A.RefsOn (fun j r => r.Supp P (k + j)) j
  | _, .base, _ => trivial
  | _, .unit, _ => trivial
  | j, .prod A B, h => ⟨Ty.Supp.refsOn j A h.1, Ty.Supp.refsOn j B h.2⟩
  | j, .nu B, h => Ty.Supp.refsOn (j + 1) B h
  | j, .at _ A, h => ⟨h.1, Ty.Supp.refsOn j A h.2⟩
  | j, .dia A, h => Ty.Supp.refsOn (j + 1) A h

/-- ⭐**A mapped type's meaning**: when the maps of references agree at each depth on the
    references the type has, through `g`. -/
theorem SemTy.ofTyK_mapR {W : Type u} {ws₁ ws₂ : WRef → W} (g : ℕ → WRef → WRef)
    {P : ℕ → WRef → Prop} (h : ∀ k r (S : SemTy W), P k r →
      SemTy.atRef ws₁ k (g k r) S = SemTy.atRef ws₂ k r S) :
    ∀ (k : ℕ) (A : Ty), A.RefsOn P k → SemTy.ofTyK ws₁ k (A.mapR g k) = SemTy.ofTyK ws₂ k A
  | _, .base, _ => rfl
  | _, .unit, _ => rfl
  | k, .prod A B, hA => by
      simp only [Ty.mapR, SemTy.ofTyK, SemTy.ofTyK_mapR g h k A hA.1,
        SemTy.ofTyK_mapR g h k B hA.2]
  | k, .nu B, hA => by
      simp only [Ty.mapR, SemTy.ofTyK, SemTy.ofTyK_mapR g h (k + 1) B hA]
  | k, .at r A, hA => by
      simp only [Ty.mapR, SemTy.ofTyK, SemTy.ofTyK_mapR g h k A hA.2, h k r _ hA.1]
  | k, .dia A, hA => by
      simp only [Ty.mapR, SemTy.ofTyK, SemTy.ofTyK_mapR g h (k + 1) A hA]

/-- The same outside every binder. -/
theorem SemTy.ofTy_mapR {W : Type u} {ws₁ ws₂ : WRef → W} (g : ℕ → WRef → WRef)
    {P : ℕ → WRef → Prop} (h : ∀ k r (S : SemTy W), P k r →
      SemTy.atRef ws₁ k (g k r) S = SemTy.atRef ws₂ k r S) (A : Ty) (hA : A.RefsOn P 0) :
    SemTy.ofTy ws₁ (A.mapR g 0) = SemTy.ofTy ws₂ A := by
  rw [← SemTy.ofTyK_zero, ← SemTy.ofTyK_zero, SemTy.ofTyK_mapR g h 0 A hA]

/-- `atRef` at a free reference. -/
@[simp] theorem SemTy.atRef_free {W : Type u} (ws : WRef → W) (k : ℕ) (p : Pos) (S : SemTy W) :
    SemTy.atRef ws k (.free p) S = .at (ws (.free p)) S := rfl

/-- `atRef` at a bound reference. -/
@[simp] theorem SemTy.atRef_bnd {W : Type u} (ws : WRef → W) (k i : ℕ) (S : SemTy W) :
    SemTy.atRef ws k (.bnd i) S = if i < k then .atB i S else .at (ws (.bnd (i - k))) S := rfl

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
theorem semTy_inst (ρ : ℕ → M.frame.W) (k : ℕ) (p : Pos) (A : Ty) :
    η.semTy ρ (A.inst k p) = η.semTy (Bnd.ins k (η.world p) ρ) A := by
  have h := SemTy.ofTyK_tyInst (η.wsem ρ) k p 0 A
  rw [Nat.add_zero, SemTy.ofTyK_zero, SemTy.ofTyK_zero] at h
  rw [semTy, semTy, h]
  exact SemTy.ofTy_congr (fun r => η.wsem_inst ρ k p r) A

/-- A body opened at `l` means the body's meaning with `▢0` at `l`'s world. -/
theorem sem_inst_zero (B : Ty) (l : Pos) :
    η.sem (B.inst 0 l) = η.semTy (Bnd.cons (η.world l) η.ρ₀) B := by
  rw [Env.sem, semTy_inst, Bnd.ins_zero]

/-- The same, read off the body's meaning. -/
theorem sem_inst_semB (B : Ty) (l : Pos) :
    η.sem (B.inst 0 l) = (η.semB η.ρ₀ B).inst 0 (η.world l) := by
  rw [sem_inst_zero, semB_inst]

end Env

/-! ## Steps on objects -/

theorem Model.stepObj_app (ws : WRef → M.frame.W) {w : M.frame.W} {G : SemTy M.frame.W}
    (n : M.frame.Nec w G) (u : WRef) (h : M.frame.R w (ws u)) :
    M.stepObj ws ⟨w, .nu G, n⟩ (.app u) = some ⟨w, G.inst 0 (ws u), M.ev n (ws u) h⟩ := by
  simp [Model.stepObj, h]

/-- A `ν`-object's value at a reference whose world is known. -/
theorem Model.stepObj_app_eq (M : Model.{u} σ) (ws : WRef → M.frame.W) {w : M.frame.W}
    {G : SemTy M.frame.W} (o : M.frame.Nec w G) (u : WRef)
    (v : M.frame.W) (hv : ws u = v) (h : M.frame.R w v) :
    M.stepObj ws ⟨w, .nu G, o⟩ (.app u) = some ⟨w, G.inst 0 v, M.ev o v h⟩ := by
  subst hv
  simp [Model.stepObj, h]

theorem Model.stepObj_dia (ws : WRef → M.frame.W) {w : M.frame.W}
    {G : SemTy M.frame.W} (p : M.frame.Pos w G) (u : WRef) (h : M.ext p (ws u)) :
    M.stepObj ws ⟨w, .dia G, p⟩ (.dia u) =
      some ⟨ws u, G.inst 0 (ws u), M.cont p (ws u) h⟩ := by
  simp [Model.stepObj, h]

theorem Model.stepObj_dia_neg (ws : WRef → M.frame.W) {w : M.frame.W}
    {G : SemTy M.frame.W} (p : M.frame.Pos w G) (u : WRef) (h : ¬ M.ext p (ws u)) :
    M.stepObj ws ⟨w, .dia G, p⟩ (.dia u) = none := by
  simp [Model.stepObj, h]

/-! ## Typing -/

/-- ⭐**Well-typed addresses have objects of their type's meaning** at their world. -/
theorem Env.Fits.get {η : Env M} {L : Tree} (h : η.Fits L) :
    ∀ (v : Addr) (T : Ty), L.Ref v T →
      ∃ x : M.frame.Dom (η.wsem η.ρ₀ v.pos) (η.sem T),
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
      rw [hs, η.sem_inst_semB B l]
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
      rw [hs, η.sem_inst_semB A u]
      simp only [Env.get, hx, Option.bind_some] at hsome ⊢
      by_cases he : M.ext x (η.world u)
      · exact ⟨M.cont x (η.world u) he, M.stepObj_dia (η.wsem η.ρ₀) x (.free u) he⟩
      · have hn := M.stepObj_dia_neg (η.wsem η.ρ₀) x (.free u) he
        change (M.stepObj (η.wsem η.ρ₀) ⟨_, .dia _, x⟩ _).isSome = true at hsome
        rw [hn] at hsome
        cases hsome
  | .step v (.dia (.bnd _)), _, hT => hT.elim

end V14
