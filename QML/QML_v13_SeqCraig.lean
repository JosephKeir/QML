import QML.QML_v13_SeqCut
import QML.QML_v13_Lower

/-!
# QML v13 — Craig interpolation for tree sequents

Spec §5.19, step 5 (A2 onwards).  A sequent part-way through a derivation has hypotheses at several
places of its tree, so its interpolant is a **multiformula**: a positive combination of hypotheses
(`MF`).  `M` on the right of `Δ ⇒ Θ` means every clause of its conjunctive normal form added to `Θ`
(`RDer`); on the left, every clause of its disjunctive normal form added to `Δ` (`LDer`).  An
interpolant of a split `Δ₁ ; Θ₁ | Δ₂ ; Θ₂` (`Itp`) is on the tree, derivable with each part, and
uses only relation symbols of both.  Only at the root is it one formula.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Relation symbols -/

/-- The relation symbol of an atom. -/
def Rel.sym {V : View} : {n : ℕ} → Rel σ V n → σ.RelSyms
  | _, .R r => r.1
  | _, .eval ρ _ => Rel.sym ρ

/-- ⭐**The relation symbol `r` occurs in a formula** (equality is logical). -/
def WFF.Occ (r : σ.RelSyms) {Γ : Ctx} : WFF σ Γ → Prop
  | .atom ρ => ρ.sym = r
  | .eq _ _ => False
  | .top => False
  | .bot => False
  | .and φ ψ => φ.Occ r ∨ ψ.Occ r
  | .or φ ψ => φ.Occ r ∨ ψ.Occ r
  | .imp φ ψ => φ.Occ r ∨ ψ.Occ r
  | .all _ φ => φ.Occ r
  | .ex _ φ => φ.Occ r
  | .box φ => φ.Occ r
  | .optx _ _ φ => φ.Occ r
  | .up _ φ => φ.Occ r

/-! ### Relation symbols survive moves, weakening and substitution -/

theorem Rel.sym_move {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν) :
    {n : ℕ} → (r : Rel σ V n) → (Rel.move h r).sym = r.sym
  | _, .R _ => rfl
  | _, .eval r _ => Rel.sym_move h r

theorem Rel.sym_mono {V V' : View} (h : V.Le V') : {n : ℕ} → (r : Rel σ V n) →
    (Rel.mono h r).sym = r.sym
  | _, .R _ => rfl
  | _, .eval r _ => Rel.sym_mono h r

theorem Rel.sym_subst (θ : Subst σ) {V W : View} (h : θ.On V W) : {n : ℕ} → (r : Rel σ V n) →
    (Rel.subst θ h r).sym = r.sym
  | _, .R _ => rfl
  | _, .eval r _ => Rel.sym_subst θ h r

theorem WFF.occ_move (r : σ.RelSyms) : {Γ : Ctx} → {ρ : Pos → Pos} → {ν : Root → Name} →
    {Γ' : Ctx} → (h : Γ.Moves ρ Γ' ν) → (φ : WFF σ Γ) → ((φ.move h).Occ r ↔ φ.Occ r)
  | _, _, _, _, h, .atom ρ => by simp only [WFF.move, WFF.Occ, Rel.sym_move]
  | _, _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, _, .top => Iff.rfl
  | _, _, _, _, _, .bot => Iff.rfl
  | _, _, _, _, h, .and φ ψ => or_congr (occ_move r h φ) (occ_move r h ψ)
  | _, _, _, _, h, .or φ ψ => or_congr (occ_move r h φ) (occ_move r h ψ)
  | _, _, _, _, h, .imp φ ψ => or_congr (occ_move r h φ) (occ_move r h ψ)
  | _, _, _, _, h, .all T φ => occ_move r (h.bind T) φ
  | _, _, _, _, h, .ex T φ => occ_move r (h.bind T) φ
  | _, _, _, _, h, .box φ => occ_move r h.push φ
  | _, _, _, _, h, .optx y hy φ => occ_move r (h.openW y hy _) φ
  | _, _, _, _, h, .up hh φ => occ_move r (h.down hh _) φ

theorem WFF.occ_mono (r : σ.RelSyms) : {Γ Γ' : Ctx} → (h : Γ.Le Γ') → (φ : WFF σ Γ) →
    ((φ.mono h).Occ r ↔ φ.Occ r)
  | _, _, h, .atom ρ => by simp only [WFF.mono, WFF.Occ, Rel.sym_mono]
  | _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, .top => Iff.rfl
  | _, _, _, .bot => Iff.rfl
  | _, _, h, .and φ ψ => or_congr (occ_mono r h φ) (occ_mono r h ψ)
  | _, _, h, .or φ ψ => or_congr (occ_mono r h φ) (occ_mono r h ψ)
  | _, _, h, .imp φ ψ => or_congr (occ_mono r h φ) (occ_mono r h ψ)
  | _, _, h, .all T φ => occ_mono r (h.bind T) φ
  | _, _, h, .ex T φ => occ_mono r (h.bind T) φ
  | _, _, h, .box φ => occ_mono r h.push φ
  | _, _, h, .optx y hy φ => occ_mono r (h.openW y hy _) φ
  | _, _, h, .up hh φ => occ_mono r (h.down hh _) φ

theorem WFF.occ_subst (r : σ.RelSyms) : (θ : Subst σ) → {Γ Δ : Ctx} → (h : θ.OnC Γ Δ) →
    (φ : WFF σ Γ) → ((φ.subst θ h).Occ r ↔ φ.Occ r)
  | θ, _, _, h, .atom ρ => by simp only [WFF.subst, WFF.Occ, Rel.sym_subst]
  | _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, .top => Iff.rfl
  | _, _, _, _, .bot => Iff.rfl
  | θ, _, _, h, .and φ ψ => or_congr (occ_subst r θ h φ) (occ_subst r θ h ψ)
  | θ, _, _, h, .or φ ψ => or_congr (occ_subst r θ h φ) (occ_subst r θ h ψ)
  | θ, _, _, h, .imp φ ψ => or_congr (occ_subst r θ h φ) (occ_subst r θ h ψ)
  | θ, Γ, Δ, h, .all T φ => occ_subst r (θ.under Γ Δ) (h.bind T) φ
  | θ, Γ, Δ, h, .ex T φ => occ_subst r (θ.under Γ Δ) (h.bind T) φ
  | θ, _, _, h, .box φ => occ_subst r θ h.push φ
  | θ, _, _, h, .optx y hy φ => occ_subst r θ (h.openW y hy _) φ
  | θ, _, _, h, .up hh φ => occ_subst r θ (h.down hh _) φ

theorem WFF.occ_inst (r : σ.RelSyms) {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T))
    (t : Term σ Γ.toView T) : (φ.inst t).Occ r ↔ φ.Occ r := WFF.occ_subst r _ _ φ

theorem WFF.occ_instFresh (r : σ.RelSyms) {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T)) :
    φ.instFresh.Occ r ↔ φ.Occ r :=
  (WFF.occ_inst r _ _).trans (WFF.occ_mono r _ φ)

/-- ⭐**Hypotheses that read the same use the same relation symbols.** -/
theorem Hyp.Equiv.occ {C : Ctx} (r : σ.RelSyms) {x y : Hyp σ} :
    Hyp.Equiv C x y → (x.2.Occ r ↔ y.2.Occ r)
  | .ext e => by
      have h := congrArg (WFF.Occ r) e.eq
      unfold WFF.wk at h
      rw [eq_iff_iff, WFF.occ_move, WFF.occ_move, WFF.occ_move] at h
      exact h
  | .symm e => (Hyp.Equiv.occ r e).symm
  | .trans e₁ e₂ => (Hyp.Equiv.occ r e₁).trans (Hyp.Equiv.occ r e₂)

/-- The relation symbol `r` occurs in a list of hypotheses. -/
def Hyps.Occ (r : σ.RelSyms) (H : List (Hyp σ)) : Prop := ∃ x ∈ H, x.2.Occ r

/-! ## Multiformulas -/

/-- ⭐**A multiformula**: a positive combination of hypotheses at places of a tree. -/
inductive MF (σ : Signature) : Type where
  | atom (x : Hyp σ)
  | top
  | bot
  | and (M N : MF σ)
  | or (M N : MF σ)

namespace MF

/-- Its hypotheses. -/
def atoms : MF σ → List (Hyp σ)
  | atom x => [x]
  | top => []
  | bot => []
  | and M N => M.atoms ++ N.atoms
  | or M N => M.atoms ++ N.atoms

/-- Every clause of one list joined with every clause of another. -/
def prod (A B : List (List (Hyp σ))) : List (List (Hyp σ)) := A.flatMap fun c => B.map (c ++ ·)

/-- Its conjunctive normal form: a list of clauses, each a disjunction. -/
def cnf : MF σ → List (List (Hyp σ))
  | atom x => [[x]]
  | top => []
  | bot => [[]]
  | and M N => M.cnf ++ N.cnf
  | or M N => prod M.cnf N.cnf

/-- Its disjunctive normal form: a list of clauses, each a conjunction. -/
def dnf : MF σ → List (List (Hyp σ))
  | atom x => [[x]]
  | top => [[]]
  | bot => []
  | and M N => prod M.dnf N.dnf
  | or M N => M.dnf ++ N.dnf

/-- Its negation: the dual, with each hypothesis negated. -/
def neg : MF σ → MF σ
  | atom x => atom x.neg
  | top => bot
  | bot => top
  | and M N => or M.neg N.neg
  | or M N => and M.neg N.neg

theorem prod_map (f : Hyp σ → Hyp σ) (A B : List (List (Hyp σ))) :
    (prod A B).map (List.map f) = prod (A.map (List.map f)) (B.map (List.map f)) := by
  simp only [prod, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1
  funext c
  simp only [Function.comp_def, List.map_append]

/-- ⭐The negation's clauses are the dual clauses, negated. -/
theorem cnf_neg : ∀ M : MF σ, M.neg.cnf = M.dnf.map (List.map Hyp.neg)
  | atom _ => rfl
  | top => rfl
  | bot => rfl
  | and M N => by simp only [neg, cnf, dnf, cnf_neg M, cnf_neg N, prod_map]
  | or M N => by simp only [neg, cnf, dnf, cnf_neg M, cnf_neg N, List.map_append]

theorem dnf_neg : ∀ M : MF σ, M.neg.dnf = M.cnf.map (List.map Hyp.neg)
  | atom _ => rfl
  | top => rfl
  | bot => rfl
  | and M N => by simp only [neg, cnf, dnf, dnf_neg M, dnf_neg N, List.map_append]
  | or M N => by simp only [neg, cnf, dnf, dnf_neg M, dnf_neg N, prod_map]

theorem mem_atoms_of_cnf : ∀ {M : MF σ} {c : List (Hyp σ)}, c ∈ M.cnf → ∀ x ∈ c, x ∈ M.atoms
  | atom _, _, hc, _, hx => by
      simp only [cnf, List.mem_singleton] at hc; subst hc; exact hx
  | top, _, hc, _, _ => by simp only [cnf, List.not_mem_nil] at hc
  | bot, _, hc, _, hx => by
      simp only [cnf, List.mem_singleton] at hc; subst hc; simp at hx
  | and M N, _, hc, _, hx => by
      simp only [cnf, List.mem_append] at hc
      simp only [atoms, List.mem_append]
      exact hc.imp (fun hc => mem_atoms_of_cnf hc _ hx) fun hc => mem_atoms_of_cnf hc _ hx
  | or M N, _, hc, _, hx => by
      simp only [cnf, prod, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨a, ha, b, hb, rfl⟩ := hc
      simp only [atoms, List.mem_append]
      exact (List.mem_append.mp hx).imp (mem_atoms_of_cnf ha _) (mem_atoms_of_cnf hb _)

theorem mem_atoms_of_dnf : ∀ {M : MF σ} {c : List (Hyp σ)}, c ∈ M.dnf → ∀ x ∈ c, x ∈ M.atoms
  | atom _, _, hc, _, hx => by
      simp only [dnf, List.mem_singleton] at hc; subst hc; exact hx
  | top, _, hc, _, hx => by
      simp only [dnf, List.mem_singleton] at hc; subst hc; simp at hx
  | bot, _, hc, _, _ => by simp only [dnf, List.not_mem_nil] at hc
  | and M N, _, hc, _, hx => by
      simp only [dnf, prod, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨a, ha, b, hb, rfl⟩ := hc
      simp only [atoms, List.mem_append]
      exact (List.mem_append.mp hx).imp (mem_atoms_of_dnf ha _) (mem_atoms_of_dnf hb _)
  | or M N, _, hc, _, hx => by
      simp only [dnf, List.mem_append] at hc
      simp only [atoms, List.mem_append]
      exact hc.imp (fun hc => mem_atoms_of_dnf hc _ hx) fun hc => mem_atoms_of_dnf hc _ hx

theorem atoms_neg : ∀ M : MF σ, M.neg.atoms = M.atoms.map Hyp.neg
  | atom _ => rfl
  | top => rfl
  | bot => rfl
  | and M N => by simp only [neg, atoms, atoms_neg M, atoms_neg N, List.map_append]
  | or M N => by simp only [neg, atoms, atoms_neg M, atoms_neg N, List.map_append]

/-- The relation symbol `r` occurs in a multiformula. -/
def Occ (r : σ.RelSyms) (M : MF σ) : Prop := Hyps.Occ r M.atoms

end MF

/-! ## Interpolants -/

/-- ⭐**A piece of an interpolant**: a `⇑`-free formula at a place of the tree, with no route and a
    branch counter at least the tree's (`Ctx.place`).  Pieces are what is lowered, wrapped and
    bound on the way down. -/
def Piece (C : Ctx) (x : Hyp σ) : Prop :=
  ∃ (q : Pos) (hq : C.tree.Has q) (b : ℕ) (hb : C.bd ≤ b), x.1 = C.place q hq b hb ∧ x.2.UpFree

theorem Piece.in {C : Ctx} {x : Hyp σ} (h : Piece C x) : x.1.In C := by
  obtain ⟨q, hq, b, hb, e, -⟩ := h
  rw [e]; exact ⟨Tree.Le.refl _, rfl⟩

theorem Piece.neg {C : Ctx} {x : Hyp σ} (h : Piece C x) : Piece C x.neg := by
  obtain ⟨q, hq, b, hb, e, hu⟩ := h
  exact ⟨q, hq, b, hb, e, hu, trivial⟩

theorem WFF.IsAtom.upFree {Γ : Ctx} {φ : WFF σ Γ} (h : φ.IsAtom) : φ.UpFree := by
  cases φ <;> first | exact trivial | exact h.elim

/-- Two moves of a relation application, as one. -/
theorem Rel.move_comp {V V' V'' : View} {ρ ρ' : Pos → Pos} {ν ν' : Root → Name}
    (h : V.Moves ρ V' ν) (h' : V'.Moves ρ' V'' ν') {n : ℕ} (r : Rel σ V n) :
    Rel.move h' (Rel.move h r) = Rel.move (h.comp' h') r :=
  Rel.move_move₂ h h' (h.comp' h') (fun _ _ => rfl) (fun _ _ => rfl) r

/-- ⭐**An atom at its place**: an atomic hypothesis on the tree reads the same as one at its
    place, with no route (atoms look at no route). -/
theorem Hyp.atPlace {C : Ctx} {x : Hyp σ} (hat : x.2.IsAtom) (hx : x.1.In C) :
    ∃ ψ : WFF σ (C.place x.1.focus (hx.tree.sk.has _ x.1.here) C.bd le_rfl),
      ψ.IsAtom ∧ Nonempty (Hyp.Equiv C ⟨_, ψ⟩ x) := by
  obtain ⟨X, φ⟩ := x
  have hP : (C.place X.focus (hx.tree.sk.has _ X.here) C.bd le_rfl).In C := ⟨Tree.Le.refl _, rfl⟩
  have vP : X.toView.Inc (C.place X.focus (hx.tree.sk.has _ X.here) C.bd le_rfl).toView :=
    ⟨hx.tree, rfl⟩
  have inc : ((C.place X.focus (hx.tree.sk.has _ X.here) C.bd le_rfl).on C hP).Inc (X.on C hx) :=
    ⟨⟨Tree.Le.refl _, rfl⟩, rfl, List.nil_prefix⟩
  cases φ with
  | atom ρ =>
      exact ⟨.atom (Rel.move vP.moves ρ), trivial, ⟨.ext ⟨hP, hx, inc, by
        simp only [WFF.wk, WFF.move, Rel.move_comp]⟩⟩⟩
  | eq s t =>
      exact ⟨.eq (Term.move vP.moves s) (Term.move vP.moves t), trivial, ⟨.ext ⟨hP, hx, inc, by
        simp only [WFF.wk, WFF.move, Term.move_comp]⟩⟩⟩
  | _ => exact hat.elim

namespace Der

/-- ⭐**`M` on the right**: every clause of its conjunctive normal form, added to the right. -/
def RDer (C : Ctx) (Δ Θ : List (Hyp σ)) (M : MF σ) : Prop :=
  ∀ c ∈ M.cnf, Nonempty (Der σ true C Δ (c ++ Θ))

/-- ⭐**`M` on the left**: every clause of its disjunctive normal form, added to the left. -/
def LDer (C : Ctx) (M : MF σ) (Δ Θ : List (Hyp σ)) : Prop :=
  ∀ c ∈ M.dnf, Nonempty (Der σ true C (c ++ Δ) Θ)

/-- ⭐⭐**An interpolant of a split** `Δ₁ ; Θ₁ | Δ₂ ; Θ₂` of a sequent on `C`'s tree: on the tree,
    derivable with the first part on the right and with the second part on the left, and using
    only relation symbols of both parts. -/
structure Itp (C : Ctx) (Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)) (M : MF σ) : Prop where
  piece : ∀ x ∈ M.atoms, Piece C x
  right : RDer C Δ₁ Θ₁ M
  left : LDer C M Δ₂ Θ₂
  occ : ∀ r, M.Occ r → Hyps.Occ r (Δ₁ ++ Θ₁) ∧ Hyps.Occ r (Δ₂ ++ Θ₂)

/-- An interpolant is on the tree. -/
theorem Itp.on {C : Ctx} {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} {M : MF σ} (I : Itp C Δ₁ Θ₁ Δ₂ Θ₂ M) :
    HypsIn M.atoms C := fun x hx => (I.piece x hx).in

/-! ## Moving hypotheses across by negation -/

variable {C : Ctx}

/-- A hypothesis on the left becomes its negation on the right. -/
theorem negR {Δ Θ : List (Hyp σ)} {x : Hyp σ} (d : Der σ true C (x :: Δ) Θ) (hx : x.1.In C)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) : Nonempty (Der σ true C Δ (x.neg :: Θ)) := by
  obtain ⟨d'⟩ := wkn (Θ' := ⟨x.1, .bot⟩ :: x.neg :: Θ) d (List.Subset.refl _)
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) (HypsIn.cons hx hΔ)
    (HypsIn.cons hx (HypsIn.cons hx hΘ))
  exact ⟨.impR (Γ := x.1) (φ := x.2) (ψ := .bot) List.mem_cons_self d'⟩

/-- A hypothesis on the right becomes its negation on the left. -/
theorem negL {Δ Θ : List (Hyp σ)} {x : Hyp σ} (d : Der σ true C Δ (x :: Θ)) (hx : x.1.In C)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) : Nonempty (Der σ true C (x.neg :: Δ) Θ) := by
  obtain ⟨d'⟩ := wkn (Δ' := x.neg :: Δ) d (fun _ h => List.mem_cons_of_mem _ h)
    (List.Subset.refl _) (HypsIn.cons hx hΔ) (HypsIn.cons hx hΘ)
  exact ⟨.impL (Γ := x.1) (φ := x.2) (ψ := .bot) List.mem_cons_self d'
    (.botL List.mem_cons_self)⟩

/-- A clause on the left becomes its negations on the right. -/
theorem negRs {Θ : List (Hyp σ)} : ∀ {Δ : List (Hyp σ)} (c : List (Hyp σ)),
    Der σ true C (c ++ Δ) Θ → HypsIn c C → HypsIn Δ C → HypsIn Θ C →
    Nonempty (Der σ true C Δ (c.map Hyp.neg ++ Θ))
  | _, [], d, _, _, _ => ⟨d⟩
  | Δ, x :: c, d, hc, hΔ, hΘ => by
      have hx := hc x List.mem_cons_self
      have hc' : HypsIn c C := fun y hy => hc y (List.mem_cons_of_mem _ hy)
      obtain ⟨d₁⟩ := negR d hx (fun y hy => (List.mem_append.mp hy).elim (hc' y) (hΔ y)) hΘ
      have d₂ : Der σ true C (c ++ Δ) (x.neg :: Θ) := d₁
      obtain ⟨d₃⟩ := negRs c d₂ hc' hΔ (HypsIn.cons hx hΘ)
      have hn : HypsIn (c.map Hyp.neg) C := fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact hc' z hz
      exact wkn d₃ (List.Subset.refl _) (fun y hy => by
          simp only [List.mem_append, List.mem_cons, List.map_cons] at hy ⊢; tauto)
        hΔ (fun y hy => by
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hy
          rcases hy with rfl | hy | hy
          · exact hx
          · exact hn y hy
          · exact hΘ y hy)

/-- A clause on the right becomes its negations on the left. -/
theorem negLs {Δ : List (Hyp σ)} : ∀ {Θ : List (Hyp σ)} (c : List (Hyp σ)),
    Der σ true C Δ (c ++ Θ) → HypsIn c C → HypsIn Δ C → HypsIn Θ C →
    Nonempty (Der σ true C (c.map Hyp.neg ++ Δ) Θ)
  | _, [], d, _, _, _ => ⟨d⟩
  | Θ, x :: c, d, hc, hΔ, hΘ => by
      have hx := hc x List.mem_cons_self
      have hc' : HypsIn c C := fun y hy => hc y (List.mem_cons_of_mem _ hy)
      obtain ⟨d₁⟩ := negL d hx hΔ (fun y hy => (List.mem_append.mp hy).elim (hc' y) (hΘ y))
      have hn : HypsIn (c.map Hyp.neg) C := fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact hc' z hz
      obtain ⟨d₂⟩ := negLs (Δ := x.neg :: Δ) c d₁ hc' (HypsIn.cons hx hΔ) hΘ
      exact wkn d₂ (fun y hy => by
          simp only [List.mem_append, List.mem_cons, List.map_cons] at hy ⊢; tauto)
        (List.Subset.refl _) (fun y hy => by
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hy
          rcases hy with rfl | hy | hy
          · exact hx
          · exact hn y hy
          · exact hΔ y hy) hΘ

/-- ⭐**The swap**: an interpolant of a split, negated, interpolates the swapped split. -/
theorem Itp.swap {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} {M : MF σ} (I : Itp C Δ₁ Θ₁ Δ₂ Θ₂ M)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) : Itp C Δ₂ Θ₂ Δ₁ Θ₁ M.neg where
  piece := by
    rw [MF.atoms_neg]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact (I.piece z hz).neg
  right c hc := by
    rw [MF.cnf_neg] at hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨e⟩ := I.left d hd
    exact negRs d e (fun y hy => I.on y (MF.mem_atoms_of_dnf hd y hy))
      (fun y hy => h₂ y (List.mem_append_left _ hy))
      (fun y hy => h₂ y (List.mem_append_right _ hy))
  left c hc := by
    rw [MF.dnf_neg] at hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨e⟩ := I.right d hd
    exact negLs d e (fun y hy => I.on y (MF.mem_atoms_of_cnf hd y hy))
      (fun y hy => h₁ y (List.mem_append_left _ hy))
      (fun y hy => h₁ y (List.mem_append_right _ hy))
  occ r hr := by
    have : M.Occ r := by
      obtain ⟨y, hy, ho⟩ := hr
      rw [MF.atoms_neg] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact ⟨z, hz, ho.elim (fun h => h) fun h => h.elim⟩
    exact (I.occ r this).symm

/-! ## One- and two-premise rules, the principal formula in the first part -/

theorem hypsIn_append {C : Ctx} {A B : List (Hyp σ)} (hA : HypsIn A C) (hB : HypsIn B C) :
    HypsIn (A ++ B) C := fun y hy => (List.mem_append.mp hy).elim (hA y) (hB y)

/-- ⭐**A one-premise rule keeps the interpolant**, when its new hypotheses join the principal
    formula's part (the first) and use only that part's relation symbols. -/
theorem Itp.one {Δ₁ Θ₁ Δ₂ Θ₂ A B : List (Hyp σ)} {M : MF σ}
    (R : ∀ Θ' : List (Hyp σ), Θ₁ ⊆ Θ' → HypsIn Θ' C →
      Der σ true C (A ++ Δ₁) (B ++ Θ') → Nonempty (Der σ true C Δ₁ Θ'))
    (I : Itp C (A ++ Δ₁) (B ++ Θ₁) Δ₂ Θ₂ M) (hA : HypsIn (A ++ Δ₁) C) (hB : HypsIn (B ++ Θ₁) C)
    (hocc : ∀ r, Hyps.Occ r (A ++ Δ₁ ++ (B ++ Θ₁)) → Hyps.Occ r (Δ₁ ++ Θ₁)) :
    Itp C Δ₁ Θ₁ Δ₂ Θ₂ M where
  piece := I.piece
  right c hc := by
    have hc' : HypsIn c C := fun y hy => I.on y (MF.mem_atoms_of_cnf hc y hy)
    have hΘ : HypsIn Θ₁ C := fun y hy => hB y (List.mem_append_right _ hy)
    obtain ⟨d⟩ := I.right c hc
    obtain ⟨d'⟩ := wkn (Θ' := B ++ (c ++ Θ₁)) d (List.Subset.refl _)
      (fun y hy => by simp only [List.mem_append] at hy ⊢; tauto) hA
      (hypsIn_append (fun y hy => hB y (List.mem_append_left _ hy)) (hypsIn_append hc' hΘ))
    exact R _ (List.subset_append_right _ _) (hypsIn_append hc' hΘ) d'
  left := I.left
  occ r hr := ⟨hocc r (I.occ r hr).1, (I.occ r hr).2⟩

/-- ⭐**A two-premise rule takes the disjunction**, its principal formula in the first part. -/
theorem Itp.two {Δ₁ Θ₁ Δ₂ Θ₂ A₁ B₁ A₂ B₂ : List (Hyp σ)} {M₁ M₂ : MF σ}
    (R : ∀ Θ' : List (Hyp σ), Θ₁ ⊆ Θ' → HypsIn Θ' C →
      Der σ true C (A₁ ++ Δ₁) (B₁ ++ Θ') → Der σ true C (A₂ ++ Δ₁) (B₂ ++ Θ') →
      Nonempty (Der σ true C Δ₁ Θ'))
    (I₁ : Itp C (A₁ ++ Δ₁) (B₁ ++ Θ₁) Δ₂ Θ₂ M₁) (I₂ : Itp C (A₂ ++ Δ₁) (B₂ ++ Θ₁) Δ₂ Θ₂ M₂)
    (hA₁ : HypsIn (A₁ ++ Δ₁) C) (hB₁ : HypsIn (B₁ ++ Θ₁) C)
    (hA₂ : HypsIn (A₂ ++ Δ₁) C) (hB₂ : HypsIn (B₂ ++ Θ₁) C)
    (hocc₁ : ∀ r, Hyps.Occ r (A₁ ++ Δ₁ ++ (B₁ ++ Θ₁)) → Hyps.Occ r (Δ₁ ++ Θ₁))
    (hocc₂ : ∀ r, Hyps.Occ r (A₂ ++ Δ₁ ++ (B₂ ++ Θ₁)) → Hyps.Occ r (Δ₁ ++ Θ₁)) :
    Itp C Δ₁ Θ₁ Δ₂ Θ₂ (M₁.or M₂) where
  piece x hx := (List.mem_append.mp hx).elim (I₁.piece x) (I₂.piece x)
  right c hc := by
    simp only [MF.cnf, MF.prod, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hc
    have h₁ : HypsIn c₁ C := fun y hy => I₁.on y (MF.mem_atoms_of_cnf hc₁ y hy)
    have h₂ : HypsIn c₂ C := fun y hy => I₂.on y (MF.mem_atoms_of_cnf hc₂ y hy)
    have hΘ : HypsIn Θ₁ C := fun y hy => hB₁ y (List.mem_append_right _ hy)
    have hT : HypsIn (c₁ ++ c₂ ++ Θ₁) C := hypsIn_append (hypsIn_append h₁ h₂) hΘ
    obtain ⟨d₁⟩ := I₁.right c₁ hc₁
    obtain ⟨d₂⟩ := I₂.right c₂ hc₂
    obtain ⟨d₁'⟩ := wkn (Θ' := B₁ ++ (c₁ ++ c₂ ++ Θ₁)) d₁ (List.Subset.refl _)
      (fun y hy => by simp only [List.mem_append] at hy ⊢; tauto) hA₁
      (hypsIn_append (fun y hy => hB₁ y (List.mem_append_left _ hy)) hT)
    obtain ⟨d₂'⟩ := wkn (Θ' := B₂ ++ (c₁ ++ c₂ ++ Θ₁)) d₂ (List.Subset.refl _)
      (fun y hy => by simp only [List.mem_append] at hy ⊢; tauto) hA₂
      (hypsIn_append (fun y hy => hB₂ y (List.mem_append_left _ hy)) hT)
    exact R _ (List.subset_append_right _ _) hT d₁' d₂'
  left c hc := by
    simp only [MF.dnf, List.mem_append] at hc
    exact hc.elim (I₁.left c) (I₂.left c)
  occ r hr := by
    obtain ⟨y, hy, ho⟩ := hr
    simp only [MF.atoms, List.mem_append] at hy
    rcases hy with hy | hy
    · exact ⟨hocc₁ r (I₁.occ r ⟨y, hy, ho⟩).1, (I₁.occ r ⟨y, hy, ho⟩).2⟩
    · exact ⟨hocc₂ r (I₂.occ r ⟨y, hy, ho⟩).1, (I₂.occ r ⟨y, hy, ho⟩).2⟩

/-! ## Craig's statement, rule by rule -/

/-- ⭐**Craig's statement for a sequent**: every split of it, on the tree, has an interpolant. -/
def CraigStmt (C : Ctx) (Δ Θ : List (Hyp σ)) : Prop :=
  ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ → HypsIn (Δ₁ ++ Θ₁) C →
    HypsIn (Δ₂ ++ Θ₂) C → ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M

theorem HypsIn.app_left {A B : List (Hyp σ)} (h : HypsIn (A ++ B) C) : HypsIn A C :=
  fun y hy => h y (List.mem_append_left _ hy)

theorem HypsIn.app_right {A B : List (Hyp σ)} (h : HypsIn (A ++ B) C) : HypsIn B C :=
  fun y hy => h y (List.mem_append_right _ hy)

/-- The new hypotheses' symbols, in the part with the old. -/
theorem occ_app {A B Δ₁ Θ₁ : List (Hyp σ)}
    (occ : ∀ r, Hyps.Occ r (A ++ B) → Hyps.Occ r (Δ₁ ++ Θ₁)) :
    ∀ r, Hyps.Occ r (A ++ Δ₁ ++ (B ++ Θ₁)) → Hyps.Occ r (Δ₁ ++ Θ₁) := by
  rintro r ⟨y, hy, ho⟩
  simp only [List.mem_append] at hy
  rcases hy with (hy | hy) | hy | hy
  · exact occ r ⟨y, List.mem_append_left _ hy, ho⟩
  · exact ⟨y, List.mem_append_left _ hy, ho⟩
  · exact occ r ⟨y, List.mem_append_right _ hy, ho⟩
  · exact ⟨y, List.mem_append_right _ hy, ho⟩

/-- ⭐**A one-premise rule, its principal formulas in the first part.** -/
theorem CraigStmt.one₁ {Δ Θ A B Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (ih : CraigStmt C (A ++ Δ) (B ++ Θ))
    (sΔ : Δ ⊆ Δ₁ ++ Δ₂) (sΘ : Θ ⊆ Θ₁ ++ Θ₂) (h₁ : HypsIn (Δ₁ ++ Θ₁) C)
    (h₂ : HypsIn (Δ₂ ++ Θ₂) C) (on : HypsIn (A ++ B) C)
    (occ : ∀ r, Hyps.Occ r (A ++ B) → Hyps.Occ r (Δ₁ ++ Θ₁))
    (R : ∀ {Θ'}, Θ₁ ⊆ Θ' → Der σ true C (A ++ Δ₁) (B ++ Θ') → Der σ true C Δ₁ Θ') :
    ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M := by
  have hA : HypsIn (A ++ Δ₁) C := hypsIn_append (HypsIn.app_left on) (HypsIn.app_left h₁)
  have hB : HypsIn (B ++ Θ₁) C := hypsIn_append (HypsIn.app_right on) (HypsIn.app_right h₁)
  obtain ⟨M, I⟩ := ih (A ++ Δ₁) (B ++ Θ₁) Δ₂ Θ₂
    (fun y hy => by
      have := @sΔ y; simp only [List.mem_append] at hy this ⊢; tauto)
    (fun y hy => by
      have := @sΘ y; simp only [List.mem_append] at hy this ⊢; tauto)
    (hypsIn_append hA hB) h₂
  exact ⟨M, Itp.one (fun _ hs _ d => ⟨R hs d⟩) I hA hB (occ_app occ)⟩

/-- ⭐**A two-premise rule, its principal formula in the first part.** -/
theorem CraigStmt.two₁ {Δ Θ A₁ B₁ A₂ B₂ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}
    (ih₁ : CraigStmt C (A₁ ++ Δ) (B₁ ++ Θ)) (ih₂ : CraigStmt C (A₂ ++ Δ) (B₂ ++ Θ))
    (sΔ : Δ ⊆ Δ₁ ++ Δ₂) (sΘ : Θ ⊆ Θ₁ ++ Θ₂) (h₁ : HypsIn (Δ₁ ++ Θ₁) C)
    (h₂ : HypsIn (Δ₂ ++ Θ₂) C) (on₁ : HypsIn (A₁ ++ B₁) C) (on₂ : HypsIn (A₂ ++ B₂) C)
    (occ₁ : ∀ r, Hyps.Occ r (A₁ ++ B₁) → Hyps.Occ r (Δ₁ ++ Θ₁))
    (occ₂ : ∀ r, Hyps.Occ r (A₂ ++ B₂) → Hyps.Occ r (Δ₁ ++ Θ₁))
    (R : ∀ {Θ'}, Θ₁ ⊆ Θ' → Der σ true C (A₁ ++ Δ₁) (B₁ ++ Θ') →
      Der σ true C (A₂ ++ Δ₁) (B₂ ++ Θ') → Der σ true C Δ₁ Θ') :
    ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M := by
  have hA₁ : HypsIn (A₁ ++ Δ₁) C := hypsIn_append (HypsIn.app_left on₁) (HypsIn.app_left h₁)
  have hB₁ : HypsIn (B₁ ++ Θ₁) C := hypsIn_append (HypsIn.app_right on₁) (HypsIn.app_right h₁)
  have hA₂ : HypsIn (A₂ ++ Δ₁) C := hypsIn_append (HypsIn.app_left on₂) (HypsIn.app_left h₁)
  have hB₂ : HypsIn (B₂ ++ Θ₁) C := hypsIn_append (HypsIn.app_right on₂) (HypsIn.app_right h₁)
  obtain ⟨M₁, I₁⟩ := ih₁ (A₁ ++ Δ₁) (B₁ ++ Θ₁) Δ₂ Θ₂
    (fun y hy => by
      have := @sΔ y; simp only [List.mem_append] at hy this ⊢; tauto)
    (fun y hy => by
      have := @sΘ y; simp only [List.mem_append] at hy this ⊢; tauto)
    (hypsIn_append hA₁ hB₁) h₂
  obtain ⟨M₂, I₂⟩ := ih₂ (A₂ ++ Δ₁) (B₂ ++ Θ₁) Δ₂ Θ₂
    (fun y hy => by
      have := @sΔ y; simp only [List.mem_append] at hy this ⊢; tauto)
    (fun y hy => by
      have := @sΘ y; simp only [List.mem_append] at hy this ⊢; tauto)
    (hypsIn_append hA₂ hB₂) h₂
  exact ⟨_, Itp.two (fun _ hs _ d₁ d₂ => ⟨R hs d₁ d₂⟩) I₁ I₂ hA₁ hB₁ hA₂ hB₂ (occ_app occ₁)
    (occ_app occ₂)⟩

theorem sub_comm {Δ Δ₁ Δ₂ : List (Hyp σ)} (s : Δ ⊆ Δ₁ ++ Δ₂) : Δ ⊆ Δ₂ ++ Δ₁ :=
  fun _ hy => List.mem_append.mpr (List.mem_append.mp (s hy)).symm

/-- ⭐**A one-premise rule**: its principal formulas where `P` says, in one part or the other. -/
theorem CraigStmt.one {Δ Θ A B : List (Hyp σ)} (P : List (Hyp σ) → List (Hyp σ) → Prop)
    (hP : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ → P Δ₁ Θ₁ ∨ P Δ₂ Θ₂)
    (ih : CraigStmt C (A ++ Δ) (B ++ Θ))
    (on : ∀ {Δ' Θ'}, P Δ' Θ' → HypsIn (Δ' ++ Θ') C → HypsIn (A ++ B) C)
    (occ : ∀ {Δ' Θ'}, P Δ' Θ' → ∀ r, Hyps.Occ r (A ++ B) → Hyps.Occ r (Δ' ++ Θ'))
    (R : ∀ {Δ' Θ' Θ''}, P Δ' Θ' → Θ' ⊆ Θ'' → Der σ true C (A ++ Δ') (B ++ Θ'') →
      Der σ true C Δ' Θ'') :
    CraigStmt C Δ Θ := by
  have key : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), P Δ₁ Θ₁ → Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ →
      HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C → ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M :=
    fun _ _ _ _ hp sΔ sΘ h₁ h₂ =>
      one₁ ih sΔ sΘ h₁ h₂ (on hp h₁) (occ hp) fun hs d => R hp hs d
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases hP _ _ _ _ sΔ sΘ with hp | hp
  · exact key _ _ _ _ hp sΔ sΘ h₁ h₂
  · obtain ⟨M, I⟩ := key _ _ _ _ hp (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₂ h₁⟩

/-- ⭐**A two-premise rule**: its principal formula where `P` says, in one part or the other. -/
theorem CraigStmt.two {Δ Θ A₁ B₁ A₂ B₂ : List (Hyp σ)} (P : List (Hyp σ) → List (Hyp σ) → Prop)
    (hP : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ → P Δ₁ Θ₁ ∨ P Δ₂ Θ₂)
    (ih₁ : CraigStmt C (A₁ ++ Δ) (B₁ ++ Θ)) (ih₂ : CraigStmt C (A₂ ++ Δ) (B₂ ++ Θ))
    (on : ∀ {Δ' Θ'}, P Δ' Θ' → HypsIn (Δ' ++ Θ') C → HypsIn (A₁ ++ B₁ ++ (A₂ ++ B₂)) C)
    (occ : ∀ {Δ' Θ'}, P Δ' Θ' → ∀ r, Hyps.Occ r (A₁ ++ B₁ ++ (A₂ ++ B₂)) →
      Hyps.Occ r (Δ' ++ Θ'))
    (R : ∀ {Δ' Θ' Θ''}, P Δ' Θ' → Θ' ⊆ Θ'' → Der σ true C (A₁ ++ Δ') (B₁ ++ Θ'') →
      Der σ true C (A₂ ++ Δ') (B₂ ++ Θ'') → Der σ true C Δ' Θ'') :
    CraigStmt C Δ Θ := by
  have key : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), P Δ₁ Θ₁ → Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ →
      HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C → ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M :=
    fun _ _ _ _ hp sΔ sΘ h₁ h₂ =>
      two₁ ih₁ ih₂ sΔ sΘ h₁ h₂ (HypsIn.app_left (on hp h₁)) (HypsIn.app_right (on hp h₁))
        (fun r ⟨y, hy, ho⟩ => occ hp r ⟨y, List.mem_append_left _ hy, ho⟩)
        (fun r ⟨y, hy, ho⟩ => occ hp r ⟨y, List.mem_append_right _ hy, ho⟩)
        fun hs d₁ d₂ => R hp hs d₁ d₂
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases hP _ _ _ _ sΔ sΘ with hp | hp
  · exact key _ _ _ _ hp sΔ sΘ h₁ h₂
  · obtain ⟨M, I⟩ := key _ _ _ _ hp (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₂ h₁⟩

/-- A principal formula on the left lies in one part or the other. -/
theorem splitL {Δ Θ : List (Hyp σ)} {x : Hyp σ} (hx : x ∈ Δ) :
    ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ → x ∈ Δ₁ ∨ x ∈ Δ₂ :=
  fun _ _ _ _ sΔ _ => List.mem_append.mp (sΔ hx)

/-- A principal formula on the right lies in one part or the other. -/
theorem splitR {Δ Θ : List (Hyp σ)} {x : Hyp σ} (hx : x ∈ Θ) :
    ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ → x ∈ Θ₁ ∨ x ∈ Θ₂ :=
  fun _ _ _ _ _ sΘ => List.mem_append.mp (sΘ hx)

/-- Symbols of new hypotheses, from the principal formula on the left. -/
theorem occL {Δ' Θ' : List (Hyp σ)} {x : Hyp σ} {r : σ.RelSyms} (hx : x ∈ Δ') (h : x.2.Occ r) :
    Hyps.Occ r (Δ' ++ Θ') := ⟨x, List.mem_append_left _ hx, h⟩

/-- Symbols of new hypotheses, from the principal formula on the right. -/
theorem occR {Δ' Θ' : List (Hyp σ)} {x : Hyp σ} {r : σ.RelSyms} (hx : x ∈ Θ') (h : x.2.Occ r) :
    Hyps.Occ r (Δ' ++ Θ') := ⟨x, List.mem_append_right _ hx, h⟩

/-- The principal formula's place, on the left. -/
theorem inL {Δ' Θ' : List (Hyp σ)} {x : Hyp σ} (hx : x ∈ Δ') (h : HypsIn (Δ' ++ Θ') C) :
    x.1.In C := h x (List.mem_append_left _ hx)

/-- The principal formula's place, on the right. -/
theorem inR {Δ' Θ' : List (Hyp σ)} {x : Hyp σ} (hx : x ∈ Θ') (h : HypsIn (Δ' ++ Θ') C) :
    x.1.In C := h x (List.mem_append_right _ hx)

/-! ### Axioms -/

/-- An equivalence relates a hypothesis to itself. -/
def _root_.V13.Hyp.Equiv.self {x y : Hyp σ} (e : Hyp.Equiv C x y) : Hyp.Equiv C x x :=
  e.trans e.symm

/-- ⭐**The axiom across the parts**: its atom, at its place, is the interpolant. -/
theorem Itp.axCross {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} {x y : Hyp σ} (hat : x.2.IsAtom)
    (hx : x ∈ Δ₁) (hy : y ∈ Θ₂) (e : Hyp.Equiv C x y) : ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M := by
  obtain ⟨ψ, hψ, ⟨e'⟩⟩ := Hyp.atPlace hat e.ends.1
  refine ⟨.atom ⟨_, ψ⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    simp only [MF.atoms, List.mem_singleton] at hz
    subst hz
    exact ⟨_, _, _, le_rfl, rfl, hψ.upFree⟩
  · intro c hc
    simp only [MF.cnf, List.mem_singleton] at hc
    subst hc
    exact ⟨.ax hat hx List.mem_cons_self e'.symm⟩
  · intro c hc
    simp only [MF.dnf, List.mem_singleton] at hc
    subst hc
    exact ⟨.ax hψ List.mem_cons_self hy (e'.trans e)⟩
  · intro r hr
    obtain ⟨z, hz, ho⟩ := hr
    simp only [MF.atoms, List.mem_singleton] at hz
    subst hz
    have ho' := (Hyp.Equiv.occ r e').mp ho
    exact ⟨occL hx ho', occR hy ((Hyp.Equiv.occ r e).mp ho')⟩

/-- The empty interpolant on the right: the first part derives itself. -/
theorem Itp.bot {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d : Der σ true C Δ₁ Θ₁) :
    Itp C Δ₁ Θ₁ Δ₂ Θ₂ .bot where
  piece _ h := nomatch h
  right c hc := by
    simp only [MF.cnf, List.mem_singleton] at hc
    subst hc; exact ⟨d⟩
  left _ h := nomatch h
  occ _ h := nomatch h

/-- The empty interpolant on the left: the second part derives itself. -/
theorem Itp.top {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d : Der σ true C Δ₂ Θ₂) :
    Itp C Δ₁ Θ₁ Δ₂ Θ₂ .top where
  piece _ h := nomatch h
  right _ h := nomatch h
  left c hc := by
    simp only [MF.dnf, List.mem_singleton] at hc
    subst hc; exact ⟨d⟩
  occ _ h := by obtain ⟨_, h, _⟩ := h; exact nomatch h

/-- ⭐**Axioms.** -/
theorem CraigStmt.ax {Δ Θ : List (Hyp σ)} {x y : Hyp σ} (hat : x.2.IsAtom) (hl : x ∈ Δ)
    (hr : y ∈ Θ) (e : Hyp.Equiv C x y) : CraigStmt C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΔ hl) with hx | hx <;>
    rcases List.mem_append.mp (sΘ hr) with hy | hy
  · exact ⟨_, Itp.bot (.ax hat hx hy e)⟩
  · exact Itp.axCross hat hx hy e
  · obtain ⟨M, I⟩ := Itp.axCross (Δ₁ := Δ₂) (Θ₁ := Θ₂) (Δ₂ := Δ₁) (Θ₂ := Θ₁) hat hx hy e
    exact ⟨_, I.swap h₂ h₁⟩
  · exact ⟨_, Itp.top (.ax hat hx hy e)⟩

/-! ### Rules that keep the tree -/

theorem CraigStmt.botL {Δ Θ : List (Hyp σ)} {Γ : Ctx} (hl : ⟨Γ, (.bot : WFF σ Γ)⟩ ∈ Δ) :
    CraigStmt C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ _ _ _
  rcases List.mem_append.mp (sΔ hl) with hx | hx
  · exact ⟨_, Itp.bot (.botL hx)⟩
  · exact ⟨_, Itp.top (.botL hx)⟩

theorem CraigStmt.topR {Δ Θ : List (Hyp σ)} {Γ : Ctx} (hr : ⟨Γ, (.top : WFF σ Γ)⟩ ∈ Θ) :
    CraigStmt C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ _ sΘ _ _
  rcases List.mem_append.mp (sΘ hr) with hx | hx
  · exact ⟨_, Itp.bot (.topR hx)⟩
  · exact ⟨_, Itp.top (.topR hx)⟩

/-- Every new hypothesis is at the principal formula's place. -/
theorem in_all {A : List (Hyp σ)} {Γ : Ctx} (hΓ : Γ.In C) (h : ∀ y ∈ A, y.1 = Γ) :
    HypsIn A C := fun y hy => h y hy ▸ hΓ

theorem CraigStmt.andL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.and ψ⟩ ∈ Δ)
    (ih : CraigStmt C (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Δ) Θ) : CraigStmt C Δ Θ :=
  one (A := [⟨Γ, φ⟩, ⟨Γ, ψ⟩]) (B := []) _ (splitL h) ih
    (fun hp hh => in_all (inL hp hh) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · exact occL hp (Or.inl ho)
      · exact occL hp (Or.inr ho))
    fun hp _ d => .andL hp d

theorem CraigStmt.andR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.and ψ⟩ ∈ Θ)
    (ih₁ : CraigStmt C Δ (⟨Γ, φ⟩ :: Θ)) (ih₂ : CraigStmt C Δ (⟨Γ, ψ⟩ :: Θ)) :
    CraigStmt C Δ Θ :=
  two (A₁ := []) (B₁ := [⟨Γ, φ⟩]) (A₂ := []) (B₂ := [⟨Γ, ψ⟩]) _ (splitR h) ih₁ ih₂
    (fun hp hh => in_all (inR hp hh) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.nil_append, List.mem_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hy
      rcases hy with rfl | rfl
      · exact occR hp (Or.inl ho)
      · exact occR hp (Or.inr ho))
    fun hp hs d₁ d₂ => .andR (hs hp) d₁ d₂

theorem CraigStmt.orL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.or ψ⟩ ∈ Δ)
    (ih₁ : CraigStmt C (⟨Γ, φ⟩ :: Δ) Θ) (ih₂ : CraigStmt C (⟨Γ, ψ⟩ :: Δ) Θ) :
    CraigStmt C Δ Θ :=
  two (A₁ := [⟨Γ, φ⟩]) (B₁ := []) (A₂ := [⟨Γ, ψ⟩]) (B₂ := []) _ (splitL h) ih₁ ih₂
    (fun hp hh => in_all (inL hp hh) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.append_nil, List.mem_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hy
      rcases hy with rfl | rfl
      · exact occL hp (Or.inl ho)
      · exact occL hp (Or.inr ho))
    fun hp _ d₁ d₂ => .orL hp d₁ d₂

theorem CraigStmt.orR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.or ψ⟩ ∈ Θ)
    (ih : CraigStmt C Δ (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Θ)) : CraigStmt C Δ Θ :=
  one (A := []) (B := [⟨Γ, φ⟩, ⟨Γ, ψ⟩]) _ (splitR h) ih
    (fun hp hh => in_all (inR hp hh) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · exact occR hp (Or.inl ho)
      · exact occR hp (Or.inr ho))
    fun hp hs d => .orR (hs hp) d

theorem CraigStmt.impL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.imp ψ⟩ ∈ Δ)
    (ih₁ : CraigStmt C Δ (⟨Γ, φ⟩ :: Θ)) (ih₂ : CraigStmt C (⟨Γ, ψ⟩ :: Δ) Θ) :
    CraigStmt C Δ Θ :=
  two (A₁ := []) (B₁ := [⟨Γ, φ⟩]) (A₂ := [⟨Γ, ψ⟩]) (B₂ := []) _ (splitL h) ih₁ ih₂
    (fun hp hh => in_all (inL hp hh) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.nil_append, List.append_nil, List.mem_append, List.mem_cons,
        List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · exact occL hp (Or.inl ho)
      · exact occL hp (Or.inr ho))
    fun hp _ d₁ d₂ => .impL hp d₁ d₂

theorem CraigStmt.impR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.imp ψ⟩ ∈ Θ)
    (ih : CraigStmt C (⟨Γ, φ⟩ :: Δ) (⟨Γ, ψ⟩ :: Θ)) : CraigStmt C Δ Θ :=
  one (A := [⟨Γ, φ⟩]) (B := [⟨Γ, ψ⟩]) _ (splitR h) ih
    (fun hp hh => in_all (inR hp hh) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hy
      rcases hy with rfl | rfl
      · exact occR hp (Or.inl ho)
      · exact occR hp (Or.inr ho))
    fun hp hs d => .impR (hs hp) d

theorem CraigStmt.allL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {T : VarType} {φ : WFF σ (Γ.bind T)}
    (h : ⟨Γ, .all T φ⟩ ∈ Δ) (hx : Γ.In C) (t : Term σ (Γ.on C hx).toView T)
    (ih : CraigStmt C (⟨Γ.on C hx, (φ.move ((Ctx.inc_on hx).moves.bind T)).inst t⟩ :: Δ) Θ) :
    CraigStmt C Δ Θ :=
  one (A := [⟨_, _⟩]) (B := []) _ (splitL h) ih
    (fun _ _ => in_all (Proof.on_in Γ hx) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
      subst hy
      exact occL hp ((WFF.occ_move r _ φ).mp ((WFF.occ_inst r _ t).mp ho)))
    fun hp _ d => .allL hp hx t d

theorem CraigStmt.exR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {T : VarType} {φ : WFF σ (Γ.bind T)}
    (h : ⟨Γ, .ex T φ⟩ ∈ Θ) (hx : Γ.In C) (t : Term σ (Γ.on C hx).toView T)
    (ih : CraigStmt C Δ (⟨Γ.on C hx, (φ.move ((Ctx.inc_on hx).moves.bind T)).inst t⟩ :: Θ)) :
    CraigStmt C Δ Θ :=
  one (A := []) (B := [⟨_, _⟩]) _ (splitR h) ih
    (fun _ _ => in_all (Proof.on_in Γ hx) (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hy
      subst hy
      exact occR hp ((WFF.occ_move r _ φ).mp ((WFF.occ_inst r _ t).mp ho)))
    fun hp hs d => .exR (hs hp) hx t d

theorem CraigStmt.refl {Δ Θ : List (Hyp σ)} {Γ : Ctx} (hx : Γ.In C)
    (t : Term σ (Γ.on C hx).toView .Var) (ih : CraigStmt C (⟨Γ.on C hx, .eq t t⟩ :: Δ) Θ) :
    CraigStmt C Δ Θ :=
  one (A := [⟨_, _⟩]) (B := []) (fun _ _ => True) (fun _ _ _ _ _ _ => Or.inl trivial) ih
    (fun _ _ => in_all (Proof.on_in Γ hx) (by simp))
    (fun _ r ⟨y, hy, ho⟩ => by
      simp only [List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
      subst hy
      exact ho.elim)
    fun _ _ d => .refl hx t d

theorem CraigStmt.boxL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ : WFF σ Γ.push} (h : ⟨Γ, .box φ⟩ ∈ Δ)
    (hx : Γ.In C) {l : Pos} (ha : C.tree.Arrow Γ.focus l)
    (ih : CraigStmt C (⟨(Γ.on C hx).go l ha, φ.goto (Ctx.inc_on hx) ha (C.thawed l ha.has.2)⟩
      :: Δ) Θ) : CraigStmt C Δ Θ :=
  one (A := [⟨_, _⟩]) (B := []) _ (splitL h) ih
    (fun _ _ => in_all (Γ := (Γ.on C hx).go l ha) ⟨Tree.Le.refl _, rfl⟩ (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
      subst hy
      exact occL hp ((WFF.occ_move r _ φ).mp ho))
    fun hp _ d => .boxL hp hx ha d

theorem CraigStmt.upL {Δ Θ : List (Hyp σ)} {Γ : Ctx} (hh : Γ.past ≠ []) {φ : WFF σ (Γ.down hh)}
    (h : ⟨Γ, .up hh φ⟩ ∈ Δ) (ih : CraigStmt C (⟨Γ.down hh, φ⟩ :: Δ) Θ) : CraigStmt C Δ Θ :=
  one (A := [⟨_, _⟩]) (B := []) _ (splitL h) ih
    (fun hp hh' => in_all (C := C) (Γ := Γ.down hh)
      ⟨(inL hp hh').tree, (inL hp hh').sd⟩ (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
      subst hy
      exact occL hp ho)
    fun hp _ d => .upL hh hp d

theorem CraigStmt.upR {Δ Θ : List (Hyp σ)} {Γ : Ctx} (hh : Γ.past ≠ []) {φ : WFF σ (Γ.down hh)}
    (h : ⟨Γ, .up hh φ⟩ ∈ Θ) (ih : CraigStmt C Δ (⟨Γ.down hh, φ⟩ :: Θ)) : CraigStmt C Δ Θ :=
  one (A := []) (B := [⟨_, _⟩]) _ (splitR h) ih
    (fun hp hh' => in_all (C := C) (Γ := Γ.down hh)
      ⟨(inR hp hh').tree, (inR hp hh').sd⟩ (by simp))
    (fun hp r ⟨y, hy, ho⟩ => by
      simp only [List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hy
      subst hy
      exact occR hp ho)
    fun hp hs d => .upR hh (hs hp) d

theorem CraigStmt.optR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {y : VarSymb} {hy : ∃ X, Γ.Wit y X}
    {φ : WFF σ (Γ.openW y hy)} (h : ⟨Γ, .optx y hy φ⟩ ∈ Θ) (hx : Γ.In C)
    (hy' : ∃ X, (Γ.on C hx).Wit (y.move fun p => p) X)
    (ho : (Γ.on C hx).tree.Opened (y.move fun p => p))
    (ih : CraigStmt C Δ (⟨Γ.on C hx,
      (φ.move ((Ctx.inc_on hx).moves.openW y hy hy')).mono (Ctx.openW_le hy' ho)⟩ :: Θ)) :
    CraigStmt C Δ Θ :=
  one (A := []) (B := [⟨_, _⟩]) _ (splitR h) ih
    (fun _ _ => in_all (Proof.on_in Γ hx) (by simp))
    (fun hp r ⟨z, hz, hoc⟩ => by
      simp only [List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hz
      subst hz
      exact occR hp ((WFF.occ_move r _ φ).mp ((WFF.occ_mono r _ _).mp hoc)))
    fun hp hs d => .optR (hs hp) hx hy' ho d

/-! ### Replacement -/

/-- ⭐**Replacement across the parts**: the equation in the first part, the atom in the second.
    The equation joins the interpolant. -/
theorem CraigStmt.replCross {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} {Γ : Ctx} (hx : Γ.In C)
    {φ : WFF σ ((Γ.on C hx).bind .Var)} (hφ : φ.IsAtom) (s t : Term σ (Γ.on C hx).toView .Var)
    {e a : Hyp σ} (he : e ∈ Δ₁) (ha : a ∈ Δ₂) (hee : Hyp.Equiv C e ⟨Γ.on C hx, .eq s t⟩)
    (haa : Hyp.Equiv C a ⟨Γ.on C hx, φ.inst s⟩)
    (ih : CraigStmt C (⟨Γ.on C hx, φ.inst t⟩ :: Δ) Θ) (sΔ : Δ ⊆ Δ₁ ++ Δ₂) (sΘ : Θ ⊆ Θ₁ ++ Θ₂)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) : ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M := by
  have ho := Proof.on_in Γ hx
  have h₂' : HypsIn ((⟨Γ.on C hx, φ.inst t⟩ :: Δ₂) ++ Θ₂) C := by
    intro y hy
    simp only [List.cons_append, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ho
    · exact h₂ y hy
  obtain ⟨M, I⟩ := ih Δ₁ Θ₁ (⟨Γ.on C hx, φ.inst t⟩ :: Δ₂) Θ₂
    (fun y hy => by
      have := @sΔ y; simp only [List.mem_append, List.mem_cons] at hy this ⊢; tauto) sΘ h₁ h₂'
  obtain ⟨ψ, hψ, ⟨e'⟩⟩ := Hyp.atPlace (x := ⟨Γ.on C hx, .eq s t⟩) trivial ho
  refine ⟨.and (.atom ⟨_, ψ⟩) M, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro y hy
    simp only [MF.atoms, List.cons_append, List.nil_append, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨_, _, _, le_rfl, rfl, hψ.upFree⟩
    · exact I.piece y hy
  · intro c hc
    simp only [MF.cnf, List.cons_append, List.nil_append, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨.ax (x := e) ((Hyp.Equiv.isAtom hee).mpr trivial) he List.mem_cons_self
        (hee.trans e'.symm)⟩
    · exact I.right c hc
  · intro c hc
    simp only [MF.dnf, MF.prod, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    obtain ⟨d⟩ := I.left c' hc'
    have hc'C : HypsIn c' C := fun y hy => I.on y (MF.mem_atoms_of_dnf hc' y hy)
    obtain ⟨d'⟩ := wkn (Δ' := ⟨Γ.on C hx, φ.inst t⟩ :: ([⟨_, ψ⟩] ++ c' ++ Δ₂))
      (Θ' := Θ₂) d
      (fun y hy => by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto)
      (List.Subset.refl _)
      (fun y hy => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hy
        rcases hy with rfl | rfl | hy | hy
        · exact ho
        · exact ⟨Tree.Le.refl _, rfl⟩
        · exact hc'C y hy
        · exact HypsIn.app_left h₂ y hy)
      (HypsIn.app_right h₂)
    exact ⟨.repl hx hφ s t (by simp) (by simp [ha]) e' haa d'⟩
  · intro r hr
    obtain ⟨y, hy, hoc⟩ := hr
    simp only [MF.atoms, List.cons_append, List.nil_append, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ((Hyp.Equiv.occ r e').mp hoc).elim
    · obtain ⟨o₁, z, hz, hz'⟩ := I.occ r ⟨y, hy, hoc⟩
      refine ⟨o₁, ?_⟩
      simp only [List.cons_append, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact occL ha ((Hyp.Equiv.occ r haa).mpr ((WFF.occ_inst r φ s).mpr
          ((WFF.occ_inst r φ t).mp hz')))
      · exact ⟨z, hz, hz'⟩

/-- ⭐**Replacement.** -/
theorem CraigStmt.repl {Δ Θ : List (Hyp σ)} {Γ : Ctx} (hx : Γ.In C)
    {φ : WFF σ ((Γ.on C hx).bind .Var)} (hφ : φ.IsAtom) (s t : Term σ (Γ.on C hx).toView .Var)
    {e a : Hyp σ} (he : e ∈ Δ) (ha : a ∈ Δ) (hee : Hyp.Equiv C e ⟨Γ.on C hx, .eq s t⟩)
    (haa : Hyp.Equiv C a ⟨Γ.on C hx, φ.inst s⟩)
    (ih : CraigStmt C (⟨Γ.on C hx, φ.inst t⟩ :: Δ) Θ) : CraigStmt C Δ Θ := by
  have same : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), e ∈ Δ₁ → a ∈ Δ₁ → Δ ⊆ Δ₁ ++ Δ₂ →
      Θ ⊆ Θ₁ ++ Θ₂ → HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C →
      ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M :=
    fun _ _ _ _ he₁ ha₁ sΔ sΘ h₁ h₂ =>
      one₁ (A := [⟨_, _⟩]) (B := []) ih sΔ sΘ h₁ h₂
        (in_all (Proof.on_in Γ hx) (by simp))
        (fun r ⟨y, hy, ho⟩ => by
          simp only [List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
          subst hy
          exact occL ha₁ ((Hyp.Equiv.occ r haa).mpr ((WFF.occ_inst r φ s).mpr
            ((WFF.occ_inst r φ t).mp ho))))
        fun _ d => .repl hx hφ s t he₁ ha₁ hee haa d
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΔ he) with he' | he' <;>
    rcases List.mem_append.mp (sΔ ha) with ha' | ha'
  · exact same _ _ _ _ he' ha' sΔ sΘ h₁ h₂
  · exact replCross hx hφ s t he' ha' hee haa ih sΔ sΘ h₁ h₂
  · obtain ⟨M, I⟩ := replCross hx hφ s t he' ha' hee haa ih (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₂ h₁⟩
  · obtain ⟨M, I⟩ := same _ _ _ _ he' ha' (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₂ h₁⟩

/-! ## Rereading by cut -/

/-- A hypothesis read alike with another reads alike with the other's reading on the tree. -/
theorem same_on {x y : Hyp σ} (h : Hyp.Same C x y) (hy : y.1.In C) :
    Hyp.Same C x ⟨y.1.on C hy, y.2.wk (Ctx.inc_on hy)⟩ := by
  obtain ⟨hx, hy', Λ, hΛ, i, j, e⟩ := h
  refine ⟨hx, Proof.on_in _ hy, Λ, hΛ, i, j, ?_⟩
  rw [e]
  dsimp only
  rw [WFF.wk_wk, WFF.wk_wk, WFF.wk_wk]

/-- ⭐**A hypothesis on the right exchanged for one that reads alike**, by a cut. -/
theorem sameR {Δ Θ : List (Hyp σ)} {x y : Hyp σ} (d : Der σ true C Δ (x :: Θ))
    (hS : Hyp.Same C y x) (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) :
    Nonempty (Der σ true C Δ (y :: Θ)) := by
  obtain ⟨hy, hx, -⟩ := id hS
  have ho := Proof.on_in x.1 hx
  obtain ⟨d₁⟩ := Der.map (Δ' := Δ) (Θ' := ⟨x.1.on C hx, x.2.wk (Ctx.inc_on hx)⟩ :: y :: Θ) d
    (.of_le (.refl _)) rfl hΔ (HypsIn.cons hx hΘ) hΔ (HypsIn.cons ho (HypsIn.cons hy hΘ))
    (fun z hz => ⟨z, hz, .self z⟩)
    (Hyps.Moved.cons (.on x hx) fun z hz => ⟨z, List.mem_cons_of_mem _ hz, .self z⟩)
  obtain ⟨d₂⟩ := Der.idSame (k := true) _ (Nat.lt_succ_self _) (same_on hS hx).symm
    (List.mem_cons_self (a := ⟨x.1.on C hx, x.2.wk (Ctx.inc_on hx)⟩) (l := Δ))
    (List.mem_cons_self (a := y) (l := Θ))
  exact ⟨.cut rfl hx d₁ d₂⟩

/-- ⭐**A hypothesis on the left exchanged for one that reads alike**, by a cut. -/
theorem sameL {Δ Θ : List (Hyp σ)} {x y : Hyp σ} (d : Der σ true C (x :: Δ) Θ)
    (hS : Hyp.Same C y x) (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) :
    Nonempty (Der σ true C (y :: Δ) Θ) := by
  obtain ⟨hy, hx, -⟩ := id hS
  have ho := Proof.on_in x.1 hx
  obtain ⟨d₁⟩ := Der.map (Δ' := ⟨x.1.on C hx, x.2.wk (Ctx.inc_on hx)⟩ :: y :: Δ) (Θ' := Θ) d
    (.of_le (.refl _)) rfl (HypsIn.cons hx hΔ) hΘ (HypsIn.cons ho (HypsIn.cons hy hΔ)) hΘ
    (Hyps.Moved.cons (.on x hx) fun z hz => ⟨z, List.mem_cons_of_mem _ hz, .self z⟩)
    (fun z hz => ⟨z, hz, .self z⟩)
  obtain ⟨d₂⟩ := Der.idSame (k := true) _ (Nat.lt_succ_self _) (same_on hS hx)
    (List.mem_cons_self (a := y) (l := Δ))
    (List.mem_cons_self (a := ⟨x.1.on C hx, x.2.wk (Ctx.inc_on hx)⟩) (l := Θ))
  exact ⟨.cut rfl hx d₂ d₁⟩

end Der

/-! ## Conjunctions at one context -/

/-- The conjunction of a list of formulas at one context. -/
def WFF.conjF {Λ : Ctx} : List (WFF σ Λ) → WFF σ Λ
  | [] => .top
  | φ :: l => .and φ (WFF.conjF l)

theorem WFF.conjF_move {Λ Λ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (H : Λ.Moves ρ Λ' ν) :
    ∀ l : List (WFF σ Λ), (WFF.conjF l).move H = WFF.conjF (l.map (WFF.move H))
  | [] => rfl
  | φ :: l => by simp only [WFF.conjF, WFF.move, List.map_cons, WFF.conjF_move H l]

theorem WFF.occ_conjF (r : σ.RelSyms) {Λ : Ctx} :
    ∀ l : List (WFF σ Λ), (WFF.conjF l).Occ r ↔ ∃ φ ∈ l, φ.Occ r
  | [] => by simp [WFF.conjF, WFF.Occ]
  | φ :: l => by simp [WFF.conjF, WFF.Occ, WFF.occ_conjF r l]

theorem WFF.upFree_move : {Γ : Ctx} → {ρ : Pos → Pos} → {ν : Root → Name} →
    {Γ' : Ctx} → (h : Γ.Moves ρ Γ' ν) → (φ : WFF σ Γ) → ((φ.move h).UpFree ↔ φ.UpFree)
  | _, _, _, _, _, .atom _ => Iff.rfl
  | _, _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, _, .top => Iff.rfl
  | _, _, _, _, _, .bot => Iff.rfl
  | _, _, _, _, h, .and φ ψ => and_congr (upFree_move h φ) (upFree_move h ψ)
  | _, _, _, _, h, .or φ ψ => and_congr (upFree_move h φ) (upFree_move h ψ)
  | _, _, _, _, h, .imp φ ψ => and_congr (upFree_move h φ) (upFree_move h ψ)
  | _, _, _, _, h, .all T φ => upFree_move (h.bind T) φ
  | _, _, _, _, h, .ex T φ => upFree_move (h.bind T) φ
  | _, _, _, _, h, .box φ => upFree_move h.push φ
  | _, _, _, _, h, .optx y hy φ => upFree_move (h.openW y hy _) φ
  | _, _, _, _, _, .up _ _ => Iff.rfl

theorem WFF.upFree_mono : {Γ Γ' : Ctx} → (h : Γ.Le Γ') → (φ : WFF σ Γ) →
    ((φ.mono h).UpFree ↔ φ.UpFree)
  | _, _, _, .atom _ => Iff.rfl
  | _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, .top => Iff.rfl
  | _, _, _, .bot => Iff.rfl
  | _, _, h, .and φ ψ => and_congr (upFree_mono h φ) (upFree_mono h ψ)
  | _, _, h, .or φ ψ => and_congr (upFree_mono h φ) (upFree_mono h ψ)
  | _, _, h, .imp φ ψ => and_congr (upFree_mono h φ) (upFree_mono h ψ)
  | _, _, h, .all T φ => upFree_mono (h.bind T) φ
  | _, _, h, .ex T φ => upFree_mono (h.bind T) φ
  | _, _, h, .box φ => upFree_mono h.push φ
  | _, _, h, .optx y hy φ => upFree_mono (h.openW y hy _) φ
  | _, _, _, .up _ _ => Iff.rfl

theorem WFF.upFree_conjF {Λ : Ctx} : ∀ l : List (WFF σ Λ), (∀ φ ∈ l, φ.UpFree) →
    (WFF.conjF l).UpFree
  | [], _ => trivial
  | φ :: l, h => ⟨h φ List.mem_cons_self, upFree_conjF l fun ψ hψ => h ψ
      (List.mem_cons_of_mem _ hψ)⟩

namespace Der

/-- ⭐**A conjunction on the right**, from each conjunct. -/
theorem conjR {Λ : Ctx} (hΛ : Λ.In C) {Δ : List (Hyp σ)} :
    ∀ (l : List (WFF σ Λ)) {Θ : List (Hyp σ)}, HypsIn Δ C → HypsIn Θ C →
      (∀ φ ∈ l, Nonempty (Der σ true C Δ (⟨Λ, φ⟩ :: Θ))) →
      Nonempty (Der σ true C Δ (⟨Λ, WFF.conjF l⟩ :: Θ))
  | [], _, _, _, _ => ⟨.topR List.mem_cons_self⟩
  | φ :: l, Θ, hΔ, hΘ, h => by
      have hT : HypsIn (⟨Λ, WFF.conjF (φ :: l)⟩ :: Θ) C := HypsIn.cons hΛ hΘ
      obtain ⟨d₁⟩ := h φ List.mem_cons_self
      obtain ⟨d₂⟩ := conjR hΛ l hΔ hΘ fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)
      obtain ⟨d₁'⟩ := wkn (Θ' := ⟨Λ, φ⟩ :: ⟨Λ, WFF.conjF (φ :: l)⟩ :: Θ) d₁ (List.Subset.refl _)
        (fun y hy => by simp only [List.mem_cons] at hy ⊢; tauto) hΔ (HypsIn.cons hΛ hT)
      obtain ⟨d₂'⟩ := wkn (Θ' := ⟨Λ, WFF.conjF l⟩ :: ⟨Λ, WFF.conjF (φ :: l)⟩ :: Θ) d₂
        (List.Subset.refl _) (fun y hy => by simp only [List.mem_cons] at hy ⊢; tauto) hΔ
        (HypsIn.cons hΛ hT)
      exact ⟨.andR (φ := φ) (ψ := WFF.conjF l) List.mem_cons_self d₁' d₂'⟩

/-- ⭐**A conjunction on the left**, as its conjuncts. -/
theorem conjL {Λ : Ctx} (hΛ : Λ.In C) {Θ : List (Hyp σ)} :
    ∀ (l : List (WFF σ Λ)) {Δ : List (Hyp σ)}, HypsIn Δ C → HypsIn Θ C →
      Nonempty (Der σ true C (l.map (fun φ => (⟨Λ, φ⟩ : Hyp σ)) ++ Δ) Θ) →
      Nonempty (Der σ true C (⟨Λ, WFF.conjF l⟩ :: Δ) Θ)
  | [], Δ, hΔ, hΘ, ⟨d⟩ => wkn d (fun y hy => List.mem_cons_of_mem _ hy) (List.Subset.refl _)
      (HypsIn.cons hΛ hΔ) hΘ
  | φ :: l, Δ, hΔ, hΘ, ⟨d⟩ => by
      have hc : HypsIn (⟨Λ, WFF.conjF (φ :: l)⟩ :: Δ) C := HypsIn.cons hΛ hΔ
      have hl : HypsIn (l.map (fun φ => (⟨Λ, φ⟩ : Hyp σ))) C := fun y hy => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; exact hΛ
      obtain ⟨d₁⟩ := wkn (Δ' := l.map (fun φ => (⟨Λ, φ⟩ : Hyp σ)) ++
          (⟨Λ, φ⟩ :: ⟨Λ, WFF.conjF (φ :: l)⟩ :: Δ)) d
        (fun y hy => by
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hy ⊢
          tauto)
        (List.Subset.refl _) (hypsIn_append hl (HypsIn.cons hΛ hc)) hΘ
      obtain ⟨d₂⟩ := conjL hΛ l (HypsIn.cons hΛ hc) hΘ ⟨d₁⟩
      obtain ⟨d₃⟩ := wkn (Δ' := ⟨Λ, φ⟩ :: ⟨Λ, WFF.conjF l⟩ :: ⟨Λ, WFF.conjF (φ :: l)⟩ :: Δ) d₂
        (fun y hy => by simp only [List.mem_cons] at hy ⊢; tauto) (List.Subset.refl _)
        (HypsIn.cons hΛ (HypsIn.cons hΛ hc)) hΘ
      exact ⟨.andL (φ := φ) (ψ := WFF.conjF l) List.mem_cons_self d₃⟩

/-! ## `◇` on either side -/

/-- ⭐**`◇χ` on the right**, from `χ` at the end of a move. -/
theorem diaR {E P : Ctx} (hP : P.In E) {l : Pos} (ha : E.tree.Arrow P.focus l)
    (χ : WFF σ P.push) {Δ Θ : List (Hyp σ)} (hΔ : HypsIn Δ E) (hΘ : HypsIn Θ E)
    (d : Der σ true E Δ (⟨(P.on E hP).go l ha,
      χ.goto (Ctx.inc_on hP) ha (E.thawed l ha.has.2)⟩ :: Θ)) :
    Nonempty (Der σ true E Δ (⟨P, χ.dia⟩ :: Θ)) := by
  have hG : ((P.on E hP).go l ha).In E := ⟨Tree.Le.refl _, rfl⟩
  have hb : HypsIn (⟨P, WFF.box χ.neg⟩ :: Δ) E := HypsIn.cons hP hΔ
  have ht : HypsIn (⟨P, (WFF.bot : WFF σ P)⟩ :: ⟨P, χ.dia⟩ :: Θ) E :=
    HypsIn.cons hP (HypsIn.cons hP hΘ)
  obtain ⟨d₁⟩ := wkn (Δ' := ⟨(P.on E hP).go l ha, χ.neg.goto (Ctx.inc_on hP) ha
      (E.thawed l ha.has.2)⟩ :: ⟨P, WFF.box χ.neg⟩ :: Δ)
    (Θ' := ⟨(P.on E hP).go l ha, χ.goto (Ctx.inc_on hP) ha (E.thawed l ha.has.2)⟩ ::
      ⟨P, (WFF.bot : WFF σ P)⟩ :: ⟨P, χ.dia⟩ :: Θ) d
    (fun y hy => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
    (fun y hy => by simp only [List.mem_cons] at hy ⊢; tauto)
    (HypsIn.cons hG hb) (HypsIn.cons hG ht)
  have d₂ : Der σ true E (⟨(P.on E hP).go l ha, χ.neg.goto (Ctx.inc_on hP) ha
      (E.thawed l ha.has.2)⟩ :: ⟨P, WFF.box χ.neg⟩ :: Δ)
      (⟨P, (WFF.bot : WFF σ P)⟩ :: ⟨P, χ.dia⟩ :: Θ) :=
    .impL (Γ := (P.on E hP).go l ha) (φ := χ.goto (Ctx.inc_on hP) ha (E.thawed l ha.has.2))
      (ψ := .bot) List.mem_cons_self d₁ (.botL List.mem_cons_self)
  exact ⟨.impR (Γ := P) (φ := WFF.box χ.neg) (ψ := .bot) List.mem_cons_self
    (.boxL List.mem_cons_self hP ha d₂)⟩

/-- ⭐**`◇χ` on the left**, from `χ` up a new branch. -/
theorem diaL {P : Ctx} (hP : P.In C) (χ : WFF σ P.push) {Δ Θ : List (Hyp σ)}
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C)
    (d : Der σ true (P.on C hP).push
      (⟨(P.on C hP).push, χ.move ((Ctx.inc_on hP).moves.push)⟩ :: Δ) Θ) :
    Nonempty (Der σ true C (⟨P, χ.dia⟩ :: Δ) Θ) := by
  have hC : C.In (P.on C hP).push := ⟨(P.on C hP).toView.tree_push false, rfl⟩
  have hPu : (P.on C hP).push.In (P.on C hP).push := Ctx.In.refl _
  have hd : HypsIn (⟨P, χ.dia⟩ :: Δ) C := HypsIn.cons hP hΔ
  obtain ⟨d₁⟩ := wkn (Δ' := ⟨(P.on C hP).push, χ.move ((Ctx.inc_on hP).moves.push)⟩ ::
      ⟨P, χ.dia⟩ :: Δ)
    (Θ' := ⟨(P.on C hP).push, (WFF.bot : WFF σ (P.on C hP).push)⟩ ::
      ⟨(P.on C hP).push, χ.neg.move ((Ctx.inc_on hP).moves.push)⟩ :: ⟨P, WFF.box χ.neg⟩ :: Θ) d
    (fun y hy => by simp only [List.mem_cons] at hy ⊢; tauto)
    (fun y hy => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
    (HypsIn.cons hPu (HypsIn.mono hd hC))
    (HypsIn.cons hPu (HypsIn.cons hPu (HypsIn.cons (hP.trans hC) (HypsIn.mono hΘ hC))))
  have d₂ : Der σ true C (⟨P, χ.dia⟩ :: Δ) (⟨P, WFF.box χ.neg⟩ :: Θ) :=
    .boxR List.mem_cons_self hP (.impR (Γ := (P.on C hP).push)
      (φ := χ.move ((Ctx.inc_on hP).moves.push)) (ψ := .bot) List.mem_cons_self d₁)
  exact ⟨.impL (Γ := P) (φ := WFF.box χ.neg) (ψ := .bot) List.mem_cons_self d₂
    (.botL List.mem_cons_self)⟩

end Der

/-! ## Pieces moved and lowered -/

/-- A move along the identity, out of a context with no route. -/
theorem Ctx.moves_of {X Y : Ctx} (hp : X.past = []) (h : X.tree.Le Y.tree)
    (hf : X.focus = Y.focus) (hsd : X.sd = Y.sd) : X.Moves (fun p => p) Y :=
  ⟨⟨hf.symm, .of_le h⟩, hsd, by rw [hp]; exact List.nil_prefix⟩

/-- ⭐**A piece moved along a move that fixes its positions reads the same**, from no route. -/
theorem Hyp.same_moved {E Y : Ctx} {x : Hyp σ} (hx : x.1.In E) (hY : Y.In E)
    (hp : x.1.past = []) (hf : x.1.focus = Y.focus) {ρ : Pos → Pos} (K : x.1.Moves ρ Y)
    (e : ∀ p, x.1.tree.Has p → ρ p = p) : Hyp.Same E ⟨Y, x.2.move K⟩ x := by
  have K' : x.1.Moves (fun p => p) (Y.on E hY) := Ctx.moves_of hp hx.tree hf hx.sd
  have inc : (x.1.on E hx).Inc (Y.on E hY) := ⟨⟨Tree.Le.refl _, hf⟩, rfl, by
    change x.1.past <+: Y.past; rw [hp]; exact List.nil_prefix⟩
  refine Hyp.Same.symm (Hyp.Same.of_ext ⟨hx, hY, inc, ?_⟩)
  dsimp only
  unfold WFF.wk
  have e₂ : WFF.move (Ctx.inc_on hY).moves (x.2.move K) = x.2.move K' :=
    WFF.move_move x.2 K (Ctx.inc_on hY).moves K' fun p hp' => e p hp'
  rw [WFF.move_move x.2 (Ctx.inc_on hx).moves inc.moves K' (fun _ _ => rfl), e₂]

/-- ⭐**A formula and its weakening read the same.** -/
theorem Hyp.same_mono {E X Y : Ctx} (h : X.Le Y) (φ : WFF σ X) (hX : X.In E) (hY : Y.In E) :
    Hyp.Same E ⟨X, φ⟩ ⟨Y, φ.mono h⟩ := by
  have inc : (X.on E hX).Inc (Y.on E hY) := ⟨⟨Tree.Le.refl _, h.view.focus⟩, rfl, h.past⟩
  refine Hyp.Same.of_ext ⟨hX, hY, inc, ?_⟩
  dsimp only
  rw [← WFF.wk_le h φ, WFF.wk_wk, WFF.wk_wk]

/-- A piece lowered: its formula, weakened back, is the piece's. -/
def Hyp.Lowered (x' x : Hyp σ) : Prop := ∃ h : x'.1.Le x.1, x.2 = x'.2.mono h

theorem Hyp.Lowered.same {E : Ctx} {x' x : Hyp σ} (h : Hyp.Lowered x' x) (hx' : x'.1.In E)
    (hx : x.1.In E) : Hyp.Same E x' x := by
  obtain ⟨X', φ'⟩ := x'
  obtain ⟨X, φ⟩ := x
  obtain ⟨h, e⟩ := h
  change X'.Le X at h
  change φ = φ'.mono h at e
  subst e
  exact Hyp.same_mono h φ' hx' hx

theorem Hyp.Lowered.occ {x' x : Hyp σ} (h : Hyp.Lowered x' x) (r : σ.RelSyms) :
    x'.2.Occ r ↔ x.2.Occ r := by
  obtain ⟨h, e⟩ := h
  rw [e, WFF.occ_mono]

/-! ## Lists -/

theorem List.exists_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ (L : List β), (∀ x ∈ L, ∃ y, R y x) → ∃ L' : List α, List.Forall₂ R L' L
  | [], _ => ⟨[], .nil⟩
  | x :: L, h => by
      obtain ⟨y, hy⟩ := h x List.mem_cons_self
      obtain ⟨L', hL'⟩ := List.exists_forall₂ L fun z hz => h z (List.mem_cons_of_mem _ hz)
      exact ⟨y :: L', .cons hy hL'⟩

theorem List.forall₂_pmap {α β : Type*} {P : β → Prop} {R : α → β → Prop}
    (g : ∀ x, P x → α) : ∀ (L : List β) (hL : ∀ x ∈ L, P x),
      (∀ x (hm : x ∈ L), R (g x (hL x hm)) x) → List.Forall₂ R (L.pmap g hL) L
  | [], _, _ => .nil
  | x :: L, _, h => .cons (h x List.mem_cons_self)
      (List.forall₂_pmap g L _ fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem _root_.List.Forall₂.memL {α β : Type*} {R : α → β → Prop} {L' : List α} {L : List β}
    (h : List.Forall₂ R L' L) {y : α} (hy : y ∈ L') : ∃ x ∈ L, R y x := by
  induction h with
  | nil => cases hy
  | cons hr _ ih =>
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨_, List.mem_cons_self, hr⟩
      · obtain ⟨x, hx, h⟩ := ih hy; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-! ## Multiformulas: conjunctions of pieces, transversals -/

namespace MF

/-- The conjunction of a list of pieces. -/
def conj : List (Hyp σ) → MF σ
  | [] => .top
  | x :: L => .and (.atom x) (conj L)

theorem atoms_conj : ∀ L : List (Hyp σ), (conj L).atoms = L
  | [] => rfl
  | x :: L => by simp only [conj, atoms, atoms_conj L, List.singleton_append]

theorem dnf_conj : ∀ L : List (Hyp σ), (conj L).dnf = [L]
  | [] => rfl
  | x :: L => by simp only [conj, dnf, dnf_conj L, prod, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.append_nil, List.singleton_append]

theorem cnf_conj : ∀ L : List (Hyp σ), (conj L).cnf = L.map ([·])
  | [] => rfl
  | x :: L => by simp only [conj, cnf, cnf_conj L, List.map_cons, List.singleton_append]

/-- ⭐**Every transversal of the disjunctive normal form holds a clause of the conjunctive one.** -/
theorem transversal : ∀ (M : MF σ) (S : List (Hyp σ)), (∀ d ∈ M.dnf, ∃ x ∈ d, x ∈ S) →
    ∃ c ∈ M.cnf, c ⊆ S
  | atom x, S, h => by
      obtain ⟨y, hy, hS⟩ := h [x] (by simp [dnf])
      simp only [List.mem_singleton] at hy
      refine ⟨[x], by simp [cnf], fun z hz => ?_⟩
      simp only [List.mem_singleton] at hz
      rw [hz, ← hy]; exact hS
  | top, S, h => by
      obtain ⟨y, hy, -⟩ := h [] (by simp [dnf])
      cases hy
  | bot, _, _ => ⟨[], by simp [cnf], List.nil_subset _⟩
  | and M N, S, h => by
      classical
      by_cases hM : ∀ d ∈ M.dnf, ∃ x ∈ d, x ∈ S
      · obtain ⟨c, hc, hcS⟩ := transversal M S hM
        exact ⟨c, by simp [cnf, hc], hcS⟩
      by_cases hN : ∀ d ∈ N.dnf, ∃ x ∈ d, x ∈ S
      · obtain ⟨c, hc, hcS⟩ := transversal N S hN
        exact ⟨c, by simp [cnf, hc], hcS⟩
      push_neg at hM hN
      obtain ⟨d, hd, hdS⟩ := hM
      obtain ⟨e, he, heS⟩ := hN
      obtain ⟨x, hx, hxS⟩ := h (d ++ e) (by
        simp only [dnf, prod, List.mem_flatMap, List.mem_map]; exact ⟨d, hd, e, he, rfl⟩)
      rcases List.mem_append.mp hx with hx | hx
      · exact absurd hxS (hdS x hx)
      · exact absurd hxS (heS x hx)
  | or M N, S, h => by
      obtain ⟨c₁, hc₁, h₁⟩ := transversal M S fun d hd => h d (by simp [dnf, hd])
      obtain ⟨c₂, hc₂, h₂⟩ := transversal N S fun d hd => h d (by simp [dnf, hd])
      refine ⟨c₁ ++ c₂, ?_, List.append_subset.mpr ⟨h₁, h₂⟩⟩
      simp only [cnf, prod, List.mem_flatMap, List.mem_map]
      exact ⟨c₁, hc₁, c₂, hc₂, rfl⟩

end MF

namespace Der

/-- ⭐**Hypotheses on the left exchanged for ones that read alike**, one by one. -/
theorem sameLs {Θ : List (Hyp σ)} (hΘ : HypsIn Θ C) : ∀ {L' L : List (Hyp σ)},
    List.Forall₂ (fun y x => Hyp.Same C y x) L' L → ∀ {Δ : List (Hyp σ)}, HypsIn L C →
      HypsIn L' C → HypsIn Δ C → Nonempty (Der σ true C (L ++ Δ) Θ) →
      Nonempty (Der σ true C (L' ++ Δ) Θ)
  | _, _, .nil, _, _, _, _, d => d
  | y :: L', x :: L, .cons hS h, Δ, hL, hL', hΔ, ⟨d⟩ => by
      have hx : x.1.In C := hL x List.mem_cons_self
      have hy : y.1.In C := hL' y List.mem_cons_self
      have hLt : HypsIn L C := fun z hz => hL z (List.mem_cons_of_mem _ hz)
      have hL't : HypsIn L' C := fun z hz => hL' z (List.mem_cons_of_mem _ hz)
      obtain ⟨d₁⟩ := wkn (Δ' := L ++ x :: Δ) d
        (fun z hz => by simp only [List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto)
        (List.Subset.refl _) (hypsIn_append hLt (HypsIn.cons hx hΔ)) hΘ
      obtain ⟨d₂⟩ := sameLs hΘ h (Δ := x :: Δ) hLt hL't (HypsIn.cons hx hΔ) ⟨d₁⟩
      obtain ⟨d₃⟩ := wkn (Δ' := x :: (L' ++ Δ)) d₂
        (fun z hz => by simp only [List.mem_cons, List.mem_append] at hz ⊢; tauto)
        (List.Subset.refl _) (HypsIn.cons hx (hypsIn_append hL't hΔ)) hΘ
      exact sameL d₃ hS (hypsIn_append hL't hΔ) hΘ

/-! ## A new branch: the pieces at the new leaf pushed to its parent -/

theorem upd_id_self (a p : Pos) : upd (fun p => p) a a p = p := by
  unfold upd; split_ifs with h
  · exact h.symm
  · rfl

/-- A piece's context: a place of the tree, with no route. -/
theorem _root_.V13.Piece.facts {E : Ctx} {x : Hyp σ} (h : Piece E x) :
    x.1.past = [] ∧ x.1.tree = E.tree ∧ x.1.In E := by
  obtain ⟨q, hq, b, hb, e, -⟩ := h
  rw [e]; exact ⟨rfl, rfl, Tree.Le.refl _, rfl⟩

section branch

variable {C E : Ctx} {w : Pos} (hw : C.tree.Has w)

/-- ⭐**A piece at the new leaf moves to the body of `□` at its parent's place.** -/
theorem Piece.toLeaf (hT : E.tree = C.tree.add (C.bd :: w) false) {x : Hyp σ} (hx : Piece E x)
    (hf : x.1.focus = C.bd :: w) : x.1.Moves (fun p => p) (C.place w hw C.bd le_rfl).push := by
  obtain ⟨q, hq, b, hb, e, -⟩ := hx
  obtain ⟨X, φ⟩ := x
  dsimp only at e hf ⊢
  subst e
  exact Ctx.moves_of rfl (by change E.tree.Le _; rw [hT]; exact Tree.Le.refl _) hf
    (by change E.tree.nextSlot = _; rw [hT]; rfl)

/-- ⭐⭐**A piece away from the new leaf is lowered** to the tree without it (K, D, T, 4). -/
theorem Piece.lower (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
    (hT : E.tree = C.tree.add (C.bd :: w) false) (hbd : C.bd ≤ E.bd) {x : Hyp σ}
    (hx : Piece E x) (hf : x.1.focus ≠ C.bd :: w) : ∃ x', Piece C x' ∧ Hyp.Lowered x' x := by
  obtain ⟨X, ψ⟩ := x
  obtain ⟨q, hq, b, hb, e, hu⟩ := hx
  dsimp only at e hf hu
  subst e
  change q ≠ C.bd :: w at hf
  have hq' : C.tree.Has q := (Tree.has_add (hT ▸ hq)).resolve_left hf
  have hL : C.tree.Le E.tree := by rw [hT]; exact Tree.le_add (C.not_has_bd w) false
  have hsd : C.sd = E.sd := by change C.tree.nextSlot = E.tree.nextSlot; rw [hT]; rfl
  have hag : ∀ p, p <:+ q → C.tree.at p = E.tree.at p := by
    intro p hp
    rw [hT, Tree.at_add, if_neg]
    rintro rfl
    exact Nat.lt_irrefl _ (C.good.boxes q hq' C.bd (hp.subset List.mem_cons_self))
  refine ⟨⟨C.place q hq' b (hbd.trans hb),
    WFF.lowerPath hB h5 hL hsd hq' hq (hbd.trans hb) hb hag ψ hu⟩,
    ⟨q, hq', b, hbd.trans hb, rfl, ?_⟩, ⟨Ctx.place_le hL hsd hq' hq (hbd.trans hb) hb, ?_⟩⟩
  · dsimp only
    rw [← WFF.upFree_mono (Ctx.place_le hL hsd hq' hq (hbd.trans hb) hb), WFF.mono_lowerPath]
    exact hu
  · exact (WFF.mono_lowerPath hB h5 hL hsd hq' hq (hbd.trans hb) hb hag ψ hu).symm

/-- A piece at the leaf, moved to the body of `□` and then along any move that fixes the leaf,
    reads the same. -/
theorem Piece.same_leaf {S Y : Ctx} {x : Hyp σ} (hxS : x.1.In S) (hY : Y.In S)
    (hp : x.1.past = []) (hf : x.1.focus = Y.focus) (hx : x.1.Moves (fun p => p) (C.place w hw
      C.bd le_rfl).push) {ρ : Pos → Pos} (H : (C.place w hw C.bd le_rfl).push.Moves ρ Y)
    (hρ : ∀ p, ρ p = p) (hxY : x.1.tree.Le Y.tree) (hsd : x.1.sd = Y.sd) :
    Hyp.Same S ⟨Y, (x.2.move hx).move H⟩ x := by
  have K₀ : x.1.Moves (fun p => p) Y := Ctx.moves_of hp hxY hf hsd
  rw [WFF.move_move x.2 hx H K₀ fun p _ => hρ p]
  exact Hyp.same_moved hxS hY hp hf K₀ fun _ _ => rfl

include hw in
/-- ⭐⭐**The pieces of a new branch, pushed to its parent**: for clauses `D` (a disjunctive
    normal form) on the tree with the new leaf, a multiformula on the tree without it, each of
    its dual clauses derived from a clause of `D` (`◇` opens the leaf again) and each of its
    clauses from every transversal of `D` (the leaf made by `□R` or seriality, then `□L`). -/
theorem branchN (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
    (hT : E.tree = C.tree.add (C.bd :: w) false) (hbd : C.bd ≤ E.bd) :
    ∀ D : List (List (Hyp σ)), (∀ d ∈ D, ∀ x ∈ d, Piece E x) → ∃ N : MF σ,
      (∀ x ∈ N.atoms, Piece C x) ∧ (∀ r, N.Occ r → ∃ d ∈ D, Hyps.Occ r d) ∧
      (∀ {Δ Θ : List (Hyp σ)}, HypsIn Δ C → HypsIn Θ C →
        (∀ d ∈ D, Nonempty (Der σ true E (d ++ Δ) Θ)) →
        ∀ k ∈ N.dnf, Nonempty (Der σ true C (k ++ Δ) Θ)) ∧
      (∀ {Δ Θ : List (Hyp σ)}, HypsIn Δ E → HypsIn Θ E →
        (∀ S : List (Hyp σ), (∀ d ∈ D, ∃ x ∈ d, x ∈ S) → (∀ x ∈ S, ∃ d ∈ D, x ∈ d) →
          Nonempty (Der σ true E Δ (S ++ Θ))) →
        ∀ K ∈ N.cnf, Nonempty (Der σ true E Δ (K ++ Θ)))
  | [], _ => ⟨.bot, fun _ h => by simp [MF.atoms] at h,
      fun _ h => by obtain ⟨_, h, _⟩ := h; simp [MF.atoms] at h,
      fun _ _ _ _ h => by simp [MF.dnf] at h,
      fun _ _ h K hK => by
        simp only [MF.cnf, List.mem_singleton] at hK
        subst hK
        exact h [] (fun _ h => by cases h) (fun _ h => by cases h)⟩
  | d :: D, hD => by
      classical
      have hd : ∀ x ∈ d, Piece E x := hD d List.mem_cons_self
      obtain ⟨N', pN, oN, lN, rN⟩ := branchN hB h5 hT hbd D
        fun d' h' => hD d' (List.mem_cons_of_mem _ h')
      have hL : C.tree.Le E.tree := by rw [hT]; exact Tree.le_add (C.not_has_bd w) false
      have hsd : C.sd = E.sd := by change C.tree.nextSlot = E.tree.nextSlot; rw [hT]; rfl
      have hCE : C.In E := ⟨hL, hsd⟩
      let P := C.place w hw C.bd le_rfl
      have hPC : P.In C := ⟨Tree.Le.refl _, rfl⟩
      have hPE : P.In E := hPC.trans hCE
      let A := d.filter fun x => decide (x.1.focus = C.bd :: w)
      let B := d.filter fun x => !decide (x.1.focus = C.bd :: w)
      have hAd : ∀ x ∈ A, x ∈ d ∧ x.1.focus = C.bd :: w := fun x hx => by
        simpa [A] using List.mem_filter.mp hx
      have hBd : ∀ x ∈ B, x ∈ d ∧ x.1.focus ≠ C.bd :: w := fun x hx => by
        simpa [B] using List.mem_filter.mp hx
      have hdAB : d ⊆ A ++ B := fun x hx => by
        by_cases e : x.1.focus = C.bd :: w
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hx, by simp [e]⟩)
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx, by simp [e]⟩)
      have hA : ∀ x ∈ A, x.1.Moves (fun p => p) P.push := fun x hx =>
        Piece.toLeaf hw hT (hd x (hAd x hx).1) (hAd x hx).2
      obtain ⟨B', hBB⟩ := List.exists_forall₂
        (R := fun x' x => Piece C x' ∧ Hyp.Lowered x' x ∧ Piece E x) B fun x hx =>
          (Piece.lower hB h5 hT hbd (hd x (hBd x hx).1) (hBd x hx).2).imp fun _ h =>
            ⟨h.1, h.2, hd x (hBd x hx).1⟩
      have hB'C : HypsIn B' C := fun y hy => by
        obtain ⟨_, -, h, -⟩ := hBB.memL hy; exact h.in
      have hdE : HypsIn d E := fun x hx => (hd x hx).in
      let χ : WFF σ P.push := WFF.conjF (A.pmap (fun x hx => x.2.move hx) hA)
      have hχ : χ.UpFree := WFF.upFree_conjF _ fun φ hφ => by
        obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ
        obtain ⟨_, _, _, _, _, hu⟩ := hd x (hAd x hx).1
        exact (WFF.upFree_move _ _).mpr hu
      refine ⟨.or (.and (.atom ⟨P, χ.dia⟩) (MF.conj B')) N', ?_, ?_, ?_, ?_⟩
      · -- pieces
        intro y hy
        simp only [MF.atoms, MF.atoms_conj, List.mem_append, List.mem_singleton] at hy
        rcases hy with (rfl | hy) | hy
        · exact ⟨w, hw, C.bd, le_rfl, rfl, ⟨hχ, trivial⟩, trivial⟩
        · obtain ⟨_, -, h, -⟩ := hBB.memL hy; exact h
        · exact pN y hy
      · -- relation symbols
        rintro r ⟨y, hy, ho⟩
        simp only [MF.atoms, MF.atoms_conj, List.mem_append, List.mem_singleton] at hy
        rcases hy with (rfl | hy) | hy
        · simp only [WFF.dia, WFF.neg, WFF.Occ, or_false] at ho
          obtain ⟨φ, hφ, ho⟩ := (WFF.occ_conjF r _).mp ho
          obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ
          exact ⟨d, List.mem_cons_self, x, (hAd x hx).1, (WFF.occ_move r _ _).mp ho⟩
        · obtain ⟨x, hx, -, hl, -⟩ := hBB.memL hy
          exact ⟨d, List.mem_cons_self, x, (hBd x hx).1, (hl.occ r).mp ho⟩
        · obtain ⟨d', hd', h⟩ := oN r ⟨y, hy, ho⟩
          exact ⟨d', List.mem_cons_of_mem _ hd', h⟩
      · -- the second part: `◇` on the left
        intro Δ Θ hΔ hΘ h k hk
        simp only [MF.dnf, MF.dnf_conj, MF.prod, List.flatMap_cons, List.flatMap_nil,
          List.map_cons, List.map_nil, List.append_nil, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hk
        rcases hk with rfl | hk
        · let F := (P.on C hPC).push
          have hCF : C.In F := ⟨(P.on C hPC).toView.tree_push false, rfl⟩
          have hEFt : E.tree.Le F.tree := by
            change E.tree.Le (C.tree.add _ false); rw [hT]; exact Tree.Le.refl _
          have hEFs : E.sd = F.sd := by
            change E.tree.nextSlot = (C.tree.add _ false).nextSlot; rw [hT]; rfl
          have hEF : E.In F := ⟨hEFt, hEFs⟩
          have hFF : F.In F := Ctx.In.refl _
          have hΔF := HypsIn.mono hΔ hCF
          have hΘF := HypsIn.mono hΘ hCF
          have hB'F := HypsIn.mono hB'C hCF
          let Hp := (Ctx.inc_on hPC).moves.push
          let A'' := A.pmap (fun x hx => (⟨F, (x.2.move hx).move Hp⟩ : Hyp σ)) hA
          have hA''F : HypsIn A'' F := fun y hy => by
            obtain ⟨_, _, rfl⟩ := List.mem_pmap.mp hy; exact hFF
          have hAF : HypsIn A F := fun x hx => ((hd x (hAd x hx).1).in).trans hEF
          have hBF : HypsIn B F := fun x hx => ((hd x (hBd x hx).1).in).trans hEF
          obtain ⟨d₀⟩ := h d List.mem_cons_self
          obtain ⟨d₁⟩ := retree (C' := F) (Δ' := A ++ (B ++ Δ)) (Θ' := Θ) d₀ hEF.tree hEF.sd
            (hypsIn_append hdE (HypsIn.mono hΔ hCE)) (HypsIn.mono hΘ hCE)
            (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · rw [← List.append_assoc]; exact List.mem_append_left _ (hdAB hx)
              · simp [hx])
            (List.Subset.refl _) (hypsIn_append hAF (hypsIn_append hBF hΔF)) hΘF
          obtain ⟨d₂⟩ := sameLs (C := F) hΘF (L' := A'') (L := A)
            (List.forall₂_pmap _ A hA fun x hx => by
              obtain ⟨hp, ht, hxE⟩ := (hd x (hAd x hx).1).facts
              exact Piece.same_leaf hw (hxE.trans hEF) hFF hp (hAd x hx).2 (hA x hx) Hp
                (fun p => upd_id_self _ p) (by rw [ht]; exact hEF.tree) (hxE.sd.trans hEF.sd))
            hAF hA''F (hypsIn_append hBF hΔF) ⟨d₁⟩
          obtain ⟨d₃⟩ := wkn (Δ' := B ++ (A'' ++ Δ)) d₂
            (fun z hz => by simp only [List.mem_append] at hz ⊢; tauto) (List.Subset.refl _)
            (hypsIn_append hBF (hypsIn_append hA''F hΔF)) hΘF
          obtain ⟨d₄⟩ := sameLs (C := F) hΘF (L' := B') (L := B)
            (hBB.imp fun {y x} h => h.2.1.same (h.1.in.trans hCF) (h.2.2.in.trans hEF))
            hBF hB'F (hypsIn_append hA''F hΔF) ⟨d₃⟩
          obtain ⟨d₅⟩ := wkn (Δ' := A'' ++ (B' ++ Δ)) d₄
            (fun z hz => by simp only [List.mem_append] at hz ⊢; tauto) (List.Subset.refl _)
            (hypsIn_append hA''F (hypsIn_append hB'F hΔF)) hΘF
          have eA : ((A.pmap (fun x hx => x.2.move hx) hA).map (WFF.move Hp)).map
              (fun φ => (⟨F, φ⟩ : Hyp σ)) = A'' := by
            simp only [A'', List.map_pmap]
          obtain ⟨d₆⟩ := conjL hFF ((A.pmap (fun x hx => x.2.move hx) hA).map (WFF.move Hp))
            (Δ := B' ++ Δ) (hypsIn_append hB'F hΔF) hΘF (by rw [eA]; exact ⟨d₅⟩)
          have eχ : χ.move Hp = WFF.conjF ((A.pmap (fun x hx => x.2.move hx) hA).map
              (WFF.move Hp)) := WFF.conjF_move Hp _
          rw [← eχ] at d₆
          obtain ⟨d₇⟩ := diaL hPC χ (hypsIn_append hB'C hΔ) hΘ d₆
          exact ⟨d₇⟩
        · exact lN hΔ hΘ (fun d' hd' => h d' (List.mem_cons_of_mem _ hd')) k hk
      · -- the first part: `◇` on the right
        intro Δ Θ hΔ hΘ h K hK
        simp only [MF.cnf, MF.cnf_conj, MF.prod, List.mem_flatMap, List.mem_map] at hK
        obtain ⟨K₁, hK₁, K₂, hK₂, rfl⟩ := hK
        have hK₁E : HypsIn K₁ E := by
          simp only [List.mem_append, List.mem_singleton, List.mem_map] at hK₁
          rcases hK₁ with rfl | ⟨b', hb', rfl⟩
          · exact HypsIn.cons hPE fun _ h => by cases h
          · exact HypsIn.cons ((hB'C b' hb').trans hCE) fun _ h => by cases h
        have key : ∀ S' : List (Hyp σ), (∀ d ∈ D, ∃ x ∈ d, x ∈ S') →
            (∀ x ∈ S', ∃ d ∈ D, x ∈ d) → Nonempty (Der σ true E Δ (S' ++ (K₁ ++ Θ))) := by
          intro S' hS₁ hS₂
          have hS'E : HypsIn S' E := fun x hx => by
            obtain ⟨d', hd', hx'⟩ := hS₂ x hx
            exact (hD d' (List.mem_cons_of_mem _ hd') x hx').in
          have hSΘ := hypsIn_append hS'E hΘ
          have ext : ∀ x ∈ d, Nonempty (Der σ true E Δ (x :: (S' ++ Θ))) := fun x hx =>
            h (x :: S') (fun d' hd' => by
                rcases List.mem_cons.mp hd' with rfl | hd'
                · exact ⟨x, hx, List.mem_cons_self⟩
                · obtain ⟨z, hz, hzS⟩ := hS₁ d' hd'
                  exact ⟨z, hz, List.mem_cons_of_mem _ hzS⟩)
              (fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz
                · exact ⟨d, List.mem_cons_self, hx⟩
                · obtain ⟨d', hd', h'⟩ := hS₂ z hz
                  exact ⟨d', List.mem_cons_of_mem _ hd', h'⟩)
          simp only [List.mem_append, List.mem_singleton, List.mem_map] at hK₁
          rcases hK₁ with rfl | ⟨b', hb', rfl⟩
          · have ha : E.tree.Arrow P.focus (C.bd :: w) := by
              rw [hT]; exact P.toView.arrow_push false
            let G := (P.on E hPE).go (C.bd :: w) ha
            have hG : G.In E := ⟨Tree.Le.refl _, rfl⟩
            let H₂ := Ctx.push_moves (Ctx.inc_on hPE) ha (E.thawed _ ha.has.2)
            obtain ⟨d₀⟩ := conjR (C := E) hG
              ((A.pmap (fun x hx => x.2.move hx) hA).map (WFF.move H₂)) (Θ := S' ++ Θ) hΔ hSΘ
              (fun φ hφ => by
                obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
                obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ₀
                obtain ⟨hp, ht, hxE⟩ := (hd x (hAd x hx).1).facts
                obtain ⟨d'⟩ := ext x (hAd x hx).1
                exact sameR d' (Piece.same_leaf hw hxE hG hp (hAd x hx).2 (hA x hx) H₂
                  (fun p => upd_id_self _ p) (by rw [ht]; exact Tree.Le.refl _) hxE.sd)
                  hΔ hSΘ)
            have eχ : χ.goto (Ctx.inc_on hPE) ha (E.thawed _ ha.has.2) =
                WFF.conjF ((A.pmap (fun x hx => x.2.move hx) hA).map (WFF.move H₂)) :=
              WFF.conjF_move H₂ _
            rw [← eχ] at d₀
            obtain ⟨d₁⟩ := diaR hPE ha χ hΔ hSΘ d₀
            exact wkn d₁ (List.Subset.refl _)
              (fun z hz => by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) hΔ
              (hypsIn_append hS'E (hypsIn_append hK₁E hΘ))
          · obtain ⟨b, hbB, -, hl, hbE⟩ := hBB.memL hb'
            obtain ⟨d₀⟩ := ext b (hBd b hbB).1
            obtain ⟨d₁⟩ := sameR d₀ (hl.same ((hB'C b' hb').trans hCE) hbE.in) hΔ hSΘ
            exact wkn d₁ (List.Subset.refl _)
              (fun z hz => by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) hΔ
              (hypsIn_append hS'E (hypsIn_append hK₁E hΘ))
        obtain ⟨d₀⟩ := rN hΔ (hypsIn_append hK₁E hΘ) key K₂ hK₂
        have hK₂E : HypsIn K₂ E := fun x hx => ((pN x (MF.mem_atoms_of_cnf hK₂ x hx)).in).trans hCE
        exact wkn d₀ (List.Subset.refl _)
          (fun z hz => by simp only [List.mem_append] at hz ⊢; tauto) hΔ
          (hypsIn_append (hypsIn_append hK₁E hK₂E) hΘ)

include hw in
/-- ⭐⭐**An interpolant across a new branch**: the premise's, its pieces at the new leaf pushed to
    the parent.  `R` is the rule that made the leaf, in the first part. -/
theorem Itp.branch (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
    (hT : E.tree = C.tree.add (C.bd :: w) false) (hbd : C.bd ≤ E.bd)
    {Δ₁ Θ₁ Θ₁' Δ₂ Θ₂ : List (Hyp σ)} {M' : MF σ} (I : Itp E Δ₁ Θ₁' Δ₂ Θ₂ M')
    (h₁' : HypsIn (Δ₁ ++ Θ₁') E) (h₂ : HypsIn (Δ₂ ++ Θ₂) C)
    (R : ∀ K : List (Hyp σ), HypsIn K C → Der σ true E Δ₁ (K ++ Θ₁') →
      Nonempty (Der σ true C Δ₁ (K ++ Θ₁)))
    (hocc : ∀ r, Hyps.Occ r (Δ₁ ++ Θ₁') → Hyps.Occ r (Δ₁ ++ Θ₁)) :
    ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M := by
  obtain ⟨N, pN, oN, lN, rN⟩ := branchN hw hB h5 hT hbd M'.dnf fun d hd x hx =>
    I.piece x (MF.mem_atoms_of_dnf hd x hx)
  refine ⟨N, ⟨pN, fun K hK => ?_, lN (HypsIn.app_left h₂) (HypsIn.app_right h₂) I.left,
    fun r hr => ?_⟩⟩
  · have hKC : HypsIn K C := fun x hx => (pN x (MF.mem_atoms_of_cnf hK x hx)).in
    obtain ⟨d⟩ := rN (HypsIn.app_left h₁') (HypsIn.app_right h₁') (fun S hS₁ hS₂ => by
        obtain ⟨k, hk, hkS⟩ := MF.transversal M' S hS₁
        obtain ⟨e⟩ := I.right k hk
        have hSE : HypsIn S E := fun x hx => by
          obtain ⟨d, hd, hx'⟩ := hS₂ x hx
          exact (I.piece x (MF.mem_atoms_of_dnf hd x hx')).in
        exact wkn e (List.Subset.refl _) (fun z hz => by
            rcases List.mem_append.mp hz with hz | hz
            · exact List.mem_append_left _ (hkS hz)
            · exact List.mem_append_right _ hz)
          (HypsIn.app_left h₁') (hypsIn_append hSE (HypsIn.app_right h₁'))) K hK
    exact R K hKC d
  · obtain ⟨d, hd, y, hy, ho⟩ := oN r hr
    have : M'.Occ r := ⟨y, MF.mem_atoms_of_dnf hd y hy, ho⟩
    exact ⟨hocc r (I.occ r this).1, (I.occ r this).2⟩

end branch

/-! ### The rules that make a new branch -/

/-- ⭐**`□R`** (K, D, T, 4). -/
theorem CraigStmt.boxR (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
    {Δ Θ : List (Hyp σ)} {Γ : Ctx} {φ : WFF σ Γ.push} (h : ⟨Γ, .box φ⟩ ∈ Θ) (hx : Γ.In C)
    (ih : CraigStmt (Γ.on C hx).push Δ (⟨_, φ.move ((Ctx.inc_on hx).moves.push)⟩ :: Θ)) :
    CraigStmt C Δ Θ := by
  have hCE : C.In (Γ.on C hx).push := ⟨(Γ.on C hx).toView.tree_push false, rfl⟩
  have hw : C.tree.Has Γ.focus := (Γ.on C hx).here
  have hφ' : (Γ.on C hx).push.In (Γ.on C hx).push := Ctx.In.refl _
  have key : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), ⟨Γ, .box φ⟩ ∈ Θ₁ → Δ ⊆ Δ₁ ++ Δ₂ →
      Θ ⊆ Θ₁ ++ Θ₂ → HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C →
      ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M := by
    intro Δ₁ Θ₁ Δ₂ Θ₂ hp sΔ sΘ h₁ h₂
    have h₁' : HypsIn (Δ₁ ++ (⟨_, φ.move ((Ctx.inc_on hx).moves.push)⟩ :: Θ₁))
        (Γ.on C hx).push := hypsIn_append (HypsIn.mono (HypsIn.app_left h₁) hCE)
      (HypsIn.cons hφ' (HypsIn.mono (HypsIn.app_right h₁) hCE))
    obtain ⟨M', I⟩ := ih Δ₁ (⟨_, φ.move ((Ctx.inc_on hx).moves.push)⟩ :: Θ₁) Δ₂ Θ₂ sΔ
      (fun y hy => by
        have := @sΘ y; simp only [List.mem_append, List.mem_cons] at hy this ⊢; tauto)
      h₁' (HypsIn.mono h₂ hCE)
    refine Itp.branch hw hB h5 rfl (Nat.le_succ _) I h₁' h₂ (fun K hK d => ?_) ?_
    · obtain ⟨d'⟩ := wkn (Δ' := Δ₁)
        (Θ' := ⟨_, φ.move ((Ctx.inc_on hx).moves.push)⟩ :: (K ++ Θ₁)) d (List.Subset.refl _)
        (fun y hy => by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto)
        (HypsIn.app_left h₁') (HypsIn.cons hφ' (hypsIn_append (HypsIn.mono hK hCE)
          (HypsIn.mono (HypsIn.app_right h₁) hCE)))
      exact ⟨.boxR (List.mem_append_right _ hp) hx d'⟩
    · rintro r ⟨y, hy, ho⟩
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with hy | rfl | hy
      · exact ⟨y, List.mem_append_left _ hy, ho⟩
      · exact occR hp ((WFF.occ_move r _ φ).mp ho)
      · exact ⟨y, List.mem_append_right _ hy, ho⟩
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΘ h) with hp | hp
  · exact key _ _ _ _ hp sΔ sΘ h₁ h₂
  · obtain ⟨M, I⟩ := key _ _ _ _ hp (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₂ h₁⟩

/-- ⭐**Seriality** (D), in the first part whatever the split. -/
theorem CraigStmt.serial (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
    {Δ Θ : List (Hyp σ)} (hD : ModalSys.D = true) {p : Pos} (hp : C.tree.Has p)
    (ih : CraigStmt (C.grow p hp) Δ Θ) : CraigStmt C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  have hCE : C.In (C.grow p hp) := (Ctx.inc_grow C p hp).in
  obtain ⟨M', I⟩ := ih Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ (HypsIn.mono h₁ hCE) (HypsIn.mono h₂ hCE)
  exact Itp.branch hp hB h5 rfl (Nat.le_succ _) I (HypsIn.mono h₁ hCE) h₂
    (fun _ _ d => ⟨.serial hD hp d⟩) fun _ h => h

end Der

end V13
