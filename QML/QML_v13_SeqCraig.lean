import QML.QML_v13_SeqCut
import QML.QML_v13_Lower
import QML.QML_v13_SubstEta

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
  | .allAt _ _ _ φ => φ.Occ r
  | .exAt _ _ _ φ => φ.Occ r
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
  | _, _, _, _, h, .allAt _ hi T φ => occ_move r (h.bindAt hi T) φ
  | _, _, _, _, h, .exAt _ hi T φ => occ_move r (h.bindAt hi T) φ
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
  | _, _, h, .allAt _ hi T φ => occ_mono r (h.bindAt hi T) φ
  | _, _, h, .exAt _ hi T φ => occ_mono r (h.bindAt hi T) φ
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
  | θ, Γ, Δ, h, .allAt i hi T φ =>
      occ_subst r (θ.underAt Γ Δ i) (h.bindAt hi T) φ
  | θ, Γ, Δ, h, .exAt i hi T φ =>
      occ_subst r (θ.underAt Γ Δ i) (h.bindAt hi T) φ
  | θ, _, _, h, .box φ => occ_subst r θ h.push φ
  | θ, _, _, h, .optx y hy φ => occ_subst r θ (h.openW y hy _) φ
  | θ, _, _, h, .up hh φ => occ_subst r θ (h.down hh _) φ

theorem WFF.occ_inst (r : σ.RelSyms) {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T))
    (t : Term σ Γ.toView T) : (φ.inst t).Occ r ↔ φ.Occ r := WFF.occ_subst r _ _ φ

theorem WFF.occ_instFresh (r : σ.RelSyms) {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T)) :
    φ.instFresh.Occ r ↔ φ.Occ r :=
  (WFF.occ_inst r _ _).trans (WFF.occ_mono r _ φ)

theorem WFF.occ_instAt (r : σ.RelSyms) {Γ : Ctx} {i : ℕ} {T : VarType}
    (φ : WFF σ (Γ.bindAt i T)) (t : Term σ (Γ.nodeView i) T) :
    (φ.instAt t).Occ r ↔ φ.Occ r := WFF.occ_subst r _ _ φ

theorem WFF.occ_instFreshAt (r : σ.RelSyms) {Γ : Ctx} {i : ℕ} {T : VarType}
    (φ : WFF σ (Γ.bindAt i T)) : φ.instFreshAt.Occ r ↔ φ.Occ r :=
  (WFF.occ_instAt r _ _).trans (WFF.occ_mono r _ φ)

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

/-! ## The fragment: binders and entries of local types -/

/-- ⭐**Every `∀`/`∃` binds a local type, here** (Craig A's fragment: no binder at an earlier walk
    node, spec §5.20 D3). -/
def WFF.LocalB {Γ : Ctx} : WFF σ Γ → Prop
  | .atom _ => True
  | .eq _ _ => True
  | .top => True
  | .bot => True
  | .and φ ψ => φ.LocalB ∧ ψ.LocalB
  | .or φ ψ => φ.LocalB ∧ ψ.LocalB
  | .imp φ ψ => φ.LocalB ∧ ψ.LocalB
  | .allAt i _ T φ => i = 0 ∧ T.Local ∧ φ.LocalB
  | .exAt i _ T φ => i = 0 ∧ T.Local ∧ φ.LocalB
  | .box φ => φ.LocalB
  | .optx _ _ φ => φ.LocalB
  | .up _ φ => φ.LocalB

theorem WFF.localB_move : {Γ : Ctx} → {ρ : Pos → Pos} → {ν : Root → Name} →
    {Γ' : Ctx} → (h : Γ.Moves ρ Γ' ν) → (φ : WFF σ Γ) → ((φ.move h).LocalB ↔ φ.LocalB)
  | _, _, _, _, _, .atom _ => Iff.rfl
  | _, _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, _, .top => Iff.rfl
  | _, _, _, _, _, .bot => Iff.rfl
  | _, _, _, _, h, .and φ ψ => and_congr (localB_move h φ) (localB_move h ψ)
  | _, _, _, _, h, .or φ ψ => and_congr (localB_move h φ) (localB_move h ψ)
  | _, _, _, _, h, .imp φ ψ => and_congr (localB_move h φ) (localB_move h ψ)
  | _, _, _, _, h, .allAt _ hi T φ =>
      and_congr Iff.rfl (and_congr Iff.rfl (localB_move (h.bindAt hi T) φ))
  | _, _, _, _, h, .exAt _ hi T φ =>
      and_congr Iff.rfl (and_congr Iff.rfl (localB_move (h.bindAt hi T) φ))
  | _, _, _, _, h, .box φ => localB_move h.push φ
  | _, _, _, _, h, .optx y hy φ => localB_move (h.openW y hy _) φ
  | _, _, _, _, h, .up hh φ => localB_move (h.down hh _) φ

theorem WFF.localB_mono : {Γ Γ' : Ctx} → (h : Γ.Le Γ') → (φ : WFF σ Γ) →
    ((φ.mono h).LocalB ↔ φ.LocalB)
  | _, _, _, .atom _ => Iff.rfl
  | _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, .top => Iff.rfl
  | _, _, _, .bot => Iff.rfl
  | _, _, h, .and φ ψ => and_congr (localB_mono h φ) (localB_mono h ψ)
  | _, _, h, .or φ ψ => and_congr (localB_mono h φ) (localB_mono h ψ)
  | _, _, h, .imp φ ψ => and_congr (localB_mono h φ) (localB_mono h ψ)
  | _, _, h, .allAt _ hi T φ =>
      and_congr Iff.rfl (and_congr Iff.rfl (localB_mono (h.bindAt hi T) φ))
  | _, _, h, .exAt _ hi T φ =>
      and_congr Iff.rfl (and_congr Iff.rfl (localB_mono (h.bindAt hi T) φ))
  | _, _, h, .box φ => localB_mono h.push φ
  | _, _, h, .optx y hy φ => localB_mono (h.openW y hy _) φ
  | _, _, h, .up hh φ => localB_mono (h.down hh _) φ

theorem WFF.localB_subst : (θ : Subst σ) → {Γ Δ : Ctx} → (h : θ.OnC Γ Δ) → (φ : WFF σ Γ) →
    ((φ.subst θ h).LocalB ↔ φ.LocalB)
  | _, _, _, _, .atom _ => Iff.rfl
  | _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, .top => Iff.rfl
  | _, _, _, _, .bot => Iff.rfl
  | θ, _, _, h, .and φ ψ => and_congr (localB_subst θ h φ) (localB_subst θ h ψ)
  | θ, _, _, h, .or φ ψ => and_congr (localB_subst θ h φ) (localB_subst θ h ψ)
  | θ, _, _, h, .imp φ ψ => and_congr (localB_subst θ h φ) (localB_subst θ h ψ)
  | θ, Γ, Δ, h, .allAt i hi T φ =>
      and_congr Iff.rfl
        (and_congr Iff.rfl (localB_subst (θ.underAt Γ Δ i) (h.bindAt hi T) φ))
  | θ, Γ, Δ, h, .exAt i hi T φ =>
      and_congr Iff.rfl
        (and_congr Iff.rfl (localB_subst (θ.underAt Γ Δ i) (h.bindAt hi T) φ))
  | θ, _, _, h, .box φ => localB_subst θ h.push φ
  | θ, _, _, h, .optx y hy φ => localB_subst θ (h.openW y hy _) φ
  | θ, _, _, h, .up hh φ => localB_subst θ (h.down hh _) φ

theorem WFF.localB_inst {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T)) (t : Term σ Γ.toView T) :
    (φ.inst t).LocalB ↔ φ.LocalB := WFF.localB_subst _ _ φ

theorem WFF.localB_instFresh {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T)) :
    φ.instFresh.LocalB ↔ φ.LocalB := (WFF.localB_inst _ _).trans (WFF.localB_mono _ φ)

theorem WFF.IsAtom.localB {Γ : Ctx} {φ : WFF σ Γ} (h : φ.IsAtom) : φ.LocalB := by
  cases φ <;> first | exact trivial | exact h.elim

/-- Entries of local types. -/
def Entry.Local : Entry → Prop
  | .decl T => T.Local
  | .wit X => X.Local

/-- ⭐**Every root of the tree has a local type.** -/
def Tree.LocalEntries (L : Tree) : Prop := ∀ r e, L.entry r = some e → e.Local

namespace Tree.LocalEntries

variable {L : Tree}

theorem add (h : L.LocalEntries) (p : Pos) (f : Bool) : (L.add p f).LocalEntries :=
  fun r e he => h r e (Tree.entry_add he).2

theorem openF (h : L.LocalEntries) (p : Pos) (y : VarSymb) :
    (L.modify (Layer.openF y) p).LocalEntries :=
  fun r e he => h r e (by rwa [Tree.entry_openF] at he)

theorem addEntry {V : View} (h : V.tree.LocalEntries) {T : VarType} (hT : T.Local) :
    (V.addEntry (.decl T)).tree.LocalEntries := fun r e he => by
  by_cases hr : r = V.newRoot
  · subst hr
    rw [V.entry_addEntry_self] at he
    cases he
    exact hT
  · rw [View.entry_addEntry_ne hr] at he
    exact h r e he

/-- Values over local roots have local types. -/
theorem ref (h : L.LocalEntries) : ∀ {v : VarSymb} {T : VarType}, L.Ref v T → T.Local
  | .root r, _, hv => hv.elim (fun e => h r _ e) fun e => h r _ e.1
  | .step _ .fst, _, ⟨_, hv⟩ => (ref h hv).1
  | .step _ .snd, _, ⟨_, hv⟩ => (ref h hv).2
  | .step _ (.box _), _, hv => (ref h hv.1).elim
  | .step _ (.dia _), _, hv => (ref h hv.1).elim

/-- ⭐**Witnesses over local roots have local contents.** -/
theorem wit (h : L.LocalEntries) : ∀ {y : VarSymb} {X : VarType}, L.Wit y X → X.Local
  | .root r, _, hy => h r _ hy
  | .step _ (.dia _), _, hy => (ref h hy.1).elim
  | .step _ .fst, _, hy => hy.elim
  | .step _ .snd, _, hy => hy.elim
  | .step _ (.box _), _, hy => hy.elim

end Tree.LocalEntries

theorem Tree.LocalEntries.bindF {L : Tree} (h : L.LocalEntries) {p : Pos} (hp : L.Has p) (d : ℕ)
    {T : VarType} (hT : T.Local) : (L.modify (Layer.bindF d T) p).LocalEntries := fun r e he => by
  by_cases hr : r = ⟨p, .bnd d⟩
  · subst hr
    rw [Tree.entry_bindF_self hp] at he
    cases he
    exact hT
  · rw [Tree.entry_bindF_ne hr] at he
    exact h r e he

/-! ## Agreement at one place, for local formulas (every system) -/

theorem Tree.entry_agree {L₀ L : Tree} {r : Root} (h : L₀.at r.pos = L.at r.pos) :
    L₀.entry r = L.entry r := by
  obtain ⟨p, n | d⟩ := r <;> simp only [Tree.entry] <;> rw [show L₀.at p = L.at p from h]

/-- ⭐**A value over a local root needs only the trees' layer at its place.** -/
theorem Tree.Ref.agree {L₀ L : Tree} (hL : L.LocalEntries) {F : Pos} (h : L₀.at F = L.at F) :
    ∀ {v : VarSymb} {T : VarType}, v.pos = F → L.Ref v T → L₀.Ref v T
  | .root r, _, hv, h' => by
      have hv' : r.pos = F := hv
      unfold Tree.Ref
      rw [Tree.entry_agree (hv' ▸ h)]
      exact h'.imp id fun h' => ⟨h'.1, by
        obtain ⟨ℓ, hℓ, hy⟩ := h'.2
        exact ⟨ℓ, by change L₀.at r.pos = _; rw [hv', h]; rw [← hv']; exact hℓ, hy⟩⟩
  | .step _ .fst, _, hv, ⟨B, h'⟩ => ⟨B, Tree.Ref.agree hL h hv h'⟩
  | .step _ .snd, _, hv, ⟨A, h'⟩ => ⟨A, Tree.Ref.agree hL h hv h'⟩
  | .step _ (.box _), _, _, h' => (hL.ref h'.1).elim
  | .step _ (.dia _), _, _, h' => (hL.ref h'.1).elim

theorem Tree.Wit.agree {L₀ L : Tree} (hL : L.LocalEntries) {F : Pos} (h : L₀.at F = L.at F) :
    ∀ {y : VarSymb} {X : VarType}, y.pos = F → L.Wit y X → L₀.Wit y X
  | .root r, _, hy, h' => by
      have hy' : r.pos = F := hy
      change L₀.entry r = _
      rw [Tree.entry_agree (hy' ▸ h)]; exact h'
  | .step _ (.dia _), _, _, h' => (hL.ref h'.1).elim
  | .step _ .fst, _, _, h' => h'.elim
  | .step _ .snd, _, _, h' => h'.elim
  | .step _ (.box _), _, _, h' => h'.elim

/-- ⭐**A support relation for formulas whose binders have local types.** -/
structure SuppL (P : View → View → Prop) : Prop where
  le : ∀ {V₀ V : View}, P V₀ V → V₀.Le V
  ty : ∀ {V₀ V : View}, P V₀ V → ∀ {v : VarSymb}, V.Ty v .Var → V₀.Ty v .Var
  wit : ∀ {V₀ V : View}, P V₀ V → ∀ {y : VarSymb} {X : VarType}, V.Wit y X → V₀.Wit y X
  push : ∀ {V₀ V : View} (f : Bool), P V₀ V → P (V₀.push f) (V.push f)
  openW : ∀ {V₀ V : View} (y : VarSymb) (hy₀ : ∃ X, V₀.Wit y X) (hy : ∃ X, V.Wit y X),
    P V₀ V → P (V₀.openW y hy₀) (V.openW y hy)
  bind : ∀ {V₀ V : View} {d₀ d : ℕ}, d₀ = d → (hd₀ : V₀.tree.SlotsBelow d₀) →
    (hd : V.tree.SlotsBelow d) → (T : VarType) → T.Local → P V₀ V →
      P (V₀.bind d₀ hd₀ T) (V.bind d hd T)

namespace SuppL

variable {P : View → View → Prop}

theorem poss (S : SuppL P) {V₀ V : View} (hP : P V₀ V) {y : VarSymb} (hy : ∃ X, V.Poss y X) :
    ∃ X, V₀.Poss y X :=
  hy.imp fun _ h => ⟨S.wit (S.push true hP) h.1, (S.le hP).new ▸ h.2⟩

mutual
  theorem func_low (S : SuppL P) {V₀ V : View} (hP : P V₀ V) :
      {n : ℕ} → (f : Func σ V n) → Func.Low V₀ f
    | _, .F _ => trivial
    | _, .eval f t => ⟨func_low S hP f, term_low S hP t⟩

  theorem term_low (S : SuppL P) {V₀ V : View} (hP : P V₀ V) :
      {T : VarType} → (t : Term σ V T) → Term.Low V₀ t
    | _, .var _ hv => (S.ty hP hv).2
    | _, .func f => func_low S hP f
    | _, .unit => trivial
    | _, .pair s t => ⟨term_low S hP s, term_low S hP t⟩
    | _, .boxtm t => term_low S (S.push true hP) t
    | _, .diatm y hy t =>
        ⟨S.poss hP hy, term_low S (S.openW y _ _ (S.push true hP)) t⟩
end

theorem rel_low (S : SuppL P) {V₀ V : View} (hP : P V₀ V) :
    {n : ℕ} → (ρ : Rel σ V n) → Rel.Low V₀ ρ
  | _, .R _ => trivial
  | _, .eval ρ t => ⟨rel_low S hP ρ, term_low S hP t⟩

/-- ⭐**Every formula without `⇑` whose binders have local types is supported.** -/
theorem wff_low (S : SuppL P) : ∀ {Γ₀ Γ : Ctx} (φ : WFF σ Γ), φ.UpFree → φ.LocalB →
    P Γ₀.toView Γ.toView → Γ₀.sd = Γ.sd → WFF.Low Γ₀ φ
  | _, _, .atom ρ, _, _, hP, _ => rel_low S hP ρ
  | _, _, .eq t s, _, _, hP, _ => ⟨term_low S hP t, term_low S hP s⟩
  | _, _, .top, _, _, _, _ => trivial
  | _, _, .bot, _, _, _, _ => trivial
  | _, _, .and φ ψ, hu, hl, hP, hs =>
      ⟨wff_low S φ hu.1 hl.1 hP hs, wff_low S ψ hu.2 hl.2 hP hs⟩
  | _, _, .or φ ψ, hu, hl, hP, hs =>
      ⟨wff_low S φ hu.1 hl.1 hP hs, wff_low S ψ hu.2 hl.2 hP hs⟩
  | _, _, .imp φ ψ, hu, hl, hP, hs =>
      ⟨wff_low S φ hu.1 hl.1 hP hs, wff_low S ψ hu.2 hl.2 hP hs⟩
  | Γ₀, Γ, .allAt 0 _ T φ, hu, hl, hP, hs =>
      ⟨Nat.zero_le _, wff_low S φ hu.2 hl.2.2 (S.bind hs Γ₀.slots Γ.slots T hl.2.1 hP)
        (by rw [Ctx.sd_bindAt, Ctx.sd_bindAt, hs])⟩
  | _, _, .allAt (_ + 1) _ _ _, hu, _, _, _ => absurd hu.1 (Nat.succ_ne_zero _)
  | Γ₀, Γ, .exAt 0 _ T φ, hu, hl, hP, hs =>
      ⟨Nat.zero_le _, wff_low S φ hu.2 hl.2.2 (S.bind hs Γ₀.slots Γ.slots T hl.2.1 hP)
        (by rw [Ctx.sd_bindAt, Ctx.sd_bindAt, hs])⟩
  | _, _, .exAt (_ + 1) _ _ _, hu, _, _, _ => absurd hu.1 (Nat.succ_ne_zero _)
  | _, _, .box φ, hu, hl, hP, hs => wff_low S φ hu hl (S.push false hP) hs
  | _, _, .optx y hy φ, hu, hl, hP, hs =>
      have hy₀ : ∃ X, _ := hy.imp fun _ h => S.wit hP h
      ⟨hy₀, wff_low S φ hu hl (S.openW y hy₀ hy hP) (by rw [Ctx.sd_openW, Ctx.sd_openW, hs])⟩
  | _, _, .up _ _, hu, _, _, _ => hu.elim

end SuppL

/-- ⭐**A smaller view that agrees with the larger one at the focus**, whose roots are local. -/
def LocAgree (V₀ V : View) : Prop :=
  V₀.Le V ∧ V₀.tree.at V.focus = V.tree.at V.focus ∧ V.tree.LocalEntries

/-- ⭐⭐**In every system, agreeing at the focus is a support relation for local formulas.** -/
theorem locSupp : SuppL LocAgree where
  le h := h.1
  ty h _ hv := ⟨hv.1.trans h.1.focus.symm, Tree.Ref.agree h.2.2 h.2.1 hv.1 hv.2⟩
  wit h _ _ hy := ⟨hy.1.trans h.1.focus.symm, Tree.Wit.agree h.2.2 h.2.1 hy.1 hy.2⟩
  push := fun {V₀ V} f h => ⟨h.1.push fun h => h, by
    change Tree.at (V₀.tree.add V₀.new f) V.new = Tree.at (V.tree.add V.new f) V.new
    rw [Tree.at_add, Tree.at_add, h.1.new, if_pos rfl, if_pos rfl], h.2.2.add _ _⟩
  openW := fun {V₀ V} y _ _ h => ⟨h.1.openW y _ _, by
    change Tree.at (V₀.tree.modify _ V₀.focus) V.focus = Tree.at (V.tree.modify _ V.focus) V.focus
    rw [Tree.at_modify, Tree.at_modify, h.1.focus, if_pos rfl, if_pos rfl, h.2.1], h.2.2.openF _ _⟩
  bind := fun {V₀ V} _ _ e _ _ T hT h => by
    subst e
    refine ⟨h.1.bind rfl _ _ T, ?_, h.2.2.bindF V.here _ hT⟩
    change Tree.at (V₀.tree.modify _ V₀.focus) V.focus = Tree.at (V.tree.modify _ V.focus) V.focus
    rw [Tree.at_modify, Tree.at_modify, h.1.focus, if_pos rfl, if_pos rfl, h.2.1]

/-- ⭐**A local piece lowered to a smaller tree that agrees at its place** (every system). -/
def WFF.lowerLoc {C C₁ : Ctx} (hL : C.tree.Le C₁.tree) (hsd : C.sd = C₁.sd) {q : Pos}
    (hq : C.tree.Has q) (hq₁ : C₁.tree.Has q) {b : ℕ} (hb : C.bd ≤ b) (hb₁ : C₁.bd ≤ b)
    (hag : C.tree.at q = C₁.tree.at q) (hloc : C₁.tree.LocalEntries)
    (φ : WFF σ (C₁.place q hq₁ b hb₁)) (hu : φ.UpFree) (hl : φ.LocalB) :
    WFF σ (C.place q hq b hb) :=
  WFF.lower (Ctx.place_le hL hsd hq hq₁ hb hb₁) φ
    (locSupp.wff_low φ hu hl ⟨(Ctx.place_le hL hsd hq hq₁ hb hb₁).view, hag, hloc⟩ hsd)

theorem WFF.mono_lowerLoc {C C₁ : Ctx} (hL : C.tree.Le C₁.tree) (hsd : C.sd = C₁.sd) {q : Pos}
    (hq : C.tree.Has q) (hq₁ : C₁.tree.Has q) {b : ℕ} (hb : C.bd ≤ b) (hb₁ : C₁.bd ≤ b)
    (hag : C.tree.at q = C₁.tree.at q) (hloc : C₁.tree.LocalEntries)
    (φ : WFF σ (C₁.place q hq₁ b hb₁)) (hu : φ.UpFree) (hl : φ.LocalB) :
    (WFF.lowerLoc hL hsd hq hq₁ hb hb₁ hag hloc φ hu hl).mono
      (Ctx.place_le hL hsd hq hq₁ hb hb₁) = φ :=
  WFF.mono_lower _ φ _

/-! ## Interpolants -/

/-- ⭐**A piece of an interpolant**: a `⇑`-free formula at a place of the tree, with no route and a
    branch counter at least the tree's (`Ctx.place`).  Pieces are what is lowered, wrapped and
    bound on the way down. -/
def Piece (C : Ctx) (x : Hyp σ) : Prop :=
  ∃ (q : Pos) (hq : C.tree.Has q) (b : ℕ) (hb : C.bd ≤ b), x.1 = C.place q hq b hb ∧
    x.2.UpFree ∧ x.2.LocalB

theorem Piece.in {C : Ctx} {x : Hyp σ} (h : Piece C x) : x.1.In C := by
  obtain ⟨q, hq, b, hb, e, -⟩ := h
  rw [e]; exact ⟨Tree.Le.refl _, rfl⟩

theorem Piece.neg {C : Ctx} {x : Hyp σ} (h : Piece C x) : Piece C x.neg := by
  obtain ⟨q, hq, b, hb, e, hu, hl⟩ := h
  exact ⟨q, hq, b, hb, e, ⟨hu, trivial⟩, ⟨hl, trivial⟩⟩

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
    exact ⟨_, _, _, le_rfl, rfl, hψ.upFree, hψ.localB⟩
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
    · exact ⟨_, _, _, le_rfl, rfl, hψ.upFree, hψ.localB⟩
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
  | _, _, _, _, h, .allAt _ hi T φ => and_congr Iff.rfl (upFree_move (h.bindAt hi T) φ)
  | _, _, _, _, h, .exAt _ hi T φ => and_congr Iff.rfl (upFree_move (h.bindAt hi T) φ)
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
  | _, _, h, .allAt _ hi T φ => and_congr Iff.rfl (upFree_mono (h.bindAt hi T) φ)
  | _, _, h, .exAt _ hi T φ => and_congr Iff.rfl (upFree_mono (h.bindAt hi T) φ)
  | _, _, h, .box φ => upFree_mono h.push φ
  | _, _, h, .optx y hy φ => upFree_mono (h.openW y hy _) φ
  | _, _, _, .up _ _ => Iff.rfl

theorem WFF.upFree_subst : (θ : Subst σ) → {Γ Δ : Ctx} → (h : θ.OnC Γ Δ) → (φ : WFF σ Γ) →
    ((φ.subst θ h).UpFree ↔ φ.UpFree)
  | _, _, _, _, .atom _ => Iff.rfl
  | _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, .top => Iff.rfl
  | _, _, _, _, .bot => Iff.rfl
  | θ, _, _, h, .and φ ψ => and_congr (upFree_subst θ h φ) (upFree_subst θ h ψ)
  | θ, _, _, h, .or φ ψ => and_congr (upFree_subst θ h φ) (upFree_subst θ h ψ)
  | θ, _, _, h, .imp φ ψ => and_congr (upFree_subst θ h φ) (upFree_subst θ h ψ)
  | θ, Γ, Δ, h, .allAt i hi T φ =>
      and_congr Iff.rfl (upFree_subst (θ.underAt Γ Δ i) (h.bindAt hi T) φ)
  | θ, Γ, Δ, h, .exAt i hi T φ =>
      and_congr Iff.rfl (upFree_subst (θ.underAt Γ Δ i) (h.bindAt hi T) φ)
  | θ, _, _, h, .box φ => upFree_subst θ h.push φ
  | θ, _, _, h, .optx y hy φ => upFree_subst θ (h.openW y hy _) φ
  | _, _, _, _, .up _ _ => Iff.rfl

theorem WFF.localB_conjF {Λ : Ctx} : ∀ l : List (WFF σ Λ), (∀ φ ∈ l, φ.LocalB) →
    (WFF.conjF l).LocalB
  | [], _ => trivial
  | φ :: l, h => ⟨h φ List.mem_cons_self, localB_conjF l fun ψ hψ => h ψ
      (List.mem_cons_of_mem _ hψ)⟩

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

/-! ## Folding the pieces at a changed place -/

/-- ⭐**A wrap**: the pieces at the changed place, made one piece of the smaller tree that the
    larger tree's derivations give back on either side. -/
def Wraps (C E : Ctx) (sp : Hyp σ → Prop) : Prop :=
  ∀ A : List (Hyp σ), (∀ x ∈ A, Piece E x ∧ sp x) → ∃ a : Hyp σ, Piece C a ∧
    (∀ r, a.2.Occ r → ∃ x ∈ A, x.2.Occ r) ∧
    (∀ {Δ Θ : List (Hyp σ)}, HypsIn Δ C → HypsIn Θ C →
      Nonempty (Der σ true E (A ++ Δ) Θ) → Nonempty (Der σ true C (a :: Δ) Θ)) ∧
    (∀ {Δ Θ : List (Hyp σ)}, HypsIn Δ E → HypsIn Θ E →
      (∀ x ∈ A, Nonempty (Der σ true E Δ (x :: Θ))) → Nonempty (Der σ true E Δ (a :: Θ)))

/-- Every piece away from the changed place lowers to the smaller tree. -/
def Lowers (C E : Ctx) (sp : Hyp σ → Prop) : Prop :=
  ∀ x, Piece E x → ¬ sp x → ∃ x', Piece C x' ∧ Hyp.Lowered x' x

/-- ⭐⭐**The pieces folded to the smaller tree**: for clauses `D` (a disjunctive normal form) on
    the larger tree, a multiformula on the smaller one, `⋁_d (wrap A_d ∧ ⋀ B'_d)` (`A_d` the
    pieces of `d` at the changed place, `B'_d` the others lowered): each of its dual clauses
    derived from a clause of `D`, each of its clauses from every transversal of `D`. -/
theorem foldN {C E : Ctx} (hCE : C.In E) (sp : Hyp σ → Prop)
    (hW : Wraps C E sp) (hL : Lowers C E sp) :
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
      obtain ⟨N', pN, oN, lN, rN⟩ := foldN hCE sp hW hL D
        fun d' h' => hD d' (List.mem_cons_of_mem _ h')
      let A := d.filter fun x => decide (sp x)
      let B := d.filter fun x => !decide (sp x)
      have hAd : ∀ x ∈ A, x ∈ d ∧ sp x := fun x hx => by
        simpa [A] using List.mem_filter.mp hx
      have hBd : ∀ x ∈ B, x ∈ d ∧ ¬ sp x := fun x hx => by
        simpa [B] using List.mem_filter.mp hx
      have hdAB : d ⊆ A ++ B := fun x hx => by
        by_cases e : sp x
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hx, by simp [e]⟩)
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx, by simp [e]⟩)
      obtain ⟨a, pa, oa, la, ra⟩ := hW A fun x hx => ⟨hd x (hAd x hx).1, (hAd x hx).2⟩
      obtain ⟨B', hBB⟩ := List.exists_forall₂
        (R := fun x' x => Piece C x' ∧ Hyp.Lowered x' x ∧ Piece E x) B fun x hx =>
          (hL x (hd x (hBd x hx).1) (hBd x hx).2).imp fun _ h =>
            ⟨h.1, h.2, hd x (hBd x hx).1⟩
      have hB'C : HypsIn B' C := fun y hy => by
        obtain ⟨_, -, h, -⟩ := hBB.memL hy; exact h.in
      have hAE : HypsIn A E := fun x hx => (hd x (hAd x hx).1).in
      have hBE : HypsIn B E := fun x hx => (hd x (hBd x hx).1).in
      have hdE : HypsIn d E := fun x hx => (hd x hx).in
      refine ⟨.or (.and (.atom a) (MF.conj B')) N', ?_, ?_, ?_, ?_⟩
      · intro y hy
        simp only [MF.atoms, MF.atoms_conj, List.mem_append, List.mem_singleton] at hy
        rcases hy with (rfl | hy) | hy
        · exact pa
        · obtain ⟨_, -, h, -⟩ := hBB.memL hy; exact h
        · exact pN y hy
      · rintro r ⟨y, hy, ho⟩
        simp only [MF.atoms, MF.atoms_conj, List.mem_append, List.mem_singleton] at hy
        rcases hy with (rfl | hy) | hy
        · obtain ⟨x, hx, ho⟩ := oa r ho
          exact ⟨d, List.mem_cons_self, x, (hAd x hx).1, ho⟩
        · obtain ⟨x, hx, -, hl, -⟩ := hBB.memL hy
          exact ⟨d, List.mem_cons_self, x, (hBd x hx).1, (hl.occ r).mp ho⟩
        · obtain ⟨d', hd', h⟩ := oN r ⟨y, hy, ho⟩
          exact ⟨d', List.mem_cons_of_mem _ hd', h⟩
      · intro Δ Θ hΔ hΘ h k hk
        simp only [MF.dnf, MF.dnf_conj, MF.prod, List.flatMap_cons, List.flatMap_nil,
          List.map_cons, List.map_nil, List.append_nil, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hk
        rcases hk with rfl | hk
        · have hΔE := HypsIn.mono hΔ hCE
          have hΘE := HypsIn.mono hΘ hCE
          have hB'E := HypsIn.mono hB'C hCE
          obtain ⟨d₀⟩ := h d List.mem_cons_self
          obtain ⟨d₁⟩ := wkn (Δ' := B ++ (A ++ Δ)) d₀
            (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · rcases List.mem_append.mp (hdAB hx) with hx | hx <;> simp [hx]
              · simp [hx])
            (List.Subset.refl _) (hypsIn_append hBE (hypsIn_append hAE hΔE)) hΘE
          obtain ⟨d₂⟩ := sameLs (C := E) hΘE (L' := B') (L := B)
            (hBB.imp fun {y x} h => h.2.1.same (h.1.in.trans hCE) h.2.2.in)
            hBE hB'E (hypsIn_append hAE hΔE) ⟨d₁⟩
          obtain ⟨d₃⟩ := wkn (Δ' := A ++ (B' ++ Δ)) d₂
            (fun z hz => by simp only [List.mem_append] at hz ⊢; tauto) (List.Subset.refl _)
            (hypsIn_append hAE (hypsIn_append hB'E hΔE)) hΘE
          exact la (hypsIn_append hB'C hΔ) hΘ ⟨d₃⟩
        · exact lN hΔ hΘ (fun d' hd' => h d' (List.mem_cons_of_mem _ hd')) k hk
      · intro Δ Θ hΔ hΘ h K hK
        simp only [MF.cnf, MF.cnf_conj, MF.prod, List.mem_flatMap, List.mem_map] at hK
        obtain ⟨K₁, hK₁, K₂, hK₂, rfl⟩ := hK
        have hK₁E : HypsIn K₁ E := by
          simp only [List.mem_append, List.mem_singleton, List.mem_map] at hK₁
          rcases hK₁ with rfl | ⟨b', hb', rfl⟩
          · exact HypsIn.cons (pa.in.trans hCE) fun _ h => by cases h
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
          · obtain ⟨d₁⟩ := ra hΔ hSΘ fun x hx => ext x (hAd x hx).1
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
        have hK₂E : HypsIn K₂ E := fun x hx =>
          ((pN x (MF.mem_atoms_of_cnf hK₂ x hx)).in).trans hCE
        exact wkn d₀ (List.Subset.refl _)
          (fun z hz => by simp only [List.mem_append] at hz ⊢; tauto) hΔ
          (hypsIn_append (hypsIn_append hK₁E hK₂E) hΘ)

/-- ⭐⭐**An interpolant across a change of the tree**: the premise's, folded.  `R` is the rule
    that made the change, in the first part. -/
theorem Itp.fold {C E : Ctx} (hCE : C.In E) (sp : Hyp σ → Prop)
    (hW : Wraps C E sp) (hLw : Lowers C E sp)
    {Δ₁ Θ₁ Δ₁' Θ₁' Δ₂ Θ₂ : List (Hyp σ)} {M' : MF σ} (I : Itp E Δ₁' Θ₁' Δ₂ Θ₂ M')
    (h₁' : HypsIn (Δ₁' ++ Θ₁') E) (h₂ : HypsIn (Δ₂ ++ Θ₂) C)
    (R : ∀ K : List (Hyp σ), HypsIn K C → Der σ true E Δ₁' (K ++ Θ₁') →
      Nonempty (Der σ true C Δ₁ (K ++ Θ₁)))
    (hocc : ∀ r, Hyps.Occ r (Δ₁' ++ Θ₁') → Hyps.Occ r (Δ₁ ++ Θ₁)) :
    ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M := by
  obtain ⟨N, pN, oN, lN, rN⟩ := foldN hCE sp hW hLw M'.dnf fun d hd x hx =>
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

/-- ⭐⭐**A piece away from the new leaf is lowered** to the tree without it (every system). -/
theorem Piece.lower (hT : E.tree = C.tree.add (C.bd :: w) false) (hbd : C.bd ≤ E.bd)
    (hloc : E.tree.LocalEntries) {x : Hyp σ}
    (hx : Piece E x) (hf : x.1.focus ≠ C.bd :: w) : ∃ x', Piece C x' ∧ Hyp.Lowered x' x := by
  obtain ⟨X, ψ⟩ := x
  obtain ⟨q, hq, b, hb, e, hu, hl⟩ := hx
  dsimp only at e hf hu hl
  subst e
  change q ≠ C.bd :: w at hf
  have hq' : C.tree.Has q := (Tree.has_add (hT ▸ hq)).resolve_left hf
  have hL : C.tree.Le E.tree := by rw [hT]; exact Tree.le_add (C.not_has_bd w) false
  have hsd : C.sd = E.sd := by change C.tree.nextSlot = E.tree.nextSlot; rw [hT]; rfl
  have hag : C.tree.at q = E.tree.at q := by rw [hT, Tree.at_add, if_neg hf]
  refine ⟨⟨C.place q hq' b (hbd.trans hb),
    WFF.lowerLoc hL hsd hq' hq (hbd.trans hb) hb hag hloc ψ hu hl⟩,
    ⟨q, hq', b, hbd.trans hb, rfl, ?_, ?_⟩, ⟨Ctx.place_le hL hsd hq' hq (hbd.trans hb) hb, ?_⟩⟩
  · dsimp only
    rw [← WFF.upFree_mono (Ctx.place_le hL hsd hq' hq (hbd.trans hb) hb), WFF.mono_lowerLoc]
    exact hu
  · dsimp only
    rw [← WFF.localB_mono (Ctx.place_le hL hsd hq' hq (hbd.trans hb) hb), WFF.mono_lowerLoc]
    exact hl
  · exact (WFF.mono_lowerLoc hL hsd hq' hq (hbd.trans hb) hb hag hloc ψ hu hl).symm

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
/-- ⭐**The wrap at a new leaf**: the pieces at the leaf, conjoined in the body of `□` at the
    parent's place, under `◇`. -/
theorem leafWrap (hT : E.tree = C.tree.add (C.bd :: w) false) :
    Wraps C E fun x : Hyp σ => x.1.focus = C.bd :: w := by
  intro A hA₀
  have hL : C.tree.Le E.tree := by rw [hT]; exact Tree.le_add (C.not_has_bd w) false
  have hsd : C.sd = E.sd := by change C.tree.nextSlot = E.tree.nextSlot; rw [hT]; rfl
  have hCE : C.In E := ⟨hL, hsd⟩
  let P := C.place w hw C.bd le_rfl
  have hPC : P.In C := ⟨Tree.Le.refl _, rfl⟩
  have hPE : P.In E := hPC.trans hCE
  have hA : ∀ x ∈ A, x.1.Moves (fun p => p) P.push := fun x hx =>
    Piece.toLeaf hw hT (hA₀ x hx).1 (hA₀ x hx).2
  have hAE : HypsIn A E := fun x hx => (hA₀ x hx).1.in
  let χ : WFF σ P.push := WFF.conjF (A.pmap (fun x hx => x.2.move hx) hA)
  have hχ : χ.UpFree := WFF.upFree_conjF _ fun φ hφ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ
    obtain ⟨_, _, _, _, _, hu, -⟩ := (hA₀ x hx).1
    exact (WFF.upFree_move _ _).mpr hu
  have hχl : χ.LocalB := WFF.localB_conjF _ fun φ hφ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ
    obtain ⟨_, _, _, _, _, -, hl⟩ := (hA₀ x hx).1
    exact (WFF.localB_move _ _).mpr hl
  refine ⟨⟨P, χ.dia⟩, ⟨w, hw, C.bd, le_rfl, rfl, ⟨⟨hχ, trivial⟩, trivial⟩,
    ⟨⟨hχl, trivial⟩, trivial⟩⟩, ?_, ?_, ?_⟩
  · intro r ho
    simp only [WFF.dia, WFF.neg, WFF.Occ, or_false] at ho
    obtain ⟨φ, hφ, ho⟩ := (WFF.occ_conjF r _).mp ho
    obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ
    exact ⟨x, hx, (WFF.occ_move r _ _).mp ho⟩
  · intro Δ Θ hΔ hΘ ⟨d₀⟩
    let F := (P.on C hPC).push
    have hCF : C.In F := ⟨(P.on C hPC).toView.tree_push false, rfl⟩
    have hEFt : E.tree.Le F.tree := by
      change E.tree.Le (C.tree.add _ false); rw [hT]; exact Tree.Le.refl _
    have hEFs : E.sd = F.sd := by
      change E.tree.nextSlot = (C.tree.add _ false).nextSlot; rw [hT]; rfl
    have hEF : E.In F := ⟨hEFt, hEFs⟩
    have hFF : F.In F := Ctx.In.refl _
    have hΔF := HypsIn.mono hΔ hCF
    have hΘF := HypsIn.mono hΘ hCF
    let Hp := (Ctx.inc_on hPC).moves.push
    let A'' := A.pmap (fun x hx => (⟨F, (x.2.move hx).move Hp⟩ : Hyp σ)) hA
    have hA''F : HypsIn A'' F := fun y hy => by
      obtain ⟨_, _, rfl⟩ := List.mem_pmap.mp hy; exact hFF
    have hAF : HypsIn A F := fun x hx => (hAE x hx).trans hEF
    obtain ⟨d₁⟩ := retree (C' := F) (Δ' := A ++ Δ) (Θ' := Θ) d₀ hEF.tree hEF.sd
      (hypsIn_append hAE (HypsIn.mono hΔ hCE)) (HypsIn.mono hΘ hCE) (List.Subset.refl _)
      (List.Subset.refl _) (hypsIn_append hAF hΔF) hΘF
    obtain ⟨d₂⟩ := sameLs (C := F) hΘF (L' := A'') (L := A)
      (List.forall₂_pmap _ A hA fun x hx => by
        obtain ⟨hp, ht, hxE⟩ := (hA₀ x hx).1.facts
        exact Piece.same_leaf hw (hxE.trans hEF) hFF hp (hA₀ x hx).2 (hA x hx) Hp
          (fun p => upd_id_self _ p) (by rw [ht]; exact hEF.tree) (hxE.sd.trans hEF.sd))
      hAF hA''F hΔF ⟨d₁⟩
    have eA : ((A.pmap (fun x hx => x.2.move hx) hA).map (WFF.move Hp)).map
        (fun φ => (⟨F, φ⟩ : Hyp σ)) = A'' := by
      simp only [A'', List.map_pmap]
    obtain ⟨d₃⟩ := conjL hFF ((A.pmap (fun x hx => x.2.move hx) hA).map (WFF.move Hp))
      (Δ := Δ) hΔF hΘF (by rw [eA]; exact ⟨d₂⟩)
    have eχ : χ.move Hp = WFF.conjF ((A.pmap (fun x hx => x.2.move hx) hA).map
        (WFF.move Hp)) := WFF.conjF_move Hp _
    rw [← eχ] at d₃
    exact diaL hPC χ hΔ hΘ d₃
  · intro Δ Θ hΔ hΘ ext
    have ha : E.tree.Arrow P.focus (C.bd :: w) := by
      rw [hT]; exact P.toView.arrow_push false
    let G := (P.on E hPE).go (C.bd :: w) ha
    have hG : G.In E := ⟨Tree.Le.refl _, rfl⟩
    let H₂ := Ctx.push_moves (Ctx.inc_on hPE) ha (E.thawed _ ha.has.2)
    obtain ⟨d₀⟩ := conjR (C := E) hG
      ((A.pmap (fun x hx => x.2.move hx) hA).map (WFF.move H₂)) (Θ := Θ) hΔ hΘ
      (fun φ hφ => by
        obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
        obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ₀
        obtain ⟨hp, ht, hxE⟩ := (hA₀ x hx).1.facts
        obtain ⟨d'⟩ := ext x hx
        exact sameR d' (Piece.same_leaf hw hxE hG hp (hA₀ x hx).2 (hA x hx) H₂
          (fun p => upd_id_self _ p) (by rw [ht]; exact Tree.Le.refl _) hxE.sd) hΔ hΘ)
    have eχ : χ.goto (Ctx.inc_on hPE) ha (E.thawed _ ha.has.2) =
        WFF.conjF ((A.pmap (fun x hx => x.2.move hx) hA).map (WFF.move H₂)) :=
      WFF.conjF_move H₂ _
    rw [← eχ] at d₀
    exact diaR hPE ha χ hΔ hΘ d₀

include hw in
/-- ⭐⭐**An interpolant across a new branch**: the premise's, its pieces at the new leaf pushed to
    the parent.  `R` is the rule that made the leaf, in the first part. -/
theorem Itp.branch (hT : E.tree = C.tree.add (C.bd :: w) false) (hbd : C.bd ≤ E.bd)
    (hloc : E.tree.LocalEntries)
    {Δ₁ Θ₁ Θ₁' Δ₂ Θ₂ : List (Hyp σ)} {M' : MF σ} (I : Itp E Δ₁ Θ₁' Δ₂ Θ₂ M')
    (h₁' : HypsIn (Δ₁ ++ Θ₁') E) (h₂ : HypsIn (Δ₂ ++ Θ₂) C)
    (R : ∀ K : List (Hyp σ), HypsIn K C → Der σ true E Δ₁ (K ++ Θ₁') →
      Nonempty (Der σ true C Δ₁ (K ++ Θ₁)))
    (hocc : ∀ r, Hyps.Occ r (Δ₁ ++ Θ₁') → Hyps.Occ r (Δ₁ ++ Θ₁)) :
    ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M := by
  classical
  have hL : C.tree.Le E.tree := by rw [hT]; exact Tree.le_add (C.not_has_bd w) false
  have hsd : C.sd = E.sd := by change C.tree.nextSlot = E.tree.nextSlot; rw [hT]; rfl
  exact Itp.fold ⟨hL, hsd⟩ (fun x : Hyp σ => x.1.focus = C.bd :: w) (leafWrap hw hT)
    (fun x hx hf => Piece.lower hT hbd hloc hx hf) I h₁' h₂ R hocc

end branch

/-! ### The rules that make a new branch -/

/-- ⭐**`□R`** (every system; roots of local types). -/
theorem CraigStmt.boxR (hL : C.tree.LocalEntries)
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
    refine Itp.branch hw rfl (Nat.le_succ _) (hL.add _ _) I h₁' h₂ (fun K hK d => ?_) ?_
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
theorem CraigStmt.serial (hL : C.tree.LocalEntries)
    {Δ Θ : List (Hyp σ)} (hD : ModalSys.D = true) {p : Pos} (hp : C.tree.Has p)
    (ih : CraigStmt (C.grow p hp) Δ Θ) : CraigStmt C Δ Θ := by
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  have hCE : C.In (C.grow p hp) := (Ctx.inc_grow C p hp).in
  obtain ⟨M', I⟩ := ih Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ (HypsIn.mono h₁ hCE) (HypsIn.mono h₂ hCE)
  exact Itp.branch hp rfl (Nat.le_succ _) (hL.add _ _) I (HypsIn.mono h₁ hCE) h₂
    (fun _ _ d => ⟨.serial hD hp d⟩) fun _ h => h

end Der

/-! ## New roots and opened witnesses: the place's changes -/

/-- An opened witness of a local content, as a change at one place. -/
theorem TreeDrop.openW {L : Tree} {p : Pos} (hp : L.Has p) {y : VarSymb} {X : VarType}
    (hX : L.Wit y X) (hXl : X.Local) : TreeDrop p L (L.modify (Layer.openF y) p) := by
  obtain ⟨ℓ₀, h₀⟩ := hp
  refine ⟨fun q hq => by rw [Tree.at_modify, if_neg hq], ⟨ℓ₀, ℓ₀.openF y, h₀,
    by rw [Tree.at_modify, if_pos rfl, h₀]; rfl, rfl, rfl, ⟨[], by simp [Layer.openF],
      fun _ h => by cases h⟩, ⟨[y], rfl, fun z hz => ?_⟩⟩⟩
  simp only [List.mem_singleton] at hz
  subst hz
  exact ⟨X, hX, hXl⟩

/-- A new entry of a local type, as a change at one place. -/
theorem TreeDrop.addEntry {L : Tree} {p : Pos} (hp : L.Has p) {T : VarType} (hT : T.Local) :
    TreeDrop p L (L.modify (Layer.addE (.decl T)) p) := by
  obtain ⟨ℓ₀, h₀⟩ := hp
  refine ⟨fun q hq => by rw [Tree.at_modify, if_neg hq], ⟨ℓ₀, ℓ₀.addE (.decl T), h₀,
    by rw [Tree.at_modify, if_pos rfl, h₀]; rfl, rfl, rfl, ⟨[.decl T], rfl, fun e he => ?_⟩,
      ⟨[], by simp [Layer.addE], fun _ h => by cases h⟩⟩⟩
  simp only [List.mem_singleton] at he
  exact ⟨T, he, hT⟩

/-- ⭐**Pieces away from a place lower past local changes there.** -/
theorem Piece.lowerDrop {C E : Ctx} {p₀ : Pos} (hL : C.tree.Le E.tree) (hsd : C.sd = E.sd)
    (hbd : C.bd ≤ E.bd) (hd : TreeDrop p₀ C.tree E.tree) :
    Der.Lowers C E fun x : Hyp σ => x.1.focus = p₀ := by
  intro x hx hf
  obtain ⟨X, ψ⟩ := x
  obtain ⟨q, hq, b, hb, e, hu, hl⟩ := hx
  dsimp only at e hf hu hl
  subst e
  change q ≠ p₀ at hf
  have hq' : C.tree.Has q := hd.sk.has q hq
  refine ⟨⟨C.place q hq' b (hbd.trans hb),
    WFF.lowerDrop hL hsd hq' hq (hbd.trans hb) hb hf hd ψ hu⟩,
    ⟨q, hq', b, hbd.trans hb, rfl, ?_, ?_⟩, ⟨Ctx.place_le hL hsd hq' hq (hbd.trans hb) hb, ?_⟩⟩
  · dsimp only
    rw [← WFF.upFree_mono (Ctx.place_le hL hsd hq' hq (hbd.trans hb) hb), WFF.mono_lowerDrop]
    exact hu
  · dsimp only
    rw [← WFF.localB_mono (Ctx.place_le hL hsd hq' hq (hbd.trans hb) hb), WFF.mono_lowerDrop]
    exact hl
  · exact (WFF.mono_lowerDrop hL hsd hq' hq (hbd.trans hb) hb hf hd ψ hu).symm

/-- ⭐**Only the weak forms**: every strong law off. -/
structure ModalSys.WeakForms : Prop where
  tS : ModalSys.TStrong = false
  tSW : ModalSys.TStrongW = false
  bS : ModalSys.BStrong = false
  bSW : ModalSys.BStrongW = false
  fourS : ModalSys.FourStrong = false
  fourSW : ModalSys.FourStrongW = false
  fiveS : ModalSys.FiveStrong = false
  fiveSW : ModalSys.FiveStrongW = false
  dSW : ModalSys.DStrongW = false

/-- ⭐Without the strong forms **`cover` never applies**. -/
def Cover.weak_elim (hW : ModalSys.WeakForms) {L : Tree} {p q : Pos} {T U : VarType} :
    Cover L p q T U → False
  | .box hs _ _ => by simp [ModalSys.onto, hW.tS, hW.bS] at hs
  | .dia hs _ _ => by simp [ModalSys.onto, hW.tSW, hW.bSW] at hs
  | .liftB hs _ => by simp [ModalSys.lifts, hW.fourS, hW.fiveS] at hs
  | .liftD hs _ => by simp [ModalSys.lifts, hW.fourSW, hW.fiveSW] at hs
  | .ext hs _ => by simp [hW.dSW] at hs

/-- A piece moved twice, along moves that fix its positions, reads the same. -/
theorem Hyp.same_moved₂ {S Y Z : Ctx} {x : Hyp σ} (hxS : x.1.In S) (hY : Y.In S)
    (hp : x.1.past = []) (hf : x.1.focus = Y.focus) {ρ₁ ρ : Pos → Pos} (K : x.1.Moves ρ₁ Z)
    (H : Z.Moves ρ Y) (hρ : ∀ p, x.1.tree.Has p → ρ (ρ₁ p) = p) (hxY : x.1.tree.Le Y.tree)
    (hsd : x.1.sd = Y.sd) : Hyp.Same S ⟨Y, (x.2.move K).move H⟩ x := by
  have K₀ : x.1.Moves (fun p => p) Y := Ctx.moves_of hp hxY hf hsd
  rw [WFF.move_move x.2 K H K₀ hρ]
  exact Hyp.same_moved hxS hY hp hf K₀ fun _ _ => rfl

namespace Der

/-- ⭐**The wrap at an opened witness**: the pieces at the place, conjoined with the witness open,
    under `◇⁰`. -/
theorem optWrap {Γ : Ctx} (hx : Γ.In C) {y : VarSymb} (hy : ∃ X, (Γ.on C hx).Wit y X) :
    Wraps C ((Γ.on C hx).openW y hy) fun x : Hyp σ => x.1.focus = Γ.focus := by
  intro A hA₀
  let E := (Γ.on C hx).openW y hy
  have hp : C.tree.Has Γ.focus := (Γ.on C hx).here
  let P := C.place Γ.focus hp C.bd le_rfl
  have hPC : P.In C := ⟨Tree.Le.refl _, rfl⟩
  have hCE : C.In E := ⟨((Γ.on C hx).le_openW y hy).view.tree, ((Γ.on C hx).le_openW y hy).sd⟩
  have hPE : P.In E := hPC.trans hCE
  have hyP : ∃ X, P.Wit y X := hy
  let Q := P.openW y hyP
  have hA : ∀ x ∈ A, x.1.Moves (fun p => p) Q := fun x hx => by
    obtain ⟨hp, ht, hxE⟩ := (hA₀ x hx).1.facts
    exact Ctx.moves_of hp (by rw [ht]; exact Tree.Le.refl _) (hA₀ x hx).2 hxE.sd
  have hAE : HypsIn A E := fun x hx => (hA₀ x hx).1.in
  let χ : WFF σ Q := WFF.conjF (A.pmap (fun x hx => x.2.move hx) hA)
  have hχ : χ.UpFree := WFF.upFree_conjF _ fun φ hφ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ
    obtain ⟨_, _, _, _, _, hu, -⟩ := (hA₀ x hx).1
    exact (WFF.upFree_move _ _).mpr hu
  have hχl : χ.LocalB := WFF.localB_conjF _ fun φ hφ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ
    obtain ⟨_, _, _, _, _, -, hl⟩ := (hA₀ x hx).1
    exact (WFF.localB_move _ _).mpr hl
  refine ⟨⟨P, .optx y hyP χ⟩, ⟨Γ.focus, hp, C.bd, le_rfl, rfl, hχ, hχl⟩, ?_, ?_, ?_⟩
  · intro r ho
    obtain ⟨φ, hφ, ho⟩ := (WFF.occ_conjF r _).mp ho
    obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ
    exact ⟨x, hx, (WFF.occ_move r _ _).mp ho⟩
  · -- `◇⁰` on the left: the witness opened again
    intro Δ Θ hΔ hΘ ⟨d₀⟩
    have hy'' : ∃ X, (P.on C hPC).Wit (y.move fun p => p) X := by
      rw [VarSymb.move_self]; exact hy
    let F := (P.on C hPC).openW _ hy''
    have hCF : C.In F := ⟨((P.on C hPC).le_openW _ hy'').view.tree,
      ((P.on C hPC).le_openW _ hy'').sd⟩
    have hEF : E.In F := ⟨by
        change (C.tree.modify (Layer.openF y) Γ.focus).Le
          (C.tree.modify (Layer.openF (y.move fun p => p)) Γ.focus)
        rw [VarSymb.move_self]; exact Tree.Le.refl _,
      by change (C.tree.modify (Layer.openF y) Γ.focus).nextSlot =
          (C.tree.modify (Layer.openF (y.move fun p => p)) Γ.focus).nextSlot
         rw [VarSymb.move_self]⟩
    have hFF : F.In F := Ctx.In.refl _
    have hΔF := HypsIn.mono hΔ hCF
    have hΘF := HypsIn.mono hΘ hCF
    let Hp := (Ctx.inc_on hPC).moves.openW y hyP hy''
    let A'' := A.pmap (fun x hx => (⟨F, (x.2.move hx).move Hp⟩ : Hyp σ)) hA
    have hA''F : HypsIn A'' F := fun y hy => by
      obtain ⟨_, _, rfl⟩ := List.mem_pmap.mp hy; exact hFF
    have hAF : HypsIn A F := fun x hx => (hAE x hx).trans hEF
    obtain ⟨d₁⟩ := retree (C' := F) (Δ' := A ++ Δ) (Θ' := Θ) d₀ hEF.tree hEF.sd
      (hypsIn_append hAE (HypsIn.mono hΔ hCE)) (HypsIn.mono hΘ hCE) (List.Subset.refl _)
      (List.Subset.refl _) (hypsIn_append hAF hΔF) hΘF
    obtain ⟨d₂⟩ := sameLs (C := F) hΘF (L' := A'') (L := A)
      (List.forall₂_pmap _ A hA fun x hx => by
        obtain ⟨hp, ht, hxE⟩ := (hA₀ x hx).1.facts
        exact Hyp.same_moved₂ (hxE.trans hEF) hFF hp (hA₀ x hx).2 (hA x hx) Hp
          (fun _ _ => rfl) (by rw [ht]; exact hEF.tree) (hxE.sd.trans hEF.sd))
      hAF hA''F hΔF ⟨d₁⟩
    have eA : ((A.pmap (fun x hx => x.2.move hx) hA).map (WFF.move Hp)).map
        (fun φ => (⟨F, φ⟩ : Hyp σ)) = A'' := by
      simp only [A'', List.map_pmap]
    obtain ⟨d₃⟩ := conjL hFF ((A.pmap (fun x hx => x.2.move hx) hA).map (WFF.move Hp))
      (Δ := Δ) hΔF hΘF (by rw [eA]; exact ⟨d₂⟩)
    have eχ : χ.move Hp = WFF.conjF ((A.pmap (fun x hx => x.2.move hx) hA).map
        (WFF.move Hp)) := WFF.conjF_move Hp _
    rw [← eχ] at d₃
    have hd₃ : HypsIn (⟨P, WFF.optx y hyP χ⟩ :: Δ) C := HypsIn.cons hPC hΔ
    exact ⟨.optL List.mem_cons_self hPC hy''
      (wkn d₃ (fun z hz => by simp only [List.mem_cons] at hz ⊢; tauto) (List.Subset.refl _)
        (HypsIn.cons hFF (HypsIn.mono hd₃ hCF)) hΘF |>.some)⟩
  · -- `◇⁰` on the right: the witness is open already
    intro Δ Θ hΔ hΘ ext
    obtain ⟨X₀, hX₀⟩ := id hy
    have ey : y.pos = Γ.focus := hX₀.1
    have hy₃ : ∃ X, (P.on E hPE).Wit (y.move fun p => p) X := by
      rw [VarSymb.move_self]
      exact ⟨X₀, hX₀.1, ((Γ.on C hx).toView.le_openW y hy).tree.wit hX₀.2⟩
    have ho : (P.on E hPE).tree.Opened (y.move fun p => p) := by
      rw [VarSymb.move_self]
      change (C.tree.modify (Layer.openF y) Γ.focus).Opened y
      rw [← ey]
      exact Tree.opened_openF_self (by rw [ey]; exact hp)
    let H₁ := (Ctx.inc_on hPE).moves.openW y hyP hy₃
    let L₁ := Ctx.openW_le hy₃ ho
    let G := P.on E hPE
    have hG : G.In E := ⟨Tree.Le.refl _, rfl⟩
    have hGΘ : HypsIn (⟨G, (χ.move H₁).mono L₁⟩ :: ⟨P, WFF.optx y hyP χ⟩ :: Θ) E :=
      HypsIn.cons hG (HypsIn.cons hPE hΘ)
    obtain ⟨d₀⟩ := conjR (C := E) hG
      (((A.pmap (fun x hx => x.2.move hx) hA).map (WFF.move H₁)).map
        (WFF.move L₁.inc.moves)) (Θ := ⟨P, WFF.optx y hyP χ⟩ :: Θ) hΔ (HypsIn.cons hPE hΘ)
      (fun φ hφ => by
        obtain ⟨φ₁, hφ₁, rfl⟩ := List.mem_map.mp hφ
        obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ₁
        obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ₀
        obtain ⟨hp, ht, hxE⟩ := (hA₀ x hx).1.facts
        have K₁ : x.1.Moves (fun p => p) ((P.on E hPE).openW _ hy₃) :=
          Ctx.moves_of hp (by rw [ht]; exact ((P.on E hPE).le_openW _ hy₃).view.tree)
            (hA₀ x hx).2 (hxE.sd.trans (Ctx.sd_openW _ _ _).symm)
        rw [WFF.move_move x.2 (hA x hx) H₁ K₁ fun _ _ => rfl]
        obtain ⟨d'⟩ := ext x hx
        obtain ⟨d''⟩ := wkn (Θ' := x :: ⟨P, WFF.optx y hyP χ⟩ :: Θ) d' (List.Subset.refl _)
          (fun z hz => by simp only [List.mem_cons] at hz ⊢; tauto) hΔ
          (HypsIn.cons hxE (HypsIn.cons hPE hΘ))
        exact sameR d'' (Hyp.same_moved₂ hxE hG hp (hA₀ x hx).2 K₁ L₁.inc.moves
          (fun _ _ => rfl) (by rw [ht]; exact Tree.Le.refl _) hxE.sd) hΔ
          (HypsIn.cons hPE hΘ))
    have eχ : (χ.move H₁).mono L₁ = WFF.conjF
        (((A.pmap (fun x hx => x.2.move hx) hA).map (WFF.move H₁)).map
          (WFF.move L₁.inc.moves)) := by
      rw [← WFF.wk_le, WFF.wk, WFF.conjF_move, WFF.conjF_move]
    rw [← eχ] at d₀
    exact ⟨.optR List.mem_cons_self hPE hy₃ ho d₀⟩

/-- ⭐**`◇⁰L`** (every system; the opened content of a local type). -/
theorem CraigStmt.optL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {y : VarSymb} {hy : ∃ X, Γ.Wit y X}
    {φ : WFF σ (Γ.openW y hy)} (h : ⟨Γ, .optx y hy φ⟩ ∈ Δ) (hx : Γ.In C)
    (hy' : ∃ X, (Γ.on C hx).Wit (y.move fun p => p) X)
    (hloc : ∀ X, (Γ.on C hx).Wit (y.move fun p => p) X → X.Local)
    (ih : CraigStmt ((Γ.on C hx).openW _ hy')
      (⟨_, φ.move ((Ctx.inc_on hx).moves.openW y hy hy')⟩ :: Δ) Θ) : CraigStmt C Δ Θ := by
  classical
  let E := (Γ.on C hx).openW _ hy'
  have hCE : C.In E := ⟨((Γ.on C hx).le_openW _ hy').view.tree,
    ((Γ.on C hx).le_openW _ hy').sd⟩
  have hp : C.tree.Has Γ.focus := (Γ.on C hx).here
  have hEE : E.In E := Ctx.In.refl _
  obtain ⟨X, hX⟩ := hy'
  have hd : TreeDrop Γ.focus C.tree E.tree := TreeDrop.openW hp hX.2 (hloc X hX)
  have key : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), ⟨Γ, .optx y hy φ⟩ ∈ Δ₁ → Δ ⊆ Δ₁ ++ Δ₂ →
      Θ ⊆ Θ₁ ++ Θ₂ → HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C →
      ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M := by
    intro Δ₁ Θ₁ Δ₂ Θ₂ hq sΔ sΘ h₁ h₂
    have h₁' : HypsIn ((⟨_, φ.move ((Ctx.inc_on hx).moves.openW y hy ⟨X, hX⟩)⟩ :: Δ₁) ++ Θ₁) E :=
      HypsIn.cons hEE (HypsIn.mono h₁ hCE)
    obtain ⟨M', I⟩ := ih (⟨_, φ.move ((Ctx.inc_on hx).moves.openW y hy ⟨X, hX⟩)⟩ :: Δ₁) Θ₁ Δ₂ Θ₂
      (fun z hz => by
        have := @sΔ z; simp only [List.mem_append, List.mem_cons] at hz this ⊢; tauto)
      sΘ h₁' (HypsIn.mono h₂ hCE)
    refine Itp.fold hCE (fun x : Hyp σ => x.1.focus = Γ.focus) (optWrap hx ⟨X, hX⟩)
      (Piece.lowerDrop hCE.tree hCE.sd le_rfl hd) I h₁' h₂
      (fun K _ d => ⟨.optL hq hx ⟨X, hX⟩ d⟩) ?_
    rintro r ⟨z, hz, ho⟩
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with (rfl | hz) | hz
    · exact occL hq ((WFF.occ_move r _ φ).mp ho)
    · exact ⟨z, List.mem_append_left _ hz, ho⟩
    · exact ⟨z, List.mem_append_right _ hz, ho⟩
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΔ h) with hq | hq
  · exact key _ _ _ _ hq sΔ sΘ h₁ h₂
  · obtain ⟨M, I⟩ := key _ _ _ _ hq (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₂ h₁⟩

/-- ⭐**`cover`**, which never applies without the strong forms. -/
theorem CraigStmt.cover (hW : ModalSys.WeakForms) {Δ Θ : List (Hyp σ)} {p q : Pos}
    {T U : VarType} {L : Tree} (c : Cover L p q T U) : CraigStmt C Δ Θ :=
  (Cover.weak_elim hW c).elim

/-- ⭐**The wrap at a new root** (of a local type): the pieces at the place, conjoined with the
    root present, the root abstracted, under `∃`. -/
theorem exWrap {Γ : Ctx} (hx : Γ.In C) {T : VarType} (hT : T.Local) :
    Wraps C ((Γ.on C hx).addEntry (.decl T)) fun x : Hyp σ => x.1.focus = Γ.focus := by
  intro A hA₀
  let E := (Γ.on C hx).addEntry (.decl T)
  have hp : C.tree.Has Γ.focus := (Γ.on C hx).here
  let P := C.place Γ.focus hp C.bd le_rfl
  have hPC : P.In C := ⟨Tree.Le.refl _, rfl⟩
  have hCE : C.In E := ⟨((Γ.on C hx).le_addEntry _).view.tree, ((Γ.on C hx).le_addEntry _).sd⟩
  have hPE : P.In E := hPC.trans hCE
  let F := P.addEntry (.decl T)
  have hA : ∀ x ∈ A, x.1.Moves (fun p => p) F := fun x hx => by
    obtain ⟨hp, ht, hxE⟩ := (hA₀ x hx).1.facts
    exact Ctx.moves_of hp (by rw [ht]; exact Tree.Le.refl _) (hA₀ x hx).2 hxE.sd
  have hAE : HypsIn A E := fun x hx => (hA₀ x hx).1.in
  let χ : WFF σ F := WFF.conjF (A.pmap (fun x hx => x.2.move hx) hA)
  let ψ : WFF σ (P.bind T) := χ.abstractFresh
  have hχ : χ.UpFree := WFF.upFree_conjF _ fun φ hφ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ
    obtain ⟨_, _, _, _, _, hu, -⟩ := (hA₀ x hx).1
    exact (WFF.upFree_move _ _).mpr hu
  have hχl : χ.LocalB := WFF.localB_conjF _ fun φ hφ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ
    obtain ⟨_, _, _, _, _, -, hl⟩ := (hA₀ x hx).1
    exact (WFF.localB_move _ _).mpr hl
  have eψ : ψ.instFresh = χ := WFF.instFresh_abstractFresh hT χ
  refine ⟨⟨P, .ex T ψ⟩, ⟨Γ.focus, hp, C.bd, le_rfl, rfl,
    ⟨rfl, (WFF.upFree_subst _ _ χ).mpr hχ⟩, rfl, hT, (WFF.localB_subst _ _ χ).mpr hχl⟩,
    ?_, ?_, ?_⟩
  · intro r ho
    obtain ⟨φ, hφ, ho⟩ := (WFF.occ_conjF r _).mp ((WFF.occ_subst r _ _ χ).mp ho)
    obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ
    exact ⟨x, hx, (WFF.occ_move r _ _).mp ho⟩
  · -- `∃` on the left: the root made again
    intro Δ Θ hΔ hΘ ⟨d₀⟩
    have hFF : F.In F := Ctx.In.refl _
    have hCF : C.In F := ⟨(P.le_addEntry _).view.tree, (P.le_addEntry _).sd⟩
    have hEF : E.In F := ⟨Tree.Le.refl _, rfl⟩
    have hΔF := HypsIn.mono hΔ hCF
    have hΘF := HypsIn.mono hΘ hCF
    let A'' := A.pmap (fun x hx => (⟨F, x.2.move hx⟩ : Hyp σ)) hA
    have hA''F : HypsIn A'' F := fun y hy => by
      obtain ⟨_, _, rfl⟩ := List.mem_pmap.mp hy; exact hFF
    have hAF : HypsIn A F := fun x hx => (hAE x hx).trans hEF
    obtain ⟨d₁⟩ := retree (C' := F) (Δ' := A ++ Δ) (Θ' := Θ) d₀ hEF.tree hEF.sd
      (hypsIn_append hAE (HypsIn.mono hΔ hCE)) (HypsIn.mono hΘ hCE) (List.Subset.refl _)
      (List.Subset.refl _) (hypsIn_append hAF hΔF) hΘF
    obtain ⟨d₂⟩ := sameLs (C := F) hΘF (L' := A'') (L := A)
      (List.forall₂_pmap _ A hA fun x hx => by
        obtain ⟨hp, ht, hxE⟩ := (hA₀ x hx).1.facts
        exact Hyp.same_moved (hxE.trans hEF) hFF hp (hA₀ x hx).2 (hA x hx) fun _ _ => rfl)
      hAF hA''F hΔF ⟨d₁⟩
    have eA : (A.pmap (fun x hx => x.2.move hx) hA).map (fun φ => (⟨F, φ⟩ : Hyp σ)) = A'' := by
      simp only [A'', List.map_pmap]
    obtain ⟨d₃⟩ := conjL hFF (A.pmap (fun x hx => x.2.move hx) hA) (Δ := Δ) hΔF hΘF
      (by rw [eA]; exact ⟨d₂⟩)
    have e₁ : (ψ.move ((Ctx.inc_on hPC).moves.bind T)).instFresh = χ := by
      rw [WFF.move_id ψ _ (.refl _) (fun _ _ => rfl), WFF.mono_self]; exact eψ
    have hd : HypsIn (⟨P, WFF.ex T ψ⟩ :: Δ) C := HypsIn.cons hPC hΔ
    obtain ⟨d₄⟩ := wkn (Δ' := ⟨F, χ⟩ :: ⟨P, WFF.ex T ψ⟩ :: Δ) d₃
      (fun z hz => by simp only [List.mem_cons] at hz ⊢; tauto) (List.Subset.refl _)
      (HypsIn.cons hFF (HypsIn.mono hd hCF)) hΘF
    rw [← e₁] at d₄
    exact ⟨.exL List.mem_cons_self hPC d₄⟩
  · -- `∃` on the right: at the new root
    intro Δ Θ hΔ hΘ ext
    let G := P.on E hPE
    have hG : G.In E := ⟨Tree.Le.refl _, rfl⟩
    let t : Term σ G.toView T := Term.eta T _ (P.toView.ty_newRoot T)
    have e₁ : (ψ.move ((Ctx.inc_on hPE).moves.bind T)).inst t = χ := by
      rw [← eψ]; unfold WFF.instFresh; rw [← WFF.wk_le]
    obtain ⟨d₀⟩ := conjR (C := E) hG (A.pmap (fun x hx => x.2.move hx) hA)
      (Θ := ⟨P, WFF.ex T ψ⟩ :: Θ) hΔ (HypsIn.cons hPE hΘ)
      (fun φ hφ => by
        obtain ⟨x, hx, rfl⟩ := List.mem_pmap.mp hφ
        obtain ⟨hp, ht, hxE⟩ := (hA₀ x hx).1.facts
        obtain ⟨d'⟩ := ext x hx
        obtain ⟨d''⟩ := wkn (Θ' := x :: ⟨P, WFF.ex T ψ⟩ :: Θ) d' (List.Subset.refl _)
          (fun z hz => by simp only [List.mem_cons] at hz ⊢; tauto) hΔ
          (HypsIn.cons hxE (HypsIn.cons hPE hΘ))
        exact sameR d'' (Hyp.same_moved hxE hG hp (hA₀ x hx).2 (hA x hx) fun _ _ => rfl) hΔ
          (HypsIn.cons hPE hΘ))
    have d₀' : Der σ true E Δ (⟨G, χ⟩ :: ⟨P, WFF.ex T ψ⟩ :: Θ) := d₀
    rw [← e₁] at d₀'
    exact ⟨.exR List.mem_cons_self hPE t d₀'⟩

/-- ⭐**`∀R`** (every system; a root of a local type). -/
theorem CraigStmt.allR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {T : VarType} {φ : WFF σ (Γ.bind T)}
    (hT : T.Local) (h : ⟨Γ, .all T φ⟩ ∈ Θ) (hx : Γ.In C)
    (ih : CraigStmt ((Γ.on C hx).addEntry (.decl T)) Δ
      (⟨_, (φ.move ((Ctx.inc_on hx).moves.bind T)).instFresh⟩ :: Θ)) : CraigStmt C Δ Θ := by
  classical
  let E := (Γ.on C hx).addEntry (.decl T)
  let φ' : Hyp σ := ⟨E, (φ.move ((Ctx.inc_on hx).moves.bind T)).instFresh⟩
  have hCE : C.In E := ⟨((Γ.on C hx).le_addEntry _).view.tree, ((Γ.on C hx).le_addEntry _).sd⟩
  have hp : C.tree.Has Γ.focus := (Γ.on C hx).here
  have hEE : E.In E := Ctx.In.refl _
  have hd : TreeDrop Γ.focus C.tree E.tree := TreeDrop.addEntry hp hT
  have key : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), ⟨Γ, .all T φ⟩ ∈ Θ₁ → Δ ⊆ Δ₁ ++ Δ₂ →
      Θ ⊆ Θ₁ ++ Θ₂ → HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C →
      ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M := by
    intro Δ₁ Θ₁ Δ₂ Θ₂ hq sΔ sΘ h₁ h₂
    have h₁' : HypsIn (Δ₁ ++ (φ' :: Θ₁)) E :=
      hypsIn_append (HypsIn.mono (HypsIn.app_left h₁) hCE)
        (HypsIn.cons hEE (HypsIn.mono (HypsIn.app_right h₁) hCE))
    obtain ⟨M', I⟩ := ih Δ₁ (φ' :: Θ₁) Δ₂ Θ₂ sΔ
      (fun z hz => by
        have := @sΘ z; simp only [List.mem_append, List.mem_cons] at hz this ⊢; tauto)
      h₁' (HypsIn.mono h₂ hCE)
    refine Itp.fold hCE (fun x : Hyp σ => x.1.focus = Γ.focus) (exWrap hx hT)
      (Piece.lowerDrop hCE.tree hCE.sd le_rfl hd) I h₁' h₂ (fun K hK d => ?_) ?_
    · obtain ⟨d'⟩ := wkn (Δ' := Δ₁) (Θ' := φ' :: (K ++ Θ₁)) d (List.Subset.refl _)
        (fun y hy => by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto)
        (HypsIn.app_left h₁') (HypsIn.cons hEE (hypsIn_append (HypsIn.mono hK hCE)
          (HypsIn.mono (HypsIn.app_right h₁) hCE)))
      exact ⟨.allR (List.mem_append_right _ hq) hx d'⟩
    · rintro r ⟨z, hz, ho⟩
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with hz | rfl | hz
      · exact ⟨z, List.mem_append_left _ hz, ho⟩
      · exact occR hq ((WFF.occ_move r _ φ).mp ((WFF.occ_instFresh r _).mp ho))
      · exact ⟨z, List.mem_append_right _ hz, ho⟩
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΘ h) with hq | hq
  · exact key _ _ _ _ hq sΔ sΘ h₁ h₂
  · obtain ⟨M, I⟩ := key _ _ _ _ hq (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₂ h₁⟩

/-- ⭐**`∃L`** (every system; a root of a local type). -/
theorem CraigStmt.exL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {T : VarType} {φ : WFF σ (Γ.bind T)}
    (hT : T.Local) (h : ⟨Γ, .ex T φ⟩ ∈ Δ) (hx : Γ.In C)
    (ih : CraigStmt ((Γ.on C hx).addEntry (.decl T))
      (⟨_, (φ.move ((Ctx.inc_on hx).moves.bind T)).instFresh⟩ :: Δ) Θ) :
    CraigStmt C Δ Θ := by
  classical
  let E := (Γ.on C hx).addEntry (.decl T)
  let φ' : Hyp σ := ⟨E, (φ.move ((Ctx.inc_on hx).moves.bind T)).instFresh⟩
  have hCE : C.In E := ⟨((Γ.on C hx).le_addEntry _).view.tree, ((Γ.on C hx).le_addEntry _).sd⟩
  have hp : C.tree.Has Γ.focus := (Γ.on C hx).here
  have hEE : E.In E := Ctx.In.refl _
  have hd : TreeDrop Γ.focus C.tree E.tree := TreeDrop.addEntry hp hT
  have key : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), ⟨Γ, .ex T φ⟩ ∈ Δ₁ → Δ ⊆ Δ₁ ++ Δ₂ →
      Θ ⊆ Θ₁ ++ Θ₂ → HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C →
      ∃ M, Itp C Δ₁ Θ₁ Δ₂ Θ₂ M := by
    intro Δ₁ Θ₁ Δ₂ Θ₂ hq sΔ sΘ h₁ h₂
    have h₁' : HypsIn ((φ' :: Δ₁) ++ Θ₁) E := HypsIn.cons hEE (HypsIn.mono h₁ hCE)
    obtain ⟨M', I⟩ := ih (φ' :: Δ₁) Θ₁ Δ₂ Θ₂
      (fun z hz => by
        have := @sΔ z; simp only [List.mem_append, List.mem_cons] at hz this ⊢; tauto)
      sΘ h₁' (HypsIn.mono h₂ hCE)
    refine Itp.fold hCE (fun x : Hyp σ => x.1.focus = Γ.focus) (exWrap hx hT)
      (Piece.lowerDrop hCE.tree hCE.sd le_rfl hd) I h₁' h₂
      (fun K _ d => ⟨.exL hq hx d⟩) ?_
    rintro r ⟨z, hz, ho⟩
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with (rfl | hz) | hz
    · exact occL hq ((WFF.occ_move r _ φ).mp ((WFF.occ_instFresh r _).mp ho))
    · exact ⟨z, List.mem_append_left _ hz, ho⟩
    · exact ⟨z, List.mem_append_right _ hz, ho⟩
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases List.mem_append.mp (sΔ h) with hq | hq
  · exact key _ _ _ _ hq sΔ sΘ h₁ h₂
  · obtain ⟨M, I⟩ := key _ _ _ _ hq (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₂ h₁⟩

end Der


namespace Der

theorem localB_cons {x : Hyp σ} {L : List (Hyp σ)} (hx : x.2.LocalB) (h : ∀ y ∈ L, y.2.LocalB) :
    ∀ y ∈ x :: L, y.2.LocalB := fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (h y)

/-- ⭐⭐**Craig's statement for every cut-free derivation in the fragment** (every system of the
    cube, weak forms; `∀`/`∃` over local types, roots of local types): every split of its
    sequent has an interpolant. -/
theorem craigA (hW : ModalSys.WeakForms) :
    ∀ {C : Ctx} {Δ Θ : List (Hyp σ)}, Der σ false C Δ Θ → C.tree.LocalEntries →
      (∀ x ∈ Δ, x.2.LocalB) → (∀ x ∈ Θ, x.2.LocalB) → CraigStmt C Δ Θ
  | _, _, _, .ax hat hl hr e, _, _, _ => CraigStmt.ax hat hl hr e
  | _, _, _, .botL hl, _, _, _ => CraigStmt.botL hl
  | _, _, _, .topR hr, _, _, _ => CraigStmt.topR hr
  | _, _, _, .andL h d, hL, hΔ, hΘ =>
      have hv := hΔ _ h
      CraigStmt.andL h (craigA hW d hL
        (localB_cons hv.1 (localB_cons hv.2 hΔ)) hΘ)
  | _, _, _, .andR h d₁ d₂, hL, hΔ, hΘ =>
      have hv := hΘ _ h
      CraigStmt.andR h (craigA hW d₁ hL hΔ (localB_cons hv.1 hΘ))
        (craigA hW d₂ hL hΔ (localB_cons hv.2 hΘ))
  | _, _, _, .orL h d₁ d₂, hL, hΔ, hΘ =>
      have hv := hΔ _ h
      CraigStmt.orL h (craigA hW d₁ hL (localB_cons hv.1 hΔ) hΘ)
        (craigA hW d₂ hL (localB_cons hv.2 hΔ) hΘ)
  | _, _, _, .orR h d, hL, hΔ, hΘ =>
      have hv := hΘ _ h
      CraigStmt.orR h (craigA hW d hL hΔ
        (localB_cons hv.1 (localB_cons hv.2 hΘ)))
  | _, _, _, .impL h d₁ d₂, hL, hΔ, hΘ =>
      have hv := hΔ _ h
      CraigStmt.impL h (craigA hW d₁ hL hΔ (localB_cons hv.1 hΘ))
        (craigA hW d₂ hL (localB_cons hv.2 hΔ) hΘ)
  | _, _, _, .impR h d, hL, hΔ, hΘ =>
      have hv := hΘ _ h
      CraigStmt.impR h (craigA hW d hL (localB_cons hv.1 hΔ)
        (localB_cons hv.2 hΘ))
  | _, _, _, @Der.allL _ _ _ _ _ _ _ 0 _ _ _ h hx t d, hL, hΔ, hΘ =>
      have hv := hΔ _ h
      CraigStmt.allL h hx t (craigA hW d hL
        (localB_cons ((WFF.localB_inst _ t).mpr ((WFF.localB_move _ _).mpr hv.2.2)) hΔ) hΘ)
  | _, _, _, @Der.allL _ _ _ _ _ _ _ (_ + 1) _ _ _ h _ _ _, _, hΔ, _ =>
      absurd (hΔ _ h).1 (Nat.succ_ne_zero _)
  | _, _, _, @Der.exR _ _ _ _ _ _ _ 0 _ _ _ h hx t d, hL, hΔ, hΘ =>
      have hv := hΘ _ h
      CraigStmt.exR h hx t (craigA hW d hL hΔ
        (localB_cons ((WFF.localB_inst _ t).mpr ((WFF.localB_move _ _).mpr hv.2.2)) hΘ))
  | _, _, _, @Der.exR _ _ _ _ _ _ _ (_ + 1) _ _ _ h _ _ _, _, _, hΘ =>
      absurd (hΘ _ h).1 (Nat.succ_ne_zero _)
  | C, _, _, @Der.allR _ _ _ _ Γ _ _ 0 _ T φ h hx d, hL, hΔ, hΘ =>
      have hv := hΘ _ h
      CraigStmt.allR hv.2.1 h hx (craigA hW d
        (Tree.LocalEntries.addEntry (V := (Γ.on C hx).toView) hL hv.2.1) hΔ
        (localB_cons ((WFF.localB_instFresh _).mpr ((WFF.localB_move _ _).mpr hv.2.2)) hΘ))
  | _, _, _, @Der.allR _ _ _ _ _ _ _ (_ + 1) _ _ _ h _ _, _, _, hΘ =>
      absurd (hΘ _ h).1 (Nat.succ_ne_zero _)
  | C, _, _, @Der.exL _ _ _ _ Γ _ _ 0 _ T φ h hx d, hL, hΔ, hΘ =>
      have hv := hΔ _ h
      CraigStmt.exL hv.2.1 h hx (craigA hW d
        (Tree.LocalEntries.addEntry (V := (Γ.on C hx).toView) hL hv.2.1)
        (localB_cons ((WFF.localB_instFresh _).mpr ((WFF.localB_move _ _).mpr hv.2.2)) hΔ) hΘ)
  | _, _, _, @Der.exL _ _ _ _ _ _ _ (_ + 1) _ _ _ h _ _, _, hΔ, _ =>
      absurd (hΔ _ h).1 (Nat.succ_ne_zero _)
  | _, _, _, .refl hx t d, hL, hΔ, hΘ =>
      CraigStmt.refl hx t (craigA hW d hL
        (localB_cons trivial hΔ) hΘ)
  | _, _, _, .repl hx hφ s t he ha hee haa d, hL, hΔ, hΘ =>
      CraigStmt.repl hx hφ s t he ha hee haa (craigA hW d hL
        (localB_cons ((WFF.localB_inst _ t).mpr hφ.localB) hΔ) hΘ)
  | _, _, _, .boxR h hx d, hL, hΔ, hΘ =>
      have hv := hΘ _ h
      CraigStmt.boxR hL h hx (craigA hW d (hL.add _ _) hΔ
        (localB_cons ((WFF.localB_move _ _).mpr hv) hΘ))
  | _, _, _, .boxL h hx ha d, hL, hΔ, hΘ =>
      have hv := hΔ _ h
      CraigStmt.boxL h hx ha (craigA hW d hL
        (localB_cons ((WFF.localB_move _ _).mpr hv) hΔ) hΘ)
  | _, _, _, .upL hh h d, hL, hΔ, hΘ =>
      have hv := hΔ _ h
      CraigStmt.upL hh h (craigA hW d hL (localB_cons hv hΔ) hΘ)
  | _, _, _, .upR hh h d, hL, hΔ, hΘ =>
      have hv := hΘ _ h
      CraigStmt.upR hh h (craigA hW d hL hΔ (localB_cons hv hΘ))
  | _, _, _, .optL h hx hy' d, hL, hΔ, hΘ =>
      have hv := hΔ _ h
      CraigStmt.optL h hx hy' (fun _ hX => hL.wit hX.2)
        (craigA hW d (hL.openF _ _)
          (localB_cons ((WFF.localB_move _ _).mpr hv) hΔ) hΘ)
  | _, _, _, .optR h hx hy' ho d, hL, hΔ, hΘ =>
      have hv := hΘ _ h
      CraigStmt.optR h hx hy' ho (craigA hW d hL hΔ
        (localB_cons ((WFF.localB_mono _ _).mpr ((WFF.localB_move _ _).mpr hv)) hΘ))
  | _, _, _, .serial hD hp d, hL, hΔ, hΘ =>
      CraigStmt.serial hL hD hp (craigA hW d (hL.add _ _) hΔ hΘ)
  | _, _, _, .cover _ c _ _ _, _, _, _ => CraigStmt.cover hW c
  | _, _, _, .cut hk _ _ _, _, _, _ => absurd hk (by decide)

end Der

/-! ## One formula at the focus -/

namespace MF

/-- ⭐**A multiformula as one formula**, each piece read at `X` by `f`. -/
def toWFFf (X : Ctx) : (M : MF σ) → (∀ x ∈ M.atoms, WFF σ X) → WFF σ X
  | atom x, f => f x List.mem_cons_self
  | top, _ => .top
  | bot, _ => .bot
  | and M N, f => .and (toWFFf X M fun x hx => f x (List.mem_append_left _ hx))
      (toWFFf X N fun x hx => f x (List.mem_append_right _ hx))
  | or M N, f => .or (toWFFf X M fun x hx => f x (List.mem_append_left _ hx))
      (toWFFf X N fun x hx => f x (List.mem_append_right _ hx))

theorem localB_toWFFf (X : Ctx) : ∀ (M : MF σ) (f : ∀ x ∈ M.atoms, WFF σ X),
    (∀ x hx, (f x hx).LocalB) → (M.toWFFf X f).LocalB
  | atom x, _, hf => hf x _
  | top, _, _ => trivial
  | bot, _, _ => trivial
  | and M N, _, hf => ⟨localB_toWFFf X M _ fun x _ => hf x _, localB_toWFFf X N _ fun x _ => hf x _⟩
  | or M N, _, hf => ⟨localB_toWFFf X M _ fun x _ => hf x _, localB_toWFFf X N _ fun x _ => hf x _⟩

theorem occ_toWFFf (X : Ctx) (r : σ.RelSyms) : ∀ (M : MF σ) (f : ∀ x ∈ M.atoms, WFF σ X),
    (∀ x hx, (f x hx).Occ r → x.2.Occ r) → (M.toWFFf X f).Occ r → M.Occ r
  | atom x, _, hf, ho => ⟨x, List.mem_cons_self, hf x _ ho⟩
  | top, _, _, ho => ho.elim
  | bot, _, _, ho => ho.elim
  | and M N, _, hf, ho => ho.elim
      (fun ho => let ⟨y, hy, h⟩ := occ_toWFFf X r M _ (fun x _ => hf x _) ho
        ⟨y, List.mem_append_left _ hy, h⟩)
      (fun ho => let ⟨y, hy, h⟩ := occ_toWFFf X r N _ (fun x _ => hf x _) ho
        ⟨y, List.mem_append_right _ hy, h⟩)
  | or M N, _, hf, ho => ho.elim
      (fun ho => let ⟨y, hy, h⟩ := occ_toWFFf X r M _ (fun x _ => hf x _) ho
        ⟨y, List.mem_append_left _ hy, h⟩)
      (fun ho => let ⟨y, hy, h⟩ := occ_toWFFf X r N _ (fun x _ => hf x _) ho
        ⟨y, List.mem_append_right _ hy, h⟩)

end MF

namespace Der

theorem toWFFf_R {X : Ctx} (hX : X.In C) : ∀ (M : MF σ) (f : ∀ x ∈ M.atoms, WFF σ X),
      (∀ x ∈ M.atoms, x.1.In C) → (∀ x (hx : x ∈ M.atoms) {Δ Θ : List (Hyp σ)}, HypsIn Δ C →
        HypsIn Θ C → Nonempty (Der σ true C Δ (x :: Θ)) →
        Nonempty (Der σ true C Δ (⟨X, f x hx⟩ :: Θ))) →
      ∀ {Δ Θ : List (Hyp σ)}, HypsIn Δ C → HypsIn Θ C →
      (∀ c ∈ M.cnf, Nonempty (Der σ true C Δ (c ++ Θ))) →
      Nonempty (Der σ true C Δ (⟨X, M.toWFFf X f⟩ :: Θ))
  | .atom x, _, _, tR, Δ, Θ, hΔ, hΘ, hc => tR x _ hΔ hΘ (hc [x] (by simp [MF.cnf]))
  | .top, _, _, _, _, _, _, _, _ => ⟨.topR List.mem_cons_self⟩
  | .bot, _, _, _, _, _, hΔ, hΘ, hc => by
      obtain ⟨d⟩ := hc [] (by simp [MF.cnf])
      exact wkn d (List.Subset.refl _) (fun _ h => List.mem_cons_of_mem _ h) hΔ
        (HypsIn.cons hX hΘ)
  | .and M N, f, hA, tR, Δ, Θ, hΔ, hΘ, hc => by
      have hT : HypsIn (⟨X, (MF.and M N).toWFFf X f⟩ :: Θ) C := HypsIn.cons hX hΘ
      obtain ⟨d₁⟩ := toWFFf_R hX M _ (fun x hx => hA x (List.mem_append_left _ hx))
        (fun x hx => tR x (List.mem_append_left _ hx)) hΔ hT
        fun c hc' => (hc c (List.mem_append_left _ hc')).elim fun d =>
          wkn d (List.Subset.refl _) (fun z hz => by
            simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) hΔ
            (fun z hz => by
              rcases List.mem_append.mp hz with hz | hz
              · exact (hA z (MF.mem_atoms_of_cnf hc' z hz |> List.mem_append_left _))
              · exact hT z hz)
      obtain ⟨d₂⟩ := toWFFf_R hX N _ (fun x hx => hA x (List.mem_append_right _ hx))
        (fun x hx => tR x (List.mem_append_right _ hx)) hΔ hT
        fun c hc' => (hc c (List.mem_append_right _ hc')).elim fun d =>
          wkn d (List.Subset.refl _) (fun z hz => by
            simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) hΔ
            (fun z hz => by
              rcases List.mem_append.mp hz with hz | hz
              · exact (hA z (MF.mem_atoms_of_cnf hc' z hz |> List.mem_append_right _))
              · exact hT z hz)
      exact ⟨.andR List.mem_cons_self d₁ d₂⟩
  | .or M N, f, hA, tR, Δ, Θ, hΔ, hΘ, hc => by
      have hT : HypsIn (⟨X, (MF.or M N).toWFFf X f⟩ :: Θ) C := HypsIn.cons hX hΘ
      have hN : HypsIn (⟨X, N.toWFFf X fun x hx => f x (List.mem_append_right _ hx)⟩ ::
          ⟨X, (MF.or M N).toWFFf X f⟩ :: Θ) C := HypsIn.cons hX hT
      obtain ⟨d⟩ := toWFFf_R hX M _ (fun x hx => hA x (List.mem_append_left _ hx))
        (fun x hx => tR x (List.mem_append_left _ hx)) hΔ hN
        fun c hc₁ => by
          have hcC : HypsIn c C := fun z hz =>
            (hA z (List.mem_append_left _ (MF.mem_atoms_of_cnf hc₁ z hz)))
          obtain ⟨e⟩ := toWFFf_R hX N _ (fun x hx => hA x (List.mem_append_right _ hx))
            (fun x hx => tR x (List.mem_append_right _ hx)) hΔ
            (hypsIn_append hcC hT) fun c' hc₂ => by
              obtain ⟨d⟩ := hc (c ++ c') (by
                simp only [MF.cnf, MF.prod, List.mem_flatMap, List.mem_map]
                exact ⟨c, hc₁, c', hc₂, rfl⟩)
              have hc'C : HypsIn c' C := fun z hz =>
                (hA z (List.mem_append_right _ (MF.mem_atoms_of_cnf hc₂ z hz)))
              exact wkn d (List.Subset.refl _) (fun z hz => by
                  simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) hΔ
                (hypsIn_append hc'C (hypsIn_append hcC hT))
          exact wkn e (List.Subset.refl _) (fun z hz => by
              simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) hΔ
            (hypsIn_append hcC hN)
      exact ⟨.orR List.mem_cons_self d⟩

/-- ⭐**The dual clauses on the left make the formula on the left.** -/
theorem toWFFf_L {X : Ctx} (hX : X.In C) : ∀ (M : MF σ) (f : ∀ x ∈ M.atoms, WFF σ X),
      (∀ x ∈ M.atoms, x.1.In C) → (∀ x (hx : x ∈ M.atoms) {Δ Θ : List (Hyp σ)}, HypsIn Δ C →
        HypsIn Θ C → Nonempty (Der σ true C (x :: Δ) Θ) →
        Nonempty (Der σ true C (⟨X, f x hx⟩ :: Δ) Θ)) →
      ∀ {Δ Θ : List (Hyp σ)}, HypsIn Δ C → HypsIn Θ C →
      (∀ c ∈ M.dnf, Nonempty (Der σ true C (c ++ Δ) Θ)) →
      Nonempty (Der σ true C (⟨X, M.toWFFf X f⟩ :: Δ) Θ)
  | .atom x, _, _, tR, Δ, Θ, hΔ, hΘ, hc => tR x _ hΔ hΘ (hc [x] (by simp [MF.dnf]))
  | .top, _, _, _, _, _, hΔ, hΘ, hc => by
      obtain ⟨d⟩ := hc [] (by simp [MF.dnf])
      exact wkn d (fun _ h => List.mem_cons_of_mem _ h) (List.Subset.refl _)
        (HypsIn.cons hX hΔ) hΘ
  | .bot, _, _, _, _, _, _, _, _ => ⟨.botL List.mem_cons_self⟩
  | .or M N, f, hA, tR, Δ, Θ, hΔ, hΘ, hc => by
      have hD : HypsIn (⟨X, (MF.or M N).toWFFf X f⟩ :: Δ) C := HypsIn.cons hX hΔ
      obtain ⟨d₁⟩ := toWFFf_L hX M _ (fun x hx => hA x (List.mem_append_left _ hx))
        (fun x hx => tR x (List.mem_append_left _ hx)) hD hΘ
        fun c hc' => (hc c (List.mem_append_left _ hc')).elim fun d =>
          wkn d (fun z hz => by
            simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) (List.Subset.refl _)
            (fun z hz => by
              rcases List.mem_append.mp hz with hz | hz
              · exact (hA z (MF.mem_atoms_of_dnf hc' z hz |> List.mem_append_left _))
              · exact hD z hz) hΘ
      obtain ⟨d₂⟩ := toWFFf_L hX N _ (fun x hx => hA x (List.mem_append_right _ hx))
        (fun x hx => tR x (List.mem_append_right _ hx)) hD hΘ
        fun c hc' => (hc c (List.mem_append_right _ hc')).elim fun d =>
          wkn d (fun z hz => by
            simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) (List.Subset.refl _)
            (fun z hz => by
              rcases List.mem_append.mp hz with hz | hz
              · exact (hA z (MF.mem_atoms_of_dnf hc' z hz |> List.mem_append_right _))
              · exact hD z hz) hΘ
      exact ⟨.orL List.mem_cons_self d₁ d₂⟩
  | .and M N, f, hA, tR, Δ, Θ, hΔ, hΘ, hc => by
      have hD : HypsIn (⟨X, (MF.and M N).toWFFf X f⟩ :: Δ) C := HypsIn.cons hX hΔ
      have hN : HypsIn (⟨X, N.toWFFf X fun x hx => f x (List.mem_append_right _ hx)⟩ ::
          ⟨X, (MF.and M N).toWFFf X f⟩ :: Δ) C := HypsIn.cons hX hD
      obtain ⟨d⟩ := toWFFf_L hX M _ (fun x hx => hA x (List.mem_append_left _ hx))
        (fun x hx => tR x (List.mem_append_left _ hx)) hN hΘ
        fun c hc₁ => by
          have hcC : HypsIn c C := fun z hz =>
            (hA z (List.mem_append_left _ (MF.mem_atoms_of_dnf hc₁ z hz)))
          obtain ⟨e⟩ := toWFFf_L hX N _ (fun x hx => hA x (List.mem_append_right _ hx))
            (fun x hx => tR x (List.mem_append_right _ hx))
            (hypsIn_append hcC hD) hΘ fun c' hc₂ => by
              obtain ⟨d⟩ := hc (c ++ c') (by
                simp only [MF.dnf, MF.prod, List.mem_flatMap, List.mem_map]
                exact ⟨c, hc₁, c', hc₂, rfl⟩)
              have hc'C : HypsIn c' C := fun z hz =>
                (hA z (List.mem_append_right _ (MF.mem_atoms_of_dnf hc₂ z hz)))
              exact wkn d (fun z hz => by
                  simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) (List.Subset.refl _)
                (hypsIn_append hc'C (hypsIn_append hcC hD)) hΘ
          exact wkn e (fun z hz => by
              simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) (List.Subset.refl _)
            (hypsIn_append hcC hN) hΘ
      exact ⟨.andL List.mem_cons_self d⟩

/-! ## Back along the walk -/

/-- The context `i` moves back along the walk. -/
def _root_.V13.Ctx.downs : (Γ : Ctx) → (i : ℕ) → i ≤ Γ.past.length → Ctx
  | Γ, 0, _ => Γ
  | Γ, i + 1, h => Ctx.downs (Γ.down (List.ne_nil_of_length_pos (by omega))) i
      (by change i ≤ Γ.past.tail.length; rw [List.length_tail]; omega)

theorem _root_.V13.Ctx.downs_tree : ∀ (Γ : Ctx) (i : ℕ) (h : i ≤ Γ.past.length),
    (Γ.downs i h).tree = Γ.tree
  | _, 0, _ => rfl
  | Γ, i + 1, _ => Ctx.downs_tree (Γ.down _) i _

theorem _root_.V13.Ctx.downs_in {Γ C : Ctx} (hΓ : Γ.In C) (i : ℕ) (h : i ≤ Γ.past.length) :
    (Γ.downs i h).In C :=
  ⟨by rw [Ctx.downs_tree]; exact hΓ.tree, by
    change (Γ.downs i h).tree.nextSlot = _; rw [Ctx.downs_tree]; exact hΓ.sd⟩

/-- `i + 1` moves back is the `i`-th place of the walk. -/
theorem _root_.V13.Ctx.downs_focus : ∀ (Γ : Ctx) (i : ℕ) (h : i + 1 ≤ Γ.past.length),
    (Γ.downs (i + 1) h).focus = Γ.past[i]
  | Γ, 0, h => by
      change (Γ.past.head _) = _
      exact (List.getElem_zero _).symm
  | Γ, i + 1, h => by
      have hh : Γ.past ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h' : i + 1 ≤ (Γ.down hh).past.length := by
        change i + 1 ≤ Γ.past.tail.length; rw [List.length_tail]; omega
      change ((Γ.down hh).downs (i + 1) h').focus = _
      rw [Ctx.downs_focus (Γ.down hh) i h']
      change Γ.past.tail[i] = _
      rw [List.getElem_tail]

/-- ⭐**A formula `i` moves back, read at the focus**: `⇑ⁱ`. -/
def _root_.V13.WFF.ups : (Γ : Ctx) → (i : ℕ) → (h : i ≤ Γ.past.length) →
    WFF σ (Γ.downs i h) → WFF σ Γ
  | _, 0, _, φ => φ
  | Γ, i + 1, h, φ => .up (List.ne_nil_of_length_pos (by omega)) (WFF.ups (Γ.down _) i
      (by change i ≤ Γ.past.tail.length; rw [List.length_tail]; omega) φ)

theorem _root_.V13.WFF.occ_ups (r : σ.RelSyms) : ∀ (Γ : Ctx) (i : ℕ) (h : i ≤ Γ.past.length)
    (φ : WFF σ (Γ.downs i h)), (WFF.ups Γ i h φ).Occ r ↔ φ.Occ r
  | _, 0, _, _ => Iff.rfl
  | Γ, i + 1, _, φ => WFF.occ_ups r (Γ.down _) i _ φ

theorem _root_.V13.WFF.localB_ups : ∀ (Γ : Ctx) (i : ℕ) (h : i ≤ Γ.past.length)
    (φ : WFF σ (Γ.downs i h)), (WFF.ups Γ i h φ).LocalB ↔ φ.LocalB
  | _, 0, _, _ => Iff.rfl
  | Γ, i + 1, _, φ => WFF.localB_ups (Γ.down _) i _ φ

/-- ⭐**`⇑ⁱ` on the right**, from the formula `i` moves back. -/
theorem upsR : ∀ (i : ℕ) (Γ : Ctx) (h : i ≤ Γ.past.length), Γ.In C →
    ∀ (φ : WFF σ (Γ.downs i h)) {Δ Θ : List (Hyp σ)}, HypsIn Δ C → HypsIn Θ C →
      Nonempty (Der σ true C Δ (⟨Γ.downs i h, φ⟩ :: Θ)) →
      Nonempty (Der σ true C Δ (⟨Γ, WFF.ups Γ i h φ⟩ :: Θ))
  | 0, _, _, _, _, _, _, _, _, d => d
  | i + 1, Γ, h, hΓ, φ, Δ, Θ, hΔ, hΘ, ⟨d⟩ => by
      have hh : Γ.past ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hD : (Γ.down hh).In C := ⟨hΓ.tree, hΓ.sd⟩
      have hU : HypsIn (⟨Γ, WFF.ups Γ (i + 1) h φ⟩ :: Θ) C := HypsIn.cons hΓ hΘ
      obtain ⟨d₁⟩ := wkn (Θ' := ⟨Γ.downs (i + 1) h, φ⟩ :: ⟨Γ, WFF.ups Γ (i + 1) h φ⟩ :: Θ) d
        (List.Subset.refl _) (fun z hz => by simp only [List.mem_cons] at hz ⊢; tauto) hΔ
        (HypsIn.cons (Ctx.downs_in hΓ _ _) hU)
      obtain ⟨d₂⟩ := upsR i (Γ.down hh) _ hD φ hΔ hU ⟨d₁⟩
      exact ⟨.upR hh List.mem_cons_self d₂⟩

/-- ⭐**`⇑ⁱ` on the left**, from the formula `i` moves back. -/
theorem upsL : ∀ (i : ℕ) (Γ : Ctx) (h : i ≤ Γ.past.length), Γ.In C →
    ∀ (φ : WFF σ (Γ.downs i h)) {Δ Θ : List (Hyp σ)}, HypsIn Δ C → HypsIn Θ C →
      Nonempty (Der σ true C (⟨Γ.downs i h, φ⟩ :: Δ) Θ) →
      Nonempty (Der σ true C (⟨Γ, WFF.ups Γ i h φ⟩ :: Δ) Θ)
  | 0, _, _, _, _, _, _, _, _, d => d
  | i + 1, Γ, h, hΓ, φ, Δ, Θ, hΔ, hΘ, ⟨d⟩ => by
      have hh : Γ.past ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hD : (Γ.down hh).In C := ⟨hΓ.tree, hΓ.sd⟩
      have hU : HypsIn (⟨Γ, WFF.ups Γ (i + 1) h φ⟩ :: Δ) C := HypsIn.cons hΓ hΔ
      obtain ⟨d₁⟩ := wkn (Δ' := ⟨Γ.downs (i + 1) h, φ⟩ :: ⟨Γ, WFF.ups Γ (i + 1) h φ⟩ :: Δ) d
        (fun z hz => by simp only [List.mem_cons] at hz ⊢; tauto) (List.Subset.refl _)
        (HypsIn.cons (Ctx.downs_in hΓ _ _) hU) hΘ
      obtain ⟨d₂⟩ := upsL i (Γ.down hh) _ hD φ hU hΘ ⟨d₁⟩
      exact ⟨.upL hh List.mem_cons_self d₂⟩

/-- ⭐⭐⭐**Craig interpolation** (every system of the cube, weak forms; `∀`/`∃` over local
    types, roots of local types; at a context whose tree is its focus and the walk to it): from
    `φ ⇒ ψ`, a formula `χ` with `φ ⇒ χ` and `χ ⇒ ψ`, cut-free, every relation symbol of `χ` in
    both.  A piece at the `i`-th place of the walk is read at the focus under `⇑ⁱ`. -/
theorem craig (hW : ModalSys.WeakForms) {Γ : Ctx}
    (hwalk : ∀ q, Γ.tree.Has q → q = Γ.focus ∨ q ∈ Γ.past)
    (hL : Γ.tree.LocalEntries) {φ ψ : WFF σ Γ} (hφ : φ.LocalB) (hψ : ψ.LocalB)
    (d : Der σ true Γ [⟨Γ, φ⟩] [⟨Γ, ψ⟩]) :
    ∃ χ : WFF σ Γ, Nonempty (Der σ false Γ [⟨Γ, φ⟩] [⟨Γ, χ⟩]) ∧
      Nonempty (Der σ false Γ [⟨Γ, χ⟩] [⟨Γ, ψ⟩]) ∧ (∀ r, χ.Occ r → φ.Occ r ∧ ψ.Occ r) ∧
      χ.LocalB := by
  have hΓ : Γ.In Γ := Ctx.In.refl _
  have h1 : HypsIn [⟨Γ, φ⟩] Γ := HypsIn.cons hΓ fun _ h => by cases h
  have h2 : HypsIn [⟨Γ, ψ⟩] Γ := HypsIn.cons hΓ fun _ h => by cases h
  have h0 : HypsIn ([] : List (Hyp σ)) Γ := fun _ h => by cases h
  obtain ⟨d'⟩ := cutElim d h1 h2
  obtain ⟨M, I⟩ := craigA hW d' hL
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hφ)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hψ)
    [⟨Γ, φ⟩] [] [] [⟨Γ, ψ⟩] (List.subset_append_left _ _) (List.subset_append_right _ _)
    (hypsIn_append h1 h0) (hypsIn_append h0 h2)
  have hA : ∀ x ∈ M.atoms, x.1.In Γ ∧ x.1.past = [] ∧ x.1.tree = Γ.tree ∧
      ∃ (i : ℕ) (h : i ≤ Γ.past.length), x.1.focus = (Γ.downs i h).focus := fun x hx => by
    obtain ⟨q, hq, b, hb, e, -⟩ := I.piece x hx
    rw [e]
    refine ⟨⟨Tree.Le.refl _, rfl⟩, rfl, rfl, ?_⟩
    rcases hwalk q hq with rfl | hq'
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq'
      exact ⟨j + 1, hj, (Ctx.downs_focus Γ j hj).symm⟩
  choose hxΓ hp ht i hi hf using hA
  have hK : ∀ x (hx : x ∈ M.atoms), x.1.Moves (fun p => p) (Γ.downs (i x hx) (hi x hx)) :=
    fun x hx => Ctx.moves_of (hp x hx) (by rw [ht x hx, Ctx.downs_tree]; exact Tree.Le.refl _)
      (hf x hx) ((hxΓ x hx).sd.trans (Ctx.downs_in hΓ _ _).sd.symm)
  let f : ∀ x ∈ M.atoms, WFF σ Γ := fun x hx =>
    WFF.ups Γ (i x hx) (hi x hx) (x.2.move (hK x hx))
  have hS : ∀ x (hx : x ∈ M.atoms),
      Hyp.Same Γ ⟨Γ.downs (i x hx) (hi x hx), x.2.move (hK x hx)⟩ x := fun x hx =>
    Hyp.same_moved (hxΓ x hx) (Ctx.downs_in hΓ _ _) (hp x hx) (hf x hx) _ fun _ _ => rfl
  refine ⟨M.toWFFf Γ f, ?_, ?_, fun r ho => ?_, MF.localB_toWFFf Γ M f fun x hx => ?_⟩
  · obtain ⟨e⟩ := toWFFf_R hΓ M f hxΓ (fun x hx Δ Θ hΔ hΘ ⟨d⟩ =>
        (sameR d (hS x hx) hΔ hΘ).elim fun d' =>
          upsR _ Γ _ hΓ _ hΔ hΘ ⟨d'⟩) h1 h0 fun c hc => I.right c hc
    exact cutElim e h1 (HypsIn.cons hΓ h0)
  · obtain ⟨e⟩ := toWFFf_L hΓ M f hxΓ (fun x hx Δ Θ hΔ hΘ ⟨d⟩ =>
        (sameL d (hS x hx) hΔ hΘ).elim fun d' =>
          upsL _ Γ _ hΓ _ hΔ hΘ ⟨d'⟩) h0 h2 fun c hc => I.left c hc
    exact cutElim e (HypsIn.cons hΓ h0) h2
  · obtain ⟨⟨y, hy, h₁⟩, ⟨z, hz, h₂⟩⟩ := I.occ r (MF.occ_toWFFf Γ r M f
      (fun x hx ho => (WFF.occ_move r _ _).mp ((WFF.occ_ups r _ _ _ _).mp ho)) ho)
    simp only [List.append_nil, List.nil_append, List.mem_singleton] at hy hz
    subst hy hz
    exact ⟨h₁, h₂⟩
  · obtain ⟨_, _, _, _, _, -, hl⟩ := I.piece x hx
    exact (WFF.localB_ups _ _ _ _).mpr ((WFF.localB_move _ _).mpr hl)

/-! ## In natural deduction -/

/-- `→` introduced on the right. -/
theorem impIntro {k : Bool} {Γ : Ctx} {a b : WFF σ Γ} (d : Der σ k Γ [⟨Γ, a⟩] [⟨Γ, b⟩]) :
    Nonempty (Der σ k Γ [] [⟨Γ, a.imp b⟩]) := by
  have hΓ : Γ.In Γ := Ctx.In.refl _
  obtain ⟨d'⟩ := wkn (Δ' := [⟨Γ, a⟩]) (Θ' := [⟨Γ, b⟩, ⟨Γ, a.imp b⟩]) d (List.Subset.refl _)
    (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
    (HypsIn.cons hΓ fun _ h => by cases h) (HypsIn.cons hΓ (HypsIn.cons hΓ fun _ h => by cases h))
  exact ⟨.impR (List.mem_singleton_self _) d'⟩

/-- `→` eliminated, by a cut. -/
theorem impElim {Γ : Ctx} {a b : WFF σ Γ} (d : Der σ true Γ [] [⟨Γ, a.imp b⟩]) :
    Nonempty (Der σ true Γ [⟨Γ, a⟩] [⟨Γ, b⟩]) := by
  have hΓ : Γ.In Γ := Ctx.In.refl _
  have h0 : HypsIn ([] : List (Hyp σ)) Γ := fun _ h => by cases h
  obtain ⟨d₁⟩ := wkn (Δ' := [⟨Γ, a⟩]) (Θ' := [⟨Γ, a.imp b⟩, ⟨Γ, b⟩]) d (List.nil_subset _)
    (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto)
    (HypsIn.cons hΓ h0) (HypsIn.cons hΓ (HypsIn.cons hΓ h0))
  obtain ⟨i₁⟩ := Der.axSame (k := true) (C := Γ) (Δ := [⟨Γ, a.imp b⟩, ⟨Γ, a⟩])
    (Θ := [⟨Γ, a⟩, ⟨Γ, b⟩]) (φ := a) (by simp) (by simp) hΓ
  obtain ⟨i₂⟩ := Der.axSame (k := true) (C := Γ) (Δ := [⟨Γ, b⟩, ⟨Γ, a.imp b⟩, ⟨Γ, a⟩])
    (Θ := [⟨Γ, b⟩]) (φ := b) (by simp) (by simp) hΓ
  exact ⟨.cut rfl hΓ (φ := a.imp b) d₁ (.impL List.mem_cons_self i₁ i₂)⟩

/-- ⭐⭐⭐**Craig interpolation in natural deduction** (every system of the cube, weak forms;
    `∀`/`∃` over local types, roots of local types; at a context whose tree is one place):
    from `⊢ φ → ψ`, a formula `χ` with `⊢ φ → χ` and `⊢ χ → ψ`, every relation symbol of `χ` in
    both. -/
theorem craigND (hW : ModalSys.WeakForms) {Γ : Ctx}
    (hwalk : ∀ q, Γ.tree.Has q → q = Γ.focus ∨ q ∈ Γ.past)
    (hL : Γ.tree.LocalEntries) {φ ψ : WFF σ Γ} (hφ : φ.LocalB) (hψ : ψ.LocalB)
    (p : Proof σ Γ [] (φ.imp ψ)) :
    ∃ χ : WFF σ Γ, Nonempty (Proof σ Γ [] (φ.imp χ)) ∧ Nonempty (Proof σ Γ [] (χ.imp ψ)) ∧
      (∀ r, χ.Occ r → φ.Occ r ∧ ψ.Occ r) ∧ χ.LocalB := by
  obtain ⟨d⟩ := Der.nd_iff.mp ⟨p⟩
  obtain ⟨d'⟩ := impElim d
  obtain ⟨χ, ⟨d₁⟩, ⟨d₂⟩, hocc, hl⟩ := craig hW hwalk hL hφ hψ d'
  exact ⟨χ, Der.nd_iff.mpr (impIntro d₁.withCut), Der.nd_iff.mpr (impIntro d₂.withCut), hocc, hl⟩

end Der

end V13
