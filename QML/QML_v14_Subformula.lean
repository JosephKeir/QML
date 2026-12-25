import QML.QML_v14_CraigBase

/-!
# QML v14 — the subformula property (weak systems)

Every hypothesis of a cut-free derivation is a **subformula up to instances** of a formula of its
end sequent (`Hyp.Sub`), or of a seed (`Hyp.Seed`): reflexivity's `t = t`, or an injectivity
law's formula (plan §7.2j).  Seeds have no relation symbol.  The steps of `Hyp.Sub`
(`Hyp.Step`) are the rules' own:
* the components of `∧`, `∨`, `→`, at the same place;
* a quantifier's body at a term (`∀L`, `∃R`) or at the fresh root (`∀R`, `∃L`);
* the bodies of `ν_m`, `goto t` and `◇⁰_y`, at their own places;
* a formula moved along a map of trees: readings on the tree, and `νL`'s instance;
* replacement's atom, its term replaced.

So every relation symbol of a cut-free derivation occurs in its end sequent (`Der.Raw.occ_end`).
The strong laws are axioms (plan §7.2j): the injectivity laws enter as seeds, and so would the
surjectivity laws.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Subformulas up to instances -/

/-- An equation. -/
def WFF.IsEq {Γ : Ctx} : WFF σ Γ → Prop
  | .eq _ _ => True
  | _ => False

/-- ⭐**One step into a formula**, as the rules take it. -/
inductive Hyp.Step : Hyp σ → Hyp σ → Prop
  | andl {Γ : Ctx} (φ ψ : WFF σ Γ) : Hyp.Step ⟨Γ, φ⟩ ⟨Γ, φ.and ψ⟩
  | andr {Γ : Ctx} (φ ψ : WFF σ Γ) : Hyp.Step ⟨Γ, ψ⟩ ⟨Γ, φ.and ψ⟩
  | orl {Γ : Ctx} (φ ψ : WFF σ Γ) : Hyp.Step ⟨Γ, φ⟩ ⟨Γ, φ.or ψ⟩
  | orr {Γ : Ctx} (φ ψ : WFF σ Γ) : Hyp.Step ⟨Γ, ψ⟩ ⟨Γ, φ.or ψ⟩
  | impl {Γ : Ctx} (φ ψ : WFF σ Γ) : Hyp.Step ⟨Γ, φ⟩ ⟨Γ, φ.imp ψ⟩
  | impr {Γ : Ctx} (φ ψ : WFF σ Γ) : Hyp.Step ⟨Γ, ψ⟩ ⟨Γ, φ.imp ψ⟩
  | allInst {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT))
      (t : Term σ Γ.toView T) : Hyp.Step ⟨Γ, φ.inst t⟩ ⟨Γ, .all T hT φ⟩
  | exInst {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT))
      (t : Term σ Γ.toView T) : Hyp.Step ⟨Γ, φ.inst t⟩ ⟨Γ, .ex T hT φ⟩
  | allFresh {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT)) :
      Hyp.Step ⟨Γ.addEntry T hT, φ.instFresh⟩ ⟨Γ, .all T hT φ⟩
  | exFresh {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT)) :
      Hyp.Step ⟨Γ.addEntry T hT, φ.instFresh⟩ ⟨Γ, .ex T hT φ⟩
  | nu {Γ : Ctx} {m : Pos} {hm : Γ.tree.Has m} (φ : WFF σ (Γ.nu m hm)) :
      Hyp.Step ⟨Γ.nu m hm, φ⟩ ⟨Γ, .nu m hm φ⟩
  | goto {Γ : Ctx} {t : Pos} {ha : Γ.tree.Arrow Γ.focus t} (φ : WFF σ (Γ.goto t ha)) :
      Hyp.Step ⟨Γ.goto t ha, φ⟩ ⟨Γ, .goto t ha φ⟩
  | opn {Γ : Ctx} {y : Addr} {hy : ∃ X, Γ.tree.Wit y X} (φ : WFF σ (Γ.openW y hy)) :
      Hyp.Step ⟨Γ.openW y hy, φ⟩ ⟨Γ, .opn y hy φ⟩
  | move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν) (φ : WFF σ Γ) :
      Hyp.Step ⟨Γ', φ.move N⟩ ⟨Γ, φ⟩
  | repl {Γ : Ctx} {φ : WFF σ (Γ.bind .base Tree.WfTy.base)} (hφ : φ.IsAtom)
      (s t : Term σ Γ.toView .base) : Hyp.Step ⟨Γ, φ.inst t⟩ ⟨Γ, φ.inst s⟩

/-- ⭐**A subformula up to instances**: finitely many steps. -/
inductive Hyp.Sub : Hyp σ → Hyp σ → Prop
  | refl (x : Hyp σ) : Hyp.Sub x x
  | step {y z x : Hyp σ} : Hyp.Step y z → Hyp.Sub z x → Hyp.Sub y x

theorem Hyp.Sub.trans {x y z : Hyp σ} (h₁ : Hyp.Sub x y) (h₂ : Hyp.Sub y z) : Hyp.Sub x z := by
  induction h₁ with
  | refl => exact h₂
  | step s _ ih => exact .step s (ih h₂)

theorem Hyp.Step.sub {x y : Hyp σ} (h : Hyp.Step x y) : Hyp.Sub x y := .step h (.refl _)

/-- A reading is a subformula of what it reads. -/
theorem Hyp.Reads.sub {C : Ctx} {x y : Hyp σ} (r : Hyp.Reads C x y) : Hyp.Sub y x := by
  obtain ⟨hx, rfl⟩ := r
  exact (Hyp.Step.move (Ctx.inc_on hx).moves x.2).sub

/-- A step keeps relation symbols. -/
theorem Hyp.Step.occ {x y : Hyp σ} (h : Hyp.Step x y) (r : σ.RelSyms) (ho : x.2.Occ r) :
    y.2.Occ r := by
  cases h with
  | andl => exact Or.inl ho
  | andr => exact Or.inr ho
  | orl => exact Or.inl ho
  | orr => exact Or.inr ho
  | impl => exact Or.inl ho
  | impr => exact Or.inr ho
  | allInst φ t => exact (WFF.occ_inst r φ t).mp ho
  | exInst φ t => exact (WFF.occ_inst r φ t).mp ho
  | allFresh φ => exact (WFF.occ_instFresh r φ).mp ho
  | exFresh φ => exact (WFF.occ_instFresh r φ).mp ho
  | nu => exact ho
  | goto => exact ho
  | opn => exact ho
  | move N φ => exact (WFF.occ_move r N φ).mp ho
  | repl hφ s t => exact (WFF.occ_inst r _ s).mpr ((WFF.occ_inst r _ t).mp ho)

/-- ⭐**Subformulas have the relation symbols of their formula.** -/
theorem Hyp.Sub.occ {x y : Hyp σ} (h : Hyp.Sub x y) (r : σ.RelSyms) (ho : x.2.Occ r) :
    y.2.Occ r := by
  induction h with
  | refl => exact ho
  | step s _ ih => exact ih (s.occ r ho)

/-- An equation has no relation symbol. -/
theorem WFF.not_occ_of_isEq {Γ : Ctx} {φ : WFF σ Γ} (h : φ.IsEq) (r : σ.RelSyms) :
    ¬ φ.Occ r := by
  cases φ <;> first | exact id | exact h.elim

/-! ## The hypotheses of a derivation -/

/-- ⭐**A hypothesis of a derivation**: in a sequent of it. -/
def Der.Raw.Mem {k : Bool} (z : Hyp σ) : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der.Raw σ k C Δ Θ → Prop
  | _, Δ, Θ, .ax _ _ _ _ => z ∈ Δ ∨ z ∈ Θ
  | _, Δ, Θ, .botL _ => z ∈ Δ ∨ z ∈ Θ
  | _, Δ, Θ, .topR _ => z ∈ Δ ∨ z ∈ Θ
  | _, Δ, Θ, .andL _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .andR _ d₁ d₂ => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d₁ ∨ Der.Raw.Mem z d₂
  | _, Δ, Θ, .orL _ d₁ d₂ => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d₁ ∨ Der.Raw.Mem z d₂
  | _, Δ, Θ, .orR _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .impL _ d₁ d₂ => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d₁ ∨ Der.Raw.Mem z d₂
  | _, Δ, Θ, .impR _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .allL _ _ _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .allR _ _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .exL _ _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .exR _ _ _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .refl _ _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .repl _ _ _ _ _ _ _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .nuR _ _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .nuL _ _ _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .gotoL _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .gotoR _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .opnL _ _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .opnR _ _ _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .serial _ _ d => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d
  | _, Δ, Θ, .law _ _ d₁ d₂ => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d₁ ∨ Der.Raw.Mem z d₂
  | _, Δ, Θ, .cut _ _ d₁ d₂ => z ∈ Δ ∨ z ∈ Θ ∨ Der.Raw.Mem z d₁ ∨ Der.Raw.Mem z d₂

/-! ## The property -/

/-- ⭐**A seed**: a formula a rule brings in from nowhere, reflexivity's equation or an
    injectivity law's premise or conclusion (plan §7.2j).  It has no relation symbol. -/
def Hyp.Seed (e : Hyp σ) : Prop :=
  e.2.IsEq ∨ (∃ post, LawInst e.1 e.2 post) ∨ ∃ pre, LawInst e.1 pre e.2

theorem Hyp.Seed.not_occ {e : Hyp σ} (h : e.Seed) (r : σ.RelSyms) : ¬ e.2.Occ r := by
  rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
  · exact WFF.not_occ_of_isEq h r
  · exact (h.not_occ r).1
  · exact (h.not_occ r).2

/-- `z` is a subformula up to instances of the sequent, or of a seed. -/
def SubOf (Δ Θ : List (Hyp σ)) (z : Hyp σ) : Prop :=
  (∃ x ∈ Δ ++ Θ, Hyp.Sub z x) ∨ ∃ e : Hyp σ, e.Seed ∧ Hyp.Sub z e

namespace SubOf

variable {Δ Θ : List (Hyp σ)}

theorem memL {z : Hyp σ} (h : z ∈ Δ) : SubOf Δ Θ z :=
  .inl ⟨z, List.mem_append_left _ h, .refl z⟩

theorem memR {z : Hyp σ} (h : z ∈ Θ) : SubOf Δ Θ z :=
  .inl ⟨z, List.mem_append_right _ h, .refl z⟩

theorem sub {y z : Hyp σ} (h : Hyp.Sub z y) (hy : SubOf Δ Θ y) : SubOf Δ Θ z := by
  rcases hy with ⟨x, hx, hs⟩ | ⟨e, he, hs⟩
  · exact .inl ⟨x, hx, h.trans hs⟩
  · exact .inr ⟨e, he, h.trans hs⟩

theorem mem {z : Hyp σ} (h : z ∈ Δ ∨ z ∈ Θ) : SubOf Δ Θ z := h.elim memL memR

/-- ⭐**A premise's hypotheses, each a subformula of the conclusion's, pass theirs on.** -/
theorem lift {A B : List (Hyp σ)} (hA : ∀ a ∈ A, SubOf Δ Θ a) (hB : ∀ b ∈ B, SubOf Δ Θ b)
    {z : Hyp σ} (h : SubOf (A ++ Δ) (B ++ Θ) z) : SubOf Δ Θ z := by
  rcases h with ⟨x, hx, hs⟩ | he
  · simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx | hx
    · exact sub hs (hA x hx)
    · exact sub hs (memL hx)
    · exact sub hs (hB x hx)
    · exact sub hs (memR hx)
  · exact .inr he

end SubOf

/-- The subformula property, for raw derivations. -/
theorem Der.Raw.subformula : ∀ {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ false C Δ Θ)
    {z : Hyp σ},
    d.Mem z → SubOf Δ Θ z
  | _, _, _, .ax _ _ _ _, _, h => SubOf.mem h
  | _, _, _, .botL _, _, h => SubOf.mem h
  | _, _, _, .topR _, _, h => SubOf.mem h
  | _, _, _, .andL (φ := φ) (ψ := ψ) hp d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · refine SubOf.lift (A := [_, _]) (B := []) ?_ (by simp) (Der.Raw.subformula d h)
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro a (rfl | rfl)
        · exact SubOf.sub (Hyp.Step.andl φ ψ).sub (SubOf.memL hp)
        · exact SubOf.sub (Hyp.Step.andr φ ψ).sub (SubOf.memL hp)
  | _, _, _, .andR (φ := φ) (ψ := ψ) hp d₁ d₂, _, h => by
      rcases h with h | h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := []) (B := [_]) (by simp)
          (by simpa using SubOf.sub (Hyp.Step.andl φ ψ).sub (SubOf.memR hp))
          (Der.Raw.subformula d₁ h)
      · exact SubOf.lift (A := []) (B := [_]) (by simp)
          (by simpa using SubOf.sub (Hyp.Step.andr φ ψ).sub (SubOf.memR hp))
          (Der.Raw.subformula d₂ h)
  | _, _, _, .orL (φ := φ) (ψ := ψ) hp d₁ d₂, _, h => by
      rcases h with h | h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := [_]) (B := [])
          (by simpa using SubOf.sub (Hyp.Step.orl φ ψ).sub (SubOf.memL hp)) (by simp)
          (Der.Raw.subformula d₁ h)
      · exact SubOf.lift (A := [_]) (B := [])
          (by simpa using SubOf.sub (Hyp.Step.orr φ ψ).sub (SubOf.memL hp)) (by simp)
          (Der.Raw.subformula d₂ h)
  | _, _, _, .orR (φ := φ) (ψ := ψ) hp d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · refine SubOf.lift (A := []) (B := [_, _]) (by simp) ?_ (Der.Raw.subformula d h)
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro a (rfl | rfl)
        · exact SubOf.sub (Hyp.Step.orl φ ψ).sub (SubOf.memR hp)
        · exact SubOf.sub (Hyp.Step.orr φ ψ).sub (SubOf.memR hp)
  | _, _, _, .impL (φ := φ) (ψ := ψ) hp d₁ d₂, _, h => by
      rcases h with h | h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := []) (B := [_]) (by simp)
          (by simpa using SubOf.sub (Hyp.Step.impl φ ψ).sub (SubOf.memL hp))
          (Der.Raw.subformula d₁ h)
      · exact SubOf.lift (A := [_]) (B := [])
          (by simpa using SubOf.sub (Hyp.Step.impr φ ψ).sub (SubOf.memL hp)) (by simp)
          (Der.Raw.subformula d₂ h)
  | _, _, _, .impR (φ := φ) (ψ := ψ) hp d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := [_]) (B := [_])
          (by simpa using SubOf.sub (Hyp.Step.impl φ ψ).sub (SubOf.memR hp))
          (by simpa using SubOf.sub (Hyp.Step.impr φ ψ).sub (SubOf.memR hp))
          (Der.Raw.subformula d h)
  | _, _, _, .allL (φ := φ) hp r t d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := [_]) (B := [])
          (by simpa using SubOf.sub ((Hyp.Step.allInst φ t).sub.trans r.sub) (SubOf.memL hp))
          (by simp) (Der.Raw.subformula d h)
  | _, _, _, .allR (φ := φ) hp r d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := []) (B := [_]) (by simp)
          (by simpa using SubOf.sub ((Hyp.Step.allFresh φ).sub.trans r.sub) (SubOf.memR hp))
          (Der.Raw.subformula d h)
  | _, _, _, .exL (φ := φ) hp r d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := [_]) (B := [])
          (by simpa using SubOf.sub ((Hyp.Step.exFresh φ).sub.trans r.sub) (SubOf.memL hp))
          (by simp) (Der.Raw.subformula d h)
  | _, _, _, .exR (φ := φ) hp r t d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := []) (B := [_]) (by simp)
          (by simpa using SubOf.sub ((Hyp.Step.exInst φ t).sub.trans r.sub) (SubOf.memR hp))
          (Der.Raw.subformula d h)
  | C, _, _, .refl (Γ := Γ) hx t d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := [_]) (B := [])
          (fun a ha => by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
            subst ha
            exact .inr ⟨⟨Γ.on C hx, WFF.eq t t⟩, .inl trivial, .refl _⟩)
          (by simp) (Der.Raw.subformula d h)
  | _, _, _, .repl hφ s t _ ha _ ra d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := [_]) (B := [])
          (by simpa using SubOf.sub ((Hyp.Step.repl hφ s t).sub.trans ra.sub) (SubOf.memL ha))
          (by simp) (Der.Raw.subformula d h)
  | _, _, _, .nuR (φ := φ) hp r d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := []) (B := [_]) (by simp)
          (by simpa using SubOf.sub ((Hyp.Step.nu φ).sub.trans r.sub) (SubOf.memR hp))
          (Der.Raw.subformula d h)
  | _, _, _, .nuL (φ := φ) hp r ha d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := [_]) (B := [])
          (by simpa using SubOf.sub ((Hyp.Step.move _ φ).sub.trans
            ((Hyp.Step.nu φ).sub.trans r.sub)) (SubOf.memL hp))
          (by simp) (Der.Raw.subformula d h)
  | _, _, _, .gotoL (φ := φ) hp d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := [_]) (B := [])
          (by simpa using SubOf.sub (Hyp.Step.goto φ).sub (SubOf.memL hp))
          (by simp) (Der.Raw.subformula d h)
  | _, _, _, .gotoR (φ := φ) hp d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := []) (B := [_]) (by simp)
          (by simpa using SubOf.sub (Hyp.Step.goto φ).sub (SubOf.memR hp))
          (Der.Raw.subformula d h)
  | _, _, _, .opnL (φ := φ) hp r d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := [_]) (B := [])
          (by simpa using SubOf.sub ((Hyp.Step.opn φ).sub.trans r.sub) (SubOf.memL hp))
          (by simp) (Der.Raw.subformula d h)
  | _, _, _, .opnR (φ := φ) hp r _ d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact SubOf.lift (A := []) (B := [_]) (by simp)
          (by simpa using SubOf.sub ((Hyp.Step.opn φ).sub.trans r.sub) (SubOf.memR hp))
          (Der.Raw.subformula d h)
  | _, _, _, .serial _ _ d, _, h => by
      rcases h with h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · exact Der.Raw.subformula d h
  | C, _, _, @Der.Raw.law _ _ _ _ Γ _ _ hx pre post hL d₁ d₂, _, h => by
      rcases h with h | h | h | h
      · exact SubOf.memL h
      · exact SubOf.memR h
      · refine SubOf.lift (A := []) (B := [_]) (by simp) ?_ (Der.Raw.subformula d₁ h)
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro a rfl
        exact .inr ⟨⟨Γ.on C hx, pre⟩, .inr (.inl ⟨post, hL⟩), .refl _⟩
      · refine SubOf.lift (A := [_]) (B := []) ?_ (by simp) (Der.Raw.subformula d₂ h)
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro a rfl
        exact .inr ⟨⟨Γ.on C hx, post⟩, .inr (.inr ⟨pre, hL⟩), .refl _⟩
  | _, _, _, .cut hk _ _ _, _, _ => absurd hk Bool.false_ne_true

/-- ⭐**Analytic in relation symbols**: every relation symbol of a cut-free derivation occurs in
    its end sequent. -/
theorem Der.Raw.occ_end {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ false C Δ Θ) {z : Hyp σ}
    (hz : d.Mem z) {r : σ.RelSyms} (ho : z.2.Occ r) : Hyps.Occ r (Δ ++ Θ) := by
  rcases d.subformula hz with ⟨x, hx, hs⟩ | ⟨e, he, hs⟩
  · exact ⟨x, hx, hs.occ r ho⟩
  · exact (he.not_occ r (hs.occ r ho)).elim

/-- ⭐⭐**The subformula property**: every hypothesis of a cut-free derivation is a subformula up
    to instances of a formula of its end sequent, or of a seed. -/
theorem Der.subformula {C : Ctx} {Δ Θ : List (HypAt σ C)} (d : Der σ false C Δ Θ) {z : Hyp σ}
    (hz : d.Mem z) : SubOf (Δ.map HypOn.toHyp) (Θ.map HypOn.toHyp) z :=
  Der.Raw.subformula d hz

/-- ⭐⭐**The subformula property for natural deduction**: a provable formula has a cut-free
    sequent derivation whose hypotheses are all subformulas of it up to instances, or of seeds. -/
theorem Proof.subformula {Γ : Ctx} {φ : WFF σ Γ} (p : Nonempty (Proof σ Γ [] φ)) :
    ∃ d : Der σ false Γ [] [.here φ], ∀ z, d.Mem z →
      Hyp.Sub z ⟨Γ, φ⟩ ∨ ∃ e : Hyp σ, e.Seed ∧ Hyp.Sub z e := by
  obtain ⟨d⟩ : Nonempty (Der.Raw σ true Γ [] [⟨Γ, φ⟩]) := Der.nd_iff.mp p
  obtain ⟨d'⟩ := Der.Raw.cutElim d (fun _ h => by cases h)
    (fun _ h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      subst h
      exact Ctx.In.refl Γ)
  refine ⟨d', fun z hz => ?_⟩
  rcases d'.subformula hz with ⟨x, hx, hs⟩ | he
  · simp only [List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    subst hx
    exact .inl hs
  · exact .inr he

end V14
