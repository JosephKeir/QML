import QML.QML_v14_ConsModal

/-!
# QML v14 — conservativity between systems

`docs/v14-plan.md` §8 item 4.  Systems are compared on the propositional modal fragment
(`QML_v14_ConsModal`: `PForm`, translated by `PForm.tr`), where `PForm.proves_iff` reads a
system's theorems off Kripke frames with its weak axioms' conditions.  Statements over two
systems name each by `PForm.ThmIn`.

* ⭐**More weak axioms, more theorems** (`PForm.thmIn_mono`): a system whose weak axioms include
  another's proves every propositional theorem of the other.
* ⭐**The strong laws are conservative** (`PForm.thmIn_weak`): every system proves the same
  propositional formulas as its weak part (`ModalSys.weak`: its weak axioms, no strong law, no
  injectivity); so systems with the same weak axioms have the same propositional theorems
  (`PForm.thmIn_iff`).

The fragment is where this holds: on formulas with quantifiers the strong laws add theorems (the
Barcan formulas, `QML_v14_BarcanSem`), and on the first-order fragment every system is first-order
logic with empty domains (`QML_v14_ConsFO`).

Metatheory: classical (semantic, through completeness).
-/

namespace V14

set_option linter.unusedSectionVars false

/-- ⭐**`S'` has every weak axiom of `S`.** -/
structure ModalSys.WeakLe (S S' : ModalSys) : Prop where
  T : S.T = true → S'.T = true
  D : S.D = true → S'.D = true
  B : S.B = true → S'.B = true
  Four : S.Four = true → S'.Four = true
  Five : S.Five = true → S'.Five = true

theorem ModalSys.WeakLe.refl (S : ModalSys) : S.WeakLe S := ⟨id, id, id, id, id⟩

/-- ⭐**A system's weak part**: its weak axioms, no strong law, no injectivity. -/
def ModalSys.weak (S : ModalSys) : ModalSys where
  T := S.T
  D := S.D
  B := S.B
  Four := S.Four
  Five := S.Five

theorem ModalSys.weakLe_weak (S : ModalSys) : S.WeakLe S.weak := ⟨id, id, id, id, id⟩

theorem ModalSys.weak_weakLe (S : ModalSys) : S.weak.WeakLe S := ⟨id, id, id, id, id⟩

variable {σ : Signature}

/-- A Kripke model for `S'`'s weak axioms is one for `S`'s, when `S'` has every weak axiom of
    `S`. -/
def KModel.weaken {S S' : ModalSys} (h : S.WeakLe S') (K : @KModel S' σ) : @KModel S σ :=
  @KModel.mk S σ K.W K.R (fun hD => K.serial (h.D hD)) (fun hT => K.refl (h.T hT))
    (fun h4 => K.trans (h.Four h4)) (fun hB => K.symm (h.B hB)) (fun h5 => K.eucl (h.Five h5))
    K.val

theorem PForm.holds_weaken {S S' : ModalSys} (h : S.WeakLe S') (K : @KModel S' σ) :
    ∀ (φ : PForm σ) (w : K.W), @PForm.holds S σ (K.weaken h) φ w ↔ @PForm.holds S' σ K φ w
  | .atom _, _ => Iff.rfl
  | .bot, _ => Iff.rfl
  | .imp φ ψ, w => imp_congr (holds_weaken h K φ w) (holds_weaken h K ψ w)
  | .and φ ψ, w => and_congr (holds_weaken h K φ w) (holds_weaken h K ψ w)
  | .or φ ψ, w => or_congr (holds_weaken h K φ w) (holds_weaken h K ψ w)
  | .box φ, _ => forall_congr' fun v => imp_congr Iff.rfl (holds_weaken h K φ v)

/-- ⭐**A propositional theorem of the system `S`**: its translation has a proof at the root. -/
def PForm.ThmIn (S : ModalSys) (φ : PForm σ) : Prop :=
  letI := S; Nonempty (Proof σ Ctx.root [] (φ.tr Ctx.root))

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐⭐**More weak axioms, more theorems**: a system with every weak axiom of `S` proves every
    propositional theorem of `S`. -/
theorem PForm.thmIn_mono {S S' : ModalSys} (h : S.WeakLe S') {φ : PForm σ}
    (hφ : φ.ThmIn S) : φ.ThmIn S' := by
  letI := S'
  refine (PForm.proves_iff φ).mpr fun K w => ?_
  exact (PForm.holds_weaken h K φ w).mp (@PForm.proves_iff S σ _ _ φ |>.mp hφ (K.weaken h) w)

/-- ⭐⭐**Systems with the same weak axioms have the same propositional theorems**, whatever their
    strong laws and injectivity. -/
theorem PForm.thmIn_iff {S S' : ModalSys} (h : S.WeakLe S') (h' : S'.WeakLe S) (φ : PForm σ) :
    φ.ThmIn S ↔ φ.ThmIn S' :=
  ⟨PForm.thmIn_mono h, PForm.thmIn_mono h'⟩

/-- ⭐⭐**The strong laws are conservative** over the weak axioms on the propositional fragment: a
    system proves the propositional formulas its weak part proves, and no others. -/
theorem PForm.thmIn_weak (S : ModalSys) (φ : PForm σ) : φ.ThmIn S.weak ↔ φ.ThmIn S :=
  PForm.thmIn_iff S.weak_weakLe S.weakLe_weak φ

end V14
