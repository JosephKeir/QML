import QML.QML_v14_Derived
import QML.QML_v14_EtaFresh

/-!
# QML v14 — tree sequents

As V13's `QML_v13_Seq`, without the walk.  A **tree sequent** `C ⊢ Δ ⇒ Θ` is a context `C`, whose
tree is the sequent's tree, and two lists of hypotheses, formulas at places of that tree, as in
natural deduction (`Hyp`).  It holds when every environment fitting the tree fails some formula of
`Δ` or satisfies some formula of `Θ`, each in its own context.

A hypothesis is **read on the tree** (`Hyp.on`): its formula weakened to its focus in the
sequent's tree.  With no route, a reading is a place and a formula there, so two hypotheses that
read alike are simply those with equal readings (`Hyp.Same`; V13's `Hyp.Equiv`, a closure of route
extensions, is not needed).

The rules are G3-style (principal formulas stay).
* The connectives and `goto` act on a hypothesis as it stands: neither changes the tree.
  `goto`'s rules are invertible, on both sides.
* `∀`/`∃`, `ν` and `◇⁰` act on a hypothesis as it reads on the tree (`Hyp.Reads`), so that what
  they add is new for the whole tree: `∀R`/`∃L` add a new root at the focus (the slot renamed to
  it, `WFF.instFresh`, as in natural deduction; identity instantiates `∀L`/`∃R` at its
  η-expansion, the same formula by `WFF.instEta_eq_instFresh`), `◇⁰L`/`◇⁰R` open the
  content, and `νR` grows a new branch of `m`, the focus kept.
* ⭐`νL` sends that branch to any `l` one move from `m` in the tree (`Ctx.nuE`): the moves close the
  edges under T, B, 4 and 5, so this one rule will serve every axiom.
* `◇⁰R` needs the content opened in the tree already; its premise, like `◇⁰L`'s, is at the tree
  with it opened (again), as natural deduction's `opn_intro`.
* Identity and replacement compare hypotheses by their readings; reflexivity and cut put theirs at
  places of the tree.

K only: no D, no strong laws yet (port step 5).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- A hypothesis, negated. -/
abbrev Hyp.neg (x : Hyp σ) : Hyp σ := ⟨x.1, x.2.neg⟩

/-- An atomic formula: a relation or a base-type equation. -/
def WFF.IsAtom {Γ : Ctx} : WFF σ Γ → Prop
  | .atom _ => True
  | .eq _ _ => True
  | _ => False

/-- Being an atom is decided by the formula's head. -/
instance WFF.decIsAtom {Γ : Ctx} : (φ : WFF σ Γ) → Decidable φ.IsAtom
  | .atom _ => isTrue trivial
  | .eq _ _ => isTrue trivial
  | .top | .bot | .and _ _ | .or _ _ | .imp _ _ | .all _ _ _ | .ex _ _ _ | .nu _ _ _
  | .goto _ _ _ | .opn _ _ _ => isFalse fun h => h

/-- ⭐**A hypothesis read on the tree**: its formula, weakened to its focus in the tree of `C`. -/
abbrev Hyp.on (x : Hyp σ) (C : Ctx) (hx : x.1.In C) : Hyp σ :=
  ⟨x.1.on C hx, x.2.wk (Ctx.inc_on hx)⟩

/-- ⭐**`x` reads as `y` on the tree of `C`.** -/
structure Hyp.Reads (C : Ctx) (x y : Hyp σ) : Prop where
  hx : x.1.In C
  eq : x.on C hx = y

/-- A reading is at the place of what it reads. -/
theorem Hyp.Reads.focus {C Γ : Ctx} {x : Hyp σ} {φ : WFF σ Γ} (r : Hyp.Reads C x ⟨Γ, φ⟩) :
    Γ.focus = x.1.focus := (congrArg (fun z : Hyp σ => z.1.focus) r.eq).symm

/-- ⭐⭐**Two hypotheses read the same on the tree.**  A formula looks only at its own place, so
    hypotheses that read the same hold together. -/
structure Hyp.Same (C : Ctx) (x y : Hyp σ) : Prop where
  hx : x.1.In C
  hy : y.1.In C
  eq : x.on C hx = y.on C hy

/-- ⭐**Derivations of tree sequents, raw**: the rules, over formulas each at its own context; with
    `k = false` cut-free, with `k = true` with cut.  Derivations are `Der` (below): raw ones whose
    formulas lie at places of the sequent's tree.  Every formula a rule adds lies within its
    premise's tree, so then every subderivation's do too. -/
inductive Der.Raw (σ : Signature) (k : Bool) : Ctx → List (Hyp σ) → List (Hyp σ) → Type where
  /-- ⭐**Identity, on atoms**: atoms on both sides that read the same on the tree.  Identity for
      every formula is derived. -/
  | ax {C : Ctx} {Δ Θ : List (Hyp σ)} {x y : Hyp σ} (hat : x.2.IsAtom) (hl : x ∈ Δ) (hr : y ∈ Θ)
      (h : Hyp.Same C x y) : Der.Raw σ k C Δ Θ
  | botL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} (hl : ⟨Γ, (.bot : WFF σ Γ)⟩ ∈ Δ) : Der.Raw σ k C Δ Θ
  | topR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} (hr : ⟨Γ, (.top : WFF σ Γ)⟩ ∈ Θ) : Der.Raw σ k C Δ Θ
  | andL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.and ψ⟩ ∈ Δ) :
      Der.Raw σ k C (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Δ) Θ → Der.Raw σ k C Δ Θ
  | andR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.and ψ⟩ ∈ Θ) :
      Der.Raw σ k C Δ (⟨Γ, φ⟩ :: Θ) → Der.Raw σ k C Δ (⟨Γ, ψ⟩ :: Θ) → Der.Raw σ k C Δ Θ
  | orL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.or ψ⟩ ∈ Δ) :
      Der.Raw σ k C (⟨Γ, φ⟩ :: Δ) Θ → Der.Raw σ k C (⟨Γ, ψ⟩ :: Δ) Θ → Der.Raw σ k C Δ Θ
  | orR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.or ψ⟩ ∈ Θ) :
      Der.Raw σ k C Δ (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Θ) → Der.Raw σ k C Δ Θ
  | impL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.imp ψ⟩ ∈ Δ) :
      Der.Raw σ k C Δ (⟨Γ, φ⟩ :: Θ) → Der.Raw σ k C (⟨Γ, ψ⟩ :: Δ) Θ → Der.Raw σ k C Δ Θ
  | impR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.imp ψ⟩ ∈ Θ) :
      Der.Raw σ k C (⟨Γ, φ⟩ :: Δ) (⟨Γ, ψ⟩ :: Θ) → Der.Raw σ k C Δ Θ
  /-- `∀L`, at a term of the slot's type at the focus. -/
  | allL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} (h : x ∈ Δ) (r : Hyp.Reads C x ⟨Γ, .all T hT φ⟩)
      (t : Term σ Γ.toView T) : Der.Raw σ k C (⟨Γ, φ.inst t⟩ :: Δ) Θ → Der.Raw σ k C Δ Θ
  /-- `∀R`: a new root at the focus, new for the whole tree. -/
  | allR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} (h : x ∈ Θ) (r : Hyp.Reads C x ⟨Γ, .all T hT φ⟩) :
      Der.Raw σ k (Γ.addEntry T hT) Δ (⟨_, φ.instFresh⟩ :: Θ) → Der.Raw σ k C Δ Θ
  /-- `∃L`: a new root at the focus, new for the whole tree. -/
  | exL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} (h : x ∈ Δ) (r : Hyp.Reads C x ⟨Γ, .ex T hT φ⟩) :
      Der.Raw σ k (Γ.addEntry T hT) (⟨_, φ.instFresh⟩ :: Δ) Θ → Der.Raw σ k C Δ Θ
  /-- `∃R`, at a term of the slot's type at the focus. -/
  | exR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} (h : x ∈ Θ) (r : Hyp.Reads C x ⟨Γ, .ex T hT φ⟩)
      (t : Term σ Γ.toView T) : Der.Raw σ k C Δ (⟨Γ, φ.inst t⟩ :: Θ) → Der.Raw σ k C Δ Θ
  /-- Reflexivity, on the left, at a place of the tree. -/
  | refl {C Γ : Ctx} {Δ Θ : List (Hyp σ)} (hx : Γ.In C) (t : Term σ (Γ.on C hx).toView .base) :
      Der.Raw σ k C (⟨Γ.on C hx, .eq t t⟩ :: Δ) Θ → Der.Raw σ k C Δ Θ
  /-- ⭐**Replacement in atoms**: from hypotheses that read as `s = t` and as `φ(s)` at a place of
      the tree, `φ(t)` there. -/
  | repl {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ : WFF σ (Γ.bind .base Tree.WfTy.base)}
      (hφ : φ.IsAtom) (s t : Term σ Γ.toView .base) {e a : Hyp σ} (he : e ∈ Δ) (ha : a ∈ Δ)
      (re : Hyp.Reads C e ⟨Γ, .eq s t⟩) (ra : Hyp.Reads C a ⟨Γ, φ.inst s⟩) :
      Der.Raw σ k C (⟨Γ, φ.inst t⟩ :: Δ) Θ → Der.Raw σ k C Δ Θ
  /-- ⭐**`νR`**: a new branch of `m`, new for the whole tree; the focus stays. -/
  | nuR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {m : Pos} {hm : Γ.tree.Has m}
      {φ : WFF σ (Γ.nu m hm)} (h : x ∈ Θ) (r : Hyp.Reads C x ⟨Γ, .nu m hm φ⟩) :
      Der.Raw σ k (Γ.nu m hm) Δ (⟨_, φ⟩ :: Θ) → Der.Raw σ k C Δ Θ
  /-- ⭐**`νL`, along any move of the tree**: the new branch sent to `l`, one move from `m`. -/
  | nuL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {m : Pos} {hm : Γ.tree.Has m}
      {φ : WFF σ (Γ.nu m hm)} (h : x ∈ Δ) (r : Hyp.Reads C x ⟨Γ, .nu m hm φ⟩) {l : Pos}
      (ha : Γ.tree.Arrow m l) : Der.Raw σ k C (⟨Γ, φ.move (Γ.nuE m hm ha)⟩ :: Δ) Θ → Der.Raw σ k C Δ
          Θ
  | gotoL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {t : Pos} {ha : Γ.tree.Arrow Γ.focus t}
      {φ : WFF σ (Γ.goto t ha)} (h : ⟨Γ, .goto t ha φ⟩ ∈ Δ) :
      Der.Raw σ k C (⟨Γ.goto t ha, φ⟩ :: Δ) Θ → Der.Raw σ k C Δ Θ
  | gotoR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {t : Pos} {ha : Γ.tree.Arrow Γ.focus t}
      {φ : WFF σ (Γ.goto t ha)} (h : ⟨Γ, .goto t ha φ⟩ ∈ Θ) :
      Der.Raw σ k C Δ (⟨Γ.goto t ha, φ⟩ :: Θ) → Der.Raw σ k C Δ Θ
  /-- `◇⁰L`: the content opened in the tree. -/
  | opnL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {y : Addr} {hy : ∃ X, Γ.tree.Wit y X}
      {φ : WFF σ (Γ.openW y hy)} (h : x ∈ Δ) (r : Hyp.Reads C x ⟨Γ, .opn y hy φ⟩) :
      Der.Raw σ k (Γ.openW y hy) (⟨_, φ⟩ :: Δ) Θ → Der.Raw σ k C Δ Θ
  /-- `◇⁰R`: the content opened in the tree already. -/
  | opnR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {y : Addr} {hy : ∃ X, Γ.tree.Wit y X}
      {φ : WFF σ (Γ.openW y hy)} (h : x ∈ Θ) (r : Hyp.Reads C x ⟨Γ, .opn y hy φ⟩)
      (ho : Γ.tree.Opened y) : Der.Raw σ k (Γ.openW y hy) Δ (⟨_, φ⟩ :: Θ) → Der.Raw σ k C Δ Θ
  /-- ⭐**D: a new branch anywhere** (V13's `serial`), the focus staying. -/
  | serial {C : Ctx} {Δ Θ : List (Hyp σ)} (hD : ModalSys.D = true) {p : Pos}
      (hp : C.tree.Has p) : Der.Raw σ k (C.nu p hp) Δ Θ → Der.Raw σ k C Δ Θ
  /-- ⭐**The strong laws** (plan §7.2j, step 5c), at a place of the tree: the law's premise on
      the right, or its conclusion on the left.  Never principal; its formulas have no relation
      symbol. -/
  | law {C Γ : Ctx} {Δ Θ : List (Hyp σ)} (hx : Γ.In C) {pre post : WFF σ (Γ.on C hx)}
      (hL : LawInst _ pre post) :
      Der.Raw σ k C Δ (⟨_, pre⟩ :: Θ) → Der.Raw σ k C (⟨_, post⟩ :: Δ) Θ → Der.Raw σ k C Δ Θ
  /-- ⭐**Cut**, in the calculus with cut only, at a place of the tree. -/
  | cut {C Γ : Ctx} {Δ Θ : List (Hyp σ)} (hk : k = true) (hx : Γ.In C) {φ : WFF σ (Γ.on C hx)} :
      Der.Raw σ k C Δ (⟨Γ.on C hx, φ⟩ :: Θ) → Der.Raw σ k C (⟨Γ.on C hx, φ⟩ :: Δ) Θ → Der.Raw σ k C
          Δ Θ

/-- ⭐⭐**Derivations of tree sequents**: both sides formulas at places of the sequent's tree. -/
abbrev Der (σ : Signature) (k : Bool) (C : Ctx) (Δ Θ : List (HypAt σ C)) : Type :=
  Der.Raw σ k C (Δ.map HypAt.toHyp) (Θ.map HypAt.toHyp)

/-- ⭐**A cut-free derivation is a derivation with cut.** -/
def Der.Raw.withCut : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der.Raw σ false C Δ Θ → Der.Raw σ true C Δ
    Θ
  | _, _, _, .ax hat hl hr h => .ax hat hl hr h
  | _, _, _, .botL hl => .botL hl
  | _, _, _, .topR hr => .topR hr
  | _, _, _, .andL h d => .andL h d.withCut
  | _, _, _, .andR h d₁ d₂ => .andR h d₁.withCut d₂.withCut
  | _, _, _, .orL h d₁ d₂ => .orL h d₁.withCut d₂.withCut
  | _, _, _, .orR h d => .orR h d.withCut
  | _, _, _, .impL h d₁ d₂ => .impL h d₁.withCut d₂.withCut
  | _, _, _, .impR h d => .impR h d.withCut
  | _, _, _, .allL h r t d => .allL h r t d.withCut
  | _, _, _, .allR h r d => .allR h r d.withCut
  | _, _, _, .exL h r d => .exL h r d.withCut
  | _, _, _, .exR h r t d => .exR h r t d.withCut
  | _, _, _, .refl hx t d => .refl hx t d.withCut
  | _, _, _, .repl hφ s t he ha re ra d => .repl hφ s t he ha re ra d.withCut
  | _, _, _, .nuR h r d => .nuR h r d.withCut
  | _, _, _, .nuL h r ha d => .nuL h r ha d.withCut
  | _, _, _, .gotoL h d => .gotoL h d.withCut
  | _, _, _, .gotoR h d => .gotoR h d.withCut
  | _, _, _, .opnL h r d => .opnL h r d.withCut
  | _, _, _, .opnR h r ho d => .opnR h r ho d.withCut
  | _, _, _, .serial hD hp d => .serial hD hp d.withCut
  | _, _, _, .law hx hL d₁ d₂ => .law hx hL d₁.withCut d₂.withCut
  | _, _, _, .cut hk _ _ _ => absurd hk (by decide)

/-- ⭐**The height of a derivation**: the longest branch of rules above an axiom. -/
def Der.Raw.height {k : Bool} : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der.Raw σ k C Δ Θ → ℕ
  | _, _, _, .ax _ _ _ _ => 0
  | _, _, _, .botL _ => 0
  | _, _, _, .topR _ => 0
  | _, _, _, .andL _ d => d.height + 1
  | _, _, _, .andR _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, _, .orL _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, _, .orR _ d => d.height + 1
  | _, _, _, .impL _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, _, .impR _ d => d.height + 1
  | _, _, _, .allL _ _ _ d => d.height + 1
  | _, _, _, .allR _ _ d => d.height + 1
  | _, _, _, .exL _ _ d => d.height + 1
  | _, _, _, .exR _ _ _ d => d.height + 1
  | _, _, _, .refl _ _ d => d.height + 1
  | _, _, _, .repl _ _ _ _ _ _ _ d => d.height + 1
  | _, _, _, .nuR _ _ d => d.height + 1
  | _, _, _, .nuL _ _ _ d => d.height + 1
  | _, _, _, .gotoL _ d => d.height + 1
  | _, _, _, .gotoR _ d => d.height + 1
  | _, _, _, .opnL _ _ d => d.height + 1
  | _, _, _, .opnR _ _ _ d => d.height + 1
  | _, _, _, .serial _ _ d => d.height + 1
  | _, _, _, .law _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, _, .cut _ _ d₁ d₂ => max d₁.height d₂.height + 1

/-! ## Readings -/

namespace Ctx

theorem on_in (Γ C : Ctx) (hx : Γ.In C) : (Γ.on C hx).In C := ⟨Tree.Le.refl _, rfl⟩

/-- Reading a place of the tree on the tree again changes nothing. -/
theorem on_on (Γ C : Ctx) (hx : Γ.In C) (hx' : (Γ.on C hx).In C) :
    (Γ.on C hx).on C hx' = Γ.on C hx := rfl

/-- A context on the tree of `C` is its own reading there. -/
theorem on_self {Γ C : Ctx} (hx : Γ.In C) (hL : Γ.tree = C.tree) (hb : Γ.bd = C.bd) :
    Γ.on C hx = Γ := by
  obtain ⟨⟨L, b, f, g, h⟩, th⟩ := Γ
  subst hL hb
  rfl

end Ctx

namespace Hyp

variable {C : Ctx}

/-- A hypothesis reads as its reading. -/
theorem reads_on (x : Hyp σ) (hx : x.1.In C) : Hyp.Reads C x (x.on C hx) := ⟨hx, rfl⟩

/-- A reading is on the tree. -/
theorem Reads.in {x y : Hyp σ} (r : Hyp.Reads C x y) : y.1.In C := by
  obtain ⟨hx, rfl⟩ := r
  exact Ctx.on_in _ _ hx

/-- A reading's place has the sequent's tree. -/
theorem Reads.tree {x y : Hyp σ} (r : Hyp.Reads C x y) : y.1.tree = C.tree := by
  obtain ⟨hx, rfl⟩ := r
  rfl

theorem Reads.bd {x y : Hyp σ} (r : Hyp.Reads C x y) : y.1.bd = C.bd := by
  obtain ⟨hx, rfl⟩ := r
  rfl

/-- Readings are unique. -/
theorem Reads.unique {x y z : Hyp σ} (r : Hyp.Reads C x y) (r' : Hyp.Reads C x z) : y = z := by
  obtain ⟨hx, rfl⟩ := r
  obtain ⟨hx', rfl⟩ := r'
  rfl

/-- Two readings of hypotheses that read the same. -/
theorem Same.reads {x y : Hyp σ} (h : Hyp.Same C x y) : Hyp.Reads C y (x.on C h.hx) :=
  ⟨h.hy, h.eq.symm⟩

theorem Same.of_reads {x y z : Hyp σ} (r : Hyp.Reads C x z) (r' : Hyp.Reads C y z) :
    Hyp.Same C x y := ⟨r.hx, r'.hx, r.eq.trans r'.eq.symm⟩

theorem Same.refl {x : Hyp σ} (hx : x.1.In C) : Hyp.Same C x x := ⟨hx, hx, rfl⟩

theorem Same.symm {x y : Hyp σ} (h : Hyp.Same C x y) : Hyp.Same C y x := ⟨h.hy, h.hx, h.eq.symm⟩

theorem Same.trans {x y z : Hyp σ} (h : Hyp.Same C x y) (h' : Hyp.Same C y z) : Hyp.Same C x z :=
  ⟨h.hx, h'.hy, h.eq.trans h'.eq⟩

end Hyp

end V14
