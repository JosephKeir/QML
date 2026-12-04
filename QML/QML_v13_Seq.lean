import QML.QML_v13_Derived

/-!
# QML v13 — tree sequents

Spec §5.19.  A **tree sequent** `C ⊢ Δ ⇒ Θ` is a context `C`, whose tree is the sequent's tree,
and two lists of hypotheses: formulas at places of that tree, as in natural deduction (`Hyp`).
It holds when every environment fitting the tree fails some formula of `Δ` or satisfies some
formula of `Θ`, each in its own context.

The rules are G3-style (principal formulas stay).  A rule at a hypothesis `⟨Γ, φ⟩` reads `Γ` on the
sequent's tree (`Γ.on C`), so that what it adds is new for the whole tree:
* `□R` opens a new branch, `∀R`/`∃L` a new root, `◇⁰L` opens a witness, D grows a branch, and the
  strong laws add a new root with their fact (`cover`), each changing `C`;
* ⭐`□L` reads `□φ` along **any move** of the tree: the moves close the edges under T, B, 4 and 5, so
  this one rule serves every axiom;
* `◇⁰R` needs its witness opened in the tree; `⇑L`, `⇑R` read the formula where the last move came
  from.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- A hypothesis, negated. -/
abbrev Hyp.neg (x : Hyp σ) : Hyp σ := ⟨x.1, x.2.neg⟩

/-- ⭐**Derivations of tree sequents**: with `k = false` cut-free, with `k = true` with cut. -/
inductive Der (σ : Signature) (k : Bool) : Ctx → List (Hyp σ) → List (Hyp σ) → Type where
  /-- Identity, at a context and any context that includes it. -/
  | ax {C Γ Γ' : Ctx} {Δ Θ : List (Hyp σ)} {φ : WFF σ Γ} (hl : ⟨Γ, φ⟩ ∈ Δ) (h : Γ.Inc Γ')
      (hr : ⟨Γ', φ.wk h⟩ ∈ Θ) : Der σ k C Δ Θ
  | botL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} (hl : ⟨Γ, (.bot : WFF σ Γ)⟩ ∈ Δ) : Der σ k C Δ Θ
  | topR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} (hr : ⟨Γ, (.top : WFF σ Γ)⟩ ∈ Θ) : Der σ k C Δ Θ
  | andL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.and ψ⟩ ∈ Δ) :
      Der σ k C (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Δ) Θ → Der σ k C Δ Θ
  | andR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.and ψ⟩ ∈ Θ) :
      Der σ k C Δ (⟨Γ, φ⟩ :: Θ) → Der σ k C Δ (⟨Γ, ψ⟩ :: Θ) → Der σ k C Δ Θ
  | orL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.or ψ⟩ ∈ Δ) :
      Der σ k C (⟨Γ, φ⟩ :: Δ) Θ → Der σ k C (⟨Γ, ψ⟩ :: Δ) Θ → Der σ k C Δ Θ
  | orR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.or ψ⟩ ∈ Θ) :
      Der σ k C Δ (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Θ) → Der σ k C Δ Θ
  | impL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.imp ψ⟩ ∈ Δ) :
      Der σ k C Δ (⟨Γ, φ⟩ :: Θ) → Der σ k C (⟨Γ, ψ⟩ :: Δ) Θ → Der σ k C Δ Θ
  | impR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : ⟨Γ, φ.imp ψ⟩ ∈ Θ) :
      Der σ k C (⟨Γ, φ⟩ :: Δ) (⟨Γ, ψ⟩ :: Θ) → Der σ k C Δ Θ
  | allL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {T : VarType} {φ : WFF σ (Γ.bind T)}
      (h : ⟨Γ, .all T φ⟩ ∈ Δ) (t : Term σ Γ.toView T) :
      Der σ k C (⟨Γ, φ.inst t⟩ :: Δ) Θ → Der σ k C Δ Θ
  /-- `∀R`: a new root at the focus, new for the whole tree. -/
  | allR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {T : VarType} {φ : WFF σ (Γ.bind T)}
      (h : ⟨Γ, .all T φ⟩ ∈ Θ) (hx : Γ.In C) :
      Der σ k ((Γ.on C hx).addEntry (.decl T)) Δ
        (⟨_, (φ.move ((Ctx.inc_on hx).moves.bind T)).instFresh⟩ :: Θ) → Der σ k C Δ Θ
  | exL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {T : VarType} {φ : WFF σ (Γ.bind T)}
      (h : ⟨Γ, .ex T φ⟩ ∈ Δ) (hx : Γ.In C) :
      Der σ k ((Γ.on C hx).addEntry (.decl T))
        (⟨_, (φ.move ((Ctx.inc_on hx).moves.bind T)).instFresh⟩ :: Δ) Θ → Der σ k C Δ Θ
  | exR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {T : VarType} {φ : WFF σ (Γ.bind T)}
      (h : ⟨Γ, .ex T φ⟩ ∈ Θ) (t : Term σ Γ.toView T) :
      Der σ k C Δ (⟨Γ, φ.inst t⟩ :: Θ) → Der σ k C Δ Θ
  /-- Reflexivity, on the left. -/
  | refl {C Γ : Ctx} {Δ Θ : List (Hyp σ)} (hx : Γ.In C) (t : Term σ Γ.toView .Var) :
      Der σ k C (⟨Γ, .eq t t⟩ :: Δ) Θ → Der σ k C Δ Θ
  /-- Replacement, on the left. -/
  | repl {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ : WFF σ (Γ.bind .Var)} (s t : Term σ Γ.toView .Var)
      (he : ⟨Γ, .eq s t⟩ ∈ Δ) (hs : ⟨Γ, φ.inst s⟩ ∈ Δ) :
      Der σ k C (⟨Γ, φ.inst t⟩ :: Δ) Θ → Der σ k C Δ Θ
  /-- ⭐**`□R`**: a new branch at the focus, new for the whole tree. -/
  | boxR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ : WFF σ Γ.push} (h : ⟨Γ, .box φ⟩ ∈ Θ)
      (hx : Γ.In C) :
      Der σ k (Γ.on C hx).push Δ (⟨_, φ.move ((Ctx.inc_on hx).moves.push)⟩ :: Θ) → Der σ k C Δ Θ
  /-- ⭐**`□L`, along any move of the tree.** -/
  | boxL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ : WFF σ Γ.push} (h : ⟨Γ, .box φ⟩ ∈ Δ)
      (hx : Γ.In C) {l : Pos} (ha : C.tree.Arrow Γ.focus l) :
      Der σ k C (⟨(Γ.on C hx).go l ha, φ.goto (Ctx.inc_on hx) ha (C.thawed l ha.has.2)⟩ :: Δ) Θ →
        Der σ k C Δ Θ
  | upL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} (hh : Γ.past ≠ []) {φ : WFF σ (Γ.down hh)}
      (h : ⟨Γ, .up hh φ⟩ ∈ Δ) : Der σ k C (⟨Γ.down hh, φ⟩ :: Δ) Θ → Der σ k C Δ Θ
  | upR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} (hh : Γ.past ≠ []) {φ : WFF σ (Γ.down hh)}
      (h : ⟨Γ, .up hh φ⟩ ∈ Θ) : Der σ k C Δ (⟨Γ.down hh, φ⟩ :: Θ) → Der σ k C Δ Θ
  /-- `◇⁰L`: the witness opened in the tree. -/
  | optL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {y : VarSymb} {hy : ∃ X, Γ.Wit y X}
      {φ : WFF σ (Γ.openW y hy)} (h : ⟨Γ, .optx y hy φ⟩ ∈ Δ) (hx : Γ.In C)
      (hy' : ∃ X, (Γ.on C hx).Wit (y.move fun p => p) X) :
      Der σ k ((Γ.on C hx).openW _ hy')
        (⟨_, φ.move ((Ctx.inc_on hx).moves.openW y hy hy')⟩ :: Δ) Θ → Der σ k C Δ Θ
  /-- `◇⁰R`: the witness opened in the tree already. -/
  | optR {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {y : VarSymb} {hy : ∃ X, Γ.Wit y X}
      {φ : WFF σ (Γ.openW y hy)} (h : ⟨Γ, .optx y hy φ⟩ ∈ Θ) (hx : Γ.In C)
      (hy' : ∃ X, (Γ.on C hx).Wit (y.move fun p => p) X)
      (ho : (Γ.on C hx).tree.Opened (y.move fun p => p)) :
      Der σ k C Δ (⟨Γ.on C hx,
        (φ.move ((Ctx.inc_on hx).moves.openW y hy hy')).mono (Ctx.openW_le hy' ho)⟩ :: Θ) →
        Der σ k C Δ Θ
  /-- D: a new branch anywhere. -/
  | serial {C : Ctx} {Δ Θ : List (Hyp σ)} (hD : ModalSys.D = true) {p : Pos}
      (hp : C.tree.Has p) : Der σ k (C.grow p hp) Δ Θ → Der σ k C Δ Θ
  /-- ⭐**The strong laws**: a new root at `p`, and its fact at `q`. -/
  | cover {C : Ctx} {Δ Θ : List (Hyp σ)} {p q : Pos} {T U : VarType} (hp : C.tree.Has p)
      (c : Cover (C.lone p hp).tree p q T U) (hq : C.tree.Has q)
      (n : Term σ ((C.lone p hp).toView.at q hq) U) :
      Der σ k ((C.lone p hp).addEntry (.decl T)) (c.fact hq n :: Δ) Θ → Der σ k C Δ Θ
  /-- ⭐**Cut**, in the calculus with cut only. -/
  | cut {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ : WFF σ Γ} (hk : k = true) (hx : Γ.In C) :
      Der σ k C Δ (⟨Γ, φ⟩ :: Θ) → Der σ k C (⟨Γ, φ⟩ :: Δ) Θ → Der σ k C Δ Θ

/-- ⭐**A cut-free derivation is a derivation with cut.** -/
def Der.withCut : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der σ false C Δ Θ → Der σ true C Δ Θ
  | _, _, _, .ax hl h hr => .ax hl h hr
  | _, _, _, .botL hl => .botL hl
  | _, _, _, .topR hr => .topR hr
  | _, _, _, .andL h d => .andL h d.withCut
  | _, _, _, .andR h d₁ d₂ => .andR h d₁.withCut d₂.withCut
  | _, _, _, .orL h d₁ d₂ => .orL h d₁.withCut d₂.withCut
  | _, _, _, .orR h d => .orR h d.withCut
  | _, _, _, .impL h d₁ d₂ => .impL h d₁.withCut d₂.withCut
  | _, _, _, .impR h d => .impR h d.withCut
  | _, _, _, .allL h t d => .allL h t d.withCut
  | _, _, _, .allR h hx d => .allR h hx d.withCut
  | _, _, _, .exL h hx d => .exL h hx d.withCut
  | _, _, _, .exR h t d => .exR h t d.withCut
  | _, _, _, .refl hx t d => .refl hx t d.withCut
  | _, _, _, .repl s t he hs d => .repl s t he hs d.withCut
  | _, _, _, .boxR h hx d => .boxR h hx d.withCut
  | _, _, _, .boxL h hx ha d => .boxL h hx ha d.withCut
  | _, _, _, .upL hh h d => .upL hh h d.withCut
  | _, _, _, .upR hh h d => .upR hh h d.withCut
  | _, _, _, .optL h hx hy' d => .optL h hx hy' d.withCut
  | _, _, _, .optR h hx hy' ho d => .optR h hx hy' ho d.withCut
  | _, _, _, .serial hD hp d => .serial hD hp d.withCut
  | _, _, _, .cover hp c hq n d => .cover hp c hq n d.withCut
  | _, _, _, .cut hk _ _ _ => absurd hk (by decide)

end V13
