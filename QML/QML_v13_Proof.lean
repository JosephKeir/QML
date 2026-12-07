import QML.QML_v13_Cover

/-!
# QML v13 — natural deduction on trees

Spec §5.17.  ⭐`Proof σ Γ H φ`: the formula `φ` at the context `Γ` (a tree, a place in it and the
route there) from the hypotheses `H`.  Each hypothesis carries its own context, with its own place
and route; they all speak of one tree.

* **Layer-local rules**: connectives, quantifiers (a fresh free root, η-expanded, at the focus),
  `=`.
* ⭐**`□`**: `□`-introduction takes a new branch at the focus, and leaves the rest of the tree alone.
  `□`-elimination reads `□φ`'s body at the end of **any move** from the focus (`Tree.Arrow`).  It is
  the one rule that T, B, 4 and 5 change.
* **`⇑`**: `φ` before a move, and `⇑φ` after it.
* **`◇⁰`**: its introduction needs the witness opened; its elimination opens it.
* **`⊥` is global**: it may be used at any place of the tree.
* `D_open`: a new branch anywhere.  ⭐`cover`: the strong laws (`Cover`).
* ⭐**`use`**: a proof may be used in a larger context, its hypotheses proved there.  It is weakening
  and cut in one; every other rule keeps the tree or grows it.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Contexts on one tree -/

/-- ⭐**The tree of `Δ` is within that of `Γ`.** -/
structure Ctx.In (Δ Γ : Ctx) : Prop where
  tree : Δ.tree.Le Γ.tree
  sd : Δ.sd = Γ.sd

theorem Ctx.In.refl (Γ : Ctx) : Γ.In Γ := ⟨.refl _, rfl⟩

theorem Ctx.In.trans {Γ Γ' Γ'' : Ctx} (h : Γ.In Γ') (h' : Γ'.In Γ'') : Γ.In Γ'' :=
  ⟨h.tree.trans h'.tree, h.sd.trans h'.sd⟩

theorem Ctx.Inc.in {Γ Γ' : Ctx} (h : Γ.Inc Γ') : Γ.In Γ' := ⟨h.view.tree, h.sd⟩

/-- ⭐**The place and the walk of `Δ`, in the tree of `Γ`.** -/
def Ctx.on (Δ Γ : Ctx) (h : Δ.In Γ) : Ctx where
  tree := Γ.tree
  bd := Γ.bd
  focus := Δ.focus
  good := Γ.good
  here := h.tree.sk.has _ Δ.here
  past := Δ.past
  walk := Δ.walk.sk h.tree.sk
  thawed := Γ.thawed

theorem Ctx.inc_on {Δ Γ : Ctx} (h : Δ.In Γ) : Δ.Inc (Δ.on Γ h) :=
  ⟨⟨h.tree, rfl⟩, h.sd, List.prefix_refl _⟩

/-- A place without a walk. -/
def Ctx.lone (Γ : Ctx) (p : Pos) (hp : Γ.tree.Has p) : Ctx where
  toView := Γ.toView.at p hp
  past := []
  walk := trivial
  thawed := Γ.thawed

/-- ⭐**`□`'s body, at the end of a move to `l`.** -/
def WFF.goto {Γ Δ : Ctx} (φ : WFF σ Γ.push) (h : Γ.Inc Δ) {l : Pos} (ha : Δ.tree.Arrow Δ.focus l)
    (hl : Δ.tree.Free l) : WFF σ (Δ.go l ha) := φ.move (Ctx.push_moves h ha hl)

/-! ## Hypotheses -/

/-- A hypothesis: a formula at its own context. -/
abbrev Hyp (σ : Signature) : Type := Σ Γ : Ctx, WFF σ Γ

/-- The hypotheses' trees are within the context's. -/
def HypsIn (H : List (Hyp σ)) (Γ : Ctx) : Prop := ∀ x ∈ H, x.1.In Γ

/-- ⭐**The fact that `cover` hands over**: `n` comes from the fresh root of the focus. -/
def Cover.fact {Γ : Ctx} {q : Pos} {T U : VarType} (c : Cover Γ.tree Γ.focus q T U)
    (hq : Γ.tree.Has q) (n : Term σ (Γ.toView.at q hq) U) : Hyp σ :=
  have h := (Γ.le_addEntry (.decl T)).view.tree
  ⟨(Γ.addEntry (.decl T)).lone q (h.sk.has q hq),
    Cover.says (Γ := (Γ.addEntry (.decl T)).lone q (h.sk.has q hq)) (c.mono h) rfl
      (.root Γ.newRoot) (Γ.toView.ty_newRoot T).2 rfl
      (Term.mono (V := Γ.toView.at q hq) (V' := (Γ.addEntry (.decl T)).toView.at q _)
        ⟨h, rfl, rfl⟩ n)⟩

/-! ## Openings already made -/

/-- Opening a witness that is opened changes nothing. -/
theorem Ctx.openW_le {Γ : Ctx} {y : VarSymb} (hy : ∃ X, Γ.Wit y X) (ho : Γ.tree.Opened y) :
    (Γ.openW y hy).Le Γ := by
  refine ⟨⟨fun p ℓ hp => ?_, rfl, rfl⟩, Γ.sd_openW y hy, List.prefix_refl _⟩
  change Tree.at (Γ.tree.modify _ Γ.focus) p = _ at hp
  rw [Tree.at_modify] at hp
  split_ifs at hp with e
  · subst e
    obtain ⟨ℓ', hℓ', hm⟩ := ho
    rw [show y.pos = Γ.focus from hy.elim fun _ h => h.1] at hℓ'
    rw [hℓ'] at hp
    cases hp
    refine ⟨ℓ', hℓ', List.prefix_refl _, fun _ _ h => h, fun z hz => ?_, fun h => h⟩
    simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz
    exact hz.elim (fun h => h) fun e => e ▸ hm
  · exact ⟨ℓ, hp, .refl ℓ⟩

/-- ⭐**A witness is opened in its own `◇⁰`'s body.** -/
theorem Ctx.opened_openW (Γ : Ctx) (y : VarSymb) (hy : ∃ X, Γ.Wit y X) :
    (Γ.openW y hy).tree.Opened y := by
  change (Γ.tree.modify (Layer.openF y) Γ.focus).Opened y
  obtain ⟨X, hp, -⟩ := id hy
  rw [← hp]
  exact Tree.opened_openF_self (hp ▸ Γ.here)

/-! ## The calculus -/

/-- ⭐**Natural deduction on trees**, for every choice of axioms.  Soundness assumes that the
    hypotheses lie within the conclusion's tree (`HypsIn`); every rule's premises grow that tree,
    except `use`, which checks it.  So a new branch or a new root is new for the hypotheses too. -/
inductive Proof (σ : Signature) : (Γ : Ctx) → List (Hyp σ) → WFF σ Γ → Type where
  /-- A hypothesis, at any context that includes its own. -/
  | ax {Γ Γ' : Ctx} {H : List (Hyp σ)} {ψ : WFF σ Γ'} (hm : ⟨Γ', ψ⟩ ∈ H) (h : Γ'.Inc Γ) :
      Proof σ Γ H (ψ.wk h)
  /-- ⭐**A proof used in a larger context**, its hypotheses proved there. -/
  | use {Γ Γ' : Ctx} {H H' : List (Hyp σ)} (h : Γ.Inc Γ') (hin : HypsIn H' Γ)
      (S : ∀ (i : ℕ) (x : Hyp σ), H'[i]? = some x → ∀ hx : x.1.In Γ',
        Proof σ (x.1.on Γ' hx) H (x.2.wk (Ctx.inc_on hx))) {φ : WFF σ Γ} :
      Proof σ Γ H' φ → Proof σ Γ' H (φ.wk h)
  | top_intro {Γ : Ctx} {H : List (Hyp σ)} : Proof σ Γ H .top
  /-- ⭐**`⊥` is global**: at one place of the tree it gives anything at any other. -/
  | bot_elim {Γ Γ' : Ctx} {H : List (Hyp σ)} (hL : Γ'.tree = Γ.tree) (φ : WFF σ Γ) :
      Proof σ Γ' H .bot → Proof σ Γ H φ
  | and_intro {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof σ Γ H φ → Proof σ Γ H ψ → Proof σ Γ H (φ.and ψ)
  | and_elim1 {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof σ Γ H (φ.and ψ) → Proof σ Γ H φ
  | and_elim2 {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof σ Γ H (φ.and ψ) → Proof σ Γ H ψ
  | or_intro1 {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} (ψ : WFF σ Γ) :
      Proof σ Γ H φ → Proof σ Γ H (φ.or ψ)
  | or_intro2 {Γ : Ctx} {H : List (Hyp σ)} (φ : WFF σ Γ) {ψ : WFF σ Γ} :
      Proof σ Γ H ψ → Proof σ Γ H (φ.or ψ)
  | or_elim {Γ : Ctx} {H : List (Hyp σ)} {φ ψ χ : WFF σ Γ} :
      Proof σ Γ H (φ.or ψ) → Proof σ Γ (⟨Γ, φ⟩ :: H) χ → Proof σ Γ (⟨Γ, ψ⟩ :: H) χ →
      Proof σ Γ H χ
  | imp_intro {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof σ Γ (⟨Γ, φ⟩ :: H) ψ → Proof σ Γ H (φ.imp ψ)
  | imp_elim {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof σ Γ H (φ.imp ψ) → Proof σ Γ H φ → Proof σ Γ H ψ
  | lem {Γ : Ctx} {H : List (Hyp σ)} (φ : WFF σ Γ) : Proof σ Γ H (φ.or φ.neg)
  /-- `∀ⁱ`-introduction: the slot instantiated at the (η-expanded) next free root of the walk's
      node `i`. -/
  | all_introAt {Γ : Ctx} {H : List (Hyp σ)} {i : ℕ} {hi : i ≤ Γ.past.length} {T : VarType}
      {φ : WFF σ (Γ.bindAt i T)} :
      Proof σ (Γ.addEntryAt i (.decl T)) H φ.instFreshAt → Proof σ Γ H (.allAt i hi T φ)
  /-- `∀ⁱ`-elimination, at a term of the walk's node `i`. -/
  | all_elimAt {Γ : Ctx} {H : List (Hyp σ)} {i : ℕ} {hi : i ≤ Γ.past.length} {T : VarType}
      {φ : WFF σ (Γ.bindAt i T)} (t : Term σ (Γ.toView.at (Γ.node i) (Γ.has_node i)) T) :
      Proof σ Γ H (.allAt i hi T φ) → Proof σ Γ H (φ.instAt t)
  /-- `∃ⁱ`-introduction, at a term of the walk's node `i`. -/
  | ex_introAt {Γ : Ctx} {H : List (Hyp σ)} {i : ℕ} {hi : i ≤ Γ.past.length} {T : VarType}
      {φ : WFF σ (Γ.bindAt i T)} (t : Term σ (Γ.toView.at (Γ.node i) (Γ.has_node i)) T) :
      Proof σ Γ H (φ.instAt t) → Proof σ Γ H (.exAt i hi T φ)
  /-- `∃ⁱ`-elimination: a fresh root of the walk's node `i`. -/
  | ex_elimAt {Γ : Ctx} {H : List (Hyp σ)} {i : ℕ} {hi : i ≤ Γ.past.length} {T : VarType}
      {φ : WFF σ (Γ.bindAt i T)} {χ : WFF σ Γ} :
      Proof σ Γ H (.exAt i hi T φ) →
      Proof σ (Γ.addEntryAt i (.decl T)) (⟨_, φ.instFreshAt⟩ :: H) (χ.mono (Γ.le_addEntryAt i _)) →
      Proof σ Γ H χ
  | eq_intro {Γ : Ctx} {H : List (Hyp σ)} (t : Term σ Γ.toView .Var) : Proof σ Γ H (.eq t t)
  | eq_elim {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ (Γ.bind .Var)} (s t : Term σ Γ.toView .Var) :
      Proof σ Γ H (.eq s t) → Proof σ Γ H (φ.inst s) → Proof σ Γ H (φ.inst t)
  /-- ⭐**`□`-introduction**: up a new branch at the focus. -/
  | box_intro {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ.push} :
      Proof σ Γ.push H φ → Proof σ Γ H (.box φ)
  /-- ⭐**`□`-elimination along a move.** -/
  | box_elim {Γ : Ctx} {H : List (Hyp σ)} {l : Pos} (ha : Γ.tree.Arrow Γ.focus l)
      {φ : WFF σ Γ.push} :
      Proof σ Γ H (.box φ) → Proof σ (Γ.go l ha) H (φ.goto (.refl Γ) ha (Γ.thawed l ha.has.2))
  | up_intro {Γ : Ctx} {H : List (Hyp σ)} (hh : Γ.past ≠ []) {φ : WFF σ (Γ.down hh)} :
      Proof σ (Γ.down hh) H φ → Proof σ Γ H (.up hh φ)
  | up_elim {Γ : Ctx} {H : List (Hyp σ)} (hh : Γ.past ≠ []) {φ : WFF σ (Γ.down hh)} :
      Proof σ Γ H (.up hh φ) → Proof σ (Γ.down hh) H φ
  /-- `◇⁰`-introduction where the witness is already opened. -/
  | optx_intro {Γ : Ctx} {H : List (Hyp σ)} {y : VarSymb} (hy : ∃ X, Γ.Wit y X)
      (ho : Γ.tree.Opened y) {φ : WFF σ (Γ.openW y hy)} :
      Proof σ Γ H (φ.mono (Ctx.openW_le hy ho)) → Proof σ Γ H (.optx y hy φ)
  /-- ⭐**`◇⁰`-elimination**: the witness opened. -/
  | optx_elim {Γ : Ctx} {H : List (Hyp σ)} {y : VarSymb} {hy : ∃ X, Γ.Wit y X}
      {φ : WFF σ (Γ.openW y hy)} {χ : WFF σ Γ} :
      Proof σ Γ H (.optx y hy φ) →
      Proof σ (Γ.openW y hy) (⟨_, φ⟩ :: H) (χ.mono (Γ.le_openW y hy)) → Proof σ Γ H χ
  /-- D: a new branch at any position. -/
  | D_open {Γ : Ctx} {H : List (Hyp σ)} (hD : ModalSys.D = true) {p : Pos} (hp : Γ.tree.Has p)
      {χ : WFF σ Γ} : Proof σ (Γ.grow p hp) H (χ.wk (Γ.inc_grow p hp)) → Proof σ Γ H χ
  /-- ⭐**The strong laws**: `n`, at the end of a move from the focus, comes from a fresh `o`
      here. -/
  | cover {Γ : Ctx} {H : List (Hyp σ)} {q : Pos} {T U : VarType} (c : Cover Γ.tree Γ.focus q T U)
      (hq : Γ.tree.Has q) (n : Term σ (Γ.toView.at q hq) U) {χ : WFF σ Γ} :
      Proof σ (Γ.addEntry (.decl T)) (c.fact hq n :: H) (χ.mono (Γ.le_addEntry _)) → Proof σ Γ H χ

/-! ## The binders here (`i = 0`) -/

namespace Proof

variable {σ : Signature}

/-- `∀`-introduction: the slot instantiated at the (η-expanded) next free root of the focus. -/
abbrev all_intro {Γ : Ctx} {H : List (Hyp σ)} {T : VarType} {φ : WFF σ (Γ.bind T)}
    (p : Proof σ (Γ.addEntry (.decl T)) H φ.instFresh) : Proof σ Γ H (.all T φ) :=
  .all_introAt (hi := Nat.zero_le _) p

abbrev all_elim {Γ : Ctx} {H : List (Hyp σ)} {T : VarType} {φ : WFF σ (Γ.bind T)}
    (t : Term σ Γ.toView T) (p : Proof σ Γ H (.all T φ)) : Proof σ Γ H (φ.inst t) :=
  .all_elimAt (hi := Nat.zero_le _) t p

abbrev ex_intro {Γ : Ctx} {H : List (Hyp σ)} {T : VarType} {φ : WFF σ (Γ.bind T)}
    (t : Term σ Γ.toView T) (p : Proof σ Γ H (φ.inst t)) : Proof σ Γ H (.ex T φ) :=
  .ex_introAt (hi := Nat.zero_le _) t p

abbrev ex_elim {Γ : Ctx} {H : List (Hyp σ)} {T : VarType} {φ : WFF σ (Γ.bind T)} {χ : WFF σ Γ}
    (p : Proof σ Γ H (.ex T φ))
    (q : Proof σ (Γ.addEntry (.decl T)) (⟨_, φ.instFresh⟩ :: H) (χ.mono (Γ.le_addEntry _))) :
    Proof σ Γ H χ :=
  .ex_elimAt (hi := Nat.zero_le _) p q

end Proof

end V13
