import QML.QML_v14_HypImg

/-!
# QML v14 — proofs from hypotheses at their own contexts

Much of the metatheory (Leibniz, the sequent translations, the Henkin stages, normal proofs)
keeps its hypotheses at their own contexts (`Hyp σ`), as the sequents do.  A proof from such a
list `H`, whose trees lie within `Γ`'s (`HypsIn H Γ`), is a proof at `Γ` from `H` read on `Γ`'s
board (`Hyps.img`): ⭐`Proof.Img σ Γ H φ`, an abbreviation, so the one proof type `Pf` is the
only one.  This module restates the rules in that form: those that keep the tree are `Pf`'s own,
those that grow it carry the reading along (`Hyps.img_wk`), and a hypothesis is used wherever a
context includes its own (`Proof.Img.ax`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- Same tree, same next bound name. -/
theorem Ctx.sd_of_tree {Γ C : Ctx} (h : Γ.tree = C.tree) : Γ.sd = C.sd := by
  unfold Ctx.sd; rw [h]

/-- Within the sequent's tree is within a place with that tree. -/
theorem Ctx.In.base {Δ Γ C : Ctx} (h : Δ.In C) (hL : Γ.tree = C.tree) : Δ.In Γ :=
  ⟨hL ▸ h.tree, h.sd.trans (Ctx.sd_of_tree hL).symm⟩

theorem Ctx.In.of_tree {Γ C : Ctx} (hL : Γ.tree = C.tree) : C.In Γ :=
  ⟨hL ▸ Tree.Le.refl _, (Ctx.sd_of_tree hL).symm⟩

theorem HypsIn.base {H : List (Hyp σ)} {Γ C : Ctx} (h : HypsIn H C) (hL : Γ.tree = C.tree) :
    HypsIn H Γ := fun x hx => (h x hx).base hL

/-- No hypotheses. -/
theorem HypsIn.empty {Γ : Ctx} : HypsIn ([] : List (Hyp σ)) Γ := fun _ h => nomatch h

theorem HypsIn.inc {H : List (Hyp σ)} {Γ Γ' : Ctx} (hin : HypsIn H Γ) (h : Γ.Inc Γ') :
    HypsIn H Γ' := fun x hx => (hin x hx).trans h.in

theorem HypsIn.tail {x : Hyp σ} {H : List (Hyp σ)} {Γ : Ctx} (hin : HypsIn (x :: H) Γ) :
    HypsIn H Γ := fun y hy => hin y (List.mem_cons_of_mem _ hy)

theorem HypsIn.head {x : Hyp σ} {H : List (Hyp σ)} {Γ : Ctx} (hin : HypsIn (x :: H) Γ) :
    x.1.In Γ := hin x List.mem_cons_self

/-- The reading of a list along a rule that grows the tree. -/
theorem Hyps.img_wk' (H : List (Hyp σ)) {Γ Γ' : Ctx} (hin : HypsIn H Γ) (h : Γ.Inc Γ')
    (hin' : HypsIn H Γ') : (Hyps.img H hin).map (HypOn.wk h) = Hyps.img H hin' :=
  Hyps.img_wk H hin h

/-- A new hypothesis at the context itself, read there. -/
theorem Hyps.img_cons_self {Γ : Ctx} (φ : WFF σ Γ) (H : List (Hyp σ))
    (hin : HypsIn (⟨Γ, φ⟩ :: H) Γ) :
    Hyps.img (⟨Γ, φ⟩ :: H) hin = ⟨Γ.focus, Γ.here, φ⟩ :: Hyps.img H hin.tail := by
  rw [Hyps.img_cons, Hyp.img_self]

/-- A new hypothesis at the context itself. -/
theorem HypsIn.cons_self {H : List (Hyp σ)} {Γ : Ctx} (φ : WFF σ Γ) (hin : HypsIn H Γ) :
    HypsIn (⟨Γ, φ⟩ :: H) Γ := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  exacts [Ctx.In.refl _, hin y hy]

/-- The `i`-th reading is the reading of the `i`-th hypothesis. -/
theorem Hyps.getElem?_img {Hs : List (Hyp σ)} {C : Ctx} (h : ∀ y ∈ Hs, y.1.In C) {i : ℕ}
    {x : HypOn σ C.board} (hx : (Hyps.img Hs h)[i]? = some x) :
    ∃ y, ∃ hy : Hs[i]? = some y, x = y.img (h y (List.mem_of_getElem? hy)) := by
  induction Hs generalizing i with
  | nil => rw [Hyps.img_nil, List.getElem?_nil] at hx; cases hx
  | cons y Hs ih =>
      rw [Hyps.img_cons] at hx
      cases i with
      | zero => rw [List.getElem?_cons_zero] at hx; exact ⟨y, rfl, (Option.some.inj hx).symm⟩
      | succ i =>
          rw [List.getElem?_cons_succ] at hx
          obtain ⟨z, hz, e⟩ := ih _ hx
          exact ⟨z, by rw [List.getElem?_cons_succ]; exact hz, e⟩

/-- Contexts whose tree contains `C`'s: the places a substitution reaches, from `C`. -/
theorem Ctx.In.goto' {C Γ : Ctx} (h : C.In Γ) (t : Pos) (ha : Γ.tree.Arrow Γ.focus t) :
    C.In (Γ.goto t ha) := ⟨h.tree, h.sd⟩

/-- Hypotheses within a tree are within a context's place on it. -/
theorem HypsIn.on {H : List (Hyp σ)} {Δ C : Ctx} (hin : HypsIn H C) (hx : Δ.In C) :
    HypsIn H (Δ.on C hx) :=
  fun y hy => ⟨(hin y hy).tree, (hin y hy).sd⟩

/-- ⭐**`HypsIn` goals**, for `Proof.Img`: an assumption, carried to a context with the same tree or
    along a rule that grows it; new hypotheses at the context itself. -/
syntax "hyps_in" : tactic
/-- A context within another, for `hyps_in`: the base cases. -/
syntax "ctx_in0" : tactic
/-- A context within another, for `hyps_in` (extended by later modules). -/
syntax "ctx_in" : tactic
macro_rules
  | `(tactic| ctx_in0) => `(tactic| first
      | exact Ctx.In.refl _
      | assumption
      | exact ⟨Tree.Le.refl _, rfl⟩
      | exact Ctx.In.of_tree (by assumption)
      | exact Ctx.In.of_tree (Eq.symm (by assumption))
      | exact Ctx.Inc.in ‹_›
      | exact (Ctx.inc_addEntry _ _ _).in
      | exact (Ctx.inc_nu _ _ _).in
      | exact (Ctx.inc_openW _ _ _).in
      | (refine Ctx.In.trans (Ctx.inc_addEntry _ _ _).in ?_; exact ⟨Tree.Le.refl _, rfl⟩)
      | (refine Ctx.In.trans (Ctx.inc_nu _ _ _).in ?_; exact ⟨Tree.Le.refl _, rfl⟩)
      | (refine Ctx.In.trans (Ctx.inc_openW _ _ _).in ?_; exact ⟨Tree.Le.refl _, rfl⟩)
      | (refine Ctx.In.trans (Ctx.Inc.in ‹_›) ?_; exact ⟨Tree.Le.refl _, rfl⟩)
      | (refine Ctx.In.trans ‹_› ?_; exact ⟨Tree.Le.refl _, rfl⟩))

macro_rules
  | `(tactic| ctx_in) => `(tactic| first
      | ctx_in0
      | (refine Ctx.In.trans ?_ (Ctx.inc_addEntry _ _ _).in; ctx_in)
      | (refine Ctx.In.trans ?_ (Ctx.inc_nu _ _ _).in; ctx_in)
      | (refine Ctx.In.trans ?_ (Ctx.inc_openW _ _ _).in; ctx_in)
      | (refine Ctx.In.goto' ?_ _ _; ctx_in))

macro_rules
  | `(tactic| hyps_in) => `(tactic| first
      | assumption
      | exact HypsIn.empty
      | (apply HypsIn.tail; assumption)
      | (refine HypsIn.cons ?_ ?_; hyps_in; ctx_in)
      | (apply HypsIn.mono; assumption; ctx_in))

/-- ⭐**A proof at `Γ` from hypotheses at their own contexts**, read on `Γ`'s board; that they lie
    within `Γ`'s tree is found by `hyps_in`. -/
abbrev Proof.Img (σ : Signature) (Γ : Ctx) (H : List (Hyp σ)) (φ : WFF σ Γ)
    (hin : HypsIn H Γ := by hyps_in) : Type :=
  Pf σ Γ.board Γ.focus Γ.here (Hyps.img H hin) φ

/-- ⭐**A proof of every member of `E` at its own place in the tree of `Γ`**, from `H`. -/
def Supply (E : List (Hyp σ)) (Γ : Ctx) (H : List (Hyp σ)) (hin : HypsIn H Γ := by hyps_in) :
    Type :=
  ∀ (i : ℕ) (x : Hyp σ), E[i]? = some x → ∀ hx : x.1.In Γ,
    Pf σ Γ.board x.1.focus hx.has (Hyps.img H hin) (x.2.wk (Ctx.inc_on hx))

namespace Proof.Img

/-! Each rule's reading of the hypotheses comes from a premise's (unification does not look
inside proofs), or, at the leaves and where the tree shrinks, from `hyps_in`. -/

variable {Γ : Ctx} {H : List (Hyp σ)}

/-- Change a conclusion along an equation. -/
def cast {φ ψ : WFF σ Γ} (h : φ = ψ) {hin : HypsIn H Γ} (p : Proof.Img σ Γ H φ hin) :
    Proof.Img σ Γ H ψ hin :=
  h ▸ p

/-- ⭐**A hypothesis, at any context that includes its own.** -/
def ax {Γ' : Ctx} {ψ : WFF σ Γ'} (hm : ⟨Γ', ψ⟩ ∈ H) (h : Γ'.Inc Γ)
    (hin : HypsIn H Γ := by hyps_in) : Proof.Img σ Γ H (ψ.wk h) hin :=
  Pf.refocus h.focus.symm (Ctx.inc_on (hin _ hm)) h
    (Pf.ax (x := Hyp.img ⟨Γ', ψ⟩ (hin _ hm)) (Hyps.mem_img hin hm))

/-- A hypothesis at the context itself. -/
def hyp {φ : WFF σ Γ} (hm : ⟨Γ, φ⟩ ∈ H) (hin : HypsIn H Γ := by hyps_in) :
    Proof.Img σ Γ H φ hin :=
  cast (WFF.wk_self _ _) (ax hm (Ctx.Inc.refl Γ) hin)

/-- More hypotheses. -/
def addHyps {H' : List (Hyp σ)} {φ : WFF σ Γ} {hin : HypsIn H Γ} (p : Proof.Img σ Γ H φ hin)
    (hs : ∀ x ∈ H, x ∈ H') (hin' : HypsIn H' Γ := by hyps_in) : Proof.Img σ Γ H' φ hin' :=
  Pf.addHyps p (Hyps.img_sub hin hin' hs)

/-- One more hypothesis. -/
def lift {φ : WFF σ Γ} {x : Hyp σ} {hin : HypsIn H Γ} (p : Proof.Img σ Γ H φ hin)
    (hin' : HypsIn (x :: H) Γ := by hyps_in) : Proof.Img σ Γ (x :: H) φ hin' :=
  p.addHyps (fun _ h => List.mem_cons_of_mem _ h) hin'

/-- The hypotheses themselves. -/
def supply {E : List (Hyp σ)} (hs : ∀ x ∈ E, x ∈ H) (hin : HypsIn H Γ := by hyps_in) :
    Supply E Γ H hin := fun _ x hi hx =>
  Pf.ax (x := Hyp.img x hx) (Hyps.mem_img hin (hs _ (List.mem_of_getElem? hi)))

/-- ⭐**A proof used in a larger context**, its hypotheses proved there. -/
def use {Γ' : Ctx} {H' : List (Hyp σ)} (h : Γ.Inc Γ') (hin' : HypsIn H' Γ)
    {hinΓ' : HypsIn H Γ'} (S : Supply H' Γ' H hinΓ') {φ : WFF σ Γ}
    (p : Proof.Img σ Γ H' φ hin') : Proof.Img σ Γ' H (φ.wk h) hinΓ' :=
  Pf.use h (fun i x hx =>
    match hy : H'[i]? with
    | none => by
        exfalso
        obtain ⟨_, hy', _⟩ := Hyps.getElem?_img hin' hx
        rw [hy] at hy'; cases hy'
    | some y => by
        have hyH : y ∈ H' := List.mem_of_getElem? hy
        obtain rfl : x = y.img (hin' y hyH) := by
          obtain ⟨y', hy', e⟩ := Hyps.getElem?_img hin' hx
          obtain rfl := Option.some.inj (hy.symm.trans hy')
          exact e
        exact Pf.cast rfl (WFF.wk_wk (Ctx.inc_on (hin' y hyH)) _ _).symm
          (S i y hy ((hin' y hyH).trans h.in))) p

/-- ⭐**Weakening** into a larger context, the hypotheses kept. -/
def weakTo {Γ' : Ctx} (h : Γ.Inc Γ') (hin : HypsIn H Γ) {φ : WFF σ Γ}
    (p : Proof.Img σ Γ H φ hin) (hin' : HypsIn H Γ' := by hyps_in) :
    Proof.Img σ Γ' H (φ.wk h) hin' :=
  use h hin (supply (fun _ h => h) hin') p

/-- A theorem, in any larger context. -/
def thm {Γ' : Ctx} (h : Γ.Inc Γ') {φ : WFF σ Γ} (p : Proof.Img σ Γ [] φ)
    (hin' : HypsIn H Γ' := by hyps_in) : Proof.Img σ Γ' H (φ.wk h) hin' :=
  Pf.use h (fun _ _ hi => by cases hi) p

/-- A theorem at the same context. -/
def thm' {φ : WFF σ Γ} (p : Proof.Img σ Γ [] φ) (hin : HypsIn H Γ := by hyps_in) :
    Proof.Img σ Γ H φ hin :=
  Pf.thm' p

/-- Reading the hypotheses of a proof differently: proofs of the membership are irrelevant. -/
def rehin {φ : WFF σ Γ} {hin : HypsIn H Γ} (p : Proof.Img σ Γ H φ hin) (hin' : HypsIn H Γ) :
    Proof.Img σ Γ H φ hin' := p

/-! ### The rules that keep the tree -/

def top_intro (hin : HypsIn H Γ := by hyps_in) : Proof.Img σ Γ H .top hin := Pf.top_intro

/-- `⊥` at a place of the board gives anything at the focus. -/
def bot_at {q : Pos} (hq : Γ.tree.Has q) (φ : WFF σ Γ) {hin : HypsIn H Γ}
    (p : Pf σ Γ.board q hq (Hyps.img H hin) .bot) : Proof.Img σ Γ H φ hin :=
  Pf.bot_elim hq φ p

/-- ⭐**`⊥` is global**: at a context on the same tree it gives anything here (carried to the
    context's board by `Pf.up`). -/
def bot_elim {Γ' : Ctx} (hL : Γ'.tree = Γ.tree) (φ : WFF σ Γ) {hin : HypsIn H Γ}
    (p : Proof.Img σ Γ' H .bot (hin.base hL)) : Proof.Img σ Γ H φ hin :=
  Pf.bot_elim _ φ (Pf.cast (Hyps.img_up H _ (Ctx.In.of_tree hL.symm)) rfl
    (Pf.up (Ctx.In.of_tree hL.symm) p))

/-- Anything from `⊥`. -/
def exfalso {φ : WFF σ Γ} {hin : HypsIn H Γ} (p : Proof.Img σ Γ H .bot hin) :
    Proof.Img σ Γ H φ hin :=
  Pf.bot_elim Γ.here φ p

def and_intro {φ ψ : WFF σ Γ} {hin : HypsIn H Γ} (p : Proof.Img σ Γ H φ hin)
    (q : Proof.Img σ Γ H ψ hin) : Proof.Img σ Γ H (φ.and ψ) hin := Pf.and_intro p q

def and_elim1 {φ ψ : WFF σ Γ} {hin : HypsIn H Γ} (p : Proof.Img σ Γ H (φ.and ψ) hin) :
    Proof.Img σ Γ H φ hin := Pf.and_elim1 p

def and_elim2 {φ ψ : WFF σ Γ} {hin : HypsIn H Γ} (p : Proof.Img σ Γ H (φ.and ψ) hin) :
    Proof.Img σ Γ H ψ hin := Pf.and_elim2 p

def or_intro1 {φ : WFF σ Γ} (ψ : WFF σ Γ) {hin : HypsIn H Γ} (p : Proof.Img σ Γ H φ hin) :
    Proof.Img σ Γ H (φ.or ψ) hin := Pf.or_intro1 ψ p

def or_intro2 (φ : WFF σ Γ) {ψ : WFF σ Γ} {hin : HypsIn H Γ} (p : Proof.Img σ Γ H ψ hin) :
    Proof.Img σ Γ H (φ.or ψ) hin := Pf.or_intro2 φ p

/-- `∨`-elimination, the cases' hypotheses at the context. -/
def or_elim {φ ψ χ : WFF σ Γ} {hin : HypsIn H Γ} (p : Proof.Img σ Γ H (φ.or ψ) hin)
    (q : Proof.Img σ Γ (⟨Γ, φ⟩ :: H) χ (hin.cons (Ctx.In.refl Γ)))
    (r : Proof.Img σ Γ (⟨Γ, ψ⟩ :: H) χ (hin.cons (Ctx.In.refl Γ))) : Proof.Img σ Γ H χ hin :=
  Pf.or_elim p (Pf.cast (Hyps.img_cons_self _ _ _) rfl q)
    (Pf.cast (Hyps.img_cons_self _ _ _) rfl r)

/-- `→`-introduction, the hypothesis at the context. -/
def imp_intro {φ ψ : WFF σ Γ} {hin : HypsIn H Γ}
    (p : Proof.Img σ Γ (⟨Γ, φ⟩ :: H) ψ (hin.cons (Ctx.In.refl Γ))) :
    Proof.Img σ Γ H (φ.imp ψ) hin :=
  Pf.imp_intro (Pf.cast (Hyps.img_cons_self _ _ _) rfl p)

def imp_elim {φ ψ : WFF σ Γ} {hin : HypsIn H Γ} (p : Proof.Img σ Γ H (φ.imp ψ) hin)
    (q : Proof.Img σ Γ H φ hin) : Proof.Img σ Γ H ψ hin := Pf.imp_elim p q

def lem (φ : WFF σ Γ) (hin : HypsIn H Γ := by hyps_in) : Proof.Img σ Γ H (φ.or φ.neg) hin :=
  Pf.lem (B := Γ.board) (p := Γ.focus) (hp := Γ.here) φ

/-- Reductio. -/
def raa {φ : WFF σ Γ} {hin : HypsIn H Γ}
    (p : Proof.Img σ Γ (⟨Γ, φ.neg⟩ :: H) .bot (hin.cons (Ctx.In.refl Γ))) :
    Proof.Img σ Γ H φ hin :=
  or_elim (lem φ hin) (hyp List.mem_cons_self (hin.cons (Ctx.In.refl Γ))) (exfalso p)

def all_elim {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (t : Term σ Γ.toView T)
    {hin : HypsIn H Γ} (p : Proof.Img σ Γ H (.all T hT φ) hin) :
    Proof.Img σ Γ H (φ.inst t) hin := Pf.all_elim t p

def ex_intro {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (t : Term σ Γ.toView T)
    {hin : HypsIn H Γ} (p : Proof.Img σ Γ H (φ.inst t) hin) :
    Proof.Img σ Γ H (.ex T hT φ) hin := Pf.ex_intro t p

def eq_intro (t : Term σ Γ.toView .base) (hin : HypsIn H Γ := by hyps_in) :
    Proof.Img σ Γ H (.eq t t) hin := Pf.eq_intro (B := Γ.board) (p := Γ.focus) (hp := Γ.here) t

def eq_elim {φ : WFF σ (Γ.bind .base Tree.WfTy.base)} (s t : Term σ Γ.toView .base)
    {hin : HypsIn H Γ} (p : Proof.Img σ Γ H (.eq s t) hin) (q : Proof.Img σ Γ H (φ.inst s) hin) :
    Proof.Img σ Γ H (φ.inst t) hin :=
  Pf.eq_elim (B := Γ.board) (p := Γ.focus) (hp := Γ.here) (φ := φ) s t p q

def nu_elim {m : Pos} {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)} {l : Pos}
    (ha : Γ.tree.Arrow m l) {hin : HypsIn H Γ} (p : Proof.Img σ Γ H (.nu m hm φ) hin) :
    Proof.Img σ Γ H (φ.move (Γ.nuE m hm ha)) hin := Pf.nu_elim ha p

def goto_intro {t : Pos} {ha : Γ.tree.Arrow Γ.focus t} {φ : WFF σ (Γ.goto t ha)}
    {hin : HypsIn H Γ} (p : Proof.Img σ (Γ.goto t ha) H φ (hin.base rfl)) :
    Proof.Img σ Γ H (.goto t ha φ) hin := Pf.goto_intro p

def goto_elim {t : Pos} {ha : Γ.tree.Arrow Γ.focus t} {φ : WFF σ (Γ.goto t ha)}
    {hin : HypsIn H Γ} (p : Proof.Img σ Γ H (.goto t ha φ) hin) :
    Proof.Img σ (Γ.goto t ha) H φ (hin.base rfl) := Pf.goto_elim p

def law {pre post : WFF σ Γ} (hL : LawInst Γ pre post) {hin : HypsIn H Γ}
    (p : Proof.Img σ Γ H pre hin) : Proof.Img σ Γ H post hin := Pf.law hL p

/-- ⭐**Cut across the tree**: `ψ`, at another place, used here. -/
def cutAt {Δ : Ctx} (hL : Δ.tree = Γ.tree) {ψ : WFF σ Δ} {φ : WFF σ Γ} {hin : HypsIn H Γ}
    (p : Proof.Img σ Δ H ψ (hin.base hL))
    (q : Proof.Img σ Γ (⟨Δ, ψ⟩ :: H) φ (hin.cons (Ctx.In.of_tree hL.symm))) :
    Proof.Img σ Γ H φ hin :=
  have h2 : HypsIn (⟨Δ, ψ⟩ :: ⟨Γ, φ.neg⟩ :: H) Γ :=
    (hin.cons (Ctx.In.refl Γ)).cons (Ctx.In.of_tree hL.symm)
  have t : Proof.Img σ Γ (⟨Δ, ψ⟩ :: ⟨Γ, φ.neg⟩ :: H) .bot h2 :=
    imp_elim (hyp (List.mem_cons_of_mem _ List.mem_cons_self) h2) (q.addHyps (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) h2)
  raa (bot_elim hL .bot (imp_elim (imp_intro (bot_elim hL.symm .bot t))
    (p.lift ((hin.base hL).cons (Ctx.In.of_tree hL)))))

/-! ### The rules that grow the tree -/

/-- `∀`-introduction: the slot instantiated at a fresh root of the focus. -/
def all_intro {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)}
    {hin : HypsIn H Γ} (p : Proof.Img σ (Γ.addEntry T hT) H φ.instFresh
      (hin.inc (Γ.inc_addEntry T hT))) : Proof.Img σ Γ H (.all T hT φ) hin :=
  Pf.all_intro (Pf.cast (Hyps.img_wk H hin (Γ.inc_addEntry T hT)).symm rfl p)

/-- `∃`-elimination: a fresh root of the focus. -/
def ex_elim {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} {χ : WFF σ Γ}
    {hin : HypsIn H Γ} (p : Proof.Img σ Γ H (.ex T hT φ) hin)
    (q : Proof.Img σ (Γ.addEntry T hT) (⟨_, φ.instFresh⟩ :: H) (χ.wk (Γ.inc_addEntry T hT))
      ((hin.inc (Γ.inc_addEntry T hT)).cons (Ctx.In.refl _))) :
    Proof.Img σ Γ H χ hin :=
  Pf.ex_elim p (Pf.cast ((Hyps.img_cons_self _ _ _).trans
    (congrArg _ (Hyps.img_wk H hin (Γ.inc_addEntry T hT)).symm)) rfl q)

/-- ⭐**`ν`-introduction**: up a new branch of `m`. -/
def nu_intro {m : Pos} {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)}
    {hin : HypsIn H Γ} (p : Proof.Img σ (Γ.nu m hm) H φ (hin.inc (Γ.inc_nu m hm))) :
    Proof.Img σ Γ H (.nu m hm φ) hin :=
  Pf.nu_intro (Pf.cast (Hyps.img_wk H hin (Γ.inc_nu m hm)).symm rfl p)

/-- `◇⁰`-introduction, the content opened. -/
def opn_intro {y : Addr} {hy : ∃ X, Γ.tree.Wit y X} (ho : Γ.tree.Opened y)
    {φ : WFF σ (Γ.openW y hy)} {hin : HypsIn H Γ}
    (p : Proof.Img σ (Γ.openW y hy) H φ (hin.inc (Γ.inc_openW y hy))) :
    Proof.Img σ Γ H (.opn y hy φ) hin :=
  Pf.opn_intro ho (Pf.cast (Hyps.img_wk H hin (Γ.inc_openW y hy)).symm rfl p)

/-- ⭐**`◇⁰`-elimination**: the content opened. -/
def opn_elim {y : Addr} {hy : ∃ X, Γ.tree.Wit y X} {φ : WFF σ (Γ.openW y hy)} {χ : WFF σ Γ}
    {hin : HypsIn H Γ} (p : Proof.Img σ Γ H (.opn y hy φ) hin)
    (q : Proof.Img σ (Γ.openW y hy) (⟨_, φ⟩ :: H) (χ.wk (Γ.inc_openW y hy))
      ((hin.inc (Γ.inc_openW y hy)).cons (Ctx.In.refl _))) : Proof.Img σ Γ H χ hin :=
  Pf.opn_elim p (Pf.cast ((Hyps.img_cons_self _ _ _).trans
    (congrArg _ (Hyps.img_wk H hin (Γ.inc_openW y hy)).symm)) rfl q)

/-- ⭐**D: a new branch anywhere.** -/
def D_open (hD : ModalSys.D = true) {m : Pos} (hm : Γ.tree.Has m) {χ : WFF σ Γ}
    {hin : HypsIn H Γ}
    (p : Proof.Img σ (Γ.nu m hm) H (χ.wk (Γ.inc_nu m hm)) (hin.inc (Γ.inc_nu m hm))) :
    Proof.Img σ Γ H χ hin :=
  Pf.D_open hD hm (Pf.cast (Hyps.img_wk H hin (Γ.inc_nu m hm)).symm rfl p)

end Img
end Proof

/-- ⭐**A proof from a context's hypotheses, read at their own contexts, is a proof.** -/
def Proof.Img.toProof {Γ : Ctx} {H : List (HypAt σ Γ)} {φ : WFF σ Γ}
    {hin : HypsIn (H.map HypOn.toHyp) Γ} (p : Proof.Img σ Γ (H.map HypOn.toHyp) φ hin) :
    Proof σ Γ H φ :=
  Pf.cast (Hyps.img_map_toHyp H hin) rfl p

/-- A proof, from its hypotheses read at their own contexts. -/
def Proof.toImg {Γ : Ctx} {H : List (HypAt σ Γ)} {φ : WFF σ Γ} (p : Proof σ Γ H φ) :
    Proof.Img σ Γ (H.map HypOn.toHyp) φ (HypsIn.toHyp H) :=
  Pf.cast (Hyps.img_map_toHyp H _).symm rfl p

end V14
