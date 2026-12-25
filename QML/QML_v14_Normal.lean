import QML.QML_v14_SeqND
import QML.QML_v14_DecEq

/-!
# QML v14 — normal natural deduction: the types

Plan §7.2q.  Normal proofs as their own types, in intercalation style: normality is read off the
typing, not checked by a predicate.  Two judgments, mutually inductive:

* `Neutral.Raw σ Γ H φ`, *neutral*: a hypothesis (along an inclusion, as `Proof.Img.ax`) or
  reflexivity, under eliminations along their major premises (`∧E`, `→E`, `∀E`, `νE`, `gotoE`),
  replacement in atoms and the strong laws, the minor premises normal; and `use` with neutral
  supplies (weakening, `Neutral.Raw.weakTo`, and a substitution put off);
* `Normal.Raw σ Γ H φ`, *normal*: a neutral proof; the introductions; the eliminations with an
  arbitrary conclusion (`∨E`, `∃E`, `◇⁰E`, `⊥E`), their major premise neutral; D's new branch;
  and reductio.

So no introduction is a major premise (no maximal formula), and neither is the conclusion of an
`∨E`, `∃E` or `◇⁰E` (no maximal segment) or of reductio (no classical detour): the normal form of
Stålmarck and of von Plato and Siders for the full classical language, reductio on any formula
(plan §7.2q 5).  Equations are atoms, so reflexivity is an axiom (a neutral head), and replacement
is on atoms only, as the sequent rule `repl`: identity's rules are atomic and make no detours.  As
`⊥`, reductio is global: its premise may be at any place with the same tree.

`Neutral.Raw.toImg` and `Normal.Raw.toImg` forget a normal proof into `Proof.Img`, rule by rule,
reductio as `Proof.Img.raa` (excluded middle); `Neutral.Raw.addHyps` and
`Normal.Raw.addHyps` give more hypotheses.

⭐**Substitution** (`Normal.Raw.subst`, plan §7.2q 2): neutral proofs for hypotheses.  A supply
(`NSupply C H x`) gives a neutral proof of `x` at every context that includes `x`'s own and whose
tree contains `C`'s (a substitution from the sequent's context `C` reaches only such places);
each hypothesis is replaced at its occurrence by its proof there, a hypothesis a rule adds standing
for itself (`NSubst.cons`, deciding equality of hypotheses).  A neutral head replaced by a neutral
proof stays neutral, so this is plain structural recursion, not hereditary substitution.
`Normal.Raw.discharge` cuts in one hypothesis; `NSupply.ofLocal` (a proof at the hypothesis's own
context) and `NSupply.relocate` (a hypothesis read on `C`'s tree, as `SeqND`'s `relocate`) are the
supplies the translation needs.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

mutual

/-- ⭐**Neutral proofs**: a head (a hypothesis or reflexivity) under eliminations along their
    major premises.  The minor premises are normal. -/
inductive Neutral.Raw (σ : Signature) : (Γ : Ctx) → List (Hyp σ) → WFF σ Γ → Type where
  /-- A hypothesis, at any context that includes its own. -/
  | ax {Γ Γ' : Ctx} {H : List (Hyp σ)} {ψ : WFF σ Γ'} (hm : ⟨Γ', ψ⟩ ∈ H) (h : Γ'.Inc Γ) :
      Neutral.Raw σ Γ H (ψ.wk h)
  /-- Reflexivity: an equation is an atom, so this is an axiom, a neutral head. -/
  | refl {Γ : Ctx} {H : List (Hyp σ)} (t : Term σ Γ.toView .base) : Neutral.Raw σ Γ H (.eq t t)
  /-- ⭐**A neutral proof used in a larger context**, its hypotheses proved there by neutral
      proofs (`Proof.Img.use`, the supplies neutral): weakening, and substitution put off. -/
  | use {Γ Γ' : Ctx} {H H' : List (Hyp σ)} (h : Γ.Inc Γ') (hin : HypsIn H' Γ)
      (S : ∀ (i : ℕ) (x : Hyp σ), H'[i]? = some x → ∀ hx : x.1.In Γ',
        Neutral.Raw σ (x.1.on Γ' hx) H (x.2.wk (Ctx.inc_on hx))) {φ : WFF σ Γ} :
      Neutral.Raw σ Γ H' φ → Neutral.Raw σ Γ' H (φ.wk h)
  | and_elim1 {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Neutral.Raw σ Γ H (φ.and ψ) → Neutral.Raw σ Γ H φ
  | and_elim2 {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Neutral.Raw σ Γ H (φ.and ψ) → Neutral.Raw σ Γ H ψ
  | imp_elim {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Neutral.Raw σ Γ H (φ.imp ψ) → Normal.Raw σ Γ H φ → Neutral.Raw σ Γ H ψ
  | all_elim {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} (t : Term σ Γ.toView T) :
      Neutral.Raw σ Γ H (.all T hT φ) → Neutral.Raw σ Γ H (φ.inst t)
  /-- ⭐**Replacement in atoms**, the equation the major premise. -/
  | eq_elim {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ (Γ.bind .base Tree.WfTy.base)}
      (hφ : φ.IsAtom) (s t : Term σ Γ.toView .base) :
      Neutral.Raw σ Γ H (.eq s t) → Normal.Raw σ Γ H (φ.inst s) → Neutral.Raw σ Γ H (φ.inst t)
  | nu_elim {Γ : Ctx} {H : List (Hyp σ)} {m : Pos} {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)}
      {l : Pos} (ha : Γ.tree.Arrow m l) :
      Neutral.Raw σ Γ H (.nu m hm φ) → Neutral.Raw σ Γ H (φ.move (Γ.nuE m hm ha))
  | goto_elim {Γ : Ctx} {H : List (Hyp σ)} {t : Pos} {ha : Γ.tree.Arrow Γ.focus t}
      {φ : WFF σ (Γ.goto t ha)} : Neutral.Raw σ Γ H (.goto t ha φ) → Neutral.Raw σ (Γ.goto t ha) H φ
  /-- ⭐**The strong laws**: an axiom `pre → post`, its premise normal. -/
  | law {Γ : Ctx} {H : List (Hyp σ)} {pre post : WFF σ Γ} (hL : LawInst Γ pre post) :
      Normal.Raw σ Γ H pre → Neutral.Raw σ Γ H post

/-- ⭐⭐**Normal proofs**: neutral proofs, introductions, and the eliminations with an arbitrary
    conclusion on a neutral major premise; reductio on any formula. -/
inductive Normal.Raw (σ : Signature) : (Γ : Ctx) → List (Hyp σ) → WFF σ Γ → Type where
  | ne {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} : Neutral.Raw σ Γ H φ → Normal.Raw σ Γ H φ
  | top_intro {Γ : Ctx} {H : List (Hyp σ)} : Normal.Raw σ Γ H .top
  /-- `⊥` is global: at one place of the tree it gives anything at any other. -/
  | bot_elim {Γ Γ' : Ctx} {H : List (Hyp σ)} (hL : Γ'.tree = Γ.tree) (φ : WFF σ Γ) :
      Neutral.Raw σ Γ' H .bot → Normal.Raw σ Γ H φ
  /-- ⭐**Reductio**, global as `⊥`: `⊥` at a place of the tree from `¬φ`. -/
  | raa {Γ Γ' : Ctx} {H : List (Hyp σ)} (hL : Γ'.tree = Γ.tree) {φ : WFF σ Γ} :
      Normal.Raw σ Γ' (⟨Γ, φ.neg⟩ :: H) .bot → Normal.Raw σ Γ H φ
  | and_intro {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Normal.Raw σ Γ H φ → Normal.Raw σ Γ H ψ → Normal.Raw σ Γ H (φ.and ψ)
  | or_intro1 {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} (ψ : WFF σ Γ) :
      Normal.Raw σ Γ H φ → Normal.Raw σ Γ H (φ.or ψ)
  | or_intro2 {Γ : Ctx} {H : List (Hyp σ)} (φ : WFF σ Γ) {ψ : WFF σ Γ} :
      Normal.Raw σ Γ H ψ → Normal.Raw σ Γ H (φ.or ψ)
  | or_elim {Γ : Ctx} {H : List (Hyp σ)} {φ ψ χ : WFF σ Γ} :
      Neutral.Raw σ Γ H (φ.or ψ) → Normal.Raw σ Γ (⟨Γ, φ⟩ :: H) χ → Normal.Raw σ Γ (⟨Γ, ψ⟩ :: H) χ →
      Normal.Raw σ Γ H χ
  | imp_intro {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Normal.Raw σ Γ (⟨Γ, φ⟩ :: H) ψ → Normal.Raw σ Γ H (φ.imp ψ)
  | all_intro {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} :
      Normal.Raw σ (Γ.addEntry T hT) H φ.instFresh → Normal.Raw σ Γ H (.all T hT φ)
  | ex_intro {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} (t : Term σ Γ.toView T) :
      Normal.Raw σ Γ H (φ.inst t) → Normal.Raw σ Γ H (.ex T hT φ)
  | ex_elim {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} {χ : WFF σ Γ} :
      Neutral.Raw σ Γ H (.ex T hT φ) →
      Normal.Raw σ (Γ.addEntry T hT) (⟨_, φ.instFresh⟩ :: H) (χ.wk (Γ.inc_addEntry T hT)) →
      Normal.Raw σ Γ H χ
  | nu_intro {Γ : Ctx} {H : List (Hyp σ)} {m : Pos} {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)} :
      Normal.Raw σ (Γ.nu m hm) H φ → Normal.Raw σ Γ H (.nu m hm φ)
  | goto_intro {Γ : Ctx} {H : List (Hyp σ)} {t : Pos} {ha : Γ.tree.Arrow Γ.focus t}
      {φ : WFF σ (Γ.goto t ha)} : Normal.Raw σ (Γ.goto t ha) H φ → Normal.Raw σ Γ H (.goto t ha φ)
  | opn_intro {Γ : Ctx} {H : List (Hyp σ)} {y : Addr} {hy : ∃ X, Γ.tree.Wit y X}
      (ho : Γ.tree.Opened y) {φ : WFF σ (Γ.openW y hy)} :
      Normal.Raw σ (Γ.openW y hy) H φ → Normal.Raw σ Γ H (.opn y hy φ)
  | opn_elim {Γ : Ctx} {H : List (Hyp σ)} {y : Addr} {hy : ∃ X, Γ.tree.Wit y X}
      {φ : WFF σ (Γ.openW y hy)} {χ : WFF σ Γ} :
      Neutral.Raw σ Γ H (.opn y hy φ) →
      Normal.Raw σ (Γ.openW y hy) (⟨_, φ⟩ :: H) (χ.wk (Γ.inc_openW y hy)) → Normal.Raw σ Γ H χ
  /-- D: a new branch anywhere. -/
  | D_open {Γ : Ctx} {H : List (Hyp σ)} (hD : ModalSys.D = true) {m : Pos} (hm : Γ.tree.Has m)
      {χ : WFF σ Γ} : Normal.Raw σ (Γ.nu m hm) H (χ.wk (Γ.inc_nu m hm)) → Normal.Raw σ Γ H χ

end

/-! ## The embedding -/

mutual

/-- ⭐**A neutral proof is a proof**, its hypotheses read on the tree (`Proof.Img`). -/
def Neutral.Raw.toImg : {Γ : Ctx} → {H : List (Hyp σ)} → {φ : WFF σ Γ} → Neutral.Raw σ Γ H φ →
    (hin : HypsIn H Γ) → Proof.Img σ Γ H φ hin
  | _, _, _, .ax hm h, hin => .ax hm h hin
  | _, _, _, .refl t, hin => .eq_intro t hin
  | _, _, _, .use h hin' S p, hin =>
      Proof.Img.use h hin' (hinΓ' := hin) (fun i x hi hx => (S i x hi hx).toImg (hin.on hx))
        (p.toImg hin')
  | _, _, _, .and_elim1 p, hin => .and_elim1 (p.toImg hin)
  | _, _, _, .and_elim2 p, hin => .and_elim2 (p.toImg hin)
  | _, _, _, .imp_elim p q, hin => .imp_elim (p.toImg hin) (q.toImg hin)
  | _, _, _, .all_elim t p, hin => .all_elim t (p.toImg hin)
  | _, _, _, .eq_elim _ s t p q, hin => .eq_elim s t (p.toImg hin) (q.toImg hin)
  | _, _, _, .nu_elim ha p, hin => .nu_elim ha (p.toImg hin)
  | _, _, _, .goto_elim p, hin => .goto_elim (p.toImg (hin.base rfl))
  | _, _, _, .law hL p, hin => .law hL (p.toImg hin)

/-- ⭐⭐**A normal proof is a proof**, its hypotheses read on the tree (`Proof.Img`). -/
def Normal.Raw.toImg : {Γ : Ctx} → {H : List (Hyp σ)} → {φ : WFF σ Γ} → Normal.Raw σ Γ H φ →
    (hin : HypsIn H Γ) → Proof.Img σ Γ H φ hin
  | _, _, _, .ne p, hin => p.toImg hin
  | _, _, _, .top_intro, hin => .top_intro hin
  | _, _, _, .bot_elim hL φ p, hin => .bot_elim hL φ (p.toImg (hin.base hL))
  | Γ, _, _, .raa hL p, hin =>
      .raa (.bot_elim hL .bot (p.toImg ((hin.cons (Ctx.In.refl Γ)).base hL)))
  | _, _, _, .and_intro p q, hin => .and_intro (p.toImg hin) (q.toImg hin)
  | _, _, _, .or_intro1 ψ p, hin => .or_intro1 ψ (p.toImg hin)
  | _, _, _, .or_intro2 φ p, hin => .or_intro2 φ (p.toImg hin)
  | Γ, _, _, .or_elim p q r, hin =>
      .or_elim (p.toImg hin) (q.toImg (hin.cons (Ctx.In.refl Γ)))
        (r.toImg (hin.cons (Ctx.In.refl Γ)))
  | Γ, _, _, .imp_intro p, hin => .imp_intro (p.toImg (hin.cons (Ctx.In.refl Γ)))
  | _, _, _, .all_intro p, hin => .all_intro (p.toImg (hin.inc (Ctx.inc_addEntry _ _ _)))
  | _, _, _, .ex_intro t p, hin => .ex_intro t (p.toImg hin)
  | _, _, _, .ex_elim p q, hin =>
      .ex_elim (p.toImg hin)
        (q.toImg ((hin.inc (Ctx.inc_addEntry _ _ _)).cons (Ctx.In.refl _)))
  | _, _, _, .nu_intro p, hin => .nu_intro (p.toImg (hin.inc (Ctx.inc_nu _ _ _)))
  | _, _, _, .goto_intro p, hin => .goto_intro (p.toImg (hin.base rfl))
  | _, _, _, .opn_intro ho p, hin => .opn_intro ho (p.toImg (hin.inc (Ctx.inc_openW _ _ _)))
  | _, _, _, .opn_elim p q, hin =>
      .opn_elim (p.toImg hin)
        (q.toImg ((hin.inc (Ctx.inc_openW _ _ _)).cons (Ctx.In.refl _)))
  | _, _, _, .D_open hD hm p, hin => .D_open hD hm (p.toImg (hin.inc (Ctx.inc_nu _ _ _)))

end

/-! ## More hypotheses -/

mutual

/-- More hypotheses, for a neutral proof. -/
def Neutral.Raw.addHyps : {Γ : Ctx} → {H H' : List (Hyp σ)} → {φ : WFF σ Γ} → Neutral.Raw σ Γ H φ →
    (∀ x ∈ H, x ∈ H') → Neutral.Raw σ Γ H' φ
  | _, _, _, _, .ax hm h, hs => .ax (hs _ hm) h
  | _, _, _, _, .refl t, _ => .refl t
  | _, _, _, _, .use h hin S p, hs => .use h hin (fun i x hi hx => (S i x hi hx).addHyps hs) p
  | _, _, _, _, .and_elim1 p, hs => .and_elim1 (p.addHyps hs)
  | _, _, _, _, .and_elim2 p, hs => .and_elim2 (p.addHyps hs)
  | _, _, _, _, .imp_elim p q, hs => .imp_elim (p.addHyps hs) (q.addHyps hs)
  | _, _, _, _, .all_elim t p, hs => .all_elim t (p.addHyps hs)
  | _, _, _, _, .eq_elim hφ s t p q, hs => .eq_elim hφ s t (p.addHyps hs) (q.addHyps hs)
  | _, _, _, _, .nu_elim ha p, hs => .nu_elim ha (p.addHyps hs)
  | _, _, _, _, .goto_elim p, hs => .goto_elim (p.addHyps hs)
  | _, _, _, _, .law hL p, hs => .law hL (p.addHyps hs)

/-- More hypotheses, for a normal proof. -/
def Normal.Raw.addHyps : {Γ : Ctx} → {H H' : List (Hyp σ)} → {φ : WFF σ Γ} → Normal.Raw σ Γ H φ →
    (∀ x ∈ H, x ∈ H') → Normal.Raw σ Γ H' φ
  | _, _, _, _, .ne p, hs => .ne (p.addHyps hs)
  | _, _, _, _, .top_intro, _ => .top_intro
  | _, _, _, _, .bot_elim hL φ p, hs => .bot_elim hL φ (p.addHyps hs)
  | _, _, _, _, .raa hL p, hs => .raa hL (p.addHyps (List.cons_subset_cons _ hs))
  | _, _, _, _, .and_intro p q, hs => .and_intro (p.addHyps hs) (q.addHyps hs)
  | _, _, _, _, .or_intro1 ψ p, hs => .or_intro1 ψ (p.addHyps hs)
  | _, _, _, _, .or_intro2 φ p, hs => .or_intro2 φ (p.addHyps hs)
  | _, _, _, _, .or_elim p q r, hs =>
      .or_elim (p.addHyps hs) (q.addHyps (List.cons_subset_cons _ hs))
        (r.addHyps (List.cons_subset_cons _ hs))
  | _, _, _, _, .imp_intro p, hs => .imp_intro (p.addHyps (List.cons_subset_cons _ hs))
  | _, _, _, _, .all_intro p, hs => .all_intro (p.addHyps hs)
  | _, _, _, _, .ex_intro t p, hs => .ex_intro t (p.addHyps hs)
  | _, _, _, _, .ex_elim p q, hs =>
      .ex_elim (p.addHyps hs) (q.addHyps (List.cons_subset_cons _ hs))
  | _, _, _, _, .nu_intro p, hs => .nu_intro (p.addHyps hs)
  | _, _, _, _, .goto_intro p, hs => .goto_intro (p.addHyps hs)
  | _, _, _, _, .opn_intro ho p, hs => .opn_intro ho (p.addHyps hs)
  | _, _, _, _, .opn_elim p q, hs =>
      .opn_elim (p.addHyps hs) (q.addHyps (List.cons_subset_cons _ hs))
  | _, _, _, _, .D_open hD hm p, hs => .D_open hD hm (p.addHyps hs)

end

/-! ## Small rules -/

namespace Neutral.Raw

variable {Γ : Ctx} {H : List (Hyp σ)}

/-- Change a conclusion along an equation. -/
def cast {φ ψ : WFF σ Γ} (h : φ = ψ) (p : Neutral.Raw σ Γ H φ) : Neutral.Raw σ Γ H ψ := h ▸ p

/-- A hypothesis at the current context. -/
def hyp {φ : WFF σ Γ} (hm : ⟨Γ, φ⟩ ∈ H) : Neutral.Raw σ Γ H φ :=
  cast (WFF.wk_self (Ctx.Inc.refl Γ) φ) (.ax hm (Ctx.Inc.refl Γ))

/-- ⭐**Weakening** into a larger context, the hypotheses kept (`Proof.Img.weakTo`). -/
def weakTo {Γ' : Ctx} (h : Γ.Inc Γ') (hin : HypsIn H Γ) {φ : WFF σ Γ} (p : Neutral.Raw σ Γ H φ) :
    Neutral.Raw σ Γ' H (φ.wk h) :=
  .use h hin (fun _ _ hi hx => .ax (List.mem_of_getElem? hi) (Ctx.inc_on hx)) p

end Neutral.Raw

/-- Change a conclusion along an equation. -/
def Normal.Raw.cast {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} (h : φ = ψ)
    (p : Normal.Raw σ Γ H φ) : Normal.Raw σ Γ H ψ :=
  h ▸ p

/-! ## Substitution of neutral proofs for hypotheses -/

theorem Ctx.In.goto_back {C Γ : Ctx} {t : Pos} {ha : Γ.tree.Arrow Γ.focus t}
    (h : C.In (Γ.goto t ha)) : C.In Γ := ⟨h.tree, h.sd⟩

theorem Ctx.In.same_tree {C Γ Γ' : Ctx} (h : C.In Γ) (hL : Γ'.tree = Γ.tree) : C.In Γ' :=
  ⟨hL ▸ h.tree, h.sd.trans (Ctx.sd_of_tree hL).symm⟩

/-- ⭐**A neutral proof of a hypothesis wherever it is used**: at every context that includes the
    hypothesis's own and whose tree contains `C`'s, from `H`.  (As `Supply`, which reads the
    hypotheses at one context's tree; here every such context, for the places under binders.) -/
def NSupply (C : Ctx) (H : List (Hyp σ)) (x : Hyp σ) : Type :=
  ∀ (Δ : Ctx) (h : x.1.Inc Δ), C.In Δ → Neutral.Raw σ Δ H (x.2.wk h)

/-- ⭐**A neutral proof of each hypothesis of `E`**, from `H`, above `C`. -/
def NSubst (C : Ctx) (E H : List (Hyp σ)) : Type := ∀ x ∈ E, NSupply C H x

namespace NSupply

variable {C : Ctx} {H H' : List (Hyp σ)} {x : Hyp σ}

/-- A hypothesis, by itself. -/
def self (hx : x ∈ H) : NSupply C H x := fun _ h _ => .ax hx h

/-- ⭐**A neutral proof at the hypothesis's own context**, from hypotheses within it, weakened to
    each use (`Neutral.Raw.use`, the hypotheses themselves). -/
def ofLocal (E : List (Hyp σ)) (hin : HypsIn E x.1) (hs : ∀ y ∈ E, y ∈ H)
    (p : Neutral.Raw σ x.1 E x.2) : NSupply C H x := fun _ h _ =>
  .use h hin (fun _ y hi hy => .ax (hs y (List.mem_of_getElem? hi)) (Ctx.inc_on hy)) p

/-- More hypotheses. -/
def lift (s : NSupply C H x) (hs : ∀ y ∈ H, y ∈ H') : NSupply C H' x := fun Δ h hC =>
  (s Δ h hC).addHyps hs

end NSupply

namespace NSubst

variable {C : Ctx} {E H H' : List (Hyp σ)}

/-- Each hypothesis by itself. -/
def id (C : Ctx) (E : List (Hyp σ)) : NSubst C E E := fun _ hx => .self hx

/-- More hypotheses. -/
def lift (S : NSubst C E H) (hs : ∀ y ∈ H, y ∈ H') : NSubst C E H' := fun x hx =>
  (S x hx).lift hs

/-- ⭐**A new hypothesis, by itself** (deciding equality of hypotheses, as `Hyps.ImgD.cons`). -/
def cons (S : NSubst C E H) (x : Hyp σ) : NSubst C (x :: E) (x :: H) := fun y hy =>
  if e : y = x then e ▸ .self List.mem_cons_self else
    (S y ((List.mem_cons.mp hy).resolve_left e)).lift fun _ h => List.mem_cons_of_mem _ h

/-- ⭐**A proof for a new hypothesis**, the others as `S`. -/
def head {x : Hyp σ} (s : NSupply C H x) (S : NSubst C E H) : NSubst C (x :: E) H := fun y hy =>
  if e : y = x then e ▸ s else S y ((List.mem_cons.mp hy).resolve_left e)

end NSubst

mutual

/-- ⭐**Substitution of neutral proofs for hypotheses**, in a neutral proof: each hypothesis
    (`ax`) replaced by its proof at the occurrence's context.  A neutral head replaced by a neutral
    proof, so the result is neutral: plain structural recursion. -/
def Neutral.Raw.subst {C : Ctx} {H : List (Hyp σ)} : {Γ : Ctx} → {E : List (Hyp σ)} →
    {φ : WFF σ Γ} → Neutral.Raw σ Γ E φ → C.In Γ → NSubst C E H → Neutral.Raw σ Γ H φ
  | _, _, _, .ax hm h, hC, S => S _ hm _ h hC
  | _, _, _, .refl t, _, _ => .refl t
  | _, _, _, .use h hin S' p, hC, S =>
      .use h hin (fun i x hi hx => (S' i x hi hx).subst ⟨hC.tree, hC.sd⟩ S) p
  | _, _, _, .and_elim1 p, hC, S => .and_elim1 (p.subst hC S)
  | _, _, _, .and_elim2 p, hC, S => .and_elim2 (p.subst hC S)
  | _, _, _, .imp_elim p q, hC, S => .imp_elim (p.subst hC S) (q.subst hC S)
  | _, _, _, .all_elim t p, hC, S => .all_elim t (p.subst hC S)
  | _, _, _, .eq_elim hφ s t p q, hC, S => .eq_elim hφ s t (p.subst hC S) (q.subst hC S)
  | _, _, _, .nu_elim ha p, hC, S => .nu_elim ha (p.subst hC S)
  | _, _, _, .goto_elim p, hC, S => .goto_elim (p.subst hC.goto_back S)
  | _, _, _, .law hL p, hC, S => .law hL (p.subst hC S)

/-- ⭐⭐**Substitution of neutral proofs for hypotheses**, in a normal proof; a hypothesis a rule
    adds stands for itself (`NSubst.cons`). -/
def Normal.Raw.subst {C : Ctx} {H : List (Hyp σ)} : {Γ : Ctx} → {E : List (Hyp σ)} →
    {φ : WFF σ Γ} → Normal.Raw σ Γ E φ → C.In Γ → NSubst C E H → Normal.Raw σ Γ H φ
  | _, _, _, .ne p, hC, S => .ne (p.subst hC S)
  | _, _, _, .top_intro, _, _ => .top_intro
  | _, _, _, .bot_elim hL φ p, hC, S => .bot_elim hL φ (p.subst (hC.same_tree hL) S)
  | _, _, _, .raa hL p, hC, S => .raa hL (p.subst (hC.same_tree hL) (S.cons _))
  | _, _, _, .and_intro p q, hC, S => .and_intro (p.subst hC S) (q.subst hC S)
  | _, _, _, .or_intro1 ψ p, hC, S => .or_intro1 ψ (p.subst hC S)
  | _, _, _, .or_intro2 φ p, hC, S => .or_intro2 φ (p.subst hC S)
  | _, _, _, .or_elim p q r, hC, S =>
      .or_elim (p.subst hC S) (q.subst hC (S.cons _)) (r.subst hC (S.cons _))
  | _, _, _, .imp_intro p, hC, S => .imp_intro (p.subst hC (S.cons _))
  | _, _, _, .all_intro (T := T) (hT := hT) p, hC, S =>
      .all_intro (p.subst (hC.trans (Ctx.inc_addEntry _ T hT).in) S)
  | _, _, _, .ex_intro t p, hC, S => .ex_intro t (p.subst hC S)
  | _, _, _, .ex_elim (T := T) (hT := hT) p q, hC, S =>
      .ex_elim (p.subst hC S) (q.subst (hC.trans (Ctx.inc_addEntry _ T hT).in) (S.cons _))
  | _, _, _, .nu_intro (m := m) (hm := hm) p, hC, S =>
      .nu_intro (p.subst (hC.trans (Ctx.inc_nu _ m hm).in) S)
  | _, _, _, .goto_intro (t := t) (ha := ha) p, hC, S => .goto_intro (p.subst (hC.goto' t ha) S)
  | _, _, _, .opn_intro (y := y) (hy := hy) ho p, hC, S =>
      .opn_intro ho (p.subst (hC.trans (Ctx.inc_openW _ y hy).in) S)
  | _, _, _, .opn_elim (y := y) (hy := hy) p q, hC, S =>
      .opn_elim (p.subst hC S) (q.subst (hC.trans (Ctx.inc_openW _ y hy).in) (S.cons _))
  | _, _, _, .D_open hD hm p, hC, S => .D_open hD hm (p.subst (hC.trans (Ctx.inc_nu _ _ hm).in) S)

end

/-- ⭐**Discharge a hypothesis by a neutral proof of it.** -/
def Normal.Raw.discharge {C Γ : Ctx} {E : List (Hyp σ)} {x : Hyp σ} {φ : WFF σ Γ}
    (hC : C.In Γ) (s : NSupply C E x) (p : Normal.Raw σ Γ (x :: E) φ) : Normal.Raw σ Γ E φ :=
  p.subst hC ((NSubst.id C E).head s)

/-- ⭐**A hypothesis moved onto the tree** (`SeqND`'s `relocate`): `⟨Γ, φ⟩` used where its
    reading on `C`'s tree is. -/
def NSupply.relocate {C Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} (hx : Γ.In C)
    (hm : ⟨Γ.on C hx, φ.wk (Ctx.inc_on hx)⟩ ∈ H) : NSupply C H ⟨Γ, φ⟩ := fun Δ h hC =>
  have h' : (Γ.on C hx).Inc Δ := ⟨hC.tree, h.focus, (Ctx.sd_of_tree rfl).trans hC.sd⟩
  Neutral.Raw.cast (WFF.wk_wk (Ctx.inc_on hx) h' φ) (.ax hm h')

/-! ## Normal proofs over hypotheses at places of the tree -/

/-- ⭐⭐**Normal proofs**: normal raw proofs whose hypotheses are formulas at places of the
    conclusion's tree, as `Proof`. -/
abbrev Proof.Normal (σ : Signature) (Γ : Ctx) (H : List (HypAt σ Γ)) (φ : WFF σ Γ) : Type :=
  Normal.Raw σ Γ (H.map HypOn.toHyp) φ

/-- ⭐**A normal proof is a proof.** -/
abbrev Proof.Normal.toProof {Γ : Ctx} {H : List (HypAt σ Γ)} {φ : WFF σ Γ}
    (p : Proof.Normal σ Γ H φ) : Proof σ Γ H φ :=
  (Normal.Raw.toImg p (HypsIn.toHyp H)).toProof

/-! ## Examples -/

/-- `φ → φ`, normal. -/
example {Γ : Ctx} (φ : WFF σ Γ) : Proof.Normal σ Γ [] (φ.imp φ) :=
  .imp_intro (.ne (Neutral.Raw.hyp List.mem_cons_self))

/-- Excluded middle, normal: reductio, then introductions (von Plato and Siders' shape). -/
example {Γ : Ctx} (φ : WFF σ Γ) : Proof.Normal σ Γ [] (φ.or φ.neg) :=
  .raa rfl (.ne (.imp_elim (Neutral.Raw.hyp List.mem_cons_self)
    (.or_intro2 _ (.imp_intro (.ne (.imp_elim
      (Neutral.Raw.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      (.or_intro1 _ (.ne (Neutral.Raw.hyp List.mem_cons_self)))))))))

end V14
