import QML.QML_v14_Normal
import QML.QML_v14_SeqCut

/-!
# QML v14 — cut-free tree sequents into normal natural deduction

Plan §7.2q 3.  ⭐A cut-free derivation of `C ⊢ Δ ⇒ Θ` gives a **normal** proof of `⊥` at `C` from
`Δ` and the negations of `Θ` (`Der.Raw.toNormal`), rule by rule, as `QML_v14_SeqND`'s `toND`
(whose images cut every left rule's formula in through `use`):

* a left rule's new hypotheses are discharged by neutral proofs, eliminations on the principal
  hypothesis (`Normal.Raw.discharge`, the supplies `NSupply.ofOn`, `ofBase`, `ofLocal`); `∨L`,
  `∃L`, `◇⁰L` and `serial` are the general eliminations, the principal hypothesis their major
  premise;
* a right rule's formula `θ` is refuted: `¬θ` applied to `θ`'s introduction (`close`,
  `closeRead`), each premise formula by reductio (`posOn`, `posTree`); `∨R` takes reductio twice
  (no excluded middle);
* `⊥` at another place with the same tree comes over by reductio with nothing to discharge
  (`exfalsoAt`, ex falso on a normal premise), after an elimination whose conclusion is at its own
  place.

So reductio is applied only to immediate subformulas (instances included) of principal formulas,
to their readings on the tree, and to `⊥`.

⭐⭐**Normalisation** (`Proof.normalD`, `Proof.normal`): every proof has a normal proof, computably:
cut elimination (`Der.Raw.cutElimD`), the translation, then reductio on the conclusion.  So proofs
and normal proofs prove the same (`Proof.normal_iff`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Readings -/

namespace Neutral.Raw

variable {C : Ctx} {H : List (Hyp σ)}

/-- A neutral proof of one hypothesis, as another that is equal. -/
def reread {a b : Hyp σ} (e : a = b) (p : Neutral.Raw σ a.1 H a.2) : Neutral.Raw σ b.1 H b.2 :=
  e ▸ p

/-- ⭐**A hypothesis, at its reading.** -/
def readAx {x : Hyp σ} {Γ : Ctx} {φ : WFF σ Γ} (hm : x ∈ H) (r : Hyp.Reads C x ⟨Γ, φ⟩) :
    Neutral.Raw σ Γ H φ :=
  reread (a := x.on C r.hx) (b := ⟨Γ, φ⟩) r.eq (.ax hm (Ctx.inc_on r.hx))

end Neutral.Raw

namespace NSupply

variable {C : Ctx} {H : List (Hyp σ)}

/-- ⭐**A neutral proof at the hypothesis's reading on `C`'s tree**, weakened to each use. -/
def ofOn {Γ : Ctx} {φ : WFF σ Γ} (hx : Γ.In C) (hin : HypsIn H C)
    (q : Neutral.Raw σ (Γ.on C hx) H (φ.wk (Ctx.inc_on hx))) : NSupply C H ⟨Γ, φ⟩ :=
  fun Δ h hC =>
    have h' : (Γ.on C hx).Inc Δ := ⟨hC.tree, h.focus, (Ctx.sd_of_tree rfl).trans hC.sd⟩
    Neutral.Raw.cast (WFF.wk_wk (Ctx.inc_on hx) h' φ) (Neutral.Raw.weakTo h' (hin.base rfl) q)

/-- A neutral proof at a place with `C`'s tree, weakened to each use. -/
def ofBase {Γ : Ctx} {φ : WFF σ Γ} (hL : Γ.tree = C.tree) (hin : HypsIn H C)
    (q : Neutral.Raw σ Γ H φ) : NSupply C H ⟨Γ, φ⟩ := fun _ h _ =>
  Neutral.Raw.weakTo h (hin.base hL) q

end NSupply

namespace Normal.Raw

variable {C : Ctx} {H : List (Hyp σ)}

/-- ⭐**Ex falso at another place**: reductio with nothing to discharge. -/
def exfalsoAt {Γ Γ' : Ctx} (hL : Γ'.tree = Γ.tree) (φ : WFF σ Γ) (p : Normal.Raw σ Γ' H .bot) :
    Normal.Raw σ Γ H φ :=
  .raa hL (p.addHyps fun _ h => List.mem_cons_of_mem _ h)

/-- ⭐**A hypothesis moved onto the tree**: `⟨Γ, φ⟩` replaced by its reading on `C`'s tree. -/
def relocate {Γ : Ctx} {φ : WFF σ Γ} (hx : Γ.In C) (p : Normal.Raw σ C (⟨Γ, φ⟩ :: H) .bot) :
    Normal.Raw σ C (⟨Γ.on C hx, φ.wk (Ctx.inc_on hx)⟩ :: H) .bot :=
  p.subst (Ctx.In.refl C) (((NSubst.id C H).lift fun _ h => List.mem_cons_of_mem _ h).head
    (NSupply.relocate hx List.mem_cons_self))

/-- ⭐**Reductio, on the tree.** -/
def posOn {Γ : Ctx} {φ : WFF σ Γ} (hx : Γ.In C) (p : Normal.Raw σ C (⟨Γ, φ.neg⟩ :: H) .bot) :
    Normal.Raw σ (Γ.on C hx) H (φ.wk (Ctx.inc_on hx)) :=
  .raa (show C.tree = (Γ.on C hx).tree from rfl) (relocate hx p)

/-- Reductio, for a formula at a place with the sequent's tree. -/
def posTree {D : Ctx} {φ : WFF σ D} (hL : C.tree = D.tree)
    (p : Normal.Raw σ C (⟨D, φ.neg⟩ :: H) .bot) : Normal.Raw σ D H φ := .raa hL p

/-- A negated hypothesis, refuted on the tree. -/
def close {Γ : Ctx} {φ : WFF σ Γ} (hm : ⟨Γ, φ.neg⟩ ∈ H) (hx : Γ.In C)
    (p : Normal.Raw σ (Γ.on C hx) H (φ.wk (Ctx.inc_on hx))) : Normal.Raw σ C H .bot :=
  .bot_elim (Γ := C) (Γ' := Γ.on C hx) rfl .bot (.imp_elim (.ax hm (Ctx.inc_on hx)) p)

/-- ⭐**A negated hypothesis, refuted at its reading.** -/
def closeRead {x : Hyp σ} {Γ : Ctx} {φ : WFF σ Γ} (hm : x.neg ∈ H) (r : Hyp.Reads C x ⟨Γ, φ⟩)
    (p : Normal.Raw σ Γ H φ) : Normal.Raw σ C H .bot :=
  .bot_elim (Γ := C) (Γ' := Γ) r.tree .bot
    (.imp_elim (Neutral.Raw.reread (a := Hyp.neg (x.on C r.hx)) (b := Hyp.neg (σ := σ) ⟨Γ, φ⟩)
      (congrArg Hyp.neg r.eq) (.ax hm (Ctx.inc_on r.hx))) p)

end Normal.Raw

namespace Der.Raw

variable {C : Ctx} {Δ Θ : List (Hyp σ)}

/-- A right premise's new formula, first. -/
def reRN {a : Hyp σ} {χ : WFF σ C} (p : Normal.Raw σ C (Δ ++ (a :: Θ).map Hyp.neg) χ) :
    Normal.Raw σ C (a.neg :: (Δ ++ Θ.map Hyp.neg)) χ :=
  p.addHyps fun _ hy => mem_reR hy

def reR₂N {a b : Hyp σ} {χ : WFF σ C} (p : Normal.Raw σ C (Δ ++ (a :: b :: Θ).map Hyp.neg) χ) :
    Normal.Raw σ C (a.neg :: b.neg :: (Δ ++ Θ.map Hyp.neg)) χ :=
  p.addHyps fun y hy => by
    rcases List.mem_cons.mp (mem_reR (Θ := b :: Θ) hy) with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_reR h)

def reLRN {a b : Hyp σ} {χ : WFF σ C} (p : Normal.Raw σ C (a :: Δ ++ (b :: Θ).map Hyp.neg) χ) :
    Normal.Raw σ C (a :: b.neg :: (Δ ++ Θ.map Hyp.neg)) χ :=
  p.addHyps fun y hy => by
    rcases List.mem_cons.mp hy with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_reR h)

open Normal.Raw in
/-- ⭐⭐**Cut-free tree sequents into normal natural deduction**: `⊥` from the left and the
    negated right, normal. -/
def toNormal : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der.Raw σ false C Δ Θ → HypsIn Δ C →
    HypsIn Θ C → Normal.Raw σ C (Δ ++ Θ.map Hyp.neg) .bot
  | C, _, _, .ax (x := x) (y := y) _ hl hr e, _, _ =>
      .bot_elim (Γ := C) (Γ' := y.1.on C e.hy) rfl .bot
        (.imp_elim (.ax (memR hr) (Ctx.inc_on e.hy))
          (.ne (Neutral.Raw.reread (a := x.on C e.hx) (b := y.on C e.hy) e.eq
            (.ax (memL hl) (Ctx.inc_on e.hx)))))
  | C, _, _, .botL (Γ := Γ) hl, hΔ, _ =>
      .bot_elim (Γ := C) (Γ' := Γ.on C (hΔ _ hl)) rfl .bot (.ax (memL hl) (Ctx.inc_on (hΔ _ hl)))
  | _, _, _, .topR hr, _, hΘ => close (memR hr) (hΘ _ hr) .top_intro
  | C, Δ, Θ, .andL (Γ := Γ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hin := hypsIn hΔ hΘ
      have p := toNormal d (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hΔ)) hΘ
      discharge (Ctx.In.refl C) (NSupply.ofOn hx hin (.and_elim2 (.ax (memL h) (Ctx.inc_on hx))))
        (discharge (Ctx.In.refl C) (NSupply.ofOn hx (hin.cons hx)
          (.and_elim1 (.ax (List.mem_cons_of_mem _ (memL h)) (Ctx.inc_on hx)))) p)
  | C, Δ, Θ, .andR (Γ := Γ) h d₁ d₂, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      close (memR h) hx (.and_intro
        (posOn hx (reRN (toNormal d₁ hΔ (HypsIn.cons (hx := hx) hΘ))))
        (posOn hx (reRN (toNormal d₂ hΔ (HypsIn.cons (hx := hx) hΘ)))))
  | C, Δ, Θ, .orL (Γ := Γ) h d₁ d₂, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      exfalsoAt (Γ := C) (Γ' := Γ.on C hx) rfl .bot (.or_elim (.ax (memL h) (Ctx.inc_on hx))
        (exfalsoAt (Γ := Γ.on C hx) (Γ' := C) rfl .bot
          (relocate hx (toNormal d₁ (HypsIn.cons (hx := hx) hΔ) hΘ)))
        (exfalsoAt (Γ := Γ.on C hx) (Γ' := C) rfl .bot
          (relocate hx (toNormal d₂ (HypsIn.cons (hx := hx) hΔ) hΘ))))
  | C, Δ, Θ, .orR (Γ := Γ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have p := reR₂N (toNormal d hΔ (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hΘ)))
      have r := close (List.mem_cons_of_mem _ (memR h)) hx (.or_intro1 _ (posOn hx p))
      close (memR h) hx (.or_intro2 _ (posOn hx r))
  | C, Δ, Θ, .impL (Γ := Γ) h d₁ d₂, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hin := hypsIn hΔ hΘ
      have a := posOn hx (reRN (toNormal d₁ hΔ (HypsIn.cons (hx := hx) hΘ)))
      discharge (Ctx.In.refl C) (NSupply.ofOn hx hin (.imp_elim (.ax (memL h) (Ctx.inc_on hx)) a))
        (toNormal d₂ (HypsIn.cons (hx := hx) hΔ) hΘ)
  | C, Δ, Θ, .impR (Γ := Γ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have p := reLRN (toNormal d (HypsIn.cons (hx := hx) hΔ) (HypsIn.cons (hx := hx) hΘ))
      have p₁ := relocate hx p
      close (memR h) hx (.imp_intro (posOn hx (p₁.addHyps fun _ hy => mem_swap hy)))
  | C, Δ, Θ, .allL h r t d, hΔ, hΘ =>
      discharge (Ctx.In.refl C)
        (NSupply.ofBase r.tree (hypsIn hΔ hΘ) (.all_elim t (Neutral.Raw.readAx (memL h) r)))
        (toNormal d (HypsIn.cons (hx := r.in) hΔ) hΘ)
  | C, Δ, Θ, .allR (Γ := Γ) (T := T) (hT := hT) h r d, hΔ, hΘ =>
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      have p := reRN (toNormal d (HypsIn.mono hΔ hC) ((hΘ.mono hC).cons (Ctx.In.refl _)))
      closeRead (memR h) r (.all_intro (posTree rfl p))
  | C, Δ, Θ, .exL (Γ := Γ) (T := T) (hT := hT) h r d, hΔ, hΘ =>
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      exfalsoAt (Γ := C) (Γ' := Γ) r.tree .bot (.ex_elim (Neutral.Raw.readAx (memL h) r)
        (toNormal d (HypsIn.cons (hx := (Ctx.In.refl _)) (HypsIn.mono hΔ hC))
          (HypsIn.mono hΘ hC)))
  | C, Δ, Θ, .exR h r t d, hΔ, hΘ =>
      have p := reRN (toNormal d hΔ (HypsIn.cons (hx := r.in) hΘ))
      closeRead (memR h) r (.ex_intro t (posTree r.tree.symm p))
  | C, Δ, Θ, .refl (Γ := Γ) hx t d, hΔ, hΘ =>
      discharge (Ctx.In.refl C)
        (NSupply.ofLocal [] (fun _ h => by cases h) (fun _ h => by cases h) (.refl t))
        (toNormal d (HypsIn.cons (hx := (Ctx.on_in Γ C hx)) hΔ) hΘ)
  | C, Δ, Θ, .repl hφ s t he ha re ra d, hΔ, hΘ =>
      discharge (Ctx.In.refl C)
        (NSupply.ofBase re.tree (hypsIn hΔ hΘ) (.eq_elim hφ s t
          (Neutral.Raw.readAx (memL he) re) (.ne (Neutral.Raw.readAx (memL ha) ra))))
        (toNormal d (HypsIn.cons (hx := re.in) hΔ) hΘ)
  | C, Δ, Θ, .nuR (Γ := Γ) (m := m) (hm := hm) h r d, hΔ, hΘ =>
      have hC : C.In (Γ.nu m hm) := Ctx.in_nu r.tree m hm
      have p := reRN (toNormal d (HypsIn.mono hΔ hC) ((hΘ.mono hC).cons (Ctx.In.refl _)))
      closeRead (memR h) r (.nu_intro (posTree rfl p))
  | C, Δ, Θ, .nuL h r ha d, hΔ, hΘ =>
      discharge (Ctx.In.refl C)
        (NSupply.ofBase r.tree (hypsIn hΔ hΘ) (.nu_elim ha (Neutral.Raw.readAx (memL h) r)))
        (toNormal d (HypsIn.cons (hx := r.in) hΔ) hΘ)
  | C, Δ, Θ, .gotoL (Γ := Γ) (t := t) (ha := ha) (φ := φ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hd : (Γ.goto t ha).In C := Ctx.goto_in hx t ha
      discharge (x := ⟨Γ.goto t ha, φ⟩) (Ctx.In.refl C)
        (NSupply.ofLocal [⟨Γ, .goto t ha φ⟩] (Proof.Raw.in_one ⟨Tree.Le.refl _, rfl⟩)
          (fun y hm => by rw [List.mem_singleton.mp hm]; exact memL h)
          (.goto_elim (Neutral.Raw.hyp (List.mem_singleton_self _))))
        (toNormal d (HypsIn.cons (hx := hd) hΔ) hΘ)
  | C, Δ, Θ, .gotoR (Γ := Γ) (t := t) (ha := ha) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have hd : (Γ.goto t ha).In C := Ctx.goto_in hx t ha
      close (memR h) hx (.goto_intro (posOn hd (reRN (toNormal d hΔ (HypsIn.cons (hx := hd) hΘ)))))
  | C, Δ, Θ, .opnL (Γ := Γ) (y := y) (hy := hy) h r d, hΔ, hΘ =>
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      exfalsoAt (Γ := C) (Γ' := Γ) r.tree .bot (.opn_elim (Neutral.Raw.readAx (memL h) r)
        (toNormal d (HypsIn.cons (hx := (Ctx.In.refl _)) (HypsIn.mono hΔ hC))
          (HypsIn.mono hΘ hC)))
  | C, Δ, Θ, .opnR (Γ := Γ) (y := y) (hy := hy) h r ho d, hΔ, hΘ =>
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      have p := reRN (toNormal d (HypsIn.mono hΔ hC) ((hΘ.mono hC).cons (Ctx.In.refl _)))
      closeRead (memR h) r (.opn_intro ho (posTree rfl p))
  | C, Δ, Θ, .serial hD hp d, hΔ, hΘ =>
      have hC : C.In (C.nu _ hp) := (C.inc_nu _ hp).in
      .D_open hD hp (toNormal d (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC))
  | C, Δ, Θ, .law (Γ := Γ) hx hL d₁ d₂, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      have hx' := Ctx.on_in Γ C hx
      have q := toNormal d₂ (HypsIn.cons (hx := hx') hΔ) hΘ
      have a := posOn hx' (reRN (toNormal d₁ hΔ (HypsIn.cons (hx := hx') hΘ)))
      discharge (Ctx.In.refl C) (NSupply.ofBase (Γ := Γ.on C hx) rfl hin
        (.law hL (Normal.Raw.cast (WFF.wk_self _ _) a))) q
  | _, _, _, .cut hk _ _ _, _, _ => nomatch hk

end Der.Raw

/-! ## Every proof has a normal one -/

theorem Der.Raw.mem_neg_last {H : List (Hyp σ)} {a y : Hyp σ} (hy : y ∈ H ++ [a].map Hyp.neg) :
    y ∈ a.neg :: H := by
  rcases List.mem_append.mp hy with h | h
  · exact List.mem_cons_of_mem _ h
  · rw [List.map_cons, List.map_nil, List.mem_singleton] at h
    rw [h]
    exact List.mem_cons_self

/-- ⭐⭐**Normalisation, raw**: a proof whose hypotheses lie within its tree has a normal proof,
    computably: cut elimination (`Der.Raw.cutElimD`), the translation (`Der.Raw.toNormal`), then
    reductio on the conclusion. -/
def Proof.Raw.normalD {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} (p : Proof.Raw σ Γ H φ)
    (hH : HypsIn H Γ) : Normal.Raw σ Γ H φ :=
  have hφ := Proof.Raw.in_one (x := ⟨Γ, φ⟩) (Ctx.In.refl Γ)
  .raa rfl ((Der.Raw.toNormal (Der.Raw.cutElimD (p.toDerD hH) hH hφ) hH hφ).addHyps
    fun _ hy => Der.Raw.mem_neg_last hy)

/-- ⭐⭐**Normalisation**: every proof has a normal proof, computably. -/
def Proof.normalD {Γ : Ctx} {H : List (HypAt σ Γ)} {φ : WFF σ Γ} (p : Proof σ Γ H φ) :
    Proof.Normal σ Γ H φ :=
  Proof.Raw.normalD p (HypsIn.toHyp H)

/-- ⭐⭐**Every proof has a normal proof.** -/
theorem Proof.normal {Γ : Ctx} {H : List (HypAt σ Γ)} {φ : WFF σ Γ} (p : Proof σ Γ H φ) :
    Nonempty (Proof.Normal σ Γ H φ) :=
  ⟨p.normalD⟩

/-- ⭐**Proofs and normal proofs prove the same.** -/
theorem Proof.normal_iff {Γ : Ctx} {H : List (HypAt σ Γ)} {φ : WFF σ Γ} :
    Nonempty (Proof.Normal σ Γ H φ) ↔ Nonempty (Proof σ Γ H φ) :=
  ⟨fun ⟨p⟩ => ⟨p.toProof⟩, fun ⟨p⟩ => p.normal⟩

end V14
