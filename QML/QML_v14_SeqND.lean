import QML.QML_v14_Seq
import QML.QML_v14_Leibniz

/-!
# QML v14 — tree sequents into natural deduction

As V13's `QML_v13_SeqND`.  ⭐A derivation of `C ⊢ Δ ⇒ Θ` gives an ND proof of `⊥` at `C` from `Δ`
and the negations of `Θ` (`Der.Raw.toND`), so tree sequents are sound (`QML_v14_SeqSound`).  The
translation is nearly rule for rule: each formula is read on the sequent's tree, where `⊥` is
global; a right rule's premise gives its formula by reductio there (`Proof.Raw.posOn`), and a left
rule's new formula is cut in through `use` (`Proof.Raw.discharge`).  A rule acting on a reading
(`Hyp.Reads`) has its hypothesis there by transport (`Proof.Raw.reread`), and its new hypothesis is
at
a place with the sequent's tree, so on the tree by weakening (`Proof.Raw.weakTo`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Places with the sequent's tree -/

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

theorem Ctx.in_addEntry {Γ C : Ctx} (hL : Γ.tree = C.tree) (T : Ty) (hT : Γ.toView.WfTy T) :
    C.In (Γ.addEntry T hT) := (Ctx.In.of_tree hL).trans (Γ.inc_addEntry T hT).in

theorem Ctx.in_nu {Γ C : Ctx} (hL : Γ.tree = C.tree) (m : Pos) (hm : Γ.tree.Has m) :
    C.In (Γ.nu m hm) := (Ctx.In.of_tree hL).trans (Γ.inc_nu m hm).in

theorem Ctx.in_openW {Γ C : Ctx} (hL : Γ.tree = C.tree) (y : Addr) (hy : ∃ X, Γ.tree.Wit y X) :
    C.In (Γ.openW y hy) := (Ctx.In.of_tree hL).trans (Γ.inc_openW y hy).in

theorem Ctx.goto_in {Γ C : Ctx} (hx : Γ.In C) (t : Pos) (ha : Γ.tree.Arrow Γ.focus t) :
    (Γ.goto t ha).In C := ⟨hx.tree, hx.sd⟩

namespace Proof.Raw

variable {C : Ctx} {H : List (Hyp σ)}

/-- ⭐**A proof of one hypothesis, as another that is equal.** -/
def reread {a b : Hyp σ} (e : a = b) (p : Proof.Raw σ a.1 H a.2) : Proof.Raw σ b.1 H b.2 := e ▸ p

/-- ⭐**A proof at `Γ` from hypotheses at `Γ`, read on the tree of `C`.** -/
def useOn {Γ : Ctx} (hx : Γ.In C) (E : List (Hyp σ)) (hE : HypsIn E Γ)
    (S : ∀ y ∈ E, ∀ hy : y.1.In C, Proof.Raw σ (y.1.on C hy) H (y.2.wk (Ctx.inc_on hy)))
    {χ : WFF σ Γ} (P : Proof.Raw σ Γ E χ) : Proof.Raw σ (Γ.on C hx) H (χ.wk (Ctx.inc_on hx)) :=
  .use (Ctx.inc_on hx) hE (fun _ y hi hy => S y (List.mem_of_getElem? hi) ⟨hy.tree, hy.sd⟩) P

/-- ⭐**Cut in a new hypothesis**, proved where it is read on the tree. -/
def discharge (x : Hyp σ) (hin : HypsIn (x :: H) C)
    (q : ∀ hx : x.1.In C, Proof.Raw σ (x.1.on C hx) H (x.2.wk (Ctx.inc_on hx)))
    (p : Proof.Raw σ C (x :: H) .bot) : Proof.Raw σ C H .bot := by
  refine Proof.Raw.cast (WFF.wk_self _ _) (.use (Ctx.Inc.refl C) hin (fun i y hi hy => ?_) p)
  cases i with
  | zero =>
      obtain rfl : x = y := Option.some.inj hi
      exact q hy
  | succ i => exact .ax (List.mem_of_getElem? (show H[i]? = some y from hi)) (Ctx.inc_on hy)

/-- A new hypothesis at a place with the sequent's tree, cut in. -/
def dischargeBase {Γ : Ctx} {φ : WFF σ Γ} (hL : Γ.tree = C.tree) (hin : HypsIn H C)
    (q : Proof.Raw σ Γ H φ) (p : Proof.Raw σ C (⟨Γ, φ⟩ :: H) .bot) : Proof.Raw σ C H .bot :=
  discharge ⟨Γ, φ⟩ (HypsIn.cons (hx := (Ctx.In.of_tree hL.symm)) hin)
    (fun hy => weakTo (Ctx.inc_on hy) (hin.base hL) q) p

/-- A hypothesis moved onto the tree. -/
def relocate {Γ : Ctx} {φ : WFF σ Γ} (hx : Γ.In C) (hin : HypsIn H C)
    (p : Proof.Raw σ C (⟨Γ, φ⟩ :: H) .bot) :
    Proof.Raw σ C (⟨Γ.on C hx, φ.wk (Ctx.inc_on hx)⟩ :: H) .bot := by
  refine discharge ⟨Γ, φ⟩ (fun y hy => ?_) (fun _ => Proof.Raw.hyp (List.mem_cons_self))
    (p.addHyps fun y hy => ?_)
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Ctx.on_in Γ C hx
    · exact hin y hy
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)

/-- ⭐**Reductio, on the tree.** -/
def posOn {Γ : Ctx} {φ : WFF σ Γ} (hx : Γ.In C) (hin : HypsIn H C)
    (p : Proof.Raw σ C (⟨Γ, φ.neg⟩ :: H) .bot) : Proof.Raw σ (Γ.on C hx) H (φ.wk (Ctx.inc_on hx)) :=
  raa (.bot_elim (Γ := Γ.on C hx) (Γ' := C) rfl .bot (relocate hx hin p))

/-- Reductio, for a formula at a place with the sequent's tree. -/
def posTree {D : Ctx} {φ : WFF σ D} (hL : C.tree = D.tree)
    (p : Proof.Raw σ C (⟨D, φ.neg⟩ :: H) .bot) :
    Proof.Raw σ D H φ := raa (.bot_elim (Γ := D) (Γ' := C) hL .bot p)

/-- A negated hypothesis, refuted on the tree. -/
def close {Γ : Ctx} {φ : WFF σ Γ} (hm : ⟨Γ, φ.neg⟩ ∈ H) (hx : Γ.In C)
    (p : Proof.Raw σ (Γ.on C hx) H (φ.wk (Ctx.inc_on hx))) : Proof.Raw σ C H .bot :=
  .bot_elim (Γ := C) (Γ' := Γ.on C hx) rfl .bot (.imp_elim (.ax hm (Ctx.inc_on hx)) p)

/-- `useOn` from one hypothesis. -/
def useOn1 {Γ : Ctx} (hx : Γ.In C) (x : Hyp σ) (hxΓ : x.1.In Γ)
    (q : ∀ hy : x.1.In C, Proof.Raw σ (x.1.on C hy) H (x.2.wk (Ctx.inc_on hy)))
    {χ : WFF σ Γ} (P : Proof.Raw σ Γ [x] χ) : Proof.Raw σ (Γ.on C hx) H (χ.wk (Ctx.inc_on hx)) := by
  refine useOn hx [x] (fun y hy => ?_) (fun y hm hy => ?_) P
  · rw [List.mem_singleton.mp hy]; exact hxΓ
  · obtain rfl := List.mem_singleton.mp hm
    exact q hy

/-- `useOn` from hypotheses of the list. -/
def useOnSub {Γ : Ctx} (hx : Γ.In C) (E : List (Hyp σ)) (hE : HypsIn E Γ)
    (hs : ∀ y ∈ E, y ∈ H) {χ : WFF σ Γ} (P : Proof.Raw σ Γ E χ) :
    Proof.Raw σ (Γ.on C hx) H (χ.wk (Ctx.inc_on hx)) :=
  useOn hx E hE (fun y hm hy => .ax (hs y hm) (Ctx.inc_on hy)) P

theorem in_one {Γ : Ctx} {x : Hyp σ} (h : x.1.In Γ) : HypsIn [x] Γ := fun y hy => by
  rw [List.mem_singleton.mp hy]; exact h

/-- ⭐**A hypothesis, at its reading.** -/
def readAx {x : Hyp σ} {Γ : Ctx} {φ : WFF σ Γ} (hm : x ∈ H) (r : Hyp.Reads C x ⟨Γ, φ⟩) :
    Proof.Raw σ Γ H φ :=
  reread (a := x.on C r.hx) (b := ⟨Γ, φ⟩) r.eq (.ax hm (Ctx.inc_on r.hx))

/-- ⭐**A negated hypothesis, refuted at its reading.** -/
def closeRead {x : Hyp σ} {Γ : Ctx} {φ : WFF σ Γ} (hm : x.neg ∈ H) (r : Hyp.Reads C x ⟨Γ, φ⟩)
    (p : Proof.Raw σ Γ H φ) : Proof.Raw σ C H .bot :=
  .bot_elim (Γ := C) (Γ' := Γ) r.tree .bot
    (.imp_elim (reread (a := Hyp.neg (x.on C r.hx)) (b := Hyp.neg (σ := σ) ⟨Γ, φ⟩)
      (congrArg Hyp.neg r.eq) (.ax hm (Ctx.inc_on r.hx))) p)

end Proof.Raw

namespace Der.Raw

variable {C : Ctx} {Δ Θ : List (Hyp σ)}

theorem memL {x : Hyp σ} (h : x ∈ Δ) : x ∈ Δ ++ Θ.map Hyp.neg := List.mem_append_left _ h

theorem memR {x : Hyp σ} (h : x ∈ Θ) : x.neg ∈ Δ ++ Θ.map Hyp.neg :=
  List.mem_append_right _ (List.mem_map_of_mem h)

theorem hypsIn (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) : HypsIn (Δ ++ Θ.map Hyp.neg) C :=
  fun x hx => (List.mem_append.mp hx).elim (hΔ x) fun hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hΘ y hy

theorem mem_swap {α : Type*} {a b y : α} {l : List α} (h : y ∈ a :: b :: l) : y ∈ b :: a :: l := by
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem mem_reR {a y : Hyp σ} (hy : y ∈ Δ ++ (a :: Θ).map Hyp.neg) :
    y ∈ a.neg :: (Δ ++ Θ.map Hyp.neg) := by
  rcases List.mem_append.mp hy with h | h
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  rw [List.map_cons] at h
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ h)

/-- A right premise's new formula, first. -/
def reR {a : Hyp σ} {χ : WFF σ C} (p : Proof.Raw σ C (Δ ++ (a :: Θ).map Hyp.neg) χ) :
    Proof.Raw σ C (a.neg :: (Δ ++ Θ.map Hyp.neg)) χ :=
  p.addHyps fun _ hy => mem_reR hy

def reR₂ {a b : Hyp σ} {χ : WFF σ C} (p : Proof.Raw σ C (Δ ++ (a :: b :: Θ).map Hyp.neg) χ) :
    Proof.Raw σ C (a.neg :: b.neg :: (Δ ++ Θ.map Hyp.neg)) χ :=
  p.addHyps fun y hy => by
    rcases List.mem_cons.mp (mem_reR (Θ := b :: Θ) hy) with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_reR h)

def reLR {a b : Hyp σ} {χ : WFF σ C} (p : Proof.Raw σ C (a :: Δ ++ (b :: Θ).map Hyp.neg) χ) :
    Proof.Raw σ C (a :: b.neg :: (Δ ++ Θ.map Hyp.neg)) χ :=
  p.addHyps fun y hy => by
    rcases List.mem_cons.mp hy with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_reR h)

open Proof.Raw in
/-- ⭐**Tree sequents into natural deduction**: `⊥` from the left and the negated right. -/
def toND {k : Bool} : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der.Raw σ k C Δ Θ → HypsIn Δ C →
    HypsIn Θ C → Proof.Raw σ C (Δ ++ Θ.map Hyp.neg) .bot
  | C, _, _, .ax (x := x) (y := y) _ hl hr e, _, _ =>
      .bot_elim (Γ := C) (Γ' := y.1.on C e.hy) rfl .bot
        (.imp_elim (.ax (memR hr) (Ctx.inc_on e.hy))
          (reread (a := x.on C e.hx) (b := y.on C e.hy) e.eq (.ax (memL hl) (Ctx.inc_on e.hx))))
  | C, _, _, .botL (Γ := Γ) hl, hΔ, _ =>
      .bot_elim (Γ := C) (Γ' := Γ.on C (hΔ _ hl)) rfl .bot (.ax (memL hl) (Ctx.inc_on (hΔ _ hl)))
  | _, _, _, .topR hr, _, hΘ => close (memR hr) (hΘ _ hr) .top_intro
  | C, Δ, Θ, .andL (Γ := Γ) (φ := φ) (ψ := ψ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hin := hypsIn hΔ hΘ
      have p := toND d (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hΔ)) hΘ
      discharge ⟨Γ, ψ⟩ (hin.cons hx)
        (fun hy => useOnSub hy [⟨Γ, φ.and ψ⟩] (in_one (Ctx.In.refl Γ))
          (fun y hm => by rw [List.mem_singleton.mp hm]; exact memL h)
          (.and_elim2 (Proof.Raw.hyp (List.mem_singleton_self _))))
        (discharge ⟨Γ, φ⟩ (HypsIn.cons (hx := hx) (hin.cons hx))
          (fun hy => useOnSub hy [⟨Γ, φ.and ψ⟩] (in_one (Ctx.In.refl Γ))
            (fun y hm => by rw [List.mem_singleton.mp hm]; exact List.mem_cons_of_mem _ (memL h))
            (.and_elim1 (Proof.Raw.hyp (List.mem_singleton_self _)))) p)
  | C, Δ, Θ, .andR (Γ := Γ) h d₁ d₂, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have hin := hypsIn hΔ hΘ
      close (memR h) hx (.and_intro
        (posOn hx hin (reR (toND d₁ hΔ (HypsIn.cons (hx := hx) hΘ))))
        (posOn hx hin (reR (toND d₂ hΔ (HypsIn.cons (hx := hx) hΘ)))))
  | C, Δ, Θ, .orL (Γ := Γ) h d₁ d₂, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hin := hypsIn hΔ hΘ
      .bot_elim (Γ := C) (Γ' := Γ.on C hx) rfl .bot (.or_elim (.ax (memL h) (Ctx.inc_on hx))
        (.bot_elim (Γ := Γ.on C hx) (Γ' := C) rfl .bot
          (relocate hx hin (toND d₁ (HypsIn.cons (hx := hx) hΔ) hΘ)))
        (.bot_elim (Γ := Γ.on C hx) (Γ' := C) rfl .bot
          (relocate hx hin (toND d₂ (HypsIn.cons (hx := hx) hΔ) hΘ))))
  | C, Δ, Θ, .orR (Γ := Γ) (φ := φ) (ψ := ψ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have hin := hypsIn hΔ hΘ
      have p := reR₂ (toND d hΔ (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hΘ)))
      have p₁ := relocate hx (hin.cons hx) p
      have p₂ := relocate hx (HypsIn.cons (hx := (Ctx.on_in Γ C hx)) hin)
        (p₁.addHyps fun _ hy => mem_swap hy)
      close (memR h) hx (.or_elim (.lem _) (.or_intro1 _ (Proof.Raw.hyp List.mem_cons_self))
        (.or_elim (.lem _) (.or_intro2 _ (Proof.Raw.hyp List.mem_cons_self))
          (.bot_elim (Γ := Γ.on C hx) (Γ' := C) rfl _ p₂)))
  | C, Δ, Θ, .impL (Γ := Γ) (ψ := ψ) h d₁ d₂, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hin := hypsIn hΔ hΘ
      have a := posOn hx hin (reR (toND d₁ hΔ (HypsIn.cons (hx := hx) hΘ)))
      discharge ⟨Γ, ψ⟩ (hin.cons hx) (fun _ => .imp_elim (.ax (memL h) (Ctx.inc_on hx)) a)
        (toND d₂ (HypsIn.cons (hx := hx) hΔ) hΘ)
  | C, Δ, Θ, .impR (Γ := Γ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have hin := hypsIn hΔ hΘ
      have p := reLR (toND d (HypsIn.cons (hx := hx) hΔ) (HypsIn.cons (hx := hx) hΘ))
      have p₁ := relocate hx (hin.cons hx) p
      close (memR h) hx (.imp_intro (posOn hx (HypsIn.cons (hx := (Ctx.on_in Γ C hx)) hin)
        (p₁.addHyps fun _ hy => mem_swap hy)))
  | C, Δ, Θ, .allL h r t d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      dischargeBase r.tree hin (.all_elim t (readAx (memL h) r))
        (toND d (HypsIn.cons (hx := r.in) hΔ) hΘ)
  | C, Δ, Θ, .allR (Γ := Γ) (T := T) (hT := hT) h r d, hΔ, hΘ =>
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      have p := reR (toND d (HypsIn.mono hΔ hC) ((hΘ.mono hC).cons (Ctx.In.refl _)))
      closeRead (memR h) r (.all_intro ((Proof.Raw.instEta_iff _ _).1 (posTree rfl p)))
  | C, Δ, Θ, .exL (Γ := Γ) (T := T) (hT := hT) h r d, hΔ, hΘ =>
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      have q := toND d (HypsIn.cons (hx := (Ctx.In.refl _)) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
      .bot_elim (Γ := C) (Γ' := Γ) r.tree .bot (.ex_elim (readAx (memL h) r)
        (.imp_elim (Proof.Raw.lift (.imp_intro q))
          ((Proof.Raw.instEta_iff _ _).2 (Proof.Raw.hyp List.mem_cons_self))))
  | C, Δ, Θ, .exR h r t d, hΔ, hΘ =>
      have p := reR (toND d hΔ (HypsIn.cons (hx := r.in) hΘ))
      closeRead (memR h) r (.ex_intro t (posTree r.tree.symm p))
  | C, Δ, Θ, .refl (Γ := Γ) hx t d, hΔ, hΘ =>
      discharge ⟨Γ.on C hx, .eq t t⟩ (HypsIn.cons (hx := (Ctx.on_in Γ C hx)) (hypsIn hΔ hΘ))
        (fun hy => useOnSub hy [] (fun _ h => by cases h) (fun _ h => by cases h) (.eq_intro t))
        (toND d (HypsIn.cons (hx := (Ctx.on_in Γ C hx)) hΔ) hΘ)
  | C, Δ, Θ, .repl (φ := φ) _ s t he ha re ra d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      dischargeBase re.tree hin
        (.eq_elim (φ := φ) s t (readAx (memL he) re) (readAx (memL ha) ra))
        (toND d (HypsIn.cons (hx := re.in) hΔ) hΘ)
  | C, Δ, Θ, .nuR (Γ := Γ) (m := m) (hm := hm) h r d, hΔ, hΘ =>
      have hC : C.In (Γ.nu m hm) := Ctx.in_nu r.tree m hm
      have p := reR (toND d (HypsIn.mono hΔ hC) ((hΘ.mono hC).cons (Ctx.In.refl _)))
      closeRead (memR h) r (.nu_intro (posTree rfl p))
  | C, Δ, Θ, .nuL h r ha d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      dischargeBase r.tree hin (.nu_elim ha (readAx (memL h) r))
        (toND d (HypsIn.cons (hx := r.in) hΔ) hΘ)
  | C, Δ, Θ, .gotoL (Γ := Γ) (t := t) (ha := ha) (φ := φ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hd : (Γ.goto t ha).In C := Ctx.goto_in hx t ha
      discharge ⟨Γ.goto t ha, φ⟩ (HypsIn.cons (hx := hd) (hypsIn hΔ hΘ))
        (fun hy => useOnSub hy [⟨Γ, .goto t ha φ⟩] (in_one ⟨Tree.Le.refl _, rfl⟩)
          (fun y hm => by rw [List.mem_singleton.mp hm]; exact memL h)
          (.goto_elim (Proof.Raw.hyp (List.mem_singleton_self _))))
        (toND d (HypsIn.cons (hx := hd) hΔ) hΘ)
  | C, Δ, Θ, .gotoR (Γ := Γ) (t := t) (ha := ha) (φ := φ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have hd : (Γ.goto t ha).In C := Ctx.goto_in hx t ha
      have a := posOn hd (hypsIn hΔ hΘ) (reR (toND d hΔ (HypsIn.cons (hx := hd) hΘ)))
      close (memR h) hx (useOn1 hx ⟨Γ.goto t ha, φ⟩ ⟨Tree.Le.refl _, rfl⟩ (fun _ => a)
        (.goto_intro (Proof.Raw.hyp (List.mem_singleton_self _))))
  | C, Δ, Θ, .opnL (Γ := Γ) (y := y) (hy := hy) h r d, hΔ, hΘ =>
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      .bot_elim (Γ := C) (Γ' := Γ) r.tree .bot (.opn_elim (readAx (memL h) r)
        (toND d (HypsIn.cons (hx := (Ctx.In.refl _)) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)))
  | C, Δ, Θ, .opnR (Γ := Γ) (y := y) (hy := hy) h r ho d, hΔ, hΘ =>
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      have p := reR (toND d (HypsIn.mono hΔ hC) ((hΘ.mono hC).cons (Ctx.In.refl _)))
      closeRead (memR h) r (.opn_intro ho (posTree rfl p))
  | C, Δ, Θ, .serial hD hp d, hΔ, hΘ =>
      have hC : C.In (C.nu _ hp) := (C.inc_nu _ hp).in
      .D_open hD hp (toND d (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC))
  | C, Δ, Θ, .law (Γ := Γ) hx hL d₁ d₂, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      have hx' := Ctx.on_in Γ C hx
      discharge _ (HypsIn.cons (hx := hx') hin)
        (fun _ => Proof.Raw.cast (WFF.wk_self _ _).symm (.law hL (Proof.Raw.cast (WFF.wk_self _ _)
          (posOn hx' hin (reR (toND d₁ hΔ (HypsIn.cons (hx := hx') hΘ)))))))
        (toND d₂ (HypsIn.cons (hx := hx') hΔ) hΘ)
  | C, Δ, Θ, .cut (Γ := Γ) _ hx d₁ d₂, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      have hx' := Ctx.on_in Γ C hx
      discharge _ (HypsIn.cons (hx := hx') hin)
        (fun _ => posOn hx' hin (reR (toND d₁ hΔ (HypsIn.cons (hx := hx') hΘ))))
        (toND d₂ (HypsIn.cons (hx := hx') hΔ) hΘ)

end Der.Raw

end V14
