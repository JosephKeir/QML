import QML.QML_v14_Seq
import QML.QML_v14_Leibniz

/-!
# QML v14 — tree sequents into natural deduction

As V13's `QML_v13_SeqND`.  ⭐A derivation of `C ⊢ Δ ⇒ Θ` gives an ND proof of `⊥` at `C` from `Δ`
and the negations of `Θ` (`Der.Raw.toND`), so tree sequents are sound (`QML_v14_SeqSound`).  The
translation is nearly rule for rule: each formula is read on the sequent's tree, where `⊥` is
global; a right rule's premise gives its formula by reductio there (`Proof.Img.posOn`), and a left
rule's new formula is cut in through `use` (`Proof.Img.discharge`).  A rule acting on a reading
(`Hyp.Reads`) has its hypothesis there by transport (`Proof.Img.reread`), and its new hypothesis is
at
a place with the sequent's tree, so on the tree by weakening (`Proof.Img.weakTo`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Places with the sequent's tree -/

theorem Ctx.in_addEntry {Γ C : Ctx} (hL : Γ.tree = C.tree) (T : Ty) (hT : Γ.toView.WfTy T) :
    C.In (Γ.addEntry T hT) := (Ctx.In.of_tree hL).trans (Γ.inc_addEntry T hT).in

theorem Ctx.in_nu {Γ C : Ctx} (hL : Γ.tree = C.tree) (m : Pos) (hm : Γ.tree.Has m) :
    C.In (Γ.nu m hm) := (Ctx.In.of_tree hL).trans (Γ.inc_nu m hm).in

theorem Ctx.in_openW {Γ C : Ctx} (hL : Γ.tree = C.tree) (y : Addr) (hy : ∃ X, Γ.tree.Wit y X) :
    C.In (Γ.openW y hy) := (Ctx.In.of_tree hL).trans (Γ.inc_openW y hy).in

theorem Ctx.goto_in {Γ C : Ctx} (hx : Γ.In C) (t : Pos) (ha : Γ.tree.Arrow Γ.focus t) :
    (Γ.goto t ha).In C := ⟨hx.tree, hx.sd⟩

namespace Proof.Img

variable {C : Ctx} {H : List (Hyp σ)}

theorem in_one {Γ : Ctx} {x : Hyp σ} (h : x.1.In Γ) : HypsIn [x] Γ := fun y hy => by
  rw [List.mem_singleton.mp hy]; exact h

/-- ⭐**A proof of one hypothesis, as another that is equal.** -/
def reread {a b : Hyp σ} (e : a = b) {hin : HypsIn H a.1} (p : Proof.Img σ a.1 H a.2 hin) :
    Proof.Img σ b.1 H b.2 (e ▸ hin) := by
  subst e
  exact p

/-- ⭐**A proof at `Γ` from hypotheses at `Γ`, read on the tree of `C`.** -/
def useOn {Γ : Ctx} (hx : Γ.In C) (hin : HypsIn H C) (E : List (Hyp σ)) (hE : HypsIn E Γ)
    (S : ∀ y ∈ E, ∀ hy : y.1.In C,
      Proof.Img σ (y.1.on C hy) H (y.2.wk (Ctx.inc_on hy)) (hin.on hy))
    {χ : WFF σ Γ} (P : Proof.Img σ Γ E χ hE) :
    Proof.Img σ (Γ.on C hx) H (χ.wk (Ctx.inc_on hx)) (hin.on hx) :=
  .use (Ctx.inc_on hx) hE (fun _ y hi hy => S y (List.mem_of_getElem? hi) ⟨hy.tree, hy.sd⟩) P

/-- ⭐**Cut in a new hypothesis**, proved where it is read on the tree. -/
def discharge (x : Hyp σ) (hin : HypsIn (x :: H) C)
    (q : ∀ hx : x.1.In C, Proof.Img σ (x.1.on C hx) H (x.2.wk (Ctx.inc_on hx)) (hin.tail.on hx))
    (p : Proof.Img σ C (x :: H) .bot hin) : Proof.Img σ C H .bot hin.tail := by
  refine Proof.Img.cast (WFF.wk_self _ _)
    (.use (Ctx.Inc.refl C) hin (hinΓ' := hin.tail) (fun i y hi hy => ?_) p)
  cases i with
  | zero =>
      obtain rfl : x = y := Option.some.inj hi
      exact q hy
  | succ i =>
      exact Proof.Img.ax (List.mem_of_getElem? (show H[i]? = some y from hi)) (Ctx.inc_on hy)
        (hin.tail.on hy)

/-- A new hypothesis at a place with the sequent's tree, cut in. -/
def dischargeBase {Γ : Ctx} {φ : WFF σ Γ} (hL : Γ.tree = C.tree) (hin : HypsIn H C)
    (q : Proof.Img σ Γ H φ (hin.base hL))
    (p : Proof.Img σ C (⟨Γ, φ⟩ :: H) .bot (hin.cons (Ctx.In.of_tree hL.symm))) :
    Proof.Img σ C H .bot hin :=
  discharge ⟨Γ, φ⟩ (hin.cons (Ctx.In.of_tree hL.symm))
    (fun hy => weakTo (Ctx.inc_on hy) (hin.base hL) q (hin.on hy)) p

/-- A hypothesis moved onto the tree. -/
def relocate {Γ : Ctx} {φ : WFF σ Γ} (hx : Γ.In C) (hin : HypsIn H C)
    (p : Proof.Img σ C (⟨Γ, φ⟩ :: H) .bot (hin.cons hx)) :
    Proof.Img σ C (⟨Γ.on C hx, φ.wk (Ctx.inc_on hx)⟩ :: H) .bot
      (hin.cons (Ctx.on_in Γ C hx)) := by
  refine discharge ⟨Γ, φ⟩ ((hin.cons (Ctx.on_in Γ C hx)).cons hx)
    (fun _ => Proof.Img.hyp (List.mem_cons_self) ((hin.cons (Ctx.on_in Γ C hx)).on _))
    (p.addHyps (fun y hy => ?_) _)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)

/-- ⭐**Reductio, on the tree.** -/
def posOn {Γ : Ctx} {φ : WFF σ Γ} (hx : Γ.In C) (hin : HypsIn H C)
    (p : Proof.Img σ C (⟨Γ, φ.neg⟩ :: H) .bot (hin.cons hx)) :
    Proof.Img σ (Γ.on C hx) H (φ.wk (Ctx.inc_on hx)) (hin.on hx) :=
  raa (.bot_elim (Γ := Γ.on C hx) (Γ' := C) rfl .bot (relocate hx hin p))

/-- Reductio, for a formula at a place with the sequent's tree. -/
def posTree {D : Ctx} {φ : WFF σ D} (hL : C.tree = D.tree) (hin : HypsIn H C)
    (p : Proof.Img σ C (⟨D, φ.neg⟩ :: H) .bot (hin.cons (Ctx.In.of_tree hL))) :
    Proof.Img σ D H φ (hin.base hL.symm) := raa (.bot_elim (Γ := D) (Γ' := C) hL .bot p)

/-- A negated hypothesis, refuted on the tree. -/
def close {Γ : Ctx} {φ : WFF σ Γ} (hm : ⟨Γ, φ.neg⟩ ∈ H) (hx : Γ.In C) (hin : HypsIn H C)
    (p : Proof.Img σ (Γ.on C hx) H (φ.wk (Ctx.inc_on hx)) (hin.on hx)) :
    Proof.Img σ C H .bot hin :=
  .bot_elim (Γ := C) (Γ' := Γ.on C hx) rfl .bot
    (.imp_elim (.ax hm (Ctx.inc_on hx) (hin.on hx)) p)

/-- `useOn` from one hypothesis. -/
def useOn1 {Γ : Ctx} (hx : Γ.In C) (hin : HypsIn H C) (x : Hyp σ) (hxΓ : x.1.In Γ)
    (q : ∀ hy : x.1.In C, Proof.Img σ (x.1.on C hy) H (x.2.wk (Ctx.inc_on hy)) (hin.on hy))
    {χ : WFF σ Γ} (P : Proof.Img σ Γ [x] χ (in_one hxΓ)) :
    Proof.Img σ (Γ.on C hx) H (χ.wk (Ctx.inc_on hx)) (hin.on hx) := by
  refine useOn hx hin [x] (in_one hxΓ) (fun y hm hy => ?_) P
  obtain rfl := List.mem_singleton.mp hm
  exact q hy

/-- `useOn` from hypotheses of the list. -/
def useOnSub {Γ : Ctx} (hx : Γ.In C) (hin : HypsIn H C) (E : List (Hyp σ)) (hE : HypsIn E Γ)
    (hs : ∀ y ∈ E, y ∈ H) {χ : WFF σ Γ} (P : Proof.Img σ Γ E χ hE) :
    Proof.Img σ (Γ.on C hx) H (χ.wk (Ctx.inc_on hx)) (hin.on hx) :=
  useOn hx hin E hE (fun y hm hy => .ax (hs y hm) (Ctx.inc_on hy) (hin.on hy)) P

/-- ⭐**A hypothesis, at its reading.** -/
def readAx {x : Hyp σ} {Γ : Ctx} {φ : WFF σ Γ} (hm : x ∈ H) (r : Hyp.Reads C x ⟨Γ, φ⟩)
    (hin : HypsIn H C) : Proof.Img σ Γ H φ (hin.base r.tree) :=
  reread (a := x.on C r.hx) (b := ⟨Γ, φ⟩) r.eq (.ax hm (Ctx.inc_on r.hx) (hin.on r.hx))

/-- ⭐**A negated hypothesis, refuted at its reading.** -/
def closeRead {x : Hyp σ} {Γ : Ctx} {φ : WFF σ Γ} (hm : x.neg ∈ H) (r : Hyp.Reads C x ⟨Γ, φ⟩)
    (hin : HypsIn H C) (p : Proof.Img σ Γ H φ (hin.base r.tree)) : Proof.Img σ C H .bot hin :=
  .bot_elim (Γ := C) (Γ' := Γ) r.tree .bot
    (.imp_elim (reread (a := Hyp.neg (x.on C r.hx)) (b := Hyp.neg (σ := σ) ⟨Γ, φ⟩)
      (congrArg Hyp.neg r.eq) (.ax hm (Ctx.inc_on r.hx) (hin.on r.hx))) p)

end Proof.Img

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
def reR {a : Hyp σ} {χ : WFF σ C} {hin : HypsIn (Δ ++ (a :: Θ).map Hyp.neg) C}
    {hin' : HypsIn (a.neg :: (Δ ++ Θ.map Hyp.neg)) C}
    (p : Proof.Img σ C (Δ ++ (a :: Θ).map Hyp.neg) χ hin) :
    Proof.Img σ C (a.neg :: (Δ ++ Θ.map Hyp.neg)) χ hin' :=
  p.addHyps (fun _ hy => mem_reR hy) hin'

def reR₂ {a b : Hyp σ} {χ : WFF σ C} {hin : HypsIn (Δ ++ (a :: b :: Θ).map Hyp.neg) C}
    (hin' : HypsIn (a.neg :: b.neg :: (Δ ++ Θ.map Hyp.neg)) C)
    (p : Proof.Img σ C (Δ ++ (a :: b :: Θ).map Hyp.neg) χ hin) :
    Proof.Img σ C (a.neg :: b.neg :: (Δ ++ Θ.map Hyp.neg)) χ hin' :=
  p.addHyps (hin' := hin') fun y hy => by
    rcases List.mem_cons.mp (mem_reR (Θ := b :: Θ) hy) with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_reR h)

def reLR {a b : Hyp σ} {χ : WFF σ C} {hin : HypsIn (a :: Δ ++ (b :: Θ).map Hyp.neg) C}
    (hin' : HypsIn (a :: b.neg :: (Δ ++ Θ.map Hyp.neg)) C)
    (p : Proof.Img σ C (a :: Δ ++ (b :: Θ).map Hyp.neg) χ hin) :
    Proof.Img σ C (a :: b.neg :: (Δ ++ Θ.map Hyp.neg)) χ hin' :=
  p.addHyps (hin' := hin') fun y hy => by
    rcases List.mem_cons.mp hy with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_reR h)

open Proof.Img in
/-- ⭐**Tree sequents into natural deduction**: `⊥` from the left and the negated right. -/
def toND {k : Bool} : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der.Raw σ k C Δ Θ →
    ∀ (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C), Proof.Img σ C (Δ ++ Θ.map Hyp.neg) .bot (hypsIn hΔ hΘ)
  | C, _, _, .ax (x := x) (y := y) _ hl hr e, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      .bot_elim (Γ := C) (Γ' := y.1.on C e.hy) rfl .bot
        (.imp_elim (.ax (memR hr) (Ctx.inc_on e.hy) (hin.on _))
          (reread (a := x.on C e.hx) (b := y.on C e.hy) e.eq
            (.ax (memL hl) (Ctx.inc_on e.hx) (hin.on _))))
  | C, _, _, .botL (Γ := Γ) hl, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      .bot_elim (Γ := C) (Γ' := Γ.on C (hΔ _ hl)) rfl .bot
        (.ax (memL hl) (Ctx.inc_on (hΔ _ hl)) (hin.on _))
  | _, _, _, .topR hr, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      close (memR hr) (hΘ _ hr) hin (.top_intro _)
  | C, Δ, Θ, .andL (Γ := Γ) (φ := φ) (ψ := ψ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hin := hypsIn hΔ hΘ
      have p := toND d (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hΔ)) hΘ
      discharge ⟨Γ, ψ⟩ (hin.cons hx)
        (fun hy => useOnSub hy hin [⟨Γ, φ.and ψ⟩] (in_one (Ctx.In.refl Γ))
          (fun y hm => by rw [List.mem_singleton.mp hm]; exact memL h)
          (.and_elim2 (Proof.Img.hyp (List.mem_singleton_self _) _)))
        (discharge ⟨Γ, φ⟩ ((hin.cons hx).cons hx)
          (fun hy => useOnSub hy (hin.cons hx) [⟨Γ, φ.and ψ⟩] (in_one (Ctx.In.refl Γ))
            (fun y hm => by rw [List.mem_singleton.mp hm]; exact List.mem_cons_of_mem _ (memL h))
            (.and_elim1 (Proof.Img.hyp (List.mem_singleton_self _) _))) p)
  | C, Δ, Θ, .andR (Γ := Γ) h d₁ d₂, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have hin := hypsIn hΔ hΘ
      close (memR h) hx hin (.and_intro
        (posOn hx hin (reR (toND d₁ hΔ (HypsIn.cons (hx := hx) hΘ))))
        (posOn hx hin (reR (toND d₂ hΔ (HypsIn.cons (hx := hx) hΘ)))))
  | C, Δ, Θ, .orL (Γ := Γ) h d₁ d₂, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hin := hypsIn hΔ hΘ
      .bot_elim (Γ := C) (Γ' := Γ.on C hx) rfl .bot
        (.or_elim (.ax (memL h) (Ctx.inc_on hx) (hin.on hx))
          (.bot_elim (Γ := Γ.on C hx) (Γ' := C) rfl .bot
            (relocate hx hin (toND d₁ (HypsIn.cons (hx := hx) hΔ) hΘ)))
          (.bot_elim (Γ := Γ.on C hx) (Γ' := C) rfl .bot
            (relocate hx hin (toND d₂ (HypsIn.cons (hx := hx) hΔ) hΘ))))
  | C, Δ, Θ, .orR (Γ := Γ) (φ := φ) (ψ := ψ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have hin := hypsIn hΔ hΘ
      have p := reR₂ ((hin.cons hx).cons hx)
        (toND d hΔ (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hΘ)))
      have p₁ := relocate hx (hin.cons hx) p
      have p₂ := relocate hx (HypsIn.cons (hx := (Ctx.on_in Γ C hx)) hin)
        (p₁.addHyps (fun _ hy => mem_swap hy) _)
      close (memR h) hx hin (.or_elim (.lem _ _) (.or_intro1 _ (Proof.Img.hyp List.mem_cons_self _))
        (.or_elim (.lem _ _) (.or_intro2 _ (Proof.Img.hyp List.mem_cons_self _))
          (.bot_elim (Γ := Γ.on C hx) (Γ' := C) rfl _ p₂)))
  | C, Δ, Θ, .impL (Γ := Γ) (ψ := ψ) h d₁ d₂, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hin := hypsIn hΔ hΘ
      have a := posOn hx hin (reR (toND d₁ hΔ (HypsIn.cons (hx := hx) hΘ)))
      discharge ⟨Γ, ψ⟩ (hin.cons hx)
        (fun _ => .imp_elim (.ax (memL h) (Ctx.inc_on hx) (hin.on hx)) a)
        (toND d₂ (HypsIn.cons (hx := hx) hΔ) hΘ)
  | C, Δ, Θ, .impR (Γ := Γ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have hin := hypsIn hΔ hΘ
      have p := reLR ((hin.cons hx).cons hx)
        (toND d (HypsIn.cons (hx := hx) hΔ) (HypsIn.cons (hx := hx) hΘ))
      have p₁ := relocate hx (hin.cons hx) p
      close (memR h) hx hin (.imp_intro (posOn hx (HypsIn.cons (hx := (Ctx.on_in Γ C hx)) hin)
        (p₁.addHyps (fun _ hy => mem_swap hy) _)))
  | C, Δ, Θ, .allL h r t d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      dischargeBase r.tree hin (.all_elim t (readAx (memL h) r hin))
        (toND d (HypsIn.cons (hx := r.in) hΔ) hΘ)
  | C, Δ, Θ, .allR (Γ := Γ) (T := T) (hT := hT) h r d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      closeRead (memR h) r hin (.all_intro (posTree rfl (hin.mono hC)
        (reR (toND d (HypsIn.mono hΔ hC) ((hΘ.mono hC).cons (Ctx.In.refl _))))))
  | C, Δ, Θ, .exL (Γ := Γ) (T := T) (hT := hT) h r d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      have q := toND d (HypsIn.cons (hx := (Ctx.In.refl _)) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
      .bot_elim (Γ := C) (Γ' := Γ) r.tree .bot (.ex_elim (readAx (memL h) r hin)
        (.imp_elim (Proof.Img.lift (.imp_intro (hin := hin.mono hC) q) _)
          (Proof.Img.hyp List.mem_cons_self _)))
  | C, Δ, Θ, .exR h r t d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      closeRead (memR h) r hin (.ex_intro t (posTree r.tree.symm hin
        (reR (toND d hΔ (HypsIn.cons (hx := r.in) hΘ)))))
  | C, Δ, Θ, .refl (Γ := Γ) hx t d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      discharge ⟨Γ.on C hx, .eq t t⟩ (HypsIn.cons (hx := (Ctx.on_in Γ C hx)) hin)
        (fun hy => useOnSub hy hin [] HypsIn.empty (fun _ h => by cases h) (.eq_intro t _))
        (toND d (HypsIn.cons (hx := (Ctx.on_in Γ C hx)) hΔ) hΘ)
  | C, Δ, Θ, .repl (φ := φ) _ s t he ha re ra d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      dischargeBase re.tree hin
        (.eq_elim (φ := φ) s t (readAx (memL he) re hin) (readAx (memL ha) ra hin))
        (toND d (HypsIn.cons (hx := re.in) hΔ) hΘ)
  | C, Δ, Θ, .nuR (Γ := Γ) (m := m) (hm := hm) h r d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      have hC : C.In (Γ.nu m hm) := Ctx.in_nu r.tree m hm
      closeRead (memR h) r hin (.nu_intro (posTree rfl (hin.mono hC)
        (reR (toND d (HypsIn.mono hΔ hC) ((hΘ.mono hC).cons (Ctx.In.refl _))))))
  | C, Δ, Θ, .nuL h r ha d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      dischargeBase r.tree hin (.nu_elim ha (readAx (memL h) r hin))
        (toND d (HypsIn.cons (hx := r.in) hΔ) hΘ)
  | C, Δ, Θ, .gotoL (Γ := Γ) (t := t) (ha := ha) (φ := φ) h d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      have hx : Γ.In C := hΔ _ h
      have hd : (Γ.goto t ha).In C := Ctx.goto_in hx t ha
      discharge ⟨Γ.goto t ha, φ⟩ (HypsIn.cons (hx := hd) hin)
        (fun hy => useOnSub hy hin [⟨Γ, .goto t ha φ⟩] (in_one ⟨Tree.Le.refl _, rfl⟩)
          (fun y hm => by rw [List.mem_singleton.mp hm]; exact memL h)
          (.goto_elim (Proof.Img.hyp (List.mem_singleton_self _) (in_one (Ctx.In.refl Γ)))))
        (toND d (HypsIn.cons (hx := hd) hΔ) hΘ)
  | C, Δ, Θ, .gotoR (Γ := Γ) (t := t) (ha := ha) (φ := φ) h d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      have hx : Γ.In C := hΘ _ h
      have hd : (Γ.goto t ha).In C := Ctx.goto_in hx t ha
      have a := posOn hd hin (reR (toND d hΔ (HypsIn.cons (hx := hd) hΘ)))
      close (memR h) hx hin (useOn1 hx hin ⟨Γ.goto t ha, φ⟩ ⟨Tree.Le.refl _, rfl⟩ (fun _ => a)
        (.goto_intro (Proof.Img.hyp (List.mem_singleton_self _) _)))
  | C, Δ, Θ, .opnL (Γ := Γ) (y := y) (hy := hy) h r d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      .bot_elim (Γ := C) (Γ' := Γ) r.tree .bot (.opn_elim (readAx (memL h) r hin)
        (toND d (HypsIn.cons (hx := (Ctx.In.refl _)) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)))
  | C, Δ, Θ, .opnR (Γ := Γ) (y := y) (hy := hy) h r ho d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      closeRead (memR h) r hin (.opn_intro ho (posTree rfl (hin.mono hC)
        (reR (toND d (HypsIn.mono hΔ hC) ((hΘ.mono hC).cons (Ctx.In.refl _))))))
  | C, Δ, Θ, .serial hD hp d, hΔ, hΘ =>
      have hC : C.In (C.nu _ hp) := (C.inc_nu _ hp).in
      .D_open hD hp (toND d (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC))
  | C, Δ, Θ, .law (Γ := Γ) hx hL d₁ d₂, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      have hx' := Ctx.on_in Γ C hx
      discharge _ (HypsIn.cons (hx := hx') hin)
        (fun _ => Proof.Img.cast (WFF.wk_self _ _).symm (.law hL (Proof.Img.cast (WFF.wk_self _ _)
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
