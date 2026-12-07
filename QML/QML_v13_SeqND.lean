import QML.QML_v13_Seq

/-!
# QML v13 — tree sequents into natural deduction

Spec §5.19.  ⭐A derivation of `C ⊢ Δ ⇒ Θ` gives an ND proof of `⊥` at `C` from `Δ` and the
negations of `Θ` (`Der.toND`), so tree sequents are sound (`Der.sound`).  The translation is nearly
rule for rule: each formula is read on the sequent's tree (`Γ.on C`), where `⊥` is global; a right
rule's premise gives its formula by reductio there (`Proof.posOn`), and a left rule's new formula is
cut in through `use` (`Proof.discharge`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

theorem upd_comp_new' {V : View} {f : Bool} {b v : Pos} (hb : ¬ V.tree.Has b) :
    ∀ p, (V.push f).tree.Has p → upd (fun p => p) b v (upd (fun p => p) V.new b p) =
      upd (fun p => p) V.new v p := fun p hp => by
  rcases Tree.has_add hp with rfl | hp
  · rw [upd_self, upd_self, upd_self]
  · rw [upd_ne (V.ne_new hp), upd_ne (V.ne_new hp), upd_ne (by rintro rfl; exact hb hp)]

namespace Proof

variable {C : Ctx} {H : List (Hyp σ)}

/-- ⭐**A proof at `Γ` from hypotheses at `Γ`, read on the tree of `C`.** -/
def useOn {Γ : Ctx} (hx : Γ.In C) (E : List (Hyp σ)) (hE : HypsIn E Γ)
    (S : ∀ y ∈ E, ∀ hy : y.1.In C, Proof σ (y.1.on C hy) H (y.2.wk (Ctx.inc_on hy)))
    {χ : WFF σ Γ} (P : Proof σ Γ E χ) : Proof σ (Γ.on C hx) H (χ.wk (Ctx.inc_on hx)) :=
  .use (Ctx.inc_on hx) hE (fun _ y hi hy => S y (List.mem_of_getElem? hi) ⟨hy.tree, hy.sd⟩) P

/-- ⭐**Cut in a new hypothesis**, proved where it is read on the tree. -/
def discharge (x : Hyp σ) (hin : HypsIn (x :: H) C)
    (q : ∀ hx : x.1.In C, Proof σ (x.1.on C hx) H (x.2.wk (Ctx.inc_on hx)))
    (p : Proof σ C (x :: H) .bot) : Proof σ C H .bot := by
  refine Proof.cast (WFF.wk_self _ _) (.use (Ctx.Inc.refl C) hin (fun i y hi hy => ?_) p)
  cases i with
  | zero =>
      obtain rfl : x = y := Option.some.inj hi
      exact q hy
  | succ i => exact .ax (List.mem_of_getElem? (show H[i]? = some y from hi)) (Ctx.inc_on hy)

theorem on_in (Γ : Ctx) (hx : Γ.In C) : (Γ.on C hx).In C := ⟨Tree.Le.refl _, rfl⟩

/-- A hypothesis moved onto the tree. -/
def relocate {Γ : Ctx} {φ : WFF σ Γ} (hx : Γ.In C) (hin : HypsIn H C)
    (p : Proof σ C (⟨Γ, φ⟩ :: H) .bot) :
    Proof σ C (⟨Γ.on C hx, φ.wk (Ctx.inc_on hx)⟩ :: H) .bot := by
  refine discharge ⟨Γ, φ⟩ (fun y hy => ?_) (fun _ => Proof.hyp (List.mem_cons_self))
    (p.addHyps fun y hy => ?_)
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    rcases List.mem_cons.mp hy with rfl | hy
    · exact on_in Γ hx
    · exact hin y hy
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)

/-- ⭐**Reductio, on the tree.** -/
def posOn {Γ : Ctx} {φ : WFF σ Γ} (hx : Γ.In C) (hin : HypsIn H C)
    (p : Proof σ C (⟨Γ, φ.neg⟩ :: H) .bot) : Proof σ (Γ.on C hx) H (φ.wk (Ctx.inc_on hx)) :=
  raa (.bot_elim (Γ := Γ.on C hx) (Γ' := C) rfl .bot (relocate hx hin p))

/-- Reductio, for a formula on the tree already. -/
def posTree {D : Ctx} {φ : WFF σ D} (hL : C.tree = D.tree) (p : Proof σ C (⟨D, φ.neg⟩ :: H) .bot) :
    Proof σ D H φ := raa (.bot_elim (Γ := D) (Γ' := C) hL .bot p)

/-- A negated hypothesis, refuted on the tree. -/
def close {Γ : Ctx} {φ : WFF σ Γ} (hm : ⟨Γ, φ.neg⟩ ∈ H) (hx : Γ.In C)
    (p : Proof σ (Γ.on C hx) H (φ.wk (Ctx.inc_on hx))) : Proof σ C H .bot :=
  .bot_elim (Γ := C) (Γ' := Γ.on C hx) rfl .bot (.imp_elim (.ax hm (Ctx.inc_on hx)) p)

/-- `useOn` from one hypothesis. -/
def useOn1 {Γ : Ctx} (hx : Γ.In C) (x : Hyp σ) (hxΓ : x.1.In Γ)
    (q : ∀ hy : x.1.In C, Proof σ (x.1.on C hy) H (x.2.wk (Ctx.inc_on hy)))
    {χ : WFF σ Γ} (P : Proof σ Γ [x] χ) : Proof σ (Γ.on C hx) H (χ.wk (Ctx.inc_on hx)) := by
  refine useOn hx [x] (fun y hy => ?_) (fun y hm hy => ?_) P
  · rw [List.mem_singleton.mp hy]; exact hxΓ
  · obtain rfl := List.mem_singleton.mp hm
    exact q hy

/-- `useOn` from hypotheses of the list. -/
def useOnSub {Γ : Ctx} (hx : Γ.In C) (E : List (Hyp σ)) (hE : HypsIn E Γ)
    (hs : ∀ y ∈ E, y ∈ H) {χ : WFF σ Γ} (P : Proof σ Γ E χ) :
    Proof σ (Γ.on C hx) H (χ.wk (Ctx.inc_on hx)) :=
  useOn hx E hE (fun y hm hy => .ax (hs y hm) (Ctx.inc_on hy)) P

theorem in_one {Γ : Ctx} {x : Hyp σ} (h : x.1.In Γ) : HypsIn [x] Γ := fun y hy => by
  rw [List.mem_singleton.mp hy]; exact h

end Proof

namespace Proof

variable {C : Ctx} {H : List (Hyp σ)}

/-- A proof carried to a context that includes its own, its hypotheses kept. -/
def liftInc {Γ Γ' : Ctx} {H : List (Hyp σ)} (h : Γ.Inc Γ') (hin : HypsIn H Γ) {φ : WFF σ Γ}
    (p : Proof σ Γ H φ) : Proof σ Γ' H (φ.wk h) :=
  .use h hin (fun _ _ hi hy => .ax (List.mem_of_getElem? hi) (Ctx.inc_on hy)) p

/-- ⭐**Equivalent hypotheses are interderivable**, read on the tree: route extension is weakening
    one way and `reroute` the other. -/
def _root_.V13.Hyp.Equiv.transfer {x y : Hyp σ} : Hyp.Equiv C x y → (hin : HypsIn H C) →
    (hx : x.1.In C) → (hy : y.1.In C) →
    (Proof σ (x.1.on C hx) H (x.2.wk (Ctx.inc_on hx)) →
      Proof σ (y.1.on C hy) H (y.2.wk (Ctx.inc_on hy))) ×
    (Proof σ (y.1.on C hy) H (y.2.wk (Ctx.inc_on hy)) →
      Proof σ (x.1.on C hx) H (x.2.wk (Ctx.inc_on hx)))
  | .ext E, hin, _, _ =>
      (fun p => Proof.cast E.eq (liftInc E.inc (fun z hz => ⟨(hin z hz).tree, (hin z hz).sd⟩) p),
        fun p => Proof.reroute ⟨⟨E.inc.view.tree, rfl, E.inc.view.focus⟩, E.inc.sd, E.inc.past⟩
          rfl (Proof.cast (by rw [← E.eq, ← WFF.wk_le]) p))
  | .symm e, hin, hx, hy => let r := Hyp.Equiv.transfer e hin hy hx; (r.2, r.1)
  | .trans e₁ e₂, hin, hx, hy =>
      have hz := (Hyp.Equiv.ends e₁).2
      let r₁ := Hyp.Equiv.transfer e₁ hin hx hz
      let r₂ := Hyp.Equiv.transfer e₂ hin hz hy
      (fun p => r₂.1 (r₁.1 p), fun p => r₁.2 (r₂.2 p))

end Proof

namespace Der

variable {C : Ctx} {Δ Θ : List (Hyp σ)}

theorem memL {x : Hyp σ} (h : x ∈ Δ) : x ∈ Δ ++ Θ.map Hyp.neg := List.mem_append_left _ h

theorem memR {x : Hyp σ} (h : x ∈ Θ) : x.neg ∈ Δ ++ Θ.map Hyp.neg :=
  List.mem_append_right _ (List.mem_map_of_mem h)

theorem hypsIn (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) : HypsIn (Δ ++ Θ.map Hyp.neg) C :=
  fun x hx => (List.mem_append.mp hx).elim (hΔ x) fun hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hΘ y hy

theorem HypsIn.cons {H : List (Hyp σ)} {x : Hyp σ} (hx : x.1.In C) (hH : HypsIn H C) :
    HypsIn (x :: H) C := fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (hH y)

theorem HypsIn.mono {C' : Ctx} {H : List (Hyp σ)} (hH : HypsIn H C) (h : C.In C') :
    HypsIn H C' := fun y hy => (hH y hy).trans h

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
def reR {a : Hyp σ} {χ : WFF σ C} (p : Proof σ C (Δ ++ (a :: Θ).map Hyp.neg) χ) :
    Proof σ C (a.neg :: (Δ ++ Θ.map Hyp.neg)) χ :=
  p.addHyps fun _ hy => mem_reR hy

def reR₂ {a b : Hyp σ} {χ : WFF σ C} (p : Proof σ C (Δ ++ (a :: b :: Θ).map Hyp.neg) χ) :
    Proof σ C (a.neg :: b.neg :: (Δ ++ Θ.map Hyp.neg)) χ :=
  p.addHyps fun y hy => by
    rcases List.mem_cons.mp (mem_reR (Θ := b :: Θ) hy) with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_reR h)

def reLR {a b : Hyp σ} {χ : WFF σ C} (p : Proof σ C (a :: Δ ++ (b :: Θ).map Hyp.neg) χ) :
    Proof σ C (a :: b.neg :: (Δ ++ Θ.map Hyp.neg)) χ :=
  p.addHyps fun y hy => by
    rcases List.mem_cons.mp hy with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_reR h)

open Proof in
/-- ⭐**Tree sequents into natural deduction**: `⊥` from the left and the negated right. -/
def toND {k : Bool} : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der σ k C Δ Θ → HypsIn Δ C →
    HypsIn Θ C →
    Proof σ C (Δ ++ Θ.map Hyp.neg) .bot
  | C, _, _, .ax _ hl hr e, hΔ, hΘ =>
      close (memR hr) (hΘ _ hr) ((e.transfer (hypsIn hΔ hΘ) (hΔ _ hl) (hΘ _ hr)).1
        (.ax (memL hl) (Ctx.inc_on (hΔ _ hl))))
  | C, _, _, .botL (Γ := Γ) hl, hΔ, _ =>
      .bot_elim (Γ := C) (Γ' := Γ.on C (hΔ _ hl)) rfl .bot (.ax (memL hl) (Ctx.inc_on (hΔ _ hl)))
  | _, _, _, .topR hr, _, hΘ => close (memR hr) (hΘ _ hr) .top_intro
  | C, Δ, Θ, .andL (Γ := Γ) (φ := φ) (ψ := ψ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hin := hypsIn hΔ hΘ
      have p := toND d (HypsIn.cons hx (HypsIn.cons hx hΔ)) hΘ
      discharge ⟨Γ, ψ⟩ (HypsIn.cons hx hin)
        (fun hy => useOnSub hy [⟨Γ, φ.and ψ⟩] (in_one (Ctx.In.refl Γ))
          (fun y hm => by rw [List.mem_singleton.mp hm]; exact memL h)
          (.and_elim2 (Proof.hyp (List.mem_singleton_self _))))
        (discharge ⟨Γ, φ⟩ (HypsIn.cons hx (HypsIn.cons hx hin))
          (fun hy => useOnSub hy [⟨Γ, φ.and ψ⟩] (in_one (Ctx.In.refl Γ))
            (fun y hm => by rw [List.mem_singleton.mp hm]; exact List.mem_cons_of_mem _ (memL h))
            (.and_elim1 (Proof.hyp (List.mem_singleton_self _)))) p)
  | C, Δ, Θ, .andR (Γ := Γ) h d₁ d₂, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have hin := hypsIn hΔ hΘ
      close (memR h) hx (.and_intro
        (posOn hx hin (reR (toND d₁ hΔ (HypsIn.cons hx hΘ))))
        (posOn hx hin (reR (toND d₂ hΔ (HypsIn.cons hx hΘ)))))
  | C, Δ, Θ, .orL (Γ := Γ) h d₁ d₂, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hin := hypsIn hΔ hΘ
      .bot_elim (Γ := C) (Γ' := Γ.on C hx) rfl .bot (.or_elim (.ax (memL h) (Ctx.inc_on hx))
        (.bot_elim (Γ := Γ.on C hx) (Γ' := C) rfl .bot
          (relocate hx hin (toND d₁ (HypsIn.cons hx hΔ) hΘ)))
        (.bot_elim (Γ := Γ.on C hx) (Γ' := C) rfl .bot
          (relocate hx hin (toND d₂ (HypsIn.cons hx hΔ) hΘ))))
  | C, Δ, Θ, .orR (Γ := Γ) (φ := φ) (ψ := ψ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have hin := hypsIn hΔ hΘ
      have p := reR₂ (toND d hΔ (HypsIn.cons hx (HypsIn.cons hx hΘ)))
      have p₁ := relocate hx (HypsIn.cons hx hin) p
      have p₂ := relocate hx (HypsIn.cons (on_in Γ hx) hin) (p₁.addHyps fun _ hy => mem_swap hy)
      close (memR h) hx (.or_elim (.lem _) (.or_intro1 _ (Proof.hyp List.mem_cons_self))
        (.or_elim (.lem _) (.or_intro2 _ (Proof.hyp List.mem_cons_self))
          (.bot_elim (Γ := Γ.on C hx) (Γ' := C) rfl _ p₂)))
  | C, Δ, Θ, .impL (Γ := Γ) (ψ := ψ) h d₁ d₂, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hin := hypsIn hΔ hΘ
      have a := posOn hx hin (reR (toND d₁ hΔ (HypsIn.cons hx hΘ)))
      discharge ⟨Γ, ψ⟩ (HypsIn.cons hx hin) (fun _ => .imp_elim (.ax (memL h) (Ctx.inc_on hx)) a)
        (toND d₂ (HypsIn.cons hx hΔ) hΘ)
  | C, Δ, Θ, .impR (Γ := Γ) h d, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have hin := hypsIn hΔ hΘ
      have p := reLR (toND d (HypsIn.cons hx hΔ) (HypsIn.cons hx hΘ))
      have p₁ := relocate hx (HypsIn.cons hx hin) p
      close (memR h) hx (.imp_intro (posOn hx (HypsIn.cons (on_in Γ hx) hin)
        (p₁.addHyps fun _ hy => mem_swap hy)))
  | C, Δ, Θ, .allL (Γ := Γ) (T := T) (φ := φ) h hx t d, hΔ, hΘ =>
      discharge _ (HypsIn.cons (on_in Γ hx) (hypsIn hΔ hΘ))
        (fun _ => Proof.cast (WFF.wk_self _ _).symm
          (.all_elimAt t (.ax (memL h) (Ctx.inc_on hx))))
        (toND d (HypsIn.cons (on_in Γ hx) hΔ) hΘ)
  | C, Δ, Θ, .allR (Γ := Γ) h hx d, hΔ, hΘ =>
      have hC : C.In ((Γ.on C hx).addEntryAt _ _) :=
        ⟨((Γ.on C hx).le_addEntryAt _ _).view.tree,
          ((Γ.on C hx).le_addEntryAt _ _).sd⟩
      have p := reR (toND d (HypsIn.mono hΔ hC) (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC)))
      close (memR h) hx (.all_introAt (posTree rfl p))
  | C, Δ, Θ, .exL (Γ := Γ) h hx d, hΔ, hΘ =>
      have hC : C.In ((Γ.on C hx).addEntryAt _ _) :=
        ⟨((Γ.on C hx).le_addEntryAt _ _).view.tree,
          ((Γ.on C hx).le_addEntryAt _ _).sd⟩
      .bot_elim (Γ := C) (Γ' := Γ.on C hx) rfl .bot (.ex_elimAt (.ax (memL h) (Ctx.inc_on hx))
        (toND d (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)))
  | C, Δ, Θ, .exR (Γ := Γ) (φ := φ) h hx t d, hΔ, hΘ =>
      have a := posOn (on_in Γ hx) (hypsIn hΔ hΘ)
        (reR (toND d hΔ (HypsIn.cons (on_in Γ hx) hΘ)))
      close (memR h) hx (.ex_introAt t (Proof.cast (WFF.wk_self _ _) a))
  | C, Δ, Θ, .refl (Γ := Γ) hx t d, hΔ, hΘ =>
      discharge ⟨Γ.on C hx, .eq t t⟩ (HypsIn.cons (on_in Γ hx) (hypsIn hΔ hΘ))
        (fun hy => useOnSub hy [] (fun _ h => by cases h) (fun _ h => by cases h) (.eq_intro t))
        (toND d (HypsIn.cons (on_in Γ hx) hΔ) hΘ)
  | C, Δ, Θ, @Der.repl _ _ _ _ Γ _ _ hx φ _ s t _ _ he ha ee ea d, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      have ho := on_in Γ hx
      have pe := Proof.cast (WFF.wk_self _ _) ((ee.transfer hin (hΔ _ he) ho).1
        (.ax (memL he) (Ctx.inc_on (hΔ _ he))))
      have pa := Proof.cast (WFF.wk_self _ _) ((ea.transfer hin (hΔ _ ha) ho).1
        (.ax (memL ha) (Ctx.inc_on (hΔ _ ha))))
      discharge _ (HypsIn.cons ho hin)
        (fun _ => Proof.cast (WFF.wk_self _ _).symm (.eq_elim (φ := φ) s t pe pa))
        (toND d (HypsIn.cons ho hΔ) hΘ)
  | C, Δ, Θ, .boxR (Γ := Γ) h hx d, hΔ, hΘ =>
      have hC : C.In (Γ.on C hx).push := ⟨(Γ.on C hx).toView.tree_push false, rfl⟩
      have p := reR (toND d (HypsIn.mono hΔ hC) (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC)))
      close (memR h) hx (.box_intro (posTree rfl p))
  | C, Δ, Θ, .boxL (Γ := Γ) (φ := φ) h hx ha d, hΔ, hΘ =>
      cutAt (Γ := C) (Δ := (Γ.on C hx).go _ ha) rfl (Proof.cast (by
          unfold WFF.goto
          exact WFF.move_move φ _ _ _ (upd_comp_new' (V := Γ.toView) (f := false)
            (fun hb => (Γ.on C hx).toView.not_has_new (hx.tree.sk.has _ hb))))
          (.box_elim (Γ := Γ.on C hx) ha (.ax (memL h) (Ctx.inc_on hx))))
        (toND d (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ hΔ) hΘ)
  | C, Δ, Θ, @Der.upL _ _ _ _ Γ _ _ hh φ h d, hΔ, hΘ =>
      have hx : Γ.In C := hΔ _ h
      have hd : (Γ.down hh).In C := ⟨hx.tree, hx.sd⟩
      discharge ⟨Γ.down hh, φ⟩ (HypsIn.cons hd (hypsIn hΔ hΘ))
        (fun hy => useOnSub hy [⟨Γ, .up hh φ⟩] (in_one ⟨Tree.Le.refl _, rfl⟩)
          (fun y hm => by rw [List.mem_singleton.mp hm]; exact memL h)
          (.up_elim hh (Proof.hyp (List.mem_singleton_self _))))
        (toND d (HypsIn.cons hd hΔ) hΘ)
  | C, Δ, Θ, @Der.upR _ _ _ _ Γ _ _ hh φ h d, hΔ, hΘ =>
      have hx : Γ.In C := hΘ _ h
      have hd : (Γ.down hh).In C := ⟨hx.tree, hx.sd⟩
      have a := posOn hd (hypsIn hΔ hΘ) (reR (toND d hΔ (HypsIn.cons hd hΘ)))
      close (memR h) hx (useOn1 hx ⟨Γ.down hh, φ⟩ ⟨Tree.Le.refl _, rfl⟩ (fun _ => a)
        (.up_intro hh (Proof.hyp (List.mem_singleton_self _))))
  | C, Δ, Θ, .optL (Γ := Γ) h hx hy' d, hΔ, hΘ =>
      have hC : C.In ((Γ.on C hx).openW _ hy') :=
        ⟨((Γ.on C hx).le_openW _ hy').view.tree,
          ((Γ.on C hx).le_openW _ hy').sd⟩
      .bot_elim (Γ := C) (Γ' := Γ.on C hx) rfl .bot (.optx_elim (.ax (memL h) (Ctx.inc_on hx))
        (toND d (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)))
  | C, Δ, Θ, .optR (Γ := Γ) h hx hy' ho d, hΔ, hΘ =>
      have p := reR (toND d hΔ (HypsIn.cons (on_in Γ hx) hΘ))
      close (memR h) hx (.optx_intro hy' ho (posTree (C := C) rfl p))
  | C, Δ, Θ, .serial hD hp d, hΔ, hΘ =>
      have hC : C.In (C.grow _ hp) := (Ctx.inc_grow C _ hp).in
      .D_open hD hp (toND d (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC))
  | C, Δ, Θ, .cover hp c hq n d, hΔ, hΘ =>
      have hC : C.In ((C.lone _ hp).addEntry _) := ⟨((C.lone _ hp).le_addEntry _).view.tree,
          ((C.lone _ hp).le_addEntry _).sd⟩
      .bot_elim (Γ := C) (Γ' := C.lone _ hp) rfl .bot (.cover c hq n
        (toND d (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)))
  | C, Δ, Θ, .cut (Γ := Γ) _ hx d₁ d₂, hΔ, hΘ =>
      have hin := hypsIn hΔ hΘ
      have hx' := on_in Γ hx
      discharge _ (HypsIn.cons hx' hin)
        (fun _ => posOn hx' hin (reR (toND d₁ hΔ (HypsIn.cons hx' hΘ))))
        (toND d₂ (HypsIn.cons hx' hΔ) hΘ)

end Der

end V13
