import QML.QML_v14_MoveTerm
import QML.QML_v14_WFF

/-!
# QML v14 — moving types, contexts and formulas

* ⭐`Tree.WfTy.move`: a well-formed type moves to a well-formed type, at the image of its
  position.  `ν.B` and `◇A` go through `Tree.Moves.close`.
* `Ctx.Moves`: a view map with the same next bound name, passing into `ν_m`, `goto`, `◇⁰` and
  binders.
* ⭐`WFF.move`.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Moving well-formed types -/

theorem Tree.Good.newHas {L : Tree} {bd : ℕ} (hg : L.Good bd) {p : Pos} (hp : L.Has p) (f : Bool) :
    (L.add (bd :: p) f).Good (bd + 1) :=
  hg.add (fun h' => Nat.lt_irrefl _ (hg.boxes _ h' _ List.mem_cons_self)) f (Nat.le_succ _)
    fun d hd => by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hg.boxes _ hp d hd)

/-- ⭐**A well-formed type moves to a well-formed type.** -/
theorem Tree.WfTy.move {ν : Root → Name} {L : Tree} {bd : ℕ} {p : Pos} {A : Ty}
    (hA : L.WfTy bd p A) :
    ∀ {ρ : Pos → Pos} {L' : Tree} {bd' : ℕ}, Tree.Moves ρ L L' ν → L.Good bd → L'.Good bd' →
      L.Has p → L'.WfTy bd' (ρ p) (A.move ρ ν) := by
  induction hA with
  | base => intros; exact .base
  | unit => intros; exact .unit
  | prod _ _ ih₁ ih₂ => intro _ _ _ h hg hg' hp; exact .prod (ih₁ h hg hg' hp) (ih₂ h hg hg' hp)
  | @nu L bd p B hB ih =>
      intro ρ L' bd' h hg hg' hp
      have hc : ¬ L.Has (bd :: p) := fun h' => Nat.lt_irrefl _ (hg.boxes _ h' _ List.mem_cons_self)
      have hm := h.addFresh hg hg' hp (f := false) (f' := false) (fun e => e)
      have hp₁ : (L.add (bd :: p) false).Has p := (Tree.le_add hc false).sk.has _ hp
      have ih' := ih hm (hg.newHas hp false) (hg'.newHas (h.has hp) false) hp₁
      rw [upd_ne (fun e => hc (by rw [← e]; exact hp))] at ih'
      have e := h.close hg hg' p (hB.supp (hg.newHas hp false) hp₁)
      change L'.WfTy bd' (ρ p) (.nu ((B.abst 0 (bd :: p)).move ρ ν))
      rw [← e]
      exact .nu ih'
  | «at» ha _ ih =>
      intro _ _ _ h hg hg' _
      exact .at (h.arrow ha) (ih h hg hg' (Tree.Arrow.has ha).2)
  | @opn L bd p y X B hy _ ih =>
      intro ρ L' bd' h hg hg' hp
      exact .opn (h.wit hy) (ih (h.openW y) (hg.openW ⟨X, hy⟩)
        (hg'.openW ⟨_, h.wit hy⟩) ((Tree.le_openW L y).sk.has _ hp))
  | @dia L bd p A hA ih =>
      intro ρ L' bd' h hg hg' hp
      have hm := h.addFresh hg hg' hp (f := false) (f' := false) (fun e => e)
      have hc₁ : (L.add (bd :: p) false).Has (bd :: p) := ⟨Layer.new false, if_pos rfl⟩
      have ih' := ih hm (hg.newHas hp false) (hg'.newHas (h.has hp) false) hc₁
      rw [upd_self] at ih'
      have e := h.close hg hg' p (hA.supp (hg.newHas hp false) hc₁)
      change L'.WfTy bd' (ρ p) (.dia ((A.abst 0 (bd :: p)).move ρ ν))
      rw [← e]
      exact .dia ih'

/-! ## The next bound name under changes of a layer -/

theorem Layer.slotTop_max : ∀ (ss : List (ℕ × Ty)) (a b : ℕ),
    Layer.slotTop ss (max a b) = max a (Layer.slotTop ss b)
  | [], _, _ => rfl
  | s :: ss, a, b => by
      simp only [Layer.slotTop, List.foldr_cons] at *
      rw [show List.foldr (fun s k => max (s.1 + 1) k) (max a b) ss =
        max a (List.foldr (fun s k => max (s.1 + 1) k) b ss) from Layer.slotTop_max ss a b]
      omega

/-- A change of a layer that keeps its slots keeps the next bound name. -/
theorem Tree.nextSlot_modify {f : Layer → Layer} (hf : ∀ ℓ, (f ℓ).slots = ℓ.slots) (p : Pos) :
    ∀ L : Tree, (L.modify f p).nextSlot = L.nextSlot
  | [] => rfl
  | (q, ℓ) :: L => by
      simp only [Tree.modify]
      split_ifs
      · simp only [Tree.nextSlot, hf]
      · simp only [Tree.nextSlot, Tree.nextSlot_modify hf p L]

theorem Tree.nextSlot_openW (L : Tree) (y : Addr) : (L.openW y).nextSlot = L.nextSlot := by
  unfold Tree.openW
  split
  · exact Tree.nextSlot_modify (f := Layer.openF y) (fun _ => rfl) _ L
  · rfl

/-- A slot at a position of the tree raises the next bound name past it. -/
theorem Tree.nextSlot_bind (d : ℕ) (T : Ty) (p : Pos) :
    ∀ L : Tree, Tree.Has L p →
      (L.modify (Layer.bindF d T) p).nextSlot = max (d + 1) (Tree.nextSlot L)
  | [], hp => by obtain ⟨_, h⟩ := hp; cases h
  | (q, ℓ) :: L, hp => by
      simp only [Tree.modify]
      split_ifs with e
      · rfl
      · have hp' : Tree.Has L p := by
          obtain ⟨ℓ', h⟩ := hp
          simp only [Tree.at, if_neg e] at h
          exact ⟨ℓ', h⟩
        simp only [Tree.nextSlot]
        rw [Tree.nextSlot_bind d T p L hp', Layer.slotTop_max]

/-! ## Moving contexts -/

/-- ⭐**A context moved into another**, with the same next bound name. -/
structure Ctx.Moves (ρ : Pos → Pos) (Γ Γ' : Ctx) (ν : Root → Name) : Prop where
  view : Γ.toView.Moves ρ Γ'.toView ν
  sd : Γ.sd = Γ'.sd

namespace Ctx.Moves

variable {ρ : Pos → Pos} {ν : Root → Name} {Γ Γ' : Ctx}

theorem has (h : Γ.Moves ρ Γ' ν) {p : Pos} (hp : Γ.tree.Has p) : Γ'.tree.Has (ρ p) :=
  h.view.tree.has hp

/-- ⭐**Into `ν_m`**: its new branch goes to the image's. -/
theorem nu (h : Γ.Moves ρ Γ' ν) (m : Pos) (hm : Γ.tree.Has m) :
    (Γ.nu m hm).Moves (upd ρ (Γ.newAt m) (Γ'.newAt (ρ m))) (Γ'.nu (ρ m) (h.has hm)) ν := by
  refine ⟨⟨?_, h.view.tree.addFresh Γ.good Γ'.good hm (fun e => e)⟩, h.sd⟩
  change Γ'.focus = upd ρ (Γ.newAt m) (Γ'.newAt (ρ m)) Γ.focus
  rw [upd_ne (Γ.toView.ne_newAt Γ.here m), h.view.focus]

theorem goto (h : Γ.Moves ρ Γ' ν) (t : Pos) (ha : Γ.tree.Arrow Γ.focus t)
    (ha' : Γ'.tree.Arrow Γ'.focus (ρ t)) : (Γ.goto t ha).Moves ρ (Γ'.goto (ρ t) ha') ν :=
  ⟨h.view.at t ha.has.2 ha'.has.2, h.sd⟩

theorem openW (h : Γ.Moves ρ Γ' ν) (y : Addr) (hy : ∃ X, Γ.tree.Wit y X)
    (hy' : ∃ X, Γ'.tree.Wit (y.move ρ ν) X) :
    (Γ.openW y hy).Moves ρ (Γ'.openW (y.move ρ ν) hy') ν := by
  refine ⟨h.view.openW y hy hy', ?_⟩
  change (Γ.tree.openW y).nextSlot = (Γ'.tree.openW _).nextSlot
  rw [Tree.nextSlot_openW, Tree.nextSlot_openW]
  exact h.sd

theorem bind (h : Γ.Moves ρ Γ' ν) (T : Ty) (hT : Γ.tree.SuppTy T)
    (hT' : Γ'.tree.SuppTy (T.move ρ ν)) : (Γ.bind T hT).Moves ρ (Γ'.bind (T.move ρ ν) hT') ν := by
  refine ⟨?_, ?_⟩
  · change (Γ.toView.bind Γ.sd (Tree.slotsBelow_nextSlot _) T hT).Moves ρ
      (Γ'.toView.bind Γ'.sd (Tree.slotsBelow_nextSlot _) _ hT') ν
    have key : ∀ {d d' : ℕ} (e : d = d') (hd : Γ.tree.SlotsBelow d)
        (hd' : Γ'.tree.SlotsBelow d'),
        (Γ.toView.bind d hd T hT).Moves ρ (Γ'.toView.bind d' hd' (T.move ρ ν) hT') ν := by
      intro d d' e hd hd'
      subst e
      exact h.view.bind hd hd' T hT hT'
    exact key h.sd _ _
  · change (Γ.tree.modify _ Γ.focus).nextSlot = (Γ'.tree.modify _ Γ'.focus).nextSlot
    rw [Tree.nextSlot_bind _ _ _ _ Γ.here, Tree.nextSlot_bind _ _ _ _ Γ'.here]
    have e2 : Γ.tree.nextSlot = Γ'.tree.nextSlot := h.sd
    unfold Ctx.sd
    rw [e2]

end Ctx.Moves

/-! ## Moving formulas -/

/-- Moving relation applications. -/
def Rel.move {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν) :
    {n : ℕ} → Rel σ V n → Rel σ V' n
  | _, .R r => .R r
  | _, .eval r t => .eval (Rel.move h r) (Term.move h t)

/-- ⭐**Moving formulas.** -/
def WFF.move : {Γ : Ctx} → {ρ : Pos → Pos} → {ν : Root → Name} → {Γ' : Ctx} → Γ.Moves ρ Γ' ν →
    WFF σ Γ → WFF σ Γ'
  | _, _, _, _, h, .atom r => .atom (Rel.move h.view r)
  | _, _, _, _, h, .eq s t => .eq (Term.move h.view s) (Term.move h.view t)
  | _, _, _, _, _, .top => .top
  | _, _, _, _, _, .bot => .bot
  | _, _, _, _, h, .and φ ψ => .and (WFF.move h φ) (WFF.move h ψ)
  | _, _, _, _, h, .or φ ψ => .or (WFF.move h φ) (WFF.move h ψ)
  | _, _, _, _, h, .imp φ ψ => .imp (WFF.move h φ) (WFF.move h ψ)
  | Γ, ρ, ν, Γ', h, .all T hT φ =>
      have hT' : Γ'.toView.WfTy (T.move ρ ν) := by
        have := hT.move h.view.tree Γ.good Γ'.good Γ.here
        rw [← h.view.focus] at this
        exact this
      .all (T.move ρ ν) hT' (WFF.move (h.bind T _ _) φ)
  | Γ, ρ, ν, Γ', h, .ex T hT φ =>
      have hT' : Γ'.toView.WfTy (T.move ρ ν) := by
        have := hT.move h.view.tree Γ.good Γ'.good Γ.here
        rw [← h.view.focus] at this
        exact this
      .ex (T.move ρ ν) hT' (WFF.move (h.bind T _ _) φ)
  | _, _, _, _, h, .nu m hm φ => .nu _ (h.has hm) (WFF.move (h.nu m hm) φ)
  | Γ, ρ, _, Γ', h, .goto t ha φ =>
      have ha' : Γ'.tree.Arrow Γ'.focus (ρ t) := h.view.focus ▸ h.view.tree.arrow ha
      .goto (ρ t) ha' (WFF.move (h.goto t ha ha') φ)
  | _, ρ, ν, Γ', h, .opn y hy φ =>
      have hy' : ∃ X, Γ'.tree.Wit (y.move ρ ν) X := hy.elim fun _ hX => ⟨_, h.view.tree.wit hX⟩
      .opn (y.move ρ ν) hy' (WFF.move (h.openW y hy hy') φ)

end V14
