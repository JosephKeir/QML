import QML.QML_v14_MoveTerm
import QML.QML_v14_WFF

/-!
# QML v14 — moving types, contexts and formulas

* (`Tree.WfTy.move` is in `QML_v14_MoveTerm`: `diatm` carries a well-formed type.)
* `Ctx.Moves`: a view map with the same next bound name, passing into `ν_m`, `goto`, `◇⁰` and
  binders.
* ⭐`WFF.move`.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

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

theorem bind (h : Γ.Moves ρ Γ' ν) (T : Ty) (hT : Γ.toView.WfTy T)
    (hT' : Γ'.toView.WfTy (T.move ρ ν)) : (Γ.bind T hT).Moves ρ (Γ'.bind (T.move ρ ν) hT') ν := by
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
