import QML.QML_v14_Move

/-!
# QML v14 — moving terms

As V13's `Term.move` (`QML_v13_Move`), with the type moved too.  At the introductions that close
(`nutm`, `diatm`) the moved type is the moved body's type closed over the new branch: moving
commutes with closing, since no old position goes where the new branch goes
(`View.Moves.close`).  That is the one cast.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

namespace View.Moves

variable {ρ : Pos → Pos} {ν : Root → Name} {V V' : View}

/-- Into `◇⁰`, with the target's content given up to equality. -/
theorem openW' (h : V.Moves ρ V' ν) (y : Addr) (hy : ∃ X, V.tree.Wit y X) {y' : Addr}
    (e : y.move ρ ν = y') (hy' : ∃ X, V'.tree.Wit y' X) :
    (V.openW y hy).Moves ρ (V'.openW y' hy') ν := by
  subst e
  exact h.openW y hy hy'

/-- ⭐**Moving commutes with closing over a new branch**: no old position goes where the new
    branch goes, numbered by any fresh number. -/
theorem _root_.V14.Tree.Moves.closeB {L L' : Tree} (h : Tree.Moves ρ L L' ν) {bd bd' : ℕ}
    (hg : L.Good bd) (hb' : L'.FreshB bd') (m : Pos) {f : Bool} {B : V14.Ty}
    (hB : (L.add (bd :: m) f).SuppTy B) :
    (B.move (upd ρ (bd :: m) (bd' :: ρ m)) ν).abst 0 (bd' :: ρ m) =
      (B.abst 0 (bd :: m)).move ρ ν := by
  have hc : ¬ L.Has (bd :: m) := fun h' => Nat.lt_irrefl _ (hg.boxes _ h' _ List.mem_cons_self)
  have hold : ∀ q, L.Has q → upd ρ (bd :: m) (bd' :: ρ m) q = ρ q := fun q hq =>
    upd_ne fun e => hc (e ▸ hq)
  have hs := Tree.suppTy_abst_add hB
  rw [Ty.move_congr (ρ' := upd ρ (bd :: m) (bd' :: ρ m)) (ν' := ν) (fun q hq => (hold q hq).symm)
    (fun r hr => ⟨(hold _ hr.has).symm, rfl⟩) hs]
  rw [Ty.abst_move (P := (L.add (bd :: m) f).Has) (Q := (L.add (bd :: m) f).HasRoot)
    (fun q hq hqc => ?_) hB, upd_self]
  rw [upd_self, hold q ((Tree.has_add hq).resolve_left hqc)]
  intro e
  have h' := h.has ((Tree.has_add hq).resolve_left hqc)
  rw [e] at h'
  exact hb' _ h' List.mem_cons_self

/-- Moving commutes with closing over the next new branch. -/
theorem _root_.V14.Tree.Moves.close {L L' : Tree} (h : Tree.Moves ρ L L' ν) {bd bd' : ℕ}
    (hg : L.Good bd) (hg' : L'.Good bd') (m : Pos) {f : Bool} {B : V14.Ty}
    (hB : (L.add (bd :: m) f).SuppTy B) :
    (B.move (upd ρ (bd :: m) (bd' :: ρ m)) ν).abst 0 (bd' :: ρ m) =
      (B.abst 0 (bd :: m)).move ρ ν :=
  h.closeB hg (hg'.freshB (Nat.le_refl _)) m hB

/-- ⭐**Moving commutes with closing over a term's new branch.** -/
theorem close (h : V.Moves ρ V' ν) {B : V14.Ty} (hB : V.child.tree.SuppTy B) :
    (B.move (upd ρ V.c V'.c) ν).abst 0 V'.c = (B.abst 0 V.c).move ρ ν := by
  have := h.tree.close V.good V'.good V.focus hB
  rw [← h.focus] at this
  exact this

/-- Seen from another position, given up to equality. -/
theorem at' (h : V.Moves ρ V' ν) (t : Pos) (ht : V.tree.Has t) {t' : Pos} (e : ρ t = t')
    (ht' : V'.tree.Has t') : (V.at t ht).Moves ρ (V'.at t' ht') ν := by
  subst e
  exact h.at t ht ht'

/-- The possible content a moved possible object is built on. -/
theorem contC_move (_h : V.Moves ρ V' ν) {x : Addr} {X : V14.Ty} (hx : V.Ty x (.dia X)) :
    (V.contC x).move (upd ρ V.c V'.c) ν = V'.contC (x.move ρ ν) := by
  have hc : ¬ V.tree.Has V.c := V.not_has_bd _
  have hold : ∀ q, V.tree.Has q → upd ρ V.c V'.c q = ρ q := fun q hq =>
    upd_ne fun e => hc (e ▸ hq)
  simp only [View.contC, Addr.move, Step.move, WRef.move, upd_self]
  rw [Addr.move_congr (ρ' := ρ) (ν' := ν) (fun q hq => hold q hq)
    (fun r hr => ⟨hold _ hr.has, rfl⟩) (V.good.ref hx.2).1]

end View.Moves

/-! ## Moving well-formed types -/

/-- ⭐**A well-formed type moves to a well-formed type.**  Under `ν` and `◇`, each fresh branch
    of the target is reached from the source's next branch, along the move sending one to the
    other. -/
theorem Tree.WfTy.move {ν : Root → Name} {L : Tree} {p : Pos} {A : Ty} (hA : L.WfTy p A) :
    ∀ {ρ : Pos → Pos} {L' : Tree} {bd bd' : ℕ}, Tree.Moves ρ L L' ν → L.Good bd → L'.Good bd' →
      L.Has p → L'.WfTy (ρ p) (A.move ρ ν) := by
  induction hA with
  | base => intros; exact .base
  | unit => intros; exact .unit
  | prod _ _ ih₁ ih₂ =>
      intro _ _ _ _ h hg hg' hp
      exact .prod (ih₁ h hg hg' hp) (ih₂ h hg hg' hp)
  | @nu L p B hB ih =>
      intro ρ L' bd bd' h hg hg' hp
      have hs : B.Supp L.Has L.HasRoot 1 := (Tree.WfTy.nu hB).supp hg hp
      refine .nu fun b' hb' => ?_
      have hc : ¬ L.Has (bd :: p) := fun h' => hg.freshB (Nat.le_refl _) _ h' List.mem_cons_self
      have hold : ∀ q, L.Has q → upd ρ (bd :: p) (b' :: ρ p) q = ρ q := fun q hq =>
        upd_ne fun e => hc (e ▸ hq)
      have ih' := ih bd (hg.freshB (Nat.le_refl _))
        (h.addFreshB hg hb' hp (f := false) (f' := false) (fun e => e))
        (hg.addB hp (Nat.le_refl _) false) (hg'.addF (h.has hp) hb' false)
        ((Tree.le_add hc false).sk.has _ hp)
      rw [hold p hp, Ty.inst_move, upd_self, Ty.move_congr (ρ' := ρ) (ν' := ν) hold
        (fun r hr => ⟨hold _ hr.has, rfl⟩) hs] at ih'
      exact ih'
  | «at» ha _ ih =>
      intro _ _ _ _ h hg hg' _
      exact .at (h.arrow ha) (ih h hg hg' (Tree.Arrow.has ha).2)
  | @opn L p y X B hy _ ih =>
      intro ρ L' bd bd' h hg hg' hp
      exact .opn (h.wit hy) (ih (h.openW y) (hg.openW ⟨X, hy⟩)
        (hg'.openW ⟨_, h.wit hy⟩) ((Tree.le_openW L y).sk.has _ hp))
  | @dia L p A hA ih =>
      intro ρ L' bd bd' h hg hg' hp
      have hs : A.Supp L.Has L.HasRoot 1 := (Tree.WfTy.dia hA).supp hg hp
      refine .dia fun b' hb' => ?_
      have hc : ¬ L.Has (bd :: p) := fun h' => hg.freshB (Nat.le_refl _) _ h' List.mem_cons_self
      have hold : ∀ q, L.Has q → upd ρ (bd :: p) (b' :: ρ p) q = ρ q := fun q hq =>
        upd_ne fun e => hc (e ▸ hq)
      have ih' := ih bd (hg.freshB (Nat.le_refl _))
        (h.addFreshB hg hb' hp (f := false) (f' := false) (fun e => e))
        (hg.addB hp (Nat.le_refl _) false) (hg'.addF (h.has hp) hb' false)
        ⟨Layer.new false, if_pos rfl⟩
      rw [upd_self, Ty.inst_move, upd_self, Ty.move_congr (ρ' := ρ) (ν' := ν) hold
        (fun r hr => ⟨hold _ hr.has, rfl⟩) hs] at ih'
      exact ih'

/-! ## Moving terms -/

mutual
  /-- Moving function applications. -/
  def Func.move {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν) :
      {n : ℕ} → Func σ V n → Func σ V' n
    | _, .F f => .F f
    | _, .eval f t => .eval (Func.move h f) (Term.move h t)

  /-- ⭐**Moving terms**, their types moved. -/
  def Term.move {ρ : Pos → Pos} {ν : Root → Name} {V V' : View} (h : V.Moves ρ V' ν) :
      {T : Ty} → Term σ V T → Term σ V' (T.move ρ ν)
    | _, .var v hv => .var (v.move ρ ν) (h.ty hv)
    | _, .func f => .func (Func.move h f)
    | _, .unit => .unit
    | _, .pair t s => .pair (Term.move h t) (Term.move h s)
    | _, .nutm (B := B) t =>
        have e : Ty.nu ((B.move (upd ρ V.c V'.c) ν).abst 0 V'.c) =
            Ty.move ρ ν (.nu (B.abst 0 V.c)) := congrArg Ty.nu (h.close (Term.suppTy t))
        e ▸ .nutm (Term.move h.child t)
    | _, .atm t ha u =>
        have ha' : V'.tree.Arrow V'.focus (ρ t) := h.focus ▸ h.tree.arrow ha
        .atm (ρ t) ha' (Term.move (h.at t ha.has.2 ha'.has.2) u)
    | _, .opm y hy u =>
        have hy' : ∃ X, V'.tree.Wit (y.move ρ ν) X := hy.elim fun _ hX => ⟨_, h.tree.wit hX⟩
        .opm (y.move ρ ν) hy' (Term.move (h.openW y hy hy') u)
    | _, .diatm (A := A) x hx hA u =>
        have hx' : ∃ X, V'.Ty (x.move ρ ν) (.dia X) := hx.elim fun _ hX => ⟨_, h.ty hX⟩
        have hm : (V.diaBody x hx).Moves (upd ρ V.c V'.c) (V'.diaBody (x.move ρ ν) hx') ν :=
          (h.child.at' V.c V.child_has_c (upd_self _ _ _) V'.child_has_c).openW' _ _
            (hx.elim fun _ hX => h.contC_move hX) _
        have e : Ty.dia ((A.move (upd ρ V.c V'.c) ν).abst 0 V'.c) =
            Ty.move ρ ν (.dia (A.abst 0 V.c)) :=
          congrArg Ty.dia (h.close (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u)))
        have hA' : V'.child.tree.WfTy V'.c (A.move (upd ρ V.c V'.c) ν) := by
          have := hA.move h.child.tree V.child.good V'.child.good V.child_has_c
          rwa [upd_self] at this
        e ▸ .diatm (x.move ρ ν) hx' hA' (Term.move hm u)
end

end V14
