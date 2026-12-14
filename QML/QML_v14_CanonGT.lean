import QML.QML_v14_CanonModel
import QML.QML_v14_CanonRen

/-!
# QML v14 — generalised terms

`docs/v14-plan.md` §7.2g, the canonical closure.  A **generalised term** (`GT`) of a type at a
position of a tree is shaped like the type's objects (`Frame.Dom`): a pair at products, nothing at
`𝟙`, one at `q` for `@q A` (with no arrow asked: `@` is transparent), and a term formed at the
position for a base, `ν`- or `◇`-type.  Every term is one (`GT.ofTerm`); one whose type's spine
is well formed along the tree's arrows is a term again (`GT.toTerm`).

In the canonical model a generalised term moved into a stage has an object (`Canon.gom`), read off
its terms' values (`Canon.tob`).  It depends only on where the move sends the tree
(`Canon.gom_agree`), and agrees with the terms' (`Canon.gom_ofTerm`, `Canon.gom_toTerm`) and with
weakening (`Canon.gom_wk`).
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Generalised terms -/

/-- ⭐**Generalised terms** over a tree, at a position, of a type. -/
def GTb (σ : Signature) (L : Tree) (bd : ℕ) (hg : L.Good bd) : Pos → Ty → Type
  | p, .base => (hp : L.Has p) ×' Term σ ⟨L, bd, p, hg, hp⟩ .base
  | _, .unit => PUnit
  | p, .prod A B => GTb σ L bd hg p A × GTb σ L bd hg p B
  | p, .nu B => (hp : L.Has p) ×' Term σ ⟨L, bd, p, hg, hp⟩ (.nu B)
  | _, .at (.free q) A => GTb σ L bd hg q A
  | _, .at (.bnd _) _ => PEmpty
  | p, .dia A => (hp : L.Has p) ×' Term σ ⟨L, bd, p, hg, hp⟩ (.dia A)

/-- Generalised terms over a view's tree (its focus aside). -/
abbrev GT (σ : Signature) (V : View) : Pos → Ty → Type := GTb σ V.tree V.bd V.good

/-- ⭐**A term as a generalised term.** -/
def GT.ofTerm : {V : View} → {T : Ty} → Term σ V T → GT σ V V.focus T
  | V, _, .var v hv => ⟨V.here, .var v hv⟩
  | V, _, .func f => ⟨V.here, .func f⟩
  | _, _, .unit => PUnit.unit
  | _, _, .pair a b => (GT.ofTerm a, GT.ofTerm b)
  | V, _, .nutm t => ⟨V.here, .nutm t⟩
  | V, _, .atm q ha u => (GT.ofTerm (V := V.at q ha.has.2) u : GTb σ V.tree V.bd V.good q _)
  | V, _, .diatm x hx hA u => ⟨V.here, .diatm x hx hA u⟩

/-- ⭐**A generalised term along a well-formed spine, as a term.** -/
def GT.toTerm {L : Tree} {bd : ℕ} {hg : L.Good bd} :
    {p : Pos} → {T : Ty} → GTb σ L bd hg p T → T.SpineL L p → (hp : L.Has p) →
      Term σ ⟨L, bd, p, hg, hp⟩ T
  | _, .base, ⟨_, t⟩, _, _ => t
  | _, .unit, _, _, _ => .unit
  | _, .prod _ _, (a, b), ⟨ha, hb⟩, hp => .pair (GT.toTerm a ha hp) (GT.toTerm b hb hp)
  | _, .nu _, ⟨_, t⟩, _, _ => t
  | _, .at (.free q) A, G, ⟨ha, hs⟩, _ =>
      .atm q ha (GT.toTerm (p := q) (T := A) G hs ha.has.2)
  | _, .dia _, ⟨_, t⟩, _, _ => t

/-- ⭐**A generalised term in a larger tree.** -/
def GT.wk {L L' : Tree} {bd bd' : ℕ} {hg : L.Good bd} {hg' : L'.Good bd'} (hle : L.Le L') :
    {p : Pos} → {T : Ty} → GTb σ L bd hg p T → GTb σ L' bd' hg' p T
  | p, .base, ⟨hp, t⟩ => ⟨hle.sk.has _ hp, Term.wkTo (V := ⟨L, bd, p, hg, hp⟩)
      (W := ⟨L', bd', p, hg', hle.sk.has _ hp⟩) rfl hle t⟩
  | _, .unit, _ => PUnit.unit
  | _, .prod _ _, (a, b) => (GT.wk hle a, GT.wk hle b)
  | p, .nu _, ⟨hp, t⟩ => ⟨hle.sk.has _ hp, Term.wkTo (V := ⟨L, bd, p, hg, hp⟩)
      (W := ⟨L', bd', p, hg', hle.sk.has _ hp⟩) rfl hle t⟩
  | _, .at (.free q) A, G => GT.wk hle (p := q) (T := A) G
  | p, .dia _, ⟨hp, t⟩ => ⟨hle.sk.has _ hp, Term.wkTo (V := ⟨L, bd, p, hg, hp⟩)
      (W := ⟨L', bd', p, hg', hle.sk.has _ hp⟩) rfl hle t⟩

/-- Two moves agreeing on the tree, into equal views, move a term alike. -/
theorem Term.move_agree' {V W W' : View} {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} (ev : W = W')
    (N : V.Moves ρ W ν) (N' : V.Moves ρ' W' ν') (e : ∀ p, V.tree.Has p → ρ p = ρ' p)
    (en : ∀ r, V.tree.HasRoot r → ν r = ν' r) {T : Ty} (t : Term σ V T) :
    HEq (Term.move N t) (Term.move N' t) := by
  subst ev
  exact Term.move_agree N N' e en t

/-! ## Objects in the canonical model -/

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)} {hSer : Serial g}

/-- ⭐**A stage term's object**, at its own world. -/
noncomputable def tob {n : ℕ} {p : Pos} {h : (g.L n).Has p} {T : Ty}
    (t : Term σ (g.cx n p h).toView T) : (frame g S hSer).Obj :=
  ⟨⟨p, n, h⟩, csem g ⟨p, n, h⟩ T, val (S := S) (hSer := hSer) T (w := ⟨p, n, h⟩) t⟩

theorem tob_heq {n : ℕ} {p p' : Pos} {h : (g.L n).Has p} {h' : (g.L n).Has p'} {T T' : Ty}
    {t : Term σ (g.cx n p h).toView T} {t' : Term σ (g.cx n p' h').toView T'} (ep : p = p')
    (eT : T = T') (ht : HEq t t') : tob (S := S) (hSer := hSer) t = tob t' := by
  subst ep eT
  cases ht
  rfl

theorem tob_wk {n m : ℕ} (hm : n ≤ m) {p : Pos} {h : (g.L n).Has p} {h' : (g.L m).Has p}
    {T : Ty} (t : Term σ (g.cx n p h).toView T) :
    tob (S := S) (hSer := hSer) (t.wk (Grow.cx_inc hm h h')) = tob t := by
  exact congrArg (fun x => (⟨⟨p, n, h⟩, csem g ⟨p, n, h⟩ T, x⟩ : (frame g S hSer).Obj))
    (val_wk T hm (w := ⟨p, n, h⟩) t)

/-- A move into a stage, then into a later one. -/
theorem stage_moves {L : Tree} {ρ : Pos → Pos} {ν : Root → Name} {n m : ℕ} (hm : n ≤ m)
    (N : Tree.Moves ρ L (g.L n) ν) : Tree.Moves ρ L (g.L m) ν :=
  N.comp (Tree.Moves.of_le (g.mono hm))

/-- The view of a stage at a position, as a move's target. -/
abbrev stageAt (g : Grow) (n : ℕ) (p : Pos) (h : (g.L n).Has p) : View := (g.cx n p h).toView

/-- ⭐**A term moved into stages: its object depends only on where the tree goes.** -/
theorem tob_move_agree {V : View} {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} {n n' : ℕ}
    (N : Tree.Moves ρ V.tree (g.L n) ν) (N' : Tree.Moves ρ' V.tree (g.L n') ν')
    (e : ∀ p, V.tree.Has p → ρ p = ρ' p) (en : ∀ r, V.tree.HasRoot r → ν r = ν' r)
    {T : Ty} (t : Term σ V T) :
    tob (S := S) (hSer := hSer) (Term.move (⟨rfl, N⟩ : V.Moves ρ
      (stageAt g n (ρ V.focus) (N.has V.here)) ν) t) =
    tob (Term.move (⟨rfl, N'⟩ : V.Moves ρ' (stageAt g n' (ρ' V.focus) (N'.has V.here)) ν') t) := by
  have l₁ := Nat.le_max_left n n'
  have l₂ := Nat.le_max_right n n'
  have hf := e _ V.here
  have h₁ : (g.L (max n n')).Has (ρ V.focus) := Grow.has_up l₁ (N.has V.here)
  have h₂ : (g.L (max n n')).Has (ρ' V.focus) := Grow.has_up l₂ (N'.has V.here)
  rw [← tob_wk l₁ (h' := h₁), ← tob_wk l₂ (h' := h₂)]
  refine tob_heq hf (Ty.move_congr e (fun r hr => ⟨e _ hr.has, en r hr⟩) (Term.suppTy t)) ?_
  have M₁ : V.Moves ρ (stageAt g _ (ρ V.focus) h₁) ν := ⟨rfl, stage_moves l₁ N⟩
  have M₂ : V.Moves ρ' (stageAt g _ (ρ' V.focus) h₂) ν' := ⟨rfl, stage_moves l₂ N'⟩
  have k₁ := Term.move_move (⟨rfl, N⟩ : V.Moves ρ (stageAt g n (ρ V.focus) (N.has V.here)) ν)
    (Grow.cx_inc l₁ (N.has V.here) h₁).moves.view M₁ rfl (fun _ _ => rfl) (fun _ _ => rfl) t
  have k₂ := Term.move_move (⟨rfl, N'⟩ : V.Moves ρ' (stageAt g n' (ρ' V.focus) (N'.has V.here)) ν')
    (Grow.cx_inc l₂ (N'.has V.here) h₂).moves.view M₂ rfl (fun _ _ => rfl) (fun _ _ => rfl) t
  refine (Term.wk_heq _ _).trans (k₁.trans (HEq.trans ?_ (k₂.symm.trans (Term.wk_heq _ _).symm)))
  have ev : stageAt g (max n n') (ρ V.focus) h₁ = stageAt g (max n n') (ρ' V.focus) h₂ := by
    simp only [stageAt, Grow.cx, Ctx.place, hf]
  exact Term.move_agree' ev M₁ M₂ e en t

/-! ## Objects of generalised terms -/

theorem obj_prod {F : Frame.{u} σ} {w w' : F.W} {S₁ S₂ S₁' S₂' : SemTy F.W} {a : F.Dom w S₁}
    {b : F.Dom w S₂} {a' : F.Dom w' S₁'} {b' : F.Dom w' S₂'}
    (h₁ : (⟨w, S₁, a⟩ : F.Obj) = ⟨w', S₁', a'⟩) (h₂ : (⟨w, S₂, b⟩ : F.Obj) = ⟨w', S₂', b'⟩) :
    (⟨w, .prod S₁ S₂, ((a, b) : F.Dom w S₁ × F.Dom w S₂)⟩ : F.Obj) =
      ⟨w', .prod S₁' S₂', ((a', b') : F.Dom w' S₁' × F.Dom w' S₂')⟩ := by
  cases h₁
  cases h₂
  rfl

theorem obj_at {F : Frame.{u} σ} {w w' v v' : F.W} {S S' : SemTy F.W} {d : F.Dom v S}
    {d' : F.Dom v' S'} (h : (⟨v, S, d⟩ : F.Obj) = ⟨v', S', d'⟩) (hw : w = w') :
    (⟨w, .at v S, d⟩ : F.Obj) = ⟨w', .at v' S', d'⟩ := by
  cases h
  cases hw
  rfl

theorem obj_dom {F : Frame.{u} σ} {w : F.W} {S : SemTy F.W} {d d' : F.Dom w S}
    (h : (⟨w, S, d⟩ : F.Obj) = ⟨w, S, d'⟩) : d = d' := by
  cases h
  rfl

/-- An object of a stage position's world, read at the position's world. -/
theorem obj_wd {n : ℕ} {p : Pos} (h : (g.L n).Has p) (T : Ty)
    (x : (frame g S hSer).Dom ⟨p, n, h⟩ (csem g ⟨p, n, h⟩ T)) :
    (⟨wd g p, csem g (wd g p) T, cast (dom_eq h T) x⟩ : (frame g S hSer).Obj) =
      ⟨⟨p, n, h⟩, csem g ⟨p, n, h⟩ T, x⟩ := by
  have : ∀ (w : g.World) (_ : (⟨p, n, h⟩ : g.World) = w)
      (c : (frame g S hSer).Dom ⟨p, n, h⟩ (csem g ⟨p, n, h⟩ T) =
        (frame g S hSer).Dom w (csem g w T)),
      (⟨w, csem g w T, cast c x⟩ : (frame g S hSer).Obj) = ⟨⟨p, n, h⟩, csem g ⟨p, n, h⟩ T, x⟩ := by
    intro w e c
    subst e
    rfl
  exact this _ (wd_stage h).symm _

variable {L : Tree} {bd : ℕ} {hg : L.Good bd}

/-- ⭐**A generalised term moved into a stage, valued.** -/
noncomputable def gm {ρ : Pos → Pos} {ν : Root → Name} {n : ℕ} (N : Tree.Moves ρ L (g.L n) ν) :
    {p : Pos} → {T : Ty} → GTb σ L bd hg p T →
      (frame g S hSer).Dom (wd g (ρ p)) (csem g (wd g (ρ p)) (T.move ρ ν))
  | p, .base, ⟨hp, t⟩ => cast (dom_eq (N.has hp) _) (val _ (w := ⟨ρ p, n, N.has hp⟩)
      (Term.move (⟨rfl, N⟩ : View.Moves ρ ⟨L, bd, p, hg, hp⟩ (stageAt g n (ρ p) (N.has hp)) ν) t))
  | _, .unit, _ => PUnit.unit
  | _, .prod _ _, (a, b) => (gm N a, gm N b)
  | p, .nu _, ⟨hp, t⟩ => cast (dom_eq (N.has hp) _) (val _ (w := ⟨ρ p, n, N.has hp⟩)
      (Term.move (⟨rfl, N⟩ : View.Moves ρ ⟨L, bd, p, hg, hp⟩ (stageAt g n (ρ p) (N.has hp)) ν) t))
  | _, .at (.free q) A, G => gm N (p := q) (T := A) G
  | _, .at (.bnd _) _, G => PEmpty.elim G
  | p, .dia _, ⟨hp, t⟩ => cast (dom_eq (N.has hp) _) (val _ (w := ⟨ρ p, n, N.has hp⟩)
      (Term.move (⟨rfl, N⟩ : View.Moves ρ ⟨L, bd, p, hg, hp⟩ (stageAt g n (ρ p) (N.has hp)) ν) t))

/-- ⭐**A generalised term moved into a stage: its object.** -/
noncomputable def gom {ρ : Pos → Pos} {ν : Root → Name} {n : ℕ} (N : Tree.Moves ρ L (g.L n) ν)
    {p : Pos} {T : Ty} (G : GTb σ L bd hg p T) : (frame g S hSer).Obj :=
  ⟨wd g (ρ p), csem g (wd g (ρ p)) (T.move ρ ν), gm N G⟩

/-- A term at a position, as a piece: its moved term's object. -/
theorem gom_piece {ρ : Pos → Pos} {ν : Root → Name} {n : ℕ} (N : Tree.Moves ρ L (g.L n) ν)
    {p : Pos} (hp : L.Has p) {T : Ty} (t : Term σ ⟨L, bd, p, hg, hp⟩ T)
    (G : GTb σ L bd hg p T)
    (hG : gm (S := S) (hSer := hSer) N G = cast (dom_eq (N.has hp) _)
      (val _ (w := ⟨ρ p, n, N.has hp⟩) (Term.move (⟨rfl, N⟩ : View.Moves ρ ⟨L, bd, p, hg, hp⟩
        (stageAt g n (ρ p) (N.has hp)) ν) t))) :
    gom (S := S) (hSer := hSer) N G =
      tob (Term.move (⟨rfl, N⟩ : View.Moves ρ ⟨L, bd, p, hg, hp⟩
        (stageAt g n (ρ p) (N.has hp)) ν) t) := by
  unfold gom
  rw [hG]
  exact obj_wd (n := n) (N.has hp) _ _

/-- ⭐**A generalised term's object depends only on where the tree goes.** -/
theorem gom_agree {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} {n n' : ℕ}
    (N : Tree.Moves ρ L (g.L n) ν) (N' : Tree.Moves ρ' L (g.L n') ν')
    (e : ∀ p, L.Has p → ρ p = ρ' p) (en : ∀ r, L.HasRoot r → ν r = ν' r) :
    ∀ {p : Pos} {T : Ty} (G : GTb σ L bd hg p T), L.Has p → T.Supp L.Has L.HasRoot 0 →
      gom (S := S) (hSer := hSer) N G = gom N' G
  | p, .base, ⟨hp, t⟩, _, _ => by
      rw [gom_piece N hp t _ rfl, gom_piece N' hp t _ rfl]
      exact tob_move_agree (V := ⟨L, bd, p, hg, hp⟩) N N' e en t
  | p, .unit, _, hp, _ => by
      change (⟨wd g (ρ p), .unit, PUnit.unit⟩ : (frame g S hSer).Obj) =
        ⟨wd g (ρ' p), .unit, PUnit.unit⟩
      rw [e p hp]
  | p, .prod A B, (a, b), hp, hT =>
      obj_prod (F := frame g S hSer) (gom_agree N N' e en (T := A) a hp hT.1)
        (gom_agree N N' e en (T := B) b hp hT.2)
  | p, .nu _, ⟨hp, t⟩, _, _ => by
      rw [gom_piece N hp t _ rfl, gom_piece N' hp t _ rfl]
      exact tob_move_agree (V := ⟨L, bd, p, hg, hp⟩) N N' e en t
  | p, .at (.free q) A, G, hp, hT => by
      change (⟨wd g (ρ p), .at (wd g (ρ q)) (csem g (wd g (ρ q)) (A.move ρ ν)),
        gm (S := S) (hSer := hSer) N (p := q) (T := A) G⟩ : (frame g S hSer).Obj) =
        ⟨wd g (ρ' p), .at (wd g (ρ' q)) (csem g (wd g (ρ' q)) (A.move ρ' ν')),
          gm N' (p := q) (T := A) G⟩
      exact obj_at (F := frame g S hSer) (gom_agree N N' e en (p := q) (T := A) G hT.1 hT.2)
        (congrArg (wd g) (e p hp))
  | _, .at (.bnd _) _, G, _, _ => PEmpty.elim G
  | p, .dia _, ⟨hp, t⟩, _, _ => by
      rw [gom_piece N hp t _ rfl, gom_piece N' hp t _ rfl]
      exact tob_move_agree (V := ⟨L, bd, p, hg, hp⟩) N N' e en t

theorem _root_.V14.GT.ofTerm_toTerm :
    ∀ {p : Pos} {T : Ty} (G : GTb σ L bd hg p T) (hs : T.SpineL L p) (hp : L.Has p),
      GT.ofTerm (GT.toTerm G hs hp) = G
  | _, .base, ⟨_, t⟩, _, _ => by cases t <;> rfl
  | _, .unit, _, _, _ => rfl
  | _, .prod A B, (a, b), ⟨ha, hb⟩, hp => by
      change (GT.ofTerm (GT.toTerm a ha hp), GT.ofTerm (GT.toTerm b hb hp)) = (a, b)
      rw [GT.ofTerm_toTerm (T := A) a ha hp, GT.ofTerm_toTerm (T := B) b hb hp]
  | _, .nu _, ⟨_, t⟩, _, _ => by cases t; rfl
  | _, .at (.free q) A, G, ⟨ha, hs⟩, _ => GT.ofTerm_toTerm (p := q) (T := A) G hs ha.has.2
  | _, .dia _, ⟨_, t⟩, _, _ => by cases t; rfl

/-- ⭐**A term's generalised term has the term's object.** -/
theorem gom_ofTerm {ρ : Pos → Pos} {ν : Root → Name} {n : ℕ} :
    ∀ {V : View} (N : Tree.Moves ρ V.tree (g.L n) ν) {T : Ty} (t : Term σ V T),
      gom (S := S) (hSer := hSer) (L := V.tree) (bd := V.bd) (hg := V.good) N (GT.ofTerm t) =
        tob (Term.move (⟨rfl, N⟩ : V.Moves ρ (stageAt g n (ρ V.focus) (N.has V.here)) ν) t)
  | V, N, _, .var v hv => gom_piece N V.here (Term.var (V := V) v hv) _ rfl
  | V, N, _, .func f => gom_piece N V.here (Term.func (V := V) f) _ rfl
  | V, N, _, .unit => by
      change (⟨wd g (ρ V.focus), .unit, PUnit.unit⟩ : (frame g S hSer).Obj) =
        ⟨⟨ρ V.focus, n, N.has V.here⟩, .unit, PUnit.unit⟩
      rw [wd_stage (N.has V.here)]
  | V, N, _, .pair a b =>
      obj_prod (F := frame g S hSer) (gom_ofTerm N a) (gom_ofTerm N b)
  | V, N, _, .nutm t => gom_piece N V.here (Term.nutm (V := V) t) _ rfl
  | V, N, _, .atm (A := A) q ha u => by
      have hq : (g.L n).Has (ρ q) := N.has ha.has.2
      have ih := gom_ofTerm (V := V.at q ha.has.2) N u
      have e := obj_dom (F := frame g S hSer)
        (ih.trans (obj_wd (S := S) (hSer := hSer) hq (A.move ρ ν) _).symm)
      change (⟨wd g (ρ V.focus), .at (wd g (ρ q)) (csem g (wd g (ρ q)) (A.move ρ ν)),
        gm (S := S) (hSer := hSer) N (GT.ofTerm (V := V.at q ha.has.2) u)⟩ : (frame g S hSer).Obj) =
        ⟨⟨ρ V.focus, n, N.has V.here⟩, .at (wd g (ρ q)) (csem g (wd g (ρ q)) (A.move ρ ν)), _⟩
      rw [e]
      exact obj_at (F := frame g S hSer) rfl (wd_stage (N.has V.here))
  | V, N, _, .diatm x hx hA u => gom_piece N V.here (Term.diatm (V := V) x hx hA u) _ rfl

/-- ⭐**A generalised term along a well-formed spine has its term's object.** -/
theorem gom_toTerm {ρ : Pos → Pos} {ν : Root → Name} {n : ℕ} (N : Tree.Moves ρ L (g.L n) ν)
    {p : Pos} {T : Ty} (G : GTb σ L bd hg p T) (hs : T.SpineL L p) (hp : L.Has p) :
    gom (S := S) (hSer := hSer) N G =
      tob (Term.move (⟨rfl, N⟩ : View.Moves ρ ⟨L, bd, p, hg, hp⟩
        (stageAt g n (ρ p) (N.has hp)) ν) (GT.toTerm G hs hp)) := by
  have := gom_ofTerm (S := S) (hSer := hSer) (V := ⟨L, bd, p, hg, hp⟩) N (GT.toTerm G hs hp)
  rwa [GT.ofTerm_toTerm] at this

/-- A term weakened into a larger tree, then moved: moved along the composite. -/
theorem tob_wkTo {L' : Tree} {bd' : ℕ} {hg' : L'.Good bd'} (hle : L.Le L') {p : Pos}
    (hp : L.Has p) (hp' : L'.Has p) {ρ ν} {n : ℕ} (N : Tree.Moves ρ L' (g.L n) ν) {T : Ty}
    (t : Term σ ⟨L, bd, p, hg, hp⟩ T) :
    tob (S := S) (hSer := hSer) (Term.move (⟨rfl, N⟩ : View.Moves ρ ⟨L', bd', p, hg', hp'⟩
      (stageAt g n (ρ p) (N.has hp')) ν) (Term.wkTo (V := ⟨L, bd, p, hg, hp⟩)
        (W := ⟨L', bd', p, hg', hp'⟩) rfl hle t)) =
    tob (Term.move (⟨rfl, (Tree.Moves.of_le hle).comp N⟩ : View.Moves ρ ⟨L, bd, p, hg, hp⟩
      (stageAt g n (ρ p) (N.has hp')) ν) t) :=
  tob_heq rfl rfl ((Term.move_heq _ (Ty.move_id T).symm (Term.wkTo_heq _ _ t)).trans
    (Term.move_move _ _ _ rfl (fun _ _ => rfl) (fun _ _ => rfl) t))

/-- ⭐**A generalised term weakened**, moved along a map agreeing on the smaller tree: the same
    object. -/
theorem gom_wk {L' : Tree} {bd' : ℕ} {hg' : L'.Good bd'} (hle : L.Le L') {ρ ρ' : Pos → Pos}
    {ν ν' : Root → Name} {n n' : ℕ} (N : Tree.Moves ρ L (g.L n) ν)
    (N' : Tree.Moves ρ' L' (g.L n') ν') (e : ∀ p, L.Has p → ρ' p = ρ p)
    (en : ∀ r, L.HasRoot r → ν' r = ν r) :
    ∀ {p : Pos} {T : Ty} (G : GTb σ L bd hg p T), L.Has p → T.Supp L.Has L.HasRoot 0 →
      gom (S := S) (hSer := hSer) N' (GT.wk (hg' := hg') hle G) = gom N G
  | p, .base, ⟨hp, t⟩, _, _ => by
      rw [gom_piece N' (hle.sk.has _ hp) _ _ rfl, gom_piece N hp t _ rfl,
        tob_wkTo hle hp (hle.sk.has _ hp) N' t]
      exact tob_move_agree (V := ⟨L, bd, p, hg, hp⟩) ((Tree.Moves.of_le hle).comp N') N e en t
  | p, .unit, _, hp, _ => by
      change (⟨wd g (ρ' p), .unit, PUnit.unit⟩ : (frame g S hSer).Obj) =
        ⟨wd g (ρ p), .unit, PUnit.unit⟩
      rw [e p hp]
  | p, .prod A B, (a, b), hp, hT =>
      obj_prod (F := frame g S hSer) (gom_wk hle N N' e en (T := A) a hp hT.1)
        (gom_wk hle N N' e en (T := B) b hp hT.2)
  | p, .nu _, ⟨hp, t⟩, _, _ => by
      rw [gom_piece N' (hle.sk.has _ hp) _ _ rfl, gom_piece N hp t _ rfl,
        tob_wkTo hle hp (hle.sk.has _ hp) N' t]
      exact tob_move_agree (V := ⟨L, bd, p, hg, hp⟩) ((Tree.Moves.of_le hle).comp N') N e en t
  | p, .at (.free q) A, G, hp, hT => by
      change (⟨wd g (ρ' p), .at (wd g (ρ' q)) (csem g (wd g (ρ' q)) (A.move ρ' ν')),
        gm (S := S) (hSer := hSer) N' (p := q) (T := A) (GT.wk (hg' := hg') hle G)⟩ :
          (frame g S hSer).Obj) =
        ⟨wd g (ρ p), .at (wd g (ρ q)) (csem g (wd g (ρ q)) (A.move ρ ν)),
          gm N (p := q) (T := A) G⟩
      exact obj_at (F := frame g S hSer) (gom_wk hle N N' e en (p := q) (T := A) G hT.1 hT.2)
        (congrArg (wd g) (e p hp))
  | _, .at (.bnd _) _, G, _, _ => PEmpty.elim G
  | p, .dia _, ⟨hp, t⟩, _, _ => by
      rw [gom_piece N' (hle.sk.has _ hp) _ _ rfl, gom_piece N hp t _ rfl,
        tob_wkTo hle hp (hle.sk.has _ hp) N' t]
      exact tob_move_agree (V := ⟨L, bd, p, hg, hp⟩) ((Tree.Moves.of_le hle).comp N') N e en t

end Canon

end V14
