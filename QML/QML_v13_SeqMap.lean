import QML.QML_v13_SeqND
import QML.QML_v13_MoveSubst

/-!
# QML v13 — tree sequents along maps of trees

Spec §5.19, step 3.  ⭐A derivation of `C ⊢ Δ ⇒ Θ` carries along any map of trees `C → C'`
(`Der.map`): each hypothesis goes to its **image**, the formula moved into a context at the image
place with the route mapped (`Hyp.Moved`); the branches and roots the derivation creates go to new
ones of the image, so the map grows as the derivation does.  Everything is relational, so nothing is
chosen: the result is `Nonempty`.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Maps of contexts -/

theorem Ctx.Moves.comp' {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} {Γ Γ' Γ'' : Ctx}
    (h : Γ.Moves ρ Γ' ν) (h' : Γ'.Moves ρ' Γ'' ν') :
    Γ.Moves (fun p => ρ' (ρ p)) Γ'' (fun r => ν' ⟨ρ r.pos, ν r⟩) :=
  ⟨h.view.comp' h'.view, h.sd.trans h'.sd, by
    have := (h.past.map ρ').trans h'.past
    rwa [List.map_map] at this⟩

/-- ⭐**Two routes of moves agree** when their composites do. -/
theorem WFF.move_square {Γ Γ₁ Γ₂ Γ' : Ctx} (φ : WFF σ Γ) {ρ₁ ρ₂ ρ₃ ρ₄ : Pos → Pos}
    {ν₁ ν₂ ν₃ ν₄ : Root → Name} (h₁ : Γ.Moves ρ₁ Γ₁ ν₁) (h₂ : Γ₁.Moves ρ₂ Γ' ν₂)
    (h₃ : Γ.Moves ρ₃ Γ₂ ν₃) (h₄ : Γ₂.Moves ρ₄ Γ' ν₄)
    (e : ∀ p, Γ.tree.Has p → ρ₂ (ρ₁ p) = ρ₄ (ρ₃ p))
    (en : ∀ r, Γ.tree.Typed r → ν₂ ⟨ρ₁ r.pos, ν₁ r⟩ = ν₄ ⟨ρ₃ r.pos, ν₃ r⟩) :
    WFF.move h₂ (WFF.move h₁ φ) = WFF.move h₄ (WFF.move h₃ φ) :=
  (WFF.move_move₂ φ h₁ h₂ (h₃.comp' h₄) e en).trans
    (WFF.move_move₂ φ h₃ h₄ _ (fun _ _ => rfl) fun _ _ => rfl).symm

/-- A context read on the tree, moved: the image read on the image tree. -/
theorem Ctx.Moves.on {C C' Γ Γ₁ : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd) (hx : Γ.In C) (hx₁ : Γ₁.In C')
    (N : Γ.Moves ρ Γ₁ ν) : (Γ.on C hx).Moves ρ (Γ₁.on C' hx₁) ν :=
  ⟨⟨N.view.focus, M⟩, hsd, N.past⟩

theorem Tree.Walk.map {L L' : Tree} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ L L' ν) : ∀ {q : Pos} {P : List Pos}, L.Walk q P → L'.Walk (ρ q) (P.map ρ)
  | _, [], _ => trivial
  | _, _ :: _, hw => ⟨M.arrow hw.1, Tree.Walk.map M hw.2⟩

/-- ⭐**The image of a context** on a tree it maps into: its place and route, mapped. -/
def Ctx.image (Γ C' : Ctx) {ρ : Pos → Pos} {ν : Root → Name} (M : Tree.Moves ρ Γ.tree C'.tree ν) :
    Ctx where
  tree := C'.tree
  bd := C'.bd
  focus := ρ Γ.focus
  good := C'.good
  here := M.has Γ.here
  past := Γ.past.map ρ
  walk := Tree.Walk.map M Γ.walk
  thawed := C'.thawed

theorem Ctx.image_moves {Γ C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ Γ.tree C'.tree ν) (hsd : Γ.sd = C'.sd) : Γ.Moves ρ (Γ.image C' M) ν :=
  ⟨⟨rfl, M⟩, hsd, List.prefix_refl _⟩

theorem Ctx.image_in {Γ C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ Γ.tree C'.tree ν) : (Γ.image C' M).In C' := ⟨.refl _, rfl⟩

/-! ## Hypotheses and their images -/

/-- ⭐**A hypothesis and its image** along a map of trees: the formula moved into a context at the
    image place, with the route mapped. -/
def Hyp.Moved (ρ : Pos → Pos) (ν : Root → Name) (x x' : Hyp σ) : Prop :=
  ∃ N : x.1.Moves ρ x'.1 ν, x'.1.past = x.1.past.map ρ ∧ x'.2 = x.2.move N

/-- Every hypothesis of a list has an image in another. -/
def Hyps.Moved (ρ : Pos → Pos) (ν : Root → Name) (H H' : List (Hyp σ)) : Prop :=
  ∀ x ∈ H, ∃ x' ∈ H', Hyp.Moved ρ ν x x'

namespace Hyp.Moved

variable {ρ ρ' : Pos → Pos} {ν ν' : Root → Name}

theorem mk {Γ Γ' : Ctx} (N : Γ.Moves ρ Γ' ν) (hp : Γ'.past = Γ.past.map ρ) (φ : WFF σ Γ) :
    Hyp.Moved ρ ν ⟨Γ, φ⟩ ⟨Γ', φ.move N⟩ := ⟨N, hp, rfl⟩

theorem of {Γ Γ' : Ctx} {φ : WFF σ Γ} {φ' : WFF σ Γ'} (N : Γ.Moves ρ Γ' ν)
    (hp : Γ'.past = Γ.past.map ρ) (e : φ' = φ.move N) : Hyp.Moved ρ ν ⟨Γ, φ⟩ ⟨Γ', φ'⟩ :=
  ⟨N, hp, e⟩

theorem congr_pos {x x' : Hyp σ} (h : Hyp.Moved ρ ν x x')
    (e : ∀ p, x.1.tree.Has p → ρ p = ρ' p) : Hyp.Moved ρ' ν x x' := by
  obtain ⟨N, hp, he⟩ := h
  have hm : x.1.past.map ρ = x.1.past.map ρ' :=
    List.map_congr_left fun p hp => e p (x.1.visited p hp)
  refine ⟨⟨N.view.congr e, N.sd, by rw [← hm]; exact N.past⟩, by rw [hp, hm], ?_⟩
  rw [he]
  exact WFF.move_congr _ _ _ e

theorem congr_name {x x' : Hyp σ} (h : Hyp.Moved ρ ν x x')
    (en : ∀ r, x.1.tree.Typed r → ν r = ν' r) (hb : ∀ p d, ν' ⟨p, .bnd d⟩ = .bnd d) :
    Hyp.Moved ρ ν' x x' := by
  obtain ⟨N, hp, he⟩ := h
  refine ⟨⟨⟨N.view.focus, N.view.tree.congr_name x.1.good en hb⟩, N.sd, N.past⟩, hp, ?_⟩
  rw [he]
  exact WFF.move_congr₂ _ _ _ (fun _ _ => rfl) en

end Hyp.Moved

namespace Hyps.Moved

variable {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} {H H' : List (Hyp σ)}

theorem cons {x x' : Hyp σ} (hx : Hyp.Moved ρ ν x x') (h : Hyps.Moved ρ ν H H') :
    Hyps.Moved ρ ν (x :: H) (x' :: H') := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨x', List.mem_cons_self, hx⟩
  · obtain ⟨y', hy', hm⟩ := h y hy
    exact ⟨y', List.mem_cons_of_mem _ hy', hm⟩

theorem cons₂ {x x' z z' : Hyp σ} (hx : Hyp.Moved ρ ν x x') (hz : Hyp.Moved ρ ν z z')
    (h : Hyps.Moved ρ ν H H') : Hyps.Moved ρ ν (x :: z :: H) (x' :: z' :: H') :=
  cons hx (cons hz h)

/-- ⭐**A hypothesis's image**, in moved form. -/
theorem get (r : Hyps.Moved ρ ν H H') {Γ : Ctx} {φ : WFF σ Γ} (h : ⟨Γ, φ⟩ ∈ H) :
    ∃ (Γ₁ : Ctx) (N : Γ.Moves ρ Γ₁ ν), Γ₁.past = Γ.past.map ρ ∧ ⟨Γ₁, φ.move N⟩ ∈ H' := by
  obtain ⟨⟨Γ₁, χ⟩, hm, N, hp, he⟩ := r _ h
  dsimp only at N hp he
  subst he
  exact ⟨Γ₁, N, hp, hm⟩

/-- Positions outside the tree may go anywhere. -/
theorem congr_pos {C : Ctx} (h : Hyps.Moved ρ ν H H') (hH : HypsIn H C)
    (e : ∀ p, C.tree.Has p → ρ p = ρ' p) : Hyps.Moved ρ' ν H H' := fun x hx =>
  (h x hx).imp fun _ hm => ⟨hm.1, hm.2.congr_pos fun p hp => e p ((hH x hx).tree.sk.has p hp)⟩

/-- Names of roots outside the tree may go anywhere. -/
theorem congr_name {C : Ctx} (h : Hyps.Moved ρ ν H H') (hH : HypsIn H C)
    (en : ∀ r, C.tree.Typed r → ν r = ν' r) (hb : ∀ p d, ν' ⟨p, .bnd d⟩ = .bnd d) :
    Hyps.Moved ρ ν' H H' := fun x hx =>
  (h x hx).imp fun _ hm => ⟨hm.1, hm.2.congr_name (fun r hr => en r ((hH x hx).tree.typed hr)) hb⟩

end Hyps.Moved

/-! ## The strong laws along maps of trees -/

/-- The strong laws in force, along a map of trees. -/
def Cover.move {L L' : Tree} {ρ : Pos → Pos} {ν : Root → Name} (M : Tree.Moves ρ L L' ν)
    {p q : Pos} {T U : VarType} : Cover L p q T U → Cover L' (ρ p) (ρ q) T U
  | .box hs ha A => .box (hs.imp (fun h => ⟨h.1, h.2.1, congrArg ρ h.2.2⟩) id) (M.arrow ha) A
  | .dia hs ha A => .dia (hs.imp (fun h => ⟨h.1, h.2.1, congrArg ρ h.2.2⟩) id) (M.arrow ha) A
  | .liftB hs A => .liftB (hs.imp (fun h => ⟨h.1, h.2.1, M.arrow h.2.2⟩)
      fun h => ⟨h.1, h.2.1, M.arrow h.2.2⟩) A
  | .liftD hs A => .liftD (hs.imp (fun h => ⟨h.1, h.2.1, M.arrow h.2.2⟩)
      fun h => ⟨h.1, h.2.1, M.arrow h.2.2⟩) A
  | .ext hs e => .ext hs (congrArg ρ e)

theorem Cover.move_mono {L L' L₁ L₁' : Tree} {ρ : Pos → Pos} {ν ν₁ : Root → Name}
    (M : Tree.Moves ρ L L' ν) (M₁ : Tree.Moves ρ L₁ L₁' ν₁) (h : L.Le L₁) (h' : L'.Le L₁')
    {p q : Pos} {T U : VarType} (c : Cover L p q T U) :
    (c.mono h).move M₁ = (c.move M).mono h' := by
  cases c <;> rfl

theorem Term.move_liftB {V V' : View} {ρ : Pos → Pos} {ν : Root → Name} (h : V.Moves ρ V' ν)
    {o : VarSymb} {A : VarType} (ho : V.tree.Ref o (.VTypeBox A))
    (ha : (V.push true).tree.Arrow o.pos V.new) (ho' : V'.tree.Ref (o.move ρ ν) (.VTypeBox A))
    (ha' : (V'.push true).tree.Arrow (o.move ρ ν).pos V'.new) :
    Term.move h (Term.liftB (σ := σ) o ho ha) = Term.liftB (o.move ρ ν) ho' ha' := by
  simp only [Term.liftB, Term.move, Term.move_eta]
  refine congrArg _ (Term.eta_congr A ?_ _ _)
  simp only [VarSymb.move, Step.move, upd_self]
  rw [VarSymb.move_congr (ho.all.imp fun p hp => upd_ne (V.ne_new hp))]

theorem Term.move_liftD {V V' : View} {ρ : Pos → Pos} {ν : Root → Name} (h : V.Moves ρ V' ν)
    {o : VarSymb} {A : VarType} (ho : V.tree.Ref o (.VTypeDia A))
    (ha : (V.push true).tree.Arrow o.pos V.new) (ho' : V'.tree.Ref (o.move ρ ν) (.VTypeDia A))
    (ha' : (V'.push true).tree.Arrow (o.move ρ ν).pos V'.new) :
    Term.move h (Term.liftD (σ := σ) o ho ha) = Term.liftD (o.move ρ ν) ho' ha' := by
  have e : (VarSymb.step o (.dia V.new)).move (upd ρ V.new V'.new) ν =
      .step (o.move ρ ν) (.dia V'.new) := by
    simp only [VarSymb.move, Step.move, upd_self]
    rw [VarSymb.move_congr (ho.all.imp fun p hp => upd_ne (V.ne_new hp))]
  simp only [Term.liftD, Term.move, Term.move_eta]
  refine Term.diatm_congr e _ _ ?_
  rw [Term.mono_eta]
  exact Term.eta_congr A e _ _

/-- ⭐**Moving commutes with the strong laws.** -/
theorem Cover.says_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {p q : Pos} {T U : VarType} (c : Cover Γ.tree p q T U) (hq : q = Γ.focus)
    (hq' : ρ q = Γ'.focus) (o : VarSymb) (ho : Γ.tree.Ref o T) (ho' : Γ'.tree.Ref (o.move ρ ν) T)
    (hp : o.pos = p) (hp' : (o.move ρ ν).pos = ρ p) (n : Term σ Γ.toView U) :
    WFF.move N (c.says hq o ho hp n) =
      (c.move N.view.tree).says hq' (o.move ρ ν) ho' hp' (Term.move N.view n) := by
  have ef : ρ Γ.focus = Γ'.focus := N.view.focus.symm
  cases c with
  | box hs ha A =>
      simp only [Cover.says, Cover.move]
      rw [WFF.eqH_move, Term.move_eta]
      refine congrArg (fun t => WFF.eqH _ t _) (Term.eta_congr _ ?_ _ _)
      simp only [VarSymb.move, Step.move, ef]
  | dia hs ha A =>
      have e : (VarSymb.step o (.dia Γ.focus)).move ρ ν = .step (o.move ρ ν) (.dia Γ'.focus) := by
        simp only [VarSymb.move, Step.move, ef]
      simp only [Cover.says, Cover.move, WFF.move]
      refine WFF.optx_congr e _ _ ?_
      rw [WFF.mono_move, WFF.eqH_move, Term.move_eta, Term.move_mono, Term.mono_move]
      exact congrArg₂ (WFF.eqH _) (Term.eta_congr _ e _ _) rfl
  | liftB hs A =>
      simp only [Cover.says, Cover.move]
      rw [WFF.eqH_move, Term.move_liftB N.view]
  | liftD hs A =>
      simp only [Cover.says, Cover.move]
      rw [WFF.eqH_move, Term.move_liftD N.view]
  | ext hs e =>
      have e' : (VarSymb.step o (.dia Γ.new)).move (upd ρ Γ.new Γ'.new) ν =
          .step (o.move ρ ν) (.dia Γ'.new) := by
        simp only [VarSymb.move, Step.move, upd_self]
        rw [VarSymb.move_congr (ho.all.imp fun p hp => upd_ne (Γ.ne_new hp))]
      simp only [Cover.says, Cover.move, WFF.move]
      exact congrArg (fun φ => WFF.neg (.box (WFF.neg φ))) (WFF.optx_congr e' _ _ rfl)

theorem Cover.says_congr {Γ : Ctx} {p q : Pos} {T U : VarType} {c c' : Cover Γ.tree p q T U}
    (hc : c = c') (hq : q = Γ.focus) {o o' : VarSymb} (he : o = o') (ho : Γ.tree.Ref o T)
    (ho' : Γ.tree.Ref o' T) (hp : o.pos = p) (hp' : o'.pos = p) {n n' : Term σ Γ.toView U}
    (hn : n = n') : c.says hq o ho hp n = c'.says hq o' ho' hp' n' := by
  subst hc he hn
  rfl

/-! ## The changes a derivation makes, along the map -/

/-- D's new branch, on both sides. -/
theorem Tree.Moves.grow {C C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ C.tree C'.tree ν) {p : Pos} (hp : C.tree.Has p) :
    Tree.Moves (upd ρ (C.bd :: p) (C'.bd :: ρ p)) (C.grow p hp).tree
      (C'.grow (ρ p) (M.has hp)).tree ν := by
  have hle := Tree.le_add (C'.not_has_bd (ρ p)) false
  exact (M.trans_le hle).add C.good (C.not_has_bd p)
    (fun _ hc => Nat.lt_irrefl _ (C.good.boxes _ hc _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (.up (hle.sk.has _ (M.has hp)) ⟨_, if_pos rfl⟩) fun _ => ⟨_, if_pos rfl, rfl⟩

/-- A place without a walk, on both sides. -/
theorem Ctx.Moves.lone {C C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd) {p : Pos} (hp : C.tree.Has p) :
    (C.lone p hp).Moves ρ (C'.lone (ρ p) (M.has hp)) ν :=
  ⟨⟨rfl, M⟩, hsd, List.nil_prefix⟩

/-- ⭐**The strong laws' fact, and its image**: the new root goes to the new root. -/
theorem Cover.fact_moved {C C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd) {p q : Pos} {T U : VarType}
    (hp : C.tree.Has p) (c : Cover (C.lone p hp).tree p q T U) (hq : C.tree.Has q)
    (n : Term σ ((C.lone p hp).toView.at q hq) U) :
    Hyp.Moved ρ ((C.lone p hp).toView.extName (C'.lone (ρ p) (M.has hp)).toView ν)
      (c.fact hq n) (Cover.fact (Γ := C'.lone (ρ p) (M.has hp)) (c.move M) (M.has hq)
        (Term.move (V := (C.lone p hp).toView.at q hq)
          (V' := (C'.lone (ρ p) (M.has hp)).toView.at (ρ q) (M.has hq)) ⟨rfl, M⟩ n)) := by
  have O := (Ctx.Moves.lone M hsd hp).addEntry (.decl T)
  have N : (((C.lone p hp).addEntry (.decl T)).lone q
      ((((C.lone p hp).le_addEntry (.decl T)).view.tree).sk.has q hq)).Moves ρ
      (((C'.lone (ρ p) (M.has hp)).addEntry (.decl T)).lone (ρ q)
        ((((C'.lone (ρ p) (M.has hp)).le_addEntry (.decl T)).view.tree).sk.has _ (M.has hq)))
      ((C.lone p hp).toView.extName (C'.lone (ρ p) (M.has hp)).toView ν) :=
    ⟨⟨rfl, O.view.tree⟩, O.sd, List.nil_prefix⟩
  refine ⟨N, rfl, ?_⟩
  simp only [Cover.fact]
  refine Eq.trans ?_ (Cover.says_move N _ _ rfl _ _
    (O.view.tree.ref ((C.lone p hp).toView.ty_newRoot T).2) _ rfl _).symm
  refine Cover.says_congr (Cover.move_mono M N.view.tree _ _ c).symm rfl ?_ _ _ _ _ ?_
  · change VarSymb.root ⟨ρ p, _⟩ = VarSymb.root ⟨ρ p, View.extName _ _ ν _⟩
    rw [View.extName, if_pos rfl]
  · rw [Term.mono_move, Term.move_mono]
    exact Term.move_congr₂ (V := (C.lone p hp).toView.at q hq) _ _ (fun _ _ => rfl) (fun r hr =>
      (View.extName_of_typed (V := (C.lone p hp).toView) (r := r) hr).symm) n

/-! ## Derivations along maps of trees -/

namespace Der

/-- The new branch of `□R`: the map sends the source's new branch to the target's. -/
theorem push_agree {C Γ Γ₁ C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (hx : Γ.In C)
    (hx₁ : Γ₁.In C') (N : Γ.Moves ρ Γ₁ ν) :
    ∀ p, Γ.push.tree.Has p → upd (fun p => p) Γ₁.new (Γ₁.on C' hx₁).new (upd ρ Γ.new Γ₁.new p) =
      upd ρ (Γ.on C hx).new (Γ₁.on C' hx₁).new (upd (fun p => p) Γ.new (Γ.on C hx).new p) :=
  fun p hp => by
    rcases Tree.has_add hp with rfl | hp
    · simp only [upd_self]
    · rw [upd_ne (Γ.ne_new hp), upd_ne (Γ₁.ne_new (N.view.tree.has hp)), upd_ne (Γ.ne_new hp),
        upd_ne ((Γ.on C hx).ne_new (hx.tree.sk.has _ hp))]

/-- The names along `□R` and `□L`: the new branch has no roots. -/
theorem push_names {Γ : Ctx} {ν : Root → Name} (b : Pos) :
    ∀ r, Γ.push.tree.Typed r → ν r = ν ⟨upd (fun p => p) Γ.new b r.pos, r.name⟩ := fun r hr => by
  obtain ⟨-, hn⟩ := View.typed_push_ne (V := Γ.toView) hr
  rw [upd_ne hn]

/-- The images of two places, one including the other. -/
theorem inc_image {C C' Γ Γ' Γ₁ Γ₂ : Ctx} {ρ : Pos → Pos} {ν : Root → Name} {hx : Γ.In C}
    {hx' : Γ'.In C} (hx₁ : Γ₁.In C') (hx₂ : Γ₂.In C') (h : (Γ.on C hx).Inc (Γ'.on C hx'))
    (N₁ : Γ.Moves ρ Γ₁ ν) (hp₁ : Γ₁.past = Γ.past.map ρ) (N₂ : Γ'.Moves ρ Γ₂ ν)
    (hp₂ : Γ₂.past = Γ'.past.map ρ) : (Γ₁.on C' hx₁).Inc (Γ₂.on C' hx₂) :=
  ⟨⟨.refl _, by
      change Γ₁.focus = Γ₂.focus
      rw [N₁.view.focus, N₂.view.focus]
      exact congrArg ρ h.view.focus⟩, rfl, by
    change Γ₁.past <+: Γ₂.past
    rw [hp₁, hp₂]
    exact h.past.map ρ⟩

/-- The readings of two hypotheses agree on the tree, and so do their images'. -/
theorem wk_image {C C' Γ Γ' Γ₁ Γ₂ : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd) {hx : Γ.In C} {hx' : Γ'.In C}
    (hx₁ : Γ₁.In C') (hx₂ : Γ₂.In C') {h : (Γ.on C hx).Inc (Γ'.on C hx')}
    {h' : (Γ₁.on C' hx₁).Inc (Γ₂.on C' hx₂)} (N₁ : Γ.Moves ρ Γ₁ ν) (N₂ : Γ'.Moves ρ Γ₂ ν)
    {φ : WFF σ Γ} {ψ : WFF σ Γ'} (e : (φ.wk (Ctx.inc_on hx)).wk h = ψ.wk (Ctx.inc_on hx')) :
    ((φ.move N₁).wk (Ctx.inc_on hx₁)).wk h' = (ψ.move N₂).wk (Ctx.inc_on hx₂) := by
  have M₂ := Ctx.Moves.on M hsd hx' hx₂ N₂
  rw [WFF.wk_wk]
  calc WFF.wk ((Ctx.inc_on hx₁).trans h') (φ.move N₁)
      = WFF.move M₂ (WFF.wk ((Ctx.inc_on hx).trans h) φ) :=
        WFF.move_square φ _ _ _ M₂ (fun _ _ => rfl) fun _ _ => rfl
    _ = WFF.move M₂ (WFF.wk (Ctx.inc_on hx') ψ) := by rw [← e, WFF.wk_wk]
    _ = (ψ.move N₂).wk (Ctx.inc_on hx₂) :=
        WFF.move_square ψ _ M₂ _ _ (fun _ _ => rfl) fun _ _ => rfl

/-- ⭐**Route extension, along a map of trees.** -/
theorem _root_.V13.Hyp.Ext.map {C C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd) {x y x' y' : Hyp σ}
    (E : Hyp.Ext C x y) (hx' : x'.1.In C') (hy' : y'.1.In C') (rx : Hyp.Moved ρ ν x x')
    (ry : Hyp.Moved ρ ν y y') : Hyp.Ext C' x' y' := by
  obtain ⟨N₁, hp₁, e₁⟩ := rx
  obtain ⟨N₂, hp₂, e₂⟩ := ry
  refine ⟨hx', hy', inc_image hx' hy' E.inc N₁ hp₁ N₂ hp₂, ?_⟩
  rw [e₁, e₂]
  exact wk_image M hsd hx' hy' N₁ N₂ E.eq

/-- The image of a hypothesis on the image tree. -/
def _root_.V13.Hyp.img {C C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd) (z : Hyp σ) (hz : z.1.In C) :
    Hyp σ :=
  ⟨z.1.image C' (M.le_trans hz.tree), z.2.move (Ctx.image_moves _ (hz.sd.trans hsd))⟩

theorem _root_.V13.Hyp.img_in {C C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd) (z : Hyp σ) (hz : z.1.In C) :
    (Hyp.img M hsd z hz).1.In C' := Ctx.image_in (M.le_trans hz.tree)

theorem _root_.V13.Hyp.img_moved {C C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd) (z : Hyp σ) (hz : z.1.In C) :
    Hyp.Moved ρ ν z (Hyp.img M hsd z hz) := ⟨_, rfl, rfl⟩

/-- ⭐**Equivalence, along a map of trees.** -/
def _root_.V13.Hyp.Equiv.map {C C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd) :
    {x y : Hyp σ} → Hyp.Equiv C x y → {x' y' : Hyp σ} → x'.1.In C' → y'.1.In C' →
      Hyp.Moved ρ ν x x' → Hyp.Moved ρ ν y y' → Hyp.Equiv C' x' y'
  | _, _, .ext E, _, _, hx', hy', rx, ry => .ext (E.map M hsd hx' hy' rx ry)
  | _, _, .symm e, _, _, hx', hy', rx, ry => .symm (Hyp.Equiv.map M hsd e hy' hx' ry rx)
  | _, _, .trans e₁ e₂, _, _, hx', hy', rx, ry =>
      have hz := (Hyp.Equiv.ends e₁).2
      .trans (Hyp.Equiv.map M hsd e₁ hx' (Hyp.img_in M hsd _ hz) rx (Hyp.img_moved M hsd _ hz))
        (Hyp.Equiv.map M hsd e₂ (Hyp.img_in M hsd _ hz) hy' (Hyp.img_moved M hsd _ hz) ry)

theorem _root_.V13.WFF.IsAtom.move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (h : Γ.Moves ρ Γ' ν) {φ : WFF σ Γ} (hφ : φ.IsAtom) : (φ.move h).IsAtom := by
  cases φ <;> first | exact hφ.elim | trivial

/-- ⭐⭐**Derivations carry along maps of trees**: a map of the sequent's tree, and images of the
    hypotheses, give a derivation of the image sequent.  The map grows with the derivation: each
    new branch goes to a new branch of the image, each new root to a new root. -/
theorem mapH {k : Bool} : ∀ {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der σ k C Δ Θ),
    ∀ {C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}, Tree.Moves ρ C.tree C'.tree ν →
    C.sd = C'.sd → ∀ {Δ' Θ' : List (Hyp σ)}, HypsIn Δ C → HypsIn Θ C → HypsIn Δ' C' →
    HypsIn Θ' C' → Hyps.Moved ρ ν Δ Δ' → Hyps.Moved ρ ν Θ Θ' →
    ∃ d' : Der σ k C' Δ' Θ', d'.height ≤ d.height
  | C, Δ, Θ, .ax hat hl hr e, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hm₁, r₁⟩ := rΔ _ hl
      obtain ⟨y', hm₂, r₂⟩ := rΘ _ hr
      have hat' : x'.2.IsAtom := by obtain ⟨N, -, e⟩ := r₁; rw [e]; exact hat.move N
      exact ⟨.ax hat' hm₁ hm₂ (e.map M hsd (hΔ' _ hm₁) (hΘ' _ hm₂) r₁ r₂),
        by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .botL hl, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, -, hm⟩ := rΔ.get hl
      exact ⟨.botL hm, by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .topR hr, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, -, hm⟩ := rΘ.get hr
      exact ⟨.topR hm, by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .andL (Γ := Γ) (φ := φ) (ψ := ψ) h d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ, rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΔ.get h
      have hx : Γ.In C := hΔ _ h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      obtain ⟨d', hd'⟩ := mapH d M hsd (HypsIn.cons hx (HypsIn.cons hx hΔ)) hΘ
        (HypsIn.cons hx₁ (HypsIn.cons hx₁ hΔ')) hΘ' (rΔ.cons₂ (.mk N hp φ) (.mk N hp ψ)) rΘ
      exact ⟨.andL hm d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .andR (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΘ.get h
      have hx : Γ.In C := hΘ _ h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      obtain ⟨d₁', hd₁'⟩ := mapH d₁ M hsd hΔ (HypsIn.cons hx hΘ) hΔ' (HypsIn.cons hx₁ hΘ') rΔ
        (rΘ.cons (.mk N hp φ))
      obtain ⟨d₂', hd₂'⟩ := mapH d₂ M hsd hΔ (HypsIn.cons hx hΘ) hΔ' (HypsIn.cons hx₁ hΘ') rΔ
        (rΘ.cons (.mk N hp ψ))
      exact ⟨.andR hm d₁' d₂', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .orL (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΔ.get h
      have hx : Γ.In C := hΔ _ h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      obtain ⟨d₁', hd₁'⟩ := mapH d₁ M hsd (HypsIn.cons hx hΔ) hΘ (HypsIn.cons hx₁ hΔ') hΘ'
        (rΔ.cons (.mk N hp φ)) rΘ
      obtain ⟨d₂', hd₂'⟩ := mapH d₂ M hsd (HypsIn.cons hx hΔ) hΘ (HypsIn.cons hx₁ hΔ') hΘ'
        (rΔ.cons (.mk N hp ψ)) rΘ
      exact ⟨.orL hm d₁' d₂', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .orR (Γ := Γ) (φ := φ) (ψ := ψ) h d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ, rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΘ.get h
      have hx : Γ.In C := hΘ _ h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      obtain ⟨d', hd'⟩ := mapH d M hsd hΔ (HypsIn.cons hx (HypsIn.cons hx hΘ)) hΔ'
        (HypsIn.cons hx₁ (HypsIn.cons hx₁ hΘ')) rΔ (rΘ.cons₂ (.mk N hp φ) (.mk N hp ψ))
      exact ⟨.orR hm d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .impL (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΔ.get h
      have hx : Γ.In C := hΔ _ h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      obtain ⟨d₁', hd₁'⟩ := mapH d₁ M hsd hΔ (HypsIn.cons hx hΘ) hΔ' (HypsIn.cons hx₁ hΘ') rΔ
        (rΘ.cons (.mk N hp φ))
      obtain ⟨d₂', hd₂'⟩ := mapH d₂ M hsd (HypsIn.cons hx hΔ) hΘ (HypsIn.cons hx₁ hΔ') hΘ'
        (rΔ.cons (.mk N hp ψ)) rΘ
      exact ⟨.impL hm d₁' d₂', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .impR (Γ := Γ) (φ := φ) (ψ := ψ) h d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ, rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΘ.get h
      have hx : Γ.In C := hΘ _ h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      obtain ⟨d', hd'⟩ := mapH d M hsd (HypsIn.cons hx hΔ) (HypsIn.cons hx hΘ) (HypsIn.cons hx₁ hΔ')
        (HypsIn.cons hx₁ hΘ') (rΔ.cons (.mk N hp φ)) (rΘ.cons (.mk N hp ψ))
      exact ⟨.impR hm d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .allL (Γ := Γ) (i := i) (hi := hi) (T := T) (φ := φ) h hx t d, C', ρ, ν, M, hsd,
      Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΔ.get h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      have O := Ctx.Moves.on M hsd hx hx₁ N
      obtain ⟨d', hd'⟩ := mapH d M hsd (HypsIn.cons (Proof.on_in Γ hx) hΔ) hΘ
        (HypsIn.cons (Proof.on_in Γ₁ hx₁) hΔ') hΘ'
        (rΔ.cons (.of (φ' := ((φ.move (N.bindAt hi T)).move
          ((Ctx.inc_on hx₁).moves.bindAt (hi.trans N.length_le) T)).instAt
            (t.move (O.atNode hi))) O hp (by
            rw [WFF.move_instAt O hi]
            exact congrArg (WFF.instAt · _)
              (WFF.move_square φ _ _ _ _ (fun _ _ => rfl) fun _ _ => rfl)))) rΘ
      exact ⟨.allL hm hx₁ (t.move (O.atNode hi)) d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .exR (Γ := Γ) (i := i) (hi := hi) (T := T) (φ := φ) h hx t d, C', ρ, ν, M, hsd,
      Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΘ.get h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      have O := Ctx.Moves.on M hsd hx hx₁ N
      obtain ⟨d', hd'⟩ := mapH d M hsd hΔ (HypsIn.cons (Proof.on_in Γ hx) hΘ) hΔ'
        (HypsIn.cons (Proof.on_in Γ₁ hx₁) hΘ') rΔ
        (rΘ.cons (.of (φ' := ((φ.move (N.bindAt hi T)).move
          ((Ctx.inc_on hx₁).moves.bindAt (hi.trans N.length_le) T)).instAt
            (t.move (O.atNode hi))) O hp (by
            rw [WFF.move_instAt O hi]
            exact congrArg (WFF.instAt · _)
              (WFF.move_square φ _ _ _ _ (fun _ _ => rfl) fun _ _ => rfl))))
      exact ⟨.exR hm hx₁ (t.move (O.atNode hi)) d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .allR (Γ := Γ) (i := i) (hi := hi) (T := T) (φ := φ) h hx d, C', ρ, ν, M, hsd,
      Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΘ.get h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      have O := Ctx.Moves.on M hsd hx hx₁ N
      have O₁ := O.addEntryAt hi (.decl T)
      have hC : C.In ((Γ.on C hx).addEntryAt i (.decl T)) :=
        ⟨((Γ.on C hx).le_addEntryAt i _).view.tree,
          ((Γ.on C hx).le_addEntryAt i _).sd⟩
      have hC' : C'.In ((Γ₁.on C' hx₁).addEntryAt i (.decl T)) :=
        ⟨((Γ₁.on C' hx₁).le_addEntryAt i _).view.tree,
          ((Γ₁.on C' hx₁).le_addEntryAt i _).sd⟩
      have en : ∀ r, C.tree.Typed r →
          ν r = ((Γ.on C hx).toView.at ((Γ.on C hx).node i) ((Γ.on C hx).has_node i)).extName
            ((Γ₁.on C' hx₁).toView.at ((Γ₁.on C' hx₁).node i) ((Γ₁.on C' hx₁).has_node i)) ν r :=
        fun r hr => (View.extName_of_typed
          (V := (Γ.on C hx).toView.at ((Γ.on C hx).node i) ((Γ.on C hx).has_node i)) hr).symm
      obtain ⟨d', hd'⟩ := mapH d O₁.view.tree O₁.sd (HypsIn.mono hΔ hC)
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC)) (HypsIn.mono hΔ' hC')
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ' hC'))
        (rΔ.congr_name hΔ en O₁.view.tree.bnd)
        (Hyps.Moved.cons (.of (φ' := ((φ.move (N.bindAt hi T)).move
            ((Ctx.inc_on hx₁).moves.bindAt (hi.trans N.length_le) T)).instFreshAt) O₁ hp (by
          rw [WFF.move_instFreshAt O hi]
          exact congrArg _ (WFF.move_square φ _ _ _ _ (fun _ _ => rfl) fun _ _ => rfl)))
          (rΘ.congr_name hΘ en O₁.view.tree.bnd))
      exact ⟨.allR hm hx₁ d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .exL (Γ := Γ) (i := i) (hi := hi) (T := T) (φ := φ) h hx d, C', ρ, ν, M, hsd,
      Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΔ.get h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      have O := Ctx.Moves.on M hsd hx hx₁ N
      have O₁ := O.addEntryAt hi (.decl T)
      have hC : C.In ((Γ.on C hx).addEntryAt i (.decl T)) :=
        ⟨((Γ.on C hx).le_addEntryAt i _).view.tree,
          ((Γ.on C hx).le_addEntryAt i _).sd⟩
      have hC' : C'.In ((Γ₁.on C' hx₁).addEntryAt i (.decl T)) :=
        ⟨((Γ₁.on C' hx₁).le_addEntryAt i _).view.tree,
          ((Γ₁.on C' hx₁).le_addEntryAt i _).sd⟩
      have en : ∀ r, C.tree.Typed r →
          ν r = ((Γ.on C hx).toView.at ((Γ.on C hx).node i) ((Γ.on C hx).has_node i)).extName
            ((Γ₁.on C' hx₁).toView.at ((Γ₁.on C' hx₁).node i) ((Γ₁.on C' hx₁).has_node i)) ν r :=
        fun r hr => (View.extName_of_typed
          (V := (Γ.on C hx).toView.at ((Γ.on C hx).node i) ((Γ.on C hx).has_node i)) hr).symm
      obtain ⟨d', hd'⟩ := mapH d O₁.view.tree O₁.sd
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ' hC')) (HypsIn.mono hΘ' hC')
        (Hyps.Moved.cons (.of (φ' := ((φ.move (N.bindAt hi T)).move
            ((Ctx.inc_on hx₁).moves.bindAt (hi.trans N.length_le) T)).instFreshAt) O₁ hp (by
          rw [WFF.move_instFreshAt O hi]
          exact congrArg _ (WFF.move_square φ _ _ _ _ (fun _ _ => rfl) fun _ _ => rfl)))
          (rΔ.congr_name hΔ en O₁.view.tree.bnd))
        (rΘ.congr_name hΘ en O₁.view.tree.bnd)
      exact ⟨.exL hm hx₁ d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .refl (Γ := Γ) hx t d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      have N := Ctx.image_moves (Γ := Γ) (C' := C') (M.le_trans hx.tree) (hx.sd.trans hsd)
      have hx₁ := Ctx.image_in (Γ := Γ) (C' := C') (M.le_trans hx.tree)
      have O := Ctx.Moves.on M hsd hx hx₁ N
      obtain ⟨d', hd'⟩ := mapH d M hsd (HypsIn.cons (Proof.on_in Γ hx) hΔ) hΘ
        (HypsIn.cons (Proof.on_in _ hx₁) hΔ') hΘ' (rΔ.cons (.mk O rfl (.eq t t))) rΘ
      exact ⟨.refl hx₁ (t.move O.view) d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, @Der.repl _ _ _ _ Γ _ _ hx φ hφ s t e a he ha ee ea d, C', ρ, ν, M, hsd, Δ', Θ', hΔ,
      hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨e', he', re⟩ := rΔ _ he
      obtain ⟨a', ha', ra⟩ := rΔ _ ha
      have N := Ctx.image_moves (Γ := Γ) (C' := C') (M.le_trans hx.tree) (hx.sd.trans hsd)
      have hx₁ := Ctx.image_in (Γ := Γ) (C' := C') (M.le_trans hx.tree)
      have O := Ctx.Moves.on M hsd hx hx₁ N
      have ho₁ := Proof.on_in _ hx₁
      obtain ⟨d', hd'⟩ := mapH d M hsd (HypsIn.cons (Proof.on_in Γ hx) hΔ) hΘ
        (HypsIn.cons ho₁ hΔ') hΘ' (rΔ.cons (.of O rfl (WFF.move_inst O φ t).symm)) rΘ
      exact ⟨.repl hx₁ (hφ.move (O.bind .Var)) (s.move O.view) (t.move O.view) he' ha'
        (ee.map M hsd (hΔ' _ he') ho₁ re (.mk O rfl _))
        (ea.map M hsd (hΔ' _ ha') ho₁ ra (.of O rfl (WFF.move_inst O φ s).symm)) d',
        by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .boxR (Γ := Γ) (φ := φ) h hx d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ,
      rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΘ.get h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      have O₁ := (Ctx.Moves.on M hsd hx hx₁ N).push
      have hC : C.In (Γ.on C hx).push := ⟨(Γ.on C hx).toView.tree_push false, rfl⟩
      have hC' : C'.In (Γ₁.on C' hx₁).push := ⟨(Γ₁.on C' hx₁).toView.tree_push false, rfl⟩
      have e : ∀ q, C.tree.Has q →
          ρ q = upd ρ (Γ.on C hx).new (Γ₁.on C' hx₁).new q := fun q hq =>
        (upd_ne ((Γ.on C hx).ne_new hq)).symm
      have hpast : (Γ₁.on C' hx₁).push.past =
          ((Γ.on C hx).push.past).map (upd ρ (Γ.on C hx).new (Γ₁.on C' hx₁).new) := by
        change Γ₁.focus :: Γ₁.past = (Γ.focus :: Γ.past).map _
        rw [List.map_cons, ← e _ (hx.tree.sk.has _ Γ.here), N.view.focus, hp,
          List.map_congr_left fun q hq => e q (hx.tree.sk.has _ (Γ.visited q hq))]
      obtain ⟨d', hd'⟩ := mapH d O₁.view.tree O₁.sd (HypsIn.mono hΔ hC)
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC)) (HypsIn.mono hΔ' hC')
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ' hC')) (rΔ.congr_pos hΔ e)
        (Hyps.Moved.cons (.of O₁ hpast (WFF.move_square φ N.push (Ctx.inc_on hx₁).moves.push
          (Ctx.inc_on hx).moves.push O₁ (push_agree hx hx₁ N) (push_names _))) (rΘ.congr_pos hΘ e))
      exact ⟨.boxR hm hx₁ d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .boxL (Γ := Γ) (φ := φ) (l := l) h hx ha d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΔ.get h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      have ha' : C'.tree.Arrow Γ₁.focus (ρ l) := by rw [N.view.focus]; exact M.arrow ha
      have G : ((Γ.on C hx).go l ha).Moves ρ ((Γ₁.on C' hx₁).go (ρ l) ha') ν :=
        ⟨⟨rfl, M⟩, hsd, by
          change (Γ.focus :: Γ.past).map ρ <+: Γ₁.focus :: Γ₁.past
          rw [List.map_cons, N.view.focus, hp]⟩
      obtain ⟨d', hd'⟩ := mapH d M hsd (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ hΔ) hΘ
        (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ hΔ') hΘ'
        (Hyps.Moved.cons (.of (φ' := (φ.move N.push).goto (Ctx.inc_on hx₁) ha'
            (C'.thawed _ ha'.has.2)) G (by
          change Γ₁.focus :: Γ₁.past = (Γ.focus :: Γ.past).map ρ
          rw [List.map_cons, N.view.focus, hp]) (by
          unfold WFF.goto
          refine WFF.move_square φ N.push
            (Ctx.push_moves (Ctx.inc_on hx₁) ha' (C'.thawed _ ha'.has.2))
            (Ctx.push_moves (Ctx.inc_on hx) ha (C.thawed _ ha.has.2)) G (fun p hp => ?_)
            (push_names _)
          rcases Tree.has_add hp with rfl | hp
          · rw [upd_self, upd_self, upd_self]
          · rw [upd_ne (Γ.ne_new hp), upd_ne (Γ₁.ne_new (N.view.tree.has hp)),
              upd_ne (Γ.ne_new hp)])) rΔ) rΘ
      exact ⟨.boxL hm hx₁ ha' d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, @Der.upL _ _ _ _ Γ _ _ hh φ h d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ,
      rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΔ.get h
      have hx : Γ.In C := hΔ _ h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      have hh₁ : Γ₁.past ≠ [] := N.past_ne hh
      obtain ⟨d', hd'⟩ := mapH d M hsd (HypsIn.cons ⟨hx.tree, hx.sd⟩ hΔ) hΘ
        (HypsIn.cons ⟨hx₁.tree, hx₁.sd⟩ hΔ') hΘ'
        (rΔ.cons (.of (φ' := φ.move (N.down hh hh₁)) (N.down hh hh₁) (by
          change Γ₁.past.tail = Γ.past.tail.map ρ
          rw [hp]
          cases Γ.past <;> rfl) rfl)) rΘ
      exact ⟨.upL hh₁ hm d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, @Der.upR _ _ _ _ Γ _ _ hh φ h d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ,
      rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΘ.get h
      have hx : Γ.In C := hΘ _ h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      have hh₁ : Γ₁.past ≠ [] := N.past_ne hh
      obtain ⟨d', hd'⟩ := mapH d M hsd hΔ (HypsIn.cons ⟨hx.tree, hx.sd⟩ hΘ) hΔ'
        (HypsIn.cons ⟨hx₁.tree, hx₁.sd⟩ hΘ')
        rΔ (rΘ.cons (.of (φ' := φ.move (N.down hh hh₁)) (N.down hh hh₁) (by
          change Γ₁.past.tail = Γ.past.tail.map ρ
          rw [hp]
          cases Γ.past <;> rfl) rfl))
      exact ⟨.upR hh₁ hm d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .optL (Γ := Γ) (y := y) (hy := hy) (φ := φ) h hx hy' d, C', ρ, ν, M, hsd, Δ', Θ',
      hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΔ.get h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      have O := Ctx.Moves.on M hsd hx hx₁ N
      have ey : (y.move fun p => p).move ρ ν = (y.move ρ ν).move fun p => p := by
        rw [VarSymb.move_self, VarSymb.move_self]
      have hy₀ : ∃ X, (Γ₁.on C' hx₁).Wit ((y.move fun p => p).move ρ ν) X :=
        hy'.imp fun _ => O.view.wit
      have hy₁ : ∃ X, (Γ₁.on C' hx₁).Wit ((y.move ρ ν).move fun p => p) X := ey ▸ hy₀
      have O₁ := (O.openW _ hy' hy₀).trans_le (Ctx.openW_le_of_eq _ ey hy₀ hy₁)
      have hC : C.In ((Γ.on C hx).openW _ hy') := ⟨((Γ.on C hx).le_openW _ hy').view.tree,
          ((Γ.on C hx).le_openW _ hy').sd⟩
      have hC' : C'.In ((Γ₁.on C' hx₁).openW _ hy₁) :=
        ⟨((Γ₁.on C' hx₁).le_openW _ hy₁).view.tree,
          ((Γ₁.on C' hx₁).le_openW _ hy₁).sd⟩
      obtain ⟨d', hd'⟩ := mapH d O₁.view.tree O₁.sd
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC))
        (HypsIn.mono hΘ hC) (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ' hC'))
        (HypsIn.mono hΘ' hC')
        (Hyps.Moved.cons (.of O₁ hp (WFF.move_square φ (N.openW y hy (hy.imp fun _ => N.view.wit))
          ((Ctx.inc_on hx₁).moves.openW _ _ hy₁) ((Ctx.inc_on hx).moves.openW y hy hy') O₁
          (fun _ _ => rfl) fun _ _ => rfl)) rΔ)
        rΘ
      exact ⟨.optL hm hx₁ hy₁ d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .optR (Γ := Γ) (y := y) (hy := hy) (φ := φ) h hx hy' ho d, C', ρ, ν, M, hsd, Δ', Θ',
      hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hp, hm⟩ := rΘ.get h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      have O := Ctx.Moves.on M hsd hx hx₁ N
      have ey : (y.move fun p => p).move ρ ν = (y.move ρ ν).move fun p => p := by
        rw [VarSymb.move_self, VarSymb.move_self]
      have hy₁ : ∃ X, (Γ₁.on C' hx₁).Wit ((y.move ρ ν).move fun p => p) X :=
        ey ▸ hy'.imp fun _ => O.view.wit
      have ho₁ : (Γ₁.on C' hx₁).tree.Opened ((y.move ρ ν).move fun p => p) := ey ▸ M.opened ho
      obtain ⟨d', hd'⟩ := mapH d M hsd hΔ (HypsIn.cons (Proof.on_in Γ hx) hΘ) hΔ'
        (HypsIn.cons (Proof.on_in Γ₁ hx₁) hΘ') rΔ
        (Hyps.Moved.cons (.of (φ' := ((φ.move (N.openW y hy (hy.imp fun _ => N.view.wit))).move
            ((Ctx.inc_on hx₁).moves.openW _ _ hy₁)).mono (Ctx.openW_le hy₁ ho₁)) O hp (by
          rw [WFF.mono_move, WFF.move_mono]
          exact WFF.move_square φ _ _ _ _ (fun _ _ => rfl) fun _ _ => rfl)) rΘ)
      exact ⟨.optR hm hx₁ hy₁ ho₁ d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .serial (p := p) hD hp d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      have G := Tree.Moves.grow M hp
      have e : ∀ q, C.tree.Has q → ρ q = upd ρ (C.bd :: p) (C'.bd :: ρ p) q := fun q hq =>
        (upd_ne fun (e : q = C.bd :: p) => C.not_has_bd p (e ▸ hq)).symm
      have hC : C.In (C.grow _ hp) := (Ctx.inc_grow C _ hp).in
      have hC' : C'.In (C'.grow _ (M.has hp)) := (Ctx.inc_grow C' _ (M.has hp)).in
      obtain ⟨d', hd'⟩ := mapH d G hsd (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC) (HypsIn.mono hΔ' hC')
        (HypsIn.mono hΘ' hC') (rΔ.congr_pos hΔ e) (rΘ.congr_pos hΘ e)
      exact ⟨.serial hD (M.has hp) d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .cover (T := T) hp c hq n d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ,
      rΘ => by
      have O₁ := (Ctx.Moves.lone M hsd hp).addEntry (.decl T)
      have hC : C.In ((C.lone _ hp).addEntry (.decl T)) :=
        ⟨((C.lone _ hp).le_addEntry _).view.tree,
          ((C.lone _ hp).le_addEntry _).sd⟩
      have hC' : C'.In ((C'.lone _ (M.has hp)).addEntry (.decl T)) :=
        ⟨((C'.lone _ (M.has hp)).le_addEntry _).view.tree,
          ((C'.lone _ (M.has hp)).le_addEntry _).sd⟩
      have en : ∀ r, C.tree.Typed r →
          ν r = (C.lone _ hp).toView.extName (C'.lone _ (M.has hp)).toView ν r := fun r hr =>
        (View.extName_of_typed (V := (C.lone _ hp).toView) hr).symm
      obtain ⟨d', hd'⟩ := mapH d O₁.view.tree O₁.sd
        (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ (HypsIn.mono hΔ' hC')) (HypsIn.mono hΘ' hC')
        (Hyps.Moved.cons (Cover.fact_moved M hsd hp c hq n)
          (rΔ.congr_name hΔ en O₁.view.tree.bnd))
        (rΘ.congr_name hΘ en O₁.view.tree.bnd)
      exact ⟨.cover (M.has hp) (c.move M) (M.has hq) _ d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, @Der.cut _ _ _ _ Γ _ _ hk hx φ d₁ d₂, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ,
      rΘ => by
      have N := Ctx.image_moves (Γ := Γ) (C' := C') (M.le_trans hx.tree) (hx.sd.trans hsd)
      have hx₁ := Ctx.image_in (Γ := Γ) (C' := C') (M.le_trans hx.tree)
      have O := Ctx.Moves.on M hsd hx hx₁ N
      have ho := Proof.on_in Γ hx
      have ho₁ := Proof.on_in _ hx₁
      obtain ⟨d₁', hd₁'⟩ := mapH d₁ M hsd hΔ (HypsIn.cons ho hΘ) hΔ' (HypsIn.cons ho₁ hΘ') rΔ
        (rΘ.cons (.mk O rfl φ))
      obtain ⟨d₂', hd₂'⟩ := mapH d₂ M hsd (HypsIn.cons ho hΔ) hΘ (HypsIn.cons ho₁ hΔ') hΘ'
        (rΔ.cons (.mk O rfl φ)) rΘ
      exact ⟨.cut hk hx₁ d₁' d₂', by simp only [Der.height]; omega⟩


/-- ⭐⭐**Derivations carry along maps of trees.** -/
theorem map {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der σ k C Δ Θ) {C' : Ctx}
    {ρ : Pos → Pos} {ν : Root → Name} (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd)
    {Δ' Θ' : List (Hyp σ)} (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (hΔ' : HypsIn Δ' C')
    (hΘ' : HypsIn Θ' C') (rΔ : Hyps.Moved ρ ν Δ Δ') (rΘ : Hyps.Moved ρ ν Θ Θ') :
    Nonempty (Der σ k C' Δ' Θ') :=
  let ⟨d', _⟩ := mapH d M hsd hΔ hΘ hΔ' hΘ' rΔ rΘ
  ⟨d'⟩
end Der

end V13
