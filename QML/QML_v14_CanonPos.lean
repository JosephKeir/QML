import QML.QML_v14_CanonNec

/-!
# QML v14 — the canonical possible objects

As V13's `QML_v13_CanonPos`.  A possible object `diatm x u` of `w` is present at an accessible `v`
when its held object's content there (`Term.diaY`) is (`◇⁰ ⊤`), and its content there is `u` with
the new branch sent to `v` and the content opened (`Term.diaAt`).  ⭐`≡` at `◇`, read one move
away (`Proof.Img.eqH_dia_at`), makes both independent of the term chosen, and a possible object is
its
extent and its contents (`Canon.pos_inj`, by `henk_nu`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## A possible object's content at a successor -/

/-- ⭐**A possible object's content at `l`**: its held object's content there. -/
abbrev Term.diaY {V : View} {A : Ty} (t : Term σ V (.dia A)) (l : Pos) : Addr :=
  .step t.diaHeld (.dia l)

theorem Term.diaY_wit {V : View} {A : Ty} (t : Term σ V (.dia A)) {L : Tree}
    (hle : V.tree.Le L) {l : Pos} (ha : L.Arrow V.focus l) : ∃ X, L.Wit (t.diaY l) X := by
  obtain ⟨X, hp, hr⟩ := t.diaHeld_ty
  refine ⟨_, X, hle.ref hr, ?_, rfl⟩
  change Tree.Arrow _ t.diaHeld.pos l
  rw [hp]
  exact ha

/-- The content at the term's own branch, sent to `l`. -/
theorem Term.contC_move {V : View} {A : Ty} (t : Term σ V (.dia A)) (l : Pos) :
    (V.contC t.diaHeld).move (upd (fun q => q) V.c l) (fun r => r.name) = t.diaY l := by
  obtain ⟨X, -, hX⟩ := t.diaHeld_ty
  simp only [Addr.move, Step.move, upd_self]
  rw [Addr.move_fix (fun q hq => upd_ne (V.ne_newAt hq V.focus)) (V.good.ref hX).1]

theorem Term.diaHeld_wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') {A : Ty} (t : Term σ Γ.toView (.dia A)) :
    (t.wk h).diaHeld = t.diaHeld :=
  (Term.diaHeld_heq (Ty.move_id A).symm (Term.wk_heq h t)).trans
    ((Term.diaHeld_move _ t).trans (Addr.move_id _))

theorem Term.diaY_wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') {A : Ty} (t : Term σ Γ.toView (.dia A))
    (l : Pos) : (t.wk h).diaY l = t.diaY l := by
  rw [Term.diaY, Term.diaHeld_wk]

/-- The body's move to `l`, where the content is opened. -/
theorem Term.diaMoves {V W : View} {A : Ty} (t : Term σ V (.dia A)) {l : Pos}
    (hle : V.tree.Le W.tree) (ha : W.tree.Arrow V.focus l) (hW : W.focus = l)
    (ho : W.tree.Opened (t.diaY l)) :
    (V.diaBody t.diaHeld t.diaHeld_ty).Moves (upd (fun q => q) V.c l) W (fun r => r.name) :=
  ⟨hW.trans (upd_self _ _ _).symm, ((Tree.Moves.of_le hle).graft V.good V.here ha).openW_into
    (V.contC t.diaHeld) (by rw [t.contC_move]; exact ho)⟩

/-- ⭐**A possible object's content at `l`**, in a view at `l` where its held object's content
    there is opened. -/
def Term.diaAt {V W : View} {A : Ty} (t : Term σ V (.dia A)) {l : Pos}
    (hle : V.tree.Le W.tree) (ha : W.tree.Arrow V.focus l) (hW : W.focus = l)
    (ho : W.tree.Opened (t.diaY l)) : Term σ W (A.inst 0 l) :=
  Ty.inst_c_move (V := V) (show A.Supp _ _ 1 from (Term.wfTy t).supp V.good V.here) l ▸
    Term.move (t.diaMoves hle ha hW ho) t.diaBodyTm

theorem Term.diaAt_heq {V W : View} {A : Ty} (t : Term σ V (.dia A)) {l : Pos}
    (hle : V.tree.Le W.tree) (ha : W.tree.Arrow V.focus l) (hW : W.focus = l)
    (ho : W.tree.Opened (t.diaY l)) :
    HEq (t.diaAt hle ha hW ho) (Term.move (t.diaMoves hle ha hW ho) t.diaBodyTm) :=
  Term.cast_heq _ _

theorem Term.diaAt_congr {V W : View} {A A' : Ty} (eA : A = A') {t : Term σ V (.dia A)}
    {t' : Term σ V (.dia A')} (ht : HEq t t') {l : Pos} (hle : V.tree.Le W.tree)
    (ha : W.tree.Arrow V.focus l) (hW : W.focus = l) (ho : W.tree.Opened (t.diaY l))
    (ho' : W.tree.Opened (t'.diaY l)) : HEq (t.diaAt hle ha hW ho) (t'.diaAt hle ha hW ho') := by
  subst eA
  cases ht
  rfl

/-- ⭐**The body moved to `l` is the content there.** -/
theorem Term.diaAt_of_move {V W W₀ : View} {A : Ty} (t : Term σ V (.dia A)) {l : Pos}
    (hle : V.tree.Le W.tree) (ha : W.tree.Arrow V.focus l) (hW : W.focus = l)
    (ho : W.tree.Opened (t.diaY l)) (hf₀ : W₀.focus = (V.diaBody _ t.diaHeld_ty).focus)
    (hle₀ : (V.diaBody _ t.diaHeld_ty).tree.Le W₀.tree) {ρ : Pos → Pos}
    (Mo : W₀.Moves ρ W (fun r => r.name))
    (e : ∀ p, (V.diaBody _ t.diaHeld_ty).tree.Has p → ρ p = upd (fun q => q) V.c l p) :
    HEq (Term.move Mo (Term.wkTo hf₀ hle₀ t.diaBodyTm)) (t.diaAt hle ha hW ho) :=
  (Term.move_heq _ (Ty.move_id _).symm (Term.wkTo_heq _ _ _)).trans
    ((Term.move_move _ Mo (t.diaMoves hle ha hW ho) rfl e (fun _ _ => rfl) _).trans
      (t.diaAt_heq hle ha hW ho).symm)

/-- ⭐**The content does not depend on the context**: in a larger one, the same. -/
theorem Term.diaAt_wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') {A : Ty} (t : Term σ Γ.toView (.dia A))
    {W : View} {l : Pos} (hle : Γ'.tree.Le W.tree) (ha : W.tree.Arrow Γ'.focus l)
    (hW : W.focus = l) (ho : W.tree.Opened ((t.wk h).diaY l)) (hle' : Γ.tree.Le W.tree)
    (ha' : W.tree.Arrow Γ.focus l) (ho' : W.tree.Opened (t.diaY l)) :
    HEq ((t.wk h).diaAt hle ha hW ho) (t.diaAt hle' ha' hW ho') := by
  have M := h.moves.view
  have hmv : (Γ.toView.diaBody t.diaHeld t.diaHeld_ty).Moves
      (upd (fun p => p) Γ.toView.c Γ'.toView.c)
      (Γ'.toView.diaBody (Term.move M t).diaHeld (Term.move M t).diaHeld_ty)
      (fun r => r.name) :=
    (M.child.at' Γ.toView.c Γ.toView.child_has_c (upd_self _ _ _)
      Γ'.toView.child_has_c).openW' _ _ (by
        rw [Term.diaHeld_move]
        exact t.diaHeld_ty.elim fun _ hX => M.contC_move hX) _
  have ho'' : W.tree.Opened ((Term.move M t).diaY l) := by
    rw [Term.diaY, Term.diaHeld_move, Addr.move_id]
    exact ho'
  refine (Term.diaAt_congr (Ty.move_id A).symm (Term.wk_heq h t) hle ha hW ho ho'').trans ?_
  refine ((Term.move M t).diaAt_heq hle ha hW ho'').trans ?_
  refine (Term.move_heq _ (Ty.inst_move_c (show A.Supp _ _ 1 from Term.suppTy t)).symm
    (Term.diaBodyTm_move M t hmv)).trans ?_
  refine (Term.move_move hmv _ (t.diaMoves hle' ha' hW ho') rfl (fun p hp => ?_)
    (fun _ _ => rfl) _).trans (t.diaAt_heq hle' ha' hW ho').symm
  have hp' := Tree.has_openW (L := Γ.toView.child.tree) (y := Γ.toView.contC t.diaHeld) hp
  by_cases e : p = Γ.toView.c
  · subst e
    simp only [upd_self]
  · rw [upd_ne e, upd_ne e]
    exact upd_ne fun e' => Γ'.toView.not_has_bd _ (e' ▸ h.tree.sk.has _
      ((Tree.has_add hp').resolve_left e))

/-! ## `◇`'s fact one move away -/

/-- ⭐**`◇`'s fact for two possible objects at a successor `l`**: either content present only if
    both are, and then `≡`. -/
def WFF.diaFact {Γ : Ctx} {A : Ty} (t s : Term σ Γ.toView (.dia A)) {l : Pos}
    (ha : Γ.tree.Arrow Γ.focus l) : WFF σ (Γ.goto l ha) :=
  have h₁ := t.diaY_wit (Tree.Le.refl _) ha
  have h₂' := s.diaY_wit (Tree.le_openW _ (t.diaY l)) ((Tree.le_openW _ _).sk.arrow ha)
  have hle := (Tree.le_openW Γ.tree (t.diaY l)).trans (Tree.le_openW _ (s.diaY l))
  WFF.diaShape (Γ.goto l ha) (t.diaY l) (s.diaY l) h₁ (s.diaY_wit (Tree.Le.refl _) ha) h₂'
    (A.inst 0 l)
    (t.diaAt (W := (((Γ.goto l ha).openW _ h₁).openW _ h₂').toView) hle (hle.sk.arrow ha) rfl
      ((Tree.le_openW (Γ.tree.openW (t.diaY l)) (s.diaY l)).opened
        (h₁.elim fun _ hX => Tree.Wit.opened_openW hX)))
    (s.diaAt (W := (((Γ.goto l ha).openW _ h₁).openW _ h₂').toView) hle (hle.sk.arrow ha) rfl
      (h₂'.elim fun _ hX => Tree.Wit.opened_openW hX))

/-- ⭐**`≡` at `◇`'s `ν`-body, moved to a successor in a larger context, is `◇`'s fact there.** -/
theorem WFF.eqH_dia_move {Γ Γ' : Ctx} (h : Γ.Inc Γ') {A : Ty} (t s : Term σ Γ.toView (.dia A))
    {l : Pos} (ha : Γ'.tree.Arrow Γ'.focus l) {ψ : WFF σ (Γ.nu Γ.focus Γ.here)}
    (e : WFF.eqH (.dia A) t s = .nu Γ.focus Γ.here ψ) :
    ψ.move (Ctx.nuE_inc h ha) = .goto l ha (WFF.diaFact (t.wk h) (s.wk h) ha) := by
  rw [WFF.eqH_dia] at e
  cases e
  have hB : A.Supp Γ.tree.Has Γ.tree.HasRoot 1 := (Term.wfTy t).supp Γ.good Γ.here
  have eu : upd (fun p => p) (Γ.newAt Γ.focus) l (Γ.newAt Γ.focus) = l := upd_self _ _ _
  have e₁ : ∀ u : Term σ Γ.toView (.dia A),
      (Γ.cont u.diaHeld).move (upd (fun p => p) (Γ.newAt Γ.focus) l) (fun r => r.name) =
        (u.wk h).diaY l := fun u =>
    (u.contC_move l).trans (Term.diaY_wk h u l).symm
  have d : ∀ (u : Term σ Γ.toView (.dia A)) {W₀ W₁ W' : View}
      (hf₀ : W₀.focus = (Γ.toView.diaBody _ u.diaHeld_ty).focus)
      (hle₀ : (Γ.toView.diaBody _ u.diaHeld_ty).tree.Le W₀.tree)
      (Mo : W₀.Moves (upd (fun p => p) (Γ.newAt Γ.focus) l) W₁ (fun r => r.name))
      (_ : W₁ = W') (hle : Γ'.tree.Le W'.tree) (ha' : W'.tree.Arrow Γ'.focus l)
      (hW : W'.focus = l) (ho : W'.tree.Opened ((u.wk h).diaY l)),
      HEq (Term.move Mo (Term.wkTo hf₀ hle₀ u.diaBodyTm)) ((u.wk h).diaAt hle ha' hW ho) := by
    intro u W₀ W₁ W' hf₀ hle₀ Mo eW hle ha' hW ho
    subst eW
    have ho' : W₁.tree.Opened (u.diaY l) := Term.diaY_wk h u l ▸ ho
    have ha'' : W₁.tree.Arrow Γ.focus l := h.focus ▸ ha'
    exact (u.diaAt_of_move (h.tree.trans hle) ha'' hW ho' hf₀ hle₀ Mo (fun _ _ => rfl)).trans
      (Term.diaAt_wk h u hle ha' hW ho _ ha'' ho').symm
  have ha₀ : Γ'.tree.Arrow Γ'.focus (upd (fun p => p) (Γ.newAt Γ.focus) l (Γ.newAt Γ.focus)) :=
    by rw [eu]; exact ha
  have eC := Ctx.goto_congr (Γ := Γ') eu ha₀ ha
  exact WFF.goto_congr eu _ ha ((heq_of_eq (WFF.diaShape_move _)).trans
    (WFF.diaShape_heq eC (e₁ t) (e₁ s) (Ty.inst_c_move (V := Γ.toView) hB l)
      (d t _ _ _ (congrArg Ctx.toView (Ctx.openW_congr' (Ctx.openW_congr' eC (e₁ t) _ _)
        (e₁ s) _ _)) _ _ _ _)
      (d s _ _ _ (congrArg Ctx.toView (Ctx.openW_congr' (Ctx.openW_congr' eC (e₁ t) _ _)
        (e₁ s) _ _)) _ _ _ _)))

/-- ⭐**`≡` at `◇`, read one move away**: `ν`-elimination, the new branch sent to `l`. -/
def Proof.Img.eqH_dia_at {Γ : Ctx} {H : List (Hyp σ)} {hin : HypsIn H Γ} {A : Ty}
    {t s : Term σ Γ.toView (.dia A)}
    {l : Pos} (ha : Γ.tree.Arrow Γ.focus l) (p : Proof.Img σ Γ H (WFF.eqH (.dia A) t s)) :
    Proof.Img σ Γ H (.goto l ha (WFF.diaFact t s ha)) :=
  Proof.Img.cast (by rw [WFF.eqH_dia_move (Ctx.Inc.refl Γ) t s ha (WFF.eqH_dia t s), Term.wk_self,
    Term.wk_self]) (Proof.Img.nu_elim ha (Proof.Img.cast (WFF.eqH_dia t s) p))

/-- The content in a larger context at `l`: the same. -/
theorem Term.diaAt_up {V : View} {A : Ty} (t : Term σ V (.dia A)) {Ω Ω' : Ctx} (h : Ω.Inc Ω')
    {l : Pos} (hle : V.tree.Le Ω.tree) (ha : Ω.tree.Arrow V.focus l) (hW : Ω.focus = l)
    (ho : Ω.tree.Opened (t.diaY l)) :
    (t.diaAt (W := Ω.toView) hle ha hW ho).wk h =
      t.diaAt (W := Ω'.toView) (hle.trans h.tree) (h.tree.sk.arrow ha) (h.focus.trans hW)
        (h.tree.opened ho) :=
  eq_of_heq ((Term.wk_heq h _).trans ((Term.move_heq _
    (Ty.inst_c_move (V := V) (show A.Supp _ _ 1 from (Term.wfTy t).supp V.good V.here) l).symm
    (t.diaAt_heq hle ha hW ho)).trans ((Term.move_move (t.diaMoves hle ha hW ho) h.moves.view
      (t.diaMoves (hle.trans h.tree)
      (h.tree.sk.arrow ha) (h.focus.trans hW) (h.tree.opened ho)) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) _).trans (t.diaAt_heq (hle.trans h.tree) (h.tree.sk.arrow ha)
        (h.focus.trans hW) (h.tree.opened ho)).symm)))

/-- ⭐**`◇⁰_y` from another `◇⁰_y` fact**: the content, present for one formula, is present for
    another (`Pf.opn_of`). -/
def Proof.Img.opn_of {Γ : Ctx} {H : List (Hyp σ)} {y : Addr} {hy : ∃ X, Γ.tree.Wit y X}
    {ψ φ : WFF σ (Γ.openW y hy)} {hin : HypsIn H Γ} (p : Proof.Img σ Γ H (.opn y hy ψ) hin)
    (q : Proof.Img σ (Γ.openW y hy) H φ (hin.inc (Γ.inc_openW y hy))) :
    Proof.Img σ Γ H (.opn y hy φ) hin := by
  have ho : (Γ.openW y hy).tree.Opened (y.move (fun p => p) (fun r => r.name)) := by
    rw [Addr.move_id]
    exact hy.elim fun _ hX => hX.opened_openW
  exact .opn_elim p (Proof.Img.lift (.opn_intro (hin := hin.inc (Γ.inc_openW y hy)) ho
    (Proof.Img.weakTo (Ctx.inc_openW _ _ _) _ q _)) _)

/-- The inner of two nested `◇⁰`s, alone. -/
def Proof.Img.opn_inner {Γ : Ctx} {H : List (Hyp σ)} {y z : Addr} {hy : ∃ X, Γ.tree.Wit y X}
    {hz : ∃ X, Γ.tree.Wit z X} {hz' : ∃ X, (Γ.openW y hy).tree.Wit z X}
    {φ : WFF σ ((Γ.openW y hy).openW z hz')} (hin : HypsIn H Γ)
    (p : Proof.Img σ Γ H (.opn y hy (.opn z hz' φ))) : Proof.Img σ Γ H (.opn z hz .top) :=
  have hin' : HypsIn (⟨Γ.openW y hy, .opn z hz' φ⟩ :: H) (Γ.openW y hy) := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .refl _
    · exact (hin x hx).trans (Γ.inc_openW y hy).in
  .opn_elim p (Proof.Img.cast (WFF.opn_congr (Addr.move_id z).symm _ _
    (WFF.top_heq (Ctx.openW_congr (Addr.move_id z).symm _ _)))
    (Proof.Img.opn_of (Proof.Img.hyp List.mem_cons_self hin') (.top_intro _)))

/-- ⭐**`◇`'s fact where both contents are opened**: they are `≡`. -/
def Proof.Img.diaFact_open {Γ : Ctx} {H : List (Hyp σ)} {A : Ty}
    {t s : Term σ Γ.toView (.dia A)}
    {l : Pos} (ha : Γ.tree.Arrow Γ.focus l)
    {hin : HypsIn H (Γ.goto l ha)} (ho₁ : Γ.tree.Opened (t.diaY l))
    (ho₂ : Γ.tree.Opened (s.diaY l)) (p : Proof.Img σ (Γ.goto l ha) H (WFF.diaFact t s ha)) :
    Proof.Img σ (Γ.goto l ha) H (WFF.eqH (A.inst 0 l)
      (t.diaAt (W := (Γ.goto l ha).toView) (Tree.Le.refl _) ha rfl ho₁)
      (s.diaAt (W := (Γ.goto l ha).toView) (Tree.Le.refl _) ha rfl ho₂)) := by
  refine .opn_elim (.imp_elim p (.or_intro1 _ (.opn_intro (Γ := Γ.goto l ha) ho₁ .top_intro))) ?_
  refine .opn_elim (Proof.Img.hyp List.mem_cons_self) ?_
  refine Proof.Img.cast ?_ (Proof.Img.hyp List.mem_cons_self)
  rw [WFF.eqH_wk, WFF.eqH_wk, Term.diaAt_up, Term.diaAt_up, Term.diaAt_up, Term.diaAt_up]

/-- ⭐**`◇`'s fact from `≡` of the contents**, where both are opened. -/
def Proof.Img.diaFact_of_eq {Γ : Ctx} {H : List (Hyp σ)} {A : Ty}
    {t s : Term σ Γ.toView (.dia A)}
    {l : Pos} (ha : Γ.tree.Arrow Γ.focus l)
    {hin : HypsIn H (Γ.goto l ha)} (ho₁ : Γ.tree.Opened (t.diaY l))
    (ho₂ : Γ.tree.Opened (s.diaY l))
    (hm : ⟨Γ.goto l ha, WFF.eqH (A.inst 0 l)
      (t.diaAt (W := (Γ.goto l ha).toView) (Tree.Le.refl _) ha rfl ho₁)
      (s.diaAt (W := (Γ.goto l ha).toView) (Tree.Le.refl _) ha rfl ho₂)⟩ ∈ H) :
    Proof.Img σ (Γ.goto l ha) H (WFF.diaFact t s ha) := by
  refine .imp_intro (.opn_intro (Γ := Γ.goto l ha) ho₁ (.opn_intro (Γ := (Γ.goto l ha).openW _ _)
    ((Tree.le_openW _ _).opened ho₂)
    (Proof.Img.cast ?_ (.ax (List.mem_cons_of_mem _ hm)
      (((Γ.goto l ha).inc_openW _ _).trans (Ctx.inc_openW _ _ _))))))
  rw [WFF.eqH_wk, Term.diaAt_up, Term.diaAt_up]

/-- `◇`'s fact's consequent: both contents present at `l`, and `≡` there. -/
def WFF.diaBothAt {Γ : Ctx} {A : Ty} (t s : Term σ Γ.toView (.dia A)) {l : Pos}
    (ha : Γ.tree.Arrow Γ.focus l) : WFF σ (Γ.goto l ha) :=
  have h₁ := t.diaY_wit (Tree.Le.refl _) ha
  have h₂' := s.diaY_wit (Tree.le_openW _ (t.diaY l)) ((Tree.le_openW _ _).sk.arrow ha)
  have hle := (Tree.le_openW Γ.tree (t.diaY l)).trans (Tree.le_openW _ (s.diaY l))
  .opn (t.diaY l) h₁ (.opn (s.diaY l) h₂' (WFF.eqH (A.inst 0 l)
    (t.diaAt (W := (((Γ.goto l ha).openW _ h₁).openW _ h₂').toView) hle (hle.sk.arrow ha) rfl
      ((Tree.le_openW (Γ.tree.openW (t.diaY l)) (s.diaY l)).opened
        (h₁.elim fun _ hX => Tree.Wit.opened_openW hX)))
    (s.diaAt (W := (((Γ.goto l ha).openW _ h₁).openW _ h₂').toView) hle (hle.sk.arrow ha) rfl
      (h₂'.elim fun _ hX => Tree.Wit.opened_openW hX))))

/-- The consequent of `◇`'s fact, from `≡` of the contents. -/
def Proof.Img.diaBoth_of_eq {Γ : Ctx} {H : List (Hyp σ)} {A : Ty}
    {t s : Term σ Γ.toView (.dia A)}
    {l : Pos} (ha : Γ.tree.Arrow Γ.focus l)
    {hin : HypsIn H (Γ.goto l ha)} (ho₁ : Γ.tree.Opened (t.diaY l))
    (ho₂ : Γ.tree.Opened (s.diaY l))
    (hm : ⟨Γ.goto l ha, WFF.eqH (A.inst 0 l)
      (t.diaAt (W := (Γ.goto l ha).toView) (Tree.Le.refl _) ha rfl ho₁)
      (s.diaAt (W := (Γ.goto l ha).toView) (Tree.Le.refl _) ha rfl ho₂)⟩ ∈ H) :
    Proof.Img σ (Γ.goto l ha) H (WFF.diaBothAt t s ha) := by
  refine .opn_intro (Γ := Γ.goto l ha) ho₁ (.opn_intro (Γ := (Γ.goto l ha).openW _ _)
    ((Tree.le_openW _ _).opened ho₂)
    (Proof.Img.cast ?_ (.ax hm (((Γ.goto l ha).inc_openW _ _).trans (Ctx.inc_openW _ _ _)))))
  rw [WFF.eqH_wk, Term.diaAt_up, Term.diaAt_up]

/-- A `goto` of an implication equal to another: the `goto`s of the consequents. -/
theorem WFF.goto_imp_cons {Γ : Ctx} {t t' : Pos} {ha : Γ.tree.Arrow Γ.focus t}
    {ha' : Γ.tree.Arrow Γ.focus t'} {a b : WFF σ (Γ.goto t ha)} {a' b' : WFF σ (Γ.goto t' ha')}
    (h : WFF.goto t ha (.imp a b) = WFF.goto t' ha' (.imp a' b')) :
    WFF.goto t ha b = WFF.goto t' ha' b' := by
  obtain ⟨rfl, h₂⟩ := WFF.goto.inj h
  obtain ⟨-, rfl⟩ := WFF.imp.inj (eq_of_heq h₂)
  rfl

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)} {H : Henk g S}

/-! ## Presence -/

/-- `◇⁰_y ⊤` at a position, at a later stage. -/
theorem holds_opn_up {m K : ℕ} (hm : m ≤ K) {v : Pos} (hv : (g.L m).Has v) (hv' : (g.L K).Has v)
    {y : Addr} (hy : ∃ X, (g.L m).Wit y X) (hy' : ∃ X, (g.L K).Wit y X) :
    Holds g S ⟨g.cx K v hv', .opn y hy' .top⟩ ↔ Holds g S ⟨g.cx m v hv, .opn y hy .top⟩ := by
  rw [← Holds.wk_iff (Grow.cx_inc hm hv hv') (Grow.cx_lim hv')]
  have e : (WFF.opn y hy .top : WFF σ (g.cx m v hv)).wk (Grow.cx_inc hm hv hv') =
      .opn y hy' .top :=
    WFF.opn_congr (Addr.move_id y) _ _ (WFF.top_heq (Ctx.openW_congr (Addr.move_id y) _ _))
  rw [e]

/-- `◇⁰_y ⊤` at a position does not depend on the stage. -/
theorem holds_opn {m m' : ℕ} {v : Pos} (hv : (g.L m).Has v) (hv' : (g.L m').Has v) {y : Addr}
    (hy : ∃ X, (g.L m).Wit y X) (hy' : ∃ X, (g.L m').Wit y X) :
    Holds g S ⟨g.cx m v hv, .opn y hy .top⟩ ↔ Holds g S ⟨g.cx m' v hv', .opn y hy' .top⟩ :=
  (holds_opn_up (Nat.le_max_left m m') hv (Grow.has_up (Nat.le_max_left m m') hv) hy
    (hy.imp fun _ hX => (g.mono (Nat.le_max_left m m')).wit hX)).symm.trans
  (holds_opn_up (Nat.le_max_right m m') hv' _ hy' _)

variable (g S) in
/-- ⭐**A possible object of a stage is present at `v`**, read at a stage with the move. -/
def Pres {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w} (hv : (g.L m).Has v)
    (ha : (g.L m).Arrow w v) {A : Ty} (t : Term σ (g.cx n w h).toView (.dia A)) : Prop :=
  Holds g S ⟨g.cx m v hv, .opn (t.diaY v) (t.diaY_wit (g.mono hm) ha) .top⟩

theorem pres_stage {n m m' : ℕ} (hm : n ≤ m) (hm' : n ≤ m') {w v : Pos} {h : (g.L n).Has w}
    (hv : (g.L m).Has v) (hv' : (g.L m').Has v) (ha : (g.L m).Arrow w v)
    (ha' : (g.L m').Arrow w v) {A : Ty} (t : Term σ (g.cx n w h).toView (.dia A)) :
    Pres g S hm hv ha t ↔ Pres g S hm' hv' ha' t :=
  holds_opn hv hv' _ _

theorem pres_wk {n n' m : ℕ} (hn : n ≤ n') (hm : n' ≤ m) {w v : Pos} {h : (g.L n).Has w}
    {h' : (g.L n').Has w} (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : Ty}
    (t : Term σ (g.cx n w h).toView (.dia A)) :
    Pres g S hm hv ha (t.wk (Grow.cx_inc hn h h')) ↔ Pres g S (hn.trans hm) hv ha t := by
  unfold Pres
  rw [WFF.opn_congr (Γ := g.cx m v hv) (Term.diaY_wk _ t v) _
    (t.diaY_wit (g.mono (hn.trans hm)) ha) (WFF.top_heq (Ctx.openW_congr (Term.diaY_wk _ t v) _ _))]

/-- ⭐**`≡` possible objects are present at the same successors.** -/
theorem pres_of_eq {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w}
    (hv : (g.L m).Has v) (ha : (g.L m).Arrow w v) {A : Ty}
    {t s : Term σ (g.cx n w h).toView (.dia A)} (he : EqAt g S t s) :
    Pres g S hm hv ha t ↔ Pres g S hm hv ha s := by
  have hw := Grow.has_up hm h
  have he' := (eqAt_wk hm (h' := hw) t s).mpr he
  have hd : Holds g S ⟨g.cx m v hv, WFF.diaFact (t.wk (Grow.cx_inc hm h hw))
      (s.wk (Grow.cx_inc hm h hw)) ha⟩ :=
    (Holds.goto_iff (Grow.cx_lim hw)).mp
      (he'.map (Proof.Img.eqH_dia_at ha (Proof.Img.hyp List.mem_cons_self)))
  refine (pres_wk hm le_rfl (h' := hw) hv ha t).symm.trans
    (Iff.trans ?_ (pres_wk hm le_rfl (h' := hw) hv ha s))
  constructor
  · intro hp
    exact (hd.map₂ hp (.imp_elim (Proof.Img.hyp List.mem_cons_self)
      (.or_intro1 _ (Proof.Img.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))).map
      (Proof.Img.opn_inner (fun x hx => by rw [List.mem_singleton.mp hx]; exact .refl _)
        (Proof.Img.hyp List.mem_cons_self))
  · intro hp
    exact (hd.map₂ hp (.imp_elim (Proof.Img.hyp List.mem_cons_self)
      (.or_intro2 _ (Proof.Img.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))).map
      (Proof.Img.opn_of (Proof.Img.hyp List.mem_cons_self) (.top_intro _))

/-- Terms of one object are present at the same worlds. -/
theorem pres_ob {w v : Pos} {A : Ty} {n n' m m' : ℕ} {h : (g.L n).Has w}
    {h' : (g.L n').Has w} {t : Term σ (g.cx n w h).toView (.dia A)}
    {t' : Term σ (g.cx n' w h').toView (.dia A)} (e : ob (S := S) t = ob t')
    (hm : n ≤ m) (hm' : n' ≤ m') (hv : (g.L m).Has v) (hv' : (g.L m').Has v)
    (ha : (g.L m).Arrow w v) (ha' : (g.L m').Arrow w v) :
    Pres g S hm hv ha t ↔ Pres g S hm' hv' ha' t' := by
  have l₁ := Nat.le_max_left n n'
  have l₂ := Nat.le_max_right n n'
  have hN := Grow.has_up l₁ h
  rw [← ob_wk l₁ (h' := hN), ← ob_wk l₂ (h' := hN), ob_eq_iff] at e
  have hM : max n n' ≤ max (max m m') (max n n') := Nat.le_max_right _ _
  have hmM : m ≤ max (max m m') (max n n') := (Nat.le_max_left m m').trans (Nat.le_max_left _ _)
  have hvM := Grow.has_up hmM hv
  have haM := arrow_of_le hmM ha
  have k := pres_of_eq hM hvM haM e
  rw [pres_wk l₁ hM hvM haM t, pres_wk l₂ hM hvM haM t'] at k
  exact (pres_stage _ _ hv hvM ha haM t).trans (k.trans (pres_stage _ _ hvM hv' haM ha' t'))

variable (g S) in
/-- ⭐**Where a possible object is present**: one of its terms is, at a stage with the move. -/
def posExt {w : Pos} {A : Ty} (q : Obj (σ := σ) g S w (.dia A)) (v : Pos) : Prop :=
  ∃ (n : ℕ) (h : (g.L n).Has w) (t : Term σ (g.cx n w h).toView (.dia A)) (_ : q = ob t)
    (hv : (g.L n).Has v) (ha : (g.L n).Arrow w v), Pres g S le_rfl hv ha t

/-- ⭐**Presence, by any term and stage.** -/
theorem posExt_ob {w v : Pos} {A : Ty} {n m : ℕ} {h : (g.L n).Has w}
    (t : Term σ (g.cx n w h).toView (.dia A)) (hm : n ≤ m) (hv : (g.L m).Has v)
    (ha : (g.L m).Arrow w v) : posExt g S (ob t) v ↔ Pres g S hm hv ha t := by
  constructor
  · rintro ⟨n', h', t', e, hv', ha', hp⟩
    exact (pres_ob e.symm le_rfl hm hv' hv ha' ha).mp hp
  · intro hp
    have hw := Grow.has_up hm h
    exact ⟨m, hw, t.wk (Grow.cx_inc hm h hw), (ob_wk hm t).symm, hv, ha,
      (pres_wk hm le_rfl hv ha t).mpr hp⟩

theorem posExt_acc {w v : Pos} {A : Ty} {q : Obj (σ := σ) g S w (.dia A)}
    (h : posExt g S q v) : Acc g w v :=
  h.elim fun n ⟨_, _, _, _, ha, _⟩ => ⟨n, ha⟩

/-- A present content is opened at a later stage. -/
theorem pres_opened (H : Henk g S) {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w}
    {hv : (g.L m).Has v} {ha : (g.L m).Arrow w v} {A : Ty}
    {t : Term σ (g.cx n w h).toView (.dia A)} (hp : Pres g S hm hv ha t) :
    ∃ K, m ≤ K ∧ (g.L K).Opened (t.diaY v) := by
  obtain ⟨k, hx, hk⟩ := H.opn hp
  have h₃ := hk _ _ _ rfl
  obtain ⟨K, hSer⟩ := h₃.lim
  refine ⟨max K m, Nat.le_max_right _ _, ?_⟩
  have hy : ∃ X, ((g.cx m v hv).on (g.C k) hx).tree.Wit
      ((t.diaY v).move (fun p => p) (fun r => r.name)) X := by
    rw [Addr.move_id]
    exact (t.diaY_wit (g.mono hm) ha).imp fun _ hX => hx.tree.wit hX
  have ho := hSer.tree.opened (hy.elim fun _ hX => Tree.Wit.opened_openW hX)
  rw [Addr.move_id] at ho
  exact (g.mono (Nat.le_max_left K m)).opened ho

/-! ## Contents -/

/-- A term for a possible object, with a later stage where its content at `v` is opened. -/
structure PosRep (w : Pos) {A : Ty} (q : Obj (σ := σ) g S w (.dia A)) (v : Pos) : Type where
  n : ℕ
  h : (g.L n).Has w
  t : Term σ (g.cx n w h).toView (.dia A)
  eq : q = ob t
  K : ℕ
  hn : n ≤ K
  hv : (g.L K).Has v
  ha : (g.L K).Arrow w v
  ho : (g.L K).Opened (t.diaY v)

theorem PosRep.nonempty (H : Henk g S) {w : Pos} {A : Ty} {q : Obj (σ := σ) g S w (.dia A)}
    {v : Pos} (hp : posExt g S q v) : Nonempty (PosRep w q v) := by
  obtain ⟨n, h, t, rfl, hv, ha, hpr⟩ := hp
  obtain ⟨K, hSer, ho⟩ := pres_opened H le_rfl hpr
  exact ⟨⟨n, h, t, rfl, K, hSer, Grow.has_up hSer hv, arrow_of_le hSer ha, ho⟩⟩

/-- ⭐**Terms of one object have one content.** -/
theorem val_diaAt_eq {w : Pos} (v : g.World) {A : Ty} {n n' K K' : ℕ}
    {h : (g.L n).Has w} {h' : (g.L n').Has w} {t : Term σ (g.cx n w h).toView (.dia A)}
    {t' : Term σ (g.cx n' w h').toView (.dia A)} (e : ob (S := S) t = ob t')
    (hn : n ≤ K) (hn' : n' ≤ K') (hv : (g.L K).Has v.1) (hv' : (g.L K').Has v.1)
    (ha : (g.L K).Arrow w v.1) (ha' : (g.L K').Arrow w v.1)
    (ho : (g.L K).Opened (t.diaY v.1)) (ho' : (g.L K').Opened (t'.diaY v.1)) :
    val (S := S) (H := H) _ (w := v) (h := hv)
        (t.diaAt (W := (g.cx K v.1 hv).toView) (g.mono hn) ha rfl ho) =
      val _ (w := v) (h := hv')
        (t'.diaAt (W := (g.cx K' v.1 hv').toView) (g.mono hn') ha' rfl ho') := by
  have k₁ : K ≤ max (max K K') (max n n') := (Nat.le_max_left K K').trans (Nat.le_max_left _ _)
  have k₂ : K' ≤ max (max K K') (max n n') :=
    (Nat.le_max_right K K').trans (Nat.le_max_left _ _)
  have l₁ : n ≤ max (max K K') (max n n') := hn.trans k₁
  have l₂ : n' ≤ max (max K K') (max n n') := hn'.trans k₂
  have hwM := Grow.has_up l₁ h
  have hvM := Grow.has_up k₁ hv
  have haM := arrow_of_le k₁ ha
  have hoM := (g.mono k₁).opened ho
  have hoM' := (g.mono k₂).opened ho'
  rw [← ob_wk l₁ (h' := hwM), ← ob_wk l₂ (h' := hwM), ob_eq_iff] at e
  have hd := (Holds.goto_iff (Grow.cx_lim hwM)).mp
    (e.map (Proof.Img.eqH_dia_at haM (Proof.Img.hyp List.mem_cons_self)))
  have ho₁ : (g.L (max (max K K') (max n n'))).Opened ((t.wk (Grow.cx_inc l₁ h hwM)).diaY v.1) := by
    rw [Term.diaY_wk]; exact hoM
  have ho₂ : (g.L (max (max K K') (max n n'))).Opened
      ((t'.wk (Grow.cx_inc l₂ h' hwM)).diaY v.1) := by
    rw [Term.diaY_wk]; exact hoM'
  have hq := hd.map (Proof.Img.diaFact_open haM ho₁ ho₂ (Proof.Img.hyp List.mem_cons_self))
  have hq' := (val_eq_iff (S := S) (H := H) _ (w := v) (h := hvM)).mpr hq
  rw [eq_of_heq (Term.diaAt_wk (Grow.cx_inc l₁ h hwM) t
      (W := (g.cx (max (max K K') (max n n')) v.1 hvM).toView) (Tree.Le.refl _) haM rfl ho₁
      (g.mono l₁) haM hoM),
    eq_of_heq (Term.diaAt_wk (Grow.cx_inc l₂ h' hwM) t'
      (W := (g.cx (max (max K K') (max n n')) v.1 hvM).toView) (Tree.Le.refl _) haM rfl ho₂
      (g.mono l₂) haM hoM')] at hq'
  rw [← val_wk _ k₁ (h' := hvM), ← val_wk _ k₂ (h' := hvM), Term.diaAt_up, Term.diaAt_up]
  exact hq'

variable (H)

/-- ⭐**A possible object's content where it is present.** -/
noncomputable def cont {w : g.World} {F : SemTy g.World} (x : (frame g S H).Pos w F)
    (v : g.World) (hx : posExt g S x.2 v.1) : (frame g S H).Dom v (F.inst 0 v) :=
  let r := Classical.choice (PosRep.nonempty H hx)
  cast (congrArg ((frame g S H).Dom v) ((csem_inst v x.1.1).trans
    (congrArg (SemTy.inst 0 v) x.1.2)))
    (val (S := S) (H := H) _ (w := v) (h := r.hv)
      (r.t.diaAt (W := (g.cx r.K v.1 r.hv).toView) (g.mono r.hn) r.ha rfl r.ho))

/-- ⭐**A possible object's content, by any term and stage.** -/
theorem cont_ob {w : g.World} {A : Ty} {F : SemTy g.World}
    (hA : csemB g A = F) {n K : ℕ}
    {h : (g.L n).Has w.1} (t : Term σ (g.cx n w.1 h).toView (.dia A)) (v : g.World)
    (hp : posExt g S (ob t) v.1) (hn : n ≤ K) (hv : (g.L K).Has v.1)
    (ha : (g.L K).Arrow w.1 v.1) (ho : (g.L K).Opened (t.diaY v.1)) :
    cont H (⟨⟨A, hA⟩, ob t⟩ : (frame g S H).Pos w F) v hp =
      cast (congrArg ((frame g S H).Dom v) ((csem_inst v A).trans
        (congrArg (SemTy.inst 0 v) hA)))
        (val (S := S) (H := H) _ (w := v) (h := hv)
          (t.diaAt (W := (g.cx K v.1 hv).toView) (g.mono hn) ha rfl ho)) := by
  unfold cont
  dsimp only
  set r := Classical.choice (PosRep.nonempty H hp)
  exact congrArg (cast _) (val_diaAt_eq v r.eq.symm r.hn hn r.hv hv r.ha ha r.ho ho)

include H in
theorem Holds.not_imp {Δ : Ctx} (hΔ : Δ.Lim g) {φ ψ : WFF σ Δ}
    (h : ¬ Holds g S ⟨Δ, φ.imp ψ⟩) : Holds g S ⟨Δ, φ⟩ ∧ ¬ Holds g S ⟨Δ, ψ⟩ := by
  rw [Holds.imp_iff H.cons H.comp hΔ] at h
  exact Classical.not_imp.mp h

/-- ⭐**A new branch where `◇`'s fact fails at every later stage** contradicts the same
    presence and contents there. -/
theorem pos_bad {w : g.World} {A : Ty} {F : SemTy g.World}
    (hA : csemB g A = F) {n : ℕ} {h : (g.L n).Has w.1}
    (t s : Term σ (g.cx n w.1 h).toView (.dia A)) {l : Pos} {N₀ : ℕ}
    (bad : ∀ N, N₀ ≤ N → ∃ (hn : n ≤ N) (hw : (g.L N).Has w.1) (ha : (g.L N).Arrow w.1 l),
      ¬ Holds g S ⟨g.cx N l ha.has.2, WFF.diaFact (t.wk (Grow.cx_inc hn h hw))
        (s.wk (Grow.cx_inc hn h hw)) ha⟩)
    (hE : ∀ u : g.World, u.1 = l → (posExt g S (ob t) u.1 ↔ posExt g S (ob s) u.1))
    (hV : ∀ (u : g.World), u.1 = l → ∀ (hp : posExt g S (ob t) u.1)
      (hq : posExt g S (ob s) u.1),
      cont H (⟨⟨A, hA⟩, ob t⟩ : (frame g S H).Pos w F) u hp =
        cont H (⟨⟨A, hA⟩, ob s⟩ : (frame g S H).Pos w F) u hq) : False := by
  obtain ⟨hn, hw, ha, hb⟩ := bad N₀ le_rfl
  have hl := ha.has.2
  obtain ⟨hP, -⟩ := Holds.not_imp H (Grow.cx_lim hl) hb
  have both : posExt g S (ob t) l ∧ posExt g S (ob s) l := by
    rcases (Holds.or_iff H.cons H.comp (Grow.cx_lim hl)).mp hP with h₁ | h₁
    · have pt : posExt g S (ob t) l := by
        rw [← ob_wk hn (h' := hw) t]
        exact (posExt_ob _ le_rfl hl ha).mpr h₁
      exact ⟨pt, (hE ⟨l, N₀, hl⟩ rfl).mp pt⟩
    · have ps : posExt g S (ob s) l := by
        rw [← ob_wk hn (h' := hw) s]
        exact (posExt_ob _ le_rfl hl ha).mpr h₁
      exact ⟨(hE ⟨l, N₀, hl⟩ rfl).mpr ps, ps⟩
  obtain ⟨K₁, hK₁, ho₁⟩ := pres_opened H hn ((posExt_ob t hn hl ha).mp both.1)
  obtain ⟨K₂, hK₂, ho₂⟩ := pres_opened H hn ((posExt_ob s hn hl ha).mp both.2)
  obtain ⟨hnK, hwK, haK, hbK⟩ := bad (max K₁ K₂) (hK₁.trans (Nat.le_max_left _ _))
  have hlK := haK.has.2
  have ho₁' := (g.mono (Nat.le_max_left K₁ K₂)).opened ho₁
  have ho₂' := (g.mono (Nat.le_max_right K₁ K₂)).opened ho₂
  have ho₁'' : (g.L (max K₁ K₂)).Opened ((t.wk (Grow.cx_inc hnK h hwK)).diaY l) := by
    rw [Term.diaY_wk]; exact ho₁'
  have ho₂'' : (g.L (max K₁ K₂)).Opened ((s.wk (Grow.cx_inc hnK h hwK)).diaY l) := by
    rw [Term.diaY_wk]; exact ho₂'
  have e := hV ⟨l, N₀, hl⟩ rfl both.1 both.2
  rw [cont_ob H hA t _ _ hnK hlK haK ho₁', cont_ob H hA s _ _ hnK hlK haK ho₂', cast_inj,
    val_eq_iff] at e
  rw [← eq_of_heq (Term.diaAt_wk (Grow.cx_inc hnK h hwK) t
      (W := (g.cx (max K₁ K₂) l hlK).toView) (Tree.Le.refl _) haK rfl ho₁'' (g.mono hnK) haK ho₁'),
    ← eq_of_heq (Term.diaAt_wk (Grow.cx_inc hnK h hwK) s
      (W := (g.cx (max K₁ K₂) l hlK).toView) (Tree.Le.refl _) haK rfl ho₂'' (g.mono hnK) haK
        ho₂')] at e
  exact hbK (e.map (Proof.Img.diaFact_of_eq (Γ := g.cx (max K₁ K₂) w.1 hwK) haK ho₁'' ho₂''
    (List.mem_singleton_self _)))


/-- ⭐**A possible object is its extent and its contents**, by `henk_nu`: a witness of `¬≡` is a
    new branch where one is present and the contents are not `≡`. -/
theorem pos_inj {w : g.World} {F : SemTy g.World} {p q : (frame g S H).Pos w F}
    (hE : ∀ v : g.World, posExt g S p.2 v.1 ↔ posExt g S q.2 v.1)
    (hV : ∀ (v : g.World) (hp : posExt g S p.2 v.1) (hq : posExt g S q.2 v.1),
      cont H p v hp = cont H q v hq) : p = q := by
  obtain ⟨⟨A, hA⟩, qa⟩ := p
  obtain ⟨⟨A', hA'⟩, qb⟩ := q
  obtain ⟨n, h, t, s, rfl, rfl⟩ := exists_ob₂ qa qb
  obtain rfl : A = A' := by
    have hs : (g.L n).SuppTy (.dia A) := (Term.wfTy t).supp (g.C n).good h
    have hs' : (g.L n).SuppTy (.dia A') := (Term.wfTy s).supp (g.C n).good h
    have e' : csem g (.dia A) = csem g (.dia A') := congrArg SemTy.dia (hA.trans hA'.symm)
    injection csem_inj hs hs' e'
  refine congrArg (fun q => (⟨⟨A, hA⟩, q⟩ : (frame g S H).Pos w F)) (ob_eq_iff.mpr ?_)
  refine (H.comp _ (Grow.cx_lim h) (WFF.eqH (.dia A) t s)).resolve_right fun h₂ => ?_
  rw [WFF.eqH_dia] at h₂
  obtain ⟨l, N₀, hf⟩ := nu_witness H h₂
  refine pos_bad H hA t s (l := l) (N₀ := N₀) (fun N hN => ?_) (fun u _ => hE u) (fun u _ => hV u)
  obtain ⟨hn, hw, ha, h₅⟩ := hf N hN
  rw [WFF.eqH_dia_move (Grow.cx_inc hn h hw) t s ha (WFF.eqH_dia t s)] at h₅
  exact ⟨hn, hw, ha, fun hh =>
    Holds.not_both H.cons ((Holds.goto_iff (Grow.cx_lim hw)).mpr hh) h₅⟩

/-- ⭐**Injectivity of the canonical content map** (plan §7.2j): one content in common, where
    both are present, is the consequent of `≡`'s fact at a stage with the arrow, and the
    injectivity rule gives `≡`. -/
theorem cont_injK {k : Kind} (hs : ModalSys.inj .dia k = true) {w v : g.World}
    (hk : (frame g S H).RelK k w v) {F : SemTy g.World}
    {p q : (frame g S H).Pos w F} (hp : posExt g S p.2 v.1) (hq : posExt g S q.2 v.1)
    (e : cont H p v hp = cont H q v hq) : p = q := by
  obtain ⟨⟨A, hA⟩, qa⟩ := p
  obtain ⟨⟨A', hA'⟩, qb⟩ := q
  obtain ⟨n, h, t, s, rfl, rfl⟩ := exists_ob₂ qa qb
  obtain rfl : A = A' := by
    have hs₁ : (g.L n).SuppTy (.dia A) := (Term.wfTy t).supp (g.C n).good h
    have hs₂ : (g.L n).SuppTy (.dia A') := (Term.wfTy s).supp (g.C n).good h
    have e' : csem g (.dia A) = csem g (.dia A') := congrArg SemTy.dia (hA.trans hA'.symm)
    injection csem_inj hs₁ hs₂ e'
  obtain ⟨N₀, hK⟩ := relK_stage hk
  have hn₁ : n ≤ max n N₀ := Nat.le_max_left _ _
  have hK₁ : (g.L (max n N₀)).ArrowK k w.1 v.1 := (g.mono (Nat.le_max_right _ _)).sk.arrowK hK
  have hv₁ := hK₁.arrow.has.2
  obtain ⟨K₁, hK₁', ho₁⟩ := pres_opened H hn₁ ((posExt_ob t hn₁ hv₁ hK₁.arrow).mp hp)
  obtain ⟨K₂, hK₂', ho₂⟩ := pres_opened H hn₁ ((posExt_ob s hn₁ hv₁ hK₁.arrow).mp hq)
  have hNK : max n N₀ ≤ max K₁ K₂ := hK₁'.trans (Nat.le_max_left _ _)
  have hnK : n ≤ max K₁ K₂ := hn₁.trans hNK
  have hwK : (g.L (max K₁ K₂)).Has w.1 := (g.mono hnK).sk.has _ h
  have hKK : (g.L (max K₁ K₂)).ArrowK k w.1 v.1 := (g.mono hNK).sk.arrowK hK₁
  have haK := hKK.arrow
  have hvK := haK.has.2
  have ho₁' := (g.mono (Nat.le_max_left K₁ K₂)).opened ho₁
  have ho₂' := (g.mono (Nat.le_max_right K₁ K₂)).opened ho₂
  have ho₁'' : (g.L (max K₁ K₂)).Opened ((t.wk (Grow.cx_inc hnK h hwK)).diaY v.1) := by
    rw [Term.diaY_wk]; exact ho₁'
  have ho₂'' : (g.L (max K₁ K₂)).Opened ((s.wk (Grow.cx_inc hnK h hwK)).diaY v.1) := by
    rw [Term.diaY_wk]; exact ho₂'
  have e' := e
  rw [cont_ob H hA t _ _ hnK hvK haK ho₁', cont_ob H hA s _ _ hnK hvK haK ho₂', cast_inj,
    val_eq_iff] at e'
  rw [← eq_of_heq (Term.diaAt_wk (Grow.cx_inc hnK h hwK) t
      (W := (g.cx (max K₁ K₂) v.1 hvK).toView) (Tree.Le.refl _) haK rfl ho₁'' (g.mono hnK) haK
        ho₁'),
    ← eq_of_heq (Term.diaAt_wk (Grow.cx_inc hnK h hwK) s
      (W := (g.cx (max K₁ K₂) v.1 hvK).toView) (Tree.Le.refl _) haK rfl ho₂'' (g.mono hnK) haK
        ho₂')] at e'
  have hcons := e'.map (Proof.Img.diaBoth_of_eq (Γ := g.cx _ w.1 hwK)
    (t := t.wk (Grow.cx_inc hnK h hwK)) (s := s.wk (Grow.cx_inc hnK h hwK)) haK ho₁'' ho₂''
    (List.mem_singleton_self _))
  have E := WFF.eqH_dia_move (Ctx.Inc.refl _) (t.wk (Grow.cx_inc hnK h hwK))
    (s.wk (Grow.cx_inc hnK h hwK)) haK (WFF.eqH_dia_both _ _)
  rw [Term.wk_self, Term.wk_self] at E
  have epre := WFF.goto_imp_cons E
  refine congrArg (fun q => (⟨⟨A, hA⟩, q⟩ : (frame g S H).Pos w F)) ?_
  rw [← ob_wk hnK (h' := hwK) t, ← ob_wk hnK (h' := hwK) s]
  refine ob_eq_iff.mpr ?_
  unfold EqAt
  have hpre : Holds g S ⟨g.cx _ w.1 hwK, (WFF.goto _ (Ctx.arrow_nu _ _ (g.cx _ w.1 hwK).here)
      (WFF.eqHDiaBoth (t.wk (Grow.cx_inc hnK h hwK)) (s.wk (Grow.cx_inc hnK h hwK)))).move
      ((g.cx _ w.1 hwK).nuE _ (g.cx _ w.1 hwK).here haK)⟩ := by
    have epre' : (WFF.goto _ (Ctx.arrow_nu _ _ (g.cx _ w.1 hwK).here)
        (WFF.eqHDiaBoth (t.wk (Grow.cx_inc hnK h hwK)) (s.wk (Grow.cx_inc hnK h hwK)))).move
        ((g.cx _ w.1 hwK).nuE _ (g.cx _ w.1 hwK).here haK) =
        WFF.goto v.1 haK (WFF.diaBothAt (t.wk (Grow.cx_inc hnK h hwK))
          (s.wk (Grow.cx_inc hnK h hwK)) haK) := epre
    rw [epre']
    exact (Holds.goto_iff (Grow.cx_lim hwK)).mpr hcons
  exact Holds.map hpre (.law (.dia hs hKK _ _) (Proof.Img.hyp List.mem_cons_self))

/-- ⭐**Injectivity of the canonical lift of possible objects** (plan §7.2j): the same presence
    and contents at every successor of `v` give the lift law's premise, by `henk_nu` at `v`
    (`pos_bad` at a witness), and the law gives `≡`. -/
theorem cont_liftK {k : Kind} (hs : ModalSys.inj .dia k = true) {w v : g.World}
    (hk : (frame g S H).LiftK k w v) {F : SemTy g.World}
    {p q : (frame g S H).Pos w F}
    (hE : ∀ u : g.World, (frame g S H).R v u → (posExt g S p.2 u.1 ↔ posExt g S q.2 u.1))
    (hV : ∀ u : g.World, (frame g S H).R v u → ∀ hp hq, cont H p u hp = cont H q u hq) :
    p = q := by
  obtain ⟨⟨A, hA⟩, qa⟩ := p
  obtain ⟨⟨A', hA'⟩, qb⟩ := q
  obtain ⟨n, h, t, s, rfl, rfl⟩ := exists_ob₂ qa qb
  obtain rfl : A = A' := by
    have hs₁ : (g.L n).SuppTy (.dia A) := (Term.wfTy t).supp (g.C n).good h
    have hs₂ : (g.L n).SuppTy (.dia A') := (Term.wfTy s).supp (g.C n).good h
    have e' : csem g (.dia A) = csem g (.dia A') := congrArg SemTy.dia (hA.trans hA'.symm)
    injection csem_inj hs₁ hs₂ e'
  obtain ⟨N₀, hK⟩ := liftK_stage hk
  have hn : n ≤ max n N₀ := Nat.le_max_left _ _
  have hN : (g.L (max n N₀)).Has w.1 := (g.mono hn).sk.has _ h
  have hK' : (g.L (max n N₀)).LiftK k w.1 v.1 := (g.mono (Nat.le_max_right _ _)).sk.liftK hK
  refine congrArg (fun q => (⟨⟨A, hA⟩, q⟩ : (frame g S H).Pos w F)) ?_
  rw [← ob_wk hn (h' := hN) t, ← ob_wk hn (h' := hN) s]
  refine ob_eq_iff.mpr ?_
  unfold EqAt
  refine Holds.map ?_ (.law (.liftD hs hK' _ _) (Proof.Img.hyp List.mem_cons_self))
  refine (H.comp _ (Grow.cx_lim hN) _).resolve_right fun h₂ => ?_
  obtain ⟨l, N₁, hf⟩ := nu_witness_at H h₂
  obtain ⟨-, -, hvl, -⟩ := hf N₁ le_rfl
  have hR : ∀ u : g.World, u.1 = l → (frame g S H).R v u := fun u hu =>
    ⟨N₁, by rw [hu]; exact hvl⟩
  refine pos_bad H hA t s (l := l) (N₀ := N₁) (fun N hN₁ => ?_) (fun u hu => hE u (hR u hu))
    (fun u hu => hV u (hR u hu))
  obtain ⟨hn', hw, ha, h₅⟩ := hf N hN₁
  have haw : (g.L N).Arrow w.1 l :=
    Tree.LiftK.succ ((g.mono hn').sk.liftK hK') ha
  rw [WFF.move_liftE_nuE (Grow.cx_inc hn' hN hw) hK'.has ((g.cx _ w.1 hN).liftArrow hK') ha
    haw, WFF.eqH_dia_move (Grow.cx_inc hn' hN hw) _ _ haw (WFF.eqH_dia_nu _ _), Term.wk_wk,
    Term.wk_wk] at h₅
  exact ⟨hn.trans hn', hw, haw, fun hh =>
    Holds.not_both H.cons ((Holds.goto_iff (Grow.cx_lim hw)).mpr hh) h₅⟩

end Canon

end V14
