import QML.QML_v14_LeibCong

/-!
# QML v14 — ⭐Leibniz along `≡`

As V13's `QML_v13_Leibniz`, without the walk.  `Proof.Raw.leib`: two related substitutions send a
formula to formulas that imply each other, both ways (`LeibAt`), by induction on the formula.
* `ν`: the facts are read in the larger tree, and `ν`'s body is read up its own branch
  (`Proof.Raw.nu_up`); `goto`: the same tree, refocused.
* `∀`/`∃`: one side's slot gets the η-expanded fresh root (from `∀`-elimination or
  `∃`-introduction), the other's the fresh root itself (`instFresh`); they are the same term
  (`EntRel.same`).
* ⭐`◇⁰` at a possible object's content: `w`'s fact at `◇`, read along the move to the content's
  world (`EqFact.dia`), at the target refocused there, opens both images at once, their contents
  `≡`, and that fact is recorded for the body.  The two foci are joined through `⊥`, which is
  global (reductio).

`Proof.Raw.leibniz`: from `t ≡ s` and `φ[t]`, `φ[s]`, at every type and every context.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Structural helpers -/


/-- A supply with one more fact. -/
def Supply.cons {E H : List (Hyp σ)} {Δ : Ctx} (S : Supply E Δ H) (x : Hyp σ)
    (px : ∀ hx : x.1.In Δ, Proof.Raw σ (x.1.on Δ hx) H (x.2.wk (Ctx.inc_on hx))) :
    Supply (x :: E) Δ H
  | 0, y, hi, hy => by
      obtain rfl : x = y := Option.some.inj hi
      exact px hy
  | i + 1, y, hi, hy => S i y hi hy

/-- A substitution into a larger tree, the focus and next branch number kept. -/
theorem Subst.OnC.mono {θ : Subst σ} {Γ Δ Δ' : Ctx} (h : θ.OnC Γ Δ) (hle : Δ.tree.Le Δ'.tree)
    (hf : Δ'.focus = Δ.focus) (hb : Δ'.bd = Δ.bd) : θ.OnC Γ Δ' :=
  ⟨⟨hf.trans h.view.focus, hb.trans h.view.bd, h.view.ok.mono hle⟩⟩

theorem Tree.Wit.unique {L : Tree} : ∀ {y : Addr} {X X' : Ty}, L.Wit y X → L.Wit y X' → X = X'
  | .step _ (.dia (.free _)), _, _, ⟨_, h, _, e⟩, ⟨_, h', _, e'⟩ => by
      rw [e, e', Ty.dia.inj (Tree.Ref.unique h h')]
  | .step _ (.dia (.bnd _)), _, _, h, _ => h.elim
  | .root _, _, _, h, _ => h.elim
  | .step _ .fst, _, _, h, _ => h.elim
  | .step _ .snd, _, _, h, _ => h.elim
  | .step _ (.app _), _, _, h, _ => h.elim
  | .step _ (.at _), _, _, h, _ => h.elim

/-- A binder's tree has the old entries and the slot. -/
theorem Tree.entry_bind_cases {L : Tree} {p : Pos} {d : ℕ} {T U : Ty} {r : Root}
    (hr : (L.modify (Layer.bindF d T) p).entry r = some U) :
    (r = ⟨p, .bnd d⟩ ∧ U = T) ∨ L.entry r = some U := by
  rcases Tree.entry_modify hr with hr' | ⟨ℓ, hℓ, ep, hU⟩
  · exact Or.inr hr'
  · rcases Layer.entryOf_bindF' hU with hU' | hn
    · exact Or.inr (by rw [Tree.entry_eq, ep, hℓ]; exact hU')
    · obtain ⟨q, n⟩ := r
      simp only at ep hn
      subst ep hn
      exact Or.inl ⟨rfl, Option.some.inj (hr.symm.trans (Tree.entry_bind_self ⟨ℓ, hℓ⟩ d T))⟩

/-- ⭐**`ν`, read up its own new branch.** -/
def Proof.Raw.nu_up {Δ : Ctx} {H : List (Hyp σ)} {m : Pos} {hm : Δ.tree.Has m}
    {φ : WFF σ (Δ.nu m hm)} (hin : HypsIn H Δ) (p : Proof.Raw σ Δ H (.nu m hm φ)) :
    Proof.Raw σ (Δ.nu m hm) H φ :=
  have q := Proof.Raw.nu_elim (Δ.arrow_nu m hm) (Proof.Raw.weakTo (Δ.inc_nu m hm) hin p)
  have e : ∀ q, (Δ.nu m hm).tree.Has q →
      upd (fun p => p) ((Δ.nu m hm).newAt m) (Δ.newAt m)
        (upd (fun p => p) (Δ.newAt m) ((Δ.nu m hm).newAt m) q) = q := fun q hq => by
    by_cases hc : q = Δ.newAt m
    · subst hc
      rw [upd_self, upd_self]
    · rw [upd_ne hc]
      exact upd_ne ((Δ.nu m hm).toView.ne_newAt hq m)
  Proof.Raw.cast
      (eq_of_heq ((WFF.move_move _ _ (Ctx.Inc.refl _).moves rfl e (fun _ _ => rfl) φ).trans
    (WFF.move_fix _ rfl (fun _ _ => rfl) φ))) q

/-- ⭐**D: `ν_m` is never empty**: `¬ν_m ⊥`, by `D_open` and `ν` read up its own new branch. -/
def Proof.Raw.not_nu_bot (hD : ModalSys.D = true) {Δ : Ctx} {H : List (Hyp σ)} {m : Pos}
    (hm : Δ.tree.Has m) : Proof.Raw σ Δ H (WFF.nu m hm .bot).neg :=
  .imp_intro (.D_open hD hm (Proof.Raw.nu_up (fun x hx => by
    rw [List.mem_singleton.mp hx]; exact Ctx.In.refl Δ) (Proof.Raw.hyp (H := [⟨Δ, .nu m hm .bot⟩])
      List.mem_cons_self) |>.addHyps (List.cons_subset_cons _ (List.nil_subset _))))

/-! ## Related substitutions through the formers -/

/-- The same relation, with one more fact in front. -/
def EntRel.cons {E : List (Hyp σ)} {p : Pos} {U : Ty} {e₁ e₂ : SubE σ} (x : Hyp σ) :
    EntRel E p U e₁ e₂ → EntRel (x :: E) p U e₁ e₂
  | .same he => .same he
  | .fact i X hf h₁ h₂ hU hi =>
      .fact (i + 1) X hf h₁ h₂ hU (by rw [List.getElem?_cons_succ]; exact hi)

namespace SubstRel

variable {E : List (Hyp σ)} {θ₁ θ₂ : Subst σ} {L : Tree}

/-- Into `ν`: a new branch declares and opens nothing. -/
def nu {Γ : Ctx} (R : SubstRel E θ₁ θ₂ Γ.tree) (m : Pos) (hm : Γ.tree.Has m) :
    SubstRel E θ₁ θ₂ (Γ.nu m hm).tree where
  decl r U hr := R.decl r U (Tree.entry_add hr)
  opened y X ho hw := R.opened y X (Tree.opened_add ho) (by
    obtain ⟨X', hX'⟩ := Γ.good.wit (Tree.opened_add ho)
    rwa [Tree.Wit.unique hw ((Γ.inc_nu m hm).tree.wit hX')] )

/-- Under a binder: the new slot sent to related entries. -/
def bind {Γ : Ctx} (R : SubstRel E θ₁ θ₂ Γ.tree) (T : Ty) (hT : Γ.toView.WfTy T)
    {e₁ e₂ : SubE σ} (he : EntRel E Γ.focus T e₁ e₂) :
    SubstRel E (θ₁.set ⟨Γ.focus, .bnd Γ.sd⟩ e₁) (θ₂.set ⟨Γ.focus, .bnd Γ.sd⟩ e₂)
      (Γ.bind T hT).tree where
  decl r U hr :=
    if hrs : r = ⟨Γ.focus, .bnd Γ.sd⟩ then by
      subst hrs
      obtain rfl : U = T := Option.some.inj (hr.symm.trans (Tree.entry_bind_self Γ.here Γ.sd T))
      rw [Subst.set_self, Subst.set_self]
      exact he
    else by
      rw [Subst.set_ne hrs, Subst.set_ne hrs]
      exact R.decl r U ((Tree.entry_bind_cases hr).resolve_left fun h => hrs h.1)
  opened y X ho hw := by
    have ho' : Γ.tree.Opened y := Tree.opened_modify (f := Layer.bindF Γ.sd T) (fun _ => rfl) ho
    have hw' : Γ.tree.Wit y X := by
      obtain ⟨X', hX'⟩ := Γ.good.wit ho'
      rwa [Tree.Wit.unique hw ((Γ.le_bind T hT).wit hX')]
    have hrs : y.rt ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := fun e =>
      Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ.tree) Γ.focus
        (e ▸ (Γ.good.wit' hw').1.rt)
    rw [Subst.at_set hrs, Subst.at_set hrs]
    exact R.opened y X ho' hw'

/-- With one more fact in front. -/
def cons (R : SubstRel E θ₁ θ₂ L) (x : Hyp σ) : SubstRel (x :: E) θ₁ θ₂ L where
  decl r U hr := (R.decl r U hr).cons x
  opened y X ho hw := (R.opened y X ho hw).cons x

/-- Into `◇⁰`: the newly opened content's images related. -/
def openW {Γ : Ctx} (R : SubstRel E θ₁ θ₂ Γ.tree) {y : Addr} {X : Ty} (hyX : Γ.tree.Wit y X)
    (hy : ∃ X, Γ.tree.Wit y X) (he : EntRel E y.pos.toPos X (θ₁.at y) (θ₂.at y)) :
    SubstRel E θ₁ θ₂ (Γ.openW y hy).tree where
  decl r U hr := R.decl r U (by rw [← Tree.entry_openW Γ.tree y]; exact hr)
  opened y' X' ho hw :=
    if h : y' = y then by
      subst h
      obtain rfl : X' = X := Tree.Wit.unique hw ((Tree.le_openW Γ.tree y').wit hyX)
      exact he
    else by
      have ho' := (Tree.opened_openW ho).resolve_right h
      have hw' : Γ.tree.Wit y' X' := by
        obtain ⟨X'', hX''⟩ := Γ.good.wit ho'
        rwa [Tree.Wit.unique hw ((Tree.le_openW Γ.tree y).wit hX'')]
      exact R.opened y' X' ho' hw'

end SubstRel

/-- ⭐**An η-expanded address and the address itself are the same term**, wherever they fit. -/
theorem SubE.toTermT_eta_ent {V : View} {T : Ty} (w : Addr) (hw : V.Ty w T)
    (hT : V.tree.WfTy V.focus T) {W : View}
    (h₁ : (Term.eta (σ := σ) T w hw hT).ent.Fits W.tree W.focus T)
    (h₂ : (SubE.ren w : SubE σ).Fits W.tree W.focus T) (hU : W.tree.WfTy W.focus T) :
    (Term.eta (σ := σ) T w hw hT).ent.toTermT h₁ hU = (SubE.ren w).toTermT h₂ hU := by
  have M : V.Moves (SubE.posOf fun q => .free q) W (fun r => r.name) := ⟨h₁.focus, h₁.moves⟩
  exact eq_of_heq ((Term.cast_heq _ _).trans ((Term.move_eta T M w hw hT (M.ty hw)
    (M.wfTy hT)).trans (Term.eta_heq (Ty.move_id T) (Addr.move_id w) _ _ _ _)))

/-! ## `◇`'s contents, read through entries -/

/-- A term moved from a view equal to its own. -/
theorem Term.move_src_heq {ρ : Pos → Pos} {ν : Root → Name} {V V' W : View} (e : V = V')
    (h : V.Moves ρ W ν) (h' : V'.Moves ρ W ν) {T T' : Ty} (eT : T = T') {t : Term σ V T}
    {t' : Term σ V' T'} (ht : HEq t t') : HEq (Term.move h t) (Term.move h' t') := by
  subst e eT
  cases ht
  rfl

/-- An η-expansion of `◇A` is built on its address. -/
theorem Term.eta_diaHeld {V : View} {A : Ty} (w : Addr) (h : V.Ty w (.dia A))
    (hT : V.tree.WfTy V.focus (.dia A)) : (Term.eta (σ := σ) (.dia A) w h hT).diaHeld = w := by
  rw [Term.eta]
  exact Term.diaHeld_heq (Ty.abst_inst (V.not_has_bd V.focus) 0 A (V.good.ref h.2).2).symm
    (Term.dia_cast_heq _ _)

/-- An η-expansion of `◇A`, its content: the η-expansion of the content. -/
theorem Term.eta_diaBodyTm {V : View} {A : Ty} (w : Addr) (h : V.Ty w (.dia A))
    (hT : V.tree.WfTy V.focus (.dia A)) :
    HEq (Term.eta (σ := σ) (.dia A) w h hT).diaBodyTm
      (Term.eta (σ := σ) (A.inst 0 V.c) (V := V.diaBody w ⟨A, h⟩) (V.contC w) (View.ty_contC h)
        ((hT.dia_inv V.bd (V.good.freshB (Nat.le_refl _)) true).mono
          (Tree.le_openW V.child.tree (V.contC w)))) := by
  rw [Term.eta]
  refine (Term.diaBodyTm_heq (Ty.abst_inst (V.not_has_bd V.focus) 0 A (V.good.ref h.2).2).symm
    (Term.dia_cast_heq _ _)).trans ?_
  simp only [Term.diaBodyTm]
  exact Term.cast_heq _ _

namespace SubE

/-- ⭐**An entry's term of `◇A` is built on what the entry holds.** -/
theorem toTermT_diaHeld (e : SubE σ) {W : View} {A : Ty} (h : e.Fits W.tree W.focus (.dia A))
    (hT : W.tree.WfTy W.focus (.dia A)) : (e.toTermT h hT).diaHeld = e.held := by
  have key : ∀ {V₀ : View} {U : Ty} (t : Term σ V₀ U) {f : Pos → WRef} {ν : Root → Name}
      (k : TmFits W.tree W.focus V₀ U f ν (.dia A)),
      (k.ty ▸ Term.move (⟨k.focus, k.moves⟩ : V₀.Moves (posOf f) W ν) t :
        Term σ W (.dia A)).diaHeld = heldTm V₀ f ν U t := by
    intro V₀ U t f ν k
    cases t
    case diatm x hx _ u =>
      obtain ⟨X, -, hxr⟩ := hx
      have hxm : x.mapW f ν = x.move (posOf f) ν := by
        rw [← Addr.mapW_free]
        exact Addr.mapW_congr (fun q hq => k.free q hq) (fun r hr => hr.has) (V₀.good.ref hxr).1
      exact (Term.diaHeld_heq (Ty.dia.inj k.ty).symm (Term.cast_heq _ _)).trans
        ((Term.diaHeld_move _ _).trans hxm.symm)
    all_goals exact absurd k.ty (fun e => by cases e)
  cases e with
  | ren w => exact Term.eta_diaHeld w h hT
  | tm V U t f ν => exact key t h
  | body z V U t f ν => exact key t h.1
  | hide => exact h.elim

/-- A possible-object term entry, its content moved one move away. -/
theorem tmTermT_dia {V₀ V W : View} {A₁ : Ty} (x : Addr) (hx : ∃ X, V₀.Ty x (.dia X))
    (hA : V₀.child.tree.WfTy V₀.c A₁) (t₁ : Term σ (V₀.diaBody x hx) A₁) {f : Pos → WRef}
    {ν : Root → Name} {A : Ty} {u : Pos}
    (h : TmFits V.tree V.focus V₀ (.dia (A₁.abst 0 V₀.c)) f ν (.dia A))
    (M : (V.diaBody (h.ty ▸ Term.move (⟨h.focus, h.moves⟩ : V₀.Moves (posOf f) V ν)
        (Term.diatm x hx hA t₁) : Term σ V (.dia A)).diaHeld (Term.diaHeld_ty _)).Moves
      (upd (fun q => q) V.c u) W (fun r => r.name))
    (h' : TmFits W.tree W.focus (V₀.diaBody x hx) A₁ (updW f V₀.c (.free u)) ν (A.inst 0 u)) :
    HEq (Term.move M (h.ty ▸ Term.move (⟨h.focus, h.moves⟩ : V₀.Moves (posOf f) V ν)
        (Term.diatm x hx hA t₁) : Term σ V (.dia A)).diaBodyTm)
      (h'.ty ▸ Term.move (⟨h'.focus, h'.moves⟩ :
        (V₀.diaBody x hx).Moves (posOf (updW f V₀.c (.free u))) W ν) t₁ :
          Term σ W (A.inst 0 u)) := by
  have M₀ : V₀.Moves (posOf f) V ν := ⟨h.focus, h.moves⟩
  have eA := (Ty.dia.inj h.ty).symm
  have hc : ¬ V.tree.Has V.c := V.not_has_bd V.focus
  have hs := Tree.openW_le V₀.child.tree (V₀.contC x) (Term.suppTy t₁)
  have eT : A.inst 0 V.c = A₁.move (upd (posOf f) V₀.c V.c) ν := by
    rw [eA, ← M₀.close hs, Ty.inst_abst]
  have hm : (V₀.diaBody x hx).Moves (upd (posOf f) V₀.c V.c)
      (V.diaBody (Term.move M₀ (Term.diatm x hx hA t₁)).diaHeld (Term.diaHeld_ty _)) ν :=
    (M₀.child.at' V₀.c V₀.child_has_c (upd_self _ _ _) V.child_has_c).openW' _ _ (by
      rw [Term.diaHeld_move]
      exact hx.elim fun _ hX => M₀.contC_move hX) _
  have eV := View.diaBody_congr (V := V) (Term.diaHeld_heq eA (Term.cast_heq h.ty
    (Term.move M₀ (Term.diatm x hx hA t₁)))) (Term.diaHeld_ty _) (Term.diaHeld_ty _)
  have M' : (V.diaBody (Term.move M₀ (Term.diatm x hx hA t₁)).diaHeld (Term.diaHeld_ty _)).Moves
      (upd (fun q => q) V.c u) W (fun r => r.name) := eV ▸ M
  refine (Term.move_src_heq eV M M' eT ((Term.diaBodyTm_heq eA (Term.cast_heq _ _)).trans
    ((Term.diaBodyTm_move M₀ (Term.diatm x hx hA t₁) hm).trans
      (Term.move_heq hm (Ty.inst_abst 0 V₀.c _) (t := (Term.diatm x hx hA t₁).diaBodyTm)
        (t' := t₁) (Term.cast_heq _ _))))).trans ?_
  refine (Term.move_move hm M' (⟨h'.focus, h'.moves⟩ :
    (V₀.diaBody x hx).Moves (posOf (updW f V₀.c (.free u))) W ν) rfl (fun p hp => ?_)
    (fun _ _ => rfl) t₁).trans (Term.cast_heq _ _).symm
  rw [posOf_updW]
  exact upd_comp (ρ' := fun q => q) (fun _ hq => h.moves.has hq) hc (fun _ _ => rfl) true p
    (Tree.has_openW (L := V₀.child.tree) (y := V₀.contC x) hp)

/-- ⭐**A possible object's content one move away**: the entry's content term, its branch sent to
    `u`, is the content's entry's term. -/
theorem toTermT_dia (e : SubE σ) {V W : View} {A : Ty} {u : Pos}
    (h : e.Fits V.tree V.focus (.dia A)) (hT : V.tree.WfTy V.focus (.dia A))
    (M : (V.diaBody (e.toTermT h hT).diaHeld (e.toTermT h hT).diaHeld_ty).Moves
      (upd (fun q => q) V.c u) W (fun r => r.name))
    (h' : (e.proj (.dia (.free u))).Fits W.tree W.focus (A.inst 0 u))
    (hT' : W.tree.WfTy W.focus (A.inst 0 u)) :
    HEq (Term.move M (e.toTermT h hT).diaBodyTm) ((e.proj (.dia (.free u))).toTermT h' hT') := by
  cases e with
  | ren w =>
      have hs := V.good.ref h.2
      have hfix : ∀ q, V.tree.Has q → upd (fun q => q) V.c u q = q := fun q hq =>
        upd_ne (V.ne_newAt hq V.focus)
      have eT : (A.inst 0 V.c).move (upd (fun q => q) V.c u) (fun r => r.name) = A.inst 0 u := by
        rw [Ty.inst_move, upd_self, Ty.move_fix hfix (show A.Supp _ _ 1 from hs.2)]
      have ew : (V.contC w).move (upd (fun q => q) V.c u) (fun r => r.name) =
          .step w (.dia (.free u)) := by
        simp only [Addr.move, Step.move, WRef.move, upd_self]
        rw [Addr.move_fix hfix hs.1]
      have eV := View.diaBody_congr (V := V) (Term.eta_diaHeld (σ := σ) w h hT)
        (Term.diaHeld_ty _) ⟨A, h⟩
      have M' : (V.diaBody w ⟨A, h⟩).Moves (upd (fun q => q) V.c u) W (fun r => r.name) :=
        eV ▸ M
      have hA := (hT.dia_inv V.bd (V.good.freshB (Nat.le_refl _)) true).mono
        (Tree.le_openW V.child.tree (V.contC w))
      exact (Term.move_src_heq eV M M' rfl (Term.eta_diaBodyTm w h hT)).trans
        ((Term.move_eta _ M' _ _ hA (M'.ty (View.ty_contC h)) (M'.wfTy hA)).trans
          (Term.eta_heq eT ew _ _ _ _))
  | tm V₀ U t f ν =>
      cases t
      case diatm x hx hA t₁ => exact tmTermT_dia x hx hA t₁ h M h'.1
      all_goals exact absurd h.ty (fun e => by cases e)
  | body z V₀ U t f ν =>
      cases t
      case diatm x hx hA t₁ => exact tmTermT_dia x hx hA t₁ h.1 M h'.1
      all_goals exact absurd h.1.ty (fun e => by cases e)
  | hide => exact h.elim

end SubE

/-- Change the context along an equation, the formula along the matching `HEq`. -/
def Proof.Raw.ctxCast {Γ Γ' : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} {φ' : WFF σ Γ'} (e : Γ = Γ')
    (hφ : HEq φ φ') (p : Proof.Raw σ Γ H φ) : Proof.Raw σ Γ' H φ' := by
  subst e
  exact eq_of_heq hφ ▸ p

/-! ## `◇`'s fact along a move -/

/-- ⭐**The shape of `◇`'s fact at a successor**: either content present only if both are, and
    then `≡`. -/
abbrev WFF.diaShape (Ω : Ctx) (z₁ z₂ : Addr) (hz₁ : ∃ X, Ω.tree.Wit z₁ X)
    (hz₂ : ∃ X, Ω.tree.Wit z₂ X) (hz₂' : ∃ X, (Ω.openW z₁ hz₁).tree.Wit z₂ X) (A : Ty)
    (d₁ d₂ : Term σ ((Ω.openW z₁ hz₁).openW z₂ hz₂').toView A) : WFF σ Ω :=
  .imp (.or (.opn z₁ hz₁ .top) (.opn z₂ hz₂ .top)) (.opn z₁ hz₁ (.opn z₂ hz₂' (WFF.eqH A d₁ d₂)))

theorem WFF.eqH_dia {Γ : Ctx} {A : Ty} (t s : Term σ Γ.toView (.dia A)) :
    WFF.eqH (.dia A) t s = WFF.box (WFF.diaShape (WFF.boxCtx Γ) (Γ.cont t.diaHeld)
      (Γ.cont s.diaHeld) (Γ.wit_cont t.diaHeld_ty) (Γ.wit_cont s.diaHeld_ty)
      (Γ.wit_cont₂ t.diaHeld_ty s.diaHeld_ty) (A.inst 0 Γ.toView.c)
      (Term.wkTo (V := Γ.toView.diaBody _ t.diaHeld_ty)
        (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty).toView) rfl
        (Γ.le_diaXX₁ t.diaHeld_ty s.diaHeld_ty) t.diaBodyTm)
      (Term.wkTo (V := Γ.toView.diaBody _ s.diaHeld_ty)
        (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty).toView) rfl
        (Γ.le_diaXX₂ t.diaHeld_ty s.diaHeld_ty) s.diaBodyTm)) := by
  rw [WFF.eqH]

theorem WFF.diaShape_move {Ω Ω' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (M : Ω.Moves ρ Ω' ν)
    {z₁ z₂ : Addr} {hz₁ : ∃ X, Ω.tree.Wit z₁ X} {hz₂ : ∃ X, Ω.tree.Wit z₂ X}
    {hz₂' : ∃ X, (Ω.openW z₁ hz₁).tree.Wit z₂ X} {A : Ty}
    {d₁ d₂ : Term σ ((Ω.openW z₁ hz₁).openW z₂ hz₂').toView A} :
    (WFF.diaShape Ω z₁ z₂ hz₁ hz₂ hz₂' A d₁ d₂).move M =
      WFF.diaShape Ω' (z₁.move ρ ν) (z₂.move ρ ν) (hz₁.elim fun _ hX => ⟨_, M.view.tree.wit hX⟩)
        (hz₂.elim fun _ hX => ⟨_, M.view.tree.wit hX⟩)
        (hz₂'.elim fun _ hX => ⟨_, (M.openW z₁ hz₁ _).view.tree.wit hX⟩) (A.move ρ ν)
        (Term.move ((M.openW z₁ hz₁ _).openW z₂ hz₂' _).view d₁)
        (Term.move ((M.openW z₁ hz₁ _).openW z₂ hz₂' _).view d₂) := by
  simp only [WFF.diaShape, WFF.move, WFF.eqH_move]

theorem WFF.diaShape_heq {Ω Ω' : Ctx} (e : Ω = Ω') {z₁ z₂ z₁' z₂' : Addr} (e₁ : z₁ = z₁')
    (e₂ : z₂ = z₂') {hz₁ : ∃ X, Ω.tree.Wit z₁ X} {hz₂ : ∃ X, Ω.tree.Wit z₂ X}
    {hz₂' : ∃ X, (Ω.openW z₁ hz₁).tree.Wit z₂ X} {hy₁ : ∃ X, Ω'.tree.Wit z₁' X}
    {hy₂ : ∃ X, Ω'.tree.Wit z₂' X} {hy₂' : ∃ X, (Ω'.openW z₁' hy₁).tree.Wit z₂' X}
    {A A' : Ty} (eA : A = A') {d₁ d₂ : Term σ ((Ω.openW z₁ hz₁).openW z₂ hz₂').toView A}
    {d₁' d₂' : Term σ ((Ω'.openW z₁' hy₁).openW z₂' hy₂').toView A'}
    (h₁ : HEq d₁ d₁') (h₂ : HEq d₂ d₂') :
    HEq (WFF.diaShape Ω z₁ z₂ hz₁ hz₂ hz₂' A d₁ d₂)
      (WFF.diaShape Ω' z₁' z₂' hy₁ hy₂ hy₂' A' d₁' d₂') := by
  subst e e₁ e₂ eA
  cases h₁
  cases h₂
  rfl

namespace EqFact

variable {H : List (Hyp σ)} {Δ : Ctx} {p : Pos} {e₁ e₂ : SubE σ}

/-- ⭐**`◇`'s fact, read one move away**: `ν`-elimination, the new branch sent to `u`; either
    content is present only if both are, and then `≡`. -/
def dia {A : Ty} {u : Pos} (F : EqFact H Δ p (.dia A) e₁ e₂)
    (k₁ : e₁.Fits Δ.tree p (.dia A)) (k₂ : e₂.Fits Δ.tree p (.dia A))
    (kU : Δ.tree.WfTy p (.dia A)) (ha : Δ.tree.Arrow p u)
    (hz₁ : ∃ Z, Δ.tree.Wit (e₁.proj (.dia (.free u))).wIdx Z)
    (hz₂ : ∃ Z, Δ.tree.Wit (e₂.proj (.dia (.free u))).wIdx Z)
    (hz₂' : ∃ Z, (Δ.tree.openW (e₁.proj (.dia (.free u))).wIdx).Wit
      (e₂.proj (.dia (.free u))).wIdx Z)
    (c₁ : (e₁.proj (.dia (.free u))).Fits ((Δ.tree.openW (e₁.proj (.dia (.free u))).wIdx).openW
      (e₂.proj (.dia (.free u))).wIdx) u (A.inst 0 u))
    (c₂ : (e₂.proj (.dia (.free u))).Fits ((Δ.tree.openW (e₁.proj (.dia (.free u))).wIdx).openW
      (e₂.proj (.dia (.free u))).wIdx) u (A.inst 0 u))
    (hX : ((Δ.tree.openW (e₁.proj (.dia (.free u))).wIdx).openW
      (e₂.proj (.dia (.free u))).wIdx).WfTy u (A.inst 0 u)) :
    Proof.Raw σ (Δ.atP u ha.has.2) H (WFF.diaShape (Δ.atP u ha.has.2) _ _ hz₁ hz₂ hz₂' (A.inst 0 u)
      ((e₁.proj (.dia (.free u))).toTermT
        (W := (((Δ.atP u ha.has.2).openW _ hz₁).openW _ hz₂').toView) c₁ hX)
      ((e₂.proj (.dia (.free u))).toTermT
        (W := (((Δ.atP u ha.has.2).openW _ hz₁).openW _ hz₂').toView) c₂ hX)) :=
  have hp : Δ.tree.Has p := ha.has.1
  have hu : Δ.tree.Has u := ha.has.2
  have hfix : ∀ q, Δ.tree.Has q → upd (fun q => q) (Δ.atP p hp).toView.c u q = q :=
    fun q hq => upd_ne ((Δ.atP p hp).toView.ne_newAt hq p)
  have ez : ∀ (e : SubE σ) (k : e.Fits Δ.tree p (.dia A)),
      ((Δ.atP p hp).toView.contC (e.toTermT (W := (Δ.atP p hp).toView) k kU).diaHeld).move
        (upd (fun q => q) (Δ.atP p hp).toView.c u) (fun r => r.name) =
      (e.proj (.dia (.free u))).wIdx := fun e k => by
    rw [SubE.toTermT_diaHeld, (SubE.Fits.held k).2.2]
    obtain ⟨X, hX⟩ := (SubE.Fits.held k).2.1
    simp only [Addr.move, Step.move, WRef.move, upd_self]
    rw [Addr.move_fix hfix (Δ.good.ref hX).1]
  have hle : Δ.tree.Le ((Δ.tree.openW (e₁.proj (.dia (.free u))).wIdx).openW
      (e₂.proj (.dia (.free u))).wIdx) :=
    (Tree.le_openW _ _).trans (Tree.le_openW _ _)
  have Ms : ∀ (e : SubE σ) (k : e.Fits Δ.tree p (.dia A))
      (c : (e.proj (.dia (.free u))).Fits ((Δ.tree.openW (e₁.proj (.dia (.free u))).wIdx).openW
        (e₂.proj (.dia (.free u))).wIdx) u (A.inst 0 u)),
      ((Δ.atP p hp).toView.diaBody (e.toTermT (W := (Δ.atP p hp).toView) k kU).diaHeld
          (Term.diaHeld_ty _)).Moves (upd (fun q => q) (Δ.atP p hp).toView.c u)
        (((Δ.atP u hu).openW _ hz₁).openW _ hz₂').toView (fun r => r.name) := fun e k c =>
    ⟨(upd_self _ _ _).symm, (((Δ.atP p hp).toView.graftMoves ha).tree.trans_le hle).openW_into
      ((Δ.atP p hp).toView.contC (e.toTermT (W := (Δ.atP p hp).toView) k kU).diaHeld)
      (by rw [ez e k]; exact SubE.Fits.opened_wIdx c)⟩
  have P0 := Proof.Raw.cast (WFF.eqH_dia _ _) (F hp k₁ k₂ kU)
  have P1 := Proof.Raw.nu_elim (Γ := Δ.atP p hp) ha P0
  have P2 := Proof.Raw.goto_elim P1
  have hu' : Δ.tree.Has (upd (fun q => q) ((Δ.atP p hp).newAt p) u ((Δ.atP p hp).newAt p)) := by
    rw [upd_self]
    exact hu
  have eC := Ctx.atP_congr (upd_self (fun q => q) ((Δ.atP p hp).newAt p) u) hu' hu
  have eA : (A.inst 0 (Δ.atP p hp).toView.c).move (upd (fun q => q) (Δ.atP p hp).toView.c u)
      (fun r => r.name) = A.inst 0 u := by
    rw [Ty.inst_move, upd_self, Ty.move_fix hfix (show A.Supp _ _ 1 from kU.supp Δ.good hp)]
  have eW := congrArg Ctx.toView (Ctx.openW_congr' (Ctx.openW_congr' eC (ez e₁ k₁) _ hz₁)
    (ez e₂ k₂) _ hz₂')
  have side : ∀ (e : SubE σ) (k : e.Fits Δ.tree p (.dia A))
      (c : (e.proj (.dia (.free u))).Fits ((Δ.tree.openW (e₁.proj (.dia (.free u))).wIdx).openW
        (e₂.proj (.dia (.free u))).wIdx) u (A.inst 0 u)) {W₀ W₁ : View}
      (hf₀ : W₀.focus = ((Δ.atP p hp).toView.diaBody _
        (e.toTermT (W := (Δ.atP p hp).toView) k kU).diaHeld_ty).focus)
      (hle₀ : ((Δ.atP p hp).toView.diaBody _
        (e.toTermT (W := (Δ.atP p hp).toView) k kU).diaHeld_ty).tree.Le W₀.tree)
      (Mo : W₀.Moves (upd (fun q => q) ((Δ.atP p hp).newAt p) u) W₁ (fun r => r.name))
      (_ : W₁ = (((Δ.atP u hu).openW _ hz₁).openW _ hz₂').toView),
      HEq (Term.move Mo (Term.wkTo hf₀ hle₀ (e.toTermT (W := (Δ.atP p hp).toView) k kU).diaBodyTm))
        ((e.proj (.dia (.free u))).toTermT
          (W := (((Δ.atP u hu).openW _ hz₁).openW _ hz₂').toView) c hX) :=
    fun e k c _ _ _ _ Mo eW =>
      (Term.move_heq _ (Ty.move_id _).symm (Term.wkTo_heq _ _ _)).trans
        ((Term.move_move _ Mo (Ms e k c) eW (fun _ _ => rfl) (fun _ _ => rfl) _).trans
          (SubE.toTermT_dia e k kU (Ms e k c) c hX))
  Proof.Raw.ctxCast eC (by
    exact (heq_of_eq (WFF.diaShape_move _)).trans (WFF.diaShape_heq eC (ez e₁ k₁) (ez e₂ k₂) eA
      (side e₁ k₁ c₁ _ _ _ eW) (side e₂ k₂ c₂ _ _ _ eW))) P2

end EqFact

theorem Tree.ArrowW.toPos {L : Tree} {v : WRef} {u : Pos} (h : L.ArrowW v (.free u)) :
    L.Arrow v.toPos u := by
  cases v with
  | free q => exact h
  | bnd _ => exact h.elim

/-- ⭐**A substituted `◇⁰`, weakened**, from its body where the image is opened. -/
def Proof.Raw.opn_subst_wk {Γ Δ Δ' : Ctx} {H : List (Hyp σ)} {θ : Subst σ} {y : Addr}
    {hy : ∃ X, Γ.tree.Wit y X} (h : θ.OnC Γ Δ) (inc : Δ.Inc Δ') (ψ : WFF σ (Γ.openW y hy))
    (hin : HypsIn H Δ') (ho : Δ'.tree.Opened (θ.wit y)) (k : θ.OnC (Γ.openW y hy) Δ')
    (p : Proof.Raw σ Δ' H (WFF.subst k ψ)) : Proof.Raw σ Δ' H
        ((WFF.subst h (.opn y hy ψ)).wk inc) := by
  have ey : (θ.wit y).move (fun p => p) (fun r => r.name) = θ.wit y := Addr.move_id _
  refine .opn_intro (by rw [ey]; exact ho) ?_
  have inc' := Δ'.inc_openW ((θ.wit y).move (fun p => p) (fun r => r.name))
    ((h.view.wit hy).elim fun _ hX => ⟨_, inc.moves.view.tree.wit hX⟩)
  have k' : θ.OnC (Γ.openW y hy) (Δ'.openW _ _) := k.mono inc'.tree rfl rfl
  exact Proof.Raw.cast
      (eq_of_heq ((WFF.move_subst_id inc'.moves k k' rfl rfl (fun _ _ => rfl) ψ).trans
    (WFF.move_subst_id _ _ k' rfl rfl (fun _ _ => rfl) ψ).symm)) (Proof.Raw.weakTo inc' hin p)

/-! ## The induction's statement -/

/-- ⭐**Leibniz at a formula**: related substitutions send it to formulas that imply each other,
    both ways, at every target, given the proofs of their facts. -/
def LeibAt {Γ : Ctx} (φ : WFF σ Γ) : Type :=
  ∀ (θ₁ θ₂ : Subst σ) (Δ : Ctx) (h₁ : θ₁.OnC Γ Δ) (h₂ : θ₂.OnC Γ Δ) (E H : List (Hyp σ)),
    HypsIn E Δ → HypsIn H Δ → SubstRel E θ₁ θ₂ Γ.tree → Supply E Δ H →
    Proof.Raw σ Δ H (.imp (WFF.subst h₁ φ) (WFF.subst h₂ φ)) ×
    Proof.Raw σ Δ H (.imp (WFF.subst h₂ φ) (WFF.subst h₁ φ))

namespace LeibAt

variable {Γ : Ctx}

/-- The first hypothesis. -/
abbrev hyp0 {Δ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Δ} : Proof.Raw σ Δ (⟨Δ, φ⟩ :: H) φ :=
  Proof.Raw.hyp List.mem_cons_self

/-- The second hypothesis. -/
abbrev hyp1 {Δ : Ctx} {H : List (Hyp σ)} {x : Hyp σ} {φ : WFF σ Δ} :
    Proof.Raw σ Δ (x :: ⟨Δ, φ⟩ :: H) φ :=
  Proof.Raw.hyp (List.mem_cons_of_mem _ List.mem_cons_self)

def atom (ρ : Rel σ Γ.toView 0) : LeibAt (.atom ρ) := fun _ _ _ h₁ h₂ _ _ hE _ R S =>
  have heq := Proof.Raw.termEq h₁.view h₂.view R S hE
  (.imp_intro (Proof.Raw.relCong h₁.view h₂.view heq ρ .nil),
    .imp_intro (Proof.Raw.relCong h₂.view h₁.view (fun u => Proof.Raw.eq_symm (heq u)) ρ .nil))

def eq (s t : Term σ Γ.toView .base) : LeibAt (.eq s t) := fun _ _ _ h₁ h₂ _ _ hE _ R S =>
  have heq := Proof.Raw.termEq h₁.view h₂.view R S hE
  (.imp_intro (Proof.Raw.eq_trans (Proof.Raw.eq_symm (Proof.Raw.lift (heq s)))
      (Proof.Raw.eq_trans hyp0 (Proof.Raw.lift (heq t)))),
    .imp_intro (Proof.Raw.eq_trans (Proof.Raw.lift (heq s))
      (Proof.Raw.eq_trans hyp0 (Proof.Raw.eq_symm (Proof.Raw.lift (heq t))))))

def top : LeibAt (.top : WFF σ Γ) := fun _ _ _ _ _ _ _ _ _ _ _ =>
  (.imp_intro .top_intro, .imp_intro .top_intro)

def bot : LeibAt (.bot : WFF σ Γ) := fun _ _ _ _ _ _ _ _ _ _ _ =>
  (.imp_intro hyp0, .imp_intro hyp0)

def and {φ ψ : WFF σ Γ} (ih₁ : LeibAt φ) (ih₂ : LeibAt ψ) : LeibAt (.and φ ψ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have p := ih₁ θ₁ θ₂ Δ h₁ h₂ E H hE hin R S
    have q := ih₂ θ₁ θ₂ Δ h₁ h₂ E H hE hin R S
    (.imp_intro (.and_intro (.imp_elim (Proof.Raw.lift p.1) (.and_elim1 hyp0))
        (.imp_elim (Proof.Raw.lift q.1) (.and_elim2 hyp0))),
      .imp_intro (.and_intro (.imp_elim (Proof.Raw.lift p.2) (.and_elim1 hyp0))
        (.imp_elim (Proof.Raw.lift q.2) (.and_elim2 hyp0))))

def or {φ ψ : WFF σ Γ} (ih₁ : LeibAt φ) (ih₂ : LeibAt ψ) : LeibAt (.or φ ψ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have p := ih₁ θ₁ θ₂ Δ h₁ h₂ E H hE hin R S
    have q := ih₂ θ₁ θ₂ Δ h₁ h₂ E H hE hin R S
    (.imp_intro (.or_elim hyp0 (.or_intro1 _ (.imp_elim (Proof.Raw.lift (Proof.Raw.lift p.1)) hyp0))
        (.or_intro2 _ (.imp_elim (Proof.Raw.lift (Proof.Raw.lift q.1)) hyp0))),
      .imp_intro (.or_elim hyp0
          (.or_intro1 _ (.imp_elim (Proof.Raw.lift (Proof.Raw.lift p.2)) hyp0))
        (.or_intro2 _ (.imp_elim (Proof.Raw.lift (Proof.Raw.lift q.2)) hyp0))))

def imp {φ ψ : WFF σ Γ} (ih₁ : LeibAt φ) (ih₂ : LeibAt ψ) : LeibAt (.imp φ ψ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have p := ih₁ θ₁ θ₂ Δ h₁ h₂ E H hE hin R S
    have q := ih₂ θ₁ θ₂ Δ h₁ h₂ E H hE hin R S
    (.imp_intro (.imp_intro (.imp_elim (Proof.Raw.lift (Proof.Raw.lift q.1))
        (.imp_elim hyp1 (.imp_elim (Proof.Raw.lift (Proof.Raw.lift p.2)) hyp0)))),
      .imp_intro (.imp_intro (.imp_elim (Proof.Raw.lift (Proof.Raw.lift q.2))
        (.imp_elim hyp1 (.imp_elim (Proof.Raw.lift (Proof.Raw.lift p.1)) hyp0)))))

/-- ⭐`ν`: in the larger tree, and `ν`'s body read up its own branch. -/
def nu {m : Pos} {hm : Γ.tree.Has m} {ψ : WFF σ (Γ.nu m hm)} (ih : LeibAt ψ) :
    LeibAt (.nu m hm ψ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have hm' : Δ.tree.Has m := h₁.view.ok.sk.has m hm
    have hp : Δ.In (Δ.nu m hm') := (Δ.inc_nu m hm').in
    have p := ih θ₁ θ₂ (Δ.nu m hm') (h₁.nu m hm hm') (h₂.nu m hm hm') E H (hE.mono hp)
      (hin.mono hp) (R.nu m hm) (S.mono hp hE hin)
    have back : ∀ {a b : WFF σ (Δ.nu m hm')}, Proof.Raw σ (Δ.nu m hm') H (.imp a b) →
        Proof.Raw σ Δ H (.imp (.nu m hm' a) (.nu m hm' b)) := fun q =>
      .imp_intro (.nu_intro (.imp_elim (Proof.Raw.lift q)
        (Proof.Raw.nu_up (hin.cons (Ctx.In.refl Δ)) hyp0)))
    (back p.1, back p.2)

/-- `goto`: the same tree, refocused. -/
def goto {t : Pos} {ha : Γ.tree.Arrow Γ.focus t} {ψ : WFF σ (Γ.goto t ha)} (ih : LeibAt ψ) :
    LeibAt (.goto t ha ψ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have ha' : Δ.tree.Arrow Δ.focus t := h₁.view.arrow ha
    have p := ih θ₁ θ₂ (Δ.goto t ha') (h₁.goto t ha ha') (h₂.goto t ha ha') E H
      (fun x hx => ⟨(hE x hx).tree, (hE x hx).sd⟩) (fun x hx => ⟨(hin x hx).tree, (hin x hx).sd⟩)
      R (fun i x hi hx => S i x hi ⟨hx.tree, hx.sd⟩)
    (.imp_intro (.goto_intro (.imp_elim (Proof.Raw.lift p.1) (.goto_elim hyp0))),
      .imp_intro (.goto_intro (.imp_elim (Proof.Raw.lift p.2) (.goto_elim hyp0))))

/-- ⭐`∀`: `∀`-elimination at the η-expanded fresh root, `∀`-introduction at the root. -/
def all {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (ih : LeibAt φ) :
    LeibAt (.all T hT φ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have hT' : Δ.toView.WfTy T := h₁.view.wfTy hT
    have inc := Δ.inc_addEntry T hT'
    have hp : Δ.In (Δ.addEntry T hT') := inc.in
    have m₁ : θ₁.OnC Γ (Δ.addEntry T hT') := h₁.mono inc.tree rfl rfl
    have m₂ : θ₂.OnC Γ (Δ.addEntry T hT') := h₂.mono inc.tree rfl rfl
    have hη := (Term.freshEta (σ := σ) Δ T hT').ent_fits (.refl _)
    have hr := Δ.ty_fresh T hT'
    have dir : ∀ (θ θ' : Subst σ) (g : θ.OnC Γ Δ) (g' : θ'.OnC Γ Δ)
        (m : θ.OnC Γ (Δ.addEntry T hT')) (m' : θ'.OnC Γ (Δ.addEntry T hT')),
        Proof.Raw σ (Δ.addEntry T hT') H (.imp (WFF.subst (m.set (T := T) (hT := hT) hη) φ)
          (WFF.subst (m'.set (T := T) (hT := hT) (e := .ren Δ.freshAddr) hr) φ)) →
        Proof.Raw σ Δ H (.imp (WFF.subst g (.all T hT φ)) (WFF.subst g' (.all T hT φ))) :=
      fun _ _ g g' m _ q =>
        .imp_intro (.all_intro (Proof.Raw.cast (WFF.subst_instE g' _ _ φ).symm
          (.imp_elim (Proof.Raw.lift q) (Proof.Raw.cast (WFF.subst_instE m _ _ φ)
            (.all_elim (Term.freshEta Δ T hT') (Proof.Raw.cast
              (eq_of_heq (WFF.move_subst_id inc.moves g m rfl rfl (fun _ _ => rfl) _))
              (.ax List.mem_cons_self inc)))))))
    (dir θ₁ θ₂ h₁ h₂ m₁ m₂ (ih _ _ _ _ _ E H (hE.mono hp) (hin.mono hp)
        (R.bind T hT (.same fun _ _ hU => SubE.toTermT_eta_ent _ _ _ _ _ hU)) (S.mono hp hE hin)).1,
      dir θ₂ θ₁ h₂ h₁ m₂ m₁ (ih _ _ _ _ _ E H (hE.mono hp) (hin.mono hp)
        (R.bind T hT (.same fun _ _ hU => (SubE.toTermT_eta_ent _ _ _ _ _ hU).symm))
        (S.mono hp hE hin)).2)

/-- ⭐`∃`: `∃`-elimination at the fresh root, `∃`-introduction at its η-expansion. -/
def ex {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (ih : LeibAt φ) :
    LeibAt (.ex T hT φ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have hT' : Δ.toView.WfTy T := h₁.view.wfTy hT
    have inc := Δ.inc_addEntry T hT'
    have hp : Δ.In (Δ.addEntry T hT') := inc.in
    have m₁ : θ₁.OnC Γ (Δ.addEntry T hT') := h₁.mono inc.tree rfl rfl
    have m₂ : θ₂.OnC Γ (Δ.addEntry T hT') := h₂.mono inc.tree rfl rfl
    have hη := (Term.freshEta (σ := σ) Δ T hT').ent_fits (.refl _)
    have hr := Δ.ty_fresh T hT'
    have dir : ∀ (θ θ' : Subst σ) (g : θ.OnC Γ Δ) (g' : θ'.OnC Γ Δ)
        (m : θ.OnC Γ (Δ.addEntry T hT')) (m' : θ'.OnC Γ (Δ.addEntry T hT')),
        Proof.Raw σ (Δ.addEntry T hT') H
          (.imp (WFF.subst (m.set (T := T) (hT := hT) (e := .ren Δ.freshAddr) hr) φ)
            (WFF.subst (m'.set (T := T) (hT := hT) hη) φ)) →
        Proof.Raw σ Δ H (.imp (WFF.subst g (.ex T hT φ)) (WFF.subst g' (.ex T hT φ))) :=
      fun _ _ g g' _ m' q =>
        .imp_intro (.ex_elim hyp0 (Proof.Raw.cast
          (eq_of_heq (WFF.move_subst_id inc.moves g' m' rfl rfl (fun _ _ => rfl) _)).symm
          (.ex_intro (Term.freshEta Δ T hT') (Proof.Raw.cast (WFF.subst_instE m' _ _ φ).symm
            (.imp_elim (Proof.Raw.lift (Proof.Raw.lift q))
              (Proof.Raw.cast (WFF.subst_instE g _ _ φ) (Proof.Raw.hyp List.mem_cons_self)))))))
    (dir θ₁ θ₂ h₁ h₂ m₁ m₂ (ih _ _ _ _ _ E H (hE.mono hp) (hin.mono hp)
        (R.bind T hT (.same fun _ _ hU => (SubE.toTermT_eta_ent _ _ _ _ _ hU).symm))
        (S.mono hp hE hin)).1,
      dir θ₂ θ₁ h₂ h₁ m₂ m₁ (ih _ _ _ _ _ E H (hE.mono hp) (hin.mono hp)
        (R.bind T hT (.same fun _ _ hU => SubE.toTermT_eta_ent _ _ _ _ _ hU))
        (S.mono hp hE hin)).2)

/-- ⭐`◇⁰` at a possible object's content.  With one image's content opened (`Δ₀`), `w`'s fact
    read at the content's world (`EqFact.dia`) opens both images there, their contents `≡`; that
    fact is recorded for the body, whose Leibniz runs with both images opened, back at the focus.
    The foci are joined through `⊥`. -/
def opnDia {w : Addr} {u : Pos} {A : Ty} (hwA : Γ.tree.Ref w (.dia A))
    (hy : ∃ X, Γ.tree.Wit (.step w (.dia (.free u))) X) {ψ : WFF σ (Γ.openW _ hy)}
    (ih : LeibAt ψ) : LeibAt (.opn _ hy ψ) := by
  intro θ₁ θ₂ Δ h₁ h₂ E H hE hin R S
  have hyX : Γ.tree.Wit (.step w (.dia (.free u))) (A.inst 0 u) := by
    obtain ⟨_, A', hA', haw, rfl⟩ := hy
    obtain rfl := Ty.dia.inj (Tree.Ref.unique hwA hA')
    exact ⟨A, hwA, haw, rfl⟩
  have ha : Δ.tree.Arrow w.pos.toPos u := by
    obtain ⟨_, _, _, haw, _⟩ := hy
    exact h₁.view.ok.sk.arrow haw.toPos
  have hu : Δ.tree.Has u := ha.has.2
  have hz₁ := h₁.view.wit hy
  have hz₂ := h₂.view.wit hy
  have core : ∀ (Δ₀ : Ctx) (inc₀ : Δ.Inc Δ₀) (_ : Δ₀.bd = Δ.bd) (H₀ : List (Hyp σ))
      (_ : HypsIn H₀ Δ₀) (_ : ∀ x ∈ H, x ∈ H₀) (hu₀ : Δ₀.tree.Has u)
      (_ : Proof.Raw σ (Δ₀.atP u hu₀) H₀
        (.or (.opn _ (hz₁.imp fun _ h => inc₀.tree.wit h) .top)
          (.opn _ (hz₂.imp fun _ h => inc₀.tree.wit h) .top)))
      (_ : ∀ (Ω : Ctx) (_ : Δ₀.Inc Ω) (H₅ : List (Hyp σ)) (_ : HypsIn H₅ Ω)
        (_ : ∀ x ∈ H₀, x ∈ H₅) (_ : Ω.tree.Opened (θ₂.wit (.step w (.dia (.free u)))))
        (_ : Ω.tree.Opened (θ₁.wit (.step w (.dia (.free u)))))
        (m₁ : θ₁.OnC (Γ.openW _ hy) Ω) (m₂ : θ₂.OnC (Γ.openW _ hy) Ω),
        (Proof.Raw σ Ω H₅ (.imp (WFF.subst m₁ ψ) (WFF.subst m₂ ψ)) ×
          Proof.Raw σ Ω H₅ (.imp (WFF.subst m₂ ψ) (WFF.subst m₁ ψ))) → Proof.Raw σ Ω H₅ .bot),
      Proof.Raw σ Δ₀ H₀ .bot := by
    intro Δ₀ inc₀ hb₀ H₀ hin₀ sub hu₀ hor k
    have le₀ := inc₀.tree
    have hθ₁ := h₁.view.ok.mono le₀
    have hθ₂ := h₂.view.ok.mono le₀
    have k₁ := hθ₁.fits Γ.good Δ₀.good hwA
    have k₂ := hθ₂.fits Γ.good Δ₀.good hwA
    have kU := SubE.Fits.wfTy Δ₀.good k₁
    have F := addrFact Γ.good hθ₁ hθ₂ R ((S.mono inc₀.in hE hin).lift sub) (hE.mono inc₀.in) w
      (.dia A) hwA
    have hy₁ : ∃ Z, Δ₀.tree.Wit (θ₁.wit (.step w (.dia (.free u)))) Z :=
      hz₁.imp fun _ h => le₀.wit h
    have hy₂ : ∃ Z, Δ₀.tree.Wit (θ₂.wit (.step w (.dia (.free u)))) Z :=
      hz₂.imp fun _ h => le₀.wit h
    have hy₂' : ∃ Z, (Δ₀.tree.openW (θ₁.wit (.step w (.dia (.free u))))).Wit
        (θ₂.wit (.step w (.dia (.free u)))) Z :=
      hy₂.imp fun _ h => (Tree.le_openW _ _).wit h
    have c₁ := ((hθ₁.fitsW Γ.good Δ₀.good hyX).opened hu₀).mono
      (Tree.le_openW _ (θ₂.wit (.step w (.dia (.free u)))))
    have c₂ := ((hθ₂.fitsW Γ.good Δ₀.good hyX).opened hu₀).mono
      ((Tree.le_openW Δ₀.tree (θ₁.wit (.step w (.dia (.free u))))).openW
        (θ₂.wit (.step w (.dia (.free u)))))
    have hX := SubE.Fits.wfTy ((Δ₀.openW _ hy₁).openW _ hy₂').good c₁
    have P := EqFact.dia F k₁ k₂ kU (le₀.sk.arrow ha) hy₁ hy₂ hy₂' c₁ c₂ hX
    refine Proof.Raw.bot_elim (Γ := Δ₀) (Γ' := Δ₀.atP u hu₀) rfl .bot ?_
    refine .opn_elim (.imp_elim P hor) ?_
    refine .opn_elim (Proof.Raw.hyp List.mem_cons_self) ?_
    refine Proof.Raw.bot_elim (Γ := ((Δ₀.atP u hu₀).openW _ hy₁).openW _ hy₂')
      (Γ' := (Δ₀.openW _ hy₁).openW _ hy₂') rfl _ ?_
    let x : Hyp σ := ⟨((Δ₀.atP u hu₀).openW _ hy₁).openW _ hy₂', WFF.eqH (A.inst 0 u)
      (((θ₁.at w).proj (.dia (.free u))).toTermT c₁ hX)
      (((θ₂.at w).proj (.dia (.free u))).toTermT c₂ hX)⟩
    let x' : Hyp σ := ⟨(Δ₀.atP u hu₀).openW _ hy₁, WFF.opn _ hy₂' x.2⟩
    have incΩ : Δ₀.Inc ((Δ₀.openW _ hy₁).openW _ hy₂') :=
      (Δ₀.inc_openW _ hy₁).trans ((Δ₀.openW _ hy₁).inc_openW _ hy₂')
    have m₁ : θ₁.OnC (Γ.openW _ hy) ((Δ₀.openW _ hy₁).openW _ hy₂') :=
      (h₁.openW _ hy hz₁).mono ((Tree.Le.openW le₀ _).trans (Tree.le_openW _ _)) inc₀.focus hb₀
    have m₂ : θ₂.OnC (Γ.openW _ hy) ((Δ₀.openW _ hy₁).openW _ hy₂') :=
      (h₂.openW _ hy hz₂).mono (Tree.Le.openW (le₀.trans (Tree.le_openW _ _)) _) inc₀.focus hb₀
    have hE' : HypsIn (x :: E) ((Δ₀.openW _ hy₁).openW _ hy₂') :=
      (hE.mono (inc₀.trans incΩ).in).cons ⟨Tree.Le.refl _, rfl⟩
    have hin₅ : HypsIn (x :: x' :: H₀) ((Δ₀.openW _ hy₁).openW _ hy₂') :=
      ((hin₀.mono incΩ.in).cons (x := x') ⟨Tree.le_openW (Δ₀.tree.openW _) _,
        (Tree.nextSlot_openW _ _).symm⟩).cons
        ⟨Tree.Le.refl _, rfl⟩
    have R' : SubstRel (x :: E) θ₁ θ₂ (Γ.openW _ hy).tree :=
      (R.cons x).openW hyX hy (.fact 0 x.1 rfl c₁ c₂ hX rfl)
    have S' : Supply (x :: E) ((Δ₀.openW _ hy₁).openW _ hy₂') (x :: x' :: H₀) :=
      ((S.mono (inc₀.trans incΩ).in hE hin).lift fun _ h =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub _ h))).cons x fun _ =>
          Proof.Raw.cast (WFF.wk_self _ _).symm (Proof.Raw.hyp List.mem_cons_self)
    have ho₁ : ((Δ₀.openW _ hy₁).openW _ hy₂').tree.Opened (θ₁.wit (.step w (.dia (.free u)))) :=
      (Tree.le_openW _ _).opened (hy₁.elim fun _ hX => hX.opened_openW)
    have ho₂ : ((Δ₀.openW _ hy₁).openW _ hy₂').tree.Opened (θ₂.wit (.step w (.dia (.free u)))) :=
      hy₂'.elim fun _ hX => hX.opened_openW
    exact k _ incΩ (x :: x' :: H₀) hin₅
      (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) ho₂ ho₁ m₁ m₂
      (ih θ₁ θ₂ _ m₁ m₂ (x :: E) _ hE' hin₅ R' S')
  have hin₃ : ∀ {z : Addr} (hz : ∃ X, Δ.tree.Wit z X) {a b c : Hyp σ}, a.1 = Δ.openW z hz →
      b.1 = Δ → c.1 = Δ → HypsIn (a :: b :: c :: H) (Δ.openW z hz) := by
    intro z hz a b c ea eb ec x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [ea]
      exact Ctx.In.refl _
    refine Ctx.In.trans ?_ (Δ.inc_openW _ hz).in
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [eb]
      exact Ctx.In.refl _
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [ec]
      exact Ctx.In.refl _
    exact hin _ hx
  have sub : ∀ {a b c : Hyp σ}, ∀ x ∈ H, x ∈ a :: b :: c :: H := fun _ h =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  refine (.imp_intro
      (Proof.Raw.raa (.opn_elim (Proof.Raw.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      ?_)), .imp_intro (Proof.Raw.raa (.opn_elim
        (Proof.Raw.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) ?_)))
  · refine core _ (Δ.inc_openW _ hz₁) rfl _ (hin₃ hz₁ rfl rfl rfl) sub
      ((Δ.inc_openW _ hz₁).tree.sk.has _ hu)
      (.or_intro1 _ (.opn_intro (hz₁.elim fun _ hX => hX.opened_openW) .top_intro)) ?_
    intro Ω inc H₅ hin₅ sub₅ ho₂ _ m₁ m₂ pr
    have q₁ : Proof.Raw σ Ω H₅ (WFF.subst m₁ ψ) := Proof.Raw.cast
        (eq_of_heq (WFF.move_subst_id inc.moves
      (h₁.openW _ hy hz₁) m₁ rfl rfl (fun _ _ => rfl) ψ)) (.ax (sub₅ _ List.mem_cons_self) inc)
    exact .imp_elim (.ax (sub₅ _ (List.mem_cons_of_mem _ List.mem_cons_self))
        ((Δ.inc_openW _ hz₁).trans inc))
      (Proof.Raw.opn_subst_wk h₂ ((Δ.inc_openW _ hz₁).trans inc) ψ hin₅ ho₂ m₂ (.imp_elim pr.1 q₁))
  · refine core _ (Δ.inc_openW _ hz₂) rfl _ (hin₃ hz₂ rfl rfl rfl) sub
      ((Δ.inc_openW _ hz₂).tree.sk.has _ hu)
      (.or_intro2 _ (.opn_intro (hz₂.elim fun _ hX => hX.opened_openW) .top_intro)) ?_
    intro Ω inc H₅ hin₅ sub₅ _ ho₁ m₁ m₂ pr
    have q₂ : Proof.Raw σ Ω H₅ (WFF.subst m₂ ψ) := Proof.Raw.cast
        (eq_of_heq (WFF.move_subst_id inc.moves
      (h₂.openW _ hy hz₂) m₂ rfl rfl (fun _ _ => rfl) ψ)) (.ax (sub₅ _ List.mem_cons_self) inc)
    exact .imp_elim (.ax (sub₅ _ (List.mem_cons_of_mem _ List.mem_cons_self))
        ((Δ.inc_openW _ hz₂).trans inc))
      (Proof.Raw.opn_subst_wk h₁ ((Δ.inc_openW _ hz₂).trans inc) ψ hin₅ ho₁ m₁ (.imp_elim pr.2 q₂))

/-- `◇⁰`: only a possible object's content is a possible content. -/
def opn {y : Addr} {hy : ∃ X, Γ.tree.Wit y X} {ψ : WFF σ (Γ.openW y hy)} (ih : LeibAt ψ) :
    LeibAt (.opn y hy ψ) :=
  match y, hy, ψ, ih with
  | .step w (.dia (.free u)), hy, _, ih => by
      cases hX : Γ.tree.tyOf w with
      | none => exact False.elim (by obtain ⟨_, _, h, -⟩ := hy; rw [h.tyOf] at hX; cases hX)
      | some W =>
          cases W
          case dia A =>
            have hwA : Γ.tree.Ref w (.dia A) := by
              obtain ⟨_, _, h, -⟩ := hy
              have := h.tyOf
              rw [hX] at this
              cases this
              exact h
            exact opnDia hwA hy ih
          all_goals exact False.elim (by obtain ⟨_, _, h, -⟩ := hy; rw [h.tyOf] at hX; cases hX)
  | .step _ (.dia (.bnd _)), hy, _, _ => False.elim (hy.elim fun _ h => h)
  | .root _, hy, _, _ => False.elim (hy.elim fun _ h => h)
  | .step _ .fst, hy, _, _ => False.elim (hy.elim fun _ h => h)
  | .step _ .snd, hy, _, _ => False.elim (hy.elim fun _ h => h)
  | .step _ (.app _), hy, _, _ => False.elim (hy.elim fun _ h => h)
  | .step _ (.at _), hy, _, _ => False.elim (hy.elim fun _ h => h)

end LeibAt

/-! ## The recursion -/

/-- ⭐**Leibniz, for substitutions**: related substitutions send a formula to formulas that imply
    each other, both ways. -/
def Proof.Raw.leib : {Γ : Ctx} → (φ : WFF σ Γ) → LeibAt φ
  | _, .atom ρ => .atom ρ
  | _, .eq s t => .eq s t
  | _, .top => .top
  | _, .bot => .bot
  | _, .and φ ψ => .and (Proof.Raw.leib φ) (Proof.Raw.leib ψ)
  | _, .or φ ψ => .or (Proof.Raw.leib φ) (Proof.Raw.leib ψ)
  | _, .imp φ ψ => .imp (Proof.Raw.leib φ) (Proof.Raw.leib ψ)
  | _, .all _ _ φ => .all (Proof.Raw.leib φ)
  | _, .ex _ _ φ => .ex (Proof.Raw.leib φ)
  | _, .nu _ _ φ => .nu (Proof.Raw.leib φ)
  | _, .goto _ _ φ => .goto (Proof.Raw.leib φ)
  | _, .opn _ _ φ => .opn (Proof.Raw.leib φ)

/-! ## ⭐Leibniz -/

/-- A term's entry, read back, is the term. -/
theorem SubE.toTermT_ent {V : View} {T : Ty} (t : Term σ V T) (h : t.ent.Fits V.tree V.focus T)
    (hU : V.tree.WfTy V.focus T) : t.ent.toTermT h hU = t := by
  change (h.ty ▸ Term.move (⟨h.focus, h.moves⟩ :
    V.Moves (SubE.posOf fun q => .free q) V (fun r => r.name)) t : Term σ V T) = t
  exact eq_of_heq ((Term.cast_heq _ _).trans (Term.move_fix _ rfl (fun _ _ => rfl) t))

/-- ⭐**Leibniz along `≡`**: from `t ≡ s` and `φ[t]`, `φ[s]`, at every type and every context. -/
def Proof.Raw.leibniz {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
    {φ : WFF σ (Γ.bind T hT)} {t s : Term σ Γ.toView T} (hts : Proof.Raw σ Γ H (WFF.eqH T t s))
    (hφ : Proof.Raw σ Γ H (φ.inst t)) : Proof.Raw σ Γ H (φ.inst s) :=
  let x : Hyp σ := ⟨Γ, WFF.eqH T t s⟩
  have hslot : ∀ {r : Root} {U : Ty}, (Γ.bind T hT).tree.entry r = some U →
      r = ⟨Γ.focus, .bnd Γ.sd⟩ → U = T := fun hr e => by
    subst e
    exact Option.some.inj (hr.symm.trans (Tree.entry_bind_self Γ.here Γ.sd T))
  have R : SubstRel [x] (Subst.inst Γ t.ent) (Subst.inst Γ s.ent) (Γ.bind T hT).tree :=
    { decl := fun r U hr =>
        if hrs : r = ⟨Γ.focus, .bnd Γ.sd⟩ then by
          obtain rfl := hslot hr hrs
          subst hrs
          unfold Subst.inst
          rw [Subst.set_self, Subst.set_self]
          exact .fact 0 Γ rfl (t.ent_fits (.refl _)) (s.ent_fits (.refl _)) hT
            (by rw [SubE.toTermT_ent, SubE.toTermT_ent]; rfl)
        else by
          unfold Subst.inst
          rw [Subst.set_ne hrs, Subst.set_ne hrs]
          exact .same fun _ _ _ => rfl
      opened := fun y X ho hw => by
        have ho' : Γ.tree.Opened y :=
          Tree.opened_modify (f := Layer.bindF Γ.sd T) (fun _ => rfl) ho
        have hrs : y.rt ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := fun e => by
          obtain ⟨X', hX'⟩ := Γ.good.wit ho'
          exact Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ.tree) Γ.focus
            (e ▸ (Γ.good.wit' hX').1.rt)
        unfold Subst.inst
        rw [Subst.at_set hrs, Subst.at_set hrs]
        exact .same fun _ _ _ => rfl }
  have S : Supply [x] Γ [x] :=
    Supply.cons (fun _ _ hi _ => False.elim (by simp at hi)) x fun _ =>
      Proof.Raw.cast (WFF.wk_self _ _).symm (Proof.Raw.hyp List.mem_cons_self)
  have hx : HypsIn [x] Γ := fun y hy => by
    rw [List.mem_singleton.mp hy]
    exact Ctx.In.refl Γ
  have p := (Proof.Raw.leib φ _ _ Γ (Subst.OnC.inst (Tree.Le.refl _) rfl rfl (t.ent_fits (.refl _)))
    (Subst.OnC.inst (Tree.Le.refl _) rfl rfl (s.ent_fits (.refl _))) [x] [x] hx hx R S).1
  .imp_elim (.imp_elim (Proof.Raw.addHyps (.imp_intro p) fun _ h => by cases h) hts) hφ

/-- ⭐**The fresh root and its η-expansion**: a binder's body at the fresh root (natural
    deduction's `instFresh`) and at its η-expansion (the sequent calculus's `instEta`) imply each
    other, by Leibniz with the two entries the same term (`SubE.toTermT_eta_ent`). -/
def Proof.Raw.instEta_iff {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT))
    (H : List (Hyp σ)) :
    (Proof.Raw σ (Γ.addEntry T hT) H φ.instEta → Proof.Raw σ (Γ.addEntry T hT) H φ.instFresh) ×
    (Proof.Raw σ (Γ.addEntry T hT) H φ.instFresh → Proof.Raw σ (Γ.addEntry T hT) H φ.instEta) :=
  have hη := (Term.freshEta (σ := σ) Γ T hT).ent_fits (.refl _)
  have hr : (SubE.ren Γ.freshAddr : SubE σ).Fits (Γ.addEntry T hT).tree Γ.focus T :=
    ⟨rfl, Γ.entry_addEntry T hT⟩
  have hslot : ∀ {r : Root} {U : Ty}, (Γ.bind T hT).tree.entry r = some U →
      r = ⟨Γ.focus, .bnd Γ.sd⟩ → U = T := fun hr e => by
    subst e
    exact Option.some.inj (hr.symm.trans (Tree.entry_bind_self Γ.here Γ.sd T))
  have R : SubstRel [] (Subst.inst Γ (Term.freshEta (σ := σ) Γ T hT).ent)
      (Subst.inst Γ (.ren Γ.freshAddr)) (Γ.bind T hT).tree :=
    { decl := fun r U hr =>
        if hrs : r = ⟨Γ.focus, .bnd Γ.sd⟩ then by
          obtain rfl := hslot hr hrs
          subst hrs
          unfold Subst.inst
          rw [Subst.set_self, Subst.set_self]
          exact .same fun _ _ hU => SubE.toTermT_eta_ent _ _ _ _ _ hU
        else by
          unfold Subst.inst
          rw [Subst.set_ne hrs, Subst.set_ne hrs]
          exact .same fun _ _ _ => rfl
      opened := fun y X ho hw => by
        have ho' : Γ.tree.Opened y :=
          Tree.opened_modify (f := Layer.bindF Γ.sd T) (fun _ => rfl) ho
        have hrs : y.rt ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := fun e => by
          obtain ⟨X', hX'⟩ := Γ.good.wit ho'
          exact Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ.tree) Γ.focus
            (e ▸ (Γ.good.wit' hX').1.rt)
        unfold Subst.inst
        rw [Subst.at_set hrs, Subst.at_set hrs]
        exact .same fun _ _ _ => rfl }
  have S : Supply [] (Γ.addEntry T hT) [] := fun _ _ hi _ => False.elim (by simp at hi)
  have hx : HypsIn ([] : List (Hyp σ)) (Γ.addEntry T hT) := fun _ h => by cases h
  have p := Proof.Raw.leib φ _ _ (Γ.addEntry T hT)
    (Subst.OnC.inst (Γ.le_addEntry T hT) rfl rfl hη)
    (Subst.OnC.inst (Γ.le_addEntry T hT) rfl rfl hr)
    [] [] hx hx R S
  (fun q => .imp_elim (Proof.Raw.addHyps p.1 fun _ h => by cases h) q,
    fun q => .imp_elim (Proof.Raw.addHyps p.2 fun _ h => by cases h) q)

end V14
