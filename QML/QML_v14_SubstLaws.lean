import QML.QML_v14_MoveComp

/-!
# QML v14 — laws of substitution

As V13's `QML_v13_SubstLaws`.

* ⭐`Term.subst_move_id`: a substitution that leaves a moved term's roots alone leaves the term
  alone (`Subst.IdOn`).  Stated as `HEq` with the target free up to equality, as `Term.move_move`.
* ⭐`Term.subst_comp`, `WFF.subst_comp`: substituting by `θ` then `κ` is substituting by `κ` after
  `θ` (`SubE.Comp`, `Subst.CompOn`).
* ⭐`Term.move_subst_id`, `WFF.move_subst_id`: weakening a substituted formula is substituting into
  the larger context (V13's `WFF.mono_subst`).
* ⭐`WFF.subst_instE`: the binder equation — instantiating after substituting under the binder is
  substituting with the slot sent to the entry (`Subst.OnC.set`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Entries as terms -/

theorem SubE.toTerm_congr {W : View} {e e' : SubE σ} (he : e = e')
    (h : e.Fits W.tree W.focus .base) (h' : e'.Fits W.tree W.focus .base) :
    e.toTerm h = e'.toTerm h' := by
  subst he
  rfl

theorem Term.subst_cast_heq {θ : Subst σ} {V W : View} (h : θ.On V W) {T T' : Ty} (e : T = T')
    (t : Term σ V T) : HEq (Term.subst h (e ▸ t)) (Term.subst h t) := by
  subst e
  rfl

/-- Two maps agreeing on a tree agree on it with a new branch sent to the same place. -/
theorem upd_agree {L : Tree} {ρ ρ' : Pos → Pos} (e : ∀ p, L.Has p → ρ p = ρ' p) {c c' c'' : Pos}
    (hc : c' = c'') (f : Bool) : ∀ p, (L.add c f).Has p → upd ρ c c' p = upd ρ' c c'' p :=
  fun p hp => by
    by_cases hpc : p = c
    · subst hpc
      rw [upd_self, upd_self, hc]
    · rw [upd_ne hpc, upd_ne hpc]
      exact e p ((Tree.has_add hp).resolve_left hpc)

/-! ## Leaving a moved term alone -/

/-- ⭐**The substitution leaves the tree's roots alone**, once they are moved along `ρ`, `ν`. -/
def Subst.IdOn (θ : Subst σ) (ρ : Pos → Pos) (L : Tree) (ν : Root → Name) : Prop :=
  ∀ r, L.HasRoot r → θ.root ⟨ρ r.pos, ν r⟩ = .ren (.root ⟨ρ r.pos, ν r⟩)

namespace Subst.IdOn

variable {θ : Subst σ} {ρ : Pos → Pos} {ν : Root → Name}

theorem «at» {L : Tree} (h : θ.IdOn ρ L ν) {P : Pos → Prop} {k : ℕ} :
    ∀ {v : Addr}, v.Supp P L.HasRoot k → θ.at (v.move ρ ν) = .ren (v.move ρ ν)
  | .root r, hv => h r hv
  | .step v s, hv => by
      change (θ.at (v.move ρ ν)).proj (s.move ρ) = _
      rw [Subst.IdOn.at h hv.1]
      rfl

theorem child {V : View} (h : θ.IdOn ρ V.tree ν) (c' : Pos) :
    θ.IdOn (upd ρ V.c c') V.child.tree ν := fun r hr => by
  have hr' : V.tree.HasRoot r := Tree.hasRoot_add hr
  rw [upd_ne (V.ne_newAt hr'.has V.focus)]
  exact h r hr'

theorem openW {L : Tree} (h : θ.IdOn ρ L ν) (y : Addr) : θ.IdOn ρ (L.openW y) ν :=
  fun r hr => h r (Tree.hasRoot_openW hr)

end Subst.IdOn

mutual
  theorem Func.subst_move_id {θ : Subst σ} :
      ∀ {V₀ V W W' : View} {ρ ρ' : Pos → Pos} {ν : Root → Name}
        (h₁ : V₀.Moves ρ V ν) (h₂ : V₀.Moves ρ' W' ν) (h : θ.On V W), W = W' →
        (∀ p, V₀.tree.Has p → ρ p = ρ' p) → θ.IdOn ρ V₀.tree ν →
        ∀ {n : ℕ} (g : Func σ V₀ n), HEq (Func.subst h (Func.move h₁ g)) (Func.move h₂ g)
    | _, _, _, _, _, _, _, _, _, _, eW, _, _, _, .F _ => by subst eW; rfl
    | _, _, _, _, _, _, _, h₁, h₂, h, eW, e, hid, _, .eval g t => by
        subst eW
        have k₁ := eq_of_heq (Func.subst_move_id h₁ h₂ h rfl e hid g)
        have k₂ := eq_of_heq (Term.subst_move_id h₁ h₂ h rfl e hid t)
        simp only [Func.move, Func.subst]
        rw [k₁, k₂]

  /-- ⭐**A substitution that leaves a moved term's roots alone leaves the term alone.** -/
  theorem Term.subst_move_id {θ : Subst σ} :
      ∀ {V₀ V W W' : View} {ρ ρ' : Pos → Pos} {ν : Root → Name}
        (h₁ : V₀.Moves ρ V ν) (h₂ : V₀.Moves ρ' W' ν) (h : θ.On V W), W = W' →
        (∀ p, V₀.tree.Has p → ρ p = ρ' p) → θ.IdOn ρ V₀.tree ν →
        ∀ {T : Ty} (t : Term σ V₀ T), HEq (Term.subst h (Term.move h₁ t)) (Term.move h₂ t)
    | V₀, _, W, _, ρ, ρ', ν, h₁, h₂, h, eW, e, hid, _, .var v hv => by
        subst eW
        have hs := (V₀.good.ref hv.2).1
        have ev : v.move ρ ν = v.move ρ' ν := Addr.move_congr e (fun r hr => ⟨e _ hr.has, rfl⟩) hs
        have hw : W.Ty (v.move ρ ν) .base := ev ▸ h₂.ty hv
        simp only [Term.move, Term.subst]
        exact heq_of_eq ((SubE.toTerm_congr (hid.at hs) _ hw).trans (Term.var_congr ev hw _))
    | _, _, _, _, _, _, _, h₁, h₂, h, eW, e, hid, _, .func g => by
        subst eW
        have k := eq_of_heq (Func.subst_move_id h₁ h₂ h rfl e hid g)
        simp only [Term.move, Term.subst]
        rw [k]
    | _, _, _, _, _, _, _, _, _, _, eW, _, _, _, .unit => by subst eW; rfl
    | V₀, _, _, _, ρ, ρ', ν, h₁, h₂, h, eW, e, hid, _, .pair t s => by
        subst eW
        have hn : ∀ r, V₀.tree.HasRoot r → ρ r.pos = ρ' r.pos ∧ ν r = ν r :=
          fun _ hr => ⟨e _ hr.has, rfl⟩
        exact Term.pair_heq (Ty.move_congr e hn (Term.suppTy t))
          (Ty.move_congr e hn (Term.suppTy s))
          (Term.subst_move_id h₁ h₂ h rfl e hid t) (Term.subst_move_id h₁ h₂ h rfl e hid s)
    | V₀, V, W, _, ρ, ρ', ν, h₁, h₂, h, eW, e, hid, _, .nutm (B := B) t => by
        subst eW
        have e' := upd_agree (c := V₀.c) e h.c.symm true
        simp only [Term.move]
        refine (Term.subst_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.nutm_heq ?_ (Term.subst_move_id h₁.child h₂.child h.child rfl e'
            (hid.child _) t)).trans (Term.cast_heq _ _).symm))
        exact Ty.move_congr e' (fun r hr => ⟨e' _ hr.has, rfl⟩) (Term.suppTy t)
    | V₀, _, _, _, ρ, ρ', ν, h₁, h₂, h, eW, e, hid, _, .atm t ha u => by
        subst eW
        have et := e t ha.has.2
        simp only [Term.move, Term.subst]
        exact Term.atm_heq et
          (Ty.move_congr e (fun r hr => ⟨e _ hr.has, rfl⟩) (Term.suppTy (V := V₀.at t ha.has.2) u))
          _ _ (Term.subst_move_id (V₀ := V₀.at t ha.has.2) _ _ _ (View.at_congr et _ _) e hid u)
    | V₀, V, W, _, ρ, ρ', ν, h₁, h₂, h, eW, e, hid, _, .diatm (A := A) x hx hA u => by
        subst eW
        have e' := upd_agree (c := V₀.c) e h.c.symm true
        have hs := hx.elim fun _ hX => (V₀.good.ref hX.2).1
        have ex : (θ.at (x.move ρ ν)).held = x.move ρ' ν := by
          rw [hid.at hs]
          exact Addr.move_congr e (fun r hr => ⟨e _ hr.has, rfl⟩) hs
        simp only [Term.move]
        refine (Term.subst_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.diatm_heq ex ?_ _ _ _ _
            (Term.subst_move_id (V₀ := V₀.diaBody x hx) _ _ _ (View.diaBody_congr ex _ _)
              (fun p hp => e' p (Tree.has_openW (L := V₀.child.tree) (y := V₀.contC x) hp))
              ((hid.child V.c).openW (V₀.contC x)) u)).trans
            (Term.cast_heq _ _).symm))
        exact Ty.move_congr e' (fun r hr => ⟨e' _ hr.has, rfl⟩)
          (Tree.openW_le V₀.child.tree (V₀.contC x) (Term.suppTy u))
end

/-! ## Composition -/

theorem Subst.IdOn.mapW {θ : Subst σ} {f : Pos → WRef} {ν : Root → Name} {L : Tree}
    (h : θ.IdOn (SubE.posOf f) L ν) {P : Pos → Prop} {k : ℕ} :
    ∀ {v : Addr}, v.Supp P L.HasRoot k → θ.at (v.mapW f ν) = .ren (v.mapW f ν)
  | .root r, hv => h r hv
  | .step v s, hv => by
      change (θ.at (v.mapW f ν)).proj (s.mapW f) = _
      rw [Subst.IdOn.mapW h hv.1]
      rfl

theorem Subst.IdOn.childW {θ : Subst σ} {f : Pos → WRef} {ν : Root → Name} {V : View}
    (h : θ.IdOn (SubE.posOf f) V.tree ν) (w : WRef) :
    θ.IdOn (SubE.posOf (updW f V.c w)) V.child.tree ν := fun r hr => by
  have hr' : V.tree.HasRoot r := Tree.hasRoot_add hr
  change θ.root ⟨(updW f V.c w r.pos).toPos, ν r⟩ = .ren (.root ⟨(updW f V.c w r.pos).toPos, ν r⟩)
  rw [updW_ne (V.ne_newAt hr'.has V.focus)]
  exact h r hr'

/-- ⭐**`e'` is `κ` after `e`.** -/
def SubE.Comp (κ : Subst σ) : SubE σ → SubE σ → Prop
  | .ren w, e' => e' = κ.at w
  | .tm V T t f ν, e' => e' = .tm V T t f ν ∧ κ.IdOn (SubE.posOf f) V.tree ν
  | .body z V T t f ν, e' =>
      e' = .body z V T t f ν ∧ κ.IdOn (SubE.posOf f) V.tree ν ∧ κ.at z = .ren z
  | .hide, e' => e' = .hide

/-- ⭐**`θ'` is `κ` after `θ`** on the tree's roots. -/
def Subst.CompOn (κ θ θ' : Subst σ) (L : Tree) : Prop :=
  ∀ r, L.HasRoot r → SubE.Comp κ (θ.root r) (θ'.root r)

namespace SubE

variable {κ : Subst σ}

/-- A term's steps keep "`κ` after". -/
theorem comp_projTm {V : View} {f : Pos → WRef} {ν : Root → Name}
    (hid : κ.IdOn (posOf f) V.tree ν) {T : Ty} (t : Term σ V T) (s : Step) :
    SubE.Comp κ (projTm V f ν T t s) (projTm V f ν T t s) := by
  unfold SubE.projTm
  split
  · exact ⟨rfl, hid⟩
  · exact ⟨rfl, hid⟩
  · exact ⟨rfl, hid.childW _⟩
  · exact ⟨rfl, hid⟩
  · rename_i x hx _ _ w
    refine ⟨rfl, (hid.childW w).openW (V.contC x), ?_⟩
    change (κ.at (x.mapW f ν)).proj (.dia w) = _
    rw [hid.mapW (hx.elim fun _ hX => (V.good.ref hX.2).1)]
    rfl
  · rfl

/-- ⭐**Steps keep "`κ` after".** -/
theorem Comp.proj {e e' : SubE σ} (h : SubE.Comp κ e e') (s : Step) :
    SubE.Comp κ (e.proj s) (e'.proj s) := by
  cases e with
  | ren w => rw [show e' = κ.at w from h]; rfl
  | tm V T t f ν => obtain ⟨rfl, hid⟩ := h; exact comp_projTm hid t s
  | body z V T t f ν => obtain ⟨rfl, hid, -⟩ := h; exact comp_projTm hid t s
  | hide => rw [show e' = .hide from h]; rfl

/-- An entry's term, substituted, is the composed entry's. -/
theorem Comp.toTerm {W X : View} (hκ : κ.On W X) {e e' : SubE σ} (hc : SubE.Comp κ e e')
    (he : e.Fits W.tree W.focus .base) (he' : e'.Fits X.tree X.focus .base) :
    Term.subst hκ (e.toTerm he) = e'.toTerm he' := by
  cases e with
  | ren w => exact SubE.toTerm_congr (Eq.symm hc) _ _
  | tm V U t f ν =>
      obtain ⟨rfl, hid⟩ := hc
      exact eq_of_heq ((Term.subst_cast_heq _ _ _).trans ((Term.subst_move_id
        ⟨he.focus, he.moves⟩ ⟨he'.focus, he'.moves⟩ hκ rfl (fun _ _ => rfl) hid t).trans
        (Term.cast_heq _ _).symm))
  | body z V U t f ν =>
      obtain ⟨rfl, hid, -⟩ := hc
      exact eq_of_heq ((Term.subst_cast_heq _ _ _).trans ((Term.subst_move_id
        ⟨he.1.focus, he.1.moves⟩ ⟨he'.1.focus, he'.1.moves⟩ hκ rfl (fun _ _ => rfl) hid t).trans
        (Term.cast_heq _ _).symm))
  | hide => exact he.elim

/-- The composed possible object. -/
theorem Comp.held {e e' : SubE σ} (hc : SubE.Comp κ e e') {L : Tree} {p : Pos} {A : Ty}
    (he : e.Fits L p (.dia A)) : (κ.at e.held).held = e'.held := by
  have key : ∀ {V : View} {U : Ty} (t : Term σ V U) {f : Pos → WRef} {ν : Root → Name},
      κ.IdOn (posOf f) V.tree ν → U.move (posOf f) ν = .dia A →
      (κ.at (heldTm V f ν U t)).held = heldTm V f ν U t := by
    intro V U t f ν hid hU
    cases t
    case diatm x hx _ _ =>
      change (κ.at (x.mapW f ν)).held = _
      rw [hid.mapW (hx.elim fun _ hX => (V.good.ref hX.2).1)]
      rfl
    all_goals exact absurd hU (fun e => by cases e)
  cases e with
  | ren w => rw [show e' = κ.at w from hc]; rfl
  | tm V U t f ν => obtain ⟨rfl, hid⟩ := hc; exact key t hid he.ty
  | body z V U t f ν => obtain ⟨rfl, hid, -⟩ := hc; exact key t hid he.1.ty
  | hide => exact he.elim

/-- The composed possible content. -/
theorem Comp.wIdx {e e' : SubE σ} (h : SubE.Comp κ e e') {L : Tree} {p : Pos} {X : Ty}
    (he : e.FitsW L p X) : (κ.at e.wIdx).wIdx = e'.wIdx := by
  cases e with
  | ren w => rw [show e' = κ.at w from h]; rfl
  | body z V U t f ν =>
      obtain ⟨rfl, -, hz⟩ := h
      change (κ.at z).wIdx = z
      rw [hz]
      rfl
  | tm _ _ _ _ _ => exact he.elim
  | hide => exact he.elim

end SubE

/-- "`κ` after", at every address. -/
theorem Subst.CompOn.at {κ θ θ' : Subst σ} {L : Tree} (hc : κ.CompOn θ θ' L) {P : Pos → Prop}
    {k : ℕ} : ∀ {v : Addr}, v.Supp P L.HasRoot k → SubE.Comp κ (θ.at v) (θ'.at v)
  | .root r, hr => hc r hr
  | .step v s, hr => (Subst.CompOn.at hc (v := v) hr.1).proj s

mutual
  theorem Func.subst_comp {κ θ θ' : Subst σ} :
      ∀ {V W X X' : View} (hθ : θ.On V W) (hκ : κ.On W X) (hθ' : θ'.On V X'), X = X' →
        κ.CompOn θ θ' V.tree →
        ∀ {n : ℕ} (g : Func σ V n), HEq (Func.subst hκ (Func.subst hθ g)) (Func.subst hθ' g)
    | _, _, _, _, _, _, _, eX, _, _, .F _ => by subst eX; rfl
    | _, _, _, _, hθ, hκ, hθ', eX, hc, _, .eval g t => by
        subst eX
        have k₁ := eq_of_heq (Func.subst_comp hθ hκ hθ' rfl hc g)
        have k₂ := eq_of_heq (Term.subst_comp hθ hκ hθ' rfl hc t)
        simp only [Func.subst]
        rw [k₁, k₂]

  /-- ⭐**Substituting by `θ` then `κ` is substituting by `κ` after `θ`.** -/
  theorem Term.subst_comp {κ θ θ' : Subst σ} :
      ∀ {V W X X' : View} (hθ : θ.On V W) (hκ : κ.On W X) (hθ' : θ'.On V X'), X = X' →
        κ.CompOn θ θ' V.tree →
        ∀ {T : Ty} (t : Term σ V T), HEq (Term.subst hκ (Term.subst hθ t)) (Term.subst hθ' t)
    | V, _, _, _, hθ, hκ, hθ', eX, hc, _, .var v hv => by
        subst eX
        exact heq_of_eq ((hc.at (V.good.ref hv.2).1).toTerm hκ _ _)
    | _, _, _, _, hθ, hκ, hθ', eX, hc, _, .func g => by
        subst eX
        have k := eq_of_heq (Func.subst_comp hθ hκ hθ' rfl hc g)
        simp only [Term.subst]
        rw [k]
    | _, _, _, _, _, _, _, eX, _, _, .unit => by subst eX; rfl
    | _, _, _, _, hθ, hκ, hθ', eX, hc, _, .pair t s => by
        subst eX
        exact Term.pair_heq rfl rfl (Term.subst_comp hθ hκ hθ' rfl hc t)
          (Term.subst_comp hθ hκ hθ' rfl hc s)
    | _, _, _, _, hθ, hκ, hθ', eX, hc, _, .nutm t => by
        subst eX
        refine (Term.subst_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.nutm_heq rfl (Term.subst_comp hθ.child hκ.child hθ'.child rfl
            (fun r hr => hc r (Tree.hasRoot_add hr)) t)).trans (Term.cast_heq _ _).symm))
    | V, _, _, _, hθ, hκ, hθ', eX, hc, _, .atm t ha u => by
        subst eX
        exact Term.atm_heq rfl rfl _ _
          (Term.subst_comp (V := V.at t ha.has.2) _ _ _ rfl hc u)
    | V, _, _, _, hθ, hκ, hθ', eX, hc, _, .diatm x hx hA u => by
        subst eX
        have ex : (κ.at (θ.at x).held).held = (θ'.at x).held := hx.elim fun _ hX =>
          (hc.at (V.good.ref hX.2).1).held (hθ.fits hX)
        refine (Term.subst_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.diatm_heq ex rfl _ _ _ _
            (Term.subst_comp (V := V.diaBody x hx) _ _ _ (View.diaBody_congr ex _ _)
              (fun r hr => hc r (Tree.hasRoot_add
                (Tree.hasRoot_openW (L := V.child.tree) (y := V.contC x) hr))) u)).trans
            (Term.cast_heq _ _).symm))
end

theorem Rel.subst_comp {κ θ θ' : Subst σ} :
    ∀ {V W X X' : View} (hθ : θ.On V W) (hκ : κ.On W X) (hθ' : θ'.On V X'), X = X' →
      κ.CompOn θ θ' V.tree →
      ∀ {n : ℕ} (r : Rel σ V n), HEq (Rel.subst hκ (Rel.subst hθ r)) (Rel.subst hθ' r)
  | _, _, _, _, _, _, _, eX, _, _, .R _ => by subst eX; rfl
  | _, _, _, _, hθ, hκ, hθ', eX, hc, _, .eval r t => by
      subst eX
      have k₁ := eq_of_heq (Rel.subst_comp hθ hκ hθ' rfl hc r)
      have k₂ := eq_of_heq (Term.subst_comp hθ hκ hθ' rfl hc t)
      simp only [Rel.subst]
      rw [k₁, k₂]

/-! ### Under a binder -/

/-- An entry that fits a tree keeps "`κ` after" where `κ` changes only at a root that is new. -/
theorem SubE.Comp.set {κ : Subst σ} {L : Tree} {bd : ℕ} (hg : L.Good bd) {r₀ : Root}
    (hn : ¬ L.HasRoot r₀) {e e' : SubE σ} (hc : SubE.Comp κ e e') {p : Pos} {T : Ty}
    (hf : e.Fits L p T) (e₀ : SubE σ) : SubE.Comp (κ.set r₀ e₀) e e' := by
  have idOn : ∀ {V : View} {f : Pos → WRef} {ν : Root → Name},
      Tree.Moves (SubE.posOf f) V.tree L ν → κ.IdOn (SubE.posOf f) V.tree ν →
        (κ.set r₀ e₀).IdOn (SubE.posOf f) V.tree ν := fun hm hid r hr => by
    rw [Subst.set_ne fun e => hn (by rw [← e]; exact hm.hasRoot hr)]
    exact hid r hr
  cases e with
  | ren w =>
      rw [show e' = κ.at w from hc]
      exact (Subst.at_set fun e => hn (by rw [← e]; exact (hg.ref hf.2).1.rt)).symm
  | tm V U t f ν =>
      obtain ⟨rfl, hid⟩ := hc
      exact ⟨rfl, idOn hf.moves hid⟩
  | body z V U t f ν =>
      obtain ⟨rfl, hid, hz⟩ := hc
      refine ⟨rfl, idOn hf.1.moves hid, ?_⟩
      obtain ⟨Z, hZ⟩ := hf.2.1
      rw [Subst.at_set fun e => hn (by rw [← e]; exact (hg.wit' hZ).1.rt)]
      exact hz
  | hide => exact hc

/-- ⭐**"`κ` after" passes under a binder.** -/
theorem Subst.CompOn.bind {κ θ θ' : Subst σ} {Γ Δ Ω : Ctx} (hθ : θ.OnC Γ Δ)
    (hc : κ.CompOn θ θ' Γ.tree) (T : Ty) (hT : Γ.toView.WfTy T) :
    (κ.under Δ.focus Δ.sd Ω.sd).CompOn (θ.under Γ.focus Γ.sd Δ.sd) (θ'.under Γ.focus Γ.sd Ω.sd)
      (Γ.bind T hT).tree := fun r hr => by
  rcases Ctx.hasRoot_bind hr with rfl | hr'
  · unfold Subst.under
    rw [Subst.set_self, Subst.set_self, hθ.view.focus]
    exact (Subst.set_self _ _ _).symm
  · have hne : r ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := fun e => Tree.not_hasRoot_slot
      (Tree.slotsBelow_nextSlot _) Γ.focus (e ▸ hr')
    unfold Subst.under
    rw [Subst.set_ne hne, Subst.set_ne hne]
    obtain ⟨U, hU⟩ := hr'
    exact (hc r ⟨U, hU⟩).set Δ.good (Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot _) _)
      (hθ.view.ok.decl r U hU) _

/-- ⭐**Substituting a formula by `θ` then `κ` is substituting it by `κ` after `θ`.** -/
theorem WFF.subst_comp {Γ : Ctx} (φ : WFF σ Γ) : ∀ {κ θ θ' : Subst σ} {Δ Ω Ω' : Ctx}
    (hθ : θ.OnC Γ Δ) (hκ : κ.OnC Δ Ω) (hθ' : θ'.OnC Γ Ω'), Ω = Ω' → κ.CompOn θ θ' Γ.tree →
    HEq (WFF.subst hκ (WFF.subst hθ φ)) (WFF.subst hθ' φ) := by
  induction φ with
  | atom r =>
      intro κ θ θ' Δ Ω Ω' hθ hκ hθ' eΩ hc
      subst eΩ
      simp only [WFF.subst]
      rw [eq_of_heq (Rel.subst_comp hθ.view hκ.view hθ'.view rfl hc r)]
  | eq s t =>
      intro κ θ θ' Δ Ω Ω' hθ hκ hθ' eΩ hc
      subst eΩ
      simp only [WFF.subst]
      rw [eq_of_heq (Term.subst_comp hθ.view hκ.view hθ'.view rfl hc s),
        eq_of_heq (Term.subst_comp hθ.view hκ.view hθ'.view rfl hc t)]
  | top => intro _ _ _ _ _ _ _ _ _ eΩ _; subst eΩ; rfl
  | bot => intro _ _ _ _ _ _ _ _ _ eΩ _; subst eΩ; rfl
  | and φ ψ i₁ i₂ =>
      intro κ θ θ' Δ Ω Ω' hθ hκ hθ' eΩ hc
      subst eΩ
      simp only [WFF.subst]
      rw [eq_of_heq (i₁ hθ hκ hθ' rfl hc), eq_of_heq (i₂ hθ hκ hθ' rfl hc)]
  | or φ ψ i₁ i₂ =>
      intro κ θ θ' Δ Ω Ω' hθ hκ hθ' eΩ hc
      subst eΩ
      simp only [WFF.subst]
      rw [eq_of_heq (i₁ hθ hκ hθ' rfl hc), eq_of_heq (i₂ hθ hκ hθ' rfl hc)]
  | imp φ ψ i₁ i₂ =>
      intro κ θ θ' Δ Ω Ω' hθ hκ hθ' eΩ hc
      subst eΩ
      simp only [WFF.subst]
      rw [eq_of_heq (i₁ hθ hκ hθ' rfl hc), eq_of_heq (i₂ hθ hκ hθ' rfl hc)]
  | all T hT φ ih =>
      intro κ θ θ' Δ Ω Ω' hθ hκ hθ' eΩ hc
      subst eΩ
      simp only [WFF.subst]
      exact heq_of_eq (WFF.all_congr rfl _ _ (ih _ _ _ rfl (hc.bind hθ T hT)))
  | ex T hT φ ih =>
      intro κ θ θ' Δ Ω Ω' hθ hκ hθ' eΩ hc
      subst eΩ
      simp only [WFF.subst]
      exact heq_of_eq (WFF.ex_congr rfl _ _ (ih _ _ _ rfl (hc.bind hθ T hT)))
  | nu m hm φ ih =>
      intro κ θ θ' Δ Ω Ω' hθ hκ hθ' eΩ hc
      subst eΩ
      simp only [WFF.subst]
      exact heq_of_eq (WFF.nu_congr rfl _ _
        (ih _ _ _ rfl fun r hr => hc r (Tree.hasRoot_add hr)))
  | goto t ha φ ih =>
      intro κ θ θ' Δ Ω Ω' hθ hκ hθ' eΩ hc
      subst eΩ
      simp only [WFF.subst]
      exact heq_of_eq (WFF.goto_congr rfl _ _ (ih _ _ _ rfl hc))
  | opn y hy φ ih =>
      intro κ θ θ' Δ Ω Ω' hθ hκ hθ' eΩ hc
      subst eΩ
      have ew : (κ.at (θ.at y).wIdx).wIdx = (θ'.at y).wIdx := hy.elim fun _ hX =>
        (hc.at ((View.good _).wit' hX).1).wIdx (hθ.view.ok.fitsW (View.good _) Δ.good hX)
      simp only [WFF.subst]
      exact heq_of_eq (WFF.opn_congr ew _ _ (ih _ _ _ (Ctx.openW_congr ew _ _)
        fun r hr => hc r (Tree.hasRoot_openW hr)))

/-! ## Weakening after substituting -/

/-- An entry's term, moved by a map fixing its tree, is the entry's term there. -/
theorem SubE.move_toTerm {W W' : View} {ρ : Pos → Pos} (M : W.Moves ρ W' (fun r => r.name))
    (fix : ∀ p, W.tree.Has p → ρ p = p) {e : SubE σ} (he : e.Fits W.tree W.focus .base)
    (he' : e.Fits W'.tree W'.focus .base) : Term.move M (e.toTerm he) = e.toTerm he' := by
  cases e with
  | ren w => exact Term.var_congr (Addr.move_fix fix (W.good.ref he.2).1) _ _
  | tm V U t f ν =>
      exact eq_of_heq ((Term.move_cast_heq M _ _).trans ((Term.move_move ⟨he.focus, he.moves⟩
        M ⟨he'.focus, he'.moves⟩ rfl (fun p hp => fix _ (he.moves.has hp)) (fun _ _ => rfl)
        t).trans (Term.cast_heq _ _).symm))
  | body z V U t f ν =>
      exact eq_of_heq ((Term.move_cast_heq M _ _).trans ((Term.move_move ⟨he.1.focus, he.1.moves⟩
        M ⟨he'.1.focus, he'.1.moves⟩ rfl (fun p hp => fix _ (he.1.moves.has hp)) (fun _ _ => rfl)
        t).trans (Term.cast_heq _ _).symm))
  | hide => exact he.elim

mutual
  theorem Func.move_subst_id {θ : Subst σ} :
      ∀ {V W W' W'' : View} {ρ : Pos → Pos} (M : W.Moves ρ W' (fun r => r.name))
        (h : θ.On V W) (h' : θ.On V W''), W' = W'' → (∀ p, W.tree.Has p → ρ p = p) →
        ∀ {n : ℕ} (g : Func σ V n), HEq (Func.move M (Func.subst h g)) (Func.subst h' g)
    | _, _, _, _, _, _, _, _, eW, _, _, .F _ => by subst eW; rfl
    | _, _, _, _, _, M, h, h', eW, fix, _, .eval g t => by
        subst eW
        have k₁ := eq_of_heq (Func.move_subst_id M h h' rfl fix g)
        have k₂ := eq_of_heq (Term.move_subst_id M h h' rfl fix t)
        simp only [Func.move, Func.subst]
        rw [k₁, k₂]

  /-- ⭐**Weakening a substituted term is substituting into the larger view.** -/
  theorem Term.move_subst_id {θ : Subst σ} :
      ∀ {V W W' W'' : View} {ρ : Pos → Pos} (M : W.Moves ρ W' (fun r => r.name))
        (h : θ.On V W) (h' : θ.On V W''), W' = W'' → (∀ p, W.tree.Has p → ρ p = p) →
        ∀ {T : Ty} (t : Term σ V T), HEq (Term.move M (Term.subst h t)) (Term.subst h' t)
    | _, _, _, _, _, M, h, h', eW, fix, _, .var v hv => by
        subst eW
        exact heq_of_eq (SubE.move_toTerm M fix _ _)
    | _, _, _, _, _, M, h, h', eW, fix, _, .func g => by
        subst eW
        have k := eq_of_heq (Func.move_subst_id M h h' rfl fix g)
        simp only [Term.move, Term.subst]
        rw [k]
    | _, _, _, _, _, _, _, _, eW, _, _, .unit => by subst eW; rfl
    | V, _, _, _, _, M, h, h', eW, fix, _, .pair t s => by
        subst eW
        have fixV : ∀ p, V.tree.Has p → _ := fun p hp => fix p (h.ok.sk.has p hp)
        exact Term.pair_heq (Ty.move_fix fixV (Term.suppTy t)) (Ty.move_fix fixV (Term.suppTy s))
          (Term.move_subst_id M h h' rfl fix t) (Term.move_subst_id M h h' rfl fix s)
    | V, W, W', _, ρ, M, h, h', eW, fix, _, .nutm t => by
        subst eW
        have hc : W'.c = W.c := h'.c.trans h.c.symm
        have fix' : ∀ p, W.child.tree.Has p → upd ρ W.c W'.c p = p := fun p hp => by
          rw [hc]
          exact fix_add fix W.c true p hp
        refine (Term.move_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.nutm_heq ?_ (Term.move_subst_id M.child h.child h'.child rfl fix' t)).trans
            (Term.cast_heq _ _).symm))
        exact Ty.move_fix (fun p hp => fix' p (h.child.ok.sk.has p hp)) (Term.suppTy t)
    | V, W, _, _, ρ, M, h, h', eW, fix, _, .atm t ha u => by
        subst eW
        have et : ρ t = t := fix t (h.arrow ha).has.2
        simp only [Term.subst, Term.move]
        exact Term.atm_heq et
          (Ty.move_fix (fun p hp => fix p (h.ok.sk.has p hp)) (Term.suppTy (V := V.at t _) u)) _ _
          (Term.move_subst_id (V := V.at t ha.has.2) (W := W.at t (h.arrow ha).has.2) _ _ _
            (View.at_congr et _ _) fix u)
    | V, W, W', _, ρ, M, h, h', eW, fix, _, .diatm x hx hA u => by
        subst eW
        have hc : W'.c = W.c := h'.c.trans h.c.symm
        have fix' : ∀ p, W.child.tree.Has p → upd ρ W.c W'.c p = p := fun p hp => by
          rw [hc]
          exact fix_add fix W.c true p hp
        have ex : ((θ.at x).held).move ρ (fun r => r.name) = (θ.at x).held :=
          (h.held hx).elim fun _ hX => Addr.move_fix fix (W.good.ref hX.2).1
        refine (Term.move_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.diatm_heq ex ?_ _ _ _ _
            (Term.move_subst_id _ _ _ (View.diaBody_congr ex _ _)
              (fun p hp => fix' p (Tree.has_openW (L := W.child.tree)
                (y := W.contC (θ.at x).held) hp)) u)).trans
            (Term.cast_heq _ _).symm))
        exact Ty.move_fix (fun p hp => fix' p (h.child.ok.sk.has p hp))
          (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u))
end

theorem Rel.move_subst_id {θ : Subst σ} :
    ∀ {V W W' W'' : View} {ρ : Pos → Pos} (M : W.Moves ρ W' (fun r => r.name))
      (h : θ.On V W) (h' : θ.On V W''), W' = W'' → (∀ p, W.tree.Has p → ρ p = p) →
      ∀ {n : ℕ} (r : Rel σ V n), HEq (Rel.move M (Rel.subst h r)) (Rel.subst h' r)
  | _, _, _, _, _, _, _, _, eW, _, _, .R _ => by subst eW; rfl
  | _, _, _, _, _, M, h, h', eW, fix, _, .eval r t => by
      subst eW
      have k₁ := eq_of_heq (Rel.move_subst_id M h h' rfl fix r)
      have k₂ := eq_of_heq (Term.move_subst_id M h h' rfl fix t)
      simp only [Rel.move, Rel.subst]
      rw [k₁, k₂]

/-- ⭐**Weakening a substituted formula is substituting into the larger context.** -/
theorem WFF.move_subst_id :
    ∀ {Γ Δ Δ' Δ'' : Ctx} {θ θ' : Subst σ} {ρ : Pos → Pos} (M : Δ.Moves ρ Δ' (fun r => r.name))
      (h : θ.OnC Γ Δ) (h' : θ'.OnC Γ Δ''), θ = θ' → Δ' = Δ'' → (∀ p, Δ.tree.Has p → ρ p = p) →
      ∀ φ : WFF σ Γ, HEq ((WFF.subst h φ).move M) (WFF.subst h' φ)
  | _, _, _, _, _, _, _, M, h, h', eθ, eΔ, fix, .atom r => by
      subst eθ eΔ
      simp only [WFF.subst, WFF.move]
      rw [eq_of_heq (Rel.move_subst_id M.view h.view h'.view rfl fix r)]
  | _, _, _, _, _, _, _, M, h, h', eθ, eΔ, fix, .eq s t => by
      subst eθ eΔ
      simp only [WFF.subst, WFF.move]
      rw [eq_of_heq (Term.move_subst_id M.view h.view h'.view rfl fix s),
        eq_of_heq (Term.move_subst_id M.view h.view h'.view rfl fix t)]
  | _, _, _, _, _, _, _, _, _, _, eθ, eΔ, _, .top => by subst eθ eΔ; rfl
  | _, _, _, _, _, _, _, _, _, _, eθ, eΔ, _, .bot => by subst eθ eΔ; rfl
  | _, _, _, _, _, _, _, M, h, h', eθ, eΔ, fix, .and φ ψ => by
      subst eθ eΔ
      simp only [WFF.subst, WFF.move]
      rw [eq_of_heq (WFF.move_subst_id M h h' rfl rfl fix φ),
        eq_of_heq (WFF.move_subst_id M h h' rfl rfl fix ψ)]
  | _, _, _, _, _, _, _, M, h, h', eθ, eΔ, fix, .or φ ψ => by
      subst eθ eΔ
      simp only [WFF.subst, WFF.move]
      rw [eq_of_heq (WFF.move_subst_id M h h' rfl rfl fix φ),
        eq_of_heq (WFF.move_subst_id M h h' rfl rfl fix ψ)]
  | _, _, _, _, _, _, _, M, h, h', eθ, eΔ, fix, .imp φ ψ => by
      subst eθ eΔ
      simp only [WFF.subst, WFF.move]
      rw [eq_of_heq (WFF.move_subst_id M h h' rfl rfl fix φ),
        eq_of_heq (WFF.move_subst_id M h h' rfl rfl fix ψ)]
  | Γ, Δ, _, _, θ, _, ρ, M, h, h', eθ, eΔ, fix, .all T hT φ => by
      subst eθ eΔ
      have eT : T.move ρ (fun r => r.name) = T :=
        Ty.move_fix (fun p hp => fix p (h.view.ok.sk.has p hp)) (hT.supp Γ.good Γ.here)
      simp only [WFF.subst, WFF.move]
      refine heq_of_eq (WFF.all_congr eT _ _ (WFF.move_subst_id _ _ _ ?_
        (Ctx.bind_congr eT _ _) (fun p hp => fix p ((Tree.sk_modify (Layer.bindF Δ.sd T)
          (fun _ => rfl) Δ.tree Δ.focus).2.has p hp)) φ))
      unfold Subst.under
      rw [M.sd]
  | Γ, Δ, _, _, θ, _, ρ, M, h, h', eθ, eΔ, fix, .ex T hT φ => by
      subst eθ eΔ
      have eT : T.move ρ (fun r => r.name) = T :=
        Ty.move_fix (fun p hp => fix p (h.view.ok.sk.has p hp)) (hT.supp Γ.good Γ.here)
      simp only [WFF.subst, WFF.move]
      refine heq_of_eq (WFF.ex_congr eT _ _ (WFF.move_subst_id _ _ _ ?_
        (Ctx.bind_congr eT _ _) (fun p hp => fix p ((Tree.sk_modify (Layer.bindF Δ.sd T)
          (fun _ => rfl) Δ.tree Δ.focus).2.has p hp)) φ))
      unfold Subst.under
      rw [M.sd]
  | Γ, Δ, Δ', _, θ, _, ρ, M, h, h', eθ, eΔ, fix, .nu m hm φ => by
      subst eθ eΔ
      have em : ρ m = m := fix m (h.view.ok.sk.has m hm)
      have hc : Δ'.newAt (ρ m) = Δ.newAt m := by
        rw [em]
        change Δ'.bd :: m = Δ.bd :: m
        rw [h'.view.bd, h.view.bd]
      simp only [WFF.subst, WFF.move]
      exact heq_of_eq (WFF.nu_congr em _ _ (WFF.move_subst_id _ _ _ rfl
        (Ctx.nu_congr em _ _) (fun p hp => by rw [hc]; exact fix_add fix _ false p hp) φ))
  | Γ, Δ, _, _, θ, _, ρ, M, h, h', eθ, eΔ, fix, .goto t ha φ => by
      subst eθ eΔ
      have et : ρ t = t := fix t (h.view.arrow ha).has.2
      simp only [WFF.subst, WFF.move]
      exact heq_of_eq (WFF.goto_congr et _ _ (WFF.move_subst_id (Γ := Γ.goto t ha)
        (Δ := Δ.goto t (h.view.arrow ha)) _ _ _ rfl
        (Ctx.goto_congr et _ _) fix φ))
  | Γ, Δ, _, _, θ, _, ρ, M, h, h', eθ, eΔ, fix, .opn y hy φ => by
      subst eθ eΔ
      have ew : (θ.wit y).move ρ (fun r => r.name) = θ.wit y :=
        (h.view.wit hy).elim fun _ hX => Addr.move_fix fix (Δ.good.wit' hX).1
      simp only [WFF.subst, WFF.move]
      exact heq_of_eq (WFF.opn_congr ew _ _ (WFF.move_subst_id _ _ _ rfl
        (Ctx.openW_congr ew _ _) (fun p hp => fix p (Tree.has_openW hp)) φ))

/-! ## A binder instantiated after a substitution under it -/

theorem SubE.comp_id (e : SubE σ) : SubE.Comp Subst.id e e := by
  cases e with
  | ren w => exact (Subst.at_id w).symm
  | tm V U t f ν => exact ⟨rfl, fun _ _ => rfl⟩
  | body z V U t f ν => exact ⟨rfl, fun _ _ => rfl, Subst.at_id z⟩
  | hide => rfl

/-- ⭐**The slot sent to an entry** that fits the focus. -/
theorem Subst.OnC.set {θ : Subst σ} {Γ Δ : Ctx} (h : θ.OnC Γ Δ) {T : Ty} {hT : Γ.toView.WfTy T}
    {e : SubE σ} (he : e.Fits Δ.tree Δ.focus T) :
    (θ.set ⟨Γ.focus, .bnd Γ.sd⟩ e).OnC (Γ.bind T hT) Δ := by
  refine ⟨⟨h.view.focus, h.view.bd, ?_⟩⟩
  rw [h.view.focus] at he
  exact h.view.ok.setSlot Γ.good Γ.here (Tree.slotsBelow_nextSlot _) he

/-- ⭐**The binder equation**: instantiating after substituting under the binder is substituting
    with the slot sent to the entry. -/
theorem WFF.subst_instE {θ : Subst σ} {Γ Δ Ω : Ctx} (h : θ.OnC Γ Δ) {T : Ty}
    {hT : Γ.toView.WfTy T} {hT' : Δ.toView.WfTy T} {e : SubE σ}
    (hk : (Subst.inst Δ e).OnC (Δ.bind T hT') Ω)
    (hk' : (θ.set ⟨Γ.focus, .bnd Γ.sd⟩ e).OnC (Γ.bind T hT) Ω) (φ : WFF σ (Γ.bind T hT)) :
    WFF.subst hk (WFF.subst (h.bind T hT hT') φ) = WFF.subst hk' φ := by
  refine eq_of_heq (WFF.subst_comp φ _ _ _ rfl fun r hr => ?_)
  rcases Ctx.hasRoot_bind hr with rfl | hr'
  · unfold Subst.under Subst.inst
    rw [Subst.set_self, Subst.set_self, h.view.focus]
    exact (Subst.set_self _ _ _).symm
  · have hne : r ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := fun e => Tree.not_hasRoot_slot
      (Tree.slotsBelow_nextSlot _) Γ.focus (e ▸ hr')
    unfold Subst.under Subst.inst
    rw [Subst.set_ne hne, Subst.set_ne hne]
    obtain ⟨U, hU⟩ := hr'
    exact (SubE.comp_id _).set Δ.good (Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot _) _)
      (h.view.ok.decl r U hU) _

end V14
