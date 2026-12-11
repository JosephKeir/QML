import QML.QML_v14_TermT

/-!
# QML v14 — related substitutions, for Leibniz

As V13's `QML_v13_LeibRel`, without the walk: a fact about two entries at the position `p` of the
target's tree is proved at the target refocused there (`Ctx.atP`, V13's `Ctx.lone`).

* Entries read as terms through their steps: `SubE.toTermT_pair`, `toTermT_at`, `toTermT_app` (a
  `ν`-object's value one move away), weakening (`toTermT_move_id`).
* ⭐`EqFact`: `≡` between two entries' terms at a position; its components (`∧`-elimination),
  `ν`'s values (`ν`-elimination) and `@t`'s body (`goto`-elimination).
* `EntRel`: entries with the same terms, or with their `≡` among the facts; `SubstRel`: related
  entries at every declared root and every opened content; ⭐`addrFact`: a fact at every address.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Refocusing -/

/-- ⭐**The context refocused** at a position of its tree. -/
def Ctx.atP (Δ : Ctx) (p : Pos) (hp : Δ.tree.Has p) : Ctx := ⟨Δ.toView.at p hp, Δ.thawed⟩

theorem Ctx.atP_self (Δ : Ctx) : Δ.atP Δ.focus Δ.here = Δ := rfl

theorem Ctx.atP_congr {Δ : Ctx} {p p' : Pos} (e : p = p') (hp : Δ.tree.Has p)
    (hp' : Δ.tree.Has p') : Δ.atP p hp = Δ.atP p' hp' := by
  subst e
  rfl

/-! ## `ν`'s graft from a term's own branch -/

/-- ⭐**A term's own branch sent to `l`**, one move from the focus. -/
theorem View.graftMoves (V : View) {l : Pos} (ha : V.tree.Arrow V.focus l) :
    V.child.Moves (upd (fun q => q) V.c l) V (fun r => r.name) :=
  ⟨(upd_ne (ρ := fun q => q) (b := l) (V.ne_newAt V.here V.focus)).symm,
    (Tree.Moves.of_le (Tree.Le.refl V.tree)).graft V.good V.here ha (fun e => by cases e)⟩

theorem Ty.inst_c_move {V : View} {B : Ty} (hB : B.Supp V.tree.Has V.tree.HasRoot 1) (l : Pos) :
    (B.inst 0 V.c).move (upd (fun q => q) V.c l) (fun r => r.name) = B.inst 0 l := by
  rw [Ty.inst_move, upd_self, Ty.move_fix (fun q hq => upd_ne (V.ne_newAt hq V.focus)) hB]

/-- `ν.B`'s value one move away is well formed. -/
theorem Tree.WfTy.inst_arrow {V : View} {B : Ty} (h : V.tree.WfTy V.focus (.nu B)) {l : Pos}
    (ha : V.tree.Arrow V.focus l) : V.tree.WfTy V.focus (B.inst 0 l) := by
  have := (V.graftMoves ha).wfTy (h.nu_inv V.bd (V.good.freshB (Nat.le_refl _)) true)
  rwa [Ty.inst_c_move (show B.Supp _ _ 1 from h.supp V.good V.here)] at this

/-- `◇A`'s content one move away is well formed there. -/
theorem Tree.WfTy.inst_arrow_dia {V : View} {A : Ty} (h : V.tree.WfTy V.focus (.dia A))
    {u : Pos} (ha : V.tree.Arrow V.focus u) : V.tree.WfTy u (A.inst 0 u) := by
  have M : (V.child.at V.c V.child_has_c).Moves (upd (fun q => q) V.c u) (V.at u ha.has.2)
      (fun r => r.name) := ⟨(upd_self _ _ _).symm, (V.graftMoves ha).tree⟩
  have := M.wfTy (h.dia_inv V.bd (V.good.freshB (Nat.le_refl _)) true)
  rwa [Ty.inst_c_move (show A.Supp _ _ 1 from h.supp V.good V.here)] at this

/-- ⭐**A typed address's type is well formed** where the address lives. -/
theorem Tree.Good.wfTy_ref {L : Tree} {bd : ℕ} (hg : L.Good bd) :
    ∀ {v : Addr} {T : Ty}, L.Ref v T → L.WfTy v.pos.toPos T
  | .root r, T, h => hg.wf r T h
  | .step _ .fst, _, ⟨_, h⟩ => (hg.wfTy_ref h).prod_inv.1
  | .step _ .snd, _, ⟨_, h⟩ => (hg.wfTy_ref h).prod_inv.2
  | .step v (.app (.free l)), _, ⟨_, h, ha, e⟩ => by
      subst e
      have hw := hg.wfTy_ref h
      change L.WfTy v.pos.toPos _
      cases hp : v.pos with
      | free q =>
          rw [hp] at ha hw
          exact Tree.WfTy.inst_arrow (V := ⟨L, bd, q, hg, (show L.Arrow q l from ha).has.1⟩) hw ha
      | bnd _ => rw [hp] at ha; exact ha.elim
  | .step _ (.app (.bnd _)), _, h => h.elim
  | .step v (.at (.free t)), A, h => (hg.wfTy_ref (v := v) (T := .at (.free t) A) h).at_inv.2
  | .step v (.at (.bnd i)), A, h =>
      (hg.wfTy_ref (v := v) (T := .at (.bnd i) A) h).not_at_bnd.elim
  | .step v (.dia (.free u)), _, ⟨_, h, ha, e, _⟩ => by
      subst e
      have hw := hg.wfTy_ref h
      cases hp : v.pos with
      | free q =>
          rw [hp] at ha hw
          exact Tree.WfTy.inst_arrow_dia (V := ⟨L, bd, q, hg, (show L.Arrow q u from ha).has.1⟩)
            hw ha
      | bnd _ => rw [hp] at ha; exact ha.elim
  | .step _ (.dia (.bnd _)), _, h => h.elim

/-! ## Entries read through their steps -/

namespace SubE

/-- ⭐**A fitting entry's type is well formed** at the position. -/
theorem Fits.wfTy {e : SubE σ} {L : Tree} {p : Pos} {T : Ty} {bd : ℕ} (hg : L.Good bd)
    (h : e.Fits L p T) : L.WfTy p T := by
  cases e with
  | ren w =>
      have := hg.wfTy_ref h.2
      rwa [h.1] at this
  | tm V U t f ν =>
      have := (Term.wfTy t).move h.moves V.good hg V.here
      rwa [← h.focus, h.ty] at this
  | body z V U t f ν =>
      have := (Term.wfTy t).move h.1.moves V.good hg V.here
      rwa [← h.1.focus, h.1.ty] at this
  | hide => exact h.elim

/-- A pair's entry, read as a term, is the pair of its components'. -/
theorem toTermT_pair (e : SubE σ) {W : View} {A B : Ty} (h : e.Fits W.tree W.focus (.prod A B))
    (hT : W.tree.WfTy W.focus (.prod A B)) :
    e.toTermT h hT = .pair ((e.proj .fst).toTermT h.fst hT.prod_inv.1)
      ((e.proj .snd).toTermT h.snd hT.prod_inv.2) := by
  cases e with
  | ren w =>
      simp only [SubE.toTermT, SubE.proj]
      rw [Term.eta]
  | tm V U t f ν =>
      cases t
      case pair a b =>
        obtain ⟨rfl, rfl⟩ := Ty.prod.inj h.ty
        rfl
      all_goals exact absurd h.ty (fun e => by cases e)
  | body z V U t f ν =>
      cases t
      case pair a b =>
        obtain ⟨rfl, rfl⟩ := Ty.prod.inj h.1.ty
        rfl
      all_goals exact absurd h.1.ty (fun e => by cases e)
  | hide => exact h.elim

/-- An entry of `@t A`, read as a term, is `@t`'s introduction of its body's. -/
theorem toTermT_at (e : SubE σ) {W : View} {t : Pos} {A : Ty}
    (h : e.Fits W.tree W.focus (.at (.free t) A)) (hT : W.tree.WfTy W.focus (.at (.free t) A)) :
    e.toTermT h hT = .atm t hT.at_inv.1
      ((e.proj (.at (.free t))).toTermT (W := W.at t hT.at_inv.1.has.2) h.at hT.at_inv.2) := by
  cases e with
  | ren w =>
      simp only [SubE.toTermT, SubE.proj]
      rw [Term.eta]
  | tm V U u f ν =>
      cases u
      case atm t₀ ha u =>
        obtain ⟨et, rfl⟩ := Ty.at.inj h.ty
        cases et
        rfl
      all_goals exact absurd h.ty (fun e => by cases e)
  | body z V U u f ν =>
      cases u
      case atm t₀ ha u =>
        obtain ⟨et, rfl⟩ := Ty.at.inj h.1.ty
        cases et
        rfl
      all_goals exact absurd h.1.ty (fun e => by cases e)
  | hide => exact h.elim

/-- ⭐**An entry read in a larger tree**, the focus kept: the same term, weakened. -/
theorem toTermT_move_id (e : SubE σ) {W W' : View} {T : Ty}
    (M : W.Moves (fun p => p) W' (fun r => r.name))
    (h : e.Fits W.tree W.focus T) (hT : W.tree.WfTy W.focus T)
    (h' : e.Fits W'.tree W'.focus T) (hT' : W'.tree.WfTy W'.focus T) :
    HEq (Term.move M (e.toTermT h hT)) (e.toTermT h' hT') := by
  cases e with
  | ren w =>
      exact (Term.move_eta T M w h hT (M.ty h) (M.wfTy hT)).trans
        (Term.eta_heq (Ty.move_id T) (Addr.move_id w) _ _ _ _)
  | tm V U t f ν =>
      exact (Term.move_cast_heq _ _ _).trans ((Term.move_move
        (⟨h.focus, h.moves⟩ : V.Moves (posOf f) W ν) M
        (⟨h'.focus, h'.moves⟩ : V.Moves (posOf f) W' ν) rfl (fun _ _ => rfl) (fun _ _ => rfl)
        t).trans (Term.cast_heq _ _).symm)
  | body z V U t f ν =>
      exact (Term.move_cast_heq _ _ _).trans ((Term.move_move
        (⟨h.1.focus, h.1.moves⟩ : V.Moves (posOf f) W ν) M
        (⟨h'.1.focus, h'.1.moves⟩ : V.Moves (posOf f) W' ν) rfl (fun _ _ => rfl)
        (fun _ _ => rfl) t).trans (Term.cast_heq _ _).symm)
  | hide => exact h.elim

end SubE

/-- An η-expansion of `ν.B`, at its own branch: the η-expansion of its value there. -/
theorem Term.eta_nuBody {V : View} {B : Ty} (w : Addr) (h : V.Ty w (.nu B))
    (hT : V.tree.WfTy V.focus (.nu B)) :
    HEq (Term.eta (σ := σ) (.nu B) w h hT).nuBody
      (Term.eta (σ := σ) (B.inst 0 V.c) (V := V.child) (.step w (.app (.free V.c)))
        (View.ty_app h) (hT.nu_inv V.bd (V.good.freshB (Nat.le_refl _)) true)) := by
  rw [Term.eta]
  refine (Term.nuBody_heq (Ty.abst_inst (V.not_has_bd V.focus) 0 B (V.good.ref h.2).2).symm
    (Term.nu_cast_heq _ _)).trans ?_
  simp only [Term.nuBody]
  exact Term.cast_heq _ _

namespace SubE

/-- A `ν`-object's term entry, read at its own branch and moved one move away. -/
theorem tmTermT_app {V₀ V W : View} {B₁ : Ty} (t₁ : Term σ V₀.child B₁) {f : Pos → WRef}
    {ν : Root → Name} {B : Ty} {l : Pos}
    (h : TmFits V.tree V.focus V₀ (.nu (B₁.abst 0 V₀.c)) f ν (.nu B))
    (M : V.child.Moves (upd (fun q => q) V.c l) W (fun r => r.name))
    (h' : TmFits W.tree W.focus V₀.child B₁ (updW f V₀.c (.free l)) ν (B.inst 0 l)) :
    HEq (Term.move M (h.ty ▸ Term.move (⟨h.focus, h.moves⟩ : V₀.Moves (posOf f) V ν)
        (Term.nutm t₁) : Term σ V (.nu B)).nuBody)
      (h'.ty ▸ Term.move (⟨h'.focus, h'.moves⟩ :
        V₀.child.Moves (posOf (updW f V₀.c (.free l))) W ν) t₁ : Term σ W (B.inst 0 l)) := by
  have M₀ : V₀.Moves (posOf f) V ν := ⟨h.focus, h.moves⟩
  have eB := (Ty.nu.inj h.ty).symm
  have hc : ¬ V.tree.Has V.c := V.not_has_bd V.focus
  have eT : B.inst 0 V.c = B₁.move (upd (posOf f) V₀.c V.c) ν := by
    rw [eB, ← M₀.close (Term.suppTy t₁), Ty.inst_abst]
  refine (Term.move_heq M eT (t' := Term.move M₀.child t₁)
    ((Term.nuBody_heq eB (Term.cast_heq _ _)).trans ((Term.nuBody_move M₀ _).trans
      (Term.move_heq M₀.child (Ty.inst_abst 0 V₀.c _) (t := (Term.nutm t₁).nuBody) (t' := t₁)
        (Term.cast_heq _ _))))).trans ?_
  refine (Term.move_move M₀.child M (⟨h'.focus, h'.moves⟩ :
    V₀.child.Moves (posOf (updW f V₀.c (.free l))) W ν) rfl (fun p hp => ?_)
    (fun _ _ => rfl) t₁).trans (Term.cast_heq _ _).symm
  rw [posOf_updW]
  exact upd_comp (ρ' := fun q => q) (fun _ hq => h.moves.has hq) hc (fun _ _ => rfl) true p hp

/-- ⭐**A `ν`-object's value one move away**: the entry's term at its own branch, the branch sent
    to `l`, is the value's entry's term. -/
theorem toTermT_app (e : SubE σ) {V W : View} {B : Ty} {l : Pos}
    (h : e.Fits V.tree V.focus (.nu B)) (hT : V.tree.WfTy V.focus (.nu B))
    (M : V.child.Moves (upd (fun q => q) V.c l) W (fun r => r.name))
    (h' : (e.proj (.app (.free l))).Fits W.tree W.focus (B.inst 0 l))
    (hT' : W.tree.WfTy W.focus (B.inst 0 l)) :
    HEq (Term.move M (e.toTermT h hT).nuBody) ((e.proj (.app (.free l))).toTermT h' hT') := by
  have hfix : ∀ q, V.tree.Has q → upd (fun q => q) V.c l q = q := fun q hq =>
    upd_ne (V.ne_newAt hq V.focus)
  cases e with
  | ren w =>
      have hs := V.good.ref h.2
      have eT : (B.inst 0 V.c).move (upd (fun q => q) V.c l) (fun r => r.name) = B.inst 0 l := by
        rw [Ty.inst_move, upd_self, Ty.move_fix hfix (show B.Supp _ _ 1 from hs.2)]
      have ew : (Addr.step w (.app (.free V.c))).move (upd (fun q => q) V.c l) (fun r => r.name) =
          .step w (.app (.free l)) := by
        simp only [Addr.move, Step.move, WRef.move, upd_self]
        rw [Addr.move_fix hfix hs.1]
      have hB := hT.nu_inv V.bd (V.good.freshB (Nat.le_refl _)) true
      exact (Term.move_heq M rfl (Term.eta_nuBody w h hT)).trans
        ((Term.move_eta _ M _ _ hB (M.ty (View.ty_app h)) (M.wfTy hB)).trans
          (Term.eta_heq eT ew _ _ _ _))
  | tm V₀ U t f ν =>
      cases t
      case nutm t₁ => exact tmTermT_app t₁ h M h'
      all_goals exact absurd h.ty (fun e => by cases e)
  | body z V₀ U t f ν =>
      cases t
      case nutm t₁ => exact tmTermT_app t₁ h.1 M h'
      all_goals exact absurd h.1.ty (fun e => by cases e)
  | hide => exact h.elim

end SubE

/-! ## Supplies -/

/-- More hypotheses. -/
def Supply.lift {E H H' : List (Hyp σ)} {Δ : Ctx} (S : Supply E Δ H) (hs : ∀ x ∈ H, x ∈ H') :
    Supply E Δ H' := fun i x hi hx => (S i x hi hx).addHyps hs

/-- ⭐**A supply in a larger tree.** -/
def Supply.mono {E H : List (Hyp σ)} {Δ Δ' : Ctx} (S : Supply E Δ H) (hle : Δ.In Δ')
    (hE : HypsIn E Δ) (hin : HypsIn H Δ) : Supply E Δ' H := fun i x hi hx' =>
  have hx := hE x (List.mem_of_getElem? hi)
  Proof.cast (by
      unfold WFF.wk
      exact eq_of_heq (WFF.move_move _ _ _ rfl (fun _ _ => rfl) (fun _ _ => rfl) _))
    (.use (Γ := x.1.on Δ hx) (Γ' := x.1.on Δ' hx') ⟨hle.tree, rfl, hle.sd⟩
      (fun y hy => ⟨(hin y hy).tree, (hin y hy).sd⟩) (Proof.supply fun _ h => h) (S i x hi hx))

theorem HypsIn.mono {E : List (Hyp σ)} {Δ Δ' : Ctx} (h : HypsIn E Δ) (hle : Δ.In Δ') :
    HypsIn E Δ' := fun x hx => (h x hx).trans hle

/-! ## Facts -/

/-- ⭐**A fact**: `≡` between two entries' terms at the position `p` of the target's tree, at the
    target refocused there. -/
def EqFact (H : List (Hyp σ)) (Δ : Ctx) (p : Pos) (U : Ty) (e₁ e₂ : SubE σ) : Type :=
  ∀ (hp : Δ.tree.Has p) (h₁ : e₁.Fits Δ.tree p U) (h₂ : e₂.Fits Δ.tree p U)
    (hU : Δ.tree.WfTy p U),
    Proof σ (Δ.atP p hp) H
      (WFF.eqH U (e₁.toTermT (W := (Δ.atP p hp).toView) h₁ hU) (e₂.toTermT h₂ hU))

namespace EqFact

variable {H : List (Hyp σ)} {Δ : Ctx} {p : Pos} {e₁ e₂ : SubE σ}

/-- The first components: `∧`-elimination. -/
def fst {A B : Ty} (F : EqFact H Δ p (.prod A B) e₁ e₂) (k₁ : e₁.Fits Δ.tree p (.prod A B))
    (k₂ : e₂.Fits Δ.tree p (.prod A B)) (kU : Δ.tree.WfTy p (.prod A B)) :
    EqFact H Δ p A (e₁.proj .fst) (e₂.proj .fst) := fun hp _ _ _ =>
  Proof.and_elim1 (ψ := WFF.eqH B ((e₁.proj .snd).toTermT (W := (Δ.atP p hp).toView) k₁.snd
      kU.prod_inv.2) ((e₂.proj .snd).toTermT k₂.snd kU.prod_inv.2))
    (Proof.cast (by rw [SubE.toTermT_pair e₁ k₁ kU, SubE.toTermT_pair e₂ k₂ kU, WFF.eqH])
      (F hp k₁ k₂ kU))

/-- The second components: `∧`-elimination. -/
def snd {A B : Ty} (F : EqFact H Δ p (.prod A B) e₁ e₂) (k₁ : e₁.Fits Δ.tree p (.prod A B))
    (k₂ : e₂.Fits Δ.tree p (.prod A B)) (kU : Δ.tree.WfTy p (.prod A B)) :
    EqFact H Δ p B (e₁.proj .snd) (e₂.proj .snd) := fun hp _ _ _ =>
  Proof.and_elim2 (φ := WFF.eqH A ((e₁.proj .fst).toTermT (W := (Δ.atP p hp).toView) k₁.fst
      kU.prod_inv.1) ((e₂.proj .fst).toTermT k₂.fst kU.prod_inv.1))
    (Proof.cast (by rw [SubE.toTermT_pair e₁ k₁ kU, SubE.toTermT_pair e₂ k₂ kU, WFF.eqH])
      (F hp k₁ k₂ kU))

/-- ⭐**`@t`'s bodies**: `goto`-elimination. -/
def «at» {t : Pos} {A : Ty} (F : EqFact H Δ p (.at (.free t) A) e₁ e₂)
    (k₁ : e₁.Fits Δ.tree p (.at (.free t) A)) (k₂ : e₂.Fits Δ.tree p (.at (.free t) A))
    (kU : Δ.tree.WfTy p (.at (.free t) A)) :
    EqFact H Δ t A (e₁.proj (.at (.free t))) (e₂.proj (.at (.free t))) := fun _ _ _ _ =>
  have hp := kU.at_inv.1.has.1
  Proof.goto_elim (Γ := Δ.atP p hp) (t := t) (ha := kU.at_inv.1)
    (φ := WFF.eqH A ((e₁.proj (.at (.free t))).toTermT (W := (Δ.toView.at p hp).at t _) k₁.at
      kU.at_inv.2) ((e₂.proj (.at (.free t))).toTermT k₂.at kU.at_inv.2))
    (Proof.cast (by rw [SubE.toTermT_at e₁ k₁ kU, SubE.toTermT_at e₂ k₂ kU, WFF.eqH])
      (F hp k₁ k₂ kU))

/-- ⭐**`ν`'s values one move away**: `ν`-elimination, the new branch sent to `l`. -/
def app {B : Ty} {l : Pos} (F : EqFact H Δ p (.nu B) e₁ e₂) (k₁ : e₁.Fits Δ.tree p (.nu B))
    (k₂ : e₂.Fits Δ.tree p (.nu B)) (kU : Δ.tree.WfTy p (.nu B)) (ha : Δ.tree.Arrow p l) :
    EqFact H Δ p (B.inst 0 l) (e₁.proj (.app (.free l))) (e₂.proj (.app (.free l))) :=
  fun hp h₁ h₂ hU =>
    have P := Proof.nu_elim ha (φ := WFF.eqH (B.inst 0 (Δ.atP p hp).toView.c)
      (Term.wkTo (V := (Δ.atP p hp).toView.child) (W := ((Δ.atP p hp).nu p hp).toView) rfl
        (Tree.le_add_thaw _ _) (e₁.toTermT k₁ kU).nuBody)
      (Term.wkTo (V := (Δ.atP p hp).toView.child) (W := ((Δ.atP p hp).nu p hp).toView) rfl
        (Tree.le_add_thaw _ _) (e₂.toTermT k₂ kU).nuBody))
      (Proof.cast (by rw [WFF.eqH]; rfl) (F hp k₁ k₂ kU))
    have M := (Δ.atP p hp).toView.graftMoves (l := l) ha
    have side : ∀ (e : SubE σ) (k : e.Fits Δ.tree p (.nu B))
        (h : (e.proj (.app (.free l))).Fits Δ.tree p (B.inst 0 l)),
        HEq (Term.move ((Δ.atP p hp).nuE p hp ha).view
            (Term.wkTo (V := (Δ.atP p hp).toView.child) (W := ((Δ.atP p hp).nu p hp).toView) rfl
              (Tree.le_add_thaw _ _) (e.toTermT k kU).nuBody))
          ((e.proj (.app (.free l))).toTermT (W := (Δ.atP p hp).toView) h hU) := fun e k h =>
      (Term.move_heq _ (Ty.move_id _).symm (Term.wkTo_heq _ _ _)).trans
        ((Term.move_move _ _ M rfl (fun _ _ => rfl) (fun _ _ => rfl) _).trans
          (SubE.toTermT_app e k kU M h hU))
    Proof.cast ((WFF.eqH_move _ _ _ _).trans (eq_of_heq (WFF.eqH_heq rfl
      (Ty.inst_c_move (V := (Δ.atP p hp).toView) (show B.Supp _ _ 1 from kU.supp Δ.good hp) l)
      (side e₁ k₁ h₁) (side e₂ k₂ h₂)))) P

end EqFact

/-! ## Related entries and substitutions -/

/-- ⭐**Related entries** at `p`: the same terms wherever they fit, or with their `≡` in `E`, at a
    context of its own focused at `p`. -/
inductive EntRel (E : List (Hyp σ)) (p : Pos) (U : Ty) (e₁ e₂ : SubE σ) : Type where
  | same (he : ∀ {W : View} (h₁ : e₁.Fits W.tree W.focus U) (h₂ : e₂.Fits W.tree W.focus U)
      (hU : W.tree.WfTy W.focus U), e₁.toTermT h₁ hU = e₂.toTermT h₂ hU)
  | fact (i : ℕ) (X : Ctx) (hf : X.focus = p) (h₁ : e₁.Fits X.tree X.focus U)
      (h₂ : e₂.Fits X.tree X.focus U) (hU : X.tree.WfTy X.focus U)
      (hi : E[i]? = some ⟨X, WFF.eqH U (e₁.toTermT h₁ hU) (e₂.toTermT h₂ hU)⟩)

/-- Related entries' `≡`, proved from the supply. -/
def EntRel.toFact {E H : List (Hyp σ)} {Δ : Ctx} {p : Pos} {U : Ty} {e₁ e₂ : SubE σ}
    (S : Supply E Δ H) (hE : HypsIn E Δ) : EntRel E p U e₁ e₂ → EqFact H Δ p U e₁ e₂
  | .same he => fun _ h₁ h₂ hU =>
      Proof.cast (by rw [he h₁ h₂ hU]) (Proof.thm' (Proof.eqH_refl U _))
  | .fact i X hf k₁ k₂ kU hi => fun hp h₁ h₂ hU => by
      subst hf
      have hx := hE _ (List.mem_of_getElem? hi)
      refine Proof.cast ?_ (S i _ hi hx)
      unfold WFF.wk
      exact (WFF.eqH_move _ _ _ _).trans (eq_of_heq (WFF.eqH_heq rfl (Ty.move_id U)
        (SubE.toTermT_move_id _ _ k₁ kU h₁ hU) (SubE.toTermT_move_id _ _ k₂ kU h₂ hU)))

/-- ⭐**Related substitutions** from the source tree `L`, with facts in `E`: related entries at
    every declared root and every opened content. -/
structure SubstRel (E : List (Hyp σ)) (θ₁ θ₂ : Subst σ) (L : Tree) : Type where
  decl : ∀ r U, L.entry r = some U → EntRel E r.pos U (θ₁.root r) (θ₂.root r)
  opened : ∀ y X, L.Opened y → L.Wit y X → EntRel E y.pos.toPos X (θ₁.at y) (θ₂.at y)

/-! ## Facts at every address -/

/-- The type an address would have, read off its root's entry and its steps. -/
def Tree.tyOf (L : Tree) : Addr → Option Ty
  | .root r => L.entry r
  | .step v .fst => match L.tyOf v with | some (.prod A _) => some A | _ => none
  | .step v .snd => match L.tyOf v with | some (.prod _ B) => some B | _ => none
  | .step v (.app (.free l)) => match L.tyOf v with | some (.nu B) => some (B.inst 0 l) | _ => none
  | .step _ (.app (.bnd _)) => none
  | .step v (.at _) => match L.tyOf v with | some (.at _ A) => some A | _ => none
  | .step v (.dia (.free u)) =>
      match L.tyOf v with | some (.dia A) => some (A.inst 0 u) | _ => none
  | .step _ (.dia (.bnd _)) => none

theorem Tree.Ref.tyOf {L : Tree} : ∀ {v : Addr} {T : Ty}, L.Ref v T → L.tyOf v = some T
  | .root _, _, h => h
  | .step v .fst, _, ⟨_, h⟩ => by simp only [Tree.tyOf, Tree.Ref.tyOf h]
  | .step v .snd, _, ⟨_, h⟩ => by simp only [Tree.tyOf, Tree.Ref.tyOf h]
  | .step v (.app (.free _)), _, ⟨_, h, _, e⟩ => by simp only [Tree.tyOf, Tree.Ref.tyOf h, e]
  | .step _ (.app (.bnd _)), _, h => h.elim
  | .step v (.at _), _, h => by simp only [Tree.tyOf, Tree.Ref.tyOf (v := v) h]
  | .step v (.dia (.free _)), _, ⟨_, h, _, e, _⟩ => by simp only [Tree.tyOf, Tree.Ref.tyOf h, e]
  | .step _ (.dia (.bnd _)), _, h => h.elim

/-- ⭐**A fact at every address of the source**: by `∧`-elimination for components,
    `ν`-elimination for values and `goto`-elimination for `@t`'s bodies, down to a root or an
    opened content. -/
def addrFact {E H : List (Hyp σ)} {Δ : Ctx} {θ₁ θ₂ : Subst σ} {L : Tree} {bd : ℕ}
    (hg : L.Good bd) (hθ₁ : θ₁.Ok L Δ.tree) (hθ₂ : θ₂.Ok L Δ.tree) (R : SubstRel E θ₁ θ₂ L)
    (S : Supply E Δ H) (hE : HypsIn E Δ) : (v : Addr) → (U : Ty) → L.Ref v U →
      EqFact H Δ v.pos.toPos U (θ₁.at v) (θ₂.at v)
  | .root r, U, hv => (R.decl r U hv).toFact S hE
  | .step v .fst, U, hv => by
      cases ht : L.tyOf v with
      | none => exact absurd hv (by rintro ⟨_, h⟩; rw [h.tyOf] at ht; cases ht)
      | some W =>
          cases W with
          | prod A B =>
              obtain rfl : A = U := by
                obtain ⟨_, h⟩ := hv; rw [h.tyOf] at ht; cases ht; rfl
              have hr : L.Ref v (.prod A B) := by
                obtain ⟨_, h⟩ := hv; have := h.tyOf; rw [ht] at this; cases this; exact h
              exact (addrFact hg hθ₁ hθ₂ R S hE v _ hr).fst (hθ₁.fits hg Δ.good hr)
                (hθ₂.fits hg Δ.good hr) ((hθ₁.fits hg Δ.good hr).wfTy Δ.good)
          | _ => exact absurd hv (by rintro ⟨_, h⟩; rw [h.tyOf] at ht; cases ht)
  | .step v .snd, U, hv => by
      cases ht : L.tyOf v with
      | none => exact absurd hv (by rintro ⟨_, h⟩; rw [h.tyOf] at ht; cases ht)
      | some W =>
          cases W with
          | prod A B =>
              obtain rfl : B = U := by
                obtain ⟨_, h⟩ := hv; rw [h.tyOf] at ht; cases ht; rfl
              have hr : L.Ref v (.prod A B) := by
                obtain ⟨_, h⟩ := hv; have := h.tyOf; rw [ht] at this; cases this; exact h
              exact (addrFact hg hθ₁ hθ₂ R S hE v _ hr).snd (hθ₁.fits hg Δ.good hr)
                (hθ₂.fits hg Δ.good hr) ((hθ₁.fits hg Δ.good hr).wfTy Δ.good)
          | _ => exact absurd hv (by rintro ⟨_, h⟩; rw [h.tyOf] at ht; cases ht)
  | .step v (.app (.free l)), U, hv => by
      cases ht : L.tyOf v with
      | none => exact absurd hv (by rintro ⟨_, h, -⟩; rw [h.tyOf] at ht; cases ht)
      | some W =>
          cases W with
          | nu B =>
              have hr : L.Ref v (.nu B) := by
                obtain ⟨_, h, -⟩ := hv; have := h.tyOf; rw [ht] at this; cases this; exact h
              obtain rfl : U = B.inst 0 l := by
                obtain ⟨_, h, -, rfl⟩ := hv; rw [h.tyOf] at ht; cases ht; rfl
              have hl : L.ArrowW v.pos (.free l) := by obtain ⟨_, -, h, -⟩ := hv; exact h
              have F := addrFact hg hθ₁ hθ₂ R S hE v _ hr
              have k₁ := hθ₁.fits hg Δ.good hr
              have k₂ := hθ₂.fits hg Δ.good hr
              change EqFact H Δ v.pos.toPos _ _ _
              cases hp : v.pos with
              | free q =>
                  rw [hp] at F k₁ k₂ hl
                  exact F.app k₁ k₂ (k₁.wfTy Δ.good) (hθ₁.sk.arrow (show L.Arrow q l from hl))
              | bnd _ => rw [hp] at hl; exact hl.elim
          | _ => exact absurd hv (by rintro ⟨_, h, -⟩; rw [h.tyOf] at ht; cases ht)
  | .step _ (.app (.bnd _)), _, hv => hv.elim
  | .step v (.at (.free t)), U, hv =>
      have hv' : L.Ref v (.at (.free t) U) := hv
      (addrFact hg hθ₁ hθ₂ R S hE v _ hv').at (hθ₁.fits hg Δ.good hv')
        (hθ₂.fits hg Δ.good hv') ((hθ₁.fits hg Δ.good hv').wfTy Δ.good)
  | .step v (.at (.bnd i)), U, hv =>
      (hg.wfTy_ref (v := v) (T := .at (.bnd i) U) hv).not_at_bnd.elim
  | .step v (.dia (.free u)), U, hv =>
      (R.opened _ U (by obtain ⟨_, -, -, -, ho⟩ := hv; exact ho)
        (by obtain ⟨A, h₁, h₂, h₃, -⟩ := hv; exact ⟨A, h₁, h₂, h₃⟩)).toFact S hE
  | .step _ (.dia (.bnd _)), _, hv => hv.elim

end V14
