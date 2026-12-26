import QML.QML_v14_SubstLaws
import QML.QML_v14_EqH

/-!
# QML v14 — entries as terms at every type

For Leibniz (as V13's `SubE.toTerm`, which read entries at every type).

* `SubE.toTermT`: an entry that fits a value of type `T` at the focus, as a term: an address
  η-expanded (`Term.eta`), or a term moved into place.
* ⭐`Term.move_eta`: moving an η-expansion is η-expanding the moved address.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- A moved type is well formed at the moved focus. -/
theorem Ctx.MovesT.wfTy {ρ : Pos → Pos} {ν : Root → Name} {V V' : Ctx} (M : V.MovesT ρ V' ν)
    {T : V14.Ty} (hT : V.tree.WfTy V.focus T) : V'.tree.WfTy V'.focus (T.move ρ ν) := by
  rw [M.focus]
  exact hT.move M.tree V.good V'.good V.here

/-! ## η-expansions -/

theorem Term.eta_heq {V : Ctx} {T T' : Ty} {w w' : Addr} (eT : T = T') (ew : w = w')
    (hw : V.Ty w T) (hT : V.tree.WfTy V.focus T) (hw' : V.Ty w' T')
    (hT' : V.tree.WfTy V.focus T') :
    HEq (Term.eta (σ := σ) T w hw hT) (Term.eta (σ := σ) T' w' hw' hT') := by
  subst eT ew
  rfl

theorem Term.nu_cast_heq {V : Ctx} {B B' : Ty} (e : B = B') (t : Term σ V (.nu B)) :
    HEq (e ▸ t : Term σ V (.nu B')) t := by
  subst e
  rfl

theorem Term.dia_cast_heq {V : Ctx} {A A' : Ty} (e : A = A') (t : Term σ V (.dia A)) :
    HEq (e ▸ t : Term σ V (.dia A')) t := by
  subst e
  rfl

theorem Term.move_heq {ρ : Pos → Pos} {ν : Root → Name} {V V' : Ctx} (h : V.MovesT ρ V' ν)
    {T T' : Ty} (e : T = T') {t : Term σ V T} {t' : Term σ V T'} (ht : HEq t t') :
    HEq (Term.move h t) (Term.move h t') := by
  subst e
  cases ht
  rfl

/-- The identity move of a context. -/
theorem Ctx.movesId (W : Ctx) : W.MovesT (fun p => p) W (fun r => r.name) :=
  ⟨rfl, Tree.Moves.of_le (Tree.Le.refl _)⟩

/-- ⭐**Two moves agreeing on the tree, into equal contexts, move a term alike.** -/
theorem Term.move_agree {V W W' : Ctx} {ρ ρ' : Pos → Pos} {ν ν' : Root → Name}
    (N : V.MovesT ρ W ν) (N' : V.MovesT ρ' W' ν') (ev : W = W')
    (e : ∀ p, V.tree.Has p → ρ p = ρ' p) (en : ∀ r, V.tree.HasRoot r → ν r = ν' r) {T : Ty}
    (t : Term σ V T) : HEq (Term.move N t) (Term.move N' t) :=
  (Term.move_fix W.movesId rfl (fun _ _ => rfl) (Term.move N t)).symm.trans
    (Term.move_move N W.movesId N' ev e en t)

/-- `B` opened at a term's new branch and moved is `B` moved, opened at the image's. -/
theorem Ty.inst_move_c {ρ : Pos → Pos} {ν : Root → Name} {V V' : Ctx} {B : Ty} {k j : ℕ}
    (hB : B.Supp V.tree.Has V.tree.HasRoot j) :
    (B.inst k V.c).move (upd ρ V.c V'.c) ν = (B.move ρ ν).inst k V'.c := by
  rw [Ty.inst_move, upd_self]
  congr 1
  exact Ty.move_congr (fun q hq => upd_ne (V.ne_newAt hq V.focus))
    (fun r hr => ⟨upd_ne (V.ne_newAt hr.has V.focus), rfl⟩) hB

/-- ⭐**Moving an η-expansion is η-expanding the moved address.** -/
theorem Term.move_eta : ∀ (T : Ty) {V V' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : V.MovesT ρ V' ν) (w : Addr) (hw : V.Ty w T) (hT : V.tree.WfTy V.focus T)
    (hw' : V'.Ty (w.move ρ ν) (T.move ρ ν)) (hT' : V'.tree.WfTy V'.focus (T.move ρ ν)),
    HEq (Term.move M (Term.eta (σ := σ) T w hw hT))
      (Term.eta (σ := σ) (T.move ρ ν) (w.move ρ ν) hw' hT')
  | .base, _, _, ρ, ν, _, w, _, _, hw', hT' => by
      change HEq _ (Term.eta .base (w.move ρ ν) hw' hT')
      simp only [Term.eta, Term.move]
      rfl
  | .unit, _, _, ρ, ν, _, w, _, _, hw', hT' => by
      change HEq _ (Term.eta .unit (w.move ρ ν) hw' hT')
      simp only [Term.eta, Term.move]
      rfl
  | .prod A B, V, V', ρ, ν, M, w, hw, hT, hw', hT' => by
      change HEq _ (Term.eta (.prod (A.move ρ ν) (B.move ρ ν)) (w.move ρ ν) hw' hT')
      simp only [Term.eta, Term.move]
      exact Term.pair_heq rfl rfl
        (Term.move_eta A M _ _ _ (M.ty (v := .step w .fst) ⟨hw.1, B, hw.2⟩)
          (M.wfTy hT.prod_inv.1))
        (Term.move_eta B M _ _ _ (M.ty (v := .step w .snd) ⟨hw.1, A, hw.2⟩)
          (M.wfTy hT.prod_inv.2))
  | .nu B, V, V', ρ, ν, M, w, hw, hT, hw', hT' => by
      change HEq _ (Term.eta (.nu (B.move ρ ν)) (w.move ρ ν) hw' hT')
      have hs := V.good.ref hw.2
      have eB : (B.inst 0 V.c).move (upd ρ V.c V'.c) ν = (B.move ρ ν).inst 0 V'.c :=
        Ty.inst_move_c hs.2
      have ew : (Addr.step w (.app V.c)).move (upd ρ V.c V'.c) ν =
          .step (w.move ρ ν) (.app V'.c) := by
        simp only [Addr.move, Step.move, upd_self]
        congr 1
        exact Addr.move_congr (fun q hq => upd_ne (V.ne_newAt hq V.focus))
          (fun r hr => ⟨upd_ne (V.ne_newAt hr.has V.focus), rfl⟩) hs.1
      have hB := hT.nu_inv V.bd (V.good.freshB (Nat.le_refl _))
      simp only [Term.eta]
      refine (Term.move_heq M (congrArg Ty.nu
        (Ty.abst_inst (V.not_has_bd V.focus) 0 B hs.2).symm) (Term.nu_cast_heq _ _)).trans ?_
      simp only [Term.move]
      refine ((Term.cast_heq _ _).trans
        ((Term.nutm_heq eB ((Term.move_eta (B.inst 0 V.c) M.child _ (Ctx.ty_app hw) hB
          (M.child.ty (Ctx.ty_app hw)) (M.child.wfTy hB)).trans
          (Term.eta_heq eB ew _ _ _ _))).trans (Term.nu_cast_heq _ _).symm))
  | .at (.free t) A, V, V', ρ, ν, M, w, hw, hT, hw', hT' => by
      change HEq _ (Term.eta (.at (.free (ρ t)) (A.move ρ ν)) (w.move ρ ν) hw' hT')
      have ht := hT.at_inv.1.has.2
      have Mt := M.at t ht (M.tree.has ht)
      simp only [Term.eta, Term.move]
      exact Term.atm_heq rfl rfl _ _
        (Term.move_eta A Mt _ _ _ (Mt.ty (v := .step w (.at t)) ⟨rfl, hw.2⟩)
          (Mt.wfTy hT.at_inv.2))
  | .at (.bnd _) _, _, _, _, _, _, _, _, hT, _, _ => absurd hT Tree.WfTy.not_at_bnd
  | .dia A, V, V', ρ, ν, M, w, hw, hT, hw', hT' => by
      change HEq _ (Term.eta (.dia (A.move ρ ν)) (w.move ρ ν) hw' hT')
      have hs := V.good.ref hw.2
      have eA : (A.inst 0 V.c).move (upd ρ V.c V'.c) ν = (A.move ρ ν).inst 0 V'.c :=
        Ty.inst_move_c hs.2
      have hx' : ∃ X, V'.Ty (w.move ρ ν) (.dia X) := ⟨_, M.ty hw⟩
      have hm : (V.diaBody w ⟨A, hw⟩).MovesT (upd ρ V.c V'.c) (V'.diaBody (w.move ρ ν) hx') ν :=
        (M.child.at' V.c V.child_has_c (upd_self _ _ _) V'.child_has_c).openW' _ _
          (M.contC_move hw) _
      have hA' := (hT.dia_inv V.bd (V.good.freshB (Nat.le_refl _))).mono
        (Tree.le_openW V.child.tree (V.contC w))
      simp only [Term.eta]
      refine (Term.move_heq M (congrArg Ty.dia
        (Ty.abst_inst (V.not_has_bd V.focus) 0 A hs.2).symm) (Term.dia_cast_heq _ _)).trans ?_
      simp only [Term.move]
      refine ((Term.cast_heq _ _).trans
        ((Term.diatm_heq rfl eA _ _ _ _ ((Term.move_eta (A.inst 0 V.c) hm _ (Ctx.ty_contC hw)
          hA' (hm.ty (Ctx.ty_contC hw)) (hm.wfTy hA')).trans
          (Term.eta_heq eA (M.contC_move hw) _ _ _ _))).trans
          (Term.dia_cast_heq _ _).symm))
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

/-! ## Entries as terms -/

/-- ⭐**An entry as a term** of its type at the focus: an address η-expanded, or a term moved into
    place. -/
def SubE.toTermT : (e : SubE σ) → {W : Ctx} → {T : Ty} → e.Fits W.tree W.focus T →
    W.tree.WfTy W.focus T → Term σ W T
  | .ren w, _, T, h, hT => Term.eta T w h hT
  | .tm _ _ t _ _, _, _, h, _ => h.ty ▸ Term.move ⟨h.focus, h.moves⟩ t
  | .body _ _ _ t _ _, _, _, h, _ => h.1.ty ▸ Term.move ⟨h.1.focus, h.1.moves⟩ t
  | .hide, _, _, h, _ => h.elim

theorem SubE.toTermT_congr {W : Ctx} {T : Ty} {e e' : SubE σ} (he : e = e')
    (h : e.Fits W.tree W.focus T) (hT : W.tree.WfTy W.focus T) (h' : e'.Fits W.tree W.focus T)
    (hT' : W.tree.WfTy W.focus T) : e.toTermT h hT = e'.toTermT h' hT' := by
  subst he
  rfl

/-! ## Heterogeneous congruence of the formers -/

theorem Ctx.goto_congr' {Γ Γ' : Ctx} (e : Γ = Γ') {t t' : Pos} (et : t = t')
    (ha : Γ.tree.Arrow Γ.focus t) (ha' : Γ'.tree.Arrow Γ'.focus t') :
    Γ.goto t ha = Γ'.goto t' ha' := by
  subst e et
  rfl

theorem Ctx.openW_congr' {Γ Γ' : Ctx} (e : Γ = Γ') {y y' : Addr} (ey : y = y')
    (hy : ∃ X, Γ.tree.Wit y X) (hy' : ∃ X, Γ'.tree.Wit y' X) :
    Γ.openW y hy = Γ'.openW y' hy' := by
  subst e ey
  rfl

theorem WFF.top_heq {Γ Γ' : Ctx} (e : Γ = Γ') : HEq (WFF.top : WFF σ Γ) (WFF.top : WFF σ Γ') := by
  subst e
  rfl

theorem WFF.imp_heq {Γ Γ' : Ctx} (e : Γ = Γ') {φ ψ : WFF σ Γ} {φ' ψ' : WFF σ Γ'}
    (h₁ : HEq φ φ') (h₂ : HEq ψ ψ') : HEq (WFF.imp φ ψ) (WFF.imp φ' ψ') := by
  subst e
  cases h₁
  cases h₂
  rfl

theorem WFF.or_heq {Γ Γ' : Ctx} (e : Γ = Γ') {φ ψ : WFF σ Γ} {φ' ψ' : WFF σ Γ'}
    (h₁ : HEq φ φ') (h₂ : HEq ψ ψ') : HEq (WFF.or φ ψ) (WFF.or φ' ψ') := by
  subst e
  cases h₁
  cases h₂
  rfl

theorem WFF.opn_heq {Γ Γ' : Ctx} (e : Γ = Γ') {y y' : Addr} (ey : y = y')
    (hy : ∃ X, Γ.tree.Wit y X) (hy' : ∃ X, Γ'.tree.Wit y' X) {φ : WFF σ (Γ.openW y hy)}
    {φ' : WFF σ (Γ'.openW y' hy')} (h : HEq φ φ') : HEq (WFF.opn y hy φ) (WFF.opn y' hy' φ') := by
  subst e ey
  cases h
  rfl

theorem WFF.goto_heq {Γ Γ' : Ctx} (e : Γ = Γ') {t t' : Pos} (et : t = t')
    (ha : Γ.tree.Arrow Γ.focus t) (ha' : Γ'.tree.Arrow Γ'.focus t') {φ : WFF σ (Γ.goto t ha)}
    {φ' : WFF σ (Γ'.goto t' ha')} (h : HEq φ φ') : HEq (WFF.goto t ha φ) (WFF.goto t' ha' φ') := by
  subst e et
  cases h
  rfl

theorem WFF.eqH_heq {Γ Γ' : Ctx} (e : Γ = Γ') {T T' : Ty} (eT : T = T')
    {t s : Term σ Γ T} {t' s' : Term σ Γ' T'} (ht : HEq t t') (hs : HEq s s') :
    HEq (WFF.eqH T t s) (WFF.eqH T' t' s') := by
  subst e eT
  cases ht
  cases hs
  rfl

theorem Term.move_target_heq {ρ : Pos → Pos} {ν : Root → Name} {V W W' : Ctx}
    (h : V.MovesT ρ W ν) (h' : V.MovesT ρ W' ν) (e : W = W') {T : Ty} (t : Term σ V T) :
    HEq (Term.move h t) (Term.move h' t) := by
  subst e
  rfl

/-! ## Moved terms read through their introductions -/

theorem Term.wkTo_heq {V W : Ctx} (hf : W.focus = V.focus) (hle : V.tree.Le W.tree) {T : Ty}
    (t : Term σ V T) : HEq (Term.wkTo hf hle t)
      (Term.move (⟨hf, Tree.Moves.of_le hle⟩ : V.MovesT (fun p => p) W (fun r => r.name)) t) := by
  unfold Term.wkTo
  exact Term.cast_heq _ _

theorem Term.nuBody_heq {V : Ctx} {B B' : Ty} (e : B = B') {t : Term σ V (.nu B)}
    {t' : Term σ V (.nu B')} (h : HEq t t') : HEq t.nuBody t'.nuBody := by
  subst e
  cases h
  rfl

theorem Term.nuBody_move {ρ : Pos → Pos} {ν : Root → Name} {V V' : Ctx} (M : V.MovesT ρ V' ν)
    {B : Ty} (t : Term σ V (.nu B)) :
    HEq (Term.move M t).nuBody (Term.move M.child t.nuBody) := by
  cases t with
  | nutm t₀ =>
      simp only [Term.move]
      refine (Term.nuBody_heq (M.close (Term.suppTy t₀)).symm (Term.cast_heq _ _)).trans ?_
      simp only [Term.nuBody]
      exact (Term.cast_heq _ _).trans
        (Term.move_heq M.child (Ty.inst_abst 0 V.c _) (Term.cast_heq _ _)).symm

theorem Term.diaHeld_move {ρ : Pos → Pos} {ν : Root → Name} {V V' : Ctx} (M : V.MovesT ρ V' ν)
    {A : Ty} (t : Term σ V (.dia A)) : (Term.move M t).diaHeld = t.diaHeld.move ρ ν := by
  cases t with
  | diatm x hx hA u =>
      simp only [Term.move]
      exact Term.diaHeld_heq
        (M.close (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u))).symm (Term.cast_heq _ _)

theorem Term.diaBodyTm_move {ρ : Pos → Pos} {ν : Root → Name} {V V' : Ctx} (M : V.MovesT ρ V' ν)
    {A : Ty} (t : Term σ V (.dia A))
    (hm : (V.diaBody t.diaHeld t.diaHeld_ty).MovesT (upd ρ V.c V'.c)
      (V'.diaBody (Term.move M t).diaHeld (Term.move M t).diaHeld_ty) ν) :
    HEq (Term.move M t).diaBodyTm (Term.move hm t.diaBodyTm) := by
  cases t with
  | diatm x hx hA u =>
      have eA := (M.close (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u))).symm
      have k : HEq (Term.move M (Term.diatm x hx hA u)) _ := Term.cast_heq _ _
      refine (Term.diaBodyTm_heq eA k).trans ?_
      simp only [Term.diaBodyTm]
      refine (Term.cast_heq _ _).trans (HEq.trans ?_
        (Term.move_heq hm (Ty.inst_abst 0 V.c _) (Term.cast_heq _ _)).symm)
      exact Term.move_target_heq _ _ (Ctx.diaBody_congr (Term.diaHeld_heq eA k).symm _ _) _

/-- A term of `◇A` is `diatm` of what it holds and its content. -/
theorem Term.dia_eta {V : Ctx} {A : Ty} (t : Term σ V (.dia A))
    (hA : V.child.tree.WfTy V.c (A.inst 0 V.c)) :
    HEq t (Term.diatm t.diaHeld t.diaHeld_ty hA t.diaBodyTm) := by
  cases t with
  | diatm x hx hA₀ u =>
      simp only [Term.diaBodyTm]
      exact Term.diatm_heq rfl (Ty.inst_abst 0 V.c _).symm _ _ _ _ (Term.cast_heq _ _).symm

theorem Term.dia_ext {V : Ctx} {A : Ty} {t s : Term σ V (.dia A)}
    (eh : t.diaHeld = s.diaHeld) (hb : HEq t.diaBodyTm s.diaBodyTm) : t = s :=
  have hA : V.child.tree.WfTy V.c (A.inst 0 V.c) :=
    (Term.wfTy t).dia_inv V.bd (V.good.freshB (Nat.le_refl _))
  eq_of_heq ((Term.dia_eta t hA).trans ((Term.diatm_heq eh rfl _ _ _ _ hb).trans
    (Term.dia_eta s hA).symm))

/-! ## Possible pairs' projections moved -/

theorem Term.move_heq_view {ρ : Pos → Pos} {ν : Root → Name} {V₁ V₂ W : Ctx} (e : V₁ = V₂)
    {T₁ T₂ : Ty} (eT : T₁ = T₂) {t₁ : Term σ V₁ T₁} {t₂ : Term σ V₂ T₂} (h : HEq t₁ t₂)
    (M₁ : V₁.MovesT ρ W ν) (M₂ : V₂.MovesT ρ W ν) : HEq (Term.move M₁ t₁) (Term.move M₂ t₂) := by
  subst e eT
  cases h
  rfl

theorem Term.move_fst {ρ : Pos → Pos} {ν : Root → Name} {V V' : Ctx} (M : V.MovesT ρ V' ν)
    {A B : Ty} (p : Term σ V (.prod A B)) :
    Term.move M (Term.fst p) = Term.fst (Term.move M p) := by
  cases p
  rfl

theorem Term.move_snd {ρ : Pos → Pos} {ν : Root → Name} {V V' : Ctx} (M : V.MovesT ρ V' ν)
    {A B : Ty} (p : Term σ V (.prod A B)) :
    Term.move M (Term.snd p) = Term.snd (Term.move M p) := by
  cases p
  rfl

theorem Term.fst_heq {V V' : Ctx} (e : V = V') {A A' B B' : Ty} (eA : A = A') (eB : B = B')
    {p : Term σ V (.prod A B)} {p' : Term σ V' (.prod A' B')} (h : HEq p p') :
    HEq (Term.fst p) (Term.fst p') := by
  subst e eA eB
  cases h
  rfl

theorem Term.snd_heq {V V' : Ctx} (e : V = V') {A A' B B' : Ty} (eA : A = A') (eB : B = B')
    {p : Term σ V (.prod A B)} {p' : Term σ V' (.prod A' B')} (h : HEq p p') :
    HEq (Term.snd p) (Term.snd p') := by
  subst e eA eB
  cases h
  rfl

/-- A possible object's body moved, its held object's image given by an equation. -/
theorem Term.diaBody_moves {ρ : Pos → Pos} {ν : Root → Name} {V V' : Ctx}
    (M : V.MovesT ρ V' ν) {x x' : Addr} (hx : ∃ X, V.Ty x (.dia X))
    (hx' : ∃ X, V'.Ty x' (.dia X)) (e : x.move ρ ν = x') :
    (V.diaBody x hx).MovesT (upd ρ V.c V'.c) (V'.diaBody x' hx') ν :=
  (M.child.at' V.c V.child_has_c (upd_self _ _ _) V'.child_has_c).openW' _ _
    (by subst e; exact hx.elim fun _ hX => M.contC_move hX) _

/-- ⭐**A possible pair's first projection moved** is the moved pair's. -/
theorem Term.diaFst_move {ρ : Pos → Pos} {ν : Root → Name} {V V' : Ctx} (M : V.MovesT ρ V' ν)
    {A B : Ty} (t : Term σ V (.dia (.prod A B))) :
    Term.move M (Term.diaFst t) = Term.diaFst (Term.move M t) := by
  have eW : (Term.move M (Term.diaFst t)).diaHeld = (Term.move M t).diaHeld := by
    rw [Term.diaHeld_move, Term.diaFst_held, Term.diaHeld_move]
  have e₁ : t.diaHeld.move ρ ν = (Term.move M t).diaHeld := (Term.diaHeld_move M t).symm
  have e₂ : t.diaHeld.move ρ ν = (Term.move M (Term.diaFst t)).diaHeld := by
    rw [Term.diaHeld_move, Term.diaFst_held]
  have hS := show (Ty.prod A B).Supp _ _ 1 from Term.suppTy t
  refine Term.dia_ext (eW.trans (Term.diaFst_held _).symm) ?_
  refine (Term.diaBodyTm_move M _ (Term.diaBody_moves M _ _ (Term.diaHeld_move M _).symm)).trans ?_
  refine (Term.move_heq_view (Ctx.diaBody_congr (Term.diaFst_held t) _ _) rfl
    (Term.diaFst_body t) _ (Term.diaBody_moves M t.diaHeld_ty _ e₂)).trans ?_
  rw [Term.move_fst]
  refine HEq.trans ?_ (Term.diaFst_body (Term.move M t)).symm
  exact Term.fst_heq (Ctx.diaBody_congr eW _ _) (Ty.inst_move_c hS.1) (Ty.inst_move_c hS.2)
    ((Term.move_target_heq _ _ (Ctx.diaBody_congr eW _ _) _).trans
      (Term.diaBodyTm_move M t (Term.diaBody_moves M t.diaHeld_ty _ e₁)).symm)

/-- ⭐**A possible pair's second projection moved** is the moved pair's. -/
theorem Term.diaSnd_move {ρ : Pos → Pos} {ν : Root → Name} {V V' : Ctx} (M : V.MovesT ρ V' ν)
    {A B : Ty} (t : Term σ V (.dia (.prod A B))) :
    Term.move M (Term.diaSnd t) = Term.diaSnd (Term.move M t) := by
  have eW : (Term.move M (Term.diaSnd t)).diaHeld = (Term.move M t).diaHeld := by
    rw [Term.diaHeld_move, Term.diaSnd_held, Term.diaHeld_move]
  have e₁ : t.diaHeld.move ρ ν = (Term.move M t).diaHeld := (Term.diaHeld_move M t).symm
  have e₂ : t.diaHeld.move ρ ν = (Term.move M (Term.diaSnd t)).diaHeld := by
    rw [Term.diaHeld_move, Term.diaSnd_held]
  have hS := show (Ty.prod A B).Supp _ _ 1 from Term.suppTy t
  refine Term.dia_ext (eW.trans (Term.diaSnd_held _).symm) ?_
  refine (Term.diaBodyTm_move M _ (Term.diaBody_moves M _ _ (Term.diaHeld_move M _).symm)).trans ?_
  refine (Term.move_heq_view (Ctx.diaBody_congr (Term.diaSnd_held t) _ _) rfl
    (Term.diaSnd_body t) _ (Term.diaBody_moves M t.diaHeld_ty _ e₂)).trans ?_
  rw [Term.move_snd]
  refine HEq.trans ?_ (Term.diaSnd_body (Term.move M t)).symm
  exact Term.snd_heq (Ctx.diaBody_congr eW _ _) (Ty.inst_move_c hS.1) (Ty.inst_move_c hS.2)
    ((Term.move_target_heq _ _ (Ctx.diaBody_congr eW _ _) _).trans
      (Term.diaBodyTm_move M t (Term.diaBody_moves M t.diaHeld_ty _ e₁)).symm)

/-! ## `≡` moved -/

/-- ⭐**`≡` moved is `≡` of the moved terms.** -/
theorem WFF.eqH_move : ∀ (T : Ty) {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Γ.Moves ρ Γ' ν) (t s : Term σ Γ T),
    (WFF.eqH T t s).move M = WFF.eqH (T.move ρ ν) (Term.move M.toMovesT t) (Term.move M.toMovesT s)
  | .base, _, _, _, _, _, _, _ => by
      change _ = WFF.eqH .base _ _
      simp only [WFF.eqH, WFF.move]
  | .unit, _, _, _, _, _, _, _ => by
      change _ = WFF.eqH .unit _ _
      simp only [WFF.eqH, WFF.move]
  | .prod A B, _, _, ρ, ν, M, .pair t₁ t₂, .pair s₁ s₂ => by
      change _ = WFF.eqH (.prod (A.move ρ ν) (B.move ρ ν)) _ _
      simp only [Term.move, WFF.eqH, WFF.move]
      rw [WFF.eqH_move A M t₁ s₁, WFF.eqH_move B M t₂ s₂]
  | .at _ A, _, _, ρ, ν, M, .atm p ha u, .atm _ _ v => by
      change _ = WFF.eqH (.at (.free (ρ p)) (A.move ρ ν)) _ _
      simp only [Term.move, WFF.eqH, WFF.move]
      rw [WFF.eqH_move A (M.goto p ha _) u v]
  | .nu B, Γ, Γ', ρ, ν, M, t, s => by
      change _ = WFF.eqH (.nu (B.move ρ ν)) _ _
      simp only [WFF.eqH, WFF.move]
      rw [WFF.eqH_move (B.inst 0 Γ.c)]
      have hc : Γ'.newAt (ρ Γ.focus) = Γ'.c := by
        change Γ'.bd :: ρ Γ.focus = Γ'.bd :: Γ'.focus
        rw [M.focus]
      have eN : Γ'.nu (ρ Γ.focus) (M.has Γ.here) = Γ'.nu Γ'.focus Γ'.here :=
        Ctx.nu_congr M.focus.symm _ _
      have eB : (B.inst 0 Γ.c).move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν =
          (B.move ρ ν).inst 0 Γ'.c := by
        rw [hc]
        exact Ty.inst_move_c (show B.Supp _ _ 1 from Term.suppTy t)
      have Kn : Γ.child.MovesT (upd ρ Γ.c Γ'.c)
          (Γ'.nu Γ'.focus Γ'.here) ν :=
        M.child
      have side : ∀ u : Term σ Γ (.nu B),
          HEq (Term.move (M.nu Γ.focus Γ.here).toMovesT u.nuBody)
            (Term.move M.toMovesT u).nuBody := fun u =>
        (Term.move_agree _ Kn eN
          (fun p _ => congrArg (fun c' => upd ρ (Γ.newAt Γ.focus) c' p) hc)
          (fun _ _ => rfl) _).trans
        (Term.nuBody_move M.toMovesT u).symm
      exact WFF.nu_congr M.focus.symm _ _ (WFF.eqH_heq eN eB (side t) (side s))
  | .dia A, Γ, Γ', ρ, ν, M, t, s => by
      change _ = WFF.eqH (.dia (A.move ρ ν)) _ _
      simp only [WFF.eqH, WFF.move]
      rw [WFF.eqH_move (A.inst 0 Γ.c)]
      have hc : Γ'.newAt (ρ Γ.focus) = Γ'.c := by
        change Γ'.bd :: ρ Γ.focus = Γ'.bd :: Γ'.focus
        rw [M.focus]
      have eN : Γ'.nu (ρ Γ.focus) (M.has Γ.here) = Γ'.nu Γ'.focus Γ'.here :=
        Ctx.nu_congr M.focus.symm _ _
      have ec : upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus) =
          Γ'.newAt Γ'.focus := by
        rw [upd_self, hc]
      have eG : ∀ ha ha', (Γ'.nu (ρ Γ.focus) (M.has Γ.here)).goto
          (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)) ha =
          (Γ'.nu Γ'.focus Γ'.here).goto (Γ'.newAt Γ'.focus) ha' := fun _ _ =>
        Ctx.goto_congr' eN ec _ _
      have ey : ∀ u : Term σ Γ (.dia A),
          (Γ.cont u.diaHeld).move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν =
            Γ'.cont (Term.move M.toMovesT u).diaHeld := fun u => by
        rw [Term.diaHeld_move, hc]
        exact u.diaHeld_ty.elim fun _ hX => M.contC_move hX
      have eA : (A.inst 0 Γ.c).move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν =
          (A.move ρ ν).inst 0 Γ'.c := by
        rw [hc]
        exact Ty.inst_move_c (show A.Supp _ _ 1 from Term.suppTy t)
      have hmv : ∀ u : Term σ Γ (.dia A), (Γ.diaBody u.diaHeld u.diaHeld_ty).MovesT
          (upd ρ Γ.c Γ'.c)
          (Γ'.diaBody (Term.move M.toMovesT u).diaHeld (Term.move M.toMovesT u).diaHeld_ty) ν :=
        fun u => (M.child.at' Γ.c Γ.child_has_c (upd_self _ _ _)
          Γ'.child_has_c).openW' _ _ (by
            rw [Term.diaHeld_move]
            exact u.diaHeld_ty.elim fun _ hX => M.contC_move hX) _
      have side : ∀ (u : Term σ Γ (.dia A)) {Ω₀ Ω Ω' : Ctx}
          (hle₀ : (Γ.diaBody u.diaHeld u.diaHeld_ty).tree.Le Ω₀.tree)
          (hf₀ : Ω₀.focus = Γ.c)
          (Mx : Ω₀.MovesT (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) Ω ν)
          (eΩ : Ω = Ω')
          (hle : (Γ'.diaBody (Term.move M.toMovesT u).diaHeld
            (Term.move M.toMovesT u).diaHeld_ty).tree.Le Ω'.tree) (hf : Ω'.focus = Γ'.c),
          HEq (Term.move Mx (Term.wkTo (V := Γ.diaBody u.diaHeld u.diaHeld_ty)
              (W := Ω₀) hf₀ hle₀ u.diaBodyTm))
            (Term.wkTo (V := Γ'.diaBody _ (Term.move M.toMovesT u).diaHeld_ty)
              (W := Ω') hf hle (Term.move M.toMovesT u).diaBodyTm) :=
        fun u Ω₀ Ω Ω' hle₀ hf₀ Mx eΩ hle hf =>
          have Kd : (Γ.diaBody u.diaHeld u.diaHeld_ty).MovesT
              (upd ρ Γ.c Γ'.c) Ω' ν :=
            ⟨hf.trans (hmv u).focus, (hmv u).tree.trans_le hle⟩
          ((Term.move_heq _ (Ty.move_id _).symm (Term.cast_heq _ _)).trans
            (Term.move_move _ _ Kd eΩ
              (fun p _ => congrArg (fun c' => upd ρ (Γ.newAt Γ.focus) c' p) hc)
              (fun _ _ => rfl) _)).trans
          ((Term.wkTo_heq _ _ _).trans ((Term.move_heq _
            (Ty.inst_move_c (show A.Supp _ _ 1 from Term.suppTy u)).symm
            (Term.diaBodyTm_move M.toMovesT u (hmv u))).trans
            (Term.move_move (hmv u) (⟨hf, Tree.Moves.of_le hle⟩ :
                (Γ'.diaBody _ (Term.move M.toMovesT u).diaHeld_ty).MovesT (fun p => p)
                  Ω' (fun r => r.name)) Kd rfl (fun _ _ => rfl)
              (fun _ _ => rfl) u.diaBodyTm))).symm
      have eO : ∀ (u : Term σ Γ (.dia A)) ha ha' hy hy',
          ((Γ'.nu (ρ Γ.focus) (M.has Γ.here)).goto
            (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)) ha).openW
            ((Γ.cont u.diaHeld).move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν) hy =
          ((Γ'.nu Γ'.focus Γ'.here).goto (Γ'.newAt Γ'.focus) ha').openW
            (Γ'.cont (Term.move M.toMovesT u).diaHeld) hy' := fun u _ _ _ _ =>
        Ctx.openW_congr' (eG _ _) (ey u) _ _
      exact WFF.nu_congr M.focus.symm _ _
        (WFF.goto_heq eN ec _ _
          (WFF.imp_heq (eG _ _)
            (WFF.or_heq (eG _ _)
              (WFF.opn_heq (eG _ _) (ey t) _ _ (WFF.top_heq (eO t _ _ _ _)))
              (WFF.opn_heq (eG _ _) (ey s) _ _ (WFF.top_heq (eO s _ _ _ _))))
            (WFF.opn_heq (eG _ _) (ey t) _ _
              (WFF.opn_heq (eO t _ _ _ _) (ey s) _ _
                (WFF.eqH_heq (Ctx.openW_congr' (eO t _ _ _ _) (ey s) _ _) eA
                  (side t _ rfl _ (Ctx.openW_congr' (eO t _ _ _ _) (ey s) _ _) _ rfl)
                  (side s _ rfl _ (Ctx.openW_congr' (eO t _ _ _ _) (ey s) _ _) _ rfl))))))
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

/-! ## Lemmas used by the canonical model -/

/-- The body of a `ν`-term built from a body is the body. -/
theorem Term.nuBody_cast_nutm {V : Ctx} {B' X : Ty} (e : B'.abst 0 V.c = X)
    (b : Term σ V.child B') : HEq ((congrArg Ty.nu e) ▸ Term.nutm b : Term σ V (.nu X)).nuBody b :=
  (Term.nuBody_heq e.symm (Term.cast_heq _ _)).trans (Term.cast_heq _ _)

theorem Term.diaBodyTm_cast_diatm {V : Ctx} {B' X : Ty} (e : B'.abst 0 V.c = X) (y : Addr)
    (hy : ∃ X, V.Ty y (.dia X)) (hA : V.child.tree.WfTy V.c B') (b : Term σ (V.diaBody y hy) B') :
    HEq ((congrArg Ty.dia e) ▸ Term.diatm y hy hA b : Term σ V (.dia X)).diaBodyTm b :=
  (Term.diaBodyTm_heq e.symm (Term.cast_heq _ _)).trans (Term.cast_heq _ _)

theorem Term.diaHeld_cast_diatm {V : Ctx} {B' X : Ty} (e : B'.abst 0 V.c = X) (y : Addr)
    (hy : ∃ X, V.Ty y (.dia X)) (hA : V.child.tree.WfTy V.c B') (b : Term σ (V.diaBody y hy) B') :
    ((congrArg Ty.dia e) ▸ Term.diatm y hy hA b : Term σ V (.dia X)).diaHeld = y :=
  Term.diaHeld_heq e.symm (Term.cast_heq _ _)

end V14
