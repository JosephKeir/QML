import QML.QML_v14_LinProp

/-!
# QML v14 — linear trees: `νL`

The claim for `νL`'s conclusion from its premise's (`docs/v14-plan.md` §7.2p, Stage A).  The
principal box lies at `m`, the rule's place `l` one move on (B and 5 off: `l` is at or below `m`).
At a body at `l` the box's leaf is in reach: among the place's own leaves (`m = l`) or the packed
conjunction above (`AncOK`); `ν`-elimination along the arrow restricted to the path, then `goto`,
gives the new leaf.

* `WFF.Stk.move`: moves keep formulas stacked.
* ⭐`WFF.toPath`: a formula over `C`'s tree at the packed focus that avoids the region off the
  path is a weakened formula of the packed context; so stacked hypotheses at the focus have leaves
  (`Emb.exists_of_stk`), and only one (`Emb.inj_stk`).
* ⭐`LinPr.nu_leaf`: the new leaf from the box's.
* ⭐`Claim.nuL`.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Stacked formulas, moved -/

theorem Ty.Stk.move_eq {A : Ty} (h : A.Stk) (ρ : Pos → Pos) (ν : Root → Name) :
    A.move ρ ν = A := by
  induction h with
  | base => rfl
  | unit => rfl
  | prod _ _ ih₁ ih₂ => simp only [Ty.move, ih₁, ih₂]
  | box hA ih => simp only [Ty.move, WRef.move, hA.shift_eq, ih]
  | dia hA ih => simp only [Ty.move, hA.shift_eq, ih]

theorem Ty.Stk.move {A : Ty} (h : A.Stk) (ρ : Pos → Pos) (ν : Root → Name) :
    (A.move ρ ν).Stk := by
  rw [h.move_eq]; exact h

/-- ⭐**Moves keep formulas stacked.** -/
theorem WFF.Stk.move : {Γ : Ctx} → {ρ : Pos → Pos} → {ν : Root → Name} → {Γ' : Ctx} →
    (h : Γ.Moves ρ Γ' ν) → (φ : WFF σ Γ) → φ.Stk → (φ.move h).Stk
  | _, _, _, _, _, .atom _, _ => trivial
  | _, _, _, _, _, .eq _ _, _ => trivial
  | _, _, _, _, _, .top, _ => trivial
  | _, _, _, _, _, .bot, _ => trivial
  | _, _, _, _, h, .and φ ψ, hs => And.intro (WFF.Stk.move h φ hs.1) (WFF.Stk.move h ψ hs.2)
  | _, _, _, _, h, .or φ ψ, hs => And.intro (WFF.Stk.move h φ hs.1) (WFF.Stk.move h ψ hs.2)
  | _, _, _, _, h, .imp φ ψ, hs => And.intro (WFF.Stk.move h φ hs.1) (WFF.Stk.move h ψ hs.2)
  | _, _, _, _, _, .all _ _ φ, hs => And.intro (hs.1.move _ _) (WFF.Stk.move _ φ hs.2)
  | _, _, _, _, _, .ex _ _ φ, hs => And.intro (hs.1.move _ _) (WFF.Stk.move _ φ hs.2)
  | _, _, _, _, h, .nu _ _ (.goto _ _ ψ), hs =>
      And.intro (by rw [hs.1]; exact h.view.focus.symm)
        (And.intro (by rw [hs.2.1]; exact upd_self _ _ _) (WFF.Stk.move _ ψ hs.2.2))
  | _, _, _, _, _, .nu _ _ (.atom _), hs => False.elim hs
  | _, _, _, _, _, .nu _ _ (.eq _ _), hs => False.elim hs
  | _, _, _, _, _, .nu _ _ .top, hs => False.elim hs
  | _, _, _, _, _, .nu _ _ .bot, hs => False.elim hs
  | _, _, _, _, _, .nu _ _ (.and _ _), hs => False.elim hs
  | _, _, _, _, _, .nu _ _ (.or _ _), hs => False.elim hs
  | _, _, _, _, _, .nu _ _ (.imp _ _), hs => False.elim hs
  | _, _, _, _, _, .nu _ _ (.all _ _ _), hs => False.elim hs
  | _, _, _, _, _, .nu _ _ (.ex _ _ _), hs => False.elim hs
  | _, _, _, _, _, .nu _ _ (.nu _ _ _), hs => False.elim hs
  | _, _, _, _, _, .nu _ _ (.opn _ _ _), hs => False.elim hs
  | _, _, _, _, _, .goto _ _ _, hs => False.elim hs
  | _, _, _, _, h, .opn _ _ φ, hs =>
      And.intro (by rw [Addr.pos_move, hs.1, h.view.focus]) (WFF.Stk.move _ φ hs.2)

theorem WFF.Stk.wk {Γ Γ' : Ctx} {φ : WFF σ Γ} (hs : φ.Stk) (h : Γ.Inc Γ') : (φ.wk h).Stk :=
  WFF.Stk.move h.moves φ hs

/-- A stacked box, inverted. -/
theorem WFF.Stk.nu_inv {Γ : Ctx} {m : Pos} {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)}
    (h : (WFF.nu m hm φ).Stk) :
    m = Γ.focus ∧ ∃ t ht ψ, φ = .goto t ht ψ ∧ t = Γ.newAt m ∧ ψ.Stk := by
  cases φ <;> try exact False.elim h
  case goto t ht ψ => exact ⟨h.1, t, ht, ψ, rfl, h.2.1, h.2.2⟩

/-! ## Weakened boxes and `goto`s, inverted -/

theorem WFF.wk_eq_nu {Γ Γ' : Ctx} {h : Γ.Inc Γ'} {y : WFF σ Γ} {m : Pos}
    {hm : Γ'.tree.Has m} {φ : WFF σ (Γ'.nu m hm)} (e : y.wk h = .nu m hm φ) :
    ∃ (hm' : Γ.tree.Has m) (φ' : WFF σ (Γ.nu m hm')), y = .nu m hm' φ' ∧
      HEq (φ'.move (h.moves.nu m hm')) φ := by
  cases y <;> try (cases e; done)
  case nu m' hm' φ' =>
    injection e with _ e₁ e₂
    subst e₁
    exact ⟨hm', φ', rfl, e₂⟩

theorem WFF.wk_eq_goto {Γ Γ' : Ctx} {h : Γ.Inc Γ'} {y : WFF σ Γ} {t : Pos}
    {ht : Γ'.tree.Arrow Γ'.focus t} {ψ : WFF σ (Γ'.goto t ht)} (e : y.wk h = .goto t ht ψ) :
    ∃ (ht' : Γ.tree.Arrow Γ.focus t) (ψ' : WFF σ (Γ.goto t ht')), y = .goto t ht' ψ' ∧
      HEq (ψ'.move (h.moves.goto t ht' ht)) ψ := by
  cases y <;> try (cases e; done)
  case goto t' ht' ψ' =>
    injection e with _ e₁ e₂
    subst e₁
    exact ⟨ht', ψ', rfl, e₂⟩

/-- A `goto`, moved. -/
theorem WFF.move_goto {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {t : Pos} (ht : Γ.tree.Arrow Γ.focus t) (ψ : WFF σ (Γ.goto t ht))
    (ht' : Γ'.tree.Arrow Γ'.focus (ρ t)) :
    (WFF.goto t ht ψ).move N = .goto (ρ t) ht' (ψ.move (N.goto t ht ht')) := rfl

/-- ⭐**`ν`-elimination's move, weakened**, is weakening then `ν`-elimination's move. -/
theorem WFF.wk_nuE {Γ Γ' : Ctx} (h : Γ.Inc Γ') {m : Pos} (hm : Γ.tree.Has m) {l : Pos}
    (ha : Γ.tree.Arrow m l) (ha' : Γ'.tree.Arrow m l) (φ : WFF σ (Γ.nu m hm)) :
    (φ.move (Γ.nuE m hm ha)).wk h =
      (φ.move (h.moves.nu m hm)).move (Γ'.nuE m (h.moves.has hm) ha') :=
  WFF.move_square φ (Γ.nuE m hm ha) h.moves (h.moves.nu m hm) (Γ'.nuE m _ ha')
    (fun p hp => by
      by_cases e : p = Γ.newAt m
      · subst e
        simp only [upd_self]
      · have hp' : Γ.tree.Has p := (Tree.has_add hp).resolve_left e
        have hne : p ≠ Γ'.newAt m := fun e' => Γ'.toView.not_has_bd m (by
          have h' := h.tree.sk.has _ hp'
          rw [e'] at h'
          exact h')
        simp only [upd_ne e, upd_ne hne])
    (fun _ _ => rfl)

/-! ## Contexts and leaves -/

/-- Two contexts with the same tree, branch number and focus are equal (as `Ctx.ext_of`). -/
theorem Ctx.eq_of_parts {Γ Δ : Ctx} (ht : Γ.tree = Δ.tree) (hb : Γ.bd = Δ.bd)
    (hf : Γ.focus = Δ.focus) : Γ = Δ := by
  obtain ⟨⟨L, b, f, g, h⟩, th⟩ := Γ
  obtain ⟨⟨L', b', f', g', h'⟩, th'⟩ := Δ
  change L = L' at ht
  change b = b' at hb
  change f = f' at hf
  subst ht hb hf
  rfl

/-- At the body stage a packed context's tree is in `C`'s. -/
theorem PathOK.le {C P : Ctx} (h : PathOK C P) (hl : P.tree.at P.focus = C.tree.at P.focus) :
    P.tree.Le C.tree := fun q ℓ hq =>
  ⟨ℓ, (h.at_eq hl q ⟨ℓ, hq⟩).symm.trans hq, .refl ℓ⟩

/-- At the body stage a packed context is included in a place of `C`'s tree at its focus. -/
theorem PathOK.inc {C P Γ : Ctx} (h : PathOK C P) (hl : P.tree.at P.focus = C.tree.at P.focus)
    (hΓ : Γ.tree = C.tree) (hf : Γ.focus = P.focus) : P.Inc Γ :=
  ⟨by rw [hΓ]; exact h.le hl, hf, h.sd.trans (Ctx.sd_of_tree hΓ).symm⟩

/-- A leaf of a weakened hypothesis. -/
theorem Emb.of_wk {C P Γ' : Ctx} {y : WFF σ P} {v : WFF σ Γ'} (hΓ : Γ'.In C) (h : P.Inc Γ')
    (e : y.wk h = v) : Emb C P y ⟨Γ', v⟩ :=
  ⟨hΓ, h.trans (Ctx.inc_on hΓ), by rw [← WFF.wk_trans h (Ctx.inc_on hΓ), e]⟩

theorem Emb.ctx_cast {C P P' : Ctx} {x : Hyp σ} (e : P = P') {y : WFF σ P} {y' : WFF σ P'}
    (he : HEq y y') (h : Emb C P y x) : Emb C P' y' x := by
  subst e; cases he; exact h

/-- `ν`-elimination's move at a stacked box's body sends its `goto` to `l`. -/
theorem nuE_arrow {Γ : Ctx} {m l t : Pos} (ha : Γ.tree.Arrow m l) (hmf : m = Γ.focus)
    (htn : t = Γ.newAt m) : Γ.tree.Arrow Γ.focus (upd (fun p => p) (Γ.newAt m) l t) := by
  rw [htn, upd_self, ← hmf]; exact ha

/-- The strip of `ν`-elimination's result at a stacked box. -/
theorem nuE_strip {Γ : Ctx} {m l t : Pos} {hm : Γ.tree.Has m}
    {ht : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t} {ψ : WFF σ ((Γ.nu m hm).goto t ht)}
    (hψ : ψ.Stk) (ha : Γ.tree.Arrow m l) (hmf : m = Γ.focus) (htn : t = Γ.newAt m) :
    Hyp.strip ⟨Γ, (WFF.goto t ht ψ).move (Γ.nuE m hm ha)⟩ =
      ⟨Γ.goto _ (nuE_arrow ha hmf htn),
        ψ.move ((Γ.nuE m hm ha).goto t ht (nuE_arrow ha hmf htn))⟩ :=
  WFF.strip_of_stk (hψ.move _)

theorem nuE_strip_focus {Γ : Ctx} {m l t : Pos} {hm : Γ.tree.Has m}
    {ht : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t} {ψ : WFF σ ((Γ.nu m hm).goto t ht)}
    (hψ : ψ.Stk) (ha : Γ.tree.Arrow m l) (hmf : m = Γ.focus) (htn : t = Γ.newAt m) :
    (Hyp.strip ⟨Γ, (WFF.goto t ht ψ).move (Γ.nuE m hm ha)⟩).1.focus = l := by
  rw [nuE_strip hψ ha hmf htn]
  change upd (fun p => p) (Γ.newAt m) l t = l
  rw [htn, upd_self]

section Path

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-- ⭐⭐**Formulas strengthen to the path**: a formula at a place of `C`'s tree at the packed
    context's focus that avoids the region off the path is a weakened formula of the packed
    context. -/
theorem WFF.toPath {C P Γ : Ctx} (hP : PathOK C P) (hl : P.tree.at P.focus = C.tree.at P.focus)
    (hΓ : Γ.tree = C.tree) (hbd : Γ.bd = C.bd) (h : P.Inc Γ) (v : WFF σ Γ)
    (hw : v.Within (OffPath C P.focus)) : ∃ y : WFF σ P, y.wk h = v := by
  have hsd : P.sd = C.sd := h.sd.trans (Ctx.sd_of_tree hΓ)
  have sh := hP.shrink hl hsd hΓ hbd h.focus
  have hQΓ : (hP.wide hl).Inc Γ := (hP.wide_inc hl).trans h
  refine ⟨(WFF.shrink hB h5 sh v hw).wk (hP.wide_inc hl), ?_⟩
  rw [WFF.wk_trans]
  exact eq_of_heq (WFF.move_shrink hB h5 sh v hw (fun _ => rfl) hQΓ.moves rfl)

/-- ⭐**A stacked hypothesis at the focus has a leaf** at a packed context of the body stage. -/
theorem Emb.exists_of_stk {C P : Ctx} {x : Hyp σ} (hP : PathOK C P)
    (hl : P.tree.at P.focus = C.tree.at P.focus) (hS : C.tree.StkRoots) (hx : x.1.In C)
    (hf : x.1.focus = P.focus) (hst : x.2.Stk) : ∃ y, Emb C P y x := by
  have hinc : P.Inc (x.1.on C hx) := hP.inc hl rfl hf
  obtain ⟨y, e⟩ := WFF.toPath (Γ := x.1.on C hx) hB h5 hP hl rfl rfl hinc
    (x.2.wk (Ctx.inc_on hx))
    (WFF.within_of hB h5 _ (hst.wk _) hS (offPath_region C P.focus)
      (not_offPath (hf ▸ List.suffix_refl P.focus : x.1.focus <:+ P.focus)))
  exact ⟨y, hx, hinc, e⟩

/-- ⭐**A stacked hypothesis has one leaf** at a packed context of the body stage. -/
theorem Emb.inj_stk {C P : Ctx} {a b : WFF σ P} {x : Hyp σ} (ha : Emb C P a x)
    (hb : Emb C P b x) (hst : x.2.Stk) (hP : PathOK C P)
    (hl : P.tree.at P.focus = C.tree.at P.focus) (hS : C.tree.StkRoots) : a = b := by
  obtain ⟨hx, h₁, e₁⟩ := ha
  obtain ⟨_, h₂, e₂⟩ := hb
  refine WFF.wk_inj_path (Γ := x.1.on C hx) hB h5 hP hl rfl rfl h₁ h₂ (e₁.trans e₂.symm) ?_
  rw [e₁]
  exact WFF.within_of hB h5 _ (hst.wk _) hS (offPath_region C P.focus)
    (not_offPath (h₁.focus ▸ List.suffix_refl _))

/-- ⭐⭐**The new leaf from the box's**: a leaf `y` of a stacked box at `m`, derivable at the
    packed context refocused at `m`, gives a derivable leaf at the packed context at `l` of
    `ν`-elimination's result along an arrow from `m` to `l`. -/
theorem LinPr.nu_leaf {C P Q Γ : Ctx} (hP : PathOK C P)
    (hl : P.tree.at P.focus = C.tree.at P.focus) (hΓ : Γ.tree = C.tree) {m : Pos}
    (hmf : m = Γ.focus) {hm : Γ.tree.Has m} {t : Pos}
    {ht : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t} {ψ : WFF σ ((Γ.nu m hm).goto t ht)}
    (hψ : ψ.Stk) (htn : t = Γ.newAt m) {l : Pos} (ha : Γ.tree.Arrow m l) (hf : P.focus = l)
    {y : WFF σ Q} (hQ : Q.Inc Γ) (ey : y.wk hQ = .nu m hm (.goto t ht ψ))
    (hmP : P.tree.Has m) (hQP : Q.Inc (P.atP m hmP)) {B : List (Hyp σ)}
    (hy : LinPr (P.atP m hmP) B (y.wk hQP)) :
    ∃ w, LinPr P B w ∧ Emb C P w (Hyp.strip ⟨Γ, (WFF.goto t ht ψ).move (Γ.nuE m hm ha)⟩) := by
  have hPΓ : (P.atP m hmP).Inc Γ :=
    ⟨by rw [hΓ]; exact hP.le hl, hmf.symm, hP.sd.trans (Ctx.sd_of_tree hΓ).symm⟩
  have e1 : (y.wk hQP).wk hPΓ = .nu m hm (.goto t ht ψ) := by rw [WFF.wk_trans]; exact ey
  obtain ⟨hm₁, φ₁, e2, e3⟩ := WFF.wk_eq_nu e1
  have ha' : (P.atP m hmP).tree.Arrow m l :=
    Tree.Arrow.restrict hB h5 P.good ha (hf ▸ P.here : P.tree.Has l)
  have hw := LinPr.nu_elim ha' (e2 ▸ hy)
  have ha₃ := nuE_arrow ha hmf htn
  have e4 : (φ₁.move ((P.atP m hmP).nuE m hm₁ ha')).wk hPΓ =
      .goto _ ha₃ (ψ.move ((Γ.nuE m hm ha).goto t ht ha₃)) := by
    rw [WFF.wk_nuE hPΓ hm₁ ha' ha]
    exact WFF.move_nuE_heq rfl ha ha e3
  obtain ⟨ht₂, ψw, e5, e6⟩ := WFF.wk_eq_goto e4
  have hg := LinPr.goto_elim (e5 ▸ hw)
  have eP : (P.atP m hmP).goto _ ht₂ = P := Ctx.eq_of_parts rfl rfl (by
    change upd (fun p => p) (Γ.newAt m) l t = P.focus
    rw [htn, upd_self, hf])
  have hemb : Emb C ((P.atP m hmP).goto _ ht₂) ψw
      (Hyp.strip ⟨Γ, (WFF.goto t ht ψ).move (Γ.nuE m hm ha)⟩) := by
    rw [nuE_strip hψ ha hmf htn]
    exact Emb.of_wk ⟨by change Γ.tree.Le C.tree; rw [hΓ]; exact Tree.Le.refl _,
      Ctx.sd_of_tree hΓ⟩ ⟨hPΓ.tree, rfl, hPΓ.sd⟩ (eq_of_heq e6)
  have ec : HEq ψw (_root_.cast (congrArg (WFF σ) eP) ψw) := (cast_heq _ _).symm
  exact ⟨_, LinPr.ctxCast eP ec hg, Emb.ctx_cast eP ec hemb⟩

/-- ⭐⭐**`νL`**: the box's leaf, from the place itself or the places above, gives the new
    one. -/
theorem Claim.nuL {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {x : Hyp σ} {m : Pos} {hm : Γ.tree.Has m}
    {φ : WFF σ (Γ.nu m hm)} (h : x ∈ Δ) (r : Hyp.Reads C x ⟨Γ, .nu m hm φ⟩) {l : Pos}
    (ha : Γ.tree.Arrow m l) (hst : x.2.Stk) (hS : C.tree.StkRoots)
    (ih : Claim ⟨C, ⟨Γ, φ.move (Γ.nuE m hm ha)⟩ :: Δ, Θ⟩) : Claim ⟨C, Δ, Θ⟩ := by
  generalize hz : (⟨Γ, φ.move (Γ.nuE m hm ha)⟩ : Hyp σ) = z at ih
  obtain ⟨Γx, χ⟩ := x
  obtain ⟨hx, e0⟩ := r
  simp only [Hyp.on, Sigma.mk.inj_iff] at e0
  obtain ⟨rfl, e0⟩ := e0
  have e1 := eq_of_heq e0
  obtain ⟨hmf, t, ht, ψ, rfl, htn, hψ⟩ :=
    ((e1 ▸ hst.wk (Ctx.inc_on hx)) : (WFF.nu m hm φ).Stk).nu_inv
  have hzs := nuE_strip hψ ha hmf htn
  have hzf := nuE_strip_focus hψ ha hmf htn
  rw [hz] at hzs hzf
  have hzC : (Hyp.strip z).1.In C := by
    rw [hzs]; exact ⟨Tree.Le.refl _, rfl⟩
  have hzst : (Hyp.strip z).2.Stk := by
    rw [hzs]; exact hψ.move _
  have hxs : Hyp.strip (⟨Γx, χ⟩ : Hyp σ) = ⟨Γx, χ⟩ := WFF.strip_of_stk hst
  have hxf : (Hyp.strip (⟨Γx, χ⟩ : Hyp σ)).1.focus = m := by rw [hxs]; exact hmf.symm
  refine Claim.anc (p := l) ha.has.2 [(z :: Δ, Θ)]
    (fun D hD r hr => by
      obtain rfl := List.mem_singleton.mp hD
      exact Hyps.at_cons_ne _ _ (fun e => hr (e.symm.trans hzf)))
    (fun D hD _ _ => by obtain rfl := List.mem_singleton.mp hD; rfl) ?_
    (fun D hD => by obtain rfl := List.mem_singleton.mp hD; exact ih)
  intro P ls rs bs hf hP hl hls hrs
  have hl' : P.tree.at P.focus = C.tree.at P.focus := by rw [hf]; exact hl
  obtain ⟨y', hy'⟩ := Emb.exists_of_stk hB h5 hP hl' hS hzC (hzf.trans hf.symm) hzst
  refine ⟨[([y'], [])], .cons ⟨?_, hrs⟩ .nil, fun B hin hA hc hpr => ?_⟩
  · rw [Hyps.at_cons_of _ _ hzf]
    exact .cons hy' hls
  -- the box's leaf, derivable at the packed context refocused at `m`
  obtain ⟨Q, yx, hmP, hQP, hyx, hE⟩ : ∃ (Q : Ctx) (yx : WFF σ Q) (hmP : P.tree.Has m)
      (hQP : Q.Inc (P.atP m hmP)), LinPr (P.atP m hmP) B (yx.wk hQP) ∧
        Emb C Q yx ⟨Γx, χ⟩ := by
    by_cases eml : m = l
    · have hls' : List.Forall₂ (Emb C P) ls (Hyps.at Δ (Hyp.strip ⟨Γx, χ⟩).1.focus) := by
        rw [hxf, eml]; exact hls
      obtain ⟨yx, hyx, hE⟩ := leaf_of h hls'
      rw [hxs] at hE
      have hmP : P.tree.Has m := by rw [eml, ← hf]; exact P.here
      have hQP : P.Inc (P.atP m hmP) := ⟨Tree.Le.refl _, eml.trans hf.symm, rfl⟩
      exact ⟨P, yx, hmP, hQP,
        LinPr.weakTo (Γ' := P.atP m hmP) hP.lin hQP hin (LinPr.conj_elim hc hyx), hE⟩
    · have hml : m <:+ P.focus := hf ▸ Tree.Arrow.suffix hB h5 ha
      obtain ⟨hmP, Pm, lsm, hmem, hinc, hlsm⟩ := hA m hml (fun e => eml (e.trans hf))
      have hlsm' : List.Forall₂ (Emb C Pm) lsm (Hyps.at Δ (Hyp.strip ⟨Γx, χ⟩).1.focus) := by
        rw [hxf]; exact hlsm
      obtain ⟨yx, hyx, hE⟩ := leaf_of h hlsm'
      rw [hxs] at hE
      have q := LinPr.ax (Γ := P.atP m hmP) hP.lin hmem hinc
      rw [WFF.wk_conj] at q
      exact ⟨Pm, yx, hmP, hinc, LinPr.conj_elim q (List.mem_map_of_mem hyx), hE⟩
  obtain ⟨_, hQ, eQ⟩ := hE
  obtain ⟨w, hw, hwE⟩ := LinPr.nu_leaf (Γ := Γx.on C hx) hB h5 hP hl' rfl hmf hψ htn ha hf hQ
    (eQ.trans e1) hmP hQP hyx
  rw [hz] at hwE
  obtain rfl := Emb.inj_stk hB h5 hwE hy' hzst hP hl' hS
  exact LinPr.imp_elim (hpr _ List.mem_cons_self) (LinPr.conj_app hc fun a ha' => by
    obtain rfl := List.mem_singleton.mp ha'
    exact hw)

end Path

end V14
