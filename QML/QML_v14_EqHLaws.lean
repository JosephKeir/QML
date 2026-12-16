import QML.QML_v14_Leibniz

/-!
# QML v14 — `≡` substituted; symmetry and transitivity

As V13's `WFF.subst_eqH`, `Term.subst_eta` and `Proof.eqH_symm`/`eqH_trans`.
* `Term.subst_wkTo`: substituting after weakening is weakening after substituting.
* ⭐`WFF.subst_eqH`: substituting into `≡` is `≡` of the substituted terms.
* ⭐`Term.subst_eta`: substituting an η-expanded address gives its entry's term.
* ⭐`Proof.Raw.eqH_symm`, `Proof.Raw.eqH_trans`: by Leibniz, the slot η-expanded.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Substituting after weakening -/

theorem Term.wkTo_congr_heq {V V' W W' : View} (eV : V = V') (eW : W = W')
    (hf : W.focus = V.focus) (hle : V.tree.Le W.tree) (hf' : W'.focus = V'.focus)
    (hle' : V'.tree.Le W'.tree) {T T' : Ty} (eT : T = T') {t : Term σ V T} {t' : Term σ V' T'}
    (ht : HEq t t') : HEq (Term.wkTo hf hle t) (Term.wkTo hf' hle' t') := by
  subst eV eW eT
  cases ht
  rfl

theorem Term.subst_target_heq {θ : Subst σ} {V W W' : View} (h : θ.On V W) (h' : θ.On V W')
    (e : W = W') {T : Ty} (t : Term σ V T) : HEq (Term.subst h t) (Term.subst h' t) := by
  subst e
  rfl

mutual
  theorem Func.subst_move_fix {θ : Subst σ} :
      ∀ {V V' W W' : View} {ρ : Pos → Pos} (M : V.Moves ρ V' (fun r => r.name))
        (h : θ.On V' W) (h₀ : θ.On V W'), W = W' → (∀ p, V.tree.Has p → ρ p = p) →
        ∀ {n : ℕ} (g : Func σ V n), HEq (Func.subst h (Func.move M g)) (Func.subst h₀ g)
    | _, _, _, _, _, _, _, _, eW, _, _, .F _ => by subst eW; rfl
    | _, _, _, _, _, M, h, h₀, eW, fix, _, .eval g t => by
        subst eW
        have k₁ := eq_of_heq (Func.subst_move_fix M h h₀ rfl fix g)
        have k₂ := eq_of_heq (Term.subst_move_fix M h h₀ rfl fix t)
        simp only [Func.move, Func.subst]
        rw [k₁, k₂]

  /-- ⭐**Substituting after a move fixing the tree is substituting.** -/
  theorem Term.subst_move_fix {θ : Subst σ} :
      ∀ {V V' W W' : View} {ρ : Pos → Pos} (M : V.Moves ρ V' (fun r => r.name))
        (h : θ.On V' W) (h₀ : θ.On V W'), W = W' → (∀ p, V.tree.Has p → ρ p = p) →
        ∀ {T : Ty} (t : Term σ V T), HEq (Term.subst h (Term.move M t)) (Term.subst h₀ t)
    | V, _, _, _, ρ, M, h, h₀, eW, fix, _, .var v hv => by
        subst eW
        have ev : v.move ρ (fun r => r.name) = v := Addr.move_fix fix (V.good.ref hv.2).1
        simp only [Term.move, Term.subst]
        exact heq_of_eq (SubE.toTerm_congr (congrArg θ.at ev) _ _)
    | _, _, _, _, _, M, h, h₀, eW, fix, _, .func g => by
        subst eW
        have k := eq_of_heq (Func.subst_move_fix M h h₀ rfl fix g)
        simp only [Term.move, Term.subst]
        rw [k]
    | _, _, _, _, _, _, _, _, eW, _, _, .unit => by subst eW; rfl
    | V, _, _, _, _, M, h, h₀, eW, fix, _, .pair t s => by
        subst eW
        exact Term.pair_heq (Ty.move_fix fix (Term.suppTy t)) (Ty.move_fix fix (Term.suppTy s))
          (Term.subst_move_fix M h h₀ rfl fix t) (Term.subst_move_fix M h h₀ rfl fix s)
    | V, V', _, _, ρ, M, h, h₀, eW, fix, _, .nutm t => by
        subst eW
        have hc : V'.c = V.c := h.c.symm.trans h₀.c
        have fix' : ∀ p, V.child.tree.Has p → upd ρ V.c V'.c p = p := fun p hp => by
          rw [hc]
          exact fix_add fix V.c true p hp
        simp only [Term.move]
        refine (Term.subst_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.nutm_heq ?_ (Term.subst_move_fix M.child h.child h₀.child rfl fix' t)).trans
            (Term.cast_heq _ _).symm))
        exact Ty.move_fix fix' (Term.suppTy t)
    | V, _, _, _, ρ, M, h, h₀, eW, fix, _, .atm t ha u => by
        subst eW
        have et : ρ t = t := fix t ha.has.2
        simp only [Term.move, Term.subst]
        exact Term.atm_heq et (Ty.move_fix fix (Term.suppTy (V := V.at t ha.has.2) u)) _ _
          (Term.subst_move_fix (V := V.at t ha.has.2) _ _ _ (View.at_congr et _ _) fix u)
    | V, V', W, _, ρ, M, h, h₀, eW, fix, _, .diatm x hx hA u => by
        subst eW
        have hc : V'.c = V.c := h.c.symm.trans h₀.c
        have fix' : ∀ p, V.child.tree.Has p → upd ρ V.c V'.c p = p := fun p hp => by
          rw [hc]
          exact fix_add fix V.c true p hp
        have ex : (θ.at (x.move ρ (fun r => r.name))).held = (θ.at x).held := by
          rw [Addr.move_fix fix (hx.elim fun _ hX => (V.good.ref hX.2).1)]
        simp only [Term.move]
        refine (Term.subst_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.diatm_heq ex ?_ _ _ _ _
            (Term.subst_move_fix _ _ _ (View.diaBody_congr ex _ _)
              (fun p hp => fix' p (Tree.has_openW (L := V.child.tree) (y := V.contC x) hp))
              u)).trans
            (Term.cast_heq _ _).symm))
        exact Ty.move_fix fix' (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u))
end

/-- ⭐**Substituting after weakening is weakening after substituting.** -/
theorem Term.subst_wkTo {θ : Subst σ} {V V' W W' : View} (h : θ.On V W) (h' : θ.On V' W')
    (hf : V'.focus = V.focus) (hle : V.tree.Le V'.tree) (hb : V'.bd = V.bd)
    (hf' : W'.focus = W.focus) (hle' : W.tree.Le W'.tree) {T : Ty} (t : Term σ V T) :
    HEq (Term.subst h' (Term.wkTo hf hle t)) (Term.wkTo hf' hle' (Term.subst h t)) :=
  have h'' : θ.On V W' := ⟨hf'.trans h.focus, h'.bd.trans hb, h.ok.mono hle'⟩
  (Term.subst_cast_heq _ _ _).trans ((Term.subst_move_fix _ h' h'' rfl (fun _ _ => rfl) t).trans
    ((Term.move_subst_id _ h h'' rfl (fun _ _ => rfl) t).symm.trans (Term.wkTo_heq _ _ _).symm))

/-! ## Substituted terms read through their introductions -/

theorem Term.nuBody_subst {θ : Subst σ} {V W : View} (h : θ.On V W) {B : Ty}
    (t : Term σ V (.nu B)) : HEq (Term.subst h t).nuBody (Term.subst h.child t.nuBody) := by
  cases t with
  | nutm t₀ =>
      simp only [Term.subst]
      refine (Term.nuBody_heq (by rw [h.c]) (Term.cast_heq _ _)).trans ?_
      simp only [Term.nuBody]
      exact (Term.cast_heq _ _).trans (Term.subst_cast_heq h.child _ _).symm

theorem Term.diaHeld_subst {θ : Subst σ} {V W : View} (h : θ.On V W) {A : Ty}
    (t : Term σ V (.dia A)) : (Term.subst h t).diaHeld = (θ.at t.diaHeld).held := by
  cases t with
  | diatm x hx hA u =>
      simp only [Term.subst]
      exact Term.diaHeld_heq (by rw [h.c]) (Term.cast_heq _ _)

theorem Term.diaBodyTm_subst {θ : Subst σ} {V W : View} (h : θ.On V W) {A : Ty}
    (t : Term σ V (.dia A))
    (hd : θ.On (V.diaBody t.diaHeld t.diaHeld_ty)
      (W.diaBody (Term.subst h t).diaHeld (Term.subst h t).diaHeld_ty)) :
    HEq (Term.subst h t).diaBodyTm (Term.subst hd t.diaBodyTm) := by
  cases t with
  | diatm x hx hA u =>
      rename_i A₀
      have eA : Ty.dia (A₀.abst 0 V.c) = .dia (A₀.abst 0 W.c) := by rw [h.c]
      have k : HEq (Term.subst h (Term.diatm x hx hA u)) _ := Term.cast_heq eA.symm _
      refine (Term.diaBodyTm_heq (Ty.dia.inj eA) k).trans ?_
      simp only [Term.diaBodyTm]
      refine (Term.cast_heq _ _).trans (HEq.trans ?_ (Term.subst_cast_heq hd _ _).symm)
      exact Term.subst_target_heq _ _ (View.diaBody_congr (Term.diaHeld_heq (Ty.dia.inj eA) k).symm
        _ _) _

/-! ## `≡` substituted -/

/-- ⭐**`≡` substituted is `≡` of the substituted terms.** -/
theorem WFF.subst_eqH : ∀ (T : Ty) {Γ Δ : Ctx} {θ : Subst σ} (h : θ.OnC Γ Δ)
    (t s : Term σ Γ.toView T),
    WFF.subst h (WFF.eqH T t s) = WFF.eqH T (Term.subst h.view t) (Term.subst h.view s)
  | .base, _, _, _, _, _, _ => by simp only [WFF.eqH, WFF.subst]
  | .unit, _, _, _, _, _, _ => by simp only [WFF.eqH, WFF.subst]
  | .prod A B, _, _, _, h, .pair t₁ t₂, .pair s₁ s₂ => by
      simp only [Term.subst, WFF.eqH, WFF.subst]
      rw [WFF.subst_eqH A h t₁ s₁, WFF.subst_eqH B h t₂ s₂]
  | .at _ A, _, _, _, h, .atm p ha u, .atm _ _ v => by
      simp only [Term.subst, WFF.eqH, WFF.subst]
      rw [WFF.subst_eqH A (h.goto p ha _) u v]
  | .nu B, Γ, Δ, θ, h, t, s => by
      simp only [WFF.eqH, WFF.subst]
      rw [WFF.subst_eqH (B.inst 0 Γ.toView.c)]
      have eN : Δ.nu Γ.focus (h.view.ok.sk.has _ Γ.here) = Δ.nu Δ.focus Δ.here :=
        Ctx.nu_congr h.view.focus.symm _ _
      have eB : B.inst 0 Γ.toView.c = B.inst 0 Δ.toView.c := by rw [h.view.c]
      have side : ∀ (u : Term σ Γ.toView (.nu B)) {Ω Ω' : Ctx}
          (h₃ : θ.On (Γ.nu Γ.focus Γ.here).toView Ω.toView) (eΩ : Ω = Ω')
          (hle : Δ.toView.child.tree.Le Ω'.tree) (hf : Ω'.focus = Δ.toView.child.focus),
          HEq (Term.subst h₃ (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView)
              rfl (Tree.le_add_thaw _ _) u.nuBody))
            (Term.wkTo (V := Δ.toView.child) (W := Ω'.toView) hf hle
              (Term.subst h.view u).nuBody) := fun u Ω Ω' h₃ eΩ hle hf => by
        subst eΩ
        exact (Term.subst_wkTo h.view.child h₃ rfl _ rfl hf hle u.nuBody).trans
          (Term.wkTo_congr_heq rfl rfl _ _ _ _ eB (Term.nuBody_subst h.view u).symm)
      exact WFF.nu_congr h.view.focus.symm _ _
        (WFF.eqH_heq eN eB (side t _ eN _ rfl) (side s _ eN _ rfl))
  | .dia A, Γ, Δ, θ, h, t, s => by
      simp only [WFF.eqH, WFF.subst]
      rw [WFF.subst_eqH (A.inst 0 Γ.toView.c)]
      have eN : Δ.nu Γ.focus (h.view.ok.sk.has _ Γ.here) = Δ.nu Δ.focus Δ.here :=
        Ctx.nu_congr h.view.focus.symm _ _
      have ec : Γ.newAt Γ.focus = Δ.newAt Δ.focus := h.view.c.symm
      have eG : ∀ ha ha', (Δ.nu Γ.focus (h.view.ok.sk.has _ Γ.here)).goto (Γ.newAt Γ.focus) ha =
          (Δ.nu Δ.focus Δ.here).goto (Δ.newAt Δ.focus) ha' := fun _ _ =>
        Ctx.goto_congr' eN ec _ _
      have ey : ∀ u : Term σ Γ.toView (.dia A),
          θ.wit (Γ.cont u.diaHeld) = Δ.cont (Term.subst h.view u).diaHeld := fun u => by
        rw [Term.diaHeld_subst]
        obtain ⟨_, hX⟩ := u.diaHeld_ty
        change ((θ.at u.diaHeld).proj (.dia (.free Γ.toView.c))).wIdx = _
        rw [(h.view.fits hX).held.2.2]
        exact congrArg (fun c => Addr.step _ (.dia (.free c))) h.view.c.symm
      have eA : A.inst 0 Γ.toView.c = A.inst 0 Δ.toView.c := by rw [h.view.c]
      have side : ∀ (u : Term σ Γ.toView (.dia A)) {Ω₀ Ω Ω' : Ctx}
          (hle₀ : (Γ.toView.diaBody u.diaHeld u.diaHeld_ty).tree.Le Ω₀.tree)
          (hf₀ : Ω₀.focus = (Γ.toView.diaBody u.diaHeld u.diaHeld_ty).focus)
          (hb₀ : Ω₀.bd = (Γ.toView.diaBody u.diaHeld u.diaHeld_ty).bd)
          (h₃ : θ.On Ω₀.toView Ω.toView) (eΩ : Ω = Ω')
          (hle : (Δ.toView.diaBody (Term.subst h.view u).diaHeld
            (Term.subst h.view u).diaHeld_ty).tree.Le Ω'.tree)
          (hf : Ω'.focus = (Δ.toView.diaBody (Term.subst h.view u).diaHeld
            (Term.subst h.view u).diaHeld_ty).focus),
          HEq (Term.subst h₃ (Term.wkTo (V := Γ.toView.diaBody u.diaHeld u.diaHeld_ty)
              (W := Ω₀.toView) hf₀ hle₀ u.diaBodyTm))
            (Term.wkTo (V := Δ.toView.diaBody _ (Term.subst h.view u).diaHeld_ty)
              (W := Ω'.toView) hf hle (Term.subst h.view u).diaBodyTm) :=
        fun u Ω₀ Ω Ω' hle₀ hf₀ hb₀ h₃ eΩ hle hf => by
          subst eΩ
          have eV := View.diaBody_congr (V := Δ.toView) (Term.diaHeld_subst h.view u).symm
            (h.view.held u.diaHeld_ty) (Term.subst h.view u).diaHeld_ty
          have hd : θ.On (Γ.toView.diaBody u.diaHeld u.diaHeld_ty)
              (Δ.toView.diaBody _ (Term.subst h.view u).diaHeld_ty) :=
            eV ▸ h.view.diaBody u.diaHeld_ty (h.view.held u.diaHeld_ty)
          exact (Term.subst_wkTo hd h₃ hf₀ hle₀ hb₀ hf hle u.diaBodyTm).trans
            (Term.wkTo_congr_heq rfl rfl _ _ _ _ eA (Term.diaBodyTm_subst h.view u hd).symm)
      have eO : ∀ (u : Term σ Γ.toView (.dia A)) ha ha' hy hy',
          ((Δ.nu Γ.focus (h.view.ok.sk.has _ Γ.here)).goto (Γ.newAt Γ.focus) ha).openW
            (θ.wit (Γ.cont u.diaHeld)) hy =
          ((Δ.nu Δ.focus Δ.here).goto (Δ.newAt Δ.focus) ha').openW
            (Δ.cont (Term.subst h.view u).diaHeld) hy' := fun u _ _ _ _ =>
        Ctx.openW_congr' (eG _ _) (ey u) _ _
      exact WFF.nu_congr h.view.focus.symm _ _
        (WFF.goto_heq eN ec _ _
          (WFF.imp_heq (eG _ _)
            (WFF.or_heq (eG _ _)
              (WFF.opn_heq (eG _ _) (ey t) _ _ (WFF.top_heq (eO t _ _ _ _)))
              (WFF.opn_heq (eG _ _) (ey s) _ _ (WFF.top_heq (eO s _ _ _ _))))
            (WFF.opn_heq (eG _ _) (ey t) _ _
              (WFF.opn_heq (eO t _ _ _ _) (ey s) _ _
                (WFF.eqH_heq (Ctx.openW_congr' (eO t _ _ _ _) (ey s) _ _) eA
                  (side t _ rfl rfl _ (Ctx.openW_congr' (eO t _ _ _ _) (ey s) _ _) _ rfl)
                  (side s _ rfl rfl _ (Ctx.openW_congr' (eO t _ _ _ _) (ey s) _ _) _ rfl))))))
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

/-! ## Terms are read through their introductions -/

theorem Term.subst_heq {θ : Subst σ} {V W : View} (h : θ.On V W) {T T' : Ty} (eT : T = T')
    {t : Term σ V T} {t' : Term σ V T'} (ht : HEq t t') :
    HEq (Term.subst h t) (Term.subst h t') := by
  subst eT
  cases ht
  rfl

theorem Term.subst_src_heq {θ : Subst σ} {V V' W W' : View} (eV : V = V') (eW : W = W')
    (h : θ.On V W) (h' : θ.On V' W') {T T' : Ty} (eT : T = T') {t : Term σ V T}
    {t' : Term σ V' T'} (ht : HEq t t') : HEq (Term.subst h t) (Term.subst h' t') := by
  subst eV eW eT
  cases ht
  rfl

theorem Term.move_fn_heq {ρ ρ' : Pos → Pos} {ν : Root → Name} {V W : View} (e : ρ = ρ')
    (h : V.Moves ρ W ν) (h' : V.Moves ρ' W ν) {T : Ty} (t : Term σ V T) :
    HEq (Term.move h t) (Term.move h' t) := by
  subst e
  rfl

theorem SubE.toTermT_heq {W W' : View} {e e' : SubE σ} {T T' : Ty} (eW : W = W') (he : e = e')
    (eT : T = T') (h : e.Fits W.tree W.focus T) (hT : W.tree.WfTy W.focus T)
    (h' : e'.Fits W'.tree W'.focus T') (hT' : W'.tree.WfTy W'.focus T') :
    HEq (e.toTermT h hT) (e'.toTermT h' hT') := by
  subst eW he eT
  rfl

/-- A term of `ν.B` is `nutm` of its body. -/
theorem Term.nu_eta {V : View} {B : Ty} (t : Term σ V (.nu B)) :
    HEq t (Term.nutm (V := V) t.nuBody) := by
  cases t with
  | nutm t₀ =>
      simp only [Term.nuBody]
      exact Term.nutm_heq (Ty.inst_abst 0 V.c _).symm (Term.cast_heq _ _).symm

theorem Term.nu_ext {V : View} {B : Ty} {t s : Term σ V (.nu B)}
    (h : HEq t.nuBody s.nuBody) : t = s :=
  eq_of_heq ((Term.nu_eta t).trans ((Term.nutm_heq rfl h).trans (Term.nu_eta s).symm))

/-- A term of `◇A` is `diatm` of what it holds and its content. -/
theorem Term.dia_eta {V : View} {A : Ty} (t : Term σ V (.dia A))
    (hA : V.child.tree.WfTy V.c (A.inst 0 V.c)) :
    HEq t (Term.diatm t.diaHeld t.diaHeld_ty hA t.diaBodyTm) := by
  cases t with
  | diatm x hx hA₀ u =>
      simp only [Term.diaBodyTm]
      exact Term.diatm_heq rfl (Ty.inst_abst 0 V.c _).symm _ _ _ _ (Term.cast_heq _ _).symm

theorem Term.dia_ext {V : View} {A : Ty} {t s : Term σ V (.dia A)}
    (eh : t.diaHeld = s.diaHeld) (hb : HEq t.diaBodyTm s.diaBodyTm) : t = s :=
  have hA : V.child.tree.WfTy V.c (A.inst 0 V.c) :=
    (Term.wfTy t).dia_inv V.bd (V.good.freshB (Nat.le_refl _)) true
  eq_of_heq ((Term.dia_eta t hA).trans ((Term.diatm_heq eh rfl _ _ _ _ hb).trans
    (Term.dia_eta s hA).symm))

theorem upd_id_self (c : Pos) : upd (fun q => q) c c = fun q => q := funext fun q => by
  unfold upd
  split <;> simp_all

/-- A view moved to itself, a new branch sent to itself. -/
theorem View.movesSelf (V : View) (c : Pos) :
    V.Moves (upd (fun q => q) c c) V (fun r => r.name) := by
  rw [upd_id_self]
  exact ⟨rfl, Tree.Moves.of_le (.refl _)⟩

/-! ## Substituting η-expansions -/

/-- ⭐**Substituting an η-expanded address gives its entry's term.** -/
theorem Term.subst_eta {θ : Subst σ} : ∀ (T : Ty) {V W : View} (h : θ.On V W) (w : Addr)
    (hw : V.Ty w T) (hT : V.tree.WfTy V.focus T) (he : (θ.at w).Fits W.tree W.focus T)
    (hT' : W.tree.WfTy W.focus T),
    Term.subst h (Term.eta T w hw hT) = (θ.at w).toTermT he hT'
  | .base, _, _, _, _, _, _, _, _ => by
      rw [Term.eta]
      exact (SubE.toTermT_base _ _ _).symm
  | .unit, _, _, _, w, _, _, he, hT' => by
      rw [Term.eta]
      generalize (θ.at w).toTermT he hT' = t
      cases t
      rfl
  | .prod A B, V, W, h, w, hw, hT, he, hT' => by
      rw [Term.eta]
      simp only [Term.subst]
      rw [Term.subst_eta A h _ _ _ (h.fits (v := .step w .fst) ⟨hw.1, B, hw.2⟩) hT'.prod_inv.1,
        Term.subst_eta B h _ _ _ (h.fits (v := .step w .snd) ⟨hw.1, A, hw.2⟩) hT'.prod_inv.2]
      exact (SubE.toTermT_pair _ he hT').symm
  | .nu B, V, W, h, w, hw, hT, he, hT' => by
      have hB := hT.nu_inv V.bd (V.good.freshB (Nat.le_refl _)) true
      have hB' := hT'.nu_inv W.bd (W.good.freshB (Nat.le_refl _)) true
      have k : ((θ.at w).proj (.app (.free V.c))).Fits W.child.tree W.child.focus
          (B.inst 0 V.c) := h.child.fits (View.ty_app hw)
      rw [← h.c] at k
      refine Term.nu_ext ((Term.nuBody_subst h _).trans ((Term.subst_heq h.child rfl
        (Term.eta_nuBody w hw hT)).trans ((heq_of_eq (Term.subst_eta (B.inst 0 V.c) h.child _
          (View.ty_app hw) hB (h.child.fits (View.ty_app hw)) (h.child.wfTy hB))).trans
        ((SubE.toTermT_heq rfl (by rw [h.c]; rfl) (by rw [h.c]) _ _ k hB').trans
          ((SubE.toTermT_app _ he hT' (W.child.movesSelf W.c) k hB').symm.trans
            (Term.move_fix _ rfl (fun q _ => by rw [upd_id_self]) _))))))
  | .at (.free t) A, V, W, h, w, hw, hT, he, hT' => by
      have hat := h.at t hT.at_inv.1.has.2 rfl (h.arrow hT.at_inv.1).has.2
      rw [Term.eta]
      simp only [Term.subst]
      rw [Term.subst_eta A hat (.step w (.at (.free t))) ⟨rfl, hw.2⟩ hT.at_inv.2
        (hat.fits (v := .step w (.at (.free t))) ⟨rfl, hw.2⟩) (hat.wfTy hT.at_inv.2)]
      exact (SubE.toTermT_at _ he hT').symm
  | .at (.bnd _) _, _, _, _, _, _, hT, _, _ => absurd hT Tree.WfTy.not_at_bnd
  | .dia A, V, W, h, w, hw, hT, he, hT' => by
      have hx : ∃ X, V.Ty w (.dia X) := ⟨A, hw⟩
      have hA := (hT.dia_inv V.bd (V.good.freshB (Nat.le_refl _)) true).mono
        (Tree.le_openW V.child.tree (V.contC w))
      have hd := h.diaBody hx (h.held hx)
      have eE := Term.eta_diaHeld (σ := σ) w hw hT
      have eS : (Term.subst h (Term.eta (σ := σ) (.dia A) w hw hT)).diaHeld = (θ.at w).held := by
        rw [Term.diaHeld_subst, eE]
      have eR := SubE.toTermT_diaHeld (θ.at w) he hT'
      have hd' : θ.On (V.diaBody (Term.eta (σ := σ) (.dia A) w hw hT).diaHeld (Term.diaHeld_ty _))
          (W.diaBody (Term.subst h (Term.eta (σ := σ) (.dia A) w hw hT)).diaHeld
            (Term.diaHeld_ty _)) := by
        rw [View.diaBody_congr eE _ hx, View.diaBody_congr eS _ (h.held hx)]
        exact hd
      have eW₁ : W.diaBody (θ.at w).held (h.held hx) =
          W.diaBody ((θ.at w).toTermT he hT').diaHeld (Term.diaHeld_ty _) :=
        View.diaBody_congr eR.symm _ _
      have hdR : θ.On (V.diaBody w hx)
          (W.diaBody ((θ.at w).toTermT he hT').diaHeld (Term.diaHeld_ty _)) := eW₁ ▸ hd
      have k : ((θ.at w).proj (.dia (.free V.c))).Fits
          (W.diaBody ((θ.at w).toTermT he hT').diaHeld (Term.diaHeld_ty _)).tree
          (W.diaBody ((θ.at w).toTermT he hT').diaHeld (Term.diaHeld_ty _)).focus
          (A.inst 0 V.c) := hdR.fits (View.ty_contC hw)
      have k' : (W.diaBody ((θ.at w).toTermT he hT').diaHeld (Term.diaHeld_ty _)).tree.WfTy
          (W.diaBody ((θ.at w).toTermT he hT').diaHeld (Term.diaHeld_ty _)).focus
          (A.inst 0 V.c) := hdR.wfTy hA
      rw [← h.c] at k k'
      refine Term.dia_ext (eS.trans eR.symm) ((Term.diaBodyTm_subst h _ hd').trans
        ((Term.subst_src_heq (View.diaBody_congr eE _ _) (View.diaBody_congr eS _ _) hd' hd rfl
          (Term.eta_diaBodyTm w hw hT)).trans ((heq_of_eq (Term.subst_eta (A.inst 0 V.c) hd
            (V.contC w) (View.ty_contC hw) hA (hd.fits (View.ty_contC hw)) (hd.wfTy hA))).trans
          ((SubE.toTermT_heq eW₁ (by rw [h.c]; rfl) (by rw [h.c]) _ _ k k').trans
            ((SubE.toTermT_dia (θ.at w) he hT' (View.movesSelf _ W.c) k k').symm.trans
              (Term.move_fix _ rfl (fun q _ => by rw [upd_id_self]) _))))))
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

/-! ## Symmetry and transitivity -/

/-- The newest slot, η-expanded: a term of every type. -/
abbrev Term.slotT (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) : Term σ (Γ.bind T hT).toView T :=
  Term.eta T _ (Γ.ty_slot T hT) (Tree.WfTy.mono hT (Γ.le_bind T hT))

theorem WFF.inst_eqHL {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (u t : Term σ Γ.toView T) :
    (WFF.eqH T (Term.slotT Γ T hT) (Term.wkB hT u)).inst t = WFF.eqH T t u := by
  have he : (Subst.inst Γ t.ent).at (.root ⟨Γ.focus, .bnd Γ.sd⟩) = t.ent := Subst.set_self _ _ _
  unfold WFF.inst WFF.instE
  rw [WFF.subst_eqH, Term.subst_eta T _ _ _ _ (by rw [he]; exact t.ent_fits (.refl _))
    (Term.wfTy t), Term.subst_inst_wk, SubE.toTermT_congr he _ _ (t.ent_fits (.refl _))
    (Term.wfTy t), SubE.toTermT_ent]

theorem WFF.inst_eqHR {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (u t : Term σ Γ.toView T) :
    (WFF.eqH T (Term.wkB hT u) (Term.slotT Γ T hT)).inst t = WFF.eqH T u t := by
  have he : (Subst.inst Γ t.ent).at (.root ⟨Γ.focus, .bnd Γ.sd⟩) = t.ent := Subst.set_self _ _ _
  unfold WFF.inst WFF.instE
  rw [WFF.subst_eqH, Term.subst_eta T _ _ _ _ (by rw [he]; exact t.ent_fits (.refl _))
    (Term.wfTy t), Term.subst_inst_wk, SubE.toTermT_congr he _ _ (t.ent_fits (.refl _))
    (Term.wfTy t), SubE.toTermT_ent]

/-- ⭐**Symmetry of `≡`.** -/
def Proof.Raw.eqH_symm {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {t s : Term σ Γ.toView T}
    (p : Proof.Raw σ Γ H (WFF.eqH T t s)) : Proof.Raw σ Γ H (WFF.eqH T s t) :=
  Proof.Raw.cast (WFF.inst_eqHL (hT := Term.wfTy t) t s)
    (Proof.Raw.leibniz p (Proof.Raw.cast (WFF.inst_eqHL t t).symm
      ((Proof.Raw.eqH_refl T t).addHyps fun _ h => by cases h)))

/-- ⭐**Transitivity of `≡`.** -/
def Proof.Raw.eqH_trans {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {t s r : Term σ Γ.toView T}
    (p : Proof.Raw σ Γ H (WFF.eqH T t s)) (q : Proof.Raw σ Γ H (WFF.eqH T s r)) :
    Proof.Raw σ Γ H (WFF.eqH T t r) :=
  Proof.Raw.cast (WFF.inst_eqHR (hT := Term.wfTy t) t r)
    (Proof.Raw.leibniz q (Proof.Raw.cast (WFF.inst_eqHR t s).symm p))

end V14
