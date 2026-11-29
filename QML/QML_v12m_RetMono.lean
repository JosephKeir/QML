import QML.QML_v12m_ProofSubst

/-!
# QML v12m — weakening commutes with the strong T hypothesis

The canonical model for strong T adds, for a term `t`, a fresh witness `c` together with the `Here`
atom saying `c` is realised by `t`, at every later stage.  A derivation at a later stage uses that
sentence *lifted* along stage inclusions, while the rule `T_dia` wants it as the atom at that stage.
The lemmas here identify the two:

* `WFF.collapse_mono`: collapsing commutes with weakening (the term version is
  `Term.collapse_mono`);
* `WFF.mono_instantiate`, `WFF.mono_hereRead`: the `here` reading commutes with weakening;
* `WFF.mono_viewRead`, `WFF.mono_bindFree`: renamings commute with weakening;
* ⭐`WFF.mono_hereAt_of_le` and `WFF.mono_hereAt`: so does the atom, along any inclusion that keeps
  the witness declared, and along one that declares it.
-/

namespace V12M

variable [ModalSys]

namespace Subst

variable {σ : Signature} {Δ : Ctx}

end Subst

variable {σ : Signature}

/-! ## Collapsing commutes with weakening -/

theorem Rel.collapse_mono {k : ℕ} {Γ₁ Γ₂ Γ₁' Γ₂' : Ctx}
    (h : Ctx.Collapses k Γ₁ Γ₂) (h' : Ctx.Collapses k Γ₁' Γ₂') (l₁ : Γ₁.Le Γ₁')
    (l₂ : Γ₂.Le Γ₂') : ∀ {n : ℕ} (ρ : Rel σ Γ₁ n),
      Rel.collapse h' (Rel.mono l₁ ρ) = Rel.mono l₂ (Rel.collapse h ρ)
  | _, .R _ => rfl
  | _, .eval ρ t => by
      change Rel.eval (Rel.collapse h' (Rel.mono l₁ ρ)) (Term.collapse h' (Term.mono l₁ t)) = _
      rw [Rel.collapse_mono h h' l₁ l₂ ρ, Term.collapse_mono h h' l₁ l₂ t]
      rfl

theorem WFF.collapse_mono : ∀ {k : ℕ} {Γ₁ Γ₂ Γ₁' Γ₂' : Ctx} {d : ℕ}
    (h : Ctx.Collapses k Γ₁ Γ₂) (h' : Ctx.Collapses k Γ₁' Γ₂') (l₁ : Γ₁.Le Γ₁')
    (l₂ : Γ₂.Le Γ₂') (hs : Γ₁.SlotsFrom d) (hs' : Γ₁'.SlotsFrom d) (φ : WFF σ Γ₁ d),
    WFF.collapse h' hs' (WFF.mono l₁ φ) = WFF.mono l₂ (WFF.collapse h hs φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, _, _, .atom ρ =>
      congrArg WFF.atom (Rel.collapse_mono h h' l₁ l₂ ρ)
  | _, _, _, _, _, _, h, h', l₁, l₂, _, _, .eq t s =>
      congrArg₂ WFF.eq (Term.collapse_mono h h' l₁ l₂ t) (Term.collapse_mono h h' l₁ l₂ s)
  | _, _, _, _, _, _, _, _, _, _, _, _, .top => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, .bot => rfl
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .and φ ψ =>
      congrArg₂ WFF.and (WFF.collapse_mono h h' l₁ l₂ hs hs' φ)
        (WFF.collapse_mono h h' l₁ l₂ hs hs' ψ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .or φ ψ =>
      congrArg₂ WFF.or (WFF.collapse_mono h h' l₁ l₂ hs hs' φ)
        (WFF.collapse_mono h h' l₁ l₂ hs hs' ψ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .imp φ ψ =>
      congrArg₂ WFF.imp (WFF.collapse_mono h h' l₁ l₂ hs hs' φ)
        (WFF.collapse_mono h h' l₁ l₂ hs hs' ψ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .all T φ =>
      congrArg (WFF.all T) (WFF.collapse_mono (h.insert (hs.rootFresh le_rfl) T)
        (h'.insert (hs'.rootFresh le_rfl) T) (l₁.insert _ T) (l₂.insert _ T) (hs.insert T)
        (hs'.insert T) φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .ex T φ =>
      congrArg (WFF.ex T) (WFF.collapse_mono (h.insert (hs.rootFresh le_rfl) T)
        (h'.insert (hs'.rootFresh le_rfl) T) (l₁.insert _ T) (l₂.insert _ T) (hs.insert T)
        (hs'.insert T) φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .box φ =>
      congrArg WFF.box (WFF.collapse_mono h.boxIn h'.boxIn l₁.boxIn l₂.boxIn hs.boxIn hs'.boxIn φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .dia x _ φ => by
      simp only [WFF.collapse, WFF.mono]
      rw [WFF.collapse_mono (h.diaIn x) (h'.diaIn x) (l₁.diaIn x) (l₂.diaIn _) (hs.diaIn x)
        (hs'.diaIn x) φ]
  | 0, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .optx hO .arrow y hy φ => by
      obtain ⟨X, hX⟩ := hy
      simp only [WFF.collapse, WFF.mono]
      rw [WFF.collapse_mono (h.optIn_zero hO hX) (h'.optIn_zero hO (l₁.wit _ _ hX)) (l₁.optIn y)
        (l₂.optInT y) (hs.optIn y) (hs'.optIn y) φ]
  | _, _, _, _, _, _, _, _, _, _, _, _, .up hU _ _ => by up_off hU
  | _ + 1, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .optx _ .arrow y hy φ => by
      obtain ⟨X, hX⟩ := hy
      simp only [WFF.collapse, WFF.mono]
      rw [WFF.collapse_mono (h.optIn_succ hX) (h'.optIn_succ (l₁.wit _ _ hX)) (l₁.optIn y)
        (l₂.optIn _) (hs.optIn y) (hs'.optIn y) φ]
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .optx _ .ident y hy φ => by
      obtain ⟨X, hX⟩ := hy
      simp only [WFF.collapse, WFF.mono]
      rw [WFF.collapse_mono (h.optInT hX) (h'.optInT (l₁.witT hX)) (l₁.optInT y)
        (l₂.optInT _) (hs.optInT y) (hs'.optInT y) φ]
  | _, _, _, _, _, _, h, h', l₁, l₂, _, _, .here hT s t hO =>
      WFF.here_congr' hT (Term.collapse_mono h h' l₁ l₂ s) (Term.collapse_mono h h' l₁ l₂ t)
  | _, _, _, _, _, _, h, h', l₁, l₂, _, _, .back hB L s t =>
      WFF.back_congr' hB L (Term.collapse_mono h h' l₁ l₂ s) (Term.collapse_mono h h' l₁ l₂ t)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .retS hB S t Φ =>
      WFF.retS_congr' hB S (Term.collapse_mono h h' l₁ l₂ t)
        (WFF.collapse_mono (h.boxIn.insert (hs.boxIn.rootFresh le_rfl) _)
          (h'.boxIn.insert (hs'.boxIn.rootFresh le_rfl) _) (l₁.boxIn.insert _ _)
          (l₂.boxIn.insert _ _) (hs.boxIn.insert _) (hs'.boxIn.insert _) Φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .retxS hB y _ S t Φ =>
      WFF.retxS_congr' hB _ _ S (Term.collapse_mono h h' l₁ l₂ t)
        (WFF.collapse_mono ((h.diaIn y).insert ((hs.diaIn y).rootFresh le_rfl) _)
          ((h'.diaIn y).insert ((hs'.diaIn y).rootFresh le_rfl) _) ((l₁.diaIn y).insert _ _)
          ((l₂.diaIn _).insert _ _) ((hs.diaIn y).insert _) ((hs'.diaIn y).insert _) Φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .link hV hF t Φ =>
      WFF.link_congr' hV hF (Term.collapse_mono h h' l₁ l₂ t)
        (WFF.collapse_mono (h.boxIn.insert (hs.boxIn.rootFresh le_rfl) _)
          (h'.boxIn.insert (hs'.boxIn.rootFresh le_rfl) _) (l₁.boxIn.insert _ _)
          (l₂.boxIn.insert _ _) (hs.boxIn.insert _) (hs'.boxIn.insert _) Φ)
  | _, _, _, _, _, _, h, h', l₁, l₂, hs, hs', .linkx hV hF y _ t Φ =>
      WFF.linkx_congr' hV hF _ _ (Term.collapse_mono h h' l₁ l₂ t)
        (WFF.collapse_mono ((h.diaIn y).insert ((hs.diaIn y).rootFresh le_rfl) _)
          ((h'.diaIn y).insert ((hs'.diaIn y).rootFresh le_rfl) _) ((l₁.diaIn y).insert _ _)
          ((l₂.diaIn _).insert _ _) ((hs.diaIn y).insert _) ((hs'.diaIn y).insert _) Φ)

/-! ## The two readings, and binding, commute with weakening -/

/-- Instantiating commutes with weakening. -/
theorem WFF.mono_instantiate {Γ Γ' : Ctx} (h : Γ.Le Γ') (hs : Γ.SlotsFrom 0)
    (hs' : Γ'.SlotsFrom 0) {T : VarType} {a : Ann T} (t : Term σ Γ T a)
    (φ : WFF σ (Γ.insert (.bnd 0) T) 1) :
    WFF.mono h (WFF.instantiate hs t φ) =
      WFF.instantiate hs' (Term.mono h t) (WFF.mono (h.insert (.bnd 0) T) φ) := by
  unfold WFF.instantiate WFF.substRoot
  rw [WFF.mono_subst, WFF.subst_mono]
  refine WFF.subst_congr _ _ _ _ _ _ _ _ ?_ φ
  refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_
  intro v U _ _
  rw [Subst.mono_apply]
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    rw [Subst.single_root, Subst.single_root]
    exact .refl _
  · rw [Subst.single_ne _ hvr, Subst.single_ne _ hvr]
    exact .refl _

theorem WFF.mono_hereRead {Γ Γ' : Ctx} [Γ.NoSlots] [Γ'.NoSlots] (hT : ModalSys.T = true)
    (h : Γ.Le Γ') {A : VarType} {a : Ann A} (t : Term σ Γ A a)
    (ψ : WFF σ (Γ.boxIn.insert (.bnd 0) A) 1) :
    WFF.mono h (WFF.hereRead hT t ψ) =
      WFF.hereRead hT (Term.mono h t) (WFF.mono (h.boxIn.insert (.bnd 0) A) ψ) := by
  unfold WFF.hereRead
  rw [WFF.mono_instantiate h _ Ctx.NoSlots.slots t,
    ← WFF.collapse_mono _
      ((Ctx.collapses_boxIn_self hT Γ').insert
        ((Ctx.NoSlots.slots (Γ := Γ'.boxIn)).rootFresh (le_refl 0)) A)
      (h.boxIn.insert _ A) (h.insert _ A) _ ((Ctx.NoSlots.slots (Γ := Γ'.boxIn)).insert A) ψ]

theorem WFF.mono_viewRead {Γ Γ' : Ctx} [Γ.NoSlots] [Γ'.NoSlots] (h : Γ.Le Γ') {c : ℕ}
    (hc : Γ.RootFresh (.free c)) (hc' : Γ'.RootFresh (.free c)) (A : VarType)
    (ψ : WFF σ (Γ.boxIn.insert (.bnd 0) A) 1) (hk : ModalSys.keepOpt = false := by keepopt_off) :
    WFF.mono ((h.insert (.free c) (.VTypeDia A)).diaIn (.root (.free c)))
        (WFF.viewRead c hc A ψ hk) =
      WFF.viewRead c hc' A (WFF.mono (h.boxIn.insert (.bnd 0) A) ψ) hk := by
  unfold WFF.viewRead WFF.renameRoot
  rw [WFF.mono_subst, WFF.subst_mono]
  refine WFF.subst_congr _ _ _ _ _ _ _ _ ?_ ψ (Subst.SimHomes.mono_id _ (fun hU =>
    ⟨fun _ => rfl, Ctx.HomeIncl.some_iff.mpr ⟨(Ctx.le_insert hc.root (.VTypeDia A)).ty,
      (Ctx.le_insert hc.root (.VTypeDia A)).wit, (Ctx.le_insert hc.root (.VTypeDia A)).home hU⟩⟩)
    (fun _ => rfl) fun _ => rfl)
  refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_
  intro v U _ _
  rw [Subst.mono_apply]
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    rw [Subst.single_root, Subst.single_root]
    exact .refl _
  · rw [Subst.single_ne _ hvr, Subst.single_ne _ hvr]
    exact .refl _

theorem WFF.mono_bindFree {Γ Γ' : Ctx} (h : Γ.Le Γ') {u : ℕ} (hu : Γ.RootFresh (.free u))
    (hu' : Γ'.RootFresh (.free u)) (hs : Γ.SlotsFrom 0) (hs' : Γ'.SlotsFrom 0) (T : VarType)
    (φ : WFF σ (Γ.insert (.free u) T) 0) :
    WFF.mono (h.insert (.bnd 0) T) (WFF.bindFree u hu hs T φ) =
      WFF.bindFree u hu' hs' T (WFF.mono (h.insert (.free u) T) φ) := by
  unfold WFF.bindFree WFF.renameRoot
  rw [WFF.mono_subst, WFF.subst_mono]
  refine WFF.subst_congr _ _ _ _ _ _ _ _ ?_ φ
  refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_
  intro v U _ _
  rw [Subst.mono_apply]
  by_cases hvr : v = .root (.free u)
  · subst hvr
    rw [Subst.single_root, Subst.single_root]
    exact .refl _
  · rw [Subst.single_ne _ hvr, Subst.single_ne _ hvr]
    exact .refl _

/-- ⭐Weakening commutes with the `Here` atom, along **any** inclusion that keeps the witness
    declared: `mono` of `here` is `here` of the two `mono`s, and the subject is an η-expansion
    (`Term.mono_eta`).  The declarations are propositions, so which proof each side carries does not
    matter.  This is all the old `WFF.mono_retHyp` amounted to, for the new rule. -/
theorem WFF.mono_hereAt_of_le {Γ Γ' : Ctx} (hT : ModalSys.T = true) {hO : ModalSys.Opt = false}
    (h : Γ.Le Γ') {A : VarType}
    (x : VarSymb) (hx : Γ.ref x = some (.VTypeDia A))
    (hx' : Γ'.ref x = some (.VTypeDia A))
    {a : Ann A} (t : Term σ Γ A a) :
    WFF.mono h (WFF.hereAt hT x hx t : WFF σ Γ 0) = WFF.hereAt hT x hx' (Term.mono h t) :=
  WFF.here_congr' hT (Term.mono_eta _ _ _ _) rfl

/-- The same at a declaration the inclusion itself makes, as `Proof.T_dia` states it. -/
theorem WFF.mono_hereAt {Γ Γ' : Ctx} (hT : ModalSys.T = true) {hO : ModalSys.Opt = false}
    (h : Γ.Le Γ') {A : VarType}
    {a : Ann A} (t : Term σ Γ A a) {c : ℕ} (hc : Γ.RootFresh (.free c))
    (hc' : Γ'.RootFresh (.free c)) :
    WFF.mono (h.insert (.free c) (.VTypeDia A))
        (WFF.hereAt hT (.root (.free c)) (Ctx.ref_insert_root Γ (.free c) (.VTypeDia A))
          (Term.weaken hc.root (.VTypeDia A) t) : WFF σ (Γ.insert (.free c) (.VTypeDia A)) 0) =
      WFF.hereAt hT (.root (.free c)) (Ctx.ref_insert_root Γ' (.free c) (.VTypeDia A))
        (Term.weaken hc'.root (.VTypeDia A) (Term.mono h t)) := by
  refine WFF.here_congr' hT (Term.mono_eta _ _ _ _) ?_
  simp only [Term.weaken]
  rw [Term.mono_mono, Term.mono_mono]

end V12M
