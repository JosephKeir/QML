import QML.QML_v12m_BRet

/-!
# QML v12m — strong B on the network: witness arrows

A witness child `k` of `p`, made for `◇_x φ`, is reached along `x`'s arrow, and its way home `k → p`
carries the returning-possibility invariant **along `x`** (`RetInvX`, docs §11.17): what `k` says
of its back-committed roots and of `x`'s content `cx` comes back to `p` as `◇_x[d ↦ t] Φ`.  It
subsumes the forward arrow's `□_x` transfer, and it is what lets a forward commitment along a
witness arrow be argued at the parent, where `x` has a name.

* `liftBodyX`, `RetInvX`: the invariant.
* `RetInvX.nil`: with nothing committed back it holds at birth, from the forward arrow's `□_x`
  transfer and `ret_new` along `x`.
-/

namespace V12M

namespace BArrow

variable [ModalSys] {σ : Signature} [ModalSys.NoFour]

/-! ## The invariant -/

/-- A witness body's context: the forward arrow's committed roots seen along `x`, with the bound
    object. -/
abbrev bodyCtxX (cls clt : List VarType) (x : VarSymb) : Ctx :=
  ((ctxOf clt).diaIn x).insert (.bnd 0) (.VTypeBox (bcT cls))

/-- ⭐A witness body read at the witness child: its items go along the forward arrow (`imgt`),
    `x`'s content to `cx`, and its bound object to the necessary object holding the
    back-committed roots' items. -/
noncomputable def liftBodyX {lv cls clt : List VarType} (hs : cls <:+ lv) {imgt : ℕ → ℕ}
    (himgt : ImgOk clt (ctxOf lv) imgt) {x : VarSymb} {X : VarType}
    (hx : (ctxOf clt).ref x = some (.VTypeDia X)) {cx : ℕ}
    (hcx : (ctxOf lv).ref (.root (.free cx)) = some X) (Φ : WFF σ (bodyCtxX cls clt x) 1) :
    WFF σ (ctxOf lv) 0 :=
  WFF.subst (Subst.setIdx (arrowXIdx imgt x cx) (.bnd 0) (liftEntry hs))
    ((arrowXS σ (ctxOf lv) imgt x cx).set (.bnd 0) (liftEntry hs))
    (Subst.ok_set (ok_arrowXS himgt hx hcx) rfl)
    (Subst.coh_set (ok_arrowXS himgt hx hcx) (coh_arrowXS himgt hx hcx)
      ((Ctx.NoSlots.slots (Γ := (ctxOf clt).diaIn x)).rootFresh (le_refl 0)) rfl)
    ((Ctx.NoSlots.slots (Γ := (ctxOf clt).diaIn x)).insert _) Ctx.NoSlots.slots Φ

/-- ⭐**The returning-possibility invariant along a witness** of a witness child `tk`'s way home to
    its parent `tp`: every body over the back-committed roots `cls` and the forward-committed roots
    `clt` seen along `x` that the child makes true is, at the parent, a returning possibility
    along `x`, valued at the tuple of the back images. -/
def RetInvX (hS : ModalSys.BStrong = true) (tk tp : NodeSt σ) (cls : List VarType)
    (imgs : ℕ → ℕ) (clt : List VarType) (imgt : ℕ → ℕ) (x : VarSymb) (X : VarType) (cx : ℕ) :
    Prop :=
  ∃ (hs : cls <:+ tk.l) (himgs : ImgOk cls (ctxOf tp.l) imgs) (ht : clt <:+ tp.l)
    (himgt : ImgOk clt (ctxOf tk.l) imgt) (hx : (ctxOf clt).ref x = some (.VTypeDia X))
    (hcx : (ctxOf tk.l).ref (.root (.free cx)) = some X),
    ∀ Φ : WFF σ (bodyCtxX cls clt x) 1, liftBodyX hs himgt hx hcx Φ ∈ tk.M →
      (OutLeg.pos x ⟨X, (ctxOf_le_of_suffix ht).ref hx⟩ : OutLeg (ctxOf tp.l)).ret hS
        (tupImgT cls imgs himgs).2
        (WFF.mono (((ctxOf_le_of_suffix ht).diaIn x).insert (.bnd 0) _) Φ) ∈ tp.M

/-- A non-slot variable of a witness body's context is an item, or `x`'s content. -/
theorem bodyX_item {cl clt : List VarType} {x v : VarSymb} {U : VarType}
    (hv : bodyCtxX cl clt x v = some U) (hvr : v ≠ .root (.bnd 0)) :
    (∃ u, v = .step u .box ∧ (ctxOf clt).ref u = some (.VTypeBox U)) ∨
      (v = .step x .dia ∧ (ctxOf clt).ref x = some (.VTypeDia U)) := by
  exact diaIn_item (Ctx.insert_ne_some hv hvr)

/-- `liftBodyX` is the body sent along the forward arrow under the slot, instantiated at the
    back-committed roots' necessary object. -/
theorem liftBodyX_eq_instantiate {lv cls clt : List VarType} (hs : cls <:+ lv) {imgt : ℕ → ℕ}
    (himgt : ImgOk clt (ctxOf lv) imgt) {x : VarSymb} {X : VarType}
    (hx : (ctxOf clt).ref x = some (.VTypeDia X)) {cx : ℕ}
    (hcx : (ctxOf lv).ref (.root (.free cx)) = some X) (Φ : WFF σ (bodyCtxX cls clt x) 1) :
    liftBodyX hs himgt hx hcx Φ = WFF.instantiate Ctx.NoSlots.slots
      (Term.boxtm (Term.mono (ctxOf_le_of_suffix hs).boxIn (tupT cls).2))
      (WFF.subst (VarSymb.shiftSlot (arrowXIdx imgt x cx) 0 0)
        ((arrowXS σ (ctxOf lv) imgt x cx).under 0 0 _ (Ctx.NoSlots.slots (Γ := ctxOf lv)).root)
        (Subst.ok_under (ok_arrowXS himgt hx hcx) _ (Ctx.NoSlots.slots (Γ := ctxOf lv)).root)
        (Subst.coh_under (ok_arrowXS himgt hx hcx) (coh_arrowXS himgt hx hcx)
          Ctx.NoSlots.slots _ (Ctx.NoSlots.slots (Γ := ctxOf lv)).root)
        ((Ctx.NoSlots.slots (Γ := (ctxOf clt).diaIn x)).insert _)
        ((Ctx.NoSlots.slots (Γ := ctxOf lv)).insert _) Φ) := by
  unfold WFF.instantiate WFF.substRoot liftBodyX
  refine (WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _ ?_ Φ).symm
  refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v T hlp hv => ?_
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    dsimp only [Subst.comp, Subst.under]
    rw [Subst.set_root, if_pos rfl]
    dsimp only [SubE.comp]
    change SubE.Sim T _ (Subst.single _ _ (.root (.bnd 0)))
    rw [show Subst.single (σ := σ) (Δ := ctxOf lv) (.bnd 0)
      (.tm (Term.boxtm (Term.mono (ctxOf_le_of_suffix hs).boxIn (tupT cls).2)))
        (.root (.bnd 0)) = _ from by slot_rfl]
    exact .refl _
  · rcases bodyX_item hv hvr with ⟨u, rfl, hu⟩ | ⟨rfl, _⟩
    · obtain ⟨r, hr, _, _⟩ := ref_rt hu
      dsimp only [Subst.comp, Subst.under]
      rw [Subst.set_ne _ _ hvr, if_neg hvr]
      change SubE.Sim T (.ren (itemImg imgt u)) ((Subst.single _ _).at (itemImg imgt u))
      rw [Subst.single_at_ne (by rw [itemAt_rt, hr]; exact fun h => by cases h)]
      exact .refl _
    · dsimp only [Subst.comp, Subst.under]
      rw [Subst.set_ne _ _ hvr, if_neg hvr]
      rw [show arrowXS σ (ctxOf lv) imgt x cx (x.step Step.dia) = .ren (.root (.free cx)) from
        if_pos rfl]
      change SubE.Sim T (.ren (.root (.free cx)))
        ((Subst.single _ _).at (.root (.free cx)))
      rw [Subst.single_at_ne (fun h => by cases h)]
      exact .refl _

/-! ## The invariant gives `□_x` transfer -/

omit [ModalSys.NoFour] in
/-- A formula as a body that does not use its bound slot. -/
def WFF.slotUp {Γ : Ctx} (hs : Γ.SlotsFrom 0) (T : VarType) (ψ : WFF σ Γ 0) :
    WFF σ (Γ.insert (.bnd 0) T) 1 :=
  WFF.subst id (Subst.idS σ (Γ.insert (.bnd 0) T)) (Subst.ok_idS_le (Ctx.le_insert hs.root T))
    (Subst.coh_idS_le (Ctx.le_insert hs.root T)) hs (hs.insert T) ψ

omit [ModalSys.NoFour] in
/-- Substituting into a body that does not use its slot substitutes into the formula. -/
theorem WFF.subst_slotUp {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom 0)
    {T : VarType} (θ : Subst σ Δ) (hθ : Subst.Ok (Γ.insert (.bnd 0) T) θ)
    (hc : Subst.Coh ι (Γ.insert (.bnd 0) T) θ) (hΔ : Δ.SlotsFrom d) (ψ : WFF σ Γ 0) :
    WFF.subst ι θ hθ hc (hs.insert T) hΔ (WFF.slotUp hs T ψ) =
      WFF.subst ι θ (hθ.restrict (Ctx.le_insert hs.root T))
        (hc.restrict (Ctx.le_insert hs.root T)) hs hΔ ψ :=
  WFF.subst_comp (Subst.idS σ _) θ θ _ _ hθ hc (hθ.restrict (Ctx.le_insert hs.root T))
    (hc.restrict (Ctx.le_insert hs.root T)) hs (hs.insert T) hΔ
    (Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v _ hlp _ => by
      change SubE.Sim _ _ (θ.at v)
      rw [Subst.at_nonproj θ hlp]
      exact .refl _) ψ
    (Subst.simHomes_comp_idL _ _ (fun hU => hc.home hU) rfl (fun _ => HEq.rfl) fun _ => rfl)

omit [ModalSys.NoFour] in
/-- Opening a binder over a weakened formula as a slot-free body is weakening. -/
theorem WFF.openFree_mono_slotUp {Γ Γ' : Ctx} {T : VarType} (h : Γ.Le Γ') (u : ℕ)
    (hu : Γ'.RootFresh (.free u)) (hs : Γ.SlotsFrom 0) (hs' : Γ'.SlotsFrom 0)
    (ψ : WFF σ Γ 0) :
    WFF.openFree u hu hs' (WFF.mono (h.insert (.bnd 0) T) (WFF.slotUp hs T ψ)) =
      WFF.weaken hu.root T (WFF.mono h ψ) := by
  unfold WFF.openFree WFF.weaken
  rw [WFF.subst_mono _ _ _ _ (hs.insert T), WFF.subst_slotUp,
    WFF.subst_ren ((h.trans (Ctx.le_insert hu.root T))) _ _ _ _ _
      (Subst.at_ren_of fun v U hlp hv => by
        have hvr : v ≠ .root (.bnd 0) := fun e => by
          subst e
          rw [hs.root] at hv
          cases hv
        rw [Subst.toFree_ne _ _ _ _ hvr]
        change ((Subst.idRen Γ') v).mono _ = _
        rw [← Subst.at_nonproj (Subst.idRen Γ') hlp, Subst.at_idRen]
        rfl) ψ (fun _ _ _ _ => rfl)
      (_hr := Subst.renHomes_of_id (h.trans (Ctx.le_insert hu.root T)) fun _ => HEq.rfl),
    WFF.mono_mono]

/-- A witness body that does not use the bound object, read at the child: the arrow's reading. -/
theorem liftBodyX_slotUp {lv cls clt : List VarType} (hs : cls <:+ lv) {imgt : ℕ → ℕ}
    (himgt : ImgOk clt (ctxOf lv) imgt) {x : VarSymb} {X : VarType}
    (hx : (ctxOf clt).ref x = some (.VTypeDia X)) {cx : ℕ}
    (hcx : (ctxOf lv).ref (.root (.free cx)) = some X) (ψ : WFF σ ((ctxOf clt).diaIn x) 0) :
    liftBodyX hs himgt hx hcx (WFF.slotUp Ctx.NoSlots.slots _ ψ) =
      WFF.subst (arrowXIdx imgt x cx) (arrowXS σ (ctxOf lv) imgt x cx) (ok_arrowXS himgt hx hcx)
        (coh_arrowXS himgt hx hcx) Ctx.NoSlots.slots Ctx.NoSlots.slots ψ := by
  unfold liftBodyX
  rw [WFF.subst_slotUp]
  refine WFF.subst_congr _ _ _ _ _ _ _ _
    (Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v T _ hv => ?_) ψ
  have hvr : v ≠ .root (.bnd 0) := fun h => by
    subst h
    rw [(Ctx.NoSlots.slots (Γ := (ctxOf clt).diaIn x)).root] at hv
    cases hv
  rw [Subst.set_ne _ _ hvr]
  exact .refl _

/-- ⭐**The invariant along `x` gives the forward arrow's `□_x` transfer.**  If `□_x ψ` held at
    the parent but `ψ` failed at the child, then `¬ψ`, a body not using the bound object, would
    be `◇_x[d ↦ t] ¬ψ` at the parent — so `◇_x ¬ψ`. -/
theorem RetInvX.transferX (hS : ModalSys.BStrong = true) {tk tp : NodeSt σ}
    {cls clt : List VarType} {imgs imgt : ℕ → ℕ} {x : VarSymb} {X : VarType} {cx : ℕ}
    (hk : Theory.IsMCS tk.M) (hp : Theory.IsMCS tp.M)
    (h : RetInvX hS tk tp cls imgs clt imgt x X cx) :
    ∃ (ht : clt <:+ tp.l) (himgt : ImgOk clt (ctxOf tk.l) imgt)
      (hx : (ctxOf clt).ref x = some (.VTypeDia X))
      (hcx : (ctxOf tk.l).ref (.root (.free cx)) = some X),
      TransferX tp.M clt (ctxOf_le_of_suffix ht) hx tk.M imgt himgt cx hcx := by
  obtain ⟨hs, _, ht, himgt, hx, hcx, hinv⟩ := h
  refine ⟨ht, himgt, hx, hcx, fun ψ hψ => ?_⟩
  by_contra hn
  have hle := ctxOf_le_of_suffix ht
  have hx' : ∃ Y, (ctxOf tp.l).ref x = some (.VTypeDia Y) := ⟨X, hle.ref hx⟩
  have hret := hinv (WFF.slotUp Ctx.NoSlots.slots _ (WFF.neg ψ)) (by
    rw [liftBodyX_slotUp]
    exact hk.neg_mem_iff.mpr hn)
  have hu := (ctxOf_fresh (l := tp.l) le_rfl).diaIn x
  have inner : Proof σ ((ctxOf tp.l).diaIn x)
      [WFF.ex (.VTypeBox (bcT cls)) (WFF.mono ((hle.diaIn x).insert (.bnd 0) _)
        (WFF.slotUp Ctx.NoSlots.slots _ (WFF.neg ψ)))]
      (WFF.neg (WFF.mono (hle.diaIn x) ψ)) := by
    refine Proof.ex_elim tp.l.length _ hu (φ := WFF.openFree tp.l.length hu Ctx.NoSlots.slots _)
      (Proof.conv (congrArg (WFF.ex _) (WFF.bindFree_openFree _ _ _ _).symm)
        (Proof.lookup List.mem_cons_self)) (Proof.conv ?_ (Proof.lookup List.mem_cons_self))
    rw [WFF.openFree_mono_slotUp]
    rfl
  have hdia : WFF.dia x hx' (WFF.neg (WFF.mono (hle.diaIn x) ψ)) ∈ tp.M :=
    hp.closed ⟨[_], fun y hy => by rw [List.mem_singleton.mp hy]; exact hret,
      ⟨Proof.imp_elim (Proof.ofSubset (fun _ h => absurd h List.not_mem_nil)
        (Proof.imp_intro (Proof.K_dia (Δ₁ := []) (Δ₂ := []) x hx' inner)))
        (Proof.ret_dia hS (.pos x hx') _ _ (Proof.lookup List.mem_cons_self))⟩⟩
  exact hp.neg_mem_iff.mp hψ hdia

/-! ## Birth -/

/-- ⭐**Nothing committed back: the invariant along `x` at birth.**  A body true at the child is
    `◇_x ∃d. Φ` at the parent — or else `□_x ¬∃d. Φ` would transfer to the child — and `ret_new`
    along `x` names the unit return. -/
theorem RetInvX.nil (hS : ModalSys.BStrong = true) (hB : ModalSys.B = true) {tk tp : NodeSt σ}
    {clt : List VarType} {imgs imgt : ℕ → ℕ} {x : VarSymb} {X : VarType} {cx : ℕ}
    (hk : Theory.IsMCS tk.M) (hp : Theory.IsMCS tp.M) (ht : clt <:+ tp.l)
    (himgt : ImgOk clt (ctxOf tk.l) imgt) (hx : (ctxOf clt).ref x = some (.VTypeDia X))
    (hcx : (ctxOf tk.l).ref (.root (.free cx)) = some X)
    (htr : TransferX tp.M clt (ctxOf_le_of_suffix ht) hx tk.M imgt himgt cx hcx) :
    RetInvX hS tk tp [] imgs clt imgt x X cx := by
  have hle := ctxOf_le_of_suffix ht
  have hx' : ∃ Y, (ctxOf tp.l).ref x = some (.VTypeDia Y) := ⟨X, hle.ref hx⟩
  refine ⟨List.nil_suffix, fun r hr => absurd hr (Nat.not_lt_zero r), ht, himgt, hx, hcx,
    fun Φ hΦ => ?_⟩
  by_contra hn
  have hbox : WFF.mono hle (WFF.boxx x ⟨X, hx⟩ (WFF.neg (WFF.ex (.VTypeBox (bcT [])) Φ))) ∈
      tp.M := by
    by_contra hb
    apply hn
    by_cases hd : WFF.dia x hx' (WFF.mono (hle.diaIn x) (WFF.ex (.VTypeBox (bcT [])) Φ)) ∈ tp.M
    · refine hp.closed ⟨[_], fun y hy => by rw [List.mem_singleton.mp hy]; exact hd, ⟨?_⟩⟩
      exact Proof.ret_new hS hB (.pos x hx') _ tp.l.length (ctxOf_fresh le_rfl)
        (Proof.lookup List.mem_cons_self) (Proof.lookup List.mem_cons_self)
    · exact absurd (hp.closed ⟨[_], fun y hy => by
        rw [List.mem_singleton.mp hy]; exact hp.neg_mem_iff.mpr hd,
        ⟨Proof.boxx_neg_of_not_dia x hx' _⟩⟩) hb
  have hneg := htr _ hbox
  refine hk.1 ⟨[_, _], fun y hy => ?_, ⟨Proof.imp_elim (Proof.lookup List.mem_cons_self)
    (Proof.ex_intro _ _ (Proof.conv (liftBodyX_eq_instantiate List.nil_suffix himgt hx hcx Φ)
      (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))))⟩⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hneg
  · rw [List.mem_singleton.mp hy]
    exact hΦ

/-! ## The witnessed unit's base form -/

omit [ModalSys.NoFour] in
/-- Some arrow of `x` returns home with `ψ` impossible: `◇_x[t] (¬U ∧ U)` is absurd. -/
def Proof.retx_absurd {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
    {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (t : Term σ Γ A a) (U : WFF σ ((Γ.diaIn x).insert (.bnd 0) (.VTypeBox A)) 1) {u : ℕ}
    (hu : Γ.RootFresh (.free u)) (p : Proof σ Γ Δ (WFF.retx hS x hx t (WFF.and (WFF.neg U) U))) :
    Proof σ Γ Δ .bot := by
  have hd := Proof.ret_dia hS (.pos x hx) t _ p
  have q : Proof σ (Γ.diaIn x) [WFF.ex (.VTypeBox A) (WFF.and (WFF.neg U) U)] .bot := by
    refine Proof.ex_elim u (.VTypeBox A) (hu.diaIn x)
      (φ := WFF.openFree u (hu.diaIn x) Ctx.NoSlots.slots (WFF.and (WFF.neg U) U)) (ψ := .bot)
      (Proof.conv (congrArg (WFF.ex _) (WFF.bindFree_openFree _ _ _ _).symm)
        (Proof.lookup List.mem_cons_self)) ?_
    exact Proof.imp_elim (Proof.and_elim_l (Proof.lookup List.mem_cons_self))
      (Proof.and_elim_r (Proof.lookup List.mem_cons_self))
  exact Proof.dia_bot x hx (Proof.imp_elim (Proof.ofSubset (fun _ h => by simp at h)
    (Proof.imp_intro (Proof.K_dia x hx (Δ₁ := []) (Δ₂ := []) q))) hd)

omit [ModalSys.NoFour] in
/-- Weakening the witnessed unit's conjunct weakens its terms. -/
theorem WFF.mono_unitBodyW {Γ Γ' : Ctx} [Γ.NoSlots] [Γ'.NoSlots] (h : Γ.Le Γ')
    (hS : ModalSys.BStrong = true) {x : VarSymb} {C A X : VarType} {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀) {b₀ : Ann X} (u : Term σ (Γ.diaIn x) X b₀)
    (θ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd C (RShape.wit (.box A) X).ty)) 1) :
    WFF.mono ((h.diaIn x).insert (.bnd 0) (.VTypeBox C)) (WFF.unitBodyW hS sb u θ) =
      WFF.unitBodyW hS (Term.mono h.boxIn sb) (Term.mono (h.diaIn x) u) θ := by
  unfold WFF.unitBodyW
  refine WFF.retS_congr' hS _ ?_ ?_
  · change Term.pair (Term.mono _ (Term.mono _ sb)) (Term.mono _ (Term.mono _ u)) =
      Term.pair (Term.mono _ (Term.mono _ sb)) (Term.mono _ (Term.mono _ u))
    simp only [Term.mono_mono]
  · rw [WFF.mono_holeAt _ _ ((((Ctx.NoSlots.slots (Γ := Γ'.diaIn x)).insert _).boxIn).insert _)]
    change WFF.holeAt _ (Term.pair (Term.mono _ (Term.eta _ _ _)) (Term.mono _ (Term.eta _ _ _)))
      θ = _
    rw [Term.mono_eta, Term.mono_eta]

omit [ModalSys.NoFour] in
/-- The witnessed unit's base body, in `x`'s view: `◇[d ↦ sb, e ⇝ u] θ(⟨d, e⟩)`. -/
def WFF.unitBaseW {Γ : Ctx} [Γ.NoSlots] (hS : ModalSys.BStrong = true) {x : VarSymb}
    {A X : VarType} {a₀ : Ann A} (sb : Term σ Γ.boxIn A a₀) {b₀ : Ann X}
    (u : Term σ (Γ.diaIn x) X b₀)
    (θ : WFF σ (Ctx.empty.insert (.bnd 0) (RShape.wit (.box A) X).ty) 1) :
    WFF σ (Γ.diaIn x) 0 :=
  WFF.retS hS (.wit (.box A) X) (Term.pair (Term.mono (Ctx.le_boxIn_diaIn Γ x) sb) u)
    (WFF.holeAt ((Ctx.NoSlots.slots (Γ := (Γ.diaIn x).boxIn)).insert _)
      (Term.eta (.root (.bnd 0)) _ (Ctx.ref_insert_root _ (.bnd 0) _)) θ)

omit [ModalSys.NoFour] in
/-- Instantiating the unused slot of `unitBodyW hS sb u (holeSnd θ)` gives the base body. -/
theorem WFF.instantiate_unitBodyW_holeSnd {Γ : Ctx} [Γ.NoSlots] (hS : ModalSys.BStrong = true)
    {x : VarSymb} {C A X : VarType} {a₀ : Ann A} (sb : Term σ Γ.boxIn A a₀) {b₀ : Ann X}
    (u : Term σ (Γ.diaIn x) X b₀)
    (θ : WFF σ (Ctx.empty.insert (.bnd 0) (RShape.wit (.box A) X).ty) 1)
    {c : Ann (.VTypeBox C)} (t : Term σ (Γ.diaIn x) (.VTypeBox C) c) :
    WFF.instantiate Ctx.NoSlots.slots t (WFF.unitBodyW hS sb u (WFF.holeSnd (C := C) θ)) =
      WFF.unitBaseW hS sb u θ := by
  unfold WFF.unitBodyW WFF.unitBaseW
  rw [WFF.holeAt_pair_holeSnd]
  unfold WFF.instantiate WFF.substRoot
  refine WFF.retS_congr hS _ (sig_pair ?_ ?_) ?_
  · rw [← Term.mono_mono (Ctx.le_boxIn_diaIn Γ x)
      (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ.diaIn x)).root _)]
    exact Term.subst_single_mono_sig t _
  · exact Term.subst_single_mono_sig t u
  · rw [WFF.subst_holeAt]
    refine WFF.holeAt_congr _ ?_ θ
    exact Term.subst_eta_renAt _ _ _ _ _ _ _ _ (Subst.under_at_slot _ _ _ _ _)

omit [ModalSys.NoFour] in
/-- ⭐**The witnessed unit's base form**: what holds of `□sb` and the witness holds, along every
    arrow of `x`, of the way home bringing back `sb` and the witness with content `u`.  As
    `ret_unit_base`: otherwise some arrow of `x` has a unit refuting the conjunct; `ret_new` along
    `x` names its return, and `ret_unitW` there asserts the very conjunct its body refutes. -/
def Proof.ret_unitW_base {Γ : Ctx} [Γ.Presented] {Δ : List (WFF σ Γ 0)}
    (hS : ModalSys.BStrong = true) (hB : ModalSys.B = true) {x : VarSymb}
    (hx : ∃ X', Γ.ref x = some (.VTypeDia X')) {A X : VarType} {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀) {b₀ : Ann X} (u : Term σ (Γ.diaIn x) X b₀)
    (θ : WFF σ (Ctx.empty.insert (.bnd 0) (RShape.wit (.box A) X).ty) 1)
    (p : Proof σ Γ Δ (WFF.holeRead (Term.pair (Term.boxtm sb) (Term.diatm x hx u)) θ)) :
    Proof σ Γ Δ (WFF.boxx x hx (WFF.unitBaseW hS sb u θ)) := by
  refine Proof.byContra ?_
  have qR : Proof σ (Γ.diaIn x)
      [WFF.neg (WFF.ex (.VTypeBox .VTypeOne)
        (WFF.neg (WFF.unitBodyW hS sb u (WFF.holeSnd (C := .VTypeOne) θ))))]
      (WFF.unitBaseW hS sb u θ) := by
    refine Proof.byContra (Proof.imp_elim (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
      (Proof.ex_intro _ (Term.boxtm Term.unit) (Proof.conv ?_ (Proof.lookup List.mem_cons_self))))
    exact congrArg WFF.neg
      (WFF.instantiate_unitBodyW_holeSnd hS sb u θ (Term.boxtm Term.unit)).symm
  have q : Proof σ (Γ.diaIn x) [WFF.neg (WFF.unitBaseW hS sb u θ)]
      (WFF.ex (.VTypeBox .VTypeOne)
        (WFF.neg (WFF.unitBodyW hS sb u (WFF.holeSnd (C := .VTypeOne) θ)))) :=
    Proof.byContra (Proof.imp_elim (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
      (Proof.ofSubset (fun y hy => by rw [List.mem_singleton.mp hy]; exact List.mem_cons_self) qR))
  have hdn : Proof σ Γ (WFF.neg (WFF.boxx x hx (WFF.unitBaseW hS sb u θ)) :: Δ)
      (WFF.dia x hx (WFF.neg (WFF.unitBaseW hS sb u θ))) :=
    Proof.byContra (Proof.imp_elim (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
      (Proof.lookup List.mem_cons_self))
  have hd : Proof σ Γ (WFF.neg (WFF.boxx x hx (WFF.unitBaseW hS sb u θ)) :: Δ)
      ((OutLeg.pos x hx : OutLeg Γ).dia (WFF.ex (.VTypeBox .VTypeOne)
        (WFF.neg (WFF.unitBodyW hS sb u (WFF.holeSnd (C := .VTypeOne) θ))))) :=
    Proof.imp_elim (Proof.ofSubset (fun _ h => by simp at h)
      (Proof.imp_intro (Proof.K_dia x hx (Δ₁ := []) (Δ₂ := []) q))) hdn
  refine Proof.ret_new hS hB (.pos x hx) _ _ (Ctx.Presented.fresh_bound _ le_rfl) hd ?_
  have hle := Ctx.le_insert (Ctx.Presented.fresh_bound (Γ := Γ) _ le_rfl).root .VTypeOne
  have hx' : ∃ X', (Γ.insert (.free (Ctx.Presented.bound Γ)) .VTypeOne).ref x =
      some (.VTypeDia X') := hx.imp fun _ hX => hle.ref hX
  have r₁ : Proof σ (Γ.insert (.free (Ctx.Presented.bound Γ)) .VTypeOne)
      [WFF.retx hS x hx'
        (Term.eta (.root (.free (Ctx.Presented.bound Γ))) _ (Ctx.ref_insert_root _ _ _))
        (WFF.mono ((hle.diaIn x).insert (.bnd 0) _)
          (WFF.neg (WFF.unitBodyW hS sb u (WFF.holeSnd (C := .VTypeOne) θ))))]
      (WFF.retx hS x hx'
        (Term.eta (.root (.free (Ctx.Presented.bound Γ))) _ (Ctx.ref_insert_root _ _ _))
        (WFF.neg (WFF.unitBodyW hS (Term.mono hle.boxIn sb) (Term.mono (hle.diaIn x) u)
          (WFF.holeSnd (C := .VTypeOne) θ)))) := by
    refine Proof.conv ?_ (Proof.lookup List.mem_cons_self)
    refine congrArg (WFF.retx hS x hx' _) ?_
    change WFF.imp (WFF.mono _ _) .bot = _
    rw [WFF.mono_unitBodyW hle]
  have r₂ : Proof σ (Γ.insert (.free (Ctx.Presented.bound Γ)) .VTypeOne) (Δ.map (WFF.mono hle))
      (WFF.holeRead (Term.pair
          (Term.eta (.root (.free (Ctx.Presented.bound Γ))) _ (Ctx.ref_insert_root _ _ _))
          (Term.pair (Term.boxtm (Term.mono hle.boxIn sb))
            (Term.diatm x hx' (Term.mono (hle.diaIn x) u))))
        (WFF.holeSnd (C := .VTypeOne) θ)) := by
    refine Proof.conv ?_ (Proof.mono hle p)
    rw [WFF.holeRead_eq_holeAt, WFF.holeRead_eq_holeAt, WFF.mono_holeAt _ _ Ctx.NoSlots.slots,
      WFF.holeAt_pair_holeSnd]
    rfl
  exact Proof.retx_absurd hS hx' _ _ (Ctx.Presented.fresh_bound _ le_rfl)
    (Proof.ret_unitW hS hx' _ _ _ _ _
      (Proof.ofSubset (fun y hy => by rw [List.mem_singleton.mp hy]; exact List.mem_cons_self) r₁)
      (Proof.ofSubset (fun y hy => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)) r₂))

end BArrow

end V12M
