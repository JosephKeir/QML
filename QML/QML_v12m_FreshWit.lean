import QML.QML_v12m_ProofSubst

/-!
# QML v12m — fresh witness conservativity

A witness root `w = free u` that no hypothesis mentions can be read as **absent** or as
**present with any given content** (docs §12.57, "fresh witness conservativity"; option (V)).
Both readings are a substitution from `Δ.addWit u X` back to `Δ` (`Subst.fillWit`): every
address to itself, the witness `w` to an optional value — `.absent` (`◇⁰_w χ ↦ ⊥`) or `.val t`
(`◇⁰_w χ ↦ χ[w.dia := t]`) — so `Proof.subst` carries a derivation over `Δ + w` to one over
`Δ`, and formulas not mentioning `w` are unchanged (`WFF.subst_fillWit_mono`).

* ⭐`Subst.fillWit`, `ok_fillWit`, `coh_fillWit` (index map `fillWitIdx`: below `w`, the value's).
* ⭐`WFF.subst_fillWit_absent`, `WFF.subst_fillWit_val`: the two readings of `◇⁰_w χ`.
* ⭐`Proof.fillWit`: a derivation over `Δ + w` from `w`-free hypotheses, read at an optional value.
* ⭐(a) `Proof.freshWit_absent`: `H, ¬◇⁰_w ⊤ ⊢ φ` gives `H ⊢ φ` (`φ`, `H` without `w`);
  ⭐(b) `Proof.freshWit_val`: `H, ◇⁰_w χ ⊢ φ` gives `H, χ[w.dia := t] ⊢ φ`, so `H ⊢ φ` whenever
  `H ⊢ χ[w.dia := t]` (`Proof.freshWit_val_of`).
-/

namespace V12M

variable [ModalSys] {σ : Signature}

/-- A witness of the extended context is the new root, or one of `Γ`'s (away from the root). -/
theorem Ctx.addWit_wit_cases {Γ : Ctx} {u : ℕ} {X : VarType} (hu : Γ.RootFresh (.free u))
    {y : VarSymb} {Y : VarType} (hy : (Γ.addWit u X).wit y = some Y) :
    (y = .root (.free u) ∧ Y = X) ∨ (y ≠ .root (.free u) ∧ y.rt ≠ .free u ∧ Γ.wit y = some Y) := by
  rcases Ctx.addWit_wit hy with hy' | h
  · have hrt : y.rt ≠ .free u := fun he => by rw [hu.wit y he] at hy'; cases hy'
    exact .inr ⟨fun he => hrt (by rw [he]; rfl), hrt, hy'⟩
  · exact .inl h

theorem WitE.okW_val {Δ : Ctx} {X : VarType} {a : Ann X} (t : Term σ Δ X a) :
    (WitE.val t).OkW X := rfl

namespace Subst

variable {Δ : Ctx}

/-- ⭐**Fill a fresh witness**: every address to itself, the witness root `free u` to `e` (an
    optional value, `.absent` or `.val t`), every other witness to itself. -/
def fillWit (Δ : Ctx) (u : ℕ) (e : WitE σ Δ) : Subst σ Δ where
  ty v := .ren v
  wit y := if y = .root (.free u) then e else .ren y

/-- The index map of `fillWit`: below the witness root, the value's indices (`WitE.idxAlong`);
    elsewhere the identity. -/
def fillWitIdx (u : ℕ) (e : WitE σ Δ) : VarSymb → VarSymb :=
  fun i => if i.rt = .free u then e.idxAlong i.path else i

theorem fillWit_wit_self (u : ℕ) (e : WitE σ Δ) :
    (fillWit Δ u e).wit (.root (.free u)) = e := if_pos rfl

theorem fillWit_wit_ne {u : ℕ} {e : WitE σ Δ} {y : VarSymb} (h : y ≠ .root (.free u)) :
    (fillWit Δ u e).wit y = .ren y := if_neg h

theorem at_fillWit (u : ℕ) (e : WitE σ Δ) : ∀ v, (fillWit Δ u e).at v = .ren v
  | .root _ => rfl
  | .step v s => by
      change (if s.isStruct then ((fillWit Δ u e).at v).proj s else SubE.ren (.step v s)) = _
      rw [at_fillWit u e v]
      split_ifs <;> rfl

theorem ok_fillWit {u : ℕ} {X : VarType} (hu : Δ.RootFresh (.free u)) {e : WitE σ Δ}
    (he : e.OkW X) : Ok (Δ.addWit u X) (fillWit Δ u e) := by
  refine ⟨fun v T hlp hv => (ok_idRen (σ := σ) (Δ := Δ)).ty v T hlp (Ctx.addWit_ty_some hv),
    fun _ y Y hy => ?_⟩
  rcases Ctx.addWit_wit_cases hu hy with ⟨rfl, rfl⟩ | ⟨hne, -, hy'⟩
  · rw [fillWit_wit_self]
    exact he
  · rw [fillWit_wit_ne hne]
    exact hy'

theorem coh_fillWit {u : ℕ} {X : VarType} (hu : Δ.RootFresh (.free u)) {e : WitE σ Δ}
    (he : e.OkW X) : Coh (fillWitIdx u e) (Δ.addWit u X) (fillWit Δ u e) := by
  have hnd : ∀ {y : VarSymb} {Y : VarType}, (Δ.addWit u X) (.step y .dia) = some Y →
      y ≠ .root (.free u) := fun {y} {Y} hyd he' => by
    subst he'
    replace hyd := Ctx.addWit_ty_some hyd
    rw [hu.ty _ rfl] at hyd
    cases hyd
  refine coh_of (ok_fillWit hu he) (fun v T hlp hv p _ => ?_) (fun _ y Y hy p _ _ => ?_)
    (fun _ y Y z hy hyd hz => ?_) (fun _ y Y z hy hyd hz _ => ?_)
    (fun y Y z _ _ hz => ?_) (fun y Y z hy hyd hz => ?_)
  · have hrt : v.rt ≠ .free u :=
      Ctx.ref_rt_ne hu ((Ctx.ref_nonproj Δ hlp).trans (Ctx.addWit_ty_some hv))
    change v.ext p = if (v.ext p).rt = .free u then _ else v.ext p
    rw [VarSymb.ext_rt, if_neg hrt]
  · rcases Ctx.addWit_wit_cases hu hy with ⟨rfl, -⟩ | ⟨hne, hrt, -⟩
    · rw [fillWit_wit_self]
      change e.idxAlong p = if ((VarSymb.root (.free u)).ext p).rt = .free u then
        e.idxAlong ((VarSymb.root (.free u)).ext p).path else _
      simp only [VarSymb.ext_rt, VarSymb.ext_path, VarSymb.rt, VarSymb.path, List.nil_append,
        if_true]
    · rw [fillWit_wit_ne hne]
      change y.ext p = if (y.ext p).rt = .free u then _ else y.ext p
      rw [VarSymb.ext_rt, if_neg hrt]
  · have hne := hnd hyd
    rw [fillWit_wit_ne hne] at hz ⊢
    have hz' : y = z := hz
    subst hz'
    rfl
  · have hne := hnd hyd
    rw [fillWit_wit_ne hne] at hz
    have hz' : y = z := hz
    subst hz'
    rcases Ctx.addWit_wit_cases hu hy with ⟨he', -⟩ | ⟨-, -, hy'⟩
    · exact absurd he' hne
    · exact ⟨Y, hy', (Ctx.addWit_ty_some hyd)⟩
  · rw [at_fillWit] at hz ⊢
    have hz' : y = z := hz
    subst hz'
    rfl
  · rw [at_fillWit] at hz
    have hz' : y = z := hz
    subst hz'
    replace hy := Ctx.addWit_witT_some hy
    exact ⟨Y, hy, (Ctx.addWit_ty_some hyd)⟩

end Subst

/-! ## Formulas without the witness are unchanged -/

section Fill

variable {Δ : Ctx} {u : ℕ} {X : VarType}

/-- ⭐**A formula not mentioning the fresh witness is unchanged** by filling it. -/
theorem WFF.subst_fillWit_mono (hu : Δ.RootFresh (.free u)) {e : WitE σ Δ} (he : e.OkW X)
    {d : ℕ} (hΔ : Δ.SlotsFrom d) (φ : WFF σ Δ d) :
    WFF.subst (Subst.fillWitIdx u e) (Subst.fillWit Δ u e) (Subst.ok_fillWit hu he)
      (Subst.coh_fillWit hu he) (hΔ.addWit u X) hΔ (WFF.mono (Ctx.le_addWit hu X) φ) = φ := by
  rw [WFF.subst_mono (Ctx.le_addWit hu X) _ _ _ hΔ (hΔ.addWit u X) hΔ φ,
    WFF.subst_ren (Ctx.Le.refl Δ) _ _ _ _ _ (fun v _ _ => Subst.at_fillWit u e v) φ
      (fun _ y _ hy => Subst.fillWit_wit_ne fun h => by
        subst h
        rw [hu.wit _ rfl] at hy
        cases hy),
    WFF.mono_refl]

theorem WFF.map_subst_fillWit_mono (hu : Δ.RootFresh (.free u)) {e : WitE σ Δ} (he : e.OkW X)
    [Δ.NoSlots] (L : List (WFF σ Δ 0)) :
    (L.map (WFF.mono (Ctx.le_addWit hu X))).map (WFF.subst (Subst.fillWitIdx u e)
      (Subst.fillWit Δ u e) (Subst.ok_fillWit hu he) (Subst.coh_fillWit hu he)
      (Ctx.NoSlots.slots.addWit u X) Ctx.NoSlots.slots) = L := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun φ _ => WFF.subst_fillWit_mono hu he _ φ

/-! ## The two readings of `◇⁰_w` -/

/-- ⭐**Read absent**, `◇⁰_w χ` is `⊥`. -/
theorem WFF.subst_fillWit_absent (hu : Δ.RootFresh (.free u)) {d : ℕ} (hΔ : Δ.SlotsFrom d)
    (hO : ModalSys.Opt = true) (hy : ∃ Y, (Δ.addWit u X).wit (.root (.free u)) = some Y)
    (χ : WFF σ ((Δ.addWit u X).optIn (.root (.free u))) d) :
    WFF.subst (Subst.fillWitIdx u .absent) (Subst.fillWit Δ u .absent)
      (Subst.ok_fillWit hu (X := X) trivial) (Subst.coh_fillWit hu trivial) (hΔ.addWit u X) hΔ
      (.optx hO .arrow (.root (.free u)) hy χ) = .bot :=
  WFF.subst_optx_absent _ _ _ _ _ _ hO _ hy χ
    (by rw [Subst.fillWit_wit_self]; rfl) (by rw [Subst.fillWit_wit_self]; rfl)

/-- ⭐**Read at a value** `t`, `◇⁰_w χ` is `χ` with the content `w.dia` sent to `t`. -/
theorem WFF.subst_fillWit_val (hu : Δ.RootFresh (.free u)) {d : ℕ} (hΔ : Δ.SlotsFrom d)
    (hO : ModalSys.Opt = true) {a : Ann X} (t : Term σ Δ X a)
    (hy : ∃ Y, (Δ.addWit u X).wit (.root (.free u)) = some Y)
    (χ : WFF σ ((Δ.addWit u X).optIn (.root (.free u))) d) :
    WFF.subst (Subst.fillWitIdx u (.val t)) (Subst.fillWit Δ u (.val t))
        (Subst.ok_fillWit hu (WitE.okW_val t)) (Subst.coh_fillWit hu (WitE.okW_val t))
        (hΔ.addWit u X) hΔ
        (.optx hO .arrow (.root (.free u)) hy χ) =
      WFF.subst (Subst.fillWitIdx u (.val t)) ((Subst.fillWit Δ u (.val t)).optVal _)
        (hy.elim fun _ hX => Subst.ok_optVal (Subst.ok_fillWit hu (WitE.okW_val t)) hO hX
          (by rw [Subst.fillWit_wit_self]; rfl))
        (hy.elim fun _ hX => Subst.coh_optVal (Subst.ok_fillWit hu (WitE.okW_val t))
          (Subst.coh_fillWit hu (WitE.okW_val t)) hO hX (by rw [Subst.fillWit_wit_self]; rfl))
        ((hΔ.addWit u X).optIn _) hΔ χ :=
  WFF.subst_optx_val _ _ _ _ _ _ hO _ hy χ
    (by rw [Subst.fillWit_wit_self]; rfl) (by rw [Subst.fillWit_wit_self]; rfl)

/-! ## Derivations read at a fresh witness -/

variable [Δ.Presented]

/-- ⭐**A derivation over `Δ + w` from `w`-free hypotheses, read at an optional value** `e` for
    `w`: the side hypotheses `L` read as well, the rest unchanged. -/
def Proof.fillWit (hu : Δ.RootFresh (.free u)) {e : WitE σ Δ} (he : e.OkW X)
    (L : List (WFF σ (Δ.addWit u X) 0)) {H : List (WFF σ Δ 0)} {φ : WFF σ Δ 0}
    (p : Proof σ (Δ.addWit u X) (L ++ H.map (WFF.mono (Ctx.le_addWit hu X)))
      (WFF.mono (Ctx.le_addWit hu X) φ)) :
    Proof σ Δ (L.map (WFF.subst (Subst.fillWitIdx u e) (Subst.fillWit Δ u e)
      (Subst.ok_fillWit hu he) (Subst.coh_fillWit hu he) (Ctx.NoSlots.slots.addWit u X)
      Ctx.NoSlots.slots) ++ H) φ := by
  have q := Proof.subst p (Subst.fillWit Δ u e) (Subst.ok_fillWit hu he)
    (Subst.coh_fillWit hu he) (Ctx.NoSlots.slots.addWit u X)
    fun hU => Subst.upOK_of_idHome (Γ := Δ.addWit u X) (θ := Subst.fillWit Δ u e)
      (Ctx.Le.refl Δ) rfl hU HEq.rfl (Subst.linkedSub_of_idHome hU HEq.rfl (fun h _ => h) id
        (fun hl hh => Ctx.Presented.homeBox hl hh) fun _ _ _ _ _ _ => rfl)
  rw [List.map_append, WFF.map_subst_fillWit_mono hu he,
    WFF.subst_fillWit_mono hu he] at q
  exact q

/-- ⭐**(a) Absent**: a `w`-free consequence of `H` and `¬◇⁰_w ⊤` follows from `H`. -/
def Proof.freshWit_absent (hu : Δ.RootFresh (.free u)) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {H : List (WFF σ Δ 0)} {φ : WFF σ Δ 0}
    (p : Proof σ (Δ.addWit u X)
      ((WFF.optx hO .arrow (.root (.free u)) ⟨X, Ctx.addWit_wit_of hO hk hu⟩ .top).neg ::
        H.map (WFF.mono (Ctx.le_addWit hu X))) (WFF.mono (Ctx.le_addWit hu X) φ)) :
    Proof σ Δ H φ := by
  have q := Proof.fillWit hu (e := .absent) trivial [_] p
  change Proof σ Δ ((WFF.subst _ _ _ _ _ _ (WFF.optx hO .arrow _ _ .top)).neg :: H) φ at q
  rw [WFF.subst_fillWit_absent hu _ hO] at q
  exact Proof.cut q (.imp_intro (Proof.lookup List.mem_cons_self))

/-- ⭐**(b) At a value**: `H, ◇⁰_w χ ⊢ φ` (`H`, `φ` without `w`) gives `H, χ[w.dia := t] ⊢ φ`. -/
def Proof.freshWit_val (hu : Δ.RootFresh (.free u)) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {a : Ann X} (t : Term σ Δ X a)
    (χ : WFF σ ((Δ.addWit u X).optIn (.root (.free u))) 0) {H : List (WFF σ Δ 0)}
    {φ : WFF σ Δ 0}
    (p : Proof σ (Δ.addWit u X)
      (WFF.optx hO .arrow (.root (.free u)) ⟨X, Ctx.addWit_wit_of hO hk hu⟩ χ ::
        H.map (WFF.mono (Ctx.le_addWit hu X))) (WFF.mono (Ctx.le_addWit hu X) φ)) :
    Proof σ Δ (WFF.subst (Subst.fillWitIdx u (.val t)) ((Subst.fillWit Δ u (.val t)).optVal _)
        (Subst.ok_optVal (Subst.ok_fillWit hu (WitE.okW_val t)) hO (Ctx.addWit_wit_of hO hk hu)
          (by rw [Subst.fillWit_wit_self]; rfl))
        (Subst.coh_optVal (Subst.ok_fillWit hu (WitE.okW_val t))
          (Subst.coh_fillWit hu (WitE.okW_val t)) hO
          (Ctx.addWit_wit_of hO hk hu) (by rw [Subst.fillWit_wit_self]; rfl))
        (Ctx.NoSlots.slots.addWit u X |>.optIn _) Ctx.NoSlots.slots χ :: H) φ := by
  have q := Proof.fillWit hu (WitE.okW_val t) [_] p
  rw [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    WFF.subst_fillWit_val hu _ hO t] at q
  exact q

/-- (b), discharged: if `H` proves the reading `χ[w.dia := t]`, `H, ◇⁰_w χ ⊢ φ` gives `H ⊢ φ`. -/
def Proof.freshWit_val_of (hu : Δ.RootFresh (.free u)) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {a : Ann X} (t : Term σ Δ X a)
    (χ : WFF σ ((Δ.addWit u X).optIn (.root (.free u))) 0) {H : List (WFF σ Δ 0)}
    {φ : WFF σ Δ 0}
    (p : Proof σ (Δ.addWit u X)
      (WFF.optx hO .arrow (.root (.free u)) ⟨X, Ctx.addWit_wit_of hO hk hu⟩ χ ::
        H.map (WFF.mono (Ctx.le_addWit hu X))) (WFF.mono (Ctx.le_addWit hu X) φ))
    (hχ : Proof σ Δ H (WFF.subst (Subst.fillWitIdx u (.val t))
      ((Subst.fillWit Δ u (.val t)).optVal _)
      (Subst.ok_optVal (Subst.ok_fillWit hu (WitE.okW_val t)) hO (Ctx.addWit_wit_of hO hk hu)
        (by rw [Subst.fillWit_wit_self]; rfl))
      (Subst.coh_optVal (Subst.ok_fillWit hu (WitE.okW_val t))
        (Subst.coh_fillWit hu (WitE.okW_val t)) hO
        (Ctx.addWit_wit_of hO hk hu) (by rw [Subst.fillWit_wit_self]; rfl))
      (Ctx.NoSlots.slots.addWit u X |>.optIn _) Ctx.NoSlots.slots χ)) :
    Proof σ Δ H φ :=
  Proof.cut (Proof.freshWit_val hu hO hk t χ p) hχ

end Fill

end V12M
