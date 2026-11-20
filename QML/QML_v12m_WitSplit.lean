import QML.QML_v12m_LeibnizH
import QML.QML_v12m_SubstEta

/-!
# QML v12m — the case split on a witness

A witness `y` of a presented context (in the realisation, a witness of the parent's `□` view,
docs §12.57, "the parent-side case split") is absent or present, and present with a named content:
every formula is equivalent to its reading at `y`'s absence, given that `y` is absent, and to its
reading at a value `c`, given that `y`'s content is `≡ c` (route (L): `Proof.substEqH` with
`WitE.EqH.none`/`val`).

* ⭐`Subst.setWit Δ y e`: every address to itself, the witness `y` to the entry `e`, every other
  witness to itself; index map `setWitIdx` (below `y.dia`, the entry's indices).  `ok_setWit`,
  `coh_setWit`, under `Ctx.ContentFree Γ y` (nothing else `Γ` declares or witnesses lies in `y`'s
  content: true in a `□` view with `y` unopened).
* ⭐`WFF.subst_setWit_eta`: at `y ↦ .tm y (η y.dia)` the formula is unchanged (`WitE.Sim`).
* ⭐`Proof.witAbsentIff`: `ψ, ¬◇⁰_y ⊤ ⊢ ψ[⊥/y]` and back; ⭐`Proof.witValIff`: over a fresh `c`,
  `ψ, ◇⁰_y (y.dia ≡ c) ⊢ ψ[c/y]` and back.
-/

namespace V12M

theorem VarSymb.ext_inj_path {y : VarSymb} {p q : List Step} (h : y.ext p = y.ext q) : p = q := by
  have e := congrArg VarSymb.path h
  rw [VarSymb.ext_path, VarSymb.ext_path] at e
  exact List.append_cancel_left e

theorem VarSymb.ne_ext_cons (y : VarSymb) (s : Step) (q : List Step) : y ≠ y.ext (s :: q) :=
  fun h => by
    have e := congrArg (fun v => v.path.length) h
    simp only [VarSymb.ext_path, List.length_append, List.length_cons] at e
    omega

variable [ModalSys] {σ : Signature}

theorem WitE.lands_cons {Δ : Ctx} : ∀ {e : WitE σ Δ} {s : Step} {q : List Step},
    e.Lands (s :: q) → s = .dia := by
  intro e s q h
  cases e <;> cases s <;> first | rfl | exact (h : False).elim

/-- ⭐**Nothing else in a witness's content**: no address `Γ` declares, and no other witness of
    `Γ`, extends into `y.dia` — so a value at `y` can take over `y.dia`'s indices.  True in a `□`
    view with `y` unopened. -/
def Ctx.ContentFree (Γ : Ctx) (y : VarSymb) : Prop :=
  ∀ w, ((∃ T, Γ.ref w = some T) ∨ ((∃ Y, Γ.wit w = some Y) ∧ w ≠ y)) →
    ∀ p q, w.ext p ≠ y.ext (.dia :: q)

namespace Subst

variable {Δ : Ctx}

/-- ⭐**Set a witness's entry**: every address to itself, the witness `y` to `e`, every other
    witness to itself. -/
def setWit (Δ : Ctx) (y : VarSymb) (e : WitE σ Δ) : Subst σ Δ where
  ty v := .ren v
  wit y' := if y' = y then e else .ren y'

open Classical in
/-- The index map of `setWit`: below `y.dia`, the entry's indices; elsewhere the identity. -/
noncomputable def setWitIdx (y : VarSymb) (e : WitE σ Δ) : VarSymb → VarSymb :=
  fun v => if h : ∃ q, v = y.ext (.dia :: q) then e.idxAlong (.dia :: h.choose) else v

theorem setWit_wit_self (y : VarSymb) (e : WitE σ Δ) : (setWit Δ y e).wit y = e := if_pos rfl

theorem setWit_wit_ne {y y' : VarSymb} {e : WitE σ Δ} (h : y' ≠ y) :
    (setWit Δ y e).wit y' = .ren y' := if_neg h

theorem at_setWit (y : VarSymb) (e : WitE σ Δ) : ∀ v, (setWit Δ y e).at v = .ren v
  | .root _ => rfl
  | .step v s => by
      change (if s.isStruct then ((setWit Δ y e).at v).proj s else SubE.ren (.step v s)) = _
      rw [at_setWit y e v]
      split_ifs <;> rfl

theorem setWitIdx_dia (y : VarSymb) (e : WitE σ Δ) (q : List Step) :
    setWitIdx y e (y.ext (.dia :: q)) = e.idxAlong (.dia :: q) := by
  have h : ∃ q', y.ext (.dia :: q) = y.ext (.dia :: q') := ⟨q, rfl⟩
  unfold setWitIdx
  rw [dif_pos h]
  have hq := (List.cons.inj (VarSymb.ext_inj_path h.choose_spec)).2
  rw [← hq]

theorem setWitIdx_of {y v : VarSymb} {e : WitE σ Δ} (hv : ∀ q, v ≠ y.ext (.dia :: q)) :
    setWitIdx y e v = v :=
  dif_neg fun ⟨q, hq⟩ => hv q hq

theorem ok_setWit {Γ : Ctx} (hle : Γ.Le Δ) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    {e : WitE σ Δ} (he : e.OkW X) : Ok Γ (setWit Δ y e) := by
  refine ⟨fun v T hlp hv => (Ctx.ref_nonproj Δ hlp).trans (hle v T hv), fun _ y' Y hy' => ?_⟩
  by_cases h : y' = y
  · subst h
    rw [setWit_wit_self]
    rw [hy] at hy'
    cases hy'
    exact he
  · rw [setWit_wit_ne h]
    exact hle.wit _ _ hy'

theorem coh_setWit {Γ : Ctx} (hle : Γ.Le Δ) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (hcf : Γ.ContentFree y) {e : WitE σ Δ} (he : e.OkW X)
    (he₀ : e.Lands [] → e.idxAlong [] = y) : Coh (setWitIdx y e) Γ (setWit Δ y e) := by
  have hnd : ∀ {y' : VarSymb} {Y : VarType}, Γ (.step y' .dia) = some Y → y' ≠ y :=
    fun {y'} {Y} hyd he' => by
      subst he'
      exact hcf (.step y' .dia) (.inl ⟨Y, (Ctx.ref_nonproj Γ rfl).trans hyd⟩) [] [] rfl
  refine coh_of (ok_setWit hle hy he) (fun v T hlp hv p => ?_) (fun _ y' Y hy' p hp => ?_)
    (fun _ y' Y z _ hyd hz => ?_) (fun _ y' Y z hy' hyd hz _ => ?_)
    (fun y' Y z _ _ hz => ?_) (fun y' Y z hy' hyd hz => ?_)
  · change v.ext p = setWitIdx y e (v.ext p)
    exact (setWitIdx_of fun q h =>
      hcf v (.inl ⟨T, (Ctx.ref_nonproj Γ hlp).trans hv⟩) p q h).symm
  · by_cases h : y' = y
    · subst h
      rw [setWit_wit_self] at hp ⊢
      rcases p with _ | ⟨s, q⟩
      · rw [he₀ hp]
        exact (setWitIdx_of fun q h' => VarSymb.ne_ext_cons y' .dia q h').symm
      · obtain rfl := WitE.lands_cons hp
        rw [setWitIdx_dia]
    · rw [setWit_wit_ne h]
      change y'.ext p = setWitIdx y e (y'.ext p)
      exact (setWitIdx_of fun q h' => hcf y' (.inr ⟨⟨Y, hy'⟩, h⟩) p q h').symm
  · have hne := hnd hyd
    rw [setWit_wit_ne hne] at hz ⊢
    have hz' : y' = z := hz
    subst hz'
    rfl
  · have hne := hnd hyd
    rw [setWit_wit_ne hne] at hz
    have hz' : y' = z := hz
    subst hz'
    exact ⟨Y, hle.wit _ _ hy', hle.ty _ _ hyd⟩
  · rw [at_setWit] at hz ⊢
    have hz' : y' = z := hz
    subst hz'
    rfl
  · rw [at_setWit] at hz
    have hz' : y' = z := hz
    subst hz'
    exact ⟨Y, hle.witT hy', hle.ty _ _ hyd⟩

end Subst

/-! ## The identity, with the witness read through its content -/

section Split

variable {Γ Δ : Ctx} {y : VarSymb} {X : VarType}

/-- `y`'s entry read through its content: `.tm y (η y.dia)`, `Sim` to `.ren y`. -/
abbrev WitE.etaAt {Δ : Ctx} {y : VarSymb} {X : VarType} (hy : Δ.wit y = some X) : WitE σ Δ :=
  .tm y (Term.eta (.step y .dia) X (Ctx.ref_optIn_content hy))

theorem WitE.okW_etaAt (hy : Δ.wit y = some X) : (WitE.etaAt (σ := σ) hy).OkW X :=
  ⟨⟨X, hy⟩, rfl⟩

theorem WitE.idx_etaAt (hy : Δ.wit y = some X) :
    (WitE.etaAt (σ := σ) hy).Lands [] → (WitE.etaAt (σ := σ) hy).idxAlong [] = y :=
  fun _ => rfl

/-- ⭐**At `y ↦ .tm y (η y.dia)` a formula is only weakened**: `Sim` to the identity
    (`WitE.Sim.eta_ren`), which is a renaming. -/
theorem WFF.subst_setWit_eta (hle : Γ.Le Δ) (hy : Γ.wit y = some X) (hcf : Γ.ContentFree y)
    {d : ℕ} (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d) (ψ : WFF σ Γ d) :
    WFF.subst (Subst.setWitIdx y (WitE.etaAt (hle.wit _ _ hy)))
      (Subst.setWit Δ y (WitE.etaAt (hle.wit _ _ hy)))
      (Subst.ok_setWit hle hy (WitE.okW_etaAt _))
      (Subst.coh_setWit hle hy hcf (WitE.okW_etaAt _) (WitE.idx_etaAt _)) hΓ hΔ ψ =
      WFF.mono hle ψ := by
  have hs : Subst.Sim Γ (Subst.setWit Δ y (WitE.etaAt (σ := σ) (hle.wit _ _ hy)))
      (Subst.idS σ Δ) := by
    refine ⟨fun v T _ => ?_, fun _ y' Y hy' => ?_⟩
    · rw [Subst.at_setWit, Subst.at_idS]
      exact .refl _
    · by_cases h : y' = y
      · subst h
        rw [Subst.setWit_wit_self]
        rw [hy] at hy'
        cases hy'
        exact .eta_ren _ _
      · rw [Subst.setWit_wit_ne h]
        exact .refl _
  rw [WFF.subst_congr _ (Subst.idS σ Δ) _ (Subst.ok_idS_le hle) _ (Subst.coh_idS_le hle) hΓ hΔ
    hs ψ]
  exact WFF.subst_ren hle _ _ _ hΓ hΔ (fun v _ _ => Subst.at_idS v) ψ (fun _ _ _ _ => rfl)

/-! ## The two equivalences -/

variable [Γ.Presented]

/-- The reading of `ψ` at `y`'s absence, `ψ[⊥/y]`. -/
noncomputable abbrev WFF.atAbsent (hy : Γ.wit y = some X) (hcf : Γ.ContentFree y)
    (ψ : WFF σ Γ 0) : WFF σ Γ 0 :=
  WFF.subst (Subst.setWitIdx y .absent) (Subst.setWit Γ y .absent)
    (Subst.ok_setWit (Ctx.Le.refl Γ) hy (X := X) trivial)
    (Subst.coh_setWit (Ctx.Le.refl Γ) hy hcf trivial fun h => (h : False).elim)
    Ctx.NoSlots.slots Ctx.NoSlots.slots ψ

/-- ⭐**Read at `y`'s absence, given it**: `ψ, ¬◇⁰_y ⊤ ⊢ ψ[⊥/y]`, and back. -/
noncomputable def Proof.witAbsentIff (hO : ModalSys.Opt = true) (hy : Γ.wit y = some X)
    (hcf : Γ.ContentFree y) (ψ : WFF σ Γ 0) :
    Proof σ Γ [ψ, witNone hO ⟨X, hy⟩] (WFF.atAbsent hy hcf ψ) ×
      Proof σ Γ [WFF.atAbsent hy hcf ψ, witNone hO ⟨X, hy⟩] ψ := by
  have hrel : Subst.EqRelH hO ([witNone hO ⟨X, hy⟩] : List (WFF σ Γ 0)) Γ
      (Subst.setWit Γ y (WitE.etaAt hy)) (Subst.setWit Γ y .absent) := by
    refine Subst.eqRelH_of (fun v T _ _ => .same _) fun y' Y hy' => ?_
    by_cases h : y' = y
    · subst h
      rw [hy] at hy'
      cases hy'
      rw [Subst.setWit_wit_self, Subst.setWit_wit_self]
      exact .none ⟨X, hy⟩ _ List.mem_cons_self
    · rw [Subst.setWit_wit_ne h, Subst.setWit_wit_ne h]
      exact .same _
  have k := Proof.substEqH hO Ctx.NoSlots.slots ψ Γ _ _
    (Subst.ok_setWit (Ctx.Le.refl Γ) hy (WitE.okW_etaAt hy))
    (Subst.ok_setWit (Ctx.Le.refl Γ) hy (e := .absent) trivial)
    (Subst.coh_setWit (Ctx.Le.refl Γ) hy hcf (WitE.okW_etaAt hy) (WitE.idx_etaAt hy))
    (Subst.coh_setWit (Ctx.Le.refl Γ) hy hcf (e := .absent) trivial fun h => (h : False).elim)
    _ hrel
  rw [WFF.subst_setWit_eta (Ctx.Le.refl Γ) hy hcf, WFF.mono_refl] at k
  exact k

/-- The fresh name `c` as a term of the content's type. -/
abbrev Term.freeEta {Γ : Ctx} (c : ℕ) (X : VarType) :
    Term σ (Γ.insert (.free c) X) X (Ann.eta (.root (.free c)) X) :=
  Term.eta (.root (.free c)) X (Ctx.ref_insert_root Γ (.free c) X)

/-- The reading of `ψ` at the value `c` for `y`, `ψ[c/y]`, over `Γ + c`. -/
noncomputable abbrev WFF.atVal {c : ℕ} (hc : Γ.RootFresh (.free c)) (hy : Γ.wit y = some X)
    (hcf : Γ.ContentFree y) (ψ : WFF σ Γ 0) : WFF σ (Γ.insert (.free c) X) 0 :=
  WFF.subst (Subst.setWitIdx y (.val (Term.freeEta (σ := σ) c X)))
    (Subst.setWit _ y (.val (Term.freeEta c X)))
    (Subst.ok_setWit (Ctx.le_insert hc.root X) hy rfl)
    (Subst.coh_setWit (Ctx.le_insert hc.root X) hy hcf rfl fun h => (h : False).elim)
    Ctx.NoSlots.slots (Ctx.NoSlots.slots.insertFree c X) ψ

/-- `◇⁰_y (y.dia ≡ c)` over `Γ + c`. -/
abbrev WFF.witIsFree (hO : ModalSys.Opt = true) {c : ℕ} (hc : Γ.RootFresh (.free c))
    (hy : Γ.wit y = some X) : WFF σ (Γ.insert (.free c) X) 0 :=
  witIs hO X ⟨X, (Ctx.le_insert hc.root X).wit _ _ hy⟩
    (Term.eta (.step y .dia) X (Ctx.ref_optIn_content ((Ctx.le_insert hc.root X).wit _ _ hy)))
    (Term.freeEta c X)

/-- ⭐**Read at a named value, given the name**: over a fresh `c`,
    `ψ, ◇⁰_y (y.dia ≡ c) ⊢ ψ[c/y]`, and back. -/
noncomputable def Proof.witValIff (hO : ModalSys.Opt = true) {c : ℕ} (hc : Γ.RootFresh (.free c))
    (hy : Γ.wit y = some X) (hcf : Γ.ContentFree y) (ψ : WFF σ Γ 0) :
    Proof σ (Γ.insert (.free c) X) [WFF.mono (Ctx.le_insert hc.root X) ψ,
        WFF.witIsFree hO hc hy] (WFF.atVal hc hy hcf ψ) ×
      Proof σ (Γ.insert (.free c) X) [WFF.atVal hc hy hcf ψ, WFF.witIsFree hO hc hy]
        (WFF.mono (Ctx.le_insert hc.root X) ψ) := by
  haveI : (Γ.insert (.free c) X).Presented := Ctx.Presented.insertFree inferInstance c hc X
  have hle := Ctx.le_insert hc.root X
  have hrel : Subst.EqRelH hO [WFF.witIsFree hO hc hy] Γ
      (Subst.setWit _ y (WitE.etaAt (hle.wit _ _ hy)))
      (Subst.setWit _ y (.val (Term.freeEta (σ := σ) c X))) := by
    refine Subst.eqRelH_of (fun v T _ _ => .same _) fun y' Y hy' => ?_
    by_cases h : y' = y
    · subst h
      rw [hy] at hy'
      cases hy'
      rw [Subst.setWit_wit_self, Subst.setWit_wit_self]
      exact .val _ _ _ List.mem_cons_self
    · rw [Subst.setWit_wit_ne h, Subst.setWit_wit_ne h]
      exact .same _
  have k := Proof.substEqH hO Ctx.NoSlots.slots ψ _ _ _
    (Subst.ok_setWit hle hy (WitE.okW_etaAt _))
    (Subst.ok_setWit hle hy (e := .val (Term.freeEta c X)) rfl)
    (Subst.coh_setWit hle hy hcf (WitE.okW_etaAt _) (WitE.idx_etaAt _))
    (Subst.coh_setWit hle hy hcf (e := .val (Term.freeEta c X)) rfl fun h => (h : False).elim)
    _ hrel
  rw [WFF.subst_setWit_eta hle hy hcf] at k
  exact k

/-! ## The split -/

theorem eqH_sig (hO : ModalSys.Opt = true) {Γ : Ctx} {d : ℕ} {X : VarType} {a a' b b' : Ann X}
    {t : Term σ Γ X a} {t' : Term σ Γ X a'} {s : Term σ Γ X b} {s' : Term σ Γ X b'}
    (ht : (⟨a, t⟩ : Σ e, Term σ Γ X e) = ⟨a', t'⟩) (hs : (⟨b, s⟩ : Σ e, Term σ Γ X e) = ⟨b', s'⟩) :
    (eqH hO X t s : WFF σ Γ d) = eqH hO X t' s' := by
  cases ht
  cases hs
  rfl

/-- ⭐`opt_name`'s body opened at `c` is `◇⁰_y (y.dia ≡ c)`. -/
theorem WFF.openFree_optName (hO : ModalSys.Opt = true) {c : ℕ} (hc : Γ.RootFresh (.free c))
    (hy : Γ.wit y = some X) :
    WFF.openFree c hc Ctx.NoSlots.slots (WFF.optName (σ := σ) hO hy) = WFF.witIsFree hO hc hy := by
  have hne : ¬ y.rt = .bnd 0 := fun h => by
    rw [(Ctx.NoSlots.slots (Γ := Γ)).wit y 0 h le_rfl] at hy
    cases hy
  have hι : VarSymb.slotToFree id 0 c y = y := if_neg hne
  have hyb : (Γ.insert (.bnd 0) X).wit y = some X :=
    (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).root X).wit _ _ hy
  have hyc : (Γ.insert (.free c) X).wit y = some X := (Ctx.le_insert hc.root X).wit _ _ hy
  have hθ := Subst.ok_toFree (Subst.ok_idRen (σ := σ) (Δ := Γ)) (d := 0) X hc.root
  have hcθ := Subst.coh_toFree (Subst.ok_idRen (σ := σ) (Δ := Γ)) Subst.coh_idRen
    (Ctx.NoSlots.slots (Γ := Γ)) X hc.root
  have hwt : (((Subst.idRen (σ := σ) Γ).toFree 0 c X hc.root).wit y).isWit = true := rfl
  have hok' := Subst.ok_optIn hθ hO hyb (z := y) rfl hwt
  have hcoh' : Subst.Coh (VarSymb.slotToFree id 0 c) ((Γ.insert (.bnd 0) X).optIn y)
      (((Subst.idRen (σ := σ) Γ).toFree 0 c X hc.root).optIn y y) := by
    have := Subst.coh_optIn hθ hcθ hO hyb hwt
    rwa [hι] at this
  unfold WFF.openFree WFF.optName
  rw [WFF.subst_optx_eq _ hθ hcθ _ _ hO y _ _ hι ⟨X, hyc⟩ hok' hcoh' hwt, WFF.subst_eqH]
  refine congrArg (WFF.optx hO .arrow y ⟨X, hyc⟩) (eqH_sig hO ?_ ?_)
  · refine Term.subst_eta_renAt _ hok' hcoh' X (.step y .dia) (.step y .dia) _ _ ?_
    change ((Subst.idRen (σ := σ) Γ).toFree 0 c X hc.root).optIn y y (.step y .dia) = _
    rw [Subst.optIn_content]
    rfl
  · refine (Term.subst_eta_renAt _ hok' hcoh' X (.root (.bnd 0)) (.root (.free c)) _
      ((Ctx.le_optIn _ y).ref (Ctx.ref_insert_root Γ (.free c) X)) ?_).trans ?_
    · change ((Subst.idRen (σ := σ) Γ).toFree 0 c X hc.root).optIn y y (.root (.bnd 0)) = _
      rw [Subst.optIn_ne _ _ (fun h => by cases h), Subst.toFree_slot]
      rfl
    · exact congrArg (Sigma.mk _) (Term.mono_eta _ _ _ _).symm

/-- ⭐**The case split on a witness** (docs §12.57): `ψ` gives `¬◇⁰_y ⊤ ∧ ψ[⊥/y]`, or a name `e`
    for `y`'s content with `◇⁰_y (y.dia ≡ e) ∧ ψ[e/y]`.  By LEM on `◇⁰_y ⊤`; absent,
    `witAbsentIff`; present, `opt_name`, then `witValIff` at the eigenvariable `c`. -/
noncomputable def Proof.witSplit (hO : ModalSys.Opt = true) (hy : Γ.wit y = some X)
    (hcf : Γ.ContentFree y) {c : ℕ} (hc : Γ.RootFresh (.free c)) (ψ : WFF σ Γ 0) :
    Proof σ Γ [ψ] (((witNone hO ⟨X, hy⟩).and (WFF.atAbsent hy hcf ψ)).or
      (.ex X (WFF.bindFree c hc Ctx.NoSlots.slots X
        ((WFF.witIsFree hO hc hy).and (WFF.atVal hc hy hcf ψ))))) := by
  haveI : (Γ.insert (.free c) X).Presented := Ctx.Presented.insertFree inferInstance c hc X
  refine .or_elim (.lem (.optx hO .arrow y ⟨X, hy⟩ .top)) ?_ ?_
  · have hex : Proof σ Γ (.optx hO .arrow y ⟨X, hy⟩ .top :: [ψ]) (.ex X (WFF.optName hO hy)) :=
      Proof.ofSubset (fun _ h => by
        rw [List.mem_singleton.mp h]
        exact List.mem_cons_self) (Proof.opt_name hO hy)
    rw [← WFF.bindFree_openFree c hc Ctx.NoSlots.slots (WFF.optName hO hy),
      WFF.openFree_optName hO hc hy] at hex
    refine .or_intro_r _ (.ex_elim c X hc hex ?_)
    refine .ex_intro X (Term.freeEta c X) ?_
    rw [WFF.instantiate_eta_openFree c hc Ctx.NoSlots.slots, WFF.openFree_bindFree]
    refine .and_intro (Proof.lookup List.mem_cons_self) (Proof.ofSubset (fun φ h => ?_)
      (Proof.witValIff hO hc hy hcf ψ).1)
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [List.mem_singleton.mp h]
      exact List.mem_cons_self
  · refine .or_intro_l _ (.and_intro (Proof.lookup List.mem_cons_self)
      (Proof.ofSubset (fun φ h => ?_) (Proof.witAbsentIff hO hy hcf ψ).1))
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [List.mem_singleton.mp h]
      exact List.mem_cons_self

end Split

end V12M
