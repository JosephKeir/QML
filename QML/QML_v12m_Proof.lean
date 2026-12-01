import QML.QML_v12m_SubstEta
import QML.QML_v12m_Presented
import QML.QML_v12m_BackSyntax
import QML.QML_v12m_LoopHat
import QML.QML_v12m_LinkSyntax
import QML.QML_v12m_EqHDef

/-!
# QML v12m — the proof system

Classical natural deduction.  The hypotheses form a LIST, with explicit weakening, contraction and
exchange; `Proof.lookup` / `Proof.ofSubset` and the tactics `by_hyp` / `hyps_from` handle them in
practice, so the structural rules never need to be applied by hand.

* **Proofs live at binder depth 0**: no rule changes the depth, so it is fixed once and for all.
  The slot side conditions are the type class `Ctx.NoSlots`, found by instance search.
* **Binder-introducing rules take a free variable** `u` (fresh at its root: the `fresh` tactic),
  and the rule binds it to the slot (`WFF.bindFree`).  **Binder-eliminating rules** substitute for
  the slot (`WFF.instantiate`), with a term of ANY annotation: quantifiers range over plain types.
* **Equality** is primitive only at base type; compound equality is `eqRec`.
* **Pair elimination** renames the user's components `u₁ u₂` to `z.fst`, `z.snd`.
* **Modal K** rules state their premises in the `□` / `◇_x` views of the conclusion's context.
-/

namespace V12M

variable [ModalSys]

/-- Strong D's axiom: some possible object has a nonempty extent, `∃x:◇𝟙. ◇_x ⊤`.  It is closed.
    Everything else strong D says follows from it in K: re-using the witness with new content
    (`diatm`, the syntactic side of `strength`) gives `□φ(u.box) ⊢ ∃x:◇A. ◇_x φ(x.dia)` at every
    type (`Proof.D_schema`). -/
def WFF.somePoss {σ : Signature} {Γ : Ctx} : WFF σ Γ 0 :=
  .ex (.VTypeDia .VTypeOne)
    (.dia (.root (.bnd 0)) ⟨.VTypeOne, Ctx.ref_insert_root Γ (.bnd 0) _⟩ .top)

/-- A closed formula, weakened into a context. -/
abbrev WFF.closed {σ : Signature} {d : ℕ} (Γ : Ctx) (ψ : WFF σ Ctx.empty d) : WFF σ Γ d :=
  WFF.mono (Ctx.empty_le Γ) ψ

/-- `◇□φ`, with `◇` the dual `¬□¬`: the premise of weak B's rule. -/
abbrev WFF.diaBox {σ : Signature} {Γ : Ctx} (φ : WFF σ Γ.boxIn.boxIn 0) : WFF σ Γ 0 :=
  (WFF.box (Γ := Γ) (WFF.box (Γ := Γ.boxIn) φ).neg).neg

/-- `□_x Here(◇_{x.keep}(shift bd), bd)`: at each member of `x`'s extent, `x` kept there is
    realised with `bd`'s value — the conclusion of `Proof.here_keep` (T + 4).  The subject is a
    term of the `□` view (`x.keep` lives there), moved into `x`'s. -/
abbrev WFF.hereKeep {σ : Signature} {Γ : Ctx} (hT : ModalSys.T = true)
    (hF : ModalSys.Four = true) (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    {A : VarType} {a : Ann A} (bd : Term σ (Γ.diaIn x) A a)
    (hO : ModalSys.Opt = false := by opt_off) : WFF σ Γ 0 :=
  WFF.boxx x hx (WFF.here hT (Term.mono (Ctx.le_boxIn_diaIn Γ x)
    (Term.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
      (Term.shift (Ctx.shifts_diaIn_keep hF Γ x) bd))) bd hO)

/-- `◇_{x.keep}(shift bd)`: the possible object `◇_x bd` kept, in the `□` view (`WFF.hereKeep`). -/
def Term.keptDia {σ : Signature} {Γ : Ctx} (hF : ModalSys.Four = true) {x : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (bd : Term σ (Γ.diaIn x) A a) : Σ b, Term σ Γ.boxIn (.VTypeDia A) b :=
  ⟨_, Term.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
    (Term.shift (Ctx.shifts_diaIn_keep hF Γ x) bd)⟩

/-- In `ret_keep`'s premise, the witnessed slot filled: the necessary part as it is, and the
    possible object `◇_x bd` kept. -/
def RShape.keepL {σ : Signature} {Γ : Ctx} [Γ.NoSlots] (hF : ModalSys.Four = true) (O : OutLeg Γ)
    (N : NShape) {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (bd : Term σ (Γ.diaIn x) A a) :
    Σ b, Term σ (O.view.insert (.bnd 0) N.ty) (RShape.wit N A).ty b :=
  ⟨_, Term.pair (Term.eta (.root (.bnd 0)) N.ty (Ctx.ref_insert_root O.view (.bnd 0) N.ty))
    (Term.mono (Ctx.le_insert (Ctx.NoSlots.slots (Γ := O.view)).rf N.ty)
      (Term.mono O.le_view (Term.keptDia hF hx bd).2))⟩

/-- `O.dia φ(c.keep)`: `φ`'s slot read at the fresh object `c`, kept, along the leg — the
    hypothesis `Proof.keep_lift` hands its subproof. -/
def WFF.liftRead {σ : Signature} {Γ : Ctx} [Γ.NoSlots] (hF : ModalSys.Four = true) {T : VarType}
    (hl : T.liftable = true) (O : OutLeg Γ) {c : ℕ} (hc : Γ.RootFresh (.free c))
    (φ : WFF σ (O.view.insert (.bnd 0) T) 1) : WFF σ (Γ.insert (.free c) T) 0 :=
  (O.mono (Ctx.le_insert hc.rf T)).dia
    (WFF.instantiate (OutLeg.slotsFrom ((Ctx.NoSlots.slots (Γ := Γ)).insertFree c T) _)
      (Term.eta (.step (.root (.free c)) .keep) T
        ((O.mono (Ctx.le_insert hc.rf T)).le_view.ref (Ctx.ref_keep_of' hF
          (Ctx.ref_insert_root Γ (.free c) T) (VarType.keepable_of_liftable hl))))
      (WFF.mono ((O.le_view_mono (Ctx.le_insert hc.rf T)).insert (.bnd 0) T) φ))

/-- ⭐`◇ ◇⁰_u φ`: into an accessible world in the extent of `u`, then into the view of its witness
    there — the witnessed modality factored (`Proof.dia_opt`, `Proof.opt_dia`; docs §12.18).  The
    witness is the `□` view's (`VarSymb.boxWit`): `u` along the arrow, or under T and 4 with `Opt`
    the kept `u.keep` at the identity, whose view is `◇_u`'s (docs §12.53). -/
def WFF.diaOpt {σ : Signature} {Γ : Ctx} {d : ℕ} (hO : ModalSys.Opt = true) (u : VarSymb)
    (hu : ∃ X, Γ.ref u = some (.VTypeDia X)) (φ : WFF σ (Γ.diaIn u) d) : WFF σ Γ d :=
  if hk : ModalSys.keepOpt = true then
    (WFF.box (WFF.optx hO .ident (.step u .keep) (Ctx.boxIn_witT_keep hk hu)
      (WFF.mono (Ctx.le_diaIn_optInT hk Γ u) φ)).neg).neg
  else
    (WFF.box (WFF.optx hO .arrow u
      (hu.imp fun _ h => Ctx.boxIn_wit.mpr ⟨hO, Bool.eq_false_iff.mpr hk, h⟩)
      (WFF.mono (hu.elim fun _ h => Ctx.le_diaIn_boxIn_optIn hO h (Bool.eq_false_iff.mpr hk))
        φ)).neg).neg

/-- `WFF.diaOpt` along the arrow (`keepOpt` off). -/
theorem WFF.diaOpt_arrow {σ : Signature} {Γ : Ctx} {d : ℕ} (hO : ModalSys.Opt = true)
    (u : VarSymb) (hu : ∃ X, Γ.ref u = some (.VTypeDia X)) (φ : WFF σ (Γ.diaIn u) d)
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    WFF.diaOpt hO u hu φ =
      (WFF.box (WFF.optx hO .arrow u (hu.imp fun _ h => Ctx.boxIn_wit.mpr ⟨hO, hk, h⟩)
        (WFF.mono (hu.elim fun _ h => Ctx.le_diaIn_boxIn_optIn hO h hk) φ)).neg).neg :=
  dif_neg (by rw [hk]; decide)

/-- `WFF.diaOpt` at the identity (T and 4 with `Opt`). -/
theorem WFF.diaOpt_ident {σ : Signature} {Γ : Ctx} {d : ℕ} (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = true) (u : VarSymb) (hu : ∃ X, Γ.ref u = some (.VTypeDia X))
    (φ : WFF σ (Γ.diaIn u) d) :
    WFF.diaOpt hO u hu φ =
      (WFF.box (WFF.optx hO .ident (.step u .keep) (Ctx.boxIn_witT_keep hk hu)
        (WFF.mono (Ctx.le_diaIn_optInT hk Γ u) φ)).neg).neg :=
  dif_pos hk

/-- ⭐**"The possible object at `x` is realised here by `t`"**, in the form the system has it
    (strong T's hypothesis, `Proof.T_dia`): with `Opt` off the primitive `Here` atom, and with
    `Opt` on the identity view `◇⁰ᵀ_x (x.at ≡ t)` (docs §12.32; one rule for both). -/
def WFF.realHyp {σ : Signature} {Γ : Ctx} (hT : ModalSys.T = true) (x : VarSymb) {A : VarType}
    (hx : Γ.ref x = some (.VTypeDia A)) {a : Ann A} (t : Term σ Γ A a) : WFF σ Γ 0 :=
  if hO : ModalSys.Opt = true then
    .optx hO .ident x ⟨A, Ctx.witT_of hT hO hx⟩
      (eqH hO A (Term.eta (.step x .at) A (Ctx.ref_optInT_content (Ctx.witT_of hT hO hx)))
        (Term.mono (Ctx.le_optInT Γ x) t))
  else WFF.hereAt hT x hx t (Bool.eq_false_iff.mpr hO)

/-- ⭐**"The necessary object at `x` has value `t` here"**, NecT's hypothesis (`Proof.T_nec`):
    `x.here ≡ t`, with `Opt` on (`≡` at every type). -/
abbrev WFF.necHyp {σ : Signature} {Γ : Ctx} (hT : ModalSys.T = true) (hO : ModalSys.Opt = true)
    (x : VarSymb) {A : VarType} (hx : Γ.ref x = some (.VTypeBox A)) {a : Ann A}
    (t : Term σ Γ A a) : WFF σ Γ 0 :=
  eqH hO A (Term.eta (.step x .here) A (Ctx.ref_here_of hT hx)) t

theorem WFF.realHyp_noOpt {σ : Signature} {Γ : Ctx} (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = false) (x : VarSymb) {A : VarType}
    (hx : Γ.ref x = some (.VTypeDia A)) {a : Ann A} (t : Term σ Γ A a) :
    WFF.realHyp hT x hx t = WFF.hereAt hT x hx t hO :=
  dif_neg (by rw [hO]; decide)

theorem WFF.realHyp_opt {σ : Signature} {Γ : Ctx} (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) (x : VarSymb) {A : VarType}
    (hx : Γ.ref x = some (.VTypeDia A)) {a : Ann A} (t : Term σ Γ A a) :
    WFF.realHyp hT x hx t =
      .optx hO .ident x ⟨A, Ctx.witT_of hT hO hx⟩
        (eqH hO A (Term.eta (.step x .at) A (Ctx.ref_optInT_content (Ctx.witT_of hT hO hx)))
          (Term.mono (Ctx.le_optInT Γ x) t)) :=
  dif_pos hO

/-- `⇑`'s view from a `□` view grows with its home: a fresh root at home is a name there too
    (`Proof.up_name`). -/
theorem Ctx.le_up_boxIn_insert {Γ : Ctx} (hU : ModalSys.upOn = true) {r : Root}
    (hr : Γ.RootFresh r) (A : VarType) : Γ.boxIn.up.Le (Γ.insert r A).boxIn.up :=
  ((Ctx.le_insert hr A).boxIn).up hU

/-- A root of the home is visible, as itself, in `⇑`'s view from its `□` view. -/
theorem Ctx.ref_up_boxIn_root (Γ : Ctx) (r : Root) :
    Γ.boxIn.up.ref (.root r) = Γ.ref (.root r) := rfl

/-- ⭐**`◇⇑ψ`**: some successor, read back home, satisfies `ψ` (docs §12.68). -/
abbrev WFF.posUp {σ : Signature} {Γ : Ctx} (hU : ModalSys.upOn = true)
    (ψ : WFF σ Γ.boxIn.up 0) : WFF σ Γ 0 :=
  (WFF.box (WFF.up hU rfl ψ).neg).neg

/-- ⭐**(N)'s hypothesis**: `◇⇑(ψ ∧ b ≡ z°)`, at home with the fresh root `z : A` added; `ψ` and
    `b` weakened into the new up view, where `z` is the root itself (docs §12.68, 3c). -/
abbrev WFF.upNamed {σ : Signature} {Γ : Ctx} (hU : ModalSys.upOn = true) (u : ℕ)
    (hu : Γ.RootFresh (.free u)) {A : VarType} {a : Ann A} (b : Term σ Γ.boxIn.up A a)
    (ψ : WFF σ Γ.boxIn.up 0) : WFF σ (Γ.insert (.free u) A) 0 :=
  WFF.posUp hU (.and (WFF.mono (Ctx.le_up_boxIn_insert hU hu A) ψ)
    (eqH (ModalSys.Opt_of_upOn hU) A (Term.mono (Ctx.le_up_boxIn_insert hU hu A) b)
      (Term.eta (.root (.free u)) A
        ((Ctx.ref_up_boxIn_root _ _).trans (Ctx.ref_insert_root _ _ _)))))

/-- ⭐**`◇∃n.Φ`**: some successor has an object `n : B` satisfying `Φ` (docs §12.81 6). -/
abbrev WFF.posEx {σ : Signature} {Γ : Ctx} (B : VarType)
    (Φ : WFF σ (Γ.boxIn.insert (.bnd 0) B) 1) : WFF σ Γ 0 :=
  (WFF.box (WFF.all B Φ.neg)).neg

/-- A root of the home is visible, as itself, in `⇑`'s view from a `□` view with a bound
    successor object. -/
theorem Ctx.ref_up_boxIn_insert_root (Γ : Ctx) (B : VarType) (r : Root) :
    (Γ.boxIn.insert (.bnd 0) B).up.ref (.root r) = Γ.ref (.root r) := rfl

/-- ⭐**(N_b)'s hypothesis**: `◇∃n.(Φ ∧ ⇑(b ≡ z°))`, at home with the fresh root `z : A` added;
    `Φ` and `b` weakened, `z` the root itself in the new up view (docs §12.81 6). -/
abbrev WFF.upNamedB {σ : Signature} {Γ : Ctx} (hU : ModalSys.upOn = true) (u : ℕ)
    (hu : Γ.RootFresh (.free u)) {A : VarType} (B : VarType)
    (Φ : WFF σ (Γ.boxIn.insert (.bnd 0) B) 1) {a : Ann A}
    (b : Term σ (Γ.boxIn.insert (.bnd 0) B).up A a) : WFF σ (Γ.insert (.free u) A) 0 :=
  WFF.posEx B (.and (WFF.mono (((Ctx.le_insert hu A).boxIn).insert (.bnd 0) B) Φ)
    (.up hU rfl (eqH (ModalSys.Opt_of_upOn hU) A
      (Term.mono ((((Ctx.le_insert hu A).boxIn).insert (.bnd 0) B).up hU) b)
      (Term.eta (.root (.free u)) A
        ((Ctx.ref_up_boxIn_insert_root _ _ _).trans (Ctx.ref_insert_root _ _ _))))))

/-- `⇑`'s view from a `□` view grows with its home: a fresh witness root at home is a witness there
    too (`Proof.up_nameW`). -/
theorem Ctx.le_up_boxIn_addWit {Γ : Ctx} (hU : ModalSys.upOn = true) {u : ℕ}
    (hu : Γ.RootFresh (.free u)) (X : VarType) : Γ.boxIn.up.Le (Γ.addWit u X).boxIn.up :=
  ((Ctx.le_addWit hu X).boxIn).up hU

/-- A fresh witness root of the home is a witness, as itself, in `⇑`'s view from its `□` view. -/
theorem Ctx.wit_up_boxIn_addWit {Γ : Ctx} (hU : ModalSys.upOn = true) {u : ℕ}
    (hu : Γ.RootFresh (.free u)) (X : VarType) :
    (Γ.addWit u X).boxIn.up.wit (.root (.free u)) = some X :=
  Ctx.addWit_wit_of (ModalSys.Opt_of_upOn hU)
    (ModalSys.keepOpt_false_of_noT (ModalSys.noT_of_upOn hU)) hu

/-- ⭐**(N◇)'s hypothesis**: `◇⇑(ψ ∧ (q, c) ≈ u°)`, at home with the fresh witness root `u`
    (content type `X`) added; `ψ` and the optional object `(q, c)` — present where the witness `q`
    is, with content `c` (a term of `q`'s view, of type `X`; `q`'s own content type `Y` may differ,
    as for a `◇` term `dia z b`) — weakened into the new up view, where `u` is the witness itself.
    `≈` is `witEq`: present together, with `≡` contents (docs §12.72). -/
abbrev WFF.upNamedW {σ : Signature} {Γ : Ctx} (hU : ModalSys.upOn = true) (u : ℕ)
    (hu : Γ.RootFresh (.free u)) {X Y : VarType} (q : VarSymb) (hq : Γ.boxIn.up.wit q = some Y)
    {a : Ann X} (c : Term σ (Γ.boxIn.up.optIn q) X a) (ψ : WFF σ Γ.boxIn.up 0) :
    WFF σ (Γ.addWit u X) 0 :=
  WFF.posUp hU (.and (WFF.mono (Ctx.le_up_boxIn_addWit hU hu X) ψ)
    (witEq (ModalSys.Opt_of_upOn hU) X ⟨Y, (Ctx.le_up_boxIn_addWit hU hu X).wit q Y hq⟩
      ⟨X, Ctx.wit_up_boxIn_addWit hU hu X⟩
      (Term.mono ((Ctx.le_up_boxIn_addWit hU hu X).optIn q) c)
      (Term.eta (.step (.root (.free u)) .dia) X
        (Ctx.ref_optIn_content (Ctx.wit_up_boxIn_addWit hU hu X)))))

/-! ### The loop rule's round-trip clause (docs §12.76) -/

/-- `RT`'s body context: the `□` view with an object `n : □□A` bound at slot 0. -/
abbrev Ctx.loopBody (Γ : Ctx) (A : VarType) : Ctx :=
  Γ.boxIn.insert (.bnd 0) (.VTypeBox (.VTypeBox A))

theorem Ctx.loopBody_slots {Γ : Ctx} [Γ.NoSlots] (A : VarType) : (Γ.loopBody A).SlotsFrom 1 :=
  Ctx.NoSlots.slots.boxIn.insert _

theorem Ctx.loopBody_homeSlots {Γ : Ctx} [Γ.NoSlots]
    (hU : ModalSys.upOn = true) (A : VarType) : (Γ.loopBody A).HomeSlots 1 :=
  (Ctx.HomeSlots.boxIn Ctx.NoSlots.slots.toSlotsAt (Ctx.NoSlots.homes hU)).insert _ _

theorem Ctx.loopBody_ref (Γ : Ctx) (A : VarType) :
    (Γ.loopBody A).ref (.root (.bnd 0)) = some (.VTypeBox (.VTypeBox A)) :=
  Ctx.ref_insert_root _ _ _

theorem ModalSys.keepOnly_false_of_upOn (hU : ModalSys.upOn = true) :
    ModalSys.keepOnly = false := by
  simp [ModalSys.keepOnly, ModalSys.noT_of_upOn hU]

/-- `n.box.back`: the bound object read at a successor and back here. -/
abbrev Term.loopFwd {σ : Signature} {Γ : Ctx} (hU : ModalSys.upOn = true) (A : VarType) :
    Term σ (Γ.loopBody A).boxIn.up A
      (Ann.eta (.step (.step (.root (.bnd 0)) .box) (.up .back 0)) A) :=
  Term.eta _ A (Subst.up_ref_back hU
    (Ctx.ref_boxIn_of (ModalSys.keepOnly_false_of_upOn hU) (Ctx.loopBody_ref Γ A)))

/-- `n.back.back`: the bound object read back here and back again, one home further. -/
abbrev Term.loopBack {σ : Signature} {Γ : Ctx} (hU : ModalSys.upOn = true) (A : VarType) :
    Term σ (Γ.loopBody A).up.up A
      (Ann.eta (.step (.step (.root (.bnd 0)) (.up .back 0)) (.up .back 0)) A) :=
  Term.eta _ A (Subst.up_ref_back hU (Subst.up_ref_back hU (Ctx.loopBody_ref Γ A)))

/-- ⭐**The round-trip clause** (docs §12.76): `∀n:□□A.(□⇑ρ(n.box.back) → ⇑⇑ρ(n.back.back))`, for
    a closed `ρ` with one slot.  At the loop successor (the home entered back from here) it holds:
    `n`'s round trip through here is what `□⇑ρ(n.box.back)` reads at the pair into here. -/
def WFF.loopRT {σ : Signature} {Γ : Ctx} [Γ.NoSlots]
    (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true) (A : VarType)
    (ρ : WFF σ (Ctx.empty.insert (.bnd 1) A) 2) : WFF σ Γ.boxIn 0 :=
  .all (.VTypeBox (.VTypeBox A)) (.imp
    (.box (.up hU rfl (WFF.instantiate
      ((Ctx.loopBody_slots A).boxIn.up
        (Ctx.HomeSlots.boxIn (Ctx.loopBody_slots A).toSlotsAt (Ctx.loopBody_homeSlots hU A)))
      (Term.loopFwd hU A) (ρ.mono ((Ctx.empty_le _).insert _ _)))))
    (.up hU rfl (.up hU hh (WFF.instantiate
      (((Ctx.loopBody_slots A).up (Ctx.loopBody_homeSlots hU A)).up
        (Ctx.loopBody_homeSlots hU A).up)
      (Term.loopBack hU A) (ρ.mono ((Ctx.empty_le _).insert _ _))))))

/-! ### (Loop_b): the loop successor's objects are the home's (docs §12.82–83) -/

/-- ⭐**A closed formula with one slot, plugged** with a term of any context, at any level: the
    one-entry substitution out of `Ctx.empty.insert (.bnd 0) T`. -/
def WFF.plug {σ : Signature} {Δ : Ctx} {d : ℕ} (hΔ : Δ.SlotsFrom d) {T : VarType} {a : Ann T}
    (s : Term σ Δ T a) (Q : WFF σ (Ctx.empty.insert (.bnd 0) T) 1) : WFF σ Δ d :=
  WFF.subst (Subst.singleIdx (.bnd 0) (.tm s)) (Subst.single (.bnd 0) (.tm s))
    (Subst.ok_single (Ctx.empty_le Δ) rfl)
    (Subst.coh_single (Ctx.SlotsFrom.empty 0).rf (Ctx.empty_le Δ) rfl)
    ((Ctx.SlotsFrom.empty 0).insert T) hΔ Q

/-- (Loop_b)'s successor view: the `□` view with an object `y : B'` and the parameter `c : □C`
    bound. -/
abbrev Ctx.loopBX (Γ : Ctx) (B' C : VarType) : Ctx :=
  (Γ.boxIn.insert (.bnd 0) B').insert (.bnd 1) (.VTypeBox C)

/-- The loop successor's view: the successor's `□` view with `m : □B` bound. -/
abbrev Ctx.loopBL (Γ : Ctx) (B' C B : VarType) : Ctx :=
  (Γ.loopBX B' C).boxIn.insert (.bnd 2) (.VTypeBox B)

theorem Ctx.loopBX_slots {Γ : Ctx} [Γ.NoSlots] (B' C : VarType) : (Γ.loopBX B' C).SlotsFrom 2 :=
  (Ctx.NoSlots.slots.boxIn.insert B').insert _

theorem Ctx.loopBL_slots {Γ : Ctx} [Γ.NoSlots] (B' C B : VarType) :
    (Γ.loopBL B' C B).SlotsFrom 3 :=
  (Ctx.loopBX_slots B' C).boxIn.insert _

/-- (Loop_b)'s object type: the home object `o : □B` and the parameter's value `z : C`. -/
abbrev VarType.loopB (B C : VarType) : VarType := .VTypeProd (.VTypeBox B) C

/-- ⭐**(Loop_b)'s premise**: `◇∃y∃c.(Θ ∧ □∃m.(Q(m, c.box) ∧ ⇑(m.back ≡ s°)))`.  At the
    successor every successor has an object `m` with the closed `Q` of it and the parameter's
    value there, whose value back at the successor is `s`. -/
def WFF.loopBPre {σ : Signature} {Γ : Ctx} [Γ.NoSlots] (hU : ModalSys.upOn = true)
    (B' C B : VarType) (Θ : WFF σ (Γ.loopBX B' C) 2) {as : Ann B}
    (s : Term σ (Γ.loopBX B' C) B as)
    (Q : WFF σ (Ctx.empty.insert (.bnd 0) (VarType.loopB B C)) 1) :
    WFF σ Γ 0 :=
  (WFF.box (WFF.all B' (WFF.all (.VTypeBox C) (WFF.and Θ (WFF.box (WFF.ex (.VTypeBox B)
    (WFF.and
      (WFF.plug (Ctx.loopBL_slots B' C B) (Term.pair
        (Term.eta (.root (.bnd 2)) (.VTypeBox B) (Ctx.ref_insert_root _ _ _))
        (Term.mono (Ctx.le_insert (Ctx.loopBX_slots B' C).boxIn.rf (.VTypeBox B))
          (Term.eta (.step (.root (.bnd 1)) .box) C
            (Ctx.ref_boxIn_of (ModalSys.keepOnly_false_of_upOn hU)
              (Ctx.ref_insert_root _ _ _))))) Q)
      (WFF.up hU rfl (eqH (ModalSys.Opt_of_upOn hU) B
        (Term.eta (.step (.root (.bnd 2)) (.up .back 0)) B
          (Subst.up_ref_back hU (Ctx.ref_insert_root _ _ _)))
        (Term.subst VarSymb.upShift (Subst.shiftS (Γ.loopBL B' C B).up)
          (Subst.ok_shiftS (Subst.ShiftFits.upFrom _ _))
          (Subst.coh_shiftS (Subst.ShiftFits.upFrom _ _)) s))))))).neg))).neg

/-- A root of the home is visible, as itself, in `⇑`'s view from (Loop_b)'s successor view. -/
theorem Ctx.ref_up_loopBX_root (Γ : Ctx) (B' C : VarType) (r : Root) :
    (Γ.loopBX B' C).up.ref (.root r) = Γ.ref (.root r) := rfl

/-- (Loop_b)'s successor view grows with its home. -/
theorem Ctx.le_loopBX_insert {Γ : Ctx} {u : ℕ} (hu : Γ.RootFresh (.free u)) (T B' C : VarType) :
    (Γ.loopBX B' C).Le ((Γ.insert (.free u) T).loopBX B' C) :=
  (((Ctx.le_insert hu T).boxIn).insert (.bnd 0) B').insert (.bnd 1) _

/-- ⭐**(Loop_b)'s hypothesis**: the fresh root `p = (o, z)`, with `Q(o, z)` and
    `◇∃y∃c.(Θ ∧ ⇑(c.back ≡ z°) ∧ o.box ≡ s)`: the loop successor's object is the home object `o`,
    whose value at the successor is `s`, and the parameter's value there is `c`'s back value. -/
def WFF.loopBHyp {σ : Signature} {Γ : Ctx} [Γ.NoSlots] (hU : ModalSys.upOn = true) (u : ℕ)
    (hu : Γ.RootFresh (.free u)) (B' C B : VarType) (Θ : WFF σ (Γ.loopBX B' C) 2) {as : Ann B}
    (s : Term σ (Γ.loopBX B' C) B as)
    (Q : WFF σ (Ctx.empty.insert (.bnd 0) (VarType.loopB B C)) 1) :
    WFF σ (Γ.insert (.free u) (VarType.loopB B C)) 0 :=
  have hp : (Γ.insert (.free u) (VarType.loopB B C)).ref (.root (.free u)) =
      some (VarType.loopB B C) := Ctx.ref_insert_root _ _ _
  have hle := Ctx.le_loopBX_insert hu (VarType.loopB B C) B' C
  .and (WFF.plug (Ctx.NoSlots.slots.insertFree u _) (Term.eta (.root (.free u)) _ hp) Q)
    (WFF.box (WFF.all B' (WFF.all (.VTypeBox C) (WFF.and (WFF.mono hle Θ) (WFF.and
      (WFF.up hU rfl (eqH (ModalSys.Opt_of_upOn hU) C
        (Term.eta (.step (.root (.bnd 1)) (.up .back 0)) C
          (Subst.up_ref_back hU (Ctx.ref_insert_root _ _ _)))
        (Term.eta (.step (.root (.free u)) .snd) C
          (Ctx.ref_snd_of ((Ctx.ref_up_loopBX_root _ B' C _).trans hp)))))
      (eqH (ModalSys.Opt_of_upOn hU) B
        (Term.mono ((Ctx.le_insert (Ctx.NoSlots.slots.insertFree u _).boxIn.rf B').trans
            (Ctx.le_insert ((Ctx.NoSlots.slots.insertFree u _).boxIn.insert B').rf _))
          (Term.eta (.step (.step (.root (.free u)) .fst) .box) B
            (Ctx.ref_boxIn_of (ModalSys.keepOnly_false_of_upOn hU) (Ctx.ref_fst_of hp))))
        (Term.mono hle s)))).neg))).neg

/-! ### The loop rule's parameters (docs §12.77) -/

/-- Slots `d, …, d + k - 1` of types `□Bᵢ`, the list's head the highest. -/
def Ctx.insertSlots (X : Ctx) (d : ℕ) : List VarType → Ctx
  | [] => X
  | B :: Bs => (X.insertSlots d Bs).insert (.bnd (d + Bs.length)) (.VTypeBox B)

omit [ModalSys] in
theorem Ctx.insertSlots_home (X : Ctx) (d : ℕ) :
    ∀ Bs : List VarType, (X.insertSlots d Bs).home = X.home
  | [] => rfl
  | _ :: Bs => Ctx.insertSlots_home X d Bs

omit [ModalSys] in
theorem Ctx.insertSlots_linked (X : Ctx) (d : ℕ) :
    ∀ Bs : List VarType, (X.insertSlots d Bs).linked = X.linked
  | [] => rfl
  | _ :: Bs => Ctx.insertSlots_linked X d Bs

theorem Ctx.SlotsFrom.insertSlots {X : Ctx} {d : ℕ} (h : X.SlotsFrom d) :
    ∀ Bs : List VarType, (X.insertSlots d Bs).SlotsFrom (d + Bs.length)
  | [] => h
  | _ :: Bs => (h.insertSlots Bs).insert _

theorem Ctx.insertSlots_wit {X : Ctx} {d : ℕ} (h : X.SlotsFrom d) :
    ∀ Bs : List VarType, (X.insertSlots d Bs).wit = X.wit
  | [] => rfl
  | _ :: Bs => (funext fun y => Ctx.insert_wit_of_fresh (h.insertSlots Bs).rf y).trans
      (Ctx.insertSlots_wit h Bs)

theorem Ctx.le_insertSlots {X : Ctx} {d : ℕ} (h : X.SlotsFrom d) :
    ∀ Bs : List VarType, X.Le (X.insertSlots d Bs)
  | [] => Ctx.Le.refl X
  | _ :: Bs => (Ctx.le_insertSlots h Bs).trans (Ctx.le_insert (h.insertSlots Bs).rf _)

theorem Ctx.Le.insertSlots {X Y : Ctx} (hle : X.Le Y) (d : ℕ) :
    ∀ Bs : List VarType, (X.insertSlots d Bs).Le (Y.insertSlots d Bs)
  | [] => hle
  | _ :: Bs => (hle.insertSlots d Bs).insert _ _

theorem Ctx.le_of_eq {Γ Δ : Ctx} (h : Γ = Δ) : Γ.Le Δ := h ▸ Ctx.Le.refl Γ

/-- Terms of the listed types, each with its own annotation: the loop rule's parameters, indexed by
    their types so that mapping over them keeps the slots' types. -/
inductive TermList (σ : Signature) (K : Ctx) : List VarType → Type where
  | nil : TermList σ K []
  | cons {B : VarType} {Bs : List VarType} {b : Ann B} (t : Term σ K B b)
      (ts : TermList σ K Bs) : TermList σ K (B :: Bs)

/-- ⭐**The home side**: `∃ȳ.(⋀ᵢ yᵢ ≡ tᵢ° ∧ φ)`, the home terms `tᵢ = boxtm sᵢ` shifted one level
    out into `X` (`Subst.shiftS`), each equation stated where its slot is bound. -/
def WFF.loopHomeEx {σ : Signature} {G X : Ctx} (hO : ModalSys.Opt = true)
    (hS : Subst.ShiftFits G X) (hX : X.SlotsFrom 0) {Bs : List VarType} :
    TermList σ G.boxIn Bs → WFF σ (X.insertSlots 0 Bs) (0 + Bs.length) → WFF σ X 0
  | .nil, φ => φ
  | .cons (B := B) (Bs := Bs) t ps, φ =>
      WFF.loopHomeEx hO hS hX ps (.ex (.VTypeBox B) (.and
        (eqH hO (.VTypeBox B) (Term.eta (.root (.bnd (0 + Bs.length))) _
            (Ctx.ref_insert_root _ _ _))
          (Term.mono ((Ctx.le_insertSlots hX _).trans (Ctx.le_insert (hX.insertSlots _).rf _))
            (Term.subst VarSymb.upShift (Subst.shiftS X) (Subst.ok_shiftS hS)
              (Subst.coh_shiftS hS) (Term.boxtm t))))
        φ))

/-- ⭐**The loop side**: `∃ō.(⋀ᵢ ⇑(oᵢ.back ≡ sᵢ°) ∧ φ)` at the loop view `X` of `H`, the forward
    terms `sᵢ` read at `H` (`hle`) and shifted into each equation's up view. -/
def WFF.loopCopyEx {σ : Signature} {K H X : Ctx} (hU : ModalSys.upOn = true)
    (hO : ModalSys.Opt = true) (hX : X.SlotsFrom 0) (hXh : X.home = some H) (hle : K.Le H)
    {Bs : List VarType} :
    TermList σ K Bs → WFF σ (X.insertSlots 0 Bs) (0 + Bs.length) → WFF σ X 0
  | .nil, φ => φ
  | .cons (B := B) (Bs := Bs) t ps, φ =>
      have hC : ((X.insertSlots 0 Bs).insert (.bnd (0 + Bs.length))
          (.VTypeBox B)).home = some H := (Ctx.insertSlots_home X 0 _).trans hXh
      WFF.loopCopyEx hU hO hX hXh hle ps (.ex (.VTypeBox B) (.and
        (.up hU (by rw [hC]; rfl) (eqH hO B
          (Term.eta (.step (.root (.bnd (0 + Bs.length))) (.up .back 0)) B
            (Subst.up_ref_back hU (Ctx.ref_insert_root _ _ _)))
          (Term.subst VarSymb.upShift (Subst.shiftS _)
            (Subst.ok_shiftS (Subst.ShiftFits.upFrom _ _))
            (Subst.coh_shiftS (Subst.ShiftFits.upFrom _ _))
            (Term.mono (hle.trans (Ctx.le_of_eq (by rw [hC]; rfl))) t))))
        φ))

inductive Proof (σ : Signature) : (Γ : Ctx) → List (WFF σ Γ 0) → WFF σ Γ 0 → Type where
  -- Structural
  | ax {Γ : Ctx} (φ : WFF σ Γ 0) : Proof σ Γ [φ] φ
  | weak {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} (ψ : WFF σ Γ 0) :
      Proof σ Γ Δ φ → Proof σ Γ (ψ :: Δ) φ
  | contr {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ ψ : WFF σ Γ 0} :
      Proof σ Γ (ψ :: ψ :: Δ) φ → Proof σ Γ (ψ :: Δ) φ
  | exch {Γ : Ctx} (Δ₁ Δ₂ : List (WFF σ Γ 0)) {φ ψ χ : WFF σ Γ 0} :
      Proof σ Γ (Δ₁ ++ ψ :: χ :: Δ₂) φ → Proof σ Γ (Δ₁ ++ χ :: ψ :: Δ₂) φ
  | weak_ctx {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} (u : ℕ) (T : VarType)
      (hu : Γ.RootFresh (.free u)) :
      Proof σ Γ Δ φ →
      Proof σ (Γ.insert (.free u) T) (Δ.map (WFF.weaken hu.rf T)) (φ.weaken hu.rf T)
  -- Conjunction
  | and_intro {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ ψ : WFF σ Γ 0} :
      Proof σ Γ Δ φ → Proof σ Γ Δ ψ → Proof σ Γ Δ (φ.and ψ)
  | and_elim_l {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ ψ : WFF σ Γ 0} :
      Proof σ Γ Δ (φ.and ψ) → Proof σ Γ Δ φ
  | and_elim_r {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ ψ : WFF σ Γ 0} :
      Proof σ Γ Δ (φ.and ψ) → Proof σ Γ Δ ψ
  -- Disjunction
  | or_intro_l {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} (ψ : WFF σ Γ 0) :
      Proof σ Γ Δ φ → Proof σ Γ Δ (φ.or ψ)
  | or_intro_r {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (φ : WFF σ Γ 0) {ψ : WFF σ Γ 0} :
      Proof σ Γ Δ ψ → Proof σ Γ Δ (φ.or ψ)
  | or_elim {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ ψ χ : WFF σ Γ 0} :
      Proof σ Γ Δ (φ.or ψ) → Proof σ Γ (φ :: Δ) χ → Proof σ Γ (ψ :: Δ) χ → Proof σ Γ Δ χ
  -- Implication
  | imp_intro {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ ψ : WFF σ Γ 0} :
      Proof σ Γ (φ :: Δ) ψ → Proof σ Γ Δ (φ.imp ψ)
  | imp_elim {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ ψ : WFF σ Γ 0} :
      Proof σ Γ Δ (φ.imp ψ) → Proof σ Γ Δ φ → Proof σ Γ Δ ψ
  -- Truth and falsity
  | top_intro {Γ : Ctx} {Δ : List (WFF σ Γ 0)} : Proof σ Γ Δ .top
  | bot_elim {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (φ : WFF σ Γ 0) :
      Proof σ Γ Δ .bot → Proof σ Γ Δ φ
  -- Classical logic
  | lem {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (φ : WFF σ Γ 0) : Proof σ Γ Δ (φ.or φ.neg)
  -- ⭐Universal quantifier: the eigenvariable `u` is free in the subproof and bound to the slot.
  | all_intro {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (u : ℕ) (T : VarType)
      (hu : Γ.RootFresh (.free u)) {φ : WFF σ (Γ.insert (.free u) T) 0} :
      Proof σ (Γ.insert (.free u) T) (Δ.map (WFF.weaken hu.rf T)) φ →
      Proof σ Γ Δ (.all T (WFF.bindFree u hu Ctx.NoSlots.slots T φ))
  -- Elimination substitutes a term of any annotation for the slot.
  | all_elim {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (T : VarType)
      {φ : WFF σ (Γ.insert (.bnd 0) T) 1} {a : Ann T} (t : Term σ Γ T a) :
      Proof σ Γ Δ (.all T φ) → Proof σ Γ Δ (WFF.instantiate Ctx.NoSlots.slots t φ)
  -- Existential quantifier
  | ex_intro {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (T : VarType)
      {φ : WFF σ (Γ.insert (.bnd 0) T) 1} {a : Ann T} (t : Term σ Γ T a) :
      Proof σ Γ Δ (WFF.instantiate Ctx.NoSlots.slots t φ) → Proof σ Γ Δ (.ex T φ)
  | ex_elim {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (u : ℕ) (T : VarType)
      (hu : Γ.RootFresh (.free u)) {φ : WFF σ (Γ.insert (.free u) T) 0} {ψ : WFF σ Γ 0} :
      Proof σ Γ Δ (.ex T (WFF.bindFree u hu Ctx.NoSlots.slots T φ)) →
      Proof σ (Γ.insert (.free u) T) (φ :: Δ.map (WFF.weaken hu.rf T)) (ψ.weaken hu.rf T) →
      Proof σ Γ Δ ψ
  -- ⭐Equality, primitive only at base type (compound equality is `eqRec`).
  | eq_intro {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (t : Term σ Γ .Var .var) : Proof σ Γ Δ (.eq t t)
  -- The formula `φ` has its hole at the slot `bnd 0`, as for `all_elim`.
  | eq_elim {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} {φ : WFF σ (Γ.insert (.bnd 0) .Var) 1}
      (t s : Term σ Γ .Var .var) :
      Proof σ Γ Δ (.eq t s) → Proof σ Γ Δ (WFF.instantiate Ctx.NoSlots.slots t φ) →
      Proof σ Γ Δ (WFF.instantiate Ctx.NoSlots.slots s φ)
  -- ⭐Pairing: the user's components `u₁ u₂` become `z.fst`, `z.snd`.
  | pair_elim {Γ : Ctx} [Γ.NoSlots] (A B : VarType) (u₁ u₂ z : ℕ) (hu : u₁ ≠ u₂) (hz₁ : z ≠ u₁)
      (hu₁ : Γ.RootFresh (.free u₁)) (hu₂ : Γ.RootFresh (.free u₂))
      (hzf : Γ.RootFresh (.free z))
      {Δ : List (WFF σ ((Γ.insert (.free u₁) A).insert (.free u₂) B) 0)}
      {φ : WFF σ ((Γ.insert (.free u₁) A).insert (.free u₂) B) 0} :
      Proof σ ((Γ.insert (.free u₁) A).insert (.free u₂) B) Δ φ →
      Proof σ (Γ.insert (.free z) (.VTypeProd A B))
        (Δ.map (WFF.bindPair u₁ u₂ z hu hz₁ hu₁ hu₂ hzf Ctx.NoSlots.slots A B))
        (WFF.bindPair u₁ u₂ z hu hz₁ hu₁ hu₂ hzf Ctx.NoSlots.slots A B φ)
  -- Modal K
  | K_box {Γ : Ctx} {Δ : List (WFF σ Γ.boxIn 0)} {φ : WFF σ Γ.boxIn 0} :
      Proof σ Γ.boxIn Δ φ → Proof σ Γ (Δ.map fun ψ => WFF.box (Γ := Γ) ψ) (.box φ)
  /-- From `ψ, Δ₂, Δ₁ ⊢ φ` inside `◇_x` conclude `◇_x ψ, □_x Δ₂, □ Δ₁ ⊢ ◇_x φ`: `Δ₁` is
      witness-free (plain `□`), `Δ₂` may mention the witness content `x.dia`. -/
  | K_dia {Γ : Ctx} (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
      {Δ₁ : List (WFF σ Γ.boxIn 0)} {Δ₂ : List (WFF σ (Γ.diaIn x) 0)}
      {φ ψ : WFF σ (Γ.diaIn x) 0} :
      Proof σ (Γ.diaIn x) (ψ :: (Δ₂ ++ Δ₁.map (WFF.mono (Ctx.le_boxIn_diaIn Γ x)))) φ →
      Proof σ Γ (.dia x hx ψ :: (Δ₂.map (WFF.boxx x hx) ++ Δ₁.map fun χ => WFF.box (Γ := Γ) χ))
        (.dia x hx φ)
  | dia_bot {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (x : VarSymb)
      (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) :
      Proof σ Γ Δ (.dia x hx .bot) → Proof σ Γ Δ .bot
  -- The box view of possible objects (`Opt`, docs §12.18)
  /-- ⭐`K⁰`: from `ψ, Δ₂, Δ₁ ⊢ φ` in the view of the witness `y` conclude
      `◇⁰_y ψ, □⁰_y Δ₂, Δ₁ ⊢ ◇⁰_y φ`.  As `K_dia`, except that `Δ₁` comes in unboxed: `◇⁰` crosses
      no world. -/
  | K_opt {Γ : Ctx} (hO : ModalSys.Opt = true) (k : WitKind) (y : VarSymb)
      (hy : ∃ X, Γ.witK k y = some X)
      {Δ₁ : List (WFF σ Γ 0)} {Δ₂ : List (WFF σ (Γ.optInK k y) 0)}
      {φ ψ : WFF σ (Γ.optInK k y) 0} :
      Proof σ (Γ.optInK k y) (ψ :: (Δ₂ ++ Δ₁.map (WFF.mono (Ctx.le_optInK Γ k y)))) φ →
      Proof σ Γ (.optx hO k y hy ψ :: (Δ₂.map (WFF.optBox hO k y hy) ++ Δ₁))
        (.optx hO k y hy φ)
  | opt_bot {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (hO : ModalSys.Opt = true) (k : WitKind)
      (y : VarSymb) (hy : ∃ X, Γ.witK k y = some X) :
      Proof σ Γ Δ (.optx hO k y hy .bot) → Proof σ Γ Δ .bot
  /-- ⭐**Reopening**: where the witness `y` is already opened (its content `y.dia` in view),
      whatever holds holds of its content, re-opened.  Sound because environments respect their
      opened witnesses (`Frame.Env.opened`); the converse is derivable (`Proof.opt_out`). -/
  | opt_reopen {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (hO : ModalSys.Opt = true) (k : WitKind)
      (y : VarSymb) (hy : ∃ X, Γ.witK k y = some X ∧ Γ (.step y k.step) = some X)
      {ψ : WFF σ Γ 0} :
      Proof σ Γ Δ ψ →
      Proof σ Γ Δ (.optx hO k y (hy.imp fun _ h => h.1) (WFF.mono (Ctx.le_optInK Γ k y) ψ))
  /-- ⭐**The bridge**, one way: `◇_u φ ⊢ ◇ ◇⁰_u φ`, the witnessed modality factored into a step
      and the witness's view at its target (docs §12.18). -/
  | dia_opt {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (hO : ModalSys.Opt = true) (u : VarSymb)
      (hu : ∃ X, Γ.ref u = some (.VTypeDia X)) {φ : WFF σ (Γ.diaIn u) 0} :
      Proof σ Γ Δ (.dia u hu φ) → Proof σ Γ Δ (WFF.diaOpt hO u hu φ)
  /-- ⭐**The bridge**, the other way: `◇ ◇⁰_u φ ⊢ ◇_u φ`. -/
  | opt_dia {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (hO : ModalSys.Opt = true) (u : VarSymb)
      (hu : ∃ X, Γ.ref u = some (.VTypeDia X)) {φ : WFF σ (Γ.diaIn u) 0} :
      Proof σ Γ Δ (WFF.diaOpt hO u hu φ) → Proof σ Γ Δ (.dia u hu φ)
  -- Weak D
  /-- Something is accessible, so not everything is impossible: `□⊥ ⊢ ⊥`.  The familiar
      `□φ ⊢ ◇φ` is derived from it (`Proof.D_dia`). -/
  | D_box {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (hD : ModalSys.D = true) :
      Proof σ Γ Δ (.box .bot) → Proof σ Γ Δ .bot
  -- Strong D
  /-- Some possible object has a nonempty extent (`WFF.somePoss`). -/
  | D_ex {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (hDS : ModalSys.DStrongW = true) :
      Proof σ Γ Δ WFF.somePoss
  -- Weak T
  /-- What is necessary holds here: the `□` view collapsed onto the current level. -/
  | T_box {Γ : Ctx} [Γ.NoSlots] (hT : ModalSys.T = true) {Δ : List (WFF σ Γ 0)}
      {φ : WFF σ Γ.boxIn 0} :
      Proof σ Γ Δ (.box φ) →
      Proof σ Γ Δ (WFF.collapse (Ctx.collapses_boxIn_self hT Γ) Ctx.NoSlots.slots φ)
  -- Weak 4
  /-- What is necessary is necessarily necessary: the `□` view shifted one view further in. -/
  | four_box {Γ : Ctx} [Γ.NoSlots] (hF : ModalSys.Four = true) {Δ : List (WFF σ Γ 0)}
      {φ : WFF σ Γ.boxIn 0} :
      Proof σ Γ Δ (.box φ) →
      Proof σ Γ Δ (.box (.box (WFF.shift (Ctx.shifts_boxIn_boxIn hF Γ) Ctx.NoSlots.slots φ)))
  /-- ⭐**What holds throughout a possible object's extent holds, kept, further in** (the `◇` side
      of weak 4): `four_box` with the witness carried, `□_x φ ⊢ □□_{x.keep}(shift φ)`.  Its
      `◇`-form is `◇◇_{x.keep}(shift φ) ⊢ ◇_x φ`: a route through the restriction of `x` is a
      route of `x`.  Under T + 4 it comes with `here_keep`. -/
  | four_dia {Γ : Ctx} [Γ.NoSlots] (hF : ModalSys.Four = true)
      {Δ : List (WFF σ Γ 0)} {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
      {φ : WFF σ (Γ.diaIn x) 0} :
      Proof σ Γ Δ (WFF.boxx x hx φ) →
      Proof σ Γ Δ (.box (WFF.boxx (.step x .keep) (Ctx.exists_keep_dia hF hx)
        (WFF.shift (Ctx.shifts_diaIn_keep hF Γ x) Ctx.NoSlots.slots φ)))
  -- Weak 5, with 4 (docs §3 5, "step 2"): `x.side` is `x.keep`, so 4's shift serves
  /-- ⭐**What is possibly necessary is necessary** (weak 5, with 4): `◇□(shift φ) ⊢ □φ`, the
      `□` view read along the arrow across, `a ; side a b = b`.  Its `◇`-form is
      `◇φ ⊢ □◇(shift φ)`. -/
  | five_box {Γ : Ctx} [Γ.NoSlots] (hF : ModalSys.Four = true) (hV : ModalSys.Five = true)
      {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ.boxIn 0} :
      Proof σ Γ Δ (WFF.neg (.box (WFF.neg (.box
        (WFF.shift (Ctx.shifts_boxIn_boxIn hF Γ) Ctx.NoSlots.slots φ))))) →
      Proof σ Γ Δ (.box φ)
  /-- ⭐**A possibility is necessarily possible, through the same object** (weak 5, with 4):
      `◇_x φ ⊢ □◇_{x.keep}(shift φ)`, `five_box` with the witness carried.  With 4 and 5 the
      restriction of `x` along an arrow is `x` moved across it, so `x.keep` is `x.side`; the
      converse direction is `four_dia`. -/
  | five_dia {Γ : Ctx} [Γ.NoSlots] (hF : ModalSys.Four = true) (hV : ModalSys.Five = true)
      {Δ : List (WFF σ Γ 0)} {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
      {φ : WFF σ (Γ.diaIn x) 0} :
      Proof σ Γ Δ (.dia x hx φ) →
      Proof σ Γ Δ (.box (.dia (.step x .keep) (Ctx.exists_keep_dia hF hx)
        (WFF.shift (Ctx.shifts_diaIn_keep hF Γ x) Ctx.NoSlots.slots φ)))
  /-- ⭐**U with objects** (weak 5, with 4; docs, "The countermodel check" and "The proposed rule"):
      `□∀k. (□φ̂(k) → φ(k))`, and along `◇_x`, `□_x∀k. (□_{x.keep}φ̂(k) → φ(k))`.  Every world an
      arrow reaches is reflexive: `a ; side a a = a`, and `side a a` is a left unit.  For a body
      over outer parameters this is `Proof.five_refute`; what no other rule reaches is an object
      `k` born at the far world.  Not derivable without 4's lifts, and with them derivable (docs,
      "The countermodel check").  With weak B it proves them (`Proof.keep_lift_B`).  With shapes
      off: a shape need not survive keeping along `side a a`. -/
  | five_refl {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hF : ModalSys.Four = true)
      (hV : ModalSys.Five = true) (hN : ModalSys.shaped = false) (O : OutLeg Γ) {T : VarType}
      (hT : T.tup = true) (φ : WFF σ (O.view.insert (.bnd 0) T) 1) :
      Proof σ Γ Δ (WFF.fiveRefl hF hT O φ)
  -- Weak 5 without 4: links (docs, "K5 and KD5: the substitution check, F2")
  /-- ⭐**A possibility is necessarily possible, through the same object moved across** (weak 5
      without 4): `◇_y χ(h) ⊢ □[d ↦ diatm y h] ◇_d χ(d.dia)`, `five_dia` in link form.  `χ` is
      closed apart from its hole, the side view; `h` carries what the body reads at `y`'s arrows,
      so the rule is closed under substitution. -/
  | five_diaL {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hV : ModalSys.Five = true)
      (hN : ModalSys.Four = false) (y : VarSymb) (hy : ∃ Y, Γ.ref y = some (.VTypeDia Y))
      {A : VarType} {a : Ann A} (h : Term σ (Γ.diaIn y) A a)
      (χ : WFF σ (Ctx.empty.insert (.bnd 0) A) 1) :
      Proof σ Γ Δ (.dia y hy (WFF.holeAt Ctx.NoSlots.slots h χ)) →
      Proof σ Γ Δ (.link hV hN (D := .dia A) (Term.diatm y hy h)
        (WFF.sideDia Ctx.NoSlots.slots χ))
  /-- ⭐**Nothing else is in the moved extent** (weak 5 without 4):
      `◇[d ↦ diatm y h] ◇_d χ(d.dia) ⊢ ◇_y χ(h)`, the converse of `five_diaL`: the extent of the
      object moved across is the image of `y`'s.  Not derivable from `five_diaL`. -/
  | five_dia_backL {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hV : ModalSys.Five = true)
      (hN : ModalSys.Four = false) (y : VarSymb) (hy : ∃ Y, Γ.ref y = some (.VTypeDia Y))
      {A : VarType} {a : Ann A} (h : Term σ (Γ.diaIn y) A a)
      (χ : WFF σ (Ctx.empty.insert (.bnd 0) A) 1) :
      Proof σ Γ Δ (WFF.neg (.link hV hN (D := .dia A) (Term.diatm y hy h)
        (WFF.neg (WFF.sideDia Ctx.NoSlots.slots χ)))) →
      Proof σ Γ Δ (.dia y hy (WFF.holeAt Ctx.NoSlots.slots h χ))
  /-- ⭐**What is possibly necessary of the objects moved across is necessary of them** (weak 5
      without 4): `◇[e ↦ t] □[d ↦ e] χ(d) ⊢ □[d ↦ t] χ(d)`, `five_box` in link form: moved across
      twice from one source is moved across once (`side_side`).  With shapes off, as an object
      moved across has only its section stated. -/
  | five_boxL {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hV : ModalSys.Five = true)
      (hN : ModalSys.Four = false) (hS : ModalSys.shaped = false) {D : DShape} {a : Ann D.ty}
      (t : Term σ Γ D.ty a) (χ : WFF σ (Ctx.empty.insert (.bnd 0) D.ty) 1) :
      Proof σ Γ Δ (WFF.neg (.link hV hN t (WFF.neg (WFF.linkHole hV hN
        (Ctx.NoSlots.slots (Γ := Γ).boxIn.insert _)
        (Term.eta (.root (.bnd 0)) D.ty (Ctx.ref_insert_root _ _ _)) χ)))) →
      Proof σ Γ Δ (WFF.linkHole hV hN Ctx.NoSlots.slots t χ)
  /-- ⭐**Strong 5, the gather** (without 4): along either leg,
      `◇[e ↦ t] ∃n:□B. □[d ↦ e] χ(⟨n.box, d⟩) ⊢ ∃m:□B. □[d ↦ t] χ(⟨m.box, d⟩)`.  A necessary
      object at the arrow's target, read along the arrows across, is one here
      (`Model.necSide_exists`); `χ` reads it beside the objects moved across.  With shapes off,
      as `five_boxL`. -/
  | five_gatherL {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hV : ModalSys.Five = true)
      (hN : ModalSys.Four = false) (hS : ModalSys.shaped = false)
      (h5 : ModalSys.FiveStrong = true) (O : OutLeg Γ) {B : VarType} {D : DShape} {a : Ann D.ty}
      (t : Term σ Γ D.ty a) (χ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd B D.ty)) 1) :
      Proof σ Γ Δ (O.linkDia hV hN t (.ex (.VTypeBox B) (WFF.linkHoleN hV hN
        (((OutLeg.slotsFrom Ctx.NoSlots.slots O).insert _).insert _) (.root (.bnd 1))
        (Ctx.ref_insert_root _ _ _)
        (Term.mono (Ctx.le_insert ((OutLeg.slotsFrom Ctx.NoSlots.slots O).insert _).rf _)
          (Term.eta (.root (.bnd 0)) D.ty (Ctx.ref_insert_root _ _ _))) χ))) →
      Proof σ Γ Δ (.ex (.VTypeBox B) (WFF.linkHoleN hV hN (Ctx.NoSlots.slots.insert _)
        (.root (.bnd 0)) (Ctx.ref_insert_root _ _ _)
        (Term.mono (Ctx.le_insert Ctx.NoSlots.slots.rf _) t) χ))
  /-- ⭐**U with objects, without 4** (`WFF.fiveReflL`): every reached world is reflexive, with
      a loop that names the values of its necessary objects and fixes its possible ones.  A
      closed formula: with 4 it is `five_refl`, whose hat reads objects kept; without 4 nothing is
      kept, so the loop is read as T's collapse, by `∃`.  With shapes off, as `five_refl`. -/
  | five_reflL {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hV : ModalSys.Five = true)
      (hN : ModalSys.Four = false) (hS : ModalSys.shaped = false) {B : VarType} {D : DShape}
      (χ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd B D.ty)) 1) :
      Proof σ Γ Δ ((WFF.fiveReflL hV hN χ).closed Γ)
  -- The links' structural rules (weak 5 without 4; docs "step 5: a gap, the links' structural
  -- rules").  A link is a modality with its slot carried along: K as `K_box` and `K_dia`, β along
  -- maps of tuples as `ret_map`, and a link to nothing is the leg's own modality.
  /-- ⭐**K for links**, `K_box`'s shape with the slot a fresh name `u`: from `Δ ⊢ φ` in the `□`
      view, `□[d ↦ t] Δ ⊢ □[d ↦ t] φ`. -/
  | link_K {Γ : Ctx} [Γ.NoSlots] (hV : ModalSys.Five = true) (hN : ModalSys.Four = false)
      {D : DShape} {a : Ann D.ty} (t : Term σ Γ D.ty a) (u : ℕ)
      (hu : Γ.boxIn.RootFresh (.free u)) {Δ : List (WFF σ (Γ.boxIn.insert (.free u) D.ty) 0)}
      {φ : WFF σ (Γ.boxIn.insert (.free u) D.ty) 0} :
      Proof σ (Γ.boxIn.insert (.free u) D.ty) Δ φ →
      Proof σ Γ (Δ.map fun ψ =>
          .link hV hN t (WFF.bindFree u hu (Ctx.NoSlots.slots (Γ := Γ)).boxIn D.ty ψ))
        (.link hV hN t (WFF.bindFree u hu (Ctx.NoSlots.slots (Γ := Γ)).boxIn D.ty φ))
  /-- ⭐**K for links along a witness**, `K_dia`'s shape with the slot a fresh name `u`: from
      `ψ, Δ₂, Δ₁ ⊢ φ` inside `◇_y`, `◇_y[d ↦ t] ψ, □_y[d ↦ t] Δ₂, □[d ↦ t] Δ₁ ⊢ ◇_y[d ↦ t] φ`. -/
  | linkx_K {Γ : Ctx} [Γ.NoSlots] (hV : ModalSys.Five = true) (hN : ModalSys.Four = false)
      (y : VarSymb) (hy : ∃ Y, Γ.ref y = some (.VTypeDia Y)) {D : DShape} {a : Ann D.ty}
      (t : Term σ Γ D.ty a) (u : ℕ) (hu : (Γ.diaIn y).RootFresh (.free u))
      {Δ₁ : List (WFF σ (Γ.boxIn.insert (.free u) D.ty) 0)}
      {Δ₂ : List (WFF σ ((Γ.diaIn y).insert (.free u) D.ty) 0)}
      {φ ψ : WFF σ ((Γ.diaIn y).insert (.free u) D.ty) 0} :
      Proof σ ((Γ.diaIn y).insert (.free u) D.ty)
        (ψ :: (Δ₂ ++ Δ₁.map (WFF.mono ((Ctx.le_boxIn_diaIn Γ y).insert (.free u) D.ty)))) φ →
      Proof σ Γ
        (.linkx hV hN y hy t (WFF.bindFree u hu ((Ctx.NoSlots.slots (Γ := Γ)).diaIn y) D.ty ψ) ::
          (Δ₂.map (fun χ => WFF.linkxBox hV hN y hy t
              (WFF.bindFree u hu ((Ctx.NoSlots.slots (Γ := Γ)).diaIn y) D.ty χ)) ++
            Δ₁.map fun χ => .link hV hN t (WFF.bindFree u (hu.of_le (Ctx.le_boxIn_diaIn Γ y))
              (Ctx.NoSlots.slots (Γ := Γ)).boxIn D.ty χ)))
        (.linkx hV hN y hy t (WFF.bindFree u hu ((Ctx.NoSlots.slots (Γ := Γ)).diaIn y) D.ty φ))
  /-- ⭐**β along a map of tuples**, `ret_map`'s counterpart, along either leg: if the objects
      moved across, rearranged by `f`, have `Φ`, then the rearranged objects, moved across, do. -/
  | link_map {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hV : ModalSys.Five = true)
      (hN : ModalSys.Four = false) (O : OutLeg Γ) {D E : DShape} (f : D.Map E) {a : Ann D.ty}
      (t : Term σ Γ D.ty a) (Φ : WFF σ (O.view.insert (.bnd 0) E.ty) 1) :
      Proof σ Γ Δ (O.linkL hV hN t (WFF.bodyRepl
        (Term.mono ((Ctx.empty_le O.view).insert (.bnd 0) D.ty) f.hole.2) Φ)) →
      Proof σ Γ Δ (O.linkL hV hN (D := E) (Term.holeRead t f.hole.2) Φ)
  /-- The converse of `link_map`. -/
  | link_comap {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hV : ModalSys.Five = true)
      (hN : ModalSys.Four = false) (O : OutLeg Γ) {D E : DShape} (f : D.Map E) {a : Ann D.ty}
      (t : Term σ Γ D.ty a) (Φ : WFF σ (O.view.insert (.bnd 0) E.ty) 1) :
      Proof σ Γ Δ (O.linkL hV hN (D := E) (Term.holeRead t f.hole.2) Φ) →
      Proof σ Γ Δ (O.linkL hV hN t (WFF.bodyRepl
        (Term.mono ((Ctx.empty_le O.view).insert (.bnd 0) D.ty) f.hole.2) Φ))
  /-- ⭐**A link to nothing is the leg's modality**: `□Φ(()) ⊢ □[d ↦ ()] Φ(d)`, and along a
      witness `◇_y Φ(()) ⊢ ◇_y[d ↦ ()] Φ(d)`. -/
  | link_oneI {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hV : ModalSys.Five = true)
      (hN : ModalSys.Four = false) (O : OutLeg Γ)
      (Φ : WFF σ (O.view.insert (.bnd 0) .VTypeOne) 1) :
      Proof σ Γ Δ (O.prim (WFF.instantiate Ctx.NoSlots.slots .unit Φ)) →
      Proof σ Γ Δ (O.linkL hV hN (D := .one) .unit Φ)
  /-- The converse of `link_oneI`. -/
  | link_oneE {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hV : ModalSys.Five = true)
      (hN : ModalSys.Four = false) (O : OutLeg Γ)
      (Φ : WFF σ (O.view.insert (.bnd 0) .VTypeOne) 1) :
      Proof σ Γ Δ (O.linkL hV hN (D := .one) .unit Φ) →
      Proof σ Γ Δ (O.prim (WFF.instantiate Ctx.NoSlots.slots .unit Φ))
  -- T + 4
  /-- ⭐**A possible object, kept, is realised at each member of its extent** (T + 4):
      `□_x Here(◇_{x.keep}(shift bd), bd)` (`WFF.hereKeep`), for any body `bd` of `x`'s view, as
      `four_dia` is stated.  The address form, `bd = x.dia`, is its η-instance; the general form is
      closed under substitution.  Not derivable (docs §3 4, "T + 4 on paper" (a)). -/
  | here_keep {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hT : ModalSys.T = true)
      (hF : ModalSys.Four = true) (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
      {A : VarType} {a : Ann A} (bd : Term σ (Γ.diaIn x) A a) (hO : ModalSys.Opt = false) :
      Proof σ Γ Δ (WFF.hereKeep hT hF x hx bd hO)
  -- Strong 4
  /-- ⭐**Strong 4: keep is surjective along each arrow** (docs §3 4, "4's strong forms"): an
      object of a liftable type at the far end of any arrow of the leg is the restriction of one
      here — the `□`-lift (`FourStrong`) and the `◇`-lift (`FourStrongW`), along `□` or `◇_x`,
      the four strong rows of 4's grid.  As `ex_elim`: the fresh `c : T` is read kept, `c.keep`,
      in the subproof's hypothesis (`WFF.liftRead`). -/
  | keep_lift {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hF : ModalSys.Four = true)
      {T : VarType} (hl : T.liftableR = true) (O : OutLeg Γ)
      (φ : WFF σ (O.view.insert (.bnd 0) T) 1) (c : ℕ) (hc : Γ.RootFresh (.free c))
      {ψ : WFF σ Γ 0} :
      Proof σ Γ Δ (O.dia (WFF.ex T φ)) →
      Proof σ (Γ.insert (.free c) T)
        (WFF.liftRead hF (VarType.liftable_of_R hl) O hc φ :: Δ.map (WFF.weaken hc.rf T))
        (ψ.weaken hc.rf T) →
      Proof σ Γ Δ ψ
  -- Strong T
  /-- ⭐**Every object has a possible object realised here**, as an `∃`-elimination: the witness
      `c : ◇A` is fresh, and the subproof gets the single hypothesis `Here (η c) t`.  Its validity
      is `Model.posRet_exists`, read as `Model.sat_here_ex`.

      *This used to hand over the realisation schema `WFF.retHyp` instead* — for finitely many
      `□`-view hole formulas with a parameter, that what holds of `t` here holds of the witness
      content in `◇_c`.  Each such instance is `here_intro`'s conclusion for its hole formula, so
      nothing is lost: the schema follows from the atom, not the other way round.  The atom is
      strictly better: no parameter name, no hole-formula list, `◇_c` usable at either polarity,
      and — the reason it matters — the canonical model can put the *atom* into its theory, which is
      what the truth lemma's `here` case needs and what no schema instance supplies (§2d,
      `Model.sat_here_ex`).  The chain now adds exactly that atom (`WorldLang.retSet`), and
      `Canon.spec_of_here` derives `RealDatum.spec` from it. -/
  | T_dia {Γ : Ctx} [Γ.NoSlots] (hT : ModalSys.T = true) (hS : ModalSys.TStrongW = true)
      (A : VarType) {a : Ann A} (t : Term σ Γ A a) (c : ℕ)
      (hc : Γ.RootFresh (.free c))
      {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} :
      Proof σ (Γ.insert (.free c) (.VTypeDia A))
        (WFF.realHyp hT (.root (.free c)) (Ctx.ref_insert_root Γ (.free c) (.VTypeDia A))
            (Term.weaken hc.rf (.VTypeDia A) t) ::
          Δ.map (WFF.weaken hc.rf (.VTypeDia A)))
          (φ.weaken hc.rf (.VTypeDia A)) →
      Proof σ Γ Δ φ
  /-- ⭐**Strong T, the necessary-object form (NecT)**: every object is the value here of a
      necessary object, as an `∃`-elimination like `T_dia`: the fresh `c : □A` and the single
      hypothesis `c.here ≡ t`.  Its validity is `Model.necRet_exists`. -/
  | T_nec {Γ : Ctx} [Γ.NoSlots] (hT : ModalSys.T = true) (hS : ModalSys.TStrong = true)
      (hO : ModalSys.Opt = true) (A : VarType) {a : Ann A} (t : Term σ Γ A a) (c : ℕ)
      (hc : Γ.RootFresh (.free c))
      {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} :
      Proof σ (Γ.insert (.free c) (.VTypeBox A))
        (WFF.necHyp hT hO (.root (.free c)) (Ctx.ref_insert_root Γ (.free c) (.VTypeBox A))
            (Term.weaken hc.rf (.VTypeBox A) t) ::
          Δ.map (WFF.weaken hc.rf (.VTypeBox A)))
          (φ.weaken hc.rf (.VTypeBox A)) →
      Proof σ Γ Δ φ
  -- Strong T, inwards: the realisation predicate
  /-- ⭐**Elimination**: if the possible object `◇_x`-with-content-`bd` is realised here by `t`, then
      what is necessary over `x`'s extent holds of `t` — weak T relativised to the witness.  The
      premise and the conclusion read one hole formula `ψ` twice: inside the view with `bd` in the
      hole (`WFF.viewReadTm`), and here with `t` in it (`WFF.hereRead`).

      Stating it at a `◇`-**term** rather than at a bare address is what makes it survive
      substitution: an entry for a `◇`-typed address is such a term, and its body takes the
      content's place.  The pinned case `bd = x.dia` is the rule one expects, `Here x t, □_x χ ⊢
      χ(t)` (`Proof.here_elimAt`), since every view formula is its abstraction read back. -/
  | here_elim {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hT : ModalSys.T = true)
      {hO : ModalSys.Opt = false} (x : VarSymb)
      (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) {A : VarType}
      {a : Ann A} (t : Term σ Γ A a)
      {a' : Ann A} (bd : Term σ (Γ.diaIn x) A a')
      (ψ : WFF σ (Γ.boxIn.insert (.bnd 0) A) 1) :
      Proof σ Γ Δ (WFF.here hT (Term.diatm x hx bd) t) →
      Proof σ Γ Δ (WFF.boxx x hx (WFF.viewReadTm bd ψ)) →
      Proof σ Γ Δ (WFF.hereRead hT t ψ)
  /-- ⭐**Introduction**: what holds of the realisation here is possible for the witness, this very
      world witnessing it.  The converse of `here_elim` across the same two readings, so the pair is
      one biconditional (`Model.sat_viewReadTm`) split by polarity. -/
  | here_intro {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hT : ModalSys.T = true)
      {hO : ModalSys.Opt = false} (x : VarSymb)
      (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) {A : VarType}
      {a : Ann A} (t : Term σ Γ A a)
      {a' : Ann A} (bd : Term σ (Γ.diaIn x) A a')
      (ψ : WFF σ (Γ.boxIn.insert (.bnd 0) A) 1) :
      Proof σ Γ Δ (WFF.here hT (Term.diatm x hx bd) t) →
      Proof σ Γ Δ (WFF.hereRead hT t ψ) →
      Proof σ Γ Δ (WFF.dia x hx (WFF.viewReadTm bd ψ))
  /-- ⭐**β for the realisation predicate**: the realisation of a body read through a hole term is
      the realisation of the body, read here through the same hole.  This is what lets a witness's
      own realisation decide every `Here` formula about it: with `bd` the witness content, `s`
      ranges over the view terms (`Term.diaAbs` abstracts one), and the value on the right is
      `Term.realiseAt`. -/
  | here_beta {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hT : ModalSys.T = true)
      {hO : ModalSys.Opt = false} (x : VarSymb)
      (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) {A : VarType}
      {a : Ann A} (t : Term σ Γ A a)
      {a' : Ann A} (bd : Term σ (Γ.diaIn x) A a')
      {B : VarType} {b : Ann B}
      (s : Term σ (Γ.boxIn.insert (.bnd 0) A) B b) :
      Proof σ Γ Δ (WFF.here hT (Term.diatm x hx bd) t) →
      Proof σ Γ Δ
        (WFF.here hT (Term.diatm x hx (Term.viewReadTm bd s)) (Term.hereRead hT t s))
  /-- ⭐**A realised witness has a content**: if the world itself lies in `x`'s extent, then every
      possible object over `x` has a value here.  The other half of the pair whose first half is
      `T_dia`: that says every value has a realised witness, this says every realised witness has a
      value.  `Model.posRet_exists` is the first; the totality of a `Pos`-object's content function
      on its extent is the second, so the rule is sound with no condition on the type (§10.15).

      *The premise is realisedness in its minimal expressible form.*  `Dom 𝟙 w` is a single
      point, so
      `Here (diatm x hx unit) unit` says exactly that the reflexive arrow lies in `x`'s extent, and
      `here_beta` at `s := Term.unit` derives it from any atom about `x` — which is why no separate
      formula for realisedness is needed (§10.14).

      *Why the body is arbitrary.*  Stated at the pinned subject `η x` alone the rule would not
      survive substitution: an entry sends `x` to a `◇`-term over another witness, and the pinned
      form is not closed under that — the general form is its closure (§10.11).  With the body
      arbitrary the image of the conclusion is the rule's own conclusion at the substituted body,
      and
      the pinned instance, `bd := η x.dia`, is the one the canonical model consumes. -/
  | here_name {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hT : ModalSys.T = true)
      {hO : ModalSys.Opt = false} (x : VarSymb)
      (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) {B : VarType} {β : Ann B}
      (bd : Term σ (Γ.diaIn x) B β) :
      Proof σ Γ Δ (WFF.here hT (Term.diatm x hx Term.unit) Term.unit) →
      Proof σ Γ Δ (WFF.hereEx hT (Term.diatm x hx bd))
  /-- ⭐**Functionality, substitutionally**: a possible object has one content here, so its two
      candidates are interchangeable in every formula.  This is the form functionality must take
      a `◇`-typed content, where no equation is available: `WFF.eqRec` compares terms at **one**
      annotation, and two names of one content may stand over different witnesses, which no formula
      can equate (§10.3).  Substitutivity needs no annotation agreement — the two instances are
      simply two formulas — so the rule is stated at any subject, any content type and **any two
      annotations**.

      What it subsumes.  The `◇`-free equation is `Proof.here_fun`, the instance at the hole formula
      `eqRec A (η slot) t` with reflexivity as its minor premise.  The transfer of `◇`-facts between
      two names is the instance at `φ = ◇_{.bnd 0} ψ`: substituting a `◇`-term for a witness address
      is `Subst.dia`/`SubE.diaBody`, i.e. `WFF.viewReadTm`, so that instance reads
      `◇_y (viewReadTm bd ψ) ⊢ ◇_{y'} (viewReadTm bd' ψ)` (§10.11).  A `◇`-typed term occurs in a
      formula only inside a `Here` atom — as its subject or within its content — so substitution for
      the slot covers every occurrence there is. -/
  | here_subst {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hT : ModalSys.T = true)
      {hO : ModalSys.Opt = false}
      {A : VarType} {b : Ann (.VTypeDia A)} (s : Term σ Γ (.VTypeDia A) b)
      {a a' : Ann A} (t : Term σ Γ A a) (t' : Term σ Γ A a')
      (φ : WFF σ (Γ.insert (.bnd 0) A) 1) :
      Proof σ Γ Δ (WFF.here hT s t) → Proof σ Γ Δ (WFF.here hT s t') →
      Proof σ Γ Δ (WFF.instantiate Ctx.NoSlots.slots t φ) →
      Proof σ Γ Δ (WFF.instantiate Ctx.NoSlots.slots t' φ)
  /-- ⭐**Leibniz for the content** (docs §10.24–10.25): a realised possible object's content can be
      replaced by an equal one.  `Here` relates a possible object directly to an object one level
      down, a cross-level relation that K's Leibniz cannot see — without `Here`, a possible object
      is only ever used inside a `◇` with its own witness.  `eqRec` compares terms of one
      annotation only, so this never relates contents over different witnesses. -/
  | here_eq {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hT : ModalSys.T = true)
      {hO : ModalSys.Opt = false}
      {A : VarType} {b : Ann (.VTypeDia A)} (s : Term σ Γ (.VTypeDia A) b)
      {a : Ann A} (t t' : Term σ Γ A a) :
      Proof σ Γ Δ (WFF.here hT s t) → Proof σ Γ Δ (eqRec A t t') →
      Proof σ Γ Δ (WFF.here hT s t')
  -- Weak B
  /-- What is possibly necessary is true, `◇□ψ ⊢ ψ`, for a closed `ψ`: some accessible world
      makes `ψ` necessary, and an arrow leads back from it.  `ψ` must be closed because nothing
      of the origin's context can be read two levels in and back.  The familiar `ψ ⊢ □◇ψ` is
      derived from it (`Proof.B_box`). -/
  | B_dia {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (hB : ModalSys.B = true) (ψ : WFF σ Ctx.empty 0) :
      Proof σ Γ Δ (WFF.diaBox (ψ.closed _)) → Proof σ Γ Δ (ψ.closed Γ)
  -- Strong B: `Back` (docs §11.2, §11.5, §11.14).  Stated once over the out leg (`OutLeg`), at the
  -- carrier's body, with hole formulas and terms closed apart from the hole.
  /-- ⭐**`Back`, counit** (weak B's `◇□ψ ⊢ ψ`, named): what is necessary at the end of some arrow
      of the out leg, of the carrier's value there, holds of the value it comes back as — along
      that arrow's way home. -/
  | back_counit {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {A : VarType} {a₀ : Ann A}
      (bd : Term σ O.view.boxIn A a₀) {a : Ann A} (t : Term σ Γ A a)
      (ψ : WFF σ (Ctx.empty.insert (.bnd 0) A) 1) :
      Proof σ Γ Δ (O.back hS bd t) →
      Proof σ Γ Δ (O.dia (WFF.box (WFF.holeRead bd ψ))) →
      Proof σ Γ Δ (WFF.holeRead t ψ)
  /-- ⭐**`Back`, unit** (weak B's `ψ ⊢ □◇ψ`, named): what holds of the value it comes back as is,
      from every arrow of the out leg, possible of the carrier's value — the way home witnessing
      it. -/
  | back_unit {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {A : VarType} {a₀ : Ann A}
      (bd : Term σ O.view.boxIn A a₀) {a : Ann A} (t : Term σ Γ A a)
      (ψ : WFF σ (Ctx.empty.insert (.bnd 0) A) 1) :
      Proof σ Γ Δ (O.back hS bd t) →
      Proof σ Γ Δ (WFF.holeRead t ψ) →
      Proof σ Γ Δ (O.box (WFF.box (WFF.holeRead bd ψ).neg).neg)
  /-- `Back` asserts that its round trip exists: the out leg is nonempty (§11.1, decision of
      2026-10-03). -/
  | back_ne {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {A : VarType} {a₀ : Ann A}
      (bd : Term σ O.view.boxIn A a₀) {a : Ann A} (t : Term σ Γ A a) :
      Proof σ Γ Δ (O.back hS bd t) → Proof σ Γ Δ (O.dia .top)
  /-- ⭐**β**: a carrier mapped by a hole term comes back as its value mapped by the same term. -/
  | back_beta {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {A : VarType} {a₀ : Ann A}
      (bd : Term σ O.view.boxIn A a₀) {a : Ann A} (t : Term σ Γ A a) {B : VarType}
      {b : Ann B} (s : Term σ (Ctx.empty.insert (.bnd 0) A) B b) :
      Proof σ Γ Δ (O.back hS bd t) →
      Proof σ Γ Δ (O.back hS (Term.holeRead bd s) (Term.holeRead t s))
  /-- ⭐**Pairing** (§11.14 check 3): two carriers over one out leg come back as the pair of their
      values — each arrow has one way home, so both are read along it. -/
  | back_pair {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {A : VarType} {a₀ : Ann A}
      (bd : Term σ O.view.boxIn A a₀) {a : Ann A} (t : Term σ Γ A a) {B : VarType}
      {b₀ : Ann B} (bd' : Term σ O.view.boxIn B b₀) {b : Ann B}
      (t' : Term σ Γ B b) :
      Proof σ Γ Δ (O.back hS bd t) → Proof σ Γ Δ (O.back hS bd' t') →
      Proof σ Γ Δ (O.back hS (Term.pair bd bd') (Term.pair t t'))
  /-- **Leibniz for the value.** -/
  | back_eq {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (L : BLeg) {A : VarType} {b : Ann (L.carrier A)}
      (s : Term σ Γ (L.carrier A) b) {a : Ann A} (t t' : Term σ Γ A a) :
      Proof σ Γ Δ (WFF.back hS L s t) → Proof σ Γ Δ (eqRec A t t') →
      Proof σ Γ Δ (WFF.back hS L s t')
  /-- **Leibniz for the carrier** (docs §11.20): equal carriers come back alike.  `back_eq`'s
      twin; needed because "comes back as" is a model primitive at `◇`-typed contents, read off
      the theory's atoms in the canonical model. -/
  | back_eqC {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (L : BLeg) {A : VarType} {b : Ann (L.carrier A)}
      (s s' : Term σ Γ (L.carrier A) b) {a : Ann A} (t : Term σ Γ A a) :
      Proof σ Γ Δ (WFF.back hS L s t) → Proof σ Γ Δ (eqRec (L.carrier A) s s') →
      Proof σ Γ Δ (WFF.back hS L s' t)
  /-- ⭐**The own arrow** (§11.5 (4)): under T the identity is an arrow out, and its only way home
      is the identity, so the carrier read here twice is interchangeable with its value. -/
  | back_here {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (hT : ModalSys.T = true) {A : VarType} {a₀ : Ann A}
      (bd : Term σ Γ.boxIn.boxIn A a₀) {a : Ann A} (t : Term σ Γ A a)
      (φ : WFF σ (Γ.insert (.bnd 0) A) 1) :
      Proof σ Γ Δ ((OutLeg.nec : OutLeg Γ).back hS bd t) →
      Proof σ Γ Δ (WFF.instantiate Ctx.NoSlots.slots t φ) →
      Proof σ Γ Δ (WFF.instantiate Ctx.NoSlots.slots (Term.collapse
        (Ctx.collapses_boxIn_self hT Γ) (Term.collapse (Ctx.collapses_boxIn_self hT Γ.boxIn) bd)) φ)
  /-- ⭐**A kept carrier comes back as its own value** (T + 4, docs §3 5, "`back_keep`: the check"):
      out along an arrow of the leg and home again is the identity, the way home being unique, so
      `b`, kept and read there, comes back as `b` read here.  The own arrow's `back_here` says what
      a carrier's value must be if it comes back; this says that a kept carrier does.  Not derivable
      (`homeUnique` is the only thing that links the way home to the arrow out, and no other rule
      mentions both). -/
  | back_keep {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (hT : ModalSys.T = true) (hF : ModalSys.Four = true) (O : OutLeg Γ) {A : VarType}
      {a : Ann A} (b : Term σ Γ.boxIn A a) :
      Proof σ Γ Δ (O.dia .top) →
      Proof σ Γ Δ (O.back hS (Term.mono O.le_view.boxIn
        (Term.shift (Ctx.shifts_boxIn_boxIn hF Γ) b))
        (Term.collapse (Ctx.collapses_boxIn_self hT Γ) b))
  /-- ⭐**`Back` is the definite description of the returning possibility** (docs §11.18,
      §11.20): if the carrier's object comes back, along any arrow of a nonempty out leg, only as
      `t` — every fresh `c` with `◇[e ↦ c] (e = □bd)` is `t` — then the carrier comes back as `t`.
      `Back`'s **existence of a value**, conditional where `here_name` and `ret_new` are not: the
      one-arrow values must agree.  At `◇`-free contents (there is no equality at `◇` types); it
      subsumes the closed-formula definition `back_def` of §11.5 (3). -/
  | back_ret {Γ : Ctx} [Γ.NoSlots] (hS : ModalSys.BStrong = true) (hB : ModalSys.B = true)
      (O : OutLeg Γ) {A : VarType} (hA : A.diaFree = true) {a₀ : Ann A}
      (bd : Term σ O.view.boxIn A a₀) {a : Ann A} (t : Term σ Γ A a) (c : ℕ)
      (hc : Γ.RootFresh (.free c)) {Δ : List (WFF σ Γ 0)} :
      Proof σ Γ Δ (O.dia .top) →
      Proof σ (Γ.insert (.free c) A)
        ((O.mono (Ctx.le_insert hc.rf A)).ret hS
            (Term.eta (.root (.free c)) A (Ctx.ref_insert_root Γ (.free c) A))
            (WFF.mono ((O.le_view_mono (Ctx.le_insert hc.rf A)).insert (.bnd 0) _)
              (WFF.backRetBody (OutLeg.slotsFrom Ctx.NoSlots.slots O) hA bd)) ::
          Δ.map (WFF.weaken hc.rf A))
        (eqRec A (Term.eta (.root (.free c)) A (Ctx.ref_insert_root Γ (.free c) A))
          (Term.castAnn hA (Term.weaken hc.rf A t))) →
      Proof σ Γ Δ (O.back hS bd t)
  /-- ⭐**Every object comes back** (row 1), as an `∃`-elimination like `T_dia`: wherever there is
      a way out, a fresh carrier `c : □□A` comes back as `t`.  Its validity is
      `Model.backRet_exists`.  Row 2 needs no rule of its own (`Model.backRet_exists`). -/
  | B_strong {Γ : Ctx} [Γ.NoSlots] (hS : ModalSys.BStrong = true) {A : VarType}
      {a : Ann A} (t : Term σ Γ A a) (c : ℕ)
      (hc : Γ.RootFresh (.free c)) {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} :
      Proof σ Γ Δ ((OutLeg.nec : OutLeg Γ).dia .top) →
      Proof σ (Γ.insert (.free c) (.VTypeBox (.VTypeBox A)))
        (WFF.back hS .nec (Term.eta (.root (.free c)) _
            (Ctx.ref_insert_root Γ (.free c) (.VTypeBox (.VTypeBox A))))
            (Term.weaken hc.rf _ t) ::
          Δ.map (WFF.weaken hc.rf (.VTypeBox (.VTypeBox A))))
        (φ.weaken hc.rf (.VTypeBox (.VTypeBox A))) →
      Proof σ Γ Δ φ
  -- Strong B: the returning possibility `◇[d ↦ t] Φ(d)` (`WFF.ret`, docs §11.14).  Its body binds
  -- one necessary object `d : □A` of the far world; several items are packed into one by pairing.
  /-- ⭐**A new returning possibility** (existence, no items yet), as an `∃`-elimination: if some
      accessible world has a necessary object with `Φ`, then for a fresh `c` it comes back as `c` —
      weak B gives the way home. -/
  | ret_new {Γ : Ctx} [Γ.NoSlots] (hS : ModalSys.BStrong = true) (hB : ModalSys.B = true)
      (O : OutLeg Γ) {A : VarType} (Φ : WFF σ (O.view.insert (.bnd 0) (.VTypeBox A)) 1)
      (c : ℕ) (hc : Γ.RootFresh (.free c)) {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} :
      Proof σ Γ Δ (O.dia (WFF.ex (.VTypeBox A) Φ)) →
      Proof σ (Γ.insert (.free c) A)
        ((O.mono (Ctx.le_insert hc.rf A)).ret hS
            (Term.eta (.root (.free c)) A (Ctx.ref_insert_root Γ (.free c) A))
            (WFF.mono ((O.le_view_mono (Ctx.le_insert hc.rf A)).insert (.bnd 0) _) Φ) ::
          Δ.map (WFF.weaken hc.rf A))
        (φ.weaken hc.rf A) →
      Proof σ Γ Δ φ
  /-- ⭐**A companion, at any shape** (existence, extension form): if the returning possibility's
      object has a necessary companion `b` with `Φ(d, b)`, then for a fresh `c` the pair `⟨d, b⟩`
      comes back as `⟨t, c⟩`.  No repacking: that is `ret_map`'s job. -/
  | ret_extS {Γ : Ctx} [Γ.NoSlots] (hS : ModalSys.BStrong = true) (O : OutLeg Γ) {S : RShape}
      {B : VarType} {a : Ann S.flat} (t : Term σ Γ S.flat a)
      (Φ : WFF σ ((O.view.insert (.bnd 0) S.ty).insert (.bnd 1) (.VTypeBox B)) 2)
      (c : ℕ) (hc : Γ.RootFresh (.free c)) {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} :
      Proof σ Γ Δ (O.retS hS S t (WFF.ex (.VTypeBox B) Φ)) →
      Proof σ (Γ.insert (.free c) B)
        ((O.mono (Ctx.le_insert hc.rf B)).retS hS (S.ext B)
            (S.extTm (Term.weaken hc.rf B t)
              (Term.eta (.root (.free c)) B (Ctx.ref_insert_root Γ (.free c) B))).2
            (WFF.mono ((O.le_view_mono (Ctx.le_insert hc.rf B)).insert (.bnd 0) _)
              (WFF.bodySplit (S.extL O.view B).2 (S.extR O.view B).2 Φ)) ::
          Δ.map (WFF.weaken hc.rf B))
        (φ.weaken hc.rf B) →
      Proof σ Γ Δ φ
  /-- ⭐**Naming a companion's return** (docs §11.21): the necessary object at the path `p` into
      the bound object's value here comes back too, as something; name it by a fresh root.  An
      existence rule for a necessary part, as `ret_extS`; under T, what lets the network commit a
      root's here-items. -/
  | ret_compS {Γ : Ctx} [Γ.NoSlots] (hS : ModalSys.BStrong = true) (O : OutLeg Γ) (S : RShape)
      {A : VarType} {cs : List (List Step)} {h : A.CompOk cs} (p : List Step)
      (h' : A.CompOk (p :: cs)) {a : Ann (S.withNec (.boxC A cs h)).flat}
      (t : Term σ Γ (S.withNec (.boxC A cs h)).flat a)
      (Φ : WFF σ (O.view.insert (.bnd 0) (S.withNec (.boxC A cs h)).ty) 1)
      (c : ℕ) (hc : Γ.RootFresh (.free c)) {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} :
      Proof σ Γ Δ (O.retS hS (S.withNec (.boxC A cs h)) t Φ) →
      Proof σ (Γ.insert (.free c) ((A.compAt p).getD .VTypeOne))
        ((O.mono (Ctx.le_insert hc.rf _)).retS hS (S.withNec (.boxC A (p :: cs) h'))
            (RShape.compTm A cs h p h' S (Term.weaken hc.rf _ t)
              (Term.eta (.root (.free c)) _ (Ctx.ref_insert_root Γ (.free c) _))).2
            (WFF.mono ((O.le_view_mono (Ctx.le_insert hc.rf _)).insert (.bnd 0) _)
              (WFF.bodyRepl (RShape.compL O.view A cs h p h' S).2 Φ)) ::
          Δ.map (WFF.weaken hc.rf _))
        (φ.weaken hc.rf _) →
      Proof σ Γ Δ φ
  /-- ⭐**Counit**: what is necessary of the object out there holds of the value it comes back
      as. -/
  | ret_counit {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {A : VarType} {a : Ann A} (t : Term σ Γ A a)
      (ψ : WFF σ (Ctx.empty.insert (.bnd 0) A) 1) :
      Proof σ Γ Δ (O.ret hS t (O.lift (WFF.box (WFF.holeAt
        ((Ctx.NoSlots.slots (Γ := Γ.boxIn)).insert (.VTypeBox A)).boxIn
        (Term.eta (VarSymb.root (.bnd 0)).inner A
          (Ctx.ref_inner (Ctx.ref_insert_root Γ.boxIn (.bnd 0) (.VTypeBox A)))) ψ)))) →
      Proof σ Γ Δ (WFF.holeRead t ψ)
  /-- ⭐**Counit with a carrier** (§11.14): from the arrow out that the returning possibility
      found, the carrier's image comes home along the one way back too, so what is necessary of the
      object and the image together holds of the value and the carrier's value.  Several carriers
      are one by pairing (`back_pair`). -/
  | ret_counitC {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {A C : VarType} {a : Ann A} (y : Term σ Γ A a) {c₀ : Ann C}
      (bd : Term σ O.view.boxIn C c₀) {c : Ann C} (t : Term σ Γ C c)
      (ψ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd A C)) 1) :
      Proof σ Γ Δ (O.ret hS y (WFF.box (WFF.holeAt
        ((Ctx.NoSlots.slots (Γ := O.view)).insert (.VTypeBox A)).boxIn
        (Term.pair (Term.eta (VarSymb.root (.bnd 0)).inner A
            (Ctx.ref_inner (Ctx.ref_insert_root O.view (.bnd 0) (.VTypeBox A))))
          (Term.mono ((Ctx.le_insert (Ctx.NoSlots.slots (Γ := O.view)).rf (.VTypeBox A)).boxIn)
            bd)) ψ))) →
      Proof σ Γ Δ (O.back hS bd t) →
      Proof σ Γ Δ (WFF.holeRead (Term.pair y t) ψ)
  /-- ⭐**Unit** (weak B's `ψ ⊢ □◇ψ`, named; docs §11.17–11.18): what holds here of the value `y`
      and of `s = □sb` is, at the far end of `◇[d₁ ↦ y]`, possible looking back — the way home
      leads here, `s` itself is the object, and it comes back along the arrow out as `sb`.  The
      body `Ψ` is kept: the new conjunct holds at that far world, not at every successor.  With
      companions `cs` (under T), `s`'s companions come back too, as their contents read along the
      arrow out (`WFF.unitBodyC`, docs §11.21); `Proof.ret_unit` is the case without. -/
  | ret_unitC {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {C A : VarType} (co : List (List Step)) (ho : C.CompOk co)
      {c : Ann (C.compsFlat co)} (y : Term σ Γ (C.compsFlat co) c)
      (Ψ : WFF σ (O.view.insert (.bnd 0) (.VTypeBox C)) 1) {a₀ : Ann A}
      (sb : Term σ Γ.boxIn A a₀) (cs : List (List Step)) (h : A.CompOk cs)
      (θ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd (C.compsFlat co) (.VTypeBox A))) 1) :
      Proof σ Γ Δ (O.retS hS (.nec (.boxC C co ho)) y Ψ) →
      Proof σ Γ Δ (WFF.holeRead (Term.pair y (Term.boxtm sb)) θ) →
      Proof σ Γ Δ (O.retS hS (.nec (.boxC C co ho)) y
        (WFF.and Ψ (O.lift (WFF.unitBodyC hS co ho sb cs h θ))))
  /-- ⭐**The witnessed unit** (docs §11.17): along `x`'s arrow, the way home brings back both the
      necessary object `□sb` and the witness itself, realised along the way back with content `u`
      — the witness's share of the round trip, as `K_dia` carries it. -/
  | ret_unitWC {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      {x : VarSymb} (hx : ∃ X', Γ.ref x = some (.VTypeDia X')) {C A X : VarType}
      (co : List (List Step)) (ho : C.CompOk co)
      {c : Ann (C.compsFlat co)} (y : Term σ Γ (C.compsFlat co) c)
      (Ψ : WFF σ ((Γ.diaIn x).insert (.bnd 0) (.VTypeBox C)) 1)
      {a₀ : Ann A} (sb : Term σ Γ.boxIn A a₀) {b₀ : Ann X} (u : Term σ (Γ.diaIn x) X b₀)
      (cs : List (List Step)) (h : A.CompOk cs)
      (θ : WFF σ (Ctx.empty.insert (.bnd 0)
        (.VTypeProd (C.compsFlat co) (RShape.wit (.box A) X).ty)) 1) :
      Proof σ Γ Δ (WFF.retxS hS x hx (.nec (.boxC C co ho)) y Ψ) →
      Proof σ Γ Δ (WFF.holeRead (Term.pair y (Term.pair (Term.boxtm sb) (Term.diatm x hx u))) θ) →
      Proof σ Γ Δ (WFF.retxS hS x hx (.nec (.boxC C co ho)) y
        (WFF.and Ψ (WFF.unitBodyWC hS co ho sb u cs h θ)))
  /-- ⭐**The unit along a returned possible part**: if the object out there has a possible part
      realised along the way back, home is reached along it. -/
  | ret_unitDC {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {C X A : VarType} (co : List (List Step)) (ho : C.CompOk co)
      {c : Ann (.VTypeProd (C.compsFlat co) X)} (y : Term σ Γ (.VTypeProd (C.compsFlat co) X) c)
      (Ψ : WFF σ (O.view.insert (.bnd 0) (RShape.wit (.box C) X).ty) 1) {a₀ : Ann A}
      (sb : Term σ Γ.boxIn A a₀) (cs : List (List Step)) (h : A.CompOk cs)
      (θ : WFF σ (Ctx.empty.insert (.bnd 0)
        (.VTypeProd (.VTypeProd (C.compsFlat co) X) (.VTypeBox A))) 1) :
      Proof σ Γ Δ (O.retS hS (.wit (.boxC C co ho) X) y Ψ) →
      Proof σ Γ Δ (WFF.holeRead (Term.pair y (Term.boxtm sb)) θ) →
      Proof σ Γ Δ (O.retS hS (.wit (.boxC C co ho) X) y
        (WFF.and Ψ (O.lift (WFF.unitBodyDC hS co ho sb cs h θ))))
  /-- ⭐**The doubly witnessed unit** (docs §11.20): along `x`'s arrow with a returned possible part,
      home is reached along that part, where `sb`'s object comes back and `x` itself is realised
      with content `u` — `ret_unitW` and `ret_unitD` at the form with both witnesses. -/
  | ret_unitWDC {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      {x : VarSymb} (hx : ∃ X', Γ.ref x = some (.VTypeDia X')) {C Xe A X : VarType}
      (co : List (List Step)) (ho : C.CompOk co)
      {c : Ann (.VTypeProd (C.compsFlat co) Xe)}
      (y : Term σ Γ (.VTypeProd (C.compsFlat co) Xe) c)
      (Ψ : WFF σ ((Γ.diaIn x).insert (.bnd 0) (RShape.wit (.box C) Xe).ty) 1) {a₀ : Ann A}
      (sb : Term σ Γ.boxIn A a₀) {b₀ : Ann X} (u : Term σ (Γ.diaIn x) X b₀)
      (cs : List (List Step)) (h : A.CompOk cs)
      (θ : WFF σ (Ctx.empty.insert (.bnd 0)
        (.VTypeProd (.VTypeProd (C.compsFlat co) Xe) (RShape.wit (.box A) X).ty)) 1) :
      Proof σ Γ Δ (WFF.retxS hS x hx (.wit (.boxC C co ho) Xe) y Ψ) →
      Proof σ Γ Δ (WFF.holeRead (Term.pair y (Term.pair (Term.boxtm sb) (Term.diatm x hx u))) θ) →
      Proof σ Γ Δ (WFF.retxS hS x hx (.wit (.boxC C co ho) Xe) y
        (WFF.and Ψ (WFF.unitBodyWDC hS co ho sb u cs h θ)))
  /-- ⭐**The counit of a possible part**: what holds along all of a possible part's arrows holds,
      at its content along the way home, of the value it comes back as. -/
  | ret_counitD {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      {C X : VarType} {c : Ann (.VTypeProd C X)} (y : Term σ Γ (.VTypeProd C X) c)
      (ψ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd C X)) 1) :
      Proof σ Γ Δ (WFF.retS hS (.wit (.box C) X) y (WFF.counitBodyD ψ)) →
      Proof σ Γ Δ (WFF.holeRead y ψ)
  /-- **Monotonicity** in the body, along any leg, at any shape. -/
  | ret_monoS {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {S : RShape} {a : Ann S.flat} (t : Term σ Γ S.flat a)
      (Φ Φ' : WFF σ (O.view.insert (.bnd 0) S.ty) 1) :
      Proof σ Γ Δ (O.retS hS S t Φ) →
      Proof σ Γ Δ (O.box (WFF.all S.ty (WFF.imp Φ Φ'))) →
      Proof σ Γ Δ (O.retS hS S t Φ')
  /-- A returning possibility is a possibility, along its leg, at any shape. -/
  | ret_diaS {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {S : RShape} {a : Ann S.flat} (t : Term σ Γ S.flat a)
      (Φ : WFF σ (O.view.insert (.bnd 0) S.ty) 1) :
      Proof σ Γ Δ (O.retS hS S t Φ) →
      Proof σ Γ Δ (O.dia (WFF.ex S.ty Φ))
  /-- ⭐**β along a map of shapes**: if the object's image under `F` has `Φ`, then the image is an
      object with `Φ` coming back as the value's image (`ShapeMap.comesBack`).  Repacking,
      projection and hole terms on items are all instances. -/
  | ret_map {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {S : RShape} {T : NShape} (F : ShapeMap σ S.necPart T) {a : Ann S.flat}
      (y : Term σ Γ S.flat a) (Φ : WFF σ (O.view.insert (.bnd 0) (S.withNec T).ty) 1) :
      Proof σ Γ Δ (O.retS hS S y (WFF.bodyRepl
        (Term.mono ((Ctx.empty_le O.view).insert (.bnd 0) S.ty) (ShapeMap.liftObj S F).2) Φ)) →
      Proof σ Γ Δ (O.retS hS (S.withNec T) (Term.holeRead y (ShapeMap.liftVal S F).2) Φ)
  /-- ⭐**β on the possible part** (docs §11.20, the audit), `ret_map`'s counterpart for the one
      possible part: if the object whose possible part is `diatm e h(d.box, e.dia)` has `Φ`, then
      it is an object with `Φ` coming back with content the image of the value under `h` — what
      holds of the witness `e` holds of any term with `e` as its witness.  The necessary part may
      carry companions (§11.21, step 8), kept as they are; `h` reads its contents. -/
  | ret_mapD {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {C X Z : VarType} {cs : List (List Step)} {hcs : C.CompOk cs} {b : Ann Z}
      (h : Term σ (Ctx.empty.insert (.bnd 0) (.VTypeProd C X)) Z b)
      {a : Ann (RShape.wit (.boxC C cs hcs) X).flat}
      (y : Term σ Γ (RShape.wit (.boxC C cs hcs) X).flat a)
      (Φ : WFF σ (O.view.insert (.bnd 0) (RShape.wit (.boxC C cs hcs) Z).ty) 1) :
      Proof σ Γ Δ (O.retS hS (.wit (.boxC C cs hcs) X) y (WFF.bodyRepl
        (Term.mono ((Ctx.empty_le O.view).insert (.bnd 0) _) (ShapeMap.possObj h).2) Φ)) →
      Proof σ Γ Δ (O.retS hS (.wit (.boxC C cs hcs) Z)
        (Term.holeRead y (ShapeMap.possValC h cs hcs).2) Φ)
  -- Strong B with witnessed ways home (rows 3–4, docs §11.23): `Model.posBack_exists`, read at
  -- a returning possibility's way home.  Read at its arrow out it names the route, which is
  -- derivable (`Proof.ret_route_node`).
  /-- ⭐**Realising along the way home**: a returning possibility's way home lies in the extent of
      some possible object at the far end, with any given content here — B's unit `A → □◇A`,
      per arrow, as strong T's `T_dia` is `A → ◇A` at the identity arrow.  Only from a
      necessary shape: two contents are realised together by pairing them, never by joining two
      possible parts. -/
  | ret_realise {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (hW : ModalSys.BStrongW = true) (O : OutLeg Γ) (N : NShape) {X : VarType}
      {a : Ann N.flat} (y : Term σ Γ N.flat a) {c₀ : Ann X} (c : Term σ Γ X c₀)
      (Φ : WFF σ (O.view.insert (.bnd 0) N.ty) 1) :
      Proof σ Γ Δ (O.retS hS (.nec N) y Φ) →
      Proof σ Γ Δ (O.retS hS (.wit N X) (Term.pair y c)
        (WFF.bodyRepl (RShape.realL O.view N X).2 Φ))
  /-- ⭐**A kept possible object comes back as its own content** (T + 4), `back_keep` for a possible
      part, with `ret_bridge` built in since no `Back` atom reads one: out along an arrow of the
      leg and home again is the identity (`homeUnique`), so the way home lies in the kept object's
      extent exactly as the identity lies in the object's own, with the same content.  It is
      `ret_hereWC` at any arrow, and `ret_realise` with the witness named: `T_dia` gives it the
      name.  With `ret_bridge` it is the converse of `Proof.retW_lift`.  Stated at a `◇`-term, as
      `here_keep` is, to survive substitution.  Not derivable along `pos` (docs, "`.wit` truth ⇒
      membership"): only `ret_realise` and `ret_unitWDC` put a witnessed atom on a new arrow of
      `◇_y`, and the latter needs one already. -/
  | ret_keep {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (hT : ModalSys.T = true) (hF : ModalSys.Four = true) (O : OutLeg Γ) (N : NShape)
      (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) {A : VarType} {b₀ : Ann A}
      (bd : Term σ (Γ.diaIn x) A b₀) {c₀ : Ann A} (c : Term σ Γ A c₀) {a : Ann N.flat}
      (y : Term σ Γ N.flat a) (Φ : WFF σ (O.view.insert (.bnd 0) (RShape.wit N A).ty) 1) :
      Proof σ Γ Δ (WFF.here hT (Term.diatm x hx bd) c) →
      Proof σ Γ Δ (O.retS hS (.nec N) y (WFF.bodyRepl (RShape.keepL hF O N hx bd).2 Φ)) →
      Proof σ Γ Δ (O.retS hS (.wit N A) (Term.pair y c) Φ)
  /-- **Leibniz for the value**, along any leg, at any shape (docs §11.20: generalised from the
      `□` shape, which is derived, `Proof.ret_eq`, as `ret_monoS` generalised `ret_mono`). -/
  | ret_eqS {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {S : RShape} {a : Ann S.flat} (t t' : Term σ Γ S.flat a)
      (Φ : WFF σ (O.view.insert (.bnd 0) S.ty) 1) :
      Proof σ Γ Δ (O.retS hS S t Φ) → Proof σ Γ Δ (eqRec S.flat t t') →
      Proof σ Γ Δ (O.retS hS S t' Φ)
  /-- ⭐**The own arrow** (T): a necessary object here with `Φ` at this very world comes back as its
      value here — the identity is an arrow out and its own way home. -/
  | ret_hereC {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (hT : ModalSys.T = true) {A : VarType} {a₀ : Ann A}
      (sb : Term σ Γ.boxIn A a₀) (cs : List (List Step)) (h : A.CompOk cs)
      (Φ : WFF σ (Γ.boxIn.insert (.bnd 0) (.VTypeBox A)) 1) :
      Proof σ Γ Δ (WFF.hereRead hT (Term.boxtm sb) Φ) →
      Proof σ Γ Δ (WFF.retS hS (.nec (.boxC A cs h))
        (Term.collapse (Ctx.collapses_boxIn_self hT Γ) (compsVal sb cs h).2) Φ)
  /-- ⭐**The own arrow, witnessed** (§11.21, risk 2): the possible part realised here by `u`
      (`Here(p, u)`) is `ComesBack`'s witness clause at the identity. -/
  | ret_hereWC {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (hT : ModalSys.T = true) {A Y : VarType} {a₀ : Ann A}
      (sb : Term σ Γ.boxIn A a₀) (cs : List (List Step)) (h : A.CompOk cs)
      {b : Ann (.VTypeDia Y)} (p : Term σ Γ (.VTypeDia Y) b) {c : Ann Y} (u : Term σ Γ Y c)
      (Φ : WFF σ (Γ.boxIn.insert (.bnd 0) (.VTypeProd (.VTypeBox A) (.VTypeDia Y))) 1) :
      Proof σ Γ Δ (WFF.here hT p u) →
      Proof σ Γ Δ (WFF.hereRead hT (Term.pair (Term.boxtm sb) p) Φ) →
      Proof σ Γ Δ (WFF.retS hS (.wit (.boxC A cs h) Y)
        (Term.pair (Term.collapse (Ctx.collapses_boxIn_self hT Γ) (compsVal sb cs h).2) u) Φ)
  /-- ⭐**The own arrow along `◇_x`** (§11.21, risk 2): with the identity in `x`'s extent
      (`Here(◇_x bd, t₀)`), what holds here of `t₀` and the object holds out there, at the
      identity, of the content `bd` and the object — stated at a hole formula, as `here_intro`
      is. -/
  | ret_hereXC {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (hT : ModalSys.T = true) (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
      {X A : VarType} {a₁ : Ann X} (bd : Term σ (Γ.diaIn x) X a₁) {a' : Ann X}
      (t₀ : Term σ Γ X a') {a₀ : Ann A} (sb : Term σ Γ.boxIn A a₀) (cs : List (List Step))
      (h : A.CompOk cs) (χ : WFF σ (Γ.boxIn.insert (.bnd 0) (.VTypeProd X (.VTypeBox A))) 1) :
      Proof σ Γ Δ (WFF.here hT (Term.diatm x hx bd) t₀) →
      Proof σ Γ Δ (WFF.hereRead hT (Term.pair t₀ (Term.boxtm sb)) χ) →
      Proof σ Γ Δ (WFF.retxS hS x hx (.nec (.boxC A cs h))
        (Term.collapse (Ctx.collapses_boxIn_self hT Γ) (compsVal sb cs h).2)
        (WFF.viewBody hx bd χ))
  /-- ⭐**The own arrow along `◇_x`, witnessed**: `ret_hereXC` with the possible part realised
      here by `u`. -/
  | ret_hereXWC {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (hT : ModalSys.T = true) (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
      {X A Y : VarType} {a₁ : Ann X} (bd : Term σ (Γ.diaIn x) X a₁) {a' : Ann X}
      (t₀ : Term σ Γ X a') {a₀ : Ann A} (sb : Term σ Γ.boxIn A a₀) (cs : List (List Step))
      (h : A.CompOk cs) {b : Ann (.VTypeDia Y)} (p : Term σ Γ (.VTypeDia Y) b) {c : Ann Y}
      (u : Term σ Γ Y c)
      (χ : WFF σ (Γ.boxIn.insert (.bnd 0)
        (.VTypeProd X (.VTypeProd (.VTypeBox A) (.VTypeDia Y)))) 1) :
      Proof σ Γ Δ (WFF.here hT (Term.diatm x hx bd) t₀) →
      Proof σ Γ Δ (WFF.here hT p u) →
      Proof σ Γ Δ (WFF.hereRead hT (Term.pair t₀ (Term.pair (Term.boxtm sb) p)) χ) →
      Proof σ Γ Δ (WFF.retxS hS x hx (.wit (.boxC A cs h) Y)
        (Term.pair (Term.collapse (Ctx.collapses_boxIn_self hT Γ) (compsVal sb cs h).2) u)
        (WFF.viewBody hx bd χ))
  /-- ⭐**`Back` at the own arrow, along `◇_y`** (§11.21, risk 2): with the identity in `y`'s
      extent, the carrier's body read twice there (named by the `Here` atom) is interchangeable
      with its value. -/
  | back_hereX {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (hT : ModalSys.T = true) (y : VarSymb) (hy : ∃ Y, Γ.ref y = some (.VTypeDia Y))
      {A : VarType} {a₀ : Ann A} (bd : Term σ (Γ.diaIn y).boxIn A a₀) {a : Ann A}
      (t : Term σ Γ A a) {a' : Ann A} (t₀ : Term σ Γ A a') (φ : WFF σ (Γ.insert (.bnd 0) A) 1) :
      Proof σ Γ Δ ((OutLeg.pos y hy : OutLeg Γ).back hS bd t) →
      Proof σ Γ Δ (WFF.here hT
        (Term.diatm y hy (Term.collapse (Ctx.collapses_boxIn_self hT (Γ.diaIn y)) bd)) t₀) →
      Proof σ Γ Δ (WFF.instantiate Ctx.NoSlots.slots t φ) →
      Proof σ Γ Δ (WFF.instantiate Ctx.NoSlots.slots t₀ φ)
  /-- ⭐**Bridging** (§11.14): a carrier that comes back as `t`, possibly with `Φ` of its image out
      there, is a returning possibility with value `t` along its out leg, plain or witnessed. -/
  | ret_bridge {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
      (O : OutLeg Γ) {A : VarType} {a₀ : Ann A}
      (bd : Term σ O.view.boxIn A a₀) {a : Ann A} (t : Term σ Γ A a)
      (Φ : WFF σ (O.view.insert (.bnd 0) (.VTypeBox A)) 1) :
      Proof σ Γ Δ (O.back hS bd t) →
      Proof σ Γ Δ (O.dia (O.bodyRead (Term.boxtm bd) Φ)) →
      Proof σ Γ Δ (O.ret hS t Φ)
  -- `⇑` (docs §12.65, §12.66): a K modality with exactly one home.  Gated to `ModalSys.upOn`.
  /-- ⭐**`⇑` is a K modality**: from `Δ ⊢ φ` in `⇑`'s view, `⇑Δ ⊢ ⇑φ`. -/
  | up_K {Γ : Ctx} (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true)
      {Δ : List (WFF σ Γ.up 0)} {φ : WFF σ Γ.up 0} :
      Proof σ Γ.up Δ φ → Proof σ Γ (Δ.map (WFF.up hU hh)) (.up hU hh φ)
  /-- There is a home: `⇑⊥ ⊢ ⊥`. -/
  | up_bot {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (hU : ModalSys.upOn = true)
      (hh : Γ.home.isSome = true) :
      Proof σ Γ Δ (.up hU hh .bot) → Proof σ Γ Δ .bot
  /-- There is one home: `¬⇑φ ⊢ ⇑¬φ`. -/
  | up_neg {Γ : Ctx} {Δ : List (WFF σ Γ 0)} (hU : ModalSys.upOn = true)
      (hh : Γ.home.isSome = true) {φ : WFF σ Γ.up 0} :
      Proof σ Γ Δ (WFF.up hU hh φ).neg → Proof σ Γ Δ (.up hU hh φ.neg)
  /-- ⭐**Home is home** (U2, docs §12.66): what holds here holds back here from every successor,
      `φ°` being `φ` one level out (`Subst.homeShift`).  Without T and 4 for now: substitution
      through `⇑` is junk there (docs §12.67, 3c).  The context conditions are `WFF.subst`'s
      (`Ctx.SlotsFrom.homes`, `.fresh`), carried by `Ctx.NoSlots`. -/
  | up_home {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)}
      (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
      {φ : WFF σ Γ 0} :
      Proof σ Γ Δ φ → Proof σ Γ Δ (.box (.up hU rfl (WFF.subst VarSymb.upShift
        (Subst.homeShift Γ) Subst.ok_homeShift Subst.coh_homeShift Ctx.NoSlots.slots
        (Ctx.slotsFrom_boxIn_up hU) φ)))
  /-- ⭐**B's transfer** (B1, docs §12.66): what holds at every successor holds, read back, at
      home: `□χ ⊢ ⇑ret(χ)`, for up-local `χ` (every `⇑` in it returns inside it).  `ret` sends an
      item `u.box` to `u`'s back entry and a witness to its back witness (`Subst.retS`).  Without
      T and 4 for now. -/
  | B_up {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)}
      (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
      (hh : Γ.home.isSome = true) {χ : WFF σ Γ.boxIn 0} (hχ : χ.upReach = 0) :
      Proof σ Γ Δ (.box χ) → Proof σ Γ Δ (.up hU hh (WFF.subst (Subst.retIdx Γ)
        (Subst.retS Γ.up) (Subst.ok_retS_box hU hF)
        (Subst.coh_retS_box hU hF (Ctx.NoSlots.upFreshH (Γ := Γ) hU).self)
        Ctx.NoSlots.slots (Ctx.slotsFrom_up' hU) χ))
  /-- ⭐**A round-trip value is a home object** ((N), docs §12.68, 3b-3d): what a successor reads
      back home, `b` in `⇑`'s view, is one of the home's own objects `z`.  The natural-deduction
      face of `GKN`-B's births (§12.52 (R)); with U2 and U3 it gives the Barcan form for `□⇑`.
      An elimination rule, in `ex_elim`'s shape: `z` is a fresh root. -/
  | up_name {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hU : ModalSys.upOn = true)
      (u : ℕ) (hu : Γ.RootFresh (.free u)) {A : VarType} {a : Ann A}
      (b : Term σ Γ.boxIn.up A a) (ψ : WFF σ Γ.boxIn.up 0) {χ : WFF σ Γ 0} :
      Proof σ Γ Δ (WFF.posUp hU ψ) →
      Proof σ (Γ.insert (.free u) A)
        (WFF.upNamed hU u hu.rf b ψ :: Δ.map (WFF.weaken hu.rf A)) (χ.weaken hu.rf A) →
      Proof σ Γ Δ χ
  /-- ⭐**A round-trip value is a home object, for any successor object** ((N_b), docs §12.81 6):
      where some successor has an object `n` with `Φ`, its round trip `b` (a term of `⇑`'s view,
      `n` in scope) is one of the home's objects `z`.  (N) generalised from items to objects bound
      at the successor: the ND face of `GKN`-B's births of a child's objects, derived in a focused
      stacked ND (§12.81 7).  In `ex_elim`'s shape: `z` is a fresh root. -/
  | up_nameB {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hU : ModalSys.upOn = true)
      (u : ℕ) (hu : Γ.RootFresh (.free u)) {A : VarType} (B : VarType)
      (Φ : WFF σ (Γ.boxIn.insert (.bnd 0) B) 1) {a : Ann A}
      (b : Term σ (Γ.boxIn.insert (.bnd 0) B).up A a) {χ : WFF σ Γ 0} :
      Proof σ Γ Δ (WFF.posEx B Φ) →
      Proof σ (Γ.insert (.free u) A)
        (WFF.upNamedB hU u hu B Φ b :: Δ.map (WFF.weaken hu.rf A)) (χ.weaken hu.rf A) →
      Proof σ Γ Δ χ
  /-- ⭐**The loop successor's objects are the home's** ((Loop_b), docs §12.82–83): where some
      successor `x` has, at every successor, an object `m` with `Q(m, c.box)` whose value back at
      `x` is `s`, the home (one of `x`'s successors under B) has one: a home object `o` with
      `Q(o, z)`, where `z` is the parameter `c`'s back value, and `o`'s value at `x` is `s`.  `Q`
      is closed, read with a pair `(o, z)`; `c` is bound at `x` (a tuple bundles several).  The ND
      face of `GKN`-B's `□L` along the converse edge, derived in a focused stacked ND (§12.81 8); a
      stand-in until the clean-up.  In `ex_elim`'s shape: `p = (o, z)` is a fresh root. -/
  | loop_b {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hU : ModalSys.upOn = true)
      (u : ℕ) (hu : Γ.RootFresh (.free u)) (B' C B : VarType) (Θ : WFF σ (Γ.loopBX B' C) 2)
      {as : Ann B} (s : Term σ (Γ.loopBX B' C) B as)
      (Q : WFF σ (Ctx.empty.insert (.bnd 0) (VarType.loopB B C)) 1) {χ : WFF σ Γ 0} :
      Proof σ Γ Δ (WFF.loopBPre hU B' C B Θ s Q) →
      Proof σ (Γ.insert (.free u) (VarType.loopB B C))
        (WFF.loopBHyp hU u hu B' C B Θ s Q :: Δ.map (WFF.weaken hu.rf _))
        (χ.weaken hu.rf _) →
      Proof σ Γ Δ χ
  /-- ⭐**A back witness is a home witness** ((N◇), docs §12.72): what a successor reads back home
      as an optional object — a back witness `q` of `⇑`'s view, with a content term `c` in its
      view — is a witness of the home, `u`.  (N)'s optional-object form (its `b` a term, here
      `(q, c)`, the form substitution keeps), in `ex_elim`'s shape: `u` is a fresh witness root. -/
  | up_nameW {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hU : ModalSys.upOn = true)
      (u : ℕ) (hu : Γ.RootFresh (.free u)) {X Y : VarType} (q : VarSymb)
      (hq : Γ.boxIn.up.wit q = some Y) (hb : q.backOf.isSome = true) {a : Ann X}
      (c : Term σ (Γ.boxIn.up.optIn q) X a) (ψ : WFF σ Γ.boxIn.up 0) {χ : WFF σ Γ 0} :
      Proof σ Γ Δ (WFF.posUp hU ψ) →
      Proof σ (Γ.addWit u X)
        (WFF.upNamedW hU u hu q hq c ψ :: Δ.map (WFF.mono (Ctx.le_addWit hu X)))
        (χ.mono (Ctx.le_addWit hu X)) →
      Proof σ Γ Δ χ
  /-- ⭐**The loop** (docs §12.76): the home, entered back from here along the stack's own
      arrows, is a successor.  There hold the `□`-hypotheses `Θ`, the home's closed fact `ψ`, and
      every round-trip clause `RT(ρ)`; what it says of here, `⇑φ°`, holds here.  §12.74's (Inv)
      as a rule, so that one successor carries every clause it needs. -/
  | loop {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)}
      (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
      (hh : Γ.home.isSome = true) (ψ : WFF σ Ctx.empty 0)
      (ρs : List (Σ A : VarType, WFF σ (Ctx.empty.insert (.bnd 1) A) 2))
      {Θ : List (WFF σ Γ.boxIn 0)} {φ : WFF σ Γ 0} :
      Proof σ Γ Δ (.up hU hh (ψ.mono (Ctx.empty_le _))) →
      Proof σ Γ.boxIn (ψ.mono (Ctx.empty_le _) ::
          (ρs.map fun ρ => WFF.loopRT hU hh ρ.1 ρ.2) ++ Θ)
        (.up hU rfl (WFF.subst VarSymb.upShift (Subst.homeShift Γ) Subst.ok_homeShift
          Subst.coh_homeShift Ctx.NoSlots.slots (Ctx.slotsFrom_boxIn_up hU) φ)) →
      Proof σ Γ (Δ ++ Θ.map fun χ => WFF.box (Γ := Γ) χ) φ
  /-- ⭐**The loop with home parameters** (docs §12.77): as `loop`, at a linked view whose home's
      `□` view it contains, the loop successor also has copies `ō` of home terms `tᵢ = boxtm sᵢ`:
      `oᵢ.back ≡ sᵢ°` (read back here, the copy is the term's value here), and the home fact
      `ψ(ȳ)` about the terms holds of the copies. -/
  | loopP {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)}
      (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
      (hh : Γ.home.isSome = true) (hlk : Γ.linked = true) (hle : Γ.homeD.boxIn.Le Γ)
      {Bs : List VarType} (ps : TermList σ Γ.homeD.boxIn Bs)
      (ψ : WFF σ (Ctx.empty.insertSlots 0 Bs) (0 + Bs.length))
      (ρs : List (Σ A : VarType, WFF σ (Ctx.empty.insert (.bnd 1) A) 2))
      {Θ : List (WFF σ Γ.boxIn 0)} {φ : WFF σ Γ 0} :
      Proof σ Γ Δ (.up hU hh (WFF.loopHomeEx (ModalSys.Opt_of_upOn hU)
        (Subst.ShiftFits.upFrom Γ Γ.homeD) (Ctx.slotsFrom_up' hU) ps
        (ψ.mono ((Ctx.empty_le _).insertSlots 0 _)))) →
      Proof σ Γ.boxIn (WFF.loopCopyEx hU (ModalSys.Opt_of_upOn hU) Ctx.NoSlots.slots.boxIn rfl hle
          ps (ψ.mono ((Ctx.empty_le _).insertSlots 0 _)) ::
          (ρs.map fun ρ => WFF.loopRT hU hh ρ.1 ρ.2) ++ Θ)
        (.up hU rfl (WFF.subst VarSymb.upShift (Subst.homeShift Γ) Subst.ok_homeShift
          Subst.coh_homeShift Ctx.NoSlots.slots (Ctx.slotsFrom_boxIn_up hU) φ)) →
      Proof σ Γ (Δ ++ Θ.map fun χ => WFF.box (Γ := Γ) χ) φ

/-! ## Handling hypotheses -/

namespace Proof

variable {σ : Signature} {Γ : Ctx}

/-- **Monotonicity** of a returning possibility at a necessary object (`ret_monoS`'s box
    instance). -/
def ret_mono {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)}
    (hS : ModalSys.BStrong = true) (O : OutLeg Γ) {A : VarType} {a : Ann A} (t : Term σ Γ A a)
    (Φ Φ' : WFF σ (O.view.insert (.bnd 0) (.VTypeBox A)) 1)
    (p : Proof σ Γ Δ (O.ret hS t Φ))
    (q : Proof σ Γ Δ (O.box (WFF.all (.VTypeBox A) (WFF.imp Φ Φ')))) :
    Proof σ Γ Δ (O.ret hS t Φ') :=
  Proof.ret_monoS hS O (S := .box A) t Φ Φ' p q

/-- ⭐**Unit** at an object without companions (`ret_unitC` at `[]`). -/
def ret_unit {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
    (O : OutLeg Γ) {C A : VarType} {c : Ann C} (y : Term σ Γ C c)
    (Ψ : WFF σ (O.view.insert (.bnd 0) (.VTypeBox C)) 1) {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀)
    (θ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd C (.VTypeBox A))) 1)
    (p : Proof σ Γ Δ (O.ret hS y Ψ))
    (q : Proof σ Γ Δ (WFF.holeRead (Term.pair y (Term.boxtm sb)) θ)) :
    Proof σ Γ Δ (O.ret hS y (WFF.and Ψ (O.lift (WFF.unitBody hS sb θ)))) :=
  Proof.ret_unitC hS O [] (Or.inl rfl) y Ψ sb [] (Or.inl rfl) θ p q

/-- ⭐**The witnessed unit** at an object without companions (`ret_unitWC` at `[]`). -/
def ret_unitW {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
    {x : VarSymb} (hx : ∃ X', Γ.ref x = some (.VTypeDia X')) {C A X : VarType}
    {c : Ann C} (y : Term σ Γ C c) (Ψ : WFF σ ((Γ.diaIn x).insert (.bnd 0) (.VTypeBox C)) 1)
    {a₀ : Ann A} (sb : Term σ Γ.boxIn A a₀) {b₀ : Ann X} (u : Term σ (Γ.diaIn x) X b₀)
    (θ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd C (RShape.wit (.box A) X).ty)) 1)
    (p : Proof σ Γ Δ (WFF.retx hS x hx y Ψ))
    (q : Proof σ Γ Δ (WFF.holeRead (Term.pair y (Term.pair (Term.boxtm sb) (Term.diatm x hx u)))
      θ)) :
    Proof σ Γ Δ (WFF.retx hS x hx y (WFF.and Ψ (WFF.unitBodyW hS sb u θ))) :=
  Proof.ret_unitWC hS hx [] (Or.inl rfl) y Ψ sb u [] (Or.inl rfl) θ p q

/-- ⭐**The unit along a returned possible part** without companions (`ret_unitDC` at `[]`). -/
def ret_unitD {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
    (O : OutLeg Γ) {C X A : VarType} {c : Ann (.VTypeProd C X)}
    (y : Term σ Γ (.VTypeProd C X) c)
    (Ψ : WFF σ (O.view.insert (.bnd 0) (RShape.wit (.box C) X).ty) 1) {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀)
    (θ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd (.VTypeProd C X) (.VTypeBox A))) 1)
    (p : Proof σ Γ Δ (O.retS hS (.wit (.box C) X) y Ψ))
    (q : Proof σ Γ Δ (WFF.holeRead (Term.pair y (Term.boxtm sb)) θ)) :
    Proof σ Γ Δ (O.retS hS (.wit (.box C) X) y (WFF.and Ψ (O.lift (WFF.unitBodyD hS sb θ)))) :=
  Proof.ret_unitDC hS O [] (Or.inl rfl) y Ψ sb [] (Or.inl rfl) θ p q

/-- ⭐**The doubly witnessed unit** without companions (`ret_unitWDC` at `[]`). -/
def ret_unitWD {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
    {x : VarSymb} (hx : ∃ X', Γ.ref x = some (.VTypeDia X')) {C Xe A X : VarType}
    {c : Ann (.VTypeProd C Xe)} (y : Term σ Γ (.VTypeProd C Xe) c)
    (Ψ : WFF σ ((Γ.diaIn x).insert (.bnd 0) (RShape.wit (.box C) Xe).ty) 1) {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀) {b₀ : Ann X} (u : Term σ (Γ.diaIn x) X b₀)
    (θ : WFF σ (Ctx.empty.insert (.bnd 0)
      (.VTypeProd (.VTypeProd C Xe) (RShape.wit (.box A) X).ty)) 1)
    (p : Proof σ Γ Δ (WFF.retxS hS x hx (.wit (.box C) Xe) y Ψ))
    (q : Proof σ Γ Δ (WFF.holeRead (Term.pair y (Term.pair (Term.boxtm sb) (Term.diatm x hx u)))
      θ)) :
    Proof σ Γ Δ (WFF.retxS hS x hx (.wit (.box C) Xe) y (WFF.and Ψ (WFF.unitBodyWD hS sb u θ))) :=
  Proof.ret_unitWDC hS hx [] (Or.inl rfl) y Ψ sb u [] (Or.inl rfl) θ p q

/-- ⭐**The own arrow** at an object without companions (`ret_hereC` at `[]`). -/
def ret_here {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
    (hT : ModalSys.T = true) {A : VarType} {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀) (Φ : WFF σ (Γ.boxIn.insert (.bnd 0) (.VTypeBox A)) 1)
    (p : Proof σ Γ Δ (WFF.hereRead hT (Term.boxtm sb) Φ)) :
    Proof σ Γ Δ (WFF.ret hS (Term.collapse (Ctx.collapses_boxIn_self hT Γ) sb) Φ) :=
  Proof.ret_hereC hS hT sb [] (Or.inl rfl) Φ p

/-- **Leibniz for the value** at a necessary object (`ret_eqS`'s box instance). -/
def ret_eq {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
    (O : OutLeg Γ) {A : VarType} {a : Ann A} (t t' : Term σ Γ A a)
    (Φ : WFF σ (O.view.insert (.bnd 0) (.VTypeBox A)) 1)
    (p : Proof σ Γ Δ (O.ret hS t Φ)) (q : Proof σ Γ Δ (eqRec A t t')) :
    Proof σ Γ Δ (O.ret hS t' Φ) :=
  Proof.ret_eqS hS O (S := .box A) t t' Φ p q

/-- A returning possibility at a necessary object is a possibility (`ret_diaS`'s box instance). -/
def ret_dia {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)}
    (hS : ModalSys.BStrong = true) (O : OutLeg Γ) {A : VarType} {a : Ann A} (t : Term σ Γ A a)
    (Φ : WFF σ (O.view.insert (.bnd 0) (.VTypeBox A)) 1) (p : Proof σ Γ Δ (O.ret hS t Φ)) :
    Proof σ Γ Δ (O.dia (WFF.ex (.VTypeBox A) Φ)) :=
  Proof.ret_diaS hS O (S := .box A) t Φ p

/-- Weaken by a whole list at the front. -/
def weakenAll : (pre : List (WFF σ Γ 0)) → {Δ : List (WFF σ Γ 0)} → {φ : WFF σ Γ 0} →
    Proof σ Γ Δ φ → Proof σ Γ (pre ++ Δ) φ
  | [], _, _, p => p
  | ψ :: pre, _, _, p => Proof.weak ψ (weakenAll pre p)

/-- Bring the hypothesis after `pre` to the front, by exchanges. -/
def rise {φ : WFF σ Γ 0} : (outer pre : List (WFF σ Γ 0)) → (x : WFF σ Γ 0) →
    (rest : List (WFF σ Γ 0)) →
    Proof σ Γ (outer ++ (pre ++ x :: rest)) φ → Proof σ Γ (outer ++ x :: (pre ++ rest)) φ
  | _, [], _, _, p => p
  | outer, y :: pre, x, rest, p => by
      have p₁ : Proof σ Γ ((outer ++ [y]) ++ (pre ++ x :: rest)) φ := by
        rw [List.append_assoc]
        exact p
      have p₂ := rise (outer ++ [y]) pre x rest p₁
      rw [List.append_assoc] at p₂
      exact Proof.exch outer (pre ++ rest) p₂

/-- ⭐A hypothesis proves itself. -/
def lookup : {Δ : List (WFF σ Γ 0)} → {x : WFF σ Γ 0} → x ∈ Δ → Proof σ Γ Δ x
  | [], _, h => absurd h List.not_mem_nil
  | y :: Δ, x, h =>
      if hxy : x = y then by
        subst hxy
        have p : Proof σ Γ (Δ ++ [x]) x := weakenAll Δ (Proof.ax x)
        have p' := rise [] Δ x [] p
        simpa using p'
      else Proof.weak y (lookup ((List.mem_cons.mp h).resolve_left hxy))

/-- ⭐Move a proof to any hypothesis list containing its hypotheses. -/
def ofSubset : {Δ Δ' : List (WFF σ Γ 0)} → {φ : WFF σ Γ 0} → (∀ ψ ∈ Δ, ψ ∈ Δ') →
    Proof σ Γ Δ φ → Proof σ Γ Δ' φ
  | [], Δ', _, _, p => by
      have p' := weakenAll Δ' p
      rw [List.append_nil] at p'
      exact p'
  | x :: Δ, _, _, h, p =>
      Proof.imp_elim (ofSubset (fun ψ hψ => h ψ (List.mem_cons_of_mem x hψ)) (Proof.imp_intro p))
        (lookup (h x List.mem_cons_self))

/-- ⭐Weak D in its familiar form, `□φ ⊢ ◇φ`, with `◇φ` the dual `¬□¬φ`: from `□¬φ` and `□φ`,
    `K_box` gives `□⊥`, which the rule `D_box` refutes. -/
def D_dia (hD : ModalSys.D = true) (φ : WFF σ Γ.boxIn 0) :
    Proof σ Γ [.box φ] (WFF.box (Γ := Γ) φ.neg).neg :=
  .imp_intro (.D_box hD (Proof.K_box (Δ := [φ.neg, φ])
    (.imp_elim (lookup List.mem_cons_self) (lookup (List.mem_cons_of_mem _ List.mem_cons_self)))))

/-- Conversely `□⊥ ⊢ ⊥` is the instance `φ := ⊥` of `□φ ⊢ ◇φ`, since `□¬⊥` is a theorem: the two
    forms of weak D are interderivable in K. -/
def D_box_of_dia {Δ : List (WFF σ Γ 0)}
    (hdia : Proof σ Γ [.box .bot] (WFF.box (Γ := Γ) (WFF.bot : WFF σ Γ.boxIn 0).neg).neg)
    (p : Proof σ Γ Δ (.box .bot)) : Proof σ Γ Δ .bot :=
  .imp_elim
    (.imp_elim (ofSubset (fun _ h => by simp at h) (.imp_intro hdia)) p)
    (ofSubset (fun _ h => by simp at h)
      (Proof.K_box (Δ := []) (.imp_intro (lookup List.mem_cons_self))))

/-- ⭐The content changes nothing outside: `◇⁰_y φ↑ ⊢ φ` for `φ` over `Γ`.  By excluded middle on
    `φ`: against `¬φ`, `K_opt` carries `¬φ` into the view, where it meets `φ↑`, and `opt_bot`. -/
def opt_out (hO : ModalSys.Opt = true) (κ : WitKind) (y : VarSymb)
    (hy : ∃ X, Γ.witK κ y = some X) {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0}
    (p : Proof σ Γ Δ (.optx hO κ y hy (WFF.mono (Ctx.le_optInK Γ κ y) φ))) : Proof σ Γ Δ φ :=
  have k : Proof σ Γ [.optx hO κ y hy (WFF.mono (Ctx.le_optInK Γ κ y) φ), φ.neg]
      (.optx hO κ y hy .bot) :=
    Proof.K_opt hO κ y hy (Δ₁ := [φ.neg]) (Δ₂ := [])
      (.imp_elim (lookup (List.mem_cons_of_mem _ List.mem_cons_self)) (lookup List.mem_cons_self))
  .or_elim (.lem φ) (lookup List.mem_cons_self)
    (.bot_elim _ (.opt_bot hO κ y hy (.imp_elim
      (.imp_intro (ofSubset (fun _ h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · rw [List.mem_singleton.mp h]
          exact List.mem_cons_of_mem _ List.mem_cons_self) k))
      (Proof.weak _ p))))

/-- ⭐One content per arrow: `◇⁰_y φ, ◇⁰_y ψ ⊢ ◇⁰_y (φ ∧ ψ)`.  `K_opt` opens `◇⁰_y φ` and carries
    `◇⁰_y ψ` in, where `y` is opened, so `opt_out` takes it apart. -/
def opt_fun (hO : ModalSys.Opt = true) (k : WitKind) (y : VarSymb)
    (hy : ∃ X, Γ.witK k y = some X) (φ ψ : WFF σ (Γ.optInK k y) 0) :
    Proof σ Γ [.optx hO k y hy φ, .optx hO k y hy ψ] (.optx hO k y hy (φ.and ψ)) :=
  Proof.K_opt hO k y hy (Δ₁ := [.optx hO k y hy ψ]) (Δ₂ := [])
    (.and_intro (lookup List.mem_cons_self)
      (opt_out (Γ := Γ.optInK k y) hO k y (hy.imp fun _ h => (Ctx.le_optInK Γ k y).witK h) (φ := ψ)
        (lookup (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- ⭐Weak B in its familiar form, `ψ ⊢ □◇ψ` for a closed `ψ`, with `◇` the dual `¬□¬`.  Its
    negation `¬□◇ψ` is, as a formula, `◇□¬ψ`, which the rule `B_dia` turns into `¬ψ`. -/
def B_box (hB : ModalSys.B = true) (ψ : WFF σ Ctx.empty 0) :
    Proof σ Γ [ψ.closed Γ] (.box (WFF.box (Γ := Γ.boxIn) (ψ.closed _).neg).neg) :=
  .or_elim (.lem _) (lookup List.mem_cons_self)
    (.bot_elim _ (.imp_elim (.B_dia hB ψ.neg (lookup List.mem_cons_self))
      (lookup (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- Conversely the rule is the familiar form at `¬ψ`, read contrapositively: `¬ψ ⊢ □◇¬ψ`, and
    `□◇¬ψ` gives `□¬□ψ` by K (`□ψ ⊢ □¬¬ψ` inside the `□`), which refutes `◇□ψ` unless `ψ`.  So
    the two forms of weak B are interderivable in K. -/
def B_dia_of_box {Δ : List (WFF σ Γ 0)} (ψ : WFF σ Ctx.empty 0)
    (hbox : Proof σ Γ [ψ.neg.closed Γ]
      (.box (WFF.box (Γ := Γ.boxIn) (ψ.neg.closed _).neg).neg))
    (p : Proof σ Γ Δ (WFF.diaBox (ψ.closed _))) : Proof σ Γ Δ (ψ.closed Γ) :=
  -- Inside the outer `□`: `¬□¬¬ψ ⊢ ¬□ψ`, since `□ψ ⊢ □¬¬ψ`.
  have hdn : Proof σ Γ.boxIn [.box (ψ.closed _)] (.box (ψ.closed _).neg.neg) :=
    Proof.K_box (Δ := [ψ.closed _]) (.imp_intro (.imp_elim (lookup List.mem_cons_self)
      (lookup (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hin : Proof σ Γ.boxIn [(WFF.box (ψ.closed _).neg.neg).neg] (WFF.box (ψ.closed _)).neg :=
    .imp_intro (.imp_elim (lookup (List.mem_cons_of_mem _ List.mem_cons_self))
      (weakenAll [] (ofSubset (fun _ h => by
        rw [List.mem_singleton.mp h]
        exact List.mem_cons_self) hdn)))
  have hk := Proof.K_box (Δ := [(WFF.box (ψ.closed _).neg.neg).neg]) hin
  .or_elim (.lem _) (lookup List.mem_cons_self)
    (.bot_elim _ (.imp_elim (weakenAll [_] p)
      (.imp_elim (ofSubset (fun _ h => by simp at h) (.imp_intro hk))
        (.imp_elim (ofSubset (fun _ h => by simp at h) (.imp_intro hbox))
          (lookup List.mem_cons_self)))))

end Proof

/-- Close `Proof σ Γ Δ φ` when `φ` is among the hypotheses. -/
macro "by_hyp" : tactic => `(tactic| exact Proof.lookup (by first | decide | simp))

/-- Close `Proof σ Γ Δ' φ` from `p : Proof σ Γ Δ φ` when every hypothesis of `Δ` is in `Δ'`. -/
macro "hyps_from " p:term : tactic =>
  `(tactic| exact Proof.ofSubset (by first | decide | simp) $p)

/-- Discharge `Γ.RootFresh (.free u)` for presented contexts (`u` beyond the bound), contexts built
    from `Ctx.empty` by adding variables and taking views, or from a freshness hypothesis. -/
macro "fresh" : tactic =>
  `(tactic| repeat (first
    | exact Ctx.RootFresh.empty _
    | assumption
    | exact Ctx.Presented.fresh_bound _ (by decide)
    | refine Ctx.RootFresh.insert_ne ?_ (by decide) _
    | refine Ctx.RootFresh.boxIn ?_
    | refine Ctx.RootFresh.diaIn ?_ _))

/-! ## Examples -/

namespace ProofCheck

variable {σ : Signature} {Γ : Ctx}

example (φ ψ : WFF σ Γ 0) : Proof σ Γ [ψ, φ] φ := by by_hyp

example (φ ψ χ : WFF σ Γ 0) (p : Proof σ Γ [φ, ψ] χ) : Proof σ Γ [ψ, χ, φ, φ] χ := by
  hyps_from p

/-- `φ ∧ ψ ⊢ ψ ∧ φ`. -/
example (φ ψ : WFF σ Γ 0) : Proof σ Γ [φ.and ψ] (ψ.and φ) :=
  .and_intro (.and_elim_r (.ax _)) (.and_elim_l (.ax _))

/-- `⊢ □(φ → φ)`. -/
example (φ : WFF σ Γ.boxIn 0) : Proof σ Γ [] (.box (φ.imp φ)) :=
  .K_box (Δ := []) (.imp_intro (.ax φ))

/-- `□φ, □ψ ⊢ □(φ ∧ ψ)`. -/
example (φ ψ : WFF σ Γ.boxIn 0) : Proof σ Γ [.box φ, .box ψ] (.box (φ.and ψ)) :=
  .K_box (Δ := [φ, ψ]) (.and_intro (by by_hyp) (by by_hyp))

example : (Ctx.empty.insert (.free 3) .Var).boxIn.RootFresh (.free 7) := by fresh

end ProofCheck

end V12M
