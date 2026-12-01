import QML.QML_v12m_LeibnizHRel
import QML.QML_v12m_LeibnizUp

/-!
# QML v12m — ⭐Leibniz along `≡` (the box view of possible objects)

`Proof.substEqH`: two substitutions whose entries are provably `≡` (`Subst.EqRelH`) send a formula
to formulas that prove each other, both ways.  By induction on the formula, as the K-only
`Proof.substEq` (`QML_v12_LeibnizMain`), except where a possible object or a witness is sent to
two different witnesses.  There the two views are different contexts, and the case goes through
the `□` view with both witnesses opened (`Proof.optTwoFwd`, `Proof.optTwoBwd`):
* `◇⁰_y χ`: `◇⁰_{z₁} χ₁` and the witnesses' equality give `◇⁰_{z₁} ◇⁰_{z₂} (χ₁ ∧ c₁ ≡ c₂)`; the
  induction hypothesis in the doubly opened view, then `opt_out`;
* `◇_x χ`: the same in the `□` view, entered by the bridge (`dia_opt`, `opt_dia`).

`Proof.leibnizH`: from `t ≡ s` and `φ[t]`, `φ[s]`.
-/

namespace V12M

-- Leibniz along `≡` with 4 too: the `□` view's kept items get the shifted hypotheses
-- (`WFF.boxConjs`, docs §12.56, step 2a)
set_option linter.unusedSectionVars false

variable [ModalSys]

deriving instance DecidableEq for SubE
deriving instance DecidableEq for WitE

/-! ## Congruence at base type -/

mutual
  /-- Related substitutions give provably equal applications. -/
  def Proof.funcCongH {σ : Signature} {ι₁ ι₂ : VarSymb → VarSymb} {Γ Δ : Ctx} [Δ.NoSlots]
      {hO : ModalSys.Opt = true} (θ₁ θ₂ : Subst σ Δ) (hθ₁ : Subst.Ok Γ θ₁) (hθ₂ : Subst.Ok Γ θ₂)
      (hc₁ : Subst.Coh ι₁ Γ θ₁) (hc₂ : Subst.Coh ι₂ Γ θ₂) (E : List (WFF σ Δ 0))
      (hrel : Subst.EqRelH hO E Γ θ₁ θ₂) :
      {n : ℕ} → (g : Func σ Γ n) → (S : Spine σ Δ n) →
      Proof σ Δ E (WFF.eq (Term.func (S.fill (Func.subst ι₁ θ₁ hθ₁ hc₁ g)))
        (Term.func (S.fill (Func.subst ι₂ θ₂ hθ₂ hc₂ g))))
    | _, .F _, _ => Proof.eq_intro _
    | _, .eval g t, S =>
        have hab : Proof σ Δ E (.eq (Term.subst ι₁ θ₁ hθ₁ hc₁ t) (Term.subst ι₂ θ₂ hθ₂ hc₂ t)) :=
          Proof.conv (eqH_Var hO _ _) (Proof.termCongH θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel t rfl)
        have p₁ := Proof.funcCongH θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel g
          (.cons (Term.subst ι₁ θ₁ hθ₁ hc₁ t) S)
        have p₂ : Proof σ Δ E (WFF.eq
            (Term.func ((Spine.cons (Term.subst ι₁ θ₁ hθ₁ hc₁ t) S).fill
              (Func.subst ι₂ θ₂ hθ₂ hc₂ g)))
            (Term.func ((Spine.cons (Term.subst ι₂ θ₂ hθ₂ hc₂ t) S).fill
              (Func.subst ι₂ θ₂ hθ₂ hc₂ g)))) :=
          Proof.conv (instantiate_funcHole _ S _ _)
            (Proof.eq_elim _ _ hab (Proof.conv (instantiate_funcHole _ S _ _).symm
              (Proof.eq_intro _)))
        Proof.eq_trans_base p₁ p₂
    termination_by structural _ g => g

  /-- Related substitutions give provably equal base terms. -/
  def Proof.termCongH {σ : Signature} {ι₁ ι₂ : VarSymb → VarSymb} {Γ Δ : Ctx} [Δ.NoSlots]
      {hO : ModalSys.Opt = true} (θ₁ θ₂ : Subst σ Δ) (hθ₁ : Subst.Ok Γ θ₁) (hθ₂ : Subst.Ok Γ θ₂)
      (hc₁ : Subst.Coh ι₁ Γ θ₁) (hc₂ : Subst.Coh ι₂ Γ θ₂) (E : List (WFF σ Δ 0))
      (hrel : Subst.EqRelH hO E Γ θ₁ θ₂) :
      {T : VarType} → {a : Ann T} → (u : Term σ Γ T a) → T = .Var →
      Proof σ Δ E (eqH hO T (Term.subst ι₁ θ₁ hθ₁ hc₁ u) (Term.subst ι₂ θ₂ hθ₂ hc₂ u))
    | _, _, .var v hv, _ =>
        Proof.conv (eqH_Var hO _ _).symm (Proof.eqH_var (hrel.ty v _ hv) _ _)
    | _, _, .func f, _ =>
        Proof.conv (eqH_Var hO _ _).symm (Proof.funcCongH θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel f .nil)
    | _, _, .unit, h => nomatch h
    | _, _, .pair _ _, h => nomatch h
    | _, _, .boxtm _, h => nomatch h
    | _, _, .diatm _ _ _, h => nomatch h
    termination_by structural _ _ u => u
end

/-- Two substitutions with provably equal base terms give equivalent atoms. -/
def Proof.relCongG {σ : Signature} {ι₁ ι₂ : VarSymb → VarSymb} {Γ Δ : Ctx} [Δ.NoSlots]
    (θ₁ θ₂ : Subst σ Δ) (hθ₁ : Subst.Ok Γ θ₁) (hθ₂ : Subst.Ok Γ θ₂) (hc₁ : Subst.Coh ι₁ Γ θ₁)
    (hc₂ : Subst.Coh ι₂ Γ θ₂) (E : List (WFF σ Δ 0))
    (heq : ∀ u : Term σ Γ .Var .var,
      Proof σ Δ E (.eq (Term.subst ι₁ θ₁ hθ₁ hc₁ u) (Term.subst ι₂ θ₂ hθ₂ hc₂ u))) :
    {n : ℕ} → (ρ : Rel σ Γ n) → (S : Spine σ Δ n) →
    Proof σ Δ (WFF.atom (S.fillR (Rel.subst ι₁ θ₁ hθ₁ hc₁ ρ)) :: E)
      (WFF.atom (S.fillR (Rel.subst ι₂ θ₂ hθ₂ hc₂ ρ)))
  | _, .R _, _ => Proof.lookup List.mem_cons_self
  | _, .eval ρ t, S =>
      have p₁ := Proof.relCongG θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E heq ρ
        (.cons (Term.subst ι₁ θ₁ hθ₁ hc₁ t) S)
      have p₂ : Proof σ Δ
          (WFF.atom ((Spine.cons (Term.subst ι₁ θ₁ hθ₁ hc₁ t) S).fillR (Rel.subst ι₂ θ₂ hθ₂ hc₂ ρ))
            :: E)
          (WFF.atom ((Spine.cons (Term.subst ι₂ θ₂ hθ₂ hc₂ t) S).fillR
            (Rel.subst ι₂ θ₂ hθ₂ hc₂ ρ))) :=
        Proof.conv (instantiate_relHole S (Rel.subst ι₂ θ₂ hθ₂ hc₂ ρ) _)
          (Proof.eq_elim _ _ (Proof.weak _ (heq t))
            (Proof.conv (instantiate_relHole S (Rel.subst ι₂ θ₂ hθ₂ hc₂ ρ) _).symm
              (Proof.lookup List.mem_cons_self)))
      Proof.cut (Proof.ofSubset (List.sub_cons_cons _ _ _) p₂) p₁

/-! ## Two witnesses opened together -/

section OptTwo

variable {σ : Signature} (hO : ModalSys.Opt = true) {G : Ctx} [G.NoSlots] {z₁ z₂ : VarSymb}
  {κ : WitKind} (hz₁ : ∃ Z, G.witK κ z₁ = some Z) (hz₂ : ∃ Z, G.witK κ z₂ = some Z) {X : VarType}
  {a b : Ann X}
  (c₁ : Term σ (G.optInK κ z₁) X a) (c₂ : Term σ (G.optInK κ z₂) X b) (H : List (WFF σ G 0))

/-- The hypotheses in the view with both witnesses opened: the contents' `≡`, and those of the
    outer world (`◇⁰` crosses no world). -/
abbrev optTwoHyps : List (WFF σ ((G.optInK κ z₁).optInK κ z₂) 0) :=
  eqHSat hO X (Term.mono (Ctx.le_optInK _ κ z₂) c₁)
  (Term.mono ((Ctx.le_optInK G κ z₁).optInK κ z₂) c₂) ++
    H.map (WFF.mono ((Ctx.le_optInK G κ z₁).trans (Ctx.le_optInK _ κ z₂)))

/-- The view's hypotheses from the contents' `≡`, the outer hypotheses and a formula `φ`, in any
    order among others. -/
def optTwoProofs {M : List (WFF σ ((G.optInK κ z₁).optInK κ z₂) 0)}
    (heq : Proof σ _ M (eqH hO X (Term.mono (Ctx.le_optInK _ κ z₂) c₁)
      (Term.mono ((Ctx.le_optInK G κ z₁).optInK κ z₂) c₂)))
    (hH : ∀ h ∈ H, WFF.mono (Ctx.le_optInK _ κ z₂) (WFF.mono (Ctx.le_optInK G κ z₁) h) ∈ M) :
    Proofs σ _ M (optTwoHyps hO c₁ c₂ H) :=
  Proofs.append (Proofs.cutOne (Proof.eqHSatProofs hO X _ _) heq)
    (Proofs.ofMap _ H fun h hh => Proof.conv (WFF.mono_mono _ _ h) (Proof.lookup (hH h hh)))

/-- ⭐**From one witness to the other**: `◇⁰_{z₁} χ₁` and the witnesses' equality give
    `◇⁰_{z₂} χ₂`, if `χ₁` gives `χ₂` with both opened. -/
def Proof.optTwoFwd (hW : Proof σ G H (witEqK hO κ X hz₁ hz₂ c₁ c₂)) {χ₁ : WFF σ (G.optInK κ z₁) 0}
    {χ₂ : WFF σ (G.optInK κ z₂) 0}
    (inner : Proof σ ((G.optInK κ z₁).optInK κ z₂)
      (WFF.mono (Ctx.le_optInK _ κ z₂) χ₁ :: optTwoHyps hO c₁ c₂ H)
      (WFF.mono ((Ctx.le_optInK G κ z₁).optInK κ z₂) χ₂)) :
    Proof σ G (.optx hO κ z₁ hz₁ χ₁ :: H) (.optx hO κ z₂ hz₂ χ₂) :=
  have hz₂' : ∃ Z, (G.optInK κ z₁).witK κ z₂ = some Z :=
    hz₂.imp fun _ h => (Ctx.le_optInK G κ z₁).witK h
  -- In the doubly opened view: the contents' `≡`, `χ₁` and the outer hypotheses.
  have stepA := Proof.K_opt (Γ := G.optInK κ z₁) hO κ z₂ hz₂' (Δ₂ := [])
    (Δ₁ := χ₁ :: H.map (WFF.mono (Ctx.le_optInK G κ z₁)))
    (Proof.dischargeAll inner (.cons
      (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
      (optTwoProofs hO c₁ c₂ H (Proof.lookup List.mem_cons_self) fun h hh =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem (List.mem_map_of_mem hh))))))
  -- In the view of `z₁`: from the conjunction.
  have stepB : Proof σ (G.optInK κ z₁)
      ((χ₁.and (.optx hO κ z₂ hz₂' (eqH hO X (Term.mono (Ctx.le_optInK _ κ z₂) c₁)
        (Term.mono ((Ctx.le_optInK G κ z₁).optInK κ z₂) c₂)))) ::
        ([] ++ H.map (WFF.mono (Ctx.le_optInK G κ z₁))))
      (WFF.mono (Ctx.le_optInK G κ z₁) (.optx hO κ z₂ hz₂ χ₂)) :=
    .imp_elim (.imp_elim (Proof.ofSubset (fun _ h => List.mem_cons_of_mem _ h)
        (.imp_intro (.imp_intro stepA)))
      (.and_elim_l (Proof.lookup List.mem_cons_self)))
      (.and_elim_r (Proof.lookup List.mem_cons_self))
  have stepC := Proof.opt_out hO κ z₁ hz₁
    (Proof.K_opt hO κ z₁ hz₁ (Δ₂ := []) (Δ₁ := H) stepB)
  -- At `G`: the conjunction, from `χ₁` and the witnesses' equality.
  have hpres : Proof σ G (.optx hO κ z₁ hz₁ χ₁ :: H) (.optx hO κ z₁ hz₁ .top) :=
    Proof.ofSubset (fun _ h => by
        rw [List.mem_singleton.mp h]
        exact List.mem_cons_self)
      (Proof.K_opt hO κ z₁ hz₁ (Δ₂ := []) (Δ₁ := []) (φ := .top) (ψ := χ₁) .top_intro)
  have hQ := Proof.imp_elim (Proof.weak _ hW) (.or_intro_l _ hpres)
  have hconj := Proof.dischargeAll (Proof.opt_fun hO κ z₁ hz₁ χ₁ _)
    (.cons (Proof.lookup List.mem_cons_self) (.cons hQ .nil))
  Proof.cut (Proof.ofSubset (List.sub_cons_cons _ _ _) stepC) hconj

/-- ⭐**Back from the other witness**: `◇⁰_{z₂} χ₂` and the witnesses' equality give
    `◇⁰_{z₁} χ₁`, if `χ₂` gives `χ₁` with both opened. -/
def Proof.optTwoBwd (hW : Proof σ G H (witEqK hO κ X hz₁ hz₂ c₁ c₂)) {χ₁ : WFF σ (G.optInK κ z₁) 0}
    {χ₂ : WFF σ (G.optInK κ z₂) 0}
    (inner : Proof σ ((G.optInK κ z₁).optInK κ z₂)
      (WFF.mono ((Ctx.le_optInK G κ z₁).optInK κ z₂) χ₂ :: optTwoHyps hO c₁ c₂ H)
      (WFF.mono (Ctx.le_optInK _ κ z₂) χ₁)) :
    Proof σ G (.optx hO κ z₂ hz₂ χ₂ :: H) (.optx hO κ z₁ hz₁ χ₁) :=
  have hz₂' : ∃ Z, (G.optInK κ z₁).witK κ z₂ = some Z :=
    hz₂.imp fun _ h => (Ctx.le_optInK G κ z₁).witK h
  let eqF : WFF σ ((G.optInK κ z₁).optInK κ z₂) 0 := eqH hO X (Term.mono (Ctx.le_optInK _ κ z₂) c₁)
    (Term.mono ((Ctx.le_optInK G κ z₁).optInK κ z₂) c₂)
  -- In the doubly opened view, from the conjunction of the contents' `≡` and `χ₂`.
  have stepA := Proof.K_opt (Γ := G.optInK κ z₁) hO κ z₂ hz₂' (Δ₂ := [])
    (Δ₁ := H.map (WFF.mono (Ctx.le_optInK G κ z₁)))
    (ψ := (eqH hO X (Term.mono (Ctx.le_optInK _ κ z₂) c₁)
      (Term.mono ((Ctx.le_optInK G κ z₁).optInK κ z₂) c₂)).and
        (WFF.mono ((Ctx.le_optInK G κ z₁).optInK κ z₂) χ₂))
    (Proof.dischargeAll inner (.cons (.and_elim_r (Proof.lookup List.mem_cons_self))
      (optTwoProofs hO c₁ c₂ H (.and_elim_l (Proof.lookup List.mem_cons_self)) fun h hh =>
        List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem hh)))))
  -- In the view of `z₁`: `χ₁`.
  have stepB : Proof σ (G.optInK κ z₁)
      (.optx hO κ z₂ hz₂' eqF ::
        ([] ++ (WFF.optx hO κ z₂ hz₂ χ₂ :: H).map
        (WFF.mono (Ctx.le_optInK G κ z₁)))) χ₁ :=
    Proof.opt_out (Γ := G.optInK κ z₁) hO κ z₂ hz₂'
    (Proof.cut (Proof.ofSubset (fun _ h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        stepA)
      (Proof.dischargeAll (Proof.opt_fun (Γ := G.optInK κ z₁) hO κ z₂ hz₂' eqF
          (WFF.mono ((Ctx.le_optInK G κ z₁).optInK κ z₂) χ₂))
        (.cons (Proof.lookup List.mem_cons_self)
          (.cons (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self)) .nil))))
  have stepC :=
    Proof.K_opt hO κ z₁ hz₁ (Δ₂ := []) (Δ₁ := WFF.optx hO κ z₂ hz₂ χ₂ :: H) stepB
  -- At `G`: both present, from `χ₂` and the witnesses' equality.
  have hpres : Proof σ G (.optx hO κ z₂ hz₂ χ₂ :: H) (.optx hO κ z₂ hz₂ .top) :=
    Proof.ofSubset (fun _ h => by
        rw [List.mem_singleton.mp h]
        exact List.mem_cons_self)
      (Proof.K_opt hO κ z₂ hz₂ (Δ₂ := []) (Δ₁ := []) (φ := .top) (ψ := χ₂) .top_intro)
  have hQ := Proof.imp_elim (Proof.weak _ hW) (.or_intro_r _ hpres)
  Proof.cut stepC hQ

end OptTwo

/-! ## The induction -/

/-- What the induction proves of a formula: both directions, for every pair of related
    substitutions into a presented context. -/
abbrev SubstEqHAt {σ : Signature} (hO : ModalSys.Opt = true) {Γ : Ctx} {d : ℕ}
    (ι₁ ι₂ : VarSymb → VarSymb) (hΓ : Γ.SlotsFrom d) (φ : WFF σ Γ d) : Type :=
  ∀ (Δ : Ctx) [Δ.Presented] (θ₁ θ₂ : Subst σ Δ) (hθ₁ : Subst.Ok Γ θ₁) (hθ₂ : Subst.Ok Γ θ₂)
    (hc₁ : Subst.Coh ι₁ Γ θ₁) (hc₂ : Subst.Coh ι₂ Γ θ₂) (E : List (WFF σ Δ 0)),
    Subst.EqRelHS hO E Γ θ₁ θ₂ →
    Proof σ Δ (WFF.subst ι₁ θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots φ :: E)
        (WFF.subst ι₂ θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots φ) ×
      Proof σ Δ (WFF.subst ι₂ θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots φ :: E)
        (WFF.subst ι₁ θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots φ)

/-- Substituting into `◇_x` where the image of `x` is known to be `z`. -/
theorem WFF.subst_dia_eq {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom d') (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (φ : WFF σ (Γ.diaIn x) d) {z : VarSymb} (hz : ι x = z)
    (hz' : ∃ X, Δ.ref z = some (.VTypeDia X)) (hθz : Subst.Ok (Γ.diaIn x) (θ.dia x z))
    (hcz : Subst.Coh ι (Γ.diaIn x) (θ.dia x z)) :
    WFF.subst ι θ hθ hc hΓ hΔ (.dia x hx φ) =
      .dia z hz' (WFF.subst ι (θ.dia x z) hθz hcz (hΓ.diaIn x) (hΔ.diaIn z) φ) := by
  subst hz
  rfl

/-- ⭐**The `◇⁰_y` case**: one witness entry under both substitutions, by `K_opt`; two, through
    the view with both opened (`Proof.optTwoFwd`, `Proof.optTwoBwd`). -/
def Proof.optCaseH {σ : Signature} (hO : ModalSys.Opt = true) {Γ : Ctx} {d : ℕ}
    {ι₁ ι₂ : VarSymb → VarSymb} (hΓ : Γ.SlotsFrom d) (hO' : ModalSys.Opt = true) (y : VarSymb)
    (hy : ∃ X, Γ.wit y = some X) (ψ : WFF σ (Γ.optIn y) d)
    (ih : SubstEqHAt hO ι₁ ι₂ (hΓ.optIn y) ψ) :
    SubstEqHAt hO ι₁ ι₂ hΓ (.optx hO' .arrow y hy ψ) := by
  intro Δ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
  have hw₁ : (θ₁.wit y).isWit = true → (θ₁.wit y).idxAlong [] = ι₁ y := fun hwt =>
    hy.elim fun X hX => hc₁.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)
  have hw₂ : (θ₂.wit y).isWit = true → (θ₂.wit y).idxAlong [] = ι₂ y := fun hwt =>
    hy.elim fun X hX => hc₂.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)
  have hok₁ : ∀ {z : VarSymb}, (θ₁.wit y).isWit = true → (θ₁.wit y).idxAlong [] = z →
      Subst.Ok (Γ.optIn y) (θ₁.optIn y z) :=
    fun hwt hz => hy.elim fun _ hX => Subst.ok_optIn hθ₁ hO hX hz hwt
  have hok₂ : ∀ {z : VarSymb}, (θ₂.wit y).isWit = true → (θ₂.wit y).idxAlong [] = z →
      Subst.Ok (Γ.optIn y) (θ₂.optIn y z) :=
    fun hwt hz => hy.elim fun _ hX => Subst.ok_optIn hθ₂ hO hX hz hwt
  have hcoh₁ : ∀ {z : VarSymb}, (θ₁.wit y).isWit = true → ι₁ y = z →
      Subst.Coh ι₁ (Γ.optIn y) (θ₁.optIn y z) :=
    fun hwt hz => hy.elim fun _ hX => by
      have := Subst.coh_optIn hθ₁ hc₁ hO hX hwt
      rwa [hz] at this
  have hcoh₂ : ∀ {z : VarSymb}, (θ₂.wit y).isWit = true → ι₂ y = z →
      Subst.Coh ι₂ (Γ.optIn y) (θ₂.optIn y z) :=
    fun hwt hz => hy.elim fun _ hX => by
      have := Subst.coh_optIn hθ₂ hc₂ hO hX hwt
      rwa [hz] at this
  have hwit₁ : ∀ {z : VarSymb}, (θ₁.wit y).isWit = true → (θ₁.wit y).idxAlong [] = z →
      ∃ X, Δ.wit z = some X :=
    fun hwt hz => hy.elim fun X hX => WitE.wit_of (hθ₁.wit hO y X hX) hwt hz
  have hwit₂ : ∀ {z : VarSymb}, (θ₂.wit y).isWit = true → (θ₂.wit y).idxAlong [] = z →
      ∃ X, Δ.wit z = some X :=
    fun hwt hz => hy.elim fun X hX => WitE.wit_of (hθ₂.wit hO y X hX) hwt hz
  refine if hsame : θ₁.wit y = θ₂.wit y then ?_ else ?_
  · by_cases hwt : (θ₁.wit y).isWit = true
    · -- One witness entry: `K_opt` in its view.
      have hwt₂ : (θ₂.wit y).isWit = true := hsame ▸ hwt
      have hw₂' : (θ₂.wit y).idxAlong [] = ι₁ y := hsame ▸ hw₁ hwt
      have hz : ι₂ y = ι₁ y := (hw₂ hwt₂).symm.trans hw₂'
      have e₂ := WFF.subst_optx_eq θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots hO' y hy ψ hz
        (hwit₁ hwt (hw₁ hwt)) (hok₂ hwt₂ hw₂') (hcoh₂ hwt₂ hz) hwt₂
      have e₁ := WFF.subst_optx_wit ι₁ θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots hO' y hy ψ hwt
      have ih' := ih (Δ := Δ.optIn (ι₁ y)) (θ₁.optIn y (ι₁ y)) (θ₂.optIn y (ι₁ y))
        (hok₁ hwt (hw₁ hwt)) (hok₂ hwt₂ hw₂') (hcoh₁ hwt rfl) (hcoh₂ hwt₂ hz) _
        (Subst.EqRelHS.optIn hrel hsame)
      exact (Proof.castHyps (congrArg (· :: E) e₁.symm) (Proof.conv e₂.symm
          (Proof.K_opt hO' .arrow (ι₁ y) (hwit₁ hwt (hw₁ hwt)) (Δ₂ := []) (Δ₁ := E) ih'.1)),
        Proof.castHyps (congrArg (· :: E) e₂.symm) (Proof.conv e₁.symm
          (Proof.K_opt hO' .arrow (ι₁ y) (hwit₁ hwt (hw₁ hwt)) (Δ₂ := []) (Δ₁ := E) ih'.2)))
    · have hwt₀ : (θ₁.wit y).isWit = false := Bool.eq_false_iff.mpr hwt
      have hwt₂ : (θ₂.wit y).isWit = false := hsame ▸ hwt₀
      by_cases hv : (θ₁.wit y).isVal = true
      · have hv₂ : (θ₂.wit y).isVal = true := hsame ▸ hv
        rw [WFF.subst_optx_val ι₁ θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots hO' y hy ψ hwt₀ hv,
          WFF.subst_optx_val ι₂ θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots hO' y hy ψ hwt₂ hv₂]
        exact ih (Δ := Δ) (θ₁.optVal y) (θ₂.optVal y) _ _ _ _ E (Subst.EqRelHS.optVal hrel hsame)
      · have hv₀ : (θ₁.wit y).isVal = false := Bool.eq_false_iff.mpr hv
        have hv₂ : (θ₂.wit y).isVal = false := hsame ▸ hv₀
        rw [WFF.subst_optx_absent ι₁ θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots hO' y hy ψ hwt₀ hv₀,
          WFF.subst_optx_absent ι₂ θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots hO' y hy ψ hwt₂ hv₂]
        exact (Proof.lookup List.mem_cons_self, Proof.lookup List.mem_cons_self)
  · -- Two witness entries, related by their equality: both opened.
    cases h₁ : θ₁.wit y with
    | hide => exact False.elim (hy.elim fun X hX => by
        have := hθ₁.wit hO y X hX
        rw [h₁] at this
        exact this)
    | ren w => exact False.elim (hy.elim fun X hX => by
        have h := hrel.wit y X hX
        rw [h₁] at h hsame
        generalize θ₂.wit y = w₂ at h hsame
        cases h with
        | same => exact hsame rfl)
    | absent => exact False.elim (hy.elim fun X hX => by
        have h := hrel.wit y X hX
        rw [h₁] at h hsame
        generalize θ₂.wit y = w₂ at h hsame
        cases h with
        | same => exact hsame rfl)
    | val _ => exact False.elim (hy.elim fun X hX => by
        have h := hrel.wit y X hX
        rw [h₁] at h hsame
        generalize θ₂.wit y = w₂ at h hsame
        cases h with
        | same => exact hsame rfl)
    | @tm z₁ A₁ a₁ c₁ =>
      cases h₂ : θ₂.wit y with
      | hide => exact False.elim (hy.elim fun X hX => by
          have := hθ₂.wit hO y X hX
          rw [h₂] at this
          exact this)
      | ren w => exact False.elim (hy.elim fun X hX => by
          have h := hrel.wit y X hX
          rw [h₁, h₂] at h
          cases h)
      | absent =>
        -- A witness against absence (docs §12.57, the case split): `◇⁰_{z₁} χ₁` against `⊥`.
        have hyA : Γ.wit y = some A₁ := hy.elim fun X hX => by
          have o₁ := hθ₁.wit hO y X hX
          rw [h₁] at o₁
          rw [hX, o₁.2]
        have hz₁ : (θ₁.wit y).idxAlong [] = z₁ := by rw [h₁]; rfl
        have ht₁ : (θ₁.wit y).isWit = true := by rw [h₁]; rfl
        have hzw₁ := hwit₁ ht₁ hz₁
        have hN : witNone hO hzw₁ ∈ E := by
          have h := hrel.wit y A₁ hyA
          rw [h₁, h₂] at h
          cases h with
          | none _ _ hm => exact hm
        have hzi₁ : ι₁ y = z₁ := (hw₁ ht₁).symm.trans hz₁
        have e₁ := WFF.subst_optx_eq θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots hO' y hy ψ hzi₁ hzw₁
          (hok₁ ht₁ hz₁) (hcoh₁ ht₁ hzi₁) ht₁
        have e₂ := WFF.subst_optx_absent ι₂ θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots hO' y hy ψ
          (by rw [h₂]; rfl) (by rw [h₂]; rfl)
        have hpres : Proof σ Δ (.optx hO' .arrow z₁ hzw₁ (WFF.subst ι₁ (θ₁.optIn y z₁)
            (hok₁ ht₁ hz₁) (hcoh₁ ht₁ hzi₁) (hΓ.optIn y) (Ctx.NoSlots.slots.optIn z₁) ψ) :: E)
            (.optx hO' .arrow z₁ hzw₁ .top) :=
          Proof.ofSubset (fun _ h => by
              rw [List.mem_singleton.mp h]
              exact List.mem_cons_self)
            (Proof.K_opt hO' .arrow z₁ hzw₁ (Δ₂ := []) (Δ₁ := []) (φ := .top) .top_intro)
        exact (Proof.castHyps (congrArg (· :: E) e₁.symm) (Proof.conv e₂.symm
            (.imp_elim (Proof.lookup (List.mem_cons_of_mem _ hN)) hpres)),
          Proof.castHyps (congrArg (· :: E) e₂.symm)
            (.bot_elim _ (Proof.lookup List.mem_cons_self)))
      | @val A₂ a₂ t =>
        -- A witness against a present value (docs §12.57, the case split): `◇⁰_{z₁} χ₁` against
        -- the body read at the value, through `z₁`'s view with the content `≡` to the value.
        have hA : A₂ = A₁ := hy.elim fun X hX => by
          have o₁ := hθ₁.wit hO y X hX
          have o₂ := hθ₂.wit hO y X hX
          rw [h₁] at o₁
          rw [h₂] at o₂
          exact o₂.trans o₁.2.symm
        subst hA
        have hyA : Γ.wit y = some A₂ := hy.elim fun X hX => by
          have o₁ := hθ₁.wit hO y X hX
          rw [h₁] at o₁
          rw [hX, o₁.2]
        have hz₁ : (θ₁.wit y).idxAlong [] = z₁ := by rw [h₁]; rfl
        have ht₁ : (θ₁.wit y).isWit = true := by rw [h₁]; rfl
        have hzw₁ := hwit₁ ht₁ hz₁
        have hV : witIs hO A₂ hzw₁ c₁ t ∈ E := by
          have h := hrel.wit y A₂ hyA
          rw [h₁, h₂] at h
          cases h with
          | val _ _ _ hm => exact hm
        have hzi₁ : ι₁ y = z₁ := (hw₁ ht₁).symm.trans hz₁
        have hwt₂ : (θ₂.wit y).isWit = false := by rw [h₂]; rfl
        have hv₂ : (θ₂.wit y).isVal = true := by rw [h₂]; rfl
        have hok₂v : Subst.Ok (Γ.optIn y) (θ₂.optVal y) := Subst.ok_optVal hθ₂ hO hyA hv₂
        have hcoh₂v : Subst.Coh ι₂ (Γ.optIn y) (θ₂.optVal y) :=
          Subst.coh_optVal hθ₂ hc₂ hO hyA hv₂
        have e₁ := WFF.subst_optx_eq θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots hO' y hy ψ hzi₁ hzw₁
          (hok₁ ht₁ hz₁) (hcoh₁ ht₁ hzi₁) ht₁
        have e₂ := WFF.subst_optx_val ι₂ θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots hO' y hy ψ hwt₂ hv₂
        have ih' := ih (Δ := Δ.optIn z₁) (θ₁.optIn y z₁) ((θ₂.optVal y).mono (Ctx.le_optIn Δ z₁))
          (hok₁ ht₁ hz₁) (Subst.ok_mono hok₂v _) (hcoh₁ ht₁ hzi₁) (Subst.coh_mono hcoh₂v _) _
          (Subst.EqRelHS.optInVal hrel hyA h₁ h₂)
        have m₂ := (WFF.mono_subst (Ctx.le_optIn Δ z₁) (θ₂.optVal y) hok₂v hcoh₂v (hΓ.optIn y)
          Ctx.NoSlots.slots Ctx.NoSlots.slots ψ).symm
        let χ₁ := WFF.subst ι₁ (θ₁.optIn y z₁) (hok₁ ht₁ hz₁) (hcoh₁ ht₁ hzi₁) (hΓ.optIn y)
          (Ctx.NoSlots.slots.optIn z₁) ψ
        let χ₂ := WFF.subst ι₂ (θ₂.optVal y) hok₂v hcoh₂v (hΓ.optIn y) Ctx.NoSlots.slots ψ
        let eqF : WFF σ (Δ.optIn z₁) 0 := eqH hO A₂ c₁ (Term.mono (Ctx.le_optIn Δ z₁) t)
        -- Forward: in the view, from `χ₁ ∧ eqF`; then out of the view.
        have inner₁ : Proof σ (Δ.optIn z₁) ((χ₁.and eqF) :: ([] ++ E.map (WFF.mono
            (Ctx.le_optInK Δ .arrow z₁)))) (WFF.mono (Ctx.le_optIn Δ z₁) χ₂) :=
          Proof.dischargeAll (Proof.conv m₂ ih'.1)
            (.cons (.and_elim_l (Proof.lookup List.mem_cons_self))
              (Proofs.append (Proofs.cutOne (Proof.eqHSatProofs hO A₂ _ _)
                  (.and_elim_r (Proof.lookup List.mem_cons_self)))
                (Proofs.ofMap _ E fun h hh =>
                  Proof.lookup (List.mem_cons_of_mem _ (List.mem_map_of_mem hh)))))
        have out₁ := Proof.opt_out hO' .arrow z₁ hzw₁
          (Proof.K_opt hO' .arrow z₁ hzw₁ (Δ₂ := []) (Δ₁ := E) inner₁)
        have conj : Proof σ Δ (.optx hO' .arrow z₁ hzw₁ χ₁ :: E)
            (.optx hO' .arrow z₁ hzw₁ (χ₁.and eqF)) :=
          Proof.dischargeAll (Proof.opt_fun hO' .arrow z₁ hzw₁ χ₁ eqF)
            (.cons (Proof.lookup List.mem_cons_self)
              (.cons (Proof.lookup (List.mem_cons_of_mem _ hV)) .nil))
        have fwd : Proof σ Δ (.optx hO' .arrow z₁ hzw₁ χ₁ :: E) χ₂ :=
          Proof.cut (Proof.ofSubset (List.sub_cons_cons _ _ _) out₁) conj
        -- Backward: in the view, from `eqF` with `χ₂` carried in.
        have inner₂ : Proof σ (Δ.optIn z₁) (eqF :: ([] ++ (χ₂ :: E).map (WFF.mono
            (Ctx.le_optInK Δ .arrow z₁)))) χ₁ :=
          Proof.dischargeAll (Proof.castHyps (congrArg (· :: _) m₂) ih'.2)
            (.cons (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
              (Proofs.append (Proofs.cutOne (Proof.eqHSatProofs hO A₂ _ _)
                  (Proof.lookup List.mem_cons_self))
                (Proofs.ofMap _ E fun h hh => Proof.lookup (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_map_of_mem hh))))))
        have bwd : Proof σ Δ (χ₂ :: E) (.optx hO' .arrow z₁ hzw₁ χ₁) :=
          Proof.cut (Proof.K_opt hO' .arrow z₁ hzw₁ (Δ₂ := []) (Δ₁ := χ₂ :: E) inner₂)
            (Proof.lookup (List.mem_cons_of_mem _ hV))
        exact (Proof.castHyps (congrArg (· :: E) e₁.symm) (Proof.conv e₂.symm fwd),
          Proof.castHyps (congrArg (· :: E) e₂.symm) (Proof.conv e₁.symm bwd))
      | @tm z₂ A₂ a₂ c₂ =>
        have hA : A₂ = A₁ := hy.elim fun X hX => by
          have o₁ := hθ₁.wit hO y X hX
          have o₂ := hθ₂.wit hO y X hX
          rw [h₁] at o₁
          rw [h₂] at o₂
          exact o₂.2.trans o₁.2.symm
        subst hA
        have hyA : Γ.wit y = some A₂ := hy.elim fun X hX => by
          have o₁ := hθ₁.wit hO y X hX
          rw [h₁] at o₁
          rw [hX, o₁.2]
        have hz₁ : (θ₁.wit y).idxAlong [] = z₁ := by rw [h₁]; rfl
        have hz₂ : (θ₂.wit y).idxAlong [] = z₂ := by rw [h₂]; rfl
        have ht₁ : (θ₁.wit y).isWit = true := by rw [h₁]; rfl
        have ht₂ : (θ₂.wit y).isWit = true := by rw [h₂]; rfl
        have hzw₁ := hwit₁ ht₁ hz₁
        have hzw₂ := hwit₂ ht₂ hz₂
        have hW : witEq hO A₂ hzw₁ hzw₂ c₁ c₂ ∈ E := by
          have h := hrel.wit y A₂ hyA
          rw [h₁, h₂] at h
          cases h with
          | same => exact absurd (h₁.trans h₂.symm) hsame
          | mem _ _ _ _ hm => exact hm
        have hzi₁ : ι₁ y = z₁ := (hw₁ ht₁).symm.trans hz₁
        have hzi₂ : ι₂ y = z₂ := (hw₂ ht₂).symm.trans hz₂
        have e₁ := WFF.subst_optx_eq θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots hO' y hy ψ hzi₁ hzw₁
          (hok₁ ht₁ hz₁) (hcoh₁ ht₁ hzi₁) ht₁
        have e₂ := WFF.subst_optx_eq θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots hO' y hy ψ hzi₂ hzw₂
          (hok₂ ht₂ hz₂) (hcoh₂ ht₂ hzi₂) ht₂
        have ih' := ih (Δ := (Δ.optIn z₁).optIn z₂)
          ((θ₁.optIn y z₁).mono (Ctx.le_optIn _ z₂))
          ((θ₂.optIn y z₂).mono ((Ctx.le_optIn Δ z₁).optIn z₂))
          (Subst.ok_mono (hok₁ ht₁ hz₁) _) (Subst.ok_mono (hok₂ ht₂ hz₂) _)
          (Subst.coh_mono (hcoh₁ ht₁ hzi₁) _) (Subst.coh_mono (hcoh₂ ht₂ hzi₂) _) _
          (Subst.EqRelHS.optIn₂ hrel hyA h₁ h₂)
        have m₁ := (WFF.mono_subst (Ctx.le_optIn _ z₂) (θ₁.optIn y z₁) (hok₁ ht₁ hz₁)
          (hcoh₁ ht₁ hzi₁) (hΓ.optIn y) Ctx.NoSlots.slots Ctx.NoSlots.slots ψ).symm
        have m₂ := (WFF.mono_subst ((Ctx.le_optIn Δ z₁).optIn z₂) (θ₂.optIn y z₂) (hok₂ ht₂ hz₂)
          (hcoh₂ ht₂ hzi₂) (hΓ.optIn y) Ctx.NoSlots.slots Ctx.NoSlots.slots ψ).symm
        exact (Proof.castHyps (congrArg (· :: E) e₁.symm) (Proof.conv e₂.symm
            (Proof.optTwoFwd hO (κ := .arrow) hzw₁ hzw₂ c₁ c₂ E (Proof.lookup hW)
              (Proof.castHyps (congrArg (· :: _) m₁) (Proof.conv m₂ ih'.1)))),
          Proof.castHyps (congrArg (· :: E) e₂.symm) (Proof.conv e₁.symm
            (Proof.optTwoBwd hO (κ := .arrow) hzw₁ hzw₂ c₁ c₂ E (Proof.lookup hW)
              (Proof.castHyps (congrArg (· :: _) m₂) (Proof.conv m₁ ih'.2)))))

/-- The content of `□ witEq`, read at the world itself, is the identity entry the substitution
    makes of a possible term (`SubE.atBody`). -/
theorem Term.collapse_witContent {σ : Signature} (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) {Δ : Ctx} {x : VarSymb} (hx : ∃ X, Δ.ref x = some (.VTypeDia X))
    {Z : VarType} (hZ : Δ.boxIn.wit x = some Z) {A : VarType} {a : Ann A}
    (b : Term σ (Δ.diaIn x) A a) (hk : ModalSys.keepOpt = false := by keepopt_off) :
    Term.collapse ((Ctx.collapses_boxIn_self hT Δ).optIn_zero hO hZ)
        (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx hk) b) =
      Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx) b := by
  rw [Term.collapse_mono (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx) _ _ (Ctx.Le.refl _),
    Term.mono_refl]

/-- ⭐**Under T and 4 with `Opt`, `≡` at `◇` read at the world itself** (`T_box`) is the identity
    witnesses' equality of the two possible objects themselves: collapsing at `0` sends the kept
    `x.keep` to `x` (`collapse_keep_zero`), the identity kind staying. -/
theorem WFF.collapse_eqH_diaT {σ : Signature} (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = true) {Δ : Ctx} [Δ.NoSlots]
    {A : VarType} {x₁ x₂ : VarSymb} {a₁ a₂ : Ann A} (hx₁ : ∃ X, Δ.ref x₁ = some (.VTypeDia X))
    (hx₂ : ∃ X, Δ.ref x₂ = some (.VTypeDia X)) (b₁ : Term σ (Δ.diaIn x₁) A a₁)
    (b₂ : Term σ (Δ.diaIn x₂) A a₂) (hxw₁ : ∃ X, Δ.witT x₁ = some X)
    (hxw₂ : ∃ X, Δ.witT x₂ = some X) (W : WFF σ Δ.boxIn 0)
    (hW : (eqH hO (.VTypeDia A) (Term.diatm x₁ hx₁ b₁) (Term.diatm x₂ hx₂ b₂) : WFF σ Δ 0) =
      .box W) :
    WFF.collapse (Ctx.collapses_boxIn_self hT Δ) Ctx.NoSlots.slots W =
      witEqK hO .ident A hxw₁ hxw₂
        (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx₁) b₁)
        (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx₂) b₂) := by
  rw [eqH_diaT hO hk hx₁ hx₂ b₁ b₂] at hW
  cases hW
  obtain ⟨X, hX⟩ := Ctx.boxIn_witT_keep hk hx₁
  obtain ⟨X', hX'⟩ := Ctx.boxIn_witT_keep hk hx₂
  have C : Ctx.Collapses 0 ((Δ.boxIn.optInT (.step x₁ .keep)).optInT (.step x₂ .keep))
      ((Δ.optInT x₁).optInT x₂) :=
    ((Ctx.collapses_boxIn_self hT Δ).optInT hX).optInT ((Ctx.le_optInT _ _).witT hX')
  have ht : Term.collapse C (Term.mono (Ctx.le_optInT _ _)
        (Term.mono (Ctx.le_diaIn_optInT hk _ x₁) b₁)) =
      Term.mono (Ctx.le_optInT _ x₂)
        (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx₁) b₁) := by
    rw [Term.mono_mono, Term.collapse_mono (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx₁) C _
      (Ctx.le_optInT _ x₂)]
  have hs : Term.collapse C (Term.mono ((Ctx.le_optInT _ _).optInT _)
        (Term.mono (Ctx.le_diaIn_optInT hk _ x₂) b₂)) =
      Term.mono ((Ctx.le_optInT Δ x₁).optInT x₂)
        (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx₂) b₂) := by
    rw [Term.mono_mono, Term.collapse_mono (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx₂) C _
      ((Ctx.le_optInT Δ x₁).optInT x₂)]
  change WFF.imp (WFF.or _ _) (WFF.optx hO .ident _ _ (WFF.optx hO .ident _ _
    (WFF.collapse C _ (eqH hO A _ _)))) = _
  rw [WFF.collapse_eqH hO C _ A, ht, hs]
  rfl

/-- ⭐**The `◇⁰ᵀ_y` case** (§12.32): one entry for `y` under both substitutions, by `K_opt` at the
    identity kind; two possible objects, related by `□ witEq`, which `T_box` reads at the world
    itself as the identity witnesses' equality (`WFF.collapse_witEq`), and then as the arrow
    case (`Proof.optTwoFwd`, `Proof.optTwoBwd` at the identity kind). -/
def Proof.optCaseHT {σ : Signature} (hO : ModalSys.Opt = true) {Γ : Ctx} {d : ℕ}
    {ι₁ ι₂ : VarSymb → VarSymb} (hΓ : Γ.SlotsFrom d) (hO' : ModalSys.Opt = true) (y : VarSymb)
    (hy : ∃ X, Γ.witT y = some X) (ψ : WFF σ (Γ.optInT y) d)
    (ih : SubstEqHAt hO ι₁ ι₂ (hΓ.optInT y) ψ) :
    SubstEqHAt hO ι₁ ι₂ hΓ (.optx hO' .ident y hy ψ) := by
  intro Δ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
  have hT : ModalSys.T = true := hy.elim fun _ hX => (Ctx.witT_spec hX).1
  have hr : ∃ X, Γ.ref y = some (.VTypeDia X) := hy.imp fun _ hX => (Ctx.witT_spec hX).2.2
  have hw₁ : (θ₁.at y).idxAlong [] = ι₁ y := hr.elim fun _ hX => hc₁ y _ hX [] (by up_free)
  have hw₂ : (θ₂.at y).idxAlong [] = ι₂ y := hr.elim fun _ hX => hc₂ y _ hX [] (by up_free)
  have hok₁ : ∀ {z : VarSymb}, (θ₁.at y).idxAlong [] = z →
      Subst.Ok (Γ.optInT y) (θ₁.optInT y z) :=
    fun hz => hy.elim fun _ hX => Subst.ok_optInT hθ₁ hX hz
  have hok₂ : ∀ {z : VarSymb}, (θ₂.at y).idxAlong [] = z →
      Subst.Ok (Γ.optInT y) (θ₂.optInT y z) :=
    fun hz => hy.elim fun _ hX => Subst.ok_optInT hθ₂ hX hz
  have hcoh₁ : ∀ {z : VarSymb}, ι₁ y = z → Subst.Coh ι₁ (Γ.optInT y) (θ₁.optInT y z) :=
    fun hz => hy.elim fun _ hX => by
      have := Subst.coh_optInT hθ₁ hc₁ hX
      rwa [hz] at this
  have hcoh₂ : ∀ {z : VarSymb}, ι₂ y = z → Subst.Coh ι₂ (Γ.optInT y) (θ₂.optInT y z) :=
    fun hz => hy.elim fun _ hX => by
      have := Subst.coh_optInT hθ₂ hc₂ hX
      rwa [hz] at this
  have hwitT₁ : ∀ {z : VarSymb}, (θ₁.at y).idxAlong [] = z → ∃ X, Δ.witT z = some X :=
    fun hz => hr.elim fun _ hX => by
      obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ₁ hX) hz
      exact ⟨Y, Ctx.witT_of hT hO hY⟩
  have hwitT₂ : ∀ {z : VarSymb}, (θ₂.at y).idxAlong [] = z → ∃ X, Δ.witT z = some X :=
    fun hz => hr.elim fun _ hX => by
      obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ₂ hX) hz
      exact ⟨Y, Ctx.witT_of hT hO hY⟩
  refine if hsame : θ₁.at y = θ₂.at y then ?_ else ?_
  · -- One entry: `K_opt` in the identity view.
    have hw₂' : (θ₂.at y).idxAlong [] = ι₁ y := hsame ▸ hw₁
    have hz : ι₂ y = ι₁ y := hw₂.symm.trans hw₂'
    have e₂ := WFF.subst_optxT_eq θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots hO' y hy ψ hz (hwitT₁ hw₁)
      (hok₂ hw₂') (hcoh₂ hz)
    have ih' := ih (Δ := Δ.optInT (ι₁ y)) (θ₁.optInT y (ι₁ y)) (θ₂.optInT y (ι₁ y)) (hok₁ hw₁)
      (hok₂ hw₂') (hcoh₁ rfl) (hcoh₂ hz) _
      (Subst.EqRelHS.of_T hT (Subst.eqRelH_optInT hrel.base hsame))
    exact (Proof.conv e₂.symm
        (Proof.K_opt hO' .ident (ι₁ y) (hwitT₁ hw₁) (Δ₂ := []) (Δ₁ := E) ih'.1),
      Proof.castHyps (congrArg (· :: E) e₂.symm)
        (Proof.K_opt hO' .ident (ι₁ y) (hwitT₁ hw₁) (Δ₂ := []) (Δ₁ := E) ih'.2))
  · -- Two possible objects, related by `□ witEq`: read at the world itself.
    have hnot : ∀ (w : VarSymb), θ₁.at y = .ren w → False := fun w h₁ => hr.elim fun X hX => by
      have h := hrel.ty y _ hX
      rw [h₁] at h hsame
      generalize θ₂.at y = e₂ at h hsame
      cases h with
      | same => exact hsame rfl
    have hnot' : ∀ (w : VarSymb), θ₂.at y = .ren w → False := fun w h₂ => hr.elim fun X hX => by
      have h := hrel.ty y _ hX
      rw [h₂] at h hsame
      generalize θ₁.at y = e₁ at h hsame
      cases h with
      | same => exact hsame rfl
    have hbad₁ : ∀ {U : VarType}, (∀ X, U ≠ .VTypeDia X) → ∀ {a : Ann U} (t : Term σ Δ U a),
        θ₁.at y = .tm t → False := fun {_} hU {_} t h₁ => hr.elim fun X hX => by
      have o := Subst.okRef_at hθ₁ hX
      rw [h₁] at o
      exact hU X o
    have hbad₂ : ∀ {U : VarType}, (∀ X, U ≠ .VTypeDia X) → ∀ {a : Ann U} (t : Term σ Δ U a),
        θ₂.at y = .tm t → False := fun {_} hU {_} t h₂ => hr.elim fun X hX => by
      have o := Subst.okRef_at hθ₂ hX
      rw [h₂] at o
      exact hU X o
    cases h₁ : θ₁.at y with
    | hide => exact False.elim (hr.elim fun X hX => by
        have o := Subst.okRef_at hθ₁ hX
        rw [h₁] at o
        exact o)
    | ren w => exact False.elim (hnot w h₁)
    | tm t₁ =>
      cases t₁ with
      | var _ _ => exact False.elim (hbad₁ (fun _ h => by cases h) _ h₁)
      | func _ => exact False.elim (hbad₁ (fun _ h => by cases h) _ h₁)
      | unit => exact False.elim (hbad₁ (fun _ h => by cases h) _ h₁)
      | pair _ _ => exact False.elim (hbad₁ (fun _ h => by cases h) _ h₁)
      | boxtm _ => exact False.elim (hbad₁ (fun _ h => by cases h) _ h₁)
      | @diatm _ A₁ a₁ x₁ hx₁ b₁ =>
      cases h₂ : θ₂.at y with
      | hide => exact False.elim (hr.elim fun X hX => by
          have o := Subst.okRef_at hθ₂ hX
          rw [h₂] at o
          exact o)
      | ren w => exact False.elim (hnot' w h₂)
      | tm t₂ =>
        cases t₂ with
        | var _ _ => exact False.elim (hbad₂ (fun _ h => by cases h) _ h₂)
        | func _ => exact False.elim (hbad₂ (fun _ h => by cases h) _ h₂)
        | unit => exact False.elim (hbad₂ (fun _ h => by cases h) _ h₂)
        | pair _ _ => exact False.elim (hbad₂ (fun _ h => by cases h) _ h₂)
        | boxtm _ => exact False.elim (hbad₂ (fun _ h => by cases h) _ h₂)
        | @diatm _ A₂ a₂ x₂ hx₂ b₂ =>
        have hA : A₂ = A₁ := hr.elim fun X hX => by
          have o₁ := Subst.okRef_at hθ₁ hX
          have o₂ := Subst.okRef_at hθ₂ hX
          rw [h₁] at o₁
          rw [h₂] at o₂
          exact VarType.VTypeDia.inj (o₂.trans o₁.symm)
        subst hA
        have hrx : Γ.ref y = some (.VTypeDia A₂) := hr.elim fun X hX => by
          have o₁ := Subst.okRef_at hθ₁ hX
          rw [h₁] at o₁
          rw [hX, ← o₁]
        have hyA : Γ.witT y = some A₂ := Ctx.witT_of hT hO hrx
        have hz₁ : (θ₁.at y).idxAlong [] = x₁ := by rw [h₁]; rfl
        have hz₂ : (θ₂.at y).idxAlong [] = x₂ := by rw [h₂]; rfl
        have hxw₁ := hwitT₁ hz₁
        have hxw₂ := hwitT₂ hz₂
        have hzi₁ : ι₁ y = x₁ := hw₁.symm.trans hz₁
        have hzi₂ : ι₂ y = x₂ := hw₂.symm.trans hz₂
        have hat₁ : (θ₁.at y).atBody x₁ =
            .tm (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx₁) b₁) := by
          rw [h₁]
          exact dif_pos ⟨hT, hO, rfl⟩
        have hat₂ : (θ₂.at y).atBody x₂ =
            .tm (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx₂) b₂) := by
          rw [h₂]
          exact dif_pos ⟨hT, hO, rfl⟩
        have hm : eqH hO (.VTypeDia A₂) (Term.diatm x₁ hx₁ b₁) (Term.diatm x₂ hx₂ b₂) ∈ E := by
          have h := hrel.ty y _ hrx
          rw [h₁, h₂] at h
          cases h with
          | same => exact absurd (h₁.trans h₂.symm) hsame
          | mem _ _ _ hm => exact hm
        have hW : Proof σ Δ E (witEqK hO .ident A₂ hxw₁ hxw₂
            (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx₁) b₁)
            (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx₂) b₂)) := by
          by_cases hk : ModalSys.keepOpt = true
          · -- T and 4 with `Opt`: `≡` is `□` of the kept objects' equality at the identity
            exact Proof.conv (WFF.collapse_eqH_diaT hT hO hk hx₁ hx₂ b₁ b₂ hxw₁ hxw₂ _
                (eqH_diaT hO hk hx₁ hx₂ b₁ b₂))
              (Proof.T_box hT (Δ := E) (Proof.conv (eqH_diaT hO hk hx₁ hx₂ b₁ b₂)
                (Proof.lookup hm)))
          · have hk : ModalSys.keepOpt = false := Bool.eq_false_iff.mpr hk
            have eqW : WFF.collapse (Ctx.collapses_boxIn_self hT Δ) Ctx.NoSlots.slots
                (witEq hO A₂ (Ctx.boxIn_wit_of hO hx₁ hk) (Ctx.boxIn_wit_of hO hx₂ hk)
                  (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx₁ hk) b₁)
                  (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx₂ hk) b₂)) =
                witEqK hO .ident A₂ hxw₁ hxw₂
                  (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx₁) b₁)
                  (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx₂) b₂) := by
              obtain ⟨Z₁, hZ₁⟩ := Ctx.boxIn_wit_of hO hx₁ hk
              obtain ⟨Z₂, hZ₂⟩ := Ctx.boxIn_wit_of hO hx₂ hk
              rw [WFF.collapse_witEq hO _ _ A₂ hZ₁ hZ₂, Term.collapse_witContent hT hO hx₁ hZ₁ _ hk,
                Term.collapse_witContent hT hO hx₂ hZ₂ _ hk]
            exact Proof.conv eqW (Proof.T_box hT (Δ := E) (Proof.conv
              (eqH_dia hO hx₁ hx₂ b₁ b₂ hk) (Proof.lookup hm)))
        have e₁ := WFF.subst_optxT_eq θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots hO' y hy ψ hzi₁ hxw₁
          (hok₁ hz₁) (hcoh₁ hzi₁)
        have e₂ := WFF.subst_optxT_eq θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots hO' y hy ψ hzi₂ hxw₂
          (hok₂ hz₂) (hcoh₂ hzi₂)
        have ih' := ih (Δ := (Δ.optInT x₁).optInT x₂)
          ((θ₁.optInT y x₁).mono (Ctx.le_optInT _ x₂))
          ((θ₂.optInT y x₂).mono ((Ctx.le_optInT Δ x₁).optInT x₂))
          (Subst.ok_mono (hok₁ hz₁) _) (Subst.ok_mono (hok₂ hz₂) _)
          (Subst.coh_mono (hcoh₁ hzi₁) _) (Subst.coh_mono (hcoh₂ hzi₂) _) _
          (Subst.EqRelHS.of_T hT (Subst.eqRelH_optInT₂ hrel.base hyA hat₁ hat₂))
        have m₁ := (WFF.mono_subst (Ctx.le_optInT _ x₂) (θ₁.optInT y x₁) (hok₁ hz₁)
          (hcoh₁ hzi₁) (hΓ.optInT y) Ctx.NoSlots.slots Ctx.NoSlots.slots ψ).symm
        have m₂ := (WFF.mono_subst ((Ctx.le_optInT Δ x₁).optInT x₂) (θ₂.optInT y x₂) (hok₂ hz₂)
          (hcoh₂ hzi₂) (hΓ.optInT y) Ctx.NoSlots.slots Ctx.NoSlots.slots ψ).symm
        exact (Proof.castHyps (congrArg (· :: E) e₁.symm) (Proof.conv e₂.symm
            (Proof.optTwoFwd hO (κ := .ident) hxw₁ hxw₂ _ _ E hW
              (Proof.castHyps (congrArg (· :: _) m₁) (Proof.conv m₂ ih'.1)))),
          Proof.castHyps (congrArg (· :: E) e₂.symm) (Proof.conv e₁.symm
            (Proof.optTwoBwd hO (κ := .ident) hxw₁ hxw₂ _ _ E hW
              (Proof.castHyps (congrArg (· :: _) m₂) (Proof.conv m₁ ih'.2)))))

/-- `□` of the hypotheses' boxed conjuncts and one more boxed formula, from the hypotheses and
    that formula's box. -/
def Proof.boxedWith {σ : Signature} {Δ : Ctx} [Δ.NoSlots] (E : List (WFF σ Δ 0))
    (a : WFF σ Δ.boxIn 0)
    (M : List (WFF σ Δ 0)) (ha : WFF.box a ∈ M) (hE : ∀ φ ∈ E, φ ∈ M) :
    Proofs σ Δ M ((a :: WFF.boxHyps E).map fun χ => WFF.box (Γ := Δ) χ) :=
  Proofs.ofMap (fun χ => WFF.box (Γ := Δ) χ) _ fun c hc =>
    if h : c = a then by
      subst h
      exact Proof.lookup ha
    else Proof.ofSubset hE (Proof.boxedHyp E ((List.mem_cons.mp hc).resolve_left h))

/-- From `◇_{x₁} ψ₁` to `◇_{x₂} ψ₂` through the bridge, given the step between the witnesses'
    views in the `□` view. -/
def Proof.diaBridge {σ : Signature} (hO : ModalSys.Opt = true) {Δ : Ctx} [Δ.NoSlots]
    (hk : ModalSys.keepOpt = false)
    (E : List (WFF σ Δ 0)) {x₁ x₂ : VarSymb} (hx₁ : ∃ X, Δ.ref x₁ = some (.VTypeDia X))
    (hx₂ : ∃ X, Δ.ref x₂ = some (.VTypeDia X)) {ψ₁ : WFF σ (Δ.diaIn x₁) 0}
    {ψ₂ : WFF σ (Δ.diaIn x₂) 0}
    (step : Proof σ Δ.boxIn
      (.optx hO .arrow x₁ (Ctx.boxIn_wit_of hO hx₁)
        (WFF.mono (Ctx.le_diaIn_boxIn_optIn' hO hx₁) ψ₁) ::
        WFF.boxHyps E)
      (.optx hO .arrow x₂ (Ctx.boxIn_wit_of hO hx₂)
        (WFF.mono (Ctx.le_diaIn_boxIn_optIn' hO hx₂) ψ₂))) :
    Proof σ Δ (.dia x₁ hx₁ ψ₁ :: E) (.dia x₂ hx₂ ψ₂) :=
  have neg : Proof σ Δ.boxIn
      ((WFF.optx hO .arrow x₂ (Ctx.boxIn_wit_of hO hx₂)
        (WFF.mono (Ctx.le_diaIn_boxIn_optIn' hO hx₂) ψ₂)).neg :: WFF.boxHyps E)
      (WFF.optx hO .arrow x₁ (Ctx.boxIn_wit_of hO hx₁)
        (WFF.mono (Ctx.le_diaIn_boxIn_optIn' hO hx₁) ψ₁)).neg :=
    .imp_intro (.imp_elim (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
      (Proof.ofSubset (List.sub_cons_cons _ _ _) step))
  .opt_dia hO x₂ hx₂ (Proof.conv (WFF.diaOpt_arrow hO x₂ hx₂ ψ₂).symm (.imp_intro (.imp_elim
    (Proof.weak _ (Proof.conv (WFF.diaOpt_arrow hO x₁ hx₁ ψ₁)
      (.dia_opt hO x₁ hx₁ (Proof.lookup List.mem_cons_self))))
    (Proof.dischargeAll (Proof.K_box neg)
      (Proof.boxedWithH E _ _ List.mem_cons_self
        fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))))

/-- ⭐**The `◇_x` case**: one entry for `x` under both substitutions, by `K_dia`; two possible
    objects, through the bridge into the `□` view with both witnesses opened. -/
def Proof.diaCaseH {σ : Signature} (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false)
    {Γ : Ctx} {d : ℕ}
    {ι₁ ι₂ : VarSymb → VarSymb} (hΓ : Γ.SlotsFrom d) (x : VarSymb)
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (ψ : WFF σ (Γ.diaIn x) d)
    (ih : SubstEqHAt hO ι₁ ι₂ (hΓ.diaIn x) ψ) :
    SubstEqHAt hO ι₁ ι₂ hΓ (.dia x hx ψ) := by
  intro Δ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
  have hw₁ : (θ₁.at x).idxAlong [] = ι₁ x := hx.elim fun _ hX => hc₁ x _ hX [] (by up_free)
  have hw₂ : (θ₂.at x).idxAlong [] = ι₂ x := hx.elim fun _ hX => hc₂ x _ hX [] (by up_free)
  have hok₁ : ∀ {z : VarSymb}, (θ₁.at x).idxAlong [] = z → Subst.Ok (Γ.diaIn x) (θ₁.dia x z) :=
    fun hz => Subst.ok_dia hθ₁ hx hz
  have hok₂ : ∀ {z : VarSymb}, (θ₂.at x).idxAlong [] = z → Subst.Ok (Γ.diaIn x) (θ₂.dia x z) :=
    fun hz => Subst.ok_dia hθ₂ hx hz
  have hcoh₁ : ∀ {z : VarSymb}, ι₁ x = z → Subst.Coh ι₁ (Γ.diaIn x) (θ₁.dia x z) := fun hz => by
    have := Subst.coh_dia hθ₁ hc₁ hx
    rwa [hz] at this
  have hcoh₂ : ∀ {z : VarSymb}, ι₂ x = z → Subst.Coh ι₂ (Γ.diaIn x) (θ₂.dia x z) := fun hz => by
    have := Subst.coh_dia hθ₂ hc₂ hx
    rwa [hz] at this
  have href₁ : ∀ {z : VarSymb}, (θ₁.at x).idxAlong [] = z →
      ∃ X, Δ.ref z = some (.VTypeDia X) :=
    fun hz => hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ₁ hX) hz
  have href₂ : ∀ {z : VarSymb}, (θ₂.at x).idxAlong [] = z →
      ∃ X, Δ.ref z = some (.VTypeDia X) :=
    fun hz => hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ₂ hX) hz
  refine if hsame : θ₁.at x = θ₂.at x then ?_ else ?_
  · -- One entry: `K_dia` in its view.
    have hw₂' : (θ₂.at x).idxAlong [] = ι₁ x := hsame ▸ hw₁
    have hz : ι₂ x = ι₁ x := hw₂.symm.trans hw₂'
    have e₂ := WFF.subst_dia_eq θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots x hx ψ hz (href₁ hw₁)
      (hok₂ hw₂') (hcoh₂ hz)
    have ih' := ih (Δ := Δ.diaIn (ι₁ x)) (θ₁.dia x (ι₁ x)) (θ₂.dia x (ι₁ x)) (hok₁ hw₁)
      (hok₂ hw₂') (hcoh₁ rfl) (hcoh₂ hz) _ (Subst.EqRelHS.dia hrel hsame)
    exact (Proof.conv e₂.symm (Proof.dischargeAll
        (Proof.K_dia (ι₁ x) (href₁ hw₁) (Δ₁ := WFF.boxHyps E) (Δ₂ := []) ih'.1)
        (.cons (Proof.lookup List.mem_cons_self)
          (Proofs.ofMap (fun χ => WFF.box (Γ := Δ) χ) _ fun _ hc =>
            Proof.weak _ (Proof.boxedHyp E hc)))),
      Proof.castHyps (congrArg (· :: E) e₂.symm) (Proof.dischargeAll
        (Proof.K_dia (ι₁ x) (href₁ hw₁) (Δ₁ := WFF.boxHyps E) (Δ₂ := []) ih'.2)
        (.cons (Proof.lookup List.mem_cons_self)
          (Proofs.ofMap (fun χ => WFF.box (Γ := Δ) χ) _ fun _ hc =>
            Proof.weak _ (Proof.boxedHyp E hc)))))
  · -- Two possible objects, related by their `≡`: through the bridge.
    have hnot : ∀ (w : VarSymb), θ₁.at x = .ren w → False := fun w h₁ => hx.elim fun X hX => by
      have h := hrel.ty x _ hX
      rw [h₁] at h hsame
      generalize θ₂.at x = e₂ at h hsame
      cases h with
      | same => exact hsame rfl
    have hnot' : ∀ (w : VarSymb), θ₂.at x = .ren w → False := fun w h₂ => hx.elim fun X hX => by
      have h := hrel.ty x _ hX
      rw [h₂] at h hsame
      generalize θ₁.at x = e₁ at h hsame
      cases h with
      | same => exact hsame rfl
    have hbad₁ : ∀ {U : VarType}, (∀ X, U ≠ .VTypeDia X) → ∀ {a : Ann U} (t : Term σ Δ U a),
        θ₁.at x = .tm t → False := fun {_} hU {_} t h₁ => hx.elim fun X hX => by
      have o := Subst.okRef_at hθ₁ hX
      rw [h₁] at o
      exact hU X o
    have hbad₂ : ∀ {U : VarType}, (∀ X, U ≠ .VTypeDia X) → ∀ {a : Ann U} (t : Term σ Δ U a),
        θ₂.at x = .tm t → False := fun {_} hU {_} t h₂ => hx.elim fun X hX => by
      have o := Subst.okRef_at hθ₂ hX
      rw [h₂] at o
      exact hU X o
    cases h₁ : θ₁.at x with
    | hide => exact False.elim (hx.elim fun X hX => by
        have o := Subst.okRef_at hθ₁ hX
        rw [h₁] at o
        exact o)
    | ren w => exact False.elim (hnot w h₁)
    | tm t₁ =>
      cases t₁ with
      | var _ _ => exact False.elim (hbad₁ (fun _ h => by cases h) _ h₁)
      | func _ => exact False.elim (hbad₁ (fun _ h => by cases h) _ h₁)
      | unit => exact False.elim (hbad₁ (fun _ h => by cases h) _ h₁)
      | pair _ _ => exact False.elim (hbad₁ (fun _ h => by cases h) _ h₁)
      | boxtm _ => exact False.elim (hbad₁ (fun _ h => by cases h) _ h₁)
      | @diatm _ A₁ a₁ x₁ hx₁ b₁ =>
      cases h₂ : θ₂.at x with
      | hide => exact False.elim (hx.elim fun X hX => by
          have o := Subst.okRef_at hθ₂ hX
          rw [h₂] at o
          exact o)
      | ren w => exact False.elim (hnot' w h₂)
      | tm t₂ =>
        cases t₂ with
        | var _ _ => exact False.elim (hbad₂ (fun _ h => by cases h) _ h₂)
        | func _ => exact False.elim (hbad₂ (fun _ h => by cases h) _ h₂)
        | unit => exact False.elim (hbad₂ (fun _ h => by cases h) _ h₂)
        | pair _ _ => exact False.elim (hbad₂ (fun _ h => by cases h) _ h₂)
        | boxtm _ => exact False.elim (hbad₂ (fun _ h => by cases h) _ h₂)
        | @diatm _ A₂ a₂ x₂ hx₂ b₂ =>
        have hA : A₂ = A₁ := hx.elim fun X hX => by
          have o₁ := Subst.okRef_at hθ₁ hX
          have o₂ := Subst.okRef_at hθ₂ hX
          rw [h₁] at o₁
          rw [h₂] at o₂
          exact VarType.VTypeDia.inj (o₂.trans o₁.symm)
        subst hA
        have hrx : Γ.ref x = some (.VTypeDia A₂) := hx.elim fun X hX => by
          have o₁ := Subst.okRef_at hθ₁ hX
          rw [h₁] at o₁
          rw [hX, ← o₁]
        have hm : (eqH hO (.VTypeDia A₂) (Term.diatm x₁ hx₁ b₁) (Term.diatm x₂ hx₂ b₂) :
            WFF σ Δ 0) ∈ E := by
          have h := hrel.ty x _ hrx
          rw [h₁, h₂] at h
          cases h with
          | same => exact absurd (h₁.trans h₂.symm) hsame
          | mem _ _ _ hm => exact hm
        have hW : witEq hO A₂ (Ctx.boxIn_wit_of hO hx₁) (Ctx.boxIn_wit_of hO hx₂)
            (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx₁) b₁)
            (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx₂) b₂) ∈ WFF.boxHyps E :=
          WFF.mem_boxHyps_conj (List.mem_flatMap.mpr ⟨_, hm, by
            rw [eqH_dia hO]; exact WFF.mem_boxConjs_left (List.mem_singleton_self _)⟩)
        have hz₁ : (θ₁.at x).idxAlong [] = x₁ := by rw [h₁]; rfl
        have hz₂ : (θ₂.at x).idxAlong [] = x₂ := by rw [h₂]; rfl
        have hzi₁ : ι₁ x = x₁ := hw₁.symm.trans hz₁
        have hzi₂ : ι₂ x = x₂ := hw₂.symm.trans hz₂
        have e₁ := WFF.subst_dia_eq θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots x hx ψ hzi₁ hx₁ (hok₁ hz₁)
          (hcoh₁ hzi₁)
        have e₂ := WFF.subst_dia_eq θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots x hx ψ hzi₂ hx₂ (hok₂ hz₂)
          (hcoh₂ hzi₂)
        have ih' := ih (Δ := (Δ.boxIn.optIn x₁).optIn x₂)
          ((θ₁.dia x x₁).mono (Ctx.le_diaIn_optIn₂ hO hx₁ x₂))
          ((θ₂.dia x x₂).mono (Ctx.le_diaIn_optIn₂' hO x₁ hx₂))
          (Subst.ok_mono (hok₁ hz₁) _) (Subst.ok_mono (hok₂ hz₂) _)
          (Subst.coh_mono (hcoh₁ hzi₁) _) (Subst.coh_mono (hcoh₂ hzi₂) _) _
          (Subst.EqRelHS.dia₂ hk hrel hrx hx₁ hx₂ h₁ h₂)
        have m₁ := WFF.mono_subst (Ctx.le_diaIn_optIn₂ hO hx₁ x₂) (θ₁.dia x x₁) (hok₁ hz₁)
          (hcoh₁ hzi₁) (hΓ.diaIn x) Ctx.NoSlots.slots Ctx.NoSlots.slots ψ
        have m₂ := WFF.mono_subst (Ctx.le_diaIn_optIn₂' hO x₁ hx₂) (θ₂.dia x x₂) (hok₂ hz₂)
          (hcoh₂ hzi₂) (hΓ.diaIn x) Ctx.NoSlots.slots Ctx.NoSlots.slots ψ
        have hyps : eqHSat hO A₂ (Term.mono (Ctx.le_diaIn_optIn₂ hO hx₁ x₂) b₁)
              (Term.mono (Ctx.le_diaIn_optIn₂' hO x₁ hx₂) b₂) ++
            (WFF.boxHyps E).map
              (WFF.mono ((Ctx.le_optIn Δ.boxIn x₁).trans (Ctx.le_optIn _ x₂))) =
            optTwoHyps hO (κ := .arrow) (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx₁) b₁)
            (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx₂) b₂) (WFF.boxHyps E) := by
          dsimp only [optTwoHyps]
          rw [Term.mono_mono, Term.mono_mono]
        exact (Proof.castHyps (congrArg (· :: E) e₁.symm) (Proof.conv e₂.symm
            (Proof.diaBridge hO hk E hx₁ hx₂ (Proof.optTwoFwd hO (κ := .arrow) _ _ _ _ _
              (Proof.lookup hW)
              (Proof.castHyps (by rw [← m₁, WFF.mono_mono, ← hyps])
                (Proof.conv (by rw [← m₂, WFF.mono_mono]) ih'.1))))),
          Proof.castHyps (congrArg (· :: E) e₂.symm) (Proof.conv e₁.symm
            (Proof.diaBridge hO hk E hx₂ hx₁ (Proof.optTwoBwd hO (κ := .arrow) _ _ _ _ _
              (Proof.lookup hW)
              (Proof.castHyps (by rw [← m₂, WFF.mono_mono, ← hyps])
                (Proof.conv (by rw [← m₁, WFF.mono_mono]) ih'.2))))))

theorem ModalSys.BStrong_false_of_opt (hO : ModalSys.Opt = true) : ModalSys.BStrong = false := by
  have := ModalSys.optStage hO
  simp only [Bool.or_eq_false_iff] at this
  exact this.1.2

theorem ModalSys.Five_false_of_opt (hO : ModalSys.Opt = true) : ModalSys.Five = false := by
  have := ModalSys.optStage hO
  simp only [Bool.or_eq_false_iff] at this
  exact this.2

/-- Related substitutions are related on a smaller context. -/
theorem Subst.EqRelH.restrict {σ : Signature} {hO : ModalSys.Opt = true} {Δ : Ctx}
    {E : List (WFF σ Δ 0)} {Γ Γ' : Ctx} (h : Γ.Le Γ') {θ θ' : Subst σ Δ}
    (r : Subst.EqRelH hO E Γ' θ θ') : Subst.EqRelH hO E Γ θ θ' :=
  ⟨fun v T hv => r.ty v T (h.ref hv), fun y X hy => r.wit y X (h.wit y X hy)⟩

/-- Leibniz for a formula gives it for the formula weakened. -/
def SubstEqHAt.mono {σ : Signature} {hO : ModalSys.Opt = true} {ι₁ ι₂ : VarSymb → VarSymb}
    {Γ Γ' : Ctx} {d : ℕ} (h : Γ.Le Γ') {hΓ : Γ.SlotsFrom d} {hΓ' : Γ'.SlotsFrom d}
    {ψ : WFF σ Γ d} (ih : SubstEqHAt hO ι₁ ι₂ hΓ ψ) :
    SubstEqHAt hO ι₁ ι₂ hΓ' (WFF.mono h ψ) := by
  intro Δ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
  rw [WFF.subst_mono h θ₁ hθ₁ hc₁ hΓ hΓ' Ctx.NoSlots.slots,
    WFF.subst_mono h θ₂ hθ₂ hc₂ hΓ hΓ' Ctx.NoSlots.slots]
  exact ih Δ θ₁ θ₂ _ _ _ _ E (hrel.restrict h)

/-- The `⊥` case. -/
def Proof.botCaseH {σ : Signature} (hO : ModalSys.Opt = true) {Γ : Ctx} {d : ℕ}
    {ι₁ ι₂ : VarSymb → VarSymb} (hΓ : Γ.SlotsFrom d) :
    SubstEqHAt (σ := σ) hO ι₁ ι₂ hΓ .bot := fun _ _ _ _ _ _ _ _ _ _ =>
  (Proof.bot_elim _ (Proof.lookup List.mem_cons_self),
    Proof.bot_elim _ (Proof.lookup List.mem_cons_self))

/-- The `→` case. -/
def Proof.impCaseH {σ : Signature} (hO : ModalSys.Opt = true) {Γ : Ctx} {d : ℕ}
    {ι₁ ι₂ : VarSymb → VarSymb} (hΓ : Γ.SlotsFrom d) {φ ψ : WFF σ Γ d}
    (ihφ : SubstEqHAt hO ι₁ ι₂ hΓ φ) (ihψ : SubstEqHAt hO ι₁ ι₂ hΓ ψ) :
    SubstEqHAt hO ι₁ ι₂ hΓ (.imp φ ψ) := fun Δ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel =>
  have ihφ := ihφ Δ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
  have ihψ := ihψ Δ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
  have sub3 : ∀ {a b c : WFF σ _ 0} {l : List (WFF σ _ 0)},
      ∀ z ∈ a :: l, z ∈ a :: b :: c :: l :=
    fun z hz => (List.mem_cons.mp hz).elim (fun h => by subst h; exact List.mem_cons_self)
      (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  (.imp_intro (Proof.cut (Proof.ofSubset sub3 ihψ.1)
      (.imp_elim (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
        (Proof.ofSubset (List.sub_cons_cons _ _ _) ihφ.2))),
    .imp_intro (Proof.cut (Proof.ofSubset sub3 ihψ.2)
      (.imp_elim (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
        (Proof.ofSubset (List.sub_cons_cons _ _ _) ihφ.1))))

/-- The `□` case: into the `□` view, the hypotheses' boxed conjuncts carried in (with 4 also
    their shifted boxes, `WFF.boxConjs`). -/
def Proof.boxCaseH {σ : Signature} (hO : ModalSys.Opt = true) {Γ : Ctx} {d : ℕ}
    {ι₁ ι₂ : VarSymb → VarSymb} (hΓ : Γ.SlotsFrom d) {ψ : WFF σ Γ.boxIn d}
    (ih : SubstEqHAt hO ι₁ ι₂ hΓ.boxIn ψ) : SubstEqHAt hO ι₁ ι₂ hΓ (.box ψ) :=
  fun _ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel =>
    have ih := ih _ θ₁.box θ₂.box (Subst.ok_box hθ₁) (Subst.ok_box hθ₂)
      (Subst.coh_box hθ₁ hc₁) (Subst.coh_box hθ₂ hc₂) (WFF.boxHyps E)
      (Subst.EqRelHS.box hrel)
    (Proof.dischargeAll (Proof.K_box ih.1)
        (Proof.boxedWithH E _ _ List.mem_cons_self fun _ h => List.mem_cons_of_mem _ h),
      Proof.dischargeAll (Proof.K_box ih.2)
        (Proof.boxedWithH E _ _ List.mem_cons_self fun _ h => List.mem_cons_of_mem _ h))

/-- ⭐**The `◇_x` case under T and 4 with `Opt`**, through the bridge: `◇_x ψ` is
    `¬□¬◇⁰ᵀ_{x.keep} ψ` (`WFF.diaOpt_ident`), whose parts the other cases take, `ψ` weakened into
    `x.keep`'s identity view (`SubstEqHAt.mono`); the substitutions commute with the bridge
    (`WFF.subst_diaOpt`), and the bridge's rules lead in and out. -/
def Proof.diaCaseHT {σ : Signature} (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = true)
    {Γ : Ctx} {d : ℕ} {ι₁ ι₂ : VarSymb → VarSymb} (hΓ : Γ.SlotsFrom d) (x : VarSymb)
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (ψ : WFF σ (Γ.diaIn x) d)
    (ih : SubstEqHAt hO ι₁ ι₂ (hΓ.diaIn x) ψ) :
    SubstEqHAt hO ι₁ ι₂ hΓ (.dia x hx ψ) := by
  have hχ : SubstEqHAt hO ι₁ ι₂ hΓ (WFF.diaOpt hO x hx ψ) := by
    rw [WFF.diaOpt_ident hO hk x hx ψ]
    exact Proof.impCaseH hO hΓ (Proof.boxCaseH hO hΓ (Proof.impCaseH hO hΓ.boxIn
      (Proof.optCaseHT hO hΓ.boxIn hO (.step x .keep) (Ctx.boxIn_witT_keep hk hx) _
        (SubstEqHAt.mono (Ctx.le_diaIn_optInT hk Γ x) ih))
      (Proof.botCaseH hO _))) (Proof.botCaseH hO hΓ)
  intro Δ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
  have hw₁ : (θ₁.at x).idxAlong [] = ι₁ x := hx.elim fun _ hX => hc₁ x _ hX [] (by up_free)
  have hw₂ : (θ₂.at x).idxAlong [] = ι₂ x := hx.elim fun _ hX => hc₂ x _ hX [] (by up_free)
  have hwu₁ : ∃ Y, Δ.ref (ι₁ x) = some (.VTypeDia Y) :=
    hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ₁ hX) hw₁
  have hwu₂ : ∃ Y, Δ.ref (ι₂ x) = some (.VTypeDia Y) :=
    hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ₂ hX) hw₂
  have h := hχ Δ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
  rw [WFF.subst_diaOpt θ₁ hθ₁ hc₁ hO hx hw₁ hwu₁ hΓ Ctx.NoSlots.slots ψ,
    WFF.subst_diaOpt θ₂ hθ₂ hc₂ hO hx hw₂ hwu₂ hΓ Ctx.NoSlots.slots ψ] at h
  have sub : ∀ {a b : WFF σ Δ 0}, ∀ z ∈ a :: E, z ∈ a :: b :: E :=
    fun z hz => (List.mem_cons.mp hz).elim (fun h => by subst h; exact List.mem_cons_self)
      (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  exact (Proof.opt_dia hO _ _ (Proof.cut (Proof.ofSubset sub h.1)
      (Proof.dia_opt hO _ _ (Proof.lookup List.mem_cons_self))),
    Proof.opt_dia hO _ _ (Proof.cut (Proof.ofSubset sub h.2)
      (Proof.dia_opt hO _ _ (Proof.lookup List.mem_cons_self))))

/-- ⭐**The `⇑` case** (docs §12.79): with the home tops absent both sides are junk `⊥`; present,
    `⇑`'s view is substituted by `θ.up`, related one level out (`Subst.EqRelHS.up`: shifted
    entries from the homes' relation, back entries by B1), and `⇑`'s step carries the
    hypotheses one level out back (`Proof.upStep`: `up_K`, `B_up`). -/
def Proof.upCaseH {σ : Signature} (hO : ModalSys.Opt = true) {Γ : Ctx} {d : ℕ}
    {ι₁ ι₂ : VarSymb → VarSymb} (hΓ : Γ.SlotsFrom d) (hU : ModalSys.upOn = true)
    (hh : Γ.home.isSome = true) (ψ : WFF σ Γ.up d)
    (ih : ∀ ι₁' ι₂' : VarSymb → VarSymb, SubstEqHAt hO ι₁' ι₂' (hΓ.up (hΓ.homes hU)) ψ) :
    SubstEqHAt hO ι₁ ι₂ hΓ (.up hU hh ψ) := by
  intro Δ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
  have hT := ModalSys.noT_of_upOn hU
  have hF := ModalSys.noFour_of_upOn hU
  have htops := hrel.tops hU hh
  cases hl₁ : (θ₁.home hU).topD with
  | none =>
      have hl₂ : (θ₂.home hU).topD = none := by
        rw [hl₁] at htops
        exact Option.not_isSome_iff_eq_none.mp fun h => by rw [← htops] at h; cases h
      rw [WFF.subst_up_none θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots hU hh ψ hl₁,
        WFF.subst_up_none θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots hU hh ψ hl₂]
      exact (Proof.lookup List.mem_cons_self, Proof.lookup List.mem_cons_self)
  | some l₁ =>
    cases hl₂ : (θ₂.home hU).topD with
    | none =>
        exfalso
        rw [hl₁, hl₂] at htops
        cases htops
    | some l₂ =>
      rw [WFF.subst_up_of θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots hU hh ψ hT hF hl₁,
        WFF.subst_up_of θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots hU hh ψ hT hF hl₂]
      haveI : Δ.up.Presented := Ctx.Presented.up inferInstance hU
      have hfr : Δ.UpFresh := (Ctx.NoSlots.upFreshH (Γ := Δ) hU).self
      have hrel' := Subst.EqRelHS.up hθ₁ hθ₂ hc₁ hc₂ hrel hU hh hl₁ hl₂ hF hfr
      have hh' : Δ.home.isSome = true := (Subst.up_data hc₁ hU hh hl₁).2.2
      have hok₁ : Subst.Ok Γ.up (θ₁.up Γ hU hF hfr l₁) := by
        obtain ⟨⟨_, hl', hlc⟩, -⟩ := Subst.up_data hc₁ hU hh hl₁
        exact Subst.ok_up hθ₁ hl' hlc
      have hok₂ : Subst.Ok Γ.up (θ₂.up Γ hU hF hfr l₂) := by
        obtain ⟨⟨_, hl', hlc⟩, -⟩ := Subst.up_data hc₂ hU hh hl₂
        exact Subst.ok_up hθ₂ hl' hlc
      have hcoh₁ : Subst.Coh (Subst.upIdx θ₁ Γ l₁) Γ.up (θ₁.up Γ hU hF hfr l₁) := by
        obtain ⟨⟨_, hl', hlc⟩, hrest, -⟩ := Subst.up_data hc₁ hU hh hl₁
        exact Subst.coh_up hθ₁ hT hl' hlc hrest
      have hcoh₂ : Subst.Coh (Subst.upIdx θ₂ Γ l₂) Γ.up (θ₂.up Γ hU hF hfr l₂) := by
        obtain ⟨⟨_, hl', hlc⟩, hrest, -⟩ := Subst.up_data hc₂ hU hh hl₂
        exact Subst.coh_up hθ₂ hT hl' hlc hrest
      have ih' := ih (Subst.upIdx θ₁ Γ l₁) (Subst.upIdx θ₂ Γ l₂) Δ.up _ _ hok₁ hok₂ hcoh₁ hcoh₂ _
        hrel'
      exact (Proof.upStep hU hh' ih'.1, Proof.upStep hU hh' ih'.2)

/-- ⭐**Leibniz along `≡`, for substitutions**: two substitutions with provably `≡` entries send a
    formula to formulas that prove each other, both ways. -/
def Proof.substEqH {σ : Signature} (hO : ModalSys.Opt = true) : {Γ : Ctx} → {d : ℕ} →
    {ι₁ ι₂ : VarSymb → VarSymb} → (hΓ : Γ.SlotsFrom d) → (φ : WFF σ Γ d) →
    SubstEqHAt hO ι₁ ι₂ hΓ φ
  | Γ, _, ι₁, ι₂, _, .atom ρ => fun Δ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel =>
      have hv : ∀ u : Term σ Γ .Var .var,
          Proof σ Δ E (.eq (Term.subst ι₁ θ₁ hθ₁ hc₁ u) (Term.subst ι₂ θ₂ hθ₂ hc₂ u)) :=
        fun u => Proof.conv (eqH_Var hO _ _)
          (Proof.termCongH θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel.base u rfl)
      (Proof.relCongG θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hv ρ .nil,
        Proof.relCongG θ₂ θ₁ hθ₂ hθ₁ hc₂ hc₁ E (fun u => Proof.eq_symm_base (hv u)) ρ .nil)
  | Γ, _, ι₁, ι₂, _, .eq t s => fun Δ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel =>
      have hv : ∀ u : Term σ Γ .Var .var,
          Proof σ Δ E (.eq (Term.subst ι₁ θ₁ hθ₁ hc₁ u) (Term.subst ι₂ θ₂ hθ₂ hc₂ u)) :=
        fun u => Proof.conv (eqH_Var hO _ _)
          (Proof.termCongH θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel.base u rfl)
      (Proof.eq_trans_base (Proof.eq_symm_base (Proof.weak _ (hv t)))
          (Proof.eq_trans_base (Proof.lookup List.mem_cons_self) (Proof.weak _ (hv s))),
        Proof.eq_trans_base (Proof.weak _ (hv t))
          (Proof.eq_trans_base (Proof.lookup List.mem_cons_self)
            (Proof.eq_symm_base (Proof.weak _ (hv s)))))
  | _, _, _, _, _, .top => fun _ _ _ _ _ _ _ _ _ _ => (Proof.top_intro, Proof.top_intro)
  | _, _, _, _, _, .bot => fun _ _ _ _ _ _ _ _ _ _ =>
      (Proof.bot_elim _ (Proof.lookup List.mem_cons_self),
        Proof.bot_elim _ (Proof.lookup List.mem_cons_self))
  | _, _, _, _, hΓ, .and φ ψ => fun _ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel =>
      have ihφ := Proof.substEqH hO hΓ φ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
      have ihψ := Proof.substEqH hO hΓ ψ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
      (.and_intro
          (Proof.cut (Proof.ofSubset (List.sub_cons_cons _ _ _) ihφ.1)
            (.and_elim_l (Proof.lookup List.mem_cons_self)))
          (Proof.cut (Proof.ofSubset (List.sub_cons_cons _ _ _) ihψ.1)
            (.and_elim_r (Proof.lookup List.mem_cons_self))),
        .and_intro
          (Proof.cut (Proof.ofSubset (List.sub_cons_cons _ _ _) ihφ.2)
            (.and_elim_l (Proof.lookup List.mem_cons_self)))
          (Proof.cut (Proof.ofSubset (List.sub_cons_cons _ _ _) ihψ.2)
            (.and_elim_r (Proof.lookup List.mem_cons_self))))
  | _, _, _, _, hΓ, .or φ ψ => fun _ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel =>
      have ihφ := Proof.substEqH hO hΓ φ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
      have ihψ := Proof.substEqH hO hΓ ψ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
      (.or_elim (Proof.lookup List.mem_cons_self)
          (.or_intro_l _ (Proof.ofSubset (List.sub_cons_cons _ _ _) ihφ.1))
          (.or_intro_r _ (Proof.ofSubset (List.sub_cons_cons _ _ _) ihψ.1)),
        .or_elim (Proof.lookup List.mem_cons_self)
          (.or_intro_l _ (Proof.ofSubset (List.sub_cons_cons _ _ _) ihφ.2))
          (.or_intro_r _ (Proof.ofSubset (List.sub_cons_cons _ _ _) ihψ.2)))
  | _, _, _, _, hΓ, .imp φ ψ => fun _ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel =>
      have ihφ := Proof.substEqH hO hΓ φ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
      have ihψ := Proof.substEqH hO hΓ ψ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel
      have sub3 : ∀ {a b c : WFF σ _ 0} {l : List (WFF σ _ 0)},
          ∀ z ∈ a :: l, z ∈ a :: b :: c :: l :=
        fun z hz => (List.mem_cons.mp hz).elim (fun h => by subst h; exact List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (.imp_intro (Proof.cut (Proof.ofSubset sub3 ihψ.1)
          (.imp_elim (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
            (Proof.ofSubset (List.sub_cons_cons _ _ _) ihφ.2))),
        .imp_intro (Proof.cut (Proof.ofSubset sub3 ihψ.2)
          (.imp_elim (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
            (Proof.ofSubset (List.sub_cons_cons _ _ _) ihφ.1))))
  | _, d, _, _, hΓ, .all T ψ => fun Δ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel =>
      have hu : Δ.RootFresh (.free (Ctx.Presented.bound Δ)) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ih := Proof.substEqH hO (hΓ.insert T) ψ _ (θ₁.toFree d _ T hu.rf)
        (θ₂.toFree d _ T hu.rf) (Subst.ok_toFree hθ₁ T hu.rf) (Subst.ok_toFree hθ₂ T hu.rf)
        (Subst.coh_toFree hθ₁ hc₁ hΓ T hu.rf) (Subst.coh_toFree hθ₂ hc₂ hΓ T hu.rf)
        (E.map (WFF.weaken hu.rf T)) (Subst.EqRelHS.toFree hrel T hu.rf)
      have elim₁ := Proof.conv
        (WFF.instantiate_toFree θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots _ hu T Ctx.NoSlots.slots ψ)
        (Proof.all_elim T (Term.eta (.root (.free _)) T (Ctx.ref_insert_root Δ _ T))
          (Proof.lookup List.mem_cons_self))
      have elim₂ := Proof.conv
        (WFF.instantiate_toFree θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots _ hu T Ctx.NoSlots.slots ψ)
        (Proof.all_elim T (Term.eta (.root (.free _)) T (Ctx.ref_insert_root Δ _ T))
          (Proof.lookup List.mem_cons_self))
      (Proof.conv (congrArg (WFF.all T)
          (WFF.bindFree_toFree θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots _ hu T ψ))
          (Proof.all_intro _ T hu (Proof.cut (Proof.ofSubset (List.sub_cons_cons _ _ _) ih.1)
            elim₁)),
        Proof.conv (congrArg (WFF.all T)
          (WFF.bindFree_toFree θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots _ hu T ψ))
          (Proof.all_intro _ T hu (Proof.cut (Proof.ofSubset (List.sub_cons_cons _ _ _) ih.2)
            elim₂)))
  | _, d, _, _, hΓ, .ex T ψ => fun Δ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel =>
      have hu : Δ.RootFresh (.free (Ctx.Presented.bound Δ)) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ih := Proof.substEqH hO (hΓ.insert T) ψ _ (θ₁.toFree d _ T hu.rf)
        (θ₂.toFree d _ T hu.rf) (Subst.ok_toFree hθ₁ T hu.rf) (Subst.ok_toFree hθ₂ T hu.rf)
        (Subst.coh_toFree hθ₁ hc₁ hΓ T hu.rf) (Subst.coh_toFree hθ₂ hc₂ hΓ T hu.rf)
        (E.map (WFF.weaken hu.rf T)) (Subst.EqRelHS.toFree hrel T hu.rf)
      (Proof.ex_elim _ T hu
          (Proof.conv (congrArg (WFF.ex T)
            (WFF.bindFree_toFree θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots _ hu T ψ).symm)
            (Proof.lookup List.mem_cons_self))
          (Proof.ex_intro T (Term.eta (.root (.free _)) T (Ctx.ref_insert_root Δ _ T))
            (Proof.conv
              (WFF.instantiate_toFree θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots _ hu T Ctx.NoSlots.slots
                ψ).symm
              (Proof.ofSubset (List.sub_cons_cons _ _ _) ih.1))),
        Proof.ex_elim _ T hu
          (Proof.conv (congrArg (WFF.ex T)
            (WFF.bindFree_toFree θ₂ hθ₂ hc₂ hΓ Ctx.NoSlots.slots _ hu T ψ).symm)
            (Proof.lookup List.mem_cons_self))
          (Proof.ex_intro T (Term.eta (.root (.free _)) T (Ctx.ref_insert_root Δ _ T))
            (Proof.conv
              (WFF.instantiate_toFree θ₁ hθ₁ hc₁ hΓ Ctx.NoSlots.slots _ hu T Ctx.NoSlots.slots
                ψ).symm
              (Proof.ofSubset (List.sub_cons_cons _ _ _) ih.2))))
  | _, _, ι₁, ι₂, hΓ, .box ψ => fun Δ _ θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ E hrel =>
      have ih := Proof.substEqH hO hΓ.boxIn ψ _ θ₁.box θ₂.box (Subst.ok_box hθ₁) (Subst.ok_box hθ₂)
        (Subst.coh_box hθ₁ hc₁) (Subst.coh_box hθ₂ hc₂) (WFF.boxHyps E)
        (Subst.EqRelHS.box hrel)
      (Proof.dischargeAll (Proof.K_box ih.1)
          (Proof.boxedWithH E _ _ List.mem_cons_self fun _ h => List.mem_cons_of_mem _ h),
        Proof.dischargeAll (Proof.K_box ih.2)
          (Proof.boxedWithH E _ _ List.mem_cons_self fun _ h => List.mem_cons_of_mem _ h))
  | _, _, _, _, hΓ, .dia x hx ψ =>
      if hk : ModalSys.keepOpt = true then
        Proof.diaCaseHT hO hk hΓ x hx ψ (Proof.substEqH hO (hΓ.diaIn x) ψ)
      else
        Proof.diaCaseH hO (Bool.eq_false_iff.mpr hk) hΓ x hx ψ
          (Proof.substEqH hO (hΓ.diaIn x) ψ)
  | _, _, _, _, hΓ, .optx hO' .arrow y hy ψ =>
      Proof.optCaseH hO hΓ hO' y hy ψ (Proof.substEqH hO (hΓ.optIn y) ψ)
  | _, _, _, _, hΓ, .up hU hh ψ =>
      Proof.upCaseH hO hΓ hU hh ψ fun _ _ => Proof.substEqH hO (hΓ.up (hΓ.homes hU)) ψ
  | _, _, _, _, hΓ, .optx hO' .ident y hy ψ =>
      Proof.optCaseHT hO hΓ hO' y hy ψ (Proof.substEqH hO (hΓ.optInT y) ψ)
  | _, _, _, _, _, .here _ _ _ hO'' => fun _ _ _ _ _ _ _ _ _ _ =>
      absurd hO'' (by simp [hO])
  | _, _, _, _, _, .back hB _ _ _ => fun _ _ _ _ _ _ _ _ _ _ =>
      absurd hB (by simp [ModalSys.BStrong_false_of_opt hO])
  | _, _, _, _, _, .retS hB _ _ _ => fun _ _ _ _ _ _ _ _ _ _ =>
      absurd hB (by simp [ModalSys.BStrong_false_of_opt hO])
  | _, _, _, _, _, .retxS hB _ _ _ _ _ => fun _ _ _ _ _ _ _ _ _ _ =>
      absurd hB (by simp [ModalSys.BStrong_false_of_opt hO])
  | _, _, _, _, _, .link hV _ _ _ => fun _ _ _ _ _ _ _ _ _ _ =>
      absurd hV (by simp [ModalSys.Five_false_of_opt hO])
  | _, _, _, _, _, .linkx hV _ _ _ _ _ => fun _ _ _ _ _ _ _ _ _ _ =>
      absurd hV (by simp [ModalSys.Five_false_of_opt hO])

/-- ⭐**Leibniz along `≡`**: from `t ≡ s` and `φ[t]`, `φ[s]`, at every type, the two terms over
    possibly different witnesses. -/
def Proof.leibnizH {σ : Signature} (hO : ModalSys.Opt = true) {Γ : Ctx} [Γ.Presented]
    {Δ : List (WFF σ Γ 0)} (T : VarType) {a b : Ann T} {t : Term σ Γ T a} {s : Term σ Γ T b}
    {φ : WFF σ (Γ.insert (.bnd 0) T) 1} (hts : Proof σ Γ Δ (eqH hO T t s))
    (hφ : Proof σ Γ Δ (WFF.instantiate Ctx.NoSlots.slots t φ)) :
    Proof σ Γ Δ (WFF.instantiate Ctx.NoSlots.slots s φ) :=
  have hr : Γ.RootFresh (.bnd 0) := Ctx.NoSlots.slots.rootFresh le_rfl
  have hrel : Subst.EqRelH hO (eqHSat hO T t s) (Γ.insert (.bnd 0) T)
      (Subst.single (.bnd 0) (.tm t)) (Subst.single (.bnd 0) (.tm s)) :=
    Subst.eqRelH_of (fun v U _ hv => by
        by_cases hvr : v = .root (.bnd 0)
        · subst hvr
          have hTU : T = U := by simpa [Ctx.insert] using hv
          subst hTU
          rw [Subst.single_root, Subst.single_root]
          exact SubE.eqH_of_sat T t s fun _ hc => hc
        · rw [Subst.single_ne _ hvr, Subst.single_ne _ hvr]
          exact .same _)
      fun _ _ _ => .same _
  have key := Proof.substEqH hO (Ctx.NoSlots.slots.insert T) φ _ (Subst.single (.bnd 0) (.tm t))
    (Subst.single (.bnd 0) (.tm s)) (Subst.ok_single (Ctx.Le.refl Γ) rfl)
    (Subst.ok_single (Ctx.Le.refl Γ) rfl) (Subst.coh_single hr (Ctx.Le.refl Γ) rfl)
    (Subst.coh_single hr (Ctx.Le.refl Γ) rfl) _ ⟨hrel, HomeRel.of_home_eq fun _ => rfl⟩
  Proof.dischargeAll key.1 (.cons hφ (Proofs.cutOne (Proof.eqHSatProofs hO T t s) hts))

/-! ## Symmetry and transitivity -/

section EqHHoles

variable {σ : Signature} {Γ : Ctx} [Γ.NoSlots]

/-- Instantiating the slot leaves a weakened term of the outer context as it was. -/
theorem Term.subst_single_mono_slot {T U : VarType} {a : Ann T} (u : Term σ Γ T a) {b : Ann U}
    (t : Term σ Γ U b) :
    (⟨_, Term.subst (Subst.singleIdx (.bnd 0) (.tm u)) (Subst.single (.bnd 0) (.tm u))
        (Subst.ok_single (Ctx.Le.refl Γ) rfl)
        (Subst.coh_single (Ctx.NoSlots.slots.rootFresh le_rfl) (Ctx.Le.refl Γ) rfl)
        (Term.mono (Ctx.le_insert Ctx.NoSlots.slots.rf T) t)⟩ : Σ c, Term σ Γ U c) = ⟨b, t⟩ := by
  rw [Term.subst_mono, Term.subst_ren (Ctx.Le.refl Γ) _ _ _
    (fun v _ hv => Subst.single_at_ne (Ctx.NoSlots.ref_bnd0 hv)) t, Term.mono_refl]

/-- The hole on the left of `≡`. -/
abbrev eqHHoleL (hO : ModalSys.Opt = true) (T : VarType) {b : Ann T} (t : Term σ Γ T b) :
    WFF σ (Γ.insert (.bnd 0) T) 1 :=
  eqH hO T (Term.eta (.root (.bnd 0)) T (Ctx.ref_insert_root Γ _ T))
    (Term.mono (Ctx.le_insert Ctx.NoSlots.slots.rf T) t)

/-- The hole on the right of `≡`. -/
abbrev eqHHoleR (hO : ModalSys.Opt = true) (T : VarType) {b : Ann T} (t : Term σ Γ T b) :
    WFF σ (Γ.insert (.bnd 0) T) 1 :=
  eqH hO T (Term.mono (Ctx.le_insert Ctx.NoSlots.slots.rf T) t)
    (Term.eta (.root (.bnd 0)) T (Ctx.ref_insert_root Γ _ T))

theorem instantiate_eqHHoleL (hO : ModalSys.Opt = true) (T : VarType) {a b : Ann T}
    (u : Term σ Γ T a) (t : Term σ Γ T b) :
    WFF.instantiate Ctx.NoSlots.slots u (eqHHoleL hO T t) = (eqH hO T u t : WFF σ Γ 0) := by
  rw [WFF.instantiate, WFF.substRoot, WFF.subst_eqH]
  exact eqH_congr hO (Term.subst_eta_tm _ _ _ T _ _ u (Subst.single_root _ _))
    (Term.subst_single_mono_slot u t)

theorem instantiate_eqHHoleR (hO : ModalSys.Opt = true) (T : VarType) {a b : Ann T}
    (u : Term σ Γ T a) (t : Term σ Γ T b) :
    WFF.instantiate Ctx.NoSlots.slots u (eqHHoleR hO T t) = (eqH hO T t u : WFF σ Γ 0) := by
  rw [WFF.instantiate, WFF.substRoot, WFF.subst_eqH]
  exact eqH_congr hO (Term.subst_single_mono_slot u t)
    (Term.subst_eta_tm _ _ _ T _ _ u (Subst.single_root _ _))

end EqHHoles

/-- ⭐**Symmetry** of `≡`: Leibniz at `e ≡ t`, from `t ≡ t`. -/
def Proof.eqH_symm {σ : Signature} (hO : ModalSys.Opt = true) {Γ : Ctx} [Γ.Presented]
    {Δ : List (WFF σ Γ 0)} (T : VarType) {a b : Ann T} {t : Term σ Γ T a} {s : Term σ Γ T b}
    (h : Proof σ Γ Δ (eqH hO T t s)) : Proof σ Γ Δ (eqH hO T s t) :=
  Proof.conv (instantiate_eqHHoleL hO T s t)
    (Proof.leibnizH hO T h
      (Proof.conv (instantiate_eqHHoleL hO T t t).symm (Proof.eqH_refl hO T t)))

/-- ⭐**Transitivity** of `≡`: Leibniz at `t ≡ e`, from `t ≡ s` along `s ≡ r`. -/
def Proof.eqH_trans {σ : Signature} (hO : ModalSys.Opt = true) {Γ : Ctx} [Γ.Presented]
    {Δ : List (WFF σ Γ 0)} (T : VarType) {a b c : Ann T} {t : Term σ Γ T a}
    {s : Term σ Γ T b} {r : Term σ Γ T c} (h₁ : Proof σ Γ Δ (eqH hO T t s))
    (h₂ : Proof σ Γ Δ (eqH hO T s r)) : Proof σ Γ Δ (eqH hO T t r) :=
  Proof.conv (instantiate_eqHHoleR hO T r t)
    (Proof.leibnizH hO T h₂ (Proof.conv (instantiate_eqHHoleR hO T s t).symm h₁))

end V12M
