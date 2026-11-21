import QML.QML_v12m_OGLift
import QML.QML_v12m_GPathW
import QML.QML_v12m_ReadRen

/-!
# QML v12m — the `◇⁰` model on the growing tree: `≡` in the theory is identity of denotations

Strong T's laws (`posRet_exists`, `necRet_exists`) need **faithfulness** (docs §12.58, 4d-B): `t ≡
s` in a world's theory gives equal denotations.  It must be syntactic, as M2's `faithO`: the model
cannot exist before its laws, and the truth lemma is about the model.

* `WFF.shift_eqH_diaT`: under T and 4 with `Opt`, `four_box`'s shift of `≡`'s `◇` body is the body
  of `≡` between the kept terms (`collapse_eqH_diaT`'s sibling).
* ⭐`og_eqH_edge`: `≡` between two possible terms at a world gives `≡` between their first edge's
  kept translations (`eTrKX`) at the child.
* `BWorld`'s membership helpers for presence along `≡` (M2's `mem_pres`, `mem_imp_or_l`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

/-- ⭐**`four_box`'s shift of `≡`'s `◇` body** (T and 4 with `Opt`): it is the body of `≡` between
    the kept terms `◇_{x.keep}(shift b)`. -/
theorem WFF.shift_eqH_diaT {σ : Signature} (hF : ModalSys.Four = true)
    (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = true) {Δ : Ctx} [Δ.NoSlots]
    {A : VarType} {x₁ x₂ : VarSymb} {a₁ a₂ : Ann A} (hx₁ : ∃ X, Δ.ref x₁ = some (.VTypeDia X))
    (hx₂ : ∃ X, Δ.ref x₂ = some (.VTypeDia X)) (b₁ : Term σ (Δ.diaIn x₁) A a₁)
    (b₂ : Term σ (Δ.diaIn x₂) A a₂) (W : WFF σ Δ.boxIn 0)
    (hW : (eqH hO (.VTypeDia A) (Term.diatm x₁ hx₁ b₁) (Term.diatm x₂ hx₂ b₂) : WFF σ Δ 0) =
      .box W) :
    (eqH hO (.VTypeDia A)
        (Term.diatm (.step x₁ .keep) (Ctx.exists_keep_dia hF hx₁)
          (Term.shift (Ctx.shifts_diaIn_keep hF Δ x₁) b₁))
        (Term.diatm (.step x₂ .keep) (Ctx.exists_keep_dia hF hx₂)
          (Term.shift (Ctx.shifts_diaIn_keep hF Δ x₂) b₂)) : WFF σ Δ.boxIn 0) =
      .box (WFF.shift (Ctx.shifts_boxIn_boxIn hF Δ) Ctx.NoSlots.slots W) := by
  rw [eqH_diaT hO hk hx₁ hx₂ b₁ b₂] at hW
  cases hW
  rw [eqH_diaT hO hk (Ctx.exists_keep_dia hF hx₁) (Ctx.exists_keep_dia hF hx₂)]
  obtain ⟨X, hX⟩ := Ctx.boxIn_witT_keep hk hx₁
  obtain ⟨X', hX'⟩ := Ctx.boxIn_witT_keep hk hx₂
  have H : Ctx.Shifts 0 ((Δ.boxIn.optInT (.step x₁ .keep)).optInT (.step x₂ .keep))
      ((Δ.boxIn.boxIn.optInT (.step (.step x₁ .keep) .keep)).optInT
        (.step (.step x₂ .keep) .keep)) :=
    ((Ctx.shifts_boxIn_boxIn hF Δ).optInT hX).optInT ((Ctx.le_optInT _ _).witT hX')
  have ht : Term.shift H (Term.mono (Ctx.le_optInT _ _)
        (Term.mono (Ctx.le_diaIn_optInT hk _ x₁) b₁)) =
      Term.mono (Ctx.le_optInT _ _) (Term.mono (Ctx.le_diaIn_optInT hk _ (.step x₁ .keep))
        (Term.shift (Ctx.shifts_diaIn_keep hF Δ x₁) b₁)) := by
    rw [Term.mono_mono, Term.mono_mono, Term.shift_mono (Ctx.shifts_diaIn_keep hF Δ x₁) H _
      ((Ctx.le_diaIn_optInT hk _ _).trans (Ctx.le_optInT _ _))]
  have hs : Term.shift H (Term.mono ((Ctx.le_optInT _ _).optInT _)
        (Term.mono (Ctx.le_diaIn_optInT hk _ x₂) b₂)) =
      Term.mono ((Ctx.le_optInT _ _).optInT _)
        (Term.mono (Ctx.le_diaIn_optInT hk _ (.step x₂ .keep))
          (Term.shift (Ctx.shifts_diaIn_keep hF Δ x₂) b₂)) := by
    rw [Term.mono_mono, Term.mono_mono, Term.shift_mono (Ctx.shifts_diaIn_keep hF Δ x₂) H _
      ((Ctx.le_diaIn_optInT hk _ _).trans ((Ctx.le_optInT _ _).optInT _))]
  change WFF.box (WFF.imp (WFF.or _ _) (WFF.optx hO .ident _ _ (WFF.optx hO .ident _ _
    (eqH hO A _ _)))) = WFF.box (WFF.imp (WFF.or _ _) (WFF.optx hO .ident _ _
      (WFF.optx hO .ident _ _ (WFF.shift H _ (eqH hO A _ _)))))
  rw [WFF.shift_eqH hO H _ A, ht, hs]
  rfl

namespace BArrow

namespace BWorld

variable {σ : Signature}

theorem mem_imp_or_l (w : BWorld σ) (j : ℕ) {φ ψ χ : WFF σ (w.ctx j) 0}
    (h : .imp (.or φ ψ) χ ∈ w.M j) (hφ : φ ∈ w.M j) : χ ∈ w.M j :=
  mem_of_provable (Δ := [_, _])
    (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ
      · exact h
      · rw [List.mem_singleton.mp hψ]
        exact hφ)
    ⟨.imp_elim (Proof.lookup List.mem_cons_self)
      (.or_intro_l _ (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

/-- Presence passes along `≡`, as membership, both ways (M2's `mem_pres`). -/
theorem mem_pres (hO : ModalSys.Opt = true) (w : BWorld σ) (j : ℕ) (κ : WitKind)
    {z z' : VarSymb}
    {hz : ∃ Z, (w.ctx j).witK κ z = some Z} {hz' : ∃ Z, (w.ctx j).witK κ z' = some Z}
    {hz'' : ∃ Z, ((w.ctx j).optInK κ z).witK κ z' = some Z}
    {φ : WFF σ (((w.ctx j).optInK κ z).optInK κ z') 0}
    (h : .imp (.or (.optx hO κ z hz .top) (.optx hO κ z' hz' .top))
        (.optx hO κ z hz (.optx hO κ z' hz'' φ)) ∈ w.M j) :
    .optx hO κ z hz .top ∈ w.M j ↔ .optx hO κ z' hz' .top ∈ w.M j := by
  have hmem : ∀ θ : WFF σ (w.ctx j) 0, θ ∈ w.M j →
      ∀ ψ ∈ [.imp (.or (.optx hO κ z hz .top) (.optx hO κ z' hz' .top))
        (.optx hO κ z hz (.optx hO κ z' hz'' φ)), θ], ψ ∈ w.M j :=
    fun θ hθ ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ
      · exact h
      · rw [List.mem_singleton.mp hψ]
        exact hθ
  exact ⟨fun hp => mem_of_provable (hmem _ hp) ⟨Proof.witEqK_pres hO κ hz hz' hz'' φ⟩,
    fun hp => mem_of_provable (hmem _ hp) ⟨Proof.witEqK_pres' hO κ hz hz' hz'' φ⟩⟩

end BWorld

end BArrow

variable [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable {hM₀ : Theory.IsMCS M₀}

/-- ⭐**`≡` between possible terms passes along an edge, kept**: from `◇_x b₁ ≡ ◇_{x'} b₂` at a
    world, `◇_{wit x}(eTrKX b₁) ≡ ◇_{wit x'}(eTrKX b₂)` at its child: `four_box` on `≡`'s `□`
    form, the shift read as the kept terms' `≡` (`WFF.shift_eqH_diaT`), then the edge's transfer
    (`gltr`, `WFF.subst_eqH`). -/
theorem og_eqH_edge (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = true) (s : GW hF M₀)
    (c : ℕ) (hb : GBorn hF M₀ (c :: s.1)) (i : ℕ) {A : VarType} {a₁ a₂ : Ann A}
    {x x' : VarSymb} (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    (hx' : ∃ X, (ctxOfE (glat s i)).ref x' = some (.VTypeDia X))
    (b₁ : Term σ ((ctxOfE (glat s i)).kView (some x)) A a₁)
    (b₂ : Term σ ((ctxOfE (glat s i)).kView (some x')) A a₂)
    (hm : (eqH hO (.VTypeDia A) (Term.diatm x hx b₁) (Term.diatm x' hx' b₂) :
      WFF σ (ctxOfE (glat s i)) 0) ∈ (gw hM₀ s).M i) :
    (eqH hO (.VTypeDia A)
        (Term.diatm (wit (stepW s c hb) x) (wit_ref hM₀ hb i hx) (eTrKX hM₀ s c hb i x hx b₁).2)
        (Term.diatm (wit (stepW s c hb) x') (wit_ref hM₀ hb i hx')
          (eTrKX hM₀ s c hb i x' hx' b₂).2) :
      WFF σ (ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i))) 0) ∈
      (gw hM₀ (stepW s c hb)).M (glstg s (stepW s c hb) i) := by
  obtain ⟨W, hW⟩ : ∃ W, (eqH hO (.VTypeDia A) (Term.diatm x hx b₁) (Term.diatm x' hx' b₂) :
      WFF σ (ctxOfE (glat s i)) 0) = .box W := ⟨_, eqH_diaT hO hk hx hx' b₁ b₂⟩
  rw [hW] at hm
  have h4 := BWorld.mem_of_provable (w := gw hM₀ s) (Δ := [.box W])
    (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hm)
    ⟨Proof.four_box hF (Proof.lookup List.mem_cons_self)⟩
  rw [← WFF.shift_eqH_diaT hF hO hk hx hx' b₁ b₂ W hW] at h4
  have hc := gltr hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i _ h4
  rw [WFF.subst_eqH hO] at hc
  exact hc

/-! ## Lemmas moved down from the model's files -/

variable {hT : ModalSys.T = true} {hO : ModalSys.Opt = true}

omit [ModalSys.NoArrowWit] [Countable σ.FuncSyms] [Countable σ.RelSyms] in
/-- `optNameT`'s sentence weakened (M2's `nameSent_mono`). -/
theorem og_nameSent_mono {Γ Γ' : Ctx} (h : Γ.Le Γ') {x : VarSymb} {A : VarType}
    (hx : Γ.ref x = some (.VTypeDia A)) {a : Ann A} (t : Term σ Γ A a) :
    WFF.mono h (TCanon.nameSent hT hO hx t) = TCanon.nameSent hT hO (h.ref hx) (Term.mono h t) := by
  change WFF.optx hO .ident x _ (WFF.mono (h.optInK .ident x) (eqH hO A _ _)) =
    WFF.optx hO .ident x _ (eqH hO A (Term.eta (.step x .at) A _)
      (Term.mono (Ctx.le_optInT Γ' x) (Term.mono h t)))
  rw [eqH_mono, Term.mono_eta, Term.mono_mono, Term.mono_mono]

theorem ogden_var_cls {s : GW hF M₀} {i : ℕ} :
    ∀ (t : Term σ (ctxOfE (glat s i)) .Var .var),
      ogden hT hO hM₀ s i (Ctx.Le.refl _) t = (ogw hM₀ s).cls i t
  | .var _ _ => rfl
  | .func f => by
      change (ogw hM₀ s).cls i (Term.mono (Ctx.Le.refl _) (.func f)) = _
      rw [Term.mono_refl]

/-! ## Along a path, `≡` translated -/

/-- ⭐**A path's translation commutes with `≡`.** -/
theorem pTrW_eqH (hO : ModalSys.Opt = true) : ∀ (s t : GW hF M₀) (P : List ℕ)
    (h : t.1 = nodeOf s.1 P) (hP : PathOk P) (i : ℕ) {A : VarType} {a b : Ann A}
    (u : Term σ ((ctxOfE (glat s i)).kView none) A a)
    (v : Term σ ((ctxOfE (glat s i)).kView none) A b),
    pTrW hM₀ s t P h hP i (eqH hO A u v) =
      eqH hO A (pTr hM₀ s t P h hP i u).2 (pTr hM₀ s t P h hP i v).2
  | _, _, [], _, _, _, A, _, _, u, v => by
      change WFF.mono _ (WFF.collapse _ _ (eqH hO A u v)) = _
      rw [WFF.collapse_eqH, eqH_mono]
      rfl
  | _, _, [_], _, _, _, _, _, _, _, _ => WFF.subst_eqH hO _ _ _ _ _ _ _ _
  | s, t, c :: c' :: P, h, _, i, A, _, _, u, v => by
      change pTrW hM₀ _ t (c' :: P) h _ _ (WFF.subst _ _ _ _ _ _
        (WFF.shift _ _ (eqH hO A u v))) = _
      rw [WFF.shift_eqH, WFF.subst_eqH]
      exact pTrW_eqH hO _ t (c' :: P) h _ _ _ _

/-! ## `≡` at a `◇` type, at the world's own arrow -/

/-- The `◇` body of `≡`, read at the world itself (`T_box`, `WFF.collapse_eqH_diaT`): the
    identity witnesses' equality. -/
theorem og_witEq_self (hT : ModalSys.T = true) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = true) (s : GW hF M₀) (i : ℕ) {A : VarType} {a₁ a₂ : Ann A}
    {x x' : VarSymb} (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    (hx' : ∃ X, (ctxOfE (glat s i)).ref x' = some (.VTypeDia X))
    (b₁ : Term σ ((ctxOfE (glat s i)).diaIn x) A a₁)
    (b₂ : Term σ ((ctxOfE (glat s i)).diaIn x') A a₂)
    (hm : (eqH hO (.VTypeDia A) (Term.diatm x hx b₁) (Term.diatm x' hx' b₂) :
      WFF σ (ctxOfE (glat s i)) 0) ∈ (gw hM₀ s).M i) :
    witEqK hO .ident A (hx.imp fun _ h => Ctx.witT_of hT hO h)
        (hx'.imp fun _ h => Ctx.witT_of hT hO h)
        (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx) b₁)
        (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx') b₂) ∈ (gw hM₀ s).M i := by
  obtain ⟨W, hW⟩ : ∃ W, (eqH hO (.VTypeDia A) (Term.diatm x hx b₁) (Term.diatm x' hx' b₂) :
      WFF σ (ctxOfE (glat s i)) 0) = .box W := ⟨_, eqH_diaT hO hk hx hx' b₁ b₂⟩
  rw [hW] at hm
  have hc := BWorld.mem_of_provable (w := gw hM₀ s) (Δ := [.box W])
    (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hm)
    ⟨Proof.T_box hT (Proof.lookup List.mem_cons_self)⟩
  rw [WFF.collapse_eqH_diaT hT hO hk hx hx' b₁ b₂ _ _ W hW] at hc
  exact hc

/-- `≡` between possible terms, raised to a later stage. -/
theorem og_eqH_lift (hO : ModalSys.Opt = true) (s : GW hF M₀) {i j : ℕ} (hij : i ≤ j)
    {A : VarType} {a₁ a₂ : Ann A} {x x' : VarSymb}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    (hx' : ∃ X, (ctxOfE (glat s i)).ref x' = some (.VTypeDia X))
    (b₁ : Term σ ((ctxOfE (glat s i)).diaIn x) A a₁)
    (b₂ : Term σ ((ctxOfE (glat s i)).diaIn x') A a₂)
    (hm : (eqH hO (.VTypeDia A) (Term.diatm x hx b₁) (Term.diatm x' hx' b₂) :
      WFF σ (ctxOfE (glat s i)) 0) ∈ (gw hM₀ s).M i) :
    (eqH hO (.VTypeDia A)
        (Term.diatm x (hx.imp fun _ h => ((gw hM₀ s).le hij).ref h)
          (Term.mono (((gw hM₀ s).le hij).diaIn x) b₁))
        (Term.diatm x' (hx'.imp fun _ h => ((gw hM₀ s).le hij).ref h)
          (Term.mono (((gw hM₀ s).le hij).diaIn x') b₂)) :
      WFF σ (ctxOfE (glat s j)) 0) ∈ (gw hM₀ s).M j := by
  have := (BWorld.mem_lift (w := gw hM₀ s) hij).mp hm
  rw [eqH_mono] at this
  exact this

/-- ⭐**`≡` at a `◇` type, at the world's own arrow** (M2's `hself`, `hcont`): the two possible
    terms are identity-present together, and their contents there, read at the names, have equal
    denotations — given faithfulness at the content type. -/
theorem ogfaith_dia_self (hT : ModalSys.T = true) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = true) (s : GW hF M₀) {A : VarType}
    (IH : ∀ (j : ℕ) {a b : Ann A} (t : Term σ (ctxOfE (glat s j)) A a)
      (u : Term σ (ctxOfE (glat s j)) A b), (eqH hO A t u : WFF σ _ 0) ∈ (gw hM₀ s).M j →
        ogden hT hO hM₀ s j (Ctx.Le.refl _) t = ogden hT hO hM₀ s j (Ctx.Le.refl _) u)
    (i : ℕ) {a₁ a₂ : Ann A} {x x' : VarSymb}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    (hx' : ∃ X, (ctxOfE (glat s i)).ref x' = some (.VTypeDia X))
    (b₁ : Term σ ((ctxOfE (glat s i)).kView (some x)) A a₁)
    (b₂ : Term σ ((ctxOfE (glat s i)).kView (some x')) A a₂)
    (hm : (eqH hO (.VTypeDia A) (Term.diatm x hx b₁) (Term.diatm x' hx' b₂) :
      WFF σ (ctxOfE (glat s i)) 0) ∈ (gw hM₀ s).M i) :
    (OGMem hT hO hM₀ s s [] rfl x ↔ OGMem hT hO hM₀ s s [] rfl x') ∧
      ∀ (hs : OGMem hT hO hM₀ s s [] rfl x) (hs' : OGMem hT hO hM₀ s s [] rfl x'),
        ogden hT hO hM₀ s _ (Ctx.Le.refl _) (ogContent hs hx b₁).2 =
          ogden hT hO hM₀ s _ (Ctx.Le.refl _) (ogContent hs' hx' b₂).2 := by
  obtain ⟨X, hX⟩ := hx
  obtain ⟨X', hX'⟩ := hx'
  refine ⟨⟨fun hp => ?_, fun hp => ?_⟩, fun hs hs' => ?_⟩
  -- presence passes along `≡`, at a stage past both
  · obtain ⟨j, Y, hyj, hpj⟩ := hp
    have hmK := og_eqH_lift (hM₀ := hM₀) hO s (le_max_left i j) ⟨X, hX⟩ ⟨X', hX'⟩ b₁ b₂ hm
    have hcK := og_witEq_self (hM₀ := hM₀) hT hO hk s (max i j) _ _ _ _ hmK
    have hpK := BWorld.idPresent_lift (w := gw hM₀ s) (le_max_right i j) hyj hpj
    exact ⟨max i j, X', ((gw hM₀ s).le (le_max_left i j)).ref hX',
      (BWorld.mem_pres hO (gw hM₀ s) (max i j) .ident hcK).mp hpK⟩
  · obtain ⟨j, Y, hyj, hpj⟩ := hp
    have hmK := og_eqH_lift (hM₀ := hM₀) hO s (le_max_left i j) ⟨X, hX⟩ ⟨X', hX'⟩ b₁ b₂ hm
    have hcK := og_witEq_self (hM₀ := hM₀) hT hO hk s (max i j) _ _ _ _ hmK
    have hpK := BWorld.idPresent_lift (w := gw hM₀ s) (le_max_right i j) hyj hpj
    exact ⟨max i j, X, ((gw hM₀ s).le (le_max_left i j)).ref hX,
      (BWorld.mem_pres hO (gw hM₀ s) (max i j) .ident hcK).mpr hpK⟩
  -- the contents, read at the names, at a stage past everything
  · set d := hs.name with hd
    set d' := hs'.name with hd'
    have hk₁ : max i d.i₀ ≤ max (max i d.i₀) (max i d'.i₀) := le_max_left _ _
    have hk₂ : max i d'.i₀ ≤ max (max i d.i₀) (max i d'.i₀) := le_max_right _ _
    set K := max (max i d.i₀) (max i d'.i₀)
    have hiK : i ≤ K := (le_max_left _ _).trans hk₁
    have hj₁ : d.i₀ ≤ K := (le_max_right _ _).trans hk₁
    have hj₂ : d'.i₀ ≤ K := (le_max_right _ _).trans hk₂
    set c₁ : Term σ ((ctxOfE (glat s K)).diaIn x) A a₁ :=
      Term.mono (((gw hM₀ s).le hiK).diaIn x) b₁ with hc₁
    set c₂ : Term σ ((ctxOfE (glat s K)).diaIn x') A a₂ :=
      Term.mono (((gw hM₀ s).le hiK).diaIn x') b₂ with hc₂
    -- each side at stage `K`
    have hL : ogden hT hO hM₀ s _ (Ctx.Le.refl _) (ogContent hs ⟨X, hX⟩ b₁).2 =
        ogden hT hO hM₀ s K (Ctx.Le.refl _) (d.readAt hj₁ c₁).2 := by
      refine (ogden_congr _ s _ K (Ctx.Le.refl _) ((gw hM₀ s).le hk₁)).trans ?_
      refine (ogden_mono ((gw hM₀ s).le hk₁) _ s K (Ctx.Le.refl _)).symm.trans ?_
      unfold ogContent
      rw [BWorld.IdName.readAt_mono d (le_max_right _ _) hj₁ hk₁]
      have e : ∀ t, t = c₁ → ogden hT hO hM₀ s K (Ctx.Le.refl _) (d.readAt hj₁ t).2 =
          ogden hT hO hM₀ s K (Ctx.Le.refl _) (d.readAt hj₁ c₁).2 := fun t h => h ▸ rfl
      exact e _ (by simp only [pTrXK]; rw [Term.mono_mono, Term.mono_mono])
    have hR : ogden hT hO hM₀ s _ (Ctx.Le.refl _) (ogContent hs' ⟨X', hX'⟩ b₂).2 =
        ogden hT hO hM₀ s K (Ctx.Le.refl _) (d'.readAt hj₂ c₂).2 := by
      refine (ogden_congr _ s _ K (Ctx.Le.refl _) ((gw hM₀ s).le hk₂)).trans ?_
      refine (ogden_mono ((gw hM₀ s).le hk₂) _ s K (Ctx.Le.refl _)).symm.trans ?_
      unfold ogContent
      rw [BWorld.IdName.readAt_mono d' (le_max_right _ _) hj₂ hk₂]
      have e : ∀ t, t = c₂ → ogden hT hO hM₀ s K (Ctx.Le.refl _) (d'.readAt hj₂ t).2 =
          ogden hT hO hM₀ s K (Ctx.Le.refl _) (d'.readAt hj₂ c₂).2 := fun t h => h ▸ rfl
      exact e _ (by simp only [pTrXK]; rw [Term.mono_mono, Term.mono_mono])
    rw [hL, hR]
    refine IH K _ _ ?_
    -- the names' sentences, and the two identity views
    haveI : (ctxOfE (glat s K)).Presented := (gw hM₀ s).pres K
    have hfree := ctxOfE_noTopAt (glat s K)
    have hcf : (ctxOfE (glat s K)).RootFresh (.free (glat s K).length) := ctxOfE_fresh le_rfl
    have hmK := og_eqH_lift (hM₀ := hM₀) hO s hiK ⟨X, hX⟩ ⟨X', hX'⟩ b₁ b₂ hm
    have hcK := og_witEq_self (hM₀ := hM₀) hT hO hk s K _ _ c₁ c₂ hmK
    have hn₁ : TCanon.nameSent hT hO (d.decl hj₁)
        (Term.eta (σ := σ) (.root (.free d.c)) d.A (d.declName hj₁)) ∈ (gw hM₀ s).M K := by
      have := (BWorld.mem_lift (w := gw hM₀ s) hj₁).mp d.nameSent_mem
      rw [og_nameSent_mono, Term.mono_eta] at this
      exact this
    have hn₂ : TCanon.nameSent hT hO (d'.decl hj₂)
        (Term.eta (σ := σ) (.root (.free d'.c)) d'.A (d'.declName hj₂)) ∈ (gw hM₀ s).M K := by
      have := (BWorld.mem_lift (w := gw hM₀ s) hj₂).mp d'.nameSent_mem
      rw [og_nameSent_mono, Term.mono_eta] at this
      exact this
    have hS₁ := BWorld.mem_of_provable (w := gw hM₀ s) (Δ := [_])
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hn₁)
      ⟨TCanon.selfEq hT hO hfree (d.decl hj₁) hcf (d.declName hj₁)
        (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ ⟨_, d.decl hj₁⟩) c₁)⟩
    have hS₂ := BWorld.mem_of_provable (w := gw hM₀ s) (Δ := [_])
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hn₂)
      ⟨TCanon.selfEq hT hO hfree (d'.decl hj₂) hcf (d'.declName hj₂)
        (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ ⟨_, d'.decl hj₂⟩) c₂)⟩
    have hpK := BWorld.mem_of_provable (w := gw hM₀ s) (Δ := [_])
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hS₁)
      ⟨Proof.K_opt hO .ident x ⟨_, Ctx.witT_of hT hO (d.decl hj₁)⟩ (Δ₁ := []) (Δ₂ := [])
        (φ := .top) .top_intro⟩
    have h₂ := BWorld.mem_imp_or_l (gw hM₀ s) K hcK hpK
    exact BWorld.mem_of_provable (w := gw hM₀ s) (Δ := [_, _, _])
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hψ
        · exact h₂
        rcases List.mem_cons.mp hψ with rfl | hψ
        · exact hS₁
        · rw [List.mem_singleton.mp hψ]
          exact hS₂)
      ⟨TCanon.selfCombine hO _ _ _ _ _ _ _⟩

/-- Reading at a name respects equal bodies. -/
theorem og_readAt_congr {t : GW hF M₀} {y : VarSymb} (d : BWorld.IdName hT hO (ogw hM₀ t) y)
    {j : ℕ} (hj : d.i₀ ≤ j) {B : VarType} {b : Ann B}
    {u v : Term σ ((ctxOfE (glat t j)).diaIn y) B b} (e : u = v) :
    ogden hT hO hM₀ t j (Ctx.Le.refl _) (d.readAt hj u).2 =
      ogden hT hO hM₀ t j (Ctx.Le.refl _) (d.readAt hj v).2 := by
  subst e
  rfl

/-- ⭐**`≡` at a `◇` type, along a path** (docs §12.58, 4d-B): the two possible terms' extents
    agree at the path's end, and so do their contents there.  By induction on the path: along an
    edge `≡` passes to the first edge's kept translations (`og_eqH_edge`), at the end it is read at
    the world itself (`ogfaith_dia_self`). -/
theorem ogfaith_dia_path (hT : ModalSys.T = true) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = true) {A : VarType}
    (IH : ∀ (s : GW hF M₀) (j : ℕ) {a b : Ann A} (t : Term σ (ctxOfE (glat s j)) A a)
      (u : Term σ (ctxOfE (glat s j)) A b), (eqH hO A t u : WFF σ _ 0) ∈ (gw hM₀ s).M j →
        ogden hT hO hM₀ s j (Ctx.Le.refl _) t = ogden hT hO hM₀ s j (Ctx.Le.refl _) u) :
    ∀ (P : List ℕ) (s t' : GW hF M₀) (h : t'.1 = nodeOf s.1 P) (i : ℕ) {a₁ a₂ : Ann A}
      {x x' : VarSymb} (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
      (hx' : ∃ X, (ctxOfE (glat s i)).ref x' = some (.VTypeDia X))
      (b₁ : Term σ ((ctxOfE (glat s i)).kView (some x)) A a₁)
      (b₂ : Term σ ((ctxOfE (glat s i)).kView (some x')) A a₂),
      (eqH hO (.VTypeDia A) (Term.diatm x hx b₁) (Term.diatm x' hx' b₂) :
        WFF σ (ctxOfE (glat s i)) 0) ∈ (gw hM₀ s).M i →
      (OGMem hT hO hM₀ s t' P h x ↔ OGMem hT hO hM₀ s t' P h x') ∧
        ∀ (hm : OGMem hT hO hM₀ s t' P h x) (hm' : OGMem hT hO hM₀ s t' P h x'),
          ogden hT hO hM₀ t' _ (Ctx.Le.refl _) (ogContent hm hx b₁).2 =
            ogden hT hO hM₀ t' _ (Ctx.Le.refl _) (ogContent hm' hx' b₂).2
  | [], s, t', h, i, _, _, _, _, hx, hx', b₁, b₂, hm => by
      obtain rfl : s = t' := (gw_eq h).symm
      exact ogfaith_dia_self hT hO hk s (IH s) i hx hx' b₁ b₂ hm
  | [c], s, ⟨v, hv⟩, h, i, _, _, _, _, hx, hx', b₁, b₂, hm => by
      change v = c :: s.1 at h
      subst h
      have E := og_eqH_edge (hM₀ := hM₀) hO hk s c hv i hx hx' b₁ b₂ hm
      have H := ogfaith_dia_path hT hO hk IH [] (stepW s c hv) (stepW s c hv) rfl _ _ _ _ _ E
      refine ⟨H.1, fun hm₁ hm₂ => ?_⟩
      refine (og_readAt_congr _ _ ?_).trans ((H.2 hm₁ hm₂).trans (og_readAt_congr _ _ ?_))
      · exact (Term.mono_mono _ _ _).symm
      · exact Term.mono_mono _ _ _
  | c :: c' :: Q, s, t', h, i, _, _, _, _, hx, hx', b₁, b₂, hm => by
      have E := og_eqH_edge (hM₀ := hM₀) hO hk s c (born_step h) i hx hx' b₁ b₂ hm
      exact ogfaith_dia_path hT hO hk IH (c' :: Q) (stepW s c (born_step h)) t' h _ _ _ _ _ E

/-- ⭐**Faithfulness: `≡` in the theory is identity of denotations**, at every world of the growing
    tree and every type (T and 4 with `Opt`; M2's `faithO` along paths). -/
theorem ogfaith (hT : ModalSys.T = true) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = true) :
    ∀ (A : VarType) {a b : Ann A} (s : GW hF M₀) (i : ℕ) (t : Term σ (ctxOfE (glat s i)) A a)
      (u : Term σ (ctxOfE (glat s i)) A b), (eqH hO A t u : WFF σ _ 0) ∈ (gw hM₀ s).M i →
        ogden hT hO hM₀ s i (Ctx.Le.refl _) t = ogden hT hO hM₀ s i (Ctx.Le.refl _) u
  | .Var, .var, .var, s, i, t, u, hm => by
      rw [eqH_Var] at hm
      rw [ogden_var_cls, ogden_var_cls]
      refine (BWorld.cls_eq_iff le_rfl le_rfl).mpr ?_
      simpa only [BWorld.liftT, Term.mono_refl] using hm
  | .VTypeOne, .one, .one, _, _, .unit, .unit, _ => rfl
  | .VTypeProd A B, .prod _ _, .prod _ _, s, i, .pair t₁ t₂, .pair u₁ u₂, hm => by
      have h := ((gw hM₀ s).mcs i).and_mem_iff.mp hm
      exact Prod.ext (ogfaith hT hO hk A s i t₁ u₁ h.1) (ogfaith hT hO hk B s i t₂ u₂ h.2)
  | .VTypeBox A, .box _, .box _, s, i, .boxtm t, .boxtm u, hm => by
      funext a
      obtain ⟨t', ⟨hR⟩⟩ := a
      rw [ogden_boxtm_path (Ctx.Le.refl _) t t' hR (pathOf hR) (pathOf_eq hR) (pathOf_ok hR),
        ogden_boxtm_path (Ctx.Le.refl _) u t' hR (pathOf hR) (pathOf_eq hR) (pathOf_ok hR),
        Term.mono_refl, Term.mono_refl]
      have hc := box_mem_path hM₀ s t' (pathOf hR) (pathOf_eq hR) (pathOf_ok hR) i
        (eqH hO A t u) hm
      rw [pTrW_eqH hO] at hc
      exact ogfaith hT hO hk A t' _ _ _ hc
  | .VTypeDia A, .dia x _, .dia x' _, s, i, .diatm _ hx t, .diatm _ hx' u, hm => by
      have hm' : (eqH hO (.VTypeDia A)
          (Term.diatm x hx (Term.mono ((Ctx.Le.refl _).diaIn x) t))
          (Term.diatm x' hx' (Term.mono ((Ctx.Le.refl _).diaIn x') u)) :
            WFF σ (ctxOfE (glat s i)) 0) ∈ (gw hM₀ s).M i := by
        rw [Term.mono_refl, Term.mono_refl]
        exact hm
      have IHA : ∀ (s : GW hF M₀) (j : ℕ) {a b : Ann A} (t : Term σ (ctxOfE (glat s j)) A a)
          (u : Term σ (ctxOfE (glat s j)) A b), (eqH hO A t u : WFF σ _ 0) ∈ (gw hM₀ s).M j →
            ogden hT hO hM₀ s j (Ctx.Le.refl _) t = ogden hT hO hM₀ s j (Ctx.Le.refl _) u :=
        fun s j _ _ t u h => ogfaith hT hO hk A s j t u h
      refine og_pos_ext_E (Set.ext fun ⟨t', ⟨hR⟩⟩ => ?_) (fun ⟨t', ⟨hR⟩⟩ h₁ h₂ => ?_)
      · rw [ogden_diatm_mem _ x hx t t' hR (pathOf hR) (pathOf_eq hR),
          ogden_diatm_mem _ x' hx' u t' hR (pathOf hR) (pathOf_eq hR)]
        exact (ogfaith_dia_path hT hO hk IHA (pathOf hR) s t' (pathOf_eq hR) i hx hx' _ _ hm').1
      · rw [ogden_diatm_cont _ x hx t t' hR (pathOf hR) (pathOf_eq hR) h₁,
          ogden_diatm_cont _ x' hx' u t' hR (pathOf hR) (pathOf_eq hR) h₂]
        exact (ogfaith_dia_path hT hO hk IHA (pathOf hR) s t' (pathOf_eq hR) i hx hx' _ _
          hm').2 _ _

end GArrow

end V12M
