import QML.QML_v12m_GK

/-!
# QML v12m — substitution in GK

A substitution from a derivation's context into a presented context sends it to a derivation of
the substituted sequent **of the same height** (`GK.subst`), by the formula-level lemmas
`Proof.subst` uses: each rule goes to itself, eigenvariables renamed to the target's first fresh
name.  Weakening along a context inclusion is the identity renaming (`GK.monoCtx`).
-/

namespace V12M

variable [ModalSys] {σ : Signature}

/-- Substitution keeps an atom atomic. -/
theorem WFF.IsAtom.subst {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} {θ : Subst σ Δ}
    {hθ : Subst.Ok Γ θ} {hc : Subst.Coh ι Γ θ} {hΓ : Γ.SlotsFrom d} {hΔ : Δ.SlotsFrom d'}
    {P : WFF σ Γ d} (hP : P.IsAtom) : (WFF.subst ι θ hθ hc hΓ hΔ P).IsAtom := by
  cases P <;> first | exact trivial | exact hP.elim

/-! ## Substitution and the 4-copies -/

section Copies

variable {Γ Γ' : Ctx} [Γ.NoSlots] [Γ'.NoSlots] {ι : VarSymb → VarSymb} (θ : Subst σ Γ')
  [θ.NoOptVal] (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)

omit [θ.NoOptVal] in
/-- Substitution commutes with the boxed hypotheses' copies. -/
theorem subst_cp4 (Δ₁ : List (WFF σ Γ.boxIn 0)) :
    (cp4 Δ₁).map (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
      Ctx.NoSlots.slots) =
    cp4 (Δ₁.map (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
      Ctx.NoSlots.slots)) := by
  unfold cp4
  split
  · next hF =>
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun χ _ => ?_
    exact congrArg WFF.box (WFF.shift_subst (Ctx.shifts_boxIn_boxIn hF _)
      (Ctx.shifts_boxIn_boxIn hF Γ') θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) θ.box.box
      (Subst.ok_box (Subst.ok_box hθ)) (Subst.coh_box (Subst.ok_box hθ) (Subst.coh_box hθ hc))
      hΓ.boxIn hΓ.boxIn.boxIn Ctx.NoSlots.slots Ctx.NoSlots.slots
      (Subst.shiftCorr_box_box hF hθ) χ fun _ => Subst.shiftCorrW_box_box hF hθ).symm
  · rfl

/-- Substitution commutes with a conclusion's kept copy. -/
theorem subst_keepDia (hF : ModalSys.Four = true) (φ : WFF σ Γ 0) :
    (WFF.keepDia hF φ).map (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
      Ctx.NoSlots.slots) =
    WFF.keepDia hF (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ) := by
  cases φ
  case dia y hy θ' =>
    have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
    have hy' : ∃ X, Γ'.ref (ι y) = some (.VTypeDia X) :=
      hy.elim fun _ hY => SubE.ref_witness (Subst.okRef_at hθ hY) hw
    have hk₂ : ι (.step y .keep) = .step (ι y) .keep :=
      hy.elim fun _ hY => Subst.coh_keep_dia hθ hc hY
    have hwk : (θ.box.at (.step y .keep)).idxAlong [] = .step (ι y) .keep :=
      hy.elim fun _ hY => Subst.idx_box_keep_dia hF hθ hc hY
    change [WFF.subst ι θ.box _ _ _ _ (WFF.dia (.step y .keep) _ _)] =
      [WFF.dia (.step (ι y) .keep) _ _]
    rw [WFF.subst_dia θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
      Ctx.NoSlots.slots (Ctx.exists_keep_dia hF hy) _ hk₂ (Ctx.exists_keep_dia hF hy')
      (Subst.ok_dia (Subst.ok_box hθ) (Ctx.exists_keep_dia hF hy) hwk)
      (hk₂ ▸ Subst.coh_dia (Subst.ok_box hθ) (Subst.coh_box hθ hc)
        (Ctx.exists_keep_dia hF hy))
      Ctx.NoSlots.slots]
    congr 2
    exact (WFF.shift_subst (Ctx.shifts_diaIn_keep hF Γ y) (Ctx.shifts_diaIn_keep hF Γ' (ι y))
      (θ.dia y (ι y)) (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) _ _ _ (hΓ.diaIn y)
      Ctx.NoSlots.slots Ctx.NoSlots.slots Ctx.NoSlots.slots
      (Subst.shiftCorr_dia_keep hF hθ hy hw) θ' fun _ => Subst.shiftCorrW_dia_keep hF hθ y _).symm
  case optx hO' κ y' hy' φ' =>
    cases κ
    · rw [WFF.subst_optx_wit _ _ _ _ _ _ hO' y' hy' φ'
        (hy'.elim fun _ hX => Subst.NoOptVal.isWit hθ hO' hX)]
      rfl
    · rfl
  case up hU _ _ => up_off hU
  all_goals rfl

omit [Γ.NoSlots] in
/-- Substitution commutes with a conclusion's fold. -/
theorem subst_optDia (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false)
    (φ : WFF σ Γ 0) :
    (WFF.optDia hO hk φ).map (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
      Ctx.NoSlots.slots) =
    WFF.optDia hO hk (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ) := by
  cases φ
  case dia y hy θ' =>
    obtain ⟨X, hX⟩ := id hy
    have hw : (θ.at y).idxAlong [] = ι y := hc y _ hX [] (by up_free)
    obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ hX) hw
    have hwt : (θ.box.wit y).isWit = true := SubE.isWit_toWit hO hk (Subst.okRef_at hθ hX)
    change [WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn Ctx.NoSlots.slots
      (WFF.optx hO .arrow y _ _)] = [WFF.optx hO .arrow (ι y) _ _]
    rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ _ hwt]
    exact congrArg (fun χ => [WFF.optx hO .arrow (ι y) _ χ])
      (WFF.subst_diaOpt_mono θ hθ hc hO hk hX hw hY hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots θ')
  case optx hO' κ y' hy' φ' =>
    cases κ
    · rw [WFF.subst_optx_wit _ _ _ _ _ _ hO' y' hy' φ'
        (hy'.elim fun _ hX => Subst.NoOptVal.isWit hθ hO' hX)]
      rfl
    · rfl
  case up hU hh φ =>
    rcases WFF.subst_up_shape θ hθ hc hΓ Ctx.NoSlots.slots hU hh φ with ⟨_, _, e⟩ | e <;>
      rw [e] <;> rfl
  all_goals rfl

theorem subst_kp4 (L : List (WFF σ Γ 0)) :
    (kp4 L).map (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
      Ctx.NoSlots.slots) = kp4 (L.map (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots)) := by
  unfold kp4
  split
  · next hF =>
    rw [List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun φ _ => subst_keepDia θ hθ hc hΓ hF φ
  · next hF =>
    split
    · next hO =>
      rw [List.map_flatMap, List.flatMap_map]
      exact List.flatMap_congr fun φ _ => subst_optDia θ hθ hc hΓ hO
        (ModalSys.keepOpt_false_of_noFour (Bool.eq_false_iff.mpr hF)) φ
    · rfl

end Copies

/-- ⭐At level 0 the `◇_x` view's witnesses correspond to the identity view's possible objects
    (`diaT`'s premise along a substitution): `corrW_box_self`, weakened into the views. -/
theorem Subst.corrW_dia_optInT {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) {θ : Subst σ Δ} (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    {x : VarSymb} {X : VarType} (hx : Γ.ref x = some (.VTypeDia X)) {z : VarSymb}
    (hw : (θ.at x).idxAlong [] = z) {Y : VarType} (hz : Δ.ref z = some (.VTypeDia Y)) :
    Subst.CorrW (Γ.diaIn x) (Ctx.collapses_diaIn_optInT hT hO Δ hz) (θ.dia x z)
      (θ.optInT x z) :=
  Subst.CorrW.transfer (Ctx.le_boxIn_diaIn Δ z) (Ctx.le_optInT Δ z) (Subst.corrW_box_self hT hθ)
    (fun _ => rfl) (fun _ => rfl)
    (fun _ y _ hy => Subst.at_optInT_of hc (Ctx.witT_of hT hO hx) hw y _ (Ctx.boxIn_wit.mp hy).2.2)
    (fun k' h => absurd h (Nat.zero_ne_add_one k'))

namespace GK

/-- ⭐**Substitution**, height-preserving: a substitution from the context of a derivation into a
    presented context sends it to a derivation of the substituted sequent. -/
theorem subst {n : ℕ} {Γ : Ctx} {Δ Θ : List (WFF σ Γ 0)} (p : GK σ n Γ Δ Θ) :
    ∀ {Γ' : Ctx} [Γ'.Presented] {ι : VarSymb → VarSymb} (θ : Subst σ Γ') [θ.NoOptVal]
      (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0),
      GK σ n Γ' (Δ.map (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots))
        (Θ.map (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots)) := by
  induction p with
  | ax P hP h₁ h₂ =>
      intro Γ' _ ι θ _ hθ hc hΓ
      exact .ax _ hP.subst (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
  | botL h => intro Γ' _ ι θ _ hθ hc hΓ; exact .botL (List.mem_map_of_mem h)
  | topR h => intro Γ' _ ι θ _ hθ hc hΓ; exact .topR (List.mem_map_of_mem h)
  | andL h _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ; exact .andL (List.mem_map_of_mem h) (ih θ hθ hc hΓ)
  | andR h _ _ ih₁ ih₂ =>
      intro Γ' _ ι θ _ hθ hc hΓ
      exact .andR (List.mem_map_of_mem h) (ih₁ θ hθ hc hΓ) (ih₂ θ hθ hc hΓ)
  | orL h _ _ ih₁ ih₂ =>
      intro Γ' _ ι θ _ hθ hc hΓ
      exact .orL (List.mem_map_of_mem h) (ih₁ θ hθ hc hΓ) (ih₂ θ hθ hc hΓ)
  | orR h _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ; exact .orR (List.mem_map_of_mem h) (ih θ hθ hc hΓ)
  | impL h _ _ ih₁ ih₂ =>
      intro Γ' _ ι θ _ hθ hc hΓ
      exact .impL (List.mem_map_of_mem h) (ih₁ θ hθ hc hΓ) (ih₂ θ hθ hc hΓ)
  | impR h _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ; exact .impR (List.mem_map_of_mem h) (ih θ hθ hc hΓ)
  | allL T t h _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ
      have ih' := ih θ hθ hc hΓ
      rw [List.map_cons, WFF.subst_instantiate θ hθ hc hΓ Ctx.NoSlots.slots t] at ih'
      exact .allL T (Term.subst ι θ hθ hc t) (List.mem_map_of_mem h) ih'
  | exR T t h _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ
      have ih' := ih θ hθ hc hΓ
      rw [List.map_cons, WFF.subst_instantiate θ hθ hc hΓ Ctx.NoSlots.slots t] at ih'
      exact .exR T (Term.subst ι θ hθ hc t) (List.mem_map_of_mem h) ih'
  | @allR n Γ _ Δ Θ u T hu φ h _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hu' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ih' := ih (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) T)
        (θ.rename u _ T hu'.rf) (Subst.ok_rename hθ T hu'.rf)
        (Subst.coh_rename hθ hc hu T hu'.rf) (hΓ.insertFree u T)
      have hf : (_ ∘ WFF.weaken hu.rf T) =
          WFF.weaken hu'.rf T ∘ WFF.subst ι θ hθ hc hΓ hΓ' :=
        funext fun ψ => WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hu' T ψ
      rw [List.map_cons, List.map_map, List.map_map, hf, ← List.map_map, ← List.map_map] at ih'
      refine .allR _ T hu' ?_ ih'
      rw [← congrArg (WFF.all T) (WFF.subst_bindFree θ hθ hc hΓ hΓ' hu hu' T φ)]
      exact List.mem_map_of_mem h
  | @exL n Γ _ Δ Θ u T hu φ h _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hu' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ih' := ih (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) T)
        (θ.rename u _ T hu'.rf) (Subst.ok_rename hθ T hu'.rf)
        (Subst.coh_rename hθ hc hu T hu'.rf) (hΓ.insertFree u T)
      have hf : (_ ∘ WFF.weaken hu.rf T) =
          WFF.weaken hu'.rf T ∘ WFF.subst ι θ hθ hc hΓ hΓ' :=
        funext fun ψ => WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hu' T ψ
      rw [List.map_cons, List.map_map, List.map_map, hf, ← List.map_map, ← List.map_map] at ih'
      refine .exL _ T hu' ?_ ih'
      rw [← congrArg (WFF.ex T) (WFF.subst_bindFree θ hθ hc hΓ hΓ' hu hu' T φ)]
      exact List.mem_map_of_mem h
  | ref t _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ; exact .ref (Term.subst ι θ hθ hc t) (ih θ hθ hc hΓ)
  | repl hP t s h₁ h₂ _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ
      have ih' := ih θ hθ hc hΓ
      rw [List.map_cons, WFF.subst_instantiate θ hθ hc hΓ Ctx.NoSlots.slots s] at ih'
      refine .repl hP.subst (Term.subst ι θ hθ hc t) (Term.subst ι θ hθ hc s)
        (List.mem_map_of_mem h₁) ?_ ih'
      rw [← WFF.subst_instantiate θ hθ hc hΓ Ctx.NoSlots.slots t]
      exact List.mem_map_of_mem h₂
  | boxR h₁ h₂ h₃ _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ
      have ih' := ih θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
      rw [List.map_append, List.map_cons, subst_cp4 θ hθ hc hΓ, subst_kp4 θ hθ hc hΓ] at ih'
      refine .boxR (List.mem_map_of_mem h₁) ?_ (List.map_subset _ h₃) ih'
      intro χ hχ
      obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
      exact List.mem_map_of_mem (h₂ χ₀ hχ₀)
  | serial hD h₂ h₃ _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ
      have ih' := ih θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
      rw [List.map_append, subst_cp4 θ hθ hc hΓ, subst_kp4 θ hθ hc hΓ] at ih'
      refine .serial hD ?_ (List.map_subset _ h₃) ih'
      intro χ hχ
      obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
      exact List.mem_map_of_mem (h₂ χ₀ hχ₀)
  | @diaL n Γ _ Δ Θ x hx ψ Δ₁ Θ₁ L h₁ h₂ h₃ h₄ _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hwx : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      have ih' := ih (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
        (hΓ.diaIn x)
      have hf : (_ ∘ WFF.mono (Ctx.le_boxIn_diaIn Γ x)) =
          WFF.mono (Ctx.le_boxIn_diaIn Γ' (ι x)) ∘
            WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn Ctx.NoSlots.slots :=
        funext fun χ => WFF.subst_diaIn_mono θ hθ hc hx hw hΓ Ctx.NoSlots.slots
          Ctx.NoSlots.slots χ
      simp only [List.map_cons, List.map_append, List.map_map, hf] at ih'
      simp only [← List.map_map] at ih'
      rw [subst_cp4 θ hθ hc hΓ, subst_kp4 θ hθ hc hΓ, ← List.map_append] at ih'
      refine .diaL (ι x) hwx (List.mem_map_of_mem h₁) ?_ ?_ (List.map_subset _ h₄) ih'
      · intro χ hχ
        obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
        exact List.mem_map_of_mem (h₂ χ₀ hχ₀)
      · intro χ hχ
        obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
        exact List.mem_map_of_mem (h₃ χ₀ hχ₀)
  | @optL n Γ Δ Θ hO κ y hy ψ h _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ
      cases κ with
      | arrow =>
          have hwt : (θ.wit y).isWit = true := hy.elim fun _ hX => Subst.NoOptVal.isWit hθ hO hX
          have hwy : ∃ X, Γ'.wit (ι y) = some X :=
            hy.elim fun X hX => WitE.wit_of (hθ.wit hO y X hX) hwt
              (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free))
          have hθy := hy.elim fun X hX =>
            Subst.ok_optIn hθ hO hX (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)) hwt
          have hcy := hy.elim fun _ hX => Subst.coh_optIn hθ hc hO hX hwt
          have ih' := ih (θ.optIn y (ι y)) hθy hcy (hΓ.optIn y)
          have hf : (WFF.subst ι (θ.optIn y (ι y)) hθy hcy (hΓ.optIn y) Ctx.NoSlots.slots ∘
              WFF.mono (Ctx.le_optIn Γ y)) =
              WFF.mono (Ctx.le_optIn Γ' (ι y)) ∘ WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots :=
            funext fun χ => by
              obtain ⟨X, hX⟩ := hy
              exact WFF.subst_optIn_mono θ hθ hc hO hX hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots hwt
                χ
          simp only [List.map_cons, List.map_map] at ih'
          erw [hf] at ih'
          simp only [← List.map_map] at ih'
          have hm := List.mem_map_of_mem (f := WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots) h
          rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y hy ψ hwt] at hm
          exact .optL hO .arrow (ι y) hwy hm ih'
      | ident =>
          have hwy : ∃ X, Γ'.witT (ι y) = some X :=
            hy.elim fun X hX => by
              obtain ⟨hT, hO', hr⟩ := Ctx.witT_spec hX
              obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ hr) (hc y _ hr [] (by up_free))
              exact ⟨Y, Ctx.witT_of hT hO' hY⟩
          have hθy := hy.elim fun X hX =>
            Subst.ok_optInT hθ hX (hc y _ (Ctx.witT_spec hX).2.2 [] (by up_free))
          have hcy := hy.elim fun _ hX => Subst.coh_optInT hθ hc hX
          have ih' := ih (θ.optInT y (ι y)) hθy hcy (hΓ.optInT y)
          have hf : (WFF.subst ι (θ.optInT y (ι y)) hθy hcy (hΓ.optInT y) Ctx.NoSlots.slots ∘
              WFF.mono (Ctx.le_optInT Γ y)) =
              WFF.mono (Ctx.le_optInT Γ' (ι y)) ∘ WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots :=
            funext fun χ => by
              obtain ⟨X, hX⟩ := hy
              exact WFF.subst_optInT_mono θ hθ hc hX hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots χ
          simp only [List.map_cons, List.map_map] at ih'
          erw [hf] at ih'
          simp only [← List.map_map] at ih'
          exact .optL hO .ident (ι y) hwy (List.mem_map_of_mem h) ih'
  | @reopenR n Γ Δ Θ hO κ y hy χ h _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ
      have ih' := ih θ hθ hc hΓ
      rw [List.map_cons] at ih'
      cases κ with
      | arrow =>
          obtain ⟨X, hX, -⟩ := id hy
          have hwt : (θ.wit y).isWit = true := Subst.NoOptVal.isWit hθ hO hX
          refine .reopenR hO .arrow (ι y)
            (hy.elim fun X h => hc.openedTo hO y X (ι y) h.1 h.2
              (hc.wit hO y X h.1 [] (WitE.lands_nil hwt) (by up_free)) hwt) ?_ ih'
          have e := congrArg (WFF.optx hO .arrow (ι y)
              (WitE.wit_of (hθ.wit hO y X hX) hwt (hc.wit hO y X hX [] (WitE.lands_nil hwt)
                  (by up_free))))
            (WFF.subst_optIn_mono θ hθ hc hO hX hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots hwt χ)
          have hm := List.mem_map_of_mem (f := WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots) h
          rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ _ hwt] at hm
          exact e ▸ hm
      | ident =>
          refine .reopenR hO .ident (ι y)
            (hy.elim fun X h =>
              hc.openedToT y X (ι y) h.1 h.2 (hc y _ (Ctx.witT_spec h.1).2.2 []
                  (by up_free))) ?_ ih'
          obtain ⟨X, hX, -⟩ := id hy
          have e := congrArg (WFF.optx hO .ident (ι y)
              (by
                obtain ⟨hT, hO', hr⟩ := Ctx.witT_spec hX
                obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ hr) (hc y _ hr []
                    (by up_free))
                exact ⟨Y, Ctx.witT_of hT hO' hY⟩))
            (WFF.subst_optInT_mono θ hθ hc hX hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots χ)
          exact e ▸ List.mem_map_of_mem h
  | @TL n Γ _ Δ Θ hT φ h _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ
      have ih' := ih θ hθ hc hΓ
      rw [List.map_cons, ← WFF.collapse_subst (Ctx.collapses_boxIn_self hT _)
        (Ctx.collapses_boxIn_self hT Γ') θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) θ hθ hc
        hΓ.boxIn hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots (Subst.corr_box_self hT hθ) φ
        fun _ => Subst.corrW_box_self hT hθ] at ih'
      exact .TL hT (List.mem_map_of_mem h) ih'
  | @diaT n Γ _ Δ Θ hT hO x hx φ h _ ih =>
      intro Γ' _ ι θ _ hθ hc hΓ
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hwx : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      have ih' := ih θ hθ hc hΓ
      rw [List.map_cons] at ih'
      refine .diaT hT hO (ι x) hwx (List.mem_map_of_mem h) ?_
      obtain ⟨X, hX⟩ := id hx
      obtain ⟨Y, hY⟩ := id hwx
      have hxT : Γ.witT x = some X := Ctx.witT_of hT hO hX
      have e : WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (WFF.diaId hT hO x hx φ) =
          WFF.diaId hT hO (ι x) hwx (WFF.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw)
            (Subst.coh_dia hθ hc hx) (hΓ.diaIn x) Ctx.NoSlots.slots φ) :=
        congrArg (WFF.optx hO .ident (ι x) _) (WFF.collapse_subst
          (Ctx.collapses_diaIn_optInT hT hO Γ hX) (Ctx.collapses_diaIn_optInT hT hO Γ' hY)
          (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) (θ.optInT x (ι x))
          (Subst.ok_optInT hθ hxT hw) (Subst.coh_optInT hθ hc hxT) (hΓ.diaIn x) (hΓ.optInT x)
          Ctx.NoSlots.slots Ctx.NoSlots.slots (Subst.corr_dia_optInT hT hO hθ hc hX hw hY) φ
          fun _ => Subst.corrW_dia_optInT hT hO hθ hc hX hw hY).symm
      exact e ▸ ih'

/-- ⭐**Weakening along a context inclusion**, height-preserving, into a presented context. -/
theorem monoCtx {n : ℕ} {Γ Γ' : Ctx} [Γ'.Presented] {Δ Θ : List (WFF σ Γ 0)} (h : Γ.Le Γ')
    (p : GK σ n Γ Δ Θ) : GK σ n Γ' (Δ.map (WFF.mono h)) (Θ.map (WFF.mono h)) := by
  have hΓ : Γ.SlotsFrom 0 := (Ctx.NoSlots.slots (Γ := Γ')).of_le h
  have key : ∀ ψ : WFF σ Γ 0, WFF.subst id (Subst.idRen Γ') (Subst.ok_idRen.restrict h)
      (Subst.coh_idRen.restrict h) hΓ Ctx.NoSlots.slots ψ = WFF.mono h ψ :=
    fun ψ => WFF.subst_ren h _ _ _ hΓ _ (fun v _ _ => Subst.at_idRen v) ψ fun _ _ _ _ => rfl
  have := p.subst (Subst.idRen Γ') (Subst.ok_idRen.restrict h) (Subst.coh_idRen.restrict h) hΓ
  rwa [List.map_congr_left (l := Δ) fun ψ _ => key ψ,
    List.map_congr_left (l := Θ) fun ψ _ => key ψ] at this

end GK

end V12M
