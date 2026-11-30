import QML.QML_v12m_WitRead

/-!
# QML v12m — the case split over several witnesses

A root realised along an edge brings one witness per possible component (docs §12.57, step 3 (C),
"(C2)").  `WFF.split Γ W ψ` reads `ψ` at every witness of the list `W`, absent or present with a
fresh name, by recursion on `W`:

  `split [] ψ = ψ`,  `split ((y, Y) :: W) ψ = split W ψ[⊥/y] ∨ ∃e. split W ψ[e/y]`

(the name `e` a fresh free variable bound by `bindFree`; the witness facts of `Proof.witSplit`
dropped).  ⭐`Proof.split`: `ψ ⊢ split Γ W ψ`.
-/

namespace V12M

variable [ModalSys] {σ : Signature}

/-- A witness's content stays free of other declarations when a fresh root is declared. -/
theorem Ctx.ContentFree.insert {Γ : Ctx} {y : VarSymb} (h : Γ.ContentFree y) {c : ℕ}
    (hc : Γ.RootFresh (.free c)) {X : VarType} (hy : Γ.wit y = some X) (Y : VarType) :
    (Γ.insert (.free c) Y).ContentFree y := by
  have hyc : y.rt ≠ .free c := fun e => by rw [hc.wit y e] at hy; cases hy
  intro w hw p q he
  by_cases hwc : w.rt = .free c
  · have e := congrArg VarSymb.rt he
    rw [VarSymb.ext_rt, VarSymb.ext_rt, hwc] at e
    exact hyc e.symm
  · rcases hw with ⟨T, hT⟩ | hw
    · rw [Ctx.ref_insert_ne Y hwc] at hT
      exact h w (.inl ⟨T, hT⟩) p q he
    · exact h w (.inr ⟨hw.1.imp fun _ h => Ctx.insert_wit_some h, hw.2⟩) p q he

/-- The witnesses of a list, each with its content free of other declarations. -/
def Ctx.WitsOK (Γ : Ctx) (W : List (VarSymb × VarType)) : Prop :=
  ∀ yY ∈ W, Γ.wit yY.1 = some yY.2 ∧ Γ.ContentFree yY.1

theorem Ctx.WitsOK.tail {Γ : Ctx} {yY : VarSymb × VarType} {W : List (VarSymb × VarType)}
    (h : Γ.WitsOK (yY :: W)) : Γ.WitsOK W := fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem Ctx.WitsOK.insert {Γ : Ctx} {W : List (VarSymb × VarType)} (h : Γ.WitsOK W) {c : ℕ}
    (hc : Γ.RootFresh (.free c)) (Y : VarType) : (Γ.insert (.free c) Y).WitsOK W :=
  fun z hz => ⟨(Ctx.le_insert hc.rf Y).wit _ _ (h z hz).1,
    (h z hz).2.insert hc (h z hz).1 Y⟩

/-- ⭐**The case split over a list of witnesses.** -/
noncomputable def WFF.split : (Γ : Ctx) → [Γ.Presented] → (W : List (VarSymb × VarType)) →
    Γ.WitsOK W → WFF σ Γ 0 → WFF σ Γ 0
  | _, _, [], _, ψ => ψ
  | Γ, _, (y, Y) :: W, hW, ψ =>
      have hc : Γ.RootFresh (.free (Ctx.Presented.bound Γ)) := Ctx.Presented.fresh_bound _ le_rfl
      haveI : (Γ.insert (.free (Ctx.Presented.bound Γ)) Y).Presented :=
        Ctx.Presented.insertFree inferInstance _ hc Y
      (WFF.split Γ W hW.tail (WFF.atAbsent (hW (y, Y) List.mem_cons_self).1
        (hW (y, Y) List.mem_cons_self).2 ψ)).or
        (.ex Y (WFF.bindFree _ hc Ctx.NoSlots.slots Y
          (WFF.split _ W (hW.tail.insert hc Y) (WFF.atVal hc (hW (y, Y) List.mem_cons_self).1
            (hW (y, Y) List.mem_cons_self).2 ψ))))

/-- ⭐**Every formula gives its case split.** -/
noncomputable def Proof.split : (Γ : Ctx) → [Γ.Presented] → (hO : ModalSys.Opt = true) →
    (W : List (VarSymb × VarType)) → (hW : Γ.WitsOK W) → (ψ : WFF σ Γ 0) →
    Proof σ Γ [ψ] (WFF.split Γ W hW ψ)
  | _, _, _, [], _, ψ => Proof.ax ψ
  | Γ, _, hO, (y, Y) :: W, hW, ψ => by
      have hc : Γ.RootFresh (.free (Ctx.Presented.bound Γ)) :=
        Ctx.Presented.fresh_bound _ le_rfl
      letI : (Γ.insert (.free (Ctx.Presented.bound Γ)) Y).Presented :=
        Ctx.Presented.insertFree inferInstance _ hc Y
      have hy := (hW (y, Y) List.mem_cons_self).1
      have hcf := (hW (y, Y) List.mem_cons_self).2
      have k := Proof.witSplit hO hy hcf hc ψ
      refine Proof.cut (.or_elim (Proof.lookup List.mem_cons_self) ?_ ?_) k
      · -- absent
        refine .or_intro_l _ (Proof.cut (Proof.ofSubset (fun _ h => ?_)
          (Proof.split Γ hO W hW.tail _)) (.and_elim_r (Proof.lookup List.mem_cons_self)))
        rw [List.mem_singleton.mp h]
        exact List.mem_cons_self
      · -- present: open the name, split at it, close it again
        refine .or_intro_r _ (.ex_elim _ Y hc (Proof.lookup List.mem_cons_self) ?_)
        refine .ex_intro Y (Term.freeEta _ Y) ?_
        rw [WFF.instantiate_eta_openFree _ hc Ctx.NoSlots.slots, WFF.openFree_bindFree]
        refine Proof.cut (Proof.ofSubset (fun _ h => ?_)
          (Proof.split _ hO W (hW.tail.insert hc Y) _))
          (.and_elim_r (Proof.lookup List.mem_cons_self))
        rw [List.mem_singleton.mp h]
        exact List.mem_cons_self

/-! ## The split does not depend on its witnesses' entries -/

/-- Agreeing levels, weakened alike, agree. -/
theorem Subst.simLv_mono {G H H' : Ctx} (hle : H.Le H') :
    ∀ {a b : Option (SubstLevel σ H)}, Subst.SimLv G a b →
      Subst.SimLv G (a.map (·.mono hle)) (b.map (·.mono hle))
  | none, none, _ => trivial
  | some l, some l', h => by
      refine ⟨fun v T hv => ?_, fun hO y X hy => (h.2 hO y X hy).mono hle⟩
      have e : ∀ m : SubstLevel σ H, (m.mono hle).toSubstA.at v = (m.toSubstA.at v).mono hle :=
        fun m => (congrFun (Subst.at_congr (θ := (m.mono hle).toSubstA)
          (θ' := m.toSubstA.mono hle) rfl) v).trans (Subst.at_mono _ _ v)
      change SubE.Sim T ((l.mono hle).toSubstA.at v) ((l'.mono hle).toSubstA.at v)
      rw [e, e]
      exact (h.1 v T hv).mono hle
  | none, some _, h => (h : False).elim
  | some _, none, h => (h : False).elim

/-- ⭐**Agreeing homes, weakened alike, agree.** -/
theorem Subst.simHomesC_monoC : (G H : Ctx) → {o' : Option Ctx} → (hi : Ctx.HomeIncl H o') →
    (st st' : SubstStack σ (some H)) → Subst.SimHomesC G st st' →
    Subst.SimHomesC G (SubstStack.monoC H hi st) (SubstStack.monoC H hi st')
  | G, _, none, _, _, _, _ => by rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> trivial
  | ⟨_, _, _, _, none, _⟩, ⟨_, _, _, _, hH, _⟩, some ⟨_, _, _, _, hH', _⟩, _, _, _, h => by
      rcases hH with _ | _ <;> rcases hH' with _ | _ <;> exact Subst.simLv_mono _ h
  | ⟨_, _, _, _, some _, _⟩, ⟨_, _, _, _, none, _⟩, some ⟨_, _, _, _, hH', _⟩, _, _, _, h => by
      rcases hH' with _ | _ <;> exact ⟨Subst.simLv_mono _ h.1, fun _ => Subst.simHomesC_refl _ _⟩
  | ⟨_, _, _, _, some _, _⟩, ⟨_, _, _, _, some _, _⟩, some ⟨_, _, _, _, none, _⟩, hi, _, _, _ =>
      (Ctx.HomeIncl.none_false _ (Ctx.HomeIncl.some_iff.mp hi).2.2.2).elim
  | ⟨_, _, _, _, some G₀, _⟩, ⟨_, _, _, _, some H₀, _⟩, some ⟨_, _, _, _, some _, _⟩, hi, st, st',
      h =>
      ⟨Subst.simLv_mono _ h.1, fun hs => Subst.simHomesC_monoC G₀ H₀
        (Ctx.HomeIncl.some_iff.mp hi).2.2.2 st.rest st'.rest
        (h.2 (by simpa [SubstStack.monoC] using hs))⟩
termination_by structural G => G

/-- Substitutions with agreeing homes, weakened alike, have agreeing homes. -/
theorem Subst.SimHomes.mono {Γ Δ Δ' : Ctx} {θ θ' : Subst σ Δ} (h : Subst.SimHomes Γ θ θ')
    (hle : Δ.Le Δ') : Subst.SimHomes Γ (θ.mono hle) (θ'.mono hle) := by
  intro hU
  have h' := h hU
  revert h'
  rcases Δ with ⟨_, _, _, _, _ | H, _⟩
  · cases Γ.home with
    | none => intro _; trivial
    | some G => intro _; exact Subst.simHomesC_refl G _
  · cases Γ.home with
    | none => intro _; trivial
    | some G => intro h'; exact Subst.simHomesC_monoC G H (hle.home hU).2 _ _ h'

/-- Substitutions with agreeing homes over a source agree over a smaller one. -/
theorem Subst.SimHomes.restrict {Γ Γ' Δ : Ctx} {θ θ' : Subst σ Δ} (h : Subst.SimHomes Γ' θ θ')
    (hle : Γ.Le Γ') : Subst.SimHomes Γ θ θ' := by
  intro hU
  have h' := h hU
  have hr := hle.home hU
  replace hr := hr.incl
  revert h' hr
  cases Γ.home with
  | none => intro _ _; trivial
  | some G =>
      cases Γ'.home with
      | none => intro _ hr; exact (Ctx.HomeIncl.none_false _ hr).elim
      | some G' => intro h' hr; exact Subst.simHomesC_restrict G G' hr _ _ h'

/-- Two substitutions agree **off `S`**: at every address, at every witness outside `S`, and at
    their homes (`⇑`). -/
def Subst.SimOff {Δ : Ctx} (Γ : Ctx) (S : Set VarSymb) (θ θ' : Subst σ Δ) : Prop :=
  Subst.SimT Γ θ θ' ∧
    (ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → y ∉ S → WitE.Sim X (θ.wit y) (θ'.wit y)) ∧
    Subst.SimHomes Γ θ θ'

/-- ⭐**`χ` does not depend on the witness entries in `S`**: substitutions agreeing off `S` give
    the same instance. -/
def WFF.Indep {Γ : Ctx} (S : Set VarSymb) (χ : WFF σ Γ 0) : Prop :=
  ∀ (Δ : Ctx) [Δ.Presented] (ι ι' : VarSymb → VarSymb) (θ θ' : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hθ' : Subst.Ok Γ θ') (hc : Subst.Coh ι Γ θ) (hc' : Subst.Coh ι' Γ θ')
    (hΓ : Γ.SlotsFrom 0), Subst.SimOff Γ S θ θ' →
    WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots χ = WFF.subst ι' θ' hθ' hc' hΓ Ctx.NoSlots.slots χ

theorem WFF.indep_empty {Γ : Ctx} (χ : WFF σ Γ 0) : χ.Indep ∅ :=
  fun _ _ _ _ θ θ' _ _ _ _ _ hs =>
    WFF.subst_congr θ θ' _ _ _ _ _ _ ⟨hs.1, fun hO y X hy => hs.2.1 hO y X hy (fun h => h)⟩ χ
      hs.2.2

theorem WFF.Indep.anti {Γ : Ctx} {S S' : Set VarSymb} {χ : WFF σ Γ 0} (h : χ.Indep S')
    (hS : S ⊆ S') : χ.Indep S :=
  fun Δ _ ι ι' θ θ' hθ hθ' hc hc' hΓ hs =>
    h Δ ι ι' θ θ' hθ hθ' hc hc' hΓ
      ⟨hs.1, fun hO y X hy hy' => hs.2.1 hO y X hy fun h => hy' (hS h), hs.2.2⟩

theorem WFF.Indep.or {Γ : Ctx} {S : Set VarSymb} {χ₁ χ₂ : WFF σ Γ 0} (h₁ : χ₁.Indep S)
    (h₂ : χ₂.Indep S) : (χ₁.or χ₂).Indep S := by
  intro Δ _ ι ι' θ θ' hθ hθ' hc hc' hΓ hs
  simp only [WFF.subst]
  rw [h₁ Δ ι ι' θ θ' hθ hθ' hc hc' hΓ hs, h₂ Δ ι ι' θ θ' hθ hθ' hc hc' hΓ hs]

theorem Subst.SimOff.restrict {Δ : Ctx} {Γ Γ' : Ctx} {S : Set VarSymb} {θ θ' : Subst σ Δ}
    (h : Subst.SimOff Γ' S θ θ') (hle : Γ.Le Γ') : Subst.SimOff Γ S θ θ' :=
  ⟨fun v T hv => h.1 v T (hle.ref hv), fun hO y X hy hyS => h.2.1 hO y X (hle.wit y X hy) hyS,
    h.2.2.restrict hle⟩

theorem Subst.SimOff.updWit {Δ : Ctx} {Γ : Ctx} {S : Set VarSymb} {θ θ' : Subst σ Δ}
    {y : VarSymb} (h : Subst.SimOff Γ (insert y S) θ θ') {a a' : WitE σ Δ}
    (ha : ∀ X, Γ.wit y = some X → WitE.Sim X a a') :
    Subst.SimOff Γ S (θ.updWit y a) (θ'.updWit y a') := by
  refine ⟨fun v T hv => ?_, fun hO y' X hy' hyS => ?_, h.2.2⟩
  · rw [Subst.at_updWit, Subst.at_updWit]
    exact h.1 v T hv
  · by_cases e : y' = y
    · subst e
      rw [Subst.updWit_wit_self, Subst.updWit_wit_self]
      exact ha X hy'
    · rw [Subst.updWit_wit_ne _ _ e, Subst.updWit_wit_ne _ _ e]
      exact h.2.1 hO y' X hy' fun hm => (Set.mem_insert_iff.mp hm).elim e hyS

theorem Subst.SimOff.rename {Δ : Ctx} {Γ : Ctx} {S : Set VarSymb} {θ θ' : Subst σ Δ}
    (h : Subst.SimOff Γ S θ θ') {u u' : ℕ} (T : VarType)
    (hu' : Δ.RootFresh (.free u')) :
    Subst.SimOff (Γ.insert (.free u) T) S (θ.rename u u' T hu') (θ'.rename u u' T hu') := by
  refine ⟨Subst.simT_of fun v U hl hv => ?_, fun hO y X hy hyS => ?_,
    fun hU => h.2.2.mono (Ctx.le_insert hu' T) hU⟩
  · by_cases hvr : v = .root (.free u)
    · subst hvr
      change SubE.Sim U (((θ.mono _).set _ _) _) (((θ'.mono _).set _ _) _)
      rw [Subst.set_root, Subst.set_root]
      exact .refl _
    · change SubE.Sim U (((θ.mono _).set _ _) v) (((θ'.mono _).set _ _) v)
      rw [Subst.set_ne _ _ hvr, Subst.set_ne _ _ hvr]
      have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
      have e := h.1 v U ((Ctx.ref_nonproj Γ hl).trans hv')
      rw [Subst.at_nonproj θ hl, Subst.at_nonproj θ' hl] at e
      exact e.mono _
  · exact (h.2.1 hO y X (Ctx.insert_wit_some hy) hyS).mono _

theorem WFF.Indep.ex_bindFree {Γ : Ctx} [Γ.NoSlots] {S : Set VarSymb} {u : ℕ}
    (hu : Γ.RootFresh (.free u)) {T : VarType} {φ : WFF σ (Γ.insert (.free u) T) 0}
    (h : φ.Indep S) : (WFF.ex T (WFF.bindFree u hu Ctx.NoSlots.slots T φ)).Indep S := by
  intro Δ _ ι ι' θ θ' hθ hθ' hc hc' hΓ hs
  have hu' : Δ.RootFresh (.free (Ctx.Presented.bound Δ)) := Ctx.Presented.fresh_bound _ le_rfl
  haveI : (Δ.insert (.free (Ctx.Presented.bound Δ)) T).Presented :=
    Ctx.Presented.insertFree inferInstance _ hu' T
  simp only [WFF.subst]
  rw [WFF.subst_bindFree θ hθ hc hΓ Ctx.NoSlots.slots hu hu' T φ,
    WFF.subst_bindFree θ' hθ' hc' hΓ Ctx.NoSlots.slots hu hu' T φ]
  exact congrArg (fun χ => WFF.ex T (WFF.bindFree _ hu' Ctx.NoSlots.slots T χ))
    (h _ _ _ _ _ _ _ _ _ _ (hs.rename T hu'.rf))

theorem WFF.Indep.atAbsent {Γ : Ctx} [Γ.Presented] {S : Set VarSymb} {y : VarSymb}
    {X : VarType} (hy : Γ.wit y = some X) (hcf : Γ.ContentFree y) {χ : WFF σ Γ 0}
    (h : χ.Indep S) : (WFF.atAbsent hy hcf χ).Indep (insert y S) := by
  intro Δ _ ι ι' θ θ' hθ hθ' hc hc' hΓ hs
  unfold WFF.atAbsent
  rw [WFF.subst_setWit_comp (Ctx.Le.refl Γ) θ hθ hc hy hcf
      (fun _ hw => Ctx.landsFree_of_contentFree hcf hw) (e := .absent) trivial rfl,
    WFF.subst_setWit_comp (Ctx.Le.refl Γ) θ' hθ' hc' hy hcf
      (fun _ hw => Ctx.landsFree_of_contentFree hcf hw) (e := .absent) trivial rfl]
  exact h _ _ _ _ _ _ _ _ _ _ (hs.updWit fun _ _ => .refl _)

theorem WFF.Indep.atVal {Γ : Ctx} [Γ.Presented] {S : Set VarSymb} {c : ℕ}
    (hc : Γ.RootFresh (.free c)) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (hcf : Γ.ContentFree y) {χ : WFF σ Γ 0} (h : χ.Indep S) :
    (WFF.atVal hc hy hcf χ).Indep (insert y S) := by
  intro Δ _ ι ι' θ θ' hθ hθ' hc₁ hc₁' hΓ hs
  unfold WFF.atVal
  rw [WFF.subst_setWit_comp (Ctx.le_insert hc.rf X) θ hθ hc₁ hy hcf
      (fun _ hw => Ctx.landsFree_of_contentFree hcf hw) (e := .val (Term.freeEta c X)) rfl rfl
      Ctx.NoSlots.slots,
    WFF.subst_setWit_comp (Ctx.le_insert hc.rf X) θ' hθ' hc₁' hy hcf
      (fun _ hw => Ctx.landsFree_of_contentFree hcf hw) (e := .val (Term.freeEta c X)) rfl rfl
      Ctx.NoSlots.slots]
  refine h _ _ _ _ _ _ _ _ _ _ ((hs.restrict (Ctx.le_insert hc.rf X)).updWit fun _ _ => ?_)
  change WitE.Sim _ (.val (Term.subst _ θ hθ hc₁ _)) (.val (Term.subst _ θ' hθ' hc₁' _))
  rw [WitE.val_eq_of_sig (Term.subst_congr θ θ' hθ hθ' hc₁ hc₁' hs.1 (Term.freeEta c X))]
  exact .refl _

/-- The witnesses of a list. -/
def witSet (W : List (VarSymb × VarType)) : Set VarSymb := {y | ∃ Y, (y, Y) ∈ W}

omit [ModalSys] in
theorem witSet_cons (y : VarSymb) (Y : VarType) (W : List (VarSymb × VarType)) (S : Set VarSymb) :
    S ∪ witSet ((y, Y) :: W) = (insert y S) ∪ witSet W := by
  ext v
  simp only [witSet, Set.mem_union, Set.mem_insert_iff, Set.mem_setOf_eq, List.mem_cons,
    Prod.mk.injEq]
  constructor
  · rintro (h | ⟨Z, ⟨rfl, rfl⟩ | h⟩)
    · exact .inl (.inr h)
    · exact .inl (.inl rfl)
    · exact .inr ⟨Z, h⟩
  · rintro ((rfl | h) | ⟨Z, h⟩)
    · exact .inr ⟨Y, .inl ⟨rfl, rfl⟩⟩
    · exact .inl h
    · exact .inr ⟨Z, .inr h⟩

/-- ⭐**The split does not depend on its witnesses' entries.** -/
theorem WFF.Indep.split : (Γ : Ctx) → [Γ.Presented] → (W : List (VarSymb × VarType)) →
    (hW : Γ.WitsOK W) → (S : Set VarSymb) → (χ : WFF σ Γ 0) → χ.Indep S →
    (WFF.split Γ W hW χ).Indep (S ∪ witSet W)
  | _, _, [], _, S, χ, h => by
      have e : S ∪ witSet ([] : List (VarSymb × VarType)) = S := by
        ext v
        simp [witSet]
      rw [e]
      exact h
  | Γ, _, (y, Y) :: W, hW, S, χ, h => by
      have hc : Γ.RootFresh (.free (Ctx.Presented.bound Γ)) :=
        Ctx.Presented.fresh_bound _ le_rfl
      letI : (Γ.insert (.free (Ctx.Presented.bound Γ)) Y).Presented :=
        Ctx.Presented.insertFree inferInstance _ hc Y
      have hy := (hW (y, Y) List.mem_cons_self).1
      have hcf := (hW (y, Y) List.mem_cons_self).2
      rw [witSet_cons]
      exact (WFF.Indep.split Γ W hW.tail _ _ (h.atAbsent hy hcf)).or
        (WFF.Indep.ex_bindFree hc (WFF.Indep.split _ W (hW.tail.insert hc Y) _ _
          (h.atVal hc hy hcf)))

end V12M
