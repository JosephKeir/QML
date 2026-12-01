import QML.QML_v12m_GKNCut
import QML.QML_v12m_GKNToND

/-!
# QML v12m — natural deduction into `GKN`, directly (4e)

⭐`GKN.ofProofAt`: an ND proof gives a `GKN` derivation at any node of any tree, along any
substitution into the node's context (docs §12.60, "ND→GKN for 4 with `◇⁰` on paper").  The
route ND → GK → GKN (`GKN.ofProof` in `QML_v12m_GKNEmbed`) needs 4 off; this one does not, so
it covers 4 with `◇⁰`.  Stated at every node, a modal rule's premise is the induction hypothesis
at a new child, and weak 4 is the path rules at depth 1.

* ⭐`GKN.ident`: `φ ⇒ φ` at any node (axioms give it only for atoms).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

/-- ⭐**The systems of the translation**: GK's (`ModalSys.GKBase`) without its clauses that `Opt`
    excludes 4 and that strong T and strong D are off, so 4 comes with `◇⁰` and strong T and D
    with `GKN.exist` (docs §12.63); T still needs `Opt` (`TNeedsOpt`).  With `KeepOff`: K, KD,
    KT, KDT, K4 and KD4, each with `◇⁰` either way, with strong D and (with T) strong T. -/
class ModalSys.GKNBase [ModalSys] : Prop extends ModalSys.TNeedsOpt where
  noB : ModalSys.B = false
  noBStrong : ModalSys.BStrong = false
  noBStrongW : ModalSys.BStrongW = false
  noFourStrong : ModalSys.FourStrong = false
  noFourStrongW : ModalSys.FourStrongW = false
  noFive : ModalSys.Five = false
  noFiveStrong : ModalSys.FiveStrong = false

instance ModalSys.GKNBase.ofGKBase [ModalSys.GKBase] : ModalSys.GKNBase where
  tOpt := ModalSys.GKBase.tOpt
  noB := ModalSys.GKBase.noB
  noBStrong := ModalSys.GKBase.noBStrong
  noBStrongW := ModalSys.GKBase.noBStrongW
  noFourStrong := ModalSys.GKBase.noFourStrong
  noFourStrongW := ModalSys.GKBase.noFourStrongW
  noFive := ModalSys.GKBase.noFive
  noFiveStrong := ModalSys.GKBase.noFiveStrong

instance ModalSys.GKNBase.toNoBO [ModalSys.GKNBase] : ModalSys.NoBO :=
  ⟨ModalSys.GKNBase.noB⟩

variable [ModalSys.KeepOff] [ModalSys.GKNBase]

namespace GKN

variable {σ : Signature} {Γ₀ : Ctx}

/-! ## Identity -/

theorem ident_aux [ModalSys.UpOff] [Γ₀.Presented] : ∀ (w : ℕ) {D : Tree}, D.OK Γ₀ → ∀ {τ : Lab}
    (φ : WFF σ (D.ctxAt Γ₀ τ) 0) {Δ Θ : Seq σ Γ₀ D}, φ.weight < w →
    ⟨τ, φ⟩ ∈ Δ → ⟨τ, φ⟩ ∈ Θ → ∃ n, GKN σ Γ₀ n D Δ Θ
  | 0, _, _, _, _, _, _, hw, _, _ => absurd hw (Nat.not_lt_zero _)
  | w + 1, D, hok, τ, φ, Δ, Θ, hw, hΔ, hΘ => by
      have hs0 : Γ₀.SlotsFrom 0 := Ctx.NoSlots.slots
      have hsτ := Tree.ctxAt_slots hs0 hok τ
      haveI : (D.ctxAt Γ₀ τ).NoSlots := ⟨hsτ⟩
      cases φ with
      | atom ρ => exact ⟨0, .ax τ (.atom ρ) trivial hΔ hΘ⟩
      | eq t s => exact ⟨0, .ax τ (.eq t s) trivial hΔ hΘ⟩
      | top => exact ⟨0, .topR τ hΘ⟩
      | bot => exact ⟨0, .botL τ hΔ⟩
      | and φ ψ =>
          simp only [WFF.weight] at hw
          obtain ⟨n₁, e₁⟩ := ident_aux w hok φ (Δ := ⟨τ, φ⟩ :: ⟨τ, ψ⟩ :: Δ)
            (Θ := ⟨τ, φ⟩ :: Θ) (by omega) List.mem_cons_self List.mem_cons_self
          obtain ⟨n₂, e₂⟩ := ident_aux w hok ψ (Δ := ⟨τ, φ⟩ :: ⟨τ, ψ⟩ :: Δ)
            (Θ := ⟨τ, ψ⟩ :: Θ) (by omega) (List.mem_cons_of_mem _ List.mem_cons_self)
            List.mem_cons_self
          exact ⟨_, .andL τ hΔ (.andR τ hΘ (e₁.mono_height (le_max_left n₁ n₂))
            (e₂.mono_height (le_max_right n₁ n₂)))⟩
      | or φ ψ =>
          simp only [WFF.weight] at hw
          obtain ⟨n₁, e₁⟩ := ident_aux w hok φ (Δ := ⟨τ, φ⟩ :: Δ)
            (Θ := ⟨τ, φ⟩ :: ⟨τ, ψ⟩ :: Θ) (by omega) List.mem_cons_self List.mem_cons_self
          obtain ⟨n₂, e₂⟩ := ident_aux w hok ψ (Δ := ⟨τ, ψ⟩ :: Δ)
            (Θ := ⟨τ, φ⟩ :: ⟨τ, ψ⟩ :: Θ) (by omega) List.mem_cons_self
            (List.mem_cons_of_mem _ List.mem_cons_self)
          exact ⟨_, .orL τ hΔ (.orR τ hΘ (e₁.mono_height (le_max_left n₁ n₂)))
            (.orR τ hΘ (e₂.mono_height (le_max_right n₁ n₂)))⟩
      | imp φ ψ =>
          simp only [WFF.weight] at hw
          obtain ⟨n₁, e₁⟩ := ident_aux w hok φ (Δ := ⟨τ, φ⟩ :: Δ)
            (Θ := ⟨τ, φ⟩ :: ⟨τ, ψ⟩ :: Θ) (by omega) List.mem_cons_self List.mem_cons_self
          obtain ⟨n₂, e₂⟩ := ident_aux w hok ψ (Δ := ⟨τ, ψ⟩ :: ⟨τ, φ⟩ :: Δ)
            (Θ := ⟨τ, ψ⟩ :: Θ) (by omega) List.mem_cons_self List.mem_cons_self
          exact ⟨_, .impR τ hΘ (.impL τ (List.mem_cons_of_mem _ hΔ)
            (e₁.mono_height (le_max_left n₁ n₂)) (e₂.mono_height (le_max_right n₁ n₂)))⟩
      | all T ψ =>
          simp only [WFF.weight] at hw
          obtain ⟨u, hu⟩ := exists_treeFresh (Γ₀ := Γ₀) D
          have hfτ := hu.at τ
          have hk := Tree.ctxAt_addBirth hu τ T
          have hok' := hok.addBirth hu τ T
          have hle := Tree.insert_le_addBirth (D := D) (Γ₀ := Γ₀) hu τ T
          have hsτ' := Tree.ctxAt_slots hs0 hok' τ
          haveI : ((D.addBirth τ (.free u) T).ctxAt Γ₀ τ).NoSlots := ⟨hsτ'⟩
          have hinst : WFF.instantiate hsτ' (Term.mono hle (Term.eta (.root (.free u)) T
              (Ctx.ref_insert_root _ _ T))) (WFF.mono ((hk τ).insert (.bnd 0) T) ψ) =
              WFF.mono hle (WFF.openFree u hfτ hsτ ψ) := by
            rw [← WFF.instantiate_eta_openFree u hfτ hsτ (hsτ.insertFree u T) ψ,
              WFF.mono_instantiate hle (hsτ.insertFree u T) hsτ', WFF.mono_mono]
          obtain ⟨n, e⟩ := ident_aux w hok' (WFF.mono hle (WFF.openFree u hfτ hsτ ψ))
            (Δ := ⟨τ, WFF.mono hle (WFF.openFree u hfτ hsτ ψ)⟩ :: Seq.mono hk Δ)
            (Θ := ⟨τ, WFF.mono hle (WFF.openFree u hfτ hsτ ψ)⟩ :: Seq.mono hk Θ)
            (by rw [WFF.weight_mono]; unfold WFF.openFree; rw [WFF.weight_subst]; omega)
            List.mem_cons_self List.mem_cons_self
          have p : GKN σ Γ₀ (n + 1) _ (Seq.mono hk Δ)
              (⟨τ, WFF.mono hle (WFF.openFree u hfτ hsτ ψ)⟩ :: Seq.mono hk Θ) :=
            .allL τ hsτ' T _ (List.mem_map_of_mem (f := fun p : LF σ Γ₀ D =>
              (⟨p.1, WFF.mono (hk p.1) p.2⟩ : LF σ Γ₀ _)) hΔ) (by rw [hinst]; exact e)
          exact ⟨_, .allR τ hsτ u T hu hle (by rw [WFF.bindFree_openFree]; exact hΘ) p⟩
      | ex T ψ =>
          simp only [WFF.weight] at hw
          obtain ⟨u, hu⟩ := exists_treeFresh (Γ₀ := Γ₀) D
          have hfτ := hu.at τ
          have hk := Tree.ctxAt_addBirth hu τ T
          have hok' := hok.addBirth hu τ T
          have hle := Tree.insert_le_addBirth (D := D) (Γ₀ := Γ₀) hu τ T
          have hsτ' := Tree.ctxAt_slots hs0 hok' τ
          haveI : ((D.addBirth τ (.free u) T).ctxAt Γ₀ τ).NoSlots := ⟨hsτ'⟩
          have hinst : WFF.instantiate hsτ' (Term.mono hle (Term.eta (.root (.free u)) T
              (Ctx.ref_insert_root _ _ T))) (WFF.mono ((hk τ).insert (.bnd 0) T) ψ) =
              WFF.mono hle (WFF.openFree u hfτ hsτ ψ) := by
            rw [← WFF.instantiate_eta_openFree u hfτ hsτ (hsτ.insertFree u T) ψ,
              WFF.mono_instantiate hle (hsτ.insertFree u T) hsτ', WFF.mono_mono]
          obtain ⟨n, e⟩ := ident_aux w hok' (WFF.mono hle (WFF.openFree u hfτ hsτ ψ))
            (Δ := ⟨τ, WFF.mono hle (WFF.openFree u hfτ hsτ ψ)⟩ :: Seq.mono hk Δ)
            (Θ := ⟨τ, WFF.mono hle (WFF.openFree u hfτ hsτ ψ)⟩ :: Seq.mono hk Θ)
            (by rw [WFF.weight_mono]; unfold WFF.openFree; rw [WFF.weight_subst]; omega)
            List.mem_cons_self List.mem_cons_self
          have p : GKN σ Γ₀ (n + 1) _
              (⟨τ, WFF.mono hle (WFF.openFree u hfτ hsτ ψ)⟩ :: Seq.mono hk Δ) (Seq.mono hk Θ) :=
            .exR τ hsτ' T _ (List.mem_map_of_mem (f := fun p : LF σ Γ₀ D =>
              (⟨p.1, WFF.mono (hk p.1) p.2⟩ : LF σ Γ₀ _)) hΘ) (by rw [hinst]; exact e)
          exact ⟨_, .exL τ hsτ u T hu hle (by rw [WFF.bindFree_openFree]; exact hΔ) p⟩
      | box φ =>
          simp only [WFF.weight] at hw
          obtain ⟨k, hv⟩ := exists_vacant τ D Δ Θ
          have hc := hv.edge _ (List.suffix_refl _)
          have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hc EdgeKind.box
          have hok' := hok.addEdge hc .box
          have hle := Tree.boxIn_le_addEdge (Γ₀ := Γ₀) hc hv.birthsAt hv.opensAt
          have he : (D.addEdge (k :: τ) .box).edge (k :: τ) = some .box := by
            rw [Tree.edge_addEdge, if_pos rfl]
          have hle₁ := Tree.boxIn_le_child hok' k τ
          haveI : ((D.addEdge (k :: τ) .box).ctxAt Γ₀ (k :: τ)).NoSlots :=
            ⟨Tree.ctxAt_slots hs0 hok' _⟩
          have e₁ : WFF.mono hle₁ (WFF.mono (hk τ).boxIn φ) = WFF.mono hle φ := by
            rw [WFF.mono_mono]
          obtain ⟨n, e⟩ := ident_aux w hok' (WFF.mono hle φ)
            (Δ := ⟨k :: τ, WFF.mono hle₁ (WFF.mono (hk τ).boxIn φ)⟩ :: Seq.mono hk Δ)
            (Θ := ⟨k :: τ, WFF.mono hle φ⟩ :: Seq.mono hk Θ)
            (by rw [WFF.weight_mono]; omega) (by rw [e₁]; exact List.mem_cons_self)
            List.mem_cons_self
          exact ⟨_, .boxR τ k hv hle hΘ (boxL₁ τ k .box (Tree.ctxAt_slots hs0 hok' τ) he hle₁
            (List.mem_map_of_mem (f := fun p : LF σ Γ₀ D =>
              (⟨p.1, WFF.mono (hk p.1) p.2⟩ : LF σ Γ₀ _)) hΔ) e)⟩
      | dia x hx ψ =>
          simp only [WFF.weight] at hw
          obtain ⟨k, hv⟩ := exists_vacant τ D Δ Θ
          have hc := hv.edge _ (List.suffix_refl _)
          have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hc (EdgeKind.dia x)
          have hok' := hok.addEdge hc (.dia x)
          have hle := Tree.diaIn_le_addEdge (Γ₀ := Γ₀) hc hv.birthsAt hv.opensAt x
          have he : (D.addEdge (k :: τ) (.dia x)).edge (k :: τ) = some (.dia x) := by
            rw [Tree.edge_addEdge, if_pos rfl]
          have hf : (EdgeKind.dia x).Fits
              ((D.addEdge (k :: τ) (.dia x)).ctxAt Γ₀ (k :: τ)) (.dia x) := .of_compat rfl
          have hle₁ := Tree.diaIn_le_fit hok' he hf
          haveI : ((D.addEdge (k :: τ) (.dia x)).ctxAt Γ₀ (k :: τ)).NoSlots :=
            ⟨Tree.ctxAt_slots hs0 hok' _⟩
          have e₁ : WFF.mono hle₁ (WFF.mono ((hk τ).diaIn x) ψ) = WFF.mono hle ψ := by
            rw [WFF.mono_mono]
          obtain ⟨n, e⟩ := ident_aux w hok' (WFF.mono hle ψ)
            (Δ := ⟨k :: τ, WFF.mono hle ψ⟩ :: Seq.mono hk Δ)
            (Θ := ⟨k :: τ, WFF.mono hle₁ (WFF.mono ((hk τ).diaIn x) ψ)⟩ :: Seq.mono hk Θ)
            (by rw [WFF.weight_mono]; omega) List.mem_cons_self
            (by rw [e₁]; exact List.mem_cons_self)
          exact ⟨_, .diaL τ k x hx hv hle hΔ (diaR₁ τ k (.dia x) x
            (Tree.ctxAt_slots hs0 hok' τ) (hx.imp fun _ h => (hk τ).ref h) he hf hle₁
            (List.mem_map_of_mem (f := fun p : LF σ Γ₀ D =>
              (⟨p.1, WFF.mono (hk p.1) p.2⟩ : LF σ Γ₀ _)) hΘ) e)⟩
      | optx hO κ y hy ψ =>
          simp only [WFF.weight] at hw
          obtain ⟨X, hX⟩ := id hy
          have hk := Tree.ctxAt_addOpen (D := D) (Γ₀ := Γ₀) τ κ y
          have hok' := hok.addOpen hO hX
          have hleO : ((D.ctxAt Γ₀ τ).optInK κ y).Le ((D.addOpen τ κ y).ctxAt Γ₀ τ) := by
            rw [Tree.ctxAt_addOpen_self]
            exact Ctx.Le.refl _
          have hop : ((D.addOpen τ κ y).ctxAt Γ₀ τ).Opened κ y := by
            rw [Tree.ctxAt_addOpen_self]
            exact Ctx.opened_self hX
          haveI : ((D.addOpen τ κ y).ctxAt Γ₀ τ).NoSlots := ⟨Tree.ctxAt_slots hs0 hok' _⟩
          obtain ⟨n, e⟩ := ident_aux w hok' (WFF.mono hleO ψ)
            (Δ := ⟨τ, WFF.mono hleO ψ⟩ :: Seq.mono hk Δ)
            (Θ := ⟨τ, WFF.mono hleO ψ⟩ :: Seq.mono hk Θ)
            (by rw [WFF.weight_mono]; omega) List.mem_cons_self List.mem_cons_self
          have em : WFF.mono (Ctx.le_optInK _ κ y) (WFF.mono hleO ψ) =
              WFF.mono ((hk τ).optInK κ y) ψ := by
            rw [WFF.mono_mono]
          refine ⟨_, .optL hO τ κ y hy hleO hΔ (.reopenR hO τ κ y hop ?_ e)⟩
          rw [em]
          exact List.mem_map_of_mem (f := fun p : LF σ Γ₀ D =>
            (⟨p.1, WFF.mono (hk p.1) p.2⟩ : LF σ Γ₀ _)) hΘ
      | up hU _ _ => up_off hU
      | here hT _ _ hO' =>
          exact absurd (ModalSys.TNeedsOpt.tOpt hT) (by rw [hO']; decide)
      | back hB _ _ _ => exact absurd hB (by rw [ModalSys.GKNBase.noBStrong]; decide)
      | retS hB _ _ _ => exact absurd hB (by rw [ModalSys.GKNBase.noBStrong]; decide)
      | retxS hB _ _ _ _ _ => exact absurd hB (by rw [ModalSys.GKNBase.noBStrong]; decide)
      | link hV _ _ _ => exact absurd hV (by rw [ModalSys.GKNBase.noFive]; decide)
      | linkx hV _ _ _ _ _ => exact absurd hV (by rw [ModalSys.GKNBase.noFive]; decide)

/-- ⭐**Identity at any node**: `φ ⇒ φ` for every formula. -/
theorem ident [ModalSys.UpOff] [Γ₀.Presented] {D : Tree} (hok : D.OK Γ₀) {τ : Lab}
    (φ : WFF σ (D.ctxAt Γ₀ τ) 0) {Δ Θ : Seq σ Γ₀ D} (hΔ : ⟨τ, φ⟩ ∈ Δ) (hΘ : ⟨τ, φ⟩ ∈ Θ) :
    ∃ n, GKN σ Γ₀ n D Δ Θ :=
  ident_aux _ hok φ (Nat.lt_succ_self _) hΔ hΘ


/-! ## Replacement -/

/-- A formula weakened twice into a grown tree, membership kept. -/
theorem mem_mono_mono {D D' : Tree} (hk : ∀ ρ, (D.ctxAt Γ₀ ρ).Le (D'.ctxAt Γ₀ ρ)) {τ : Lab}
    {A B : Ctx} (b : A.Le B) (a : B.Le (D'.ctxAt Γ₀ τ)) (d' : A.Le (D.ctxAt Γ₀ τ))
    {φ : WFF σ A 0} {L : Seq σ Γ₀ D} (h : (⟨τ, WFF.mono d' φ⟩ : LF σ Γ₀ D) ∈ L) :
    (⟨τ, WFF.mono a (WFF.mono b φ)⟩ : LF σ Γ₀ D') ∈ Seq.mono hk L := by
  have hm := List.mem_map_of_mem (f := fun p : LF σ Γ₀ D =>
    (⟨p.1, WFF.mono (hk p.1) p.2⟩ : LF σ Γ₀ D')) h
  exact (congrArg (· ∈ Seq.mono hk L) (LF.mono_mono_eq φ rfl b a d' (hk τ))).mpr hm

/-- ⭐**Replacement at a node, for two substitutions** agreeing everywhere but at the slot
    `bnd 0`, sent to `t` and to `s`, into a context included in the node's: `GK.replaceGen`
    in the tree.  In the modal views the slot is invisible, and those formulas are `GKN.ident`. -/
theorem replaceGen [ModalSys.UpOff] [Γ₀.Presented] {Γ₁ : Ctx} {d : ℕ} (φ : WFF σ Γ₁ d) :
    ∀ {Γ : Ctx} [Γ.NoSlots] {D : Tree}, D.OK Γ₀ → ∀ {τ : Lab} (h : Γ.Le (D.ctxAt Γ₀ τ))
      {ι : VarSymb → VarSymb} (θ₁ θ₂ : Subst σ Γ) [θ₁.NoOptVal]
      (hθ₁ : Subst.Ok Γ₁ θ₁) (hθ₂ : Subst.Ok Γ₁ θ₂) (hc₁ : Subst.Coh ι Γ₁ θ₁)
      (hc₂ : Subst.Coh ι Γ₁ θ₂) (hΓ₁ : Γ₁.SlotsFrom d), SlotOnly Γ₁ →
      ∀ {t s : Term σ Γ .Var .var}, θ₁ (.root (.bnd 0)) = .tm t → θ₂ (.root (.bnd 0)) = .tm s →
      (∀ v, v ≠ .root (.bnd 0) → θ₁ v = θ₂ v) → (∀ y, θ₁.wit y = θ₂.wit y) →
      ∀ {Δ Θ : Seq σ Γ₀ D},
      ⟨τ, WFF.mono h (.eq t s)⟩ ∈ Δ → ⟨τ, WFF.mono h (.eq s t)⟩ ∈ Δ →
      ⟨τ, WFF.mono h (WFF.subst ι θ₁ hθ₁ hc₁ hΓ₁ Ctx.NoSlots.slots φ)⟩ ∈ Δ →
      ⟨τ, WFF.mono h (WFF.subst ι θ₂ hθ₂ hc₂ hΓ₁ Ctx.NoSlots.slots φ)⟩ ∈ Θ →
      ∃ n, GKN σ Γ₀ n D Δ Θ := by
  have hs0 : Γ₀.SlotsFrom 0 := Ctx.NoSlots.slots
  induction φ with
  | atom ρ =>
      intro Γ _ D hok τ h ι θ₁ θ₂ _ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS t s h₁ h₂ hag hagw Δ Θ hts _ hφ₁ hφ₂
      have hsτ := Tree.ctxAt_slots hs0 hok τ
      have e₁ := instantiate_hole θ₁ θ₁ hθ₁ hc₁ hθ₁ hc₁ hΓ₁ hS h₁ (fun _ _ => rfl)
        (fun _ => rfl) (.atom ρ)
      have e₂ := instantiate_hole θ₁ θ₂ hθ₁ hc₁ hθ₂ hc₂ hΓ₁ hS h₂ hag hagw (.atom ρ)
      have hP := hole_isAtom θ₁ hθ₁ hc₁ hΓ₁ hS (φ := .atom ρ) trivial
      have m₁ := WFF.mono_instantiate h Ctx.NoSlots.slots hsτ t (holeF θ₁ hθ₁ hc₁ hΓ₁ hS (.atom ρ))
      have m₂ := WFF.mono_instantiate h Ctx.NoSlots.slots hsτ s (holeF θ₁ hθ₁ hc₁ hΓ₁ hS (.atom ρ))
      exact ⟨_, .repl τ hsτ (isAtom_mono hP) (Term.mono h t) (Term.mono h s) hts
        (by rw [← m₁, e₁]; exact hφ₁)
        (.ax (n := 0) τ _ (isAtom_mono hP).instantiate List.mem_cons_self
          (by rw [← m₂, e₂]; exact hφ₂))⟩
  | eq a b =>
      intro Γ _ D hok τ h ι θ₁ θ₂ _ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS t s h₁ h₂ hag hagw Δ Θ hts _ hφ₁ hφ₂
      have hsτ := Tree.ctxAt_slots hs0 hok τ
      have e₁ := instantiate_hole θ₁ θ₁ hθ₁ hc₁ hθ₁ hc₁ hΓ₁ hS h₁ (fun _ _ => rfl)
        (fun _ => rfl) (.eq a b)
      have e₂ := instantiate_hole θ₁ θ₂ hθ₁ hc₁ hθ₂ hc₂ hΓ₁ hS h₂ hag hagw (.eq a b)
      have hP := hole_isAtom θ₁ hθ₁ hc₁ hΓ₁ hS (φ := .eq a b) trivial
      have m₁ := WFF.mono_instantiate h Ctx.NoSlots.slots hsτ t (holeF θ₁ hθ₁ hc₁ hΓ₁ hS (.eq a b))
      have m₂ := WFF.mono_instantiate h Ctx.NoSlots.slots hsτ s (holeF θ₁ hθ₁ hc₁ hΓ₁ hS (.eq a b))
      exact ⟨_, .repl τ hsτ (isAtom_mono hP) (Term.mono h t) (Term.mono h s) hts
        (by rw [← m₁, e₁]; exact hφ₁)
        (.ax (n := 0) τ _ (isAtom_mono hP).instantiate List.mem_cons_self
          (by rw [← m₂, e₂]; exact hφ₂))⟩
  | top =>
      intro Γ _ D hok τ h ι θ₁ θ₂ _ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS t s h₁ h₂ hag hagw Δ Θ hts _ hφ₁ hφ₂
      exact ⟨0, .topR τ hφ₂⟩
  | bot =>
      intro Γ _ D hok τ h ι θ₁ θ₂ _ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS t s h₁ h₂ hag hagw Δ Θ hts _ hφ₁ hφ₂
      exact ⟨0, .botL τ hφ₁⟩
  | and φ ψ ih₁ ih₂ =>
      intro Γ _ D hok τ h ι θ₁ θ₂ _ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS t s h₁ h₂ hag hagw Δ Θ hts hst hφ₁ hφ₂
      obtain ⟨n₁, e₁⟩ := ih₁ hok h θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS h₁ h₂ hag hagw
        (Δ := ⟨τ, WFF.mono h (WFF.subst ι θ₁ hθ₁ hc₁ hΓ₁ Ctx.NoSlots.slots φ)⟩ ::
          ⟨τ, WFF.mono h (WFF.subst ι θ₁ hθ₁ hc₁ hΓ₁ Ctx.NoSlots.slots ψ)⟩ :: Δ)
        (Θ := ⟨τ, WFF.mono h (WFF.subst ι θ₂ hθ₂ hc₂ hΓ₁ Ctx.NoSlots.slots φ)⟩ :: Θ)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hts))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hst)) List.mem_cons_self
        List.mem_cons_self
      obtain ⟨n₂, e₂⟩ := ih₂ hok h θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS h₁ h₂ hag hagw
        (Δ := ⟨τ, WFF.mono h (WFF.subst ι θ₁ hθ₁ hc₁ hΓ₁ Ctx.NoSlots.slots φ)⟩ ::
          ⟨τ, WFF.mono h (WFF.subst ι θ₁ hθ₁ hc₁ hΓ₁ Ctx.NoSlots.slots ψ)⟩ :: Δ)
        (Θ := ⟨τ, WFF.mono h (WFF.subst ι θ₂ hθ₂ hc₂ hΓ₁ Ctx.NoSlots.slots ψ)⟩ :: Θ)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hts))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hst))
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      exact ⟨_, .andL τ hφ₁ (.andR τ hφ₂ (e₁.mono_height (le_max_left n₁ n₂))
        (e₂.mono_height (le_max_right n₁ n₂)))⟩
  | or φ ψ ih₁ ih₂ =>
      intro Γ _ D hok τ h ι θ₁ θ₂ _ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS t s h₁ h₂ hag hagw Δ Θ hts hst hφ₁ hφ₂
      obtain ⟨n₁, e₁⟩ := ih₁ hok h θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS h₁ h₂ hag hagw
        (Δ := ⟨τ, WFF.mono h (WFF.subst ι θ₁ hθ₁ hc₁ hΓ₁ Ctx.NoSlots.slots φ)⟩ :: Δ)
        (Θ := ⟨τ, WFF.mono h (WFF.subst ι θ₂ hθ₂ hc₂ hΓ₁ Ctx.NoSlots.slots φ)⟩ ::
          ⟨τ, WFF.mono h (WFF.subst ι θ₂ hθ₂ hc₂ hΓ₁ Ctx.NoSlots.slots ψ)⟩ :: Θ)
        (List.mem_cons_of_mem _ hts) (List.mem_cons_of_mem _ hst) List.mem_cons_self
        List.mem_cons_self
      obtain ⟨n₂, e₂⟩ := ih₂ hok h θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS h₁ h₂ hag hagw
        (Δ := ⟨τ, WFF.mono h (WFF.subst ι θ₁ hθ₁ hc₁ hΓ₁ Ctx.NoSlots.slots ψ)⟩ :: Δ)
        (Θ := ⟨τ, WFF.mono h (WFF.subst ι θ₂ hθ₂ hc₂ hΓ₁ Ctx.NoSlots.slots φ)⟩ ::
          ⟨τ, WFF.mono h (WFF.subst ι θ₂ hθ₂ hc₂ hΓ₁ Ctx.NoSlots.slots ψ)⟩ :: Θ)
        (List.mem_cons_of_mem _ hts) (List.mem_cons_of_mem _ hst) List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨_, .orL τ hφ₁ (.orR τ hφ₂ (e₁.mono_height (le_max_left n₁ n₂)))
        (.orR τ hφ₂ (e₂.mono_height (le_max_right n₁ n₂)))⟩
  | imp φ ψ ih₁ ih₂ =>
      intro Γ _ D hok τ h ι θ₁ θ₂ _ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS t s h₁ h₂ hag hagw Δ Θ hts hst hφ₁ hφ₂
      haveI : θ₂.NoOptVal := ⟨fun y => hagw y ▸ Subst.NoOptVal.noOpt (θ := θ₁) y⟩
      obtain ⟨n₁, e₁⟩ := ih₁ hok h θ₂ θ₁ hθ₂ hθ₁ hc₂ hc₁ hΓ₁ hS h₂ h₁
        (fun v hv => (hag v hv).symm) (fun y => (hagw y).symm)
        (Δ := ⟨τ, WFF.mono h (WFF.subst ι θ₂ hθ₂ hc₂ hΓ₁ Ctx.NoSlots.slots φ)⟩ :: Δ)
        (Θ := ⟨τ, WFF.mono h (WFF.subst ι θ₁ hθ₁ hc₁ hΓ₁ Ctx.NoSlots.slots φ)⟩ ::
          ⟨τ, WFF.mono h (WFF.subst ι θ₂ hθ₂ hc₂ hΓ₁ Ctx.NoSlots.slots ψ)⟩ :: Θ)
        (List.mem_cons_of_mem _ hst) (List.mem_cons_of_mem _ hts) List.mem_cons_self
        List.mem_cons_self
      obtain ⟨n₂, e₂⟩ := ih₂ hok h θ₁ θ₂ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS h₁ h₂ hag hagw
        (Δ := ⟨τ, WFF.mono h (WFF.subst ι θ₁ hθ₁ hc₁ hΓ₁ Ctx.NoSlots.slots ψ)⟩ ::
          ⟨τ, WFF.mono h (WFF.subst ι θ₂ hθ₂ hc₂ hΓ₁ Ctx.NoSlots.slots φ)⟩ :: Δ)
        (Θ := ⟨τ, WFF.mono h (WFF.subst ι θ₂ hθ₂ hc₂ hΓ₁ Ctx.NoSlots.slots ψ)⟩ :: Θ)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hts))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hst)) List.mem_cons_self
        List.mem_cons_self
      exact ⟨_, .impR τ hφ₂ (.impL τ (List.mem_cons_of_mem _ hφ₁)
        (e₁.mono_height (le_max_left n₁ n₂)) (e₂.mono_height (le_max_right n₁ n₂)))⟩
  | @all Γ₁ d T ψ ih =>
      intro Γ _ D hok τ h ι θ₁ θ₂ _ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS t s h₁ h₂ hag hagw Δ Θ hts hst hφ₁ hφ₂
      have hd : d ≠ 0 := fun h0 => by
        have h' := hΓ₁.root
        rw [h0, hS.1] at h'
        cases h'
      have hΓ : Γ.SlotsFrom 0 := Ctx.NoSlots.slots
      have hsτ := Tree.ctxAt_slots hs0 hok τ
      obtain ⟨u, hu⟩ := exists_treeFresh (Γ₀ := Γ₀) D
      have hfτ := hu.at τ
      have huΓ : Γ.RootFresh (.free u) := Ctx.RootFresh.of_le h hfτ
      have hk := Tree.ctxAt_addBirth hu τ T
      have hok' := hok.addBirth hu τ T
      have hle := Tree.insert_le_addBirth (D := D) (Γ₀ := Γ₀) hu τ T
      have hsτ' := Tree.ctxAt_slots hs0 hok' τ
      have h' : (Γ.insert (.free u) T).Le ((D.addBirth τ (.free u) T).ctxAt Γ₀ τ) :=
        (h.insert (.free u) T).trans hle
      have hd0 : (VarSymb.root (.bnd 0)) ≠ .root (.bnd d) := fun he => hd (by cases he; rfl)
      obtain ⟨n, e⟩ := ih hok' h' (θ₁.toFree d u T huΓ.rf) (θ₂.toFree d u T huΓ.rf)
        (Subst.ok_toFree hθ₁ T huΓ.rf) (Subst.ok_toFree hθ₂ T huΓ.rf)
        (Subst.coh_toFree hθ₁ hc₁ hΓ₁ T huΓ.rf) (Subst.coh_toFree hθ₂ hc₂ hΓ₁ T huΓ.rf)
        (hΓ₁.insert T) (hS.insert hd T)
        (t := Term.mono (Ctx.le_insert huΓ.rf T) t) (s := Term.mono (Ctx.le_insert huΓ.rf T) s)
        (by rw [show θ₁.toFree d u T huΓ.rf (.root (.bnd 0)) =
          (θ₁ (.root (.bnd 0))).mono (Ctx.le_insert huΓ.rf T) from if_neg hd0, h₁]; rfl)
        (by rw [show θ₂.toFree d u T huΓ.rf (.root (.bnd 0)) =
          (θ₂ (.root (.bnd 0))).mono (Ctx.le_insert huΓ.rf T) from if_neg hd0, h₂]; rfl)
        (fun v hv => by
          by_cases hvd : v = .root (.bnd d)
          · rw [show θ₁.toFree d u T huΓ.rf v = _ from if_pos hvd,
              show θ₂.toFree d u T huΓ.rf v = _ from if_pos hvd]
          · rw [show θ₁.toFree d u T huΓ.rf v = (θ₁ v).mono (Ctx.le_insert huΓ.rf T)
              from if_neg hvd, show θ₂.toFree d u T huΓ.rf v = (θ₂ v).mono
                (Ctx.le_insert huΓ.rf T) from if_neg hvd, hag v hv])
        (fun y => by
          change (θ₁.wit y).mono (Ctx.le_insert huΓ.rf T) =
            (θ₂.wit y).mono (Ctx.le_insert huΓ.rf T)
          rw [hagw y])
        (Δ := ⟨τ, WFF.mono h' (WFF.subst (VarSymb.slotToFree ι d u) (θ₁.toFree d u T huΓ.rf)
          (Subst.ok_toFree hθ₁ T huΓ.rf) (Subst.coh_toFree hθ₁ hc₁ hΓ₁ T huΓ.rf)
          (hΓ₁.insert T) (hΓ.insertFree u T) ψ)⟩ :: Seq.mono hk Δ)
        (Θ := ⟨τ, WFF.mono h' (WFF.subst (VarSymb.slotToFree ι d u) (θ₂.toFree d u T huΓ.rf)
          (Subst.ok_toFree hθ₂ T huΓ.rf) (Subst.coh_toFree hθ₂ hc₂ hΓ₁ T huΓ.rf)
          (hΓ₁.insert T) (hΓ.insertFree u T) ψ)⟩ :: Seq.mono hk Θ)
        (List.mem_cons_of_mem _ (mem_mono_mono hk _ h' h hts))
        (List.mem_cons_of_mem _ (mem_mono_mono hk _ h' h hst)) List.mem_cons_self
        List.mem_cons_self
      -- the instance at the eigenvariable, on the left
      have hinst := congrArg (WFF.mono h') (WFF.instantiate_toFree θ₁ hθ₁ hc₁ hΓ₁ hΓ u huΓ T
        (hΓ.insertFree u T) ψ)
      rw [WFF.mono_instantiate h' (hΓ.insertFree u T) hsτ', WFF.mono_mono] at hinst
      have p : GKN σ Γ₀ (n + 1) _ (Seq.mono hk Δ)
          (⟨τ, WFF.mono h' (WFF.subst (VarSymb.slotToFree ι d u) (θ₂.toFree d u T huΓ.rf)
            (Subst.ok_toFree hθ₂ T huΓ.rf) (Subst.coh_toFree hθ₂ hc₂ hΓ₁ T huΓ.rf)
            (hΓ₁.insert T) (hΓ.insertFree u T) ψ)⟩ :: Seq.mono hk Θ) := by
        refine .allL τ hsτ' T (Term.mono h' (Term.eta (.root (.free u)) T
          (Ctx.ref_insert_root Γ _ T))) (mem_mono_mono hk h (hk τ) h hφ₁) ?_
        rw [WFF.mono_mono, hinst]
        exact e
      have p' : GKN σ Γ₀ (n + 1) _ (Seq.mono hk Δ)
          (⟨τ, WFF.mono hle (WFF.mono (h.insert (.free u) T)
            (WFF.subst (VarSymb.slotToFree ι d u) (θ₂.toFree d u T huΓ.rf)
              (Subst.ok_toFree hθ₂ T huΓ.rf) (Subst.coh_toFree hθ₂ hc₂ hΓ₁ T huΓ.rf)
              (hΓ₁.insert T) (hΓ.insertFree u T) ψ))⟩ :: Seq.mono hk Θ) := by
        rw [WFF.mono_mono]
        exact p
      have hmem : (⟨τ, WFF.all T (WFF.bindFree u (hu.at τ) hsτ T (WFF.mono (h.insert (.free u) T)
          (WFF.subst (VarSymb.slotToFree ι d u) (θ₂.toFree d u T huΓ.rf)
            (Subst.ok_toFree hθ₂ T huΓ.rf) (Subst.coh_toFree hθ₂ hc₂ hΓ₁ T huΓ.rf)
            (hΓ₁.insert T) (hΓ.insertFree u T) ψ)))⟩ : LF σ Γ₀ D) ∈ Θ := by
        rw [← WFF.mono_bindFree h huΓ hfτ hΓ hsτ T,
          WFF.bindFree_toFree θ₂ hθ₂ hc₂ hΓ₁ hΓ u huΓ T ψ]
        exact hφ₂
      exact ⟨_, .allR τ hsτ u T hu hle hmem p'⟩
  | @ex Γ₁ d T ψ ih =>
      intro Γ _ D hok τ h ι θ₁ θ₂ _ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS t s h₁ h₂ hag hagw Δ Θ hts hst hφ₁ hφ₂
      have hd : d ≠ 0 := fun h0 => by
        have h' := hΓ₁.root
        rw [h0, hS.1] at h'
        cases h'
      have hΓ : Γ.SlotsFrom 0 := Ctx.NoSlots.slots
      have hsτ := Tree.ctxAt_slots hs0 hok τ
      obtain ⟨u, hu⟩ := exists_treeFresh (Γ₀ := Γ₀) D
      have hfτ := hu.at τ
      have huΓ : Γ.RootFresh (.free u) := Ctx.RootFresh.of_le h hfτ
      have hk := Tree.ctxAt_addBirth hu τ T
      have hok' := hok.addBirth hu τ T
      have hle := Tree.insert_le_addBirth (D := D) (Γ₀ := Γ₀) hu τ T
      have hsτ' := Tree.ctxAt_slots hs0 hok' τ
      have h' : (Γ.insert (.free u) T).Le ((D.addBirth τ (.free u) T).ctxAt Γ₀ τ) :=
        (h.insert (.free u) T).trans hle
      have hd0 : (VarSymb.root (.bnd 0)) ≠ .root (.bnd d) := fun he => hd (by cases he; rfl)
      obtain ⟨n, e⟩ := ih hok' h' (θ₁.toFree d u T huΓ.rf) (θ₂.toFree d u T huΓ.rf)
        (Subst.ok_toFree hθ₁ T huΓ.rf) (Subst.ok_toFree hθ₂ T huΓ.rf)
        (Subst.coh_toFree hθ₁ hc₁ hΓ₁ T huΓ.rf) (Subst.coh_toFree hθ₂ hc₂ hΓ₁ T huΓ.rf)
        (hΓ₁.insert T) (hS.insert hd T)
        (t := Term.mono (Ctx.le_insert huΓ.rf T) t) (s := Term.mono (Ctx.le_insert huΓ.rf T) s)
        (by rw [show θ₁.toFree d u T huΓ.rf (.root (.bnd 0)) =
          (θ₁ (.root (.bnd 0))).mono (Ctx.le_insert huΓ.rf T) from if_neg hd0, h₁]; rfl)
        (by rw [show θ₂.toFree d u T huΓ.rf (.root (.bnd 0)) =
          (θ₂ (.root (.bnd 0))).mono (Ctx.le_insert huΓ.rf T) from if_neg hd0, h₂]; rfl)
        (fun v hv => by
          by_cases hvd : v = .root (.bnd d)
          · rw [show θ₁.toFree d u T huΓ.rf v = _ from if_pos hvd,
              show θ₂.toFree d u T huΓ.rf v = _ from if_pos hvd]
          · rw [show θ₁.toFree d u T huΓ.rf v = (θ₁ v).mono (Ctx.le_insert huΓ.rf T)
              from if_neg hvd, show θ₂.toFree d u T huΓ.rf v = (θ₂ v).mono
                (Ctx.le_insert huΓ.rf T) from if_neg hvd, hag v hv])
        (fun y => by
          change (θ₁.wit y).mono (Ctx.le_insert huΓ.rf T) =
            (θ₂.wit y).mono (Ctx.le_insert huΓ.rf T)
          rw [hagw y])
        (Δ := ⟨τ, WFF.mono h' (WFF.subst (VarSymb.slotToFree ι d u) (θ₁.toFree d u T huΓ.rf)
          (Subst.ok_toFree hθ₁ T huΓ.rf) (Subst.coh_toFree hθ₁ hc₁ hΓ₁ T huΓ.rf)
          (hΓ₁.insert T) (hΓ.insertFree u T) ψ)⟩ :: Seq.mono hk Δ)
        (Θ := ⟨τ, WFF.mono h' (WFF.subst (VarSymb.slotToFree ι d u) (θ₂.toFree d u T huΓ.rf)
          (Subst.ok_toFree hθ₂ T huΓ.rf) (Subst.coh_toFree hθ₂ hc₂ hΓ₁ T huΓ.rf)
          (hΓ₁.insert T) (hΓ.insertFree u T) ψ)⟩ :: Seq.mono hk Θ)
        (List.mem_cons_of_mem _ (mem_mono_mono hk _ h' h hts))
        (List.mem_cons_of_mem _ (mem_mono_mono hk _ h' h hst)) List.mem_cons_self
        List.mem_cons_self
      -- the instance at the eigenvariable, on the right
      have hinst := congrArg (WFF.mono h') (WFF.instantiate_toFree θ₂ hθ₂ hc₂ hΓ₁ hΓ u huΓ T
        (hΓ.insertFree u T) ψ)
      rw [WFF.mono_instantiate h' (hΓ.insertFree u T) hsτ', WFF.mono_mono] at hinst
      have p : GKN σ Γ₀ (n + 1) _
          (⟨τ, WFF.mono h' (WFF.subst (VarSymb.slotToFree ι d u) (θ₁.toFree d u T huΓ.rf)
            (Subst.ok_toFree hθ₁ T huΓ.rf) (Subst.coh_toFree hθ₁ hc₁ hΓ₁ T huΓ.rf)
            (hΓ₁.insert T) (hΓ.insertFree u T) ψ)⟩ :: Seq.mono hk Δ) (Seq.mono hk Θ) := by
        refine .exR τ hsτ' T (Term.mono h' (Term.eta (.root (.free u)) T
          (Ctx.ref_insert_root Γ _ T))) (mem_mono_mono hk h (hk τ) h hφ₂) ?_
        rw [WFF.mono_mono, hinst]
        exact e
      have p' : GKN σ Γ₀ (n + 1) _
          (⟨τ, WFF.mono hle (WFF.mono (h.insert (.free u) T)
            (WFF.subst (VarSymb.slotToFree ι d u) (θ₁.toFree d u T huΓ.rf)
              (Subst.ok_toFree hθ₁ T huΓ.rf) (Subst.coh_toFree hθ₁ hc₁ hΓ₁ T huΓ.rf)
              (hΓ₁.insert T) (hΓ.insertFree u T) ψ))⟩ :: Seq.mono hk Δ) (Seq.mono hk Θ) := by
        rw [WFF.mono_mono]
        exact p
      have hmem : (⟨τ, WFF.ex T (WFF.bindFree u (hu.at τ) hsτ T (WFF.mono (h.insert (.free u) T)
          (WFF.subst (VarSymb.slotToFree ι d u) (θ₁.toFree d u T huΓ.rf)
            (Subst.ok_toFree hθ₁ T huΓ.rf) (Subst.coh_toFree hθ₁ hc₁ hΓ₁ T huΓ.rf)
            (hΓ₁.insert T) (hΓ.insertFree u T) ψ)))⟩ : LF σ Γ₀ D) ∈ Δ := by
        rw [← WFF.mono_bindFree h huΓ hfτ hΓ hsτ T,
          WFF.bindFree_toFree θ₁ hθ₁ hc₁ hΓ₁ hΓ u huΓ T ψ]
        exact hφ₁
      exact ⟨_, .exL τ hsτ u T hu hle hmem p'⟩
  | box φ _ =>
      intro Γ _ D hok τ h ι θ₁ θ₂ _ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS t s h₁ h₂ hag hagw Δ Θ hts hst hφ₁ hφ₂
      have hA : ∀ u X, _ → X ≠ VarType.Var → θ₁.at u = θ₂.at u := fun u X hu hX =>
        Subst.at_agree hag u (hS.rt_ne u X hu hX)
      have e : WFF.subst ι θ₁ hθ₁ hc₁ hΓ₁ Ctx.NoSlots.slots (WFF.box φ) =
          WFF.subst ι θ₂ hθ₂ hc₂ hΓ₁ Ctx.NoSlots.slots (WFF.box φ) :=
        congrArg WFF.box (WFF.subst_congr _ _ _ _ _ _ _ _ (Subst.sim_box_of_agree hA) φ
          (by up_triv))
      exact ident hok _ (by rw [← e]; exact hφ₁) hφ₂
  | dia x hx φ _ =>
      intro Γ _ D hok τ h ι θ₁ θ₂ _ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS t s h₁ h₂ hag hagw Δ Θ hts hst hφ₁ hφ₂
      have hA : ∀ u X, _ → X ≠ VarType.Var → θ₁.at u = θ₂.at u := fun u X hu hX =>
        Subst.at_agree hag u (hS.rt_ne u X hu hX)
      have hw : (θ₁.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc₁ x _ hX [] (by up_free)
      have hwx : ∃ X, Γ.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ₁ hX) hw
      have e : WFF.subst ι θ₁ hθ₁ hc₁ hΓ₁ Ctx.NoSlots.slots (WFF.dia x hx φ) =
          WFF.subst ι θ₂ hθ₂ hc₂ hΓ₁ Ctx.NoSlots.slots (WFF.dia x hx φ) :=
        congrArg (WFF.dia (ι x) hwx)
          (WFF.subst_congr _ _ _ _ _ _ _ _ (Subst.sim_dia_of_agree hA x (ι x)) φ (by up_triv))
      exact ident hok _ (by rw [← e]; exact hφ₁) hφ₂
  | here hT _ _ hO' => exact absurd (ModalSys.TNeedsOpt.tOpt hT) (by rw [hO']; decide)
  | back hB _ _ _ => exact absurd hB (by rw [ModalSys.GKNBase.noBStrong]; decide)
  | retS hB _ _ _ _ => exact absurd hB (by rw [ModalSys.GKNBase.noBStrong]; decide)
  | retxS hB _ _ _ _ _ _ => exact absurd hB (by rw [ModalSys.GKNBase.noBStrong]; decide)
  | link hV _ _ _ _ => exact absurd hV (by rw [ModalSys.GKNBase.noFive]; decide)
  | linkx hV _ _ _ _ _ _ => exact absurd hV (by rw [ModalSys.GKNBase.noFive]; decide)
  | optx hO κ y hy ψ ih =>
      intro Γ _ D hok τ h ι θ₁ θ₂ _ hθ₁ hθ₂ hc₁ hc₂ hΓ₁ hS t s h₁ h₂ hag hagw Δ Θ hts hst hφ₁ hφ₂
      cases κ with
      | ident =>
          obtain ⟨X, hX⟩ := hy
          obtain ⟨hT, hO'', hr⟩ := Ctx.witT_spec hX
          have hw₁ : (θ₁.at y).idxAlong [] = ι y := hc₁ y _ hr [] (by up_free)
          have hw₂ : (θ₂.at y).idxAlong [] = ι y := hc₂ y _ hr [] (by up_free)
          have hy' : ∃ Y, Γ.witK .ident (ι y) = some Y := by
            obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ₁ hr) hw₁
            exact ⟨Y, Ctx.witT_of hT hO'' hY⟩
          have hat : θ₁.at y = θ₂.at y :=
            Subst.at_agree hag y (hS.rt_ne y _ hr (fun h => by cases h))
          have hle := Ctx.le_optInT Γ (ι y)
          obtain ⟨Y, hY⟩ := id hy'
          have hYτ : (D.ctxAt Γ₀ τ).witK .ident (ι y) = some Y := h.witK hY
          have hk := Tree.ctxAt_addOpen (D := D) (Γ₀ := Γ₀) τ .ident (ι y)
          have hok' := hok.addOpen hO hYτ
          have hleO : ((D.ctxAt Γ₀ τ).optInK .ident (ι y)).Le
              ((D.addOpen τ .ident (ι y)).ctxAt Γ₀ τ) := by
            rw [Tree.ctxAt_addOpen_self]
            exact Ctx.Le.refl _
          have hop : ((D.addOpen τ .ident (ι y)).ctxAt Γ₀ τ).Opened .ident (ι y) := by
            rw [Tree.ctxAt_addOpen_self]
            exact Ctx.opened_self hYτ
          have h' : (Γ.optInT (ι y)).Le ((D.addOpen τ .ident (ι y)).ctxAt Γ₀ τ) :=
            (h.optInK .ident (ι y)).trans hleO
          obtain ⟨n, e⟩ := ih (Γ := Γ.optInT (ι y)) hok' h' (θ₁.optInT y (ι y))
            (θ₂.optInT y (ι y))
            (Subst.ok_optInT hθ₁ hX hw₁) (Subst.ok_optInT hθ₂ hX hw₂)
            (Subst.coh_optInT hθ₁ hc₁ hX) (Subst.coh_optInT hθ₂ hc₂ hX) (hΓ₁.optInT y)
            (hS.optInT hX) (t := Term.mono hle t) (s := Term.mono hle s)
            (by rw [Subst.optInT_ne θ₁ _ (fun he => by cases he), h₁]; rfl)
            (by rw [Subst.optInT_ne θ₂ _ (fun he => by cases he), h₂]; rfl)
            (fun v hv => by
              by_cases hvy : v = .step y .at
              · subst hvy
                rw [Subst.optInT_content, Subst.optInT_content, hat]
              · rw [Subst.optInT_ne θ₁ _ hvy, Subst.optInT_ne θ₂ _ hvy, hag v hv])
            (fun y' => by
              change (θ₁.wit y').mono hle = (θ₂.wit y').mono hle
              rw [hagw y'])
            (Δ := ⟨τ, WFF.mono h' (WFF.subst ι (θ₁.optInT y (ι y)) (Subst.ok_optInT hθ₁ hX hw₁)
              (Subst.coh_optInT hθ₁ hc₁ hX) (hΓ₁.optInT y) Ctx.NoSlots.slots ψ)⟩ ::
                Seq.mono hk Δ)
            (Θ := ⟨τ, WFF.mono h' (WFF.subst ι (θ₂.optInT y (ι y)) (Subst.ok_optInT hθ₂ hX hw₂)
              (Subst.coh_optInT hθ₂ hc₂ hX) (hΓ₁.optInT y) Ctx.NoSlots.slots ψ)⟩ ::
                Seq.mono hk Θ)
            (List.mem_cons_of_mem _ (mem_mono_mono hk _ h' h hts))
            (List.mem_cons_of_mem _ (mem_mono_mono hk _ h' h hst)) List.mem_cons_self
            List.mem_cons_self
          have e' : GKN σ Γ₀ n _ (⟨τ, WFF.mono hleO (WFF.mono (h.optInK .ident (ι y))
              (WFF.subst ι (θ₁.optInT y (ι y)) (Subst.ok_optInT hθ₁ hX hw₁)
                  (Subst.coh_optInT hθ₁ hc₁ hX)
                      (hΓ₁.optInT y) Ctx.NoSlots.slots ψ))⟩ :: Seq.mono hk Δ)
              (⟨τ, WFF.mono h' (WFF.subst ι (θ₂.optInT y (ι y)) (Subst.ok_optInT hθ₂ hX hw₂)
                  (Subst.coh_optInT hθ₂ hc₂ hX)
                      (hΓ₁.optInT y) Ctx.NoSlots.slots ψ)⟩ :: Seq.mono hk Θ) := by
            rw [WFF.mono_mono]
            exact e
          have hmem : (⟨τ, WFF.optx hO .ident (ι y) (hop.imp fun _ h => h.1)
              (WFF.mono (Ctx.le_optInK _ .ident (ι y)) (WFF.mono h' (WFF.subst ι (θ₂.optInT y
                  (ι y)) (Subst.ok_optInT hθ₂ hX hw₂) (Subst.coh_optInT hθ₂ hc₂ hX)
                      (hΓ₁.optInT y) Ctx.NoSlots.slots ψ)))⟩ :
                LF σ Γ₀ _) ∈ Seq.mono hk Θ := by
            have hm := List.mem_map_of_mem (f := fun p : LF σ Γ₀ D =>
              (⟨p.1, WFF.mono (hk p.1) p.2⟩ : LF σ Γ₀ (D.addOpen τ .ident (ι y)))) hφ₂
            refine (congrArg (· ∈ Seq.mono hk Θ) (congrArg (Sigma.mk τ) ?_)).mpr hm
            change _ = WFF.optx hO .ident (ι y) _ (WFF.mono ((hk τ).optInK .ident (ι y))
              (WFF.mono (h.optInK .ident (ι y)) _))
            rw [WFF.mono_mono, WFF.mono_mono]
          exact ⟨_, .optL hO τ .ident (ι y) ⟨Y, hYτ⟩ hleO hφ₁
            (.reopenR hO τ .ident (ι y) hop hmem e')⟩
      | arrow =>
          obtain ⟨X, hX⟩ := hy
          have hwt : (θ₁.wit y).isWit = true := Subst.NoOptVal.isWit hθ₁ hO hX
          have hwt₂ : (θ₂.wit y).isWit = true := hagw y ▸ hwt
          have hw₁ : (θ₁.wit y).idxAlong [] = ι y := hc₁.wit hO y X hX [] (WitE.lands_nil hwt)
              (by up_free)
          have hw₂ : (θ₂.wit y).idxAlong [] = ι y := hc₂.wit hO y X hX [] (WitE.lands_nil hwt₂)
              (by up_free)
          have hy' : ∃ Y, Γ.witK .arrow (ι y) = some Y :=
            WitE.wit_of (hθ₁.wit hO y X hX) hwt hw₁
          rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ ψ hwt] at hφ₁
          rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ ψ hwt₂] at hφ₂
          have hle := Ctx.le_optIn Γ (ι y)
          obtain ⟨Y, hY⟩ := id hy'
          have hYτ : (D.ctxAt Γ₀ τ).witK .arrow (ι y) = some Y := h.witK hY
          have hk := Tree.ctxAt_addOpen (D := D) (Γ₀ := Γ₀) τ .arrow (ι y)
          have hok' := hok.addOpen hO hYτ
          have hleO : ((D.ctxAt Γ₀ τ).optInK .arrow (ι y)).Le
              ((D.addOpen τ .arrow (ι y)).ctxAt Γ₀ τ) := by
            rw [Tree.ctxAt_addOpen_self]
            exact Ctx.Le.refl _
          have hop : ((D.addOpen τ .arrow (ι y)).ctxAt Γ₀ τ).Opened .arrow (ι y) := by
            rw [Tree.ctxAt_addOpen_self]
            exact Ctx.opened_self hYτ
          have h' : (Γ.optIn (ι y)).Le ((D.addOpen τ .arrow (ι y)).ctxAt Γ₀ τ) :=
            (h.optInK .arrow (ι y)).trans hleO
          obtain ⟨n, e⟩ := ih (Γ := Γ.optIn (ι y)) hok' h' (θ₁.optIn y (ι y)) (θ₂.optIn y (ι y))
            (Subst.ok_optIn hθ₁ hO hX hw₁ hwt) (Subst.ok_optIn hθ₂ hO hX hw₂ hwt₂)
            (Subst.coh_optIn hθ₁ hc₁ hO hX hwt) (Subst.coh_optIn hθ₂ hc₂ hO hX hwt₂)
            (hΓ₁.optIn y) (hS.optIn hX) (t := Term.mono hle t) (s := Term.mono hle s)
            (by rw [Subst.optIn_ne θ₁ _ (fun he => by cases he), h₁]; rfl)
            (by rw [Subst.optIn_ne θ₂ _ (fun he => by cases he), h₂]; rfl)
            (fun v hv => by
              by_cases hvy : v = .step y .dia
              · subst hvy
                rw [Subst.optIn_content, Subst.optIn_content, hagw y]
              · rw [Subst.optIn_ne θ₁ _ hvy, Subst.optIn_ne θ₂ _ hvy, hag v hv])
            (fun y' => by
              change (θ₁.wit y').mono hle = (θ₂.wit y').mono hle
              rw [hagw y'])
            (Δ := ⟨τ, WFF.mono h' (WFF.subst ι (θ₁.optIn y (ι y))
              (Subst.ok_optIn hθ₁ hO hX hw₁ hwt) (Subst.coh_optIn hθ₁ hc₁ hO hX hwt)
              (hΓ₁.optIn y) Ctx.NoSlots.slots ψ)⟩ :: Seq.mono hk Δ)
            (Θ := ⟨τ, WFF.mono h' (WFF.subst ι (θ₂.optIn y (ι y))
              (Subst.ok_optIn hθ₂ hO hX hw₂ hwt₂) (Subst.coh_optIn hθ₂ hc₂ hO hX hwt₂)
              (hΓ₁.optIn y) Ctx.NoSlots.slots ψ)⟩ :: Seq.mono hk Θ)
            (List.mem_cons_of_mem _ (mem_mono_mono hk _ h' h hts))
            (List.mem_cons_of_mem _ (mem_mono_mono hk _ h' h hst)) List.mem_cons_self
            List.mem_cons_self
          have e' : GKN σ Γ₀ n _ (⟨τ, WFF.mono hleO (WFF.mono (h.optInK .arrow (ι y))
              (WFF.subst ι (θ₁.optIn y (ι y)) (Subst.ok_optIn hθ₁ hO hX hw₁ hwt)
                  (Subst.coh_optIn hθ₁ hc₁ hO hX hwt)
                      (hΓ₁.optIn y) Ctx.NoSlots.slots ψ))⟩ :: Seq.mono hk Δ)
              (⟨τ, WFF.mono h' (WFF.subst ι (θ₂.optIn y (ι y)) (Subst.ok_optIn hθ₂ hO hX hw₂ hwt₂)
                  (Subst.coh_optIn hθ₂ hc₂ hO hX hwt₂)
                      (hΓ₁.optIn y) Ctx.NoSlots.slots ψ)⟩ :: Seq.mono hk Θ) := by
            rw [WFF.mono_mono]
            exact e
          have hmem : (⟨τ, WFF.optx hO .arrow (ι y) (hop.imp fun _ h => h.1)
              (WFF.mono (Ctx.le_optInK _ .arrow (ι y)) (WFF.mono h' (WFF.subst ι (θ₂.optIn y (ι y))
                  (Subst.ok_optIn hθ₂ hO hX hw₂ hwt₂) (Subst.coh_optIn hθ₂ hc₂ hO hX hwt₂)
                      (hΓ₁.optIn y) Ctx.NoSlots.slots ψ)))⟩ :
                LF σ Γ₀ _) ∈ Seq.mono hk Θ := by
            have hm := List.mem_map_of_mem (f := fun p : LF σ Γ₀ D =>
              (⟨p.1, WFF.mono (hk p.1) p.2⟩ : LF σ Γ₀ (D.addOpen τ .arrow (ι y)))) hφ₂
            refine (congrArg (· ∈ Seq.mono hk Θ) (congrArg (Sigma.mk τ) ?_)).mpr hm
            change _ = WFF.optx hO .arrow (ι y) _ (WFF.mono ((hk τ).optInK .arrow (ι y))
              (WFF.mono (h.optInK .arrow (ι y)) _))
            rw [WFF.mono_mono, WFF.mono_mono]
          exact ⟨_, .optL hO τ .arrow (ι y) ⟨Y, hYτ⟩ hleO hφ₁
            (.reopenR hO τ .arrow (ι y) hop hmem e')⟩
  | up hU _ _ _ => up_off hU

/-- ⭐**Replacement at a node**: `t = s, s = t, φ(t) ⇒ φ(s)`, ND's `eq_elim`. -/
theorem replace [Γ₀.Presented] {D : Tree} (hok : D.OK Γ₀) {τ : Lab}
    (φ : WFF σ ((D.ctxAt Γ₀ τ).insert (.bnd 0) .Var) 1)
    (t s : Term σ (D.ctxAt Γ₀ τ) .Var .var) {Δ Θ : Seq σ Γ₀ D}
    (h₁ : ⟨τ, .eq t s⟩ ∈ Δ) (h₂ : ⟨τ, .eq s t⟩ ∈ Δ)
    (h₃ : ⟨τ, WFF.instantiate (Tree.ctxAt_slots Ctx.NoSlots.slots hok τ) t φ⟩ ∈ Δ)
    (h₄ : ⟨τ, WFF.instantiate (Tree.ctxAt_slots Ctx.NoSlots.slots hok τ) s φ⟩ ∈ Θ) :
    ∃ n, GKN σ Γ₀ n D Δ Θ := by
  haveI : (D.ctxAt Γ₀ τ).NoSlots := ⟨Tree.ctxAt_slots Ctx.NoSlots.slots hok τ⟩
  have hr : (D.ctxAt Γ₀ τ).RootFresh (.bnd 0) := (Ctx.NoSlots.slots
      (Γ := D.ctxAt Γ₀ τ)).rootFresh le_rfl
  have hS : SlotOnly ((D.ctxAt Γ₀ τ).insert (.bnd 0) .Var) :=
    ⟨Ctx.ref_insert_root _ _ _, fun v hv hne => by
      rw [Ctx.insert_ne_of_fresh hne hr.rf]
      exact hr.ty v hv, fun y hy => by rw [Ctx.insert_wit, if_pos hy]⟩
  exact replaceGen φ hok (Ctx.Le.refl _) (Subst.single (.bnd 0) (.tm t))
    (Subst.single (.bnd 0) (.tm s))
    (Subst.ok_single (Ctx.Le.refl _) rfl) (Subst.ok_single (Ctx.Le.refl _) rfl)
    (Subst.coh_single hr (Ctx.Le.refl _) rfl)
    (Subst.coh_single (e := .tm s) hr (Ctx.Le.refl _) rfl :
      Subst.Coh (Subst.singleIdx (.bnd 0) (.tm t)) _ (Subst.single (.bnd 0) (.tm s)))
    ((Ctx.NoSlots.slots (Γ := D.ctxAt Γ₀ τ)).insert .Var) hS (Subst.single_self _ _)
    (Subst.single_self _ _) (fun v hv => by rw [Subst.single_ne _ hv, Subst.single_ne _ hv])
    (fun _ => rfl) (by rw [WFF.mono_refl]; exact h₁) (by rw [WFF.mono_refl]; exact h₂)
    (by rw [WFF.mono_refl]; exact h₃) (by rw [WFF.mono_refl]; exact h₄)

/-- Symmetry of base equality at a node. -/
theorem eq_symm [Γ₀.Presented] {D : Tree} (hok : D.OK Γ₀) {τ : Lab} (t s : Term σ
    (D.ctxAt Γ₀ τ) .Var .var)
    {Δ Θ : Seq σ Γ₀ D} (h : ⟨τ, .eq t s⟩ ∈ Δ) (h' : ⟨τ, .eq s t⟩ ∈ Θ) :
    ∃ n, GKN σ Γ₀ n D Δ Θ := by
  haveI : (D.ctxAt Γ₀ τ).NoSlots := ⟨Tree.ctxAt_slots Ctx.NoSlots.slots hok τ⟩
  have hP : (eqHoleL t).IsAtom := trivial
  refine ⟨_, .ref τ t (.repl τ Ctx.NoSlots.slots hP t s (List.mem_cons_of_mem _ h) ?_
    (.ax (n := 0) τ _ hP.instantiate List.mem_cons_self ?_))⟩
  · rw [instantiate_eqHoleL]; exact List.mem_cons_self
  · rw [instantiate_eqHoleL]; exact h'


/-! ## Natural deduction into `GKN`, at any node -/

/-- Cut at a node, the premises' heights forgotten. -/
theorem cutE [Γ₀.Presented] {D : Tree} (hok : D.OK Γ₀) (hW : D.WitOK Γ₀) {Δ Θ : Seq σ Γ₀ D}
    (τ : Lab) (A : WFF σ (D.ctxAt Γ₀ τ) 0) (p : ∃ n, GKN σ Γ₀ n D Δ (⟨τ, A⟩ :: Θ))
    (q : ∃ m, GKN σ Γ₀ m D (⟨τ, A⟩ :: Δ) Θ) : ∃ k, GKN σ Γ₀ k D Δ Θ := by
  obtain ⟨n, p⟩ := p
  obtain ⟨m, q⟩ := q
  exact cut hok hW τ A p q

/-- `□_x`-hypotheses at `τ` put their bodies on the left at the `◇_x`-child `k :: τ`: `impL`, then
    `diaR` into the child and `impR` there. -/
theorem boxx_list {D : Tree} {τ : Lab} {k : ℕ} {x : VarSymb}
    (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0) (hx : ∃ X, (D.ctxAt Γ₀ τ).ref x = some (.VTypeDia X))
    (he : D.edge (k :: τ) = some (.dia x))
    (hcL : ((D.ctxAt Γ₀ τ).diaIn x).Le (D.ctxAt Γ₀ (k :: τ)))
    {A : Ctx} (a : A.Le ((D.ctxAt Γ₀ τ).diaIn x)) :
    ∀ (L : List (WFF σ A 0)) {Δ Θ : Seq σ Γ₀ D},
      (∀ δ ∈ L, (⟨τ, WFF.boxx x hx (WFF.mono a δ)⟩ : LF σ Γ₀ D) ∈ Δ) →
      (∀ Δ'' Θ'' : Seq σ Γ₀ D, Δ ⊆ Δ'' → Θ ⊆ Θ'' →
        (∀ δ ∈ L, (⟨k :: τ, WFF.mono (a.trans hcL) δ⟩ : LF σ Γ₀ D) ∈ Δ'') →
          ∃ m, GKN σ Γ₀ m D Δ'' Θ'') →
      ∃ m, GKN σ Γ₀ m D Δ Θ
  | [], Δ, Θ, _, hk =>
      hk Δ Θ (List.Subset.refl _) (List.Subset.refl _) fun _ h => by simp at h
  | δ :: L, Δ, Θ, hb, hk => by
      obtain ⟨m, d⟩ := boxx_list hs hx he hcL a L
        (Δ := ⟨k :: τ, WFF.mono hcL (WFF.mono a δ)⟩ :: Δ)
        (Θ := ⟨k :: τ, .bot⟩ :: ⟨k :: τ, WFF.mono hcL (WFF.mono a δ).neg⟩ ::
          ⟨τ, WFF.dia x hx (WFF.mono a δ).neg⟩ :: Θ)
        (fun δ' hδ' => List.mem_cons_of_mem _ (hb δ' (List.mem_cons_of_mem _ hδ')))
        (fun Δ'' Θ'' hs₁ hs₂ hL => hk Δ'' Θ'' (fun y hy => hs₁ (List.mem_cons_of_mem _ hy))
          (fun y hy => hs₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hy)))) fun δ' hδ' => by
          rcases List.mem_cons.mp hδ' with rfl | hδ'
          · have := hs₁ List.mem_cons_self
            rwa [WFF.mono_mono] at this
          · exact hL δ' hδ')
      exact ⟨_, .impL τ (hb δ List.mem_cons_self)
        (diaR₁ τ k (.dia x) x hs hx he (.of_compat rfl) hcL List.mem_cons_self
          (.impR (k :: τ) List.mem_cons_self d))
        (.botL τ List.mem_cons_self)⟩

/-- `□⁰_y`-hypotheses at `τ`, where `y` is opened, put their bodies on the left there: `impL`,
    `reopenR` and `impR`, all at `τ`. -/
theorem optBox_list (hO : ModalSys.Opt = true) {D : Tree} {τ : Lab} {κ : WitKind} {y : VarSymb}
    (hop : (D.ctxAt Γ₀ τ).Opened κ y) {A : Ctx} (a : A.Le (D.ctxAt Γ₀ τ)) :
    ∀ (L : List (WFF σ A 0)) {Δ Θ : Seq σ Γ₀ D},
      (∀ δ ∈ L, (⟨τ, WFF.optBox hO κ y (hop.imp fun _ h => h.1)
        (WFF.mono (Ctx.le_optInK _ κ y) (WFF.mono a δ))⟩ : LF σ Γ₀ D) ∈ Δ) →
      (∀ Δ'' Θ'' : Seq σ Γ₀ D, Δ ⊆ Δ'' → Θ ⊆ Θ'' →
        (∀ δ ∈ L, (⟨τ, WFF.mono a δ⟩ : LF σ Γ₀ D) ∈ Δ'') → ∃ m, GKN σ Γ₀ m D Δ'' Θ'') →
      ∃ m, GKN σ Γ₀ m D Δ Θ
  | [], Δ, Θ, _, hk =>
      hk Δ Θ (List.Subset.refl _) (List.Subset.refl _) fun _ h => by simp at h
  | δ :: L, Δ, Θ, hb, hk => by
      obtain ⟨m, d⟩ := optBox_list hO hop a L
        (Δ := ⟨τ, WFF.mono a δ⟩ :: Δ)
        (Θ := ⟨τ, .bot⟩ :: ⟨τ, (WFF.mono a δ).neg⟩ ::
          ⟨τ, WFF.optx hO κ y (hop.imp fun _ h => h.1)
            (WFF.mono (Ctx.le_optInK _ κ y) (WFF.mono a δ).neg)⟩ :: Θ)
        (fun δ' hδ' => List.mem_cons_of_mem _ (hb δ' (List.mem_cons_of_mem _ hδ')))
        (fun Δ'' Θ'' hs₁ hs₂ hL => hk Δ'' Θ'' (fun y hy => hs₁ (List.mem_cons_of_mem _ hy))
          (fun y hy => hs₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hy)))) fun δ' hδ' => by
          rcases List.mem_cons.mp hδ' with rfl | hδ'
          · exact hs₁ List.mem_cons_self
          · exact hL δ' hδ')
      exact ⟨_, .impL τ (hb δ List.mem_cons_self)
        (.reopenR hO τ κ y hop (χ := (WFF.mono a δ).neg) List.mem_cons_self
          (.impR τ List.mem_cons_self d))
        (.botL τ List.mem_cons_self)⟩

/-- ⭐**`K⁰` at a node**: `optL` opens the witness at `τ`, `reopenR` takes the conclusion there,
    and the `□⁰` hypotheses give their bodies (`optBox_list`); the premise is read in the opened
    tree. -/
theorem optK (hO : ModalSys.Opt = true) {Γ' : Ctx} {D : Tree} (hok : D.OK Γ₀)
    (hW : D.WitOK Γ₀) {τ : Lab} (h : Γ'.Le (D.ctxAt Γ₀ τ)) (hr : D.Reach τ) (κ : WitKind)
    (y : VarSymb) (hy : ∃ X, Γ'.witK κ y = some X) (ψ φ : WFF σ (Γ'.optInK κ y) 0)
    (L₂ : List (WFF σ (Γ'.optInK κ y) 0)) (L₁ : List (WFF σ Γ' 0)) {Δ' Θ' : Seq σ Γ₀ D}
    (hψ : (⟨τ, WFF.mono h (.optx hO κ y hy ψ)⟩ : LF σ Γ₀ D) ∈ Δ')
    (h₂ : ∀ δ ∈ L₂, (⟨τ, WFF.mono h (WFF.optBox hO κ y hy δ)⟩ : LF σ Γ₀ D) ∈ Δ')
    (h₁ : ∀ δ ∈ L₁, (⟨τ, WFF.mono h δ⟩ : LF σ Γ₀ D) ∈ Δ')
    (hφ : (⟨τ, WFF.mono h (.optx hO κ y hy φ)⟩ : LF σ Γ₀ D) ∈ Θ')
    (ih : ∀ {D' : Tree}, D'.OK Γ₀ → D'.WitOK Γ₀ →
      ∀ (h' : (Γ'.optInK κ y).Le (D'.ctxAt Γ₀ τ)), D'.Reach τ → ∀ {Δ'' Θ'' : Seq σ Γ₀ D'},
      (⟨τ, WFF.mono h' ψ⟩ : LF σ Γ₀ D') ∈ Δ'' →
      (∀ δ ∈ L₂, (⟨τ, WFF.mono h' δ⟩ : LF σ Γ₀ D') ∈ Δ'') →
      (∀ δ ∈ L₁, (⟨τ, WFF.mono h' (WFF.mono (Ctx.le_optInK Γ' κ y) δ)⟩ : LF σ Γ₀ D') ∈ Δ'') →
      (⟨τ, WFF.mono h' φ⟩ : LF σ Γ₀ D') ∈ Θ'' → ∃ n, GKN σ Γ₀ n D' Δ'' Θ'') :
    ∃ n, GKN σ Γ₀ n D Δ' Θ' := by
  obtain ⟨X, hX⟩ := id hy
  have hy' : ∃ X, (D.ctxAt Γ₀ τ).witK κ y = some X := ⟨X, h.witK hX⟩
  have hk := Tree.ctxAt_addOpen (D := D) (Γ₀ := Γ₀) τ κ y
  have hok₁ := hok.addOpen hO hy'.choose_spec
  have hle : ((D.ctxAt Γ₀ τ).optInK κ y).Le ((D.addOpen τ κ y).ctxAt Γ₀ τ) := by
    rw [Tree.ctxAt_addOpen_self]
    exact Ctx.Le.refl _
  have hop : ((D.addOpen τ κ y).ctxAt Γ₀ τ).Opened κ y := by
    rw [Tree.ctxAt_addOpen_self]
    exact Ctx.opened_optInK hy'
  have h' : (Γ'.optInK κ y).Le ((D.addOpen τ κ y).ctxAt Γ₀ τ) := (h.optInK κ y).trans hle
  obtain ⟨m, d⟩ := optBox_list hO hop h' L₂
    (Δ := ⟨τ, WFF.mono hle (WFF.mono (h.optInK κ y) ψ)⟩ :: Seq.mono hk Δ')
    (Θ := ⟨τ, WFF.mono h' φ⟩ :: Seq.mono hk Θ')
    (fun δ hδ => by
      have hm := mem_mono_mono hk h (hk τ) h (h₂ δ hδ)
      refine List.mem_cons_of_mem _
        ((congrArg (· ∈ Seq.mono hk Δ') (congrArg (Sigma.mk τ) ?_)).mp hm)
      change WFF.optBox hO κ y _ (WFF.mono _ (WFF.mono _ δ)) =
        WFF.optBox hO κ y _ (WFF.mono _ (WFF.mono _ δ))
      simp only [WFF.mono_mono])
    (fun Δ'' Θ'' hs₁ hs₂ hL => ih hok₁ (hW.addOpen τ κ y) h' hr
      (by
        have := hs₁ List.mem_cons_self
        rwa [WFF.mono_mono] at this)
      hL
      (fun δ hδ => by
        have hm := hs₁ (List.mem_cons_of_mem _ (mem_mono_mono hk h (hk τ) h (h₁ δ hδ)))
        simp only [WFF.mono_mono] at hm ⊢
        exact hm)
      (hs₂ List.mem_cons_self))
  have hm := mem_mono_mono hk h (hk τ) h hφ
  refine ⟨_, .optL hO τ κ y hy' (ψ := WFF.mono (h.optInK κ y) ψ) hle hψ
    (.reopenR hO τ κ y hop (χ := WFF.mono h' φ) ?_ d)⟩
  refine (congrArg (· ∈ Seq.mono hk Θ') (congrArg (Sigma.mk τ) ?_)).mp hm
  change WFF.optx hO κ y _ (WFF.mono _ (WFF.mono _ φ)) =
    WFF.optx hO κ y _ (WFF.mono _ (WFF.mono _ φ))
  simp only [WFF.mono_mono]

/-- `◇⁰_y ⊥` on the left closes: `optL` and `botL`. -/
theorem optBotL (hO : ModalSys.Opt = true) {D : Tree} {τ : Lab} (κ : WitKind) (y : VarSymb)
    (hy : ∃ X, (D.ctxAt Γ₀ τ).witK κ y = some X) {Δ Θ : Seq σ Γ₀ D}
    (hm : (⟨τ, WFF.optx hO κ y hy .bot⟩ : LF σ Γ₀ D) ∈ Δ) : ∃ n, GKN σ Γ₀ n D Δ Θ :=
  ⟨_, .optL hO τ κ y hy (ψ := .bot) (by rw [Tree.ctxAt_addOpen_self]; exact Ctx.Le.refl _) hm
    (.botL (n := 0) τ List.mem_cons_self)⟩

/-- Reopening at a node, for a formula weakened in. -/
theorem reopenAt (hO : ModalSys.Opt = true) {Γ' : Ctx} {D : Tree} {τ : Lab}
    (h : Γ'.Le (D.ctxAt Γ₀ τ)) (κ : WitKind) (y : VarSymb) (hop : Γ'.Opened κ y)
    (χ : WFF σ Γ' 0) {Δ Θ : Seq σ Γ₀ D}
    (hm : (⟨τ, WFF.mono h (WFF.optx hO κ y (hop.imp fun _ h => h.1)
      (WFF.mono (Ctx.le_optInK Γ' κ y) χ))⟩ : LF σ Γ₀ D) ∈ Θ)
    (p : ∃ n, GKN σ Γ₀ n D Δ (⟨τ, WFF.mono h χ⟩ :: Θ)) : ∃ n, GKN σ Γ₀ n D Δ Θ := by
  obtain ⟨n, p⟩ := p
  refine ⟨_, .reopenR hO τ κ y (Ctx.Opened.mono h hop) ?_ p⟩
  refine (congrArg (· ∈ Θ) (congrArg (Sigma.mk τ) ?_)).mp hm
  change WFF.optx hO κ y _ (WFF.mono _ (WFF.mono _ χ)) =
    WFF.optx hO κ y _ (WFF.mono _ (WFF.mono _ χ))
  simp only [WFF.mono_mono]

/-- ⭐**The bridge `◇◇⁰_u θ ⊢ ◇_u θ` at a node**: against the cut formula, `impL`, `boxR` into a
    new `□`-child, `impR` there, and `foldR` into it. -/
theorem oDiaR [ModalSys.UpOff] [Γ₀.Presented] (hO : ModalSys.Opt = true) {D : Tree} (hok : D.OK Γ₀)
    (hW : D.WitOK Γ₀) {τ : Lab} (u : VarSymb)
    (hu : ∃ X, (D.ctxAt Γ₀ τ).ref u = some (.VTypeDia X)) (θ : WFF σ ((D.ctxAt Γ₀ τ).diaIn u) 0)
    {Δ Θ : Seq σ Γ₀ D} (hm : (⟨τ, .dia u hu θ⟩ : LF σ Γ₀ D) ∈ Θ)
    (p : ∃ n, GKN σ Γ₀ n D Δ
      (⟨τ, (WFF.box (WFF.fold hO u hu θ ModalSys.KeepOff.keepOff).neg).neg⟩ :: Θ)) :
    ∃ n, GKN σ Γ₀ n D Δ Θ := by
  have hs0 : Γ₀.SlotsFrom 0 := Ctx.NoSlots.slots
  have hkf : ModalSys.keepOpt = false := ModalSys.KeepOff.keepOff
  refine cutE hok hW τ _ p ?_
  set F := WFF.fold hO u hu θ hkf
  obtain ⟨k, hv⟩ := exists_vacant τ D (⟨τ, (WFF.box F.neg).neg⟩ :: Δ) (⟨τ, WFF.box F.neg⟩ :: Θ)
  have hcv := hv.edge _ (List.suffix_refl _)
  have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hcv EdgeKind.box
  have hok' := hok.addEdge hcv .box
  have hle := Tree.boxIn_le_addEdge (Γ₀ := Γ₀) hcv hv.birthsAt hv.opensAt
  have he : (D.addEdge (k :: τ) .box).edge (k :: τ) = some .box := by
    rw [Tree.edge_addEdge, if_pos rfl]
  have hcL := Tree.boxIn_le_child hok' k τ
  have hs := Tree.ctxAt_slots hs0 hok' τ
  have hu' : ∃ X, ((D.addEdge (k :: τ) .box).ctxAt Γ₀ τ).ref u = some (.VTypeDia X) :=
    hu.imp fun _ hX => (hk τ).ref hX
  obtain ⟨m, d⟩ := ident hok' (τ := k :: τ) (WFF.mono hle F)
    (Δ := ⟨k :: τ, WFF.mono hle F⟩ :: Seq.mono hk (⟨τ, (WFF.box F.neg).neg⟩ :: Δ))
    (Θ := ⟨k :: τ, WFF.mono hcL (WFF.fold hO u hu' (WFF.mono ((hk τ).diaIn u) θ) hkf)⟩ ::
      ⟨k :: τ, .bot⟩ :: ⟨k :: τ, WFF.mono hle F.neg⟩ ::
        Seq.mono hk (⟨τ, WFF.box F.neg⟩ :: Θ))
    List.mem_cons_self (by
      rw [WFF.fold_mono hO (hk τ) u hu hu' θ hkf, WFF.mono_mono]
      exact List.mem_cons_self)
  exact ⟨_, .impL τ List.mem_cons_self
    (.boxR τ k hv hle List.mem_cons_self (.impR (k :: τ) List.mem_cons_self
      (foldR₁ hO hkf τ k .box u hs hu' (θ := WFF.mono ((hk τ).diaIn u) θ) he hcL
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem (f := fun p : LF σ Γ₀ D =>
            (⟨p.1, WFF.mono (hk p.1) p.2⟩ : LF σ Γ₀ _)) hm)))) d)))
    (.botL τ List.mem_cons_self)⟩

/-- ⭐**The bridge `◇_u θ ⊢ ◇◇⁰_u θ` at a node**: against the cut formula, `impR`, `diaL` into a
    new `◇_u`-child, the boxed negated fold moved in (`boxL`), `impL` and `reopenR` there. -/
theorem oDiaL [ModalSys.UpOff] [Γ₀.Presented] (hO : ModalSys.Opt = true) {D : Tree} (hok : D.OK Γ₀)
    (hW : D.WitOK Γ₀) {τ : Lab} (u : VarSymb)
    (hu : ∃ X, (D.ctxAt Γ₀ τ).ref u = some (.VTypeDia X)) (θ : WFF σ ((D.ctxAt Γ₀ τ).diaIn u) 0)
    {Δ Θ : Seq σ Γ₀ D}
    (hm : (⟨τ, (WFF.box (WFF.fold hO u hu θ ModalSys.KeepOff.keepOff).neg).neg⟩ : LF σ Γ₀ D) ∈ Θ)
    (p : ∃ n, GKN σ Γ₀ n D Δ (⟨τ, .dia u hu θ⟩ :: Θ)) : ∃ n, GKN σ Γ₀ n D Δ Θ := by
  have hs0 : Γ₀.SlotsFrom 0 := Ctx.NoSlots.slots
  have hkf : ModalSys.keepOpt = false := ModalSys.KeepOff.keepOff
  refine cutE hok hW τ _ p ?_
  set F := WFF.fold hO u hu θ hkf
  obtain ⟨k, hv⟩ := exists_vacant τ D (⟨τ, WFF.box F.neg⟩ :: ⟨τ, .dia u hu θ⟩ :: Δ)
    (⟨τ, .bot⟩ :: Θ)
  have hcv := hv.edge _ (List.suffix_refl _)
  have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hcv (EdgeKind.dia u)
  have hok' := hok.addEdge hcv (.dia u)
  have hle := Tree.diaIn_le_addEdge (Γ₀ := Γ₀) hcv hv.birthsAt hv.opensAt u
  have he : (D.addEdge (k :: τ) (.dia u)).edge (k :: τ) = some (.dia u) := by
    rw [Tree.edge_addEdge, if_pos rfl]
  have hcL := Tree.boxIn_le_child hok' k τ
  have hs := Tree.ctxAt_slots hs0 hok' τ
  have hop : ((D.addEdge (k :: τ) (.dia u)).ctxAt Γ₀ (k :: τ)).Opened .arrow u :=
    Ctx.Opened.mono hle (hu.imp fun X hX => ⟨Ctx.boxIn_wit_mk hO hX hkf,
      (Ctx.ref_nonproj _ rfl).symm.trans (Ctx.ref_diaIn_of hX)⟩)
  set Δ₃ : Seq σ Γ₀ (D.addEdge (k :: τ) (.dia u)) :=
    ⟨k :: τ, WFF.mono hcL (WFF.mono ((hk τ).boxIn) F.neg)⟩ :: ⟨k :: τ, WFF.mono hle θ⟩ ::
      Seq.mono hk (⟨τ, WFF.box F.neg⟩ :: ⟨τ, .dia u hu θ⟩ :: Δ)
  obtain ⟨m, d⟩ := ident hok' (τ := k :: τ) (WFF.mono hle θ) (Δ := Δ₃)
    (Θ := ⟨k :: τ, WFF.mono hle θ⟩ ::
      ⟨k :: τ, WFF.mono hcL (WFF.mono ((hk τ).boxIn) F)⟩ :: Seq.mono hk (⟨τ, .bot⟩ :: Θ))
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have hr : (⟨k :: τ, WFF.optx hO .arrow u (hop.imp fun _ h => h.1)
      (WFF.mono (Ctx.le_optInK _ .arrow u) (WFF.mono hle θ))⟩ :
        LF σ Γ₀ (D.addEdge (k :: τ) (.dia u))) ∈
      ⟨k :: τ, WFF.mono hcL (WFF.mono ((hk τ).boxIn) F)⟩ :: Seq.mono hk (⟨τ, .bot⟩ :: Θ) := by
    refine (congrArg (· ∈ _) (congrArg (Sigma.mk (k :: τ)) ?_)).mpr List.mem_cons_self
    change _ = WFF.optx hO .arrow u _ (WFF.mono _ (WFF.mono _ (WFF.mono _ θ)))
    simp only [WFF.mono_mono]
  exact ⟨_, .impR τ hm
    (.diaL τ k u hu hv hle (List.mem_cons_of_mem _ List.mem_cons_self)
      (boxL₁ τ k (.dia u) hs he hcL (χ := WFF.mono ((hk τ).boxIn) F.neg)
        (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun p : LF σ Γ₀ D =>
          (⟨p.1, WFF.mono (hk p.1) p.2⟩ : LF σ Γ₀ _)) List.mem_cons_self))
        (.impL (k :: τ) List.mem_cons_self (.reopenR hO (k :: τ) .arrow u hop hr d)
          (.botL (k :: τ) List.mem_cons_self))))⟩

/-- Weak 4's `four_box` at a node: against the cut formula `□φ`, `boxR` twice and `boxL` along
    the two new edges. -/
theorem fourBoxAt [ModalSys.UpOff]
    [Γ₀.Presented] (hF : ModalSys.Four = true) {D : Tree} (hok : D.OK Γ₀)
    (hW : D.WitOK Γ₀) {τ : Lab} (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0)
    (φ : WFF σ (D.ctxAt Γ₀ τ).boxIn 0) {Δ Θ : Seq σ Γ₀ D}
    (hm : (⟨τ, .box (.box (WFF.shift (Ctx.shifts_boxIn_boxIn hF _) hs.boxIn φ))⟩ :
      LF σ Γ₀ D) ∈ Θ)
    (p : ∃ n, GKN σ Γ₀ n D Δ (⟨τ, .box φ⟩ :: Θ)) : ∃ n, GKN σ Γ₀ n D Δ Θ := by
  have hs0 : Γ₀.SlotsFrom 0 := Ctx.NoSlots.slots
  refine cutE hok hW τ _ p ?_
  set S := WFF.shift (Ctx.shifts_boxIn_boxIn hF _) hs.boxIn φ
  obtain ⟨k, hv⟩ := exists_vacant τ D (⟨τ, .box φ⟩ :: Δ) Θ
  have hcv := hv.edge _ (List.suffix_refl _)
  have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hcv EdgeKind.box
  have hok₁ := hok.addEdge hcv .box
  have hle := Tree.boxIn_le_addEdge (Γ₀ := Γ₀) hcv hv.birthsAt hv.opensAt
  set D₁ := D.addEdge (k :: τ) .box
  set Δ₁ : Seq σ Γ₀ D₁ := Seq.mono hk (⟨τ, .box φ⟩ :: Δ)
  set Θ₁ : Seq σ Γ₀ D₁ := ⟨k :: τ, WFF.mono hle (.box S)⟩ :: Seq.mono hk Θ
  obtain ⟨j, hv₂⟩ := exists_vacant (k :: τ) D₁ Δ₁ Θ₁
  have hcv₂ := hv₂.edge _ (List.suffix_refl _)
  have hk₂ := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hcv₂ EdgeKind.box
  have hok₂ := hok₁.addEdge hcv₂ .box
  have hle₂ := Tree.boxIn_le_addEdge (Γ₀ := Γ₀) hcv₂ hv₂.birthsAt hv₂.opensAt
  set D₂ := D₁.addEdge (j :: k :: τ) .box
  have he₂ : D₂.edge (j :: k :: τ) = some .box := by rw [Tree.edge_addEdge, if_pos rfl]
  have he₁ : D₂.edge (k :: τ) = some .box := by
    rw [Tree.edge_addEdge, if_neg (fun e => absurd (congrArg List.length e) (by simp)),
        Tree.edge_addEdge, if_pos rfl]
  have hb : D₂.Below τ (j :: k :: τ) 1 := .step (.child he₁) he₂
  have hs₂ := Tree.ctxAt_slots hs0 hok₂ τ
  have hle' : (Ctx.boxIter 2 (D₂.ctxAt Γ₀ τ)).Le (D₂.ctxAt Γ₀ (j :: k :: τ)) :=
    (Tree.boxIn_le_child hok₂ k τ).boxIn.trans (Tree.boxIn_le_child hok₂ j (k :: τ))
  obtain ⟨m, d⟩ := ident hok₂ (τ := j :: k :: τ) (WFF.mono hle₂ (WFF.mono hle.boxIn S))
    (Δ := ⟨j :: k :: τ, WFF.mono hle' (WFF.shiftIter 1 (fun _ => hF) hs₂
      (WFF.mono (hk₂ τ).boxIn (WFF.mono (hk τ).boxIn φ)))⟩ :: Seq.mono hk₂ Δ₁)
    (Θ := ⟨j :: k :: τ, WFF.mono hle₂ (WFF.mono hle.boxIn S)⟩ :: Seq.mono hk₂ Θ₁)
    (by
      refine (congrArg (· ∈ _) (congrArg (Sigma.mk (j :: k :: τ)) ?_)).mp List.mem_cons_self
      change WFF.mono hle' (WFF.shift (Ctx.shifts_boxIn_boxIn hF _) hs₂.boxIn
        (WFF.mono (hk₂ τ).boxIn (WFF.mono (hk τ).boxIn φ))) = _
      simp only [WFF.mono_mono]
      rw [WFF.shift_mono (Ctx.shifts_boxIn_boxIn hF (D.ctxAt Γ₀ τ))
        (Ctx.shifts_boxIn_boxIn hF (D₂.ctxAt Γ₀ τ)) _ ((hk τ).trans (hk₂ τ)).boxIn.boxIn
        hs.boxIn hs₂.boxIn φ]
      simp only [WFF.mono_mono]
      rfl)
    List.mem_cons_self
  exact ⟨_, .boxR τ k hv hle hm (.boxR (k :: τ) j hv₂ hle₂ (φ := WFF.mono hle.boxIn S)
    List.mem_cons_self (.boxL τ (j :: k :: τ) 1 .box hb (fun _ => hF) hs₂ he₂ hle'
      (χ := WFF.mono (hk₂ τ).boxIn (WFF.mono (hk τ).boxIn φ))
      (List.mem_map_of_mem (f := fun p : LF σ Γ₀ D₁ =>
        (⟨p.1, WFF.mono (hk₂ p.1) p.2⟩ : LF σ Γ₀ D₂)) (List.mem_map_of_mem
          (f := fun p : LF σ Γ₀ D => (⟨p.1, WFF.mono (hk p.1) p.2⟩ : LF σ Γ₀ D₁))
          List.mem_cons_self)) d))⟩

/-- Weak 4's `four_dia` at a node: against the cut formula `□_x φ`, `impL`, `boxR`, `impR` and
    `diaL` below it, and `diaR` along the two new edges. -/
theorem fourDiaAt [ModalSys.UpOff]
    [Γ₀.Presented] (hF : ModalSys.Four = true) {D : Tree} (hok : D.OK Γ₀)
    (hW : D.WitOK Γ₀) {τ : Lab} (hs : (D.ctxAt Γ₀ τ).SlotsFrom 0) (x : VarSymb)
    (hx : ∃ X, (D.ctxAt Γ₀ τ).ref x = some (.VTypeDia X))
    (φ : WFF σ ((D.ctxAt Γ₀ τ).diaIn x) 0) {Δ Θ : Seq σ Γ₀ D}
    (hm : (⟨τ, .box (WFF.boxx (.step x .keep) (Ctx.exists_keep_dia hF hx)
      (WFF.shift (Ctx.shifts_diaIn_keep hF _ x) (hs.diaIn x) φ))⟩ : LF σ Γ₀ D) ∈ Θ)
    (p : ∃ n, GKN σ Γ₀ n D Δ (⟨τ, WFF.boxx x hx φ⟩ :: Θ)) : ∃ n, GKN σ Γ₀ n D Δ Θ := by
  have hs0 : Γ₀.SlotsFrom 0 := Ctx.NoSlots.slots
  refine cutE hok hW τ _ p ?_
  set S := WFF.shift (Ctx.shifts_diaIn_keep hF _ x) (hs.diaIn x) φ
  obtain ⟨k, hv⟩ := exists_vacant τ D (⟨τ, WFF.boxx x hx φ⟩ :: Δ) (⟨τ, .dia x hx φ.neg⟩ :: Θ)
  have hcv := hv.edge _ (List.suffix_refl _)
  have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hcv EdgeKind.box
  have hok₁ := hok.addEdge hcv .box
  have hle := Tree.boxIn_le_addEdge (Γ₀ := Γ₀) hcv hv.birthsAt hv.opensAt
  set D₁ := D.addEdge (k :: τ) .box
  have hxk : ∃ X, (D₁.ctxAt Γ₀ (k :: τ)).ref (.step x .keep) = some (.VTypeDia X) :=
    (Ctx.exists_keep_dia hF hx).imp fun _ hX => hle.ref hX
  set Δ₁ : Seq σ Γ₀ D₁ := ⟨k :: τ, WFF.dia (.step x .keep) hxk
    (WFF.mono (hle.diaIn (.step x .keep)) S.neg)⟩ :: Seq.mono hk (⟨τ, WFF.boxx x hx φ⟩ :: Δ)
  set Θ₁ : Seq σ Γ₀ D₁ := ⟨k :: τ, .bot⟩ :: ⟨k :: τ, WFF.mono hle (WFF.boxx (.step x .keep)
    (Ctx.exists_keep_dia hF hx) S)⟩ :: Seq.mono hk (⟨τ, .dia x hx φ.neg⟩ :: Θ)
  obtain ⟨j, hv₂⟩ := exists_vacant (k :: τ) D₁ Δ₁ Θ₁
  have hcv₂ := hv₂.edge _ (List.suffix_refl _)
  have hk₂ := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hcv₂ (EdgeKind.dia (.step x .keep))
  have hok₂ := hok₁.addEdge hcv₂ (.dia (.step x .keep))
  have hle₂ := Tree.diaIn_le_addEdge (Γ₀ := Γ₀) hcv₂ hv₂.birthsAt hv₂.opensAt (.step x .keep)
  set D₂ := D₁.addEdge (j :: k :: τ) (.dia (.step x .keep))
  have he₂ : D₂.edge (j :: k :: τ) = some (.dia (.step x .keep)) := by
    rw [Tree.edge_addEdge, if_pos rfl]
  have he₁ : D₂.edge (k :: τ) = some .box := by
    rw [Tree.edge_addEdge, if_neg (fun e => absurd (congrArg List.length e) (by simp)),
        Tree.edge_addEdge, if_pos rfl]
  have hb : D₂.Below τ (j :: k :: τ) 1 := .step (.child he₁) he₂
  have hs₂ := Tree.ctxAt_slots hs0 hok₂ τ
  have hx₂ : ∃ X, (D₂.ctxAt Γ₀ τ).ref x = some (.VTypeDia X) :=
    hx.imp fun _ hX => (hk₂ τ).ref ((hk τ).ref hX)
  have hf : (EdgeKind.dia (VarSymb.keepIter 1 x)).Fits (D₂.ctxAt Γ₀ (j :: k :: τ))
      (.dia (.step x .keep)) := .of_compat rfl
  have hle' : ((Ctx.boxIter 1 (D₂.ctxAt Γ₀ τ)).diaIn (VarSymb.keepIter 1 x)).Le
      (D₂.ctxAt Γ₀ (j :: k :: τ)) :=
    ((Tree.boxIn_le_child hok₂ k τ).diaIn (.step x .keep)).trans
      (Tree.diaIn_le_fit hok₂ he₂ (.of_compat rfl))
  obtain ⟨m, d⟩ := ident hok₂ (τ := j :: k :: τ)
    (WFF.mono hle₂ (WFF.mono (hle.diaIn (.step x .keep)) S.neg))
    (Δ := ⟨j :: k :: τ, WFF.mono hle₂ (WFF.mono (hle.diaIn (.step x .keep)) S.neg)⟩ ::
      Seq.mono hk₂ Δ₁)
    (Θ := ⟨j :: k :: τ, WFF.mono hle' (WFF.shiftDiaIter 1 (fun _ => hF) hs₂
      (WFF.mono ((hk₂ τ).diaIn x) (WFF.mono ((hk τ).diaIn x) φ.neg)))⟩ :: Seq.mono hk₂ Θ₁)
    List.mem_cons_self (by
      refine (congrArg (· ∈ _) (congrArg (Sigma.mk (j :: k :: τ)) ?_)).mpr List.mem_cons_self
      change _ = WFF.mono hle' (WFF.shift (Ctx.shifts_diaIn_keep hF _ x) (hs₂.diaIn x)
        (WFF.mono ((hk₂ τ).diaIn x) (WFF.mono ((hk τ).diaIn x) φ.neg)))
      simp only [WFF.mono_mono]
      rw [WFF.shift_mono (Ctx.shifts_diaIn_keep hF (D.ctxAt Γ₀ τ) x)
        (Ctx.shifts_diaIn_keep hF (D₂.ctxAt Γ₀ τ) x) _
        (((hk τ).trans (hk₂ τ)).boxIn.diaIn (.step x .keep)) (hs.diaIn x) (hs₂.diaIn x) φ.neg]
      simp only [WFF.mono_mono]
      try rfl)
  exact ⟨_, .impL τ List.mem_cons_self
    (.boxR τ k hv hle (List.mem_cons_of_mem _ hm) (.impR (k :: τ) List.mem_cons_self
      (.diaL (k :: τ) j (.step x .keep) hxk hv₂ hle₂ List.mem_cons_self
        (.diaR τ (j :: k :: τ) 1 (.dia (.step x .keep)) x hb (fun _ => hF) hs₂ hx₂
          (θ := WFF.mono ((hk₂ τ).diaIn x) (WFF.mono ((hk τ).diaIn x) φ.neg)) he₂ hf hle'
          (List.mem_map_of_mem (f := fun p : LF σ Γ₀ D₁ =>
            (⟨p.1, WFF.mono (hk₂ p.1) p.2⟩ : LF σ Γ₀ D₂)) (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_map_of_mem
                (f := fun p : LF σ Γ₀ D => (⟨p.1, WFF.mono (hk p.1) p.2⟩ : LF σ Γ₀ D₁))
                List.mem_cons_self)))) d))))
    (.botL τ List.mem_cons_self)⟩

/-- Strong 4 is off: no type has 4's lift. -/
theorem ModalSys.GKNBase.liftableR (T : VarType) : T.liftableR = false := by
  cases T <;> simp [VarType.liftableR, ModalSys.GKNBase.noFourStrong,
    ModalSys.GKNBase.noFourStrongW]

/-- The rules outside K, KD, KT, KDT, K4 and KD4 (with or without `◇⁰`), excluded by flags. -/
macro "kflagN" : tactic => `(tactic| first
  | exact absurd (ModalSys.TNeedsOpt.tOpt ‹ModalSys.T = true›)
      (by rw [‹ModalSys.Opt = false›]; decide)
  | exact absurd (ModalSys.TNeedsOpt.tOpt ‹ModalSys.T = true›)
      (by rw [ModalSys.KeepOff.noOpt_of_TFour ‹ModalSys.T = true› ‹ModalSys.Four = true›]
          decide)
  | exact absurd ‹ModalSys.B = true› (by simp [ModalSys.GKNBase.noB])
  | exact absurd ‹ModalSys.upOn = true› (by simp [ModalSys.upOn, ModalSys.GKNBase.noB])
  | exact absurd ‹ModalSys.BStrong = true› (by simp [ModalSys.GKNBase.noBStrong])
  | exact absurd ‹ModalSys.BStrongW = true› (by simp [ModalSys.GKNBase.noBStrongW])
  | exact absurd ‹ModalSys.FourStrong = true› (by simp [ModalSys.GKNBase.noFourStrong])
  | exact absurd ‹ModalSys.FourStrongW = true› (by simp [ModalSys.GKNBase.noFourStrongW])
  | exact absurd ‹ModalSys.Five = true› (by simp [ModalSys.GKNBase.noFive])
  | exact absurd ‹ModalSys.FiveStrong = true› (by simp [ModalSys.GKNBase.noFiveStrong])
  | exact absurd ‹VarType.liftableR _ = true› (by rw [ModalSys.GKNBase.liftableR]; decide))

open Classical in
/-- ⭐**Natural deduction into `GKN`, at any node** (4e, docs §12.60): an ND proof `Δ ⊢ φ` over
    `Γ`, read along a substitution into a context included in a node's, is derivable in every
    tree sequent with the images of `Δ` on the left at the node and the image of `φ` on the
    right there. -/
theorem ofProofAt [ModalSys.UpOff] [Γ₀.Presented] {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0}
    (p : Proof σ Γ Δ φ) :
    ∀ {Γ' : Ctx} [Γ'.NoSlots] {ι : VarSymb → VarSymb} (θ : Subst σ Γ') [θ.NoOptVal]
      (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) {D : Tree},
      D.OK Γ₀ → D.WitOK Γ₀ → ∀ {τ : Lab} (h : Γ'.Le (D.ctxAt Γ₀ τ)), D.Reach τ →
      ∀ {Δ' Θ' : Seq σ Γ₀ D},
      (∀ ψ ∈ Δ, (⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots ψ)⟩ : LF σ Γ₀ D) ∈ Δ') →
      (⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ)⟩ : LF σ Γ₀ D) ∈ Θ' →
      ∃ n, GKN σ Γ₀ n D Δ' Θ' := by
  have hs0 : Γ₀.SlotsFrom 0 := Ctx.NoSlots.slots
  induction p
  case ax Γ φ =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    exact ident hok _ (hΔ _ List.mem_cons_self) hφ
  case weak Γ Δ φ ψ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    exact ih θ hθ hc hΓ hok hW h hr (fun χ hχ => hΔ χ (List.mem_cons_of_mem _ hχ)) hφ
  case contr Γ Δ φ ψ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    refine ih θ hθ hc hΓ hok hW h hr (fun χ hχ => hΔ χ ?_) hφ
    rcases List.mem_cons.mp hχ with rfl | hχ
    · exact List.mem_cons_self
    · exact hχ
  case exch Γ Δ₁ Δ₂ φ ψ χ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    refine ih θ hθ hc hΓ hok hW h hr (fun χ' hχ' => hΔ χ' ?_) hφ
    simp only [List.mem_append, List.mem_cons] at hχ' ⊢
    tauto
  case weak_ctx Γ Δ φ u T hu p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hle := Ctx.le_insert hu.rf T
    have hΓ₀ := hΓ.of_le hle
    have key : ∀ ψ : WFF σ Γ 0, WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots
        (WFF.weaken hu.rf T ψ) = WFF.subst ι θ (hθ.restrict hle) (hc.restrict hle) hΓ₀
          Ctx.NoSlots.slots ψ :=
      fun ψ => WFF.subst_mono hle θ hθ hc hΓ₀ hΓ Ctx.NoSlots.slots ψ
    exact ih θ (hθ.restrict hle) (hc.restrict hle) hΓ₀ hok hW h hr
      (fun χ hχ => by rw [← key]; exact hΔ _ (List.mem_map_of_mem hχ)) (by rw [← key]; exact hφ)
  case and_intro Γ Δ φ ψ p q ihp ihq =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    obtain ⟨n₁, d₁⟩ := ihp θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ)⟩ :: Θ') hΔ
      List.mem_cons_self
    obtain ⟨n₂, d₂⟩ := ihq θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots ψ)⟩ :: Θ') hΔ
      List.mem_cons_self
    exact ⟨_, .andR τ hφ (d₁.mono_height (le_max_left n₁ n₂))
      (d₂.mono_height (le_max_right n₁ n₂))⟩
  case and_elim_l Γ Δ φ ψ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    refine cutE hok hW τ _ (ih θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (φ.and ψ))⟩ :: Θ') hΔ
      List.mem_cons_self) ?_
    obtain ⟨n, d⟩ := ident hok (WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ))
      (Δ := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ)⟩ ::
        ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots ψ)⟩ ::
          ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (φ.and ψ))⟩ :: Δ')
      (Θ := Θ') List.mem_cons_self hφ
    exact ⟨_, .andL τ List.mem_cons_self d⟩
  case and_elim_r Γ Δ φ ψ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    refine cutE hok hW τ _ (ih θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (φ.and ψ))⟩ :: Θ') hΔ
      List.mem_cons_self) ?_
    obtain ⟨n, d⟩ := ident hok (WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots ψ))
      (Δ := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ)⟩ ::
        ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots ψ)⟩ ::
          ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (φ.and ψ))⟩ :: Δ')
      (Θ := Θ') (List.mem_cons_of_mem _ List.mem_cons_self) hφ
    exact ⟨_, .andL τ List.mem_cons_self d⟩
  case or_intro_l Γ Δ φ ψ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    obtain ⟨n, d⟩ := ih θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ)⟩ ::
        ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots ψ)⟩ :: Θ') hΔ
      List.mem_cons_self
    exact ⟨_, .orR τ hφ d⟩
  case or_intro_r Γ Δ φ ψ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    obtain ⟨n, d⟩ := ih θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ)⟩ ::
        ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots ψ)⟩ :: Θ') hΔ
      (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨_, .orR τ hφ d⟩
  case or_elim Γ Δ φ ψ χ p q r ihp ihq ihr =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    refine cutE hok hW τ _ (ihp θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (φ.or ψ))⟩ :: Θ') hΔ
      List.mem_cons_self) ?_
    obtain ⟨n₁, d₁⟩ := ihq θ hθ hc hΓ hok hW h hr
      (Δ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ)⟩ ::
        ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (φ.or ψ))⟩ :: Δ')
      (fun χ' hχ' => by
        rcases List.mem_cons.mp hχ' with rfl | hχ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ χ' hχ'))) hφ
    obtain ⟨n₂, d₂⟩ := ihr θ hθ hc hΓ hok hW h hr
      (Δ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots ψ)⟩ ::
        ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (φ.or ψ))⟩ :: Δ')
      (fun χ' hχ' => by
        rcases List.mem_cons.mp hχ' with rfl | hχ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ χ' hχ'))) hφ
    exact ⟨_, .orL τ List.mem_cons_self (d₁.mono_height (le_max_left n₁ n₂))
      (d₂.mono_height (le_max_right n₁ n₂))⟩
  case imp_intro Γ Δ φ ψ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    obtain ⟨n, d⟩ := ih θ hθ hc hΓ hok hW h hr
      (Δ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ)⟩ :: Δ')
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots ψ)⟩ :: Θ')
      (fun χ' hχ' => by
        rcases List.mem_cons.mp hχ' with rfl | hχ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hΔ χ' hχ')) List.mem_cons_self
    exact ⟨_, .impR τ hφ d⟩
  case imp_elim Γ Δ φ ψ p q ihp ihq =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    refine cutE hok hW τ _ (ihp θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (φ.imp ψ))⟩ :: Θ') hΔ
      List.mem_cons_self) ?_
    obtain ⟨n₁, d₁⟩ := ihq θ hθ hc hΓ hok hW h hr
      (Δ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (φ.imp ψ))⟩ :: Δ')
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ)⟩ :: Θ')
      (fun χ' hχ' => List.mem_cons_of_mem _ (hΔ χ' hχ')) List.mem_cons_self
    obtain ⟨n₂, d₂⟩ := ident hok (WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots ψ))
      (Δ := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots ψ)⟩ ::
        ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (φ.imp ψ))⟩ :: Δ')
      (Θ := Θ') List.mem_cons_self hφ
    exact ⟨_, .impL τ List.mem_cons_self (d₁.mono_height (le_max_left n₁ n₂))
      (d₂.mono_height (le_max_right n₁ n₂))⟩
  case top_intro =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    exact ⟨0, .topR τ hφ⟩
  case bot_elim Γ Δ φ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    exact cutE hok hW τ .bot (ih θ hθ hc hΓ hok hW h hr (Θ' := ⟨τ, .bot⟩ :: Θ') hΔ
      List.mem_cons_self) ⟨0, .botL τ List.mem_cons_self⟩
  case lem Γ Δ φ =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    obtain ⟨n, d⟩ := ident hok (WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ))
      (Δ := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ)⟩ :: Δ')
      (Θ := ⟨τ, .bot⟩ :: ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ)⟩ ::
        ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ.neg)⟩ :: Θ')
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨_, .orR τ hφ (.impR τ (List.mem_cons_of_mem _ List.mem_cons_self) d)⟩
  case all_intro Γ _ Δ u T hu φ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
    obtain ⟨v, hv⟩ := exists_treeFresh (Γ₀ := Γ₀) D
    have hfτ := hv.at τ
    have hvΓ : Γ'.RootFresh (.free v) := Ctx.RootFresh.of_le h hfτ
    have hk := Tree.ctxAt_addBirth hv τ T
    have hle := Tree.insert_le_addBirth (D := D) (Γ₀ := Γ₀) hv τ T
    have hsτ := Tree.ctxAt_slots hs0 hok τ
    have h' : (Γ'.insert (.free v) T).Le ((D.addBirth τ (.free v) T).ctxAt Γ₀ τ) :=
      (h.insert (.free v) T).trans hle
    obtain ⟨n, d⟩ := ih (θ.rename u v T hvΓ.rf) (Subst.ok_rename hθ T hvΓ.rf)
      (Subst.coh_rename hθ hc hu T hvΓ.rf) (hΓ.insertFree u T) (hok.addBirth hv τ T)
      (hW.addBirth hv τ T) h' hr (Δ' := Seq.mono hk Δ')
      (Θ' := ⟨τ, WFF.mono h' (WFF.subst (VarSymb.renameIdx ι u v) (θ.rename u v T hvΓ.rf)
        (Subst.ok_rename hθ T hvΓ.rf) (Subst.coh_rename hθ hc hu T hvΓ.rf)
        (hΓ.insertFree u T) Ctx.NoSlots.slots φ)⟩ :: Seq.mono hk Θ')
      (fun χ hχ => by
        obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
        rw [WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hvΓ T χ₀]
        exact mem_mono_mono hk (Ctx.le_insert hvΓ.rf T) h' h (hΔ χ₀ hχ₀))
      List.mem_cons_self
    have hmem : (⟨τ, WFF.all T (WFF.bindFree v hfτ hsτ T (WFF.mono (h.insert (.free v) T)
        (WFF.subst (VarSymb.renameIdx ι u v) (θ.rename u v T hvΓ.rf)
          (Subst.ok_rename hθ T hvΓ.rf) (Subst.coh_rename hθ hc hu T hvΓ.rf)
          (hΓ.insertFree u T) Ctx.NoSlots.slots φ)))⟩ : LF σ Γ₀ D) ∈ Θ' := by
      rw [← WFF.mono_bindFree h hvΓ hfτ hΓ' hsτ T,
        ← WFF.subst_bindFree θ hθ hc hΓ hΓ' hu hvΓ T φ]
      exact hφ
    have d' : GKN σ Γ₀ n _ (Seq.mono hk Δ')
        (⟨τ, WFF.mono hle (WFF.mono (h.insert (.free v) T)
          (WFF.subst (VarSymb.renameIdx ι u v) (θ.rename u v T hvΓ.rf)
            (Subst.ok_rename hθ T hvΓ.rf) (Subst.coh_rename hθ hc hu T hvΓ.rf)
            (hΓ.insertFree u T) Ctx.NoSlots.slots φ))⟩ :: Seq.mono hk Θ') := by
      rw [WFF.mono_mono]
      exact d
    exact ⟨_, .allR τ hsτ v T hv hle hmem d'⟩
  case all_elim Γ _ Δ T φ a t p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
    have hsτ := Tree.ctxAt_slots hs0 hok τ
    have hφ' : (⟨τ, WFF.instantiate hsτ (Term.mono h (Term.subst ι θ hθ hc t))
        (WFF.mono (h.insert (.bnd 0) T) (WFF.subst (VarSymb.shiftSlot ι 0 0)
          (θ.under 0 0 T hΓ'.rf) (Subst.ok_under hθ T hΓ'.rf)
          (Subst.coh_under hθ hc hΓ T hΓ'.rf) (hΓ.insert T) (hΓ'.insert T) φ))⟩ :
          LF σ Γ₀ D) ∈ Θ' := by
      rw [← WFF.mono_instantiate h hΓ' hsτ, ← WFF.subst_instantiate θ hθ hc hΓ hΓ' t φ]
      exact hφ
    obtain ⟨n, d⟩ := ident hok _ (Δ := ⟨τ, _⟩ ::
      ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (.all T φ))⟩ :: Δ')
      (Θ := Θ') List.mem_cons_self hφ'
    exact cutE hok hW τ _ (ih θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (.all T φ))⟩ :: Θ') hΔ
      List.mem_cons_self) ⟨_, .allL τ hsτ T _ List.mem_cons_self d⟩
  case ex_intro Γ _ Δ T φ a t p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
    have hsτ := Tree.ctxAt_slots hs0 hok τ
    obtain ⟨n, d⟩ := ih θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.instantiate hsτ (Term.mono h (Term.subst ι θ hθ hc t))
        (WFF.mono (h.insert (.bnd 0) T) (WFF.subst (VarSymb.shiftSlot ι 0 0)
          (θ.under 0 0 T hΓ'.rf) (Subst.ok_under hθ T hΓ'.rf)
          (Subst.coh_under hθ hc hΓ T hΓ'.rf) (hΓ.insert T) (hΓ'.insert T) φ))⟩ :: Θ') hΔ
      (by
        rw [WFF.subst_instantiate θ hθ hc hΓ hΓ' t φ, WFF.mono_instantiate h hΓ' hsτ]
        exact List.mem_cons_self)
    exact ⟨_, .exR τ hsτ T _ hφ d⟩
  case ex_elim Γ _ Δ u T hu φ ψ p q ihp ihq =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
    obtain ⟨v, hv⟩ := exists_treeFresh (Γ₀ := Γ₀) D
    have hfτ := hv.at τ
    have hvΓ : Γ'.RootFresh (.free v) := Ctx.RootFresh.of_le h hfτ
    have hk := Tree.ctxAt_addBirth hv τ T
    have hle := Tree.insert_le_addBirth (D := D) (Γ₀ := Γ₀) hv τ T
    have hsτ := Tree.ctxAt_slots hs0 hok τ
    have h' : (Γ'.insert (.free v) T).Le ((D.addBirth τ (.free v) T).ctxAt Γ₀ τ) :=
      (h.insert (.free v) T).trans hle
    have hmem : (⟨τ, WFF.ex T (WFF.bindFree v hfτ hsτ T (WFF.mono (h.insert (.free v) T)
        (WFF.subst (VarSymb.renameIdx ι u v) (θ.rename u v T hvΓ.rf)
          (Subst.ok_rename hθ T hvΓ.rf) (Subst.coh_rename hθ hc hu T hvΓ.rf)
          (hΓ.insertFree u T) Ctx.NoSlots.slots φ)))⟩ : LF σ Γ₀ D) ∈
        ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots
          (.ex T (WFF.bindFree u hu Ctx.NoSlots.slots T φ)))⟩ :: Δ' := by
      rw [← WFF.mono_bindFree h hvΓ hfτ hΓ' hsτ T,
        ← WFF.subst_bindFree θ hθ hc hΓ hΓ' hu hvΓ T φ]
      exact List.mem_cons_self
    obtain ⟨n, d⟩ := ihq (θ.rename u v T hvΓ.rf) (Subst.ok_rename hθ T hvΓ.rf)
      (Subst.coh_rename hθ hc hu T hvΓ.rf) (hΓ.insertFree u T) (hok.addBirth hv τ T)
      (hW.addBirth hv τ T) h' hr
      (Δ' := ⟨τ, WFF.mono h' (WFF.subst (VarSymb.renameIdx ι u v) (θ.rename u v T hvΓ.rf)
        (Subst.ok_rename hθ T hvΓ.rf) (Subst.coh_rename hθ hc hu T hvΓ.rf)
        (hΓ.insertFree u T) Ctx.NoSlots.slots φ)⟩ :: Seq.mono hk
          (⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots
            (.ex T (WFF.bindFree u hu Ctx.NoSlots.slots T φ)))⟩ :: Δ'))
      (Θ' := Seq.mono hk Θ')
      (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact List.mem_cons_self
        · obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
          rw [WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hvΓ T χ₀]
          exact List.mem_cons_of_mem _ (mem_mono_mono hk (Ctx.le_insert hvΓ.rf T) h' h
            (List.mem_cons_of_mem _ (hΔ χ₀ hχ₀))))
      (by
        rw [WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hvΓ T ψ]
        exact mem_mono_mono hk (Ctx.le_insert hvΓ.rf T) h' h hφ)
    have d' : GKN σ Γ₀ n _ (⟨τ, WFF.mono hle (WFF.mono (h.insert (.free v) T)
        (WFF.subst (VarSymb.renameIdx ι u v) (θ.rename u v T hvΓ.rf)
          (Subst.ok_rename hθ T hvΓ.rf) (Subst.coh_rename hθ hc hu T hvΓ.rf)
          (hΓ.insertFree u T) Ctx.NoSlots.slots φ))⟩ :: Seq.mono hk
            (⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots
              (.ex T (WFF.bindFree u hu Ctx.NoSlots.slots T φ)))⟩ :: Δ')) (Seq.mono hk Θ') := by
      rw [WFF.mono_mono]
      exact d
    exact cutE hok hW τ _ (ihp θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots
        (.ex T (WFF.bindFree u hu Ctx.NoSlots.slots T φ)))⟩ :: Θ') hΔ List.mem_cons_self)
      ⟨_, .exL τ hsτ v T hv hle hmem d'⟩
  case eq_intro Γ Δ t =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    exact ⟨_, .ref τ (Term.mono h (Term.subst ι θ hθ hc t))
      (.ax (n := 0) τ (.eq (Term.mono h (Term.subst ι θ hθ hc t))
        (Term.mono h (Term.subst ι θ hθ hc t))) trivial List.mem_cons_self hφ)⟩
  case eq_elim Γ _ Δ φ t s p q ihp ihq =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
    have hsτ := Tree.ctxAt_slots hs0 hok τ
    have eT := (congrArg (WFF.mono h) (WFF.subst_instantiate θ hθ hc hΓ hΓ' t φ)).trans
      (WFF.mono_instantiate h hΓ' hsτ _ _)
    have eS := (congrArg (WFF.mono h) (WFF.subst_instantiate θ hθ hc hΓ hΓ' s φ)).trans
      (WFF.mono_instantiate h hΓ' hsτ _ _)
    refine cutE hok hW τ _ (ihq θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots
        (WFF.instantiate Ctx.NoSlots.slots t φ))⟩ :: Θ') hΔ List.mem_cons_self) ?_
    refine cutE hok hW τ (WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (.eq t s)))
      (ihp θ hθ hc hΓ hok hW h hr (fun χ hχ => List.mem_cons_of_mem _ (hΔ χ hχ))
        List.mem_cons_self) ?_
    refine cutE hok hW τ (.eq (Term.mono h (Term.subst ι θ hθ hc s))
      (Term.mono h (Term.subst ι θ hθ hc t)))
      (eq_symm hok _ _ List.mem_cons_self List.mem_cons_self) ?_
    refine replace hok (WFF.mono (h.insert (.bnd 0) .Var) (WFF.subst (VarSymb.shiftSlot ι 0 0)
      (θ.under 0 0 .Var hΓ'.rf) (Subst.ok_under hθ .Var hΓ'.rf)
      (Subst.coh_under hθ hc hΓ .Var hΓ'.rf) (hΓ.insert .Var) (hΓ'.insert .Var) φ))
      (Term.mono h (Term.subst ι θ hθ hc t))
      (Term.mono h (Term.subst ι θ hθ hc s)) (List.mem_cons_of_mem _ List.mem_cons_self)
      List.mem_cons_self ?_ ?_
    · rw [← eT]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [← eS]
      exact hφ
  case pair_elim Γ₂ _ A B u₁ u₂ z hu hz₁ hu₁ hu₂ hzf Δ φ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hΓ₂ : Γ₂.SlotsFrom 0 := Ctx.NoSlots.slots
    have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
    have key := fun χ => WFF.subst_bindPair u₁ u₂ z hu hz₁ hu₁ hu₂ hzf hΓ₂ hΓ' A B θ hθ hc χ
    exact ih (θ.pairSplit u₁ u₂ z) (Subst.ok_pairSplit hzf hθ)
      (Subst.coh_pairSplit hu hz₁ hu₁ hu₂ hzf hθ hc) ((hΓ₂.insertFree u₁ A).insertFree u₂ B) hok
      hW h hr (fun χ hχ => by rw [← key]; exact hΔ _ (List.mem_map_of_mem hχ))
      (by rw [← key]; exact hφ)
  case K_box Γ Δ φ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    obtain ⟨k, hv⟩ := exists_vacant τ D Δ' Θ'
    have hcv := hv.edge _ (List.suffix_refl _)
    have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hcv EdgeKind.box
    have hok' := hok.addEdge hcv .box
    have hle := Tree.boxIn_le_addEdge (Γ₀ := Γ₀) hcv hv.birthsAt hv.opensAt
    have he : (D.addEdge (k :: τ) .box).edge (k :: τ) = some .box := by
      rw [Tree.edge_addEdge, if_pos rfl]
    have hcL := Tree.boxIn_le_child hok' k τ
    have a : Γ'.boxIn.Le ((D.addEdge (k :: τ) .box).ctxAt Γ₀ τ).boxIn := (h.trans (hk τ)).boxIn
    obtain ⟨m, d⟩ := boxL_list (Tree.ctxAt_slots hs0 hok' τ) he hcL a
      (Θ := ⟨k :: τ, WFF.mono hle (WFF.mono h.boxIn (WFF.subst ι θ.box (Subst.ok_box hθ)
        (Subst.coh_box hθ hc) hΓ.boxIn Ctx.NoSlots.slots φ))⟩ :: Seq.mono hk Θ')
      (Δ.map (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
        Ctx.NoSlots.slots)) (Δ := Seq.mono hk Δ')
      (fun χ hχ => by
        obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
        have hm := mem_mono_mono hk h (hk τ) h (hΔ (WFF.box χ₀) (List.mem_map_of_mem hχ₀))
        refine (congrArg (· ∈ Seq.mono hk Δ') (congrArg (Sigma.mk τ) ?_)).mp hm
        change WFF.box (WFF.mono _ (WFF.mono _ _)) = _
        rw [WFF.mono_mono])
      (fun Δ'' _ hL => ih θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hok'
        (hW.addEdge hcv .box (fun _ _ _ _ he => by cases he)) (a.trans hcL)
        (Tree.reach_cons (reach_addEdge _ hr) (by rw [he]; exact Option.some_ne_none _))
        (fun χ hχ => hL _ (List.mem_map_of_mem hχ))
            (by rw [WFF.mono_mono]; exact List.mem_cons_self))
    exact ⟨_, .boxR τ k hv hle hφ d⟩
  case K_dia Γ x hx Δ₁ Δ₂ φ ψ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
    have hwx : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
      hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
    have hwxτ : ∃ X, (D.ctxAt Γ₀ τ).ref (ι x) = some (.VTypeDia X) :=
      hwx.imp fun _ hX => h.ref hX
    obtain ⟨k, hv⟩ := exists_vacant τ D Δ' Θ'
    have hcv := hv.edge _ (List.suffix_refl _)
    have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hcv (EdgeKind.dia (ι x))
    have hok' := hok.addEdge hcv (.dia (ι x))
    have hW' : (D.addEdge (k :: τ) (.dia (ι x))).WitOK Γ₀ :=
      hW.addEdge hcv (.dia (ι x)) (fun j ρ y hj he => by
        cases hj
        cases he
        exact hwxτ)
    have hle := Tree.diaIn_le_addEdge (Γ₀ := Γ₀) hcv hv.birthsAt hv.opensAt (ι x)
    have he : (D.addEdge (k :: τ) (.dia (ι x))).edge (k :: τ) = some (.dia (ι x)) := by
      rw [Tree.edge_addEdge, if_pos rfl]
    have hwx' : ∃ X, ((D.addEdge (k :: τ) (.dia (ι x))).ctxAt Γ₀ τ).ref (ι x) =
        some (.VTypeDia X) := hwxτ.imp fun _ hX => (hk τ).ref hX
    have hf : (EdgeKind.dia (ι x)).Fits ((D.addEdge (k :: τ) (.dia (ι x))).ctxAt Γ₀ (k :: τ))
        (.dia (ι x)) := .of_compat rfl
    have hcL₂ := Tree.diaIn_le_fit hok' he hf
    have hcL := Tree.boxIn_le_child hok' k τ
    have hsτ' := Tree.ctxAt_slots hs0 hok' τ
    have a₁ : Γ'.boxIn.Le ((D.addEdge (k :: τ) (.dia (ι x))).ctxAt Γ₀ τ).boxIn :=
      (h.trans (hk τ)).boxIn
    have a₂ : (Γ'.diaIn (ι x)).Le
        (((D.addEdge (k :: τ) (.dia (ι x))).ctxAt Γ₀ τ).diaIn (ι x)) :=
      (h.trans (hk τ)).diaIn (ι x)
    obtain ⟨m, d⟩ : ∃ m, GKN σ Γ₀ m _
        (⟨k :: τ, WFF.mono hle (WFF.mono (h.diaIn (ι x)) (WFF.subst ι (θ.dia x (ι x))
          (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) (hΓ.diaIn x) Ctx.NoSlots.slots
            ψ))⟩ :: Seq.mono hk Δ')
        (⟨k :: τ, WFF.mono hcL₂ (WFF.mono ((hk τ).diaIn (ι x)) (WFF.mono (h.diaIn (ι x))
          (WFF.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
            (hΓ.diaIn x) Ctx.NoSlots.slots φ)))⟩ :: Seq.mono hk Θ') := by
      refine boxL_list hsτ' he hcL a₁ (Δ₁.map (WFF.subst ι θ.box (Subst.ok_box hθ)
        (Subst.coh_box hθ hc) hΓ.boxIn Ctx.NoSlots.slots)) ?_ ?_
      · intro χ hχ
        obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
        have hm := mem_mono_mono hk h (hk τ) h (hΔ (WFF.box χ₀)
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hχ₀))))
        refine List.mem_cons_of_mem _
          ((congrArg (· ∈ Seq.mono hk Δ') (congrArg (Sigma.mk τ) ?_)).mp hm)
        change WFF.box (WFF.mono _ (WFF.mono _ _)) = _
        rw [WFF.mono_mono]
      · intro Δ₁' hsub₁ hL₁
        refine boxx_list hsτ' hwx' he hcL₂ a₂ (Δ₂.map (WFF.subst ι (θ.dia x (ι x))
          (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) (hΓ.diaIn x) Ctx.NoSlots.slots))
          ?_ ?_
        · intro δ hδ
          obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
          have hm := mem_mono_mono hk h (hk τ) h (hΔ (WFF.boxx x hx δ₀)
            (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hδ₀))))
          refine hsub₁ (List.mem_cons_of_mem _
            ((congrArg (· ∈ Seq.mono hk Δ') (congrArg (Sigma.mk τ) ?_)).mp hm))
          change WFF.boxx (ι x) _ (WFF.mono _ (WFF.mono _ _)) = _
          rw [WFF.mono_mono]
        · intro Δ₂' Θ₂' hsub₂ hsubΘ hL₂
          refine ih (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
            (hΓ.diaIn x) hok' hW' (a₂.trans hcL₂)
            (Tree.reach_cons (reach_addEdge _ hr) (by rw [he]; exact Option.some_ne_none _))
            (fun χ hχ => ?_) ?_
          · rcases List.mem_cons.mp hχ with rfl | hχ
            · have hm := hsub₂ (hsub₁ List.mem_cons_self)
              rwa [WFF.mono_mono] at hm
            · rcases List.mem_append.mp hχ with hχ | hχ
              · exact hL₂ _ (List.mem_map_of_mem hχ)
              · obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
                rw [WFF.subst_diaIn_mono θ hθ hc hx hw hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots,
                  WFF.mono_mono]
                exact hsub₂ (hL₁ _ (List.mem_map_of_mem hχ₀))
          · have hm := hsubΘ List.mem_cons_self
            rwa [WFF.mono_mono, WFF.mono_mono] at hm
    exact ⟨_, .diaL τ k (ι x) hwxτ hv hle (hΔ _ List.mem_cons_self)
      (diaR₁ τ k (.dia (ι x)) (ι x) hsτ' hwx' he hf hcL₂ (mem_mono_mono hk h (hk τ) h hφ) d)⟩
  case dia_bot Γ Δ x hx p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
    have hwx : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
      hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
    have hwxτ : ∃ X, (D.ctxAt Γ₀ τ).ref (ι x) = some (.VTypeDia X) :=
      hwx.imp fun _ hX => h.ref hX
    refine cutE hok hW τ _ (ih θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (.dia x hx .bot))⟩ :: Θ')
      hΔ List.mem_cons_self) ?_
    obtain ⟨k, hv⟩ := exists_vacant τ D
      (⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (.dia x hx .bot))⟩ :: Δ') Θ'
    have hcv := hv.edge _ (List.suffix_refl _)
    have hle := Tree.diaIn_le_addEdge (Γ₀ := Γ₀) hcv hv.birthsAt hv.opensAt (ι x)
    exact ⟨_, .diaL τ k (ι x) hwxτ hv hle List.mem_cons_self
      (.botL (n := 0) (k :: τ) List.mem_cons_self)⟩
  case D_box Γ Δ hD p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    refine cutE hok hW τ _ (ih θ hθ hc hΓ hok hW h hr
      (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (.box .bot))⟩ :: Θ')
      hΔ List.mem_cons_self) ?_
    obtain ⟨k, hv⟩ := exists_vacant τ D
      (⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (.box .bot))⟩ :: Δ') Θ'
    have hcv := hv.edge _ (List.suffix_refl _)
    have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hcv EdgeKind.box
    have hok' := hok.addEdge hcv .box
    have he : (D.addEdge (k :: τ) .box).edge (k :: τ) = some .box := by
      rw [Tree.edge_addEdge, if_pos rfl]
    exact ⟨_, .serial hD τ k hv (boxL₁ τ k .box (Tree.ctxAt_slots hs0 hok' τ) he
      (Tree.boxIn_le_child hok' k τ) (List.mem_map_of_mem (f := fun p : LF σ Γ₀ D =>
        (⟨p.1, WFF.mono (hk p.1) p.2⟩ : LF σ Γ₀ _)) List.mem_cons_self)
      (.botL (n := 0) (k :: τ) List.mem_cons_self))⟩
  case K_opt Γ hO κ y hy Δ₁ Δ₂ φ ψ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    cases κ with
    | ident =>
        have hwy : ∃ X, Γ'.witT (ι y) = some X :=
          hy.elim fun X hX => by
            obtain ⟨hT, hO', hr⟩ := Ctx.witT_spec hX
            obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ hr) (hc y _ hr [] (by up_free))
            exact ⟨Y, Ctx.witT_of hT hO' hY⟩
        obtain ⟨X, hX⟩ := id hy
        have hθy := Subst.ok_optInT hθ hX (hc y _ (Ctx.witT_spec hX).2.2 [] (by up_free))
        have hcy := Subst.coh_optInT hθ hc hX
        refine optK hO hok hW h hr .ident (ι y) hwy
          (WFF.subst ι (θ.optInT y (ι y)) hθy hcy (hΓ.optInT y) Ctx.NoSlots.slots ψ)
          (WFF.subst ι (θ.optInT y (ι y)) hθy hcy (hΓ.optInT y) Ctx.NoSlots.slots φ)
          (Δ₂.map (WFF.subst ι (θ.optInT y (ι y)) hθy hcy (hΓ.optInT y) Ctx.NoSlots.slots))
          (Δ₁.map (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots)) (hΔ _ List.mem_cons_self)
          ?_ ?_ hφ ?_
        · intro δ hδ
          obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
          exact hΔ _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hδ₀)))
        · intro δ hδ
          obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
          exact hΔ _ (List.mem_cons_of_mem _ (List.mem_append_right _ hδ₀))
        · intro D' hok' hW' h' hr' Δ'' Θ'' hψ' hL₂ hL₁ hφ'
          refine ih (θ.optInT y (ι y)) hθy hcy (hΓ.optInT y) hok' hW' h' hr' (fun χ hχ => ?_) hφ'
          rcases List.mem_cons.mp hχ with rfl | hχ
          · exact hψ'
          rcases List.mem_append.mp hχ with hχ | hχ
          · exact hL₂ _ (List.mem_map_of_mem hχ)
          · obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
            rw [WFF.subst_optInT_mono θ hθ hc hX hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots χ₀]
            exact hL₁ _ (List.mem_map_of_mem hχ₀)
    | arrow =>
        obtain ⟨X, hX⟩ := id hy
        have hwt : (θ.wit y).isWit = true := Subst.NoOptVal.isWit hθ hO hX
        have hwy : ∃ X, Γ'.wit (ι y) = some X :=
          WitE.wit_of (hθ.wit hO y X hX) hwt (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free))
        have hθy := Subst.ok_optIn hθ hO hX (hc.wit hO y X hX [] (WitE.lands_nil hwt)
            (by up_free)) hwt
        have hcy := Subst.coh_optIn hθ hc hO hX hwt
        have e := fun χ => WFF.subst_optx_wit ι θ hθ hc hΓ Ctx.NoSlots.slots hO y hy χ hwt
        refine optK hO hok hW h hr .arrow (ι y) hwy
          (WFF.subst ι (θ.optIn y (ι y)) hθy hcy (hΓ.optIn y) Ctx.NoSlots.slots ψ)
          (WFF.subst ι (θ.optIn y (ι y)) hθy hcy (hΓ.optIn y) Ctx.NoSlots.slots φ)
          (Δ₂.map (WFF.subst ι (θ.optIn y (ι y)) hθy hcy (hΓ.optIn y) Ctx.NoSlots.slots))
          (Δ₁.map (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots)) ?_ ?_ ?_ ?_ ?_
        · have hm := hΔ _ List.mem_cons_self
          rw [e] at hm
          exact hm
        · intro δ hδ
          obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
          have hm := hΔ _ (List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_map_of_mem hδ₀)))
          change (⟨τ, WFF.mono h (WFF.imp (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots
            (WFF.optx hO .arrow y hy δ₀.neg)) .bot)⟩ : LF σ Γ₀ D) ∈ Δ' at hm
          rw [e] at hm
          exact hm
        · intro δ hδ
          obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
          exact hΔ _ (List.mem_cons_of_mem _ (List.mem_append_right _ hδ₀))
        · rw [e] at hφ
          exact hφ
        · intro D' hok' hW' h' hr' Δ'' Θ'' hψ' hL₂ hL₁ hφ'
          refine ih (θ.optIn y (ι y)) hθy hcy (hΓ.optIn y) hok' hW' h' hr' (fun χ hχ => ?_) hφ'
          rcases List.mem_cons.mp hχ with rfl | hχ
          · exact hψ'
          rcases List.mem_append.mp hχ with hχ | hχ
          · exact hL₂ _ (List.mem_map_of_mem hχ)
          · obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
            rw [WFF.subst_optIn_mono θ hθ hc hO hX hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots hwt χ₀]
            exact hL₁ _ (List.mem_map_of_mem hχ₀)
  case opt_bot Γ Δ hO κ y hy p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    cases κ with
    | ident =>
        have hwy : ∃ X, Γ'.witT (ι y) = some X :=
          hy.elim fun X hX => by
            obtain ⟨hT, hO', hr⟩ := Ctx.witT_spec hX
            obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ hr) (hc y _ hr [] (by up_free))
            exact ⟨Y, Ctx.witT_of hT hO' hY⟩
        refine cutE hok hW τ _ (ih θ hθ hc hΓ hok hW h hr hΔ
          (Θ' := ⟨τ, WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots
            (.optx hO .ident y hy .bot))⟩ :: Θ') List.mem_cons_self) ?_
        exact optBotL hO .ident (ι y)
          (hwy.imp fun _ hX => h.witK (show Γ'.witK .ident (ι y) = some _ from hX))
          List.mem_cons_self
    | arrow =>
        obtain ⟨X, hX⟩ := id hy
        have hwt : (θ.wit y).isWit = true := Subst.NoOptVal.isWit hθ hO hX
        have hwy : ∃ X, Γ'.wit (ι y) = some X :=
          WitE.wit_of (hθ.wit hO y X hX) hwt (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free))
        have e := WFF.subst_optx_wit ι θ hθ hc hΓ Ctx.NoSlots.slots hO y hy .bot hwt
        refine cutE hok hW τ (WFF.optx hO .arrow (ι y)
          (hwy.imp fun _ hX => h.witK (show Γ'.witK .arrow (ι y) = some _ from hX)) .bot)
              (ih θ hθ hc hΓ hok hW h hr hΔ
          (by rw [e]; exact List.mem_cons_self)) (optBotL hO .arrow (ι y) _ List.mem_cons_self)
  case opt_reopen Γ Δ hO κ y hy ψ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    cases κ with
    | ident =>
        obtain ⟨X, hX, hXd⟩ := id hy
        have hop : Γ'.Opened .ident (ι y) :=
          hy.elim fun X h => hc.openedToT y X (ι y) h.1 h.2 (hc y _ (Ctx.witT_spec h.1).2.2 []
              (by up_free))
        have e : WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots
            (.optx hO .ident y (hy.imp fun _ h => h.1) (WFF.mono (Ctx.le_optInK Γ .ident y) ψ))) =
            WFF.mono h (WFF.optx hO .ident (ι y) (hop.imp fun _ h => h.1)
              (WFF.mono (Ctx.le_optInK Γ' .ident (ι y))
                (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots ψ))) :=
          congrArg (WFF.mono h) (congrArg (WFF.optx hO .ident (ι y) _)
            (WFF.subst_optInT_mono θ hθ hc hX hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots ψ))
        rw [e] at hφ
        exact reopenAt hO h .ident (ι y) hop _ hφ (ih θ hθ hc hΓ hok hW h hr hΔ List.mem_cons_self)
    | arrow =>
        obtain ⟨X, hX, hXd⟩ := id hy
        have hwt : (θ.wit y).isWit = true := Subst.NoOptVal.isWit hθ hO hX
        have hop : Γ'.Opened .arrow (ι y) :=
          hc.openedTo hO y X (ι y) hX hXd (hc.wit hO y X hX [] (WitE.lands_nil hwt)
              (by up_free)) hwt
        have e : WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots
            (.optx hO .arrow y (hy.imp fun _ h => h.1) (WFF.mono (Ctx.le_optInK Γ .arrow y) ψ))) =
            WFF.mono h (WFF.optx hO .arrow (ι y) (hop.imp fun _ h => h.1)
              (WFF.mono (Ctx.le_optInK Γ' .arrow (ι y))
                (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots ψ))) := by
          rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ _ hwt,
            WFF.subst_optIn_mono θ hθ hc hO hX hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots hwt ψ]
        rw [e] at hφ
        exact reopenAt hO h .arrow (ι y) hop _ hφ (ih θ hθ hc hΓ hok hW h hr hΔ List.mem_cons_self)
  case dia_opt Γ Δ hO u hu φ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hw : (θ.at u).idxAlong [] = ι u := hu.elim fun _ hX => hc u _ hX [] (by up_free)
    have hwu : ∃ X, Γ'.ref (ι u) = some (.VTypeDia X) :=
      hu.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
    have hwuτ : ∃ X, (D.ctxAt Γ₀ τ).ref (ι u) = some (.VTypeDia X) :=
      hwu.imp fun _ hX => h.ref hX
    have e : WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (WFF.diaOpt hO u hu φ)) =
        (WFF.box (WFF.fold hO (ι u) hwuτ (WFF.mono (h.diaIn (ι u))
          (WFF.subst ι (θ.dia u (ι u)) (Subst.ok_dia hθ hu hw) (Subst.coh_dia hθ hc hu)
            (hΓ.diaIn u) Ctx.NoSlots.slots φ)) ModalSys.KeepOff.keepOff).neg).neg := by
      rw [WFF.subst_diaOpt θ hθ hc hO hu hw hwu hΓ Ctx.NoSlots.slots φ,
        WFF.diaOpt_arrow hO (ι u) hwu _ ModalSys.KeepOff.keepOff,
        WFF.fold_mono hO h (ι u) hwu hwuτ _ ModalSys.KeepOff.keepOff]
      rfl
    rw [e] at hφ
    exact oDiaL hO hok hW (ι u) hwuτ _ hφ (ih θ hθ hc hΓ hok hW h hr hΔ List.mem_cons_self)
  case opt_dia Γ Δ hO u hu φ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hw : (θ.at u).idxAlong [] = ι u := hu.elim fun _ hX => hc u _ hX [] (by up_free)
    have hwu : ∃ X, Γ'.ref (ι u) = some (.VTypeDia X) :=
      hu.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
    have hwuτ : ∃ X, (D.ctxAt Γ₀ τ).ref (ι u) = some (.VTypeDia X) :=
      hwu.imp fun _ hX => h.ref hX
    have e : WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (WFF.diaOpt hO u hu φ)) =
        (WFF.box (WFF.fold hO (ι u) hwuτ (WFF.mono (h.diaIn (ι u))
          (WFF.subst ι (θ.dia u (ι u)) (Subst.ok_dia hθ hu hw) (Subst.coh_dia hθ hc hu)
            (hΓ.diaIn u) Ctx.NoSlots.slots φ)) ModalSys.KeepOff.keepOff).neg).neg := by
      rw [WFF.subst_diaOpt θ hθ hc hO hu hw hwu hΓ Ctx.NoSlots.slots φ,
        WFF.diaOpt_arrow hO (ι u) hwu _ ModalSys.KeepOff.keepOff,
        WFF.fold_mono hO h (ι u) hwu hwuτ _ ModalSys.KeepOff.keepOff]
      rfl
    refine oDiaR hO hok hW (ι u) hwuτ _ hφ ?_
    rw [← e]
    exact ih θ hθ hc hΓ hok hW h hr hΔ List.mem_cons_self
  case T_box Γ _ hT Δ φ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hsτ := Tree.ctxAt_slots hs0 hok τ
    rw [← WFF.collapse_subst (Ctx.collapses_boxIn_self hT _) (Ctx.collapses_boxIn_self hT Γ')
      θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) θ hθ hc hΓ.boxIn hΓ Ctx.NoSlots.slots
      Ctx.NoSlots.slots (Subst.corr_box_self hT hθ) φ fun _ => Subst.corrW_box_self hT hθ,
      ← WFF.collapse_mono (Ctx.collapses_boxIn_self hT Γ') (Ctx.collapses_boxIn_self hT _)
        h.boxIn h Ctx.NoSlots.slots hsτ.boxIn] at hφ
    refine cutE hok hW τ (WFF.box (WFF.mono h.boxIn (WFF.subst ι θ.box (Subst.ok_box hθ)
      (Subst.coh_box hθ hc) hΓ.boxIn Ctx.NoSlots.slots φ)))
      (ih θ hθ hc hΓ hok hW h hr hΔ List.mem_cons_self) ?_
    obtain ⟨m, d⟩ := ident hok _ (Δ := ⟨τ, WFF.collapse (Ctx.collapses_boxIn_self hT _) hsτ.boxIn
        (WFF.mono h.boxIn (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
          Ctx.NoSlots.slots φ))⟩ :: ⟨τ, WFF.box (WFF.mono h.boxIn (WFF.subst ι θ.box
            (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn Ctx.NoSlots.slots φ))⟩ :: Δ')
      List.mem_cons_self hφ
    exact ⟨_, .TL hT τ hsτ List.mem_cons_self d⟩
  case four_box Γ _ hF Δ φ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hsτ := Tree.ctxAt_slots hs0 hok τ
    have e := subst_cp4 θ hθ hc hΓ [φ]
    simp only [cp4, dif_pos hF, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    set φs := WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
      Ctx.NoSlots.slots φ
    have e' : WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots
        (.box (.box (WFF.shift (Ctx.shifts_boxIn_boxIn hF Γ) Ctx.NoSlots.slots φ)))) =
        .box (.box (WFF.shift (Ctx.shifts_boxIn_boxIn hF _) hsτ.boxIn
          (WFF.mono h.boxIn φs))) := by
      rw [WFF.shift_mono (Ctx.shifts_boxIn_boxIn hF Γ') (Ctx.shifts_boxIn_boxIn hF _) h.boxIn
        h.boxIn.boxIn Ctx.NoSlots.slots hsτ.boxIn φs]
      exact congrArg (fun χ => WFF.mono h (WFF.box χ)) e
    rw [e'] at hφ
    exact fourBoxAt hF hok hW hsτ _ hφ (ih θ hθ hc hΓ hok hW h hr hΔ List.mem_cons_self)
  case four_dia Γ _ hF Δ x hx φ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hsτ := Tree.ctxAt_slots hs0 hok τ
    have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
    have hwx : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
      hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
    have hwxτ : ∃ X, (D.ctxAt Γ₀ τ).ref (ι x) = some (.VTypeDia X) :=
      hwx.imp fun _ hX => h.ref hX
    have e := subst_keepDia θ hθ hc hΓ hF (WFF.dia x hx φ.neg)
    simp only [WFF.keepDia, List.map_cons, List.map_nil] at e
    set φs := WFF.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
      (hΓ.diaIn x) Ctx.NoSlots.slots φ
    have e' : WFF.mono h (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots
        (.box (WFF.boxx (.step x .keep) (Ctx.exists_keep_dia hF hx)
          (WFF.shift (Ctx.shifts_diaIn_keep hF Γ x) Ctx.NoSlots.slots φ)))) =
        .box (WFF.boxx (.step (ι x) .keep) (Ctx.exists_keep_dia hF hwxτ)
          (WFF.shift (Ctx.shifts_diaIn_keep hF _ (ι x)) (hsτ.diaIn (ι x))
            (WFF.mono (h.diaIn (ι x)) φs))) := by
      rw [WFF.shift_mono (Ctx.shifts_diaIn_keep hF Γ' (ι x)) (Ctx.shifts_diaIn_keep hF _ (ι x))
        (h.diaIn (ι x)) (h.boxIn.diaIn (.step (ι x) .keep)) Ctx.NoSlots.slots (hsτ.diaIn (ι x))
        φs]
      exact congrArg (fun χ => WFF.mono h (WFF.box (WFF.neg χ))) (List.cons.inj e).1
    rw [e'] at hφ
    exact fourDiaAt hF hok hW hsτ (ι x) hwxτ _ hφ
      (ih θ hθ hc hΓ hok hW h hr hΔ List.mem_cons_self)
  case D_ex Γ Δ hDS =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    obtain ⟨v, hv⟩ := exists_treeFresh (Γ₀ := Γ₀) D
    have hsτ := Tree.ctxAt_slots hs0 hok τ
    have e := ExistKind.ax_poss (σ := σ) hDS (hv.at τ) hsτ
    obtain ⟨m, d⟩ := ident hok WFF.somePoss (Δ := ⟨τ, WFF.somePoss⟩ :: Δ') (Θ := Θ')
      List.mem_cons_self hφ
    rw [← e] at d
    exact ⟨_, .exist τ hr hsτ (.poss hDS) v hv d⟩
  case T_dia Γ _ hT hS A a t c hcf Δ φ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hO := ModalSys.TNeedsOpt.tOpt hT
    have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
    obtain ⟨v, hv⟩ := exists_treeFresh (Γ₀ := Γ₀) D
    have hfτ := hv.at τ
    have hvΓ : Γ'.RootFresh (.free v) := Ctx.RootFresh.of_le h hfτ
    have hk := Tree.ctxAt_addBirth hv τ (.VTypeDia A)
    have hle := Tree.insert_le_addBirth (D := D) (Γ₀ := Γ₀) hv τ (.VTypeDia A)
    have hsτ := Tree.ctxAt_slots hs0 hok τ
    have h' : (Γ'.insert (.free v) (.VTypeDia A)).Le
        ((D.addBirth τ (.free v) (.VTypeDia A)).ctxAt Γ₀ τ) :=
      (h.insert (.free v) _).trans hle
    set K : ExistKind σ (D.ctxAt Γ₀ τ) (.VTypeDia A) :=
      ((ExistKind.real hT hS hO A t).subst θ hθ hc).mono h
    have eH : WFF.mono h' (WFF.subst (VarSymb.renameIdx ι c v)
        (θ.rename c v (.VTypeDia A) hvΓ.rf) (Subst.ok_rename hθ _ hvΓ.rf)
        (Subst.coh_rename hθ hc hcf _ hvΓ.rf) (hΓ.insertFree c _) Ctx.NoSlots.slots
        (WFF.realHyp hT (.root (.free c)) (Ctx.ref_insert_root Γ (.free c) (.VTypeDia A))
          (Term.weaken hcf.rf (.VTypeDia A) t))) = WFF.mono hle (K.hyp v hfτ) := by
      rw [show WFF.realHyp hT (.root (.free c)) (Ctx.ref_insert_root Γ (.free c) (.VTypeDia A))
          (Term.weaken hcf.rf (.VTypeDia A) t) = (ExistKind.real hT hS hO A t).hyp c hcf
          from WFF.realHyp_opt hT hO _ _ _,
        WFF.subst_congr _ _ _ (Subst.ok_renameTm hθ _ hvΓ.rf) _
          (Subst.coh_renameTm hθ hc hcf _ hvΓ.rf) _ _ (Subst.sim_rename_renameTm _ _ _ _ _) _,
        ExistKind.subst_hyp θ hθ hc hΓ hΓ' hcf hvΓ]
      exact (WFF.mono_mono _ hle _).symm.trans
        (congrArg (WFF.mono hle) (ExistKind.hyp_mono h _ v hvΓ hfτ))
    obtain ⟨n, d⟩ := ih (θ.rename c v _ hvΓ.rf) (Subst.ok_rename hθ _ hvΓ.rf)
      (Subst.coh_rename hθ hc hcf _ hvΓ.rf) (hΓ.insertFree c _) (hok.addBirth hv τ _)
      (hW.addBirth hv τ _) h' hr
      (Δ' := ⟨τ, WFF.mono hle (K.hyp v hfτ)⟩ :: Seq.mono hk
        (⟨τ, .ex (.VTypeDia A) (WFF.bindFree v hfτ hsτ _ (K.hyp v hfτ))⟩ :: Δ'))
      (Θ' := Seq.mono hk Θ')
      (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hχ
        · rw [eH]
          exact List.mem_cons_self
        · obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
          rw [WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hcf hvΓ _ χ₀]
          exact List.mem_cons_of_mem _ (mem_mono_mono hk (Ctx.le_insert hvΓ.rf _) h' h
            (List.mem_cons_of_mem _ (hΔ χ₀ hχ₀))))
      (by
        rw [WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hcf hvΓ _ φ]
        exact mem_mono_mono hk (Ctx.le_insert hvΓ.rf _) h' h hφ)
    exact ⟨_, .exist τ hr hsτ K v hv (.exL τ hsτ v _ hv hle List.mem_cons_self d)⟩
  case T_nec Γ _ hT hS hO A a t c hcf Δ φ p ih =>
    intro Γ' _ ι θ _ hθ hc hΓ D hok hW τ h hr Δ' Θ' hΔ hφ
    have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
    obtain ⟨v, hv⟩ := exists_treeFresh (Γ₀ := Γ₀) D
    have hfτ := hv.at τ
    have hvΓ : Γ'.RootFresh (.free v) := Ctx.RootFresh.of_le h hfτ
    have hk := Tree.ctxAt_addBirth hv τ (.VTypeBox A)
    have hle := Tree.insert_le_addBirth (D := D) (Γ₀ := Γ₀) hv τ (.VTypeBox A)
    have hsτ := Tree.ctxAt_slots hs0 hok τ
    have h' : (Γ'.insert (.free v) (.VTypeBox A)).Le
        ((D.addBirth τ (.free v) (.VTypeBox A)).ctxAt Γ₀ τ) :=
      (h.insert (.free v) _).trans hle
    set K : ExistKind σ (D.ctxAt Γ₀ τ) (.VTypeBox A) :=
      ((ExistKind.nec hT hS hO A t).subst θ hθ hc).mono h
    have eH : WFF.mono h' (WFF.subst (VarSymb.renameIdx ι c v)
        (θ.rename c v (.VTypeBox A) hvΓ.rf) (Subst.ok_rename hθ _ hvΓ.rf)
        (Subst.coh_rename hθ hc hcf _ hvΓ.rf) (hΓ.insertFree c _) Ctx.NoSlots.slots
        (WFF.necHyp hT hO (.root (.free c)) (Ctx.ref_insert_root Γ (.free c) (.VTypeBox A))
          (Term.weaken hcf.rf (.VTypeBox A) t))) = WFF.mono hle (K.hyp v hfτ) := by
      rw [show WFF.necHyp hT hO (.root (.free c)) (Ctx.ref_insert_root Γ (.free c) (.VTypeBox A))
          (Term.weaken hcf.rf (.VTypeBox A) t) = (ExistKind.nec hT hS hO A t).hyp c hcf
          from rfl,
        WFF.subst_congr _ _ _ (Subst.ok_renameTm hθ _ hvΓ.rf) _
          (Subst.coh_renameTm hθ hc hcf _ hvΓ.rf) _ _ (Subst.sim_rename_renameTm _ _ _ _ _) _,
        ExistKind.subst_hyp θ hθ hc hΓ hΓ' hcf hvΓ]
      exact (WFF.mono_mono _ hle _).symm.trans
        (congrArg (WFF.mono hle) (ExistKind.hyp_mono h _ v hvΓ hfτ))
    obtain ⟨n, d⟩ := ih (θ.rename c v _ hvΓ.rf) (Subst.ok_rename hθ _ hvΓ.rf)
      (Subst.coh_rename hθ hc hcf _ hvΓ.rf) (hΓ.insertFree c _) (hok.addBirth hv τ _)
      (hW.addBirth hv τ _) h' hr
      (Δ' := ⟨τ, WFF.mono hle (K.hyp v hfτ)⟩ :: Seq.mono hk
        (⟨τ, .ex (.VTypeBox A) (WFF.bindFree v hfτ hsτ _ (K.hyp v hfτ))⟩ :: Δ'))
      (Θ' := Seq.mono hk Θ')
      (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hχ
        · rw [eH]
          exact List.mem_cons_self
        · obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ
          rw [WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hcf hvΓ _ χ₀]
          exact List.mem_cons_of_mem _ (mem_mono_mono hk (Ctx.le_insert hvΓ.rf _) h' h
            (List.mem_cons_of_mem _ (hΔ χ₀ hχ₀))))
      (by
        rw [WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hcf hvΓ _ φ]
        exact mem_mono_mono hk (Ctx.le_insert hvΓ.rf _) h' h hφ)
    exact ⟨_, .exist τ hr hsτ K v hv (.exL τ hsτ v _ hv hle List.mem_cons_self d)⟩
  all_goals kflagN

/-- ⭐**Every ND-provable sequent has a cut-free `GKN` derivation**, at the root of the empty
    tree, over a presented context: `ofProofAt` along the identity substitution.  K, KD, KT, KDT,
    K4 and KD4, `◇⁰` either way, with strong D and strong T (`ModalSys.GKNBase`). -/
theorem ofProof_root [Γ₀.Presented] {Δ : List (WFF σ Γ₀ 0)} {φ : WFF σ Γ₀ 0}
    (p : Proof σ Γ₀ Δ φ) : ∃ m, GKN σ Γ₀ m {} (Δ.map fun ψ => ⟨[], ψ⟩) [⟨[], φ⟩] := by
  have hΓ : Γ₀.SlotsFrom 0 := Ctx.NoSlots.slots
  have key : ∀ ψ : WFF σ Γ₀ 0, WFF.subst id (Subst.idRen Γ₀) Subst.ok_idRen Subst.coh_idRen hΓ
      Ctx.NoSlots.slots ψ = ψ := fun ψ =>
    (WFF.subst_ren (Ctx.Le.refl Γ₀) _ _ _ hΓ _ (fun v _ _ => Subst.at_idRen v) ψ
      (fun _ _ _ _ => rfl)).trans (WFF.mono_refl _ ψ)
  refine ofProofAt p (Subst.idRen Γ₀) Subst.ok_idRen Subst.coh_idRen hΓ GKN.Tree.ok_empty
    Tree.witOK_empty (τ := []) (Ctx.Le.refl _) (Tree.reach_nil _) (fun ψ hψ => ?_) ?_
  · rw [key, WFF.mono_refl]
    exact List.mem_map_of_mem hψ
  · rw [key, WFF.mono_refl]
    exact List.mem_cons_self

end GKN

/-- ⭐**ND and cut-free `GKN` prove the same sequents**, over a presented context, in K, KD, KT,
    KDT, K4 and KD4, `◇⁰` either way, with strong D and (with T) strong T: `GKN.ofProof_root`
    one way, `GKN.toND_root` the other.
    Supersedes `GKN.provable_iff`, whose route through GK needs 4 off. -/
theorem GKN.provable_iff_root {σ : Signature} {Γ₀ : Ctx} [Γ₀.Presented]
    {Δ : List (WFF σ Γ₀ 0)} {φ : WFF σ Γ₀ 0} :
    Provable Δ φ ↔ ∃ m, GKN σ Γ₀ m {} (Δ.map fun ψ => ⟨[], ψ⟩) [⟨[], φ⟩] := by
  refine ⟨fun ⟨p⟩ => GKN.ofProof_root p, fun ⟨m, d⟩ => ?_⟩
  exact NDP.byContra (NDP.sub (by lsub) (GKN.toND_root (Θ := [φ]) d))

end V12M
