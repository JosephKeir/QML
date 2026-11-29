import QML.QML_v12m_ProofSubst

/-!
# QML v12m — derived rules for `⇑`

The rules derived from `⇑`'s primitive ones (docs §12.66, item 4-5): U3, the return; and weak B's
familiar forms, `◇□ψ ⊢ ψ` and `ψ ⊢ □◇ψ` for closed `ψ`, from B's transfer (B1) with U2 and U3.
-/

namespace V12M

variable [ModalSys]

/-! ## A formula reaches up no further than its context's homes -/

/-- The number of homes above a context: how many `⇑`s can stand at its top level. -/
def Ctx.homeDepth : Ctx → ℕ
  | ⟨_, _, _, _, none, _⟩ => 0
  | ⟨_, _, _, _, some H, _⟩ => H.homeDepth + 1
termination_by structural Γ => Γ

namespace Ctx

theorem homeDepth_boxIn (Γ : Ctx) : Γ.boxIn.homeDepth = Γ.homeDepth + 1 := rfl

theorem homeDepth_diaIn (Γ : Ctx) (x : VarSymb) : (Γ.diaIn x).homeDepth = Γ.homeDepth + 1 := rfl

omit [ModalSys] in
theorem homeDepth_insert (Γ : Ctx) (r : Root) (T : VarType) :
    (Γ.insert r T).homeDepth = Γ.homeDepth := by
  rcases Γ with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

theorem homeDepth_optInK (Γ : Ctx) (k : WitKind) (y : VarSymb) :
    (Γ.optInK k y).homeDepth = Γ.homeDepth := by
  cases k <;> rcases Γ with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

theorem homeDepth_up (Γ : Ctx) : Γ.up.homeDepth + 1 = Γ.homeDepth ∨ Γ.home = none := by
  rcases Γ with ⟨_, _, _, _, _ | H, _⟩
  · exact .inr rfl
  · left
    rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

end Ctx

/-- ⭐**A formula reaches up no further than its context's homes**: `⇑` needs a home, and each
    `□`/`◇_x` adds one. -/
theorem WFF.upReach_le {σ : Signature} : ∀ {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d),
    φ.upReach ≤ Γ.homeDepth
  | _, _, .atom _ => Nat.zero_le _
  | _, _, .eq _ _ => Nat.zero_le _
  | _, _, .top => Nat.zero_le _
  | _, _, .bot => Nat.zero_le _
  | _, _, .and φ ψ => Nat.max_le.mpr ⟨WFF.upReach_le φ, WFF.upReach_le ψ⟩
  | _, _, .or φ ψ => Nat.max_le.mpr ⟨WFF.upReach_le φ, WFF.upReach_le ψ⟩
  | _, _, .imp φ ψ => Nat.max_le.mpr ⟨WFF.upReach_le φ, WFF.upReach_le ψ⟩
  | Γ, d, .all T φ => (WFF.upReach_le φ).trans_eq (Ctx.homeDepth_insert Γ (.bnd d) T)
  | Γ, d, .ex T φ => (WFF.upReach_le φ).trans_eq (Ctx.homeDepth_insert Γ (.bnd d) T)
  | Γ, _, .box φ => by
      have h := WFF.upReach_le φ
      rw [Ctx.homeDepth_boxIn] at h
      change φ.upReach - 1 ≤ _
      omega
  | Γ, _, .dia x _ φ => by
      have h := WFF.upReach_le φ
      rw [Ctx.homeDepth_diaIn] at h
      change φ.upReach - 1 ≤ _
      omega
  | _, _, .here _ _ _ _ => Nat.zero_le _
  | _, _, .back _ _ _ _ => Nat.zero_le _
  | Γ, _, .retS _ _ _ Φ => by
      have h := WFF.upReach_le Φ
      rw [Ctx.homeDepth_insert, Ctx.homeDepth_boxIn] at h
      change Φ.upReach - 1 ≤ _
      omega
  | Γ, _, .retxS _ y _ _ _ Φ => by
      have h := WFF.upReach_le Φ
      rw [Ctx.homeDepth_insert, Ctx.homeDepth_diaIn] at h
      change Φ.upReach - 1 ≤ _
      omega
  | Γ, _, .link _ _ _ Φ => by
      have h := WFF.upReach_le Φ
      rw [Ctx.homeDepth_insert, Ctx.homeDepth_boxIn] at h
      change Φ.upReach - 1 ≤ _
      omega
  | Γ, _, .linkx _ _ y _ _ Φ => by
      have h := WFF.upReach_le Φ
      rw [Ctx.homeDepth_insert, Ctx.homeDepth_diaIn] at h
      change Φ.upReach - 1 ≤ _
      omega
  | Γ, _, .optx _ k y _ φ => (WFF.upReach_le φ).trans_eq (Ctx.homeDepth_optInK Γ k y)
  | Γ, _, .up _ hh φ => by
      have h := WFF.upReach_le φ
      change φ.upReach + 1 ≤ _
      rcases Ctx.homeDepth_up Γ with e | e
      · omega
      · rw [e] at hh
        cases hh

/-- Weakening keeps a formula's up-reach. -/
theorem WFF.upReach_mono {σ : Signature} : ∀ {Γ Γ' : Ctx} {d : ℕ} (h : Γ.Le Γ') (φ : WFF σ Γ d),
    (WFF.mono h φ).upReach = φ.upReach
  | _, _, _, _, .atom _ => rfl
  | _, _, _, _, .eq _ _ => rfl
  | _, _, _, _, .top => rfl
  | _, _, _, _, .bot => rfl
  | _, _, _, h, .and φ ψ =>
      congrArg₂ max (WFF.upReach_mono h φ) (WFF.upReach_mono h ψ)
  | _, _, _, h, .or φ ψ =>
      congrArg₂ max (WFF.upReach_mono h φ) (WFF.upReach_mono h ψ)
  | _, _, _, h, .imp φ ψ =>
      congrArg₂ max (WFF.upReach_mono h φ) (WFF.upReach_mono h ψ)
  | _, _, _, _, .all _ φ => WFF.upReach_mono _ φ
  | _, _, _, _, .ex _ φ => WFF.upReach_mono _ φ
  | _, _, _, _, .box φ => congrArg (· - 1) (WFF.upReach_mono _ φ)
  | _, _, _, _, .dia _ _ φ => congrArg (· - 1) (WFF.upReach_mono _ φ)
  | _, _, _, _, .here _ _ _ _ => rfl
  | _, _, _, _, .back _ _ _ _ => rfl
  | _, _, _, _, .retS _ _ _ Φ => congrArg (· - 1) (WFF.upReach_mono _ Φ)
  | _, _, _, _, .retxS _ _ _ _ _ Φ => congrArg (· - 1) (WFF.upReach_mono _ Φ)
  | _, _, _, _, .link _ _ _ Φ => congrArg (· - 1) (WFF.upReach_mono _ Φ)
  | _, _, _, _, .linkx _ _ _ _ _ Φ => congrArg (· - 1) (WFF.upReach_mono _ Φ)
  | _, _, _, _, .optx _ _ _ _ φ => WFF.upReach_mono _ φ
  | _, _, _, _, .up _ _ φ => congrArg (· + 1) (WFF.upReach_mono _ φ)

/-- ⭐**A closed formula is up-local**: its `⇑`s all return inside it, since `Ctx.empty` has no
    home. -/
theorem WFF.upReach_closed {σ : Signature} {d : ℕ} (Γ : Ctx) (ψ : WFF σ Ctx.empty d) :
    (ψ.closed Γ).upReach = 0 :=
  (WFF.upReach_mono _ ψ).trans (Nat.le_zero.mp (WFF.upReach_le ψ))

namespace Proof

variable {σ : Signature}

/-- The hypothesis at the head of a two-element list. -/
private def hyp₁ {Γ : Ctx} (φ ψ : WFF σ Γ 0) : Proof σ Γ [φ, ψ] φ :=
  .exch [] [] (.weak ψ (.ax φ))

/-- The hypothesis second in a two-element list. -/
private def hyp₂ {Γ : Ctx} (φ ψ : WFF σ Γ 0) : Proof σ Γ [φ, ψ] ψ :=
  .weak φ (.ax ψ)

/-- Cut against a single hypothesis. -/
private def cut₁ {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {A B : WFF σ Γ 0} (pa : Proof σ Γ Δ A)
    (pb : Proof σ Γ [A] B) : Proof σ Γ Δ B :=
  .imp_elim (weakAll Δ (.imp_intro pb)) pa
where
  weakAll : (Δ : List (WFF σ Γ 0)) → Proof σ Γ [] (A.imp B) → Proof σ Γ Δ (A.imp B)
    | [], p => p
    | ψ :: Δ, p => .weak ψ (weakAll Δ p)

/-- A single-hypothesis proof with a second hypothesis added behind. -/
private def weak₂ {Γ : Ctx} {A B : WFF σ Γ 0} (C : WFF σ Γ 0) (p : Proof σ Γ [A] B) :
    Proof σ Γ [A, C] B :=
  .exch [] [] (.weak C p)

/-- `⇑` and its negation are inconsistent in a `□` view: `⇑¬χ ⊢ ¬⇑χ` there. -/
def up_neg_out {Γ : Ctx} (hU : ModalSys.upOn = true) (χ : WFF σ Γ.boxIn.up 0) :
    Proof σ Γ.boxIn [WFF.up hU rfl χ.neg] (WFF.up hU rfl χ).neg :=
  .imp_intro (.up_bot hU rfl (.up_K hU rfl (Δ := [χ, χ.neg])
    (.imp_elim (hyp₂ χ χ.neg) (hyp₁ χ χ.neg))))

/-- `φ°`: a formula at `Γ` read back from `Γ`'s `□` view (U2's shift). -/
abbrev homeRead {Γ : Ctx} [Γ.NoSlots] [Γ.HomeSlotsI 0] [Γ.UpFreshI]
    (hU : ModalSys.upOn = true) (φ : WFF σ Γ 0) : WFF σ Γ.boxIn.up 0 :=
  WFF.subst VarSymb.upShift (Subst.homeShift Γ) Subst.ok_homeShift Subst.coh_homeShift
    Ctx.NoSlots.slots (Ctx.slotsFrom_boxIn_up hU) φ

/-- ⭐**U3, the return** (docs §12.66): what is possible back here, read from a successor, holds:
    `◇⇑ψ° ⊢ ψ`, `◇` being `¬□¬`.  From U2 on `¬ψ` and `⇑`'s self-duality. -/
def up_return {Γ : Ctx} [Γ.NoSlots] [Γ.HomeSlotsI 0] [Γ.UpFreshI]
    (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
    (ψ : WFF σ Γ 0) :
    Proof σ Γ [(WFF.box (WFF.up hU rfl (homeRead hU ψ)).neg).neg] ψ :=
  have hbox := cut₁ (.up_home hU hT hF (.ax ψ.neg)) (.K_box (up_neg_out hU _))
  .or_elim (.lem ψ) (hyp₁ ψ _)
    (.bot_elim ψ (.imp_elim (hyp₂ ψ.neg _) (.exch [] [] (.weak _ hbox))))

/-- `ret` of a closed formula is the formula read back home: both substitutions fix it. -/
theorem retS_closed {Γ : Ctx} [Γ.NoSlots] [Γ.HomeSlotsI 0] [fΓ : Γ.UpFreshI]
    (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false) (ψ : WFF σ Ctx.empty 0) :
    WFF.subst (Subst.retIdx Γ.boxIn) (Subst.retS Γ.boxIn.up) (Subst.ok_retS_box hU hF)
        (Subst.coh_retS_box hU hF ((Ctx.UpFreshI.fresh (Δ := Γ.boxIn) hU hF).self))
        Ctx.NoSlots.slots (Ctx.slotsFrom_up' hU) (ψ.closed Γ.boxIn.boxIn) =
      homeRead hU (ψ.closed Γ) :=
  (WFF.subst_mono_empty _ (Ctx.empty_le _) _ _ _ _ _ ψ).trans
    (WFF.subst_mono_empty _ (Ctx.empty_le _) _ _ _ _ _ ψ).symm

/-- B1 at a closed formula, from the `□` view: `□ψ ⊢ ⇑ψ°`. -/
def B_up_closed {Γ : Ctx} [Γ.NoSlots] [Γ.HomeSlotsI 0] [Γ.UpFreshI]
    (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
    (ψ : WFF σ Ctx.empty 0) :
    Proof σ Γ.boxIn [.box (ψ.closed Γ.boxIn.boxIn)] (WFF.up hU rfl (homeRead hU (ψ.closed Γ))) :=
  Proof.conv (congrArg (WFF.up hU _) (retS_closed hU hF ψ))
    (.B_up hU hT hF rfl (WFF.upReach_closed _ ψ) (.ax _))

/-- ⭐**Weak B's `◇□ψ ⊢ ψ`, derived** (docs §12.66 item 4), for closed `ψ`: B1 in the `□` view
    gives `□ψ ⊢ ⇑ψ°`, so `◇□ψ ⊢ ◇⇑ψ°` by K, and U3 returns `ψ`. -/
def B_dia_up {Γ : Ctx} [Γ.NoSlots] [Γ.HomeSlotsI 0] [Γ.UpFreshI]
    (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
    (ψ : WFF σ Ctx.empty 0) :
    Proof σ Γ [WFF.diaBox (ψ.closed _)] (ψ.closed Γ) :=
  have p₂ : Proof σ Γ.boxIn [(WFF.up hU rfl (homeRead hU (ψ.closed Γ))).neg]
      (WFF.box (ψ.closed Γ.boxIn.boxIn)).neg :=
    .imp_intro (.imp_elim (hyp₂ _ _) (weak₂ _ (B_up_closed hU hT hF ψ)))
  have p₄ : Proof σ Γ [WFF.diaBox (ψ.closed _)]
      (WFF.box (WFF.up hU rfl (homeRead hU (ψ.closed Γ))).neg).neg :=
    .imp_intro (.imp_elim (hyp₂ _ _) (weak₂ _ (.K_box p₂)))
  cut₁ p₄ (up_return hU hT hF (ψ.closed Γ))

/-- ⭐**Weak B's `ψ ⊢ □◇ψ`, derived** (docs §12.66 item 4), for closed `ψ`: U2 gives `ψ ⊢ □⇑ψ°`,
    and B1's dual `⇑ψ° ⊢ ◇ψ` (B1 on `¬ψ` against `⇑`'s self-duality) goes under the `□`. -/
def B_box_up {Γ : Ctx} [Γ.NoSlots] [Γ.HomeSlotsI 0] [Γ.UpFreshI]
    (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
    (ψ : WFF σ Ctx.empty 0) :
    Proof σ Γ [ψ.closed Γ] (.box (WFF.box (Γ := Γ.boxIn) (ψ.closed _).neg).neg) :=
  -- In the `□` view: `□¬ψ ⊢ ⇑¬ψ°` (B1 at `¬ψ`, closed) and `⇑ψ°, ⇑¬ψ° ⊢ ⊥`.
  have b₁ : Proof σ Γ.boxIn [.box (ψ.closed Γ.boxIn.boxIn).neg]
      (WFF.up hU rfl (homeRead hU (ψ.closed Γ)).neg) :=
    B_up_closed hU hT hF ψ.neg
  have b₂ : Proof σ Γ.boxIn [WFF.up hU rfl (homeRead hU (ψ.closed Γ))]
      (WFF.box (ψ.closed Γ.boxIn.boxIn).neg).neg :=
    .imp_intro (.imp_elim (weak₂ _ (cut₁ b₁ (up_neg_out hU _))) (hyp₂ _ _))
  cut₁ (.up_home hU hT hF (.ax _)) (.K_box b₂)

end Proof

end V12M
