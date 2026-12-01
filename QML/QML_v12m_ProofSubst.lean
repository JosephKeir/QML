import QML.QML_v12m_Eq
import QML.QML_v12m_Provable
import QML.QML_v12m_Open
import QML.QML_v12m_SubstId
import QML.QML_v12m_LoopHatSubst
import QML.QML_v12m_UpComm
import QML.QML_v12m_SubstAddWit
import QML.QML_v12m_LoopParSubst

/-!
# QML v12m — substitution in proofs

⭐`Proof.subst`: a substitution sending the context `Γ` of a proof into a presented context `Γ'`
sends the proof to a proof of the substituted hypotheses and conclusion.  Renaming and weakening
are the instances whose entries are addresses; ⭐`Proof.mono` is weakening along `Ctx.Le`.

By induction on the proof.  Eigenvariables are renamed to a name fresh for `Γ'`, read off its
presentation, so nothing is assumed of the target beyond being presented.  Pair elimination needs
no rule: its components go to the projections of the pair's entry.

The rules' formula operations commute with substitution: `WFF.subst_mono_eq` (weakening),
`WFF.subst_instantiate`, `WFF.subst_bindFree`, `WFF.subst_bindPair`, `WFF.subst_diaIn_mono`.
-/

namespace V12M

variable [ModalSys]

/-! ## Small facts -/

theorem WitE.mono_refl {σ : Signature} {Δ : Ctx} (h : Δ.Le Δ) : ∀ e : WitE σ Δ, e.mono h = e
  | .hide => rfl
  | .ren _ => rfl
  | .tm z b => congrArg (WitE.tm z) (Term.mono_refl _ b)
  | .absent => rfl
  | .val t => congrArg WitE.val (Term.mono_refl _ t)

/-- A level weakened into its own context is itself. -/
theorem SubstLevel.mono_refl {σ : Signature} {H : Ctx} (l : SubstLevel σ H) (h : H.Le H) :
    l.mono h = l := by
  obtain ⟨ty, wit⟩ := l
  exact congrArg₂ SubstLevel.mk (funext fun v => SubE.mono_refl h (ty v))
    (funext fun y => WitE.mono_refl h (wit y))

/-- ⭐**Homes weakened into the same homes are unchanged.** -/
theorem SubstStack.monoC_self {σ : Signature} : (H : Ctx) → (hi : Ctx.HomeIncl H (some H)) →
    (st : SubstStack σ (some H)) → SubstStack.monoC H hi st = st
  | ⟨_, _, _, _, none, _⟩, _, st => by
      obtain ⟨t, ⟨⟩⟩ := st
      cases t with
      | none => rfl
      | some l =>
          change (some (l.mono _), PUnit.unit) = (some l, PUnit.unit)
          rw [SubstLevel.mono_refl]
  | ⟨_, _, _, _, some H₀, _⟩, hi, st => by
      obtain ⟨t, r⟩ := st
      have ih := SubstStack.monoC_self H₀ (Ctx.HomeIncl.some_iff.mp hi).2.2.2 r
      cases t with
      | none => exact congrArg (Prod.mk none) ih
      | some l =>
          exact Prod.ext (congrArg some (SubstLevel.mono_refl l _)) ih
termination_by structural H => H

theorem SubstStack.monoO_self {σ : Signature} : (o : Option Ctx) →
    (h : match o with | none => True | some H => Ctx.HomeIncl H o) → (st : SubstStack σ o) →
    SubstStack.monoO o h st = st
  | none, _, _ => rfl
  | some H, h, st => SubstStack.monoC_self H h st

/-- ⭐**Weakening a substitution along an inclusion that keeps the home keeps its homes.** -/
theorem Subst.mono_home_self {σ : Signature} {Δ Δ' : Ctx} (θ : Subst σ Δ) (h : Δ.Le Δ')
    (e : Δ'.home = Δ.home) (hU : ModalSys.upOn = true) : HEq ((θ.mono h).home hU) (θ.home hU) := by
  change HEq (SubstStack.monoO Δ.home (h.home hU).incl (θ.home hU)) _
  generalize h.home hU = hi
  revert hi
  rcases Δ' with ⟨_, _, _, _, o'⟩
  change o' = Δ.home at e
  subst e
  intro hi
  rw [SubstStack.monoO_self]

/-- A substitution with `θ`'s homes agrees in its homes with `θ` weakened along an inclusion that
    keeps the home. -/
theorem Subst.SimHomes.of_mono_self {σ : Signature} {Γ Δ Δ' : Ctx} {θ : Subst σ Δ}
    {θ₁ : Subst σ Δ'} (h : Δ.Le Δ') (e : Δ'.home = Δ.home)
    (hθ : ∀ hU, HEq (θ₁.home hU) (θ.home hU)) : Subst.SimHomes Γ θ₁ (θ.mono h) :=
  Subst.SimHomes.of_eq fun hU => eq_of_heq ((hθ hU).trans (Subst.mono_home_self θ h e hU).symm)

/-- A weakened witness entry pushed through a substitution fixing everything it can see is the
    entry weakened. -/
theorem WitE.mono_comp_ren {σ : Signature} {Δ Δ₁' Δ₂' : Ctx} (hO : ModalSys.Opt = true)
    (h : Δ.Le Δ₁') (h₂ : Δ.Le Δ₂') {ι₂' : VarSymb → VarSymb} (θ₂' : Subst σ Δ₂')
    (hθ₂' : Subst.Ok Δ₁' θ₂') (hc₂' : Subst.Coh ι₂' Δ₁' θ₂')
    (heq : ∀ w T, Δ.ref w = some T → θ₂'.at w = .ren w)
    (hweq : ∀ z X, Δ.wit z = some X → θ₂'.wit z = .ren z) {e : WitE σ Δ} {X : VarType}
    (he : e.OkW X) : (e.mono h).comp θ₂' hθ₂' hc₂' = e.mono h₂ := by
  rw [WitE.comp_mono (Subst.idRen Δ) Subst.ok_idRen Subst.coh_idRen hO h h₂ θ₂' hθ₂' hc₂'
      (fun w T hw => by rw [heq w T hw, Subst.at_idRen]; rfl)
      (fun z X hz => by rw [hweq z X hz]; rfl) he,
    WitE.comp_idRen hO he]

theorem SubE.comp_ren {σ : Signature} {ι₂ : VarSymb → VarSymb} {Δ₁ Δ₂ : Ctx} (θ₂ : Subst σ Δ₂)
    (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂) (w : VarSymb) :
    (SubE.ren w : SubE σ Δ₁).comp θ₂ hθ₂ hc₂ = θ₂.at w :=
  rfl

omit [ModalSys] in
/-- A context included in one with no slot from `d` has none. -/
theorem Ctx.SlotsAt.of_incl {G H : Ctx} {d : ℕ} (hv : ∀ v T, G v = some T → H v = some T)
    (hw : ∀ y X, G.wit y = some X → H.wit y = some X) (hs : H.SlotsAt d) : G.SlotsAt d := by
  refine ⟨fun v n hr hn => ?_, fun y n hr hn => ?_⟩
  · cases hG : G v with
    | none => rfl
    | some T =>
        have h₁ := hv v T hG
        rw [hs v n hr hn] at h₁
        cases h₁
  · cases hG : G.wit y with
    | none => rfl
    | some X =>
        have h₁ := hw y X hG
        rw [hs.wit y n hr hn] at h₁
        cases h₁

omit [ModalSys] in
/-- Homes included in a chain with no slot from `d` have none. -/
theorem Ctx.slots_of_homeIncl {d : ℕ} : (G H : Ctx) → Ctx.HomeIncl G (some H) →
    H.SlotsAt d → H.HomeSlots d → G.SlotsAt d ∧ G.HomeSlots d
  | ⟨_, _, _, _, none, _⟩, _, hg, hs, _ => ⟨Ctx.SlotsAt.of_incl hg.1 hg.2.1 hs, trivial⟩
  | ⟨_, _, _, _, some _, _⟩, ⟨_, _, _, _, none, _⟩, hg, _, _ =>
      (Ctx.HomeIncl.none_false _ (Ctx.HomeIncl.some_iff.mp hg).2.2.2).elim
  | ⟨_, _, _, _, some G₀, _⟩, ⟨_, _, _, _, some H₀, _⟩, hg, hs, hh =>
      ⟨Ctx.SlotsAt.of_incl hg.1 hg.2.1 hs,
        Ctx.slots_of_homeIncl G₀ H₀ (Ctx.HomeIncl.some_iff.mp hg).2.2.2 hh.1 hh.2⟩
termination_by structural G => G

/-- ⭐**A smaller context has no more slots**, at itself and its homes, and keeps the
    invariant: its homes are included level by level in the larger one's. -/
theorem Ctx.SlotsFrom.of_le {Γ Γ₁ : Ctx} {d : ℕ} (h : Γ.Le Γ₁) (hs : Γ₁.SlotsFrom d) :
    Γ.SlotsFrom d := by
  refine ⟨(Ctx.SlotsAt.of_incl h.ty h.wit hs.toSlotsAt).ty,
    (Ctx.SlotsAt.of_incl h.ty h.wit hs.toSlotsAt).wit, fun hU => ?_,
    fun hU => (hs.fresh hU).of_le h hU⟩
  refine Ctx.HomeSlots.mk fun G hG => ?_
  have hr := (h.home hU).incl
  rw [hG] at hr
  cases hH : Γ₁.home with
  | none => rw [hH] at hr; exact (Ctx.HomeIncl.none_false _ hr).elim
  | some H =>
      rw [hH] at hr
      obtain ⟨h₁, h₂⟩ := (hs.homes hU).of_home hH
      exact Ctx.slots_of_homeIncl G H hr h₁ h₂

/-- Rename the root `free u` to `free u'`. -/
def VarSymb.renameIdx (ι : VarSymb → VarSymb) (u u' : ℕ) : VarSymb → VarSymb :=
  fun i => if i.rt = .free u then (VarSymb.root (.free u')).ext i.path else ι i

def Proof.castHyps {σ : Signature} {Γ : Ctx} {Δ Δ' : List (WFF σ Γ 0)} {φ : WFF σ Γ 0}
    (h : Δ = Δ') (p : Proof σ Γ Δ φ) : Proof σ Γ Δ' φ :=
  h ▸ p

namespace Subst

variable {σ : Signature} {Δ : Ctx}

theorem comp_apply {ι₂ : VarSymb → VarSymb} {Δ₁ : Ctx} (θ₁ : Subst σ Δ₁) (θ₂ : Subst σ Δ)
    (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂) (v : VarSymb) :
    θ₁.comp θ₂ hθ₂ hc₂ v = (θ₁ v).comp θ₂ hθ₂ hc₂ :=
  rfl

theorem single_root (r : Root) (e : SubE σ Δ) : single r e (.root r) = e := single_self r e

theorem single_ne {r : Root} (e : SubE σ Δ) {v : VarSymb} (h : v ≠ .root r) :
    single r e v = .ren v :=
  if_neg h

/-! ## Renaming an eigenvariable -/

/-- The eigenvariable `u` renamed to `u'`, fresh for the target; everything else weakened past
    it. -/
def rename (θ : Subst σ Δ) (u u' : ℕ) (T : VarType) (h : Δ.RootFresh (.free u')) :
    Subst σ (Δ.insert (.free u') T) :=
  (θ.mono (Ctx.le_insert h T)).set (.free u) (.ren (.root (.free u')))

instance noOptVal_rename (θ : Subst σ Δ) [θ.NoOptVal] (u u' : ℕ) (T : VarType)
    (h : Δ.RootFresh (.free u')) : (θ.rename u u' T h).NoOptVal :=
  inferInstanceAs ((θ.mono _).set _ _).NoOptVal

theorem rename_root (θ : Subst σ Δ) (u u' : ℕ) (T : VarType) (h : Δ.RootFresh (.free u')) :
    θ.rename u u' T h (.root (.free u)) = .ren (.root (.free u')) :=
  if_pos rfl

theorem rename_ne (θ : Subst σ Δ) {u : ℕ} (u' : ℕ) (T : VarType)
    (h : Δ.RootFresh (.free u')) {v : VarSymb} (hv : v ≠ .root (.free u)) :
    θ.rename u u' T h v = (θ v).mono (Ctx.le_insert h T) :=
  if_neg hv

theorem ok_rename {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ) {u u' : ℕ} (T : VarType)
    (h : Δ.RootFresh (.free u')) : Ok (Γ.insert (.free u) T) (θ.rename u u' T h) :=
  ok_set (ok_mono hθ _) (e := .ren (.root (.free u'))) (Ctx.ref_insert_root Δ _ T)

theorem coh_rename {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hc : Coh ι Γ θ) {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (T : VarType)
    (h : Δ.RootFresh (.free u')) :
    Coh (VarSymb.renameIdx ι u u') (Γ.insert (.free u) T) (θ.rename u u' T h) :=
  coh_set (ok_mono hθ _) (coh_mono hc _) (e := .ren (.root (.free u'))) hu
    (Ctx.ref_insert_root Δ _ T)

theorem sim_rename_mono {Γ : Ctx} {θ : Subst σ Δ} {u u' : ℕ} (hu : Γ.RootFresh (.free u))
    (T : VarType) (h : Δ.RootFresh (.free u')) :
    Sim Γ (θ.rename u u' T h) (θ.mono (Ctx.le_insert h T)) :=
  sim_of (hwit := fun _ _ _ _ => .refl _) fun v _ _ hv => by
    have hvr : v ≠ .root (.free u) := fun he => by
      subst he
      rw [hu.root] at hv
      cases hv
    rw [rename_ne _ _ _ _ hvr]
    exact .refl _

/-- ⭐The eigenvariable `u` sent to the **η-expansion** of a fresh `u'`, everything else weakened
    past it.  `Subst.rename` sends it to `u'` as an address, which behaves like a renaming only
    where the whole substitution does (`Subst.IsRen` is global); a term entry is read pointwise
    (`Term.subst_eta_tm`), which is what a hypothesis mentioning the eigenvariable as a *term* — the
    `Here` atom of `Proof.T_dia` — needs. -/
def renameTm (θ : Subst σ Δ) (u u' : ℕ) (T : VarType) (h : Δ.RootFresh (.free u')) :
    Subst σ (Δ.insert (.free u') T) :=
  (θ.mono (Ctx.le_insert h T)).set (.free u)
    (.tm (Term.eta (.root (.free u')) T (Ctx.ref_insert_root Δ (.free u') T)))

instance noOptVal_renameTm (θ : Subst σ Δ) [θ.NoOptVal] (u u' : ℕ) (T : VarType)
    (h : Δ.RootFresh (.free u')) : (θ.renameTm u u' T h).NoOptVal :=
  inferInstanceAs ((θ.mono _).set _ _).NoOptVal

/-- The index map `renameTm` coheres with. -/
def renameTmIdx (σ : Signature) (ι : VarSymb → VarSymb) {Δ : Ctx} (u u' : ℕ) (T : VarType)
    (_h : Δ.RootFresh (.free u')) : VarSymb → VarSymb :=
  setIdx ι (.free u)
    (.tm (Term.eta (σ := σ) (.root (.free u')) T (Ctx.ref_insert_root Δ (.free u') T)))

theorem renameTm_ne (θ : Subst σ Δ) {u : ℕ} (u' : ℕ) (T : VarType)
    (h : Δ.RootFresh (.free u')) {v : VarSymb} (hv : v ≠ .root (.free u)) :
    θ.renameTm u u' T h v = (θ v).mono (Ctx.le_insert h T) :=
  if_neg hv

theorem ok_renameTm {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ) {u u' : ℕ} (T : VarType)
    (h : Δ.RootFresh (.free u')) : Ok (Γ.insert (.free u) T) (θ.renameTm u u' T h) :=
  ok_set (ok_mono hθ _) (e := .tm (Term.eta _ T (Ctx.ref_insert_root Δ (.free u') T))) rfl

theorem coh_renameTm {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hc : Coh ι Γ θ) {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (T : VarType)
    (h : Δ.RootFresh (.free u')) :
    Coh (renameTmIdx σ ι u u' T h) (Γ.insert (.free u) T) (θ.renameTm u u' T h) :=
  coh_set (ok_mono hθ _) (coh_mono hc _)
    (e := .tm (Term.eta _ T (Ctx.ref_insert_root Δ (.free u') T))) hu rfl

theorem sim_renameTm_mono {Γ : Ctx} {θ : Subst σ Δ} {u u' : ℕ} (hu : Γ.RootFresh (.free u))
    (T : VarType) (h : Δ.RootFresh (.free u')) :
    Sim Γ (θ.renameTm u u' T h) (θ.mono (Ctx.le_insert h T)) :=
  sim_of (hwit := fun _ _ _ _ => .refl _) fun v _ _ hv => by
    have hvr : v ≠ .root (.free u) := fun he => by
      subst he
      rw [hu.root] at hv
      cases hv
    rw [renameTm_ne _ _ _ _ hvr]
    exact .refl _

/-- At the eigenvariable itself the entry is that η-expansion, which is what reads it off. -/
theorem at_renameTm_root (θ : Subst σ Δ) (u u' : ℕ) (T : VarType)
    (h : Δ.RootFresh (.free u')) :
    (θ.renameTm u u' T h).at (.root (.free u)) =
      .tm (Term.eta (.root (.free u')) T (Ctx.ref_insert_root Δ (.free u') T)) := by
  rw [at_nonproj (θ.renameTm u u' T h)
    (show (VarSymb.root (Root.free u)).lastProj = false from rfl)]
  exact set_root _ _ _

/-! ## Splitting a pair's entry -/

/-- The components `u₁`, `u₂` go to the projections of the entry of `z`. -/
def pairSplit (θ : Subst σ Δ) (u₁ u₂ z : ℕ) : Subst σ Δ :=
  (θ.set (.free u₁) ((θ (.root (.free z))).proj .fst)).set (.free u₂)
    ((θ (.root (.free z))).proj .snd)

instance noOptVal_pairSplit (θ : Subst σ Δ) [θ.NoOptVal] (u₁ u₂ z : ℕ) :
    (θ.pairSplit u₁ u₂ z).NoOptVal :=
  inferInstanceAs ((θ.set _ _).set _ _).NoOptVal

def pairSplitIdx (ι : VarSymb → VarSymb) (θ : Subst σ Δ) (u₁ u₂ z : ℕ) : VarSymb → VarSymb :=
  setIdx (setIdx ι (.free u₁) ((θ (.root (.free z))).proj .fst)) (.free u₂)
    ((θ (.root (.free z))).proj .snd)

theorem okRef_pairEntry {Γ : Ctx} {θ : Subst σ Δ} {z : ℕ} {A B : VarType}
    (hθ : Ok (Γ.insert (.free z) (.VTypeProd A B)) θ) :
    (θ (.root (.free z))).OkRef (.VTypeProd A B) :=
  hθ _ _ rfl (by simp [Ctx.insert])

theorem ok_pairSplit {Γ : Ctx} {θ : Subst σ Δ} {u₁ u₂ z : ℕ} {A B : VarType}
    (hzf : Γ.RootFresh (.free z)) (hθ : Ok (Γ.insert (.free z) (.VTypeProd A B)) θ) :
    Ok ((Γ.insert (.free u₁) A).insert (.free u₂) B) (θ.pairSplit u₁ u₂ z) := by
  have he₁ : ((θ (.root (.free z))).proj .fst).OkRef A :=
    SubE.okRef_proj (okRef_pairEntry hθ) rfl rfl
  have he₂ : ((θ (.root (.free z))).proj .snd).OkRef B :=
    SubE.okRef_proj (okRef_pairEntry hθ) rfl rfl
  exact ok_set ((ok_set hθ he₁).restrict ((Ctx.le_insert hzf.rf _).insert _ A)) he₂

theorem coh_pairSplit {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} {u₁ u₂ z : ℕ}
    {A B : VarType} (hu : u₁ ≠ u₂) (hz₁ : z ≠ u₁) (hu₁ : Γ.RootFresh (.free u₁))
    (hu₂ : Γ.RootFresh (.free u₂)) (hzf : Γ.RootFresh (.free z))
    (hθ : Ok (Γ.insert (.free z) (.VTypeProd A B)) θ)
    (hc : Coh ι (Γ.insert (.free z) (.VTypeProd A B)) θ) :
    Coh (pairSplitIdx ι θ u₁ u₂ z) ((Γ.insert (.free u₁) A).insert (.free u₂) B)
      (θ.pairSplit u₁ u₂ z) := by
  have hne₁₂ : Root.free u₁ ≠ Root.free u₂ := fun h => hu (Root.free.inj h)
  have hne_z₁ : Root.free z ≠ Root.free u₁ := fun h => hz₁ (Root.free.inj h)
  have he₁ : ((θ (.root (.free z))).proj .fst).OkRef A :=
    SubE.okRef_proj (okRef_pairEntry hθ) rfl rfl
  have he₂ : ((θ (.root (.free z))).proj .snd).OkRef B :=
    SubE.okRef_proj (okRef_pairEntry hθ) rfl rfl
  have hle := (Ctx.le_insert hzf.rf (.VTypeProd A B)).insert (.free u₁) A
  exact coh_set ((ok_set hθ he₁).restrict hle)
    ((coh_set hθ hc (hu₁.insert_ne hne_z₁ _) he₁).restrict hle) (hu₂.insert_ne hne₁₂ A) he₂

end Subst

/-- A witness clause between substitutions built from the same witness entries: equal, or equal
    up to weakening twice. -/
macro "wit_refl" : tactic => `(tactic| first
  | exact absurd ‹ModalSys.Opt = true› (by rw [show ModalSys.Opt = false by opt_off]; decide)
  | exact .refl _
  | (simp only [Subst.under, Subst.dia, Subst.mono, Subst.box, Subst.set, Subst.single,
      Subst.optIn, Subst.rename, Subst.renameTm, Subst.pairSplit, WitE.mono_mono]
     exact .refl _)
  | (rename_i h; nowit_at h))

/-! ## The formula operations commute with substitution -/

section Commute

variable {σ : Signature}

/-- Weakening, then substituting, is substituting, then weakening. -/
theorem WFF.subst_mono_eq {ι ι₁ : VarSymb → VarSymb} {Γ Γ₁ Δ Δ₁ : Ctx} {d d' : ℕ}
    (hle : Γ.Le Γ₁) (hle' : Δ.Le Δ₁) (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) (θ₁ : Subst σ Δ₁) (hθ₁ : Subst.Ok Γ₁ θ₁) (hc₁ : Subst.Coh ι₁ Γ₁ θ₁)
    (hΓ : Γ.SlotsFrom d) (hΓ₁ : Γ₁.SlotsFrom d) (hΔ : Δ.SlotsFrom d') (hΔ₁ : Δ₁.SlotsFrom d')
    (hs : Subst.Sim Γ θ₁ (θ.mono hle')) (φ : WFF σ Γ d)
    (hsh : Subst.SimHomes Γ θ₁ (θ.mono hle') := by simhomes_triv) :
    WFF.subst ι₁ θ₁ hθ₁ hc₁ hΓ₁ hΔ₁ (WFF.mono hle φ) =
      WFF.mono hle' (WFF.subst ι θ hθ hc hΓ hΔ φ) :=
  (WFF.subst_mono hle θ₁ hθ₁ hc₁ hΓ hΓ₁ hΔ₁ φ).trans
    ((WFF.subst_congr θ₁ (θ.mono hle') (hθ₁.restrict hle) (Subst.ok_mono hθ hle')
      (hc₁.restrict hle) (Subst.coh_mono hc hle') hΓ hΔ₁ hs φ hsh).trans
      (WFF.mono_subst hle' θ hθ hc hΓ hΔ hΔ₁ φ).symm)

/-- ⭐Substitution fixes closed formulas: a formula of the empty context, weakened into the source,
    comes out as the same formula weakened into the target. -/
theorem WFF.subst_mono_empty {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d : ℕ}
    (h : Ctx.empty.Le Γ) (h' : Ctx.empty.Le Δ) (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d)
    (φ : WFF σ Ctx.empty d) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.mono h φ) = WFF.mono h' φ := by
  have hE : Ctx.empty.SlotsFrom d := (Ctx.SlotsFrom.empty _)
  have e := WFF.subst_mono_eq h h' (Subst.idS σ Ctx.empty) Subst.ok_idS Subst.coh_idS θ hθ hc
    hE hΓ hE hΔ ⟨fun v _ hv => (by rw [Ctx.ref_empty] at hv; cases hv),
      fun _ _ _ h => (by cases h)⟩ φ
  rw [WFF.subst_id] at e
  exact e

/-- The same for a closed formula with one slot, where the substitution fixes the slot. -/
theorem WFF.subst_mono_slot {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d e : ℕ} {A : VarType}
    (h : (Ctx.empty.insert (.bnd d) A).Le Γ) (h' : (Ctx.empty.insert (.bnd d) A).Le Δ)
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom e)
    (hΔ : Δ.SlotsFrom e) (hS : (Ctx.empty.insert (.bnd d) A).SlotsFrom e)
    (hr : θ (.root (.bnd d)) = .ren (.root (.bnd d)))
    (φ : WFF σ (Ctx.empty.insert (.bnd d) A) e) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.mono h φ) = WFF.mono h' φ := by
  have e₁ := WFF.subst_mono_eq h h' (Subst.idS σ _) Subst.ok_idS Subst.coh_idS θ hθ hc
    hS hΓ hS hΔ (Subst.sim_of (fun v T _ hv => by
      by_cases hvr : v = .root (.bnd d)
      · subst hvr
        rw [hr]
        exact .refl _
      · have := Ctx.insert_ne_some hv hvr
        cases this) (fun _ _ _ hy => by cases Ctx.insert_wit_some hy)) φ
  rw [WFF.subst_id] at e₁
  exact e₁

/-- `◇□` of a closed formula is closed. -/
theorem WFF.diaBox_closed (Γ : Ctx) (ψ : WFF σ Ctx.empty 0) :
    WFF.diaBox (ψ.closed Γ.boxIn.boxIn) =
      WFF.closed Γ (WFF.diaBox (Γ := Ctx.empty) (ψ.closed _)) := by
  simp only [WFF.closed, WFF.diaBox, WFF.neg, WFF.mono, WFF.mono_mono]

/-- Substituting into an instantiation. -/
theorem WFF.subst_instantiate {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d)
    {T : VarType} {a : Ann T} (t : Term σ Γ T a) (φ : WFF σ (Γ.insert (.bnd d) T) (d + 1)) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.instantiate hΓ t φ) =
      WFF.instantiate hΔ (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d) (θ.under d d T hΔ.rf)
          (Subst.ok_under hθ T hΔ.rf) (Subst.coh_under hθ hc hΓ T hΔ.rf) (hΓ.insert T)
          (hΔ.insert T) φ) := by
  have hr : Γ.RootFresh (.bnd d) := hΓ.rootFresh le_rfl
  have hrΔ : Δ.RootFresh (.bnd d) := hΔ.rootFresh le_rfl
  have he : (SubE.tm (Term.subst ι θ hθ hc t) : SubE σ Δ).OkRef T := rfl
  have hθ₃ := Subst.ok_set (r := .bnd d) hθ he
  have hc₃ := Subst.coh_set hθ hc hr he
  refine (WFF.subst_comp (Subst.single (.bnd d) (.tm t)) θ _
    (Subst.ok_single (Ctx.Le.refl Γ) rfl) (Subst.coh_single hr (Ctx.Le.refl Γ) rfl) hθ hc
    hθ₃ hc₃ (hΓ.insert T) hΓ hΔ ?_ φ
    (Subst.simHomes_comp_idL _ _ (fun hU => hc.home hU) rfl (fun _ => HEq.rfl) fun _ => rfl)).trans
    (WFF.subst_comp (θ.under d d T hΔ.rf) (Subst.single (.bnd d) (.tm (Term.subst ι θ hθ hc t)))
      _ (Subst.ok_under hθ T hΔ.rf) (Subst.coh_under hθ hc hΓ T hΔ.rf)
      (Subst.ok_single (Ctx.Le.refl Δ) rfl) (Subst.coh_single hrΔ (Ctx.Le.refl Δ) rfl) hθ₃ hc₃
      (hΓ.insert T) (hΔ.insert T) hΔ ?_ φ
      (Subst.simHomes_comp_id _ _ (fun hU => hc.home hU) rfl (fun _ => HEq.rfl)
        fun _ => HEq.rfl)).symm
  · refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_
    intro v U hlp hv
    rw [Subst.comp_apply]
    by_cases hvr : v = .root (.bnd d)
    · subst hvr
      rw [Subst.set_root, Subst.single_root]
      exact .refl _
    · rw [Subst.set_ne _ _ hvr, Subst.single_ne _ hvr, SubE.comp_ren, Subst.at_nonproj θ hlp]
      exact .refl _
  · refine Subst.sim_of ?_ fun hO y X hy => ?_
    swap
    · refine Eq.mpr (congrArg (WitE.Sim X _) (WitE.mono_comp_ren hO (Ctx.le_insert hΔ.rf T)
        (Ctx.Le.refl Δ) (Subst.single (.bnd d) (.tm (Term.subst ι θ hθ hc t)))
        (Subst.ok_single (Ctx.Le.refl Δ) rfl) (Subst.coh_single hrΔ (Ctx.Le.refl Δ) rfl)
        (fun w _ hw' => Subst.single_at_ne (Ctx.ref_rt_ne hrΔ hw')) (fun _ _ _ => rfl)
        (hθ.wit hO y X (Ctx.insert_wit_some hy)))) ?_
      rw [WitE.mono_refl]
      exact .refl _
    intro v U hlp hv
    rw [Subst.comp_apply]
    by_cases hvr : v = .root (.bnd d)
    · subst hvr
      rw [Subst.set_root, Subst.under_slot, SubE.comp_ren]
      change SubE.Sim U _ (Subst.single (.bnd d) (.tm (Term.subst ι θ hθ hc t)) (.root (.bnd d)))
      rw [Subst.single_root]
      exact .refl _
    · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
      rw [Subst.set_ne _ _ hvr,
        show θ.under d d T hΔ.rf v = (θ v).mono (Ctx.le_insert hΔ.rf T) from if_neg hvr,
        SubE.comp_mono (Subst.idRen Δ) Subst.ok_idRen Subst.coh_idRen (Ctx.le_insert hΔ.rf T)
          (Ctx.Le.refl Δ) _ _ _
          (fun w _ hw' => by
            rw [Subst.single_at_ne (Ctx.ref_rt_ne hrΔ hw'), Subst.at_idRen]
            rfl)
          (hθ v U hlp hv'),
        SubE.comp_idRen, SubE.mono_refl]
      exact .refl _


/-- ⭐Substituting **under a slot**, on a term weakened from below it, is the weakening of the
    substituted term: on everything `Γ` declares — and `Γ` declares no slot — `Subst.under` is `θ`
    weakened past the slot (`Subst.sim_of`), and weakening then commutes with substitution
    (`Term.mono_subst`).  `Sigma`-valued, since substitution moves the annotation.  This is what an
    existential whose body mentions a `Γ`-term needs, `Proof.here_name`'s being the one. -/
theorem Term.subst_under_mono {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    (B : VarType) {T : VarType} {a : Ann T} (t : Term σ Γ T a) :
    (⟨_, Term.subst (VarSymb.shiftSlot ι 0 0) (θ.under 0 0 B hΔ.rf)
        (Subst.ok_under hθ B hΔ.rf) (Subst.coh_under hθ hc hΓ B hΔ.rf)
        (Term.mono (Ctx.le_insert hΓ.rf B) t)⟩ :
      Σ b, Term σ (Δ.insert (.bnd 0) B) T b) =
      ⟨_, Term.mono (Ctx.le_insert hΔ.rf B) (Term.subst ι θ hθ hc t)⟩ := by
  have hsim : Subst.SimT Γ (θ.under 0 0 B hΔ.rf) (θ.mono (Ctx.le_insert hΔ.rf B)) := by
    refine Subst.simT_of fun v U _ hv => ?_
    have hne : v ≠ .root (.bnd 0) := fun hvr => by
      rw [hvr, hΓ.root] at hv
      cases hv
    rw [show θ.under 0 0 B hΔ.rf v = (θ v).mono (Ctx.le_insert hΔ.rf B) from if_neg hne]
    exact .refl _
  rw [Term.subst_mono]
  refine (Term.subst_congr (θ.under 0 0 B hΔ.rf) (θ.mono (Ctx.le_insert hΔ.rf B))
    ((Subst.ok_under hθ B hΔ.rf).restrict (Ctx.le_insert hΓ.rf B))
    (Subst.ok_mono hθ (Ctx.le_insert hΔ.rf B))
    ((Subst.coh_under hθ hc hΓ B hΔ.rf).restrict (Ctx.le_insert hΓ.rf B))
    (Subst.coh_mono hc (Ctx.le_insert hΔ.rf B)) hsim t).trans ?_
  exact congrArg (Sigma.mk _) (Term.mono_subst (Ctx.le_insert hΔ.rf B) θ hθ hc t).symm

/-- ⭐The term counterpart of `WFF.subst_instantiate`, at **every** type: substituting after filling
    the slot with `t` is filling it with `t` substituted.  Annotations move under substitution, so
    at a compound value type the two sides agree as `Sigma`s; `Term.subst_single_tm` is the base
    case, where the annotation is forced.  The two `Subst.Sim` obligations are as in `WFF`'s — at
    the slot both sides are the entry, elsewhere the composite is the entry itself. -/
theorem Term.subst_single_tm_sig {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    {T : VarType} {a : Ann T} (t : Term σ Γ T a)
    {B : VarType} {b : Ann B} (u : Term σ (Γ.insert (.bnd 0) T) B b) :
    (⟨_, Term.subst ι θ hθ hc
        (Term.subst (Subst.singleIdx (.bnd 0) (.tm t)) (Subst.single (.bnd 0) (.tm t))
          (Subst.ok_single (Ctx.Le.refl Γ) rfl)
          (Subst.coh_single (hΓ.rootFresh le_rfl) (Ctx.Le.refl Γ) rfl) u)⟩ :
        Σ c, Term σ Δ B c) =
      ⟨_, Term.subst (Subst.singleIdx (.bnd 0) (.tm (Term.subst ι θ hθ hc t)))
        (Subst.single (.bnd 0) (.tm (Term.subst ι θ hθ hc t)))
        (Subst.ok_single (Ctx.Le.refl Δ) rfl)
        (Subst.coh_single (hΔ.rootFresh le_rfl) (Ctx.Le.refl Δ) rfl)
        (Term.subst (VarSymb.shiftSlot ι 0 0) (θ.under 0 0 T hΔ.rf)
          (Subst.ok_under hθ T hΔ.rf) (Subst.coh_under hθ hc hΓ T hΔ.rf) u)⟩ := by
  have hr : Γ.RootFresh (.bnd 0) := hΓ.rootFresh le_rfl
  have hrΔ : Δ.RootFresh (.bnd 0) := hΔ.rootFresh le_rfl
  have he : (SubE.tm (Term.subst ι θ hθ hc t) : SubE σ Δ).OkRef T := rfl
  have hθ₃ := Subst.ok_set (r := .bnd 0) hθ he
  have hc₃ := Subst.coh_set hθ hc hr he
  refine (Term.subst_comp_sig (Subst.single (.bnd 0) (.tm t)) θ _
    (Subst.ok_single (Ctx.Le.refl Γ) rfl) (Subst.coh_single hr (Ctx.Le.refl Γ) rfl) hθ hc
    hθ₃ hc₃ ?_ u).trans
    (Term.subst_comp_sig (θ.under 0 0 T hΔ.rf)
      (Subst.single (.bnd 0) (.tm (Term.subst ι θ hθ hc t)))
      _ (Subst.ok_under hθ T hΔ.rf) (Subst.coh_under hθ hc hΓ T hΔ.rf)
      (Subst.ok_single (Ctx.Le.refl Δ) rfl) (Subst.coh_single hrΔ (Ctx.Le.refl Δ) rfl) hθ₃ hc₃
      ?_ u).symm
  · refine Subst.simT_of ?_
    intro v U hlp hv
    rw [Subst.comp_apply]
    by_cases hvr : v = .root (.bnd 0)
    · subst hvr
      rw [Subst.set_root, Subst.single_root]
      exact .refl _
    · rw [Subst.set_ne _ _ hvr, Subst.single_ne _ hvr, SubE.comp_ren, Subst.at_nonproj θ hlp]
      exact .refl _
  · refine Subst.simT_of ?_
    intro v U hlp hv
    rw [Subst.comp_apply]
    by_cases hvr : v = .root (.bnd 0)
    · subst hvr
      rw [Subst.set_root, Subst.under_slot θ 0 0 T hΔ.rf, SubE.comp_ren]
      change SubE.Sim U _ (Subst.single (.bnd 0) (.tm (Term.subst ι θ hθ hc t)) (.root (.bnd 0)))
      rw [Subst.single_root]
      exact .refl _
    · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
      rw [Subst.set_ne _ _ hvr,
        show θ.under 0 0 T hΔ.rf v = (θ v).mono (Ctx.le_insert hΔ.rf T) from if_neg hvr,
        SubE.comp_mono (Subst.idRen Δ) Subst.ok_idRen Subst.coh_idRen (Ctx.le_insert hΔ.rf T)
          (Ctx.Le.refl Δ) _ _ _
          (fun w _ hw' => by
            rw [Subst.single_at_ne (Ctx.ref_rt_ne hrΔ hw'), Subst.at_idRen]
            rfl)
          (hθ v U hlp hv'),
        SubE.comp_idRen, SubE.mono_refl]
      exact .refl _

/-- `Term.subst_single_tm_sig` at base value type, where the annotation is forced. -/
theorem Term.subst_single_tm {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    {T : VarType} {a : Ann T} (t : Term σ Γ T a)
    (u : Term σ (Γ.insert (.bnd 0) T) .Var .var) :
    Term.subst ι θ hθ hc
        (Term.subst (Subst.singleIdx (.bnd 0) (.tm t)) (Subst.single (.bnd 0) (.tm t))
          (Subst.ok_single (Ctx.Le.refl Γ) rfl)
          (Subst.coh_single (hΓ.rootFresh le_rfl) (Ctx.Le.refl Γ) rfl) u) =
      Term.subst (Subst.singleIdx (.bnd 0) (.tm (Term.subst ι θ hθ hc t)))
        (Subst.single (.bnd 0) (.tm (Term.subst ι θ hθ hc t)))
        (Subst.ok_single (Ctx.Le.refl Δ) rfl)
        (Subst.coh_single (hΔ.rootFresh le_rfl) (Ctx.Le.refl Δ) rfl)
        (Term.subst (VarSymb.shiftSlot ι 0 0) (θ.under 0 0 T hΔ.rf)
          (Subst.ok_under hθ T hΔ.rf) (Subst.coh_under hθ hc hΓ T hΔ.rf) u) :=
  eq_of_heq (Sigma.mk.inj (Term.subst_single_tm_sig θ hθ hc hΓ hΔ t u)).2

/-- ⭐The term counterpart of `WFF.subst_hereRead`, at **every** value type: the hole term's own
    annotation moves under substitution, so the two sides agree as `Sigma`s.  Filling the slot
    commutes by `Term.subst_single_tm_sig`, and the `□`-collapse by `Term.collapse_subst`. -/
theorem Term.subst_hereRead_sig {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (hT : ModalSys.T = true) (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0) {A : VarType} {a : Ann A} (t : Term σ Γ A a)
    {B : VarType} {b : Ann B} (s : Term σ (Γ.boxIn.insert (.bnd 0) A) B b) :
    (⟨_, Term.subst ι θ hθ hc (Term.hereRead hT t s)⟩ : Σ c, Term σ Δ B c) =
      ⟨_, Term.hereRead hT (Term.subst ι θ hθ hc t)
        (Term.subst (VarSymb.shiftSlot ι 0 0) (θ.box.under 0 0 A hΔ.boxIn.rf)
          (Subst.ok_under (Subst.ok_box hθ) A hΔ.boxIn.rf)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn A hΔ.boxIn.rf)
          s)⟩ := by
  refine (Term.subst_single_tm_sig θ hθ hc hΓ hΔ t _).trans ?_
  simp only [Term.hereRead]
  exact sig_subst _ _ _ (Term.collapse_subst
    ((Ctx.collapses_boxIn_self hT Γ).insert (hΓ.boxIn.rootFresh le_rfl) A)
    ((Ctx.collapses_boxIn_self hT Δ).insert (hΔ.boxIn.rootFresh le_rfl) A)
    (θ.box.under 0 0 A hΔ.boxIn.rf) (Subst.ok_under (Subst.ok_box hθ) A hΔ.boxIn.rf)
    (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn A hΔ.boxIn.rf)
    (θ.under 0 0 A hΔ.rf) (Subst.ok_under hθ A hΔ.rf)
    (Subst.coh_under hθ hc hΓ A hΔ.rf)
    (Subst.corr_under (Subst.ok_box hθ) (Subst.corr_box_self hT hθ) hΓ.boxIn A
      hΔ.boxIn.rf hΔ.rf (hΔ.boxIn.rootFresh le_rfl)) s).symm

/-- `Term.subst_hereRead_sig` at base value type, where the annotation is forced. -/
theorem Term.subst_hereRead {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (hT : ModalSys.T = true) (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0) {A : VarType} {a : Ann A} (t : Term σ Γ A a)
    (s : Term σ (Γ.boxIn.insert (.bnd 0) A) .Var .var) :
    Term.subst ι θ hθ hc (Term.hereRead hT t s) =
      Term.hereRead hT (Term.subst ι θ hθ hc t)
        (Term.subst (VarSymb.shiftSlot ι 0 0) (θ.box.under 0 0 A hΔ.boxIn.rf)
          (Subst.ok_under (Subst.ok_box hθ) A hΔ.boxIn.rf)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn A hΔ.boxIn.rf)
          s) :=
  eq_of_heq (Sigma.mk.inj (Term.subst_hereRead_sig hT θ hθ hc hΓ hΔ t s)).2

/-- ⭐The term counterpart of `WFF.subst_viewReadTm`, at **every** value type: as `Sigma`s, the hole
    term's annotation moving under substitution. -/
theorem Term.subst_viewReadTm_sig {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {x : VarSymb} (y : VarSymb)
    (hθy : Subst.Ok (Γ.diaIn x) (θ.dia x y)) (hcy : Subst.Coh ι (Γ.diaIn x) (θ.dia x y))
    (hsy : (Δ.diaIn y).SlotsFrom 0) {A : VarType} {a : Ann A} (bd : Term σ (Γ.diaIn x) A a)
    {B : VarType} {b : Ann B} (s : Term σ (Γ.boxIn.insert (.bnd 0) A) B b) :
    (⟨_, Term.subst ι (θ.dia x y) hθy hcy (Term.viewReadTm bd s)⟩ :
        Σ c, Term σ (Δ.diaIn y) B c) =
      ⟨_, Term.viewReadTm (Term.subst ι (θ.dia x y) hθy hcy bd)
        (Term.subst (VarSymb.shiftSlot ι 0 0) (θ.box.under 0 0 A hΔ.boxIn.rf)
          (Subst.ok_under (Subst.ok_box hθ) A hΔ.boxIn.rf)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn A hΔ.boxIn.rf)
          s)⟩ := by
  have hmono : Δ.boxIn.Le (Δ.diaIn y) := Ctx.le_boxIn_diaIn Δ y
  have hma : ∀ {Δ₁ Δ₂ : Ctx} (θ' : Subst σ Δ₁) (hle : Δ₁.Le Δ₂) (v : VarSymb),
      θ'.mono hle v = (θ' v).mono hle := fun _ _ _ => rfl
  refine (Term.subst_single_tm_sig (θ.dia x y) hθy hcy (hΓ.diaIn x) hsy bd _).trans ?_
  refine sig_subst _ _ _ ?_
  rw [Term.subst_mono ((Ctx.le_boxIn_diaIn Γ x).insert (.bnd 0) A) _ _ _ s,
    Term.mono_subst (hmono.insert (.bnd 0) A) (θ.box.under 0 0 A hΔ.boxIn.rf)
      (Subst.ok_under (Subst.ok_box hθ) A hΔ.boxIn.rf)
      (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn A hΔ.boxIn.rf) s]
  refine Term.subst_congr _ _ _ _ _ _ (Subst.simT_of ?_) s
  intro v U hlp hv
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    rw [Subst.under_slot _ _ _ _ _,
      hma _ _ _,
      Subst.under_slot _ _ _ _ _]
    exact .refl _
  · have hv' : Γ.boxIn v = some U := Ctx.insert_ne_some hv hvr
    have hvr' : Γ.boxIn.ref v = some U := (Ctx.ref_nonproj Γ.boxIn hlp).trans hv'
    rw [show (θ.dia x y).under 0 0 A hsy.rf v = ((θ.dia x y) v).mono
          (Ctx.le_insert hsy.rf A) from if_neg hvr,
      hma _ _ _,
      show θ.box.under 0 0 A hΔ.boxIn.rf v = (θ.box v).mono
          (Ctx.le_insert hΔ.boxIn.rf A) from if_neg hvr,
      SubE.mono_mono, ← Subst.at_nonproj (θ.dia x y) hlp, ← Subst.at_nonproj θ.box hlp,
      Subst.dia_eq_box_mono θ x y v U hvr', SubE.mono_mono]
    exact .refl _

/-- `Term.subst_viewReadTm_sig` at base value type, where the annotation is forced. -/
theorem Term.subst_viewReadTm {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {x : VarSymb} (y : VarSymb)
    (hθy : Subst.Ok (Γ.diaIn x) (θ.dia x y)) (hcy : Subst.Coh ι (Γ.diaIn x) (θ.dia x y))
    (hsy : (Δ.diaIn y).SlotsFrom 0) {A : VarType} {a : Ann A} (bd : Term σ (Γ.diaIn x) A a)
    (s : Term σ (Γ.boxIn.insert (.bnd 0) A) .Var .var) :
    Term.subst ι (θ.dia x y) hθy hcy (Term.viewReadTm bd s) =
      Term.viewReadTm (Term.subst ι (θ.dia x y) hθy hcy bd)
        (Term.subst (VarSymb.shiftSlot ι 0 0) (θ.box.under 0 0 A hΔ.boxIn.rf)
          (Subst.ok_under (Subst.ok_box hθ) A hΔ.boxIn.rf)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn A hΔ.boxIn.rf)
          s) :=
  eq_of_heq (Sigma.mk.inj
    (Term.subst_viewReadTm_sig θ hθ hc hΓ hΔ y hθy hcy hsy bd s)).2

/-- Substituting into a bound eigenvariable: rename it to a fresh one. -/
theorem WFF.subst_bindFree {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u')) (T : VarType)
    (φ : WFF σ (Γ.insert (.free u) T) 0) :
    WFF.subst (VarSymb.shiftSlot ι 0 0) (θ.under 0 0 T hΔ.rf) (Subst.ok_under hθ T hΔ.rf)
        (Subst.coh_under hθ hc hΓ T hΔ.rf) (hΓ.insert T) (hΔ.insert T)
        (WFF.bindFree u hu hΓ T φ) =
      WFF.bindFree u' hu' hΔ T
        (WFF.subst (VarSymb.renameIdx ι u u') (θ.rename u u' T hu'.rf)
          (Subst.ok_rename hθ T hu'.rf) (Subst.coh_rename hθ hc hu T hu'.rf)
          (hΓ.insertFree u T) (hΔ.insertFree u' T) φ) := by
  have hle : Δ.Le (Δ.insert (.bnd 0) T) := Ctx.le_insert hΔ.rf T
  have hw : (Δ.insert (.bnd 0) T).ref (.root (.bnd 0)) = some T := Ctx.ref_insert_root Δ _ T
  have hwΓ : (Γ.insert (.bnd 0) T).ref (.root (.bnd 0)) = some T := Ctx.ref_insert_root Γ _ T
  have hθ₃ : Subst.Ok (Γ.insert (.free u) T) ((θ.mono hle).set (.free u) (.ren (.root (.bnd 0)))) :=
    Subst.ok_set (Subst.ok_mono hθ hle) (e := .ren (.root (.bnd 0))) hw
  have hc₃ := Subst.coh_set (Subst.ok_mono hθ hle) (Subst.coh_mono hc hle)
    (e := .ren (.root (.bnd 0))) hu hw
  refine (WFF.subst_comp (Subst.single (.free u) (.ren (.root (.bnd 0)))) (θ.under 0 0 T hΔ.rf)
    _ (Subst.ok_single (Ctx.le_insert hΓ.rf T) hwΓ)
    (Subst.coh_single hu (Ctx.le_insert hΓ.rf T) hwΓ)
    (Subst.ok_under hθ T hΔ.rf) (Subst.coh_under hθ hc hΓ T hΔ.rf) hθ₃ hc₃
    (hΓ.insertFree u T) (hΓ.insert T) (hΔ.insert T) ?_ φ
    (Subst.simHomes_comp_idL _ _ (fun hU => hc.home hU) rfl (fun _ => HEq.rfl)
      fun hU => eq_of_heq (Subst.mono_home_self θ hle rfl hU))).trans
    (WFF.subst_comp (θ.rename u u' T hu'.rf) (Subst.single (.free u') (.ren (.root (.bnd 0))))
      _ (Subst.ok_rename hθ T hu'.rf) (Subst.coh_rename hθ hc hu T hu'.rf)
      (Subst.ok_single hle hw) (Subst.coh_single hu' hle hw) hθ₃ hc₃
      (hΓ.insertFree u T) (hΔ.insertFree u' T) (hΔ.insert T) ?_ φ
      (Subst.simHomes_comp_id _ _ (Subst.coh_rename hθ hc hu T hu'.rf).home rfl
        (fun _ => HEq.rfl) fun hU => (Subst.mono_home_self θ hle rfl hU).trans
          (Subst.mono_home_self θ (Ctx.le_insert hu'.rf T) rfl hU).symm)).symm
  · refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_
    intro v U hlp hv
    rw [Subst.comp_apply]
    by_cases hvr : v = .root (.free u)
    · subst hvr
      rw [Subst.set_root, Subst.single_root, SubE.comp_ren]
      change SubE.Sim U _ (θ.under 0 0 T hΔ.rf (.root (.bnd 0)))
      rw [Subst.under_slot θ 0 0 T hΔ.rf]
      exact .refl _
    · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
      rw [Subst.set_ne _ _ hvr, Subst.single_ne _ hvr, SubE.comp_ren,
        Subst.under_eq_mono θ hΓ T hΔ.rf v U ((Ctx.ref_nonproj Γ hlp).trans hv'),
        Subst.at_nonproj θ hlp]
      exact .refl _
  · refine Subst.sim_of ?_ fun hO y X hy => ?_
    swap
    · replace hy := Ctx.insert_wit_some hy
      refine Eq.mpr (congrArg (WitE.Sim X _) (WitE.mono_comp_ren hO (Ctx.le_insert hu'.rf T) hle
        (Subst.single (Δ := Δ.insert (.bnd 0) T) (.free u') (.ren (.root (.bnd 0))))
        (Subst.ok_single hle hw) (Subst.coh_single hu' hle hw)
        (fun w _ hw' => Subst.single_at_ne (Ctx.ref_rt_ne hu' hw')) (fun _ _ _ => rfl)
        (hθ.wit hO y X hy))) ?_
      exact .refl _
    intro v U hlp hv
    rw [Subst.comp_apply]
    by_cases hvr : v = .root (.free u)
    · subst hvr
      rw [Subst.set_root, Subst.rename_root, SubE.comp_ren]
      change SubE.Sim U _ (Subst.single (.free u') (.ren (.root (.bnd 0))) (.root (.free u')))
      rw [Subst.single_root]
      exact .refl _
    · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
      rw [Subst.set_ne _ _ hvr, Subst.rename_ne _ _ _ _ hvr,
        SubE.comp_mono (Subst.idRen Δ) Subst.ok_idRen Subst.coh_idRen
          (Ctx.le_insert hu'.rf T) hle _ _ _
          (fun w _ hw' => by
            rw [Subst.single_at_ne (Ctx.ref_rt_ne hu' hw'), Subst.at_idRen]
            rfl)
          (hθ v U hlp hv'),
        SubE.comp_idRen]
      exact .refl _

/-- Weakening past an eigenvariable commutes with renaming it. -/
theorem WFF.subst_weaken_rename {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u')) (T : VarType)
    (ψ : WFF σ Γ 0) :
    WFF.subst (VarSymb.renameIdx ι u u') (θ.rename u u' T hu'.rf)
        (Subst.ok_rename hθ T hu'.rf) (Subst.coh_rename hθ hc hu T hu'.rf)
        (hΓ.insertFree u T) (hΔ.insertFree u' T) (WFF.weaken hu.rf T ψ) =
      WFF.weaken hu'.rf T (WFF.subst ι θ hθ hc hΓ hΔ ψ) :=
  WFF.subst_mono_eq _ _ θ hθ hc _ _ _ hΓ _ hΔ _ (Subst.sim_rename_mono hu T hu'.rf) ψ

/-- The same for `Subst.renameTm`: away from the eigenvariable it is the weakened substitution, so a
    hypothesis that does not mention the eigenvariable travels exactly as before. -/
theorem WFF.subst_weaken_renameTm {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u')) (T : VarType)
    (ψ : WFF σ Γ 0) :
    WFF.subst (Subst.renameTmIdx σ ι u u' T hu'.rf) (θ.renameTm u u' T hu'.rf)
        (Subst.ok_renameTm hθ T hu'.rf) (Subst.coh_renameTm hθ hc hu T hu'.rf)
        (hΓ.insertFree u T) (hΔ.insertFree u' T) (WFF.weaken hu.rf T ψ) =
      WFF.weaken hu'.rf T (WFF.subst ι θ hθ hc hΓ hΔ ψ) :=
  WFF.subst_mono_eq _ _ θ hθ hc _ _ _ hΓ _ hΔ _ (Subst.sim_renameTm_mono hu T hu'.rf) ψ

/-- Substituting into a `□`-hypothesis moved into a `◇_x` view. -/
theorem WFF.subst_diaIn_mono {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {x : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hw : (θ.at x).idxAlong [] = ι x)
    (hΓ : Γ.SlotsFrom 0) (hΔb : Δ.boxIn.SlotsFrom 0) (hΔd : (Δ.diaIn (ι x)).SlotsFrom 0)
    (χ : WFF σ Γ.boxIn 0) :
    WFF.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) (hΓ.diaIn x) hΔd
        (WFF.mono (Ctx.le_boxIn_diaIn Γ x) χ) =
      WFF.mono (Ctx.le_boxIn_diaIn Δ (ι x))
        (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔb χ) :=
  WFF.subst_mono_eq _ _ θ.box _ _ (θ.dia x (ι x)) _ _ hΓ.boxIn (hΓ.diaIn x) hΔb hΔd
    ⟨fun v T hv => (by
      rw [Subst.dia_eq_box_mono θ x (ι x) v T hv, Subst.at_mono]
      exact .refl _), fun _ _ _ _ => .refl _⟩ χ
    (Subst.SimHomes.of_eq fun hU =>
      (eq_of_heq (Subst.mono_home_self θ.box (Ctx.le_boxIn_diaIn Δ (ι x)) rfl hU)).symm)

/-- Substituting into a hypothesis moved into the view of the witness `y`: the view's
    substitution is the weakened one away from the content (`Subst.optIn_eq_mono`). -/
theorem WFF.subst_optIn_mono {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hO : ModalSys.Opt = true) {y : VarSymb}
    {X : VarType} (hy : Γ.wit y = some X) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    (hΔo : (Δ.optIn (ι y)).SlotsFrom 0) (hwt : (θ.wit y).isWit = true) (χ : WFF σ Γ 0) :
    WFF.subst ι (θ.optIn y (ι y))
        (Subst.ok_optIn hθ hO hy (hc.wit hO y X hy [] (WitE.lands_nil hwt) (by up_free)) hwt)
        (Subst.coh_optIn hθ hc hO hy hwt) (hΓ.optIn y) hΔo (WFF.mono (Ctx.le_optIn Γ y) χ) =
      WFF.mono (Ctx.le_optIn Δ (ι y)) (WFF.subst ι θ hθ hc hΓ hΔ χ) :=
  WFF.subst_mono_eq _ _ θ hθ hc (θ.optIn y (ι y)) _ _ hΓ (hΓ.optIn y) hΔ hΔo
    ⟨fun v T hv => (by
      rw [Subst.optIn_eq_mono θ hc hO hy hwt v T hv, Subst.at_mono]
      exact .refl _), fun _ _ _ _ => .refl _⟩ χ
    (Subst.SimHomes.of_eq fun hU =>
      (eq_of_heq (Subst.mono_home_self θ (Ctx.le_optIn Δ (ι y)) rfl hU)).symm)

/-- Substituting into the body of `◇⁰_y` read at a present value, weakened, is substituting. -/
theorem WFF.subst_optVal_mono {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hO : ModalSys.Opt = true) {y : VarSymb}
    {X : VarType} (hy : Γ.wit y = some X) (hv : (θ.wit y).isVal = true) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) (χ : WFF σ Γ 0) :
    WFF.subst ι (θ.optVal y) (Subst.ok_optVal hθ hO hy hv) (Subst.coh_optVal hθ hc hO hy hv)
        (hΓ.optIn y) hΔ (WFF.mono (Ctx.le_optIn Γ y) χ) =
      WFF.subst ι θ hθ hc hΓ hΔ χ :=
  (WFF.subst_mono_eq _ (Ctx.Le.refl Δ) θ hθ hc (θ.optVal y) _ _ hΓ (hΓ.optIn y) hΔ hΔ
    ⟨fun v T hv' => (by
      rw [Subst.at_optVal_of hc hO hy hv v T hv', Subst.at_mono, SubE.mono_refl]
      exact .refl _), fun _ y' X' _ => by
        change WitE.Sim X' (θ.wit y') ((θ.wit y').mono (Ctx.Le.refl Δ))
        rw [WitE.mono_refl]
        exact .refl _⟩ χ).trans (WFF.mono_refl _ _)

/-- `χ` from `¬¬χ`, by excluded middle. -/
def Proof.ofNotNot {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {χ : WFF σ Γ 0} (h : χ.neg.neg ∈ Δ) :
    Proof σ Γ Δ χ :=
  .or_elim (.lem χ) (Proof.lookup List.mem_cons_self)
    (.bot_elim χ (.imp_elim (Proof.lookup (List.mem_cons_of_mem _ h))
      (Proof.lookup List.mem_cons_self)))

/-- Discharge hypotheses each provable from the rest. -/
def Proof.cutAll {Γ : Ctx} {H : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} :
    (L : List (WFF σ Γ 0)) → (∀ χ ∈ L, Proof σ Γ H χ) → Proof σ Γ (L ++ H) φ → Proof σ Γ H φ
  | [], _, p => p
  | χ :: L, h, p =>
      Proof.cutAll L (fun χ' hχ' => h χ' (List.mem_cons_of_mem _ hχ'))
        (Proof.cut p (Proof.ofSubset (fun _ hx => List.mem_append_right _ hx)
          (h χ List.mem_cons_self)))

/-- Hypotheses may be weakened to their double negations. -/
def Proof.dneHyps {Γ : Ctx} {ψ₀ φ : WFF σ Γ 0} (L R : List (WFF σ Γ 0))
    (p : Proof σ Γ (ψ₀ :: (L ++ R)) φ) :
    Proof σ Γ (ψ₀ :: (L.map (fun χ => χ.neg.neg) ++ R)) φ :=
  Proof.cutAll L
    (fun χ hχ => Proof.ofNotNot (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map_of_mem hχ))))
    (Proof.ofSubset (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_append_right _ List.mem_cons_self
      · rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
      p)

/-- Substituting into the identity view of `y`, weakened, is weakening the substituted formula. -/
theorem WFF.subst_optInT_mono {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {y : VarSymb} {X : VarType}
    (hy : Γ.witT y = some X) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    (hΔo : (Δ.optInT (ι y)).SlotsFrom 0) (χ : WFF σ Γ 0) :
    WFF.subst ι (θ.optInT y (ι y)) (Subst.ok_optInT hθ hy (hc y _ (Ctx.witT_spec hy).2.2 []
        (by up_free)))
        (Subst.coh_optInT hθ hc hy) (hΓ.optInT y) hΔo (WFF.mono (Ctx.le_optInT Γ y) χ) =
      WFF.mono (Ctx.le_optInT Δ (ι y)) (WFF.subst ι θ hθ hc hΓ hΔ χ) :=
  WFF.subst_mono_eq _ _ θ hθ hc (θ.optInT y (ι y)) _ _ hΓ (hΓ.optInT y) hΔ hΔo
    ⟨fun v T hv => (by
      rw [Subst.at_optInT_of (z := ι y) hc hy (hc y _ (Ctx.witT_spec hy).2.2 []
          (by up_free)) v T hv,
        Subst.at_mono]
      exact .refl _), fun _ _ _ _ => .refl _⟩ χ

theorem SubE.Sim.symm {Δ : Ctx} {U : VarType} {e e' : SubE σ Δ} (h : SubE.Sim U e e') :
    SubE.Sim U e' e := by
  cases h with
  | refl => exact .refl _
  | eta_ren w h => exact .ren_eta w h
  | ren_eta w h => exact .eta_ren w h

/-- ⭐Substituting into the bridge: into the `□` and then the view of the witness `u` is into the
    `◇_u`, weakened (`Subst.simT_dia_box_optIn`). -/
theorem WFF.subst_diaOpt_mono {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {u : VarSymb}
    {X : VarType} (hu : Γ.ref u = some (.VTypeDia X)) (hw : (θ.at u).idxAlong [] = ι u)
    {Y : VarType} (hY : Δ.ref (ι u) = some (.VTypeDia Y)) (hΓ : Γ.SlotsFrom d)
    (hΔd : (Δ.diaIn (ι u)).SlotsFrom d') (hΔo : (Δ.boxIn.optIn (ι u)).SlotsFrom d')
    (φ : WFF σ (Γ.diaIn u) d) :
    WFF.subst ι (θ.box.optIn u (ι u))
        (Subst.ok_optIn (Subst.ok_box hθ) hO (Ctx.boxIn_wit.mpr ⟨hO, hk, hu⟩)
          ((Subst.coh_box hθ hc).wit hO u X (Ctx.boxIn_wit.mpr ⟨hO, hk, hu⟩) []
            (WitE.lands_nil (SubE.isWit_toWit hO hk (Subst.okRef_at hθ hu))) (by up_free))
          (SubE.isWit_toWit hO hk (Subst.okRef_at hθ hu)))
        (Subst.coh_optIn (Subst.ok_box hθ) (Subst.coh_box hθ hc) hO
          (Ctx.boxIn_wit.mpr ⟨hO, hk, hu⟩) (SubE.isWit_toWit hO hk (Subst.okRef_at hθ hu)))
        (hΓ.boxIn.optIn u) hΔo (WFF.mono (Ctx.le_diaIn_boxIn_optIn hO hu hk) φ) =
      WFF.mono (Ctx.le_diaIn_boxIn_optIn hO hY hk)
        (WFF.subst ι (θ.dia u (ι u)) (Subst.ok_dia hθ ⟨X, hu⟩ hw) (Subst.coh_dia hθ hc ⟨X, hu⟩)
          (hΓ.diaIn u) hΔd φ) :=
  WFF.subst_mono_eq _ _ (θ.dia u (ι u)) _ _ (θ.box.optIn u (ι u)) _ _ (hΓ.diaIn u)
    (hΓ.boxIn.optIn u) hΔd hΔo
    ⟨fun v T hv => (Subst.simT_dia_box_optIn hθ hO hk hu (Ctx.le_diaIn_boxIn_optIn hO hY hk) v T
      hv).symm, fun _ _ _ _ => by
        change WitE.Sim _ ((θ.box.wit _).mono (Ctx.le_optIn Δ.boxIn (ι u)))
          ((((θ.at _).toWit).mono (Ctx.le_boxIn_diaIn Δ (ι u))).mono
            (Ctx.le_diaIn_boxIn_optIn hO hY hk))
        rw [WitE.mono_mono]
        exact .refl _⟩ φ

/-- Under T and 4 with `Opt` (docs §12.53): on the `◇_z` view, the `□` view of `θ` with the kept
    object `z.keep` opened at the identity as `w.keep` is `θ.dia z w`, weakened — the bridge's
    substitution (`WFF.subst_diaOpt`). -/
theorem Subst.simT_optInT_dia {Γ Δ : Ctx} {θ : Subst σ Δ}
    (hk : ModalSys.keepOpt = true) (z : VarSymb) {w : VarSymb}
    (L : (Δ.diaIn w).Le (Δ.boxIn.optInT (.step w .keep))) :
    Subst.SimT (Γ.diaIn z) (θ.box.optInT (.step z .keep) (.step w .keep))
      ((θ.dia z w).mono L) := by
  refine Subst.simT_of ?_
  intro v T _ hv
  match v with
  | .step u .dia =>
      have := (Ctx.diaIn_dia hv).1
      rw [hk] at this
      cases this
  | .step u .at =>
      obtain ⟨-, rfl, -⟩ := Ctx.diaIn_at hv
      change SubE.Sim T ((θ.box.optInT (.step z .keep) (.step w .keep))
          (.step (.step z .keep) .at))
        (SubE.mono L (if h : ModalSys.keepOpt = true ∧ VarSymb.step z .keep = .step z .keep then
          (θ.at z).keptAt h.1 w else SubE.hide))
      rw [dif_pos ⟨hk, rfl⟩, Subst.optInT_content, Subst.at_nonproj _ rfl]
      unfold SubE.keptAt
      change SubE.Sim T (SubE.atBody _ ((θ.at z).keepE))
        (SubE.mono L (SubE.mono _ (SubE.atBody _ (θ.at z).keepE)))
      rw [SubE.mono_mono, SubE.mono_refl]
      exact .refl _
  | .step u .box =>
      change SubE.Sim T ((θ.box.optInT _ _) (.step u .box))
        (SubE.mono L (((θ.at u).unbox).mono (Ctx.le_boxIn_diaIn Δ w)))
      rw [Subst.optInT_ne _ _ (fun h => by cases h)]
      change SubE.Sim T (SubE.mono _ ((θ.at u).unbox)) _
      simp only [SubE.mono_mono]
      exact .refl _
  | .step u .keep =>
      change SubE.Sim T ((θ.box.optInT _ _) (.step u .keep))
        (SubE.mono L (((θ.at u).keepE).mono (Ctx.le_boxIn_diaIn Δ w)))
      rw [Subst.optInT_ne _ _ (fun h => by cases h)]
      change SubE.Sim T (SubE.mono _ ((θ.at u).keepE)) _
      simp only [SubE.mono_mono]
      exact .refl _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

/-- ⭐**The bridge's formula is closed under substitution**, in both its forms (`WFF.diaOpt`):
    along the arrow by `WFF.subst_diaOpt_mono`; at the identity (T and 4 with `Opt`) the kept
    object `u.keep` goes to `(ι u).keep` (`Subst.coh_keep_dia`) and the view's substitution is
    `θ.dia`'s, weakened (`Subst.simT_optInT_dia`). -/
theorem WFF.subst_diaOpt {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hO : ModalSys.Opt = true) {u : VarSymb}
    (hu : ∃ X, Γ.ref u = some (.VTypeDia X)) (hw : (θ.at u).idxAlong [] = ι u)
    (hwu : ∃ Y, Δ.ref (ι u) = some (.VTypeDia Y)) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d')
    (φ : WFF σ (Γ.diaIn u) d) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.diaOpt hO u hu φ) =
      WFF.diaOpt hO (ι u) hwu
        (WFF.subst ι (θ.dia u (ι u)) (Subst.ok_dia hθ hu hw) (Subst.coh_dia hθ hc hu)
          (hΓ.diaIn u) (hΔ.diaIn (ι u)) φ) := by
  obtain ⟨X, hX⟩ := id hu
  obtain ⟨Y, hY⟩ := id hwu
  by_cases hk : ModalSys.keepOpt = true
  · obtain ⟨hk', -⟩ := ModalSys.keepOpt_flags hk
    obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk'
    rw [WFF.diaOpt_ident hO hk u hu φ, WFF.diaOpt_ident hO hk (ι u) hwu _]
    have hb : Γ.boxIn.witT (.step u .keep) = some X :=
      Ctx.witT_of hT hO ((Ctx.ref_nonproj _ rfl).trans (Ctx.boxIn_keep_of' hF hX rfl))
    have hι : ι (.step u .keep) = .step (ι u) .keep := Subst.coh_keep_dia hθ hc hX
    have hwk : (θ.box.at (.step u .keep)).idxAlong [] = .step (ι u) .keep :=
      Subst.idx_box_keep_dia hF hθ hc hX
    have hθ₁ := Subst.ok_optInT (Subst.ok_box hθ) hb hwk
    have hc₁ : Subst.Coh ι (Γ.boxIn.optInT (.step u .keep))
        (θ.box.optInT (.step u .keep) (.step (ι u) .keep)) :=
      hι ▸ Subst.coh_optInT (Subst.ok_box hθ) (Subst.coh_box hθ hc) hb
    have L := Ctx.le_diaIn_optInT hk Δ (ι u)
    change (WFF.box (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn
      (WFF.optx hO .ident (.step u .keep) (Ctx.boxIn_witT_keep hk hu)
        (WFF.mono (Ctx.le_diaIn_optInT hk Γ u) φ))).neg).neg = _
    rw [WFF.subst_optxT_eq θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn hO
      (.step u .keep) (Ctx.boxIn_witT_keep hk hu) _ hι (Ctx.boxIn_witT_keep hk hwu) hθ₁ hc₁]
    refine congrArg (fun χ => (WFF.box (WFF.optx hO .ident _ _ χ).neg).neg) ?_
    exact WFF.subst_mono_eq _ _ (θ.dia u (ι u)) _ _ _ _ _ _ _ _ _
      ⟨Subst.simT_optInT_dia hk u L, fun _ y _ hy =>
        absurd (Ctx.boxIn_wit.mp hy).2.1 (by rw [hk]; decide)⟩ φ
  · have hk' : ModalSys.keepOpt = false := Bool.eq_false_iff.mpr hk
    rw [WFF.diaOpt_arrow hO u hu φ hk', WFF.diaOpt_arrow hO (ι u) hwu _ hk']
    have hwt : (θ.box.wit u).isWit = true := SubE.isWit_toWit hO hk' (Subst.okRef_at hθ hX)
    change (WFF.box (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn
      (WFF.optx hO .arrow u _ (WFF.mono _ φ))).neg).neg = _
    rw [WFF.subst_optx_wit _ _ _ _ _ _ hO u _ _ hwt]
    exact congrArg (fun χ => (WFF.box (WFF.optx hO .arrow (ι u) _ χ).neg).neg)
      (WFF.subst_diaOpt_mono θ hθ hc hO hk' hX hw hY hΓ (hΔ.diaIn _) (hΔ.boxIn.optIn _) φ)

/-- Substituting into pair elimination's formula: the components go to the projections. -/
theorem WFF.subst_bindPair {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (u₁ u₂ z : ℕ) (hu : u₁ ≠ u₂)
    (hz₁ : z ≠ u₁) (hu₁ : Γ.RootFresh (.free u₁)) (hu₂ : Γ.RootFresh (.free u₂))
    (hzf : Γ.RootFresh (.free z)) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0) (A B : VarType)
    (θ : Subst σ Δ) (hθ : Subst.Ok (Γ.insert (.free z) (.VTypeProd A B)) θ)
    (hc : Subst.Coh ι (Γ.insert (.free z) (.VTypeProd A B)) θ)
    (φ : WFF σ ((Γ.insert (.free u₁) A).insert (.free u₂) B) 0) :
    WFF.subst ι θ hθ hc (hΓ.insertFree z _) hΔ
        (WFF.bindPair u₁ u₂ z hu hz₁ hu₁ hu₂ hzf hΓ A B φ) =
      WFF.subst (Subst.pairSplitIdx ι θ u₁ u₂ z) (θ.pairSplit u₁ u₂ z)
        (Subst.ok_pairSplit hzf hθ) (Subst.coh_pairSplit hu hz₁ hu₁ hu₂ hzf hθ hc)
        ((hΓ.insertFree u₁ A).insertFree u₂ B) hΔ φ := by
  have hne₁₂ : Root.free u₁ ≠ Root.free u₂ := fun h => hu (Root.free.inj h)
  have hne_z₁ : Root.free z ≠ Root.free u₁ := fun h => hz₁ (Root.free.inj h)
  have he₁ : ((θ (.root (.free z))).proj .fst).OkRef A :=
    SubE.okRef_proj (Subst.okRef_pairEntry hθ) rfl rfl
  have hr₁ : (Γ.insert (.free z) (.VTypeProd A B)).RootFresh (.free u₁) :=
    hu₁.insert_ne hne_z₁ _
  have hθ₅ := Subst.ok_set (r := .free u₁) hθ he₁
  have hc₅ := Subst.coh_set (r := .free u₁) hθ hc hr₁ he₁
  have hsw : ((Γ.insert (.free u₁) A).insert (.free z) (.VTypeProd A B)).Le
      ((Γ.insert (.free z) (.VTypeProd A B)).insert (.free u₁) A) :=
    Ctx.insert_swap_le hne_z₁.symm _ _
  let φ₁ : WFF σ ((Γ.insert (.free u₁) A).insert (.free z) (.VTypeProd A B)) 0 :=
    WFF.renameRoot (.free u₂) (hu₂.insert_ne hne₁₂ A)
      (Ctx.le_insert (hzf.insert_ne hne_z₁.symm A).rf _) (.step (.root (.free z)) .snd)
      (Ctx.ref_insert_snd _ _ A B) ((hΓ.insertFree u₁ A).insertFree u₂ B)
      ((hΓ.insertFree u₁ A).insertFree z _) φ
  -- `u₁ ↦ z.fst`, then `θ`
  refine (WFF.subst_comp (Subst.single (.free u₁) (.ren (.step (.root (.free z)) .fst))) θ _
    (Subst.ok_single (Ctx.Le.refl _) (Ctx.ref_insert_fst _ _ A B))
    (Subst.coh_single hr₁ (Ctx.Le.refl _) (Ctx.ref_insert_fst _ _ A B)) hθ hc hθ₅ hc₅
    ((hΓ.insertFree z _).insertFree u₁ A) (hΓ.insertFree z _) hΔ ?_ (WFF.mono hsw φ₁)
    (Subst.simHomes_comp_idL _ _ (fun hU => hc.home hU) rfl (fun _ => HEq.rfl)
      fun _ => rfl)).trans ?_
  · refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_
    intro v U hlp hv
    rw [Subst.comp_apply]
    by_cases hvr : v = .root (.free u₁)
    · subst hvr
      rw [Subst.set_root, Subst.single_root]
      exact .refl _
    · rw [Subst.set_ne _ _ hvr, Subst.single_ne _ hvr, SubE.comp_ren, Subst.at_nonproj θ hlp]
      exact .refl _
  -- undo the reordering, then `u₂ ↦ z.snd`, then `θ₅`
  refine (WFF.subst_mono hsw _ hθ₅ hc₅ ((hΓ.insertFree u₁ A).insertFree z _)
    ((hΓ.insertFree z _).insertFree u₁ A) hΔ φ₁).trans ?_
  refine WFF.subst_comp (Subst.single (.free u₂) (.ren (.step (.root (.free z)) .snd)))
    (θ.set (.free u₁) ((θ (.root (.free z))).proj .fst)) _
    (Subst.ok_single (Ctx.le_insert (hzf.insert_ne hne_z₁.symm A).rf _)
      (Ctx.ref_insert_snd _ _ A B))
    (Subst.coh_single (hu₂.insert_ne hne₁₂ A) (Ctx.le_insert (hzf.insert_ne hne_z₁.symm A).rf _)
      (Ctx.ref_insert_snd _ _ A B))
    (hθ₅.restrict hsw) (hc₅.restrict hsw) _ _ ((hΓ.insertFree u₁ A).insertFree u₂ B)
    ((hΓ.insertFree u₁ A).insertFree z _) hΔ ?_ φ
    (Subst.simHomes_comp_idL _ _ (fun hU => hc.home hU) rfl (fun _ => HEq.rfl) fun _ => rfl)
  refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_
  intro v U hlp hv
  rw [Subst.comp_apply]
  by_cases hvr : v = .root (.free u₂)
  · subst hvr
    rw [Subst.pairSplit, Subst.set_root, Subst.single_root, SubE.comp_ren]
    change SubE.Sim U _ (((θ.set (.free u₁) ((θ (.root (.free z))).proj .fst))
      (.root (.free z))).proj .snd)
    rw [Subst.set_ne _ _ (fun h => hne_z₁ (VarSymb.root.inj h))]
    exact .refl _
  · rw [Subst.pairSplit, Subst.set_ne _ _ hvr, Subst.single_ne _ hvr, SubE.comp_ren,
      Subst.at_nonproj _ hlp]
    exact .refl _

end Commute

/-! ## Substitution in proofs -/

/-- Substituting into the `here` reading of a `□`-view formula with a hole: the term substitutes,
    and the hole formula substitutes one view in, under the slot. -/
theorem WFF.subst_hereRead {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (hT : ModalSys.T = true) (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0) {A : VarType} {a : Ann A} (t : Term σ Γ A a)
    (ψ : WFF σ (Γ.boxIn.insert (.bnd 0) A) 1) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.hereRead hT t ψ) =
      WFF.hereRead hT (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι 0 0) (θ.box.under 0 0 A hΔ.boxIn.rf)
          (Subst.ok_under (Subst.ok_box hθ) A hΔ.boxIn.rf)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn A hΔ.boxIn.rf)
          (hΓ.boxIn.insert A) (hΔ.boxIn.insert A) ψ) := by
  refine (WFF.subst_instantiate θ hθ hc hΓ hΔ t _).trans ?_
  exact congrArg (WFF.instantiate hΔ (Term.subst ι θ hθ hc t))
    (WFF.collapse_subst
      ((Ctx.collapses_boxIn_self hT Γ).insert (hΓ.boxIn.rootFresh le_rfl) A)
      ((Ctx.collapses_boxIn_self hT Δ).insert (hΔ.boxIn.rootFresh le_rfl) A)
      (θ.box.under 0 0 A hΔ.boxIn.rf) (Subst.ok_under (Subst.ok_box hθ) A hΔ.boxIn.rf)
      (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn A hΔ.boxIn.rf)
      (θ.under 0 0 A hΔ.rf) (Subst.ok_under hθ A hΔ.rf)
      (Subst.coh_under hθ hc hΓ A hΔ.rf)
      (hΓ.boxIn.insert A) (hΓ.insert A) (hΔ.boxIn.insert A) (hΔ.insert A)
      (Subst.corr_under (Subst.ok_box hθ) (Subst.corr_box_self hT hθ) hΓ.boxIn A
        hΔ.boxIn.rf hΔ.rf (hΔ.boxIn.rootFresh le_rfl))
      ψ (fun _ => (Subst.corrW_box_self hT hθ).under hΓ.boxIn A hΔ.boxIn.rf hΔ.rf
        (hΔ.boxIn.rootFresh le_rfl))).symm

/-- The `.dia` arm of `WFF.subst`, stated with the target witness address as a *variable*.

    `WFF.subst` builds the node at `ι x`, and callers usually want it at some `y` with `ι x = y`
    only propositionally.  Rewriting that in place is not possible: the address occurs in the type
    of the body, and the `Subst.ok_dia` / `Subst.coh_dia` arguments the arm generates mention `ι x`
    inside their own types, so it cannot be abstracted uniformly — `rw` fails the motive check and
    `generalize` fails outright.  Taking `y` as a variable and the right-hand side's side conditions
    as hypotheses fixes both problems: `subst hxy` rewrites uniformly, and `Ok`, `Coh` and
    `SlotsFrom` are `Prop`s, so what is left is proof irrelevance. -/
theorem WFF.subst_dia {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d')
    {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (y : VarSymb) (hxy : ι x = y)
    (hy : ∃ X, Δ.ref y = some (.VTypeDia X))
    (hθy : Subst.Ok (Γ.diaIn x) (θ.dia x y)) (hcy : Subst.Coh ι (Γ.diaIn x) (θ.dia x y))
    (hsy : (Δ.diaIn y).SlotsFrom d') (φ : WFF σ (Γ.diaIn x) d) :
    WFF.subst ι θ hθ hc hΓ hΔ (.dia x hx φ) =
      .dia y hy (WFF.subst ι (θ.dia x y) hθy hcy (hΓ.diaIn x) hsy φ) := by
  subst hxy
  rfl

/-- ⭐**Substitution commutes with equality at every type.**  At `◇` the equality is
    `□_x (eqRec A t s)`, and substitution sends both the `□_x` and the two terms to the witness's
    image `ι x`, with the bodies under `θ.dia x (ι x)` — the same arm on both sides, so the case is
    the inductive hypothesis there.  (`WFF.subst_eqRec` is the `◇`-free special case.) -/
theorem WFF.subst_eqRec_gen {ι : VarSymb → VarSymb} :
    {Γ Δ : Ctx} → {d d' : ℕ} → (θ : Subst σ Δ) → (hθ : Subst.Ok Γ θ) → (hc : Subst.Coh ι Γ θ) →
    (hΓ : Γ.SlotsFrom d) → (hΔ : Δ.SlotsFrom d') → (T : VarType) → {a : Ann T} →
    (t : Term σ Γ T a) → (s : Term σ Γ T a) →
    WFF.subst ι θ hθ hc hΓ hΔ (eqRec T t s : WFF σ Γ d) =
      eqRec T (Term.subst ι θ hθ hc t) (Term.subst ι θ hθ hc s)
  | _, _, _, _, _, _, _, _, _, .Var, .var, t, s => by
      have e : ∀ {Γ' : Ctx} {e' : ℕ} (u v : Term σ Γ' .Var .var),
          (eqRec .Var u v : WFF σ Γ' e') = .eq u v := by
        intro _ _ u v
        cases u <;> cases v <;> rfl
      rw [e t s, e _ _]
      rfl
  | _, _, _, _, _, _, _, _, _, .VTypeOne, .one, .unit, .unit => rfl
  | _, _, _, _, θ, hθ, hc, hΓ, hΔ, .VTypeProd A B, .prod _ _, .pair t₁ t₂, .pair s₁ s₂ => by
      change WFF.and (WFF.subst ι θ hθ hc hΓ hΔ (eqRec A t₁ s₁))
        (WFF.subst ι θ hθ hc hΓ hΔ (eqRec B t₂ s₂)) = _
      rw [WFF.subst_eqRec_gen θ hθ hc hΓ hΔ A t₁ s₁, WFF.subst_eqRec_gen θ hθ hc hΓ hΔ B t₂ s₂]
      rfl
  | _, _, _, _, θ, hθ, hc, hΓ, hΔ, .VTypeBox A, .box _, .boxtm t, .boxtm s => by
      change WFF.box (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc)
        hΓ.boxIn hΔ.boxIn (eqRec A t s)) = _
      rw [WFF.subst_eqRec_gen θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn A t s]
      rfl
  | _, _, _, _, θ, hθ, hc, hΓ, hΔ, .VTypeDia A, .dia x _, .diatm _ hx t, .diatm _ _ s => by
      obtain ⟨X, hr⟩ := id hx
      have hw : (θ.at x).idxAlong [] = ι x := hc x _ hr [] (by up_free)
      exact congrArg (WFF.boxx (ι x) (SubE.ref_witness (Subst.okRef_at hθ hr) hw))
        (WFF.subst_eqRec_gen (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
          (hΓ.diaIn x) (hΔ.diaIn (ι x)) A t s)

/-- ⭐Substituting into the reading of a hole formula inside `◇_x`, with the view term in its hole.
    The witness index is handled by the caller (`WFF.subst_dia`); here the body and the hole formula
    each get their own substitution, and the two `□`-view substitutions are reconciled by
    `Subst.dia_eq_box_mono`: away from the slot, the `◇_y` view of `θ` is the `□` view of `θ`
    weakened into that view. -/
theorem WFF.subst_viewReadTm {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {x : VarSymb} (y : VarSymb)
    (hθy : Subst.Ok (Γ.diaIn x) (θ.dia x y)) (hcy : Subst.Coh ι (Γ.diaIn x) (θ.dia x y))
    (hsy : (Δ.diaIn y).SlotsFrom 0) {A : VarType} {a : Ann A} (bd : Term σ (Γ.diaIn x) A a)
    (ψ : WFF σ (Γ.boxIn.insert (.bnd 0) A) 1) :
    WFF.subst ι (θ.dia x y) hθy hcy (hΓ.diaIn x) hsy (WFF.viewReadTm bd ψ) =
      WFF.viewReadTm (Term.subst ι (θ.dia x y) hθy hcy bd)
        (WFF.subst (VarSymb.shiftSlot ι 0 0) (θ.box.under 0 0 A hΔ.boxIn.rf)
          (Subst.ok_under (Subst.ok_box hθ) A hΔ.boxIn.rf)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn A hΔ.boxIn.rf)
          (hΓ.boxIn.insert A) (hΔ.boxIn.insert A) ψ) := by
  have hmono : Δ.boxIn.Le (Δ.diaIn y) := Ctx.le_boxIn_diaIn Δ y
  have hma : ∀ {Δ₁ Δ₂ : Ctx} (θ' : Subst σ Δ₁) (hle : Δ₁.Le Δ₂) (v : VarSymb),
      θ'.mono hle v = (θ' v).mono hle := fun _ _ _ => rfl
  refine (WFF.subst_instantiate (θ.dia x y) hθy hcy (hΓ.diaIn x) hsy bd _).trans ?_
  refine congrArg (WFF.instantiate hsy (Term.subst ι (θ.dia x y) hθy hcy bd)) ?_
  rw [WFF.subst_mono ((Ctx.le_boxIn_diaIn Γ x).insert (.bnd 0) A) _ _ _
      (hΓ.boxIn.insert A) ((hΓ.diaIn x).insert A) (hsy.insert A) ψ,
    WFF.mono_subst (hmono.insert (.bnd 0) A) (θ.box.under 0 0 A hΔ.boxIn.rf)
      (Subst.ok_under (Subst.ok_box hθ) A hΔ.boxIn.rf)
      (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn A hΔ.boxIn.rf)
      (hΓ.boxIn.insert A) (hΔ.boxIn.insert A) (hsy.insert A) ψ]
  refine WFF.subst_congr _ _ _ _ _ _ _ _ (Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_) ψ
  intro v U hlp hv
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    rw [Subst.under_slot _ _ _ _ _,
      hma _ _ _,
      Subst.under_slot _ _ _ _ _]
    exact .refl _
  · have hv' : Γ.boxIn v = some U := Ctx.insert_ne_some hv hvr
    have hvr' : Γ.boxIn.ref v = some U := (Ctx.ref_nonproj Γ.boxIn hlp).trans hv'
    rw [show (θ.dia x y).under 0 0 A hsy.rf v = ((θ.dia x y) v).mono
          (Ctx.le_insert hsy.rf A) from if_neg hvr,
      hma _ _ _,
      show θ.box.under 0 0 A hΔ.boxIn.rf v = (θ.box v).mono (Ctx.le_insert hΔ.boxIn.rf A) from
        if_neg hvr,
      SubE.mono_mono, ← Subst.at_nonproj (θ.dia x y) hlp, ← Subst.at_nonproj θ.box hlp,
      Subst.dia_eq_box_mono θ x y v U hvr', SubE.mono_mono]
    exact .refl _
/-- Substituting into the `◇_c` reading, with the eigenvariable `c` renamed to `c'`.

    The witness index is dealt with by `WFF.subst_dia` above: the `.dia` arm builds the node at
    `ι x`, which here is `VarSymb.renameIdx ι c c' (.root (.free c))`, only propositionally equal to
    `.root (.free c')` — it reduces to an `if` on `Root.free c = Root.free c`, and `Nat.decEq c c`
    does not reduce for a variable `c`.

    The body is the `◇` counterpart of `WFF.subst_bindFree`: both sides are a `WFF.renameRoot`, so
    each is composed by `WFF.subst_comp` against the common substitution
    `(θ.box.mono _).set (.bnd 0) (.ren (.step (.root (.free c')) .dia))`, which sends the slot to
    `c'.dia` and each `□` entry to its weakening into the `◇_{c'}` view.  Of the two `Subst.Sim`
    obligations, the first goes through `Subst.dia_eq_box_mono` away from the slot — with
    `θ.rename`'s entries related to `θ`'s by `Subst.at_eq_mono_of` and freshness of `c` in `Γ`,
    then `SubE.unbox_mono` / `SubE.keepE_mono` — and through `SubE.diaBody` on a `.ren` at the
    slot; the second is `Subst.under_eq_mono` with the `SubE.comp_mono` / `idRen` step, exactly as
    in `WFF.subst_bindFree`. -/
theorem WFF.subst_diaViewRead {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {c c' : ℕ} (hcf : Γ.RootFresh (.free c)) (hcf' : Δ.RootFresh (.free c'))
    (A : VarType) (ψ : WFF σ (Γ.boxIn.insert (.bnd 0) A) 1)
    (_hO : ModalSys.Opt = false := by opt_off) :
    WFF.subst (VarSymb.renameIdx ι c c') (θ.rename c c' (.VTypeDia A) hcf'.rf)
        (Subst.ok_rename hθ (.VTypeDia A) hcf'.rf)
        (Subst.coh_rename hθ hc hcf (.VTypeDia A) hcf'.rf)
        (hΓ.insertFree c (.VTypeDia A)) (hΔ.insertFree c' (.VTypeDia A))
        (WFF.dia (.root (.free c)) ⟨A, Ctx.ref_insert_root Γ (.free c) (.VTypeDia A)⟩
          (WFF.viewRead c hcf A ψ)) =
      WFF.dia (.root (.free c')) ⟨A, Ctx.ref_insert_root Δ (.free c') (.VTypeDia A)⟩
        (WFF.viewRead c' hcf' A
          (WFF.subst (VarSymb.shiftSlot ι 0 0) (θ.box.under 0 0 A hΔ.boxIn.rf)
            (Subst.ok_under (Subst.ok_box hθ) A hΔ.boxIn.rf)
            (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn A hΔ.boxIn.rf)
            (hΓ.boxIn.insert A) (hΔ.boxIn.insert A) ψ)) := by
  have hrefΓ : (Γ.insert (.free c) (.VTypeDia A)).ref (.root (.free c)) = some (.VTypeDia A) :=
    Ctx.ref_insert_root Γ (.free c) (.VTypeDia A)
  have hx : ∃ X, (Γ.insert (.free c) (.VTypeDia A)).ref (.root (.free c)) = some (.VTypeDia X) :=
    ⟨A, hrefΓ⟩
  have hy : ∃ X, (Δ.insert (.free c') (.VTypeDia A)).ref (.root (.free c')) = some (.VTypeDia X) :=
    ⟨A, Ctx.ref_insert_root Δ (.free c') (.VTypeDia A)⟩
  have hidx : VarSymb.renameIdx ι c c' (.root (.free c)) = .root (.free c') := if_pos rfl
  have hθr := Subst.ok_rename (u := c) hθ (.VTypeDia A) hcf'.rf
  have hcr := Subst.coh_rename hθ hc hcf (.VTypeDia A) hcf'.rf
  have hw : ((θ.rename c c' (.VTypeDia A) hcf'.rf).at (.root (.free c))).idxAlong [] =
      .root (.free c') := (hcr (.root (.free c)) _ hrefΓ [] (by up_free)).trans hidx
  refine (WFF.subst_dia _ hθr hcr (hΓ.insertFree c (.VTypeDia A))
    (hΔ.insertFree c' (.VTypeDia A)) hx (.root (.free c')) hidx hy
    (Subst.ok_dia hθr hx hw) (hidx ▸ Subst.coh_dia hθr hcr hx)
    ((hΔ.insertFree c' (.VTypeDia A)).diaIn _) _).trans ?_
  refine congrArg (WFF.dia (.root (.free c')) hy) ?_
  -- Both sides are a `renameRoot`, i.e. a `subst` by `single (.bnd 0) (.ren _)`; compose each
  -- against the common substitution `θ₃`, which sends the slot to `c'.dia` and everything else
  -- to its `□` entry weakened into the `◇_{c'}` view.
  have hmono : Δ.boxIn.Le ((Δ.insert (.free c') (.VTypeDia A)).diaIn (.root (.free c'))) :=
    (Ctx.le_insert hcf'.rf (.VTypeDia A)).boxIn.trans
      (Ctx.le_boxIn_diaIn _ (.root (.free c')))
  have hedge : ((Δ.insert (.free c') (.VTypeDia A)).diaIn (.root (.free c'))).ref
      (.step (.root (.free c')) .dia) = some A :=
    Ctx.ref_diaIn_of (Ctx.ref_insert_root Δ (.free c') (.VTypeDia A))
  have hθ₃ : Subst.Ok (Γ.boxIn.insert (.bnd 0) A)
      ((θ.box.mono hmono).set (.bnd 0) (.ren (.step (.root (.free c')) .dia))) :=
    Subst.ok_set (Subst.ok_mono (Subst.ok_box hθ) hmono)
      (e := .ren (.step (.root (.free c')) .dia)) hedge
  have hc₃ : Subst.Coh (Subst.setIdx ι (.bnd 0) (.ren (.step (.root (.free c')) .dia)))
      (Γ.boxIn.insert (.bnd 0) A)
      ((θ.box.mono hmono).set (.bnd 0) (.ren (.step (.root (.free c')) .dia))) :=
    Subst.coh_set (Subst.ok_mono (Subst.ok_box hθ) hmono)
      (Subst.coh_mono (Subst.coh_box hθ hc) hmono) (hΓ.boxIn.rootFresh le_rfl)
      (e := .ren (.step (.root (.free c')) .dia)) hedge
  refine (WFF.subst_comp _ _ _ _ _ _ _ hθ₃ hc₃ _ _ _ ?_ ψ).trans
    (WFF.subst_comp _ _ _ _ _ _ _ hθ₃ hc₃ _ _ _ ?_ ψ).symm
  · -- `single (.bnd 0) (.ren c.dia)` then the `◇_{c'}` view of the renamed substitution.
    have hat : ∀ w T, Γ.ref w = some T →
        (θ.rename c c' (.VTypeDia A) hcf'.rf).at w =
          (θ.at w).mono (Ctx.le_insert hcf'.rf (.VTypeDia A)) :=
      Subst.at_eq_mono_of _ (fun w T _ hw =>
        Subst.rename_ne θ c' (.VTypeDia A) hcf'.rf (fun he => by
          subst he
          rw [hcf.root] at hw
          cases hw))
    have hbox : ∀ w T, Γ.boxIn.ref w = some T →
        (θ.rename c c' (.VTypeDia A) hcf'.rf).box.at w =
          (θ.box.at w).mono ((Ctx.le_insert hcf'.rf (.VTypeDia A)).boxIn) :=
      Subst.at_eq_mono_of _ (fun w T _ hw => by
        match w with
        | .step u .box =>
            change ((θ.rename c c' (.VTypeDia A) hcf'.rf).at u).unbox = _
            rw [hat u _ (Ctx.boxIn_step_box hw), SubE.unbox_mono]
            rfl
        | .step u .keep =>
            obtain ⟨hF, hu, _⟩ := Ctx.boxIn_keep hw
            change ((θ.rename c c' (.VTypeDia A) hcf'.rf).at u).keepE = _
            rw [hat u _ hu, SubE.keepE_mono]
            rfl
        | .root _ => cases hw
        | .step _ .fst => cases hw
        | .step _ .snd => cases hw
        | .step _ .dia => cases hw
        | .step _ .here => cases hw)
    refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_
    intro v U hlp hv
    rw [Subst.comp_apply]
    by_cases hvr : v = .root (.bnd 0)
    · subst hvr
      rw [Subst.set_root, Subst.single_root, SubE.comp_ren,
        Subst.at_nonproj _ (rfl : (VarSymb.step (.root (.free c)) .dia).lastProj = false)]
      change SubE.Sim U (SubE.ren (.step (.root (.free c')) .dia))
        (if (VarSymb.root (.free c)) = (VarSymb.root (.free c)) then
          ((θ.rename c c' (.VTypeDia A) hcf'.rf).at (.root (.free c))).diaBody
            (.root (.free c'))
          else SubE.hide)
      rw [if_pos rfl, show (θ.rename c c' (.VTypeDia A) hcf'.rf).at (.root (.free c)) =
        SubE.ren (.root (.free c')) from Subst.rename_root θ c c' (.VTypeDia A) hcf'.rf]
      exact .refl _
    · have hv' : Γ.boxIn v = some U := Ctx.insert_ne_some hv hvr
      have hvr' : Γ.boxIn.ref v = some U := (Ctx.ref_nonproj Γ.boxIn hlp).trans hv'
      rw [Subst.set_ne _ _ hvr, Subst.single_ne _ hvr, SubE.comp_ren,
        Subst.dia_eq_box_mono _ _ _ v U
          (((Ctx.le_insert hcf.rf (.VTypeDia A)).boxIn).ref hvr'),
        hbox v U hvr', SubE.mono_mono, Subst.at_nonproj θ.box hlp]
      exact .refl _
  · -- The `□` view under the slot, then `single (.bnd 0) (.ren c'.dia)`.
    refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_
    intro v U hlp hv
    rw [Subst.comp_apply]
    by_cases hvr : v = .root (.bnd 0)
    · subst hvr
      rw [Subst.set_root,
        Subst.under_slot _ _ _ _ _, SubE.comp_ren, Subst.at_nonproj _ hlp, Subst.single_root]
      exact .refl _
    · have hv' : Γ.boxIn v = some U := Ctx.insert_ne_some hv hvr
      rw [Subst.set_ne _ _ hvr,
        show θ.box.under 0 0 A hΔ.boxIn.rf v = (θ.box v).mono
          (Ctx.le_insert hΔ.boxIn.rf A) from if_neg hvr,
        SubE.comp_mono (Subst.idRen _) Subst.ok_idRen Subst.coh_idRen
          (Ctx.le_insert hΔ.boxIn.rf A) hmono _ _ _
          (fun w _ hw' => by
            rw [Subst.single_at_ne (Ctx.ref_rt_ne (hΔ.boxIn.rootFresh le_rfl) hw'),
              Subst.at_idRen]
            rfl)
          (Subst.ok_box hθ v U hlp hv'),
        SubE.comp_idRen]
      exact .refl _


/-! ## The pinned form of the realisation rules

`WFF.viewReadTm` at the η-expansion of the witness content is the reading `WFF.viewReadAt`, so the
rules specialise to the form one expects, `Here x t, □_x χ ⊢ χ(t)` and `Here x t, χ(t) ⊢ ◇_x χ`,
with `χ(t) = WFF.realiseAt`.
-/

/-- ⭐The general reading at the witness content is the pinned one: the two substitutions send the
    slot to `x.dia` as a term and as a renaming, which is exactly `SubE.Sim.eta_ren`. -/
theorem WFF.viewReadTm_eta {Γ : Ctx} [Γ.NoSlots] {x : VarSymb} {A : VarType}
    (hx : Γ.ref x = some (.VTypeDia A)) (ψ : WFF σ (Γ.boxIn.insert (.bnd 0) A) 1)
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    WFF.viewReadTm (Term.eta (.step x .dia) A (Ctx.ref_diaIn_of hx)) ψ =
      WFF.renameRoot (.bnd 0) ((Ctx.NoSlots.slots (Γ := Γ.boxIn)).rootFresh (le_refl 0))
        (Ctx.le_boxIn_diaIn Γ x) (.step x .dia) (Ctx.ref_diaIn_of hx)
        ((Ctx.NoSlots.slots (Γ := Γ.boxIn)).insert A) (Ctx.NoSlots.slots (Γ := Γ.diaIn x)) ψ := by
  refine (WFF.subst_mono ((Ctx.le_boxIn_diaIn Γ x).insert (.bnd 0) A) _ _ _
    ((Ctx.NoSlots.slots (Γ := Γ.boxIn)).insert A) _ _ ψ).trans ?_
  refine WFF.subst_congr _ _ _ _ _ _ _ _ (Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_) ψ
  intro v U _ hv
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    have hUA : U = A := by simpa [Ctx.insert] using hv.symm
    subst hUA
    rw [Subst.single_root, Subst.single_root]
    exact .eta_ren _ (Ctx.ref_diaIn_of hx)
  · rw [Subst.single_ne _ hvr, Subst.single_ne _ hvr]
    exact .refl _

/-- `WFF.viewReadTm_eta` at `x`'s content (`VarSymb.content`, the subject of `WFF.hereAt`'s
    η-term), which is `x.dia` when T and 4 with `Opt` are not both on. -/
theorem WFF.viewReadTm_eta_content {Γ : Ctx} [Γ.NoSlots] {x : VarSymb} {A : VarType}
    (hx : Γ.ref x = some (.VTypeDia A)) (ψ : WFF σ (Γ.boxIn.insert (.bnd 0) A) 1)
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    WFF.viewReadTm (Term.eta x.content A (Ctx.ref_diaIn_content hx)) ψ =
      WFF.renameRoot (.bnd 0) ((Ctx.NoSlots.slots (Γ := Γ.boxIn)).rootFresh (le_refl 0))
        (Ctx.le_boxIn_diaIn Γ x) (.step x .dia) (Ctx.ref_diaIn_of hx hk)
        ((Ctx.NoSlots.slots (Γ := Γ.boxIn)).insert A) (Ctx.NoSlots.slots (Γ := Γ.diaIn x)) ψ := by
  have key : ∀ (c : VarSymb) (_ : c = .step x .dia) (h : (Γ.diaIn x).ref c = some A),
      WFF.viewReadTm (Term.eta c A h) ψ =
        WFF.renameRoot (.bnd 0) ((Ctx.NoSlots.slots (Γ := Γ.boxIn)).rootFresh (le_refl 0))
          (Ctx.le_boxIn_diaIn Γ x) (.step x .dia) (Ctx.ref_diaIn_of hx hk)
          ((Ctx.NoSlots.slots (Γ := Γ.boxIn)).insert A) (Ctx.NoSlots.slots (Γ := Γ.diaIn x))
          ψ := by
    intro c hc _
    subst hc
    exact WFF.viewReadTm_eta hx ψ hk
  exact key _ (VarSymb.content_dia hk) _

/-- ⭐**Elimination, pinned at an address**: `Here x t, □_x χ ⊢ χ(t)`, the rule strong T's canonical
    model states as `RealDatum.spec`.  Every view formula is its abstraction read back
    (`WFF.viewReadAt_diaAbs`), so the hole formula is `WFF.diaAbs`. -/
def Proof.here_elimAt {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} [ModalSys.NoOpt] (hT :
    ModalSys.T = true)
    (c : ℕ) {A : VarType}
    (hcA : Γ.ref (.root (.free c)) = some (.VTypeDia A))
    (hfr : ∀ v : VarSymb, v.rt = .free c → v ≠ .root (.free c) → Γ v = none)
    {a : Ann A} (t : Term σ Γ A a) (χ : WFF σ (Γ.diaIn (.root (.free c))) 0)
    (ph : Proof σ Γ Δ (WFF.hereAt hT (.root (.free c)) hcA t))
    (pb : Proof σ Γ Δ (WFF.boxx (.root (.free c)) ⟨A, hcA⟩ χ)) :
    Proof σ Γ Δ (WFF.realiseAt hT c hcA hfr t χ) :=
  Proof.here_elim hT (.root (.free c)) ⟨A, hcA⟩ t
    (Term.eta (VarSymb.root (.free c)).content A (Ctx.ref_diaIn_content hcA))
    (WFF.diaAbs c hcA hfr χ) ph
    (Proof.conv (congrArg (WFF.boxx (.root (.free c)) ⟨A, hcA⟩)
      (((WFF.viewReadAt_diaAbs c hcA hfr χ).symm.trans
        (WFF.viewReadTm_eta_content hcA (WFF.diaAbs c hcA hfr χ)).symm))) pb)

/-- ⭐**Introduction, pinned at an address**: `Here x t, χ(t) ⊢ ◇_x χ`. -/
def Proof.here_introAt {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} [ModalSys.NoOpt] (hT :
    ModalSys.T = true)
    (c : ℕ) {A : VarType}
    (hcA : Γ.ref (.root (.free c)) = some (.VTypeDia A))
    (hfr : ∀ v : VarSymb, v.rt = .free c → v ≠ .root (.free c) → Γ v = none)
    {a : Ann A} (t : Term σ Γ A a) (χ : WFF σ (Γ.diaIn (.root (.free c))) 0)
    (ph : Proof σ Γ Δ (WFF.hereAt hT (.root (.free c)) hcA t))
    (pr : Proof σ Γ Δ (WFF.realiseAt hT c hcA hfr t χ)) :
    Proof σ Γ Δ (WFF.dia (.root (.free c)) ⟨A, hcA⟩ χ) :=
  Proof.conv (congrArg (WFF.dia (.root (.free c)) ⟨A, hcA⟩)
      ((WFF.viewReadTm_eta_content hcA (WFF.diaAbs c hcA hfr χ)).trans
        (WFF.viewReadAt_diaAbs c hcA hfr χ)))
    (Proof.here_intro hT (.root (.free c)) ⟨A, hcA⟩ t
      (Term.eta (VarSymb.root (.free c)).content A (Ctx.ref_diaIn_content hcA))
      (WFF.diaAbs c hcA hfr χ) ph pr)

/-! ## `Here` at a pair content, componentwise -/

/-- ⭐**The `×` clause of compound `Here`, forwards**: if a pair content is realised here by a pair,
    each component is realised here by its component.  An instance of `here_beta` at the hole term
    built from the **slot's own `.fst` address** — a hole term of *compound* value type, and so the
    reason `here_beta` had to be general there (§2d).  The substitution machinery does the work: the
    entry is a term, and `SubE.proj` takes the pair apart
    (`Subst.at_single_fst`, `Term.viewReadTm_eta_fst`, `Term.hereRead_eta_fst`).

    There is no converse.  Nothing introduces a `Here` except the outward rule `T_dia`, so two
    component facts cannot be assembled into one about the pair — and nothing needs them to be: the
    chain hands over a compound `Here` directly at the witness's full content type. -/
def Proof.here_fst {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hT : ModalSys.T = true)
    {hO : ModalSys.Opt = false}
    (x : VarSymb)
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) {A B : VarType} {a : Ann A} {b : Ann B}
    (t₁ : Term σ Γ A a) (t₂ : Term σ Γ B b) {a' : Ann A} {b' : Ann B}
    (bd₁ : Term σ (Γ.diaIn x) A a') (bd₂ : Term σ (Γ.diaIn x) B b')
    (p : Proof σ Γ Δ (WFF.here hT
      (Term.diatm x hx (Term.pair bd₁ bd₂)) (Term.pair t₁ t₂))) :
    Proof σ Γ Δ (WFF.here hT (Term.diatm x hx bd₁) t₁) :=
  Proof.conv
    (WFF.here_congr hT (sig_diatm (Term.viewReadTm_eta_fst bd₁ bd₂))
      (Term.hereRead_eta_fst hT t₁ t₂))
    (Proof.here_beta hT x hx (Term.pair t₁ t₂) (Term.pair bd₁ bd₂)
      (Term.eta (.step (.root (.bnd 0)) .fst) A (Ctx.ref_insert_fst Γ.boxIn (.bnd 0) A B)) p)

/-- The second component, by the slot's `.snd` address. -/
def Proof.here_snd {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hT : ModalSys.T = true)
    {hO : ModalSys.Opt = false}
    (x : VarSymb)
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) {A B : VarType} {a : Ann A} {b : Ann B}
    (t₁ : Term σ Γ A a) (t₂ : Term σ Γ B b) {a' : Ann A} {b' : Ann B}
    (bd₁ : Term σ (Γ.diaIn x) A a') (bd₂ : Term σ (Γ.diaIn x) B b')
    (p : Proof σ Γ Δ (WFF.here hT
      (Term.diatm x hx (Term.pair bd₁ bd₂)) (Term.pair t₁ t₂))) :
    Proof σ Γ Δ (WFF.here hT (Term.diatm x hx bd₂) t₂) :=
  Proof.conv
    (WFF.here_congr hT (sig_diatm (Term.viewReadTm_eta_snd bd₁ bd₂))
      (Term.hereRead_eta_snd hT t₁ t₂))
    (Proof.here_beta hT x hx (Term.pair t₁ t₂) (Term.pair bd₁ bd₂)
      (Term.eta (.step (.root (.bnd 0)) .snd) B (Ctx.ref_insert_snd Γ.boxIn (.bnd 0) A B)) p)

/-- Substituting into a term weakened past a renamed eigenvariable is weakening the substituted
    term.  Stated for dependent pairs: the annotations are built from `renameIdx ι u u'` and `ι`,
    which agree on the term's indices only propositionally. -/
theorem Term.subst_mono_rename_sigma {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {u u' : ℕ} (hu : Γ.RootFresh (.free u))
    (hu' : Δ.RootFresh (.free u')) (T : VarType) {A : VarType} {a : Ann A} (t : Term σ Γ A a) :
    (⟨_, Term.subst (VarSymb.renameIdx ι u u') (θ.rename u u' T hu'.rf)
        (Subst.ok_rename hθ T hu'.rf) (Subst.coh_rename hθ hc hu T hu'.rf)
        (Term.mono (Ctx.le_insert hu.rf T) t)⟩ : Σ b, Term σ (Δ.insert (.free u') T) A b) =
      ⟨_, Term.mono (Ctx.le_insert hu'.rf T) (Term.subst ι θ hθ hc t)⟩ := by
  rw [Term.subst_mono, Term.mono_subst]
  exact Term.subst_congr _ _ _ _ _ _ (Subst.sim_rename_mono hu T hu'.rf).ty t

/-- The same for `Subst.renameTm`. -/
theorem Term.subst_mono_renameTm_sigma {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {u u' : ℕ} (hu : Γ.RootFresh (.free u))
    (hu' : Δ.RootFresh (.free u')) (T : VarType) {A : VarType} {a : Ann A} (t : Term σ Γ A a) :
    (⟨_, Term.subst (Subst.renameTmIdx σ ι u u' T hu'.rf) (θ.renameTm u u' T hu'.rf)
        (Subst.ok_renameTm hθ T hu'.rf) (Subst.coh_renameTm hθ hc hu T hu'.rf)
        (Term.mono (Ctx.le_insert hu.rf T) t)⟩ : Σ b, Term σ (Δ.insert (.free u') T) A b) =
      ⟨_, Term.mono (Ctx.le_insert hu'.rf T) (Term.subst ι θ hθ hc t)⟩ := by
  rw [Term.subst_mono, Term.mono_subst]
  exact Term.subst_congr _ _ _ _ _ _ (Subst.sim_renameTm_mono hu T hu'.rf).ty t

/-- ⭐**Substituting the `Here` atom of `Proof.T_dia`.**  The eigenvariable occurs as a *term*, its
    η-expansion, and `Subst.renameTm` sends it to the new eigenvariable's η-expansion — read off
    pointwise by `Term.subst_eta_tm`, which is why the entry is a term and not a renaming.  The
    value travels by `Term.subst_mono_renameTm_sigma`, and `WFF.here_congr` takes both sides as
    `Sigma`s because substitution moves the annotations. -/
theorem WFF.subst_hereAt_renameTm {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (hT : ModalSys.T = true)
    {hO : ModalSys.Opt = false}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u'))
    {A : VarType} {a : Ann A} (t : Term σ Γ A a) :
    WFF.subst (Subst.renameTmIdx σ ι u u' (.VTypeDia A) hu'.rf)
        (θ.renameTm u u' (.VTypeDia A) hu'.rf)
        (Subst.ok_renameTm hθ (.VTypeDia A) hu'.rf)
        (Subst.coh_renameTm hθ hc hu (.VTypeDia A) hu'.rf)
        (hΓ.insertFree u (.VTypeDia A)) (hΔ.insertFree u' (.VTypeDia A))
        (WFF.hereAt hT (.root (.free u)) (Ctx.ref_insert_root Γ (.free u) (.VTypeDia A))
          (Term.weaken hu.rf (.VTypeDia A) t) : WFF σ (Γ.insert (.free u) (.VTypeDia A)) 0) =
      WFF.hereAt hT (.root (.free u')) (Ctx.ref_insert_root Δ (.free u') (.VTypeDia A))
        (Term.weaken hu'.rf (.VTypeDia A) (Term.subst ι θ hθ hc t)) :=
  WFF.here_congr hT
    (Term.subst_eta_tm _ _ _ (.VTypeDia A) (.root (.free u))
      (Ctx.ref_insert_root Γ (.free u) (.VTypeDia A)) _
      (Subst.at_renameTm_root θ u u' (.VTypeDia A) hu'.rf))
    (Term.subst_mono_renameTm_sigma θ hθ hc hu hu' (.VTypeDia A) t)

/-- The `here` reading depends on its term only as a dependent pair. -/
theorem WFF.hereRead_congr {Γ : Ctx} [Γ.NoSlots] (hT : ModalSys.T = true) {A : VarType}
    {a₁ a₂ : Ann A} {t₁ : Term σ Γ A a₁} {t₂ : Term σ Γ A a₂}
    (h : (⟨a₁, t₁⟩ : Σ b, Term σ Γ A b) = ⟨a₂, t₂⟩) (ψ : WFF σ (Γ.boxIn.insert (.bnd 0) A) 1) :
    WFF.hereRead hT t₁ ψ = WFF.hereRead hT t₂ ψ := by
  cases h
  rfl

/-- ⭐Substituting the naming existential: the subject travels and the slot stays.  Both halves are
    known — the subject is weakened past the slot (`Term.subst_under_mono`), and the content is the
    slot's η-expansion, whose entry under `Subst.under` is a renaming (`Term.subst_eta_renAt`).
    This is what makes `Proof.here_name`'s conclusion survive substitution, and so why the rule is
    stated at an arbitrary body (§10.11). -/
theorem WFF.subst_hereEx {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (hT : ModalSys.T = true) {hO : ModalSys.Opt = false} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ)
    (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0) {B : VarType} {b : Ann (.VTypeDia B)}
    (s : Term σ Γ (.VTypeDia B) b) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.hereEx hT s) = WFF.hereEx hT (Term.subst ι θ hθ hc s) := by
  refine congrArg (WFF.ex B) (WFF.here_congr hT (Term.subst_under_mono θ hθ hc hΓ hΔ B s) ?_)
  exact Term.subst_eta_renAt (θ.under 0 0 B hΔ.rf) (Subst.ok_under hθ B hΔ.rf)
    (Subst.coh_under hθ hc hΓ B hΔ.rf) B (.root (.bnd 0)) (.root (.bnd 0))
    (Ctx.ref_insert_root Γ (.bnd 0) B) (Ctx.ref_insert_root Δ (.bnd 0) B)
    (by
      have hslot : (θ.under 0 0 B hΔ.rf) (.root (.bnd 0)) = .ren (.root (.bnd 0)) :=
        Subst.under_slot _ _ _ _ _
      exact hslot)

/-! ### Strong B: substituting what the `Back` rules read -/

/-- On the hole's context `Subst.under` renames every address to itself: the slot is all there
    is. -/
theorem Subst.under_hole_ren {Δ : Ctx} (θ : Subst σ Δ) {A : VarType}
    (h : Δ.RootFresh (.bnd 0)) :
    ∀ v T, (Ctx.empty.insert (.bnd 0) A).ref v = some T → (θ.under 0 0 A h).at v = .ren v :=
  Subst.at_ren_of fun v U _ hv => by
    by_cases hvr : v = .root (.bnd 0)
    · subst hvr
      exact Subst.under_slot _ _ _ _ _
    · simp [Ctx.insert, hvr, Ctx.empty] at hv

/-- ⭐Substituting into a hole formula's reading substitutes into the term in its hole: the
    formula itself is closed apart from the hole, which `Subst.under` keeps. -/
theorem WFF.subst_holeRead {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {A : VarType} {a : Ann A} (t : Term σ Γ A a)
    (ψ : WFF σ (Ctx.empty.insert (.bnd 0) A) 1) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.holeRead t ψ) = WFF.holeRead (Term.subst ι θ hθ hc t) ψ := by
  unfold WFF.holeRead
  rw [WFF.subst_instantiate θ hθ hc hΓ hΔ t,
    WFF.subst_mono (hΓ := Ctx.slotsFrom_empty.insert A),
    WFF.subst_ren ((Ctx.empty_le Δ).insert (.bnd 0) A) _ _ _ _ _
      (Subst.under_hole_ren θ hΔ.rf) ψ]

/-- ⭐The same for a hole term, as dependent pairs. -/
theorem Term.subst_holeRead_sig {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {A : VarType} {a : Ann A}
    (t : Term σ Γ A a) {B : VarType} {b : Ann B} (s : Term σ (Ctx.empty.insert (.bnd 0) A) B b) :
    (⟨_, Term.subst ι θ hθ hc (Term.holeRead t s)⟩ : Σ c, Term σ Δ B c) =
      ⟨_, Term.holeRead (Term.subst ι θ hθ hc t) s⟩ := by
  refine (Term.subst_single_tm_sig θ hθ hc Ctx.NoSlots.slots Ctx.NoSlots.slots t _).trans ?_
  refine sig_subst _ _ _ ?_
  rw [Term.subst_mono]
  exact Term.subst_ren ((Ctx.empty_le Δ).insert (.bnd 0) A) _ _ _
    (Subst.under_hole_ren θ (Ctx.NoSlots.slots (Γ := Δ)).rf) s

theorem WFF.instantiate_congr_sig {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) {T : VarType}
    {a a' : Ann T} {t : Term σ Γ T a} {t' : Term σ Γ T a'}
    (h : (⟨a, t⟩ : Σ b, Term σ Γ T b) = ⟨a', t'⟩) (φ : WFF σ (Γ.insert (.bnd d) T) (d + 1)) :
    WFF.instantiate hs t φ = WFF.instantiate hs t' φ := by
  cases h
  rfl

/-- A term of the doubled `□` view, read in a leg's `□` view, substitutes as itself. -/
theorem OutLeg.subst_mono_view {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) :
    (O : OutLeg Γ) → {A : VarType} → {a : Ann A} → (s : Term σ Γ.boxIn.boxIn A a) →
    (⟨_, Term.subst ι (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
        (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) (Term.mono O.le_view.boxIn s)⟩ :
        Σ c, Term σ (O.subst θ hθ hc).view.boxIn A c) =
      ⟨_, Term.mono (O.subst θ hθ hc).le_view.boxIn
        (Term.subst ι θ.box.box (Subst.ok_box (Subst.ok_box hθ))
          (Subst.coh_box (Subst.ok_box hθ) (Subst.coh_box hθ hc)) s)⟩
  | .nec, _, _, s => by
      change (⟨_, Term.subst ι θ.box.box _ _ (Term.mono (Ctx.Le.refl _).boxIn s)⟩ :
        Σ c, Term σ Δ.boxIn.boxIn _ c) = ⟨_, Term.mono (Ctx.Le.refl _).boxIn _⟩
      rw [Term.mono_refl, Term.mono_refl]
  | .pos y hy, _, _, s => by
      have hle := Ctx.le_boxIn_diaIn Δ (ι y)
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have hs₁ : Subst.SimT Γ.boxIn (θ.dia y (ι y)) (θ.box.mono hle) := fun v T hv => by
        rw [Subst.dia_eq_box_mono θ y (ι y) v T hv, ← Subst.at_mono]
        exact .refl _
      refine (congrArg (Sigma.mk _) (Term.subst_mono _ _ _ _ s)).trans ?_
      refine Eq.trans ?_ (congrArg (Sigma.mk _) (Term.mono_subst _ _ _ _ _)).symm
      refine (Term.subst_congr _ _ _ (Subst.ok_box (Subst.ok_mono (Subst.ok_box hθ) hle)) _
        (Subst.coh_box (Subst.ok_mono (Subst.ok_box hθ) hle)
          (Subst.coh_mono (Subst.coh_box hθ hc) hle)) (Subst.simT_box hs₁) s).trans ?_
      exact (Term.subst_congr _ _ _ _ _ _ (Subst.sim_box_mono θ.box hle).ty s).symm

/-- Substituting `back_here`'s conclusion: instantiation commutes with substitution, and so do the
    two collapses (`Term.collapse_subst`, twice). -/
theorem WFF.subst_backHere {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (hT : ModalSys.T = true) (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0) {A : VarType} {a₀ : Ann A}
    (bd : Term σ Γ.boxIn.boxIn A a₀) (φ : WFF σ (Γ.insert (.bnd 0) A) 1) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.instantiate Ctx.NoSlots.slots (Term.collapse
        (Ctx.collapses_boxIn_self hT Γ) (Term.collapse (Ctx.collapses_boxIn_self hT Γ.boxIn) bd))
        φ) =
      WFF.instantiate Ctx.NoSlots.slots (Term.collapse (Ctx.collapses_boxIn_self hT Δ)
        (Term.collapse (Ctx.collapses_boxIn_self hT Δ.boxIn)
          (Term.subst ι θ.box.box (Subst.ok_box (Subst.ok_box hθ))
            (Subst.coh_box (Subst.ok_box hθ) (Subst.coh_box hθ hc)) bd)))
        (WFF.subst (VarSymb.shiftSlot ι 0 0) (θ.under 0 0 A hΔ.rf) (Subst.ok_under hθ A hΔ.rf)
          (Subst.coh_under hθ hc hΓ A hΔ.rf) (hΓ.insert A) (hΔ.insert A) φ) := by
  rw [WFF.subst_instantiate θ hθ hc hΓ hΔ]
  refine WFF.instantiate_congr_sig _ ?_ _
  have hcol : ∀ {k : ℕ} {Δ₁ Δ₂ : Ctx} (D : Ctx.Collapses k Δ₁ Δ₂) {B : VarType} {b b' : Ann B}
      {u : Term σ Δ₁ B b} {u' : Term σ Δ₁ B b'},
      (⟨b, u⟩ : Σ c, Term σ Δ₁ B c) = ⟨b', u'⟩ →
        (⟨_, Term.collapse D u⟩ : Σ c, Term σ Δ₂ B c) = ⟨_, Term.collapse D u'⟩ := by
    intro k Δ₁ Δ₂ D B b b' u u' h
    cases h
    rfl
  refine (Term.collapse_subst (Ctx.collapses_boxIn_self hT Γ) (Ctx.collapses_boxIn_self hT Δ)
    θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) θ hθ hc (Subst.corr_box_self hT hθ) _).symm.trans
    ?_
  exact hcol _ (Term.collapse_subst (Ctx.collapses_boxIn_self hT Γ.boxIn)
    (Ctx.collapses_boxIn_self hT Δ.boxIn) θ.box.box (Subst.ok_box (Subst.ok_box hθ))
    (Subst.coh_box (Subst.ok_box hθ) (Subst.coh_box hθ hc)) θ.box (Subst.ok_box hθ)
    (Subst.coh_box hθ hc) (Subst.corr_box_self hT (Subst.ok_box hθ)) bd).symm

/-- A term of the `□` view's `□` view, weakened past the slot, substituted through `under` and
    `box`: the weakening of the term substituted through `box`.  Both sides are compared with
    `θ.mono`'s box, `Subst.Sim` not being transitive. -/
theorem Term.subst_box_under_mono {ι : VarSymb → VarSymb} {V W : Ctx} (θ : Subst σ W)
    (hθ : Subst.Ok V θ) (hc : Subst.Coh ι V θ) (hV : V.SlotsFrom 0) (hW : W.SlotsFrom 0)
    (T : VarType) {C : VarType} {c : Ann C} (bd : Term σ V.boxIn C c) :
    (⟨_, Term.subst (VarSymb.shiftSlot ι 0 0) (θ.under 0 0 T hW.rf).box
        (Subst.ok_box (Subst.ok_under hθ T hW.rf))
        (Subst.coh_box (Subst.ok_under hθ T hW.rf) (Subst.coh_under hθ hc hV T hW.rf))
        (Term.mono (Ctx.le_insert hV.rf T).boxIn bd)⟩ :
        Σ b, Term σ (W.insert (.bnd 0) T).boxIn C b) =
      ⟨_, Term.mono (Ctx.le_insert hW.rf T).boxIn
        (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) bd)⟩ := by
  have hsim : Subst.SimT V (θ.under 0 0 T hW.rf) (θ.mono (Ctx.le_insert hW.rf T)) := by
    refine Subst.simT_of fun v U _ hv => ?_
    have hne : v ≠ .root (.bnd 0) := fun hvr => by rw [hvr, hV.root] at hv; cases hv
    rw [show θ.under 0 0 T hW.rf v = (θ v).mono (Ctx.le_insert hW.rf T) from if_neg hne]
    exact .refl _
  rw [Term.subst_mono, Term.mono_subst]
  refine (Term.subst_congr _ ((θ.mono (Ctx.le_insert hW.rf T)).box) _
    (Subst.ok_box (Subst.ok_mono hθ (Ctx.le_insert hW.rf T))) _
    (Subst.coh_box (Subst.ok_mono hθ (Ctx.le_insert hW.rf T))
      (Subst.coh_mono hc (Ctx.le_insert hW.rf T))) (Subst.simT_box hsim) bd).trans ?_
  exact (Term.subst_congr _ _ _ _ _ _ (Subst.sim_box_mono θ (Ctx.le_insert hW.rf T)).ty bd).symm

/-- Substituting the `Back` atom of `Proof.B_strong`: the eigenvariable's η-expansion goes to the
    new eigenvariable's, as in `WFF.subst_hereAt_renameTm`. -/
theorem WFF.subst_backEta_renameTm {ι : VarSymb → VarSymb} {Γ Δ : Ctx}
    (hS : ModalSys.BStrong = true) (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0) {u u' : ℕ} (hu : Γ.RootFresh (.free u))
    (hu' : Δ.RootFresh (.free u')) {A : VarType} {a : Ann A}
    (t : Term σ Γ A a) :
    WFF.subst (Subst.renameTmIdx σ ι u u' (.VTypeBox (.VTypeBox A)) hu'.rf)
        (θ.renameTm u u' (.VTypeBox (.VTypeBox A)) hu'.rf)
        (Subst.ok_renameTm hθ (.VTypeBox (.VTypeBox A)) hu'.rf)
        (Subst.coh_renameTm hθ hc hu (.VTypeBox (.VTypeBox A)) hu'.rf)
        (hΓ.insertFree u (.VTypeBox (.VTypeBox A))) (hΔ.insertFree u' (.VTypeBox (.VTypeBox A)))
        (WFF.back hS .nec (Term.eta (.root (.free u)) _
            (Ctx.ref_insert_root Γ (.free u) (.VTypeBox (.VTypeBox A))))
          (Term.weaken hu.rf _ t) : WFF σ (Γ.insert (.free u) (.VTypeBox (.VTypeBox A))) 0) =
      WFF.back hS .nec (Term.eta (.root (.free u')) _
          (Ctx.ref_insert_root Δ (.free u') (.VTypeBox (.VTypeBox A))))
        (Term.weaken hu'.rf _ (Term.subst ι θ hθ hc t)) :=
  WFF.back_congr hS .nec
    (Term.subst_eta_tm _ _ _ (.VTypeBox (.VTypeBox A)) (.root (.free u))
      (Ctx.ref_insert_root Γ (.free u) (.VTypeBox (.VTypeBox A))) _
      (Subst.at_renameTm_root θ u u' (.VTypeBox (.VTypeBox A)) hu'.rf))
    (Term.subst_mono_renameTm_sigma θ hθ hc hu hu' (.VTypeBox (.VTypeBox A)) t)

/-! ### Strong B: substituting what the returning possibility's rules read -/

/-- A renamed address's contents are renamed with it. -/
theorem Subst.box_at_inner_ren {Δ : Ctx} (θ : Subst σ Δ) {v w : VarSymb}
    (hs : θ.at v = .ren w) : θ.box.at v.inner = .ren w.inner := by
  by_cases hk : ModalSys.keepOnly = true
  · rw [VarSymb.inner_keepOnly hk, VarSymb.inner_keepOnly hk]
    change ((θ.at v).keepE).proj .here = _
    rw [hs]
    rfl
  · rw [VarSymb.inner_box (Bool.eq_false_iff.mpr hk)]
    change (θ.at v).unbox = _
    rw [hs]
    rfl

/-- The box components of a renamed necessary pair are renamed with it. -/
theorem Term.subst_boxFst {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {v w : VarSymb} {A B : VarType}
    (hv : Γ.ref v = some (.VTypeBox (.VTypeProd A B)))
    (hw : Δ.ref w = some (.VTypeBox (.VTypeProd A B))) (hs : θ.at v = .ren w) :
    (⟨_, Term.subst ι θ hθ hc (Term.boxFst hv)⟩ : Σ b, Term σ Δ (.VTypeBox A) b) =
      ⟨_, Term.boxFst hw⟩ :=
  sig_boxtm (Term.subst_eta_renAt θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) A
    (.step v.inner .fst) (.step w.inner .fst) _ _ (by
      change (θ.box.at v.inner).proj .fst = _
      rw [Subst.box_at_inner_ren θ hs]
      rfl))

theorem Term.subst_boxSnd {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {v w : VarSymb} {A B : VarType}
    (hv : Γ.ref v = some (.VTypeBox (.VTypeProd A B)))
    (hw : Δ.ref w = some (.VTypeBox (.VTypeProd A B))) (hs : θ.at v = .ren w) :
    (⟨_, Term.subst ι θ hθ hc (Term.boxSnd hv)⟩ : Σ b, Term σ Δ (.VTypeBox B) b) =
      ⟨_, Term.boxSnd hw⟩ :=
  sig_boxtm (Term.subst_eta_renAt θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) B
    (.step v.inner .snd) (.step w.inner .snd) _ _ (by
      change (θ.box.at v.inner).proj .snd = _
      rw [Subst.box_at_inner_ren θ hs]
      rfl))

/-- A substitution read at a projection is its entry projected. -/
theorem Subst.at_proj {Δ : Ctx} (θ : Subst σ Δ) (v : VarSymb) {s : Step}
    (hs : s.isStruct = true) : θ.at (.step v s) = (θ.at v).proj s := by
  change (if s.isStruct then (θ.at v).proj s else θ (.step v s)) = _
  rw [if_pos hs]

/-- Weakening a hole term's reading is reading the weakened term. -/
theorem Term.mono_holeAt_sig {Γ Γ' : Ctx} (h : Γ.Le Γ') {A : VarType}
    {a : Ann A} (t : Term σ Γ A a) {B : VarType} {b : Ann B}
    (s : Term σ (Ctx.empty.insert (.bnd 0) A) B b) :
    (⟨_, Term.mono h (Term.holeAt t s)⟩ : Σ c, Term σ Γ' B c) =
      ⟨_, Term.holeAt (Term.mono h t) s⟩ := by
  unfold Term.holeAt
  rw [Term.mono_subst]
  refine Term.subst_congr _ _ _ _ _ _ (Subst.simT_of fun v U _ hv => ?_) s
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    change SubE.Sim U (SubE.mono h (Subst.single (.bnd 0) (.tm t) (.root (.bnd 0))))
      (Subst.single (.bnd 0) (.tm (Term.mono h t)) (.root (.bnd 0)))
    rw [Subst.single_self, Subst.single_self]
    exact .refl _
  · simp [Ctx.insert, hvr, Ctx.empty] at hv

/-- Substituting under the slot leaves a closed hole term alone. -/
theorem Term.subst_under_closed {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    {B T : VarType} {a : Ann T} (s : Term σ (Ctx.empty.insert (.bnd 0) B) T a) :
    (⟨_, Term.subst (VarSymb.shiftSlot ι 0 0) (θ.under 0 0 B hΔ.rf)
        (Subst.ok_under hθ B hΔ.rf) (Subst.coh_under hθ hc hΓ B hΔ.rf)
        (Term.mono ((Ctx.empty_le Γ).insert (.bnd 0) B) s)⟩ :
      Σ b, Term σ (Δ.insert (.bnd 0) B) T b) =
      ⟨_, Term.mono ((Ctx.empty_le Δ).insert (.bnd 0) B) s⟩ := by
  rw [Term.subst_mono]
  refine Term.subst_ren _ _ _ _ (Subst.at_ren_of fun v U _ hv => ?_) s
  have hvr : v = .root (.bnd 0) := by
    by_contra hne
    simp [Ctx.insert, hne, Ctx.empty] at hv
  subst hvr
  exact Subst.under_slot _ _ _ _ _

theorem Subst.under_at_root {Δ : Ctx} (θ : Subst σ Δ) (T : VarType)
    (h : Δ.RootFresh (.bnd 0)) :
    (θ.under 0 0 T h).at (.root (.bnd 0)) = .ren (.root (.bnd 0)) := by
  change (θ.under 0 0 T h) (.root (.bnd 0)) = _
  exact Subst.under_slot _ _ _ _ _

/-- ⭐A hole formula read at any depth: substituting into the reading substitutes into the term in
    its hole.  One composition of substitutions. -/
theorem WFF.subst_holeAt {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d')
    {A : VarType} {a : Ann A} (t : Term σ Γ A a) (ψ : WFF σ (Ctx.empty.insert (.bnd 0) A) 1) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.holeAt hΓ t ψ) = WFF.holeAt hΔ (Term.subst ι θ hθ hc t) ψ :=
  WFF.subst_comp (Subst.single (.bnd 0) (.tm t)) θ
    (Subst.single (.bnd 0) (.tm (Term.subst ι θ hθ hc t)))
    (Subst.ok_single (Ctx.empty_le Γ) rfl)
    (Subst.coh_single (Ctx.RootFresh.empty _) (Ctx.empty_le Γ) rfl) hθ hc
    (Subst.ok_single (Ctx.empty_le Δ) rfl)
    (Subst.coh_single (Ctx.RootFresh.empty _) (Ctx.empty_le Δ) rfl)
    (Ctx.slotsFrom_empty.insert A) hΓ hΔ
    (Subst.sim_of (hwit := fun _ _ _ h => by cases Ctx.insert_wit_some h) fun v U _ hv => by
      by_cases hvr : v = .root (.bnd 0)
      · subst hvr
        rw [Subst.comp_apply, Subst.single_root, Subst.single_root]
        exact .refl _
      · simp [Ctx.insert, hvr, Ctx.empty] at hv) ψ

/-- The same for a hole term, as dependent pairs. -/
theorem Term.subst_holeAt_sig {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {A : VarType} {a : Ann A} (t : Term σ Γ A a)
    {B : VarType} {b : Ann B} (s : Term σ (Ctx.empty.insert (.bnd 0) A) B b) :
    (⟨_, Term.subst ι θ hθ hc (Term.holeAt t s)⟩ : Σ c, Term σ Δ B c) =
      ⟨_, Term.holeAt (Term.subst ι θ hθ hc t) s⟩ :=
  Term.subst_comp_sig (Subst.single (.bnd 0) (.tm t)) θ
    (Subst.single (.bnd 0) (.tm (Term.subst ι θ hθ hc t)))
    (Subst.ok_single (Ctx.empty_le Γ) rfl)
    (Subst.coh_single (Ctx.RootFresh.empty _) (Ctx.empty_le Γ) rfl) hθ hc
    (Subst.ok_single (Ctx.empty_le Δ) rfl)
    (Subst.coh_single (Ctx.RootFresh.empty _) (Ctx.empty_le Δ) rfl)
    (Subst.simT_of fun v U _ hv => by
      by_cases hvr : v = .root (.bnd 0)
      · subst hvr
        rw [Subst.comp_apply, Subst.single_root, Subst.single_root]
        exact .refl _
      · simp [Ctx.insert, hvr, Ctx.empty] at hv) s

theorem WFF.holeAt_congr {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) {A : VarType} {a₁ a₂ : Ann A}
    {t₁ : Term σ Γ A a₁} {t₂ : Term σ Γ A a₂} (h : (⟨a₁, t₁⟩ : Σ b, Term σ Γ A b) = ⟨a₂, t₂⟩)
    (ψ : WFF σ (Ctx.empty.insert (.bnd 0) A) 1) : WFF.holeAt hs t₁ ψ = WFF.holeAt hs t₂ ψ := by
  cases h
  rfl

/-! ### Links under substitution (5 without 4) -/

omit [ModalSys] in
theorem VarSymb.shiftSlot_root (ι : VarSymb → VarSymb) (d d' : ℕ) :
    VarSymb.shiftSlot ι d d' (.root (.bnd d)) = .root (.bnd d') := by
  simp [VarSymb.shiftSlot, VarSymb.rt, VarSymb.reroot]

theorem WFF.linkHole_congr (hV : ModalSys.Five = true) (hN : ModalSys.Four = false) {Γ : Ctx}
    {d : ℕ} (hs : Γ.SlotsFrom d) {D : DShape} {a a' : Ann D.ty}
    {t : Term σ Γ D.ty a} {t' : Term σ Γ D.ty a'}
    (h : (⟨a, t⟩ : Σ a, Term σ Γ D.ty a) = ⟨a', t'⟩)
    (χ : WFF σ (Ctx.empty.insert (.bnd 0) D.ty) 1) :
    WFF.linkHole hV hN hs t χ = WFF.linkHole hV hN hs t' χ := by
  cases h
  rfl

/-- ⭐**A link with a hole is fixed by substitution, but for its term.** -/
theorem WFF.subst_linkHole (hV : ModalSys.Five = true) (hN : ModalSys.Four = false)
    {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d')
    {D : DShape} {a : Ann D.ty} (t : Term σ Γ D.ty a)
    (χ : WFF σ (Ctx.empty.insert (.bnd 0) D.ty) 1) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.linkHole hV hN hΓ t χ) =
      WFF.linkHole hV hN hΔ (Term.subst ι θ hθ hc t) χ := by
  unfold WFF.linkHole
  refine WFF.link_congr' hV hN rfl ?_
  refine (WFF.subst_holeAt _ _ _ _ _ _ χ).trans (WFF.holeAt_congr _ ?_ χ)
  exact Term.subst_eta_renAt _ _ _ D.ty _ _ _ _ (Subst.under_at_slot _ _ _ _ _)

/-- ⭐**`◇_d χ(d.dia)` is fixed by substitution**: the slot `d` goes to the slot. -/
theorem WFF.subst_sideDia {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d')
    {A : VarType} (χ : WFF σ (Ctx.empty.insert (.bnd 0) A) 1)
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    WFF.subst (VarSymb.shiftSlot ι d d') (θ.box.under d d' (.VTypeDia A) hΔ.boxIn.rf)
      (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.rf)
      (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.rf)
      (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) (WFF.sideDia hΓ χ hk) = WFF.sideDia hΔ χ hk := by
  have hι := VarSymb.shiftSlot_root ι d d'
  have hat := Subst.under_at_slot θ.box d d' (.VTypeDia A) hΔ.boxIn.rf
  -- the witness goes to the slot; the body is the hole filled with the slot's content
  have key : ∀ (z : VarSymb) (hz : VarSymb.shiftSlot ι d d' (.root (.bnd d)) = z)
      (P : ∃ X, (Δ.boxIn.insert (.bnd d') (.VTypeDia A)).ref z = some (.VTypeDia X))
      (hθz : Subst.Ok ((Γ.boxIn.insert (.bnd d) (.VTypeDia A)).diaIn (.root (.bnd d)))
        ((θ.box.under d d' (.VTypeDia A) hΔ.boxIn.rf).dia (.root (.bnd d)) z))
      (hcz : Subst.Coh (VarSymb.shiftSlot ι d d')
        ((Γ.boxIn.insert (.bnd d) (.VTypeDia A)).diaIn (.root (.bnd d)))
        ((θ.box.under d d' (.VTypeDia A) hΔ.boxIn.rf).dia (.root (.bnd d)) z))
      (hsz : ((Δ.boxIn.insert (.bnd d') (.VTypeDia A)).diaIn z).SlotsFrom (d' + 1)),
      WFF.subst (VarSymb.shiftSlot ι d d') (θ.box.under d d' (.VTypeDia A) hΔ.boxIn.rf)
        (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.rf)
        (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.rf)
        (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) (WFF.sideDia hΓ χ hk) =
      .dia z P (WFF.subst (VarSymb.shiftSlot ι d d')
        ((θ.box.under d d' (.VTypeDia A) hΔ.boxIn.rf).dia (.root (.bnd d)) z) hθz hcz
        ((hΓ.boxIn.insert _).diaIn _) hsz
        (WFF.holeAt ((hΓ.boxIn.insert _).diaIn _)
          (Term.eta (.step (.root (.bnd d)) .dia) A
            (Ctx.ref_diaIn_of (Ctx.ref_insert_root _ _ _) hk)) χ)) := by
    rintro z rfl P hθz hcz hsz
    rfl
  have hw : ((θ.box.under d d' (.VTypeDia A) hΔ.boxIn.rf).at (.root (.bnd d))).idxAlong [] =
      .root (.bnd d') := by rw [hat]; rfl
  have hθz := Subst.ok_dia (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.rf)
    ⟨A, Ctx.ref_insert_root _ _ _⟩ hw
  have hcz := hι ▸ Subst.coh_dia (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.rf)
    (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.rf)
    ⟨A, Ctx.ref_insert_root _ _ _⟩
  rw [key _ hι ⟨A, Ctx.ref_insert_root _ _ _⟩ hθz hcz ((hΔ.boxIn.insert _).diaIn _)]
  unfold WFF.sideDia
  refine congrArg _ ((WFF.subst_holeAt _ _ _ _ _ _ χ).trans (WFF.holeAt_congr _ ?_ χ))
  refine Term.subst_eta_renAt _ _ _ A _ _ _ _ ?_
  rw [Subst.at_nonproj _ rfl]
  change (if VarSymb.root (.bnd d) = VarSymb.root (.bnd d) then
    SubE.diaBody _ (Subst.at _ (.root (.bnd d))) else .hide) = _
  rw [if_pos rfl, hat]
  rfl

theorem WFF.linkHoleN_congr (hV : ModalSys.Five = true) (hN : ModalSys.Four = false)
    {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) {B : VarType} (n : VarSymb)
    (hn : Γ.ref n = some (.VTypeBox B)) {D : DShape} {a a' : Ann D.ty}
    {t : Term σ Γ D.ty a} {t' : Term σ Γ D.ty a'} (h : (⟨a, t⟩ : Σ a, Term σ Γ D.ty a) = ⟨a', t'⟩)
    (χ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd B D.ty)) 1) :
    WFF.linkHoleN hV hN hs n hn t χ = WFF.linkHoleN hV hN hs n hn t' χ := by
  cases h
  rfl

/-- ⭐**A link reading a necessary object is fixed by substitution, but for its term and the
    object's address**, when the substitution renames the object. -/
theorem WFF.subst_linkHoleN (hV : ModalSys.Five = true) (hN : ModalSys.Four = false)
    {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d') {B : VarType}
    (n n' : VarSymb) (hn : Γ.ref n = some (.VTypeBox B)) (hn' : Δ.ref n' = some (.VTypeBox B))
    (hnn : θ.at n = .ren n') {D : DShape} {a : Ann D.ty} (t : Term σ Γ D.ty a)
    (χ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd B D.ty)) 1) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.linkHoleN hV hN hΓ n hn t χ) =
      WFF.linkHoleN hV hN hΔ n' hn' (Term.subst ι θ hθ hc t) χ := by
  have hk : ModalSys.keepOnly = false := by
    cases h : ModalSys.keepOnly
    · rfl
    · exact absurd (ModalSys.keepOnly_flags h).2 (by rw [hN]; decide)
  unfold WFF.linkHoleN
  refine WFF.link_congr' hV hN rfl ?_
  refine (WFF.subst_holeAt _ _ _ _ _ _ χ).trans (WFF.holeAt_congr _ ?_ χ)
  refine sig_pair ?_ (Term.subst_eta_renAt _ _ _ D.ty _ _ _ _ (Subst.under_at_slot _ _ _ _ _))
  rw [Term.mono_eta, Term.mono_eta]
  refine Term.subst_eta_renAt _ _ _ B _ _ _ _ ?_
  rw [VarSymb.inner_box hk, VarSymb.inner_box hk, Subst.at_nonproj _ rfl]
  change (if VarSymb.step n .box = VarSymb.root (.bnd d) then SubE.ren (.root (.bnd d'))
    else (SubE.unbox (θ.at n)).mono _) = _
  rw [if_neg (fun h => VarSymb.noConfusion h), hnn]
  change SubE.mono _ (SubE.ren n'.inner) = _
  rw [VarSymb.inner_box hk]
  rfl

/-- A weakened η-term under a substitution renaming its address. -/
theorem Term.subst_mono_eta_ren {ι : VarSymb → VarSymb} {Γ Γ₁ Δ Δ₁ : Ctx} (hle : Γ.Le Γ₁)
    (hle' : Δ.Le Δ₁) (θ : Subst σ Δ₁) (hθ : Subst.Ok Γ₁ θ) (hc : Subst.Coh ι Γ₁ θ) (T : VarType)
    (v w : VarSymb) (hv : Γ.ref v = some T) (hw : Δ.ref w = some T) (hs : θ.at v = .ren w) :
    (⟨_, Term.subst ι θ hθ hc (Term.mono hle (Term.eta v T hv))⟩ : Σ b, Term σ Δ₁ T b) =
      ⟨_, Term.mono hle' (Term.eta w T hw)⟩ := by
  rw [Term.mono_eta, Term.mono_eta]
  exact Term.subst_eta_renAt θ hθ hc T v w _ _ hs

/-- ⭐A link along the leg under substitution: its leg, term and body, as `subst_retS`. -/
theorem OutLeg.subst_linkDia (hV : ModalSys.Five = true) (hN : ModalSys.Four = false)
    {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) {d d' : ℕ} (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d') :
    (O : OutLeg Γ) → {D : DShape} → {a : Ann D.ty} → (t : Term σ Γ D.ty a) →
    (Φ : WFF σ (O.view.insert (.bnd d) D.ty) (d + 1)) →
    WFF.subst ι θ hθ hc hΓ hΔ (O.linkDia hV hN t Φ) =
      (O.subst θ hθ hc).linkDia hV hN (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d')
          ((O.viewSubst θ hθ hc).under d d' _ (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).rf)
          (Subst.ok_under (O.viewOk θ hθ hc) _ (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).rf)
          (Subst.coh_under (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc) (OutLeg.slotsFrom hΓ O) _
            (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).rf)
          ((OutLeg.slotsFrom hΓ O).insert _) ((OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).insert _) Φ)
  | .nec, _, _, _, _ => rfl
  | .pos _ _, _, _, _, _ => rfl

/-- The link along the leg under substitution, as `subst_linkDia`. -/
theorem OutLeg.subst_linkL (hV : ModalSys.Five = true) (hN : ModalSys.Four = false)
    {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) {d d' : ℕ} (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d') :
    (O : OutLeg Γ) → {D : DShape} → {a : Ann D.ty} → (t : Term σ Γ D.ty a) →
    (Φ : WFF σ (O.view.insert (.bnd d) D.ty) (d + 1)) →
    WFF.subst ι θ hθ hc hΓ hΔ (O.linkL hV hN t Φ) =
      (O.subst θ hθ hc).linkL hV hN (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d')
          ((O.viewSubst θ hθ hc).under d d' _ (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).rf)
          (Subst.ok_under (O.viewOk θ hθ hc) _ (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).rf)
          (Subst.coh_under (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc) (OutLeg.slotsFrom hΓ O) _
            (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).rf)
          ((OutLeg.slotsFrom hΓ O).insert _) ((OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).insert _) Φ)
  | .nec, _, _, _, _ => rfl
  | .pos _ _, _, _, _, _ => rfl

/-- The leg's modality under substitution. -/
theorem OutLeg.subst_prim {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {d d' : ℕ} (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom d') :
    (O : OutLeg Γ) → (φ : WFF σ O.view d) →
    WFF.subst ι θ hθ hc hΓ hΔ (O.prim φ) =
      (O.subst θ hθ hc).prim (WFF.subst ι (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc)
        (O.viewCoh θ hθ hc) (OutLeg.slotsFrom hΓ O) (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)) φ)
  | .nec, _ => rfl
  | .pos _ _, _ => rfl

theorem OutLeg.linkL_congr (hV : ModalSys.Five = true) (hN : ModalSys.Four = false)
    {Γ : Ctx} {d : ℕ} (O : OutLeg Γ) {D : DShape} {a a' : Ann D.ty} {t : Term σ Γ D.ty a}
    {t' : Term σ Γ D.ty a'} (h : (⟨a, t⟩ : Σ b, Term σ Γ D.ty b) = ⟨a', t'⟩)
    (Φ : WFF σ (O.view.insert (.bnd d) D.ty) (d + 1)) :
    O.linkL hV hN t Φ = O.linkL hV hN t' Φ := by
  cases h
  rfl

/-- `WFF.subst_diaIn_mono` with an eigenvariable: a link's `□`-hypothesis moved into the `◇_y`
    view with its slot opened as `u`, renamed to `u'`. -/
theorem WFF.subst_diaIn_mono_rename {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {x : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hw : (θ.at x).idxAlong [] = ι x)
    (hΓ : Γ.SlotsFrom 0) (hΔb : Δ.boxIn.SlotsFrom 0) (hΔd : (Δ.diaIn (ι x)).SlotsFrom 0)
    {u u' : ℕ} (hub : Γ.boxIn.RootFresh (.free u)) (hud : (Γ.diaIn x).RootFresh (.free u))
    (hub' : Δ.boxIn.RootFresh (.free u')) (hud' : (Δ.diaIn (ι x)).RootFresh (.free u'))
    (T : VarType) (χ : WFF σ (Γ.boxIn.insert (.free u) T) 0) :
    WFF.subst (VarSymb.renameIdx ι u u') ((θ.dia x (ι x)).rename u u' T hud'.rf)
        (Subst.ok_rename (Subst.ok_dia hθ hx hw) T hud'.rf)
        (Subst.coh_rename (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) hud T hud'.rf)
        ((hΓ.diaIn x).insertFree u T) (hΔd.insertFree u' T)
        (WFF.mono ((Ctx.le_boxIn_diaIn Γ x).insert (.free u) T) χ) =
      WFF.mono ((Ctx.le_boxIn_diaIn Δ (ι x)).insert (.free u') T)
        (WFF.subst (VarSymb.renameIdx ι u u') (θ.box.rename u u' T hub'.rf)
          (Subst.ok_rename (Subst.ok_box hθ) T hub'.rf)
          (Subst.coh_rename (Subst.ok_box hθ) (Subst.coh_box hθ hc) hub T hub'.rf)
          (hΓ.boxIn.insertFree u T) (hΔb.insertFree u' T) χ) := by
  refine WFF.subst_mono_eq _ _ _ _ _ _ _ _ _ _ _ _
    (Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v U hlp hv => ?_) χ
  by_cases hvr : v = .root (.free u)
  · subst hvr
    rw [Subst.rename_root]
    change SubE.Sim U _ (SubE.mono _ (θ.box.rename u u' T hub'.rf (.root (.free u))))
    rw [Subst.rename_root]
    exact .refl _
  · have hv' : Γ.boxIn v = some U := Ctx.insert_ne_some hv hvr
    rw [Subst.rename_ne _ _ _ _ hvr]
    change SubE.Sim U _ (SubE.mono _ (θ.box.rename u u' T hub'.rf v))
    rw [Subst.rename_ne _ _ _ _ hvr, ← Subst.at_nonproj (θ.dia x (ι x)) hlp,
      Subst.dia_eq_box_mono θ x (ι x) v U ((Ctx.ref_nonproj _ hlp).trans hv'),
      Subst.at_nonproj _ hlp, SubE.mono_mono, SubE.mono_mono]
    exact .refl _


theorem VarSymb.inner_rt (u : VarSymb) : u.inner.rt = u.rt := by
  unfold VarSymb.inner
  split <;> rfl

/-- Substituting `ret_unit`'s new conjunct: its value is weakened past the outer slot
    (`Term.subst_under_mono`), and both components of its hole are slots' η-expansions, which the
    substitution renames to themselves (`Term.subst_eta_renAt`). -/
theorem WFF.subst_unitBody {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) (hS : ModalSys.BStrong = true) {C A : VarType} {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀)
    (ψ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd C (.VTypeBox A))) 1) :
    WFF.subst (VarSymb.shiftSlot ι 0 0) (θ.box.under 0 0 (.VTypeBox C) hΔ.boxIn.rf)
        (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.rf)
        (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.rf)
        (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) (WFF.unitBody hS sb ψ) =
      WFF.unitBody hS (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb) ψ := by
  unfold WFF.unitBody
  refine WFF.ret_congr hS ?_ ?_
  · exact Term.subst_under_mono θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
      hΔ.boxIn _ sb
  · refine (WFF.subst_holeAt _ _ _ _ _ _ ψ).trans (WFF.holeAt_congr _ ?_ ψ)
    refine sig_pair (Term.subst_eta_renAt _ _ _ C _ _ _ _ ?_)
      (Term.subst_eta_renAt _ _ _ _ _ _ _ _ ?_)
    · rw [Subst.at_under_ne _ _ _ (by rw [VarSymb.inner_rt]; exact fun h => by cases h),
        Subst.box_at_inner_ren _ (Subst.under_at_root _ _ _)]
      rfl
    · exact Subst.under_at_slot _ (0 + 1) (0 + 1) _ _

omit [ModalSys] in
/-- A slot's own address is fixed by shifting slots in place. -/
theorem VarSymb.shiftSlot_snd (ι : VarSymb → VarSymb) :
    VarSymb.shiftSlot ι 0 0 (.step (.root (.bnd 0)) .snd) = .step (.root (.bnd 0)) .snd :=
  if_pos rfl

/-- Substituting `◇_x φ` when the witness's image is known. -/
theorem WFF.subst_dia_at {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d')
    (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (φ : WFF σ (Γ.diaIn x) d)
    (z : VarSymb) (hz : ι x = z) (P : ∃ Y, Δ.ref z = some (.VTypeDia Y))
    (hz' : (Δ.diaIn z).SlotsFrom d') (p : Subst.Ok (Γ.diaIn x) (θ.dia x z))
    (q : Subst.Coh ι (Γ.diaIn x) (θ.dia x z)) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.dia x hx φ) =
      WFF.dia z P (WFF.subst ι (θ.dia x z) p q (hΓ.diaIn x) hz' φ) := by
  subst hz
  rfl

/-- In a witness view, an item's entry is the `□` view's, weakened. -/
theorem Subst.dia_at_inner_ren {Γ Δ : Ctx} (θ : Subst σ Δ) (x y : VarSymb) {v : VarSymb}
    {T : VarType} (hv : Γ.boxIn.ref v.inner = some T) (hs : θ.at v = .ren v) :
    (θ.dia x y).at v.inner = .ren v.inner := by
  rw [Subst.dia_eq_box_mono (Δ₁ := Γ) θ x y _ _ hv, Subst.box_at_inner_ren _ hs]
  rfl

/-- Substituting the counit's body of a possible part leaves it alone: both its holes are the
    slot's own addresses. -/
theorem WFF.subst_counitBodyD {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots]
    [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {C X : VarType}
    (ψ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd C X)) 1)
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    WFF.subst (VarSymb.shiftSlot ι 0 0)
        (θ.box.under 0 0 (RShape.wit (.box C) X).ty hΔ.boxIn.rf)
        (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.rf)
        (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.rf)
        (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) (WFF.counitBodyD (Γ := Γ) ψ hk) =
      WFF.counitBodyD (Γ := Δ) ψ hk := by
  have hu := Ctx.ref_insert_root Γ.boxIn (.bnd 0) (RShape.wit (.box C) X).ty
  have hsnd := Ctx.ref_snd_of hu
  have hθ' := Subst.ok_under (d := 0) (Subst.ok_box hθ) (RShape.wit (.box C) X).ty
    hΔ.boxIn.rf
  have hc' := Subst.coh_under (d := 0) (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
    (RShape.wit (.box C) X).ty hΔ.boxIn.rf
  have hw : ((θ.box.under 0 0 _ hΔ.boxIn.rf).at (.step (.root (.bnd 0)) .snd)).idxAlong [] =
      .step (.root (.bnd 0)) .snd := (hc' _ _ hsnd [] (by up_free)).trans (VarSymb.shiftSlot_snd ι)
  unfold WFF.counitBodyD WFF.boxx
  change WFF.imp (WFF.subst _ _ _ _ _ _ (WFF.dia _ _ _)) WFF.bot = _
  rw [WFF.subst_dia_at _ _ _ _ _ _ _ _ _ (VarSymb.shiftSlot_snd ι) ⟨X, Ctx.ref_snd_of
      (Ctx.ref_insert_root Δ.boxIn (.bnd 0) (RShape.wit (.box C) X).ty)⟩
    ((hΔ.boxIn.insert _).diaIn _) (Subst.ok_dia hθ' ⟨X, hsnd⟩ hw)
    (VarSymb.shiftSlot_snd ι ▸ Subst.coh_dia hθ' hc' ⟨X, hsnd⟩)]
  refine congrArg (fun φ => WFF.imp (WFF.dia _ _ (WFF.imp φ WFF.bot)) WFF.bot) ?_
  refine (WFF.subst_holeAt _ _ _ _ _ _ ψ).trans (WFF.holeAt_congr _ ?_ ψ)
  refine sig_pair (Term.subst_eta_renAt _ _ _ C _ _ _ _ ?_)
    (Term.subst_eta_renAt _ _ _ X _ _ _ _ ?_)
  · exact Subst.dia_at_inner_ren _ _ _ (Ctx.ref_inner (Ctx.ref_fst_of hu))
      (by rw [Subst.at_proj _ _ rfl, Subst.under_at_root]; rfl)
  · rw [Subst.at_nonproj _ rfl]
    dsimp only [Subst.dia]
    rw [if_pos rfl, Subst.at_proj _ _ rfl, Subst.under_at_root]
    rfl

theorem sig_mono {Γ Γ' : Ctx} (h : Γ.Le Γ') {T : VarType} {a a' : Ann T} {t : Term σ Γ T a}
    {t' : Term σ Γ T a'} (e : (⟨a, t⟩ : Σ b, Term σ Γ T b) = ⟨a', t'⟩) :
    (⟨_, Term.mono h t⟩ : Σ b, Term σ Γ' T b) = ⟨_, Term.mono h t'⟩ := by
  cases e
  rfl


/-- ⭐**Strong T's hypothesis is closed under substitution**, in both its forms (`WFF.realHyp`):
    the eigenvariable's entry is the η-expansion of the new one.  With `Opt` on, its identity
    content `c.at` goes to the new one's (`SubE.atBody` of an η-expansion, `Term.collapse_eta`),
    and the value travels as in `WFF.subst_hereAt_renameTm`. -/
theorem WFF.subst_realHyp_renameTm {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (hT : ModalSys.T = true)
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u'))
    {A : VarType} {a : Ann A} (t : Term σ Γ A a) :
    WFF.subst (Subst.renameTmIdx σ ι u u' (.VTypeDia A) hu'.rf)
        (θ.renameTm u u' (.VTypeDia A) hu'.rf)
        (Subst.ok_renameTm hθ (.VTypeDia A) hu'.rf)
        (Subst.coh_renameTm hθ hc hu (.VTypeDia A) hu'.rf)
        (hΓ.insertFree u (.VTypeDia A)) (hΔ.insertFree u' (.VTypeDia A))
        (WFF.realHyp hT (.root (.free u)) (Ctx.ref_insert_root Γ (.free u) (.VTypeDia A))
          (Term.weaken hu.rf (.VTypeDia A) t)) =
      WFF.realHyp hT (.root (.free u')) (Ctx.ref_insert_root Δ (.free u') (.VTypeDia A))
        (Term.weaken hu'.rf (.VTypeDia A) (Term.subst ι θ hθ hc t)) := by
  by_cases hO : ModalSys.Opt = true
  swap
  · rw [WFF.realHyp_noOpt hT (Bool.eq_false_iff.mpr hO),
      WFF.realHyp_noOpt hT (Bool.eq_false_iff.mpr hO)]
    exact WFF.subst_hereAt_renameTm hT θ hθ hc hΓ hΔ hu hu' t
  rw [WFF.realHyp_opt hT hO, WFF.realHyp_opt hT hO]
  have hθr := Subst.ok_renameTm (u := u) hθ (.VTypeDia A) hu'.rf
  have hcr := Subst.coh_renameTm hθ hc hu (.VTypeDia A) hu'.rf
  have hwΓ := Ctx.witT_of hT hO (Ctx.ref_insert_root Γ (.free u) (.VTypeDia A))
  have hwΔ := Ctx.witT_of hT hO (Ctx.ref_insert_root Δ (.free u') (.VTypeDia A))
  have hat := Subst.at_renameTm_root θ u u' (.VTypeDia A) hu'.rf
  have hidx : ((θ.renameTm u u' (.VTypeDia A) hu'.rf).at (.root (.free u))).idxAlong [] =
      .root (.free u') := by
    rw [hat]
    rfl
  have hz : Subst.renameTmIdx σ ι u u' (.VTypeDia A) hu'.rf (.root (.free u)) =
      .root (.free u') := (hcr _ _ (Ctx.ref_insert_root Γ (.free u) (.VTypeDia A)) []
          (by up_free)).symm.trans
        hidx
  have hcz : Subst.Coh (Subst.renameTmIdx σ ι u u' (.VTypeDia A) hu'.rf)
      ((Γ.insert (.free u) (.VTypeDia A)).optInT (.root (.free u)))
      ((θ.renameTm u u' (.VTypeDia A) hu'.rf).optInT (.root (.free u)) (.root (.free u'))) := by
    have := Subst.coh_optInT hθr hcr hwΓ
    rwa [hz] at this
  refine (WFF.subst_optxT_eq (θ.renameTm u u' (.VTypeDia A) hu'.rf) hθr hcr
    (hΓ.insertFree u (.VTypeDia A)) (hΔ.insertFree u' (.VTypeDia A)) hO (.root (.free u))
    ⟨A, hwΓ⟩ _ hz ⟨A, hwΔ⟩ (Subst.ok_optInT hθr hwΓ hidx) hcz).trans ?_
  rw [WFF.subst_eqH]
  have tmOf : ∀ {Ω : Ctx} {b b' : Ann A} {s : Term σ Ω A b} {s' : Term σ Ω A b'},
      (⟨b, s⟩ : Σ c, Term σ Ω A c) = ⟨b', s'⟩ → SubE.tm s = SubE.tm s' := by
    intro Ω b b' s s' e
    cases e
    rfl
  have hcol : (VarSymb.root (.free u')).content.collapse 0 =
      .step (.root (.free u')) .at := VarSymb.collapse_content_zero_opt hO _
  have hat₁ : ((θ.renameTm u u' (.VTypeDia A) hu'.rf).optInT (.root (.free u))
      (.root (.free u'))).at (.step (.root (.free u)) .at) =
      .tm (Term.eta (.step (.root (.free u')) .at) A (Ctx.ref_optInT_content hwΔ)) := by
    rw [Subst.at_nonproj _ rfl, Subst.optInT_content, hat]
    change (if h : ModalSys.T = true ∧ ModalSys.Opt = true ∧
        VarSymb.root (.free u') = .root (.free u') then _ else _) = _
    rw [dif_pos ⟨hT, hO, rfl⟩]
    exact tmOf ((Term.collapse_eta _ _ A _).trans (Term.eta_congr hcol A _ _))
  refine congrArg (WFF.optx hO .ident _ _) (eqH_congr hO
    (Term.subst_eta_tm _ _ _ A _ _ _ hat₁) ?_)
  rw [Term.subst_mono]
  refine (Term.subst_congr _ ((θ.renameTm u u' (.VTypeDia A) hu'.rf).mono
      (Ctx.le_optInT _ (.root (.free u')))) _ (Subst.ok_mono hθr _) _ (Subst.coh_mono hcr _)
    (fun v T hv => by
      rw [Subst.at_optInT_of hcr hwΓ hidx v T hv, Subst.at_mono]
      exact .refl _) _).trans ?_
  rw [← Term.mono_subst _ _ hθr hcr]
  exact sig_mono _ (Term.subst_mono_renameTm_sigma θ hθ hc hu hu' (.VTypeDia A) t)

/-- ⭐**NecT's hypothesis is closed under substitution**: the eigenvariable's entry is the
    η-expansion of the new one, whose value here is the new one's (`SubE.proj` at `here`,
    `Term.collapse_eta`); the value travels as in `subst_realHyp_renameTm`. -/
theorem WFF.subst_necHyp_renameTm {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0) {u u' : ℕ} (hu : Γ.RootFresh (.free u))
    (hu' : Δ.RootFresh (.free u')) {A : VarType} {a : Ann A} (t : Term σ Γ A a) :
    WFF.subst (Subst.renameTmIdx σ ι u u' (.VTypeBox A) hu'.rf)
        (θ.renameTm u u' (.VTypeBox A) hu'.rf)
        (Subst.ok_renameTm hθ (.VTypeBox A) hu'.rf)
        (Subst.coh_renameTm hθ hc hu (.VTypeBox A) hu'.rf)
        (hΓ.insertFree u (.VTypeBox A)) (hΔ.insertFree u' (.VTypeBox A))
        (WFF.necHyp hT hO (.root (.free u)) (Ctx.ref_insert_root Γ (.free u) (.VTypeBox A))
          (Term.weaken hu.rf (.VTypeBox A) t)) =
      WFF.necHyp hT hO (.root (.free u')) (Ctx.ref_insert_root Δ (.free u') (.VTypeBox A))
        (Term.weaken hu'.rf (.VTypeBox A) (Term.subst ι θ hθ hc t)) := by
  have hat := Subst.at_renameTm_root θ u u' (.VTypeBox A) hu'.rf
  set Δ' := Δ.insert (.free u') (.VTypeBox A)
  have hr' : Δ'.ref (.root (.free u')) = some (.VTypeBox A) := Ctx.ref_insert_root Δ _ _
  have hcol : (VarSymb.root (.free u')).inner.collapse 0 = .step (.root (.free u')) .here :=
    VarSymb.inner_collapse_zero _
  have hat₁ : (θ.renameTm u u' (.VTypeBox A) hu'.rf).at (.step (.root (.free u)) .here) =
      .tm (Term.collapse (Ctx.collapses_boxIn_self hT Δ')
        (Term.eta (VarSymb.root (.free u')).inner A (Ctx.ref_inner hr'))) := by
    change (if Step.here.isStruct then
      ((θ.renameTm u u' (.VTypeBox A) hu'.rf).at (.root (.free u))).proj .here else _) = _
    rw [if_pos (show Step.here.isStruct = true from rfl), hat]
    change (if hT : ModalSys.T = true then _ else _) = _
    rw [dif_pos hT]
  have tmOf : ∀ {Ω : Ctx} {b b' : Ann A} {s : Term σ Ω A b} {s' : Term σ Ω A b'},
      (⟨b, s⟩ : Σ c, Term σ Ω A c) = ⟨b', s'⟩ → SubE.tm s = SubE.tm s' := by
    intro Ω b b' s s' e
    cases e
    rfl
  rw [WFF.necHyp, WFF.necHyp, WFF.subst_eqH]
  refine eqH_congr hO ((Term.subst_eta_tm _ _ _ A _ _ _ hat₁).trans
    ((Term.collapse_eta _ _ A _).trans (Term.eta_congr hcol A _ _))) ?_
  exact Term.subst_mono_renameTm_sigma θ hθ hc hu hu' (.VTypeBox A) t

theorem sig_collapse {k : ℕ} {Γ₁ Γ₂ : Ctx} (hk : Ctx.Collapses k Γ₁ Γ₂) {A : VarType}
    {a a' : Ann A} {t : Term σ Γ₁ A a} {t' : Term σ Γ₁ A a'}
    (h : (⟨a, t⟩ : Σ b, Term σ Γ₁ A b) = ⟨a', t'⟩) :
    (⟨_, Term.collapse hk t⟩ : Σ b, Term σ Γ₂ A b) = ⟨_, Term.collapse hk t'⟩ := by
  cases h
  rfl

/-- Substituting the contents of a necessary term is taking the contents of its substitute. -/
theorem Term.subst_unboxtm_sig {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {A : VarType} {a : Ann (.VTypeBox A)}
    (x : Term σ Γ (.VTypeBox A) a) :
    (⟨_, Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) (Term.unboxtm x).2⟩ :
        Σ b, Term σ Δ.boxIn A b) = ⟨_, (Term.unboxtm (Term.subst ι θ hθ hc x)).2⟩ := by
  cases x with
  | boxtm t => rfl

theorem sig_unboxtm {Γ : Ctx} {A : VarType} {a a' : Ann (.VTypeBox A)}
    {x : Term σ Γ (.VTypeBox A) a} {x' : Term σ Γ (.VTypeBox A) a'}
    (h : (⟨a, x⟩ : Σ b, Term σ Γ (.VTypeBox A) b) = ⟨a', x'⟩) :
    (⟨_, (Term.unboxtm x).2⟩ : Σ b, Term σ Γ.boxIn A b) = ⟨_, (Term.unboxtm x').2⟩ := by
  cases h
  rfl

/-- Substituting a companion's contents is taking the substitute's. -/
theorem subst_compVal_sig {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {A : VarType} {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀) (p : List Step) {ps : List (List Step)}
    (h : A.CompOk (p :: ps)) :
    (⟨_, Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) (compVal sb p h).2⟩ :
        Σ b, Term σ Δ.boxIn ((A.compAt p).getD .VTypeOne) b) =
      ⟨_, (compVal (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb) p h).2⟩ :=
  (Term.subst_unboxtm_sig θ hθ hc _).trans
    (sig_unboxtm (Term.subst_holeAt_sig θ hθ hc (Term.boxtm sb) _))

/-- Substituting the values of `□sb` and its companions is taking the substitute's. -/
theorem subst_compsVal_sig {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {A : VarType} {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀) : (cs : List (List Step)) → (h : A.CompOk cs) →
    (⟨_, Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) (compsVal sb cs h).2⟩ :
        Σ b, Term σ Δ.boxIn (A.compsFlat cs) b) =
      ⟨_, (compsVal (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb) cs h).2⟩
  | [], _ => rfl
  | p :: ps, h => sig_pair (subst_compsVal_sig θ hθ hc sb ps h.tail)
      (subst_compVal_sig θ hθ hc sb p h)

omit [ModalSys] in
/-- A companion path is made of projections. -/
theorem VarType.compAt_isProj : ∀ (A : VarType) (p : List Step), (A.compAt p).isSome = true →
    ∀ s ∈ p, s.isStruct = true
  | _, [], _, _, hs => absurd hs List.not_mem_nil
  | A, t :: p, h, s, hs => by
      cases A <;> cases t <;> simp only [VarType.compAt, Option.isSome_none,
        Bool.false_eq_true] at h
      all_goals
        rcases List.mem_cons.mp hs with rfl | hs
        · rfl
        · exact VarType.compAt_isProj _ p h s hs

/-- A substitution renaming an address renames its extensions by projections alike. -/
theorem Subst.at_ext_ren {Δ : Ctx} (θ : Subst σ Δ) : ∀ (q : List Step) {u u' : VarSymb},
    θ.at u = .ren u' → (∀ s ∈ q, s.isStruct = true) → θ.at (u.ext q) = .ren (u'.ext q)
  | [], _, _, h, _ => h
  | s :: q, u, u', h, hq => Subst.at_ext_ren θ q
      (by rw [Subst.at_proj θ u (hq s List.mem_cons_self), h]; rfl)
      (fun s' hs' => hq s' (List.mem_cons_of_mem _ hs'))

/-- Substituting a value with companions read at a slot that the substitution fixes. -/
theorem Term.subst_compsSlot {ι : VarSymb → VarSymb} {Δ₀ Δ₀' Δ₁ Δ₂ : Ctx} {u₁ u₂ : VarSymb}
    {C : VarType} (hu₁ : Δ₀.ref u₁ = some (.VTypeBox C)) (hle₁ : Δ₀.boxIn.Le Δ₁)
    (hu₂ : Δ₀'.ref u₂ = some (.VTypeBox C)) (hle₂ : Δ₀'.boxIn.Le Δ₂) (θ : Subst σ Δ₂)
    (hθ : Subst.Ok Δ₁ θ) (hc : Subst.Coh ι Δ₁ θ)
    (hat : ∀ (q : List Step) (C' : VarType), (∀ s ∈ q, s.isStruct = true) →
      Δ₀.ref (u₁.ext q) = some (.VTypeBox C') → θ.at (u₁.ext q).inner = .ren (u₂.ext q).inner) :
    ∀ (cs : List (List Step)) (h : C.CompOk cs),
      (⟨_, Term.subst ι θ hθ hc (compsSlot hu₁ hle₁ cs h).2⟩ :
        Σ a, Term σ Δ₂ (C.compsFlat cs) a) = compsSlot hu₂ hle₂ cs h
  | [], _ => Term.subst_eta_renAt _ _ _ C _ _ _ _
      (hat [] C (fun _ hs => absurd hs List.not_mem_nil) hu₁)
  | p :: ps, h => by
      have hp := (h.resolve_left (List.cons_ne_nil _ _)).2.1 p List.mem_cons_self
      exact sig_pair (Term.subst_compsSlot hu₁ hle₁ hu₂ hle₂ θ hθ hc hat ps h.tail)
        (Term.subst_eta_renAt _ _ _ _ _ _ _ _ (hat (.here :: p) _ (by
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · rfl
          · exact VarType.compAt_isProj C p hp s hs) (h.ref_head hu₁)))

/-- Substituting `ret_unit`'s conjunct with companions (`subst_unitBody` at `cs`). -/
theorem WFF.subst_unitBodyC {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) (hS : ModalSys.BStrong = true) {C A : VarType}
    (co : List (List Step)) (ho : C.CompOk co) {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀) (cs : List (List Step)) (h : A.CompOk cs)
    (ψ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd (C.compsFlat co) (.VTypeBox A))) 1) :
    WFF.subst (VarSymb.shiftSlot ι 0 0) (θ.box.under 0 0 (.VTypeBox C) hΔ.boxIn.rf)
        (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.rf)
        (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.rf)
        (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) (WFF.unitBodyC hS co ho sb cs h ψ) =
      WFF.unitBodyC hS co ho (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb) cs h
        ψ := by
  unfold WFF.unitBodyC
  refine WFF.retS_congr hS _ ?_ ?_
  · exact (Term.subst_under_mono θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
      hΔ.boxIn _ _).trans (sig_mono _ (subst_compsVal_sig θ hθ hc sb cs h))
  · refine (WFF.subst_holeAt _ _ _ _ _ _ ψ).trans (WFF.holeAt_congr _ ?_ ψ)
    refine sig_pair (Term.subst_compsSlot _ _ _ _ _ _ _ (fun q _ hq _ => ?_) co ho)
      (Term.subst_eta_renAt _ _ _ _ _ _ _ _ ?_)
    · rw [Subst.at_under_ne _ _ _ (by
          rw [VarSymb.inner_rt, VarSymb.ext_rt]; exact fun h => by cases h),
        Subst.box_at_inner_ren _ (Subst.at_ext_ren _ q (Subst.under_at_root _ _ _) hq)]
      rfl
    · exact Subst.under_at_slot _ (0 + 1) (0 + 1) _ _

/-- Substituting a `□`-view term moved into a witness view: the witness view sends the `□` view's
    addresses as the `□` view does (`Subst.dia_eq_box_mono`). -/
theorem Term.subst_diaIn_mono {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (x z : VarSymb)
    (hθd : Subst.Ok (Γ.diaIn x) (θ.dia x z)) (hcd : Subst.Coh ι (Γ.diaIn x) (θ.dia x z))
    {A : VarType} {a : Ann A} (sb : Term σ Γ.boxIn A a) :
    (⟨_, Term.subst ι (θ.dia x z) hθd hcd (Term.mono (Ctx.le_boxIn_diaIn Γ x) sb)⟩ :
        Σ b, Term σ (Δ.diaIn z) A b) =
      ⟨_, Term.mono (Ctx.le_boxIn_diaIn Δ z)
        (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb)⟩ := by
  rw [Term.subst_mono, Term.mono_subst]
  exact Term.subst_congr _ _ _ _ _ _ (fun v T hv => by
    rw [Subst.dia_eq_box_mono θ x z v T hv, Subst.at_mono]
    exact .refl _) sb

/-- ⭐**A kept possible object substitutes as itself**: the kept witness goes to the image's
    (`Subst.coh_keep_dia`), and the shifted body across the shift (`Subst.shiftCorr_dia_keep`). -/
theorem Term.subst_keptDia {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (hF : ModalSys.Four = true) (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hw : (θ.at x).idxAlong [] = ι x)
    (hy : ∃ X, Δ.ref (ι x) = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (bd : Term σ (Γ.diaIn x) A a) :
    (⟨_, Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) (Term.keptDia hF hx bd).2⟩ :
        Σ b, Term σ Δ.boxIn (.VTypeDia A) b) =
      Term.keptDia hF hy
        (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) bd) := by
  have hk₂ : ι (.step x .keep) = .step (ι x) .keep :=
    hx.elim fun _ hX => Subst.coh_keep_dia hθ hc hX
  have hwk : (θ.box.at (.step x .keep)).idxAlong [] = .step (ι x) .keep :=
    hx.elim fun _ hX => Subst.idx_box_keep_dia hF hθ hc hX
  have hθk := Subst.ok_dia (Subst.ok_box hθ) (Ctx.exists_keep_dia hF hx) hwk
  have hck := hk₂ ▸ Subst.coh_dia (Subst.ok_box hθ) (Subst.coh_box hθ hc)
    (Ctx.exists_keep_dia hF hx)
  refine (Term.subst_diatm_sig θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc)
    (Ctx.exists_keep_dia hF hx) _ hk₂ hwk hθk hck (Ctx.exists_keep_dia hF hy)).trans ?_
  exact sig_diatm (Term.shift_subst (Ctx.shifts_diaIn_keep hF Γ x)
    (Ctx.shifts_diaIn_keep hF Δ (ι x)) (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw)
    (Subst.coh_dia hθ hc hx) _ hθk hck (Subst.shiftCorr_dia_keep hF hθ hx hw) bd).symm

/-- ⭐**Substituting `here_keep`'s formula** gives its instance at the witness's image and the
    substituted body: the subject goes as the `□` view does (`Term.subst_diaIn_mono`), the kept
    witness to the image's (`Subst.coh_keep_dia`), and the shifted body across the shift
    (`Subst.shiftCorr_dia_keep`), as for `four_dia`. -/
theorem WFF.subst_hereKeep {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (hT : ModalSys.T = true) (hF : ModalSys.Four = true) (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) {x : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hw : (θ.at x).idxAlong [] = ι x)
    (hy : ∃ X, Δ.ref (ι x) = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (bd : Term σ (Γ.diaIn x) A a) (hO : ModalSys.Opt = false) :
    WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots (WFF.hereKeep hT hF x hx bd) =
      WFF.hereKeep hT hF (ι x) hy
        (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) bd) := by
  refine congrArg WFF.neg ((WFF.subst_dia θ hθ hc hΓ Ctx.NoSlots.slots hx (ι x) rfl hy
    (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) Ctx.NoSlots.slots _).trans ?_)
  refine congrArg (fun χ => WFF.dia (ι x) hy (WFF.neg χ)) (WFF.here_congr hT ?_ rfl)
  refine (Term.subst_diaIn_mono θ hθ hc x (ι x) _ _ _).trans (sig_mono _ ?_)
  exact Term.subst_keptDia hF θ hθ hc hx hw hy bd

/-- Substituting the witnessed unit's body: the necessary object goes as the `□` view does, the
    witness's content as the witness view does, and the hole reads slots only. -/
theorem WFF.subst_unitBodyW {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hS : ModalSys.BStrong = true) {x z : VarSymb} (hθd : Subst.Ok (Γ.diaIn x) (θ.dia x z))
    (hcd : Subst.Coh ι (Γ.diaIn x) (θ.dia x z)) (hsz : (Δ.diaIn z).SlotsFrom 0)
    {C A X : VarType} {a₀ : Ann A} (sb : Term σ Γ.boxIn A a₀) {b₀ : Ann X}
    (u : Term σ (Γ.diaIn x) X b₀)
    (ψ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd C (RShape.wit (.box A) X).ty)) 1) :
    WFF.subst (VarSymb.shiftSlot ι 0 0) ((θ.dia x z).under 0 0 (.VTypeBox C) hsz.rf)
        (Subst.ok_under hθd _ hsz.rf) (Subst.coh_under hθd hcd (hΓ.diaIn x) _ hsz.rf)
        ((hΓ.diaIn x).insert _) (hsz.insert _) (WFF.unitBodyW hS sb u ψ) =
      WFF.unitBodyW (x := z) hS (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb)
        (Term.subst ι (θ.dia x z) hθd hcd u) ψ := by
  unfold WFF.unitBodyW
  refine WFF.retS_congr hS _ (sig_pair ?_ ?_) ?_
  · rw [← Term.mono_mono (Ctx.le_boxIn_diaIn Γ x) (Ctx.le_insert (hΓ.diaIn x).rf _),
      ← Term.mono_mono (Ctx.le_boxIn_diaIn Δ z) (Ctx.le_insert hsz.rf _)]
    refine (Term.subst_under_mono (θ.dia x z) hθd hcd (hΓ.diaIn x) hsz _ _).trans ?_
    exact sig_mono _ (Term.subst_diaIn_mono θ hθ hc x z hθd hcd sb)
  · exact Term.subst_under_mono (θ.dia x z) hθd hcd (hΓ.diaIn x) hsz _ u
  · refine (WFF.subst_holeAt _ _ _ _ _ _ ψ).trans (WFF.holeAt_congr _ ?_ ψ)
    refine sig_pair (Term.subst_eta_renAt _ _ _ C _ _ _ _ ?_)
      (Term.subst_eta_renAt _ _ _ _ _ _ _ _ ?_)
    · rw [Subst.at_under_ne _ _ _ (by rw [VarSymb.inner_rt]; exact fun h => by cases h),
        Subst.box_at_inner_ren _ (Subst.under_at_root _ _ _)]
      rfl
    · exact Subst.under_at_slot _ (0 + 1) (0 + 1) _ _

/-- Substituting the witnessed unit's body: the necessary object goes as the `□` view does, the
    witness's content as the witness view does, and the hole reads slots only. -/
theorem WFF.subst_unitBodyWC {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hS : ModalSys.BStrong = true) {x z : VarSymb} (hθd : Subst.Ok (Γ.diaIn x) (θ.dia x z))
    (hcd : Subst.Coh ι (Γ.diaIn x) (θ.dia x z)) (hsz : (Δ.diaIn z).SlotsFrom 0)
    {C A X : VarType} (co : List (List Step)) (ho : C.CompOk co) {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀) {b₀ : Ann X}
    (u : Term σ (Γ.diaIn x) X b₀) (cs : List (List Step)) (h : A.CompOk cs)
    (ψ : WFF σ (Ctx.empty.insert (.bnd 0)
      (.VTypeProd (C.compsFlat co) (RShape.wit (.box A) X).ty)) 1) :
    WFF.subst (VarSymb.shiftSlot ι 0 0) ((θ.dia x z).under 0 0 (.VTypeBox C) hsz.rf)
        (Subst.ok_under hθd _ hsz.rf) (Subst.coh_under hθd hcd (hΓ.diaIn x) _ hsz.rf)
        ((hΓ.diaIn x).insert _) (hsz.insert _) (WFF.unitBodyWC hS co ho sb u cs h ψ) =
      WFF.unitBodyWC (x := z) hS co ho
        (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb)
        (Term.subst ι (θ.dia x z) hθd hcd u) cs h ψ := by
  unfold WFF.unitBodyWC
  refine WFF.retS_congr hS _ (sig_pair ?_ ?_) ?_
  · rw [← Term.mono_mono (Ctx.le_boxIn_diaIn Γ x) (Ctx.le_insert (hΓ.diaIn x).rf _),
      ← Term.mono_mono (Ctx.le_boxIn_diaIn Δ z) (Ctx.le_insert hsz.rf _)]
    refine (Term.subst_under_mono (θ.dia x z) hθd hcd (hΓ.diaIn x) hsz _ _).trans ?_
    exact (sig_mono _ (Term.subst_diaIn_mono θ hθ hc x z hθd hcd _)).trans
      (sig_mono _ (sig_mono _ (subst_compsVal_sig θ hθ hc sb cs h)))
  · exact Term.subst_under_mono (θ.dia x z) hθd hcd (hΓ.diaIn x) hsz _ u
  · refine (WFF.subst_holeAt _ _ _ _ _ _ ψ).trans (WFF.holeAt_congr _ ?_ ψ)
    refine sig_pair (Term.subst_compsSlot _ _ _ _ _ _ _ (fun q _ hq _ => ?_) co ho)
      (Term.subst_eta_renAt _ _ _ _ _ _ _ _ ?_)
    · rw [Subst.at_under_ne _ _ _ (by
          rw [VarSymb.inner_rt, VarSymb.ext_rt]; exact fun h => by cases h),
        Subst.box_at_inner_ren _ (Subst.at_ext_ren _ q (Subst.under_at_root _ _ _) hq)]
      rfl
    · exact Subst.under_at_slot _ (0 + 1) (0 + 1) _ _

/-- Substituting a returning possibility along a witness whose image is known. -/
theorem WFF.subst_retxS_at {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d')
    (hB : ModalSys.BStrong = true) (y : VarSymb) (hy : ∃ Y, Γ.ref y = some (.VTypeDia Y))
    (S : RShape) {a : Ann S.flat} (t : Term σ Γ S.flat a)
    (Φ : WFF σ ((Γ.diaIn y).insert (.bnd d) S.ty) (d + 1))
    (z : VarSymb) (hz : ι y = z) (P : ∃ Y, Δ.ref z = some (.VTypeDia Y))
    (hz' : (Δ.diaIn z).SlotsFrom d') (p : Subst.Ok (Γ.diaIn y) (θ.dia y z))
    (q : Subst.Coh ι (Γ.diaIn y) (θ.dia y z)) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.retxS hB y hy S t Φ) =
      WFF.retxS hB z P S (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d') ((θ.dia y z).under d d' _ hz'.rf)
          (Subst.ok_under p _ hz'.rf) (Subst.coh_under p q (hΓ.diaIn y) _ hz'.rf)
          ((hΓ.diaIn y).insert _) (hz'.insert _) Φ) := by
  subst hz
  rfl

/-- Substituting the unit's body along a returned possible part: the returning possibility is
    along the slot's own possible part, which substitution fixes. -/
theorem WFF.subst_unitBodyD {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) (hS : ModalSys.BStrong = true) {C X A : VarType} {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀)
    (ψ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd (.VTypeProd C X) (.VTypeBox A))) 1) :
    WFF.subst (VarSymb.shiftSlot ι 0 0)
        (θ.box.under 0 0 (RShape.wit (.box C) X).ty hΔ.boxIn.rf)
        (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.rf)
        (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.rf)
        (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) (WFF.unitBodyD hS sb ψ) =
      WFF.unitBodyD hS (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb) ψ := by
  have hu := Ctx.ref_insert_root Γ.boxIn (.bnd 0) (RShape.wit (.box C) X).ty
  have hsnd := Ctx.ref_snd_of hu
  have hθ' := Subst.ok_under (d := 0) (Subst.ok_box hθ) (RShape.wit (.box C) X).ty
    hΔ.boxIn.rf
  have hc' := Subst.coh_under (d := 0) (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
    (RShape.wit (.box C) X).ty hΔ.boxIn.rf
  have hw : ((θ.box.under 0 0 _ hΔ.boxIn.rf).at (.step (.root (.bnd 0)) .snd)).idxAlong [] =
      .step (.root (.bnd 0)) .snd := (hc' _ _ hsnd [] (by up_free)).trans (VarSymb.shiftSlot_snd ι)
  unfold WFF.unitBodyD
  rw [WFF.subst_retxS_at _ _ _ _ _ _ _ _ _ _ _ _ (VarSymb.shiftSlot_snd ι) ⟨X, Ctx.ref_snd_of
      (Ctx.ref_insert_root Δ.boxIn (.bnd 0) (RShape.wit (.box C) X).ty)⟩
    ((hΔ.boxIn.insert _).diaIn _) (Subst.ok_dia hθ' ⟨X, hsnd⟩ hw)
    (VarSymb.shiftSlot_snd ι ▸ Subst.coh_dia hθ' hc' ⟨X, hsnd⟩)]
  refine WFF.retxS_congr hS _ _ _
    (Term.subst_under_mono θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn _ sb)
    ((WFF.subst_holeAt _ _ _ _ _ _ ψ).trans (WFF.holeAt_congr _ ?_ ψ))
  refine sig_pair (sig_pair (Term.subst_eta_renAt _ _ _ C _ _ _ _ ?_)
    (Term.subst_eta_renAt _ _ _ X _ _ _ _ ?_)) (Term.subst_eta_renAt _ _ _ _ _ _ _ _ ?_)
  · rw [Subst.at_under_ne _ _ _ (by rw [VarSymb.inner_rt]; exact fun h => by cases h),
      Subst.dia_at_inner_ren _ _ _ (Ctx.ref_inner (Ctx.ref_fst_of hu))
        (by rw [Subst.at_proj _ _ rfl, Subst.under_at_root]; rfl)]
    rfl
  · rw [Subst.at_under_ne _ _ _ (fun h => by cases h), Subst.at_nonproj _ rfl]
    dsimp only [Subst.dia]
    rw [if_pos rfl, Subst.at_proj _ _ rfl, Subst.under_at_root]
    rfl
  · exact Subst.under_at_slot _ (0 + 1) (0 + 1) _ _

/-- Substituting the unit's body along a returned possible part: the returning possibility is
    along the slot's own possible part, which substitution fixes. -/
theorem WFF.subst_unitBodyDC {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) (hS : ModalSys.BStrong = true) {C X A : VarType}
    (co : List (List Step)) (ho : C.CompOk co) {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀) (cs : List (List Step)) (h : A.CompOk cs)
    (ψ : WFF σ (Ctx.empty.insert (.bnd 0)
      (.VTypeProd (.VTypeProd (C.compsFlat co) X) (.VTypeBox A))) 1) :
    WFF.subst (VarSymb.shiftSlot ι 0 0)
        (θ.box.under 0 0 (RShape.wit (.box C) X).ty hΔ.boxIn.rf)
        (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.rf)
        (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.rf)
        (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) (WFF.unitBodyDC hS co ho sb cs h ψ) =
      WFF.unitBodyDC hS co ho (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb) cs h
        ψ := by
  have hu := Ctx.ref_insert_root Γ.boxIn (.bnd 0) (RShape.wit (.box C) X).ty
  have hsnd := Ctx.ref_snd_of hu
  have hθ' := Subst.ok_under (d := 0) (Subst.ok_box hθ) (RShape.wit (.box C) X).ty
    hΔ.boxIn.rf
  have hc' := Subst.coh_under (d := 0) (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
    (RShape.wit (.box C) X).ty hΔ.boxIn.rf
  have hw : ((θ.box.under 0 0 _ hΔ.boxIn.rf).at (.step (.root (.bnd 0)) .snd)).idxAlong [] =
      .step (.root (.bnd 0)) .snd := (hc' _ _ hsnd [] (by up_free)).trans (VarSymb.shiftSlot_snd ι)
  unfold WFF.unitBodyDC
  rw [WFF.subst_retxS_at _ _ _ _ _ _ _ _ _ _ _ _ (VarSymb.shiftSlot_snd ι) ⟨X, Ctx.ref_snd_of
      (Ctx.ref_insert_root Δ.boxIn (.bnd 0) (RShape.wit (.box C) X).ty)⟩
    ((hΔ.boxIn.insert _).diaIn _) (Subst.ok_dia hθ' ⟨X, hsnd⟩ hw)
    (VarSymb.shiftSlot_snd ι ▸ Subst.coh_dia hθ' hc' ⟨X, hsnd⟩)]
  refine WFF.retxS_congr hS _ _ _
    ((Term.subst_under_mono θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn
      _ _).trans
      (sig_mono _ (subst_compsVal_sig θ hθ hc sb cs h)))
    ((WFF.subst_holeAt _ _ _ _ _ _ ψ).trans (WFF.holeAt_congr _ ?_ ψ))
  refine sig_pair (sig_pair
    (Term.subst_compsSlot _ _ _ _ _ _ _ (fun q _ hq hr => ?_) co ho)
    (Term.subst_eta_renAt _ _ _ X _ _ _ _ ?_)) (Term.subst_eta_renAt _ _ _ _ _ _ _ _ ?_)
  · rw [Subst.at_under_ne _ _ _ (by
        rw [VarSymb.inner_rt, VarSymb.ext_rt]; exact fun h => by cases h),
      Subst.dia_at_inner_ren _ _ _ (Ctx.ref_inner hr)
        (Subst.at_ext_ren _ q (by rw [Subst.at_proj _ _ rfl, Subst.under_at_root]; rfl) hq)]
    rfl
  · rw [Subst.at_under_ne _ _ _ (fun h => by cases h), Subst.at_nonproj _ rfl]
    dsimp only [Subst.dia]
    rw [if_pos rfl, Subst.at_proj _ _ rfl, Subst.under_at_root]
    rfl
  · exact Subst.under_at_slot _ (0 + 1) (0 + 1) _ _

/-- Substituting the doubly witnessed unit's body: along the slot's own possible part, which
    substitution fixes; the value as in the witnessed unit's. -/
theorem WFF.subst_unitBodyWD {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hS : ModalSys.BStrong = true) {x z : VarSymb} (hθd : Subst.Ok (Γ.diaIn x) (θ.dia x z))
    (hcd : Subst.Coh ι (Γ.diaIn x) (θ.dia x z)) (hsz : (Δ.diaIn z).SlotsFrom 0)
    {C Xe A X : VarType} {a₀ : Ann A} (sb : Term σ Γ.boxIn A a₀) {b₀ : Ann X}
    (u : Term σ (Γ.diaIn x) X b₀)
    (ψ : WFF σ (Ctx.empty.insert (.bnd 0)
      (.VTypeProd (.VTypeProd C Xe) (RShape.wit (.box A) X).ty)) 1) :
    WFF.subst (VarSymb.shiftSlot ι 0 0)
        ((θ.dia x z).under 0 0 (RShape.wit (.box C) Xe).ty hsz.rf)
        (Subst.ok_under hθd _ hsz.rf) (Subst.coh_under hθd hcd (hΓ.diaIn x) _ hsz.rf)
        ((hΓ.diaIn x).insert _) (hsz.insert _) (WFF.unitBodyWD hS sb u ψ) =
      WFF.unitBodyWD (x := z) hS (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb)
        (Term.subst ι (θ.dia x z) hθd hcd u) ψ := by
  have hu := Ctx.ref_insert_root (Γ.diaIn x) (.bnd 0) (RShape.wit (.box C) Xe).ty
  have hsnd := Ctx.ref_snd_of hu
  have hθ' := Subst.ok_under (d := 0) hθd (RShape.wit (.box C) Xe).ty hsz.rf
  have hc' := Subst.coh_under (d := 0) hθd hcd (hΓ.diaIn x) (RShape.wit (.box C) Xe).ty
    hsz.rf
  have hw : (((θ.dia x z).under 0 0 _ hsz.rf).at (.step (.root (.bnd 0)) .snd)).idxAlong [] =
      .step (.root (.bnd 0)) .snd := (hc' _ _ hsnd [] (by up_free)).trans (VarSymb.shiftSlot_snd ι)
  unfold WFF.unitBodyWD
  rw [WFF.subst_retxS_at _ _ _ _ _ _ _ _ _ _ _ _ (VarSymb.shiftSlot_snd ι) ⟨Xe, Ctx.ref_snd_of
      (Ctx.ref_insert_root (Δ.diaIn z) (.bnd 0) (RShape.wit (.box C) Xe).ty)⟩
    ((hsz.insert _).diaIn _) (Subst.ok_dia hθ' ⟨Xe, hsnd⟩ hw)
    (VarSymb.shiftSlot_snd ι ▸ Subst.coh_dia hθ' hc' ⟨Xe, hsnd⟩)]
  refine WFF.retxS_congr hS _ _ _ (sig_pair ?_ ?_)
    ((WFF.subst_holeAt _ _ _ _ _ _ ψ).trans (WFF.holeAt_congr _ ?_ ψ))
  · rw [← Term.mono_mono (Ctx.le_boxIn_diaIn Γ x) (Ctx.le_insert (hΓ.diaIn x).rf _),
      ← Term.mono_mono (Ctx.le_boxIn_diaIn Δ z) (Ctx.le_insert hsz.rf _)]
    refine (Term.subst_under_mono (θ.dia x z) hθd hcd (hΓ.diaIn x) hsz _ _).trans ?_
    exact sig_mono _ (Term.subst_diaIn_mono θ hθ hc x z hθd hcd sb)
  · exact Term.subst_under_mono (θ.dia x z) hθd hcd (hΓ.diaIn x) hsz _ u
  refine sig_pair (sig_pair (Term.subst_eta_renAt _ _ _ C _ _ _ _ ?_)
    (Term.subst_eta_renAt _ _ _ Xe _ _ _ _ ?_)) (Term.subst_eta_renAt _ _ _ _ _ _ _ _ ?_)
  · rw [Subst.at_under_ne _ _ _ (by rw [VarSymb.inner_rt]; exact fun h => by cases h),
      Subst.dia_at_inner_ren _ _ _ (Ctx.ref_inner (Ctx.ref_fst_of hu))
        (by rw [Subst.at_proj _ _ rfl, Subst.under_at_root]; rfl)]
    rfl
  · rw [Subst.at_under_ne _ _ _ (fun h => by cases h), Subst.at_nonproj _ rfl]
    dsimp only [Subst.dia]
    rw [if_pos rfl, Subst.at_proj _ _ rfl, Subst.under_at_root]
    rfl
  · exact Subst.under_at_slot _ (0 + 1) (0 + 1) _ _

/-- Substituting the doubly witnessed unit's body: along the slot's own possible part, which
    substitution fixes; the value as in the witnessed unit's. -/
theorem WFF.subst_unitBodyWDC {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hS : ModalSys.BStrong = true) {x z : VarSymb} (hθd : Subst.Ok (Γ.diaIn x) (θ.dia x z))
    (hcd : Subst.Coh ι (Γ.diaIn x) (θ.dia x z)) (hsz : (Δ.diaIn z).SlotsFrom 0)
    {C Xe A X : VarType} (co : List (List Step)) (ho : C.CompOk co) {a₀ : Ann A}
    (sb : Term σ Γ.boxIn A a₀) {b₀ : Ann X}
    (u : Term σ (Γ.diaIn x) X b₀) (cs : List (List Step)) (h : A.CompOk cs)
    (ψ : WFF σ (Ctx.empty.insert (.bnd 0)
      (.VTypeProd (.VTypeProd (C.compsFlat co) Xe) (RShape.wit (.box A) X).ty)) 1) :
    WFF.subst (VarSymb.shiftSlot ι 0 0)
        ((θ.dia x z).under 0 0 (RShape.wit (.box C) Xe).ty hsz.rf)
        (Subst.ok_under hθd _ hsz.rf) (Subst.coh_under hθd hcd (hΓ.diaIn x) _ hsz.rf)
        ((hΓ.diaIn x).insert _) (hsz.insert _) (WFF.unitBodyWDC hS co ho sb u cs h ψ) =
      WFF.unitBodyWDC (x := z) hS co ho
        (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb)
        (Term.subst ι (θ.dia x z) hθd hcd u) cs h ψ := by
  have hu := Ctx.ref_insert_root (Γ.diaIn x) (.bnd 0) (RShape.wit (.box C) Xe).ty
  have hsnd := Ctx.ref_snd_of hu
  have hθ' := Subst.ok_under (d := 0) hθd (RShape.wit (.box C) Xe).ty hsz.rf
  have hc' := Subst.coh_under (d := 0) hθd hcd (hΓ.diaIn x) (RShape.wit (.box C) Xe).ty
    hsz.rf
  have hw : (((θ.dia x z).under 0 0 _ hsz.rf).at (.step (.root (.bnd 0)) .snd)).idxAlong [] =
      .step (.root (.bnd 0)) .snd := (hc' _ _ hsnd [] (by up_free)).trans (VarSymb.shiftSlot_snd ι)
  unfold WFF.unitBodyWDC
  rw [WFF.subst_retxS_at _ _ _ _ _ _ _ _ _ _ _ _ (VarSymb.shiftSlot_snd ι) ⟨Xe, Ctx.ref_snd_of
      (Ctx.ref_insert_root (Δ.diaIn z) (.bnd 0) (RShape.wit (.box C) Xe).ty)⟩
    ((hsz.insert _).diaIn _) (Subst.ok_dia hθ' ⟨Xe, hsnd⟩ hw)
    (VarSymb.shiftSlot_snd ι ▸ Subst.coh_dia hθ' hc' ⟨Xe, hsnd⟩)]
  refine WFF.retxS_congr hS _ _ _ (sig_pair ?_ ?_)
    ((WFF.subst_holeAt _ _ _ _ _ _ ψ).trans (WFF.holeAt_congr _ ?_ ψ))
  · rw [← Term.mono_mono (Ctx.le_boxIn_diaIn Γ x) (Ctx.le_insert (hΓ.diaIn x).rf _),
      ← Term.mono_mono (Ctx.le_boxIn_diaIn Δ z) (Ctx.le_insert hsz.rf _)]
    refine (Term.subst_under_mono (θ.dia x z) hθd hcd (hΓ.diaIn x) hsz _ _).trans ?_
    exact (sig_mono _ (Term.subst_diaIn_mono θ hθ hc x z hθd hcd _)).trans
      (sig_mono _ (sig_mono _ (subst_compsVal_sig θ hθ hc sb cs h)))
  · exact Term.subst_under_mono (θ.dia x z) hθd hcd (hΓ.diaIn x) hsz _ u
  refine sig_pair (sig_pair
    (Term.subst_compsSlot _ _ _ _ _ _ _ (fun q _ hq hr => ?_) co ho)
    (Term.subst_eta_renAt _ _ _ Xe _ _ _ _ ?_)) (Term.subst_eta_renAt _ _ _ _ _ _ _ _ ?_)
  · rw [Subst.at_under_ne _ _ _ (by
        rw [VarSymb.inner_rt, VarSymb.ext_rt]; exact fun h => by cases h),
      Subst.dia_at_inner_ren _ _ _ (Ctx.ref_inner hr)
        (Subst.at_ext_ren _ q (by rw [Subst.at_proj _ _ rfl, Subst.under_at_root]; rfl) hq)]
    rfl
  · rw [Subst.at_under_ne _ _ _ (fun h => by cases h), Subst.at_nonproj _ rfl]
    dsimp only [Subst.dia]
    rw [if_pos rfl, Subst.at_proj _ _ rfl, Subst.under_at_root]
    rfl
  · exact Subst.under_at_slot _ (0 + 1) (0 + 1) _ _

theorem Term.holeRead_congr_sig {Γ : Ctx} [Γ.NoSlots] {A : VarType} {a a' : Ann A}
    {x : Term σ Γ A a} {y : Term σ Γ A a'} (h : (⟨a, x⟩ : Σ b, Term σ Γ A b) = ⟨a', y⟩)
    {B : VarType} {b : Ann B} (s : Term σ (Ctx.empty.insert (.bnd 0) A) B b) :
    (⟨_, Term.holeRead x s⟩ : Σ c, Term σ Γ B c) = ⟨_, Term.holeRead y s⟩ := by
  cases h
  rfl

/-- Substituting the companion step's value substitutes its parts. -/
theorem RShape.subst_extTm_sig {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (S : RShape) {B : VarType}
    {a : Ann S.flat} (t : Term σ Γ S.flat a) {b : Ann B} (u : Term σ Γ B b) {a' : Ann S.flat}
    {t' : Term σ Δ S.flat a'} {b' : Ann B} {u' : Term σ Δ B b'}
    (ht : (⟨_, Term.subst ι θ hθ hc t⟩ : Σ c, Term σ Δ S.flat c) = ⟨a', t'⟩)
    (hu : (⟨_, Term.subst ι θ hθ hc u⟩ : Σ c, Term σ Δ B c) = ⟨b', u'⟩) :
    (⟨_, Term.subst ι θ hθ hc (S.extTm t u).2⟩ : Σ c, Term σ Δ (S.ext B).flat c) =
      ⟨_, (S.extTm t' u').2⟩ := by
  cases S with
  | nec N => exact sig_pair ht hu
  | wit N X =>
      exact (Term.subst_holeRead_sig θ hθ hc _ _).trans
        (Term.holeRead_congr_sig (sig_pair ht hu) _)

/-- Substituting under the slot leaves the companion step's object term alone. -/
theorem RShape.subst_extL {ι : VarSymb → VarSymb} {V W : Ctx} [V.NoSlots] [W.NoSlots]
    (θ : Subst σ W) (hθ : Subst.Ok V θ) (hc : Subst.Coh ι V θ) (S : RShape) (B : VarType) :
    (⟨_, Term.subst (VarSymb.shiftSlot ι 0 0)
        (θ.under 0 0 (S.ext B).ty (Ctx.NoSlots.slots (Γ := W)).rf)
        (Subst.ok_under hθ _ _) (Subst.coh_under hθ hc Ctx.NoSlots.slots _ _) (S.extL V B).2⟩ :
        Σ a, Term σ (W.insert (.bnd 0) (S.ext B).ty) S.ty a) = ⟨_, (S.extL W B).2⟩ := by
  cases S with
  | nec N =>
      exact Term.subst_eta_renAt _ _ _ _ _ _ _ _ (by
        rw [Subst.at_proj _ _ rfl, Subst.under_at_root]
        rfl)
  | wit N X =>
      exact sig_pair
        (Term.subst_eta_renAt _ _ _ _ _ _ _ _ (by
          rw [Subst.at_proj _ _ rfl, Subst.at_proj _ _ rfl, Subst.under_at_root]
          rfl))
        (Term.subst_eta_renAt _ _ _ _ _ _ _ _ (by
          rw [Subst.at_proj _ _ rfl, Subst.under_at_root]
          rfl))

/-- Substituting under the slot leaves `ret_realise`'s reading of the necessary part alone. -/
theorem RShape.subst_realL {ι : VarSymb → VarSymb} {V W : Ctx} [V.NoSlots] [W.NoSlots]
    (θ : Subst σ W) (hθ : Subst.Ok V θ) (hc : Subst.Coh ι V θ) (N : NShape) (X : VarType) :
    (⟨_, Term.subst (VarSymb.shiftSlot ι 0 0)
        (θ.under 0 0 (RShape.wit N X).ty (Ctx.NoSlots.slots (Γ := W)).rf)
        (Subst.ok_under hθ _ _) (Subst.coh_under hθ hc Ctx.NoSlots.slots _ _)
        (RShape.realL V N X).2⟩ :
        Σ a, Term σ (W.insert (.bnd 0) (RShape.wit N X).ty) N.ty a) =
      ⟨_, (RShape.realL W N X).2⟩ :=
  Term.subst_eta_renAt _ _ _ _ _ _ _ _ (by
    rw [Subst.at_proj _ _ rfl, Subst.under_at_root]
    rfl)

/-- A term of the `□` view, read in a leg's view, substitutes as itself. -/
theorem OutLeg.subst_mono_le_view {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) :
    (O : OutLeg Γ) → {A : VarType} → {a : Ann A} → (s : Term σ Γ.boxIn A a) →
    (⟨_, Term.subst ι (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)
        (Term.mono O.le_view s)⟩ : Σ c, Term σ (O.subst θ hθ hc).view A c) =
      ⟨_, Term.mono (O.subst θ hθ hc).le_view
        (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) s)⟩
  | .nec, _, _, s => by
      change (⟨_, Term.subst ι θ.box _ _ (Term.mono (Ctx.Le.refl _) s)⟩ :
        Σ c, Term σ Δ.boxIn _ c) = ⟨_, Term.mono (Ctx.Le.refl _) _⟩
      rw [Term.mono_refl, Term.mono_refl]
  | .pos y _, _, _, s => Term.subst_diaIn_mono θ hθ hc y (ι y) _ _ s

/-- Substituting under the slot sends `ret_keep`'s reading of the slot to the instance at the
    substituted content. -/
theorem RShape.subst_keepL {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (hF : ModalSys.Four = true) (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (O : OutLeg Γ) (N : NShape) {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (hw : (θ.at x).idxAlong [] = ι x) (hy : ∃ X, Δ.ref (ι x) = some (.VTypeDia X)) {A : VarType}
    {a : Ann A} (bd : Term σ (Γ.diaIn x) A a) :
    (⟨_, Term.subst (VarSymb.shiftSlot ι 0 0)
        ((O.viewSubst θ hθ hc).under 0 0 N.ty
          (Ctx.NoSlots.slots (Γ := (O.subst θ hθ hc).view)).rf)
        (Subst.ok_under (O.viewOk θ hθ hc) _ _)
        (Subst.coh_under (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc) Ctx.NoSlots.slots _ _)
        (RShape.keepL hF O N hx bd).2⟩ :
        Σ b, Term σ ((O.subst θ hθ hc).view.insert (.bnd 0) N.ty) (RShape.wit N A).ty b) =
      RShape.keepL hF (O.subst θ hθ hc) N hy
        (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) bd) := by
  refine sig_pair (Term.subst_eta_renAt _ _ _ _ _ _ _ _ (Subst.under_at_root _ _ _)) ?_
  refine (Term.subst_under_mono (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)
    Ctx.NoSlots.slots Ctx.NoSlots.slots N.ty _).trans (sig_mono _ ?_)
  exact (OutLeg.subst_mono_le_view θ hθ hc O _).trans
    (sig_mono _ (Term.subst_keptDia hF θ hθ hc hx hw hy bd))

/-- Substituting under the slot leaves the companion step's companion term alone. -/
theorem RShape.subst_extR {ι : VarSymb → VarSymb} {V W : Ctx} [V.NoSlots] [W.NoSlots]
    (θ : Subst σ W) (hθ : Subst.Ok V θ) (hc : Subst.Coh ι V θ) (S : RShape) (B : VarType) :
    (⟨_, Term.subst (VarSymb.shiftSlot ι 0 0)
        (θ.under 0 0 (S.ext B).ty (Ctx.NoSlots.slots (Γ := W)).rf)
        (Subst.ok_under hθ _ _) (Subst.coh_under hθ hc Ctx.NoSlots.slots _ _) (S.extR V B).2⟩ :
        Σ a, Term σ (W.insert (.bnd 0) (S.ext B).ty) (.VTypeBox B) a) = ⟨_, (S.extR W B).2⟩ := by
  cases S with
  | nec N =>
      dsimp only [RShape.extR]
      exact Term.subst_eta_renAt _ _ _ _ _ _ _ _ (by
        rw [Subst.at_proj _ _ rfl, Subst.under_at_root]
        rfl)
  | wit N X =>
      dsimp only [RShape.extR]
      exact Term.subst_eta_renAt _ _ _ _ _ _ _ _ (by
        rw [Subst.at_proj _ _ rfl, Subst.at_proj _ _ rfl, Subst.under_at_root]
        rfl)

/-- Substituting the companion-naming step's value substitutes its parts. -/
theorem RShape.subst_compTm_sig {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (A : VarType)
    (cs : List (List Step)) (h : A.CompOk cs) (p : List Step) (h' : A.CompOk (p :: cs))
    (S : RShape) {a : Ann (S.withNec (.boxC A cs h)).flat}
    (t : Term σ Γ (S.withNec (.boxC A cs h)).flat a) {b : Ann ((A.compAt p).getD .VTypeOne)}
    (u : Term σ Γ ((A.compAt p).getD .VTypeOne) b) {a' : Ann (S.withNec (.boxC A cs h)).flat}
    {t' : Term σ Δ (S.withNec (.boxC A cs h)).flat a'} {b' : Ann ((A.compAt p).getD .VTypeOne)}
    {u' : Term σ Δ ((A.compAt p).getD .VTypeOne) b'}
    (ht : (⟨_, Term.subst ι θ hθ hc t⟩ : Σ c, Term σ Δ (S.withNec (.boxC A cs h)).flat c) =
      ⟨a', t'⟩)
    (hu : (⟨_, Term.subst ι θ hθ hc u⟩ : Σ c, Term σ Δ ((A.compAt p).getD .VTypeOne) c) =
      ⟨b', u'⟩) :
    (⟨_, Term.subst ι θ hθ hc (RShape.compTm A cs h p h' S t u).2⟩ :
        Σ c, Term σ Δ (S.withNec (.boxC A (p :: cs) h')).flat c) =
      ⟨_, (RShape.compTm A cs h p h' S t' u').2⟩ := by
  cases S with
  | nec N => exact sig_pair ht hu
  | wit N X =>
      exact (Term.subst_holeRead_sig θ hθ hc _ _).trans
        (Term.holeRead_congr_sig (sig_pair ht hu) _)

/-- Substituting under the slot leaves the companion-naming step's object term alone. -/
theorem RShape.subst_compL {ι : VarSymb → VarSymb} {V W : Ctx} [V.NoSlots] [W.NoSlots]
    (θ : Subst σ W) (hθ : Subst.Ok V θ) (hc : Subst.Coh ι V θ) (A : VarType)
    (cs : List (List Step)) (h : A.CompOk cs) (p : List Step) (h' : A.CompOk (p :: cs))
    (S : RShape) :
    (⟨_, Term.subst (VarSymb.shiftSlot ι 0 0)
        (θ.under 0 0 (S.withNec (.boxC A (p :: cs) h')).ty (Ctx.NoSlots.slots (Γ := W)).rf)
        (Subst.ok_under hθ _ _) (Subst.coh_under hθ hc Ctx.NoSlots.slots _ _)
        (RShape.compL V A cs h p h' S).2⟩ :
        Σ a, Term σ (W.insert (.bnd 0) (S.withNec (.boxC A (p :: cs) h')).ty)
          (S.withNec (.boxC A cs h)).ty a) = ⟨_, (RShape.compL W A cs h p h' S).2⟩ := by
  cases S with
  | nec N =>
      exact Term.subst_eta_renAt _ _ _ _ _ _ (Ctx.ref_insert_root V (.bnd 0) _)
        (Ctx.ref_insert_root W (.bnd 0) _) (by rw [Subst.under_at_root])
  | wit N X =>
      exact Term.subst_eta_renAt _ _ _ _ _ _ (Ctx.ref_insert_root V (.bnd 0) _)
        (Ctx.ref_insert_root W (.bnd 0) _) (by rw [Subst.under_at_root])

/-- Substituting a lifted body is lifting the substituted body: the leg's view sends the `□`
    view's addresses as the `□` view does (`Subst.dia_eq_box_mono`). -/
theorem OutLeg.subst_lift {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0) :
    (O : OutLeg Γ) → {T : VarType} → (φ : WFF σ (Γ.boxIn.insert (.bnd 0) T) 1) →
    WFF.subst (VarSymb.shiftSlot ι 0 0)
        ((O.viewSubst θ hθ hc).under 0 0 T (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).rf)
        (Subst.ok_under (O.viewOk θ hθ hc) _ (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).rf)
        (Subst.coh_under (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc) (OutLeg.slotsFrom hΓ O) _
          (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).rf)
        ((OutLeg.slotsFrom hΓ O).insert _) ((OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).insert _)
        (O.lift φ) =
      (O.subst θ hθ hc).lift (WFF.subst (VarSymb.shiftSlot ι 0 0)
        (θ.box.under 0 0 T hΔ.boxIn.rf) (Subst.ok_under (Subst.ok_box hθ) T hΔ.boxIn.rf)
        (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn T hΔ.boxIn.rf)
        (hΓ.boxIn.insert T) (hΔ.boxIn.insert T) φ)
  | .nec, _, _ => rfl
  | .pos y hy, T, φ => by
      have hsy := hΔ.diaIn (ι y)
      have hma : ∀ {Δ₁ Δ₂ : Ctx} (θ' : Subst σ Δ₁) (hle : Δ₁.Le Δ₂) (v : VarSymb),
          θ'.mono hle v = (θ' v).mono hle := fun _ _ _ => rfl
      dsimp only [OutLeg.lift, OutLeg.viewSubst, OutLeg.subst]
      rw [WFF.subst_mono ((Ctx.le_boxIn_diaIn Γ y).insert (.bnd 0) T) _ _ _
          (hΓ.boxIn.insert T) _ _ φ,
        WFF.mono_subst ((Ctx.le_boxIn_diaIn Δ (ι y)).insert (.bnd 0) T) _ _ _ _ _
          (hsy.insert T) φ]
      refine WFF.subst_congr _ _ _ _ _ _ _ _
        (Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_) φ
      intro v U hlp hv
      by_cases hvr : v = .root (.bnd 0)
      · subst hvr
        rw [Subst.under_slot _ _ _ _ _, hma _ _ _,
          Subst.under_slot _ _ _ _ _]
        exact .refl _
      · have hv' : Γ.boxIn v = some U := Ctx.insert_ne_some hv hvr
        have hvr' : Γ.boxIn.ref v = some U := (Ctx.ref_nonproj Γ.boxIn hlp).trans hv'
        rw [show (θ.dia y (ι y)).under 0 0 T hsy.rf v = ((θ.dia y (ι y)) v).mono
              (Ctx.le_insert hsy.rf T) from if_neg hvr,
          hma _ _ _,
          show θ.box.under 0 0 T hΔ.boxIn.rf v = (θ.box v).mono
              (Ctx.le_insert hΔ.boxIn.rf T) from if_neg hvr,
          SubE.mono_mono, ← Subst.at_nonproj (θ.dia y (ι y)) hlp, ← Subst.at_nonproj θ.box hlp,
          Subst.dia_eq_box_mono θ y (ι y) v U hvr', SubE.mono_mono]
        exact .refl _

theorem WFF.bodyRepl_congr {V : Ctx} [V.NoSlots] {A B : VarType} {b₁ b₂ : Ann B}
    {X₁ : Term σ (V.insert (.bnd 0) A) B b₁}
    {X₂ : Term σ (V.insert (.bnd 0) A) B b₂}
    (h : (⟨b₁, X₁⟩ : Σ b, Term σ _ _ b) = ⟨b₂, X₂⟩)
    (Φ : WFF σ (V.insert (.bnd 0) B) 1) :
    WFF.bodyRepl X₁ Φ = WFF.bodyRepl X₂ Φ := by
  cases h
  rfl

theorem WFF.bodySplit_congr {V : Ctx} [V.NoSlots] {A B C : VarType} {b₀ b₀' : Ann A}
    {b₁ b₁' : Ann B} {X₀ : Term σ (V.insert (.bnd 0) C) A b₀}
    {X₀' : Term σ (V.insert (.bnd 0) C) A b₀'}
    {X₁ : Term σ (V.insert (.bnd 0) C) B b₁}
    {X₁' : Term σ (V.insert (.bnd 0) C) B b₁'}
    (h₀ : (⟨b₀, X₀⟩ : Σ b, Term σ _ _ b) = ⟨b₀', X₀'⟩)
    (h₁ : (⟨b₁, X₁⟩ : Σ b, Term σ _ _ b) = ⟨b₁', X₁'⟩)
    (Φ : WFF σ ((V.insert (.bnd 0) A).insert (.bnd 1) B) 2) :
    WFF.bodySplit X₀ X₁ Φ = WFF.bodySplit X₀' X₁' Φ := by
  cases h₀
  cases h₁
  rfl

/-- On the view's addresses the replacing substitution is the identity, weakened. -/
theorem Subst.set_idS_at {V : Ctx} [V.NoSlots] (T : VarType) (e : SubE σ (V.insert (.bnd 0) T)) :
    ∀ w U, V.ref w = some U → ((Subst.idS σ (V.insert (.bnd 0) T)).set (.bnd 0) e).at w =
      (((Subst.idRen (σ := σ) V).at w).mono
        (Ctx.le_insert (Ctx.NoSlots.slots (Γ := V)).rf T)) := by
  intro w U hw
  rw [Subst.at_idRen]
  refine Subst.at_ren_of (Γ := V) (fun v U' _ hv => ?_) w U hw
  have hne : v ≠ .root (.bnd 0) := fun he => by
    subst he
    rw [(Ctx.NoSlots.slots (Γ := V)).root] at hv
    cases hv
  exact Subst.set_ne _ _ hne

/-- ⭐**Replacing the bound item commutes with substitution**: both sides are one substitution — the
    view's addresses go as `θ` sends them, the item to the substituted term. -/
theorem WFF.subst_bodyRepl {ι : VarSymb → VarSymb} {V W : Ctx} [V.NoSlots] [W.NoSlots]
    (θ : Subst σ W) (hθ : Subst.Ok V θ) (hc : Subst.Coh ι V θ) {A B : VarType}
    {b : Ann B} (X : Term σ (V.insert (.bnd 0) A) B b)
    (Φ : WFF σ (V.insert (.bnd 0) B) 1) (_hO : ModalSys.Opt = false := by opt_off) :
    WFF.subst (VarSymb.shiftSlot ι 0 0)
        (θ.under 0 0 A (Ctx.NoSlots.slots (Γ := W)).rf)
        (Subst.ok_under hθ _ _) (Subst.coh_under hθ hc Ctx.NoSlots.slots _ _)
        ((Ctx.NoSlots.slots (Γ := V)).insert _) ((Ctx.NoSlots.slots (Γ := W)).insert _)
        (WFF.bodyRepl X Φ) =
      WFF.bodyRepl (Term.subst (VarSymb.shiftSlot ι 0 0)
          (θ.under 0 0 A (Ctx.NoSlots.slots (Γ := W)).rf)
          (Subst.ok_under hθ _ _) (Subst.coh_under hθ hc Ctx.NoSlots.slots _ _) X)
        (WFF.subst (VarSymb.shiftSlot ι 0 0)
          (θ.under 0 0 B (Ctx.NoSlots.slots (Γ := W)).rf)
          (Subst.ok_under hθ _ _) (Subst.coh_under hθ hc Ctx.NoSlots.slots _ _)
          ((Ctx.NoSlots.slots (Γ := V)).insert _) ((Ctx.NoSlots.slots (Γ := W)).insert _) Φ) := by
  have hW := (Ctx.NoSlots.slots (Γ := W)).rf
  have hrV : V.RootFresh (.bnd 0) := (Ctx.NoSlots.slots (Γ := V)).rootFresh (le_refl 0)
  have hθA := Subst.ok_under (d := 0) hθ A hW
  have hcA := Subst.coh_under hθ hc Ctx.NoSlots.slots A hW
  set X' := Term.subst (VarSymb.shiftSlot ι 0 0) (θ.under 0 0 A hW) hθA hcA X
  have hθ₅ := Subst.ok_set (r := .bnd 0) (T := B) (e := .tm X')
    (hθA.restrict (body_le (V := V) A)) rfl
  have hc₅ := Subst.coh_set (r := .bnd 0) (T := B) (e := .tm X')
    (hθA.restrict (body_le (V := V) A)) (hcA.restrict (body_le (V := V) _)) hrV rfl
  unfold WFF.bodyRepl
  refine (WFF.subst_comp _ _ _ _ _ _ _ hθ₅ hc₅ _ _ _ ?_ Φ).trans
    (WFF.subst_comp _ _ _ _ _ _ _ hθ₅ hc₅ _ _ _ ?_ Φ).symm
  · refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v U hlp hv => ?_
    rw [Subst.comp_apply]
    by_cases hvr : v = .root (.bnd 0)
    · subst hvr
      rw [Subst.set_root, Subst.set_root]
      exact .refl _
    · rw [Subst.set_ne _ _ hvr, Subst.set_ne _ _ hvr,
        show (Subst.idS σ (V.insert (.bnd 0) A) v) = .ren v from rfl, SubE.comp_ren,
        Subst.at_nonproj _ hlp]
      exact .refl _
  · refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v U hlp hv => ?_
    rw [Subst.comp_apply]
    by_cases hvr : v = .root (.bnd 0)
    · subst hvr
      rw [Subst.set_root, Subst.under_slot _ _ _ _ _, SubE.comp_ren]
      change SubE.Sim _ _ ((Subst.idS σ _).set (.bnd 0) (.tm X') (.root (.bnd 0)))
      rw [Subst.set_root]
      exact .refl _
    · have hv' : V v = some U := Ctx.insert_ne_some hv hvr
      rw [Subst.set_ne _ _ hvr,
        show θ.under 0 0 A hW v = (θ v).mono (Ctx.le_insert hW A)
          from if_neg hvr,
        show θ.under 0 0 B hW v = (θ v).mono (Ctx.le_insert hW B)
          from if_neg hvr,
        SubE.comp_mono (Subst.idRen W) Subst.ok_idRen Subst.coh_idRen
          (Ctx.le_insert hW B) (Ctx.le_insert hW A) _ _ _
          (Subst.set_idS_at (V := W) A (.tm X')) (hθ v U hlp hv'),
        SubE.comp_idRen]
      exact .refl _

/-- ⭐**Splitting a paired item commutes with substitution**, likewise. -/
theorem WFF.subst_bodySplit {ι : VarSymb → VarSymb} {V W : Ctx} [V.NoSlots] [W.NoSlots]
    (θ : Subst σ W) (hθ : Subst.Ok V θ) (hc : Subst.Coh ι V θ) {A B C : VarType}
    {b₀ : Ann A} {b₁ : Ann B}
    (X₀ : Term σ (V.insert (.bnd 0) C) A b₀)
    (X₁ : Term σ (V.insert (.bnd 0) C) B b₁)
    (Φ : WFF σ ((V.insert (.bnd 0) A).insert (.bnd 1) B) 2)
    (_hO : ModalSys.Opt = false := by opt_off) :
    WFF.subst (VarSymb.shiftSlot ι 0 0)
        (θ.under 0 0 C (Ctx.NoSlots.slots (Γ := W)).rf)
        (Subst.ok_under hθ _ _) (Subst.coh_under hθ hc Ctx.NoSlots.slots _ _)
        ((Ctx.NoSlots.slots (Γ := V)).insert _) ((Ctx.NoSlots.slots (Γ := W)).insert _)
        (WFF.bodySplit X₀ X₁ Φ) =
      WFF.bodySplit
        (Term.subst (VarSymb.shiftSlot ι 0 0)
          (θ.under 0 0 C (Ctx.NoSlots.slots (Γ := W)).rf)
          (Subst.ok_under hθ _ _) (Subst.coh_under hθ hc Ctx.NoSlots.slots _ _) X₀)
        (Term.subst (VarSymb.shiftSlot ι 0 0)
          (θ.under 0 0 C (Ctx.NoSlots.slots (Γ := W)).rf)
          (Subst.ok_under hθ _ _) (Subst.coh_under hθ hc Ctx.NoSlots.slots _ _) X₁)
        (WFF.subst (VarSymb.shiftSlot (VarSymb.shiftSlot ι 0 0) 1 1)
          ((θ.under 0 0 A (Ctx.NoSlots.slots (Γ := W)).rf).under 1 1 B
            ((Ctx.NoSlots.slots (Γ := W)).insert _).rf)
          (Subst.ok_under (Subst.ok_under hθ _ _) _ _)
          (Subst.coh_under (Subst.ok_under hθ _ _) (Subst.coh_under hθ hc Ctx.NoSlots.slots _ _)
            ((Ctx.NoSlots.slots (Γ := V)).insert _) _ _)
          (((Ctx.NoSlots.slots (Γ := V)).insert _).insert _)
          (((Ctx.NoSlots.slots (Γ := W)).insert _).insert _) Φ) := by
  have hW := (Ctx.NoSlots.slots (Γ := W)).rf
  have hW1 := ((Ctx.NoSlots.slots (Γ := W)).insert A).rf
  have hrV : V.RootFresh (.bnd 0) := (Ctx.NoSlots.slots (Γ := V)).rootFresh (le_refl 0)
  have hrV1 : (V.insert (.bnd 0) A).RootFresh (.bnd 1) :=
    ((Ctx.NoSlots.slots (Γ := V)).insert _).rootFresh (le_refl 1)
  have hθC := Subst.ok_under (d := 0) hθ C hW
  have hcC := Subst.coh_under hθ hc Ctx.NoSlots.slots C hW
  set X₀' := Term.subst (VarSymb.shiftSlot ι 0 0) (θ.under 0 0 C hW) hθC hcC X₀
  set X₁' := Term.subst (VarSymb.shiftSlot ι 0 0) (θ.under 0 0 C hW) hθC hcC X₁
  have h₀ := Subst.ok_set (r := .bnd 0) (T := A) (e := .tm X₀')
    (hθC.restrict (body_le (V := V) C)) rfl
  have c₀ := Subst.coh_set (r := .bnd 0) (T := A) (e := .tm X₀')
    (hθC.restrict (body_le (V := V) C)) (hcC.restrict (body_le (V := V) _)) hrV rfl
  have hθ₅ := Subst.ok_set (r := .bnd 1) (T := B) (e := .tm X₁') h₀ rfl
  have hc₅ := Subst.coh_set (r := .bnd 1) (T := B) (e := .tm X₁') h₀ c₀ hrV1 rfl
  have h10 : (VarSymb.root (.bnd 1)) ≠ .root (.bnd 0) := by simp
  unfold WFF.bodySplit
  refine (WFF.subst_comp _ _ _ _ _ _ _ hθ₅ hc₅ _ _ _ ?_ Φ).trans
    (WFF.subst_comp _ _ _ _ _ _ _ hθ₅ hc₅ _ _ _ ?_ Φ).symm
  · refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v U hlp hv => ?_
    rw [Subst.comp_apply]
    by_cases hv1 : v = .root (.bnd 1)
    · subst hv1
      rw [Subst.set_root, Subst.set_root]
      exact .refl _
    · by_cases hv0 : v = .root (.bnd 0)
      · subst hv0
        rw [Subst.set_ne _ _ hv1, Subst.set_ne _ _ hv1, Subst.set_root, Subst.set_root]
        exact .refl _
      · rw [Subst.set_ne _ _ hv1, Subst.set_ne _ _ hv1, Subst.set_ne _ _ hv0,
          Subst.set_ne _ _ hv0,
          show (Subst.idS σ (V.insert (.bnd 0) C) v) = .ren v from rfl, SubE.comp_ren,
          Subst.at_nonproj _ hlp]
        exact .refl _
  · refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v U hlp hv => ?_
    rw [Subst.comp_apply]
    by_cases hv1 : v = .root (.bnd 1)
    · subst hv1
      rw [Subst.set_root, Subst.under_slot _ _ _ _ _, SubE.comp_ren]
      change SubE.Sim _ _ ((((Subst.idS σ _).set (.bnd 0) (.tm X₀')).set (.bnd 1) (.tm X₁'))
        (.root (.bnd 1)))
      rw [Subst.set_root]
      exact .refl _
    · by_cases hv0 : v = .root (.bnd 0)
      · subst hv0
        rw [Subst.set_ne _ _ hv1, Subst.set_root,
          show (θ.under 0 0 A hW).under 1 1 B hW1 (.root (.bnd 0)) =
            ((θ.under 0 0 A hW) (.root (.bnd 0))).mono
              (Ctx.le_insert hW1 B) from if_neg (t := SubE.ren (.root (.bnd 1))) hv1,
          Subst.under_slot _ _ _ _ _]
        change SubE.Sim _ _ ((((Subst.idS σ _).set (.bnd 0) (.tm X₀')).set (.bnd 1) (.tm X₁')).at
          (.root (.bnd 0)))
        change SubE.Sim _ _ ((((Subst.idS σ _).set (.bnd 0) (.tm X₀')).set (.bnd 1) (.tm X₁'))
          (.root (.bnd 0)))
        rw [Subst.set_ne _ _ (Ne.symm h10), Subst.set_root]
        exact .refl _
      · have hv' : V v = some U := Ctx.insert_ne_some (Ctx.insert_ne_some hv hv1) hv0
        rw [Subst.set_ne _ _ hv1, Subst.set_ne _ _ hv0,
          show θ.under 0 0 C hW v = (θ v).mono (Ctx.le_insert hW C)
            from if_neg hv0,
          show (θ.under 0 0 A hW).under 1 1 B hW1 v =
            ((θ.under 0 0 A hW) v).mono (Ctx.le_insert hW1 B)
            from if_neg hv1,
          show θ.under 0 0 A hW v = (θ v).mono (Ctx.le_insert hW A)
            from if_neg hv0, SubE.mono_mono,
          SubE.comp_mono (Subst.idRen W) Subst.ok_idRen Subst.coh_idRen
            ((Ctx.le_insert hW A).trans (Ctx.le_insert hW1 B))
            (Ctx.le_insert hW C) _ _ _ ?_ (hθ v U hlp hv'),
          SubE.comp_idRen]
        · exact .refl _
        · intro w T hw
          rw [Subst.at_idRen]
          refine Subst.at_ren_of (Γ := W) (fun x U' _ hx => ?_) w T hw
          have hne0 : x ≠ .root (.bnd 0) := fun he => by
            subst he
            rw [hW.root] at hx
            cases hx
          have hne1 : x ≠ .root (.bnd 1) := fun he => by
            subst he
            rw [(Ctx.NoSlots.slots (Γ := W)).rootFresh (n := 1) (Nat.zero_le 1) (.root (.bnd 1))
              rfl] at hx
            cases hx
          exact (Subst.set_ne _ _ hne1).trans (Subst.set_ne _ _ hne0)

/-- ⭐**A body weakened past a fresh eigenvariable**, substituted with the eigenvariable renamed:
    the weakening of the substituted body.  Read off `WFF.subst_weaken_renameTm` at `□∃d. Φ`. -/
theorem WFF.subst_body_renameTm {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u')) (T : VarType)
    {C : VarType} (Ψ : WFF σ (Γ.boxIn.insert (.bnd 0) C) 1) :
    WFF.subst (VarSymb.shiftSlot (Subst.renameTmIdx σ ι u u' T hu'.rf) 0 0)
        ((θ.renameTm u u' T hu'.rf).box.under 0 0 C
          (hΔ.insertFree u' T).boxIn.rf)
        (Subst.ok_under (Subst.ok_box (Subst.ok_renameTm hθ T hu'.rf)) _ _)
        (Subst.coh_under (Subst.ok_box (Subst.ok_renameTm hθ T hu'.rf))
          (Subst.coh_box (Subst.ok_renameTm hθ T hu'.rf)
            (Subst.coh_renameTm hθ hc hu T hu'.rf)) (hΓ.insertFree u T).boxIn _ _)
        ((hΓ.insertFree u T).boxIn.insert _) ((hΔ.insertFree u' T).boxIn.insert _)
        (WFF.mono ((Ctx.le_insert hu.rf T).boxIn.insert (.bnd 0) _) Ψ) =
      WFF.mono ((Ctx.le_insert hu'.rf T).boxIn.insert (.bnd 0) _)
        (WFF.subst (VarSymb.shiftSlot ι 0 0) (θ.box.under 0 0 C hΔ.boxIn.rf)
          (Subst.ok_under (Subst.ok_box hθ) _ _)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ _)
          (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) Ψ) := by
  have h := WFF.subst_weaken_renameTm θ hθ hc hΓ hΔ hu hu' T (WFF.box (WFF.ex C Ψ))
  injection h with _ _ h₁
  simp only [WFF.mono, WFF.subst] at h₁
  injection h₁ with _ _ _ h₂

/-- How a substitution acts on a returning possibility's body: through the `□` view, under the
    slot. -/
abbrev WFF.bodySubst {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0) {T : VarType}
    (Φ : WFF σ (Γ.boxIn.insert (.bnd 0) T) 1) : WFF σ (Δ.boxIn.insert (.bnd 0) T) 1 :=
  WFF.subst (VarSymb.shiftSlot ι 0 0) (θ.box.under 0 0 T hΔ.boxIn.rf)
    (Subst.ok_under (Subst.ok_box hθ) T hΔ.boxIn.rf)
    (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn T hΔ.boxIn.rf)
    (hΓ.boxIn.insert T) (hΔ.boxIn.insert T) Φ

/-- How a substitution acts on a returning possibility's body along a leg: through the leg's
    view, under the slot. -/
abbrev OutLeg.bodySubst {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0) (O : OutLeg Γ)
    {T : VarType} (Φ : WFF σ (O.view.insert (.bnd 0) T) 1) :
    WFF σ ((O.subst θ hθ hc).view.insert (.bnd 0) T) 1 :=
  WFF.subst (VarSymb.shiftSlot ι 0 0)
    ((O.viewSubst θ hθ hc).under 0 0 T (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).rf)
    (Subst.ok_under (O.viewOk θ hθ hc) T (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).rf)
    (Subst.coh_under (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc) (OutLeg.slotsFrom hΓ O) T
      (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).rf)
    ((OutLeg.slotsFrom hΓ O).insert T) ((OutLeg.slotsFrom hΔ (O.subst θ hθ hc)).insert T) Φ

/-- ⭐**U with objects under a substitution.** -/
theorem WFF.subst_fiveRefl {σ : Signature} {T : VarType} {ι : VarSymb → VarSymb} {Γ Δ : Ctx}
    [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) (hF : ModalSys.Four = true) (hT : T.tup = true) (O : OutLeg Γ)
    (φ : WFF σ (O.view.insert (.bnd 0) T) 1) (_hOff : ModalSys.Opt = false := by opt_off) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.fiveRefl hF hT O φ) =
      WFF.fiveRefl hF hT (O.subst θ hθ hc) (OutLeg.bodySubst θ hθ hc hΓ hΔ O φ) := by
  cases O with
  | nec =>
      exact congrArg (fun χ => WFF.box (.all T (.imp (.box χ) _)))
        (WFF.subst_loopHat_under hF hT θ hθ hc hΓ hΔ φ)
  | pos x hx =>
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hy : ∃ X, Δ.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      obtain ⟨X, hX⟩ := id hx
      have hk₂ : ι (.step x .keep) = .step (ι x) .keep := Subst.coh_keep_dia hθ hc hX
      have hθy := Subst.ok_dia hθ hx hw
      have hcy := Subst.coh_dia hθ hc hx
      have hsy := hΔ.diaIn (ι x)
      have hO := Subst.ok_under (d := 0) hθy T hsy.rf
      have hC := Subst.coh_under hθy hcy (hΓ.diaIn x) T hsy.rf
      have hne : (VarSymb.step x .keep).rt ≠ .bnd 0 :=
        Ctx.ref_rt_ne ((Ctx.NoSlots.slots (Γ := Γ.boxIn)).rootFresh (le_refl 0))
          (Ctx.ref_keep_of' hF hX rfl)
      have hk₁ : VarSymb.shiftSlot ι 0 0 (.step x .keep) = .step (ι x) .keep :=
        (if_neg hne).trans hk₂
      have hkI := Ctx.exists_keep_body hF hx T
      have hkI' : ∃ Y, ((Δ.diaIn (ι x)).insert (.bnd 0) T).ref (.step (ι x) .keep) =
          some (.VTypeDia Y) := Ctx.exists_keep_body hF hy T
      have hwk : (((θ.dia x (ι x)).under 0 0 T hsy.rf).at (.step x .keep)).idxAlong [] =
          .step (ι x) .keep :=
        hkI.elim fun _ hY => (hC _ _ hY [] (by up_free)).trans hk₁
      have hθk := Subst.ok_dia hO hkI hwk
      have hck : Subst.Coh (VarSymb.shiftSlot ι 0 0)
          (((Γ.diaIn x).insert (.bnd 0) T).diaIn (.step x .keep))
          (((θ.dia x (ι x)).under 0 0 T hsy.rf).dia (.step x .keep) (.step (ι x) .keep)) :=
        hk₁ ▸ Subst.coh_dia hO hC hkI
      refine congrArg WFF.neg ((WFF.subst_dia θ hθ hc hΓ hΔ hx (ι x) rfl hy hθy hcy hsy _).trans
        (congrArg (WFF.dia _ _) ?_))
      refine congrArg (fun χ => WFF.neg (.all T (.imp χ _))) ?_
      exact congrArg WFF.neg ((WFF.subst_dia _ hO hC ((hΓ.diaIn x).insert T) (hsy.insert T) hkI _
        hk₁ hkI' hθk hck ((hsy.insert T).diaIn _) _).trans
        (congrArg (fun χ => WFF.dia _ hkI' (WFF.neg χ))
          (WFF.subst_loopHatX_under hF hT θ hθ hc hΓ hΔ hx φ hθk hck hO hC)))

/-- Substituting a body along `◇_x` given by a hole formula: the content's view term goes as
    `x`'s view sends it, the hole formula as the `□` view does. -/
theorem WFF.subst_viewBody {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (hy : ∃ X, Δ.ref (ι x) = some (.VTypeDia X)) {X T : VarType} {a : Ann X}
    (bd : Term σ (Γ.diaIn x) X a) (χ : WFF σ (Γ.boxIn.insert (.bnd 0) (.VTypeProd X T)) 1)
    (_hO : ModalSys.Opt = false := by opt_off) :
    OutLeg.bodySubst θ hθ hc hΓ hΔ (.pos x hx) (WFF.viewBody hx bd χ) =
      WFF.viewBody hy (Term.subst ι (θ.dia x (ι x))
          (Subst.ok_dia hθ hx (hx.elim fun _ hX => hc x _ hX [] (by up_free)))
              (Subst.coh_dia hθ hc hx) bd)
        (WFF.bodySubst θ hθ hc hΓ hΔ χ) := by
  have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
  refine (WFF.subst_bodyRepl (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
    _ _).trans ?_
  refine (WFF.bodyRepl_congr (sig_pair (Term.subst_under_mono (θ.dia x (ι x))
      (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) (hΓ.diaIn x) (hΔ.diaIn (ι x)) T bd)
    (Term.subst_eta_renAt _ _ _ _ _ _ (Ctx.ref_insert_root (Γ.diaIn x) (.bnd 0) _)
      (Ctx.ref_insert_root (Δ.diaIn (ι x)) (.bnd 0) _) (by rw [Subst.under_at_root]))) _).trans ?_
  exact congrArg _ (OutLeg.subst_lift θ hθ hc hΓ hΔ (.pos x hx) χ)

/-- ⭐Substituting the returning possibility that a fresh-value rule hands its subproof: the leg
    and the body are weakened past the fresh root, so they go as the old substitution sends them;
    only the value is new.  Along a witness the witness goes to `ι y` (the fresh root is not its
    root). -/
theorem OutLeg.subst_retS_renameTm {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u')) (T : VarType)
    (hS : ModalSys.BStrong = true) (O : OutLeg Γ) (S : RShape)
    (Φ : WFF σ (O.view.insert (.bnd 0) S.ty) 1) {a a' : Ann S.flat}
    (s : Term σ (Γ.insert (.free u) T) S.flat a)
    (s' : Term σ (Δ.insert (.free u') T) S.flat a')
    (hs : (⟨_, Term.subst (Subst.renameTmIdx σ ι u u' T hu'.rf) (θ.renameTm u u' T hu'.rf)
        (Subst.ok_renameTm hθ T hu'.rf) (Subst.coh_renameTm hθ hc hu T hu'.rf) s⟩ :
        Σ b, Term σ (Δ.insert (.free u') T) S.flat b) = ⟨_, s'⟩) :
    WFF.subst (Subst.renameTmIdx σ ι u u' T hu'.rf) (θ.renameTm u u' T hu'.rf)
        (Subst.ok_renameTm hθ T hu'.rf) (Subst.coh_renameTm hθ hc hu T hu'.rf)
        (hΓ.insertFree u T) (hΔ.insertFree u' T)
        ((O.mono (Ctx.le_insert hu.rf T)).retS hS S s
          (WFF.mono ((O.le_view_mono (Ctx.le_insert hu.rf T)).insert (.bnd 0) _) Φ)) =
      ((O.subst θ hθ hc).mono (Ctx.le_insert hu'.rf T)).retS hS S s'
        (WFF.mono (((O.subst θ hθ hc).le_view_mono (Ctx.le_insert hu'.rf T)).insert (.bnd 0) _)
          (OutLeg.bodySubst θ hθ hc hΓ hΔ O Φ)) := by
  cases O with
  | nec => exact WFF.retS_congr hS S hs (WFF.subst_body_renameTm θ hθ hc hΓ hΔ hu hu' T Φ)
  | pos y hy =>
      have hle := Ctx.le_insert hu.rf T
      have hle' := Ctx.le_insert hu'.rf T
      have hΔ' := hΔ.insertFree u' T
      have okr := Subst.ok_renameTm (u := u) hθ T hu'.rf
      have cohr := Subst.coh_renameTm hθ hc hu T hu'.rf
      have hyΓ : ∃ Y, (Γ.insert (.free u) T).ref y = some (.VTypeDia Y) :=
        hy.imp fun _ h => hle.ref h
      have hιr : Subst.renameTmIdx σ ι u u' T hu'.rf y = ι y := by
        obtain ⟨Y, h⟩ := hy
        exact if_neg (Ctx.RootFresh.rt_ne hu h)
      have hwr : ((θ.renameTm u u' T hu'.rf).at y).idxAlong [] = ι y :=
        hyΓ.elim fun _ h => (cohr y _ h [] (by up_free)).trans hιr
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ h => hc y _ h [] (by up_free)
      have hwm : ((θ.mono hle').at y).idxAlong [] = ι y :=
        hy.elim fun _ h => Subst.coh_mono hc hle' y _ h [] (by up_free)
      have hr0 := (hΔ.diaIn (ι y)).rf
      have hr1 := (hΔ'.diaIn (ι y)).rf
      have key : ∀ (z : VarSymb) (_hz : Subst.renameTmIdx σ ι u u' T hu'.rf y = z)
          (P : ∃ Y, (Δ.insert (.free u') T).ref z = some (.VTypeDia Y))
          (hz' : ((Δ.insert (.free u') T).diaIn z).SlotsFrom 0)
          (p : Subst.Ok (((Γ.insert (.free u) T).diaIn y).insert (.bnd 0) S.ty)
            (((θ.renameTm u u' T hu'.rf).dia y z).under 0 0 _ hz'.rf))
          (q : Subst.Coh (VarSymb.shiftSlot (Subst.renameTmIdx σ ι u u' T hu'.rf) 0 0)
            (((Γ.insert (.free u) T).diaIn y).insert (.bnd 0) S.ty)
            (((θ.renameTm u u' T hu'.rf).dia y z).under 0 0 _ hz'.rf)),
          WFF.subst (Subst.renameTmIdx σ ι u u' T hu'.rf) (θ.renameTm u u' T hu'.rf) okr cohr
              (hΓ.insertFree u T) hΔ'
              (WFF.retxS hS y hyΓ S s (WFF.mono ((hle.diaIn y).insert (.bnd 0) _) Φ)) =
            WFF.retxS hS z P S (Term.subst _ _ okr cohr s)
              (WFF.subst (VarSymb.shiftSlot (Subst.renameTmIdx σ ι u u' T hu'.rf) 0 0)
                (((θ.renameTm u u' T hu'.rf).dia y z).under 0 0 _ hz'.rf) p q
                (((hΓ.insertFree u T).diaIn y).insert _) (hz'.insert _)
                (WFF.mono ((hle.diaIn y).insert (.bnd 0) _) Φ)) := by
        intro z hz P hz' p q
        subst hz
        rfl
      have okd := Subst.ok_dia okr hyΓ hwr
      have cohd : Subst.Coh (Subst.renameTmIdx σ ι u u' T hu'.rf) ((Γ.insert (.free u) T).diaIn y)
          ((θ.renameTm u u' T hu'.rf).dia y (ι y)) := hιr ▸ Subst.coh_dia okr cohr hyΓ
      refine (key (ι y) hιr _ (hΔ'.diaIn (ι y)) (Subst.ok_under okd _ hr1)
        (Subst.coh_under okd cohd ((hΓ.insertFree u T).diaIn y) _ hr1)).trans
        (WFF.retxS_congr hS _ _ S hs ?_)
      have okm := Subst.ok_dia (Subst.ok_mono hθ hle') hy hwm
      have cohm := Subst.coh_dia (Subst.ok_mono hθ hle') (Subst.coh_mono hc hle') hy
      have ok0 := Subst.ok_dia hθ hy hw
      have coh0 := Subst.coh_dia hθ hc hy
      have ok3 := Subst.ok_mono ok0 (hle'.diaIn (ι y))
      have coh3 := Subst.coh_mono coh0 (hle'.diaIn (ι y))
      rw [WFF.subst_mono ((hle.diaIn y).insert (.bnd 0) _) _ _ _ ((hΓ.diaIn y).insert _) _ _ Φ]
      refine (WFF.subst_congr _ (((θ.mono hle').dia y (ι y)).under 0 0 _ hr1) _
        (Subst.ok_under okm _ hr1) _ (Subst.coh_under okm cohm (hΓ.diaIn y) _ hr1) _ _
        (Subst.sim_under (Subst.sim_dia (Subst.sim_renameTm_mono hu T hu'.rf) hwr) _ hr1)
        Φ).trans ?_
      refine (WFF.subst_congr (((θ.dia y (ι y)).mono (hle'.diaIn (ι y))).under 0 0 _ hr1) _
        (Subst.ok_under ok3 _ hr1) _ (Subst.coh_under ok3 coh3 (hΓ.diaIn y) _ hr1) _ _ _
        (Subst.sim_under (Subst.sim_dia_mono θ hle' y (ι y)) _ hr1) Φ).symm.trans ?_
      refine (WFF.subst_congr (((θ.dia y (ι y)).under 0 0 _ hr0).mono
          ((hle'.diaIn (ι y)).insert _ _)) _
        (Subst.ok_mono (Subst.ok_under ok0 _ hr0) _) _
        (Subst.coh_mono (Subst.coh_under ok0 coh0 (hΓ.diaIn y) _ hr0) _) _ _ _
        (Subst.sim_under_mono (θ.dia y (ι y)) (hle'.diaIn (ι y)) _ hr0 hr1) Φ).symm.trans ?_
      exact (WFF.mono_subst ((hle'.diaIn (ι y)).insert _ _) _ (Subst.ok_under ok0 _ hr0)
        (Subst.coh_under ok0 coh0 (hΓ.diaIn y) _ hr0) ((hΓ.diaIn y).insert _)
        ((hΔ.diaIn (ι y)).insert _) ((hΔ'.diaIn (ι y)).insert _) Φ).symm

/-- A body weakened past a fresh variable, substituted with the variable renamed: the weakening
    of the substituted body (`WFF.subst_body_renameTm` for `Subst.rename`). -/
theorem WFF.subst_body_rename {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u')) (T : VarType)
    {C : VarType} (Ψ : WFF σ (Γ.boxIn.insert (.bnd 0) C) 1) :
    WFF.subst (VarSymb.shiftSlot (VarSymb.renameIdx ι u u') 0 0)
        ((θ.rename u u' T hu'.rf).box.under 0 0 C
          (hΔ.insertFree u' T).boxIn.rf)
        (Subst.ok_under (Subst.ok_box (Subst.ok_rename hθ T hu'.rf)) _ _)
        (Subst.coh_under (Subst.ok_box (Subst.ok_rename hθ T hu'.rf))
          (Subst.coh_box (Subst.ok_rename hθ T hu'.rf)
            (Subst.coh_rename hθ hc hu T hu'.rf)) (hΓ.insertFree u T).boxIn _ _)
        ((hΓ.insertFree u T).boxIn.insert _) ((hΔ.insertFree u' T).boxIn.insert _)
        (WFF.mono ((Ctx.le_insert hu.rf T).boxIn.insert (.bnd 0) _) Ψ) =
      WFF.mono ((Ctx.le_insert hu'.rf T).boxIn.insert (.bnd 0) _)
        (WFF.bodySubst θ hθ hc hΓ hΔ Ψ) := by
  have h := WFF.subst_weaken_rename θ hθ hc hΓ hΔ hu hu' T (WFF.box (WFF.ex C Ψ))
  injection h with _ _ h₁
  simp only [WFF.mono, WFF.subst] at h₁
  injection h₁ with _ _ _ h₂

/-- The renamed fresh variable, kept, goes to the new one kept. -/
theorem Subst.rename_box_keep (θ : Subst σ Δ) (u u' : ℕ) (T : VarType)
    (h : Δ.RootFresh (.free u')) :
    (θ.rename u u' T h).box.at (.step (.root (.free u)) .keep) =
      .ren (.step (.root (.free u')) .keep) := by
  rw [Subst.at_nonproj _ rfl]
  change (θ.rename u u' T h (.root (.free u))).keepE = _
  rw [Subst.rename_root]
  rfl

/-- ⭐**Substituting `keep_lift`'s hypothesis**: the leg and the body go as the old substitution
    sends them, and the fresh variable kept goes to the new one kept.  Along a witness the witness
    goes to `ι y`, as in `OutLeg.subst_retS_renameTm`. -/
theorem WFF.subst_liftRead_rename {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots] [Δ.NoSlots]
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u'))
    (hF : ModalSys.Four = true) {T : VarType} (hl : T.liftable = true) (O : OutLeg Γ)
    (φ : WFF σ (O.view.insert (.bnd 0) T) 1) :
    WFF.subst (VarSymb.renameIdx ι u u') (θ.rename u u' T hu'.rf) (Subst.ok_rename hθ T hu'.rf)
        (Subst.coh_rename hθ hc hu T hu'.rf) (hΓ.insertFree u T) (hΔ.insertFree u' T)
        (WFF.liftRead hF hl O hu φ) =
      WFF.liftRead hF hl (O.subst θ hθ hc) hu' (OutLeg.bodySubst θ hθ hc hΓ hΔ O φ) := by
  have hle := Ctx.le_insert hu.rf T
  have hle' := Ctx.le_insert hu'.rf T
  have hΔ' := hΔ.insertFree u' T
  have okr := Subst.ok_rename (u := u) hθ T hu'.rf
  have cohr := Subst.coh_rename hθ hc hu T hu'.rf
  cases O with
  | nec =>
      refine congrArg (fun χ : WFF σ (Δ.insert (.free u') T).boxIn 0 => (WFF.box χ.neg).neg) ?_
      refine (WFF.subst_instantiate _ (Subst.ok_box okr) (Subst.coh_box okr cohr)
        (hΓ.insertFree u T).boxIn hΔ'.boxIn _ _).trans ?_
      refine (WFF.instantiate_congr_sig _ (Term.subst_eta_renAt _ _ _ T _ _ _
        (Ctx.ref_keep_of' hF (Ctx.ref_insert_root Δ (.free u') T) (VarType.keepable_of_liftable hl))
        (Subst.rename_box_keep θ u u' T hu'.rf)) _).trans ?_
      exact congrArg _ (WFF.subst_body_rename θ hθ hc hΓ hΔ hu hu' T φ)
  | pos y hy =>
      have hyΓ : ∃ Y, (Γ.insert (.free u) T).ref y = some (.VTypeDia Y) :=
        hy.imp fun _ h => hle.ref h
      have hιr : VarSymb.renameIdx ι u u' y = ι y := by
        obtain ⟨Y, h⟩ := hy
        exact if_neg (Ctx.RootFresh.rt_ne hu h)
      have hwr : ((θ.rename u u' T hu'.rf).at y).idxAlong [] = ι y :=
        hyΓ.elim fun _ h => (cohr y _ h [] (by up_free)).trans hιr
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ h => hc y _ h [] (by up_free)
      have hwm : ((θ.mono hle').at y).idxAlong [] = ι y :=
        hy.elim fun _ h => Subst.coh_mono hc hle' y _ h [] (by up_free)
      have hr0 := (hΔ.diaIn (ι y)).rf
      have hr1 := (hΔ'.diaIn (ι y)).rf
      have key : ∀ (z : VarSymb) (_hz : VarSymb.renameIdx ι u u' y = z)
          (P : ∃ Y, (Δ.insert (.free u') T).ref z = some (.VTypeDia Y))
          (hz' : ((Δ.insert (.free u') T).diaIn z).SlotsFrom 0)
          (p : Subst.Ok ((Γ.insert (.free u) T).diaIn y) ((θ.rename u u' T hu'.rf).dia y z))
          (q : Subst.Coh (VarSymb.renameIdx ι u u') ((Γ.insert (.free u) T).diaIn y)
            ((θ.rename u u' T hu'.rf).dia y z))
          (ψ : WFF σ ((Γ.insert (.free u) T).diaIn y) 0),
          WFF.subst (VarSymb.renameIdx ι u u') (θ.rename u u' T hu'.rf) okr cohr
              (hΓ.insertFree u T) hΔ' (WFF.dia y hyΓ ψ) =
            WFF.dia z P (WFF.subst (VarSymb.renameIdx ι u u') ((θ.rename u u' T hu'.rf).dia y z)
              p q ((hΓ.insertFree u T).diaIn y) hz' ψ) := by
        intro z hz P hz' p q ψ
        subst hz
        rfl
      have okd := Subst.ok_dia okr hyΓ hwr
      have cohd : Subst.Coh (VarSymb.renameIdx ι u u') ((Γ.insert (.free u) T).diaIn y)
          ((θ.rename u u' T hu'.rf).dia y (ι y)) := hιr ▸ Subst.coh_dia okr cohr hyΓ
      refine (key (ι y) hιr _ (hΔ'.diaIn (ι y)) okd cohd _).trans (congrArg (WFF.dia _ _) ?_)
      refine (WFF.subst_instantiate _ okd cohd ((hΓ.insertFree u T).diaIn y)
        (hΔ'.diaIn (ι y)) _ _).trans ?_
      have hat : ((θ.rename u u' T hu'.rf).dia y (ι y)).at (.step (.root (.free u)) .keep) =
          .ren (.step (.root (.free u')) .keep) := by
        rw [Subst.dia_eq_box_mono _ y (ι y) _ T (Ctx.ref_keep_of' hF
          (Ctx.ref_insert_root Γ (.free u) T) (VarType.keepable_of_liftable hl)),
          Subst.rename_box_keep]
        rfl
      refine (WFF.instantiate_congr_sig _ (Term.subst_eta_renAt _ _ _ T _ _ _
        ((Ctx.le_boxIn_diaIn _ _).ref (Ctx.ref_keep_of' hF (Ctx.ref_insert_root Δ (.free u') T)
          (VarType.keepable_of_liftable hl))) hat) _).trans
        (congrArg _ ?_)
      have okm := Subst.ok_dia (Subst.ok_mono hθ hle') hy hwm
      have cohm := Subst.coh_dia (Subst.ok_mono hθ hle') (Subst.coh_mono hc hle') hy
      have ok0 := Subst.ok_dia hθ hy hw
      have coh0 := Subst.coh_dia hθ hc hy
      have ok3 := Subst.ok_mono ok0 (hle'.diaIn (ι y))
      have coh3 := Subst.coh_mono coh0 (hle'.diaIn (ι y))
      rw [WFF.subst_mono ((hle.diaIn y).insert (.bnd 0) _) _ _ _ ((hΓ.diaIn y).insert _) _ _ φ]
      refine (WFF.subst_congr _ (((θ.mono hle').dia y (ι y)).under 0 0 _ hr1) _
        (Subst.ok_under okm _ hr1) _ (Subst.coh_under okm cohm (hΓ.diaIn y) _ hr1) _ _
        (Subst.sim_under (Subst.sim_dia (Subst.sim_rename_mono hu T hu'.rf) hwr) _ hr1)
        φ).trans ?_
      refine (WFF.subst_congr (((θ.dia y (ι y)).mono (hle'.diaIn (ι y))).under 0 0 _ hr1) _
        (Subst.ok_under ok3 _ hr1) _ (Subst.coh_under ok3 coh3 (hΓ.diaIn y) _ hr1) _ _ _
        (Subst.sim_under (Subst.sim_dia_mono θ hle' y (ι y)) _ hr1) φ).symm.trans ?_
      refine (WFF.subst_congr (((θ.dia y (ι y)).under 0 0 _ hr0).mono
          ((hle'.diaIn (ι y)).insert _ _)) _
        (Subst.ok_mono (Subst.ok_under ok0 _ hr0) _) _
        (Subst.coh_mono (Subst.coh_under ok0 coh0 (hΓ.diaIn y) _ hr0) _) _ _ _
        (Subst.sim_under_mono (θ.dia y (ι y)) (hle'.diaIn (ι y)) _ hr0 hr1) φ).symm.trans ?_
      exact (WFF.mono_subst ((hle'.diaIn (ι y)).insert _ _) _ (Subst.ok_under ok0 _ hr0)
        (Subst.coh_under ok0 coh0 (hΓ.diaIn y) _ hr0) ((hΓ.diaIn y).insert _)
        ((hΔ.diaIn (ι y)).insert _) ((hΔ'.diaIn (ι y)).insert _) φ).symm

/-- ⭐Substituting the returning possibility that a fresh-value rule hands its subproof: the leg
    and the body are weakened past the fresh root, so they go as the old substitution sends them;
    only the value is new.  Along a witness the witness goes to `ι y` (the fresh root is not its
    root). -/
theorem OutLeg.subst_ret_renameTm {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u')) (T : VarType)
    (hS : ModalSys.BStrong = true) (O : OutLeg Γ) {A : VarType}
    (Φ : WFF σ (O.view.insert (.bnd 0) (.VTypeBox A)) 1) {a a' : Ann A}
    (s : Term σ (Γ.insert (.free u) T) A a) (s' : Term σ (Δ.insert (.free u') T) A a')
    (hs : (⟨_, Term.subst (Subst.renameTmIdx σ ι u u' T hu'.rf) (θ.renameTm u u' T hu'.rf)
        (Subst.ok_renameTm hθ T hu'.rf) (Subst.coh_renameTm hθ hc hu T hu'.rf) s⟩ :
        Σ b, Term σ (Δ.insert (.free u') T) A b) = ⟨_, s'⟩) :
    WFF.subst (Subst.renameTmIdx σ ι u u' T hu'.rf) (θ.renameTm u u' T hu'.rf)
        (Subst.ok_renameTm hθ T hu'.rf) (Subst.coh_renameTm hθ hc hu T hu'.rf)
        (hΓ.insertFree u T) (hΔ.insertFree u' T)
        ((O.mono (Ctx.le_insert hu.rf T)).ret hS s
          (WFF.mono ((O.le_view_mono (Ctx.le_insert hu.rf T)).insert (.bnd 0) _) Φ)) =
      ((O.subst θ hθ hc).mono (Ctx.le_insert hu'.rf T)).ret hS s'
        (WFF.mono (((O.subst θ hθ hc).le_view_mono (Ctx.le_insert hu'.rf T)).insert (.bnd 0) _)
          (OutLeg.bodySubst θ hθ hc hΓ hΔ O Φ)) :=
  OutLeg.subst_retS_renameTm θ hθ hc hΓ hΔ hu hu' T hS O (.box A) Φ s s' hs

theorem Term.holeAt_congr_sig {Γ : Ctx} {A : VarType} {a₁ a₂ : Ann A} {t₁ : Term σ Γ A a₁}
    {t₂ : Term σ Γ A a₂} (h : (⟨a₁, t₁⟩ : Σ b, Term σ Γ A b) = ⟨a₂, t₂⟩) {B : VarType}
    {b : Ann B} (s : Term σ (Ctx.empty.insert (.bnd 0) A) B b) :
    (⟨_, Term.holeAt t₁ s⟩ : Σ c, Term σ Γ B c) = ⟨_, Term.holeAt t₂ s⟩ := by
  cases h
  rfl

/-- Substituting `back_ret`'s body: the slot is fixed and the carrier's term goes as the leg's `□`
    view does. -/
theorem OutLeg.subst_backRetBody {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) (O : OutLeg Γ) {A : VarType} (hA : A.diaFree = true) {a₀ : Ann A}
    (bd : Term σ O.view.boxIn A a₀) :
    OutLeg.bodySubst θ hθ hc hΓ hΔ O (WFF.backRetBody (OutLeg.slotsFrom hΓ O) hA bd) =
      WFF.backRetBody (OutLeg.slotsFrom hΔ (O.subst θ hθ hc)) hA
        (Term.subst ι (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
          (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) bd) := by
  unfold OutLeg.bodySubst WFF.backRetBody
  rw [WFF.subst_eqRec_gen]
  refine eqRec_congr ?_ ?_
  · exact Term.subst_eta_renAt _ _ _ _ _ _ _ _ (Subst.under_at_slot _ 0 0 _ _)
  · refine (sig_subst _ _ _ (Term.sigma_castAnn (A := .VTypeBox A) hA _).symm).trans ?_
    refine (Term.subst_under_mono (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)
      (OutLeg.slotsFrom hΓ O) (OutLeg.slotsFrom hΔ _) _ (Term.boxtm bd)).trans ?_
    exact Term.sigma_castAnn (A := .VTypeBox A) hA _

/-- Substituting `back_ret`'s conclusion, the fresh value equal to `t`. -/
theorem WFF.subst_backRet_eq {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u'))
    {A : VarType} (hA : A.diaFree = true) {a : Ann A} (t : Term σ Γ A a) :
    WFF.subst (Subst.renameTmIdx σ ι u u' A hu'.rf) (θ.renameTm u u' A hu'.rf)
        (Subst.ok_renameTm hθ A hu'.rf) (Subst.coh_renameTm hθ hc hu A hu'.rf)
        (hΓ.insertFree u A) (hΔ.insertFree u' A)
        (eqRec A (Term.eta (.root (.free u)) A (Ctx.ref_insert_root Γ (.free u) A))
          (Term.castAnn hA (Term.weaken hu.rf A t))) =
      eqRec A (Term.eta (.root (.free u')) A (Ctx.ref_insert_root Δ (.free u') A))
        (Term.castAnn hA (Term.weaken hu'.rf A (Term.subst ι θ hθ hc t))) := by
  rw [WFF.subst_eqRec_gen]
  refine eqRec_congr (Term.subst_eta_tm _ _ _ A (.root (.free u))
    (Ctx.ref_insert_root Γ (.free u) A) _ (Subst.at_renameTm_root θ u u' A hu'.rf)) ?_
  refine (sig_subst _ _ _ (Term.sigma_castAnn hA _).symm).trans ?_
  exact (Term.subst_mono_renameTm_sigma θ hθ hc hu hu' A t).trans (Term.sigma_castAnn hA _)

/-! ## (N) under substitution (docs §12.68) -/

/-- Weakening the target commutes with entering a `□`, entry by entry. -/
theorem Subst.box_mono_ty {σ : Signature} {Δ Δ' : Ctx} (θ : Subst σ Δ) (h : Δ.Le Δ') :
    ∀ v, ((θ.mono h).box).ty v = (θ.box.mono h.boxIn).ty v
  | .root _ => rfl
  | .step u .box => by
      change ((θ.mono h).at u).unbox = ((θ.at u).unbox).mono h.boxIn
      rw [Subst.at_mono, SubE.unbox_mono]
  | .step u .keep => by
      change ((θ.mono h).at u).keepE = ((θ.at u).keepE).mono h.boxIn
      rw [Subst.at_mono, SubE.keepE_mono]
  | .step _ .fst => rfl
  | .step _ .snd => rfl
  | .step _ .dia => rfl
  | .step _ .here => rfl
  | .step _ .at => rfl
  | .step _ (.up _ _) => rfl

theorem Subst.box_mono_at {σ : Signature} {Δ Δ' : Ctx} (θ : Subst σ Δ) (h : Δ.Le Δ')
    (v : VarSymb) : ((θ.mono h).box).at v = (θ.box.at v).mono h.boxIn := by
  rw [Subst.at_congr (funext (Subst.box_mono_ty θ h)), Subst.at_mono]

/-- ⭐**(N)'s substitutions agree**: into `⇑`'s view from the `□` view, renaming the fresh root
    and then substituting is substituting and then weakening. -/
theorem Subst.sim_up_box_rename {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {u u' : ℕ}
    (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u')) (A : VarType)
    (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false) (hfr : Δ.boxIn.UpFresh)
    (hfr' : (Δ.insert (.free u') A).boxIn.UpFresh) :
    Subst.Sim Γ.boxIn.up
      ((θ.rename u u' A hu').box.up (Γ.insert (.free u) A).boxIn hU hF hfr'
        ⟨(θ.rename u u' A hu').ty, (θ.rename u u' A hu').wit⟩)
      ((θ.box.up Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩).mono (Ctx.le_up_boxIn_insert hU hu' A)) := by
  have hθr := Subst.ok_rename (u := u) hθ A hu'
  have hcr := Subst.coh_rename hθ hc hu A hu'
  have hs := Subst.sim_rename_mono (θ := θ) hu A hu'
  have hl : (θ.box.home hU).topD = some ⟨θ.ty, θ.wit⟩ := SubstStack.top_push _ _
  have hlr : ((θ.rename u u' A hu').box.home hU).topD =
      some ⟨(θ.rename u u' A hu').ty, (θ.rename u u' A hu').wit⟩ :=
    SubstStack.top_push (σ := σ) (H := (Δ.insert (.free u') A).boxIn.home.getD Ctx.empty) _ _
  obtain ⟨⟨_, hlo, hlc⟩, -⟩ := Subst.up_data (Subst.coh_box hθ hc) hU rfl hl
  obtain ⟨⟨_, hlo', hlc'⟩, -⟩ := Subst.up_data (Subst.coh_box hθr hcr) hU rfl hlr
  have hle : Δ.Le (Δ.insert (.free u') A) := Ctx.le_insert hu' A
  refine Subst.sim_of (fun v T hlp hv => ?_) (fun hO y X hy => ?_)
  · rcases Ctx.upFrom_cases (Γ := Γ.boxIn) (H := Γ.boxIn.homeD) hv with
      ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
    · have hlp' := VarSymb.lastProj_of_upShift hlp
      have h₁ := hs v' T ((Ctx.ref_nonproj _ hlp').trans hv')
      rw [Subst.at_nonproj _ hlp', Subst.at_nonproj _ hlp'] at h₁
      change SubE.Sim T (((θ.rename u u' A hu').box.up _ hU hF hfr' _).ty v'.upShift)
        (((θ.box.up Γ.boxIn hU hF hfr _).ty v'.upShift).mono _)
      rw [Subst.up_ty_shift, Subst.up_ty_shift, SubE.upShiftE_monoG _
        (Subst.ShiftFits.upFrom (Δ.insert (.free u') A).boxIn
          (Δ.insert (.free u') A).boxIn.homeD) hle]
      exact h₁.upShiftE _
    · have h₂ := (Subst.sim_box hs) n _ (Ctx.backTy_ref hn).2
      rw [Subst.box_mono_at] at h₂
      change SubE.Sim T (((θ.rename u u' A hu').box.up _ hU hF hfr' _).ty (.step n (.up .back 0)))
        (((θ.box.up Γ.boxIn hU hF hfr _).ty (.step n (.up .back 0))).mono _)
      rw [Subst.up_ty_back, Subst.up_ty_back, SubE.backUp_monoG hU hF hfr hfr' hle.boxIn _
        (Subst.okRef_at (Subst.ok_box hθ) (Ctx.backTy_ref hn).2)]
      exact h₂.backUp hU hF hfr'
  · change (Γ.boxIn.upFrom Γ.boxIn.homeD).wit y = some X at hy
    rw [Ctx.upFrom_wit] at hy
    cases hb : y.backOf with
    | some x =>
        rw [hb] at hy
        obtain rfl := VarSymb.eq_of_backOf hb
        have h₂ := (Subst.sim_box hs) x _ (Ctx.backWit_ref hy).2
        rw [Subst.box_mono_at] at h₂
        change WitE.Sim X (((θ.rename u u' A hu').box.up _ hU hF hfr' _).wit
            (.step x (.up .back 0)))
          (((θ.box.up Γ.boxIn hU hF hfr _).wit (.step x (.up .back 0))).mono _)
        rw [Subst.up_wit_backW, Subst.up_wit_backW, SubE.toBackWit_monoG hU hF hfr hfr'
          hle.boxIn _ (Subst.okRef_at (Subst.ok_box hθ) (Ctx.backWit_ref hy).2)]
        exact h₂.toBackWit hU hF hfr'
    | none =>
        rw [hb] at hy
        cases hy₀ : y.upUnshift with
        | none => rw [hy₀] at hy; cases hy
        | some y₀ =>
            rw [hy₀, Option.bind_some] at hy
            obtain rfl := VarSymb.eq_upShift_of_upUnshift hy₀
            change WitE.Sim X (((θ.rename u u' A hu').box.up _ hU hF hfr' _).wit y₀.upShift)
              (((θ.box.up Γ.boxIn hU hF hfr _).wit y₀.upShift).mono _)
            rw [Subst.up_wit_shift_of _ _ hU hF hfr' _ hlo' hlc' hO (y := y₀)
                ((Ctx.le_insert hu A).wit _ _ hy),
              Subst.up_wit_shift_of _ _ hU hF hfr _ hlo hlc hO hy,
              WitE.upShiftW_monoG _ (Subst.ShiftFits.upFrom (Δ.insert (.free u') A).boxIn
                (Δ.insert (.free u') A).boxIn.homeD) hle]
            exact (hs.wit hO y₀ X hy).upShiftW _

/-- The substitution into `⇑`'s view from the `□` view. -/
abbrev Subst.upBox {σ : Signature} {Δ : Ctx} (θ : Subst σ Δ) (Γ : Ctx)
    (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false) (hfr : Δ.boxIn.UpFresh) :
    Subst σ Δ.boxIn.up :=
  θ.box.up Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩

/-- `⇑`'s view from the `□` view has the substitution's own homes. -/
theorem Subst.upBox_home {σ : Signature} {Δ : Ctx} (θ : Subst σ Δ) (Γ : Ctx)
    (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false) (hfr : Δ.boxIn.UpFresh)
    (hU' : ModalSys.upOn = true) : (θ.upBox Γ hU hF hfr).home hU' = θ.home hU' := by
  rcases Δ with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

theorem Subst.ok_upBox {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hfr : Δ.boxIn.UpFresh) :
    Subst.Ok Γ.boxIn.up (θ.upBox Γ hU hF hfr) := by
  have hl : (θ.box.home hU).topD = some ⟨θ.ty, θ.wit⟩ := SubstStack.top_push _ _
  obtain ⟨⟨_, hl', hlc⟩, -⟩ := Subst.up_data (Subst.coh_box hθ hc) hU rfl hl
  exact Subst.ok_up (Subst.ok_box hθ) hl' hlc

theorem Subst.coh_upBox {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hU : ModalSys.upOn = true)
    (hT : ModalSys.T = false) (hF : ModalSys.Four = false) (hfr : Δ.boxIn.UpFresh) :
    Subst.Coh (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩) Γ.boxIn.up (θ.upBox Γ hU hF hfr) := by
  have hl : (θ.box.home hU).topD = some ⟨θ.ty, θ.wit⟩ := SubstStack.top_push _ _
  obtain ⟨⟨_, hl', hlc⟩, hrest, -⟩ := Subst.up_data (Subst.coh_box hθ hc) hU rfl hl
  exact Subst.coh_up (Subst.ok_box hθ) hT hl' hlc hrest

/-- Substituting into `◇⇑ψ` substitutes into `⇑`'s view from the `□` view. -/
theorem WFF.subst_posUp {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots]
    [Δ.NoSlots] (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) (hU : ModalSys.upOn = true) (hT : ModalSys.T = false)
    (hF : ModalSys.Four = false) (hfr : Δ.boxIn.UpFresh) (ψ : WFF σ Γ.boxIn.up 0) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.posUp hU ψ) =
      WFF.posUp hU (WFF.subst (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩) (θ.upBox Γ hU hF hfr)
        (Subst.ok_upBox θ hθ hc hU hF hfr) (Subst.coh_upBox θ hθ hc hU hT hF hfr)
        (Ctx.slotsFrom_boxIn_up hU) (Ctx.slotsFrom_boxIn_up hU) ψ) := by
  have hl : (θ.box.home hU).topD = some ⟨θ.ty, θ.wit⟩ := SubstStack.top_push _ _
  exact congrArg (fun φ => WFF.neg (WFF.box (WFF.neg φ)))
    (WFF.subst_up_of θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn hU rfl ψ
      hT hF hl)

/-- ⭐**(N)'s hypothesis under substitution**: renaming the fresh root and substituting gives
    (N)'s hypothesis for the substituted term and formula. -/
theorem WFF.subst_upNamed {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots]
    [Δ.NoSlots] (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u'))
    (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
    (hfr : Δ.boxIn.UpFresh) {A : VarType} (hfr' : (Δ.insert (.free u') A).boxIn.UpFresh)
    {a : Ann A}
    (b : Term σ Γ.boxIn.up A a) (ψ : WFF σ Γ.boxIn.up 0) :
    WFF.subst (VarSymb.renameIdx ι u u') (θ.rename u u' A hu'.rf)
        (Subst.ok_rename hθ A hu'.rf) (Subst.coh_rename hθ hc hu A hu'.rf)
        (hΓ.insertFree u A) (hΔ.insertFree u' A) (WFF.upNamed hU u hu.rf b ψ) =
      WFF.upNamed hU u' hu'.rf
        (Term.subst (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩) (θ.upBox Γ hU hF hfr)
          (Subst.ok_upBox θ hθ hc hU hF hfr) (Subst.coh_upBox θ hθ hc hU hT hF hfr) b)
        (WFF.subst (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩) (θ.upBox Γ hU hF hfr)
          (Subst.ok_upBox θ hθ hc hU hF hfr) (Subst.coh_upBox θ hθ hc hU hT hF hfr)
          (Ctx.slotsFrom_boxIn_up hU) (Ctx.slotsFrom_boxIn_up hU) ψ) := by
  have hθr := Subst.ok_rename (u := u) hθ A hu'.rf
  have hcr := Subst.coh_rename hθ hc hu A hu'.rf
  have hs := Subst.sim_up_box_rename θ hθ hc hu hu'.rf A hU hF hfr hfr'
  have hO := ModalSys.Opt_of_upOn hU
  have hΘro := Subst.ok_upBox _ hθr hcr hU hF hfr'
  have hΘrc := Subst.coh_upBox _ hθr hcr hU hT hF hfr'
  have hΘo := Subst.ok_upBox θ hθ hc hU hF hfr
  have hΘc := Subst.coh_upBox θ hθ hc hU hT hF hfr
  have hl : ((θ.rename u u' A hu'.rf).box.home hU).topD =
      some ⟨(θ.rename u u' A hu'.rf).ty, (θ.rename u u' A hu'.rf).wit⟩ :=
    SubstStack.top_push (σ := σ) (H := (Δ.insert (.free u') A).boxIn.home.getD Ctx.empty) _ _
  refine (congrArg (fun φ => WFF.neg (WFF.box (WFF.neg φ)))
    (WFF.subst_up_of (θ.rename u u' A hu'.rf).box (Subst.ok_box hθr) (Subst.coh_box hθr hcr)
      (hΓ.insertFree u A).boxIn (hΔ.insertFree u' A).boxIn hU rfl _ hT hF hl)).trans ?_
  refine congrArg (fun φ => WFF.neg (WFF.box (WFF.neg (WFF.up hU rfl φ)))) ?_
  refine congrArg₂ WFF.and ?_ ?_
  · exact WFF.subst_mono_eq _ _ _ hΘo hΘc _ hΘro hΘrc _ _ _ _ hs ψ
      (Subst.SimHomes.of_mono_self _ rfl fun hU' => by
        rw [Subst.upBox_home, Subst.upBox_home]
        exact Subst.mono_home_self θ (Ctx.le_insert hu'.rf A) rfl hU')
  · refine (WFF.subst_eqH hO _ hΘro hΘrc _ _ A _ _).trans (eqH_sigma_congr hO ?_ ?_)
    · rw [Term.subst_mono, Term.mono_subst]
      exact Term.subst_congr _ _ _ _ _ _ hs.ty b
    · refine Term.subst_eta_renAt _ hΘro hΘrc A _ _ _ _ ?_
      change ((θ.rename u u' A hu'.rf).box.up _ hU hF hfr' _).ty
        (VarSymb.root (.free u)).upShift = _
      rw [Subst.up_ty_shift]
      change ((θ.rename u u' A hu'.rf) (.root (.free u))).upShiftE _ = _
      rw [Subst.rename_root]
      rfl

/-! ### (N_b): an object bound at the successor (docs §12.81 6) -/

/-- The substitution into `⇑`'s view from the `□` view with a bound successor object. -/
abbrev Subst.upBoxB {σ : Signature} {Δ : Ctx} (θ : Subst σ Δ) (Γ : Ctx) (B : VarType)
    (hb : Δ.boxIn.RootFresh (.bnd 0)) (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : (Δ.boxIn.insert (.bnd 0) B).UpFresh) : Subst σ (Δ.boxIn.insert (.bnd 0) B).up :=
  (θ.box.under 0 0 B hb).up (Γ.boxIn.insert (.bnd 0) B) hU hF hfr ⟨θ.ty, θ.wit⟩

theorem Subst.ok_upBoxB {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (B : VarType)
    (hb : Δ.boxIn.RootFresh (.bnd 0)) (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : (Δ.boxIn.insert (.bnd 0) B).UpFresh) :
    Subst.Ok (Γ.boxIn.insert (.bnd 0) B).up (θ.upBoxB Γ B hb hU hF hfr) := by
  have hl : ((θ.box.under 0 0 B hb).home hU).topD = some ⟨θ.ty, θ.wit⟩ := SubstStack.top_push _ _
  obtain ⟨⟨_, hl', hlc⟩, -⟩ := Subst.up_data
    (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn B hb) hU rfl hl
  exact Subst.ok_up (Subst.ok_under (Subst.ok_box hθ) B hb) hl' hlc

theorem Subst.coh_upBoxB {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) (B : VarType)
    (hb : Δ.boxIn.RootFresh (.bnd 0)) (hU : ModalSys.upOn = true) (hT : ModalSys.T = false)
    (hF : ModalSys.Four = false) (hfr : (Δ.boxIn.insert (.bnd 0) B).UpFresh) :
    Subst.Coh (Subst.upIdx (θ.box.under 0 0 B hb) (Γ.boxIn.insert (.bnd 0) B) ⟨θ.ty, θ.wit⟩)
      (Γ.boxIn.insert (.bnd 0) B).up (θ.upBoxB Γ B hb hU hF hfr) := by
  have hl : ((θ.box.under 0 0 B hb).home hU).topD = some ⟨θ.ty, θ.wit⟩ := SubstStack.top_push _ _
  obtain ⟨⟨_, hl', hlc⟩, hrest, -⟩ := Subst.up_data
    (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn B hb) hU rfl hl
  exact Subst.coh_up (Subst.ok_under (Subst.ok_box hθ) B hb) hT hl' hlc hrest

/-- A renamed substitution entering `□` and a bound object agrees with the substitution entering
    them, weakened. -/
theorem Subst.sim_box_under_rename {σ : Signature} {Γ Δ : Ctx} (θ : Subst σ Δ) {u u' : ℕ}
    (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u')) (A B : VarType)
    (hb : Δ.boxIn.RootFresh (.bnd 0)) (hb' : (Δ.insert (.free u') A).boxIn.RootFresh (.bnd 0)) :
    Subst.Sim (Γ.boxIn.insert (.bnd 0) B) ((θ.rename u u' A hu').box.under 0 0 B hb')
      ((θ.box.under 0 0 B hb).mono (((Ctx.le_insert hu' A).boxIn).insert (.bnd 0) B)) := by
  have hs := Subst.sim_box (Subst.sim_rename_mono (θ := θ) hu A hu')
  refine Subst.sim_of (fun v T hlp hv => ?_) (fun hO y X hy => ?_)
  · by_cases hvr : v = .root (.bnd 0)
    · subst hvr
      change SubE.Sim T (((θ.rename u u' A hu').box.under 0 0 B hb') (.root (.bnd 0)))
        (SubE.mono (((Ctx.le_insert hu' A).boxIn).insert (.bnd 0) B)
          ((θ.box.under 0 0 B hb) (.root (.bnd 0))))
      rw [Subst.under_slot, Subst.under_slot]
      exact .refl _
    · have hv' : Γ.boxIn v = some T := Ctx.insert_ne_some hv hvr
      have h₁ : SubE.Sim T ((θ.rename u u' A hu').box v)
          ((θ.box v).mono (Ctx.le_insert hu' A).boxIn) := by
        have := hs v T ((Ctx.ref_nonproj _ hlp).trans hv')
        rw [Subst.at_nonproj _ hlp, Subst.at_nonproj _ hlp, Subst.box_mono_ty] at this
        exact this
      have h₂ := h₁.mono (Ctx.le_insert hb' B)
      rw [SubE.mono_mono] at h₂
      change SubE.Sim T (if v = .root (.bnd 0) then _ else _)
        (SubE.mono (((Ctx.le_insert hu' A).boxIn).insert (.bnd 0) B)
          (if v = .root (.bnd 0) then _ else _))
      rw [if_neg hvr, if_neg hvr, SubE.mono_mono]
      exact h₂
  · have h₁ : WitE.Sim X ((θ.rename u u' A hu').box.wit y)
        ((θ.box.wit y).mono (Ctx.le_insert hu' A).boxIn) := by
      have := hs.wit hO y X (Ctx.insert_wit_some hy)
      rw [show ((θ.mono (Ctx.le_insert hu' A)).box.wit y) =
          ((θ.box.wit y).mono (Ctx.le_insert hu' A).boxIn) from by
        change ((θ.mono _).at y).toWit = _
        rw [Subst.at_mono, SubE.toWit_mono]
        rfl] at this
      exact this
    have h₂ := h₁.mono (Ctx.le_insert hb' B)
    rw [WitE.mono_mono] at h₂
    change WitE.Sim X (((θ.rename u u' A hu').box.wit y).mono _)
      (WitE.mono (((Ctx.le_insert hu' A).boxIn).insert (.bnd 0) B)
        ((θ.box.wit y).mono (Ctx.le_insert hb B)))
    rw [WitE.mono_mono]
    exact h₂

/-- ⭐**(N_b)'s substitutions agree**: into `⇑`'s view from the `□` view with a bound object,
    renaming the fresh root and then substituting is substituting and then weakening (as
    `Subst.sim_up_box_rename`). -/
theorem Subst.sim_up_boxB_rename {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0) {u u' : ℕ}
    (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u')) (A B : VarType)
    (hb : Δ.boxIn.RootFresh (.bnd 0)) (hb' : (Δ.insert (.free u') A).boxIn.RootFresh (.bnd 0))
    (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : (Δ.boxIn.insert (.bnd 0) B).UpFresh)
    (hfr' : ((Δ.insert (.free u') A).boxIn.insert (.bnd 0) B).UpFresh) :
    Subst.Sim (Γ.boxIn.insert (.bnd 0) B).up
      (((θ.rename u u' A hu').box.under 0 0 B hb').up
        ((Γ.insert (.free u) A).boxIn.insert (.bnd 0) B) hU hF hfr'
        ⟨(θ.rename u u' A hu').ty, (θ.rename u u' A hu').wit⟩)
      (((θ.box.under 0 0 B hb).up (Γ.boxIn.insert (.bnd 0) B) hU hF hfr ⟨θ.ty, θ.wit⟩).mono
        ((((Ctx.le_insert hu' A).boxIn).insert (.bnd 0) B).up hU)) := by
  have hθr := Subst.ok_rename (u := u) hθ A hu'
  have hcr := Subst.coh_rename hθ hc hu A hu'
  have hs := Subst.sim_rename_mono (θ := θ) hu A hu'
  have hsU := Subst.sim_box_under_rename θ hu hu' A B hb hb'
  have hl : ((θ.box.under 0 0 B hb).home hU).topD = some ⟨θ.ty, θ.wit⟩ :=
    SubstStack.top_push _ _
  have hlr : (((θ.rename u u' A hu').box.under 0 0 B hb').home hU).topD =
      some ⟨(θ.rename u u' A hu').ty, (θ.rename u u' A hu').wit⟩ :=
    SubstStack.top_push (σ := σ) (H := (Δ.insert (.free u') A).boxIn.home.getD Ctx.empty) _ _
  obtain ⟨⟨_, hlo, hlc⟩, -⟩ := Subst.up_data
    (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn B hb) hU rfl hl
  obtain ⟨⟨_, hlo', hlc'⟩, -⟩ := Subst.up_data
    (Subst.coh_under (Subst.ok_box hθr) (Subst.coh_box hθr hcr) (hΓ.insertFree u A).boxIn B
      hb') hU rfl hlr
  have hle : Δ.Le (Δ.insert (.free u') A) := Ctx.le_insert hu' A
  refine Subst.sim_of (fun v T hlp hv => ?_) (fun hO y X hy => ?_)
  · rcases Ctx.upFrom_cases (Γ := Γ.boxIn.insert (.bnd 0) B)
      (H := (Γ.boxIn.insert (.bnd 0) B).homeD) hv with ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
    · have hlp' := VarSymb.lastProj_of_upShift hlp
      have h₁ := hs v' T ((Ctx.ref_nonproj _ hlp').trans hv')
      rw [Subst.at_nonproj _ hlp', Subst.at_nonproj _ hlp'] at h₁
      change SubE.Sim T
        ((((θ.rename u u' A hu').box.under 0 0 B hb').up _ hU hF hfr' _).ty v'.upShift)
        ((((θ.box.under 0 0 B hb).up _ hU hF hfr _).ty v'.upShift).mono _)
      rw [Subst.up_ty_shift, Subst.up_ty_shift, SubE.upShiftE_monoG _
        (Subst.ShiftFits.upFrom ((Δ.insert (.free u') A).boxIn.insert (.bnd 0) B)
          ((Δ.insert (.free u') A).boxIn.insert (.bnd 0) B).homeD) hle]
      exact h₁.upShiftE _
    · have h₂ := hsU n _ (Ctx.backTy_ref hn).2
      rw [Subst.at_mono] at h₂
      change SubE.Sim T
        ((((θ.rename u u' A hu').box.under 0 0 B hb').up _ hU hF hfr' _).ty
          (.step n (.up .back 0)))
        ((((θ.box.under 0 0 B hb).up _ hU hF hfr _).ty (.step n (.up .back 0))).mono _)
      rw [Subst.up_ty_back, Subst.up_ty_back, SubE.backUp_monoG hU hF hfr hfr'
        (hle.boxIn.insert (.bnd 0) B) _
        (Subst.okRef_at (Subst.ok_under (Subst.ok_box hθ) B hb) (Ctx.backTy_ref hn).2)]
      exact h₂.backUp hU hF hfr'
  · change ((Γ.boxIn.insert (.bnd 0) B).upFrom (Γ.boxIn.insert (.bnd 0) B).homeD).wit y =
      some X at hy
    rw [Ctx.upFrom_wit] at hy
    cases hbo : y.backOf with
    | some x =>
        rw [hbo] at hy
        obtain rfl := VarSymb.eq_of_backOf hbo
        have h₂ := hsU x _ (Ctx.backWit_ref hy).2
        rw [Subst.at_mono] at h₂
        change WitE.Sim X
          ((((θ.rename u u' A hu').box.under 0 0 B hb').up _ hU hF hfr' _).wit
            (.step x (.up .back 0)))
          ((((θ.box.under 0 0 B hb).up _ hU hF hfr _).wit (.step x (.up .back 0))).mono _)
        rw [Subst.up_wit_backW, Subst.up_wit_backW, SubE.toBackWit_monoG hU hF hfr hfr'
          (hle.boxIn.insert (.bnd 0) B) _
          (Subst.okRef_at (Subst.ok_under (Subst.ok_box hθ) B hb) (Ctx.backWit_ref hy).2)]
        exact h₂.toBackWit hU hF hfr'
    | none =>
        rw [hbo] at hy
        cases hy₀ : y.upUnshift with
        | none => rw [hy₀] at hy; cases hy
        | some y₀ =>
            rw [hy₀, Option.bind_some] at hy
            obtain rfl := VarSymb.eq_upShift_of_upUnshift hy₀
            change WitE.Sim X
              ((((θ.rename u u' A hu').box.under 0 0 B hb').up _ hU hF hfr' _).wit y₀.upShift)
              ((((θ.box.under 0 0 B hb).up _ hU hF hfr _).wit y₀.upShift).mono _)
            rw [Subst.up_wit_shift_of _ _ hU hF hfr' _ hlo' hlc' hO (y := y₀)
                ((Ctx.le_insert hu A).wit _ _ hy),
              Subst.up_wit_shift_of _ _ hU hF hfr _ hlo hlc hO hy,
              WitE.upShiftW_monoG _ (Subst.ShiftFits.upFrom
                ((Δ.insert (.free u') A).boxIn.insert (.bnd 0) B)
                ((Δ.insert (.free u') A).boxIn.insert (.bnd 0) B).homeD) hle]
            exact (hs.wit hO y₀ X hy).upShiftW _

theorem WFF.posEx_inj {σ : Signature} {Γ : Ctx} {B : VarType}
    {X Y : WFF σ (Γ.boxIn.insert (.bnd 0) B) 1} (h : WFF.posEx B X = WFF.posEx B Y) : X = Y := by
  injection h with _ _ h₁ _
  injection h₁ with _ _ h₂
  injection h₂ with _ _ _ h₃
  injection h₃

/-- ⭐**(N_b)'s hypothesis under substitution**: renaming the fresh root and substituting gives
    (N_b)'s hypothesis for the substituted formula and term.  The `Φ` part is the weakened
    premise's (`WFF.subst_weaken_rename`), read off through the constructors. -/
theorem WFF.subst_upNamedB {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots]
    [Δ.NoSlots] (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u'))
    (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
    {A : VarType} (B : VarType) (hfr : (Δ.boxIn.insert (.bnd 0) B).UpFresh)
    (hfr' : ((Δ.insert (.free u') A).boxIn.insert (.bnd 0) B).UpFresh) {a : Ann A}
    (Φ : WFF σ (Γ.boxIn.insert (.bnd 0) B) 1) (b : Term σ (Γ.boxIn.insert (.bnd 0) B).up A a) :
    WFF.subst (VarSymb.renameIdx ι u u') (θ.rename u u' A hu'.rf)
        (Subst.ok_rename hθ A hu'.rf) (Subst.coh_rename hθ hc hu A hu'.rf)
        (hΓ.insertFree u A) (hΔ.insertFree u' A) (WFF.upNamedB hU u hu.rf B Φ b) =
      WFF.upNamedB hU u' hu'.rf B
        (WFF.subst (VarSymb.shiftSlot ι 0 0) (θ.box.under 0 0 B hΔ.boxIn.rf)
          (Subst.ok_under (Subst.ok_box hθ) B hΔ.boxIn.rf)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn B hΔ.boxIn.rf)
          (hΓ.boxIn.insert B) (hΔ.boxIn.insert B) Φ)
        (Term.subst (Subst.upIdx (θ.box.under 0 0 B hΔ.boxIn.rf) (Γ.boxIn.insert (.bnd 0) B)
            ⟨θ.ty, θ.wit⟩) (θ.upBoxB Γ B hΔ.boxIn.rf hU hF hfr)
          (Subst.ok_upBoxB θ hθ hc hΓ B hΔ.boxIn.rf hU hF hfr)
          (Subst.coh_upBoxB θ hθ hc hΓ B hΔ.boxIn.rf hU hT hF hfr) b) := by
  have hθr := Subst.ok_rename (u := u) hθ A hu'.rf
  have hcr := Subst.coh_rename hθ hc hu A hu'.rf
  have hb : Δ.boxIn.RootFresh (.bnd 0) := hΔ.boxIn.rf
  have hb' : (Δ.insert (.free u') A).boxIn.RootFresh (.bnd 0) := (hΔ.insertFree u' A).boxIn.rf
  have hs := Subst.sim_up_boxB_rename θ hθ hc hΓ hu hu'.rf A B hb hb' hU hF hfr hfr'
  have hO := ModalSys.Opt_of_upOn hU
  have hΘro := Subst.ok_upBoxB _ hθr hcr (hΓ.insertFree u A) B hb' hU hF hfr'
  have hΘrc := Subst.coh_upBoxB _ hθr hcr (hΓ.insertFree u A) B hb' hU hT hF hfr'
  have hΘo := Subst.ok_upBoxB θ hθ hc hΓ B hb hU hF hfr
  have hΘc := Subst.coh_upBoxB θ hθ hc hΓ B hb hU hT hF hfr
  have hl : (((θ.rename u u' A hu'.rf).box.under 0 0 B hb').home hU).topD =
      some ⟨(θ.rename u u' A hu'.rf).ty, (θ.rename u u' A hu'.rf).wit⟩ :=
    SubstStack.top_push (σ := σ) (H := (Δ.insert (.free u') A).boxIn.home.getD Ctx.empty) _ _
  refine congrArg (fun φ => WFF.neg (WFF.box (WFF.all B (WFF.neg φ))))
    (congrArg₂ WFF.and ?_ ?_)
  · -- The `Φ` part: the weakened premise's equation, read off through the constructors.
    exact WFF.posEx_inj (WFF.subst_weaken_rename θ hθ hc hΓ hΔ hu hu' A (WFF.posEx B Φ))
  · refine (WFF.subst_up_of ((θ.rename u u' A hu'.rf).box.under 0 0 B hb')
      (Subst.ok_under (Subst.ok_box hθr) B hb')
      (Subst.coh_under (Subst.ok_box hθr) (Subst.coh_box hθr hcr) (hΓ.insertFree u A).boxIn B hb')
      ((hΓ.insertFree u A).boxIn.insert B) ((hΔ.insertFree u' A).boxIn.insert B) hU rfl _ hT hF
      hl).trans ?_
    refine congrArg (WFF.up hU rfl) ?_
    refine (WFF.subst_eqH hO _ hΘro hΘrc _ _ A _ _).trans (eqH_sigma_congr hO ?_ ?_)
    · rw [Term.subst_mono, Term.mono_subst]
      exact Term.subst_congr _ _ _ _ _ _ hs.ty b
    · refine Term.subst_eta_renAt _ hΘro hΘrc A _ _ _ _ ?_
      change (((θ.rename u u' A hu'.rf).box.under 0 0 B hb').up _ hU hF hfr' _).ty
        (VarSymb.root (.free u)).upShift = _
      rw [Subst.up_ty_shift]
      change ((θ.rename u u' A hu'.rf) (.root (.free u))).upShiftE _ = _
      rw [Subst.rename_root]
      rfl

/-! ### (Loop_b): a closed formula plugged, and the premise and hypothesis (docs §12.82–83) -/

/-- ⭐**Substituting into a plugged closed formula** plugs the substituted term: the composite of
    the plug and `θ` is the plug of the image. -/
theorem WFF.subst_plug {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom d') {T : VarType} {a : Ann T} (t : Term σ Γ T a)
    (Q : WFF σ (Ctx.empty.insert (.bnd 0) T) 1) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.plug hΓ t Q) =
      WFF.plug hΔ (Term.subst ι θ hθ hc t) Q := by
  unfold WFF.plug
  refine WFF.subst_comp _ θ _ _ _ hθ hc _ _ _ hΓ hΔ ?_ Q
  refine Subst.sim_of (hwit := fun _ _ _ hy => by cases Ctx.insert_wit_some hy) ?_
  intro v U hlp hv
  have hvr : v = .root (.bnd 0) := by
    by_contra hne
    have := Ctx.insert_ne_some hv hne
    cases this
  subst hvr
  rw [Subst.single_self, Subst.comp_apply, Subst.single_self]
  exact .refl _

/-- Two substitutions agreeing after a weakening still agree under a binder. -/
theorem Subst.sim_under_of_mono {σ : Signature} {Γ Δ Δ₁ : Ctx} {θ₁ : Subst σ Δ₁}
    {θ : Subst σ Δ}
    {h : Δ.Le Δ₁} (hs : Subst.Sim Γ θ₁ (θ.mono h)) {d d' : ℕ} (T : VarType)
    (hb : Δ.RootFresh (.bnd d')) (hb₁ : Δ₁.RootFresh (.bnd d')) :
    Subst.Sim (Γ.insert (.bnd d) T) (θ₁.under d d' T hb₁)
      ((θ.under d d' T hb).mono (h.insert (.bnd d') T)) := by
  refine Subst.sim_of (fun v U hlp hv => ?_) (fun hO y X hy => ?_)
  · by_cases hvr : v = .root (.bnd d)
    · subst hvr
      change SubE.Sim U ((θ₁.under d d' T hb₁) (.root (.bnd d)))
        (((θ.under d d' T hb) (.root (.bnd d))).mono _)
      rw [Subst.under_slot, Subst.under_slot]
      exact .refl _
    · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
      change SubE.Sim U (if v = .root (.bnd d) then _ else _)
        (SubE.mono _ (if v = .root (.bnd d) then _ else _))
      rw [if_neg hvr, if_neg hvr]
      have h₁ := hs v U ((Ctx.ref_nonproj _ hlp).trans hv')
      rw [Subst.at_nonproj _ hlp, Subst.at_nonproj _ hlp] at h₁
      have h₂ := h₁.mono (Ctx.le_insert hb₁ T)
      rw [show ((θ.mono h) v) = (θ v).mono h from rfl, SubE.mono_mono] at h₂
      rw [SubE.mono_mono]
      exact h₂
  · have h₁ := hs.wit hO y X (Ctx.insert_wit_some hy)
    change WitE.Sim X ((θ₁.wit y).mono _) (WitE.mono _ ((θ.wit y).mono _))
    have h₂ := h₁.mono (Ctx.le_insert hb₁ T)
    rw [show ((θ.mono h).wit y) = ((θ.wit y).mono h) from rfl, WitE.mono_mono] at h₂
    rw [WitE.mono_mono]
    exact h₂

/-- The substitution into (Loop_b)'s successor view: into the `□`, past `y` and `c`. -/
abbrev Subst.loopBX {σ : Signature} {Δ : Ctx} [Δ.NoSlots] (θ : Subst σ Δ) (B' C : VarType) :
    Subst σ (Δ.loopBX B' C) :=
  (θ.box.under 0 0 B' Ctx.NoSlots.slots.boxIn.rf).under 1 1 (.VTypeBox C)
    (Ctx.NoSlots.slots.boxIn.insert B').rf

theorem Subst.ok_loopBX {σ : Signature} {Γ Δ : Ctx} [Δ.NoSlots] {θ : Subst σ Δ}
    (hθ : Subst.Ok Γ θ) (B' C : VarType) : Subst.Ok (Γ.loopBX B' C) (θ.loopBX B' C) :=
  Subst.ok_under (Subst.ok_under (Subst.ok_box hθ) B' _) _ _

theorem Subst.coh_loopBX {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots]
    [Δ.NoSlots] {θ : Subst σ Δ} (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (B' C : VarType) :
    Subst.Coh (VarSymb.shiftSlot (VarSymb.shiftSlot ι 0 0) 1 1) (Γ.loopBX B' C)
      (θ.loopBX B' C) :=
  Subst.coh_under (Subst.ok_under (Subst.ok_box hθ) B' _)
    (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) Ctx.NoSlots.slots.boxIn B' _)
    (Ctx.NoSlots.slots.boxIn.insert B') _ _

/-- The entry at a second projection is the projection of the entry. -/
theorem Subst.at_snd {σ : Signature} {Δ : Ctx} (θ : Subst σ Δ) (v : VarSymb) :
    θ.at (.step v .snd) = (θ.at v).proj .snd := by
  change (if Step.snd.isStruct then (θ.at v).proj .snd else θ (.step v .snd)) = _
  rw [if_pos (show Step.snd.isStruct = true from rfl)]

/-- Pairs of equal components are equal. -/
theorem Term.pair_sigma_congr {σ : Signature} {Γ : Ctx} {A B : VarType} {a₁ a₂ : Ann A}
    {b₁ b₂ : Ann B} {t₁ : Term σ Γ A a₁} {s₁ : Term σ Γ B b₁} {t₂ : Term σ Γ A a₂}
    {s₂ : Term σ Γ B b₂} (ht : (⟨_, t₁⟩ : Σ a, Term σ Γ A a) = ⟨_, t₂⟩)
    (hs : (⟨_, s₁⟩ : Σ b, Term σ Γ B b) = ⟨_, s₂⟩) :
    (⟨_, Term.pair t₁ s₁⟩ : Σ b, Term σ Γ (.VTypeProd A B) b) = ⟨_, Term.pair t₂ s₂⟩ := by
  cases ht
  cases hs
  rfl

/-- ⭐**(Loop_b)'s premise under substitution**: the substitution into the successor view. -/
theorem WFF.subst_loopBPre {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots]
    [Δ.NoSlots] (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
    (B' C B : VarType) (Θ : WFF σ (Γ.loopBX B' C) 2) {as : Ann B}
    (s : Term σ (Γ.loopBX B' C) B as)
    (Q : WFF σ (Ctx.empty.insert (.bnd 0) (VarType.loopB B C)) 1) :
    WFF.subst ι θ hθ hc Ctx.NoSlots.slots Ctx.NoSlots.slots (WFF.loopBPre hU B' C B Θ s Q) =
      WFF.loopBPre hU B' C B
        (WFF.subst _ (θ.loopBX B' C) (Subst.ok_loopBX hθ B' C) (Subst.coh_loopBX hθ hc B' C)
          (Ctx.loopBX_slots B' C) (Ctx.loopBX_slots B' C) Θ)
        (Term.subst _ (θ.loopBX B' C) (Subst.ok_loopBX hθ B' C) (Subst.coh_loopBX hθ hc B' C) s)
        Q := by
  have hO := ModalSys.Opt_of_upOn hU
  have hb₂ : (Δ.loopBX B' C).boxIn.RootFresh (.bnd 2) := (Ctx.loopBX_slots B' C).boxIn.rf
  have hθ₂o := Subst.ok_loopBX (Γ := Γ) hθ B' C
  have hθ₂c := Subst.coh_loopBX hθ hc B' C
  have hθ₃o : Subst.Ok (Γ.loopBL B' C B) ((θ.loopBX B' C).box.under 2 2 (.VTypeBox B) hb₂) :=
    Subst.ok_under (Subst.ok_box hθ₂o) _ hb₂
  have hθ₃c := Subst.coh_under (Subst.ok_box hθ₂o) (Subst.coh_box hθ₂o hθ₂c)
    (Ctx.loopBX_slots (Γ := Γ) B' C).boxIn (.VTypeBox B) hb₂
  have hl₃ : (((θ.loopBX B' C).box.under 2 2 (.VTypeBox B) hb₂).home hU).topD =
      some ⟨(θ.loopBX B' C).ty, (θ.loopBX B' C).wit⟩ :=
    SubstStack.top_push (σ := σ) (H := (Δ.loopBX B' C).boxIn.home.getD Ctx.empty) _ _
  refine congrArg (fun φ => WFF.neg (WFF.box (WFF.all B' (WFF.all (.VTypeBox C)
    (WFF.neg (WFF.and _ (WFF.box (WFF.ex (.VTypeBox B) φ)))))))) (congrArg₂ WFF.and ?_ ?_)
  · -- the plug: the slot and `c.box` go to themselves
    refine (WFF.subst_plug _ hθ₃o hθ₃c _ _ _ Q).trans ?_
    have hcb : (⟨_, Term.subst _ _ hθ₃o hθ₃c
        (Term.mono (Ctx.le_insert (Ctx.loopBX_slots (Γ := Γ) B' C).boxIn.rf (.VTypeBox B))
          (Term.eta (.step (.root (.bnd 1)) .box) C
            (Ctx.ref_boxIn_of (ModalSys.keepOnly_false_of_upOn hU)
              (Ctx.ref_insert_root _ _ _))))⟩ : Σ b, Term σ (Δ.loopBL B' C B) C b) =
        ⟨_, Term.mono (Ctx.le_insert (Ctx.loopBX_slots (Γ := Δ) B' C).boxIn.rf (.VTypeBox B))
          (Term.eta (.step (.root (.bnd 1)) .box) C
            (Ctx.ref_boxIn_of (ModalSys.keepOnly_false_of_upOn hU)
              (Ctx.ref_insert_root _ _ _)))⟩ := by
      rw [Term.subst_mono, Term.mono_eta]
      refine Term.subst_eta_renAt _ _ _ C _ _ _ _ ?_
      rw [Subst.at_nonproj _ rfl, show ((θ.loopBX B' C).box.under 2 2 (.VTypeBox B) hb₂).ty
          (.step (.root (.bnd 1)) .box) =
          ((θ.loopBX B' C).box.ty (.step (.root (.bnd 1)) .box)).mono (Ctx.le_insert hb₂ _) from
        if_neg (c := (VarSymb.step (.root (.bnd 1)) .box = .root (.bnd 2)))
          (t := SubE.ren (.root (.bnd 2))) (fun h => by cases h)]
      change (((θ.loopBX B' C) (.root (.bnd 1))).unbox).mono _ = _
      rw [show (θ.loopBX B' C) (.root (.bnd 1)) = .ren (.root (.bnd 1)) from
        Subst.under_slot _ _ _ _ _]
      change SubE.ren ((VarSymb.root (.bnd 1)).inner) = _
      rw [VarSymb.inner, if_neg (by rw [ModalSys.keepOnly_false_of_upOn hU]; decide)]
    exact congrArg (fun p : Σ b, Term σ (Δ.loopBL B' C B) (VarType.loopB B C) b =>
      WFF.plug (Ctx.loopBL_slots B' C B) p.2 Q) (Term.pair_sigma_congr
        (Term.subst_eta_renAt _ hθ₃o hθ₃c _ (.root (.bnd 2)) (.root (.bnd 2)) _ _
          (Subst.under_slot _ _ _ _ _)) hcb)
  · -- the back equation: the slot's back entry, and the shifted term
    refine (WFF.subst_up_of _ hθ₃o hθ₃c _ _ hU rfl _ hT hF hl₃).trans
      (congrArg (WFF.up hU _) ?_)
    rw [WFF.subst_eqH]
    refine eqH_sigma_congr hO ?_ ?_
    · refine Term.subst_eta_renAt _ _ _ B _ _ _ _ ?_
      rw [Subst.at_nonproj _ rfl, Subst.up_ty_back, Subst.at_nonproj _ rfl]
      rw [show ((θ.loopBX B' C).box.under 2 2 (.VTypeBox B) hb₂).ty (.root (.bnd 2)) =
        .ren (.root (.bnd 2)) from Subst.under_slot _ _ _ _ _]
      rfl
    · have hd := Subst.up_data hθ₃c hU rfl hl₃
      refine (Term.subst_shift_natural (Subst.ShiftFits.upFrom _ _)
        (Subst.ShiftFits.upFrom _ _) _ _ _ _ (Subst.okA hd.1) (Subst.cohA hd.1) hT
        (fun v _ _ => Subst.at_up_shift _ _ hU hF _ _ hT v) s).trans ?_
      have e : (⟨_, Term.subst _ _ (Subst.okA hd.1) (Subst.cohA hd.1) s⟩ :
          Σ b, Term σ (Δ.loopBX B' C) B b) = ⟨_, Term.subst _ (θ.loopBX B' C) hθ₂o hθ₂c s⟩ :=
        Term.subst_congr _ (θ.loopBX B' C) (Subst.okA hd.1) hθ₂o (Subst.cohA hd.1) hθ₂c
          (Subst.simT_of fun _ _ _ _ => .refl _) s
      exact congrArg (fun p : Σ b, Term σ (Δ.loopBX B' C) B b =>
        (⟨_, Term.subst VarSymb.upShift (Subst.shiftS (Δ.loopBL B' C B).up)
          (Subst.ok_shiftS (Subst.ShiftFits.upFrom _ _))
          (Subst.coh_shiftS (Subst.ShiftFits.upFrom _ _)) p.2⟩ :
            Σ b, Term σ (Δ.loopBL B' C B).up B b)) e

/-- (Loop_b)'s premise is injective in `Θ`. -/
theorem WFF.loopB_shape_inj {σ : Signature} {G : Ctx} {B' C : VarType}
    {Θ₁ Θ₂ X₁ X₂ : WFF σ ((G.boxIn.insert (.bnd 0) B').insert (.bnd 1) (.VTypeBox C)) 2}
    (h : ((WFF.box (WFF.all B' (WFF.all (.VTypeBox C) (WFF.and Θ₁ X₁).neg))).neg : WFF σ G 0) =
      (WFF.box (WFF.all B' (WFF.all (.VTypeBox C) (WFF.and Θ₂ X₂).neg))).neg) : Θ₁ = Θ₂ := by
  injection h with _ _ h₁ _
  injection h₁ with _ _ h₂
  injection h₂ with _ _ _ h₃
  injection h₃ with _ _ _ h₄
  injection h₄ with _ _ h₅ _
  injection h₅

/-- ⭐**(Loop_b)'s hypothesis under substitution**: renaming the fresh root and substituting
    gives the hypothesis for the substituted formula and term. -/
theorem WFF.subst_loopBHyp {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots]
    [Δ.NoSlots] (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {u u' : ℕ}
    (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u'))
    (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
    (B' C B : VarType) (Θ : WFF σ (Γ.loopBX B' C) 2) {as : Ann B}
    (s : Term σ (Γ.loopBX B' C) B as)
    (Q : WFF σ (Ctx.empty.insert (.bnd 0) (VarType.loopB B C)) 1) :
    WFF.subst (VarSymb.renameIdx ι u u') (θ.rename u u' (VarType.loopB B C) hu'.rf)
        (Subst.ok_rename hθ _ hu'.rf) (Subst.coh_rename hθ hc hu _ hu'.rf)
        (Ctx.NoSlots.slots.insertFree u _) (Ctx.NoSlots.slots.insertFree u' _)
        (WFF.loopBHyp hU u hu B' C B Θ s Q) =
      WFF.loopBHyp hU u' hu' B' C B
        (WFF.subst _ (θ.loopBX B' C) (Subst.ok_loopBX hθ B' C) (Subst.coh_loopBX hθ hc B' C)
          (Ctx.loopBX_slots B' C) (Ctx.loopBX_slots B' C) Θ)
        (Term.subst _ (θ.loopBX B' C) (Subst.ok_loopBX hθ B' C) (Subst.coh_loopBX hθ hc B' C) s)
        Q := by
  have hO := ModalSys.Opt_of_upOn hU
  have hθr := Subst.ok_rename (u := u) hθ (VarType.loopB B C) hu'.rf
  have hcr := Subst.coh_rename hθ hc hu (VarType.loopB B C) hu'.rf
  have hs₀' := (Ctx.NoSlots.slots (Γ := Δ)).insertFree u' (VarType.loopB B C)
  have hb0 : Δ.boxIn.RootFresh (.bnd 0) := Ctx.NoSlots.slots.boxIn.rf
  have hb1 : (Δ.boxIn.insert (.bnd 0) B').RootFresh (.bnd 1) :=
    (Ctx.NoSlots.slots.boxIn.insert B').rf
  have hb0' : (Δ.insert (.free u') (VarType.loopB B C)).boxIn.RootFresh (.bnd 0) := hs₀'.boxIn.rf
  have hb1' : ((Δ.insert (.free u') (VarType.loopB B C)).boxIn.insert (.bnd 0) B').RootFresh
      (.bnd 1) := (hs₀'.boxIn.insert B').rf
  have hsim := Subst.sim_under_of_mono (d := 1)
    (Subst.sim_box_under_rename θ hu hu'.rf (VarType.loopB B C) B' hb0 hb0') (.VTypeBox C) hb1 hb1'
  -- `Θ`, read off the weakened premise's equation
  have e := (WFF.subst_weaken_rename θ hθ hc Ctx.NoSlots.slots Ctx.NoSlots.slots hu hu'
    (VarType.loopB B C) (WFF.loopBPre hU B' C B Θ s Q)).trans
    (congrArg (WFF.weaken hu'.rf _) (WFF.subst_loopBPre θ hθ hc hU hT hF B' C B Θ s Q))
  have hΘ := WFF.loopB_shape_inj e
  refine congrArg₂ WFF.and ?_ (congrArg (fun φ => WFF.neg (WFF.box (WFF.all B'
    (WFF.all (.VTypeBox C) (WFF.neg φ))))) (congrArg₂ WFF.and hΘ (congrArg₂ WFF.and ?_ ?_)))
  · -- the plug: the fresh root goes to the fresh root
    exact (WFF.subst_plug _ hθr hcr _ _ _ Q).trans
      (congrArg (fun p : Σ b, Term σ (Δ.insert (.free u') (VarType.loopB B C))
          (VarType.loopB B C) b => WFF.plug hs₀' p.2 Q)
        (Term.subst_eta_renAt _ hθr hcr _ (.root (.free u)) (.root (.free u'))
          (Ctx.ref_insert_root _ _ _) (Ctx.ref_insert_root _ _ _)
          (Subst.rename_root θ u u' _ hu'.rf)))
  · -- `⇑(c.back ≡ z°)`: the slot's back entry, and the fresh root's second component
    have hl : ((((θ.rename u u' (VarType.loopB B C) hu'.rf).box.under 0 0 B' hb0').under 1 1
        (.VTypeBox C) hb1').home hU).topD =
        some ⟨(θ.rename u u' (VarType.loopB B C) hu'.rf).ty,
          (θ.rename u u' (VarType.loopB B C) hu'.rf).wit⟩ :=
      SubstStack.top_push (σ := σ)
        (H := (Δ.insert (.free u') (VarType.loopB B C)).boxIn.home.getD Ctx.empty) _ _
    refine (WFF.subst_up_of _ _ _ _ _ hU rfl _ hT hF hl).trans (congrArg (WFF.up hU _) ?_)
    rw [WFF.subst_eqH]
    refine eqH_sigma_congr hO ?_ ?_
    · refine Term.subst_eta_renAt _ _ _ C _ _ _ _ ?_
      rw [Subst.at_nonproj _ rfl, Subst.up_ty_back, Subst.at_nonproj _ rfl]
      rw [show (((θ.rename u u' (VarType.loopB B C) hu'.rf).box.under 0 0 B' hb0').under 1 1
        (.VTypeBox C) hb1').ty (.root (.bnd 1)) = .ren (.root (.bnd 1)) from
          Subst.under_slot _ _ _ _ _]
      rfl
    · refine Term.subst_eta_renAt _ _ _ C _ _ _ _ ?_
      rw [Subst.at_snd]
      refine congrArg (SubE.proj · .snd) (?_ : _ = SubE.ren (.root (.free u')))
      change ((((θ.rename u u' (VarType.loopB B C) hu'.rf).box.under 0 0 B' hb0').under 1 1
        (.VTypeBox C) hb1').up _ hU hF _ _).ty (VarSymb.root (.free u)).upShift = _
      rw [Subst.up_ty_shift]
      change ((θ.rename u u' (VarType.loopB B C) hu'.rf) (.root (.free u))).upShiftE _ = _
      rw [Subst.rename_root]
      rfl
  · -- `o.box ≡ s`
    rw [WFF.subst_eqH]
    refine eqH_sigma_congr hO ?_ ?_
    · rw [Term.subst_mono, Term.mono_eta]
      refine Term.subst_eta_renAt _ _ _ B _ _ _ _ ?_
      rw [Subst.at_nonproj _ rfl,
        show (((θ.rename u u' (VarType.loopB B C) hu'.rf).box.under 0 0 B' hb0').under 1 1
          (.VTypeBox C) hb1').ty (.step (.step (.root (.free u)) .fst) .box) =
          (((θ.rename u u' (VarType.loopB B C) hu'.rf).box.under 0 0 B' hb0').ty
            (.step (.step (.root (.free u)) .fst) .box)).mono (Ctx.le_insert hb1' _) from
          if_neg (c := (VarSymb.step (.step (.root (.free u)) .fst) .box = .root (.bnd 1)))
            (t := SubE.ren (.root (.bnd 1))) (fun h => by cases h),
        show ((θ.rename u u' (VarType.loopB B C) hu'.rf).box.under 0 0 B' hb0').ty
          (.step (.step (.root (.free u)) .fst) .box) =
          ((θ.rename u u' (VarType.loopB B C) hu'.rf).box.ty
            (.step (.step (.root (.free u)) .fst) .box)).mono (Ctx.le_insert hb0' _) from
          if_neg (c := (VarSymb.step (.step (.root (.free u)) .fst) .box = .root (.bnd 0)))
            (t := SubE.ren (.root (.bnd 0))) (fun h => by cases h)]
      change (((((θ.rename u u' (VarType.loopB B C) hu'.rf) (.root (.free u))).proj
        .fst).unbox).mono _).mono _ = _
      rw [Subst.rename_root]
      change SubE.ren ((VarSymb.step (.root (.free u')) .fst).inner) = _
      rw [VarSymb.inner, if_neg (by rw [ModalSys.keepOnly_false_of_upOn hU]; decide)]
    · rw [Term.subst_mono, Term.mono_subst]
      exact Term.subst_congr _ _ _ _ _ _ hsim.ty s

/-! ### (N◇): renaming a fresh witness root -/

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- ⭐**A fresh witness root renamed**: the witness root `u` to a fresh `u'` of the target,
    everything else weakened past it (as `Subst.rename` for an eigenvariable). -/
def renameW (θ : Subst σ Δ) (u u' : ℕ) (X : VarType) (h : Δ.RootFresh (.free u')) :
    Subst σ (Δ.addWit u' X) :=
  (θ.mono (Ctx.le_addWit h X)).setW (.root (.free u)) (.ren (.root (.free u')))

theorem renameW_wit_root (θ : Subst σ Δ) (u u' : ℕ) (X : VarType)
    (h : Δ.RootFresh (.free u')) :
    (θ.renameW u u' X h).wit (.root (.free u)) = .ren (.root (.free u')) :=
  setW_wit_self _ _ _

theorem ok_renameW {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ) {u u' : ℕ}
    (hu : Γ.RootFresh (.free u)) (X : VarType) (h : Δ.RootFresh (.free u')) :
    Ok (Γ.addWit u X) (θ.renameW u u' X h) :=
  ok_setW (ok_mono hθ _) hu (X := X) (e := .ren (.root (.free u')))
    fun hO hk => Ctx.addWit_wit_of hO hk h

theorem coh_renameW {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hc : Coh ι Γ θ) {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (X : VarType)
    (h : Δ.RootFresh (.free u')) :
    Coh (VarSymb.renameIdx ι u u') (Γ.addWit u X) (θ.renameW u u' X h) :=
  coh_setW (ok_mono hθ _) (coh_mono hc _) hu (X := X) (e := .ren (.root (.free u')))
    fun hO hk => Ctx.addWit_wit_of hO hk h

theorem sim_renameW_mono {Γ : Ctx} {θ : Subst σ Δ} {u u' : ℕ} (hu : Γ.RootFresh (.free u))
    (X : VarType) (h : Δ.RootFresh (.free u')) :
    Sim Γ (θ.renameW u u' X h) (θ.mono (Ctx.le_addWit h X)) :=
  sim_of (fun _ _ _ _ => .refl _) fun _ y Y hy => by
    have hne : y ≠ .root (.free u) := fun he => by
      subst he
      rw [hu.wit _ rfl] at hy
      cases hy
    rw [renameW, setW_wit_ne _ _ hne]
    exact .refl _

end Subst

/-- Weakening past a fresh witness root commutes with renaming it. -/
theorem WFF.subst_mono_renameW {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u'))
    (X : VarType) (ψ : WFF σ Γ 0) :
    WFF.subst (VarSymb.renameIdx ι u u') (θ.renameW u u' X hu')
        (Subst.ok_renameW hθ hu X hu') (Subst.coh_renameW hθ hc hu X hu')
        (hΓ.addWit u X) (hΔ.addWit u' X) (WFF.mono (Ctx.le_addWit hu X) ψ) =
      WFF.mono (Ctx.le_addWit hu' X) (WFF.subst ι θ hθ hc hΓ hΔ ψ) :=
  WFF.subst_mono_eq _ _ θ hθ hc _ _ _ hΓ _ hΔ _ (Subst.sim_renameW_mono hu X hu') ψ

/-- ⭐**(N◇)'s substitutions agree**: into `⇑`'s view from the `□` view, renaming the fresh
    witness root and then substituting is substituting and then weakening (as
    `Subst.sim_up_box_rename`). -/
theorem Subst.sim_up_box_renameW {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {u u' : ℕ}
    (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u')) (X : VarType)
    (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false) (hfr : Δ.boxIn.UpFresh)
    (hfr' : (Δ.addWit u' X).boxIn.UpFresh) :
    Subst.Sim Γ.boxIn.up
      ((θ.renameW u u' X hu').box.up (Γ.addWit u X).boxIn hU hF hfr'
        ⟨(θ.renameW u u' X hu').ty, (θ.renameW u u' X hu').wit⟩)
      ((θ.box.up Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩).mono (Ctx.le_up_boxIn_addWit hU hu' X)) := by
  have hθr := Subst.ok_renameW hθ hu X hu'
  have hcr := Subst.coh_renameW hθ hc hu X hu'
  have hs := Subst.sim_renameW_mono (θ := θ) hu X hu'
  have hl : (θ.box.home hU).topD = some ⟨θ.ty, θ.wit⟩ := SubstStack.top_push _ _
  have hlr : ((θ.renameW u u' X hu').box.home hU).topD =
      some ⟨(θ.renameW u u' X hu').ty, (θ.renameW u u' X hu').wit⟩ :=
    SubstStack.top_push (σ := σ) (H := (Δ.addWit u' X).boxIn.home.getD Ctx.empty) _ _
  obtain ⟨⟨_, hlo, hlc⟩, -⟩ := Subst.up_data (Subst.coh_box hθ hc) hU rfl hl
  obtain ⟨⟨_, hlo', hlc'⟩, -⟩ := Subst.up_data (Subst.coh_box hθr hcr) hU rfl hlr
  have hle : Δ.Le (Δ.addWit u' X) := Ctx.le_addWit hu' X
  refine Subst.sim_of (fun v T hlp hv => ?_) (fun hO y Y hy => ?_)
  · rcases Ctx.upFrom_cases (Γ := Γ.boxIn) (H := Γ.boxIn.homeD) hv with
      ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
    · have hlp' := VarSymb.lastProj_of_upShift hlp
      have h₁ := hs v' T ((Ctx.ref_nonproj _ hlp').trans hv')
      rw [Subst.at_nonproj _ hlp', Subst.at_nonproj _ hlp'] at h₁
      change SubE.Sim T (((θ.renameW u u' X hu').box.up _ hU hF hfr' _).ty v'.upShift)
        (((θ.box.up Γ.boxIn hU hF hfr _).ty v'.upShift).mono _)
      rw [Subst.up_ty_shift, Subst.up_ty_shift, SubE.upShiftE_monoG _
        (Subst.ShiftFits.upFrom (Δ.addWit u' X).boxIn (Δ.addWit u' X).boxIn.homeD) hle]
      exact h₁.upShiftE _
    · have h₂ := (Subst.sim_box hs) n _ (Ctx.backTy_ref hn).2
      rw [Subst.box_mono_at] at h₂
      change SubE.Sim T (((θ.renameW u u' X hu').box.up _ hU hF hfr' _).ty
          (.step n (.up .back 0)))
        (((θ.box.up Γ.boxIn hU hF hfr _).ty (.step n (.up .back 0))).mono _)
      rw [Subst.up_ty_back, Subst.up_ty_back, SubE.backUp_monoG hU hF hfr hfr' hle.boxIn _
        (Subst.okRef_at (Subst.ok_box hθ) (Ctx.backTy_ref hn).2)]
      exact h₂.backUp hU hF hfr'
  · change (Γ.boxIn.upFrom Γ.boxIn.homeD).wit y = some Y at hy
    rw [Ctx.upFrom_wit] at hy
    cases hb : y.backOf with
    | some x =>
        rw [hb] at hy
        obtain rfl := VarSymb.eq_of_backOf hb
        have h₂ := (Subst.sim_box hs) x _ (Ctx.backWit_ref hy).2
        rw [Subst.box_mono_at] at h₂
        change WitE.Sim Y (((θ.renameW u u' X hu').box.up _ hU hF hfr' _).wit
            (.step x (.up .back 0)))
          (((θ.box.up Γ.boxIn hU hF hfr _).wit (.step x (.up .back 0))).mono _)
        rw [Subst.up_wit_backW, Subst.up_wit_backW, SubE.toBackWit_monoG hU hF hfr hfr'
          hle.boxIn _ (Subst.okRef_at (Subst.ok_box hθ) (Ctx.backWit_ref hy).2)]
        exact h₂.toBackWit hU hF hfr'
    | none =>
        rw [hb] at hy
        cases hy₀ : y.upUnshift with
        | none => rw [hy₀] at hy; cases hy
        | some y₀ =>
            rw [hy₀, Option.bind_some] at hy
            obtain rfl := VarSymb.eq_upShift_of_upUnshift hy₀
            change WitE.Sim Y (((θ.renameW u u' X hu').box.up _ hU hF hfr' _).wit y₀.upShift)
              (((θ.box.up Γ.boxIn hU hF hfr _).wit y₀.upShift).mono _)
            rw [Subst.up_wit_shift_of _ _ hU hF hfr' _ hlo' hlc' hO (y := y₀)
                ((Ctx.le_addWit hu X).wit _ _ hy),
              Subst.up_wit_shift_of _ _ hU hF hfr _ hlo hlc hO hy,
              WitE.upShiftW_monoG _ (Subst.ShiftFits.upFrom (Δ.addWit u' X).boxIn
                (Δ.addWit u' X).boxIn.homeD) hle]
            exact (hs.wit hO y₀ Y hy).upShiftW _

/-- A back image's first index is a back address. -/
theorem SubE.backIdx_nil_backOf {σ : Signature} {Δ : Ctx} :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) →
      ((e.backIdx Δ []).backOf).isSome = true
  | .ren _, _, _ => rfl
  | .tm s, _, h => by
      cases s with
      | diatm _ _ _ => rfl
      | _ => cases h
  | .hide, _, h => h.elim

/-- ⭐**A back witness goes to a back witness**: into `⇑`'s view from the `□` view, the image of a
    back witness lands on a witness (`SubE.toBackWit`), at a back address. -/
theorem Subst.upBox_backWit {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hU : ModalSys.upOn = true)
    (hT : ModalSys.T = false) (hF : ModalSys.Four = false) (hfr : Δ.boxIn.UpFresh)
    {q : VarSymb} {Y : VarType} (hq : Γ.boxIn.up.wit q = some Y)
    (hb : q.backOf.isSome = true) :
    ((θ.upBox Γ hU hF hfr).wit q).isWit = true ∧
      (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩ q).backOf.isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hb
  obtain rfl := VarSymb.eq_of_backOf hx
  have hq' : Γ.boxIn.backWit x = some Y := hq
  have he := Subst.okRef_at (Subst.ok_box hθ) (Ctx.backWit_ref hq').2
  have hw : ((θ.upBox Γ hU hF hfr).wit (.step x (.up .back 0))).isWit = true :=
    SubE.isWit_toBackWit hU hF hfr he
  refine ⟨hw, ?_⟩
  have h₂ : Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩ (.step x (.up .back 0)) =
      ((θ.box.at x).toBackWit hU hF hfr).idxAlong [] :=
    ((Subst.coh_upBox θ hθ hc hU hT hF hfr).wit (ModalSys.Opt_of_upOn hU) _ Y hq []
      (WitE.lands_nil hw) (by up_free)).symm
  rw [h₂, SubE.idxAlong_toBackWit hU hF hfr [] he]
  exact SubE.backIdx_nil_backOf he

/-- ⭐**(N◇)'s hypothesis under substitution**: renaming the fresh witness root and substituting
    gives (N◇)'s hypothesis for the image of the back witness, the substituted content and the
    substituted formula. -/
theorem WFF.subst_upNamedW {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots]
    [Δ.NoSlots] (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom 0)
    (hΔ : Δ.SlotsFrom 0) {u u' : ℕ} (hu : Γ.RootFresh (.free u)) (hu' : Δ.RootFresh (.free u'))
    (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
    (hfr : Δ.boxIn.UpFresh) {X Y Y' : VarType} (hfr' : (Δ.addWit u' X).boxIn.UpFresh)
    (q : VarSymb) (hq : Γ.boxIn.up.wit q = some Y)
    (hwq : ((θ.upBox Γ hU hF hfr).wit q).isWit = true)
    (hq' : Δ.boxIn.up.wit (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩ q) = some Y')
    (hθq : Subst.Ok (Γ.boxIn.up.optIn q)
      ((θ.upBox Γ hU hF hfr).optIn q (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩ q)))
    (hcq : Subst.Coh (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩) (Γ.boxIn.up.optIn q)
      ((θ.upBox Γ hU hF hfr).optIn q (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩ q)))
    {a : Ann X} (c : Term σ (Γ.boxIn.up.optIn q) X a) (ψ : WFF σ Γ.boxIn.up 0) :
    WFF.subst (VarSymb.renameIdx ι u u') (θ.renameW u u' X hu')
        (Subst.ok_renameW hθ hu X hu') (Subst.coh_renameW hθ hc hu X hu')
        (hΓ.addWit u X) (hΔ.addWit u' X) (WFF.upNamedW hU u hu q hq c ψ) =
      WFF.upNamedW hU u' hu' (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩ q) hq'
        (Term.subst (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩)
          ((θ.upBox Γ hU hF hfr).optIn q (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩ q)) hθq hcq c)
        (WFF.subst (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩) (θ.upBox Γ hU hF hfr)
          (Subst.ok_upBox θ hθ hc hU hF hfr) (Subst.coh_upBox θ hθ hc hU hT hF hfr)
          (Ctx.slotsFrom_boxIn_up hU) (Ctx.slotsFrom_boxIn_up hU) ψ) := by
  have hθr := Subst.ok_renameW hθ hu X hu'
  have hcr := Subst.coh_renameW hθ hc hu X hu'
  have hs := Subst.sim_up_box_renameW θ hθ hc hu hu' X hU hF hfr hfr'
  have hO := ModalSys.Opt_of_upOn hU
  have hk := ModalSys.keepOpt_false_of_noT (ModalSys.noT_of_upOn hU)
  have hΘro := Subst.ok_upBox _ hθr hcr hU hF hfr'
  have hΘrc := Subst.coh_upBox _ hθr hcr hU hT hF hfr'
  have hΘo := Subst.ok_upBox θ hθ hc hU hF hfr
  have hΘc := Subst.coh_upBox θ hθ hc hU hT hF hfr
  have hl : ((θ.renameW u u' X hu').box.home hU).topD =
      some ⟨(θ.renameW u u' X hu').ty, (θ.renameW u u' X hu').wit⟩ :=
    SubstStack.top_push (σ := σ) (H := (Δ.addWit u' X).boxIn.home.getD Ctx.empty) _ _
  obtain ⟨⟨_, hlo', hlc'⟩, -⟩ := Subst.up_data (Subst.coh_box hθr hcr) hU rfl hl
  have L := Ctx.le_up_boxIn_addWit hU hu X
  have L' := Ctx.le_up_boxIn_addWit hU hu' X
  have hqr : (Γ.addWit u X).boxIn.up.wit q = some Y := L.wit q Y hq
  have hur := Ctx.wit_up_boxIn_addWit hU hu X
  -- the back witness's image, and the fresh root's
  have hwqr : (((θ.renameW u u' X hu').upBox (Γ.addWit u X) hU hF hfr').wit q).isWit = true :=
    (hs.wit hO q Y hq).isWit.trans ((WitE.isWit_mono _ _).trans hwq)
  have hidxq : (((θ.renameW u u' X hu').upBox (Γ.addWit u X) hU hF hfr').wit q).idxAlong [] =
      Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩ q :=
    (hs.wit hO q Y hq).idx.trans ((WitE.idxAlong_mono _ _ _).trans
      (hΘc.wit hO q Y hq [] (WitE.lands_nil hwq) (by up_free)))
  have hιq := (hΘrc.wit hO q Y hqr [] (WitE.lands_nil hwqr) (by up_free)).symm.trans hidxq
  have hwu : ((θ.renameW u u' X hu').upBox (Γ.addWit u X) hU hF hfr').wit (.root (.free u)) =
      .ren (.root (.free u')) := by
    change ((θ.renameW u u' X hu').box.up _ hU hF hfr' _).wit
      (VarSymb.root (.free u)).upShift = _
    rw [Subst.up_wit_shift_of _ _ hU hF hfr' _ hlo' hlc' hO (Ctx.addWit_wit_of hO hk hu)]
    change ((θ.renameW u u' X hu').wit (.root (.free u))).upShiftW _ = _
    rw [Subst.renameW_wit_root]
    rfl
  have hwur : (((θ.renameW u u' X hu').upBox (Γ.addWit u X) hU hF hfr').wit
      (.root (.free u))).isWit = true := by
    rw [hwu]
    rfl
  have hιu : Subst.upIdx (θ.renameW u u' X hu').box (Γ.addWit u X).boxIn
      ⟨(θ.renameW u u' X hu').ty, (θ.renameW u u' X hu').wit⟩ (.root (.free u)) =
        .root (.free u') :=
    (hΘrc.wit hO _ X hur [] (WitE.lands_nil hwur) (by up_free)).symm.trans (by rw [hwu]; rfl)
  refine (congrArg (fun φ => WFF.neg (WFF.box (WFF.neg φ)))
    (WFF.subst_up_of (θ.renameW u u' X hu').box (Subst.ok_box hθr) (Subst.coh_box hθr hcr)
      (hΓ.addWit u X).boxIn (hΔ.addWit u' X).boxIn hU rfl _ hT hF hl)).trans ?_
  refine congrArg (fun φ => WFF.neg (WFF.box (WFF.neg (WFF.up hU rfl φ)))) ?_
  refine congrArg₂ WFF.and ?_ ?_
  · exact WFF.subst_mono_eq _ _ _ hΘo hΘc _ hΘro hΘrc _ _ _ _ hs ψ
      (Subst.SimHomes.of_mono_self _ rfl fun hU' => by
        rw [Subst.upBox_home, Subst.upBox_home]
        exact Subst.mono_home_self θ (Ctx.le_addWit hu' X) rfl hU')
  · rw [WFF.subst_witEq hO _ hΘro hΘrc _ _ X hqr hur hwqr hwur _ _ hιq hιu
      (Subst.ok_optIn hΘro hO hqr hidxq hwqr)
      (by rw [← hιq]; exact Subst.coh_optIn hΘro hΘrc hO hqr hwqr)
      (Subst.ok_optIn hΘro hO hur (by rw [hwu]; rfl) hwur)
      (by rw [← hιu]; exact Subst.coh_optIn hΘro hΘrc hO hur hwur)
      ⟨Y', L'.wit _ Y' hq'⟩ ⟨X, Ctx.wit_up_boxIn_addWit hU hu' X⟩]
    refine witEq_sigma_congr hO _ _ ?_ ?_
    · rw [Term.subst_mono, Term.mono_subst]
      exact Term.subst_congr _ _ _ _ _ _ (Subst.simT_optIn_mono_of L' hs hO hq hidxq) c
    · refine Term.subst_eta_renAt _ _ _ X _ _ _ _ ?_
      rw [Subst.at_nonproj _ rfl, Subst.optIn_content, hwu]
      rfl

/-- ⭐**The round-trip clause under substitution** (docs §12.76): it mentions only its own bound
    object and a closed formula, so substitution into the `□` view sends it to itself. -/
theorem WFF.subst_loopRT {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} [Γ.NoSlots]
    [Δ.NoSlots] (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hU : ModalSys.upOn = true)
    (hT : ModalSys.T = false) (hF : ModalSys.Four = false) (hh : Γ.home.isSome = true)
    (hh' : Δ.home.isSome = true) (hp : Subst.HomesPresent Γ θ hU) (A : VarType)
    (ρ : WFF σ (Ctx.empty.insert (.bnd 1) A) 2) :
    WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) Ctx.NoSlots.slots.boxIn
        Ctx.NoSlots.slots.boxIn (WFF.loopRT hU hh A ρ) = WFF.loopRT hU hh' A ρ := by
  have hr₀ : Δ.boxIn.RootFresh (.bnd 0) := (Ctx.NoSlots.slots (Γ := Δ)).boxIn.rf
  set θ₁ := θ.box.under 0 0 (.VTypeBox (.VTypeBox A)) hr₀ with hθ₁
  have hl₁ : (θ₁.box.home hU).topD = some ⟨θ₁.ty, θ₁.wit⟩ :=
    SubstStack.top_push (σ := σ)
      (H := (Δ.boxIn.insert (.bnd 0) (.VTypeBox (.VTypeBox A))).boxIn.home.getD Ctx.empty) _ _
  refine congrArg (WFF.all _) (congrArg₂ WFF.imp (congrArg WFF.box ?_) ?_)
  · refine (WFF.subst_up_of θ₁.box _ _ _ _ hU rfl _ hT hF hl₁).trans
      (congrArg (WFF.up hU _) ?_)
    rw [WFF.subst_instantiate, WFF.subst_mono_slot _ _ _ _ _ _ _
      (Ctx.SlotsFrom.insert (Ctx.SlotsFrom.empty _) A)
      (Subst.under_slot _ _ _ _ _)]
    refine WFF.instantiate_congr_sig _ (Term.subst_eta_renAt _ _ _ A _ _ _ _ ?_) _
    rw [Subst.at_nonproj _ rfl, Subst.up_ty_back, Subst.at_nonproj _ rfl]
    change ((θ₁.at (.root (.bnd 0))).unbox).backUp hU hF _ = _
    rw [show θ₁.at (.root (.bnd 0)) = .ren (.root (.bnd 0)) from Subst.under_slot _ _ _ _ _]
    change SubE.ren (.step (VarSymb.root (.bnd 0)).inner (.up .back 0)) = _
    rw [VarSymb.inner, if_neg (by rw [ModalSys.keepOnly_false_of_upOn hU]; decide)]
  · have hl₂ : (θ₁.home hU).topD = some ⟨θ.ty, θ.wit⟩ :=
      SubstStack.top_push (σ := σ)
        (H := (Δ.boxIn.insert (.bnd 0) (.VTypeBox (.VTypeBox A))).home.getD Ctx.empty) _ _
    refine (WFF.subst_up_of θ₁ _ _ _ _ hU rfl _ hT hF hl₂).trans (congrArg (WFF.up hU _) ?_)
    obtain ⟨l, hl⟩ := hp.topD hh
    have hl' : ((θ₁.up (Γ.boxIn.insert (.bnd 0) (.VTypeBox (.VTypeBox A))) hU hF
        (((Ctx.NoSlots.slots (Γ := Δ)).boxIn.insert (.VTypeBox (.VTypeBox A))).fresh
          hU).self.upFresh ⟨θ.ty, θ.wit⟩).home hU).topD = some l := by
      change (SubstStack.push (some ⟨θ.ty, θ.wit⟩) (θ.home hU)).rest.topD = some l
      rw [SubstStack.rest_push]
      exact hl
    refine (WFF.subst_up_of (d := 1) (d' := 1)
      (Γ := (Γ.boxIn.insert (.bnd 0) (.VTypeBox (.VTypeBox A))).up) _ _ _ _ _ hU hh _ hT hF
      hl').trans
      (congrArg (WFF.up hU _) ?_)
    rw [WFF.subst_instantiate, WFF.subst_mono_slot _ _ _ _ _ _ _
      (Ctx.SlotsFrom.insert (Ctx.SlotsFrom.empty _) A)
      (Subst.under_slot _ _ _ _ _)]
    refine WFF.instantiate_congr_sig _ (Term.subst_eta_renAt _ _ _ A _ _ _ _ ?_) _
    rw [Subst.at_nonproj _ rfl, Subst.up_ty_back, Subst.at_nonproj _ rfl, Subst.up_ty_back,
      show θ₁.at (.root (.bnd 0)) = .ren (.root (.bnd 0)) from Subst.under_slot _ _ _ _ _]
    rfl

/-- Present homes carry over to a source and a substitution with the same homes. -/
theorem Subst.HomesPresent.of_heq {σ : Signature} {Γ Γ' Δ Δ' : Ctx} {θ : Subst σ Δ}
    {θ' : Subst σ Δ'} {hU : ModalSys.upOn = true} (eΓ : Γ'.home = Γ.home) (eΔ : Δ'.home = Δ.home)
    (eθ : HEq (θ'.home hU) (θ.home hU)) (hp : Subst.HomesPresent Γ θ hU) :
    Subst.HomesPresent Γ' θ' hU := by
  unfold Subst.HomesPresent at hp ⊢
  rw [eΓ]
  revert eθ
  generalize θ'.home hU = s'
  generalize θ.home hU = s at hp
  revert s'
  generalize Δ'.home = o' at *
  subst eΔ
  intro s' eθ
  cases eq_of_heq eθ
  exact hp

/-- ⭐**Linkage carries over** to a source and a substitution with the same homes, at a target
    including the old one, where the new substitution is the old one weakened on the home's `□`
    items (an insertion, a renaming at a root, a `◇⁰` view). -/
theorem Subst.LinkedSub.transfer {σ : Signature} {Γ Γ' Δ Δ' : Ctx} {θ : Subst σ Δ}
    {θ' : Subst σ Δ'} {hU : ModalSys.upOn = true} (h : Subst.LinkedSub Γ θ hU)
    (eΓl : Γ'.linked = Γ.linked) (eΓ : Γ'.home = Γ.home) (eΔl : Δ'.linked = Δ.linked)
    (hle : Δ.Le Δ') (eΔ : Δ'.home = Δ.home) (eθ : HEq (θ'.home hU) (θ.home hU))
    (hat : ∀ v T, v.lastProj = false → Γ.homeD.boxIn v = some T → θ' v = (θ v).mono hle) :
    Subst.LinkedSub Γ' θ' hU := by
  intro hl hh
  obtain ⟨hΔl, hb, hall⟩ := h (eΓl ▸ hl) (eΓ ▸ hh)
  have eΓD : Γ'.homeD = Γ.homeD := by
    change Γ'.home.getD _ = Γ.home.getD _
    rw [eΓ]
  have eΔD : Δ'.homeD = Δ.homeD := by
    change Δ'.home.getD _ = Δ.home.getD _
    rw [eΔ]
  refine ⟨eΔl ▸ hΔl, (Ctx.le_of_eq (congrArg Ctx.boxIn eΔD)).trans (hb.trans hle),
    fun _ l' hl' v T hlp hv => ?_⟩
  rw [eΓD] at hv
  rw [hat v T hlp hv]
  revert l' hl'
  suffices key : ∀ (o' : Option Ctx) (_ : o' = Δ.home) (s' : SubstStack σ o')
      (_ : HEq s' (θ.home hU)) (l' : SubstLevel σ (o'.getD Ctx.empty)), s'.topD = some l' →
      ∀ (h' : (o'.getD Ctx.empty).boxIn.Le Δ'),
        (θ v).mono hle = (l'.toSubstA.box v).mono h' from
    fun l' hl' => key _ eΔ _ eθ l' hl' _
  intro o' e
  subst e
  intro s' hs' l' hl₂ h'
  cases eq_of_heq hs'
  rw [hall hb l' hl₂ v T hlp hv, SubE.mono_mono]

/-- ⭐**A push is linked by construction**: `θ.box`'s home level is `θ`, and its items are that
    level's `□` view. -/
theorem Subst.linkedSub_box {σ : Signature} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hU : ModalSys.upOn = true) : Subst.LinkedSub Γ.boxIn θ.box hU := by
  intro _ _
  refine ⟨rfl, Ctx.Le.refl _, fun _ l hl v T _ hv => ?_⟩
  have hl₀ : (θ.box.home hU).topD = some ⟨θ.ty, θ.wit⟩ :=
    SubstStack.top_push (σ := σ) (H := Δ.boxIn.home.getD Ctx.empty) _ _
  obtain rfl : (⟨θ.ty, θ.wit⟩ : SubstLevel σ _) = l := Option.some.inj (hl₀.symm.trans hl)
  rw [SubE.mono_refl]
  have hat : (SubstLevel.toSubstA (⟨θ.ty, θ.wit⟩ : SubstLevel σ Δ)).at = θ.at :=
    Subst.at_congr rfl
  rcases v with _ | ⟨u, st⟩
  · cases hv
  cases st with
  | box =>
      change (θ.at u).unbox = ((SubstLevel.toSubstA _).at u).unbox
      rw [hat]
  | keep =>
      change (θ.at u).keepE = ((SubstLevel.toSubstA _).at u).keepE
      rw [hat]
  | _ => cases hv

/-- The same for a `◇_x` view: its items are the home level's `□` view, weakened. -/
theorem Subst.linkedSub_dia {σ : Signature} {Γ Δ : Ctx} (θ : Subst σ Δ) (x ιx : VarSymb)
    (hU : ModalSys.upOn = true) : Subst.LinkedSub (Γ.diaIn x) (θ.dia x ιx) hU := by
  intro _ _
  refine ⟨rfl, Ctx.le_boxIn_diaIn Δ ιx, fun _ l hl v T _ hv => ?_⟩
  have hl₀ : ((θ.dia x ιx).home hU).topD = some ⟨θ.ty, θ.wit⟩ :=
    SubstStack.top_push (σ := σ) (H := (Δ.diaIn ιx).home.getD Ctx.empty) _ _
  obtain rfl : (⟨θ.ty, θ.wit⟩ : SubstLevel σ _) = l := Option.some.inj (hl₀.symm.trans hl)
  have hat : (SubstLevel.toSubstA (⟨θ.ty, θ.wit⟩ : SubstLevel σ Δ)).at = θ.at :=
    Subst.at_congr rfl
  rcases v with _ | ⟨u, st⟩
  · cases hv
  cases st with
  | box =>
      change (θ.at u).unbox.mono _ = (((SubstLevel.toSubstA _).at u).unbox).mono _
      rw [hat]
  | keep =>
      change (θ.at u).keepE.mono _ = (((SubstLevel.toSubstA _).at u).keepE).mono _
      rw [hat]
  | _ => cases hv

/-- ⭐**A presented flagged view contains its home's `□` view**: a `□` view is it, a `◇_x` view
    includes it, and every other former keeps the flag and the home and only adds. -/
theorem CtxExpr.homeBox : ∀ e : CtxExpr, e.Fresh → e.denote.linked = true →
    e.denote.home.isSome = true → e.denote.homeD.boxIn.Le e.denote
  | .empty, _, h, _ => by cases h
  | .insertFree e _ T, hf, hl, hh =>
      (CtxExpr.homeBox e hf.1 hl hh).trans (Ctx.le_insert hf.2.rf T)
  | .boxIn _, _, _, _ => Ctx.Le.refl _
  | .diaIn e x, _, _, _ => Ctx.le_boxIn_diaIn e.denote x
  | .optIn e k y, hf, hl, hh => by
      cases k
      · exact (CtxExpr.homeBox e hf hl hh).trans (Ctx.le_optInK _ .arrow y)
      · exact (CtxExpr.homeBox e hf hl hh).trans (Ctx.le_optInK _ .ident y)
  | .witAt e _ X, hf, hl, hh => (CtxExpr.homeBox e hf.1 hl hh).trans (Ctx.le_addWit hf.2 X)
  | .up _, _, h, _ => by cases h

theorem Ctx.Presented.homeBox {Γ : Ctx} [h : Γ.Presented] (hl : Γ.linked = true)
    (hh : Γ.home.isSome = true) : Γ.homeD.boxIn.Le Γ := by
  have e := CtxExpr.homeBox h.expr h.fresh
  rw [h.denote_eq] at e
  exact e hl hh

/-- ⭐**A substitution with the identity's homes is linked** when it fixes the home's `□` items,
    at a target flagged where the source is and containing its home's `□` view. -/
theorem Subst.linkedSub_of_idHome {σ : Signature} {Γ Δ : Ctx} {θ : Subst σ Δ}
    (hU : ModalSys.upOn = true) (eθ : HEq (θ.home hU) (SubstStack.id σ Δ.home))
    (hlk : Γ.linked = true → Γ.home.isSome = true → Δ.linked = true)
    (hh : Γ.home.isSome = true → Δ.home.isSome = true)
    (hbox : Δ.linked = true → Δ.home.isSome = true → Δ.homeD.boxIn.Le Δ)
    (hfix : Γ.linked = true → Γ.home.isSome = true →
      ∀ v T, v.lastProj = false → Γ.homeD.boxIn v = some T → θ v = .ren v) :
    Subst.LinkedSub Γ θ hU := by
  intro hl hΓh
  refine ⟨hlk hl hΓh, hbox (hlk hl hΓh) (hh hΓh), fun _ l htop v T hlp hv => ?_⟩
  rw [hfix hl hΓh v T hlp hv]
  rw [eq_of_heq eθ] at htop
  have hid : ∀ (o : Option Ctx) (l : SubstLevel σ (o.getD Ctx.empty)),
      (SubstStack.id σ o).topD = some l →
        l.toSubstA.at = (Subst.idRen (σ := σ) (o.getD Ctx.empty)).at := by
    intro o l h
    cases o with
    | none => cases h
    | some H =>
        rcases H with ⟨_, _, _, _, _ | _, _⟩ <;>
          (obtain rfl := Option.some.inj h; exact Subst.at_congr rfl)
  have hat := hid _ l htop
  rcases v with _ | ⟨u, st⟩
  · cases hv
  cases st with
  | box =>
      change SubE.ren _ = ((l.toSubstA.at u).unbox).mono _
      rw [hat, Subst.at_idRen]
      change SubE.ren _ = SubE.ren u.inner
      rw [VarSymb.inner, if_neg (by rw [ModalSys.keepOnly_false_of_upOn hU]; decide)]
  | keep => exact absurd (Ctx.boxIn_keep hv).1 (by rw [ModalSys.noFour_of_upOn hU]; decide)
  | _ => cases hv

/-- ⭐**Weakening into a presented context is linked** where the flag and a home carry over. -/
theorem Subst.linkedSub_idRen {σ : Signature} {Γ Γ' : Ctx} [Γ'.Presented]
    (hU : ModalSys.upOn = true) (hl : Γ.linked = true → Γ.home.isSome = true → Γ'.linked = true)
    (hh : Γ.home.isSome = true → Γ'.home.isSome = true) :
    Subst.LinkedSub Γ (Subst.idRen (σ := σ) Γ') hU :=
  Subst.linkedSub_of_idHome hU HEq.rfl hl hh (fun hl hh => Ctx.Presented.homeBox hl hh)
    fun _ _ _ _ _ _ => rfl

/-- ⭐**`Proof.subst`'s `⇑` conditions carry over** to a source and a substitution with the same
    homes (a premise's context: an insertion, a view of a possible object), at a target that is
    up-fresh at every home. -/
theorem Subst.UpOK.transfer {σ : Signature} {Γ Γ' Δ Δ' : Ctx} {θ : Subst σ Δ}
    {θ' : Subst σ Δ'} {hU : ModalSys.upOn = true} (h : Subst.UpOK Γ θ hU)
    (eΓ : Γ'.home = Γ.home) (eΔ : Δ'.home = Δ.home) (eθ : HEq (θ'.home hU) (θ.home hU))
    (hfr : Δ'.UpFreshH) (hle : Δ.Le Δ')
    (hat : ∀ v T, v.lastProj = false → Γ.homeD.boxIn v = some T → θ' v = (θ v).mono hle)
    (eΓl : Γ'.linked = Γ.linked := by rfl) (eΔl : Δ'.linked = Δ.linked := by rfl) :
    Subst.UpOK Γ' θ' hU :=
  ⟨h.T, h.F, Ctx.HomeSlots.mk fun _ hH => h.slots.of_home (eΓ ▸ hH), hfr,
    Subst.HomesPresent.of_heq eΓ eΔ eθ h.present, h.linked.transfer eΓl eΓ eΔl hle eΔ eθ hat⟩

/-- ⭐**Substitution in proofs**: a substitution from the context of a proof into a presented
    context sends the proof to a proof of the substituted sequent. -/
def Proof.subst {σ : Signature} : {Γ : Ctx} → {Δs : List (WFF σ Γ 0)} → {φ : WFF σ Γ 0} →
    Proof σ Γ Δs φ → {Γ' : Ctx} → [Γ'.Presented] → {ι : VarSymb → VarSymb} →
    (θ : Subst σ Γ') → (hθ : Subst.Ok Γ θ) → (hc : Subst.Coh ι Γ θ) → (hΓ : Γ.SlotsFrom 0) →
    (_hup : ∀ hU : ModalSys.upOn = true, Subst.UpOK Γ θ hU := by upok_triv) →
    Proof σ Γ' (Δs.map (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots))
      (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots φ)
  | _, _, _, .ax _, _, _, _, _, _, _, _, _ => .ax _
  | _, _, _, .weak _ p, _, _, _, θ, hθ, hc, hΓ, _ => .weak _ (Proof.subst p θ hθ hc hΓ)
  | _, _, _, .contr p, _, _, _, θ, hθ, hc, hΓ, _ => .contr (Proof.subst p θ hθ hc hΓ)
  | _, _, _, .exch Δ₁ Δ₂ p, _, _, ι, θ, hθ, hc, hΓ, _ =>
      Proof.castHyps List.map_append.symm
        (.exch (Δ₁.map (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots))
          (Δ₂.map (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots))
          (Proof.castHyps List.map_append (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, .weak_ctx u T hu p, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      have hle := Ctx.le_insert hu.rf T
      have hΓ₀ := hΓ.of_le hle
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.castHyps
        (by
          rw [List.map_map]
          exact List.map_congr_left fun ψ _ =>
            (WFF.subst_mono hle θ hθ hc hΓ₀ hΓ hΓ' ψ).symm)
        (Proof.conv (WFF.subst_mono hle θ hθ hc hΓ₀ hΓ hΓ' _).symm
          (Proof.subst p θ (hθ.restrict hle) (hc.restrict hle) hΓ₀
            fun hU => (hup hU).transfer rfl rfl HEq.rfl (hup hU).fresh (Ctx.Le.refl _)
              (fun _ _ _ _ => (SubE.mono_refl _ _).symm)))
  | _, _, _, .and_intro p q, _, _, _, θ, hθ, hc, hΓ, _ =>
      .and_intro (Proof.subst p θ hθ hc hΓ) (Proof.subst q θ hθ hc hΓ)
  | _, _, _, .and_elim_l p, _, _, _, θ, hθ, hc, hΓ, _ => .and_elim_l (Proof.subst p θ hθ hc hΓ)
  | _, _, _, .and_elim_r p, _, _, _, θ, hθ, hc, hΓ, _ => .and_elim_r (Proof.subst p θ hθ hc hΓ)
  | _, _, _, .or_intro_l _ p, _, _, _, θ, hθ, hc, hΓ, _ => .or_intro_l _ (Proof.subst p θ hθ hc hΓ)
  | _, _, _, .or_intro_r _ p, _, _, _, θ, hθ, hc, hΓ, _ => .or_intro_r _ (Proof.subst p θ hθ hc hΓ)
  | _, _, _, .or_elim p q r, _, _, _, θ, hθ, hc, hΓ, _ =>
      .or_elim (Proof.subst p θ hθ hc hΓ) (Proof.subst q θ hθ hc hΓ) (Proof.subst r θ hθ hc hΓ)
  | _, _, _, .imp_intro p, _, _, _, θ, hθ, hc, hΓ, _ => .imp_intro (Proof.subst p θ hθ hc hΓ)
  | _, _, _, .imp_elim p q, _, _, _, θ, hθ, hc, hΓ, _ =>
      .imp_elim (Proof.subst p θ hθ hc hΓ) (Proof.subst q θ hθ hc hΓ)
  | _, _, _, .top_intro, _, _, _, _, _, _, _, _ => .top_intro
  | _, _, _, .bot_elim _ p, _, _, _, θ, hθ, hc, hΓ, _ => .bot_elim _ (Proof.subst p θ hθ hc hΓ)
  | _, _, _, .lem _, _, _, _, _, _, _, _, _ => .lem _
  | _, _, _, @Proof.all_intro _ _ _ _ Δs u T hu φ p, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hu' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) := Ctx.Presented.fresh_bound _ le_rfl
      have ih := Proof.subst p (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) T)
        (θ.rename u _ T hu'.rf) (Subst.ok_rename hθ T hu'.rf)
        (Subst.coh_rename hθ hc hu T hu'.rf) (hΓ.insertFree u T)
        fun hU => (hup hU).transfer rfl rfl
          (Subst.mono_home_self θ (Ctx.le_insert hu'.rf T) rfl hU)
          (Ctx.NoSlots.upFreshH hU) (Ctx.le_insert hu'.rf T)
          (fun _ _ _ hv => Subst.rename_ne θ _ _ _ (fun he => by subst he; cases hv))
      Proof.conv (congrArg (WFF.all T) (WFF.subst_bindFree θ hθ hc hΓ hΓ' hu hu' T φ).symm)
        (Proof.all_intro _ T hu'
          (Proof.castHyps
            (by
              rw [List.map_map, List.map_map]
              exact List.map_congr_left fun ψ _ =>
                WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hu' T ψ)
            ih))
  | _, _, _, @Proof.all_elim _ _ _ _ _ T φ _ t p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (WFF.subst_instantiate θ hθ hc hΓ hΓ' t φ).symm
        (Proof.all_elim T (Term.subst ι θ hθ hc t) (Proof.subst p θ hθ hc hΓ))
  | _, _, _, @Proof.ex_intro _ _ _ _ _ T φ _ t p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.ex_intro T (Term.subst ι θ hθ hc t)
        (Proof.conv (WFF.subst_instantiate θ hθ hc hΓ hΓ' t φ) (Proof.subst p θ hθ hc hΓ))
  | _, _, _, @Proof.ex_elim _ _ _ _ Δs u T hu φ ψ p q, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hu' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) := Ctx.Presented.fresh_bound _ le_rfl
      have ihq := Proof.subst q (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) T)
        (θ.rename u _ T hu'.rf) (Subst.ok_rename hθ T hu'.rf)
        (Subst.coh_rename hθ hc hu T hu'.rf) (hΓ.insertFree u T)
        fun hU => (hup hU).transfer rfl rfl
          (Subst.mono_home_self θ (Ctx.le_insert hu'.rf T) rfl hU)
          (Ctx.NoSlots.upFreshH hU) (Ctx.le_insert hu'.rf T)
          (fun _ _ _ hv => Subst.rename_ne θ _ _ _ (fun he => by subst he; cases hv))
      Proof.ex_elim _ T hu'
        (φ := WFF.subst (VarSymb.renameIdx ι u _) (θ.rename u _ T hu'.rf)
          (Subst.ok_rename hθ T hu'.rf) (Subst.coh_rename hθ hc hu T hu'.rf)
          (hΓ.insertFree u T) (hΓ'.insertFree _ T) φ)
        (Proof.conv (congrArg (WFF.ex T) (WFF.subst_bindFree θ hθ hc hΓ hΓ' hu hu' T φ))
          (Proof.subst p θ hθ hc hΓ))
        (Proof.conv (WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hu' T ψ)
          (Proof.castHyps
            (by
              rw [List.map_cons, List.map_map, List.map_map]
              exact congrArg _ (List.map_congr_left fun χ _ =>
                WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hu' T χ))
            ihq))
  | _, _, _, .eq_intro _, _, _, _, _, _, _, _, _ => .eq_intro _
  | _, _, _, @Proof.eq_elim _ _ _ _ _ φ t s p q, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (WFF.subst_instantiate θ hθ hc hΓ hΓ' s φ).symm
        (Proof.eq_elim
          (φ := WFF.subst (VarSymb.shiftSlot ι 0 0) (θ.under 0 0 .Var hΓ'.rf)
            (Subst.ok_under hθ .Var hΓ'.rf) (Subst.coh_under hθ hc hΓ .Var hΓ'.rf)
            (hΓ.insert .Var) (hΓ'.insert .Var) φ)
          (Term.subst ι θ hθ hc t) (Term.subst ι θ hθ hc s) (Proof.subst p θ hθ hc hΓ)
          (Proof.conv (WFF.subst_instantiate θ hθ hc hΓ hΓ' t φ) (Proof.subst q θ hθ hc hΓ)))
  | _, _, _, @Proof.pair_elim _ _ Γ₀ _ A B u₁ u₂ z hu hz₁ hu₁ hu₂ hzf _ φ p, Γ', _, ι, θ, hθ,
      hc, hΓ, hup =>
      have hΓ₀ : Γ₀.SlotsFrom 0 := Ctx.NoSlots.slots
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.castHyps
        (by
          rw [List.map_map]
          exact List.map_congr_left fun χ _ =>
            (WFF.subst_bindPair u₁ u₂ z hu hz₁ hu₁ hu₂ hzf hΓ₀ hΓ' A B θ hθ hc χ).symm)
        (Proof.conv (WFF.subst_bindPair u₁ u₂ z hu hz₁ hu₁ hu₂ hzf hΓ₀ hΓ' A B θ hθ hc φ).symm
          (Proof.subst p (θ.pairSplit u₁ u₂ z) (Subst.ok_pairSplit hzf hθ)
            (Subst.coh_pairSplit hu hz₁ hu₁ hu₂ hzf hθ hc) ((hΓ₀.insertFree u₁ A).insertFree u₂ B)
            fun hU => (hup hU).transfer rfl rfl HEq.rfl (hup hU).fresh (Ctx.Le.refl _)
              (fun v _ _ hv => by
                unfold Subst.pairSplit
                rw [Subst.set_ne _ _ (fun he => by subst he; cases hv),
                  Subst.set_ne _ _ (fun he => by subst he; cases hv), SubE.mono_refl])))
  | _, _, _, .K_box p, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      Proof.castHyps
        (by
          rw [List.map_map, List.map_map]
          rfl)
        (Proof.K_box (Γ := Γ')
          (Proof.subst p θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
            (fun hU => ⟨(hup hU).T, (hup hU).F, Ctx.HomeSlots.boxIn hΓ.toSlotsAt (hup hU).slots,
              (hup hU).fresh.boxIn (hup hU).F, (hup hU).present.box, Subst.linkedSub_box θ hU⟩)))
  | _, _, _, @Proof.K_dia _ _ _ x hx Δ₁ Δ₂ φ ψ p, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hwx : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      have ih := Proof.subst p (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
        (hΓ.diaIn x) (fun hU => ⟨(hup hU).T, (hup hU).F, Ctx.HomeSlots.diaIn hΓ.toSlotsAt (hup
            hU).slots x,
          (hup hU).fresh.diaIn (hup hU).F (ι x), (hup hU).present.dia x (ι x),
          Subst.linkedSub_dia θ x (ι x) hU⟩)
      Proof.castHyps
        (by
          simp only [List.map_cons, List.map_append, List.map_map]
          rfl)
        (Proof.K_dia (Γ := Γ') (ι x) hwx
          (Δ₁ := Δ₁.map (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
            Ctx.NoSlots.slots))
          (Δ₂ := Δ₂.map (WFF.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw)
            (Subst.coh_dia hθ hc hx) (hΓ.diaIn x) Ctx.NoSlots.slots))
          (Proof.castHyps
            (by
              simp only [List.map_cons, List.map_append, List.map_map]
              congr 2
              exact List.map_congr_left fun χ _ =>
                WFF.subst_diaIn_mono θ hθ hc hx hw hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots χ)
            ih))
  | _, _, _, .dia_bot x hx p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hwx : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      .dia_bot (ι x) hwx (Proof.subst p θ hθ hc hΓ)
  | _, _, _, .D_box hD p, _, _, _, θ, hθ, hc, hΓ, _ => .D_box hD (Proof.subst p θ hθ hc hΓ)
  | _, _, _, @Proof.K_opt _ _ _ hO .arrow y hy Δ₁ Δ₂ φ ψ p, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      if hwt : (θ.wit y).isWit = true then
        have hwy : ∃ X, Γ'.wit (ι y) = some X :=
          hy.elim fun X hX => WitE.wit_of (hθ.wit hO y X hX) hwt
            (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free))
        have hθy := hy.elim fun X hX =>
          Subst.ok_optIn hθ hO hX (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)) hwt
        have hcy := hy.elim fun _ hX => Subst.coh_optIn hθ hc hO hX hwt
        have ih := Proof.subst p (θ.optIn y (ι y)) hθy hcy (hΓ.optIn y)
          fun hU => (hup hU).transfer rfl rfl HEq.rfl (Ctx.NoSlots.upFreshH hU)
            (Ctx.le_optIn _ _)
            (fun _ _ _ hv => Subst.optIn_ne θ _ (fun he => by subst he; cases hv))
        Proof.conv (WFF.subst_optx_wit _ _ _ _ _ _ hO y hy φ hwt).symm
          (Proof.castHyps
            (by
              simp only [List.map_cons, List.map_append, List.map_map]
              refine congrArg₂ List.cons (WFF.subst_optx_wit _ _ _ _ _ _ hO y hy ψ hwt).symm ?_
              refine congrArg (fun L => L ++ List.map _ Δ₁) ?_
              exact List.map_congr_left fun χ (_ : χ ∈ Δ₂) =>
                (congrArg WFF.neg (WFF.subst_optx_wit _ _ _ _ _ _ hO y hy χ.neg hwt)).symm)
            (Proof.K_opt (Γ := Γ') hO .arrow (ι y) hwy
              (Δ₁ := Δ₁.map (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots))
              (Δ₂ := Δ₂.map (WFF.subst ι (θ.optIn y (ι y)) hθy hcy (hΓ.optIn y)
                Ctx.NoSlots.slots))
              (Proof.castHyps
                (by
                  obtain ⟨X, hX⟩ := hy
                  simp only [List.map_cons, List.map_append, List.map_map]
                  congr 2
                  exact List.map_congr_left fun χ _ =>
                    WFF.subst_optIn_mono θ hθ hc hO hX hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots
                      hwt χ)
                ih)))
      else if hv : (θ.wit y).isVal = true then
        have hwt₀ : (θ.wit y).isWit = false := Bool.eq_false_iff.mpr hwt
        have hθy := hy.elim fun _ hX => Subst.ok_optVal hθ hO hX hv
        have hcy := hy.elim fun _ hX => Subst.coh_optVal hθ hc hO hX hv
        have ih := Proof.subst p (θ.optVal y) hθy hcy (hΓ.optIn y)
          fun hU => (hup hU).transfer rfl rfl HEq.rfl (hup hU).fresh (Ctx.Le.refl _)
            (fun v _ _ hv => (Subst.optVal_ne θ (fun he => by subst he; cases hv)).trans
              (SubE.mono_refl _ _).symm)
        Proof.conv (WFF.subst_optx_val _ _ _ _ _ _ hO y hy φ hwt₀ hv).symm
          (Proof.castHyps
            (by
              simp only [List.map_cons, List.map_append, List.map_map]
              refine congrArg₂ List.cons
                (WFF.subst_optx_val _ _ _ _ _ _ hO y hy ψ hwt₀ hv).symm ?_
              refine congrArg (fun L => L ++ List.map _ Δ₁) ?_
              exact List.map_congr_left fun χ (_ : χ ∈ Δ₂) =>
                (congrArg WFF.neg (WFF.subst_optx_val _ _ _ _ _ _ hO y hy χ.neg hwt₀ hv)).symm)
            (Proof.dneHyps
              (Δ₂.map (WFF.subst ι (θ.optVal y) hθy hcy (hΓ.optIn y) Ctx.NoSlots.slots))
              (Δ₁.map (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots))
              (Proof.castHyps
                (by
                  obtain ⟨X, hX⟩ := hy
                  simp only [List.map_cons, List.map_append, List.map_map]
                  congr 2
                  exact List.map_congr_left fun χ _ =>
                    WFF.subst_optVal_mono θ hθ hc hO hX hv hΓ Ctx.NoSlots.slots χ)
                ih)))
      else
        have hwt₀ : (θ.wit y).isWit = false := Bool.eq_false_iff.mpr hwt
        have hv₀ : (θ.wit y).isVal = false := Bool.eq_false_iff.mpr hv
        Proof.conv (WFF.subst_optx_absent _ _ _ _ _ _ hO y hy φ hwt₀ hv₀).symm
          (Proof.lookup (List.mem_map.mpr ⟨_, List.mem_cons_self,
            WFF.subst_optx_absent _ _ _ _ _ _ hO y hy ψ hwt₀ hv₀⟩))
  | _, _, _, @Proof.K_opt _ _ _ hO .ident y hy Δ₁ Δ₂ φ ψ p, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      have hwy : ∃ X, Γ'.witT (ι y) = some X :=
        hy.elim fun X hX => by
          obtain ⟨hT, hO', hr⟩ := Ctx.witT_spec hX
          obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ hr) (hc y _ hr [] (by up_free))
          exact ⟨Y, Ctx.witT_of hT hO' hY⟩
      have hθy := hy.elim fun X hX =>
        Subst.ok_optInT hθ hX (hc y _ (Ctx.witT_spec hX).2.2 [] (by up_free))
      have hcy := hy.elim fun _ hX => Subst.coh_optInT hθ hc hX
      have ih := Proof.subst p (θ.optInT y (ι y)) hθy hcy (hΓ.optInT y)
        fun hU => (hup hU).transfer rfl rfl HEq.rfl (Ctx.NoSlots.upFreshH hU)
          (Ctx.le_optInT _ _)
          (fun _ _ _ hv => Subst.optInT_ne θ _ (fun he => by subst he; cases hv))
      Proof.castHyps
        (by
          simp only [List.map_cons, List.map_append, List.map_map]
          rfl)
        (Proof.K_opt (Γ := Γ') hO .ident (ι y) hwy
          (Δ₁ := Δ₁.map (WFF.subst ι θ hθ hc hΓ Ctx.NoSlots.slots))
          (Δ₂ := Δ₂.map (WFF.subst ι (θ.optInT y (ι y)) hθy hcy (hΓ.optInT y)
            Ctx.NoSlots.slots))
          (Proof.castHyps
            (by
              obtain ⟨X, hX⟩ := hy
              simp only [List.map_cons, List.map_append, List.map_map]
              congr 2
              exact List.map_congr_left fun χ _ =>
                WFF.subst_optInT_mono θ hθ hc hX hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots χ)
            ih))
  | _, _, _, .opt_bot hO .arrow y hy p, _, _, ι, θ, hθ, hc, hΓ, _ =>
      if hwt : (θ.wit y).isWit = true then
        .opt_bot hO .arrow (ι y)
          (hy.elim fun X hX => WitE.wit_of (hθ.wit hO y X hX) hwt
            (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)))
          (Proof.conv (WFF.subst_optx_wit _ _ _ _ _ _ hO y hy .bot hwt)
            (Proof.subst p θ hθ hc hΓ))
      else if hv : (θ.wit y).isVal = true then
        Proof.conv (WFF.subst_optx_val _ _ _ _ _ _ hO y hy .bot (Bool.eq_false_iff.mpr hwt) hv)
          (Proof.subst p θ hθ hc hΓ)
      else
        Proof.conv (WFF.subst_optx_absent _ _ _ _ _ _ hO y hy .bot (Bool.eq_false_iff.mpr hwt)
            (Bool.eq_false_iff.mpr hv))
          (Proof.subst p θ hθ hc hΓ)
  | _, _, _, .opt_bot hO .ident y hy p, _, _, ι, θ, hθ, hc, hΓ, _ =>
      .opt_bot hO .ident (ι y)
        (hy.elim fun X hX => by
          obtain ⟨hT, hO', hr⟩ := Ctx.witT_spec hX
          obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ hr) (hc y _ hr [] (by up_free))
          exact ⟨Y, Ctx.witT_of hT hO' hY⟩)
        (Proof.subst p θ hθ hc hΓ)
  | _, _, _, @Proof.opt_reopen _ _ _ _ hO .arrow y hy ψ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      if hwt : (θ.wit y).isWit = true then
        Proof.conv
          (by
            obtain ⟨X, hX, hXd⟩ := hy
            rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ _ hwt]
            exact congrArg (WFF.optx hO .arrow (ι y) _)
              (WFF.subst_optIn_mono θ hθ hc hO hX hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots hwt
                ψ).symm)
          (Proof.opt_reopen hO .arrow (ι y)
            (hy.elim fun X h => hc.openedTo hO y X (ι y) h.1 h.2
              (hc.wit hO y X h.1 [] (WitE.lands_nil hwt) (by up_free)) hwt)
            (Proof.subst p θ hθ hc hΓ))
      else
        have hv : (θ.wit y).isVal = true := hy.elim fun X h =>
          (Subst.isWit_or_isVal_of_opened hθ hc hO h.1 h.2).resolve_left hwt
        Proof.conv
          (by
            obtain ⟨X, hX, hXd⟩ := hy
            rw [WFF.subst_optx_val _ _ _ _ _ _ hO y _ _ (Bool.eq_false_iff.mpr hwt) hv]
            exact (WFF.subst_optVal_mono θ hθ hc hO hX hv hΓ Ctx.NoSlots.slots ψ).symm)
          (Proof.subst p θ hθ hc hΓ)
  | _, _, _, @Proof.opt_reopen _ _ _ _ hO .ident y hy ψ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      Proof.conv
        (by
          obtain ⟨X, hX, hXd⟩ := hy
          exact congrArg (WFF.optx hO .ident (ι y) _)
            (WFF.subst_optInT_mono θ hθ hc hX hΓ Ctx.NoSlots.slots Ctx.NoSlots.slots ψ).symm)
        (Proof.opt_reopen hO .ident (ι y)
          (hy.elim fun X h =>
            hc.openedToT y X (ι y) h.1 h.2 (hc y _ (Ctx.witT_spec h.1).2.2 [] (by up_free)))
          (Proof.subst p θ hθ hc hΓ))
  | _, _, _, @Proof.dia_opt _ _ _ _ hO u hu φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hw : (θ.at u).idxAlong [] = ι u := hu.elim fun _ hX => hc u _ hX [] (by up_free)
      have hwu : ∃ X, Γ'.ref (ι u) = some (.VTypeDia X) :=
        hu.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      Proof.conv (WFF.subst_diaOpt θ hθ hc hO hu hw hwu hΓ Ctx.NoSlots.slots φ).symm
        (Proof.dia_opt hO (ι u) hwu (Proof.subst p θ hθ hc hΓ))
  | _, _, _, @Proof.opt_dia _ _ _ _ hO u hu φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hw : (θ.at u).idxAlong [] = ι u := hu.elim fun _ hX => hc u _ hX [] (by up_free)
      have hwu : ∃ X, Γ'.ref (ι u) = some (.VTypeDia X) :=
        hu.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      Proof.opt_dia hO (ι u) hwu (Proof.conv
        (WFF.subst_diaOpt θ hθ hc hO hu hw hwu hΓ Ctx.NoSlots.slots φ)
        (Proof.subst p θ hθ hc hΓ))
  | _, _, _, .D_ex hDS, _, _, _, _, _, _, _, _ => .D_ex hDS
  | _, _, _, .B_dia hB ψ p, _, _, _, θ, hθ, hc, hΓ, _ =>
      Proof.conv
        (WFF.subst_mono_empty (Ctx.empty_le _) (Ctx.empty_le _) θ hθ hc hΓ Ctx.NoSlots.slots
          ψ).symm
        (.B_dia hB ψ (Proof.conv
          ((congrArg (WFF.subst _ θ hθ hc hΓ Ctx.NoSlots.slots) (WFF.diaBox_closed _ ψ)).trans
            ((WFF.subst_mono_empty _ _ θ hθ hc hΓ Ctx.NoSlots.slots _).trans
              (WFF.diaBox_closed _ ψ).symm))
          (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.T_box _ _ _ _ hT _ φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      Proof.conv
        (WFF.collapse_subst (Ctx.collapses_boxIn_self hT _) (Ctx.collapses_boxIn_self hT Γ')
          θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) θ hθ hc hΓ.boxIn hΓ Ctx.NoSlots.slots
          Ctx.NoSlots.slots (Subst.corr_box_self hT hθ) φ fun _ => Subst.corrW_box_self hT hθ)
        (Proof.T_box hT (Proof.subst p θ hθ hc hΓ))
  | _, _, _, @Proof.four_box _ _ _ _ hF _ φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      Proof.conv
        (congrArg (fun χ => WFF.box (WFF.box χ))
          (WFF.shift_subst (Ctx.shifts_boxIn_boxIn hF _) (Ctx.shifts_boxIn_boxIn hF Γ')
            θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) θ.box.box
            (Subst.ok_box (Subst.ok_box hθ)) (Subst.coh_box (Subst.ok_box hθ) (Subst.coh_box hθ hc))
            hΓ.boxIn hΓ.boxIn.boxIn Ctx.NoSlots.slots Ctx.NoSlots.slots
            (Subst.shiftCorr_box_box hF hθ) φ fun _ => Subst.shiftCorrW_box_box hF hθ))
        (Proof.four_box hF (Proof.subst p θ hθ hc hΓ))
  | _, _, _, @Proof.four_dia _ _ Γ _ hF _ x hx φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hy : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      have hk₂ : ι (.step x .keep) = .step (ι x) .keep :=
        hx.elim fun _ hX => Subst.coh_keep_dia hθ hc hX
      have hwk : (θ.box.at (.step x .keep)).idxAlong [] = .step (ι x) .keep :=
        hx.elim fun _ hX => Subst.idx_box_keep_dia hF hθ hc hX
      Proof.conv
        (congrArg (fun χ => WFF.box (WFF.neg χ))
          ((WFF.subst_dia θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
            Ctx.NoSlots.slots (Ctx.exists_keep_dia hF hx) _ hk₂ (Ctx.exists_keep_dia hF hy)
            (Subst.ok_dia (Subst.ok_box hθ) (Ctx.exists_keep_dia hF hx) hwk)
            (hk₂ ▸ Subst.coh_dia (Subst.ok_box hθ) (Subst.coh_box hθ hc)
              (Ctx.exists_keep_dia hF hx))
            Ctx.NoSlots.slots
            (WFF.shift (Ctx.shifts_diaIn_keep hF Γ x) Ctx.NoSlots.slots φ).neg).trans
            (congrArg (fun χ => WFF.dia _ _ (WFF.neg χ))
              (WFF.shift_subst (Ctx.shifts_diaIn_keep hF Γ x)
                (Ctx.shifts_diaIn_keep hF Γ' (ι x)) (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw)
                (Subst.coh_dia hθ hc hx) _ _ _ (hΓ.diaIn x) Ctx.NoSlots.slots
                Ctx.NoSlots.slots Ctx.NoSlots.slots
                (Subst.shiftCorr_dia_keep hF hθ hx hw) φ
                fun _ => Subst.shiftCorrW_dia_keep hF hθ x (ι x))).symm).symm)
        (Proof.four_dia hF hy (Proof.subst p θ hθ hc hΓ))
  | _, _, _, @Proof.five_box _ _ _ _ hF hV _ φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      Proof.five_box hF hV (Proof.conv
        (congrArg (fun χ => WFF.neg (WFF.box (WFF.neg (WFF.box χ))))
          (WFF.shift_subst (Ctx.shifts_boxIn_boxIn hF _) (Ctx.shifts_boxIn_boxIn hF Γ')
            θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) θ.box.box
            (Subst.ok_box (Subst.ok_box hθ)) (Subst.coh_box (Subst.ok_box hθ) (Subst.coh_box hθ hc))
            hΓ.boxIn hΓ.boxIn.boxIn Ctx.NoSlots.slots Ctx.NoSlots.slots
            (Subst.shiftCorr_box_box hF hθ) φ).symm)
        (Proof.subst p θ hθ hc hΓ))
  | _, _, _, @Proof.five_dia _ _ Γ _ hF hV _ x hx φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hy : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      have hk₂ : ι (.step x .keep) = .step (ι x) .keep :=
        hx.elim fun _ hX => Subst.coh_keep_dia hθ hc hX
      have hwk : (θ.box.at (.step x .keep)).idxAlong [] = .step (ι x) .keep :=
        hx.elim fun _ hX => Subst.idx_box_keep_dia hF hθ hc hX
      Proof.conv
        (congrArg WFF.box
          ((WFF.subst_dia θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
            Ctx.NoSlots.slots (Ctx.exists_keep_dia hF hx) _ hk₂ (Ctx.exists_keep_dia hF hy)
            (Subst.ok_dia (Subst.ok_box hθ) (Ctx.exists_keep_dia hF hx) hwk)
            (hk₂ ▸ Subst.coh_dia (Subst.ok_box hθ) (Subst.coh_box hθ hc)
              (Ctx.exists_keep_dia hF hx))
            Ctx.NoSlots.slots
            (WFF.shift (Ctx.shifts_diaIn_keep hF Γ x) Ctx.NoSlots.slots φ)).trans
            (congrArg (fun χ => WFF.dia _ _ χ)
              (WFF.shift_subst (Ctx.shifts_diaIn_keep hF Γ x)
                (Ctx.shifts_diaIn_keep hF Γ' (ι x)) (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw)
                (Subst.coh_dia hθ hc hx) _ _ _ (hΓ.diaIn x) Ctx.NoSlots.slots
                Ctx.NoSlots.slots Ctx.NoSlots.slots
                (Subst.shiftCorr_dia_keep hF hθ hx hw) φ)).symm).symm)
        (Proof.five_dia hF hV hy (Proof.subst p θ hθ hc hΓ))
  | _, _, _, @Proof.five_refl _ _ Γ _ Δ hF hV hN O T hT φ, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      Proof.conv (WFF.subst_fiveRefl θ hθ hc hΓ Ctx.NoSlots.slots hF hT O φ).symm
        (Proof.five_refl hF hV hN (O.subst θ hθ hc) hT _)
  | _, _, _, @Proof.five_diaL _ _ Γ _ _ hV hN y hy A a h χ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have hy' : ∃ X, Γ'.ref (ι y) = some (.VTypeDia X) :=
        hy.elim fun _ hY => SubE.ref_witness (Subst.okRef_at hθ hY) hw
      Proof.conv (WFF.link_congr' hV hN rfl
          (WFF.subst_sideDia θ hθ hc hΓ Ctx.NoSlots.slots χ).symm)
        (Proof.five_diaL hV hN (ι y) hy'
          (Term.subst ι (θ.dia y (ι y)) (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) h) χ
          (Proof.conv
            ((WFF.subst_dia θ hθ hc hΓ Ctx.NoSlots.slots hy (ι y) rfl hy'
              (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) Ctx.NoSlots.slots
              (WFF.holeAt _ h χ)).trans
              (congrArg (WFF.dia (ι y) hy') (WFF.subst_holeAt _ _ _ _ _ h χ)))
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.five_dia_backL _ _ Γ _ _ hV hN y hy A a h χ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have hy' : ∃ X, Γ'.ref (ι y) = some (.VTypeDia X) :=
        hy.elim fun _ hY => SubE.ref_witness (Subst.okRef_at hθ hY) hw
      Proof.conv
        ((WFF.subst_dia θ hθ hc hΓ Ctx.NoSlots.slots hy (ι y) rfl hy'
          (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) Ctx.NoSlots.slots
          (WFF.holeAt _ h χ)).trans
          (congrArg (WFF.dia (ι y) hy') (WFF.subst_holeAt _ _ _ _ _ h χ))).symm
        (Proof.five_dia_backL hV hN (ι y) hy'
          (Term.subst ι (θ.dia y (ι y)) (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) h) χ
          (Proof.conv (congrArg WFF.neg (WFF.link_congr' hV hN rfl
              (congrArg WFF.neg (WFF.subst_sideDia θ hθ hc hΓ Ctx.NoSlots.slots χ))))
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.five_gatherL _ _ Γ _ _ hV hN hS h5 O B D a t χ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hr := (Ctx.NoSlots.slots (Γ := Γ')).rf
      have hv := (OutLeg.slotsFrom (Ctx.NoSlots.slots (Γ := Γ')) (O.subst θ hθ hc)).rf
      have hv₁ := ((OutLeg.slotsFrom (Ctx.NoSlots.slots (Γ := Γ')) (O.subst θ hθ hc)).insert
        D.ty).rf
      have hθv := Subst.ok_under (O.viewOk θ hθ hc) D.ty hv
      have hcv := Subst.coh_under (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)
        (OutLeg.slotsFrom hΓ O) D.ty hv
      have hat : (((O.viewSubst θ hθ hc).under 0 0 D.ty hv).under 1 1 (.VTypeBox B) hv₁).at
          (.root (.bnd 0)) = .ren (.root (.bnd 0)) := by
        rw [Subst.at_nonproj _ rfl,
          show (((O.viewSubst θ hθ hc).under 0 0 D.ty hv).under 1 1 (.VTypeBox B) hv₁)
              (.root (.bnd 0)) =
            (((O.viewSubst θ hθ hc).under 0 0 D.ty hv) (.root (.bnd 0))).mono
              (Ctx.le_insert hv₁ _) from if_neg (c := VarSymb.root (.bnd 0) = .root (.bnd 1))
                (t := SubE.ren (.root (.bnd 1))) (by simp),
          Subst.under_slot]
        rfl
      have hbody : WFF.subst (VarSymb.shiftSlot ι 0 0) ((O.viewSubst θ hθ hc).under 0 0 D.ty hv)
          hθv hcv ((OutLeg.slotsFrom hΓ O).insert _)
          ((OutLeg.slotsFrom (Ctx.NoSlots.slots (Γ := Γ')) (O.subst θ hθ hc)).insert _)
          (.ex (.VTypeBox B) (WFF.linkHoleN hV hN
            (((OutLeg.slotsFrom Ctx.NoSlots.slots O).insert _).insert _) (.root (.bnd 1))
            (Ctx.ref_insert_root _ _ _)
            (Term.mono (Ctx.le_insert ((OutLeg.slotsFrom Ctx.NoSlots.slots O).insert _).rf _)
              (Term.eta (.root (.bnd 0)) D.ty (Ctx.ref_insert_root _ _ _))) χ)) =
          .ex (.VTypeBox B) (WFF.linkHoleN hV hN
            (((OutLeg.slotsFrom (Ctx.NoSlots.slots (Γ := Γ')) (O.subst θ hθ hc)).insert _).insert
              _) (.root (.bnd 1)) (Ctx.ref_insert_root _ _ _)
            (Term.mono (Ctx.le_insert ((OutLeg.slotsFrom (Ctx.NoSlots.slots (Γ := Γ'))
              (O.subst θ hθ hc)).insert _).rf _)
              (Term.eta (.root (.bnd 0)) D.ty (Ctx.ref_insert_root _ _ _))) χ) := by
        simp only [WFF.subst]
        exact congrArg _ ((WFF.subst_linkHoleN hV hN
                  (((O.viewSubst θ hθ hc).under 0 0 D.ty hv).under 1 1 (.VTypeBox B) hv₁)
                  (Subst.ok_under hθv _ hv₁)
                  (Subst.coh_under hθv hcv ((OutLeg.slotsFrom hΓ O).insert _) _ hv₁)
                  (((OutLeg.slotsFrom hΓ O).insert _).insert _)
                  (((OutLeg.slotsFrom (Ctx.NoSlots.slots (Γ := Γ')) (O.subst θ hθ hc)).insert
                    _).insert _)
                  (.root (.bnd 1)) (.root (.bnd 1)) (Ctx.ref_insert_root _ _ _)
                  (Ctx.ref_insert_root _ _ _) (Subst.under_at_slot _ _ _ _ _)
                  (Term.mono
                    (Ctx.le_insert ((OutLeg.slotsFrom Ctx.NoSlots.slots O).insert _).rf _)
                    (Term.eta (.root (.bnd 0)) D.ty (Ctx.ref_insert_root _ _ _))) χ).trans
                  (WFF.linkHoleN_congr hV hN _ _ _ (Term.subst_mono_eta_ren
                    (Ctx.le_insert ((OutLeg.slotsFrom Ctx.NoSlots.slots O).insert D.ty).rf
                      (.VTypeBox B))
                    (Ctx.le_insert ((OutLeg.slotsFrom (Ctx.NoSlots.slots (Γ := Γ'))
                      (O.subst θ hθ hc)).insert D.ty).rf (.VTypeBox B)) _ _ _ D.ty
                    _ _ (Ctx.ref_insert_root _ _ _) (Ctx.ref_insert_root _ _ _) hat) χ))
      Proof.conv
        (congrArg (WFF.ex _) ((WFF.subst_linkHoleN hV hN (θ.under 0 0 (.VTypeBox B) hr)
          (Subst.ok_under hθ _ hr) (Subst.coh_under hθ hc hΓ _ hr) (hΓ.insert _)
          ((Ctx.NoSlots.slots (Γ := Γ')).insert _) (.root (.bnd 0)) (.root (.bnd 0))
          (Ctx.ref_insert_root _ _ _) (Ctx.ref_insert_root _ _ _)
          (Subst.under_at_slot _ _ _ _ _) _ χ).trans
          (WFF.linkHoleN_congr hV hN _ _ _ (Term.subst_under_mono θ hθ hc hΓ
            Ctx.NoSlots.slots _ t) χ))).symm
        (Proof.five_gatherL hV hN hS h5 (O.subst θ hθ hc) (Term.subst ι θ hθ hc t) χ
          (Proof.conv ((OutLeg.subst_linkDia hV hN θ hθ hc hΓ Ctx.NoSlots.slots O t
              (.ex (.VTypeBox B) (WFF.linkHoleN hV hN
                (((OutLeg.slotsFrom Ctx.NoSlots.slots O).insert _).insert _) (.root (.bnd 1))
                (Ctx.ref_insert_root _ _ _)
                (Term.mono (Ctx.le_insert ((OutLeg.slotsFrom Ctx.NoSlots.slots O).insert _).rf _)
                  (Term.eta (.root (.bnd 0)) D.ty (Ctx.ref_insert_root _ _ _))) χ))).trans
              (congrArg (OutLeg.linkDia hV hN (O.subst θ hθ hc) (Term.subst ι θ hθ hc t)) hbody))
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.five_reflL _ _ Γ _ _ hV hN hS B D χ, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      Proof.conv (WFF.subst_mono_empty _ (Ctx.empty_le Γ') θ hθ hc hΓ Ctx.NoSlots.slots _).symm
        (Proof.five_reflL hV hN hS χ)
  | _, _, _, @Proof.link_K _ _ Γ _ hV hN D a t u hu Δs φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hu' : Γ'.boxIn.RootFresh (.free (Ctx.Presented.bound Γ'.boxIn)) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ih := Proof.subst p (Γ' := Γ'.boxIn.insert (.free (Ctx.Presented.bound Γ'.boxIn)) D.ty)
        (θ.box.rename u _ D.ty hu'.rf) (Subst.ok_rename (Subst.ok_box hθ) D.ty hu'.rf)
        (Subst.coh_rename (Subst.ok_box hθ) (Subst.coh_box hθ hc) hu D.ty hu'.rf)
        (hΓ.boxIn.insertFree u D.ty)
      Proof.castHyps
        (by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun ψ _ => congrArg (WFF.link hV hN _)
            (WFF.subst_bindFree θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
              hΓ'.boxIn hu hu' D.ty ψ).symm)
        (Proof.conv (congrArg (WFF.link hV hN _)
            (WFF.subst_bindFree θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
              hΓ'.boxIn hu hu' D.ty φ)).symm
          (Proof.link_K hV hN (Term.subst ι θ hθ hc t) _ hu' ih))
  | _, _, _, @Proof.linkx_K _ _ Γ _ hV hN y hy D a t u hu Δ₁ Δ₂ φ ψ p, Γ', _, ι, θ, hθ, hc,
      hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have hwy : ∃ Y, Γ'.ref (ι y) = some (.VTypeDia Y) :=
        hy.elim fun _ hY => SubE.ref_witness (Subst.okRef_at hθ hY) hw
      have hu' : (Γ'.diaIn (ι y)).RootFresh (.free (Ctx.Presented.bound (Γ'.diaIn (ι y)))) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have hub' := hu'.of_le (Ctx.le_boxIn_diaIn Γ' (ι y))
      have hub := hu.of_le (Ctx.le_boxIn_diaIn Γ y)
      have hθd := Subst.ok_dia hθ hy hw
      have hcd := Subst.coh_dia hθ hc hy
      have ih := Proof.subst p
        (Γ' := (Γ'.diaIn (ι y)).insert (.free (Ctx.Presented.bound (Γ'.diaIn (ι y)))) D.ty)
        ((θ.dia y (ι y)).rename u _ D.ty hu'.rf) (Subst.ok_rename hθd D.ty hu'.rf)
        (Subst.coh_rename hθd hcd hu D.ty hu'.rf) ((hΓ.diaIn y).insertFree u D.ty)
      Proof.castHyps
        (by
          simp only [List.map_cons, List.map_append, List.map_map]
          congr 1
          · exact congrArg (WFF.linkx hV hN (ι y) hwy _)
              (WFF.subst_bindFree (θ.dia y (ι y)) hθd hcd (hΓ.diaIn y) (hΓ'.diaIn (ι y)) hu hu'
                D.ty ψ).symm
          · congr 1
            · exact List.map_congr_left fun χ _ => congrArg (fun Φ => WFF.neg
                (WFF.linkx hV hN (ι y) hwy (Term.subst ι θ hθ hc t) (WFF.neg Φ)))
                (WFF.subst_bindFree (θ.dia y (ι y)) hθd hcd (hΓ.diaIn y) (hΓ'.diaIn (ι y)) hu
                  hu' D.ty χ).symm
            · exact List.map_congr_left fun χ _ => congrArg (WFF.link hV hN _)
                (WFF.subst_bindFree θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
                  hΓ'.boxIn hub hub' D.ty χ).symm)
        (Proof.conv (congrArg (WFF.linkx hV hN (ι y) hwy _)
            (WFF.subst_bindFree (θ.dia y (ι y)) hθd hcd (hΓ.diaIn y) (hΓ'.diaIn (ι y)) hu hu'
              D.ty φ)).symm
          (Proof.linkx_K hV hN (ι y) hwy (Term.subst ι θ hθ hc t) _ hu'
            (Δ₁ := Δ₁.map (WFF.subst (VarSymb.renameIdx ι u _) (θ.box.rename u _ D.ty hub'.rf)
              (Subst.ok_rename (Subst.ok_box hθ) D.ty hub'.rf)
              (Subst.coh_rename (Subst.ok_box hθ) (Subst.coh_box hθ hc) hub D.ty hub'.rf)
              (hΓ.boxIn.insertFree u D.ty) (hΓ'.boxIn.insertFree _ D.ty)))
            (Δ₂ := Δ₂.map (WFF.subst (VarSymb.renameIdx ι u _)
              ((θ.dia y (ι y)).rename u _ D.ty hu'.rf) (Subst.ok_rename hθd D.ty hu'.rf)
              (Subst.coh_rename hθd hcd hu D.ty hu'.rf) ((hΓ.diaIn y).insertFree u D.ty)
              ((hΓ'.diaIn (ι y)).insertFree _ D.ty)))
            (Proof.castHyps
              (by
                simp only [List.map_cons, List.map_append, List.map_map]
                congr 2
                exact List.map_congr_left fun χ _ =>
                  WFF.subst_diaIn_mono_rename θ hθ hc hy hw hΓ hΓ'.boxIn (hΓ'.diaIn (ι y)) hub hu
                    hub' hu' D.ty χ)
              ih)))
  | _, _, _, @Proof.link_map _ _ Γ _ _ hV hN O D E f a t Φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv ((OutLeg.subst_linkL hV hN θ hθ hc hΓ hΓ' O _ Φ).trans
          (OutLeg.linkL_congr hV hN _ (Term.subst_holeRead_sig θ hθ hc t f.hole.2) _)).symm
        (Proof.link_map hV hN (O.subst θ hθ hc) f (Term.subst ι θ hθ hc t) _
          (Proof.conv ((OutLeg.subst_linkL hV hN θ hθ hc hΓ hΓ' O t _).trans
            (congrArg (OutLeg.linkL hV hN (O.subst θ hθ hc) (Term.subst ι θ hθ hc t))
              ((WFF.subst_bodyRepl (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)
                  _ Φ).trans
                (WFF.bodyRepl_congr (Term.subst_under_closed (O.viewSubst θ hθ hc)
                  (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc) (OutLeg.slotsFrom hΓ O)
                  (OutLeg.slotsFrom hΓ' _) f.hole.2) _))))
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.link_comap _ _ Γ _ _ hV hN O D E f a t Φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv ((OutLeg.subst_linkL hV hN θ hθ hc hΓ hΓ' O t _).trans
            (congrArg (OutLeg.linkL hV hN (O.subst θ hθ hc) (Term.subst ι θ hθ hc t))
              ((WFF.subst_bodyRepl (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)
                  _ Φ).trans
                (WFF.bodyRepl_congr (Term.subst_under_closed (O.viewSubst θ hθ hc)
                  (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc) (OutLeg.slotsFrom hΓ O)
                  (OutLeg.slotsFrom hΓ' _) f.hole.2) _)))).symm
        (Proof.link_comap hV hN (O.subst θ hθ hc) f (Term.subst ι θ hθ hc t) _
          (Proof.conv ((OutLeg.subst_linkL hV hN θ hθ hc hΓ hΓ' O _ Φ).trans
              (OutLeg.linkL_congr hV hN _ (Term.subst_holeRead_sig θ hθ hc t f.hole.2) _))
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.link_oneI _ _ Γ _ _ hV hN O Φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (OutLeg.subst_linkL hV hN θ hθ hc hΓ hΓ' O (D := .one) .unit Φ).symm
        (Proof.link_oneI hV hN (O.subst θ hθ hc) _
          (Proof.conv ((OutLeg.subst_prim θ hθ hc hΓ hΓ' O _).trans
              (congrArg (OutLeg.prim (O.subst θ hθ hc))
                (WFF.subst_instantiate (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc)
                  (O.viewCoh θ hθ hc) (OutLeg.slotsFrom hΓ O) (OutLeg.slotsFrom hΓ' _) .unit Φ)))
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.link_oneE _ _ Γ _ _ hV hN O Φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv ((OutLeg.subst_prim θ hθ hc hΓ hΓ' O _).trans
          (congrArg (OutLeg.prim (O.subst θ hθ hc))
            (WFF.subst_instantiate (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc)
              (O.viewCoh θ hθ hc) (OutLeg.slotsFrom hΓ O) (OutLeg.slotsFrom hΓ' _) .unit Φ))).symm
        (Proof.link_oneE hV hN (O.subst θ hθ hc) _
          (Proof.conv (OutLeg.subst_linkL hV hN θ hθ hc hΓ hΓ' O (D := .one) .unit Φ)
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.five_boxL _ _ Γ _ _ hV hN hS D a t χ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hr := (Ctx.NoSlots.slots (Γ := Γ')).boxIn.rf
      Proof.conv (WFF.subst_linkHole hV hN θ hθ hc hΓ Ctx.NoSlots.slots t χ).symm
        (Proof.five_boxL hV hN hS (Term.subst ι θ hθ hc t) χ
          (Proof.conv (congrArg WFF.neg (WFF.link_congr' hV hN rfl (congrArg WFF.neg
              ((WFF.subst_linkHole hV hN (θ.box.under 0 0 D.ty hr)
                (Subst.ok_under (Subst.ok_box hθ) _ hr)
                (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hr)
                (hΓ.boxIn.insert _) ((Ctx.NoSlots.slots (Γ := Γ')).boxIn.insert _)
                (Term.eta (.root (.bnd 0)) D.ty (Ctx.ref_insert_root _ _ _)) χ).trans
                (WFF.linkHole_congr hV hN _ (Term.subst_eta_renAt _ _ _ D.ty _ _ _ _
                  (Subst.under_at_slot _ _ _ _ _)) χ)))))
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.here_keep _ _ Γ _ Δ hT hF x hx A a bd hO, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hy : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      Proof.conv (WFF.subst_hereKeep hT hF θ hθ hc hΓ hx hw hy bd hO).symm
        (Proof.here_keep hT hF (ι x) hy _ hO)
  | _, _, _, @Proof.keep_lift _ _ Γ _ Δ hF T hl O φ c cfr ψ p q, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hu' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ihq := Proof.subst q (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) T)
        (θ.rename c _ T hu'.rf) (Subst.ok_rename hθ T hu'.rf)
        (Subst.coh_rename hθ hc cfr T hu'.rf) (hΓ.insertFree c T)
      Proof.keep_lift hF hl (O.subst θ hθ hc) (OutLeg.bodySubst θ hθ hc hΓ hΓ' O φ) _ hu'
        (Proof.conv (OutLeg.subst_dia θ hθ hc hΓ hΓ' O (WFF.ex T φ))
          (Proof.subst p θ hθ hc hΓ))
        (Proof.conv (WFF.subst_weaken_rename θ hθ hc hΓ hΓ' cfr hu' T ψ)
          (Proof.castHyps
            (by
              rw [List.map_cons, List.map_map, List.map_map]
              exact congrArg₂ List.cons
                (WFF.subst_liftRead_rename θ hθ hc hΓ hΓ' cfr hu' hF
                  (VarType.liftable_of_R hl) O φ)
                (List.map_congr_left fun χ _ =>
                  WFF.subst_weaken_rename θ hθ hc hΓ hΓ' cfr hu' T χ))
            ihq))
  | _, _, _, @Proof.T_dia _ _ _ _ hT hS A _ t c hcf _ _ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hcf' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ih := Proof.subst p (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) (.VTypeDia A))
        (θ.renameTm c _ (.VTypeDia A) hcf'.rf) (Subst.ok_renameTm hθ (.VTypeDia A) hcf'.rf)
        (Subst.coh_renameTm hθ hc hcf (.VTypeDia A) hcf'.rf) (hΓ.insertFree c (.VTypeDia A))
      Proof.T_dia hT hS A (Term.subst ι θ hθ hc t) (Ctx.Presented.bound Γ') hcf'
        (Proof.castHyps
          (by
            simp only [List.map_cons, List.map_map, Function.comp_def]
            exact congrArg₂ List.cons
              (WFF.subst_realHyp_renameTm hT θ hθ hc hΓ hΓ' hcf hcf' t)
              (List.map_congr_left fun χ _ =>
                WFF.subst_weaken_renameTm θ hθ hc hΓ hΓ' hcf hcf' (.VTypeDia A) χ))
          (Proof.conv (WFF.subst_weaken_renameTm θ hθ hc hΓ hΓ' hcf hcf' (.VTypeDia A) _) ih))
  | _, _, _, @Proof.T_nec _ _ _ _ hT hS hO A _ t c hcf _ _ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hcf' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ih := Proof.subst p (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) (.VTypeBox A))
        (θ.renameTm c _ (.VTypeBox A) hcf'.rf) (Subst.ok_renameTm hθ (.VTypeBox A) hcf'.rf)
        (Subst.coh_renameTm hθ hc hcf (.VTypeBox A) hcf'.rf) (hΓ.insertFree c (.VTypeBox A))
      Proof.T_nec hT hS hO A (Term.subst ι θ hθ hc t) (Ctx.Presented.bound Γ') hcf'
        (Proof.castHyps
          (by
            simp only [List.map_cons, List.map_map, Function.comp_def]
            exact congrArg₂ List.cons
              (WFF.subst_necHyp_renameTm hT hO θ hθ hc hΓ hΓ' hcf hcf' t)
              (List.map_congr_left fun χ _ =>
                WFF.subst_weaken_renameTm θ hθ hc hΓ hΓ' hcf hcf' (.VTypeBox A) χ))
          (Proof.conv (WFF.subst_weaken_renameTm θ hθ hc hΓ hΓ' hcf hcf' (.VTypeBox A) _) ih))
  | _, _, _, @Proof.here_elim _ _ Γ _ _ hT hO x hx A a t a₁ bd ψ ph pb, Γ', _, ι, θ, hθ, hc,
      hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hy : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      Proof.conv (WFF.subst_hereRead hT θ hθ hc hΓ hΓ' t ψ).symm
        (Proof.here_elim hT (ι x) hy (Term.subst ι θ hθ hc t)
          (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) bd) _
          (Proof.subst ph θ hθ hc hΓ)
          (Proof.conv (congrArg (WFF.boxx (ι x) hy)
            (WFF.subst_viewReadTm θ hθ hc hΓ hΓ' (ι x) (Subst.ok_dia hθ hx hw)
              (Subst.coh_dia hθ hc hx) (hΓ'.diaIn (ι x)) bd ψ))
            (Proof.subst pb θ hθ hc hΓ)))
  | _, _, _, @Proof.here_intro _ _ Γ _ _ hT hO x hx A a t a₁ bd ψ ph pr, Γ', _, ι, θ, hθ, hc,
      hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hy : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      Proof.conv (congrArg (WFF.dia (ι x) hy)
          (WFF.subst_viewReadTm θ hθ hc hΓ hΓ' (ι x) (Subst.ok_dia hθ hx hw)
            (Subst.coh_dia hθ hc hx) (hΓ'.diaIn (ι x)) bd ψ).symm)
        (Proof.here_intro hT (ι x) hy (Term.subst ι θ hθ hc t)
          (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) bd) _
          (Proof.subst ph θ hθ hc hΓ)
          (Proof.conv (WFF.subst_hereRead hT θ hθ hc hΓ hΓ' t ψ) (Proof.subst pr θ hθ hc hΓ)))
  | _, _, _, @Proof.here_beta _ _ Γ _ _ hT hO x hx A a t a₁ bd B b s ph, Γ', _, ι, θ, hθ,
      hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hy : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      Proof.conv
        (WFF.here_congr hT
          (sig_diatm
            (Term.subst_viewReadTm_sig θ hθ hc hΓ hΓ' (ι x) (Subst.ok_dia hθ hx hw)
              (Subst.coh_dia hθ hc hx) (hΓ'.diaIn (ι x)) bd s).symm)
          (Term.subst_hereRead_sig hT θ hθ hc hΓ hΓ' t s).symm)
        (Proof.here_beta hT (ι x) hy (Term.subst ι θ hθ hc t)
          (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) bd) _
          (Proof.subst ph θ hθ hc hΓ))
  | _, _, _, @Proof.here_name _ _ Γ _ _ hT hO x hx B β bd p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hy : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      Proof.conv (WFF.subst_hereEx hT θ hθ hc hΓ hΓ' (Term.diatm x hx bd)).symm
        (Proof.here_name hT (ι x) hy
          (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) bd)
          (Proof.subst p θ hθ hc hΓ))
  | _, _, _, @Proof.here_subst _ _ Γ _ _ hT hO A b s a a' t t' φ ph ph' pf, Γ', _, ι, θ, hθ, hc,
      hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (WFF.subst_instantiate θ hθ hc hΓ hΓ' t' φ).symm
        (Proof.here_subst hT (Term.subst ι θ hθ hc s) (Term.subst ι θ hθ hc t)
          (Term.subst ι θ hθ hc t') _ (Proof.subst ph θ hθ hc hΓ) (Proof.subst ph' θ hθ hc hΓ)
          (Proof.conv (WFF.subst_instantiate θ hθ hc hΓ hΓ' t φ) (Proof.subst pf θ hθ hc hΓ)))
  | _, _, _, @Proof.here_eq _ _ Γ _ _ hT hO A b s a t t' ph pe, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.here_eq hT (Term.subst ι θ hθ hc s) (Term.subst ι θ hθ hc t)
        (Term.subst ι θ hθ hc t') (Proof.subst ph θ hθ hc hΓ)
        (Proof.conv (WFF.subst_eqRec_gen θ hθ hc hΓ hΓ' A t t') (Proof.subst pe θ hθ hc hΓ))
  | _, _, _, @Proof.back_counit _ _ Γ _ _ hS O A a₀ bd a t ψ pb pd, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (WFF.subst_holeRead θ hθ hc hΓ hΓ' t ψ).symm
        (Proof.back_counit hS (O.subst θ hθ hc)
          (Term.subst ι (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
            (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) bd)
          (Term.subst ι θ hθ hc t) ψ
          (Proof.conv (OutLeg.subst_back θ hθ hc hΓ hΓ' hS O bd t) (Proof.subst pb θ hθ hc hΓ))
          (Proof.conv ((OutLeg.subst_dia θ hθ hc hΓ hΓ' O (WFF.box (WFF.holeRead bd ψ))).trans
              (congrArg (fun φ => (O.subst θ hθ hc).dia (WFF.box φ))
                (WFF.subst_holeRead (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
                  (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) _ _ bd ψ)))
            (Proof.subst pd θ hθ hc hΓ)))
  | _, _, _, @Proof.back_unit _ _ Γ _ _ hS O A a₀ bd a t ψ pb pr, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv ((OutLeg.subst_box θ hθ hc hΓ hΓ' O
            ((WFF.box (WFF.holeRead bd ψ).neg).neg)).trans
          (congrArg (fun φ : WFF σ (O.subst θ hθ hc).view.boxIn 0 =>
              (O.subst θ hθ hc).box (WFF.box φ.neg).neg)
                (WFF.subst_holeRead (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
                  (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) _ _ bd ψ))).symm
        (Proof.back_unit hS (O.subst θ hθ hc)
          (Term.subst ι (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
            (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) bd)
          (Term.subst ι θ hθ hc t) ψ
          (Proof.conv (OutLeg.subst_back θ hθ hc hΓ hΓ' hS O bd t) (Proof.subst pb θ hθ hc hΓ))
          (Proof.conv (WFF.subst_holeRead θ hθ hc hΓ hΓ' t ψ) (Proof.subst pr θ hθ hc hΓ)))
  | _, _, _, @Proof.back_ne _ _ Γ _ _ hS O A a₀ bd a t pb, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (OutLeg.subst_dia θ hθ hc hΓ hΓ' O .top).symm
        (Proof.back_ne hS (O.subst θ hθ hc)
          (Term.subst ι (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
            (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) bd)
          (Term.subst ι θ hθ hc t)
          (Proof.conv (OutLeg.subst_back θ hθ hc hΓ hΓ' hS O bd t) (Proof.subst pb θ hθ hc hΓ)))
  | _, _, _, @Proof.back_beta _ _ Γ _ _ hS O A a₀ bd a t B b s pb, Γ', _, ι, θ, hθ, hc,
      hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv ((OutLeg.subst_back θ hθ hc hΓ hΓ' hS O (Term.holeRead bd s)
            (Term.holeRead t s)).trans
          (OutLeg.back_congr hS _ (Term.subst_holeRead_sig _ _ _ bd s)
            (Term.subst_holeRead_sig θ hθ hc t s))).symm
        (Proof.back_beta hS (O.subst θ hθ hc)
          (Term.subst ι (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
            (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) bd)
          (Term.subst ι θ hθ hc t) s
          (Proof.conv (OutLeg.subst_back θ hθ hc hΓ hΓ' hS O bd t) (Proof.subst pb θ hθ hc hΓ)))
  | _, _, _, @Proof.back_pair _ _ Γ _ _ hS O A a₀ bd a t B b₀ bd' b t' pb pb', Γ', _, ι, θ,
      hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (OutLeg.subst_back θ hθ hc hΓ hΓ' hS O
          (Term.pair bd bd')
          (Term.pair t t')).symm
        (Proof.back_pair hS (O.subst θ hθ hc)
          (Term.subst ι (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
            (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) bd)
          (Term.subst ι θ hθ hc t)
          (Term.subst ι (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
            (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) bd')
          (Term.subst ι θ hθ hc t')
          (Proof.conv (OutLeg.subst_back θ hθ hc hΓ hΓ' hS O bd t) (Proof.subst pb θ hθ hc hΓ))
          (Proof.conv (OutLeg.subst_back θ hθ hc hΓ hΓ' hS O bd' t')
            (Proof.subst pb' θ hθ hc hΓ)))
  | _, _, _, @Proof.back_eq _ _ Γ _ _ hS L A b s a t t' pb pe, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.back_eq hS L (Term.subst ι θ hθ hc s) (Term.subst ι θ hθ hc t)
        (Term.subst ι θ hθ hc t') (Proof.subst pb θ hθ hc hΓ)
        (Proof.conv (WFF.subst_eqRec_gen θ hθ hc hΓ hΓ' A t t') (Proof.subst pe θ hθ hc hΓ))
  | _, _, _, @Proof.back_eqC _ _ Γ _ _ hS L A b s s' a t pb pe, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.back_eqC hS L (Term.subst ι θ hθ hc s) (Term.subst ι θ hθ hc s')
        (Term.subst ι θ hθ hc t) (Proof.subst pb θ hθ hc hΓ)
        (Proof.conv (WFF.subst_eqRec_gen θ hθ hc hΓ hΓ' (L.carrier A) s s')
          (Proof.subst pe θ hθ hc hΓ))
  | _, _, _, @Proof.back_here _ _ Γ _ _ hS hT A a₀ bd a t φ pb pφ, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (WFF.subst_backHere hT θ hθ hc hΓ hΓ' bd φ).symm
        (Proof.back_here hS hT
          (Term.subst ι θ.box.box (Subst.ok_box (Subst.ok_box hθ))
            (Subst.coh_box (Subst.ok_box hθ) (Subst.coh_box hθ hc)) bd)
          (Term.subst ι θ hθ hc t) _
          (Proof.conv (OutLeg.subst_back θ hθ hc hΓ hΓ' hS .nec bd t)
            (Proof.subst pb θ hθ hc hΓ))
          (Proof.conv (WFF.subst_instantiate θ hθ hc hΓ hΓ' t φ) (Proof.subst pφ θ hθ hc hΓ)))
  | _, _, _, @Proof.back_keep _ _ Γ _ _ hS hT hF O A a b pne, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hb := Subst.ok_box hθ
      have hcb := Subst.coh_box hθ hc
      have hmono : ∀ {B : VarType} {Δ₁ Δ₂ : Ctx} (e : Δ₁.Le Δ₂) {u u' : Σ c, Term σ Δ₁ B c},
          u = u' → (⟨_, Term.mono e u.2⟩ : Σ c, Term σ Δ₂ B c) = ⟨_, Term.mono e u'.2⟩ := by
        intro B Δ₁ Δ₂ e u u' h
        cases h
        rfl
      Proof.conv
        ((OutLeg.back_congr hS (O.subst θ hθ hc)
          ((OutLeg.subst_mono_view θ hθ hc O (Term.shift (Ctx.shifts_boxIn_boxIn hF Γ) b)).trans
            (hmono _ (Term.shift_subst (Ctx.shifts_boxIn_boxIn hF Γ)
              (Ctx.shifts_boxIn_boxIn hF Γ') θ.box hb hcb θ.box.box (Subst.ok_box hb)
              (Subst.coh_box hb hcb) (Subst.shiftCorr_box_box hF hθ) b).symm)).symm
          (Term.collapse_subst (Ctx.collapses_boxIn_self hT Γ)
            (Ctx.collapses_boxIn_self hT Γ') θ.box hb hcb θ hθ hc
            (Subst.corr_box_self hT hθ) b)).trans
          (OutLeg.subst_back θ hθ hc hΓ hΓ' hS O _ _).symm)
        (Proof.back_keep hS hT hF (O.subst θ hθ hc) (Term.subst ι θ.box hb hcb b)
          (Proof.conv (OutLeg.subst_dia θ hθ hc hΓ hΓ' O .top) (Proof.subst pne θ hθ hc hΓ)))
  | _, _, _, @Proof.back_ret _ _ Γ _ hS hB O A hA a₀ bd a t c hcf _ pne p, Γ', _, ι, θ, hθ,
      hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hcf' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ih := Proof.subst p (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) A)
        (θ.renameTm c _ A hcf'.rf) (Subst.ok_renameTm hθ A hcf'.rf)
        (Subst.coh_renameTm hθ hc hcf A hcf'.rf) (hΓ.insertFree c A)
      Proof.conv (OutLeg.subst_back θ hθ hc hΓ hΓ' hS O bd t).symm
        (Proof.back_ret hS hB (O.subst θ hθ hc) hA
          (Term.subst ι (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
            (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) bd)
          (Term.subst ι θ hθ hc t) (Ctx.Presented.bound Γ') hcf'
          (Proof.conv (OutLeg.subst_dia θ hθ hc hΓ hΓ' O .top) (Proof.subst pne θ hθ hc hΓ))
          (Proof.castHyps
            (by
              simp only [List.map_cons, List.map_map, Function.comp_def]
              exact congrArg₂ List.cons
                ((OutLeg.subst_ret_renameTm θ hθ hc hΓ hΓ' hcf hcf' A hS O _ _ _
                  (Term.subst_eta_tm _ _ _ A (.root (.free c))
                    (Ctx.ref_insert_root Γ (.free c) A) _
                    (Subst.at_renameTm_root θ c _ A hcf'.rf))).trans
                  (by rw [OutLeg.subst_backRetBody]))
                (List.map_congr_left fun χ _ =>
                  WFF.subst_weaken_renameTm θ hθ hc hΓ hΓ' hcf hcf' A χ))
            (Proof.conv (WFF.subst_backRet_eq θ hθ hc hΓ hΓ' hcf hcf' hA t) ih)))
  | _, _, _, @Proof.B_strong _ _ _ _ hS A _ t c hcf _ _ pne p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hcf' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ih := Proof.subst p
        (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) (.VTypeBox (.VTypeBox A)))
        (θ.renameTm c _ (.VTypeBox (.VTypeBox A)) hcf'.rf)
        (Subst.ok_renameTm hθ (.VTypeBox (.VTypeBox A)) hcf'.rf)
        (Subst.coh_renameTm hθ hc hcf (.VTypeBox (.VTypeBox A)) hcf'.rf)
        (hΓ.insertFree c (.VTypeBox (.VTypeBox A)))
      Proof.B_strong hS (Term.subst ι θ hθ hc t) (Ctx.Presented.bound Γ') hcf'
        (Proof.conv (OutLeg.subst_dia θ hθ hc hΓ hΓ' .nec .top) (Proof.subst pne θ hθ hc hΓ))
        (Proof.castHyps
          (by
            simp only [List.map_cons, List.map_map, Function.comp_def]
            exact congrArg₂ List.cons
              (WFF.subst_backEta_renameTm hS θ hθ hc hΓ hΓ' hcf hcf' t)
              (List.map_congr_left fun χ _ =>
                WFF.subst_weaken_renameTm θ hθ hc hΓ hΓ' hcf hcf' (.VTypeBox (.VTypeBox A)) χ))
          (Proof.conv
            (WFF.subst_weaken_renameTm θ hθ hc hΓ hΓ' hcf hcf' (.VTypeBox (.VTypeBox A)) _) ih))
  | _, _, _, @Proof.ret_new _ _ Γ _ hS hB O A Φ c hcf _ _ pd p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hcf' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ih := Proof.subst p (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) A)
        (θ.renameTm c _ A hcf'.rf) (Subst.ok_renameTm hθ A hcf'.rf)
        (Subst.coh_renameTm hθ hc hcf A hcf'.rf) (hΓ.insertFree c A)
      Proof.ret_new hS hB (O.subst θ hθ hc) (OutLeg.bodySubst θ hθ hc hΓ hΓ' O Φ)
        (Ctx.Presented.bound Γ') hcf'
        (Proof.conv (OutLeg.subst_dia θ hθ hc hΓ hΓ' O _) (Proof.subst pd θ hθ hc hΓ))
        (Proof.castHyps
          (by
            simp only [List.map_cons, List.map_map, Function.comp_def]
            exact congrArg₂ List.cons
              (OutLeg.subst_ret_renameTm θ hθ hc hΓ hΓ' hcf hcf' A hS O Φ _ _
                (Term.subst_eta_tm _ _ _ A (.root (.free c)) (Ctx.ref_insert_root Γ (.free c) A) _
                  (Subst.at_renameTm_root θ c _ A hcf'.rf)))
              (List.map_congr_left fun χ _ =>
                WFF.subst_weaken_renameTm θ hθ hc hΓ hΓ' hcf hcf' A χ))
          (Proof.conv (WFF.subst_weaken_renameTm θ hθ hc hΓ hΓ' hcf hcf' A _) ih))
  | _, _, _, @Proof.ret_extS _ _ Γ _ hS O S B a t Φ c hcf _ _ pr p, Γ', _, ι, θ, hθ, hc,
      hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hcf' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ih := Proof.subst p (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) B)
        (θ.renameTm c _ B hcf'.rf) (Subst.ok_renameTm hθ B hcf'.rf)
        (Subst.coh_renameTm hθ hc hcf B hcf'.rf) (hΓ.insertFree c B)
      Proof.ret_extS hS (O.subst θ hθ hc) (Term.subst ι θ hθ hc t) _ (Ctx.Presented.bound Γ')
        hcf' (Proof.conv (OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O S t _) (Proof.subst pr θ hθ hc hΓ))
        (Proof.castHyps
          (by
            simp only [List.map_cons, List.map_map, Function.comp_def]
            exact congrArg₂ List.cons
              ((OutLeg.subst_retS_renameTm θ hθ hc hΓ hΓ' hcf hcf' B hS O (S.ext B) _
                (S.extTm (Term.weaken hcf.rf B t)
                  (Term.eta (.root (.free c)) B (Ctx.ref_insert_root Γ (.free c) B))).2 _
                (RShape.subst_extTm_sig _ _ _ S _ _
                  (Term.subst_mono_renameTm_sigma θ hθ hc hcf hcf' B t)
                  (Term.subst_eta_tm _ _ _ B (.root (.free c)) (Ctx.ref_insert_root Γ (.free c) B)
                    _ (Subst.at_renameTm_root θ c _ B hcf'.rf)))).trans
                (OutLeg.retS_congr' hS _ _ rfl (congrArg (WFF.mono _)
                  ((WFF.subst_bodySplit (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc)
                      (O.viewCoh θ hθ hc) _ _ Φ).trans
                    (WFF.bodySplit_congr
                      (RShape.subst_extL (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc)
                        (O.viewCoh θ hθ hc) S B)
                      (RShape.subst_extR (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc)
                        (O.viewCoh θ hθ hc) S B) _)))))
              (List.map_congr_left fun χ _ =>
                WFF.subst_weaken_renameTm θ hθ hc hΓ hΓ' hcf hcf' B χ))
          (Proof.conv (WFF.subst_weaken_renameTm θ hθ hc hΓ hΓ' hcf hcf' B _) ih))
  | _, _, _, @Proof.ret_compS _ _ Γ _ hS O S A cs h p h' a t Φ c hcf _ _ pr pf, Γ', _, ι, θ,
      hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hcf' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ih := Proof.subst pf
        (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) ((A.compAt p).getD .VTypeOne))
        (θ.renameTm c _ _ hcf'.rf) (Subst.ok_renameTm hθ _ hcf'.rf)
        (Subst.coh_renameTm hθ hc hcf _ hcf'.rf) (hΓ.insertFree c _)
      Proof.ret_compS hS (O.subst θ hθ hc) S p h' (Term.subst ι θ hθ hc t) _
        (Ctx.Presented.bound Γ') hcf'
        (Proof.conv (OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O _ t _) (Proof.subst pr θ hθ hc hΓ))
        (Proof.castHyps
          (by
            simp only [List.map_cons, List.map_map, Function.comp_def]
            exact congrArg₂ List.cons
              ((OutLeg.subst_retS_renameTm θ hθ hc hΓ hΓ' hcf hcf' _ hS O
                (S.withNec (.boxC A (p :: cs) h')) _
                (RShape.compTm A cs h p h' S (Term.weaken hcf.rf _ t)
                  (Term.eta (.root (.free c)) _ (Ctx.ref_insert_root Γ (.free c) _))).2 _
                (RShape.subst_compTm_sig _ _ _ A cs h p h' S _ _
                  (Term.subst_mono_renameTm_sigma θ hθ hc hcf hcf' _ t)
                  (Term.subst_eta_tm _ _ _ _ (.root (.free c)) (Ctx.ref_insert_root Γ (.free c) _)
                    _ (Subst.at_renameTm_root θ c _ _ hcf'.rf)))).trans
                (OutLeg.retS_congr' hS _ _ rfl (congrArg (WFF.mono _)
                  ((WFF.subst_bodyRepl (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc)
                      (O.viewCoh θ hθ hc) _ Φ).trans
                    (WFF.bodyRepl_congr
                      (RShape.subst_compL (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc)
                        (O.viewCoh θ hθ hc) A cs h p h' S) _)))))
              (List.map_congr_left fun χ _ =>
                WFF.subst_weaken_renameTm θ hθ hc hΓ hΓ' hcf hcf' _ χ))
          (Proof.conv (WFF.subst_weaken_renameTm θ hθ hc hΓ hΓ' hcf hcf' _ _) ih))
  | _, _, _, @Proof.ret_map _ _ Γ _ _ hS O S T F a y Φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv ((OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O (S.withNec T) _ Φ).trans
          (OutLeg.retS_congr hS _ (S.withNec T)
            (Term.subst_holeRead_sig θ hθ hc y (ShapeMap.liftVal S F).2) rfl)).symm
        (Proof.ret_map hS (O.subst θ hθ hc) F (Term.subst ι θ hθ hc y) _
          (Proof.conv ((OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O S y _).trans
            (OutLeg.retS_congr' hS _ S rfl
              ((WFF.subst_bodyRepl (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)
                  _ Φ).trans
                (WFF.bodyRepl_congr (Term.subst_under_closed (O.viewSubst θ hθ hc)
                  (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc) (OutLeg.slotsFrom hΓ O)
                  (OutLeg.slotsFrom hΓ' _) (ShapeMap.liftObj S F).2) _))))
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_mapD _ _ Γ _ _ hS O C X Z cs hcs b h a y Φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv ((OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O (.wit (.boxC C cs hcs) Z) _ Φ).trans
          (OutLeg.retS_congr hS _ (.wit (.boxC C cs hcs) Z)
            (Term.subst_holeRead_sig θ hθ hc y (ShapeMap.possValC h cs hcs).2) rfl)).symm
        (Proof.ret_mapD hS (O.subst θ hθ hc) h (Term.subst ι θ hθ hc y) _
          (Proof.conv ((OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O (.wit (.boxC C cs hcs) X) y _).trans
            (OutLeg.retS_congr' hS _ (.wit (.boxC C cs hcs) X) rfl
              ((WFF.subst_bodyRepl (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)
                  _ Φ).trans
                (WFF.bodyRepl_congr (Term.subst_under_closed (O.viewSubst θ hθ hc)
                  (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc) (OutLeg.slotsFrom hΓ O)
                  (OutLeg.slotsFrom hΓ' _) (ShapeMap.possObj h).2) _))))
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_realise _ _ Γ _ _ hS hW O N X a y c₀ c Φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv ((OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O (.wit N X) _ _).trans
          (OutLeg.retS_congr' hS _ (.wit N X) rfl
            ((WFF.subst_bodyRepl (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)
                _ Φ).trans
              (WFF.bodyRepl_congr (RShape.subst_realL (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc)
                (O.viewCoh θ hθ hc) N X) _)))).symm
        (Proof.ret_realise hS hW (O.subst θ hθ hc) N (Term.subst ι θ hθ hc y)
          (Term.subst ι θ hθ hc c) _
          (Proof.conv (OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O (.nec N) y Φ)
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_keep _ _ Γ _ _ hS hT hF O N x hx A b₀ bd c₀ c a y Φ ph p, Γ', _, ι, θ, hθ,
      hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hy : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      Proof.conv (OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O (.wit N A) _ Φ).symm
        (Proof.ret_keep hS hT hF (O.subst θ hθ hc) N (ι x) hy
          (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) bd)
          (Term.subst ι θ hθ hc c) (Term.subst ι θ hθ hc y) _
          (Proof.subst ph θ hθ hc hΓ)
          (Proof.conv ((OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O (.nec N) y _).trans
              (OutLeg.retS_congr' hS _ (.nec N) rfl
                ((WFF.subst_bodyRepl (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)
                    _ Φ).trans
                  (WFF.bodyRepl_congr (RShape.subst_keepL hF θ hθ hc O N hx hw hy bd) _))))
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_counit _ _ Γ _ _ hS O A a t ψ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (WFF.subst_holeRead θ hθ hc hΓ hΓ' t ψ).symm
        (Proof.ret_counit hS (O.subst θ hθ hc) (Term.subst ι θ hθ hc t) ψ
          (Proof.conv (by
              refine (OutLeg.subst_ret θ hθ hc hΓ hΓ' hS O t _).trans
                (congrArg ((O.subst θ hθ hc).ret hS (Term.subst ι θ hθ hc t))
                  ((OutLeg.subst_lift θ hθ hc hΓ hΓ' O _).trans
                    (congrArg (O.subst θ hθ hc).lift ?_)))
              exact congrArg WFF.box ((WFF.subst_holeAt _ _ _ _ _ _ ψ).trans
                (WFF.holeAt_congr _ (Term.subst_eta_renAt _ _ _ A _ _ _ _
                  (Subst.box_at_inner_ren _ (Subst.under_at_root _ _ _))) ψ)))
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_counitC _ _ Γ _ _ hS O A C a y c₀ bd c t ψ pr pb, Γ', _, ι, θ, hθ, hc,
      hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (WFF.subst_holeRead θ hθ hc hΓ hΓ' (Term.pair y t) ψ).symm
        (Proof.ret_counitC hS (O.subst θ hθ hc) (Term.subst ι θ hθ hc y)
          (Term.subst ι (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
            (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) bd)
          (Term.subst ι θ hθ hc t) ψ
          (Proof.conv (by
              refine (OutLeg.subst_ret θ hθ hc hΓ hΓ' hS O y _).trans
                (congrArg ((O.subst θ hθ hc).ret hS (Term.subst ι θ hθ hc y))
                  (congrArg WFF.box ?_))
              refine (WFF.subst_holeAt _ _ _ _ _ _ ψ).trans (WFF.holeAt_congr _ ?_ ψ)
              exact sig_pair
                (Term.subst_eta_renAt _ _ _ A _ _ _ _
                  (Subst.box_at_inner_ren _ (Subst.under_at_root _ _ _)))
                (Term.subst_box_under_mono (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc)
                  (O.viewCoh θ hθ hc) (OutLeg.slotsFrom hΓ O)
                  (OutLeg.slotsFrom hΓ' (O.subst θ hθ hc)) _ bd))
            (Proof.subst pr θ hθ hc hΓ))
          (Proof.conv (OutLeg.subst_back θ hθ hc hΓ hΓ' hS O bd t)
            (Proof.subst pb θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_unitC _ _ Γ _ _ hS O C A co ho c y Ψ a₀ sb cs h ψ p q, Γ', _, ι, θ, hθ,
      hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (by
          refine ((OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O (.nec (.boxC C co ho)) y _).trans
            (congrArg ((O.subst θ hθ hc).retS hS (.nec (.boxC C co ho)) (Term.subst ι θ hθ hc y))
              ?_)).symm
          exact congrArg (WFF.and _) ((OutLeg.subst_lift θ hθ hc hΓ hΓ' O _).trans
            (congrArg (O.subst θ hθ hc).lift
              (WFF.subst_unitBodyC θ hθ hc hΓ hΓ' hS co ho sb cs h ψ))))
        (Proof.ret_unitC hS (O.subst θ hθ hc) co ho (Term.subst ι θ hθ hc y) _
          (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb) cs h ψ
          (Proof.conv (OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O (.nec (.boxC C co ho)) y Ψ)
            (Proof.subst p θ hθ hc hΓ))
          (Proof.conv (WFF.subst_holeRead θ hθ hc hΓ hΓ' (Term.pair y (Term.boxtm sb)) ψ)
            (Proof.subst q θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_unitWC _ _ Γ _ _ hS x hx C A X co ho c y Ψ a₀ sb b₀ u cs h ψ p q, Γ', _,
      ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hy : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      Proof.conv (WFF.retxS_congr' hS (ι x) hy (.nec (.boxC C co ho)) rfl (congrArg (WFF.and _)
          (WFF.subst_unitBodyWC θ hθ hc hΓ hS (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
            (hΓ'.diaIn (ι x)) co ho sb u cs h ψ))).symm
        (Proof.ret_unitWC hS hy co ho (Term.subst ι θ hθ hc y) _
          (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb)
          (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) u) cs h
          ψ
          (Proof.subst p θ hθ hc hΓ)
          (Proof.conv (WFF.subst_holeRead θ hθ hc hΓ hΓ'
              (Term.pair y (Term.pair (Term.boxtm sb) (Term.diatm x hx u))) ψ)
            (Proof.subst q θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_unitDC _ _ Γ _ _ hS O C X A co ho c y Ψ a₀ sb cs h ψ p q, Γ', _, ι, θ,
      hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (by
          refine ((OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O (.wit (.boxC C co ho) X) y _).trans
            (congrArg ((O.subst θ hθ hc).retS hS (.wit (.boxC C co ho) X)
              (Term.subst ι θ hθ hc y)) ?_)).symm
          exact congrArg (WFF.and _) ((OutLeg.subst_lift θ hθ hc hΓ hΓ' O _).trans
            (congrArg (O.subst θ hθ hc).lift
              (WFF.subst_unitBodyDC θ hθ hc hΓ hΓ' hS co ho sb cs h ψ))))
        (Proof.ret_unitDC hS (O.subst θ hθ hc) co ho (Term.subst ι θ hθ hc y) _
          (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb) cs h ψ
          (Proof.conv (OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O (.wit (.boxC C co ho) X) y Ψ)
            (Proof.subst p θ hθ hc hΓ))
          (Proof.conv (WFF.subst_holeRead θ hθ hc hΓ hΓ' (Term.pair y (Term.boxtm sb)) ψ)
            (Proof.subst q θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_unitWDC _ _ Γ _ _ hS x hx C Xe A X co ho c y Ψ a₀ sb b₀ u cs h ψ p q,
      Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hy : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      Proof.conv (WFF.retxS_congr' hS (ι x) hy (.wit (.boxC C co ho) Xe) rfl
          (congrArg (WFF.and _)
          (WFF.subst_unitBodyWDC θ hθ hc hΓ hS (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
            (hΓ'.diaIn (ι x)) co ho sb u cs h ψ))).symm
        (Proof.ret_unitWDC hS hy co ho (Term.subst ι θ hθ hc y) _
          (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb)
          (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) u) cs h
          ψ
          (Proof.subst p θ hθ hc hΓ)
          (Proof.conv (WFF.subst_holeRead θ hθ hc hΓ hΓ'
              (Term.pair y (Term.pair (Term.boxtm sb) (Term.diatm x hx u))) ψ)
            (Proof.subst q θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_counitD _ _ Γ _ _ hS C X c y ψ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (WFF.subst_holeRead θ hθ hc hΓ hΓ' y ψ).symm
        (Proof.ret_counitD hS (Term.subst ι θ hθ hc y) ψ
          (Proof.conv (WFF.retS_congr' hS _ rfl (WFF.subst_counitBodyD θ hθ hc hΓ hΓ' ψ))
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_monoS _ _ Γ _ _ hS O S a t Φ Φ' p q, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O S t Φ').symm
        (Proof.ret_monoS hS (O.subst θ hθ hc) (Term.subst ι θ hθ hc t) _ _
          (Proof.conv (OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O S t Φ) (Proof.subst p θ hθ hc hΓ))
          (Proof.conv (OutLeg.subst_box θ hθ hc hΓ hΓ' O _) (Proof.subst q θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_diaS _ _ Γ _ _ hS O S a t Φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (OutLeg.subst_dia θ hθ hc hΓ hΓ' O _).symm
        (Proof.ret_diaS hS (O.subst θ hθ hc) (Term.subst ι θ hθ hc t) _
          (Proof.conv (OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O S t Φ) (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_eqS _ _ Γ _ _ hS O S a t t' Φ p q, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O S t' Φ).symm
        (Proof.ret_eqS hS (O.subst θ hθ hc) (Term.subst ι θ hθ hc t) (Term.subst ι θ hθ hc t') _
          (Proof.conv (OutLeg.subst_retS θ hθ hc hΓ hΓ' hS O S t Φ) (Proof.subst p θ hθ hc hΓ))
          (Proof.conv (WFF.subst_eqRec_gen θ hθ hc hΓ hΓ' S.flat t t')
            (Proof.subst q θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_hereC _ _ Γ _ _ hS hT A a₀ sb cs h Φ p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (WFF.retS_congr hS _ ((sig_collapse (Ctx.collapses_boxIn_self hT Γ')
          (subst_compsVal_sig θ hθ hc sb cs h).symm).trans
          (Term.collapse_subst (Ctx.collapses_boxIn_self hT Γ)
          (Ctx.collapses_boxIn_self hT Γ') θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) θ hθ hc
          (Subst.corr_box_self hT hθ) (compsVal sb cs h).2)) rfl)
        (Proof.ret_hereC hS hT (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb) cs h
          (WFF.bodySubst θ hθ hc hΓ hΓ' Φ)
          (Proof.conv (WFF.subst_hereRead hT θ hθ hc hΓ hΓ' (Term.boxtm sb) Φ)
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_hereWC _ _ Γ _ _ hS hT A Y a₀ sb cs h b pt c u Φ ph p, Γ', _, ι, θ, hθ,
      hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (WFF.retS_congr hS _ (sig_pair ((sig_collapse (Ctx.collapses_boxIn_self hT Γ')
          (subst_compsVal_sig θ hθ hc sb cs h).symm).trans
          (Term.collapse_subst (Ctx.collapses_boxIn_self hT Γ)
          (Ctx.collapses_boxIn_self hT Γ') θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) θ hθ hc
          (Subst.corr_box_self hT hθ) (compsVal sb cs h).2)) rfl) rfl)
        (Proof.ret_hereWC hS hT (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb)
          cs h (Term.subst ι θ hθ hc pt) (Term.subst ι θ hθ hc u)
          (WFF.bodySubst θ hθ hc hΓ hΓ' Φ) (Proof.subst ph θ hθ hc hΓ)
          (Proof.conv (WFF.subst_hereRead hT θ hθ hc hΓ hΓ' (Term.pair (Term.boxtm sb) pt) Φ)
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_hereXC _ _ Γ _ _ hS hT x hx X A a₁ bd a' t₀ a₀ sb cs h χ ph p, Γ', _, ι,
      θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hy : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      Proof.conv (WFF.retxS_congr hS (ι x) hy _ ((sig_collapse (Ctx.collapses_boxIn_self hT Γ')
          (subst_compsVal_sig θ hθ hc sb cs h).symm).trans
          (Term.collapse_subst (Ctx.collapses_boxIn_self hT Γ)
          (Ctx.collapses_boxIn_self hT Γ') θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) θ hθ hc
          (Subst.corr_box_self hT hθ) (compsVal sb cs h).2))
          (WFF.subst_viewBody θ hθ hc hΓ hΓ' hx hy bd χ).symm)
        (Proof.ret_hereXC hS hT (ι x) hy
          (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) bd)
          (Term.subst ι θ hθ hc t₀)
          (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb) cs h
          (WFF.bodySubst θ hθ hc hΓ hΓ' χ) (Proof.subst ph θ hθ hc hΓ)
          (Proof.conv (WFF.subst_hereRead hT θ hθ hc hΓ hΓ' (Term.pair t₀ (Term.boxtm sb)) χ)
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_hereXWC _ _ Γ _ _ hS hT x hx X A Y a₁ bd a' t₀ a₀ sb cs h b pt c u χ
      ph php p, Γ', _, ι, θ, hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have hy : ∃ X, Γ'.ref (ι x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw
      Proof.conv (WFF.retxS_congr hS (ι x) hy _
          (sig_pair ((sig_collapse (Ctx.collapses_boxIn_self hT Γ')
            (subst_compsVal_sig θ hθ hc sb cs h).symm).trans
            (Term.collapse_subst (Ctx.collapses_boxIn_self hT Γ)
            (Ctx.collapses_boxIn_self hT Γ') θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) θ hθ
            hc (Subst.corr_box_self hT hθ) (compsVal sb cs h).2)) rfl)
          (WFF.subst_viewBody θ hθ hc hΓ hΓ' hx hy bd χ).symm)
        (Proof.ret_hereXWC hS hT (ι x) hy
          (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) bd)
          (Term.subst ι θ hθ hc t₀)
          (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) sb) cs h
          (Term.subst ι θ hθ hc pt) (Term.subst ι θ hθ hc u)
          (WFF.bodySubst θ hθ hc hΓ hΓ' χ) (Proof.subst ph θ hθ hc hΓ)
          (Proof.subst php θ hθ hc hΓ)
          (Proof.conv (WFF.subst_hereRead hT θ hθ hc hΓ hΓ'
              (Term.pair t₀ (Term.pair (Term.boxtm sb) pt)) χ)
            (Proof.subst p θ hθ hc hΓ)))
  | _, _, _, @Proof.back_hereX _ _ Γ _ _ hS hT y hy A a₀ bd a t a' t₀ φ pb ph pφ, Γ', _, ι, θ,
      hθ, hc, hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      let O : OutLeg Γ := .pos y hy
      Proof.conv (WFF.subst_instantiate θ hθ hc hΓ hΓ' t₀ φ).symm
        (Proof.back_hereX hS hT (ι y) _
          (Term.subst ι (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
            (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) bd)
          (Term.subst ι θ hθ hc t) (Term.subst ι θ hθ hc t₀) _
          (Proof.conv (OutLeg.subst_back θ hθ hc hΓ hΓ' hS O bd t) (Proof.subst pb θ hθ hc hΓ))
          (Proof.conv (WFF.here_congr hT (sig_diatm
              (Term.collapse_subst (Ctx.collapses_boxIn_self hT (Γ.diaIn y))
                (Ctx.collapses_boxIn_self hT (Γ'.diaIn (ι y))) (O.viewSubst θ hθ hc).box
                (Subst.ok_box (O.viewOk θ hθ hc)) (Subst.coh_box (O.viewOk θ hθ hc)
                  (O.viewCoh θ hθ hc))
                (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)
                (Subst.corr_box_self hT (O.viewOk θ hθ hc)) bd).symm) rfl)
            (Proof.subst ph θ hθ hc hΓ))
          (Proof.conv (WFF.subst_instantiate θ hθ hc hΓ hΓ' t φ) (Proof.subst pφ θ hθ hc hΓ)))
  | _, _, _, @Proof.ret_bridge _ _ Γ _ _ hS O A a₀ bd a t Φ pb pd, Γ', _, ι, θ, hθ, hc,
      hΓ, _ =>
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      Proof.conv (OutLeg.subst_ret θ hθ hc hΓ hΓ' hS O t Φ).symm
        (Proof.ret_bridge hS (O.subst θ hθ hc)
          (Term.subst ι (O.viewSubst θ hθ hc).box (Subst.ok_box (O.viewOk θ hθ hc))
            (Subst.coh_box (O.viewOk θ hθ hc) (O.viewCoh θ hθ hc)) bd)
          (Term.subst ι θ hθ hc t) (OutLeg.bodySubst θ hθ hc hΓ hΓ' O Φ)
          (Proof.conv (OutLeg.subst_back θ hθ hc hΓ hΓ' hS O bd t) (Proof.subst pb θ hθ hc hΓ))
          (Proof.conv ((OutLeg.subst_dia θ hθ hc hΓ hΓ' O _).trans
              (congrArg (O.subst θ hθ hc).dia
                (WFF.subst_instantiate (O.viewSubst θ hθ hc) (O.viewOk θ hθ hc)
                  (O.viewCoh θ hθ hc) (OutLeg.slotsFrom hΓ O) (OutLeg.slotsFrom hΓ' _)
                  (Term.boxtm bd) Φ)))
            (Proof.subst pd θ hθ hc hΓ)))
  | _, _, _, @Proof.up_K _ _ Γ hU hh Δ φ p, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      have hu := hup hU
      match hl : (θ.home hU).topD with
      | some l =>
          have hD := Subst.up_data hc hU hh hl
          haveI : Γ'.up.Presented := Ctx.Presented.up inferInstance hU
          have ih := Proof.subst p (θ.up Γ hU hu.F hu.fresh.self l)
            (by obtain ⟨⟨_, hl', hlc⟩, -⟩ := hD; exact Subst.ok_up hθ hl' hlc)
            (by obtain ⟨⟨_, hl', hlc⟩, hrest, -⟩ := hD; exact Subst.coh_up hθ hu.T hl' hlc hrest)
            (hΓ.up hu.slots) (fun _ => ⟨hu.T, hu.F, hu.slots.up, hu.fresh.up, hu.present.up,
              Subst.linkedSub_of_not rfl⟩)
          Proof.castHyps
            (by
              rw [List.map_map, List.map_map]
              exact List.map_congr_left fun ψ _ =>
                (WFF.subst_up_of θ hθ hc hΓ Ctx.NoSlots.slots hU hh ψ hu.T hu.F hl).symm)
            (Proof.conv (WFF.subst_up_of θ hθ hc hΓ Ctx.NoSlots.slots hU hh φ hu.T hu.F hl).symm
              (Proof.up_K hU hD.2.2 ih))
      | none => False.elim (by
          obtain ⟨l, h⟩ := hu.present.topD hh
          rw [hl] at h
          cases h)
  | _, _, _, @Proof.up_bot _ _ Γ Δ hU hh p, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      have hu := hup hU
      match hl : (θ.home hU).topD with
      | some l =>
          Proof.up_bot hU (Subst.up_data hc hU hh hl).2.2
            (Proof.conv (WFF.subst_up_of θ hθ hc hΓ Ctx.NoSlots.slots hU hh .bot hu.T hu.F hl)
              (Proof.subst p θ hθ hc hΓ hup))
      | none => False.elim (by
          obtain ⟨l, h⟩ := hu.present.topD hh
          rw [hl] at h
          cases h)
  | _, _, _, @Proof.up_neg _ _ Γ Δ hU hh φ p, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      have hu := hup hU
      match hl : (θ.home hU).topD with
      | some l =>
          Proof.conv (WFF.subst_up_of θ hθ hc hΓ Ctx.NoSlots.slots hU hh φ.neg hu.T hu.F hl).symm
            (Proof.up_neg hU (Subst.up_data hc hU hh hl).2.2
              (Proof.conv (congrArg WFF.neg
                (WFF.subst_up_of θ hθ hc hΓ Ctx.NoSlots.slots hU hh φ hu.T hu.F hl))
                (Proof.subst p θ hθ hc hΓ hup)))
      | none => False.elim (by
          obtain ⟨l, h⟩ := hu.present.topD hh
          rw [hl] at h
          cases h)
  | _, _, _, @Proof.loop _ _ Γ _ Δ hU hT hF hh ψ ρs Θ φ p q, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      have hu := hup hU
      have hfr : Γ'.boxIn.UpFresh := (hu.fresh.boxIn hu.F).self
      have hlb : (θ.box.home hU).topD = some ⟨θ.ty, θ.wit⟩ := SubstStack.top_push _ _
      match hl : (θ.home hU).topD with
      | some l =>
          have hh' := (Subst.up_data hc hU hh hl).2.2
          Proof.castHyps (by rw [List.map_append, List.map_map, List.map_map]; rfl)
            (Proof.loop hU hT hF hh' ψ ρs
              (Θ := Θ.map (WFF.subst _ θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
                Ctx.NoSlots.slots.boxIn))
              (Proof.conv ((WFF.subst_up_of θ hθ hc hΓ Ctx.NoSlots.slots hU hh _ hu.T hu.F hl).trans
                  (congrArg (WFF.up hU hh') (WFF.subst_mono_empty _ _ _ _ _ _ _ ψ)))
                (Proof.subst p θ hθ hc hΓ hup))
              (Proof.conv
                ((WFF.subst_up_of θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
                  Ctx.NoSlots.slots.boxIn hU rfl _ hT hF hlb).trans
                  (congrArg (WFF.up hU _) (WFF.subst_homeShift θ hθ hc hU hF hT hfr _ _ hu.present
                    _ _ _ _ φ)))
                (Proof.castHyps
                  (by
                    rw [List.map_append, List.map_cons, List.map_map]
                    refine congrArg₂ (· ++ ·) (congrArg₂ List.cons
                      (WFF.subst_mono_empty _ _ _ _ _ _ _ ψ) (List.map_congr_left fun ρ _ =>
                        WFF.subst_loopRT θ hθ hc hU hT hF hh hh' hu.present ρ.1 ρ.2)) rfl)
                  (Proof.subst q θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
                    (fun hU => ⟨(hup hU).T, (hup hU).F, Ctx.HomeSlots.boxIn hΓ.toSlotsAt (hup
                        hU).slots,
                      (hup hU).fresh.boxIn (hup hU).F, (hup hU).present.box,
                      Subst.linkedSub_box θ hU⟩)))))
      | none => False.elim (by
          obtain ⟨l, h⟩ := hu.present.topD hh
          rw [hl] at h
          cases h)
  | _, _, _, @Proof.loopP _ _ Γ _ Δ hU hT hF hh hlk hle Bs ps ψ ρs Θ φ p q, Γ', _, ι, θ, hθ,
      hc, hΓ, hup =>
      have hu := hup hU
      have hO := ModalSys.Opt_of_upOn hU
      have hfr : Γ'.boxIn.UpFresh := (hu.fresh.boxIn hu.F).self
      have hlb : (θ.box.home hU).topD = some ⟨θ.ty, θ.wit⟩ := SubstStack.top_push _ _
      have hw : ∀ y X, (Ctx.empty.insertSlots 0 Bs).wit y = some X → False := fun y X hy => by
        rw [Ctx.insertSlots_wit (Ctx.NoSlots.slots (Γ := Ctx.empty))] at hy
        cases hy
      have hhm : (Ctx.empty.insertSlots 0 Bs).home = none := Ctx.insertSlots_home _ 0 Bs
      match hl : (θ.home hU).topD with
      | some l =>
          have hd := Subst.up_data hc hU hh hl
          have hl₁ := Subst.okA hd.1
          have hlc₁ := Subst.cohA hd.1
          have hL := hu.linked hlk hh
          have hs : Subst.SimT Γ.homeD.boxIn (SubstLevel.toSubstA ⟨θ.ty, θ.wit⟩)
              (l.toSubstA.box.mono hL.2.1) :=
            Subst.simT_of fun v T hlp hv => by
              change SubE.Sim T (θ v) _
              rw [hL.2.2 hL.2.1 l hl v T hlp hv]
              exact .refl _
          Proof.castHyps (by rw [List.map_append, List.map_map, List.map_map]; rfl)
            (Proof.loopP hU hT hF hd.2.2 hL.1 hL.2.1
              (ps.subst _ l.toSubstA.box (Subst.ok_box hl₁) (Subst.coh_box hl₁ hlc₁)) ψ ρs
              (Θ := Θ.map (WFF.subst _ θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
                Ctx.NoSlots.slots.boxIn))
              (Proof.conv ((WFF.subst_up_of θ hθ hc hΓ Ctx.NoSlots.slots hU hh _ hu.T hu.F hl).trans
                  (congrArg (WFF.up hU hd.2.2) (WFF.subst_loopHomeEx hO _ _ _ _ _ _ _ _ hl₁ hlc₁
                    hT (fun v _ _ => Subst.at_up_shift θ Γ hU hF _ l hT v) ps _ _
                    (WFF.subst_mono_fix _ _ _ _ _ _ _ (Ctx.empty_insertSlots_slots Bs)
                      (Subst.underSlots_fix _ _ Bs) hw hhm ψ))))
                (Proof.subst p θ hθ hc hΓ hup))
              (Proof.conv
                ((WFF.subst_up_of θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
                  Ctx.NoSlots.slots.boxIn hU rfl _ hT hF hlb).trans
                  (congrArg (WFF.up hU _) (WFF.subst_homeShift θ hθ hc hU hF hT hfr _ _ hu.present
                    _ _ _ _ φ)))
                (Proof.castHyps
                  (by
                    rw [List.map_append, List.map_cons, List.map_map]
                    refine congrArg₂ (· ++ ·) (congrArg₂ List.cons
                      (WFF.subst_loopCopyEx hU hO _ _ rfl rfl hle hL.2.1 θ.box
                        (Subst.ok_box hθ) (Subst.coh_box hθ hc) hT hF hlb _ (Subst.ok_box hl₁)
                        (Subst.coh_box hl₁ hlc₁) hL.2.1 hs ps _ _
                        (WFF.subst_mono_fix _ _ _ _ _ _ _ (Ctx.empty_insertSlots_slots Bs)
                          (Subst.underSlots_fix _ _ Bs) hw hhm ψ))
                      (List.map_congr_left fun ρ _ =>
                        WFF.subst_loopRT θ hθ hc hU hT hF hh hd.2.2 hu.present ρ.1 ρ.2)) rfl)
                  (Proof.subst q θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
                    (fun hU => ⟨(hup hU).T, (hup hU).F, Ctx.HomeSlots.boxIn hΓ.toSlotsAt (hup
                        hU).slots,
                      (hup hU).fresh.boxIn (hup hU).F, (hup hU).present.box,
                      Subst.linkedSub_box θ hU⟩)))))
      | none => False.elim (by
          obtain ⟨l, h⟩ := hu.present.topD hh
          rw [hl] at h
          cases h)
  | _, _, _, @Proof.up_home _ _ Γ _ Δ hU hT hF φ p, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      have hu := hup hU
      have hfr : Γ'.boxIn.UpFresh := (hu.fresh.boxIn hu.F).self
      have hl : (θ.box.home hU).topD = some ⟨θ.ty, θ.wit⟩ := SubstStack.top_push _ _
      Proof.conv
        (congrArg WFF.box ((WFF.subst_up_of θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc)
          hΓ.boxIn Ctx.NoSlots.slots.boxIn hU rfl _ hT hF hl).trans
          (congrArg (WFF.up hU _) (WFF.subst_homeShift θ hθ hc hU hF hT hfr _ _ hu.present
            _ _ _ _ φ)))).symm
        (Proof.up_home hU hT hF (Proof.subst p θ hθ hc hΓ hup))
  | _, _, _, @Proof.up_name _ _ Γ _ Δ hU u hu A a b ψ χ p q, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      have hu₀ := hup hU
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hu' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have hfr : Γ'.boxIn.UpFresh := (hu₀.fresh.boxIn hu₀.F).self
      have hfr' : (Γ'.insert (.free (Ctx.Presented.bound Γ')) A).boxIn.UpFresh :=
        (Ctx.NoSlots.upFreshH hU).self
      have ihq := Proof.subst q (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) A)
        (θ.rename u _ A hu'.rf) (Subst.ok_rename hθ A hu'.rf)
        (Subst.coh_rename hθ hc hu A hu'.rf) (hΓ.insertFree u A)
        fun hU' => (hup hU').transfer rfl rfl
          (Subst.mono_home_self θ (Ctx.le_insert hu'.rf A) rfl hU')
          (Ctx.NoSlots.upFreshH hU') (Ctx.le_insert hu'.rf A)
          (fun _ _ _ hv => Subst.rename_ne θ _ _ _ (fun he => by subst he; cases hv))
      Proof.up_name hU _ hu'
        (Term.subst _ (θ.upBox Γ hU hu₀.F hfr) (Subst.ok_upBox θ hθ hc hU hu₀.F hfr)
          (Subst.coh_upBox θ hθ hc hU hu₀.T hu₀.F hfr) b)
        (WFF.subst _ (θ.upBox Γ hU hu₀.F hfr) (Subst.ok_upBox θ hθ hc hU hu₀.F hfr)
          (Subst.coh_upBox θ hθ hc hU hu₀.T hu₀.F hfr) (Ctx.slotsFrom_boxIn_up hU)
          (Ctx.slotsFrom_boxIn_up hU) ψ)
        (Proof.conv (WFF.subst_posUp θ hθ hc hΓ hΓ' hU hu₀.T hu₀.F hfr ψ)
          (Proof.subst p θ hθ hc hΓ hup))
        (Proof.conv (WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hu' A χ)
          (Proof.castHyps
            (by
              rw [List.map_cons, List.map_map, List.map_map]
              exact congrArg₂ List.cons
                (WFF.subst_upNamed θ hθ hc hΓ hΓ' hu hu' hU hu₀.T hu₀.F hfr hfr' b ψ)
                (List.map_congr_left fun χ' _ =>
                  WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hu' A χ'))
            ihq))
  | _, _, _, @Proof.up_nameB _ _ Γ _ Δ hU u hu A B Φ a b χ p q, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      have hu₀ := hup hU
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hu' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have hfr : (Γ'.boxIn.insert (.bnd 0) B).UpFresh :=
        ((hΓ'.boxIn.insert B).fresh hU).self.upFresh
      have hfr' :
          ((Γ'.insert (.free (Ctx.Presented.bound Γ')) A).boxIn.insert (.bnd 0) B).UpFresh :=
        (((hΓ'.insertFree _ A).boxIn.insert B).fresh hU).self.upFresh
      have ihq := Proof.subst q (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ')) A)
        (θ.rename u _ A hu'.rf) (Subst.ok_rename hθ A hu'.rf)
        (Subst.coh_rename hθ hc hu A hu'.rf) (hΓ.insertFree u A)
        fun hU' => (hup hU').transfer rfl rfl
          (Subst.mono_home_self θ (Ctx.le_insert hu'.rf A) rfl hU')
          (Ctx.NoSlots.upFreshH hU') (Ctx.le_insert hu'.rf A)
          (fun _ _ _ hv => Subst.rename_ne θ _ _ _ (fun he => by subst he; cases hv))
      Proof.up_nameB hU _ hu' B
        (WFF.subst (VarSymb.shiftSlot ι 0 0) (θ.box.under 0 0 B hΓ'.boxIn.rf)
          (Subst.ok_under (Subst.ok_box hθ) B hΓ'.boxIn.rf)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn B hΓ'.boxIn.rf)
          (hΓ.boxIn.insert B) (hΓ'.boxIn.insert B) Φ)
        (Term.subst _ (θ.upBoxB Γ B hΓ'.boxIn.rf hU hu₀.F hfr)
          (Subst.ok_upBoxB θ hθ hc hΓ B hΓ'.boxIn.rf hU hu₀.F hfr)
          (Subst.coh_upBoxB θ hθ hc hΓ B hΓ'.boxIn.rf hU hu₀.T hu₀.F hfr) b)
        (Proof.subst p θ hθ hc hΓ hup)
        (Proof.conv (WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hu' A χ)
          (Proof.castHyps
            (by
              rw [List.map_cons, List.map_map, List.map_map]
              exact congrArg₂ List.cons
                (WFF.subst_upNamedB θ hθ hc hΓ hΓ' hu hu' hU hu₀.T hu₀.F B hfr hfr' Φ b)
                (List.map_congr_left fun χ' _ =>
                  WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hu' A χ'))
            ihq))
  | _, _, _, @Proof.loop_b _ _ Γ _ Δ hU u hu B' C B Θ as s Q χ p q, Γ', _, ι, θ, hθ, hc, hΓ,
      hup =>
      have hu₀ := hup hU
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hu' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have ihq := Proof.subst q (Γ' := Γ'.insert (.free (Ctx.Presented.bound Γ'))
          (VarType.loopB B C))
        (θ.rename u _ _ hu'.rf) (Subst.ok_rename hθ _ hu'.rf)
        (Subst.coh_rename hθ hc hu _ hu'.rf) (hΓ.insertFree u _)
        fun hU' => (hup hU').transfer rfl rfl
          (Subst.mono_home_self θ (Ctx.le_insert hu'.rf _) rfl hU')
          (Ctx.NoSlots.upFreshH hU') (Ctx.le_insert hu'.rf _)
          (fun _ _ _ hv => Subst.rename_ne θ _ _ _ (fun he => by subst he; cases hv))
      Proof.loop_b hU _ hu' B' C B
        (WFF.subst _ (θ.loopBX B' C) (Subst.ok_loopBX hθ B' C) (Subst.coh_loopBX hθ hc B' C)
          (Ctx.loopBX_slots B' C) (Ctx.loopBX_slots B' C) Θ)
        (Term.subst _ (θ.loopBX B' C) (Subst.ok_loopBX hθ B' C) (Subst.coh_loopBX hθ hc B' C) s)
        Q
        (Proof.conv (WFF.subst_loopBPre θ hθ hc hU hu₀.T hu₀.F B' C B Θ s Q)
          (Proof.subst p θ hθ hc hΓ hup))
        (Proof.conv (WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hu' _ χ)
          (Proof.castHyps
            (by
              rw [List.map_cons, List.map_map, List.map_map]
              exact congrArg₂ List.cons
                (WFF.subst_loopBHyp θ hθ hc hu hu' hU hu₀.T hu₀.F B' C B Θ s Q)
                (List.map_congr_left fun χ' _ =>
                  WFF.subst_weaken_rename θ hθ hc hΓ hΓ' hu hu' _ χ'))
            ihq))
  | _, _, _, @Proof.up_nameW _ _ Γ _ Δ hU u hu X Y q hq hb a c ψ χ p r, Γ', _, ι, θ, hθ, hc,
      hΓ, hup =>
      have hu₀ := hup hU
      have hO := ModalSys.Opt_of_upOn hU
      have hΓ' : Γ'.SlotsFrom 0 := Ctx.NoSlots.slots
      have hu' : Γ'.RootFresh (.free (Ctx.Presented.bound Γ')) :=
        Ctx.Presented.fresh_bound _ le_rfl
      have hfr : Γ'.boxIn.UpFresh := (hu₀.fresh.boxIn hu₀.F).self
      have hfr' : (Γ'.addWit (Ctx.Presented.bound Γ') X).boxIn.UpFresh :=
        ((hu₀.fresh.addWit _ X).boxIn hu₀.F).self
      have hΘo := Subst.ok_upBox θ hθ hc hU hu₀.F hfr
      have hΘc := Subst.coh_upBox θ hθ hc hU hu₀.T hu₀.F hfr
      have hqb := Subst.upBox_backWit θ hθ hc hU hu₀.T hu₀.F hfr hq hb
      have hidx := hΘc.wit hO q Y hq [] (WitE.lands_nil hqb.1) (by up_free)
      have hsome : (Γ'.boxIn.up.wit (Subst.upIdx θ.box Γ.boxIn ⟨θ.ty, θ.wit⟩ q)).isSome = true :=
        Option.isSome_iff_exists.mpr (WitE.wit_of (hΘo.wit hO q Y hq) hqb.1 hidx)
      have ihr := Proof.subst r (Γ' := Γ'.addWit (Ctx.Presented.bound Γ') X)
        (θ.renameW u _ X hu') (Subst.ok_renameW hθ hu X hu') (Subst.coh_renameW hθ hc hu X hu')
        (hΓ.addWit u X)
        fun hU' => (hup hU').transfer rfl rfl
          (Subst.mono_home_self θ (Ctx.le_addWit hu' X) rfl hU') ((hup hU').fresh.addWit _ X)
          (Ctx.le_addWit hu' X) (fun _ _ _ _ => rfl)
      Proof.up_nameW hU _ hu' _ (Option.some_get hsome).symm hqb.2
        (Term.subst _ ((θ.upBox Γ hU hu₀.F hfr).optIn q _)
          (Subst.ok_optIn hΘo hO hq hidx hqb.1) (Subst.coh_optIn hΘo hΘc hO hq hqb.1) c)
        (WFF.subst _ (θ.upBox Γ hU hu₀.F hfr) hΘo hΘc (Ctx.slotsFrom_boxIn_up hU)
          (Ctx.slotsFrom_boxIn_up hU) ψ)
        (Proof.conv (WFF.subst_posUp θ hθ hc hΓ hΓ' hU hu₀.T hu₀.F hfr ψ)
          (Proof.subst p θ hθ hc hΓ hup))
        (Proof.conv (WFF.subst_mono_renameW θ hθ hc hΓ hΓ' hu hu' X χ)
          (Proof.castHyps
            (by
              rw [List.map_cons, List.map_map, List.map_map]
              exact congrArg₂ List.cons
                (WFF.subst_upNamedW θ hθ hc hΓ hΓ' hu hu' hU hu₀.T hu₀.F hfr hfr' q hq hqb.1
                  (Option.some_get hsome).symm _ _ c ψ)
                (List.map_congr_left fun χ' _ =>
                  WFF.subst_mono_renameW θ hθ hc hΓ hΓ' hu hu' X χ'))
            ihr))
  | _, _, _, @Proof.B_up _ _ Γ _ Δ hU hT hF hh χ hχ p, Γ', _, ι, θ, hθ, hc, hΓ, hup =>
      have hu := hup hU
      match hl : (θ.home hU).topD with
      | some l =>
          have hD := Subst.up_data hc hU hh hl
          have hχ' : (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
              Ctx.NoSlots.slots χ).upReach = 0 :=
            Nat.eq_zero_of_le_zero ((WFF.upReach_subst θ.box (Subst.ok_box hθ)
              (Subst.coh_box hθ hc) hΓ.boxIn Ctx.NoSlots.slots χ).trans hχ.le)
          Proof.conv
            ((WFF.subst_up_of θ hθ hc hΓ Ctx.NoSlots.slots hU hh _ hT hF hl).trans
              (congrArg (WFF.up hU _) (WFF.subst_retS_up θ hθ hc hU hF hT
                (Ctx.NoSlots.upFreshH (Γ := Γ) hU).self
                hu.fresh.self l _ _ _ _ _ _ χ))).symm
            (Proof.B_up hU hT hF hD.2.2 hχ' (Proof.subst p θ hθ hc hΓ hup))
      | none => False.elim (by
          obtain ⟨l, h⟩ := hu.present.topD hh
          rw [hl] at h
          cases h)

/-- The identity's homes are present over included homes. -/
theorem Subst.presentC_id {σ : Signature} : (G H : Ctx) → Ctx.HomeIncl G (some H) →
    Subst.PresentC G (SubstStack.id σ (some H))
  | ⟨_, _, _, _, none, _⟩, ⟨_, _, _, _, hH, _⟩, _ => by rcases hH with _ | _ <;> rfl
  | ⟨_, _, _, _, some _, _⟩, ⟨_, _, _, _, none, _⟩, hg =>
      (Ctx.HomeIncl.none_false _ (Ctx.HomeIncl.some_iff.mp hg).2.2.2).elim
  | ⟨_, _, _, _, some G₀, _⟩, ⟨_, _, _, _, some H₀, _⟩, hg =>
      ⟨rfl, Subst.presentC_id G₀ H₀ (Ctx.HomeIncl.some_iff.mp hg).2.2.2⟩
termination_by structural G => G

set_option hygiene false in
/-- Linkage by default: the source unflagged or without a home (§12.77). -/
macro "linked_triv" : tactic => `(tactic| first
  | exact V12M.Subst.linkedSub_of_not (by first | rfl | assumption)
  | exact V12M.Subst.linkedSub_of_home_none (by first
      | rfl | assumption | exact V12M.Ctx.Flat.home | exact V12M.BArrow.ctxOfW_home _ _
      | exact V12M.BArrow.ctxOfE_home _))

/-- The home clauses of `Subst.upOK_idRen`: no slots at the source's homes, and the identity's
    levels present above them. -/
theorem Subst.upOK_idRen_parts {σ : Signature} {Γ Γ' : Ctx} [hp : Γ'.Presented] (h : Γ.Le Γ')
    (hU : ModalSys.upOn = true) :
    Γ.HomeSlots 0 ∧ Subst.HomesPresent Γ (Subst.idRen (σ := σ) Γ') hU := by
  have hr := h.home hU
  have hs : Γ'.HomeSlots 0 := hp.denote_eq ▸ (CtxExpr.slotsH hp.expr).2
  refine ⟨?_, ?_⟩
  · refine Ctx.HomeSlots.mk fun G hG => ?_
    replace hr := hr.incl
    rw [hG] at hr
    revert hr hs
    rcases Γ' with ⟨_, _, _, _, _ | H, _⟩
    · intro _ hr; exact (Ctx.HomeIncl.none_false _ hr).elim
    · intro hs hr
      exact Ctx.slots_of_homeIncl G H hr hs.1 hs.2
  · unfold Subst.HomesPresent
    replace hr := hr.incl
    revert hr
    cases Γ.home with
    | none => intro _; trivial
    | some G =>
        intro hr
        change Subst.PresentC G (SubstStack.id σ Γ'.home)
        revert hr
        rcases Γ' with ⟨_, _, _, _, _ | H, _⟩
        · intro hr; exact (Ctx.HomeIncl.none_false _ hr).elim
        · intro hr; exact Subst.presentC_id G H hr

/-- ⭐**Weakening meets `Proof.subst`'s `⇑` conditions**: the identity renaming into a presented
    context, from any context included in it (the target's freshness from its slot condition,
    linkage from the inclusion keeping the flag). -/
theorem Subst.upOK_idRen {σ : Signature} {Γ Γ' : Ctx} [Γ'.Presented] (h : Γ.Le Γ')
    (hU : ModalSys.upOn = true) : Subst.UpOK Γ (Subst.idRen (σ := σ) Γ') hU :=
  have hF := ModalSys.noFour_of_upOn hU
  have u := Subst.upOK_idRen_parts (σ := σ) h hU
  ⟨ModalSys.noT_of_upOn hU, hF, u.1, Ctx.NoSlots.upFreshH hU, u.2,
    Subst.linkedSub_idRen hU (h.link hU) (h.home_isSome hU)⟩

/-- `Proof.subst`'s `⇑` conditions for a substitution with the identity's homes into a presented
    context, from a source with the homes of a context included in it (a renaming, or filling a
    witness). -/
theorem Subst.upOK_of_idHome {σ : Signature} {Γ Γ₀ Γ' : Ctx} [Γ'.Presented] {θ : Subst σ Γ'}
    (h : Γ₀.Le Γ') (eΓ : Γ.home = Γ₀.home) (hU : ModalSys.upOn = true)
    (eθ : HEq (θ.home hU) (SubstStack.id σ Γ'.home))
    (hlk : Subst.LinkedSub Γ θ hU := by linked_triv) : Subst.UpOK Γ θ hU :=
  have u := Subst.upOK_idRen_parts (σ := σ) h hU
  ⟨ModalSys.noT_of_upOn hU, ModalSys.noFour_of_upOn hU,
    Ctx.HomeSlots.mk fun _ hH => u.1.of_home (eΓ ▸ hH),
    Ctx.NoSlots.upFreshH hU,
    Subst.HomesPresent.of_heq eΓ rfl eθ u.2, hlk⟩

/-- `Proof.subst`'s `⇑` conditions from a source with no home (the target's freshness from its
    slot condition). -/
theorem Subst.upOK_of_home_none {σ : Signature} {Γ Δ : Ctx} [Δ.NoSlots] {θ : Subst σ Δ}
    (h : Γ.home = none) (hU : ModalSys.upOn = true) : Subst.UpOK Γ θ hU := by
  refine ⟨ModalSys.noT_of_upOn hU, ModalSys.noFour_of_upOn hU,
    Ctx.HomeSlots.mk fun _ hH => (by rw [h] at hH; cases hH),
    Ctx.NoSlots.upFreshH hU, ?_, Subst.linkedSub_of_home_none h⟩
  unfold Subst.HomesPresent
  rw [h]
  trivial

/-- ⭐**Weakening** along any inclusion of contexts, into a presented context. -/
def Proof.mono {σ : Signature} {Γ Γ' : Ctx} [Γ'.Presented] {Δs : List (WFF σ Γ 0)}
    {φ : WFF σ Γ 0} (h : Γ.Le Γ') (p : Proof σ Γ Δs φ) :
    Proof σ Γ' (Δs.map (WFF.mono h)) (WFF.mono h φ) :=
  have hΓ : Γ.SlotsFrom 0 := (Ctx.NoSlots.slots (Γ := Γ')).of_le h
  have hid : ∀ v T, Γ.ref v = some T → (Subst.idRen (σ := σ) Γ').at v = .ren v :=
    fun v _ _ => Subst.at_idRen v
  have key : ∀ ψ : WFF σ Γ 0, WFF.subst id (Subst.idRen Γ') (Subst.ok_idRen.restrict h)
      (Subst.coh_idRen.restrict h) hΓ Ctx.NoSlots.slots ψ = WFF.mono h ψ :=
    fun ψ => WFF.subst_ren h (Subst.idRen Γ') _ _ hΓ Ctx.NoSlots.slots hid ψ fun _ _ _ _ => rfl
  Proof.castHyps (List.map_congr_left fun ψ _ => key ψ)
    (Proof.conv (key φ)
      (Proof.subst p (Subst.idRen Γ') (Subst.ok_idRen.restrict h) (Subst.coh_idRen.restrict h) hΓ
        (Subst.upOK_idRen h)))

theorem Provable.monoCtx {σ : Signature} {Γ Γ' : Ctx} [Γ'.Presented] {Δs : List (WFF σ Γ 0)}
    {φ : WFF σ Γ 0} (h : Γ.Le Γ') (p : Provable Δs φ) :
    Provable (Δs.map (WFF.mono h)) (WFF.mono h φ) :=
  p.map (Proof.mono h)


/-! ## Naming an object by an address -/

/-- ⭐Filling the slot of a naming equation: the slot's η-expansion becomes the term, and the value,
    weakened past the slot, comes back unchanged.  `◇`-free, which is where `WFF.subst_eqRec` lives
    and where naming is wanted (§2d). -/
theorem WFF.instantiate_eqRec_slot {σ : Signature} {Γ : Ctx} [Γ.NoSlots] {A : VarType}
    (hA : A.diaFree = true) {b : Ann A} (u : Term σ Γ A b)
    (t : Term σ Γ A (Ann.eta (.root (.bnd 0)) A)) :
    WFF.instantiate (d := 0) Ctx.NoSlots.slots u
        (eqRec A (Term.eta (.root (.bnd 0)) A (Ctx.ref_insert_root Γ (.bnd 0) A))
          (Term.mono (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).rf A) t)) =
      eqRec A u (Term.castAnn hA t) := by
  rw [WFF.instantiate, WFF.substRoot, WFF.subst_eqRec _ _ _ _ _ A hA]
  refine eqRec_congr (Term.subst_eta_tm _ _ _ A (.root (.bnd 0)) _ u
    (Subst.at_single_root _ _)) ?_
  refine (congrArg (Sigma.mk _) (Term.subst_mono _ _ _ _ t)).trans ?_
  refine ((Term.subst_ren (Ctx.Le.refl Γ) _ _ _ ?_ t).trans
    (congrArg (Sigma.mk _) (Term.mono_refl _ t))).trans (Term.sigma_castAnn hA t)
  intro v T hv
  exact Subst.single_at_ne
    (Ctx.ref_rt_ne ((Ctx.NoSlots.slots (Γ := Γ)).rootFresh (le_refl 0)) hv)

/-- ⭐**Every object has a name**: the equation `η b = t` for a fresh `b` is provable's existential,
    so a witnessed theory contains an instance of it.  (The canonical model no longer needs naming:
    strong T reads `Ind` there, §10.41.) -/
def Proof.exists_eqRec_eta {σ : Signature} {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)}
    {A : VarType} (hA : A.diaFree = true) (t : Term σ Γ A (Ann.eta (.root (.bnd 0)) A)) :
    Proof σ Γ Δ (.ex A (eqRec A (Term.eta (.root (.bnd 0)) A (Ctx.ref_insert_root Γ (.bnd 0) A))
      (Term.mono (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).rf A) t))) :=
  Proof.ex_intro A t
    (Proof.conv (WFF.instantiate_eqRec_slot hA t t).symm (Proof.eqRec_refl A t))

/-- ⭐Filling the slot of `Proof.here_name`'s existential: the subject, weakened past the slot, comes
    back unchanged, and the slot's η-expansion becomes the term.  So a witnessed theory containing
    `WFF.hereEx hT s` contains the atom `Here s (η b₀)` at a declared root — which is what
    `Canon.RealDatum` is made of (§10.13). -/
theorem WFF.instantiate_here_slot {σ : Signature} {Γ : Ctx} [Γ.NoSlots] (hT : ModalSys.T = true)
    {hO : ModalSys.Opt = false}
    {B : VarType} {b : Ann (.VTypeDia B)} (s : Term σ Γ (.VTypeDia B) b) {β : Ann B}
    (u : Term σ Γ B β) :
    WFF.instantiate (d := 0) Ctx.NoSlots.slots u
        (WFF.here hT (Term.mono (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).rf B) s)
          (Term.eta (.root (.bnd 0)) B (Ctx.ref_insert_root Γ (.bnd 0) B))) =
      WFF.here hT s u := by
  rw [WFF.instantiate, WFF.substRoot]
  refine WFF.here_congr hT ?_ ?_
  · refine (congrArg (Sigma.mk _) (Term.subst_mono _ _ _ _ s)).trans ?_
    refine ((Term.subst_ren (Ctx.Le.refl Γ) _ _ _ ?_ s).trans
      (congrArg (Sigma.mk _) (Term.mono_refl _ s)))
    intro v T hv
    exact Subst.single_at_ne
      (Ctx.ref_rt_ne ((Ctx.NoSlots.slots (Γ := Γ)).rootFresh (le_refl 0)) hv)
  · exact Term.subst_eta_tm _ _ _ B (.root (.bnd 0)) _ u (Subst.at_single_root _ _)

/-! ## A hole formula read inside `◇` at the slot

The test formula that turns interchangeability of two `◇`-terms into their `◇`-facts.  A `◇`-typed
term occurs in a formula only inside a `Here` atom, but a `◇`-typed **slot** may also be a witness —
and substituting a `◇`-term for a witness is `Subst.dia`/`SubE.diaBody`: the new witness is the
term's, and the body takes the content address's place.  So instantiating the slot of
`◇_{bnd 0} (ψ read in the slot's view)` with `diatm y bd` gives `◇_y (ψ read with bd in its hole)`,
which is `WFF.viewReadTm`.  The term-level version of this computes by `rfl` (§10.14). -/

/-- ⭐The hole formula `ψ` read inside `◇` **at the slot** `bnd 0`, the slot's content in its hole:
    `WFF.viewRead` at the slot rather than at a free root.  Instantiating the slot with a `◇`-term
    `diatm y bd` reads `ψ` inside `◇_y` with `bd` in its hole (`WFF.instantiate_diaSlot`), so an
    interchangeability instance at this formula is a transfer of `◇`-facts between two names. -/
def WFF.diaSlot {σ : Signature} {Γ : Ctx} [Γ.NoSlots] {A : VarType}
    (ψ : WFF σ (Γ.boxIn.insert (.bnd 0) A) 1) (hk : ModalSys.keepOpt = false := by keepopt_off) :
    WFF σ (Γ.insert (.bnd 0) (.VTypeDia A)) 1 :=
  WFF.dia (.root (.bnd 0)) ⟨A, Ctx.ref_insert_root Γ (.bnd 0) (.VTypeDia A)⟩
    (WFF.renameRoot (.bnd 0) ((Ctx.NoSlots.slots (Γ := Γ.boxIn)).rootFresh (le_refl 0))
      ((Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).rf (.VTypeDia A)).boxIn.trans
        (Ctx.le_boxIn_diaIn _ (.root (.bnd 0))))
      (.step (.root (.bnd 0)) .dia)
      (Ctx.ref_diaIn_of (Ctx.ref_insert_root Γ (.bnd 0) (.VTypeDia A)) hk)
      ((Ctx.NoSlots.slots (Γ := Γ.boxIn)).insert A)
      (((Ctx.NoSlots.slots (Γ := Γ)).insert (.VTypeDia A)).diaIn (.root (.bnd 0))) ψ)

/-- ⭐**Instantiating a `◇`-typed slot used as a witness**: filling the slot of `WFF.diaSlot ψ` with
    the possible object `diatm y bd` gives `◇_y` of `ψ` read with `bd` in its hole.

    The witness of the `◇` node is the instantiating term's (`WFF.subst_dia`, the index reducing
    because the slot is the numeral `bnd 0`).  For the body, the slot's renaming to its own content
    address and then the `◇_y` view of the instantiation compose — `WFF.subst_comp` — to the single
    substitution of `bd` for the slot that `WFF.viewReadTm` is (`WFF.subst_mono` on that side).  The
    one `Subst.Sim` obligation: at the slot both sides give `bd`, through `SubE.diaBody` on the
    instantiating `diatm`; on the box part the instantiation is the identity, which
    `Subst.dia_eq_box_mono` and `Subst.single_at_ne` show entry by entry. -/
theorem WFF.instantiate_diaSlot {σ : Signature} {Γ : Ctx} [Γ.NoSlots] {A : VarType}
    (ψ : WFF σ (Γ.boxIn.insert (.bnd 0) A) 1) {y : VarSymb}
    (hy : ∃ X, Γ.ref y = some (.VTypeDia X)) {a : Ann A} (bd : Term σ (Γ.diaIn y) A a)
    (_hO : ModalSys.Opt = false := by opt_off) :
    WFF.instantiate Ctx.NoSlots.slots (Term.diatm y hy bd) (WFF.diaSlot ψ) =
      WFF.dia y hy (WFF.viewReadTm bd ψ) := by
  have hΓ : Γ.SlotsFrom 0 := Ctx.NoSlots.slots
  have hr : Γ.RootFresh (.bnd 0) := hΓ.rootFresh le_rfl
  have hrb : Γ.boxIn.RootFresh (.bnd 0) := (Ctx.NoSlots.slots (Γ := Γ.boxIn)).rootFresh le_rfl
  have hslot : (Γ.insert (.bnd 0) (.VTypeDia A)).ref (.root (.bnd 0)) = some (.VTypeDia A) :=
    Ctx.ref_insert_root Γ (.bnd 0) (.VTypeDia A)
  have hθ := Subst.ok_single (σ := σ) (r := .bnd 0) (Ctx.Le.refl Γ)
    (e := .tm (Term.diatm y hy bd)) (T := .VTypeDia A) rfl
  have hc := Subst.coh_single (σ := σ) hr (Ctx.Le.refl Γ)
    (e := .tm (Term.diatm y hy bd)) (T := .VTypeDia A) rfl
  have hidx : Subst.singleIdx (σ := σ) (.bnd 0) (.tm (Term.diatm y hy bd)) (.root (.bnd 0)) = y :=
    rfl
  have hw : ((Subst.single (σ := σ) (.bnd 0) (.tm (Term.diatm y hy bd))).at
      (.root (.bnd 0))).idxAlong [] = y := rfl
  unfold WFF.instantiate WFF.substRoot WFF.diaSlot
  refine (WFF.subst_dia _ hθ hc (hΓ.insert _) hΓ ⟨A, hslot⟩ y hidx hy
    (Subst.ok_dia hθ ⟨A, hslot⟩ hw) (Subst.coh_dia hθ hc ⟨A, hslot⟩)
    (hΓ.diaIn y) _).trans ?_
  refine congrArg (WFF.dia y hy) ?_
  -- the body: compose the slot's renaming with the `◇_y` view of the instantiation
  have hθ₃ := Subst.ok_single (σ := σ) (r := .bnd 0) (Ctx.le_boxIn_diaIn Γ y)
    (e := .tm bd) (T := A) rfl
  have hc₃ := Subst.coh_single (σ := σ) hrb (Ctx.le_boxIn_diaIn Γ y) (e := .tm bd) (T := A) rfl
  unfold WFF.renameRoot
  refine (WFF.subst_comp _ _ _ _ _ _ _ hθ₃ hc₃ _ _ _ ?_ ψ).trans ?_
  · refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v U hlp hv => ?_
    rw [Subst.comp_apply]
    by_cases hvr : v = .root (.bnd 0)
    · subst hvr
      rw [Subst.single_root, Subst.single_root, SubE.comp_ren,
        Subst.at_nonproj _ (show (VarSymb.step (.root (.bnd 0)) .dia).lastProj = false from rfl)]
      change SubE.Sim _ (.tm bd)
        (if (VarSymb.root (.bnd 0)) = .root (.bnd 0) then
          ((Subst.single (σ := σ) (.bnd 0) (.tm (Term.diatm y hy bd))).at
            (.root (.bnd 0))).diaBody y
        else .hide)
      rw [if_pos rfl]
      change SubE.Sim _ (.tm bd) (if h : y = y then .tm (Term.mono _ bd) else .hide)
      rw [dif_pos rfl, Term.mono_refl]
      exact .refl _
    · have hv' : Γ.boxIn v = some U := Ctx.insert_ne_some hv hvr
      have hvr' : Γ.boxIn.ref v = some U := (Ctx.ref_nonproj Γ.boxIn hlp).trans hv'
      rw [Subst.single_ne _ hvr, Subst.single_ne _ hvr, SubE.comp_ren,
        Subst.dia_eq_box_mono _ _ y v U hvr', Subst.at_nonproj _ hlp]
      match v, hv' with
      | .step u .box, hv' =>
          obtain ⟨hk, hu⟩ := Ctx.boxIn_box hv'
          change SubE.Sim _ (.ren (.step u .box))
            ((((Subst.single (σ := σ) (.bnd 0) (.tm (Term.diatm y hy bd))).at u).unbox).mono _)
          rw [Subst.single_at_ne (Ctx.ref_rt_ne hr hu)]
          change SubE.Sim _ (.ren (.step u .box)) (.ren u.inner)
          rw [VarSymb.inner_box hk]
          exact .refl _
      | .step u .keep, hv' =>
          obtain ⟨_, hu, _⟩ := Ctx.boxIn_keep hv'
          change SubE.Sim _ (.ren (.step u .keep))
            ((((Subst.single (σ := σ) (.bnd 0) (.tm (Term.diatm y hy bd))).at u).keepE).mono _)
          rw [Subst.single_at_ne (Ctx.ref_rt_ne hr hu)]
          exact .refl _
  · rw [WFF.viewReadTm, WFF.instantiate, WFF.substRoot,
      WFF.subst_mono ((Ctx.le_boxIn_diaIn Γ y).insert (.bnd 0) A) _ _ _
        ((Ctx.NoSlots.slots (Γ := Γ.boxIn)).insert A) _ _ ψ]

/-! ## Functionality as an equation, where one is available -/

/-- ⭐**Functionality**: a possible object has one realisation here.  No longer primitive — it is
    `Proof.here_subst` at the hole formula `eqRec A (η slot) t`, whose `t`-instance is
    reflexivity and
    whose `t'`-instance is the equation, read back by `WFF.instantiate_eqRec_slot` and turned
    round by
    `Proof.eqRec_symm` (§10.11).

    It stays `◇`-free, and that is not a restriction but the shape of the statement: `WFF.eqRec`
    compares two terms at **one** annotation, which at a `◇`-free type is automatic
    (`Ann.eq_of_diaFree`) and at a `◇`-typed one would mean one witness.  Where the annotations may
    differ, functionality is `here_subst` itself. -/
def Proof.here_fun {σ : Signature} {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)}
    (hT : ModalSys.T = true) {hO : ModalSys.Opt = false} {A : VarType} (hA : A.diaFree = true)
    {b : Ann (.VTypeDia A)}
    (s : Term σ Γ (.VTypeDia A) b) {a : Ann A} (t t' : Term σ Γ A a)
    (p : Proof σ Γ Δ (WFF.here hT s t)) (p' : Proof σ Γ Δ (WFF.here hT s t')) :
    Proof σ Γ Δ (eqRec A t t') := by
  obtain rfl := Ann.eq_of_diaFree hA a (Ann.eta (.root (.bnd 0)) A)
  refine Proof.eqRec_symm A (Proof.conv (WFF.instantiate_eqRec_slot hA t' t) ?_)
  exact Proof.here_subst hT s t t' _ p p'
    (Proof.conv (WFF.instantiate_eqRec_slot hA t t).symm (Proof.eqRec_refl A t))


/-- A term weakened past the slot, the slot then filled, is the term. -/
theorem Term.subst_single_mono_sig {σ : Signature} {Γ : Ctx} [Γ.NoSlots]
    {A : VarType} {a : Ann A} (t : Term σ Γ A a) {B : VarType} {b : Ann B} (u : Term σ Γ B b) :
    (⟨_, Term.subst (Subst.singleIdx (.bnd 0) (.tm t)) (Subst.single (.bnd 0) (.tm t))
        (Subst.ok_single (Ctx.Le.refl Γ) rfl)
        (Subst.coh_single ((Ctx.NoSlots.slots (Γ := Γ)).rootFresh (le_refl 0)) (Ctx.Le.refl Γ) rfl)
        (Term.mono (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).rf A) u)⟩ :
        Σ c, Term σ Γ B c) = ⟨b, u⟩ :=
  (congrArg (Sigma.mk _) (Term.subst_mono _ _ _ _ u)).trans
    ((Term.subst_ren (Ctx.Le.refl Γ) _ _ _ (fun _ _ hv => Subst.single_at_ne
      (Ctx.ref_rt_ne ((Ctx.NoSlots.slots (Γ := Γ)).rootFresh (le_refl 0)) hv)) u).trans
      (congrArg (Sigma.mk _) (Term.mono_refl _ u)))

/-- A closed hole term weakened into a context and filled there is the hole term filled. -/
theorem Term.holeRead_eq_holeAt {σ : Signature} {Γ : Ctx} [Γ.NoSlots] {A : VarType}
    {a : Ann A} (t : Term σ Γ A a) {B : VarType} {b : Ann B}
    (s : Term σ (Ctx.empty.insert (.bnd 0) A) B b) : Term.holeRead t s = Term.holeAt t s :=
  Term.subst_mono _ _ _ _ s

/-! ## Filling a bound variable -/

section InstBind

variable {σ : Signature}

/-- Filling a bound variable, at a later context, is substituting the variable. -/
theorem WFF.instantiate_bindFree {Γ Γ' : Ctx} [Γ.NoSlots] [Γ'.NoSlots] (h : Γ.Le Γ') (c : ℕ)
    (hc : Γ.RootFresh (.free c)) {T : VarType} {x₀ : Ann T} (x : Term σ Γ' T x₀)
    (ψ : WFF σ (Γ.insert (.free c) T) 0) :
    WFF.instantiate Ctx.NoSlots.slots x (WFF.mono (h.insert (.bnd 0) T)
        (WFF.bindFree c hc Ctx.NoSlots.slots T ψ)) =
      WFF.subst (Subst.singleIdx (.free c) (.tm x)) (Subst.single (.free c) (.tm x))
        (Subst.ok_single h rfl) (Subst.coh_single hc h rfl)
        ((Ctx.NoSlots.slots (Γ := Γ)).insertFree c T) Ctx.NoSlots.slots ψ := by
  have hfr : Γ.RootFresh (.bnd 0) := (Ctx.NoSlots.slots (Γ := Γ)).rootFresh le_rfl
  unfold WFF.instantiate WFF.substRoot
  refine (WFF.subst_mono (h.insert (.bnd 0) T) _ _ _
    ((Ctx.NoSlots.slots (Γ := Γ)).insert T) _ _ _).trans ?_
  unfold WFF.bindFree WFF.renameRoot
  refine WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _ ?_ ψ
    (Subst.simHomes_comp_idL _ _ (fun hU => Subst.homesFit_of_le (θ := Subst.single (σ := σ)
      (.bnd 0) (.tm x)) h (fun _ => HEq.rfl) hU) rfl (fun _ => HEq.rfl) fun _ => rfl)
  refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_
  intro v U hlp hv
  rw [Subst.comp_apply]
  by_cases hvr : v = .root (.free c)
  · subst hvr
    rw [Subst.single_root, Subst.single_root, SubE.comp_ren, Subst.at_single_root]
    exact .refl _
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    rw [Subst.single_ne _ hvr, Subst.single_ne _ hvr, SubE.comp_ren,
      Subst.single_at_ne (Ctx.ref_rt_ne hfr ((Ctx.ref_nonproj Γ hlp).trans hv'))]
    exact .refl _

end InstBind

end V12M
