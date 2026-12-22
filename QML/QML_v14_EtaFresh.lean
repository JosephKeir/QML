import QML.QML_v14_TermT
import QML.QML_v14_MoveSubst

/-!
# QML v14 — the fresh root and its η-expansion give the same formula

`WFF.instEta φ = WFF.instFresh φ` (`WFF.instEta_eq_instFresh`): substituting a binder's slot by
the fresh root, or by the fresh root η-expanded as a term, gives literally the same formula.
Formulas hold only base-type terms, opened contents and the possible objects of `◇`-terms; along
every address an η-expanded entry yields the same base term, content and possible object as the
address itself.

* **Observational agreement** (`SubE.ObsIn L`): two entries agree on every chain of steps, as far
  as one can tell where both fit in `L`: the same base term, the same possible object, the same
  content.
* **Substitutions that agree give the same result** (`WFF.subst_obs`), at every tree the
  target grows to.
* ⭐**The η-expanded address agrees with the address** along every chain of steps
  (`SubE.obsAt_eta`), by induction on the chain: each step into the η-expansion is the
  η-expansion of the step's address, except an `@t`-step at the wrong world, where the two entries
  never both fit (`SubE.tm_shows`, `SubE.ren_shows`: an entry fits only where its view moves, or
  where its address is typed).

So the sequent calculus's `∀R`/`∃L` (`QML_v14_Seq`) take the fresh root as natural deduction does
(`instFresh`), and identity, whose `∀L`/`∃R` instantiate at the η-expanded root, meets them
through this equation.  Below `QML_v14_Seq` (no Leibniz needed).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

namespace SubE

/-- Steps into an entry, in order. -/
def projs : SubE σ → List Step → SubE σ
  | e, [] => e
  | e, s :: ss => projs (e.proj s) ss

theorem projs_hide : ∀ ss : List Step, (SubE.hide : SubE σ).projs ss = .hide
  | [] => rfl
  | _ :: ss => projs_hide ss

/-- ⭐**Two entries agree, where both fit in `L`**: the same base term, the same possible object,
    the same content. -/
structure ObsAt (L : Tree) (a b : SubE σ) : Prop where
  toTerm : ∀ {W : View} (_ : W.tree = L) (h₁ : a.Fits W.tree W.focus .base)
    (h₂ : b.Fits W.tree W.focus .base), a.toTerm h₁ = b.toTerm h₂
  held : ∀ {p : Pos} {A A' : Ty}, a.Fits L p (.dia A) → b.Fits L p (.dia A') → a.held = b.held
  wIdx : ∀ {p : Pos} {X X' : Ty}, a.FitsW L p X → b.FitsW L p X' → a.wIdx = b.wIdx

/-- ⭐**Two entries agree along every chain of steps**, where both fit in `L`. -/
def ObsIn (L : Tree) (a b : SubE σ) : Prop := ∀ ss, ObsAt L (a.projs ss) (b.projs ss)

theorem ObsAt.refl (L : Tree) (a : SubE σ) : ObsAt L a a :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem ObsIn.refl (L : Tree) (a : SubE σ) : ObsIn L a a := fun _ => ObsAt.refl L _

theorem ObsIn.here {L : Tree} {a b : SubE σ} (h : ObsIn L a b) : ObsAt L a b := h []

theorem ObsIn.proj {L : Tree} {a b : SubE σ} (h : ObsIn L a b) (s : Step) :
    ObsIn L (a.proj s) (b.proj s) := fun ss => h (s :: ss)

theorem ObsAt.hide_left (L : Tree) (b : SubE σ) : ObsAt L .hide b :=
  ⟨fun _ h => h.elim, fun h => h.elim, fun h => h.elim⟩

theorem ObsIn.hide_left (L : Tree) (b : SubE σ) : ObsIn L .hide b := fun ss => by
  rw [projs_hide]
  exact ObsAt.hide_left L _

end SubE

/-! ## Agreeing substitutions -/

namespace Subst

/-- ⭐**Two substitutions agree at every tree from `L₀` on.** -/
def ObsFrom (L₀ : Tree) (θ₁ θ₂ : Subst σ) : Prop :=
  ∀ L, L₀.Le L → ∀ r, (θ₁.root r).ObsIn L (θ₂.root r)

theorem ObsFrom.at {L₀ : Tree} {θ₁ θ₂ : Subst σ} (h : ObsFrom L₀ θ₁ θ₂) {L : Tree}
    (hL : L₀.Le L) : ∀ v, (θ₁.at v).ObsIn L (θ₂.at v)
  | .root r => h L hL r
  | .step v s => (ObsFrom.at h hL v).proj s

theorem ObsFrom.mono {L₀ L₁ : Tree} {θ₁ θ₂ : Subst σ} (h : ObsFrom L₀ θ₁ θ₂) (hL : L₀.Le L₁) :
    ObsFrom L₁ θ₁ θ₂ := fun L hL' => h L (hL.trans hL')

theorem ObsFrom.under {L₀ : Tree} {θ₁ θ₂ : Subst σ} (h : ObsFrom L₀ θ₁ θ₂) (p : Pos) (d d' : ℕ) :
    ObsFrom L₀ (θ₁.under p d d') (θ₂.under p d d') := fun L hL r => by
  unfold Subst.under Subst.set
  dsimp only
  split_ifs
  · exact SubE.ObsIn.refl L _
  · exact h L hL r

end Subst

mutual
  /-- Agreeing substitutions give the same function applications. -/
  theorem Func.subst_obs {θ₁ θ₂ : Subst σ} {L₀ : Tree} (hθ : Subst.ObsFrom L₀ θ₁ θ₂) :
      {V W₁ W₂ : View} → (h₁ : θ₁.On V W₁) → (h₂ : θ₂.On V W₂) → W₁ = W₂ → L₀.Le W₁.tree →
      {n : ℕ} → (f : Func σ V n) → HEq (Func.subst h₁ f) (Func.subst h₂ f)
    | _, _, _, _, _, e, _, _, .F _ => by subst e; rfl
    | _, _, _, h₁, h₂, e, hL, _, .eval f t => by
        have i₁ := Func.subst_obs hθ h₁ h₂ e hL f
        have i₂ := Term.subst_obs hθ h₁ h₂ e hL t
        subst e
        exact heq_of_eq (congrArg₂ Func.eval (eq_of_heq i₁) (eq_of_heq i₂))

  /-- ⭐**Agreeing substitutions give the same terms.** -/
  theorem Term.subst_obs {θ₁ θ₂ : Subst σ} {L₀ : Tree} (hθ : Subst.ObsFrom L₀ θ₁ θ₂) :
      {V W₁ W₂ : View} → (h₁ : θ₁.On V W₁) → (h₂ : θ₂.On V W₂) → W₁ = W₂ → L₀.Le W₁.tree →
      {T : Ty} → (t : Term σ V T) → HEq (Term.subst h₁ t) (Term.subst h₂ t)
    | _, _, _, h₁, h₂, e, hL, _, .var v hv => by
        subst e
        exact heq_of_eq ((hθ.at hL v).here.toTerm rfl _ _)
    | _, _, _, h₁, h₂, e, hL, _, .func f => by
        have i := Func.subst_obs hθ h₁ h₂ e hL f
        subst e
        exact heq_of_eq (congrArg Term.func (eq_of_heq i))
    | _, _, _, _, _, e, _, _, .unit => by subst e; rfl
    | _, _, _, h₁, h₂, e, hL, _, .pair t s => by
        have i₁ := Term.subst_obs hθ h₁ h₂ e hL t
        have i₂ := Term.subst_obs hθ h₁ h₂ e hL s
        subst e
        exact Term.pair_heq rfl rfl i₁ i₂
    | _, W₁, _, h₁, h₂, e, hL, _, .nutm t => by
        have i := Term.subst_obs hθ h₁.child h₂.child (congrArg View.child e)
          (hL.trans W₁.tree_child) t
        subst e
        rw [Term.subst, Term.subst]
        exact (Term.cast_heq _ _).trans ((Term.nutm_heq rfl i).trans (Term.cast_heq _ _).symm)
    | _, _, _, h₁, h₂, e, hL, _, .atm t ha u => by
        have i := Term.subst_obs hθ (h₁.at t ha.has.2 rfl (h₁.arrow ha).has.2)
          (h₂.at t ha.has.2 rfl (h₂.arrow ha).has.2) (by subst e; rfl) hL u
        subst e
        exact Term.atm_heq rfl rfl _ _ i
    | _, W₁, _, h₁, h₂, e, hL, _, .diatm x hx hA u => by
        have hheld : (θ₁.at x).held = (θ₂.at x).held := hx.elim fun _ hX => by
          subst e
          exact (hθ.at hL x).here.held (h₁.fits hX) (h₂.fits hX)
        have i := Term.subst_obs hθ (h₁.diaBody hx (h₁.held hx)) (h₂.diaBody hx (h₂.held hx))
          (by subst e; exact View.diaBody_congr hheld _ _)
          (hL.trans (W₁.tree_child.trans (Tree.le_openW _ _))) u
        subst e
        rw [Term.subst, Term.subst]
        exact (Term.cast_heq _ _).trans
          ((Term.diatm_heq hheld rfl _ _ _ _ i).trans (Term.cast_heq _ _).symm)
end

/-- Agreeing substitutions give the same relation applications. -/
theorem Rel.subst_obs {θ₁ θ₂ : Subst σ} {L₀ : Tree} (hθ : Subst.ObsFrom L₀ θ₁ θ₂)
    {V W₁ W₂ : View} (h₁ : θ₁.On V W₁) (h₂ : θ₂.On V W₂) (e : W₁ = W₂) (hL : L₀.Le W₁.tree) :
    {n : ℕ} → (r : Rel σ V n) → HEq (Rel.subst h₁ r) (Rel.subst h₂ r)
  | _, .R _ => by subst e; rfl
  | _, .eval r t => by
      have i₁ := Rel.subst_obs hθ h₁ h₂ e hL r
      have i₂ := Term.subst_obs hθ h₁ h₂ e hL t
      subst e
      exact heq_of_eq (congrArg₂ Rel.eval (eq_of_heq i₁) (eq_of_heq i₂))

/-- ⭐⭐**Agreeing substitutions give the same formula.** -/
theorem WFF.subst_obs : {Γ Δ₁ Δ₂ : Ctx} → {θ₁ θ₂ : Subst σ} → {L₀ : Tree} →
    Subst.ObsFrom L₀ θ₁ θ₂ → (h₁ : θ₁.OnC Γ Δ₁) → (h₂ : θ₂.OnC Γ Δ₂) → Δ₁ = Δ₂ →
    L₀.Le Δ₁.tree → (φ : WFF σ Γ) → HEq (WFF.subst h₁ φ) (WFF.subst h₂ φ)
  | _, _, _, _, _, _, hθ, h₁, h₂, e, hL, .atom r => by
      have i := Rel.subst_obs hθ h₁.view h₂.view (congrArg Ctx.toView e) hL r
      subst e
      exact heq_of_eq (congrArg WFF.atom (eq_of_heq i))
  | _, _, _, _, _, _, hθ, h₁, h₂, e, hL, .eq s t => by
      have i₁ := Term.subst_obs hθ h₁.view h₂.view (congrArg Ctx.toView e) hL s
      have i₂ := Term.subst_obs hθ h₁.view h₂.view (congrArg Ctx.toView e) hL t
      subst e
      exact heq_of_eq (congrArg₂ WFF.eq (eq_of_heq i₁) (eq_of_heq i₂))
  | _, _, _, _, _, _, _, _, _, e, _, .top => by subst e; rfl
  | _, _, _, _, _, _, _, _, _, e, _, .bot => by subst e; rfl
  | _, _, _, _, _, _, hθ, h₁, h₂, e, hL, .and φ ψ => by
      have i₁ := WFF.subst_obs hθ h₁ h₂ e hL φ
      have i₂ := WFF.subst_obs hθ h₁ h₂ e hL ψ
      subst e
      exact heq_of_eq (congrArg₂ WFF.and (eq_of_heq i₁) (eq_of_heq i₂))
  | _, _, _, _, _, _, hθ, h₁, h₂, e, hL, .or φ ψ => by
      have i₁ := WFF.subst_obs hθ h₁ h₂ e hL φ
      have i₂ := WFF.subst_obs hθ h₁ h₂ e hL ψ
      subst e
      exact heq_of_eq (congrArg₂ WFF.or (eq_of_heq i₁) (eq_of_heq i₂))
  | _, _, _, _, _, _, hθ, h₁, h₂, e, hL, .imp φ ψ => by
      have i₁ := WFF.subst_obs hθ h₁ h₂ e hL φ
      have i₂ := WFF.subst_obs hθ h₁ h₂ e hL ψ
      subst e
      exact heq_of_eq (congrArg₂ WFF.imp (eq_of_heq i₁) (eq_of_heq i₂))
  | Γ, Δ₁, _, _, _, _, hθ, h₁, h₂, e, hL, .all T hT φ => by
      subst e
      have hT₁ : Δ₁.toView.WfTy T := h₁.view.wfTy hT
      have i := WFF.subst_obs (hθ.under Γ.focus Γ.sd Δ₁.sd) (h₁.bind T hT hT₁)
        (h₂.bind T hT hT₁) rfl
        (hL.trans (Tree.le_modify fun ℓ _ => Layer.le_bindF
          (Tree.slotsBelow_nextSlot _ _ ℓ ‹_›) _)) φ
      exact heq_of_eq (congrArg (WFF.all T _) (eq_of_heq i))
  | Γ, Δ₁, _, _, _, _, hθ, h₁, h₂, e, hL, .ex T hT φ => by
      subst e
      have hT₁ : Δ₁.toView.WfTy T := h₁.view.wfTy hT
      have i := WFF.subst_obs (hθ.under Γ.focus Γ.sd Δ₁.sd) (h₁.bind T hT hT₁)
        (h₂.bind T hT hT₁) rfl
        (hL.trans (Tree.le_modify fun ℓ _ => Layer.le_bindF
          (Tree.slotsBelow_nextSlot _ _ ℓ ‹_›) _)) φ
      exact heq_of_eq (congrArg (WFF.ex T _) (eq_of_heq i))
  | _, Δ₁, _, _, _, _, hθ, h₁, h₂, e, hL, .nu m hm φ => by
      have hm₁ : Δ₁.tree.Has m := h₁.view.ok.sk.has m hm
      have i := WFF.subst_obs hθ (h₁.nu m hm hm₁) (h₂.nu m hm (e ▸ hm₁)) (by subst e; rfl)
        (hL.trans (Δ₁.inc_nu m hm₁).tree) φ
      subst e
      exact heq_of_eq (congrArg (WFF.nu m _) (eq_of_heq i))
  | _, _, _, _, _, _, hθ, h₁, h₂, e, hL, .goto t ha φ => by
      have i := WFF.subst_obs hθ (h₁.goto t ha (h₁.view.arrow ha)) (h₂.goto t ha (h₂.view.arrow ha))
        (by subst e; rfl) hL φ
      subst e
      exact heq_of_eq (congrArg (WFF.goto t _) (eq_of_heq i))
  | Γ, Δ₁, _, θ₁, θ₂, _, hθ, h₁, h₂, e, hL, .opn y hy φ => by
      have hwit : θ₁.wit y = θ₂.wit y := hy.elim fun _ hX => by
        subst e
        exact (hθ.at hL y).here.wIdx (h₁.view.ok.fitsW Γ.good Δ₁.good hX)
          (h₂.view.ok.fitsW Γ.good Δ₁.good hX)
      have i := WFF.subst_obs hθ (h₁.openW y hy (h₁.view.wit hy)) (h₂.openW y hy (h₂.view.wit hy))
        (by subst e; exact Ctx.openW_congr' rfl hwit _ _) (hL.trans (Tree.le_openW _ _)) φ
      subst e
      exact WFF.opn_heq rfl hwit _ _ i

/-! ## The η-expanded root, along a chain of steps -/

/-- A map of trees restricted to a smaller tree, agreeing with another map there. -/
theorem Tree.Moves.restrict {ρ ρ' : Pos → Pos} {ν : Root → Name} {L₁ L₂ L' : Tree} {bd : ℕ}
    (h : Tree.Moves ρ' L₂ L' ν) (hle : L₁.Le L₂) (hg : L₁.Good bd)
    (e : ∀ q, L₁.Has q → ρ' q = ρ q) : Tree.Moves ρ L₁ L' ν := by
  have h₁ : Tree.Moves ρ' L₁ L' ν := (Tree.Moves.of_le hle).comp h
  refine ⟨fun q ℓ hq => ?_, fun q b hq hb => ?_, h₁.bnd⟩
  · obtain ⟨ℓ', hℓ', hm⟩ := h₁.layer q ℓ hq
    rw [← e q ⟨ℓ, hq⟩]
    exact ⟨ℓ', hℓ', Tree.Moves.layer_congr (ρ := ρ') (ν := ν) hg e hq hm⟩
  · rw [← e q hq, ← e _ hb]
    exact h₁.up q b hq hb

theorem Tree.Ref.step_inv {L : Tree} {v : Addr} : ∀ {s : Step} {U : Ty}, L.Ref (.step v s) U →
    ∃ U', L.Ref v U'
  | .fst, _, ⟨_, h⟩ => ⟨_, h⟩
  | .snd, _, ⟨_, h⟩ => ⟨_, h⟩
  | .app _, _, ⟨_, h, _⟩ => ⟨_, h⟩
  | .at _, _, h => ⟨_, h⟩
  | .dia _, _, ⟨_, h, _⟩ => ⟨_, h⟩

theorem Tree.Wit.step_inv {L : Tree} {v : Addr} : ∀ {s : Step} {X : Ty}, L.Wit (.step v s) X →
    ∃ U', L.Ref v U'
  | .dia _, _, ⟨_, h, _⟩ => ⟨_, h⟩
  | .fst, _, h => h.elim
  | .snd, _, h => h.elim
  | .app _, _, h => h.elim
  | .at _, _, h => h.elim

namespace SubE

/-- An entry **shows itself** in `L`: it fits a value or a possible content somewhere. -/
def Shows (L : Tree) (e : SubE σ) : Prop :=
  (∃ p A, e.Fits L p A) ∨ ∃ p X, e.FitsW L p X

/-- Entries that never both show themselves agree. -/
theorem ObsAt.of_not {L : Tree} {a b : SubE σ} (h : a.Shows L → b.Shows L → False) :
    ObsAt L a b :=
  ⟨fun eW h₁ h₂ => by subst eW; exact (h (.inl ⟨_, _, h₁⟩) (.inl ⟨_, _, h₂⟩)).elim,
    fun h₁ h₂ => (h (.inl ⟨_, _, h₁⟩) (.inl ⟨_, _, h₂⟩)).elim,
    fun h₁ h₂ => (h (.inr ⟨_, _, h₁⟩) (.inr ⟨_, _, h₂⟩)).elim⟩

theorem shows_hide {L : Tree} (ss : List Step) (h : ((SubE.hide : SubE σ).projs ss).Shows L) :
    False := by
  rw [projs_hide] at h
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact h
  · exact h

/-- ⭐**A term entry shows itself only where its view moves**, into a larger tree. -/
theorem tm_shows {L : Tree} : ∀ (ss : List Step) {V : View} {U : Ty} (t : Term σ V U)
    {f : Pos → Pos} {ν : Root → Name} {E : SubE σ},
    (E = .tm V U t f ν ∨ ∃ z, E = .body z V U t f ν) → (E.projs ss).Shows L →
    ∃ L', L.Le L' ∧ Tree.Moves f V.tree L' ν
  | [], V, U, t, f, ν, E, hE, h => by
      rcases hE with rfl | ⟨z, rfl⟩
      · rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact ⟨L, .refl L, h.moves⟩
        · exact h.elim
      · rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact ⟨L, .refl L, h.1.moves⟩
        · exact ⟨_, Tree.le_openW L z, h.2.2.moves⟩
  | s :: ss, V, U, t, f, ν, E, hE, h => by
      have e : E.proj s = projTm V f ν U t s := by rcases hE with rfl | ⟨z, rfl⟩ <;> rfl
      change ((E.proj s).projs ss).Shows L at h
      rw [e] at h
      cases t <;> cases s
      all_goals first | exact (shows_hide ss h).elim | skip
      case pair.fst a b => exact tm_shows ss a (.inl rfl) h
      case pair.snd a b => exact tm_shows ss b (.inl rfl) h
      case nutm.app t l =>
        obtain ⟨L', hL, hm⟩ := tm_shows ss t (.inl rfl) h
        exact ⟨L', hL, hm.restrict V.tree_child V.good
          fun q hq => upd_ne (V.ne_newAt hq V.focus)⟩
      case atm.at t₀ ha u t => exact tm_shows ss u (.inl rfl) h
      case diatm.dia x hx hA u l =>
        obtain ⟨L', hL, hm⟩ := tm_shows ss u (.inr ⟨_, rfl⟩) h
        exact ⟨L', hL, hm.restrict (V.tree_child.trans (Tree.le_openW _ _)) V.good
          fun q hq => upd_ne (V.ne_newAt hq V.focus)⟩

/-- An address entry shows itself only where the address is typed or a possible content. -/
theorem ren_shows {L : Tree} : ∀ (ss : List Step) (v : Addr),
    ((SubE.ren v : SubE σ).projs ss).Shows L → (∃ U, L.Ref v U) ∨ ∃ X, L.Wit v X
  | [], v, h => by
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact .inl ⟨_, h.2⟩
      · exact .inr ⟨_, h.2⟩
  | s :: ss, v, h => by
      rcases ren_shows ss (.step v s) h with ⟨U, hU⟩ | ⟨X, hX⟩
      · exact .inl (Tree.Ref.step_inv hU)
      · exact .inl (Tree.Wit.step_inv hX)

theorem ty_move_base {f : Pos → Pos} {ν : Root → Name} : ∀ {T : Ty}, T.move f ν = .base →
    T = .base
  | .base, _ => rfl
  | .unit, e => by cases e
  | .prod _ _, e => by cases e
  | .nu _, e => by cases e
  | .at _ _, e => by cases e
  | .dia _, e => by cases e

theorem ty_move_dia {f : Pos → Pos} {ν : Root → Name} {A' : Ty} : ∀ {T : Ty},
    T.move f ν = .dia A' → ∃ A, T = .dia A
  | .base, e => by cases e
  | .unit, e => by cases e
  | .prod _ _, e => by cases e
  | .nu _, e => by cases e
  | .at _ _, e => by cases e
  | .dia _, _ => ⟨_, rfl⟩

/-- ⭐**An η-expanded address agrees with the address** along every chain of steps: an entry
    holding `w`'s η-expansion, moved by `f`, against `w`'s image `a`. -/
theorem obsAt_eta {L : Tree} : ∀ (ss : List Step) {V : View} {T : Ty} (w : Addr)
    (hw : V.Ty w T) (hT : V.tree.WfTy V.focus T) {f : Pos → Pos} {ν : Root → Name} (a : Addr),
    w.move f ν = a → ∀ {E : SubE σ},
    (E = .tm V T (Term.eta T w hw hT) f ν ∨ E = .body a V T (Term.eta T w hw hT) f ν) →
    ObsAt L (E.projs ss) ((SubE.ren a).projs ss)
  | [], V, T, w, hw, hT, f, ν, a, ha, E, hE => by
      have hk : ∀ {L' p U'}, E.Fits L' p U' → TmFits L' p V T f ν U' := fun h => by
        rcases hE with rfl | rfl
        · exact h
        · exact h.1
      refine ⟨fun _ h₁ _ => ?_, fun h₁ _ => ?_, fun h₁ _ => ?_⟩
      · obtain rfl := ty_move_base (hk h₁).ty
        subst ha
        rcases hE with rfl | rfl <;> (simp only [SubE.toTerm]; rw [Term.eta]; rfl)
      · obtain ⟨A, rfl⟩ := ty_move_dia (hk h₁).ty
        subst ha
        have eA : (A.inst 0 V.c).abst 0 V.c = A :=
          Ty.abst_inst (V.not_has_bd V.focus) 0 A (V.good.ref hw.2).2
        have key : heldTm V f ν (.dia A) (Term.eta (σ := σ) (.dia A) w hw hT) = w.move f ν := by
          rw [Term.eta]
          exact (heldTm_heq (congrArg Ty.dia eA) (Term.dia_cast_heq eA _).symm).symm
        rcases hE with rfl | rfl
        · exact key
        · exact key
      · rcases hE with rfl | rfl
        · exact h₁.elim
        · rfl
  | s :: ss, V, T, w, hw, hT, f, ν, a, ha, E, hE => by
      have e : E.proj s = projTm V f ν T (Term.eta T w hw hT) s := by
        rcases hE with rfl | rfl <;> rfl
      change ObsAt L ((E.proj s).projs ss) ((SubE.ren (.step a s)).projs ss)
      rw [e]
      subst ha
      have hfix : ∀ (l : Pos) (v : Addr), V.tree.SuppAddr v →
          v.move (upd f V.c l) ν = v.move f ν := fun l v hv =>
        Addr.move_congr (fun q hq => upd_ne (V.ne_newAt hq V.focus))
          (fun r hr => ⟨upd_ne (V.ne_newAt hr.has V.focus), rfl⟩) hv
      cases T with
      | base =>
          rw [Term.eta]
          exact ObsIn.hide_left L _ ss
      | unit =>
          rw [Term.eta]
          exact ObsIn.hide_left L _ ss
      | prod A B =>
          rw [Term.eta]
          cases s
          case fst => exact obsAt_eta ss _ _ _ _ rfl (.inl rfl)
          case snd => exact obsAt_eta ss _ _ _ _ rfl (.inl rfl)
          all_goals exact ObsIn.hide_left L _ ss
      | nu B =>
          have eB : (B.inst 0 V.c).abst 0 V.c = B :=
            Ty.abst_inst (V.not_has_bd V.focus) 0 B (V.good.ref hw.2).2
          cases s
          case app l =>
            have hB := hT.nu_inv V.bd (V.good.freshB (Nat.le_refl _)) true
            have key : projTm V f ν (.nu B) (Term.eta (σ := σ) (.nu B) w hw hT) (.app l) =
                .tm V.child _ (Term.eta (B.inst 0 V.c) (V := V.child) (.step w (.app V.c))
                  (View.ty_app hw) hB) (upd f V.c l) ν := by
              rw [Term.eta]
              exact projTm_heq (congrArg Ty.nu eB).symm (Term.nu_cast_heq eB _) _
            rw [key]
            refine obsAt_eta ss _ _ _ _ ?_ (.inl rfl)
            simp only [Addr.move, Step.move, upd_self]
            rw [hfix l w (V.good.ref hw.2).1]
          all_goals
            rw [Term.eta, projTm_heq (congrArg Ty.nu eB).symm (Term.nu_cast_heq eB _)]
            exact ObsIn.hide_left L _ ss
      | «at» r A =>
          cases r with
          | bnd i => exact (Tree.WfTy.not_at_bnd hT).elim
          | free t₀ =>
              rw [Term.eta]
              cases s
              case «at» t =>
                by_cases et : f t₀ = t
                · subst et
                  exact obsAt_eta ss _ _ _ _ rfl (.inl rfl)
                · refine ObsAt.of_not fun h₁ h₂ => ?_
                  obtain ⟨L', hL, hm⟩ := tm_shows ss _ (.inl rfl) h₁
                  rcases ren_shows ss _ h₂ with ⟨U, hU⟩ | ⟨X, hX⟩
                  · have := Tree.Ref.unique (hm.ref hw.2) (hL.ref (show L.Ref _ _ from hU))
                    simp only [Ty.move, WRef.move, Ty.at.injEq, WRef.free.injEq] at this
                    exact et this.1
                  · exact hX
              all_goals exact ObsIn.hide_left L _ ss
      | dia A =>
          have eA : (A.inst 0 V.c).abst 0 V.c = A :=
            Ty.abst_inst (V.not_has_bd V.focus) 0 A (V.good.ref hw.2).2
          cases s
          case dia u =>
            have hA := hT.dia_inv V.bd (V.good.freshB (Nat.le_refl _)) true
            have key : projTm V f ν (.dia A) (Term.eta (σ := σ) (.dia A) w hw hT) (.dia u) =
                .body ((w.move f ν).step (.dia u)) (V.diaBody w ⟨A, hw⟩) _
                  (Term.eta (A.inst 0 V.c) (V := V.diaBody w ⟨A, hw⟩) (V.contC w)
                    (View.ty_contC hw) (hA.mono (Tree.le_openW V.child.tree (V.contC w))))
                  (upd f V.c u) ν := by
              rw [Term.eta]
              exact projTm_heq (congrArg Ty.dia eA).symm (Term.dia_cast_heq eA _) _
            rw [key]
            refine obsAt_eta ss _ _ _ _ ?_ (.inr rfl)
            simp only [Addr.move, Step.move, upd_self]
            rw [hfix u w (V.good.ref hw.2).1]
          all_goals
            rw [Term.eta, projTm_heq (congrArg Ty.dia eA).symm (Term.dia_cast_heq eA _)]
            exact ObsIn.hide_left L _ ss

end SubE

/-- ⭐**The fresh root, η-expanded, agrees with the fresh root.** -/
theorem SubE.obsIn_freshEta (Δ : Ctx) (T : Ty) (hT : Δ.toView.WfTy T) (L : Tree) :
    (Term.freshEta (σ := σ) Δ T hT).ent.ObsIn L (.ren Δ.freshAddr) := fun ss =>
  SubE.obsAt_eta ss Δ.freshAddr (Δ.ty_fresh T hT) _ Δ.freshAddr (Addr.move_id _) (.inl rfl)

/-- ⭐⭐**A binder's body at the fresh root, η-expanded or not, is the same formula**: the
    sequent calculus's `∀R`/`∃L` instance is natural deduction's. -/
theorem WFF.instEta_eq_instFresh {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T}
    (φ : WFF σ (Γ.bind T hT)) : WFF.instEta φ = WFF.instFresh φ := by
  have hθ : Subst.ObsFrom (Γ.addEntry T hT).tree
      (Subst.inst Γ (Term.freshEta (σ := σ) Γ T hT).ent)
      (Subst.inst Γ (.ren (.root ⟨Γ.focus, .free Γ.nextEntry⟩))) := fun L _ r => by
    unfold Subst.inst Subst.set
    dsimp only
    split_ifs
    · exact SubE.obsIn_freshEta Γ T hT L
    · exact SubE.ObsIn.refl L _
  exact eq_of_heq (WFF.subst_obs hθ _ _ rfl (Tree.Le.refl _) φ)

end V14
