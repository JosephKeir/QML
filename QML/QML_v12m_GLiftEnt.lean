import QML.QML_v12m_GLimit

/-!
# QML v12m — the growing tree: term entries are admissible lifts

Every term entry of every edge is an admissible lifted term (`LiftAdm`: the `□` view tuple, the
η-expansion of a possible address, or — only when the `□`-lift is off — a view tuple), weakened to
the child's language at the lift (`docs/v12-modal-extensions.md` §3 4, D-H3).  Under 5 it is the
η-term of an address (names by origin, §3 5).  Term entries are
made only by the lift (`gliftG`); the other operations make address entries (`gextF`, `ofRen`).

* `AdmEnt`, `LiftEntOk`, `liftEntOk_gnet`, and in the limit ⭐`fmapL_adm`.
-/

namespace V12M

-- The growing tree is built in the `◇⁰`-free language: `NoOpt` is a scope assumption, asked of
-- every declaration (4 with `Opt` reads it in 4c, docs §12.53)
set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoOpt]

namespace GArrow

open BArrow

variable {σ : Signature}

/-- An entry is an admissible lifted term of a liftable type, weakened to a later language; under
    5, the η-term of an address (names by origin, `OriginAdm`). -/
def AdmEnt (hF : ModalSys.Four = true) (e : LTerm σ) : Prop :=
  ∃ (e₀ : LTerm σ) (h : e₀.1 <:+ e.1), LiftAdm hF e₀ ∧ e₀.2.1.liftable = true ∧
    (ModalSys.Five = true → ∃ (z : VarSymb) (T : VarType) (hz : (ctxOfE e₀.1).ref z = some T),
      e₀ = ⟨e₀.1, T, _, Term.eta z T hz⟩) ∧
    e = ⟨e.1, e₀.2.1, e₀.2.2.1, Term.mono (ctxOfE_le_of_suffix h) e₀.2.2.2⟩

namespace GNetSt

/-- Every term entry of every edge is an admissible lifted term, but the hub's edge from the
    world asked about (docs, "the hub", step 6). -/
def LiftEntOk (hF : ModalSys.Four = true) (N : GNetSt σ) : Prop :=
  ∀ k v e, N.fmap k v = .inr e → (k = [] → ¬ N.hb) → AdmEnt hF e

variable {hF : ModalSys.Four = true} {N : GNetSt σ}

theorem LiftEntOk.setSt (hL : N.LiftEntOk hF) (s : Node) (t : GNodeSt σ) :
    (N.setSt s t).LiftEntOk hF := hL

theorem LiftEntOk.setFwd (hL : N.LiftEntOk hF) (k : Node) (cl : List Entry)
    {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ}
    (hf : ∀ v e, f v = .inr e → (k = [] → ¬ N.hb) → AdmEnt hF e) :
    (N.setFwd k cl f fw).LiftEntOk hF := by
  intro k' v e he hk'
  change Function.update N.fmap k f k' v = .inr e at he
  by_cases hk : k' = k
  · subst hk
    rw [Function.update_self] at he
    exact hf v e he hk'
  · rw [Function.update_of_ne hk] at he
    exact hL k' v e he hk'

theorem LiftEntOk.henkSrc (hL : N.LiftEntOk hF) (s : Node)
    (o : Σ l : List Entry, WFF σ (ctxOfE l) 0) : (N.henkSrc s o).LiftEntOk hF := hL

theorem LiftEntOk.newChild (hL : N.LiftEntOk hF) (s : Node) (kd : Option VarSymb)
    (t : GNodeSt σ) (g : VarSymb → VarSymb) (fw : VarSymb → ℕ) :
    (N.newChild s kd t (ofRen g) fw).LiftEntOk hF := by
  intro k' v e he hk'
  change Function.update N.fmap (N.nch s :: s) (ofRen g) k' v = .inr e at he
  by_cases hk : k' = N.nch s :: s
  · subst hk
    rw [Function.update_self] at he
    cases he
  · rw [Function.update_of_ne hk] at he
    exact hL k' v e he hk'

theorem gloopMap_inr {t : GNodeSt σ} {cl : List Entry} {f : VarSymb → LEnt σ} {v : VarSymb}
    {e : LTerm σ} (h : gloopMap t cl f v = .inr e) : f v = .inr e := by
  cases he : nextE t.l cl with
  | decl A => rw [gloopMap_decl he] at h; exact gloopF_inr h
  | wit X => rw [gloopMap_wit he] at h; exact h

theorem grealMap_inr {ts tt : GNodeSt σ} {cl : List Entry} {f : VarSymb → LEnt σ} {v : VarSymb}
    {e : LTerm σ} (h : grealMap ts tt cl f v = .inr e) : f v = .inr e := by
  cases he : nextE ts.l cl with
  | decl A =>
      rw [grealMap_decl he] at h
      match v, h with
      | .root _, h => exact h
      | .step u s, h =>
          simp only [gextF] at h
          split_ifs at h
          exact h
  | wit X => rw [grealMap_wit he] at h; exact h

theorem LiftEntOk.realF (hL : N.LiftEntOk hF) (k : Node) : (N.realF hF k).LiftEntOk hF := by
  match k with
  | [] =>
      simp only [GNetSt.realF]
      split_ifs
      · exact (hL.setSt _ _).setFwd _ _ fun v e he hk => hL _ _ e (gloopMap_inr he) hk
      · exact hL
      · exact (hL.setSt _ _).setFwd _ _ fun v e he hk => hL _ _ e (grealMap_inr he) hk
      · exact hL
  | c :: p =>
      simp only [GNetSt.realF]
      split_ifs
      · exact (hL.setSt _ _).setFwd _ _ fun v e he hk => hL _ _ e (grealMap_inr he) hk
      · exact hL

theorem LiftEntOk.iterate_realF (k : Node) :
    ∀ (j : ℕ) {N : GNetSt σ}, N.LiftEntOk hF → ((fun N' => N'.realF hF k)^[j] N).LiftEntOk hF
  | 0, _, hL => hL
  | j + 1, _, hL => by
      rw [Function.iterate_succ_apply]
      exact LiftEntOk.iterate_realF k j (hL.realF k)

theorem LiftEntOk.catchUp (hL : N.LiftEntOk hF) (k : Node) : (N.catchUp hF k).LiftEntOk hF := by
  match k with
  | [] =>
      simp only [GNetSt.catchUp]
      split_ifs
      · exact LiftEntOk.iterate_realF [] _ hL
      · exact hL
  | c :: p => exact LiftEntOk.iterate_realF (c :: p) _ hL

theorem LiftEntOk.lift (hL : N.LiftEntOk hF) (k : Node) (o : LTerm σ) :
    (N.lift hF k o).LiftEntOk hF := by
  match k, o with
  | [], ⟨l, T, a, t⟩ =>
      rw [GNetSt.lift_eq]
      simp only [GNetSt.liftE]
      split_ifs with hcl
      · intro k' v e he hk
        by_cases hk' : k' = []
        · exact absurd hcl.1 (hk hk')
        · change Function.update N.fmap [] _ k' v = .inr e at he
          rw [Function.update_of_ne hk'] at he
          exact hL k' v e he fun h => absurd h hk'
      all_goals exact hL
  | c :: p, ⟨l, T, a, t⟩ =>
      rw [GNetSt.lift_eq]
      simp only [GNetSt.liftE]
      split_ifs with hcl h hl hv
      · refine ((hL.setSt _ _).setSt _ _).setFwd _ _ fun v e he hk => ?_
        match v, he with
        | .root _, he => exact hL _ _ e he hk
        | .step u s, he =>
            simp only [gliftG] at he
            split_ifs at he with h₁ h₂
            · cases he
              refine ⟨⟨l, T, a, t⟩, h, hv.1, hl, fun h5 => ?_, rfl⟩
              obtain ⟨z, T', hz, e, -⟩ := hv.2 h5
              exact ⟨z, T', hz, e⟩
            · exact hL _ _ e he hk
      all_goals exact hL

theorem LiftEntOk.henk (hL : N.LiftEntOk hF) (s : Node)
    (o : Σ l : List Entry, WFF σ (ctxOfE l) 0) : (N.henk s o).LiftEntOk hF := by
  obtain ⟨l, φ⟩ := o
  simp only [GNetSt.henk]
  split_ifs
  · split
    · split_ifs
      · exact hL.setSt _ _
      · exact hL
    · split_ifs
      · exact hL.setSt _ _
      · exact hL
    · exact hL
  · exact hL

theorem LiftEntOk.mkChild (hL : N.LiftEntOk hF) (s : Node)
    (o : Σ l : List Entry, WFF σ (ctxOfE l) 0) : (N.mkChild hF s o).LiftEntOk hF := by
  obtain ⟨l, φ⟩ := o
  simp only [GNetSt.mkChild]
  split_ifs
  · split
    · split_ifs
      · exact hL
      · exact hL.newChild _ _ _ _ _
    · split_ifs
      · split
        · exact hL.newChild _ _ _ _ _
        · exact hL
      · exact hL
    · exact hL
  · exact hL

theorem LiftEntOk.applyOp (hL : N.LiftEntOk hF) (o : GOp σ) : (N.applyOp hF o).LiftEntOk hF := by
  rcases o with ⟨s, o⟩ | ⟨s, o⟩ | k | ⟨k, n⟩
  · simp only [GNetSt.applyOp]
    split_ifs
    · exact (hL.henk s o).henkSrc s o
    · exact hL
  · simp only [GNetSt.applyOp]
    split_ifs
    · exact hL.mkChild s o
    · exact hL
  · simp only [GNetSt.applyOp]
    split_ifs
    · exact hL.realF k
    · exact hL
  · simp only [GNetSt.applyOp]
    split_ifs
    · exact (hL.catchUp k).lift k n
    · exact hL

theorem liftEntOk_init {l₀ : List Entry} (M₀ : Set (WFF σ (ctxOfE l₀) 0)) :
    (init M₀).LiftEntOk hF :=
  fun _ _ _ he _ => nomatch he

end GNetSt

/-- ⭐Every network of the chain has admissible term entries. -/
theorem liftEntOk_gnet
    [Countable σ.FuncSyms] [Countable σ.RelSyms] (hF : ModalSys.Four = true)
    {l₀ : List Entry} (M₀ : Set (WFF σ (ctxOfE l₀) 0)) : ∀ n, (gnet hF M₀ n).LiftEntOk hF
  | 0 => GNetSt.liftEntOk_init M₀
  | n + 1 => (liftEntOk_gnet hF M₀ n).applyOp (gsched n)

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

/-- ⭐**In the limit, every term entry is an admissible lifted term**, weakened: but the hub's
    edge. -/
theorem fmapL_adm {k : Node} {v : VarSymb} {e : LTerm σ}
    (hk : k = [] → ∀ n, ¬ (gnet hF M₀ n).hb) (h : fmapL hF M₀ k v = .inr e) :
    AdmEnt hF e := by
  unfold fmapL at h
  split_ifs at h
  exact liftEntOk_gnet hF M₀ _ k v e h fun e' => hk e' _

/-- Without the hub's flags, no network of the chain has a hub. -/
theorem not_hb_gnet (hM₀ : Theory.IsMCS M₀) (h : ModalSys.hubFlags = false) (n : ℕ) :
    ¬ (gnet hF M₀ n).hb := fun hb =>
  GNetSt.not_hubOn_of_flags h ((ext_gnet hF hM₀ (Nat.zero_le n)).hb ▸ hb)

end GArrow

end V12M
