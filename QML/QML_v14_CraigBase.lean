import QML.QML_v14_SeqCut
import QML.QML_v14_NDSeq

/-!
# QML v14 — Craig interpolation: the base

Plan §7.2i.  What the interpolation proof reads off formulas and trees.
* ⭐`WFF.Occ`: a relation symbol occurs in a formula (equality is logical); it survives moves,
  weakening, substitution and instantiation.
* ⭐`Tree.Path`: a chain of moves of the tree, and `Ctx.gotos`/`WFF.gotos`: a formula read at the
  chain's end, as one formula at its start.  The interpolant is one formula at the end sequent's
  focus, and every hypothesis it uses is read there by such a chain.
* `goto` chains on both sides of a derivation.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Relation symbols -/

/-- The relation symbol of an atom. -/
def Rel.sym {V : Ctx} : {n : ℕ} → Rel σ V n → σ.RelSyms
  | _, .R r => r.1
  | _, .eval ρ _ => Rel.sym ρ

/-- ⭐**The relation symbol `r` occurs in a formula** (equality is logical). -/
def WFF.Occ (r : σ.RelSyms) {Γ : Ctx} : WFF σ Γ → Prop
  | .atom ρ => ρ.sym = r
  | .eq _ _ => False
  | .top => False
  | .bot => False
  | .and φ ψ => φ.Occ r ∨ ψ.Occ r
  | .or φ ψ => φ.Occ r ∨ ψ.Occ r
  | .imp φ ψ => φ.Occ r ∨ ψ.Occ r
  | .all _ _ φ => φ.Occ r
  | .ex _ _ φ => φ.Occ r
  | .nu _ _ φ => φ.Occ r
  | .goto _ _ φ => φ.Occ r
  | .opn _ _ φ => φ.Occ r

/-- The relation symbol `r` occurs in some hypothesis of a list. -/
def Hyps.Occ (r : σ.RelSyms) (H : List (Hyp σ)) : Prop := ∃ x ∈ H, x.2.Occ r

theorem Rel.sym_move {ρ : Pos → Pos} {ν : Root → Name} {V V' : Ctx} (h : V.MovesT ρ V' ν) :
    {n : ℕ} → (r : Rel σ V n) → (Rel.move h r).sym = r.sym
  | _, .R _ => rfl
  | _, .eval r _ => Rel.sym_move h r

theorem Rel.sym_subst {θ : Subst σ} {V W : Ctx} (h : θ.On V W) :
    {n : ℕ} → (r : Rel σ V n) → (Rel.subst h r).sym = r.sym
  | _, .R _ => rfl
  | _, .eval r _ => Rel.sym_subst h r

/-- ⭐Moves keep the relation symbols. -/
theorem WFF.occ_move (r : σ.RelSyms) : {Γ : Ctx} → {ρ : Pos → Pos} → {ν : Root → Name} →
    {Γ' : Ctx} → (h : Γ.Moves ρ Γ' ν) → (φ : WFF σ Γ) → ((φ.move h).Occ r ↔ φ.Occ r)
  | _, _, _, _, h, .atom ρ => by simp only [WFF.move, WFF.Occ, Rel.sym_move]
  | _, _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, _, .top => Iff.rfl
  | _, _, _, _, _, .bot => Iff.rfl
  | _, _, _, _, h, .and φ ψ => or_congr (occ_move r h φ) (occ_move r h ψ)
  | _, _, _, _, h, .or φ ψ => or_congr (occ_move r h φ) (occ_move r h ψ)
  | _, _, _, _, h, .imp φ ψ => or_congr (occ_move r h φ) (occ_move r h ψ)
  | _, _, _, _, h, .all T _ φ => occ_move r (h.bind T _ _) φ
  | _, _, _, _, h, .ex T _ φ => occ_move r (h.bind T _ _) φ
  | _, _, _, _, h, .nu m hm φ => occ_move r (h.nu m hm) φ
  | _, _, _, _, h, .goto t ha φ => occ_move r (h.goto t ha _) φ
  | _, _, _, _, h, .opn y hy φ => occ_move r (h.openW y hy _) φ

/-- Weakening keeps the relation symbols. -/
theorem WFF.occ_wk (r : σ.RelSyms) {Γ Γ' : Ctx} (h : Γ.Inc Γ') (φ : WFF σ Γ) :
    (φ.wk h).Occ r ↔ φ.Occ r := WFF.occ_move r h.moves φ

/-- ⭐Substitution keeps the relation symbols. -/
theorem WFF.occ_subst (r : σ.RelSyms) : {Γ Δ : Ctx} → {θ : Subst σ} → (h : θ.On Γ Δ) →
    (φ : WFF σ Γ) → ((φ.subst h).Occ r ↔ φ.Occ r)
  | _, _, _, h, .atom ρ => by simp only [WFF.subst, WFF.Occ, Rel.sym_subst]
  | _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, .top => Iff.rfl
  | _, _, _, _, .bot => Iff.rfl
  | _, _, _, h, .and φ ψ => or_congr (occ_subst r h φ) (occ_subst r h ψ)
  | _, _, _, h, .or φ ψ => or_congr (occ_subst r h φ) (occ_subst r h ψ)
  | _, _, _, h, .imp φ ψ => or_congr (occ_subst r h φ) (occ_subst r h ψ)
  | _, _, _, h, .all T _ φ => occ_subst r (h.bind T _ _) φ
  | _, _, _, h, .ex T _ φ => occ_subst r (h.bind T _ _) φ
  | _, _, _, h, .nu m hm φ => occ_subst r (h.nu m hm _) φ
  | _, _, _, h, .goto t ha φ => occ_subst r (h.goto t ha _) φ
  | _, _, _, h, .opn y hy φ => occ_subst r (h.openW y hy rfl _) φ

theorem WFF.occ_inst (r : σ.RelSyms) {Γ : Ctx} {T : Ty} {hT : Γ.WfTy T}
    (φ : WFF σ (Γ.bind T hT)) (t : Term σ Γ T) : (φ.inst t).Occ r ↔ φ.Occ r :=
  WFF.occ_subst r _ φ

theorem WFF.occ_instFresh (r : σ.RelSyms) {Γ : Ctx} {T : Ty} {hT : Γ.WfTy T}
    (φ : WFF σ (Γ.bind T hT)) : φ.instFresh.Occ r ↔ φ.Occ r :=
  WFF.occ_subst r _ φ

theorem Hyps.Occ.mono {r : σ.RelSyms} {H H' : List (Hyp σ)} (h : Hyps.Occ r H) (hs : H ⊆ H') :
    Hyps.Occ r H' := let ⟨x, hx, ho⟩ := h; ⟨x, hs hx, ho⟩

/-! ## Chains of moves, and formulas read along them -/

/-- ⭐**A chain of moves of the tree from `p`**, through the positions `ts` in order. -/
def Tree.Path (L : Tree) : Pos → List Pos → Prop
  | _, [] => True
  | p, t :: ts => L.Arrow p t ∧ Tree.Path L t ts

/-- The end of a chain. -/
def Tree.Path.last : Pos → List Pos → Pos
  | p, [] => p
  | _, t :: ts => Tree.Path.last t ts

theorem Tree.Path.mono {L L' : Tree} (h : L.Sk L') : ∀ {p : Pos} {ts : List Pos},
    L.Path p ts → L'.Path p ts
  | _, [], _ => trivial
  | _, _ :: _, ⟨ha, hp⟩ => ⟨h.arrow ha, Tree.Path.mono h hp⟩

/-- Every position along a chain is a position of the tree. -/
theorem Tree.Path.has_last {L : Tree} : ∀ {p : Pos} {ts : List Pos}, L.Has p → L.Path p ts →
    L.Has (Tree.Path.last p ts)
  | _, [], hp, _ => hp
  | _, t :: ts, _, ⟨ha, h⟩ => Tree.Path.has_last (p := t) (ts := ts) ha.has.2 h

/-- Chains join. -/
theorem Tree.Path.append {L : Tree} : ∀ {p : Pos} {ts us : List Pos}, L.Path p ts →
    L.Path (Tree.Path.last p ts) us → L.Path p (ts ++ us)
  | _, [], _, _, h => h
  | _, _ :: _, _, ⟨ha, h⟩, h' => ⟨ha, Tree.Path.append h h'⟩

theorem Tree.Path.last_append : ∀ (p : Pos) (ts us : List Pos),
    Tree.Path.last p (ts ++ us) = Tree.Path.last (Tree.Path.last p ts) us
  | _, [], _ => rfl
  | _, t :: ts, us => Tree.Path.last_append t ts us

/-- ⭐**`q` is reached from `p`** by a chain of moves. -/
def Tree.Reach (L : Tree) (p q : Pos) : Prop := ∃ ts, L.Path p ts ∧ Tree.Path.last p ts = q

theorem Tree.Reach.refl (L : Tree) (p : Pos) : L.Reach p p := ⟨[], trivial, rfl⟩

theorem Tree.Reach.mono {L L' : Tree} (h : L.Sk L') {p q : Pos} (hr : L.Reach p q) :
    L'.Reach p q := let ⟨ts, hp, e⟩ := hr; ⟨ts, hp.mono h, e⟩

theorem Tree.Reach.trans {L : Tree} {p q s : Pos} (h₁ : L.Reach p q) (h₂ : L.Reach q s) :
    L.Reach p s := by
  obtain ⟨ts, hp, rfl⟩ := h₁
  obtain ⟨us, hu, rfl⟩ := h₂
  exact ⟨ts ++ us, hp.append hu, Tree.Path.last_append _ _ _⟩

theorem Tree.Reach.arrow {L : Tree} {p q s : Pos} (h : L.Reach p q) (ha : L.Arrow q s) :
    L.Reach p s := h.trans ⟨[s], ⟨ha, trivial⟩, rfl⟩

/-- ⭐**A chain of moves from `p` to `q`, given**: the data that `Tree.Reach` asserts. -/
def Tree.ReachD (L : Tree) (p q : Pos) : Type :=
  {ts : List Pos // L.Path p ts ∧ Tree.Path.last p ts = q}

namespace Tree.ReachD

variable {L L' : Tree} {p q s : Pos}

theorem reach (h : L.ReachD p q) : L.Reach p q := ⟨h.1, h.2⟩

def refl (L : Tree) (p : Pos) : L.ReachD p p := ⟨[], trivial, rfl⟩

def mono (h : L.Sk L') (hr : L.ReachD p q) : L'.ReachD p q := ⟨hr.1, hr.2.1.mono h, hr.2.2⟩

def trans (h₁ : L.ReachD p q) (h₂ : L.ReachD q s) : L.ReachD p s :=
  ⟨h₁.1 ++ h₂.1, h₁.2.1.append (by rw [h₁.2.2]; exact h₂.2.1),
    (Tree.Path.last_append _ _ _).trans (by rw [h₁.2.2]; exact h₂.2.2)⟩

def arrow (h : L.ReachD p q) (ha : L.Arrow q s) : L.ReachD p s :=
  h.trans ⟨[s], ⟨ha, trivial⟩, rfl⟩

/-- A path known to exist, chosen: in proofs only. -/
theorem nonempty (h : L.Reach p q) : Nonempty (L.ReachD p q) :=
  let ⟨ts, hp, e⟩ := h; ⟨⟨ts, hp, e⟩⟩

end Tree.ReachD

/-- ⭐**The context at the end of a chain**: the same tree, the focus moved along it. -/
def Ctx.gotos : (Γ : Ctx) → (ts : List Pos) → Γ.tree.Path Γ.focus ts → Ctx
  | Γ, [], _ => Γ
  | Γ, t :: ts, h => (Γ.goto t h.1).gotos ts h.2

/-- ⭐**A formula at the end of a chain, read at its start**: one `goto` per move. -/
def WFF.gotos : {Γ : Ctx} → (ts : List Pos) → (h : Γ.tree.Path Γ.focus ts) →
    WFF σ (Γ.gotos ts h) → WFF σ Γ
  | _, [], _, φ => φ
  | Γ, t :: ts, h, φ => .goto t h.1 (WFF.gotos (Γ := Γ.goto t h.1) ts h.2 φ)

theorem Ctx.gotos_tree : ∀ (Γ : Ctx) (ts : List Pos) (h : Γ.tree.Path Γ.focus ts),
    (Γ.gotos ts h).tree = Γ.tree
  | _, [], _ => rfl
  | Γ, _ :: ts, h => Ctx.gotos_tree (Γ.goto _ h.1) ts h.2

theorem Ctx.gotos_bd : ∀ (Γ : Ctx) (ts : List Pos) (h : Γ.tree.Path Γ.focus ts),
    (Γ.gotos ts h).bd = Γ.bd
  | _, [], _ => rfl
  | Γ, _ :: ts, h => Ctx.gotos_bd (Γ.goto _ h.1) ts h.2

theorem Ctx.gotos_focus : ∀ (Γ : Ctx) (ts : List Pos) (h : Γ.tree.Path Γ.focus ts),
    (Γ.gotos ts h).focus = Tree.Path.last Γ.focus ts
  | _, [], _ => rfl
  | Γ, _ :: ts, h => Ctx.gotos_focus (Γ.goto _ h.1) ts h.2

theorem WFF.occ_gotos (r : σ.RelSyms) : ∀ {Γ : Ctx} (ts : List Pos) (h : Γ.tree.Path Γ.focus ts)
    (φ : WFF σ (Γ.gotos ts h)), (WFF.gotos ts h φ).Occ r ↔ φ.Occ r
  | _, [], _, _ => Iff.rfl
  | Γ, _ :: ts, h, φ => WFF.occ_gotos r (Γ := Γ.goto _ h.1) ts h.2 φ

/-- ⭐**The end of a chain is a reading on the tree**: from a context on the tree of `C`, a chain
    to the focus of a hypothesis's context ends at that hypothesis's reading's context. -/
theorem Ctx.gotos_eq_on {R C X : Ctx} (hR : R.tree = C.tree) (hb : R.bd = C.bd) (hX : X.In C)
    (ts : List Pos) (h : R.tree.Path R.focus ts) (e : Tree.Path.last R.focus ts = X.focus) :
    R.gotos ts h = X.on C hX :=
  Ctx.ext_of ((Ctx.gotos_tree R ts h).trans hR) ((Ctx.gotos_bd R ts h).trans hb)
    ((Ctx.gotos_focus R ts h).trans e)

/-! ## Weakening -/

namespace Der.Raw

/-- ⭐**A chain of `goto`s on the left**: the formula at its end, used in its place. -/
def gotosL {k : Bool} {C : Ctx} {Θ : List (Hyp σ)} : ∀ {Γ : Ctx} (ts : List Pos)
    (h : Γ.tree.Path Γ.focus ts) (φ : WFF σ (Γ.gotos ts h)) {Δ : List (Hyp σ)},
    ⟨Γ, WFF.gotos ts h φ⟩ ∈ Δ → HypsIn Δ C → HypsIn Θ C → (Γ.gotos ts h).In C →
    Der.Raw σ k C (⟨Γ.gotos ts h, φ⟩ :: Δ) Θ → Der.Raw σ k C Δ Θ
  | _, [], _, _, _, hm, hΔ, hΘ, _, d =>
      wknD d (List.cons_subset.mpr ⟨hm, List.Subset.refl _⟩) (List.Subset.refl _) hΔ hΘ
  | Γ, t :: ts, h, φ, Δ, hm, hΔ, hΘ, hE, d => by
      have hG : (Γ.goto t h.1).In C := by
        have := hΔ _ hm
        exact ⟨this.tree, this.sd⟩
      have ih := gotosL (Γ := Γ.goto t h.1) ts h.2 φ (Δ := ⟨Γ.goto t h.1, WFF.gotos ts h.2 φ⟩ :: Δ)
        List.mem_cons_self (hΔ.cons hG) hΘ hE
        (wknD d (List.cons_subset_cons _ (List.subset_cons_self _ _)) (List.Subset.refl _)
          ((hΔ.cons hG).cons hE) hΘ)
      exact .gotoL hm ih

/-- ⭐**A chain of `goto`s on the right.** -/
def gotosR {k : Bool} {C : Ctx} {Δ : List (Hyp σ)} : ∀ {Γ : Ctx} (ts : List Pos)
    (h : Γ.tree.Path Γ.focus ts) (φ : WFF σ (Γ.gotos ts h)) {Θ : List (Hyp σ)},
    ⟨Γ, WFF.gotos ts h φ⟩ ∈ Θ → HypsIn Δ C → HypsIn Θ C → (Γ.gotos ts h).In C →
    Der.Raw σ k C Δ (⟨Γ.gotos ts h, φ⟩ :: Θ) → Der.Raw σ k C Δ Θ
  | _, [], _, _, _, hm, hΔ, hΘ, _, d =>
      wknD d (List.Subset.refl _) (List.cons_subset.mpr ⟨hm, List.Subset.refl _⟩) hΔ hΘ
  | Γ, t :: ts, h, φ, Θ, hm, hΔ, hΘ, hE, d => by
      have hG : (Γ.goto t h.1).In C := by
        have := hΘ _ hm
        exact ⟨this.tree, this.sd⟩
      have ih := gotosR (Γ := Γ.goto t h.1) ts h.2 φ (Θ := ⟨Γ.goto t h.1, WFF.gotos ts h.2 φ⟩ :: Θ)
        List.mem_cons_self hΔ (hΘ.cons hG) hE
        (wknD d (List.Subset.refl _) (List.cons_subset_cons _ (List.subset_cons_self _ _)) hΔ
          ((hΘ.cons hG).cons hE))
      exact .gotoR hm ih

end Der.Raw

/-! ## `≡` and the injectivity laws have no relation symbol -/

/-- ⭐**`≡` is logical**: no relation symbol occurs in it. -/
theorem WFF.not_occ_eqH (r : σ.RelSyms) : ∀ (T : Ty) {Γ : Ctx} (t s : Term σ Γ T),
    ¬ (WFF.eqH T t s).Occ r
  | .base, _, _, _ => by rw [WFF.eqH]; exact id
  | .unit, _, _, _ => by rw [WFF.eqH]; exact id
  | .prod A B, _, .pair t₁ t₂, .pair s₁ s₂ => by
      rw [WFF.eqH]
      rintro (h | h)
      · exact WFF.not_occ_eqH r A t₁ s₁ h
      · exact WFF.not_occ_eqH r B t₂ s₂ h
  | .nu B, Γ, t, s => by
      rw [WFF.eqH]
      exact WFF.not_occ_eqH r _ _ _
  | .at _ A, Γ, .atm p ha u, .atm _ _ v => by
      rw [WFF.eqH]
      exact WFF.not_occ_eqH r A (Γ := Γ.goto p ha) u v
  | .dia A, Γ, t, s => by
      rw [WFF.eqH]
      intro h
      simp only [WFF.Occ, or_false, false_or] at h
      exact WFF.not_occ_eqH r _ _ _ h
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

/-- `⊑` has no relation symbol. -/
theorem WFF.not_occ_leDia (r : σ.RelSyms) {Γ : Ctx} {A : Ty} (t s : Term σ Γ (.dia A)) :
    ¬ (WFF.leDia t s).Occ r := by
  unfold WFF.leDia
  simp only [WFF.Occ, false_or]
  exact WFF.not_occ_eqH r _ _ _

/-- The gluing row has no relation symbol. -/
theorem WFF.not_occ_glueDia (r : σ.RelSyms) {Γ : Ctx} {A : Ty} {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (.at (.free t) (A.inst 0 t)))
    (hA : Γ.WfTy (.dia A)) : ¬ (WFF.glueDia (σ := σ) Γ ha hT hA).Occ r := by
  unfold WFF.glueDia
  simp only [WFF.Occ]
  rintro (h | h | h)
  · exact WFF.not_occ_eqH r _ _ _ h
  · exact WFF.not_occ_leDia r _ _ h
  · exact WFF.not_occ_leDia r _ _ h

/-- Presence in a meet has no relation symbol. -/
theorem WFF.not_occ_meetDia (r : σ.RelSyms) {Γ : Ctx} {A B C : Ty} (t : Term σ Γ (.dia A))
    (s : Term σ Γ (.dia B)) (c : Term σ Γ (.dia C)) : ¬ (WFF.meetDia t s c).Occ r := by
  unfold WFF.meetDia
  simp only [WFF.Occ, or_self, not_false_eq_true]

/-- The pairing row has no relation symbol. -/
theorem WFF.not_occ_pairDia (r : σ.RelSyms) {Γ : Ctx} {A B : Ty} {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) (hA : Γ.WfTy (.dia A)) (hB : Γ.WfTy (.dia B)) :
    ¬ (WFF.pairDia (σ := σ) Γ ha hA hB).Occ r := by
  unfold WFF.pairDia WFF.pairBin WFF.pairNull WFF.boxPres
  simp only [WFF.Occ]
  rintro ((h | h | h | h) | h)
  · exact h
  · exact WFF.not_occ_meetDia r _ _ _ h
  · exact WFF.not_occ_leDia r _ _ h
  · exact WFF.not_occ_leDia r _ _ h
  · exact h

/-- The extension row has no relation symbol. -/
theorem WFF.not_occ_extDia (r : σ.RelSyms) {Γ : Ctx} {A : Ty} {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) (hA : Γ.WfTy (.dia A)) :
    ¬ (WFF.extDia (σ := σ) Γ ha hA).Occ r := by
  unfold WFF.extDia WFF.extLe
  simp only [WFF.Occ]
  rintro (h | h | h)
  · exact h
  · exact h
  · exact WFF.not_occ_eqH r _ _ _ h

/-- ⭐**The strong laws are logical**: neither formula has a relation symbol. -/
theorem LawInst.not_occ {Γ : Ctx} {pre post : WFF σ Γ} (h : LawInst Γ pre post)
    (r : σ.RelSyms) : ¬ pre.Occ r ∧ ¬ post.Occ r := by
  cases h with
  | box hs ha x y =>
    exact ⟨fun ho => WFF.not_occ_eqH r _ _ _ ((WFF.occ_move r _ _).mp ho),
      WFF.not_occ_eqH r _ _ _⟩
  | dia hs ha x y =>
    exact ⟨fun ho => WFF.not_occ_eqH r _ _ _ ((WFF.occ_move r _ _).mp ho),
      WFF.not_occ_eqH r _ _ _⟩
  | liftB hs hl x y =>
    refine ⟨fun ho => ?_, WFF.not_occ_eqH r _ _ _⟩
    have h₀ := WFF.not_occ_eqH r _ x y
    rw [WFF.eqH_nu] at h₀
    simp only [WFF.Occ] at ho h₀
    exact h₀ ((WFF.occ_move r _ _).mp ho)
  | liftD hs hl x y =>
    refine ⟨fun ho => ?_, WFF.not_occ_eqH r _ _ _⟩
    have h₀ := WFF.not_occ_eqH r _ x y
    rw [WFF.eqH_dia_nu] at h₀
    simp only [WFF.Occ] at ho h₀
    exact h₀ ((WFF.occ_move r _ _).mp ho)
  | ontoBox hs ha hT hB =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.ontoBox, WFF.Occ] at ho
    exact WFF.not_occ_eqH r _ _ _ ho
  | ontoDia hs ha hT hA =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.ontoDia, WFF.Occ] at ho
    exact WFF.not_occ_eqH r _ _ _ ho
  | ontoBoxD hD hs hT hB =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.ontoBox, WFF.Occ, or_false] at ho
    exact WFF.not_occ_eqH r _ _ _ ho
  | injBoxD hD hs hT hB =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.injBox, WFF.Occ, or_false] at ho
    exact ho.elim (WFF.not_occ_eqH r _ _ _) (WFF.not_occ_eqH r _ _ _)
  | injDiaD hD hs hT hA =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.injDia, WFF.Occ, or_false] at ho
    exact ho.elim (WFF.not_occ_eqH r _ _ _) (WFF.not_occ_eqH r _ _ _)
  | ontoDiaD hD hs hT hA =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.ontoDia, WFF.Occ, or_false] at ho
    exact WFF.not_occ_eqH r _ _ _ ho
  | ontoLiftB hs hl hT hB =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.ontoLiftB, WFF.Occ] at ho
    exact WFF.not_occ_eqH r _ _ _ ho
  | ontoLiftD hs hl hT hA =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.ontoLiftD, WFF.Occ, or_self, false_or] at ho
    exact WFF.not_occ_eqH r _ _ _ ho
  | ontoLiftBE hs hl hT hU =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.ontoLiftBE, WFF.Occ] at ho
    exact WFF.not_occ_eqH r _ _ _ ho
  | ontoLiftDE hs hl hT hU =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.ontoLiftDE, WFF.Occ, or_self, false_or] at ho
    exact WFF.not_occ_eqH r _ _ _ ho
  | glue hs ha hT hA => exact ⟨fun ho => ho, WFF.not_occ_glueDia r _ _ _⟩
  | glueD hD hs hT hA =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.Occ, or_false] at ho
    exact WFF.not_occ_glueDia r _ _ _ ho
  | glueL hs hl hT hA =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.Occ] at ho
    exact WFF.not_occ_glueDia r _ _ _ ho
  | pair hs ha hA hB => exact ⟨fun ho => ho, WFF.not_occ_pairDia r _ _ _⟩
  | pairD hD hs hA hB =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.Occ, or_false] at ho
    exact WFF.not_occ_pairDia r _ _ _ ho
  | pairL hs hl hA hB =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.Occ] at ho
    exact WFF.not_occ_pairDia r _ _ _ ho
  | ext hs ha hA => exact ⟨fun ho => ho, WFF.not_occ_extDia r _ _⟩
  | extD hD hs hA =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.Occ, or_false] at ho
    exact WFF.not_occ_extDia r _ _ ho
  | extL hs hl hA =>
    refine ⟨fun ho => ho, fun ho => ?_⟩
    simp only [WFF.Occ] at ho
    exact WFF.not_occ_extDia r _ _ ho

end V14
