import QML.QML_v13_LeibCong

/-!
# QML v13 — ⭐Leibniz along `≡`

Spec §5.11, §5.17.  `Proof.leib`: two related substitutions send a formula to formulas that imply
each other, both ways (`LeibAt`), by induction on the formula.  On trees no case truncates:
* `□`: the facts are read in the larger tree, and `□`'s body is read up its own branch
  (`Proof.box_up`);
* `⇑`: the same tree, one move back;
* `◇⁰` at a witness root: the same entry on both sides;
* ⭐`◇⁰` at a possible object's content `w.dia l`: `w`'s fact at `◇`, read along the move to `l`
  (`EqFact.dia`), opens both images at once, their contents `≡`, and that fact is recorded for the
  body (as v12m's `optTwoFwd`).

`Proof.leibniz`: from `t ≡ s` and `φ[t]`, `φ[s]`, at every type and every context.  With it, `≡` is
symmetric and transitive (`Proof.eqH_symm`, `Proof.eqH_trans`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Structural helpers -/

theorem HypsIn.cons {E : List (Hyp σ)} {Δ : Ctx} (h : HypsIn E Δ) {x : Hyp σ} (hx : x.1.In Δ) :
    HypsIn (x :: E) Δ := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact h y hy

/-- A supply with one more fact. -/
def Supply.cons {E H : List (Hyp σ)} {Δ : Ctx} (S : Supply E Δ H) (x : Hyp σ)
    (px : ∀ hx : x.1.In Δ, Proof σ (x.1.on Δ hx) H (x.2.wk (Ctx.inc_on hx))) :
    Supply (x :: E) Δ H
  | 0, y, hi, hy => by
      obtain rfl : x = y := Option.some.inj hi
      exact px hy
  | i + 1, y, hi, hy => S i y hi hy

namespace Proof

/-- An opened witness, eliminated: its body. -/
def optx_open {Δ : Ctx} {H : List (Hyp σ)} {z : VarSymb} {hz : ∃ X, Δ.Wit z X}
    (ho : Δ.tree.Opened z) {φ : WFF σ (Δ.openW z hz)} (p : Proof σ Δ H (.optx z hz φ)) :
    Proof σ Δ H (φ.mono (Ctx.openW_le hz ho)) :=
  .optx_elim p (Proof.cast (by rw [WFF.mono_mono, WFF.mono_self]) (Proof.hyp List.mem_cons_self))

/-- `◇⁰` introduced where the witness is opened, for a formula of a smaller context. -/
def optx_in {Δ Δ' : Ctx} {H : List (Hyp σ)} (h : Δ.Le Δ') {z : VarSymb} (hz : ∃ X, Δ.Wit z X)
    (ho : Δ'.tree.Opened z) {φ : WFF σ (Δ.openW z hz)} (hle : (Δ.openW z hz).Le Δ')
    (p : Proof σ Δ' H (φ.mono hle)) : Proof σ Δ' H ((WFF.optx z hz φ).mono h) :=
  .optx_intro (hz.imp fun _ => h.view.wit) ho (Proof.cast (by rw [WFF.mono_mono]) p)

/-- `◇⁰_z ⊤` from `◇⁰_z φ`. -/
def optx_top {Δ : Ctx} {H : List (Hyp σ)} {z : VarSymb} {hz : ∃ X, Δ.Wit z X}
    {φ : WFF σ (Δ.openW z hz)} (p : Proof σ Δ H (.optx z hz φ)) : Proof σ Δ H (.optx z hz .top) :=
  .optx_elim p (Proof.optx_in (φ := .top) (Δ.le_openW z hz) hz (Δ.opened_openW z hz) (.refl _)
    .top_intro)

end Proof

/-! ## Related substitutions through the formers -/

theorem Tree.Wit.back {L L' : Tree} (hle : L.Le L') {z : VarSymb} {X X' : VarType}
    (h : L.Wit z X') (h' : L'.Wit z X) : L.Wit z X := by
  rwa [(hle.wit h).unique h'] at h

namespace SubstRel

variable {E : List (Hyp σ)} {θ₁ θ₂ : Subst σ}

/-- Related entries, with the facts renumbered. -/
def _root_.V13.EntRel.move {E E' : List (Hyp σ)} {p : Pos} {U : VarType} {e₁ e₂ : SubE σ}
    (f : ℕ → ℕ) (hf : ∀ i x, E[i]? = some x → E'[f i]? = some x) :
    EntRel E p U e₁ e₂ → EntRel E' p U e₁ e₂
  | .refl he => .refl he
  | .fact i X hX h₁ h₂ hi => .fact (f i) X hX h₁ h₂ (hf i _ hi)

/-- Related substitutions, with the facts renumbered. -/
def move {E' : List (Hyp σ)} {L : Tree} (R : SubstRel E θ₁ θ₂ L) (f : ℕ → ℕ)
    (hf : ∀ i x, E[i]? = some x → E'[f i]? = some x) : SubstRel E' θ₁ θ₂ L :=
  ⟨fun r U h => (R.decl r U h).move f hf, R.wroot, fun y X ho hw => (R.opened y X ho hw).move f hf⟩

/-- Into `□`: a new branch declares and opens nothing. -/
def push {V : View} (R : SubstRel E θ₁ θ₂ V.tree) (f : Bool) : SubstRel E θ₁ θ₂ (V.push
    f).tree where
  decl r U hr := R.decl r U (Tree.entry_add hr).2
  wroot r X hr := R.wroot r X (Tree.entry_add hr).2
  opened z X ho hw := R.opened z X (Tree.opened_add ho).2 (by
    obtain ⟨X', hX'⟩ := V.good.wit (Tree.opened_add ho).2
    exact hX'.back (V.tree_push f) hw)

/-- Into `◇⁰`: the opened witness's entries related by `Fy`. -/
def openW {V : View} (R : SubstRel E θ₁ θ₂ V.tree) (y : VarSymb) (hy : ∃ X, V.Wit y X)
    (Fy : ∀ X, V.tree.Wit y X → EntRel E y.pos X (θ₁.at y) (θ₂.at y)) :
    SubstRel E θ₁ θ₂ (V.openW y hy).tree where
  decl r U hr := R.decl r U (by
    change Tree.entry (V.tree.modify _ _) _ = _ at hr
    rwa [Tree.entry_openF] at hr)
  wroot r X hr := R.wroot r X (by
    change Tree.entry (V.tree.modify _ _) _ = _ at hr
    rwa [Tree.entry_openF] at hr)
  opened z X ho hw :=
    if hz : z = y then by
      rw [hz]
      refine Fy X ?_
      rw [hz] at hw
      obtain ⟨X', -, hX'⟩ := id hy
      exact hX'.back (V.le_openW _ hy).tree hw
    else
      have ho' : V.tree.Opened z := (Tree.opened_openF ho).resolve_left hz
      R.opened z X ho' (by
        obtain ⟨X', hX'⟩ := V.good.wit ho'
        exact hX'.back (V.le_openW _ hy).tree hw)

/-- Under a binder: the new slot sent to the same entry on both sides. -/
def bind {Γ : Ctx} (R : SubstRel E θ₁ θ₂ Γ.tree) (T : VarType) (e : SubE σ) :
    SubstRel E (θ₁.set ⟨Γ.focus, .bnd Γ.sd⟩ e) (θ₂.set ⟨Γ.focus, .bnd Γ.sd⟩ e) (Γ.bind T).tree where
  decl r U hr :=
    if hrs : r = ⟨Γ.focus, .bnd Γ.sd⟩ then .refl (by rw [hrs, Subst.set_self, Subst.set_self])
    else by
      rw [Subst.set_ne hrs, Subst.set_ne hrs]
      change Tree.entry (Γ.tree.modify _ _) _ = _ at hr
      exact R.decl r U (by rwa [Tree.entry_bindF_ne hrs] at hr)
  wroot r X hr := by
    change Tree.entry (Γ.tree.modify _ _) _ = _ at hr
    have hrs : r ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := by
      rintro rfl
      rw [Tree.entry_bindF_self Γ.here] at hr
      cases hr
    rw [Subst.set_ne hrs, Subst.set_ne hrs]
    exact R.wroot r X (by rwa [Tree.entry_bindF_ne hrs] at hr)
  opened y X ho hw := by
    have ho' := Tree.opened_bindF ho
    have hw' : Γ.tree.Wit y X := by
      obtain ⟨X', hX'⟩ := Γ.good.wit ho'
      exact hX'.back (Γ.toView.le_bind Γ.sd Γ.slots T).tree hw
    have hrs : y.rt ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := Γ.slots.ne hw'.typed Γ.focus
    rw [Subst.at_set hrs, Subst.at_set hrs]
    exact R.opened y X ho' hw'

/-- Under a binder at a walk node: the new slot sent to the same entry on both sides. -/
def bindAt {Γ : Ctx} (R : SubstRel E θ₁ θ₂ Γ.tree) (i : ℕ) (T : VarType) (e : SubE σ) :
    SubstRel E (θ₁.set ⟨Γ.node i, .bnd Γ.sd⟩ e) (θ₂.set ⟨Γ.node i, .bnd Γ.sd⟩ e)
      (Γ.bindAt i T).tree where
  decl r U hr :=
    if hrs : r = ⟨Γ.node i, .bnd Γ.sd⟩ then .refl (by rw [hrs, Subst.set_self, Subst.set_self])
    else by
      rw [Subst.set_ne hrs, Subst.set_ne hrs]
      change Tree.entry (Γ.tree.modify _ _) _ = _ at hr
      exact R.decl r U (by rwa [Tree.entry_bindF_ne hrs] at hr)
  wroot r X hr := by
    change Tree.entry (Γ.tree.modify _ _) _ = _ at hr
    have hrs : r ≠ ⟨Γ.node i, .bnd Γ.sd⟩ := by
      rintro rfl
      rw [Tree.entry_bindF_self (Γ.has_node i)] at hr
      cases hr
    rw [Subst.set_ne hrs, Subst.set_ne hrs]
    exact R.wroot r X (by rwa [Tree.entry_bindF_ne hrs] at hr)
  opened y X ho hw := by
    have ho' := Tree.opened_bindF ho
    have hw' : Γ.tree.Wit y X := by
      obtain ⟨X', hX'⟩ := Γ.good.wit ho'
      exact hX'.back (Γ.toView.le_bindAt (Γ.node i) Γ.sd Γ.slots T).tree hw
    have hrs : y.rt ≠ ⟨Γ.node i, .bnd Γ.sd⟩ := Γ.slots.ne hw'.typed (Γ.node i)
    rw [Subst.at_set hrs, Subst.at_set hrs]
    exact R.opened y X ho' hw'

end SubstRel

/-! ## `◇`'s fact along a move -/

/-- The shape of `◇`'s fact at a successor: either content present only if both are, and then
    `≡`. -/
abbrev WFF.diaShape (Ω : Ctx) (z₁ z₂ : VarSymb) (hz₁ : ∃ X, Ω.Wit z₁ X) (hz₂ : ∃ X, Ω.Wit z₂ X)
    (hz₂' : ∃ X, (Ω.openW z₁ hz₁).Wit z₂ X) (A : VarType)
    (d₁ d₂ : Term σ ((Ω.openW z₁ hz₁).openW z₂ hz₂').toView A) : WFF σ Ω :=
  .imp (.or (.optx z₁ hz₁ .top) (.optx z₂ hz₂ .top)) (.optx z₁ hz₁ (.optx z₂ hz₂' (WFF.eqH A d₁
      d₂)))

theorem WFF.diaShape_mono {Ω Ω' : Ctx} (h : Ω.Le Ω') {z₁ z₂ : VarSymb} {hz₁ : ∃ X, Ω.Wit z₁ X}
    {hz₂ : ∃ X, Ω.Wit z₂ X} {hz₂' : ∃ X, (Ω.openW z₁ hz₁).Wit z₂ X} {A : VarType}
    {d₁ d₂ : Term σ ((Ω.openW z₁ hz₁).openW z₂ hz₂').toView A} :
    (WFF.diaShape Ω z₁ z₂ hz₁ hz₂ hz₂' A d₁ d₂).mono h =
      WFF.diaShape Ω' z₁ z₂ (hz₁.imp fun _ => h.view.wit) (hz₂.imp fun _ => h.view.wit)
        (hz₂'.imp fun _ => (h.openW z₁ hz₁ _).view.wit) A
        (Term.mono ((h.openW z₁ hz₁ _).openW z₂ hz₂' _).view d₁)
        (Term.mono ((h.openW z₁ hz₁ _).openW z₂ hz₂' _).view d₂) := by
  simp only [WFF.diaShape, WFF.mono, WFF.eqH_mono]

theorem WFF.diaShape_move {Ω Ω' : Ctx} {ρ : Pos → Pos} (h : Ω.Moves ρ Ω') {z₁ z₂ : VarSymb}
    {hz₁ : ∃ X, Ω.Wit z₁ X} {hz₂ : ∃ X, Ω.Wit z₂ X} {hz₂' : ∃ X, (Ω.openW z₁ hz₁).Wit z₂ X}
    {A : VarType} {d₁ d₂ : Term σ ((Ω.openW z₁ hz₁).openW z₂ hz₂').toView A} :
    (WFF.diaShape Ω z₁ z₂ hz₁ hz₂ hz₂' A d₁ d₂).move h =
      WFF.diaShape Ω' (z₁.move ρ) (z₂.move ρ) (hz₁.imp fun _ => h.view.wit)
        (hz₂.imp fun _ => h.view.wit) (hz₂'.imp fun _ => (h.openW z₁ hz₁ _).view.wit) A
        (Term.move ((h.openW z₁ hz₁ _).openW z₂ hz₂' _).view d₁)
        (Term.move ((h.openW z₁ hz₁ _).openW z₂ hz₂' _).view d₂) := by
  simp only [WFF.diaShape, WFF.move, WFF.eqH_move]

theorem WFF.diaShape_eq {Ω : Ctx} {z₁ z₂ z₁' z₂' : VarSymb} (e₁ : z₁ = z₁') (e₂ : z₂ = z₂')
    {hz₁ : ∃ X, Ω.Wit z₁ X} {hz₂ : ∃ X, Ω.Wit z₂ X} {hz₂' : ∃ X, (Ω.openW z₁ hz₁).Wit z₂ X}
    {hz₁'' : ∃ X, Ω.Wit z₁' X} {hz₂'' : ∃ X, Ω.Wit z₂' X}
    {hz₂''' : ∃ X, (Ω.openW z₁' hz₁'').Wit z₂' X} {A : VarType}
    {d₁ d₂ : Term σ ((Ω.openW z₁ hz₁).openW z₂ hz₂').toView A}
    {d₁' d₂' : Term σ ((Ω.openW z₁' hz₁'').openW z₂' hz₂''').toView A}
    (h : ∀ L : ((Ω.openW z₁ hz₁).openW z₂ hz₂').toView.Le ((Ω.openW z₁' hz₁'').openW z₂'
        hz₂''').toView,
      Term.mono L d₁ = d₁' ∧ Term.mono L d₂ = d₂') :
    WFF.diaShape Ω z₁ z₂ hz₁ hz₂ hz₂' A d₁ d₂ = WFF.diaShape Ω z₁' z₂' hz₁'' hz₂'' hz₂''' A d₁'
        d₂' := by
  subst e₁ e₂
  obtain ⟨h₁, h₂⟩ := h (.refl _)
  rw [Term.mono_self] at h₁ h₂
  subst h₁ h₂
  rfl

/-- ⭐**`◇`'s fact, read along a move**: if either content is present, both are, and `≡`. -/
def EqFact.dia {H : List (Hyp σ)} {Δ : Ctx} {p : Pos} {A : VarType} {e₁ e₂ : SubE σ}
    (F : EqFact H Δ p (.VTypeDia A) e₁ e₂) (k₁ : e₁.Fits Δ.tree p (.VTypeDia A))
    (k₂ : e₂.Fits Δ.tree p (.VTypeDia A)) (ha : Δ.tree.Arrow p Δ.focus) (hin : HypsIn H Δ)
    (hz₁ : ∃ Z, Δ.Wit (e₁.proj (.dia Δ.focus)).wIdx Z) (hz₂ : ∃ Z, Δ.Wit (e₂.proj (.dia
        Δ.focus)).wIdx Z)
    (hz₂' : ∃ Z, (Δ.openW _ hz₁).Wit (e₂.proj (.dia Δ.focus)).wIdx Z)
    (c₁ : (e₁.proj (.dia Δ.focus)).Fits ((Δ.openW _ hz₁).openW _ hz₂').tree Δ.focus A)
    (c₂ : (e₂.proj (.dia Δ.focus)).Fits ((Δ.openW _ hz₁).openW _ hz₂').tree Δ.focus A) :
    Proof σ Δ H (WFF.diaShape Δ _ _ hz₁ hz₂ hz₂' A
      ((e₁.proj (.dia Δ.focus)).toTerm _ A c₁) ((e₂.proj (.dia Δ.focus)).toTerm _ A c₂)) := by
  have hp := ha.has.1
  have hW : ∀ q, (Δ.lone p hp).tree.Has q → upd (fun q => q) (Δ.lone p hp).new Δ.focus q = q :=
    fun q hq => upd_ne ((Δ.lone p hp).toView.ne_new hq)
  have g₁ := (k₁.mono ((Δ.lone p hp).toView.tree_push true)).dia ((Δ.lone p hp).toView.arrow_push
      true)
  have g₂ := (k₂.mono ((Δ.lone p hp).toView.tree_push true)).dia ((Δ.lone p hp).toView.arrow_push
      true)
  have hy₁ : ∃ X, (Δ.lone p hp).Poss (e₁.proj (.dia (Δ.lone p hp).new)).wIdx X := by
    obtain ⟨hpos, Z, hZ⟩ := g₁.wit
    exact ⟨Z, ⟨hpos, hZ⟩, (Δ.lone p hp).toView.ne_new (k₁.held _)⟩
  have hy₂ : ∃ X, (Δ.lone p hp).Poss (e₂.proj (.dia (Δ.lone p hp).new)).wIdx X := by
    obtain ⟨hpos, Z, hZ⟩ := g₂.wit
    exact ⟨Z, ⟨hpos, hZ⟩, (Δ.lone p hp).toView.ne_new (k₂.held _)⟩
  have q₁ := g₁.opened ((Δ.lone p hp).toView.push true).here
  have q₂ := g₂.opened ((Δ.lone p hp).toView.push true).here
  have P₀ := Proof.cast (by rw [SubE.toTerm_dia e₁ k₁ hy₁ q₁, SubE.toTerm_dia e₂ k₂ hy₂ q₂])
    (F hp k₁ k₂)
  have B := Proof.box_elim ha P₀
  unfold WFF.goto at B
  rw [WFF.diaShape_move] at B
  have ey₁ := SubE.wIdx_move hW (upd_self _ _ _) e₁ k₁
  have ey₂ := SubE.wIdx_move hW (upd_self _ _ _) e₂ k₂
  have hle : (Δ.lone Δ.focus Δ.here).Le ((Δ.lone p hp).go Δ.focus ha) :=
    ⟨⟨.refl _, rfl, rfl⟩, rfl, List.nil_prefix⟩
  have hle' : (Δ.lone Δ.focus Δ.here).Le Δ := ⟨⟨.refl _, rfl, rfl⟩, rfl, List.nil_prefix⟩
  let D₀ : WFF σ (Δ.lone Δ.focus Δ.here) := WFF.diaShape (Δ.lone Δ.focus Δ.here) _ _ hz₁ hz₂ hz₂' A
    ((e₁.proj (.dia Δ.focus)).toTerm _ A c₁) ((e₂.proj (.dia Δ.focus)).toTerm _ A c₂)
  refine Proof.cast ?_ (Proof.weakTo (φ := D₀) hle' (fun x hx => ⟨(hin x hx).tree, (hin x hx).sd⟩)
    (Proof.reroute (φ := D₀) hle rfl (Proof.cast ?_ B)))
  · rw [WFF.diaShape_mono, SubE.mono_toTerm _ rfl _ c₁, SubE.mono_toTerm _ rfl _ c₂]
  · rw [WFF.diaShape_mono]
    refine WFF.diaShape_eq ey₁ ey₂ fun L => ⟨?_, ?_⟩
    · rw [Term.mono_move, SubE.move_toTerm_dia hW (upd_self _ _ _) e₁ k₁ hy₁ q₁ _ _ c₁,
        SubE.mono_toTerm _ rfl _ c₁]
    · rw [Term.mono_move, SubE.move_toTerm_dia hW (upd_self _ _ _) e₂ k₂ hy₂ q₂ _ _ c₂,
        SubE.mono_toTerm _ rfl _ c₂]

/-! ## The induction's statement -/

/-- ⭐**Leibniz at a formula**: related substitutions send it to formulas that imply each other,
    both ways, at every target, given the proofs of their facts. -/
def LeibAt {Γ : Ctx} (φ : WFF σ Γ) : Type :=
  ∀ (θ₁ θ₂ : Subst σ) (Δ : Ctx) (h₁ : θ₁.OnC Γ Δ) (h₂ : θ₂.OnC Γ Δ) (E H : List (Hyp σ)),
    HypsIn E Δ → HypsIn H Δ → SubstRel E θ₁ θ₂ Γ.tree → Supply E Δ H →
    Proof σ Δ H (.imp (WFF.subst θ₁ h₁ φ) (WFF.subst θ₂ h₂ φ)) ×
    Proof σ Δ H (.imp (WFF.subst θ₂ h₂ φ) (WFF.subst θ₁ h₁ φ))

namespace LeibAt

variable {Γ : Ctx}

/-- The first hypothesis. -/
abbrev hyp0 {Δ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Δ} : Proof σ Δ (⟨Δ, φ⟩ :: H) φ :=
  Proof.hyp List.mem_cons_self

/-- The second hypothesis. -/
abbrev hyp1 {Δ : Ctx} {H : List (Hyp σ)} {x : Hyp σ} {φ : WFF σ Δ} :
    Proof σ Δ (x :: ⟨Δ, φ⟩ :: H) φ :=
  Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)

def atom (ρ : Rel σ Γ.toView 0) : LeibAt (.atom ρ) := fun _ _ _ h₁ h₂ _ _ hE hin R S =>
  have heq := Proof.termEq h₁.view h₂.view R S hE hin
  (.imp_intro (Proof.relCong h₁.view h₂.view heq ρ .nil),
    .imp_intro (Proof.relCong h₂.view h₁.view (fun u => Proof.eq_symm (heq u)) ρ .nil))

def eq (s t : Term σ Γ.toView .Var) : LeibAt (.eq s t) := fun _ _ _ h₁ h₂ _ _ hE hin R S =>
  have heq := Proof.termEq h₁.view h₂.view R S hE hin
  (.imp_intro (Proof.eq_trans (Proof.eq_symm (Proof.lift (heq s)))
      (Proof.eq_trans hyp0 (Proof.lift (heq t)))),
    .imp_intro (Proof.eq_trans (Proof.lift (heq s))
      (Proof.eq_trans hyp0 (Proof.eq_symm (Proof.lift (heq t))))))

def top : LeibAt (.top : WFF σ Γ) := fun _ _ _ _ _ _ _ _ _ _ _ =>
  (.imp_intro .top_intro, .imp_intro .top_intro)

def bot : LeibAt (.bot : WFF σ Γ) := fun _ _ _ _ _ _ _ _ _ _ _ =>
  (.imp_intro hyp0, .imp_intro hyp0)

def and {φ ψ : WFF σ Γ} (ih₁ : LeibAt φ) (ih₂ : LeibAt ψ) : LeibAt (.and φ ψ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have p := ih₁ θ₁ θ₂ Δ h₁ h₂ E H hE hin R S
    have q := ih₂ θ₁ θ₂ Δ h₁ h₂ E H hE hin R S
    (.imp_intro (.and_intro (.imp_elim (Proof.lift p.1) (.and_elim1 hyp0))
        (.imp_elim (Proof.lift q.1) (.and_elim2 hyp0))),
      .imp_intro (.and_intro (.imp_elim (Proof.lift p.2) (.and_elim1 hyp0))
        (.imp_elim (Proof.lift q.2) (.and_elim2 hyp0))))

def or {φ ψ : WFF σ Γ} (ih₁ : LeibAt φ) (ih₂ : LeibAt ψ) : LeibAt (.or φ ψ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have p := ih₁ θ₁ θ₂ Δ h₁ h₂ E H hE hin R S
    have q := ih₂ θ₁ θ₂ Δ h₁ h₂ E H hE hin R S
    (.imp_intro (.or_elim hyp0 (.or_intro1 _ (.imp_elim (Proof.lift (Proof.lift p.1)) hyp0))
        (.or_intro2 _ (.imp_elim (Proof.lift (Proof.lift q.1)) hyp0))),
      .imp_intro (.or_elim hyp0 (.or_intro1 _ (.imp_elim (Proof.lift (Proof.lift p.2)) hyp0))
        (.or_intro2 _ (.imp_elim (Proof.lift (Proof.lift q.2)) hyp0))))

def imp {φ ψ : WFF σ Γ} (ih₁ : LeibAt φ) (ih₂ : LeibAt ψ) : LeibAt (.imp φ ψ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have p := ih₁ θ₁ θ₂ Δ h₁ h₂ E H hE hin R S
    have q := ih₂ θ₁ θ₂ Δ h₁ h₂ E H hE hin R S
    (.imp_intro (.imp_intro (.imp_elim (Proof.lift (Proof.lift q.1))
        (.imp_elim hyp1 (.imp_elim (Proof.lift (Proof.lift p.2)) hyp0)))),
      .imp_intro (.imp_intro (.imp_elim (Proof.lift (Proof.lift q.2))
        (.imp_elim hyp1 (.imp_elim (Proof.lift (Proof.lift p.1)) hyp0)))))

/-- ⭐`□`: in the larger tree, and `□`'s body read up its own branch. -/
def box {ψ : WFF σ Γ.push} (ih : LeibAt ψ) : LeibAt (.box ψ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have hp : Δ.In Δ.push := ⟨Δ.toView.tree_push false, rfl⟩
    have p := ih θ₁ θ₂ Δ.push h₁.push h₂.push E H (hE.mono hp) (hin.mono hp) (R.push false)
      (S.mono hp hE hin)
    have back : ∀ {a b : WFF σ Δ.push}, Proof σ Δ.push H (.imp a b) →
        Proof σ Δ H (.imp (.box a) (.box b)) := fun q =>
      .imp_intro (.box_intro (.imp_elim (Proof.lift q)
        (Proof.box_up (hin.cons (Ctx.In.refl Δ)) hyp0)))
    (back p.1, back p.2)

def allAt {i : ℕ} {hi : i ≤ Γ.past.length} {T : VarType} {φ : WFF σ (Γ.bindAt i T)}
    (ih : LeibAt φ) : LeibAt (.allAt i hi T φ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have hle := Δ.le_addEntryAt i (.decl T)
    have k₁ := (h₁.mono hle).setAt hi
      ((Term.eta T _ ((Δ.toView.at (Δ.node i) (Δ.has_node i)).ty_newRoot T)).ent_fits (.refl _))
    have k₂ := (h₂.mono hle).setAt hi
      ((Term.eta T _ ((Δ.toView.at (Δ.node i) (Δ.has_node i)).ty_newRoot T)).ent_fits (.refl _))
    have p := ih _ _ _ k₁ k₂ E H (hE.mono hle.inc.in) (hin.mono hle.inc.in)
      (R.bindAt i T _) (S.mono hle.inc.in hE hin)
    have e₁ := WFF.subst_instAt h₁ hle hi φ
      (Term.eta T _ ((Δ.toView.at (Δ.node i) (Δ.has_node i)).ty_newRoot T))
    have e₂ := WFF.subst_instAt h₂ hle hi φ
      (Term.eta T _ ((Δ.toView.at (Δ.node i) (Δ.has_node i)).ty_newRoot T))
    (.imp_intro (.all_introAt (Proof.cast e₂.symm (.imp_elim (Proof.lift p.1)
        (Proof.cast e₁ (.all_elimAt _ (Proof.cast (WFF.wk_le hle _)
          (.ax List.mem_cons_self hle.inc))))))),
      .imp_intro (.all_introAt (Proof.cast e₁.symm (.imp_elim (Proof.lift p.2)
        (Proof.cast e₂ (.all_elimAt _ (Proof.cast (WFF.wk_le hle _)
          (.ax List.mem_cons_self hle.inc))))))))

def exAt {i : ℕ} {hi : i ≤ Γ.past.length} {T : VarType} {φ : WFF σ (Γ.bindAt i T)}
    (ih : LeibAt φ) : LeibAt (.exAt i hi T φ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have hle := Δ.le_addEntryAt i (.decl T)
    have k₁ := (h₁.mono hle).setAt hi
      ((Term.eta T _ ((Δ.toView.at (Δ.node i) (Δ.has_node i)).ty_newRoot T)).ent_fits (.refl _))
    have k₂ := (h₂.mono hle).setAt hi
      ((Term.eta T _ ((Δ.toView.at (Δ.node i) (Δ.has_node i)).ty_newRoot T)).ent_fits (.refl _))
    have p := ih _ _ _ k₁ k₂ E H (hE.mono hle.inc.in) (hin.mono hle.inc.in)
      (R.bindAt i T _) (S.mono hle.inc.in hE hin)
    have e₁ := WFF.subst_instAt h₁ hle hi φ
      (Term.eta T _ ((Δ.toView.at (Δ.node i) (Δ.has_node i)).ty_newRoot T))
    have e₂ := WFF.subst_instAt h₂ hle hi φ
      (Term.eta T _ ((Δ.toView.at (Δ.node i) (Δ.has_node i)).ty_newRoot T))
    (.imp_intro (.ex_elimAt hyp0 (.ex_introAt _ (Proof.cast e₂.symm
        (.imp_elim (Proof.lift (Proof.lift p.1)) (Proof.cast e₁ hyp0))))),
      .imp_intro (.ex_elimAt hyp0 (.ex_introAt _ (Proof.cast e₁.symm
        (.imp_elim (Proof.lift (Proof.lift p.2)) (Proof.cast e₂ hyp0))))))

/-- ⭐`⇑`: the same tree, one move back. -/
def up (hh : Γ.past ≠ []) {ψ : WFF σ (Γ.down hh)} (ih : LeibAt ψ) : LeibAt (.up hh ψ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have hh' := h₁.past_ne hh
    have p := ih θ₁ θ₂ (Δ.down hh') (h₁.down hh hh') (h₂.down hh hh') E H
      (fun x hx => ⟨(hE x hx).tree, (hE x hx).sd⟩) (fun x hx => ⟨(hin x hx).tree, (hin x hx).sd⟩)
      R (fun i x hi hx => S i x hi ⟨hx.tree, hx.sd⟩)
    (.imp_intro (.up_intro hh' (.imp_elim (Proof.lift p.1) (.up_elim hh' hyp0))),
      .imp_intro (.up_intro hh' (.imp_elim (Proof.lift p.2) (.up_elim hh' hyp0))))

/-- `◇⁰` at a witness root: the same entry on both sides. -/
def optxRoot (r : Root) (hy : ∃ X, Γ.Wit (.root r) X) {ψ : WFF σ (Γ.openW _ hy)}
    (ih : LeibAt ψ) : LeibAt (.optx (.root r) hy ψ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S =>
    have heq : θ₁.at (.root r) = θ₂.at (.root r) := by
      obtain ⟨X, -, hX⟩ := hy
      exact R.wroot r X hX
    have hz := h₁.view.wit hy
    have ez : (θ₂.at (.root r)).wIdx = (θ₁.at (.root r)).wIdx := by rw [heq]
    have hle := Δ.le_openW _ hz
    have k₁ : θ₁.OnC (Γ.openW _ hy) (Δ.openW _ hz) := h₁.openW _ hy hz
    have k₂ : θ₂.OnC (Γ.openW _ hy) (Δ.openW _ hz) :=
      (h₂.openW _ hy (h₂.view.wit hy)).mono (Δ.openW_le_of_eq ez _ _)
    have p := ih θ₁ θ₂ _ k₁ k₂ E H (hE.mono hle.inc.in) (hin.mono hle.inc.in)
      (R.openW _ hy fun _ _ => .refl heq) (S.mono hle.inc.in hE hin)
    have e₂ : WFF.subst θ₂ h₂ (.optx (.root r) hy ψ) = .optx _ hz (WFF.subst θ₂ k₂ ψ) :=
      WFF.optx_congr ez _ _ (WFF.mono_subst ψ _ _ _)
    (Proof.cast (by rw [e₂]; rfl) (.imp_intro (.optx_elim hyp0 (Proof.optx_in hle hz
        (Δ.opened_openW _ hz) (.refl _) (Proof.cast (WFF.mono_self _ _).symm
          (.imp_elim (Proof.lift (Proof.lift p.1)) hyp0))))),
      Proof.cast (by rw [e₂]; rfl) (.imp_intro (.optx_elim hyp0 (Proof.optx_in hle hz
        (Δ.opened_openW _ hz) (.refl _) (Proof.cast (WFF.mono_self _ _).symm
          (.imp_elim (Proof.lift (Proof.lift p.2)) hyp0))))))

/-- ⭐`◇⁰` at a possible object's content: the two images opened at once, their contents `≡`. -/
def optxDia' {w : VarSymb} {l : Pos} {X : VarType} (hwX : Γ.tree.Ref w (.VTypeDia X))
    (hwa : Γ.tree.Arrow w.pos l) (hy : ∃ X, Γ.Wit (.step w (.dia l)) X)
    {ψ : WFF σ (Γ.openW _ hy)} (ih : LeibAt ψ) : LeibAt (.optx _ hy ψ) :=
  fun θ₁ θ₂ Δ h₁ h₂ E H hE hin R S => by
    have hl : l = Δ.focus := (hy.elim fun _ h => h.1).trans h₁.view.focus
    subst hl
    have f₁ := h₁.view.ok.fits hwX
    have f₂ := h₂.view.ok.fits hwX
    have ha : Δ.tree.Arrow w.pos Δ.focus := h₁.view.ok.sk.arrow hwa
    have hz₁ := h₁.view.wit hy
    have hz₂ := h₂.view.wit hy
    have hz₂' : ∃ Z, (Δ.openW _ hz₁).Wit (θ₂.at (.step w (.dia Δ.focus))).wIdx Z :=
      hz₂.imp fun _ => (Δ.le_openW _ hz₁).view.wit
    have hyX : Γ.tree.Wit (.step w (.dia Δ.focus)) X := ⟨hwX, hwa⟩
    have l₁ : (Δ.openW _ hz₁).Le ((Δ.openW _ hz₁).openW _ hz₂') := Ctx.le_openW _ _ hz₂'
    have l₂ : (Δ.openW _ hz₂).Le ((Δ.openW _ hz₁).openW _ hz₂') :=
      (Δ.le_openW _ hz₁).openW _ hz₂ hz₂'
    have l₀ : Δ.Le ((Δ.openW _ hz₁).openW _ hz₂') := (Δ.le_openW _ hz₁).trans l₁
    have c₁ : (θ₁.at (.step w (.dia Δ.focus))).Fits ((Δ.openW _ hz₁).openW _ hz₂').tree Δ.focus X :=
      ((h₁.view.ok.fitsW hyX).opened Δ.here).mono l₁.view.tree
    have c₂ : (θ₂.at (.step w (.dia Δ.focus))).Fits ((Δ.openW _ hz₁).openW _ hz₂').tree Δ.focus X :=
      ((h₂.view.ok.fitsW hyX).opened Δ.here).mono l₂.view.tree
    have P := EqFact.dia (addrFact h₁.view.ok h₂.view.ok R S hE w _ hwX) f₁ f₂ ha hin hz₁ hz₂ hz₂'
      c₁ c₂
    have ho₁ : ((Δ.openW _ hz₁).openW _ hz₂').tree.Opened (θ₁.at (.step w (.dia Δ.focus))).wIdx :=
      l₁.view.tree.opened (Δ.opened_openW _ hz₁)
    have ho₂ : ((Δ.openW _ hz₁).openW _ hz₂').tree.Opened (θ₂.at (.step w (.dia Δ.focus))).wIdx :=
      (Δ.openW _ hz₁).opened_openW _ hz₂'
    let x : Hyp σ := ⟨(Δ.openW _ hz₁).openW _ hz₂', WFF.eqH X
      ((θ₁.at (.step w (.dia Δ.focus))).toTerm _ X c₁) ((θ₂.at (.step w (.dia Δ.focus))).toTerm _ X
          c₂)⟩
    have k₁ : θ₁.OnC (Γ.openW _ hy) ((Δ.openW _ hz₁).openW _ hz₂') := (h₁.openW _ hy hz₁).mono l₁
    have k₂ : θ₂.OnC (Γ.openW _ hy) ((Δ.openW _ hz₁).openW _ hz₂') := (h₂.openW _ hy hz₂).mono l₂
    have hΩ : Δ.In ((Δ.openW _ hz₁).openW _ hz₂') := l₀.inc.in
    have p := ih θ₁ θ₂ _ k₁ k₂ (x :: E) (x :: H) ((hE.mono hΩ).cons (Ctx.In.refl _))
      ((hin.mono hΩ).cons (Ctx.In.refl _))
      ((R.move (· + 1) fun _ _ h => h).openW _ hy fun X' hX' => by
        obtain rfl := hyX.unique hX'
        exact .fact 0 ((Δ.openW _ hz₁).openW _ hz₂') rfl c₁ c₂ rfl)
      (((S.mono hΩ hE hin).lift fun _ h => List.mem_cons_of_mem _ h).cons x fun _ =>
        Proof.cast (WFF.wk_self _ _).symm (Proof.hyp List.mem_cons_self))
    have sub : ∀ {a b c : Hyp σ}, ∀ y ∈ a :: H, y ∈ a :: b :: c :: H := fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
    have hm : ∀ {a b c : Hyp σ}, c ∈ a :: b :: c :: H :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine (.imp_intro (.optx_elim (.imp_elim (Proof.lift P) (.or_intro1 _ (Proof.optx_top hyp0)))
        (.optx_elim hyp0 (Proof.cast (WFF.mono_mono _ _ _).symm
          (Proof.optx_in l₀ hz₂ ho₂ l₂ (Proof.cast (WFF.mono_subst ψ _ _ k₂).symm
            (.imp_elim (Proof.addHyps p.1 sub) ?_)))))),
      .imp_intro (.optx_elim (.imp_elim (Proof.lift P) (.or_intro2 _ (Proof.optx_top hyp0)))
        (.optx_elim hyp0 (Proof.cast (WFF.mono_mono _ _ _).symm
          (Proof.optx_in l₀ hz₁ ho₁ l₁ (Proof.cast (WFF.mono_subst ψ _ _ k₁).symm
            (.imp_elim (Proof.addHyps p.2 sub) ?_)))))))
    · exact Proof.cast (by rw [WFF.mono_mono, WFF.mono_subst ψ _ _ k₁])
        (Proof.optx_open ho₁ (Proof.cast (WFF.wk_le l₀ _)
          (.ax (ψ := WFF.optx _ hz₁ (WFF.subst θ₁ (h₁.openW _ hy hz₁) ψ)) hm l₀.inc)))
    · exact Proof.cast (by rw [WFF.mono_mono, WFF.mono_subst ψ _ _ k₂])
        (Proof.optx_open ho₂ (Proof.cast (WFF.wk_le l₀ _)
          (.ax (ψ := WFF.optx _ hz₂ (WFF.subst θ₂ (h₂.openW _ hy hz₂) ψ)) hm l₀.inc)))

/-- `◇⁰` at a step: a possible object's content, along a move. -/
def optxStep (w : VarSymb) (s : Step) (hy : ∃ X, Γ.Wit (.step w s) X)
    {ψ : WFF σ (Γ.openW _ hy)} (ih : LeibAt ψ) : LeibAt (.optx (.step w s) hy ψ) :=
  match s, hy, ψ, ih with
  | .dia l, hy, ψ, ih => by
      cases hX : Γ.tree.tyOf w with
      | none => exact False.elim (by obtain ⟨_, -, h, -⟩ := hy; rw [h.tyOf] at hX; cases hX)
      | some W =>
          cases W with
          | VTypeDia X =>
              have hwX : Γ.tree.Ref w (.VTypeDia X) := by
                obtain ⟨_, -, h, -⟩ := hy
                have := h.tyOf
                rw [hX] at this
                cases this
                exact h
              exact optxDia' hwX (by obtain ⟨_, -, -, h⟩ := hy; exact h) hy ih
          | _ => exact False.elim (by obtain ⟨_, -, h, -⟩ := hy; rw [h.tyOf] at hX; cases hX)
  | .fst, hy, _, _ => False.elim (hy.elim fun _ h => h.2.elim)
  | .snd, hy, _, _ => False.elim (hy.elim fun _ h => h.2.elim)
  | .box _, hy, _, _ => False.elim (hy.elim fun _ h => h.2.elim)

end LeibAt

/-! ## The recursion -/

/-- ⭐**Leibniz, for substitutions**: related substitutions send a formula to formulas that imply
    each other, both ways. -/
def Proof.leib : {Γ : Ctx} → (φ : WFF σ Γ) → LeibAt φ
  | _, .atom ρ => .atom ρ
  | _, .eq s t => .eq s t
  | _, .top => .top
  | _, .bot => .bot
  | _, .and φ ψ => .and (Proof.leib φ) (Proof.leib ψ)
  | _, .or φ ψ => .or (Proof.leib φ) (Proof.leib ψ)
  | _, .imp φ ψ => .imp (Proof.leib φ) (Proof.leib ψ)
  | _, .allAt _ _ _ φ => .allAt (Proof.leib φ)
  | _, .exAt _ _ _ φ => .exAt (Proof.leib φ)
  | _, .box φ => .box (Proof.leib φ)
  | _, .optx (.root r) hy φ => .optxRoot r hy (Proof.leib φ)
  | _, .optx (.step w s) hy φ => .optxStep w s hy (Proof.leib φ)
  | _, .up hh φ => .up hh (Proof.leib φ)

/-! ## ⭐Leibniz -/

/-- A term's entry, read back, is the term. -/
theorem SubE.toTerm_ent {V : View} {T : VarType} (t : Term σ V T)
    (h : t.ent.Fits V.tree V.focus T) : t.ent.toTerm V T h = t :=
  (Term.move_le _ (.refl _) t).trans (Term.mono_self _ t)

/-- ⭐**Leibniz along `≡`**: from `t ≡ s` and `φ[t]`, `φ[s]`, at every type and every context. -/
def Proof.leibniz {Γ : Ctx} {H : List (Hyp σ)} {T : VarType} {φ : WFF σ (Γ.bind T)}
    {t s : Term σ Γ.toView T} (hts : Proof σ Γ H (WFF.eqH T t s)) (hφ : Proof σ Γ H (φ.inst t)) :
    Proof σ Γ H (φ.inst s) :=
  let x : Hyp σ := ⟨Γ, WFF.eqH T t s⟩
  have R : SubstRel [x] (Subst.inst Γ t.ent) (Subst.inst Γ s.ent) (Γ.bind T).tree :=
    { decl := fun r U hd =>
        if hr : r = ⟨Γ.focus, .bnd Γ.sd⟩ then by
          subst hr
          change Tree.entry (Γ.tree.modify _ _) _ = _ at hd
          rw [Tree.entry_bindF_self Γ.here] at hd
          cases hd
          rw [show (Subst.inst Γ t.ent).root ⟨Γ.focus, .bnd Γ.sd⟩ = t.ent from Subst.set_self _ _ _,
            show (Subst.inst Γ s.ent).root ⟨Γ.focus, .bnd Γ.sd⟩ = s.ent from Subst.set_self _ _ _]
          exact .fact 0 Γ rfl (t.ent_fits (.refl _)) (s.ent_fits (.refl _))
            (by rw [SubE.toTerm_ent, SubE.toTerm_ent]; rfl)
        else .refl (by unfold Subst.inst; rw [Subst.set_ne hr, Subst.set_ne hr])
      wroot := fun r X hX => by
        have hr : r ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := by
          rintro rfl
          change Tree.entry (Γ.tree.modify _ _) _ = _ at hX
          rw [Tree.entry_bindF_self Γ.here] at hX
          cases hX
        unfold Subst.inst
        rw [Subst.set_ne hr, Subst.set_ne hr]
      opened := fun y X ho _ => .refl (by
        obtain ⟨X', hX'⟩ := Γ.good.wit (Tree.opened_bindF ho)
        have hr : y.rt ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := Γ.slots.ne hX'.typed Γ.focus
        unfold Subst.inst
        rw [Subst.at_set hr, Subst.at_set hr]) }
  have S : Supply [x] Γ [x] :=
    Supply.cons (fun _ _ hi _ => False.elim (by simp at hi)) x fun _ =>
      Proof.cast (WFF.wk_self _ _).symm (Proof.hyp List.mem_cons_self)
  have hx : HypsIn [x] Γ := fun y hy => by rw [List.mem_singleton.mp hy]; exact Ctx.In.refl Γ
  have p := (Proof.leib φ _ _ Γ (.inst (.refl Γ) (t.ent_fits (.refl _)))
    (.inst (.refl Γ) (s.ent_fits (.refl _))) [x] [x] hx hx R S).1
  .imp_elim (.imp_elim (Proof.addHyps (.imp_intro p) fun _ h => by cases h) hts) hφ

theorem WFF.inst_eqHL {Γ : Ctx} {T : VarType} (u t : Term σ Γ.toView T) :
    (WFF.eqH T (Term.eta T _ (Γ.ty_slot T)) (Term.mono (Γ.le_bindV T) u)).inst t =
      WFF.eqH T t u := by
  unfold WFF.inst
  have he : (Subst.inst Γ t.ent).at (.root ⟨Γ.focus, .bnd Γ.sd⟩) = t.ent := Subst.set_self _ _ _
  rw [WFF.subst_eqH, Term.subst_eta, Term.subst_inst_mono,
    SubE.toTerm_congr he _ (t.ent_fits (.refl _)), SubE.toTerm_ent]

theorem WFF.inst_eqHR {Γ : Ctx} {T : VarType} (u t : Term σ Γ.toView T) :
    (WFF.eqH T (Term.mono (Γ.le_bindV T) u) (Term.eta T _ (Γ.ty_slot T))).inst t =
      WFF.eqH T u t := by
  unfold WFF.inst
  have he : (Subst.inst Γ t.ent).at (.root ⟨Γ.focus, .bnd Γ.sd⟩) = t.ent := Subst.set_self _ _ _
  rw [WFF.subst_eqH, Term.subst_eta, Term.subst_inst_mono,
    SubE.toTerm_congr he _ (t.ent_fits (.refl _)), SubE.toTerm_ent]

/-- ⭐**Symmetry of `≡`.** -/
def Proof.eqH_symm {Γ : Ctx} {H : List (Hyp σ)} {T : VarType} {t s : Term σ Γ.toView T}
    (p : Proof σ Γ H (WFF.eqH T t s)) : Proof σ Γ H (WFF.eqH T s t) :=
  Proof.cast (WFF.inst_eqHL t s)
    (Proof.leibniz p (Proof.cast (WFF.inst_eqHL t t).symm (Proof.eqH_refl T t)))

/-- ⭐**Transitivity of `≡`.** -/
def Proof.eqH_trans {Γ : Ctx} {H : List (Hyp σ)} {T : VarType} {t s r : Term σ Γ.toView T}
    (p : Proof σ Γ H (WFF.eqH T t s)) (q : Proof σ Γ H (WFF.eqH T s r)) :
    Proof σ Γ H (WFF.eqH T t r) :=
  Proof.cast (WFF.inst_eqHR t r) (Proof.leibniz q (Proof.cast (WFF.inst_eqHR t s).symm p))

end V13
