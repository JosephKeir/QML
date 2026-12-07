import QML.QML_v13_Mono

/-!
# QML v13 — strengthening

Spec §5.19, step 5 (Craig, A1).  A formula is typed by its context's whole tree, but uses only part
of it.  When every address it uses is in a smaller context's tree (`WFF.Low`), it **lowers** to that
context (`WFF.lower`), the inverse of weakening (`WFF.mono_lower`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The support -/

mutual
  /-- Every address a function application uses is in `V₀`'s tree. -/
  def Func.Low (V₀ : View) {V : View} : {n : ℕ} → Func σ V n → Prop
    | _, .F _ => True
    | _, .eval f t => Func.Low V₀ f ∧ Term.Low V₀ t

  /-- ⭐**Every address a term uses is in `V₀`'s tree**, read in step with the term's views. -/
  def Term.Low (V₀ : View) {V : View} : {T : VarType} → Term σ V T → Prop
    | _, .var v _ => V₀.tree.Ref v .Var
    | _, .func f => Func.Low V₀ f
    | _, .unit => True
    | _, .pair s t => Term.Low V₀ s ∧ Term.Low V₀ t
    | _, .boxtm t => Term.Low (V₀.push true) t
    | _, .diatm y _ t => ∃ hy₀ : (∃ X, V₀.Poss y X), Term.Low (V₀.pushW y hy₀) t
end

/-- Every address a relation application uses is in `V₀`'s tree. -/
def Rel.Low (V₀ : View) {V : View} : {n : ℕ} → Rel σ V n → Prop
  | _, .R _ => True
  | _, .eval ρ t => Rel.Low V₀ ρ ∧ Term.Low V₀ t

/-- ⭐**Every address a formula uses is in `Γ₀`'s tree**, read in step with its contexts. -/
def WFF.Low (Γ₀ : Ctx) {Γ : Ctx} : WFF σ Γ → Prop
  | .atom ρ => Rel.Low Γ₀.toView ρ
  | .eq t s => Term.Low Γ₀.toView t ∧ Term.Low Γ₀.toView s
  | .top => True
  | .bot => True
  | .and φ ψ => WFF.Low Γ₀ φ ∧ WFF.Low Γ₀ ψ
  | .or φ ψ => WFF.Low Γ₀ φ ∧ WFF.Low Γ₀ ψ
  | .imp φ ψ => WFF.Low Γ₀ φ ∧ WFF.Low Γ₀ ψ
  | .allAt i _ T φ => ∃ _ : i ≤ Γ₀.past.length, WFF.Low (Γ₀.bindAt i T) φ
  | .exAt i _ T φ => ∃ _ : i ≤ Γ₀.past.length, WFF.Low (Γ₀.bindAt i T) φ
  | .box φ => WFF.Low Γ₀.push φ
  | .optx y _ φ => ∃ hy₀ : (∃ X, Γ₀.Wit y X), WFF.Low (Γ₀.openW y hy₀) φ
  | .up _ φ => ∃ hh₀ : Γ₀.past ≠ [], WFF.Low (Γ₀.down hh₀) φ

/-! ## Lowering -/

mutual
  def Func.lower {V₀ V : View} (h : V₀.Le V) : {n : ℕ} → (f : Func σ V n) → Func.Low V₀ f →
      Func σ V₀ n
    | _, .F f, _ => .F f
    | _, .eval f t, hl => .eval (Func.lower h f hl.1) (Term.lower h t hl.2)

  /-- ⭐**A term on a smaller tree**, when every address it uses is there. -/
  def Term.lower {V₀ V : View} (h : V₀.Le V) : {T : VarType} → (t : Term σ V T) → Term.Low V₀ t →
      Term σ V₀ T
    | _, .var v hv, hl => .var v ⟨hv.1.trans h.focus.symm, hl⟩
    | _, .func f, hl => .func (Func.lower h f hl)
    | _, .unit, _ => .unit
    | _, .pair s t, hl => .pair (Term.lower h s hl.1) (Term.lower h t hl.2)
    | _, .boxtm t, hl => .boxtm (Term.lower (h.push fun h => h) t hl)
    | _, .diatm y hy t, hl => .diatm y hl.1 (Term.lower (h.pushW y hl.1 hy) t hl.2)
end

def Rel.lower {V₀ V : View} (h : V₀.Le V) : {n : ℕ} → (ρ : Rel σ V n) → Rel.Low V₀ ρ →
    Rel σ V₀ n
  | _, .R r, _ => .R r
  | _, .eval ρ t, hl => .eval (Rel.lower h ρ hl.1) (Term.lower h t hl.2)

/-- ⭐**A formula on a smaller tree**, when every address it uses is there. -/
def WFF.lower : {Γ₀ Γ : Ctx} → Γ₀.Le Γ → (φ : WFF σ Γ) → WFF.Low Γ₀ φ → WFF σ Γ₀
  | _, _, h, .atom ρ, hl => .atom (Rel.lower h.view ρ hl)
  | _, _, h, .eq t s, hl => .eq (Term.lower h.view t hl.1) (Term.lower h.view s hl.2)
  | _, _, _, .top, _ => .top
  | _, _, _, .bot, _ => .bot
  | _, _, h, .and φ ψ, hl => .and (WFF.lower h φ hl.1) (WFF.lower h ψ hl.2)
  | _, _, h, .or φ ψ, hl => .or (WFF.lower h φ hl.1) (WFF.lower h ψ hl.2)
  | _, _, h, .imp φ ψ, hl => .imp (WFF.lower h φ hl.1) (WFF.lower h ψ hl.2)
  | _, _, h, .allAt i _ T φ, hl => .allAt i hl.1 T (WFF.lower (h.bindAt hl.1 T) φ hl.2)
  | _, _, h, .exAt i _ T φ, hl => .exAt i hl.1 T (WFF.lower (h.bindAt hl.1 T) φ hl.2)
  | _, _, h, .box φ, hl => .box (WFF.lower h.push φ hl)
  | _, _, h, .optx y hy φ, hl => .optx y hl.1 (WFF.lower (h.openW y hl.1 hy) φ hl.2)
  | _, _, h, .up hh φ, hl => .up hl.1 (WFF.lower (h.down hl.1 hh) φ hl.2)

/-! ## Lowering undoes weakening -/

mutual
  theorem Func.mono_lower {V₀ V : View} (h : V₀.Le V) :
      {n : ℕ} → (f : Func σ V n) → (hl : Func.Low V₀ f) → Func.mono h (Func.lower h f hl) = f
    | _, .F _, _ => rfl
    | _, .eval f t, hl => by
        simp only [Func.lower, Func.mono, Func.mono_lower h f hl.1, Term.mono_lower h t hl.2]

  /-- ⭐**Lowering, then weakening, is the identity.** -/
  theorem Term.mono_lower {V₀ V : View} (h : V₀.Le V) :
      {T : VarType} → (t : Term σ V T) → (hl : Term.Low V₀ t) → Term.mono h (Term.lower h t hl) = t
    | _, .var _ _, _ => rfl
    | _, .func f, hl => by simp only [Term.lower, Term.mono, Func.mono_lower h f hl]
    | _, .unit, _ => rfl
    | _, .pair s t, hl => by
        simp only [Term.lower, Term.mono, Term.mono_lower h s hl.1, Term.mono_lower h t hl.2]
    | _, .boxtm t, hl => by
        simp only [Term.lower, Term.mono, Term.mono_lower (h.push fun h => h) t hl]
    | _, .diatm y hy t, hl => by
        simp only [Term.lower, Term.mono]
        exact congrArg _ (Term.mono_lower (h.pushW y hl.1 hy) t hl.2)
end

theorem Rel.mono_lower {V₀ V : View} (h : V₀.Le V) :
    {n : ℕ} → (ρ : Rel σ V n) → (hl : Rel.Low V₀ ρ) → Rel.mono h (Rel.lower h ρ hl) = ρ
  | _, .R _, _ => rfl
  | _, .eval ρ t, hl => by
      simp only [Rel.lower, Rel.mono, Rel.mono_lower h ρ hl.1, Term.mono_lower h t hl.2]

/-- ⭐**Lowering, then weakening, is the identity.** -/
theorem WFF.mono_lower : {Γ₀ Γ : Ctx} → (h : Γ₀.Le Γ) → (φ : WFF σ Γ) → (hl : WFF.Low Γ₀ φ) →
    WFF.mono h (WFF.lower h φ hl) = φ
  | _, _, h, .atom ρ, hl => by simp only [WFF.lower, WFF.mono, Rel.mono_lower h.view ρ hl]
  | _, _, h, .eq t s, hl => by
      simp only [WFF.lower, WFF.mono, Term.mono_lower h.view t hl.1, Term.mono_lower h.view s hl.2]
  | _, _, _, .top, _ => rfl
  | _, _, _, .bot, _ => rfl
  | _, _, h, .and φ ψ, hl => by
      simp only [WFF.lower, WFF.mono, WFF.mono_lower h φ hl.1, WFF.mono_lower h ψ hl.2]
  | _, _, h, .or φ ψ, hl => by
      simp only [WFF.lower, WFF.mono, WFF.mono_lower h φ hl.1, WFF.mono_lower h ψ hl.2]
  | _, _, h, .imp φ ψ, hl => by
      simp only [WFF.lower, WFF.mono, WFF.mono_lower h φ hl.1, WFF.mono_lower h ψ hl.2]
  | _, _, h, .allAt i _ T φ, hl => by
      simp only [WFF.lower, WFF.mono, WFF.mono_lower (h.bindAt hl.1 T) φ hl.2]
  | _, _, h, .exAt i _ T φ, hl => by
      simp only [WFF.lower, WFF.mono, WFF.mono_lower (h.bindAt hl.1 T) φ hl.2]
  | _, _, h, .box φ, hl => by simp only [WFF.lower, WFF.mono, WFF.mono_lower h.push φ hl]
  | _, _, h, .optx y hy φ, hl => by
      simp only [WFF.lower, WFF.mono]
      exact congrArg _ (WFF.mono_lower (h.openW y hl.1 hy) φ hl.2)
  | _, _, h, .up hh φ, hl => by
      simp only [WFF.lower, WFF.mono]
      exact congrArg _ (WFF.mono_lower (h.down hl.1 hh) φ hl.2)

/-! ## When every address is there -/

/-- No `⇑`, and every binder here: nothing looks back past the formula's own world. -/
def WFF.UpFree {Γ : Ctx} : WFF σ Γ → Prop
  | .atom _ => True
  | .eq _ _ => True
  | .top => True
  | .bot => True
  | .and φ ψ => WFF.UpFree φ ∧ WFF.UpFree ψ
  | .or φ ψ => WFF.UpFree φ ∧ WFF.UpFree ψ
  | .imp φ ψ => WFF.UpFree φ ∧ WFF.UpFree ψ
  | .allAt i _ _ φ => i = 0 ∧ WFF.UpFree φ
  | .exAt i _ _ φ => i = 0 ∧ WFF.UpFree φ
  | .box φ => WFF.UpFree φ
  | .optx _ _ φ => WFF.UpFree φ
  | .up _ _ => False

/-- ⭐**A support relation** between a smaller view and a larger one: the addresses and witnesses at
    the focus are in the smaller tree, and the relation passes into every former's view. -/
structure LowSupp (P : View → View → Prop) : Prop where
  le : ∀ {V₀ V : View}, P V₀ V → V₀.Le V
  ty : ∀ {V₀ V : View}, P V₀ V → ∀ {v : VarSymb} {T : VarType}, V.Ty v T → V₀.Ty v T
  wit : ∀ {V₀ V : View}, P V₀ V → ∀ {y : VarSymb} {X : VarType}, V.Wit y X → V₀.Wit y X
  push : ∀ {V₀ V : View} (f : Bool), P V₀ V → P (V₀.push f) (V.push f)
  openW : ∀ {V₀ V : View} (y : VarSymb) (hy₀ : ∃ X, V₀.Wit y X) (hy : ∃ X, V.Wit y X),
    P V₀ V → P (V₀.openW y hy₀) (V.openW y hy)
  bind : ∀ {V₀ V : View} {d₀ d : ℕ}, d₀ = d → (hd₀ : V₀.tree.SlotsBelow d₀) →
    (hd : V.tree.SlotsBelow d) → (T : VarType) → P V₀ V → P (V₀.bind d₀ hd₀ T) (V.bind d hd T)

namespace LowSupp

variable {P : View → View → Prop}

theorem poss (S : LowSupp P) {V₀ V : View} (hP : P V₀ V) {y : VarSymb} (hy : ∃ X, V.Poss y X) :
    ∃ X, V₀.Poss y X :=
  hy.imp fun _ h => ⟨S.wit (S.push true hP) h.1, (S.le hP).new ▸ h.2⟩

mutual
  theorem func_low (S : LowSupp P) {V₀ V : View} (hP : P V₀ V) :
      {n : ℕ} → (f : Func σ V n) → Func.Low V₀ f
    | _, .F _ => trivial
    | _, .eval f t => ⟨func_low S hP f, term_low S hP t⟩

  /-- ⭐**Every term is supported.** -/
  theorem term_low (S : LowSupp P) {V₀ V : View} (hP : P V₀ V) :
      {T : VarType} → (t : Term σ V T) → Term.Low V₀ t
    | _, .var _ hv => (S.ty hP hv).2
    | _, .func f => func_low S hP f
    | _, .unit => trivial
    | _, .pair s t => ⟨term_low S hP s, term_low S hP t⟩
    | _, .boxtm t => term_low S (S.push true hP) t
    | _, .diatm y hy t =>
        ⟨S.poss hP hy, term_low S (S.openW y _ _ (S.push true hP)) t⟩
end

theorem rel_low (S : LowSupp P) {V₀ V : View} (hP : P V₀ V) :
    {n : ℕ} → (ρ : Rel σ V n) → Rel.Low V₀ ρ
  | _, .R _ => trivial
  | _, .eval ρ t => ⟨rel_low S hP ρ, term_low S hP t⟩

/-- ⭐**Every formula without `⇑` is supported**, at contexts related by a support relation, with
    the same slot counter and route. -/
theorem wff_low (S : LowSupp P) : ∀ {Γ₀ Γ : Ctx} (φ : WFF σ Γ), φ.UpFree →
    P Γ₀.toView Γ.toView → Γ₀.sd = Γ.sd → WFF.Low Γ₀ φ
  | _, _, .atom ρ, _, hP, _ => rel_low S hP ρ
  | _, _, .eq t s, _, hP, _ => ⟨term_low S hP t, term_low S hP s⟩
  | _, _, .top, _, _, _ => trivial
  | _, _, .bot, _, _, _ => trivial
  | _, _, .and φ ψ, hu, hP, hs => ⟨wff_low S φ hu.1 hP hs, wff_low S ψ hu.2 hP hs⟩
  | _, _, .or φ ψ, hu, hP, hs => ⟨wff_low S φ hu.1 hP hs, wff_low S ψ hu.2 hP hs⟩
  | _, _, .imp φ ψ, hu, hP, hs => ⟨wff_low S φ hu.1 hP hs, wff_low S ψ hu.2 hP hs⟩
  | Γ₀, Γ, .allAt 0 _ T φ, hu, hP, hs =>
      ⟨Nat.zero_le _, wff_low S φ hu.2 (S.bind hs Γ₀.slots Γ.slots T hP)
        (by rw [Ctx.sd_bindAt, Ctx.sd_bindAt, hs])⟩
  | _, _, .allAt (_ + 1) _ _ _, hu, _, _ => absurd hu.1 (Nat.succ_ne_zero _)
  | Γ₀, Γ, .exAt 0 _ T φ, hu, hP, hs =>
      ⟨Nat.zero_le _, wff_low S φ hu.2 (S.bind hs Γ₀.slots Γ.slots T hP)
        (by rw [Ctx.sd_bindAt, Ctx.sd_bindAt, hs])⟩
  | _, _, .exAt (_ + 1) _ _ _, hu, _, _ => absurd hu.1 (Nat.succ_ne_zero _)
  | _, _, .box φ, hu, hP, hs => wff_low S φ hu (S.push false hP) hs
  | _, _, .optx y hy φ, hu, hP, hs =>
      have hy₀ : ∃ X, _ := hy.imp fun _ h => S.wit hP h
      ⟨hy₀, wff_low S φ hu (S.openW y hy₀ hy hP) (by rw [Ctx.sd_openW, Ctx.sd_openW, hs])⟩
  | _, _, .up _ _, hu, _, _ => hu.elim

end LowSupp

/-! ## Cutting a tree down to the focus's ancestors (K, D, T, 4) -/

section path

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-- ⭐Without B and 5 **every move goes down**: from an ancestor, or from the place itself. -/
theorem Tree.Arrow.anc {L : Tree} {p q : Pos} (h : L.Arrow p q) : p <:+ q := by
  induction h with
  | up _ _ => exact List.suffix_cons _ _
  | refl _ _ => exact List.suffix_refl _
  | symm hB' _ _ _ => exact absurd hB' (by rw [hB]; decide)
  | trans _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | eucl h5' _ _ _ _ _ => exact absurd h5' (by rw [h5]; decide)

variable {L L₀ : Tree} {F : Pos} (hag : ∀ p, p <:+ F → L₀.at p = L.at p)
include hag

theorem Tree.Arrow.restrict {p q : Pos} (h : L.Arrow p q) (hq : q <:+ F) : L₀.Arrow p q := by
  induction h with
  | up hp hc =>
      exact .up (by rw [Tree.Has, hag _ ((List.suffix_cons _ _).trans hq)]; exact hp)
        (by rw [Tree.Has, hag _ hq]; exact hc)
  | refl hT hp => exact .refl hT (by rw [Tree.Has, hag _ hq]; exact hp)
  | symm hB' _ _ _ => exact absurd hB' (by rw [hB]; decide)
  | trans h4 a b iha ihb => exact .trans h4 (iha ((Tree.Arrow.anc hB h5 b).trans hq)) (ihb hq)
  | eucl h5' _ _ _ _ _ => exact absurd h5' (by rw [h5]; decide)

theorem Tree.entry_restrict {r : Root} (hr : r.pos <:+ F) : L₀.entry r = L.entry r := by
  obtain ⟨q, n | d⟩ := r <;> simp only [Tree.entry, hag q hr]

theorem Tree.opened_restrict {y : VarSymb} (hy : y.pos <:+ F) (h : L.Opened y) : L₀.Opened y := by
  rw [Tree.Opened, hag _ hy]; exact h

/-- ⭐**An address at an ancestor of `F` is in any tree that agrees with `L` there.** -/
theorem Tree.Ref.restrict : ∀ {v : VarSymb} {T : VarType}, v.pos <:+ F → L.Ref v T → L₀.Ref v T
  | .root _, _, hv, h => by
      unfold Tree.Ref
      rw [Tree.entry_restrict hB h5 hag hv]
      exact h.imp id fun h => ⟨h.1, Tree.opened_restrict hB h5 hag hv h.2⟩
  | .step _ .fst, _, hv, h => h.imp fun _ h => Tree.Ref.restrict hv h
  | .step _ .snd, _, hv, h => h.imp fun _ h => Tree.Ref.restrict hv h
  | .step _ (.box _), _, hv, h =>
      ⟨Tree.Ref.restrict ((Tree.Arrow.anc hB h5 h.2).trans hv) h.1,
        Tree.Arrow.restrict hB h5 hag h.2 hv⟩
  | .step _ (.dia _), _, hv, h =>
      ⟨Tree.Ref.restrict ((Tree.Arrow.anc hB h5 h.2.1).trans hv) h.1,
        Tree.Arrow.restrict hB h5 hag h.2.1 hv, Tree.opened_restrict hB h5 hag hv h.2.2⟩

theorem Tree.Wit.restrict : ∀ {y : VarSymb} {X : VarType}, y.pos <:+ F → L.Wit y X → L₀.Wit y X
  | .root _, _, hy, h => by
      change L₀.entry _ = _; rw [Tree.entry_restrict hB h5 hag hy]; exact h
  | .step _ (.dia _), _, hy, h =>
      ⟨Tree.Ref.restrict hB h5 hag ((Tree.Arrow.anc hB h5 h.2).trans hy) h.1,
        Tree.Arrow.restrict hB h5 hag h.2 hy⟩
  | .step _ .fst, _, _, h => h.elim
  | .step _ .snd, _, _, h => h.elim
  | .step _ (.box _), _, _, h => h.elim

end path

/-- ⭐**A smaller view that agrees with the larger one on the focus's ancestors.** -/
def PathAgree (V₀ V : View) : Prop :=
  V₀.Le V ∧ ∀ p, p <:+ V.focus → V₀.tree.at p = V.tree.at p

theorem PathAgree.modify {V₀ V : View} (h : PathAgree V₀ V) (f : Layer → Layer) :
    ∀ p, p <:+ V.focus → (V₀.tree.modify f V₀.focus).at p = (V.tree.modify f V.focus).at p :=
  fun p hp => by
    rw [Tree.at_modify, Tree.at_modify, h.1.focus, h.2 _ hp, h.2 _ (List.suffix_refl _)]

/-- ⭐⭐**Without B and 5, agreeing on the focus's ancestors is a support relation**: every formula
    without `⇑` lowers to a tree cut down to the focus's ancestors. -/
theorem pathSupp (hB : ModalSys.B = false) (h5 : ModalSys.Five = false) : LowSupp PathAgree where
  le h := h.1
  ty h _ _ hv := ⟨hv.1.trans h.1.focus.symm,
    Tree.Ref.restrict hB h5 h.2 (by rw [hv.1]) hv.2⟩
  wit h _ _ hy := ⟨hy.1.trans h.1.focus.symm,
    Tree.Wit.restrict hB h5 h.2 (by rw [hy.1]) hy.2⟩
  push := fun {V₀ V} f h => ⟨h.1.push fun h => h, fun p hp => by
    change Tree.at ((V₀.new, Layer.new f) :: V₀.tree) p = Tree.at ((V.new, Layer.new f) :: V.tree) p
    rw [h.1.new]
    simp only [Tree.at]
    split_ifs with e
    · rfl
    · exact h.2 p ((List.suffix_cons_iff.mp hp).resolve_left e)⟩
  openW y _ _ h := ⟨h.1.openW y _ _, h.modify (Layer.openF y)⟩
  bind := fun e _ _ T h => by
    subst e; exact ⟨h.1.bind rfl _ _ T, h.modify (Layer.bindF _ T)⟩

/-! ## Dropping an unused entry or opening at another place -/

/-- Types whose values stay where they are: no `□` or `◇` step leads out of them. -/
def VarType.Local : VarType → Prop
  | .Var => True
  | .VTypeOne => True
  | .VTypeProd A B => A.Local ∧ B.Local
  | .VTypeBox _ => False
  | .VTypeDia _ => False

/-- ⭐**`L` is `L₀` with entries and openings added at `p₀`**, of types whose values stay at `p₀`. -/
structure TreeDrop (p₀ : Pos) (L₀ L : Tree) : Prop where
  away : ∀ q, q ≠ p₀ → L₀.at q = L.at q
  layer : ∃ ℓ₀ ℓ, L₀.at p₀ = some ℓ₀ ∧ L.at p₀ = some ℓ ∧ ℓ.frozen = ℓ₀.frozen ∧
    ℓ.slots = ℓ₀.slots ∧
    (∃ es, ℓ.entries = ℓ₀.entries ++ es ∧ ∀ e ∈ es, ∃ T, e = .decl T ∧ T.Local) ∧
    (∃ ys, ℓ.opened = ℓ₀.opened ++ ys ∧ ∀ y ∈ ys, ∃ X, L₀.Wit y X ∧ X.Local)

namespace TreeDrop

variable {p₀ : Pos} {L₀ L : Tree}

theorem at_has (h : TreeDrop p₀ L₀ L) : L.Has p₀ := by
  obtain ⟨_, ℓ, _, hℓ, _⟩ := h.layer; exact ⟨ℓ, hℓ⟩

theorem sk (h : TreeDrop p₀ L₀ L) : L.Sk L₀ := by
  obtain ⟨ℓ₀, ℓ, h₀, h₁, hf, -⟩ := h.layer
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · by_cases e : q = p₀
    · subst e; exact ⟨ℓ₀, h₀⟩
    · rw [Tree.Has, h.away q e]; exact hq
  · by_cases e : q = p₀
    · subst e
      obtain ⟨ℓ', h', hf'⟩ := hq
      rw [h₁] at h'
      cases h'
      exact ⟨ℓ₀, h₀, hf ▸ hf'⟩
    · rw [Tree.Free, h.away q e]; exact hq

theorem entry (h : TreeDrop p₀ L₀ L) {r : Root} {e : Entry} (he : L.entry r = some e) :
    L₀.entry r = some e ∨ (r.pos = p₀ ∧ ∃ T, e = .decl T ∧ T.Local) := by
  by_cases hp : r.pos = p₀
  · obtain ⟨q, n | d⟩ := r <;> change q = p₀ at hp <;> subst hp
    · obtain ⟨ℓ₀, ℓ, h₀, h₁, -, -, ⟨es, hes, hl⟩, -⟩ := h.layer
      simp only [Tree.entry, h₁, Option.bind_some, hes] at he
      rcases hn : ℓ₀.entries[n]? with _ | x
      · rw [List.getElem?_append_right (List.getElem?_eq_none_iff.mp hn)] at he
        exact .inr ⟨rfl, hl _ (List.mem_of_getElem? he)⟩
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1] at he
        left
        simp only [Tree.entry, h₀, Option.bind_some]
        exact hn.trans (hn.symm.trans he)
    · obtain ⟨ℓ₀, ℓ, h₀, h₁, -, hs, -⟩ := h.layer
      simp only [Tree.entry, h₀, h₁, Option.bind_some, hs] at he ⊢
      exact .inl he
  · left
    obtain ⟨q, n | d⟩ := r <;> simp only [Tree.entry, h.away q hp] at he ⊢ <;> exact he

theorem opened (h : TreeDrop p₀ L₀ L) {y : VarSymb} (hy : L.Opened y) :
    L₀.Opened y ∨ (y.pos = p₀ ∧ ∃ X, L₀.Wit y X ∧ X.Local) := by
  by_cases hp : y.pos = p₀
  · obtain ⟨ℓ₀, ℓ, h₀, h₁, -, -, -, ⟨ys, hys, hl⟩⟩ := h.layer
    obtain ⟨ℓ', h', hm⟩ := hy
    rw [hp, h₁] at h'
    cases h'
    rw [hys] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact .inl ⟨ℓ₀, hp ▸ h₀, hm⟩
    · exact .inr ⟨hp, hl y hm⟩
  · exact .inl (by rw [Tree.Opened, h.away _ hp]; exact hy)

/-- ⭐**An address of the larger tree is one of the smaller tree, or of a local type at `p₀`.** -/
theorem ref (h : TreeDrop p₀ L₀ L) : ∀ {v : VarSymb} {T : VarType}, L.Ref v T →
    L₀.Ref v T ∨ (v.pos = p₀ ∧ T.Local)
  | .root _, _, .inl hd => (h.entry hd).imp .inl fun ⟨hp, _, e, hl⟩ => by cases e; exact ⟨hp, hl⟩
  | .root _, _, .inr ⟨hw, ho⟩ => by
      rcases h.entry hw with hw₀ | ⟨_, _, e, _⟩
      · rcases h.opened ho with ho₀ | ⟨hp, X, hX, hl⟩
        · exact .inl (.inr ⟨hw₀, ho₀⟩)
        · have : L₀.entry _ = some (.wit X) := hX
          rw [hw₀] at this
          cases this
          exact .inr ⟨hp, hl⟩
      · cases e
  | .step _ .fst, _, ⟨B, hv⟩ => (h.ref hv).imp (fun hv => ⟨B, hv⟩) fun ⟨hp, hl⟩ => ⟨hp, hl.1⟩
  | .step _ .snd, _, ⟨A, hv⟩ => (h.ref hv).imp (fun hv => ⟨A, hv⟩) fun ⟨hp, hl⟩ => ⟨hp, hl.2⟩
  | .step _ (.box _), _, ⟨hv, ha⟩ => by
      rcases h.ref hv with hv | ⟨_, hl⟩
      · exact .inl ⟨hv, h.sk.arrow ha⟩
      · exact hl.elim
  | .step _ (.dia _), _, ⟨hv, ha, ho⟩ => by
      rcases h.ref hv with hv | ⟨_, hl⟩
      · rcases h.opened ho with ho | ⟨hp, X, hX, hl⟩
        · exact .inl ⟨hv, h.sk.arrow ha, ho⟩
        · obtain rfl := VarType.VTypeDia.inj (Tree.Ref.unique hv hX.1)
          exact .inr ⟨hp, hl⟩
      · exact hl.elim

theorem wit (h : TreeDrop p₀ L₀ L) : ∀ {y : VarSymb} {X : VarType}, L.Wit y X → L₀.Wit y X
  | .root _, _, hy => by
      rcases h.entry hy with hy | ⟨_, _, e, _⟩
      · exact hy
      · cases e
  | .step _ (.dia _), _, ⟨hv, ha⟩ => by
      rcases h.ref hv with hv | ⟨_, hl⟩
      · exact ⟨hv, h.sk.arrow ha⟩
      · exact hl.elim
  | .step _ .fst, _, hy => hy.elim
  | .step _ .snd, _, hy => hy.elim
  | .step _ (.box _), _, hy => hy.elim

/-- The change kept, when both trees grow a new branch elsewhere. -/
theorem add (h : TreeDrop p₀ L₀ L) {q : Pos} (hq : q ≠ p₀) (hn : ¬ L₀.Has q) (f : Bool) :
    TreeDrop p₀ (L₀.add q f) (L.add q f) := by
  obtain ⟨ℓ₀, ℓ, h₀, h₁, hf, hs, he, ⟨ys, hys, hl⟩⟩ := h.layer
  refine ⟨fun r hr => ?_, ⟨ℓ₀, ℓ, ?_, ?_, hf, hs, he, ys, hys, fun y hy => ?_⟩⟩
  · simp only [Tree.add, Tree.at]; split_ifs <;> [rfl; exact h.away r hr]
  · simp only [Tree.add, Tree.at, if_neg hq.symm]; exact h₀
  · simp only [Tree.add, Tree.at, if_neg hq.symm]; exact h₁
  · obtain ⟨X, hX, hXl⟩ := hl y hy
    exact ⟨X, (Tree.le_add hn f).wit hX, hXl⟩

/-- The change kept, when both trees grow the same layer elsewhere. -/
theorem modify (h : TreeDrop p₀ L₀ L) {q : Pos} (hq : q ≠ p₀) {f : Layer → Layer}
    (hle : ∀ ℓ, L₀.at q = some ℓ → ℓ.Le (f ℓ)) : TreeDrop p₀ (L₀.modify f q) (L.modify f q) := by
  obtain ⟨ℓ₀, ℓ, h₀, h₁, hf, hs, he, ⟨ys, hys, hl⟩⟩ := h.layer
  refine ⟨fun r hr => ?_, ⟨ℓ₀, ℓ, ?_, ?_, hf, hs, he, ys, hys, fun y hy => ?_⟩⟩
  · rw [Tree.at_modify, Tree.at_modify, h.away q hq, h.away r hr]
  · rw [Tree.at_modify, if_neg hq.symm]; exact h₀
  · rw [Tree.at_modify, if_neg hq.symm]; exact h₁
  · obtain ⟨X, hX, hXl⟩ := hl y hy
    exact ⟨X, (Tree.le_modify hle).wit hX, hXl⟩

end TreeDrop

/-- ⭐**A smaller view that is the larger one without entries or openings added elsewhere.** -/
def DropAgree (p₀ : Pos) (V₀ V : View) : Prop :=
  V₀.Le V ∧ V.focus ≠ p₀ ∧ TreeDrop p₀ V₀.tree V.tree

/-- ⭐⭐**Dropping entries and openings of local types at another place is a support relation**:
    every formula without `⇑` away from `p₀` lowers to the tree without them. -/
theorem dropSupp (p₀ : Pos) : LowSupp (DropAgree p₀) where
  le h := h.1
  ty h _ _ hv := ⟨hv.1.trans h.1.focus.symm,
    (h.2.2.ref hv.2).resolve_right fun ⟨hp, _⟩ => h.2.1 (hv.1.symm.trans hp)⟩
  wit h _ _ hy := ⟨hy.1.trans h.1.focus.symm, h.2.2.wit hy.2⟩
  push := fun {V₀ V} f h => by
    refine ⟨h.1.push fun h => h, (V.ne_new h.2.2.at_has).symm, ?_⟩
    change TreeDrop p₀ (V₀.tree.add V₀.new f) (V.tree.add V.new f)
    rw [h.1.new]
    exact h.2.2.add (V.ne_new h.2.2.at_has).symm (h.1.new ▸ V₀.not_has_new) f
  openW := fun {V₀ V} y _ _ h => by
    refine ⟨h.1.openW y _ _, h.2.1, ?_⟩
    change TreeDrop p₀ (V₀.tree.modify _ V₀.focus) (V.tree.modify _ V.focus)
    rw [h.1.focus]
    exact h.2.2.modify h.2.1 fun ℓ _ => ℓ.le_openF y
  bind := fun {V₀ V _ _} e hd₀ _ T h => by
    subst e
    refine ⟨h.1.bind rfl _ _ T, h.2.1, ?_⟩
    change TreeDrop p₀ (V₀.tree.modify _ V₀.focus) (V.tree.modify _ V.focus)
    rw [h.1.focus]
    exact h.2.2.modify h.2.1 fun ℓ hℓ => Layer.le_bindF (hd₀ _ ℓ (h.1.focus ▸ hℓ)) T

/-! ## A place of the tree, with no route and a given branch counter -/

/-- ⭐**The place `q` of `C`'s tree**, with no route and the branch counter `b` (at least the
    tree's): where an interpolant's pieces live.  Hypotheses only need to be on the tree (`In`),
    which ignores the counter. -/
def Ctx.place (C : Ctx) (q : Pos) (hq : C.tree.Has q) (b : ℕ) (hb : C.bd ≤ b) : Ctx where
  tree := C.tree
  bd := b
  focus := q
  good := ⟨fun p hp d hd => Nat.lt_of_lt_of_le (C.good.boxes p hp d hd) hb, C.good.opened⟩
  here := hq
  past := []
  walk := trivial
  thawed := C.thawed

/-- A place of a smaller tree, included in the same place of a larger one. -/
theorem Ctx.place_le {C C₁ : Ctx} (hL : C.tree.Le C₁.tree) (hsd : C.sd = C₁.sd) {q : Pos}
    (hq : C.tree.Has q) (hq₁ : C₁.tree.Has q) {b : ℕ} (hb : C.bd ≤ b) (hb₁ : C₁.bd ≤ b) :
    (C.place q hq b hb).Le (C₁.place q hq₁ b hb₁) :=
  ⟨⟨hL, rfl, rfl⟩, hsd, List.prefix_refl _⟩

/-- ⭐**A piece lowered to a smaller tree that agrees on its place's ancestors** (K, D, T, 4). -/
def WFF.lowerPath (hB : ModalSys.B = false) (h5 : ModalSys.Five = false) {C C₁ : Ctx}
    (hL : C.tree.Le C₁.tree) (hsd : C.sd = C₁.sd) {q : Pos} (hq : C.tree.Has q)
    (hq₁ : C₁.tree.Has q) {b : ℕ} (hb : C.bd ≤ b) (hb₁ : C₁.bd ≤ b)
    (hag : ∀ p, p <:+ q → C.tree.at p = C₁.tree.at p) (φ : WFF σ (C₁.place q hq₁ b hb₁))
    (hu : φ.UpFree) : WFF σ (C.place q hq b hb) :=
  WFF.lower (Ctx.place_le hL hsd hq hq₁ hb hb₁) φ
    ((pathSupp hB h5).wff_low φ hu ⟨(Ctx.place_le hL hsd hq hq₁ hb hb₁).view, hag⟩ hsd)

theorem WFF.mono_lowerPath (hB : ModalSys.B = false) (h5 : ModalSys.Five = false) {C C₁ : Ctx}
    (hL : C.tree.Le C₁.tree) (hsd : C.sd = C₁.sd) {q : Pos} (hq : C.tree.Has q)
    (hq₁ : C₁.tree.Has q) {b : ℕ} (hb : C.bd ≤ b) (hb₁ : C₁.bd ≤ b)
    (hag : ∀ p, p <:+ q → C.tree.at p = C₁.tree.at p) (φ : WFF σ (C₁.place q hq₁ b hb₁))
    (hu : φ.UpFree) :
    (WFF.lowerPath hB h5 hL hsd hq hq₁ hb hb₁ hag φ hu).mono
      (Ctx.place_le hL hsd hq hq₁ hb hb₁) = φ :=
  WFF.mono_lower _ φ _

/-- ⭐**A piece lowered to a tree without entries and openings added at another place.** -/
def WFF.lowerDrop {C C₁ : Ctx} (hL : C.tree.Le C₁.tree) (hsd : C.sd = C₁.sd) {p₀ q : Pos}
    (hq : C.tree.Has q) (hq₁ : C₁.tree.Has q) {b : ℕ} (hb : C.bd ≤ b) (hb₁ : C₁.bd ≤ b)
    (hne : q ≠ p₀) (hd : TreeDrop p₀ C.tree C₁.tree) (φ : WFF σ (C₁.place q hq₁ b hb₁))
    (hu : φ.UpFree) : WFF σ (C.place q hq b hb) :=
  WFF.lower (Ctx.place_le hL hsd hq hq₁ hb hb₁) φ
    ((dropSupp p₀).wff_low φ hu ⟨(Ctx.place_le hL hsd hq hq₁ hb hb₁).view, hne, hd⟩ hsd)

theorem WFF.mono_lowerDrop {C C₁ : Ctx} (hL : C.tree.Le C₁.tree) (hsd : C.sd = C₁.sd)
    {p₀ q : Pos} (hq : C.tree.Has q) (hq₁ : C₁.tree.Has q) {b : ℕ} (hb : C.bd ≤ b)
    (hb₁ : C₁.bd ≤ b) (hne : q ≠ p₀) (hd : TreeDrop p₀ C.tree C₁.tree)
    (φ : WFF σ (C₁.place q hq₁ b hb₁)) (hu : φ.UpFree) :
    (WFF.lowerDrop hL hsd hq hq₁ hb hb₁ hne hd φ hu).mono
      (Ctx.place_le hL hsd hq hq₁ hb hb₁) = φ :=
  WFF.mono_lower _ φ _

end V13
