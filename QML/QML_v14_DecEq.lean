import QML.QML_v14_Proof

/-!
# QML v14 — decidable equality of syntax

Constructive cut elimination (`docs/v14-plan.md` §8 item 9) compares hypotheses: is the last
rule's principal hypothesis the cut hypothesis.  Here equality of hypotheses (`Hyp σ`, a context
and a formula there) is decided computably, from the signature's decidable equality of symbols.

As `QML_v14_Countable`'s codes, but with the data itself at the leaves (`Leaf`: numbers, symbols,
positions, addresses, types) in place of `natCode`'s numbers (`Classical.choose`): terms and
formulas are encoded into trees (`DCode`) that forget the contexts, injectively at each context
(across types for terms, `HEq`); a tree's equality is decided by derivation.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys]

/-! ## Views and contexts -/

instance : DecidableEq View := fun V V' =>
  decidable_of_iff ((V.tree, V.bd, V.focus) = (V'.tree, V'.bd, V'.focus)) <| by
    obtain ⟨L, b, f, _, _⟩ := V
    obtain ⟨L', b', f', _, _⟩ := V'
    constructor
    · intro h
      cases h
      rfl
    · intro h
      cases h
      rfl

instance : DecidableEq Ctx := fun Γ Γ' =>
  decidable_of_iff (Γ.toView = Γ'.toView) <| by
    obtain ⟨V, _⟩ := Γ
    obtain ⟨V', _⟩ := Γ'
    constructor
    · intro h
      cases h
      rfl
    · intro h
      cases h
      rfl

/-! ## Codes -/

/-- The data at a code's leaves. -/
inductive Leaf (σ : Signature) where
  | nat (n : ℕ)
  | func (f : σ.FuncSyms)
  | rel (r : σ.RelSyms)
  | pos (p : Pos)
  | addr (a : Addr)
  | ty (T : Ty)
deriving DecidableEq

/-- Codes: binary trees with natural-number tags and data at the leaves. -/
inductive DCode (σ : Signature) where
  | leaf (l : Leaf σ)
  | node (tag : ℕ) (a b : DCode σ)
deriving DecidableEq

section Terms

variable {σ : Signature}

/-- The empty leaf. -/
abbrev DCode.nil : DCode σ := .leaf (.nat 0)

mutual
  /-- A function application's code. -/
  def Func.dcode : {V : View} → {n : ℕ} → Func σ V n → DCode σ
    | _, _, .F f => .node 0 (.leaf (.func f.1)) .nil
    | _, _, .eval g t => .node 1 (Func.dcode g) (Term.dcode t)

  /-- A term's code. -/
  def Term.dcode : {V : View} → {T : Ty} → Term σ V T → DCode σ
    | _, _, .var v _ => .node 2 (.leaf (.addr v)) .nil
    | _, _, .func f => .node 3 (Func.dcode f) .nil
    | _, _, .unit => .node 4 .nil .nil
    | _, _, .pair s t => .node 5 (Term.dcode s) (Term.dcode t)
    | _, _, .nutm t => .node 6 (Term.dcode t) .nil
    | _, _, .atm t _ u => .node 7 (.leaf (.pos t)) (Term.dcode u)
    | _, _, .diatm x _ _ u => .node 8 (.leaf (.addr x)) (Term.dcode u)
end

mutual
  theorem Func.dcode_inj : {V : View} → {n n' : ℕ} → (f : Func σ V n) → (g : Func σ V n') →
      f.dcode = g.dcode → n = n' ∧ HEq f g
    | _, _, _, .F ⟨f, hf⟩, .F ⟨g, hg⟩, h => by
        simp only [Func.dcode, DCode.node.injEq, DCode.leaf.injEq, Leaf.func.injEq, and_true,
          true_and] at h
        subst h hf hg
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .F _, .eval _ _, h => by simp [Func.dcode] at h
    | _, _, _, .eval _ _, .F _, h => by simp [Func.dcode] at h
    | _, _, _, .eval g t, .eval g' t', h => by
        simp only [Func.dcode, DCode.node.injEq, true_and] at h
        obtain ⟨e₁, h₁⟩ := Func.dcode_inj g g' h.1
        obtain ⟨-, h₂⟩ := Term.dcode_inj t t' h.2
        cases Nat.succ.inj e₁
        cases eq_of_heq h₁
        cases eq_of_heq h₂
        exact ⟨rfl, HEq.rfl⟩

  theorem Term.dcode_inj : {V : View} → {T T' : Ty} → (t : Term σ V T) → (s : Term σ V T') →
      t.dcode = s.dcode → T = T' ∧ HEq t s
    | _, _, _, .var v _, .var v' _, h => by
        simp only [Term.dcode, DCode.node.injEq, DCode.leaf.injEq, Leaf.addr.injEq, and_true,
          true_and] at h
        subst h
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .func f, .func f', h => by
        simp only [Term.dcode, DCode.node.injEq, and_true, true_and] at h
        cases eq_of_heq (Func.dcode_inj f f' h).2
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .unit, .unit, _ => ⟨rfl, HEq.rfl⟩
    | _, _, _, .pair s t, .pair s' t', h => by
        simp only [Term.dcode, DCode.node.injEq, true_and] at h
        obtain ⟨e₁, h₁⟩ := Term.dcode_inj s s' h.1
        obtain ⟨e₂, h₂⟩ := Term.dcode_inj t t' h.2
        subst e₁ e₂
        cases eq_of_heq h₁
        cases eq_of_heq h₂
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .nutm t, .nutm t', h => by
        simp only [Term.dcode, DCode.node.injEq, and_true, true_and] at h
        obtain ⟨e, h₁⟩ := Term.dcode_inj t t' h
        subst e
        cases eq_of_heq h₁
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .atm t _ u, .atm t' _ u', h => by
        simp only [Term.dcode, DCode.node.injEq, DCode.leaf.injEq, Leaf.pos.injEq,
          true_and] at h
        cases h.1
        obtain ⟨e, h₁⟩ := Term.dcode_inj u u' h.2
        subst e
        cases eq_of_heq h₁
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .diatm x _ _ u, .diatm x' _ _ u', h => by
        simp only [Term.dcode, DCode.node.injEq, DCode.leaf.injEq, Leaf.addr.injEq,
          true_and] at h
        cases h.1
        obtain ⟨e, h₁⟩ := Term.dcode_inj u u' h.2
        subst e
        cases eq_of_heq h₁
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .var _ _, .func _, h
    | _, _, _, .var _ _, .unit, h
    | _, _, _, .var _ _, .pair _ _, h
    | _, _, _, .var _ _, .nutm _, h
    | _, _, _, .var _ _, .atm _ _ _, h
    | _, _, _, .var _ _, .diatm _ _ _ _, h
    | _, _, _, .func _, .var _ _, h
    | _, _, _, .func _, .unit, h
    | _, _, _, .func _, .pair _ _, h
    | _, _, _, .func _, .nutm _, h
    | _, _, _, .func _, .atm _ _ _, h
    | _, _, _, .func _, .diatm _ _ _ _, h
    | _, _, _, .unit, .var _ _, h
    | _, _, _, .unit, .func _, h
    | _, _, _, .unit, .pair _ _, h
    | _, _, _, .unit, .nutm _, h
    | _, _, _, .unit, .atm _ _ _, h
    | _, _, _, .unit, .diatm _ _ _ _, h
    | _, _, _, .pair _ _, .var _ _, h
    | _, _, _, .pair _ _, .func _, h
    | _, _, _, .pair _ _, .unit, h
    | _, _, _, .pair _ _, .nutm _, h
    | _, _, _, .pair _ _, .atm _ _ _, h
    | _, _, _, .pair _ _, .diatm _ _ _ _, h
    | _, _, _, .nutm _, .var _ _, h
    | _, _, _, .nutm _, .func _, h
    | _, _, _, .nutm _, .unit, h
    | _, _, _, .nutm _, .pair _ _, h
    | _, _, _, .nutm _, .atm _ _ _, h
    | _, _, _, .nutm _, .diatm _ _ _ _, h
    | _, _, _, .atm _ _ _, .var _ _, h
    | _, _, _, .atm _ _ _, .func _, h
    | _, _, _, .atm _ _ _, .unit, h
    | _, _, _, .atm _ _ _, .pair _ _, h
    | _, _, _, .atm _ _ _, .nutm _, h
    | _, _, _, .atm _ _ _, .diatm _ _ _ _, h
    | _, _, _, .diatm _ _ _ _, .var _ _, h
    | _, _, _, .diatm _ _ _ _, .func _, h
    | _, _, _, .diatm _ _ _ _, .unit, h
    | _, _, _, .diatm _ _ _ _, .pair _ _, h
    | _, _, _, .diatm _ _ _ _, .nutm _, h
    | _, _, _, .diatm _ _ _ _, .atm _ _ _, h => by simp [Term.dcode] at h
end

/-- ⭐**Terms have decidable equality**, computably. -/
instance (V : View) (T : Ty) : DecidableEq (Term σ V T) := fun t s =>
  decidable_of_iff (t.dcode = s.dcode)
    ⟨fun h => eq_of_heq (Term.dcode_inj t s h).2, fun h => h ▸ rfl⟩

end Terms

section Formulas

variable {σ : Signature}

/-- A relation application's code. -/
def Rel.dcode : {V : View} → {n : ℕ} → Rel σ V n → DCode σ
  | _, _, .R r => .node 9 (.leaf (.rel r.1)) .nil
  | _, _, .eval ρ t => .node 10 (Rel.dcode ρ) (Term.dcode t)

/-- A formula's code. -/
def WFF.dcode : {Γ : Ctx} → WFF σ Γ → DCode σ
  | _, .atom ρ => .node 11 (Rel.dcode ρ) .nil
  | _, .eq t s => .node 12 (Term.dcode t) (Term.dcode s)
  | _, .top => .node 13 .nil .nil
  | _, .bot => .node 14 .nil .nil
  | _, .and φ ψ => .node 15 (WFF.dcode φ) (WFF.dcode ψ)
  | _, .or φ ψ => .node 16 (WFF.dcode φ) (WFF.dcode ψ)
  | _, .imp φ ψ => .node 17 (WFF.dcode φ) (WFF.dcode ψ)
  | _, .all T _ φ => .node 18 (.leaf (.ty T)) (WFF.dcode φ)
  | _, .ex T _ φ => .node 19 (.leaf (.ty T)) (WFF.dcode φ)
  | _, .nu m _ φ => .node 20 (.leaf (.pos m)) (WFF.dcode φ)
  | _, .goto t _ φ => .node 21 (.leaf (.pos t)) (WFF.dcode φ)
  | _, .opn y _ φ => .node 22 (.leaf (.addr y)) (WFF.dcode φ)

theorem Rel.dcode_inj : {V : View} → {n : ℕ} → (ρ ρ' : Rel σ V n) → ρ.dcode = ρ'.dcode →
    ρ = ρ'
  | _, _, .R ⟨r, hr⟩, .R ⟨r', hr'⟩, h => by
      simp only [Rel.dcode, DCode.node.injEq, DCode.leaf.injEq, Leaf.rel.injEq, and_true,
        true_and] at h
      subst h
      rfl
  | _, _, .R _, .eval _ _, h => by simp [Rel.dcode] at h
  | _, _, .eval _ _, .R _, h => by simp [Rel.dcode] at h
  | _, _, .eval ρ t, .eval ρ' t', h => by
      simp only [Rel.dcode, DCode.node.injEq, true_and] at h
      rw [Rel.dcode_inj ρ ρ' h.1, eq_of_heq (Term.dcode_inj t t' h.2).2]

theorem WFF.dcode_inj {Γ : Ctx} (φ ψ : WFF σ Γ) (h : φ.dcode = ψ.dcode) : φ = ψ := by
  induction φ with
  | atom ρ =>
      cases ψ <;> simp only [WFF.dcode, DCode.node.injEq, Nat.reduceEqDiff, false_and, true_and,
        and_true] at h
      rw [Rel.dcode_inj _ _ h]
  | eq t s =>
      cases ψ <;> simp only [WFF.dcode, DCode.node.injEq, Nat.reduceEqDiff, false_and,
        true_and] at h
      rw [eq_of_heq (Term.dcode_inj _ _ h.1).2, eq_of_heq (Term.dcode_inj _ _ h.2).2]
  | top => cases ψ <;> simp_all [WFF.dcode]
  | bot => cases ψ <;> simp_all [WFF.dcode]
  | and φ₁ φ₂ ih₁ ih₂ =>
      cases ψ <;> simp only [WFF.dcode, DCode.node.injEq, Nat.reduceEqDiff, false_and,
        true_and] at h
      rw [ih₁ _ h.1, ih₂ _ h.2]
  | or φ₁ φ₂ ih₁ ih₂ =>
      cases ψ <;> simp only [WFF.dcode, DCode.node.injEq, Nat.reduceEqDiff, false_and,
        true_and] at h
      rw [ih₁ _ h.1, ih₂ _ h.2]
  | imp φ₁ φ₂ ih₁ ih₂ =>
      cases ψ <;> simp only [WFF.dcode, DCode.node.injEq, Nat.reduceEqDiff, false_and,
        true_and] at h
      rw [ih₁ _ h.1, ih₂ _ h.2]
  | all T hT φ ih =>
      cases ψ <;> simp only [WFF.dcode, DCode.node.injEq, DCode.leaf.injEq, Leaf.ty.injEq,
        Nat.reduceEqDiff, false_and, true_and] at h
      cases h.1
      rw [ih _ h.2]
  | ex T hT φ ih =>
      cases ψ <;> simp only [WFF.dcode, DCode.node.injEq, DCode.leaf.injEq, Leaf.ty.injEq,
        Nat.reduceEqDiff, false_and, true_and] at h
      cases h.1
      rw [ih _ h.2]
  | nu m hm φ ih =>
      cases ψ <;> simp only [WFF.dcode, DCode.node.injEq, DCode.leaf.injEq, Leaf.pos.injEq,
        Nat.reduceEqDiff, false_and, true_and] at h
      cases h.1
      rw [ih _ h.2]
  | goto t ha φ ih =>
      cases ψ <;> simp only [WFF.dcode, DCode.node.injEq, DCode.leaf.injEq, Leaf.pos.injEq,
        Nat.reduceEqDiff, false_and, true_and] at h
      cases h.1
      rw [ih _ h.2]
  | opn y hy φ ih =>
      cases ψ <;> simp only [WFF.dcode, DCode.node.injEq, DCode.leaf.injEq, Leaf.addr.injEq,
        Nat.reduceEqDiff, false_and, true_and] at h
      cases h.1
      rw [ih _ h.2]

/-- ⭐**Formulas have decidable equality**, computably. -/
instance (Γ : Ctx) : DecidableEq (WFF σ Γ) := fun φ ψ =>
  decidable_of_iff (φ.dcode = ψ.dcode) ⟨WFF.dcode_inj φ ψ, fun h => h ▸ rfl⟩

/-- ⭐⭐**Hypotheses have decidable equality**, computably. -/
instance : DecidableEq (Hyp σ) := inferInstanceAs (DecidableEq (Σ Γ : Ctx, WFF σ Γ))

end Formulas

/-! ## Images given -/

/-! ## Lists, deciding equality -/

/-- A place of a member of a list, found (deciding equality). -/
def List.indexD {α : Type*} [DecidableEq α] :
    ∀ (L : List α) (x : α), x ∈ L → {i : ℕ // L[i]? = some x}
  | y :: L, x, h =>
    if e : x = y then ⟨0, by rw [e]; rfl⟩ else
      let i := List.indexD L x ((List.mem_cons.mp h).resolve_left e)
      ⟨i.1 + 1, i.2⟩

/-- A member of a mapped list, its preimage found (deciding equality of the images). -/
def List.memMapD {α β : Type*} [DecidableEq β] (g : α → β) :
    ∀ (L : List α) {x : β}, x ∈ L.map g → {y : α // y ∈ L ∧ g y = x}
  | a :: L, x, h =>
    if e : g a = x then ⟨a, List.mem_cons_self, e⟩ else
      let z := List.memMapD g L ((List.mem_cons.mp h).resolve_left fun e' => e e'.symm)
      ⟨z.1, List.mem_cons_of_mem _ z.2.1, z.2.2⟩

section Images

variable {σ : Signature}

/-- ⭐**Images given**: every hypothesis of `H` with an image in `H'` under `R`, as data.  The
    tools on derivations (maps of trees, substitutions) are algorithms over these; their
    relational forms, `∀ x ∈ H, ∃ x' ∈ H', R x x'`, give them inside proofs
    (`Hyps.ImgD.nonempty`). -/
def Hyps.ImgD (R : Hyp σ → Hyp σ → Prop) (H H' : List (Hyp σ)) : Type :=
  ∀ x, x ∈ H → {x' : Hyp σ // x' ∈ H' ∧ R x x'}

namespace Hyps.ImgD

variable {R R' : Hyp σ → Hyp σ → Prop} {H H' : List (Hyp σ)}

/-- A new hypothesis and its image, deciding equality of hypotheses. -/
def cons {x x' : Hyp σ} (hx : R x x') (h : Hyps.ImgD R H H') :
    Hyps.ImgD R (x :: H) (x' :: H') := fun y hy =>
  if e : y = x then ⟨x', List.mem_cons_self, by rw [e]; exact hx⟩ else
    let z := h y ((List.mem_cons.mp hy).resolve_left e)
    ⟨z.1, List.mem_cons_of_mem _ z.2.1, z.2.2⟩

/-- A new hypothesis whose image is there already: the image list stays (contraction). -/
def consIn {x x' : Hyp σ} (hx : R x x') (hm : x' ∈ H') (h : Hyps.ImgD R H H') :
    Hyps.ImgD R (x :: H) H' := fun y hy =>
  if e : y = x then ⟨x', hm, by rw [e]; exact hx⟩ else
    h y ((List.mem_cons.mp hy).resolve_left e)

def cons₂ {x x' z z' : Hyp σ} (hx : R x x') (hz : R z z') (h : Hyps.ImgD R H H') :
    Hyps.ImgD R (x :: z :: H) (x' :: z' :: H') :=
  cons hx (cons hz h)

/-- Images along a weaker relation. -/
def mono (h : Hyps.ImgD R H H') (f : ∀ x x', x ∈ H → R x x' → R' x x') : Hyps.ImgD R' H H' :=
  fun x hx =>
    let z := h x hx
    ⟨z.1, z.2.1, f x z.1 hx z.2.2⟩

/-- Images into a larger list. -/
def sub {H'' : List (Hyp σ)} (h : Hyps.ImgD R H H') (s : H' ⊆ H'') : Hyps.ImgD R H H'' :=
  fun x hx => let z := h x hx; ⟨z.1, s z.2.1, z.2.2⟩

/-- ⭐**Images that exist can be given**, inside a proof: by induction on the list. -/
theorem nonempty : ∀ {H : List (Hyp σ)}, (∀ x ∈ H, ∃ x' ∈ H', R x x') →
    Nonempty (Hyps.ImgD R H H')
  | [], _ => ⟨fun _ h => nomatch h⟩
  | x :: H, h => by
      obtain ⟨x', hx', hm⟩ := h x List.mem_cons_self
      obtain ⟨r⟩ := nonempty (H := H) fun y hy => h y (List.mem_cons_of_mem _ hy)
      exact ⟨fun y hy => if e : y = x then ⟨x', hx', by rw [e]; exact hm⟩ else
        r y ((List.mem_cons.mp hy).resolve_left e)⟩

end Hyps.ImgD

end Images

end V14
