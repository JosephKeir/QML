import QML.QML_v12m_OBEdgeTr

/-!
# QML v12m — reading an edge's formula in the parent's view

D-b′ piece 3 (docs §12.101 3, §12.102).  (Refl) asks that every finite part of an edge's theory be
possible at the parent.  That needs the edge's language read in the parent's `□` view:
⭐`edgeKap`, a substitution from `(ctxOfE l).withHome H` (the child `l` with the parent `H` as
home) into `H.boxIn` with one fresh root `c` holding a tuple of the child's roots (`etup`).
* A child root the edge **pulls back** (`pd`, a term of the parent's view: a realised parent
  root's items, B's `tup`) goes to that term.  Commitments cannot be equalities, since `≡` is not
  available at `◇`-types (§12.102).
* Every other child root goes to its component of `c` (`epath`), to be closed by `∃`.
* A child witness root goes to a witness of the parent's view (`pw`) or, if it has none, is
  absent (`WitE.absent`; there are no quantifiers over witnesses, §12.73).
* The home is the parent's on both sides, so the substitution keeps it (the identity's stack).

It is built one entry at a time, as BFlat's flattening is: `Subst.set` at a declared root,
`Subst.setW` at a witness root, with their coherence lemmas.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

/-! ## The tuple of a child's roots -/

/-- The type of the tuple of an entry list's declared roots, newest first. -/
def etup : List Entry → VarType
  | [] => .VTypeOne
  | .decl A :: l => .VTypeProd A (etup l)
  | .wit _ :: l => etup l

/-- Where the declared root `n` sits in the tuple. -/
def epath : List Entry → ℕ → List Step
  | [], _ => []
  | .decl _ :: l, n => if n = l.length then [.fst] else .snd :: epath l n
  | .wit _ :: l, n => epath l n

theorem ctxOfE_decl_root {A : VarType} {l : List Entry} {n : ℕ} {T : VarType}
    (h : (ctxOfE (.decl A :: l)) (.root (.free n)) = some T) :
    (n = l.length ∧ T = A) ∨ (n ≠ l.length ∧ ctxOfE l (.root (.free n)) = some T) := by
  change (ctxOfE l).insert (.free l.length) A (.root (.free n)) = some T at h
  rw [Ctx.insert_apply] at h
  by_cases hn : n = l.length
  · subst hn
    rw [if_pos rfl] at h
    exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [if_neg (fun he => hn (Root.free.inj (VarSymb.root.inj he)))] at h
    rw [if_neg (show (VarSymb.root (Root.free n)).rt ≠ Root.free l.length from
      fun he => hn (Root.free.inj he))] at h
    exact .inr ⟨hn, h⟩

theorem ctxOfE_wit_root {X : VarType} {l : List Entry} {n : ℕ} {T : VarType}
    (h : (ctxOfE (.wit X :: l)) (.root (.free n)) = some T) :
    ctxOfE l (.root (.free n)) = some T := by
  change (ctxOfE l).addWit l.length X (.root (.free n)) = some T at h
  exact Ctx.addWit_ty_some h

/-- ⭐**A declared root's component has its type.** -/
theorem ref_epath (L : List Entry) : ∀ {n : ℕ} {T : VarType},
    (ctxOfE L) (.root (.free n)) = some T →
    ∀ {Γ : Ctx} {a : VarSymb}, Γ.ref a = some (etup L) → Γ.ref (a.ext (epath L n)) = some T := by
  induction L with
  | nil => intro _ _ h; exact nomatch h
  | cons e l ih =>
      intro n T h Γ a ha
      cases e with
      | decl A =>
          rcases ctxOfE_decl_root h with ⟨rfl, rfl⟩ | ⟨hn, h'⟩
          · simp only [epath]
            exact Ctx.ref_fst_of ha
          · simp only [epath, if_neg hn]
            exact ih h' (Ctx.ref_snd_of ha)
      | wit X => exact ih (ctxOfE_wit_root h) ha

/-! ## The substitution -/

/-- The target: the parent's view and the tuple's root. -/
abbrev kTgt (H : Ctx) (c : ℕ) (L : List Entry) : Ctx := H.boxIn.insert (.free c) (etup L)

/-- A pulled-back term: a term of the parent's view. -/
abbrev PullT (σ : Signature) (H : Ctx) : Type := Σ (T : VarType) (a : Ann T), Term σ H.boxIn T a

/-- The entry of a declared root: its pulled-back term, or its component of the tuple. -/
noncomputable def kDecl {H : Ctx} {c : ℕ} (hc : H.boxIn.RootFresh (.free c)) (L : List Entry)
    (pd : ℕ → Option (PullT σ H)) (n : ℕ) : SubE σ (kTgt H c L) :=
  match pd n with
  | some ⟨_, _, t⟩ => .tm (Term.mono (Ctx.le_insert hc.rf (etup L)) t)
  | none => .ren ((VarSymb.root (.free c)).ext (epath L n))

/-- The entry of a witness root: a witness of the parent's view, or absent. -/
def kWit {H : Ctx} {c : ℕ} {L : List Entry} (pw : ℕ → Option VarSymb) (n : ℕ) :
    WitE σ (kTgt H c L) :=
  match pw n with
  | some y => .ren y
  | none => .absent

/-- Nothing declared: every address hidden, the identity's homes. -/
def kBase (H : Ctx) (c : ℕ) (L : List Entry) : Subst σ (kTgt H c L) where
  ty _ := .hide

/-- ⭐**An edge's formula read in the parent's view**, along the child's entries `l` (a suffix of
    the list `L` whose roots make up the tuple). -/
noncomputable def edgeKap {H : Ctx} {c : ℕ} (hc : H.boxIn.RootFresh (.free c)) (L : List Entry)
    (pd : ℕ → Option (PullT σ H)) (pw : ℕ → Option VarSymb) : List Entry → Subst σ (kTgt H c L)
  | [] => kBase H c L
  | .decl _ :: l => (edgeKap hc L pd pw l).set (.free l.length) (kDecl hc L pd l.length)
  | .wit _ :: l => (edgeKap hc L pd pw l).setW (.root (.free l.length)) (kWit pw l.length)

/-- Its index map. -/
noncomputable def edgeKapIdx {H : Ctx} {c : ℕ} (hc : H.boxIn.RootFresh (.free c))
    (L : List Entry) (pd : ℕ → Option (PullT σ H)) (pw : ℕ → Option VarSymb) :
    List Entry → VarSymb → VarSymb
  | [] => id
  | .decl _ :: l => Subst.setIdx (edgeKapIdx hc L pd pw l) (.free l.length)
      (kDecl hc L pd l.length)
  | .wit _ :: l => Subst.setWIdx (edgeKapIdx hc L pd pw l) l.length
      (kWit (σ := σ) (H := H) (c := c) (L := L) pw l.length)

/-- ⭐**What the pull-backs must satisfy**: a pulled-back term has its root's type, and a
    pulled-back witness is a witness of the parent's view with the same content, off the tuple's
    root. -/
structure PullOk (H : Ctx) (L : List Entry) (pd : ℕ → Option (PullT σ H))
    (pw : ℕ → Option VarSymb) (c : ℕ) : Prop where
  decl : ∀ n T, (ctxOfE L) (.root (.free n)) = some T → ∀ p, pd n = some p → p.1 = T
  wit : ∀ n X y, (ctxOfE L).wit (.root (.free n)) = some X → pw n = some y →
    H.boxIn.wit y = some X ∧ y.rt ≠ .free c

/-! ## Fitting and coherence -/

theorem withHome_rootFresh {Γ H : Ctx} {r : Root} (h : Γ.RootFresh r) :
    (Γ.withHome H).RootFresh r :=
  ⟨h.ty, h.wit⟩

theorem addWit_wit_self (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) (Γ : Ctx)
    (u : ℕ) (X : VarType) : (Γ.addWit u X).wit (.root (.free u)) = some X := by
  change (if (VarSymb.root (.free u)).rt = .free u then
      (if ModalSys.Opt = true ∧ ModalSys.keepOpt = false ∧ VarSymb.root (.free u) = .root (.free u)
        then some X else none) else Γ.wit _) = some X
  rw [if_pos (show (VarSymb.root (Root.free u)).rt = Root.free u from rfl),
    if_pos ⟨hO, hk, rfl⟩]

theorem okRef_kDecl {H : Ctx} {c : ℕ} (hc : H.boxIn.RootFresh (.free c)) {L : List Entry}
    {pd : ℕ → Option (PullT σ H)} {pw : ℕ → Option VarSymb} (hP : PullOk H L pd pw c) {n : ℕ}
    {T : VarType} (hn : (ctxOfE L) (.root (.free n)) = some T) :
    (kDecl hc L pd n).OkRef T := by
  unfold kDecl
  cases hp : pd n with
  | some p =>
      obtain ⟨T', a, t⟩ := p
      exact hP.decl n T hn _ hp
  | none =>
      exact ref_epath L hn (Ctx.ref_insert_root _ _ _)

theorem okW_kWit {H : Ctx} {c : ℕ} {L : List Entry} {pd : ℕ → Option (PullT σ H)}
    {pw : ℕ → Option VarSymb} (hP : PullOk H L pd pw c) {n : ℕ} {X : VarType}
    (hn : (ctxOfE L).wit (.root (.free n)) = some X) :
    (kWit (σ := σ) (H := H) (c := c) (L := L) pw n).OkW X := by
  unfold kWit
  cases hp : pw n with
  | some y =>
      obtain ⟨hy, hyc⟩ := hP.wit n X y hn hp
      exact (Ctx.insert_wit_ne hyc).trans hy
  | none => trivial

theorem ctxOfE_decl_self (A : VarType) (l : List Entry) :
    ctxOfE (.decl A :: l) (.root (.free l.length)) = some A :=
  if_pos rfl

/-- The base fits and coheres: nothing is declared. -/
theorem ok_kBase (H : Ctx) (c : ℕ) (L : List Entry) :
    Subst.Ok ((ctxOfE []).withHome H) (kBase (σ := σ) H c L) :=
  ⟨fun _ _ _ hv => (by cases hv), fun _ _ _ hy => (by cases hy)⟩

theorem coh_kBase (H : Ctx) (c : ℕ) (L : List Entry) :
    Subst.Coh id ((ctxOfE []).withHome H) (kBase (σ := σ) H c L) :=
  Subst.coh_of (ok_kBase H c L) (hvis := fun _ _ _ hv _ _ => by cases hv)
    (hwit := fun _ _ _ hy _ _ _ => by cases hy)
    (hopen := fun _ _ _ _ hy _ _ => by cases hy)
    (hopenTo := fun _ _ _ _ hy _ _ _ => by cases hy)
    (hopenT := fun _ _ _ _ hyd _ => by cases hyd)
    (hopenToT := fun _ _ _ _ hyd _ => by cases hyd)
    (hhome := Subst.homesFit_id rfl fun _ => HEq.rfl)

/-- ⭐**The reading fits**, along every suffix of the tuple's list. -/
theorem ok_edgeKap {H : Ctx} {c : ℕ} (hc : H.boxIn.RootFresh (.free c)) {L : List Entry}
    {pd : ℕ → Option (PullT σ H)} {pw : ℕ → Option VarSymb} (hP : PullOk H L pd pw c) :
    ∀ l, l <:+ L → Subst.Ok ((ctxOfE l).withHome H) (edgeKap hc L pd pw l)
  | [], _ => ok_kBase H c L
  | .decl A :: l, hs =>
      Subst.ok_set (ok_edgeKap hc hP l ((List.suffix_cons _ l).trans hs))
        (okRef_kDecl hc hP ((ctxOfE_le_of_suffix hs).ty _ _ (ctxOfE_decl_self A l)))
  | .wit _ :: l, hs =>
      Subst.ok_setW (ok_edgeKap hc hP l ((List.suffix_cons _ l).trans hs))
        (withHome_rootFresh (ctxOfE_fresh le_rfl))
        (fun hO hk => okW_kWit hP ((ctxOfE_le_of_suffix hs).wit _ _ (addWit_wit_self hO hk _ _ _)))

/-- ⭐**The reading coheres** with its index map. -/
theorem coh_edgeKap {H : Ctx} {c : ℕ} (hc : H.boxIn.RootFresh (.free c)) {L : List Entry}
    {pd : ℕ → Option (PullT σ H)} {pw : ℕ → Option VarSymb} (hP : PullOk H L pd pw c) :
    ∀ l, l <:+ L →
      Subst.Coh (edgeKapIdx hc L pd pw l) ((ctxOfE l).withHome H) (edgeKap hc L pd pw l)
  | [], _ => coh_kBase H c L
  | .decl A :: l, hs =>
      have hl := (List.suffix_cons _ l).trans hs
      Subst.coh_set (ok_edgeKap hc hP l hl) (coh_edgeKap hc hP l hl)
        (withHome_rootFresh (ctxOfE_fresh le_rfl))
        (okRef_kDecl hc hP ((ctxOfE_le_of_suffix hs).ty _ _ (ctxOfE_decl_self A l)))
  | .wit _ :: l, hs =>
      have hl := (List.suffix_cons _ l).trans hs
      Subst.coh_setW (ok_edgeKap hc hP l hl) (coh_edgeKap hc hP l hl)
        (withHome_rootFresh (ctxOfE_fresh le_rfl))
        (fun hO hk => okW_kWit hP ((ctxOfE_le_of_suffix hs).wit _ _ (addWit_wit_self hO hk _ _ _)))

/-! ## The reading, and possibility at the parent -/

/-- ⭐**An edge's formula read in the parent's view**, its tuple at the root `c`. -/
noncomputable def edgeRead {H : Ctx} [H.NoSlots] {c : ℕ} (hc : H.boxIn.RootFresh (.free c))
    {L : List Entry} {pd : ℕ → Option (PullT σ H)} {pw : ℕ → Option VarSymb}
    (hP : PullOk H L pd pw c) (φ : WFF σ ((ctxOfE L).withHome H) 0) : WFF σ (kTgt H c L) 0 :=
  WFF.subst (edgeKapIdx hc L pd pw L) (edgeKap hc L pd pw L)
    (ok_edgeKap hc hP L (List.suffix_refl L)) (coh_edgeKap hc hP L (List.suffix_refl L))
    Ctx.NoSlots.slots Ctx.NoSlots.slots φ

/-- ⭐**Possible at the parent** (§12.101 3, (Refl)'s formula): some successor has the child's
    unpulled roots with `φ`, the pulled-back ones read as the parent's items: `◇∃t. κφ`. -/
noncomputable def edgePoss {H : Ctx} [H.NoSlots] {c : ℕ} (hc : H.boxIn.RootFresh (.free c))
    {L : List Entry} {pd : ℕ → Option (PullT σ H)} {pw : ℕ → Option VarSymb}
    (hP : PullOk H L pd pw c) (φ : WFF σ ((ctxOfE L).withHome H) 0) : WFF σ H 0 :=
  WFF.posEx (etup L) (WFF.bindFree c hc Ctx.NoSlots.slots (etup L) (edgeRead hc hP φ))

end OBArrow

end V12M
