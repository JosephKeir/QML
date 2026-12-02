import QML.QML_v12m_OBEdgeTr

/-!
# QML v12m — reading an edge's formula in the parent's view

D-b′ piece 3 (docs §12.101 3, §12.102).  (Refl) asks that every finite part of an edge's theory be
possible at the parent.  That needs the edge's language read in the parent's `□` view:
⭐`edgeKap`, a substitution from `(ctxOfE l).withHome H` (the child `l` with the parent `H` as
home) into `H.boxIn` with one fresh root `c` holding a tuple of the child's roots (`etup`).
* A declared child root goes to its entry `ed`: a realised parent root's tuple of items (B's `tup`,
  the **pull-back**, `kPull`), or its component of `c` (`epath`), to be closed by `∃` (§12.103).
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

/-- The entry of a declared root left to the tuple: its component. -/
def kDecl (H : Ctx) (c : ℕ) (L : List Entry) (n : ℕ) : SubE σ (kTgt H c L) :=
  .ren ((VarSymb.root (.free c)).ext (epath L n))

/-- ⭐**The pull-back entry** (§12.103): a child root realising the parent's root `ns : A` (`pd`)
    goes to `ns`'s tuple of items, weakened past the tuple's root; any other to its component. -/
noncomputable def kPull [ModalSys.FourFalse] {H : Ctx} {c : ℕ} (hc : H.boxIn.RootFresh (.free c))
    (L : List Entry) (pd : ℕ → Option (ℕ × VarType)) (n : ℕ) : SubE σ (kTgt H c L) :=
  match pd n with
  | some (ns, A) =>
      if h : H.ref (.root (.free ns)) = some A then
        .tm (Term.mono (Ctx.le_insert hc.rf (etup L)) (tup (.root (.free ns)) A h))
      else kDecl H c L n
  | none => kDecl H c L n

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
def edgeKap (H : Ctx) (c : ℕ) (L : List Entry) (ed : ℕ → SubE σ (kTgt H c L))
    (pw : ℕ → Option VarSymb) : List Entry → Subst σ (kTgt H c L)
  | [] => kBase H c L
  | .decl _ :: l => (edgeKap H c L ed pw l).set (.free l.length) (ed l.length)
  | .wit _ :: l => (edgeKap H c L ed pw l).setW (.root (.free l.length)) (kWit pw l.length)

/-- Its index map. -/
def edgeKapIdx (H : Ctx) (c : ℕ) (L : List Entry) (ed : ℕ → SubE σ (kTgt H c L))
    (pw : ℕ → Option VarSymb) : List Entry → VarSymb → VarSymb
  | [] => id
  | .decl _ :: l => Subst.setIdx (edgeKapIdx H c L ed pw l) (.free l.length) (ed l.length)
  | .wit _ :: l => Subst.setWIdx (edgeKapIdx H c L ed pw l) l.length
      (kWit (σ := σ) (H := H) (c := c) (L := L) pw l.length)

/-- ⭐**What the entries must satisfy**: a declared root's entry has its type, and a child witness
    root goes to a witness of the parent's view with the same content, off the tuple's root. -/
structure PullOk (H : Ctx) (L : List Entry) (c : ℕ) (ed : ℕ → SubE σ (kTgt H c L))
    (pw : ℕ → Option VarSymb) : Prop where
  decl : ∀ n T, (ctxOfE L) (.root (.free n)) = some T → (ed n).OkRef T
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

theorem okW_kWit {H : Ctx} {c : ℕ} {L : List Entry}
    {ed : ℕ → SubE σ (kTgt H c L)} {pw : ℕ → Option VarSymb}
    (hP : PullOk H L c ed pw) {n : ℕ} {X : VarType}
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
theorem ok_edgeKap {H : Ctx} {c : ℕ} {L : List Entry}
    {ed : ℕ → SubE σ (kTgt H c L)} {pw : ℕ → Option VarSymb}
    (hP : PullOk H L c ed pw) :
    ∀ l, l <:+ L → Subst.Ok ((ctxOfE l).withHome H) (edgeKap H c L ed pw l)
  | [], _ => ok_kBase H c L
  | .decl A :: l, hs =>
      Subst.ok_set (ok_edgeKap hP l ((List.suffix_cons _ l).trans hs))
        (hP.decl _ _ ((ctxOfE_le_of_suffix hs).ty _ _ (ctxOfE_decl_self A l)))
  | .wit _ :: l, hs =>
      Subst.ok_setW (ok_edgeKap hP l ((List.suffix_cons _ l).trans hs))
        (withHome_rootFresh (ctxOfE_fresh le_rfl))
        (fun hO hk => okW_kWit hP ((ctxOfE_le_of_suffix hs).wit _ _ (addWit_wit_self hO hk _ _ _)))

/-- ⭐**The reading coheres** with its index map. -/
theorem coh_edgeKap {H : Ctx} {c : ℕ} {L : List Entry}
    {ed : ℕ → SubE σ (kTgt H c L)} {pw : ℕ → Option VarSymb}
    (hP : PullOk H L c ed pw) :
    ∀ l, l <:+ L →
      Subst.Coh (edgeKapIdx H c L ed pw l) ((ctxOfE l).withHome H)
        (edgeKap H c L ed pw l)
  | [], _ => coh_kBase H c L
  | .decl A :: l, hs =>
      have hl := (List.suffix_cons _ l).trans hs
      Subst.coh_set (ok_edgeKap hP l hl) (coh_edgeKap hP l hl)
        (withHome_rootFresh (ctxOfE_fresh le_rfl))
        (hP.decl _ _ ((ctxOfE_le_of_suffix hs).ty _ _ (ctxOfE_decl_self A l)))
  | .wit _ :: l, hs =>
      have hl := (List.suffix_cons _ l).trans hs
      Subst.coh_setW (ok_edgeKap hP l hl) (coh_edgeKap hP l hl)
        (withHome_rootFresh (ctxOfE_fresh le_rfl))
        (fun hO hk => okW_kWit hP ((ctxOfE_le_of_suffix hs).wit _ _ (addWit_wit_self hO hk _ _ _)))

/-! ## The reading, and possibility at the parent -/

/-- ⭐**An edge's formula read in the parent's view**, its tuple at the root `c`. -/
noncomputable def edgeRead {H : Ctx} [H.NoSlots] {c : ℕ} {L : List Entry}
    {ed : ℕ → SubE σ (kTgt H c L)} {pw : ℕ → Option VarSymb}
    (hP : PullOk H L c ed pw) (φ : WFF σ ((ctxOfE L).withHome H) 0) : WFF σ (kTgt H c L) 0 :=
  WFF.subst (edgeKapIdx H c L ed pw L) (edgeKap H c L ed pw L)
    (ok_edgeKap hP L (List.suffix_refl L)) (coh_edgeKap hP L (List.suffix_refl L))
    Ctx.NoSlots.slots Ctx.NoSlots.slots φ

/-- ⭐**Possible at the parent** (§12.101 3, (Refl)'s formula): some successor has the child's
    roots, with the edge's commitments `C` and `φ`: `◇∃t.(C ∧ κφ)`. -/
noncomputable def edgePoss {H : Ctx} [H.NoSlots] {c : ℕ} (hc : H.boxIn.RootFresh (.free c))
    {L : List Entry} {ed : ℕ → SubE σ (kTgt H c L)} {pw : ℕ → Option VarSymb}
    (hP : PullOk H L c ed pw)
    (C : WFF σ (kTgt H c L) 0) (φ : WFF σ ((ctxOfE L).withHome H) 0) : WFF σ H 0 :=
  WFF.posEx (etup L) (WFF.bindFree c hc Ctx.NoSlots.slots (etup L) (C.and (edgeRead hP φ)))

end OBArrow

end V12M
