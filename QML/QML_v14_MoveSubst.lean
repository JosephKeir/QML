import QML.QML_v14_SubstLaws

/-!
# QML v14 — maps of trees and substitution

As V13's `QML_v13_MoveSubst`.  A map of trees moves positions along `ρ` and renames roots along
`ν` (`View.Moves ρ V V' ν`).  Here: two maps in turn are one map (`Tree.Moves.comp`), and moving
commutes with substitution when the entries correspond (`SubE.Moved`, `WFF.move_subst`), so with
instantiation (`WFF.move_inst`) and with a fresh root (`WFF.move_instFresh`, along
`Ctx.Moves.addEntry`, which sends the new root to the image's).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Two maps in turn -/

theorem WRef.move_comp (ρ ρ' : Pos → Pos) :
    ∀ w : WRef, (w.move ρ).move ρ' = w.move (fun q => ρ' (ρ q))
  | .free _ => rfl
  | .bnd _ => rfl

theorem Step.move_comp (ρ ρ' : Pos → Pos) :
    ∀ s : Step, (s.move ρ).move ρ' = s.move (fun q => ρ' (ρ q))
  | .fst => rfl
  | .snd => rfl
  | .app w => congrArg Step.app (WRef.move_comp ρ ρ' w)
  | .at w => congrArg Step.at (WRef.move_comp ρ ρ' w)
  | .dia w => congrArg Step.dia (WRef.move_comp ρ ρ' w)

theorem Addr.move_comp (ρ ρ' : Pos → Pos) (ν ν' : Root → Name) :
    ∀ v : Addr, (v.move ρ ν).move ρ' ν' =
      v.move (fun q => ρ' (ρ q)) (fun r => ν' ⟨ρ r.pos, ν r⟩)
  | .root _ => rfl
  | .step v s => by
      simp only [Addr.move]
      rw [Addr.move_comp ρ ρ' ν ν' v, Step.move_comp]

theorem Ty.move_comp (ρ ρ' : Pos → Pos) (ν ν' ν'' : Root → Name) :
    ∀ A : Ty, (A.move ρ ν).move ρ' ν' = A.move (fun q => ρ' (ρ q)) ν''
  | .base => rfl
  | .unit => rfl
  | .prod A B => by
      simp only [Ty.move]
      rw [Ty.move_comp ρ ρ' ν ν' ν'' A, Ty.move_comp ρ ρ' ν ν' ν'' B]
  | .nu B => by simp only [Ty.move]; rw [Ty.move_comp ρ ρ' ν ν' ν'' B]
  | .at w A => by
      simp only [Ty.move]
      rw [WRef.move_comp, Ty.move_comp ρ ρ' ν ν' ν'' A]
  | .dia A => by simp only [Ty.move]; rw [Ty.move_comp ρ ρ' ν ν' ν'' A]

/-- A type's move depends only on where its positions go. -/
theorem Ty.move_congr_pos {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} {P : Pos → Prop}
    {Q : Root → Prop} (h : ∀ q, P q → ρ q = ρ' q) :
    ∀ {k : ℕ} {A : Ty}, A.Supp P Q k → A.move ρ ν = A.move ρ' ν'
  | _, .base, _ => rfl
  | _, .unit, _ => rfl
  | _, .prod _ _, hA => by
      simp only [Ty.move]
      rw [Ty.move_congr_pos h hA.1, Ty.move_congr_pos h hA.2]
  | k, .nu B, hA => by
      simp only [Ty.move]; rw [Ty.move_congr_pos (k := k + 1) (A := B) h hA]
  | _, .at w _, hA => by
      simp only [Ty.move]
      rw [Ty.move_congr_pos h hA.2]
      cases w with
      | free q => rw [WRef.move, WRef.move, h q hA.1]
      | bnd _ => rfl
  | k, .dia A, hA => by
      simp only [Ty.move]; rw [Ty.move_congr_pos (k := k + 1) (A := A) h hA]

/-- ⭐**Two maps of trees in turn are one.** -/
theorem Tree.Moves.comp {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} {L L' L'' : Tree}
    (h : Tree.Moves ρ L L' ν) (h' : Tree.Moves ρ' L' L'' ν') :
    Tree.Moves (fun q => ρ' (ρ q)) L L'' (fun r => ν' ⟨ρ r.pos, ν r⟩) := by
  refine ⟨fun p ℓ hp => ?_, fun p b hp hb => h'.arrow (h.up p b hp hb), fun p d => ?_⟩
  · obtain ⟨ℓ', hℓ', hm⟩ := h.layer p ℓ hp
    obtain ⟨ℓ'', hℓ'', hm'⟩ := h'.layer _ ℓ' hℓ'
    refine ⟨ℓ'', hℓ'', fun n T hn => ?_, fun d T hd => ?_, fun y hy => ?_,
      fun hf => hm'.frozen (hm.frozen hf)⟩
    · obtain ⟨m, hm₁, hm₂⟩ := hm.entries n T hn
      obtain ⟨k, hk₁, hk₂⟩ := hm'.entries m _ hm₂
      refine ⟨k, ?_, by rw [hk₂, Ty.move_comp]⟩
      change ν' ⟨ρ p, ν ⟨p, .free n⟩⟩ = _
      rw [hm₁, hk₁]
    · rw [hm'.slots d _ (hm.slots d T hd), Ty.move_comp]
    · have := hm'.opened _ (hm.opened y hy)
      rwa [Addr.move_comp] at this
  · change ν' ⟨ρ p, ν ⟨p, .bnd d⟩⟩ = _
    rw [h.bnd, h'.bnd]

/-! ## Mapped addresses along a map -/

/-- A mapped address, moved, is the address moved then mapped, when the maps agree. -/
theorem Addr.mapW_moved {f f' : Pos → WRef} {π ρ : Pos → Pos} {ν₀ ν₁ μ ν : Root → Name}
    {P : Pos → Prop} {Q : Root → Prop} (hfree : ∀ q, P q → f q = .free (SubE.posOf f q))
    (e : ∀ q, P q → f' (π q) = (f q).move ρ)
    (en : ∀ r, Q r → P r.pos ∧ ν₁ ⟨π r.pos, μ r⟩ = ν ⟨SubE.posOf f r.pos, ν₀ r⟩) :
    ∀ {x : Addr}, x.Supp P Q 0 → (x.move π μ).mapW f' ν₁ = (x.mapW f ν₀).move ρ ν
  | .root r, hx => by
      have hp := (en r hx).1
      simp only [Addr.move, Addr.mapW]
      rw [e _ hp, hfree _ hp, (en r hx).2]
      rfl
  | .step v s, hx => by
      simp only [Addr.move, Addr.mapW]
      rw [Addr.mapW_moved hfree e en hx.1]
      congr 1
      cases s with
      | fst => rfl
      | snd => rfl
      | app w =>
          cases w with
          | free q => exact congrArg Step.app (e q hx.2)
          | bnd i => exact absurd hx.2 (Nat.not_lt_zero i)
      | «at» w =>
          cases w with
          | free q => exact congrArg Step.at (e q hx.2)
          | bnd i => exact absurd hx.2 (Nat.not_lt_zero i)
      | dia w =>
          cases w with
          | free q => exact congrArg Step.dia (e q hx.2)
          | bnd i => exact absurd hx.2 (Nat.not_lt_zero i)

/-! ## Entries along a map of trees -/

namespace SubE

/-- The positions and roots an entry uses lie in `L`. -/
def In (L : Tree) : SubE σ → Prop
  | .hide => True
  | .ren w => L.SuppAddr w
  | .tm V _ _ f _ => ∀ q, V.tree.Has q → f q = .free (posOf f q) ∧ L.Has (posOf f q)
  | .body z V _ _ f _ =>
      L.SuppAddr z ∧ ∀ q, V.tree.Has q → f q = .free (posOf f q) ∧ L.Has (posOf f q)

theorem Fits.in {e : SubE σ} {L : Tree} {bd : ℕ} (hg : L.Good bd) {p : Pos} {T : Ty}
    (h : e.Fits L p T) : e.In L := by
  cases e with
  | hide => exact h.elim
  | ren w => exact (hg.ref h.2).1
  | tm V U t f ν => exact fun q hq => ⟨h.free q hq, h.moves.has hq⟩
  | body z V U t f ν =>
      obtain ⟨Z, hZ⟩ := h.2.1
      exact ⟨(hg.wit' hZ).1, fun q hq => ⟨h.1.free q hq, h.1.moves.has hq⟩⟩

/-- ⭐**An entry and its image along a map of trees** `(ρ, ν)`: an address and the moved address;
    a term entry and the same term moved along some map `(π, μ)`, whose own maps compose to the
    same places and names. -/
inductive Moved (ρ : Pos → Pos) (ν : Root → Name) : SubE σ → SubE σ → Prop
  | hide : Moved ρ ν .hide .hide
  | ren (w : Addr) {w' : Addr} (hw : w' = w.move ρ ν) : Moved ρ ν (.ren w) (.ren w')
  | tm {V V' : View} {T : Ty} (t : Term σ V T) {f f' : Pos → WRef} {π : Pos → Pos}
      {ν₀ ν₁ μ : Root → Name} (M : V.Moves π V' μ)
      (free : ∀ q, V.tree.Has q → f q = .free (posOf f q))
      (e : ∀ q, V.tree.Has q → f' (π q) = (f q).move ρ)
      (en : ∀ r, V.tree.HasRoot r → ν₁ ⟨π r.pos, μ r⟩ = ν ⟨posOf f r.pos, ν₀ r⟩) :
      Moved ρ ν (.tm V T t f ν₀) (.tm V' (T.move π μ) (t.move M) f' ν₁)
  | body {z z' : Addr} {V V' : View} {T : Ty} (t : Term σ V T) {f f' : Pos → WRef}
      {π : Pos → Pos} {ν₀ ν₁ μ : Root → Name} (M : V.Moves π V' μ)
      (free : ∀ q, V.tree.Has q → f q = .free (posOf f q))
      (e : ∀ q, V.tree.Has q → f' (π q) = (f q).move ρ)
      (en : ∀ r, V.tree.HasRoot r → ν₁ ⟨π r.pos, μ r⟩ = ν ⟨posOf f r.pos, ν₀ r⟩)
      (hz : z' = z.move ρ ν) :
      Moved ρ ν (.body z V T t f ν₀) (.body z' V' (T.move π μ) (t.move M) f' ν₁)

theorem tm_heq {V : View} {T T' : Ty} {t : Term σ V T} {t' : Term σ V T'} {f : Pos → WRef}
    {ν : Root → Name} (e : T = T') (h : HEq t t') : SubE.tm V T t f ν = SubE.tm V T' t' f ν := by
  subst e
  cases h
  rfl

theorem body_heq {z : Addr} {V : View} {T T' : Ty} {t : Term σ V T} {t' : Term σ V T'}
    {f : Pos → WRef} {ν : Root → Name} (e : T = T') (h : HEq t t') :
    SubE.body z V T t f ν = SubE.body z V T' t' f ν := by
  subst e
  cases h
  rfl

namespace Moved

variable {ρ : Pos → Pos} {ν : Root → Name}

/-- Only where the entry's positions go matters. -/
theorem congr {e e' : SubE σ} (h : Moved ρ ν e e') {L : Tree} (hi : e.In L) {ρ' : Pos → Pos}
    (hρ : ∀ q, L.Has q → ρ q = ρ' q) : Moved ρ' ν e e' := by
  have hw : ∀ (f : Pos → WRef) q, f q = .free (posOf f q) → L.Has (posOf f q) →
      (f q).move ρ = (f q).move ρ' := fun f q h₁ h₂ => by
    rw [h₁, WRef.move, WRef.move, hρ _ h₂]
  cases h with
  | hide => exact .hide
  | ren w hw' =>
      exact .ren w (hw'.trans (Addr.move_congr hρ (fun r hr => ⟨hρ _ hr.has, rfl⟩) hi))
  | tm t M free e en =>
      exact .tm t M free (fun q hq => (e q hq).trans (hw _ q (hi q hq).1 (hi q hq).2)) en
  | body t M free e en hz =>
      exact .body t M free (fun q hq => (e q hq).trans (hw _ q (hi.2 q hq).1 (hi.2 q hq).2)) en
        (hz.trans (Addr.move_congr hρ (fun r hr => ⟨hρ _ hr.has, rfl⟩) hi.1))

/-- A step into a term, read through a cast. -/
theorem _root_.V14.SubE.projTm_heq {V : View} {f : Pos → WRef} {ν₀ : Root → Name} {T T' : Ty}
    (eT : T = T') {t : Term σ V T} {t' : Term σ V T'} (h : HEq t t') (s : Step) :
    projTm V f ν₀ T t s = projTm V f ν₀ T' t' s := by
  subst eT
  cases h
  rfl

theorem _root_.V14.SubE.heldTm_heq {V : View} {f : Pos → WRef} {ν₀ : Root → Name} {T T' : Ty}
    (eT : T = T') {t : Term σ V T} {t' : Term σ V T'} (h : HEq t t') :
    heldTm V f ν₀ T t = heldTm V f ν₀ T' t' := by
  subst eT
  cases h
  rfl

/-- The maps of a term entry, up a term's new branch on both sides. -/
theorem child_maps {V V' : View} {f f' : Pos → WRef} {π : Pos → Pos} {ν₀ ν₁ μ : Root → Name}
    (M : V.Moves π V' μ) (free : ∀ q, V.tree.Has q → f q = .free (posOf f q))
    (e : ∀ q, V.tree.Has q → f' (π q) = (f q).move ρ)
    (en : ∀ r, V.tree.HasRoot r → ν₁ ⟨π r.pos, μ r⟩ = ν ⟨posOf f r.pos, ν₀ r⟩)
    (l : Pos) :
    (∀ q, V.child.tree.Has q → updW f V.c (.free l) q =
      .free (posOf (updW f V.c (.free l)) q)) ∧
    (∀ q, V.child.tree.Has q → updW f' V'.c ((WRef.free l).move ρ) (upd π V.c V'.c q) =
      (updW f V.c (.free l) q).move ρ) ∧
    (∀ r, V.child.tree.HasRoot r → ν₁ ⟨upd π V.c V'.c r.pos, μ r⟩ =
      ν ⟨posOf (updW f V.c (.free l)) r.pos, ν₀ r⟩) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun r hr => ?_⟩
  · by_cases hc : q = V.c
    · subst hc
      change updW f V.c (.free l) V.c = .free (updW f V.c (.free l) V.c).toPos
      rw [updW_self]
      rfl
    · have hq' := (Tree.has_add hq).resolve_left hc
      change updW f V.c (.free l) q = .free (updW f V.c (.free l) q).toPos
      rw [updW_ne hc]
      exact free q hq'
  · by_cases hc : q = V.c
    · subst hc
      rw [upd_self, updW_self, updW_self]
    · have hq' := (Tree.has_add hq).resolve_left hc
      have hne : π q ≠ V'.c := fun h' => V'.not_has_bd V'.focus (by
        have := M.tree.has hq'; rw [h'] at this; exact this)
      rw [upd_ne hc, updW_ne hne, updW_ne hc]
      exact e q hq'
  · have hr' := Tree.hasRoot_add hr
    have hc : r.pos ≠ V.c := V.ne_newAt hr'.has V.focus
    change ν₁ ⟨upd π V.c V'.c r.pos, μ r⟩ = ν ⟨(updW f V.c (.free l) r.pos).toPos, ν₀ r⟩
    rw [upd_ne hc, updW_ne hc]
    exact en r hr'

/-- ⭐**A step into a term entry and into its image.** -/
theorem projTm {V V' : View} {T : Ty} (t : Term σ V T) {f f' : Pos → WRef} {π : Pos → Pos}
    {ν₀ ν₁ μ : Root → Name} (M : V.Moves π V' μ)
    (free : ∀ q, V.tree.Has q → f q = .free (posOf f q))
    (e : ∀ q, V.tree.Has q → f' (π q) = (f q).move ρ)
    (en : ∀ r, V.tree.HasRoot r → ν₁ ⟨π r.pos, μ r⟩ = ν ⟨posOf f r.pos, ν₀ r⟩)
    {P : Pos → Prop} (s : Step) (hs : s.Supp P 0) :
    Moved ρ ν (projTm V f ν₀ T t s) (projTm V' f' ν₁ (T.move π μ) (t.move M) (s.move ρ)) := by
  cases t
  case pair a b =>
    cases s
    · exact .tm a M free e en
    · exact .tm b M free e en
    all_goals exact .hide
  case nutm B u =>
    have k := projTm_heq (V := V') (f := f') (ν₀ := ν₁) (T := Ty.move π μ (.nu (B.abst 0 V.c)))
      (t := Term.move M (Term.nutm u)) (congrArg Ty.nu (M.close (Term.suppTy u))).symm
      (Term.cast_heq _ _) (s.move ρ)
    rw [k]
    cases s
    case app w =>
      cases w
      case bnd i => exact absurd hs (Nat.not_lt_zero i)
      case free l =>
        obtain ⟨fr, e', en'⟩ := child_maps M free e en l
        exact .tm u M.child fr e' en'
    all_goals exact .hide
  case atm t' ha u =>
    cases s
    case «at» w => exact .tm u _ free e en
    all_goals exact .hide
  case diatm A x hx hA u =>
    have k := projTm_heq (V := V') (f := f') (ν₀ := ν₁) (T := Ty.move π μ (.dia (A.abst 0 V.c)))
      (t := Term.move M (Term.diatm x hx hA u))
      (congrArg Ty.dia (M.close (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u)))).symm
      (Term.cast_heq _ _) (s.move ρ)
    rw [k]
    cases s
    case dia w =>
      cases w
      case bnd i => exact absurd hs (Nat.not_lt_zero i)
      case free l =>
        obtain ⟨fr, e', en'⟩ := child_maps M free e en l
        refine .body u _ (fun q hq => fr q (Tree.has_openW (L := V.child.tree)
            (y := V.contC x) hq))
          (fun q hq => e' q (Tree.has_openW (L := V.child.tree) (y := V.contC x) hq))
          (fun r hr => en' r (Tree.hasRoot_openW (L := V.child.tree) (y := V.contC x) hr)) ?_
        change Addr.step _ _ = Addr.step _ _
        congr 1
        exact Addr.mapW_moved free e (fun r hr => ⟨hr.has, en r hr⟩)
          (hx.elim fun _ hX => (V.good.ref hX.2).1)
    all_goals exact .hide
  all_goals cases s <;> exact .hide

/-- ⭐**A step into corresponding entries**: the step moved. -/
theorem proj {e e' : SubE σ} (h : Moved ρ ν e e') {P : Pos → Prop} (s : Step) (hs : s.Supp P 0) :
    Moved ρ ν (e.proj s) (e'.proj (s.move ρ)) := by
  cases h with
  | hide => exact .hide
  | ren w hw => subst hw; exact .ren _ rfl
  | tm t M free e en => exact projTm t M free e en s hs
  | body t M free e en _ => exact projTm t M free e en s hs

/-- ⭐**Every address**, when the roots' entries correspond. -/
theorem «at» {θ θ' : Subst σ} {L : Tree} {π : Pos → Pos} {μ : Root → Name}
    (hr : ∀ r, L.HasRoot r → Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩))
    (e : ∀ p, L.Has p → π p = ρ p) :
    ∀ {v : Addr}, L.SuppAddr v → Moved ρ ν (θ.at v) (θ'.at (v.move π μ))
  | .root r, hv => hr r hv
  | .step v s, hv => by
      have := (Moved.at hr e (v := v) hv.1).proj s hv.2
      change Moved ρ ν ((θ.at v).proj s) ((θ'.at (v.move π μ)).proj (s.move π))
      rwa [Step.move_congr e hv.2]

/-- A content entry's image lands on the moved content. -/
theorem wIdx {e e' : SubE σ} (h : Moved ρ ν e e') {L : Tree} {p : Pos} {X : Ty}
    (hf : e.FitsW L p X) : e'.wIdx = e.wIdx.move ρ ν := by
  cases h with
  | hide => exact hf.elim
  | ren w hw => exact hw
  | tm t M _ _ _ => exact hf.elim
  | body t M _ _ _ hz => exact hz

/-- The image's possible object is the moved one. -/
theorem held {e e' : SubE σ} (h : Moved ρ ν e e') {L : Tree} {p : Pos} {A : Ty}
    (hf : e.Fits L p (.dia A)) : e'.held = e.held.move ρ ν := by
  have key : ∀ {V V' : View} {U : Ty} (t : Term σ V U) {f f' : Pos → WRef} {π : Pos → Pos}
      {ν₀ ν₁ μ : Root → Name} (M : V.Moves π V' μ),
      (∀ q, V.tree.Has q → f q = .free (posOf f q)) →
      (∀ q, V.tree.Has q → f' (π q) = (f q).move ρ) →
      (∀ r, V.tree.HasRoot r → ν₁ ⟨π r.pos, μ r⟩ = ν ⟨posOf f r.pos, ν₀ r⟩) →
      U.move (posOf f) ν₀ = .dia A →
      heldTm V' f' ν₁ (U.move π μ) (t.move M) = (heldTm V f ν₀ U t).move ρ ν := by
    intro V V' U t f f' π ν₀ ν₁ μ M free e en hU
    cases t
    case diatm A x hx hA u =>
      have k := heldTm_heq (V := V') (f := f') (ν₀ := ν₁) (T := Ty.move π μ (.dia (A.abst 0 V.c)))
        (t := Term.move M (Term.diatm x hx hA u))
        (congrArg Ty.dia (M.close (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u)))).symm
        (Term.cast_heq _ _)
      rw [k]
      exact Addr.mapW_moved free e (fun r hr => ⟨hr.has, en r hr⟩)
        (hx.elim fun _ hX => (V.good.ref hX.2).1)
    all_goals exact absurd hU (fun e => by cases e)
  cases h with
  | hide => exact hf.elim
  | ren w hw => exact hw
  | tm t M free e en => exact key t M free e en hf.ty
  | body t M free e en _ => exact key t M free e en hf.1.ty

/-- ⭐**The terms of corresponding entries**: the image's is the moved term. -/
theorem toTerm {e e' : SubE σ} (h : Moved ρ ν e e') {W W' : View} (M : W.Moves ρ W' ν)
    (hf : e.Fits W.tree W.focus .base) (hf' : e'.Fits W'.tree W'.focus .base) :
    Term.move M (e.toTerm hf) = e'.toTerm hf' := by
  have key : ∀ {V V' : View} {U : Ty} (t : Term σ V U) {f f' : Pos → WRef} {π : Pos → Pos}
      {ν₀ ν₁ μ : Root → Name} (N : V.Moves π V' μ),
      (∀ q, V.tree.Has q → f q = .free (posOf f q)) →
      (∀ q, V.tree.Has q → f' (π q) = (f q).move ρ) →
      (∀ r, V.tree.HasRoot r → ν₁ ⟨π r.pos, μ r⟩ = ν ⟨posOf f r.pos, ν₀ r⟩) →
      (h₁ : TmFits W.tree W.focus V U f ν₀ .base) →
      (h₂ : TmFits W'.tree W'.focus V' (U.move π μ) f' ν₁ .base) →
      HEq (Term.move M (Term.move ⟨h₁.focus, h₁.moves⟩ t))
        (Term.move ⟨h₂.focus, h₂.moves⟩ (Term.move N t)) := by
    intro V V' U t f f' π ν₀ ν₁ μ N free e en h₁ h₂
    have C : V.Moves (fun q => ρ (posOf f q)) W' (fun r => ν ⟨posOf f r.pos, ν₀ r⟩) :=
      ⟨by rw [M.focus, h₁.focus], h₁.moves.comp M.tree⟩
    refine (Term.move_move _ M C rfl (fun _ _ => rfl) (fun _ _ => rfl) t).trans
      (Term.move_move N _ C rfl (fun q hq => ?_) en t).symm
    change (f' (π q)).toPos = ρ (f q).toPos
    rw [e q hq, free q hq]
    rfl
  cases h with
  | hide => exact hf.elim
  | ren w hw =>
      subst hw
      exact Term.var_congr rfl _ _
  | tm t N free e en =>
      exact eq_of_heq ((Term.move_cast_heq M _ _).trans ((key t N free e en hf hf').trans
        (Term.cast_heq _ _).symm))
  | body t N free e en _ =>
      exact eq_of_heq ((Term.move_cast_heq M _ _).trans ((key t N free e en hf.1 hf'.1).trans
        (Term.cast_heq _ _).symm))

end Moved

/-- A typed root's entry uses positions and roots of the target. -/
theorem _root_.V14.Subst.Ok.rootIn {θ : Subst σ} {L L' : Tree} (h : θ.Ok L L') {bd : ℕ}
    (hg' : L'.Good bd) {r : Root} (hr : L.HasRoot r) : (θ.root r).In L' :=
  hr.elim fun T hT => Fits.in hg' (h.decl r T hT)

end SubE

/-! ## Moving commutes with substitution -/

section MoveSubst

/-- Corresponding entries, up a term's new branch on both sides. -/
theorem Subst.On.moved_child {θ θ' : Subst σ} {π ρ : Pos → Pos} {μ ν : Root → Name}
    {V W V' W' : View} (h : θ.On V W)
    (hr : ∀ r, V.tree.HasRoot r → SubE.Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩)) :
    ∀ r, V.child.tree.HasRoot r → SubE.Moved (upd ρ W.c W'.c) ν (θ.root r)
      (θ'.root ⟨upd π V.c V'.c r.pos, μ r⟩) := fun r hr' => by
  have ht := Tree.hasRoot_add hr'
  rw [upd_ne (V.ne_newAt ht.has V.focus)]
  exact (hr r ht).congr (h.ok.rootIn W.good ht) fun q hq => (upd_ne (W.ne_newAt hq W.focus)).symm

/-- The two maps, up a term's new branch on both sides. -/
theorem Subst.On.agree_child {θ θ' : Subst σ} {π ρ : Pos → Pos} {V W V' W' : View}
    (h : θ.On V W) (h' : θ'.On V' W') (e : ∀ p, V.tree.Has p → π p = ρ p) :
    ∀ p, V.child.tree.Has p → upd π V.c V'.c p = upd ρ W.c W'.c p := by
  rw [h.c]
  exact upd_agree e h'.c.symm true

mutual
  theorem Func.move_subst {θ θ' : Subst σ} :
      ∀ {V W V' W' W'' : View} {π ρ : Pos → Pos} {μ ν : Root → Name}
        (h : θ.On V W) (h' : θ'.On V' W'') (N : V.Moves π V' μ) (M : W.Moves ρ W' ν),
        W' = W'' → (∀ p, V.tree.Has p → π p = ρ p) →
        (∀ r, V.tree.HasRoot r → SubE.Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩)) →
        ∀ {n : ℕ} (g : Func σ V n),
          HEq (Func.move M (Func.subst h g)) (Func.subst h' (Func.move N g))
    | _, _, _, _, _, _, _, _, _, _, _, _, _, eW, _, _, _, .F _ => by subst eW; rfl
    | _, _, _, _, _, _, _, _, _, h, h', N, M, eW, e, hr, _, .eval g t => by
        subst eW
        have k₁ := eq_of_heq (Func.move_subst h h' N M rfl e hr g)
        have k₂ := eq_of_heq (Term.move_subst h h' N M rfl e hr t)
        simp only [Func.move, Func.subst]
        rw [k₁, k₂]

  /-- ⭐⭐**Moving commutes with substitution**, when the entries correspond. -/
  theorem Term.move_subst {θ θ' : Subst σ} :
      ∀ {V W V' W' W'' : View} {π ρ : Pos → Pos} {μ ν : Root → Name}
        (h : θ.On V W) (h' : θ'.On V' W'') (N : V.Moves π V' μ) (M : W.Moves ρ W' ν),
        W' = W'' → (∀ p, V.tree.Has p → π p = ρ p) →
        (∀ r, V.tree.HasRoot r → SubE.Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩)) →
        ∀ {T : Ty} (t : Term σ V T),
          HEq (Term.move M (Term.subst h t)) (Term.subst h' (Term.move N t))
    | V, _, _, _, _, _, _, _, _, h, h', N, M, eW, e, hr, _, .var v hv => by
        subst eW
        exact heq_of_eq ((SubE.Moved.at hr e (V.good.ref hv.2).1).toTerm M _ _)
    | _, _, _, _, _, _, _, _, _, h, h', N, M, eW, e, hr, _, .func g => by
        subst eW
        have k := eq_of_heq (Func.move_subst h h' N M rfl e hr g)
        simp only [Term.move, Term.subst]
        rw [k]
    | _, _, _, _, _, _, _, _, _, _, _, _, _, eW, _, _, _, .unit => by subst eW; rfl
    | _, _, _, _, _, _, _, _, _, h, h', N, M, eW, e, hr, _, .pair t s => by
        subst eW
        exact Term.pair_heq (Ty.move_congr_pos (fun p hp => (e p hp).symm) (Term.suppTy t))
          (Ty.move_congr_pos (fun p hp => (e p hp).symm) (Term.suppTy s))
          (Term.move_subst h h' N M rfl e hr t) (Term.move_subst h h' N M rfl e hr s)
    | _, _, _, _, _, _, _, _, _, h, h', N, M, eW, e, hr, _, .nutm t => by
        subst eW
        have e' := h.agree_child h' e
        refine (Term.move_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.nutm_heq ?_ (Term.move_subst h.child h'.child N.child M.child rfl e'
            (h.moved_child hr) t)).trans
            ((Term.cast_heq _ _).symm.trans
              (Term.subst_cast_heq h' _ (Term.nutm (Term.move N.child t))).symm)))
        exact Ty.move_congr_pos (fun p hp => (e' p hp).symm) (Term.suppTy t)
    | V, _, _, _, _, _, _, _, _, h, h', N, M, eW, e, hr, _, .atm t ha u => by
        subst eW
        have et := (e t ha.has.2).symm
        simp only [Term.move, Term.subst]
        exact Term.atm_heq et (Ty.move_congr_pos (fun p hp => (e p hp).symm)
            (Term.suppTy (V := V.at t ha.has.2) u)) _ _
          (Term.move_subst (V := V.at t ha.has.2) _ _ _ _ (View.at_congr et _ _) e hr u)
    | V, W, V', W', _, π, ρ, μ, ν, h, h', N, M, eW, e, hr, _, .diatm (A := A) x hx hA u => by
        subst eW
        have e' := h.agree_child h' e
        have ex : ((θ.at x).held).move ρ ν = (θ'.at (x.move π μ)).held := hx.elim fun _ hX =>
          ((SubE.Moved.at hr e (V.good.ref hX.2).1).held (h.fits hX)).symm
        have hx' : ∃ X, V'.Ty (x.move π μ) (.dia X) := hx.elim fun _ hX => ⟨_, N.ty hX⟩
        have hm : (V.diaBody x hx).Moves (upd π V.c V'.c) (V'.diaBody (x.move π μ) hx') μ :=
          (N.child.at' V.c V.child_has_c (upd_self _ _ _) V'.child_has_c).openW' _ _
            (hx.elim fun _ hX => N.contC_move hX) _
        have hA₁ : V'.child.tree.WfTy V'.c (A.move (upd π V.c V'.c) μ) := by
          have := hA.move N.child.tree V.child.good V'.child.good V.child_has_c
          rwa [upd_self] at this
        have hA₂ : W'.child.tree.WfTy W'.c (A.move (upd π V.c V'.c) μ) := by
          rw [h'.c]
          exact hA₁.subst h'.child.ok V'.child.good W'.child.good V'.child_has_c
        refine (Term.move_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.diatm_heq ex ?_ _ _ _ hA₂
            (Term.move_subst (V := V.diaBody x hx) (h.diaBody hx (h.held hx))
              (h'.diaBody hx' (h'.held hx')) hm _ (View.diaBody_congr ex _ _)
              (fun p hp => e' p (Tree.has_openW (L := V.child.tree) (y := V.contC x) hp))
              (fun r hr' => h.moved_child (W' := W') hr r
                (Tree.hasRoot_openW (L := V.child.tree) (y := V.contC x) hr')) u)).trans ?_))
        · exact Ty.move_congr_pos (fun p hp => (e' p hp).symm)
            (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u))
        · exact (Term.cast_heq _ _).symm.trans
            (Term.subst_cast_heq h' _ (Term.diatm (x.move π μ) hx' hA₁ (Term.move hm u))).symm
end

theorem Rel.move_subst {θ θ' : Subst σ} :
    ∀ {V W V' W' W'' : View} {π ρ : Pos → Pos} {μ ν : Root → Name}
      (h : θ.On V W) (h' : θ'.On V' W'') (N : V.Moves π V' μ) (M : W.Moves ρ W' ν),
      W' = W'' → (∀ p, V.tree.Has p → π p = ρ p) →
      (∀ r, V.tree.HasRoot r → SubE.Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩)) →
      ∀ {n : ℕ} (g : Rel σ V n), HEq (Rel.move M (Rel.subst h g)) (Rel.subst h' (Rel.move N g))
  | _, _, _, _, _, _, _, _, _, _, _, _, _, eW, _, _, _, .R _ => by subst eW; rfl
  | _, _, _, _, _, _, _, _, _, h, h', N, M, eW, e, hr, _, .eval g t => by
      subst eW
      have k₁ := eq_of_heq (Rel.move_subst h h' N M rfl e hr g)
      have k₂ := eq_of_heq (Term.move_subst h h' N M rfl e hr t)
      simp only [Rel.move, Rel.subst]
      rw [k₁, k₂]

/-- Corresponding entries under a binder: the new slots correspond. -/
theorem Subst.OnC.moved_under {θ θ' : Subst σ} {π ρ : Pos → Pos} {μ ν : Root → Name}
    {Γ Δ Γ' Δ' : Ctx} (N : Γ.Moves π Γ' μ) (M : Δ.Moves ρ Δ' ν) (hf : Γ.focus = Δ.focus)
    (e : ∀ p, Γ.tree.Has p → π p = ρ p)
    (hr : ∀ r, Γ.tree.HasRoot r → SubE.Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩))
    (T : Ty) (hT : Γ.toView.WfTy T) :
    ∀ r, (Γ.bind T hT).tree.HasRoot r → SubE.Moved ρ ν ((θ.under Γ.focus Γ.sd Δ.sd).root r)
      ((θ'.under Γ'.focus Γ'.sd Δ'.sd).root ⟨π r.pos, μ r⟩) := by
  intro r hr'
  unfold Subst.under
  rcases Ctx.hasRoot_bind hr' with rfl | ht
  · have es : (⟨π Γ.focus, μ ⟨Γ.focus, .bnd Γ.sd⟩⟩ : Root) = ⟨Γ'.focus, .bnd Γ'.sd⟩ := by
      rw [N.view.tree.bnd, N.sd, ← N.view.focus]
    rw [Subst.set_self, es, Subst.set_self]
    refine .ren _ ?_
    simp only [Addr.move]
    rw [M.view.tree.bnd, ← M.sd, N.view.focus, e _ Γ.here, hf]
  · have hne : r ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := fun e' => Tree.not_hasRoot_slot
      (Tree.slotsBelow_nextSlot _) Γ.focus (e' ▸ ht)
    have hne' : (⟨π r.pos, μ r⟩ : Root) ≠ ⟨Γ'.focus, .bnd Γ'.sd⟩ := fun e' =>
      Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ'.tree) Γ'.focus
        (e' ▸ N.view.tree.hasRoot ht)
    rw [Subst.set_ne hne, Subst.set_ne hne']
    exact hr r ht

/-- ⭐⭐**Moving commutes with substitution** in formulas: the source moved along `π`, the target
    along `ρ` (the same map on the source's positions), when every root's entry corresponds to the
    entry of its image. -/
theorem WFF.move_subst :
    ∀ {Γ Δ Γ' Δ' Δ'' : Ctx} {θ θ' : Subst σ} {π ρ : Pos → Pos} {μ ν : Root → Name}
      (h : θ.OnC Γ Δ) (h' : θ'.OnC Γ' Δ'') (N : Γ.Moves π Γ' μ) (M : Δ.Moves ρ Δ' ν),
      Δ' = Δ'' → (∀ p, Γ.tree.Has p → π p = ρ p) →
      (∀ r, Γ.tree.HasRoot r → SubE.Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩)) →
      ∀ φ : WFF σ Γ, HEq ((WFF.subst h φ).move M) (WFF.subst h' (φ.move N))
  | _, _, _, _, _, _, _, _, _, _, _, h, h', N, M, eΔ, e, hr, .atom r => by
      subst eΔ
      simp only [WFF.subst, WFF.move]
      rw [eq_of_heq (Rel.move_subst h.view h'.view N.view M.view rfl e hr r)]
  | _, _, _, _, _, _, _, _, _, _, _, h, h', N, M, eΔ, e, hr, .eq s t => by
      subst eΔ
      simp only [WFF.subst, WFF.move]
      rw [eq_of_heq (Term.move_subst h.view h'.view N.view M.view rfl e hr s),
        eq_of_heq (Term.move_subst h.view h'.view N.view M.view rfl e hr t)]
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eΔ, _, _, .top => by subst eΔ; rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eΔ, _, _, .bot => by subst eΔ; rfl
  | _, _, _, _, _, _, _, _, _, _, _, h, h', N, M, eΔ, e, hr, .and φ ψ => by
      subst eΔ
      simp only [WFF.subst, WFF.move]
      rw [eq_of_heq (WFF.move_subst h h' N M rfl e hr φ),
        eq_of_heq (WFF.move_subst h h' N M rfl e hr ψ)]
  | _, _, _, _, _, _, _, _, _, _, _, h, h', N, M, eΔ, e, hr, .or φ ψ => by
      subst eΔ
      simp only [WFF.subst, WFF.move]
      rw [eq_of_heq (WFF.move_subst h h' N M rfl e hr φ),
        eq_of_heq (WFF.move_subst h h' N M rfl e hr ψ)]
  | _, _, _, _, _, _, _, _, _, _, _, h, h', N, M, eΔ, e, hr, .imp φ ψ => by
      subst eΔ
      simp only [WFF.subst, WFF.move]
      rw [eq_of_heq (WFF.move_subst h h' N M rfl e hr φ),
        eq_of_heq (WFF.move_subst h h' N M rfl e hr ψ)]
  | Γ, _, _, _, _, _, _, _, _, μ, ν, h, h', N, M, eΔ, e, hr, .all T hT φ => by
      subst eΔ
      have eT := Ty.move_congr_pos (ν := ν) (ν' := μ) (fun p hp => (e p hp).symm)
        (hT.supp Γ.good Γ.here)
      simp only [WFF.subst, WFF.move]
      exact heq_of_eq (WFF.all_congr eT _ _ (WFF.move_subst _ _ _ _ (Ctx.bind_congr eT _ _)
        (fun p hp => e p ((Tree.sk_modify (Layer.bindF Γ.sd T) (fun _ => rfl)
          Γ.tree Γ.focus).2.has p hp))
        (Subst.OnC.moved_under N M h.view.focus.symm e hr T hT) φ))
  | Γ, _, _, _, _, _, _, _, _, μ, ν, h, h', N, M, eΔ, e, hr, .ex T hT φ => by
      subst eΔ
      have eT := Ty.move_congr_pos (ν := ν) (ν' := μ) (fun p hp => (e p hp).symm)
        (hT.supp Γ.good Γ.here)
      simp only [WFF.subst, WFF.move]
      exact heq_of_eq (WFF.ex_congr eT _ _ (WFF.move_subst _ _ _ _ (Ctx.bind_congr eT _ _)
        (fun p hp => e p ((Tree.sk_modify (Layer.bindF Γ.sd T) (fun _ => rfl)
          Γ.tree Γ.focus).2.has p hp))
        (Subst.OnC.moved_under N M h.view.focus.symm e hr T hT) φ))
  | Γ, Δ, Γ', Δ', _, θ, θ', π, ρ, μ, ν, h, h', N, M, eΔ, e, hr, .nu m hm φ => by
      subst eΔ
      have em := (e m hm).symm
      have hc₀ : Δ.newAt m = Γ.newAt m := by
        change Δ.bd :: m = Γ.bd :: m
        rw [h.view.bd]
      have hc : Γ'.newAt (π m) = Δ'.newAt (ρ m) := by
        change Γ'.bd :: π m = Δ'.bd :: ρ m
        rw [h'.view.bd, em]
      have e' : ∀ p, (Γ.nu m hm).tree.Has p →
          upd π (Γ.newAt m) (Γ'.newAt (π m)) p = upd ρ (Δ.newAt m) (Δ'.newAt (ρ m)) p := by
        rw [hc₀]
        exact upd_agree e hc false
      have hr' : ∀ r, (Γ.nu m hm).tree.HasRoot r → SubE.Moved (upd ρ (Δ.newAt m) (Δ'.newAt (ρ m)))
          ν (θ.root r) (θ'.root ⟨upd π (Γ.newAt m) (Γ'.newAt (π m)) r.pos, μ r⟩) := by
        intro r hr'
        have ht := Tree.hasRoot_add hr'
        rw [upd_ne (Γ.toView.ne_newAt ht.has m)]
        exact (hr r ht).congr (h.view.ok.rootIn Δ.good ht) fun q hq =>
          (upd_ne (Δ.toView.ne_newAt hq m)).symm
      simp only [WFF.subst, WFF.move]
      exact heq_of_eq (WFF.nu_congr em _ _ (WFF.move_subst _ _ _ _ (Ctx.nu_congr em _ _) e'
        hr' φ))
  | Γ, _, _, _, _, _, _, _, _, _, _, h, h', N, M, eΔ, e, hr, .goto t ha φ => by
      subst eΔ
      have et := (e t ha.has.2).symm
      simp only [WFF.subst, WFF.move]
      exact heq_of_eq (WFF.goto_congr et _ _ (WFF.move_subst (Γ := Γ.goto t ha) _ _ _ _
        (Ctx.goto_congr et _ _) e hr φ))
  | Γ, Δ, _, _, _, θ, θ', π, ρ, μ, ν, h, h', N, M, eΔ, e, hr, .opn y hy φ => by
      subst eΔ
      have ew : (θ.wit y).move ρ ν = θ'.wit (y.move π μ) := hy.elim fun _ hX =>
        ((SubE.Moved.at hr e (Γ.good.wit' hX).1).wIdx
          (h.view.ok.fitsW Γ.good Δ.good hX)).symm
      simp only [WFF.subst, WFF.move]
      exact heq_of_eq (WFF.opn_congr ew _ _ (WFF.move_subst _ _ _ _ (Ctx.openW_congr ew _ _)
        (fun p hp => e p (Tree.has_openW hp)) (fun r hr' => hr r (Tree.hasRoot_openW hr')) φ))

end MoveSubst

/-! ## Instantiation along a map -/

/-- The source's slot goes to the target's. -/
theorem Ctx.Moves.slot {ρ : Pos → Pos} {ν : Root → Name} {Γ Γ' : Ctx} (M : Γ.Moves ρ Γ' ν) :
    (⟨ρ Γ.focus, ν ⟨Γ.focus, .bnd Γ.sd⟩⟩ : Root) = ⟨Γ'.focus, .bnd Γ'.sd⟩ := by
  rw [M.view.tree.bnd, M.sd, ← M.view.focus]

/-- ⭐⭐**Moving commutes with instantiation.** -/
theorem WFF.move_inst {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (M : Γ.Moves ρ Γ' ν)
    {T : Ty} {hT : Γ.toView.WfTy T} (hT' : Γ'.toView.WfTy (T.move ρ ν))
    (φ : WFF σ (Γ.bind T hT)) (t : Term σ Γ.toView T) :
    WFF.move M (φ.inst t) = (φ.move (M.bind T hT hT')).inst (t.move M.view) := by
  refine eq_of_heq (WFF.move_subst _ _ (M.bind T hT hT') M rfl (fun _ _ => rfl) ?_ φ)
  intro r hr
  unfold Subst.inst
  rcases Ctx.hasRoot_bind hr with rfl | ht
  · rw [Subst.set_self, M.slot, Subst.set_self]
    exact .tm t M.view (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · have hne : r ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := fun e' => Tree.not_hasRoot_slot
      (Tree.slotsBelow_nextSlot _) Γ.focus (e' ▸ ht)
    have hne' : (⟨ρ r.pos, ν r⟩ : Root) ≠ ⟨Γ'.focus, .bnd Γ'.sd⟩ := fun e' =>
      Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ'.tree) Γ'.focus
        (e' ▸ M.view.tree.hasRoot ht)
    rw [Subst.set_ne hne, Subst.set_ne hne']
    exact .ren _ rfl

/-! ## A fresh root along a map -/

/-- Types carry no root names. -/
theorem Ty.move_name (ρ : Pos → Pos) (ν ν' : Root → Name) : ∀ T : Ty, T.move ρ ν = T.move ρ ν'
  | .base => rfl
  | .unit => rfl
  | .prod A B => by simp only [Ty.move]; rw [Ty.move_name ρ ν ν' A, Ty.move_name ρ ν ν' B]
  | .nu B => by simp only [Ty.move]; rw [Ty.move_name ρ ν ν' B]
  | .at _ A => by simp only [Ty.move]; rw [Ty.move_name ρ ν ν' A]
  | .dia A => by simp only [Ty.move]; rw [Ty.move_name ρ ν ν' A]

/-- A move depends on the names only at roots. -/
theorem Tree.Moves.rename {ρ : Pos → Pos} {ν ν' : Root → Name} {L L' : Tree} {bd : ℕ}
    (h : Tree.Moves ρ L L' ν) (hg : L.Good bd) (hn : ∀ r, L.HasRoot r → ν' r = ν r)
    (hb : ∀ p d, ν' ⟨p, .bnd d⟩ = .bnd d) : Tree.Moves ρ L L' ν' := by
  refine ⟨fun p ℓ hℓ => ?_, h.up, hb⟩
  obtain ⟨ℓ', hℓ', hm⟩ := h.layer p ℓ hℓ
  refine ⟨ℓ', hℓ', ⟨fun n T hT => ?_, fun d T hT => ?_, fun y hy => ?_, hm.frozen⟩⟩
  · obtain ⟨m, e, e'⟩ := hm.entries n T hT
    have hr : L.HasRoot ⟨p, .free n⟩ := ⟨T, by rw [Tree.entry_eq, hℓ]; exact hT⟩
    exact ⟨m, (hn _ hr).trans e, Ty.move_name ρ ν ν' T ▸ e'⟩
  · exact Ty.move_name ρ ν ν' T ▸ hm.slots d T hT
  · obtain ⟨_, hX⟩ := (hg.opened p ℓ hℓ y hy).2
    rw [Addr.move_congr (ν := ν') (ν' := ν) (fun _ _ => rfl) (fun r hr => ⟨rfl, hn r hr⟩)
      (hg.wit' hX).1]
    exact hm.opened y hy

/-- A change of one layer, and of its image, knowing the image's layer. -/
theorem Tree.Moves.modifyAt {ρ : Pos → Pos} {ν : Root → Name} {L L' : Tree}
    (h : Tree.Moves ρ L L' ν) (p : Pos) {f f' : Layer → Layer}
    (hk : ∀ ℓ, (f ℓ).frozen = ℓ.frozen) (hk' : ∀ ℓ, (f' ℓ).frozen = ℓ.frozen)
    (hf : ∀ ℓ ℓ' : Layer, L.at p = some ℓ → L'.at (ρ p) = some ℓ' → ℓ.Moves ρ ν p ℓ' →
      (f ℓ).Moves ρ ν p (f' ℓ'))
    (hg : ∀ (q : Pos) (ℓ ℓ' : Layer), L.at q = some ℓ → ℓ.Moves ρ ν q ℓ' →
      ℓ.Moves ρ ν q (f' ℓ')) :
    Tree.Moves ρ (L.modify f p) (L'.modify f' (ρ p)) ν := by
  have hs := (Tree.sk_modify f hk L p).2
  have hs' := (Tree.sk_modify f' hk' L' (ρ p)).1
  refine ⟨fun q ℓ hq => ?_, fun q b hq hb => hs'.arrow (h.up q b (hs.has q hq) (hs.has _ hb)),
    h.bnd⟩
  rw [Tree.at_modify] at hq ⊢
  by_cases e : q = p
  · subst e
    rw [if_pos rfl] at hq ⊢
    cases hℓ : L.at q with
    | none => rw [hℓ] at hq; cases hq
    | some ℓ₀ =>
        rw [hℓ] at hq
        cases hq
        obtain ⟨ℓ', hℓ', hm⟩ := h.layer q ℓ₀ hℓ
        rw [hℓ']
        exact ⟨_, rfl, hf _ _ hℓ hℓ' hm⟩
  · rw [if_neg e] at hq
    obtain ⟨ℓ', hℓ', hm⟩ := h.layer q ℓ hq
    split_ifs with e'
    · rw [← e', hℓ']; exact ⟨_, rfl, hg q _ _ hq hm⟩
    · exact ⟨ℓ', hℓ', hm⟩

/-- An entry found in a layer is found with more entries after it. -/
theorem Layer.entries_addE {ℓ : Layer} {T U : Ty} {m : ℕ} (e : ℓ.entries[m]? = some U) :
    (ℓ.addE T).entries[m]? = some U := by
  change (ℓ.entries ++ [T])[m]? = some U
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]
  exact e

/-- ⭐**A new free root and its image**: the new root goes to the image's new root. -/
theorem Tree.Moves.addEntry {ρ : Pos → Pos} {ν ν' : Root → Name} {L L' : Tree} {bd : ℕ}
    (h : Tree.Moves ρ L L' ν) (hg : L.Good bd) {p : Pos} {ℓ ℓ' : Layer} (hℓ : L.at p = some ℓ)
    (hℓ' : L'.at (ρ p) = some ℓ') (T : Ty)
    (hν : ν' ⟨p, .free ℓ.entries.length⟩ = .free ℓ'.entries.length)
    (hn : ∀ r, r ≠ ⟨p, .free ℓ.entries.length⟩ → ν' r = ν r) :
    Tree.Moves ρ (L.modify (Layer.addE T) p) (L'.modify (Layer.addE (T.move ρ ν)) (ρ p)) ν' := by
  have hnr : ∀ r, L.HasRoot r → ν' r = ν r := fun r hr => hn r fun e => by
    subst e
    obtain ⟨U, hU⟩ := hr
    rw [Tree.entry_eq, hℓ] at hU
    change ℓ.entries[ℓ.entries.length]? = some U at hU
    rw [List.getElem?_eq_none (Nat.le_refl _)] at hU
    cases hU
  have h' := h.rename hg hnr fun q d => (hn _ fun e => by cases e).trans (h.bnd q d)
  rw [Ty.move_name ρ ν ν' T]
  refine h'.modifyAt p (fun _ => rfl) (fun _ => rfl) (fun ℓ₀ ℓ₀' h0 h0' hm => ?_)
    fun q ℓ₀ ℓ₀' _ hm => ⟨fun n U hU => (hm.entries n U hU).imp fun _ e =>
      ⟨e.1, Layer.entries_addE e.2⟩, hm.slots, hm.opened, hm.frozen⟩
  rw [hℓ] at h0
  rw [hℓ'] at h0'
  cases h0
  cases h0'
  refine ⟨fun n U hU => ?_, hm.slots, hm.opened, hm.frozen⟩
  change (ℓ.entries ++ [T])[n]? = some U at hU
  by_cases hk : n < ℓ.entries.length
  · rw [List.getElem?_append_left hk] at hU
    exact (hm.entries n U hU).imp fun _ e => ⟨e.1, Layer.entries_addE e.2⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hk)] at hU
    cases h0 : n - ℓ.entries.length with
    | succ j =>
        rw [h0] at hU
        cases hU
    | zero =>
        rw [h0] at hU
        cases hU
        have hn' : n = ℓ.entries.length :=
          Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) (Nat.le_of_not_lt hk)
        subst hn'
        refine ⟨_, hν, ?_⟩
        change (ℓ'.entries ++ [_])[ℓ'.entries.length]? = _
        exact List.getElem?_concat_length ..

/-- The names along a map into a context with a new free root: the new root goes to the image's
    new root. -/
def Ctx.freshNames (Γ Γ' : Ctx) (ν : Root → Name) : Root → Name := fun r =>
  if r = Γ.newRoot then .free Γ'.nextEntry else ν r

theorem Ctx.freshNames_ne {Γ Γ' : Ctx} {ν : Root → Name} {r : Root} (hr : Γ.tree.HasRoot r) :
    Γ.freshNames Γ' ν r = ν r :=
  if_neg fun (e : r = Γ.newRoot) => Γ.not_hasRoot_newRoot (e ▸ hr)

/-- ⭐**Into a new free root**: it goes to the image's new root. -/
theorem Ctx.Moves.addEntry {ρ : Pos → Pos} {ν : Root → Name} {Γ Γ' : Ctx} (h : Γ.Moves ρ Γ' ν)
    (T : Ty) (hT : Γ.toView.WfTy T) (hT' : Γ'.toView.WfTy (T.move ρ ν)) :
    (Γ.addEntry T hT).Moves ρ (Γ'.addEntry (T.move ρ ν) hT') (Γ.freshNames Γ' ν) := by
  obtain ⟨ℓ, hℓ⟩ := Γ.here
  obtain ⟨ℓ', hℓ', -⟩ := h.view.tree.layer _ ℓ hℓ
  have hn : Γ.nextEntry = ℓ.entries.length := by
    unfold Ctx.nextEntry View.nextEntry
    rw [hℓ]
    rfl
  have hn' : Γ'.nextEntry = ℓ'.entries.length := by
    unfold Ctx.nextEntry View.nextEntry
    rw [h.view.focus, hℓ']
    rfl
  refine ⟨⟨h.view.focus, ?_⟩,
    (Γ.inc_addEntry T hT).sd.symm.trans (h.sd.trans (Γ'.inc_addEntry _ hT').sd)⟩
  change Tree.Moves ρ (Γ.tree.modify (Layer.addE T) Γ.focus)
    (Γ'.tree.modify (Layer.addE (T.move ρ ν)) Γ'.focus) _
  rw [h.view.focus]
  refine h.view.tree.addEntry Γ.good hℓ hℓ' T ?_ fun r hr => ?_
  · unfold Ctx.freshNames
    rw [← hn, if_pos rfl, hn']
  · unfold Ctx.freshNames
    rw [← hn] at hr
    exact if_neg hr

/-- ⭐⭐**Moving commutes with taking a fresh root.** -/
theorem WFF.move_instFresh {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (M : Γ.Moves ρ Γ' ν)
    {T : Ty} {hT : Γ.toView.WfTy T} (hT' : Γ'.toView.WfTy (T.move ρ ν))
    (φ : WFF σ (Γ.bind T hT)) :
    WFF.move (M.addEntry T hT hT') φ.instFresh = (φ.move (M.bind T hT hT')).instFresh := by
  refine eq_of_heq (WFF.move_subst _ _ (M.bind T hT hT') (M.addEntry T hT hT') rfl
    (fun _ _ => rfl) ?_ φ)
  intro r hr
  unfold Subst.inst
  rcases Ctx.hasRoot_bind hr with rfl | ht
  · rw [Subst.set_self, M.slot, Subst.set_self]
    refine .ren _ ?_
    simp only [Addr.move]
    unfold Ctx.freshNames
    rw [if_pos rfl, M.view.focus]
  · have hne : r ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := fun e' => Tree.not_hasRoot_slot
      (Tree.slotsBelow_nextSlot _) Γ.focus (e' ▸ ht)
    have hne' : (⟨ρ r.pos, ν r⟩ : Root) ≠ ⟨Γ'.focus, .bnd Γ'.sd⟩ := fun e' =>
      Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ'.tree) Γ'.focus
        (e' ▸ M.view.tree.hasRoot ht)
    rw [Subst.set_ne hne, Subst.set_ne hne']
    refine .ren _ ?_
    simp only [Addr.move]
    rw [Ctx.freshNames_ne ht]

/-- A body with its new branch abstracted, moved and opened at `l`: the branch sent to `l`. -/
theorem Ty.abst_move_inst {V : View} {B : Ty}
    (hX : (B.abst 0 V.c).Supp V.tree.Has V.tree.HasRoot 1) (ρ : Pos → Pos) (ν : Root → Name)
    (l : Pos) : ((B.abst 0 V.c).move ρ ν).inst 0 l = B.move (upd ρ V.c l) ν := by
  conv_rhs => rw [← Ty.inst_abst 0 V.c B]
  rw [Ty.inst_move, upd_self]
  congr 1
  exact Ty.move_congr_pos (fun q hq => (upd_ne (V.ne_newAt hq V.focus)).symm) hX

end V14
