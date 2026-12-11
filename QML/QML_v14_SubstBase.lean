import QML.QML_v14_MoveTerm

/-!
# QML v14 — substitution: entries, and types

As V13's `QML_v13_Subst` (its first half), with two changes that V14's types force.

* ⭐**Types are substituted** (`Ty.subst`): a type mentions addresses (`◇⁰_y B`), and `y` goes to
  its image's witness (`Subst.wit`).  Nothing else in a type changes: positions stay.
* ⭐**An entry's map sends positions to world references** (`f : Pos → WRef`).  An address inside
  a type may step at a bound world (`x.dia ▢0` under a `ν`), and a step into an entry records where
  the entry's own new branch goes.  In terms and formulas every such reference is free, and the
  entry is moved where it is used, as in V13.

The rest mirrors V13: an entry for every root; the entries of other addresses computed along the
steps, with modal β at `nutm` and `diatm`.

* ⭐**Substitution commutes with opening and closing** (`Ty.subst_wmap`): both act on references
  only, and an entry's references are mapped along (`SubE.Mapped`).  What a substitution itself
  holds must be left alone (`SubE.Clean`): free positions, none of them the closed one.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Maps into world references -/

/-- The position of a free reference (a bound one has none: `[]` stands in). -/
def WRef.toPos : WRef → Pos
  | .free p => p
  | .bnd _ => []

/-- A map of positions into references, changed at one position. -/
def updW (f : Pos → WRef) (a : Pos) (w : WRef) : Pos → WRef := fun p => if p = a then w else f p

theorem updW_self (f : Pos → WRef) (a : Pos) (w : WRef) : updW f a w a = w := if_pos rfl

theorem updW_ne {f : Pos → WRef} {a p : Pos} {w : WRef} (h : p ≠ a) : updW f a w p = f p :=
  if_neg h

/-- A reference, its free position sent along `f`. -/
def WRef.mapW (f : Pos → WRef) : WRef → WRef
  | .free p => f p
  | .bnd i => .bnd i

def Step.mapW (f : Pos → WRef) : Step → Step
  | .app w => .app (w.mapW f)
  | .at w => .at (w.mapW f)
  | .dia w => .dia (w.mapW f)
  | s => s

/-- ⭐**An address mapped into references**: its steps' positions sent along `f`, its root to the
    position `f` gives it, renamed by `ν`. -/
def Addr.mapW (f : Pos → WRef) (ν : Root → Name) : Addr → Addr
  | .root r => .root ⟨(f r.pos).toPos, ν r⟩
  | .step v s => .step (v.mapW f ν) (s.mapW f)

/-- Into free references, mapping is moving. -/
theorem Addr.mapW_free (ρ : Pos → Pos) (ν : Root → Name) :
    ∀ v : Addr, v.mapW (fun q => .free (ρ q)) ν = v.move ρ ν
  | .root _ => rfl
  | .step v s => by
      rw [Addr.mapW, Addr.move, Addr.mapW_free ρ ν v]
      cases s with
      | app w => cases w <;> rfl
      | «at» w => cases w <;> rfl
      | dia w => cases w <;> rfl
      | fst => rfl
      | snd => rfl
      | opn => rfl

/-- A mapped address depends only on where its positions go. -/
theorem Addr.mapW_congr {f f' : Pos → WRef} {ν : Root → Name} {P : Pos → Prop} {Q : Root → Prop}
    (h : ∀ q, P q → f q = f' q) (hQ : ∀ r, Q r → P r.pos) :
    ∀ {v : Addr}, v.Supp P Q 0 → v.mapW f ν = v.mapW f' ν
  | .root r, hv => by simp only [Addr.mapW, h _ (hQ r hv)]
  | .step v s, hv => by
      have ih := Addr.mapW_congr (ν := ν) h hQ hv.1
      cases s with
      | fst => simp only [Addr.mapW, Step.mapW, ih]
      | snd => simp only [Addr.mapW, Step.mapW, ih]
      | opn => simp only [Addr.mapW, Step.mapW, ih]
      | app w =>
          cases w with
          | free q => simp only [Addr.mapW, Step.mapW, WRef.mapW, ih, h q hv.2]
          | bnd i => exact absurd hv.2 (Nat.not_lt_zero i)
      | «at» w =>
          cases w with
          | free q => simp only [Addr.mapW, Step.mapW, WRef.mapW, ih, h q hv.2]
          | bnd i => exact absurd hv.2 (Nat.not_lt_zero i)
      | dia w =>
          cases w with
          | free q => simp only [Addr.mapW, Step.mapW, WRef.mapW, ih, h q hv.2]
          | bnd i => exact absurd hv.2 (Nat.not_lt_zero i)

/-! ## Acting on the references of an address -/

def Step.wmap (g : WRef → WRef) : Step → Step
  | .app w => .app (g w)
  | .at w => .at (g w)
  | .dia w => .dia (g w)
  | s => s

/-- ⭐**An address with `g` applied to its steps' references**; the root stays.  Opening and
    closing are such maps. -/
def Addr.wmap (g : WRef → WRef) : Addr → Addr
  | .root r => .root r
  | .step v s => .step (v.wmap g) (s.wmap g)

theorem Addr.inst_eq_wmap (k : ℕ) (p : Pos) : ∀ v : Addr, v.inst k p = v.wmap (WRef.inst k p)
  | .root _ => rfl
  | .step v s => by
      rw [Addr.inst, Addr.wmap, Addr.inst_eq_wmap k p v]
      cases s <;> rfl

theorem Addr.abst_eq_wmap (k : ℕ) (p : Pos) : ∀ v : Addr, v.abst k p = v.wmap (WRef.abst k p)
  | .root _ => rfl
  | .step v s => by
      rw [Addr.abst, Addr.wmap, Addr.abst_eq_wmap k p v]
      cases s <;> rfl

theorem Addr.rt_wmap (g : WRef → WRef) : ∀ v : Addr, (v.wmap g).rt = v.rt
  | .root _ => rfl
  | .step v _ => Addr.rt_wmap g v

theorem Addr.Supp.rt {P : Pos → Prop} {Q : Root → Prop} {k : ℕ} :
    ∀ {v : Addr}, v.Supp P Q k → Q v.rt
  | .root _, h => h
  | .step v _, h => Addr.Supp.rt (v := v) h.1

/-- An address whose positions `g` fixes, with no bound references, is fixed by `g`. -/
theorem Addr.wmap_fix {g : WRef → WRef} {P : Pos → Prop} {Q : Root → Prop}
    (hg : ∀ p, P p → g (.free p) = .free p) : ∀ {v : Addr}, v.Supp P Q 0 → v.wmap g = v
  | .root _, _ => rfl
  | .step v s, hv => by
      have ih := Addr.wmap_fix hg hv.1
      cases s with
      | fst => simp only [Addr.wmap, Step.wmap, ih]
      | snd => simp only [Addr.wmap, Step.wmap, ih]
      | opn => simp only [Addr.wmap, Step.wmap, ih]
      | app w =>
          cases w with
          | free q => simp only [Addr.wmap, Step.wmap, ih, hg q hv.2]
          | bnd i => exact absurd hv.2 (Nat.not_lt_zero i)
      | «at» w =>
          cases w with
          | free q => simp only [Addr.wmap, Step.wmap, ih, hg q hv.2]
          | bnd i => exact absurd hv.2 (Nat.not_lt_zero i)
      | dia w =>
          cases w with
          | free q => simp only [Addr.wmap, Step.wmap, ih, hg q hv.2]
          | bnd i => exact absurd hv.2 (Nat.not_lt_zero i)

/-- ⭐**`g` after a map is the map followed by `g`**, on an address of free references whose roots
    `g` leaves where they are. -/
theorem Addr.wmap_mapW {g : WRef → WRef} {f f' : Pos → WRef} {ν : Root → Name} {P : Pos → Prop}
    {Q : Root → Prop} (hf : ∀ q, P q → f' q = g (f q))
    (hr : ∀ r, Q r → P r.pos ∧ ∃ p, f r.pos = .free p ∧ g (.free p) = .free p) :
    ∀ {v : Addr}, v.Supp P Q 0 → (v.mapW f ν).wmap g = v.mapW f' ν
  | .root r, hv => by
      obtain ⟨hP, p, e, hg⟩ := hr r hv
      simp only [Addr.mapW, Addr.wmap, hf _ hP, e, hg]
  | .step v s, hv => by
      have ih := Addr.wmap_mapW (ν := ν) hf hr hv.1
      cases s with
      | fst => simp only [Addr.mapW, Addr.wmap, Step.mapW, Step.wmap, ih]
      | snd => simp only [Addr.mapW, Addr.wmap, Step.mapW, Step.wmap, ih]
      | opn => simp only [Addr.mapW, Addr.wmap, Step.mapW, Step.wmap, ih]
      | app w =>
          cases w with
          | free q => simp only [Addr.mapW, Addr.wmap, Step.mapW, Step.wmap, WRef.mapW, ih,
              hf q hv.2]
          | bnd i => exact absurd hv.2 (Nat.not_lt_zero i)
      | «at» w =>
          cases w with
          | free q => simp only [Addr.mapW, Addr.wmap, Step.mapW, Step.wmap, WRef.mapW, ih,
              hf q hv.2]
          | bnd i => exact absurd hv.2 (Nat.not_lt_zero i)
      | dia w =>
          cases w with
          | free q => simp only [Addr.mapW, Addr.wmap, Step.mapW, Step.wmap, WRef.mapW, ih,
              hf q hv.2]
          | bnd i => exact absurd hv.2 (Nat.not_lt_zero i)

/-! ## Acting on the references of a type -/

/-- ⭐**A type with `g k` applied to its references at binder depth `k`.** -/
def Ty.wmap (g : ℕ → WRef → WRef) : ℕ → Ty → Ty
  | _, .base => .base
  | _, .unit => .unit
  | k, .prod A B => .prod (A.wmap g k) (B.wmap g k)
  | k, .nu B => .nu (B.wmap g (k + 1))
  | k, .at w A => .at (g k w) (A.wmap g k)
  | k, .opn y B => .opn (y.wmap (g k)) (B.wmap g k)
  | k, .dia A => .dia (A.wmap g (k + 1))

theorem Ty.inst_eq_wmap (p : Pos) : ∀ (k : ℕ) (A : Ty), A.inst k p = A.wmap (WRef.inst · p) k
  | _, .base => rfl
  | _, .unit => rfl
  | k, .prod A B => by rw [Ty.inst, Ty.wmap, Ty.inst_eq_wmap p k A, Ty.inst_eq_wmap p k B]
  | k, .nu B => by rw [Ty.inst, Ty.wmap, Ty.inst_eq_wmap p (k + 1) B]
  | k, .at w A => by rw [Ty.inst, Ty.wmap, Ty.inst_eq_wmap p k A]
  | k, .opn y B => by rw [Ty.inst, Ty.wmap, Ty.inst_eq_wmap p k B, Addr.inst_eq_wmap]
  | k, .dia A => by rw [Ty.inst, Ty.wmap, Ty.inst_eq_wmap p (k + 1) A]

theorem Ty.abst_eq_wmap (p : Pos) : ∀ (k : ℕ) (A : Ty), A.abst k p = A.wmap (WRef.abst · p) k
  | _, .base => rfl
  | _, .unit => rfl
  | k, .prod A B => by rw [Ty.abst, Ty.wmap, Ty.abst_eq_wmap p k A, Ty.abst_eq_wmap p k B]
  | k, .nu B => by rw [Ty.abst, Ty.wmap, Ty.abst_eq_wmap p (k + 1) B]
  | k, .at w A => by rw [Ty.abst, Ty.wmap, Ty.abst_eq_wmap p k A]
  | k, .opn y B => by rw [Ty.abst, Ty.wmap, Ty.abst_eq_wmap p k B, Addr.abst_eq_wmap]
  | k, .dia A => by rw [Ty.abst, Ty.wmap, Ty.abst_eq_wmap p (k + 1) A]

/-! ## Entries -/

/-- ⭐**An entry**: nothing (`hide`), an address of the target (`ren`), a term to be mapped into
    the target (`tm`), or a possible content of the target read through a term (`body`: present
    where `z` is, with the term for content). -/
inductive SubE (σ : Signature) : Type where
  | hide
  | ren (w : Addr)
  | tm (V : View) (T : Ty) (t : Term σ V T) (f : Pos → WRef) (ν : Root → Name)
  | body (z : Addr) (V : View) (T : Ty) (t : Term σ V T) (f : Pos → WRef) (ν : Root → Name)

namespace SubE

/-- A step into a term: a pair's components; `nutm t`'s value at `w` (`t`, its new branch sent to
    `w`); `atm`'s and `opm`'s bodies; the content of `diatm x t` at `w` (`x`'s content there, read
    through `t`, the new branch sent to `w`). -/
def projTm (V : View) (f : Pos → WRef) (ν : Root → Name) :
    (T : Ty) → Term σ V T → Step → SubE σ
  | _, .pair t _, .fst => .tm V _ t f ν
  | _, .pair _ t, .snd => .tm V _ t f ν
  | _, .nutm t, .app w => .tm V.child _ t (updW f V.c w) ν
  | _, .atm _ _ t, .at _ => .tm _ _ t f ν
  | _, .opm _ _ _ t, .opn => .tm _ _ t f ν
  | _, .diatm x _ _ t, .dia w => .body ((x.mapW f ν).step (.dia w)) _ _ t (updW f V.c w) ν
  | _, _, _ => .hide

/-- ⭐**A step into an entry.** -/
def proj : SubE σ → Step → SubE σ
  | .ren w, s => .ren (.step w s)
  | .tm V T t f ν, s => projTm V f ν T t s
  | .body _ V T t f ν, s => projTm V f ν T t s
  | .hide, _ => .hide

/-- The possible content a content entry lands on. -/
def wIdx : SubE σ → Addr
  | .ren z => z
  | .body z _ _ _ _ _ => z
  | _ => .root ⟨[], .free 0⟩

/-- The possible object a term of `◇A` is built on, mapped. -/
def heldTm (V : View) (f : Pos → WRef) (ν : Root → Name) : (T : Ty) → Term σ V T → Addr
  | _, .diatm x _ _ _ => x.mapW f ν
  | _, _ => .root ⟨[], .free 0⟩

/-- The possible object an entry of `◇A` is built on. -/
def held : SubE σ → Addr
  | .ren w => w
  | .tm V T t f ν => heldTm V f ν T t
  | .body _ V T t f ν => heldTm V f ν T t
  | .hide => .root ⟨[], .free 0⟩

end SubE

/-! ## Substitutions -/

/-- ⭐**A substitution**: an entry for every root. -/
structure Subst (σ : Signature) where
  root : Root → SubE σ

namespace Subst

/-- ⭐**The entry at an address**, computed along its steps. -/
def «at» (θ : Subst σ) : Addr → SubE σ
  | .root r => θ.root r
  | .step v s => (θ.at v).proj s

/-- ⭐**Where a possible content goes.** -/
abbrev wit (θ : Subst σ) (y : Addr) : Addr := (θ.at y).wIdx

/-- The entry at an address depends only on its root's. -/
theorem at_congr {θ θ' : Subst σ} : ∀ v : Addr, θ.root v.rt = θ'.root v.rt → θ.at v = θ'.at v
  | .root _, h => h
  | .step v s, h => by
      change (θ.at v).proj s = (θ'.at v).proj s
      rw [at_congr v h]

/-- The identity. -/
def id : Subst σ := ⟨fun r => .ren (.root r)⟩

theorem at_id : ∀ v : Addr, (Subst.id : Subst σ).at v = .ren v
  | .root _ => rfl
  | .step v s => by
      change ((Subst.id : Subst σ).at v).proj s = _
      rw [at_id v]
      rfl

/-- Changed at one root. -/
def set (θ : Subst σ) (r₀ : Root) (e : SubE σ) : Subst σ where
  root r := if r = r₀ then e else θ.root r

theorem set_self (θ : Subst σ) (r₀ : Root) (e : SubE σ) : (θ.set r₀ e).root r₀ = e := if_pos rfl

theorem set_ne {θ : Subst σ} {r₀ r : Root} {e : SubE σ} (h : r ≠ r₀) :
    (θ.set r₀ e).root r = θ.root r := if_neg h

theorem at_set {θ : Subst σ} {r₀ : Root} {e : SubE σ} {v : Addr} (h : v.rt ≠ r₀) :
    (θ.set r₀ e).at v = θ.at v := at_congr v (set_ne h)

end Subst

/-! ## Substitution in types -/

/-- ⭐**A type, substituted**: every possible content it opens goes to its image's. -/
def Ty.subst (θ : Subst σ) : Ty → Ty
  | .base => .base
  | .unit => .unit
  | .prod A B => .prod (A.subst θ) (B.subst θ)
  | .nu B => .nu (B.subst θ)
  | .at w A => .at w (A.subst θ)
  | .opn y B => .opn (θ.wit y) (B.subst θ)
  | .dia A => .dia (A.subst θ)

/-- The identity leaves a type alone. -/
theorem Ty.subst_id : ∀ A : Ty, A.subst (Subst.id : Subst σ) = A
  | .base => rfl
  | .unit => rfl
  | .prod A B => by rw [Ty.subst, Ty.subst_id A, Ty.subst_id B]
  | .nu B => by rw [Ty.subst, Ty.subst_id B]
  | .at w A => by rw [Ty.subst, Ty.subst_id A]
  | .opn y B => by rw [Ty.subst, Ty.subst_id B, Subst.wit, Subst.at_id]; rfl
  | .dia A => by rw [Ty.subst, Ty.subst_id A]

/-- A substituted type depends only on the entries of the roots it mentions. -/
theorem Ty.subst_congr {θ θ' : Subst σ} {P : Pos → Prop} {Q : Root → Prop}
    (h : ∀ r, Q r → θ.root r = θ'.root r) :
    ∀ {k : ℕ} {A : Ty}, A.Supp P Q k → A.subst θ = A.subst θ'
  | _, .base, _ => rfl
  | _, .unit, _ => rfl
  | _, .prod _ _, hA => by rw [Ty.subst, Ty.subst_congr h hA.1, Ty.subst_congr h hA.2]; rfl
  | k, .nu _, hA => by rw [Ty.subst, Ty.subst_congr (k := k + 1) h hA]; rfl
  | _, .at _ _, hA => by rw [Ty.subst, Ty.subst_congr h hA.2]; rfl
  | _, .opn y _, hA => by
      rw [Ty.subst, Ty.subst_congr h hA.2, Subst.wit, Subst.at_congr y (h _ hA.1.rt)]; rfl
  | k, .dia _, hA => by rw [Ty.subst, Ty.subst_congr (k := k + 1) h hA]; rfl

/-! ## Entries with their references mapped -/

/-- The roots of an entry's view sit at free positions that `g` leaves alone. -/
def SubE.RootsFixed (g : WRef → WRef) (V : View) (f : Pos → WRef) : Prop :=
  ∀ r, V.tree.HasRoot r → ∃ p, f r.pos = .free p ∧ g (.free p) = .free p

/-- ⭐**`e'` is `e` with `g` applied to its references**, on everything `e` can reach. -/
inductive SubE.Mapped (g : WRef → WRef) : SubE σ → SubE σ → Prop
  | ren (w : Addr) : SubE.Mapped g (.ren w) (.ren (w.wmap g))
  | tm {V : View} {T : Ty} (t : Term σ V T) {f f' : Pos → WRef} (ν : Root → Name)
      (hf : ∀ q, V.tree.Has q → f' q = g (f q)) (hr : SubE.RootsFixed g V f) :
      SubE.Mapped g (.tm V T t f ν) (.tm V T t f' ν)
  | body (z : Addr) {V : View} {T : Ty} (t : Term σ V T) {f f' : Pos → WRef} (ν : Root → Name)
      (hf : ∀ q, V.tree.Has q → f' q = g (f q)) (hr : SubE.RootsFixed g V f) :
      SubE.Mapped g (.body z V T t f ν) (.body (z.wmap g) V T t f' ν)
  | hide : SubE.Mapped g .hide .hide

namespace SubE

variable {g : WRef → WRef}

theorem Step.wmap_fst : Step.wmap g .fst = .fst := rfl

/-- Into a term's new branch, `f` and its image changed there. -/
theorem roots_child {V : View} {f : Pos → WRef} (w : WRef) (hr : RootsFixed g V f) :
    RootsFixed g V.child (updW f V.c w) := fun r hr' => by
  have hr'' := Tree.hasRoot_add hr'
  rw [updW_ne (fun e => V.not_has_bd V.focus (by have := hr''.has; rw [e] at this; exact this))]
  exact hr r hr''

theorem has_child {V : View} {f f' : Pos → WRef} (w : WRef)
    (hf : ∀ q, V.tree.Has q → f' q = g (f q)) :
    ∀ q, V.child.tree.Has q → updW f' V.c (g w) q = g (updW f V.c w q) := fun q hq => by
  by_cases e : q = V.c
  · subst e
    rw [updW_self, updW_self]
  · rw [updW_ne e, updW_ne e]
    exact hf q ((Tree.has_add hq).resolve_left e)

/-- A step into mapped terms gives mapped entries. -/
theorem Mapped.projTm {V : View} {T : Ty} (t : Term σ V T) {f f' : Pos → WRef} (ν : Root → Name)
    (hf : ∀ q, V.tree.Has q → f' q = g (f q)) (hr : RootsFixed g V f) (s : Step) :
    Mapped g (projTm V f ν T t s) (projTm V f' ν T t (s.wmap g)) := by
  cases t with
  | pair a b =>
      cases s
      · exact .tm a ν hf hr
      · exact .tm b ν hf hr
      all_goals exact .hide
  | nutm t =>
      cases s
      case app w => exact .tm t ν (has_child w hf) (roots_child w hr)
      all_goals exact .hide
  | atm l ha u =>
      cases s
      case «at» w => exact .tm u ν hf hr
      all_goals exact .hide
  | opm y hy _ u =>
      cases s
      case opn =>
        exact .tm u ν (fun q hq => hf q (Tree.has_openW hq))
          (fun r hr' => hr r (Tree.hasRoot_openW hr'))
      all_goals exact .hide
  | diatm x hx _ u =>
      cases s
      case dia w =>
        have hs : V.tree.SuppAddr x := hx.elim fun _ hX => (V.good.ref hX.2).1
        have hz : ((x.mapW f ν).step (.dia w)).wmap g = (x.mapW f' ν).step (.dia (g w)) := by
          change Addr.step ((x.mapW f ν).wmap g) (.dia (g w)) = _
          rw [Addr.wmap_mapW hf (fun r hr' => ⟨hr'.has, hr r hr'⟩) hs]
        change Mapped g (.body _ _ _ u _ ν) (.body ((x.mapW f' ν).step (.dia (g w))) _ _ u _ ν)
        rw [← hz]
        exact .body _ u ν
          (fun q hq => has_child w hf q (Tree.has_openW (L := V.child.tree) (y := V.contC x) hq))
          (fun r hr' => roots_child w hr r
            (Tree.hasRoot_openW (L := V.child.tree) (y := V.contC x) hr'))
      all_goals exact .hide
  | var v hv => cases s <;> exact .hide
  | func _ => cases s <;> exact .hide
  | unit => cases s <;> exact .hide

/-- ⭐**A step into mapped entries gives mapped entries.** -/
theorem Mapped.proj {e e' : SubE σ} (h : Mapped g e e') (s : Step) :
    Mapped g (e.proj s) (e'.proj (s.wmap g)) := by
  cases h with
  | ren w => exact .ren (.step w s)
  | tm t ν hf hr => exact Mapped.projTm t ν hf hr s
  | body z t ν hf hr => exact Mapped.projTm t ν hf hr s
  | hide => exact .hide

theorem Mapped.wIdx {e e' : SubE σ} (h : Mapped g e e') : e'.wIdx = e.wIdx.wmap g := by
  cases h <;> rfl

/-- What a substitution holds, left alone: free positions satisfying `P`. -/
def Clean (P : Pos → Prop) : SubE σ → Prop
  | .ren w => w.Supp P (fun _ => True) 0
  | .tm V _ _ f _ => ∀ q, V.tree.Has q → ∃ p, f q = .free p ∧ P p
  | .body z V _ _ f _ => z.Supp P (fun _ => True) 0 ∧ ∀ q, V.tree.Has q → ∃ p, f q = .free p ∧ P p
  | .hide => True

/-- ⭐**A clean entry is mapped to itself** by any `g` fixing its positions. -/
theorem Clean.mapped {P : Pos → Prop} {e : SubE σ} (h : e.Clean P)
    (hg : ∀ p, P p → g (.free p) = .free p) : Mapped g e e := by
  have key : ∀ (V : View) (f : Pos → WRef), (∀ q, V.tree.Has q → ∃ p, f q = .free p ∧ P p) →
      (∀ q, V.tree.Has q → f q = g (f q)) ∧ RootsFixed g V f := fun V f hf =>
    ⟨fun q hq => by obtain ⟨p, e, hp⟩ := hf q hq; rw [e, hg p hp],
      fun r hr => by obtain ⟨p, e, hp⟩ := hf r.pos hr.has; exact ⟨p, e, hg p hp⟩⟩
  cases e with
  | ren w =>
      have := Mapped.ren (g := g) (σ := σ) w
      rwa [Addr.wmap_fix hg h] at this
  | tm V T t f ν => exact .tm t ν (key V f h).1 (key V f h).2
  | body z V T t f ν =>
      have := Mapped.body (g := g) z t ν (key V f h.2).1 (key V f h.2).2
      rwa [Addr.wmap_fix hg h.1] at this
  | hide => exact .hide

end SubE

/-- ⭐**Entries along an address, mapped**: given its root's. -/
theorem Subst.at_mapped {g : WRef → WRef} {θ θ' : Subst σ} :
    ∀ v : Addr, SubE.Mapped g (θ.root v.rt) (θ'.root v.rt) →
      SubE.Mapped g (θ.at v) (θ'.at (v.wmap g))
  | .root _, h => h
  | .step v s, h => (Subst.at_mapped v h).proj s

/-- ⭐**Substitution commutes with acting on references**, when it maps the entries of the roots a
    type mentions to themselves (as clean ones are). -/
theorem Ty.subst_wmap {θ : Subst σ} {P : Pos → Prop} {Q : Root → Prop} (g : ℕ → WRef → WRef)
    (hθ : ∀ k r, Q r → SubE.Mapped (g k) (θ.root r) (θ.root r)) :
    ∀ {k j : ℕ} {A : Ty}, A.Supp P Q j → (A.wmap g k).subst θ = (A.subst θ).wmap g k
  | _, _, .base, _ => rfl
  | _, _, .unit, _ => rfl
  | k, _, .prod _ _, hA => by
      simp only [Ty.wmap, Ty.subst, Ty.subst_wmap g hθ (k := k) hA.1,
        Ty.subst_wmap g hθ (k := k) hA.2]
  | k, j, .nu _, hA => by
      simp only [Ty.wmap, Ty.subst, Ty.subst_wmap g hθ (k := k + 1) (j := j + 1) hA]
  | k, _, .at _ _, hA => by
      simp only [Ty.wmap, Ty.subst, Ty.subst_wmap g hθ (k := k) hA.2]
  | k, _, .opn y _, hA => by
      simp only [Ty.wmap, Ty.subst, Ty.subst_wmap g hθ (k := k) hA.2, Subst.wit]
      rw [(Subst.at_mapped y (hθ k _ hA.1.rt)).wIdx]
  | k, j, .dia _, hA => by
      simp only [Ty.wmap, Ty.subst, Ty.subst_wmap g hθ (k := k + 1) (j := j + 1) hA]

/-- ⭐**Substitution commutes with opening**, when the entries of the roots mentioned are clean. -/
theorem Ty.subst_inst {θ : Subst σ} {P P' : Pos → Prop} {Q : Root → Prop}
    (hθ : ∀ r, Q r → (θ.root r).Clean P') (k : ℕ) (l : Pos) {j : ℕ} {A : Ty}
    (hA : A.Supp P Q j) : (A.inst k l).subst θ = (A.subst θ).inst k l := by
  rw [Ty.inst_eq_wmap, Ty.inst_eq_wmap]
  exact Ty.subst_wmap _ (fun _ r hr => (hθ r hr).mapped fun _ _ => rfl) hA

/-- ⭐**Substitution commutes with closing** over a position its clean entries do not hold. -/
theorem Ty.subst_abst {θ : Subst σ} {P P' : Pos → Prop} {Q : Root → Prop}
    (hθ : ∀ r, Q r → (θ.root r).Clean P') {c : Pos} (hc : ¬ P' c) (k : ℕ) {j : ℕ} {A : Ty}
    (hA : A.Supp P Q j) : (A.abst k c).subst θ = (A.subst θ).abst k c := by
  rw [Ty.abst_eq_wmap, Ty.abst_eq_wmap]
  refine Ty.subst_wmap _ (fun _ r hr => (hθ r hr).mapped fun p hp => ?_) hA
  change (if p = c then _ else _) = _
  rw [if_neg (fun (e : p = c) => hc (e ▸ hp))]

end V14
