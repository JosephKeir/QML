import QML.QML_v14_MoveTerm

/-!
# QML v14 — substitution: entries

As V13's `QML_v13_Subst` (its first half): an entry for every root; the entries of other
addresses computed along the steps, with modal β at `nutm` and `diatm`.  Types mention no object
(`docs/v14-presence-proofs.md` §11), so substitution leaves them alone.

* An entry's map sends positions to world references (`f : Pos → WRef`), where V13's sends them
  to positions: a leftover of the `◇⁰_y B` type, whose addresses could step at a bound world.
  Every reference is free now; going back to `Pos → Pos` is a clean-up job
  (`docs/v12-cleanup.md`).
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

/-! ## Roots of addresses -/

theorem Addr.Supp.rt {P : Pos → Prop} {Q : Root → Prop} {k : ℕ} :
    ∀ {v : Addr}, v.Supp P Q k → Q v.rt
  | .root _, h => h
  | .step v _, h => Addr.Supp.rt (v := v) h.1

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
    `w`); `atm`'s body; the content of `diatm x t` at `w` (`x`'s content there, read
    through `t`, the new branch sent to `w`). -/
def projTm (V : View) (f : Pos → WRef) (ν : Root → Name) :
    (T : Ty) → Term σ V T → Step → SubE σ
  | _, .pair t _, .fst => .tm V _ t f ν
  | _, .pair _ t, .snd => .tm V _ t f ν
  | _, .nutm t, .app w => .tm V.child _ t (updW f V.c w) ν
  | _, .atm _ _ t, .at _ => .tm _ _ t f ν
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

end V14
