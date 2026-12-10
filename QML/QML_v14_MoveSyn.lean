import QML.QML_v14_Supp

/-!
# QML v14 — maps of positions on raw syntax

As V13's `QML_v13_MoveBase` (its first half), with types moved too: a stored type mentions
positions (`@p`) and addresses (`◇⁰_y`), so a map of positions acts on it.

* `WRef.move ρ`, `Addr.move ρ ν`, `Ty.move ρ ν`: free positions sent along `ρ`, roots renamed by
  `ν`; bound indices untouched.
* ⭐**Moving commutes with opening** (`Ty.inst_move`), always, and with **closing**
  (`Ty.abst_move`) when nothing else in the type goes where the closed position goes.  These are
  what let a map pass through `ν`'s and `◇`'s introductions and eliminations.
* Moving keeps support, along the map.
-/

namespace V14

set_option linter.unusedSectionVars false

/-- A map of positions, changed at one of them. -/
def upd (ρ : Pos → Pos) (a b : Pos) : Pos → Pos := fun p => if p = a then b else ρ p

theorem upd_self (ρ : Pos → Pos) (a b : Pos) : upd ρ a b a = b := if_pos rfl

theorem upd_ne {ρ : Pos → Pos} {a b p : Pos} (h : p ≠ a) : upd ρ a b p = ρ p := if_neg h

/-! ## Moving -/

/-- A world reference, moved. -/
def WRef.move (ρ : Pos → Pos) : WRef → WRef
  | .free p => .free (ρ p)
  | .bnd i => .bnd i

/-- A step, moved. -/
def Step.move (ρ : Pos → Pos) : Step → Step
  | .app w => .app (w.move ρ)
  | .at w => .at (w.move ρ)
  | .dia w => .dia (w.move ρ)
  | s => s

/-- ⭐**An address, moved**, its root renamed by `ν`. -/
def Addr.move (ρ : Pos → Pos) (ν : Root → Name) : Addr → Addr
  | .root r => .root ⟨ρ r.pos, ν r⟩
  | .step v s => .step (v.move ρ ν) (s.move ρ)

/-- ⭐**A type, moved.** -/
def Ty.move (ρ : Pos → Pos) (ν : Root → Name) : Ty → Ty
  | .base => .base
  | .unit => .unit
  | .prod A B => .prod (A.move ρ ν) (B.move ρ ν)
  | .nu B => .nu (B.move ρ ν)
  | .at w A => .at (w.move ρ) (A.move ρ ν)
  | .opn y B => .opn (y.move ρ ν) (B.move ρ ν)
  | .dia A => .dia (A.move ρ ν)

/-- ⭐**A moved address lives where its position goes.** -/
theorem Addr.pos_move (ρ : Pos → Pos) (ν : Root → Name) :
    ∀ v : Addr, (v.move ρ ν).pos = v.pos.move ρ
  | .root _ => rfl
  | .step v .fst => Addr.pos_move ρ ν v
  | .step v .snd => Addr.pos_move ρ ν v
  | .step v (.app _) => Addr.pos_move ρ ν v
  | .step _ (.at _) => rfl
  | .step _ (.dia _) => rfl
  | .step v .opn => Addr.pos_move ρ ν v

/-! ## Moving commutes with opening -/

theorem WRef.inst_move (ρ : Pos → Pos) (k : ℕ) (p : Pos) (w : WRef) :
    (w.inst k p).move ρ = (w.move ρ).inst k (ρ p) := by
  cases w with
  | free q => rfl
  | bnd i =>
      simp only [WRef.inst, WRef.move]
      split_ifs <;> rfl

theorem Step.inst_move (ρ : Pos → Pos) (k : ℕ) (p : Pos) :
    ∀ s : Step, (s.inst k p).move ρ = (s.move ρ).inst k (ρ p)
  | .fst => rfl
  | .snd => rfl
  | .app w => congrArg Step.app (w.inst_move ρ k p)
  | .at w => congrArg Step.at (w.inst_move ρ k p)
  | .dia w => congrArg Step.dia (w.inst_move ρ k p)
  | .opn => rfl

theorem Addr.inst_move (ρ : Pos → Pos) (ν : Root → Name) (k : ℕ) (p : Pos) :
    ∀ v : Addr, (v.inst k p).move ρ ν = (v.move ρ ν).inst k (ρ p)
  | .root _ => rfl
  | .step v s => by
      simp only [Addr.inst, Addr.move, Addr.inst_move ρ ν k p v, Step.inst_move]

/-- ⭐**Moving commutes with opening.** -/
theorem Ty.inst_move (ρ : Pos → Pos) (ν : Root → Name) :
    ∀ (k : ℕ) (p : Pos) (A : Ty), (A.inst k p).move ρ ν = (A.move ρ ν).inst k (ρ p)
  | _, _, .base => rfl
  | _, _, .unit => rfl
  | k, p, .prod A B => by
      simp only [Ty.inst, Ty.move, Ty.inst_move ρ ν k p A, Ty.inst_move ρ ν k p B]
  | k, p, .nu B => by simp only [Ty.inst, Ty.move, Ty.inst_move ρ ν (k + 1) p B]
  | k, p, .at w A => by
      simp only [Ty.inst, Ty.move, WRef.inst_move, Ty.inst_move ρ ν k p A]
  | k, p, .opn y B => by
      simp only [Ty.inst, Ty.move, Addr.inst_move, Ty.inst_move ρ ν k p B]
  | k, p, .dia A => by simp only [Ty.inst, Ty.move, Ty.inst_move ρ ν (k + 1) p A]

/-! ## Moving commutes with closing, when nothing else goes where the closed position goes -/

theorem WRef.abst_move {ρ : Pos → Pos} {P : Pos → Prop} {c : Pos}
    (hρ : ∀ q, P q → q ≠ c → ρ q ≠ ρ c) (k : ℕ) {k' : ℕ} :
    ∀ {w : WRef}, w.Supp P k' → (w.abst k c).move ρ = (w.move ρ).abst k (ρ c)
  | .free q, h => by
      by_cases e : q = c
      · subst e
        simp [WRef.abst, WRef.move]
      · simp [WRef.abst, WRef.move, e, hρ q h e]
  | .bnd i, _ => by
      simp only [WRef.abst, WRef.move]
      split_ifs <;> rfl

theorem Step.abst_move {ρ : Pos → Pos} {P : Pos → Prop} {c : Pos}
    (hρ : ∀ q, P q → q ≠ c → ρ q ≠ ρ c) (k : ℕ) {k' : ℕ} :
    ∀ {s : Step}, s.Supp P k' → (s.abst k c).move ρ = (s.move ρ).abst k (ρ c)
  | .fst, _ => rfl
  | .snd, _ => rfl
  | .app _, h => congrArg Step.app (WRef.abst_move hρ k h)
  | .at _, h => congrArg Step.at (WRef.abst_move hρ k h)
  | .dia _, h => congrArg Step.dia (WRef.abst_move hρ k h)
  | .opn, _ => rfl

theorem Addr.abst_move {ρ : Pos → Pos} {ν : Root → Name} {P : Pos → Prop} {Q : Root → Prop}
    {c : Pos} (hρ : ∀ q, P q → q ≠ c → ρ q ≠ ρ c) (k : ℕ) {k' : ℕ} :
    ∀ {v : Addr}, v.Supp P Q k' → (v.abst k c).move ρ ν = (v.move ρ ν).abst k (ρ c)
  | .root _, _ => rfl
  | .step _ _, h => by
      simp only [Addr.abst, Addr.move, Addr.abst_move hρ k h.1, Step.abst_move hρ k h.2]

/-- ⭐**Moving commutes with closing** when no other position of the type goes where the closed
    one goes. -/
theorem Ty.abst_move {ρ : Pos → Pos} {ν : Root → Name} {P : Pos → Prop} {Q : Root → Prop}
    {c : Pos} (hρ : ∀ q, P q → q ≠ c → ρ q ≠ ρ c) :
    ∀ {k k' : ℕ} {A : Ty}, A.Supp P Q k' → (A.abst k c).move ρ ν = (A.move ρ ν).abst k (ρ c)
  | _, _, .base, _ => rfl
  | _, _, .unit, _ => rfl
  | _, _, .prod _ _, h => by
      simp only [Ty.abst, Ty.move, Ty.abst_move hρ h.1, Ty.abst_move hρ h.2]
  | k, k', .nu _, h => by
      simp only [Ty.abst, Ty.move, Ty.abst_move (k := k + 1) (k' := k' + 1) hρ h]
  | k, _, .at _ _, h => by
      simp only [Ty.abst, Ty.move, WRef.abst_move hρ k h.1, Ty.abst_move hρ h.2]
  | k, _, .opn _ _, h => by
      simp only [Ty.abst, Ty.move, Addr.abst_move hρ k h.1, Ty.abst_move hρ h.2]
  | k, k', .dia _, h => by
      simp only [Ty.abst, Ty.move, Ty.abst_move (k := k + 1) (k' := k' + 1) hρ h]

/-! ## Moving keeps support -/

theorem WRef.Supp.move {ρ : Pos → Pos} {P P' : Pos → Prop} (hP : ∀ q, P q → P' (ρ q)) {k : ℕ} :
    ∀ {w : WRef}, w.Supp P k → (w.move ρ).Supp P' k
  | .free _, h => hP _ h
  | .bnd _, h => h

theorem Step.Supp.move {ρ : Pos → Pos} {P P' : Pos → Prop} (hP : ∀ q, P q → P' (ρ q)) {k : ℕ} :
    ∀ {s : Step}, s.Supp P k → (s.move ρ).Supp P' k
  | .fst, _ => trivial
  | .snd, _ => trivial
  | .app _, h => WRef.Supp.move hP h
  | .at _, h => WRef.Supp.move hP h
  | .dia _, h => WRef.Supp.move hP h
  | .opn, _ => trivial

theorem Addr.Supp.move {ρ : Pos → Pos} {ν : Root → Name} {P P' : Pos → Prop}
    {Q Q' : Root → Prop} (hP : ∀ q, P q → P' (ρ q)) (hQ : ∀ r, Q r → Q' ⟨ρ r.pos, ν r⟩) {k : ℕ} :
    ∀ {v : Addr}, v.Supp P Q k → (v.move ρ ν).Supp P' Q' k
  | .root _, h => hQ _ h
  | .step _ _, h => ⟨Addr.Supp.move hP hQ h.1, Step.Supp.move hP h.2⟩

/-- ⭐**Moving keeps support**, along the map. -/
theorem Ty.Supp.move {ρ : Pos → Pos} {ν : Root → Name} {P P' : Pos → Prop} {Q Q' : Root → Prop}
    (hP : ∀ q, P q → P' (ρ q)) (hQ : ∀ r, Q r → Q' ⟨ρ r.pos, ν r⟩) :
    ∀ {k : ℕ} {A : Ty}, A.Supp P Q k → (A.move ρ ν).Supp P' Q' k
  | _, .base, _ => trivial
  | _, .unit, _ => trivial
  | _, .prod _ _, h => ⟨Ty.Supp.move hP hQ h.1, Ty.Supp.move hP hQ h.2⟩
  | k, .nu _, h => Ty.Supp.move (k := k + 1) hP hQ h
  | _, .at _ _, h => ⟨WRef.Supp.move hP h.1, Ty.Supp.move hP hQ h.2⟩
  | _, .opn _ _, h => ⟨Addr.Supp.move hP hQ h.1, Ty.Supp.move hP hQ h.2⟩
  | k, .dia _, h => Ty.Supp.move (k := k + 1) hP hQ h

/-! ## Maps that agree on the support -/

theorem WRef.move_congr {ρ ρ' : Pos → Pos} {P : Pos → Prop} (h : ∀ q, P q → ρ q = ρ' q)
    {k : ℕ} : ∀ {w : WRef}, w.Supp P k → w.move ρ = w.move ρ'
  | .free q, hw => congrArg WRef.free (h q hw)
  | .bnd _, _ => rfl

theorem Step.move_congr {ρ ρ' : Pos → Pos} {P : Pos → Prop} (h : ∀ q, P q → ρ q = ρ' q)
    {k : ℕ} : ∀ {s : Step}, s.Supp P k → s.move ρ = s.move ρ'
  | .fst, _ => rfl
  | .snd, _ => rfl
  | .app _, hs => congrArg Step.app (WRef.move_congr h hs)
  | .at _, hs => congrArg Step.at (WRef.move_congr h hs)
  | .dia _, hs => congrArg Step.dia (WRef.move_congr h hs)
  | .opn, _ => rfl

theorem Addr.move_congr {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} {P : Pos → Prop}
    {Q : Root → Prop} (h : ∀ q, P q → ρ q = ρ' q)
    (hn : ∀ r, Q r → ρ r.pos = ρ' r.pos ∧ ν r = ν' r) {k : ℕ} :
    ∀ {v : Addr}, v.Supp P Q k → v.move ρ ν = v.move ρ' ν'
  | .root r, hv => by
      simp only [Addr.move, (hn r hv).1, (hn r hv).2]
  | .step _ _, hv => by
      simp only [Addr.move, Addr.move_congr h hn hv.1, Step.move_congr h hv.2]

/-- A moved type depends only on where its positions and roots go. -/
theorem Ty.move_congr {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} {P : Pos → Prop}
    {Q : Root → Prop} (h : ∀ q, P q → ρ q = ρ' q)
    (hn : ∀ r, Q r → ρ r.pos = ρ' r.pos ∧ ν r = ν' r) :
    ∀ {k : ℕ} {A : Ty}, A.Supp P Q k → A.move ρ ν = A.move ρ' ν'
  | _, .base, _ => rfl
  | _, .unit, _ => rfl
  | _, .prod _ _, hA => by simp only [Ty.move, Ty.move_congr h hn hA.1, Ty.move_congr h hn hA.2]
  | k, .nu _, hA => by simp only [Ty.move, Ty.move_congr (k := k + 1) h hn hA]
  | _, .at _ _, hA => by
      simp only [Ty.move, WRef.move_congr h hA.1, Ty.move_congr h hn hA.2]
  | _, .opn _ _, hA => by
      simp only [Ty.move, Addr.move_congr h hn hA.1, Ty.move_congr h hn hA.2]
  | k, .dia _, hA => by simp only [Ty.move, Ty.move_congr (k := k + 1) h hn hA]

end V14
