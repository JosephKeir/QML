import QML.QML_v13_Eta

/-!
# QML v13 — substitution

Spec §5.7, §5.17.  A substitution gives an **entry** to every root of the source; the positions
stay. The entries of other addresses are computed along the steps (`Subst.at`), with modal β at
`boxtm` and
`diatm`.

* ⭐**An entry is a term with a map of positions** (`SubE.tm V T t ρ`): `t`, to be moved along `ρ`
  into the target.  It is moved where it is used (`SubE.toTerm`), and nowhere else.  So a step into
  `boxtm t` is `t` with its new position sent to the step's end, and weakening a substitution costs
  nothing.
* **Witnesses** go to witnesses: an address (`ren z`), or a possible object's content (`body z …`:
  the witness `z`, read through a term).
* **`Ok`** checks the roots and the openings; `Subst.Ok.fits` gives every address its fit.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Entries -/

/-- ⭐**An entry**: nothing (`hide`), an address of the target (`ren`), a term to be moved into the
    target (`tm`), or a witness of the target read through a term (`body`: present where `z` is,
    with the term for content). -/
inductive SubE (σ : Signature) : Type where
  | hide
  | ren (w : VarSymb)
  | tm (V : View) (T : VarType) (t : Term σ V T) (ρ : Pos → Pos) (ν : Root → Name)
  | body (z : VarSymb) (V : View) (T : VarType) (t : Term σ V T) (ρ : Pos → Pos) (ν : Root → Name)

namespace SubE

/-- A step into a term: components of a pair; `boxtm t`'s value at `l` (`t`, its new position sent
    to
    `l`); the content of `diatm y t` at `l` (the witness `y`, read through `t`, both sent there). -/
def projTm (V : View) (ρ : Pos → Pos) (ν : Root → Name) :
    (T : VarType) → Term σ V T → Step → SubE σ
  | _, .pair t _, .fst => .tm V _ t ρ ν
  | _, .pair _ t, .snd => .tm V _ t ρ ν
  | _, .boxtm t, .box l => .tm (V.push true) _ t (upd ρ V.new l) ν
  | _, .diatm y hy t, .dia l =>
      .body (y.move (upd ρ V.new l) ν) (V.pushW y hy) _ t (upd ρ V.new l) ν
  | _, _, _ => .hide

/-- ⭐**A step into an entry.** -/
def proj : SubE σ → Step → SubE σ
  | .ren w, s => .ren (.step w s)
  | .tm V T t ρ ν, s => projTm V ρ ν T t s
  | .body _ V T t ρ ν, s => projTm V ρ ν T t s
  | .hide, _ => .hide

/-- The witness a witness entry lands on. -/
def wIdx : SubE σ → VarSymb
  | .ren z => z
  | .body z _ _ _ _ _ => z
  | _ => .root ⟨[], .free 0⟩

end SubE

/-! ## Substitutions -/

/-- ⭐**A substitution**: an entry for every root. -/
structure Subst (σ : Signature) where
  root : Root → SubE σ

namespace Subst

/-- ⭐**The entry at an address**, computed along its steps. -/
def «at» (θ : Subst σ) : VarSymb → SubE σ
  | .root r => θ.root r
  | .step v s => (θ.at v).proj s

/-- The entry at an address depends only on its root's. -/
theorem at_congr {θ θ' : Subst σ} : ∀ v : VarSymb, θ.root v.rt = θ'.root v.rt → θ.at v = θ'.at v
  | .root _, h => h
  | .step v s, h => by
      change (θ.at v).proj s = (θ'.at v).proj s
      rw [at_congr v h]

/-- The identity. -/
def id : Subst σ := ⟨fun r => .ren (.root r)⟩

theorem at_id : ∀ v : VarSymb, (Subst.id : Subst σ).at v = .ren v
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

theorem at_set {θ : Subst σ} {r₀ : Root} {e : SubE σ} {v : VarSymb} (h : v.rt ≠ r₀) :
    (θ.set r₀ e).at v = θ.at v := at_congr v (set_ne h)

end Subst

/-! ## Fitting the target -/

namespace SubE

/-- ⭐**An entry fits a value** of type `T` at `p`: an address there, or a term that moves there. -/
def Fits (L : Tree) (p : Pos) : SubE σ → VarType → Prop
  | .ren w, T => w.pos = p ∧ L.Ref w T
  | .tm V U _ ρ ν, T => U = T ∧ p = ρ V.focus ∧ Tree.Moves ρ V.tree L ν
  | .body z V U _ ρ ν, T => U = T ∧ p = ρ V.focus ∧ Tree.Moves ρ V.tree L ν ∧
      (∃ Z, L.Wit z Z) ∧ L.Opened z
  | .hide, _ => False

/-- ⭐**An entry fits a witness** with content type `X` at `p`: a witness there, possibly read
    through a term that moves there once it is opened. -/
def FitsW (L : Tree) (p : Pos) : SubE σ → VarType → Prop
  | .ren z, X => z.pos = p ∧ L.Wit z X
  | .body z V U _ ρ ν, X => z.pos = p ∧ (∃ Z, L.Wit z Z) ∧ U = X ∧ p = ρ V.focus ∧
      Tree.Moves ρ V.tree (L.modify (Layer.openF z) p) ν
  | _, _ => False

theorem Fits.mono {e : SubE σ} {L L' : Tree} {p : Pos} {T : VarType} (h : e.Fits L p T)
    (hR : L.Le L') : e.Fits L' p T := by
  cases e with
  | ren w => exact ⟨h.1, hR.ref h.2⟩
  | tm _ _ _ _ _ => exact ⟨h.1, h.2.1, h.2.2.trans_le hR⟩
  | body _ _ _ _ _ _ =>
      exact ⟨h.1, h.2.1, h.2.2.1.trans_le hR, h.2.2.2.1.imp fun _ => hR.wit, hR.opened h.2.2.2.2⟩
  | hide => exact h

theorem FitsW.mono {e : SubE σ} {L L' : Tree} {p : Pos} {X : VarType} (h : e.FitsW L p X)
    (hR : L.Le L') : e.FitsW L' p X := by
  cases e with
  | ren z => exact ⟨h.1, hR.wit h.2⟩
  | body z _ _ _ _ _ =>
      exact ⟨h.1, h.2.1.imp fun _ => hR.wit, h.2.2.1, h.2.2.2.1,
        h.2.2.2.2.trans_le (hR.modify (fun _ _ h => h.openF z) p)⟩
  | tm _ _ _ _ _ => exact h
  | hide => exact h

/-- ⭐**Opening a witness's image**: a witness entry fits a value once its witness is opened. -/
theorem FitsW.opened {e : SubE σ} {L : Tree} {p : Pos} {X : VarType} (h : e.FitsW L p X)
    (hp : L.Has p) : e.Fits (L.modify (Layer.openF e.wIdx) p) p X := by
  cases e with
  | ren z =>
      obtain ⟨rfl, hz⟩ := h
      exact ⟨rfl, ((Tree.le_modify fun ℓ _ => ℓ.le_openF z).wit hz).ref (Tree.opened_openF_self hp)⟩
  | body z _ _ _ _ _ =>
      refine ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2, h.2.1.imp fun _ =>
        (Tree.le_modify fun ℓ _ => ℓ.le_openF z).wit, ?_⟩
      rw [← h.1]
      exact Tree.opened_openF_self (h.2.1.elim fun _ hZ => hZ.all.pos)
  | tm _ _ _ _ _ => exact h.elim
  | hide => exact h.elim

theorem FitsW.wit {e : SubE σ} {L : Tree} {p : Pos} {X : VarType} (h : e.FitsW L p X) :
    e.wIdx.pos = p ∧ ∃ Z, L.Wit e.wIdx Z := by
  cases e with
  | ren z => exact ⟨h.1, X, h.2⟩
  | body z _ _ _ _ _ => exact ⟨h.1, h.2.1⟩
  | tm _ _ _ _ _ => exact h.elim
  | hide => exact h.elim

/-! ### Steps into entries -/

variable {e : SubE σ} {L : Tree} {p : Pos} {A B : VarType}

theorem Fits.fst (h : e.Fits L p (.VTypeProd A B)) : (e.proj .fst).Fits L p A := by
  cases e with
  | ren w => exact ⟨h.1, B, h.2⟩
  | tm V U t ρ ν => obtain ⟨rfl, h⟩ := h; cases t; exact ⟨rfl, h⟩
  | body z V U t ρ ν => obtain ⟨rfl, h₁, h₂, -⟩ := h; cases t; exact ⟨rfl, h₁, h₂⟩
  | hide => exact h

theorem Fits.snd (h : e.Fits L p (.VTypeProd A B)) : (e.proj .snd).Fits L p B := by
  cases e with
  | ren w => exact ⟨h.1, A, h.2⟩
  | tm V U t ρ ν => obtain ⟨rfl, h⟩ := h; cases t; exact ⟨rfl, h⟩
  | body z V U t ρ ν => obtain ⟨rfl, h₁, h₂, -⟩ := h; cases t; exact ⟨rfl, h₁, h₂⟩
  | hide => exact h

/-- A term's own branch, sent to the end of a move. -/
theorem _root_.V13.Tree.Moves.push {V : View} {ρ : Pos → Pos} {ν : Root → Name}
    (h : Tree.Moves ρ V.tree L ν) {l : Pos}
    (ha : L.Arrow (ρ V.focus) l) : Tree.Moves (upd ρ V.new l) (V.push true).tree L ν :=
  h.add V.good V.not_has_new (fun _ hc => Nat.lt_irrefl _
    (V.good.boxes _ hc _ (List.mem_cons_of_mem _ List.mem_cons_self))) ha fun h => by cases h

/-- ⭐**A necessary-object entry's value, one move away.** -/
theorem Fits.box (h : e.Fits L p (.VTypeBox A)) {l : Pos} (ha : L.Arrow p l) :
    (e.proj (.box l)).Fits L l A := by
  cases e with
  | ren w => exact ⟨rfl, h.2, h.1 ▸ ha⟩
  | tm V U t ρ ν =>
      obtain ⟨rfl, rfl, h⟩ := h
      cases t
      exact ⟨rfl, (upd_self _ _ _).symm, h.push ha⟩
  | body z V U t ρ ν =>
      obtain ⟨rfl, rfl, h, -⟩ := h
      cases t
      exact ⟨rfl, (upd_self _ _ _).symm, h.push ha⟩
  | hide => exact h

/-- ⭐**A possible-object entry's content, one move away.** -/
theorem Fits.dia (h : e.Fits L p (.VTypeDia A)) {l : Pos} (ha : L.Arrow p l) :
    (e.proj (.dia l)).FitsW L l A := by
  have key : ∀ {V : View} {ρ : Pos → Pos} {ν : Root → Name} (_ : Tree.Moves ρ V.tree L ν)
      (_ : p = ρ V.focus)
      (y : VarSymb) (hy : ∃ X, V.Poss y X), (y.move (upd ρ V.new l) ν).pos = l ∧
      (∃ Z, L.Wit (y.move (upd ρ V.new l) ν) Z) ∧ l = upd ρ V.new l (V.pushW y hy).focus ∧
      Tree.Moves (upd ρ V.new l) (V.pushW y hy).tree
        (L.modify (Layer.openF (y.move (upd ρ V.new l) ν)) l) ν := by
    intro V ρ ν h₀ e₀ y hy
    have hm := h₀.push (e₀ ▸ ha)
    refine ⟨?_, hy.imp fun _ h => hm.wit h.1.2, (upd_self _ _ _).symm, ?_⟩
    · rw [y.pos_move, hy.elim fun _ h => h.1.1]
      exact upd_self _ _ _
    · have := hm.modify V.new (f := Layer.openF y)
        (f' := Layer.openF (y.move (upd ρ V.new l) ν))
        (fun _ => by rfl) (fun _ => by rfl) (fun _ _ _ hm => ⟨hm.entries, hm.slots, fun z hz => by
          simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz ⊢
          exact hz.imp (hm.opened z) fun e => by rw [e], hm.frozen⟩)
        fun _ _ _ _ hm => ⟨hm.entries, hm.slots, fun z hz => by
          simp only [Layer.openF, List.mem_append, List.mem_singleton]
          exact Or.inl (hm.opened z hz), hm.frozen⟩
      rwa [upd_self] at this
  cases e with
  | ren w => exact ⟨rfl, h.2, h.1 ▸ ha⟩
  | tm V U t ρ ν =>
      obtain ⟨rfl, h₁, h₂⟩ := h
      cases t with
      | diatm y hy t =>
          obtain ⟨k₁, k₂, k₃, k₄⟩ := key h₂ h₁ y hy
          exact ⟨k₁, k₂, rfl, k₃, k₄⟩
  | body z V U t ρ ν =>
      obtain ⟨rfl, h₁, h₂, -⟩ := h
      cases t with
      | diatm y hy t =>
          obtain ⟨k₁, k₂, k₃, k₄⟩ := key h₂ h₁ y hy
          exact ⟨k₁, k₂, rfl, k₃, k₄⟩
  | hide => exact h.elim

/-- The content of a possible-object entry belongs to a possible object of the target. -/
theorem Fits.held (h : e.Fits L p (.VTypeDia A)) (l : Pos) : L.Has (e.proj (.dia l)).wIdx.base := by
  have key : ∀ {V : View} {ρ : Pos → Pos} {ν : Root → Name} (_ : Tree.Moves ρ V.tree L ν)
      (y : VarSymb) (_ : ∃ X, V.Poss y X), L.Has (y.move (upd ρ V.new l) ν).base :=
      fun {V ρ ν} h y ⟨X, hy⟩ => by
    obtain ⟨x, rfl, hx, hr, -⟩ := hy.held
    rw [VarSymb.base_move]
    change L.Has (upd ρ V.new l x.pos)
    rw [upd_ne hx]
    exact h.has hr.all.pos
  cases e with
  | ren w => exact h.2.all.pos
  | tm V U t ρ ν =>
      obtain ⟨rfl, -, h₂⟩ := h
      cases t with
      | diatm y hy t => exact key h₂ y hy
  | body z V U t ρ ν =>
      obtain ⟨rfl, -, h₂, -⟩ := h
      cases t with
      | diatm y hy t => exact key h₂ y hy
  | hide => exact h.elim

end SubE

/-! ## Fitting substitutions -/

namespace Subst

/-- ⭐**A substitution fits** from the tree `L` to `L'`: the positions are there, the declared roots
    and the witness roots fit, and every opening is a witness whose entry fits a value. -/
structure Ok (θ : Subst σ) (L L' : Tree) : Prop where
  sk : L.Sk L'
  decl : ∀ r T, L.entry r = some (.decl T) → (θ.root r).Fits L' r.pos T
  wroot : ∀ r X, L.entry r = some (.wit X) → (θ.root r).FitsW L' r.pos X
  opened : ∀ y, L.Opened y → ∃ X, L.Wit y X ∧ (θ.at y).Fits L' y.pos X

/-- ⭐**Every address fits.** -/
theorem Ok.fits {θ : Subst σ} {L L' : Tree} (h : θ.Ok L L') : ∀ {v : VarSymb} {T : VarType},
    L.Ref v T → (θ.at v).Fits L' v.pos T
  | .root r, T, hv => by
      rcases hv with hd | ⟨hw, ho⟩
      · exact h.decl r T hd
      · obtain ⟨X, hX, hf⟩ := h.opened (.root r) ho
        cases Eq.trans (Eq.symm hw) hX
        exact hf
  | .step v .fst, _, ⟨_, hv⟩ => (h.fits hv).fst
  | .step v .snd, _, ⟨_, hv⟩ => (h.fits hv).snd
  | .step v (.box _), _, hv => (h.fits hv.1).box (h.sk.arrow hv.2)
  | .step v (.dia l), T, hv => by
      obtain ⟨X, hX, hf⟩ := h.opened _ hv.2.2
      cases hX.1.unique hv.1
      exact hf

theorem Ok.fitsW {θ : Subst σ} {L L' : Tree} (h : θ.Ok L L') : ∀ {y : VarSymb} {X : VarType},
    L.Wit y X → (θ.at y).FitsW L' y.pos X
  | .root r, X, hy => h.wroot r X hy
  | .step _ (.dia _), _, hy => (h.fits hy.1).dia (h.sk.arrow hy.2)

theorem Ok.mono {θ : Subst σ} {L L' L'' : Tree} (h : θ.Ok L L') (h' : L'.Le L'') : θ.Ok L L'' :=
  ⟨h.sk.trans h'.sk, fun r T hr => (h.decl r T hr).mono h', fun r X hr => (h.wroot r X hr).mono h',
    fun y hy => (h.opened y hy).imp fun _ h => ⟨h.1, h.2.mono h'⟩⟩

/-! ### Through the formers -/

/-- ⭐**Into `□`.** -/
theorem Ok.add {θ : Subst σ} {L L' : Tree} (h : θ.Ok L L') {p : Pos} (hp : ¬ L.Has p)
    (hp' : ¬ L'.Has p) (f : Bool) : θ.Ok (L.add p f) (L'.add p f) := by
  have hle := Tree.le_add hp' f
  refine ⟨⟨fun q hq => ?_, fun q hq => ?_⟩, fun r T hr => (h.decl r T (Tree.entry_add hr).2).mono
      hle,
    fun r X hr => (h.wroot r X (Tree.entry_add hr).2).mono hle, fun y hy => ?_⟩
  · rcases Tree.has_add hq with rfl | hq
    · exact ⟨_, if_pos rfl⟩
    · exact hle.sk.has q (h.sk.has q hq)
  · obtain ⟨ℓ, hℓ, hf⟩ := hq
    rw [Tree.at_add] at hℓ
    split_ifs at hℓ with e
    · exact ⟨ℓ, by rw [Tree.at_add, if_pos e]; exact hℓ, hf⟩
    · exact hle.sk.free q (h.sk.free q ⟨ℓ, hℓ, hf⟩)
  · exact (h.opened y (Tree.opened_add hy).2).imp fun _ h =>
      ⟨(Tree.le_add hp f).wit h.1, h.2.mono hle⟩

/-- ⭐**Into `◇⁰`**: the witness opened, and its image. -/
theorem Ok.openF {θ : Subst σ} {L L' : Tree} (h : θ.Ok L L') {y : VarSymb} {X : VarType}
    (hy : L.Wit y X) : θ.Ok (L.modify (Layer.openF y) y.pos)
      (L'.modify (Layer.openF (θ.at y).wIdx) y.pos) := by
  have hle : L'.Le (L'.modify (Layer.openF (θ.at y).wIdx) y.pos) :=
    Tree.le_modify fun ℓ _ => ℓ.le_openF _
  have hL : L.Le (L.modify (Layer.openF y) y.pos) := Tree.le_modify fun ℓ _ => ℓ.le_openF _
  refine ⟨(Tree.sk_modify _ (fun _ => by rfl) _ _).2.trans (h.sk.trans hle.sk), fun r T hr => ?_,
    fun r X hr => ?_, fun z hz => ?_⟩
  · rw [Tree.entry_openF] at hr
    exact (h.decl r T hr).mono hle
  · rw [Tree.entry_openF] at hr
    exact (h.wroot r X hr).mono hle
  · rcases Tree.opened_openF hz with rfl | hz
    · exact ⟨X, hL.wit hy, (h.fitsW hy).opened (h.sk.has _ hy.all.pos)⟩
    · exact (h.opened z hz).imp fun _ h => ⟨hL.wit h.1, h.2.mono hle⟩

/-- ⭐**Under a binder**: the new slot goes to the target's new slot. -/
theorem Ok.bindF {θ : Subst σ} {L L' : Tree} (h : θ.Ok L L') {p : Pos} (hp : L.Has p) {d d' : ℕ}
    (hd : L.SlotsBelow d) (hd' : L'.SlotsBelow d') (T : VarType) :
    (θ.set ⟨p, .bnd d⟩ (.ren (.root ⟨p, .bnd d'⟩))).Ok (L.modify (Layer.bindF d T) p)
      (L'.modify (Layer.bindF d' T) p) := by
  have hle : L'.Le (L'.modify (Layer.bindF d' T) p) :=
    Tree.le_modify fun ℓ hℓ => Layer.le_bindF (hd' _ ℓ hℓ) T
  have hL : L.Le (L.modify (Layer.bindF d T) p) :=
    Tree.le_modify fun ℓ hℓ => Layer.le_bindF (hd _ ℓ hℓ) T
  refine ⟨(Tree.sk_modify _ (fun _ => by rfl) _ _).2.trans (h.sk.trans hle.sk), fun r U hr => ?_,
    fun r X hr => ?_, fun y hy => ?_⟩
  · by_cases e : r = ⟨p, .bnd d⟩
    · subst e
      rw [Tree.entry_bindF_self hp] at hr
      cases hr
      rw [set_self]
      exact ⟨rfl, Or.inl (Tree.entry_bindF_self (h.sk.has p hp) d' T)⟩
    · rw [Tree.entry_bindF_ne e] at hr
      rw [set_ne e]
      exact (h.decl r U hr).mono hle
  · by_cases e : r = ⟨p, .bnd d⟩
    · subst e
      rw [Tree.entry_bindF_self hp] at hr
      cases hr
    · rw [Tree.entry_bindF_ne e] at hr
      rw [set_ne e]
      exact (h.wroot r X hr).mono hle
  · obtain ⟨X, hX, hf⟩ := h.opened y (Tree.opened_bindF hy)
    exact ⟨X, hL.wit hX, by rw [at_set (hd.ne hX.typed p)]; exact hf.mono hle⟩

/-! ### On views and contexts -/

/-- ⭐**A substitution from one view to another**: at the same place. -/
structure On (θ : Subst σ) (V W : View) : Prop where
  focus : V.focus = W.focus
  bd : V.bd = W.bd
  ok : θ.Ok V.tree W.tree

/-- ⭐**A substitution from one context to another**: by the same route. -/
structure OnC (θ : Subst σ) (Γ Δ : Ctx) : Prop where
  view : θ.On Γ.toView Δ.toView
  past : Γ.past <+: Δ.past

namespace On

variable {θ : Subst σ} {V W : View}

theorem new (h : θ.On V W) : V.new = W.new := by rw [View.new, h.bd, h.focus]

theorem mono {W' : View} (h : θ.On V W) (h' : W.Le W') : θ.On V W' :=
  ⟨h.focus.trans h'.focus, h.bd.trans h'.bd, h.ok.mono h'.tree⟩

theorem fits (h : θ.On V W) {v : VarSymb} {T : VarType} (hv : V.Ty v T) :
    (θ.at v).Fits W.tree W.focus T := by rw [← h.focus, ← hv.1]; exact h.ok.fits hv.2

theorem wit (h : θ.On V W) {y : VarSymb} (hy : ∃ X, V.Wit y X) : ∃ X, W.Wit (θ.at y).wIdx X := by
  obtain ⟨X, hp, hX⟩ := hy
  obtain ⟨h₁, Z, hZ⟩ := (h.ok.fitsW hX).wit
  exact ⟨Z, by rw [h₁, hp, h.focus], hZ⟩

theorem push (h : θ.On V W) (f : Bool) : θ.On (V.push f) (W.push f) := by
  refine ⟨h.new, congrArg (· + 1) h.bd, ?_⟩
  change θ.Ok (V.tree.add V.new f) (W.tree.add W.new f)
  rw [← h.new]
  exact h.ok.add V.not_has_new (by rw [h.new]; exact W.not_has_new) f

theorem openW (h : θ.On V W) (y : VarSymb) (hy : ∃ X, V.Wit y X)
    (hy' : ∃ X, W.Wit (θ.at y).wIdx X) : θ.On (V.openW y hy) (W.openW (θ.at y).wIdx hy') := by
  refine ⟨h.focus, h.bd, ?_⟩
  change θ.Ok (V.tree.modify _ V.focus) (W.tree.modify _ W.focus)
  obtain ⟨X, hp, hX⟩ := hy
  rw [← h.focus, ← hp]
  exact h.ok.openF hX

/-- A possible object held at the source is held at the target. -/
theorem poss (h : θ.On V W) {y : VarSymb} (hy : ∃ X, V.Poss y X) :
    ∃ X, W.Poss (θ.at y).wIdx X := by
  obtain ⟨Z, hZ⟩ := (h.push true).wit (View.Poss.wit hy)
  refine ⟨Z, hZ, ?_⟩
  obtain ⟨X, hy⟩ := hy
  obtain ⟨x, rfl, -, hr, -⟩ := hy.held
  exact W.ne_new ((h.ok.fits hr).held V.new)

theorem pushW (h : θ.On V W) (y : VarSymb) (hy : ∃ X, V.Poss y X)
    (hy' : ∃ X, W.Poss (θ.at y).wIdx X) : θ.On (V.pushW y hy) (W.pushW (θ.at y).wIdx hy') :=
  (h.push true).openW y _ _

end On

namespace OnC

variable {θ : Subst σ} {Γ Δ : Ctx}

theorem mono {Δ' : Ctx} (h : θ.OnC Γ Δ) (h' : Δ.Le Δ') : θ.OnC Γ Δ' :=
  ⟨h.view.mono h'.view, h.past.trans h'.past⟩

theorem push (h : θ.OnC Γ Δ) : θ.OnC Γ.push Δ.push := ⟨h.view.push false, by
  change Γ.focus :: Γ.past <+: Δ.focus :: Δ.past
  rw [h.view.focus]
  exact (List.prefix_cons_inj _).mpr h.past⟩

theorem past_ne (h : θ.OnC Γ Δ) (hh : Γ.past ≠ []) : Δ.past ≠ [] := fun e =>
  hh (List.prefix_nil.mp (e ▸ h.past))

theorem down (h : θ.OnC Γ Δ) (hh : Γ.past ≠ []) (hh' : Δ.past ≠ []) :
    θ.OnC (Γ.down hh) (Δ.down hh') := by
  have key : ∀ {P P' : List Pos} (_ : P <+: P') (hP : P ≠ []) (hP' : P' ≠ []),
      P.head hP = P'.head hP' ∧ P.tail <+: P'.tail := by
    intro P P' h hP hP'
    cases P with
    | nil => exact absurd rfl hP
    | cons a P =>
        obtain ⟨t, rfl⟩ := h
        exact ⟨rfl, List.prefix_append _ _⟩
  obtain ⟨h₁, h₂⟩ := key h.past hh hh'
  exact ⟨⟨h₁, h.view.bd, h.view.ok⟩, h₂⟩

theorem openW (h : θ.OnC Γ Δ) (y : VarSymb) (hy : ∃ X, Γ.Wit y X)
    (hy' : ∃ X, Δ.Wit (θ.at y).wIdx X) : θ.OnC (Γ.openW y hy) (Δ.openW (θ.at y).wIdx hy') :=
  ⟨h.view.openW y hy hy', h.past⟩

end OnC

/-- Under a binder at the focus: the slot goes to the target's slot. -/
def under (θ : Subst σ) (Γ Δ : Ctx) : Subst σ :=
  θ.set ⟨Γ.focus, .bnd Γ.sd⟩ (.ren (.root ⟨Δ.focus, .bnd Δ.sd⟩))

theorem OnC.bind {θ : Subst σ} {Γ Δ : Ctx} (h : θ.OnC Γ Δ) (T : VarType) :
    (θ.under Γ Δ).OnC (Γ.bind T) (Δ.bind T) := by
  refine ⟨⟨h.view.focus, h.view.bd, ?_⟩, h.past⟩
  change (θ.set _ _).Ok (Γ.tree.modify _ Γ.focus) (Δ.tree.modify _ Δ.focus)
  rw [← h.view.focus]
  exact h.view.ok.bindF Γ.here Γ.slots Δ.slots T

/-- A walk node is the same in the target, within the walk. -/
theorem OnC.node {θ : Subst σ} {Γ Δ : Ctx} (h : θ.OnC Γ Δ) {i : ℕ} (hi : i ≤ Γ.past.length) :
    Γ.node i = Δ.node i := by
  unfold Ctx.node
  rw [h.view.focus]
  exact Ctx.getD_of_prefix ((List.prefix_cons_inj _).mpr h.past) (Nat.lt_succ_of_le hi) _ _

/-- A substitution between contexts, between the views at a walk node. -/
theorem OnC.atNode {θ : Subst σ} {Γ Δ : Ctx} (h : θ.OnC Γ Δ) {i : ℕ} (hi : i ≤ Γ.past.length) :
    θ.On (Γ.toView.at (Γ.node i) (Γ.has_node i)) (Δ.toView.at (Δ.node i) (Δ.has_node i)) :=
  ⟨h.node hi, h.view.bd, h.view.ok⟩

/-- Under a binder at the walk's node `i`: the slot goes to the target's slot. -/
def underAt (θ : Subst σ) (Γ Δ : Ctx) (i : ℕ) : Subst σ :=
  θ.set ⟨Γ.node i, .bnd Γ.sd⟩ (.ren (.root ⟨Δ.node i, .bnd Δ.sd⟩))

theorem underAt_zero (θ : Subst σ) (Γ Δ : Ctx) : θ.underAt Γ Δ 0 = θ.under Γ Δ := rfl

theorem OnC.bindAt {θ : Subst σ} {Γ Δ : Ctx} (h : θ.OnC Γ Δ) {i : ℕ} (hi : i ≤ Γ.past.length)
    (T : VarType) : (θ.underAt Γ Δ i).OnC (Γ.bindAt i T) (Δ.bindAt i T) := by
  refine ⟨⟨h.view.focus, h.view.bd, ?_⟩, h.past⟩
  change (θ.set _ _).Ok (Γ.tree.modify _ (Γ.node i)) (Δ.tree.modify _ (Δ.node i))
  rw [← h.node hi]
  exact h.view.ok.bindF (Γ.has_node i) Γ.slots Δ.slots T

end Subst

/-! ## Substitution in terms and formulas -/

/-- A term at an equal type. -/
def Term.castT {V : View} {U T : VarType} (e : U = T) (t : Term σ V U) : Term σ V T := e ▸ t

/-- ⭐**A value entry, as a term**: the η-expanded address, or the entry's term moved into the
    target. -/
def SubE.toTerm (W : View) (T : VarType) : (e : SubE σ) → e.Fits W.tree W.focus T → Term σ W T
  | .ren w, h => Term.eta T w h
  | .tm _ _ t _ _, h => Term.castT h.1 (Term.move ⟨h.2.1, h.2.2⟩ t)
  | .body _ _ _ t _ _, h => Term.castT h.1 (Term.move ⟨h.2.1, h.2.2.1⟩ t)
  | .hide, h => h.elim

mutual
  /-- Substitution in function applications. -/
  def Func.subst (θ : Subst σ) {V W : View} (h : θ.On V W) : {n : ℕ} → Func σ V n → Func σ W n
    | _, .F f => .F f
    | _, .eval g t => .eval (Func.subst θ h g) (Term.subst θ h t)

  /-- ⭐**Substitution in terms.** -/
  def Term.subst (θ : Subst σ) {V W : View} (h : θ.On V W) : {T : VarType} → Term σ V T → Term σ W T
    | _, .var v hv => (θ.at v).toTerm W .Var (h.fits hv)
    | _, .func f => .func (Func.subst θ h f)
    | _, .unit => .unit
    | _, .pair s t => .pair (Term.subst θ h s) (Term.subst θ h t)
    | _, .boxtm t => .boxtm (Term.subst θ (h.push true) t)
    | _, .diatm y hy t => .diatm (θ.at y).wIdx (h.poss hy) (Term.subst θ (h.pushW y hy _) t)
end

/-- Substitution in relation applications. -/
def Rel.subst (θ : Subst σ) {V W : View} (h : θ.On V W) : {n : ℕ} → Rel σ V n → Rel σ W n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (Rel.subst θ h ρ) (Term.subst θ h t)

/-- ⭐**Substitution in formulas.**  `◇⁰_y` follows `y`'s image; `⇑` changes nothing. -/
def WFF.subst : (θ : Subst σ) → {Γ Δ : Ctx} → θ.OnC Γ Δ → WFF σ Γ → WFF σ Δ
  | θ, _, _, h, .atom ρ => .atom (Rel.subst θ h.view ρ)
  | θ, _, _, h, .eq s t => .eq (Term.subst θ h.view s) (Term.subst θ h.view t)
  | _, _, _, _, .top => .top
  | _, _, _, _, .bot => .bot
  | θ, _, _, h, .and φ ψ => .and (WFF.subst θ h φ) (WFF.subst θ h ψ)
  | θ, _, _, h, .or φ ψ => .or (WFF.subst θ h φ) (WFF.subst θ h ψ)
  | θ, _, _, h, .imp φ ψ => .imp (WFF.subst θ h φ) (WFF.subst θ h ψ)
  | θ, Γ, Δ, h, .allAt i hi T φ =>
      .allAt i (hi.trans h.past.length_le) T (WFF.subst (θ.underAt Γ Δ i) (h.bindAt hi T) φ)
  | θ, Γ, Δ, h, .exAt i hi T φ =>
      .exAt i (hi.trans h.past.length_le) T (WFF.subst (θ.underAt Γ Δ i) (h.bindAt hi T) φ)
  | θ, _, _, h, .box φ => .box (WFF.subst θ h.push φ)
  | θ, _, _, h, .optx y hy φ =>
      .optx (θ.at y).wIdx (h.view.wit hy) (WFF.subst θ (h.openW y hy _) φ)
  | θ, _, _, h, .up hh φ => .up (h.past_ne hh) (WFF.subst θ (h.down hh _) φ)

/-! ## Instantiation -/

namespace Subst

/-- An address of the target fits where it lives. -/
theorem fits_ren {L : Tree} {v : VarSymb} {T : VarType} (hv : L.Ref v T) :
    (SubE.ren v : SubE σ).Fits L v.pos T := ⟨rfl, hv⟩

/-- A substitution that fits a smaller tree, changed at a root that the larger one declares anew. -/
theorem Ok.declare {θ : Subst σ} {L L₁ L' : Tree} (h : θ.Ok L L') {r₀ : Root} {T : VarType}
    (hn : ¬ L.Typed r₀) (hL : L.Le L₁) (hs : L₁.Sk L) (h₀ : L₁.entry r₀ = some (.decl T))
    (hr : ∀ r, r ≠ r₀ → L₁.entry r = L.entry r) (ho : ∀ y, L₁.Opened y → L.Opened y) {e : SubE σ}
    (he : e.Fits L' r₀.pos T) : (θ.set r₀ e).Ok L₁ L' := by
  refine ⟨hs.trans h.sk, fun r U hU => ?_, fun r X hX => ?_, fun y hy => ?_⟩
  · by_cases e' : r = r₀
    · subst e'
      cases h₀.symm.trans hU
      rw [set_self]
      exact he
    · rw [set_ne e']
      exact h.decl r U (hr r e' ▸ hU)
  · have e' : r ≠ r₀ := by rintro rfl; cases h₀.symm.trans hX
    rw [set_ne e']
    exact h.wroot r X (hr r e' ▸ hX)
  · obtain ⟨X, hX, hf⟩ := h.opened y (ho y hy)
    exact ⟨X, hL.wit hX, by
      rw [at_set fun e' => hn (by rw [← e']; exact hX.typed)]; exact hf⟩

theorem Ok.id {L L' : Tree} {bd : ℕ} (hg : L.Good bd) (h : L.Le L') : (Subst.id : Subst
    σ).Ok L L' :=
  ⟨h.sk, fun _ _ hr => ⟨rfl, Or.inl (h.entry hr)⟩, fun _ _ hr => ⟨rfl, h.entry hr⟩, fun y hy => by
    obtain ⟨X, hX⟩ := hg.wit hy
    exact ⟨X, hX, by rw [at_id]; exact ⟨rfl, h.ref (hX.ref hy)⟩⟩⟩

/-- Instantiation: the newest slot at the focus goes to `e`, every other root to itself. -/
def inst (Γ : Ctx) (e : SubE σ) : Subst σ := Subst.id.set ⟨Γ.focus, .bnd Γ.sd⟩ e

/-- ⭐**Instantiation fits**, into any context that grows the source. -/
theorem OnC.inst {Γ Δ : Ctx} (h : Γ.Le Δ) {T : VarType} {e : SubE σ}
    (he : e.Fits Δ.tree Δ.focus T) : (Subst.inst Γ e).OnC (Γ.bind T) Δ := by
  have hk := Tree.sk_modify (Layer.bindF Γ.sd T) (fun _ => by rfl) Γ.tree Γ.focus
  refine ⟨⟨h.view.focus, h.view.bd, ?_⟩, h.past⟩
  exact (Ok.id Γ.good h.view.tree).declare (fun ht => Γ.slots.ne ht Γ.focus rfl)
    (Γ.toView.le_bind Γ.sd Γ.slots T).tree hk.2 (Tree.entry_bindF_self Γ.here _ _)
    (fun r hr => Tree.entry_bindF_ne hr) (fun _ => Tree.opened_bindF)
    (by change e.Fits _ Γ.focus T; rw [h.view.focus]; exact he)

/-- Instantiation at the walk's node `i`: the newest slot there goes to `e`. -/
def instAt (Γ : Ctx) (i : ℕ) (e : SubE σ) : Subst σ := Subst.id.set ⟨Γ.node i, .bnd Γ.sd⟩ e

theorem instAt_zero (Γ : Ctx) (e : SubE σ) : Subst.instAt Γ 0 e = Subst.inst Γ e := rfl

/-- ⭐**Instantiation at a walk node fits**, into any context that grows the source. -/
theorem OnC.instAt {Γ Δ : Ctx} (h : Γ.Le Δ) {i : ℕ} {T : VarType} {e : SubE σ}
    (he : e.Fits Δ.tree (Γ.node i) T) : (Subst.instAt Γ i e).OnC (Γ.bindAt i T) Δ := by
  have hk := Tree.sk_modify (Layer.bindF Γ.sd T) (fun _ => by rfl) Γ.tree (Γ.node i)
  refine ⟨⟨h.view.focus, h.view.bd, ?_⟩, h.past⟩
  exact (Ok.id Γ.good h.view.tree).declare (fun ht => Γ.slots.ne ht (Γ.node i) rfl)
    (Γ.toView.le_bindAt (Γ.node i) Γ.sd Γ.slots T).tree hk.2
    (Tree.entry_bindF_self (Γ.has_node i) _ _) (fun r hr => Tree.entry_bindF_ne hr)
    (fun _ => Tree.opened_bindF) he

end Subst

/-- A term of a view, as an entry. -/
abbrev Term.ent {V : View} {T : VarType} (t : Term σ V T) : SubE σ :=
  .tm V T t (fun p => p) (fun r => r.name)

theorem Term.ent_fits {V W : View} {T : VarType} (t : Term σ V T) (h : V.Le W) :
    t.ent.Fits W.tree W.focus T := ⟨rfl, h.focus.symm, .of_le h.tree⟩

/-- ⭐**Instantiation**: the newest binder at the focus, by a term of the focus. -/
def WFF.inst {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T)) (t : Term σ Γ.toView T) : WFF σ Γ :=
  WFF.subst (Subst.inst Γ t.ent) (.inst (.refl Γ) (t.ent_fits (.refl _))) φ

/-- ⭐**A binder opened at a fresh root**: instantiated at the η-expanded next free root
    (`∀`-introduction, `∃`-elimination). -/
def WFF.instFresh {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T)) : WFF σ (Γ.addEntry (.decl T)) :=
  WFF.inst (φ.mono ((Γ.le_addEntry _).bind T)) (Term.eta T _ (Γ.toView.ty_newRoot T))

/-- ⭐**The fresh root of a walk node**, η-expanded, as a term of that node's view in the context
    with the root added. -/
abbrev Ctx.freshTm (Γ : Ctx) (i : ℕ) (T : VarType) :
    Term σ ((Γ.addEntryAt i (.decl T)).toView.at ((Γ.addEntryAt i (.decl T)).node i)
      ((Γ.addEntryAt i (.decl T)).has_node i)) T :=
  Term.eta T _ ((Γ.toView.at (Γ.node i) (Γ.has_node i)).ty_newRoot T)

/-- ⭐**Instantiation at a walk node**: the newest binder at the walk's node `i`, by a term of
    that node's view. -/
def WFF.instAt {Γ : Ctx} {i : ℕ} {T : VarType} (φ : WFF σ (Γ.bindAt i T))
    (t : Term σ (Γ.toView.at (Γ.node i) (Γ.has_node i)) T) : WFF σ Γ :=
  WFF.subst (Subst.instAt Γ i t.ent) (.instAt (.refl Γ) (t.ent_fits (.refl _))) φ

/-- ⭐**A walk-node binder opened at a fresh root of that node** (`∀ⁱ`-introduction,
    `∃ⁱ`-elimination). -/
def WFF.instFreshAt {Γ : Ctx} {i : ℕ} {T : VarType} (φ : WFF σ (Γ.bindAt i T)) :
    WFF σ (Γ.addEntryAt i (.decl T)) :=
  WFF.instAt (φ.mono ((Γ.le_addEntryAt i _).bindAtN rfl T)) (Ctx.freshTm Γ i T)

end V13
