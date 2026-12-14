import QML.QML_v14_SemTyping

/-!
# QML v14 — combinators: the maps a model's carriers are closed under

`docs/v14-plan.md` §7.2g, option B (agreed 2026-12-14): V13's combinators (`QML_v13_Model`) with
world parameters.  A model is **closed** (`Model.Closed`) when every typed combinator that
respects its arrows has a value on every object of its source type; that every term has a value
(`Model.Full`) is then a theorem (`Model.Closed.full`, `QML_v14_Compile`).  The condition
mentions no terms.

* **Types under a map of references** (`SemTy.ofTy ws`): a type's meaning with every reference
  sent to a world by `ws`; under `ν` and `◇` the bound world is `▢0` (`RefMap.cons`).
  `Env.semTy` is the case `ws = η.wsem ρ` (`Env.semTy_ofTy`).
* **Combinators** (`Comb`, untyped, typed by `Comb.Has`): V13's (`id`, `comp`, projections,
  pairing, the unit, function symbols); `app u` (a `ν`-object's value at `u`); moves through the
  transparent `@` (`atOut`, `atIn`, `atRe`, `atJoin`, `atMap`, `atPair`, `atUnit`); and one
  binder each for `ν` and `◇`, with a named position: `nuLam c B g`, the `ν`-object whose value at
  a successor is `g`'s with `c` sent there, and `diaLam x c B g`, the possible object on a given
  one whose content is `g`'s on the content and the environment (read as `@x`).  V13's `boxMap`,
  `boxPair`, `strength`, `diaMap` are instances.
* **Arrows** (`Comb.Ok L x`): evaluated at the world of `x`, a combinator reads `ν`-objects only
  along the moves of a tree `L`, leaves `@` only at its own world, and its binders are new; under
  a binder `L` gains the binder's world, frozen, as a term's own branch (step 5, plan §7.2h: the
  moves are `Tree.Arrow`'s, closed under the axioms in force, so T, B, 4 and 5 need no keep
  combinators).  Closure is asked only of these, so a world without successors asks nothing a
  term could not give.
* **Evaluation** (`Comb.eval`) is on objects, partial, as `Term.interp`.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Maps of references -/

/-- A map of references under one more binder: `▢0` goes to `v`, the others down one. -/
def RefMap.cons {W : Type u} (v : W) (ws : WRef → W) : WRef → W
  | .free p => ws (.free p)
  | .bnd 0 => v
  | .bnd (i + 1) => ws (.bnd i)

open Classical in
/-- A map of references with `x` inserted at bound index `k`. -/
noncomputable def RefMap.ins {W : Type u} (k : ℕ) (x : W) (ws : WRef → W) : WRef → W
  | .free p => ws (.free p)
  | .bnd i => if i = k then x else if k < i then ws (.bnd (i - 1)) else ws (.bnd i)

theorem RefMap.cons_shift {W : Type u} (v : W) (ws : WRef → W) (r : WRef) :
    RefMap.cons v ws (r.shift 0) = ws r := by
  cases r with
  | free p => rfl
  | bnd i => simp [WRef.shift, RefMap.cons]

theorem RefMap.ins_cons {W : Type u} (k : ℕ) (x v : W) (ws : WRef → W) :
    RefMap.ins (k + 1) x (RefMap.cons v ws) = RefMap.cons v (RefMap.ins k x ws) := by
  funext r
  cases r with
  | free p => rfl
  | bnd i =>
      cases i with
      | zero => simp [RefMap.ins, RefMap.cons]
      | succ i =>
          simp only [RefMap.ins, RefMap.cons, Nat.add_right_cancel_iff,
            Nat.add_lt_add_iff_right]
          by_cases h₁ : i = k
          · simp [h₁]
          · by_cases h₂ : k < i
            · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
              simp [h₁, h₂]
            · simp [h₁, h₂]

/-! ## Opening at a reference -/

/-- Open at a reference: the index `k` becomes `u`; those above it drop by one.  (Not
    `r.instW k u`: dot notation would take `u` for `r`.) -/
def WRef.instW (k : ℕ) (u : WRef) : WRef → WRef
  | .free q => .free q
  | .bnd i => if i = k then u else if k < i then .bnd (i - 1) else .bnd i

/-- ⭐**A type opened at a reference.** -/
def Ty.instW (k : ℕ) (u : WRef) : Ty → Ty
  | .base => .base
  | .unit => .unit
  | .prod A B => .prod (A.instW k u) (B.instW k u)
  | .nu B => .nu (B.instW (k + 1) (u.shift 0))
  | .at w A => .at (WRef.instW k u w) (A.instW k u)
  | .dia A => .dia (A.instW (k + 1) (u.shift 0))

theorem WRef.shift_free (c : ℕ) (p : Pos) : (WRef.free p).shift c = .free p := rfl

/-- Opening at a free reference is opening at its position. -/
theorem Ty.instW_free : ∀ (k : ℕ) (p : Pos) (A : Ty), A.instW k (.free p) = A.inst k p
  | _, _, .base => rfl
  | _, _, .unit => rfl
  | k, p, .prod A B => by rw [Ty.instW, Ty.inst, Ty.instW_free k p A, Ty.instW_free k p B]
  | k, p, .nu B => by rw [Ty.instW, Ty.inst, WRef.shift_free, Ty.instW_free (k + 1) p B]
  | k, p, .at w A => by
      rw [Ty.instW, Ty.inst, Ty.instW_free k p A]
      cases w <;> rfl
  | k, p, .dia A => by rw [Ty.instW, Ty.inst, WRef.shift_free, Ty.instW_free (k + 1) p A]

/-! ## Meaning under a map of references -/

/-- ⭐**A type's meaning at `w`, its references sent along `ws`.** -/
def SemTy.ofTy {W : Type u} : (WRef → W) → W → Ty → SemTy W
  | _, _, .base => .base
  | _, _, .unit => .unit
  | ws, w, .prod A B => .prod (SemTy.ofTy ws w A) (SemTy.ofTy ws w B)
  | ws, w, .nu B => .nu w fun v => SemTy.ofTy (RefMap.cons v ws) w B
  | ws, _, .at u A => .at (ws u) (SemTy.ofTy ws (ws u) A)
  | ws, w, .dia A => .dia w fun v => SemTy.ofTy (RefMap.cons v ws) v A

theorem RefMap.instW {W : Type u} (ws : WRef → W) (k : ℕ) (u : WRef) (r : WRef) :
    ws (WRef.instW k u r) = RefMap.ins k (ws u) ws r := by
  cases r with
  | free p => rfl
  | bnd i =>
      simp only [WRef.instW, RefMap.ins]
      split_ifs <;> rfl

/-- ⭐**Opening at a reference commutes with meaning.** -/
theorem SemTy.ofTy_instW {W : Type u} :
    ∀ (k : ℕ) (u : WRef) (ws : WRef → W) (w : W) (A : Ty),
      SemTy.ofTy ws w (A.instW k u) = SemTy.ofTy (RefMap.ins k (ws u) ws) w A
  | _, _, _, _, .base => rfl
  | _, _, _, _, .unit => rfl
  | k, u, ws, w, .prod A B => by
      simp only [Ty.instW, SemTy.ofTy, SemTy.ofTy_instW k u ws w A, SemTy.ofTy_instW k u ws w B]
  | k, u, ws, w, .nu B => by
      simp only [Ty.instW, SemTy.ofTy]
      congr 1
      funext v
      rw [SemTy.ofTy_instW (k + 1), RefMap.cons_shift, RefMap.ins_cons]
  | k, u, ws, _, .at r A => by
      simp only [Ty.instW, SemTy.ofTy, RefMap.instW, SemTy.ofTy_instW k u ws _ A]
  | k, u, ws, w, .dia A => by
      simp only [Ty.instW, SemTy.ofTy]
      congr 1
      funext v
      rw [SemTy.ofTy_instW (k + 1), RefMap.cons_shift, RefMap.ins_cons]

theorem RefMap.ins_zero {W : Type u} (x : W) (ws : WRef → W) :
    RefMap.ins 0 x ws = RefMap.cons x ws := by
  funext r
  cases r with
  | free p => rfl
  | bnd i =>
      cases i with
      | zero => simp [RefMap.ins, RefMap.cons]
      | succ i => simp [RefMap.ins, RefMap.cons]

/-- A body opened at `u` means the family at `u`'s world. -/
theorem SemTy.ofTy_instW_zero {W : Type u} (u : WRef) (ws : WRef → W) (w : W) (B : Ty) :
    SemTy.ofTy ws w (B.instW 0 u) = SemTy.ofTy (RefMap.cons (ws u) ws) w B := by
  rw [SemTy.ofTy_instW, RefMap.ins_zero]

/-- An environment's map of references under a binder. -/
theorem Env.wsem_cons {M : Model.{u} σ} (η : Env M) (v : M.frame.W) (ρ : ℕ → M.frame.W) :
    η.wsem (Bnd.cons v ρ) = RefMap.cons v (η.wsem ρ) := by
  funext r
  cases r with
  | free p => rfl
  | bnd i => cases i <;> rfl

/-- ⭐**An environment's meanings are meanings under its map of references.** -/
theorem Env.semTy_ofTy {M : Model.{u} σ} (η : Env M) :
    ∀ (ρ : ℕ → M.frame.W) (w : M.frame.W) (T : Ty), η.semTy ρ w T = SemTy.ofTy (η.wsem ρ) w T
  | _, _, .base => rfl
  | _, _, .unit => rfl
  | ρ, w, .prod A B => by
      simp only [Env.semTy, SemTy.ofTy, Env.semTy_ofTy η ρ w A, Env.semTy_ofTy η ρ w B]
  | ρ, w, .nu B => by
      simp only [Env.semTy, SemTy.ofTy]
      congr 1
      funext v
      rw [Env.semTy_ofTy η _ w B, η.wsem_cons]
  | ρ, _, .at u A => by
      simp only [Env.semTy, SemTy.ofTy, Env.semTy_ofTy η ρ _ A]
  | ρ, w, .dia A => by
      simp only [Env.semTy, SemTy.ofTy]
      congr 1
      funext v
      rw [Env.semTy_ofTy η _ v A, η.wsem_cons]

/-! ## A position sent elsewhere -/

/-- A map of references with the position `c` sent to `v`: a named binder's world. -/
def RefMap.upd {W : Type u} (ws : WRef → W) (c : Pos) (v : W) : WRef → W :=
  fun r => if r = .free c then v else ws r

/-- ⭐**A type that does not mention the position `c`.** -/
def Ty.Avoids (c : Pos) : Ty → Prop
  | .base => True
  | .unit => True
  | .prod A B => A.Avoids c ∧ B.Avoids c
  | .nu B => B.Avoids c
  | .at w A => w ≠ .free c ∧ A.Avoids c
  | .dia A => A.Avoids c

theorem RefMap.upd_cons {W : Type u} (ws : WRef → W) (c : Pos) (v v' : W) :
    RefMap.cons v' (RefMap.upd ws c v) = RefMap.upd (RefMap.cons v' ws) c v := by
  funext r
  cases r with
  | free p => rfl
  | bnd i => cases i <;> rfl

/-- A type that does not mention `c` means the same wherever `c` is sent. -/
theorem SemTy.ofTy_upd {W : Type u} (c : Pos) (v : W) :
    ∀ (ws : WRef → W) (w : W) (A : Ty), A.Avoids c →
      SemTy.ofTy (RefMap.upd ws c v) w A = SemTy.ofTy ws w A
  | _, _, .base, _ => rfl
  | _, _, .unit, _ => rfl
  | ws, w, .prod A B, h => by
      simp only [SemTy.ofTy, SemTy.ofTy_upd c v ws w A h.1, SemTy.ofTy_upd c v ws w B h.2]
  | ws, w, .nu B, h => by
      simp only [SemTy.ofTy]
      congr 1
      funext v'
      rw [RefMap.upd_cons, SemTy.ofTy_upd c v _ w B h]
  | ws, _, .at u A, h => by
      have e : RefMap.upd ws c v u = ws u := if_neg h.1
      simp only [SemTy.ofTy, e, SemTy.ofTy_upd c v ws _ A h.2]
  | ws, w, .dia A, h => by
      simp only [SemTy.ofTy]
      congr 1
      funext v'
      rw [RefMap.upd_cons, SemTy.ofTy_upd c v _ _ A h]

theorem SemTy.ofTy_abst_gen {W : Type u} (c : Pos) :
    ∀ (k : ℕ) (ws₁ ws₂ : WRef → W) (w : W) (B : Ty), (∀ r, ws₁ (WRef.abst k c r) = ws₂ r) →
      SemTy.ofTy ws₁ w (B.abst k c) = SemTy.ofTy ws₂ w B
  | _, _, _, _, .base, _ => rfl
  | _, _, _, _, .unit, _ => rfl
  | k, ws₁, ws₂, w, .prod A B, h => by
      simp only [Ty.abst, SemTy.ofTy, SemTy.ofTy_abst_gen c k ws₁ ws₂ w A h,
        SemTy.ofTy_abst_gen c k ws₁ ws₂ w B h]
  | k, ws₁, ws₂, w, .nu B, h => by
      simp only [Ty.abst, SemTy.ofTy]
      congr 1
      funext v
      exact SemTy.ofTy_abst_gen c (k + 1) _ _ w B (lift h v)
  | k, ws₁, ws₂, _, .at u A, h => by
      simp only [Ty.abst, SemTy.ofTy, h u, SemTy.ofTy_abst_gen c k ws₁ ws₂ _ A h]
  | k, ws₁, ws₂, w, .dia A, h => by
      simp only [Ty.abst, SemTy.ofTy]
      congr 1
      funext v
      exact SemTy.ofTy_abst_gen c (k + 1) _ _ v A (lift h v)
where
  lift {k : ℕ} {ws₁ ws₂ : WRef → W} (h : ∀ r, ws₁ (WRef.abst k c r) = ws₂ r) (v : W) :
      ∀ r, RefMap.cons v ws₁ (WRef.abst (k + 1) c r) = RefMap.cons v ws₂ r
    | .free q => by
        by_cases e : q = c
        · subst e
          have := h (.free q)
          simp only [WRef.abst, if_true] at this ⊢
          exact this
        · have := h (.free q)
          simp only [WRef.abst, if_neg e] at this ⊢
          exact this
    | .bnd 0 => by simp [WRef.abst, RefMap.cons]
    | .bnd (i + 1) => by
        have := h (.bnd i)
        simp only [WRef.abst] at this ⊢
        by_cases hk : k ≤ i
        · rw [if_pos (by omega)]
          rw [if_pos hk] at this
          exact this
        · rw [if_neg (by omega)]
          rw [if_neg hk] at this
          exact this

/-- ⭐**A body closed over `c` means the body with `c` sent to the successor.** -/
theorem SemTy.ofTy_abst {W : Type u} (c : Pos) (v : W) (ws : WRef → W) (w : W) (B : Ty) :
    SemTy.ofTy (RefMap.cons v ws) w (B.abst 0 c) = SemTy.ofTy (RefMap.upd ws c v) w B := by
  refine SemTy.ofTy_abst_gen c 0 _ _ w B fun r => ?_
  cases r with
  | free q =>
      by_cases e : q = c
      · subst e
        simp [WRef.abst, RefMap.cons, RefMap.upd]
      · simp [WRef.abst, RefMap.cons, RefMap.upd, e]
  | bnd i => simp [WRef.abst, RefMap.cons, RefMap.upd]

/-! ## Combinators -/

/-- ⭐**The combinators**: the maps a model's carriers are closed under, untyped (typed by
    `Comb.Has`).  `@` is transparent (an object of `@v S` is one of `S` at `v`), so the `at`
    formers move objects between worlds without reading them.  `nuLam c B g` is the `ν`-object
    whose value at each successor is `g`'s with the position `c` sent there (held where it is);
    `diaLam x c B g` the possible object on the given one whose content at each world of its
    extent is `g`'s on the content and the environment (read there as `@x`). -/
inductive Comb (σ : Signature) : Type where
  | id
  | comp (g h : Comb σ)
  | fst
  | snd
  | pair (g h : Comb σ)
  | unit
  | func (f : σ.FuncSyms) (gs : Fin (σ.funcArity f) → Comb σ)
  /-- A `ν`-object's value at the world of `u`. -/
  | app (u : WRef)
  /-- An `@u` object read at `u`. -/
  | atOut (u : WRef)
  /-- An object of `u`'s world as an `@u` object. -/
  | atIn (u : WRef)
  /-- An `@p` object as one of `@u @p`. -/
  | atRe (u : WRef)
  /-- An `@u @p` object as one of `@p`. -/
  | atJoin
  /-- A map inside `@u`, at `u`'s world. -/
  | atMap (u : WRef) (g : Comb σ)
  | atPair (u : WRef)
  | atUnit (u : WRef)
  | nuLam (c : Pos) (B : Ty) (g : Comb σ)
  | diaLam (x : WRef) (c : Pos) (B : Ty) (g : Comb σ)

namespace Comb

/-- ⭐**A combinator's type.** -/
inductive Has : Comb σ → Ty → Ty → Prop where
  | id (A : Ty) : Has .id A A
  | comp {g h : Comb σ} {A B C : Ty} : Has g B C → Has h A B → Has (.comp g h) A C
  | fst (A B : Ty) : Has .fst (.prod A B) A
  | snd (A B : Ty) : Has .snd (.prod A B) B
  | pair {g h : Comb σ} {A B C : Ty} : Has g A B → Has h A C → Has (.pair g h) A (.prod B C)
  | unit (A : Ty) : Has .unit A .unit
  | func {A : Ty} (f : σ.FuncSyms) {gs : Fin (σ.funcArity f) → Comb σ} :
      (∀ i, Has (gs i) A .base) → Has (.func f gs) A .base
  | app (u : WRef) (B : Ty) : Has (.app u) (.nu B) (B.instW 0 u)
  | atOut (u : WRef) (A : Ty) : Has (.atOut u) (.at u A) A
  | atIn (u : WRef) (A : Ty) : Has (.atIn u) A (.at u A)
  | atRe (u p : WRef) (A : Ty) : Has (.atRe u) (.at p A) (.at u (.at p A))
  | atJoin (u p : WRef) (A : Ty) : Has .atJoin (.at u (.at p A)) (.at p A)
  | atMap (u : WRef) {g : Comb σ} {A B : Ty} : Has g A B → Has (.atMap u g) (.at u A) (.at u B)
  | atPair (u : WRef) (A B : Ty) :
      Has (.atPair u) (.prod (.at u A) (.at u B)) (.at u (.prod A B))
  | atUnit (u : WRef) (A : Ty) : Has (.atUnit u) A (.at u .unit)
  | nuLam {c : Pos} {g : Comb σ} {E B : Ty} : Has g E B → E.Avoids c →
      Has (.nuLam c B g) E (.nu (B.abst 0 c))
  | diaLam {x : WRef} {c : Pos} {g : Comb σ} {E A B : Ty} :
      Has g (.prod (.at x E) (A.instW 0 (.free c))) B → E.Avoids c → A.Avoids c →
      Has (.diaLam x c B g) (.prod E (.dia A)) (.dia (B.abst 0 c))

/-- ⭐**A type's spine is well formed** along the arrows `Arr`, at the world of `x`: every `@u`
    reached through products and `@` is one arrow away.  A binder's body must give what a term
    could: a term's type is well formed, and its `ν`- and `◇`-parts are objects already.  Without
    it a binder could build, say, `◇(@x E)` in K, a family no type has. -/
def _root_.V14.Ty.Spine (Arr : WRef → WRef → Prop) : WRef → Ty → Prop
  | x, .prod A B => Ty.Spine Arr x A ∧ Ty.Spine Arr x B
  | x, .at u A => Arr x u ∧ Ty.Spine Arr u A
  | _, _ => True

theorem _root_.V14.Ty.Spine.mono {Arr Arr' : WRef → WRef → Prop}
    (h : ∀ a b, Arr a b → Arr' a b) : ∀ {x : WRef} {A : Ty}, A.Spine Arr x → A.Spine Arr' x
  | _, .prod _ _, ⟨h₁, h₂⟩ => ⟨Ty.Spine.mono h h₁, Ty.Spine.mono h h₂⟩
  | _, .at _ _, ⟨h₁, h₂⟩ => ⟨h _ _ h₁, Ty.Spine.mono h h₂⟩
  | _, .base, _ => trivial
  | _, .unit, _ => trivial
  | _, .nu _, _ => trivial
  | _, .dia _, _ => trivial

/-- ⭐**A binder's new world**: `c` is a successor `b :: p` of the world `x = p`, and nothing is
    held above it.  Under the binder the tree gains `c`, frozen, as a term's own branch. -/
def NewAt (L : Tree) (c : Pos) (x : WRef) : Prop :=
  (∃ b p, c = b :: p ∧ x = .free p) ∧ ∀ b, ¬ L.Has (b :: c)

theorem NewAt.ne {L : Tree} {c : Pos} {x : WRef} (h : NewAt L c x) : x ≠ .free c := by
  obtain ⟨⟨b, p, rfl, rfl⟩, -⟩ := h
  intro e
  injection e with e
  exact List.cons_ne_self _ _ e.symm

/-- ⭐**A combinator respects the tree `L`**, evaluated at the world of `x`: it reads `ν`-objects
    only along `L`'s moves, leaves `@` only at its own world, its binders are new, and what
    their bodies give has a well-formed spine.  The moves are `Tree.Arrow`'s, so the axioms in
    force close them, and a binder's world is frozen, as a term's own branch is. -/
def Ok : Comb σ → Tree → WRef → Prop
  | .comp g h, L, x => g.Ok L x ∧ h.Ok L x
  | .pair g h, L, x => g.Ok L x ∧ h.Ok L x
  | .func _ gs, L, x => ∀ i, (gs i).Ok L x
  | .app u, L, x => L.ArrowW x u
  | .atOut u, _, x => u = x
  | .atIn u, _, x => u = x
  | .atMap u g, L, _ => g.Ok L u
  | .nuLam c B g, L, x => NewAt L c x ∧ B.Spine (L.add c true).ArrowW x ∧
      g.Ok (L.add c true) x
  | .diaLam y c B g, L, x => y = x ∧ NewAt L c x ∧ B.Spine (L.add c true).ArrowW (.free c) ∧
      g.Ok (L.add c true) (.free c)
  | _, _, _ => True

/-- The moves between references of a tree with the same positions and no fewer free ones. -/
theorem _root_.V14.Tree.ArrowW.sk {L L' : Tree} (h : L.Sk L') :
    ∀ {a b : WRef}, L.ArrowW a b → L'.ArrowW a b
  | .free _, .free _, ha => h.arrow ha
  | .free _, .bnd _, ha => ha.elim
  | .bnd _, _, ha => ha.elim

theorem _root_.V14.Tree.Sk.add_layer {L L' : Tree} (h : L.Sk L') (c : Pos) (f : Bool) :
    (L.add c f).Sk (L'.add c f) := by
  refine ⟨fun q hq => ?_, fun q ⟨ℓ, hq, hf⟩ => ?_⟩
  · rcases Tree.has_add hq with rfl | hq
    · exact ⟨_, if_pos rfl⟩
    · by_cases e : q = c
      · subst e; exact ⟨_, if_pos rfl⟩
      obtain ⟨ℓ', h'⟩ := h.has q hq
      exact ⟨ℓ', by rw [Tree.at_add, if_neg e]; exact h'⟩
  · refine show ∃ ℓ', (L'.add c f).at q = some ℓ' ∧ ℓ'.frozen = false from ?_
    rw [Tree.at_add] at hq ⊢
    split_ifs at hq ⊢ with e
    · exact ⟨_, rfl, Option.some.inj hq ▸ hf⟩
    · exact h.free q ⟨ℓ, hq, hf⟩

/-- A free position of a tree with a frozen layer added is one of the tree's. -/
theorem _root_.V14.Tree.free_of_add {L : Tree} {c q : Pos} (h : (L.add c true).Free q) :
    q ≠ c ∧ L.Free q := by
  obtain ⟨ℓ, hq, hf⟩ := h
  change (if q = c then some (Layer.new true) else L.at q) = some ℓ at hq
  split_ifs at hq with e
  · cases hq
    exact absurd hf (by decide)
  · exact ⟨e, ℓ, hq, hf⟩

/-- A held position is listed. -/
theorem _root_.V14.Tree.mem_of_has : ∀ {L : Tree} {p : Pos}, L.Has p → p ∈ L.map Prod.fst
  | [], _, ⟨_, h⟩ => by cases h
  | (q, _) :: L, p, ⟨ℓ, h⟩ => by
      change (if p = q then _ else _) = _ at h
      split_ifs at h with e
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (Tree.mem_of_has ⟨ℓ, h⟩)

/-- A tree with the same positions as another, and no fewer free ones: still respected. -/
theorem Ok.mono : ∀ (P : Comb σ) {L L' : Tree} {x : WRef}, L.Sk L' →
    (∀ q, L'.Has q → L.Has q) → P.Ok L x → P.Ok L' x
  | .id, _, _, _, _, _, _ => trivial
  | .comp g h, _, _, _, hA, hH, ⟨h₁, h₂⟩ => ⟨Ok.mono g hA hH h₁, Ok.mono h hA hH h₂⟩
  | .fst, _, _, _, _, _, _ => trivial
  | .snd, _, _, _, _, _, _ => trivial
  | .pair g h, _, _, _, hA, hH, ⟨h₁, h₂⟩ => ⟨Ok.mono g hA hH h₁, Ok.mono h hA hH h₂⟩
  | .unit, _, _, _, _, _, _ => trivial
  | .func _ gs, _, _, _, hA, hH, h => fun i => Ok.mono (gs i) hA hH (h i)
  | .app _, _, _, _, hA, _, h => Tree.ArrowW.sk hA h
  | .atOut _, _, _, _, _, _, h => h
  | .atIn _, _, _, _, _, _, h => h
  | .atRe _, _, _, _, _, _, _ => trivial
  | .atJoin, _, _, _, _, _, _ => trivial
  | .atMap _ g, _, _, _, hA, hH, h => Ok.mono g hA hH h
  | .atPair _, _, _, _, _, _, _ => trivial
  | .atUnit _, _, _, _, _, _, _ => trivial
  | .nuLam c _ g, _, _, _, hA, hH, ⟨⟨h₁, h₁'⟩, hs, h₂⟩ =>
      ⟨⟨h₁, fun b h => h₁' b (hH _ h)⟩, hs.mono fun _ _ => Tree.ArrowW.sk (hA.add_layer c true),
        Ok.mono g (hA.add_layer c true) (add_has hH c) h₂⟩
  | .diaLam _ c _ g, _, _, _, hA, hH, ⟨h₀, ⟨h₁, h₁'⟩, hs, h₂⟩ =>
      ⟨h₀, ⟨h₁, fun b h => h₁' b (hH _ h)⟩,
        hs.mono fun _ _ => Tree.ArrowW.sk (hA.add_layer c true),
        Ok.mono g (hA.add_layer c true) (add_has hH c) h₂⟩
where
  add_has {L L' : Tree} (hH : ∀ q, L'.Has q → L.Has q) (c : Pos) :
      ∀ q, (L'.add c true).Has q → (L.add c true).Has q := fun q hq => by
    rcases Tree.has_add hq with rfl | hq
    · exact ⟨_, if_pos rfl⟩
    · by_cases e : q = c
      · subst e; exact ⟨_, if_pos rfl⟩
      obtain ⟨ℓ, h⟩ := hH q hq
      exact ⟨ℓ, by rw [Tree.at_add, if_neg e]; exact h⟩

end Comb

/-! ## Evaluation -/

/-- An object read at `v` as an `@` object of its own world. -/
def Frame.Obj.wrapAt {F : Frame.{u} σ} (v : F.W) (o : F.Obj) : F.Obj :=
  ⟨v, .at o.1 o.2.1, o.2.2⟩

namespace Comb

variable (M : Model.{u} σ)

open Classical in
/-- ⭐**A combinator's value on an object**, if it has one, with references sent along `ws`. -/
noncomputable def eval : Comb σ → (WRef → M.frame.W) → M.frame.Obj → Option M.frame.Obj
  | .id, _, o => some o
  | .comp g h, ws, o => (eval h ws o).bind (eval g ws)
  | .fst, ws, o => M.stepObj ws o .fst
  | .snd, ws, o => M.stepObj ws o .snd
  | .pair g h, ws, o => (eval g ws o).bind fun a => (eval h ws o).bind fun b => a.pair b
  | .unit, _, o => some ⟨o.1, .unit, PUnit.unit⟩
  | .func f gs, ws, o =>
      if h : ∀ i, ∃ d, (eval (gs i) ws o).bind (Frame.Obj.as o.1 .base) = some d then
        some ⟨o.1, .base, M.frame.funcInterp f o.1 fun i => (h i).choose⟩
      else none
  | .app u, ws, o => M.stepObj ws o (.app u)
  | .atOut u, ws, o => M.stepObj ws o (.at u)
  | .atIn _, _, o => some (o.wrapAt o.1)
  | .atRe u, ws, o =>
      match o with
      | ⟨w, .at p S, d⟩ => some ⟨w, .at (ws u) (.at p S), (d : M.frame.Dom p S)⟩
      | _ => none
  | .atJoin, _, o =>
      match o with
      | ⟨w, .at _ (.at p S), d⟩ => some ⟨w, .at p S, (d : M.frame.Dom p S)⟩
      | _ => none
  | .atMap u g, ws, o => ((M.stepObj ws o (.at u)).bind (eval g ws)).map (·.wrapAt o.1)
  | .atPair u, ws, o =>
      ((M.stepObj ws o .fst).bind (M.stepObj ws · (.at u))).bind fun a =>
        ((M.stepObj ws o .snd).bind (M.stepObj ws · (.at u))).bind fun b =>
          (a.pair b).map (·.wrapAt o.1)
  | .atUnit u, ws, o => some ⟨o.1, .at (ws u) .unit, PUnit.unit⟩
  | .nuLam c B g, ws, o =>
      M.nuVal o.1 (fun v => SemTy.ofTy (RefMap.cons v ws) o.1 (B.abst 0 c)) fun v =>
        eval g (RefMap.upd ws c v) o
  | .diaLam _ c B g, ws, o =>
      M.diaVal o.1 (fun v => SemTy.ofTy (RefMap.cons v ws) v (B.abst 0 c))
        (fun v => ((M.stepObj ws o .snd).bind
          (M.stepObj (RefMap.upd ws c v) · (.dia (.free c)))).isSome)
        fun v =>
          ((M.stepObj ws o .fst).bind fun e =>
            ((M.stepObj ws o .snd).bind (M.stepObj (RefMap.upd ws c v) · (.dia (.free c)))).bind
              fun z => (e.wrapAt v).pair z).bind (eval g (RefMap.upd ws c v))

end Comb

/-! ## Closed models -/

/-- ⭐**A closed model**: every typed combinator that respects arrows of the model has a value of
    its target type on every object of its source type.  The condition mentions no terms; that
    every term has a value follows (`Model.Closed.full`). -/
def Model.Closed (M : Model.{u} σ) : Prop :=
  ∀ (P : Comb σ) (A B : Ty) (L : Tree) (x : WRef) (ws : WRef → M.frame.W),
    P.Has A B → P.Ok L x → (∀ a b, L.ArrowW a b → M.frame.R (ws a) (ws b)) →
    ∀ d : M.frame.Dom (ws x) (SemTy.ofTy ws (ws x) A),
      ∃ e : M.frame.Dom (ws x) (SemTy.ofTy ws (ws x) B), P.eval M ws ⟨_, _, d⟩ = some ⟨_, _, e⟩

end V14
