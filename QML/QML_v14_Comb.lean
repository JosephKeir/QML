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

open Classical in
/-- A map of references with `x` inserted at bound index `k`. -/
noncomputable def RefMap.ins {W : Type u} (k : ℕ) (x : W) (ws : WRef → W) : WRef → W
  | .free p => ws (.free p)
  | .bnd i => if i = k then x else if k < i then ws (.bnd (i - 1)) else ws (.bnd i)

theorem RefMap.ins_zero {W : Type u} (x : W) (ws : WRef → W) :
    RefMap.ins 0 x ws = RefMap.cons x ws := by
  funext r
  cases r with
  | free p => rfl
  | bnd i =>
      cases i with
      | zero => simp [RefMap.ins, RefMap.cons]
      | succ i => simp [RefMap.ins, RefMap.cons]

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

/-- A reference under `j` more binders. -/
def WRef.shiftN : ℕ → WRef → WRef
  | 0, u => u
  | j + 1, u => (WRef.shiftN j u).shift 0

theorem WRef.shiftN_free (j : ℕ) (p : Pos) : WRef.shiftN j (.free p) = .free p := by
  induction j with
  | zero => rfl
  | succ j ih => simp [WRef.shiftN, ih, WRef.shift]

theorem WRef.shiftN_bnd (j m : ℕ) : WRef.shiftN j (.bnd m) = .bnd (m + j) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [WRef.shiftN, ih, WRef.shift]; omega

/-- `instW` is a mapped type. -/
theorem Ty.instW_mapR (k : ℕ) (u : WRef) : ∀ (j : ℕ) (A : Ty),
    A.instW (k + j) (WRef.shiftN j u) =
      A.mapR (fun j => WRef.instW (k + j) (WRef.shiftN j u)) j
  | _, .base => rfl
  | _, .unit => rfl
  | j, .prod A B => by
      simp only [Ty.instW, Ty.mapR, Ty.instW_mapR k u j A, Ty.instW_mapR k u j B]
  | j, .nu B => by
      simp only [Ty.instW, Ty.mapR]
      rw [← Ty.instW_mapR k u (j + 1) B]
      rfl
  | j, .at r A => by simp only [Ty.instW, Ty.mapR, Ty.instW_mapR k u j A]
  | j, .dia A => by
      simp only [Ty.instW, Ty.mapR]
      rw [← Ty.instW_mapR k u (j + 1) A]
      rfl

/-- ⭐**Opening at a reference commutes with meaning.** -/
theorem SemTy.ofTy_instW {W : Type u} (k : ℕ) (u : WRef) (ws : WRef → W) (A : Ty) :
    SemTy.ofTy ws (A.instW k u) = SemTy.ofTy (RefMap.ins k (ws u) ws) A := by
  have e := Ty.instW_mapR k u 0 A
  simp only [Nat.add_zero, WRef.shiftN] at e
  rw [e]
  refine SemTy.ofTy_mapR _ (P := fun _ _ => True) (fun j r S _ => ?_) A (Ty.RefsOn.true 0 A)
  cases r with
  | free q => rfl
  | bnd i =>
      by_cases h₁ : i < j
      · simp [WRef.instW, h₁, show i ≠ k + j by omega, show ¬ k + j < i by omega]
      · by_cases h₂ : i = k + j
        · subst h₂
          cases u with
          | free q => simp [WRef.instW, WRef.shiftN_free, RefMap.ins]
          | bnd m => simp [WRef.instW, WRef.shiftN_bnd, RefMap.ins]
        · by_cases h₃ : k + j < i
          · simp [WRef.instW, RefMap.ins, h₂, h₃, show ¬ i - 1 < j by omega,
              show i - j ≠ k by omega, show k < i - j by omega,
              show i - 1 - j = i - j - 1 by omega, show j ≤ i by omega]
          · simp [WRef.instW, RefMap.ins, h₁, h₂, h₃, show i - j ≠ k by omega,
              show ¬ k < i - j by omega]

/-- A body opened at `u` means the body with `▢0` at `u`'s world. -/
theorem SemTy.ofTy_instW_zero {W : Type u} (u : WRef) (ws : WRef → W) (B : Ty) :
    SemTy.ofTy ws (B.instW 0 u) = SemTy.ofTy (RefMap.cons (ws u) ws) B := by
  rw [SemTy.ofTy_instW, RefMap.ins_zero]

/-- ⭐**An environment's meanings are meanings under its map of references.** -/
theorem Env.semTy_ofTy {M : Model.{u} σ} (η : Env M) (ρ : ℕ → M.frame.W) (T : Ty) :
    η.semTy ρ T = SemTy.ofTy (η.wsem ρ) T := rfl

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

theorem Ty.Avoids.refsOn {c : Pos} : ∀ {k : ℕ} (A : Ty), A.Avoids c →
    A.RefsOn (fun _ r => r ≠ .free c) k
  | _, .base, _ => trivial
  | _, .unit, _ => trivial
  | _, .prod A B, h => ⟨Ty.Avoids.refsOn A h.1, Ty.Avoids.refsOn B h.2⟩
  | _, .nu B, h => Ty.Avoids.refsOn B h
  | _, .at _ A, h => ⟨h.1, Ty.Avoids.refsOn A h.2⟩
  | _, .dia A, h => Ty.Avoids.refsOn A h

/-- A type that does not mention `c` means the same wherever `c` is sent. -/
theorem SemTy.ofTy_upd {W : Type u} (c : Pos) (v : W) (ws : WRef → W) (A : Ty)
    (h : A.Avoids c) : SemTy.ofTy (RefMap.upd ws c v) A = SemTy.ofTy ws A := by
  conv => lhs; rw [← Ty.mapR_id 0 A]
  refine SemTy.ofTy_mapR _ (fun j r S hr => ?_) A (Ty.Avoids.refsOn A h)
  cases r with
  | free q => simp [RefMap.upd, hr]
  | bnd i => simp [RefMap.upd]

/-- `abst` is a mapped type. -/
theorem Ty.abst_mapR (c : Pos) : ∀ (j : ℕ) (A : Ty), A.abst j c = A.mapR (fun j => WRef.abst j c) j
  | _, .base => rfl
  | _, .unit => rfl
  | j, .prod A B => by simp only [Ty.abst, Ty.mapR, Ty.abst_mapR c j A, Ty.abst_mapR c j B]
  | j, .nu B => by simp only [Ty.abst, Ty.mapR, Ty.abst_mapR c (j + 1) B]
  | j, .at r A => by simp only [Ty.abst, Ty.mapR, Ty.abst_mapR c j A]
  | j, .dia A => by simp only [Ty.abst, Ty.mapR, Ty.abst_mapR c (j + 1) A]

/-- ⭐**A body closed over `c` means the body with `c` sent to the successor.** -/
theorem SemTy.ofTy_abst {W : Type u} (c : Pos) (v : W) (ws : WRef → W) (B : Ty) :
    SemTy.ofTy (RefMap.cons v ws) (B.abst 0 c) = SemTy.ofTy (RefMap.upd ws c v) B := by
  rw [Ty.abst_mapR]
  refine SemTy.ofTy_mapR _ (P := fun _ _ => True) (fun j r S _ => ?_) B (Ty.RefsOn.true 0 B)
  cases r with
  | free q =>
      by_cases e : q = c
      · subst e
        simp [WRef.abst, RefMap.cons, RefMap.upd]
      · simp [WRef.abst, RefMap.cons, RefMap.upd, e]
  | bnd i =>
      by_cases h₁ : j ≤ i
      · obtain ⟨m, rfl⟩ : ∃ m, i = j + m := ⟨i - j, by omega⟩
        simp [WRef.abst, RefMap.cons, RefMap.upd, show j + m + 1 - j = m + 1 by omega,
          show j ≤ j + m + 1 by omega]
      · simp [WRef.abst, h₁, show i < j by omega]

/-- A body closed over `c`, as a body: its opening at `v` sends `c` to `v`. -/
theorem SemTy.ofTyK_abst {W : Type u} (c : Pos) (v : W) (ws : WRef → W) (B : Ty) :
    (SemTy.ofTyK ws 1 (B.abst 0 c)).inst 0 v = SemTy.ofTy (RefMap.upd ws c v) B := by
  rw [SemTy.ofTyK_one_inst, SemTy.ofTy_abst]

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
        some ⟨o.1, .base, M.funcInterp f o.1 fun i => (h i).choose⟩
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
      M.nuVal o.1 (SemTy.ofTyK ws 1 (B.abst 0 c)) fun v =>
        eval g (RefMap.upd ws c v) o
  | .diaLam _ c B g, ws, o =>
      M.diaVal o.1 (SemTy.ofTyK ws 1 (B.abst 0 c))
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
    ∀ d : M.frame.Dom (ws x) (SemTy.ofTy ws A),
      ∃ e : M.frame.Dom (ws x) (SemTy.ofTy ws B), P.eval M ws ⟨_, _, d⟩ = some ⟨_, _, e⟩

end V14
