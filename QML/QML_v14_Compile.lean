import QML.QML_v14_Comb
import QML.QML_v14_SemEqH
import QML.QML_v14_SemFits
import QML.QML_v14_SubstFits

/-!
# QML v14 — compiling terms to combinators: closed models are full

`docs/v14-plan.md` §7.2g, option B.  Every term compiles to a **support** (addresses it reads,
each as an `@` object at the focus: `@` is transparent, so an object anywhere can be carried) and
a combinator on the support's values, typed and respecting the tree's arrows; in a closed model
(`Model.Closed`) the combinator has a value, so the term has one (`Model.Closed.full`).  As
V13's `QML_v13_Full`, with world parameters.

* A term's own `ν` compiles to `nuLam`: the body's support, read off the focus
  (`View.Body.exit`): an address of the body is one of the tree's, or one built from a `ν`-object
  of the focus applied at the new branch (and, under `◇`, from the opened content).
* For K only (`ModalSys.NoTreeAx`): the other axioms add arrows the body could read along, and
  their keeping operations belong to step 5 (`docs/v14-plan.md` §8).
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## K: arrows go up -/

/-- No axiom adds arrows to trees: only going up a branch is a move (K, KD). -/
def ModalSys.NoTreeAx : Prop :=
  ModalSys.T = false ∧ ModalSys.Four = false ∧ ModalSys.B = false ∧ ModalSys.Five = false

theorem Tree.Arrow.up_of (hK : ModalSys.NoTreeAx) {L : Tree} {p q : Pos} (h : L.Arrow p q) :
    ∃ b, q = b :: p := by
  induction h with
  | up _ _ => exact ⟨_, rfl⟩
  | refl hT _ => exact absurd (hK.1.symm.trans hT) Bool.false_ne_true
  | symm hB _ _ _ => exact absurd (hK.2.2.1.symm.trans hB) Bool.false_ne_true
  | trans h4 _ _ _ _ => exact absurd (hK.2.1.symm.trans h4) Bool.false_ne_true
  | eucl h5 _ _ _ _ _ => exact absurd (hK.2.2.2.symm.trans h5) Bool.false_ne_true

/-- ⭐**A body's arrows** (K): the tree's, and the one from the focus to the new branch. -/
theorem View.arrow_body (hK : ModalSys.NoTreeAx) (V : View) {L : Tree}
    (hL : ∀ q, L.Has q → V.tree.Has q ∨ q = V.c) {p q : Pos} (h : L.Arrow p q) :
    Comb.Arrows.upd V.tree.ArrowW V.c (.free V.focus) (.free p) (.free q) := by
  obtain ⟨b, rfl⟩ := Tree.Arrow.up_of hK h
  have hc : ¬ V.tree.Has V.c := V.not_has_bd V.focus
  rcases hL _ (Tree.Arrow.has h).2 with hq | hq
  · have hp : V.tree.Has p := by
      rcases hL _ (Tree.Arrow.has h).1 with hp | rfl
      · exact hp
      · exact absurd (V.good.boxes _ hq V.bd (List.mem_cons_of_mem _ List.mem_cons_self))
          (Nat.lt_irrefl _)
    refine Or.inl ⟨Tree.Arrow.up hp hq, fun e => hc ?_, fun e => hc ?_⟩
    · cases e; exact hp
    · cases e; exact hq
  · obtain ⟨rfl, rfl⟩ := List.cons.inj hq
    exact Or.inr ⟨rfl, rfl⟩

/-! ## Avoiding a position -/

theorem Ty.Supp.avoids {P : Pos → Prop} {Q : Root → Prop} {c : Pos} (hc : ¬ P c) (A : Ty) :
    ∀ {k : ℕ}, A.Supp P Q k → A.Avoids c := by
  induction A with
  | base => exact fun _ => trivial
  | unit => exact fun _ => trivial
  | prod A B iA iB => exact fun h => ⟨iA h.1, iB h.2⟩
  | nu B iB => exact fun h => iB h
  | «at» w A iA => exact fun h => ⟨fun e => by subst e; exact hc h.1, iA h.2⟩
  | dia A iA => exact fun h => iA h

/-- An address's world is a supported position. -/
theorem Addr.Supp.pos {P : Pos → Prop} {Q : Root → Prop} {k : ℕ} (hQ : ∀ r, Q r → P r.pos) :
    ∀ {a : Addr}, a.Supp P Q k → ∀ {p : Pos}, a.pos = .free p → P p
  | .root r, h, _, e => by cases e; exact hQ r h
  | .step _ .fst, h, _, e => Addr.Supp.pos hQ h.1 e
  | .step _ .snd, h, _, e => Addr.Supp.pos hQ h.1 e
  | .step _ (.app _), h, _, e => Addr.Supp.pos hQ h.1 e
  | .step _ (.at _), h, _, e => by
      change _ = _ at e
      subst e
      exact h.2
  | .step _ (.dia _), h, _, e => by
      change _ = _ at e
      subst e
      exact h.2

/-- A typed address's world is a position of the tree. -/
theorem Tree.Good.pos {L : Tree} {bd : ℕ} (hG : L.Good bd) {a : Addr} {A : Ty} (h : L.Ref a A)
    {p : Pos} (e : a.pos = .free p) : L.Has p :=
  Addr.Supp.pos (fun _ hr => Tree.HasRoot.has hr) (hG.ref h).1 e

/-! ## Objects -/

namespace Frame.Obj

variable {F : Frame.{u} σ}

theorem pair_mk {w : F.W} {S T : SemTy F.W} (x : F.Dom w S) (y : F.Dom w T) :
    Frame.Obj.pair (⟨w, S, x⟩ : F.Obj) ⟨w, T, y⟩ =
      some ⟨w, .prod S T, ((x, y) : F.Dom w S × F.Dom w T)⟩ := by
  simp only [Frame.Obj.pair, Frame.Obj.as_self, Option.map_some]

theorem pair_some {a b o : F.Obj} (h : Frame.Obj.pair a b = some o) :
    ∃ (w : F.W) (S T : SemTy F.W) (x : F.Dom w S) (y : F.Dom w T),
      a = ⟨w, S, x⟩ ∧ b = ⟨w, T, y⟩ ∧ o = ⟨w, .prod S T, ((x, y) : F.Dom w S × F.Dom w T)⟩ := by
  obtain ⟨w, S, x⟩ := a
  obtain ⟨w', T, y⟩ := b
  by_cases hw : w' = w
  · subst hw
    rw [pair_mk] at h
    cases h
    exact ⟨_, _, _, x, y, rfl, rfl, rfl⟩
  · exfalso
    simp [Frame.Obj.pair, Frame.Obj.as, hw] at h

theorem wrapAt_mk (v w : F.W) (S : SemTy F.W) (x : F.Dom w S) :
    Frame.Obj.wrapAt v (⟨w, S, x⟩ : F.Obj) = ⟨v, .at w S, (x : F.Dom v (.at w S))⟩ := rfl

end Frame.Obj

namespace Model

variable (M : Model.{u} σ)

theorem stepObj_wrapAt (ws : WRef → M.frame.W) (v : M.frame.W) (u : WRef) (o : M.frame.Obj) :
    M.stepObj ws (o.wrapAt v) (.at u) = some o := by
  obtain ⟨w, S, x⟩ := o
  rfl

theorem stepObj_at_mk (ws : WRef → M.frame.W) {w v : M.frame.W} {S : SemTy M.frame.W}
    (x : M.frame.Dom v S) (u : WRef) :
    M.stepObj ws ⟨w, .at v S, (x : M.frame.Dom w (.at v S))⟩ (.at u) = some ⟨v, S, x⟩ := rfl

theorem stepObj_fst_mk (ws : WRef → M.frame.W) {w : M.frame.W} {S T : SemTy M.frame.W}
    (x : M.frame.Dom w S) (y : M.frame.Dom w T) :
    M.stepObj ws ⟨w, .prod S T, ((x, y) : M.frame.Dom w S × M.frame.Dom w T)⟩ .fst =
      some ⟨w, S, x⟩ := rfl

theorem stepObj_snd_mk (ws : WRef → M.frame.W) {w : M.frame.W} {S T : SemTy M.frame.W}
    (x : M.frame.Dom w S) (y : M.frame.Dom w T) :
    M.stepObj ws ⟨w, .prod S T, ((x, y) : M.frame.Dom w S × M.frame.Dom w T)⟩ .snd =
      some ⟨w, T, y⟩ := rfl

end Model

/-- The references of the environment with a new branch sent to `v`. -/
theorem Env.wsem_push {M : Model.{u} σ} (η : Env M) {c : Pos} (hc : c ≠ []) (v : M.frame.W) :
    (η.push c v).wsem (η.push c v).ρ₀ = RefMap.upd (η.wsem η.ρ₀) c v := by
  rw [Env.ρ₀_push η hc v]
  funext r
  cases r with
  | free p =>
      by_cases e : p = c
      · subst e
        simp [Env.wsem, Env.push, RefMap.upd]
      · simp [Env.wsem, Env.push, RefMap.upd, e]
  | bnd i => simp [Env.wsem, RefMap.upd]

/-! ## Supports -/

/-- ⭐**A support**: the addresses a term reads, each with its world and type, carried to the
    focus as an `@` object. -/
inductive Supp : Type where
  | none
  | leaf (a : Addr) (p : Pos) (A : Ty)
  | node (S₁ S₂ : Supp)

/-- The type of a support's values: `@p A` for each address. -/
def Supp.ty : Supp → Ty
  | .none => .unit
  | .leaf _ p A => .at (.free p) A
  | .node S₁ S₂ => .prod S₁.ty S₂.ty

/-- Every address of the support has its world and type in the tree. -/
def Supp.Typed (L : Tree) : Supp → Prop
  | .none => True
  | .leaf a p A => a.pos = .free p ∧ L.Ref a A
  | .node S₁ S₂ => S₁.Typed L ∧ S₂.Typed L

theorem Supp.Typed.mono {L L' : Tree} (h : L.Le L') : ∀ {S : Supp}, S.Typed L → S.Typed L'
  | .none, _ => trivial
  | .leaf _ _ _, ⟨e, hr⟩ => ⟨e, h.ref hr⟩
  | .node _ _, ⟨h₁, h₂⟩ => ⟨Supp.Typed.mono h h₁, Supp.Typed.mono h h₂⟩

/-- A support typed in a tree avoids the positions outside it. -/
theorem Supp.Typed.avoids {L : Tree} {bd : ℕ} (hG : L.Good bd) {c : Pos} (hc : ¬ L.Has c) :
    ∀ {S : Supp}, S.Typed L → S.ty.Avoids c
  | .none, _ => trivial
  | .leaf _ _ _, ⟨e, hr⟩ =>
      ⟨fun e' => by cases e'; exact hc (hG.pos hr e), Ty.Supp.avoids hc _ (hG.ref hr).2⟩
  | .node _ _, ⟨h₁, h₂⟩ => ⟨Supp.Typed.avoids hG hc h₁, Supp.Typed.avoids hG hc h₂⟩

variable {M : Model.{u} σ}

/-- ⭐**The support's values**, carried to the world `w`. -/
noncomputable def Supp.val (η : Env M) (w : M.frame.W) : Supp → Option M.frame.Obj
  | .none => some ⟨w, .unit, PUnit.unit⟩
  | .leaf a _ _ => (η.get η.ρ₀ a).map (·.wrapAt w)
  | .node S₁ S₂ => (Supp.val η w S₁).bind fun a => (Supp.val η w S₂).bind fun b => a.pair b

/-- ⭐**A typed support has values** of its type in a fitting environment. -/
theorem Supp.val_some {η : Env M} {L : Tree} (hη : η.Fits L) (w : M.frame.W) :
    ∀ {S : Supp}, S.Typed L →
      ∃ d : M.frame.Dom w (SemTy.ofTy (η.wsem η.ρ₀) w S.ty), Supp.val η w S = some ⟨w, _, d⟩
  | .none, _ => ⟨PUnit.unit, rfl⟩
  | .leaf a p A, ⟨hp, hr⟩ => by
      obtain ⟨x, hx⟩ := hη.get a A hr
      have e : η.wsem η.ρ₀ a.pos = η.world p := by rw [hp]; rfl
      obtain ⟨d, hd⟩ := Frame.Obj.eq_of_eq (w := w)
        (S := .at (η.wsem η.ρ₀ a.pos) (η.sem (η.wsem η.ρ₀ a.pos) A))
        (S' := SemTy.ofTy (η.wsem η.ρ₀) w (.at (.free p) A))
        rfl (by change SemTy.at _ (η.semTy η.ρ₀ _ A) = _; rw [e, Env.semTy_ofTy]; rfl) x
      exact ⟨d, by simp only [Supp.val, hx, Option.map_some]; exact congrArg some hd⟩
  | .node S₁ S₂, ⟨h₁, h₂⟩ => by
      obtain ⟨x, hx⟩ := Supp.val_some hη w h₁
      obtain ⟨y, hy⟩ := Supp.val_some hη w h₂
      refine ⟨((x, y) : M.frame.Dom w _ × M.frame.Dom w _), ?_⟩
      simp only [Supp.val, hx, hy, Option.bind_some, Frame.Obj.pair_mk]
      rfl

/-- The values of a support of a tree, in environments agreeing on it. -/
theorem Supp.val_agree {η η' : Env M} {L : Tree} {bd : ℕ} (hG : L.Good bd) (ha : Env.Agree L η η')
    (w : M.frame.W) : ∀ {S : Supp}, S.Typed L → Supp.val η w S = Supp.val η' w S
  | .none, _ => rfl
  | .leaf _ _ _, ⟨_, hr⟩ => by simp only [Supp.val, ha.get (hG.ref hr).1]
  | .node _ _, ⟨h₁, h₂⟩ => by
      simp only [Supp.val, Supp.val_agree hG ha w h₁, Supp.val_agree hG ha w h₂]

/-! ## Carrying a support into `@t` -/

/-- ⭐**A support's values read at `t`**: each `@p` object as one of `@t @p`, then together. -/
def Supp.dist (t : WRef) : Supp → Comb σ
  | .none => .atUnit t
  | .leaf _ _ _ => .atRe t
  | .node S₁ S₂ =>
      .comp (.atPair t) (.pair (.comp (Supp.dist t S₁) .fst) (.comp (Supp.dist t S₂) .snd))

theorem Supp.dist_has (t : WRef) : ∀ S : Supp, (S.dist t : Comb σ).Has S.ty (.at t S.ty)
  | .none => .atUnit t _
  | .leaf _ p A => .atRe t (.free p) A
  | .node S₁ S₂ => .comp (.atPair t _ _)
      (.pair (.comp (Supp.dist_has t S₁) (.fst _ _)) (.comp (Supp.dist_has t S₂) (.snd _ _)))

theorem Supp.dist_ok (t : WRef) (Arr : WRef → WRef → Prop) (x : WRef) :
    ∀ S : Supp, (S.dist t : Comb σ).Ok Arr x
  | .none => trivial
  | .leaf _ _ _ => trivial
  | .node S₁ S₂ => ⟨trivial, ⟨Supp.dist_ok t Arr x S₁, trivial⟩, ⟨Supp.dist_ok t Arr x S₂, trivial⟩⟩

/-- ⭐**Carried into `@t`**, a support's values are its values at `t`'s world. -/
theorem Supp.dist_eval (η : Env M) (ws : WRef → M.frame.W) (t : WRef) (w : M.frame.W) :
    ∀ (S : Supp) {o o' : M.frame.Obj}, Supp.val η w S = some o → Supp.val η (ws t) S = some o' →
      (S.dist t : Comb σ).eval M ws o = some (o'.wrapAt w)
  | .none, _, _, h, h' => by
      simp only [Supp.val, Option.some.injEq] at h h'
      subst h h'
      rfl
  | .leaf a _ _, _, _, h, h' => by
      simp only [Supp.val] at h h'
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.mp h'
      obtain rfl : g = g' := Option.some.inj (hg.symm.trans hg')
      obtain ⟨_, _, _⟩ := g
      rfl
  | .node S₁ S₂, _, _, h, h' => by
      simp only [Supp.val] at h h'
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a', ha', h'⟩ := Option.bind_eq_some_iff.mp h'
      obtain ⟨b', hb', h'⟩ := Option.bind_eq_some_iff.mp h'
      have e₁ := Supp.dist_eval η ws t w S₁ ha ha'
      have e₂ := Supp.dist_eval η ws t w S₂ hb hb'
      obtain ⟨_, _, _, x, y, rfl, rfl, rfl⟩ := Frame.Obj.pair_some h
      obtain ⟨_, _, _, x', y', rfl, rfl, rfl⟩ := Frame.Obj.pair_some h'
      simp only [Supp.dist, Comb.eval, Model.stepObj_fst_mk, Model.stepObj_snd_mk,
        Option.bind_some, e₁, e₂, Frame.Obj.wrapAt_mk, Frame.Obj.pair_mk, Model.stepObj_at_mk,
        Option.map_some]

/-! ## A body's support, read off the focus -/

/-- An address's world is a position (no bound index outside every binder). -/
theorem Addr.Supp.pos_free {P : Pos → Prop} {Q : Root → Prop} :
    ∀ {a : Addr}, a.Supp P Q 0 → ∃ q, a.pos = .free q
  | .root r, _ => ⟨r.pos, rfl⟩
  | .step _ .fst, h => let ⟨q, e⟩ := Addr.Supp.pos_free h.1; ⟨q, e⟩
  | .step _ .snd, h => let ⟨q, e⟩ := Addr.Supp.pos_free h.1; ⟨q, e⟩
  | .step _ (.app _), h => let ⟨q, e⟩ := Addr.Supp.pos_free h.1; ⟨q, e⟩
  | .step _ (.at (.free q)), _ => ⟨q, rfl⟩
  | .step _ (.at (.bnd _)), h => absurd h.2 (Nat.not_lt_zero _)
  | .step _ (.dia (.free q)), _ => ⟨q, rfl⟩
  | .step _ (.dia (.bnd _)), h => absurd h.2 (Nat.not_lt_zero _)

theorem Frame.Obj.wrapAt_fst {F : Frame.{u} σ} (v : F.W) (o : F.Obj) : (o.wrapAt v).1 = v := rfl

/-- ⭐**The body of a term's own branch**: the tree `L` adds the new branch `V.c`, with nothing in
    it but the contents `O`, of type `X`, read at `h`. -/
structure View.Body (V : View) (L : Tree) (bd : ℕ) (h : WRef) (O : Addr → Prop) (X : V14.Ty) :
    Prop where
  good : L.Good bd
  le : V.tree.Le L
  has : ∀ q, L.Has q → V.tree.Has q ∨ q = V.c
  entry : ∀ r T, L.entry r = some T → V.tree.entry r = some T
  opened : ∀ y, L.Opened y → V.tree.Opened y ∨ O y
  cont : ∀ y A, O y → L.Ref y A → A = X ∧ y.pos = h

/-- What a body's address reads, from the support at the focus and the content. -/
def View.Exits (V : View) (h : WRef) (O : Addr → Prop) (X : V14.Ty) (a : Addr) (p : Pos)
    (A : V14.Ty) (S : Supp) (H : Comb σ) : Prop :=
  S.Typed V.tree ∧ H.Has (.prod (.at (.free V.focus) S.ty) X) (.at (.free p) A) ∧
    H.Ok (Comb.Arrows.upd V.tree.ArrowW V.c (.free V.focus)) h ∧
    ∀ (M : Model.{u} σ) (η : Env M) (o : M.frame.Obj), Supp.val η (η.world V.focus) S = some o →
      ∀ (v : M.frame.W) (z : M.frame.Obj),
        (∀ y, O y → (η.push V.c v).get (η.push V.c v).ρ₀ y = some z) →
          Supp.val (η.push V.c v) z.1 (.leaf a p A) =
            (Frame.Obj.pair (o.wrapAt z.1) z).bind (H.eval M (RefMap.upd (η.wsem η.ρ₀) V.c v))

theorem Comb.eval_comp_bind (M : Model.{u} σ) (g h : Comb σ) (ws : WRef → M.frame.W)
    (x : Option M.frame.Obj) :
    x.bind ((Comb.comp g h).eval M ws) = (x.bind (h.eval M ws)).bind (g.eval M ws) := by
  cases x <;> rfl

/-- An address of the tree is read from the support. -/
theorem View.exits_old (V : View) {h : WRef} {O : Addr → Prop} {X : V14.Ty} {a : Addr} {p : Pos}
    {A : V14.Ty} (e : a.pos = .free p) (hold : V.tree.Ref a A) :
    View.Exits.{u} (σ := σ) V h O X a p A (.leaf a p A) (.comp .atJoin .fst) := by
  refine ⟨⟨e, hold⟩, .comp (.atJoin _ _ _) (.fst _ _), ⟨trivial, trivial⟩,
    fun M η o ho v z _ => ?_⟩
  simp only [Supp.val] at ho ⊢
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp ho
  rw [← (Env.Agree.push_self η (V.not_has_bd V.focus) v).get (V.good.ref hold).1, hg]
  obtain ⟨gw, gS, gd⟩ := g
  obtain ⟨zw, zS, zd⟩ := z
  simp only [Option.map_some, Frame.Obj.wrapAt_mk, Frame.Obj.pair_mk, Comb.eval,
    Model.stepObj_fst_mk, Option.bind_some]

/-- One step inside `@p`, from a body's address read from the support. -/
theorem View.exit_step {M : Model.{u} σ} (η : Env M) {c : Pos} (hc : c ≠ []) (v : M.frame.W)
    (u : Addr) (s : Step) (w : M.frame.W) (p : WRef) (C : Comb σ)
    (hC : ∀ g, C.eval M (RefMap.upd (η.wsem η.ρ₀) c v) g =
      M.stepObj (RefMap.upd (η.wsem η.ρ₀) c v) g s) :
    ((η.push c v).get (η.push c v).ρ₀ (.step u s)).map (·.wrapAt w) =
      (((η.push c v).get (η.push c v).ρ₀ u).map (·.wrapAt w)).bind
        ((Comb.atMap p C).eval M (RefMap.upd (η.wsem η.ρ₀) c v)) := by
  change (((η.push c v).get _ u).bind (M.stepObj ((η.push c v).wsem (η.push c v).ρ₀) · s)).map _
    = _
  rw [Env.wsem_push η hc]
  cases (η.push c v).get (η.push c v).ρ₀ u with
  | none => rfl
  | some g =>
      simp only [Option.bind_some, Option.map_some, Comb.eval, Model.stepObj_wrapAt, hC,
        Frame.Obj.wrapAt_fst]

/-- ⭐**Where a body's address comes from**: an address of the tree, a `ν`-object's value at the
    new branch, steps that follow, or the opened content. -/
theorem View.Body.exit (hK : ModalSys.NoTreeAx) {V : View} {L : Tree} {bd : ℕ} {h : WRef}
    {O : Addr → Prop} {X : V14.Ty} (hB : V.Body L bd h O X) :
    ∀ (a : Addr) (p : Pos) (A : V14.Ty), a.pos = .free p → L.Ref a A →
      ∃ (S : Supp) (H : Comb σ), View.Exits.{u} V h O X a p A S H
  | .root r, p, A, e, hr => ⟨_, _, V.exits_old e (hB.entry r A hr)⟩
  | .step u .fst, p, A, e, hr => by
      by_cases hold : V.tree.Ref (.step u .fst) A
      · exact ⟨_, _, V.exits_old e hold⟩
      obtain ⟨B, hu⟩ := hr
      obtain ⟨S, H, hS, hH, hok, hv⟩ := hB.exit hK u p (.prod A B) e hu
      refine ⟨S, .comp (.atMap (.free p) .fst) H, hS, .comp (.atMap _ (.fst _ _)) hH,
        ⟨trivial, hok⟩, fun M η o ho v z hz => ?_⟩
      have := hv M η o ho v z hz
      simp only [Supp.val] at this ⊢
      rw [Comb.eval_comp_bind, ← this]
      exact View.exit_step η (List.cons_ne_nil _ _) v u .fst _ _ _ fun _ => rfl
  | .step u .snd, p, A, e, hr => by
      by_cases hold : V.tree.Ref (.step u .snd) A
      · exact ⟨_, _, V.exits_old e hold⟩
      obtain ⟨B, hu⟩ := hr
      obtain ⟨S, H, hS, hH, hok, hv⟩ := hB.exit hK u p (.prod B A) e hu
      refine ⟨S, .comp (.atMap (.free p) .snd) H, hS, .comp (.atMap _ (.snd _ _)) hH,
        ⟨trivial, hok⟩, fun M η o ho v z hz => ?_⟩
      have := hv M η o ho v z hz
      simp only [Supp.val] at this ⊢
      rw [Comb.eval_comp_bind, ← this]
      exact View.exit_step η (List.cons_ne_nil _ _) v u .snd _ _ _ fun _ => rfl
  | .step u (.app (.free l)), p, A, e, hr => by
      by_cases hold : V.tree.Ref (.step u (.app (.free l))) A
      · exact ⟨_, _, V.exits_old e hold⟩
      obtain ⟨B, hu, ha, hA⟩ := hr
      obtain ⟨S, H, hS, hH, hok, hv⟩ := hB.exit hK u p (.nu B) e hu
      have ha' : L.Arrow p l := by
        change L.ArrowW u.pos _ at ha
        rw [show u.pos = .free p from e] at ha
        exact ha
      refine ⟨S, .comp (.atMap (.free p) (.app (.free l))) H, hS, ?_,
        ⟨View.arrow_body hK V hB.has ha', hok⟩, fun M η o ho v z hz => ?_⟩
      · rw [hA, ← Ty.instW_free]
        exact .comp (.atMap _ (.app _ _)) hH
      have := hv M η o ho v z hz
      simp only [Supp.val] at this ⊢
      rw [Comb.eval_comp_bind, ← this]
      exact View.exit_step η (List.cons_ne_nil _ _) v u _ _ _ _ fun _ => rfl
  | .step _ (.app (.bnd _)), _, _, _, hr => hr.elim
  | .step u (.at w'), p, A, e, hr => by
      by_cases hold : V.tree.Ref (.step u (.at w')) A
      · exact ⟨_, _, V.exits_old e hold⟩
      change w' = _ at e
      subst e
      obtain ⟨q, hq⟩ := Addr.Supp.pos_free (hB.good.ref (v := u) hr).1
      obtain ⟨S, H, hS, hH, hok, hv⟩ := hB.exit hK u q _ hq hr
      refine ⟨S, .comp .atJoin H, hS, .comp (.atJoin _ _ _) hH, ⟨trivial, hok⟩,
        fun M η o ho v z hz => ?_⟩
      have := hv M η o ho v z hz
      simp only [Supp.val] at this ⊢
      rw [Comb.eval_comp_bind, ← this]
      change (((η.push V.c v).get _ u).bind
        (M.stepObj ((η.push V.c v).wsem (η.push V.c v).ρ₀) · _)).map _ = _
      cases (η.push V.c v).get (η.push V.c v).ρ₀ u with
      | none => rfl
      | some g =>
          obtain ⟨gw, gS, gd⟩ := g
          cases gS <;> rfl
  | .step u (.dia (.free l)), p, A, e, hr => by
      by_cases hold : V.tree.Ref (.step u (.dia (.free l))) A
      · exact ⟨_, _, V.exits_old e hold⟩
      have hr' := hr
      obtain ⟨A₀, hu, ha, hA, ho⟩ := hr
      rcases hB.opened _ ho with ho' | hO
      · exfalso
        apply hold
        obtain ⟨X', hX'⟩ := V.good.wit ho'
        have hr'' := hX'.ref ho'
        rw [Tree.Ref.unique hr' (hB.le.ref hr'')]
        exact hr''
      obtain ⟨hAX, hpos⟩ := hB.cont _ A hO hr'
      refine ⟨.none, .comp (.atIn (.free p)) .snd, trivial, ?_, ⟨e.symm.trans hpos, trivial⟩,
        fun M η o _ v z hz => ?_⟩
      · rw [hAX]
        exact .comp (.atIn _ _) (.snd _ _)
      simp only [Supp.val, hz _ hO, Option.map_some]
      obtain ⟨zw, zS, zd⟩ := z
      obtain ⟨ow, oS, od⟩ := o
      simp only [Frame.Obj.wrapAt_mk, Frame.Obj.pair_mk, Comb.eval, Option.bind_some,
        Model.stepObj_snd_mk]
  | .step _ (.dia (.bnd _)), _, _, _, hr => hr.elim

/-- What a body's support reads, from the support at the focus and the content. -/
def View.ExitsS (V : View) (h : WRef) (O : Addr → Prop) (X : V14.Ty) (S' S : Supp)
    (H : Comb σ) : Prop :=
  S.Typed V.tree ∧ H.Has (.prod (.at (.free V.focus) S.ty) X) S'.ty ∧
    H.Ok (Comb.Arrows.upd V.tree.ArrowW V.c (.free V.focus)) h ∧
    ∀ (M : Model.{u} σ) (η : Env M) (o : M.frame.Obj), Supp.val η (η.world V.focus) S = some o →
      ∀ (v : M.frame.W) (z : M.frame.Obj),
        (∀ y, O y → (η.push V.c v).get (η.push V.c v).ρ₀ y = some z) →
          Supp.val (η.push V.c v) z.1 S' =
            (Frame.Obj.pair (o.wrapAt z.1) z).bind (H.eval M (RefMap.upd (η.wsem η.ρ₀) V.c v))

/-- ⭐**A body's support, read off the focus**: from a support of the tree, and the content. -/
theorem View.Body.supp (hK : ModalSys.NoTreeAx) {V : View} {L : Tree} {bd : ℕ} {h : WRef}
    {O : Addr → Prop} {X : V14.Ty} (hB : V.Body L bd h O X) :
    ∀ S' : Supp, S'.Typed L → ∃ (S : Supp) (H : Comb σ), View.ExitsS.{u} V h O X S' S H
  | .none, _ => ⟨.none, .unit, trivial, .unit _, trivial, fun M η o _ v z _ => by
      obtain ⟨zw, zS, zd⟩ := z
      obtain ⟨ow, oS, od⟩ := o
      simp only [Supp.val, Frame.Obj.wrapAt_mk, Frame.Obj.pair_mk, Option.bind_some,
        Comb.eval]⟩
  | .leaf a p A, ⟨e, hr⟩ => hB.exit hK a p A e hr
  | .node S₁ S₂, ⟨h₁, h₂⟩ => by
      obtain ⟨T₁, H₁, hT₁, hH₁, hok₁, v₁⟩ := hB.supp hK S₁ h₁
      obtain ⟨T₂, H₂, hT₂, hH₂, hok₂, v₂⟩ := hB.supp hK S₂ h₂
      refine ⟨.node T₁ T₂,
        .pair (.comp H₁ (.pair (.comp (.atMap (.free V.focus) .fst) .fst) .snd))
          (.comp H₂ (.pair (.comp (.atMap (.free V.focus) .snd) .fst) .snd)),
        ⟨hT₁, hT₂⟩,
        .pair (.comp hH₁ (.pair (.comp (.atMap _ (.fst _ _)) (.fst _ _)) (.snd _ _)))
          (.comp hH₂ (.pair (.comp (.atMap _ (.snd _ _)) (.fst _ _)) (.snd _ _))),
        ⟨⟨hok₁, ⟨trivial, trivial⟩, trivial⟩, ⟨hok₂, ⟨trivial, trivial⟩, trivial⟩⟩,
        fun M η o ho v z hz => ?_⟩
      simp only [Supp.val] at ho
      obtain ⟨o₁, ho₁, ho'⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨o₂, ho₂, ho''⟩ := Option.bind_eq_some_iff.mp ho'
      obtain ⟨w, U₁, U₂, x, y, rfl, rfl, rfl⟩ := Frame.Obj.pair_some ho''
      have e₁ := v₁ M η _ ho₁ v z hz
      have e₂ := v₂ M η _ ho₂ v z hz
      obtain ⟨zw, zS, zd⟩ := z
      simp only [Frame.Obj.wrapAt_mk, Frame.Obj.pair_mk, Option.bind_some] at e₁ e₂ ⊢
      simp only [Supp.val, e₁, e₂, Comb.eval, Model.stepObj_fst_mk, Model.stepObj_snd_mk,
        Model.stepObj_at_mk, Option.bind_some, Option.map_some, Frame.Obj.wrapAt_mk,
        Frame.Obj.pair_mk]

/-! ## Compiling terms -/

theorem Supp.val_world {η : Env M} {w : M.frame.W} :
    ∀ {S : Supp} {o : M.frame.Obj}, Supp.val η w S = some o → o.1 = w
  | .none, _, h => by cases h; rfl
  | .leaf _ _ _, _, h => by
      obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
  | .node _ _, _, h => by
      obtain ⟨a, ha, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b, -, h''⟩ := Option.bind_eq_some_iff.mp h'
      obtain ⟨_, _, _, _, _, e, -, ho⟩ := Frame.Obj.pair_some h''
      have := Supp.val_world ha
      rw [e] at this
      rw [ho]
      exact this

/-- In an environment with a new branch, the bound worlds outside every type are the old ones. -/
theorem Env.get_ρ₀_push (η : Env M) {c : Pos} (hc : c ≠ []) (v : M.frame.W) (a : Addr) :
    (η.push c v).get η.ρ₀ a = (η.push c v).get (η.push c v).ρ₀ a := by
  rw [Env.ρ₀_push η hc v]

theorem Model.stepObj_dia_world (M : Model.{u} σ) (ws : WRef → M.frame.W) {o z : M.frame.Obj}
    {u : WRef} (h : M.stepObj ws o (.dia u) = some z) : z.1 = ws u := by
  obtain ⟨w, S, x⟩ := o
  cases S with
  | dia w' G =>
      by_cases hh : M.ext (x : M.frame.Pos w' G) (ws u)
      · rw [Model.stepObj_dia ws x u hh] at h
        cases h
        rfl
      · rw [Model.stepObj_dia_neg ws x u hh] at h
        cases h
  | _ => cases h

/-- The tree's arrows hold in a fitting environment. -/
theorem Env.Fits.arrowW {η : Env M} {L : Tree} (hη : η.Fits L) :
    ∀ a b, L.ArrowW a b → M.frame.R (η.wsem η.ρ₀ a) (η.wsem η.ρ₀ b)
  | .free _, .free _, h => hη.arrow h
  | .free _, .bnd _, h => h.elim
  | .bnd _, _, h => h.elim

/-- A well-formed type's spine is well formed along the tree's arrows. -/
theorem Tree.WfTy.spine {L : Tree} {p : Pos} {T : V14.Ty} (h : L.WfTy p T)
    {Arr : WRef → WRef → Prop} (hA : ∀ a b, L.ArrowW a b → Arr a b) : T.Spine Arr (.free p) := by
  induction h with
  | prod _ _ i₁ i₂ => exact ⟨i₁ hA, i₂ hA⟩
  | «at» ha _ ih => exact ⟨hA _ _ ha, ih hA⟩
  | base => trivial
  | unit => trivial
  | nu _ _ => trivial
  | dia _ _ => trivial

/-- A body's moves, read with the new branch. -/
theorem View.arrowW_body (hK : ModalSys.NoTreeAx) (V : View) {L : Tree}
    (hL : ∀ q, L.Has q → V.tree.Has q ∨ q = V.c) :
    ∀ a b, L.ArrowW a b → Comb.Arrows.upd V.tree.ArrowW V.c (.free V.focus) a b
  | .free _, .free _, h => View.arrow_body hK V hL h
  | .free _, .bnd _, h => h.elim
  | .bnd _, _, h => h.elim

/-- ⭐**A term's own `ν`'s body.** -/
theorem View.body_child (V : View) :
    V.Body V.child.tree (V.bd + 1) (.free V.focus) (fun _ => False) .unit where
  good := V.child.good
  le := V.tree_child
  has := fun _ hq => (Tree.has_add hq).symm
  entry := fun _ _ h => Tree.entry_add h
  opened := fun _ h => Or.inl (Tree.opened_add h)
  cont := fun _ _ h _ => h.elim

/-- ⭐**A possible object's body**, its content opened. -/
theorem View.body_dia (V : View) {x : Addr} {X : V14.Ty} (hX : V.Ty x (.dia X))
    (hx : ∃ X, V.Ty x (.dia X)) :
    V.Body (V.child.tree.openW (V.contC x)) (V.bd + 1) (.free V.c) (· = V.contC x)
      (X.inst 0 V.c) where
  good := (V.diaBody x hx).good
  le := V.tree_child.trans (Tree.le_openW _ _)
  has := fun _ hq => (Tree.has_add (Tree.has_openW hq)).symm
  entry := fun r T h => Tree.entry_add (by rwa [Tree.entry_openW] at h)
  opened := fun _ h => (Tree.opened_openW h).imp Tree.opened_add id
  cont := fun y A hy hA => by
    subst hy
    refine ⟨Tree.Ref.unique hA (((Tree.le_openW _ _).wit (View.wit_contC hX)).ref
      (Tree.opened_openW_self V.child_has_c rfl)), rfl⟩

theorem View.focus_ne_c (V : View) : (WRef.free V.focus) ≠ .free V.c := fun e => by
  injection e with e
  exact List.cons_ne_self _ _ e.symm

open Classical in
mutual
  /-- Function applications compile: a support, and the combinator of the remaining arguments. -/
  theorem Func.compiles (hK : ModalSys.NoTreeAx) (M : Model.{u} σ) (hM : M.Closed) :
      ∀ {V : View} {n : ℕ} (g : Func σ V n), ∃ (S : Supp)
        (Φ : Comb σ → (Fin n → Comb σ) → Comb σ), S.Typed V.tree ∧
        (∀ B k args, Comb.Has k B S.ty → (∀ i, Comb.Has (args i) B .base) →
          Comb.Has (Φ k args) B .base) ∧
        (∀ k args, Comb.Ok k V.tree.ArrowW (.free V.focus) →
          (∀ i, Comb.Ok (args i) V.tree.ArrowW (.free V.focus)) →
          Comb.Ok (Φ k args) V.tree.ArrowW (.free V.focus)) ∧
        ∀ (η : Env M), η.Fits V.tree → ∀ o, Supp.val η (η.world V.focus) S = some o →
          ∃ F : (Fin n → M.frame.D (η.world V.focus)) → M.frame.D (η.world V.focus),
            Func.interp η g = some ⟨_, F⟩ ∧
            ∀ (k : Comb σ) (args : Fin n → Comb σ) (o' : M.frame.Obj)
              (d : Fin n → M.frame.D (η.world V.focus)),
              k.eval M (η.wsem η.ρ₀) o' = some o →
              (∀ i, (args i).eval M (η.wsem η.ρ₀) o' = some ⟨_, .base, d i⟩) →
              o'.1 = η.world V.focus →
              (Φ k args).eval M (η.wsem η.ρ₀) o' = some ⟨_, .base, F d⟩
    | V, _, .F f => by
        refine ⟨.none, fun _ args => .func f.1 fun i => args (Fin.cast f.2 i), trivial,
          fun _ _ _ _ ha => .func _ fun i => ha _, fun _ _ _ ha i => ha _,
          fun η _ _ _ => ⟨_, rfl, fun k args o' d _ hd hw => ?_⟩⟩
        obtain ⟨w', S', x'⟩ := o'
        change w' = _ at hw
        subst hw
        have hc : ∀ i, ∃ d', ((args (Fin.cast f.2 i)).eval M (η.wsem η.ρ₀)
            ⟨_, S', x'⟩).bind (Frame.Obj.as _ .base) = some d' :=
          fun i => ⟨d (Fin.cast f.2 i), by rw [hd]; exact Frame.Obj.as_self _⟩
        simp only [Comb.eval, dif_pos hc]
        congr 4
        funext i
        refine Option.some.inj ((hc i).choose_spec.symm.trans ?_)
        rw [hd]
        exact Frame.Obj.as_self _
    | V, _, .eval g t => by
        obtain ⟨S₁, Φ, h₁, hΦ, oΦ, e₁⟩ := Func.compiles hK M hM g
        obtain ⟨S₂, G, h₂, hG, oG, e₂⟩ := Term.compiles hK M hM t
        refine ⟨.node S₁ S₂,
          fun k args => Φ (.comp .fst k) (Fin.cons (.comp G (.comp .snd k)) args), ⟨h₁, h₂⟩,
          fun B k args hk ha => hΦ B _ _ (.comp (.fst _ _) hk) fun i => ?_,
          fun k args hk ha => oΦ _ _ ⟨trivial, hk⟩ fun i => ?_,
          fun η hη o ho => ?_⟩
        · refine Fin.cases ?_ (fun j => ?_) i
          · exact .comp hG (.comp (.snd _ _) hk)
          · exact ha j
        · refine Fin.cases ?_ (fun j => ?_) i
          · exact ⟨oG, trivial, hk⟩
          · exact ha j
        simp only [Supp.val] at ho
        obtain ⟨o₁, ho₁, ho'⟩ := Option.bind_eq_some_iff.mp ho
        obtain ⟨o₂, ho₂, ho''⟩ := Option.bind_eq_some_iff.mp ho'
        obtain ⟨w, U₁, U₂, x, y, rfl, rfl, rfl⟩ := Frame.Obj.pair_some ho''
        obtain ⟨F, hF, hev⟩ := e₁ η hη _ ho₁
        obtain ⟨d₂, hd₂⟩ := Supp.val_some hη (η.world V.focus) h₂
        obtain ⟨d₀, hd₀⟩ := hM G S₂.ty .base V.tree.ArrowW (.free V.focus) (η.wsem η.ρ₀) hG oG
          hη.arrowW d₂
        have ht : Term.interp η t =
            some ⟨η.world V.focus, .base, (d₀ : M.frame.D (η.world V.focus))⟩ := by
          rw [e₂ η hη _ hd₂]
          exact hd₀
        have hw : w = η.world V.focus := Supp.val_world ho₁
        subst hw
        have hy : (⟨η.world V.focus, U₂, y⟩ : M.frame.Obj) = ⟨η.world V.focus, _, d₂⟩ :=
          Option.some.inj (ho₂.symm.trans hd₂)
        refine ⟨fun args => F (Fin.cons d₀ args), ?_, fun k args o' d hk hd hw => ?_⟩
        · simp only [Func.interp, hF, ht, Option.bind_some, Frame.Obj.as_self, Option.map_some]
        · refine hev _ _ o' (Fin.cons d₀ d) ?_ (fun i => ?_) hw
          · simp only [Comb.eval, hk, Option.bind_some]
            rfl
          · refine Fin.cases ?_ (fun j => ?_) i
            · simp only [Fin.cons_zero, Comb.eval, hk, Option.bind_some, Model.stepObj_snd_mk]
              rw [hy]
              exact hd₀
            · simp only [Fin.cons_succ]
              exact hd j

  /-- ⭐**Every term compiles** (K): a support at the focus and a typed combinator respecting the
      tree's arrows, whose value on the support's values is the term's. -/
  theorem Term.compiles (hK : ModalSys.NoTreeAx) (M : Model.{u} σ) (hM : M.Closed) :
      ∀ {V : View} {T : V14.Ty} (t : Term σ V T), ∃ (S : Supp) (G : Comb σ),
        S.Typed V.tree ∧ G.Has S.ty T ∧ G.Ok V.tree.ArrowW (.free V.focus) ∧
        ∀ (η : Env M), η.Fits V.tree → ∀ o, Supp.val η (η.world V.focus) S = some o →
          Term.interp η t = G.eval M (η.wsem η.ρ₀) o
    | V, _, .var v hv => by
        refine ⟨.leaf v V.focus .base, .atOut (.free V.focus), hv, .atOut _ _, rfl,
          fun η _ o ho => ?_⟩
        simp only [Supp.val] at ho
        obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp ho
        simp only [Term.interp, hg, Comb.eval, Model.stepObj_wrapAt]
    | V, _, .func f => by
        obtain ⟨S, Φ, hS, hΦ, oΦ, e⟩ := Func.compiles hK M hM f
        refine ⟨S, Φ .id Fin.elim0, hS, hΦ _ _ _ (.id _) (fun i => i.elim0),
          oΦ _ _ trivial (fun i => i.elim0), fun η hη o ho => ?_⟩
        obtain ⟨F, hF, hev⟩ := e η hη o ho
        simp only [Term.interp, hF, Option.map_some]
        rw [hev .id Fin.elim0 o Fin.elim0 rfl (fun i => i.elim0) (Supp.val_world ho)]
    | V, _, .unit => ⟨.none, .unit, trivial, .unit _, trivial, fun η _ o ho => by
        simp only [Supp.val, Option.some.injEq] at ho
        subst ho
        rfl⟩
    | V, _, .pair s t => by
        obtain ⟨S₁, G₁, h₁, hG₁, o₁, e₁⟩ := Term.compiles hK M hM s
        obtain ⟨S₂, G₂, h₂, hG₂, o₂, e₂⟩ := Term.compiles hK M hM t
        refine ⟨.node S₁ S₂, .pair (.comp G₁ .fst) (.comp G₂ .snd), ⟨h₁, h₂⟩,
          .pair (.comp hG₁ (.fst _ _)) (.comp hG₂ (.snd _ _)), ⟨⟨o₁, trivial⟩, ⟨o₂, trivial⟩⟩,
          fun η hη o ho => ?_⟩
        simp only [Supp.val] at ho
        obtain ⟨a, ha, ho'⟩ := Option.bind_eq_some_iff.mp ho
        obtain ⟨b, hb, ho''⟩ := Option.bind_eq_some_iff.mp ho'
        obtain ⟨w, U₁, U₂, x, y, rfl, rfl, rfl⟩ := Frame.Obj.pair_some ho''
        simp only [Term.interp, e₁ η hη _ ha, e₂ η hη _ hb, Comb.eval, Model.stepObj_fst_mk,
          Model.stepObj_snd_mk, Option.bind_some]
    | V, _, .nutm (B := B) t => by
        obtain ⟨S', G', hS', hG', ok', e'⟩ := Term.compiles hK M hM t
        obtain ⟨S, H, hS, hH, okH, hv⟩ := V.body_child.supp hK S' hS'
        refine ⟨S, .nuLam V.c B (.comp G' (.comp H (.pair (.atIn (.free V.focus)) .unit))), hS,
          .nuLam (.comp hG' (.comp hH (.pair (.atIn _ _) (.unit _))))
            (hS.avoids V.good (V.not_has_bd _)),
          ⟨V.focus_ne_c, (Term.wfTy t).spine (View.arrowW_body hK V V.body_child.has),
            Comb.Ok.mono G' (View.arrowW_body hK V V.body_child.has) ok', okH, rfl, trivial⟩,
          fun η hη o ho => ?_⟩
        have hw : o.1 = η.world V.focus := Supp.val_world ho
        change M.nuVal _ _ _ = M.nuVal o.1 _ _
        rw [hw]
        have hG : (fun v => η.semTy (Bnd.cons v η.ρ₀) (η.world V.focus) (B.abst 0 V.c)) =
            fun v => SemTy.ofTy (RefMap.cons v (η.wsem η.ρ₀)) (η.world V.focus) (B.abst 0 V.c) :=
          funext fun v => by rw [Env.semTy_ofTy, Env.wsem_cons]
        rw [hG]
        refine Model.nuVal_congr fun v hv' => ?_
        have hη' : (η.push V.c v).Fits V.child.tree := hη.push V.good V.here true hv'
        have hwf : (η.push V.c v).world V.focus = η.world V.focus :=
          if_neg fun e => V.focus_ne_c (congrArg WRef.free e)
        obtain ⟨d', hd'⟩ := Supp.val_some hη' ((η.push V.c v).world V.focus) hS'
        generalize (⟨_, _, d'⟩ : M.frame.Obj) = o' at hd'
        rw [e' _ hη' _ hd', Env.wsem_push η (List.cons_ne_nil _ _)]
        have hz := hv M η o ho v ⟨η.world V.focus, .unit, PUnit.unit⟩ fun _ h => h.elim
        rw [hwf] at hd'
        change Supp.val _ (η.world V.focus) S' = _ at hz
        rw [hd'] at hz
        obtain ⟨ow, oS, od⟩ := o
        change ow = _ at hw
        subst hw
        simp only [Comb.eval, Option.bind_some, Frame.Obj.wrapAt_mk, Frame.Obj.pair_mk] at hz ⊢
        rw [← hz, Option.bind_some]
    | V, _, .atm t ha u => by
        obtain ⟨S, G, hS, hG, ok, e⟩ := Term.compiles hK M hM u
        refine ⟨S, .comp (.atMap (.free t) G) (S.dist (.free t)), hS,
          .comp (.atMap _ hG) (S.dist_has _), ⟨ok, S.dist_ok _ _ _⟩, fun η hη o ho => ?_⟩
        obtain ⟨d, hd⟩ := Supp.val_some hη (η.world t) hS
        have hu := e η hη _ hd
        simp only [Comb.eval, Supp.dist_eval η (η.wsem η.ρ₀) (.free t) _ S ho hd, Option.bind_some,
          Model.stepObj_wrapAt]
        change (Term.interp η u).map _ = _
        rw [hu]
        rfl
    | V, _, .diatm (A := A) x hx hA u => by
        obtain ⟨X, hX⟩ := id hx
        obtain ⟨S', G', hS', hG', ok', e'⟩ := Term.compiles hK M hM u
        have hB := V.body_dia hX hx
        obtain ⟨S, H, hS, hH, okH, hv⟩ := hB.supp hK S' hS'
        have hXa : X.Avoids V.c := Ty.Supp.avoids (V.not_has_bd V.focus) (.dia X)
          (V.good.ref hX.2).2
        refine ⟨.node S (.leaf x V.focus (.dia X)),
          .comp (.diaLam (.free V.focus) V.c A (.comp G' H))
            (.pair .fst (.comp (.atOut (.free V.focus)) .snd)),
          ⟨hS, hX⟩,
          .comp (.diaLam (by rw [Ty.instW_free]; exact .comp hG' hH)
            (hS.avoids V.good (V.not_has_bd _)) hXa)
            (.pair (.fst _ _) (.comp (.atOut _ _) (.snd _ _))),
          ⟨⟨rfl, V.focus_ne_c, (Term.wfTy u).spine (View.arrowW_body hK V hB.has),
            Comb.Ok.mono G' (View.arrowW_body hK V hB.has) ok', okH⟩,
            trivial, rfl, trivial⟩,
          fun η hη o ho => ?_⟩
        simp only [Supp.val] at ho
        obtain ⟨oS, hoS, ho'⟩ := Option.bind_eq_some_iff.mp ho
        obtain ⟨ox, hox, ho''⟩ := Option.bind_eq_some_iff.mp ho'
        obtain ⟨gx, hgx, rfl⟩ := Option.map_eq_some_iff.mp hox
        obtain ⟨w, U₁, U₂, eS, ex, rfl, hxw, rfl⟩ := Frame.Obj.pair_some ho''
        have hw : w = η.world V.focus := Supp.val_world hoS
        subst hw
        obtain ⟨q, hq⟩ := hη.get x _ hX.2
        have hp := hX.1
        revert q hq
        rw [hp]
        intro q hq
        obtain rfl : gx = _ := Option.some.inj (hgx.symm.trans hq)
        have hq2 : η.get η.ρ₀ x = some ⟨η.world V.focus,
            .dia (η.world V.focus) (fun v => η.semTy (Bnd.cons v η.ρ₀) v X), q⟩ := hq
        have hxw2 : (⟨η.world V.focus, .at (η.world V.focus)
            (.dia (η.world V.focus) (fun v => η.semTy (Bnd.cons v η.ρ₀) v X)),
            (q : M.frame.Dom (η.world V.focus) (.at (η.world V.focus)
              (.dia (η.world V.focus) (fun v => η.semTy (Bnd.cons v η.ρ₀) v X))))⟩ :
            M.frame.Obj) = ⟨η.world V.focus, U₂, ex⟩ := hxw
        have hpre : (Comb.pair .fst (.comp (.atOut (.free V.focus)) .snd) : Comb σ).eval M
            (η.wsem η.ρ₀) ⟨η.world V.focus, .prod U₁ U₂,
              ((eS, ex) : M.frame.Dom (η.world V.focus) U₁ × M.frame.Dom (η.world V.focus) U₂)⟩ =
            some ⟨η.world V.focus,
              .prod U₁ (.dia (η.world V.focus) (fun v => η.semTy (Bnd.cons v η.ρ₀) v X)),
              ((eS, q) : M.frame.Dom (η.world V.focus) U₁ × M.frame.Dom (η.world V.focus)
                (.dia (η.world V.focus) (fun v => η.semTy (Bnd.cons v η.ρ₀) v X)))⟩ := by
          simp only [Comb.eval, Model.stepObj_fst_mk, Model.stepObj_snd_mk, Option.bind_some,
            ← hxw2, Model.stepObj_at_mk, Frame.Obj.pair_mk]
        have hpx : ∀ v, (η.push V.c v).get (η.push V.c v).ρ₀ (V.contC x) =
            M.stepObj (RefMap.upd (η.wsem η.ρ₀) V.c v) ⟨η.world V.focus,
              .dia (η.world V.focus) (fun v => η.semTy (Bnd.cons v η.ρ₀) v X), q⟩
              (.dia (.free V.c)) := fun v => by
          change ((η.push V.c v).get _ x).bind (M.stepObj ((η.push V.c v).wsem _) · _) = _
          rw [← (Env.Agree.push_self η (V.not_has_bd V.focus) v).get (V.good.ref hX.2).1, hq2,
            Env.wsem_push η (List.cons_ne_nil _ _)]
          rfl
        rw [Comb.eval, hpre, Option.bind_some]
        change M.diaVal _ _ _ _ = M.diaVal (η.world V.focus) _ _ _
        have hF : (fun v => η.semTy (Bnd.cons v η.ρ₀) v (A.abst 0 V.c)) =
            fun v => SemTy.ofTy (RefMap.cons v (η.wsem η.ρ₀)) v (A.abst 0 V.c) :=
          funext fun v => by rw [Env.semTy_ofTy, Env.wsem_cons]
        rw [hF]
        refine Model.diaVal_congr (fun v _ => ?_) (fun v hv' hE => ?_)
        · rw [Env.get_ρ₀_push η (List.cons_ne_nil _ _), hpx v]
          rfl
        · rw [Env.get_ρ₀_push η (List.cons_ne_nil _ _), hpx v] at hE
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hE
          have hz1 : z.1 = v := (M.stepObj_dia_world _ hz).trans (if_pos rfl)
          have hη' : (η.push V.c v).Fits (V.child.tree.openW (V.contC x)) :=
            (hη.push V.good V.here true hv').openW (y := V.contC x)
              (by
                change ((η.push V.c v).get η.ρ₀ (V.contC x)).isSome = true
                rw [Env.get_ρ₀_push η (List.cons_ne_nil _ _), hpx v, hz]; rfl)
          have hwc : (η.push V.c v).world V.c = v := if_pos rfl
          obtain ⟨d', hd'⟩ := Supp.val_some hη' ((η.push V.c v).world V.c) hS'
          generalize (⟨_, _, d'⟩ : M.frame.Obj) = o' at hd'
          change Term.interp (η.push V.c v) u = _
          rw [e' _ hη' _ hd', Env.wsem_push η (List.cons_ne_nil _ _)]
          rw [hwc] at hd'
          have hzz := hv M η _ hoS v z fun y hy => by subst hy; rw [hpx v, hz]
          rw [hz1, hd'] at hzz
          rw [Model.stepObj_fst_mk, Model.stepObj_snd_mk, Option.bind_some, Option.bind_some, hz,
            Option.bind_some, Comb.eval_comp_bind, ← hzz, Option.bind_some]
end

/-- ⭐⭐**Closed models are full** (K): every term has a value in every fitting environment. -/
theorem Model.Closed.full (hK : ModalSys.NoTreeAx) {M : Model.{u} σ} (hM : M.Closed) :
    M.Full := by
  intro V T t η hη
  obtain ⟨S, G, hS, hG, hok, e⟩ := Term.compiles hK M hM t
  obtain ⟨d, hd⟩ := Supp.val_some hη (η.world V.focus) hS
  obtain ⟨d', hd'⟩ := hM G S.ty T V.tree.ArrowW (.free V.focus) (η.wsem η.ρ₀) hG hok
    hη.arrowW d
  rw [e η hη _ hd]
  change (G.eval M (η.wsem η.ρ₀) ⟨η.wsem η.ρ₀ (.free V.focus),
    SemTy.ofTy (η.wsem η.ρ₀) (η.wsem η.ρ₀ (.free V.focus)) S.ty, d⟩).isSome = true
  rw [hd']
  rfl

end V14
