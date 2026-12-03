import QML.QML_v13_SatFits
import QML.QML_v13_Eta

/-!
# QML v13 — every term has a value (`Model.full`)

Spec D15.  A model interprets only the combinators; that every term has a value in every fitting
environment is a theorem, proved by **compiling** terms to combinators (as v12m's
`Term.compile`, but as an existence statement, `Term.compiles`).

* A **support** (`Supp`) is a tree of references with their types; its values (`Supp.val`) form one
  object of the product type `Supp.ty`.  A reference (`Rf`) is an address of the term's own layer,
  or under 4 an object of a lower layer, kept there (`Model.keepObj`).
* ⭐`Term.compiles`: every term has a support and a combinator from it to the term's type, such
  that in every fitting environment the term's value is the combinator applied to the support's
  values.
* ⭐`Supp.exit`: at `boxtm t` and `diatm y t` the body's support lives one layer up.  There every
  address is a `box d` step out of the layers below, or the opened witness `y`, followed by steps
  that stay (`Stack.ref_body`).  So the body's support is read off necessary objects of this layer
  (`BSupp`) and `y`'s content.
* `boxtm t` is then `boxMap` of the body's combinator applied to the necessary tuple of those
  objects (`BSupp.tuple`), and injectivity identifies it with the chosen value.  `diatm y t` is the
  same with `strength` and `diaMap`, over the possible object that `y` is the content of
  (`Supp.wit_base`).
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## References -/

open Classical in
/-- ⭐**An object kept at a later world** (4): the necessary object there with the same values, the
    possible object there with the same contents. -/
noncomputable def Model.keepObj (M : Model.{u} σ) (w' : M.frame.W) :
    M.frame.Obj → Option M.frame.Obj
  | ⟨w, .VTypeBox A, n⟩ =>
      if h : ModalSys.Four = true ∧ M.frame.R w w' then
        some ⟨w', .VTypeBox A, M.necEval (M.ops.necDup h.1 (A := A) n) w' h.2⟩
      else none
  | ⟨w, .VTypeDia A, p⟩ =>
      if h : ModalSys.Four = true ∧ M.frame.R w w' then
        some ⟨w', .VTypeDia A, M.necEval (M.ops.posDup h.1 (A := A) p) w' h.2⟩
      else none
  | _ => none

/-- ⭐**A reference** at a layer: an address there, or a kept object of a lower layer. -/
inductive Rf : Type where
  | addr (a : VarSymb)
  | kept (u : VarSymb)

/-- The object of a reference, at the world `w`. -/
noncomputable def Rf.get (η : Env M) (w : M.frame.W) : Rf → Option M.frame.Obj
  | .addr a => η.get a
  | .kept u => (η.get u).bind (M.keepObj w)

/-- The reference has its type at layer `g` of the stack. -/
def Rf.Typed (L : Stack) (g : ℕ) (A : VarType) : Rf → Prop
  | .addr a => a.layer = g ∧ L.ref a = some A
  | .kept u => ModalSys.Four = true ∧ u.layer < g ∧ g < L.length ∧ L.ref u = some A ∧
      ∃ B, A = .VTypeBox B ∨ A = .VTypeDia B

/-- An object of a layer up to `g`, at layer `g`. -/
def Rf.of (e : VarSymb) (g : ℕ) : Rf := if e.layer = g then .addr e else .kept e

theorem Rf.of_typed {L : Stack} {f d : ℕ} {e : VarSymb} {A : VarType} (he : L.ref e = some A)
    (hm : ∃ B, A = .VTypeBox B ∨ A = .VTypeDia B) (hd : ModalSys.arr d = true)
    (hl : e.layer + d = f + 1) (h1 : 1 ≤ d) (hf : f < L.length) : (Rf.of e f).Typed L f A := by
  unfold Rf.of
  split_ifs with h
  · exact ⟨h, he⟩
  · rcases ModalSys.arr_iff.mp hd with rfl | ⟨-, rfl⟩ | ⟨h4, -⟩
    · exact absurd (by omega) h
    · omega
    · exact ⟨h4, by omega, hf, he, hm⟩

theorem Model.keepObj_box {w w' : M.frame.W} (h4 : ModalSys.Four = true) (hR : M.frame.R w w')
    {A : VarType} (n : M.frame.Nec A w) : M.keepObj w' ⟨w, .VTypeBox A, n⟩ =
      some ⟨w', .VTypeBox A, M.necEval (M.ops.necDup h4 n) w' hR⟩ := by
  unfold Model.keepObj
  exact dif_pos ⟨h4, hR⟩

theorem Model.keepObj_dia {w w' : M.frame.W} (h4 : ModalSys.Four = true) (hR : M.frame.R w w')
    {A : VarType} (p : M.frame.Pos A w) : M.keepObj w' ⟨w, .VTypeDia A, p⟩ =
      some ⟨w', .VTypeDia A, M.necEval (M.ops.posDup h4 p) w' hR⟩ := by
  unfold Model.keepObj
  exact dif_pos ⟨h4, hR⟩

/-- What a kept object came from. -/
theorem Model.keepObj_some {w' : M.frame.W} {o : M.frame.Obj} {B : VarType} {x : M.frame.Dom B w'}
    (h : M.keepObj w' o = some ⟨w', B, x⟩) : ∃ (h4 : ModalSys.Four = true) (w : M.frame.W)
      (hR : M.frame.R w w'),
      (∃ (A : VarType) (n : M.frame.Nec A w) (e : B = .VTypeBox A), o = ⟨w, .VTypeBox A, n⟩ ∧
        (e ▸ x : M.frame.Dom (.VTypeBox A) w') = M.necEval (M.ops.necDup h4 n) w' hR) ∨
      (∃ (A : VarType) (p : M.frame.Pos A w) (e : B = .VTypeDia A), o = ⟨w, .VTypeDia A, p⟩ ∧
        (e ▸ x : M.frame.Dom (.VTypeDia A) w') = M.necEval (M.ops.posDup h4 p) w' hR) := by
  obtain ⟨w, T, y⟩ := o
  cases T with
  | VTypeBox A =>
      unfold Model.keepObj at h
      dsimp only at h
      split_ifs at h with hc
      have h' := Option.some.inj h
      have eT : VarType.VTypeBox A = B := congrArg (fun o : M.frame.Obj => o.2.1) h'
      subst eT
      exact ⟨hc.1, w, hc.2, Or.inl ⟨A, y, rfl, rfl, (Frame.Obj.mk_inj h').symm⟩⟩
  | VTypeDia A =>
      unfold Model.keepObj at h
      dsimp only at h
      split_ifs at h with hc
      have h' := Option.some.inj h
      have eT : VarType.VTypeDia A = B := congrArg (fun o : M.frame.Obj => o.2.1) h'
      subst eT
      exact ⟨hc.1, w, hc.2, Or.inr ⟨A, y, rfl, rfl, (Frame.Obj.mk_inj h').symm⟩⟩
  | Var => cases h
  | VTypeOne => cases h
  | VTypeProd A B => cases h

/-! ## Supports -/

/-- ⭐**A support**: the references a term reads, with their types. -/
inductive Supp : Type where
  | none
  | leaf (a : Rf) (A : VarType)
  | node (S₁ S₂ : Supp)

/-- The type of a support's values. -/
def Supp.ty : Supp → VarType
  | .none => .VTypeOne
  | .leaf _ A => A
  | .node S₁ S₂ => .VTypeProd S₁.ty S₂.ty

/-- Every reference of the support has its type at layer `g` of the stack. -/
def Supp.Typed (L : Stack) (g : ℕ) : Supp → Prop
  | .none => True
  | .leaf a A => a.Typed L g A
  | .node S₁ S₂ => S₁.Typed L g ∧ S₂.Typed L g

noncomputable section

/-- ⭐**The support's values** at the world `w`. -/
def Supp.val (η : Env M) (w : M.frame.W) : (S : Supp) → Option (M.frame.Dom S.ty w)
  | .none => some PUnit.unit
  | .leaf a A => (a.get η w).bind (Frame.Obj.as w A)
  | .node S₁ S₂ => (Supp.val η w S₁).bind fun x => (Supp.val η w S₂).map fun y =>
      ((x, y) : M.frame.Dom S₁.ty w × M.frame.Dom S₂.ty w)

/-- A typed support has values in a fitting environment. -/
theorem Supp.val_some {η : Env M} {L : Stack} (hη : η.Fits L) {g : ℕ} :
    ∀ {S : Supp}, S.Typed L g → ∃ x, Supp.val η (η.world g) S = some x
  | .none, _ => ⟨_, rfl⟩
  | .leaf (.addr a) A, ⟨hl, hr⟩ => by
      subst hl
      obtain ⟨x, hx⟩ := (hη.get a).1 A hr
      exact ⟨x, by simp only [Supp.val, Rf.get, hx, Option.bind_some, Frame.Obj.as_mk]⟩
  | .leaf (.kept u) A, ⟨h4, hl, hg, hr, B, hB⟩ => by
      obtain ⟨x, hx⟩ := (hη.get u).1 A hr
      have hR : M.frame.R (η.world u.layer) (η.world g) := by
        have := hη.rel_arr (i := u.layer) (d := g - u.layer) (ModalSys.arr_iff.mpr (by
          by_cases h : g - u.layer = 1
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨h4, by omega⟩))) (by omega)
        rwa [Nat.add_sub_of_le (Nat.le_of_lt hl)] at this
      rcases hB with rfl | rfl
      · refine ⟨(M.necEval (M.ops.necDup h4 x) _ hR : M.frame.Dom (.VTypeBox B) _), ?_⟩
        simp only [Supp.val, Rf.get]
        rw [hx, Option.bind_some, Model.keepObj_box h4 hR, Option.bind_some, Frame.Obj.as_mk]
      · refine ⟨(M.necEval (M.ops.posDup h4 x) _ hR : M.frame.Dom (.VTypeDia B) _), ?_⟩
        simp only [Supp.val, Rf.get]
        rw [hx, Option.bind_some, Model.keepObj_dia h4 hR, Option.bind_some, Frame.Obj.as_mk]
  | .node S₁ S₂, ⟨h₁, h₂⟩ => by
      obtain ⟨x, hx⟩ := Supp.val_some hη h₁
      obtain ⟨y, hy⟩ := Supp.val_some hη h₂
      refine ⟨((x, y) : M.frame.Dom S₁.ty _ × M.frame.Dom S₂.ty _), ?_⟩
      simp only [Supp.val, hx, hy, Option.bind_some, Option.map_some]

end

/-! ## Paths that stay at their layer -/

/-- The steps that stay and read a value: the components, and T's value here. -/
def Step.stays : Step → Bool
  | .fst => true
  | .snd => true
  | .box d => d == 0
  | .dia _ => false

/-- The type a path of staying steps reaches. -/
def VarType.projWalk : VarType → List Step → Option VarType
  | A, [] => some A
  | A, s :: p => if s.stays then (A.step s).bind fun B => VarType.projWalk B p else none

theorem VarType.projWalk_snoc (E : VarType) (p : List Step) (s : Step) (hs : s.stays = true) :
    VarType.projWalk E (p ++ [s]) = (VarType.projWalk E p).bind fun U => U.step s := by
  induction p generalizing E with
  | nil =>
      simp only [List.nil_append, VarType.projWalk, if_pos hs, Option.bind_some]
      cases E.step s <;> rfl
  | cons s₀ p ih =>
      simp only [List.cons_append, VarType.projWalk]
      split_ifs
      · cases E.step s₀ with
        | none => rfl
        | some B => exact ih B
      · rfl

/-- ⭐**A path of staying steps is a combinator**: following it from an object applies it. -/
theorem Comb.ofProjPath (M : Model.{u} σ) :
    ∀ (p : List Step) {E C : VarType}, VarType.projWalk E p = some C →
      ∃ P : Comb σ E C, ∀ (η : Env M) (b : VarSymb) (w : M.frame.W) (y : M.frame.Dom E w),
        η.world b.layer = w → η.get b = some ⟨w, E, y⟩ →
          η.get (b.ext p) = some ⟨w, C, Comb.eval M.frame M.ops P w y⟩
  | [], E, C, h => by
      simp only [VarType.projWalk, Option.some.injEq] at h
      subst h
      exact ⟨.id E, fun _ _ _ _ _ hb => hb⟩
  | s :: p, E, C, h => by
      simp only [VarType.projWalk] at h
      split_ifs at h with hst
      obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨P, hP⟩ := Comb.ofProjPath M p h
      rcases VarType.step_cases hB with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨d, rfl, hd, rfl⟩ |
        ⟨d, rfl, hd, rfl⟩
      · refine ⟨.comp P .fst, fun η b w y hw hb => hP η (.step b .fst) w y.1 hw ?_⟩
        rw [Env.get_step, hb, Option.bind_some]
        rfl
      · refine ⟨.comp P .snd, fun η b w y hw hb => hP η (.step b .snd) w y.2 hw ?_⟩
        rw [Env.get_step, hb, Option.bind_some]
        rfl
      · obtain rfl : d = 0 := eq_of_beq hst
        have hT : ModalSys.T = true := by
          rcases ModalSys.arr_iff.mp hd with h | ⟨hT, -⟩ | ⟨-, h⟩
          · omega
          · exact hT
          · omega
        refine ⟨.comp P (.here hT B), fun η b w y hw hb =>
          hP η (.step b (.box 0)) w (M.necEval y w (M.frame.refl hT w)) hw ?_ |>.trans ?_⟩
        · rw [Env.get_step, hb, Option.bind_some]
          subst hw
          exact M.stepObj_box y (M.frame.refl hT _)
        · simp only [Comb.eval]
          rw [M.necHere_eval]
      · cases hst

/-! ## Bodies: where an address of the new layer comes from -/

/-- The layers up to `f`, as the stack below a body. -/
theorem Stack.take_body {L : Stack} {f : ℕ} (hf : f < L.length) (ℓ : Layer) :
    (L.take (f + 1) ++ [ℓ]).take (f + 1) = L.take (f + 1) := by
  rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
    Nat.min_self]

theorem Stack.getElem?_body {L : Stack} {f : ℕ} (hf : f < L.length) (ℓ : Layer) :
    (L.take (f + 1) ++ [ℓ])[f + 1]? = some ℓ := by
  rw [List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take,
    Nat.min_eq_left (by omega), Nat.sub_self]
  rfl

/-- An address of the layers below a body, typed in the body's stack, is typed below. -/
theorem Stack.ref_below_body {L : Stack} {f : ℕ} (hf : f < L.length)
    (ℓ : Layer) {u : VarSymb} {U : VarType} (h : Stack.ref (L.take (f + 1) ++ [ℓ]) u = some U)
    (hl : u.layer ≤ f) : L.ref u = some U := by
  have := Stack.ref_take h hl
  rw [Stack.take_body hf] at this
  exact (Stack.take_le _ _).ref u this

/-- ⭐**Where an address of a body's fresh layer comes from**: a `box` step out of the layers below,
    or an opened witness, followed by steps that stay. -/
def Stack.FromBelow (L : Stack) (f : ℕ) (O : List VarSymb) (c : VarSymb) (C : VarType) : Prop :=
  (∃ (e : VarSymb) (d : ℕ) (p : List Step) (E : VarType),
    c = (VarSymb.step e (.box d)).ext p ∧ ModalSys.arr d = true ∧ 1 ≤ d ∧ e.layer + d = f + 1 ∧
      L.ref e = some (.VTypeBox E) ∧ VarType.projWalk E p = some C) ∨
  (∃ (y : VarSymb) (p : List Step) (E : VarType), y ∈ O ∧ c = y.ext p ∧
    Stack.ref (L.take (f + 1) ++ [{ opened := O }]) y = some E ∧ y.layer = f + 1 ∧
      VarType.projWalk E p = some C)

theorem Stack.FromBelow.stay {L : Stack} {f : ℕ} {O : List VarSymb} {u : VarSymb}
    {U C : VarType} {s : Step} (h : L.FromBelow f O u U) (hst : s.stays = true)
    (hs : U.step s = some C) : L.FromBelow f O (.step u s) C := by
  have hw : ∀ {E p}, VarType.projWalk E p = some U →
      VarType.projWalk E (p ++ [s]) = some C := fun {E p} hp => by
    rw [VarType.projWalk_snoc E p s hst, hp]
    exact hs
  rcases h with ⟨e, d, p, E, rfl, hd, h1, he, hr, hp⟩ | ⟨y, p, E, hy, rfl, hr, hyl, hp⟩
  · exact Or.inl ⟨e, d, p ++ [s], E, (VarSymb.ext_step _ p s).symm, hd, h1, he, hr, hw hp⟩
  · exact Or.inr ⟨y, p ++ [s], E, hy, (VarSymb.ext_step _ p s).symm, hr, hyl, hw hp⟩

/-- ⭐**An address of a body's fresh layer** (no entries, no slots, some openings `O`) comes from
    below or from an opened witness. -/
theorem Stack.ref_body {L : Stack} {f : ℕ} (hf : f < L.length) {O : List VarSymb} :
    ∀ {c : VarSymb} {C : VarType}, Stack.ref (L.take (f + 1) ++ [{ opened := O }]) c = some C →
      c.layer = f + 1 → L.FromBelow f O c C
  | .root ⟨j, n⟩, C, h, hl => by
      exfalso
      obtain rfl : j = f + 1 := hl
      cases n with
      | free n =>
          unfold Stack.ref at h
          rw [Stack.getElem?_body hf] at h
          simp at h
      | bnd d =>
          unfold Stack.ref at h
          rw [Stack.getElem?_body hf] at h
          simp at h
  | .step u s, C, h, hl => by
      obtain ⟨U, hU, hs, hk, ho⟩ := Stack.ref_step_iff.mp h
      rw [VarSymb.layer_step] at hl
      rcases VarType.step_cases hs with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨d, rfl, hd, rfl⟩ |
        ⟨d, rfl, hd, rfl⟩
      · exact (Stack.ref_body hf hU hl).stay rfl hs
      · exact (Stack.ref_body hf hU hl).stay rfl hs
      · by_cases h0 : d = 0
        · subst h0
          exact (Stack.ref_body hf hU hl).stay rfl hs
        · exact Or.inl ⟨u, d, [], C, rfl, hd, Nat.one_le_iff_ne_zero.mpr h0, hl,
            Stack.ref_below_body hf _ hU (by simp only [Step.levels] at hl; omega), rfl⟩
      · have hop := ho _ rfl rfl
        refine Or.inr ⟨_, [], C, ?_, rfl, h, hl, rfl⟩
        unfold Stack.isOpened at hop
        rw [hl, Stack.layerAt_eq, Stack.getElem?_body hf] at hop
        exact of_decide_eq_true hop

/-! ## Necessary tuples -/

theorem Frame.Obj.as_some {F : Frame.{u} σ} {w : F.W} {T : VarType} {o : F.Obj}
    {x : F.Dom T w} (h : Frame.Obj.as w T o = some x) : o = ⟨w, T, x⟩ := by
  obtain ⟨w', T', y⟩ := o
  unfold Frame.Obj.as at h
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [Option.some.injEq, cast_eq] at h
  subst h
  rfl

theorem Supp.val_node_some {η : Env M} {w : M.frame.W} {S₁ S₂ : Supp}
    {x : M.frame.Dom (Supp.node S₁ S₂).ty w} (h : Supp.val η w (.node S₁ S₂) = some x) :
    Supp.val η w S₁ = some x.1 ∧ Supp.val η w S₂ = some x.2 := by
  simp only [Supp.val] at h
  cases h₁ : Supp.val η w S₁ with
  | none => rw [h₁] at h; cases h
  | some x₁ =>
      rw [h₁, Option.bind_some] at h
      cases h₂ : Supp.val η w S₂ with
      | none => rw [h₂] at h; cases h
      | some x₂ =>
          rw [h₂, Option.map_some, Option.some.injEq] at h
          subst h
          exact ⟨rfl, rfl⟩

/-- An object of a typed support leaf. -/
theorem Supp.val_leaf_some {η : Env M} {w : M.frame.W} {a : Rf} {A : VarType}
    {x : M.frame.Dom A w} (h : Supp.val η w (.leaf a A) = some x) :
    a.get η w = some ⟨w, A, x⟩ := by
  simp only [Supp.val] at h
  cases ha : a.get η w with
  | none => rw [ha] at h; cases h
  | some o =>
      rw [ha, Option.bind_some] at h
      rw [Frame.Obj.as_some h]

/-- A support of necessary objects: each reference, through its map, gives an object of `□E`. -/
inductive BSupp (σ : Signature) : Type where
  | none
  | leaf (e : Rf) {A : VarType} (E : VarType) (K : Comb σ A (.VTypeBox E))
  | node (B₁ B₂ : BSupp σ)

/-- As a support. -/
def BSupp.toSupp : BSupp σ → Supp
  | .none => .none
  | .leaf e (A := A) _ _ => .leaf e A
  | .node B₁ B₂ => .node B₁.toSupp B₂.toSupp

/-- The type of the values inside. -/
def BSupp.uty : BSupp σ → VarType
  | .none => .VTypeOne
  | .leaf _ E _ => E
  | .node B₁ B₂ => .VTypeProd B₁.uty B₂.uty

/-- ⭐**The necessary tuple**: necessary objects paired into one (`boxPair`, `boxUnit`). -/
def BSupp.tuple : (B : BSupp σ) → Comb σ B.toSupp.ty (.VTypeBox B.uty)
  | .none => .boxUnit
  | .leaf _ _ K => K
  | .node B₁ B₂ => .comp (.boxPair _ _) (.pair (.comp B₁.tuple .fst) (.comp B₂.tuple .snd))

/-- The values inside necessary objects at a successor. -/
def BSupp.atv (M : Model.{u} σ) : (B : BSupp σ) → {w : M.frame.W} →
    M.frame.Dom B.toSupp.ty w → (v : M.frame.W) → M.frame.R w v → M.frame.Dom B.uty v
  | .none, _, _, _, _ => PUnit.unit
  | .leaf _ _ K, w, x, v, hv => M.necEval (Comb.eval M.frame M.ops K w x) v hv
  | .node B₁ B₂, _, x, v, hv =>
      ((BSupp.atv M B₁ (x : M.frame.Dom B₁.toSupp.ty _ × M.frame.Dom B₂.toSupp.ty _).1 v hv,
        BSupp.atv M B₂ (x : M.frame.Dom B₁.toSupp.ty _ × M.frame.Dom B₂.toSupp.ty _).2 v hv) :
        M.frame.Dom B₁.uty v × M.frame.Dom B₂.uty v)

/-- The necessary tuple's value at a successor is the tuple of values there. -/
theorem BSupp.tuple_eval (M : Model.{u} σ) :
    ∀ (B : BSupp σ) {w : M.frame.W} (x : M.frame.Dom B.toSupp.ty w) (v : M.frame.W)
      (hv : M.frame.R w v),
      M.necEval (Comb.eval M.frame M.ops B.tuple w x) v hv = B.atv M x v hv
  | .none, _, _, _, _ => rfl
  | .leaf _ _ _, _, _, _, _ => rfl
  | .node B₁ B₂, _, x, v, hv => by
      simp only [BSupp.tuple, Comb.eval]
      rw [M.necPair_eval, BSupp.tuple_eval M B₁, BSupp.tuple_eval M B₂]
      rfl

/-! ## Reading a body's support off the layers below -/

theorem Env.push_world_succ (η : Env M) (f : ℕ) (v : M.frame.W) :
    (η.push f v).world (f + 1) = v := by
  simp only [Env.push, if_neg (Nat.not_succ_le_self f)]

/-- The object at a step out of the layers below, in `□`'s environment. -/
theorem Env.get_push_step {η : Env M} {f : ℕ} {e : VarSymb} {s : Step}
    (hl : e.layer + s.levels = f + 1) (h1 : e.layer ≤ f) {o : M.frame.Obj} (ho : η.get e = some o)
    (v : M.frame.W) : (η.push f v).get (.step e s) = M.stepObj v o s := by
  rw [Env.get_step, Env.get_push_of_some v ho h1, Option.bind_some, VarSymb.layer_step, hl,
    Env.push_world_succ]

/-- The object at a `box` step out of the layer below, in `□`'s environment. -/
theorem Env.get_push_box {η : Env M} {f : ℕ} {e : VarSymb} (he : e.layer = f) {E : VarType}
    {x : M.frame.Nec E (η.world f)} (hx : η.get e = some ⟨η.world f, .VTypeBox E, x⟩)
    {v : M.frame.W} (hv : M.frame.R (η.world f) v) :
    (η.push f v).get (.step e (.box 1)) = some ⟨v, E, M.necEval x v hv⟩ := by
  rw [Env.get_push_step (by rw [he]; rfl) (le_of_eq he) hx]
  exact M.stepObj_box x hv

/-- The object at a `dia` step out of the layer below, in `□`'s environment. -/
theorem Env.get_push_dia {η : Env M} {f : ℕ} {e : VarSymb} (he : e.layer = f) {X : VarType}
    {p : M.frame.Pos X (η.world f)} (hx : η.get e = some ⟨η.world f, .VTypeDia X, p⟩)
    {v : M.frame.W} (hv : M.posExt p v) :
    (η.push f v).get (.step e (.dia 1)) = some ⟨v, X, M.posVal p v hv⟩ := by
  rw [Env.get_push_step (by rw [he]; rfl) (le_of_eq he) hx]
  exact M.stepObj_dia_pos p hv

/-- A possible object's step has an object exactly in its extent. -/
theorem Model.stepObj_dia_isSome {w v : M.frame.W} {d : ℕ} {X : VarType} (p : M.frame.Pos X w) :
    (M.stepObj v ⟨w, .VTypeDia X, p⟩ (.dia d)).isSome ↔ M.posExt p v := by
  by_cases hp : M.posExt p v
  · rw [M.stepObj_dia_pos p hp]
    exact ⟨fun _ => hp, fun _ => rfl⟩
  · rw [M.stepObj_dia_neg p hp]
    exact ⟨fun h => (by cases h), fun h => absurd h hp⟩

/-- A possible object's content in `□`'s environment is present exactly in its extent. -/
theorem Env.get_push_dia_isSome' {η : Env M} {f : ℕ} {e : VarSymb} (he : e.layer = f)
    {X : VarType} {p : M.frame.Pos X (η.world f)}
    (hx : η.get e = some ⟨η.world f, .VTypeDia X, p⟩) (v : M.frame.W) :
    M.frame.R (η.world f) v ∧ ((η.push f v).get (.step e (.dia 1))).isSome ↔ M.posExt p v := by
  rw [Env.get_push_step (by rw [he]; rfl) (le_of_eq he) hx, Model.stepObj_dia_isSome]
  exact ⟨fun h => h.2, fun h => ⟨M.posExt_R p h, h⟩⟩

/-- ⭐**A necessary object's value one layer up**, through its reference. -/
theorem Rf.get_box {η : Env M} {f d : ℕ} {e : VarSymb} (hl : e.layer + d = f + 1) (h1 : 1 ≤ d)
    {E : VarType} {x : M.frame.Nec E (η.world f)}
    (hx : (Rf.of e f).get η (η.world f) = some ⟨η.world f, .VTypeBox E, x⟩) {v : M.frame.W}
    (hv : M.frame.R (η.world f) v) :
    (η.push f v).get (.step e (.box d)) = some ⟨v, E, M.necEval x v hv⟩ := by
  unfold Rf.of at hx
  split_ifs at hx with h
  · rw [Env.get_push_step hl (by omega) hx]
    exact M.stepObj_box x hv
  · obtain ⟨o, ho, hk⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨h4, w, hR, ⟨A, n, e', rfl, hn⟩ | ⟨A, _, e', -⟩⟩ := Model.keepObj_some hk
    · cases e'
      rw [Env.get_push_step hl (by omega) ho]
      have hn' : x = M.necEval (M.ops.necDup h4 n) (η.world f) hR := hn
      rw [M.stepObj_box n (M.frame.trans h4 hR hv), hn', M.necDup_eval h4 n _ hR v hv]
    · cases e'

/-- ⭐**A possible object's content one layer up**, through its reference. -/
theorem Rf.get_dia {η : Env M} {f d : ℕ} {e : VarSymb} (hl : e.layer + d = f + 1) (h1 : 1 ≤ d)
    {X : VarType} {p : M.frame.Pos X (η.world f)}
    (hx : (Rf.of e f).get η (η.world f) = some ⟨η.world f, .VTypeDia X, p⟩) {v : M.frame.W}
    (hv : M.frame.R (η.world f) v) :
    (((η.push f v).get (.step e (.dia d))).isSome ↔ M.posExt p v) ∧
      ∀ he : M.posExt p v, (η.push f v).get (.step e (.dia d)) = some ⟨v, X, M.posVal p v he⟩ := by
  unfold Rf.of at hx
  split_ifs at hx with h
  · rw [Env.get_push_step hl (by omega) hx]
    exact ⟨Model.stepObj_dia_isSome p, fun he => M.stepObj_dia_pos p he⟩
  · obtain ⟨o, ho, hk⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨h4, w, hR, ⟨A, _, e', -⟩ | ⟨A, q, e', rfl, hq⟩⟩ := Model.keepObj_some hk
    · cases e'
    · cases e'
      have hq' : p = M.necEval (M.ops.posDup h4 q) (η.world f) hR := hq
      subst hq'
      rw [Env.get_push_step hl (by omega) ho]
      have hext := M.posDup_ext h4 q _ hR v
      refine ⟨(Model.stepObj_dia_isSome q).trans ⟨fun h => hext.mpr ⟨hv, h⟩,
        fun h => (hext.mp h).2⟩, fun he => ?_⟩
      rw [M.stepObj_dia_pos q (hext.mp he).2, M.posDup_val h4 q _ hR v he]

/-- ⭐**A kept object one layer up**, through its reference: kept once more. -/
theorem Rf.get_kept (M : Model.{u} σ) {f : ℕ} {e : VarSymb} (hl : e.layer ≤ f)
    (h4 : ModalSys.Four = true) {A : VarType} (hm : ∃ B, A = .VTypeBox B ∨ A = .VTypeDia B) :
    ∃ K : Comb σ A (.VTypeBox A), ∀ (η : Env M) (x : M.frame.Dom A (η.world f)),
      (Rf.of e f).get η (η.world f) = some ⟨η.world f, A, x⟩ → ∀ (v : M.frame.W)
      (hv : M.frame.R (η.world f) v), (Rf.kept e).get (η.push f v) v =
        some ⟨v, A, M.necEval (Comb.eval M.frame M.ops K _ x) v hv⟩ := by
  obtain ⟨B, rfl | rfl⟩ := hm
  · refine ⟨.boxDup h4 B, fun η x hx v hv => ?_⟩
    unfold Rf.of at hx
    simp only [Rf.get, Comb.eval]
    split_ifs at hx with h
    · rw [Env.get_push_of_some v hx hl, Option.bind_some]
      exact Model.keepObj_box h4 hv x
    · obtain ⟨o, ho, hk⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨_, w, hR, ⟨A, n, e', rfl, hn⟩ | ⟨A, _, e', -⟩⟩ := Model.keepObj_some hk
      · cases e'
        have hn' : x = M.necEval (M.ops.necDup h4 n) (η.world f) hR := hn
        rw [Env.get_push_of_some v ho hl, Option.bind_some,
          Model.keepObj_box h4 (M.frame.trans h4 hR hv)]
        refine congrArg (fun z : M.frame.Nec B v => some (⟨v, .VTypeBox B, z⟩ : M.frame.Obj))
          (M.nec_inj fun u hu => ?_)
        rw [M.necDup_eval h4 n v _ u hu, M.necDup_eval h4 x v hv u hu, hn',
          M.necDup_eval h4 n _ hR u _]
      · cases e'
  · refine ⟨.diaDup h4 B, fun η x hx v hv => ?_⟩
    unfold Rf.of at hx
    simp only [Rf.get, Comb.eval]
    split_ifs at hx with h
    · rw [Env.get_push_of_some v hx hl, Option.bind_some]
      exact Model.keepObj_dia h4 hv x
    · obtain ⟨o, ho, hk⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨_, w, hR, ⟨A, _, e', -⟩ | ⟨A, q, e', rfl, hq⟩⟩ := Model.keepObj_some hk
      · cases e'
      · cases e'
        have hq' : x = M.necEval (M.ops.posDup h4 q) (η.world f) hR := hq
        subst hq'
        rw [Env.get_push_of_some v ho hl, Option.bind_some,
          Model.keepObj_dia h4 (M.frame.trans h4 hR hv)]
        refine congrArg (fun z : M.frame.Pos B v => some (⟨v, .VTypeDia B, z⟩ : M.frame.Obj))
          (M.pos_inj (fun u => ?_) fun u hu hu' => ?_)
        · rw [M.posDup_ext h4 q v _ u, M.posDup_ext h4 _ v hv u, M.posDup_ext h4 q _ hR u]
          exact ⟨fun h => ⟨h.1, M.frame.trans h4 hv h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
        · have h₁ := (M.posDup_ext h4 q v _ u).mp hu
          have h₂ := (M.posDup_ext h4 _ v hv u).mp hu'
          rw [M.posDup_val h4 q v _ u hu h₁.2, M.posDup_val h4 _ v hv u hu' h₂.2,
            M.posDup_val h4 q _ hR u h₂.2 h₁.2]

/-- ⭐**A body's support, read off the layers below**: necessary objects of the focus, and the
    content `z` of the opened witness, if there is one. -/
theorem Supp.exit (M : Model.{u} σ) {Γ : Ctx} {O : List VarSymb} {X : VarType}
    (hO : ∀ y ∈ O, Stack.wit (Γ.layers.take (Γ.focus + 1) ++ [{ opened := O }]) y = some X) :
    ∀ (S' : Supp), S'.Typed (Γ.layers.take (Γ.focus + 1) ++ [{ opened := O }]) (Γ.focus + 1) →
      ∃ (B : BSupp σ) (P : Comb σ (.VTypeProd B.uty X) S'.ty),
        B.toSupp.Typed Γ.layers Γ.focus ∧
        ∀ (η : Env M) (x : M.frame.Dom B.toSupp.ty (η.world Γ.focus)),
          Supp.val η (η.world Γ.focus) B.toSupp = some x →
          ∀ v (hv : M.frame.R (η.world Γ.focus) v) (z : M.frame.Dom X v),
            (∀ y ∈ O, (η.push Γ.focus v).get y = some ⟨v, X, z⟩) →
            Supp.val (η.push Γ.focus v) v S' = some (Comb.eval M.frame M.ops P v
              ((B.atv M x v hv, z) : M.frame.Dom B.uty v × M.frame.Dom X v))
  | .none, _ => ⟨.none, .unit _, trivial, fun _ _ _ _ _ _ _ => rfl⟩
  | .node S₁ S₂, ⟨h₁, h₂⟩ => by
      obtain ⟨B₁, P₁, hB₁, e₁⟩ := Supp.exit M hO S₁ h₁
      obtain ⟨B₂, P₂, hB₂, e₂⟩ := Supp.exit M hO S₂ h₂
      refine ⟨.node B₁ B₂,
        .pair (.comp P₁ (.pair (.comp .fst .fst) .snd)) (.comp P₂ (.pair (.comp .snd .fst) .snd)),
        ⟨hB₁, hB₂⟩, fun η x hx v hv z hz => ?_⟩
      obtain ⟨hx₁, hx₂⟩ := Supp.val_node_some hx
      simp only [Supp.val, e₁ η _ hx₁ v hv z hz, e₂ η _ hx₂ v hv z hz, Option.bind_some,
        Option.map_some]
      rfl
  | .leaf (.addr c) C, ⟨hcl, hcr⟩ => by
      have hf := Γ.wf
      rcases Stack.ref_body hf hcr hcl with ⟨e, d, p, E, rfl, hd, h1, he, hr, hp⟩ |
        ⟨y, p, E, hy, rfl, hr, hyl, hp⟩
      · obtain ⟨P, hP⟩ := Comb.ofProjPath M p hp
        refine ⟨.leaf (Rf.of e Γ.focus) E (.id _), .comp P .fst,
          Rf.of_typed hr ⟨E, Or.inl rfl⟩ hd he h1 hf, fun η x hx v hv z _ => ?_⟩
        have := hP (η.push Γ.focus v) (.step e (.box d)) v (M.necEval x v hv)
          (by rw [VarSymb.layer_step]; exact (congrArg _ he).trans (Env.push_world_succ η _ v))
          (Rf.get_box he h1 (Supp.val_leaf_some hx) hv)
        simp only [Supp.val, Rf.get, this, Option.bind_some, Frame.Obj.as_mk]
        rfl
      · obtain ⟨P, hP⟩ := Comb.ofProjPath M p hp
        have ho : Stack.isOpened (Γ.layers.take (Γ.focus + 1) ++ [{ opened := O }]) y.layer y =
            true := by
          unfold Stack.isOpened
          rw [hyl, Stack.layerAt_eq, Stack.getElem?_body hf]
          exact decide_eq_true hy
        obtain rfl : E = X := Option.some.inj (hr.symm.trans (Stack.ref_of_wit (hO y hy) ho))
        refine ⟨.none, .comp P .snd, trivial, fun η _ _ v hv z hz => ?_⟩
        have := hP (η.push Γ.focus v) y v z
          (by rw [hyl]; exact Env.push_world_succ η _ v) (hz y hy)
        simp only [Supp.val, Rf.get, this, Option.bind_some, Frame.Obj.as_mk]
        rfl
  | .leaf (.kept u) C, ⟨h4, hl, _, hr, hm⟩ => by
      have hf := Γ.wf
      have hl' : u.layer ≤ Γ.focus := Nat.le_of_lt_succ hl
      have hr' := Stack.ref_below_body hf _ hr hl'
      obtain ⟨K, hK⟩ := Rf.get_kept M (e := u) hl' h4 hm
      have ht : (Rf.of u Γ.focus).Typed Γ.layers Γ.focus C :=
        Rf.of_typed (d := Γ.focus + 1 - u.layer) hr' hm (ModalSys.arr_iff.mpr (by
          by_cases h : Γ.focus + 1 - u.layer = 1
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨h4, by omega⟩))) (by omega) (by omega) hf
      refine ⟨.leaf (Rf.of u Γ.focus) C K, .fst, ht, fun η x hx v hv z _ => ?_⟩
      have := hK η x (Supp.val_leaf_some hx) v hv
      simp only [Supp.val, this, Option.bind_some, Frame.Obj.as_mk]
      rfl

/-- `◇⁰`'s opening at the top of `□`'s stack. -/
theorem Stack.openAt_body {L : Stack} {f : ℕ} (hf : f < L.length) (ℓ : Layer) (y : VarSymb) :
    Stack.openAt (L.take (f + 1) ++ [ℓ]) (f + 1) y = L.take (f + 1) ++ [ℓ.openF y] := by
  refine List.ext_getElem? fun i => ?_
  rw [Stack.openAt, Stack.getElem?_modifyAt]
  split_ifs with hi
  · subst hi
    rw [Stack.getElem?_body hf, Stack.getElem?_body hf]
    rfl
  · have hl : (L.take (f + 1)).length = f + 1 := by rw [List.length_take]; omega
    by_cases hlt : i < f + 1
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl]
      rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega),
        List.getElem?_eq_none (by simp only [List.length_singleton]; omega)]

/-- ⭐**The possible object a witness of the next layer is the content of**: of a layer up to the
    focus, or (T) the one that a necessary possible object delivers there. -/
theorem Supp.wit_base (M : Model.{u} σ) {Γ : Ctx} {y : VarSymb} {X : VarType}
    (hy : Γ.push.wit y = some X) : ∃ (S : Supp) (Q : Comb σ S.ty (.VTypeDia X)),
      S.Typed Γ.layers Γ.focus ∧ ∀ (η : Env M) (x : M.frame.Dom S.ty (η.world Γ.focus)),
        Supp.val η (η.world Γ.focus) S = some x → ∀ v, M.frame.R (η.world Γ.focus) v →
          (((η.push Γ.focus v).get y).isSome ↔
            M.posExt (Comb.eval M.frame M.ops Q _ x : M.frame.Pos X _) v) ∧
          ∀ he : M.posExt (Comb.eval M.frame M.ops Q _ x : M.frame.Pos X _) v,
            (η.push Γ.focus v).get y = some ⟨v, X, M.posVal _ v he⟩ := by
  have hf := Γ.wf
  have hyl := (Ctx.wit_iff.mp hy).1
  obtain ⟨x, s, A, rfl, hc, hA, hs⟩ := Ctx.push_wit_step hy
  rcases VarType.step_cases hs with ⟨rfl, _, hU⟩ | ⟨rfl, _, hU⟩ | ⟨d, rfl, hd, hU⟩ |
    ⟨d, rfl, hd, hU⟩
  · cases hU
  · cases hU
  · cases hU
  · cases hU
    have hxl : x.layer + d = Γ.focus + 1 := hyl
    by_cases h0 : d = 0
    · subst h0
      have hT : ModalSys.T = true := by
        rcases ModalSys.arr_iff.mp hd with h | ⟨hT, -⟩ | ⟨-, h⟩
        · omega
        · exact hT
        · omega
      rcases Stack.ref_body (O := []) hf hA hxl with ⟨e, d, p, E, rfl, hd', h1, he, hr, hp⟩ |
        ⟨_, _, _, hm, _⟩
      · obtain ⟨P, hP⟩ := Comb.ofProjPath M p hp
        refine ⟨.leaf (Rf.of e Γ.focus) (.VTypeBox E), .comp (.diaHere hT X) (.boxMap P),
          Rf.of_typed hr ⟨E, Or.inl rfl⟩ hd' he h1 hf, fun η n hn v hv => ?_⟩
        have hg := hP (η.push Γ.focus v) (.step e (.box d)) v (M.necEval n v hv)
          (by rw [VarSymb.layer_step]; exact (congrArg _ he).trans (Env.push_world_succ η _ v))
          (Rf.get_box he h1 (Supp.val_leaf_some hn) hv)
        have hst : ∀ s' : Step, s'.levels = 0 →
            (η.push Γ.focus v).get (.step ((VarSymb.step e (.box d)).ext p) s') =
              M.stepObj v ⟨v, .VTypeDia X, Comb.eval M.frame M.ops P v (M.necEval n v hv)⟩ s' :=
          fun s' h0 => by
            rw [Env.get_step, hg, Option.bind_some, VarSymb.layer_step, h0]
            exact congrArg (M.stepObj · _ s') ((congrArg _ hxl).trans (Env.push_world_succ η _ v))
        have hev : M.necEval (M.ops.necMap P n) v hv =
          Comb.eval M.frame M.ops P v (M.necEval n v hv) := M.necMap_eval P n v hv
        rw [hst (.dia 0) rfl, Model.stepObj_dia_isSome]
        simp only [Comb.eval]
        have hext := M.posHere_ext hT (M.ops.necMap P n) v
        refine ⟨⟨fun h => hext.mpr ⟨hv, by rw [hev]; exact h⟩, fun h => ?_⟩, fun he => ?_⟩
        · obtain ⟨hv', h⟩ := hext.mp h
          rw [← hev]
          exact h
        · obtain ⟨hv', h⟩ := hext.mp he
          rw [M.posHere_val hT _ v he hv h, ← hev]
          exact M.stepObj_dia_pos _ h
      · cases hm
    · have h1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr h0
      have hr := Stack.ref_below_body hf _ hA (by omega)
      refine ⟨.leaf (Rf.of x Γ.focus) (.VTypeDia X), .id _,
        Rf.of_typed hr ⟨X, Or.inr rfl⟩ hd hxl h1 hf, fun η p hp v hv => ?_⟩
      exact Rf.get_dia hxl h1 (Supp.val_leaf_some hp) hv

/-! ## Compiling terms -/

mutual
  /-- Function applications compile: a support, and the combinator of the remaining arguments. -/
  theorem Func.compiles (M : Model.{u} σ) : ∀ {Γ : Ctx} {n : ℕ}
      (g : Func σ Γ n), ∃ (S : Supp)
        (Φ : (B : VarType) → Comb σ B S.ty → (Fin n → Comb σ B .Var) → Comb σ B .Var),
        S.Typed Γ.layers Γ.focus ∧
        ∀ (η : Env M), η.Fits Γ.layers → ∀ (x : M.frame.Dom S.ty (η.world Γ.focus)),
          Supp.val η (η.world Γ.focus) S = some x →
          ∃ F : (Fin n → M.frame.D (η.world Γ.focus)) → M.frame.D (η.world Γ.focus),
            Func.interp η g = some ⟨_, F⟩ ∧
            ∀ (B : VarType) (k : Comb σ B S.ty) (args : Fin n → Comb σ B .Var)
              (y : M.frame.Dom B (η.world Γ.focus)),
              Comb.eval M.frame M.ops k _ y = x →
              Comb.eval M.frame M.ops (Φ B k args) _ y =
                F (fun i => Comb.eval M.frame M.ops (args i) _ y)
    | _, _, .F f => ⟨.none, fun _ _ args => .func f.1 fun i => args (Fin.cast f.2 i), trivial,
        fun _ _ _ _ => ⟨_, rfl, fun _ _ _ _ _ => rfl⟩⟩
    | _, _, .eval g t => by
        obtain ⟨S₁, Φ, h₁, e₁⟩ := Func.compiles M g
        obtain ⟨S₂, G, h₂, e₂⟩ := Term.compiles M t
        refine ⟨.node S₁ S₂, fun B k args => Φ B (.comp .fst k) (Fin.cons (.comp G (.comp .snd k))
          args), ⟨h₁, h₂⟩, fun η hη x hx => ?_⟩
        obtain ⟨hx₁, hx₂⟩ := Supp.val_node_some hx
        obtain ⟨F, hF, hev⟩ := e₁ η hη _ hx₁
        have ht := e₂ η hη _ _ rfl hx₂
        refine ⟨fun args => F (Fin.cons (Comb.eval M.frame M.ops G _ x.2) args), ?_,
          fun B k args y hy => ?_⟩
        · simp only [Func.interp, hF, ht, Option.bind_some, Frame.Obj.as_mk, Option.map_some]
        · rw [hev B (.comp .fst k) _ y (by simp only [Comb.eval, hy])]
          congr 1
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero, Comb.eval, hy]
          · simp only [Fin.cons_succ]

  /-- ⭐**Every term compiles**: a support of addresses at its layer, and a combinator, such that
      in every fitting environment the term's value is the combinator applied to the support's
      values. -/
  theorem Term.compiles (M : Model.{u} σ) : ∀ {Γ : Ctx} {T : VarType}
      (t : Term σ Γ T), ∃ (S : Supp) (G : Comb σ S.ty T), S.Typed Γ.layers Γ.focus ∧
        ∀ (η : Env M), η.Fits Γ.layers → ∀ (w : M.frame.W) (x : M.frame.Dom S.ty w),
          w = η.world Γ.focus → Supp.val η w S = some x →
          Term.interp η t = some ⟨w, T, Comb.eval M.frame M.ops G w x⟩
    | Γ, _, .var v hv => by
        obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp hv
        exact ⟨.leaf (.addr v) .Var, .id _, ⟨hl, hr⟩, fun η _ w x _ hx => Supp.val_leaf_some hx⟩
    | Γ, _, .func f => by
        obtain ⟨S, Φ, hS, e⟩ := Func.compiles M f
        refine ⟨S, Φ S.ty (.id _) Fin.elim0, hS, fun η hη w x hw hx => ?_⟩
        subst hw
        obtain ⟨F, hF, hev⟩ := e η hη x hx
        simp only [Term.interp, hF, Option.map_some]
        rw [hev S.ty (.id _) Fin.elim0 x rfl]
        congr 3
        exact congrArg F (funext fun i => i.elim0)
    | Γ, _, .unit => ⟨.none, .unit _, trivial, fun η _ w x hw _ => by subst hw; rfl⟩
    | Γ, _, .pair s t => by
        obtain ⟨S₁, G₁, h₁, e₁⟩ := Term.compiles M s
        obtain ⟨S₂, G₂, h₂, e₂⟩ := Term.compiles M t
        refine ⟨.node S₁ S₂, .pair (.comp G₁ .fst) (.comp G₂ .snd), ⟨h₁, h₂⟩,
          fun η hη w x hw hx => ?_⟩
        obtain ⟨hx₁, hx₂⟩ := Supp.val_node_some hx
        simp only [Term.interp, e₁ η hη w _ hw hx₁, e₂ η hη w _ hw hx₂, Option.bind_some,
          Frame.Obj.pair, Frame.Obj.as_mk, Option.map_some]
        rfl
    | Γ, _, .boxtm (A := A) s => by
        obtain ⟨S', G', hS', e'⟩ := Term.compiles M s
        obtain ⟨B, P, hB, hex⟩ := Supp.exit M (O := []) (X := .VTypeOne)
          (fun _ h => by cases h) S' hS'
        refine ⟨B.toSupp, .comp (.boxMap (.comp G' (.comp P (.pair (.id _) (.unit _))))) B.tuple,
          hB, fun η hη w x hw hx => ?_⟩
        subst hw
        set n₀ := Comb.eval M.frame M.ops
          (.comp (.boxMap (.comp G' (.comp P (.pair (.id _) (.unit _))))) B.tuple) _ x
        have key : ∀ v (hv : M.frame.R (η.world Γ.focus) v),
            Term.interp (η.push Γ.focus v) s = some ⟨v, A, M.necEval n₀ v hv⟩ := by
          intro v hv
          have hfit : (η.push Γ.focus v).Fits Γ.push.layers := by
            rw [Ctx.push_layers]; exact hη.push Γ.wf hv
          rw [e' (η.push Γ.focus v) hfit v _ (Env.push_world_succ η _ v).symm
            (hex η x hx v hv PUnit.unit fun _ h => by cases h)]
          simp only [n₀, Comb.eval]
          rw [M.necMap_eval, BSupp.tuple_eval]
          rfl
        simp only [Term.interp]
        exact Model.boxVal_eq n₀ key
    | Γ, _, .diatm (A := A) y hy s => by
        obtain ⟨X, hy⟩ := hy
        obtain ⟨S', G', hS', e'⟩ := Term.compiles M s
        obtain ⟨S₀, Q, hS₀, hQ⟩ := Supp.wit_base M hy
        have hL : (Γ.push.openW y).layers =
            Γ.layers.take (Γ.focus + 1) ++ [{ opened := [y] }] := by
          rw [Ctx.openW_layers, Ctx.push_layers]
          exact Stack.openAt_body Γ.wf _ y
        obtain ⟨B, P, hB, hex⟩ := Supp.exit M (O := [y]) (X := X) (fun z hz => by
          obtain rfl := List.mem_singleton.mp hz
          rw [← hL]
          exact (Γ.push.le_openW z).layers.wit z (Ctx.wit_iff.mp hy).2) S' (hL ▸ hS')
        refine ⟨.node B.toSupp S₀,
          .comp (.diaMap (.comp G' P)) (.comp (.strength _ _)
            (.pair (.comp B.tuple .fst) (.comp Q .snd))),
          ⟨hB, hS₀⟩, fun η hη w xx hw hxx => ?_⟩
        subst hw
        obtain ⟨hxb, hxp⟩ := Supp.val_node_some hxx
        have hp := hQ η _ hxp
        set p : M.frame.Pos X (η.world Γ.focus) := Comb.eval M.frame M.ops Q _ xx.2
        set q₀ := Comb.eval M.frame M.ops
          (.comp (.diaMap (.comp G' P)) (.comp (.strength _ _)
            (.pair (.comp B.tuple .fst) (.comp Q .snd)))) _ xx
        have hext : ∀ v, M.posExt q₀ v ↔ M.posExt p v := fun v => by
          simp only [q₀, Comb.eval]
          rw [M.posMap_ext, M.posStrength_ext]
        have key : ∀ v (he : M.posExt p v), Term.interp (η.push Γ.focus v) s =
            some ⟨v, A, Comb.eval M.frame M.ops G' v (Comb.eval M.frame M.ops P v
              ((B.atv M xx.1 v (M.posExt_R p he), M.posVal p v he) :
                M.frame.Dom B.uty v × M.frame.Dom X v))⟩ := by
          intro v he
          have hR := M.posExt_R p he
          have hfit : (η.push Γ.focus v).Fits (Γ.push.openW y).layers := by
            rw [Ctx.openW_layers, Ctx.push_layers]
            exact (hη.push Γ.wf hR).openAt ((hp v hR).1.mpr he) _
          exact e' (η.push Γ.focus v) hfit v _ (Env.push_world_succ η _ v).symm
            (hex η xx.1 hxb v hR _ fun z hz => by
              obtain rfl := List.mem_singleton.mp hz
              exact (hp v hR).2 he)
        have hval : ∀ v (hv : M.posExt q₀ v), Term.interp (η.push Γ.focus v) s =
            some ⟨v, A, M.posVal q₀ v hv⟩ := by
          intro v hv
          rw [key v ((hext v).mp hv)]
          simp only [q₀, Comb.eval]
          rw [M.posMap_val, Comb.eval, M.posStrength_val]
          simp only [BSupp.tuple_eval]
          rfl
        simp only [Term.interp]
        exact Model.diaVal_eq q₀ (fun v => (hext v).trans
          ⟨fun h => ⟨M.posExt_R p h, (hp v (M.posExt_R p h)).1.mpr h⟩,
            fun h => (hp v h.1).1.mp h.2⟩) hval
end

/-- ⭐**Every model gives every term a value** in every fitting environment: the
    combinators make `Model.Full` a theorem. -/
theorem Model.full (M : Model.{u} σ) : M.Full := by
  intro Γ T t η hη
  obtain ⟨S, G, hS, e⟩ := Term.compiles M t
  obtain ⟨x, hx⟩ := Supp.val_some hη hS
  rw [e η hη _ x rfl hx]
  rfl

/-! ## The value of an η-expansion -/

/-- The value of a pair. -/
theorem Term.interp_pair {η : Env M} {Γ : Ctx} {A B : VarType} {t : Term σ Γ A}
    {s : Term σ Γ B} {w : M.frame.W} {a : M.frame.Dom A w} {b : M.frame.Dom B w}
    (ht : Term.interp η t = some ⟨w, A, a⟩) (hs : Term.interp η s = some ⟨w, B, b⟩) :
    Term.interp η (Term.pair t s) =
      some ⟨w, .VTypeProd A B, ((a, b) : M.frame.Dom A w × M.frame.Dom B w)⟩ := by
  simp only [Term.interp, ht, hs, Option.bind_some, Frame.Obj.pair, Frame.Obj.as_mk,
    Option.map_some]

/-- A typed address of the focus has an object of its type at the focus's world. -/
theorem Env.Fits.get_at {η : Env M} {Γ : Ctx} (hη : η.Fits Γ.layers)
    {w : VarSymb} {T : VarType} (h : Γ.ty w = some T) :
    ∃ x : M.frame.Dom T (η.world Γ.focus), η.get w = some ⟨_, T, x⟩ := by
  obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp h
  obtain ⟨x, hx⟩ := (hη.get w).1 T hr
  obtain ⟨x', hx'⟩ := Frame.exists_obj_of_eq
    (congrArg η.world hl) x
  exact ⟨x', by rw [hx, hx']⟩

/-- ⭐**An η-expansion's value is its address's object.** -/
theorem Term.interp_eta :
    ∀ (T : VarType) {Γ : Ctx} {η : Env M}, η.Fits Γ.layers → ∀ (w : VarSymb)
      (h : Γ.ty w = some T), Term.interp η (Term.eta T w h) = η.get w
  | .Var, _, _, _, _, _ => rfl
  | .VTypeOne, _, _, hη, _, h => by
      obtain ⟨x, hx⟩ := hη.get_at h
      rw [hx]
      rfl
  | .VTypeProd A B, _, η, hη, w, h => by
      obtain ⟨x, hx⟩ := hη.get_at h
      have h₁ : η.get (.step w .fst) = some ⟨_, A, x.1⟩ := by
        rw [Env.get_step, hx, Option.bind_some]; rfl
      have h₂ : η.get (.step w .snd) = some ⟨_, B, x.2⟩ := by
        rw [Env.get_step, hx, Option.bind_some]; rfl
      simp only [Term.eta]
      rw [Term.interp_pair ((Term.interp_eta A hη _ _).trans h₁)
        ((Term.interp_eta B hη _ _).trans h₂), hx]
      rfl
  | .VTypeBox A, Γ, η, hη, w, h => by
      obtain ⟨n, hn⟩ := hη.get_at h
      obtain ⟨hl, -⟩ := Ctx.ty_iff.mp h
      have key : ∀ v (hv : M.frame.R (η.world Γ.focus) v),
          Term.interp (η.push Γ.focus v) (Term.eta A _ (Ctx.ty_box h)) =
            some ⟨v, A, M.necEval n v hv⟩ := by
        intro v hv
        have hfit : (η.push Γ.focus v).Fits Γ.push.layers := by
          rw [Ctx.push_layers]; exact hη.push Γ.wf hv
        rw [Term.interp_eta A hfit _ _]
        exact Env.get_push_box hl hn hv
      simp only [Term.eta, Term.interp]
      rw [hn]
      exact Model.boxVal_eq n key
  | .VTypeDia A, Γ, η, hη, w, h => by
      obtain ⟨p, hp⟩ := hη.get_at h
      obtain ⟨hl, -⟩ := Ctx.ty_iff.mp h
      have key : ∀ v (he : M.posExt p v),
          Term.interp (η.push Γ.focus v) (Term.eta A _ (Ctx.ty_dia h)) =
            some ⟨v, A, M.posVal p v he⟩ := by
        intro v he
        have hfit : (η.push Γ.focus v).Fits (Γ.push.openW (.step w (.dia 1))).layers := by
          rw [Ctx.openW_layers, Ctx.push_layers]
          refine (hη.push Γ.wf (M.posExt_R p he)).openAt ?_ _
          rw [Env.get_push_dia hl hp he]
          rfl
        rw [Term.interp_eta A hfit _ _]
        exact Env.get_push_dia hl hp he
      simp only [Term.eta, Term.interp]
      rw [hp]
      exact Model.diaVal_eq p (fun v => (Env.get_push_dia_isSome' hl hp v).symm) key

end V13
