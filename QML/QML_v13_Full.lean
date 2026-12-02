import QML.QML_v13_SatFits
import QML.QML_v13_Eta

/-!
# QML v13 — every term has a value (`Model.full`)

Spec D15.  A model interprets only the combinators; that every term has a value in every fitting
environment is a theorem, proved by **compiling** terms to combinators (as v12m's
`Term.compile`, but as an existence statement, `Term.compiles`).

* A **support** (`Supp`) is a tree of addresses at the term's own layer, with their types; its
  values (`Supp.val`) form one object of the product type `Supp.ty`.
* ⭐`Term.compiles`: every term has a support and a combinator from it to the term's type, such
  that in every fitting environment the term's value is the combinator applied to the support's
  values.
* At `boxtm t`, the body's support lives one layer up, and each of its addresses is a `box` step
  from an address of this layer followed by projections (`Stack.ref_body`, K's edges).  So the
  value is `boxMap` of the body's combinator applied to the necessary tuple of those addresses
  (`BSupp.tuple`), and injectivity identifies it with the chosen value.  `diatm x t` is the same
  with `strength` and `diaMap`, `x`'s content riding along.
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Supports -/

/-- ⭐**A support**: the addresses a term reads, with their types. -/
inductive Supp : Type where
  | none
  | leaf (a : VarSymb) (A : VarType)
  | node (S₁ S₂ : Supp)

/-- The type of a support's values. -/
def Supp.ty : Supp → VarType
  | .none => .VTypeOne
  | .leaf _ A => A
  | .node S₁ S₂ => .VTypeProd S₁.ty S₂.ty

/-- Every address of the support has its type at layer `g` of the stack. -/
def Supp.Typed (L : Stack) (g : ℕ) : Supp → Prop
  | .none => True
  | .leaf a A => a.layer = g ∧ L.ref a = some A
  | .node S₁ S₂ => S₁.Typed L g ∧ S₂.Typed L g

noncomputable section

/-- ⭐**The support's values** at the world `w`. -/
def Supp.val (η : Env M) (w : M.frame.W) : (S : Supp) → Option (M.frame.Dom S.ty w)
  | .none => some PUnit.unit
  | .leaf a A => (η.get a).bind (Frame.Obj.as w A)
  | .node S₁ S₂ => (Supp.val η w S₁).bind fun x => (Supp.val η w S₂).map fun y =>
      ((x, y) : M.frame.Dom S₁.ty w × M.frame.Dom S₂.ty w)

/-- A typed support has values in a fitting environment. -/
theorem Supp.val_some [ModalSys.KEdges] {η : Env M} {L : Stack} (hη : η.Fits L) {g : ℕ} :
    ∀ {S : Supp}, S.Typed L g → ∃ x, Supp.val η (η.world g) S = some x
  | .none, _ => ⟨_, rfl⟩
  | .leaf a A, ⟨hl, hr⟩ => by
      obtain ⟨x, hx⟩ := (hη.get a).1 A hr
      have hn : a.layer.toNat = g := by rw [hl, Int.toNat_natCast]
      obtain ⟨x', hx'⟩ := Frame.exists_obj_of_eq (congrArg η.world hn) x
      rw [hx'] at hx
      exact ⟨x', by simp only [Supp.val, hx, Option.bind_some, Frame.Obj.as_mk]⟩
  | .node S₁ S₂, ⟨h₁, h₂⟩ => by
      obtain ⟨x, hx⟩ := Supp.val_some hη h₁
      obtain ⟨y, hy⟩ := Supp.val_some hη h₂
      refine ⟨((x, y) : M.frame.Dom S₁.ty _ × M.frame.Dom S₂.ty _), ?_⟩
      simp only [Supp.val, hx, hy, Option.bind_some, Option.map_some]

end

/-! ## Projection paths -/

/-- The type a path of projections reaches. -/
def VarType.projWalk : VarType → List Step → Option VarType
  | A, [] => some A
  | .VTypeProd A _, .fst :: p => VarType.projWalk A p
  | .VTypeProd _ B, .snd :: p => VarType.projWalk B p
  | _, _ :: _ => none

theorem VarType.projWalk_snoc (E : VarType) (p : List Step) (s : Step)
    (hs : s = .fst ∨ s = .snd) :
    VarType.projWalk E (p ++ [s]) = (VarType.projWalk E p).bind fun U => U.step s := by
  induction p generalizing E with
  | nil => rcases hs with rfl | rfl <;> cases E <;> simp [VarType.projWalk, VarType.step]
  | cons s₀ p ih => cases E <;> cases s₀ <;> simp [VarType.projWalk, ih]

/-- ⭐**A path of projections is a combinator**: following it from an object applies it. -/
theorem Comb.ofProjPath (M : Model.{u} σ) :
    ∀ (p : List Step) {E C : VarType}, VarType.projWalk E p = some C →
      ∃ P : Comb σ E C, ∀ (η : Env M) (b : VarSymb) (w : M.frame.W) (y : M.frame.Dom E w),
        η.get b = some ⟨w, E, y⟩ → η.get (b.ext p) = some ⟨w, C, Comb.eval M.frame M.ops P w y⟩
  | [], E, C, h => by
      simp only [VarType.projWalk, Option.some.injEq] at h
      subst h
      exact ⟨.id E, fun _ _ _ _ hb => hb⟩
  | .fst :: p, .VTypeProd A B, C, h => by
      obtain ⟨P, hP⟩ := Comb.ofProjPath M p (E := A) h
      refine ⟨.comp P .fst, fun η b w y hb => ?_⟩
      refine hP η (.step b .fst) w y.1 ?_
      rw [Env.get_step, hb, Option.bind_some]
      rfl
  | .snd :: p, .VTypeProd A B, C, h => by
      obtain ⟨P, hP⟩ := Comb.ofProjPath M p (E := B) h
      refine ⟨.comp P .snd, fun η b w y hb => ?_⟩
      refine hP η (.step b .snd) w y.2 ?_
      rw [Env.get_step, hb, Option.bind_some]
      rfl
  | .fst :: _, .Var, _, h => by cases h
  | .fst :: _, .VTypeOne, _, h => by cases h
  | .fst :: _, .VTypeBox _, _, h => by cases h
  | .fst :: _, .VTypeDia _, _, h => by cases h
  | .snd :: _, .Var, _, h => by cases h
  | .snd :: _, .VTypeOne, _, h => by cases h
  | .snd :: _, .VTypeBox _, _, h => by cases h
  | .snd :: _, .VTypeDia _, _, h => by cases h
  | .box :: _, E, _, h => by cases E <;> cases h
  | .dia :: _, E, _, h => by cases E <;> cases h
  | .here :: _, E, _, h => by cases E <;> cases h
  | .at :: _, E, _, h => by cases E <;> cases h
  | .keep :: _, E, _, h => by cases E <;> cases h
  | .back :: _, E, _, h => by cases E <;> cases h
  | .side :: _, E, _, h => by cases E <;> cases h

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
theorem Stack.ref_below_body [ModalSys.KEdges] {L : Stack} {f : ℕ} (hf : f < L.length)
    (ℓ : Layer) {u : VarSymb} {U : VarType} (h : Stack.ref (L.take (f + 1) ++ [ℓ]) u = some U)
    (hl : u.layer ≤ f) : L.ref u = some U := by
  have := Stack.ref_take h hl
  rw [Stack.take_body hf] at this
  exact (Stack.take_le _ _).ref u this

/-- ⭐**An address of a body's fresh layer** (no entries, no slots, some openings `O`) is a `box`
    or an opened `dia` step from an address of the layer below, followed by projections (K's
    edges). -/
theorem Stack.ref_body [ModalSys.KEdges] {L : Stack} {f : ℕ} (hf : f < L.length)
    {O : List VarSymb} :
    ∀ {c : VarSymb} {C : VarType}, Stack.ref (L.take (f + 1) ++ [{ opened := O }]) c = some C →
      c.layer = ((f + 1 : ℕ) : ℤ) →
      ∃ (e : VarSymb) (s : Step) (p : List Step) (E : VarType),
        c = (VarSymb.step e s).ext p ∧ e.layer = f ∧ VarType.projWalk E p = some C ∧
        ((s = .box ∧ L.ref e = some (.VTypeBox E)) ∨
          (s = .dia ∧ L.ref e = some (.VTypeDia E) ∧ VarSymb.step e .dia ∈ O))
  | .root ⟨j, n⟩, C, h, hl => by
      exfalso
      simp only [VarSymb.layer] at hl
      have hj : j = f + 1 := by omega
      subst hj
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
      rcases VarType.step_kEdges hs with rfl | rfl | rfl | rfl
      · obtain ⟨e, s', p, E, rfl, he, hw, hr⟩ :=
          Stack.ref_body hf hU (by simp only [Step.levels] at hl; omega)
        refine ⟨e, s', p ++ [.fst], E, (VarSymb.ext_step _ p .fst).symm, he, ?_, hr⟩
        rw [VarType.projWalk_snoc E p .fst (Or.inl rfl), hw]
        exact hs
      · obtain ⟨e, s', p, E, rfl, he, hw, hr⟩ :=
          Stack.ref_body hf hU (by simp only [Step.levels] at hl; omega)
        refine ⟨e, s', p ++ [.snd], E, (VarSymb.ext_step _ p .snd).symm, he, ?_, hr⟩
        rw [VarType.projWalk_snoc E p .snd (Or.inr rfl), hw]
        exact hs
      · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
        cases hs
        have hl' : u.layer = f := by simp only [Step.levels] at hl; omega
        exact ⟨u, .box, [], C, rfl, hl', by simp [VarType.projWalk],
          Or.inl ⟨rfl, Stack.ref_below_body hf _ hU (le_of_eq hl')⟩⟩
      · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
        cases hs
        have hl' : u.layer = f := by simp only [Step.levels] at hl; omega
        have hop := ho _ rfl rfl
        unfold Stack.isOpened at hop
        rw [hl', show ((f : ℤ) + Step.levels .dia) = ((f + 1 : ℕ) : ℤ) by
          simp only [Step.levels]; omega, Stack.layerAt_natCast, Stack.getElem?_body hf] at hop
        exact ⟨u, .dia, [], C, rfl, hl', by simp [VarType.projWalk],
          Or.inr ⟨rfl, Stack.ref_below_body hf _ hU (le_of_eq hl'), of_decide_eq_true hop⟩⟩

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

/-- A support of necessary objects: each address `e` stands for `e : □E`. -/
inductive BSupp : Type where
  | none
  | leaf (e : VarSymb) (E : VarType)
  | node (B₁ B₂ : BSupp)

/-- As a support. -/
def BSupp.toSupp : BSupp → Supp
  | .none => .none
  | .leaf e E => .leaf e (.VTypeBox E)
  | .node B₁ B₂ => .node B₁.toSupp B₂.toSupp

/-- The type of the values inside. -/
def BSupp.uty : BSupp → VarType
  | .none => .VTypeOne
  | .leaf _ E => E
  | .node B₁ B₂ => .VTypeProd B₁.uty B₂.uty

/-- ⭐**The necessary tuple**: necessary objects paired into one (`boxPair`, `boxUnit`). -/
def BSupp.tuple : (B : BSupp) → Comb σ B.toSupp.ty (.VTypeBox B.uty)
  | .none => .boxUnit
  | .leaf _ _ => .id _
  | .node B₁ B₂ => .comp (.boxPair _ _) (.pair (.comp B₁.tuple .fst) (.comp B₂.tuple .snd))

/-- The values inside necessary objects at a successor. -/
def BSupp.atv (M : Model.{u} σ) : (B : BSupp) → {w : M.frame.W} →
    M.frame.Dom B.toSupp.ty w → (v : M.frame.W) → M.frame.R w v → M.frame.Dom B.uty v
  | .none, _, _, _, _ => PUnit.unit
  | .leaf _ _, _, x, v, hv => M.necEval x v hv
  | .node B₁ B₂, _, x, v, hv =>
      ((BSupp.atv M B₁ (x : M.frame.Dom B₁.toSupp.ty _ × M.frame.Dom B₂.toSupp.ty _).1 v hv,
        BSupp.atv M B₂ (x : M.frame.Dom B₁.toSupp.ty _ × M.frame.Dom B₂.toSupp.ty _).2 v hv) :
        M.frame.Dom B₁.uty v × M.frame.Dom B₂.uty v)

/-- The necessary tuple's value at a successor is the tuple of values there. -/
theorem BSupp.tuple_eval (M : Model.{u} σ) :
    ∀ (B : BSupp) {w : M.frame.W} (x : M.frame.Dom B.toSupp.ty w) (v : M.frame.W)
      (hv : M.frame.R w v),
      M.necEval (Comb.eval M.frame M.ops B.tuple w x) v hv = B.atv M x v hv
  | .none, _, _, _, _ => rfl
  | .leaf _ _, _, _, _, _ => rfl
  | .node B₁ B₂, _, x, v, hv => by
      simp only [BSupp.tuple, Comb.eval]
      rw [M.necPair_eval, BSupp.tuple_eval M B₁, BSupp.tuple_eval M B₂]
      rfl

/-! ## Reading a body's support off the layer below -/

theorem Env.push_world_succ (η : Env M) (f : ℕ) (v : M.frame.W) :
    (η.push f v).world (f + 1) = v := by
  simp only [Env.push, if_neg (Nat.not_succ_le_self f)]

/-- The object at a `box` step out of the layer below, in `□`'s environment. -/
theorem Env.get_push_box {η : Env M} {f : ℕ} {e : VarSymb} (he : e.layer = f) {E : VarType}
    {x : M.frame.Nec E (η.world f)} (hx : η.get e = some ⟨η.world f, .VTypeBox E, x⟩)
    {v : M.frame.W} (hv : M.frame.R (η.world f) v) :
    (η.push f v).get (.step e .box) = some ⟨v, E, M.necEval x v hv⟩ := by
  rw [Env.get_step, Env.get_push_of_some v hx (le_of_eq he), Option.bind_some]
  have hw : (η.push f v).world (VarSymb.step e .box).layer.toNat = v := by
    rw [toNat_step_up rfl (by omega), he, Int.toNat_natCast]
    exact Env.push_world_succ η f v
  rw [hw]
  exact M.stepObj_box x hv

/-- The object at a `dia` step out of the layer below, in `□`'s environment. -/
theorem Env.get_push_dia {η : Env M} {f : ℕ} {e : VarSymb} (he : e.layer = f) {X : VarType}
    {p : M.frame.Pos X (η.world f)} (hx : η.get e = some ⟨η.world f, .VTypeDia X, p⟩)
    {v : M.frame.W} (hv : M.posExt p v) :
    (η.push f v).get (.step e .dia) = some ⟨v, X, M.posVal p v hv⟩ := by
  rw [Env.get_step, Env.get_push_of_some v hx (le_of_eq he), Option.bind_some]
  have hw : (η.push f v).world (VarSymb.step e .dia).layer.toNat = v := by
    rw [toNat_step_up rfl (by omega), he, Int.toNat_natCast]
    exact Env.push_world_succ η f v
  rw [hw]
  exact M.stepObj_dia_pos p hv

/-- An object of a typed support leaf. -/
theorem Supp.val_leaf_some {η : Env M} {w : M.frame.W} {a : VarSymb} {A : VarType}
    {x : M.frame.Dom A w} (h : Supp.val η w (.leaf a A) = some x) : η.get a = some ⟨w, A, x⟩ := by
  simp only [Supp.val] at h
  cases ha : η.get a with
  | none => rw [ha] at h; cases h
  | some o =>
      rw [ha, Option.bind_some] at h
      rw [Frame.Obj.as_some h]

/-- ⭐**A `□`-body's support**, read off necessary objects of the layer below. -/
theorem Supp.exit_box [ModalSys.KEdges] (M : Model.{u} σ) {Γ : Ctx} :
    ∀ (S' : Supp), S'.Typed Γ.push.layers (Γ.focus + 1) →
      ∃ (B : BSupp) (P : Comb σ B.uty S'.ty), B.toSupp.Typed Γ.layers Γ.focus ∧
        ∀ (η : Env M) (x : M.frame.Dom B.toSupp.ty (η.world Γ.focus)),
          Supp.val η (η.world Γ.focus) B.toSupp = some x →
          ∀ v (hv : M.frame.R (η.world Γ.focus) v),
            Supp.val (η.push Γ.focus v) v S' =
              some (Comb.eval M.frame M.ops P v (B.atv M x v hv))
  | .none, _ => ⟨.none, .id _, trivial, fun _ _ _ _ _ => rfl⟩
  | .node S₁ S₂, ⟨h₁, h₂⟩ => by
      obtain ⟨B₁, P₁, hB₁, e₁⟩ := Supp.exit_box M S₁ h₁
      obtain ⟨B₂, P₂, hB₂, e₂⟩ := Supp.exit_box M S₂ h₂
      refine ⟨.node B₁ B₂, .pair (.comp P₁ .fst) (.comp P₂ .snd), ⟨hB₁, hB₂⟩,
        fun η x hx v hv => ?_⟩
      obtain ⟨hx₁, hx₂⟩ := Supp.val_node_some hx
      simp only [Supp.val, e₁ η _ hx₁ v hv, e₂ η _ hx₂ v hv, Option.bind_some, Option.map_some]
      rfl
  | .leaf c C, ⟨hcl, hcr⟩ => by
      rw [Ctx.push_layers] at hcr
      obtain ⟨e, s, p, E, rfl, he, hw, hs⟩ := Stack.ref_body (O := []) Γ.wf hcr (by
        rw [hcl])
      rcases hs with ⟨rfl, her⟩ | ⟨-, -, hmem⟩
      · obtain ⟨P, hP⟩ := Comb.ofProjPath M p hw
        refine ⟨.leaf e E, P, ⟨he, her⟩, fun η x hx v hv => ?_⟩
        have hge := Supp.val_leaf_some hx
        have := hP (η.push Γ.focus v) (.step e .box) v (M.necEval x v hv)
          (Env.get_push_box he hge hv)
        simp only [Supp.val, this, Option.bind_some, Frame.Obj.as_mk]
        rfl
      · cases hmem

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

/-- ⭐**A `◇`-body's support**: necessary objects of the layer below, and the content of the
    possible object `x` the body is built on. -/
theorem Supp.exit_dia [ModalSys.KEdges] (M : Model.{u} σ) {Γ : Ctx} {x : VarSymb} {X : VarType}
    (hx : Γ.layers.ref x = some (.VTypeDia X)) :
    ∀ (S' : Supp), S'.Typed (Γ.push.openW (.step x .dia)).layers (Γ.focus + 1) →
      ∃ (B : BSupp) (P : Comb σ (.VTypeProd B.uty X) S'.ty), B.toSupp.Typed Γ.layers Γ.focus ∧
        ∀ (η : Env M) (xb : M.frame.Dom B.toSupp.ty (η.world Γ.focus)),
          Supp.val η (η.world Γ.focus) B.toSupp = some xb →
          ∀ (p : M.frame.Pos X (η.world Γ.focus)),
          η.get x = some ⟨η.world Γ.focus, .VTypeDia X, p⟩ →
          ∀ v (he : M.posExt p v),
            Supp.val (η.push Γ.focus v) v S' =
              some (Comb.eval M.frame M.ops P v
                ((B.atv M xb v (M.posExt_R p he), M.posVal p v he) :
                  M.frame.Dom B.uty v × M.frame.Dom X v))
  | .none, _ => ⟨.none, .unit _, trivial, fun _ _ _ _ _ _ _ => rfl⟩
  | .node S₁ S₂, ⟨h₁, h₂⟩ => by
      obtain ⟨B₁, P₁, hB₁, e₁⟩ := Supp.exit_dia M hx S₁ h₁
      obtain ⟨B₂, P₂, hB₂, e₂⟩ := Supp.exit_dia M hx S₂ h₂
      refine ⟨.node B₁ B₂,
        .pair (.comp P₁ (.pair (.comp .fst .fst) .snd)) (.comp P₂ (.pair (.comp .snd .fst) .snd)),
        ⟨hB₁, hB₂⟩, fun η xb hxb p hp v he => ?_⟩
      obtain ⟨hx₁, hx₂⟩ := Supp.val_node_some hxb
      simp only [Supp.val, e₁ η _ hx₁ p hp v he, e₂ η _ hx₂ p hp v he, Option.bind_some,
        Option.map_some]
      rfl
  | .leaf c C, ⟨hcl, hcr⟩ => by
      have hfl := Γ.wf
      rw [Ctx.openW_layers, Ctx.push_layers,
        show (Γ.push).focus = Γ.focus + 1 from rfl, Stack.openAt_body hfl] at hcr
      obtain ⟨e, s, p, E, rfl, he, hw, hs⟩ := Stack.ref_body (O := [VarSymb.step x .dia]) hfl
        hcr (by rw [hcl])
      rcases hs with ⟨rfl, her⟩ | ⟨rfl, her, hmem⟩
      · obtain ⟨P, hP⟩ := Comb.ofProjPath M p hw
        refine ⟨.leaf e E, .comp P .fst, ⟨he, her⟩, fun η xb hxb q hq v hv => ?_⟩
        have hge := Supp.val_leaf_some hxb
        have := hP (η.push Γ.focus v) (.step e .box) v (M.necEval xb v (M.posExt_R q hv))
          (Env.get_push_box he hge _)
        simp only [Supp.val, this, Option.bind_some, Frame.Obj.as_mk]
        rfl
      · simp only [List.mem_singleton, VarSymb.step.injEq, and_true] at hmem
        subst hmem
        rw [hx] at her
        cases her
        obtain ⟨P, hP⟩ := Comb.ofProjPath M p hw
        refine ⟨.none, .comp P .snd, trivial, fun η xb _ q hq v hv => ?_⟩
        have := hP (η.push Γ.focus v) (.step e .dia) v (M.posVal q v hv)
          (Env.get_push_dia he hq hv)
        simp only [Supp.val, this, Option.bind_some, Frame.Obj.as_mk]
        rfl

/-! ## Compiling terms -/

theorem Frame.Obj.mk_inj {F : Frame.{u} σ} {w : F.W} {T : VarType} {a b : F.Dom T w}
    (h : (⟨w, T, a⟩ : F.Obj) = ⟨w, T, b⟩) : a = b := by
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
  exact h

mutual
  /-- Function applications compile: a support, and the combinator of the remaining arguments. -/
  theorem Func.compiles [ModalSys.KEdges] (M : Model.{u} σ) : ∀ {Γ : Ctx} {n : ℕ}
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
      values (K's edges). -/
  theorem Term.compiles [ModalSys.KEdges] (M : Model.{u} σ) : ∀ {Γ : Ctx} {T : VarType}
      (t : Term σ Γ T), ∃ (S : Supp) (G : Comb σ S.ty T), S.Typed Γ.layers Γ.focus ∧
        ∀ (η : Env M), η.Fits Γ.layers → ∀ (w : M.frame.W) (x : M.frame.Dom S.ty w),
          w = η.world Γ.focus → Supp.val η w S = some x →
          Term.interp η t = some ⟨w, T, Comb.eval M.frame M.ops G w x⟩
    | Γ, _, .var v hv => by
        obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp hv
        exact ⟨.leaf v .Var, .id _, ⟨hl, hr⟩, fun η _ w x _ hx => Supp.val_leaf_some hx⟩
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
        obtain ⟨B, P, hB, hex⟩ := Supp.exit_box M S' hS'
        refine ⟨B.toSupp, .comp (.boxMap (.comp G' P)) B.tuple, hB, fun η hη w x hw hx => ?_⟩
        subst hw
        set n₀ := Comb.eval M.frame M.ops (.comp (.boxMap (.comp G' P)) B.tuple) _ x
        have key : ∀ v (hv : M.frame.R (η.world Γ.focus) v),
            Term.interp (η.push Γ.focus v) s = some ⟨v, A, M.necEval n₀ v hv⟩ := by
          intro v hv
          have hfit : (η.push Γ.focus v).Fits Γ.push.layers := by
            rw [Ctx.push_layers]; exact hη.push Γ.wf hv
          rw [e' (η.push Γ.focus v) hfit v _ (Env.push_world_succ η _ v).symm (hex η x hx v hv)]
          simp only [n₀, Comb.eval]
          rw [M.necMap_eval, BSupp.tuple_eval]
          rfl
        have hc : ∃ n : M.frame.Nec A (η.world Γ.focus), ∀ v (hv : M.frame.R _ v),
            Term.interp (η.push Γ.focus v) s = some ⟨v, A, M.necEval n v hv⟩ := ⟨n₀, key⟩
        simp only [Term.interp, Model.boxVal]
        rw [dif_pos hc]
        congr 3
        refine M.nec_inj fun v hv => Frame.Obj.mk_inj (Option.some.inj ?_)
        rw [← hc.choose_spec v hv, key v hv]
    | Γ, _, .diatm (A := A) x hx s => by
        obtain ⟨X, hX⟩ := hx
        obtain ⟨hxl, hxr⟩ := Ctx.ty_iff.mp hX
        obtain ⟨S', G', hS', e'⟩ := Term.compiles M s
        obtain ⟨B, P, hB, hex⟩ := Supp.exit_dia M hxr S' hS'
        refine ⟨.node B.toSupp (.leaf x (.VTypeDia X)),
          .comp (.diaMap (.comp G' P)) (.comp (.strength _ _) (.pair (.comp B.tuple .fst) .snd)),
          ⟨hB, hxl, hxr⟩, fun η hη w xx hw hxx => ?_⟩
        subst hw
        obtain ⟨hxb, hxp⟩ := Supp.val_node_some hxx
        have hgx := Supp.val_leaf_some hxp
        set p : M.frame.Pos X (η.world Γ.focus) := xx.2
        set q₀ := Comb.eval M.frame M.ops
          (.comp (.diaMap (.comp G' P)) (.comp (.strength _ _) (.pair (.comp B.tuple .fst) .snd)))
          _ xx
        have hext : ∀ v, M.posExt q₀ v ↔ M.posExt p v := fun v => by
          simp only [q₀, Comb.eval]
          rw [M.posMap_ext, M.posStrength_ext]
        have key : ∀ v (he : M.posExt p v), Term.interp (η.push Γ.focus v) s =
            some ⟨v, A, Comb.eval M.frame M.ops G' v (Comb.eval M.frame M.ops P v
              ((B.atv M xx.1 v (M.posExt_R p he), M.posVal p v he) :
                M.frame.Dom B.uty v × M.frame.Dom X v))⟩ := by
          intro v he
          have hR := M.posExt_R p he
          have hfit : (η.push Γ.focus v).Fits (Γ.push.openW (.step x .dia)).layers := by
            rw [Ctx.openW_layers, Ctx.push_layers]
            refine (hη.push Γ.wf hR).openAt ?_ _
            rw [Env.get_push_dia (by rw [hxl]) hgx he]
            rfl
          exact e' (η.push Γ.focus v) hfit v _ (Env.push_world_succ η _ v).symm
            (hex η xx.1 hxb p hgx v he)
        have hval : ∀ v (hv : M.posExt q₀ v), Term.interp (η.push Γ.focus v) s =
            some ⟨v, A, M.posVal q₀ v hv⟩ := by
          intro v hv
          rw [key v ((hext v).mp hv)]
          simp only [q₀, Comb.eval]
          rw [M.posMap_val, Comb.eval, M.posStrength_val]
          simp only [BSupp.tuple_eval]
          rfl
        have hc : ∃ q : M.frame.Pos A (η.world Γ.focus), (∀ v, M.posExt q v ↔ M.posExt p v) ∧
            ∀ v (hv : M.posExt q v), Term.interp (η.push Γ.focus v) s =
              some ⟨v, A, M.posVal q v hv⟩ := ⟨q₀, hext, hval⟩
        simp only [Term.interp, hgx, Model.diaVal]
        rw [dif_pos hc]
        congr 3
        refine M.pos_inj (fun v => (hc.choose_spec.1 v).trans (hext v).symm)
          fun v hq h₀ => Frame.Obj.mk_inj (Option.some.inj ?_)
        rw [← hc.choose_spec.2 v hq, hval v h₀]
end

/-- ⭐**Every model gives every term a value** in every fitting environment (K's edges): the
    combinators make `Model.Full` a theorem. -/
theorem Model.full [ModalSys.KEdges] (M : Model.{u} σ) : M.Full := by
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
theorem Env.Fits.get_at [ModalSys.KEdges] {η : Env M} {Γ : Ctx} (hη : η.Fits Γ.layers)
    {w : VarSymb} {T : VarType} (h : Γ.ty w = some T) :
    ∃ x : M.frame.Dom T (η.world Γ.focus), η.get w = some ⟨_, T, x⟩ := by
  obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp h
  obtain ⟨x, hx⟩ := (hη.get w).1 T hr
  obtain ⟨x', hx'⟩ := Frame.exists_obj_of_eq
    (congrArg η.world (show w.layer.toNat = Γ.focus by rw [hl, Int.toNat_natCast])) x
  exact ⟨x', by rw [hx, hx']⟩

/-- ⭐**An η-expansion's value is its address's object.** -/
theorem Term.interp_eta [ModalSys.KEdges] :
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
      have hc : ∃ m : M.frame.Nec A (η.world Γ.focus), ∀ v (hv : M.frame.R _ v),
          Term.interp (η.push Γ.focus v) (Term.eta A _ (Ctx.ty_box h)) =
            some ⟨v, A, M.necEval m v hv⟩ := ⟨n, key⟩
      simp only [Term.eta, Term.interp, Model.boxVal]
      rw [dif_pos hc, hn]
      congr 3
      exact M.nec_inj fun v hv =>
        Frame.Obj.mk_inj (Option.some.inj ((hc.choose_spec v hv).symm.trans (key v hv)))
  | .VTypeDia A, Γ, η, hη, w, h => by
      obtain ⟨p, hp⟩ := hη.get_at h
      obtain ⟨hl, -⟩ := Ctx.ty_iff.mp h
      have key : ∀ v (he : M.posExt p v),
          Term.interp (η.push Γ.focus v) (Term.eta A _ (Ctx.ty_dia h)) =
            some ⟨v, A, M.posVal p v he⟩ := by
        intro v he
        have hfit : (η.push Γ.focus v).Fits (Γ.push.openW (.step w .dia)).layers := by
          rw [Ctx.openW_layers, Ctx.push_layers]
          refine (hη.push Γ.wf (M.posExt_R p he)).openAt ?_ _
          rw [Env.get_push_dia hl hp he]
          rfl
        rw [Term.interp_eta A hfit _ _]
        exact Env.get_push_dia hl hp he
      have hc : ∃ q : M.frame.Pos A (η.world Γ.focus), (∀ v, M.posExt q v ↔ M.posExt p v) ∧
          ∀ v (hv : M.posExt q v),
            Term.interp (η.push Γ.focus v) (Term.eta A _ (Ctx.ty_dia h)) =
              some ⟨v, A, M.posVal q v hv⟩ := ⟨p, fun _ => Iff.rfl, key⟩
      simp only [Term.eta, Term.interp, hp, Model.diaVal]
      rw [dif_pos hc]
      congr 3
      exact M.pos_inj hc.choose_spec.1 fun v hq hp' =>
        Frame.Obj.mk_inj (Option.some.inj ((hc.choose_spec.2 v hq).symm.trans (key v hp')))

end V13
