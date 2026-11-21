import QML.QML_v12m_OGLift

/-!
# QML v12m — the `◇⁰` model on the growing tree: frame, carriers and the model

The end-state canonical model for T and 4 with `Opt` (docs §12.56, step 3), as `GCanonModel` and
`GCanonLift` for the growing tree and M2's `modelT` for the box view:

* the **frame** (`ogframe`): the worlds ever born, paths for arrows (`garrows`: the empty path
  is the identity, T), the root as the actual world, serial under D (`gserial`);
* the **carriers** are the definable raw objects (`OGDefinable`), the function algebra acts by
  `ograwEval` (`ogops`, `ogeval_toDom`);
* ⭐`ogmodel`: no shapes, no `Ret`, no root possibilities (`RootPoss` is empty), `Ind` is
  equality.  `necDup_eval` and `posKeep_full` hold by definition.

Strong T and strong 4's `◇`-lift are not yet covered (`ModalSys.OGWeak`, a scope assumption;
4d); the `□`-lift is `og_keepLift` (`QML_v12m_OGLift`).  Strong D
holds through the bridge (`ogposSerial`).
-/

namespace V12M

set_option linter.unusedSectionVars false

/-- **Scope of the `◇⁰` model on the growing tree** (docs §12.56, §12.58): strong T off, and
    strong 4's `◇`-lift off (4d-B and 4d-A2 build them; the `□`-lift is `og_keepLift`). -/
class ModalSys.OGWeak [ModalSys] : Prop where
  noTS : ModalSys.TStrong = false
  noTSW : ModalSys.TStrongW = false
  noFSW : ModalSys.FourStrongW = false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable (hT : ModalSys.T = true) (hO : ModalSys.Opt = true) (hM₀ : Theory.IsMCS M₀)

omit [ModalSys.NoArrowWit] in
/-- With `Opt` on, a flag that turns it off is absurd (M2's `ModalSys.opt_absurd`, which sits on
    `NoFourO`'s files). -/
theorem og_absurd (hO : ModalSys.Opt = true) (h : ModalSys.Opt = false) : False := by
  rw [hO] at h
  cases h

/-! ## Definable objects -/

variable {hT hO hM₀}

theorem ogden_var_cls {s : GW hF M₀} {i : ℕ} :
    ∀ (t : Term σ (ctxOfE (glat s i)) .Var .var),
      ogden hT hO hM₀ s i (Ctx.Le.refl _) t = (ogw hM₀ s).cls i t
  | .var _ _ => rfl
  | .func f => by
      change (ogw hM₀ s).cls i (Term.mono (Ctx.Le.refl _) (.func f)) = _
      rw [Term.mono_refl]

theorem ogdefinable_var {s : GW hF M₀} (d : (ogw hM₀ s).D) : OGDefinable hT hO hM₀ .Var s d :=
  Quotient.inductionOn d fun p => ⟨p.1, .var, p.2, ogden_var_cls p.2⟩

theorem ogdefinable_unit {s : GW hF M₀} (o : OGRDom hM₀ .VTypeOne s) :
    OGDefinable hT hO hM₀ .VTypeOne s o :=
  ⟨0, .one, .unit, rfl⟩

theorem ogdefinable_fst {A C : VarType} {s : GW hF M₀} {o : OGRDom hM₀ (.VTypeProd A C) s}
    (h : OGDefinable hT hO hM₀ (.VTypeProd A C) s o) : OGDefinable hT hO hM₀ A s o.1 := by
  obtain ⟨i, a, t, rfl⟩ := h
  cases t with
  | pair u _ => exact ⟨i, _, u, rfl⟩

theorem ogdefinable_snd {A C : VarType} {s : GW hF M₀} {o : OGRDom hM₀ (.VTypeProd A C) s}
    (h : OGDefinable hT hO hM₀ (.VTypeProd A C) s o) : OGDefinable hT hO hM₀ C s o.2 := by
  obtain ⟨i, a, t, rfl⟩ := h
  cases t with
  | pair _ u => exact ⟨i, _, u, rfl⟩

theorem ogdefinable_pair {A C : VarType} {s : GW hF M₀} {o₁ : OGRDom hM₀ A s}
    {o₂ : OGRDom hM₀ C s} (h₁ : OGDefinable hT hO hM₀ A s o₁)
    (h₂ : OGDefinable hT hO hM₀ C s o₂) :
    OGDefinable hT hO hM₀ (.VTypeProd A C) s ((o₁, o₂) : OGRDom hM₀ (.VTypeProd A C) s) := by
  obtain ⟨i₁, a₁, t₁, rfl⟩ := h₁
  obtain ⟨i₂, a₂, t₂, rfl⟩ := h₂
  refine ⟨max i₁ i₂, _, .pair ((ogw hM₀ s).liftT (le_max_left _ _) t₁)
    ((ogw hM₀ s).liftT (le_max_right _ _) t₂), Prod.ext ?_ ?_⟩
  · change ogden hT hO hM₀ s _ _ (Term.mono _ t₁) = _
    rw [ogden_mono]
    exact ogden_congr _ _ _ _ _ _
  · change ogden hT hO hM₀ s _ _ (Term.mono _ t₂) = _
    rw [ogden_mono]
    exact ogden_congr _ _ _ _ _ _

theorem ogdefinable_box_apply {A : VarType} {s : GW hF M₀} {o : OGRDom hM₀ (.VTypeBox A) s}
    (h : OGDefinable hT hO hM₀ (.VTypeBox A) s o) (a : GAcc hF M₀ s) :
    OGDefinable hT hO hM₀ A a.1 (o a) := by
  obtain ⟨i, _, t, rfl⟩ := h
  cases t with
  | boxtm b => exact ogdefinable_den _ _

theorem ogdefinable_dia_apply {A : VarType} {s : GW hF M₀} {o : OGRDom hM₀ (.VTypeDia A) s}
    (h : OGDefinable hT hO hM₀ (.VTypeDia A) s o) (a : o.1) :
    OGDefinable hT hO hM₀ A a.1.1 (o.2 a) := by
  obtain ⟨i, _, t, rfl⟩ := h
  cases t with
  | diatm x hx b => exact ogdefinable_den _ _

/-! ## The frame -/

variable (hT hO hM₀)

variable (hF) in
/-- ⭐The `◇⁰` canonical frame on the growing tree: paths for arrows, the root as the actual
    world; B and 5 leave `Opt` off. -/
noncomputable def ogframe : Frame.{0, 0} σ where
  toArrows := garrows hF M₀
  actual := groot hF M₀
  serial := fun hD s => gserial hM₀ hD s
  symm := fun hB => (og_absurd hO (ModalSys.noOpt_of_B hB)).elim
  homeUnique := fun _ => ⟨fun _ _ => rfl⟩
  side := fun hV => (og_absurd hO (ModalSys.noOpt_of_Five hV)).elim
  side_inj := fun hV => (og_absurd hO (ModalSys.noOpt_of_Five hV)).elim
  side_side := fun hV => (og_absurd hO (ModalSys.noOpt_of_Five hV)).elim
  trans_side := fun _ hV => (og_absurd hO (ModalSys.noOpt_of_Five hV)).elim
  side_trans := fun _ hV => (og_absurd hO (ModalSys.noOpt_of_Five hV)).elim
  side_refl := fun _ hV => (og_absurd hO (ModalSys.noOpt_of_Five hV)).elim
  side_loop := fun _ hV => (og_absurd hO (ModalSys.noOpt_of_Five hV)).elim
  D s := (ogw hM₀ s).D
  Nec A s := {o : OGRDom hM₀ (.VTypeBox A) s // OGDefinable hT hO hM₀ (.VTypeBox A) s o}
  Pos A s := {o : OGRDom hM₀ (.VTypeDia A) s // OGDefinable hT hO hM₀ (.VTypeDia A) s o}
  funcInterp f s args := (ogw hM₀ s).canonFunc f args

/-- A definable raw object as a frame object. -/
def ogtoDom : (A : VarType) → (s : GW hF M₀) → (o : OGRDom hM₀ A s) →
    OGDefinable hT hO hM₀ A s o → (ogframe hF hT hO hM₀).Dom A s
  | .Var, _, o, _ => o
  | .VTypeOne, _, _, _ => PUnit.unit
  | .VTypeProd A C, s, o, h =>
      (ogtoDom A s o.1 (ogdefinable_fst h), ogtoDom C s o.2 (ogdefinable_snd h))
  | .VTypeBox A, s, o, h =>
      (Subtype.mk o h :
        {o : OGRDom hM₀ (.VTypeBox A) s // OGDefinable hT hO hM₀ (.VTypeBox A) s o})
  | .VTypeDia A, s, o, h =>
      (Subtype.mk o h :
        {o : OGRDom hM₀ (.VTypeDia A) s // OGDefinable hT hO hM₀ (.VTypeDia A) s o})

/-- A frame object as a raw object. -/
def ogfromDom : (A : VarType) → (s : GW hF M₀) → (ogframe hF hT hO hM₀).Dom A s →
    OGRDom hM₀ A s
  | .Var, _, d => d
  | .VTypeOne, _, _ => PUnit.unit
  | .VTypeProd A C, s, d =>
      (ogfromDom A s
          (d : (ogframe hF hT hO hM₀).Dom A s × (ogframe hF hT hO hM₀).Dom C s).1,
        ogfromDom C s
          (d : (ogframe hF hT hO hM₀).Dom A s × (ogframe hF hT hO hM₀).Dom C s).2)
  | .VTypeBox A, s, d =>
      (d : {o : OGRDom hM₀ (.VTypeBox A) s // OGDefinable hT hO hM₀ (.VTypeBox A) s o}).1
  | .VTypeDia A, s, d =>
      (d : {o : OGRDom hM₀ (.VTypeDia A) s // OGDefinable hT hO hM₀ (.VTypeDia A) s o}).1

theorem ogdefinable_fromDom : ∀ (A : VarType) (s : GW hF M₀)
    (d : (ogframe hF hT hO hM₀).Dom A s), OGDefinable hT hO hM₀ A s (ogfromDom hT hO hM₀ A s d)
  | .Var, _, d => ogdefinable_var d
  | .VTypeOne, _, _ => ogdefinable_unit _
  | .VTypeProd A C, s, d =>
      ogdefinable_pair
        (ogdefinable_fromDom A s
          (d : (ogframe hF hT hO hM₀).Dom A s × (ogframe hF hT hO hM₀).Dom C s).1)
        (ogdefinable_fromDom C s
          (d : (ogframe hF hT hO hM₀).Dom A s × (ogframe hF hT hO hM₀).Dom C s).2)
  | .VTypeBox A, s, d =>
      (d : {o : OGRDom hM₀ (.VTypeBox A) s // OGDefinable hT hO hM₀ (.VTypeBox A) s o}).2
  | .VTypeDia A, s, d =>
      (d : {o : OGRDom hM₀ (.VTypeDia A) s // OGDefinable hT hO hM₀ (.VTypeDia A) s o}).2

theorem ogfromDom_toDom : ∀ (A : VarType) (s : GW hF M₀) (o : OGRDom hM₀ A s)
    (h : OGDefinable hT hO hM₀ A s o), ogfromDom hT hO hM₀ A s (ogtoDom hT hO hM₀ A s o h) = o
  | .Var, _, _, _ => rfl
  | .VTypeOne, _, _, _ => rfl
  | .VTypeProd A C, s, o, h =>
      Prod.ext (ogfromDom_toDom A s o.1 (ogdefinable_fst h))
        (ogfromDom_toDom C s o.2 (ogdefinable_snd h))
  | .VTypeBox _, _, _, _ => rfl
  | .VTypeDia _, _, _, _ => rfl

theorem ogtoDom_fromDom : ∀ (A : VarType) (s : GW hF M₀) (d : (ogframe hF hT hO hM₀).Dom A s),
    ogtoDom hT hO hM₀ A s (ogfromDom hT hO hM₀ A s d) (ogdefinable_fromDom hT hO hM₀ A s d) = d
  | .Var, _, _ => rfl
  | .VTypeOne, _, _ => rfl
  | .VTypeProd A C, s, d =>
      Prod.ext
        (ogtoDom_fromDom A s
          (d : (ogframe hF hT hO hM₀).Dom A s × (ogframe hF hT hO hM₀).Dom C s).1)
        (ogtoDom_fromDom C s
          (d : (ogframe hF hT hO hM₀).Dom A s × (ogframe hF hT hO hM₀).Dom C s).2)
  | .VTypeBox _, _, _ => rfl
  | .VTypeDia _, _, _ => rfl

variable {hT hO hM₀}

theorem ogtoDom_inj {A : VarType} {s : GW hF M₀} {o o' : OGRDom hM₀ A s}
    {h : OGDefinable hT hO hM₀ A s o} {h' : OGDefinable hT hO hM₀ A s o'}
    (e : ogtoDom hT hO hM₀ A s o h = ogtoDom hT hO hM₀ A s o' h') : o = o' := by
  rw [← ogfromDom_toDom hT hO hM₀ A s o h, ← ogfromDom_toDom hT hO hM₀ A s o' h', e]

theorem ogtoDom_congr {A : VarType} {s : GW hF M₀} {o o' : OGRDom hM₀ A s} (e : o = o')
    (h : OGDefinable hT hO hM₀ A s o) (h' : OGDefinable hT hO hM₀ A s o') :
    ogtoDom hT hO hM₀ A s o h = ogtoDom hT hO hM₀ A s o' h' := by
  subst e
  rfl

variable (hT hO hM₀)

/-- Evaluation of necessary objects. -/
def ognecEval {A : VarType} {s : GW hF M₀} (n : (ogframe hF hT hO hM₀).Nec A s) :
    (ogframe hF hT hO hM₀).NecSec A s :=
  fun a => ogtoDom hT hO hM₀ A a.1 (n.1 a) (ogdefinable_box_apply n.2 a)

/-- Evaluation of possible objects. -/
def ogposEval {A : VarType} {s : GW hF M₀} (p : (ogframe hF hT hO hM₀).Pos A s) :
    (ogframe hF hT hO hM₀).PosSec A s :=
  ⟨p.1.1, fun a => ogtoDom hT hO hM₀ A a.1.1 (p.1.2 a) (ogdefinable_dia_apply p.2 a)⟩

theorem ognecEval_injective {A : VarType} {s : GW hF M₀} :
    Function.Injective (ognecEval hT hO hM₀ (A := A) (s := s)) := by
  intro n n' h
  apply Subtype.ext
  funext a
  exact ogtoDom_inj (congrFun h a)

theorem ogposEval_injective {A : VarType} {s : GW hF M₀} :
    Function.Injective (ogposEval hT hO hM₀ (A := A) (s := s)) := by
  rintro ⟨⟨E, c⟩, hp⟩ ⟨⟨E', c'⟩, hp'⟩ h
  obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.mp h
  have hc' := eq_of_heq hc
  apply Subtype.ext
  exact congrArg (Sigma.mk E) (funext fun a => ogtoDom_inj (congrFun hc' a))

variable (hF) in
/-- The function algebra on the carriers: `extract` along the identity path, `dup` along the
    composite, `dkeep` by pulling the extent back. -/
noncomputable def ogops : (ogframe hF hT hO hM₀).Ops where
  necMap g n := ⟨ograwEval hM₀ (.boxMap g) _ n.1, ogdefinable_rawEval (.boxMap g) n.2⟩
  necPair a b := ⟨ograwEval hM₀ (.boxPair _ _) _
      ((a.1, b.1) : OGRDom hM₀ (.VTypeProd (.VTypeBox _) (.VTypeBox _)) _),
    ogdefinable_rawEval (.boxPair _ _) (ogdefinable_pair a.2 b.2)⟩
  necUnit := ⟨ograwEval hM₀ .boxUnit _ (PUnit.unit : OGRDom hM₀ .VTypeOne _),
    ogdefinable_rawEval .boxUnit (ogdefinable_unit _)⟩
  posMap g p := ⟨ograwEval hM₀ (.diaMap g) _ p.1, ogdefinable_rawEval (.diaMap g) p.2⟩
  posStrength n p := ⟨ograwEval hM₀ (.strength _ _) _
      ((n.1, p.1) : OGRDom hM₀ (.VTypeProd (.VTypeBox _) (.VTypeDia _)) _),
    ogdefinable_rawEval (.strength _ _) (ogdefinable_pair n.2 p.2)⟩
  necExtract hT' n := ogtoDom hT hO hM₀ _ _ (ograwEval hM₀ (.extract hT') _ n.1)
    (ogdefinable_rawEval (.extract hT') n.2)
  necDup hF' n := ⟨ograwEval hM₀ (.dup hF') _ n.1, ogdefinable_rawEval (.dup hF') n.2⟩
  posKeep hF' p := ⟨ograwEval hM₀ (.dkeep hF') _ p.1, ogdefinable_rawEval (.dkeep hF') p.2⟩
  posSide hV := (og_absurd hO (ModalSys.noOpt_of_Five hV)).elim

/-- ⭐Evaluating a map on a frame object is evaluating it on the raw object. -/
theorem ogeval_toDom : ∀ {A C : VarType} (g : GFunc σ A C) (s : GW hF M₀) (o : OGRDom hM₀ A s)
    (h : OGDefinable hT hO hM₀ A s o),
    GFunc.eval (ogops hF hT hO hM₀) g s (ogtoDom hT hO hM₀ A s o h) =
      ogtoDom hT hO hM₀ C s (ograwEval hM₀ g s o) (ogdefinable_rawEval g h)
  | _, _, .id _, _, _, _ => rfl
  | _, _, .comp g f, s, o, h =>
      (congrArg (GFunc.eval (ogops hF hT hO hM₀) g s) (ogeval_toDom f s o h)).trans
        (ogeval_toDom g s _ _)
  | _, _, .fst, _, _, _ => rfl
  | _, _, .snd, _, _, _ => rfl
  | _, _, .pair f g, s, o, h => Prod.ext (ogeval_toDom f s o h) (ogeval_toDom g s o h)
  | _, _, .unit _, _, _, _ => rfl
  | _, _, .func f args, s, o, h =>
      congrArg ((ogw hM₀ s).canonFunc f) (funext fun k => ogeval_toDom (args k) s o h)
  | _, _, .boxMap _, _, _, _ => rfl
  | _, _, .boxPair _ _, _, _, _ => rfl
  | _, _, .boxUnit, _, _, _ => rfl
  | _, _, .diaMap _, _, _, _ => rfl
  | _, _, .strength _ _, _, _, _ => rfl
  | _, _, .extract _, _, _, _ => rfl
  | _, _, .dup _, _, _, _ => rfl
  | _, _, .dkeep _, _, _, _ => rfl

/-! ## Strong D -/

/-- ⭐**Strong D's law**: the axiom's Henkin witness is a possible term `◇_x u`; through the bridge
    `◇_x ⊤` is `¬□¬◇⁰ᵀ_{x.keep} ⊤`, whose `□`-failure child (`glex`) has the kept witness
    identity-present, so it is in the extent. -/
theorem ogposSerial (hDS : ModalSys.DStrongW = true) (s : GW hF M₀) :
    ∃ p : (ogframe hF hT hO hM₀).Pos .VTypeOne s, Nonempty (ogposEval hT hO hM₀ p).1 := by
  have hax : (WFF.somePoss : WFF σ ((ogw hM₀ s).ctx 0) 0) ∈ (ogw hM₀ s).M 0 :=
    BWorld.mem_of_provable (Δ := []) (fun _ h => by simp at h) ⟨Proof.D_ex hDS⟩
  obtain ⟨j, _, _, t, hmem⟩ := (ogw hM₀ s).exW_term hax
  match t with
  | .diatm x hx u =>
      obtain ⟨X, hX⟩ := id hx
      have hd : WFF.dia x ⟨X, hX⟩ .top ∈ (ogw hM₀ s).M j := by
        have e : (WFF.instantiate Ctx.NoSlots.slots (Term.diatm x hx u)
            (WFF.mono (((ogw hM₀ s).le (Nat.zero_le j)).insert (.bnd 0)
              (.VTypeDia .VTypeOne))
              (.dia (.root (.bnd 0)) ⟨.VTypeOne, Ctx.ref_insert_root _ (.bnd 0) _⟩ .top))) =
            WFF.dia x ⟨X, hX⟩ .top := rfl
        rw [← e]
        exact hmem
      have hk : ModalSys.keepOpt = true := by
        simp [ModalSys.keepOpt, ModalSys.keepOnly, hT, hF, hO]
      have hb := BWorld.mem_of_provable (w := ogw hM₀ s) (Δ := [_])
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hd)
        ⟨Proof.conv (WFF.diaOpt_ident hO hk x ⟨X, hX⟩ .top)
          (Proof.dia_opt hO x ⟨X, hX⟩ (Proof.lookup List.mem_cons_self))⟩
      obtain ⟨t', ⟨c, hc⟩, -, hneg⟩ := glex hM₀ s j _ (((ogw hM₀ s).mcs j).neg_mem_iff.mp hb)
      have hR : GR s t' := ⟨[c], pathOk_cons, hc⟩
      obtain ⟨Z, hZ⟩ := kw_decl hM₀ s t' [c] hc j ⟨X, hX⟩
      refine ⟨⟨ogden hT hO hM₀ s j (Ctx.Le.refl _) (.diatm x hx u), ogdefinable_den _ _⟩,
        ⟨⟨⟨t', ⟨hR⟩⟩, ?_⟩⟩⟩
      exact (ogden_diatm_mem (hM₀ := hM₀) (Ctx.Le.refl _) x hx u t' hR [c] hc).mpr
        ⟨_, Z, hZ, Classical.byContradiction fun h => ((ogw hM₀ t').mcs _).neg_mem_iff.mp hneg
          (((ogw hM₀ t').mcs _).neg_mem_iff.mpr h)⟩

/-! ## The model -/

/-- No root possibilities: none is kept. -/
def ogRootKeep (_ : ModalSys.Four = true) {s : (ogframe hF hT hO hM₀).W} (r : PEmpty.{1})
    (_ : (ogframe hF hT hO hM₀).Acc s) : PEmpty.{1} :=
  r.elim

variable [ModalSys.OGWeak]

variable (hF) in
/-- ⭐**The `◇⁰` canonical model on the growing tree** (T and 4 with `Opt`; D in either strength,
    strong T and 4 not yet, `ModalSys.OGWeak`).  No shapes, no `Ret`, no root
    possibilities; `Ind` is equality; `necDup_eval` and `posKeep_full` hold by definition. -/
noncomputable def ogmodel : Model.{0, 0} σ where
  frame := ogframe hF hT hO hM₀
  relInterp r s args := (ogw hM₀ s).canonRel r args
  necEval := ognecEval hT hO hM₀
  nec_inj := fun h => ognecEval_injective hT hO hM₀ h
  RootPoss _ := PEmpty
  rootKeep := fun hF {_} r a p => .root (ogRootKeep hT hO hM₀ hF r a) p
  rootKeepLaws := Arrows.RootKeepLaws.ofRoot (F := (ogframe hF hT hO hM₀).toArrows)
    (Root := fun _ => PEmpty) (ogRootKeep hT hO hM₀)
    (fun _ {_} r _ _ => r.elim) (fun _ _ {_} r => r.elim)
  posFull p := (ogposEval hT hO hM₀ p,
    fun hS => (og_absurd hO (ModalSys.noOpt_of_shaped hS)).elim)
  posFull_inj := fun h => ogposEval_injective hT hO hM₀ (congrArg Prod.fst h)
  posShape_wf := fun hS => (og_absurd hO (ModalSys.noOpt_of_shaped hS)).elim
  ops := ogops hF hT hO hM₀
  necMap_eval g _ a := (ogeval_toDom hT hO hM₀ g a.1 _ _).symm
  necPair_eval _ _ _ := rfl
  posMap_full g _ := Prod.ext
    (congrArg (Sigma.mk _) (funext fun a => (ogeval_toDom hT hO hM₀ g a.1.1 _ _).symm))
    (funext fun hS => (og_absurd hO (ModalSys.noOpt_of_shaped hS)).elim)
  posStrength_full _ _ := Prod.ext rfl
    (funext fun hS => (og_absurd hO (ModalSys.noOpt_of_shaped hS)).elim)
  necExtract_eval _ _ := rfl
  necDup_eval _ _ _ _ := rfl
  keepLift := by
    intro _ T hl w a o
    obtain ⟨m, hm, e⟩ := og_keepLift ModalSys.OGWeak.noFSW (VarType.liftable_of_R hl) w a _
      (ogdefinable_fromDom hT hO hM₀ T a.1 o)
    refine ⟨ogtoDom hT hO hM₀ T w m hm, ?_⟩
    rw [ogeval_toDom]
    exact (ogtoDom_congr e _ _).trans (ogtoDom_fromDom hT hO hM₀ T a.1 o)
  posKeep_full _ _ _ := Prod.ext rfl
    (funext fun hS => (og_absurd hO (ModalSys.noOpt_of_shaped hS)).elim)
  posSide_ext hV := (og_absurd hO (ModalSys.noOpt_of_Five hV)).elim
  posSerial hDS s := ogposSerial hT hO hM₀ hDS s
  Ind o o' := o = o'
  Ind_refl _ := rfl
  posSide_content hV := (og_absurd hO (ModalSys.noOpt_of_Five hV)).elim
  necSide_exists hV := (og_absurd hO (ModalSys.noOpt_of_Five hV)).elim
  posRet_exists _ hS := absurd hS (by rw [ModalSys.OGWeak.noTSW]; decide)
  necRet_exists _ hS := absurd hS (by rw [ModalSys.OGWeak.noTS]; decide)
  Ret _ _ _ _ := False
  Ret_fwd := by intro _ _ _ _ _ _ _ h; exact h.elim
  Ret_conv hS := (og_absurd hO (ModalSys.noOpt_of_BStrong hS)).elim
  backRet_exists hS := (og_absurd hO (ModalSys.noOpt_of_BStrong hS)).elim
  posBack_exists hS := (og_absurd hO (ModalSys.noOpt_of_BStrong hS)).elim

end GArrow

end V12M
