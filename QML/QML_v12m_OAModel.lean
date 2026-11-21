import QML.QML_v12m_OAFunc

/-!
# QML v12m — the model for K4 and KD4 with `◇⁰`: frame, carriers and the model

As `OGModel`, with arrow witnesses (docs §12.57, step 4):

* the **frame** (`oaframe`): the worlds ever born, nonempty paths for arrows (`garrows`; T is off),
  the root as the actual world, serial under D (`gserial`);
* the **carriers** are the definable raw objects (`OADefinable`), the function algebra acts by
  `oarawEval` (`oaops`, `oaeval_toDom`);
* ⭐`oamodel`: no shapes, no `Ret`, no root possibilities, `Ind` is equality; `necDup_eval` and
  `posKeep_full` hold by definition.

Strong 4 is not covered (`ModalSys.OAWeak`, a scope assumption; 4d).  Strong D holds through the
bridge (`oaposSerial`).
-/

namespace V12M

set_option linter.unusedSectionVars false

/-- **Scope of the model with arrow witnesses** (docs §12.57): strong 4 off (4d builds it). -/
class ModalSys.OAWeak [ModalSys] : Prop where
  noFS : ModalSys.FourStrong = false
  noFSW : ModalSys.FourStrongW = false

theorem ModalSys.OAWeak.not_liftableR [ModalSys] [ModalSys.OAWeak] :
    ∀ {T : VarType}, T.liftableR = false
  | .Var => rfl
  | .VTypeOne => rfl
  | .VTypeProd _ _ => rfl
  | .VTypeBox _ => ModalSys.OAWeak.noFS
  | .VTypeDia _ => ModalSys.OAWeak.noFSW

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable (hwa : ModalSys.arrowWit = true) (hM₀ : Theory.IsMCS M₀)

/-- With `Opt` on, a flag that turns it off is absurd. -/
theorem oa_absurd (hwa : ModalSys.arrowWit = true) (h : ModalSys.Opt = false) : False := by
  rw [oaO hwa] at h
  cases h

/-- With arrow witnesses and 4, T is absurd. -/
theorem oa_absurdT (hwa : ModalSys.arrowWit = true) (hF : ModalSys.Four = true)
    (hT : ModalSys.T = true) : False := by
  rw [ModalSys.T_false_of_arrowWit hF hwa] at hT
  cases hT

/-! ## Definable objects -/

variable {hwa hM₀}

theorem oaden_var_cls {s : GW hF M₀} {i : ℕ} :
    ∀ (t : Term σ (ctxOfE (glat s i)) .Var .var),
      oaden hwa hM₀ s i (Ctx.Le.refl _) t = (gw hM₀ s).cls i t
  | .var _ _ => rfl
  | .func f => by
      change (gw hM₀ s).cls i (Term.mono (Ctx.Le.refl _) (.func f)) = _
      rw [Term.mono_refl]

theorem oadefinable_var {s : GW hF M₀} (d : (gw hM₀ s).D) : OADefinable hwa hM₀ .Var s d :=
  Quotient.inductionOn d fun p => ⟨p.1, .var, p.2, oaden_var_cls p.2⟩

theorem oadefinable_unit {s : GW hF M₀} (o : OARDom hM₀ .VTypeOne s) :
    OADefinable hwa hM₀ .VTypeOne s o :=
  ⟨0, .one, .unit, rfl⟩

theorem oadefinable_fst {A C : VarType} {s : GW hF M₀} {o : OARDom hM₀ (.VTypeProd A C) s}
    (h : OADefinable hwa hM₀ (.VTypeProd A C) s o) : OADefinable hwa hM₀ A s o.1 := by
  obtain ⟨i, a, t, rfl⟩ := h
  cases t with
  | pair u _ => exact ⟨i, _, u, rfl⟩

theorem oadefinable_snd {A C : VarType} {s : GW hF M₀} {o : OARDom hM₀ (.VTypeProd A C) s}
    (h : OADefinable hwa hM₀ (.VTypeProd A C) s o) : OADefinable hwa hM₀ C s o.2 := by
  obtain ⟨i, a, t, rfl⟩ := h
  cases t with
  | pair _ u => exact ⟨i, _, u, rfl⟩

theorem oadefinable_pair {A C : VarType} {s : GW hF M₀} {o₁ : OARDom hM₀ A s}
    {o₂ : OARDom hM₀ C s} (h₁ : OADefinable hwa hM₀ A s o₁)
    (h₂ : OADefinable hwa hM₀ C s o₂) :
    OADefinable hwa hM₀ (.VTypeProd A C) s ((o₁, o₂) : OARDom hM₀ (.VTypeProd A C) s) := by
  obtain ⟨i₁, a₁, t₁, rfl⟩ := h₁
  obtain ⟨i₂, a₂, t₂, rfl⟩ := h₂
  refine ⟨max i₁ i₂, _, .pair ((gw hM₀ s).liftT (le_max_left _ _) t₁)
    ((gw hM₀ s).liftT (le_max_right _ _) t₂), Prod.ext ?_ ?_⟩
  · change oaden hwa hM₀ s _ _ (Term.mono _ t₁) = _
    rw [oaden_mono]
    exact oaden_congr _ _ _ _ _ _
  · change oaden hwa hM₀ s _ _ (Term.mono _ t₂) = _
    rw [oaden_mono]
    exact oaden_congr _ _ _ _ _ _

theorem oadefinable_box_apply {A : VarType} {s : GW hF M₀} {o : OARDom hM₀ (.VTypeBox A) s}
    (h : OADefinable hwa hM₀ (.VTypeBox A) s o) (a : GAcc hF M₀ s) :
    OADefinable hwa hM₀ A a.1 (o a) := by
  obtain ⟨i, _, t, rfl⟩ := h
  cases t with
  | boxtm b => exact oadefinable_den _ _

theorem oadefinable_dia_apply {A : VarType} {s : GW hF M₀} {o : OARDom hM₀ (.VTypeDia A) s}
    (h : OADefinable hwa hM₀ (.VTypeDia A) s o) (a : o.1) :
    OADefinable hwa hM₀ A a.1.1 (o.2 a) := by
  obtain ⟨i, _, t, rfl⟩ := h
  cases t with
  | diatm x hx b => exact oadefinable_den _ _

/-! ## The frame -/

variable (hwa hM₀)

variable (hF) in
/-- ⭐The canonical frame with arrow witnesses: nonempty paths for arrows, the root as the actual
    world; B and 5 leave `Opt` off. -/
noncomputable def oaframe : Frame.{0, 0} σ where
  toArrows := garrows hF M₀
  actual := groot hF M₀
  serial := fun hD s => gserial hM₀ hD s
  symm := fun hB => (oa_absurd hwa (ModalSys.noOpt_of_B hB)).elim
  homeUnique := fun _ => ⟨fun _ _ => rfl⟩
  side := fun hV => (oa_absurd hwa (ModalSys.noOpt_of_Five hV)).elim
  side_inj := fun hV => (oa_absurd hwa (ModalSys.noOpt_of_Five hV)).elim
  side_side := fun hV => (oa_absurd hwa (ModalSys.noOpt_of_Five hV)).elim
  trans_side := fun _ hV => (oa_absurd hwa (ModalSys.noOpt_of_Five hV)).elim
  side_trans := fun _ hV => (oa_absurd hwa (ModalSys.noOpt_of_Five hV)).elim
  side_refl := fun _ hV => (oa_absurd hwa (ModalSys.noOpt_of_Five hV)).elim
  side_loop := fun _ hV => (oa_absurd hwa (ModalSys.noOpt_of_Five hV)).elim
  D s := (gw hM₀ s).D
  Nec A s := {o : OARDom hM₀ (.VTypeBox A) s // OADefinable hwa hM₀ (.VTypeBox A) s o}
  Pos A s := {o : OARDom hM₀ (.VTypeDia A) s // OADefinable hwa hM₀ (.VTypeDia A) s o}
  funcInterp f s args := (gw hM₀ s).canonFunc f args

/-- A definable raw object as a frame object. -/
def oatoDom : (A : VarType) → (s : GW hF M₀) → (o : OARDom hM₀ A s) →
    OADefinable hwa hM₀ A s o → (oaframe hF hwa hM₀).Dom A s
  | .Var, _, o, _ => o
  | .VTypeOne, _, _, _ => PUnit.unit
  | .VTypeProd A C, s, o, h =>
      (oatoDom A s o.1 (oadefinable_fst h), oatoDom C s o.2 (oadefinable_snd h))
  | .VTypeBox A, s, o, h =>
      (Subtype.mk o h :
        {o : OARDom hM₀ (.VTypeBox A) s // OADefinable hwa hM₀ (.VTypeBox A) s o})
  | .VTypeDia A, s, o, h =>
      (Subtype.mk o h :
        {o : OARDom hM₀ (.VTypeDia A) s // OADefinable hwa hM₀ (.VTypeDia A) s o})

/-- A frame object as a raw object. -/
def oafromDom : (A : VarType) → (s : GW hF M₀) → (oaframe hF hwa hM₀).Dom A s →
    OARDom hM₀ A s
  | .Var, _, d => d
  | .VTypeOne, _, _ => PUnit.unit
  | .VTypeProd A C, s, d =>
      (oafromDom A s
          (d : (oaframe hF hwa hM₀).Dom A s × (oaframe hF hwa hM₀).Dom C s).1,
        oafromDom C s
          (d : (oaframe hF hwa hM₀).Dom A s × (oaframe hF hwa hM₀).Dom C s).2)
  | .VTypeBox A, s, d =>
      (d : {o : OARDom hM₀ (.VTypeBox A) s // OADefinable hwa hM₀ (.VTypeBox A) s o}).1
  | .VTypeDia A, s, d =>
      (d : {o : OARDom hM₀ (.VTypeDia A) s // OADefinable hwa hM₀ (.VTypeDia A) s o}).1

theorem oadefinable_fromDom : ∀ (A : VarType) (s : GW hF M₀)
    (d : (oaframe hF hwa hM₀).Dom A s), OADefinable hwa hM₀ A s (oafromDom hwa hM₀ A s d)
  | .Var, _, d => oadefinable_var d
  | .VTypeOne, _, _ => oadefinable_unit _
  | .VTypeProd A C, s, d =>
      oadefinable_pair
        (oadefinable_fromDom A s
          (d : (oaframe hF hwa hM₀).Dom A s × (oaframe hF hwa hM₀).Dom C s).1)
        (oadefinable_fromDom C s
          (d : (oaframe hF hwa hM₀).Dom A s × (oaframe hF hwa hM₀).Dom C s).2)
  | .VTypeBox A, s, d =>
      (d : {o : OARDom hM₀ (.VTypeBox A) s // OADefinable hwa hM₀ (.VTypeBox A) s o}).2
  | .VTypeDia A, s, d =>
      (d : {o : OARDom hM₀ (.VTypeDia A) s // OADefinable hwa hM₀ (.VTypeDia A) s o}).2

theorem oafromDom_toDom : ∀ (A : VarType) (s : GW hF M₀) (o : OARDom hM₀ A s)
    (h : OADefinable hwa hM₀ A s o), oafromDom hwa hM₀ A s (oatoDom hwa hM₀ A s o h) = o
  | .Var, _, _, _ => rfl
  | .VTypeOne, _, _, _ => rfl
  | .VTypeProd A C, s, o, h =>
      Prod.ext (oafromDom_toDom A s o.1 (oadefinable_fst h))
        (oafromDom_toDom C s o.2 (oadefinable_snd h))
  | .VTypeBox _, _, _, _ => rfl
  | .VTypeDia _, _, _, _ => rfl

theorem oatoDom_fromDom : ∀ (A : VarType) (s : GW hF M₀) (d : (oaframe hF hwa hM₀).Dom A s),
    oatoDom hwa hM₀ A s (oafromDom hwa hM₀ A s d) (oadefinable_fromDom hwa hM₀ A s d) = d
  | .Var, _, _ => rfl
  | .VTypeOne, _, _ => rfl
  | .VTypeProd A C, s, d =>
      Prod.ext
        (oatoDom_fromDom A s
          (d : (oaframe hF hwa hM₀).Dom A s × (oaframe hF hwa hM₀).Dom C s).1)
        (oatoDom_fromDom C s
          (d : (oaframe hF hwa hM₀).Dom A s × (oaframe hF hwa hM₀).Dom C s).2)
  | .VTypeBox _, _, _ => rfl
  | .VTypeDia _, _, _ => rfl

variable {hwa hM₀}

theorem oatoDom_inj {A : VarType} {s : GW hF M₀} {o o' : OARDom hM₀ A s}
    {h : OADefinable hwa hM₀ A s o} {h' : OADefinable hwa hM₀ A s o'}
    (e : oatoDom hwa hM₀ A s o h = oatoDom hwa hM₀ A s o' h') : o = o' := by
  rw [← oafromDom_toDom hwa hM₀ A s o h, ← oafromDom_toDom hwa hM₀ A s o' h', e]

theorem oatoDom_congr {A : VarType} {s : GW hF M₀} {o o' : OARDom hM₀ A s} (e : o = o')
    (h : OADefinable hwa hM₀ A s o) (h' : OADefinable hwa hM₀ A s o') :
    oatoDom hwa hM₀ A s o h = oatoDom hwa hM₀ A s o' h' := by
  subst e
  rfl

variable (hwa hM₀)

/-- Evaluation of necessary objects. -/
def oanecEval {A : VarType} {s : GW hF M₀} (n : (oaframe hF hwa hM₀).Nec A s) :
    (oaframe hF hwa hM₀).NecSec A s :=
  fun a => oatoDom hwa hM₀ A a.1 (n.1 a) (oadefinable_box_apply n.2 a)

/-- Evaluation of possible objects. -/
def oaposEval {A : VarType} {s : GW hF M₀} (p : (oaframe hF hwa hM₀).Pos A s) :
    (oaframe hF hwa hM₀).PosSec A s :=
  ⟨p.1.1, fun a => oatoDom hwa hM₀ A a.1.1 (p.1.2 a) (oadefinable_dia_apply p.2 a)⟩

theorem oanecEval_injective {A : VarType} {s : GW hF M₀} :
    Function.Injective (oanecEval hwa hM₀ (A := A) (s := s)) := by
  intro n n' h
  apply Subtype.ext
  funext a
  exact oatoDom_inj (congrFun h a)

theorem oaposEval_injective {A : VarType} {s : GW hF M₀} :
    Function.Injective (oaposEval hwa hM₀ (A := A) (s := s)) := by
  rintro ⟨⟨E, c⟩, hp⟩ ⟨⟨E', c'⟩, hp'⟩ h
  obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.mp h
  have hc' := eq_of_heq hc
  apply Subtype.ext
  exact congrArg (Sigma.mk E) (funext fun a => oatoDom_inj (congrFun hc' a))

variable (hF) in
/-- The function algebra on the carriers: `dup` along the composite, `dkeep` by pulling the
    extent back; `extract` needs T. -/
noncomputable def oaops : (oaframe hF hwa hM₀).Ops where
  necMap g n := ⟨oarawEval hwa hM₀ (.boxMap g) _ n.1, oadefinable_rawEval (.boxMap g) n.2⟩
  necPair a b := ⟨oarawEval hwa hM₀ (.boxPair _ _) _
      ((a.1, b.1) : OARDom hM₀ (.VTypeProd (.VTypeBox _) (.VTypeBox _)) _),
    oadefinable_rawEval (.boxPair _ _) (oadefinable_pair a.2 b.2)⟩
  necUnit := ⟨oarawEval hwa hM₀ .boxUnit _ (PUnit.unit : OARDom hM₀ .VTypeOne _),
    oadefinable_rawEval .boxUnit (oadefinable_unit _)⟩
  posMap g p := ⟨oarawEval hwa hM₀ (.diaMap g) _ p.1, oadefinable_rawEval (.diaMap g) p.2⟩
  posStrength n p := ⟨oarawEval hwa hM₀ (.strength _ _) _
      ((n.1, p.1) : OARDom hM₀ (.VTypeProd (.VTypeBox _) (.VTypeDia _)) _),
    oadefinable_rawEval (.strength _ _) (oadefinable_pair n.2 p.2)⟩
  necExtract hT' _ := (oa_absurdT hwa hF hT').elim
  necDup hF' n := ⟨oarawEval hwa hM₀ (.dup hF') _ n.1, oadefinable_rawEval (.dup hF') n.2⟩
  posKeep hF' p := ⟨oarawEval hwa hM₀ (.dkeep hF') _ p.1, oadefinable_rawEval (.dkeep hF') p.2⟩
  posSide hV := (oa_absurd hwa (ModalSys.noOpt_of_Five hV)).elim

/-- ⭐Evaluating a map on a frame object is evaluating it on the raw object. -/
theorem oaeval_toDom : ∀ {A C : VarType} (g : GFunc σ A C) (s : GW hF M₀) (o : OARDom hM₀ A s)
    (h : OADefinable hwa hM₀ A s o),
    GFunc.eval (oaops hF hwa hM₀) g s (oatoDom hwa hM₀ A s o h) =
      oatoDom hwa hM₀ C s (oarawEval hwa hM₀ g s o) (oadefinable_rawEval g h)
  | _, _, .id _, _, _, _ => rfl
  | _, _, .comp g f, s, o, h =>
      (congrArg (GFunc.eval (oaops hF hwa hM₀) g s) (oaeval_toDom f s o h)).trans
        (oaeval_toDom g s _ _)
  | _, _, .fst, _, _, _ => rfl
  | _, _, .snd, _, _, _ => rfl
  | _, _, .pair f g, s, o, h => Prod.ext (oaeval_toDom f s o h) (oaeval_toDom g s o h)
  | _, _, .unit _, _, _, _ => rfl
  | _, _, .func f args, s, o, h =>
      congrArg ((gw hM₀ s).canonFunc f) (funext fun k => oaeval_toDom (args k) s o h)
  | _, _, .boxMap _, _, _, _ => rfl
  | _, _, .boxPair _ _, _, _, _ => rfl
  | _, _, .boxUnit, _, _, _ => rfl
  | _, _, .diaMap _, _, _, _ => rfl
  | _, _, .strength _ _, _, _, _ => rfl
  | _, _, .extract hT', _, _, _ => (oa_absurdT hwa hF hT').elim
  | _, _, .dup _, _, _, _ => rfl
  | _, _, .dkeep _, _, _, _ => rfl

/-! ## Strong D -/

/-- ⭐**Strong D's law**: the axiom's Henkin witness is a possible term `◇_x u`; through the bridge
    `◇_x ⊤` is `¬□¬◇⁰_x ⊤`, whose `□`-failure child (`glexW`) has the arrow witness present, so
    it is in the extent. -/
theorem oaposSerial (hDS : ModalSys.DStrongW = true) (s : GW hF M₀) :
    ∃ p : (oaframe hF hwa hM₀).Pos .VTypeOne s, Nonempty (oaposEval hwa hM₀ p).1 := by
  have hO := oaO hwa
  have hk := (ModalSys.arrowWit_iff.mp hwa).2
  have hax : (WFF.somePoss : WFF σ ((gw hM₀ s).ctx 0) 0) ∈ (gw hM₀ s).M 0 :=
    BWorld.mem_of_provable (Δ := []) (fun _ h => by simp at h) ⟨Proof.D_ex hDS⟩
  obtain ⟨j, _, _, t, hmem⟩ := (gw hM₀ s).exW_term hax
  match t with
  | .diatm x hx u =>
      obtain ⟨X, hX⟩ := id hx
      have hd : WFF.dia x ⟨X, hX⟩ .top ∈ (gw hM₀ s).M j := by
        have e : (WFF.instantiate Ctx.NoSlots.slots (Term.diatm x hx u)
            (WFF.mono (((gw hM₀ s).le (Nat.zero_le j)).insert (.bnd 0)
              (.VTypeDia .VTypeOne))
              (.dia (.root (.bnd 0)) ⟨.VTypeOne, Ctx.ref_insert_root _ (.bnd 0) _⟩ .top))) =
            WFF.dia x ⟨X, hX⟩ .top := rfl
        rw [← e]
        exact hmem
      have hb := BWorld.mem_of_provable (w := gw hM₀ s) (Δ := [_])
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hd)
        ⟨Proof.conv (WFF.diaOpt_arrow hO x ⟨X, hX⟩ .top hk)
          (Proof.dia_opt hO x ⟨X, hX⟩ (Proof.lookup List.mem_cons_self))⟩
      obtain ⟨t', ⟨c, hc⟩, hkd, hneg⟩ :=
        glexW hM₀ s j _ (((gw hM₀ s).mcs j).neg_mem_iff.mp hb)
      have hR : GR s t' := ⟨[c], pathOk_cons, hc⟩
      obtain ⟨Z, hZ⟩ := awt_wit hwa hM₀ s t' [c] hc pathOk_cons j ⟨X, hX⟩
      refine ⟨⟨oaden hwa hM₀ s j (Ctx.Le.refl _) (.diatm x hx u), oadefinable_den _ _⟩,
        ⟨⟨⟨t', ⟨hR⟩⟩, ?_⟩⟩⟩
      exact (oaden_diatm_mem (hwa := hwa) (hM₀ := hM₀) (Ctx.Le.refl _) x hx u t' hR [c] hc).mpr
        ⟨_, Z, hZ, Classical.byContradiction fun h => ((gw hM₀ t').mcs _).neg_mem_iff.mp hneg
          (((gw hM₀ t').mcs _).neg_mem_iff.mpr h)⟩

/-! ## The model -/

/-- No root possibilities: none is kept. -/
def oaRootKeep (_ : ModalSys.Four = true) {s : (oaframe hF hwa hM₀).W} (r : PEmpty.{1})
    (_ : (oaframe hF hwa hM₀).Acc s) : PEmpty.{1} :=
  r.elim

variable [ModalSys.OAWeak]

variable (hF) in
/-- ⭐**The canonical model with arrow witnesses** (K4 and KD4 with `◇⁰`; D in either strength,
    strong 4 not yet, `ModalSys.OAWeak`).  No shapes, no `Ret`, no root possibilities; `Ind` is
    equality; `necDup_eval` and `posKeep_full` hold by definition. -/
noncomputable def oamodel : Model.{0, 0} σ where
  frame := oaframe hF hwa hM₀
  relInterp r s args := (gw hM₀ s).canonRel r args
  necEval := oanecEval hwa hM₀
  nec_inj := fun h => oanecEval_injective hwa hM₀ h
  RootPoss _ := PEmpty
  rootKeep := fun hF {_} r a p => .root (oaRootKeep hwa hM₀ hF r a) p
  rootKeepLaws := Arrows.RootKeepLaws.ofRoot (F := (oaframe hF hwa hM₀).toArrows)
    (Root := fun _ => PEmpty) (oaRootKeep hwa hM₀)
    (fun _ {_} r _ _ => r.elim) (fun _ _ {_} r => r.elim)
  posFull p := (oaposEval hwa hM₀ p,
    fun hS => (oa_absurd hwa (ModalSys.noOpt_of_shaped hS)).elim)
  posFull_inj := fun h => oaposEval_injective hwa hM₀ (congrArg Prod.fst h)
  posShape_wf := fun hS => (oa_absurd hwa (ModalSys.noOpt_of_shaped hS)).elim
  ops := oaops hF hwa hM₀
  necMap_eval g _ a := (oaeval_toDom hwa hM₀ g a.1 _ _).symm
  necPair_eval _ _ _ := rfl
  posMap_full g _ := Prod.ext
    (congrArg (Sigma.mk _) (funext fun a => (oaeval_toDom hwa hM₀ g a.1.1 _ _).symm))
    (funext fun hS => (oa_absurd hwa (ModalSys.noOpt_of_shaped hS)).elim)
  posStrength_full _ _ := Prod.ext rfl
    (funext fun hS => (oa_absurd hwa (ModalSys.noOpt_of_shaped hS)).elim)
  necExtract_eval hT' _ := (oa_absurdT hwa hF hT').elim
  necDup_eval _ _ _ _ := rfl
  keepLift _ _ hl := absurd hl (by rw [ModalSys.OAWeak.not_liftableR]; decide)
  posKeep_full _ _ _ := Prod.ext rfl
    (funext fun hS => (oa_absurd hwa (ModalSys.noOpt_of_shaped hS)).elim)
  posSide_ext hV := (oa_absurd hwa (ModalSys.noOpt_of_Five hV)).elim
  posSerial hDS s := oaposSerial hwa hM₀ hDS s
  Ind o o' := o = o'
  Ind_refl _ := rfl
  posSide_content hV := (oa_absurd hwa (ModalSys.noOpt_of_Five hV)).elim
  necSide_exists hV := (oa_absurd hwa (ModalSys.noOpt_of_Five hV)).elim
  posRet_exists hT' _ := (oa_absurdT hwa hF hT').elim
  necRet_exists hT' _ := (oa_absurdT hwa hF hT').elim
  Ret _ _ _ _ := False
  Ret_fwd := by intro _ _ _ _ _ _ _ h; exact h.elim
  Ret_conv hS := (oa_absurd hwa (ModalSys.noOpt_of_BStrong hS)).elim
  backRet_exists hS := (oa_absurd hwa (ModalSys.noOpt_of_BStrong hS)).elim
  posBack_exists hS := (oa_absurd hwa (ModalSys.noOpt_of_BStrong hS)).elim

end GArrow

end V12M
