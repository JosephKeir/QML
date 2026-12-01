import QML.QML_v12m_OBFunc

/-!
# QML v12m — OB's model: frame, carriers and the model (docs §12.89, E2)

OA's `OAModel` on `OBData`:

* the **frame** (`obframe`): `OBData`'s worlds and its relation (relational, `Prop`), symmetric
  (weak B; `⇑`'s arrow back is the converse edge, (α′)), serial under D (`obserial`, from `ex` at
  `⊥`).  T, 4, 5 and strong B are off under `upOn`, so their fields are vacuous;
* the **carriers** are the definable raw objects (`OBDefinable`), the function algebra acts by
  `obrawEval` (`obops`, `obeval_toDom`);
* ⭐`obmodel`: no shapes, no `Ret`, no root possibilities, `Ind` is equality; strong D through the
  bridge (`obposSerial`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms] {D : OBData σ}
  {hU : ModalSys.upOn = true}

theorem ob_absurd (hU : ModalSys.upOn = true) (h : ModalSys.Opt = false) : False := by
  rw [obO hU] at h
  cases h

theorem ob_absurdT (hU : ModalSys.upOn = true) (hT : ModalSys.T = true) : False := by
  rw [ModalSys.noT_of_upOn hU] at hT
  cases hT

theorem ob_absurdF (hU : ModalSys.upOn = true) (hF : ModalSys.Four = true) : False := by
  rw [ModalSys.noFour_of_upOn hU] at hF
  cases hF

/-! ## Definable objects -/

theorem obden_var_cls {s : D.W} {i : ℕ} :
    ∀ (t : Term σ ((D.w s).ctx i) .Var .var), obden D hU s i (Ctx.Le.refl _) t = (D.w s).cls i t
  | .var _ _ => rfl
  | .func f => by
      change (D.w s).cls i (Term.mono (Ctx.Le.refl _) (.func f)) = _
      rw [Term.mono_refl]

theorem obdefinable_var {s : D.W} (d : (D.w s).D) : OBDefinable D hU .Var s d :=
  Quotient.inductionOn d fun p => ⟨p.1, .var, p.2, obden_var_cls p.2⟩

theorem obdefinable_unit {s : D.W} (o : OBRDom D .VTypeOne s) : OBDefinable D hU .VTypeOne s o :=
  ⟨0, .one, .unit, rfl⟩

theorem obdefinable_fst {A C : VarType} {s : D.W} {o : OBRDom D (.VTypeProd A C) s}
    (h : OBDefinable D hU (.VTypeProd A C) s o) : OBDefinable D hU A s o.1 := by
  obtain ⟨i, a, t, rfl⟩ := h
  cases t with
  | pair u _ => exact ⟨i, _, u, rfl⟩

theorem obdefinable_snd {A C : VarType} {s : D.W} {o : OBRDom D (.VTypeProd A C) s}
    (h : OBDefinable D hU (.VTypeProd A C) s o) : OBDefinable D hU C s o.2 := by
  obtain ⟨i, a, t, rfl⟩ := h
  cases t with
  | pair _ u => exact ⟨i, _, u, rfl⟩

theorem obdefinable_pair {A C : VarType} {s : D.W} {o₁ : OBRDom D A s} {o₂ : OBRDom D C s}
    (h₁ : OBDefinable D hU A s o₁) (h₂ : OBDefinable D hU C s o₂) :
    OBDefinable D hU (.VTypeProd A C) s ((o₁, o₂) : OBRDom D (.VTypeProd A C) s) := by
  obtain ⟨i₁, a₁, t₁, rfl⟩ := h₁
  obtain ⟨i₂, a₂, t₂, rfl⟩ := h₂
  refine ⟨max i₁ i₂, _, .pair ((D.w s).liftT (le_max_left _ _) t₁)
    ((D.w s).liftT (le_max_right _ _) t₂), Prod.ext ?_ ?_⟩
  · change obden D hU s _ _ (Term.mono _ t₁) = _
    rw [obden_mono]
    exact obden_congr _ _ _ _ _ _
  · change obden D hU s _ _ (Term.mono _ t₂) = _
    rw [obden_mono]
    exact obden_congr _ _ _ _ _ _

theorem obdefinable_box_apply {A : VarType} {s : D.W} {o : OBRDom D (.VTypeBox A) s}
    (h : OBDefinable D hU (.VTypeBox A) s o) (a : D.Acc s) : OBDefinable D hU A a.1 (o a) := by
  obtain ⟨i, _, t, rfl⟩ := h
  cases t with
  | boxtm b => exact obdefinable_den _ _

theorem obdefinable_dia_apply {A : VarType} {s : D.W} {o : OBRDom D (.VTypeDia A) s}
    (h : OBDefinable D hU (.VTypeDia A) s o) (a : o.1) : OBDefinable D hU A a.1.1 (o.2 a) := by
  obtain ⟨i, _, t, rfl⟩ := h
  cases t with
  | diatm x hx b => exact obdefinable_den _ _

/-! ## The frame -/

variable (D hU)

/-- Under D every world has an arrow out: `□⊥` fails, so `ex` gives one. -/
theorem obserial (hD : ModalSys.D = true) (s : D.W) : ∃ t, Nonempty (D.R s t) := by
  have hnot : WFF.box (.bot : WFF σ ((D.w s).ctx 0).boxIn 0) ∉ (D.w s).M 0 := fun h =>
    ((D.w s).mcs 0).bot_not_mem (BWorld.mem_of_provable (Δ := [.box .bot])
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact h)
      ⟨Proof.D_box hD (Proof.lookup List.mem_cons_self)⟩)
  obtain ⟨t, h, -⟩ := D.ex s 0 .bot rfl hnot
  exact ⟨t, ⟨h⟩⟩

/-- ⭐**OB's canonical frame**: `OBData`'s worlds and relation, symmetric, serial under D. -/
noncomputable def obframe : Frame.{0, 0} σ where
  W := D.W
  R := D.R
  refl hT := (ob_absurdT hU hT).elim
  trans hF := (ob_absurdF hU hF).elim
  refl_trans hT := (ob_absurdT hU hT).elim
  trans_refl hT := (ob_absurdT hU hT).elim
  trans_assoc hF := (ob_absurdF hU hF).elim
  actual := D.actual
  serial := fun hD s => obserial D hD s
  symm := fun _ {_ _} h => ⟨D.symm h⟩
  homeUnique := fun _ => ⟨fun _ _ => rfl⟩
  side := fun hV => (ob_absurd hU (ModalSys.noOpt_of_Five hV)).elim
  side_inj := fun hV => (ob_absurd hU (ModalSys.noOpt_of_Five hV)).elim
  side_side := fun hV => (ob_absurd hU (ModalSys.noOpt_of_Five hV)).elim
  trans_side := fun _ hV => (ob_absurd hU (ModalSys.noOpt_of_Five hV)).elim
  side_trans := fun _ hV => (ob_absurd hU (ModalSys.noOpt_of_Five hV)).elim
  side_refl := fun _ hV => (ob_absurd hU (ModalSys.noOpt_of_Five hV)).elim
  side_loop := fun _ hV => (ob_absurd hU (ModalSys.noOpt_of_Five hV)).elim
  D s := (D.w s).D
  Nec A s := {o : OBRDom D (.VTypeBox A) s // OBDefinable D hU (.VTypeBox A) s o}
  Pos A s := {o : OBRDom D (.VTypeDia A) s // OBDefinable D hU (.VTypeDia A) s o}
  funcInterp f s args := (D.w s).canonFunc f args

/-- A definable raw object as a frame object. -/
def obtoDom : (A : VarType) → (s : D.W) → (o : OBRDom D A s) →
    OBDefinable D hU A s o → (obframe D hU).Dom A s
  | .Var, _, o, _ => o
  | .VTypeOne, _, _, _ => PUnit.unit
  | .VTypeProd A C, s, o, h =>
      (obtoDom A s o.1 (obdefinable_fst h), obtoDom C s o.2 (obdefinable_snd h))
  | .VTypeBox A, s, o, h =>
      (Subtype.mk o h : {o : OBRDom D (.VTypeBox A) s // OBDefinable D hU (.VTypeBox A) s o})
  | .VTypeDia A, s, o, h =>
      (Subtype.mk o h : {o : OBRDom D (.VTypeDia A) s // OBDefinable D hU (.VTypeDia A) s o})

/-- A frame object as a raw object. -/
def obfromDom : (A : VarType) → (s : D.W) → (obframe D hU).Dom A s → OBRDom D A s
  | .Var, _, d => d
  | .VTypeOne, _, _ => PUnit.unit
  | .VTypeProd A C, s, d =>
      (obfromDom A s (d : (obframe D hU).Dom A s × (obframe D hU).Dom C s).1,
        obfromDom C s (d : (obframe D hU).Dom A s × (obframe D hU).Dom C s).2)
  | .VTypeBox A, s, d =>
      (d : {o : OBRDom D (.VTypeBox A) s // OBDefinable D hU (.VTypeBox A) s o}).1
  | .VTypeDia A, s, d =>
      (d : {o : OBRDom D (.VTypeDia A) s // OBDefinable D hU (.VTypeDia A) s o}).1

theorem obdefinable_fromDom : ∀ (A : VarType) (s : D.W) (d : (obframe D hU).Dom A s),
    OBDefinable D hU A s (obfromDom D hU A s d)
  | .Var, _, d => obdefinable_var d
  | .VTypeOne, _, _ => obdefinable_unit _
  | .VTypeProd A C, s, d =>
      obdefinable_pair
        (obdefinable_fromDom A s (d : (obframe D hU).Dom A s × (obframe D hU).Dom C s).1)
        (obdefinable_fromDom C s (d : (obframe D hU).Dom A s × (obframe D hU).Dom C s).2)
  | .VTypeBox A, s, d =>
      (d : {o : OBRDom D (.VTypeBox A) s // OBDefinable D hU (.VTypeBox A) s o}).2
  | .VTypeDia A, s, d =>
      (d : {o : OBRDom D (.VTypeDia A) s // OBDefinable D hU (.VTypeDia A) s o}).2

theorem obfromDom_toDom : ∀ (A : VarType) (s : D.W) (o : OBRDom D A s)
    (h : OBDefinable D hU A s o), obfromDom D hU A s (obtoDom D hU A s o h) = o
  | .Var, _, _, _ => rfl
  | .VTypeOne, _, _, _ => rfl
  | .VTypeProd A C, s, o, h =>
      Prod.ext (obfromDom_toDom A s o.1 (obdefinable_fst h))
        (obfromDom_toDom C s o.2 (obdefinable_snd h))
  | .VTypeBox _, _, _, _ => rfl
  | .VTypeDia _, _, _, _ => rfl

theorem obtoDom_fromDom : ∀ (A : VarType) (s : D.W) (d : (obframe D hU).Dom A s),
    obtoDom D hU A s (obfromDom D hU A s d) (obdefinable_fromDom D hU A s d) = d
  | .Var, _, _ => rfl
  | .VTypeOne, _, _ => rfl
  | .VTypeProd A C, s, d =>
      Prod.ext
        (obtoDom_fromDom A s (d : (obframe D hU).Dom A s × (obframe D hU).Dom C s).1)
        (obtoDom_fromDom C s (d : (obframe D hU).Dom A s × (obframe D hU).Dom C s).2)
  | .VTypeBox _, _, _ => rfl
  | .VTypeDia _, _, _ => rfl

variable {D hU}

theorem obtoDom_inj {A : VarType} {s : D.W} {o o' : OBRDom D A s}
    {h : OBDefinable D hU A s o} {h' : OBDefinable D hU A s o'}
    (e : obtoDom D hU A s o h = obtoDom D hU A s o' h') : o = o' := by
  rw [← obfromDom_toDom D hU A s o h, ← obfromDom_toDom D hU A s o' h', e]

theorem obtoDom_congr {A : VarType} {s : D.W} {o o' : OBRDom D A s} (e : o = o')
    (h : OBDefinable D hU A s o) (h' : OBDefinable D hU A s o') :
    obtoDom D hU A s o h = obtoDom D hU A s o' h' := by
  subst e
  rfl

variable (D hU)

/-- Evaluation of necessary objects. -/
def obnecEval {A : VarType} {s : D.W} (n : (obframe D hU).Nec A s) :
    (obframe D hU).NecSec A s :=
  fun a => obtoDom D hU A a.1 (n.1 a) (obdefinable_box_apply n.2 a)

/-- Evaluation of possible objects. -/
def obposEval {A : VarType} {s : D.W} (p : (obframe D hU).Pos A s) :
    (obframe D hU).PosSec A s :=
  ⟨p.1.1, fun a => obtoDom D hU A a.1.1 (p.1.2 a) (obdefinable_dia_apply p.2 a)⟩

theorem obnecEval_injective {A : VarType} {s : D.W} :
    Function.Injective (obnecEval D hU (A := A) (s := s)) := by
  intro n n' h
  apply Subtype.ext
  funext a
  exact obtoDom_inj (congrFun h a)

theorem obposEval_injective {A : VarType} {s : D.W} :
    Function.Injective (obposEval D hU (A := A) (s := s)) := by
  rintro ⟨⟨E, c⟩, hp⟩ ⟨⟨E', c'⟩, hp'⟩ h
  obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.mp h
  have hc' := eq_of_heq hc
  apply Subtype.ext
  exact congrArg (Sigma.mk E) (funext fun a => obtoDom_inj (congrFun hc' a))

/-- The function algebra on the carriers; T and 4 are off. -/
noncomputable def obops : (obframe D hU).Ops where
  necMap g n := ⟨obrawEval D hU (.boxMap g) _ n.1, obdefinable_rawEval (.boxMap g) n.2⟩
  necPair a b := ⟨obrawEval D hU (.boxPair _ _) _
      ((a.1, b.1) : OBRDom D (.VTypeProd (.VTypeBox _) (.VTypeBox _)) _),
    obdefinable_rawEval (.boxPair _ _) (obdefinable_pair a.2 b.2)⟩
  necUnit := ⟨obrawEval D hU .boxUnit _ (PUnit.unit : OBRDom D .VTypeOne _),
    obdefinable_rawEval .boxUnit (obdefinable_unit _)⟩
  posMap g p := ⟨obrawEval D hU (.diaMap g) _ p.1, obdefinable_rawEval (.diaMap g) p.2⟩
  posStrength n p := ⟨obrawEval D hU (.strength _ _) _
      ((n.1, p.1) : OBRDom D (.VTypeProd (.VTypeBox _) (.VTypeDia _)) _),
    obdefinable_rawEval (.strength _ _) (obdefinable_pair n.2 p.2)⟩
  necExtract hT' _ := (ob_absurdT hU hT').elim
  necDup hF' _ := (ob_absurdF hU hF').elim
  posKeep hF' _ := (ob_absurdF hU hF').elim
  posSide hV := (ob_absurd hU (ModalSys.noOpt_of_Five hV)).elim

/-- ⭐Evaluating a map on a frame object is evaluating it on the raw object. -/
theorem obeval_toDom : ∀ {A C : VarType} (g : GFunc σ A C) (s : D.W) (o : OBRDom D A s)
    (h : OBDefinable D hU A s o),
    GFunc.eval (obops D hU) g s (obtoDom D hU A s o h) =
      obtoDom D hU C s (obrawEval D hU g s o) (obdefinable_rawEval g h)
  | _, _, .id _, _, _, _ => rfl
  | _, _, .comp g f, s, o, h =>
      (congrArg (GFunc.eval (obops D hU) g s) (obeval_toDom f s o h)).trans
        (obeval_toDom g s _ _)
  | _, _, .fst, _, _, _ => rfl
  | _, _, .snd, _, _, _ => rfl
  | _, _, .pair f g, s, o, h => Prod.ext (obeval_toDom f s o h) (obeval_toDom g s o h)
  | _, _, .unit _, _, _, _ => rfl
  | _, _, .func f args, s, o, h =>
      congrArg ((D.w s).canonFunc f) (funext fun k => obeval_toDom (args k) s o h)
  | _, _, .boxMap _, _, _, _ => rfl
  | _, _, .boxPair _ _, _, _, _ => rfl
  | _, _, .boxUnit, _, _, _ => rfl
  | _, _, .diaMap _, _, _, _ => rfl
  | _, _, .strength _ _, _, _, _ => rfl
  | _, _, .extract hT', _, _, _ => (ob_absurdT hU hT').elim
  | _, _, .dup hF', _, _, _ => (ob_absurdF hU hF').elim
  | _, _, .dkeep hF', _, _, _ => (ob_absurdF hU hF').elim

/-! ## Strong D -/

include hU in
/-- `x`'s witness root at the end of an arrow is a witness there. -/
theorem obawt_wit {s t : D.W} (h : D.R s t) (i : ℕ) {x : VarSymb} {X : VarType}
    (hX : ((D.w s).ctx i).ref x = some (.VTypeDia X)) :
    ((D.w t).ctx (D.stg s t i)).wit (obawt D s t x) = some X := by
  have hO := obO hU
  have hwx := boxIn_wit_of (arrowWit_of_upOn hU) hX
  have e := (coh_eSW (D.entOk h i) (D.witOk h i)).wit hO x X hwx [] (WitE.lands_nil rfl)
    (by up_free)
  have e' : VarSymb.root (.free (D.fw s t x)) = obawt D s t x := e
  rw [← e']
  exact D.witOk h i x X hwx

/-- ⭐**Strong D's law**: the axiom's Henkin witness is a possible term `◇_x u`; through the bridge
    `◇_x ⊤` is `¬□¬◇⁰_x ⊤`, whose failure gives an arrow with `x`'s witness root present, so it is
    in the extent. -/
theorem obposSerial (hDS : ModalSys.DStrongW = true) (s : D.W) :
    ∃ p : (obframe D hU).Pos .VTypeOne s, Nonempty (obposEval D hU p).1 := by
  have hO := obO hU
  have hk := obKO hU
  have hax : (WFF.somePoss : WFF σ ((D.w s).ctx 0) 0) ∈ (D.w s).M 0 :=
    BWorld.mem_of_provable (Δ := []) (fun _ h => by simp at h) ⟨Proof.D_ex hDS⟩
  obtain ⟨j, _, _, t, hmem⟩ := (D.w s).exW_term hax
  match t with
  | .diatm x hx u =>
      obtain ⟨X, hX⟩ := id hx
      have hd : WFF.dia x ⟨X, hX⟩ .top ∈ (D.w s).M j := by
        have e : (WFF.instantiate Ctx.NoSlots.slots (Term.diatm x hx u)
            (WFF.mono (((D.w s).le (Nat.zero_le j)).insert (.bnd 0)
              (.VTypeDia .VTypeOne))
              (.dia (.root (.bnd 0)) ⟨.VTypeOne, Ctx.ref_insert_root _ (.bnd 0) _⟩ .top))) =
            WFF.dia x ⟨X, hX⟩ .top := rfl
        rw [← e]
        exact hmem
      have hb := BWorld.mem_of_provable (w := D.w s) (Δ := [_])
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hd)
        ⟨Proof.conv (WFF.diaOpt_arrow hO x ⟨X, hX⟩ .top hk)
          (Proof.dia_opt hO x ⟨X, hX⟩ (Proof.lookup List.mem_cons_self))⟩
      obtain ⟨t', hR, hneg⟩ := D.ex s j _ rfl (((D.w s).mcs j).neg_mem_iff.mp hb)
      have hZ := obawt_wit D hU hR j hX
      refine ⟨⟨obden D hU s j (Ctx.Le.refl _) (.diatm x hx u), obdefinable_den _ _⟩,
        ⟨⟨⟨t', ⟨hR⟩⟩, ?_⟩⟩⟩
      exact (obden_diatm_mem (D := D) (hU := hU) (Ctx.Le.refl _) x hx u ⟨t', ⟨hR⟩⟩).mpr
        ⟨_, X, hZ, Classical.byContradiction fun h => ((D.w t').mcs _).neg_mem_iff.mp hneg
          (((D.w t').mcs _).neg_mem_iff.mpr h)⟩

/-! ## The model -/

/-- No root possibilities: none is kept. -/
def obRootKeep (_ : ModalSys.Four = true) {s : (obframe D hU).W} (r : PEmpty.{1})
    (_ : (obframe D hU).Acc s) : PEmpty.{1} :=
  r.elim

/-- ⭐**OB's canonical model** (weak B with `◇⁰` and `⇑`; T and 4 off; D either way).  No shapes,
    no `Ret`, no root possibilities; `Ind` is equality. -/
noncomputable def obmodel : Model.{0, 0} σ where
  frame := obframe D hU
  relInterp r s args := (D.w s).canonRel r args
  necEval := obnecEval D hU
  nec_inj := fun h => obnecEval_injective D hU h
  RootPoss _ := PEmpty
  rootKeep := fun hF {_} r a p => .root (obRootKeep D hU hF r a) p
  rootKeepLaws := Arrows.RootKeepLaws.ofRoot (F := (obframe D hU).toArrows)
    (Root := fun _ => PEmpty) (obRootKeep D hU)
    (fun _ {_} r _ _ => r.elim) (fun _ _ {_} r => r.elim)
  posFull p := (obposEval D hU p, fun hS => (ob_absurd hU (ModalSys.noOpt_of_shaped hS)).elim)
  posFull_inj := fun h => obposEval_injective D hU (congrArg Prod.fst h)
  posShape_wf := fun hS => (ob_absurd hU (ModalSys.noOpt_of_shaped hS)).elim
  ops := obops D hU
  necMap_eval g _ a := (obeval_toDom D hU g a.1 _ _).symm
  necPair_eval _ _ _ := rfl
  posMap_full g _ := Prod.ext
    (congrArg (Sigma.mk _) (funext fun a => (obeval_toDom D hU g a.1.1 _ _).symm))
    (funext fun hS => (ob_absurd hU (ModalSys.noOpt_of_shaped hS)).elim)
  posStrength_full _ _ := Prod.ext rfl
    (funext fun hS => (ob_absurd hU (ModalSys.noOpt_of_shaped hS)).elim)
  necExtract_eval hT' _ := (ob_absurdT hU hT').elim
  necDup_eval hF' _ _ _ := (ob_absurdF hU hF').elim
  keepLift hF' := (ob_absurdF hU hF').elim
  posKeep_full hF' _ _ := (ob_absurdF hU hF').elim
  posSide_ext hV := (ob_absurd hU (ModalSys.noOpt_of_Five hV)).elim
  posSerial hDS s := obposSerial D hU hDS s
  Ind o o' := o = o'
  Ind_refl _ := rfl
  posSide_content hV := (ob_absurd hU (ModalSys.noOpt_of_Five hV)).elim
  necSide_exists hV := (ob_absurd hU (ModalSys.noOpt_of_Five hV)).elim
  posRet_exists hT' _ := (ob_absurdT hU hT').elim
  necRet_exists hT' _ := (ob_absurdT hU hT').elim
  Ret _ _ _ _ := False
  Ret_fwd := by intro _ _ _ _ _ _ _ h; exact h.elim
  Ret_conv hS := (ob_absurd hU (ModalSys.noOpt_of_BStrong hS)).elim
  backRet_exists hS := (ob_absurd hU (ModalSys.noOpt_of_BStrong hS)).elim
  posBack_exists hS := (ob_absurd hU (ModalSys.noOpt_of_BStrong hS)).elim

end OBArrow

end V12M
