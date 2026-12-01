import QML.QML_v12m_OBLimit
import QML.QML_v12m_OBName
import QML.QML_v12m_GPathA
import QML.QML_v12m_BArrName

/-!
# QML v12m — OB's model: raw objects and denotations (docs §12.89, E2)

OA's `OADom` on `OBData`: an arrow is a single edge (no paths), translated along `eSW` at the
arrow's item and witness maps.

* `Ctx.Flat.contentFree`: nothing else in a flat context reaches into a witness's content.
* ⭐`readS`: an arrow witness's view read at its name **by substitution** (`setWit y (.val c)`,
  `optVal`; §12.90), in place of `ArrName.readAt`, which needs `⇑` off.  `readS_mono`.
* `obTr`, `obTrX`: a `□` view's term, and a `◇_x` body into the end's arrow view, translated along
  an arrow; `obTrX_mono`.
* **Raw objects** (`OBRDom`): a necessary object has a value along each arrow, a possible object
  an extent and a value along each of its arrows.
* ⭐`obden`: the denotation.  `□b` along an arrow is `b` translated, denoted at the end; `◇_x b`
  has the arrows whose end has `x`'s witness root present (`OBMem`), with content `b` translated
  into the arrow view and read at the root's name (`obContent`).  `obden_mono`, ⭐`obden_congr`.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

/-- ⭐**A flat context's witness has nothing in its content**: declarations and witnesses are
    roots, and a witness root is not declared. -/
theorem Ctx.Flat.contentFree {Γ : Ctx} (hf : Γ.Flat) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) : Γ.ContentFree y := by
  obtain ⟨r, rfl⟩ := hf.wit _ _ hy
  intro w hw p q he
  have hrt : w.rt = .free r := by
    have := congrArg VarSymb.rt he
    rwa [VarSymb.ext_rt, VarSymb.ext_rt] at this
  rcases hw with ⟨T, hT⟩ | ⟨⟨Y, hY⟩, hne⟩
  · obtain ⟨d, U, hd, π, rfl, -, -⟩ := Ctx.ref_decomp _ _ hT
    obtain ⟨r', rfl⟩ := hf.ty _ _ hd
    rw [VarSymb.ext_rt] at hrt
    cases hrt
    rw [hf.excl _ _ hy] at hd
    cases hd
  · obtain ⟨r', rfl⟩ := hf.wit _ _ hY
    cases hrt
    exact hne rfl

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

theorem obO (hU : ModalSys.upOn = true) : ModalSys.Opt = true :=
  (ModalSys.arrowWit_iff.mp (arrowWit_of_upOn hU)).1

theorem obKO (hU : ModalSys.upOn = true) : ModalSys.keepOpt = false :=
  (ModalSys.arrowWit_iff.mp (arrowWit_of_upOn hU)).2

/-! ## Reading at a name by substitution -/

section Read

variable (hO : ModalSys.Opt = true)

/-- The name's term at a stage past it. -/
abbrev nameTm {w : BWorld σ} {x : VarSymb} (d : BWorld.ArrName hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) : Term σ (w.ctx j) d.A (Ann.eta (.root (.free d.c)) d.A) :=
  Term.eta (.root (.free d.c)) d.A (d.declName hj)

/-- The substitution reading `x`'s view at the name: `x` to the value. -/
abbrev nameSub {w : BWorld σ} {x : VarSymb} (d : BWorld.ArrName hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) : Subst σ (w.ctx j) :=
  Subst.setWit (w.ctx j) x (.val (nameTm hO d hj))

theorem nameSub_ok {w : BWorld σ} {x : VarSymb} (d : BWorld.ArrName hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) : Subst.Ok (w.ctx j) (nameSub hO d hj) :=
  Subst.ok_setWit (Ctx.Le.refl _) (d.decl hj) (e := .val _) rfl

theorem nameSub_coh {w : BWorld σ} {x : VarSymb} (d : BWorld.ArrName hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) :
    Subst.Coh (Subst.setWitIdx x (.val (nameTm hO d hj))) (w.ctx j) (nameSub hO d hj) :=
  Subst.coh_setWit (Ctx.Le.refl _) (d.decl hj) ((w.flat j).contentFree (d.decl hj))
    (e := .val _) rfl fun h => (h : False).elim

/-- ⭐**A body of `x`'s arrow view read at the name, by substitution**: its content `x.dia` to the
    name. -/
noncomputable def readS {w : BWorld σ} {x : VarSymb} (d : BWorld.ArrName hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) {A : VarType} {a : Ann A} (t : Term σ ((w.ctx j).optIn x) A a) :
    Σ b : Ann A, Term σ (w.ctx j) A b :=
  ⟨_, Term.subst (Subst.setWitIdx x (.val (nameTm hO d hj))) ((nameSub hO d hj).optVal x)
    (Subst.ok_optVal (nameSub_ok hO d hj) hO (d.decl hj) (setWit_val_isVal _))
    (Subst.coh_optVal (nameSub_ok hO d hj) (nameSub_coh hO d hj) hO (d.decl hj)
      (setWit_val_isVal _)) t⟩

/-- The reading at a later stage: the name weakened. -/
theorem sim_nameSub_mono {w : BWorld σ} {x : VarSymb} (d : BWorld.ArrName hO w x) {j k : ℕ}
    (hj : d.i₀ ≤ j) (hk : d.i₀ ≤ k) (hjk : j ≤ k) :
    Subst.Sim (w.ctx j) ((nameSub hO d hj).mono (w.le hjk)) (nameSub hO d hk) := by
  refine Subst.sim_of (fun v T _ _ => .refl _) fun _ y Y _ => ?_
  by_cases h : y = x
  · subst h
    change WitE.Sim Y (WitE.mono _ ((nameSub hO d hj).wit y)) ((nameSub hO d hk).wit y)
    rw [Subst.setWit_wit_self, Subst.setWit_wit_self]
    change WitE.Sim Y (.val (Term.mono _ (nameTm hO d hj))) (.val (nameTm hO d hk))
    rw [Term.mono_eta]
    exact .refl _
  · change WitE.Sim Y (WitE.mono _ ((nameSub hO d hj).wit y)) ((nameSub hO d hk).wit y)
    rw [Subst.setWit_wit_ne h, Subst.setWit_wit_ne h]
    exact .refl _

/-- ⭐`readS` commutes with raising the stage. -/
theorem readS_mono {w : BWorld σ} {x : VarSymb} (d : BWorld.ArrName hO w x) {j k : ℕ}
    (hj : d.i₀ ≤ j) (hk : d.i₀ ≤ k) (hjk : j ≤ k) {A : VarType} {a : Ann A}
    (t : Term σ ((w.ctx j).optIn x) A a) :
    (⟨_, Term.mono (w.le hjk) (readS hO d hj t).2⟩ : Σ b, Term σ (w.ctx k) A b) =
      readS hO d hk (Term.mono ((w.le hjk).optIn x) t) := by
  have hv : (((nameSub hO d hj).mono (w.le hjk)).wit x).isVal = true := by
    change (WitE.mono _ ((nameSub hO d hj).wit x)).isVal = true
    rw [Subst.setWit_wit_self]
    rfl
  have hok := nameSub_ok hO d hj
  have hcoh := nameSub_coh hO d hj
  unfold readS
  rw [Term.mono_subst, Term.subst_mono]
  refine (Term.subst_congr _ (((nameSub hO d hj).mono (w.le hjk)).optVal x) _
    (Subst.ok_optVal (Subst.ok_mono hok (w.le hjk)) hO (d.decl hj) hv) _
    (Subst.coh_optVal (Subst.ok_mono hok (w.le hjk)) (Subst.coh_mono hcoh (w.le hjk)) hO
      (d.decl hj) hv)
    (Subst.sim_optVal_mono _ (w.le hjk) x).ty t).trans ?_
  exact Term.subst_congr _ _ _ _ _ _
    (Subst.sim_optVal (sim_nameSub_mono hO d hj hk hjk) hO (d.decl hj) hv).ty t

end Read

/-! ## Translating along an arrow -/

variable [Countable σ.FuncSyms] [Countable σ.RelSyms] (D : OBData σ)
  (hU : ModalSys.upOn = true)

/-- The arrows out of a world. -/
abbrev OBData.Acc (s : D.W) : Type := Σ t, PLift (D.R s t)

/-- ⭐**A `□` view's term translated along an arrow.** -/
noncomputable def obTr {s t : D.W} (h : D.R s t) (i : ℕ) {A : VarType} {a : Ann A}
    (b : Term σ ((D.w s).ctx i).boxIn A a) : Σ c : Ann A, Term σ ((D.w t).ctx (D.stg s t i)) A c :=
  ⟨_, Term.subst (eIdxW (D.f s t) (D.fw s t)) (eSW σ _ (D.f s t) (D.fw s t))
    (ok_eSW (D.entOk h i) (D.witOk h i)) (coh_eSW (D.entOk h i) (D.witOk h i)) b⟩

/-- `x`'s witness root at the end of an arrow. -/
noncomputable abbrev obawt (s t : D.W) (x : VarSymb) : VarSymb := eIdxW (D.f s t) (D.fw s t) x

/-- ⭐**A `◇_x` body translated along an arrow into the end's arrow view**: the `◇` view into the
    `□` view with `x` opened, then the arrow opened at the witness root (`Subst.optIn`). -/
noncomputable def obTrX {s t : D.W} (h : D.R s t) (i : ℕ) (x : VarSymb)
    (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (u : Term σ (((D.w s).ctx i).diaIn x) A a) :
    Σ b : Ann A, Term σ (((D.w t).ctx (D.stg s t i)).optIn (obawt D s t x)) A b :=
  ⟨_, Term.subst (eIdxW (D.f s t) (D.fw s t))
    ((eSW σ _ (D.f s t) (D.fw s t)).optIn x (eIdxW (D.f s t) (D.fw s t) x))
    (Subst.ok_optIn (ok_eSW (D.entOk h i) (D.witOk h i)) (obO hU)
      (boxIn_wit_of (arrowWit_of_upOn hU) hx.choose_spec)
      ((coh_eSW (D.entOk h i) (D.witOk h i)).wit (obO hU) x _
        (boxIn_wit_of (arrowWit_of_upOn hU) hx.choose_spec) [] (WitE.lands_nil rfl)
        (by up_free)) rfl)
    (Subst.coh_optIn (ok_eSW (D.entOk h i) (D.witOk h i))
      (coh_eSW (D.entOk h i) (D.witOk h i)) (obO hU)
      (boxIn_wit_of (arrowWit_of_upOn hU) hx.choose_spec) rfl)
    (Term.mono (Ctx.le_diaIn_boxIn_optIn' (obO hU) hx (obKO hU)) u)⟩

variable {D}

/-- ⭐A `□` view's term translated at a later stage is the translation weakened. -/
theorem obTr_mono {s t : D.W} (h : D.R s t) {i i' : ℕ} (hii : i ≤ i') {A : VarType}
    {a : Ann A} (b : Term σ ((D.w s).ctx i).boxIn A a) :
    (⟨_, Term.mono ((D.w t).le (D.stg_mono h hii)) (obTr D h i b).2⟩ :
        Σ c, Term σ ((D.w t).ctx (D.stg s t i')) A c) =
      obTr D h i' (Term.mono ((D.w s).le hii).boxIn b) := by
  change (⟨_, Term.mono _ (Term.subst _ _ _ _ b)⟩ : Σ c, Term σ _ _ c) =
    ⟨_, Term.subst _ _ _ _ (Term.mono _ b)⟩
  rw [Term.mono_subst, Term.subst_mono]
  exact Term.subst_congr _ _ _ _ _ _ (sim_eSW_mono _ (D.entOk h i)).ty b

/-- ⭐A `◇_x` body translated at a later stage is the translation weakened. -/
theorem obTrX_mono {s t : D.W} (h : D.R s t) {i i' : ℕ} (hii : i ≤ i') (x : VarSymb)
    (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ (((D.w s).ctx i).diaIn x) A a) :
    (⟨_, Term.mono (((D.w t).le (D.stg_mono h hii)).optIn _) (obTrX D hU h i x hx b).2⟩ :
        Σ c, Term σ (((D.w t).ctx (D.stg s t i')).optIn (obawt D s t x)) A c) =
      obTrX D hU h i' x (hx.imp fun _ e => ((D.w s).le hii).ref e)
        (Term.mono (((D.w s).le hii).diaIn x) b) := by
  have hO := obO hU
  have hwx := boxIn_wit_of (arrowWit_of_upOn hU) hx.choose_spec
  have hg := (D.w t).le (D.stg_mono h hii)
  have hok := ok_eSW (D.entOk h i) (D.witOk h i)
  have hcoh := coh_eSW (D.entOk h i) (D.witOk h i)
  have hw := hcoh.wit hO x _ hwx [] (WitE.lands_nil rfl) (by up_free)
  change (⟨_, Term.mono _ (Term.subst _ _ _ _ (Term.mono _ b))⟩ : Σ c, Term σ _ _ c) =
    ⟨_, Term.subst _ _ _ _ (Term.mono _ (Term.mono _ b))⟩
  rw [Term.mono_subst, Term.mono_mono, Term.subst_mono, Term.subst_mono]
  refine (term_subst_congr_le (Ctx.le_diaIn_boxIn_optIn' hO hx (obKO hU)) _
    (((eSW σ _ (D.f s t) (D.fw s t)).mono hg).optIn x _) _
    ((Subst.ok_optIn (Subst.ok_mono hok hg) hO hwx hw rfl).restrict
      (Ctx.le_diaIn_boxIn_optIn' hO hx (obKO hU))) _
    ((Subst.coh_optIn (Subst.ok_mono hok hg) (Subst.coh_mono hcoh hg) hO hwx rfl).restrict
      (Ctx.le_diaIn_boxIn_optIn' hO hx (obKO hU)))
    (Subst.sim_optIn_mono _ hg x _).ty b).trans ?_
  exact term_subst_congr_le (Ctx.le_diaIn_boxIn_optIn' hO hx (obKO hU)) _ _ _ _ _ _
    (Subst.sim_optIn (sim_eSW_mono hg (D.entOk h i)) hO hwx hw).ty b

variable (D)

/-! ## Raw objects and denotations -/

/-- ⭐**An arrow in a possible object's canonical extent**: its end has `x`'s witness root
    present. -/
abbrev OBMem (s : D.W) (a : D.Acc s) (x : VarSymb) : Prop :=
  BWorld.ArrPres (obO hU) (D.w a.1) (obawt D s a.1 x)

/-- Raw objects of a type at a world: no shapes. -/
def OBRDom : VarType → D.W → Type
  | .Var, s => (D.w s).D
  | .VTypeOne, _ => PUnit
  | .VTypeProd A C, s => OBRDom A s × OBRDom C s
  | .VTypeBox A, s => (a : D.Acc s) → OBRDom A a.1
  | .VTypeDia A, s => Σ E : Set (D.Acc s), (a : E) → OBRDom A a.1.1

variable {D hU}

/-- The content of `◇_x b` along a member of its extent: `b` translated into the end's arrow view,
    read at the root's name, at a stage past the name. -/
noncomputable def obContent {s : D.W} (a : D.Acc s) {x : VarSymb} (hm : OBMem D hU s a x)
    {i : ℕ} (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) {A : VarType} {c : Ann A}
    (b : Term σ (((D.w s).ctx i).diaIn x) A c) :
    Σ c' : Ann A, Term σ ((D.w a.1).ctx (max (D.stg s a.1 i) hm.name.i₀)) A c' :=
  readS (obO hU) hm.name (le_max_right _ _)
    (Term.mono (((D.w a.1).le (le_max_left _ _)).optIn _) (obTrX D hU a.2.down i x hx b).2)

variable (D hU)

/-- ⭐**The denotation of a term at a world**, computed at a stage containing its context. -/
noncomputable def obden : {A : VarType} → {a : Ann A} → {Γ : Ctx} → (s : D.W) → (i : ℕ) →
    Γ.Le ((D.w s).ctx i) → Term σ Γ A a → OBRDom D A s
  | _, _, _, s, i, e, .var v hv => (D.w s).cls i (.var v (e.ref hv))
  | _, _, _, s, i, e, .func f => (D.w s).cls i (Term.mono e (.func f))
  | _, _, _, _, _, _, .unit => PUnit.unit
  | _, _, _, s, i, e, .pair t u => (obden s i e t, obden s i e u)
  | _, _, _, s, i, e, .boxtm b => fun a =>
      obden a.1 (D.stg s a.1 i) (Ctx.Le.refl _) (obTr D a.2.down i (Term.mono e.boxIn b)).2
  | _, _, _, s, _, e, .diatm x hx t =>
      ⟨{a | OBMem D hU s a x}, fun a =>
        obden a.1.1 _ (Ctx.Le.refl _)
          (obContent (hU := hU) a.1 a.2 (hx.imp fun _ h => e.ref h) (Term.mono (e.diaIn x) t)).2⟩
  termination_by structural A => A

variable {D hU}

theorem obden_sigma {A : VarType} {Γ : Ctx} {s : D.W} {i : ℕ}
    (e : Γ.Le ((D.w s).ctx i)) {p q : Σ b : Ann A, Term σ Γ A b} (h : p = q) :
    obden D hU s i e p.2 = obden D hU s i e q.2 := by
  subst h
  rfl

/-- A possible object is determined by its contents along its extent. -/
theorem ob_pos_ext {s : D.W} {A : VarType} {E : Set (D.Acc s)}
    {c c' : (a : E) → OBRDom D A a.1.1} (h : c = c') :
    (⟨E, c⟩ : OBRDom D (.VTypeDia A) s) = ⟨E, c'⟩ := by
  subst h
  rfl

/-- The denotation commutes with weakening. -/
theorem obden_mono : ∀ {A : VarType} {a : Ann A} {Γ Γ' : Ctx} (h : Γ.Le Γ')
    (t : Term σ Γ A a) (s : D.W) (i : ℕ) (e : Γ'.Le ((D.w s).ctx i)),
    obden D hU s i e (Term.mono h t) = obden D hU s i (h.trans e) t
  | _, _, _, _, _, .var _ _, _, _, _ => rfl
  | _, _, _, _, h, .func f, s, i, e => by
      change (D.w s).cls i (Term.mono e (Term.mono h (.func f))) =
        (D.w s).cls i (Term.mono (h.trans e) (.func f))
      rw [Term.mono_mono]
  | _, _, _, _, _, .unit, _, _, _ => rfl
  | _, _, _, _, h, .pair t u, s, i, e => Prod.ext (obden_mono h t s i e) (obden_mono h u s i e)
  | _, _, _, _, h, .boxtm t, s, i, e => funext fun a => by
      change obden D hU s i e (.boxtm (Term.mono h.boxIn t)) a =
        obden D hU s i (h.trans e) (.boxtm t) a
      simp only [obden]
      rw [Term.mono_mono]
  | _, _, _, _, h, .diatm x hx t, s, i, e => by
      change obden D hU s i e (.diatm x _ (Term.mono (h.diaIn x) t)) = _
      simp only [obden]
      refine ob_pos_ext (funext fun a => ?_)
      rw [Term.mono_mono]
  termination_by structural A => A

/-- Raising the stage of a translated body, read at the name, is weakening. -/
theorem obContent_mono {s : D.W} (a : D.Acc s) {x : VarSymb} (hm : OBMem D hU s a x) {i i' : ℕ}
    (hii : i ≤ i') (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) {A : VarType}
    {c : Ann A} (b : Term σ (((D.w s).ctx i).diaIn x) A c) :
    (⟨_, Term.mono ((D.w a.1).le (max_le_max (D.stg_mono a.2.down hii) (le_refl _)))
        (obContent a hm hx b).2⟩ : Σ c' : Ann A, Term σ _ A c') =
      obContent a hm (hx.imp fun _ e => ((D.w s).le hii).ref e)
        (Term.mono (((D.w s).le hii).diaIn x) b) := by
  have hm' := max_le_max (D.stg_mono a.2.down hii) (le_refl hm.name.i₀)
  have e := obTrX_mono hU a.2.down hii x hx b
  have rd : ∀ {q q' : Σ c' : Ann A, Term σ (((D.w a.1).ctx (max (D.stg s a.1 i')
        hm.name.i₀)).optIn (obawt D s a.1 x)) A c'}, q = q' →
      readS (obO hU) hm.name (le_max_right _ _) q.2 =
        readS (obO hU) hm.name (le_max_right _ _) q'.2 :=
    fun e => by subst e; rfl
  have k2 : (⟨_, Term.mono (((D.w a.1).le hm').optIn _)
        (Term.mono (((D.w a.1).le (le_max_left (D.stg s a.1 i) hm.name.i₀)).optIn _)
          (obTrX D hU a.2.down i x hx b).2)⟩ :
        Σ c', Term σ (((D.w a.1).ctx (max (D.stg s a.1 i') hm.name.i₀)).optIn
          (obawt D s a.1 x)) A c') =
      ⟨_, Term.mono (((D.w a.1).le (le_max_left (D.stg s a.1 i') hm.name.i₀)).optIn _)
        (obTrX D hU a.2.down i' x (hx.imp fun _ e => ((D.w s).le hii).ref e)
          (Term.mono (((D.w s).le hii).diaIn x) b)).2⟩ := by
    rw [← e, Term.mono_mono, Term.mono_mono]
  unfold obContent
  exact (readS_mono (obO hU) hm.name (le_max_right _ _) (le_max_right _ _) hm' _).trans (rd k2)

/-- ⭐**The denotation does not depend on the stage it is computed at.** -/
theorem obden_congr : ∀ {A : VarType} {a : Ann A} {Γ : Ctx} (t : Term σ Γ A a) (s : D.W)
    (i j : ℕ) (e : Γ.Le ((D.w s).ctx i)) (e' : Γ.Le ((D.w s).ctx j)),
    obden D hU s i e t = obden D hU s j e' t
  | _, _, _, .var _ _, s, i, j, _, _ =>
      Quotient.sound (BWorld.TEq_of_lift_eq (w := D.w s) (le_max_left i j)
        (le_max_right i j) rfl)
  | _, _, _, .func _, s, i, j, _, _ =>
      Quotient.sound (BWorld.TEq_of_lift_eq (w := D.w s) (le_max_left i j)
        (le_max_right i j) ((Term.mono_mono _ _ _).trans (Term.mono_mono _ _ _).symm))
  | _, _, _, .unit, _, _, _, _, _ => rfl
  | _, _, _, .pair t u, s, i, j, e, e' =>
      Prod.ext (obden_congr t s i j e e') (obden_congr u s i j e e')
  | _, _, Γ, .boxtm t, s, i, j, e, e' => funext fun a => by
      simp only [obden]
      set K := max i j
      have side : ∀ (k : ℕ) (hk : k ≤ K) (ek : Γ.Le ((D.w s).ctx k)),
          obden D hU a.1 (D.stg s a.1 k) (Ctx.Le.refl _)
              (obTr D a.2.down k (Term.mono ek.boxIn t)).2 =
            obden D hU a.1 (D.stg s a.1 K) (Ctx.Le.refl _)
              (obTr D a.2.down K (Term.mono (ek.trans ((D.w s).le hk)).boxIn t)).2 := by
        intro k hk ek
        refine (obden_congr _ a.1 _ (D.stg s a.1 K) (Ctx.Le.refl _)
          ((D.w a.1).le (D.stg_mono a.2.down hk))).trans ?_
        refine ((obden_mono ((D.w a.1).le (D.stg_mono a.2.down hk)) _ a.1 _
          (Ctx.Le.refl _)).symm).trans ?_
        refine obden_sigma _ ((obTr_mono a.2.down hk _).trans ?_)
        rw [Term.mono_mono]
      exact (side i (le_max_left _ _) e).trans (side j (le_max_right _ _) e').symm
  | _, _, Γ, .diatm x hx t, s, i, j, e, e' =>
      ob_pos_ext (funext fun a => by
        set K := max i j
        have side : ∀ (k : ℕ) (hk : k ≤ K) (ek : Γ.Le ((D.w s).ctx k)),
            obden D hU a.1.1 _ (Ctx.Le.refl _)
                (obContent (hU := hU) a.1 a.2 (hx.imp fun _ h => ek.ref h)
                  (Term.mono (ek.diaIn x) t)).2 =
              obden D hU a.1.1 _ (Ctx.Le.refl _)
                (obContent (hU := hU) a.1 a.2 (hx.imp fun _ h => (ek.trans ((D.w s).le hk)).ref h)
                  (Term.mono ((ek.trans ((D.w s).le hk)).diaIn x) t)).2 := by
          intro k hk ek
          have hm' := max_le_max (D.stg_mono a.1.2.down hk) (le_refl a.2.name.i₀)
          refine (obden_congr _ a.1.1 _ _ (Ctx.Le.refl _) ((D.w a.1.1).le hm')).trans ?_
          refine ((obden_mono ((D.w a.1.1).le hm') _ a.1.1 _ (Ctx.Le.refl _)).symm).trans ?_
          refine obden_sigma _ ((obContent_mono a.1 a.2 hk _ _).trans ?_)
          rw [Term.mono_mono]
        exact (side i (le_max_left _ _) e).trans (side j (le_max_right _ _) e').symm)
  termination_by structural A => A

/-! ## Definable objects -/

variable (D hU) in
/-- ⭐The raw objects denoted by terms. -/
def OBDefinable (A : VarType) (s : D.W) (o : OBRDom D A s) : Prop :=
  ∃ (i : ℕ) (a : Ann A) (t : Term σ ((D.w s).ctx i) A a), obden D hU s i (Ctx.Le.refl _) t = o

theorem obdefinable_den {A : VarType} {a : Ann A} {Γ : Ctx} {s : D.W} {i : ℕ}
    (e : Γ.Le ((D.w s).ctx i)) (t : Term σ Γ A a) :
    OBDefinable D hU A s (obden D hU s i e t) :=
  ⟨i, a, Term.mono e t, by rw [obden_mono]⟩

end OBArrow

end V12M
