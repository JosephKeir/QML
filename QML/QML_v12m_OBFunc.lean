import QML.QML_v12m_OBDom
import QML.QML_v12m_GCanonAlgA

/-!
# QML v12m — OB's model: the function algebra (docs §12.89, E2)

OA's `OAFunc` on `OBData`, with single arrows and the content read by substitution (`readS`).
T and 4 are off, so there is no `extract`, `dup` or `dkeep`.

* `obden_boxtm`, `obden_diatm_mem`, `obden_diatm_cont`: denotations along an arrow.
* `obTr_applyG`, `obTrX_applyG`, `readS_applyG`, `obContent_applyG`, `obContent_pair`: the
  translations commute with the algebra.
* ⭐`readS_optIn_mono`: a world's own term, moved into an arrow view and read at the name, is
  itself (a world's language reaches no content, `at_nameSub_optVal`); so ⭐`obContent_box`:
  `strength`'s necessary part, read through the arrow view, is its plain translation.
* ⭐`obrawEval`, ⭐`obden_applyG`, `obdefinable_rawEval`.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

/-! ## Reading at the name: the algebra and the world's own terms -/

section Read

variable (hO : ModalSys.Opt = true)

/-- Applying a definable map commutes with reading at the name. -/
theorem readS_applyG {w : BWorld σ} {x : VarSymb} (d : BWorld.ArrName hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) {A B : VarType} (g : GFunc σ A B) {a : Ann A}
    (t : Term σ ((w.ctx j).optIn x) A a) :
    readS hO d hj (Canon.applyG g t).2 = Canon.applyG g (readS hO d hj t).2 :=
  (Canon.applyG_subst g _ _ _ t).symm

/-- ⭐**At a world's own addresses the reading is the identity**: they are roots and their
    projections, never the content `x.dia`. -/
theorem at_nameSub_optVal {w : BWorld σ} {x : VarSymb} (d : BWorld.ArrName hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) : ∀ v T, (w.ctx j).ref v = some T →
      ((nameSub hO d hj).optVal x).at v = .ren v := by
  intro v
  induction v with
  | root r =>
      intro T _
      change ((nameSub hO d hj).optVal x) (.root r) = _
      rw [Subst.optVal_ne _ (fun h => by cases h)]
      rfl
  | step v s ih =>
      intro T hv
      by_cases hs : s.isStruct = true
      · have hv' := hv
        rw [Ctx.ref_step_proj _ _ hs] at hv'
        obtain ⟨U, hU, -⟩ := Option.bind_eq_some_iff.mp hv'
        change (if s.isStruct then (((nameSub hO d hj).optVal x).at v).proj s else _) = _
        rw [if_pos hs, ih U hU]
        rfl
      · have hd : (w.ctx j) (.step v s) = some T := by
          rwa [Ctx.ref_step_nonproj _ _ hs] at hv
        obtain ⟨r, hr⟩ := (w.flat j).ty _ _ hd
        cases hr

/-- ⭐**A world's own term, moved into an arrow view and read at the name, is itself.** -/
theorem readS_optIn_mono {w : BWorld σ} {x : VarSymb} (d : BWorld.ArrName hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) {A : VarType} {a : Ann A} (u : Term σ (w.ctx j) A a) :
    readS hO d hj (Term.mono (Ctx.le_optIn (w.ctx j) x) u) = ⟨_, u⟩ := by
  unfold readS
  rw [Term.subst_mono]
  refine (Term.subst_ren (Ctx.Le.refl _) _ _ _ (at_nameSub_optVal hO d hj) u).trans ?_
  rw [Term.mono_refl]

end Read

variable [Countable σ.FuncSyms] [Countable σ.RelSyms] {D : OBData σ} {hU : ModalSys.upOn = true}

/-! ## Possible objects: extents and contents -/

/-- A raw possible object's extent. -/
abbrev OBRDom.E {A : VarType} {s : D.W} (o : OBRDom D (.VTypeDia A) s) : Set (D.Acc s) :=
  Sigma.fst (β := fun E : Set (D.Acc s) => (a : E) → OBRDom D A a.1.1) o

/-- A raw possible object's contents along its extent. -/
abbrev OBRDom.c {A : VarType} {s : D.W} (o : OBRDom D (.VTypeDia A) s) :
    (a : o.E) → OBRDom D A a.1.1 :=
  Sigma.snd (β := fun E : Set (D.Acc s) => (a : E) → OBRDom D A a.1.1) o

/-- Two possible objects with one extent and equal contents along it are equal. -/
theorem ob_pos_ext_E {A : VarType} {s : D.W} {p q : OBRDom D (.VTypeDia A) s}
    (hE : p.E = q.E) (hc : ∀ b (hp : b ∈ p.E) (hq : b ∈ q.E), p.c ⟨b, hp⟩ = q.c ⟨b, hq⟩) :
    p = q := by
  obtain ⟨E, c⟩ := p
  obtain ⟨E', c'⟩ := q
  change E = E' at hE
  subst hE
  exact ob_pos_ext (funext fun b => hc b.1 b.2 b.2)

/-! ## Denotations along an arrow -/

theorem obden_boxtm {A : VarType} {a : Ann A} {Γ : Ctx} {s : D.W} {i : ℕ}
    (e : Γ.Le ((D.w s).ctx i)) (b : Term σ Γ.boxIn A a) (t : D.W) (hR : D.R s t) :
    obden D hU s i e (.boxtm b) ⟨t, ⟨hR⟩⟩ =
      obden D hU t (D.stg s t i) (Ctx.Le.refl _) (obTr D hR i (Term.mono e.boxIn b)).2 :=
  rfl

theorem obden_diatm_mem {A : VarType} {a : Ann A} {Γ : Ctx} {s : D.W} {i : ℕ}
    (e : Γ.Le ((D.w s).ctx i)) (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (b : Term σ (Γ.diaIn x) A a) (a' : D.Acc s) :
    a' ∈ (obden D hU s i e (.diatm x hx b)).E ↔ OBMem D hU s a' x :=
  Iff.rfl

/-- Along a member of its extent, a possible term's content is its body translated into the
    end's arrow view, read at the root's name. -/
theorem obden_diatm_cont {A : VarType} {a : Ann A} {Γ : Ctx} {s : D.W} {i : ℕ}
    (e : Γ.Le ((D.w s).ctx i)) (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (b : Term σ (Γ.diaIn x) A a) (a' : D.Acc s) (hm : a' ∈ (obden D hU s i e (.diatm x hx b)).E) :
    (obden D hU s i e (.diatm x hx b)).c ⟨_, hm⟩ =
      obden D hU a'.1 _ (Ctx.Le.refl _)
        (obContent (hU := hU) a' hm (hx.imp fun _ h => e.ref h) (Term.mono (e.diaIn x) b)).2 :=
  rfl

/-! ## The translations and the algebra -/

theorem obTr_applyG {s t : D.W} (h : D.R s t) (i : ℕ) {A C : VarType} (g : GFunc σ A C)
    {a : Ann A} (b : Term σ ((D.w s).ctx i).boxIn A a) :
    obTr D h i (Canon.applyG g b).2 = Canon.applyG g (obTr D h i b).2 :=
  (Canon.applyG_subst g _ _ _ b).symm

theorem obTrX_applyG {s t : D.W} (h : D.R s t) (i : ℕ) (x : VarSymb)
    (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) {A C : VarType} (g : GFunc σ A C)
    {a : Ann A} (u : Term σ (((D.w s).ctx i).diaIn x) A a) :
    obTrX D hU h i x hx (Canon.applyG g u).2 = Canon.applyG g (obTrX D hU h i x hx u).2 := by
  have hO := obO hU
  have hwx := boxIn_wit_of (arrowWit_of_upOn hU) hx.choose_spec
  have hθ := ok_eSW (D.entOk h i) (D.witOk h i)
  have hc := coh_eSW (D.entOk h i) (D.witOk h i)
  have hok := Subst.ok_optIn hθ hO hwx (hc.wit hO x _ hwx [] (WitE.lands_nil rfl)
      (by up_free)) rfl
  have hcoh := Subst.coh_optIn hθ hc hO hwx rfl
  exact (sig_subst _ hok hcoh (Canon.applyG_mono g _ u).symm).trans
    (Canon.applyG_subst g _ hok hcoh _).symm

theorem obTr_pair {s t : D.W} (h : D.R s t) (i : ℕ) {A C : VarType} {a₁ : Ann A} {a₂ : Ann C}
    (b : Term σ ((D.w s).ctx i).boxIn A a₁) (d : Term σ ((D.w s).ctx i).boxIn C a₂) :
    obTr D h i (.pair b d) = ⟨_, .pair (obTr D h i b).2 (obTr D h i d).2⟩ :=
  rfl

theorem obTrX_pair {s t : D.W} (h : D.R s t) (i : ℕ) (x : VarSymb)
    (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) {A C : VarType} {a₁ : Ann A}
    {a₂ : Ann C} (b : Term σ (((D.w s).ctx i).diaIn x) A a₁)
    (d : Term σ (((D.w s).ctx i).diaIn x) C a₂) :
    obTrX D hU h i x hx (.pair b d) =
      ⟨_, .pair (obTrX D hU h i x hx b).2 (obTrX D hU h i x hx d).2⟩ :=
  rfl

/-- ⭐**A witness's translation of a `□` view's term is the plain translation, weakened into the
    end's arrow view.** -/
theorem obTrX_box {s t : D.W} (h : D.R s t) (i : ℕ) (x : VarSymb)
    (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ ((D.w s).ctx i).boxIn A a) :
    obTrX D hU h i x hx (Term.mono (Ctx.le_boxIn_diaIn _ x) b) =
      ⟨_, Term.mono (Ctx.le_optIn _ (obawt D s t x)) (obTr D h i b).2⟩ := by
  have hO := obO hU
  have hwx := boxIn_wit_of (arrowWit_of_upOn hU) hx.choose_spec
  have hθ := ok_eSW (D.entOk h i) (D.witOk h i)
  have hc := coh_eSW (D.entOk h i) (D.witOk h i)
  change (⟨_, Term.subst _ _ _ _ (Term.mono _ (Term.mono _ b))⟩ : Σ c, Term σ _ _ c) = _
  rw [Term.mono_mono]
  exact congrArg (Sigma.mk _) (term_subst_optIn_mono _ hθ hc hO hwx rfl b)

theorem obContent_sigma {s : D.W} (a : D.Acc s) {x : VarSymb} (hm : OBMem D hU s a x) {i : ℕ}
    (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) {A : VarType}
    {p q : Σ c : Ann A, Term σ (((D.w s).ctx i).diaIn x) A c} (e : p = q) :
    obContent a hm hx p.2 = obContent a hm hx q.2 := by
  subst e
  rfl

/-- Translated and read at the name, a possible term's content commutes with applying a map. -/
theorem obContent_applyG {s : D.W} (a : D.Acc s) {x : VarSymb} (hm : OBMem D hU s a x) {i : ℕ}
    (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) {A C : VarType} (g : GFunc σ A C)
    {c : Ann A} (u : Term σ (((D.w s).ctx i).diaIn x) A c) :
    obContent a hm hx (Canon.applyG g u).2 = Canon.applyG g (obContent a hm hx u).2 := by
  have rd : ∀ {p q : Σ c' : Ann C, Term σ (((D.w a.1).ctx (max (D.stg s a.1 i)
        hm.name.i₀)).optIn (obawt D s a.1 x)) C c'}, p = q →
      readS (obO hU) hm.name (le_max_right _ _) p.2 =
        readS (obO hU) hm.name (le_max_right _ _) q.2 :=
    fun e => by subst e; rfl
  unfold obContent
  rw [obTrX_applyG]
  exact (rd (Canon.applyG_mono g _ _).symm).trans (readS_applyG (obO hU) hm.name _ g _)

/-- Translated and read at the name, a pair's content is the pair of contents. -/
theorem obContent_pair {s : D.W} (a : D.Acc s) {x : VarSymb} (hm : OBMem D hU s a x) {i : ℕ}
    (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) {A C : VarType} {a₁ : Ann A}
    {a₂ : Ann C} (b : Term σ (((D.w s).ctx i).diaIn x) A a₁)
    (d : Term σ (((D.w s).ctx i).diaIn x) C a₂) :
    obContent a hm hx (.pair b d) =
      ⟨_, .pair (obContent a hm hx b).2 (obContent a hm hx d).2⟩ := by
  unfold obContent
  rw [obTrX_pair]
  rfl

/-- ⭐**The necessary part of a `strength` pair, read through the arrow view, denotes its plain
    translation.** -/
theorem obContent_box {s : D.W} (a : D.Acc s) {x : VarSymb} (hm : OBMem D hU s a x) {i : ℕ}
    (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) {A : VarType} {c : Ann A}
    (b : Term σ ((D.w s).ctx i).boxIn A c) :
    obden D hU a.1 _ (Ctx.Le.refl _)
        (obContent a hm hx (Term.mono (Ctx.le_boxIn_diaIn _ x) b)).2 =
      obden D hU a.1 (D.stg s a.1 i) (Ctx.Le.refl _) (obTr D a.2.down i b).2 := by
  have hK := le_max_left (D.stg s a.1 i) hm.name.i₀
  have e : Term.mono (((D.w a.1).le hK).optIn _)
        (Term.mono (Ctx.le_optIn _ (obawt D s a.1 x)) (obTr D a.2.down i b).2) =
      Term.mono (Ctx.le_optIn _ _) (Term.mono ((D.w a.1).le hK) (obTr D a.2.down i b).2) := by
    rw [Term.mono_mono, Term.mono_mono]
  unfold obContent
  rw [obTrX_box]
  dsimp only
  rw [e, readS_optIn_mono]
  exact (obden_mono _ _ _ _ _).trans (obden_congr _ _ _ _ _ _)

/-! ## The function algebra on raw objects -/

variable (D hU) in
/-- ⭐The function algebra on raw objects.  T and 4 are off: no `extract`, `dup` or `dkeep`. -/
noncomputable def obrawEval :
    {A C : VarType} → GFunc σ A C → (s : D.W) → OBRDom D A s → OBRDom D C s
  | _, _, .id _, _, o => o
  | _, _, .comp g f, s, o => obrawEval g s (obrawEval f s o)
  | _, _, .fst, _, o => o.1
  | _, _, .snd, _, o => o.2
  | _, _, .pair f g, s, o => (obrawEval f s o, obrawEval g s o)
  | _, _, .unit _, _, _ => PUnit.unit
  | _, _, .func f args, s, o => (D.w s).canonFunc f (fun k => obrawEval (args k) s o)
  | _, _, .boxMap f, _, o => fun a => obrawEval f a.1 (o a)
  | _, _, .boxPair _ _, _, o => fun a => (o.1 a, o.2 a)
  | _, _, .boxUnit, _, _ => fun _ => PUnit.unit
  | _, _, .diaMap f, _, o => ⟨o.E, fun a => obrawEval f a.1.1 (o.c a)⟩
  | _, _, .strength _ _, _, o => ⟨o.2.E, fun a => (o.1 a.1, o.2.c a)⟩
  | _, _, .extract hT', _, _ => absurd hT' (by rw [ModalSys.noT_of_upOn hU]; decide)
  | _, _, .dup hF', _, _ => absurd hF' (by rw [ModalSys.noFour_of_upOn hU]; decide)
  | _, _, .dkeep hF', _, _ => absurd hF' (by rw [ModalSys.noFour_of_upOn hU]; decide)

theorem obden_varTerm {Γ : Ctx} (s : D.W) (i : ℕ) (e : Γ.Le ((D.w s).ctx i)) :
    ∀ p : (Σ b : Ann .Var, Term σ Γ .Var b),
      obden D hU s i e (Canon.varTerm p) = obden D hU s i e p.2
  | ⟨.var, _⟩ => rfl

theorem obden_var_mono {Γ : Ctx} {s : D.W} {i : ℕ} (e : Γ.Le ((D.w s).ctx i)) :
    ∀ u : Term σ Γ .Var .var, obden D hU s i e u = (D.w s).cls i (Term.mono e u)
  | .var _ _ => rfl
  | .func _ => rfl

/-- ⭐**Denoting a map applied to a term is applying the map to the denotation.** -/
theorem obden_applyG :
    ∀ {A C : VarType} (g : GFunc σ A C) {Γ : Ctx} {a : Ann A} (t : Term σ Γ A a)
      (s : D.W) (i : ℕ) (e : Γ.Le ((D.w s).ctx i)),
    obden D hU s i e (Canon.applyG g t).2 = obrawEval D hU g s (obden D hU s i e t)
  | _, _, .id _, _, _, _, _, _, _ => rfl
  | _, _, .comp g f, _, _, t, s, i, e =>
      (obden_applyG g _ s i e).trans
        (congrArg (obrawEval D hU g s) (obden_applyG f t s i e))
  | _, _, .fst, _, _, .pair _ _, _, _, _ => rfl
  | _, _, .snd, _, _, .pair _ _, _, _, _ => rfl
  | _, _, .pair f g, _, _, t, s, i, e =>
      Prod.ext (obden_applyG f t s i e) (obden_applyG g t s i e)
  | _, _, .unit _, _, _, _, _, _, _ => rfl
  | _, _, .func f args, _, _, t, s, i, e => by
      change obden D hU s i e (.func _) =
        (D.w s).canonFunc f (fun k => obrawEval D hU (args k) s (obden D hU s i e t))
      have hk : (fun k => obrawEval D hU (args k) s (obden D hU s i e t)) =
          fun k => (D.w s).cls i (Term.mono e (Canon.varTerm (Canon.applyG (args k) t))) := by
        funext k
        rw [← obden_applyG (args k) t s i e, ← obden_varTerm, obden_var_mono]
      rw [hk, BWorld.canonFunc_cls, obden_var_mono, Term.mono_fill, Spine.mono_ofFn]
      rfl
  | _, _, .boxMap f, _, _, .boxtm b, s, i, e => funext fun a => by
      obtain ⟨t, ⟨hR⟩⟩ := a
      change obden D hU s i e (.boxtm (Canon.applyG f b).2) ⟨t, ⟨hR⟩⟩ =
        obrawEval D hU f t (obden D hU s i e (.boxtm b) ⟨t, ⟨hR⟩⟩)
      rw [obden_boxtm e _ t hR, obden_boxtm e b t hR]
      refine (obden_sigma (Ctx.Le.refl _)
        ((congrArg (fun p => obTr D hR i p.2) (Canon.applyG_mono f e.boxIn b).symm).trans
          (obTr_applyG hR i f _))).trans ?_
      exact obden_applyG f _ t _ (Ctx.Le.refl _)
  | _, _, .boxPair _ _, _, _, .pair (.boxtm b) (.boxtm c), s, i, e => funext fun a => by
      obtain ⟨t, ⟨hR⟩⟩ := a
      change obden D hU s i e (.boxtm (.pair b c)) ⟨t, ⟨hR⟩⟩ =
        (obden D hU s i e (.boxtm b) ⟨t, ⟨hR⟩⟩, obden D hU s i e (.boxtm c) ⟨t, ⟨hR⟩⟩)
      rw [obden_boxtm e _ t hR, obden_boxtm e b t hR, obden_boxtm e c t hR]
      exact obden_sigma (Ctx.Le.refl _) (obTr_pair hR i _ _)
  | _, _, .boxUnit, _, _, .unit, _, _, _ => funext fun _ => rfl
  | _, _, .diaMap f, Γ, _, .diatm x hx c, s, i, e =>
      ob_pos_ext (funext fun a => by
        obtain ⟨⟨t, ⟨hR⟩⟩, hm⟩ := a
        change obden D hU t _ (Ctx.Le.refl _)
            (obContent (hU := hU) _ hm _ (Term.mono (e.diaIn x) (Canon.applyG f c).2)).2 =
          obrawEval D hU f t (obden D hU t _ (Ctx.Le.refl _)
            (obContent (hU := hU) _ hm _ (Term.mono (e.diaIn x) c)).2)
        refine (obden_sigma _ ((obContent_sigma ⟨t, ⟨hR⟩⟩ hm _
          (Canon.applyG_mono f (e.diaIn x) c).symm).trans
            (obContent_applyG ⟨t, ⟨hR⟩⟩ hm _ f _))).trans ?_
        exact obden_applyG f _ t _ (Ctx.Le.refl _))
  | _, _, .strength _ _, Γ, _, .pair (.boxtm b) (.diatm x hx c), s, i, e =>
      ob_pos_ext (funext fun a => by
        obtain ⟨⟨t, ⟨hR⟩⟩, hm⟩ := a
        have hb : Term.mono (e.diaIn x) (Term.mono (Ctx.le_boxIn_diaIn Γ x) b) =
            Term.mono (Ctx.le_boxIn_diaIn _ x) (Term.mono e.boxIn b) := by
          rw [Term.mono_mono, Term.mono_mono]
        change obden D hU t _ (Ctx.Le.refl _)
            (obContent (hU := hU) _ hm _ (Term.pair (Term.mono (e.diaIn x)
              (Term.mono (Ctx.le_boxIn_diaIn Γ x) b)) (Term.mono (e.diaIn x) c))).2 =
          (obden D hU s i e (.boxtm b) ⟨t, ⟨hR⟩⟩,
            obden D hU t _ (Ctx.Le.refl _)
              (obContent (hU := hU) _ hm _ (Term.mono (e.diaIn x) c)).2)
        rw [obContent_pair]
        refine Prod.ext ?_ rfl
        change obden D hU t _ (Ctx.Le.refl _)
            (obContent (hU := hU) _ hm _
              (Term.mono (e.diaIn x) (Term.mono (Ctx.le_boxIn_diaIn Γ x) b))).2 = _
        rw [hb]
        exact (obContent_box ⟨t, ⟨hR⟩⟩ hm _ (Term.mono e.boxIn b)).trans
          (obden_boxtm e b t hR).symm)
  | _, _, .extract hT', _, _, _, _, _, _ =>
      absurd hT' (by rw [ModalSys.noT_of_upOn hU]; decide)
  | _, _, .dup hF', _, _, _, _, _, _ =>
      absurd hF' (by rw [ModalSys.noFour_of_upOn hU]; decide)
  | _, _, .dkeep hF', _, _, _, _, _, _ =>
      absurd hF' (by rw [ModalSys.noFour_of_upOn hU]; decide)

/-- ⭐Definable objects are closed under the function algebra. -/
theorem obdefinable_rawEval {A C : VarType} (g : GFunc σ A C) {s : D.W}
    {o : OBRDom D A s} (h : OBDefinable D hU A s o) :
    OBDefinable D hU C s (obrawEval D hU g s o) := by
  obtain ⟨i, a, t, rfl⟩ := h
  exact ⟨i, _, (Canon.applyG g t).2, obden_applyG g t s i _⟩

end OBArrow

end V12M
