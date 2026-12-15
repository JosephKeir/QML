import QML.QML_v14_Compile
import QML.QML_v14_SemEta

/-!
# QML v14 — the onto conditions on models

Step 5c (plan §7.2j).  The strong laws' onto rows are axioms (`LawInst`, premise `⊤`); a model
satisfies them when its maps are onto along arrows of the kinds whose flags are on
(`Model.Onto`).  As with `Model.Closed`, the condition is stated for the families that
well-formed types mean under a map of references `ws` respecting a tree's arrows: the canonical
model's carriers exist only for syntactic families.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- ⭐**The onto conditions** (step 5c): along an arrow of a kind whose flag is on, every object
    of a well-formed `ν`-type's value type is some `ν`-object's value. -/
structure Model.Onto (M : Model.{u} σ) : Prop where
  box : ∀ {k : Kind}, ModalSys.onto .box k = true → ∀ (V : View) (B : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    V.WfTy (.nu B) → ∀ {v : M.frame.W}, M.frame.RelK k (ws (.free V.focus)) v →
    ∀ x : M.frame.Dom (ws (.free V.focus)) (SemTy.ofTy (RefMap.cons v ws) (ws (.free V.focus)) B),
      ∃ n : M.frame.Nec (ws (.free V.focus))
          (fun u => SemTy.ofTy (RefMap.cons u ws) (ws (.free V.focus)) B),
        ∀ h, M.ev n v h = x
  /-- Along an arrow of a kind whose flag is on, every object of a well-formed `◇`-type's content
      type at the successor is some possible object's content there. -/
  dia : ∀ {k : Kind}, ModalSys.onto .dia k = true → ∀ (V : View) (A : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    V.WfTy (.dia A) → ∀ {v : M.frame.W}, M.frame.RelK k (ws (.free V.focus)) v →
    ∀ x : M.frame.Dom v (SemTy.ofTy (RefMap.cons v ws) v A),
      ∃ p : M.frame.Pos (ws (.free V.focus)) (fun u => SemTy.ofTy (RefMap.cons u ws) u A),
        ∃ h : M.ext p v, M.cont p v h = x
  /-- Strong D: at every world some possible object of `◇𝟙` has a nonempty extent. -/
  dStrong : ModalSys.DStrongW = true → ∀ w : M.frame.W,
    ∃ p : M.frame.Pos w (fun _ => .unit), ∃ v, M.ext p v

variable {M : Model.{u} σ}

/-- An object read at a type equal to its own. -/
theorem Frame.Obj.mk_cast {F : Frame.{u} σ} {w : F.W} {S S' : SemTy F.W} (e : S = S')
    (x : F.Dom w S) : (⟨w, S', cast (congrArg (F.Dom w) e) x⟩ : F.Obj) = ⟨w, S, x⟩ := by
  subst e
  rfl

/-- ⭐**The box onto condition in an environment's terms.** -/
theorem Model.Onto.box_env (hO : M.Onto) {k : Kind} (hs : ModalSys.onto .box k = true)
    {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {B : Ty} (hB : Γ.toView.WfTy (.nu B)) {t : Pos}
    (hk : M.frame.RelK k (η.world Γ.focus) (η.world t))
    (x : M.frame.Dom (η.world Γ.focus) (η.semTy (Bnd.cons (η.world t) η.ρ₀) (η.world Γ.focus) B)) :
    ∃ y : M.frame.Nec (η.world Γ.focus)
        (fun u => η.semTy (Bnd.cons u η.ρ₀) (η.world Γ.focus) B),
      ∀ h, M.ev y (η.world t) h = x := by
  have hfam : ∀ u, η.semTy (Bnd.cons u η.ρ₀) (η.world Γ.focus) B =
      SemTy.ofTy (RefMap.cons u (η.wsem η.ρ₀)) (η.world Γ.focus) B := fun u => by
    rw [Env.semTy_ofTy, Env.wsem_cons]
  have key : ∀ G : M.frame.W → SemTy M.frame.W,
      G = (fun u => SemTy.ofTy (RefMap.cons u (η.wsem η.ρ₀)) (η.world Γ.focus) B) →
      ∀ x : M.frame.Dom (η.world Γ.focus) (G (η.world t)),
        ∃ y : M.frame.Nec (η.world Γ.focus) G, ∀ h, M.ev y (η.world t) h = x := by
    intro G hG
    subst hG
    exact hO.box hs Γ.toView B (η.wsem η.ρ₀) hη.arrowW hB hk
  exact key _ (funext hfam) x

/-- ⭐**The dia onto condition in an environment's terms.** -/
theorem Model.Onto.dia_env (hO : M.Onto) {k : Kind} (hs : ModalSys.onto .dia k = true)
    {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty} (hA : Γ.toView.WfTy (.dia A)) {t : Pos}
    (hk : M.frame.RelK k (η.world Γ.focus) (η.world t))
    (x : M.frame.Dom (η.world t) (η.semTy (Bnd.cons (η.world t) η.ρ₀) (η.world t) A)) :
    ∃ p : M.frame.Pos (η.world Γ.focus) (fun u => η.semTy (Bnd.cons u η.ρ₀) u A),
      ∃ h : M.ext p (η.world t), M.cont p (η.world t) h = x := by
  have hfam : ∀ u, η.semTy (Bnd.cons u η.ρ₀) u A =
      SemTy.ofTy (RefMap.cons u (η.wsem η.ρ₀)) u A := fun u => by
    rw [Env.semTy_ofTy, Env.wsem_cons]
  have key : ∀ G : M.frame.W → SemTy M.frame.W,
      G = (fun u => SemTy.ofTy (RefMap.cons u (η.wsem η.ρ₀)) u A) →
      ∀ x : M.frame.Dom (η.world t) (G (η.world t)),
        ∃ p : M.frame.Pos (η.world Γ.focus) G, ∃ h : M.ext p (η.world t),
          M.cont p (η.world t) h = x := by
    intro G hG
    subst hG
    exact hO.dia hs Γ.toView A (η.wsem η.ρ₀) hη.arrowW hA hk
  exact key _ (funext hfam) x

theorem Env.set_root_eq (η : Env M) {r r' : Root} (o : M.frame.Obj) (h : r' = r) :
    (η.set r o).root r' = some o := if_pos h

theorem Env.set_root_ne (η : Env M) {r r' : Root} (o : M.frame.Obj) (h : r' ≠ r) :
    (η.set r o).root r' = η.root r' := if_neg h

/-- Objects equal as objects have heterogeneously equal values. -/
theorem Frame.Obj.heq_of_eq {F : Frame.{u} σ} {w : F.W} {S S' : SemTy F.W} {a : F.Dom w S}
    {b : F.Dom w S'} (h : (⟨w, S, a⟩ : F.Obj) = ⟨w, S', b⟩) : HEq a b := by
  cases h
  rfl

/-- A preimage in a family equal to another is one there. -/
theorem Model.nec_transfer {w v : M.frame.W} {G₁ G₂ : M.frame.W → SemTy M.frame.W}
    (eG : G₁ = G₂) (y : M.frame.Nec w G₁) (x : M.frame.Dom w (G₂ v))
    (hy : ∀ h, HEq (M.ev y v h) x) : ∃ y' : M.frame.Nec w G₂, ∀ h, M.ev y' v h = x := by
  subst eG
  exact ⟨y, fun h => eq_of_heq (hy h)⟩

/-- ⭐**A satisfied box onto axiom gives the preimages** (the converse of its soundness). -/
theorem Model.box_of_sat (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {B : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.toView.WfTy (B.inst 0 t))
    (hB : Γ.toView.WfTy (.nu B)) (h : sat η (WFF.ontoBox (σ := σ) Γ ha hT hB))
    (x : M.frame.Dom (η.world Γ.focus) (η.semTy (Bnd.cons (η.world t) η.ρ₀) (η.world Γ.focus) B)) :
    ∃ y : M.frame.Nec (η.world Γ.focus)
        (fun u => η.semTy (Bnd.cons u η.ρ₀) (η.world Γ.focus) B),
      ∀ h, M.ev y (η.world t) h = x := by
  have ex : η.sem (η.world Γ.focus) (B.inst 0 t) =
      η.semTy (Bnd.cons (η.world t) η.ρ₀) (η.world Γ.focus) B := η.sem_inst_zero _ B t
  obtain ⟨y₀, hy⟩ := h (cast (congrArg _ ex.symm) x)
  have hf₁ := hη.set (B.inst 0 t) hT (cast (congrArg _ ex.symm) x)
  have hf₂ := hf₁.set (Γ := Γ.bind (B.inst 0 t) hT) (.nu B) (hB.mono (Γ.le_bind _ hT)) y₀
  rw [sat_eqH hM _ hf₂, Term.interp_eta _ _ _ _ _ hf₂, Term.interp_eta _ _ _ _ _ hf₂] at hy
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (B.inst 0 t) hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  simp only [Env.get] at hy
  have hr : (⟨Γ.focus, .bnd (Γ.bind (B.inst 0 t) hT).sd⟩ : Root) =
      ⟨(Γ.bind (B.inst 0 t) hT).focus, .bnd (Γ.bind (B.inst 0 t) hT).sd⟩ := rfl
  have hne' : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠
      ⟨(Γ.bind (B.inst 0 t) hT).focus, .bnd (Γ.bind (B.inst 0 t) hT).sd⟩ := hne
  rw [Env.set_root_eq _ _ hr, Env.set_root_ne _ _ hne', Env.set_root_eq _ _ rfl,
    Option.bind_some] at hy
  let η₁ : Env M := η.set ⟨Γ.focus, .bnd Γ.sd⟩
    ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (B.inst 0 t), cast (congrArg _ ex.symm) x⟩
  refine Model.nec_transfer (G₁ := fun u => η₁.semTy (Bnd.cons u η₁.ρ₀) (η.world Γ.focus) B)
    (G₂ := fun u => η.semTy (Bnd.cons u η.ρ₀) (η.world Γ.focus) B)
    (funext fun u => Env.semTy_world (η := η₁) (η' := η) rfl _ _ _) y₀ x fun hR => ?_
  erw [M.stepObj_app (G := fun u => η₁.semTy (Bnd.cons u η₁.ρ₀) (η.world Γ.focus) B)
    (η.wsem η.ρ₀) y₀ (.free t) hR] at hy
  exact (Frame.Obj.heq_of_eq (Option.some.inj hy)).trans (cast_heq _ x)

/-- A possible object in a family equal to another, with a content, is one there. -/
theorem Model.pos_transfer {w v : M.frame.W} {G₁ G₂ : M.frame.W → SemTy M.frame.W}
    (eG : G₁ = G₂) (p : M.frame.Pos w G₁) (x : M.frame.Dom v (G₂ v)) (hp : M.ext p v)
    (hx : HEq (M.cont p v hp) x) :
    ∃ p' : M.frame.Pos w G₂, ∃ h : M.ext p' v, M.cont p' v h = x := by
  subst eG
  exact ⟨p, hp, eq_of_heq hx⟩

/-- ⭐**A satisfied dia onto axiom gives the possible objects** (the converse of its
    soundness). -/
theorem Model.dia_of_sat (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.toView.WfTy (.at (.free t) (A.inst 0 t)))
    (hA : Γ.toView.WfTy (.dia A)) (h : sat η (WFF.ontoDia (σ := σ) Γ ha hT hA))
    (x : M.frame.Dom (η.world t) (η.semTy (Bnd.cons (η.world t) η.ρ₀) (η.world t) A)) :
    ∃ p : M.frame.Pos (η.world Γ.focus) (fun u => η.semTy (Bnd.cons u η.ρ₀) u A),
      ∃ h : M.ext p (η.world t), M.cont p (η.world t) h = x := by
  have ex : η.sem (η.world t) (A.inst 0 t) =
      η.semTy (Bnd.cons (η.world t) η.ρ₀) (η.world t) A := η.sem_inst_zero _ A t
  let x₀ : M.frame.Dom (η.world Γ.focus) (η.sem (η.world Γ.focus) (.at (.free t) (A.inst 0 t))) :=
    (cast (congrArg _ ex.symm) x : M.frame.Dom (η.world t) (η.sem (η.world t) (A.inst 0 t)))
  obtain ⟨p₀, hs, hy⟩ := h x₀
  have hf₁ := hη.set _ hT x₀
  have hf₂ := hf₁.set (Γ := Γ.bind (.at (.free t) (A.inst 0 t)) hT) (.dia A)
    (hA.mono (Γ.le_bind _ hT)) p₀
  rw [sat_eqH hM _ (hf₂.openW hs), Term.interp_eta _ _ _ _ _ (hf₂.openW hs),
    Term.interp_eta _ _ _ _ _ (hf₂.openW hs)] at hy
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠
      ⟨Γ.focus, .bnd (Γ.bind (.at (.free t) (A.inst 0 t)) hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hr : (⟨Γ.focus, .bnd (Γ.bind (.at (.free t) (A.inst 0 t)) hT).sd⟩ : Root) =
      ⟨(Γ.bind (.at (.free t) (A.inst 0 t)) hT).focus,
        .bnd (Γ.bind (.at (.free t) (A.inst 0 t)) hT).sd⟩ := rfl
  have hne' : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠
      ⟨(Γ.bind (.at (.free t) (A.inst 0 t)) hT).focus,
        .bnd (Γ.bind (.at (.free t) (A.inst 0 t)) hT).sd⟩ := hne
  simp only [Env.get] at hs hy
  rw [Env.set_root_eq _ _ hr, Option.bind_some] at hs hy
  rw [Env.set_root_ne _ _ hne', Env.set_root_eq _ _ rfl, Option.bind_some] at hy
  let η₁ : Env M := η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x₀⟩
  by_cases hp : M.ext p₀ (η.world t)
  · erw [M.stepObj_dia (G := fun u => η₁.semTy (Bnd.cons u η₁.ρ₀) u A) _ p₀ (.free t) hp] at hy
    refine Model.pos_transfer (G₁ := fun u => η₁.semTy (Bnd.cons u η₁.ρ₀) u A)
      (G₂ := fun u => η.semTy (Bnd.cons u η.ρ₀) u A)
      (funext fun u => Env.semTy_world (η := η₁) (η' := η) rfl _ _ _) p₀ x hp ?_
    exact (Frame.Obj.heq_of_eq (Option.some.inj hy)).trans (cast_heq _ x)
  · erw [M.stepObj_dia_neg (G := fun u => η₁.semTy (Bnd.cons u η₁.ρ₀) u A) _ p₀ (.free t) hp]
      at hs
    exact absurd hs (by simp)

/-- Possible objects with contents carry along equal worlds and families. -/
theorem Model.dia_transfer {w₁ w₂ v₁ v₂ : M.frame.W} {G₁ G₂ : M.frame.W → SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eG : G₁ = G₂)
    (P : ∀ x : M.frame.Dom v₁ (G₁ v₁),
      ∃ p : M.frame.Pos w₁ G₁, ∃ h : M.ext p v₁, M.cont p v₁ h = x) :
    ∀ x : M.frame.Dom v₂ (G₂ v₂), ∃ p : M.frame.Pos w₂ G₂, ∃ h : M.ext p v₂, M.cont p v₂ h = x := by
  subst ew ev eG
  exact P

/-- Preimages carry along equal worlds and families. -/
theorem Model.box_transfer {w₁ w₂ v₁ v₂ : M.frame.W} {G₁ G₂ : M.frame.W → SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eG : G₁ = G₂)
    (P : ∀ x : M.frame.Dom w₁ (G₁ v₁), ∃ y : M.frame.Nec w₁ G₁, ∀ h, M.ev y v₁ h = x) :
    ∀ x : M.frame.Dom w₂ (G₂ v₂), ∃ y : M.frame.Nec w₂ G₂, ∀ h, M.ev y v₂ h = x := by
  subst ew ev eG
  exact P

/-- ⭐**Strong D's meaning**: some `◇𝟙` object at the focus has a nonempty extent. -/
theorem Model.sat_dStrong {Γ : Ctx} (η : Env M) :
    sat η (WFF.dStrong (σ := σ) Γ) ↔
      ∃ p : M.frame.Pos (η.world Γ.focus) (fun _ => .unit), ∃ v, M.ext p v := by
  have hne : Γ.focus ≠ (Γ.bind _ Γ.wfTy_diaUnit).newAt Γ.focus :=
    (Γ.bind _ Γ.wfTy_diaUnit).toView.ne_newAt (Γ.bind _ Γ.wfTy_diaUnit).here Γ.focus
  have key : ∀ (x : M.frame.Pos (η.world Γ.focus) (fun _ => .unit)) (v : M.frame.W)
      (ρ : ℕ → M.frame.W), (((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia .unit), x⟩).push
        ((Γ.bind _ Γ.wfTy_diaUnit).newAt Γ.focus) v).get ρ
        ((Γ.bind _ Γ.wfTy_diaUnit).cont (.root ⟨Γ.focus, .bnd Γ.sd⟩))).isSome ↔ M.ext x v := by
    intro x v ρ
    have hr : ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia .unit), x⟩).push
        ((Γ.bind _ Γ.wfTy_diaUnit).newAt Γ.focus) v).root ⟨Γ.focus, .bnd Γ.sd⟩ =
        some ⟨η.world Γ.focus, .dia (η.world Γ.focus) (fun _ => .unit), x⟩ :=
      (if_neg hne).trans (if_pos rfl)
    have hw : ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia .unit), x⟩).push
        ((Γ.bind _ Γ.wfTy_diaUnit).newAt Γ.focus) v).wsem ρ
        (.free ((Γ.bind _ Γ.wfTy_diaUnit).newAt Γ.focus)) = v := if_pos rfl
    simp only [Env.get, hr, Option.bind_some]
    by_cases h : M.ext x v
    · erw [M.stepObj_dia _ x _ (cast (congrArg (M.ext x) hw.symm) h)]
      simp only [Option.isSome_some, h]
    · erw [M.stepObj_dia_neg _ x _ fun h' => h (cast (congrArg (M.ext x) hw) h')]
      simp only [Option.isSome_none, h, Bool.false_eq_true]
  unfold WFF.dStrong
  simp only [sat]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    by_contra hc
    exact hx fun v _ hs => hc ⟨v, (key x v _).mp hs.1⟩
  · rintro ⟨p, v, hv⟩
    exact ⟨p, fun hall => hall v (M.ext_R p hv) ⟨(key p v _).mpr hv, trivial⟩⟩

end V14
