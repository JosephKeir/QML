import QML.QML_v14_Compile
import QML.QML_v14_SemEta

/-!
# QML v14 — the onto conditions on models

Step 5c (plan §7.2j).  The strong laws' onto rows are axioms (`LawInst`, premise `⊤`); a model
satisfies them when the maps of the axioms whose flags are on are onto, at their value pairs (K,
T, B) or lift pairs (4, 5) (`Model.Onto`; plan §7.2m).  As with `Model.Closed`, the condition is
stated for the families that well-formed types mean under a map of references `ws` respecting a
tree's arrows: the canonical model's carriers exist only for syntactic families.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- ⭐**The onto conditions** (step 5c): at a value pair of an axiom whose flag is on, every
    object of a well-formed `ν`-type's value type is some `ν`-object's value. -/
structure Model.Onto (M : Model.{u} σ) : Prop where
  box : ∀ {k : Kind}, ModalSys.onto .box k = true → ∀ (V : View) (B : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    V.WfTy (.nu B) → ∀ {v : M.frame.W}, M.frame.RelK k (ws (.free V.focus)) v →
    ∀ x : M.frame.Dom (ws (.free V.focus)) (SemTy.ofTy (RefMap.cons v ws) (ws (.free V.focus)) B),
      ∃ n : M.frame.Nec (ws (.free V.focus))
          (fun u => SemTy.ofTy (RefMap.cons u ws) (ws (.free V.focus)) B),
        ∀ h, M.ev n v h = x
  /-- At a value pair of an axiom whose flag is on, every object of a well-formed `◇`-type's
      content type at the successor is some possible object's content there. -/
  dia : ∀ {k : Kind}, ModalSys.onto .dia k = true → ∀ (V : View) (A : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    V.WfTy (.dia A) → ∀ {v : M.frame.W}, M.frame.RelK k (ws (.free V.focus)) v →
    ∀ x : M.frame.Dom v (SemTy.ofTy (RefMap.cons v ws) v A),
      ∃ p : M.frame.Pos (ws (.free V.focus)) (fun u => SemTy.ofTy (RefMap.cons u ws) u A),
        ∃ h : M.ext p v, M.cont p v h = x
  /-- Strong 4's lift for `□A`: at a comp lift pair from the focus's world, every `□A` object at
      the second world is the lift of one at the first, with the same values at the second's
      successors. -/
  liftB : ModalSys.onto .box .comp = true → ∀ (V : View) (A : Ty) (ws : WRef → M.frame.W),
    (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) → ∀ {t : Pos},
    V.tree.LiftK .comp V.focus t → V.WfTy (.at (.free t) A.boxT) → V.WfTy A.boxT →
    ∀ x : M.frame.Nec (ws (.free t)) (fun u => .at u (SemTy.ofTy (RefMap.cons u ws) u A)),
      ∃ n : M.frame.Nec (ws (.free V.focus)) (fun u => .at u (SemTy.ofTy (RefMap.cons u ws) u A)),
        ∀ u (hv : M.frame.R (ws (.free t)) u) (hw : M.frame.R (ws (.free V.focus)) u),
          M.ev n u hw = M.ev x u hv
  /-- Strong 4's lift for `◇A`: at a comp lift pair from the focus, every `◇A` object at the
      second world is the lift of one at the first, with the same presence and contents at the
      second's successors. -/
  liftD : ModalSys.onto .dia .comp = true → ∀ (V : View) (A : Ty) (ws : WRef → M.frame.W),
    (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) → ∀ {t : Pos},
    V.tree.LiftK .comp V.focus t → V.WfTy (.at (.free t) (.dia A)) → V.WfTy (.dia A) →
    ∀ x : M.frame.Pos (ws (.free t)) (fun u => SemTy.ofTy (RefMap.cons u ws) u A),
      ∃ p : M.frame.Pos (ws (.free V.focus)) (fun u => SemTy.ofTy (RefMap.cons u ws) u A),
        ∀ u, M.frame.R (ws (.free t)) u →
          (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx
  /-- Strong 5's lift for `□A`: at a eucl lift pair into the focus, every `□A` object at the
      focus's world is the lift of one at the first world. -/
  liftBE : ModalSys.onto .box .eucl = true → ∀ (V : View) (A : Ty) (ws : WRef → M.frame.W),
    (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) → ∀ {s : Pos},
    V.tree.LiftK .eucl s V.focus → V.WfTy A.boxT → V.WfTy (.at (.free s) A.boxT) →
    ∀ x : M.frame.Nec (ws (.free V.focus)) (fun u => .at u (SemTy.ofTy (RefMap.cons u ws) u A)),
      ∃ n : M.frame.Nec (ws (.free s)) (fun u => .at u (SemTy.ofTy (RefMap.cons u ws) u A)),
        ∀ u (hv : M.frame.R (ws (.free V.focus)) u) (hw : M.frame.R (ws (.free s)) u),
          M.ev n u hw = M.ev x u hv
  /-- Strong 5's lift for `◇A`. -/
  liftDE : ModalSys.onto .dia .eucl = true → ∀ (V : View) (A : Ty) (ws : WRef → M.frame.W),
    (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) → ∀ {s : Pos},
    V.tree.LiftK .eucl s V.focus → V.WfTy (.dia A) → V.WfTy (.at (.free s) (.dia A)) →
    ∀ x : M.frame.Pos (ws (.free V.focus)) (fun u => SemTy.ofTy (RefMap.cons u ws) u A),
      ∃ p : M.frame.Pos (ws (.free s)) (fun u => SemTy.ofTy (RefMap.cons u ws) u A),
        ∀ u, M.frame.R (ws (.free V.focus)) u →
          (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx
  /-- D's box row (strong D, `docs/v14-plan.md` §8 item 3): some successor of the focus's world
      is a value pair for the `ν`-type, read with `ν`'s new branch there. -/
  boxD : ModalSys.D = true → ModalSys.onto .box .ser = true → ∀ (V : View) (B : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    (V.addChild V.focus V.here false).WfTy (.nu B) → ∃ v, M.frame.R (ws (.free V.focus)) v ∧
      ∀ x : M.frame.Dom (ws (.free V.focus)) (SemTy.ofTy
          (RefMap.cons v (RefMap.upd ws (V.newAt V.focus) v)) (ws (.free V.focus)) B),
        ∃ n : M.frame.Nec (ws (.free V.focus)) (fun u => SemTy.ofTy
            (RefMap.cons u (RefMap.upd ws (V.newAt V.focus) v)) (ws (.free V.focus)) B),
          ∀ h, M.ev n v h = x
  /-- D's dia row: some successor of the focus's world is a value pair for the `◇`-type, read
      with `ν`'s new branch there. -/
  diaD : ModalSys.D = true → ModalSys.onto .dia .ser = true → ∀ (V : View) (A : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    (V.addChild V.focus V.here false).WfTy (.dia A) → ∃ v, M.frame.R (ws (.free V.focus)) v ∧
      ∀ x : M.frame.Dom v (SemTy.ofTy (RefMap.cons v (RefMap.upd ws (V.newAt V.focus) v)) v A),
        ∃ p : M.frame.Pos (ws (.free V.focus))
            (fun u => SemTy.ofTy (RefMap.cons u (RefMap.upd ws (V.newAt V.focus) v)) u A),
          ∃ h : M.ext p v, M.cont p v h = x
  /-- D's box injectivity row: at some successor of the focus's world, `ν`-objects of the type
      (read with `ν`'s new branch there) with one value there are the same.  An injectivity
      condition, kept with the onto ones since its canonical proof needs the truth lemma. -/
  injBoxD : ModalSys.D = true → ModalSys.inj .box .ser = true → ∀ (V : View) (B : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    (V.addChild V.focus V.here false).WfTy (.nu B) →
      ∃ v, ∃ hv : M.frame.R (ws (.free V.focus)) v,
        ∀ x y : M.frame.Nec (ws (.free V.focus)) (fun u => SemTy.ofTy
            (RefMap.cons u (RefMap.upd ws (V.newAt V.focus) v)) (ws (.free V.focus)) B),
          M.ev y v hv = M.ev x v hv → y = x
  /-- D's dia injectivity row: at some successor of the focus's world, possible objects of the
      type (read with `ν`'s new branch there), both present there with one content, are the
      same. -/
  injDiaD : ModalSys.D = true → ModalSys.inj .dia .ser = true → ∀ (V : View) (A : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    (V.addChild V.focus V.here false).WfTy (.dia A) →
      ∃ v, M.frame.R (ws (.free V.focus)) v ∧
        ∀ x y : M.frame.Pos (ws (.free V.focus))
            (fun u => SemTy.ofTy (RefMap.cons u (RefMap.upd ws (V.newAt V.focus) v)) u A),
          ∀ (hy : M.ext y v) (hx : M.ext x v), M.cont y v hy = M.cont x v hx → y = x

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

/-- ⭐**The box injectivity law's meaning**: `ν`-objects with one value at `t` are the same. -/
theorem Model.sat_injBox (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {B : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.toView.WfTy (B.inst 0 t))
    (hB : Γ.toView.WfTy (.nu B)) :
    sat η (WFF.injBox (σ := σ) Γ ha hT hB) ↔
      ∀ x y : M.frame.Nec (η.world Γ.focus)
          (fun u => η.semTy (Bnd.cons u η.ρ₀) (η.world Γ.focus) B),
        M.ev y (η.world t) (hη.arrow ha) = M.ev x (η.world t) (hη.arrow ha) → y = x := by
  have hR : M.frame.R (η.world Γ.focus) (η.world t) := hη.arrow ha
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (.nu B) hB).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hS : ∀ o, (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).semTy = η.semTy := fun o =>
    funext fun ρ => funext fun w => funext fun A =>
      Env.semTy_world (η := η.set _ o) (η' := η) rfl ρ w A
  unfold WFF.injBox
  simp only [sat]
  refine forall_congr' fun x => ?_
  unfold Env.sem
  rw [hS]
  refine forall_congr' fun y => ?_
  have hf₁ := hη.set (.nu B) hB x
  have hf₂ := fun y' => hf₁.set (Γ := Γ.bind (.nu B) hB) (.nu B) (hB.mono (Γ.le_bind _ hB)) y'
  unfold Env.sem at hf₂
  rw [hS] at hf₂
  replace hf₂ := hf₂ y
  rw [sat_eqH hM _ hf₂, sat_eqH hM _ hf₂, Term.interp_eta _ _ _ _ _ hf₂,
    Term.interp_eta _ _ _ _ _ hf₂, Term.interp_eta _ _ _ _ _ hf₂,
    Term.interp_eta _ _ _ _ _ hf₂]
  simp only [Env.get]
  erw [Env.set_root_eq _ _ rfl, Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl]
  simp only [Option.bind_some]
  erw [M.stepObj_app (η.wsem η.ρ₀) y (.free t) hR, M.stepObj_app (η.wsem η.ρ₀) x (.free t) hR]
  constructor
  · intro h e
    exact Frame.Obj.mk_inj (Option.some.inj (h (congrArg (fun z => some (⟨η.world Γ.focus,
      η.semTy (Bnd.cons (η.world t) η.ρ₀) (η.world Γ.focus) B, z⟩ : M.frame.Obj)) e)))
  · intro h e
    exact congrArg (fun z => some (⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.nu B), z⟩ :
      M.frame.Obj)) (h (Frame.Obj.mk_inj (Option.some.inj e)))

open Classical in
/-- A possible object's step at a reference whose world is known. -/
theorem Model.stepObj_dia_eq (ws : WRef → M.frame.W) {w w' v : M.frame.W} {G : M.Fam w}
    (p : M.frame.Pos w G) (u : WRef) (hu : ws u = v) :
    M.stepObj ws ⟨w', .dia w G, p⟩ (.dia u) =
      if h : M.ext p v then some ⟨v, G v, M.cont p v h⟩ else none := by
  subst hu
  rfl

/-- ⭐**The dia injectivity law's meaning**: possible objects both present at `t` with one
    content there are the same. -/
theorem Model.sat_injDia (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.toView.WfTy (.at (.free t) (A.inst 0 t)))
    (hA : Γ.toView.WfTy (.dia A)) :
    sat η (WFF.injDia (σ := σ) Γ ha hT hA) ↔
      ∀ x y : M.frame.Pos (η.world Γ.focus) (fun u => η.semTy (Bnd.cons u η.ρ₀) u A),
        ∀ (hy : M.ext y (η.world t)) (hx : M.ext x (η.world t)),
          M.cont y (η.world t) hy = M.cont x (η.world t) hx → y = x := by
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hS : ∀ o, (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).semTy = η.semTy := fun o =>
    funext fun ρ => funext fun w => funext fun A =>
      Env.semTy_world (η := η.set _ o) (η' := η) rfl ρ w A
  unfold WFF.injDia
  simp only [sat]
  refine forall_congr' fun x => ?_
  unfold Env.sem
  rw [hS]
  refine forall_congr' fun y => ?_
  have hf₁ := hη.set (.dia A) hA x
  have hf₂ := fun y' => hf₁.set (Γ := Γ.bind (.dia A) hA) (.dia A) (hA.mono (Γ.le_bind _ hA)) y'
  unfold Env.sem at hf₂
  rw [hS] at hf₂
  replace hf₂ := hf₂ y
  have hf₃ := fun (hy : M.ext y (η.world t)) (hx : M.ext x (η.world t)) =>
    (hf₂.openW (y := Γ.contO hA t) (by
      simp only [Env.get]
      erw [Env.set_root_eq _ _ rfl]
      simp only [Option.bind_some]
      erw [Model.stepObj_dia_eq (v := η.world t) (η.wsem η.ρ₀) y (.free t) rfl]
      rw [dif_pos hy]
      rfl)).openW (y := .step Γ.slotN (.dia (.free t))) (by
      simp only [Env.get]
      erw [Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl]
      simp only [Option.bind_some]
      erw [Model.stepObj_dia_eq (v := η.world t) (η.wsem η.ρ₀) x (.free t) rfl]
      rw [dif_pos hx]
      rfl)
  rw [sat_eqH hM _ hf₂, Term.interp_eta _ _ _ _ _ hf₂, Term.interp_eta _ _ _ _ _ hf₂]
  constructor
  · intro h hy hx e
    refine Frame.Obj.mk_inj (Option.some.inj ?_)
    erw [Env.get, Env.get, Env.set_root_eq _ _ rfl, Env.set_root_ne _ _ hne,
      Env.set_root_eq _ _ rfl] at h
    refine h ⟨?_, ?_, ?_⟩
    · simp only [Env.get]
      erw [Env.set_root_eq _ _ rfl]
      simp only [Option.bind_some]
      erw [Model.stepObj_dia_eq (v := η.world t) (η.wsem η.ρ₀) y (.free t) rfl]
      rw [dif_pos hy]
      rfl
    · simp only [Env.get]
      erw [Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl]
      simp only [Option.bind_some]
      erw [Model.stepObj_dia_eq (v := η.world t) (η.wsem η.ρ₀) x (.free t) rfl]
      rw [dif_pos hx]
      rfl
    · rw [sat_eqH hM _ (hf₃ hy hx), Term.interp_eta _ _ _ _ _ (hf₃ hy hx),
        Term.interp_eta _ _ _ _ _ (hf₃ hy hx)]
      simp only [Env.get]
      erw [Env.set_root_eq _ _ rfl, Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl]
      simp only [Option.bind_some]
      erw [Model.stepObj_dia_eq (v := η.world t) (η.wsem η.ρ₀) y (.free t) rfl,
        Model.stepObj_dia_eq (v := η.world t) (η.wsem η.ρ₀) x (.free t) rfl]
      rw [dif_pos hy, dif_pos hx]
      exact congrArg (fun z => some (⟨η.world t, η.semTy (Bnd.cons (η.world t) η.ρ₀)
        (η.world t) A, z⟩ : M.frame.Obj)) e
  · rintro H ⟨s₁, s₂, hq⟩
    have hy : M.ext y (η.world t) := by
      by_contra hn
      simp only [Env.get] at s₁
      erw [Env.set_root_eq _ _ rfl] at s₁
      simp only [Option.bind_some] at s₁
      erw [Model.stepObj_dia_eq (v := η.world t) (η.wsem η.ρ₀) y (.free t) rfl] at s₁
      rw [dif_neg hn] at s₁
      exact absurd s₁ (by simp)
    have hx : M.ext x (η.world t) := by
      by_contra hn
      simp only [Env.get] at s₂
      erw [Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl] at s₂
      simp only [Option.bind_some] at s₂
      erw [Model.stepObj_dia_eq (v := η.world t) (η.wsem η.ρ₀) x (.free t) rfl] at s₂
      rw [dif_neg hn] at s₂
      exact absurd s₂ (by simp)
    rw [sat_eqH hM _ (hf₃ hy hx), Term.interp_eta _ _ _ _ _ (hf₃ hy hx),
      Term.interp_eta _ _ _ _ _ (hf₃ hy hx)] at hq
    simp only [Env.get] at hq
    erw [Env.set_root_eq _ _ rfl, Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl] at hq
    simp only [Option.bind_some] at hq
    erw [Model.stepObj_dia_eq (v := η.world t) (η.wsem η.ρ₀) y (.free t) rfl,
      Model.stepObj_dia_eq (v := η.world t) (η.wsem η.ρ₀) x (.free t) rfl] at hq
    rw [dif_pos hy, dif_pos hx] at hq
    have e := H hy hx (Frame.Obj.mk_inj (Option.some.inj hq))
    simp only [Env.get]
    erw [Env.set_root_eq _ _ rfl, Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl]
    exact congrArg (fun z => some (⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), z⟩ :
      M.frame.Obj)) e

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

/-- Injectivity at a successor carries along equal worlds and families. -/
theorem Model.injB_transfer {w₁ w₂ v₁ v₂ : M.frame.W} {G₁ G₂ : M.frame.W → SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eG : G₁ = G₂) (h₁ : M.frame.R w₁ v₁)
    (h₂ : M.frame.R w₂ v₂)
    (P : ∀ x y : M.frame.Nec w₁ G₁, M.ev y v₁ h₁ = M.ev x v₁ h₁ → y = x) :
    ∀ x y : M.frame.Nec w₂ G₂, M.ev y v₂ h₂ = M.ev x v₂ h₂ → y = x := by
  subst ew ev eG
  exact P

/-- Dia injectivity at a world carries along equal worlds and families. -/
theorem Model.injD_transfer {w₁ w₂ v₁ v₂ : M.frame.W} {G₁ G₂ : M.frame.W → SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eG : G₁ = G₂)
    (P : ∀ x y : M.frame.Pos w₁ G₁, ∀ (hy : M.ext y v₁) (hx : M.ext x v₁),
      M.cont y v₁ hy = M.cont x v₁ hx → y = x) :
    ∀ x y : M.frame.Pos w₂ G₂, ∀ (hy : M.ext y v₂) (hx : M.ext x v₂),
      M.cont y v₂ hy = M.cont x v₂ hx → y = x := by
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

/-- An `@`-object's content. -/
theorem Model.stepObj_at (ws : WRef → M.frame.W) {w v : M.frame.W} {S : SemTy M.frame.W}
    (x : M.frame.Dom v S) (r : WRef) :
    M.stepObj ws ⟨w, .at v S, x⟩ (.at r) = some ⟨v, S, x⟩ := rfl

/-- Objects of one world, equal types and heterogeneously equal values are equal. -/
theorem Frame.Obj.mk_heq {F : Frame.{u} σ} {w : F.W} {S S' : SemTy F.W} {a : F.Dom w S}
    {b : F.Dom w S'} (hS : S = S') (h : HEq a b) : (⟨w, S, a⟩ : F.Obj) = ⟨w, S', b⟩ := by
  subst hS
  cases h
  rfl

/-- ⭐**The forward `□A` lift condition in an environment's terms.** -/
theorem Model.Onto.liftB_env (hO : M.Onto) (hs : ModalSys.onto .box .comp = true) {Γ : Ctx}
    {η : Env M} (hη : η.Fits Γ.tree) {A : Ty} {t : Pos} (hl : Γ.tree.LiftK .comp Γ.focus t)
    (hT : Γ.toView.WfTy (.at (.free t) A.boxT)) (hB : Γ.toView.WfTy A.boxT)
    (x : M.frame.Nec (η.world t) (fun v => .at v (η.semTy (Bnd.cons v η.ρ₀) v A))) :
    ∃ n : M.frame.Nec (η.world Γ.focus) (fun v => .at v (η.semTy (Bnd.cons v η.ρ₀) v A)),
      ∀ u (hv : M.frame.R (η.world t) u) (hw : M.frame.R (η.world Γ.focus) u),
        M.ev n u hw = M.ev x u hv := by
  have key : ∀ F : M.frame.W → SemTy M.frame.W,
      F = (fun v => SemTy.ofTy (RefMap.cons v (η.wsem η.ρ₀)) v A) →
      ∀ x : M.frame.Nec (η.world t) (fun v => .at v (F v)),
        ∃ n : M.frame.Nec (η.world Γ.focus) (fun v => .at v (F v)),
          ∀ u (hv : M.frame.R (η.world t) u) (hw : M.frame.R (η.world Γ.focus) u),
            M.ev n u hw = M.ev x u hv := by
    intro F hF
    subst hF
    exact hO.liftB hs Γ.toView A (η.wsem η.ρ₀) hη.arrowW hl hT hB
  exact key _ (funext fun v => by rw [Env.semTy_ofTy, Env.wsem_cons]) x

/-- Lift preimages carry along equal worlds and families. -/
theorem Model.liftB_transfer {w₁ w₂ v₁ v₂ : M.frame.W} {F₁ F₂ : M.frame.W → SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eF : F₁ = F₂)
    (P : ∀ x : M.frame.Nec v₁ (fun u => .at u (F₁ u)),
      ∃ n : M.frame.Nec w₁ (fun u => .at u (F₁ u)), ∀ u (hv : M.frame.R v₁ u)
        (hw : M.frame.R w₁ u), M.ev n u hw = M.ev x u hv) :
    ∀ x : M.frame.Nec v₂ (fun u => .at u (F₂ u)),
      ∃ n : M.frame.Nec w₂ (fun u => .at u (F₂ u)), ∀ u (hv : M.frame.R v₂ u)
        (hw : M.frame.R w₂ u), M.ev n u hw = M.ev x u hv := by
  subst ew ev eF
  exact P

/-- A lift preimage in a family equal to another is one there. -/
theorem Model.lift_transfer {w v : M.frame.W} {F₁ F₂ : M.frame.W → SemTy M.frame.W}
    (eF : F₁ = F₂) (o : M.frame.Nec w (fun u => .at u (F₁ u)))
    (x : M.frame.Nec v (fun u => .at u (F₂ u)))
    (h : ∀ u (hv : M.frame.R v u) (hw : M.frame.R w u), HEq (M.ev o u hw) (M.ev x u hv)) :
    ∃ n : M.frame.Nec w (fun u => .at u (F₂ u)), ∀ u (hv : M.frame.R v u) (hw : M.frame.R w u),
      M.ev n u hw = M.ev x u hv := by
  subst eF
  exact ⟨o, fun u hv hw => eq_of_heq (h u hv hw)⟩

/-- A `ν`-object read in an equal family has the same values. -/
theorem Model.ev_cast_heq {w u : M.frame.W} {G₁ G₂ : M.frame.W → SemTy M.frame.W}
    (eG : G₁ = G₂) (n : M.frame.Nec w G₁) (h : M.frame.R w u) :
    HEq (M.ev (cast (congrArg (M.frame.Nec w) eG) n) u h) (M.ev n u h) := by
  subst eG
  rfl

/-- ⭐**The forward `□A` lift law's meaning**: every `□A` object at `t` is the lift of one at
    the focus. -/
theorem Model.sat_ontoLiftB (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {k : Kind}
    {A : Ty} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t)
    (hT : Γ.toView.WfTy (.at (.free t) A.boxT)) (hB : Γ.toView.WfTy A.boxT) :
    sat η (WFF.ontoLiftB (σ := σ) Γ hl hT hB) ↔
      ∀ x : M.frame.Nec (η.world t) (fun v => .at v (η.semTy (Bnd.cons v η.ρ₀) v A)),
        ∃ n : M.frame.Nec (η.world Γ.focus) (fun v => .at v (η.semTy (Bnd.cons v η.ρ₀) v A)),
          ∀ u (hv : M.frame.R (η.world t) u) (hw : M.frame.R (η.world Γ.focus) u),
            M.ev n u hw = M.ev x u hv := by
  have hK := hη.liftK hl
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hnf : Γ.focus ≠ (Γ.bind₂ hT hB).newAt t :=
    (Γ.bind₂ hT hB).toView.ne_newAt (Γ.bind₂ hT hB).here t
  have hnt : t ≠ (Γ.bind₂ hT hB).newAt t :=
    (Γ.bind₂ hT hB).toView.ne_newAt (Γ.liftK_bind₂ hl hT hB).has t
  unfold WFF.ontoLiftB
  simp only [sat]
  -- the two terms' objects at a successor `u` of `t`, for `n` and `o`
  have gets : ∀ (x : M.frame.Nec (η.world t) (fun v => .at v (η.semTy (Bnd.cons v η.ρ₀) v A)))
      (o : M.frame.Dom (η.world Γ.focus)
        ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
          ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) A.boxT), x⟩).sem
          (η.world Γ.focus) A.boxT)) (u : M.frame.W) (hv : M.frame.R (η.world t) u),
      let η₃ := ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) A.boxT), x⟩).set
          ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ ⟨_, _, o⟩).push ((Γ.bind₂ hT hB).newAt t) u
      η₃.get η₃.ρ₀ (.step (.step (Γ.slotO hT) (.app (.free ((Γ.bind₂ hT hB).newAt t))))
          (.at (.free ((Γ.bind₂ hT hB).newAt t)))) =
        some ⟨u, _, M.ev (G := fun v => (η.set ⟨Γ.focus, .bnd Γ.sd⟩
          ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) A.boxT), x⟩).semTy
            (Bnd.cons v (η.set ⟨Γ.focus, .bnd Γ.sd⟩
              ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) A.boxT), x⟩).ρ₀)
            (η.world Γ.focus)
            (.at (.bnd 0) A)) o u (hK.succ hv)⟩ ∧
      η₃.get η₃.ρ₀ (.step (.step (.step Γ.slotN (.at (.free t)))
          (.app (.free ((Γ.bind₂ hT hB).newAt t)))) (.at (.free ((Γ.bind₂ hT hB).newAt t)))) =
        some ⟨u, _, M.ev x u hv⟩ := by
    intro x o u hv η₃
    have gO : η₃.root ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ = some ⟨_, _, o⟩ :=
      (if_neg hnf).trans (if_pos rfl)
    have gN : η₃.root ⟨Γ.focus, .bnd Γ.sd⟩ =
        some ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) A.boxT), x⟩ :=
      (if_neg hnf).trans ((if_neg hne).trans (if_pos rfl))
    have gw : η₃.wsem η₃.ρ₀ (.free ((Γ.bind₂ hT hB).newAt t)) = u := if_pos rfl
    simp only [Env.get, gO, gN, Option.bind_some]
    refine ⟨?_, ?_⟩
    · erw [Model.stepObj_app_eq _ _ o _ _ _ gw (hK.succ hv), Option.bind_some]
      rfl
    · rw [show ∀ r, M.stepObj (η₃.wsem η₃.ρ₀)
          ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) A.boxT), x⟩ (.at r) =
          some ⟨η.world t, .nu (η.world t) (fun v => .at v (η.semTy (Bnd.cons v η.ρ₀) v A)), x⟩
          from fun r => rfl, Option.bind_some, Model.stepObj_app_eq _ _ x _ _ _ gw hv,
        Option.bind_some]
      rfl
  have eF : ∀ x : M.frame.Nec (η.world t) (fun v => .at v (η.semTy (Bnd.cons v η.ρ₀) v A)),
      (fun v => (η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) A.boxT), x⟩).semTy
          (Bnd.cons v (η.set ⟨Γ.focus, .bnd Γ.sd⟩
            ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) A.boxT), x⟩).ρ₀) v A) =
        fun v => η.semTy (Bnd.cons v η.ρ₀) v A := fun x =>
    funext fun v => Env.semTy_world (η := η.set ⟨Γ.focus, .bnd Γ.sd⟩
      ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) A.boxT), x⟩) (η' := η) rfl _ _ _
  constructor
  · intro h x
    obtain ⟨o, ho⟩ := h x
    refine Model.lift_transfer (eF x) o x fun u hv hw => ?_
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) A.boxT (hB.mono (Γ.le_bind _ hT)) o
    have hf₃ := hf₂.push (Γ.bind₂ hT hB).good (Γ.liftK_bind₂ hl hT hB).has false hv
    have h₁ := ho u hv
    rw [sat_eqH hM _ hf₃, Term.interp_eta _ _ _ _ _ hf₃, Term.interp_eta _ _ _ _ _ hf₃] at h₁
    obtain ⟨g₁, g₂⟩ := gets x o u hv
    exact Frame.Obj.heq_of_eq (Option.some.inj (g₁.symm.trans (h₁.trans g₂)))
  · intro h x
    obtain ⟨n, hn⟩ := h x
    have eG := congrArg (fun F : M.frame.W → SemTy M.frame.W => fun v => SemTy.at v (F v))
      (eF x).symm
    refine ⟨cast (congrArg (M.frame.Nec (η.world Γ.focus)) eG) n, fun u hv => ?_⟩
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) A.boxT (hB.mono (Γ.le_bind _ hT))
      (cast (congrArg (M.frame.Nec (η.world Γ.focus)) eG) n)
    have hf₃ := hf₂.push (Γ.bind₂ hT hB).good (Γ.liftK_bind₂ hl hT hB).has false hv
    rw [sat_eqH hM _ hf₃, Term.interp_eta _ _ _ _ _ hf₃, Term.interp_eta _ _ _ _ _ hf₃]
    obtain ⟨g₁, g₂⟩ := gets x (cast (congrArg (M.frame.Nec (η.world Γ.focus)) eG) n) u hv
    refine g₁.trans (Eq.trans ?_ g₂.symm)
    exact congrArg some (Frame.Obj.mk_heq (Env.semTy_world (η := η.set ⟨Γ.focus, .bnd Γ.sd⟩
      ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) A.boxT), x⟩) (η' := η) rfl _ _ _)
      ((Model.ev_cast_heq eG n _).trans (heq_of_eq (hn u hv _))))

/-- A possible object read in an equal family has the same extent. -/
theorem Model.ext_cast {w v : M.frame.W} {G₁ G₂ : M.frame.W → SemTy M.frame.W} (eG : G₁ = G₂)
    (p : M.frame.Pos w G₁) : M.ext (cast (congrArg (M.frame.Pos w) eG) p) v ↔ M.ext p v := by
  subst eG
  rfl

/-- A possible object read in an equal family has the same contents. -/
theorem Model.cont_cast_heq {w v : M.frame.W} {G₁ G₂ : M.frame.W → SemTy M.frame.W}
    (eG : G₁ = G₂) (p : M.frame.Pos w G₁) (h : M.ext (cast (congrArg (M.frame.Pos w) eG) p) v)
    (h' : M.ext p v) : HEq (M.cont (cast (congrArg (M.frame.Pos w) eG) p) v h) (M.cont p v h') := by
  subst eG
  rfl

/-- A `◇A` lift preimage in a family equal to another is one there. -/
theorem Model.liftD_transfer {w v : M.frame.W} {G₁ G₂ : M.frame.W → SemTy M.frame.W}
    (eG : G₁ = G₂) (o : M.frame.Pos w G₁) (x : M.frame.Pos v G₂)
    (h : ∀ u, M.frame.R v u → (M.ext o u ↔ M.ext x u) ∧
      ∀ ho hx, HEq (M.cont o u ho) (M.cont x u hx)) :
    ∃ p : M.frame.Pos w G₂, ∀ u, M.frame.R v u →
      (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx := by
  subst eG
  exact ⟨o, fun u hu => ⟨(h u hu).1, fun hp hx => eq_of_heq ((h u hu).2 hp hx)⟩⟩

/-- `◇A` lift preimages carry along equal worlds and families. -/
theorem Model.liftD_transfer' {w₁ w₂ v₁ v₂ : M.frame.W} {G₁ G₂ : M.frame.W → SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eG : G₁ = G₂)
    (P : ∀ x : M.frame.Pos v₁ G₁, ∃ p : M.frame.Pos w₁ G₁, ∀ u, M.frame.R v₁ u →
      (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx) :
    ∀ x : M.frame.Pos v₂ G₂, ∃ p : M.frame.Pos w₂ G₂, ∀ u, M.frame.R v₂ u →
      (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx := by
  subst ew ev eG
  exact P

/-- ⭐**The forward `◇A` lift condition in an environment's terms.** -/
theorem Model.Onto.liftD_env (hO : M.Onto) (hs : ModalSys.onto .dia .comp = true) {Γ : Ctx}
    {η : Env M} (hη : η.Fits Γ.tree) {A : Ty} {t : Pos} (hl : Γ.tree.LiftK .comp Γ.focus t)
    (hT : Γ.toView.WfTy (.at (.free t) (.dia A))) (hA : Γ.toView.WfTy (.dia A))
    (x : M.frame.Pos (η.world t) (fun v => η.semTy (Bnd.cons v η.ρ₀) v A)) :
    ∃ p : M.frame.Pos (η.world Γ.focus) (fun v => η.semTy (Bnd.cons v η.ρ₀) v A),
      ∀ u, M.frame.R (η.world t) u →
        (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx := by
  have key : ∀ G : M.frame.W → SemTy M.frame.W,
      G = (fun v => SemTy.ofTy (RefMap.cons v (η.wsem η.ρ₀)) v A) →
      ∀ x : M.frame.Pos (η.world t) G, ∃ p : M.frame.Pos (η.world Γ.focus) G,
        ∀ u, M.frame.R (η.world t) u →
          (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx := by
    intro G hG
    subst hG
    exact hO.liftD hs Γ.toView A (η.wsem η.ρ₀) hη.arrowW hl hT hA
  exact key _ (funext fun v => by rw [Env.semTy_ofTy, Env.wsem_cons]) x

open Classical in
/-- ⭐**The forward `◇A` lift law's meaning**: every `◇A` object at `t` is the lift of one at
    the focus. -/
theorem Model.sat_ontoLiftD (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {k : Kind}
    {A : Ty} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t)
    (hT : Γ.toView.WfTy (.at (.free t) (.dia A))) (hA : Γ.toView.WfTy (.dia A)) :
    sat η (WFF.ontoLiftD (σ := σ) Γ hl hT hA) ↔
      ∀ x : M.frame.Pos (η.world t) (fun v => η.semTy (Bnd.cons v η.ρ₀) v A),
        ∃ p : M.frame.Pos (η.world Γ.focus) (fun v => η.semTy (Bnd.cons v η.ρ₀) v A),
          ∀ u, M.frame.R (η.world t) u →
            (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx := by
  have hK := hη.liftK hl
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hnf : Γ.focus ≠ (Γ.bind₂ hT hA).newAt t :=
    (Γ.bind₂ hT hA).toView.ne_newAt (Γ.bind₂ hT hA).here t
  -- the two contents' objects at a successor `u` of `t`, for `n` and `o`
  have gets : ∀ (x : M.frame.Pos (η.world t) (fun v => η.semTy (Bnd.cons v η.ρ₀) v A))
      (o : M.frame.Dom (η.world Γ.focus)
        ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
          ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) (.dia A)), x⟩).sem
          (η.world Γ.focus) (.dia A))) (u : M.frame.W),
      let η₃ := ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) (.dia A)), x⟩).set
          ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ ⟨_, _, o⟩).push ((Γ.bind₂ hT hA).newAt t) u
      ((η₃.get η₃.ρ₀ (Γ.liftDO hT ((Γ.bind₂ hT hA).newAt t))).isSome ↔ M.ext o u) ∧
      ((η₃.get η₃.ρ₀ (Γ.liftDN t ((Γ.bind₂ hT hA).newAt t))).isSome ↔ M.ext x u) ∧
      (∀ h, η₃.get η₃.ρ₀ (Γ.liftDO hT ((Γ.bind₂ hT hA).newAt t)) =
        some ⟨u, _, M.cont o u h⟩) ∧
      (∀ h, η₃.get η₃.ρ₀ (Γ.liftDN t ((Γ.bind₂ hT hA).newAt t)) =
        some ⟨u, _, M.cont x u h⟩) := by
    intro x o u η₃
    have gO : η₃.root ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ = some ⟨_, _, o⟩ :=
      (if_neg hnf).trans (if_pos rfl)
    have gN : η₃.root ⟨Γ.focus, .bnd Γ.sd⟩ =
        some ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) (.dia A)), x⟩ :=
      (if_neg hnf).trans ((if_neg hne).trans (if_pos rfl))
    have gw : η₃.wsem η₃.ρ₀ (.free ((Γ.bind₂ hT hA).newAt t)) = u := if_pos rfl
    have d₁ := Model.stepObj_dia_eq (w' := η.world Γ.focus) _ o _ gw
    have d₂ := Model.stepObj_dia_eq (w' := η.world t) _ x _ gw
    simp only [Env.get, gO, gN, Option.bind_some]
    rw [show ∀ r, M.stepObj (η₃.wsem η₃.ρ₀)
        ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) (.dia A)), x⟩ (.at r) =
        some ⟨η.world t, .dia (η.world t) (fun v => η.semTy (Bnd.cons v η.ρ₀) v A), x⟩
        from fun r => rfl, Option.bind_some]
    erw [d₁, d₂]
    refine ⟨?_, ?_, fun h => dif_pos h, fun h => dif_pos h⟩
    · by_cases h : M.ext o u <;> simp [h]
    · by_cases h : M.ext x u <;> simp [h]
  have eG : ∀ x : M.frame.Pos (η.world t) (fun v => η.semTy (Bnd.cons v η.ρ₀) v A),
      (fun v => (η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) (.dia A)), x⟩).semTy
          (Bnd.cons v (η.set ⟨Γ.focus, .bnd Γ.sd⟩
            ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) (.dia A)), x⟩).ρ₀) v A) =
        fun v => η.semTy (Bnd.cons v η.ρ₀) v A := fun x =>
    funext fun v => Env.semTy_world (η := η.set ⟨Γ.focus, .bnd Γ.sd⟩
      ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) (.dia A)), x⟩) (η' := η) rfl _ _ _
  unfold WFF.ontoLiftD
  simp only [sat]
  constructor
  · intro h x
    obtain ⟨o, ho⟩ := h x
    refine Model.liftD_transfer (eG x) o x fun u hv => ?_
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) (.dia A) (hA.mono (Γ.le_bind _ hT)) o
    have hf₃ := hf₂.push (Γ.bind₂ hT hA).good (Γ.liftK_bind₂ hl hT hA).has false hv
    obtain ⟨i₁, i₂, v₁, v₂⟩ := gets x o u
    refine ⟨⟨fun hp => i₂.mp (ho u hv (.inl ⟨i₁.mpr hp, trivial⟩)).2.1,
      fun hx => i₁.mp (ho u hv (.inr ⟨i₂.mpr hx, trivial⟩)).1⟩, fun hp hx => ?_⟩
    obtain ⟨hs₁, hs₂, hsat⟩ := ho u hv (.inl ⟨i₁.mpr hp, trivial⟩)
    have hf₄ := (hf₃.openW hs₁).openW hs₂
    rw [sat_eqH hM _ hf₄, Term.interp_eta _ _ _ _ _ hf₄, Term.interp_eta _ _ _ _ _ hf₄] at hsat
    exact Frame.Obj.heq_of_eq (Option.some.inj ((v₁ hp).symm.trans (hsat.trans (v₂ hx))))
  · intro h x
    obtain ⟨p, hp⟩ := h x
    refine ⟨cast (congrArg (M.frame.Pos (η.world Γ.focus)) (eG x).symm) p, fun u hv hor => ?_⟩
    obtain ⟨i₁, i₂, v₁, v₂⟩ :=
      gets x (cast (congrArg (M.frame.Pos (η.world Γ.focus)) (eG x).symm) p) u
    have hiff := (Model.ext_cast (eG x).symm p (v := u)).trans (hp u hv).1
    have ho' := hor.elim (fun a => i₁.mp a.1) (fun b => hiff.mpr (i₂.mp b.1))
    have hx' := hiff.mp ho'
    have hs₁ := i₁.mpr ho'
    have hs₂ := i₂.mpr hx'
    refine ⟨hs₁, hs₂, ?_⟩
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) (.dia A) (hA.mono (Γ.le_bind _ hT))
      (cast (congrArg (M.frame.Pos (η.world Γ.focus)) (eG x).symm) p)
    have hf₃ := hf₂.push (Γ.bind₂ hT hA).good (Γ.liftK_bind₂ hl hT hA).has false hv
    have hf₄ := (hf₃.openW hs₁).openW hs₂
    rw [sat_eqH hM _ hf₄, Term.interp_eta _ _ _ _ _ hf₄, Term.interp_eta _ _ _ _ _ hf₄]
    refine (v₁ ho').trans (Eq.trans ?_ (v₂ hx').symm)
    exact congrArg some (Frame.Obj.mk_heq (Env.semTy_world (η := η.set ⟨Γ.focus, .bnd Γ.sd⟩
      ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.at (.free t) (.dia A)), x⟩) (η' := η) rfl _ _ _)
      ((Model.cont_cast_heq (eG x).symm p ho' ((Model.ext_cast (eG x).symm p).mp ho')).trans
        (heq_of_eq ((hp u hv).2 _ hx'))))

/-- ⭐**The backward `□A` lift condition in an environment's terms.** -/
theorem Model.Onto.liftBE_env (hO : M.Onto) (hs : ModalSys.onto .box .eucl = true)
    {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty} {s : Pos}
    (hl : Γ.tree.LiftK .eucl s Γ.focus) (hT : Γ.toView.WfTy A.boxT)
    (hU : Γ.toView.WfTy (.at (.free s) A.boxT))
    (x : M.frame.Nec (η.world Γ.focus) (fun v => .at v (η.semTy (Bnd.cons v η.ρ₀) v A))) :
    ∃ n : M.frame.Nec (η.world s) (fun v => .at v (η.semTy (Bnd.cons v η.ρ₀) v A)),
      ∀ u (hv : M.frame.R (η.world Γ.focus) u) (hw : M.frame.R (η.world s) u),
        M.ev n u hw = M.ev x u hv := by
  have key : ∀ F : M.frame.W → SemTy M.frame.W,
      F = (fun v => SemTy.ofTy (RefMap.cons v (η.wsem η.ρ₀)) v A) →
      ∀ x : M.frame.Nec (η.world Γ.focus) (fun v => .at v (F v)),
        ∃ n : M.frame.Nec (η.world s) (fun v => .at v (F v)),
          ∀ u (hv : M.frame.R (η.world Γ.focus) u) (hw : M.frame.R (η.world s) u),
            M.ev n u hw = M.ev x u hv := by
    intro F hF
    subst hF
    exact hO.liftBE hs Γ.toView A (η.wsem η.ρ₀) hη.arrowW hl hT hU
  exact key _ (funext fun v => by rw [Env.semTy_ofTy, Env.wsem_cons]) x

/-- ⭐**The backward `◇A` lift condition in an environment's terms.** -/
theorem Model.Onto.liftDE_env (hO : M.Onto) (hs : ModalSys.onto .dia .eucl = true)
    {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty} {s : Pos}
    (hl : Γ.tree.LiftK .eucl s Γ.focus) (hT : Γ.toView.WfTy (.dia A))
    (hU : Γ.toView.WfTy (.at (.free s) (.dia A)))
    (x : M.frame.Pos (η.world Γ.focus) (fun v => η.semTy (Bnd.cons v η.ρ₀) v A)) :
    ∃ p : M.frame.Pos (η.world s) (fun v => η.semTy (Bnd.cons v η.ρ₀) v A),
      ∀ u, M.frame.R (η.world Γ.focus) u →
        (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx := by
  have key : ∀ G : M.frame.W → SemTy M.frame.W,
      G = (fun v => SemTy.ofTy (RefMap.cons v (η.wsem η.ρ₀)) v A) →
      ∀ x : M.frame.Pos (η.world Γ.focus) G, ∃ p : M.frame.Pos (η.world s) G,
        ∀ u, M.frame.R (η.world Γ.focus) u →
          (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx := by
    intro G hG
    subst hG
    exact hO.liftDE hs Γ.toView A (η.wsem η.ρ₀) hη.arrowW hl hT hU
  exact key _ (funext fun v => by rw [Env.semTy_ofTy, Env.wsem_cons]) x

/-- ⭐**The backward `□A` lift law's meaning**: every `□A` object at the focus is the lift of one
    at `s`. -/
theorem Model.sat_ontoLiftBE (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree)
    {k : Kind} {A : Ty} {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus) (hT : Γ.toView.WfTy A.boxT)
    (hU : Γ.toView.WfTy (.at (.free s) A.boxT)) :
    sat η (WFF.ontoLiftBE (σ := σ) Γ hl hT hU) ↔
      ∀ x : M.frame.Nec (η.world Γ.focus) (fun v => .at v (η.semTy (Bnd.cons v η.ρ₀) v A)),
        ∃ n : M.frame.Nec (η.world s) (fun v => .at v (η.semTy (Bnd.cons v η.ρ₀) v A)),
          ∀ u (hv : M.frame.R (η.world Γ.focus) u) (hw : M.frame.R (η.world s) u),
            M.ev n u hw = M.ev x u hv := by
  have hK := hη.liftK hl
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hnf : Γ.focus ≠ (Γ.bind₂ hT hU).newAt Γ.focus :=
    (Γ.bind₂ hT hU).toView.ne_newAt (Γ.bind₂ hT hU).here Γ.focus
  have gets : ∀ (x : M.frame.Nec (η.world Γ.focus)
        (fun v => .at v (η.semTy (Bnd.cons v η.ρ₀) v A)))
      (o : M.frame.Dom (η.world Γ.focus)
        ((η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, x⟩).sem
          (η.world Γ.focus) (.at (.free s) A.boxT))) (u : M.frame.W)
      (hv : M.frame.R (η.world Γ.focus) u),
      let η₃ := ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, x⟩).set
          ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ ⟨_, _, o⟩).push ((Γ.bind₂ hT hU).newAt Γ.focus) u
      η₃.get η₃.ρ₀ (.step (.step (.step (Γ.slotO hT) (.at (.free s)))
          (.app (.free ((Γ.bind₂ hT hU).newAt Γ.focus))))
          (.at (.free ((Γ.bind₂ hT hU).newAt Γ.focus)))) =
        some ⟨u, _, M.ev (G := fun v => (η.set ⟨Γ.focus, .bnd Γ.sd⟩
          ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, x⟩).semTy
            (Bnd.cons v (η.set ⟨Γ.focus, .bnd Γ.sd⟩
              ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, x⟩).ρ₀) (η.world s)
            (.at (.bnd 0) A)) o u (hK.succ hv)⟩ ∧
      η₃.get η₃.ρ₀ (.step (.step Γ.slotN (.app (.free ((Γ.bind₂ hT hU).newAt Γ.focus))))
          (.at (.free ((Γ.bind₂ hT hU).newAt Γ.focus)))) =
        some ⟨u, _, M.ev x u hv⟩ := by
    intro x o u hv η₃
    have gO : η₃.root ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ = some ⟨_, _, o⟩ :=
      (if_neg hnf).trans (if_pos rfl)
    have gN : η₃.root ⟨Γ.focus, .bnd Γ.sd⟩ =
        some ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, x⟩ :=
      (if_neg hnf).trans ((if_neg hne).trans (if_pos rfl))
    have gw : η₃.wsem η₃.ρ₀ (.free ((Γ.bind₂ hT hU).newAt Γ.focus)) = u := if_pos rfl
    simp only [Env.get, gO, gN, Option.bind_some]
    refine ⟨?_, ?_⟩
    · rw [show ∀ r, M.stepObj (η₃.wsem η₃.ρ₀) ⟨η.world Γ.focus,
          (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, x⟩).sem
            (η.world Γ.focus) (.at (.free s) A.boxT), o⟩ (.at r) =
          some ⟨η.world s, .nu (η.world s) (fun v => (η.set ⟨Γ.focus, .bnd Γ.sd⟩
            ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, x⟩).semTy
              (Bnd.cons v (η.set ⟨Γ.focus, .bnd Γ.sd⟩
                ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, x⟩).ρ₀) (η.world s)
              (.at (.bnd 0) A)), o⟩
          from fun r => rfl, Option.bind_some]
      erw [Model.stepObj_app_eq _ _ o _ _ _ gw (hK.succ hv), Option.bind_some]
      rfl
    · erw [Model.stepObj_app_eq _ _ x _ _ _ gw hv, Option.bind_some]
      rfl
  have eF : ∀ x : M.frame.Nec (η.world Γ.focus)
        (fun v => .at v (η.semTy (Bnd.cons v η.ρ₀) v A)),
      (fun v => (η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, x⟩).semTy
          (Bnd.cons v (η.set ⟨Γ.focus, .bnd Γ.sd⟩
            ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, x⟩).ρ₀) v A) =
        fun v => η.semTy (Bnd.cons v η.ρ₀) v A := fun x =>
    funext fun v => Env.semTy_world (η := η.set ⟨Γ.focus, .bnd Γ.sd⟩
      ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, x⟩) (η' := η) rfl _ _ _
  unfold WFF.ontoLiftBE
  simp only [sat]
  constructor
  · intro h x
    obtain ⟨o, ho⟩ := h x
    refine Model.lift_transfer (eF x) o x fun u hv hw => ?_
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) _ (hU.mono (Γ.le_bind _ hT)) o
    have hf₃ := hf₂.push (Γ.bind₂ hT hU).good (Γ.bind₂ hT hU).here false hv
    have h₁ := ho u hv
    rw [sat_eqH hM _ hf₃, Term.interp_eta _ _ _ _ _ hf₃, Term.interp_eta _ _ _ _ _ hf₃] at h₁
    obtain ⟨g₁, g₂⟩ := gets x o u hv
    exact Frame.Obj.heq_of_eq (Option.some.inj (g₁.symm.trans (h₁.trans g₂)))
  · intro h x
    obtain ⟨n, hn⟩ := h x
    have eG := congrArg (fun F : M.frame.W → SemTy M.frame.W => fun v => SemTy.at v (F v))
      (eF x).symm
    refine ⟨cast (congrArg (M.frame.Nec (η.world s)) eG) n, fun u hv => ?_⟩
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) _ (hU.mono (Γ.le_bind _ hT))
      (cast (congrArg (M.frame.Nec (η.world s)) eG) n)
    have hf₃ := hf₂.push (Γ.bind₂ hT hU).good (Γ.bind₂ hT hU).here false hv
    rw [sat_eqH hM _ hf₃, Term.interp_eta _ _ _ _ _ hf₃, Term.interp_eta _ _ _ _ _ hf₃]
    obtain ⟨g₁, g₂⟩ := gets x (cast (congrArg (M.frame.Nec (η.world s)) eG) n) u hv
    refine g₁.trans (Eq.trans ?_ g₂.symm)
    exact congrArg some (Frame.Obj.mk_heq (Env.semTy_world (η := η.set ⟨Γ.focus, .bnd Γ.sd⟩
      ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, x⟩) (η' := η) rfl _ _ _)
      ((Model.ev_cast_heq eG n _).trans (heq_of_eq (hn u hv _))))

open Classical in
/-- ⭐**The backward `◇A` lift law's meaning**: every `◇A` object at the focus is the lift of one
    at `s`. -/
theorem Model.sat_ontoLiftDE (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree)
    {k : Kind} {A : Ty} {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus) (hT : Γ.toView.WfTy (.dia A))
    (hU : Γ.toView.WfTy (.at (.free s) (.dia A))) :
    sat η (WFF.ontoLiftDE (σ := σ) Γ hl hT hU) ↔
      ∀ x : M.frame.Pos (η.world Γ.focus) (fun v => η.semTy (Bnd.cons v η.ρ₀) v A),
        ∃ p : M.frame.Pos (η.world s) (fun v => η.semTy (Bnd.cons v η.ρ₀) v A),
          ∀ u, M.frame.R (η.world Γ.focus) u →
            (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx := by
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hnf : Γ.focus ≠ (Γ.bind₂ hT hU).newAt Γ.focus :=
    (Γ.bind₂ hT hU).toView.ne_newAt (Γ.bind₂ hT hU).here Γ.focus
  have gets : ∀ (x : M.frame.Pos (η.world Γ.focus) (fun v => η.semTy (Bnd.cons v η.ρ₀) v A))
      (o : M.frame.Dom (η.world Γ.focus)
        ((η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), x⟩).sem
          (η.world Γ.focus) (.at (.free s) (.dia A)))) (u : M.frame.W),
      let η₃ := ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), x⟩).set
          ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ ⟨_, _, o⟩).push ((Γ.bind₂ hT hU).newAt Γ.focus) u
      ((η₃.get η₃.ρ₀ (Γ.liftDOE hT s ((Γ.bind₂ hT hU).newAt Γ.focus))).isSome ↔ M.ext o u) ∧
      ((η₃.get η₃.ρ₀ (Γ.liftDNE ((Γ.bind₂ hT hU).newAt Γ.focus))).isSome ↔ M.ext x u) ∧
      (∀ h, η₃.get η₃.ρ₀ (Γ.liftDOE hT s ((Γ.bind₂ hT hU).newAt Γ.focus)) =
        some ⟨u, _, M.cont o u h⟩) ∧
      (∀ h, η₃.get η₃.ρ₀ (Γ.liftDNE ((Γ.bind₂ hT hU).newAt Γ.focus)) =
        some ⟨u, _, M.cont x u h⟩) := by
    intro x o u η₃
    have gO : η₃.root ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ = some ⟨_, _, o⟩ :=
      (if_neg hnf).trans (if_pos rfl)
    have gN : η₃.root ⟨Γ.focus, .bnd Γ.sd⟩ =
        some ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), x⟩ :=
      (if_neg hnf).trans ((if_neg hne).trans (if_pos rfl))
    have gw : η₃.wsem η₃.ρ₀ (.free ((Γ.bind₂ hT hU).newAt Γ.focus)) = u := if_pos rfl
    have d₁ := Model.stepObj_dia_eq (w' := η.world s) _ o _ gw
    have d₂ := Model.stepObj_dia_eq (w' := η.world Γ.focus) _ x _ gw
    simp only [Env.get, gO, gN, Option.bind_some]
    rw [show ∀ r, M.stepObj (η₃.wsem η₃.ρ₀) ⟨η.world Γ.focus,
        (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), x⟩).sem
          (η.world Γ.focus) (.at (.free s) (.dia A)), o⟩ (.at r) =
        some ⟨η.world s, .dia ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
          ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), x⟩).wsem (η.set ⟨Γ.focus, .bnd Γ.sd⟩
            ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), x⟩).ρ₀ (.free s))
          (fun v => (η.set ⟨Γ.focus, .bnd Γ.sd⟩
            ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), x⟩).semTy
              (Bnd.cons v (η.set ⟨Γ.focus, .bnd Γ.sd⟩
                ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), x⟩).ρ₀) v A), o⟩
        from fun r => rfl, Option.bind_some]
    erw [d₁, d₂]
    refine ⟨?_, ?_, fun h => dif_pos h, fun h => dif_pos h⟩
    · by_cases h : M.ext o u <;> simp [h]
    · by_cases h : M.ext x u <;> simp [h]
  have eG : ∀ x : M.frame.Pos (η.world Γ.focus) (fun v => η.semTy (Bnd.cons v η.ρ₀) v A),
      (fun v => (η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), x⟩).semTy
          (Bnd.cons v (η.set ⟨Γ.focus, .bnd Γ.sd⟩
            ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), x⟩).ρ₀) v A) =
        fun v => η.semTy (Bnd.cons v η.ρ₀) v A := fun x =>
    funext fun v => Env.semTy_world (η := η.set ⟨Γ.focus, .bnd Γ.sd⟩
      ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), x⟩) (η' := η) rfl _ _ _
  unfold WFF.ontoLiftDE
  simp only [sat]
  constructor
  · intro h x
    obtain ⟨o, ho⟩ := h x
    refine Model.liftD_transfer (eG x) o x fun u hv => ?_
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) _ (hU.mono (Γ.le_bind _ hT)) o
    have hf₃ := hf₂.push (Γ.bind₂ hT hU).good (Γ.bind₂ hT hU).here false hv
    obtain ⟨i₁, i₂, v₁, v₂⟩ := gets x o u
    refine ⟨⟨fun hp => i₂.mp (ho u hv (.inl ⟨i₁.mpr hp, trivial⟩)).2.1,
      fun hx => i₁.mp (ho u hv (.inr ⟨i₂.mpr hx, trivial⟩)).1⟩, fun hp hx => ?_⟩
    obtain ⟨hs₁, hs₂, hsat⟩ := ho u hv (.inl ⟨i₁.mpr hp, trivial⟩)
    have hf₄ := (hf₃.openW hs₁).openW hs₂
    rw [sat_eqH hM _ hf₄, Term.interp_eta _ _ _ _ _ hf₄, Term.interp_eta _ _ _ _ _ hf₄] at hsat
    exact Frame.Obj.heq_of_eq (Option.some.inj ((v₁ hp).symm.trans (hsat.trans (v₂ hx))))
  · intro h x
    obtain ⟨p, hp⟩ := h x
    refine ⟨cast (congrArg (M.frame.Pos (η.world s)) (eG x).symm) p, fun u hv hor => ?_⟩
    obtain ⟨i₁, i₂, v₁, v₂⟩ := gets x (cast (congrArg (M.frame.Pos (η.world s)) (eG x).symm) p) u
    have hiff := (Model.ext_cast (eG x).symm p (v := u)).trans (hp u hv).1
    have ho' := hor.elim (fun a => i₁.mp a.1) (fun b => hiff.mpr (i₂.mp b.1))
    have hx' := hiff.mp ho'
    have hs₁ := i₁.mpr ho'
    have hs₂ := i₂.mpr hx'
    refine ⟨hs₁, hs₂, ?_⟩
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) _ (hU.mono (Γ.le_bind _ hT))
      (cast (congrArg (M.frame.Pos (η.world s)) (eG x).symm) p)
    have hf₃ := hf₂.push (Γ.bind₂ hT hU).good (Γ.bind₂ hT hU).here false hv
    have hf₄ := (hf₃.openW hs₁).openW hs₂
    rw [sat_eqH hM _ hf₄, Term.interp_eta _ _ _ _ _ hf₄, Term.interp_eta _ _ _ _ _ hf₄]
    refine (v₁ ho').trans (Eq.trans ?_ (v₂ hx').symm)
    exact congrArg some (Frame.Obj.mk_heq (Env.semTy_world (η := η.set ⟨Γ.focus, .bnd Γ.sd⟩
      ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), x⟩) (η' := η) rfl _ _ _)
      ((Model.cont_cast_heq (eG x).symm p ho' ((Model.ext_cast (eG x).symm p).mp ho')).trans
        (heq_of_eq ((hp u hv).2 _ hx'))))

end V14
