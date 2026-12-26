import QML.QML_v14_Compile
import QML.QML_v14_SemEta

/-!
# QML v14 — the strong laws' conditions on models

Step 5c (plan §7.2j).  The strong laws' onto rows are axioms (`LawInst`, premise `⊤`); a model
satisfies them when the maps of the axioms whose flags are on are onto, at their value pairs (K,
T, B) or lift pairs (4, 5) (`Model.Laws`; plan §7.2m).  As with `Model.Closed`, the condition is
stated for the families that well-formed types mean under a map of references `ws` respecting a
tree's arrows: the canonical model's carriers exist only for syntactic families.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- `q` extends `p`: wherever `p` is present, so is `q`, with the same content. -/
def Model.DiaLe (M : Model.{u} σ) {w : M.frame.W} {G : SemTy M.frame.W}
    (p q : M.frame.Pos w G) : Prop :=
  ∀ v (hp : M.ext p v), ∃ hq : M.ext q v, M.cont q v hq = M.cont p v hp

/-- Gluing at `(w, v)`: possible objects both present at `v` with one content there have a
    common extension. -/
def Model.GlueAt (M : Model.{u} σ) (w v : M.frame.W) (G : SemTy M.frame.W) : Prop :=
  ∀ x y : M.frame.Pos w G, ∀ (hy : M.ext y v) (hx : M.ext x v),
    M.cont y v hy = M.cont x v hx → ∃ c : M.frame.Pos w G, M.DiaLe y c ∧ M.DiaLe x c

/-- Binary pairing at `(w, v)`: possible objects of two families both present at `v` have a
    possible pair present wherever both are, whose contents give theirs (so present exactly
    there). -/
def Model.PairBinAt (M : Model.{u} σ) (w v : M.frame.W) (G H : SemTy M.frame.W) : Prop :=
  ∀ (x : M.frame.Pos w G) (y : M.frame.Pos w H), M.ext y v → M.ext x v →
    ∃ c : M.frame.Pos w (.prod G H), (∀ u, M.ext x u → M.ext y u → M.ext c u) ∧
      (∀ u hc, ∃ hx, M.cont x u hx = (M.cont c u hc).1) ∧
      (∀ u hc, ∃ hy, M.cont y u hy = (M.cont c u hc).2)

/-- Pairing at `(w, v)`: binary, and nullary (a `◇𝟙` object present at every successor of
    `w`). -/
def Model.PairAt (M : Model.{u} σ) (w v : M.frame.W) (G H : SemTy M.frame.W) : Prop :=
  M.PairBinAt w v G H ∧ ∃ e : M.frame.Pos w .unit, ∀ u, M.frame.R w u → M.ext e u

/-- Extension at `(w, v)`: every possible object present at `v` is a necessary object of `□`'s
    family restricted to its extent: wherever it is present, its content is the value there. -/
def Model.ExtAt (M : Model.{u} σ) (w v : M.frame.W) (G : SemTy M.frame.W) : Prop :=
  ∀ x : M.frame.Pos w G, M.ext x v → ∃ n : M.frame.Nec w (.atB 0 G),
    ∀ u (hu : M.frame.R w u) (hx : M.ext x u), M.ev n u hu = M.cont x u hx

/-- ⭐**The strong laws' conditions over well-formed types** (step 5c, plan §8 item 3): the onto
    conditions (at a value pair of an axiom whose flag is on, every object of a well-formed
    `ν`-type's value type is some `ν`-object's value; and the lifts), and D's rows, onto and
    injective, at some successor.  The other injectivity conditions are frame-level fields of
    `Model` (`ev_injK`, `cont_injK`, …); these are stated over types, and the canonical model
    proves them through the truth lemma. -/
structure Model.Laws (M : Model.{u} σ) : Prop where
  box : ∀ {k : Kind}, ModalSys.onto .box k = true → ∀ (V : Ctx) (B : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    V.WfTy (.nu B) → ∀ {v : M.frame.W}, M.frame.RelK k (ws (.free V.focus)) v →
    ∀ x : M.frame.Dom (ws (.free V.focus)) ((SemTy.ofTyK ws 1 B).inst 0 v),
      ∃ n : M.frame.Nec (ws (.free V.focus)) (SemTy.ofTyK ws 1 B), ∀ h, M.ev n v h = x
  /-- At a value pair of an axiom whose flag is on, every object of a well-formed `◇`-type's
      content type at the successor is some possible object's content there. -/
  dia : ∀ {k : Kind}, ModalSys.onto .dia k = true → ∀ (V : Ctx) (A : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    V.WfTy (.dia A) → ∀ {v : M.frame.W}, M.frame.RelK k (ws (.free V.focus)) v →
    ∀ x : M.frame.Dom v ((SemTy.ofTyK ws 1 A).inst 0 v),
      ∃ p : M.frame.Pos (ws (.free V.focus)) (SemTy.ofTyK ws 1 A),
        ∃ h : M.ext p v, M.cont p v h = x
  /-- Strong 4's lift for `□A`: at a comp lift pair from the focus's world, every `□A` object at
      the second world is the lift of one at the first, with the same values at the second's
      successors. -/
  liftB : ModalSys.onto .box .comp = true → ∀ (V : Ctx) (A : Ty) (ws : WRef → M.frame.W),
    (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) → ∀ {t : Pos},
    V.tree.LiftK .comp V.focus t → V.WfTy (.at (.free t) A.boxT) → V.WfTy A.boxT →
    ∀ x : M.frame.Nec (ws (.free t)) (SemTy.ofTyK ws 1 (.at (.bnd 0) A)),
      ∃ n : M.frame.Nec (ws (.free V.focus)) (SemTy.ofTyK ws 1 (.at (.bnd 0) A)),
        ∀ u (hv : M.frame.R (ws (.free t)) u) (hw : M.frame.R (ws (.free V.focus)) u),
          M.ev n u hw = M.ev x u hv
  /-- Strong 4's lift for `◇A`: at a comp lift pair from the focus, every `◇A` object at the
      second world is the lift of one at the first, with the same presence and contents at the
      second's successors. -/
  liftD : ModalSys.onto .dia .comp = true → ∀ (V : Ctx) (A : Ty) (ws : WRef → M.frame.W),
    (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) → ∀ {t : Pos},
    V.tree.LiftK .comp V.focus t → V.WfTy (.at (.free t) (.dia A)) → V.WfTy (.dia A) →
    ∀ x : M.frame.Pos (ws (.free t)) (SemTy.ofTyK ws 1 A),
      ∃ p : M.frame.Pos (ws (.free V.focus)) (SemTy.ofTyK ws 1 A),
        ∀ u, M.frame.R (ws (.free t)) u →
          (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx
  /-- Strong 5's lift for `□A`: at a eucl lift pair into the focus, every `□A` object at the
      focus's world is the lift of one at the first world. -/
  liftBE : ModalSys.onto .box .eucl = true → ∀ (V : Ctx) (A : Ty) (ws : WRef → M.frame.W),
    (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) → ∀ {s : Pos},
    V.tree.LiftK .eucl s V.focus → V.WfTy A.boxT → V.WfTy (.at (.free s) A.boxT) →
    ∀ x : M.frame.Nec (ws (.free V.focus)) (SemTy.ofTyK ws 1 (.at (.bnd 0) A)),
      ∃ n : M.frame.Nec (ws (.free s)) (SemTy.ofTyK ws 1 (.at (.bnd 0) A)),
        ∀ u (hv : M.frame.R (ws (.free V.focus)) u) (hw : M.frame.R (ws (.free s)) u),
          M.ev n u hw = M.ev x u hv
  /-- Strong 5's lift for `◇A`. -/
  liftDE : ModalSys.onto .dia .eucl = true → ∀ (V : Ctx) (A : Ty) (ws : WRef → M.frame.W),
    (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) → ∀ {s : Pos},
    V.tree.LiftK .eucl s V.focus → V.WfTy (.dia A) → V.WfTy (.at (.free s) (.dia A)) →
    ∀ x : M.frame.Pos (ws (.free V.focus)) (SemTy.ofTyK ws 1 A),
      ∃ p : M.frame.Pos (ws (.free s)) (SemTy.ofTyK ws 1 A),
        ∀ u, M.frame.R (ws (.free V.focus)) u →
          (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx
  /-- D's box row (strong D, `docs/v14-plan.md` §8 item 3): some successor of the focus's world
      is a value pair for the `ν`-type, read with `ν`'s new branch there. -/
  boxD : ModalSys.D = true → ModalSys.onto .box .ser = true → ∀ (V : Ctx) (B : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    (V.addChild V.focus V.here).WfTy (.nu B) → ∃ v, M.frame.R (ws (.free V.focus)) v ∧
      ∀ x : M.frame.Dom (ws (.free V.focus))
          ((SemTy.ofTyK (RefMap.upd ws (V.newAt V.focus) v) 1 B).inst 0 v),
        ∃ n : M.frame.Nec (ws (.free V.focus))
            (SemTy.ofTyK (RefMap.upd ws (V.newAt V.focus) v) 1 B),
          ∀ h, M.ev n v h = x
  /-- D's dia row: some successor of the focus's world is a value pair for the `◇`-type, read
      with `ν`'s new branch there. -/
  diaD : ModalSys.D = true → ModalSys.onto .dia .ser = true → ∀ (V : Ctx) (A : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    (V.addChild V.focus V.here).WfTy (.dia A) → ∃ v, M.frame.R (ws (.free V.focus)) v ∧
      ∀ x : M.frame.Dom v ((SemTy.ofTyK (RefMap.upd ws (V.newAt V.focus) v) 1 A).inst 0 v),
        ∃ p : M.frame.Pos (ws (.free V.focus))
            (SemTy.ofTyK (RefMap.upd ws (V.newAt V.focus) v) 1 A),
          ∃ h : M.ext p v, M.cont p v h = x
  /-- D's box injectivity row: at some successor of the focus's world, `ν`-objects of the type
      (read with `ν`'s new branch there) with one value there are the same.  An injectivity
      condition, kept with the onto ones since its canonical proof needs the truth lemma. -/
  injBoxD : ModalSys.D = true → ModalSys.inj .box .ser = true → ∀ (V : Ctx) (B : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    (V.addChild V.focus V.here).WfTy (.nu B) →
      ∃ v, ∃ hv : M.frame.R (ws (.free V.focus)) v,
        ∀ x y : M.frame.Nec (ws (.free V.focus))
            (SemTy.ofTyK (RefMap.upd ws (V.newAt V.focus) v) 1 B),
          M.ev y v hv = M.ev x v hv → y = x
  /-- D's dia injectivity row: at some successor of the focus's world, possible objects of the
      type (read with `ν`'s new branch there), both present there with one content, are the
      same. -/
  injDiaD : ModalSys.D = true → ModalSys.inj .dia .ser = true → ∀ (V : Ctx) (A : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    (V.addChild V.focus V.here).WfTy (.dia A) →
      ∃ v, M.frame.R (ws (.free V.focus)) v ∧
        ∀ x y : M.frame.Pos (ws (.free V.focus))
            (SemTy.ofTyK (RefMap.upd ws (V.newAt V.focus) v) 1 A),
          ∀ (hy : M.ext y v) (hx : M.ext x v), M.cont y v hy = M.cont x v hx → y = x
  /-- Gluing (plan §7.2u): at a value pair of an axiom whose flag is on, possible objects of a
      well-formed `◇`-type both present at the second world with one content there have a
      common extension. -/
  glue : ∀ {k : Kind}, ModalSys.glue k = true → ∀ (V : Ctx) (A : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    V.WfTy (.dia A) → ∀ {v : M.frame.W}, M.frame.RelK k (ws (.free V.focus)) v →
      M.GlueAt (ws (.free V.focus)) v (SemTy.ofTyK ws 1 A)
  /-- D's gluing row: at some successor of the focus's world, read with `ν`'s new branch
      there. -/
  glueD : ModalSys.D = true → ModalSys.glue .ser = true → ∀ (V : Ctx) (A : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    (V.addChild V.focus V.here).WfTy (.dia A) → ∃ v, M.frame.R (ws (.free V.focus)) v ∧
      M.GlueAt (ws (.free V.focus)) v (SemTy.ofTyK (RefMap.upd ws (V.newAt V.focus) v) 1 A)
  /-- The lift gluing rows: at a lift pair `(focus, q)`, K's row at every successor of `q`,
      read with `ν_q`'s new branch there. -/
  glueL : ∀ {k : Kind}, ModalSys.glue k = true → ∀ (V : Ctx) (A : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    ∀ {q : Pos} (hl : V.tree.LiftK k V.focus q), (V.addChild q hl.has).WfTy (.dia A) →
    ∀ u, M.frame.R (ws (.free q)) u →
      M.GlueAt (ws (.free V.focus)) u (SemTy.ofTyK (RefMap.upd ws (V.newAt q) u) 1 A)
  /-- ⭐**Pairing** (plan §7.2u): at a `RelK k` pair `(w, v)`, possible objects of two
      well-formed families both present at `v` pair, and some `◇𝟙` object is present at every
      successor of `w`. -/
  pair : ∀ {k : Kind}, ModalSys.pair k = true → ∀ (V : Ctx) (A B : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    V.WfTy (.dia A) → V.WfTy (.dia B) → ∀ {v : M.frame.W},
    M.frame.RelK k (ws (.free V.focus)) v →
      M.PairAt (ws (.free V.focus)) v (SemTy.ofTyK ws 1 A) (SemTy.ofTyK ws 1 B)
  /-- D's pairing row: at some successor of the focus's world. -/
  pairD : ModalSys.D = true → ModalSys.pair .ser = true → ∀ (V : Ctx) (A B : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    (V.addChild V.focus V.here).WfTy (.dia A) → (V.addChild V.focus V.here).WfTy (.dia B) →
    ∃ v, M.frame.R (ws (.free V.focus)) v ∧
      M.PairAt (ws (.free V.focus)) v (SemTy.ofTyK (RefMap.upd ws (V.newAt V.focus) v) 1 A)
        (SemTy.ofTyK (RefMap.upd ws (V.newAt V.focus) v) 1 B)
  /-- The lift pairing rows: at a lift pair `(focus, q)`, K's row at every successor of `q`. -/
  pairL : ∀ {k : Kind}, ModalSys.pair k = true → ∀ (V : Ctx) (A B : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    ∀ {q : Pos} (hl : V.tree.LiftK k V.focus q), (V.addChild q hl.has).WfTy (.dia A) →
    (V.addChild q hl.has).WfTy (.dia B) → ∀ u, M.frame.R (ws (.free q)) u →
      M.PairAt (ws (.free V.focus)) u (SemTy.ofTyK (RefMap.upd ws (V.newAt q) u) 1 A)
        (SemTy.ofTyK (RefMap.upd ws (V.newAt q) u) 1 B)
  /-- ⭐**Extension** (plan §7.2u): at a `RelK k` pair `(w, v)`, every possible object of a
      well-formed family present at `v` is a necessary object restricted to its extent. -/
  ext : ∀ {k : Kind}, ModalSys.ext k = true → ∀ (V : Ctx) (A : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    V.WfTy (.dia A) → ∀ {v : M.frame.W}, M.frame.RelK k (ws (.free V.focus)) v →
      M.ExtAt (ws (.free V.focus)) v (SemTy.ofTyK ws 1 A)
  /-- D's extension row: at some successor of the focus's world. -/
  extD : ModalSys.D = true → ModalSys.ext .ser = true → ∀ (V : Ctx) (A : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    (V.addChild V.focus V.here).WfTy (.dia A) → ∃ v, M.frame.R (ws (.free V.focus)) v ∧
      M.ExtAt (ws (.free V.focus)) v (SemTy.ofTyK (RefMap.upd ws (V.newAt V.focus) v) 1 A)
  /-- The lift extension rows: at a lift pair `(focus, q)`, K's row at every successor of `q`. -/
  extL : ∀ {k : Kind}, ModalSys.ext k = true → ∀ (V : Ctx) (A : Ty)
    (ws : WRef → M.frame.W), (∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) →
    ∀ {q : Pos} (hl : V.tree.LiftK k V.focus q), (V.addChild q hl.has).WfTy (.dia A) →
    ∀ u, M.frame.R (ws (.free q)) u →
      M.ExtAt (ws (.free V.focus)) u (SemTy.ofTyK (RefMap.upd ws (V.newAt q) u) 1 A)

variable {M : Model.{u} σ}

/-- An object read at a type equal to its own. -/
theorem Frame.Obj.mk_cast {F : Frame.{u} σ} {w : F.W} {S S' : SemTy F.W} (e : S = S')
    (x : F.Dom w S) : (⟨w, S', cast (congrArg (F.Dom w) e) x⟩ : F.Obj) = ⟨w, S, x⟩ := by
  subst e
  rfl

/-- ⭐**The box onto condition in an environment's terms.** -/
theorem Model.Laws.box_env (hO : M.Laws) {k : Kind} (hs : ModalSys.onto .box k = true)
    {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {B : Ty} (hB : Γ.WfTy (.nu B)) {t : Pos}
    (hk : M.frame.RelK k (η.world Γ.focus) (η.world t))
    (x : M.frame.Dom (η.world Γ.focus) ((η.semB η.ρ₀ B).inst 0 (η.world t))) :
    ∃ y : M.frame.Nec (η.world Γ.focus)
        (η.semB η.ρ₀ B),
      ∀ h, M.ev y (η.world t) h = x :=
  hO.box hs Γ B (η.wsem η.ρ₀) hη.arrowW hB hk x

/-- ⭐**The dia onto condition in an environment's terms.** -/
theorem Model.Laws.dia_env (hO : M.Laws) {k : Kind} (hs : ModalSys.onto .dia k = true)
    {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty} (hA : Γ.WfTy (.dia A)) {t : Pos}
    (hk : M.frame.RelK k (η.world Γ.focus) (η.world t))
    (x : M.frame.Dom (η.world t) ((η.semB η.ρ₀ A).inst 0 (η.world t))) :
    ∃ p : M.frame.Pos (η.world Γ.focus) (η.semB η.ρ₀ A),
      ∃ h : M.ext p (η.world t), M.cont p (η.world t) h = x :=
  hO.dia hs Γ A (η.wsem η.ρ₀) hη.arrowW hA hk x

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
theorem Model.nec_transfer {w v : M.frame.W} {G₁ G₂ : SemTy M.frame.W}
    (eG : G₁ = G₂) (y : M.frame.Nec w G₁) (x : M.frame.Dom w (G₂.inst 0 v))
    (hy : ∀ h, HEq (M.ev y v h) x) : ∃ y' : M.frame.Nec w G₂, ∀ h, M.ev y' v h = x := by
  subst eG
  exact ⟨y, fun h => eq_of_heq (hy h)⟩

/-- ⭐**A satisfied box onto axiom gives the preimages** (the converse of its soundness). -/
theorem Model.box_of_sat (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {B : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (B.inst 0 t))
    (hB : Γ.WfTy (.nu B)) (h : sat η (WFF.ontoBox (σ := σ) Γ ha hT hB))
    (x : M.frame.Dom (η.world Γ.focus) ((η.semB η.ρ₀ B).inst 0 (η.world t))) :
    ∃ y : M.frame.Nec (η.world Γ.focus)
        (η.semB η.ρ₀ B),
      ∀ h, M.ev y (η.world t) h = x := by
  have ex : η.sem (B.inst 0 t) =
      (η.semB η.ρ₀ B).inst 0 (η.world t) := η.sem_inst_semB B t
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
    ⟨η.world Γ.focus, η.sem (B.inst 0 t), cast (congrArg _ ex.symm) x⟩
  refine Model.nec_transfer (G₁ := η₁.semB η₁.ρ₀ B)
    (G₂ := η.semB η.ρ₀ B)
    rfl y₀ x fun hR => ?_
  erw [M.stepObj_app (G := η₁.semB η₁.ρ₀ B)
    η.world y₀ t hR] at hy
  exact (Frame.Obj.heq_of_eq (Option.some.inj hy)).trans (cast_heq _ x)

/-- ⭐**The box injectivity law's meaning**: `ν`-objects with one value at `t` are the same. -/
theorem Model.sat_injBox (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {B : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (B.inst 0 t))
    (hB : Γ.WfTy (.nu B)) :
    sat η (WFF.injBox (σ := σ) Γ ha hT hB) ↔
      ∀ x y : M.frame.Nec (η.world Γ.focus)
          (η.semB η.ρ₀ B),
        M.ev y (η.world t) (hη.arrow ha) = M.ev x (η.world t) (hη.arrow ha) → y = x := by
  have hR : M.frame.R (η.world Γ.focus) (η.world t) := hη.arrow ha
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (.nu B) hB).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hS : ∀ o, (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).semTy = η.semTy := fun o =>
    funext fun ρ => funext fun A => Env.semTy_world (η := η.set _ o) (η' := η) rfl ρ A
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
  erw [M.stepObj_app η.world y t hR, M.stepObj_app η.world x t hR]
  constructor
  · intro h e
    exact Frame.Obj.mk_inj (Option.some.inj (h (congrArg (fun z => some (⟨η.world Γ.focus,
      (η.semB η.ρ₀ B).inst 0 (η.world t), z⟩ : M.frame.Obj)) e)))
  · intro h e
    exact congrArg (fun z => some (⟨η.world Γ.focus, η.sem (.nu B), z⟩ :
      M.frame.Obj)) (h (Frame.Obj.mk_inj (Option.some.inj e)))

open Classical in
/-- A possible object's step at a reference whose world is known. -/
theorem Model.stepObj_dia_eq (ws : Pos → M.frame.W) {w v : M.frame.W} {G : SemTy M.frame.W}
    (p : M.frame.Pos w G) (u : Pos) (hu : ws u = v) :
    M.stepObj ws ⟨w, .dia G, p⟩ (.dia u) =
      if h : M.ext p v then some ⟨v, G.inst 0 v, M.cont p v h⟩ else none := by
  subst hu
  rfl

/-- ⭐**The dia injectivity law's meaning**: possible objects both present at `t` with one
    content there are the same. -/
theorem Model.sat_injDia (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (.at (.free t) (A.inst 0 t)))
    (hA : Γ.WfTy (.dia A)) :
    sat η (WFF.injDia (σ := σ) Γ ha hT hA) ↔
      ∀ x y : M.frame.Pos (η.world Γ.focus) (η.semB η.ρ₀ A),
        ∀ (hy : M.ext y (η.world t)) (hx : M.ext x (η.world t)),
          M.cont y (η.world t) hy = M.cont x (η.world t) hx → y = x := by
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hS : ∀ o, (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).semTy = η.semTy := fun o =>
    funext fun ρ => funext fun A => Env.semTy_world (η := η.set _ o) (η' := η) rfl ρ A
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
      erw [Model.stepObj_dia_eq (v := η.world t) η.world y t rfl]
      rw [dif_pos hy]
      rfl)).openW (y := .step Γ.slotN (.dia t)) (by
      simp only [Env.get]
      erw [Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl]
      simp only [Option.bind_some]
      erw [Model.stepObj_dia_eq (v := η.world t) η.world x t rfl]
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
      erw [Model.stepObj_dia_eq (v := η.world t) η.world y t rfl]
      rw [dif_pos hy]
      rfl
    · simp only [Env.get]
      erw [Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl]
      simp only [Option.bind_some]
      erw [Model.stepObj_dia_eq (v := η.world t) η.world x t rfl]
      rw [dif_pos hx]
      rfl
    · rw [sat_eqH hM _ (hf₃ hy hx), Term.interp_eta _ _ _ _ _ (hf₃ hy hx),
        Term.interp_eta _ _ _ _ _ (hf₃ hy hx)]
      simp only [Env.get]
      erw [Env.set_root_eq _ _ rfl, Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl]
      simp only [Option.bind_some]
      erw [Model.stepObj_dia_eq (v := η.world t) η.world y t rfl,
        Model.stepObj_dia_eq (v := η.world t) η.world x t rfl]
      rw [dif_pos hy, dif_pos hx]
      exact congrArg (fun z => some (⟨η.world t, (η.semB η.ρ₀ A).inst 0 (η.world t), z⟩ :
        M.frame.Obj)) e
  · rintro H ⟨s₁, s₂, hq⟩
    have hy : M.ext y (η.world t) := by
      by_contra hn
      simp only [Env.get] at s₁
      erw [Env.set_root_eq _ _ rfl] at s₁
      simp only [Option.bind_some] at s₁
      erw [Model.stepObj_dia_eq (v := η.world t) η.world y t rfl] at s₁
      rw [dif_neg hn] at s₁
      exact absurd s₁ (by simp)
    have hx : M.ext x (η.world t) := by
      by_contra hn
      simp only [Env.get] at s₂
      erw [Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl] at s₂
      simp only [Option.bind_some] at s₂
      erw [Model.stepObj_dia_eq (v := η.world t) η.world x t rfl] at s₂
      rw [dif_neg hn] at s₂
      exact absurd s₂ (by simp)
    rw [sat_eqH hM _ (hf₃ hy hx), Term.interp_eta _ _ _ _ _ (hf₃ hy hx),
      Term.interp_eta _ _ _ _ _ (hf₃ hy hx)] at hq
    simp only [Env.get] at hq
    erw [Env.set_root_eq _ _ rfl, Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl] at hq
    simp only [Option.bind_some] at hq
    erw [Model.stepObj_dia_eq (v := η.world t) η.world y t rfl,
      Model.stepObj_dia_eq (v := η.world t) η.world x t rfl] at hq
    rw [dif_pos hy, dif_pos hx] at hq
    have e := H hy hx (Frame.Obj.mk_inj (Option.some.inj hq))
    simp only [Env.get]
    erw [Env.set_root_eq _ _ rfl, Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl]
    exact congrArg (fun z => some (⟨η.world Γ.focus, η.sem (.dia A), z⟩ :
      M.frame.Obj)) e

/-- ⭐**`⊑`'s meaning**: in a full model, `t ⊑ s` holds iff `s`'s value extends `t`'s. -/
theorem Model.sat_leDia (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
    (t s : Term σ Γ (.dia A)) {G : SemTy M.frame.W} {p q : M.frame.Pos (η.world Γ.focus) G}
    (hp : Term.interp η t = some ⟨_, .dia G, p⟩) (hq : Term.interp η s = some ⟨_, .dia G, q⟩) :
    sat η (WFF.leDia t s) ↔ M.DiaLe p q := by
  rw [Term.interp_dia η t] at hp
  rw [Term.interp_dia η s] at hq
  obtain ⟨p', e, ep, ip⟩ := Model.diaVal_some hp
  cases e
  obtain ⟨q', e', eq, iq⟩ := Model.diaVal_some hq
  obtain rfl := Frame.Obj.mk_inj e'
  have fit : ∀ v (hv : M.frame.R (η.world Γ.focus) v)
      (h₁ : ((η.push Γ.c v).get (Γ.contC t.diaHeld)).isSome)
      (h₂ : ((η.push Γ.c v).get (Γ.contC s.diaHeld)).isSome),
      (η.push Γ.c v).Fits (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty).tree :=
    fun v hv h₁ h₂ =>
      ((hη.push Γ.good Γ.here hv).openW (y := Γ.cont t.diaHeld)
        h₁).openW (y := Γ.cont s.diaHeld) h₂
  unfold WFF.leDia
  simp only [sat, and_true]
  constructor
  · intro h v hpv
    have hv := ((ep v).mp hpv).1
    obtain ⟨h₁', h₂', h₃⟩ := h v hv ((ep v).mp hpv).2
    have hqv : M.ext q v := (eq v).mpr ⟨hv, h₂'⟩
    refine ⟨hqv, ?_⟩
    have := (sat_eqH hM _ (fit v hv h₁' h₂') _ _).mp h₃
    rw [Term.interp_wkTo, Term.interp_wkTo, ip v hpv, iq v hqv] at this
    exact (Frame.Obj.mk_inj (Option.some.inj this)).symm
  · intro H v hv h₁
    have hpv := (ep v).mpr ⟨hv, h₁⟩
    obtain ⟨hqv, ec⟩ := H v hpv
    have h₂ := ((eq v).mp hqv).2
    refine ⟨h₁, h₂, (sat_eqH hM _ (fit v hv h₁ h₂) _ _).mpr ?_⟩
    rw [Term.interp_wkTo, Term.interp_wkTo, ip v hpv, iq v hqv, ec]

/-- ⭐**The dia gluing law's meaning.** -/
theorem Model.sat_glueDia (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (.at (.free t) (A.inst 0 t)))
    (hA : Γ.WfTy (.dia A)) :
    sat η (WFF.glueDia (σ := σ) Γ ha hT hA) ↔
      M.GlueAt (η.world Γ.focus) (η.world t) (η.semB η.ρ₀ A) := by
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hneO : (⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ : Root) ≠
      ⟨Γ.focus, .bnd (Γ.bind₂ hA hA).sd⟩ := by
    simp only [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hneN : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind₂ hA hA).sd⟩ := by
    simp only [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hS : ∀ o, (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).semTy = η.semTy := fun o =>
    funext fun ρ => funext fun A => Env.semTy_world (η := η.set _ o) (η' := η) rfl ρ A
  have hS₂ : ∀ o o', ((η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).set
      ⟨(Γ.bind (.dia A) hA).focus, .bnd (Γ.bind (.dia A) hA).sd⟩ o').semTy = η.semTy :=
    fun o o' =>
    funext fun ρ => funext fun A => Env.semTy_world (η := (η.set _ o).set _ o') (η' := η) rfl ρ A
  unfold WFF.glueDia Model.GlueAt
  simp only [sat]
  refine forall_congr' fun x => ?_
  unfold Env.sem
  rw [hS]
  refine forall_congr' fun y => ?_
  rw [hS₂]
  have hf₁ := hη.set (.dia A) hA x
  have hf₂ := fun y' => hf₁.set (Γ := Γ.bind (.dia A) hA) (.dia A) (hA.mono (Γ.le_bind _ hA)) y'
  unfold Env.sem at hf₂
  rw [hS] at hf₂
  replace hf₂ := hf₂ y
  have hf₄ := fun c => hf₂.set (Γ := Γ.bind₂ hA hA) (.dia A) (hA.mono (Γ.le_bind₂ hA hA)) c
  unfold Env.sem at hf₄
  rw [hS₂] at hf₄
  have hf₃ := fun (hy : M.ext y (η.world t)) (hx : M.ext x (η.world t)) =>
    (hf₂.openW (y := Γ.contO hA t) (by
      simp only [Env.get]
      erw [Env.set_root_eq _ _ rfl]
      simp only [Option.bind_some]
      erw [Model.stepObj_dia_eq (v := η.world t) η.world y t rfl]
      rw [dif_pos hy]
      rfl)).openW (y := .step Γ.slotN (.dia t)) (by
      simp only [Env.get]
      erw [Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl]
      simp only [Option.bind_some]
      erw [Model.stepObj_dia_eq (v := η.world t) η.world x t rfl]
      rw [dif_pos hx]
      rfl)
  have eY := fun c => (Term.interp_eta _ _ (Γ.slotO hA) (Γ.ty₃O hA hA hA)
    (hA.mono (Γ.le_bind₃ hA hA hA)) (hf₄ c)).trans (by
      simp only [Env.get]
      erw [Env.set_root_ne _ _ hneO, Env.set_root_eq _ _ rfl])
  have eX := fun c => (Term.interp_eta _ _ Γ.slotN (Γ.ty₃N hA hA hA)
    (hA.mono (Γ.le_bind₃ hA hA hA)) (hf₄ c)).trans (by
      simp only [Env.get]
      erw [Env.set_root_ne _ _ hneN, Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl])
  have eC := fun c => (Term.interp_eta _ _ (Γ.slotC hA hA) (Γ.ty₃C hA hA hA)
    (hA.mono (Γ.le_bind₃ hA hA hA)) (hf₄ c)).trans (by
      simp only [Env.get]
      erw [Env.set_root_eq _ _ rfl])
  constructor
  · intro h hy hx e
    obtain ⟨c, h₁, h₂⟩ := h (by
      refine ⟨?_, ?_, ?_⟩
      · simp only [Env.get]
        erw [Env.set_root_eq _ _ rfl]
        simp only [Option.bind_some]
        erw [Model.stepObj_dia_eq (v := η.world t) η.world y t rfl]
        rw [dif_pos hy]
        rfl
      · simp only [Env.get]
        erw [Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl]
        simp only [Option.bind_some]
        erw [Model.stepObj_dia_eq (v := η.world t) η.world x t rfl]
        rw [dif_pos hx]
        rfl
      · rw [sat_eqH hM _ (hf₃ hy hx), Term.interp_eta _ _ _ _ _ (hf₃ hy hx),
          Term.interp_eta _ _ _ _ _ (hf₃ hy hx)]
        simp only [Env.get]
        erw [Env.set_root_eq _ _ rfl, Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl]
        simp only [Option.bind_some]
        erw [Model.stepObj_dia_eq (v := η.world t) η.world y t rfl,
          Model.stepObj_dia_eq (v := η.world t) η.world x t rfl]
        rw [dif_pos hy, dif_pos hx]
        exact congrArg (fun z => some (⟨η.world t, (η.semB η.ρ₀ A).inst 0 (η.world t), z⟩ :
          M.frame.Obj)) e)
    exact ⟨c, (Model.sat_leDia hM (hf₄ c) _ _ (eY c) (eC c)).mp h₁,
      (Model.sat_leDia hM (hf₄ c) _ _ (eX c) (eC c)).mp h₂⟩
  · rintro H ⟨s₁, s₂, hq⟩
    have hy : M.ext y (η.world t) := by
      by_contra hn
      simp only [Env.get] at s₁
      erw [Env.set_root_eq _ _ rfl] at s₁
      simp only [Option.bind_some] at s₁
      erw [Model.stepObj_dia_eq (v := η.world t) η.world y t rfl] at s₁
      rw [dif_neg hn] at s₁
      exact absurd s₁ (by simp)
    have hx : M.ext x (η.world t) := by
      by_contra hn
      simp only [Env.get] at s₂
      erw [Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl] at s₂
      simp only [Option.bind_some] at s₂
      erw [Model.stepObj_dia_eq (v := η.world t) η.world x t rfl] at s₂
      rw [dif_neg hn] at s₂
      exact absurd s₂ (by simp)
    rw [sat_eqH hM _ (hf₃ hy hx), Term.interp_eta _ _ _ _ _ (hf₃ hy hx),
      Term.interp_eta _ _ _ _ _ (hf₃ hy hx)] at hq
    simp only [Env.get] at hq
    erw [Env.set_root_eq _ _ rfl, Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl] at hq
    simp only [Option.bind_some] at hq
    erw [Model.stepObj_dia_eq (v := η.world t) η.world y t rfl,
      Model.stepObj_dia_eq (v := η.world t) η.world x t rfl] at hq
    rw [dif_pos hy, dif_pos hx] at hq
    obtain ⟨c, h₁, h₂⟩ := H hy hx (Frame.Obj.mk_inj (Option.some.inj hq))
    exact ⟨c, (Model.sat_leDia hM (hf₄ c) _ _ (eY c) (eC c)).mpr h₁,
      (Model.sat_leDia hM (hf₄ c) _ _ (eX c) (eC c)).mpr h₂⟩

/-- ⭐**Presence at every successor, its meaning.** -/
theorem Model.sat_boxPres {Γ : Ctx} {η : Env M} {A : Ty} (t : Term σ Γ (.dia A))
    {G : SemTy M.frame.W} {p : M.frame.Pos (η.world Γ.focus) G}
    (hp : Term.interp η t = some ⟨_, .dia G, p⟩) :
    sat η (WFF.boxPres t) ↔ ∀ v, M.frame.R (η.world Γ.focus) v → M.ext p v := by
  rw [Term.interp_dia η t] at hp
  obtain ⟨p', e, ep, -⟩ := Model.diaVal_some hp
  cases e
  simp only [WFF.boxPres, WFF.box, WFF.presDia, sat, and_true]
  exact forall_congr' fun v =>
    ⟨fun h hv => (ep v).mpr ⟨hv, h hv⟩, fun h hv => ((ep v).mp (h hv)).2⟩

/-- ⭐**Presence in a meet, its meaning.** -/
theorem Model.sat_meetDia {Γ : Ctx} {η : Env M} {A B C : Ty} (t : Term σ Γ (.dia A))
    (s : Term σ Γ (.dia B)) (c : Term σ Γ (.dia C)) {G H K : SemTy M.frame.W}
    {p : M.frame.Pos (η.world Γ.focus) G} {q : M.frame.Pos (η.world Γ.focus) H}
    {r : M.frame.Pos (η.world Γ.focus) K}
    (hp : Term.interp η t = some ⟨_, .dia G, p⟩) (hq : Term.interp η s = some ⟨_, .dia H, q⟩)
    (hr : Term.interp η c = some ⟨_, .dia K, r⟩) :
    sat η (WFF.meetDia t s c) ↔ ∀ v, M.ext p v → M.ext q v → M.ext r v := by
  rw [Term.interp_dia η t] at hp
  rw [Term.interp_dia η s] at hq
  rw [Term.interp_dia η c] at hr
  obtain ⟨p', e₁, ep, -⟩ := Model.diaVal_some hp
  cases e₁
  obtain ⟨q', e₂, eq, -⟩ := Model.diaVal_some hq
  cases e₂
  obtain ⟨r', e₃, er, -⟩ := Model.diaVal_some hr
  cases e₃
  simp only [WFF.meetDia, WFF.box, WFF.presDia, sat, and_true]
  constructor
  · intro h v hpv hqv
    have hv := ((ep v).mp hpv).1
    exact (er v).mpr ⟨hv, h v hv ⟨((ep v).mp hpv).2, ((eq v).mp hqv).2⟩⟩
  · intro h v hv h₁
    exact ((er v).mp (h v ((ep v).mpr ⟨hv, h₁.1⟩) ((eq v).mpr ⟨hv, h₁.2⟩))).2

/-- A product term's value's first component is its first component's value. -/
theorem Term.interp_fst {η : Env M} {V : Ctx} {A B : Ty} {p : Term σ V (.prod A B)}
    {w : M.frame.W} {S T : SemTy M.frame.W} {a : M.frame.Dom w S} {b : M.frame.Dom w T}
    (h : Term.interp η p = some ⟨w, .prod S T, ((a, b) : M.frame.Dom w S × M.frame.Dom w T)⟩) :
    Term.interp η (Term.fst p) = some ⟨w, S, a⟩ := by
  cases p with
  | pair p₁ p₂ =>
      simp only [Term.interp] at h
      obtain ⟨o₁, h₁, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨o₂, h₂, h''⟩ := Option.bind_eq_some_iff.mp h'
      obtain ⟨w', S', T', x, y, rfl, rfl, e⟩ := Frame.Obj.pair_some h''
      cases e
      exact h₁

theorem Term.interp_snd {η : Env M} {V : Ctx} {A B : Ty} {p : Term σ V (.prod A B)}
    {w : M.frame.W} {S T : SemTy M.frame.W} {a : M.frame.Dom w S} {b : M.frame.Dom w T}
    (h : Term.interp η p = some ⟨w, .prod S T, ((a, b) : M.frame.Dom w S × M.frame.Dom w T)⟩) :
    Term.interp η (Term.snd p) = some ⟨w, T, b⟩ := by
  cases p with
  | pair p₁ p₂ =>
      simp only [Term.interp] at h
      obtain ⟨o₁, h₁, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨o₂, h₂, h''⟩ := Option.bind_eq_some_iff.mp h'
      obtain ⟨w', S', T', x, y, rfl, rfl, e⟩ := Frame.Obj.pair_some h''
      cases e
      exact h₂

/-- Terms equal up to their contexts have one value. -/
theorem Term.interp_heq_ctx {η : Env M} {V V' : Ctx} (e : V = V') {T : Ty} {t : Term σ V T}
    {t' : Term σ V' T} (h : HEq t t') : Term.interp η t = Term.interp η t' := by
  subst e
  cases h
  rfl

/-- ⭐**A possible pair's projections, their values**: the pair's extent, the components of its
    contents. -/
theorem Model.diaProj_val (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A B : Ty}
    (t : Term σ Γ (.dia (.prod A B))) {G H : SemTy M.frame.W}
    {c : M.frame.Pos (η.world Γ.focus) (.prod G H)}
    (hc : Term.interp η t = some ⟨_, .dia (.prod G H), c⟩) :
    (∃ p : M.frame.Pos (η.world Γ.focus) G, Term.interp η (Term.diaFst t) = some ⟨_, .dia G, p⟩ ∧
      (∀ v, M.ext p v ↔ M.ext c v) ∧ ∀ v hp hc, M.cont p v hp = (M.cont c v hc).1) ∧
    (∃ p : M.frame.Pos (η.world Γ.focus) H, Term.interp η (Term.diaSnd t) = some ⟨_, .dia H, p⟩ ∧
      (∀ v, M.ext p v ↔ M.ext c v) ∧ ∀ v hp hc, M.cont p v hp = (M.cont c v hc).2) := by
  rw [Term.interp_dia η t] at hc
  obtain ⟨c', e, ec, ic⟩ := Model.diaVal_some hc
  have eS : SemTy.dia (η.semB η.ρ₀ (.prod A B)) = .dia (.prod G H) :=
    congrArg (fun o : M.frame.Obj => o.2.1) e.symm
  injection eS with eS
  have eS' : SemTy.prod (η.semB η.ρ₀ A) (η.semB η.ρ₀ B) = .prod G H := eS
  injection eS' with eG eH
  subst eG eH
  obtain rfl := Frame.Obj.mk_inj e
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := Term.interp_some hM (Term.diaFst t) hη
    refine ⟨p, hp, ?_, ?_⟩
    all_goals rw [Term.interp_dia η] at hp
    all_goals obtain ⟨p', e', ep, ip⟩ := Model.diaVal_some hp
    all_goals obtain rfl := Frame.Obj.mk_inj e'
    · intro v
      refine (ep v).trans ?_
      rw [Term.diaFst_held]
      exact (ec v).symm
    · intro v hp' hc'
      have h₁ := ip v hp'
      rw [Term.interp_heq_ctx (Ctx.diaBody_congr (Term.diaFst_held t) _ _) (Term.diaFst_body t),
        Term.interp_fst (ic v hc')] at h₁
      exact (Frame.Obj.mk_inj (Option.some.inj h₁)).symm
  · obtain ⟨p, hp⟩ := Term.interp_some hM (Term.diaSnd t) hη
    refine ⟨p, hp, ?_, ?_⟩
    all_goals rw [Term.interp_dia η] at hp
    all_goals obtain ⟨p', e', ep, ip⟩ := Model.diaVal_some hp
    all_goals obtain rfl := Frame.Obj.mk_inj e'
    · intro v
      refine (ep v).trans ?_
      rw [Term.diaSnd_held]
      exact (ec v).symm
    · intro v hp' hc'
      have h₁ := ip v hp'
      rw [Term.interp_heq_ctx (Ctx.diaBody_congr (Term.diaSnd_held t) _ _) (Term.diaSnd_body t),
        Term.interp_snd (ic v hc')] at h₁
      exact (Frame.Obj.mk_inj (Option.some.inj h₁)).symm

/-- ⭐**Binary pairing's meaning.** -/
theorem Model.sat_pairBin (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A B : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hA : Γ.WfTy (.dia A)) (hB : Γ.WfTy (.dia B)) :
    sat η (WFF.pairBin (σ := σ) Γ ha hA hB) ↔
      M.PairBinAt (η.world Γ.focus) (η.world t) (η.semB η.ρ₀ A) (η.semB η.ρ₀ B) := by
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hneO : (⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ : Root) ≠
      ⟨Γ.focus, .bnd (Γ.bind₂ hA hB).sd⟩ := by
    simp only [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hneN : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind₂ hA hB).sd⟩ := by
    simp only [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hC := Γ.wfTy_diaProd hA hB
  have hS : ∀ o, (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).semTy = η.semTy := fun o =>
    funext fun ρ => funext fun A => Env.semTy_world (η := η.set _ o) (η' := η) rfl ρ A
  have hS₂ : ∀ o o', ((η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).set
      ⟨(Γ.bind (.dia A) hA).focus, .bnd (Γ.bind (.dia A) hA).sd⟩ o').semTy = η.semTy :=
    fun o o' =>
    funext fun ρ => funext fun A => Env.semTy_world (η := (η.set _ o).set _ o') (η' := η) rfl ρ A
  unfold WFF.pairBin Model.PairBinAt
  simp only [sat]
  refine forall_congr' fun x => ?_
  unfold Env.sem
  rw [hS]
  refine forall_congr' fun y => ?_
  rw [hS₂]
  have hf₁ := hη.set (.dia A) hA x
  have hf₂ := fun y' => hf₁.set (Γ := Γ.bind (.dia A) hA) (.dia B) (hB.mono (Γ.le_bind _ hA)) y'
  unfold Env.sem at hf₂
  rw [hS] at hf₂
  replace hf₂ := hf₂ y
  have hf₄ := fun c => hf₂.set (Γ := Γ.bind₂ hA hB) (.dia (.prod A B))
    (hC.mono (Γ.le_bind₂ hA hB)) c
  unfold Env.sem at hf₄
  rw [hS₂] at hf₄
  have eY := fun c => (Term.interp_eta _ _ (Γ.slotO hA) (Γ.ty₃O hA hB hC)
    (hB.mono (Γ.le_bind₃ hA hB hC)) (hf₄ c)).trans (by
      simp only [Env.get]
      erw [Env.set_root_ne _ _ hneO, Env.set_root_eq _ _ rfl])
  have eX := fun c => (Term.interp_eta _ _ Γ.slotN (Γ.ty₃N hA hB hC)
    (hA.mono (Γ.le_bind₃ hA hB hC)) (hf₄ c)).trans (by
      simp only [Env.get]
      erw [Env.set_root_ne _ _ hneN, Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl])
  have eC := fun c => (Term.interp_eta _ _ (Γ.slotC hA hB) (Γ.ty₃C hA hB hC)
    (hC.mono (Γ.le_bind₃ hA hB hC)) (hf₄ c)).trans (by
      simp only [Env.get]
      erw [Env.set_root_eq _ _ rfl])
  have key : ∀ c : M.frame.Pos (η.world Γ.focus) (.prod (η.semB η.ρ₀ A) (η.semB η.ρ₀ B)),
      sat _ (WFF.meetDia (Term.eta _ Γ.slotN (Γ.ty₃N hA hB hC)
        (hA.mono (Γ.le_bind₃ hA hB hC)))
      (Term.eta _ (Γ.slotO hA) (Γ.ty₃O hA hB hC) (hB.mono (Γ.le_bind₃ hA hB hC)))
      (Term.eta (σ := σ) _ (Γ.slotC hA hB) (Γ.ty₃C hA hB hC) (hC.mono (Γ.le_bind₃ hA hB hC)))) ∧
      sat _ (WFF.leDia (Term.diaFst (Term.eta _ (Γ.slotC hA hB) (Γ.ty₃C hA hB hC)
        (hC.mono (Γ.le_bind₃ hA hB hC))))
        (Term.eta _ Γ.slotN (Γ.ty₃N hA hB hC) (hA.mono (Γ.le_bind₃ hA hB hC)))) ∧
      sat _ (WFF.leDia (Term.diaSnd (Term.eta _ (Γ.slotC hA hB) (Γ.ty₃C hA hB hC)
        (hC.mono (Γ.le_bind₃ hA hB hC))))
        (Term.eta _ (Γ.slotO hA) (Γ.ty₃O hA hB hC) (hB.mono (Γ.le_bind₃ hA hB hC)))) ↔
      (∀ u, M.ext x u → M.ext y u → M.ext c u) ∧
      (∀ u hc, ∃ hx, M.cont x u hx = (M.cont c u hc).1) ∧
      (∀ u hc, ∃ hy, M.cont y u hy = (M.cont c u hc).2) := fun c => by
    obtain ⟨⟨p₁, hp₁, E₁, C₁⟩, ⟨p₂, hp₂, E₂, C₂⟩⟩ := Model.diaProj_val hM (hf₄ c) _ (eC c)
    rw [Model.sat_meetDia _ _ _ (eX c) (eY c) (eC c),
      Model.sat_leDia hM (hf₄ c) _ _ hp₁ (eX c), Model.sat_leDia hM (hf₄ c) _ _ hp₂ (eY c)]
    unfold Model.DiaLe
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · constructor
      · intro h u hc
        obtain ⟨hx, e⟩ := h u ((E₁ u).mpr hc)
        exact ⟨hx, e.trans (C₁ u _ hc)⟩
      · intro h u hp
        obtain ⟨hx, e⟩ := h u ((E₁ u).mp hp)
        exact ⟨hx, e.trans (C₁ u hp _).symm⟩
    · constructor
      · intro h u hc
        obtain ⟨hy, e⟩ := h u ((E₂ u).mpr hc)
        exact ⟨hy, e.trans (C₂ u _ hc)⟩
      · intro h u hp
        obtain ⟨hy, e⟩ := h u ((E₂ u).mp hp)
        exact ⟨hy, e.trans (C₂ u hp _).symm⟩
  constructor
  · intro h hy hx
    obtain ⟨c, hc⟩ := h (by
      refine ⟨?_, ?_, trivial⟩
      · simp only [Env.get]
        erw [Env.set_root_eq _ _ rfl]
        simp only [Option.bind_some]
        erw [Model.stepObj_dia_eq (v := η.world t) η.world y t rfl]
        rw [dif_pos hy]
        rfl
      · simp only [Env.get]
        erw [Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl]
        simp only [Option.bind_some]
        erw [Model.stepObj_dia_eq (v := η.world t) η.world x t rfl]
        rw [dif_pos hx]
        rfl)
    exact ⟨c, (key c).mp hc⟩
  · rintro H ⟨s₁, s₂, -⟩
    have hy : M.ext y (η.world t) := by
      by_contra hn
      simp only [Env.get] at s₁
      erw [Env.set_root_eq _ _ rfl] at s₁
      simp only [Option.bind_some] at s₁
      erw [Model.stepObj_dia_eq (v := η.world t) η.world y t rfl] at s₁
      rw [dif_neg hn] at s₁
      exact absurd s₁ (by simp)
    have hx : M.ext x (η.world t) := by
      by_contra hn
      simp only [Env.get] at s₂
      erw [Env.set_root_ne _ _ hne, Env.set_root_eq _ _ rfl] at s₂
      simp only [Option.bind_some] at s₂
      erw [Model.stepObj_dia_eq (v := η.world t) η.world x t rfl] at s₂
      rw [dif_neg hn] at s₂
      exact absurd s₂ (by simp)
    obtain ⟨c, hc⟩ := H hy hx
    exact ⟨c, (key c).mpr hc⟩

/-- ⭐**Nullary pairing's meaning.** -/
theorem Model.sat_pairNull {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) :
    sat η (WFF.pairNull (σ := σ) Γ) ↔
      ∃ e : M.frame.Pos (η.world Γ.focus) .unit,
        ∀ u, M.frame.R (η.world Γ.focus) u → M.ext e u := by
  unfold WFF.pairNull
  simp only [sat]
  refine exists_congr fun x => ?_
  have hf := hη.set (.dia .unit) Γ.wfTy_diaUnit x
  exact Model.sat_boxPres _ ((Term.interp_eta _ _ _ _ _ hf).trans (by
    simp only [Env.get]
    erw [Env.set_root_eq _ _ rfl]
    rfl))

/-- ⭐**The pairing law's meaning.** -/
theorem Model.sat_pairDia (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A B : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hA : Γ.WfTy (.dia A)) (hB : Γ.WfTy (.dia B)) :
    sat η (WFF.pairDia (σ := σ) Γ ha hA hB) ↔
      M.PairAt (η.world Γ.focus) (η.world t) (η.semB η.ρ₀ A) (η.semB η.ρ₀ B) := by
  unfold WFF.pairDia Model.PairAt
  simp only [sat]
  rw [Model.sat_pairBin hM hη ha hA hB, Model.sat_pairNull hη]

open Classical in
/-- ⭐**`n` extends `p`'s meaning**: wherever `p` is present, its content is `n`'s value. -/
theorem Model.sat_extLe (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
    (hA : Γ.WfTy (.dia A)) (x : M.frame.Pos (η.world Γ.focus) (η.semB η.ρ₀ A))
    (n : M.frame.Nec (η.world Γ.focus) (η.semB η.ρ₀ (.at (.bnd 0) A))) :
    sat ((η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨η.world Γ.focus, η.sem (.dia A), x⟩).set
        ⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ ⟨η.world Γ.focus, η.sem A.boxT, n⟩)
        (WFF.extLe (σ := σ) Γ hA) ↔
      ∀ u (hu : M.frame.R (η.world Γ.focus) u) (hx : M.ext x u), M.ev n u hu = M.cont x u hx := by
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  set η₂ := (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨η.world Γ.focus, η.sem (.dia A), x⟩).set
    ⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ ⟨η.world Γ.focus, η.sem A.boxT, n⟩ with hη₂
  have hf₁ := hη.set (.dia A) hA x
  have hf₂ : η₂.Fits (Γ.extCtx hA).tree :=
    hf₁.set (Γ := Γ.bind (.dia A) hA) A.boxT ((Γ.wfTy_boxT hA).mono (Γ.le_bind _ hA)) n
  unfold WFF.extLe
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  have hf₃ : (η₂.push ((Γ.extCtx hA).newAt (Γ.extCtx hA).focus) v).Fits
      (WFF.boxCtx (Γ.extCtx hA)).tree :=
    hf₂.push (Γ.extCtx hA).good (Γ.extCtx hA).here hv
  have gN : (η₂.push ((Γ.extCtx hA).newAt (Γ.extCtx hA).focus) v).root ⟨Γ.focus, .bnd Γ.sd⟩ =
      some ⟨η.world Γ.focus, η.sem (.dia A), x⟩ :=
    (if_neg ((Γ.extCtx hA).ne_newAt (Γ.extCtx hA).here Γ.focus)).trans
      ((if_neg hne).trans (if_pos rfl))
  have gO : (η₂.push ((Γ.extCtx hA).newAt (Γ.extCtx hA).focus) v).root
      ⟨Γ.focus, .bnd (Γ.bind (.dia A) hA).sd⟩ = some ⟨η.world Γ.focus, η.sem A.boxT, n⟩ :=
    (if_neg ((Γ.extCtx hA).ne_newAt (Γ.extCtx hA).here Γ.focus)).trans (if_pos rfl)
  have gP : (η₂.push ((Γ.extCtx hA).newAt (Γ.extCtx hA).focus) v).get ((Γ.extCtx hA).cont Γ.slotN) =
      if h : M.ext x v then
        some (⟨v, (η.semB η.ρ₀ A).inst 0 v, M.cont x v h⟩ : M.frame.Obj) else none := by
    simp only [Env.get, gN, Option.bind_some]
    exact M.stepObj_dia_eq (v := v)
      (η₂.push ((Γ.extCtx hA).newAt (Γ.extCtx hA).focus) v).world x _ (if_pos rfl)
  have gV : (η₂.push ((Γ.extCtx hA).newAt (Γ.extCtx hA).focus) v).get (Γ.extVal hA) =
      some (⟨v, (η.semB η.ρ₀ A).inst 0 v, M.ev n v hv⟩ : M.frame.Obj) := by
    have e₁ : M.stepObj (η₂.push ((Γ.extCtx hA).newAt (Γ.extCtx hA).focus) v).world
        ⟨η.world Γ.focus, η.sem A.boxT, n⟩ (.app ((Γ.extCtx hA).newAt Γ.focus)) =
        some ⟨η.world Γ.focus, (η.semB η.ρ₀ (.at (.bnd 0) A)).inst 0 v, M.ev n v hv⟩ :=
      M.stepObj_app_eq _ n _ v (if_pos rfl) hv
    simp only [Env.get, gO, Option.bind_some, e₁]
    rfl
  change ((_ ∧ True) → _ ∧ _) ↔ _
  by_cases hx : M.ext x v
  · have hs : ((η₂.push ((Γ.extCtx hA).newAt (Γ.extCtx hA).focus) v).get
        ((Γ.extCtx hA).cont Γ.slotN)).isSome := by rw [gP, dif_pos hx]; rfl
    have hf₄ := hf₃.openW hs
    rw [sat_eqH hM _ hf₄, Term.interp_eta _ _ _ _ _ hf₄, Term.interp_eta _ _ _ _ _ hf₄, gP,
      dif_pos hx, gV]
    constructor
    · intro h _
      exact (Frame.Obj.mk_inj (Option.some.inj (h ⟨rfl, trivial⟩).2)).symm
    · intro h _
      refine ⟨rfl, ?_⟩
      rw [h hx]
  · constructor
    · intro _ h
      exact absurd h hx
    · intro _ h
      exfalso
      have h₁ := h.1
      rw [gP, dif_neg hx] at h₁
      exact absurd h₁ (by simp)

open Classical in
/-- ⭐**The extension law's meaning.** -/
theorem Model.sat_extDia (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hA : Γ.WfTy (.dia A)) :
    sat η (WFF.extDia (σ := σ) Γ ha hA) ↔
      M.ExtAt (η.world Γ.focus) (η.world t) (η.semB η.ρ₀ A) := by
  have hS : ∀ o, (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).semTy = η.semTy := fun o =>
    funext fun ρ => funext fun A => Env.semTy_world (η := η.set _ o) (η' := η) rfl ρ A
  unfold WFF.extDia Model.ExtAt
  simp only [sat]
  refine forall_congr' fun x => ?_
  unfold Env.sem
  rw [hS]
  refine imp_congr ?_ (exists_congr fun n => Model.sat_extLe hM hη hA x n)
  simp only [Env.get]
  erw [Env.set_root_eq _ _ rfl]
  simp only [Option.bind_some]
  erw [Model.stepObj_dia_eq (v := η.world t) η.world x t rfl]
  by_cases hx : M.ext x (η.world t)
  · rw [dif_pos hx]
    simp [hx]
  · rw [dif_neg hx]
    simp [hx]

/-- A possible object in a family equal to another, with a content, is one there. -/
theorem Model.pos_transfer {w v : M.frame.W} {G₁ G₂ : SemTy M.frame.W}
    (eG : G₁ = G₂) (p : M.frame.Pos w G₁) (x : M.frame.Dom v (G₂.inst 0 v)) (hp : M.ext p v)
    (hx : HEq (M.cont p v hp) x) :
    ∃ p' : M.frame.Pos w G₂, ∃ h : M.ext p' v, M.cont p' v h = x := by
  subst eG
  exact ⟨p, hp, eq_of_heq hx⟩

/-- ⭐**A satisfied dia onto axiom gives the possible objects** (the converse of its
    soundness). -/
theorem Model.dia_of_sat (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (.at (.free t) (A.inst 0 t)))
    (hA : Γ.WfTy (.dia A)) (h : sat η (WFF.ontoDia (σ := σ) Γ ha hT hA))
    (x : M.frame.Dom (η.world t) ((η.semB η.ρ₀ A).inst 0 (η.world t))) :
    ∃ p : M.frame.Pos (η.world Γ.focus) (η.semB η.ρ₀ A),
      ∃ h : M.ext p (η.world t), M.cont p (η.world t) h = x := by
  have ex : η.sem (A.inst 0 t) =
      (η.semB η.ρ₀ A).inst 0 (η.world t) := η.sem_inst_semB A t
  let x₀ : M.frame.Dom (η.world Γ.focus) (η.sem (.at (.free t) (A.inst 0 t))) :=
    (cast (congrArg _ ex.symm) x : M.frame.Dom (η.world t) (η.sem (A.inst 0 t)))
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
  · erw [M.stepObj_dia (G := η₁.semB η₁.ρ₀ A) _ p₀ t hp] at hy
    refine Model.pos_transfer (G₁ := η₁.semB η₁.ρ₀ A)
      (G₂ := η.semB η.ρ₀ A)
      rfl p₀ x hp ?_
    exact (Frame.Obj.heq_of_eq (Option.some.inj hy)).trans (cast_heq _ x)
  · erw [M.stepObj_dia_neg (G := η₁.semB η₁.ρ₀ A) _ p₀ t hp]
      at hs
    exact absurd hs (by simp)

/-- Possible objects with contents carry along equal worlds and families. -/
theorem Model.dia_transfer {w₁ w₂ v₁ v₂ : M.frame.W} {G₁ G₂ : SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eG : G₁ = G₂)
    (P : ∀ x : M.frame.Dom v₁ (G₁.inst 0 v₁),
      ∃ p : M.frame.Pos w₁ G₁, ∃ h : M.ext p v₁, M.cont p v₁ h = x) :
    ∀ x : M.frame.Dom v₂ (G₂.inst 0 v₂), ∃ p : M.frame.Pos w₂ G₂, ∃ h : M.ext p v₂,
      M.cont p v₂ h = x := by
  subst ew ev eG
  exact P

/-- Injectivity at a successor carries along equal worlds and families. -/
theorem Model.injB_transfer {w₁ w₂ v₁ v₂ : M.frame.W} {G₁ G₂ : SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eG : G₁ = G₂) (h₁ : M.frame.R w₁ v₁)
    (h₂ : M.frame.R w₂ v₂)
    (P : ∀ x y : M.frame.Nec w₁ G₁, M.ev y v₁ h₁ = M.ev x v₁ h₁ → y = x) :
    ∀ x y : M.frame.Nec w₂ G₂, M.ev y v₂ h₂ = M.ev x v₂ h₂ → y = x := by
  subst ew ev eG
  exact P

/-- Dia injectivity at a world carries along equal worlds and families. -/
theorem Model.injD_transfer {w₁ w₂ v₁ v₂ : M.frame.W} {G₁ G₂ : SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eG : G₁ = G₂)
    (P : ∀ x y : M.frame.Pos w₁ G₁, ∀ (hy : M.ext y v₁) (hx : M.ext x v₁),
      M.cont y v₁ hy = M.cont x v₁ hx → y = x) :
    ∀ x y : M.frame.Pos w₂ G₂, ∀ (hy : M.ext y v₂) (hx : M.ext x v₂),
      M.cont y v₂ hy = M.cont x v₂ hx → y = x := by
  subst ew ev eG
  exact P

/-- Gluing carries along equal worlds and families. -/
theorem Model.glue_transfer {w₁ w₂ v₁ v₂ : M.frame.W} {G₁ G₂ : SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eG : G₁ = G₂) (P : M.GlueAt w₁ v₁ G₁) :
    M.GlueAt w₂ v₂ G₂ := by
  subst ew ev eG
  exact P

theorem Model.ext_transfer {w₁ w₂ v₁ v₂ : M.frame.W} {G₁ G₂ : SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eG : G₁ = G₂) (P : M.ExtAt w₁ v₁ G₁) :
    M.ExtAt w₂ v₂ G₂ := by
  subst ew ev eG
  exact P

theorem Model.pair_transfer {w₁ w₂ v₁ v₂ : M.frame.W} {G₁ G₂ H₁ H₂ : SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eG : G₁ = G₂) (eH : H₁ = H₂) (P : M.PairAt w₁ v₁ G₁ H₁) :
    M.PairAt w₂ v₂ G₂ H₂ := by
  subst ew ev eG eH
  exact P

/-- Preimages carry along equal worlds and families. -/
theorem Model.box_transfer {w₁ w₂ v₁ v₂ : M.frame.W} {G₁ G₂ : SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eG : G₁ = G₂)
    (P : ∀ x : M.frame.Dom w₁ (G₁.inst 0 v₁), ∃ y : M.frame.Nec w₁ G₁, ∀ h, M.ev y v₁ h = x) :
    ∀ x : M.frame.Dom w₂ (G₂.inst 0 v₂), ∃ y : M.frame.Nec w₂ G₂, ∀ h, M.ev y v₂ h = x := by
  subst ew ev eG
  exact P

/-- ⭐**Strong D's meaning**: some `◇𝟙` object at the focus has a nonempty extent. -/
theorem Model.sat_dStrong {Γ : Ctx} (η : Env M) :
    sat η (WFF.dStrong (σ := σ) Γ) ↔
      ∃ p : M.frame.Pos (η.world Γ.focus) .unit, ∃ v, M.ext p v := by
  have hne : Γ.focus ≠ (Γ.bind _ Γ.wfTy_diaUnit).newAt Γ.focus :=
    (Γ.bind _ Γ.wfTy_diaUnit).ne_newAt (Γ.bind _ Γ.wfTy_diaUnit).here Γ.focus
  have key : ∀ (x : M.frame.Pos (η.world Γ.focus) .unit) (v : M.frame.W),
      (((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (.dia .unit), x⟩).push
        ((Γ.bind _ Γ.wfTy_diaUnit).newAt Γ.focus) v).get
        ((Γ.bind _ Γ.wfTy_diaUnit).cont (.root ⟨Γ.focus, .bnd Γ.sd⟩))).isSome ↔ M.ext x v := by
    intro x v
    have hr : ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (.dia .unit), x⟩).push
        ((Γ.bind _ Γ.wfTy_diaUnit).newAt Γ.focus) v).root ⟨Γ.focus, .bnd Γ.sd⟩ =
        some ⟨η.world Γ.focus, .dia .unit, x⟩ :=
      (if_neg hne).trans (if_pos rfl)
    have hw : ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (.dia .unit), x⟩).push
        ((Γ.bind _ Γ.wfTy_diaUnit).newAt Γ.focus) v).world
        ((Γ.bind _ Γ.wfTy_diaUnit).newAt Γ.focus) = v := if_pos rfl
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
    exact hx fun v _ hs => hc ⟨v, (key x v).mp hs.1⟩
  · rintro ⟨p, v, hv⟩
    exact ⟨p, fun hall => hall v (M.ext_R p hv) ⟨(key p v).mpr hv, trivial⟩⟩

/-- Objects of one world, equal types and heterogeneously equal values are equal. -/
theorem Frame.Obj.mk_heq {F : Frame.{u} σ} {w : F.W} {S S' : SemTy F.W} {a : F.Dom w S}
    {b : F.Dom w S'} (hS : S = S') (h : HEq a b) : (⟨w, S, a⟩ : F.Obj) = ⟨w, S', b⟩ := by
  subst hS
  cases h
  rfl

/-- ⭐**The forward `□A` lift condition in an environment's terms.** -/
theorem Model.Laws.liftB_env (hO : M.Laws) (hs : ModalSys.onto .box .comp = true) {Γ : Ctx}
    {η : Env M} (hη : η.Fits Γ.tree) {A : Ty} {t : Pos} (hl : Γ.tree.LiftK .comp Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) A.boxT)) (hB : Γ.WfTy A.boxT)
    (x : M.frame.Nec (η.world t) (η.semB η.ρ₀ (.at (.bnd 0) A))) :
    ∃ n : M.frame.Nec (η.world Γ.focus) (η.semB η.ρ₀ (.at (.bnd 0) A)),
      ∀ u (hv : M.frame.R (η.world t) u) (hw : M.frame.R (η.world Γ.focus) u),
        M.ev n u hw = M.ev x u hv :=
  hO.liftB hs Γ A (η.wsem η.ρ₀) hη.arrowW hl hT hB x

/-- Lift preimages carry along equal worlds and families. -/
theorem Model.liftB_transfer {w₁ w₂ v₁ v₂ : M.frame.W} {F₁ F₂ : SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eF : F₁ = F₂)
    (P : ∀ x : M.frame.Nec v₁ (.atB 0 F₁),
      ∃ n : M.frame.Nec w₁ (.atB 0 F₁), ∀ u (hv : M.frame.R v₁ u)
        (hw : M.frame.R w₁ u), M.ev n u hw = M.ev x u hv) :
    ∀ x : M.frame.Nec v₂ (.atB 0 F₂),
      ∃ n : M.frame.Nec w₂ (.atB 0 F₂), ∀ u (hv : M.frame.R v₂ u)
        (hw : M.frame.R w₂ u), M.ev n u hw = M.ev x u hv := by
  subst ew ev eF
  exact P

/-- ⭐**The forward `□A` lift law's meaning**: every `□A` object at `t` is the lift of one at
    the focus. -/
theorem Model.sat_ontoLiftB (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {k : Kind}
    {A : Ty} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) A.boxT)) (hB : Γ.WfTy A.boxT) :
    sat η (WFF.ontoLiftB (σ := σ) Γ hl hT hB) ↔
      ∀ x : M.frame.Nec (η.world t) (η.semB η.ρ₀ (.at (.bnd 0) A)),
        ∃ n : M.frame.Nec (η.world Γ.focus) (η.semB η.ρ₀ (.at (.bnd 0) A)),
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
    (Γ.bind₂ hT hB).ne_newAt (Γ.bind₂ hT hB).here t
  have hnt : t ≠ (Γ.bind₂ hT hB).newAt t :=
    (Γ.bind₂ hT hB).ne_newAt (Γ.liftK_bind₂ hl hT hB).has t
  unfold WFF.ontoLiftB
  simp only [sat]
  -- the two terms' objects at a successor `u` of `t`, for `n` and `o`
  have gets : ∀ (x : M.frame.Nec (η.world t) (η.semB η.ρ₀ (.at (.bnd 0) A)))
      (o : M.frame.Dom (η.world Γ.focus)
        ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
          ⟨η.world Γ.focus, η.sem (.at (.free t) A.boxT), x⟩).sem
          A.boxT)) (u : M.frame.W) (hv : M.frame.R (η.world t) u),
      let η₃ := ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (.at (.free t) A.boxT), x⟩).set
          ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ ⟨_, _, o⟩).push ((Γ.bind₂ hT hB).newAt t) u
      η₃.get (.step (.step (Γ.slotO hT) (.app ((Γ.bind₂ hT hB).newAt t)))
          (.at ((Γ.bind₂ hT hB).newAt t))) =
        some ⟨u, _, M.ev (G := (η.set ⟨Γ.focus, .bnd Γ.sd⟩
          ⟨η.world Γ.focus, η.sem (.at (.free t) A.boxT), x⟩).semB (η.set ⟨Γ.focus, .bnd Γ.sd⟩
          ⟨η.world Γ.focus, η.sem (.at (.free t) A.boxT), x⟩).ρ₀ (.at (.bnd 0) A)) o u
          (hK.succ hv)⟩ ∧
      η₃.get (.step (.step (.step Γ.slotN (.at t))
          (.app ((Γ.bind₂ hT hB).newAt t))) (.at ((Γ.bind₂ hT hB).newAt t))) =
        some ⟨u, _, M.ev x u hv⟩ := by
    intro x o u hv η₃
    have gO : η₃.root ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ = some ⟨_, _, o⟩ :=
      (if_neg hnf).trans (if_pos rfl)
    have gN : η₃.root ⟨Γ.focus, .bnd Γ.sd⟩ =
        some ⟨η.world Γ.focus, η.sem (.at (.free t) A.boxT), x⟩ :=
      (if_neg hnf).trans ((if_neg hne).trans (if_pos rfl))
    have gw : η₃.world ((Γ.bind₂ hT hB).newAt t) = u := if_pos rfl
    simp only [Env.get, gO, gN, Option.bind_some]
    refine ⟨?_, ?_⟩
    · erw [Model.stepObj_app_eq _ _ o _ _ gw (hK.succ hv), Option.bind_some]
      rfl
    · rw [show ∀ r, M.stepObj η₃.world
          ⟨η.world Γ.focus, η.sem (.at (.free t) A.boxT), x⟩ (.at r) =
          some ⟨η.world t, .nu (η.semB η.ρ₀ (.at (.bnd 0) A)), x⟩
          from fun r => rfl, Option.bind_some, Model.stepObj_app_eq _ _ x _ _ gw hv,
        Option.bind_some]
      rfl
  constructor
  · intro h x
    obtain ⟨o, ho⟩ := h x
    refine ⟨o, fun u hv hw => eq_of_heq ?_⟩
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) A.boxT (hB.mono (Γ.le_bind _ hT)) o
    have hf₃ := hf₂.push (Γ.bind₂ hT hB).good (Γ.liftK_bind₂ hl hT hB).has hv
    have h₁ := ho u hv
    rw [sat_eqH hM _ hf₃, Term.interp_eta _ _ _ _ _ hf₃, Term.interp_eta _ _ _ _ _ hf₃] at h₁
    obtain ⟨g₁, g₂⟩ := gets x o u hv
    exact Frame.Obj.heq_of_eq (Option.some.inj (g₁.symm.trans (h₁.trans g₂)))
  · intro h x
    obtain ⟨n, hn⟩ := h x
    refine ⟨n, fun u hv => ?_⟩
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) A.boxT (hB.mono (Γ.le_bind _ hT))
      (n)
    have hf₃ := hf₂.push (Γ.bind₂ hT hB).good (Γ.liftK_bind₂ hl hT hB).has hv
    rw [sat_eqH hM _ hf₃, Term.interp_eta _ _ _ _ _ hf₃, Term.interp_eta _ _ _ _ _ hf₃]
    obtain ⟨g₁, g₂⟩ := gets x (n) u hv
    refine g₁.trans (Eq.trans ?_ g₂.symm)
    exact congrArg some (Frame.Obj.mk_heq rfl
      (heq_of_eq (hn u hv _)))

/-- `◇A` lift preimages carry along equal worlds and families. -/
theorem Model.liftD_transfer' {w₁ w₂ v₁ v₂ : M.frame.W} {G₁ G₂ : SemTy M.frame.W}
    (ew : w₁ = w₂) (ev : v₁ = v₂) (eG : G₁ = G₂)
    (P : ∀ x : M.frame.Pos v₁ G₁, ∃ p : M.frame.Pos w₁ G₁, ∀ u, M.frame.R v₁ u →
      (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx) :
    ∀ x : M.frame.Pos v₂ G₂, ∃ p : M.frame.Pos w₂ G₂, ∀ u, M.frame.R v₂ u →
      (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx := by
  subst ew ev eG
  exact P

/-- ⭐**The forward `◇A` lift condition in an environment's terms.** -/
theorem Model.Laws.liftD_env (hO : M.Laws) (hs : ModalSys.onto .dia .comp = true) {Γ : Ctx}
    {η : Env M} (hη : η.Fits Γ.tree) {A : Ty} {t : Pos} (hl : Γ.tree.LiftK .comp Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) (.dia A))) (hA : Γ.WfTy (.dia A))
    (x : M.frame.Pos (η.world t) (η.semB η.ρ₀ A)) :
    ∃ p : M.frame.Pos (η.world Γ.focus) (η.semB η.ρ₀ A),
      ∀ u, M.frame.R (η.world t) u →
        (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx :=
  hO.liftD hs Γ A (η.wsem η.ρ₀) hη.arrowW hl hT hA x

open Classical in
/-- ⭐**The forward `◇A` lift law's meaning**: every `◇A` object at `t` is the lift of one at
    the focus. -/
theorem Model.sat_ontoLiftD (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {k : Kind}
    {A : Ty} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) (.dia A))) (hA : Γ.WfTy (.dia A)) :
    sat η (WFF.ontoLiftD (σ := σ) Γ hl hT hA) ↔
      ∀ x : M.frame.Pos (η.world t) (η.semB η.ρ₀ A),
        ∃ p : M.frame.Pos (η.world Γ.focus) (η.semB η.ρ₀ A),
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
    (Γ.bind₂ hT hA).ne_newAt (Γ.bind₂ hT hA).here t
  -- the two contents' objects at a successor `u` of `t`, for `n` and `o`
  have gets : ∀ (x : M.frame.Pos (η.world t) (η.semB η.ρ₀ A))
      (o : M.frame.Dom (η.world Γ.focus)
        ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
          ⟨η.world Γ.focus, η.sem (.at (.free t) (.dia A)), x⟩).sem
          (.dia A))) (u : M.frame.W),
      let η₃ := ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (.at (.free t) (.dia A)), x⟩).set
          ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ ⟨_, _, o⟩).push ((Γ.bind₂ hT hA).newAt t) u
      ((η₃.get (Γ.liftDO hT ((Γ.bind₂ hT hA).newAt t))).isSome ↔ M.ext o u) ∧
      ((η₃.get (Γ.liftDN t ((Γ.bind₂ hT hA).newAt t))).isSome ↔ M.ext x u) ∧
      (∀ h, η₃.get (Γ.liftDO hT ((Γ.bind₂ hT hA).newAt t)) =
        some ⟨u, _, M.cont o u h⟩) ∧
      (∀ h, η₃.get (Γ.liftDN t ((Γ.bind₂ hT hA).newAt t)) =
        some ⟨u, _, M.cont x u h⟩) := by
    intro x o u η₃
    have gO : η₃.root ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ = some ⟨_, _, o⟩ :=
      (if_neg hnf).trans (if_pos rfl)
    have gN : η₃.root ⟨Γ.focus, .bnd Γ.sd⟩ =
        some ⟨η.world Γ.focus, η.sem (.at (.free t) (.dia A)), x⟩ :=
      (if_neg hnf).trans ((if_neg hne).trans (if_pos rfl))
    have gw : η₃.world ((Γ.bind₂ hT hA).newAt t) = u := if_pos rfl
    have d₁ := Model.stepObj_dia_eq _ o _ gw
    have d₂ := Model.stepObj_dia_eq _ x _ gw
    simp only [Env.get, gO, gN, Option.bind_some]
    rw [show ∀ r, M.stepObj η₃.world
        ⟨η.world Γ.focus, η.sem (.at (.free t) (.dia A)), x⟩ (.at r) =
        some ⟨η.world t, .dia (η.semB η.ρ₀ A), x⟩
        from fun r => rfl, Option.bind_some]
    erw [d₁, d₂]
    refine ⟨?_, ?_, fun h => dif_pos h, fun h => dif_pos h⟩
    · by_cases h : M.ext o u <;> simp [h]
    · by_cases h : M.ext x u <;> simp [h]
  unfold WFF.ontoLiftD
  simp only [sat]
  constructor
  · intro h x
    obtain ⟨o, ho⟩ := h x
    refine ⟨o, fun u hv => ?_⟩
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) (.dia A) (hA.mono (Γ.le_bind _ hT)) o
    have hf₃ := hf₂.push (Γ.bind₂ hT hA).good (Γ.liftK_bind₂ hl hT hA).has hv
    obtain ⟨i₁, i₂, v₁, v₂⟩ := gets x o u
    refine ⟨⟨fun hp => i₂.mp (ho u hv (.inl ⟨i₁.mpr hp, trivial⟩)).2.1,
      fun hx => i₁.mp (ho u hv (.inr ⟨i₂.mpr hx, trivial⟩)).1⟩, fun hp hx => ?_⟩
    obtain ⟨hs₁, hs₂, hsat⟩ := ho u hv (.inl ⟨i₁.mpr hp, trivial⟩)
    have hf₄ := (hf₃.openW hs₁).openW hs₂
    rw [sat_eqH hM _ hf₄, Term.interp_eta _ _ _ _ _ hf₄, Term.interp_eta _ _ _ _ _ hf₄] at hsat
    exact eq_of_heq (Frame.Obj.heq_of_eq
      (Option.some.inj ((v₁ hp).symm.trans (hsat.trans (v₂ hx)))))
  · intro h x
    obtain ⟨p, hp⟩ := h x
    refine ⟨p, fun u hv hor => ?_⟩
    obtain ⟨i₁, i₂, v₁, v₂⟩ :=
      gets x (p) u
    have hiff := (hp u hv).1
    have ho' := hor.elim (fun a => i₁.mp a.1) (fun b => hiff.mpr (i₂.mp b.1))
    have hx' := hiff.mp ho'
    have hs₁ := i₁.mpr ho'
    have hs₂ := i₂.mpr hx'
    refine ⟨hs₁, hs₂, ?_⟩
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) (.dia A) (hA.mono (Γ.le_bind _ hT))
      (p)
    have hf₃ := hf₂.push (Γ.bind₂ hT hA).good (Γ.liftK_bind₂ hl hT hA).has hv
    have hf₄ := (hf₃.openW hs₁).openW hs₂
    rw [sat_eqH hM _ hf₄, Term.interp_eta _ _ _ _ _ hf₄, Term.interp_eta _ _ _ _ _ hf₄]
    refine (v₁ ho').trans (Eq.trans ?_ (v₂ hx').symm)
    exact congrArg some (Frame.Obj.mk_heq rfl
      (heq_of_eq ((hp u hv).2 _ hx')))

/-- ⭐**The backward `□A` lift condition in an environment's terms.** -/
theorem Model.Laws.liftBE_env (hO : M.Laws) (hs : ModalSys.onto .box .eucl = true)
    {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty} {s : Pos}
    (hl : Γ.tree.LiftK .eucl s Γ.focus) (hT : Γ.WfTy A.boxT)
    (hU : Γ.WfTy (.at (.free s) A.boxT))
    (x : M.frame.Nec (η.world Γ.focus) (η.semB η.ρ₀ (.at (.bnd 0) A))) :
    ∃ n : M.frame.Nec (η.world s) (η.semB η.ρ₀ (.at (.bnd 0) A)),
      ∀ u (hv : M.frame.R (η.world Γ.focus) u) (hw : M.frame.R (η.world s) u),
        M.ev n u hw = M.ev x u hv :=
  hO.liftBE hs Γ A (η.wsem η.ρ₀) hη.arrowW hl hT hU x

/-- ⭐**The backward `◇A` lift condition in an environment's terms.** -/
theorem Model.Laws.liftDE_env (hO : M.Laws) (hs : ModalSys.onto .dia .eucl = true)
    {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty} {s : Pos}
    (hl : Γ.tree.LiftK .eucl s Γ.focus) (hT : Γ.WfTy (.dia A))
    (hU : Γ.WfTy (.at (.free s) (.dia A)))
    (x : M.frame.Pos (η.world Γ.focus) (η.semB η.ρ₀ A)) :
    ∃ p : M.frame.Pos (η.world s) (η.semB η.ρ₀ A),
      ∀ u, M.frame.R (η.world Γ.focus) u →
        (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx :=
  hO.liftDE hs Γ A (η.wsem η.ρ₀) hη.arrowW hl hT hU x

/-- ⭐**The backward `□A` lift law's meaning**: every `□A` object at the focus is the lift of one
    at `s`. -/
theorem Model.sat_ontoLiftBE (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree)
    {k : Kind} {A : Ty} {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus) (hT : Γ.WfTy A.boxT)
    (hU : Γ.WfTy (.at (.free s) A.boxT)) :
    sat η (WFF.ontoLiftBE (σ := σ) Γ hl hT hU) ↔
      ∀ x : M.frame.Nec (η.world Γ.focus) (η.semB η.ρ₀ (.at (.bnd 0) A)),
        ∃ n : M.frame.Nec (η.world s) (η.semB η.ρ₀ (.at (.bnd 0) A)),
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
    (Γ.bind₂ hT hU).ne_newAt (Γ.bind₂ hT hU).here Γ.focus
  have gets : ∀ (x : M.frame.Nec (η.world Γ.focus)
        (η.semB η.ρ₀ (.at (.bnd 0) A)))
      (o : M.frame.Dom (η.world Γ.focus)
        ((η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨η.world Γ.focus, η.sem A.boxT, x⟩).sem
          (.at (.free s) A.boxT))) (u : M.frame.W)
      (hv : M.frame.R (η.world Γ.focus) u),
      let η₃ := ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem A.boxT, x⟩).set
          ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ ⟨_, _, o⟩).push ((Γ.bind₂ hT hU).newAt Γ.focus) u
      η₃.get (.step (.step (.step (Γ.slotO hT) (.at s))
          (.app ((Γ.bind₂ hT hU).newAt Γ.focus)))
          (.at ((Γ.bind₂ hT hU).newAt Γ.focus))) =
        some ⟨u, _, M.ev (G := (η.set ⟨Γ.focus, .bnd Γ.sd⟩
          ⟨η.world Γ.focus, η.sem A.boxT, x⟩).semB (η.set ⟨Γ.focus, .bnd Γ.sd⟩
          ⟨η.world Γ.focus, η.sem A.boxT, x⟩).ρ₀ (.at (.bnd 0) A)) o u (hK.succ hv)⟩ ∧
      η₃.get (.step (.step Γ.slotN (.app ((Γ.bind₂ hT hU).newAt Γ.focus)))
          (.at ((Γ.bind₂ hT hU).newAt Γ.focus))) =
        some ⟨u, _, M.ev x u hv⟩ := by
    intro x o u hv η₃
    have gO : η₃.root ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ = some ⟨_, _, o⟩ :=
      (if_neg hnf).trans (if_pos rfl)
    have gN : η₃.root ⟨Γ.focus, .bnd Γ.sd⟩ =
        some ⟨η.world Γ.focus, η.sem A.boxT, x⟩ :=
      (if_neg hnf).trans ((if_neg hne).trans (if_pos rfl))
    have gw : η₃.world ((Γ.bind₂ hT hU).newAt Γ.focus) = u := if_pos rfl
    simp only [Env.get, gO, gN, Option.bind_some]
    refine ⟨?_, ?_⟩
    · rw [show ∀ r, M.stepObj η₃.world ⟨η.world Γ.focus,
          (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨η.world Γ.focus, η.sem A.boxT, x⟩).sem
            (.at (.free s) A.boxT), o⟩ (.at r) =
          some ⟨η.world s, .nu ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
            ⟨η.world Γ.focus, η.sem A.boxT, x⟩).semB (η.set ⟨Γ.focus, .bnd Γ.sd⟩
            ⟨η.world Γ.focus, η.sem A.boxT, x⟩).ρ₀ (.at (.bnd 0) A)), o⟩
          from fun r => rfl, Option.bind_some]
      erw [Model.stepObj_app_eq _ _ o _ _ gw (hK.succ hv), Option.bind_some]
      rfl
    · erw [Model.stepObj_app_eq _ _ x _ _ gw hv, Option.bind_some]
      rfl
  unfold WFF.ontoLiftBE
  simp only [sat]
  constructor
  · intro h x
    obtain ⟨o, ho⟩ := h x
    refine ⟨o, fun u hv hw => eq_of_heq ?_⟩
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) _ (hU.mono (Γ.le_bind _ hT)) o
    have hf₃ := hf₂.push (Γ.bind₂ hT hU).good (Γ.bind₂ hT hU).here hv
    have h₁ := ho u hv
    rw [sat_eqH hM _ hf₃, Term.interp_eta _ _ _ _ _ hf₃, Term.interp_eta _ _ _ _ _ hf₃] at h₁
    obtain ⟨g₁, g₂⟩ := gets x o u hv
    exact Frame.Obj.heq_of_eq (Option.some.inj (g₁.symm.trans (h₁.trans g₂)))
  · intro h x
    obtain ⟨n, hn⟩ := h x
    refine ⟨n, fun u hv => ?_⟩
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) _ (hU.mono (Γ.le_bind _ hT))
      (n)
    have hf₃ := hf₂.push (Γ.bind₂ hT hU).good (Γ.bind₂ hT hU).here hv
    rw [sat_eqH hM _ hf₃, Term.interp_eta _ _ _ _ _ hf₃, Term.interp_eta _ _ _ _ _ hf₃]
    obtain ⟨g₁, g₂⟩ := gets x (n) u hv
    refine g₁.trans (Eq.trans ?_ g₂.symm)
    exact congrArg some (Frame.Obj.mk_heq rfl
      (heq_of_eq (hn u hv _)))

open Classical in
/-- ⭐**The backward `◇A` lift law's meaning**: every `◇A` object at the focus is the lift of one
    at `s`. -/
theorem Model.sat_ontoLiftDE (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree)
    {k : Kind} {A : Ty} {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus) (hT : Γ.WfTy (.dia A))
    (hU : Γ.WfTy (.at (.free s) (.dia A))) :
    sat η (WFF.ontoLiftDE (σ := σ) Γ hl hT hU) ↔
      ∀ x : M.frame.Pos (η.world Γ.focus) (η.semB η.ρ₀ A),
        ∃ p : M.frame.Pos (η.world s) (η.semB η.ρ₀ A),
          ∀ u, M.frame.R (η.world Γ.focus) u →
            (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx := by
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hnf : Γ.focus ≠ (Γ.bind₂ hT hU).newAt Γ.focus :=
    (Γ.bind₂ hT hU).ne_newAt (Γ.bind₂ hT hU).here Γ.focus
  have gets : ∀ (x : M.frame.Pos (η.world Γ.focus) (η.semB η.ρ₀ A))
      (o : M.frame.Dom (η.world Γ.focus)
        ((η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨η.world Γ.focus, η.sem (.dia A), x⟩).sem
          (.at (.free s) (.dia A)))) (u : M.frame.W),
      let η₃ := ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
        ⟨η.world Γ.focus, η.sem (.dia A), x⟩).set
          ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ ⟨_, _, o⟩).push ((Γ.bind₂ hT hU).newAt Γ.focus) u
      ((η₃.get (Γ.liftDOE hT s ((Γ.bind₂ hT hU).newAt Γ.focus))).isSome ↔ M.ext o u) ∧
      ((η₃.get (Γ.liftDNE ((Γ.bind₂ hT hU).newAt Γ.focus))).isSome ↔ M.ext x u) ∧
      (∀ h, η₃.get (Γ.liftDOE hT s ((Γ.bind₂ hT hU).newAt Γ.focus)) =
        some ⟨u, _, M.cont o u h⟩) ∧
      (∀ h, η₃.get (Γ.liftDNE ((Γ.bind₂ hT hU).newAt Γ.focus)) =
        some ⟨u, _, M.cont x u h⟩) := by
    intro x o u η₃
    have gO : η₃.root ⟨Γ.focus, .bnd (Γ.bind _ hT).sd⟩ = some ⟨_, _, o⟩ :=
      (if_neg hnf).trans (if_pos rfl)
    have gN : η₃.root ⟨Γ.focus, .bnd Γ.sd⟩ =
        some ⟨η.world Γ.focus, η.sem (.dia A), x⟩ :=
      (if_neg hnf).trans ((if_neg hne).trans (if_pos rfl))
    have gw : η₃.world ((Γ.bind₂ hT hU).newAt Γ.focus) = u := if_pos rfl
    have d₁ := Model.stepObj_dia_eq _ o _ gw
    have d₂ := Model.stepObj_dia_eq _ x _ gw
    simp only [Env.get, gO, gN, Option.bind_some]
    rw [show ∀ r, M.stepObj η₃.world ⟨η.world Γ.focus,
        (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨η.world Γ.focus, η.sem (.dia A), x⟩).sem
          (.at (.free s) (.dia A)), o⟩ (.at r) =
        some ⟨η.world s, .dia
          ((η.set ⟨Γ.focus, .bnd Γ.sd⟩
            ⟨η.world Γ.focus, η.sem (.dia A), x⟩).semB (η.set ⟨Γ.focus, .bnd Γ.sd⟩
            ⟨η.world Γ.focus, η.sem (.dia A), x⟩).ρ₀ A), o⟩
        from fun r => rfl, Option.bind_some]
    erw [d₁, d₂]
    refine ⟨?_, ?_, fun h => dif_pos h, fun h => dif_pos h⟩
    · by_cases h : M.ext o u <;> simp [h]
    · by_cases h : M.ext x u <;> simp [h]
  unfold WFF.ontoLiftDE
  simp only [sat]
  constructor
  · intro h x
    obtain ⟨o, ho⟩ := h x
    refine ⟨o, fun u hv => ?_⟩
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) _ (hU.mono (Γ.le_bind _ hT)) o
    have hf₃ := hf₂.push (Γ.bind₂ hT hU).good (Γ.bind₂ hT hU).here hv
    obtain ⟨i₁, i₂, v₁, v₂⟩ := gets x o u
    refine ⟨⟨fun hp => i₂.mp (ho u hv (.inl ⟨i₁.mpr hp, trivial⟩)).2.1,
      fun hx => i₁.mp (ho u hv (.inr ⟨i₂.mpr hx, trivial⟩)).1⟩, fun hp hx => ?_⟩
    obtain ⟨hs₁, hs₂, hsat⟩ := ho u hv (.inl ⟨i₁.mpr hp, trivial⟩)
    have hf₄ := (hf₃.openW hs₁).openW hs₂
    rw [sat_eqH hM _ hf₄, Term.interp_eta _ _ _ _ _ hf₄, Term.interp_eta _ _ _ _ _ hf₄] at hsat
    exact eq_of_heq (Frame.Obj.heq_of_eq
      (Option.some.inj ((v₁ hp).symm.trans (hsat.trans (v₂ hx)))))
  · intro h x
    obtain ⟨p, hp⟩ := h x
    refine ⟨p, fun u hv hor => ?_⟩
    obtain ⟨i₁, i₂, v₁, v₂⟩ := gets x (p) u
    have hiff := (hp u hv).1
    have ho' := hor.elim (fun a => i₁.mp a.1) (fun b => hiff.mpr (i₂.mp b.1))
    have hx' := hiff.mp ho'
    have hs₁ := i₁.mpr ho'
    have hs₂ := i₂.mpr hx'
    refine ⟨hs₁, hs₂, ?_⟩
    have hf₁ := hη.set _ hT x
    have hf₂ := hf₁.set (Γ := Γ.bind _ hT) _ (hU.mono (Γ.le_bind _ hT))
      (p)
    have hf₃ := hf₂.push (Γ.bind₂ hT hU).good (Γ.bind₂ hT hU).here hv
    have hf₄ := (hf₃.openW hs₁).openW hs₂
    rw [sat_eqH hM _ hf₄, Term.interp_eta _ _ _ _ _ hf₄, Term.interp_eta _ _ _ _ _ hf₄]
    refine (v₁ ho').trans (Eq.trans ?_ (v₂ hx').symm)
    exact congrArg some (Frame.Obj.mk_heq rfl
      (heq_of_eq ((hp u hv).2 _ hx')))

end V14
