import QML.QML_v14_Completeness

/-!
# QML v14 — how the flags depend on one another

The Lean check of the flag map (`docs/writeup-notes.md` §11, `docs/v14-plan.md` §8 item 1).  "X
gives Y" means that every model meeting the conditions of X's flags meets Y's; by completeness,
Y's laws are then theorems of X.  Where Y's law instances are X's outright, this module says so
syntactically as well.

**K's rows contain T's and B's** (§11 point 2).  A value pair of T (`p → p`, with T on) or of B
(`p → q` and back, with B on) is an arrow, and the value rows' laws (`LawInst.box`, `dia`,
`ontoBox`, `ontoDia`) use the pair only through its arrow.  So with K's row of a half on, the
same half's T and B rows add nothing.
* Syntactically: every instance of a value row at a pair of any kind is an instance of K's row
  (`LawInst.box_edge`, `dia_edge`, `ontoBox_edge`, `ontoDia_edge`).  Constructive.
* In models: K's conditions give every value-pair kind's (`Model.ev_injK_edge`,
  `cont_injK_edge`, `Model.Onto.box_edge`, `dia_edge`).
Under B every arrow is a value pair of B, so there B's rows and K's say the same.

**D's rows from K's, T's and B's.**  D's row of a half is K's row at the successor that `¬ν¬`
provides.  So any value row of the same half whose pair the model supplies out of the focus's
world gives it: read `ν`'s new branch as the pair's second world (`Model.sat_ontoBoxD_of_relK`,
`…DiaD…`, `…injBoxD…`, `…injDiaD…`).  The tree need not hold the pair; the model conditions
speak of worlds.  Such a pair, out of every world, comes from (`Kind.Supplied`):
* K's row with D (a successor);
* T's row with T (the pair `(w, w)`);
* B's row with B and D (a successor and the way back).
The four rows are then theorems (`Proof.ontoBoxD_of`, `ontoDiaD_of`, `injBoxD_of`,
`injDiaD_of`), semantically, through completeness, whether or not D's own flags are on.

**D with K's injectivity row gives the `□A` lifts' injectivity** (§11 point 3).  Under D the lift
pair's second world `v` has a successor `u`, one of the focus's by the lift; agreement at every
successor of `v` includes agreement at `u`, and K's row makes one value in common enough
(`Model.ev_liftK_of_edge`).  So the `liftB` law, premise implies `≡`, is a theorem at every lift
pair of 4 or 5 (`Proof.liftB_of_edge`), with `inj box comp`/`eucl` on or off.  The `◇A` lifts
have no such partner: K's row asks for presence at one successor, which agreement at all of them
need not supply (an object present nowhere past `v`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Syntactically: every value-row instance is one of K's row -/

/-- A value pair of any kind is a value pair of K (an arrow). -/
theorem Tree.ArrowK.edge {L : Tree} {k : Kind} {p q : Pos} (ha : L.ArrowK k p q) :
    L.ArrowK .edge p q :=
  ha.arrow

section Syntax

variable {Γ : Ctx} {k : Kind} {t : Pos} (ha : Γ.tree.ArrowK k Γ.focus t)
include ha

/-- ⭐**K's injectivity row for necessary objects contains T's and B's**: with `inj box edge`
    on, the `box` law at a value pair of any kind is an instance of K's. -/
theorem LawInst.box_edge (he : ModalSys.inj .box .edge = true) {B : Ty}
    (x y : Term σ Γ.toView (.nu B)) :
    LawInst Γ ((WFF.eqHNu x y).move (Γ.nuE Γ.focus Γ.here ha.arrow)) (WFF.eqH (.nu B) x y) :=
  .box he ha.edge x y

/-- ⭐**K's injectivity row for possible objects contains T's and B's.** -/
theorem LawInst.dia_edge (he : ModalSys.inj .dia .edge = true) {A : Ty}
    (x y : Term σ Γ.toView (.dia A)) :
    LawInst Γ ((WFF.goto _ (Γ.arrow_nu Γ.focus Γ.here) (WFF.eqHDiaBoth x y)).move
      (Γ.nuE Γ.focus Γ.here ha.arrow)) (WFF.eqH (.dia A) x y) :=
  .dia he ha.edge x y

/-- ⭐**K's onto row for necessary objects (comprehension) contains T's and B's.** -/
theorem LawInst.ontoBox_edge (he : ModalSys.onto .box .edge = true) {B : Ty}
    (hT : Γ.toView.WfTy (B.inst 0 t)) (hB : Γ.toView.WfTy (.nu B)) :
    LawInst Γ .top (WFF.ontoBox (σ := σ) Γ ha.arrow hT hB) :=
  .ontoBox he ha.edge hT hB

/-- ⭐**K's onto row for possible objects (naming) contains T's and B's.** -/
theorem LawInst.ontoDia_edge (he : ModalSys.onto .dia .edge = true) {A : Ty}
    (hT : Γ.toView.WfTy (.at (.free t) (A.inst 0 t))) (hA : Γ.toView.WfTy (.dia A)) :
    LawInst Γ .top (WFF.ontoDia (σ := σ) Γ ha.arrow hT hA) :=
  .ontoDia he ha.edge hT hA

end Syntax

/-! ## In models: K's conditions give every value-pair kind's -/

variable {M : Model.{u} σ}

/-- A value pair of any kind in a frame is one of K (an arrow). -/
theorem Frame.RelK.edge {F : Frame.{u} σ} {k : Kind} {w v : F.W} (hk : F.RelK k w v) :
    F.RelK .edge w v :=
  hk.rel

/-- K's injectivity condition for necessary objects gives every value-pair kind's. -/
theorem Model.ev_injK_edge (M : Model.{u} σ) (he : ModalSys.inj .box .edge = true) {k : Kind}
    {w v : M.frame.W} {G : M.frame.W → SemTy M.frame.W} {a b : M.frame.Nec w G}
    (hk : M.frame.RelK k w v) (e : M.ev a v hk.rel = M.ev b v hk.rel) : a = b :=
  M.ev_injK he hk.edge e

/-- K's injectivity condition for possible objects gives every value-pair kind's. -/
theorem Model.cont_injK_edge (M : Model.{u} σ) (he : ModalSys.inj .dia .edge = true) {k : Kind}
    {w v : M.frame.W} {G : M.frame.W → SemTy M.frame.W} {p q : M.frame.Pos w G}
    (hk : M.frame.RelK k w v) (hp : M.ext p v) (hq : M.ext q v)
    (e : M.cont p v hp = M.cont q v hq) : p = q :=
  M.cont_injK he hk.edge hp hq e

/-- K's onto condition for necessary objects gives every value-pair kind's. -/
theorem Model.Onto.box_edge (hO : M.Onto) (he : ModalSys.onto .box .edge = true) {k : Kind}
    (V : View) (B : Ty) (ws : WRef → M.frame.W)
    (hws : ∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) (hB : V.WfTy (.nu B))
    {v : M.frame.W} (hk : M.frame.RelK k (ws (.free V.focus)) v)
    (x : M.frame.Dom (ws (.free V.focus)) (SemTy.ofTy (RefMap.cons v ws) (ws (.free V.focus)) B)) :
    ∃ n : M.frame.Nec (ws (.free V.focus))
        (fun u => SemTy.ofTy (RefMap.cons u ws) (ws (.free V.focus)) B),
      ∀ h, M.ev n v h = x :=
  hO.box he V B ws hws hB hk.edge x

/-- K's onto condition for possible objects gives every value-pair kind's. -/
theorem Model.Onto.dia_edge (hO : M.Onto) (he : ModalSys.onto .dia .edge = true) {k : Kind}
    (V : View) (A : Ty) (ws : WRef → M.frame.W)
    (hws : ∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) (hA : V.WfTy (.dia A))
    {v : M.frame.W} (hk : M.frame.RelK k (ws (.free V.focus)) v)
    (x : M.frame.Dom v (SemTy.ofTy (RefMap.cons v ws) v A)) :
    ∃ p : M.frame.Pos (ws (.free V.focus)) (fun u => SemTy.ofTy (RefMap.cons u ws) u A),
      ∃ h : M.ext p v, M.cont p v h = x :=
  hO.dia he V A ws hws hA hk.edge x

/-! ## D's rows from K's, T's and B's -/

section DRows

variable {M : Model.{u} σ} (hM : M.Full) (hO : M.Onto) {k : Kind} {Γ : Ctx} {η : Env M}
  (hη : η.Fits Γ.tree) {v : M.frame.W} (hk : M.frame.RelK k (η.world Γ.focus) v)

include hk in
/-- The pair `(w, v)` read at `ν`'s new branch, `v` its world. -/
theorem Model.relK_push :
    M.frame.RelK k ((η.push (Γ.newAt Γ.focus) v).world (Γ.nu Γ.focus Γ.here).focus)
      ((η.push (Γ.newAt Γ.focus) v).world (Γ.newAt Γ.focus)) := by
  have ew : (η.push (Γ.newAt Γ.focus) v).world Γ.focus = η.world Γ.focus :=
    if_neg (Γ.toView.ne_newAt Γ.here Γ.focus)
  have ev : (η.push (Γ.newAt Γ.focus) v).world (Γ.newAt Γ.focus) = v := if_pos rfl
  change M.frame.RelK k ((η.push (Γ.newAt Γ.focus) v).world Γ.focus) _
  rw [ew, ev]
  exact hk

include hM hO hη hk

/-- ⭐D's onto row for necessary objects, from any onto row for them at a pair out of the focus's
    world. -/
theorem Model.sat_ontoBoxD_of_relK (hs : ModalSys.onto .box k = true) {B : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).toView.WfTy (B.inst 0 (Γ.newAt Γ.focus)))
    (hB : (Γ.nu Γ.focus Γ.here).toView.WfTy (.nu B)) :
    sat η (WFF.serD Γ (WFF.ontoBox (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hB)) :=
  have hf := hη.push Γ.good Γ.here false hk.rel
  Model.sat_serD ⟨v, hk.rel, Model.sat_ontoBox_of hM hf _ hT hB fun x =>
    hO.box_env hs hf hB (Model.relK_push hk) x⟩

/-- ⭐D's onto row for possible objects, from any onto row for them at a pair out of the focus's
    world. -/
theorem Model.sat_ontoDiaD_of_relK (hs : ModalSys.onto .dia k = true) {A : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).toView.WfTy
      (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
    (hA : (Γ.nu Γ.focus Γ.here).toView.WfTy (.dia A)) :
    sat η (WFF.serD Γ (WFF.ontoDia (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hA)) :=
  have hf := hη.push Γ.good Γ.here false hk.rel
  Model.sat_serD ⟨v, hk.rel, Model.sat_ontoDia_of hM hf _ hT hA fun x =>
    hO.dia_env hs hf hA (Model.relK_push hk) x⟩

omit hO in
/-- ⭐D's injectivity row for necessary objects, from any injectivity row for them at a pair out
    of the focus's world. -/
theorem Model.sat_injBoxD_of_relK (hs : ModalSys.inj .box k = true) {B : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).toView.WfTy (B.inst 0 (Γ.newAt Γ.focus)))
    (hB : (Γ.nu Γ.focus Γ.here).toView.WfTy (.nu B)) :
    sat η (WFF.serD Γ (WFF.injBox (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hB)) :=
  have hf := hη.push Γ.good Γ.here false hk.rel
  Model.sat_serD ⟨v, hk.rel, (Model.sat_injBox hM hf _ hT hB).mpr fun _ _ e =>
    M.ev_injK hs (Model.relK_push hk) e⟩

omit hO in
/-- ⭐D's injectivity row for possible objects, from any injectivity row for them at a pair out
    of the focus's world. -/
theorem Model.sat_injDiaD_of_relK (hs : ModalSys.inj .dia k = true) {A : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).toView.WfTy
      (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
    (hA : (Γ.nu Γ.focus Γ.here).toView.WfTy (.dia A)) :
    sat η (WFF.serD Γ (WFF.injDia (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hA)) :=
  have hf := hη.push Γ.good Γ.here false hk.rel
  Model.sat_serD ⟨v, hk.rel, (Model.sat_injDia hM hf _ hT hA).mpr fun _ _ hy hx e =>
    M.cont_injK hs (Model.relK_push hk) hy hx e⟩

end DRows

/-- A pair of kind `k` out of every world: K's with D, T's with T, B's with B and D. -/
def Kind.Supplied : Kind → Prop
  | .edge => ModalSys.D = true
  | .loop => ModalSys.T = true
  | .conv => ModalSys.B = true ∧ ModalSys.D = true
  | _ => False

/-- Where `k` is supplied, every world has a pair of kind `k` out of it. -/
theorem Kind.Supplied.relK {F : Frame.{u} σ} {k : Kind} (h : k.Supplied) (w : F.W) :
    ∃ v, F.RelK k w v := by
  cases k with
  | edge => exact F.serial h w
  | loop => exact ⟨w, h, rfl, F.refl h w⟩
  | conv =>
    obtain ⟨v, hv⟩ := F.serial h.2 w
    exact ⟨v, h.1, hv, F.symm h.1 hv⟩
  | _ => exact h.elim

/-! ## The `□A` lifts' injectivity from D and K's injectivity row -/

/-- ⭐**D with K's injectivity condition for necessary objects gives the lifts'**: under D, `v`
    has a successor `u`, which is one of `w`'s by the lift pair, and one value in common there
    makes the objects the same. -/
theorem Model.ev_liftK_of_edge (M : Model.{u} σ) (hD : ModalSys.D = true)
    (he : ModalSys.inj .box .edge = true) {k : Kind} {w v : M.frame.W}
    {G : M.frame.W → SemTy M.frame.W} {a b : M.frame.Nec w G} (hk : M.frame.LiftK k w v)
    (h : ∀ u (hu : M.frame.R v u), M.ev a u (hk.succ hu) = M.ev b u (hk.succ hu)) : a = b :=
  have ⟨u, hu⟩ := M.frame.serial hD v
  M.ev_injK (k := .edge) he (hk.succ hu) (h u hu)

/-- ⭐**The `liftB` law holds under D with `inj box edge`**, whether or not the lift's own flag
    (`inj box comp`, `eucl`) is on. -/
theorem Model.sat_liftB_of_edge (hM : M.Full) (hD : ModalSys.D = true)
    (he : ModalSys.inj .box .edge = true) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {k : Kind}
    {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t) {B : Ty} (x y : Term σ Γ.toView (.nu B))
    (h : sat η (.nu t hl.has ((WFF.eqHNu x y).move
      (Γ.liftE Γ.focus Γ.here hl.has (Γ.liftArrow hl))))) :
    sat η (WFF.eqH (.nu B) x y) :=
  Model.sat_liftB_of hM hη hl x y (fun hab => M.ev_liftK_of_edge hD he (hη.liftK hl)
    fun u hu => hab u _ hu) h

variable [Countable σ.FuncSyms] [Countable σ.RelSyms] {Γ : Ctx}

/-- ⭐**The `□A` lifts' injectivity is a theorem under D with K's injectivity row**: the `liftB`
    law's premise implies its `≡`, at a lift pair of 4 or 5, with `inj box comp`/`eucl` on or
    off. -/
theorem Proof.liftB_of_edge (hD : ModalSys.D = true) (he : ModalSys.inj .box .edge = true)
    {k : Kind} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t) {B : Ty}
    (x y : Term σ Γ.toView (.nu B)) :
    Nonempty (Proof σ Γ [] ((WFF.nu t hl.has ((WFF.eqHNu x y).move
      (Γ.liftE Γ.focus Γ.here hl.has (Γ.liftArrow hl)))).imp (WFF.eqH (.nu B) x y))) :=
  completeness fun _ hM _ _ hη => Model.sat_liftB_of_edge hM.full hD he hη hl x y

/-- ⭐**D's onto row for necessary objects is a theorem** wherever an onto row for them has a
    pair out of every world: K's with D, T's with T, B's with B and D. -/
theorem Proof.ontoBoxD_of {k : Kind} (hk : k.Supplied) (hs : ModalSys.onto .box k = true) {B : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).toView.WfTy (B.inst 0 (Γ.newAt Γ.focus)))
    (hB : (Γ.nu Γ.focus Γ.here).toView.WfTy (.nu B)) :
    Nonempty (Proof σ Γ [] (WFF.serD Γ (WFF.ontoBox _ (Γ.arrow_nu Γ.focus Γ.here) hT hB))) :=
  completeness fun _ hM hO η hη =>
    have ⟨_, hv⟩ := hk.relK (η.world Γ.focus)
    Model.sat_ontoBoxD_of_relK hM.full hO hη hv hs hT hB

/-- ⭐**D's onto row for possible objects is a theorem** wherever an onto row for them has a pair
    out of every world. -/
theorem Proof.ontoDiaD_of {k : Kind} (hk : k.Supplied) (hs : ModalSys.onto .dia k = true) {A : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).toView.WfTy
      (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
    (hA : (Γ.nu Γ.focus Γ.here).toView.WfTy (.dia A)) :
    Nonempty (Proof σ Γ [] (WFF.serD Γ (WFF.ontoDia _ (Γ.arrow_nu Γ.focus Γ.here) hT hA))) :=
  completeness fun _ hM hO η hη =>
    have ⟨_, hv⟩ := hk.relK (η.world Γ.focus)
    Model.sat_ontoDiaD_of_relK hM.full hO hη hv hs hT hA

/-- ⭐**D's injectivity row for necessary objects is a theorem** wherever an injectivity row for
    them has a pair out of every world. -/
theorem Proof.injBoxD_of {k : Kind} (hk : k.Supplied) (hs : ModalSys.inj .box k = true) {B : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).toView.WfTy (B.inst 0 (Γ.newAt Γ.focus)))
    (hB : (Γ.nu Γ.focus Γ.here).toView.WfTy (.nu B)) :
    Nonempty (Proof σ Γ [] (WFF.serD Γ (WFF.injBox _ (Γ.arrow_nu Γ.focus Γ.here) hT hB))) :=
  completeness fun _ hM _ η hη =>
    have ⟨_, hv⟩ := hk.relK (η.world Γ.focus)
    Model.sat_injBoxD_of_relK hM.full hη hv hs hT hB

/-- ⭐**D's injectivity row for possible objects is a theorem** wherever an injectivity row for
    them has a pair out of every world. -/
theorem Proof.injDiaD_of {k : Kind} (hk : k.Supplied) (hs : ModalSys.inj .dia k = true) {A : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).toView.WfTy
      (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
    (hA : (Γ.nu Γ.focus Γ.here).toView.WfTy (.dia A)) :
    Nonempty (Proof σ Γ [] (WFF.serD Γ (WFF.injDia _ (Γ.arrow_nu Γ.focus Γ.here) hT hA))) :=
  completeness fun _ hM _ η hη =>
    have ⟨_, hv⟩ := hk.relK (η.world Γ.focus)
    Model.sat_injDiaD_of_relK hM.full hη hv hs hT hA

end V14
