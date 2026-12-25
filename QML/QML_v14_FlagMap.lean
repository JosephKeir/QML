import QML.QML_v14_Completeness

/-!
# QML v14 — how the flags depend on one another

The Lean check of the flag map (`docs/writeup-notes.md` §11, `docs/v14-plan.md` §8 item 1).  "X
gives Y" means that every model meeting the conditions of X's flags meets Y's; by completeness,
Y's laws are then theorems of X.  Where Y's law instances are X's outright, this module says so
syntactically as well.

Terms (`docs/writeup-notes.md` §0): *strong surjective X* is axiom X's `onto` row, *strong injective
X* its `inj` row.  *Naming* is strong surjective K for possible objects (`onto dia edge`): every
object at a successor is the content there of a possible object held here.  *Comprehension* is
strong surjective K for necessary objects (`onto box edge`): every object at a successor is the
value there of a necessary object held here.

**K's rows contain T's and B's** (§11 point 2).  A value pair of T (`p → p`, with T on) or of B
(`p → q` and back, with B on) is an arrow, and the value rows' laws (`LawInst.box`, `dia`,
`ontoBox`, `ontoDia`) use the pair only through its arrow.  So with K's row of a half on, the
same half's T and B rows add nothing.
* Syntactically: every instance of a value row at a pair of any kind is an instance of K's row
  (`LawInst.box_edge`, `dia_edge`, `ontoBox_edge`, `ontoDia_edge`).  Constructive.
* In models: K's conditions give every value-pair kind's (`Model.ev_injK_edge`,
  `cont_injK_edge`, `Model.Laws.box_edge`, `dia_edge`).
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

**Strong surjective T and strong surjective 4 or 5 give strong surjective K** (§11 point 4), for
possible objects (naming) and, at `□A`, for necessary objects (comprehension; write-up §0).  At an
arrow `s → t` of the tree, the loop row at `t` (T) gives a possible object at `t` present there with
the content, and the lift row turns it into one at `s` with the same presence and contents at `t`'s
successors, `t` among them (T again): along the comp pair `(s, t)` under 4
(`Model.Laws.dia_of_comp`), or along the eucl pair under 5, which needs the converse arrow `t → s`
(`Model.Laws.dia_of_eucl`).  So strong surjective K for possible objects at that arrow is a theorem
(`Proof.ontoDia_of_comp`, `ontoDia_of_eucl`).  The same for strong surjective K for necessary
objects at the types `□A = ν.@▢0 A`, which have lifts (`Model.Laws.box_of_comp`, `box_of_eucl`,
`Proof.ontoBox_of_comp`, `ontoBox_of_eucl`).  The type is read at both ends; well formed at `s`,
it is well formed at `t` (`Tree.WfTy.dia_far`, `box_far`: its own fresh branch at `s` sent to one
at `t`, which `s` reaches by 4, or by 5 with `t → s`), so the theorems need no condition on it. -/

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

/-- ⭐**Strong surjective K for possible objects (naming) contains strong surjective T and B for
    them.** -/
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
    {w v : M.frame.W} {G : SemTy M.frame.W} {a b : M.frame.Nec w G}
    (hk : M.frame.RelK k w v) (e : M.ev a v hk.rel = M.ev b v hk.rel) : a = b :=
  M.ev_injK he hk.edge e

/-- K's injectivity condition for possible objects gives every value-pair kind's. -/
theorem Model.cont_injK_edge (M : Model.{u} σ) (he : ModalSys.inj .dia .edge = true) {k : Kind}
    {w v : M.frame.W} {G : SemTy M.frame.W} {p q : M.frame.Pos w G}
    (hk : M.frame.RelK k w v) (hp : M.ext p v) (hq : M.ext q v)
    (e : M.cont p v hp = M.cont q v hq) : p = q :=
  M.cont_injK he hk.edge hp hq e

/-- K's onto condition for necessary objects gives every value-pair kind's. -/
theorem Model.Laws.box_edge (hO : M.Laws) (he : ModalSys.onto .box .edge = true) {k : Kind}
    (V : View) (B : Ty) (ws : WRef → M.frame.W)
    (hws : ∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) (hB : V.WfTy (.nu B))
    {v : M.frame.W} (hk : M.frame.RelK k (ws (.free V.focus)) v)
    (x : M.frame.Dom (ws (.free V.focus)) ((SemTy.ofTyK ws 1 B).inst 0 v)) :
    ∃ n : M.frame.Nec (ws (.free V.focus))
        (SemTy.ofTyK ws 1 B),
      ∀ h, M.ev n v h = x :=
  hO.box he V B ws hws hB hk.edge x

/-- K's onto condition for possible objects gives every value-pair kind's. -/
theorem Model.Laws.dia_edge (hO : M.Laws) (he : ModalSys.onto .dia .edge = true) {k : Kind}
    (V : View) (A : Ty) (ws : WRef → M.frame.W)
    (hws : ∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) (hA : V.WfTy (.dia A))
    {v : M.frame.W} (hk : M.frame.RelK k (ws (.free V.focus)) v)
    (x : M.frame.Dom v ((SemTy.ofTyK ws 1 A).inst 0 v)) :
    ∃ p : M.frame.Pos (ws (.free V.focus)) (SemTy.ofTyK ws 1 A),
      ∃ h : M.ext p v, M.cont p v h = x :=
  hO.dia he V A ws hws hA hk.edge x

/-! ## D's rows from K's, T's and B's -/

section DRows

variable {M : Model.{u} σ} (hM : M.Full) (hO : M.Laws) {k : Kind} {Γ : Ctx} {η : Env M}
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
    {G : SemTy M.frame.W} {a b : M.frame.Nec w G} (hk : M.frame.LiftK k w v)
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

/-! ## Naming from strong surjective T and strong surjective 4 or 5 -/

/-- ⭐**Strong surjective T and strong surjective 4 give strong surjective K, for possible objects**
    (naming; T, 4): at an arrow `s → t`, a
    content at `t` is one of a possible object at `t` present there (the loop row), which is the
    lift of one at `s` with the same presence and contents at `t`'s successors, `t` among them.  The
    type is read at both ends, so it must be well formed at `t` too. -/
theorem Model.Laws.dia_of_comp (hO : M.Laws) (hTr : ModalSys.T = true)
    (h4 : ModalSys.Four = true) (hl : ModalSys.onto .dia .loop = true)
    (hc : ModalSys.onto .dia .comp = true) (V : View) (A : Ty) (ws : WRef → M.frame.W)
    (hws : ∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) (hA : V.WfTy (.dia A)) {t : Pos}
    (ha : V.tree.Arrow V.focus t) (hA' : V.tree.WfTy t (.dia A))
    (x : M.frame.Dom (ws (.free t)) ((SemTy.ofTyK ws 1 A).inst 0 (ws (.free t)))) :
    ∃ p : M.frame.Pos (ws (.free V.focus)) (SemTy.ofTyK ws 1 A),
      ∃ h : M.ext p (ws (.free t)), M.cont p (ws (.free t)) h = x := by
  have hr := M.frame.refl hTr (ws (.free t))
  obtain ⟨q, hq, rfl⟩ := hO.dia hl (V.at t (Tree.Arrow.has ha).2) A ws hws hA'
    (v := ws (.free t)) ⟨hTr, rfl, hr⟩ x
  obtain ⟨p, hp⟩ := hO.liftD hc V A ws hws ⟨h4, ha⟩ (.at ha hA') hA q
  have hpt := (hp _ hr).1.mpr hq
  exact ⟨p, hpt, (hp _ hr).2 hpt hq⟩

/-- ⭐**Strong surjective T and strong surjective 5 give strong surjective K, for possible objects**
    (naming; T, 5): at an arrow `s → t` with
    its converse `t → s`, the possible object at `t` (the loop row) is the lift of one at `s` along
    the eucl pair `(s, t)`.  The type must be well formed at `t` too. -/
theorem Model.Laws.dia_of_eucl (hO : M.Laws) (hTr : ModalSys.T = true)
    (h5 : ModalSys.Five = true) (hl : ModalSys.onto .dia .loop = true)
    (he : ModalSys.onto .dia .eucl = true) (V : View) (A : Ty) (ws : WRef → M.frame.W)
    (hws : ∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) (hA : V.WfTy (.dia A)) {t : Pos}
    (hb : V.tree.Arrow t V.focus) (hA' : V.tree.WfTy t (.dia A))
    (x : M.frame.Dom (ws (.free t)) ((SemTy.ofTyK ws 1 A).inst 0 (ws (.free t)))) :
    ∃ p : M.frame.Pos (ws (.free V.focus)) (SemTy.ofTyK ws 1 A),
      ∃ h : M.ext p (ws (.free t)), M.cont p (ws (.free t)) h = x := by
  have hr := M.frame.refl hTr (ws (.free t))
  have ht : V.tree.Has t := (Tree.Arrow.has hb).1
  obtain ⟨q, hq, rfl⟩ := hO.dia hl (V.at t ht) A ws hws hA' (v := ws (.free t)) ⟨hTr, rfl, hr⟩ x
  obtain ⟨p, hp⟩ := hO.liftDE he (V.at t ht) A ws hws (s := V.focus) ⟨h5, hb⟩ hA' (.at hb hA) q
  have hpt := (hp _ hr).1.mpr hq
  exact ⟨p, hpt, (hp _ hr).2 hpt hq⟩

/-- ⭐**Strong surjective T and strong surjective 4 for necessary objects give strong surjective K
    for them (comprehension) at `□A`** (T, 4): at an arrow `s → t`, a value at `t` is that of a `□A`
    object at `t` (the loop row), which is the lift of one at `s` with the same values at `t`'s
    successors, `t` among them. Only for `□A = ν.@▢0 A`: a general `ν.B` holds its values where it
    is held, and has no lift. -/
theorem Model.Laws.box_of_comp (hO : M.Laws) (hTr : ModalSys.T = true)
    (h4 : ModalSys.Four = true) (hl : ModalSys.onto .box .loop = true)
    (hc : ModalSys.onto .box .comp = true) (V : View) (A : Ty) (ws : WRef → M.frame.W)
    (hws : ∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) (hB : V.WfTy A.boxT) {t : Pos}
    (ha : V.tree.Arrow V.focus t) (hB' : V.tree.WfTy t A.boxT)
    (x : M.frame.Dom (ws (.free V.focus))
      ((SemTy.ofTyK ws 1 (.at (.bnd 0) A)).inst 0 (ws (.free t)))) :
    ∃ n : M.frame.Nec (ws (.free V.focus))
        (SemTy.ofTyK ws 1 (.at (.bnd 0) A)),
      ∀ h, M.ev n (ws (.free t)) h = x := by
  have hr := M.frame.refl hTr (ws (.free t))
  obtain ⟨q, hq⟩ := hO.box hl (V.at t (Tree.Arrow.has ha).2) (.at (.bnd 0) A) ws hws hB'
    (v := ws (.free t)) ⟨hTr, rfl, hr⟩ x
  obtain ⟨n, hn⟩ := hO.liftB hc V A ws hws ⟨h4, ha⟩ (.at ha hB') hB q
  exact ⟨n, fun h => (hn _ hr h).trans (hq hr)⟩

/-- ⭐**Strong surjective T and strong surjective 5 for necessary objects give strong surjective K
    for them (comprehension) at `□A`** (T, 5), at an arrow `s → t` with its converse. -/
theorem Model.Laws.box_of_eucl (hO : M.Laws) (hTr : ModalSys.T = true)
    (h5 : ModalSys.Five = true) (hl : ModalSys.onto .box .loop = true)
    (he : ModalSys.onto .box .eucl = true) (V : View) (A : Ty) (ws : WRef → M.frame.W)
    (hws : ∀ a b, V.tree.ArrowW a b → M.frame.R (ws a) (ws b)) (hB : V.WfTy A.boxT) {t : Pos}
    (hb : V.tree.Arrow t V.focus) (hB' : V.tree.WfTy t A.boxT)
    (x : M.frame.Dom (ws (.free V.focus))
      ((SemTy.ofTyK ws 1 (.at (.bnd 0) A)).inst 0 (ws (.free t)))) :
    ∃ n : M.frame.Nec (ws (.free V.focus))
        (SemTy.ofTyK ws 1 (.at (.bnd 0) A)),
      ∀ h, M.ev n (ws (.free t)) h = x := by
  have hr := M.frame.refl hTr (ws (.free t))
  have ht : V.tree.Has t := (Tree.Arrow.has hb).1
  obtain ⟨q, hq⟩ := hO.box hl (V.at t ht) (.at (.bnd 0) A) ws hws hB'
    (v := ws (.free t)) ⟨hTr, rfl, hr⟩ x
  obtain ⟨n, hn⟩ := hO.liftBE he (V.at t ht) A ws hws (s := V.focus) ⟨h5, hb⟩ hB' (.at hb hB) q
  exact ⟨n, fun h => (hn _ hr h).trans (hq hr)⟩

/-! ## The far end: a type well formed at the focus is well formed one arrow on -/

/-- ⭐**A content type at a fresh branch of `s`, at a fresh branch of `t`**, given that `s`
    reaches every fresh branch of `t`. -/
theorem Tree.WfTy.fresh_far {L : Tree} {bd : ℕ} (hg : L.Good bd) {s t : Pos} (hs : L.Has s)
    (ht : L.Has t) {b' : ℕ} (hb' : L.FreshB b') (f : Bool)
    (hup : (L.add (b' :: t) f).Arrow s (b' :: t)) {A : Ty}
    (hsA : A.Supp L.Has L.HasRoot 1)
    (h : (L.add (bd :: s) f).WfTy (bd :: s) (A.inst 0 (bd :: s))) :
    (L.add (b' :: t) f).WfTy (b' :: t) (A.inst 0 (b' :: t)) := by
  have hc : ¬ L.Has (bd :: s) := fun h' => hg.freshB (Nat.le_refl _) _ h' List.mem_cons_self
  have hc' : ¬ L.Has (b' :: t) := fun h' => hb' _ h' List.mem_cons_self
  have hold : ∀ q, L.Has q → upd (fun p => p) (bd :: s) (b' :: t) q = q := fun q hq =>
    upd_ne fun e => hc (e ▸ hq)
  have hle' := Tree.le_add hc' f
  have hm : Tree.PosMap (upd (fun p => p) (bd :: s) (b' :: t)) (L.add (bd :: s) f)
      (L.add (b' :: t) f) := by
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q b hq hqb => ?_⟩
    · rcases Tree.has_add hq with rfl | hq
      · rw [upd_self]
        exact ⟨Layer.new f, if_pos rfl⟩
      · rw [hold q hq]
        exact hle'.sk.has _ hq
    · obtain ⟨ℓ, hℓ, hfz⟩ := hq
      rw [Tree.at_add] at hℓ
      split_ifs at hℓ with e
      · subst e
        cases hℓ
        rw [upd_self]
        exact ⟨Layer.new f, if_pos rfl, hfz⟩
      · rw [hold q ⟨ℓ, hℓ⟩]
        exact hle'.sk.free _ ⟨ℓ, hℓ, hfz⟩
    · rcases Tree.has_add hqb with e | hqb
      · obtain ⟨rfl, rfl⟩ := List.cons.inj e
        rw [upd_self, hold _ hs]
        exact hup
      · rcases Tree.has_add hq with rfl | hq
        · exact absurd (hg.boxes _ hqb bd (List.mem_cons_of_mem _ List.mem_cons_self))
            (Nat.lt_irrefl _)
        · rw [hold _ hqb, hold _ hq]
          exact hle'.sk.arrow (.up hq hqb)
  have h' := h.map (ν := fun r => r.name) hm (hg.addB hs (Nat.le_refl _) f) (hg.addF ht hb' f)
    ⟨Layer.new f, if_pos rfl⟩
  rw [upd_self, Ty.inst_move, upd_self, Ty.move_fix hold hsA] at h'
  exact h'

/-- `◇A` at `s` is `◇A` at `t`, when `s` reaches `t`'s fresh branches. -/
theorem Tree.WfTy.dia_far {L : Tree} {bd : ℕ} (hg : L.Good bd) {s t : Pos} (hs : L.Has s)
    (ht : L.Has t) (hup : ∀ b' f, L.FreshB b' → (L.add (b' :: t) f).Arrow s (b' :: t))
    {A : Ty} (hA : L.WfTy s (.dia A)) : L.WfTy t (.dia A) :=
  .dia fun b' hb' f => Tree.WfTy.fresh_far hg hs ht hb' f (hup b' f hb') (hA.supp hg hs)
    (hA.dia_inv bd (hg.freshB (Nat.le_refl _)) f)

/-- `□A` at `s` is `□A` at `t`, when `s` reaches `t`'s fresh branches. -/
theorem Tree.WfTy.box_far {L : Tree} {bd : ℕ} (hg : L.Good bd) {s t : Pos} (hs : L.Has s)
    (ht : L.Has t) (hup : ∀ b' f, L.FreshB b' → (L.add (b' :: t) f).Arrow s (b' :: t))
    {A : Ty} (hA : L.WfTy s A.boxT) : L.WfTy t A.boxT := by
  refine .nu fun b' hb' f => ?_
  have hc' : ¬ L.Has (b' :: t) := fun h' => hb' _ h' List.mem_cons_self
  have hin := Tree.WfTy.at_inv (hA.nu_inv bd (hg.freshB (Nat.le_refl _)) f)
  exact .at (.up ((Tree.le_add hc' f).sk.has _ ht) ⟨Layer.new f, if_pos rfl⟩)
    (Tree.WfTy.fresh_far hg hs ht hb' f (hup b' f hb') (hA.supp hg hs).2 hin.2)

/-- Under 4, `s → t` reaches `t`'s fresh branches. -/
theorem Tree.Arrow.up_comp (h4 : ModalSys.Four = true) {L : Tree} {s t : Pos}
    (ha : L.Arrow s t) (b' : ℕ) (f : Bool) (hb' : L.FreshB b') :
    (L.add (b' :: t) f).Arrow s (b' :: t) :=
  have hc' : ¬ L.Has (b' :: t) := fun h' => hb' _ h' List.mem_cons_self
  .trans h4 ((Tree.le_add hc' f).sk.arrow ha)
    (.up ((Tree.le_add hc' f).sk.has _ ha.has.2) ⟨Layer.new f, if_pos rfl⟩)

/-- Under 5, `t → s` reaches `t`'s fresh branches from `s`, `s` thawed (the frozen rule's
    premise: a Euclidean step lands at a free place). -/
theorem Tree.Arrow.up_eucl (h5 : ModalSys.Five = true) {L : Tree} {s t : Pos}
    (hb : L.Arrow t s) (hs : L.Free s) (b' : ℕ) (f : Bool) (hb' : L.FreshB b') :
    (L.add (b' :: t) f).Arrow s (b' :: t) :=
  have hc' : ¬ L.Has (b' :: t) := fun h' => hb' _ h' List.mem_cons_self
  .eucl h5 ((Tree.le_add hc' f).sk.free _ hs) ((Tree.le_add hc' f).sk.arrow hb)
    (.up ((Tree.le_add hc' f).sk.has _ hb.has.1) ⟨Layer.new f, if_pos rfl⟩)

variable [Countable σ.FuncSyms] [Countable σ.RelSyms] {Γ : Ctx}

/-- ⭐**Strong surjective K for possible objects (naming) is a theorem of strong surjective T with
    strong surjective 4** (T, 4, `onto dia
    loop`, `onto dia comp`), at every arrow `s → t` of the tree (the type, well formed at `s`, is
    well formed at `t`: `Tree.WfTy.dia_far`). -/
theorem Proof.ontoDia_of_comp (hTr : ModalSys.T = true) (h4 : ModalSys.Four = true)
    (hl : ModalSys.onto .dia .loop = true) (hc : ModalSys.onto .dia .comp = true) {A : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.toView.WfTy (.at (.free t) (A.inst 0 t)))
    (hA : Γ.toView.WfTy (.dia A)) :
    Nonempty (Proof σ Γ [] (WFF.ontoDia Γ ha hT hA)) :=
  have hA' := Tree.WfTy.dia_far Γ.good Γ.here ha.has.2
    (fun b' f hb' => ha.up_comp h4 b' f hb') hA
  completeness fun _ hM hO η hη => Model.sat_ontoDia_of hM.full hη ha hT hA
    (hO.dia_of_comp hTr h4 hl hc Γ.toView A (η.wsem η.ρ₀) hη.arrowW hA ha hA')

/-- ⭐**Strong surjective K for possible objects (naming) is a theorem of strong surjective T with
    strong surjective 5** (T, 5, `onto dia
    loop`, `onto dia eucl`), at every arrow `s → t` of the tree whose converse is one too. -/
theorem Proof.ontoDia_of_eucl (hTr : ModalSys.T = true) (h5 : ModalSys.Five = true)
    (hl : ModalSys.onto .dia .loop = true) (he : ModalSys.onto .dia .eucl = true) {A : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hb : Γ.tree.Arrow t Γ.focus)
    (hT : Γ.toView.WfTy (.at (.free t) (A.inst 0 t))) (hA : Γ.toView.WfTy (.dia A)) :
    Nonempty (Proof σ Γ [] (WFF.ontoDia Γ ha hT hA)) :=
  have hA' := Tree.WfTy.dia_far Γ.good Γ.here ha.has.2
    (fun b' f hb' => hb.up_eucl h5 (Γ.thawed _ Γ.here) b' f hb') hA
  completeness fun _ hM hO η hη => Model.sat_ontoDia_of hM.full hη ha hT hA
    (hO.dia_of_eucl hTr h5 hl he Γ.toView A (η.wsem η.ρ₀) hη.arrowW hA hb hA')

/-- ⭐**Strong surjective K for necessary objects (comprehension) at `□A` is a theorem of strong
    surjective T with strong surjective 4**, for
    necessary objects (T, 4, `onto box loop`, `onto box comp`), at every arrow `s → t`. -/
theorem Proof.ontoBox_of_comp (hTr : ModalSys.T = true) (h4 : ModalSys.Four = true)
    (hl : ModalSys.onto .box .loop = true) (hc : ModalSys.onto .box .comp = true) {A : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.toView.WfTy ((Ty.at (.bnd 0) A).inst 0 t))
    (hB : Γ.toView.WfTy A.boxT) :
    Nonempty (Proof σ Γ [] (WFF.ontoBox Γ ha hT hB)) :=
  have hB' := Tree.WfTy.box_far Γ.good Γ.here ha.has.2
    (fun b' f hb' => ha.up_comp h4 b' f hb') hB
  completeness fun _ hM hO η hη => Model.sat_ontoBox_of hM.full hη ha hT hB
    (hO.box_of_comp hTr h4 hl hc Γ.toView A (η.wsem η.ρ₀) hη.arrowW hB ha hB')

/-- ⭐**Strong surjective K for necessary objects (comprehension) at `□A` is a theorem of strong
    surjective T with strong surjective 5**, for
    necessary objects (T, 5, `onto box loop`, `onto box eucl`), at every arrow `s → t` whose
    converse is one too. -/
theorem Proof.ontoBox_of_eucl (hTr : ModalSys.T = true) (h5 : ModalSys.Five = true)
    (hl : ModalSys.onto .box .loop = true) (he : ModalSys.onto .box .eucl = true) {A : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hb : Γ.tree.Arrow t Γ.focus)
    (hT : Γ.toView.WfTy ((Ty.at (.bnd 0) A).inst 0 t)) (hB : Γ.toView.WfTy A.boxT) :
    Nonempty (Proof σ Γ [] (WFF.ontoBox Γ ha hT hB)) :=
  have hB' := Tree.WfTy.box_far Γ.good Γ.here ha.has.2
    (fun b' f hb' => hb.up_eucl h5 (Γ.thawed _ Γ.here) b' f hb') hB
  completeness fun _ hM hO η hη => Model.sat_ontoBox_of hM.full hη ha hT hB
    (hO.box_of_eucl hTr h5 hl he Γ.toView A (η.wsem η.ρ₀) hη.arrowW hB hb hB')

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
