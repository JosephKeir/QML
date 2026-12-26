import QML.QML_v14_FlagMap

/-!
# QML v14 — the flag map for the strong laws up to restriction

How gluing, pairing and extension (`docs/v14-plan.md` §7.2u, write-up §15) sit among the other
flags.  As in `QML_v14_FlagMap`, "X gives Y" means every model meeting X's conditions meets Y's,
so that by completeness Y's laws are theorems of X; where Y's instances are X's outright, this is
said syntactically too.

**Strong injective X for possible objects gives gluing at X's pairs** (`Model.glueAt_of_inj`):
two possible objects present at `v` with one content there are the same, so either is a common
extension.  So the gluing law is a theorem at every value pair of `k` with `inj dia k` on
(`Proof.glueDia_of_inj`), D's gluing row with `inj dia k` at a supplied kind
(`Proof.glueD_of_inj`), and the lift rows with K's injectivity (`Proof.glueL_of_inj`).

**Gluing gives coherence** (`Model.GlueAt.coherent`): possible objects with one content at a
world of the pair agree wherever both are present, through the common extension.  For necessary
objects, present everywhere, coherence is injectivity; for possible objects it is the necessity
of identity in its varying-domain form.

**D's rows and the lift rows from K's.**  As for the other tables: D's row of each new table is
its row at a pair out of every world (`Kind.Supplied`: K's with D, T's with T, B's with B and D;
`Proof.glueD_of`, `pairD_of`, `extD_of`), and each lift row is K's row under `ν_q`, the lift
pair's new branch being an arrow from the focus (syntactically, `LawInst.glueL_edge`,
`pairL_edge`, `extL_edge`).  So with K's row of a table on, its 4 and 5 rows add nothing, as the
plan expected.

**Pairing with naming at `A` and `B` gives naming at `A × B`** (`Model.ontoAt_prod`,
`Proof.ontoDia_prod`): a pair of contents at `v` is the content of the pair of their possible
objects.  So under pairing naming at products is no extra assumption.

**Extension with naming gives comprehension at `□A`** (`Model.ontoBoxAt_of_ext`,
`Proof.ontoBox_of_ext`): an object at `v` is a possible object's content (naming), which is a
necessary object's value there (extension).  **With strong injective X for necessary objects the
extension is unique** (`Model.ext_unique`).

**The collapse: pairing with strong injective X for possible objects** (`Model.coext_of_pair_inj`,
the problem of write-up §15).  At a pair `(w, v)` of X, possible objects both present at `v` that
have a possible pair are coextensive: the pair's first projection (`Model.diaFst_exists`) has the
pair's extent, where both are, and the first object's content at `v`, so injectivity makes it
the first object.  Hence option B's gluing in place of injectivity.  Stated in models only; a
derivable form would need a formula for "present wherever the other is" and its meaning. -/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Gluing from injectivity, and coherence -/

/-- `⊑` is reflexive. -/
theorem Model.DiaLe.refl {w : M.frame.W} {G : SemTy M.frame.W} (p : M.frame.Pos w G) :
    M.DiaLe p p :=
  fun _ h => ⟨h, rfl⟩

/-- Under `p ⊑ q`, where both are present, their contents agree. -/
theorem Model.DiaLe.cont_eq {w : M.frame.W} {G : SemTy M.frame.W} {p q : M.frame.Pos w G}
    (h : M.DiaLe p q) (u : M.frame.W) (hp : M.ext p u) (hq : M.ext q u) :
    M.cont q u hq = M.cont p u hp :=
  (h u hp).2

/-- ⭐**Strong injective X for possible objects gives gluing at X's pairs**: the two possible
    objects are one, a common extension of both. -/
theorem Model.glueAt_of_inj {k : Kind} (hs : ModalSys.inj .dia k = true) {w v : M.frame.W}
    {G : SemTy M.frame.W} (hk : M.frame.RelK k w v) : M.GlueAt w v G :=
  fun x y hy hx e => by
    obtain rfl := M.cont_injK hs hk hy hx e
    exact ⟨y, Model.DiaLe.refl y, Model.DiaLe.refl y⟩

/-- ⭐**Gluing gives coherence**: possible objects with one content at `v` agree wherever both are
    present. -/
theorem Model.GlueAt.coherent {w v : M.frame.W} {G : SemTy M.frame.W} (hg : M.GlueAt w v G)
    {x y : M.frame.Pos w G} (hy : M.ext y v) (hx : M.ext x v)
    (e : M.cont y v hy = M.cont x v hx) (u : M.frame.W) (hy' : M.ext y u) (hx' : M.ext x u) :
    M.cont y u hy' = M.cont x u hx' :=
  have ⟨_, hyc, hxc⟩ := hg x y hy hx e
  have hc := (hyc u hy').1
  (hyc.cont_eq u hy' hc).symm.trans (hxc.cont_eq u hx' hc)

/-! ## Syntactically: the lift rows are K's under `ν` -/

section Syntax

variable {Γ : Ctx} {k : Kind} {q : Pos} (hl : Γ.tree.LiftK k Γ.focus q)
include hl

/-- ⭐**A lift gluing row's body is an instance of K's gluing row**, at `ν_q`'s new branch. -/
theorem LawInst.glueL_edge (he : ModalSys.glue .edge = true) {A : Ty}
    (hT : (Γ.nu q hl.has).WfTy (.at (.free (Γ.newAt q)) (A.inst 0 (Γ.newAt q))))
    (hA : (Γ.nu q hl.has).WfTy (.dia A)) :
    LawInst (Γ.nu q hl.has) .top (WFF.glueDia (σ := σ) _ (Γ.liftArrow hl) hT hA) :=
  .glue he (Γ.liftArrow hl) hT hA

/-- ⭐**A lift pairing row's body is an instance of K's pairing row.** -/
theorem LawInst.pairL_edge (he : ModalSys.pair .edge = true) {A B : Ty}
    (hA : (Γ.nu q hl.has).WfTy (.dia A)) (hB : (Γ.nu q hl.has).WfTy (.dia B)) :
    LawInst (Γ.nu q hl.has) .top (WFF.pairDia (σ := σ) _ (Γ.liftArrow hl) hA hB) :=
  .pair he (Γ.liftArrow hl) hA hB

/-- ⭐**A lift extension row's body is an instance of K's extension row.** -/
theorem LawInst.extL_edge (he : ModalSys.ext .edge = true) {A : Ty}
    (hA : (Γ.nu q hl.has).WfTy (.dia A)) :
    LawInst (Γ.nu q hl.has) .top (WFF.extDia (σ := σ) _ (Γ.liftArrow hl) hA) :=
  .ext he (Γ.liftArrow hl) hA

end Syntax

/-! ## Naming at products, comprehension at `□A`, uniqueness of extensions -/

/-- ⭐**Pairing with naming at both families gives naming at their product**, at `v`. -/
theorem Model.ontoAt_prod {w v : M.frame.W} {G H : SemTy M.frame.W} (hP : M.PairAt w v G H)
    (hG : ∀ x : M.frame.Dom v (G.inst 0 v), ∃ p : M.frame.Pos w G, ∃ h : M.ext p v,
      M.cont p v h = x)
    (hH : ∀ x : M.frame.Dom v (H.inst 0 v), ∃ p : M.frame.Pos w H, ∃ h : M.ext p v,
      M.cont p v h = x)
    (z : M.frame.Dom v ((SemTy.prod G H).inst 0 v)) :
    ∃ c : M.frame.Pos w (.prod G H), ∃ h : M.ext c v, M.cont c v h = z := by
  obtain ⟨p, hp, ep⟩ := hG z.1
  obtain ⟨q, hq, eq⟩ := hH z.2
  obtain ⟨c, hc, h₁, h₂⟩ := hP.1 p q hq hp
  have hcv := hc v hp hq
  refine ⟨c, hcv, Prod.ext ?_ ?_⟩
  · obtain ⟨_, e⟩ := h₁ v hcv
    exact e.symm.trans ep
  · obtain ⟨_, e⟩ := h₂ v hcv
    exact e.symm.trans eq

/-- ⭐**Extension with naming gives comprehension at `□A`**, at `v`. -/
theorem Model.ontoBoxAt_of_ext {w v : M.frame.W} {G : SemTy M.frame.W} (hE : M.ExtAt w v G)
    (hG : ∀ x : M.frame.Dom v (G.inst 0 v), ∃ p : M.frame.Pos w G, ∃ h : M.ext p v,
      M.cont p v h = x)
    (z : M.frame.Dom w ((SemTy.atB 0 G).inst 0 v)) :
    ∃ n : M.frame.Nec w (.atB 0 G), ∀ h, M.ev n v h = z := by
  obtain ⟨p, hp, ep⟩ := hG z
  obtain ⟨n, hn⟩ := hE p hp
  exact ⟨n, fun h => (hn v h hp).trans ep⟩

/-- ⭐**With strong injective X for necessary objects, extensions are unique**: necessary objects
    whose values extend one possible object present at `v`, `(w, v)` a pair of X, are one. -/
theorem Model.ext_unique {k : Kind} (hs : ModalSys.inj .box k = true) {w v : M.frame.W}
    {G : SemTy M.frame.W} (hk : M.frame.RelK k w v) {x : M.frame.Pos w G} (hx : M.ext x v)
    {n n' : M.frame.Nec w (.atB 0 G)}
    (hn : ∀ u (hu : M.frame.R w u) (hx : M.ext x u), M.ev n u hu = M.cont x u hx)
    (hn' : ∀ u (hu : M.frame.R w u) (hx : M.ext x u), M.ev n' u hu = M.cont x u hx) :
    n = n' :=
  M.ev_injK hs hk ((hn v hk.rel hx).trans (hn' v hk.rel hx).symm)

/-! ## The collapse: pairing with strong injectivity -/

/-- ⭐**In a full model every possible pair of well-formed families has a first projection**:
    a possible object with the pair's extent whose contents are the first components (bind the
    pair to a slot and read `Term.diaFst` of it, `Model.diaProj_val`). -/
theorem Model.diaFst_exists (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A B : Ty}
    (hA : Γ.WfTy (.dia A)) (hB : Γ.WfTy (.dia B))
    (c : M.frame.Pos (η.world Γ.focus) (.prod (η.semB η.ρ₀ A) (η.semB η.ρ₀ B))) :
    ∃ p : M.frame.Pos (η.world Γ.focus) (η.semB η.ρ₀ A),
      (∀ v, M.ext p v ↔ M.ext c v) ∧ ∀ v hp hc, M.cont p v hp = (M.cont c v hc).1 := by
  have hC := Γ.wfTy_diaProd hA hB
  have hf := hη.set (.dia (.prod A B)) hC c
  have hi := Term.interp_eta (σ := σ) _ (.dia (.prod A B)) (.root ⟨Γ.focus, .bnd Γ.sd⟩)
    (Γ.ty_slot _ hC) (hC.mono (Γ.le_bind _ _)) hf
  obtain ⟨⟨p, hp, ep, cp⟩, -⟩ := Model.diaProj_val hM hf _ (c := c) (hi.trans (if_pos rfl))
  exact ⟨p, ep, cp⟩

/-- ⭐**Pairing with strong injective X for possible objects collapses extents** (plan §7.2u, the
    problem of write-up §15): at a pair `(w, v)` of X, possible objects of well-formed families
    both present at `v`, with a possible pair there, are coextensive one way: wherever the first
    is present, so is the second.  The pair's first projection has the pair's extent and, at
    `v`, the first object's content; injectivity makes it the first object. -/
theorem Model.coext_of_pair_inj (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree)
    {k : Kind} (hs : ModalSys.inj .dia k = true) {v : M.frame.W}
    (hk : M.frame.RelK k (η.world Γ.focus) v) {A B : Ty} (hA : Γ.WfTy (.dia A))
    (hB : Γ.WfTy (.dia B))
    (hP : M.PairBinAt (η.world Γ.focus) v (η.semB η.ρ₀ A) (η.semB η.ρ₀ B))
    {x : M.frame.Pos (η.world Γ.focus) (η.semB η.ρ₀ A)}
    {y : M.frame.Pos (η.world Γ.focus) (η.semB η.ρ₀ B)} (hx : M.ext x v) (hy : M.ext y v)
    (u : M.frame.W) (hxu : M.ext x u) : M.ext y u := by
  obtain ⟨c, hc, h₁, h₂⟩ := hP x y hy hx
  obtain ⟨p, ep, cp⟩ := Model.diaFst_exists hM hη hA hB c
  have hcv := hc v hx hy
  have hpv := (ep v).mpr hcv
  obtain ⟨hx', e⟩ := h₁ v hcv
  obtain rfl : p = x := M.cont_injK hs hk hpv hx' ((cp v hpv hcv).trans e.symm)
  exact (h₂ u ((ep u).mp hxu)).1

/-! ## The theorems -/

variable [Countable σ.FuncSyms] [Countable σ.RelSyms] {Γ : Ctx}

/-- ⭐**Gluing is a theorem at the value pairs of strong injective X for possible objects.** -/
theorem Proof.glueDia_of_inj {k : Kind} (hs : ModalSys.inj .dia k = true) {t : Pos}
    (ha : Γ.tree.ArrowK k Γ.focus t) {A : Ty} (hT : Γ.WfTy (.at (.free t) (A.inst 0 t)))
    (hA : Γ.WfTy (.dia A)) :
    Nonempty (Proof σ Γ [] (WFF.glueDia Γ ha.arrow hT hA)) :=
  completeness fun _ hM _ _ hη =>
    (Model.sat_glueDia hM.full hη ha.arrow hT hA).mpr (Model.glueAt_of_inj hs (hη.arrowK ha))

/-- ⭐**D's gluing row is a theorem with strong injective X for possible objects at a supplied
    kind.** -/
theorem Proof.glueD_of_inj {k : Kind} (hk : k.Supplied) (hs : ModalSys.inj .dia k = true)
    {A : Ty} (hT : (Γ.nu Γ.focus Γ.here).WfTy
      (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
    (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A)) :
    Nonempty (Proof σ Γ [] (WFF.serD Γ (WFF.glueDia _ (Γ.arrow_nu Γ.focus Γ.here) hT hA))) :=
  completeness fun _ hM _ η hη =>
    have ⟨_, hv⟩ := hk.relK (η.world Γ.focus)
    Model.sat_serD ⟨_, hv.rel, (Model.sat_glueDia hM.full (hη.push Γ.good Γ.here hv.rel) _ hT
      hA).mpr (Model.glueAt_of_inj hs (Model.relK_push hv))⟩

/-- ⭐**The lift gluing rows are theorems with K's injectivity row for possible objects.** -/
theorem Proof.glueL_of_inj (he : ModalSys.inj .dia .edge = true) {k : Kind} {q : Pos}
    (hl : Γ.tree.LiftK k Γ.focus q) {A : Ty}
    (hT : (Γ.nu q hl.has).WfTy (.at (.free (Γ.newAt q)) (A.inst 0 (Γ.newAt q))))
    (hA : (Γ.nu q hl.has).WfTy (.dia A)) :
    Nonempty (Proof σ Γ [] (.nu q hl.has (WFF.glueDia _ (Γ.liftArrow hl) hT hA))) :=
  completeness fun _ hM _ _ hη => fun _ hu =>
    have hf := hη.push Γ.good hl.has hu
    (Model.sat_glueDia hM.full hf _ hT hA).mpr
      (Model.glueAt_of_inj (k := .edge) he (hf.arrow (Γ.liftArrow hl)))

/-- ⭐**D's gluing row is a theorem** wherever a gluing row has a pair out of every world. -/
theorem Proof.glueD_of {k : Kind} (hk : k.Supplied) (hs : ModalSys.glue k = true) {A : Ty}
    (hT : (Γ.nu Γ.focus Γ.here).WfTy
      (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
    (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A)) :
    Nonempty (Proof σ Γ [] (WFF.serD Γ (WFF.glueDia _ (Γ.arrow_nu Γ.focus Γ.here) hT hA))) :=
  completeness fun _ hM hO η hη =>
    have ⟨_, hv⟩ := hk.relK (η.world Γ.focus)
    have hf := hη.push Γ.good Γ.here hv.rel
    Model.sat_serD ⟨_, hv.rel, (Model.sat_glueDia hM.full hf _ hT hA).mpr
      (hO.glue hs _ A _ hf.arrowW hA (Model.relK_push hv))⟩

/-- ⭐**D's pairing row is a theorem** wherever a pairing row has a pair out of every world. -/
theorem Proof.pairD_of {k : Kind} (hk : k.Supplied) (hs : ModalSys.pair k = true) {A B : Ty}
    (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A)) (hB : (Γ.nu Γ.focus Γ.here).WfTy (.dia B)) :
    Nonempty (Proof σ Γ [] (WFF.serD Γ (WFF.pairDia _ (Γ.arrow_nu Γ.focus Γ.here) hA hB))) :=
  completeness fun _ hM hO η hη =>
    have ⟨_, hv⟩ := hk.relK (η.world Γ.focus)
    have hf := hη.push Γ.good Γ.here hv.rel
    Model.sat_serD ⟨_, hv.rel, (Model.sat_pairDia hM.full hf _ hA hB).mpr
      (hO.pair hs _ A B _ hf.arrowW hA hB (Model.relK_push hv))⟩

/-- ⭐**D's extension row is a theorem** wherever an extension row has a pair out of every
    world. -/
theorem Proof.extD_of {k : Kind} (hk : k.Supplied) (hs : ModalSys.ext k = true) {A : Ty}
    (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A)) :
    Nonempty (Proof σ Γ [] (WFF.serD Γ (WFF.extDia _ (Γ.arrow_nu Γ.focus Γ.here) hA))) :=
  completeness fun _ hM hO η hη =>
    have ⟨_, hv⟩ := hk.relK (η.world Γ.focus)
    have hf := hη.push Γ.good Γ.here hv.rel
    Model.sat_serD ⟨_, hv.rel, (Model.sat_extDia hM.full hf _ hA).mpr
      (hO.ext hs _ A _ hf.arrowW hA (Model.relK_push hv))⟩

/-- ⭐**Under pairing, naming at `A` and at `B` gives naming at `A × B`**, at a value pair of the
    pairing row. -/
theorem Proof.ontoDia_prod {k : Kind} (hs : ModalSys.pair k = true) {t : Pos}
    (ha : Γ.tree.ArrowK k Γ.focus t) {A B : Ty} (hTA : Γ.WfTy (.at (.free t) (A.inst 0 t)))
    (hTB : Γ.WfTy (.at (.free t) (B.inst 0 t))) (hA : Γ.WfTy (.dia A))
    (hB : Γ.WfTy (.dia B)) :
    Nonempty (Proof σ Γ [] ((WFF.ontoDia Γ ha.arrow hTA hA).imp
      ((WFF.ontoDia Γ ha.arrow hTB hB).imp (WFF.ontoDia (A := .prod A B) Γ ha.arrow
        (.at ha.arrow (.prod (Tree.WfTy.at_inv hTA).2 (Tree.WfTy.at_inv hTB).2))
        (Γ.wfTy_diaProd hA hB))))) :=
  completeness fun _ hM hO _ hη hnA hnB =>
    Model.sat_ontoDia_of hM.full hη ha.arrow _ _
      (Model.ontoAt_prod (hO.pair hs Γ A B _ hη.arrowW hA hB (hη.arrowK ha))
        (Model.dia_of_sat hM.full hη ha.arrow hTA hA hnA)
        (Model.dia_of_sat hM.full hη ha.arrow hTB hB hnB))

/-- ⭐**Under extension, naming at `A` gives comprehension at `□A`**, at a value pair of the
    extension row. -/
theorem Proof.ontoBox_of_ext {k : Kind} (hs : ModalSys.ext k = true) {t : Pos}
    (ha : Γ.tree.ArrowK k Γ.focus t) {A : Ty} (hT : Γ.WfTy (.at (.free t) (A.inst 0 t)))
    (hA : Γ.WfTy (.dia A)) :
    Nonempty (Proof σ Γ [] ((WFF.ontoDia Γ ha.arrow hT hA).imp
      (WFF.ontoBox (B := .at (.bnd 0) A) Γ ha.arrow hT (Γ.wfTy_boxT hA)))) :=
  completeness fun _ hM hO _ hη hn =>
    Model.sat_ontoBox_of (B := .at (.bnd 0) A) hM.full hη ha.arrow hT _
      (Model.ontoBoxAt_of_ext (hO.ext hs Γ A _ hη.arrowW hA (hη.arrowK ha))
        (Model.dia_of_sat hM.full hη ha.arrow hT hA hn))

end V14
