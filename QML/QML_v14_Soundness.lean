import QML.QML_v14_SemEqH
import QML.QML_v14_Onto

/-!
# QML v14 — soundness of natural deduction on trees

⭐`Proof.sound`: in a full model (every term has a value, `Model.Full`) with the strong laws'
conditions over types (`Model.Laws`), every environment that fits the judgment's tree and
satisfies its hypotheses satisfies its conclusion.  The hypotheses' trees lie within the
judgment's, which every rule keeps (premises only grow the tree, and `use` checks it).  So a new
branch or a new root is read by no hypothesis.

* weakening is a move along the identity (`sat_wk`);
* `∀`/`∃` at an entry: the substitution lemma (`sat_inst`); at a fresh root, `sat_instFresh`;
* `ν`-introduction: the new branch goes to any successor; `ν`-elimination: the move to `l` is an
  arrow of the frame, and the graft reads as the environment with the branch sent to `l`
  (`Env.along_nuE`, `sat_move`);
* `◇⁰`: opened contents are present (`Env.Fits.opened`), and presence opens;
* `D_open`: the new branch goes to a successor the frame gives (`Frame.serial`);
* `law`: `≡` means identity (`sat_eqH`); injectivity is the frame's (`Model.ev_injK`, …), and the
  onto axioms' witnesses are `Model.Laws`'s, read through η-expansions (`Term.interp_eta`).

The lemmas are in `QML_v14_SoundBase`.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Injectivity -/

/-- ⭐**A box onto axiom holds where its preimages exist** (`Model.box_of_sat`'s converse). -/
theorem Model.sat_ontoBox_of (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {B : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (B.inst 0 t))
    (hB : Γ.WfTy (.nu B))
    (P : ∀ x : M.frame.Dom (η.world Γ.focus)
        ((η.semB η.ρ₀ B).inst 0 (η.world t)),
      ∃ y : M.frame.Nec (η.world Γ.focus)
        (η.semB η.ρ₀ B),
        ∀ h, M.ev y (η.world t) h = x) :
    sat η (WFF.ontoBox (σ := σ) Γ ha hT hB) := by
  intro x
  have hf₁ := hη.set (B.inst 0 t) hT x
  set η₁ := η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩ with hη₁
  have hfit₁ : η₁.Fits Γ.tree := hf₁.anti (Γ.le_bind _ hT)
  have ex : η.sem (B.inst 0 t) = (η.semB η.ρ₀ B).inst 0 (η.world t) := η.sem_inst_semB B t
  obtain ⟨y, hy⟩ := P (cast (congrArg _ ex) x)
  refine ⟨y, ?_⟩
  have hf₂ := hf₁.set (Γ := Γ.bind (B.inst 0 t) hT) (.nu B) (hB.mono (Γ.le_bind _ hT)) y
  rw [sat_eqH hM _ hf₂, Term.interp_eta _ _ _ _ _ hf₂, Term.interp_eta _ _ _ _ _ hf₂]
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠ ⟨Γ.focus, .bnd (Γ.bind (B.inst 0 t) hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  have hR : M.frame.R (η₁.world Γ.focus) (η₁.world t) := hη.arrow ha
  set η₂ := η₁.set ⟨(Γ.bind (B.inst 0 t) hT).focus, .bnd (Γ.bind (B.inst 0 t) hT).sd⟩
    ⟨η₁.world (Γ.bind (B.inst 0 t) hT).focus,
      η₁.sem (.nu B), y⟩ with hη₂
  have gO : η₂.root ⟨Γ.focus, .bnd (Γ.bind (B.inst 0 t) hT).sd⟩ = some ⟨η₁.world Γ.focus,
    η₁.sem (.nu B), y⟩ := if_pos rfl
  have gN : η₂.root ⟨Γ.focus, .bnd Γ.sd⟩ = some ⟨_, _, x⟩ := (if_neg hne).trans (if_pos rfl)
  simp only [Env.get, gO, gN, Option.bind_some]
  erw [M.stepObj_app η₂.world y t hR, hy hR]
  exact congrArg some (Frame.Obj.mk_cast ex x)

/-- ⭐**A dia onto axiom holds where its possible objects exist** (`Model.dia_of_sat`'s
    converse). -/
theorem Model.sat_ontoDia_of (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (.at (.free t) (A.inst 0 t)))
    (hA : Γ.WfTy (.dia A))
    (P : ∀ x : M.frame.Dom (η.world t) ((η.semB η.ρ₀ A).inst 0 (η.world t)),
      ∃ p : M.frame.Pos (η.world Γ.focus) (η.semB η.ρ₀ A),
        ∃ h : M.ext p (η.world t), M.cont p (η.world t) h = x) :
    sat η (WFF.ontoDia (σ := σ) Γ ha hT hA) := by
  intro x
  have hf₁ := hη.set _ hT x
  set η₁ := η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩ with hη₁
  have hfit₁ : η₁.Fits Γ.tree := hf₁.anti (Γ.le_bind _ hT)
  have ex : η.sem (A.inst 0 t) = (η.semB η.ρ₀ A).inst 0 (η.world t) := η.sem_inst_semB A t
  let x' : M.frame.Dom (η.world t) (η.sem (A.inst 0 t)) := x
  obtain ⟨p, hp, hpx⟩ := P (cast (congrArg _ ex) x')
  refine ⟨p, ?_⟩
  have hf₂ := hf₁.set (Γ := Γ.bind (.at (.free t) (A.inst 0 t)) hT) (.dia A)
    (hA.mono (Γ.le_bind _ hT)) p
  have hne : (⟨Γ.focus, .bnd Γ.sd⟩ : Root) ≠
      ⟨Γ.focus, .bnd (Γ.bind (.at (.free t) (A.inst 0 t)) hT).sd⟩ := by
    rw [Ctx.sd_bind]
    intro e
    injection e with _ e
    injection e with e
    omega
  set η₂ := η₁.set ⟨(Γ.bind (.at (.free t) (A.inst 0 t)) hT).focus,
      .bnd (Γ.bind (.at (.free t) (A.inst 0 t)) hT).sd⟩
    ⟨η₁.world (Γ.bind (.at (.free t) (A.inst 0 t)) hT).focus,
      η₁.sem (.dia A), p⟩ with hη₂
  have gO : η₂.root ⟨Γ.focus, .bnd (Γ.bind (.at (.free t) (A.inst 0 t)) hT).sd⟩ =
    some ⟨η₁.world Γ.focus, η₁.sem (.dia A), p⟩ := if_pos rfl
  have gN : η₂.root ⟨Γ.focus, .bnd Γ.sd⟩ = some ⟨_, _, x⟩ := (if_neg hne).trans (if_pos rfl)
  have gC : η₂.get (Γ.contO hT t) =
      some ⟨η.world t, _, M.cont p (η.world t) hp⟩ := by
    simp only [Env.get, gO, Option.bind_some]
    exact M.stepObj_dia η₂.world p t hp
  have gS : η₂.get (.step Γ.slotN (.at t)) =
      some ⟨η.world t, η.sem (A.inst 0 t), x'⟩ := by
    simp only [Env.get, gN, Option.bind_some]
    rfl
  have hs₂ : (η₂.get (Γ.contO hT t)).isSome := by rw [gC]; rfl
  refine ⟨hs₂, ?_⟩
  have hf₃ := hf₂.openW hs₂
  rw [sat_eqH hM _ hf₃, Term.interp_eta _ _ _ _ _ hf₃, Term.interp_eta _ _ _ _ _ hf₃, gC, gS]
  erw [hpx]
  exact congrArg some (Frame.Obj.mk_cast ex x')

/-- ⭐**D's rows hold where the strong laws' conditions give their successor.** -/
theorem Model.sat_serD {Γ : Ctx} {η : Env M} {φ : WFF σ (Γ.nu Γ.focus Γ.here)}
    (h : ∃ v, M.frame.R (η.world Γ.focus) v ∧ sat (η.push (Γ.newAt Γ.focus) v) φ) :
    sat η (WFF.serD Γ φ) := by
  obtain ⟨v, hv, hφ⟩ := h
  exact fun hn => hn v hv hφ

/-- D's successor, pushed: the focus keeps its world. -/
theorem Env.world_push_newAt (η : Env M) (Γ : Ctx) (v : M.frame.W) :
    (η.push (Γ.newAt Γ.focus) v).world Γ.focus = η.world Γ.focus :=
  if_neg (Γ.ne_newAt Γ.here Γ.focus)

/-- D's successor, pushed: a body means what it means with the new branch sent to `v`. -/
theorem Env.semB_push_newAt (η : Env M) (Γ : Ctx) (v : M.frame.W) (B : Ty) :
    SemTy.ofTyK (RefMap.upd (η.wsem η.ρ₀) (Γ.newAt Γ.focus) v) 1 B =
      (η.push (Γ.newAt Γ.focus) v).semB (η.push (Γ.newAt Γ.focus) v).ρ₀ B := by
  change _ = SemTy.ofTyK
    ((η.push (Γ.newAt Γ.focus) v).wsem (η.push (Γ.newAt Γ.focus) v).ρ₀) 1 _
  rw [Env.wsem_push η (List.cons_ne_nil _ _) v]

/-- A new branch at any place, pushed: a body means what it means with the branch sent to `v`. -/
theorem Env.semB_push_newAt' (η : Env M) (Γ : Ctx) (m : Pos) (v : M.frame.W) (B : Ty) :
    SemTy.ofTyK (RefMap.upd (η.wsem η.ρ₀) (Γ.newAt m) v) 1 B =
      (η.push (Γ.newAt m) v).semB (η.push (Γ.newAt m) v).ρ₀ B := by
  change _ = SemTy.ofTyK
    ((η.push (Γ.newAt m) v).wsem (η.push (Γ.newAt m) v).ρ₀) 1 _
  rw [Env.wsem_push η (List.cons_ne_nil _ _) v]

/-- ⭐**The `liftB` law holds wherever agreement at every successor of `t` makes necessary objects
    the same**: by the lift's own injectivity (`ev_liftK`, in `sat_law`), or by K's with D
    (`QML_v14_FlagMap`). -/
theorem Model.sat_liftB_of (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {k : Kind}
    {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t) {B : Ty} (x y : Term σ Γ (.nu B))
    (hinj : ∀ {G : SemTy M.frame.W} {a b : M.frame.Nec (η.world Γ.focus) G},
      (∀ u (hu : M.frame.R (η.world Γ.focus) u), M.frame.R (η.world t) u →
        M.ev a u hu = M.ev b u hu) → a = b)
    (h : sat η (.nu t hl.has ((WFF.eqHNu x y).move
      (Γ.liftE Γ.focus Γ.here hl.has (Γ.liftArrow hl))))) :
    sat η (WFF.eqH (.nu B) x y) := by
  rw [sat_eqH hM _ hη]
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hM _ _ x η hη)
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (hM _ _ y η hη)
  rw [Term.interp_nu η x] at ho ⊢
  rw [Term.interp_nu η y] at ho' ⊢
  obtain ⟨n, rfl, hn⟩ := Model.nuVal_some ho
  obtain ⟨n', rfl, hn'⟩ := Model.nuVal_some ho'
  have e : n = n' := hinj fun u hv hu => by
    have h₁ := h u hu
    rw [sat_move (Γ.liftE _ _ hl.has (Γ.liftArrow hl)) _
      (Env.along_liftE η Γ _ Γ.here _ u)] at h₁
    rw [sat_eqH hM _ (hη.push Γ.good Γ.here hv)] at h₁
    have e₁ : Term.interp (η.push (Γ.newAt Γ.focus) u) x.nuBody = _ := hn _ hv
    have e₂ : Term.interp (η.push (Γ.newAt Γ.focus) u) y.nuBody = _ := hn' _ hv
    rw [e₁, e₂] at h₁
    exact Frame.Obj.mk_inj (Option.some.inj h₁)
  rw [ho, ho', e]

/-- ⭐**The strong laws are sound**: agreement at `t` is agreement everywhere, by the frame's
    injective maps; the onto axioms hold by `Model.Laws`. -/
theorem sat_law (hM : M.Full) (hO : M.Laws) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree)
    {pre post : WFF σ Γ}
    (hL : LawInst Γ pre post) (h : sat η pre) : sat η post := by
  cases hL with
  | box hs ha x y =>
    have hv : M.frame.R (η.world Γ.focus) (η.world _) := hη.arrow ha.arrow
    rw [sat_move (Γ.nuE _ _ ha.arrow) _ (Env.along_nuE η Γ _ _ _)] at h
    rw [sat_eqH hM _ (hη.push Γ.good Γ.here hv)] at h
    rw [sat_eqH hM _ hη]
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hM _ _ x η hη)
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (hM _ _ y η hη)
    rw [Term.interp_nu η x] at ho ⊢
    rw [Term.interp_nu η y] at ho' ⊢
    obtain ⟨n, rfl, hn⟩ := Model.nuVal_some ho
    obtain ⟨n', rfl, hn'⟩ := Model.nuVal_some ho'
    have e₁ : Term.interp (η.push (Γ.newAt Γ.focus) (η.world _)) x.nuBody = _ := hn _ hv
    have e₂ : Term.interp (η.push (Γ.newAt Γ.focus) (η.world _)) y.nuBody = _ := hn' _ hv
    rw [e₁, e₂] at h
    have e := Frame.Obj.mk_inj (Option.some.inj h)
    rw [ho, ho', M.ev_injK hs (hη.arrowK ha) e]
  | dia hs ha x y =>
    have hv : M.frame.R (η.world Γ.focus) (η.world _) := hη.arrow ha.arrow
    rw [sat_move (Γ.nuE _ _ ha.arrow) _ (Env.along_nuE η Γ _ _ _)] at h
    simp only [sat] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    have fit : (η.push Γ.c (η.world _)).Fits
        (Γ.diaXXCtx _ _ x.diaHeld_ty y.diaHeld_ty).tree :=
      ((hη.push Γ.good Γ.here hv).openW (y := Γ.cont x.diaHeld) h₁).openW
        (y := Γ.cont y.diaHeld) h₂
    rw [sat_eqH hM _ fit, Term.interp_wkTo, Term.interp_wkTo] at h₃
    rw [sat_eqH hM _ hη]
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hM _ _ x η hη)
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (hM _ _ y η hη)
    rw [Term.interp_dia η x] at ho ⊢
    rw [Term.interp_dia η y] at ho' ⊢
    obtain ⟨q, rfl, eq, iq⟩ := Model.diaVal_some ho
    obtain ⟨q', rfl, eq', iq'⟩ := Model.diaVal_some ho'
    have hq₁ : M.ext q (η.world _) := (eq _).mpr ⟨hv, h₁⟩
    have hq₂ : M.ext q' (η.world _) := (eq' _).mpr ⟨hv, h₂⟩
    have e := Frame.Obj.mk_inj (Option.some.inj ((iq _ hq₁).symm.trans (h₃.trans (iq' _ hq₂))))
    rw [ho, ho', M.cont_injK hs (hη.arrowK ha) hq₁ hq₂ e]
  | liftB hs hl x y =>
    have hk := hη.liftK hl
    exact Model.sat_liftB_of hM hη hl x y (fun hab => M.ev_liftK hs hk fun u hu =>
      hab u (hk.succ hu) hu) h
  | @liftD k hs t hl A x y =>
    have hk := hη.liftK hl
    rw [sat_eqH hM _ hη]
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hM _ _ x η hη)
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (hM _ _ y η hη)
    rw [Term.interp_dia η x] at ho ⊢
    rw [Term.interp_dia η y] at ho' ⊢
    obtain ⟨q, rfl, eq, iq⟩ := Model.diaVal_some ho
    obtain ⟨q', rfl, eq', iq'⟩ := Model.diaVal_some ho'
    have body : ∀ u, M.frame.R (η.world t) u → sat (η.push Γ.c u) (WFF.eqHDiaNu x y) :=
      fun u hu => by
        have h₁ := h u hu
        rwa [sat_move (Γ.liftE _ _ hl.has (Γ.liftArrow hl)) _
          (Env.along_liftE η Γ _ Γ.here _ u)] at h₁
    have e : q = q' := by
      refine M.cont_liftK hs hk (fun u hu => ?_) (fun u hu hq₁ hq₂ => ?_)
      · have hv := hk.succ hu
        have hb := body u hu
        simp only [sat, and_true] at hb
        rw [eq, eq']
        exact ⟨fun ⟨_, h₁⟩ => ⟨hv, (hb (.inl h₁)).2.1⟩,
          fun ⟨_, h₂⟩ => ⟨hv, (hb (.inr h₂)).1⟩⟩
      · have hv := hk.succ hu
        have hb := body u hu
        simp only [sat, and_true] at hb
        obtain ⟨h₁, h₂, h₃⟩ := hb (.inl ((eq u).mp hq₁).2)
        have fit : (η.push Γ.c u).Fits
            (Γ.diaXXCtx _ _ x.diaHeld_ty y.diaHeld_ty).tree :=
          ((hη.push Γ.good Γ.here hv).openW (y := Γ.cont x.diaHeld) h₁).openW
            (y := Γ.cont y.diaHeld) h₂
        rw [sat_eqH hM _ fit, Term.interp_wkTo, Term.interp_wkTo] at h₃
        exact Frame.Obj.mk_inj (Option.some.inj ((iq _ hq₁).symm.trans (h₃.trans (iq' _ hq₂))))
    rw [ho, ho', e]
  | @ontoBox k hs t ha B hT hB =>
    exact Model.sat_ontoBox_of hM hη ha.arrow hT hB fun x => hO.box_env hs hη hB (hη.arrowK ha) x
  | @ontoDia k hs t ha A hT hA =>
    exact Model.sat_ontoDia_of hM hη ha.arrow hT hA fun x => hO.dia_env hs hη hA (hη.arrowK ha) x
  | @ontoBoxD hD hs B hT hB =>
    obtain ⟨v, hv, hP⟩ := hO.boxD hD hs Γ B (η.wsem η.ρ₀) hη.arrowW hB
    refine Model.sat_serD ⟨v, hv, Model.sat_ontoBox_of hM (hη.push Γ.good Γ.here hv) _ hT hB
      fun x => ?_⟩
    exact Model.box_transfer (η.world_push_newAt Γ v).symm (if_pos rfl).symm
      (η.semB_push_newAt Γ v B) hP x
  | @ontoDiaD hD hs A hT hA =>
    obtain ⟨v, hv, hP⟩ := hO.diaD hD hs Γ A (η.wsem η.ρ₀) hη.arrowW hA
    refine Model.sat_serD ⟨v, hv, Model.sat_ontoDia_of hM (hη.push Γ.good Γ.here hv) _ hT hA
      fun x => ?_⟩
    exact Model.dia_transfer (η.world_push_newAt Γ v).symm (if_pos rfl).symm
      (η.semB_push_newAt Γ v A) hP x
  | @injBoxD hD hs B hT hB =>
    obtain ⟨v, hv, hP⟩ := hO.injBoxD hD hs Γ B (η.wsem η.ρ₀) hη.arrowW hB
    have hf := hη.push Γ.good Γ.here hv
    refine Model.sat_serD ⟨v, hv, (Model.sat_injBox hM hf _ hT hB).mpr ?_⟩
    exact Model.injB_transfer (η.world_push_newAt Γ v).symm (if_pos rfl).symm
      (η.semB_push_newAt Γ v B) hv _ hP
  | @injDiaD hD hs A hT hA =>
    obtain ⟨v, hv, hP⟩ := hO.injDiaD hD hs Γ A (η.wsem η.ρ₀) hη.arrowW hA
    have hf := hη.push Γ.good Γ.here hv
    refine Model.sat_serD ⟨v, hv, (Model.sat_injDia hM hf _ hT hA).mpr ?_⟩
    exact Model.injD_transfer (η.world_push_newAt Γ v).symm (if_pos rfl).symm
      (η.semB_push_newAt Γ v A) hP
  | @ontoLiftB hs t hl A hT hB =>
    exact (Model.sat_ontoLiftB hM hη hl hT hB).mpr fun x => hO.liftB_env hs hη hl hT hB x
  | @ontoLiftD hs t hl A hT hA =>
    exact (Model.sat_ontoLiftD hM hη hl hT hA).mpr fun x => hO.liftD_env hs hη hl hT hA x
  | @ontoLiftBE hs s hl A hT hU =>
    exact (Model.sat_ontoLiftBE hM hη hl hT hU).mpr fun x => hO.liftBE_env hs hη hl hT hU x
  | @ontoLiftDE hs s hl A hT hU =>
    exact (Model.sat_ontoLiftDE hM hη hl hT hU).mpr fun x => hO.liftDE_env hs hη hl hT hU x
  | @glue k hs t ha A hT hA =>
    exact (Model.sat_glueDia hM hη ha.arrow hT hA).mpr
      (hO.glue hs Γ A (η.wsem η.ρ₀) hη.arrowW hA (hη.arrowK ha))
  | @glueD hD hs A hT hA =>
    obtain ⟨v, hv, hP⟩ := hO.glueD hD hs Γ A (η.wsem η.ρ₀) hη.arrowW hA
    have hf := hη.push Γ.good Γ.here hv
    refine Model.sat_serD ⟨v, hv, (Model.sat_glueDia hM hf _ hT hA).mpr ?_⟩
    exact Model.glue_transfer (η.world_push_newAt Γ v).symm (if_pos rfl).symm
      (η.semB_push_newAt Γ v A) hP
  | @glueL k hs q hl A hT hA =>
    intro u hu
    have hf := hη.push Γ.good hl.has hu
    refine (Model.sat_glueDia hM hf _ hT hA).mpr ?_
    exact Model.glue_transfer (if_neg (Γ.ne_newAt Γ.here q)).symm (if_pos rfl).symm
      (η.semB_push_newAt' Γ q u A) (hO.glueL hs Γ A (η.wsem η.ρ₀) hη.arrowW hl hA u hu)
  | @pair k hs t ha A B hA hB =>
    exact (Model.sat_pairDia hM hη ha.arrow hA hB).mpr
      (hO.pair hs Γ A B (η.wsem η.ρ₀) hη.arrowW hA hB (hη.arrowK ha))
  | @pairD hD hs A B hA hB =>
    obtain ⟨v, hv, hP⟩ := hO.pairD hD hs Γ A B (η.wsem η.ρ₀) hη.arrowW hA hB
    have hf := hη.push Γ.good Γ.here hv
    refine Model.sat_serD ⟨v, hv, (Model.sat_pairDia hM hf _ hA hB).mpr ?_⟩
    exact Model.pair_transfer (η.world_push_newAt Γ v).symm (if_pos rfl).symm
      (η.semB_push_newAt Γ v A) (η.semB_push_newAt Γ v B) hP
  | @pairL k hs q hl A B hA hB =>
    intro u hu
    have hf := hη.push Γ.good hl.has hu
    refine (Model.sat_pairDia hM hf _ hA hB).mpr ?_
    exact Model.pair_transfer (if_neg (Γ.ne_newAt Γ.here q)).symm (if_pos rfl).symm
      (η.semB_push_newAt' Γ q u A) (η.semB_push_newAt' Γ q u B)
      (hO.pairL hs Γ A B (η.wsem η.ρ₀) hη.arrowW hl hA hB u hu)
  | @ext k hs t ha A hA =>
    exact (Model.sat_extDia hM hη ha.arrow hA).mpr
      (hO.ext hs Γ A (η.wsem η.ρ₀) hη.arrowW hA (hη.arrowK ha))
  | @extD hD hs A hA =>
    obtain ⟨v, hv, hP⟩ := hO.extD hD hs Γ A (η.wsem η.ρ₀) hη.arrowW hA
    have hf := hη.push Γ.good Γ.here hv
    refine Model.sat_serD ⟨v, hv, (Model.sat_extDia hM hf _ hA).mpr ?_⟩
    exact Model.ext_transfer (η.world_push_newAt Γ v).symm (if_pos rfl).symm
      (η.semB_push_newAt Γ v A) hP
  | @extL k hs q hl A hA =>
    intro u hu
    have hf := hη.push Γ.good hl.has hu
    refine (Model.sat_extDia hM hf _ hA).mpr ?_
    exact Model.ext_transfer (if_neg (Γ.ne_newAt Γ.here q)).symm (if_pos rfl).symm
      (η.semB_push_newAt' Γ q u A) (hO.extL hs Γ A (η.wsem η.ρ₀) hη.arrowW hl hA u hu)

/-! ## Soundness -/

/-- ⭐⭐**Soundness**, for full models with the strong laws' conditions: a proof's conclusion holds
    in every environment fitting its board where its hypotheses do. -/
theorem Pf.sound (hM : M.Full) (hO : M.Laws) {B : Board} {p : Pos} {hp : B.tree.Has p}
    {H : List (HypOn σ B)} {φ : WFF σ (B.at p hp)} (q : Pf σ B p hp H φ) :
    ∀ η : Env M, η.Fits B.tree → (∀ x ∈ H, sat η x.fml) → sat η φ := by
  induction q with
  | ax hm =>
      intro η _ hH
      exact hH _ hm
  | @use B p hp Γ' H H' h S φ _ ihS ih =>
      intro η hη hH
      refine (sat_wk h _ η).mpr (ih η (hη.anti h.tree) fun x hx => ?_)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      exact (sat_wk _ _ η).mp (ihS i x hi η hη hH)
  | top_intro => intros; trivial
  | bot_elim hq φ _ ih =>
      intro η hη hH
      exact (ih η hη hH).elim
  | and_intro _ _ ih₁ ih₂ =>
      intro η hη hH
      exact ⟨ih₁ η hη hH, ih₂ η hη hH⟩
  | and_elim1 _ ih => intro η hη hH; exact (ih η hη hH).1
  | and_elim2 _ ih => intro η hη hH; exact (ih η hη hH).2
  | or_intro1 ψ _ ih => intro η hη hH; exact Or.inl (ih η hη hH)
  | or_intro2 φ _ ih => intro η hη hH; exact Or.inr (ih η hη hH)
  | or_elim _ _ _ ih ih₁ ih₂ =>
      intro η hη hH
      rcases ih η hη hH with h | h
      · exact ih₁ η hη (sat_cons h hH)
      · exact ih₂ η hη (sat_cons h hH)
  | imp_intro _ ih =>
      intro η hη hH hφ
      exact ih η hη (sat_cons hφ hH)
  | imp_elim _ _ ih₁ ih₂ =>
      intro η hη hH
      exact ih₁ η hη hH (ih₂ η hη hH)
  | lem φ => intros; exact Classical.em _
  | @all_intro B p hp H T hT φ _ ih =>
      intro η hη hH x
      have ag := Env.agree_newRoot η (B.at p hp) ⟨_, _, x⟩
      have h1 := ih _ (hη.addEntry T hT x)
        (sat_hypsWk ((B.at p hp).inc_addEntry T hT) (hyps_agree ag hH))
      exact (sat_instFresh hM hη φ x).mp h1
  | @all_elim B p hp H T hT φ t _ ih =>
      intro η hη hH
      obtain ⟨x, hx⟩ := SubE.val_typed hM hη (t.ent_fits (.refl _))
      exact (sat_inst hM hη φ t hx).mpr (ih η hη hH x)
  | @ex_intro B p hp H T hT φ t _ ih =>
      intro η hη hH
      obtain ⟨x, hx⟩ := SubE.val_typed hM hη (t.ent_fits (.refl _))
      exact ⟨x, (sat_inst hM hη φ t hx).mp (ih η hη hH)⟩
  | @ex_elim B p hp H T hT φ χ _ _ ih₁ ih₂ =>
      intro η hη hH
      obtain ⟨x, hx⟩ := ih₁ η hη hH
      have ag := Env.agree_newRoot η (B.at p hp) ⟨_, _, x⟩
      have h2 := ih₂ _ (hη.addEntry T hT x)
        (sat_cons ((sat_instFresh hM hη φ x).mpr hx)
          (sat_hypsWk ((B.at p hp).inc_addEntry T hT) (hyps_agree ag hH)))
      rw [sat_wk] at h2
      exact (sat_agree χ ag).mpr h2
  | eq_intro t =>
      intro η hη _
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hM _ _ t η hη)
      exact ⟨o, ho, ho⟩
  | @eq_elim B p hp H φ s t _ _ ih₁ ih₂ =>
      intro η hη hH
      obtain ⟨o, hs, ht⟩ := ih₁ η hη hH
      exact (sat_inst hM hη φ t ht).mpr ((sat_inst hM hη φ s hs).mp (ih₂ η hη hH))
  | @nu_intro B p hp H m hm φ _ ih =>
      intro η hη hH v hv
      exact ih _ (hη.push B.good hm hv)
        (sat_hypsWk ((B.at p hp).inc_nu m hm)
          (hyps_agree (Env.Agree.push_self η ((B.at p hp).not_has_bd m) v) hH))
  | @nu_elim B p hp H m hm φ l ha _ ih =>
      intro η hη hH
      rw [sat_move ((B.at p hp).nuE m hm ha) φ (Env.along_nuE η (B.at p hp) m hm l)]
      exact ih η hη hH _ (hη.arrow ha)
  | goto_intro _ ih => intro η hη hH; exact ih η hη hH
  | goto_elim _ ih => intro η hη hH; exact ih η hη hH
  | @opn_intro B p hp H y hy ho φ _ ih =>
      intro η hη hH
      exact ⟨hη.opened y ho, ih η (hη.openW (hη.opened y ho))
        (sat_hypsWk ((B.at p hp).inc_openW y hy) hH)⟩
  | @opn_elim B p hp H y hy φ χ _ _ ih₁ ih₂ =>
      intro η hη hH
      obtain ⟨hy', hφ⟩ := ih₁ η hη hH
      have h2 := ih₂ η (hη.openW hy')
        (sat_cons hφ (sat_hypsWk ((B.at p hp).inc_openW y hy) hH))
      exact (sat_wk _ χ η).mp h2
  | @D_open B p hp H hD m hm χ _ ih =>
      intro η hη hH
      obtain ⟨v, hv⟩ := M.frame.serial hD (η.world m)
      have ag := Env.Agree.push_self η ((B.at p hp).not_has_bd m) v
      have h := ih _ (hη.push B.good hm hv)
        (sat_hypsWk ((B.at p hp).inc_nu m hm) (hyps_agree ag hH))
      rw [sat_wk] at h
      exact (sat_agree χ ag).mpr h
  | law hL _ ih =>
      intro η hη hH
      exact sat_law hM hO hη hL (ih η hη hH)

/-- ⭐**Soundness at a context**: a proof's conclusion holds wherever its hypotheses do. -/
theorem Proof.sound (hM : M.Full) (hO : M.Laws) {Γ : Ctx} {H : List (HypAt σ Γ)} {φ : WFF σ Γ}
    (p : Proof σ Γ H φ) (η : Env M) (hη : η.Fits Γ.tree) (hH : ∀ x ∈ H, sat η x.fml) :
    sat η φ :=
  Pf.sound hM hO p η hη hH

end V14
