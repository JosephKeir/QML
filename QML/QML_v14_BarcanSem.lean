import QML.QML_v14_Barcan
import QML.QML_v14_FlagMap

/-!
# QML v14 — the Barcan forms, semantically

Plan §8 item 1; write-up §12.  The Barcan forms checked in models and turned into theorems by
completeness, as the user decided (2026-12-16).  Metatheory: classical.  The forms themselves are
in the proof library (`QML_v14_Barcan`), with the syntactic derivations for necessary objects in
K and B (`Proof.cbfBox`, `Proof.bfBox`, `Proof.bfBoxB`).

**Possible objects** (`WFF.cbfDia`, `WFF.bfDia`):
* the converse form is a theorem of K (`Proof.cbfDia`): a possible object present at a
  successor gives its content there as the witness;
* the possibilist form holds wherever possible objects name every object at every successor
  (`Model.sat_bfDia_of`).  So it is a theorem of K with strong surjective K for possible objects
  (naming, `Proof.bfDia`), under B with strong surjective B for possible objects (`Proof.bfDiaB`:
  with B every arrow is a value pair of B), and with strong surjective T and strong surjective 4
  or 5 for possible objects (`Proof.bfDia_of_comp`, `bfDia_of_eucl`; write-up §11.4).

**Necessary objects** (`WFF.bfBox`): the Barcan form holds wherever necessary objects comprehend
every object at every successor (`Model.sat_bfBox_of`, strong surjective K for necessary objects,
comprehension), so with strong surjective T and strong surjective 4 or 5 for necessary objects
(`Proof.bfBox_of_comp`, `bfBox_of_eucl`).

⚠ The S4/S5 theorems carry write-up §11.4's caveat as a hypothesis: the type well formed at
`□`'s branch as well as at the focus; the S5 ones also take the arrow back from `□`'s branch.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## `◇` and the two sides -/

/-- ⭐**`◇ψ` holds just when `ψ` holds at some successor**, `□`'s branch sent there. -/
theorem Model.sat_dia_iff {Γ : Ctx} {η : Env M} (ψ : WFF σ (WFF.boxCtx Γ)) :
    sat η (WFF.dia ψ) ↔ ∃ v, M.frame.R (η.world Γ.focus) v ∧ sat (η.push Γ.bx v) ψ := by
  constructor
  · intro h
    by_contra hn
    exact h fun v hv hψ => hn ⟨v, hv, hψ⟩
  · rintro ⟨v, hv, hψ⟩ h
    exact h v hv hψ

/-- ⭐**Instantiation into a larger context**: the slot gets the entry's value (`sat_instE`, with
    the substitution landing in a larger tree). -/
theorem sat_instOn (hM : M.Full) {Γ Δ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T}
    (hle : Γ.tree.Le Δ.tree) (hf : Δ.focus = Γ.focus) (hb : Δ.bd = Γ.bd) {e : SubE σ}
    (he : e.Fits Δ.tree Γ.focus T) {η : Env M} (hη : η.Fits Δ.tree) (φ : WFF σ (Γ.bind T hT))
    {o : M.frame.Obj} (ho : SubE.val η e = some o) :
    sat η (WFF.subst (Subst.OnC.inst hle hf hb he) φ) ↔
      sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o) φ := by
  rw [sat_subst hM φ _ hη]
  refine sat_agree φ ⟨fun _ _ => rfl, fun r _ => ?_⟩
  by_cases hr : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · subst hr
    have e₁ : (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).root ⟨Γ.focus, .bnd Γ.sd⟩ = some o := if_pos rfl
    rw [e₁]
    exact (congrArg (SubE.val η) (Subst.set_self Subst.id _ e)).trans ho
  · have e₁ : (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).root r = η.root r := if_neg hr
    rw [e₁]
    exact congrArg (SubE.val η) (Subst.set_ne (θ := Subst.id) (e := e) hr)

section Sides

variable (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
  (hA : Γ.toView.WfTy (.dia A))
  (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_diaVal hA)))

include hA in
/-- At `□`'s branch sent to `v`, the content type there is `A`'s family at `v`. -/
theorem Model.sem_diaVal (v : M.frame.W) :
    (η.push Γ.bx v).sem ((η.push Γ.bx v).world Γ.bx) (A.inst 0 Γ.bx) =
      η.semTy (Bnd.cons v η.ρ₀) v A := by
  have hw : (η.push Γ.bx v).world Γ.bx = v := if_pos rfl
  have hd : η.sem v (.dia A) = (η.push Γ.bx v).sem v (.dia A) :=
    (Env.Agree.push_self η (Γ.toView.not_has_bd Γ.focus) v).sem (hA.supp Γ.good Γ.here)
  have hG := congrFun (SemTy.dia.inj hd).2 v
  rw [Env.sem_inst_zero, hw]
  exact hG.symm

include hA in
/-- ⭐**`◇∃x:A[c] φ(x)`**: some successor `v` with an object of `A` there satisfying `φ`. -/
theorem Model.sat_diaEx_iff :
    sat η (WFF.dia (.ex _ _ φ)) ↔ ∃ v, M.frame.R (η.world Γ.focus) v ∧
      ∃ x : M.frame.Dom v (η.semTy (Bnd.cons v η.ρ₀) v A),
        sat ((η.push Γ.bx v).set ⟨(WFF.boxCtx Γ).focus, .bnd (WFF.boxCtx Γ).sd⟩ ⟨v, _, x⟩) φ := by
  rw [Model.sat_dia_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  have hw : (η.push Γ.bx v).world Γ.bx = v := if_pos rfl
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨x', e⟩ := Frame.Obj.eq_of_eq hw (Model.sem_diaVal hA v) x
    exact ⟨x', e ▸ hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x', e⟩ := Frame.Obj.eq_of_eq hw.symm (Model.sem_diaVal hA v).symm x
    exact ⟨x', e ▸ hx⟩

include hM hη in
open Classical in
/-- ⭐**`◇_o φ(o's content)`**, `o` a possible object `p`: some successor `v` where `p` is present,
    with `φ` of its content there. -/
theorem Model.sat_diaVal_iff
    (p : M.frame.Pos (η.world Γ.focus) (fun u => η.semTy (Bnd.cons u η.ρ₀) u A)) :
    sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), p⟩)
        (WFF.diaX _ (Γ.slot_dia hA) (WFF.atDiaVal Γ hA φ)) ↔
      ∃ v, M.frame.R (η.world Γ.focus) v ∧ ∃ hp : M.ext p v,
        sat ((η.push Γ.bx v).set ⟨(WFF.boxCtx Γ).focus, .bnd (WFF.boxCtx Γ).sd⟩
          ⟨v, _, M.cont p v hp⟩) φ := by
  set η₁ := η.set ⟨Γ.focus, .bnd Γ.sd⟩
    ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), p⟩ with hη₁
  have hf₁ : η₁.Fits (Γ.bind (.dia A) hA).tree := hη.set (.dia A) hA p
  have ag₀ : Env.Agree Γ.tree η η₁ := Env.Agree.set_slot (Γ := Γ) η _
  rw [Model.sat_dia_iff]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  have hf₂ : (η₁.push Γ.bx v).Fits (WFF.boxCtx (Γ.bind (.dia A) hA)).tree :=
    hf₁.push (Γ.bind (.dia A) hA).good (Γ.bind (.dia A) hA).here false hv
  have g : (η₁.push Γ.bx v).root ⟨Γ.focus, .bnd Γ.sd⟩ =
      some ⟨η.world Γ.focus, η.sem (η.world Γ.focus) (.dia A), p⟩ :=
    (if_neg (Γ.toView.ne_newAt Γ.here Γ.focus)).trans (if_pos rfl)
  have key : (η₁.push Γ.bx v).get (η₁.push Γ.bx v).ρ₀ ((Γ.bind (.dia A) hA).cont Γ.slotAddr) =
      if h : M.ext p v then
        some (⟨v, η.semTy (Bnd.cons v η.ρ₀) v A, M.cont p v h⟩ : M.frame.Obj) else none := by
    simp only [Env.get, g, Option.bind_some]
    exact M.stepObj_dia_eq (v := v) ((η₁.push Γ.bx v).wsem (η₁.push Γ.bx v).ρ₀) p (.free Γ.bx)
      (if_pos rfl)
  change ((η₁.push Γ.bx v).get (η₁.push Γ.bx v).ρ₀
      ((Γ.bind (.dia A) hA).cont Γ.slotAddr)).isSome ∧
    sat (η₁.push Γ.bx v) (WFF.atDiaVal Γ hA φ) ↔ _
  by_cases hp : M.ext p v
  · have hs : ((η₁.push Γ.bx v).get (η₁.push Γ.bx v).ρ₀
        ((Γ.bind (.dia A) hA).cont Γ.slotAddr)).isSome := by
      rw [key, dif_pos hp]; rfl
    have hI := sat_instOn (Δ := Γ.diaValCtx hA) hM (Γ.le_diaValCtx hA) rfl rfl
      (Γ.diaVal_fits hA) (hf₂.openW hs) φ (key.trans (dif_pos hp))
    have ag : Env.Agree ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_diaVal hA)).tree
        ((η.push Γ.bx v).set ⟨(WFF.boxCtx Γ).focus, .bnd (WFF.boxCtx Γ).sd⟩
          ⟨v, _, M.cont p v hp⟩)
        ((η₁.push Γ.bx v).set ⟨(WFF.boxCtx Γ).focus, .bnd (WFF.boxCtx Γ).sd⟩
          ⟨v, _, M.cont p v hp⟩) :=
      Env.Agree.bind (Γ := WFF.boxCtx Γ) (ag₀.push Γ.bx false v) _ _ _
    constructor
    · rintro ⟨-, h⟩
      exact ⟨hp, (sat_agree φ ag).mpr (hI.mp h)⟩
    · rintro ⟨_, h⟩
      exact ⟨hs, hI.mpr ((sat_agree φ ag).mp h)⟩
  · rw [key, dif_neg hp]
    simp only [Option.isSome_none, Bool.false_eq_true, false_and, false_iff, not_exists]
    exact fun h => absurd h hp

end Sides

/-! ## The forms in models -/

/-- ⭐**The converse Barcan form for possible objects holds in every model**: a possible object
    present at a successor gives its content there as the witness. -/
theorem Model.sat_cbfDia (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
    (hA : Γ.toView.WfTy (.dia A))
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_diaVal hA))) :
    sat η (WFF.cbfDia Γ hA φ) := by
  rintro ⟨p, h⟩
  obtain ⟨v, hv, hp, h⟩ := (Model.sat_diaVal_iff hM hη hA φ p).mp h
  exact (Model.sat_diaEx_iff hA φ).mpr ⟨v, hv, _, h⟩

/-- ⭐**The possibilist Barcan form holds where possible objects name every object at every
    successor.** -/
theorem Model.sat_bfDia_of (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
    (hA : Γ.toView.WfTy (.dia A))
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_diaVal hA)))
    (N : ∀ v, M.frame.R (η.world Γ.focus) v →
      ∀ x : M.frame.Dom v (η.semTy (Bnd.cons v η.ρ₀) v A),
        ∃ p : M.frame.Pos (η.world Γ.focus) (fun u => η.semTy (Bnd.cons u η.ρ₀) u A),
          ∃ h : M.ext p v, M.cont p v h = x) :
    sat η (WFF.bfDia Γ hA φ) := by
  intro h
  obtain ⟨v, hv, x, hx⟩ := (Model.sat_diaEx_iff hA φ).mp h
  obtain ⟨p, hp, rfl⟩ := N v hv x
  exact ⟨p, (Model.sat_diaVal_iff hM hη hA φ p).mpr ⟨v, hv, hp, hx⟩⟩

/-- ⭐**A dia onto row, read at any world of a value pair** (as `Model.Onto.dia_env`, the pair's
    second world not a place of the tree). -/
theorem Model.Onto.dia_world (hO : M.Onto) {k : Kind} (hs : ModalSys.onto .dia k = true)
    {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty} (hA : Γ.toView.WfTy (.dia A))
    {v : M.frame.W} (hk : M.frame.RelK k (η.world Γ.focus) v)
    (x : M.frame.Dom v (η.semTy (Bnd.cons v η.ρ₀) v A)) :
    ∃ p : M.frame.Pos (η.world Γ.focus) (fun u => η.semTy (Bnd.cons u η.ρ₀) u A),
      ∃ h : M.ext p v, M.cont p v h = x := by
  have hfam : ∀ u, η.semTy (Bnd.cons u η.ρ₀) u A =
      SemTy.ofTy (RefMap.cons u (η.wsem η.ρ₀)) u A := fun u => by
    rw [Env.semTy_ofTy, Env.wsem_cons]
  have key : ∀ G : M.frame.W → SemTy M.frame.W,
      G = (fun u => SemTy.ofTy (RefMap.cons u (η.wsem η.ρ₀)) u A) →
      ∀ x : M.frame.Dom v (G v),
        ∃ p : M.frame.Pos (η.world Γ.focus) G, ∃ h : M.ext p v, M.cont p v h = x := by
    intro G hG
    subst hG
    exact hO.dia hs Γ.toView A (η.wsem η.ρ₀) hη.arrowW hA hk
  exact key _ (funext hfam) x

/-- Naming read in one environment, carried to another with the same worlds and families. -/
theorem Model.naming_transport {w w' a v : M.frame.W} {G G' : M.frame.W → SemTy M.frame.W}
    (hw : w' = w) (ha : a = v) (hG : G' = G)
    (F : ∀ x : M.frame.Dom a (G' a), ∃ p : M.frame.Pos w' G', ∃ h : M.ext p a, M.cont p a h = x)
    (x : M.frame.Dom v (G v)) : ∃ p : M.frame.Pos w G, ∃ h : M.ext p v, M.cont p v h = x := by
  subst hw ha hG
  exact F x

/-- ⭐**Naming at `ν`'s new branch, sent to `v`, is naming at `v`.** -/
theorem Model.naming_of_push {Γ : Ctx} {η : Env M} {A : Ty} (hA : Γ.toView.WfTy (.dia A))
    {v : M.frame.W}
    (F : ∀ x : M.frame.Dom ((η.push Γ.bx v).world Γ.bx)
        ((η.push Γ.bx v).semTy (Bnd.cons ((η.push Γ.bx v).world Γ.bx) (η.push Γ.bx v).ρ₀)
          ((η.push Γ.bx v).world Γ.bx) A),
      ∃ p : M.frame.Pos ((η.push Γ.bx v).world Γ.focus)
          (fun u => (η.push Γ.bx v).semTy (Bnd.cons u (η.push Γ.bx v).ρ₀) u A),
        ∃ h : M.ext p ((η.push Γ.bx v).world Γ.bx), M.cont p _ h = x)
    (x : M.frame.Dom v (η.semTy (Bnd.cons v η.ρ₀) v A)) :
    ∃ p : M.frame.Pos (η.world Γ.focus) (fun u => η.semTy (Bnd.cons u η.ρ₀) u A),
      ∃ h : M.ext p v, M.cont p v h = x :=
  Model.naming_transport (G' := fun u => (η.push Γ.bx v).semTy (Bnd.cons u (η.push Γ.bx v).ρ₀) u A)
    (if_neg (Γ.toView.ne_newAt Γ.here Γ.focus)) (if_pos rfl)
    (SemTy.dia.inj ((Env.Agree.push_self η (Γ.toView.not_has_bd Γ.focus) v).sem
      (w := η.world Γ.focus) (hA.supp Γ.good Γ.here))).2.symm F x

/-! ## The forms for necessary objects, in models -/

section BoxSides

variable (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
  (hA : Γ.toView.WfTy A.boxT)
  (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_boxVal hA)))

include hA in
/-- At `□`'s branch sent to `v`, the value type there is `A` at `v`. -/
theorem Model.sem_boxVal (v : M.frame.W) :
    (η.push Γ.bx v).sem ((η.push Γ.bx v).world Γ.bx) (A.inst 0 Γ.bx) =
      η.semTy (Bnd.cons v η.ρ₀) v A := by
  have hw : (η.push Γ.bx v).world Γ.bx = v := if_pos rfl
  have hd : η.sem v A.boxT = (η.push Γ.bx v).sem v A.boxT :=
    (Env.Agree.push_self η (Γ.toView.not_has_bd Γ.focus) v).sem (hA.supp Γ.good Γ.here)
  have hG : SemTy.at v (η.semTy (Bnd.cons v η.ρ₀) v A) =
      SemTy.at v ((η.push Γ.bx v).semTy (Bnd.cons v (η.push Γ.bx v).ρ₀) v A) :=
    congrFun (SemTy.nu.inj hd).2 v
  rw [Env.sem_inst_zero, hw]
  exact (SemTy.at.inj hG).2.symm

include hA in
/-- ⭐**`□∀x:A[c] φ(x)`**: at every successor `v`, every object of `A` there satisfies `φ`. -/
theorem Model.sat_boxAll_iff :
    sat η (WFF.box (.all _ _ φ)) ↔ ∀ v, M.frame.R (η.world Γ.focus) v →
      ∀ x : M.frame.Dom v (η.semTy (Bnd.cons v η.ρ₀) v A),
        sat ((η.push Γ.bx v).set ⟨(WFF.boxCtx Γ).focus, .bnd (WFF.boxCtx Γ).sd⟩ ⟨v, _, x⟩) φ := by
  refine forall_congr' fun v => forall_congr' fun _ => ?_
  have hw : (η.push Γ.bx v).world Γ.bx = v := if_pos rfl
  constructor
  · intro h x
    obtain ⟨x', e⟩ := Frame.Obj.eq_of_eq hw.symm (Model.sem_boxVal hA v).symm x
    exact e ▸ h x'
  · intro h x
    obtain ⟨x', e⟩ := Frame.Obj.eq_of_eq hw (Model.sem_boxVal hA v) x
    exact e ▸ h x'

include hM hη in
/-- ⭐**`□φ(y's value)`**, `y` a necessary object `n`: at every successor `v`, `φ` of `n`'s value
    there. -/
theorem Model.sat_boxVal_iff
    (n : M.frame.Nec (η.world Γ.focus)
      (fun u => η.semTy (Bnd.cons u η.ρ₀) (η.world Γ.focus) (.at (.bnd 0) A))) :
    sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, n⟩)
        (WFF.box (WFF.atBoxVal Γ hA φ)) ↔
      ∀ v (hv : M.frame.R (η.world Γ.focus) v),
        sat ((η.push Γ.bx v).set ⟨(WFF.boxCtx Γ).focus, .bnd (WFF.boxCtx Γ).sd⟩
          ⟨v, η.semTy (Bnd.cons v η.ρ₀) v A, M.ev n v hv⟩) φ := by
  set η₁ := η.set ⟨Γ.focus, .bnd Γ.sd⟩
    ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, n⟩ with hη₁
  have hf₁ : η₁.Fits (Γ.bind A.boxT hA).tree := hη.set A.boxT hA n
  have ag₀ : Env.Agree Γ.tree η η₁ := Env.Agree.set_slot (Γ := Γ) η _
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  have hf₂ : (η₁.push Γ.bx v).Fits (WFF.boxCtx (Γ.bind A.boxT hA)).tree :=
    hf₁.push (Γ.bind A.boxT hA).good (Γ.bind A.boxT hA).here false hv
  have g : (η₁.push Γ.bx v).root ⟨Γ.focus, .bnd Γ.sd⟩ =
      some ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, n⟩ :=
    (if_neg (Γ.toView.ne_newAt Γ.here Γ.focus)).trans (if_pos rfl)
  have key : (η₁.push Γ.bx v).get (η₁.push Γ.bx v).ρ₀ Γ.boxVal =
      some (⟨v, η.semTy (Bnd.cons v η.ρ₀) v A, M.ev n v hv⟩ : M.frame.Obj) := by
    have e₁ : M.stepObj ((η₁.push Γ.bx v).wsem (η₁.push Γ.bx v).ρ₀)
        ⟨η.world Γ.focus, η.sem (η.world Γ.focus) A.boxT, n⟩ (.app (.free Γ.bx)) =
        some ⟨η.world Γ.focus, η.semTy (Bnd.cons v η.ρ₀) (η.world Γ.focus) (.at (.bnd 0) A),
          M.ev n v hv⟩ :=
      M.stepObj_app_eq ((η₁.push Γ.bx v).wsem (η₁.push Γ.bx v).ρ₀) n _ (.free Γ.bx) v
        (if_pos rfl) hv
    simp only [Env.get, g, Option.bind_some, e₁]
    rfl
  change sat (η₁.push Γ.bx v) (WFF.atBoxVal Γ hA φ) ↔ _
  have hI := sat_instOn (Δ := WFF.boxCtx (Γ.bind A.boxT hA)) hM (Γ.le_boxCtx_bind A.boxT hA)
    rfl rfl (Γ.boxVal_fits hA) hf₂ φ key
  have ag : Env.Agree ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_boxVal hA)).tree
      ((η.push Γ.bx v).set ⟨(WFF.boxCtx Γ).focus, .bnd (WFF.boxCtx Γ).sd⟩
        ⟨v, η.semTy (Bnd.cons v η.ρ₀) v A, M.ev n v hv⟩)
      ((η₁.push Γ.bx v).set ⟨(WFF.boxCtx Γ).focus, .bnd (WFF.boxCtx Γ).sd⟩
        ⟨v, η.semTy (Bnd.cons v η.ρ₀) v A, M.ev n v hv⟩) :=
    Env.Agree.bind (Γ := WFF.boxCtx Γ) (ag₀.push Γ.bx false v) _ _ _
  exact hI.trans (sat_agree φ ag).symm

end BoxSides

/-- ⭐**The Barcan form for necessary objects holds where the necessary objects comprehend every
    object at every successor** (strong surjective K for necessary objects, comprehension, at
    `□A`). -/
theorem Model.sat_bfBox_of (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {A : Ty}
    (hA : Γ.toView.WfTy A.boxT)
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_boxVal hA)))
    (N : ∀ v, M.frame.R (η.world Γ.focus) v →
      ∀ x : M.frame.Dom (η.world Γ.focus)
        (η.semTy (Bnd.cons v η.ρ₀) (η.world Γ.focus) (.at (.bnd 0) A)),
        ∃ n : M.frame.Nec (η.world Γ.focus)
            (fun u => η.semTy (Bnd.cons u η.ρ₀) (η.world Γ.focus) (.at (.bnd 0) A)),
          ∀ h, M.ev n v h = x) :
    sat η (WFF.bfBox Γ hA φ) := by
  intro hall
  refine (Model.sat_boxAll_iff hA φ).mpr fun v hv x => ?_
  obtain ⟨n, hn⟩ := N v hv x
  have h := (Model.sat_boxVal_iff hM hη hA φ n).mp (hall n) v hv
  rwa [hn hv] at h

/-- Comprehension read in one environment, carried to another with the same worlds and
    families. -/
theorem Model.compr_transport {w w' a v : M.frame.W} {G G' : M.frame.W → SemTy M.frame.W}
    (hw : w' = w) (ha : a = v) (hG : G' = G)
    (F : ∀ x : M.frame.Dom w' (G' a), ∃ n : M.frame.Nec w' G', ∀ h, M.ev n a h = x)
    (x : M.frame.Dom w (G v)) : ∃ n : M.frame.Nec w G, ∀ h, M.ev n v h = x := by
  subst hw ha hG
  exact F x

/-- ⭐**Comprehension at `ν`'s new branch, sent to `v`, is comprehension at `v`.** -/
theorem Model.compr_of_push {Γ : Ctx} {η : Env M} {A : Ty} (hA : Γ.toView.WfTy A.boxT)
    {v : M.frame.W}
    (F : ∀ x : M.frame.Dom ((η.push Γ.bx v).world Γ.focus)
        ((η.push Γ.bx v).semTy (Bnd.cons ((η.push Γ.bx v).world Γ.bx) (η.push Γ.bx v).ρ₀)
          ((η.push Γ.bx v).world Γ.focus) (.at (.bnd 0) A)),
      ∃ n : M.frame.Nec ((η.push Γ.bx v).world Γ.focus) (fun u => (η.push Γ.bx v).semTy
          (Bnd.cons u (η.push Γ.bx v).ρ₀) ((η.push Γ.bx v).world Γ.focus) (.at (.bnd 0) A)),
        ∀ h, M.ev n ((η.push Γ.bx v).world Γ.bx) h = x)
    (x : M.frame.Dom (η.world Γ.focus)
      (η.semTy (Bnd.cons v η.ρ₀) (η.world Γ.focus) (.at (.bnd 0) A))) :
    ∃ n : M.frame.Nec (η.world Γ.focus)
        (fun u => η.semTy (Bnd.cons u η.ρ₀) (η.world Γ.focus) (.at (.bnd 0) A)),
      ∀ h, M.ev n v h = x := by
  have hwf : (η.push Γ.bx v).world Γ.focus = η.world Γ.focus :=
    if_neg (Γ.toView.ne_newAt Γ.here Γ.focus)
  have hd : η.sem (η.world Γ.focus) A.boxT = (η.push Γ.bx v).sem (η.world Γ.focus) A.boxT :=
    (Env.Agree.push_self η (Γ.toView.not_has_bd Γ.focus) v).sem (hA.supp Γ.good Γ.here)
  refine Model.compr_transport
    (G := fun u => η.semTy (Bnd.cons u η.ρ₀) (η.world Γ.focus) (.at (.bnd 0) A))
    (G' := fun u => (η.push Γ.bx v).semTy
    (Bnd.cons u (η.push Γ.bx v).ρ₀) ((η.push Γ.bx v).world Γ.focus) (.at (.bnd 0) A))
    hwf (if_pos rfl) ?_ F x
  rw [hwf]
  exact (SemTy.nu.inj hd).2.symm

/-! ## As theorems -/

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐**The converse Barcan form for possible objects is a theorem of K**:
    `(∃o:◇A ◇_o φ(o's content)) → ◇∃x:A[c] φ(x)`. -/
theorem Proof.cbfDia (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy (.dia A))
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_diaVal hA))) :
    Nonempty (Proof σ Γ [] (WFF.cbfDia Γ hA φ)) :=
  completeness fun _ hM _ _ hη => Model.sat_cbfDia hM.full hη hA φ

/-- ⭐**The possibilist Barcan form is a theorem of K with strong surjective K for possible
    objects** (`onto dia edge`, naming): `◇∃x:A[c] φ(x) → ∃o:◇A ◇_o φ(o's content)`. -/
theorem Proof.bfDia (hs : ModalSys.onto .dia .edge = true) (Γ : Ctx) {A : Ty}
    (hA : Γ.toView.WfTy (.dia A))
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_diaVal hA))) :
    Nonempty (Proof σ Γ [] (WFF.bfDia Γ hA φ)) :=
  completeness fun _ hM hO _ hη => Model.sat_bfDia_of hM.full hη hA φ fun _ hv x =>
    hO.dia_world hs hη hA (k := .edge) hv x

/-- ⭐**The possibilist Barcan form is a theorem of B with strong surjective B for possible
    objects** (`onto dia conv`): under B every arrow is a value pair of B. -/
theorem Proof.bfDiaB (hB : ModalSys.B = true) (hs : ModalSys.onto .dia .conv = true) (Γ : Ctx)
    {A : Ty} (hA : Γ.toView.WfTy (.dia A))
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_diaVal hA))) :
    Nonempty (Proof σ Γ [] (WFF.bfDia Γ hA φ)) :=
  completeness fun M hM hO _ hη => Model.sat_bfDia_of hM.full hη hA φ fun _ hv x =>
    hO.dia_world hs hη hA (k := .conv) ⟨hB, hv, M.frame.symm hB hv⟩ x

/-- ⭐**The possibilist Barcan form in S4-like systems**: a theorem of T and 4 with strong
    surjective T and strong surjective 4 for possible objects (`onto dia loop`, `onto dia comp`),
    for `◇A` well formed at `□`'s branch as well as here (the caveat of write-up §11.4). -/
theorem Proof.bfDia_of_comp (hTr : ModalSys.T = true) (h4 : ModalSys.Four = true)
    (hl : ModalSys.onto .dia .loop = true) (hc : ModalSys.onto .dia .comp = true) (Γ : Ctx)
    {A : Ty} (hA : Γ.toView.WfTy (.dia A)) (hA' : (Γ.nu Γ.focus Γ.here).tree.WfTy Γ.bx (.dia A))
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_diaVal hA))) :
    Nonempty (Proof σ Γ [] (WFF.bfDia Γ hA φ)) :=
  completeness fun _ hM hO η hη => Model.sat_bfDia_of hM.full hη hA φ fun v hv =>
    have hf := hη.push Γ.good Γ.here false hv
    Model.naming_of_push hA (Model.dia_env_bridge (Γ := Γ.nu Γ.focus Γ.here) _
      (hO.dia_of_comp hTr h4 hl hc (Γ.nu Γ.focus Γ.here).toView A
        ((η.push Γ.bx v).wsem (η.push Γ.bx v).ρ₀) hf.arrowW (hA.mono (Γ.inc_nu _ Γ.here).tree)
        (Γ.arrow_nu Γ.focus Γ.here) hA'))

/-- ⭐**The possibilist Barcan form in S5-like systems**: a theorem of T and 5 with strong
    surjective T and strong surjective 5 for possible objects (`onto dia loop`, `onto dia eucl`),
    where `□`'s branch returns to the focus and `◇A` is well formed there too. -/
theorem Proof.bfDia_of_eucl (hTr : ModalSys.T = true) (h5 : ModalSys.Five = true)
    (hl : ModalSys.onto .dia .loop = true) (he : ModalSys.onto .dia .eucl = true) (Γ : Ctx)
    {A : Ty} (hA : Γ.toView.WfTy (.dia A))
    (hb : (Γ.nu Γ.focus Γ.here).tree.Arrow Γ.bx Γ.focus)
    (hA' : (Γ.nu Γ.focus Γ.here).tree.WfTy Γ.bx (.dia A))
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_diaVal hA))) :
    Nonempty (Proof σ Γ [] (WFF.bfDia Γ hA φ)) :=
  completeness fun _ hM hO η hη => Model.sat_bfDia_of hM.full hη hA φ fun v hv =>
    have hf := hη.push Γ.good Γ.here false hv
    Model.naming_of_push hA (Model.dia_env_bridge (Γ := Γ.nu Γ.focus Γ.here) _
      (hO.dia_of_eucl hTr h5 hl he (Γ.nu Γ.focus Γ.here).toView A
        ((η.push Γ.bx v).wsem (η.push Γ.bx v).ρ₀) hf.arrowW (hA.mono (Γ.inc_nu _ Γ.here).tree)
        hb hA'))

/-- ⭐**The Barcan form for necessary objects in S4-like systems**: a theorem of T and 4 with
    strong surjective T and strong surjective 4 for necessary objects (`onto box loop`, `onto box
    comp`), for `□A` well formed at `□`'s branch as well as here (write-up §11.4's caveat). -/
theorem Proof.bfBox_of_comp (hTr : ModalSys.T = true) (h4 : ModalSys.Four = true)
    (hl : ModalSys.onto .box .loop = true) (hc : ModalSys.onto .box .comp = true) (Γ : Ctx)
    {A : Ty} (hA : Γ.toView.WfTy A.boxT) (hA' : (Γ.nu Γ.focus Γ.here).tree.WfTy Γ.bx A.boxT)
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_boxVal hA))) :
    Nonempty (Proof σ Γ [] (WFF.bfBox Γ hA φ)) :=
  completeness fun _ hM hO η hη => Model.sat_bfBox_of hM.full hη hA φ fun v hv =>
    have hf := hη.push Γ.good Γ.here false hv
    Model.compr_of_push hA (Model.box_env_bridge (Γ := Γ.nu Γ.focus Γ.here) _
      (hO.box_of_comp hTr h4 hl hc (Γ.nu Γ.focus Γ.here).toView A
        ((η.push Γ.bx v).wsem (η.push Γ.bx v).ρ₀) hf.arrowW (hA.mono (Γ.inc_nu _ Γ.here).tree)
        (Γ.arrow_nu Γ.focus Γ.here) hA'))

/-- ⭐**The Barcan form for necessary objects in S5-like systems**: a theorem of T and 5 with
    strong surjective T and strong surjective 5 for necessary objects (`onto box loop`, `onto box
    eucl`), where `□`'s branch returns to the focus and `□A` is well formed there too. -/
theorem Proof.bfBox_of_eucl (hTr : ModalSys.T = true) (h5 : ModalSys.Five = true)
    (hl : ModalSys.onto .box .loop = true) (he : ModalSys.onto .box .eucl = true) (Γ : Ctx)
    {A : Ty} (hA : Γ.toView.WfTy A.boxT) (hb : (Γ.nu Γ.focus Γ.here).tree.Arrow Γ.bx Γ.focus)
    (hA' : (Γ.nu Γ.focus Γ.here).tree.WfTy Γ.bx A.boxT)
    (φ : WFF σ ((WFF.boxCtx Γ).bind (A.inst 0 Γ.bx) (Γ.wfTy_boxVal hA))) :
    Nonempty (Proof σ Γ [] (WFF.bfBox Γ hA φ)) :=
  completeness fun _ hM hO η hη => Model.sat_bfBox_of hM.full hη hA φ fun v hv =>
    have hf := hη.push Γ.good Γ.here false hv
    Model.compr_of_push hA (Model.box_env_bridge (Γ := Γ.nu Γ.focus Γ.here) _
      (hO.box_of_eucl hTr h5 hl he (Γ.nu Γ.focus Γ.here).toView A
        ((η.push Γ.bx v).wsem (η.push Γ.bx v).ρ₀) hf.arrowW (hA.mono (Γ.inc_nu _ Γ.here).tree)
        hb hA'))

end V14
