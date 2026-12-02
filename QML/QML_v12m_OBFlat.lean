import QML.QML_v12m_OBCompleteness
import QML.QML_v12m_OAFlat

/-!
# QML v12m — weak B with `◇⁰`: completeness at every root presentation (docs §12.96, E4)

E4's second half.  A **root presentation** is built by `empty`, `insertFree`, `witAt` and arrow
`optIn` (no `boxIn`, `diaIn`, `up`: `CtxExpr.Root`); views stay the recorded gap with `⇑` (§12.80
E).  It is homeless at every step, so the flattening's `⇑` side conditions are trivial (§12.96):

* ⭐`Flat.ofPairH`, `Pair.toFlatH`, `Chain.toFlatH`: B's translations between **homeless**
  contexts, without `UpOff` (`Subst.upOK_of_home_none`, the home-none stack lemmas of E3);
  `Chain.toFlatH_upCount`: they keep formulas `⇑`-free.
* `Chain.Homeless`, kept by `Chain.insertRoot` and `Chain.addWit`.
* ⭐`obnf`: OA's normal form at root presentations, with its chain homeless.
* `complete_optInU`: route 2's reduction for `⇑`-free sequents.
* ⭐`completenessOB_presented`: a `⇑`-free sequent valid at a well-formed root presentation is
  provable.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

/-- A **root presentation**: no `□`, `◇` or `⇑` view, only roots, witnesses and arrow openings. -/
def CtxExpr.Root : CtxExpr → Prop
  | .empty => True
  | .insertFree e _ _ => e.Root
  | .witAt e _ _ => e.Root
  | .optIn e .arrow _ => e.Root
  | _ => False

namespace OBArrow

open BArrow GArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-! ## Translations between homeless contexts -/

/-- ⭐**A substitution with a cancelling inverse, between homeless contexts, is a translation**,
    with `⇑` in force. -/
noncomputable def Flat.ofPairH (hU : ModalSys.upOn = true) {Γ Δ : Ctx} [Γ.Presented]
    [Δ.NoSlots] (hnp : Γ.NoProjLast) (hnpΔ : Δ.NoProjLast) (hΓh : Γ.home = none)
    (hΔh : Δ.home = none) (hΔ : ModalSys.Opt = true → Δ.NoTopAt)
    {ι ι' : VarSymb → VarSymb} (θ : Subst σ Δ) (θ' : Subst σ Γ) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) (hθ' : Subst.Ok Δ θ') (hc' : Subst.Coh ι' Δ θ')
    (cancel : ∀ φ : WFF σ Γ 0,
      WFF.subst ι' θ' hθ' hc' Ctx.NoSlots.slots Ctx.NoSlots.slots
        (WFF.subst ι θ hθ hc Ctx.NoSlots.slots Ctx.NoSlots.slots φ) = φ) :
    BArrow.Flat σ Γ Δ where
  tr := WFF.subst ι θ hθ hc Ctx.NoSlots.slots Ctx.NoSlots.slots
  prov {Δs φ} h := by
    obtain ⟨p⟩ := h
    have hq := Proof.subst p θ' hθ' hc' Ctx.NoSlots.slots
      (fun hU' => Subst.upOK_of_home_none hΔh hU')
    rw [List.map_map] at hq
    simp only [Function.comp_def, cancel] at hq
    rw [show (fun x : WFF σ Γ 0 => x) = id from rfl, List.map_id] at hq
    exact ⟨hq⟩
  env e := Model.substEnv θ hθ hnp e
  sat e φ := Model.sat_subst θ hθ hc Ctx.NoSlots.slots Ctx.NoSlots.slots hnp e φ
    (fun _ hO z _ _ hv => (hΔ hO z _ hv).elim)
    (fun _ => ⟨ModalSys.noT_of_upOn hU, ModalSys.noFour_of_upOn hU⟩)
    (stackGen_of_home_none e hΔh) (fun _ => homesNPL_of_home_none hΓh)
    (fun _ => ⟨hnpΔ, homesNPL_of_home_none hΔh⟩)
  bot := rfl

end OBArrow

namespace BArrow

open GArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- A pair between homeless contexts is a translation. -/
noncomputable def Pair.toFlatH (hU : ModalSys.upOn = true) {Γ Δ : Ctx} [Γ.Presented]
    [Δ.NoSlots] (P : Pair σ Γ Δ) (hnp : Γ.NoProjLast) (hnpΔ : Δ.NoProjLast)
    (hΔ : ModalSys.Opt = true → Δ.NoTopAt) (hΓh : Γ.home = none) (hΔh : Δ.home = none) :
    BArrow.Flat σ Γ Δ :=
  OBArrow.Flat.ofPairH hU hnp hnpΔ hΓh hΔh hΔ P.θ P.θ' P.hθ P.hc P.hθ' P.hc' P.cancel

/-- Every context of a chain is homeless. -/
def Chain.Homeless : {Γ Δ : Ctx} → Chain σ Γ Δ → Prop
  | Γ, _, .nil _ => Γ.home = none
  | Γ, _, .cons _ _ C => Γ.home = none ∧ C.Homeless

theorem Chain.Homeless.src : ∀ {Γ Δ : Ctx} {C : Chain σ Γ Δ}, C.Homeless → Γ.home = none
  | _, _, .nil _, h => h
  | _, _, .cons _ _ _, h => h.1

/-- ⭐**A homeless chain is a translation**: compose the links. -/
noncomputable def Chain.toFlatH (hU : ModalSys.upOn = true) :
    {Γ Δ : Ctx} → (C : Chain σ Γ Δ) → C.TgtNTA → C.Homeless → BArrow.Flat σ Γ Δ
  | _, _, .nil hΓ, h, hh =>
      letI := hΓ
      (Pair.id _).toFlatH hU (Ctx.Presented.noProjLast _) (Ctx.Presented.noProjLast _) h hh hh
  | _, _, .cons hΓ P C, h, hh =>
      letI := hΓ
      letI := C.srcPresented
      (P.toFlatH hU (Ctx.Presented.noProjLast _) (Ctx.Presented.noProjLast _) h.1 hh.1
        hh.2.src).comp (Chain.toFlatH hU C h.2 hh.2)

/-- The translation keeps formulas `⇑`-free. -/
theorem Chain.toFlatH_upCount (hU : ModalSys.upOn = true) :
    ∀ {Γ Δ : Ctx} (C : Chain σ Γ Δ) (h : C.TgtNTA) (hh : C.Homeless) (φ : WFF σ Γ 0),
      ((C.toFlatH hU h hh).tr φ).upCount ≤ φ.upCount
  | _, _, .nil _, _, _, φ => WFF.upCount_subst_le _ _ _ _ _ φ
  | _, _, .cons _ _ C, h, hh, φ =>
      (Chain.toFlatH_upCount hU C h.2 hh.2 _).trans (WFF.upCount_subst_le _ _ _ _ _ φ)

theorem Chain.homeless_insertRoot (T : VarType) :
    ∀ {Γ Δ : Ctx} (C : Chain σ Γ Δ) (u v : ℕ) (hu : Γ.RootFresh (.free u))
      (hv : Δ.RootFresh (.free v)) (hΓt : ModalSys.Opt = true → Γ.NoTopAt) (hC : C.TgtNTA),
      C.Homeless → (C.insertRoot T u v hu hv hΓt hC).Homeless
  | _, _, .nil _, _, _, _, _, _, _, h => ⟨h, h⟩
  | _, _, .cons _ _ C, _, _, _, _, _, hC, h =>
      ⟨h.1, Chain.homeless_insertRoot T C _ _ _ _ _ hC.2 h.2⟩

theorem Chain.homeless_addWit (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false)
    (X : VarType) :
    ∀ {Γ Δ : Ctx} (C : Chain σ Γ Δ) (u v : ℕ) (hu : Γ.RootFresh (.free u))
      (hv : Δ.RootFresh (.free v)) (hΓt : ModalSys.Opt = true → Γ.NoTopAt) (hC : C.TgtNTA),
      C.Homeless → (C.addWit hO hk X u v hu hv hΓt hC).Homeless
  | _, _, .nil _, _, _, _, _, _, _, h => ⟨h, h⟩
  | _, _, .cons _ _ C, _, _, _, _, _, hC, h =>
      ⟨h.1, Chain.homeless_addWit hO hk X C _ _ _ _ _ hC.2 h.2⟩

end BArrow

namespace OBArrow

open BArrow GArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-! ## The normal form at root presentations -/

/-- OA's normal form, with its chain homeless. -/
abbrev OBNF (e : CtxExpr) := (N : GArrow.OANF (σ := σ) e) ×' N.ch.Homeless

/-- ⭐**Every well-formed root presentation has a normal form**, with a homeless chain. -/
noncomputable def obnf (hU : ModalSys.upOn = true) :
    (e : CtxExpr) → e.Fresh → e.Views → e.Root → OBNF (σ := σ) e
  | .empty, _, _, _ => ⟨⟨.empty, trivial, [], rfl, (fun _ h => nomatch h),
      (fun _ _ h => by cases h), [], .nil ⟨.empty, trivial, rfl⟩, (fun _ _ _ h => by cases h)⟩,
      by unfold Chain.Homeless; rfl⟩
  | .insertFree e u T, h, hv, hr =>
      let N' := obnf hU e h.1 hv hr
      let N := N'.1
      have hu' := N.rootFresh h.2
      letI : N.core.denote.Presented := ⟨N.core, N.fresh, rfl⟩
      ⟨⟨.insertFree N.core u T, ⟨N.fresh, hu'⟩, N.L, by
          change e.denote.insert (.free u) T = (N.core.denote.insert (.free u) T).optIns N.L
          rw [N.eq, Ctx.insert_optIns_comm],
        N.eff.mono (Ctx.le_insert hu' T), N.nta.insertG _ _, .decl T :: N.l,
        N.ch.insertRoot T u N.l.length hu' (ctxOfE_fresh le_rfl) (fun _ => N.nta) N.tgt,
        tgtNTA_insertRoot T N.ch u N.l.length hu' (ctxOfE_fresh le_rfl) (fun _ => N.nta) N.tgt⟩,
        Chain.homeless_insertRoot T N.ch u N.l.length hu' (ctxOfE_fresh le_rfl)
          (fun _ => N.nta) N.tgt N'.2⟩
  | .witAt e u X, h, hv, hr =>
      let N' := obnf hU e h.1 hv.1 hr
      let N := N'.1
      have hu' := N.rootFresh h.2
      have hne : ∀ y ∈ N.L, y.rt ≠ .free u := fun y hy =>
        (N.eff y hy).elim fun _ hZ => wit_rt_ne_of_fresh hu' hZ
      letI : N.core.denote.Presented := ⟨N.core, N.fresh, rfl⟩
      ⟨⟨.witAt N.core u X, ⟨N.fresh, hu'⟩, N.L, by
          change e.denote.addWit u X = (N.core.denote.addWit u X).optIns N.L
          rw [N.eq, Ctx.addWit_optIns_comm _ u X N.L hne],
        fun y hy => (N.eff y hy).imp fun Z hZ => by
          change (N.core.denote.addWit u X).wit y = some Z
          rw [Ctx.addWit_wit_ne X (hne y hy)]; exact hZ,
        fun w T hw => N.nta w T (Ctx.addWit_ty_some hw), .wit X :: N.l,
        N.ch.addWit (obO hU) (obKO hU) X u N.l.length hu' (ctxOfE_fresh le_rfl)
          (fun _ => N.nta) N.tgt,
        Chain.tgtNTA_addWit (obO hU) (obKO hU) X N.ch u N.l.length hu' (ctxOfE_fresh le_rfl)
          (fun _ => N.nta) N.tgt⟩,
        Chain.homeless_addWit (obO hU) (obKO hU) X N.ch u N.l.length hu' (ctxOfE_fresh le_rfl)
          (fun _ => N.nta) N.tgt N'.2⟩
  | .optIn e .arrow y, h, hv, hr =>
      let N' := obnf hU e h hv.1 hr
      let N := N'.1
      ⟨⟨N.core, N.fresh, y :: N.L, by
          change e.denote.optIn y = (N.core.denote.optIns N.L).optIn y
          rw [N.eq],
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · obtain ⟨X, hX⟩ := hv.2
            refine ⟨X, ?_⟩
            have h₁ : e.denote.wit z = some X := hX
            rwa [N.eq, Ctx.optIns_wit] at h₁
          · exact N.eff z hz),
        N.nta, N.l, N.ch, N.tgt⟩, N'.2⟩
  | .optIn _ .ident _, _, _, hr => (hr : False).elim
  | .boxIn _, _, _, hr => (hr : False).elim
  | .diaIn _ _, _, _, hr => (hr : False).elim
  | .up _, _, _, hr => (hr : False).elim

/-! ## Completeness -/

/-- Route 2's reduction for `⇑`-free sequents: a valid `⇑`-free sequent over `C.optIn y` is
    provable when every valid `⇑`-free sequent over `C` is. -/
theorem complete_optInU (hO : ModalSys.Opt = true) {C : Ctx} {y : VarSymb} {X : VarType}
    (hy : C.wit y = some X) [(C.optIn y).Presented]
    (ih : ∀ {Δ : List (WFF σ C 0)} {φ : WFF σ C 0}, (∀ ψ ∈ Δ, ψ.upCount = 0) →
      φ.upCount = 0 → ValidO Δ φ → Provable Δ φ)
    {Δ : List (WFF σ (C.optIn y) 0)} {φ : WFF σ (C.optIn y) 0} (hΔu : ∀ ψ ∈ Δ, ψ.upCount = 0)
    (hφu : φ.upCount = 0) (hval : ValidO Δ φ) : Provable Δ φ := by
  have hyK : ∃ X, C.witK .arrow y = some X := ⟨X, hy⟩
  let W : WFF σ (C.optIn y) 0 → WFF σ C 0 := fun ψ => .optx hO .arrow y hyK ψ
  have hv' : ValidO (W .top :: Δ.map W) (W φ) := by
    intro M hM w env _ hop hΔ
    obtain ⟨X', h', hd, -⟩ := hΔ _ List.mem_cons_self
    refine ⟨X', h', hd, hval M hM (env.optPush y h' hd) (Ctx.Presented.noProjLast _)
      (hop.optPush h' hd) fun ψ hψ => ?_⟩
    obtain ⟨X'', h'', hd'', hs⟩ := hΔ (W ψ) (List.mem_cons_of_mem _ (List.mem_map_of_mem hψ))
    obtain rfl : X'' = X' := Option.some.inj (h''.symm.trans h')
    exact hs
  have hu' : ∀ ψ ∈ W .top :: Δ.map W, ψ.upCount = 0 := by
    intro ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hψ
    · rfl
    · obtain ⟨ψ', hψ', rfl⟩ := List.mem_map.mp hψ
      exact hΔu ψ' hψ'
  have hp := Provable.monoCtx (Ctx.le_optIn C y) (ih hu' hφu hv')
  have hdecl : ∃ X', (C.optIn y).witK .arrow y = some X' ∧
      (C.optIn y) (.step y .dia) = some X' :=
    ⟨X, hy, Ctx.optIn_content hy⟩
  have hall : ∀ x ∈ (W .top :: Δ.map W).map (WFF.mono (Ctx.le_optIn C y)), Provable Δ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨Proof.opt_reopen hO .arrow y hdecl .top_intro⟩
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp ha
      exact ⟨Proof.opt_reopen hO .arrow y hdecl (Proof.lookup hψ)⟩
  exact (Provable.of_all hall hp).map
    (Proof.opt_out hO .arrow y ⟨X, (show (C.optIn y).witK .arrow y = some X from hy)⟩)

/-- Completeness at a core: its homeless chain is a translation into a world language. -/
theorem complete_coreOB (hU : ModalSys.upOn = true) {Γ : Ctx} [Γ.Presented] (hna : Γ.NoTopAt)
    {l : List Entry} (C : Chain σ Γ (ctxOfE l)) (hC : C.TgtNTA) (hh : C.Homeless)
    {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} (hΔu : ∀ ψ ∈ Δ, ψ.upCount = 0)
    (hφu : φ.upCount = 0) (hval : ValidO Δ φ) : Provable Δ φ := by
  let F := C.toFlatH hU hC hh
  refine F.prov (completenessOB hU (fun ψ hψ => ?_)
    (Nat.le_zero.mp ((Chain.toFlatH_upCount hU C hC hh φ).trans hφu.le)) ?_)
  · obtain ⟨ψ', hψ', rfl⟩ := List.mem_map.mp hψ
    exact Nat.le_zero.mp ((Chain.toFlatH_upCount hU C hC hh ψ').trans (hΔu ψ' hψ').le)
  · intro M hM w e _ hΔ
    rw [F.sat]
    exact hval M hM _ (Ctx.Presented.noProjLast _) (fun z _ _ hv => (hna z _ hv).elim)
      fun ψ hψ => (F.sat e ψ).mp (hΔ _ (List.mem_map_of_mem hψ))

/-- Completeness over the openings of a core, one opening at a time. -/
theorem complete_openingsOB (hU : ModalSys.upOn = true) {Γ : Ctx} [Γ.Presented]
    (hna : Γ.NoTopAt) {l : List Entry} (C : Chain σ Γ (ctxOfE l)) (hC : C.TgtNTA)
    (hh : C.Homeless) : ∀ (L : List VarSymb), Γ.OptEffA L →
      ∀ {Δ : List (WFF σ (Γ.optIns L) 0)} {φ : WFF σ (Γ.optIns L) 0},
        (∀ ψ ∈ Δ, ψ.upCount = 0) → φ.upCount = 0 → ValidO Δ φ → Provable Δ φ
  | [], _, _, _, hΔu, hφu, hval => complete_coreOB hU hna C hC hh hΔu hφu hval
  | y :: L, h, _, _, hΔu, hφu, hval => by
      letI := Ctx.presentedOptIns (Γ := Γ) L
      letI := Ctx.presentedOptIns (Γ := Γ) (y :: L)
      have hy : (Γ.optIns L).wit y = some (h y List.mem_cons_self).choose := by
        rw [Ctx.optIns_wit]; exact (h y List.mem_cons_self).choose_spec
      exact complete_optInU (obO hU) hy
        (complete_openingsOB hU hna C hC hh L fun z hz => h z (List.mem_cons_of_mem _ hz))
        hΔu hφu hval

/-- ⭐**Completeness for weak B with `◇⁰` at every root presentation, for `⇑`-free sequents**
    (T, 4 and 5 off; D either way): a `⇑`-free sequent valid at a well-formed root presentation
    is provable. -/
theorem completenessOB_presented (hU : ModalSys.upOn = true) (e : CtxExpr) (he : e.Wf)
    (hr : e.Root) {Δ : List (WFF σ e.denote 0)} {φ : WFF σ e.denote 0}
    (hΔu : ∀ ψ ∈ Δ, ψ.upCount = 0) (hφu : φ.upCount = 0) (hval : ValidO Δ φ) :
    Provable Δ φ := by
  let N' := obnf (σ := σ) hU e he.1 he.2 hr
  let N := N'.1
  letI : N.core.denote.Presented := ⟨N.core, N.fresh, rfl⟩
  have key : ∀ (Γ : Ctx) (_ : Γ = N.core.denote.optIns N.L) {Δ : List (WFF σ Γ 0)}
      {φ : WFF σ Γ 0}, (∀ ψ ∈ Δ, ψ.upCount = 0) → φ.upCount = 0 → ValidO Δ φ →
        Provable Δ φ := by
    intro Γ hΓ
    subst hΓ
    exact complete_openingsOB hU N.nta N.ch N.tgt N'.2 N.L N.eff
  exact key _ N.eq hΔu hφu hval

end OBArrow

end V12M
