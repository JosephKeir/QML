import QML.QML_v12m_GLift
import QML.QML_v12m_GRealStepW

/-!
# QML v12m — the growing tree: the lift with arrow witnesses

Strong 4 with `◇⁰` and no T (docs §12.58, 4d-C): the lift along a `□`-edge whose translation
carries a witness map (`eSW`, §12.57).

* *The seed* (`liftSeedW`): `◇ χ(m.keep)` for every `χ(e)` whose reading at `n` — the edge's
  witness-aware translation, `e ↦ n` — the target holds.  `keep_lift`'s slot gets no witness, so
  the seed never mentions the lifted root's own; it is consistent with the source by the rule
  (⭐`glift_consistentW`, `glift_consistent`'s argument with `GTransferW`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature}

/-! ## The seed, read with the edge's witnesses -/

/-- `χ(n)`: a slot formula of the parent's `□` view read in the target, the old view by the edge's
    witness-aware translation and the slot at the term. -/
noncomputable def liftTgtW {T : VarType} {ls lt : List Entry} {f : VarSymb → LEnt σ}
    (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f) {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw) {a : Ann T} (t : Term σ (ctxOfE lt) T a)
    (χ : WFF σ (((ctxOfE ls).kView none).insert (.bnd 0) T) 1) : WFF σ (ctxOfE lt) 0 :=
  WFF.instantiate Ctx.NoSlots.slots t
    (WFF.subst (VarSymb.shiftSlot (eIdxW f fw) 0 0)
      ((eSW σ (ctxOfE lt) f fw).under 0 0 T (Ctx.NoSlots.slots (Γ := ctxOfE lt)).root)
      (Subst.ok_under (ok_eSW hf hw) T _)
      (Subst.coh_under (ok_eSW hf hw) (coh_eSW hf hw) Ctx.NoSlots.slots T _)
      ((Ctx.NoSlots.slots (Γ := (ctxOfE ls).kView none)).insert T)
      ((Ctx.NoSlots.slots (Γ := ctxOfE lt)).insert T) χ)

/-- The target's reading of `χ(e)` at `n` gives the translation of `∃e. χ(e)`. -/
theorem provable_ex_liftTgtW {T : VarType} {ls lt : List Entry} {f : VarSymb → LEnt σ}
    (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f) {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw) {a : Ann T} (t : Term σ (ctxOfE lt) T a)
    (χ : WFF σ (((ctxOfE ls).kView none).insert (.bnd 0) T) 1) :
    Provable [liftTgtW hf hw t χ]
      (WFF.subst (eIdxW f fw) (eSW σ (ctxOfE lt) f fw) (ok_eSW hf hw) (coh_eSW hf hw)
        Ctx.NoSlots.slots Ctx.NoSlots.slots (WFF.ex T χ)) :=
  ⟨Proof.ex_intro T t (Proof.lookup List.mem_cons_self)⟩

/-- ⭐The lifted root's **seed**, with the edge's witnesses: `◇ χ(m.keep)` for every `χ(e)` whose
    reading at `n` the target holds. -/
noncomputable def liftSeedW (hF : ModalSys.Four = true) {T : VarType} (hl : T.liftable = true)
    {ls lt : List Entry} {f : VarSymb → LEnt σ} (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f)
    {fw : VarSymb → ℕ} (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw) {a : Ann T}
    (t : Term σ (ctxOfE lt) T a) (N : Set (WFF σ (ctxOfE lt) 0)) :
    Set (WFF σ ((ctxOfE ls).insert (.free ls.length) T) 0) :=
  {φ | ∃ χ, liftTgtW hf hw t χ ∈ N ∧
    φ = kLiftRead hF hl none (kDecl_none _) (ctxOfE_fresh le_rfl) χ}

/-- ⭐**The lift's seed is consistent with the source** (`Proof.keep_lift`), with the edge's
    witnesses: given the witness-aware transfer, every `χ(e)` true of `n` in the target is
    `◇`-true of a fresh `m.keep`.  With `Opt` on 5 is off, so the lift is by flag
    (`T.liftableR`) and the rule needs no closed sentence. -/
theorem glift_consistentW (hF : ModalSys.Four = true) (hO : ModalSys.Opt = true) {T : VarType}
    (hl : T.liftable = true) {ls lt : List Entry} {M : Set (WFF σ (ctxOfE ls) 0)}
    (hM : Theory.IsMCS M) {N : Set (WFF σ (ctxOfE lt) 0)} (hN : Theory.IsMCS N)
    {f : VarSymb → LEnt σ} (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f) {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw)
    (htr : GTransferW M (ctxOfE ls) (Ctx.Le.refl _) N f fw hf hw) {a : Ann T}
    (t : Term σ (ctxOfE lt) T a) :
    Theory.Consistent (WFF.weaken (ctxOfE_fresh (l := ls) le_rfl).root T '' M ∪
      liftSeedW hF hl hf hw t N) := by
  rintro ⟨L, hL, p⟩
  have hk : KDecl (ctxOfE ls) none := kDecl_none _
  have hc := ctxOfE_fresh (l := ls) le_rfl
  obtain ⟨χ, hχ, hder⟩ := list_reduce_d (fun χ => liftTgtW hf hw t χ ∈ N) .top WFF.and
    hN.top_mem (fun h₁ h₂ => hN.and_mem_iff.mpr ⟨h₁, h₂⟩) (kLiftRead hF hl none hk hc)
    (fun a b => (kLiftRead_and hF hl none hk hc a b).1)
    (fun a b => (kLiftRead_and hF hl none hk hc a b).2)
    (WFF.weaken hc.root T '' M) L (fun δ hδ => hL δ hδ)
  obtain ⟨Δ, hΔ, ⟨q⟩⟩ := derives_of_derives hder p
  obtain ⟨Δ₀, h₀, h₁⟩ := exists_hyps_cons_map (P := fun x => x ∈ M) (WFF.weaken hc.root T)
    (kLiftRead hF hl none hk hc χ) Δ (fun δ hδ => by
      rcases hΔ δ hδ with ⟨x, hx, rfl⟩ | h
      · exact Or.inr ⟨x, hx, rfl⟩
      · exact Or.inl (Set.mem_singleton_iff.mp h))
  -- The kept object's possibility is in the source: otherwise its refutation transfers.
  have hdia : kDia none hk (WFF.ex T χ) ∈ M := by
    by_contra hnd
    have hb := not_kDia_mem hM none hk hnd
    have ht := htr _ (by rw [WFF.mono_refl]; exact hb)
    have hex := hN.closed ⟨[liftTgtW hf hw t χ], fun x hx => by
      rw [List.mem_singleton.mp hx]; exact hχ, provable_ex_liftTgtW hf hw t χ⟩
    exact hN.neg_mem_iff.mp ht hex
  -- With `Opt` on the lift is by flag, so the rule needs no closed sentence.
  have hneed : ¬ (T.liftableR = false ∧ ModalSys.T = false) := fun h => by
    have h5 := five_of_liftable hl h.1
    have := ModalSys.noOpt_of_Five h5
    rw [hO] at this
    cases this
  apply hM.1
  refine ⟨kDia none hk (WFF.ex T χ) :: Δ₀, fun x hx => ?_,
    ⟨Proof.kKeepLift hF hl none hk χ (fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hneed) ls.length hc
      (ψ := .bot) (Proof.lookup List.mem_cons_self) (Proof.ofSubset (fun y hy => ?_) q)⟩⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hdia
    · exact h₀ x hx
  · rcases List.mem_cons.mp (h₁ y hy) with rfl | hy'
    · exact List.mem_cons_self
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hz))

/-! ## The edge's entries, with the new root's witnesses absent -/

/-- `eS` with witness entries: the new root `n`'s absent, every other witness renamed by `w` (to
    itself in an abstraction, to its witness root in a translation). -/
noncomputable def eSWR (σ : Signature) (Δ : Ctx) (g : VarSymb → LEnt σ) (w : VarSymb → VarSymb)
    (n : ℕ) : Subst σ Δ where
  ty := (eS σ Δ g).ty
  wit y := if y.rt = .free n then .absent else .ren (w y)

/-- Its index map: at a `dia` level step and at a level-free address by `w`, elsewhere `eIdx g`. -/
def eIdxR (g : VarSymb → LEnt σ) (w : VarSymb → VarSymb) (a : VarSymb) : VarSymb :=
  match splitLevel a.path with
  | some (q, s, k) =>
      if s = .dia then (w ((VarSymb.root a.rt).ext q)).ext (.dia :: k)
      else entIdx (g (.step ((VarSymb.root a.rt).ext q) s)) k
  | none => w a

theorem eIdxR_item (g : VarSymb → LEnt σ) (w : VarSymb → VarSymb) {u : VarSymb}
    (hu : PPath u.path) {s : Step} (hs : s.isStruct = false) (hd : s ≠ .dia) (p : List Step) :
    eIdxR g w ((VarSymb.step u s).ext p) = entIdx (g (.step u s)) p := by
  unfold eIdxR
  rw [VarSymb.ext_path, VarSymb.ext_rt]
  rw [show (VarSymb.step u s).path ++ p = u.path ++ s :: p by
    change (u.path ++ [s]) ++ p = _
    simp, splitLevel_ppath hu hs p]
  change (if s = .dia then _ else entIdx (g (.step ((VarSymb.root u.rt).ext u.path) s)) p) = _
  rw [if_neg hd, ← VarSymb.eq_root_ext u]

theorem eIdxR_wit (g : VarSymb → LEnt σ) (w : VarSymb → VarSymb) {y : VarSymb}
    (hy : PPath y.path) : ∀ {p : List Step}, WitPath p → eIdxR g w (y.ext p) = (w y).ext p
  | [], _ => by
      unfold eIdxR
      change (match splitLevel y.path with
        | some (q, s, k) => _
        | none => w y) = _
      rw [splitLevel_ppath_none hy]
      rfl
  | .dia :: k, _ => by
      unfold eIdxR
      rw [VarSymb.ext_path, VarSymb.ext_rt, splitLevel_ppath hy (s := .dia) rfl k]
      change (if Step.dia = .dia then _ else _) = _
      rw [if_pos rfl, ← VarSymb.eq_root_ext y]
  | .box :: _, h => (h : False).elim
  | .keep :: _, h => (h : False).elim
  | .fst :: _, h => (h : False).elim
  | .snd :: _, h => (h : False).elim
  | .here :: _, h => (h : False).elim
  | .at :: _, h => (h : False).elim

theorem ok_eSWR {Γ : Ctx} [Γ.Flat] {n : ℕ} {A : VarType} {Δ : Ctx} {g : VarSymb → LEnt σ}
    {w : VarSymb → VarSymb} (hg : EntOk (Γ.insert (.free n) A).boxIn Δ g)
    (hw : ∀ y X, Γ.boxIn.wit y = some X → Δ.wit (w y) = some X) :
    Subst.Ok (Γ.insert (.free n) A).boxIn (eSWR σ Δ g w n) := by
  refine ⟨fun v T hl hT => ?_, fun _ y X hy => ?_⟩
  · obtain ⟨u, s, rfl, -, -⟩ := boxIn_item hT
    change ((eS σ Δ g) (.step u s)).OkRef T
    rw [eS_item g hl]
    exact hg _ T hl hT
  · change (if y.rt = .free n then WitE.absent else .ren _).OkW X
    split_ifs with hrt
    · trivial
    · obtain ⟨hO, hk, hr⟩ := Ctx.boxIn_wit.mp hy
      rw [Ctx.ref_insert_ne A hrt] at hr
      exact hw y X (Ctx.boxIn_wit.mpr ⟨hO, hk, hr⟩)

theorem coh_eSWR {Γ : Ctx} [Γ.Flat] {n : ℕ} {A : VarType} {Δ : Ctx} {g : VarSymb → LEnt σ}
    {w : VarSymb → VarSymb} (hg : EntOk (Γ.insert (.free n) A).boxIn Δ g)
    (hw : ∀ y X, Γ.boxIn.wit y = some X → Δ.wit (w y) = some X)
    (hhome : Subst.HomesFit (Γ.insert (.free n) A).boxIn (eSWR σ Δ g w n) := by homes_fit) :
    Subst.Coh (eIdxR g w) (Γ.insert (.free n) A).boxIn (eSWR σ Δ g w n) := by
  refine Subst.coh_of (ok_eSWR hg hw) (hhome := hhome) ?_ ?_ (fun _ y X _ _ hyd _ => ?_)
    (fun _ y X _ _ hyd _ _ => ?_) (fun y X _ _ hyd _ => ?_) (fun y X _ _ hyd _ => ?_)
  · intro v T hl hT p _
    obtain ⟨u, s, rfl, hu, -⟩ := boxIn_item hT
    have hd : s ≠ .dia := fun e => by
      subst e
      rw [boxIn_dia_none] at hT
      cases hT
    change ((eS σ Δ g) (.step u s)).idxAlong p = _
    rw [eS_item g hl, idxAlong_entOf (hg _ T hl hT) p, eIdxR_item g w hu hl hd p]
  · intro _ y X hy p hp _
    change (if y.rt = .free n then WitE.absent else .ren _).Lands p at hp
    change (if y.rt = .free n then WitE.absent else .ren _).idxAlong p = _
    split_ifs at hp ⊢
    · exact (hp : False).elim
    · have hu := ((inferInstance : (Γ.insert (.free n) A).Flat).addr
        (Ctx.boxIn_wit.mp hy).2.2).1
      exact (eIdxR_wit g w hu hp).symm
  · rw [boxIn_dia_none] at hyd
    cases hyd
  · rw [boxIn_dia_none] at hyd
    cases hyd
  · rw [boxIn_at_none] at hyd
    cases hyd
  · rw [boxIn_at_none] at hyd
    cases hyd

theorem noTm_eSWR (Δ : Ctx) (g : VarSymb → LEnt σ) (w : VarSymb → VarSymb) (n : ℕ) :
    (eSWR σ Δ g w n).NoTm := fun y hy => by
  change (if y.rt = .free n then WitE.absent else .ren _).isWit = true at hy
  change ∃ w, (if y.rt = .free n then WitE.absent else .ren _) = _
  split_ifs at hy ⊢
  · cases hy
  · exact ⟨_, rfl⟩


/-! ## The lift's abstractions, with witnesses -/

theorem witOk_lCtx2 (T : VarType) (ls : List Entry) :
    ∀ y X, (ctxOfE ls).boxIn.wit y = some X → (lCtx2 none T ls).wit (id y) = some X :=
  fun y X h => (lCtx2_le none T ls).wit y X h

theorem witOk_lCtx1 (T : VarType) (ls : List Entry) :
    ∀ y X, (ctxOfE ls).boxIn.wit y = some X → (lCtx1 none T ls).wit (id y) = some X :=
  fun y X h => (Ctx.le_insert (Ctx.NoSlots.slots (Γ := (ctxOfE (.decl T :: ls)).kView none)).root
    T.lr).wit y X (((ctxOfE_le_append [.decl T] ls).kView none).wit y X h)

/-- `ψ(e, y)` with witnesses: the lifted root's kept item at `e`, its residual at `y`, its
    witnesses absent, the older ones kept. -/
noncomputable def liftAbsW (hF : ModalSys.Four = true) (T : VarType) (hT : T.keepable = true)
    (ls : List Entry) (ψ : WFF σ ((ctxOfE (.decl T :: ls)).kView none) 0) :
    WFF σ (lCtx2 none T ls) 2 :=
  WFF.subst (eIdxR (gliftG (ofRen id) T ls.length (.inl (.root (.bnd 0))) (.bnd 1)) id)
    (eSWR σ (lCtx2 none T ls) (gliftG (ofRen id) T ls.length (.inl (.root (.bnd 0))) (.bnd 1))
      id ls.length)
    (ok_eSWR (Γ := ctxOfE ls) (itemOk_liftAbs hF none T hT ls (kOld_none _)) (witOk_lCtx2 T ls))
    (coh_eSWR (Γ := ctxOfE ls) (itemOk_liftAbs hF none T hT ls (kOld_none _))
      (witOk_lCtx2 T ls))
    Ctx.NoSlots.slots (lCtx2_slots none T ls) ψ

/-- ⭐The seed formula refuting a realisation of `ψ`, with witnesses: `χ(e) := ¬∃y. ψ(e, y)`. -/
noncomputable def liftChiW (hF : ModalSys.Four = true) (T : VarType) (hT : T.keepable = true)
    (ls : List Entry) (ψ : WFF σ ((ctxOfE (.decl T :: ls)).kView none) 0) :
    WFF σ (((ctxOfE ls).kView none).insert (.bnd 0) T) 1 :=
  (WFF.ex T.lr (liftAbsW hF T hT ls ψ)).neg

/-- `ψ(m.keep, y)` with witnesses: the residual at `y`, the lifted root's witnesses absent. -/
noncomputable def liftResW (hF : ModalSys.Four = true) (T : VarType) (hT : T.keepable = true)
    (ls : List Entry) (ψ : WFF σ ((ctxOfE (.decl T :: ls)).kView none) 0) :
    WFF σ (lCtx1 none T ls) 1 :=
  WFF.subst (eIdxR (gliftG (ofRen id) T ls.length (.inl (mKeep ls)) (.bnd 0)) id)
    (eSWR σ (lCtx1 none T ls) (gliftG (ofRen id) T ls.length (.inl (mKeep ls)) (.bnd 0)) id
      ls.length)
    (ok_eSWR (Γ := ctxOfE ls) (itemOk_liftRes hF none T hT ls (kOld_none _)) (witOk_lCtx1 T ls))
    (coh_eSWR (Γ := ctxOfE ls) (itemOk_liftRes hF none T hT ls (kOld_none _))
      (witOk_lCtx1 T ls))
    Ctx.NoSlots.slots ((Ctx.NoSlots.slots (Γ := (ctxOfE (.decl T :: ls)).kView none)).insert T.lr)
    ψ

theorem instantiate_liftChiW (hF : ModalSys.Four = true) (T : VarType) (hT : T.keepable = true)
    (ls : List Entry) (hs : ((ctxOfE (.decl T :: ls)).kView none).SlotsFrom 0)
    (hle : (((ctxOfE ls).kView none).insert (.bnd 0) T).Le
      (((ctxOfE (.decl T :: ls)).kView none).insert (.bnd 0) T))
    (h : ((ctxOfE (.decl T :: ls)).kView none).ref (mKeep ls) = some T)
    (ψ : WFF σ ((ctxOfE (.decl T :: ls)).kView none) 0) :
    WFF.instantiate hs (Term.eta (mKeep ls) T h) (WFF.mono hle (liftChiW hF T hT ls ψ)) =
      (WFF.ex T.lr (liftResW hF T hT ls ψ)).neg := by
  unfold liftChiW WFF.instantiate WFF.substRoot
  simp only [WFF.mono, WFF.subst]
  congr 2
  unfold liftAbsW liftResW
  rw [WFF.subst_mono _ _ _ _ (lCtx2_slots none T ls)]
  refine WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _ ?_ ψ
  refine Subst.sim_of ?_ fun _ y X _ => ?_
  rotate_left
  · change WitE.Sim X (if y.rt = .free ls.length then .absent else .ren y)
      ((if y.rt = .free ls.length then WitE.absent else .ren y).comp _ _ _)
    split_ifs
    · exact .refl _
    · wit_refl
  intro v T' hl hv
  obtain ⟨u, s, rfl, -, U, hU⟩ := kView_item hv
  have hs' : s.isStruct = false := hl
  change SubE.Sim T' (eS σ _ (gliftG (ofRen id) T ls.length (.inl (mKeep ls)) (.bnd 0)) (.step u s))
    ((eS σ _ (gliftG (ofRen id) T ls.length (.inl (.root (.bnd 0))) (.bnd 1))
      (.step u s)).comp _ _ _)
  rw [eS_item _ hs', eS_item _ hs']
  by_cases hrt : u.rt = .free ls.length
  · by_cases hnk : u = .root (.free ls.length) ∧ s = .keep
    · obtain ⟨rfl, rfl⟩ := hnk
      have e := kView_mKeep (kOld_none _) hv
      subst T'
      rw [gliftG_keep, gliftG_keep]
      change SubE.Sim T _ ((Subst.under _ _ _ T.lr _).at (.root (.bnd 0)))
      rw [at_under_root_ne _ _ (fun h => by cases h), single_raw_root]
      change SubE.Sim T _ (.tm (Term.mono _ (Term.eta _ T h)))
      rw [Term.mono_eta]
      exact .ren_eta _ _
    · rw [gliftG_res hrt hnk, gliftG_res hrt hnk]
      change SubE.Sim T' _ ((Subst.under _ _ _ T.lr _).at
        ((VarSymb.root (.bnd 1)).ext (lPath T u.path s)))
      rw [at_ext_ren _ _ (ppath_lPath _ _ _) (at_under_root _ _)]
      exact .refl _
  · rw [gliftG_old hrt, gliftG_old hrt]
    change SubE.Sim T' _ ((Subst.under _ _ _ T.lr _).at (.step u s))
    rw [Subst.at_nonproj _ hl, under_raw_ne _ _ (fun h => by cases h),
      single_raw_ne (fun h => by cases h)]
    exact .refl _

/-- The residual tuple realises the residual slot, the lifted root's witnesses read absent. -/
theorem instantiate_rtup_liftResW (hF : ModalSys.Four = true) (T : VarType)
    (hT : T.keepable = true) (ls : List Entry)
    (ψ : WFF σ ((ctxOfE (.decl T :: ls)).kView none) 0) :
    WFF.instantiate Ctx.NoSlots.slots
      (Term.mono (Ctx.le_boxIn_kView _ none)
        (rtup hF (.root (.free ls.length)) T (ctxOfE_ref_new T ls)))
      (liftResW hF T hT ls ψ) =
      WFF.subst id (absR σ _ ls.length) (ok_absR T (ctxOfE ls) ls.length)
        (coh_absR T (ctxOfE ls) ls.length) Ctx.NoSlots.slots Ctx.NoSlots.slots ψ := by
  unfold WFF.instantiate WFF.substRoot liftResW
  refine WFF.subst_comp _ _ (absR σ _ ls.length) _ _ _ _ (ok_absR T (ctxOfE ls) ls.length)
    (coh_absR T (ctxOfE ls) ls.length) _ _ _ ?_ ψ
  refine Subst.sim_of ?_ fun _ y X _ => ?_
  rotate_left
  · change WitE.Sim X (if y.rt = .free ls.length then .absent else .ren y)
      ((if y.rt = .free ls.length then WitE.absent else .ren y).comp _ _ _)
    split_ifs
    · exact .refl _
    · wit_refl
  intro v T' hl hv
  obtain ⟨u, s, rfl, hup, U, hU⟩ := kView_item (Γ := ctxOfE (.decl T :: ls)) (k := none) hv
  have hs' : s.isStruct = false := hl
  change SubE.Sim T' (.ren (.step u s))
    ((eS σ _ (gliftG (ofRen id) T ls.length (.inl (mKeep ls)) (.bnd 0)) (.step u s)).comp _ _ _)
  rw [eS_item _ hs']
  by_cases hrt : u.rt = .free ls.length
  · by_cases hnk : u = .root (.free ls.length) ∧ s = .keep
    · obtain ⟨rfl, rfl⟩ := hnk
      rw [gliftG_keep]
      change SubE.Sim T' _ ((Subst.single (.bnd 0) _).at (mKeep ls))
      rw [Subst.single_at_ne (fun h => by cases h)]
      exact .refl _
    · rw [gliftG_res hrt hnk]
      change SubE.Sim T' _ ((Subst.single (.bnd 0) _).at
        ((VarSymb.root (.bnd 0)).ext (lPath T u.path s)))
      have hwalk : T.walk u.path = some U := by
        have e := Ctx.ref_ext_ppath (ctxOfE (.decl T :: ls)) u.path (.root u.rt) hup
        rw [← VarSymb.eq_root_ext u, hU, hrt, ctxOfE_ref_new] at e
        exact e.symm
      have hit : (ctxOfE (.decl T :: ls)).boxIn.ref (.step u s) = some T' := by
        rw [Ctx.ref_nonproj _ hl]
        exact kView_boxIn (kOld_none _) hrt hv
      have hnk' : ¬ (u.path = [] ∧ s = .keep) := fun ⟨hp, hk⟩ =>
        hnk ⟨by rw [VarSymb.eq_root_ext u, hp, hrt]; rfl, hk⟩
      rw [at_lPath_rtupB hF (Ctx.le_boxIn_kView _ none) _ ModalSys.keepOnly rfl hs' T hT u.path
        (.root (.free ls.length)) (.root (.bnd 0)) (ctxOfE_ref_new T ls) hup hwalk
        (Subst.at_single_root _ _) hnk' u (by rw [← hrt]; exact VarSymb.eq_root_ext u) hit,
        Term.mono_eta]
      exact .ren_eta _ _
  · rw [gliftG_old hrt]
    change SubE.Sim T' _ ((Subst.single (.bnd 0) _).at (.step u s))
    rw [Subst.single_at_ne (by
      change u.rt ≠ _
      obtain ⟨r, hr⟩ := (reach_ppathC inferInstance hU).2
      rw [hr]
      exact fun h => by cases h)]
    exact .refl _

/-- ⭐**For a case split over the lifted root's witnesses, the residual tuple gives the formula
    back.** -/
theorem instantiate_rtup_liftResW_split (hF : ModalSys.Four = true) (T : VarType)
    (hT : T.keepable = true) (ls : List Entry)
    (ψ : WFF σ ((ctxOfE (.decl T :: ls)).kView none) 0) :
    letI : ((ctxOfE ls).insert (.free ls.length) T).Presented := presented_ctxOfE (.decl T :: ls)
    WFF.instantiate Ctx.NoSlots.slots
      (Term.mono (Ctx.le_boxIn_kView _ none)
        (rtup hF (.root (.free ls.length)) T (ctxOfE_ref_new T ls)))
      (liftResW hF T hT ls (WFF.split _ (rWits ls.length T) (rWits_ok (Γ := ctxOfE ls) T) ψ)) =
      WFF.split _ (rWits ls.length T) (rWits_ok (Γ := ctxOfE ls) T) ψ := by
  letI : ((ctxOfE ls).insert (.free ls.length) T).Presented := presented_ctxOfE (.decl T :: ls)
  rw [instantiate_rtup_liftResW hF T hT ls]
  refine (WFF.Indep.split _ _ (rWits_ok (Γ := ctxOfE ls) T) ∅ ψ (WFF.indep_empty ψ) _ id id _
    (Subst.idS σ _) _ Subst.ok_idS _ Subst.coh_idS _
    ⟨fun v T _ => ?_, fun _ y Y hy hyS => ?_, by simhomes_triv⟩
    ).trans (WFF.subst_id _ _ _ _)
  · rw [at_absR, Subst.at_idS]
    exact .refl _
  · change WitE.Sim Y (if y.rt = .free ls.length then .absent else .ren y) (.ren y)
    split_ifs with hrt
    · exact absurd (Or.inr ⟨Y, mem_rWits (Γ := ctxOfE ls) hy hrt⟩) hyS
    · exact .refl _

/-- The seed formula read at the lifted root, with witnesses. -/
theorem kLiftRead_liftChiW (hF : ModalSys.Four = true) {T : VarType} (hl : T.liftable = true)
    {ls : List Entry} (ψ : WFF σ ((ctxOfE (.decl T :: ls)).kView none) 0) :
    kLiftRead hF hl none (kDecl_none _) (ctxOfE_fresh le_rfl)
        (liftChiW hF T (VarType.keepable_of_liftable hl) ls ψ) =
      kDia (Γ := ctxOfE (.decl T :: ls)) none (kDecl_none _)
        (WFF.ex T.lr (liftResW hF T (VarType.keepable_of_liftable hl) ls ψ)).neg := by
  have h := (Ctx.le_boxIn_kView _ none).ref (Ctx.ref_keep_of' hF (ctxOfE_ref_new T ls)
    (VarType.keepable_of_liftable hl))
  exact (kLiftRead_eq hF hl none (kDecl_none _) (ctxOfE_fresh le_rfl) _ Ctx.NoSlots.slots h
    (((ctxOfE_le_append [.decl T] ls).kView none).insert (.bnd 0) T)).trans
    (congrArg _ (instantiate_liftChiW hF T _ ls _ _ h ψ))

/-! ## The target's reading, with witnesses -/

theorem witOkE_ins {ls lt : List Entry} {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw) (B : VarType) :
    WitOkE (ctxOfE ls) ((ctxOfE lt).insert (.bnd 0) B) fw :=
  witOkE_le hw (Ctx.le_insert (Ctx.NoSlots.slots (Γ := ctxOfE lt)).root B)

/-- `ψ` read in the target with the lifted root's kept item at `n`, its residual at the slot, its
    witnesses absent, the older ones by `fw`. -/
noncomputable def liftTrW (hF : ModalSys.Four = true) {T : VarType} (hT : T.keepable = true)
    {ls lt : List Entry} {f : VarSymb → LEnt σ} (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f)
    {fw : VarSymb → ℕ} (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw) {a : Ann T}
    (t : Term σ (ctxOfE lt) T a) (ψ : WFF σ ((ctxOfE (.decl T :: ls)).kView none) 0) :
    WFF σ ((ctxOfE lt).insert (.bnd 0) T.lr) 1 :=
  WFF.subst (eIdxW (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩) (.bnd 0)) fw)
    (eSWA σ ((ctxOfE lt).insert (.bnd 0) T.lr) (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩) (.bnd 0))
      fw ls.length)
    (ok_eSWA (Γ := ctxOfE ls) (itemOk_liftTr hF hT (kOld_none _) hf t) (witOkE_ins hw T.lr))
    (coh_eSWA (Γ := ctxOfE ls) (itemOk_liftTr hF hT (kOld_none _) hf t) (witOkE_ins hw T.lr))
    Ctx.NoSlots.slots ((Ctx.NoSlots.slots (Γ := ctxOfE lt)).insert T.lr) ψ

/-- ⭐**The target's reading of the seed formula, with witnesses**: `χ(n) = ¬∃y. ψ(n, y)`. -/
theorem liftTgtW_liftChiW (hF : ModalSys.Four = true) {T : VarType} (hT : T.keepable = true)
    {ls lt : List Entry} {f : VarSymb → LEnt σ} (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f)
    {fw : VarSymb → ℕ} (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw) {a : Ann T}
    (t : Term σ (ctxOfE lt) T a) (ψ : WFF σ ((ctxOfE (.decl T :: ls)).kView none) 0) :
    liftTgtW hf hw t (liftChiW hF T hT ls ψ) = (WFF.ex T.lr (liftTrW hF hT hf hw t ψ)).neg := by
  have hM := itemOk_liftMid hF hT (kOld_none ls.length) hf
  have h₁ := Ctx.le_insert (Ctx.NoSlots.slots (Γ := ctxOfE lt)).root T
  have h₂ := Ctx.le_insert ((Ctx.NoSlots.slots (Γ := ctxOfE lt)).insert T).root T.lr
  have hwM := witOkE_le hw (h₁.trans h₂)
  have hMs : (((ctxOfE lt).insert (.bnd 0) T).insert (.bnd 1) T.lr).SlotsFrom 2 :=
    ((Ctx.NoSlots.slots (Γ := ctxOfE lt)).insert T).insert T.lr
  unfold liftTgtW liftChiW WFF.instantiate WFF.substRoot
  simp only [WFF.subst]
  congr 2
  unfold liftAbsW liftTrW
  rw [WFF.subst_comp _ _ (eSWA σ _ (gliftG f T ls.length (.inl (.root (.bnd 0))) (.bnd 1)) fw
    ls.length) _ _ _ _ (ok_eSWA (Γ := ctxOfE ls) hM hwM) (coh_eSWA (Γ := ctxOfE ls) hM hwM) _ _
    hMs ?sim1 ψ]
  · refine WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _ ?sim2 ψ
    refine Subst.sim_of ?_ fun _ y X _ => ?_
    rotate_left
    · change WitE.Sim X (if y.rt = .free ls.length then .absent else .ren (.root (.free (fw y))))
        ((if y.rt = .free ls.length then WitE.absent else .ren (.root (.free (fw y)))).comp
          _ _ _)
      split_ifs
      · exact .refl _
      · wit_refl
    intro v T' hl hv
    obtain ⟨u, s, rfl, -, U, hU⟩ := kView_item hv
    have hs' : s.isStruct = false := hl
    change SubE.Sim T' (eS σ _ (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩) (.bnd 0)) (.step u s))
      ((eS σ _ (gliftG f T ls.length (.inl (.root (.bnd 0))) (.bnd 1)) (.step u s)).comp _ _ _)
    rw [eS_item _ hs', eS_item _ hs']
    by_cases hrt : u.rt = .free ls.length
    · by_cases hnk : u = .root (.free ls.length) ∧ s = .keep
      · obtain ⟨rfl, rfl⟩ := hnk
        have e := kView_mKeep (kOld_none _) hv
        subst T'
        rw [gliftG_keep, gliftG_keep]
        change SubE.Sim T _ ((Subst.under _ _ _ T.lr _).at (.root (.bnd 0)))
        rw [at_under_root_ne _ _ (fun h => by cases h), single_raw_root]
        rw [entOf_tm (Ctx.le_insert (Ctx.NoSlots.slots (Γ := ctxOfE lt)).root T.lr) t]
        exact .refl _
      · rw [gliftG_res hrt hnk, gliftG_res hrt hnk]
        change SubE.Sim T' _ ((Subst.under _ _ _ T.lr _).at
          ((VarSymb.root (.bnd 1)).ext (lPath T u.path s)))
        rw [at_ext_ren _ _ (ppath_lPath _ _ _) (at_under_root _ _)]
        exact .refl _
    · rw [gliftG_old hrt, gliftG_old hrt]
      rw [kView_oldE hrt _ _ kindOk_none] at hv
      exact sim_comp_entOf (L := lt) (h₁.trans h₂)
        (Ctx.le_insert (Ctx.NoSlots.slots (Γ := ctxOfE lt)).root T.lr) _ _ _
        (fun w ⟨r, hr⟩ => at_ren_of _ _ fun w' hw' => by
          rw [under_raw_ne _ _ (fun h => by rw [h] at hw'; rw [hr] at hw'; cases hw'),
            single_raw_ne (fun h => by rw [h] at hw'; rw [hr] at hw'; cases hw')]
          rfl) (hf _ T' hl hv)
  case sim1 =>
    refine Subst.sim_of ?_ fun _ y X _ => ?_
    rotate_left
    · change WitE.Sim X (if y.rt = .free ls.length then .absent else .ren (.root (.free (fw y))))
        ((if y.rt = .free ls.length then WitE.absent else .ren (id y)).comp _ _ _)
      split_ifs
      · exact .refl _
      · wit_refl
    intro v T' hl hv
    obtain ⟨u, s, rfl, -, U, hU⟩ := kView_item (Γ := ctxOfE (.decl T :: ls)) (k := none) hv
    have hs' : s.isStruct = false := hl
    change SubE.Sim T' (eS σ _ (gliftG f T ls.length (.inl (.root (.bnd 0))) (.bnd 1)) (.step u s))
      ((eS σ _ (gliftG (ofRen id) T ls.length (.inl (.root (.bnd 0))) (.bnd 1))
        (.step u s)).comp _ _ _)
    rw [eS_item _ hs', eS_item _ hs']
    by_cases hrt : u.rt = .free ls.length
    · by_cases hnk : u = .root (.free ls.length) ∧ s = .keep
      · obtain ⟨rfl, rfl⟩ := hnk
        rw [gliftG_keep, gliftG_keep]
        change SubE.Sim T' _ ((Subst.under _ _ _ T.lr _).at (.root (.bnd 0)))
        rw [at_under_root_ne _ _ (fun h => by cases h), under_raw_root]
        exact .refl _
      · rw [gliftG_res hrt hnk, gliftG_res hrt hnk]
        change SubE.Sim T' _ ((Subst.under _ _ _ T.lr _).at
          ((VarSymb.root (.bnd 1)).ext (lPath T u.path s)))
        rw [at_ext_ren _ _ (ppath_lPath _ _ _) (at_under_root _ _)]
        exact .refl _
    · rw [gliftG_old hrt, gliftG_old hrt]
      change SubE.Sim T' _ ((Subst.under _ _ _ T.lr _).at (.step u s))
      rw [Subst.at_nonproj _ hl, under_raw_ne _ _ (fun h => by cases h),
        under_raw_ne _ _ (fun h => by cases h)]
      change ((ctxOfE (.decl T :: ls)).kView none) (.step u s) = some T' at hv
      rw [kView_oldE hrt _ _ kindOk_none] at hv
      change SubE.Sim T' _ (SubE.mono _ (SubE.mono _ ((eS σ (ctxOfE lt) f) (.step u s))))
      rw [eS_item _ hs', entOf_mono h₁ (hf _ T' hl hv),
        entOf_mono h₂ (okRef_entOf_mono h₁ (hf _ T' hl hv))]
      exact .refl _

/-! ## The edge's translation for a lifted root, with witnesses -/

/-- The base translation: `m.keep ↦ n`, the residual to the fresh `lt.length : T.lr`, the lifted
    root's witnesses absent, the older ones by `fw`. -/
noncomputable abbrev gliftArrowWA (hF : ModalSys.Four = true) {T : VarType}
    (hT : T.keepable = true) {ls lt : List Entry} {f : VarSymb → LEnt σ}
    (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f) {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw) {a : Ann T} (t : Term σ (ctxOfE lt) T a)
    (ψ : WFF σ ((ctxOfE (.decl T :: ls)).kView none) 0) : WFF σ (ctxOfE (.decl T.lr :: lt)) 0 :=
  WFF.subst (eIdxW (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩) (.free lt.length)) fw)
    (eSWA σ (ctxOfE (.decl T.lr :: lt)) (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩)
      (.free lt.length)) fw ls.length)
    (ok_eSWA (Γ := ctxOfE ls) (itemOk_gliftZ hF hT (kOld_none _) hf t)
      (witOkE_le hw (ctxOfE_le_append [.decl T.lr] lt)))
    (coh_eSWA (Γ := ctxOfE ls) (itemOk_gliftZ hF hT (kOld_none _) hf t)
      (witOkE_le hw (ctxOfE_le_append [.decl T.lr] lt)))
    Ctx.NoSlots.slots Ctx.NoSlots.slots ψ

/-- The base translation is `liftTrW` opened at the fresh variable. -/
theorem gliftArrowWA_openFree (hF : ModalSys.Four = true) {T : VarType}
    (hT : T.keepable = true) {ls lt : List Entry} {f : VarSymb → LEnt σ}
    (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f) {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw) {a : Ann T} (t : Term σ (ctxOfE lt) T a)
    (ψ : WFF σ ((ctxOfE (.decl T :: ls)).kView none) 0) :
    gliftArrowWA hF hT hf hw t ψ =
      WFF.openFree lt.length (ctxOfE_fresh le_rfl) Ctx.NoSlots.slots
        (liftTrW hF hT hf hw t ψ) := by
  unfold WFF.openFree liftTrW
  refine (WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _ ?_ ψ).symm
  refine Subst.sim_of ?_ fun _ y X _ => ?_
  rotate_left
  · change WitE.Sim X (if y.rt = .free ls.length then .absent else .ren (.root (.free (fw y))))
      ((if y.rt = .free ls.length then WitE.absent else .ren (.root (.free (fw y)))).comp _ _ _)
    split_ifs
    · exact .refl _
    · exact .refl _
  intro v T' hl hv
  obtain ⟨u, s, rfl, -, U, hU⟩ := kView_item hv
  have hs' : s.isStruct = false := hl
  change SubE.Sim T'
    (eS σ _ (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩) (.free lt.length)) (.step u s))
    ((eS σ _ (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩) (.bnd 0)) (.step u s)).comp _ _ _)
  rw [eS_item _ hs', eS_item _ hs']
  have hren : ∀ w : VarSymb, (∃ r, w.rt = .free r) →
      ((Subst.idRen (σ := σ) (ctxOfE lt)).toFree 0 lt.length T.lr
        (ctxOfE_fresh le_rfl).root).at w = .ren w := fun w ⟨r, hr⟩ =>
    at_ren_of _ _ fun w' hw' => by
      rw [Subst.toFree_ne _ _ _ _ (fun h => by rw [h] at hw'; rw [hr] at hw'; cases hw')]
      rfl
  by_cases hrt : u.rt = .free ls.length
  · by_cases hnk : u = .root (.free ls.length) ∧ s = .keep
    · obtain ⟨rfl, rfl⟩ := hnk
      have e := kView_mKeep (kOld_none _) hv
      subst T'
      rw [gliftG_keep, gliftG_keep]
      exact sim_comp_entOf (L := lt) (Ctx.le_insert (Ctx.NoSlots.slots (Γ := ctxOfE lt)).root T.lr)
        (ctxOfE_le_append [.decl T.lr] lt) _ _ _ hren (okRef_entOf_tm (Ctx.Le.refl _) t)
    · rw [gliftG_res hrt hnk, gliftG_res hrt hnk]
      change SubE.Sim T' _ ((Subst.toFree _ 0 lt.length T.lr _).at
        ((VarSymb.root (.bnd 0)).ext (lPath T u.path s)))
      rw [at_ext_ren _ _ (ppath_lPath _ _ _) (at_toFree_root _ _ _ _ _)]
      exact .refl _
  · rw [gliftG_old hrt, gliftG_old hrt]
    rw [kView_oldE hrt _ _ kindOk_none] at hv
    exact sim_comp_entOf (L := lt) (Ctx.le_insert (Ctx.NoSlots.slots (Γ := ctxOfE lt)).root T.lr)
      (ctxOfE_le_append [.decl T.lr] lt) _ _ _ hren (hf _ T' hl hv)

/-- ⭐**The edge's translation for a lifted root, with witnesses**: the base translation, the
    lifted root's witnesses to their roots (`Rr`). -/
noncomputable abbrev gliftArrowW (hF : ModalSys.Four = true) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {T : VarType} (hT : T.keepable = true) {ls lt : List Entry}
    {f : VarSymb → LEnt σ} (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f) {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw) {a : Ann T} (t : Term σ (ctxOfE lt) T a)
    {Rr : WitReal} (hRw : WitReal.wits Rr = rWits ls.length T)
    (hRf : Rr.Fresh (ctxOfE (.decl T.lr :: lt)))
    (ψ : WFF σ ((ctxOfE (.decl T :: ls)).kView none) 0) :
    WFF σ ((ctxOfE (.decl T.lr :: lt)).addWits Rr) 0 :=
  WFF.subst (Subst.buildIdx σ (eIdxW (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩)
      (.free lt.length)) fw) Rr hRf)
    (Subst.buildR (eSWA σ _ (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩) (.free lt.length)) fw
      ls.length) Rr hRf)
    (Subst.ok_buildR hO hk (ok_eSWA (Γ := ctxOfE ls) (itemOk_gliftZ hF hT (kOld_none _) hf t)
      (witOkE_le hw (ctxOfE_le_append [.decl T.lr] lt))) Rr hRf (realOK (Γs := ctxOfE ls) hRw))
    (Subst.coh_buildR hO hk (ok_eSWA (Γ := ctxOfE ls) (itemOk_gliftZ hF hT (kOld_none _) hf t)
      (witOkE_le hw (ctxOfE_le_append [.decl T.lr] lt)))
      (coh_eSWA (Γ := ctxOfE ls) (itemOk_gliftZ hF hT (kOld_none _) hf t)
        (witOkE_le hw (ctxOfE_le_append [.decl T.lr] lt))) Rr hRf (realOK (Γs := ctxOfE ls) hRw))
    Ctx.NoSlots.slots ((Ctx.NoSlots.slots (Γ := ctxOfE (.decl T.lr :: lt))).addWits Rr) ψ

/-! ## The lifted root realised, with witnesses -/

/-- One necessity of the lifted root is consistent with the grown child. -/
theorem gliftRealise_oneW (hF : ModalSys.Four = true) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {T : VarType} (hl : T.liftable = true) {ls lt : List Entry}
    {N : Set (WFF σ (ctxOfE lt) 0)} (hN : Theory.IsMCS N) {f : VarSymb → LEnt σ}
    (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f) {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw) {a : Ann T} (t : Term σ (ctxOfE lt) T a)
    {M' : Set (WFF σ (ctxOfE (.decl T :: ls)) 0)} (hM' : Theory.IsMCS M')
    (hseed : liftSeedW hF hl hf hw t N ⊆ M') {Rr : WitReal}
    (hRw : WitReal.wits Rr = rWits ls.length T) (hRf : Rr.Fresh (ctxOfE (.decl T.lr :: lt)))
    {ψ : WFF σ ((ctxOfE (.decl T :: ls)).kView none) 0}
    (hψ : kBox none (kDecl_none _) ψ ∈ M') :
    Theory.Consistent (WFF.mono ((ctxOfE_le_append [.decl T.lr] lt).trans
        (Ctx.le_addWits _ Rr hRf)) '' N ∪
      {gliftArrowW hF hO hk (VarType.keepable_of_liftable hl) hf hw t hRw hRf ψ}) := by
  have hT := VarType.keepable_of_liftable hl
  letI : ((ctxOfE ls).insert (.free ls.length) T).Presented := presented_ctxOfE (.decl T :: ls)
  have hZ := itemOk_gliftZ hF hT (kOld_none ls.length) hf t
  have hwZ := witOkE_le hw (ctxOfE_le_append [.decl T.lr] lt)
  rintro ⟨Δ, hΔ, ⟨p⟩⟩
  obtain ⟨Δ₀, h₀, h₁⟩ := exists_hyps_cons_map (P := fun x => x ∈ N)
    (WFF.mono ((ctxOfE_le_append [.decl T.lr] lt).trans (Ctx.le_addWits _ Rr hRf)))
    (gliftArrowW hF hO hk hT hf hw t hRw hRf ψ) Δ (fun δ hδ => by
      rcases hΔ δ hδ with ⟨x, hx, rfl⟩ | h
      · exact .inr ⟨x, hx, rfl⟩
      · exact .inl (Set.mem_singleton_iff.mp h))
  have p₁ := Proof.ofSubset h₁ p
  have eN : Δ₀.map (WFF.mono ((ctxOfE_le_append [.decl T.lr] lt).trans
        (Ctx.le_addWits _ Rr hRf))) =
      (Δ₀.map (WFF.mono (ctxOfE_le_append [.decl T.lr] lt))).map
        (WFF.mono (Ctx.le_addWits _ Rr hRf)) := by
    rw [List.map_map]
    exact List.map_congr_left fun φ _ => (WFF.mono_mono _ _ φ).symm
  -- The witness roots read away: a refutation from the base translation of the split.
  have p₂ := Proof.realWits hO hk Rr hRf (realOK (Γs := ctxOfE ls) hRw) _
    (ok_eSWA (Γ := ctxOfE ls) hZ hwZ) (coh_eSWA (Γ := ctxOfE ls) hZ hwZ)
    (noTm_eSWA _ _ _ _) _ ψ (Proof.castHyps (congrArg (_ :: ·) eN) p₁)
  rw [WFF.split_congr hRw _ (rWits_ok (Γ := ctxOfE ls) T)] at p₂
  by_cases hex : WFF.ex T.lr (liftTrW hF hT hf hw t
      (WFF.split _ (rWits ls.length T) (rWits_ok (Γ := ctxOfE ls) T) ψ)) ∈ N
  · -- The residual has a Henkin witness: the fresh variable.
    have hc := henkin_consistent hN.1 (Theory.Derives.of_mem hex) (ctxOfE_fresh (l := lt) le_rfl)
    rw [← gliftArrowWA_openFree] at hc
    refine hc ⟨_ :: Δ₀.map (WFF.mono (ctxOfE_le_append [.decl T.lr] lt)), fun x hx => ?_, ⟨p₂⟩⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (Set.mem_singleton _)
    · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
      exact .inl ⟨x₀, h₀ x₀ hx₀, rfl⟩
  · -- Otherwise the seed refutes the split at the lifted root, which `ψ` proves.
    have hneg : liftTgtW hf hw t (liftChiW hF T hT ls
        (WFF.split _ (rWits ls.length T) (rWits_ok (Γ := ctxOfE ls) T) ψ)) ∈ N := by
      rw [liftTgtW_liftChiW]
      exact hN.neg_mem_iff.mpr hex
    have hlr := hseed ⟨_, hneg, rfl⟩
    rw [kLiftRead_liftChiW] at hlr
    have hprov : Provable [ψ, (WFF.ex T.lr (liftResW hF T hT ls
        (WFF.split _ (rWits ls.length T) (rWits_ok (Γ := ctxOfE ls) T) ψ))).neg] .bot :=
      ⟨Proof.imp_elim (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
        (Proof.ex_intro T.lr (Term.mono (Ctx.le_boxIn_kView _ none)
          (rtup hF (.root (.free ls.length)) T (ctxOfE_ref_new T ls)))
          (Proof.conv (instantiate_rtup_liftResW_split hF T hT ls ψ).symm
            (Proof.ofSubset (fun y hy => by
              rw [List.mem_singleton.mp hy]; exact List.mem_cons_self)
              (Proof.split _ hO (rWits ls.length T) (rWits_ok (Γ := ctxOfE ls) T) ψ))))⟩
    exact (hM'.1 ⟨_, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hψ
      · rw [List.mem_singleton.mp hx]; exact hlr,
      kBox_kDia_bot none (kDecl_none _) hprov⟩).elim

/-- ⭐**The lifted root's residual is realised along the edge, with witnesses**: in a source
    theory holding the seed, whatever is `□`-necessary of the lifted root is consistent with the
    child grown by the residual's fresh variable and the lifted root's witness roots. -/
theorem gliftRealise_consistentW (hF : ModalSys.Four = true) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {T : VarType} (hl : T.liftable = true) {ls lt : List Entry}
    {N : Set (WFF σ (ctxOfE lt) 0)} (hN : Theory.IsMCS N) {f : VarSymb → LEnt σ}
    (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f) {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw) {a : Ann T} (t : Term σ (ctxOfE lt) T a)
    {M' : Set (WFF σ (ctxOfE (.decl T :: ls)) 0)} (hM' : Theory.IsMCS M')
    (hseed : liftSeedW hF hl hf hw t N ⊆ M') {Rr : WitReal}
    (hRw : WitReal.wits Rr = rWits ls.length T) (hRf : Rr.Fresh (ctxOfE (.decl T.lr :: lt))) :
    Theory.Consistent (WFF.mono ((ctxOfE_le_append [.decl T.lr] lt).trans
        (Ctx.le_addWits _ Rr hRf)) '' N ∪
      {φ | ∃ ψ, kBox none (kDecl_none _) ψ ∈ M' ∧
        φ = gliftArrowW hF hO hk (VarType.keepable_of_liftable hl) hf hw t hRw hRf ψ}) := by
  have hk' : KDecl (ctxOfE (.decl T :: ls)) none := kDecl_none _
  rintro ⟨L, hL, p⟩
  obtain ⟨ψ, hψ, hder⟩ := list_reduce (fun ψ => kBox none hk' ψ ∈ M')
    (by simpa only [WFF.mono_refl] using kBox_top_mem hM' (Ctx.Le.refl _) hk')
    (fun h₁ h₂ => by
      simpa only [WFF.mono_refl] using kBox_and_mem hM' (Ctx.Le.refl _) hk'
        (by rw [WFF.mono_refl]; exact h₁) (by rw [WFF.mono_refl]; exact h₂))
    (gliftArrowW hF hO hk (VarType.keepable_of_liftable hl) hf hw t hRw hRf) (fun _ _ => rfl)
    (WFF.mono ((ctxOfE_le_append [.decl T.lr] lt).trans (Ctx.le_addWits _ Rr hRf)) '' N) L
    (fun δ hδ => (hL δ hδ).imp id id)
  exact gliftRealise_oneW hF hO hk hl hN hf hw t hM' hseed hRw hRf hψ (derives_of_derives hder p)


/-! ## The lift's child, at its list -/

/-- ⭐**A lift's child list**: the residual's fresh variable, then, newer, the lifted root's
    witness roots — a realisation step's list (`realE`) with the residual for the `gc` image. -/
abbrev liftL (T : VarType) (tl : List Entry) : List Entry :=
  (Entry.decl T).wits ++ .decl T.lr :: tl

theorem suffix_liftL_res (T : VarType) (tl : List Entry) : (.decl T.lr :: tl) <:+ liftL T tl :=
  ⟨(Entry.decl T).wits, rfl⟩

theorem suffix_liftL (T : VarType) (tl : List Entry) : tl <:+ liftL T tl :=
  ⟨(Entry.decl T).wits ++ [.decl T.lr], by simp⟩

/-- The lift's item map types the grown view in the child. -/
theorem entOk_gliftR (hF : ModalSys.Four = true) {T : VarType} (hT : T.keepable = true)
    {ls lt : List Entry} {f : VarSymb → LEnt σ} (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f)
    {a : Ann T} (t : Term σ (ctxOfE lt) T a) :
    EntOk (ctxOfE (.decl T :: ls)).boxIn (ctxOfE (liftL T lt))
      (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩) (.free lt.length)) :=
  (itemOk_gliftZ hF hT (kOld_none _) hf t).le (ctxOfE_le_of_suffix (suffix_liftL_res T lt))

/-- ⭐**The lift's translation into its child**: the edge substitution with witnesses at the lift's
    item map and the grown witness map (`gextW`: the lifted root's witnesses at their roots). -/
noncomputable abbrev gliftR (hF : ModalSys.Four = true) {T : VarType} (hT : T.keepable = true)
    {ls lt : List Entry} {f : VarSymb → LEnt σ} (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f)
    {fw : VarSymb → ℕ} (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw) {a : Ann T}
    (t : Term σ (ctxOfE lt) T a) (ψ : WFF σ (ctxOfE (.decl T :: ls)).boxIn 0) :
    WFF σ (ctxOfE (liftL T lt)) 0 :=
  WFF.subst (eIdxW (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩) (.free lt.length))
      (gextW fw T ls.length lt))
    (eSW σ (ctxOfE (liftL T lt)) (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩) (.free lt.length))
      (gextW fw T ls.length lt))
    (ok_eSW (entOk_gliftR hF hT hf t) (witOkE_gextWB _ hw))
    (coh_eSW (entOk_gliftR hF hT hf t) (witOkE_gextWB _ hw)) Ctx.NoSlots.slots Ctx.NoSlots.slots
    ψ

/-- ⭐**The lift's realisation, carried to the child, is the lift's translation**. -/
theorem gliftArrowW_cast (hF : ModalSys.Four = true) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {T : VarType} (hT : T.keepable = true) {ls lt : List Entry}
    {f : VarSymb → LEnt σ} (hf : EntOk (ctxOfE ls).boxIn (ctxOfE lt) f) {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE ls) (ctxOfE lt) fw) {a : Ann T} (t : Term σ (ctxOfE lt) T a)
    (ψ : WFF σ (ctxOfE (.decl T :: ls)).boxIn 0) :
    gliftR hF hT hf hw t ψ =
      cast (congrArg (fun D => WFF σ D 0) (ctxOfE_witsB ls.length T (.decl T.lr) lt).symm)
        (gliftArrowW hF hO hk hT hf hw t (realR_wits ls.length T lt)
          (realR_freshB ls.length T _ lt) ψ) := by
  have hg := itemOk_gliftZ hF hT (kOld_none ls.length) hf t
  have key : ∀ (Δ' : Ctx) (e : (ctxOfE (.decl T.lr :: lt)).addWits (realR ls.length T lt) = Δ')
      (hok : Subst.Ok (ctxOfE (.decl T :: ls)).boxIn
        (eSW σ Δ' (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩) (.free lt.length))
          (gextW fw T ls.length lt)))
      (hcoh : Subst.Coh (eIdxW (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩) (.free lt.length))
          (gextW fw T ls.length lt)) (ctxOfE (.decl T :: ls)).boxIn
        (eSW σ Δ' (gliftG f T ls.length (.inr ⟨lt, T, a, t⟩) (.free lt.length))
          (gextW fw T ls.length lt)))
      (hΔ' : Δ'.SlotsFrom 0),
      WFF.subst _ _ hok hcoh Ctx.NoSlots.slots hΔ' ψ =
      cast (congrArg (fun D => WFF σ D 0) e)
        (gliftArrowW hF hO hk hT hf hw t (realR_wits ls.length T lt)
          (realR_freshB ls.length T _ lt) ψ) := by
    intro Δ' e hok hcoh hΔ'
    subst e
    exact WFF.subst_congr _ _ _ _ _ _ _ _ (sim_buildR_eSWB hg).symm ψ
  exact key _ (ctxOfE_witsB ls.length T _ lt).symm _ _ _

end GArrow

end V12M
