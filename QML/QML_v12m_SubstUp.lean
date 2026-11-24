import QML.QML_v12m_Subst

/-!
# QML v12m — substitution into `⇑`'s view (docs §12.65, §12.67 3c)

A substitution `θ` at `Δ`, from `Γ`, with its home level `l` (from `Γ`'s home `G` to `Δ`'s home
`H`) present, gives the substitution `θ.up` at `Δ.up`, from `Γ.up`:
* a home address one level out, `v.upShift`, goes to `l`'s entry one level out: a renaming along
  `upShift` (`Subst.shiftS`, through `Term.subst`), and an opened witness's image is read off its
  content's (`Subst.witOpened`);
* B's back entry `n.up back 0` goes to the back image of `θ`'s entry at `n`: a renaming `m` to
  `m.up back 0`, and a term `□s` to `s` read back at home, `ret s` (`Subst.retS`, the renaming
  `u.box ↦ u.up back 0` of the `□` view, coherent when the target is up-fresh, `Ctx.UpFresh`);
  B's back witnesses likewise (`SubE.toBackWit`).
Its index map (`Subst.upIdx`) is read off the entries: the home level's own index map
(`Subst.canonIdx`, which every coherent map agrees with), shifted, and the back images' indices.
Without 4 (`ret` has no image for kept items) and without T (the identity contents' clauses would
need collapse to commute with substitution, §12.65 item 5).

* `Step.upFreeB`, `WitE.landsB`: the clauses' paths, decidably.
* ⭐`Subst.canonIdx`, `CohL.canon`: a level's own index map.
* `Ann.idxAt_mapIdx_upShift`: annotation indices one level out.
* ⭐`Subst.shiftS` (`ShiftFits`), `SubE.upShiftE`, `WitE.upShiftW`: one level out.
* ⭐`Subst.retIdx`, `Subst.retS`, `SubE.backUp`, `SubE.toBackWit`: B's way back.
-/

namespace V12M

variable [ModalSys]

/-! ## The clauses' paths, decidably -/

omit [ModalSys] in
/-- Up-freeness, as a test. -/
def Step.upFreeB : List Step → Bool
  | [] => true
  | .up _ _ :: _ => false
  | _ :: p => Step.upFreeB p

omit [ModalSys] in
theorem Step.upFree_iff : ∀ p : List Step, Step.UpFree p ↔ Step.upFreeB p = true
  | [] => ⟨fun _ => rfl, fun _ => Step.UpFree.nil⟩
  | s :: p => by
      cases s with
      | up k i => exact ⟨fun h => absurd rfl (h.head k i), fun h => by cases h⟩
      | _ =>
          exact ⟨fun h => (Step.upFree_iff p).mp h.tail,
            fun h => Step.UpFree.cons (fun _ _ e => nomatch e) ((Step.upFree_iff p).mpr h)⟩

namespace WitE

variable {σ : Signature} {Δ : Ctx}

/-- `Lands`, as a test. -/
def landsB : WitE σ Δ → List Step → Bool
  | .ren _, [] => true
  | .ren _, .dia :: _ => true
  | .tm _ _, [] => true
  | .tm _ _, .dia :: _ => true
  | .val _, .dia :: _ => true
  | _, _ => false

theorem lands_iff {e : WitE σ Δ} {p : List Step} : e.Lands p ↔ e.landsB p = true := by
  cases e <;> rcases p with _ | ⟨s, p⟩ <;> (try cases s) <;>
    simp [WitE.Lands, WitE.landsB, WitPath]

end WitE

namespace Subst

variable {σ : Signature} {H : Ctx}

/-! ## A level's own index map -/

/-- The index a split `v`, `p` of an address gets, where a coherence clause fixes one. -/
def canonAt (G : Ctx) (θ : Subst σ H) (v : VarSymb) (p : List Step) : Option VarSymb :=
  if Step.upFreeB p = true ∧ (G.ref v).isSome = true then some ((θ.at v).idxAlong p)
  else if ModalSys.Opt = true ∧ (G.wit v).isSome = true ∧ Step.upFreeB p = true ∧
      (θ.wit v).landsB p = true then some ((θ.wit v).idxAlong p)
  else none

/-- The first split, from the root, where a coherence clause fixes the index. -/
def canonSearch (G : Ctx) (θ : Subst σ H) : VarSymb → List Step → Option VarSymb
  | v, [] => canonAt G θ v []
  | v, s :: p => (canonAt G θ v (s :: p)).or (canonSearch G θ (.step v s) p)

/-- ⭐**A level's own index map**: the index the coherence clauses fix at the first split of the
    address that has one (the address itself elsewhere).  Every coherent map agrees with it there
    (`canonIdx_eq`), so a level coherent with some map is coherent with this one
    (`CohL.canon`): what `⇑` reads off a home level. -/
def canonIdx (G : Ctx) (θ : Subst σ H) (w : VarSymb) : VarSymb :=
  (canonSearch G θ (.root w.rt) w.path).getD w

theorem canonSearch_spec (G : Ctx) (θ : Subst σ H) : ∀ (v : VarSymb) (p : List Step)
    {x : VarSymb}, canonSearch G θ v p = some x →
      ∃ q₁ q₂, p = q₁ ++ q₂ ∧ canonAt G θ (v.ext q₁) q₂ = some x
  | v, [], _, h => ⟨[], [], rfl, h⟩
  | v, s :: p, x, h => by
      change (canonAt G θ v (s :: p)).or (canonSearch G θ (.step v s) p) = some x at h
      cases hc : canonAt G θ v (s :: p) with
      | some y =>
          rw [hc] at h
          exact ⟨[], s :: p, rfl, by
            change canonAt G θ v (s :: p) = some x
            rw [hc]; simpa [Option.or] using h⟩
      | none =>
          rw [hc] at h
          obtain ⟨q₁, q₂, rfl, h'⟩ :=
            canonSearch_spec G θ (.step v s) p (by simpa [Option.or] using h)
          exact ⟨s :: q₁, q₂, rfl, h'⟩

theorem canonSearch_some (G : Ctx) (θ : Subst σ H) : ∀ (v : VarSymb) (q₁ q₂ : List Step)
    {x : VarSymb}, canonAt G θ (v.ext q₁) q₂ = some x → ∃ y, canonSearch G θ v (q₁ ++ q₂) = some y
  | v, [], [], x, h => ⟨x, h⟩
  | v, [], s :: p, x, h => ⟨x, by
      change (canonAt G θ v (s :: p)).or _ = _
      rw [show canonAt G θ v (s :: p) = some x from h]; rfl⟩
  | v, s :: q₁, q₂, x, h => by
      obtain ⟨y, hy⟩ := canonSearch_some G θ (.step v s) q₁ q₂ h
      change ∃ y, (canonAt G θ v (s :: (q₁ ++ q₂))).or (canonSearch G θ (.step v s) (q₁ ++ q₂)) =
        some y
      cases canonAt G θ v (s :: (q₁ ++ q₂)) with
      | some z => exact ⟨z, rfl⟩
      | none => exact ⟨y, hy⟩

theorem canonAt_eq {G : Ctx} {θ : Subst σ H} {ι : VarSymb → VarSymb} (hc : CohL ι G θ)
    {v : VarSymb} {p : List Step} {x : VarSymb} (h : canonAt G θ v p = some x) :
    x = ι (v.ext p) := by
  unfold canonAt at h
  split_ifs at h with h₁ h₂
  · cases h
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h₁.2
    exact hc.ty v T hT p ((Step.upFree_iff p).mpr h₁.1)
  · cases h
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp h₂.2.1
    exact hc.wit h₂.1 v X hX p (WitE.lands_iff.mpr h₂.2.2.2) ((Step.upFree_iff p).mpr h₂.2.2.1)

/-- ⭐**Every coherent map agrees with the level's own** where a clause fixes the index. -/
theorem canonIdx_eq {G : Ctx} {θ : Subst σ H} {ι : VarSymb → VarSymb} (hc : CohL ι G θ)
    {v : VarSymb} {p : List Step} {x₀ : VarSymb} (h : canonAt G θ v p = some x₀) :
    canonIdx G θ (v.ext p) = ι (v.ext p) := by
  obtain ⟨y, hy⟩ := canonSearch_some G θ (.root v.rt) v.path p
    (by rwa [← VarSymb.eq_root_ext v])
  unfold canonIdx
  rw [VarSymb.ext_rt, VarSymb.ext_path, hy, Option.getD_some]
  obtain ⟨q₁, q₂, he, hq⟩ := canonSearch_spec G θ _ _ hy
  rw [canonAt_eq hc hq, ← VarSymb.ext_append, ← he, VarSymb.ext_append, ← VarSymb.eq_root_ext v]

/-- ⭐**A level coherent with some map is coherent with its own.** -/
theorem CohL.canon {G : Ctx} {θ : Subst σ H} {ι : VarSymb → VarSymb} (hc : CohL ι G θ) :
    CohL (canonIdx G θ) G θ := by
  refine ⟨fun v T hv p hp => ?_, fun hO y X hy p hl hp => ?_, hc.opened, hc.openedTo,
    hc.openedT, hc.openedToT⟩
  · refine (hc.ty v T hv p hp).trans (canonIdx_eq hc (x₀ := (θ.at v).idxAlong p) ?_).symm
    unfold canonAt
    rw [if_pos ⟨(Step.upFree_iff p).mp hp, by rw [hv]; rfl⟩]
  · refine (hc.wit hO y X hy p hl hp).trans ?_
    have : ∃ x₀, canonAt G θ y p = some x₀ := by
      unfold canonAt
      split_ifs with h₁ h₂
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact absurd ⟨hO, by rw [hy]; rfl, (Step.upFree_iff p).mp hp, WitE.lands_iff.mp hl⟩ h₂
    obtain ⟨x₀, hx₀⟩ := this
    exact (canonIdx_eq hc hx₀).symm

/-! ## One level out -/

/-- A context whose declarations include `H`'s one level out (`Ctx.upFrom` from `H`). -/
structure ShiftFits (H Δ' : Ctx) : Prop where
  ty : ∀ v T, v.lastProj = false → H v = some T → Δ'.ref v.upShift = some T
  wit : ∀ y X, H.wit y = some X → Δ'.wit y.upShift = some X
  home : H.home.isSome = true → Δ'.home.isSome = true

theorem ShiftFits.ref {Δ' : Ctx} (h : ShiftFits H Δ') :
    ∀ (v : VarSymb) {T : VarType}, H.ref v = some T → Δ'.ref v.upShift = some T
  | .root _, _, hv => h.ty _ _ rfl hv
  | .step v s, T, hv => by
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ _ hs] at hv
        obtain ⟨U, hU, hUT⟩ := Option.bind_eq_some_iff.mp hv
        change Δ'.ref (.step v.upShift s.upShift) = _
        rw [Step.upShift_of_ne_up (Step.ne_up_of_isStruct hs), Ctx.ref_step_proj _ _ hs,
          h.ref v hU]
        exact hUT
      · rw [Ctx.ref_step_nonproj _ _ hs] at hv
        exact h.ty _ _ (Bool.eq_false_iff.mpr hs) hv

/-- ⭐The up view from `H` has `H`'s declarations one level out. -/
theorem ShiftFits.upFrom (Δ H : Ctx) : ShiftFits H (Δ.upFrom H) :=
  ⟨fun v T hv h => by rw [Ctx.upFrom_ref_upShift, Ctx.ref_nonproj _ hv]; exact h,
    fun y X h => by rw [Ctx.upFrom_wit_upShift]; exact h, fun h => h⟩

/-- Opening a witness keeps it: the opened home, one level out, in the opened target. -/
theorem ShiftFits.optIn {Δ' : Ctx} (h : ShiftFits H Δ') (z : VarSymb) :
    ShiftFits (H.optIn z) (Δ'.optIn z.upShift) := by
  refine ⟨fun v T hv hT => ?_, fun y X hy => h.wit y X hy, h.home⟩
  by_cases hvz : v = .step z .dia
  · subst hvz
    rw [Ctx.optIn_apply, if_pos rfl] at hT
    change (Δ'.optIn z.upShift).ref (.step z.upShift .dia) = some T
    rw [Ctx.ref_nonproj _ rfl, Ctx.optIn_apply, if_pos rfl]
    cases hw : H.wit z with
    | some X =>
        rw [hw] at hT
        cases hT
        rw [h.wit z _ hw]
    | none =>
        rw [hw] at hT
        have h₁ := h.ty _ _ rfl hT
        rw [Ctx.ref_nonproj _ rfl] at h₁
        cases hw' : Δ'.wit z.upShift with
        | none => exact h₁
        | some X' =>
            rcases Δ'.wit_dia _ _ hw' with h₂ | h₂
            · change Δ' (.step z.upShift .dia) = some T at h₁
              rw [h₂] at h₁
              cases h₁
            · change Δ' (.step z.upShift .dia) = some T at h₁
              rw [h₂] at h₁
              exact h₁
  · rw [Ctx.optIn_ne hvz] at hT
    exact (Ctx.le_optIn Δ' z.upShift).ref (h.ty v T hv hT)

/-- ⭐**One level out**: every address and witness to its shift.  No home level is present: the
    source and the target share their homes, and the shift asks nothing there. -/
def shiftS (Δ' : Ctx) : Subst σ Δ' where
  ty v := .ren v.upShift
  wit y := .ren y.upShift
  home _ := SubstStack.absent σ Δ'.home

theorem at_shiftS {Δ' : Ctx} : ∀ v, (shiftS (σ := σ) Δ').at v = .ren v.upShift
  | .root _ => rfl
  | .step v s => by
      change (if s.isStruct then ((shiftS Δ').at v).proj s else
        SubE.ren (VarSymb.step v s).upShift) = _
      split_ifs with hs
      · rw [at_shiftS v]
        change SubE.ren (.step v.upShift s) = .ren (.step v.upShift s.upShift)
        rw [Step.upShift_of_ne_up (Step.ne_up_of_isStruct hs)]
      · rfl

theorem ok_shiftS {Δ' : Ctx} (h : ShiftFits H Δ') : Ok H (shiftS (σ := σ) Δ') :=
  ⟨fun v T hv hT => h.ty v T hv hT, fun _ y X hy => h.wit y X hy⟩

/-- ⭐The shift is coherent with `upShift` as index map. -/
theorem cohL_shiftS {Δ' : Ctx} (h : ShiftFits H Δ') :
    CohL VarSymb.upShift H (shiftS (σ := σ) Δ') :=
  cohL_of (ok_shiftS h) (fun v _ _ _ p hp => (VarSymb.upShift_ext v hp).symm)
    (fun _ y _ _ p _ hp => (VarSymb.upShift_ext y hp).symm)
    (fun _ _ _ _ _ _ hz => by subst hz; rfl)
    (fun _ y X _ hy hyd hz _ => by
      subst hz
      refine ⟨X, h.wit y X hy, ?_⟩
      have := h.ty _ _ rfl hyd
      rwa [Ctx.ref_nonproj _ rfl] at this)
    (fun y _ _ _ _ hz => by rw [at_shiftS] at hz ⊢; subst hz; rfl)
    (fun y X _ hy hyd hz => by
      rw [at_shiftS] at hz
      subst hz
      obtain ⟨hT, hO, hr⟩ := Ctx.witT_spec hy
      refine ⟨X, Ctx.witT_of hT hO (h.ref y hr), ?_⟩
      have := h.ty _ _ rfl hyd
      rwa [Ctx.ref_nonproj _ rfl] at this)

/-- With no home level present, the shift's homes ask nothing. -/
theorem coh_shiftS {Δ' : Ctx} (h : ShiftFits H Δ') :
    Coh VarSymb.upShift H (shiftS (σ := σ) Δ') :=
  ⟨cohL_shiftS h, fun _ => by split <;> first | trivial | exact homesFitC_absent _ _⟩

end Subst

/-! ## Annotation indices one level out -/

omit [ModalSys] in
theorem Step.isProj_upShift : ∀ s : Step, s.upShift.isProj = s.isProj := by
  intro s; cases s <;> rfl

theorem Step.upShift_diaZero : Step.diaZero.upShift = Step.diaZero := by
  unfold Step.diaZero; split <;> rfl

theorem VarSymb.collapse_upShift :
    ∀ (k : ℕ) (v : VarSymb), (v.collapse k).upShift = v.upShift.collapse k := by
  intro k v
  induction v generalizing k with
  | root r => rfl
  | step v s ih =>
      cases s <;> cases k <;>
        first
        | rfl
        | exact congrArg (fun w => VarSymb.step w _) (ih _)
        | exact congrArg (VarSymb.step _) Step.upShift_diaZero

omit [ModalSys] in
theorem VarSymb.shift_upShift :
    ∀ (k : ℕ) (v : VarSymb), (v.shift k).upShift = v.upShift.shift k := by
  intro k v
  induction v generalizing k with
  | root r => rfl
  | step v s ih =>
      cases s <;> cases k <;> simp [VarSymb.shift, VarSymb.upShift, Step.upShift, Step.isProj, ih]

omit [ModalSys] in
theorem Ann.shift_mapIdx_upShift : ∀ (k : ℕ) {T : VarType} (a : Ann T),
    (a.mapIdx VarSymb.upShift).shift k = (a.shift k).mapIdx VarSymb.upShift
  | _, _, .var => rfl
  | _, _, .one => rfl
  | k, _, .prod a b => by
      simp only [Ann.mapIdx, Ann.shift, Ann.shift_mapIdx_upShift k a, Ann.shift_mapIdx_upShift k b]
  | k, _, .box a => by simp only [Ann.mapIdx, Ann.shift, Ann.shift_mapIdx_upShift (k + 1) a]
  | k, _, .dia i a => by
      simp only [Ann.mapIdx, Ann.shift, Ann.shift_mapIdx_upShift (k + 1) a,
        VarSymb.shift_upShift]

/-- ⭐**Annotation indices one level out** are the indices, shifted. -/
theorem Ann.idxAt_mapIdx_upShift : ∀ (p : List Step) {T : VarType} (a : Ann T),
    (a.mapIdx VarSymb.upShift).idxAt p = (a.idxAt p).upShift := by
  intro p
  induction p with
  | nil => intro T a; cases a <;> rfl
  | cons s p ih =>
      intro T a
      match a, s with
      | .prod a _, .fst => exact ih a
      | .prod _ b, .snd => exact ih b
      | .box a, .box => exact ih a
      | .dia _ a, .dia => exact ih a
      | .box a, .here =>
          simp only [Ann.mapIdx, Ann.idxAt]; rw [ih, VarSymb.collapse_upShift]
      | .dia _ a, .at =>
          simp only [Ann.mapIdx, Ann.idxAt]; rw [ih, VarSymb.collapse_upShift]
      | .box a, .keep =>
          simp only [Ann.mapIdx, Ann.idxAt]; rw [Ann.shift_mapIdx_upShift]
          exact ih (.box (a.shift 0))
      | .dia i a, .keep =>
          simp only [Ann.mapIdx, Ann.idxAt]; rw [Ann.shift_mapIdx_upShift]
          exact ih (.dia (.step i .keep) (a.shift 0))
      | .var, _ => rfl
      | .one, _ => rfl
      | .prod _ _, .box => rfl
      | .prod _ _, .dia => rfl
      | .prod _ _, .here => rfl
      | .prod _ _, .keep => rfl
      | .prod _ _, .at => rfl
      | .prod _ _, .up _ _ => rfl
      | .box _, .fst => rfl
      | .box _, .snd => rfl
      | .box _, .dia => rfl
      | .box _, .at => rfl
      | .box _, .up _ _ => rfl
      | .dia _ _, .fst => rfl
      | .dia _ _, .snd => rfl
      | .dia _ _, .box => rfl
      | .dia _ _, .here => rfl
      | .dia _ _, .up _ _ => rfl

/-! ## Entries one level out -/

namespace SubE

variable {σ : Signature} {H Δ' : Ctx}

/-- ⭐**An entry one level out.** -/
def upShiftE (hS : Subst.ShiftFits H Δ') : SubE σ H → SubE σ Δ'
  | .hide => .hide
  | .ren w => .ren w.upShift
  | .tm s => .tm (Term.subst VarSymb.upShift (Subst.shiftS Δ') (Subst.ok_shiftS hS)
      (Subst.coh_shiftS hS) s)

theorem okRef_upShiftE (hS : Subst.ShiftFits H Δ') :
    ∀ {e : SubE σ H} {T : VarType}, e.OkRef T → (e.upShiftE hS).OkRef T
  | .ren w, _, h => hS.ref w h
  | .tm _, _, h => h
  | .hide, _, h => h.elim

theorem idxAlong_upShiftE (hS : Subst.ShiftFits H Δ') {p : List Step} (hp : Step.UpFree p) :
    ∀ e : SubE σ H, (e.upShiftE hS).idxAlong p = (e.idxAlong p).upShift
  | .ren w => (VarSymb.upShift_ext w hp).symm
  | .tm (a := a) _ => Ann.idxAt_mapIdx_upShift p a
  | .hide => rfl

end SubE

namespace WitE

variable {σ : Signature} {H Δ' : Ctx}

/-- ⭐**A witness entry one level out.** -/
def upShiftW (hS : Subst.ShiftFits H Δ') : WitE σ H → WitE σ Δ'
  | .hide => .hide
  | .ren z => .ren z.upShift
  | .tm z b => .tm z.upShift (Term.subst VarSymb.upShift (Subst.shiftS (Δ'.optIn z.upShift))
      (Subst.ok_shiftS (hS.optIn z)) (Subst.coh_shiftS (hS.optIn z)) b)
  | .absent => .absent
  | .val t => .val (Term.subst VarSymb.upShift (Subst.shiftS Δ') (Subst.ok_shiftS hS)
      (Subst.coh_shiftS hS) t)

theorem okW_upShiftW (hS : Subst.ShiftFits H Δ') :
    ∀ {e : WitE σ H} {X : VarType}, e.OkW X → (e.upShiftW hS).OkW X
  | .ren z, _, h => hS.wit z _ h
  | .tm z _, _, h => ⟨h.1.elim fun Z hZ => ⟨Z, hS.wit z Z hZ⟩, h.2⟩
  | .absent, _, h => h
  | .val _, _, h => h
  | .hide, _, h => h.elim

theorem idxAlong_upShiftW (hS : Subst.ShiftFits H Δ') {p : List Step} (hp : Step.UpFree p) :
    ∀ e : WitE σ H, (e.upShiftW hS).idxAlong p = (e.idxAlong p).upShift
  | .ren z => (VarSymb.upShift_ext z hp).symm
  | .tm z (a := a) _ => Ann.idxAt_mapIdx_upShift p (Ann.dia z a)
  | .absent => rfl
  | .val (a := a) _ => Ann.idxAt_mapIdx_upShift p (Ann.dia (.root (.free 0)) a)
  | .hide => rfl

theorem lands_upShiftW (hS : Subst.ShiftFits H Δ') (p : List Step) :
    ∀ e : WitE σ H, (e.upShiftW hS).Lands p ↔ e.Lands p
  | .ren _ => Iff.rfl
  | .tm _ _ => Iff.rfl
  | .absent => Iff.rfl
  | .val _ => by cases p with | nil => exact Iff.rfl | cons s _ => cases s <;> exact Iff.rfl
  | .hide => Iff.rfl

theorem isWit_upShiftW (hS : Subst.ShiftFits H Δ') :
    ∀ e : WitE σ H, (e.upShiftW hS).isWit = e.isWit
  | .ren _ => rfl
  | .tm _ _ => rfl
  | .absent => rfl
  | .val _ => rfl
  | .hide => rfl

end WitE

/-! ## B's way back: `ret` -/

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- A declaration of a necessary object. -/
def isBoxT : Option VarType → Bool
  | some (.VTypeBox _) => true
  | _ => false

/-- A declaration of a possible object. -/
def isDiaT : Option VarType → Bool
  | some (.VTypeDia _) => true
  | _ => false

omit [ModalSys] in
theorem isBoxT_iff {o : Option VarType} (h : isBoxT o = true) :
    ∃ A, o = some (.VTypeBox A) := by
  match o, h with
  | some (.VTypeBox A), _ => exact ⟨A, rfl⟩

omit [ModalSys] in
theorem isDiaT_iff {o : Option VarType} (h : isDiaT o = true) :
    ∃ X, o = some (.VTypeDia X) := by
  match o, h with
  | some (.VTypeDia X), _ => exact ⟨X, rfl⟩

/-- ⭐**`ret`'s address map**: an item `u.box` of `Δ`'s `□` view goes to `u`'s back entry
    `u.up back 0`, a possible object `y` of `Δ` (a witness of the view) to its back witness, and
    an extension of either is extended alike.  The last item an address passes is the one
    (unique when `Δ` is up-fresh, `retIdx_ext`). -/
def retIdx (Δ : Ctx) : VarSymb → VarSymb
  | .root r => if isDiaT (Δ.ref (.root r)) = true then .step (.root r) (.up .back 0) else .root r
  | .step v s =>
      if s = .box ∧ isBoxT (Δ.ref v) = true then .step v (.up .back 0)
      else if isDiaT (Δ.ref (.step v s)) = true then .step (.step v s) (.up .back 0)
      else .step (retIdx Δ v) s

/-- A possible object goes to its back witness. -/
theorem retIdx_obj (hfr : Δ.UpFresh) {z : VarSymb} {Z : VarType}
    (hz : Δ.ref z = some (.VTypeDia Z)) : retIdx Δ z = .step z (.up .back 0) := by
  cases z with
  | root r =>
      change (if isDiaT (Δ.ref (.root r)) = true then _ else _) = _
      rw [if_pos (by rw [hz]; rfl)]
  | step v s =>
      change (if s = .box ∧ isBoxT (Δ.ref v) = true then _ else
        if isDiaT (Δ.ref (.step v s)) = true then _ else _) = _
      rw [if_neg ?_, if_pos (by rw [hz]; rfl)]
      rintro ⟨rfl, hb⟩
      obtain ⟨A, hA⟩ := isBoxT_iff hb
      exact hfr v .box [] _ ⟨A, hA⟩ Step.UpFree.nil hz

theorem retIdx_box {u : VarSymb} {A : VarType} (hu : Δ.ref u = some (.VTypeBox A)) :
    retIdx Δ (.step u .box) = .step u (.up .back 0) := by
  change (if Step.box = .box ∧ isBoxT (Δ.ref u) = true then _ else _) = _
  rw [if_pos ⟨rfl, by rw [hu]; rfl⟩]

theorem retIdx_dia (hfr : Δ.UpFresh) {z : VarSymb} {Z : VarType}
    (hz : Δ.ref z = some (.VTypeDia Z)) :
    retIdx Δ (.step z .dia) = .step (.step z (.up .back 0)) .dia := by
  change (if Step.dia = .box ∧ isBoxT (Δ.ref z) = true then _ else
    if isDiaT (Δ.ref (.step z .dia)) = true then _ else _) = _
  rw [if_neg (fun h => nomatch h.1), if_neg ?_, retIdx_obj hfr hz]
  intro hd
  obtain ⟨X, hX⟩ := isDiaT_iff hd
  exact hfr z .dia [] _ ⟨Z, hz⟩ Step.UpFree.nil hX

/-- ⭐**Past an item, `ret`'s address map extends alike** (up-fresh, up-free path). -/
theorem retIdx_ext (hfr : Δ.UpFresh) {Y : VarSymb} {t : Step} (hY : Δ.ItemAt Y t) :
    ∀ p : List Step, Step.UpFree p →
      retIdx Δ ((VarSymb.step Y t).ext p) = (retIdx Δ (.step Y t)).ext p := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton q s ih =>
      intro hp
      rw [VarSymb.ext_step, VarSymb.ext_step]
      change (if s = .box ∧ isBoxT (Δ.ref ((VarSymb.step Y t).ext q)) = true then _ else
        if isDiaT (Δ.ref (.step ((VarSymb.step Y t).ext q) s)) = true then _ else _) = _
      rw [if_neg ?_, if_neg ?_, ih (Step.UpFree.of_append_left hp)]
      · intro hd
        obtain ⟨X, hX⟩ := isDiaT_iff hd
        rw [← VarSymb.ext_step] at hX
        exact hfr Y t _ _ hY hp hX
      · rintro ⟨-, hb⟩
        obtain ⟨A, hA⟩ := isBoxT_iff hb
        exact hfr Y t q _ hY (Step.UpFree.of_append_left hp) hA

/-- ⭐**`ret`**, B's way back from a `□` view (or a `◇` view) to `⇑`'s: an item `u.box` to `u`'s
    back entry, a possible object's content `y.dia` to its back witness's, a witness to its back
    witness.  Kept items have no image (`ret` is used without 4).  No home level is present: the
    level structure changes. -/
def retS (Δ' : Ctx) : Subst σ Δ' where
  ty v := match v with
    | .step u .box => .ren (.step u (.up .back 0))
    | .step y .dia => .ren (.step (.step y (.up .back 0)) .dia)
    | _ => .hide
  wit y := .ren (.step y (.up .back 0))
  home _ := SubstStack.absent σ Δ'.home

theorem up_ref_back (hU : ModalSys.upOn = true) {u : VarSymb} {A : VarType}
    (hu : Δ.ref u = some (.VTypeBox A)) : Δ.up.ref (.step u (.up .back 0)) = some A := by
  rw [Ctx.ref_nonproj _ rfl]
  change Δ.backTy u = some A
  unfold Ctx.backTy
  rw [if_pos (ModalSys.B_of_upOn hU), hu]

theorem up_wit_back (hU : ModalSys.upOn = true) {y : VarSymb} {X : VarType}
    (hy : Δ.ref y = some (.VTypeDia X)) : Δ.up.wit (.step y (.up .back 0)) = some X := by
  change Δ.backWit y = some X
  unfold Ctx.backWit
  rw [if_pos ⟨ModalSys.B_of_upOn hU, ModalSys.Opt_of_upOn hU⟩, hy]

theorem ok_retS_box (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false) :
    Ok Δ.boxIn (retS (σ := σ) Δ.up) := by
  refine ⟨fun v T _ hv => ?_, fun _ y X hy => up_wit_back hU (Ctx.boxIn_wit.mp hy).2.2⟩
  match v with
  | .step u .box => exact up_ref_back hU (Ctx.boxIn_box hv).2
  | .step u .keep =>
      have := (Ctx.boxIn_keep hv).1
      rw [hF] at this
      cases this
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv
  | .step _ .at => cases hv
  | .step _ (.up _ _) => cases hv

theorem ok_retS_dia (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false) {z : VarSymb}
    (hz : ∃ Z, Δ.ref z = some (.VTypeDia Z)) :
    Ok (Δ.diaIn z) (retS (σ := σ) (Δ.up.optIn (.step z (.up .back 0)))) := by
  obtain ⟨Z, hz⟩ := hz
  have hk : ModalSys.keepOpt = false :=
    ModalSys.keepOpt_false_of_keepOnly (by simp [ModalSys.keepOnly, hF])
  refine ⟨fun v T _ hv => ?_, fun _ y X hy =>
    up_wit_back hU (Ctx.boxIn_wit.mp (show Δ.boxIn.wit y = some X from hy)).2.2⟩
  match v with
  | .step u .dia =>
      obtain ⟨-, rfl, hx⟩ := Ctx.diaIn_dia hv
      rw [hz] at hx
      cases hx
      change (Δ.up.optIn (.step u (.up .back 0))).ref (.step (.step u (.up .back 0)) .dia) = _
      rw [Ctx.ref_nonproj _ rfl, Ctx.optIn_content (up_wit_back hU hz)]
  | .step u .box =>
      exact (Ctx.le_optIn _ _).ref (up_ref_back hU (Ctx.boxIn_box (Γ := Δ) hv).2)
  | .step u .keep =>
      have := (Ctx.boxIn_keep (Γ := Δ) hv).1
      rw [hF] at this
      cases this
  | .step u .at =>
      have := (Ctx.diaIn_at hv).1
      rw [hk] at this
      cases this
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv
  | .step _ (.up _ _) => cases hv

/-- A witness of a view is reached along its own paths alike. -/
theorem retIdx_wit (hfr : Δ.UpFresh) {y : VarSymb} {X : VarType}
    (hy : Δ.ref y = some (.VTypeDia X)) :
    ∀ p : List Step, WitPath p → Step.UpFree p →
      (VarSymb.step y (.up .back 0)).ext p = retIdx Δ (y.ext p)
  | [], _, _ => (retIdx_obj hfr hy).symm
  | .dia :: q, _, hp => by
      change _ = retIdx Δ ((VarSymb.step y .dia).ext q)
      rw [retIdx_ext hfr (show Δ.ItemAt y .dia from ⟨X, hy⟩) q hp.tail, retIdx_dia hfr hy]
      rfl

/-- ⭐**`ret` from the `□` view is coherent** with its address map, the target up-fresh. -/
theorem cohL_retS_box (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : Δ.UpFresh) : CohL (retIdx Δ) Δ.boxIn (retS (σ := σ) Δ.up) := by
  refine cohL_of (ok_retS_box hU hF) ?_ ?_ (fun _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  · intro v T _ hv p hp
    match v with
    | .step u .box =>
        have hu := (Ctx.boxIn_box hv).2
        change (VarSymb.step u (.up .back 0)).ext p = _
        rw [retIdx_ext hfr (show Δ.ItemAt u .box from ⟨T, hu⟩) p hp, retIdx_box hu]
    | .step u .keep =>
        have := (Ctx.boxIn_keep hv).1
        rw [hF] at this
        cases this
    | .root _ => cases hv
    | .step _ .fst => cases hv
    | .step _ .snd => cases hv
    | .step _ .dia => cases hv
    | .step _ .here => cases hv
    | .step _ .at => cases hv
    | .step _ (.up _ _) => cases hv
  · intro _ y X hy p hl hp
    exact retIdx_wit hfr (Ctx.boxIn_wit.mp hy).2.2 p hl hp

/-- ⭐**`ret` from a `◇` view is coherent** with its address map, the target up-fresh. -/
theorem cohL_retS_dia (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : Δ.UpFresh) {z : VarSymb} (hz : ∃ Z, Δ.ref z = some (.VTypeDia Z)) :
    CohL (retIdx Δ) (Δ.diaIn z) (retS (σ := σ) (Δ.up.optIn (.step z (.up .back 0)))) := by
  obtain ⟨Z, hz'⟩ := hz
  have hk : ModalSys.keepOpt = false :=
    ModalSys.keepOpt_false_of_keepOnly (by simp [ModalSys.keepOnly, hF])
  refine cohL_of (ok_retS_dia hU hF ⟨Z, hz'⟩) ?_ ?_ ?_ ?_ ?_ ?_
  · intro v T _ hv p hp
    match v with
    | .step u .dia =>
        obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hv
        change (VarSymb.step (VarSymb.step u (.up .back 0)) .dia).ext p = _
        rw [retIdx_ext hfr (show Δ.ItemAt u .dia from ⟨Z, hz'⟩) p hp, retIdx_dia hfr hz']
    | .step u .box =>
        have hu := (Ctx.boxIn_box (Γ := Δ) hv).2
        change (VarSymb.step u (.up .back 0)).ext p = _
        rw [retIdx_ext hfr (show Δ.ItemAt u .box from ⟨T, hu⟩) p hp, retIdx_box hu]
    | .step u .keep =>
        have := (Ctx.boxIn_keep (Γ := Δ) hv).1
        rw [hF] at this
        cases this
    | .step u .at =>
        have := (Ctx.diaIn_at hv).1
        rw [hk] at this
        cases this
    | .root _ => cases hv
    | .step _ .fst => cases hv
    | .step _ .snd => cases hv
    | .step _ .here => cases hv
    | .step _ (.up _ _) => cases hv
  · intro _ y X hy p hl hp
    exact retIdx_wit hfr (Ctx.boxIn_wit.mp (show Δ.boxIn.wit y = some X from hy)).2.2 p hl hp
  · intro _ y X w _ hyd hw
    obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hyd
    subst hw
    rfl
  · intro _ y X w _ hyd hw _
    obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hyd
    subst hw
    refine ⟨Z, up_wit_back hU hz', ?_⟩
    have := Ctx.optIn_content (up_wit_back hU hz')
    exact this
  · intro y X w _ hyd
    have := (Ctx.diaIn_at hyd).1
    rw [hk] at this
    cases this
  · intro y X w _ hyd
    have := (Ctx.diaIn_at hyd).1
    rw [hk] at this
    cases this

theorem coh_retS_box (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : Δ.UpFresh) : Coh (retIdx Δ) Δ.boxIn (retS (σ := σ) Δ.up) :=
  ⟨cohL_retS_box hU hF hfr, fun _ => homesFitC_absent _ _⟩

theorem coh_retS_dia (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : Δ.UpFresh) {z : VarSymb} (hz : ∃ Z, Δ.ref z = some (.VTypeDia Z)) :
    Coh (retIdx Δ) (Δ.diaIn z) (retS (σ := σ) (Δ.up.optIn (.step z (.up .back 0)))) :=
  ⟨cohL_retS_dia hU hF hfr hz, fun _ => homesFitC_absent _ _⟩

end Subst

namespace SubE

variable {σ : Signature} {Δ : Ctx}

/-- ⭐**B's back image of a necessary object's entry**, at its back entry: a renaming `m` to
    `m.up back 0`, a term `□s` to `ret s`. -/
def backUp (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) :
    SubE σ Δ → SubE σ Δ.up
  | .ren m => .ren (.step m (.up .back 0))
  | .tm (.boxtm s) => .tm (Term.subst (Subst.retIdx Δ) (Subst.retS Δ.up)
      (Subst.ok_retS_box hU hF) (Subst.coh_retS_box hU hF hfr) s)
  | _ => .hide

/-- ⭐**B's back image of a possible object's entry**, at its back witness: a renaming `m` to
    `m.up back 0`, a possible term `◇_z b` to `z`'s back witness read through `ret b`. -/
def toBackWit (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) :
    SubE σ Δ → WitE σ Δ.up
  | .ren m => .ren (.step m (.up .back 0))
  | .tm (.diatm z hz b) => .tm (.step z (.up .back 0)) (Term.subst (Subst.retIdx Δ)
      (Subst.retS (Δ.up.optIn (.step z (.up .back 0)))) (Subst.ok_retS_dia hU hF hz)
      (Subst.coh_retS_dia hU hF hfr hz) b)
  | _ => .hide

/-- The indices below a back image, read off the entry. -/
def backIdx (Δ : Ctx) : SubE σ Δ → List Step → VarSymb
  | .ren m, p => (VarSymb.step m (.up .back 0)).ext p
  | .tm (.boxtm (a := a) _), p => (a.mapIdx (Subst.retIdx Δ)).idxAt p
  | .tm (.diatm (a := a) z _ _), p =>
      (Ann.dia (.step z (.up .back 0)) (a.mapIdx (Subst.retIdx Δ))).idxAt p
  | _, _ => .root (.free 0)

variable (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false) (hfr : Δ.UpFresh)

theorem okRef_backUp : ∀ {e : SubE σ Δ} {A : VarType}, e.OkRef (.VTypeBox A) →
    (e.backUp hU hF hfr).OkRef A
  | .ren _, _, h => Subst.up_ref_back hU h
  | .tm s, _, h => by
      cases s with
      | boxtm _ => exact VarType.VTypeBox.inj h
      | _ => cases h
  | .hide, _, h => h.elim

theorem idxAlong_backUp (p : List Step) : ∀ {e : SubE σ Δ} {A : VarType},
    e.OkRef (.VTypeBox A) → (e.backUp hU hF hfr).idxAlong p = e.backIdx Δ p
  | .ren _, _, _ => rfl
  | .tm s, _, h => by
      cases s with
      | boxtm _ => rfl
      | _ => cases h
  | .hide, _, h => h.elim

theorem okW_toBackWit : ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) →
    (e.toBackWit hU hF hfr).OkW X
  | .ren _, _, h => Subst.up_wit_back hU h
  | .tm s, _, h => by
      cases s with
      | diatm z hz _ =>
          obtain ⟨Z, hZ⟩ := hz
          exact ⟨⟨Z, Subst.up_wit_back hU hZ⟩, VarType.VTypeDia.inj h⟩
      | _ => cases h
  | .hide, _, h => h.elim

theorem idxAlong_toBackWit (p : List Step) : ∀ {e : SubE σ Δ} {X : VarType},
    e.OkRef (.VTypeDia X) → (e.toBackWit hU hF hfr).idxAlong p = e.backIdx Δ p
  | .ren _, _, _ => rfl
  | .tm s, _, h => by
      cases s with
      | diatm _ _ _ => rfl
      | _ => cases h
  | .hide, _, h => h.elim

theorem isWit_toBackWit : ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) →
    (e.toBackWit hU hF hfr).isWit = true
  | .ren _, _, _ => rfl
  | .tm s, _, h => by
      cases s with
      | diatm _ _ _ => rfl
      | _ => cases h
  | .hide, _, h => h.elim

theorem lands_toBackWit (p : List Step) : ∀ {e : SubE σ Δ} {X : VarType},
    e.OkRef (.VTypeDia X) → ((e.toBackWit hU hF hfr).Lands p ↔ WitPath p)
  | .ren _, _, _ => Iff.rfl
  | .tm s, _, h => by
      cases s with
      | diatm _ _ _ => exact Iff.rfl
      | _ => cases h
  | .hide, _, h => h.elim

end SubE

/-! ## Substitution into `⇑`'s view -/

omit [ModalSys] in
theorem VarSymb.lastUp_eq {w n : VarSymb} {k : UpKind} {i : ℕ} {p : List Step}
    (h : w.lastUp = some (n, k, i, p)) : w = (VarSymb.step n (.up k i)).ext p := by
  induction w generalizing p with
  | root _ => cases h
  | step v s ih =>
      cases s with
      | up k' i' =>
          simp only [VarSymb.lastUp, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          rfl
      | _ =>
          simp only [VarSymb.lastUp, Option.map_eq_some_iff] at h
          obtain ⟨⟨n', k', i', p'⟩, hv, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl, rfl⟩ := he
          rw [ih hv, VarSymb.ext_step]

theorem VarSymb.lastProj_of_upShift {v : VarSymb} (h : v.upShift.lastProj = false) :
    v.lastProj = false := by
  cases v with
  | root _ => rfl
  | step u s =>
      change s.upShift.isStruct = false at h
      rwa [Step.isStruct_upShift] at h


namespace Ctx

/-- The home a context's up view is entered from (the empty context where it has none). -/
abbrev homeD (Γ : Ctx) : Ctx := Γ.home.getD Ctx.empty

end Ctx

namespace SubstStack

variable {σ : Signature}

/-- The top level, at the home or at the empty context. -/
def topD : {o : Option Ctx} → SubstStack σ o → Option (SubstLevel σ (o.getD Ctx.empty))
  | none, _ => none
  | some _, st => st.top

/-- The levels above the top. -/
def restD : {o : Option Ctx} → SubstStack σ o → SubstStack σ (o.getD Ctx.empty).home
  | none, _ => PUnit.unit
  | some _, st => st.rest

theorem isSome_of_topD : ∀ {o : Option Ctx} {st : SubstStack σ o}
    {l : SubstLevel σ (o.getD Ctx.empty)}, st.topD = some l → o.isSome = true
  | none, _, _, h => by cases h
  | some _, _, _, _ => rfl

theorem push_top_rest {H : Ctx} (st : SubstStack σ (some H)) : push st.top st.rest = st := by
  rcases H with ⟨_, _, _, _, _ | _⟩ <;> rfl

end SubstStack

/-- A level as a substitution, with no home level present. -/
def SubstLevel.toSubstA {σ : Signature} {H : Ctx} (l : SubstLevel σ H) : Subst σ H :=
  ⟨l.ty, l.wit, fun _ => SubstStack.absent σ H.home⟩

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- ⭐**A present top level fits, and so do the levels above it.** -/
theorem homesFitC_topD {G : Ctx} : ∀ {o : Option Ctx} {st : SubstStack σ o}
    {l : SubstLevel σ (o.getD Ctx.empty)}, HomesFitC G o st → st.topD = some l →
    (∃ ι' : VarSymb → VarSymb, Ok G l.toSubstA ∧ CohL ι' G l.toSubstA) ∧
      (match G.home with
        | none => True
        | some G₀ => HomesFitC G₀ (o.getD Ctx.empty).home st.restD)
  | none, _, _, _, hl => by cases hl
  | some H, st, l, h, hl => by
      change st.top = some l at hl
      rw [← SubstStack.push_top_rest st, hl] at h
      obtain ⟨⟨ι', hok, hcoh⟩, hrest⟩ := (homesFitC_push l st.rest).mp h
      exact ⟨⟨ι', ⟨hok.ty, hok.wit⟩,
        CohL.congr (θ := (SubstStack.push (some l) st.rest).toSubst l) rfl rfl hcoh⟩, hrest⟩

/-- Coherence with any map fixes the level's own on reached addresses. -/
theorem canonIdx_ty {G H : Ctx} {θ : Subst σ H} {ι : VarSymb → VarSymb} (hc : CohL ι G θ)
    {v : VarSymb} {T : VarType} (hv : G.ref v = some T) {p : List Step} (hp : Step.UpFree p) :
    canonIdx G θ (v.ext p) = ι (v.ext p) :=
  canonIdx_eq hc (x₀ := (θ.at v).idxAlong p) (by
    unfold canonAt
    rw [if_pos ⟨(Step.upFree_iff p).mp hp, by rw [hv]; rfl⟩])

theorem canonIdx_wit {G H : Ctx} {θ : Subst σ H} {ι : VarSymb → VarSymb} (hc : CohL ι G θ)
    (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType} (hy : G.wit y = some X)
    {p : List Step} (hl : (θ.wit y).Lands p) (hp : Step.UpFree p) :
    canonIdx G θ (y.ext p) = ι (y.ext p) := by
  have : ∃ x₀, canonAt G θ y p = some x₀ := by
    unfold canonAt
    split_ifs with h₁ h₂
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact absurd ⟨hO, by rw [hy]; rfl, (Step.upFree_iff p).mp hp, WitE.lands_iff.mp hl⟩ h₂
  obtain ⟨x₀, hx₀⟩ := this
  exact canonIdx_eq hc hx₀

/-! ### An opened home witness -/

section Opened

variable {H Δ' : Ctx} (hS : ShiftFits H Δ') (l : SubstLevel σ H)

/-- ⭐**An opened home witness's image one level out, read off its content's**: the opened
    clause (`CohL.opened`) says the content's entry is the witness's read through it, so one
    level out the witness's image is the content's image, with the witness. -/
def witOpened (y : VarSymb) : WitE σ Δ' :=
  match l.wit y, (l.ty (.step y .dia)).upShiftE hS with
  | .ren z, _ => .ren z.upShift
  | .tm z _, .tm s => .tm z.upShift (Term.mono (Ctx.le_optIn Δ' z.upShift) s)
  | .val _, .tm s => .val s
  | _, _ => .hide

/-- The shapes an opened witness's entries take, read off the opened clause. -/
theorem opened_shape {G : Ctx} {ι' : VarSymb → VarSymb} (hl : Ok G l.toSubstA)
    (hlc : CohL ι' G l.toSubstA) (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
    (hy : G.wit y = some X) (hyd : G (.step y .dia) = some X) :
    (∃ w, H.wit w = some X ∧ l.wit y = .ren w ∧ l.ty (.step y .dia) = .ren (.step w .dia)) ∨
    (∃ (w : VarSymb) (a : Ann X) (b : Term σ (H.optIn w) X a) (s : Term σ H X a),
      (∃ Z, H.wit w = some Z) ∧ l.wit y = .tm w b ∧ l.ty (.step y .dia) = .tm s) ∨
    (∃ (a : Ann X) (t : Term σ H X a) (s : Term σ H X a),
      l.wit y = .val t ∧ l.ty (.step y .dia) = .tm s) := by
  have hop : (l.ty (.step y .dia)).mono (Ctx.le_optIn H ((l.wit y).idxAlong [])) =
      (l.wit y).optBody ((l.wit y).idxAlong []) := hlc.opened hO y X _ hy hyd rfl
  have hw : (l.wit y).OkW X := hl.wit hO y X hy
  have he := hl.ty (.step y .dia) X rfl hyd
  change (l.ty (.step y .dia)).OkRef X at he
  generalize l.wit y = ew at hop hw ⊢
  generalize l.ty (.step y .dia) = ee at hop he ⊢
  cases ew with
  | ren w =>
      cases ee with
      | ren w' =>
          cases hop
          exact .inl ⟨w, hw, rfl, rfl⟩
      | tm _ => cases hop
      | hide => exact he.elim
  | tm w b =>
      cases ee with
      | tm s =>
          change SubE.tm _ = (if h : w = w then _ else _) at hop
          rw [dif_pos rfl] at hop
          injection hop with hT ha hs
          subst hT
          cases ha
          cases he
          exact .inr (.inl ⟨w, _, b, s, hw.1, rfl, rfl⟩)
      | ren _ =>
          change SubE.ren _ = (if h : w = w then _ else _) at hop
          rw [dif_pos rfl] at hop
          cases hop
      | hide => exact he.elim
  | val t =>
      cases ee with
      | tm s =>
          injection hop with hT ha hs
          subst hT
          cases ha
          cases hw
          exact .inr (.inr ⟨_, t, s, rfl, rfl⟩)
      | ren _ => cases hop
      | hide => exact he.elim
  | absent =>
      cases ee with
      | hide => exact he.elim
      | ren _ => cases hop
      | tm _ => cases hop
  | hide => exact hw.elim

variable {G : Ctx} {ι' : VarSymb → VarSymb} (hl : Ok G l.toSubstA)
  (hlc : CohL ι' G l.toSubstA) (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
  (hy : G.wit y = some X) (hyd : G (.step y .dia) = some X)
include hl hlc hO hy hyd

theorem okW_witOpened : (witOpened hS l y).OkW X := by
  rcases opened_shape l hl hlc hO hy hyd with ⟨w, hw, hwe, _⟩ | ⟨w, a, b, s, hZ, hwe, hse⟩ |
      ⟨a, t, s, hwe, hse⟩
  · unfold witOpened; rw [hwe]; exact hS.wit w X hw
  · unfold witOpened; rw [hwe, hse]
    exact ⟨hZ.elim fun Z h => ⟨Z, hS.wit w Z h⟩, rfl⟩
  · unfold witOpened; rw [hwe, hse]
    exact rfl

theorem idxAlong_witOpened {p : List Step} (hp : Step.UpFree p) :
    (witOpened hS l y).idxAlong p = ((l.wit y).idxAlong p).upShift := by
  rcases opened_shape l hl hlc hO hy hyd with ⟨w, hw, hwe, _⟩ | ⟨w, a, b, s, hZ, hwe, hse⟩ |
      ⟨a, t, s, hwe, hse⟩
  · unfold witOpened; rw [hwe]; exact (VarSymb.upShift_ext w hp).symm
  · unfold witOpened; rw [hwe, hse]
    exact Ann.idxAt_mapIdx_upShift p (Ann.dia w a)
  · unfold witOpened; rw [hwe, hse]
    exact Ann.idxAt_mapIdx_upShift p (Ann.dia (.root (.free 0)) a)

theorem lands_witOpened (p : List Step) : (witOpened hS l y).Lands p ↔ (l.wit y).Lands p := by
  rcases opened_shape l hl hlc hO hy hyd with ⟨w, hw, hwe, _⟩ | ⟨w, a, b, s, hZ, hwe, hse⟩ |
      ⟨a, t, s, hwe, hse⟩
  · unfold witOpened; rw [hwe]; exact Iff.rfl
  · unfold witOpened; rw [hwe, hse]; exact Iff.rfl
  · unfold witOpened; rw [hwe, hse]
    cases p with
    | nil => exact Iff.rfl
    | cons s _ => cases s <;> exact Iff.rfl

theorem isWit_witOpened : (witOpened hS l y).isWit = (l.wit y).isWit := by
  rcases opened_shape l hl hlc hO hy hyd with ⟨w, hw, hwe, _⟩ | ⟨w, a, b, s, hZ, hwe, hse⟩ |
      ⟨a, t, s, hwe, hse⟩
  · unfold witOpened; rw [hwe]; rfl
  · unfold witOpened; rw [hwe, hse]; rfl
  · unfold witOpened; rw [hwe, hse]; rfl

/-- ⭐**The opened clause one level out**, by construction. -/
theorem opened_witOpened {z : VarSymb} (hz : (witOpened hS l y).idxAlong [] = z) :
    ((l.ty (.step y .dia)).upShiftE hS).mono (Ctx.le_optIn Δ' z) =
      (witOpened hS l y).optBody z := by
  rcases opened_shape l hl hlc hO hy hyd with ⟨w, hw, hwe, hse⟩ | ⟨w, a, b, s, hZ, hwe, hse⟩ |
      ⟨a, t, s, hwe, hse⟩
  · unfold witOpened at hz ⊢
    rw [hwe] at hz ⊢
    rw [hse]
    subst hz
    rfl
  · unfold witOpened at hz ⊢
    rw [hwe, hse] at hz ⊢
    subst hz
    change SubE.tm (Term.mono _ _) = (if h : w.upShift = w.upShift then _ else _)
    rw [dif_pos rfl, Term.mono_mono]
  · unfold witOpened at hz ⊢
    rw [hwe, hse] at hz ⊢
    rfl

theorem openedTo_witOpened {z : VarSymb} (hz : (witOpened hS l y).idxAlong [] = z)
    (hwt : (witOpened hS l y).isWit = true) :
    ∃ Z, Δ'.wit z = some Z ∧ Δ' (.step z .dia) = some Z := by
  have hz₀ : ((l.wit y).idxAlong []).upShift = z := by
    rw [← idxAlong_witOpened hS l hl hlc hO hy hyd Step.UpFree.nil]; exact hz
  rw [isWit_witOpened hS l hl hlc hO hy hyd] at hwt
  obtain ⟨Z, hZ, hZd⟩ := hlc.openedTo hO y X _ hy hyd rfl hwt
  subst hz₀
  refine ⟨Z, hS.wit _ Z hZ, ?_⟩
  have := hS.ty _ _ rfl hZd
  rwa [Ctx.ref_nonproj _ rfl] at this

end Opened

/-! ### The substitution -/

variable (θ : Subst σ Δ) (Γ : Ctx) (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
  (hfr : Δ.UpFresh) (l : SubstLevel σ Δ.homeD)

/-- ⭐**Substitution into `⇑`'s view** (docs §12.67, 3c), from the home level `l`: a home address
    one level out to `l`'s entry one level out (an opened witness's read off its content's), B's
    back entries and witnesses to the back images of `θ`'s entries (`ret`), and the levels above
    `l` as its homes. -/
def up : Subst σ Δ.up where
  ty v := match v.backOf with
    | some n => (θ.at n).backUp hU hF hfr
    | none => match v.upUnshift with
      | some v₀ => (l.ty v₀).upShiftE (ShiftFits.upFrom Δ Δ.homeD)
      | none => .hide
  wit y := match y.backOf with
    | some x => (θ.at x).toBackWit hU hF hfr
    | none => match y.upUnshift with
      | some y₀ =>
          if (Γ.homeD (.step y₀ .dia)).isSome then witOpened (ShiftFits.upFrom Δ Δ.homeD) l y₀
          else (l.wit y₀).upShiftW (ShiftFits.upFrom Δ Δ.homeD)
      | none => .hide
  home hU' := (θ.home hU').restD

/-- ⭐**`θ.up`'s index map**, read off the entries: below a back entry, the back image's indices;
    one level out, the home level's own index map, shifted. -/
def upIdx (w : VarSymb) : VarSymb :=
  match w.lastUp with
  | some (n, .back, 0, p) => (θ.at n).backIdx Δ p
  | _ => match w.upUnshift with
    | some w₀ => (canonIdx Γ.homeD l.toSubstA w₀).upShift
    | none => w

theorem up_ty_shift (v : VarSymb) :
    (θ.up Γ hU hF hfr l).ty v.upShift = (l.ty v).upShiftE (ShiftFits.upFrom Δ Δ.homeD) := by
  simp only [up, VarSymb.backOf_upShift, VarSymb.upUnshift_upShift]

theorem up_ty_back (n : VarSymb) :
    (θ.up Γ hU hF hfr l).ty (.step n (.up .back 0)) = (θ.at n).backUp hU hF hfr := rfl

theorem up_wit_shift (y : VarSymb) :
    (θ.up Γ hU hF hfr l).wit y.upShift =
      if (Γ.homeD (.step y .dia)).isSome then witOpened (ShiftFits.upFrom Δ Δ.homeD) l y
      else (l.wit y).upShiftW (ShiftFits.upFrom Δ Δ.homeD) := by
  simp only [up, VarSymb.backOf_upShift, VarSymb.upUnshift_upShift]

theorem up_wit_backW (x : VarSymb) :
    (θ.up Γ hU hF hfr l).wit (.step x (.up .back 0)) = (θ.at x).toBackWit hU hF hfr := rfl

theorem upIdx_back (n : VarSymb) {p : List Step} (hp : Step.UpFree p) :
    upIdx θ Γ l ((VarSymb.step n (.up .back 0)).ext p) = (θ.at n).backIdx Δ p := by
  unfold upIdx
  rw [VarSymb.lastUp_up n .back 0 hp]

theorem upIdx_shift {w w₀ : VarSymb} (hw : w.upUnshift = some w₀) :
    upIdx θ Γ l w = (canonIdx Γ.homeD l.toSubstA w₀).upShift := by
  unfold upIdx
  split
  · rename_i n p h
    have := VarSymb.upUnshift_ext_none (v := .step n (.up .back 0)) p
      (by simp only [VarSymb.upUnshift, Step.upUnshift]; cases n.upUnshift <;> rfl)
    rw [← VarSymb.lastUp_eq h, hw] at this
    cases this
  · rw [hw]

variable {θ Γ hU hF hfr l}

/-- ⭐**`θ.up` fits `Γ.up`**, given `θ` fits `Γ` and the home level fits the home. -/
theorem ok_up {ι' : VarSymb → VarSymb} (hθ : Ok Γ θ) (hl : Ok Γ.homeD l.toSubstA)
    (hlc : CohL ι' Γ.homeD l.toSubstA) : Ok Γ.up (θ.up Γ hU hF hfr l) := by
  refine ⟨fun v T hv hT => ?_, fun hO y X hy => ?_⟩
  · rcases Ctx.upFrom_cases hT with ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
    · rw [up_ty_shift]
      exact SubE.okRef_upShiftE _ (hl.ty v' T (VarSymb.lastProj_of_upShift hv) hv')
    · obtain ⟨-, hr⟩ := Ctx.backTy_ref hn
      exact SubE.okRef_backUp hU hF hfr (okRef_at hθ hr)
  · rw [Ctx.up, Ctx.upFrom_wit] at hy
    cases hb : y.backOf with
    | some x =>
        rw [hb] at hy
        rw [VarSymb.eq_of_backOf hb, up_wit_backW]
        exact SubE.okW_toBackWit hU hF hfr (okRef_at hθ (Ctx.backWit_ref hy).2)
    | none =>
        rw [hb] at hy
        cases hu : y.upUnshift with
        | none => rw [hu] at hy; cases hy
        | some y₀ =>
            rw [hu, Option.bind_some] at hy
            rw [VarSymb.eq_upShift_of_upUnshift hu, up_wit_shift]
            split_ifs with hop
            · have hyd : Γ.homeD (.step y₀ .dia) = some X := by
                rcases Γ.homeD.wit_dia y₀ X hy with h | h
                · rw [h] at hop; cases hop
                · exact h
              exact okW_witOpened _ l hl hlc hO hy hyd
            · exact WitE.okW_upShiftW _ (hl.wit hO y₀ X hy)

/-- ⭐**`θ.up` is coherent with its index map** (T off: no identity contents). -/
theorem cohL_up {ι' : VarSymb → VarSymb} (hθ : Ok Γ θ) (hT : ModalSys.T = false)
    (hl : Ok Γ.homeD l.toSubstA) (hlc : CohL ι' Γ.homeD l.toSubstA) :
    CohL (upIdx θ Γ l) Γ.up (θ.up Γ hU hF hfr l) := by
  have hnoT : ∀ {y : VarSymb} {X : VarType}, Γ.up.witT y = some X → False := fun hy => by
    have := (Ctx.witT_spec hy).1
    rw [hT] at this
    cases this
  refine cohL_of (ok_up hθ hl hlc) ?_ ?_ ?_ ?_ (fun _ _ _ hy => (hnoT hy).elim)
    (fun _ _ _ hy => (hnoT hy).elim)
  · intro v T hv hT' p hp
    rcases Ctx.upFrom_cases hT' with ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
    · rw [up_ty_shift, SubE.idxAlong_upShiftE _ hp,
        upIdx_shift θ Γ l
        (VarSymb.upUnshift_upShift_ext v' hp)]
      have hr : Γ.homeD.ref v' = some T := by
        rw [Ctx.ref_nonproj _ (VarSymb.lastProj_of_upShift hv)]; exact hv'
      congr 1
      rw [canonIdx_ty hlc hr hp, ← hlc.ty v' T hr p hp,
        at_nonproj _ (VarSymb.lastProj_of_upShift hv)]
      rfl
    · obtain ⟨-, hr⟩ := Ctx.backTy_ref hn
      rw [up_ty_back, SubE.idxAlong_backUp hU hF hfr p (okRef_at hθ hr), upIdx_back θ Γ l n hp]
  · intro hO y X hy p hlp hp
    rw [Ctx.up, Ctx.upFrom_wit] at hy
    cases hb : y.backOf with
    | some x =>
        rw [hb] at hy
        rw [VarSymb.eq_of_backOf hb] at hlp ⊢
        rw [up_wit_backW] at hlp ⊢
        rw [SubE.idxAlong_toBackWit hU hF hfr p (okRef_at hθ (Ctx.backWit_ref hy).2),
          upIdx_back θ Γ l x hp]
    | none =>
        rw [hb] at hy
        cases hu : y.upUnshift with
        | none => rw [hu] at hy; cases hy
        | some y₀ =>
            rw [hu, Option.bind_some] at hy
            rw [VarSymb.eq_upShift_of_upUnshift hu] at hlp ⊢
            rw [upIdx_shift θ Γ l (VarSymb.upUnshift_upShift_ext y₀ hp)]
            rw [up_wit_shift] at hlp ⊢
            split_ifs at hlp ⊢ with hop
            · have hyd : Γ.homeD (.step y₀ .dia) = some X := by
                rcases Γ.homeD.wit_dia y₀ X hy with h | h
                · rw [h] at hop; cases hop
                · exact h
              rw [idxAlong_witOpened _ l hl hlc hO hy hyd hp]
              rw [lands_witOpened _ l hl hlc hO hy hyd] at hlp
              congr 1
              rw [canonIdx_wit hlc hO hy hlp hp]
              exact hlc.wit hO y₀ X hy p hlp hp
            · rw [WitE.idxAlong_upShiftW _ hp]
              rw [WitE.lands_upShiftW] at hlp
              congr 1
              rw [canonIdx_wit hlc hO hy hlp hp]
              exact hlc.wit hO y₀ X hy p hlp hp
  · intro hO y X z hy hyd hz
    rcases Ctx.upFrom_cases hyd with ⟨v', hv', hv''⟩ | ⟨n, hn, -⟩
    · cases v' with
      | root _ => cases hv'
      | step u s =>
          injection hv' with hyu hs
          have hs' : s = .dia := by cases s <;> first | rfl | cases hs
          subst hs' hyu
          rw [Ctx.up, Ctx.upFrom_wit_upShift] at hy
          have hop : (Γ.homeD (.step u .dia)).isSome = true := by rw [hv'']; rfl
          rw [up_wit_shift, if_pos hop] at hz ⊢
          rw [show (θ.up Γ hU hF hfr l).ty (VarSymb.step u.upShift .dia) = _ from
            up_ty_shift θ Γ hU hF hfr l (.step u .dia)]
          exact opened_witOpened _ l hl hlc hO hy hv'' hz
    · cases hn
  · intro hO y X z hy hyd hz hwt
    rcases Ctx.upFrom_cases hyd with ⟨v', hv', hv''⟩ | ⟨n, hn, -⟩
    · cases v' with
      | root _ => cases hv'
      | step u s =>
          injection hv' with hyu hs
          have hs' : s = .dia := by cases s <;> first | rfl | cases hs
          subst hs' hyu
          rw [Ctx.up, Ctx.upFrom_wit_upShift] at hy
          have hop : (Γ.homeD (.step u .dia)).isSome = true := by rw [hv'']; rfl
          rw [up_wit_shift, if_pos hop] at hz hwt
          exact openedTo_witOpened _ l hl hlc hO hy hv'' hz hwt
    · cases hn

/-- ⭐**`θ.up` is coherent**: at its level (`cohL_up`), and at its homes (the levels above `l`,
    which fit as `θ`'s did). -/
theorem coh_up {ι' : VarSymb → VarSymb} (hθ : Ok Γ θ) (hT : ModalSys.T = false)
    (hl : Ok Γ.homeD l.toSubstA) (hlc : CohL ι' Γ.homeD l.toSubstA)
    (hrest : match Γ.homeD.home with
      | none => True
      | some G₀ => HomesFitC G₀ Δ.homeD.home (θ.home hU).restD) :
    Coh (upIdx θ Γ l) Γ.up (θ.up Γ hU hF hfr l) :=
  ⟨cohL_up hθ hT hl hlc, fun _ => hrest⟩

/-- `⇑`'s view from an up-fresh home is up-fresh at every home. -/
theorem _root_.V12M.Ctx.UpFreshH.up {Δ : Ctx} (h : Δ.UpFreshH) : Δ.up.UpFreshH := by
  have hD : Δ.homeD.UpFreshH := by
    cases hH : Δ.home with
    | none =>
        change (Δ.home.getD Ctx.empty).UpFreshH
        rw [hH]
        intro _ _ _ _ _ _ h
        exact absurd h (by simp [Ctx.ref_none_of_rt])
    | some H =>
        change (Δ.home.getD Ctx.empty).UpFreshH
        rw [hH]
        exact h.home hH
  exact Ctx.UpFreshH.mk (Ctx.UpFresh.upFrom hD.self) fun _ hH => hD.home hH

/-- ⭐**What `⇑`'s case reads off a coherent substitution** with a present top level: the level
    fits the source's home, the levels above it fit, and the target has a home. -/
theorem up_data {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hc : Coh ι Γ θ)
    (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true)
    {l : SubstLevel σ Δ.homeD} (hl : (θ.home hU).topD = some l) :
    (∃ ι' : VarSymb → VarSymb, Ok Γ.homeD l.toSubstA ∧ CohL ι' Γ.homeD l.toSubstA) ∧
      (match Γ.homeD.home with
        | none => True
        | some G₀ => HomesFitC G₀ Δ.homeD.home (θ.home hU).restD) ∧
      Δ.home.isSome = true := by
  obtain ⟨G, hG⟩ := Option.isSome_iff_exists.mp hh
  have h : (match Γ.home with
      | none => True
      | some G => HomesFitC G Δ.home (θ.home hU)) := hc.home hU
  rw [hG] at h
  have hGD : Γ.homeD = G := by simp [Ctx.homeD, hG]
  rw [hGD]
  have hΔ : Δ.home.isSome = true := SubstStack.isSome_of_topD hl
  obtain ⟨h₁, h₂⟩ := homesFitC_topD h hl
  exact ⟨h₁, h₂, hΔ⟩

end Subst

/-! ## Slots at the homes -/

namespace Ctx

omit [ModalSys] in
/-- ⭐**No slot from `d` at any home** (docs §12.67, 3c): a home's slots are bound outside, so
    `⇑`'s view has none from `d` either (`SlotsFrom.up`).  What `WFF.subst` carries alongside
    `SlotsFrom` while `⇑` is in force. -/
def HomeSlots : Ctx → ℕ → Prop
  | ⟨_, _, _, _, none⟩, _ => True
  | ⟨_, _, _, _, some H⟩, d => H.SlotsFrom d ∧ HomeSlots H d
termination_by structural Γ => Γ

omit [ModalSys] in
theorem HomeSlots.of_home {Γ H : Ctx} {d : ℕ} (h : Γ.HomeSlots d) (hH : Γ.home = some H) :
    H.SlotsFrom d ∧ H.HomeSlots d := by
  rcases Γ with ⟨_, _, _, _, _ | H'⟩
  · cases hH
  · cases hH
    exact h

omit [ModalSys] in
theorem HomeSlots.mk {Γ : Ctx} {d : ℕ}
    (h : ∀ H, Γ.home = some H → H.SlotsFrom d ∧ H.HomeSlots d) : Γ.HomeSlots d := by
  rcases Γ with ⟨_, _, _, _, _ | H'⟩
  · trivial
  · exact h H' rfl

omit [ModalSys] in
theorem SlotsFrom.mono' {Γ : Ctx} {d e : ℕ} (h : Γ.SlotsFrom d) (hde : d ≤ e) :
    Γ.SlotsFrom e :=
  ⟨fun v n hv hn => h v n hv (le_trans hde hn), fun y n hy hn => h.wit y n hy (le_trans hde hn)⟩

omit [ModalSys] in
theorem HomeSlots.mono : ∀ (Γ : Ctx) {d e : ℕ}, Γ.HomeSlots d → d ≤ e → Γ.HomeSlots e
  | ⟨_, _, _, _, none⟩, _, _, _, _ => trivial
  | ⟨_, _, _, _, some H⟩, _, _, h, hde => ⟨h.1.mono' hde, HomeSlots.mono H h.2 hde⟩

theorem HomeSlots.boxIn {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) (h : Γ.HomeSlots d) :
    Γ.boxIn.HomeSlots d :=
  HomeSlots.mk fun H hH => by cases hH; exact ⟨hs, h⟩

theorem HomeSlots.diaIn {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) (h : Γ.HomeSlots d)
    (x : VarSymb) : (Γ.diaIn x).HomeSlots d :=
  HomeSlots.mk fun H hH => by cases hH; exact ⟨hs, h⟩

omit [ModalSys] in
theorem HomeSlots.insert {Γ : Ctx} {d : ℕ} (h : Γ.HomeSlots d) (r : Root) (T : VarType) :
    (Γ.insert r T).HomeSlots (d + 1) :=
  HomeSlots.mk fun _ hH => by
    obtain ⟨h₁, h₂⟩ := h.of_home hH
    exact ⟨h₁.mono' (by omega), HomeSlots.mono _ h₂ (by omega)⟩

omit [ModalSys] in
theorem HomeSlots.optIn {Γ : Ctx} {d : ℕ} (h : Γ.HomeSlots d) (y : VarSymb) :
    (Γ.optIn y).HomeSlots d :=
  HomeSlots.mk fun _ hH => h.of_home hH

theorem HomeSlots.optInT {Γ : Ctx} {d : ℕ} (h : Γ.HomeSlots d) (y : VarSymb) :
    (Γ.optInT y).HomeSlots d :=
  HomeSlots.mk fun _ hH => h.of_home hH

/-- `⇑`'s view: the homes above the home. -/
theorem HomeSlots.up {Γ : Ctx} {d : ℕ} (h : Γ.HomeSlots d) : Γ.up.HomeSlots d := by
  refine HomeSlots.mk fun H hH => ?_
  cases hG : Γ.home with
  | none =>
      change (Γ.home.getD Ctx.empty).home = some H at hH
      rw [hG] at hH
      cases hH
  | some G =>
      change (Γ.home.getD Ctx.empty).home = some H at hH
      rw [hG] at hH
      exact (h.of_home hG).2.of_home hH

omit [ModalSys] in
theorem rt_upShift : ∀ v : VarSymb, v.upShift.rt = v.rt
  | .root _ => rfl
  | .step v _ => rt_upShift v

/-- ⭐**`⇑`'s view has no slot from `d`** where the context and its home have none. -/
theorem SlotsFrom.up {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) (h : Γ.HomeSlots d) :
    Γ.up.SlotsFrom d := by
  have hG : Γ.homeD.SlotsFrom d := by
    cases hG : Γ.home with
    | none =>
        change (Γ.home.getD Ctx.empty).SlotsFrom d
        rw [hG]
        exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    | some G =>
        change (Γ.home.getD Ctx.empty).SlotsFrom d
        rw [hG]
        exact (h.of_home hG).1
  refine ⟨fun v n hv hn => ?_, fun y n hy hn => ?_⟩
  · cases he : Γ.up v with
    | none => rfl
    | some T =>
        exfalso
        rcases upFrom_cases he with ⟨v', rfl, hv'⟩ | ⟨m, rfl, hm⟩
        · rw [rt_upShift] at hv
          rw [hG v' n hv hn] at hv'
          cases hv'
        · have := (backTy_ref hm).2
          rw [ref_none_of_rt (fun w hw => hs w n hw hn) m hv] at this
          cases this
  · cases he : Γ.up.wit y with
    | none => rfl
    | some X =>
        exfalso
        change (Γ.upFrom Γ.homeD).wit y = some X at he
        rw [upFrom_wit] at he
        cases hb : y.backOf with
        | some x =>
            rw [hb] at he
            rw [VarSymb.eq_of_backOf hb] at hy
            have := (backWit_ref he).2
            rw [ref_none_of_rt (fun w hw => hs w n hw hn) x hy] at this
            cases this
        | none =>
            rw [hb] at he
            cases hu : y.upUnshift with
            | none => rw [hu] at he; cases he
            | some y₀ =>
                rw [hu, Option.bind_some] at he
                rw [VarSymb.eq_upShift_of_upUnshift hu, rt_upShift] at hy
                rw [hG.wit y₀ n hy hn] at he
                cases he

end Ctx

end V12M
