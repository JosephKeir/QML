import QML.QML_v12m_BSyntax

/-!
# QML v12m — the growing tree: arrows as item maps

The canonical model for strong 4 (`docs/v12-modal-extensions.md` §3 4, "The growing tree, on
paper") is B's network without back arrows: worlds of their own variables (`BArrow.ctxOf`), linked
by arrows.  B's arrows are index maps on roots (`BArrow.arrowS`): every item of a root lands in one
variable of the target.  The growing tree's cannot be: a lift sends `m.keep` to an **existing**
address `n` of the target, and two roots may share an image.  So here an arrow is an **item map**:
each item of the source's view — an address ending in a level step, `u.box` and `u.keep` (and for
a witness arrow `x.dia`) — goes to an address of the target (`itemS`).

Annotation indices follow by splitting an address at its first level step (`splitLevel`): the
item before it goes where the map sends it, the rest is kept (`itemIdx`).  An item's own address
is a projection path followed by its level step (`view_item`, from `BArrow.reach_ppath`), so the
split recovers it (`splitLevel_item`), and the arrow is coherent (`coh_itemS`).

B's arrows are the instance sending `u.box` to `BArrow.itemImg img u`.
-/

namespace V12M

-- The network translates views into flat languages, which have no witnesses: `NoArrowWit` is a
-- scope assumption (no arrow witnesses: `Opt` off, or T and 4 with it; docs §12.55, §12.56)
set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

/-! ## Splitting an address at its first level step -/

/-- The first non-structural step of a path (a level step, or `at`), with the projections before
    it and the steps after. -/
def splitLevel : List Step → Option (List Step × Step × List Step)
  | [] => none
  | s :: p =>
      if s.isStruct then (splitLevel p).map fun t => (s :: t.1, t.2.1, t.2.2)
      else some ([], s, p)

omit [ModalSys] in
/-- ⭐A projection path followed by a level step splits there. -/
theorem splitLevel_ppath : ∀ {q : List Step}, PPath q → ∀ {s : Step}, s.isStruct = false →
    ∀ k : List Step, splitLevel (q ++ s :: k) = some (q, s, k)
  | [], _, s, hs, k => by
      change (if s.isStruct then _ else _) = _
      rw [if_neg (by simp [hs])]
  | a :: q, h, s, hs, k => by
      change (if a.isStruct then _ else _) = _
      rw [if_pos (h a (by simp))]
      change Option.map _ (splitLevel (q ++ s :: k)) = _
      rw [splitLevel_ppath (fun s' hs' => h s' (by simp [hs'])) hs k]
      rfl

omit [ModalSys] in
/-- A path with no level step does not split. -/
theorem splitLevel_ppath_none : ∀ {q : List Step}, PPath q → splitLevel q = none
  | [], _ => rfl
  | a :: q, h => by
      change (if a.isStruct then _ else _) = _
      rw [if_pos (h a (by simp)), splitLevel_ppath_none (fun s' hs' => h s' (by simp [hs']))]
      rfl

omit [ModalSys] in
/-- What a split path is made of. -/
theorem splitLevel_spec : ∀ (q : List Step) {pre r : List Step} {s : Step},
    splitLevel q = some (pre, s, r) → q = pre ++ s :: r ∧ PPath pre ∧ s.isStruct = false
  | [], _, _, _, h => by cases h
  | a :: q, pre, r, s, h => by
      change (if a.isStruct then _ else _) = _ at h
      by_cases ha : a.isStruct = true
      · rw [if_pos ha] at h
        obtain ⟨⟨pre', s', r'⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨e, hp, hs⟩ := splitLevel_spec q hq
        refine ⟨by rw [e]; rfl, fun x hx => ?_, hs⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hp x hx
      · rw [if_neg ha] at h
        cases h
        exact ⟨rfl, fun x hx => absurd hx List.not_mem_nil, Bool.eq_false_iff.mpr ha⟩

omit [ModalSys] in
/-- A path that does not split is structural. -/
theorem ppath_of_splitLevel_none : ∀ {q : List Step}, splitLevel q = none → PPath q
  | [], _ => fun _ h => by cases h
  | a :: q, h => by
      change (if a.isStruct then _ else _) = _ at h
      by_cases ha : a.isStruct = true
      · rw [if_pos ha] at h
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ha
        · exact ppath_of_splitLevel_none (Option.map_eq_none_iff.mp h) t ht
      · rw [if_neg ha] at h
        cases h

omit [ModalSys] in
/-- A split survives a step appended at the end. -/
theorem splitLevel_snoc : ∀ (q : List Step) {pre r : List Step} {s : Step} (st : Step),
    splitLevel q = some (pre, s, r) → splitLevel (q ++ [st]) = some (pre, s, r ++ [st])
  | [], _, _, _, _, h => by cases h
  | a :: q, pre, r, s, st, h => by
      change (if a.isStruct then _ else _) = _ at h
      change (if a.isStruct then _ else _) = _
      by_cases ha : a.isStruct = true
      · rw [if_pos ha] at h ⊢
        obtain ⟨⟨pre', s', r'⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        change Option.map _ (splitLevel (q ++ [st])) = _
        rw [splitLevel_snoc q st hq]
        rfl
      · rw [if_neg ha] at h ⊢
        cases h
        rfl

/-! ## The renaming of an arrow -/

/-- ⭐The renaming of an arrow given by an item map `f`: an item (an address ending in a level
    step) goes to its image. -/
def itemS (σ : Signature) (Δ : Ctx) (f : VarSymb → VarSymb) : Subst σ Δ where
  ty v := match v with
  | .step u s => if s.isStruct then .hide else .ren (f (.step u s))
  | .root _ => .hide

/-- Where an item map sends annotation indices: the item before the first level step to its
    image, the rest kept. -/
def itemIdx (f : VarSymb → VarSymb) (a : VarSymb) : VarSymb :=
  match splitLevel a.path with
  | some (q, s, k) => (f (.step ((VarSymb.root a.rt).ext q) s)).ext k
  | none => a

/-- The images are declared at the items' types. -/
def ItemOk (Γ Δ : Ctx) (f : VarSymb → VarSymb) : Prop :=
  ∀ v T, v.lastProj = false → Γ v = some T → Δ.ref (f v) = some T

theorem ok_itemS {σ : Signature} {Γ Δ : Ctx} {f : VarSymb → VarSymb} (hf : ItemOk Γ Δ f)
    (hit : ∀ v T, v.lastProj = false → Γ v = some T → ∃ u s, v = .step u s)
    (hw : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → False := by wit_triv) :
    Subst.Ok Γ (itemS σ Δ f) := by
  refine ⟨fun v T hv hT => ?_, fun hO y X h => (hw hO y X h).elim⟩
  obtain ⟨u, s, rfl⟩ := hit v T hv hT
  have hs : s.isStruct = false := hv
  change (if s.isStruct then SubE.hide else .ren (f (.step u s))).OkRef T
  rw [if_neg (by simp [hs])]
  exact hf _ T hv hT

omit [ModalSys] in
/-- The index map of an item map at an item `u.s`, followed by `p`, for `u` a projection path. -/
theorem itemIdx_item (f : VarSymb → VarSymb) {u : VarSymb} (hu : PPath u.path) {s : Step}
    (hs : s.isStruct = false) (p : List Step) :
    itemIdx f ((VarSymb.step u s).ext p) = (f (.step u s)).ext p := by
  unfold itemIdx
  rw [VarSymb.ext_path, VarSymb.ext_rt]
  rw [show (VarSymb.step u s).path ++ p = u.path ++ s :: p by
    change (u.path ++ [s]) ++ p = _
    simp, splitLevel_ppath hu hs p]
  change (f (.step ((VarSymb.root u.rt).ext u.path) s)).ext p = _
  rw [← VarSymb.eq_root_ext u]

/-- ⭐An item map is coherent with its index map, given the items are projection paths followed
    by a level step. -/
theorem coh_itemS {σ : Signature} {Γ Δ : Ctx} {f : VarSymb → VarSymb} (hf : ItemOk Γ Δ f)
    (hit : ∀ v T, v.lastProj = false → Γ v = some T → ∃ u s, v = .step u s ∧ PPath u.path)
    (hw : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → False := by wit_triv)
    (hat : ∀ y X, Γ (.step y .at) = some X → False)
    (hhome : Subst.HomesFit Γ (itemS σ Δ f) := by homes_fit) :
    Subst.Coh (itemIdx f) Γ (itemS σ Δ f) := by
  refine Subst.coh_of (ok_itemS hf (fun v T hv hT => ?_) hw) (hhome := hhome) ?_
    (fun hO y X h => (hw hO y X h).elim) (fun hO y X _ h => (hw hO y X h).elim)
    (fun hO y X _ h => (hw hO y X h).elim) (fun y X _ _ h => (hat y X h).elim)
    (fun y X _ _ h => (hat y X h).elim)
  · obtain ⟨u, s, rfl, _⟩ := hit v T hv hT
    exact ⟨u, s, rfl⟩
  intro v T hv hT p _
  obtain ⟨u, s, rfl, hu⟩ := hit v T hv hT
  have hs : s.isStruct = false := hv
  change (if s.isStruct then SubE.hide else .ren (f (.step u s))).idxAlong p = _
  rw [if_neg (by simp [hs]), itemIdx_item f hu hs p]
  rfl

/-! ## The items of a world's views -/


/-- ⭐An item of the `□` view of a world is a reachable address followed by a level step. -/
theorem boxIn_item {Γ : Ctx} [hf : Γ.Flat] {v : VarSymb} {T : VarType}
    (h : Γ.boxIn v = some T) :
    ∃ u s, v = .step u s ∧ PPath u.path ∧ ∃ U, Γ.ref u = some U := by
  match v with
  | .step u .box =>
      have hu := (Ctx.boxIn_box h).2
      exact ⟨u, .box, rfl, (reach_ppathC hf hu).1, _, hu⟩
  | .step u .keep =>
      have hu := (Ctx.boxIn_keep h).2.1
      exact ⟨u, .keep, rfl, (reach_ppathC hf hu).1, _, hu⟩
  | .root _ => cases h
  | .step _ .fst => cases h
  | .step _ .snd => cases h
  | .step _ .dia => cases h
  | .step _ .here => cases h

/-- An item of a `◇_x` view: one of the `□` view, or `x.dia`. -/
theorem diaIn_item {Γ : Ctx} [hf : Γ.Flat] {x v : VarSymb} {T : VarType}
    (h : (Γ.diaIn x) v = some T) (hk : ModalSys.keepOpt = false := by keepopt_off) :
    ∃ u s, v = .step u s ∧ PPath u.path ∧ ∃ U, Γ.ref u = some U := by
  match v with
  | .step u .dia =>
      obtain ⟨-, rfl, h⟩ := Ctx.diaIn_dia h
      cases hx : Γ.ref u with
      | none => rw [hx] at h; cases h
      | some U => exact ⟨u, .dia, rfl, (reach_ppathC hf hx).1, U, hx⟩
  | .step u .at =>
      have := (Ctx.diaIn_at h).1
      rw [hk] at this
      cases this
  | .step u .box => exact boxIn_item (Γ := Γ) h
  | .step u .keep => exact boxIn_item (Γ := Γ) h
  | .root r => exact boxIn_item (Γ := Γ) h
  | .step u .fst => exact boxIn_item (Γ := Γ) h
  | .step u .snd => exact boxIn_item (Γ := Γ) h
  | .step u .here => exact boxIn_item (Γ := Γ) h

theorem coh_itemS_boxIn [ModalSys.NoArrowWit] {σ : Signature}
    {Γ : Ctx} [Γ.Flat] {Δ : Ctx} {f : VarSymb → VarSymb}
    (hf : ItemOk Γ.boxIn Δ f) (hhome : Subst.HomesFit Γ.boxIn (itemS σ Δ f) := by homes_fit) :
    Subst.Coh (itemIdx f) Γ.boxIn (itemS σ Δ f) :=
  coh_itemS hf (fun _ _ _ hT => by
    obtain ⟨u, s, e, hu, _⟩ := boxIn_item hT
    exact ⟨u, s, e, hu⟩) (hat := fun _ _ h => nomatch h) (hhome := hhome)

theorem coh_itemS_diaIn [ModalSys.NoArrowWit] {σ : Signature}
    {Γ : Ctx} [Γ.Flat] {x : VarSymb} {Δ : Ctx}
    {f : VarSymb → VarSymb} (hf : ItemOk (Γ.diaIn x) Δ f)
    (hk : ModalSys.keepOpt = false := by keepopt_off)
    (hhome : Subst.HomesFit (Γ.diaIn x) (itemS σ Δ f) := by homes_fit) :
    Subst.Coh (itemIdx f) (Γ.diaIn x) (itemS σ Δ f) :=
  coh_itemS (hhome := hhome) hf (fun _ _ _ hT => by
    obtain ⟨u, s, e, hu, _⟩ := diaIn_item hT hk
    exact ⟨u, s, e, hu⟩) (hat := fun _ _ h => by
      have := (Ctx.diaIn_at h).1
      rw [hk] at this
      cases this)

end GArrow

end V12M
