import QML.QML_v12m_GItems
import QML.QML_v12m_BAbs

/-!
# QML v12m — the growing tree: view tuples

Under T, a `◇`-lifted root keeps literally to its lifted term, so its labels carry the child's
paths; for a term that uses a kept content possibility (`z.dia.keep`) the path operations then merge
positions of the root that differ (`docs/v12-modal-extensions.md` §3 4, "⚠ Paper pass: `◇`-lifted
terms break …").  So strong 4's `◇`-lift lifts only the **generic** possible object of each view
(D-H1), and every other possible object is kept from a term pulled back to it:

* `keepItems`: the reachable keepable addresses of a world language; `boxItems`: the declared items
  of its `□` view — `boxItems_spec`, and ⭐`mem_boxItems`: every one is listed;
* `itemsTm`: the tuple of the items' η-expansions;
* ⭐`viewTuple`: `◇_z ⟨η(z.dia), η(item₁), …⟩`, the view tuple of a possible address `z`;
* `LiftAdm`: the terms the chain lifts — necessary terms and view tuples;
* ⭐`pullS`: `z`'s view pulled back to the view of a root `x` lifted to the view tuple
  (`z.dia ↦ x.dia.fst`, the `k`-th item `↦` the `k`-th component of `x.dia.snd`), with `ok_pullS`
  and `coh_pullS` (`pullIdx`).
-/

namespace V12M

-- The pull-backs' `Ok` and `Coh` (`ok_pullS`, `coh_pullS` and their kin) read views without arrow
-- witnesses and take `NoArrowWit` (docs §12.55, §12.56); the witness-aware ones are 4d-C's
set_option linter.unusedSectionVars false

variable [ModalSys]

open BArrow

/-! ## Reachable keepable addresses -/

/-- The projection paths out of a type, with where they lead. -/
def VarType.projPaths : VarType → List (List Step × VarType)
  | .VTypeProd A B => ([], .VTypeProd A B) ::
      ((VarType.projPaths A).map (fun q => (Step.fst :: q.1, q.2)) ++
        (VarType.projPaths B).map (fun q => (Step.snd :: q.1, q.2)))
  | .VTypeBox A => ([], .VTypeBox A) ::
      (if ModalSys.T then (VarType.projPaths A).map (fun q => (Step.here :: q.1, q.2)) else [])
  | .Var => [([], .Var)]
  | .VTypeOne => [([], .VTypeOne)]
  | .VTypeDia A => [([], .VTypeDia A)]

theorem VarType.projPaths_spec : ∀ (U : VarType) {q : List Step} {T : VarType},
    (q, T) ∈ U.projPaths → PPath q ∧ U.walk q = some T
  | .VTypeProd A B, q, T, h => by
      simp only [VarType.projPaths, List.mem_cons, List.mem_append, List.mem_map] at h
      rcases h with h | ⟨⟨q', T'⟩, hm, he⟩ | ⟨⟨q', T'⟩, hm, he⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨(fun _ h => nomatch h), rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨hp, hw⟩ := VarType.projPaths_spec A hm
        exact ⟨fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ rfl) (hp s), hw⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨hp, hw⟩ := VarType.projPaths_spec B hm
        exact ⟨fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ rfl) (hp s), hw⟩
  | .VTypeBox A, q, T, h => by
      simp only [VarType.projPaths, List.mem_cons] at h
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨(fun _ h => nomatch h), rfl⟩
      · cases hT : ModalSys.T with
        | false => rw [hT] at h; simp at h
        | true =>
            rw [hT, if_pos rfl, List.mem_map] at h
            obtain ⟨⟨q', T'⟩, hm, he⟩ := h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
            obtain ⟨hp, hw⟩ := VarType.projPaths_spec A hm
            refine ⟨fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ rfl) (hp s), ?_⟩
            change ((VarType.VTypeBox A).step .here).bind _ = _
            simp only [VarType.step, hT, if_true, Option.bind_some]
            exact hw
  | .Var, q, T, h => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨(fun _ h => nomatch h), rfl⟩
  | .VTypeOne, q, T, h => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨(fun _ h => nomatch h), rfl⟩
  | .VTypeDia A, q, T, h => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨(fun _ h => nomatch h), rfl⟩

theorem VarType.mem_projPaths_self : ∀ U : VarType, ([], U) ∈ U.projPaths
  | .VTypeProd _ _ => List.mem_cons_self
  | .VTypeBox _ => List.mem_cons_self
  | .Var => List.mem_cons_self
  | .VTypeOne => List.mem_cons_self
  | .VTypeDia _ => List.mem_cons_self

theorem VarType.mem_projPaths : ∀ (q : List Step) (U : VarType) {T : VarType}, PPath q →
    U.walk q = some T → (q, T) ∈ U.projPaths
  | [], U, T, _, h => by
      cases Option.some.inj h
      exact VarType.mem_projPaths_self U
  | s :: q, U, T, hq, h => by
      have hq' : PPath q := fun s' h => hq s' (List.mem_cons_of_mem _ h)
      change (U.step s).bind (fun V => V.walk q) = some T at h
      cases hV : U.step s with
      | none => rw [hV] at h; cases h
      | some V =>
          rw [hV] at h
          have ih := VarType.mem_projPaths q V hq' h
          cases U <;> cases s <;> simp only [VarType.step] at hV <;> try cases hV
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, ih, rfl⟩))
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩))
          · exact absurd (hq _ List.mem_cons_self) (by decide)
          · rename_i A
            split_ifs at hV with hT
            cases hV
            refine List.mem_cons_of_mem _ ?_
            simp only [hT, if_true]
            exact List.mem_map.mpr ⟨_, ih, rfl⟩
          · exact absurd (hq _ List.mem_cons_self) (by decide)

/-- The reachable keepable addresses of a world language, with their types. -/
def keepItems (l : List Entry) : List (VarSymb × VarType) :=
  (List.range l.length).flatMap fun r =>
    match ctxOfE l (.root (.free r)) with
    | some R => (R.projPaths.filter fun q => q.2.keepable).map
        fun q => ((VarSymb.root (.free r)).ext q.1, q.2)
    | none => []

theorem keepItems_spec (l : List Entry) :
    ∀ e ∈ keepItems l, (ctxOfE l).ref e.1 = some e.2 ∧ e.2.keepable = true := by
  intro e he
  simp only [keepItems, List.mem_flatMap, List.mem_range] at he
  obtain ⟨r, -, he⟩ := he
  cases hR : ctxOfE l (.root (.free r)) with
  | none => rw [hR] at he; cases he
  | some R =>
      rw [hR] at he
      rw [List.mem_map] at he
      obtain ⟨q, hq, rfl⟩ := he
      rw [List.mem_filter] at hq
      obtain ⟨hq, hk⟩ := hq
      obtain ⟨q, T⟩ := q
      obtain ⟨hp, hw⟩ := VarType.projPaths_spec _ hq
      refine ⟨?_, by simpa using hk⟩
      rw [Ctx.ref_ext_ppath _ _ _ hp, Ctx.ref_nonproj _ rfl, hR]
      exact hw

omit [ModalSys] in
theorem ext_append_step (v : VarSymb) (s : Step) :
    ∀ p : List Step, v.ext (p ++ [s]) = (v.ext p).step s := by
  intro p
  induction p generalizing v with
  | nil => rfl
  | cons t p ih => exact ih (.step v t)

omit [ModalSys] in
theorem eq_root_ext : ∀ y : VarSymb, y = (VarSymb.root y.rt).ext y.path
  | .root _ => rfl
  | .step v s => by
      change VarSymb.step v s = (VarSymb.root v.rt).ext (v.path ++ [s])
      rw [ext_append_step, ← eq_root_ext v]

/-- ⭐**Every reachable keepable address of a world language is listed.** -/
theorem mem_keepItems {l : List Entry} {w : VarSymb} {T : VarType}
    (h : (ctxOfE l).ref w = some T) (hk : T.keepable = true) : (w, T) ∈ keepItems l := by
  obtain ⟨hp, r, hr⟩ := reach_ppathC inferInstance h
  have hw : w = (VarSymb.root (.free r)).ext w.path := by
    have := eq_root_ext w
    rwa [hr] at this
  rw [hw, Ctx.ref_ext_ppath _ _ _ hp] at h
  cases hU : (ctxOfE l).ref (.root (.free r)) with
  | none => rw [hU] at h; cases h
  | some U =>
      rw [hU] at h
      rw [Ctx.ref_nonproj _ rfl] at hU
      obtain ⟨r', e, hlt⟩ := ctxOfE_decl hU
      cases e
      simp only [keepItems, List.mem_flatMap, List.mem_range]
      refine ⟨r, hlt, ?_⟩
      rw [hU]
      simp only [List.mem_map, List.mem_filter]
      exact ⟨(w.path, T), ⟨VarType.mem_projPaths _ _ hp h, by simpa using hk⟩, by rw [← hw]⟩

/-- The declared items of a world language's `□` view, with their types: each reachable keepable
    address kept, and, unless only kept items are visible, each reachable necessary address's
    contents. -/
def boxItems (l : List Entry) : List (VarSymb × VarType) :=
  (keepItems l).flatMap fun e => (VarSymb.step e.1 .keep, e.2) ::
    (if ModalSys.keepOnly then [] else
      match e.2 with
      | .VTypeBox A => [(VarSymb.step e.1 .box, A)]
      | _ => [])

theorem boxItems_spec (hF : ModalSys.Four = true) (l : List Entry) :
    ∀ e ∈ boxItems l, (ctxOfE l).boxIn e.1 = some e.2 := by
  intro e he
  simp only [boxItems, List.mem_flatMap, List.mem_cons] at he
  obtain ⟨⟨w, T⟩, hm, he⟩ := he
  obtain ⟨hw, hk⟩ := keepItems_spec l _ hm
  rcases he with rfl | he
  · exact Ctx.boxIn_keep_of' hF hw hk
  · cases hko : ModalSys.keepOnly with
    | true => simp [hko] at he
    | false =>
        simp only [hko, Bool.false_eq_true, if_false] at he
        cases T with
        | VTypeBox A =>
            obtain rfl := List.mem_singleton.mp he
            exact Ctx.boxIn_box_of hko hw
        | _ => simp at he

/-- ⭐**Every declared item of a world language's `□` view is listed.** -/
theorem mem_boxItems {l : List Entry} {v : VarSymb} {T : VarType}
    (h : (ctxOfE l).boxIn v = some T) : (v, T) ∈ boxItems l := by
  match v, h with
  | .step u .keep, h =>
      obtain ⟨-, hu, hk⟩ := Ctx.boxIn_keep h
      simp only [boxItems, List.mem_flatMap]
      exact ⟨(u, T), mem_keepItems hu hk, List.mem_cons_self⟩
  | .step u .box, h =>
      obtain ⟨hko, hu⟩ := Ctx.boxIn_box h
      simp only [boxItems, List.mem_flatMap]
      refine ⟨(u, .VTypeBox T), mem_keepItems hu rfl, List.mem_cons_of_mem _ ?_⟩
      simp [hko]
  | .root _, h => cases h
  | .step _ .fst, h => cases h
  | .step _ .snd, h => cases h
  | .step _ .dia, h => cases h
  | .step _ .here, h => cases h

/-! ## View tuples -/

/-- The type of a tuple of items. -/
def itemsTy : List (VarSymb × VarType) → VarType
  | [] => .VTypeOne
  | e :: L => .VTypeProd e.2 (itemsTy L)

/-- The tuple of the items' η-expansions. -/
def itemsTm {σ : Signature} {Γ : Ctx} :
    (L : List (VarSymb × VarType)) → (∀ e ∈ L, Γ.ref e.1 = some e.2) →
      Σ a : Ann (itemsTy L), Term σ Γ (itemsTy L) a
  | [], _ => ⟨_, .unit⟩
  | e :: L, h =>
      ⟨_, .pair (Term.eta e.1 e.2 (h e List.mem_cons_self))
        (itemsTm L (fun e' he' => h e' (List.mem_cons_of_mem _ he'))).2⟩

theorem boxItems_lastProj (l : List Entry) : ∀ e ∈ boxItems l, e.1.lastProj = false := by
  intro e he
  simp only [boxItems, List.mem_flatMap, List.mem_cons] at he
  obtain ⟨⟨w, T⟩, -, he⟩ := he
  rcases he with rfl | he
  · rfl
  · split_ifs at he
    · simp at he
    · split at he
      · obtain rfl := List.mem_singleton.mp he
        rfl
      · simp at he

theorem boxItems_ref (hF : ModalSys.Four = true) (l : List Entry) :
    ∀ e ∈ boxItems l, (ctxOfE l).boxIn.ref e.1 = some e.2 := fun e he =>
  (Ctx.ref_nonproj _ (boxItems_lastProj l e he)).trans (boxItems_spec hF l e he)

/-! ## Pulling a view back to a view tuple's root -/

/-- Where the `k`-th item sits in a tuple of items. -/
def itemPath : ℕ → List Step
  | 0 => [.fst]
  | k + 1 => .snd :: itemPath k

omit [ModalSys] in
theorem itemPath_ppath : ∀ k : ℕ, PPath (itemPath k)
  | 0 => fun s hs => by rw [List.mem_singleton.mp hs]; rfl
  | k + 1 => fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ rfl) (itemPath_ppath k s)

theorem itemsTy_walk : ∀ (L : List (VarSymb × VarType)) (k : ℕ) (hk : k < L.length),
    (itemsTy L).walk (itemPath k) = some L[k].2
  | _ :: _, 0, _ => rfl
  | _ :: L, k + 1, hk => itemsTy_walk L k (by rw [List.length_cons] at hk; omega)

/-- Split a path at its first level step. -/
def Step.splitLvl : List Step → Option (List Step × Step × List Step)
  | [] => none
  | s :: p =>
      if s.isProj then (Step.splitLvl p).map fun q => (s :: q.1, q.2.1, q.2.2) else some ([], s, p)

omit [ModalSys] in
theorem Step.splitLvl_append : ∀ {pre : List Step} (_ : PPath pre) {s : Step} (_ : s.isProj = false)
    (q : List Step), Step.splitLvl (pre ++ s :: q) = some (pre, s, q)
  | [], _, s, hs, q => by simp [Step.splitLvl, hs]
  | t :: pre, hp, s, hs, q => by
      have ht : t.isStruct = true := hp t List.mem_cons_self
      simp only [List.cons_append, Step.splitLvl, Step.isProj_of_isStruct ht, if_true]
      rw [Step.splitLvl_append (fun s' h => hp s' (List.mem_cons_of_mem _ h)) hs q]
      rfl

/-- ⭐**The pull-back of `z`'s view** to the view of a root `x` whose content is `z`'s view tuple:
    `z.dia ↦ x.dia.fst`, the `k`-th item of the `□` view `↦` the `k`-th item of `x.dia.snd`. -/
def pullS {σ : Signature} {Δ : Ctx} (l : List Entry) (z x : VarSymb) : Subst σ Δ where
  ty v := if v = .step z .dia then .ren (x.ext [.dia, .fst])
  else if (boxItems l).any (·.1 == v) then
    .ren (x.ext (.dia :: .snd :: itemPath ((boxItems l).findIdx (·.1 == v))))
  else .hide

/-- Where the pull-back sends annotation indices: by the address the index's first level step
    leaves from. -/
def pullIdx (l : List Entry) (z x : VarSymb) (y : VarSymb) : VarSymb :=
  match Step.splitLvl y.path with
  | some (pre, s, q) =>
      if s = .dia then
        (if (VarSymb.root y.rt).ext pre = z then x.ext (.dia :: .fst :: q) else y)
      else x.ext (.dia :: .snd ::
        (itemPath ((boxItems l).findIdx (·.1 == ((VarSymb.root y.rt).ext pre).step s)) ++ q))
  | none => y

theorem pullS_dia {σ : Signature} {Δ : Ctx} (l : List Entry) (z x : VarSymb) :
    pullS (σ := σ) (Δ := Δ) l z x (.step z .dia) = .ren (x.ext [.dia, .fst]) :=
  if_pos rfl

theorem pullS_item {σ : Signature} {Δ : Ctx} {l : List Entry} {z x v : VarSymb}
    (hvz : v ≠ .step z .dia) (hany : (boxItems l).any (·.1 == v) = true) :
    pullS (σ := σ) (Δ := Δ) l z x v =
      .ren (x.ext (.dia :: .snd :: itemPath ((boxItems l).findIdx (·.1 == v)))) :=
  (if_neg hvz).trans (if_pos hany)

theorem findIdx_lt_boxItems {l : List Entry} {v : VarSymb} {T : VarType}
    (h : (v, T) ∈ boxItems l) : (boxItems l).findIdx (·.1 == v) < (boxItems l).length :=
  List.findIdx_lt_length_of_exists ⟨_, h, by simp⟩

theorem getElem_findIdx_boxItems {l : List Entry} {v : VarSymb} {T : VarType}
    (h : (v, T) ∈ boxItems l) :
    ((boxItems l)[(boxItems l).findIdx (·.1 == v)]'(findIdx_lt_boxItems h)).1 = v := by
  have := List.findIdx_getElem (w := findIdx_lt_boxItems h)
  simpa using this

/-- `ok_pullS`'s item clause, with or without arrow witnesses. -/
theorem okTy_pullS (hF : ModalSys.Four = true)
    {σ : Signature} {Γ : Ctx} {l : List Entry}
    {z x : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : Γ.ref x = some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems l)))))
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    ∀ v T, v.lastProj = false → ((ctxOfE l).diaIn z) v = some T →
      ((pullS (σ := σ) (Δ := Γ.diaIn x) l z x) v).OkRef T := by
  have hxd : (Γ.diaIn x).ref (.step x .dia) = some (.VTypeProd Z (itemsTy (boxItems l))) :=
    Ctx.ref_diaIn_of hx
  intro v T _ hv
  by_cases hvz : v = .step z .dia
  · subst hvz
    have hZ : T = Z := by
      obtain ⟨-, -, hv⟩ := Ctx.diaIn_dia hv
      rw [hz] at hv
      cases hv
      rfl
    subst hZ
    rw [pullS_dia]
    exact Ctx.ref_fst_of hxd
  · have hb : (ctxOfE l).boxIn v = some T := by
      match v, hv with
      | .step u .dia, hv =>
          exact absurd (congrArg (VarSymb.step · Step.dia) (Ctx.diaIn_dia hv).2.1) hvz
      | .step u .at, hv =>
          have := (Ctx.diaIn_at hv).1
          rw [hk] at this
          cases this
      | .root _, hv => exact hv
      | .step _ .fst, hv => exact hv
      | .step _ .snd, hv => exact hv
      | .step _ .box, hv => exact hv
      | .step _ .keep, hv => exact hv
      | .step _ .here, hv => exact hv
    have hm := mem_boxItems hb
    have hany : (boxItems l).any (·.1 == v) = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
    rw [pullS_item hvz hany]
    have hlt := findIdx_lt_boxItems hm
    have hT : ((boxItems l)[(boxItems l).findIdx (·.1 == v)]'hlt).2 = T := by
      have e := boxItems_spec hF l _ (List.getElem_mem hlt)
      rw [getElem_findIdx_boxItems hm, hb] at e
      exact (Option.some.inj e).symm
    change (Γ.diaIn x).ref ((VarSymb.step x .dia).ext (.snd :: itemPath _)) = some T
    rw [Ctx.ref_ext_ppath _ _ _ (fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ rfl)
      (itemPath_ppath _ s)), hxd]
    change (itemsTy (boxItems l)).walk (itemPath _) = some T
    rw [itemsTy_walk _ _ hlt, hT]

theorem ok_pullS [ModalSys.NoArrowWit] (hF : ModalSys.Four = true)
    {σ : Signature} {Γ : Ctx} {l : List Entry}
    {z x : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : Γ.ref x = some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems l)))))
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    Subst.Ok ((ctxOfE l).diaIn z) (pullS (σ := σ) (Δ := Γ.diaIn x) l z x) :=
  ⟨okTy_pullS hF hz hx hk, by wit_triv⟩

omit [ModalSys] in
theorem ext_ext : ∀ (v : VarSymb) (p q : List Step), (v.ext p).ext q = v.ext (p ++ q)
  | _, [], _ => rfl
  | v, s :: p, q => ext_ext (.step v s) p q

/-- `coh_pullS`'s item clause, with or without arrow witnesses. -/
theorem cohTy_pullS (_hF : ModalSys.Four = true)
    {σ : Signature} {Γ : Ctx} {l : List Entry}
    {z x : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (_hx : Γ.ref x = some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems l)))))
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    ∀ v T, v.lastProj = false → ((ctxOfE l).diaIn z) v = some T → ∀ p, Step.UpFree p →
      ((pullS (σ := σ) (Δ := Γ.diaIn x) l z x) v).idxAlong p = pullIdx l z x (v.ext p) := by
  intro v T _ hv p _
  by_cases hvz : v = .step z .dia
  · subst hvz
    rw [pullS_dia]
    change (x.ext [.dia, .fst]).ext p = pullIdx l z x ((VarSymb.step z .dia).ext p)
    have hzp := (reach_ppathC inferInstance hz).1
    unfold pullIdx
    rw [VarSymb.ext_path, VarSymb.ext_rt,
      show (VarSymb.step z .dia).path ++ p = z.path ++ .dia :: p by
        change (z.path ++ [.dia]) ++ p = _
        simp,
      Step.splitLvl_append hzp rfl p]
    simp only [VarSymb.rt, ← eq_root_ext, if_true]
    rfl
  · have hb : (ctxOfE l).boxIn v = some T := by
      match v, hv with
      | .step u .dia, hv =>
          exact absurd (congrArg (VarSymb.step · Step.dia) (Ctx.diaIn_dia hv).2.1) hvz
      | .step u .at, hv =>
          have := (Ctx.diaIn_at hv).1
          rw [hk] at this
          cases this
      | .root _, hv => exact hv
      | .step _ .fst, hv => exact hv
      | .step _ .snd, hv => exact hv
      | .step _ .box, hv => exact hv
      | .step _ .keep, hv => exact hv
      | .step _ .here, hv => exact hv
    have hm := mem_boxItems hb
    have hany : (boxItems l).any (·.1 == v) = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
    rw [pullS_item hvz hany]
    change (x.ext _).ext p = _
    rw [ext_ext]
    obtain ⟨u, s, rfl, hs, hsd, hu⟩ : ∃ u s, v = .step u s ∧ s.isProj = false ∧ s ≠ .dia ∧
        PPath u.path := by
      match v, hb with
      | .step u .keep, hb =>
          exact ⟨u, .keep, rfl, rfl, by decide, (reach_ppathC inferInstance (Ctx.boxIn_keep
              hb).2.1).1⟩
      | .step u .box, hb =>
          exact ⟨u, .box, rfl, rfl, by decide, (reach_ppathC inferInstance (Ctx.boxIn_box hb).2).1⟩
      | .root _, hb => cases hb
      | .step _ .fst, hb => cases hb
      | .step _ .snd, hb => cases hb
      | .step _ .dia, hb => cases hb
      | .step _ .here, hb => cases hb
    unfold pullIdx
    rw [VarSymb.ext_path, VarSymb.ext_rt,
      show (VarSymb.step u s).path ++ p = u.path ++ s :: p by
        change (u.path ++ [s]) ++ p = _
        simp,
      Step.splitLvl_append hu hs p]
    simp only [if_neg hsd, VarSymb.rt, ← eq_root_ext]
    simp

theorem coh_pullS [ModalSys.NoArrowWit] (hF : ModalSys.Four = true)
    {σ : Signature} {Γ : Ctx} {l : List Entry}
    {z x : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : Γ.ref x = some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems l)))))
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    Subst.Coh (pullIdx l z x) ((ctxOfE l).diaIn z) (pullS (σ := σ) (Δ := Γ.diaIn x) l z x) :=
  Subst.coh_of (ok_pullS hF hz hx hk) (cohTy_pullS hF hz hx hk)
    (hopenT := (fun y X _ _ h _ => absurd (Ctx.diaIn_at h).1 (by rw [hk]; decide)))
    (hopenToT := (fun y X _ _ h _ => absurd (Ctx.diaIn_at h).1 (by rw [hk]; decide)))

/-! ## Pulling the `□` view back to a `□` view tuple's root -/

/-- ⭐**The pull-back of the `□` view** to the `□` view of a root `r` whose value is the `□` view
    tuple: the `k`-th item `↦` the `k`-th component of `r`'s contents. -/
def pullBoxS {σ : Signature} {Δ : Ctx} (l : List Entry) (r : VarSymb) : Subst σ Δ where
  ty v := if (boxItems l).any (·.1 == v) then
    .ren (r.inner.ext (itemPath ((boxItems l).findIdx (·.1 == v))))
  else .hide

/-- Where the `□` pull-back sends annotation indices. -/
def pullBoxIdx (l : List Entry) (r : VarSymb) (y : VarSymb) : VarSymb :=
  match Step.splitLvl y.path with
  | some (pre, s, q) =>
      r.inner.ext
        (itemPath ((boxItems l).findIdx (·.1 == ((VarSymb.root y.rt).ext pre).step s)) ++ q)
  | none => y

theorem pullBoxS_item {σ : Signature} {Δ : Ctx} {l : List Entry} {r v : VarSymb}
    (hany : (boxItems l).any (·.1 == v) = true) :
    pullBoxS (σ := σ) (Δ := Δ) l r v =
      .ren (r.inner.ext (itemPath ((boxItems l).findIdx (·.1 == v)))) :=
  if_pos hany

/-- `ok_pullBoxS`'s item clause, with or without arrow witnesses. -/
theorem okTy_pullBoxS (hF : ModalSys.Four = true)
    {σ : Signature} {Γ : Ctx} {l : List Entry}
    {r : VarSymb} (hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l)))) :
    ∀ v T, v.lastProj = false → (ctxOfE l).boxIn v = some T →
      ((pullBoxS (σ := σ) (Δ := Γ.boxIn) l r) v).OkRef T := by
  intro v T _ hb
  have hm := mem_boxItems hb
  have hany : (boxItems l).any (·.1 == v) = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
  rw [pullBoxS_item hany]
  have hlt := findIdx_lt_boxItems hm
  have hT : ((boxItems l)[(boxItems l).findIdx (·.1 == v)]'hlt).2 = T := by
    have e := boxItems_spec hF l _ (List.getElem_mem hlt)
    rw [getElem_findIdx_boxItems hm, hb] at e
    exact (Option.some.inj e).symm
  change Γ.boxIn.ref (r.inner.ext (itemPath _)) = some T
  rw [Ctx.ref_ext_ppath _ _ _ (itemPath_ppath _), Ctx.ref_inner hr]
  change (itemsTy (boxItems l)).walk (itemPath _) = some T
  rw [itemsTy_walk _ _ hlt, hT]

theorem ok_pullBoxS [ModalSys.NoArrowWit] (hF : ModalSys.Four = true)
    {σ : Signature} {Γ : Ctx} {l : List Entry}
    {r : VarSymb} (hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l)))) :
    Subst.Ok (ctxOfE l).boxIn (pullBoxS (σ := σ) (Δ := Γ.boxIn) l r) :=
  ⟨okTy_pullBoxS hF hr, by wit_triv⟩

/-- `coh_pullBoxS`'s item clause, with or without arrow witnesses. -/
theorem cohTy_pullBoxS (_hF : ModalSys.Four = true)
    {σ : Signature} {Γ : Ctx} {l : List Entry}
    {r : VarSymb} (_hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l)))) :
    ∀ v T, v.lastProj = false → (ctxOfE l).boxIn v = some T → ∀ p, Step.UpFree p →
      ((pullBoxS (σ := σ) (Δ := Γ.boxIn) l r) v).idxAlong p = pullBoxIdx l r (v.ext p) := by
  intro v T _ hb p _
  have hm := mem_boxItems hb
  have hany : (boxItems l).any (·.1 == v) = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
  rw [pullBoxS_item hany]
  change (r.inner.ext _).ext p = _
  rw [ext_ext]
  obtain ⟨u, s, rfl, hs, hu⟩ : ∃ u s, v = .step u s ∧ s.isProj = false ∧ PPath u.path := by
    match v, hb with
    | .step u .keep, hb => exact ⟨u, .keep, rfl, rfl, (reach_ppathC inferInstance (Ctx.boxIn_keep
        hb).2.1).1⟩
    | .step u .box, hb => exact ⟨u, .box, rfl, rfl, (reach_ppathC inferInstance (Ctx.boxIn_box
        hb).2).1⟩
    | .root _, hb => cases hb
    | .step _ .fst, hb => cases hb
    | .step _ .snd, hb => cases hb
    | .step _ .dia, hb => cases hb
    | .step _ .here, hb => cases hb
  unfold pullBoxIdx
  rw [VarSymb.ext_path, VarSymb.ext_rt,
    show (VarSymb.step u s).path ++ p = u.path ++ s :: p by
      change (u.path ++ [s]) ++ p = _
      simp,
    Step.splitLvl_append hu hs p]
  simp only [VarSymb.rt, ← eq_root_ext]

theorem coh_pullBoxS [ModalSys.NoArrowWit] (hF : ModalSys.Four = true)
    {σ : Signature} {Γ : Ctx} {l : List Entry}
    {r : VarSymb} (hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l)))) :
    Subst.Coh (pullBoxIdx l r) (ctxOfE l).boxIn (pullBoxS (σ := σ) (Δ := Γ.boxIn) l r) :=
  Subst.coh_of (ok_pullBoxS hF hr) (cohTy_pullBoxS hF hr)

/-! ## Pulling a view back to a lifted possible address and the `□` view tuple (D-H3) -/

/-- ⭐**The pull-back of `z`'s view** to the view of a root `x` lifted to `η(z)`, the items of the
    `□` view read from a root `r` lifted to the `□` view tuple: `z.dia ↦ x.dia`, the `k`-th item
    `↦` the `k`-th component of `r`'s contents. -/
def pullD {σ : Signature} {Δ : Ctx} (l : List Entry) (z x r : VarSymb) : Subst σ Δ where
  ty v := if v = .step z .dia then .ren (.step x .dia)
  else if (boxItems l).any (·.1 == v) then
    .ren (r.inner.ext (itemPath ((boxItems l).findIdx (·.1 == v))))
  else .hide

/-- Where the pull-back sends annotation indices. -/
def pullDIdx (l : List Entry) (z x r : VarSymb) (y : VarSymb) : VarSymb :=
  match Step.splitLvl y.path with
  | some (pre, s, q) =>
      if s = .dia then
        (if (VarSymb.root y.rt).ext pre = z then x.ext (.dia :: q) else y)
      else r.inner.ext
        (itemPath ((boxItems l).findIdx (·.1 == ((VarSymb.root y.rt).ext pre).step s)) ++ q)
  | none => y

theorem pullD_dia {σ : Signature} {Δ : Ctx} (l : List Entry) (z x r : VarSymb) :
    pullD (σ := σ) (Δ := Δ) l z x r (.step z .dia) = .ren (.step x .dia) :=
  if_pos rfl

theorem pullD_item {σ : Signature} {Δ : Ctx} {l : List Entry} {z x r v : VarSymb}
    (hvz : v ≠ .step z .dia) (hany : (boxItems l).any (·.1 == v) = true) :
    pullD (σ := σ) (Δ := Δ) l z x r v =
      .ren (r.inner.ext (itemPath ((boxItems l).findIdx (·.1 == v)))) :=
  (if_neg hvz).trans (if_pos hany)

/-- The declared addresses of a `◇` view other than its content are the `□` view's. -/
theorem diaIn_boxIn_of_ne' {Γ : Ctx} {z v : VarSymb} {T : VarType} (hv : Γ.diaIn z v = some T)
    (hvz : v ≠ .step z .dia) (hk : ModalSys.keepOpt = false := by keepopt_off) :
    Γ.boxIn v = some T := by
  match v, hv with
  | .step u .dia, hv =>
      exact absurd (congrArg (VarSymb.step · Step.dia) (Ctx.diaIn_dia hv).2.1) hvz
  | .step u .at, hv =>
      have := (Ctx.diaIn_at hv).1
      rw [hk] at this
      cases this
  | .root _, hv => exact hv
  | .step _ .fst, hv => exact hv
  | .step _ .snd, hv => exact hv
  | .step _ .box, hv => exact hv
  | .step _ .keep, hv => exact hv
  | .step _ .here, hv => exact hv

/-- `ok_pullD`'s item clause, with or without arrow witnesses. -/
theorem okTy_pullD (hF : ModalSys.Four = true)
    {σ : Signature} {Γ : Ctx} {l : List Entry}
    {z x r : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : Γ.ref x = some (.VTypeDia Z))
    (hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l))))
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    ∀ v T, v.lastProj = false → ((ctxOfE l).diaIn z) v = some T →
      ((pullD (σ := σ) (Δ := Γ.diaIn x) l z x r) v).OkRef T := by
  intro v T _ hv
  by_cases hvz : v = .step z .dia
  · subst hvz
    have hZ : T = Z := by
      obtain ⟨-, -, hv⟩ := Ctx.diaIn_dia hv
      rw [hz] at hv
      cases hv
      rfl
    subst hZ
    rw [pullD_dia]
    exact Ctx.ref_diaIn_of hx
  · have hb := diaIn_boxIn_of_ne' hv hvz
    have hm := mem_boxItems hb
    have hany : (boxItems l).any (·.1 == v) = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
    rw [pullD_item hvz hany]
    have hlt := findIdx_lt_boxItems hm
    have hT : ((boxItems l)[(boxItems l).findIdx (·.1 == v)]'hlt).2 = T := by
      have e := boxItems_spec hF l _ (List.getElem_mem hlt)
      rw [getElem_findIdx_boxItems hm, hb] at e
      exact (Option.some.inj e).symm
    change (Γ.diaIn x).ref (r.inner.ext (itemPath _)) = some T
    rw [Ctx.ref_ext_ppath _ _ _ (itemPath_ppath _),
      (Ctx.le_boxIn_diaIn Γ x).ref (Ctx.ref_inner hr)]
    change (itemsTy (boxItems l)).walk (itemPath _) = some T
    rw [itemsTy_walk _ _ hlt, hT]

theorem ok_pullD [ModalSys.NoArrowWit] (hF : ModalSys.Four = true)
    {σ : Signature} {Γ : Ctx} {l : List Entry}
    {z x r : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : Γ.ref x = some (.VTypeDia Z))
    (hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l))))
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    Subst.Ok ((ctxOfE l).diaIn z) (pullD (σ := σ) (Δ := Γ.diaIn x) l z x r) :=
  ⟨okTy_pullD hF hz hx hr hk, by wit_triv⟩

/-- `coh_pullD`'s item clause, with or without arrow witnesses. -/
theorem cohTy_pullD (_hF : ModalSys.Four = true)
    {σ : Signature} {Γ : Ctx} {l : List Entry}
    {z x r : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (_hx : Γ.ref x = some (.VTypeDia Z))
    (_hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l))))
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    ∀ v T, v.lastProj = false → ((ctxOfE l).diaIn z) v = some T → ∀ p, Step.UpFree p →
      ((pullD (σ := σ) (Δ := Γ.diaIn x) l z x r) v).idxAlong p =
        pullDIdx l z x r (v.ext p) := by
  intro v T _ hv p _
  by_cases hvz : v = .step z .dia
  · subst hvz
    rw [pullD_dia]
    change (VarSymb.step x .dia).ext p = pullDIdx l z x r ((VarSymb.step z .dia).ext p)
    have hzp := (reach_ppathC inferInstance hz).1
    unfold pullDIdx
    rw [VarSymb.ext_path, VarSymb.ext_rt,
      show (VarSymb.step z .dia).path ++ p = z.path ++ .dia :: p by
        change (z.path ++ [.dia]) ++ p = _
        simp,
      Step.splitLvl_append hzp rfl p]
    simp only [VarSymb.rt, ← eq_root_ext, if_true]
    rfl
  · have hb := diaIn_boxIn_of_ne' hv hvz
    have hm := mem_boxItems hb
    have hany : (boxItems l).any (·.1 == v) = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
    rw [pullD_item hvz hany]
    change (r.inner.ext _).ext p = _
    rw [ext_ext]
    obtain ⟨u, s, rfl, hs, hsd, hu⟩ : ∃ u s, v = .step u s ∧ s.isProj = false ∧ s ≠ .dia ∧
        PPath u.path := by
      match v, hb with
      | .step u .keep, hb =>
          exact ⟨u, .keep, rfl, rfl, by decide, (reach_ppathC inferInstance (Ctx.boxIn_keep
              hb).2.1).1⟩
      | .step u .box, hb =>
          exact ⟨u, .box, rfl, rfl, by decide, (reach_ppathC inferInstance (Ctx.boxIn_box hb).2).1⟩
      | .root _, hb => cases hb
      | .step _ .fst, hb => cases hb
      | .step _ .snd, hb => cases hb
      | .step _ .dia, hb => cases hb
      | .step _ .here, hb => cases hb
    unfold pullDIdx
    rw [VarSymb.ext_path, VarSymb.ext_rt,
      show (VarSymb.step u s).path ++ p = u.path ++ s :: p by
        change (u.path ++ [s]) ++ p = _
        simp,
      Step.splitLvl_append hu hs p]
    simp only [if_neg hsd, VarSymb.rt, ← eq_root_ext]

theorem coh_pullD [ModalSys.NoArrowWit] (hF : ModalSys.Four = true)
    {σ : Signature} {Γ : Ctx} {l : List Entry}
    {z x r : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : Γ.ref x = some (.VTypeDia Z))
    (hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l))))
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    Subst.Coh (pullDIdx l z x r) ((ctxOfE l).diaIn z)
      (pullD (σ := σ) (Δ := Γ.diaIn x) l z x r) :=
  Subst.coh_of (ok_pullD hF hz hx hr hk) (cohTy_pullD hF hz hx hr hk)
    (hopenT := (fun y X _ _ h _ => absurd (Ctx.diaIn_at h).1 (by rw [hk]; decide)))
    (hopenToT := (fun y X _ _ h _ => absurd (Ctx.diaIn_at h).1 (by rw [hk]; decide)))

namespace GArrow

/-- ⭐**The view tuple** of a possible address `z` of a world language: under `◇_z`, its content
    beside the language's kept items — the generic possible object of `z`'s view. -/
def viewTuple (hF : ModalSys.Four = true) {σ : Signature} (l : List Entry) (z : VarSymb)
    (Z : VarType) (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hk : ModalSys.keepOpt = false := by keepopt_off) : LTerm σ :=
  ⟨l, .VTypeDia (.VTypeProd Z (itemsTy (boxItems l))), _,
    .diatm z ⟨Z, hz⟩ (.pair (Term.eta (.step z .dia) Z (Ctx.ref_diaIn_of hz hk))
      (Term.mono (Ctx.le_boxIn_diaIn _ z) (itemsTm (boxItems l) (boxItems_ref hF l)).2))⟩

/-- ⭐**The `□` view tuple** of a world language: the tuple of its `□` view's items, under `□` —
    the generic necessary object of the `□` view. -/
def boxTuple (hF : ModalSys.Four = true) {σ : Signature} (l : List Entry) : LTerm σ :=
  ⟨l, .VTypeBox (itemsTy (boxItems l)), _, .boxtm (itemsTm (boxItems l) (boxItems_ref hF l)).2⟩

/-- The η-expansion of a possible address of a world language, as a lifted term. -/
def etaTerm {σ : Signature} (l : List Entry) (z : VarSymb) (Z : VarType)
    (hz : (ctxOfE l).ref z = some (.VTypeDia Z)) : LTerm σ :=
  ⟨l, .VTypeDia Z, _, Term.eta z (.VTypeDia Z) hz⟩

/-- The η-expansion of a necessary address of a world language, as a lifted term. -/
def etaBox {σ : Signature} (l : List Entry) (z : VarSymb) (A : VarType)
    (hz : (ctxOfE l).ref z = some (.VTypeBox A)) : LTerm σ :=
  ⟨l, .VTypeBox A, _, Term.eta z (.VTypeBox A) hz⟩

/-- ⭐**The terms strong 4 lifts: generators** (`docs/v12-modal-extensions.md` §3 4, D-H3) — the
    `□` view tuple, and the η-expansion of a possible address; and, only when the `□`-lift is off
    (the parent then cannot name the child's necessary data), view tuples (D-H1).  Under 5 also
    the η-expansion of a necessary address: there every object is named once, by its origin, so
    addresses are lifted one by one and terms not at all (docs §3 5, names by origin (N1)).
    With `keepOpt` off; `LiftAdm` adds the view tuples under `keepOpt`. -/
def LiftAdm0 (hF : ModalSys.Four = true) {σ : Signature} (e : LTerm σ) : Prop :=
  e = boxTuple hF e.1 ∨ (∃ z Z hz, e = etaTerm e.1 z Z hz) ∨
    (ModalSys.FourStrong = false ∧ ∃ z Z hz hk, e = viewTuple hF e.1 z Z hz hk) ∨
    (ModalSys.Five = true ∧ ∃ z A hz, e = etaBox e.1 z A hz)

/-- ⭐**The view tuple under T and 4 with `Opt`** (docs §12.58, A2): its content is the identity
    content of the kept object, `z.content = z.keep.at` (`viewTuple` is the `keepOpt`-off form,
    with `z.dia`). -/
def viewTupleK (hF : ModalSys.Four = true) {σ : Signature} (l : List Entry) (z : VarSymb)
    (Z : VarType) (hz : (ctxOfE l).ref z = some (.VTypeDia Z)) : LTerm σ :=
  ⟨l, .VTypeDia (.VTypeProd Z (itemsTy (boxItems l))), _,
    .diatm z ⟨Z, hz⟩ (.pair (Term.eta z.content Z (Ctx.ref_diaIn_content hz))
      (Term.mono (Ctx.le_boxIn_diaIn _ z) (itemsTm (boxItems l) (boxItems_ref hF l)).2))⟩

/-- ⭐**The terms strong 4 lifts**: `LiftAdm0`'s, and under `keepOpt`, when the `□`-lift is off,
    the view tuples `viewTupleK` (docs §12.58, A2). -/
def LiftAdm (hF : ModalSys.Four = true) {σ : Signature} (e : LTerm σ) : Prop :=
  LiftAdm0 hF e ∨ (ModalSys.FourStrong = false ∧ ModalSys.keepOpt = true ∧
    ∃ z Z hz, e = viewTupleK hF e.1 z Z hz)

/-- With `keepOpt` off, an admissible lift is one of `LiftAdm0`'s. -/
theorem LiftAdm.old {hF : ModalSys.Four = true} {σ : Signature} {e : LTerm σ}
    (hk : ModalSys.keepOpt = false) (h : LiftAdm hF e) : LiftAdm0 hF e :=
  h.resolve_right fun ⟨_, hk', _⟩ => by rw [hk] at hk'; cases hk'

theorem liftAdm_boxTuple (hF : ModalSys.Four = true) {σ : Signature} (l : List Entry) :
    LiftAdm hF (boxTuple (σ := σ) hF l) :=
  .inl (.inl rfl)

theorem liftAdm_etaTerm (hF : ModalSys.Four = true) {σ : Signature} (l : List Entry)
    (z : VarSymb) (Z : VarType) (hz : (ctxOfE l).ref z = some (.VTypeDia Z)) :
    LiftAdm hF (etaTerm (σ := σ) l z Z hz) :=
  .inl (.inr (.inl ⟨z, Z, hz, rfl⟩))

theorem liftAdm_viewTuple (hF : ModalSys.Four = true) {σ : Signature}
    (hS : ModalSys.FourStrong = false) (l : List Entry) (z : VarSymb) (Z : VarType)
    (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    LiftAdm hF (viewTuple (σ := σ) hF l z Z hz hk) :=
  .inl (.inr (.inr (.inl ⟨hS, z, Z, hz, hk, rfl⟩)))

theorem liftAdm_etaBox (hF : ModalSys.Four = true) {σ : Signature}
    (hV : ModalSys.Five = true) (l : List Entry) (z : VarSymb) (A : VarType)
    (hz : (ctxOfE l).ref z = some (.VTypeBox A)) :
    LiftAdm hF (etaBox (σ := σ) l z A hz) :=
  .inl (.inr (.inr (.inr ⟨hV, z, A, hz, rfl⟩)))

theorem liftAdm_viewTupleK (hF : ModalSys.Four = true) {σ : Signature}
    (hS : ModalSys.FourStrong = false) (hk : ModalSys.keepOpt = true) (l : List Entry)
    (z : VarSymb) (Z : VarType) (hz : (ctxOfE l).ref z = some (.VTypeDia Z)) :
    LiftAdm hF (viewTupleK (σ := σ) hF l z Z hz) :=
  .inr ⟨hS, hk, z, Z, hz, rfl⟩

end GArrow

end V12M
