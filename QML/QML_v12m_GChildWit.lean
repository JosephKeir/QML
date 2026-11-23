import QML.QML_v12m_GChild
import QML.QML_v12m_GEdgeWit

/-!
# QML v12m — the growing tree: a child's birth with witnesses

With arrow witnesses in force a `□`-child is born with the witness block: one witness root per
possible address of the parent (`childE`, `birthWit`).  The child's map gets its witness
component (`eSW` with `fw := birthWit`), and pulling back sends each witness root to the
parent's possible address it stands for — so the existence lemma stands with `◇⁰` (docs §12.57,
"step 3 on paper", (B)).

* ⭐`birthWit_surj`: every entry of the witness block is a possible address's (with
  `VarType.diaPaths_nodup`).
* ⭐`gchildArrowW`, `gpullSW` (the pull-back with its witness component, `pullWit`),
  `gpullIdxW`; `ok_gpullSW`, `coh_gpullSW`; ⭐`subst_gpull_childW`.
* ⭐`gchild_consistentW`: the existence lemma for a `□`-child, for any flags.
-/

namespace V12M

variable [ModalSys]

/-! ## The witness block is onto the possible addresses -/

omit [ModalSys] in
theorem nodup_map_cons_fst {s : Step} {L : List (List Step × VarType)}
    (h : (L.map Prod.fst).Nodup) : ((L.map fun q => (s :: q.1, q.2)).map Prod.fst).Nodup := by
  have e : (L.map fun q => (s :: q.1, q.2)).map Prod.fst = (L.map Prod.fst).map (List.cons s) := by
    simp [List.map_map, Function.comp_def]
  rw [e]
  exact h.map List.cons_injective

/-- The possible components' paths are distinct. -/
theorem VarType.diaPaths_nodup : ∀ A : VarType, (A.diaPaths.map Prod.fst).Nodup
  | .VTypeProd A B => by
      simp only [VarType.diaPaths, List.map_append]
      refine List.nodup_append.mpr ⟨nodup_map_cons_fst (VarType.diaPaths_nodup A),
        nodup_map_cons_fst (VarType.diaPaths_nodup B), ?_⟩
      intro a ha b hb e
      simp only [List.map_map, List.mem_map, Function.comp] at ha hb
      obtain ⟨_, -, rfl⟩ := ha
      obtain ⟨_, -, rfl⟩ := hb
      cases e
  | .VTypeBox A => by
      unfold VarType.diaPaths
      split_ifs
      · exact nodup_map_cons_fst (VarType.diaPaths_nodup A)
      · exact List.nodup_nil
  | .VTypeDia _ => List.nodup_singleton _
  | .Var => List.nodup_nil
  | .VTypeOne => List.nodup_nil

theorem VarType.diaIdx_of_getElem {A : VarType} {j : ℕ} {p : List Step} {Y : VarType}
    (h : A.diaPaths[j]? = some (p, Y)) : A.diaIdx p = j := by
  have hj : j < A.diaPaths.length := (List.getElem?_eq_some_iff.mp h).1
  have hm : (A.diaPaths.map Prod.fst)[j]? = some p := by
    rw [List.getElem?_map, h]
    rfl
  have hj' : j < (A.diaPaths.map Prod.fst).length := by simpa using hj
  have e : (A.diaPaths.map Prod.fst)[j] = p :=
    Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans hm)
  unfold VarType.diaIdx
  rw [← e]
  exact List.Nodup.idxOf_getElem (VarType.diaPaths_nodup A) j hj'

omit [ModalSys] in
/-- An index into a flattened list is an index into one of its parts. -/
theorem List.getElem?_flatten_parts {α β : Type} (f : α → List β) :
    ∀ (L : List α) {i : ℕ} {b : β}, (L.map f).flatten[i]? = some b →
      ∃ r a j, L[r]? = some a ∧ (f a)[j]? = some b ∧
        i = ((L.take r).map fun x => (f x).length).sum + j
  | [], _, _, h => by simp at h
  | a :: L, i, b, h => by
      rw [List.map_cons, List.flatten_cons] at h
      by_cases hi : i < (f a).length
      · rw [List.getElem?_append_left hi] at h
        exact ⟨0, a, i, rfl, h, by simp⟩
      · rw [List.getElem?_append_right (by omega)] at h
        obtain ⟨r, a', j, h₁, h₂, h₃⟩ := List.getElem?_flatten_parts f L h
        refine ⟨r + 1, a', j, h₁, h₂, ?_⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

namespace GArrow

open BArrow

/-- ⭐**Every witness root of the block stands for a possible address of the parent.** -/
theorem birthWit_surj {l : List Entry} {i : ℕ} {Y : VarType}
    (h : (witsOf l).reverse[i]? = some (.wit Y)) :
    ∃ y, (ctxOfE l).ref y = some (.VTypeDia Y) ∧ birthWit l y = l.length + i := by
  rw [witsOf_reverse] at h
  obtain ⟨r, e, j, hr, hj, rfl⟩ := List.getElem?_flatten_parts Entry.witsO l.reverse h
  cases e with
  | wit _ => simp [Entry.witsO] at hj
  | decl A =>
      have hw : ModalSys.arrowWit = true := (Entry.witsO_wit hj).1
      rw [Entry.witsO, if_pos hw, List.getElem?_map] at hj
      cases hq : A.diaPaths[j]? with
      | none => rw [hq] at hj; cases hj
      | some q =>
          obtain ⟨p, Y'⟩ := q
          rw [hq] at hj
          cases hj
          have hmem := List.mem_of_getElem? hq
          obtain ⟨hp, hwalk⟩ := (A.mem_diaPaths).mp hmem
          refine ⟨(VarSymb.root (.free r)).ext p, ?_, ?_⟩
          · rw [Ctx.ref_ext_ppath _ p _ hp]
            change ((ctxOfE l) (.root (.free r))).bind _ = _
            rw [ctxOfE_root_of hr]
            exact hwalk
          · rw [birthWit_eq (VarSymb.ext_rt _ _) hr, VarSymb.ext_path]
            change l.length + (blockOff l r + A.diaIdx ([] ++ p)) = _
            rw [List.nil_append, VarType.diaIdx_of_getElem hq]
            rfl

/-! ## The child's map with witnesses -/

variable {σ : Signature}

theorem arrowWit_of_boxIn_wit {Γ : Ctx} {y : VarSymb} {X : VarType} (h : Γ.boxIn.wit y = some X) :
    ModalSys.arrowWit = true := by
  obtain ⟨hO, hk, -⟩ := Ctx.boxIn_wit.mp h
  exact ModalSys.arrowWit_iff.mpr ⟨hO, hk⟩

theorem boxIn_wit_of_dia (hw : ModalSys.arrowWit = true) {Γ : Ctx} {y : VarSymb} {Y : VarType}
    (h : Γ.ref y = some (.VTypeDia Y)) : Γ.boxIn.wit y = some Y := by
  obtain ⟨hO, hk⟩ := ModalSys.arrowWit_iff.mp hw
  exact Ctx.boxIn_wit.mpr ⟨hO, hk, h⟩

/-- ⭐The birth witness map fits the child. -/
theorem witOkE_birth (l : List Entry) (X : VarType) :
    WitOkE (ctxOfE l) (ctxOfE (childE l none X)) (birthWit l) := fun _ _ hy =>
  birthWit_wit (arrowWit_of_boxIn_wit hy) (Ctx.boxIn_wit.mp hy).2.2 X

/-- A witness of a `□`-child is the witness root of a possible address of the parent. -/
theorem childWit_cases {l : List Entry} {X : VarType} {w : VarSymb} {Y : VarType}
    (h : (ctxOfE (childE l none X)).wit w = some Y) :
    ModalSys.arrowWit = true ∧ ∃ y, (ctxOfE l).ref y = some (.VTypeDia Y) ∧
      w = .root (.free (birthWit l y)) := by
  obtain ⟨n, rfl⟩ := Ctx.Flat.wit (Γ := ctxOfE (childE l none X)) _ _ h
  by_cases hn : n < l.length
  · rw [childE_wit_lt l none X hn] at h
    cases h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    obtain ⟨hw, hb⟩ := (childE_wit l X i Y).mp h
    obtain ⟨y, hy, he⟩ := birthWit_surj hb
    exact ⟨hw, y, hy, by rw [he]⟩

/-- ⭐The child's map with its witness component, applied to a formula of the `□` view. -/
noncomputable abbrev gchildArrowW (hF : ModalSys.Four = true) (l : List Entry) (X : VarType)
    (χ : WFF σ (ctxOfE l).boxIn 0) : WFF σ (ctxOfE (childE l none X)) 0 :=
  WFF.subst (eIdxW (ofRen (gchildMap l none)) (birthWit l))
    (eSW σ (ctxOfE (childE l none X)) (ofRen (gchildMap l none)) (birthWit l))
    (ok_eSW (entOk_ofRen (itemOk_gchild hF l (kContent_none _ X))) (witOkE_birth l X))
    (coh_eSW (entOk_ofRen (itemOk_gchild hF l (kContent_none _ X))) (witOkE_birth l X))
    Ctx.NoSlots.slots Ctx.NoSlots.slots χ

/-! ## Pulling back, with witnesses -/

open Classical in
/-- A child's witness root back to the parent's possible address it stands for. -/
noncomputable def pullWit (l : List Entry) (w : VarSymb) : WitE σ (ctxOfE l).boxIn :=
  if h : ∃ y, (∃ Y, (ctxOfE l).ref y = some (.VTypeDia Y)) ∧ w = .root (.free (birthWit l y))
  then .ren h.choose else .hide

theorem pullWit_eq (hw : ModalSys.arrowWit = true) {l : List Entry} {y : VarSymb} {Y : VarType}
    (hy : (ctxOfE l).ref y = some (.VTypeDia Y)) :
    pullWit (σ := σ) l (.root (.free (birthWit l y))) = .ren y := by
  have h : ∃ y', (∃ Y', (ctxOfE l).ref y' = some (.VTypeDia Y')) ∧
      (VarSymb.root (.free (birthWit l y))) = .root (.free (birthWit l y')) := ⟨y, ⟨Y, hy⟩, rfl⟩
  unfold pullWit
  rw [dif_pos h]
  obtain ⟨⟨Y', hY'⟩, he⟩ := h.choose_spec
  have e : birthWit l h.choose = birthWit l y := (Root.free.inj (VarSymb.root.inj he)).symm
  rw [birthWit_inj hw hY' hy e]

open Classical in
/-- Where pulling back sends annotation indices: below a witness root, the possible address's;
    elsewhere as `gpullIdx`. -/
noncomputable def gpullIdxW (l : List Entry) (X : VarType) (a : VarSymb) : VarSymb :=
  if h : ∃ y, (∃ Y, (ctxOfE l).ref y = some (.VTypeDia Y)) ∧ a.rt = .free (birthWit l y)
  then h.choose.ext a.path else gpullIdx l none X a

theorem gpullIdxW_wit (hw : ModalSys.arrowWit = true) {l : List Entry} (X : VarType)
    {y : VarSymb} {Y : VarType} (hy : (ctxOfE l).ref y = some (.VTypeDia Y)) (p : List Step) :
    gpullIdxW l X ((VarSymb.root (.free (birthWit l y))).ext p) = y.ext p := by
  have h : ∃ y', (∃ Y', (ctxOfE l).ref y' = some (.VTypeDia Y')) ∧
      ((VarSymb.root (.free (birthWit l y))).ext p).rt = .free (birthWit l y') :=
    ⟨y, ⟨Y, hy⟩, VarSymb.ext_rt _ _⟩
  unfold gpullIdxW
  rw [dif_pos h]
  obtain ⟨⟨Y', hY'⟩, he⟩ := h.choose_spec
  have e : birthWit l h.choose = birthWit l y :=
    (Root.free.inj ((VarSymb.ext_rt _ _).symm.trans he)).symm
  rw [birthWit_inj hw hY' hy e, VarSymb.ext_path]
  rfl

theorem gpullIdxW_old {l : List Entry} (X : VarType) {r : ℕ} (hr : r < l.length) {a : VarSymb}
    (ha : a.rt = .free r) : gpullIdxW l X a = gpullIdx l none X a := by
  unfold gpullIdxW
  refine dif_neg ?_
  rintro ⟨y, ⟨Y, hy⟩, he⟩
  rw [ha] at he
  have := birthWit_ge hy
  rw [← Root.free.inj he] at this
  omega

/-- ⭐**The pull-back with its witness component**: each child root back to the corresponding
    root's items (`gpullS`), each witness root back to its possible address. -/
noncomputable def gpullSW (hF : ModalSys.Four = true) (σ : Signature) (l : List Entry)
    (X : VarType) : Subst σ (ctxOfE l).boxIn where
  ty := (gpullS hF σ l none X (kContent_none _ X)).ty
  wit := pullWit l

theorem gpullSW_at (hF : ModalSys.Four = true) (l : List Entry) (X : VarType) :
    ∀ v, (gpullSW hF σ l X).at v = (gpullS hF σ l none X (kContent_none _ X)).at v
  | .root _ => rfl
  | .step v s => by
      change (if s.isStruct then ((gpullSW hF σ l X).at v).proj s else _) =
        (if s.isStruct then ((gpullS hF σ l none X (kContent_none _ X)).at v).proj s else _)
      rw [gpullSW_at hF l X v]
      rfl

theorem ok_gpullSW (hF : ModalSys.Four = true) (l : List Entry) (X : VarType) :
    Subst.Ok (ctxOfE (childE l none X)) (gpullSW hF σ l X) := by
  refine ⟨fun v T _ hv => ?_, fun _ w Y hw' => ?_⟩
  · obtain ⟨r, rfl, -⟩ := ctxOfE_decl hv
    by_cases hr : r < l.length
    · rw [childE_root_lt l none X hr] at hv
      cases hv
      change ((gpullS hF σ l none X (kContent_none _ X)) (.root (.free r))).OkRef _
      by_cases hd : (ctxOfE l (.root (.free r))).isSome
      · rw [gpull_lt hF l none X _ hr hd]
        rfl
      · have hn := Option.not_isSome_iff_eq_none.mp hd
        rw [gpull_wit hF l none X _ hr hn, Ctx.rootTy_none hn]
        rfl
    · rw [childE_ge (Nat.le_of_not_lt hr) (Or.inl rfl)] at hv
      cases hv
  · obtain ⟨hw, y, hy, rfl⟩ := childWit_cases hw'
    change (pullWit l _).OkW Y
    rw [pullWit_eq hw hy]
    exact boxIn_wit_of_dia hw hy

theorem coh_gpullSW (hF : ModalSys.Four = true) (l : List Entry) (X : VarType) :
    Subst.Coh (gpullIdxW l X) (ctxOfE (childE l none X)) (gpullSW hF σ l X) := by
  refine Subst.coh_of (ok_gpullSW hF l X) ?_ ?_ ?_ ?_
    (hopenT := fun _ _ _ _ h _ => absurd (ctxOfE_decl h) (by rintro ⟨_, e, -⟩; cases e))
    (hopenToT := fun _ _ _ _ h _ => absurd (ctxOfE_decl h) (by rintro ⟨_, e, -⟩; cases e))
  · intro v T _ hv p _
    obtain ⟨r, rfl, -⟩ := ctxOfE_decl hv
    have e : ((VarSymb.root (.free r)).ext p).rt = .free r := VarSymb.ext_rt _ _
    by_cases hr : r < l.length
    · rw [gpullIdxW_old X hr e]
      change ((gpullS hF σ l none X (kContent_none _ X)) (.root (.free r))).idxAlong p = _
      by_cases hd : (ctxOfE l (.root (.free r))).isSome
      · rw [gpull_lt hF l none X _ hr hd]
        change (gtupAnnB (.root (.free r)) ((ctxOfE l).rootTy r) ModalSys.keepOnly).idxAt p =
          gpullIdx l none X _
        rw [gpullIdx, e]
        simp only [if_pos hr]
        rw [VarSymb.ext_path]
        rfl
      · have hn := Option.not_isSome_iff_eq_none.mp hd
        rw [gpull_wit hF l none X _ hr hn]
        change Ann.one.idxAt p = gpullIdx l none X _
        rw [gpullIdx, e]
        simp only [if_pos hr]
        rw [VarSymb.ext_path, Ctx.rootTy_none hn]
        rfl
    · rw [childE_ge (Nat.le_of_not_lt hr) (Or.inl rfl)] at hv
      cases hv
  · intro _ w Y hw' p _ _
    obtain ⟨hw, y, hy, rfl⟩ := childWit_cases hw'
    change (pullWit l _).idxAlong p = _
    rw [pullWit_eq hw hy, gpullIdxW_wit hw X hy p]
    rfl
  · intro _ w Y z _ hyd _
    exact absurd (ctxOfE_decl hyd) (by rintro ⟨_, e, -⟩; cases e)
  · intro _ w Y z _ hyd _ _
    exact absurd (ctxOfE_decl hyd) (by rintro ⟨_, e, -⟩; cases e)

/-- ⭐The child's map followed by pulling back is the identity, up to η — witnesses included. -/
theorem sim_gchild_pullW (hF : ModalSys.Four = true) (l : List Entry) (X : VarType) :
    Subst.Sim (ctxOfE l).boxIn (Subst.idS σ (ctxOfE l).boxIn)
      ((eSW σ (ctxOfE (childE l none X)) (ofRen (gchildMap l none)) (birthWit l)).comp
        (gpullSW hF σ l X) (ok_gpullSW hF l X) (coh_gpullSW hF l X)) := by
  refine Subst.sim_of ?_ fun _ y Y hy => ?_
  rotate_left
  · change WitE.Sim Y (.ren y) (pullWit l (.root (.free (birthWit l y))))
    rw [pullWit_eq (arrowWit_of_boxIn_wit hy) (Ctx.boxIn_wit.mp hy).2.2]
    exact .refl _
  · intro v T hl hv
    obtain ⟨u, s, rfl, hup, U, hU⟩ := boxIn_item hv
    have hs' : s.isStruct = false := hl
    change SubE.Sim T (.ren (.step u s))
      ((if s.isStruct then SubE.hide else .ren (gchildMap l none (.step u s))).comp _ _ _)
    rw [if_neg (by simp [hs'])]
    obtain ⟨r, hr, hlt, hR⟩ := ref_rtE hU
    have hd : (ctxOfE l (.root (.free r))).isSome := by
      rw [hr, Ctx.ref_nonproj _ rfl] at hR
      rw [hR]
      rfl
    have hmap : gchildMap l none (.step u s) =
        (VarSymb.root (.free r)).ext (gPath ((ctxOfE l).rootTy r) u.path s) :=
      gImg_item (ctxOfE l) id hr s
    rw [hmap]
    change SubE.Sim T _ ((gpullSW hF σ l X).at
      ((VarSymb.root (.free r)).ext (gPath ((ctxOfE l).rootTy r) u.path s)))
    rw [gpullSW_at]
    have hwalk : ((ctxOfE l).rootTy r).walk u.path = some U := by
      have e := Ctx.ref_ext_ppath (ctxOfE l) u.path (.root u.rt) hup
      rw [← VarSymb.eq_root_ext u, hU, hR] at e
      exact e.symm
    have hit : (ctxOfE l).boxIn.ref (.step u s) = some T := by
      rw [Ctx.ref_nonproj _ hl]
      exact hv
    rw [at_gPath_gtupB hF (Ctx.le_boxIn_kView _ none) (gpullS hF σ l none X (kContent_none _ X))
      ModalSys.keepOnly rfl hs' ((ctxOfE l).rootTy r) u.path (.root (.free r)) (.root (.free r))
      (Ctx.ref_root_rootTy hd) hup hwalk (gpull_lt hF l none X _ hlt hd) u
      (by rw [← hr]; exact VarSymb.eq_root_ext u) hit, Term.mono_eta]
    exact .ren_eta _ _

/-- ⭐Pulling back undoes the child's map, witnesses included. -/
theorem subst_gpull_childW (hF : ModalSys.Four = true) (l : List Entry) (X : VarType)
    (χ : WFF σ (ctxOfE l).boxIn 0) :
    WFF.subst (gpullIdxW l X) (gpullSW hF σ l X) (ok_gpullSW hF l X) (coh_gpullSW hF l X)
      Ctx.NoSlots.slots Ctx.NoSlots.slots (gchildArrowW hF l X χ) = χ :=
  (WFF.subst_comp _ _ (Subst.idS σ _) _ _ _ _ Subst.ok_idS Subst.coh_idS _ _ _
    (sim_gchild_pullW hF l X) χ).trans (WFF.subst_id _ _ _ χ)

/-! ## Creating a `□`-child -/

/-- ⭐**The existence lemma for a `□`-child, with witnesses**: if `◇φ` holds, the
    `□`-necessities sent along the child's map are consistent with the image of `φ`. -/
theorem gchild_consistentW (hF : ModalSys.Four = true) {l : List Entry}
    {M : Set (WFF σ (ctxOfE l) 0)} (hM : Theory.IsMCS M) (X : VarType)
    {φ : WFF σ (ctxOfE l).boxIn 0} (hφ : kDia none (kDecl_none _) φ ∈ M) :
    Theory.Consistent ({gchildArrowW hF l X φ} ∪
      {χ | ∃ ψ, kBox none (kDecl_none _) ψ ∈ M ∧ χ = gchildArrowW hF l X ψ}) := by
  have kd := kDecl_none (ctxOfE l)
  rintro ⟨L, hL, p⟩
  obtain ⟨ψ, hψ, hder⟩ := list_reduce (fun ψ => kBox none kd ψ ∈ M)
    (by simpa only [WFF.mono_refl] using kBox_top_mem hM (Ctx.Le.refl _) kd)
    (fun h₁ h₂ => by
      simpa only [WFF.mono_refl] using kBox_and_mem hM (Ctx.Le.refl _) kd
        (by rw [WFF.mono_refl]; exact h₁) (by rw [WFF.mono_refl]; exact h₂))
    (gchildArrowW hF l X) (fun _ _ => rfl) {gchildArrowW hF l X φ} L (fun δ hδ => hL δ hδ)
  obtain ⟨Δ, hΔ, ⟨q⟩⟩ := derives_of_derives hder p
  have q' : Proof σ (ctxOfE (childE l none X)) [gchildArrowW hF l X ψ, gchildArrowW hF l X φ]
      .bot :=
    Proof.ofSubset (fun x hx => by
      rcases hΔ x hx with hx | hx
      · rw [Set.mem_singleton_iff.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [Set.mem_singleton_iff.mp hx]; exact List.mem_cons_self) q
  have q'' := Proof.subst q' (gpullSW hF σ l X) (ok_gpullSW hF l X) (coh_gpullSW hF l X)
    Ctx.NoSlots.slots
  simp only [List.map_cons, List.map_nil, subst_gpull_childW] at q''
  exact hM.1 ⟨[kBox none kd ψ, kDia none kd φ], fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hψ
    · rw [List.mem_singleton.mp hx]; exact hφ, kBox_kDia_bot none kd ⟨q''⟩⟩

end GArrow

end V12M
