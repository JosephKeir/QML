import QML.QML_v12m_GLift

/-!
# QML v12m — the growing tree: creating a child

A child of a world `l` is made for a true `◇_k φ` (for a failing `□φ`, `◇¬φ`), with all of `l`'s
roots committed at once: the child's list is `childE l k X` (`QML_v12m_GEntry`): `l`'s entries
at their `gc` images (a witness root a placeholder `𝟙`), and for a child made for `◇_x` also `x`'s
content `X`; with arrow witnesses in force a `□`-child's witness block.  Its item map is the
fresh realisation of every root (`gchildMap`: `gImg`, or `gImgX` with `x.dia` to the content).

* ⭐`subst_gpull_child`: pulling back — each child root to the tuple of the corresponding root's
  items (`gtup`; a placeholder to `()`), the content to `x.dia` (`gpullS`) — undoes the child's
  map.
* ⭐`gchild_consistent`: the existence lemma.  The child's seed `{φ'} ∪ {ψ' : □_k ψ}` is
  consistent: a refutation pulls back into the view, and `□_k ψ, ◇_k φ` refute each other
  (`kBox_kDia_bot`).  B's `child_consistent` and `childX_consistent` together.
-/

namespace V12M

-- The network translates views into flat languages, which have no witnesses: `NoArrowWit` is a
-- scope assumption (no arrow witnesses: `Opt` off, or T and 4 with it; docs §12.55, §12.56)
set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace Ctx

instance {Γ : Ctx} [Γ.Presented] {k : Option VarSymb} : (Γ.kView k).Presented := by
  cases k <;> (unfold kView; infer_instance)

end Ctx

namespace GArrow

open BArrow

variable {σ : Signature}

/-! ## The child's roots -/

omit [ModalSys.NoArrowWit] in
/-- A parent's root is declared at the child at its `gc` type (a witness root's `𝟙`). -/
theorem childE_root_lt (l : List Entry) (k : Option VarSymb) (X : VarType) {r : ℕ}
    (h : r < l.length) :
    ctxOfE (childE l k X) (.root (.free r)) = some ((ctxOfE l).rootTy r).gc := by
  obtain ⟨e, he⟩ : ∃ e, l.reverse[r]? = some e :=
    ⟨_, List.getElem?_eq_getElem (by simpa using h)⟩
  rw [childE_lt l k X he]
  cases e with
  | decl A => rw [Ctx.rootTy_of (ctxOfE_root_of he)]; rfl
  | wit Y =>
      rw [Ctx.rootTy_none (by rw [ctxOfE_root, he])]
      rfl

/-- The witness's content type, for a child of kind `k`, and the kind one the network makes
    (`KindOk`). -/
structure KContent (Γ : Ctx) (k : Option VarSymb) (X : VarType) : Prop where
  decl : ∀ x, k = some x → Γ.ref x = some (.VTypeDia X)
  kind : KindOk k

instance {Γ : Ctx} {k : Option VarSymb} {X : VarType} :
    CoeFun (KContent Γ k X) (fun _ => ∀ x, k = some x → Γ.ref x = some (.VTypeDia X)) :=
  ⟨KContent.decl⟩

omit [ModalSys.NoArrowWit] in
theorem kContent_none (Γ : Ctx) (X : VarType) : KContent Γ none X :=
  ⟨fun _ h => (nomatch h), kindOk_none⟩

theorem kDecl_of_kContent {Γ : Ctx} {k : Option VarSymb} {X : VarType}
    (hk : KContent Γ k X) : KDecl Γ k := ⟨fun x e => ⟨X, hk x e⟩, hk.kind⟩

/-- The child's map: every root freshly realised, `x.dia` to the content. -/
def gchildMap (l : List Entry) : Option VarSymb → VarSymb → VarSymb
  | none => gImg (ctxOfE l) id
  | some x => gImgX (ctxOfE l) id x l.length

omit [ModalSys.NoArrowWit] in
theorem gImgOk_child (l : List Entry) (k : Option VarSymb) (X : VarType) :
    GImgOk (ctxOfE l) (ctxOfE (childE l k X)) id := fun r A hA => by
  change (ctxOfE (childE l k X)).ref (.root (.free r)) = _
  obtain ⟨r', e, hlt⟩ := ctxOfE_decl hA
  cases e
  rw [Ctx.ref_nonproj _ rfl, childE_root_lt l k X hlt, Ctx.rootTy_of hA]

omit [ModalSys.NoArrowWit] in
theorem itemOk_gchild (hF : ModalSys.Four = true) (l : List Entry) {k : Option VarSymb}
    {X : VarType} (hk : KContent (ctxOfE l) k X) :
    ItemOk ((ctxOfE l).kView k) (ctxOfE (childE l k X)) (gchildMap l k) := by
  cases k with
  | none => exact itemOk_gImg hF (gImgOk_child l none X)
  | some x =>
      exact itemOk_gImgX hF (gImgOk_child l (some x) X) (hk x rfl)
        (by rw [Ctx.ref_nonproj _ rfl]; exact childE_cx l x X) (hk.kind x rfl)

/-- ⭐The child's map, applied to a formula of the view. -/
noncomputable abbrev gchildArrow (hF : ModalSys.Four = true) (l : List Entry)
    {k : Option VarSymb} {X : VarType} (hk : KContent (ctxOfE l) k X)
    (χ : WFF σ ((ctxOfE l).kView k) 0) : WFF σ (ctxOfE (childE l k X)) 0 :=
  WFF.subst (eIdx (ofRen (gchildMap l k)))
    (eS σ (ctxOfE (childE l k X)) (ofRen (gchildMap l k)))
    (ok_eS_kView (entOk_ofRen (itemOk_gchild hF l hk)) hk.kind)
    (coh_eS_kView (entOk_ofRen (itemOk_gchild hF l hk)) hk.kind) Ctx.NoSlots.slots
    Ctx.NoSlots.slots χ

/-! ## Pulling back -/

/-- The pull-back's entry beyond the world's roots: the content, to `x.dia`. -/
def gpullCx (σ : Signature) (l : List Entry) : (k : Option VarSymb) → (X : VarType) →
    KContent (ctxOfE l) k X → ℕ → SubE σ ((ctxOfE l).kView k)
  | some x, X, hk, r =>
      if r = l.length then
        .tm (Term.eta (.step x .dia) X (Ctx.ref_diaIn_of (hk x rfl) (hk.kind x rfl)))
      else .hide
  | none, _, _, _ => .hide

/-- Each child root back to the tuple of the corresponding root's items (a placeholder to `()`),
    the content to `x.dia`. -/
def gpullS (hF : ModalSys.Four = true) (σ : Signature) (l : List Entry) (k : Option VarSymb)
    (X : VarType) (hk : KContent (ctxOfE l) k X) : Subst σ ((ctxOfE l).kView k) where
  ty v := match v with
    | .root (.free r) =>
        if r < l.length then
          if h : (ctxOfE l (.root (.free r))).isSome then
            .tm (Term.mono (Ctx.le_boxIn_kView _ k)
              (gtup hF (.root (.free r)) ((ctxOfE l).rootTy r) (Ctx.ref_root_rootTy h)))
          else .tm .unit
        else gpullCx σ l k X hk r
    | _ => .hide

/-- Where pulling back sends annotation indices: along the entries' annotations. -/
def gpullIdx (l : List Entry) (k : Option VarSymb) (X : VarType) (a : VarSymb) : VarSymb :=
  match a.rt with
  | .free r =>
      if r < l.length then
        (gtupAnnB (.root (.free r)) ((ctxOfE l).rootTy r) ModalSys.keepOnly).idxAt a.path
      else
        match k with
        | some x => if r = l.length then (Ann.eta (.step x .dia) X).idxAt a.path else a
        | none => a
  | .bnd _ => a

omit [ModalSys.NoArrowWit] in
theorem gpull_lt (hF : ModalSys.Four = true) (l : List Entry) (k : Option VarSymb)
    (X : VarType) (hk : KContent (ctxOfE l) k X) {r : ℕ} (h : r < l.length)
    (hd : (ctxOfE l (.root (.free r))).isSome) :
    gpullS hF σ l k X hk (.root (.free r)) = .tm (Term.mono (Ctx.le_boxIn_kView _ k)
      (gtup hF (.root (.free r)) ((ctxOfE l).rootTy r) (Ctx.ref_root_rootTy hd))) := by
  change (if r < l.length then (if h : _ then _ else _) else _) = _
  rw [if_pos h, dif_pos hd]

omit [ModalSys.NoArrowWit] in
theorem gpull_wit (hF : ModalSys.Four = true) (l : List Entry) (k : Option VarSymb)
    (X : VarType) (hk : KContent (ctxOfE l) k X) {r : ℕ} (h : r < l.length)
    (hd : ctxOfE l (.root (.free r)) = none) :
    gpullS hF σ l k X hk (.root (.free r)) = .tm .unit := by
  change (if r < l.length then (if h : _ then _ else _) else _) = _
  rw [if_pos h, dif_neg (by rw [hd]; exact Bool.false_ne_true)]

theorem gpull_cx (hF : ModalSys.Four = true) (l : List Entry) (x : VarSymb) (X : VarType)
    (hk : KContent (ctxOfE l) (some x) X) :
    gpullS hF σ l (some x) X hk (.root (.free l.length)) =
      .tm (Term.eta (.step x .dia) X (Ctx.ref_diaIn_of (hk x rfl) (hk.kind x rfl))) := by
  change (if l.length < l.length then _ else gpullCx σ l (some x) X hk l.length) = _
  rw [if_neg (lt_irrefl _)]
  slot_rfl

theorem ok_gpullS (hF : ModalSys.Four = true) (l : List Entry) (k : Option VarSymb)
    (X : VarType) (hk : KContent (ctxOfE l) k X) :
    Subst.Ok (ctxOfE (childE l k X)) (gpullS hF σ l k X hk) := by
  refine ⟨fun v T _ hv => ?_, by wit_triv⟩
  obtain ⟨r, rfl, -⟩ := ctxOfE_decl hv
  by_cases hr : r < l.length
  · rw [childE_root_lt l k X hr] at hv
    cases hv
    by_cases hd : (ctxOfE l (.root (.free r))).isSome
    · rw [gpull_lt hF l k X hk hr hd]
      rfl
    · have hn := Option.not_isSome_iff_eq_none.mp hd
      rw [gpull_wit hF l k X hk hr hn, Ctx.rootTy_none hn]
      rfl
  · cases k with
    | none =>
        rw [childE_ge (Nat.le_of_not_lt hr) (Or.inl rfl)] at hv
        cases hv
    | some x =>
        by_cases he : r = l.length
        · subst he
          rw [childE_cx] at hv
          cases hv
          rw [gpull_cx hF l x X hk]
          rfl
        · rw [childE_ge (Nat.le_of_not_lt hr) (Or.inr (by omega))] at hv
          cases hv

theorem coh_gpullS (hF : ModalSys.Four = true) (l : List Entry) (k : Option VarSymb)
    (X : VarType) (hk : KContent (ctxOfE l) k X) :
    Subst.Coh (gpullIdx l k X) (ctxOfE (childE l k X)) (gpullS hF σ l k X hk) := by
  refine Subst.coh_of (ok_gpullS hF l k X hk) ?_
    (hopenT := fun _ _ _ _ h _ => absurd (ctxOfE_decl h) (by rintro ⟨_, e, -⟩; cases e))
    (hopenToT := fun _ _ _ _ h _ => absurd (ctxOfE_decl h) (by rintro ⟨_, e, -⟩; cases e))
  intro v T _ hv p _
  obtain ⟨r, rfl, -⟩ := ctxOfE_decl hv
  have e : ((VarSymb.root (.free r)).ext p).rt = .free r := VarSymb.ext_rt _ _
  by_cases hr : r < l.length
  · by_cases hd : (ctxOfE l (.root (.free r))).isSome
    · rw [gpull_lt hF l k X hk hr hd]
      change (gtupAnnB (.root (.free r)) ((ctxOfE l).rootTy r) ModalSys.keepOnly).idxAt p =
        gpullIdx l k X _
      rw [gpullIdx, e]
      simp only [if_pos hr]
      rw [VarSymb.ext_path]
      rfl
    · have hn := Option.not_isSome_iff_eq_none.mp hd
      rw [gpull_wit hF l k X hk hr hn]
      change Ann.one.idxAt p = gpullIdx l k X _
      rw [gpullIdx, e]
      simp only [if_pos hr]
      rw [VarSymb.ext_path, Ctx.rootTy_none hn]
      rfl
  · cases k with
    | none =>
        rw [childE_ge (Nat.le_of_not_lt hr) (Or.inl rfl)] at hv
        cases hv
    | some x =>
        by_cases he : r = l.length
        · subst he
          rw [gpull_cx hF l x X hk]
          change (Ann.eta (.step x .dia) X).idxAt p = gpullIdx l (some x) X _
          rw [gpullIdx, e]
          simp only [if_neg hr]
          rw [VarSymb.ext_path]
          rfl
        · rw [childE_ge (Nat.le_of_not_lt hr) (Or.inr (by omega))] at hv
          cases hv

/-- An item of an edge's view other than the witness's content is an item of the `□` view. -/
theorem kView_boxIn' {l : List Entry} {k : Option VarSymb} {u : VarSymb} {s : Step}
    {T : VarType} (h : (ctxOfE l).kView k (.step u s) = some T)
    (hne : ¬ ∃ x, k = some x ∧ u = x ∧ s = .dia) (hkk : KindOk k := by kok) :
    (ctxOfE l).boxIn (.step u s) = some T := by
  cases k with
  | none => exact h
  | some x =>
      cases s with
      | dia => exact absurd ⟨x, rfl, (Ctx.diaIn_dia h).2.1, rfl⟩ hne
      | box => exact h
      | keep => exact h
      | up _ _ => exact h
      | fst => exact h
      | snd => exact h
      | here => exact h
      | «at» =>
          have := (Ctx.diaIn_at h).1
          rw [hkk x rfl] at this
          cases this

/-- ⭐The child's map followed by pulling back is the identity, up to η. -/
theorem sim_gchild_pull (hF : ModalSys.Four = true) (l : List Entry) {k : Option VarSymb}
    {X : VarType} (hk : KContent (ctxOfE l) k X) :
    Subst.Sim ((ctxOfE l).kView k) (Subst.idS σ ((ctxOfE l).kView k))
      ((eS σ (ctxOfE (childE l k X)) (ofRen (gchildMap l k))).comp (gpullS hF σ l k X hk)
        (ok_gpullS hF l k X hk) (coh_gpullS hF l k X hk)) := by
  refine Subst.sim_of (hwit := by kview_nowit) ?_
  intro v T hl hv
  obtain ⟨u, s, rfl, hup, U, hU⟩ := kView_item hv hk.kind
  have hs' : s.isStruct = false := hl
  change SubE.Sim T (.ren (.step u s))
    ((if s.isStruct then SubE.hide else .ren (gchildMap l k (.step u s))).comp _ _ _)
  rw [if_neg (by simp [hs'])]
  by_cases hx : ∃ x, k = some x ∧ u = x ∧ s = .dia
  · obtain ⟨x, rfl, rfl, rfl⟩ := hx
    change SubE.Sim T _ ((gpullS hF σ l (some u) X hk).at
      (gImgX (ctxOfE l) id u l.length (.step u .dia)))
    rw [show gImgX (ctxOfE l) id u l.length (.step u .dia) = .root (.free l.length) from by
      slot_rfl]
    change SubE.Sim T _ (gpullS hF σ l (some u) X hk (.root (.free l.length)))
    rw [gpull_cx hF l u X hk]
    have hT : T = X := by
      obtain ⟨-, -, hv⟩ := Ctx.diaIn_dia hv
      rw [hk u rfl] at hv
      cases hv
      rfl
    subst hT
    exact .ren_eta _ _
  · have hb := kView_boxIn' hv hx hk.kind
    obtain ⟨r, hr, hlt, hR⟩ := ref_rtE hU
    have hd : (ctxOfE l (.root (.free r))).isSome := by
      rw [hr, Ctx.ref_nonproj _ rfl] at hR
      rw [hR]
      rfl
    have hmap : gchildMap l k (.step u s) =
        (VarSymb.root (.free r)).ext (gPath ((ctxOfE l).rootTy r) u.path s) := by
      cases k with
      | none => exact gImg_item (ctxOfE l) id hr s
      | some x =>
          change (if VarSymb.step u s = .step x .dia then VarSymb.root (.free l.length)
            else gImg (ctxOfE l) id (.step u s)) = _
          rw [if_neg (fun e => hx ⟨x, rfl, (VarSymb.step.inj e).1, (VarSymb.step.inj e).2⟩)]
          exact gImg_item (ctxOfE l) id hr s
    rw [hmap]
    change SubE.Sim T _ ((gpullS hF σ l k X hk).at
      ((VarSymb.root (.free r)).ext (gPath ((ctxOfE l).rootTy r) u.path s)))
    have hwalk : ((ctxOfE l).rootTy r).walk u.path = some U := by
      have e := Ctx.ref_ext_ppath (ctxOfE l) u.path (.root u.rt) hup
      rw [← VarSymb.eq_root_ext u, hU, hR] at e
      exact e.symm
    have hit : (ctxOfE l).boxIn.ref (.step u s) = some T := by
      rw [Ctx.ref_nonproj _ hl]
      exact hb
    rw [at_gPath_gtupB hF (Ctx.le_boxIn_kView _ k) (gpullS hF σ l k X hk) ModalSys.keepOnly rfl
      hs' ((ctxOfE l).rootTy r) u.path (.root (.free r)) (.root (.free r))
      (Ctx.ref_root_rootTy hd) hup hwalk
      (gpull_lt hF l k X hk hlt hd) u (by rw [← hr]; exact VarSymb.eq_root_ext u) hit,
      Term.mono_eta]
    exact .ren_eta _ _

/-- ⭐Pulling back undoes the child's map. -/
theorem subst_gpull_child (hF : ModalSys.Four = true) (l : List Entry) {k : Option VarSymb}
    {X : VarType} (hk : KContent (ctxOfE l) k X) (χ : WFF σ ((ctxOfE l).kView k) 0) :
    WFF.subst (gpullIdx l k X) (gpullS hF σ l k X hk) (ok_gpullS hF l k X hk)
      (coh_gpullS hF l k X hk) Ctx.NoSlots.slots Ctx.NoSlots.slots (gchildArrow hF l hk χ) = χ :=
  (WFF.subst_comp _ _ (Subst.idS σ _) _ _ _ _ Subst.ok_idS Subst.coh_idS _ _ _
    (sim_gchild_pull hF l hk) χ).trans (WFF.subst_id _ _ _ χ)

/-! ## Creating a child -/

/-- ⭐**The existence lemma for a child.**  If `◇_k φ` holds, the `□_k`-necessities sent along
    the child's map are consistent with the image of `φ`. -/
theorem gchild_consistent (hF : ModalSys.Four = true) {l : List Entry}
    {M : Set (WFF σ (ctxOfE l) 0)} (hM : Theory.IsMCS M) {k : Option VarSymb} {X : VarType}
    (hk : KContent (ctxOfE l) k X) {φ : WFF σ ((ctxOfE l).kView k) 0}
    (hφ : kDia k (kDecl_of_kContent hk) φ ∈ M) :
    Theory.Consistent ({gchildArrow hF l hk φ} ∪
      {χ | ∃ ψ, kBox k (kDecl_of_kContent hk) ψ ∈ M ∧ χ = gchildArrow hF l hk ψ}) := by
  have kd := kDecl_of_kContent hk
  rintro ⟨L, hL, p⟩
  obtain ⟨ψ, hψ, hder⟩ := list_reduce (fun ψ => kBox k kd ψ ∈ M)
    (by simpa only [WFF.mono_refl] using kBox_top_mem hM (Ctx.Le.refl _) kd)
    (fun h₁ h₂ => by
      simpa only [WFF.mono_refl] using kBox_and_mem hM (Ctx.Le.refl _) kd
        (by rw [WFF.mono_refl]; exact h₁) (by rw [WFF.mono_refl]; exact h₂))
    (gchildArrow hF l hk) (fun _ _ => rfl) {gchildArrow hF l hk φ} L (fun δ hδ => hL δ hδ)
  obtain ⟨Δ, hΔ, ⟨q⟩⟩ := derives_of_derives hder p
  have q' : Proof σ (ctxOfE (childE l k X)) [gchildArrow hF l hk ψ, gchildArrow hF l hk φ]
      .bot :=
    Proof.ofSubset (fun x hx => by
      rcases hΔ x hx with hx | hx
      · rw [Set.mem_singleton_iff.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [Set.mem_singleton_iff.mp hx]; exact List.mem_cons_self) q
  have q'' := Proof.subst q' (gpullS hF σ l k X hk) (ok_gpullS hF l k X hk)
    (coh_gpullS hF l k X hk) Ctx.NoSlots.slots
  simp only [List.map_cons, List.map_nil, subst_gpull_child] at q''
  exact hM.1 ⟨[kBox k kd ψ, kDia k kd φ], fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hψ
    · rw [List.mem_singleton.mp hx]; exact hφ, kBox_kDia_bot k kd ⟨q''⟩⟩

end GArrow

end V12M
