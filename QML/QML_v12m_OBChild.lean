import QML.QML_v12m_OBNet
import QML.QML_v12m_SubstCongrK
import QML.QML_v12m_GChildWit

/-!
# QML v12m — OB's child birth with a witness block (docs §12.85)

A `□`-child of a node `l` in OB's network: the parent's roots at B's types (`Entry.bc`: a
declaration `A` at `A.bc`, a witness root at `𝟙`), then the witness block, one witness root per
possible address of the parent (G's `witsOf`, `birthWit`).  The child's map sends an item `u.box`
to `itemAt u.rt u` (B's identity arrow) and a witness to its birth root (`eSW`).  G's
`GChildWit` with B's items instead of 4's.

Under `⇑` the existence lemma is for **up-local** formulas: the child's language is flat, so a
`⇑` escaping a formula reads as `⊥` there.  Pulling a refutation back to the parent's `□` view
and then forward is the identity on up-local formulas: the composite has no home, the identity
has one, and they agree on the levels an up-local formula reaches (`WFF.subst_congrK` at `0`).

* `Entry.bc`, `childEB`, its positions (`childEB_root_lt`, `childEB_wit`, `birthWit_witB`,
  `childWit_casesB`).
* `obChildF`, ⭐`obChildArrowW`; `obPullSW` (`ok_`, `coh_`); `sim_obchild_pullW`;
  ⭐`subst_obpull_childW`.
* ⭐`obchild_consistentW`: the existence lemma.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

/-! ## The child's entries -/

/-- A parent's root at an OB child: a declaration at its `bc` type, a witness root at `𝟙`. -/
def _root_.V12M.BArrow.Entry.bcTy : Entry → VarType
  | .decl A => A.bc
  | .wit _ => .VTypeOne

def _root_.V12M.BArrow.Entry.bc (e : Entry) : Entry := .decl e.bcTy

/-- ⭐**An OB `□`-child's entries**: the witness block on top of the parent's roots at their `bc`
    images. -/
def childEB (l : List Entry) : List Entry := witsOf l ++ l.map Entry.bc

theorem childEB_reverse_lt {l : List Entry} {r : ℕ} (h : r < l.length) :
    (childEB l).reverse[r]? = (l.reverse[r]?).map Entry.bc := by
  simp only [childEB, List.reverse_append]
  rw [← List.map_reverse, List.getElem?_append_left (by simpa using h), List.getElem?_map]

theorem childEB_lt (l : List Entry) {r : ℕ} {e : Entry} (h : l.reverse[r]? = some e) :
    ctxOfE (childEB l) (.root (.free r)) = some e.bcTy := by
  have hlt : r < l.length := by
    have := (List.getElem?_eq_some_iff.mp h).1
    simpa using this
  rw [ctxOfE_root, childEB_reverse_lt hlt, h]
  rfl

/-- A parent's root is declared at the child at its `bc` type (a witness root's `𝟙`). -/
theorem childEB_root_lt (l : List Entry) {r : ℕ} (h : r < l.length) :
    ctxOfE (childEB l) (.root (.free r)) = some ((ctxOfE l).rootTy r).bc := by
  obtain ⟨e, he⟩ : ∃ e, l.reverse[r]? = some e :=
    ⟨_, List.getElem?_eq_getElem (by simpa using h)⟩
  rw [childEB_lt l he]
  cases e with
  | decl A => rw [Ctx.rootTy_of (ctxOfE_root_of he)]; rfl
  | wit Y =>
      rw [Ctx.rootTy_none (by rw [ctxOfE_root, he])]
      rfl

theorem childEB_wit_lt (l : List Entry) {r : ℕ} (h : r < l.length) :
    (ctxOfE (childEB l)).wit (.root (.free r)) = none := by
  cases hc : (ctxOfE (childEB l)).wit (.root (.free r)) with
  | none => rfl
  | some Y =>
      obtain ⟨-, hr⟩ := (ctxOfE_wit_root _ r Y).mp hc
      rw [childEB_reverse_lt h] at hr
      cases he : l.reverse[r]? with
      | none => rw [he] at hr; cases hr
      | some e => rw [he] at hr; cases hr

theorem childEB_reverse (l : List Entry) :
    (childEB l).reverse = (l.map Entry.bc).reverse ++ (witsOf l).reverse :=
  List.reverse_append

/-- An OB child declares nothing beyond the parent's roots: the rest is the witness block. -/
theorem childEB_ge {l : List Entry} {r : ℕ} (h : l.length ≤ r) :
    ctxOfE (childEB l) (.root (.free r)) = none := by
  rw [ctxOfE_root, childEB_reverse, List.getElem?_append_right (by simpa using h)]
  cases hf : (witsOf l).reverse[r - (l.map Entry.bc).reverse.length]? with
  | none => rfl
  | some f =>
      obtain ⟨-, Y, rfl⟩ := witsOf_mem (List.mem_reverse.mp (List.mem_of_getElem? hf))
      rfl

/-- ⭐**The witness roots of an OB child** are the witness block's entries. -/
theorem childEB_wit (l : List Entry) (i : ℕ) (Y : VarType) :
    (ctxOfE (childEB l)).wit (.root (.free (l.length + i))) = some Y ↔
      ModalSys.arrowWit = true ∧ (witsOf l).reverse[i]? = some (.wit Y) := by
  rw [ctxOfE_wit_root, childEB_reverse,
    List.getElem?_append_right (show (l.map Entry.bc).reverse.length ≤ l.length + i by simp)]
  simp

/-- ⭐The witness root an OB child has for a possible address of its parent. -/
theorem birthWit_witB (hw : ModalSys.arrowWit = true) {l : List Entry} {y : VarSymb}
    {Y : VarType} (hy : (ctxOfE l).ref y = some (.VTypeDia Y)) :
    (ctxOfE (childEB l)).wit (.root (.free (birthWit l y))) = some Y := by
  obtain ⟨r, A, hrt, hr, hp⟩ := ctxOfE_ref_dia hy
  rw [birthWit_eq hrt hr, childEB_wit]
  refine ⟨hw, ?_⟩
  have hi : A.diaIdx y.path < (Entry.decl A).witsO.length := by
    rw [Entry.witsO_length_decl hw]
    exact VarType.diaIdx_lt hp
  rw [witsOf_idx hr hi, Entry.witsO_idx hw hp]

/-- The birth witness map fits the child. -/
theorem witOkE_birthB (l : List Entry) :
    WitOkE (ctxOfE l) (ctxOfE (childEB l)) (birthWit l) := fun _ _ hy =>
  birthWit_witB (arrowWit_of_boxIn_wit hy) (Ctx.boxIn_wit.mp hy).2.2

/-- A witness of an OB child is the witness root of a possible address of the parent. -/
theorem childWit_casesB {l : List Entry} {w : VarSymb} {Y : VarType}
    (h : (ctxOfE (childEB l)).wit w = some Y) :
    ModalSys.arrowWit = true ∧ ∃ y, (ctxOfE l).ref y = some (.VTypeDia Y) ∧
      w = .root (.free (birthWit l y)) := by
  obtain ⟨n, rfl⟩ := Ctx.Flat.wit (Γ := ctxOfE (childEB l)) _ _ h
  by_cases hn : n < l.length
  · rw [childEB_wit_lt l hn] at h
    cases h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    obtain ⟨hw, hb⟩ := (childEB_wit l i Y).mp h
    obtain ⟨y, hy, he⟩ := birthWit_surj hb
    exact ⟨hw, y, hy, by rw [he]⟩

/-! ## The child's map -/

variable {σ : Signature}

/-- The child's item map: an item `u.box` to `u`'s image at the child's root of the same name
    (B's identity arrow). -/
def obChildF (v : VarSymb) : VarSymb :=
  match v with
  | .step u _ => itemAt u.rt u
  | .root _ => v

/-- ⭐The child's item map types the parent's `□` view. -/
theorem itemOk_obChildF [ModalSys.FourFalse] (l : List Entry) :
    ItemOk (ctxOfE l).boxIn (ctxOfE (childEB l)) obChildF := by
  intro v T _ hv
  obtain ⟨u, rfl, hu⟩ := boxIn_itemC hv
  obtain ⟨r, hr, hlt, hR⟩ := ref_rtE hu
  refine ref_itemC (ctxOfE_flat l) hu hR ?_
  rw [hr, Ctx.ref_nonproj _ rfl]
  exact childEB_root_lt l hlt

/-- ⭐**The child's map with its witness component**, applied to a formula of the `□` view. -/
noncomputable abbrev obChildArrowW [ModalSys.FourFalse] (l : List Entry)
    (χ : WFF σ (ctxOfE l).boxIn 0) : WFF σ (ctxOfE (childEB l)) 0 :=
  WFF.subst (eIdxW (ofRen obChildF) (birthWit l))
    (eSW σ (ctxOfE (childEB l)) (ofRen obChildF) (birthWit l))
    (ok_eSW (entOk_ofRen (itemOk_obChildF l)) (witOkE_birthB l))
    (coh_eSW (entOk_ofRen (itemOk_obChildF l)) (witOkE_birthB l))
    Ctx.NoSlots.slots Ctx.NoSlots.slots χ

/-! ## Pulling back, with witnesses -/

/-- ⭐**The pull-back**: each child root back to the tuple of the corresponding root's items (a
    witness root's position to `()`), each witness root back to its possible address. -/
noncomputable def obPullSW [ModalSys.FourFalse] (σ : Signature) (l : List Entry) :
    Subst σ (ctxOfE l).boxIn where
  ty v := match v with
    | .root (.free r) =>
        if r < l.length then
          if h : (ctxOfE l (.root (.free r))).isSome then
            .tm (tup (.root (.free r)) ((ctxOfE l).rootTy r) (Ctx.ref_root_rootTy h))
          else .tm .unit
        else .hide
    | _ => .hide
  wit := pullWit l

/-- Where pulling back sends annotation indices: below a witness root, the possible address's;
    below a root, along the tuple's annotation. -/
noncomputable def obPullIdxW (l : List Entry) (a : VarSymb) : VarSymb :=
  open Classical in
  if h : ∃ y, (∃ Y, (ctxOfE l).ref y = some (.VTypeDia Y)) ∧ a.rt = .free (birthWit l y)
  then h.choose.ext a.path
  else
    match a.rt with
    | .free r =>
        if r < l.length then (tupAnn (.root (.free r)) ((ctxOfE l).rootTy r)).idxAt a.path
        else a
    | .bnd _ => a

theorem obpull_lt [ModalSys.FourFalse] (l : List Entry) {r : ℕ} (h : r < l.length)
    (hd : (ctxOfE l (.root (.free r))).isSome) :
    obPullSW σ l (.root (.free r)) =
      .tm (tup (.root (.free r)) ((ctxOfE l).rootTy r) (Ctx.ref_root_rootTy hd)) := by
  change (if r < l.length then (if h : _ then _ else _) else _) = _
  rw [if_pos h, dif_pos hd]

theorem obpull_wit [ModalSys.FourFalse] (l : List Entry) {r : ℕ} (h : r < l.length)
    (hd : ctxOfE l (.root (.free r)) = none) : obPullSW σ l (.root (.free r)) = .tm .unit := by
  change (if r < l.length then (if h : _ then _ else _) else _) = _
  rw [if_pos h, dif_neg (by rw [hd]; exact Bool.false_ne_true)]

theorem obPullIdxW_wit (hw : ModalSys.arrowWit = true) {l : List Entry}
    {y : VarSymb} {Y : VarType} (hy : (ctxOfE l).ref y = some (.VTypeDia Y)) (p : List Step) :
    obPullIdxW l ((VarSymb.root (.free (birthWit l y))).ext p) = y.ext p := by
  have h : ∃ y', (∃ Y', (ctxOfE l).ref y' = some (.VTypeDia Y')) ∧
      ((VarSymb.root (.free (birthWit l y))).ext p).rt = .free (birthWit l y') :=
    ⟨y, ⟨Y, hy⟩, VarSymb.ext_rt _ _⟩
  unfold obPullIdxW
  rw [dif_pos h]
  obtain ⟨⟨Y', hY'⟩, he⟩ := h.choose_spec
  have e : birthWit l h.choose = birthWit l y :=
    (Root.free.inj ((VarSymb.ext_rt _ _).symm.trans he)).symm
  rw [birthWit_inj hw hY' hy e, VarSymb.ext_path]
  rfl

theorem obPullIdxW_old {l : List Entry} {r : ℕ} (hr : r < l.length) {a : VarSymb}
    (ha : a.rt = .free r) :
    obPullIdxW l a = (tupAnn (.root (.free r)) ((ctxOfE l).rootTy r)).idxAt a.path := by
  unfold obPullIdxW
  rw [dif_neg ?_]
  · rw [ha]
    simp only [if_pos hr]
  · rintro ⟨y, ⟨Y, hy⟩, he⟩
    rw [ha] at he
    have := birthWit_ge hy
    rw [← Root.free.inj he] at this
    omega

theorem ok_obPullSW [ModalSys.FourFalse] (l : List Entry) :
    Subst.Ok (ctxOfE (childEB l)) (obPullSW σ l) := by
  refine ⟨fun v T _ hv => ?_, fun _ w Y hw' => ?_⟩
  · obtain ⟨r, rfl, -⟩ := ctxOfE_decl hv
    by_cases hr : r < l.length
    · rw [childEB_root_lt l hr] at hv
      cases hv
      by_cases hd : (ctxOfE l (.root (.free r))).isSome
      · change (obPullSW σ l (.root (.free r))).OkRef _
        rw [obpull_lt l hr hd]
        rfl
      · have hn := Option.not_isSome_iff_eq_none.mp hd
        change (obPullSW σ l (.root (.free r))).OkRef _
        rw [obpull_wit l hr hn, Ctx.rootTy_none hn]
        rfl
    · rw [childEB_ge (Nat.le_of_not_lt hr)] at hv
      cases hv
  · obtain ⟨hw, y, hy, rfl⟩ := childWit_casesB hw'
    change (pullWit l _).OkW Y
    rw [pullWit_eq hw hy]
    exact boxIn_wit_of_dia hw hy

theorem coh_obPullSW [ModalSys.FourFalse] (l : List Entry) :
    Subst.Coh (obPullIdxW l) (ctxOfE (childEB l)) (obPullSW σ l) := by
  refine Subst.coh_of (ok_obPullSW l) ?_ ?_ ?_ ?_
    (hopenT := fun _ _ _ _ h _ => absurd (ctxOfE_decl h) (by rintro ⟨_, e, -⟩; cases e))
    (hopenToT := fun _ _ _ _ h _ => absurd (ctxOfE_decl h) (by rintro ⟨_, e, -⟩; cases e))
  · intro v T _ hv p _
    obtain ⟨r, rfl, -⟩ := ctxOfE_decl hv
    have e : ((VarSymb.root (.free r)).ext p).rt = .free r := VarSymb.ext_rt _ _
    by_cases hr : r < l.length
    · rw [obPullIdxW_old hr e]
      by_cases hd : (ctxOfE l (.root (.free r))).isSome
      · change (obPullSW σ l (.root (.free r))).idxAlong p = _
        rw [obpull_lt l hr hd, VarSymb.ext_path]
        rfl
      · have hn := Option.not_isSome_iff_eq_none.mp hd
        change (obPullSW σ l (.root (.free r))).idxAlong p = _
        rw [obpull_wit l hr hn, VarSymb.ext_path, Ctx.rootTy_none hn]
        rfl
    · rw [childEB_ge (Nat.le_of_not_lt hr)] at hv
      cases hv
  · intro _ w Y hw' p _ _
    obtain ⟨hw, y, hy, rfl⟩ := childWit_casesB hw'
    change (pullWit l _).idxAlong p = _
    rw [pullWit_eq hw hy, obPullIdxW_wit hw hy p]
    rfl
  · intro _ w Y z _ hyd _
    exact absurd (ctxOfE_decl hyd) (by rintro ⟨_, e, -⟩; cases e)
  · intro _ w Y z _ hyd _ _
    exact absurd (ctxOfE_decl hyd) (by rintro ⟨_, e, -⟩; cases e)

/-- Pulling back along an encoded projection path reaches the tuple of the component. -/
theorem at_obpull_tup [ModalSys.FourFalse] {l : List Entry} :
    ∀ {u : VarSymb} {U : VarType} (hu : (ctxOfE l).ref u = some U) (r : ℕ), u.rt = .free r →
      (obPullSW σ l).at ((VarSymb.root (.free r)).ext (encPath u.path)) = .tm (tup u U hu)
  | .root (.free r'), U, hu, r, hrt => by
      change Root.free r' = Root.free r at hrt
      cases hrt
      obtain ⟨r₀, e, hr', hR⟩ := ref_rtE hu
      cases e
      have hd : (ctxOfE l (.root (.free r'))).isSome := by
        rw [Ctx.ref_nonproj _ rfl] at hu
        rw [hu]
        rfl
      have hU := hu
      rw [Ctx.ref_root_rootTy hd] at hU
      cases hU
      exact obpull_lt l hr' hd
  | .root (.bnd _), _, hu, _, hrt => by cases hrt
  | .step u s, U, hu, r, hrt => by
      have hproj : s.isStruct = true :=
        (reach_ppathC (ctxOfE_flat l) hu).1 s (by simp [VarSymb.path])
      have hu' := hu
      simp only [Ctx.ref, if_pos hproj] at hu'
      cases hU : (ctxOfE l).ref u with
      | none => rw [hU] at hu'; cases hu'
      | some U' =>
          rw [hU] at hu'
          have ih := at_obpull_tup hU r hrt
          change (obPullSW σ l).at ((VarSymb.root (.free r)).ext (encPath (u.path ++ [s]))) = _
          rw [show encPath (u.path ++ [s]) = encPath u.path ++ [encStep s] from
            List.map_append, VarSymb.ext_step, Subst.at_proj _ _ (encStep_proj hproj), ih]
          exact proj_tupB rfl hU hproj hu' hu

/-- ⭐The child's map followed by pulling back is the identity on entries, up to η — witnesses
    included. -/
theorem sim_obchild_pullW [ModalSys.FourFalse] (l : List Entry) :
    Subst.Sim (ctxOfE l).boxIn ((Subst.idS σ (ctxOfE l).boxIn).pullRen id id)
      ((eSW σ (ctxOfE (childEB l)) (ofRen obChildF) (birthWit l)).comp
        (obPullSW σ l) (ok_obPullSW l) (coh_obPullSW l)) := by
  refine Subst.sim_of ?_ fun _ y Y hy => ?_
  rotate_left
  · change WitE.Sim Y (.ren y) (pullWit l (.root (.free (birthWit l y))))
    rw [pullWit_eq (arrowWit_of_boxIn_wit hy) (Ctx.boxIn_wit.mp hy).2.2]
    exact .refl _
  · intro v T hl hv
    obtain ⟨u, rfl, hu⟩ := boxIn_itemC hv
    obtain ⟨r, hr, -, -⟩ := ref_rtE hu
    rw [Subst.comp_apply, show (eSW σ (ctxOfE (childEB l)) (ofRen obChildF) (birthWit l)).ty
      (.step u .box) = .ren (itemAt u.rt u) from rfl]
    change SubE.Sim T ((Subst.idS σ _).at (.step u .box)) ((obPullSW σ l).at (itemAt u.rt u))
    rw [Subst.at_idS, hr, at_item_of_tupB _ _ hu ModalSys.T rfl (at_obpull_tup hu r hr)]
    exact .ren_eta _ _

/-- A composite out of a home-less context has no home. -/
theorem compStack_none_left : ∀ {o₁ o₂ : Option Ctx}, o₁ = none →
    ∀ (st₁ : SubstStack σ o₁) (st₂ : SubstStack σ o₂),
      Subst.compStack o₁ st₁ st₂ = SubstStack.absent σ o₂
  | _, _, rfl, _, _ => rfl

theorem renFits_id (Γ : Ctx) : Subst.RenFits Γ Γ id id id :=
  ⟨fun _ _ h => h, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ h => h,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- ⭐**Pulling back undoes the child's map on up-local formulas**, witnesses included. -/
theorem subst_obpull_childW [ModalSys.FourFalse] (hT : ModalSys.T = false) (l : List Entry)
    (χ : WFF σ (ctxOfE l).boxIn 0) (hχ : χ.upReach = 0) :
    WFF.subst (obPullIdxW l) (obPullSW σ l) (ok_obPullSW l) (coh_obPullSW l)
      Ctx.NoSlots.slots Ctx.NoSlots.slots (obChildArrowW l χ) = χ := by
  have hr := renFits_id (ctxOfE l).boxIn
  have hok := Subst.ok_pullRen (θ := Subst.idS σ (ctxOfE l).boxIn) Subst.ok_idS hr
  have hcoh := Subst.coh_pullRen (θ := Subst.idS σ (ctxOfE l).boxIn) Subst.ok_idS Subst.coh_idS
    hr hT
  refine (WFF.subst_comp _ _ ((Subst.idS σ _).pullRen id id) _ _ _ _ hok hcoh
    _ _ _ (sim_obchild_pullW l) χ
    (Subst.SimHomes.of_eq fun _ =>
      (compStack_none_left (o₂ := (ctxOfE l).boxIn.home) (ctxOfE_home (childEB l)) _ _).symm)
    ).trans ?_
  refine (WFF.subst_congrK ((Subst.idS σ _).pullRen id id) (Subst.idS σ _) hok Subst.ok_idS
    hcoh Subst.coh_idS _ _
    (Subst.sim_of (fun v T _ _ => by
        change SubE.Sim T ((Subst.idS σ _).at v) (.ren v)
        rw [Subst.at_idS]
        exact .refl _) (fun _ _ _ _ => .refl _))
    0 χ hχ.le (fun _ => by split <;> trivial)).trans ?_
  exact WFF.subst_id _ _ _ χ

/-! ## Creating a `□`-child -/

/-- ⭐**The existence lemma for an OB `□`-child**: if `◇φ` holds, `φ` up-local, the up-local
    `□`-necessities sent along the child's map are consistent with the image of `φ`. -/
theorem obchild_consistentW [ModalSys.FourFalse] (hT : ModalSys.T = false) {l : List Entry}
    {M : Set (WFF σ (ctxOfE l) 0)} (hM : Theory.IsMCS M)
    {φ : WFF σ (ctxOfE l).boxIn 0} (hφu : φ.upReach = 0)
    (hφ : kDia none (kDecl_none _) φ ∈ M) :
    Theory.Consistent ({obChildArrowW l φ} ∪
      {χ | ∃ ψ, ψ.upReach = 0 ∧ kBox none (kDecl_none _) ψ ∈ M ∧ χ = obChildArrowW l ψ}) := by
  have kd := kDecl_none (ctxOfE l)
  rintro ⟨L, hL, p⟩
  obtain ⟨ψ, ⟨hψ, hψu⟩, hder⟩ := list_reduce
    (fun ψ => kBox none kd ψ ∈ M ∧ ψ.upReach = 0)
    ⟨by simpa only [WFF.mono_refl] using kBox_top_mem hM (Ctx.Le.refl _) kd, rfl⟩
    (fun h₁ h₂ => ⟨by
      simpa only [WFF.mono_refl] using kBox_and_mem hM (Ctx.Le.refl _) kd
        (by rw [WFF.mono_refl]; exact h₁.1) (by rw [WFF.mono_refl]; exact h₂.1), by
      change max _ _ = 0
      rw [h₁.2, h₂.2]
      rfl⟩)
    (obChildArrowW l) (fun _ _ => rfl) {obChildArrowW l φ} L
    (fun δ hδ => (hL δ hδ).imp id fun ⟨ψ, hψu, hψ, e⟩ => ⟨ψ, ⟨hψ, hψu⟩, e⟩)
  obtain ⟨Δ, hΔ, ⟨q⟩⟩ := derives_of_derives hder p
  have q' : Proof σ (ctxOfE (childEB l)) [obChildArrowW l ψ, obChildArrowW l φ] .bot :=
    Proof.ofSubset (fun x hx => by
      rcases hΔ x hx with hx | hx
      · rw [Set.mem_singleton_iff.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [Set.mem_singleton_iff.mp hx]; exact List.mem_cons_self) q
  have q'' := Proof.subst q' (obPullSW σ l) (ok_obPullSW l) (coh_obPullSW l) Ctx.NoSlots.slots
  simp only [List.map_cons, List.map_nil, subst_obpull_childW hT l _ hψu,
    subst_obpull_childW hT l _ hφu] at q''
  exact hM.1 ⟨[kBox none kd ψ, kDia none kd φ], fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hψ
    · rw [List.mem_singleton.mp hx]; exact hφ, kBox_kDia_bot none kd ⟨q''⟩⟩

end OBArrow

end V12M
