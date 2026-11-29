import QML.QML_v12m_GAbs

/-!
# QML v12m — an edge's entry maps (4's growing tree)

Split from `QML_v12m_GAbs`: the entries of an edge's map (`LEnt`, `entOf`, `eS`) decide classically
whether a lifted term lies in the target (`entOf`), so they belong to the canonical construction,
not to the proof library, which `GAbs`'s syntactic part joins.
-/

namespace V12M

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature}

/-! ## Entries: an edge's map, with terms for lifted items -/

/-- ⭐An **entry** of an edge's map: an address, or a term — a lifted root's kept item goes to the
    term lifted (docs §3 4, paper pass, D5 (a)). -/
abbrev LEnt (σ : Signature) := VarSymb ⊕ LTerm σ

open Classical in
/-- An entry as a substitution entry into `Δ`: a term is weakened into `Δ`, when it lies in it. -/
noncomputable def entOf (Δ : Ctx) : LEnt σ → SubE σ Δ
  | .inl w => .ren w
  | .inr ⟨l, _, _, t⟩ => if h : (ctxOfE l).Le Δ then .tm (Term.mono h t) else .hide

/-- ⭐The renaming of an edge given by an entry map `g`. -/
noncomputable def eS (σ : Signature) (Δ : Ctx) (g : VarSymb → LEnt σ) : Subst σ Δ where
  ty v := match v with
  | .step u s => if s.isStruct then .hide else entOf Δ (g (.step u s))
  | .root _ => .hide

instance (σ : Signature) (Δ : Ctx) (g : VarSymb → LEnt σ) : (eS σ Δ g).NoOptVal :=
  ⟨fun _ => Or.inr rfl⟩

/-- Where an entry sends annotation indices below it. -/
def entIdx : LEnt σ → List Step → VarSymb
  | .inl w, k => w.ext k
  | .inr ⟨_, _, a, _⟩, k => a.idxAt k

/-- Where an entry map sends annotation indices: the item before the first level step by its
    entry, the rest kept. -/
def eIdx (g : VarSymb → LEnt σ) (a : VarSymb) : VarSymb :=
  match splitLevel a.path with
  | some (q, s, k) => entIdx (g (.step ((VarSymb.root a.rt).ext q) s)) k
  | none => a

/-- The entries are at the items' types. -/
def EntOk (Γ Δ : Ctx) (g : VarSymb → LEnt σ) : Prop :=
  ∀ v T, v.lastProj = false → Γ v = some T → (entOf Δ (g v)).OkRef T

/-- A renaming as an entry map. -/
def ofRen (f : VarSymb → VarSymb) : VarSymb → LEnt σ := fun v => .inl (f v)


theorem entOk_ofRen {Γ Δ : Ctx} {f : VarSymb → VarSymb} (hf : ItemOk Γ Δ f) :
    EntOk Γ Δ (ofRen (σ := σ) f) := hf


theorem eS_item {Δ : Ctx} (g : VarSymb → LEnt σ) {u : VarSymb} {s : Step}
    (hs : s.isStruct = false) : eS σ Δ g (.step u s) = entOf Δ (g (.step u s)) := by
  change (if s.isStruct then SubE.hide else _) = _
  rw [if_neg (by simp [hs])]


open Classical in
theorem idxAlong_entOf {Δ : Ctx} {e : LEnt σ} {T : VarType} (h : (entOf Δ e).OkRef T)
    (p : List Step) : (entOf Δ e).idxAlong p = entIdx e p := by
  match e, h with
  | .inl w, _ => rfl
  | .inr ⟨l, _, a, t⟩, h =>
      change (if h : (ctxOfE l).Le Δ then SubE.tm (Term.mono h t) else .hide).OkRef T at h
      change (if h : (ctxOfE l).Le Δ then SubE.tm (Term.mono h t) else .hide).idxAlong p = _
      split_ifs with hl
      · rfl
      · rw [dif_neg hl] at h
        exact h.elim

open Classical in
/-- An entry into a context stays one into a larger context. -/
theorem entOf_mono {Δ Δ' : Ctx} (h : Δ.Le Δ') {e : LEnt σ} {T : VarType}
    (he : (entOf Δ e).OkRef T) : (entOf Δ e).mono h = entOf Δ' e := by
  match e, he with
  | .inl w, _ => rfl
  | .inr ⟨l, _, a, t⟩, he =>
      change (if h : (ctxOfE l).Le Δ then SubE.tm (Term.mono h t) else .hide).OkRef T at he
      change SubE.mono h (if h : (ctxOfE l).Le Δ then SubE.tm (Term.mono h t) else .hide) =
        (if h : (ctxOfE l).Le Δ' then SubE.tm (Term.mono h t) else .hide)
      by_cases hl : (ctxOfE l).Le Δ
      · rw [dif_pos hl, dif_pos (hl.trans h)]
        change SubE.tm (Term.mono h (Term.mono hl t)) = _
        rw [Term.mono_mono]
      · rw [dif_neg hl] at he
        exact he.elim

theorem okRef_entOf_mono {Δ Δ' : Ctx} (h : Δ.Le Δ') {e : LEnt σ} {T : VarType}
    (he : (entOf Δ e).OkRef T) : (entOf Δ' e).OkRef T := by
  rw [← entOf_mono h he]
  match entOf Δ e, he with
  | .ren w, he => exact h.ref he
  | .tm _, he => exact he

theorem EntOk.le {Γ Δ Δ' : Ctx} {g : VarSymb → LEnt σ} (hg : EntOk Γ Δ g) (hle : Δ.Le Δ') :
    EntOk Γ Δ' g := fun v T hl hv => okRef_entOf_mono hle (hg v T hl hv)

theorem ok_eS_kView [ModalSys.NoArrowWit] {Γ : Ctx} [Γ.Flat] {k : Option VarSymb} {Δ : Ctx}
    {g : VarSymb → LEnt σ} (hg : EntOk (Γ.kView k) Δ g) (hk : KindOk k := by kok) :
    Subst.Ok (Γ.kView k) (eS σ Δ g) := by
  refine ⟨fun v T hl hT => ?_, fun _ y _ h => nomatch (kView_noWit _ k y).symm.trans h⟩
  obtain ⟨u, s, rfl, -, -⟩ := kView_item hT hk
  rw [eS_item g hl]
  exact hg _ T hl hT


/-- The index map of an entry map at an item `u.s`, followed by `p`, for `u` a projection path. -/
theorem eIdx_item (g : VarSymb → LEnt σ) {u : VarSymb} (hu : PPath u.path) {s : Step}
    (hs : s.isStruct = false) (p : List Step) :
    eIdx g ((VarSymb.step u s).ext p) = entIdx (g (.step u s)) p := by
  unfold eIdx
  rw [VarSymb.ext_path, VarSymb.ext_rt]
  rw [show (VarSymb.step u s).path ++ p = u.path ++ s :: p by
    change (u.path ++ [s]) ++ p = _
    simp, splitLevel_ppath hu hs p]
  change entIdx (g (.step ((VarSymb.root u.rt).ext u.path) s)) p = _
  rw [← VarSymb.eq_root_ext u]

theorem coh_eS_kView [ModalSys.NoArrowWit] {Γ : Ctx} [Γ.Flat] {k : Option VarSymb} {Δ : Ctx}
    {g : VarSymb → LEnt σ} (hg : EntOk (Γ.kView k) Δ g) (hk : KindOk k := by kok)
    (hhome : Subst.HomesFit (Γ.kView k) (eS σ Δ g) := by homes_fit) :
    Subst.Coh (eIdx g) (Γ.kView k) (eS σ Δ g) := by
  have hw : ∀ y X, (Γ.kView k).wit y = some X → False :=
    fun y _ h => nomatch (kView_noWit _ k y).symm.trans h
  refine Subst.coh_of (ok_eS_kView hg hk) (hhome := hhome) ?_ (fun _ y X h => (hw y X h).elim)
    (fun _ y X _ h => (hw y X h).elim) (fun _ y X _ h => (hw y X h).elim)
    (fun y X _ _ h => (kView_noAt _ hk y X h).elim) (fun y X _ _ h => (kView_noAt _ hk y X h).elim)
  intro v T hl hT p _
  obtain ⟨u, s, rfl, hu, -⟩ := kView_item hT hk
  rw [eS_item g hl, idxAlong_entOf (hg _ T hl hT) p, eIdx_item g hu hl p]

/-- A growing target keeps an edge's substitution, up to agreement on the view. -/
theorem sim_eS_mono [ModalSys.NoArrowWit]
    {Γ : Ctx} [Γ.Flat] {k : Option VarSymb} {Δ Δ' : Ctx} (h : Δ.Le Δ')
    {g : VarSymb → LEnt σ} (hg : EntOk (Γ.kView k) Δ g) (hkk : KindOk k := by kok) :
    Subst.Sim (Γ.kView k) ((eS σ Δ g).mono h) (eS σ Δ' g) :=
  Subst.sim_of (hwit := by kview_nowit) fun v T hl hv => by
    obtain ⟨u, s, rfl, -, -⟩ := kView_item hv
    change SubE.Sim T (SubE.mono h (eS σ Δ g (.step u s))) _
    rw [eS_item g hl, eS_item g hl, entOf_mono h (hg _ T hl hv)]
    exact .refl _

/-- Entry maps agreeing on a view give agreeing substitutions. -/
theorem sim_eS_congr [ModalSys.NoArrowWit] {Γ : Ctx} [Γ.Flat] {k : Option VarSymb} {Δ : Ctx}
    {g g' : VarSymb → LEnt σ}
    (hag : ∀ v T, v.lastProj = false → Γ.kView k v = some T → g' v = g v)
    (hkk : KindOk k := by kok) :
    Subst.Sim (Γ.kView k) (eS σ Δ g) (eS σ Δ g') :=
  Subst.sim_of (hwit := by kview_nowit) fun v T hl hv => by
    obtain ⟨u, s, rfl, -, -⟩ := kView_item hv
    rw [eS_item g hl, eS_item g' hl, hag _ T hl hv]
    exact .refl _

/-! ## An arrow extended by a fresh realisation is the old one opened at it -/

/-- An entry map extended by the fresh realisation of `c : A` at the variable `z`. -/
def gextF (f : VarSymb → LEnt σ) (A : VarType) (c z : ℕ) (v : VarSymb) : LEnt σ :=
  match v with
  | .step u s =>
      if u.rt = .free c then .inl ((VarSymb.root (.free z)).ext (gPath A u.path s)) else f v
  | .root _ => f v

theorem gextF_new {f : VarSymb → LEnt σ} {A : VarType} {c z : ℕ} {u : VarSymb}
    (h : u.rt = .free c) (s : Step) :
    gextF f A c z (.step u s) = .inl ((VarSymb.root (.free z)).ext (gPath A u.path s)) :=
  if_pos h

theorem gextF_old {f : VarSymb → LEnt σ} {A : VarType} {c z : ℕ} {u : VarSymb}
    (h : ¬ u.rt = .free c) (s : Step) : gextF f A c z (.step u s) = f (.step u s) :=
  if_neg h

/-- ⭐The extended entry map types the new view. -/
theorem itemOk_gextF (hF : ModalSys.Four = true) {k : Option VarSymb} {A : VarType}
    {Γs Γt : Ctx} [Γs.Flat] {ns nt : ℕ} (hnt : Γt.RootFresh (.free nt)) (hk : KOld k ns)
    {f : VarSymb → LEnt σ} (hf : EntOk (Γs.kView k) Γt f) (hkk : KindOk k := by kok) :
    EntOk ((Γs.insert (.free ns) A).kView k) (Γt.insert (.free nt) A.gc) (gextF f A ns nt) := by
  intro v T hl hv
  obtain ⟨u, s, rfl, -, U, hU⟩ := kView_item hv
  by_cases hrt : u.rt = .free ns
  · rw [gextF_new hrt]
    have hA : (Γs.insert (.free ns) A).rootTy ns = A := Ctx.rootTy_of (if_pos rfl)
    have h := ref_gItem hF (kView_boxIn hk hrt hv) hrt (Δ := Γt.insert (.free nt) A.gc)
      (z := .free nt) (by rw [hA]; exact Ctx.ref_insert_root _ _ _)
    rwa [hA] at h
  · rw [gextF_old hrt]
    rw [kView_insert_old hrt _ _ hkk] at hv
    exact okRef_entOf_mono (Ctx.le_insert hnt.root A.gc) (hf _ T hl hv)

/-- ⭐The entry map extended by the new variable's fresh realisation is the old map applied to
    the abstraction, with the slot sent to the new variable — along either kind of edge. -/
theorem subst_gext_gabs [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) {k : Option VarSymb} {A : VarType}
    {Γs Γt : Ctx} [Γs.Flat] [Γt.Flat] {ns nt : ℕ} (hnt : Γt.RootFresh (.free nt))
    (hk : KOld k ns) {f : VarSymb → LEnt σ} (hf : EntOk (Γs.kView k) Γt f)
    (ψ : WFF σ ((Γs.insert (.free ns) A).kView k) 0) (hkk : KindOk k := by kok) :
    WFF.subst (eIdx (gextF f A ns nt))
        (eS σ (Γt.insert (.free nt) A.gc) (gextF f A ns nt))
        (ok_eS_kView (itemOk_gextF hF hnt hk hf)) (coh_eS_kView (itemOk_gextF hF hnt hk hf)
          (hhome := fun hU => absurd hF (by rw [ModalSys.noFour_of_upOn hU]; decide)))
        Ctx.NoSlots.slots Ctx.NoSlots.slots ψ =
      WFF.subst (VarSymb.slotToFree (eIdx f) 0 nt)
        ((eS σ Γt f).toFree 0 nt A.gc hnt.root)
        (Subst.ok_toFree (ok_eS_kView hf) A.gc _)
        (Subst.coh_toFree (ok_eS_kView hf) (coh_eS_kView hf
          (hhome := fun hU => absurd hF (by rw [ModalSys.noFour_of_upOn hU]; decide)))
          Ctx.NoSlots.slots A.gc _)
        (gabsCtx_slots k A Γs) Ctx.NoSlots.slots (gabs hF k A Γs ns hk ψ) := by
  refine (WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _ ?_ ψ).symm
  refine Subst.sim_of (hwit := by kview_nowit) ?_
  intro v T hl hv
  obtain ⟨u, s, rfl, -, U, hU⟩ := kView_item hv
  have hs' : s.isStruct = false := hl
  rw [eS_item _ hs']
  change SubE.Sim T _
    ((if s.isStruct then SubE.hide else .ren (gabsF A ns (.step u s))).comp _ _ _)
  rw [if_neg (by simp [hs'])]
  by_cases hrt : u.rt = .free ns
  · rw [gextF_new hrt, gabsF_new hrt]
    change SubE.Sim T _ ((Subst.toFree _ 0 nt A.gc _).at
      ((VarSymb.root (.bnd 0)).ext (gPath A u.path s)))
    have hat := at_toFree_reroot (eS σ Γt f) nt A.gc
      hnt.root ((VarSymb.root (.bnd 0)).ext (gPath A u.path s))
      (by rw [VarSymb.ext_path]; exact ppath_gPath A u.path s)
    rw [VarSymb.reroot_eq, VarSymb.reroot_eq, VarSymb.ext_path,
      show (VarSymb.root (.bnd 0)).path = [] from rfl, List.nil_append] at hat
    rw [hat]
    exact .refl _
  · rw [gextF_old hrt, gabsF_old hrt]
    change SubE.Sim T _ ((Subst.toFree _ 0 nt A.gc _).at (.step u s))
    rw [Subst.at_nonproj _ hl]
    simp only [Subst.toFree]
    rw [if_neg (fun h => by cases h)]
    rw [kView_insert_old hrt _ _ hkk] at hv
    rw [eS_item _ hs', entOf_mono _ (hf _ T hl hv)]
    exact .refl _

end GArrow

end V12M
