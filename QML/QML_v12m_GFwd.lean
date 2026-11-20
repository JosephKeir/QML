import QML.QML_v12m_GLocal
import QML.QML_v12m_GEntry
import QML.QML_v12m_GEdgeWit
import QML.QML_v12m_BNetStep

/-!
# QML v12m — the growing tree: nodes and an edge's data

A node of the growing tree is a list of **entries** (`GNodeSt`: declared roots and witness roots,
docs §12.57) and a theory over its context `ctxOfE l`; it grows by suffixes (`GGrows`).  An edge
commits the parent's entries oldest first (`nextE`, `suffix_nextE`): a declaration by a fresh
realisation, a witness root by nothing, since no view sees a context's own witnesses
(`Ctx.Le.kView_addWit`, ⭐`GTransfer.addWit`, ⭐`FwdData.wit`).  What an edge commits, and that
its transfer survives growth at either end: split from `QML_v12m_GNet.lean`, so that a step along
the root's self-edge (`QML_v12m_GLoopStep.lean`) can be stated below the network.
-/

namespace V12M

-- The network translates views into flat languages, which have no witnesses: `NoArrowWit` is a
-- scope assumption (no arrow witnesses: `Opt` off, or T and 4 with it; docs §12.55, §12.56)
set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature}

/-! ## Nodes -/

/-- A node of the growing tree under construction: its entries and its theory. -/
structure GNodeSt (σ : Signature) where
  l : List Entry
  M : Set (WFF σ (ctxOfE l) 0)

/-- `t'` extends `t`: its entries continue `t`'s, and its theory contains `t`'s. -/
structure GGrows (t t' : GNodeSt σ) : Prop where
  suf : t.l <:+ t'.l
  sub : ∀ φ ∈ t.M, WFF.mono (ctxOfE_le_of_suffix suf) φ ∈ t'.M

theorem GGrows.refl (t : GNodeSt σ) : GGrows t t :=
  ⟨List.suffix_refl _, fun φ h => by rwa [WFF.mono_refl]⟩

theorem GGrows.trans {t t' t'' : GNodeSt σ} (h₁ : GGrows t t') (h₂ : GGrows t' t'') :
    GGrows t t'' :=
  ⟨h₁.suf.trans h₂.suf, fun φ h => by
    have := h₂.sub _ (h₁.sub φ h)
    rwa [WFF.mono_mono] at this⟩

omit [ModalSys] [ModalSys.NoArrowWit] in
/-- The entry after a committed part `cl` of `l`. -/
def nextE (l cl : List Entry) : Entry := l.reverse.getD cl.length (.decl .VTypeOne)

omit [ModalSys] [ModalSys.NoArrowWit] in
theorem suffix_nextE {l cl : List Entry} (h : cl <:+ l) (hlt : cl.length < l.length) :
    (nextE l cl :: cl) <:+ l := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨e', A, rfl⟩ : ∃ e' A, e = e' ++ [A] := by
    rcases List.eq_nil_or_concat e with he | ⟨e', A, he⟩
    · subst he
      simp at hlt
    · exact ⟨e', A, by rw [he, List.concat_eq_append]⟩
  have hA : nextE (e' ++ [A] ++ cl) cl = A := by
    simp [nextE, List.getD_eq_getElem?_getD]
  rw [hA]
  exact ⟨e', by simp⟩

/-! ## Transfers survive growth -/

/-- A growing target keeps the transfer. -/
theorem GTransfer.mono_tgt {Γ : Ctx} {M : Set (WFF σ Γ 0)} {Γs : Ctx} [Γs.Flat]
    {hle : Γs.Le Γ} {k : Option VarSymb} {hk : KDecl Γs k} {Γt Γt' : Ctx} [Γt.Flat] [Γt'.Flat]
    (h : Γt.Le Γt') {N : Set (WFF σ Γt 0)}
    {N' : Set (WFF σ Γt' 0)} (hN : ∀ φ ∈ N, WFF.mono h φ ∈ N')
    {f : VarSymb → LEnt σ} {hf : EntOk (Γs.kView k) Γt f}
    (htr : GTransfer M Γs hle k hk N f hf) : GTransfer M Γs hle k hk N' f (hf.le h) := by
  intro ψ hψ
  have h' := hN _ (htr ψ hψ)
  rw [WFF.mono_subst] at h'
  rwa [WFF.subst_congr _ _ _ (ok_eS_kView (hf.le h)) _ (coh_eS_kView (hf.le h)) _ _
    (sim_eS_mono h hf) ψ] at h'

/-- A source growing conservatively keeps the transfer. -/
theorem GTransfer.mono_src {Γ Γ' : Ctx} (h : Γ.Le Γ') {M : Set (WFF σ Γ 0)}
    (hM : Theory.IsMCS M) {M' : Set (WFF σ Γ' 0)} (hM' : Theory.IsMCS M')
    (hsub : ∀ φ ∈ M, WFF.mono h φ ∈ M') {Γs : Ctx} [Γs.Flat] {hle : Γs.Le Γ}
    {k : Option VarSymb} {hk : KDecl Γs k} {Γt : Ctx} [Γt.Flat]
    {N : Set (WFF σ Γt 0)} {f : VarSymb → LEnt σ}
    {hf : EntOk (Γs.kView k) Γt f} (htr : GTransfer M Γs hle k hk N f hf) :
    GTransfer M' Γs (hle.trans h) k hk N f hf := by
  intro ψ hψ
  refine htr ψ (mem_of_mono_mem h hM hM' hsub ?_)
  rwa [WFF.mono_mono]

omit [ModalSys.NoArrowWit] in
/-- An entry map typing a view types a view no larger. -/
theorem EntOk.of_le {Γ Γ' Δ : Ctx} {g : VarSymb → LEnt σ} (hg : EntOk Γ Δ g) (h : Γ'.Le Γ) :
    EntOk Γ' Δ g := fun v T hl hv => hg v T hl (h.ty v T hv)

/-- ⭐**Committing a witness root keeps the transfer**: no view sees it, so the edge's map is
    unchanged. -/
theorem GTransfer.addWit {Γ : Ctx} {M : Set (WFF σ Γ 0)} {Γs : Ctx} [Γs.Flat] {n : ℕ}
    {X : VarType} (hn : Γs.RootFresh (.free n)) {hle : (Γs.addWit n X).Le Γ}
    {k : Option VarSymb} {hk : KDecl Γs k} {Γt : Ctx} [Γt.Flat] {N : Set (WFF σ Γt 0)}
    {f : VarSymb → LEnt σ} {hf : EntOk (Γs.kView k) Γt f}
    (htr : GTransfer M Γs ((Ctx.le_addWit hn X).trans hle) k hk N f hf) :
    GTransfer M (Γs.addWit n X) hle k (kDecl_mono (Ctx.le_addWit hn X) hk) N f
      (hf.of_le (Ctx.Le.kView_addWit Γs n X k hk.kind)) := by
  intro ψ' hψ'
  have h₁ : (Γs.kView k).Le ((Γs.addWit n X).kView k) := (Ctx.le_addWit hn X).kView k
  have h₂ := Ctx.Le.kView_addWit Γs n X k hk.kind
  have e₁ : WFF.mono h₁ (WFF.mono h₂ ψ') = ψ' := by
    rw [WFF.mono_mono]
    exact WFF.mono_refl _ _
  have hm := htr (WFF.mono h₂ ψ') (by
    rw [← e₁, ← mono_kBox (Ctx.le_addWit hn X) k hk, WFF.mono_mono] at hψ'
    exact hψ')
  rw [← e₁, WFF.subst_mono h₁ _ _ _ Ctx.NoSlots.slots]
  exact hm

/-! ## The transfer of a `□`-edge with witnesses -/

omit [ModalSys.NoArrowWit] in
/-- ⭐**The necessity transfer of a `□`-edge with witnesses**: whatever the source
    `□`-necessitates about its committed part `Γs`, the target says of the images, the view's
    witnesses at their witness roots. -/
def GTransferW {Γ : Ctx} (M : Set (WFF σ Γ 0)) (Γs : Ctx) [Γs.Flat] (hle : Γs.Le Γ) {Γt : Ctx}
    [Γt.Flat] (N : Set (WFF σ Γt 0)) (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ)
    (hf : EntOk Γs.boxIn Γt f) (hw : WitOkE Γs Γt fw) : Prop :=
  ∀ ψ : WFF σ Γs.boxIn 0, WFF.mono hle (WFF.box (Γ := Γs) ψ) ∈ M →
    WFF.subst (eIdxW f fw) (eSW σ Γt f fw) (ok_eSW hf hw) (coh_eSW hf hw)
      Ctx.NoSlots.slots Ctx.NoSlots.slots ψ ∈ N

omit [ModalSys.NoArrowWit] in
theorem witOkE_le {Γs Γt Γt' : Ctx} {fw : VarSymb → ℕ} (hw : WitOkE Γs Γt fw) (hle : Γt.Le Γt') :
    WitOkE Γs Γt' fw := fun y X hy => hle.wit _ _ (hw y X hy)

omit [ModalSys.NoArrowWit] in
/-- A growing target keeps the edge substitution with witnesses, up to agreement. -/
theorem sim_eSW_mono {Γ : Ctx} [Γ.Flat] {Δ Δ' : Ctx} (h : Δ.Le Δ') {g : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} (hg : EntOk Γ.boxIn Δ g) :
    Subst.Sim Γ.boxIn ((eSW σ Δ g fw).mono h) (eSW σ Δ' g fw) := by
  refine Subst.sim_of (fun v T hl hv => ?_) fun _ _ _ _ => .refl _
  obtain ⟨u, s, rfl, -, -⟩ := boxIn_item hv
  change SubE.Sim T (SubE.mono h (eS σ Δ g (.step u s))) (eS σ Δ' g (.step u s))
  rw [eS_item g hl, eS_item g hl, entOf_mono h (hg _ T hl hv)]
  exact .refl _

omit [ModalSys.NoArrowWit] in
/-- A growing target keeps the transfer. -/
theorem GTransferW.mono_tgt {Γ : Ctx} {M : Set (WFF σ Γ 0)} {Γs : Ctx} [Γs.Flat]
    {hle : Γs.Le Γ} {Γt Γt' : Ctx} [Γt.Flat] [Γt'.Flat] (h : Γt.Le Γt') {N : Set (WFF σ Γt 0)}
    {N' : Set (WFF σ Γt' 0)} (hN : ∀ φ ∈ N, WFF.mono h φ ∈ N')
    {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ} {hf : EntOk Γs.boxIn Γt f}
    {hw : WitOkE Γs Γt fw} (htr : GTransferW M Γs hle N f fw hf hw) :
    GTransferW M Γs hle N' f fw (hf.le h) (witOkE_le hw h) := by
  intro ψ hψ
  have h' := hN _ (htr ψ hψ)
  rw [WFF.mono_subst] at h'
  rwa [WFF.subst_congr _ _ _ (ok_eSW (hf.le h) (witOkE_le hw h)) _
    (coh_eSW (hf.le h) (witOkE_le hw h)) _ _ (sim_eSW_mono h hf) ψ] at h'

omit [ModalSys.NoArrowWit] in
/-- A source growing conservatively keeps the transfer. -/
theorem GTransferW.mono_src {Γ Γ' : Ctx} (h : Γ.Le Γ') {M : Set (WFF σ Γ 0)}
    (hM : Theory.IsMCS M) {M' : Set (WFF σ Γ' 0)} (hM' : Theory.IsMCS M')
    (hsub : ∀ φ ∈ M, WFF.mono h φ ∈ M') {Γs : Ctx} [Γs.Flat] {hle : Γs.Le Γ} {Γt : Ctx}
    [Γt.Flat] {N : Set (WFF σ Γt 0)} {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ}
    {hf : EntOk Γs.boxIn Γt f} {hw : WitOkE Γs Γt fw} (htr : GTransferW M Γs hle N f fw hf hw) :
    GTransferW M' Γs (hle.trans h) N f fw hf hw := by
  intro ψ hψ
  refine htr ψ (mem_of_mono_mem h hM hM' hsub ?_)
  rwa [WFF.mono_mono]

omit [ModalSys.NoArrowWit] in
/-- A witness map fitting a view fits it with a witness root of the source added (no view sees
    a context's own witness roots). -/
theorem WitOkE.addWit {Γs Γt : Ctx} {fw : VarSymb → ℕ} (hw : WitOkE Γs Γt fw) (n : ℕ)
    (X : VarType) : WitOkE (Γs.addWit n X) Γt fw := fun y Y hy =>
  hw y Y ((Ctx.Le.kView_addWit Γs n X none kindOk_none).wit y Y hy)

omit [ModalSys.NoArrowWit] in
/-- ⭐**Committing a witness root keeps the transfer with witnesses.** -/
theorem GTransferW.addWit {Γ : Ctx} {M : Set (WFF σ Γ 0)} {Γs : Ctx} [Γs.Flat] {n : ℕ}
    {X : VarType} (hn : Γs.RootFresh (.free n)) {hle : (Γs.addWit n X).Le Γ} {Γt : Ctx}
    [Γt.Flat] {N : Set (WFF σ Γt 0)} {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ}
    {hf : EntOk Γs.boxIn Γt f} {hw : WitOkE Γs Γt fw}
    (htr : GTransferW M Γs ((Ctx.le_addWit hn X).trans hle) N f fw hf hw) :
    GTransferW M (Γs.addWit n X) hle N f fw
      (hf.of_le (Ctx.Le.kView_addWit Γs n X none kindOk_none)) (hw.addWit n X) := by
  intro ψ' hψ'
  have h₁ : (Γs.kView none).Le ((Γs.addWit n X).kView none) := (Ctx.le_addWit hn X).kView none
  have h₂ := Ctx.Le.kView_addWit Γs n X none kindOk_none
  have e₁ : WFF.mono h₁ (WFF.mono h₂ ψ') = ψ' := by
    rw [WFF.mono_mono]
    exact WFF.mono_refl _ _
  have hm := htr (WFF.mono h₂ ψ') (by
    have e₂ : WFF.mono (Ctx.le_addWit hn X) (WFF.box (Γ := Γs) (WFF.mono h₂ ψ')) =
        WFF.box (Γ := Γs.addWit n X) ψ' := by
      change WFF.box (WFF.mono h₁ (WFF.mono h₂ ψ')) = _
      rw [e₁]
    rw [← WFF.mono_mono (Ctx.le_addWit hn X) hle, e₂]
    exact hψ')
  rw [← e₁, WFF.subst_mono h₁ _ _ _ Ctx.NoSlots.slots]
  exact hm

/-- ⭐**The bridge**: without arrow witnesses, a `□`-edge's transfer along `eSW` is its transfer
    along `eS` (the view has no witnesses, so the two substitutions agree). -/
theorem gTransferW_iff {Γ : Ctx} {M : Set (WFF σ Γ 0)} {Γs : Ctx} [Γs.Flat] {hle : Γs.Le Γ}
    {Γt : Ctx} [Γt.Flat] {N : Set (WFF σ Γt 0)} {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ}
    {hf : EntOk Γs.boxIn Γt f} (hw : WitOkE Γs Γt fw) :
    GTransferW M Γs hle N f fw hf hw ↔ GTransfer M Γs hle none (kDecl_none _) N f hf := by
  have e : ∀ ψ : WFF σ Γs.boxIn 0,
      WFF.subst (eIdxW f fw) (eSW σ Γt f fw) (ok_eSW hf hw) (coh_eSW hf hw)
        Ctx.NoSlots.slots Ctx.NoSlots.slots ψ =
      WFF.subst (eIdx f) (eS σ Γt f) (ok_eS_kView (k := none) hf) (coh_eS_kView (k := none) hf)
        Ctx.NoSlots.slots Ctx.NoSlots.slots ψ := fun ψ =>
    WFF.subst_congr _ _ _ _ _ _ _ _ (Subst.sim_of (θ := eSW σ Γt f fw) (θ' := eS σ Γt f)
      (fun v T _ _ => .refl _) (hwit := by kview_nowit)) ψ
  exact ⟨fun h ψ hψ => (e ψ) ▸ h ψ hψ, fun h ψ hψ => (e ψ).symm ▸ h ψ hψ⟩

theorem witOkE_noArrow (Γs Γt : Ctx) (fw : VarSymb → ℕ) : WitOkE Γs Γt fw :=
  fun _ _ h => (kView_wit_absurd (k := none) h).elim

/-! ## Edges -/

omit [ModalSys.NoArrowWit] in
theorem _root_.V12M.ModalSys.noArrowWit_of (h : ModalSys.arrowWit = false) :
    ModalSys.NoArrowWit :=
  ⟨fun hO => by
    have h' := h
    simp only [ModalSys.arrowWit, hO, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_false] at h'
    exact h'⟩

/-- The `□_k` transfer of an edge without arrow witnesses, along `eS` (`GTransfer`), with the
    absence of arrow witnesses as data. -/
def GTransferO {Γ : Ctx} (M : Set (WFF σ Γ 0)) (Γs : Ctx) [Γs.Flat] (hle : Γs.Le Γ) {Γt : Ctx}
    [Γt.Flat] (N : Set (WFF σ Γt 0)) (f : VarSymb → LEnt σ) (k : Option VarSymb)
    (hk : KDecl Γs k) (hf : EntOk (Γs.kView k) Γt f) : Prop :=
  GTransfer M Γs hle k hk N f hf

omit [ModalSys.NoArrowWit] in
/-- ⭐**An edge's transfer, by kind**: a `□`-edge along `eSW` (its witnesses at the witness roots
    `fw`); a `◇_x`-edge, made only without arrow witnesses, along `eS`. -/
def GTransferK {Γ : Ctx} (M : Set (WFF σ Γ 0)) (Γs : Ctx) [Γs.Flat] (hle : Γs.Le Γ) {Γt : Ctx}
    [Γt.Flat] (N : Set (WFF σ Γt 0)) (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) :
    (k : Option VarSymb) → KDecl Γs k → EntOk (Γs.kView k) Γt f → Prop
  | none, _, hf => ∃ hw : WitOkE Γs Γt fw, GTransferW M Γs hle N f fw hf hw
  | some x, hk, hf => ∃ ha : ModalSys.arrowWit = false,
      @GTransferO _ (ModalSys.noArrowWit_of ha) σ Γ M Γs _ hle Γt _ N f (some x) hk hf

/-- An edge without arrow witnesses (along `eS` at either kind). -/
def FwdDataE (tp tk : GNodeSt σ) (k : Option VarSymb) (cl : List Entry)
    (f : VarSymb → LEnt σ) : Prop :=
  ∃ (hsuf : cl <:+ tp.l) (hk : KDecl (ctxOfE cl) k)
    (hf : EntOk ((ctxOfE cl).kView k) (ctxOfE tk.l) f),
    GTransfer tp.M (ctxOfE cl) (ctxOfE_le_of_suffix hsuf) k hk tk.M f hf

omit [ModalSys.NoArrowWit] in
/-- ⭐An edge from `tp` to `tk` of kind `k`: `tp`'s entries `cl` are committed by the item map
    `f`, the `□` view's witnesses at the child's witness roots `fw`, with `□_k` transfer
    (`GTransferK`). -/
def FwdData (tp tk : GNodeSt σ) (k : Option VarSymb) (cl : List Entry)
    (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) : Prop :=
  ∃ (hsuf : cl <:+ tp.l) (hk : KDecl (ctxOfE cl) k)
    (hf : EntOk ((ctxOfE cl).kView k) (ctxOfE tk.l) f),
    GTransferK tp.M (ctxOfE cl) (ctxOfE_le_of_suffix hsuf) tk.M f fw k hk hf

/-- ⭐**The bridge, for edges**: without arrow witnesses, an edge's data are the old ones, at any
    witness map. -/
theorem FwdData.ofE {tp tk : GNodeSt σ} {k : Option VarSymb} {cl : List Entry}
    {f : VarSymb → LEnt σ} (h : FwdDataE tp tk k cl f) (fw : VarSymb → ℕ) :
    FwdData tp tk k cl f fw := by
  obtain ⟨hsuf, hk, hf, htr⟩ := h
  refine ⟨hsuf, hk, hf, ?_⟩
  cases k with
  | none => exact ⟨witOkE_noArrow _ _ fw, (gTransferW_iff _).mpr htr⟩
  | some x => exact ⟨ModalSys.arrowWit_false, htr⟩

theorem FwdData.toE {tp tk : GNodeSt σ} {k : Option VarSymb} {cl : List Entry}
    {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ} (h : FwdData tp tk k cl f fw) :
    FwdDataE tp tk k cl f := by
  obtain ⟨hsuf, hk, hf, htr⟩ := h
  refine ⟨hsuf, hk, hf, ?_⟩
  cases k with
  | none =>
      obtain ⟨hw, htr⟩ := htr
      exact (gTransferW_iff hw).mp htr
  | some x =>
      obtain ⟨_, htr⟩ := htr
      exact htr

omit [ModalSys.NoArrowWit] in
theorem FwdData.grow_tgt {tp tk tk' : GNodeSt σ} {k : Option VarSymb} {cl : List Entry}
    {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ} (h : FwdData tp tk k cl f fw) (hg : GGrows tk tk') :
    FwdData tp tk' k cl f fw := by
  obtain ⟨hsuf, hk, hf, htr⟩ := h
  refine ⟨hsuf, hk, hf.le (ctxOfE_le_of_suffix hg.suf), ?_⟩
  cases k with
  | none =>
      obtain ⟨hw, htr⟩ := htr
      exact ⟨_, GTransferW.mono_tgt _ hg.sub htr⟩
  | some x =>
      obtain ⟨ha, htr⟩ := htr
      haveI := ModalSys.noArrowWit_of ha
      exact ⟨ha, GTransfer.mono_tgt _ hg.sub htr⟩

omit [ModalSys.NoArrowWit] in
theorem FwdData.grow_src {tp tp' tk : GNodeSt σ} {k : Option VarSymb} {cl : List Entry}
    {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ} (hp : Theory.IsMCS tp.M)
    (hp' : Theory.IsMCS tp'.M) (h : FwdData tp tk k cl f fw) (hg : GGrows tp tp') :
    FwdData tp' tk k cl f fw := by
  obtain ⟨hsuf, hk, hf, htr⟩ := h
  refine ⟨hsuf.trans hg.suf, hk, hf, ?_⟩
  cases k with
  | none =>
      obtain ⟨hw, htr⟩ := htr
      exact ⟨hw, GTransferW.mono_src (ctxOfE_le_of_suffix hg.suf) hp hp' hg.sub htr⟩
  | some x =>
      obtain ⟨ha, htr⟩ := htr
      haveI := ModalSys.noArrowWit_of ha
      exact ⟨ha, GTransfer.mono_src (ctxOfE_le_of_suffix hg.suf) hp hp' hg.sub htr⟩

omit [ModalSys.NoArrowWit] in
/-- ⭐**An edge commits a witness entry by nothing.** -/
theorem FwdData.wit {tp tk : GNodeSt σ} {k : Option VarSymb} {cl : List Entry}
    {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ} {X : VarType} (h : FwdData tp tk k cl f fw)
    (hsuf : (.wit X :: cl) <:+ tp.l) : FwdData tp tk k (.wit X :: cl) f fw := by
  obtain ⟨_, hk, hf, htr⟩ := h
  have hn : (ctxOfE cl).RootFresh (.free cl.length) := ctxOfE_fresh le_rfl
  refine ⟨hsuf, kDecl_mono (Ctx.le_addWit hn X) hk,
    hf.of_le (Ctx.Le.kView_addWit _ _ X k hk.kind), ?_⟩
  cases k with
  | none =>
      obtain ⟨hw, htr⟩ := htr
      exact ⟨hw.addWit _ X, GTransferW.addWit (hle := ctxOfE_le_of_suffix hsuf) hn htr⟩
  | some x =>
      obtain ⟨ha, htr⟩ := htr
      haveI := ModalSys.noArrowWit_of ha
      exact ⟨ha, GTransfer.addWit (hle := ctxOfE_le_of_suffix hsuf) hn htr⟩

/-- Growing an edge without arrow witnesses, through the bridge. -/
theorem FwdDataE.grow_tgt {tp tk tk' : GNodeSt σ} {k : Option VarSymb} {cl : List Entry}
    {f : VarSymb → LEnt σ} (h : FwdDataE tp tk k cl f) (hg : GGrows tk tk') :
    FwdDataE tp tk' k cl f :=
  ((FwdData.ofE h fun _ => 0).grow_tgt hg).toE

theorem FwdDataE.grow_src {tp tp' tk : GNodeSt σ} {k : Option VarSymb} {cl : List Entry}
    {f : VarSymb → LEnt σ} (hp : Theory.IsMCS tp.M) (hp' : Theory.IsMCS tp'.M)
    (h : FwdDataE tp tk k cl f) (hg : GGrows tp tp') : FwdDataE tp' tk k cl f :=
  ((FwdData.ofE h fun _ => 0).grow_src hp hp' hg).toE

theorem FwdDataE.wit {tp tk : GNodeSt σ} {k : Option VarSymb} {cl : List Entry}
    {f : VarSymb → LEnt σ} {X : VarType} (h : FwdDataE tp tk k cl f)
    (hsuf : (.wit X :: cl) <:+ tp.l) : FwdDataE tp tk k (.wit X :: cl) f :=
  ((FwdData.ofE h fun _ => 0).wit hsuf).toE

end GArrow

end V12M
