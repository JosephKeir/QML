import QML.QML_v12m_GLocal
import QML.QML_v12m_GEntry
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

/-! ## Edges -/

/-- ⭐An edge from `tp` to `tk` of kind `k`: `tp`'s entries `cl` are committed by the item map
    `f`, with `□_k` transfer. -/
def FwdData (tp tk : GNodeSt σ) (k : Option VarSymb) (cl : List Entry)
    (f : VarSymb → LEnt σ) : Prop :=
  ∃ (hsuf : cl <:+ tp.l) (hk : KDecl (ctxOfE cl) k)
    (hf : EntOk ((ctxOfE cl).kView k) (ctxOfE tk.l) f),
    GTransfer tp.M (ctxOfE cl) (ctxOfE_le_of_suffix hsuf) k hk tk.M f hf

theorem FwdData.grow_tgt {tp tk tk' : GNodeSt σ} {k : Option VarSymb} {cl : List Entry}
    {f : VarSymb → LEnt σ} (h : FwdData tp tk k cl f) (hg : GGrows tk tk') :
    FwdData tp tk' k cl f := by
  obtain ⟨hsuf, hk, hf, htr⟩ := h
  exact ⟨hsuf, hk, hf.le (ctxOfE_le_of_suffix hg.suf), GTransfer.mono_tgt _ hg.sub htr⟩

theorem FwdData.grow_src {tp tp' tk : GNodeSt σ} {k : Option VarSymb} {cl : List Entry}
    {f : VarSymb → LEnt σ} (hp : Theory.IsMCS tp.M) (hp' : Theory.IsMCS tp'.M)
    (h : FwdData tp tk k cl f) (hg : GGrows tp tp') : FwdData tp' tk k cl f := by
  obtain ⟨hsuf, hk, hf, htr⟩ := h
  exact ⟨hsuf.trans hg.suf, hk, hf,
    GTransfer.mono_src (ctxOfE_le_of_suffix hg.suf) hp hp' hg.sub htr⟩

/-- ⭐**An edge commits a witness entry by nothing.** -/
theorem FwdData.wit {tp tk : GNodeSt σ} {k : Option VarSymb} {cl : List Entry}
    {f : VarSymb → LEnt σ} {X : VarType} (h : FwdData tp tk k cl f)
    (hsuf : (.wit X :: cl) <:+ tp.l) : FwdData tp tk k (.wit X :: cl) f := by
  obtain ⟨_, hk, hf, htr⟩ := h
  have hn : (ctxOfE cl).RootFresh (.free cl.length) := ctxOfE_fresh le_rfl
  exact ⟨hsuf, kDecl_mono (Ctx.le_addWit hn X) hk,
    hf.of_le (Ctx.Le.kView_addWit _ _ X k hk.kind),
    GTransfer.addWit (hle := ctxOfE_le_of_suffix hsuf) hn htr⟩

end GArrow

end V12M
