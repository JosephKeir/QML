import QML.QML_v12m_GEntries
import QML.QML_v12m_BDia

/-!
# QML v12m — the growing tree: the local steps

`BArrow`'s local steps (`QML_v12m_BLocal.lean`, `QML_v12m_BDia.lean`) for the growing tree, over
item maps and for either kind of edge at once (`Ctx.kView`): an edge of kind `none` translates the
`□` view and transfers `□`, one of kind `some x` (a child made for `◇_x`) translates the `◇_x`
view and transfers `□_x` (`kBox`).

* `GTransfer`: an edge's **necessity transfer** — whatever the source `□_k`-necessitates about its
  first variables (those with images), the target says of their images.
* ⭐`grealise_consistent`: the target stays consistent when the source's next variable gets a
  fresh realisation (`gextF`): `□_k ψ` gives `□_k ∃y. ψ̃(y)` about the older variables only
  (`instantiate_gtup_gabs`), the transfer puts `∃y. ψ̃'(y)` into the target, and its Henkin
  witness is the realisation (`subst_gext_gabs`).
-/

namespace V12M

-- The network translates views into flat languages, which have no witnesses: `NoArrowWit` is a
-- scope assumption (no arrow witnesses: `Opt` off, or T and 4 with it; docs §12.55, §12.56)
set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature}

/-! ## The necessity of an edge -/

/-- The witness of an edge's view, if any, is a declared possible address, and the kind is one
    the network makes (`KindOk`: a `◇_x` child only with `keepOpt` off). -/
structure KDecl (Γ : Ctx) (k : Option VarSymb) : Prop where
  decl : ∀ x, k = some x → ∃ X, Γ.ref x = some (.VTypeDia X)
  kind : KindOk k

instance {Γ : Ctx} {k : Option VarSymb} :
    CoeFun (KDecl Γ k) (fun _ => ∀ x, k = some x → ∃ X, Γ.ref x = some (.VTypeDia X)) :=
  ⟨KDecl.decl⟩

omit [ModalSys.NoArrowWit] in
theorem kDecl_none (Γ : Ctx) : KDecl Γ none := ⟨fun _ h => (nomatch h), kindOk_none⟩

/-- `kok` also reads the kind off a declared edge in context. -/
macro_rules | `(tactic| kok) => `(tactic| exact KDecl.kind ‹_›)

omit [ModalSys.NoArrowWit] in
theorem kDecl_mono {Γ Γ' : Ctx} (h : Γ.Le Γ') {k : Option VarSymb} (hk : KDecl Γ k) :
    KDecl Γ' k := ⟨fun x e => by
  obtain ⟨X, hX⟩ := hk x e
  exact ⟨X, h.ref hX⟩, hk.kind⟩

theorem kOld_of_kDeclC {Γ : Ctx} {n : ℕ} (hn : Γ.RootFresh (.free n)) {k : Option VarSymb}
    (hk : KDecl Γ k) : KOld k n := ⟨fun x e => by
  obtain ⟨X, hX⟩ := hk x e
  subst e
  exact (kOld_someC hn hX hk.kind).old x rfl, hk.kind⟩

theorem kOld_of_kDeclE {l : List Entry} {k : Option VarSymb} (hk : KDecl (ctxOfE l) k) :
    KOld k l.length :=
  kOld_of_kDeclC (ctxOfE_fresh le_rfl) hk

theorem kOld_of_kDecl {l : List VarType} {k : Option VarSymb} (hk : KDecl (ctxOf l) k) :
    KOld k l.length :=
  kOld_of_kDeclC (ctxOf_fresh le_rfl) hk

/-- ⭐The necessity of an edge's kind: `□`, or `□_x` for a child made for `◇_x`. -/
def kBox {Γ : Ctx} {d : ℕ} : (k : Option VarSymb) → KDecl Γ k → WFF σ (Γ.kView k) d →
    WFF σ Γ d
  | none, _, φ => .box φ
  | some x, hk, φ => WFF.boxx x (hk x rfl) φ

theorem mono_kBox {Γ Γ' : Ctx} (h : Γ.Le Γ') {d : ℕ} :
    ∀ (k : Option VarSymb) (hk : KDecl Γ k) (φ : WFF σ (Γ.kView k) d),
      WFF.mono h (kBox k hk φ) = kBox k (kDecl_mono h hk) (WFF.mono (h.kView k) φ)
  | none, _, _ => rfl
  | some _, _, _ => rfl

/-- `□_k` distributes over a derivation in the edge's view. -/
def Proof.kBoxK {Γ : Ctx} : (k : Option VarSymb) → (hk : KDecl Γ k) →
    {Δ : List (WFF σ (Γ.kView k) 0)} → {φ : WFF σ (Γ.kView k) 0} →
    Proof σ (Γ.kView k) Δ φ → Proof σ Γ (Δ.map (kBox k hk)) (kBox k hk φ)
  | none, _, Δ, _, p => Proof.K_box (Δ := Δ) p
  | some x, hk, _, _, p => Proof.boxxK (hk x rfl) p

omit [ModalSys.NoArrowWit] in
theorem kBox_and_mem {Γ : Ctx} [Γ.Presented] {M : Set (WFF σ Γ 0)} (hM : Theory.IsMCS M)
    {Γ₀ : Ctx} (hle : Γ₀.Le Γ) {k : Option VarSymb} (hk : KDecl Γ₀ k)
    {ψ₁ ψ₂ : WFF σ (Γ₀.kView k) 0}
    (h₁ : WFF.mono hle (kBox k hk ψ₁) ∈ M) (h₂ : WFF.mono hle (kBox k hk ψ₂) ∈ M) :
    WFF.mono hle (kBox k hk (ψ₁.and ψ₂)) ∈ M := by
  cases k with
  | none => exact box_and_mem hM hle h₁ h₂
  | some x => exact boxx_and_mem hM hle (hk x rfl) h₁ h₂

omit [ModalSys.NoArrowWit] in
theorem kBox_top_mem {Γ : Ctx} [Γ.Presented] {M : Set (WFF σ Γ 0)} (hM : Theory.IsMCS M)
    {Γ₀ : Ctx} (hle : Γ₀.Le Γ) {k : Option VarSymb} (hk : KDecl Γ₀ k) :
    WFF.mono hle (kBox k hk (.top : WFF σ (Γ₀.kView k) 0)) ∈ M := by
  cases k with
  | none => exact box_top_mem hM hle
  | some x => exact boxx_top_mem hM hle (hk x rfl)

/-! ## Necessity transfer -/

/-- ⭐The necessity transfer of an edge of kind `k` from a context `Γ` whose committed part `Γs`
    has images in `Γt` by the item map `f`: whatever the source `□_k`-necessitates about it, the
    target says of the images. -/
def GTransfer {Γ : Ctx} (M : Set (WFF σ Γ 0)) (Γs : Ctx) [Γs.Flat] (hle : Γs.Le Γ)
    (k : Option VarSymb) (hk : KDecl Γs k) {Γt : Ctx} [Γt.Flat]
    (N : Set (WFF σ Γt 0)) (f : VarSymb → LEnt σ)
    (hf : EntOk (Γs.kView k) Γt f) : Prop :=
  ∀ ψ : WFF σ (Γs.kView k) 0,
    WFF.mono hle (kBox k hk ψ) ∈ M →
    WFF.subst (eIdx f) (eS σ Γt f) (ok_eS_kView hf hk.kind) (coh_eS_kView hf hk.kind)
      Ctx.NoSlots.slots Ctx.NoSlots.slots ψ ∈ N

/-! ## Realising the next variable -/

/-- The edge's item map extended by the source's next variable, applied to a formula. -/
noncomputable abbrev gextArrow (hF : ModalSys.Four = true) {k : Option VarSymb} {A : VarType}
    {Γs Γt : Ctx} [Γs.Flat] [Γt.Flat] {ns nt : ℕ} (hns : Γs.RootFresh (.free ns))
    (hnt : Γt.RootFresh (.free nt)) (hk : KDecl Γs k) {f : VarSymb → LEnt σ}
    (hf : EntOk (Γs.kView k) Γt f) (ψ : WFF σ ((Γs.insert (.free ns) A).kView k) 0) :
    WFF σ (Γt.insert (.free nt) A.gc) 0 :=
  WFF.subst (eIdx (gextF f A ns nt))
    (eS σ (Γt.insert (.free nt) A.gc) (gextF f A ns nt))
    (ok_eS_kView (itemOk_gextF hF hnt (kOld_of_kDeclC hns hk) hf hk.kind) hk.kind)
    (coh_eS_kView (itemOk_gextF hF hnt (kOld_of_kDeclC hns hk) hf hk.kind) hk.kind)
    Ctx.NoSlots.slots Ctx.NoSlots.slots ψ

/-- One necessity of the source about its next variable is consistent with the target. -/
theorem grealise_one (hF : ModalSys.Four = true) {Γ : Ctx} [Γ.Presented]
    {M : Set (WFF σ Γ 0)} (hM : Theory.IsMCS M) {A : VarType} {Γs Γt : Ctx} [Γs.Flat]
    [Γt.Presented] [Γt.Flat] {ns nt : ℕ} (hns : Γs.RootFresh (.free ns))
    (hnt : Γt.RootFresh (.free nt))
    (hle : (Γs.insert (.free ns) A).Le Γ) {N : Set (WFF σ Γt 0)} (hN : Theory.IsMCS N)
    {k : Option VarSymb} (hk : KDecl Γs k) {f : VarSymb → LEnt σ}
    (hf : EntOk (Γs.kView k) Γt f)
    (htr : GTransfer M Γs ((Ctx.le_insert hns.root A).trans hle) k hk N f hf)
    {ψ : WFF σ ((Γs.insert (.free ns) A).kView k) 0}
    (hψ : WFF.mono hle (kBox k (kDecl_mono (Ctx.le_insert hns.root A) hk) ψ) ∈ M) :
    Theory.Consistent (WFF.mono (Ctx.le_insert hnt.root A.gc) '' N ∪
      {gextArrow hF hns hnt hk hf ψ}) := by
  have hko := kOld_of_kDeclC hns hk
  have hk' := kDecl_mono (Ctx.le_insert hns.root A) hk
  -- `□_k ψ` gives `□_k ∃y. ψ̃(y)`, about the older variables only.
  have hex : WFF.mono ((Ctx.le_insert hns.root A).trans hle)
      (kBox k hk (.ex A.gc (gabs hF k A Γs ns hko ψ))) ∈ M := by
    refine hM.closed ⟨[WFF.mono hle (kBox k hk' ψ)], fun x hx => by
      rw [List.mem_singleton.mp hx]; exact hψ, ?_⟩
    have h := Provable.monoCtx (Δs := [kBox k hk' ψ]) hle
      ⟨Proof.kBoxK k hk' (Δ := [ψ]) (Proof.ex_intro A.gc
        (Term.mono (Ctx.le_boxIn_kView _ k)
          (gtup hF (.root (.free ns)) A (Ctx.ref_insert_root Γs (.free ns) A)))
        (Proof.conv (instantiate_gtup_gabs hF k A Γs ns hns hko ψ).symm
          (Proof.lookup List.mem_cons_self)))⟩
    have e : WFF.mono (Ctx.le_insert hns.root A)
        (kBox k hk (.ex A.gc (gabs hF k A Γs ns hko ψ))) =
        kBox k hk' (.ex A.gc (WFF.mono (gabsCtx_le k A hns) (gabs hF k A Γs ns hko ψ))) :=
      mono_kBox _ k hk _
    rw [← WFF.mono_mono (Ctx.le_insert hns.root A) hle, e]
    exact h
  -- The transfer puts the existential into the target, and its witness realises `ψ`.
  have hN' := htr _ hex
  have hsub := subst_gext_gabs hF hnt hko hf ψ
  rw [← WFF.instantiate_toFree (eS σ Γt f) (ok_eS_kView hf) (coh_eS_kView hf)
      Ctx.NoSlots.slots Ctx.NoSlots.slots nt hnt A.gc Ctx.NoSlots.slots
      (gabs hF k A Γs ns hko ψ), WFF.instantiate_eta_openFree _ hnt
      Ctx.NoSlots.slots] at hsub
  change _ ∈ N at hN'
  have hc := henkin_consistent hN.1 (Theory.Derives.of_mem hN') hnt
  rw [show gextArrow hF hns hnt hk hf ψ = _ from hsub]
  exact hc

/-- ⭐**Realising the next variable along an edge.**  Everything the source `□_k`-necessitates
    about its variables up to the next one is consistent with the target, the next one's items
    going to a fresh variable of its `gc` type. -/
theorem grealise_consistent (hF : ModalSys.Four = true) {Γ : Ctx} [Γ.Presented]
    {M : Set (WFF σ Γ 0)} (hM : Theory.IsMCS M) {A : VarType} {Γs Γt : Ctx} [Γs.Flat]
    [Γt.Presented] [Γt.Flat] {ns nt : ℕ} (hns : Γs.RootFresh (.free ns))
    (hnt : Γt.RootFresh (.free nt))
    (hle : (Γs.insert (.free ns) A).Le Γ) {N : Set (WFF σ Γt 0)} (hN : Theory.IsMCS N)
    {k : Option VarSymb} (hk : KDecl Γs k) {f : VarSymb → LEnt σ}
    (hf : EntOk (Γs.kView k) Γt f)
    (htr : GTransfer M Γs ((Ctx.le_insert hns.root A).trans hle) k hk N f hf) :
    Theory.Consistent (WFF.mono (Ctx.le_insert hnt.root A.gc) '' N ∪
      {φ | ∃ ψ, WFF.mono hle (kBox k (kDecl_mono (Ctx.le_insert hns.root A) hk) ψ) ∈ M ∧
        φ = gextArrow hF hns hnt hk hf ψ}) := by
  rintro ⟨L, hL, p⟩
  obtain ⟨ψ, hψ, hder⟩ := list_reduce
    (fun ψ => WFF.mono hle (kBox k (kDecl_mono (Ctx.le_insert hns.root A) hk) ψ) ∈ M)
    (kBox_top_mem hM hle _) (fun h₁ h₂ => kBox_and_mem hM hle _ h₁ h₂)
    (gextArrow hF hns hnt hk hf) (fun _ _ => rfl)
    (WFF.mono (Ctx.le_insert hnt.root A.gc) '' N) L (fun δ hδ => (hL δ hδ).imp id id)
  exact grealise_one hF hM hns hnt hle hN hk hf htr hψ (derives_of_derives hder p)

end GArrow

end V12M
