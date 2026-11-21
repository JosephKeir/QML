import QML.QML_v12m_OGFaith
import QML.QML_v12m_TCanonRet

/-!
# QML v12m — the `◇⁰` model on the growing tree: strong T's witnesses

Strong T's laws on the growing tree (docs §12.58, 4d-B), as M2's `TCanonRet`:

* ⭐`og_exists_realHyp`, ⭐`og_exists_necHyp`: `T_dia` (`T_nec`) derives
  `∃c:◇A. ◇⁰ᵀ_c (c.at ≡ t)` (`∃c:□A. c.here ≡ t`), and the world's `∃`-witness property gives a
  Henkin root for it (`WFF.subst_realHyp_single`, `WFF.subst_necHyp_single`).
* ⭐`og_posRet_rden`: the root is realised at the world itself, its content there is its identity
  name (`og_content_self`), the theory has the name `≡` the term (`Proof.optT_eq`), and `≡` is
  identity (`ogfaith`).
* ⭐`og_necRet_rden`: the root's value at the world itself is `c.here` (`collapse_eta`), `≡` the
  term, so equal (`ogfaith`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable {hT : ModalSys.T = true} {hO : ModalSys.Opt = true} {hM₀ : Theory.IsMCS M₀}

/-! ## A witness's content at the world itself is its name (moved from `OGTruth`) -/

omit [ModalSys.NoArrowWit] [Countable σ.FuncSyms] [Countable σ.RelSyms] in
theorem og_sig_readNames {ν : VarSymb → Option VarSymb} {k : ℕ} {Γ₁ Γ₂ : Ctx}
    (h : Ctx.ReadsNames ν k Γ₁ Γ₂) {T : VarType} {p q : Σ b : Ann T, Term σ Γ₁ T b}
    (e : p = q) :
    (⟨_, Term.readNames h p.2⟩ : Σ b, Term σ Γ₂ T b) = ⟨_, Term.readNames h q.2⟩ := by
  subst e
  rfl

/-- An identity name read at the content of its witness's η-expansion is the name. -/
theorem og_readAt_eta {w : BWorld σ} {x : VarSymb} (d : BWorld.IdName hT hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) :
    d.readAt hj (Term.eta x.content d.A (Ctx.ref_diaIn_content (d.decl hj))) =
      ⟨_, Term.eta (.root (.free d.c)) d.A (d.declName hj)⟩ :=
  (og_sig_readNames _ (Term.collapse_eta _ _ _ _)).trans ((Term.readNames_eta _ _ _ _).trans
    (Term.eta_congr (by rw [VarSymb.collapse_content_zero_opt hO,
      VarSymb.readNames_at_named (TCanon.nameAt_self x _)]) _ _ _))

/-- Along the empty path, an identity-present witness's content is its name. -/
theorem og_content_self {t : GW hF M₀} {y : VarSymb} (hp : BWorld.IdPres hT hO (gw hM₀ t) y)
    {j : ℕ} (hj : hp.name.i₀ ≤ j) (hx : ∃ X, (ctxOfE (glat t j)).ref y = some (.VTypeDia X)) :
    ogden hT hO hM₀ t (max j hp.name.i₀) (Ctx.Le.refl _)
        (ogContent (s := t) (P := []) (h := rfl) hp hx
          (Term.eta y.content hp.name.A (Ctx.ref_diaIn_content (hp.name.decl hj)))).2 =
      ogden hT hO hM₀ t j (Ctx.Le.refl _)
        (Term.eta (.root (.free hp.name.c)) hp.name.A (hp.name.declName hj)) := by
  have e : ogContent (s := t) (P := []) (h := rfl) hp hx
      (Term.eta y.content hp.name.A (Ctx.ref_diaIn_content (hp.name.decl hj))) =
      ⟨_, Term.eta (.root (.free hp.name.c)) hp.name.A (hp.name.declName (le_max_right _ _))⟩ := by
    unfold ogContent
    simp only [pTrXK, Term.mono_eta]
    exact og_readAt_eta hp.name (le_max_right _ _)
  rw [ogden_sigma _ e,
    ← Term.mono_eta (gle hM₀ t (le_max_left j hp.name.i₀)) _ _ (hp.name.declName hj),
    ogden_mono]
  exact ogden_congr (Term.eta (.root (.free hp.name.c)) hp.name.A (hp.name.declName hj)) t
    (max j hp.name.i₀) j _ _

/-! ## Strong T's witnesses at a world of the tree -/

/-- ⭐**Strong T's witness in a world**: for every term, a Henkin root realised here by it, by the
    theory's own word (`T_dia`, then the `∃`-witness). -/
theorem og_exists_realHyp (hT : ModalSys.T = true) (hO : ModalSys.Opt = true)
    (hTS : ModalSys.TStrongW = true)
    (s : GW hF M₀) (i : ℕ) {A : VarType} {a : Ann A} (t : Term σ (ctxOfE (glat s i)) A a) :
    ∃ (i' : ℕ) (hi : i ≤ i') (c : ℕ)
      (hc : (ctxOfE (glat s i')).ref (.root (.free c)) = some (.VTypeDia A)),
      WFF.realHyp hT (.root (.free c)) hc (Term.mono ((gw hM₀ s).le hi) t) ∈ (gw hM₀ s).M i' := by
  have hc₀ : (ctxOfE (glat s i)).RootFresh (.free (glat s i).length) := ctxOfE_fresh le_rfl
  set c₀ := (glat s i).length
  set R := WFF.realHyp hT (.root (.free c₀))
    (Ctx.ref_insert_root (ctxOfE (glat s i)) (.free c₀) (.VTypeDia A))
    (Term.weaken hc₀.root (.VTypeDia A) t)
  have hE : (.ex (.VTypeDia A) (WFF.bindFree c₀ hc₀ Ctx.NoSlots.slots (.VTypeDia A) R) :
      WFF σ (ctxOfE (glat s i)) 0) ∈ (gw hM₀ s).M i :=
    BWorld.mem_of_provable (Δ := []) (fun _ h => by simp at h)
      ⟨Proof.T_dia hT hTS A t c₀ hc₀ (Δ := [])
        (.ex_intro _ (Term.eta (.root (.free c₀)) (.VTypeDia A)
            (Ctx.ref_insert_root _ _ _))
          (Proof.conv ((WFF.instantiate_eta_openFree c₀ hc₀ Ctx.NoSlots.slots Ctx.NoSlots.slots
              _).trans (WFF.openFree_bindFree c₀ hc₀ Ctx.NoSlots.slots R)).symm
            (Proof.lookup List.mem_cons_self)))⟩
  obtain ⟨i', hi, c, hc, hmem⟩ := (gw hM₀ s).exW hE
  rw [WFF.instantiate_bindFree ((gw hM₀ s).le hi) c₀ hc₀ _ R,
    WFF.subst_realHyp_single hT hO ((gw hM₀ s).le hi) hc₀ hc t] at hmem
  exact ⟨i', hi, c, hc, hmem⟩

/-- ⭐**NecT's witness in a world**: for every term, a Henkin root `c : □A` with `c.here ≡ t`. -/
theorem og_exists_necHyp (hT : ModalSys.T = true) (hO : ModalSys.Opt = true)
    (hTS : ModalSys.TStrong = true)
    (s : GW hF M₀) (i : ℕ) {A : VarType} {a : Ann A} (t : Term σ (ctxOfE (glat s i)) A a) :
    ∃ (i' : ℕ) (hi : i ≤ i') (c : ℕ)
      (hc : (ctxOfE (glat s i')).ref (.root (.free c)) = some (.VTypeBox A)),
      WFF.necHyp hT hO (.root (.free c)) hc (Term.mono ((gw hM₀ s).le hi) t) ∈
        (gw hM₀ s).M i' := by
  have hc₀ : (ctxOfE (glat s i)).RootFresh (.free (glat s i).length) := ctxOfE_fresh le_rfl
  set c₀ := (glat s i).length
  set R := WFF.necHyp hT hO (.root (.free c₀))
    (Ctx.ref_insert_root (ctxOfE (glat s i)) (.free c₀) (.VTypeBox A))
    (Term.weaken hc₀.root (.VTypeBox A) t)
  have hE : (.ex (.VTypeBox A) (WFF.bindFree c₀ hc₀ Ctx.NoSlots.slots (.VTypeBox A) R) :
      WFF σ (ctxOfE (glat s i)) 0) ∈ (gw hM₀ s).M i :=
    BWorld.mem_of_provable (Δ := []) (fun _ h => by simp at h)
      ⟨Proof.T_nec hT hTS hO A t c₀ hc₀ (Δ := [])
        (.ex_intro _ (Term.eta (.root (.free c₀)) (.VTypeBox A)
            (Ctx.ref_insert_root _ _ _))
          (Proof.conv ((WFF.instantiate_eta_openFree c₀ hc₀ Ctx.NoSlots.slots Ctx.NoSlots.slots
              _).trans (WFF.openFree_bindFree c₀ hc₀ Ctx.NoSlots.slots R)).symm
            (Proof.lookup List.mem_cons_self)))⟩
  obtain ⟨i', hi, c, hc, hmem⟩ := (gw hM₀ s).exW hE
  rw [WFF.instantiate_bindFree ((gw hM₀ s).le hi) c₀ hc₀ _ R,
    WFF.subst_necHyp_single hT hO ((gw hM₀ s).le hi) hc₀ hc t] at hmem
  exact ⟨i', hi, c, hc, hmem⟩

/-! ## The laws on raw objects -/

/-- ⭐**Strong T's law in raw form**: every definable object of a world is the content, at the
    world's own arrow, of a definable possible object. -/
theorem og_posRet_rden (hT : ModalSys.T = true) (hTS : ModalSys.TStrongW = true)
    (s : GW hF M₀) {A : VarType} (o : OGRDom hM₀ A s) (ho : OGDefinable hT hO hM₀ A s o) :
    ∃ (p : OGRDom hM₀ (.VTypeDia A) s) (_ : OGDefinable hT hO hM₀ (.VTypeDia A) s p)
      (hm : (⟨s, ⟨grefl hT s⟩⟩ : GAcc hF M₀ s) ∈ p.E), p.c ⟨_, hm⟩ = o := by
  have hk : ModalSys.keepOpt = true := by
    simp [ModalSys.keepOpt, ModalSys.keepOnly, hT, hF, hO]
  obtain ⟨i, a, t, rfl⟩ := ho
  obtain ⟨i', hi, c, hc, hmem⟩ := og_exists_realHyp (hM₀ := hM₀) hT hO hTS s i t
  rw [WFF.realHyp_opt hT hO] at hmem
  have hpres : BWorld.idPresent (σ := σ) hT hO hc ∈ (gw hM₀ s).M i' :=
    BWorld.mem_of_provable (Δ := [_]) (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hmem)
      ⟨Proof.K_opt hO .ident _ _ (Δ₁ := []) (Δ₂ := []) (φ := .top) .top_intro⟩
  have hs : BWorld.IdPres hT hO (gw hM₀ s) (.root (.free c)) := ⟨i', A, hc, hpres⟩
  set d := hs.name with hd
  have hiK : i' ≤ max i' d.i₀ := le_max_left _ _
  have hjK : d.i₀ ≤ max i' d.i₀ := le_max_right _ _
  set K := max i' d.i₀
  have hcK : (ctxOfE (glat s K)).ref (.root (.free c)) = some (.VTypeDia A) :=
    ((gw hM₀ s).le hiK).ref hc
  have hA : d.A = A := by
    have h₁ : (ctxOfE (glat s K)).ref (.root (.free c)) = some (.VTypeDia d.A) := d.decl hjK
    rw [hcK] at h₁
    cases h₁
    rfl
  -- the name `≡` the term, at `K`
  have hn := (BWorld.mem_lift (w := gw hM₀ s) hjK).mp d.nameSent_mem
  rw [og_nameSent_mono, Term.mono_eta] at hn
  have hr : TCanon.nameSent hT hO hc (Term.mono ((gw hM₀ s).le hi) t) ∈ (gw hM₀ s).M i' := hmem
  have hrK := (BWorld.mem_lift (w := gw hM₀ s) hiK).mp hr
  rw [og_nameSent_mono, Term.mono_mono] at hrK
  refine ⟨ogden hT hO hM₀ s K (Ctx.Le.refl _) (Term.eta (.root (.free c)) (.VTypeDia A) hcK),
    ogdefinable_den _ _,
    (ogden_diatm_mem (Ctx.Le.refl _) _ ⟨A, hcK⟩ (Term.eta _ A (Ctx.ref_diaIn_content hcK)) s
      (grefl hT s) [] rfl).mpr hs, ?_⟩
  change (ogden hT hO hM₀ s K (Ctx.Le.refl _) (Term.diatm (.root (.free c)) ⟨A, hcK⟩
    (Term.eta _ A (Ctx.ref_diaIn_content hcK)))).c _ = _
  rw [ogden_diatm_cont (Ctx.Le.refl _) _ ⟨A, hcK⟩ _ s (grefl hT s) [] rfl _, Term.mono_refl]
  subst hA
  refine (og_content_self _ hjK _).trans ?_
  have hE : (eqH hO d.A (Term.eta (.root (.free d.c)) d.A (d.declName hjK))
      (Term.mono ((gw hM₀ s).le (hi.trans hiK)) t) : WFF σ _ 0) ∈ (gw hM₀ s).M K :=
    BWorld.mem_of_provable (w := gw hM₀ s) (Δ := [_, _])
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hψ
        · exact hn
        · rw [List.mem_singleton.mp hψ]
          exact hrK)
      ⟨Proof.optT_eq hO _ _ _ _⟩
  refine (ogfaith hT hO hk d.A s K _ _ hE).trans ?_
  rw [ogden_mono]
  exact ogden_congr t s K i _ _

/-- ⭐**NecT's law in raw form**: every definable object of a world is the value, at the world's
    own arrow, of a definable necessary object. -/
theorem og_necRet_rden (hT : ModalSys.T = true) (hTS : ModalSys.TStrong = true)
    (s : GW hF M₀) {A : VarType} (o : OGRDom hM₀ A s) (ho : OGDefinable hT hO hM₀ A s o) :
    ∃ (n : OGRDom hM₀ (.VTypeBox A) s) (_ : OGDefinable hT hO hM₀ (.VTypeBox A) s n),
      n ⟨s, ⟨grefl hT s⟩⟩ = o := by
  have hk : ModalSys.keepOpt = true := by
    simp [ModalSys.keepOpt, ModalSys.keepOnly, hT, hF, hO]
  obtain ⟨i, a, t, rfl⟩ := ho
  obtain ⟨i', hi, c, hc, hmem⟩ := og_exists_necHyp (hM₀ := hM₀) hT hO hTS s i t
  have hcol : (VarSymb.root (.free c)).inner.collapse 0 = .step (.root (.free c)) .here := by
    cases hko : ModalSys.keepOnly
    · rw [VarSymb.inner_box hko]
      simp [VarSymb.collapse, Step.isProj]
    · rw [VarSymb.inner_keepOnly hko]
      simp [VarSymb.collapse, Step.isProj]
  refine ⟨ogden hT hO hM₀ s i' (Ctx.Le.refl _) (Term.eta (.root (.free c)) (.VTypeBox A) hc),
    ogdefinable_den _ _, ?_⟩
  change ogden hT hO hM₀ s i' (Ctx.Le.refl _)
    (.boxtm (Term.eta (VarSymb.root (.free c)).inner A (Ctx.ref_inner hc))) ⟨s, ⟨grefl hT s⟩⟩ = _
  rw [ogden_boxtm_path (Ctx.Le.refl _) _ s (grefl hT s) [] rfl (Or.inr hT)]
  change ogden hT hO hM₀ s i' (Ctx.Le.refl _) (Term.mono _ (Term.collapse
    (Ctx.collapses_boxIn_self hT _) (Term.mono _ (Term.eta _ A (Ctx.ref_inner hc))))) = _
  rw [Term.mono_eta, ogden_mono]
  refine (ogden_sigma _ ((Term.collapse_eta _ _ A _).trans
    (Term.eta_congr hcol A _ (Ctx.ref_here_of hT hc)))).trans ?_
  refine (ogden_congr _ s i' i' _ (Ctx.Le.refl _)).trans ?_
  refine (ogfaith hT hO hk A s i' _ _ hmem).trans ?_
  rw [ogden_mono]
  exact ogden_congr t s i' i _ _

end GArrow

end V12M
