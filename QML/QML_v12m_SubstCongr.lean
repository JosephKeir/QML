import QML.QML_v12m_SubstF

/-!
# QML v12m — substitution depends only on its entries, up to η

`Term.eta w T` is the η-expansion of an address `w : T` (`pair`, `boxtm`, `diatm` down to base
addresses).  An entry `ren w` and the term entry `tm (eta w T)` substitute identically
(`SubE.Sim`).  Main result: substituting with two substitutions whose entries agree up to η at
every visible address gives the same result, whatever their annotation maps (`WFF.subst_congr`).

Under T, the `here` component of an η-expanded necessary address is the η-expansion of its `here`
address (`Term.collapse_eta`), so η-agreement survives the `here` projection.
-/

namespace V12M

/-! ## η-expansion -/

variable [ModalSys]

def Ann.eta : VarSymb → (T : VarType) → Ann T
  | _, .Var => .var
  | _, .VTypeOne => .one
  | w, .VTypeProd A B => .prod (Ann.eta (.step w .fst) A) (Ann.eta (.step w .snd) B)
  | w, .VTypeBox A => .box (Ann.eta w.inner A)
  | w, .VTypeDia A => .dia w (Ann.eta w.content A)

/-- With `keepOpt` off a possible name's η-annotation has content `w.dia`. -/
theorem Ann.eta_dia (w : VarSymb) (A : VarType)
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    Ann.eta w (.VTypeDia A) = .dia w (Ann.eta (.step w .dia) A) := by
  change Ann.dia w (Ann.eta w.content A) = _
  rw [VarSymb.content_dia hk]

/-- `Ann.eta_dia` with the hypothesis first, to rewrite with. -/
theorem Ann.eta_dia_of (hk : ModalSys.keepOpt = false) (w : VarSymb) (A : VarType) :
    Ann.eta w (.VTypeDia A) = .dia w (Ann.eta (.step w .dia) A) :=
  Ann.eta_dia w A hk

namespace Ctx

theorem ref_fst_of {Γ : Ctx} {w : VarSymb} {A B : VarType}
    (h : Γ.ref w = some (.VTypeProd A B)) : Γ.ref (.step w .fst) = some A := by
  rw [Ctx.ref_step_proj _ _ rfl, h]
  rfl

theorem ref_snd_of {Γ : Ctx} {w : VarSymb} {A B : VarType}
    (h : Γ.ref w = some (.VTypeProd A B)) : Γ.ref (.step w .snd) = some B := by
  rw [Ctx.ref_step_proj _ _ rfl, h]
  rfl

theorem ref_here_of {Γ : Ctx} (hT : ModalSys.T = true) {w : VarSymb} {A : VarType}
    (h : Γ.ref w = some (.VTypeBox A)) : Γ.ref (.step w .here) = some A := by
  rw [Ctx.ref_step_proj _ _ rfl, h]
  simp only [Option.bind_some, VarType.step, hT, if_true]

theorem ref_boxIn_of {Γ : Ctx} (hk : ModalSys.keepOnly = false) {w : VarSymb} {A : VarType}
    (h : Γ.ref w = some (.VTypeBox A)) : Γ.boxIn.ref (.step w .box) = some A := by
  rw [Ctx.ref_nonproj _ (rfl : (VarSymb.step w .box).lastProj = false)]
  exact Ctx.boxIn_box_of hk h

end Ctx

/-- ⭐The η-expansion of a reachable address. -/
def Term.eta {σ : Signature} : {Γ : Ctx} → (w : VarSymb) → (T : VarType) →
    Γ.ref w = some T → Term σ Γ T (Ann.eta w T)
  | _, w, .Var, h => .var w h
  | _, _, .VTypeOne, _ => .unit
  | _, w, .VTypeProd A B, h =>
      .pair (Term.eta (.step w .fst) A (Ctx.ref_fst_of h))
        (Term.eta (.step w .snd) B (Ctx.ref_snd_of h))
  | _, w, .VTypeBox A, h => .boxtm (Term.eta w.inner A (Ctx.ref_inner h))
  | _, w, .VTypeDia A, h => .diatm w ⟨A, h⟩ (Term.eta w.content A (Ctx.ref_diaIn_content h))

theorem Term.mono_eta {σ : Signature} : ∀ {Γ Γ' : Ctx} (hle : Γ.Le Γ') (w : VarSymb)
    (T : VarType) (h : Γ.ref w = some T),
    Term.mono hle (Term.eta (σ := σ) w T h) = Term.eta w T (hle.ref h)
  | _, _, _, _, .Var, _ => rfl
  | _, _, _, _, .VTypeOne, _ => rfl
  | _, _, hle, w, .VTypeProd A B, h => by
      change Term.pair (Term.mono hle (Term.eta _ A _)) (Term.mono hle (Term.eta _ B _)) = _
      rw [Term.mono_eta hle _ A, Term.mono_eta hle _ B]
      rfl
  | _, _, hle, w, .VTypeBox A, h => by
      change Term.boxtm (Term.mono hle.boxIn (Term.eta _ A _)) = _
      rw [Term.mono_eta hle.boxIn _ A]
      rfl
  | _, _, hle, w, .VTypeDia A, h => by
      change Term.diatm w _ (Term.mono (hle.diaIn w) (Term.eta _ A _)) = _
      rw [Term.mono_eta (hle.diaIn w) _ A]
      rfl

/-! ## Terms packed with their annotations -/

section Sig

variable {σ : Signature}

theorem sig_pair {Γ : Ctx} {A B : VarType} {a a' : Ann A} {b b' : Ann B}
    {s : Term σ Γ A a} {s' : Term σ Γ A a'} {t : Term σ Γ B b} {t' : Term σ Γ B b'}
    (h₁ : (⟨a, s⟩ : Σ c, Term σ Γ A c) = ⟨a', s'⟩)
    (h₂ : (⟨b, t⟩ : Σ c, Term σ Γ B c) = ⟨b', t'⟩) :
    (⟨_, Term.pair s t⟩ : Σ c, Term σ Γ (.VTypeProd A B) c) = ⟨_, Term.pair s' t'⟩ := by
  cases h₁
  cases h₂
  rfl

theorem sig_boxtm {Γ : Ctx} {A : VarType} {a a' : Ann A} {s : Term σ Γ.boxIn A a}
    {s' : Term σ Γ.boxIn A a'} (h : (⟨a, s⟩ : Σ c, Term σ Γ.boxIn A c) = ⟨a', s'⟩) :
    (⟨_, Term.boxtm s⟩ : Σ c, Term σ Γ (.VTypeBox A) c) = ⟨_, Term.boxtm s'⟩ := by
  cases h
  rfl

theorem sig_diatm {Γ : Ctx} {A : VarType} {x : VarSymb}
    {hx hx' : ∃ X, Γ.ref x = some (.VTypeDia X)} {a a' : Ann A} {s : Term σ (Γ.diaIn x) A a}
    {s' : Term σ (Γ.diaIn x) A a'} (h : (⟨a, s⟩ : Σ c, Term σ (Γ.diaIn x) A c) = ⟨a', s'⟩) :
    (⟨_, Term.diatm x hx s⟩ : Σ c, Term σ Γ (.VTypeDia A) c) = ⟨_, Term.diatm x hx' s'⟩ := by
  cases h
  rfl

/-- Substituting a possible term whose witness's image is known. -/
theorem Term.subst_diatm_sig {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) {v : VarSymb}
    (hv : ∃ X, Γ.ref v = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (t : Term σ (Γ.diaIn v) A a) {y : VarSymb} (hy : ι v = y)
    (hw : (θ.at v).idxAlong [] = y) (hθd : Subst.Ok (Γ.diaIn v) (θ.dia v y))
    (hcd : Subst.Coh ι (Γ.diaIn v) (θ.dia v y)) (hy' : ∃ X, Δ.ref y = some (.VTypeDia X)) :
    (⟨_, Term.subst ι θ hθ hc (Term.diatm v hv t)⟩ : Σ c, Term σ Δ (.VTypeDia A) c) =
      ⟨_, Term.diatm y hy' (Term.subst ι (θ.dia v y) hθd hcd t)⟩ := by
  subst hy
  rfl

/-- Substituting into equal terms, annotations included: the outer annotation follows the inner
    one, so the equation has to be moved as a `Sigma` rather than rewritten. -/
theorem sig_subst {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) {T : VarType} {a a' : Ann T} {t : Term σ Γ T a} {t' : Term σ Γ T a'}
    (h : (⟨a, t⟩ : Σ c, Term σ Γ T c) = ⟨a', t'⟩) :
    (⟨_, Term.subst ι θ hθ hc t⟩ : Σ c, Term σ Δ T c) = ⟨_, Term.subst ι θ hθ hc t'⟩ := by
  cases h
  rfl

theorem SubE.tm_eq_of_sig {Δ : Ctx} {T : VarType} {a a' : Ann T} {t : Term σ Δ T a}
    {t' : Term σ Δ T a'} (h : (⟨a, t⟩ : Σ c, Term σ Δ T c) = ⟨a', t'⟩) :
    SubE.tm t = SubE.tm t' := by
  cases h
  rfl

theorem Term.eta_congr {Γ : Ctx} {w w' : VarSymb} (e : w = w') (T : VarType)
    (h : Γ.ref w = some T) (h' : Γ.ref w' = some T) :
    (⟨_, Term.eta (σ := σ) w T h⟩ : Σ b, Term σ Γ T b) = ⟨_, Term.eta w' T h'⟩ := by
  subst e
  rfl

/-- With `keepOpt` off a possible name's η-expansion has content `x.dia` (`VarSymb.content`). -/
theorem Term.sig_eta_dia {Γ : Ctx} {x : VarSymb} {X : VarType} (hx : Γ.ref x = some (.VTypeDia X))
    (hk : ModalSys.keepOpt = false := by keepopt_off) :
    (⟨_, Term.eta (σ := σ) x (.VTypeDia X) hx⟩ : Σ b, Term σ Γ (.VTypeDia X) b) =
      ⟨_, Term.diatm x ⟨X, hx⟩ (Term.eta (x.step .dia) X (Ctx.ref_diaIn_of hx hk))⟩ := by
  have key : ∀ (e : VarSymb) (_ : e = .step x .dia) (h : (Γ.diaIn x).ref e = some X),
      (⟨_, Term.diatm (σ := σ) x ⟨X, hx⟩ (Term.eta e X h)⟩ : Σ b, Term σ Γ (.VTypeDia X) b) =
        ⟨_, Term.diatm x ⟨X, hx⟩ (Term.eta (x.step .dia) X (Ctx.ref_diaIn_of hx hk))⟩ := by
    intro e he _
    subst he
    rfl
  exact key _ (VarSymb.content_dia hk) _

end Sig

/-- Collapsing an η-expansion expands the collapsed address. -/
theorem Term.collapse_eta {σ : Signature} : ∀ {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Ctx.Collapses k Γ₁ Γ₂)
    (w : VarSymb) (T : VarType) (hw : Γ₁.ref w = some T),
    (⟨_, Term.collapse h (Term.eta (σ := σ) w T hw)⟩ : Σ b, Term σ Γ₂ T b) =
      ⟨_, Term.eta (w.collapse k) T (h w T hw)⟩
  | _, _, _, _, _, .Var, _ => rfl
  | _, _, _, _, _, .VTypeOne, _ => rfl
  | _, _, _, h, w, .VTypeProd A B, hw =>
      sig_pair
        ((Term.collapse_eta h (.step w .fst) A (Ctx.ref_fst_of hw)).trans
          (Term.eta_congr (VarSymb.collapse_proj (s := .fst) rfl) A _ _))
        ((Term.collapse_eta h (.step w .snd) B (Ctx.ref_snd_of hw)).trans
          (Term.eta_congr (VarSymb.collapse_proj (s := .snd) rfl) B _ _))
  | _, _, _, h, w, .VTypeBox A, hw =>
      sig_boxtm ((Term.collapse_eta h.boxIn w.inner A (Ctx.ref_inner hw)).trans
        (Term.eta_congr (VarSymb.inner_collapse_succ w _) A _ _))
  | _, _, _, h, w, .VTypeDia A, hw =>
      sig_diatm ((Term.collapse_eta (h.diaIn w) w.content A (Ctx.ref_diaIn_content hw)).trans
        (Term.eta_congr (VarSymb.collapse_content_succ w) A _ _))

/-- Under T, the `here` component of an η-expanded necessary address. -/
theorem SubE.proj_here_eta {σ : Signature} {Δ : Ctx} (hT : ModalSys.T = true) {w : VarSymb}
    {A : VarType} (hw : Δ.ref w = some (.VTypeBox A)) :
    (SubE.tm (Term.eta (σ := σ) w (.VTypeBox A) hw)).proj .here =
      SubE.tm (Term.eta (.step w .here) A (Ctx.ref_here_of hT hw)) := by
  change (SubE.tm (Term.boxtm (Term.eta (σ := σ) w.inner A (Ctx.ref_inner hw)))).proj .here = _
  rw [SubE.proj_boxtm_here _ hT]
  exact SubE.tm_eq_of_sig ((Term.collapse_eta _ _ A _).trans
    (Term.eta_congr (VarSymb.inner_collapse_zero w) A _ _))

/-- Shifting an η-expansion expands the shifted address. -/
theorem Term.shift_eta {σ : Signature} : ∀ {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Ctx.Shifts k Γ₁ Γ₂)
    (w : VarSymb) (T : VarType) (hw : Γ₁.ref w = some T),
    (⟨_, Term.shift h (Term.eta (σ := σ) w T hw)⟩ : Σ b, Term σ Γ₂ T b) =
      ⟨_, Term.eta (w.shift k) T (h w T hw)⟩
  | _, _, _, _, _, .Var, _ => rfl
  | _, _, _, _, _, .VTypeOne, _ => rfl
  | _, _, _, h, w, .VTypeProd A B, hw =>
      sig_pair
        ((Term.shift_eta h (.step w .fst) A (Ctx.ref_fst_of hw)).trans
          (Term.eta_congr (VarSymb.shift_proj (s := .fst) rfl) A _ _))
        ((Term.shift_eta h (.step w .snd) B (Ctx.ref_snd_of hw)).trans
          (Term.eta_congr (VarSymb.shift_proj (s := .snd) rfl) B _ _))
  | _, _, _, h, w, .VTypeBox A, hw =>
      sig_boxtm ((Term.shift_eta h.boxIn w.inner A (Ctx.ref_inner hw)).trans
        (Term.eta_congr (VarSymb.inner_shift_succ w _) A _ _))
  | _, _, _, h, w, .VTypeDia A, hw =>
      sig_diatm ((Term.shift_eta (h.diaIn w) w.content A (Ctx.ref_diaIn_content hw)).trans
        (Term.eta_congr (VarSymb.shift_content_succ w _) A _ _))

/-- Under 4, the kept component of an η-expanded necessary address. -/
theorem SubE.keepE_eta {σ : Signature} {Δ : Ctx} (hF : ModalSys.Four = true) {w : VarSymb}
    {A : VarType} (hw : Δ.ref w = some (.VTypeBox A)) :
    (SubE.tm (Term.eta (σ := σ) w (.VTypeBox A) hw)).keepE =
      SubE.tm (Term.eta (.step w .keep) (.VTypeBox A) (Ctx.ref_keep_of hF hw)) := by
  change (SubE.tm (Term.boxtm (Term.eta (σ := σ) w.inner A (Ctx.ref_inner hw)))).keepE = _
  rw [SubE.keepE_tm _ hF]
  exact SubE.tm_eq_of_sig (sig_boxtm ((Term.shift_eta _ _ A _).trans
    (Term.eta_congr (VarSymb.inner_shift_zero w) A _ _)))

/-- Under 4, the kept component of an η-expanded possible address. -/
theorem SubE.keepE_eta_dia {σ : Signature} {Δ : Ctx} (hF : ModalSys.Four = true)
 {w : VarSymb} {A : VarType}
    (hw : Δ.ref w = some (.VTypeDia A)) :
    (SubE.tm (Term.eta (σ := σ) w (.VTypeDia A) hw)).keepE =
      SubE.tm (Term.eta (.step w .keep) (.VTypeDia A)
        (Ctx.ref_keep_of' hF hw VarType.keepable_dia)) := by
  change (SubE.tm (Term.diatm (σ := σ) w ⟨A, hw⟩
    (Term.eta w.content A (Ctx.ref_diaIn_content hw)))).keepE = _
  rw [SubE.keepE_dia _ _ _ hF]
  exact SubE.tm_eq_of_sig (sig_diatm ((Term.shift_eta _ _ A _).trans
    (Term.eta_congr (VarSymb.shift_content_zero w) A _ _)))

/-! ## Entries agreeing up to η -/

namespace SubE

variable {σ : Signature} {Δ : Ctx}

inductive Sim : VarType → SubE σ Δ → SubE σ Δ → Prop
  | refl {T : VarType} (e : SubE σ Δ) : Sim T e e
  | eta_ren {T : VarType} (w : VarSymb) (h : Δ.ref w = some T) :
      Sim T (.tm (Term.eta w T h)) (.ren w)
  | ren_eta {T : VarType} (w : VarSymb) (h : Δ.ref w = some T) :
      Sim T (.ren w) (.tm (Term.eta w T h))

theorem Sim.proj_step {U T : VarType} {s : Step} {e e' : SubE σ Δ} (h : Sim U e e')
    (hs : s.isStruct = true) (hst : U.step s = some T) : Sim T (e.proj s) (e'.proj s) := by
  cases s with
  | box => cases hs
  | dia => cases hs
  | keep => cases hs
  | up _ _ => cases hs
  | «at» => cases hs
  | here =>
      cases U <;> try cases hst
      obtain ⟨hT, hAT⟩ := VarType.step_here hst
      subst hAT
      cases h with
      | refl => exact .refl _
      | eta_ren w h =>
          rw [SubE.proj_here_eta hT h]
          exact .eta_ren _ _
      | ren_eta w h =>
          rw [SubE.proj_here_eta hT h]
          exact .ren_eta _ _
  | fst =>
      cases U <;> cases hst
      cases h with
      | refl => exact .refl _
      | eta_ren w h => exact .eta_ren _ (Ctx.ref_fst_of h)
      | ren_eta w h => exact .ren_eta _ (Ctx.ref_fst_of h)
  | snd =>
      cases U <;> cases hst
      cases h with
      | refl => exact .refl _
      | eta_ren w h => exact .eta_ren _ (Ctx.ref_snd_of h)
      | ren_eta w h => exact .ren_eta _ (Ctx.ref_snd_of h)

theorem Sim.unbox {A : VarType} {e e' : SubE σ Δ} (h : Sim (.VTypeBox A) e e') :
    Sim A e.unbox e'.unbox := by
  cases h with
  | refl => exact .refl _
  | eta_ren w h => exact .eta_ren _ (Ctx.ref_inner h)
  | ren_eta w h => exact .ren_eta _ (Ctx.ref_inner h)

theorem Sim.keepE (hF : ModalSys.Four = true) {A : VarType} {e e' : SubE σ Δ}
    (h : Sim (.VTypeBox A) e e') : Sim (.VTypeBox A) e.keepE e'.keepE := by
  cases h with
  | refl => exact .refl _
  | eta_ren w h =>
      rw [SubE.keepE_eta hF h]
      exact .eta_ren _ _
  | ren_eta w h =>
      rw [SubE.keepE_eta hF h]
      exact .ren_eta _ _

theorem Sim.keepE' (hF : ModalSys.Four = true) {T : VarType} (hk : T.keepable = true)
    {e e' : SubE σ Δ} (h : Sim T e e') : Sim T e.keepE e'.keepE := by
  cases T with
  | VTypeBox A => exact h.keepE hF
  | VTypeDia A =>
      cases h with
      | refl => exact .refl _
      | eta_ren w h =>
          rw [SubE.keepE_eta_dia hF h]
          exact .eta_ren _ _
      | ren_eta w h =>
          rw [SubE.keepE_eta_dia hF h]
          exact .ren_eta _ _
  | _ => cases hk

theorem Sim.mono {Δ' : Ctx} (hle : Δ.Le Δ') {T : VarType} {e e' : SubE σ Δ} (h : Sim T e e') :
    Sim T (e.mono hle) (e'.mono hle) := by
  cases h with
  | refl => exact .refl _
  | eta_ren w h =>
      change Sim T (.tm (Term.mono hle (Term.eta w T h))) (.ren w)
      rw [Term.mono_eta]
      exact .eta_ren _ _
  | ren_eta w h =>
      change Sim T (.ren w) (.tm (Term.mono hle (Term.eta w T h)))
      rw [Term.mono_eta]
      exact .ren_eta _ _

theorem Sim.idx {X : VarType} {e e' : SubE σ Δ} (h : Sim (.VTypeDia X) e e') :
    e.idxAlong [] = e'.idxAlong [] := by
  cases h <;> rfl

theorem Sim.toVar {e e' : SubE σ Δ} (h : Sim .Var e e') (he : e.OkRef .Var)
    (he' : e'.OkRef .Var) : e.toVar he = e'.toVar he' := by
  cases h <;> rfl

theorem Sim.diaBody (hk : ModalSys.keepOpt = false) {X : VarType} {ιx : VarSymb}
    {e e' : SubE σ Δ} (h : Sim (.VTypeDia X) e e') (hw : e.idxAlong [] = ιx) :
    Sim X (e.diaBody ιx) (e'.diaBody ιx) := by
  have key : ∀ (w : VarSymb) (h : Δ.ref w = some (.VTypeDia X)),
      (SubE.tm (Term.eta (σ := σ) w (.VTypeDia X) h)).diaBody w =
        SubE.tm (Term.eta (.step w .dia) X (Ctx.ref_diaIn_of h hk)) := by
    intro w h
    rw [show (SubE.tm (Term.eta (σ := σ) w (.VTypeDia X) h)).diaBody w =
      SubE.tm (Term.mono (Ctx.Le.refl _) (Term.eta w.content X (Ctx.ref_diaIn_content h)))
      from dif_pos rfl, Term.mono_eta]
    exact SubE.tm_eq_of_sig (Term.eta_congr (VarSymb.content_dia hk) X _ _)
  cases h with
  | refl => exact .refl _
  | eta_ren w h =>
      have hw' : w = ιx := hw
      subst hw'
      rw [key w h]
      exact .eta_ren _ _
  | ren_eta w h =>
      have hw' : w = ιx := hw
      subst hw'
      rw [key w h]
      exact .ren_eta _ _

theorem Sim.atBody (hT : ModalSys.T = true) (hO : ModalSys.Opt = true) {X : VarType}
    {z : VarSymb} {e e' : SubE σ Δ} (h : Sim (.VTypeDia X) e e') (hw : e.idxAlong [] = z) :
    Sim X (e.atBody z) (e'.atBody z) := by
  have key : ∀ (w : VarSymb) (h : Δ.ref w = some (.VTypeDia X)),
      (SubE.tm (Term.eta (σ := σ) w (.VTypeDia X) h)).atBody w =
        SubE.tm (Term.eta (.step w .at) X
          ((Ctx.ref_nonproj _ rfl).trans (Ctx.optInT_content (Ctx.witT_of hT hO h)))) := by
    intro w h
    change (if hc : ModalSys.T = true ∧ ModalSys.Opt = true ∧ w = w then
      SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' hc ⟨X, h⟩)
        (Term.eta w.content X (Ctx.ref_diaIn_content h))) else .hide) = _
    rw [dif_pos ⟨hT, hO, rfl⟩]
    exact SubE.tm_eq_of_sig ((Term.collapse_eta _ _ X _).trans
      (Term.eta_congr (VarSymb.collapse_content_zero_opt hO w) X _ _))
  cases h with
  | refl => exact .refl _
  | eta_ren w h =>
      have hw' : w = z := hw
      subst hw'
      rw [key w h]
      exact .eta_ren _ _
  | ren_eta w h =>
      have hw' : w = z := hw
      subst hw'
      rw [key w h]
      exact .ren_eta _ _

/-- ⭐Entries agreeing up to η have kept identity contents agreeing up to η (docs §12.53). -/
theorem Sim.keptAt (hk : ModalSys.keepOpt = true) {X : VarType} {ιx : VarSymb}
    {e e' : SubE σ Δ} (h : Sim (.VTypeDia X) e e') (hw : e.idxAlong [] = ιx) :
    Sim X (e.keptAt hk ιx) (e'.keptAt hk ιx) := by
  obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk'
  cases h with
  | refl => exact .refl _
  | eta_ren w h =>
      have hw' : w = ιx := hw
      subst hw'
      unfold SubE.keptAt
      rw [SubE.keepE_eta_dia hF h]
      exact ((Sim.eta_ren (Δ := Δ.boxIn) _ _).atBody (z := .step w .keep) hT hO rfl).mono _
  | ren_eta w h =>
      have hw' : w = ιx := hw
      subst hw'
      unfold SubE.keptAt
      rw [SubE.keepE_eta_dia hF h]
      exact ((Sim.ren_eta (Δ := Δ.boxIn) _ _).atBody (z := .step w .keep) hT hO rfl).mono _

end SubE

namespace WitE

variable {σ : Signature} {Δ : Ctx}

/-- Witness entries agreeing up to η: a witness against its content read through η. -/
inductive Sim : VarType → WitE σ Δ → WitE σ Δ → Prop
  | refl {X : VarType} (e : WitE σ Δ) : Sim X e e
  | eta_ren {X : VarType} (w : VarSymb) (h : (Δ.optIn w).ref (.step w .dia) = some X) :
      Sim X (.tm w (Term.eta (.step w .dia) X h)) (.ren w)
  | ren_eta {X : VarType} (w : VarSymb) (h : (Δ.optIn w).ref (.step w .dia) = some X) :
      Sim X (.ren w) (.tm w (Term.eta (.step w .dia) X h))

theorem Sim.mono {Δ' : Ctx} (hle : Δ.Le Δ') {X : VarType} {e e' : WitE σ Δ} (h : Sim X e e') :
    Sim X (e.mono hle) (e'.mono hle) := by
  cases h with
  | refl => exact .refl _
  | eta_ren w h =>
      change Sim X (.tm w (Term.mono (hle.optIn w) (Term.eta _ X h))) (.ren w)
      rw [Term.mono_eta]
      exact .eta_ren _ _
  | ren_eta w h =>
      change Sim X (.ren w) (.tm w (Term.mono (hle.optIn w) (Term.eta _ X h)))
      rw [Term.mono_eta]
      exact .ren_eta _ _

theorem Sim.idx {X : VarType} {e e' : WitE σ Δ} (h : Sim X e e') :
    e.idxAlong [] = e'.idxAlong [] := by
  cases h <;> rfl

theorem Sim.isWit {X : VarType} {e e' : WitE σ Δ} (h : Sim X e e') : e.isWit = e'.isWit := by
  cases h <;> rfl

theorem Sim.isVal {X : VarType} {e e' : WitE σ Δ} (h : Sim X e e') : e.isVal = e'.isVal := by
  cases h <;> rfl

/-- Optional values agree only when equal. -/
theorem Sim.eq_of_isVal {X : VarType} {e e' : WitE σ Δ} (h : Sim X e e') (hv : e.isVal = true) :
    e = e' := by
  cases h with
  | refl => rfl
  | eta_ren => cases hv
  | ren_eta => cases hv

theorem Sim.optBody {X : VarType} {z : VarSymb} {e e' : WitE σ Δ} (h : Sim X e e')
    (hw : e.idxAlong [] = z) : SubE.Sim X (e.optBody z) (e'.optBody z) := by
  cases h with
  | refl => exact .refl _
  | eta_ren w h =>
      have hw' : w = z := hw
      subst hw'
      rw [show (WitE.tm w (Term.eta (σ := σ) (.step w .dia) X h)).optBody w =
        SubE.tm (Term.mono (Ctx.Le.refl _) (Term.eta (.step w .dia) X h)) from dif_pos rfl,
        Term.mono_eta]
      exact .eta_ren _ _
  | ren_eta w h =>
      have hw' : w = z := hw
      subst hw'
      rw [show (WitE.tm w (Term.eta (σ := σ) (.step w .dia) X h)).optBody w =
        SubE.tm (Term.mono (Ctx.Le.refl _) (Term.eta (.step w .dia) X h)) from dif_pos rfl,
        Term.mono_eta]
      exact .ren_eta _ _

end WitE

/-- The witness entries of entries agreeing up to η agree up to η. -/
theorem SubE.Sim.toWit {σ : Signature} {Δ : Ctx} (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {X : VarType}
    {e e' : SubE σ Δ} (h : SubE.Sim (.VTypeDia X) e e') : WitE.Sim X e.toWit e'.toWit := by
  have key : ∀ (w : VarSymb) (h : Δ.ref w = some (.VTypeDia X)),
      (SubE.tm (Term.eta (σ := σ) w (.VTypeDia X) h)).toWit =
        WitE.tm w (Term.eta (.step w .dia) X
          ((Ctx.le_diaIn_boxIn_optIn hO h hk).ref (Ctx.ref_diaIn_of h hk))) := by
    intro w h
    change (if hO' : ModalSys.Opt = true ∧ ModalSys.keepOpt = false then
      WitE.tm w (Term.mono (Ctx.le_diaIn_boxIn_optIn hO'.1 h hO'.2)
        (Term.eta (σ := σ) w.content X (Ctx.ref_diaIn_content h))) else .hide) = _
    rw [dif_pos ⟨hO, hk⟩, Term.mono_eta]
    have tm_sig : ∀ {a a' : Ann X} {t : Term σ (Δ.boxIn.optIn w) X a}
        {t' : Term σ (Δ.boxIn.optIn w) X a'}, (⟨a, t⟩ : Σ c, Term σ _ X c) = ⟨a', t'⟩ →
        (WitE.tm w t : WitE σ Δ.boxIn) = WitE.tm w t' := by
      intro _ _ _ _ he; cases he; rfl
    exact tm_sig (Term.eta_congr (VarSymb.content_dia hk) X _ _)
  cases h with
  | refl => exact .refl _
  | eta_ren w h =>
      rw [key w h]
      exact .eta_ren _ _
  | ren_eta w h =>
      rw [key w h]
      exact .ren_eta _ _

section EtaRen

variable {σ : Signature}

private theorem toVar_congr' {Δ : Ctx} {e e' : SubE σ Δ} (he : e = e') (h : e.OkRef .Var)
    (h' : e'.OkRef .Var) : e.toVar h = e'.toVar h' := by
  subst he
  rfl

/-- ⭐The η-expansion of an address whose entry is a **renaming** substitutes to the η-expansion of
    the renamed address.  Pointwise in the entry, as `Term.subst_eta_tm` is for a term entry, and so
    usable where a substitution is a renaming only *locally* — at a slot under `Subst.under`, where
    `Subst.IsRen` fails globally and `Term.subst_eta_ren` does not apply.  The entry's shape
    propagates by itself: to projections by `Subst.at`, to `□` by `SubE.unbox`/`SubE.keepE`, and to
    `◇` by
    `SubE.diaBody`, and the witness index is `Subst.Coh`'s. -/
theorem Term.subst_eta_renAt {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) :
    ∀ (T : VarType) (v w : VarSymb) (hv : Γ.ref v = some T) (hw : Δ.ref w = some T),
      θ.at v = .ren w →
      (⟨_, Term.subst ι θ hθ hc (Term.eta v T hv)⟩ : Σ b, Term σ Δ T b) = ⟨_, Term.eta w T hw⟩
  | .Var, v, w, hv, hw, hs => by
      refine congrArg (Sigma.mk _) ?_
      change (θ.at v).toVar (Subst.okRef_at hθ hv) = Term.var w hw
      exact toVar_congr' hs _ hw
  | .VTypeOne, _, _, _, _, _ => rfl
  | .VTypeProd A B, v, w, hv, hw, hs => by
      have hfst : θ.at (.step v .fst) = .ren (.step w .fst) := by
        change (θ.at v).proj .fst = _
        rw [hs]
        rfl
      have hsnd : θ.at (.step v .snd) = .ren (.step w .snd) := by
        change (θ.at v).proj .snd = _
        rw [hs]
        rfl
      exact sig_pair
        (Term.subst_eta_renAt θ hθ hc A (.step v .fst) (.step w .fst)
          (Ctx.ref_fst_of hv) (Ctx.ref_fst_of hw) hfst)
        (Term.subst_eta_renAt θ hθ hc B (.step v .snd) (.step w .snd)
          (Ctx.ref_snd_of hv) (Ctx.ref_snd_of hw) hsnd)
  | .VTypeBox A, v, w, hv, hw, hs => by
      have hin : (θ.box).at v.inner = .ren w.inner := by
        by_cases hk : ModalSys.keepOnly = true
        · rw [VarSymb.inner_keepOnly hk, VarSymb.inner_keepOnly hk]
          change ((θ.at v).keepE).proj .here = _
          rw [hs]
          rfl
        · rw [VarSymb.inner_box (Bool.eq_false_iff.mpr hk)]
          change (θ.at v).unbox = _
          rw [hs]
          rfl
      exact sig_boxtm (Term.subst_eta_renAt θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) A
        v.inner w.inner (Ctx.ref_inner hv) (Ctx.ref_inner hw) hin)
  | .VTypeDia A, v, w, hv, hw, hs => by
      have hwit : ι v = w := by
        have h := hc v _ hv [] (by up_free)
        rw [hs] at h
        exact h.symm
      subst hwit
      have hbody : (θ.dia v (ι v)).at v.content = .ren (ι v).content := by
        by_cases hk : ModalSys.keepOpt = true
        · rw [VarSymb.content_keepOpt hk, VarSymb.content_keepOpt hk, Subst.at_nonproj _ rfl]
          change (if h : ModalSys.keepOpt = true ∧ VarSymb.step v .keep = .step v .keep then
            (θ.at v).keptAt h.1 (ι v) else .hide) = _
          rw [dif_pos ⟨hk, rfl⟩, hs]
          rfl
        · have hk : ModalSys.keepOpt = false := Bool.eq_false_iff.mpr hk
          rw [VarSymb.content_dia hk, VarSymb.content_dia hk, Subst.at_nonproj _ rfl]
          change (if v = v then (θ.at v).diaBody (ι v) else .hide) = _
          rw [if_pos rfl, hs]
          rfl
      exact sig_diatm (hx := ⟨A, hw⟩) (hx' := ⟨A, hw⟩)
        (Term.subst_eta_renAt (θ.dia v (ι v)) (Subst.ok_dia hθ ⟨A, hv⟩ (by rw [hs]; rfl))
          (Subst.coh_dia hθ hc ⟨A, hv⟩) A v.content (ι v).content
          (Ctx.ref_diaIn_content hv) (Ctx.ref_diaIn_content hw) hbody)

end EtaRen

/-! ## Agreement at every reachable address -/

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- Two substitutions agree up to η at every reachable address of `Γ`: all a term reads. -/
def SimT (Γ : Ctx) (θ θ' : Subst σ Δ) : Prop :=
  ∀ v T, Γ.ref v = some T → SubE.Sim T (θ.at v) (θ'.at v)

/-- Two home levels agree over the source's home `G`: both absent, or both present and agreeing
    up to η there (entries and witnesses). -/
def SimLv (G : Ctx) {H : Ctx} : Option (SubstLevel σ H) → Option (SubstLevel σ H) → Prop
  | none, none => True
  | some l, some l' => SimT G l.toSubstA l'.toSubstA ∧
      (ModalSys.Opt = true → ∀ y X, G.wit y = some X → WitE.Sim X (l.wit y) (l'.wit y))
  | _, _ => False

/-- Two substitutions' homes agree above the source's home `G`, level by level, up to the first
    absent level: nothing above an absent level is read (`WFF.subst` through `⇑` there is junk),
    as `HomesFitC` asks nothing there either. -/
def SimHomesC : (G : Ctx) → {o : Option Ctx} → SubstStack σ o → SubstStack σ o → Prop
  | _, none, _, _ => True
  | G@⟨_, _, _, _, none, _⟩, some _, st, st' => SimLv G st.top st'.top
  | G@⟨_, _, _, _, some G₀, _⟩, some _, st, st' =>
      SimLv G st.top st'.top ∧ (st.top.isSome = true → SimHomesC G₀ st.rest st'.rest)
termination_by structural G => G

/-- ⭐**Two substitutions' homes agree** (`⇑` in force; docs §12.67, 3g): at every home level of
    the source, both absent, or both present and agreeing. -/
def SimHomes (Γ : Ctx) (θ θ' : Subst σ Δ) : Prop :=
  ∀ hU : ModalSys.upOn = true,
    match Γ.home with
    | none => True
    | some G => SimHomesC G (θ.home hU) (θ'.home hU)

/-- Two substitutions agree up to η at every reachable address of `Γ`, and (with `Opt` on, the
    only case a witness is read) at every witness of `Γ`.  Their homes are compared apart
    (`SimHomes`, docs §12.67 3g). -/
structure Sim (Γ : Ctx) (θ θ' : Subst σ Δ) : Prop where
  ty : SimT Γ θ θ'
  wit : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → WitE.Sim X (θ.wit y) (θ'.wit y)

instance {Γ : Ctx} {θ θ' : Subst σ Δ} :
    CoeFun (Sim Γ θ θ') (fun _ => ∀ v T, Γ.ref v = some T → SubE.Sim T (θ.at v) (θ'.at v)) :=
  ⟨Sim.ty⟩

instance {Γ : Ctx} {θ θ' : Subst σ Δ} : Coe (Sim Γ θ θ') (SimT Γ θ θ') := ⟨Sim.ty⟩

/-- The witness clause where there is nothing to check: `Opt` off, or the same witness entries. -/
macro "sim_wit" : tactic => `(tactic| first
  | wit_triv
  | exact fun _ _ _ _ => .refl _)

theorem simT_of {Γ : Ctx} {θ θ' : Subst σ Δ}
    (hvis : ∀ v T, v.lastProj = false → Γ v = some T → SubE.Sim T (θ v) (θ' v)) :
    SimT Γ θ θ' := by
  intro v
  induction v with
  | root r => intro T hv; exact hvis _ _ rfl hv
  | step v s ih =>
      intro T hv
      simp only [Ctx.ref] at hv
      simp only [Subst.at]
      split_ifs at hv ⊢ with hs
      · cases hU : Γ.ref v with
        | none => rw [hU] at hv; cases hv
        | some U =>
            rw [hU] at hv
            exact (ih U hU).proj_step hs hv
      · exact hvis _ _ (show (VarSymb.step v s).lastProj = false from Bool.eq_false_iff.mpr hs) hv

theorem sim_of {Γ : Ctx} {θ θ' : Subst σ Δ}
    (hvis : ∀ v T, v.lastProj = false → Γ v = some T → SubE.Sim T (θ v) (θ' v))
    (hwit : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → WitE.Sim X (θ.wit y) (θ'.wit y) := by
      sim_wit) :
    Sim Γ θ θ' :=
  ⟨simT_of hvis, hwit⟩

theorem SimT.congr {Γ : Ctx} {θ₁ θ₂ θ₁' θ₂' : Subst σ Δ} (h₁ : θ₁.ty = θ₁'.ty)
    (h₂ : θ₂.ty = θ₂'.ty) (hs : SimT Γ θ₁ θ₂) : SimT Γ θ₁' θ₂' := by
  intro v T hv
  rw [← at_congr h₁, ← at_congr h₂]
  exact hs v T hv

/-- Into a view, the homes agree where they did, with the level pushed agreeing as the
    substitutions do. -/
theorem simHomes_push {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : Sim Γ θ θ') (hsh : SimHomes Γ θ θ')
    (hU : ModalSys.upOn = true) :
    SimHomesC Γ (SubstStack.push (some ⟨θ.ty, θ.wit⟩) (θ.home hU))
      (SubstStack.push (some ⟨θ'.ty, θ'.wit⟩) (θ'.home hU)) := by
  have hl : SimLv Γ (some (⟨θ.ty, θ.wit⟩ : SubstLevel σ Δ)) (some ⟨θ'.ty, θ'.wit⟩) :=
    ⟨SimT.congr (θ₁ := θ) (θ₂ := θ') rfl rfl hs.ty, hs.wit⟩
  rcases Γ with ⟨_, _, _, _, _ | G₀, _⟩ <;> rcases Δ with ⟨_, _, _, _, _ | _, _⟩
  · exact hl
  · exact hl
  · exact ⟨hl, fun _ => hsh hU⟩
  · exact ⟨hl, fun _ => hsh hU⟩

theorem simT_box {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : SimT Γ θ θ') :
    SimT Γ.boxIn θ.box θ'.box := by
  refine simT_of ?_
  intro v T _ hv
  match v with
  | .step u .box => exact (hs u _ (Ctx.boxIn_step_box hv)).unbox
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep hv
      exact (hs u _ hu).keepE' hF hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem sim_box {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : Sim Γ θ θ') : Sim Γ.boxIn θ.box θ'.box :=
  ⟨simT_box hs.ty, fun hO y _ hy =>
    (hs y _ (Ctx.boxIn_wit.mp hy).2.2).toWit hO (Ctx.boxIn_wit.mp hy).2.1⟩

theorem simHomes_box {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : Sim Γ θ θ') (hsh : SimHomes Γ θ θ') :
    SimHomes Γ.boxIn θ.box θ'.box :=
  fun hU => simHomes_push hs hsh hU

theorem simHomes_dia {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : Sim Γ θ θ') (hsh : SimHomes Γ θ θ')
    (x ιx : VarSymb) : SimHomes (Γ.diaIn x) (θ.dia x ιx) (θ'.dia x ιx) :=
  fun hU => simHomes_push hs hsh hU

theorem simT_dia {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : SimT Γ θ θ') {x ιx : VarSymb}
    (hw : (θ.at x).idxAlong [] = ιx) : SimT (Γ.diaIn x) (θ.dia x ιx) (θ'.dia x ιx) := by
  refine simT_of ?_
  intro v T _ hv
  match v with
  | .step u .dia =>
      obtain ⟨hk, rfl, hx⟩ := Ctx.diaIn_dia hv
      change SubE.Sim _ (if u = u then (θ.at u).diaBody ιx else SubE.hide)
        (if u = u then (θ'.at u).diaBody ιx else SubE.hide)
      rw [if_pos rfl, if_pos rfl]
      exact (hs u _ hx).diaBody hk hw
  | .step u .at =>
      obtain ⟨hk, rfl, hx⟩ := Ctx.diaIn_at hv
      obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
      obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk'
      change SubE.Sim _
        (if h : ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
          (θ.at x).keptAt h.1 ιx else SubE.hide)
        (if h : ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
          (θ'.at x).keptAt h.1 ιx else SubE.hide)
      rw [dif_pos ⟨hk, rfl⟩, dif_pos ⟨hk, rfl⟩]
      exact (hs x _ hx).keptAt hk hw
  | .step u .box => exact (hs u _ (Ctx.boxIn_step_box (Γ := Γ) hv)).unbox.mono _
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep (Γ := Γ) hv
      exact ((hs u _ hu).keepE' hF hk).mono _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

theorem sim_dia {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : Sim Γ θ θ') {x ιx : VarSymb}
    (hw : (θ.at x).idxAlong [] = ιx) : Sim (Γ.diaIn x) (θ.dia x ιx) (θ'.dia x ιx) :=
  ⟨simT_dia hs.ty hw, fun hO y _ hy =>
    ((hs y _ (Ctx.boxIn_wit.mp hy).2.2).toWit hO (Ctx.boxIn_wit.mp hy).2.1).mono
      (Ctx.le_boxIn_diaIn Δ ιx)⟩

theorem sim_under {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : Sim Γ θ θ') {d d' : ℕ} (T : VarType)
    (h : Δ (.root (.bnd d')) = none) :
    Sim (Γ.insert (.bnd d) T) (θ.under d d' T h) (θ'.under d d' T h) := by
  refine sim_of ?_ fun hO y X hy => (hs.wit hO y X hy).mono (Ctx.le_insert h T)
  intro v U hlp hv
  by_cases hvr : v = .root (.bnd d)
  · rw [show θ.under d d' T h v = .ren (.root (.bnd d')) from if_pos hvr,
      show θ'.under d d' T h v = .ren (.root (.bnd d')) from if_pos hvr]
    exact .refl _
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    rw [show θ.under d d' T h v = (θ v).mono (Ctx.le_insert h T) from if_neg hvr,
      show θ'.under d d' T h v = (θ' v).mono (Ctx.le_insert h T) from if_neg hvr]
    have h₁ := hs v U ((Ctx.ref_nonproj Γ hlp).trans hv')
    rw [Subst.at_nonproj θ hlp, Subst.at_nonproj θ' hlp] at h₁
    exact h₁.mono _

theorem sim_optIn {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : Sim Γ θ θ') (hO : ModalSys.Opt = true)
    {y z : VarSymb} {X : VarType} (hy : Γ.wit y = some X) (hw : (θ.wit y).idxAlong [] = z) :
    Sim (Γ.optIn y) (θ.optIn y z) (θ'.optIn y z) := by
  refine sim_of ?_ fun hO' y' X' hy' =>
    (hs.wit hO' y' X' hy').mono (Ctx.le_optIn Δ z)
  intro v U hlp hv
  by_cases hc : v = .step y .dia
  · subst hc
    rw [Ctx.optIn_content hy] at hv
    cases hv
    rw [optIn_content, optIn_content]
    exact (hs.wit hO y X hy).optBody hw
  · rw [Ctx.optIn_ne hc] at hv
    rw [optIn_ne θ z hc, optIn_ne θ' z hc]
    have h₁ := hs v U ((Ctx.ref_nonproj Γ hlp).trans hv)
    rw [Subst.at_nonproj θ hlp, Subst.at_nonproj θ' hlp] at h₁
    exact h₁.mono _

theorem sim_optVal {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : Sim Γ θ θ') (hO : ModalSys.Opt = true)
    {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X) (hv : (θ.wit y).isVal = true) :
    Sim (Γ.optIn y) (θ.optVal y) (θ'.optVal y) := by
  refine sim_of ?_ fun hO' y' X' hy' => hs.wit hO' y' X' hy'
  intro v U hlp hv'
  by_cases hc : v = .step y .dia
  · subst hc
    rw [Ctx.optIn_content hy] at hv'
    cases hv'
    rw [optVal_content, optVal_content, (hs.wit hO y X hy).eq_of_isVal hv]
    exact .refl _
  · rw [Ctx.optIn_ne hc] at hv'
    rw [optVal_ne θ hc, optVal_ne θ' hc]
    have h₁ := hs v U ((Ctx.ref_nonproj Γ hlp).trans hv')
    rw [Subst.at_nonproj θ hlp, Subst.at_nonproj θ' hlp] at h₁
    exact h₁

theorem sim_optInT {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : Sim Γ θ θ') {y z : VarSymb} {X : VarType}
    (hy : Γ.witT y = some X) (hw : (θ.at y).idxAlong [] = z) :
    Sim (Γ.optInT y) (θ.optInT y z) (θ'.optInT y z) := by
  obtain ⟨hT, hO, hr⟩ := Ctx.witT_spec hy
  refine sim_of ?_ fun hO' y' X' hy' =>
    (hs.wit hO' y' X' hy').mono (Ctx.le_optInT Δ z)
  intro v U hlp hv
  by_cases hc : v = .step y .at
  · subst hc
    rw [Ctx.optInT_content hy] at hv
    cases hv
    rw [optInT_content, optInT_content]
    exact (hs y _ hr).atBody hT hO hw
  · rw [Ctx.optInT_ne hc] at hv
    rw [optInT_ne θ z hc, optInT_ne θ' z hc]
    have h₁ := hs v U ((Ctx.ref_nonproj Γ hlp).trans hv)
    rw [Subst.at_nonproj θ hlp, Subst.at_nonproj θ' hlp] at h₁
    exact h₁.mono _

end Subst

/-! ## Agreement one level out, and back (docs §12.67, 3g) -/

section SimUp

variable {σ : Signature}

theorem SubE.Sim.upShiftE {H Δ' : Ctx} (hS : Subst.ShiftFits H Δ') {T : VarType}
    {e e' : SubE σ H} (h : SubE.Sim T e e') : SubE.Sim T (e.upShiftE hS) (e'.upShiftE hS) := by
  cases h with
  | refl => exact .refl _
  | eta_ren w hw =>
      change SubE.Sim T (.tm (Term.subst VarSymb.upShift (Subst.shiftS Δ') (Subst.ok_shiftS hS)
        (Subst.coh_shiftS hS) (Term.eta w T hw))) (.ren w.upShift)
      rw [SubE.tm_eq_of_sig (Term.subst_eta_renAt (Subst.shiftS Δ') _ _ T w w.upShift hw
        (hS.ref w hw) (Subst.at_shiftS w))]
      exact .eta_ren _ _
  | ren_eta w hw =>
      change SubE.Sim T (.ren w.upShift) (.tm (Term.subst VarSymb.upShift (Subst.shiftS Δ')
        (Subst.ok_shiftS hS) (Subst.coh_shiftS hS) (Term.eta w T hw)))
      rw [SubE.tm_eq_of_sig (Term.subst_eta_renAt (Subst.shiftS Δ') _ _ T w w.upShift hw
        (hS.ref w hw) (Subst.at_shiftS w))]
      exact .ren_eta _ _

theorem retS_at_box {Δ : Ctx} (u : VarSymb) :
    (Subst.retS (σ := σ) Δ.up).at (.step u .box) = .ren (.step u (.up .back 0)) := rfl

theorem SubE.Sim.backUp {Δ : Ctx} (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : Δ.UpFresh) {A : VarType} {e e' : SubE σ Δ} (h : SubE.Sim (.VTypeBox A) e e') :
    SubE.Sim A (e.backUp hU hF hfr) (e'.backUp hU hF hfr) := by
  have hk : ModalSys.keepOnly = false := by simp [ModalSys.keepOnly, hF]
  cases h with
  | refl => exact .refl _
  | eta_ren w hw =>
      have hin : (Subst.retS (σ := σ) Δ.up).at w.inner = .ren (.step w (.up .back 0)) := by
        rw [VarSymb.inner_box hk]; rfl
      change SubE.Sim A (.tm (Term.subst (Subst.retIdx Δ) (Subst.retS Δ.up)
        (Subst.ok_retS_box hU hF) (Subst.coh_retS_box hU hF hfr)
        (Term.eta w.inner A (Ctx.ref_inner hw)))) (.ren (.step w (.up .back 0)))
      rw [SubE.tm_eq_of_sig (Term.subst_eta_renAt (Subst.retS Δ.up) _ _ A w.inner _
        (Ctx.ref_inner hw) (Subst.up_ref_back hU hw) hin)]
      exact .eta_ren _ _
  | ren_eta w hw =>
      have hin : (Subst.retS (σ := σ) Δ.up).at w.inner = .ren (.step w (.up .back 0)) := by
        rw [VarSymb.inner_box hk]; rfl
      change SubE.Sim A (.ren (.step w (.up .back 0))) (.tm (Term.subst (Subst.retIdx Δ)
        (Subst.retS Δ.up) (Subst.ok_retS_box hU hF) (Subst.coh_retS_box hU hF hfr)
        (Term.eta w.inner A (Ctx.ref_inner hw))))
      rw [SubE.tm_eq_of_sig (Term.subst_eta_renAt (Subst.retS Δ.up) _ _ A w.inner _
        (Ctx.ref_inner hw) (Subst.up_ref_back hU hw) hin)]
      exact .ren_eta _ _

theorem WitE.tm_eq_of_sig {Δ : Ctx} {z : VarSymb} {X : VarType} {a a' : Ann X}
    {t : Term σ (Δ.optIn z) X a} {t' : Term σ (Δ.optIn z) X a'}
    (h : (⟨a, t⟩ : Σ c, Term σ (Δ.optIn z) X c) = ⟨a', t'⟩) :
    WitE.tm z t = WitE.tm z t' := by
  cases h
  rfl

theorem WitE.Sim.upShiftW {H Δ' : Ctx} (hS : Subst.ShiftFits H Δ') {X : VarType}
    {e e' : WitE σ H} (h : WitE.Sim X e e') : WitE.Sim X (e.upShiftW hS) (e'.upShiftW hS) := by
  cases h with
  | refl => exact .refl _
  | eta_ren w hw =>
      have hw' : (Δ'.optIn w.upShift).ref (.step w.upShift .dia) = some X :=
        (hS.optIn w).ref (.step w .dia) hw
      change WitE.Sim X (.tm w.upShift (Term.subst VarSymb.upShift
        (Subst.shiftS (Δ'.optIn w.upShift)) (Subst.ok_shiftS (hS.optIn w))
        (Subst.coh_shiftS (hS.optIn w)) (Term.eta (.step w .dia) X hw))) (.ren w.upShift)
      rw [WitE.tm_eq_of_sig (Term.subst_eta_renAt (Subst.shiftS (Δ'.optIn w.upShift)) _ _ X
        (.step w .dia) (.step w.upShift .dia) hw hw' (Subst.at_shiftS _))]
      exact .eta_ren _ _
  | ren_eta w hw =>
      have hw' : (Δ'.optIn w.upShift).ref (.step w.upShift .dia) = some X :=
        (hS.optIn w).ref (.step w .dia) hw
      change WitE.Sim X (.ren w.upShift) (.tm w.upShift (Term.subst VarSymb.upShift
        (Subst.shiftS (Δ'.optIn w.upShift)) (Subst.ok_shiftS (hS.optIn w))
        (Subst.coh_shiftS (hS.optIn w)) (Term.eta (.step w .dia) X hw)))
      rw [WitE.tm_eq_of_sig (Term.subst_eta_renAt (Subst.shiftS (Δ'.optIn w.upShift)) _ _ X
        (.step w .dia) (.step w.upShift .dia) hw hw' (Subst.at_shiftS _))]
      exact .ren_eta _ _

theorem SubE.Sim.toBackWit {Δ : Ctx} (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : Δ.UpFresh) {X : VarType} {e e' : SubE σ Δ} (h : SubE.Sim (.VTypeDia X) e e') :
    WitE.Sim X (e.toBackWit hU hF hfr) (e'.toBackWit hU hF hfr) := by
  have hk : ModalSys.keepOpt = false :=
    ModalSys.keepOpt_false_of_keepOnly (by simp [ModalSys.keepOnly, hF])
  cases h with
  | refl => exact .refl _
  | eta_ren w hw =>
      have hw' : (Δ.up.optIn (.step w (.up .back 0))).ref (.step (.step w (.up .back 0)) .dia) =
          some X := by
        rw [Ctx.ref_nonproj _ rfl, Ctx.optIn_content (Subst.up_wit_back hU hw)]
      have hb : (Subst.retS (σ := σ) (Δ.up.optIn (.step w (.up .back 0)))).at w.content =
          .ren (.step (.step w (.up .back 0)) .dia) := by
        rw [VarSymb.content_dia hk]; rfl
      change WitE.Sim X (.tm (.step w (.up .back 0)) (Term.subst (Subst.retIdx Δ)
        (Subst.retS (Δ.up.optIn (.step w (.up .back 0)))) (Subst.ok_retS_dia hU hF ⟨X, hw⟩)
        (Subst.coh_retS_dia hU hF hfr ⟨X, hw⟩)
        (Term.eta w.content X (Ctx.ref_diaIn_content hw)))) (.ren (.step w (.up .back 0)))
      rw [WitE.tm_eq_of_sig (Term.subst_eta_renAt _ _ _ X w.content _
        (Ctx.ref_diaIn_content hw) hw' hb)]
      exact .eta_ren _ _
  | ren_eta w hw =>
      have hw' : (Δ.up.optIn (.step w (.up .back 0))).ref (.step (.step w (.up .back 0)) .dia) =
          some X := by
        rw [Ctx.ref_nonproj _ rfl, Ctx.optIn_content (Subst.up_wit_back hU hw)]
      have hb : (Subst.retS (σ := σ) (Δ.up.optIn (.step w (.up .back 0)))).at w.content =
          .ren (.step (.step w (.up .back 0)) .dia) := by
        rw [VarSymb.content_dia hk]; rfl
      change WitE.Sim X (.ren (.step w (.up .back 0))) (.tm (.step w (.up .back 0))
        (Term.subst (Subst.retIdx Δ) (Subst.retS (Δ.up.optIn (.step w (.up .back 0))))
        (Subst.ok_retS_dia hU hF ⟨X, hw⟩) (Subst.coh_retS_dia hU hF hfr ⟨X, hw⟩)
        (Term.eta w.content X (Ctx.ref_diaIn_content hw))))
      rw [WitE.tm_eq_of_sig (Term.subst_eta_renAt _ _ _ X w.content _
        (Ctx.ref_diaIn_content hw) hw' hb)]
      exact .ren_eta _ _

theorem SubE.Sim.tm_ren {Δ : Ctx} {T : VarType} {a : Ann T} {t : Term σ Δ T a} {u : VarSymb}
    (h : SubE.Sim T (.tm t) (.ren u)) :
    ∃ hu : Δ.ref u = some T, (⟨a, t⟩ : Σ b, Term σ Δ T b) = ⟨_, Term.eta u T hu⟩ := by
  generalize hE : (SubE.tm t : SubE σ Δ) = E at h
  generalize hF : (SubE.ren u : SubE σ Δ) = F at h
  cases h with
  | refl => subst hF; cases hE
  | eta_ren w hw =>
      cases hF
      injection hE with h₁ h₂ h₃
      subst h₂
      exact ⟨hw, by rw [eq_of_heq h₃]⟩
  | ren_eta w hw => cases hE

theorem WitE.Sim.tm_ren {Δ : Ctx} {X : VarType} {z : VarSymb} {a : Ann X}
    {b : Term σ (Δ.optIn z) X a} {u : VarSymb} (h : WitE.Sim X (.tm z b) (.ren u)) : z = u := by
  generalize hE : (WitE.tm z b : WitE σ Δ) = E at h
  generalize hF : (WitE.ren u : WitE σ Δ) = F at h
  cases h with
  | refl => subst hF; cases hE
  | eta_ren w hw =>
      cases hF
      injection hE
  | ren_eta w hw => cases hE

/-- An η-expanded opened content, one level out and weakened into the witness's view, is the
    η-expansion there. -/
theorem witOpened_eta {H Δ' : Ctx} (hS : Subst.ShiftFits H Δ') {w : VarSymb} {X : VarType}
    (h : H.ref (.step w .dia) = some X) :
    WitE.tm w.upShift (Term.mono (Ctx.le_optIn Δ' w.upShift)
      (Term.subst VarSymb.upShift (Subst.shiftS Δ') (Subst.ok_shiftS hS) (Subst.coh_shiftS hS)
        (Term.eta (σ := σ) (.step w .dia) X h))) =
    WitE.tm w.upShift (Term.eta (.step w.upShift .dia) X
      ((Ctx.le_optIn Δ' w.upShift).ref (hS.ref (.step w .dia) h))) := by
  have e := Term.subst_eta_renAt (Subst.shiftS (σ := σ) Δ') (Subst.ok_shiftS hS)
    (Subst.coh_shiftS hS) X (.step w .dia) (.step w.upShift .dia) h (hS.ref (.step w .dia) h)
    (Subst.at_shiftS _)
  refine WitE.tm_eq_of_sig ?_
  have e' := congrArg (fun P : Σ b, Term σ Δ' X b =>
    (⟨P.1, Term.mono (Ctx.le_optIn Δ' w.upShift) P.2⟩ : Σ b, Term σ (Δ'.optIn w.upShift) X b)) e
  simp only at e'
  rw [e', Term.mono_eta]

theorem WitE.Sim.witOpened {H Δ' : Ctx} (hS : Subst.ShiftFits H Δ') {G : Ctx}
    {l l' : SubstLevel σ H} {ι₁ ι₂ : VarSymb → VarSymb} (hl : Subst.Ok G l.toSubstA)
    (hlc : Subst.CohL ι₁ G l.toSubstA) (hl' : Subst.Ok G l'.toSubstA)
    (hlc' : Subst.CohL ι₂ G l'.toSubstA) (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
    (hy : G.wit y = some X) (hyd : G (.step y .dia) = some X)
    (hw : WitE.Sim X (l.wit y) (l'.wit y))
    (ht : SubE.Sim X (l.ty (.step y .dia)) (l'.ty (.step y .dia))) :
    WitE.Sim X (Subst.witOpened hS l y) (Subst.witOpened hS l' y) := by
  rcases Subst.opened_shape l hl hlc hO hy hyd with ⟨w, hwH, hwe, hse⟩ |
      ⟨w, a, b, s, hZ, hwe, hse⟩ | ⟨a, t, s, hwe, hse⟩ <;>
    rcases Subst.opened_shape l' hl' hlc' hO hy hyd with ⟨w', hwH', hwe', hse'⟩ |
      ⟨w', a', b', s', hZ', hwe', hse'⟩ | ⟨a', t', s', hwe', hse'⟩ <;>
    rw [hwe, hwe'] at hw <;> rw [hse, hse'] at ht <;> unfold Subst.witOpened <;>
    rw [hwe, hse, hwe', hse']
  · cases hw
    exact .refl _
  · cases hw
    cases ht
    change WitE.Sim X (.ren w.upShift) (WitE.tm w.upShift (Term.mono _ (Term.subst _ _ _ _ _)))
    rw [witOpened_eta hS (by assumption)]
    exact .ren_eta _ _
  · cases hw
  · obtain rfl := hw.tm_ren
    obtain ⟨hu, hs⟩ := ht.tm_ren
    cases hs
    change WitE.Sim X (WitE.tm w.upShift (Term.mono _ (Term.subst _ _ _ _ _))) (.ren w.upShift)
    rw [witOpened_eta hS hu]
    exact .eta_ren _ _
  · cases hw
    cases ht
    exact .refl _
  · cases hw
  · cases hw
  · cases hw
  · cases hw
    cases ht
    exact .refl _

namespace Subst

/-- The top home levels of agreeing substitutions agree, and so do the levels above. -/
theorem SimHomes.top {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : SimHomes Γ θ θ')
    (hU : ModalSys.upOn = true)
    (hh : Γ.home.isSome = true) {l l' : SubstLevel σ Δ.homeD} (hl : (θ.home hU).topD = some l)
    (hl' : (θ'.home hU).topD = some l') :
    (SimT Γ.homeD l.toSubstA l'.toSubstA ∧
      (ModalSys.Opt = true → ∀ y X, Γ.homeD.wit y = some X → WitE.Sim X (l.wit y) (l'.wit y))) ∧
    (match Γ.homeD.home with
      | none => True
      | some G₀ => SimHomesC G₀ (θ.home hU).restD (θ'.home hU).restD) := by
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · cases hh
  rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · cases hl
  have h := hs hU
  change (θ.home hU).top = some l at hl
  change (θ'.home hU).top = some l' at hl'
  rcases G with ⟨_, _, _, _, _ | G₀, _⟩
  · change SimLv _ (θ.home hU).top (θ'.home hU).top at h
    rw [hl, hl'] at h
    exact ⟨h, trivial⟩
  · change SimLv _ (θ.home hU).top (θ'.home hU).top ∧ _ at h
    have hr := h.2 (by rw [hl]; rfl)
    rw [hl, hl'] at h
    exact ⟨h.1, hr⟩

theorem SimHomes.absent {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : SimHomes Γ θ θ')
    (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true) {l : SubstLevel σ Δ.homeD}
    (hl : (θ.home hU).topD = some l) (hl' : (θ'.home hU).topD = none) : False := by
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · cases hh
  rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · cases hl
  have h := hs hU
  change (θ.home hU).top = some l at hl
  change (θ'.home hU).top = none at hl'
  rcases G with ⟨_, _, _, _, _ | G₀, _⟩
  · change SimLv _ (θ.home hU).top (θ'.home hU).top at h
    rw [hl, hl'] at h
    exact h
  · change SimLv _ (θ.home hU).top (θ'.home hU).top ∧ _ at h
    rw [hl, hl'] at h
    exact h.1

theorem SimHomes.absent' {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : SimHomes Γ θ θ')
    (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true) {l : SubstLevel σ Δ.homeD}
    (hl : (θ.home hU).topD = none) (hl' : (θ'.home hU).topD = some l) : False := by
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · cases hh
  rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · cases hl'
  have h := hs hU
  change (θ.home hU).top = none at hl
  change (θ'.home hU).top = some l at hl'
  rcases G with ⟨_, _, _, _, _ | G₀, _⟩
  · change SimLv _ (θ.home hU).top (θ'.home hU).top at h
    rw [hl, hl'] at h
    exact h
  · change SimLv _ (θ.home hU).top (θ'.home hU).top ∧ _ at h
    rw [hl, hl'] at h
    exact h.1

/-- ⭐**Agreeing substitutions agree one level out** (docs §12.67, 3g): their substitutions into
    `⇑`'s view agree, given coherent home levels. -/
theorem sim_up {Γ : Ctx} {θ θ' : Subst σ Δ} (hs : Sim Γ θ θ') (hsh : SimHomes Γ θ θ')
    (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hfr hfr' : Δ.UpFresh) (hh : Γ.home.isSome = true)
    {l l' : SubstLevel σ Δ.homeD} (hl : (θ.home hU).topD = some l)
    (hl' : (θ'.home hU).topD = some l') {ι₁ ι₂ : VarSymb → VarSymb}
    (hlo : Ok Γ.homeD l.toSubstA) (hlc : CohL ι₁ Γ.homeD l.toSubstA)
    (hlo' : Ok Γ.homeD l'.toSubstA) (hlc' : CohL ι₂ Γ.homeD l'.toSubstA) :
    Sim Γ.up (θ.up Γ hU hF hfr l) (θ'.up Γ hU hF hfr' l') := by
  obtain ⟨⟨hlT, hlW⟩, -⟩ := hsh.top hU hh hl hl'
  refine sim_of (fun v T hlp hv => ?_) (fun hO y X hy => ?_)
  · rcases Ctx.upFrom_cases (Γ := Γ) (H := Γ.homeD) hv with ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
    · rw [up_ty_shift, up_ty_shift]
      have hlp' := VarSymb.lastProj_of_upShift hlp
      have h₁ := hlT v' T ((Ctx.ref_nonproj _ hlp').trans hv')
      rw [at_nonproj _ hlp', at_nonproj _ hlp'] at h₁
      exact h₁.upShiftE _
    · rw [up_ty_back, up_ty_back]
      exact (hs n _ (Ctx.backTy_ref hn).2).backUp hU hF hfr
  · change (Γ.upFrom Γ.homeD).wit y = some X at hy
    rw [Ctx.upFrom_wit] at hy
    cases hb : y.backOf with
    | some x =>
        rw [hb] at hy
        obtain rfl := VarSymb.eq_of_backOf hb
        rw [up_wit_backW, up_wit_backW]
        exact (hs x _ (Ctx.backWit_ref hy).2).toBackWit hU hF hfr
    | none =>
        rw [hb] at hy
        cases hu : y.upUnshift with
        | none => rw [hu] at hy; cases hy
        | some y₀ =>
            rw [hu, Option.bind_some] at hy
            obtain rfl := VarSymb.eq_upShift_of_upUnshift hu
            rw [up_wit_shift, up_wit_shift]
            split_ifs with ho
            · have hyd : Γ.homeD (.step y₀ .dia) = some X := by
                rcases Γ.homeD.wit_dia y₀ X hy with h | h
                · rw [h] at ho; cases ho
                · exact h
              have ht := hlT (.step y₀ .dia) X ((Ctx.ref_nonproj _ rfl).trans hyd)
              rw [at_nonproj _ rfl, at_nonproj _ rfl] at ht
              exact WitE.Sim.witOpened _ hlo hlc hlo' hlc' hO hy hyd (hlW hO y₀ X hy) ht
            · exact (hlW hO y₀ X hy).upShiftW _

/-- Agreeing homes agree one level out: the levels above the top. -/
theorem simHomes_up {Γ : Ctx} {θ θ' : Subst σ Δ} (hsh : SimHomes Γ θ θ')
    (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false) (hfr hfr' : Δ.UpFresh)
    (hh : Γ.home.isSome = true) {l l' : SubstLevel σ Δ.homeD} (hl : (θ.home hU).topD = some l)
    (hl' : (θ'.home hU).topD = some l') :
    SimHomes Γ.up (θ.up Γ hU hF hfr l) (θ'.up Γ hU hF hfr' l') := by
  obtain ⟨-, hrest⟩ := hsh.top hU hh hl hl'
  intro hU'
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · cases hh
  rcases G with ⟨_, _, _, _, _ | G₀, _⟩
  · trivial
  · exact hrest

theorem simLv_refl {G H : Ctx} : ∀ o : Option (SubstLevel σ H), SimLv G o o
  | none => trivial
  | some _ => ⟨fun _ _ _ => .refl _, fun _ _ _ _ => .refl _⟩

theorem simHomesC_refl : (G : Ctx) → {o : Option Ctx} → (st : SubstStack σ o) →
    SimHomesC G st st
  | G, none, _ => by rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> trivial
  | ⟨_, _, _, _, none, _⟩, some _, _ => simLv_refl _
  | ⟨_, _, _, _, some G₀, _⟩, some _, st => ⟨simLv_refl _, fun _ => simHomesC_refl G₀ st.rest⟩
termination_by structural G => G

/-- Substitutions with the same homes have agreeing homes. -/
theorem SimHomes.of_eq {Γ Δ : Ctx} {θ θ' : Subst σ Δ} (h : ∀ hU, θ.home hU = θ'.home hU) :
    SimHomes Γ θ θ' := fun hU => by
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · trivial
  · change SimHomesC G (θ.home hU) (θ'.home hU)
    rw [h hU]
    exact simHomesC_refl G _

/-- A source with no home asks nothing of two substitutions' homes. -/
theorem SimHomes.of_home_none {Γ Δ : Ctx} {θ θ' : Subst σ Δ} (h : Γ.home = none) :
    SimHomes Γ θ θ' := fun hU => by
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · trivial
  · cases h

/-- Nor does a target with no home: there is no level to compare. -/
theorem SimHomes.of_target_none {Γ Δ : Ctx} {θ θ' : Subst σ Δ} (h : Δ.home = none) :
    SimHomes Γ θ θ' := fun hU => by
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · trivial
  · change SimHomesC G (θ.home hU) (θ'.home hU)
    generalize θ.home hU = st, θ'.home hU = st'
    revert st st'
    rw [h]
    intro _ _
    rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> trivial

end Subst

end SimUp

set_option hygiene false in
/-- Two substitutions' homes agree by default: no home at the source or the target, the same
    homes, a composite of identity homes (`simHomes_comp_id`), or `⇑` off by scope (`up_scope`).
    Names later lemmas at the use site. -/
macro "simhomes_triv" : tactic => `(tactic| first
  | (intro _; exact trivial)
  | exact V12M.Subst.SimHomes.of_eq (fun _ => rfl)
  | exact V12M.Subst.SimHomes.of_home_none V12M.Ctx.Flat.home
  | exact V12M.Subst.SimHomes.of_target_none V12M.Ctx.Flat.home
  | exact V12M.Subst.SimHomes.of_home_none (V12M.BArrow.ctxOfW_home _ _)
  | exact V12M.Subst.SimHomes.of_home_none (V12M.BArrow.ctxOfE_home _)
  | exact V12M.Subst.SimHomes.of_target_none (V12M.BArrow.ctxOfW_home _ _)
  | exact V12M.Subst.SimHomes.of_target_none (V12M.BArrow.ctxOfE_home _)
  | exact V12M.Subst.simHomes_comp_id _ _ (V12M.Subst.homesFit_id rfl fun _ => HEq.rfl) rfl
      (fun _ => HEq.rfl) fun _ => HEq.rfl
  | exact V12M.Subst.SimHomes.of_mono_self _ rfl fun _ => HEq.rfl
  | exact V12M.Subst.SimHomes.mono_id _ (fun _ => V12M.Ctx.HomeRel.refl _) (fun _ => rfl)
      (fun _ => rfl)
  | (intro hU; up_scope hU))

/-! ## Congruence -/

section Congr

variable {σ : Signature}

/-- Coherent substitutions agreeing up to η pick the same witnesses. -/
theorem Subst.idx_eq {ι ι' : VarSymb → VarSymb} {Γ Δ : Ctx} {θ θ' : Subst σ Δ}
    (hc : Subst.Coh ι Γ θ) (hc' : Subst.Coh ι' Γ θ') (hs : Subst.SimT Γ θ θ') {x : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) : ι' x = ι x := by
  obtain ⟨X, hX⟩ := hx
  have h₁ : (θ.at x).idxAlong [] = ι x := hc x _ hX [] (by up_free)
  have h₂ : (θ'.at x).idxAlong [] = ι' x := hc' x _ hX [] (by up_free)
  exact h₂.symm.trans ((hs x _ hX).idx.symm.trans h₁)

mutual
  theorem Func.subst_congr {ι ι' : VarSymb → VarSymb} {Γ Δ : Ctx} (θ θ' : Subst σ Δ)
      (hθ : Subst.Ok Γ θ) (hθ' : Subst.Ok Γ θ') (hc : Subst.Coh ι Γ θ)
      (hc' : Subst.Coh ι' Γ θ') (hs : Subst.SimT Γ θ θ') :
      {n : ℕ} → (f : Func σ Γ n) → Func.subst ι θ hθ hc f = Func.subst ι' θ' hθ' hc' f
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.subst ι θ hθ hc g) (Term.subst ι θ hθ hc t) =
          Func.eval (Func.subst ι' θ' hθ' hc' g) (Term.subst ι' θ' hθ' hc' t)
        rw [Func.subst_congr θ θ' hθ hθ' hc hc' hs g,
          eq_of_heq (Sigma.mk.inj (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)).2]
    termination_by structural _ f => f

  /-- ⭐Stated for `Σ`-packed terms: the annotation maps may differ. -/
  theorem Term.subst_congr {ι ι' : VarSymb → VarSymb} {Γ Δ : Ctx} (θ θ' : Subst σ Δ)
      (hθ : Subst.Ok Γ θ) (hθ' : Subst.Ok Γ θ') (hc : Subst.Coh ι Γ θ)
      (hc' : Subst.Coh ι' Γ θ') (hs : Subst.SimT Γ θ θ') :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ T a) →
      (⟨_, Term.subst ι θ hθ hc t⟩ : Σ b, Term σ Δ T b) = ⟨_, Term.subst ι' θ' hθ' hc' t⟩
    | _, _, .var v hv => congrArg (Sigma.mk _) ((hs v _ hv).toVar _ _)
    | _, _, .func f => by
        change (⟨_, Term.func (Func.subst ι θ hθ hc f)⟩ : Σ b, Term σ Δ .Var b) =
          ⟨_, Term.func (Func.subst ι' θ' hθ' hc' f)⟩
        rw [Func.subst_congr θ θ' hθ hθ' hc hc' hs f]
    | _, _, .unit => rfl
    | _, _, .pair s t =>
        sig_pair (Term.subst_congr θ θ' hθ hθ' hc hc' hs s)
          (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
    | _, _, .boxtm t =>
        sig_boxtm (Term.subst_congr θ.box θ'.box (Subst.ok_box hθ) (Subst.ok_box hθ')
          (Subst.coh_box hθ hc) (Subst.coh_box hθ' hc') (Subst.simT_box hs) t)
    | _, _, .diatm x hx t => by
        have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
        have key : ∀ (y : VarSymb) (_hy : y = ι x) (P : ∃ Y, Δ.ref y = some (.VTypeDia Y))
            (p : Subst.Ok (Γ.diaIn x) (θ'.dia x y))
            (q : Subst.Coh ι' (Γ.diaIn x) (θ'.dia x y)),
            (⟨_, Term.subst ι θ hθ hc (Term.diatm x hx t)⟩ : Σ b, Term σ Δ _ b) =
              ⟨_, Term.diatm y P (Term.subst ι' (θ'.dia x y) p q t)⟩ := by
          intro y hy P p q
          subst hy
          exact sig_diatm (Term.subst_congr (θ.dia x (ι x)) (θ'.dia x (ι x))
            (Subst.ok_dia hθ hx hw) p (Subst.coh_dia hθ hc hx) q (Subst.simT_dia hs hw) t)
        exact key (ι' x) (Subst.idx_eq hc hc' hs hx) _ _ _
    termination_by structural _ _ t => t
end

theorem Term.subst_congr_var {ι ι' : VarSymb → VarSymb} {Γ Δ : Ctx} (θ θ' : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hθ' : Subst.Ok Γ θ') (hc : Subst.Coh ι Γ θ)
    (hc' : Subst.Coh ι' Γ θ') (hs : Subst.SimT Γ θ θ') (t : Term σ Γ .Var .var) :
    Term.subst ι θ hθ hc t = Term.subst ι' θ' hθ' hc' t :=
  eq_of_heq (Sigma.mk.inj (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)).2

theorem Rel.subst_congr {ι ι' : VarSymb → VarSymb} {Γ Δ : Ctx} (θ θ' : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hθ' : Subst.Ok Γ θ') (hc : Subst.Coh ι Γ θ)
    (hc' : Subst.Coh ι' Γ θ') (hs : Subst.SimT Γ θ θ') :
    {n : ℕ} → (ρ : Rel σ Γ n) → Rel.subst ι θ hθ hc ρ = Rel.subst ι' θ' hθ' hc' ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      change Rel.eval (Rel.subst ι θ hθ hc ρ) (Term.subst ι θ hθ hc t) =
        Rel.eval (Rel.subst ι' θ' hθ' hc' ρ) (Term.subst ι' θ' hθ' hc' t)
      rw [Rel.subst_congr θ θ' hθ hθ' hc hc' hs ρ, Term.subst_congr_var θ θ' hθ hθ' hc hc' hs t]

/-- ⭐Substitution in formulas depends only on the entries up to η, not on the annotation map. -/
theorem WFF.subst_congr : {ι ι' : VarSymb → VarSymb} → {Γ Δ : Ctx} → {d d' : ℕ} →
    (θ θ' : Subst σ Δ) → (hθ : Subst.Ok Γ θ) → (hθ' : Subst.Ok Γ θ') →
    (hc : Subst.Coh ι Γ θ) → (hc' : Subst.Coh ι' Γ θ') → (hΓ : Γ.SlotsFrom d) →
    (hΔ : Δ.SlotsFrom d') → (hs : Subst.Sim Γ θ θ') → (φ : WFF σ Γ d) →
    (_hsh : Subst.SimHomes Γ θ θ' := by simhomes_triv) →
    WFF.subst ι θ hθ hc hΓ hΔ φ = WFF.subst ι' θ' hθ' hc' hΓ hΔ φ
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', _, _, hs, .atom ρ, hsh =>
      congrArg WFF.atom (Rel.subst_congr θ θ' hθ hθ' hc hc' hs ρ)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', _, _, hs, .eq t s, hsh =>
      congrArg₂ WFF.eq (Term.subst_congr_var θ θ' hθ hθ' hc hc' hs t)
        (Term.subst_congr_var θ θ' hθ hθ' hc hc' hs s)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .top, hsh => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .bot, hsh => rfl
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .and φ ψ, hsh =>
      congrArg₂ WFF.and (WFF.subst_congr (_hsh := hsh) θ θ' hθ hθ' hc hc' hΓ hΔ hs φ)
        (WFF.subst_congr (_hsh := hsh) θ θ' hθ hθ' hc hc' hΓ hΔ hs ψ)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .or φ ψ, hsh =>
      congrArg₂ WFF.or (WFF.subst_congr (_hsh := hsh) θ θ' hθ hθ' hc hc' hΓ hΔ hs φ)
        (WFF.subst_congr (_hsh := hsh) θ θ' hθ hθ' hc hc' hΓ hΔ hs ψ)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .imp φ ψ, hsh =>
      congrArg₂ WFF.imp (WFF.subst_congr (_hsh := hsh) θ θ' hθ hθ' hc hc' hΓ hΔ hs φ)
        (WFF.subst_congr (_hsh := hsh) θ θ' hθ hθ' hc hc' hΓ hΔ hs ψ)
  | _, _, _, _, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .all T φ, hsh =>
      congrArg (WFF.all T) (WFF.subst_congr (_hsh := hsh)
          (θ.under d d' T hΔ.root) (θ'.under d d' T hΔ.root)
        (Subst.ok_under hθ T hΔ.root) (Subst.ok_under hθ' T hΔ.root)
        (Subst.coh_under hθ hc hΓ T hΔ.root) (Subst.coh_under hθ' hc' hΓ T hΔ.root)
        (hΓ.insert T) (hΔ.insert T) (Subst.sim_under hs T hΔ.root) φ)
  | _, _, _, _, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .ex T φ, hsh =>
      congrArg (WFF.ex T) (WFF.subst_congr (_hsh := hsh)
          (θ.under d d' T hΔ.root) (θ'.under d d' T hΔ.root)
        (Subst.ok_under hθ T hΔ.root) (Subst.ok_under hθ' T hΔ.root)
        (Subst.coh_under hθ hc hΓ T hΔ.root) (Subst.coh_under hθ' hc' hΓ T hΔ.root)
        (hΓ.insert T) (hΔ.insert T) (Subst.sim_under hs T hΔ.root) φ)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .box φ, hsh =>
      congrArg WFF.box (WFF.subst_congr (_hsh := (Subst.simHomes_box hs hsh))
          θ.box θ'.box (Subst.ok_box hθ) (Subst.ok_box hθ')
        (Subst.coh_box hθ hc) (Subst.coh_box hθ' hc') hΓ.boxIn hΔ.boxIn (Subst.sim_box hs) φ)
  | ι, ι', Γ, Δ, _, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .dia x hx φ, hsh => by
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have key : ∀ (y : VarSymb) (_hy : y = ι x) (P : ∃ Y, Δ.ref y = some (.VTypeDia Y))
          (p : Subst.Ok (Γ.diaIn x) (θ'.dia x y)) (q : Subst.Coh ι' (Γ.diaIn x) (θ'.dia x y))
          (hΔy : (Δ.diaIn y).SlotsFrom d'),
          WFF.subst ι θ hθ hc hΓ hΔ (.dia x hx φ) =
            .dia y P (WFF.subst ι' (θ'.dia x y) p q (hΓ.diaIn x) hΔy φ) := by
        intro y hy P p q hΔy
        subst hy
        exact congrArg (WFF.dia (ι x) _) (WFF.subst_congr
          (_hsh := (Subst.simHomes_dia hs hsh x (ι x)))
            (θ.dia x (ι x)) (θ'.dia x (ι x))
          (Subst.ok_dia hθ hx hw) p (Subst.coh_dia hθ hc hx) q (hΓ.diaIn x) hΔy
          (Subst.sim_dia hs hw) φ)
      exact key (ι' x) (Subst.idx_eq hc hc' hs hx) _ _ _ _
  | ι, ι', Γ, Δ, _, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .optx hO .arrow y hy φ, hsh => by
      obtain ⟨X, hX⟩ := hy
      have hsw := hs.wit hO y X hX
      by_cases hwt : (θ.wit y).isWit = true
      · have hwt' : (θ'.wit y).isWit = true := hsw.isWit ▸ hwt
        have hw : (θ.wit y).idxAlong [] = ι y := hc.wit hO y X hX [] (WitE.lands_nil hwt)
            (by up_free)
        have hy' : ι' y = ι y :=
          ((hc'.wit hO y X hX [] (WitE.lands_nil hwt')
              (by up_free)).symm.trans hsw.idx.symm).trans hw
        have key : ∀ (z : VarSymb) (_hz : z = ι y) (P : ∃ Z, Δ.wit z = some Z)
            (p : Subst.Ok (Γ.optIn y) (θ'.optIn y z))
            (q : Subst.Coh ι' (Γ.optIn y) (θ'.optIn y z)) (hΔz : (Δ.optIn z).SlotsFrom d'),
            WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .arrow y ⟨X, hX⟩ φ) =
              .optx hO .arrow z P (WFF.subst ι' (θ'.optIn y z) p q (hΓ.optIn y) hΔz φ) := by
          intro z hz P p q hΔz
          subst hz
          rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ φ hwt]
          exact congrArg (WFF.optx hO .arrow (ι y) _) (WFF.subst_congr (_hsh := hsh)
              (θ.optIn y (ι y))
            (θ'.optIn y (ι y)) (Subst.ok_optIn hθ hO hX hw hwt) p
            (Subst.coh_optIn hθ hc hO hX hwt) q (hΓ.optIn y) hΔz (Subst.sim_optIn hs hO hX hw) φ)
        rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ φ hwt']
        exact key (ι' y) hy' _ _ _ _
      · have hwt₀ : (θ.wit y).isWit = false := Bool.eq_false_iff.mpr hwt
        have hwt' : (θ'.wit y).isWit = false := hsw.isWit ▸ hwt₀
        by_cases hv : (θ.wit y).isVal = true
        · have hv' : (θ'.wit y).isVal = true := hsw.isVal ▸ hv
          rw [WFF.subst_optx_val _ _ _ _ _ _ hO y _ φ hwt₀ hv,
            WFF.subst_optx_val _ _ _ _ _ _ hO y _ φ hwt' hv']
          exact WFF.subst_congr (_hsh := hsh) _ _ _ _ _ _ _ _ (Subst.sim_optVal hs hO hX hv) φ
        · have hv₀ : (θ.wit y).isVal = false := Bool.eq_false_iff.mpr hv
          have hv' : (θ'.wit y).isVal = false := hsw.isVal ▸ hv₀
          rw [WFF.subst_optx_absent _ _ _ _ _ _ hO y _ φ hwt₀ hv₀,
            WFF.subst_optx_absent _ _ _ _ _ _ hO y _ φ hwt' hv']
    | _, _, Γ, Δ, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .up hU hh φ, hsh => by
      by_cases hTF : ModalSys.T = false ∧ ModalSys.Four = false
      · cases hl : (θ.home hU).topD with
        | none =>
            cases hl' : (θ'.home hU).topD with
            | none =>
                rw [WFF.subst_up_none _ _ _ _ _ hU hh φ hl, WFF.subst_up_none _ _ _ _ _ hU hh φ hl']
            | some l' => exact (Subst.SimHomes.absent' hsh hU hh hl hl').elim
        | some l =>
            cases hl' : (θ'.home hU).topD with
            | none => exact (Subst.SimHomes.absent hsh hU hh hl hl').elim
            | some l' =>
                rw [WFF.subst_up_of _ _ _ _ _ hU hh φ hTF.1 hTF.2 hl,
                  WFF.subst_up_of _ _ _ _ _ hU hh φ hTF.1 hTF.2 hl']
                obtain ⟨⟨_, hlo, hlc⟩, hrest, -⟩ := Subst.up_data hc hU hh hl
                obtain ⟨⟨_, hlo', hlc'⟩, hrest', -⟩ := Subst.up_data hc' hU hh hl'
                exact congrArg (WFF.up hU _) (WFF.subst_congr
                  (_hsh := Subst.simHomes_up hsh hU hTF.2 _ _ hh hl hl') _ _ _ _ _ _ _ _
                  (Subst.sim_up hs hsh hU hTF.2 _ _ hh hl hl' hlo hlc hlo' hlc') φ)
      · rw [WFF.subst_up_TF _ _ _ _ _ hU hh φ hTF, WFF.subst_up_TF _ _ _ _ _ hU hh φ hTF]
  | ι, ι', Γ, Δ, _, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .optx hO .ident y hy φ, hsh => by
      obtain ⟨X, hX⟩ := hy
      have hr := (Ctx.witT_spec hX).2.2
      have hw : (θ.at y).idxAlong [] = ι y := hc y _ hr [] (by up_free)
      have hy' : ι' y = ι y := Subst.idx_eq hc hc' hs ⟨X, hr⟩
      have key : ∀ (z : VarSymb) (_hz : z = ι y) (P : ∃ Z, Δ.witT z = some Z)
          (p : Subst.Ok (Γ.optInT y) (θ'.optInT y z))
          (q : Subst.Coh ι' (Γ.optInT y) (θ'.optInT y z)) (hΔz : (Δ.optInT z).SlotsFrom d'),
          WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .ident y ⟨X, hX⟩ φ) =
            .optx hO .ident z P (WFF.subst ι' (θ'.optInT y z) p q (hΓ.optInT y) hΔz φ) := by
        intro z hz P p q hΔz
        subst hz
        exact congrArg (WFF.optx hO .ident (ι y) _) (WFF.subst_congr (_hsh := hsh)
            (θ.optInT y (ι y))
          (θ'.optInT y (ι y)) (Subst.ok_optInT hθ hX hw) p (Subst.coh_optInT hθ hc hX) q
          (hΓ.optInT y) hΔz (Subst.sim_optInT hs hX hw) φ)
      exact key (ι' y) hy' _ _ _ _
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', _, _, hs, .here hT s t hO, hsh =>
      WFF.here_congr hT (Term.subst_congr θ θ' hθ hθ' hc hc' hs s)
        (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', _, _, hs, .back hB L s t, hsh =>
      WFF.back_congr hB L (Term.subst_congr θ θ' hθ hθ' hc hc' hs s)
        (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
  | _, _, _, _, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .retS hB S t Φ, hsh =>
      WFF.retS_congr hB S (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
        (WFF.subst_congr (_hsh := (Subst.simHomes_box hs hsh))
            (θ.box.under d d' _ hΔ.boxIn.root) (θ'.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ') _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ') (Subst.coh_box hθ' hc') hΓ.boxIn _ hΔ.boxIn.root)
          (hΓ.boxIn.insert _) (hΔ.boxIn.insert _)
          (Subst.sim_under (Subst.sim_box hs) _ hΔ.boxIn.root)
          Φ)
  | ι, ι', Γ, Δ, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .retxS hB y hy S t Φ, hsh => by
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have key : ∀ (z : VarSymb) (_hz : z = ι y) (P : ∃ Y, Δ.ref z = some (.VTypeDia Y))
          (hΔz : (Δ.diaIn z).SlotsFrom d')
          (p : Subst.Ok ((Γ.diaIn y).insert (.bnd d) S.ty)
            ((θ'.dia y z).under d d' _ hΔz.root))
          (q : Subst.Coh (VarSymb.shiftSlot ι' d d') ((Γ.diaIn y).insert (.bnd d) S.ty)
            ((θ'.dia y z).under d d' _ hΔz.root)),
          WFF.subst ι θ hθ hc hΓ hΔ (.retxS hB y hy S t Φ) =
            .retxS hB z P S (Term.subst ι' θ' hθ' hc' t)
              (WFF.subst (VarSymb.shiftSlot ι' d d') ((θ'.dia y z).under d d' _ hΔz.root) p q
                ((hΓ.diaIn y).insert _) (hΔz.insert _) Φ) := by
        intro z hz P hΔz p q
        subst hz
        exact WFF.retxS_congr hB _ _ S (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
          (WFF.subst_congr (_hsh := (Subst.simHomes_dia hs hsh y (ι y)))
              _ _ (Subst.ok_under (Subst.ok_dia hθ hy hw) _ hΔz.root) p
            (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _
              hΔz.root) q ((hΓ.diaIn y).insert _) (hΔz.insert _)
            (Subst.sim_under (Subst.sim_dia hs hw) _ hΔz.root) Φ)
      exact key (ι' y) (Subst.idx_eq hc hc' hs hy) _ (hΔ.diaIn _) _ _
  | _, _, _, _, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .link hV hF t Φ, hsh =>
      WFF.link_congr hV hF (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
        (WFF.subst_congr (_hsh := (Subst.simHomes_box hs hsh))
            (θ.box.under d d' _ hΔ.boxIn.root) (θ'.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ') _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ') (Subst.coh_box hθ' hc') hΓ.boxIn _ hΔ.boxIn.root)
          (hΓ.boxIn.insert _) (hΔ.boxIn.insert _)
          (Subst.sim_under (Subst.sim_box hs) _ hΔ.boxIn.root)
          Φ)
  | ι, ι', Γ, Δ, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .linkx hV hF y hy (D := D) t Φ,
      hsh => by
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have key : ∀ (z : VarSymb) (_hz : z = ι y) (P : ∃ Y, Δ.ref z = some (.VTypeDia Y))
          (hΔz : (Δ.diaIn z).SlotsFrom d')
          (p : Subst.Ok ((Γ.diaIn y).insert (.bnd d) D.ty)
            ((θ'.dia y z).under d d' _ hΔz.root))
          (q : Subst.Coh (VarSymb.shiftSlot ι' d d') ((Γ.diaIn y).insert (.bnd d) D.ty)
            ((θ'.dia y z).under d d' _ hΔz.root)),
          WFF.subst ι θ hθ hc hΓ hΔ (.linkx hV hF y hy t Φ) =
            .linkx hV hF z P (Term.subst ι' θ' hθ' hc' t)
              (WFF.subst (VarSymb.shiftSlot ι' d d') ((θ'.dia y z).under d d' _ hΔz.root) p q
                ((hΓ.diaIn y).insert _) (hΔz.insert _) Φ) := by
        intro z hz P hΔz p q
        subst hz
        exact WFF.linkx_congr hV hF _ _ (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
          (WFF.subst_congr (_hsh := (Subst.simHomes_dia hs hsh y (ι y)))
              _ _ (Subst.ok_under (Subst.ok_dia hθ hy hw) _ hΔz.root) p
            (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _
              hΔz.root) q ((hΓ.diaIn y).insert _) (hΔz.insert _)
            (Subst.sim_under (Subst.sim_dia hs hw) _ hΔz.root) Φ)
      exact key (ι' y) (Subst.idx_eq hc hc' hs hy) _ (hΔ.diaIn _) _ _

end Congr

end V12M
