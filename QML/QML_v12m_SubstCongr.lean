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

/-! ## Agreement at every reachable address -/

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- Two substitutions agree up to η at every reachable address of `Γ`: all a term reads. -/
def SimT (Γ : Ctx) (θ θ' : Subst σ Δ) : Prop :=
  ∀ v T, Γ.ref v = some T → SubE.Sim T (θ.at v) (θ'.at v)

/-- Two substitutions agree up to η at every reachable address of `Γ`, and (with `Opt` on, the
    only case a witness is read) at every witness of `Γ`. -/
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
    (hΔ : Δ.SlotsFrom d') → Subst.Sim Γ θ θ' → (φ : WFF σ Γ d) →
    WFF.subst ι θ hθ hc hΓ hΔ φ = WFF.subst ι' θ' hθ' hc' hΓ hΔ φ
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', _, _, hs, .atom ρ =>
      congrArg WFF.atom (Rel.subst_congr θ θ' hθ hθ' hc hc' hs ρ)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', _, _, hs, .eq t s =>
      congrArg₂ WFF.eq (Term.subst_congr_var θ θ' hθ hθ' hc hc' hs t)
        (Term.subst_congr_var θ θ' hθ hθ' hc hc' hs s)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .top => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .bot => rfl
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .and φ ψ =>
      congrArg₂ WFF.and (WFF.subst_congr θ θ' hθ hθ' hc hc' hΓ hΔ hs φ)
        (WFF.subst_congr θ θ' hθ hθ' hc hc' hΓ hΔ hs ψ)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .or φ ψ =>
      congrArg₂ WFF.or (WFF.subst_congr θ θ' hθ hθ' hc hc' hΓ hΔ hs φ)
        (WFF.subst_congr θ θ' hθ hθ' hc hc' hΓ hΔ hs ψ)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .imp φ ψ =>
      congrArg₂ WFF.imp (WFF.subst_congr θ θ' hθ hθ' hc hc' hΓ hΔ hs φ)
        (WFF.subst_congr θ θ' hθ hθ' hc hc' hΓ hΔ hs ψ)
  | _, _, _, _, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .all T φ =>
      congrArg (WFF.all T) (WFF.subst_congr (θ.under d d' T hΔ.root) (θ'.under d d' T hΔ.root)
        (Subst.ok_under hθ T hΔ.root) (Subst.ok_under hθ' T hΔ.root)
        (Subst.coh_under hθ hc hΓ T hΔ.root) (Subst.coh_under hθ' hc' hΓ T hΔ.root)
        (hΓ.insert T) (hΔ.insert T) (Subst.sim_under hs T hΔ.root) φ)
  | _, _, _, _, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .ex T φ =>
      congrArg (WFF.ex T) (WFF.subst_congr (θ.under d d' T hΔ.root) (θ'.under d d' T hΔ.root)
        (Subst.ok_under hθ T hΔ.root) (Subst.ok_under hθ' T hΔ.root)
        (Subst.coh_under hθ hc hΓ T hΔ.root) (Subst.coh_under hθ' hc' hΓ T hΔ.root)
        (hΓ.insert T) (hΔ.insert T) (Subst.sim_under hs T hΔ.root) φ)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .box φ =>
      congrArg WFF.box (WFF.subst_congr θ.box θ'.box (Subst.ok_box hθ) (Subst.ok_box hθ')
        (Subst.coh_box hθ hc) (Subst.coh_box hθ' hc') hΓ.boxIn hΔ.boxIn (Subst.sim_box hs) φ)
  | ι, ι', Γ, Δ, _, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .dia x hx φ => by
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      have key : ∀ (y : VarSymb) (_hy : y = ι x) (P : ∃ Y, Δ.ref y = some (.VTypeDia Y))
          (p : Subst.Ok (Γ.diaIn x) (θ'.dia x y)) (q : Subst.Coh ι' (Γ.diaIn x) (θ'.dia x y))
          (hΔy : (Δ.diaIn y).SlotsFrom d'),
          WFF.subst ι θ hθ hc hΓ hΔ (.dia x hx φ) =
            .dia y P (WFF.subst ι' (θ'.dia x y) p q (hΓ.diaIn x) hΔy φ) := by
        intro y hy P p q hΔy
        subst hy
        exact congrArg (WFF.dia (ι x) _) (WFF.subst_congr (θ.dia x (ι x)) (θ'.dia x (ι x))
          (Subst.ok_dia hθ hx hw) p (Subst.coh_dia hθ hc hx) q (hΓ.diaIn x) hΔy
          (Subst.sim_dia hs hw) φ)
      exact key (ι' x) (Subst.idx_eq hc hc' hs hx) _ _ _ _
  | ι, ι', Γ, Δ, _, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .optx hO .arrow y hy φ => by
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
          exact congrArg (WFF.optx hO .arrow (ι y) _) (WFF.subst_congr (θ.optIn y (ι y))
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
          exact WFF.subst_congr _ _ _ _ _ _ _ _ (Subst.sim_optVal hs hO hX hv) φ
        · have hv₀ : (θ.wit y).isVal = false := Bool.eq_false_iff.mpr hv
          have hv' : (θ'.wit y).isVal = false := hsw.isVal ▸ hv₀
          rw [WFF.subst_optx_absent _ _ _ _ _ _ hO y _ φ hwt₀ hv₀,
            WFF.subst_optx_absent _ _ _ _ _ _ hO y _ φ hwt' hv']
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .up hU _ _ => by up_off hU
  | ι, ι', Γ, Δ, _, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .optx hO .ident y hy φ => by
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
        exact congrArg (WFF.optx hO .ident (ι y) _) (WFF.subst_congr (θ.optInT y (ι y))
          (θ'.optInT y (ι y)) (Subst.ok_optInT hθ hX hw) p (Subst.coh_optInT hθ hc hX) q
          (hΓ.optInT y) hΔz (Subst.sim_optInT hs hX hw) φ)
      exact key (ι' y) hy' _ _ _ _
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', _, _, hs, .here hT s t hO =>
      WFF.here_congr hT (Term.subst_congr θ θ' hθ hθ' hc hc' hs s)
        (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
  | _, _, _, _, _, _, θ, θ', hθ, hθ', hc, hc', _, _, hs, .back hB L s t =>
      WFF.back_congr hB L (Term.subst_congr θ θ' hθ hθ' hc hc' hs s)
        (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
  | _, _, _, _, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .retS hB S t Φ =>
      WFF.retS_congr hB S (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
        (WFF.subst_congr (θ.box.under d d' _ hΔ.boxIn.root) (θ'.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ') _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ') (Subst.coh_box hθ' hc') hΓ.boxIn _ hΔ.boxIn.root)
          (hΓ.boxIn.insert _) (hΔ.boxIn.insert _)
          (Subst.sim_under (Subst.sim_box hs) _ hΔ.boxIn.root)
          Φ)
  | ι, ι', Γ, Δ, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .retxS hB y hy S t Φ => by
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
          (WFF.subst_congr _ _ (Subst.ok_under (Subst.ok_dia hθ hy hw) _ hΔz.root) p
            (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _
              hΔz.root) q ((hΓ.diaIn y).insert _) (hΔz.insert _)
            (Subst.sim_under (Subst.sim_dia hs hw) _ hΔz.root) Φ)
      exact key (ι' y) (Subst.idx_eq hc hc' hs hy) _ (hΔ.diaIn _) _ _
  | _, _, _, _, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .link hV hF t Φ =>
      WFF.link_congr hV hF (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)
        (WFF.subst_congr (θ.box.under d d' _ hΔ.boxIn.root) (θ'.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ') _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ') (Subst.coh_box hθ' hc') hΓ.boxIn _ hΔ.boxIn.root)
          (hΓ.boxIn.insert _) (hΔ.boxIn.insert _)
          (Subst.sim_under (Subst.sim_box hs) _ hΔ.boxIn.root)
          Φ)
  | ι, ι', Γ, Δ, d, d', θ, θ', hθ, hθ', hc, hc', hΓ, hΔ, hs, .linkx hV hF y hy (D := D) t Φ => by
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
          (WFF.subst_congr _ _ (Subst.ok_under (Subst.ok_dia hθ hy hw) _ hΔz.root) p
            (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _
              hΔz.root) q ((hΓ.diaIn y).insert _) (hΔz.insert _)
            (Subst.sim_under (Subst.sim_dia hs hw) _ hΔz.root) Φ)
      exact key (ι' y) (Subst.idx_eq hc hc' hs hy) _ (hΔ.diaIn _) _ _

end Congr

end V12M
