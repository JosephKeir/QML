import QML.QML_v12m_Shift

/-!
# QML v12m — substitution

A substitution at some modal level sends each VISIBLE source address to an ENTRY over the current
target: an address (`ren`) or a term (`tm`).  Projection components are reached by projection
(`Subst.at`).  Under `□`, `◇_x` and binders the substitution is transformed pointwise
(`Subst.box`, `Subst.dia`, `Subst.under`).  Annotations are mapped by an address map `ι`;
`Subst.Coh` says the entries agree with it.

* The `□` case is literally `boxtm` of the substituted body — no out-map commutation.
* The `◇` case builds the new witness `ι x` directly; a term entry `◇_y u` for the witness
  contributes its body `u` (modal β).
* Under T, the `here` component of a term entry `□t` is `t` collapsed to the current level
  (`Term.collapse`); its annotation indices collapse accordingly (`Ann.idxAt`).
* Under 4, the kept component (`keep`) of a term entry `□t` is `□t` with its body shifted one view
  further in (`Term.shift`), and its annotation shifts accordingly.
* The contents of an address entry `w` inside `□` are at `w.inner` (`w.box`, or `w.keep.here`
  under T and 4).
* Under a binder the source slot `bnd d` goes to the target slot `bnd d'`, the other entries are
  weakened, and the address map is re-rooted there.

The instances the proof rules need all replace ONE root and leave every other address alone
(`Subst.single`), in any context: instantiation, substituting for a free variable, binding a free
variable to a slot, and (twice) pair elimination.
-/

namespace V12M

variable [ModalSys]

inductive SubE (σ : Signature) (Δ : Ctx) : Type where
  | hide
  | ren (w : VarSymb)
  | tm {T : VarType} {a : Ann T} (s : Term σ Δ T a)

namespace SubE

variable {σ : Signature} {Δ : Ctx}

def proj : SubE σ Δ → Step → SubE σ Δ
  | .ren w, s => .ren (.step w s)
  | .tm (.pair s _), .fst => .tm s
  | .tm (.pair _ t), .snd => .tm t
  | .tm (.boxtm t), .here =>
      if hT : ModalSys.T = true then .tm (Term.collapse (Ctx.collapses_boxIn_self hT Δ) t)
      else .hide
  | _, _ => .hide

def unbox : SubE σ Δ → SubE σ Δ.boxIn
  | .ren w => .ren w.inner
  | .tm (.boxtm t) => .tm t
  | _ => .hide

/-- The kept component of a necessary or possible entry, one view further in (under 4): `□t`
    with its body shifted, and `◇_y t` along `y.keep` with its body shifted (restriction commutes
    with the operations a possible term is built by). -/
def keepE : SubE σ Δ → SubE σ Δ.boxIn
  | .ren w => .ren (.step w .keep)
  | .tm (.boxtm t) =>
      if hF : ModalSys.Four = true then .tm (.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF Δ) t))
      else .hide
  | .tm (.diatm y hy t) =>
      if hK : ModalSys.Four = true then
        .tm (.diatm (.step y .keep) (Ctx.exists_keep_dia hK hy)
          (Term.shift (Ctx.shifts_diaIn_keep hK Δ y) t))
      else .hide
  | _ => .hide

def mono {Δ₁ Δ₂ : Ctx} (h : Δ₁.Le Δ₂) : SubE σ Δ₁ → SubE σ Δ₂
  | .hide => .hide
  | .ren w => .ren w
  | .tm s => .tm (Term.mono h s)

/-- Weakening a term entry is injective: an entry whose weakening is a weakened term is that
    term. -/
theorem eq_tm_of_mono {Δ₁ Δ₂ : Ctx} (h : Δ₁.Le Δ₂) {e : SubE σ Δ₁} {T : VarType} {a : Ann T}
    {t : Term σ Δ₁ T a} (he : e.mono h = .tm (Term.mono h t)) : e = .tm t := by
  cases e with
  | hide => cases he
  | ren _ => cases he
  | tm s =>
      change SubE.tm (Term.mono h s) = SubE.tm (Term.mono h t) at he
      injection he with hT ha hs
      subst hT
      cases ha
      rw [Term.mono_inj h (eq_of_heq hs)]

/-- The entry at the witness body, for the new witness `ιx` (modal β for a term entry). -/
def diaBody (ιx : VarSymb) : SubE σ Δ → SubE σ (Δ.diaIn ιx)
  | .ren _ => .ren (.step ιx .dia)
  | .tm (.diatm y _hy u) =>
      if h : y = ιx then .tm (Term.mono (by subst h; exact Ctx.Le.refl _) u) else .hide
  | _ => .hide

/-- The entry has plain type `T` in the target. -/
def OkRef : SubE σ Δ → VarType → Prop
  | .ren w, T => Δ.ref w = some T
  | .tm (T := U) _, T => U = T
  | .hide, _ => False

/-- Where an index below this entry lands. -/
def idxAlong : SubE σ Δ → List Step → VarSymb
  | .ren w, p => w.ext p
  | .tm (a := a) _, p => a.idxAt p
  | .hide, _ => .root (.free 0)

/-- A base-typed entry, as a term. -/
def toVar : (e : SubE σ Δ) → e.OkRef .Var → Term σ Δ .Var .var
  | .ren w, h => .var w h
  | .tm (.var v hv), _ => .var v hv
  | .tm (.func f), _ => .func f
  | .tm .unit, h => nomatch h
  | .tm (.pair _ _), h => nomatch h
  | .tm (.boxtm _), h => nomatch h
  | .tm (.diatm _ _ _), h => nomatch h
  | .hide, h => False.elim h

theorem proj_boxtm_here {A : VarType} {a : Ann A} (t : Term σ Δ.boxIn A a)
    (hT : ModalSys.T = true) :
    (SubE.tm (Term.boxtm t)).proj .here = .tm (Term.collapse (Ctx.collapses_boxIn_self hT Δ) t) :=
  dif_pos hT

theorem proj_mono {Δ Δ' : Ctx} (h : Δ.Le Δ') :
    ∀ (e : SubE σ Δ) (s : Step), (e.mono h).proj s = (e.proj s).mono h
  | .hide, _ => rfl
  | .ren _, _ => rfl
  | .tm t, s => by
      cases t with
      | boxtm t =>
          cases s with
          | here =>
              change (SubE.tm (Term.boxtm (Term.mono h.boxIn t))).proj .here =
                ((SubE.tm (Term.boxtm t)).proj .here).mono h
              by_cases hT : ModalSys.T = true
              · rw [proj_boxtm_here _ hT, proj_boxtm_here _ hT]
                exact congrArg SubE.tm (Term.collapse_mono _ _ h.boxIn h t)
              · rw [show (SubE.tm (Term.boxtm (Term.mono h.boxIn t))).proj .here = .hide from
                    dif_neg hT,
                  show (SubE.tm (Term.boxtm t)).proj .here = .hide from dif_neg hT]
                rfl
          | _ => rfl
      | _ => cases s <;> rfl

theorem keepE_tm {A : VarType} {a : Ann A} (t : Term σ Δ.boxIn A a)
    (hF : ModalSys.Four = true) :
    (SubE.tm (Term.boxtm t)).keepE = .tm (.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF Δ) t)) :=
  dif_pos hF

theorem keepE_dia {A : VarType} {a : Ann A} (y : VarSymb)
    (hy : ∃ X, Δ.ref y = some (.VTypeDia X)) (t : Term σ (Δ.diaIn y) A a)
    (hF : ModalSys.Four = true) :
    (SubE.tm (Term.diatm y hy t)).keepE = .tm (.diatm (.step y .keep)
      (Ctx.exists_keep_dia hF hy) (Term.shift (Ctx.shifts_diaIn_keep hF Δ y) t)) :=
  dif_pos hF

theorem keepE_dia_off {A : VarType} {a : Ann A} (y : VarSymb)
    (hy : ∃ X, Δ.ref y = some (.VTypeDia X)) (t : Term σ (Δ.diaIn y) A a)
    (hF : ¬ (ModalSys.Four = true)) :
    (SubE.tm (Term.diatm y hy t)).keepE = .hide :=
  dif_neg hF

theorem okRef_proj : ∀ {e : SubE σ Δ} {U T : VarType} {s : Step}, e.OkRef U → s.isStruct = true →
    U.step s = some T → (e.proj s).OkRef T
  | .ren w, U, T, s, he, hs, hst => by
      change (if s.isStruct then (Δ.ref w).bind (·.step s) else Δ (.step w s)) = some T
      rw [if_pos hs, he]
      exact hst
  | .hide, _, _, _, he, _, _ => False.elim he
  | .tm (T := U') s₀, U, T, s, he, hs, hst => by
      have hU : U' = U := he
      subst hU
      cases s with
      | fst =>
          cases s₀ <;> cases hst
          rfl
      | snd =>
          cases s₀ <;> cases hst
          rfl
      | box => cases hs
      | dia => cases hs
      | keep => cases hs
      | up _ _ => cases hs
      | «at» => cases hs
      | here =>
          cases s₀ with
          | boxtm t =>
              obtain ⟨hT, hAT⟩ := VarType.step_here hst
              subst hAT
              rw [proj_boxtm_here t hT]
              rfl
          | _ => cases hst

theorem idxAlong_proj : ∀ {e : SubE σ Δ} {U T : VarType} {s : Step} (p : List Step),
    e.OkRef U → s.isStruct = true → U.step s = some T →
      (e.proj s).idxAlong p = e.idxAlong (s :: p)
  | .ren _, _, _, _, _, _, _, _ => rfl
  | .hide, _, _, _, _, he, _, _ => False.elim he
  | .tm (T := U') s₀, U, T, s, p, he, hs, hst => by
      have hU : U' = U := he
      subst hU
      cases s with
      | fst => cases s₀ <;> rfl
      | snd => cases s₀ <;> rfl
      | box => cases hs
      | dia => cases hs
      | keep => cases hs
      | up _ _ => cases hs
      | «at» => cases hs
      | here =>
          cases s₀ with
          | boxtm t =>
              obtain ⟨hT, hAT⟩ := VarType.step_here hst
              subst hAT
              rw [proj_boxtm_here t hT]
              change (Ann.collapse 0 _).idxAt p = (Ann.idxAt _ p).collapse (Step.levels p)
              rw [Ann.idxAt_collapse, Nat.zero_add]
          | _ => cases hst

theorem okRef_unbox : ∀ {e : SubE σ Δ} {A : VarType}, e.OkRef (.VTypeBox A) → e.unbox.OkRef A
  | .ren _, _, he => Ctx.ref_inner he
  | .hide, _, he => False.elim he
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s
      rfl

theorem idxAlong_unbox (hk : ModalSys.keepOnly = false) :
    ∀ {e : SubE σ Δ} {A : VarType} (p : List Step),
      e.OkRef (.VTypeBox A) → e.unbox.idxAlong p = e.idxAlong (.box :: p)
  | .ren w, _, p, _ => by
      change w.inner.ext p = (VarSymb.step w .box).ext p
      rw [VarSymb.inner_box hk]
  | .hide, _, _, he => False.elim he
  | .tm (T := U) s, A, p, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s
      rfl

theorem okRef_keepE (hF : ModalSys.Four = true) : ∀ {e : SubE σ Δ} {A : VarType},
    e.OkRef (.VTypeBox A) → e.keepE.OkRef (.VTypeBox A)
  | .ren _, _, he => Ctx.ref_keep_of hF he
  | .hide, _, he => False.elim he
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s with
      | boxtm t =>
          rw [keepE_tm t hF]
          rfl

theorem idxAlong_keepE (hF : ModalSys.Four = true) : ∀ {e : SubE σ Δ} {A : VarType}
    (p : List Step), e.OkRef (.VTypeBox A) → e.keepE.idxAlong p = e.idxAlong (.keep :: p)
  | .ren _, _, _, _ => rfl
  | .hide, _, _, he => False.elim he
  | .tm (T := U) s, A, p, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s with
      | boxtm t =>
          rw [keepE_tm t hF]
          rfl

theorem okRef_keepE' (hF : ModalSys.Four = true) : ∀ {e : SubE σ Δ} {T : VarType},
    T.keepable = true → e.OkRef T → e.keepE.OkRef T
  | .ren _, _, hk, he => Ctx.ref_keep_of' hF he hk
  | .hide, _, _, he => False.elim he
  | .tm (T := U) s, T, hk, he => by
      have hU : U = T := he
      subst hU
      cases U with
      | VTypeBox A =>
          cases s with
          | boxtm t =>
              rw [keepE_tm t hF]
              rfl
      | VTypeDia A =>
          cases s with
          | diatm y hy t =>
              rw [keepE_dia y hy t hF]
              rfl
      | _ => cases hk

theorem idxAlong_keepE' (hF : ModalSys.Four = true) : ∀ {e : SubE σ Δ} {T : VarType}
    (p : List Step), T.keepable = true → e.OkRef T →
      e.keepE.idxAlong p = e.idxAlong (.keep :: p)
  | .ren _, _, _, _, _ => rfl
  | .hide, _, _, _, he => False.elim he
  | .tm (T := U) s, T, p, hk, he => by
      have hU : U = T := he
      subst hU
      cases U with
      | VTypeBox A =>
          cases s with
          | boxtm t =>
              rw [keepE_tm t hF]
              rfl
      | VTypeDia A =>
          cases s with
          | diatm y hy t =>
              rw [keepE_dia y hy t hF]
              rfl
      | _ => cases hk

/-- The index a kept possible entry reaches: its witness, kept. -/
theorem idxAlong_keep_dia {Δ : Ctx} : ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) →
    e.idxAlong [.keep] = .step (e.idxAlong []) .keep
  | .ren _, _, _ => rfl
  | .hide, _, he => False.elim he
  | .tm (T := U) s, X, he => by
      have hU : U = .VTypeDia X := he
      subst hU
      cases s
      rfl

theorem okRef_mono {Δ₁ Δ₂ : Ctx} (h : Δ₁.Le Δ₂) :
    ∀ {e : SubE σ Δ₁} {T : VarType}, e.OkRef T → (e.mono h).OkRef T
  | .ren _, _, he => h.ref he
  | .tm _, _, he => he
  | .hide, _, he => False.elim he

theorem mono_mono {Δ₁ Δ₂ Δ₃ : Ctx} (h₁ : Δ₁.Le Δ₂) (h₂ : Δ₂.Le Δ₃) :
    ∀ (e : SubE σ Δ₁), (e.mono h₁).mono h₂ = e.mono (h₁.trans h₂)
  | .hide => rfl
  | .ren _ => rfl
  | .tm t => congrArg SubE.tm (Term.mono_mono h₁ h₂ t)

theorem idxAlong_mono {Δ₁ Δ₂ : Ctx} (h : Δ₁.Le Δ₂) :
    ∀ (e : SubE σ Δ₁) (p : List Step), (e.mono h).idxAlong p = e.idxAlong p
  | .ren _, _ => rfl
  | .tm _, _ => rfl
  | .hide, _ => rfl

theorem okRef_diaBody {ιx : VarSymb} (hk : ModalSys.keepOpt = false) :
    ∀ {e : SubE σ Δ} {X : VarType},
    e.OkRef (.VTypeDia X) → e.idxAlong [] = ιx → (e.diaBody ιx).OkRef X
  | .ren w, X, he, hw => by
      have hw' : w = ιx := hw
      subst hw'
      exact Ctx.ref_diaIn_of he hk
  | .tm (.diatm y _hy u), X, he, hw => by
      have hw' : y = ιx := hw
      rw [show ((SubE.tm (Term.diatm y _hy u) : SubE σ Δ).diaBody ιx) =
        SubE.tm (Term.mono (by subst hw'; exact Ctx.Le.refl _) u) from dif_pos hw']
      exact VarType.VTypeDia.inj he
  | .tm (.var _ _), _, he, _ => nomatch he
  | .tm (.func _), _, he, _ => nomatch he
  | .tm .unit, _, he, _ => nomatch he
  | .tm (.pair _ _), _, he, _ => nomatch he
  | .tm (.boxtm _), _, he, _ => nomatch he
  | .hide, _, he, _ => False.elim he

theorem idxAlong_diaBody {ιx : VarSymb} : ∀ {e : SubE σ Δ} {X : VarType} (p : List Step),
    e.OkRef (.VTypeDia X) → e.idxAlong [] = ιx →
      (e.diaBody ιx).idxAlong p = e.idxAlong (.dia :: p)
  | .ren w, _, p, _, hw => by
      have hw' : w = ιx := hw
      subst hw'
      rfl
  | .tm (.diatm y _hy u), X, p, he, hw => by
      have hw' : y = ιx := hw
      rw [show ((SubE.tm (Term.diatm y _hy u) : SubE σ Δ).diaBody ιx) =
        SubE.tm (Term.mono (by subst hw'; exact Ctx.Le.refl _) u) from dif_pos hw']
      rfl
  | .tm (.var _ _), _, _, he, _ => nomatch he
  | .tm (.func _), _, _, he, _ => nomatch he
  | .tm .unit, _, _, he, _ => nomatch he
  | .tm (.pair _ _), _, _, he, _ => nomatch he
  | .tm (.boxtm _), _, _, he, _ => nomatch he
  | .hide, _, _, he, _ => False.elim he

theorem ref_witness {w : VarSymb} : ∀ {e : SubE σ Δ} {X : VarType},
    e.OkRef (.VTypeDia X) → e.idxAlong [] = w → ∃ Y, Δ.ref w = some (.VTypeDia Y)
  | .ren w', X, he, hw => by
      have hw' : w' = w := hw
      subst hw'
      exact ⟨X, he⟩
  | .tm (.diatm y hy _), _, _, hw => by
      have hw' : y = w := hw
      subst hw'
      exact hy
  | .tm (.var _ _), _, he, _ => nomatch he
  | .tm (.func _), _, he, _ => nomatch he
  | .tm .unit, _, he, _ => nomatch he
  | .tm (.pair _ _), _, he, _ => nomatch he
  | .tm (.boxtm _), _, he, _ => nomatch he
  | .hide, _, he, _ => False.elim he

end SubE

/-! ## Entries for witnesses (branch `wip/in-atom`, docs §12.16) -/

/-- ⭐**An entry for a witness**: another witness, or a witness read through a body — the image of
    the possible object `y : ◇X` one level out under `y ↦ ◇_z b` (`b` its content, modal β) — or
    one of the **optional values** (a witness is an optional variable, docs §12.57 (V)): absent
    (`◇⁰_y χ ↦ ⊥`) or present with the content `t` (`◇⁰_y χ ↦ χ[y.dia := t]`, modal β with no
    witness left).  An optional value has no address of its own (`WitE.Lands`). -/
inductive WitE (σ : Signature) (Δ : Ctx) : Type where
  | hide
  | ren (z : VarSymb)
  | tm (z : VarSymb) {A : VarType} {a : Ann A} (b : Term σ (Δ.optIn z) A a)
  | absent
  | val {A : VarType} {a : Ann A} (t : Term σ Δ A a)

/-- ⭐**A witness's own paths**: the witness itself (`[]`) and its content (`.dia :: q`).  The
    other paths below a possible address `y` are its items' (`y.keep`, …), which the item clause
    governs; a flattened `□`-child sends the kept item and the arrow witness to different roots
    (docs §12.57, the witness clause). -/
def WitPath : List Step → Prop
  | [] => True
  | .dia :: _ => True
  | _ :: _ => False

omit [ModalSys] in
theorem WitPath.nil : WitPath [] := trivial

omit [ModalSys] in
theorem WitPath.dia (q : List Step) : WitPath (.dia :: q) := trivial

namespace WitE

variable {σ : Signature} {Δ : Ctx}

def mono {Δ₁ Δ₂ : Ctx} (h : Δ₁.Le Δ₂) : WitE σ Δ₁ → WitE σ Δ₂
  | .hide => .hide
  | .ren z => .ren z
  | .tm z b => .tm z (Term.mono (h.optIn z) b)
  | .absent => .absent
  | .val t => .val (Term.mono h t)

/-- The entry is a witness of `Δ` whose content (read through the body) has type `X`, or an
    optional value of type `X`. -/
def OkW : WitE σ Δ → VarType → Prop
  | .ren z, X => Δ.wit z = some X
  | .tm z (A := A) _, X => (∃ Z, Δ.wit z = some Z) ∧ A = X
  | .absent, _ => True
  | .val (A := A) _, X => A = X
  | .hide, _ => False

/-- Where an index below this entry lands: as for the possible object it stands for (a present
    value's content's indices below `dia`; elsewhere an optional value has no address). -/
def idxAlong : WitE σ Δ → List Step → VarSymb
  | .ren z, p => z.ext p
  | .tm z (a := a) _, p => (Ann.dia z a).idxAt p
  | .absent, _ => .root (.free 0)
  | .val (a := a) _, p => (Ann.dia (.root (.free 0)) a).idxAt p
  | .hide, _ => .root (.free 0)

/-- ⭐**The paths along which the entry has an address**: a witness's own paths (`WitPath`) for an
    entry landing on a witness, the content's for a present value, none for an absent one. -/
def Lands : WitE σ Δ → List Step → Prop
  | .ren _, p => WitPath p
  | .tm _ _, p => WitPath p
  | .val _, .dia :: _ => True
  | _, _ => False

/-- The entry lands on a witness of the target (`ren`, `tm`): `◇⁰` survives the substitution. -/
def isWit : WitE σ Δ → Bool
  | .ren _ => true
  | .tm _ _ => true
  | _ => false

/-- The entry is a present value. -/
def isVal : WitE σ Δ → Bool
  | .val _ => true
  | _ => false

/-- A present value's content, as an entry. -/
def valBody : WitE σ Δ → SubE σ Δ
  | .val t => .tm t
  | _ => .hide

/-- The entry at the content, for the new witness `z` (modal β for a body), as `SubE.diaBody`. -/
def optBody (z : VarSymb) : WitE σ Δ → SubE σ (Δ.optIn z)
  | .ren _ => .ren (.step z .dia)
  | .tm w b => if h : w = z then .tm (Term.mono (by subst h; exact Ctx.Le.refl _) b) else .hide
  | .val t => .tm (Term.mono (Ctx.le_optIn Δ z) t)
  | .absent => .hide
  | .hide => .hide

theorem isWit_mono {Δ₁ Δ₂ : Ctx} (h : Δ₁.Le Δ₂) : ∀ e : WitE σ Δ₁, (e.mono h).isWit = e.isWit
  | .hide => rfl
  | .ren _ => rfl
  | .tm _ _ => rfl
  | .absent => rfl
  | .val _ => rfl

theorem lands_nil : ∀ {e : WitE σ Δ}, e.isWit = true → e.Lands []
  | .ren _, _ => trivial
  | .tm _ _, _ => trivial
  | .absent, h => nomatch h
  | .val _, h => nomatch h
  | .hide, h => nomatch h

theorem lands_dia : ∀ {e : WitE σ Δ}, (e.isWit = true ∨ e.isVal = true) → ∀ q, e.Lands (.dia :: q)
  | .ren _, _, _ => trivial
  | .tm _ _, _, _ => trivial
  | .val _, _, _ => trivial
  | .absent, h, _ => h.elim (fun h => nomatch h) (fun h => nomatch h)
  | .hide, h, _ => h.elim (fun h => nomatch h) (fun h => nomatch h)

theorem lands_mono {Δ₁ Δ₂ : Ctx} (h : Δ₁.Le Δ₂) (e : WitE σ Δ₁) (p : List Step) :
    (e.mono h).Lands p = e.Lands p := by
  cases e <;> (try rfl)
  rcases p with _ | ⟨s, q⟩
  · rfl
  · cases s <;> rfl

theorem isVal_mono {Δ₁ Δ₂ : Ctx} (h : Δ₁.Le Δ₂) : ∀ e : WitE σ Δ₁, (e.mono h).isVal = e.isVal
  | .hide => rfl
  | .ren _ => rfl
  | .tm _ _ => rfl
  | .absent => rfl
  | .val _ => rfl

theorem valBody_mono {Δ₁ Δ₂ : Ctx} (h : Δ₁.Le Δ₂) :
    ∀ e : WitE σ Δ₁, (e.mono h).valBody = e.valBody.mono h
  | .hide => rfl
  | .ren _ => rfl
  | .tm _ _ => rfl
  | .absent => rfl
  | .val _ => rfl

/-- A present value's content has its type. -/
theorem okRef_valBody : ∀ {e : WitE σ Δ} {X : VarType}, e.OkW X → e.isVal = true →
    e.valBody.OkRef X
  | .val _, _, he, _ => he
  | .ren _, _, _, h => nomatch h
  | .tm _ _, _, _, h => nomatch h
  | .absent, _, _, h => nomatch h
  | .hide, _, he, _ => False.elim he

/-- A present value's content's indices are the entry's below `dia`. -/
theorem idxAlong_valBody : ∀ {e : WitE σ Δ} (p : List Step), e.isVal = true →
    e.valBody.idxAlong p = e.idxAlong (.dia :: p)
  | .val _, _, _ => rfl
  | .ren _, _, h => nomatch h
  | .tm _ _, _, h => nomatch h
  | .absent, _, h => nomatch h
  | .hide, _, h => nomatch h

/-- An entry that fits, lands on no witness and is no present value is absent. -/
theorem absent_of {e : WitE σ Δ} {X : VarType} (he : e.OkW X) (hw : e.isWit = false)
    (hv : e.isVal = false) : e = .absent := by
  cases e with
  | absent => rfl
  | hide => exact False.elim he
  | ren _ => cases hw
  | tm _ _ => cases hw
  | val _ => cases hv

theorem okW_mono {Δ₁ Δ₂ : Ctx} (h : Δ₁.Le Δ₂) :
    ∀ {e : WitE σ Δ₁} {X : VarType}, e.OkW X → (e.mono h).OkW X
  | .ren _, _, he => h.wit _ _ he
  | .tm _ _, _, he => ⟨he.1.elim fun Z hZ => ⟨Z, h.wit _ _ hZ⟩, he.2⟩
  | .absent, _, _ => trivial
  | .val _, _, he => he
  | .hide, _, he => False.elim he

theorem idxAlong_mono {Δ₁ Δ₂ : Ctx} (h : Δ₁.Le Δ₂) :
    ∀ (e : WitE σ Δ₁) (p : List Step), (e.mono h).idxAlong p = e.idxAlong p
  | .ren _, _ => rfl
  | .tm _ _, _ => rfl
  | .absent, _ => rfl
  | .val _, _ => rfl
  | .hide, _ => rfl

/-- The witness an entry lands on is a witness of `Δ`. -/
theorem wit_of {z : VarSymb} : ∀ {e : WitE σ Δ} {X : VarType}, e.OkW X → e.isWit = true →
    e.idxAlong [] = z → ∃ Z, Δ.wit z = some Z
  | .ren w, X, he, _, hw => by
      have hw' : w = z := hw
      subst hw'
      exact ⟨X, he⟩
  | .tm w _, _, he, _, hw => by
      have hw' : w = z := hw
      subst hw'
      exact he.1
  | .absent, _, _, h, _ => nomatch h
  | .val _, _, _, h, _ => nomatch h
  | .hide, _, he, _, _ => False.elim he

theorem okRef_optBody {z : VarSymb} : ∀ {e : WitE σ Δ} {X : VarType}, e.OkW X →
    e.isWit = true → e.idxAlong [] = z → (e.optBody z).OkRef X
  | .absent, _, _, h, _ => nomatch h
  | .val _, _, _, h, _ => nomatch h
  | .ren w, _, he, _, hw => by
      have hw' : w = z := hw
      subst hw'
      exact (Ctx.ref_nonproj _ rfl).trans (Ctx.optIn_content he)
  | .tm w b, _, he, _, hw => by
      have hw' : w = z := hw
      rw [show (WitE.tm w b : WitE σ Δ).optBody z =
        SubE.tm (Term.mono (by subst hw'; exact Ctx.Le.refl _) b) from dif_pos hw']
      exact he.2
  | .hide, _, he, _, _ => False.elim he

theorem idxAlong_optBody {z : VarSymb} : ∀ {e : WitE σ Δ} {X : VarType} (p : List Step),
    e.OkW X → e.isWit = true → e.idxAlong [] = z →
      (e.optBody z).idxAlong p = e.idxAlong (.dia :: p)
  | .absent, _, _, _, h, _ => nomatch h
  | .val _, _, _, _, h, _ => nomatch h
  | .ren w, _, p, _, _, hw => by
      have hw' : w = z := hw
      subst hw'
      rfl
  | .tm w b, _, p, _, _, hw => by
      have hw' : w = z := hw
      rw [show (WitE.tm w b : WitE σ Δ).optBody z =
        SubE.tm (Term.mono (by subst hw'; exact Ctx.Le.refl _) b) from dif_pos hw']
      rfl
  | .hide, _, _, he, _, _ => False.elim he

theorem mono_mono {Δ₁ Δ₂ Δ₃ : Ctx} (h₁ : Δ₁.Le Δ₂) (h₂ : Δ₂.Le Δ₃) :
    ∀ e : WitE σ Δ₁, (e.mono h₁).mono h₂ = e.mono (h₁.trans h₂)
  | .hide => rfl
  | .ren _ => rfl
  | .absent => rfl
  | .val t => by
      change WitE.val (Term.mono h₂ (Term.mono h₁ t)) = _
      rw [Term.mono_mono]
      rfl
  | .tm z b => by
      change WitE.tm z (Term.mono (h₂.optIn z) (Term.mono (h₁.optIn z) b)) = _
      rw [Term.mono_mono]
      rfl

theorem optBody_mono {Δ' : Ctx} (h : Δ.Le Δ') (z : VarSymb) :
    ∀ e : WitE σ Δ, (e.optBody z).mono (h.optIn z) = (e.mono h).optBody z
  | .hide => rfl
  | .ren _ => rfl
  | .absent => rfl
  | .val t => by
      change SubE.tm (Term.mono (h.optIn z) (Term.mono (Ctx.le_optIn Δ z) t)) =
        SubE.tm (Term.mono (Ctx.le_optIn Δ' z) (Term.mono h t))
      rw [Term.mono_mono, Term.mono_mono]
  | .tm w b => by
      by_cases hw : w = z
      · subst hw
        rw [show (WitE.tm w b : WitE σ Δ).optBody w = SubE.tm (Term.mono (Ctx.Le.refl _) b)
            from dif_pos rfl,
          show ((WitE.tm w b : WitE σ Δ).mono h).optBody w =
            SubE.tm (Term.mono (Ctx.Le.refl _) (Term.mono (h.optIn w) b)) from dif_pos rfl]
        change SubE.tm (Term.mono _ (Term.mono _ b)) = SubE.tm (Term.mono _ (Term.mono _ b))
        rw [Term.mono_mono, Term.mono_mono]
      · rw [show (WitE.tm w b : WitE σ Δ).optBody z = .hide from dif_neg hw,
          show ((WitE.tm w b : WitE σ Δ).mono h).optBody z = .hide from dif_neg hw]
        rfl

end WitE

namespace SubE

variable {σ : Signature} {Δ : Ctx}

/-- ⭐The witness entry of a possible object's entry, one view in: the same address, or (for
    `◇_z b`, with `Opt` on) the witness `z` read through the same body. -/
def toWit : SubE σ Δ → WitE σ Δ.boxIn
  | .ren w => .ren w
  | .tm (.diatm z hz b) =>
      if hO : ModalSys.Opt = true ∧ ModalSys.keepOpt = false then
        .tm z (Term.mono (by
          obtain ⟨X, hX⟩ := hz; exact Ctx.le_diaIn_boxIn_optIn hO.1 hX hO.2) b)
      else .hide
  | _ => .hide

theorem okW_toWit (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) → e.toWit.OkW X
  | .ren _, _, he => Ctx.boxIn_wit.mpr ⟨hO, hk, he⟩
  | .tm (.diatm z hz b), X, he => by
      change (if hO : ModalSys.Opt = true ∧ ModalSys.keepOpt = false then _
        else WitE.hide).OkW X
      rw [dif_pos ⟨hO, hk⟩]
      obtain ⟨Z, hZ⟩ := hz
      exact ⟨⟨Z, Ctx.boxIn_wit.mpr ⟨hO, hk, hZ⟩⟩, VarType.VTypeDia.inj he⟩
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.boxtm _), _, he => nomatch he
  | .hide, _, he => False.elim he

/-- A possible object's witness entry lands on a witness. -/
theorem isWit_toWit (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) → e.toWit.isWit = true
  | .ren _, _, _ => rfl
  | .tm (.diatm z hz b), X, _ => by
      change (if hO : ModalSys.Opt = true ∧ ModalSys.keepOpt = false then _
        else WitE.hide).isWit = true
      rw [dif_pos ⟨hO, hk⟩]
      rfl
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.boxtm _), _, he => nomatch he
  | .hide, _, he => False.elim he

theorem idxAlong_toWit (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) :
    ∀ {e : SubE σ Δ} {X : VarType} (p : List Step), e.OkRef (.VTypeDia X) →
      e.toWit.idxAlong p = e.idxAlong p
  | .ren _, _, _, _ => rfl
  | .tm (.diatm z hz b), X, p, _ => by
      change (if hO : ModalSys.Opt = true ∧ ModalSys.keepOpt = false then _
        else WitE.hide).idxAlong p = _
      rw [dif_pos ⟨hO, hk⟩]
      rfl
  | .tm (.var _ _), _, _, he => nomatch he
  | .tm (.func _), _, _, he => nomatch he
  | .tm .unit, _, _, he => nomatch he
  | .tm (.pair _ _), _, _, he => nomatch he
  | .tm (.boxtm _), _, _, he => nomatch he
  | .hide, _, _, he => False.elim he

/-- The witness entry's content is the body's, read in the witness's view. -/
theorem toWit_optBody (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) (z : VarSymb) :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) →
      ∀ L : (Δ.diaIn z).Le (Δ.boxIn.optIn z), e.toWit.optBody z = (e.diaBody z).mono L
  | .ren _, _, _, _ => rfl
  | .tm (.diatm y hy u), _, _, L => by
      obtain ⟨Y, hY⟩ := hy
      change (if hO' : ModalSys.Opt = true ∧ ModalSys.keepOpt = false then
        WitE.tm y (Term.mono (Ctx.le_diaIn_boxIn_optIn hO'.1 hY hO'.2) u)
          else WitE.hide).optBody z =
        (SubE.diaBody z (SubE.tm (Term.diatm y ⟨Y, hY⟩ u))).mono L
      rw [dif_pos ⟨hO, hk⟩]
      by_cases hyz : y = z
      · subst hyz
        rw [show (WitE.tm y (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY hk) u) :
              WitE σ Δ.boxIn).optBody y = SubE.tm (Term.mono (Ctx.Le.refl _)
                (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY hk) u)) from dif_pos rfl,
          show SubE.diaBody y (SubE.tm (Term.diatm y ⟨Y, hY⟩ u)) =
            SubE.tm (Term.mono (Ctx.Le.refl _) u) from dif_pos rfl]
        change SubE.tm _ = SubE.tm (Term.mono L (Term.mono (Ctx.Le.refl _) u))
        simp only [Term.mono_mono]
      · rw [show (WitE.tm y (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY hk) u) :
              WitE σ Δ.boxIn).optBody z = .hide from dif_neg hyz,
          show SubE.diaBody z (SubE.tm (Term.diatm y ⟨Y, hY⟩ u)) = .hide from dif_neg hyz]
        rfl
  | .tm (.var _ _), _, he, _ => nomatch he
  | .tm (.func _), _, he, _ => nomatch he
  | .tm .unit, _, he, _ => nomatch he
  | .tm (.pair _ _), _, he, _ => nomatch he
  | .tm (.boxtm _), _, he, _ => nomatch he
  | .hide, _, he, _ => False.elim he

end SubE

/-! ## Substitutions at a modal level -/

/-- One home level of a substitution: entries and witness entries over that home's target. -/
structure SubstLevel (σ : Signature) (H : Ctx) where
  ty : VarSymb → SubE σ H
  wit : VarSymb → WitE σ H

/-- The identity at a level. -/
def SubstLevel.id (σ : Signature) (H : Ctx) : SubstLevel σ H :=
  ⟨fun v => .ren v, fun y => .ren y⟩

/-- ⭐**A substitution's homes above a home `H`** (`⇑`, docs §12.65, §12.67): each level's
    substitution, or none where that home is not reachable (B1's `ret`), then the home's own
    homes.  Structural recursion on `H`, as `Frame.StackC`. -/
def SubstStackC (σ : Signature) : Ctx → Type
  | ⟨ty, wit, wd, ac, none⟩ => Option (SubstLevel σ ⟨ty, wit, wd, ac, none⟩) × PUnit
  | ⟨ty, wit, wd, ac, some H'⟩ =>
      Option (SubstLevel σ ⟨ty, wit, wd, ac, some H'⟩) × SubstStackC σ H'
termination_by structural H => H

/-- ⭐**A substitution's homes** (`⇑`, docs §12.65, §12.67), indexed by the target's home. -/
def SubstStack (σ : Signature) : Option Ctx → Type
  | none => PUnit
  | some H => SubstStackC σ H

namespace SubstStack

variable {σ : Signature}

/-- Push a home level (absent where that home is not reachable). -/
def push {H : Ctx} (l : Option (SubstLevel σ H)) (s : SubstStack σ H.home) :
    SubstStack σ (some H) := by
  rcases H with ⟨_, _, _, _, _ | _⟩ <;> exact Prod.mk l s

/-- The top level. -/
def top {H : Ctx} (s : SubstStack σ (some H)) : Option (SubstLevel σ H) := by
  rcases H with ⟨_, _, _, _, _ | _⟩ <;> exact Prod.fst s

/-- The rest: the top home's own homes. -/
def rest {H : Ctx} (s : SubstStack σ (some H)) : SubstStack σ H.home := by
  rcases H with ⟨_, _, _, _, _ | _⟩ <;> exact Prod.snd s

@[simp] theorem top_push {H : Ctx} (l : Option (SubstLevel σ H)) (s : SubstStack σ H.home) :
    (push l s).top = l := by
  rcases H with ⟨_, _, _, _, _ | _⟩ <;> rfl

@[simp] theorem rest_push {H : Ctx} (l : Option (SubstLevel σ H)) (s : SubstStack σ H.home) :
    (push l s).rest = s := by
  rcases H with ⟨_, _, _, _, _ | _⟩ <;> rfl

end SubstStack

/-- The identity's homes above a home. -/
def SubstStackC.id (σ : Signature) : (H : Ctx) → SubstStackC σ H
  | ⟨_, _, _, _, none⟩ => (some (SubstLevel.id σ _), PUnit.unit)
  | ⟨_, _, _, _, some H'⟩ => (some (SubstLevel.id σ _), SubstStackC.id σ H')
termination_by structural H => H

/-- ⭐**The identity's homes**: every level present and the identity.  The homes of a
    substitution built within one level (`Subst.single`, …), whose source and target share
    their home. -/
def SubstStack.id (σ : Signature) : (o : Option Ctx) → SubstStack σ o
  | none => PUnit.unit
  | some H => SubstStackC.id σ H

/-- A substitution at some modal level: an entry for every address, and one for every witness
    (branch `wip/in-atom`, docs §12.16). -/
structure Subst (σ : Signature) (Δ : Ctx) where
  ty : VarSymb → SubE σ Δ
  wit : VarSymb → WitE σ Δ := fun _ => .hide
  /-- ⭐`⇑`'s **homes** (docs §12.65): the substitutions at the target's homes, set by `box` and
      `dia` and copied by every other operation.  Only with `⇑` in force (`ModalSys.upOn`);
      dismissed by default while it is off (`ModalSys.upOn_false`). -/
  home : ModalSys.upOn = true → SubstStack σ Δ.home := by
    intro hU; exact absurd hU (by rw [ModalSys.upOn_false]; decide)

theorem Subst.ext' {σ : Signature} {Δ : Ctx} {θ θ' : Subst σ Δ} (hty : ∀ v, θ.ty v = θ'.ty v)
    (hwit : ∀ y, θ.wit y = θ'.wit y)
    (hh : ∀ hU, θ.home hU = θ'.home hU := by
      intro hU; exact absurd hU (by rw [ModalSys.upOn_false]; decide)) : θ = θ' := by
  obtain ⟨t₁, w₁, h₁⟩ := θ
  obtain ⟨t₂, w₂, h₂⟩ := θ'
  have e₁ : t₁ = t₂ := funext hty
  have e₂ : w₁ = w₂ := funext hwit
  have e₃ : h₁ = h₂ := funext hh
  subst e₁ e₂ e₃
  rfl

instance {σ : Signature} {Δ : Ctx} : CoeFun (Subst σ Δ) (fun _ => VarSymb → SubE σ Δ) :=
  ⟨Subst.ty⟩

/-- A substitution written as a function: no witness has an image. -/
instance {σ : Signature} {Δ : Ctx} : Coe (VarSymb → SubE σ Δ) (Subst σ Δ) :=
  ⟨fun f => { ty := f }⟩

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- The entry reachable at an address: projection components by projection. -/
def «at» (θ : Subst σ Δ) : VarSymb → SubE σ Δ
  | .root r => θ (.root r)
  | .step v s => if s.isStruct then (θ.at v).proj s else θ (.step v s)

/-- A witness clause with nothing to check: `Opt` off (`opt_off`), no arrow witnesses in a `□`
    view (`ModalSys.NoArrowWit`), or no witnesses. -/
macro "wit_triv" : tactic => `(tactic| first
  | exact fun hO => absurd hO (by rw [show ModalSys.Opt = false by opt_off]; decide)
  | (intro _ _ _ h; nowit_at h)
  | (intro _ _ _ _ h; nowit_at h)
  | exact fun _ _ _ h => nomatch h
  | exact fun _ _ _ _ h => nomatch h)

/-- An identity-content clause with nothing to check: `Opt` off (`opt_off`), or T off. -/
macro "witT_triv" : tactic => `(tactic| first
  | exact fun _ _ _ h => absurd (Ctx.witT_spec h).2.1
      (by rw [show ModalSys.Opt = false by opt_off]; decide)
  | exact fun _ _ _ h => ModalSys.NoT.absurd (Ctx.witT_spec h).1
  | (intro _ _ _ _ h _; cases h; done))

/-! ### The identity view (M2, docs §12.30) -/

/-- ⭐**The entry at an identity content**, for the identity witness `z`, read off the entry at
    its possible object: a renaming goes to the image's identity content, a possible term
    `diatm z b` to its body collapsed onto the identity view (`Ctx.collapses_diaIn_optInT`). -/
def _root_.V12M.SubE.atBody (z : VarSymb) : SubE σ Δ → SubE σ (Δ.optInT z)
  | .ren _ => .ren (.step z .at)
  | .tm (.diatm x hx b) =>
      if h : ModalSys.T = true ∧ ModalSys.Opt = true ∧ x = z then
        .tm (Term.collapse (Ctx.collapses_diaIn_optInT' h hx) b)
      else .hide
  | _ => .hide

theorem _root_.V12M.SubE.atBody_mono {Δ' : Ctx} (h : Δ.Le Δ') (z : VarSymb) :
    ∀ e : SubE σ Δ, (e.atBody z).mono (h.optInT z) = (e.mono h).atBody z
  | .hide => rfl
  | .ren _ => rfl
  | .tm s => by
      cases s with
      | diatm x hx b =>
          change (if hc : ModalSys.T = true ∧ ModalSys.Opt = true ∧ x = z then
              SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' hc hx) b) else SubE.hide).mono
                (h.optInT z) =
            (if hc : ModalSys.T = true ∧ ModalSys.Opt = true ∧ x = z then
              SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' hc
                (hx.imp fun _ hX => h.ref hX)) (Term.mono (h.diaIn x) b))
              else SubE.hide)
          by_cases hc : ModalSys.T = true ∧ ModalSys.Opt = true ∧ x = z
          · rw [dif_pos hc, dif_pos hc]
            exact congrArg SubE.tm (Term.collapse_mono _ _ (h.diaIn x) (h.optInT z) b).symm
          · rw [dif_neg hc, dif_neg hc]
            rfl
      | _ => rfl

theorem _root_.V12M.SubE.okRef_atBody (hT : ModalSys.T = true) (hO : ModalSys.Opt = true)
    {z : VarSymb} {X : VarType} :
    ∀ {e : SubE σ Δ}, e.OkRef (.VTypeDia X) → e.idxAlong [] = z → (e.atBody z).OkRef X
  | .ren w, he, hz => by
      have hw : w = z := hz
      subst hw
      exact (Ctx.ref_nonproj _ rfl).trans (Ctx.optInT_content (Ctx.witT_of hT hO he))
  | .tm s, he, hz => by
      cases s with
      | diatm x hx b =>
          have hxz : x = z := hz
          change (if h : ModalSys.T = true ∧ ModalSys.Opt = true ∧ x = z then
            SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' h hx) b) else .hide).OkRef X
          rw [dif_pos ⟨hT, hO, hxz⟩]
          exact VarType.VTypeDia.inj he
      | _ => cases he
  | .hide, he, _ => he.elim

theorem _root_.V12M.SubE.idxAlong_atBody (hT : ModalSys.T = true) (hO : ModalSys.Opt = true)
    {z : VarSymb} {X : VarType} (p : List Step) :
    ∀ {e : SubE σ Δ}, e.OkRef (.VTypeDia X) → e.idxAlong [] = z →
      (e.atBody z).idxAlong p = e.idxAlong (.at :: p)
  | .ren w, _, hz => by
      have hw : w = z := hz
      subst hw
      rfl
  | .tm s, he, hz => by
      cases s with
      | diatm x hx b =>
          have hxz : x = z := hz
          change (if h : ModalSys.T = true ∧ ModalSys.Opt = true ∧ x = z then
            SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' h hx) b) else .hide).idxAlong p = _
          rw [dif_pos ⟨hT, hO, hxz⟩]
          exact (Ann.idxAt_collapse _ 0 p).trans (by rw [Nat.zero_add]; rfl)
      | _ => cases he
  | .hide, he, _ => he.elim

/-- ⭐**The content entry under T and 4 with `Opt`** (docs §12.53): `◇_x`'s content is
    `x.keep.at`, so its entry is the identity content of the kept entry, `SubE.atBody` of
    `SubE.keepE`, read in `◇_ιx`'s view (`Ctx.le_optInT_diaIn`).  A renaming goes to
    `ιx.keep.at`, a possible term `◇_ιx b` to its kept body collapsed at the identity. -/
def _root_.V12M.SubE.keptAt (hk : ModalSys.keepOpt = true) (ιx : VarSymb) (e : SubE σ Δ) :
    SubE σ (Δ.diaIn ιx) :=
  (e.keepE.atBody (.step ιx .keep)).mono (Ctx.le_optInT_diaIn hk Δ ιx)

theorem _root_.V12M.SubE.okRef_keptAt (hk : ModalSys.keepOpt = true) {ιx : VarSymb}
    {X : VarType} {e : SubE σ Δ} (he : e.OkRef (.VTypeDia X)) (hw : e.idxAlong [] = ιx) :
    (e.keptAt hk ιx).OkRef X := by
  obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk'
  refine SubE.okRef_mono _ (SubE.okRef_atBody hT hO (SubE.okRef_keepE' hF VarType.keepable_dia he)
    ?_)
  rw [SubE.idxAlong_keepE' hF [] VarType.keepable_dia he, SubE.idxAlong_keep_dia he, hw]

theorem _root_.V12M.SubE.idxAlong_keptAt (hk : ModalSys.keepOpt = true) {ιx : VarSymb}
    {X : VarType} {e : SubE σ Δ} (p : List Step) (he : e.OkRef (.VTypeDia X))
    (hw : e.idxAlong [] = ιx) :
    (e.keptAt hk ιx).idxAlong p = e.idxAlong (.keep :: .at :: p) := by
  obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk'
  unfold SubE.keptAt
  rw [SubE.idxAlong_mono, SubE.idxAlong_atBody hT hO p
    (SubE.okRef_keepE' hF VarType.keepable_dia he)
    (by rw [SubE.idxAlong_keepE' hF [] VarType.keepable_dia he, SubE.idxAlong_keep_dia he, hw]),
    SubE.idxAlong_keepE' hF _ VarType.keepable_dia he]

/-- The entries fit the visible non-projection addresses (projections follow by projection). -/
structure Ok (Γ : Ctx) (θ : Subst σ Δ) : Prop where
  ty : ∀ v T, v.lastProj = false → Γ v = some T → (θ v).OkRef T
  /-- Witness clauses are read only by `◇⁰`, which exists only with `Opt` on. -/
  wit : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → (θ.wit y).OkW X

instance {Γ : Ctx} {θ : Subst σ Δ} :
    CoeFun (Ok Γ θ) (fun _ => ∀ v T, v.lastProj = false → Γ v = some T → (θ v).OkRef T) :=
  ⟨Ok.ty⟩

/-- The coherence clauses at one level (`Coh` adds the homes). -/
structure CohL (ι : VarSymb → VarSymb) (Γ : Ctx) (θ : Subst σ Δ) : Prop where
  /-- Along up-free paths only (docs §12.67): types and annotations walk no up step. -/
  ty : ∀ v T, Γ.ref v = some T → ∀ p, Step.UpFree p → (θ.at v).idxAlong p = ι (v.ext p)
  /-- A witness's image lands where the possible object it stands for does, along the paths
      where the entry has an address (`WitE.Lands`: the witness's own paths, `WitPath`). -/
  wit : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → ∀ p, (θ.wit y).Lands p →
    Step.UpFree p → (θ.wit y).idxAlong p = ι (y.ext p)
  /-- ⭐An **opened** witness (its content `y.dia` in view: inside `◇_y`, or `◇⁰_y`) has its
      content's entry read through its own entry: re-opening the image changes nothing. -/
  opened : ModalSys.Opt = true → ∀ y X z, Γ.wit y = some X → Γ (.step y .dia) = some X →
    (θ.wit y).idxAlong [] = z → (θ (.step y .dia)).mono (Ctx.le_optIn Δ z) = (θ.wit y).optBody z
  /-- ⭐An opened witness goes to an opened one: the image's content is in view as well.  What
      makes the environment a substitution induces respect its opened witnesses
      (`Model.substEnv`). -/
  openedTo : ModalSys.Opt = true → ∀ y X z, Γ.wit y = some X → Γ (.step y .dia) = some X →
    (θ.wit y).idxAlong [] = z → (θ.wit y).isWit = true →
      ∃ Z, Δ.wit z = some Z ∧ Δ (.step z .dia) = some Z
  /-- ⭐An opened **identity** content (`y.at` in view, inside `◇⁰ᵀ_y`) has its entry read through
      its possible object's entry (`SubE.atBody`), as `opened` for a witness's content (M2).  The
      default holds with `Opt` or T off (`witT_triv`). -/
  openedT : ∀ y X z, Γ.witT y = some X → Γ (.step y .at) = some X →
    (θ.at y).idxAlong [] = z →
      (θ (.step y .at)).mono (Ctx.le_optInT Δ z) = (θ.at y).atBody z := by
    witT_triv
  /-- An opened identity content goes to an opened one. -/
  openedToT : ∀ y X z, Γ.witT y = some X → Γ (.step y .at) = some X →
    (θ.at y).idxAlong [] = z → ∃ Z, Δ.witT z = some Z ∧ Δ (.step z .at) = some Z := by
    witT_triv

/-- A home level as a substitution of that home, with the homes above it. -/
def _root_.V12M.SubstStack.toSubst {H : Ctx} (st : SubstStack σ (some H)) (l : SubstLevel σ H) :
    Subst σ H where
  ty := l.ty
  wit := l.wit
  home _ := st.rest

/-- ⭐**A substitution's homes fit the source's homes**, from the home `G` up (docs §12.67):
    where the source has a home the target has one, and where the substitution's level there is
    present it fits that home (`Ok`, `CohL`, with the same `ι`), and so on up.  An absent level
    asks nothing more. -/
def HomesFitC (ι : VarSymb → VarSymb) : (G : Ctx) → (o : Option Ctx) → SubstStack σ o → Prop
  | ⟨_, _, _, _, _⟩, none, _ => False
  | ⟨ty, wit, wd, ac, none⟩, some _, st =>
      match st.top with
      | none => True
      | some l => Ok ⟨ty, wit, wd, ac, none⟩ (st.toSubst l) ∧
          CohL ι ⟨ty, wit, wd, ac, none⟩ (st.toSubst l)
  | ⟨ty, wit, wd, ac, some G₀⟩, some H', st =>
      match st.top with
      | none => True
      | some l => (Ok ⟨ty, wit, wd, ac, some G₀⟩ (st.toSubst l) ∧
          CohL ι ⟨ty, wit, wd, ac, some G₀⟩ (st.toSubst l)) ∧ HomesFitC ι G₀ H'.home st.rest
termination_by structural G => G

/-- ⭐**A substitution's homes fit the source's** (`⇑` in force; docs §12.67). -/
def HomesFit (ι : VarSymb → VarSymb) (Γ : Ctx) (θ : Subst σ Δ) : Prop :=
  ∀ hU : ModalSys.upOn = true,
    match Γ.home with
    | none => True
    | some G => HomesFitC ι G Δ.home (θ.home hU)

/-- ⭐**Coherence**: at the substitution's own level (`CohL`) and, with `⇑` in force, at its
    homes (`HomesFit`, dismissed by default while `⇑` is off). -/
structure Coh (ι : VarSymb → VarSymb) (Γ : Ctx) (θ : Subst σ Δ) : Prop extends CohL ι Γ θ where
  home : HomesFit ι Γ θ := by up_triv

instance {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} :
    CoeFun (Coh ι Γ θ) (fun _ => ∀ v T, Γ.ref v = some T → ∀ p, Step.UpFree p →
      (θ.at v).idxAlong p = ι (v.ext p)) :=
  ⟨fun h v T hv p hp => h.ty v T hv p hp⟩

/-- Into `□`: the contents, and each possible object's witness entry (`SubE.toWit`). -/
def box (θ : Subst σ Δ) : Subst σ Δ.boxIn where
  ty v :=
    match v with
    | .step u .box => (θ.at u).unbox
    | .step u .keep => (θ.at u).keepE
    | _ => .hide
  wit y := (θ.at y).toWit
  home hU := SubstStack.push (some ⟨θ.ty, θ.wit⟩) (θ.home hU)

def dia (θ : Subst σ Δ) (x ιx : VarSymb) : Subst σ (Δ.diaIn ιx) where
  ty v :=
    match v with
    | .step u .dia => if u = x then (θ.at x).diaBody ιx else .hide
    | .step u .at =>
        if h : ModalSys.keepOpt = true ∧ u = .step x .keep then (θ.at x).keptAt h.1 ιx
        else .hide
    | .step u .box => (θ.at u).unbox.mono (Ctx.le_boxIn_diaIn Δ ιx)
    | .step u .keep => (θ.at u).keepE.mono (Ctx.le_boxIn_diaIn Δ ιx)
    | _ => .hide
  wit y := (θ.at y).toWit.mono (Ctx.le_boxIn_diaIn Δ ιx)
  home hU := SubstStack.push (some ⟨θ.ty, θ.wit⟩) (θ.home hU)

/-- Under a binder: the source slot goes to the target slot; everything else is weakened. -/
def under (θ : Subst σ Δ) (d d' : ℕ) (T : VarType) (h : Δ (.root (.bnd d')) = none) :
    Subst σ (Δ.insert (.bnd d') T) where
  ty v := if v = .root (.bnd d) then .ren (.root (.bnd d')) else (θ v).mono (Ctx.le_insert h T)
  wit y := (θ.wit y).mono (Ctx.le_insert h T)
  home := θ.home

/-- ⭐Into the view of the witness `y` (`◇⁰_y`), its image `z`: the content goes to `z.dia`, or
    to the body (modal β); everything else is weakened.  As `Subst.dia`. -/
def optIn (θ : Subst σ Δ) (y z : VarSymb) : Subst σ (Δ.optIn z) where
  ty v := if v = .step y .dia then (θ.wit y).optBody z else (θ v).mono (Ctx.le_optIn Δ z)
  wit y' := (θ.wit y').mono (Ctx.le_optIn Δ z)
  home := θ.home

theorem optIn_content (θ : Subst σ Δ) (y z : VarSymb) :
    θ.optIn y z (.step y .dia) = (θ.wit y).optBody z := if_pos rfl

theorem optIn_ne (θ : Subst σ Δ) {y v : VarSymb} (z : VarSymb) (hv : v ≠ .step y .dia) :
    θ.optIn y z v = (θ v).mono (Ctx.le_optIn Δ z) := if_neg hv

theorem at_nonproj (θ : Subst σ Δ) : ∀ {v : VarSymb}, v.lastProj = false → θ.at v = θ v
  | .root _, _ => rfl
  | .step v s, h => by
      change (if s.isStruct then (θ.at v).proj s else θ (.step v s)) = _
      have hs : s.isStruct = false := h
      rw [if_neg (Bool.eq_false_iff.mp hs)]

theorem okRef_at {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ) :
    ∀ {v : VarSymb} {T : VarType}, Γ.ref v = some T → (θ.at v).OkRef T := by
  intro v
  induction v with
  | root r => intro T hv; exact hθ _ _ rfl hv
  | step v s ih =>
      intro T hv
      simp only [Ctx.ref, Subst.at] at hv ⊢
      split_ifs at hv ⊢ with hs
      · cases hU : Γ.ref v with
        | none => rw [hU] at hv; cases hv
        | some U =>
            rw [hU] at hv
            exact SubE.okRef_proj (ih hU) hs hv
      · exact hθ _ _ (show (VarSymb.step v s).lastProj = false from Bool.eq_false_iff.mpr hs) hv

/-- Coherence follows from coherence on the visible non-projection addresses. -/
theorem coh_of {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hvis : ∀ v T, v.lastProj = false → Γ v = some T → ∀ p, Step.UpFree p →
      (θ v).idxAlong p = ι (v.ext p))
    (hwit : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → ∀ p, (θ.wit y).Lands p →
      Step.UpFree p → (θ.wit y).idxAlong p = ι (y.ext p) := by wit_triv)
    (hopen : ModalSys.Opt = true → ∀ y X z, Γ.wit y = some X → Γ (.step y .dia) = some X →
      (θ.wit y).idxAlong [] = z →
      (θ (.step y .dia)).mono (Ctx.le_optIn Δ z) = (θ.wit y).optBody z := by wit_triv)
    (hopenTo : ModalSys.Opt = true → ∀ y X z, Γ.wit y = some X → Γ (.step y .dia) = some X →
      (θ.wit y).idxAlong [] = z → (θ.wit y).isWit = true →
        ∃ Z, Δ.wit z = some Z ∧ Δ (.step z .dia) = some Z := by
      wit_triv)
    (hopenT : ∀ y X z, Γ.witT y = some X → Γ (.step y .at) = some X →
      (θ.at y).idxAlong [] = z →
        (θ (.step y .at)).mono (Ctx.le_optInT Δ z) = (θ.at y).atBody z := by
      witT_triv)
    (hopenToT : ∀ y X z, Γ.witT y = some X → Γ (.step y .at) = some X →
      (θ.at y).idxAlong [] = z → ∃ Z, Δ.witT z = some Z ∧ Δ (.step z .at) = some Z := by
      witT_triv)
    (hhome : HomesFit ι Γ θ := by up_triv) :
    Coh ι Γ θ := by
  refine ⟨⟨?_, hwit, hopen, hopenTo, hopenT, hopenToT⟩, hhome⟩
  intro v
  induction v with
  | root r => intro T hv p hp; exact hvis _ _ rfl hv p hp
  | step v s ih =>
      intro T hv p hp
      simp only [Ctx.ref] at hv
      simp only [Subst.at]
      split_ifs at hv ⊢ with hs
      · cases hU : Γ.ref v with
        | none => rw [hU] at hv; cases hv
        | some U =>
            rw [hU] at hv
            rw [SubE.idxAlong_proj p (okRef_at hθ hU) hs hv,
              ih U hU (s :: p) (hp.cons (Step.ne_up_of_isStruct hs))]
            rfl
      · exact hvis _ _ (show (VarSymb.step v s).lastProj = false from Bool.eq_false_iff.mpr hs)
          hv p hp

/-- An opened identity content of the source, for a substitution that weakens `θ` at the
    possible object and at its content. -/
theorem openedT_of_mono {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} {Δ' : Ctx}
    {θ' : Subst σ Δ'} (hle : Δ.Le Δ') (hc : Coh ι Γ θ) {y z : VarSymb} {X : VarType}
    (hwT : Γ.witT y = some X) (hyd : Γ (.step y .at) = some X)
    (hat : θ'.at y = (θ.at y).mono hle) (hent : θ' (.step y .at) = (θ (.step y .at)).mono hle)
    (hz : (θ'.at y).idxAlong [] = z) :
    (θ' (.step y .at)).mono (Ctx.le_optInT Δ' z) = (θ'.at y).atBody z := by
  rw [hat] at hz ⊢
  rw [SubE.idxAlong_mono] at hz
  rw [hent, ← SubE.atBody_mono, ← hc.openedT y X z hwT hyd hz]
  simp only [SubE.mono_mono]

theorem openedToT_of_mono {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} {Δ' : Ctx}
    {θ' : Subst σ Δ'} (hle : Δ.Le Δ') (hc : Coh ι Γ θ) {y z : VarSymb} {X : VarType}
    (hwT : Γ.witT y = some X) (hyd : Γ (.step y .at) = some X)
    (hat : θ'.at y = (θ.at y).mono hle) (hz : (θ'.at y).idxAlong [] = z) :
    ∃ Z, Δ'.witT z = some Z ∧ Δ' (.step z .at) = some Z := by
  rw [hat, SubE.idxAlong_mono] at hz
  obtain ⟨Z, hZ, hZd⟩ := hc.openedToT y X z hwT hyd hz
  exact ⟨Z, hle.witT hZ, hle.ty _ _ hZd⟩

theorem ok_box {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ) : Ok Γ.boxIn θ.box := by
  refine ⟨fun v T _ hv => ?_, fun _ y X hy => ?_⟩
  swap
  · obtain ⟨hO, hk, hu⟩ := Ctx.boxIn_wit.mp hy
    exact SubE.okW_toWit hO hk (okRef_at hθ hu)
  match v with
  | .step u .box => exact SubE.okRef_unbox (okRef_at hθ (Ctx.boxIn_step_box hv))
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep hv
      exact SubE.okRef_keepE' hF hk (okRef_at hθ hu)
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

/-- `Subst.at` reads only the entries. -/
theorem at_congr {θ θ' : Subst σ Δ} (hty : θ.ty = θ'.ty) : θ.at = θ'.at := by
  funext v
  induction v with
  | root r => exact congrFun hty _
  | step v s ih =>
      change (if s.isStruct then (θ.at v).proj s else θ.ty (.step v s)) =
        (if s.isStruct then (θ'.at v).proj s else θ'.ty (.step v s))
      rw [ih, hty]

/-- Coherence at a level reads only the entries, not the homes. -/
theorem CohL.congr {ι : VarSymb → VarSymb} {Γ : Ctx} {θ θ' : Subst σ Δ} (hty : θ.ty = θ'.ty)
    (hwit : θ.wit = θ'.wit) (hc : CohL ι Γ θ) : CohL ι Γ θ' := by
  obtain ⟨t, w, h⟩ := θ
  obtain ⟨t', w', h'⟩ := θ'
  simp only at hty hwit
  subst hty hwit
  have e := at_congr (θ := ⟨t, w, h⟩) (θ' := ⟨t, w, h'⟩) rfl
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  refine ⟨fun v T hv p _ => ?_, c2, c3, c4, fun y X z h1 h2 h3 => ?_, fun y X z h1 h2 h3 => ?_⟩
  · rw [← e]; exact c1 v T hv p (by up_free)
  · rw [← e] at h3 ⊢; exact c5 y X z h1 h2 h3
  · rw [← e] at h3; exact c6 y X z h1 h2 h3

/-- Fitting homes above a pushed level: that level fits, and the homes above it do. -/
theorem homesFitC_push (ι : VarSymb → VarSymb) {G H' : Ctx} (l : SubstLevel σ H')
    (st : SubstStack σ H'.home) :
    HomesFitC ι G (some H') (SubstStack.push (some l) st) ↔
      (Ok G ((SubstStack.push (some l) st).toSubst l) ∧
        CohL ι G ((SubstStack.push (some l) st).toSubst l)) ∧
      (match G.home with
        | none => True
        | some G₀ => HomesFitC ι G₀ H'.home st) := by
  rcases G with ⟨_, _, _, _, _ | _⟩ <;> rcases H' with ⟨_, _, _, _, _ | _⟩
  · exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  · exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  · exact Iff.rfl
  · exact Iff.rfl

/-- ⭐Into `□` the substitution itself becomes the home level: its homes fit. -/
theorem homesFit_box {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hc : Coh ι Γ θ) : HomesFit ι Γ.boxIn θ.box := fun hU =>
  (homesFitC_push ι (G := Γ) (H' := Δ) ⟨θ.ty, θ.wit⟩ (θ.home hU)).mpr
    ⟨⟨⟨hθ.ty, hθ.wit⟩, CohL.congr (θ := θ) rfl rfl hc.toCohL⟩, hc.home hU⟩

theorem homesFit_dia {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hc : Coh ι Γ θ) (x ιx : VarSymb) : HomesFit ι (Γ.diaIn x) (θ.dia x ιx) := fun hU =>
  (homesFitC_push ι (G := Γ) (H' := Δ) ⟨θ.ty, θ.wit⟩ (θ.home hU)).mpr
    ⟨⟨⟨hθ.ty, hθ.wit⟩, CohL.congr (θ := θ) rfl rfl hc.toCohL⟩, hc.home hU⟩

theorem coh_box {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hc : Coh ι Γ θ) : Coh ι Γ.boxIn θ.box := by
  refine coh_of (ok_box hθ) (hhome := homesFit_box hθ hc) ?_ ?_ (fun _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  swap
  · intro _ y X hy p _ _
    obtain ⟨hO, hk, hu⟩ := Ctx.boxIn_wit.mp hy
    exact (SubE.idxAlong_toWit hO hk p (okRef_at hθ hu)).trans (hc y _ hu p (by up_free))
  intro v T _ hv p _
  match v with
  | .step u .box =>
      obtain ⟨hk, hu⟩ := Ctx.boxIn_box hv
      change ((θ.at u).unbox).idxAlong p = _
      rw [SubE.idxAlong_unbox hk p (okRef_at hθ hu), hc u _ hu (.box :: p) (by up_free)]
      rfl
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep hv
      change ((θ.at u).keepE).idxAlong p = _
      rw [SubE.idxAlong_keepE' hF p hk (okRef_at hθ hu), hc u _ hu (.keep :: p) (by up_free)]
      rfl
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem ok_dia {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ) {x ιx : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hw : (θ.at x).idxAlong [] = ιx) :
    Ok (Γ.diaIn x) (θ.dia x ιx) := by
  obtain ⟨X, hx⟩ := hx
  refine ⟨fun v T _ hv => ?_, fun hO y Y hy =>
    WitE.okW_mono (Ctx.le_boxIn_diaIn Δ ιx) ((ok_box hθ).wit hO y Y hy)⟩
  match v with
  | .step u .dia =>
      obtain ⟨hk, rfl, hx'⟩ := Ctx.diaIn_dia hv
      rw [hx] at hx'
      cases hx'
      change (if u = u then (θ.at u).diaBody ιx else SubE.hide).OkRef X
      rw [if_pos rfl]
      exact SubE.okRef_diaBody hk (okRef_at hθ hx) hw
  | .step u .at =>
      obtain ⟨hk, rfl, hx'⟩ := Ctx.diaIn_at hv
      rw [hx] at hx'
      cases hx'
      change (if h : ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
        (θ.at x).keptAt h.1 ιx else SubE.hide).OkRef X
      rw [dif_pos ⟨hk, rfl⟩]
      exact SubE.okRef_keptAt hk (okRef_at hθ hx) hw
  | .step u .box => exact SubE.okRef_mono _ (ok_box hθ (.step u .box) T rfl hv)
  | .step u .keep => exact SubE.okRef_mono _ (ok_box hθ (.step u .keep) T rfl hv)
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

theorem coh_dia {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hc : Coh ι Γ θ) {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) :
    Coh ι (Γ.diaIn x) (θ.dia x (ι x)) := by
  have hw : (θ.at x).idxAlong [] = ι x := by
    obtain ⟨X, hX⟩ := hx
    exact hc x _ hX [] (by up_free)
  refine coh_of (ok_dia hθ hx hw) (hhome := homesFit_dia hθ hc x (ι x)) ?_ ?_ ?_ ?_ ?_ ?_
  rotate_left
  · intro hO y Y hy p hp _
    rw [show (θ.dia x (ι x)).wit y = ((θ.box).wit y).mono (Ctx.le_boxIn_diaIn Δ (ι x)) from rfl,
      WitE.idxAlong_mono]
    exact (coh_box hθ hc).wit hO y Y hy p (by
      rw [← WitE.lands_mono (Ctx.le_boxIn_diaIn Δ (ι x))]; exact hp) (by up_free)
  · intro hO y Y z hy hyd hz
    obtain ⟨hk, rfl, hX⟩ := Ctx.diaIn_dia hyd
    obtain ⟨X, hX'⟩ := hx
    rw [hX'] at hX
    cases hX
    have hz' : z = ι y := by
      rw [← hz, show (θ.dia y (ι y)).wit y = ((θ.at y).toWit).mono
        (Ctx.le_boxIn_diaIn Δ (ι y)) from rfl, WitE.idxAlong_mono,
        SubE.idxAlong_toWit hO hk [] (okRef_at hθ hX')]
      exact hw
    subst hz'
    obtain ⟨X₂, hX₂⟩ := SubE.ref_witness (okRef_at hθ hX') hw
    change (if y = y then (θ.at y).diaBody (ι y) else SubE.hide).mono
        (Ctx.le_optIn (Δ.diaIn (ι y)) (ι y)) =
      (((θ.at y).toWit).mono (Ctx.le_boxIn_diaIn Δ (ι y))).optBody (ι y)
    rw [if_pos rfl, ← WitE.optBody_mono,
      SubE.toWit_optBody hO hk (ι y) (okRef_at hθ hX') (Ctx.le_diaIn_boxIn_optIn hO hX₂ hk)]
    simp only [SubE.mono_mono]
  · intro hO y Y z hy hyd hz _
    obtain ⟨hk, rfl, -⟩ := Ctx.diaIn_dia hyd
    obtain ⟨X, hX⟩ := hx
    have hz' : z = ι y := by
      rw [← hz, show (θ.dia y (ι y)).wit y = ((θ.at y).toWit).mono
        (Ctx.le_boxIn_diaIn Δ (ι y)) from rfl, WitE.idxAlong_mono,
        SubE.idxAlong_toWit hO hk [] (okRef_at hθ hX)]
      exact hw
    subst hz'
    obtain ⟨X₂, hX₂⟩ := SubE.ref_witness (okRef_at hθ hX) hw
    exact ⟨X₂, Ctx.boxIn_wit.mpr ⟨hO, hk, hX₂⟩,
      (Ctx.ref_nonproj _ rfl).symm.trans (Ctx.ref_diaIn_of hX₂ hk)⟩
  · -- the identity content `x.keep.at` (`keepOpt`): read off the kept entry by construction
    intro y Y z hy hyd hz
    obtain ⟨hk, rfl, hX⟩ := Ctx.diaIn_at hyd
    obtain ⟨X, hX'⟩ := hx
    rw [hX'] at hX
    cases hX
    have hF := (ModalSys.keepOnly_flags (ModalSys.keepOpt_flags hk).1).2
    have hz' : z = .step (ι x) .keep := by
      rw [← hz]
      change (((θ.at x).keepE).mono (Ctx.le_boxIn_diaIn Δ (ι x))).idxAlong [] = _
      rw [SubE.idxAlong_mono, SubE.idxAlong_keepE' hF [] VarType.keepable_dia (okRef_at hθ hX'),
        SubE.idxAlong_keep_dia (okRef_at hθ hX'), hw]
    subst hz'
    change (if h : ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
        (θ.at x).keptAt h.1 (ι x) else SubE.hide).mono _ =
      (((θ.at x).keepE).mono (Ctx.le_boxIn_diaIn Δ (ι x))).atBody _
    rw [dif_pos ⟨hk, rfl⟩, ← SubE.atBody_mono]
    unfold SubE.keptAt
    simp only [SubE.mono_mono]
  · intro y Y z hy hyd hz
    obtain ⟨hk, rfl, hX⟩ := Ctx.diaIn_at hyd
    obtain ⟨X, hX'⟩ := hx
    obtain ⟨hT, hO, -⟩ := Ctx.witT_spec hy
    have hF := (ModalSys.keepOnly_flags (ModalSys.keepOpt_flags hk).1).2
    have hz' : z = .step (ι x) .keep := by
      rw [← hz]
      change (((θ.at x).keepE).mono (Ctx.le_boxIn_diaIn Δ (ι x))).idxAlong [] = _
      rw [SubE.idxAlong_mono, SubE.idxAlong_keepE' hF [] VarType.keepable_dia (okRef_at hθ hX'),
        SubE.idxAlong_keep_dia (okRef_at hθ hX'), hw]
    subst hz'
    obtain ⟨X₂, hX₂⟩ := SubE.ref_witness (okRef_at hθ hX') hw
    have hc₂ := Ctx.ref_diaIn_content hX₂
    rw [VarSymb.content_keepOpt hk, Ctx.ref_nonproj _ (show
      (VarSymb.step (.step (ι x) .keep) .at).lastProj = false from by
        simp [VarSymb.lastProj, Step.isStruct])] at hc₂
    refine ⟨X₂, Ctx.witT_of hT hO ?_, hc₂⟩
    exact (Ctx.le_boxIn_diaIn Δ (ι x)).ref (Ctx.ref_keep_of' hF hX₂ VarType.keepable_dia)
  obtain ⟨X, hx⟩ := hx
  intro v T _ hv p _
  match v with
  | .step u .dia =>
      obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hv
      change (if u = u then (θ.at u).diaBody (ι u) else SubE.hide).idxAlong p = _
      rw [if_pos rfl, SubE.idxAlong_diaBody p (okRef_at hθ hx) hw, hc u _ hx (.dia :: p)
          (by up_free)]
      rfl
  | .step u .at =>
      obtain ⟨hk, rfl, -⟩ := Ctx.diaIn_at hv
      change (if h : ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
        (θ.at x).keptAt h.1 (ι x) else SubE.hide).idxAlong p = _
      rw [dif_pos ⟨hk, rfl⟩, SubE.idxAlong_keptAt hk p (okRef_at hθ hx) hw,
        hc x _ hx (.keep :: .at :: p) (by up_free)]
      rfl
  | .step u .box =>
      obtain ⟨hk, hu⟩ := Ctx.boxIn_box (Γ := Γ) hv
      change (((θ.at u).unbox).mono _).idxAlong p = _
      rw [SubE.idxAlong_mono, SubE.idxAlong_unbox hk p (okRef_at hθ hu), hc u _ hu (.box :: p)
          (by up_free)]
      rfl
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep (Γ := Γ) hv
      change (((θ.at u).keepE).mono _).idxAlong p = _
      rw [SubE.idxAlong_mono, SubE.idxAlong_keepE' hF p hk (okRef_at hθ hu),
        hc u _ hu (.keep :: p) (by up_free)]
      rfl
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

/-- The slot goes to the target slot. -/
theorem under_slot (θ : Subst σ Δ) (d d' : ℕ) (T : VarType) (h : Δ (.root (.bnd d')) = none) :
    θ.under d d' T h (.root (.bnd d)) = .ren (.root (.bnd d')) :=
  if_pos (e := (θ (.root (.bnd d))).mono (Ctx.le_insert h T)) rfl

theorem ok_under {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ) {d d' : ℕ} (T : VarType)
    (h : Δ (.root (.bnd d')) = none) : Ok (Γ.insert (.bnd d) T) (θ.under d d' T h) := by
  refine ⟨fun v U hlp hv => ?_, fun hO y X hy =>
    WitE.okW_mono (Ctx.le_insert h T) (hθ.wit hO y X hy)⟩
  by_cases hvr : v = .root (.bnd d)
  · subst hvr
    have hTU : T = U := by simpa [Ctx.insert] using hv
    subst hTU
    rw [show θ.under d d' T h (.root (.bnd d)) = .ren (.root (.bnd d')) from if_pos rfl]
    exact Ctx.ref_insert_root Δ _ T
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    rw [show θ.under d d' T h v = (θ v).mono (Ctx.le_insert h T) from if_neg hvr]
    exact SubE.okRef_mono _ (hθ v U hlp hv')

theorem at_under_ne (θ : Subst σ Δ) {d d' : ℕ} (T : VarType)
    (h : Δ (.root (.bnd d')) = none) :
    ∀ {v : VarSymb}, v.rt ≠ .bnd d → (θ.under d d' T h).at v = (θ.at v).mono (Ctx.le_insert h T)
  | .root r, hv => by
      change (if VarSymb.root r = .root (.bnd d) then _ else _) = _
      rw [if_neg (fun he => hv (by cases he; rfl))]
      rfl
  | .step v s, hv => by
      simp only [Subst.at]
      split_ifs
      · rw [at_under_ne θ T h (v := v) hv, SubE.proj_mono]
      · exact if_neg (t := SubE.ren (.root (.bnd d')))
          (fun (he : VarSymb.step v s = .root (.bnd d)) => by cases he)

theorem coh_under {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hc : Coh ι Γ θ) {d d' : ℕ} (hΓ : Γ.SlotsFrom d) (T : VarType)
    (h : Δ (.root (.bnd d')) = none) :
    Coh (VarSymb.shiftSlot ι d d') (Γ.insert (.bnd d) T) (θ.under d d' T h) := by
  have hT' : ∀ {y : VarSymb} {X : VarType}, (Γ.insert (.bnd d) T).witT y = some X →
      (Γ.insert (.bnd d) T) (.step y .at) = some X →
      Γ.witT y = some X ∧ Γ (.step y .at) = some X ∧ y.rt ≠ .bnd d := by
    intro y X hy hyd
    obtain ⟨hT, hO, -⟩ := Ctx.witT_spec hy
    have hyd' := Ctx.insert_ne_some hyd (fun he => by cases he)
    have hrt : y.rt ≠ .bnd d := by
      intro he
      have h₀ := hΓ (.step y .at) d he le_rfl
      rw [h₀] at hyd'
      cases hyd'
    exact ⟨Ctx.witT_of_at hT hO hyd', hyd', hrt⟩
  refine coh_of (ok_under hθ T h) ?_ ?_ ?_ ?_
    (fun y X z hy hyd hz => by
      obtain ⟨hy', hyd', hrt⟩ := hT' hy hyd
      exact openedT_of_mono (Ctx.le_insert h T) hc hy' hyd' (at_under_ne θ T h hrt)
        (if_neg (t := SubE.ren (.root (.bnd d')))
          (show VarSymb.step y .at ≠ .root (.bnd d) from fun he => by cases he)) hz)
    (fun y X z hy hyd hz => by
      obtain ⟨hy', hyd', hrt⟩ := hT' hy hyd
      exact openedToT_of_mono (Ctx.le_insert h T) hc hy' hyd' (at_under_ne θ T h hrt) hz)
  rotate_left
  · intro hO y X hy p hp _
    have hrt : y.rt ≠ .bnd d := fun he => by
      change Γ.wit y = some X at hy
      rw [hΓ.wit y d he le_rfl] at hy; cases hy
    change Γ.wit y = some X at hy
    change ((θ.wit y).mono (Ctx.le_insert h T)).idxAlong p =
      if (y.ext p).rt = .bnd d then _ else ι (y.ext p)
    rw [WitE.idxAlong_mono, VarSymb.ext_rt, if_neg hrt]
    exact hc.wit hO y X hy p (by
      rw [← WitE.lands_mono (Ctx.le_insert h T)]; exact hp) (by up_free)
  · intro hO y X z hy hyd hz
    change Γ.wit y = some X at hy
    have hne : VarSymb.step y .dia ≠ .root (.bnd d) := fun he => by cases he
    replace hyd := Ctx.insert_ne_some hyd hne
    change ((θ.wit y).mono (Ctx.le_insert h T)).idxAlong [] = z at hz
    rw [WitE.idxAlong_mono] at hz
    rw [show θ.under d d' T h (.step y .dia) = (θ (.step y .dia)).mono (Ctx.le_insert h T)
        from if_neg (t := SubE.ren (.root (.bnd d'))) hne,
      show (θ.under d d' T h).wit y = (θ.wit y).mono (Ctx.le_insert h T) from rfl,
      ← WitE.optBody_mono, ← hc.opened hO y X z hy hyd hz]
    simp only [SubE.mono_mono]
  · intro hO y X z hy hyd hz hwt
    change Γ.wit y = some X at hy
    have hne : VarSymb.step y .dia ≠ .root (.bnd d) := fun he => by cases he
    replace hyd := Ctx.insert_ne_some hyd hne
    change ((θ.wit y).mono (Ctx.le_insert h T)).idxAlong [] = z at hz
    change ((θ.wit y).mono (Ctx.le_insert h T)).isWit = true at hwt
    rw [WitE.idxAlong_mono] at hz
    rw [WitE.isWit_mono] at hwt
    obtain ⟨Z, hZ, hZd⟩ := hc.openedTo hO y X z hy hyd hz hwt
    exact ⟨Z, hZ, (Ctx.le_insert h T).ty _ _ hZd⟩
  intro v U hlp hv p _
  by_cases hvr : v = .root (.bnd d)
  · subst hvr
    rw [show θ.under d d' T h (.root (.bnd d)) = .ren (.root (.bnd d')) from if_pos rfl]
    change (VarSymb.root (.bnd d')).ext p =
      (if ((VarSymb.root (.bnd d)).ext p).rt = .bnd d then
        ((VarSymb.root (.bnd d)).ext p).reroot (.bnd d') else ι _)
    have hc0 : (VarSymb.root (Root.bnd d)).rt = Root.bnd d := rfl
    rw [VarSymb.ext_rt, if_pos hc0]
    exact (VarSymb.reroot_ext (.bnd d') (.root (.bnd d)) p).symm
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    have hrt : v.rt ≠ .bnd d := fun he => by
      rw [hΓ v d he le_rfl] at hv'
      cases hv'
    rw [show θ.under d d' T h v = (θ v).mono (Ctx.le_insert h T) from if_neg hvr,
      SubE.idxAlong_mono, ← at_nonproj θ hlp, hc v U ((Ctx.ref_nonproj Γ hlp).trans hv') p
          (by up_free)]
    change ι (v.ext p) = if (v.ext p).rt = .bnd d then _ else ι (v.ext p)
    rw [VarSymb.ext_rt, if_neg hrt]

theorem ok_optIn {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ) (hO : ModalSys.Opt = true)
    {y z : VarSymb} {X : VarType} (hy : Γ.wit y = some X) (hw : (θ.wit y).idxAlong [] = z)
    (hwt : (θ.wit y).isWit = true) : Ok (Γ.optIn y) (θ.optIn y z) := by
  refine ⟨fun v T hlp hv => ?_, fun hO' y' X' hy' =>
    WitE.okW_mono (Ctx.le_optIn Δ z) (hθ.wit hO' y' X' hy')⟩
  by_cases hc : v = .step y .dia
  · subst hc
    rw [Ctx.optIn_content hy] at hv
    cases hv
    rw [optIn_content]
    exact WitE.okRef_optBody (hθ.wit hO y X hy) hwt hw
  · rw [Ctx.optIn_ne hc] at hv
    rw [optIn_ne θ z hc]
    exact SubE.okRef_mono _ (hθ v T hlp hv)

/-- Inside the view of the witness `y`, every address the source reaches keeps its entry, weakened:
    an opened content already agrees with the body (`Coh.opened`). -/
theorem at_optIn_of {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hc : Coh ι Γ θ)
    (hO : ModalSys.Opt = true) {y z : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (hz : (θ.wit y).idxAlong [] = z) :
    ∀ (v : VarSymb) (T : VarType), Γ.ref v = some T →
      (θ.optIn y z).at v = (θ.at v).mono (Ctx.le_optIn Δ z)
  | .root _, _, _ => optIn_ne θ z (fun he => by cases he)
  | .step v s, T, hv => by
      simp only [Subst.at]
      split_ifs with hs
      · rw [Ctx.ref_step_proj _ v hs] at hv
        obtain ⟨U, hU, -⟩ := Option.bind_eq_some_iff.mp hv
        rw [at_optIn_of hc hO hy hz v _ hU, SubE.proj_mono]
      · rw [Ctx.ref_step_nonproj _ v hs] at hv
        by_cases hc' : VarSymb.step v s = .step y .dia
        · rw [hc'] at hv ⊢
          rw [optIn_content]
          rcases Γ.wit_dia y X hy with h | h
          · cases h.symm.trans hv
          · cases h.symm.trans hv
            exact (hc.opened hO y X z hy hv hz).symm
        · exact optIn_ne θ z hc'

theorem coh_optIn {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hc : Coh ι Γ θ) (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) (hwt : (θ.wit y).isWit = true) :
    Coh ι (Γ.optIn y) (θ.optIn y (ι y)) := by
  have hw : (θ.wit y).idxAlong [] = ι y := hc.wit hO y X hy [] (WitE.lands_nil hwt) (by up_free)
  refine coh_of (ok_optIn hθ hO hy hw hwt) (hhome := hc.home) ?_ ?_ ?_ ?_
    (fun y' X' z' hy' hyd hz => by
      obtain ⟨hT, hO', -⟩ := Ctx.witT_spec hy'
      have hne : VarSymb.step y' .at ≠ .step y .dia := fun he => by cases he
      rw [Ctx.optIn_ne hne] at hyd
      have hw' := Ctx.witT_of_at hT hO' hyd
      exact openedT_of_mono (Ctx.le_optIn Δ _) hc hw' hyd
        (at_optIn_of hc hO hy hw _ _ (Ctx.witT_spec hw').2.2) (optIn_ne θ _ hne) hz)
    (fun y' X' z' hy' hyd hz => by
      obtain ⟨hT, hO', -⟩ := Ctx.witT_spec hy'
      have hne : VarSymb.step y' .at ≠ .step y .dia := fun he => by cases he
      rw [Ctx.optIn_ne hne] at hyd
      have hw' := Ctx.witT_of_at hT hO' hyd
      exact openedToT_of_mono (Ctx.le_optIn Δ _) hc hw' hyd
        (at_optIn_of hc hO hy hw _ _ (Ctx.witT_spec hw').2.2) hz)
  · intro v T hlp hv p _
    by_cases hc' : v = .step y .dia
    · subst hc'
      rw [optIn_content, WitE.idxAlong_optBody p (hθ.wit hO y X hy) hwt hw]
      exact hc.wit hO y X hy (.dia :: p) (WitE.lands_dia (Or.inl hwt) p) (by up_free)
    · rw [Ctx.optIn_ne hc'] at hv
      rw [optIn_ne θ _ hc', SubE.idxAlong_mono, ← at_nonproj θ hlp]
      exact hc v T ((Ctx.ref_nonproj Γ hlp).trans hv) p (by up_free)
  · intro hO' y' X' hy' p hp _
    rw [show (θ.optIn y (ι y)).wit y' = (θ.wit y').mono (Ctx.le_optIn Δ _) from rfl,
      WitE.idxAlong_mono]
    exact hc.wit hO' y' X' hy' p (by
      rw [← WitE.lands_mono (Ctx.le_optIn Δ (ι y))]; exact hp) (by up_free)
  · intro hO' y' X' z hy' hyd hz
    rw [show (θ.optIn y (ι y)).wit y' = (θ.wit y').mono (Ctx.le_optIn Δ _) from rfl] at hz ⊢
    rw [WitE.idxAlong_mono] at hz
    by_cases hc' : y' = y
    · subst hc'
      rw [hw] at hz
      subst hz
      rw [optIn_content, ← WitE.optBody_mono]
    · have hne : VarSymb.step y' .dia ≠ .step y .dia := fun he => hc' (by cases he; rfl)
      rw [Ctx.optIn_ne hne] at hyd
      rw [optIn_ne θ _ hne, ← WitE.optBody_mono, ← hc.opened hO' y' X' z hy' hyd hz]
      simp only [SubE.mono_mono]
  · intro hO' y' X' z hy' hyd hz hwt'
    rw [show (θ.optIn y (ι y)).wit y' = (θ.wit y').mono (Ctx.le_optIn Δ _) from rfl] at hz hwt'
    rw [WitE.idxAlong_mono] at hz
    rw [WitE.isWit_mono] at hwt'
    have hZ : ∃ Z, Δ.wit z = some Z ∧ (Δ.optIn (ι y)) (.step z .dia) = some Z := by
      by_cases hc' : y' = y
      · subst hc'
        rw [hw] at hz
        subst hz
        obtain ⟨Z, hZ⟩ := WitE.wit_of (hθ.wit hO y' X hy) hwt hw
        exact ⟨Z, hZ, Ctx.optIn_content hZ⟩
      · have hne : VarSymb.step y' .dia ≠ .step y .dia := fun he => hc' (by cases he; rfl)
        rw [Ctx.optIn_ne hne] at hyd
        obtain ⟨Z, hZ, hZd⟩ := hc.openedTo hO' y' X' z hy' hyd hz hwt'
        refine ⟨Z, hZ, ?_⟩
        by_cases hzy : z = ι y
        · subst hzy
          exact Ctx.optIn_content hZ
        · rw [Ctx.optIn_ne (fun he => hzy (by cases he; rfl))]
          exact hZd
    exact hZ

/-- ⭐**Into the body of `◇⁰_y` where `y`'s entry is a present value** (docs §12.57 (V)): the
    content goes to the value, everything else as it is — modal β with no witness left. -/
def optVal (θ : Subst σ Δ) (y : VarSymb) : Subst σ Δ where
  ty v := if v = .step y .dia then (θ.wit y).valBody else θ v
  wit := θ.wit
  home := θ.home

theorem optVal_content (θ : Subst σ Δ) (y : VarSymb) :
    θ.optVal y (.step y .dia) = (θ.wit y).valBody := if_pos rfl

theorem optVal_ne (θ : Subst σ Δ) {y v : VarSymb} (hv : v ≠ .step y .dia) :
    θ.optVal y v = θ v := if_neg hv

theorem ok_optVal {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ) (hO : ModalSys.Opt = true)
    {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X) (hv : (θ.wit y).isVal = true) :
    Ok (Γ.optIn y) (θ.optVal y) := by
  refine ⟨fun v T hlp hv' => ?_, fun hO' y' X' hy' => hθ.wit hO' y' X' hy'⟩
  by_cases hc : v = .step y .dia
  · subst hc
    rw [Ctx.optIn_content hy] at hv'
    cases hv'
    rw [optVal_content]
    exact WitE.okRef_valBody (hθ.wit hO y X hy) hv
  · rw [Ctx.optIn_ne hc] at hv'
    rw [optVal_ne θ hc]
    exact hθ v T hlp hv'

theorem _root_.V12M.WitE.exists_val {e : WitE σ Δ} (h : e.isVal = true) :
    ∃ (A : VarType) (a : Ann A) (t : Term σ Δ A a), e = .val t := by
  cases e with
  | val t => exact ⟨_, _, t, rfl⟩
  | hide => cases h
  | ren _ => cases h
  | tm _ _ => cases h
  | absent => cases h

/-- A present value at an opened witness is its content's entry (`Coh.opened`). -/
theorem valBody_of_opened {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hc : Coh ι Γ θ)
    (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (hyd : Γ (.step y .dia) = some X) (hv : (θ.wit y).isVal = true) :
    θ (.step y .dia) = (θ.wit y).valBody := by
  have h := hc.opened hO y X _ hy hyd rfl
  obtain ⟨A, a, t, he⟩ := WitE.exists_val hv
  rw [he] at h ⊢
  exact SubE.eq_tm_of_mono (Ctx.le_optIn Δ _) h

/-- An opened witness (its content in view) is never read as absent: it lands on a witness or is
    a present value. -/
theorem isWit_or_isVal_of_opened {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ}
    (hθ : Ok Γ θ) (hc : Coh ι Γ θ) (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) (hyd : Γ (.step y .dia) = some X) :
    (θ.wit y).isWit = true ∨ (θ.wit y).isVal = true := by
  cases hw : (θ.wit y).isWit
  · cases hv : (θ.wit y).isVal
    · exfalso
      have he := WitE.absent_of (hθ.wit hO y X hy) hw hv
      have h₁ := hc.opened hO y X _ hy hyd rfl
      have h₂ := hθ _ X rfl hyd
      rw [he] at h₁
      revert h₂
      generalize θ (.step y .dia) = e at h₁
      cases e with
      | hide => exact id
      | ren _ => cases h₁
      | tm _ => cases h₁
    · exact Or.inr rfl
  · exact Or.inl rfl

/-- Inside the body of `◇⁰_y` read at a present value, every address the source reaches keeps its
    entry: an opened content already is the value (`valBody_of_opened`). -/
theorem at_optVal_of {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hc : Coh ι Γ θ)
    (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (hv : (θ.wit y).isVal = true) :
    ∀ (v : VarSymb) (T : VarType), Γ.ref v = some T → (θ.optVal y).at v = θ.at v
  | .root _, _, _ => optVal_ne θ (fun he => by cases he)
  | .step v s, T, hv' => by
      simp only [Subst.at]
      split_ifs with hs
      · rw [Ctx.ref_step_proj _ v hs] at hv'
        obtain ⟨U, hU, -⟩ := Option.bind_eq_some_iff.mp hv'
        rw [at_optVal_of hc hO hy hv v _ hU]
      · rw [Ctx.ref_step_nonproj _ v hs] at hv'
        by_cases hc' : VarSymb.step v s = .step y .dia
        · rw [hc'] at hv' ⊢
          rw [optVal_content]
          rcases Γ.wit_dia y X hy with h | h
          · cases h.symm.trans hv'
          · cases h.symm.trans hv'
            exact (valBody_of_opened hc hO hy hv' hv).symm
        · exact optVal_ne θ hc'

theorem coh_optVal {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hc : Coh ι Γ θ) (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) (hv : (θ.wit y).isVal = true) :
    Coh ι (Γ.optIn y) (θ.optVal y) := by
  refine coh_of (ok_optVal hθ hO hy hv) (hhome := hc.home) ?_
    (fun hO' y' X' hy' p hp _ => hc.wit hO' y' X' hy' p hp (by up_free))
    ?_ ?_
    (fun y' X' z' hy' hyd hz => by
      obtain ⟨hT, hO', -⟩ := Ctx.witT_spec hy'
      have hne : VarSymb.step y' .at ≠ .step y .dia := fun he => by cases he
      rw [Ctx.optIn_ne hne] at hyd
      have hw' := Ctx.witT_of_at hT hO' hyd
      rw [at_optVal_of hc hO hy hv _ _ (Ctx.witT_spec hw').2.2] at hz ⊢
      rw [optVal_ne θ hne]
      exact hc.openedT y' X' z' hw' hyd hz)
    (fun y' X' z' hy' hyd hz => by
      obtain ⟨hT, hO', -⟩ := Ctx.witT_spec hy'
      have hne : VarSymb.step y' .at ≠ .step y .dia := fun he => by cases he
      rw [Ctx.optIn_ne hne] at hyd
      have hw' := Ctx.witT_of_at hT hO' hyd
      rw [at_optVal_of hc hO hy hv _ _ (Ctx.witT_spec hw').2.2] at hz
      exact hc.openedToT y' X' z' hw' hyd hz)
  · intro v T hlp hv' p _
    by_cases hc' : v = .step y .dia
    · subst hc'
      rw [optVal_content, WitE.idxAlong_valBody p hv]
      exact hc.wit hO y X hy (.dia :: p) (WitE.lands_dia (Or.inr hv) p) (by up_free)
    · rw [Ctx.optIn_ne hc'] at hv'
      rw [optVal_ne θ hc', ← at_nonproj θ hlp]
      exact hc v T ((Ctx.ref_nonproj Γ hlp).trans hv') p (by up_free)
  · intro hO' y' X' z hy' hyd hz
    change (θ.optVal y (.step y' .dia)).mono (Ctx.le_optIn Δ z) = (θ.wit y').optBody z
    by_cases hc' : y' = y
    · subst hc'
      rw [optVal_content]
      obtain ⟨A, a, t, he⟩ := WitE.exists_val hv
      rw [he]
      rfl
    · have hne : VarSymb.step y' .dia ≠ .step y .dia := fun he => hc' (by cases he; rfl)
      rw [Ctx.optIn_ne hne] at hyd
      rw [optVal_ne θ hne]
      exact hc.opened hO' y' X' z hy' hyd hz
  · intro hO' y' X' z hy' hyd hz hwt
    change (θ.wit y').idxAlong [] = z at hz
    change (θ.wit y').isWit = true at hwt
    by_cases hc' : y' = y
    · subst hc'
      obtain ⟨A, a, t, he⟩ := WitE.exists_val hv
      rw [he] at hwt
      cases hwt
    · have hne : VarSymb.step y' .dia ≠ .step y .dia := fun he => hc' (by cases he; rfl)
      rw [Ctx.optIn_ne hne] at hyd
      exact hc.openedTo hO' y' X' z hy' hyd hz hwt

/-- ⭐Into the identity view of the witness `y`, its image `z`: the identity content goes to the
    entry read off `y`'s (`SubE.atBody`); everything else is weakened.  As `Subst.optIn`. -/
def optInT (θ : Subst σ Δ) (y z : VarSymb) : Subst σ (Δ.optInT z) where
  ty v := if v = .step y .at then (θ.at y).atBody z else (θ v).mono (Ctx.le_optInT Δ z)
  wit y' := (θ.wit y').mono (Ctx.le_optInT Δ z)
  home := θ.home

theorem optInT_content (θ : Subst σ Δ) (y z : VarSymb) :
    θ.optInT y z (.step y .at) = (θ.at y).atBody z := if_pos rfl

theorem optInT_ne (θ : Subst σ Δ) {y v : VarSymb} (z : VarSymb) (hv : v ≠ .step y .at) :
    θ.optInT y z v = (θ v).mono (Ctx.le_optInT Δ z) := if_neg hv

theorem ok_optInT {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ) {y z : VarSymb} {X : VarType}
    (hy : Γ.witT y = some X) (hw : (θ.at y).idxAlong [] = z) :
    Ok (Γ.optInT y) (θ.optInT y z) := by
  obtain ⟨hT, hO, hr⟩ := Ctx.witT_spec hy
  refine ⟨fun v T hlp hv => ?_, fun hO' y' X' hy' =>
    WitE.okW_mono (Ctx.le_optInT Δ z) (hθ.wit hO' y' X' hy')⟩
  by_cases hc : v = .step y .at
  · subst hc
    rw [Ctx.optInT_content hy] at hv
    cases hv
    rw [optInT_content]
    exact SubE.okRef_atBody hT hO (okRef_at hθ hr) hw
  · rw [Ctx.optInT_ne hc] at hv
    rw [optInT_ne θ z hc]
    exact SubE.okRef_mono _ (hθ v T hlp hv)

/-- Inside the identity view of `y`, every address the source reaches keeps its entry, weakened:
    an opened identity content already agrees with the body (`Coh.openedT`). -/
theorem at_optInT_of {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hc : Coh ι Γ θ)
    {y z : VarSymb} {X : VarType} (hy : Γ.witT y = some X) (hz : (θ.at y).idxAlong [] = z) :
    ∀ (v : VarSymb) (T : VarType), Γ.ref v = some T →
      (θ.optInT y z).at v = (θ.at v).mono (Ctx.le_optInT Δ z)
  | .root _, _, _ => optInT_ne θ z (fun he => by cases he)
  | .step v s, T, hv => by
      simp only [Subst.at]
      split_ifs with hs
      · rw [Ctx.ref_step_proj _ v hs] at hv
        obtain ⟨U, hU, -⟩ := Option.bind_eq_some_iff.mp hv
        rw [at_optInT_of hc hy hz v _ hU, SubE.proj_mono]
      · rw [Ctx.ref_step_nonproj _ v hs] at hv
        by_cases hc' : VarSymb.step v s = .step y .at
        · rw [hc'] at hv ⊢
          rw [optInT_content]
          have h₁ := Ctx.refAll_of_ref Γ y (Ctx.witT_spec hy).2.2
          rw [Γ.at_coh y _ hv] at h₁
          cases h₁
          exact (hc.openedT y _ z hy hv hz).symm
        · exact optInT_ne θ z hc'

theorem coh_optInT {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hc : Coh ι Γ θ) {y : VarSymb} {X : VarType} (hy : Γ.witT y = some X) :
    Coh ι (Γ.optInT y) (θ.optInT y (ι y)) := by
  obtain ⟨hT, hO, hr⟩ := Ctx.witT_spec hy
  have hw : (θ.at y).idxAlong [] = ι y := hc y _ hr [] (by up_free)
  refine coh_of (ok_optInT hθ hy hw) (hhome := hc.home) ?_ ?_ ?_ ?_
    (fun y' X' z' hy' hyd hz => by
      by_cases hc' : y' = y
      · subst hc'
        rw [at_optInT_of hc hy hw y' _ hr] at hz ⊢
        rw [SubE.idxAlong_mono, hw] at hz
        subst hz
        rw [optInT_content]
        exact SubE.atBody_mono _ _ _
      · obtain ⟨hT', hO', -⟩ := Ctx.witT_spec hy'
        have hne : VarSymb.step y' .at ≠ .step y .at := fun he => hc' (by cases he; rfl)
        rw [Ctx.optInT_ne hne] at hyd
        have hw' := Ctx.witT_of_at hT' hO' hyd
        exact openedT_of_mono (Ctx.le_optInT Δ _) hc hw' hyd
          (at_optInT_of hc hy hw _ _ (Ctx.witT_spec hw').2.2) (optInT_ne θ _ hne) hz)
    (fun y' X' z' hy' hyd hz => by
      by_cases hc' : y' = y
      · subst hc'
        rw [at_optInT_of hc hy hw y' _ hr, SubE.idxAlong_mono, hw] at hz
        subst hz
        obtain ⟨Y, hY⟩ := SubE.ref_witness (okRef_at hθ hr) (hc y' _ hr [] (by up_free))
        have hYT := Ctx.witT_of hT hO hY
        exact ⟨Y, (Ctx.le_optInT Δ _).witT hYT, Ctx.optInT_content hYT⟩
      · obtain ⟨hT', hO', -⟩ := Ctx.witT_spec hy'
        have hne : VarSymb.step y' .at ≠ .step y .at := fun he => hc' (by cases he; rfl)
        rw [Ctx.optInT_ne hne] at hyd
        have hw' := Ctx.witT_of_at hT' hO' hyd
        exact openedToT_of_mono (Ctx.le_optInT Δ _) hc hw' hyd
          (at_optInT_of hc hy hw _ _ (Ctx.witT_spec hw').2.2) hz)
  · intro v T hlp hv p _
    by_cases hc' : v = .step y .at
    · subst hc'
      rw [optInT_content, SubE.idxAlong_atBody hT hO p (okRef_at hθ hr) hw]
      exact hc y _ hr (.at :: p) (by up_free)
    · rw [Ctx.optInT_ne hc'] at hv
      rw [optInT_ne θ _ hc', SubE.idxAlong_mono, ← at_nonproj θ hlp]
      exact hc v T ((Ctx.ref_nonproj Γ hlp).trans hv) p (by up_free)
  · intro hO' y' X' hy' p hp _
    rw [show (θ.optInT y (ι y)).wit y' = (θ.wit y').mono (Ctx.le_optInT Δ _) from rfl,
      WitE.idxAlong_mono]
    exact hc.wit hO' y' X' hy' p (by
      rw [← WitE.lands_mono (Ctx.le_optInT Δ (ι y))]; exact hp) (by up_free)
  · intro hO' y' X' z hy' hyd hz
    rw [show (θ.optInT y (ι y)).wit y' = (θ.wit y').mono (Ctx.le_optInT Δ _) from rfl] at hz ⊢
    rw [WitE.idxAlong_mono] at hz
    have hne : VarSymb.step y' .dia ≠ .step y .at := fun he => by cases he
    rw [Ctx.optInT_ne hne] at hyd
    rw [optInT_ne θ _ hne, ← WitE.optBody_mono, ← hc.opened hO' y' X' z hy' hyd hz]
    simp only [SubE.mono_mono]
  · intro hO' y' X' z hy' hyd hz hwt
    rw [show (θ.optInT y (ι y)).wit y' = (θ.wit y').mono (Ctx.le_optInT Δ _) from rfl] at hz hwt
    rw [WitE.idxAlong_mono] at hz
    rw [WitE.isWit_mono] at hwt
    have hne : VarSymb.step y' .dia ≠ .step y .at := fun he => by cases he
    rw [Ctx.optInT_ne hne] at hyd
    obtain ⟨Z, hZ, hZd⟩ := hc.openedTo hO' y' X' z hy' hyd hz hwt
    exact ⟨Z, hZ, by rw [Ctx.optInT_ne (fun he => by cases he)]; exact hZd⟩

end Subst

/-! ## Substitution in terms and formulas -/

mutual
  def Func.subst {σ : Signature} (ι : VarSymb → VarSymb) : {Γ Δ : Ctx} → (θ : Subst σ Δ) →
      Subst.Ok Γ θ → Subst.Coh ι Γ θ → {n : ℕ} → Func σ Γ n → Func σ Δ n
    | _, _, _, _, _, _, .F f => .F f
    | _, _, θ, hθ, hc, _, .eval g t => .eval (Func.subst ι θ hθ hc g) (Term.subst ι θ hθ hc t)

  /-- ⭐**Substitution**, intrinsically typed, annotations mapped by `ι`. -/
  def Term.subst {σ : Signature} (ι : VarSymb → VarSymb) : {Γ Δ : Ctx} → (θ : Subst σ Δ) →
      Subst.Ok Γ θ → Subst.Coh ι Γ θ → {T : VarType} → {a : Ann T} →
      Term σ Γ T a → Term σ Δ T (a.mapIdx ι)
    | _, _, θ, hθ, _, _, _, .var _ hv => (θ.at _).toVar (Subst.okRef_at hθ hv)
    | _, _, θ, hθ, hc, _, _, .func f => .func (Func.subst ι θ hθ hc f)
    | _, _, _, _, _, _, _, .unit => .unit
    | _, _, θ, hθ, hc, _, _, .pair s t =>
        .pair (Term.subst ι θ hθ hc s) (Term.subst ι θ hθ hc t)
    | _, _, θ, hθ, hc, _, _, .boxtm t =>
        .boxtm (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) t)
    | _, _, θ, hθ, hc, _, _, .diatm x hx t =>
        have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
        .diatm (ι x) (hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw)
          (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) t)
end

def Rel.subst {σ : Signature} (ι : VarSymb → VarSymb) {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) : {n : ℕ} → Rel σ Γ n → Rel σ Δ n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (Rel.subst ι θ hθ hc ρ) (Term.subst ι θ hθ hc t)

/-- ⭐Substitution in formulas. -/
def WFF.subst {σ : Signature} : (ι : VarSymb → VarSymb) → {Γ Δ : Ctx} → {d d' : ℕ} →
    (θ : Subst σ Δ) → Subst.Ok Γ θ → Subst.Coh ι Γ θ → Γ.SlotsFrom d → Δ.SlotsFrom d' →
    WFF σ Γ d → WFF σ Δ d'
  | ι, _, _, _, _, θ, hθ, hc, _, _, .atom ρ => .atom (Rel.subst ι θ hθ hc ρ)
  | ι, _, _, _, _, θ, hθ, hc, _, _, .eq t s =>
      .eq (Term.subst ι θ hθ hc t) (Term.subst ι θ hθ hc s)
  | _, _, _, _, _, _, _, _, _, _, .top => .top
  | _, _, _, _, _, _, _, _, _, _, .bot => .bot
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .and φ ψ =>
      .and (WFF.subst ι θ hθ hc hΓ hΔ φ) (WFF.subst ι θ hθ hc hΓ hΔ ψ)
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .or φ ψ =>
      .or (WFF.subst ι θ hθ hc hΓ hΔ φ) (WFF.subst ι θ hθ hc hΓ hΔ ψ)
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .imp φ ψ =>
      .imp (WFF.subst ι θ hθ hc hΓ hΔ φ) (WFF.subst ι θ hθ hc hΓ hΔ ψ)
  | ι, _, _, d, d', θ, hθ, hc, hΓ, hΔ, .all T φ =>
      .all T (WFF.subst (VarSymb.shiftSlot ι d d') (θ.under d d' T hΔ.root)
        (Subst.ok_under hθ T hΔ.root) (Subst.coh_under hθ hc hΓ T hΔ.root)
        (hΓ.insert T) (hΔ.insert T) φ)
  | ι, _, _, d, d', θ, hθ, hc, hΓ, hΔ, .ex T φ =>
      .ex T (WFF.subst (VarSymb.shiftSlot ι d d') (θ.under d d' T hΔ.root)
        (Subst.ok_under hθ T hΔ.root) (Subst.coh_under hθ hc hΓ T hΔ.root)
        (hΓ.insert T) (hΔ.insert T) φ)
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .box φ =>
      .box (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn φ)
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .dia x hx φ =>
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      .dia (ι x) (hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ hX) hw)
        (WFF.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx)
          (hΓ.diaIn x) (hΔ.diaIn (ι x)) φ)
  | ι, _, _, _, _, θ, hθ, hc, _, _, .here hT s t hO =>
      .here hT (Term.subst ι θ hθ hc s) (Term.subst ι θ hθ hc t)
  | ι, _, _, _, _, θ, hθ, hc, _, _, .back hB L s t =>
      .back hB L (Term.subst ι θ hθ hc s) (Term.subst ι θ hθ hc t)
  | ι, _, _, d, d', θ, hθ, hc, hΓ, hΔ, .retS hB S t Φ =>
      .retS hB S (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d') (θ.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
          (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) Φ)
  | ι, _, _, d, d', θ, hθ, hc, hΓ, hΔ, .retxS hB y hy S t Φ =>
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      .retxS hB (ι y) (hy.elim fun _ hY => SubE.ref_witness (Subst.okRef_at hθ hY) hw) S
        (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d') ((θ.dia y (ι y)).under d d' _ (hΔ.diaIn (ι y)).root)
          (Subst.ok_under (Subst.ok_dia hθ hy hw) _ (hΔ.diaIn (ι y)).root)
          (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _
            (hΔ.diaIn (ι y)).root)
          ((hΓ.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _) Φ)
  | ι, _, _, d, d', θ, hθ, hc, hΓ, hΔ, .link hV hF t Φ =>
      .link hV hF (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d') (θ.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
          (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) Φ)
  | ι, _, _, d, d', θ, hθ, hc, hΓ, hΔ, .linkx hV hF y hy t Φ =>
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      .linkx hV hF (ι y) (hy.elim fun _ hY => SubE.ref_witness (Subst.okRef_at hθ hY) hw)
        (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d') ((θ.dia y (ι y)).under d d' _ (hΔ.diaIn (ι y)).root)
          (Subst.ok_under (Subst.ok_dia hθ hy hw) _ (hΔ.diaIn (ι y)).root)
          (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _
            (hΔ.diaIn (ι y)).root)
          ((hΓ.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _) Φ)
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .optx hO .arrow y hy φ =>
      if hwt : (θ.wit y).isWit = true then
        .optx hO .arrow (ι y)
          (hy.elim fun X hX => WitE.wit_of (hθ.wit hO y X hX) hwt
            (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)))
          (WFF.subst ι (θ.optIn y (ι y))
            (hy.elim fun X hX => Subst.ok_optIn hθ hO hX
              (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)) hwt)
            (hy.elim fun _ hX => Subst.coh_optIn hθ hc hO hX hwt) (hΓ.optIn y) (hΔ.optIn (ι y))
            φ)
      else if hv : (θ.wit y).isVal = true then
        WFF.subst ι (θ.optVal y) (hy.elim fun _ hX => Subst.ok_optVal hθ hO hX hv)
          (hy.elim fun _ hX => Subst.coh_optVal hθ hc hO hX hv) (hΓ.optIn y) hΔ φ
      else .bot
  | _, _, _, _, _, _, _, _, _, _, .up hU _ _ => by up_off hU
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .optx hO .ident y hy φ =>
      .optx hO .ident (ι y)
        (hy.elim fun X hX => by
          obtain ⟨hT, hO', hr⟩ := Ctx.witT_spec hX
          obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ hr) (hc y _ hr [] (by up_free))
          exact ⟨Y, Ctx.witT_of hT hO' hY⟩)
        (WFF.subst ι (θ.optInT y (ι y))
          (hy.elim fun X hX => Subst.ok_optInT hθ hX (hc y _ (Ctx.witT_spec hX).2.2 []
              (by up_free)))
          (hy.elim fun _ hX => Subst.coh_optInT hθ hc hX) (hΓ.optInT y) (hΔ.optInT (ι y)) φ)

/-! ## Substituting one root -/

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- `r ↦ e`, every other address to itself. -/
def single (r : Root) (e : SubE σ Δ) : Subst σ Δ where
  ty v := if v = .root r then e else .ren v
  wit y := .ren y
  home _ := SubstStack.id σ Δ.home

/-- ⭐**No witness entry is an optional value**: every `◇⁰` survives the substitution, so it
    keeps a formula's shape (`WFF.size_subst`).  Found by instance search for the substitutions
    the machinery builds. -/
class NoOptVal (θ : Subst σ Δ) : Prop where
  noOpt : ∀ y, (θ.wit y).isWit = true ∨ θ.wit y = .hide

theorem _root_.V12M.SubE.toWit_noOpt : ∀ e : SubE σ Δ, e.toWit.isWit = true ∨ e.toWit = .hide
  | .ren _ => Or.inl rfl
  | .hide => Or.inr rfl
  | .tm (.diatm z hz b) => by
      change (if hO : ModalSys.Opt = true ∧ ModalSys.keepOpt = false then _
        else WitE.hide).isWit = true ∨ (if hO : ModalSys.Opt = true ∧ ModalSys.keepOpt = false
          then _ else WitE.hide) = .hide
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
  | .tm (.var _ _) => Or.inr rfl
  | .tm (.func _) => Or.inr rfl
  | .tm .unit => Or.inr rfl
  | .tm (.pair _ _) => Or.inr rfl
  | .tm (.boxtm _) => Or.inr rfl

theorem _root_.V12M.WitE.noOpt_mono {Δ' : Ctx} (h : Δ.Le Δ') {e : WitE σ Δ}
    (he : e.isWit = true ∨ e = .hide) : (e.mono h).isWit = true ∨ e.mono h = .hide := by
  rcases he with he | he
  · exact Or.inl ((WitE.isWit_mono h e).trans he)
  · subst he
    exact Or.inr rfl

instance noOptVal_box (θ : Subst σ Δ) : θ.box.NoOptVal := ⟨fun _ => SubE.toWit_noOpt _⟩

instance noOptVal_dia (θ : Subst σ Δ) (x ιx : VarSymb) : (θ.dia x ιx).NoOptVal :=
  ⟨fun _ => WitE.noOpt_mono _ (SubE.toWit_noOpt _)⟩

instance noOptVal_under (θ : Subst σ Δ) [hθ : θ.NoOptVal] (d d' : ℕ) (T : VarType)
    (h : Δ (.root (.bnd d')) = none) : (θ.under d d' T h).NoOptVal :=
  ⟨fun y => WitE.noOpt_mono _ (hθ.noOpt y)⟩

instance noOptVal_optIn (θ : Subst σ Δ) [hθ : θ.NoOptVal] (y z : VarSymb) :
    (θ.optIn y z).NoOptVal :=
  ⟨fun y' => WitE.noOpt_mono _ (hθ.noOpt y')⟩

instance noOptVal_optInT (θ : Subst σ Δ) [hθ : θ.NoOptVal] (y z : VarSymb) :
    (θ.optInT y z).NoOptVal :=
  ⟨fun y' => WitE.noOpt_mono _ (hθ.noOpt y')⟩

instance noOptVal_optVal (θ : Subst σ Δ) [hθ : θ.NoOptVal] (y : VarSymb) :
    (θ.optVal y).NoOptVal := ⟨hθ.noOpt⟩

/-- Without optional values, an entry that fits lands on a witness. -/
theorem NoOptVal.isWit {Γ : Ctx} {θ : Subst σ Δ} [hθ : θ.NoOptVal] (hθ' : Ok Γ θ)
    (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X) :
    (θ.wit y).isWit = true := by
  rcases hθ.noOpt y with h | h
  · exact h
  · have := hθ'.wit hO y X hy
    rw [h] at this
    exact this.elim

instance noOptVal_single (r : Root) (e : SubE σ Δ) : (single r e).NoOptVal :=
  ⟨fun _ => Or.inl rfl⟩

theorem single_self (r : Root) (e : SubE σ Δ) : single r e (.root r) = e :=
  if_pos (e := SubE.ren (.root r)) rfl

/-- A substitution's entry at the root it sets, by that construction's lemma (more constructions
    add rules: `toFree_slot`, `set_root`). -/
syntax "slot_rfl" : tactic
macro_rules | `(tactic| slot_rfl) => `(tactic| exact if_pos rfl)
macro_rules | `(tactic| slot_rfl) => `(tactic| exact Subst.under_slot _ _ _ _ _)
macro_rules | `(tactic| slot_rfl) => `(tactic| exact Subst.single_self _ _)

def singleIdx (r : Root) (e : SubE σ Δ) : VarSymb → VarSymb :=
  fun i => if i.rt = r then e.idxAlong i.path else i

theorem ok_single {Γ : Ctx} {r : Root} {T : VarType} {e : SubE σ Δ} (hle : Γ.Le Δ)
    (he : e.OkRef T) : Ok (Γ.insert r T) (single r e) := by
  refine ⟨fun v U hlp hv => ?_, fun _ y X hy => hle.wit y X hy⟩
  by_cases hvr : v = .root r
  · subst hvr
    have hTU : T = U := by simpa [Ctx.insert] using hv
    subst hTU
    rw [show single r e (.root r) = e from if_pos rfl]
    exact he
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    rw [show single r e v = .ren v from if_neg hvr]
    exact (Ctx.ref_nonproj Δ hlp).trans (hle v U hv')

/-- Away from the replaced root, a single-root substitution is the identity renaming. -/
theorem at_single_of_rt_ne {r : Root} {e : SubE σ Δ} :
    ∀ {v : VarSymb}, v.rt ≠ r → (single r e).at v = .ren v
  | .root r', h => by
      change (if (VarSymb.root r') = .root r then e else SubE.ren (.root r')) = _
      exact if_neg (fun he => h (VarSymb.root.inj he))
  | .step v s, h => by
      change (if s.isStruct then ((single r e).at v).proj s else single r e (.step v s)) = _
      by_cases hs : s.isStruct = true
      · rw [if_pos hs, at_single_of_rt_ne (v := v) h]
        rfl
      · rw [if_neg hs]
        change (if (VarSymb.step v s) = .root r then e else SubE.ren (.step v s)) = _
        exact if_neg (fun he => by cases he)

theorem coh_single {Γ : Ctx} {r : Root} {T : VarType} {e : SubE σ Δ} (hr : Γ.RootFresh r)
    (hle : Γ.Le Δ) (he : e.OkRef T) : Coh (singleIdx r e) (Γ.insert r T) (single r e) := by
  have hT' : ∀ {y : VarSymb} {X : VarType}, (Γ.insert r T).witT y = some X →
      (Γ.insert r T) (.step y .at) = some X →
      Γ.witT y = some X ∧ Γ (.step y .at) = some X ∧ y.rt ≠ r := by
    intro y X hy hyd
    obtain ⟨hT, hO, -⟩ := Ctx.witT_spec hy
    have hyd' := Ctx.insert_ne_some hyd (fun he => by cases he)
    have hrt : y.rt ≠ r := by
      intro he
      have h₀ := hr.ty (.step y .at) he
      rw [h₀] at hyd'
      cases hyd'
    exact ⟨Ctx.witT_of_at hT hO hyd', hyd', hrt⟩
  refine coh_of (ok_single hle he) ?_ ?_ ?_ ?_
    (fun y X z hy hyd hz => by
      obtain ⟨-, -, hrt⟩ := hT' hy hyd
      rw [at_single_of_rt_ne hrt] at hz ⊢
      have hz' : y = z := hz
      subst hz'
      rw [show single r e (.step y .at) = .ren (.step y .at) from if_neg (t := e)
        (show VarSymb.step y .at ≠ .root r from fun he => by cases he)]
      rfl)
    (fun y X z hy hyd hz => by
      obtain ⟨hy', hyd', hrt⟩ := hT' hy hyd
      rw [at_single_of_rt_ne hrt] at hz
      have hz' : y = z := hz
      subst hz'
      exact ⟨X, hle.witT hy', hle.ty _ _ hyd'⟩)
  rotate_left
  · intro _ y X hy p _ _
    have hrt : y.rt ≠ r := fun he' => by
      change Γ.wit y = some X at hy
      rw [hr.wit y he'] at hy; cases hy
    change y.ext p = if (y.ext p).rt = r then _ else y.ext p
    rw [VarSymb.ext_rt, if_neg hrt]
  · intro _ y X z _ _ hz
    have hz' : y = z := hz
    subst hz'
    have hne : VarSymb.step y .dia ≠ .root r := fun he => by cases he
    rw [show single r e (.step y .dia) = .ren (.step y .dia) from if_neg (t := e) hne]
    rfl
  · intro _ y X z hy hyd hz _
    have hz' : y = z := hz
    subst hz'
    change Γ.wit y = some X at hy
    replace hyd := Ctx.insert_ne_some hyd (fun he => by cases he)
    exact ⟨X, hle.wit y X hy, hle.ty _ _ hyd⟩
  intro v U hlp hv p _
  by_cases hvr : v = .root r
  · subst hvr
    rw [show single r e (.root r) = e from if_pos rfl]
    change e.idxAlong p = if ((VarSymb.root r).ext p).rt = r then
      e.idxAlong ((VarSymb.root r).ext p).path else _
    simp only [VarSymb.ext_rt, VarSymb.ext_path, VarSymb.rt, VarSymb.path, List.nil_append,
      if_true]
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    have hrt : v.rt ≠ r := fun he' => by
      rw [hr v he'] at hv'
      cases hv'
    rw [show single r e v = .ren v from if_neg hvr]
    change v.ext p = if (v.ext p).rt = r then _ else v.ext p
    rw [VarSymb.ext_rt, if_neg hrt]

end Subst

/-! ### The three readings of `◇⁰_y` under a substitution -/

theorem WFF.subst_optx_wit {σ : Signature} (ι : VarSymb → VarSymb) {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom d') (hO : ModalSys.Opt = true) (y : VarSymb) (hy : ∃ X, Γ.wit y = some X)
    (φ : WFF σ (Γ.optIn y) d) (hwt : (θ.wit y).isWit = true) :
    WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .arrow y hy φ) =
      .optx hO .arrow (ι y)
        (hy.elim fun X hX => WitE.wit_of (hθ.wit hO y X hX) hwt
          (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)))
        (WFF.subst ι (θ.optIn y (ι y))
          (hy.elim fun X hX => Subst.ok_optIn hθ hO hX
            (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)) hwt)
          (hy.elim fun _ hX => Subst.coh_optIn hθ hc hO hX hwt) (hΓ.optIn y) (hΔ.optIn (ι y)) φ) :=
  by rw [WFF.subst, dif_pos hwt]

theorem WFF.subst_optx_val {σ : Signature} (ι : VarSymb → VarSymb) {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom d') (hO : ModalSys.Opt = true) (y : VarSymb) (hy : ∃ X, Γ.wit y = some X)
    (φ : WFF σ (Γ.optIn y) d) (hwt : (θ.wit y).isWit = false) (hv : (θ.wit y).isVal = true) :
    WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .arrow y hy φ) =
      WFF.subst ι (θ.optVal y) (hy.elim fun _ hX => Subst.ok_optVal hθ hO hX hv)
        (hy.elim fun _ hX => Subst.coh_optVal hθ hc hO hX hv) (hΓ.optIn y) hΔ φ := by
  rw [WFF.subst, dif_neg (by rw [hwt]; decide), dif_pos hv]

theorem WFF.subst_optx_absent {σ : Signature} (ι : VarSymb → VarSymb) {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom d') (hO : ModalSys.Opt = true) (y : VarSymb) (hy : ∃ X, Γ.wit y = some X)
    (φ : WFF σ (Γ.optIn y) d) (hwt : (θ.wit y).isWit = false) (hv : (θ.wit y).isVal = false) :
    WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .arrow y hy φ) = .bot := by
  rw [WFF.subst, dif_neg (by rw [hwt]; decide), dif_neg (by rw [hv]; decide)]

/-- ⭐Substituting a term for a root. -/
def WFF.substRoot {σ : Signature} {Γ : Ctx} {d d' : ℕ} (r : Root) {T : VarType}
    (hr : Γ.RootFresh r) (hs : Γ.SlotsFrom d) (hs' : (Γ.insert r T).SlotsFrom d') {a : Ann T}
    (s : Term σ Γ T a) (φ : WFF σ (Γ.insert r T) d') : WFF σ Γ d :=
  WFF.subst (Subst.singleIdx r (.tm s)) (Subst.single r (.tm s))
    (Subst.ok_single (Ctx.Le.refl Γ) rfl) (Subst.coh_single hr (Ctx.Le.refl Γ) rfl) hs' hs φ

/-- ⭐Instantiating the slot `bnd d` (for `∀`-elimination / `∃`-introduction). -/
def WFF.instantiate {σ : Signature} {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) {T : VarType}
    {a : Ann T} (s : Term σ Γ T a) (φ : WFF σ (Γ.insert (.bnd d) T) (d + 1)) : WFF σ Γ d :=
  WFF.substRoot (.bnd d) (hs.rootFresh le_rfl) hs (hs.insert T) s φ

/-- Substituting a term for a free variable (for `=`-elimination). -/
def WFF.substFree {σ : Signature} {Γ : Ctx} {d : ℕ} (u : ℕ) (hu : Γ.RootFresh (.free u))
    (hs : Γ.SlotsFrom d) {T : VarType} {a : Ann T} (s : Term σ Γ T a)
    (φ : WFF σ (Γ.insert (.free u) T) d) : WFF σ Γ d :=
  WFF.substRoot (.free u) hu hs (hs.insertFree u T) s φ

/-- Renaming a fresh root `r` to the address `w` of the target. -/
def WFF.renameRoot {σ : Signature} {Γ Δ : Ctx} {d d' : ℕ} (r : Root) {T : VarType}
    (hr : Γ.RootFresh r) (hle : Γ.Le Δ) (w : VarSymb) (hw : Δ.ref w = some T)
    (hs : (Γ.insert r T).SlotsFrom d) (hs' : Δ.SlotsFrom d') (φ : WFF σ (Γ.insert r T) d) :
    WFF σ Δ d' :=
  WFF.subst (Subst.singleIdx r (.ren w)) (Subst.single r (.ren w))
    (Subst.ok_single (σ := σ) hle hw) (Subst.coh_single hr hle hw) hs hs' φ

/-- ⭐Binding a free variable to the slot `bnd d` (for `∀`-introduction / `∃`-elimination). -/
def WFF.bindFree {σ : Signature} {Γ : Ctx} {d : ℕ} (u : ℕ) (hu : Γ.RootFresh (.free u))
    (hs : Γ.SlotsFrom d) (T : VarType) (φ : WFF σ (Γ.insert (.free u) T) d) :
    WFF σ (Γ.insert (.bnd d) T) (d + 1) :=
  WFF.renameRoot (.free u) hu (Ctx.le_insert hs.root T) (.root (.bnd d))
    (Ctx.ref_insert_root Γ _ T) (hs.insertFree u T) (hs.insert T) φ

/-- ⭐Pair elimination: the components `u₁`, `u₂` become `z.fst`, `z.snd`. -/
def WFF.bindPair {σ : Signature} {Γ : Ctx} {d : ℕ} (u₁ u₂ z : ℕ) (hu : u₁ ≠ u₂)
    (hz₁ : z ≠ u₁) (hu₁ : Γ.RootFresh (.free u₁)) (hu₂ : Γ.RootFresh (.free u₂))
    (hzf : Γ.RootFresh (.free z)) (hs : Γ.SlotsFrom d) (A B : VarType)
    (φ : WFF σ ((Γ.insert (.free u₁) A).insert (.free u₂) B) d) :
    WFF σ (Γ.insert (.free z) (.VTypeProd A B)) d :=
  have hne₁₂ : Root.free u₁ ≠ Root.free u₂ := fun h => hu (Root.free.inj h)
  have hne_z₁ : Root.free z ≠ Root.free u₁ := fun h => hz₁ (Root.free.inj h)
  -- `u₂ ↦ z.snd`, over `Γ, u₁ : A`
  have φ₁ : WFF σ ((Γ.insert (.free u₁) A).insert (.free z) (.VTypeProd A B)) d :=
    WFF.renameRoot (.free u₂) (hu₂.insert_ne hne₁₂ A)
      (Ctx.le_insert (hzf.insert_ne hne_z₁.symm A).root _) (.step (.root (.free z)) .snd)
      (Ctx.ref_insert_snd _ _ A B) ((hs.insertFree u₁ A).insertFree u₂ B)
      ((hs.insertFree u₁ A).insertFree z _) φ
  -- reorder, then `u₁ ↦ z.fst`, over `Γ, z : A × B`
  WFF.renameRoot (.free u₁) (hu₁.insert_ne hne_z₁ _) (Ctx.Le.refl _)
    (.step (.root (.free z)) .fst) (Ctx.ref_insert_fst _ _ A B)
    ((hs.insertFree z _).insertFree u₁ A) (hs.insertFree z _)
    (WFF.mono (Ctx.insert_swap_le hne_z₁.symm _ _) φ₁)

/-- ⭐Substitution commutes with equality at a `◇`-free type: `eqRec` is structural there, so each
    clause is the corresponding clause of `WFF.subst`.  `◇`-free is exactly where `Proof.here_fun`
    states it (§2d), and it is what makes the clauses available: at a `◇` the equality is a `□_x`,
    whose substitution would have to be matched against the witness's own image. -/
theorem WFF.subst_eqRec {σ : Signature} {ι : VarSymb → VarSymb} :
    {Γ Δ : Ctx} → {d d' : ℕ} → (θ : Subst σ Δ) → (hθ : Subst.Ok Γ θ) → (hc : Subst.Coh ι Γ θ) →
    (hΓ : Γ.SlotsFrom d) → (hΔ : Δ.SlotsFrom d') → (T : VarType) → T.diaFree = true →
    {a : Ann T} → (t : Term σ Γ T a) → (s : Term σ Γ T a) →
    WFF.subst ι θ hθ hc hΓ hΔ (eqRec T t s : WFF σ Γ d) =
      eqRec T (Term.subst ι θ hθ hc t) (Term.subst ι θ hθ hc s)
  | _, _, _, _, _, _, _, _, _, .Var, _, .var, t, s => by
      have e : ∀ {Γ' : Ctx} {e' : ℕ} (u v : Term σ Γ' .Var .var),
          (eqRec .Var u v : WFF σ Γ' e') = .eq u v := by
        intro _ _ u v
        cases u <;> cases v <;> rfl
      rw [e t s, e _ _]
      rfl
  | _, _, _, _, _, _, _, _, _, .VTypeOne, _, .one, .unit, .unit => rfl
  | _, _, _, _, θ, hθ, hc, hΓ, hΔ, .VTypeProd A B, hdf, .prod _ _,
      .pair t₁ t₂, .pair s₁ s₂ => by
      simp only [VarType.diaFree, Bool.and_eq_true] at hdf
      change WFF.and (WFF.subst ι θ hθ hc hΓ hΔ (eqRec A t₁ s₁))
        (WFF.subst ι θ hθ hc hΓ hΔ (eqRec B t₂ s₂)) = _
      rw [WFF.subst_eqRec θ hθ hc hΓ hΔ A hdf.1 t₁ s₁,
        WFF.subst_eqRec θ hθ hc hΓ hΔ B hdf.2 t₂ s₂]
      rfl
  | _, _, _, _, θ, hθ, hc, hΓ, hΔ, .VTypeBox A, hdf, .box _, .boxtm t, .boxtm s => by
      change WFF.box (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc)
        hΓ.boxIn hΔ.boxIn (eqRec A t s)) = _
      rw [WFF.subst_eqRec θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn A hdf t s]
      rfl


namespace Subst

/-- At the replaced root it is the entry. -/
theorem at_single_root {σ : Signature} {Δ : Ctx} (r : Root) (e : SubE σ Δ) :
    (single r e).at (.root r) = e := by
  change (if (VarSymb.root r) = .root r then e else SubE.ren (.root r)) = _
  exact if_pos rfl

/-- At a projection of the replaced root, a pair entry gives that component.  This is what a hole
    term built from the slot's own `.fst` / `.snd` address reads off (`Proof.here_fst`). -/
theorem at_single_fst {σ : Signature} {Δ : Ctx} (r : Root) {A B : VarType} {a : Ann A} {b : Ann B}
    (s : Term σ Δ A a) (t : Term σ Δ B b) :
    (single r (.tm (Term.pair s t))).at (.step (.root r) .fst) = .tm s := by
  change (if Step.fst.isProj then ((single r (SubE.tm (Term.pair s t))).at (.root r)).proj .fst
    else _) = _
  rw [if_pos (show Step.fst.isProj = true from rfl), at_single_root]
  rfl

theorem at_single_snd {σ : Signature} {Δ : Ctx} (r : Root) {A B : VarType} {a : Ann A} {b : Ann B}
    (s : Term σ Δ A a) (t : Term σ Δ B b) :
    (single r (.tm (Term.pair s t))).at (.step (.root r) .snd) = .tm t := by
  change (if Step.snd.isProj then ((single r (SubE.tm (Term.pair s t))).at (.root r)).proj .snd
    else _) = _
  rw [if_pos (show Step.snd.isProj = true from rfl), at_single_root]
  rfl

end Subst

end V12M
