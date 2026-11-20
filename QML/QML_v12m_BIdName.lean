import QML.QML_v12m_BCanonWorld
import QML.QML_v12m_ReadName

/-!
# QML v12m — identity names on the networks' worlds

Under T with `Opt` a world is one of its own successors, and its theory decides whether the identity
arrow is in a possible address's extent: **identity presence**, `◇⁰ᵀ_x ⊤`.  The content there is
named by a Henkin root (`Proof.opt_nameT`, then the world's `∃`-witness property `BWorld.exW`), as
on the staged tree (M2's `TCanon.IdName`).  Stated once for every `BWorld`, so for the growing
tree's nodes and B's network alike (docs §12.56, step 2b).

* `BWorld.IdName w x`: such a name — stages, the root, and the sentence; ⭐`exists_idName`.
* `BWorld.IdPres w x`, `IdPres.name`: presence, and the name chosen for it (any will do,
  `Proof.hereO_fun`).
* ⭐`IdName.readAt`: a body of `x`'s `◇` view, read at the world itself — collapsed onto the
  identity view, then read at the name (M2's `selfTermAt`).  A world's own language declares no
  identity reading (`ctxOf_noTopAt`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace BArrow

/-- A flat context declares nothing below its roots. -/
theorem _root_.V12M.Ctx.Flat.noTopAt {Γ : Ctx} (hf : Γ.Flat) : Γ.NoTopAt := fun u T h => by
  obtain ⟨r, hr⟩ := hf.ty _ T h
  cases hr

/-- A context of declarations declares no identity reading. -/
theorem ctxOf_noTopAt (l : List VarType) : (ctxOf l).NoTopAt := fun _ _ h => by
  obtain ⟨r, e⟩ := ctxOf_decl h
  cases e

/-- A list of entries declares no identity reading. -/
theorem ctxOfE_noTopAt (l : List Entry) : (ctxOfE l).NoTopAt :=
  _root_.V12M.Ctx.Flat.noTopAt inferInstance

namespace BWorld

variable {σ : Signature} (hT : ModalSys.T = true) (hO : ModalSys.Opt = true)

/-- `◇⁰ᵀ_x ⊤` at a stage where `x` is a possible address: the identity arrow is in `x`'s
    extent. -/
abbrev idPresent {Γ : Ctx} {x : VarSymb} {A : VarType} (hx : Γ.ref x = some (.VTypeDia A)) :
    WFF σ Γ 0 :=
  .optx hO .ident x ⟨A, Ctx.witT_of hT hO hx⟩ .top

/-- ⭐**An identity name** for the possible address `x` at the world `w`: at a stage `i` where `x`
    is a possible address, and a later stage `i₀` with a Henkin root `c`, the theory says
    `◇⁰ᵀ_x (x.at ≡ c)`. -/
structure IdName (w : BWorld σ) (x : VarSymb) where
  i : ℕ
  A : VarType
  hx : (w.ctx i).ref x = some (.VTypeDia A)
  i₀ : ℕ
  hi : i ≤ i₀
  c : ℕ
  hc : (w.ctx i₀).ref (.root (.free c)) = some A
  hname : WFF.instantiate Ctx.NoSlots.slots (Term.eta (.root (.free c)) A hc)
      (WFF.mono ((w.le hi).insert (.bnd 0) A) (WFF.optNameT hO (Ctx.witT_of hT hO hx))) ∈ w.M i₀

/-- ⭐**Identity presence gives a name**: `opt_nameT`, then the world's `∃`-witness property. -/
theorem exists_idName (w : BWorld σ) {i : ℕ} {x : VarSymb} {A : VarType}
    (hx : (w.ctx i).ref x = some (.VTypeDia A)) (hp : idPresent (σ := σ) hT hO hx ∈ w.M i) :
    Nonempty (IdName hT hO w x) := by
  have hex : (.ex A (WFF.optNameT hO (Ctx.witT_of hT hO hx)) : WFF σ (w.ctx i) 0) ∈ w.M i :=
    mem_of_provable (Δ := [_]) (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hp)
      ⟨Proof.opt_nameT hO (Ctx.witT_of hT hO hx)⟩
  obtain ⟨i₀, hi, c, hc, hmem⟩ := w.exW hex
  exact ⟨⟨i, A, hx, i₀, hi, c, hc, hmem⟩⟩

/-- ⭐**Identity presence**: at some stage where `x` is a possible address, `◇⁰ᵀ_x ⊤`. -/
def IdPres (w : BWorld σ) (x : VarSymb) : Prop :=
  ∃ (i : ℕ) (A : VarType) (hx : (w.ctx i).ref x = some (.VTypeDia A)),
    idPresent (σ := σ) hT hO hx ∈ w.M i

variable {hT hO}

/-- The name chosen for a present address. -/
noncomputable def IdPres.name {w : BWorld σ} {x : VarSymb} (h : IdPres hT hO w x) :
    IdName hT hO w x :=
  (h.elim fun _ h => h.elim fun _ h => h.elim fun hx hp => exists_idName hT hO w hx hp).some

/-- Presence read at a later stage. -/
theorem idPresent_lift {w : BWorld σ} {i j : ℕ} (hij : i ≤ j) {x : VarSymb} {A : VarType}
    (hx : (w.ctx i).ref x = some (.VTypeDia A)) (hp : idPresent (σ := σ) hT hO hx ∈ w.M i) :
    idPresent (σ := σ) hT hO ((w.le hij).ref hx) ∈ w.M j :=
  (mem_lift (w := w) hij).mp hp

/-- ⭐**An identity name's sentence is `nameSent`** at its stage: `x` realised here, its content
    `≡` to the name. -/
theorem IdName.nameSent_mem {w : BWorld σ} {x : VarSymb} (d : IdName hT hO w x) :
    TCanon.nameSent hT hO ((w.le d.hi).ref d.hx) (Term.eta (σ := σ) (.root (.free d.c)) d.A d.hc)
      ∈ w.M d.i₀ := by
  have h := d.hname
  rw [TCanon.instantiate_optNameT hO (w.le d.hi) (Ctx.witT_of hT hO d.hx)] at h
  exact h

theorem IdName.decl {w : BWorld σ} {x : VarSymb} (d : IdName hT hO w x) {j : ℕ} (hj : d.i₀ ≤ j) :
    (w.ctx j).ref x = some (.VTypeDia d.A) :=
  (w.le (d.hi.trans hj)).ref d.hx

theorem IdName.declName {w : BWorld σ} {x : VarSymb} (d : IdName hT hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) : (w.ctx j).ref (.root (.free d.c)) = some d.A :=
  (w.le hj).ref d.hc

/-- ⭐**A body of `x`'s `◇` view read at the world itself**, at a stage past the name: collapsed
    onto `x`'s identity view (its content to `x.at`), then read at the name (`x.at` to the name)
    — M2's `selfTermAt`. -/
noncomputable def IdName.readAt {w : BWorld σ} {x : VarSymb} (d : IdName hT hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) {A : VarType} {a : Ann A} (t : Term σ ((w.ctx j).diaIn x) A a) :
    Σ b : Ann A, Term σ (w.ctx j) A b :=
  ⟨_, Term.readNames (TCanon.readsNameIn hT hO (Ctx.Flat.noTopAt (BWorld.flat _ _)) (d.decl hj)
      (d.declName hj))
    (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ ⟨_, d.decl hj⟩) t)⟩

/-- `IdName.readAt` commutes with raising the stage. -/
theorem IdName.readAt_mono {w : BWorld σ} {x : VarSymb} (d : IdName hT hO w x) {j k : ℕ}
    (hj : d.i₀ ≤ j) (hk : d.i₀ ≤ k) (hjk : j ≤ k) {A : VarType} {a : Ann A}
    (t : Term σ ((w.ctx j).diaIn x) A a) :
    Term.mono (w.le hjk) (d.readAt hj t).2 =
      (d.readAt hk (Term.mono ((w.le hjk).diaIn x) t)).2 := by
  change _ = Term.readNames _ (Term.collapse _ (Term.mono ((w.le hjk).diaIn x) t))
  rw [Term.collapse_mono (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ ⟨_, d.decl hj⟩)
      (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ ⟨_, d.decl hk⟩) ((w.le hjk).diaIn x)
      ((w.le hjk).optInT x) t,
    Term.readNames_mono (TCanon.readsNameIn hT hO (Ctx.Flat.noTopAt (BWorld.flat _ _)) (d.decl hj)
        (d.declName hj))
      (TCanon.readsNameIn hT hO (Ctx.Flat.noTopAt (BWorld.flat _ _)) (d.decl hk) (d.declName hk))
      ((w.le hjk).optInT x) (w.le hjk)]
  rfl

end BWorld

end BArrow

end V12M
