import QML.QML_v12m_BIdName
import QML.QML_v12m_ReadNameD

/-!
# QML v12m — arrow names on the networks' worlds

With arrow witnesses a world's language has witness roots: a root `x` standing for a possible
object one arrow back, read along the arrow in.  The world's theory decides whether that object is
there, **arrow presence** `◇⁰_x ⊤`, and names its content by a Henkin root (`Proof.opt_name`, then
the world's `∃`-witness property `BWorld.exW`).  The sibling of `BIdName` for the arrow kind (docs
§12.57, step 4); stated once for every `BWorld`.

* `TCanon.instantiate_optName`: the name formula instantiated is `nameSentD`.
* `BWorld.ArrName w x`: such a name; ⭐`exists_arrName`.
* `BWorld.ArrPres w x`, `ArrPres.name`: presence, and the name chosen for it.
* ⭐`ArrName.readAt`: a body of `x`'s arrow view read at the name (`Term.readNamesD`).  A world's
  own language declares no content at its top (`Ctx.Flat.noTopDia`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

/-- A flat context declares no content at its top. -/
theorem Ctx.Flat.noTopDia {Γ : Ctx} (hf : Γ.Flat) : Γ.NoTopDia := fun u _ T _ h => by
  obtain ⟨r, hr⟩ := hf.ty _ T h
  cases hr

namespace TCanon

variable {σ : Signature} (hO : ModalSys.Opt = true)

/-- `◇⁰_y (y.dia ≡ e)` instantiated at `t` is `nameSentD`. -/
theorem instantiate_optName {Γ Γ' : Ctx} [Γ.NoSlots] [Γ'.NoSlots] (h : Γ.Le Γ') {y : VarSymb}
    {X : VarType} (hy : Γ.wit y = some X) {a : Ann X} (t : Term σ Γ' X a) :
    WFF.instantiate Ctx.NoSlots.slots t (WFF.mono (h.insert (.bnd 0) X) (WFF.optName hO hy)) =
      nameSentD hO (h.wit _ _ hy) t := by
  have hyT : Γ'.wit y = some X := h.wit _ _ hy
  have hne : y.rt ≠ .bnd 0 := fun he => by
    rw [(Ctx.NoSlots.slots (Γ := Γ')).wit y 0 he le_rfl] at hyT
    cases hyT
  rw [WFF.instantiate, WFF.substRoot,
    WFF.subst_mono (hΓ := (Ctx.NoSlots.slots (Γ := Γ)).insert X)]
  have hz : Subst.singleIdx (.bnd 0) (.tm t) y = y := if_neg hne
  have hθ := (Subst.ok_single (Ctx.Le.refl Γ') (Γ := Γ') (r := .bnd 0) (T := X) (e := .tm t)
    rfl).restrict (h.insert (.bnd 0) X)
  have hc := (Subst.coh_single ((Ctx.NoSlots.slots (Γ := Γ')).rootFresh le_rfl)
    (Ctx.Le.refl Γ') (T := X) (e := .tm t) rfl).restrict (h.insert (.bnd 0) X)
  have hyI : (Γ.insert (.bnd 0) X).wit y = some X :=
    (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).rf X).wit _ _ hy
  have hθz := Subst.ok_optIn hθ hO (y := y) (z := y) (X := X) hyI
    (rfl : (WitE.ren y : WitE σ Γ').idxAlong [] = y) rfl
  have hcz : Subst.Coh (Subst.singleIdx (.bnd 0) (.tm t)) ((Γ.insert (.bnd 0) X).optIn y)
      ((Subst.single (.bnd 0) (.tm t)).optIn y y) := by
    have := Subst.coh_optIn hθ hc hO (y := y) hyI rfl
    rwa [hz] at this
  have hat : ((Subst.single (.bnd 0) (.tm t)).optIn y y).at (.step y .dia) =
      .ren (.step y .dia) := by
    rw [Subst.at_nonproj _ rfl, Subst.optIn_content]
    rfl
  have hat₂ : ((Subst.single (.bnd 0) (.tm t)).optIn y y).at (.root (.bnd 0)) =
      .tm (Term.mono (Ctx.le_optIn _ y) t) := by
    change ((Subst.single (.bnd 0) (.tm t)).optIn y y) (.root (.bnd 0)) = _
    rw [Subst.optIn_ne _ _ (fun h => by cases h), Subst.single_root]
    rfl
  rw [WFF.subst_optx_eq (Γ := Γ.insert (.bnd 0) X) (Δ := Γ') _ _ _ _ _ hO y ⟨X, hyI⟩ _
      hz ⟨X, hyT⟩ hθz hcz rfl, WFF.subst_eqH,
    eqH_congr hO (Term.subst_eta_renAt _ _ _ X _ _ _
        (Ctx.ref_optIn_content (Γ := Γ') hyT) hat)
      (Term.subst_eta_tm _ _ _ X _ _ _ hat₂)]

end TCanon

namespace BArrow

namespace BWorld

variable {σ : Signature} (hO : ModalSys.Opt = true)

/-- `◇⁰_x ⊤` at a stage where `x` is a witness: the arrow in is in the extent of what `x` stands
    for. -/
abbrev arrPresent {Γ : Ctx} {x : VarSymb} {A : VarType} (hx : Γ.wit x = some A) : WFF σ Γ 0 :=
  .optx hO .arrow x ⟨A, hx⟩ .top

/-- ⭐**An arrow name** for the witness `x` at the world `w`: at a stage `i` where `x` is a
    witness, and a later stage `i₀` with a Henkin root `c`, the theory says `◇⁰_x (x.dia ≡ c)`. -/
structure ArrName (w : BWorld σ) (x : VarSymb) where
  i : ℕ
  A : VarType
  hx : (w.ctx i).wit x = some A
  i₀ : ℕ
  hi : i ≤ i₀
  c : ℕ
  hc : (w.ctx i₀).ref (.root (.free c)) = some A
  hname : WFF.instantiate Ctx.NoSlots.slots (Term.eta (.root (.free c)) A hc)
      (WFF.mono ((w.le hi).insert (.bnd 0) A) (WFF.optName hO hx)) ∈ w.M i₀

/-- ⭐**Arrow presence gives a name**: `opt_name`, then the world's `∃`-witness property. -/
theorem exists_arrName (w : BWorld σ) {i : ℕ} {x : VarSymb} {A : VarType}
    (hx : (w.ctx i).wit x = some A) (hp : arrPresent (σ := σ) hO hx ∈ w.M i) :
    Nonempty (ArrName hO w x) := by
  have hex : (.ex A (WFF.optName hO hx) : WFF σ (w.ctx i) 0) ∈ w.M i :=
    mem_of_provable (Δ := [_]) (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hp)
      ⟨Proof.opt_name hO hx⟩
  obtain ⟨i₀, hi, c, hc, hmem⟩ := w.exW hex
  exact ⟨⟨i, A, hx, i₀, hi, c, hc, hmem⟩⟩

/-- ⭐**Arrow presence**: at some stage where `x` is a witness, `◇⁰_x ⊤`. -/
def ArrPres (w : BWorld σ) (x : VarSymb) : Prop :=
  ∃ (i : ℕ) (A : VarType) (hx : (w.ctx i).wit x = some A), arrPresent (σ := σ) hO hx ∈ w.M i

variable {hO}

/-- The name chosen for a present witness. -/
noncomputable def ArrPres.name {w : BWorld σ} {x : VarSymb} (h : ArrPres hO w x) :
    ArrName hO w x :=
  (h.elim fun _ h => h.elim fun _ h => h.elim fun hx hp => exists_arrName hO w hx hp).some

/-- Presence read at a later stage. -/
theorem arrPresent_lift {w : BWorld σ} {i j : ℕ} (hij : i ≤ j) {x : VarSymb} {A : VarType}
    (hx : (w.ctx i).wit x = some A) (hp : arrPresent (σ := σ) hO hx ∈ w.M i) :
    arrPresent (σ := σ) hO ((w.le hij).wit _ _ hx) ∈ w.M j :=
  (mem_lift (w := w) hij).mp hp

/-- ⭐**An arrow name's sentence is `nameSentD`** at its stage. -/
theorem ArrName.nameSent_mem {w : BWorld σ} {x : VarSymb} (d : ArrName hO w x) :
    TCanon.nameSentD hO ((w.le d.hi).wit _ _ d.hx)
      (Term.eta (σ := σ) (.root (.free d.c)) d.A d.hc) ∈ w.M d.i₀ := by
  have h := d.hname
  rw [TCanon.instantiate_optName hO (w.le d.hi) d.hx] at h
  exact h

theorem ArrName.decl {w : BWorld σ} {x : VarSymb} (d : ArrName hO w x) {j : ℕ} (hj : d.i₀ ≤ j) :
    (w.ctx j).wit x = some d.A :=
  (w.le (d.hi.trans hj)).wit _ _ d.hx

theorem ArrName.declName {w : BWorld σ} {x : VarSymb} (d : ArrName hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) : (w.ctx j).ref (.root (.free d.c)) = some d.A :=
  (w.le hj).ref d.hc

/-- ⭐**A body of `x`'s arrow view read at the name**, at a stage past the name: its content
    `x.dia` to the name. -/
noncomputable def ArrName.readAt {w : BWorld σ} {x : VarSymb} (d : ArrName hO w x) {j : ℕ}
    (hj : d.i₀ ≤ j) {A : VarType} {a : Ann A} (t : Term σ ((w.ctx j).optIn x) A a)
    (hU : ModalSys.upOn = false := by up_false) :
    Σ b : Ann A, Term σ (w.ctx j) A b :=
  ⟨_, Term.readNamesD (TCanon.readsNameInD (Ctx.Flat.noTopDia (BWorld.flat _ _)) (d.decl hj)
      (d.declName hj) hU) t⟩

/-- `ArrName.readAt` commutes with raising the stage. -/
theorem ArrName.readAt_mono {w : BWorld σ} {x : VarSymb} (d : ArrName hO w x) {j k : ℕ}
    (hj : d.i₀ ≤ j) (hk : d.i₀ ≤ k) (hjk : j ≤ k) {A : VarType} {a : Ann A}
    (t : Term σ ((w.ctx j).optIn x) A a) (hU : ModalSys.upOn = false := by up_false) :
    Term.mono (w.le hjk) (d.readAt hj t hU).2 =
      (d.readAt hk (Term.mono ((w.le hjk).optIn x) t) hU).2 :=
  (Term.readNamesD_mono _ _ ((w.le hjk).optIn x) (w.le hjk) t).symm

end BWorld

end BArrow

end V12M
