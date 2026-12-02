import QML.QML_v12m_LeibnizUp
import QML.QML_v12m_BSyntax

/-!
# QML v12m — an edge's language: the child's language with the parent as home

D-b′ piece 1 (docs §12.101).  An edge `x → y` of OB's network gets a theory `T_e`, the theory of
the environment `x`'s environment induces at `y` (§12.100 1).  Its language is
⭐`Ctx.withHome Γ H`: `y`'s declarations and witnesses `Γ`, entered from `x`'s context `H`.
* It has no items: `x`'s names appear only under `⇑`, one level out (`upFrom`'s `upShift`), so they
  never meet `y`'s roots; `x`'s forward images stay in the edge's item map.
* `y`'s objects' back values are `upFrom`'s back entries, as at any view (`Ctx.backTy`).
* It is never flagged (`linked := false`, which claims nothing): `T_e` is a complete `◇`-type read
  through an abstraction into `x`'s view (§12.101 3), so no rule is applied at it.

Here: the former, its inclusions (`Ctx.le_withHome`: the child's own language sits inside; growth at
either end is inclusion, `Ctx.Le.withHome`), no slots (`Ctx.withHome.noSlots`), and a home formula
read from the edge (`WFF.homeUp`, U2's `°` with the home as its source).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace Ctx

/-- ⭐**An edge's language** (docs §12.101): `Γ`'s declarations and witnesses, entered from the
    home `H`; not flagged. -/
def withHome (Γ H : Ctx) : Ctx where
  ty := Γ.ty
  wit := Γ.wit
  wit_dia := Γ.wit_dia
  at_coh := Γ.at_coh
  home := some H
  linked := false

omit [ModalSys] in
@[simp] theorem withHome_apply (Γ H : Ctx) (v : VarSymb) : Γ.withHome H v = Γ v := rfl

omit [ModalSys] in
@[simp] theorem withHome_wit (Γ H : Ctx) (y : VarSymb) : (Γ.withHome H).wit y = Γ.wit y := rfl

omit [ModalSys] in
theorem withHome_home (Γ H : Ctx) : (Γ.withHome H).home = some H := rfl

omit [ModalSys] in
theorem withHome_linked (Γ H : Ctx) : (Γ.withHome H).linked = false := rfl

theorem ref_withHome (Γ H : Ctx) (v : VarSymb) : (Γ.withHome H).ref v = Γ.ref v :=
  ref_congr_rt v fun _ _ => rfl

theorem full_ref_withHome (Γ H : Ctx) (v : VarSymb) :
    (Γ.withHome H).full.ref v = Γ.full.ref v :=
  ref_congr_rt v fun _ _ => rfl

/-- Items are read off `ref`. -/
theorem itemAt_of_ref {Δ Δ' : Ctx} (h : ∀ v, Δ.ref v = Δ'.ref v) {Y : VarSymb} {t : Step}
    (hI : Δ.ItemAt Y t) : Δ'.ItemAt Y t := by
  cases t <;> first | exact hI.elim | (obtain ⟨A, hA⟩ := hI; exact ⟨A, (h Y).symm.trans hA⟩)

/-- `⇑`'s view from an edge is `upFrom` with the edge's home. -/
theorem up_withHome (Γ H : Ctx) : (Γ.withHome H).up = (Γ.withHome H).upFrom H := rfl

/-- ⭐**The child's own language sits inside the edge's**, where it has no home. -/
theorem le_withHome {Γ : Ctx} (hΓ : Γ.home = none) (H : Ctx) : Γ.Le (Γ.withHome H) where
  ty _ _ h := h
  wit _ _ h := h
  home _ := by
    unfold HomeRel
    rw [hΓ]
    trivial

/-- ⭐**Growth at either end is inclusion.** -/
theorem Le.withHome {Γ Γ' H H' : Ctx} (h : Γ.Le Γ') (hH : H.Le H') :
    (Γ.withHome H).Le (Γ'.withHome H') where
  ty := h.ty
  wit := h.wit
  home hU := ⟨fun hl => absurd (show false = true from hl) (by decide),
    HomeIncl.some_iff.mpr ⟨hH.ty, hH.wit, hH.home hU⟩⟩

/-- No slot at an edge, where neither end has one. -/
theorem withHome_slotsFrom {Γ H : Ctx} [hΓ : Γ.NoSlots] [hH : H.NoSlots] :
    (Γ.withHome H).SlotsFrom 0 where
  ty := hΓ.slots.ty
  wit := hΓ.slots.wit
  homes hU := HomeSlots.mk fun H' hH' => by
    cases hH'
    exact ⟨hH.slots.toSlotsAt, hH.slots.homes hU⟩
  fresh hU := UpFreshWH.mk (fun Y t q T hI hq hr => (hΓ.slots.fresh hU).self Y t q T
      (itemAt_of_ref (full_ref_withHome Γ H) hI) hq ((full_ref_withHome Γ H _).symm.trans hr))
    fun H' hH' => by
    cases hH'
    exact hH.slots.fresh hU

instance withHome.noSlots {Γ H : Ctx} [Γ.NoSlots] [H.NoSlots] : (Γ.withHome H).NoSlots :=
  ⟨withHome_slotsFrom⟩

/-- `⇑`'s view from an edge has no slot. -/
theorem slotsFrom_withHome_up {Γ H : Ctx} [Γ.NoSlots] [H.NoSlots] (hU : ModalSys.upOn = true) :
    (Γ.withHome H).up.SlotsFrom 0 :=
  withHome_slotsFrom.up (withHome_slotsFrom.homes hU)

end Ctx

/-- ⭐**A home formula read from an edge**: `⇑ψ°`, with `ψ°` the home's formula one level out
    (`Subst.shiftH`, U2's `°` with the home as its source). -/
noncomputable def WFF.homeUp (hU : ModalSys.upOn = true) {Γ H : Ctx} [Γ.NoSlots] [H.NoSlots]
    {σ : Signature} (ψ : WFF σ H 0) : WFF σ (Γ.withHome H) 0 :=
  .up hU rfl (WFF.subst VarSymb.upShift (Subst.shiftH (Γ.withHome H).up)
    (Subst.ok_shiftH (Subst.ShiftFits.upFrom (Γ.withHome H) H))
    (Subst.coh_shiftH (Subst.ShiftFits.upFrom (Γ.withHome H) H) rfl) Ctx.NoSlots.slots
    (Ctx.slotsFrom_withHome_up hU) ψ)

end V12M
