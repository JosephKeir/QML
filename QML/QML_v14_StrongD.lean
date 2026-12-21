import QML.QML_v14_Completeness

/-!
# QML v14 — strong surjective D at `𝟙` (V13's strong D), derived

V13's strong D (`∃o : ◇𝟙. ◇_o ⊤`, some possible object has a nonempty extent; `WFF.dStrong`)
was an axiom of its own behind the flag `DStrongW`.  V14 retires the flag: D's strong laws are
its rows (`docs/v14-plan.md` §8 item 3), `onto`/`inj` at kind `ser`, and V13's strong D is
strong surjective D for possible objects (the dia onto row) read at `𝟙` (`Proof.dStrong`), derived
semantically, through completeness: the row's model condition (`Model.Laws.diaD`) gives, at some
successor of the focus's world, a `◇𝟙` object at the focus with a content there.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- Strong surjective D at `𝟙` holds in every model of D's dia onto row. -/
theorem Model.sat_dStrong_of {M : Model.{u} σ} (hO : M.Laws) (hD : ModalSys.D = true)
    (hs : ModalSys.onto .dia .ser = true) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) :
    sat η (WFF.dStrong (σ := σ) Γ) := by
  obtain ⟨v, -, P⟩ := hO.diaD hD hs Γ.toView .unit (η.wsem η.ρ₀) hη.arrowW
    (.dia fun _ _ _ => .unit)
  obtain ⟨p, h, -⟩ := P PUnit.unit
  exact (Model.sat_dStrong η).mpr ⟨p, v, h⟩

/-- Strong surjective D at `𝟙` holds wherever strong surjective K, T or B for possible objects
    is on at some value pair out of the focus's world: at `𝟙`, the row gives a possible object
    present there. -/
theorem Model.sat_dStrong_of_relK {M : Model.{u} σ} (hO : M.Laws) {k : Kind}
    (hs : ModalSys.onto .dia k = true) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) {v : M.frame.W}
    (hk : M.frame.RelK k (η.world Γ.focus) v) : sat η (WFF.dStrong (σ := σ) Γ) := by
  obtain ⟨p, h, -⟩ := hO.dia hs Γ.toView .unit (η.wsem η.ρ₀) hη.arrowW
    (.dia fun _ _ _ => .unit) hk PUnit.unit
  exact (Model.sat_dStrong η).mpr ⟨p, v, h⟩

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐**Strong surjective D at `𝟙`, derived**: with D's dia onto row on, some possible object has
    a nonempty extent, `∃o : ◇𝟙. ◇_o ⊤`, in every context. -/
theorem Proof.dStrong (hD : ModalSys.D = true) (hs : ModalSys.onto .dia .ser = true)
    (Γ : Ctx) : Nonempty (Proof σ Γ [] (WFF.dStrong Γ)) :=
  completeness fun _ _ hO _ hη => Model.sat_dStrong_of hO hD hs hη

/-- ⭐**Strong surjective D at `𝟙` from naming** (strong surjective K for possible objects;
    write-up §11 point 5): with D and `onto dia edge` on. -/
theorem Proof.dStrong_of_edge (hD : ModalSys.D = true) (hs : ModalSys.onto .dia .edge = true)
    (Γ : Ctx) : Nonempty (Proof σ Γ [] (WFF.dStrong Γ)) :=
  completeness fun M _ hO η hη =>
    have ⟨_, hv⟩ := M.frame.serial hD (η.world Γ.focus)
    Model.sat_dStrong_of_relK hO hs hη (k := .edge) hv

/-- ⭐**Strong surjective D at `𝟙` from strong surjective T for possible objects**: with T and `onto
    dia loop` on, at the pair `(w, w)`. -/
theorem Proof.dStrong_of_loop (hT : ModalSys.T = true) (hs : ModalSys.onto .dia .loop = true)
    (Γ : Ctx) : Nonempty (Proof σ Γ [] (WFF.dStrong Γ)) :=
  completeness fun M _ hO _ hη =>
    Model.sat_dStrong_of_relK hO hs hη (k := .loop) ⟨hT, rfl, M.frame.refl hT _⟩

/-- ⭐**Strong surjective D at `𝟙` from strong surjective B for possible objects**: with B, D and
    `onto dia conv` on; under B a successor and the way back are a value pair. -/
theorem Proof.dStrong_of_conv (hB : ModalSys.B = true) (hD : ModalSys.D = true)
    (hs : ModalSys.onto .dia .conv = true) (Γ : Ctx) : Nonempty (Proof σ Γ [] (WFF.dStrong Γ)) :=
  completeness fun M _ hO η hη =>
    have ⟨_, hv⟩ := M.frame.serial hD (η.world Γ.focus)
    Model.sat_dStrong_of_relK hO hs hη (k := .conv) ⟨hB, hv, M.frame.symm hB hv⟩

end V14
