import QML.QML_v14_CraigEigen

/-!
# QML v14 — Craig interpolation: the theorem

Plan §7.2i.  The cases of `QML_v14_Craig` and `QML_v14_CraigEigen` put together over a cut-free
derivation (`craigA`), keeping the invariant `Craig.Inv`: every hypothesis is on the tree, every
right one at a place reached from `f`, every left one reached or a trivial `t = t` (which only
reflexivity and replacement put elsewhere).  At a context, with `f` its focus, the interpolant
is a formula of the context itself (`craig`).

⭐**An algorithm** (plan §8 item 9): `craigA`, `Der.Raw.craigD`, `Der.craigD` and `Proof.craigD`
are computable `def`s returning the interpolant with its derivations (axioms `propext`,
`Quot.sound`).  The chains from the focus are data (`Tree.ReachD`); the theorem forms
(`Der.craig`, `Proof.craig`) choose them from `Reach` inside their proofs.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Trivial equations -/

/-- A trivial equation reads as a trivial equation. -/
theorem Hyp.Triv.reads {C : Ctx} {e y : Hyp σ} (ht : e.Triv) (re : Hyp.Reads C e y) : y.Triv := by
  obtain ⟨hx, rfl⟩ := re
  obtain ⟨u, hu⟩ := ht
  change ∃ u', WFF.wk e.2 (Ctx.inc_on hx) = .eq u' u'
  rw [hu]
  exact ⟨_, rfl⟩

theorem Hyp.not_triv {Γ : Ctx} {φ : WFF σ Γ} (h : ∀ u, φ ≠ .eq u u) :
    ¬ Hyp.Triv (⟨Γ, φ⟩ : Hyp σ) := fun ⟨u, e⟩ => h u e

theorem Hyp.Reads.not_triv {C : Ctx} {x : Hyp σ} {Γ : Ctx} {φ : WFF σ Γ}
    (r : Hyp.Reads C x ⟨Γ, φ⟩) (h : ∀ u, φ ≠ .eq u u) : ¬ x.Triv := fun ht =>
  Hyp.not_triv h (ht.reads r)

/-! ## The invariant -/

/-- Some strong law is in force: an injectivity, onto, gluing, pairing or extension flag. -/
def ModalSys.HasLaw : Prop :=
  (∃ m k, ModalSys.inj m k = true) ∨ (∃ m k, ModalSys.onto m k = true) ∨
    ∃ k, ModalSys.glue k = true ∨ ModalSys.pair k = true ∨ ModalSys.ext k = true

theorem LawInst.hasLaw {Γ : Ctx} {pre post : WFF σ Γ} (h : LawInst Γ pre post) :
    ModalSys.HasLaw := by
  cases h with
  | @box k hs => exact .inl ⟨.box, k, hs⟩
  | @dia k hs => exact .inl ⟨.dia, k, hs⟩
  | @liftB k hs => exact .inl ⟨.box, k, hs⟩
  | @liftD k hs => exact .inl ⟨.dia, k, hs⟩
  | @ontoBox k hs => exact .inr (.inl ⟨.box, k, hs⟩)
  | @ontoDia k hs => exact .inr (.inl ⟨.dia, k, hs⟩)
  | ontoBoxD _ hs => exact .inr (.inl ⟨.box, .ser, hs⟩)
  | ontoDiaD _ hs => exact .inr (.inl ⟨.dia, .ser, hs⟩)
  | injBoxD _ hs => exact .inl ⟨.box, .ser, hs⟩
  | injDiaD _ hs => exact .inl ⟨.dia, .ser, hs⟩
  | ontoLiftB hs => exact .inr (.inl ⟨.box, .comp, hs⟩)
  | ontoLiftD hs => exact .inr (.inl ⟨.dia, .comp, hs⟩)
  | ontoLiftBE hs => exact .inr (.inl ⟨.box, .eucl, hs⟩)
  | ontoLiftDE hs => exact .inr (.inl ⟨.dia, .eucl, hs⟩)
  | @glue k hs => exact .inr (.inr ⟨k, .inl hs⟩)
  | glueD _ hs => exact .inr (.inr ⟨.ser, .inl hs⟩)
  | @glueL k hs => exact .inr (.inr ⟨k, .inl hs⟩)
  | @pair k hs => exact .inr (.inr ⟨k, .inr (.inl hs)⟩)
  | pairD _ hs => exact .inr (.inr ⟨.ser, .inr (.inl hs)⟩)
  | @pairL k hs => exact .inr (.inr ⟨k, .inr (.inl hs)⟩)
  | @ext k hs => exact .inr (.inr ⟨k, .inr (.inr hs)⟩)
  | extD _ hs => exact .inr (.inr ⟨.ser, .inr (.inr hs)⟩)
  | @extL k hs => exact .inr (.inr ⟨k, .inr (.inr hs)⟩)

/-- ⭐**The invariant of the dispatcher**: the hypotheses on the tree, the right ones at places
    reached from `f`, the left ones reached or trivial; and, with a strong law in force, every
    place reached (the laws stand anywhere).  The chains are given. -/
structure Craig.Inv (C : Ctx) (f : Pos) (Δ Θ : List (Hyp σ)) : Type where
  inΔ : HypsIn Δ C
  inΘ : HypsIn Θ C
  left : ∀ x ∈ Δ, PSum (C.tree.ReachD f x.1.focus) x.Triv
  right : ∀ y ∈ Θ, C.tree.ReachD f y.1.focus
  all : ModalSys.HasLaw → ∀ q, C.tree.Has q → C.tree.ReachD f q

/-- A larger tree with the same places reaches them all again. -/
def Craig.all_back {L L' : Tree} {f : Pos} (h₁ : L.Sk L') (h₂ : L'.Sk L)
    (h : ModalSys.HasLaw → ∀ q, L.Has q → L.ReachD f q) :
    ModalSys.HasLaw → ∀ q, L'.Has q → L'.ReachD f q :=
  fun hi q hq => (h hi q (h₂.has q hq)).mono h₁

/-- A new branch hangs from a place reached. -/
def Craig.all_nu {C Γ : Ctx} {f : Pos} (hL : Γ.tree = C.tree) (m : Pos) (hm : Γ.tree.Has m)
    (h : ModalSys.HasLaw → ∀ q, C.tree.Has q → C.tree.ReachD f q) :
    ModalSys.HasLaw → ∀ q, (Γ.nu m hm).tree.Has q → (Γ.nu m hm).tree.ReachD f q := by
  intro hi q hq
  have hS : C.tree.Sk (Γ.nu m hm).tree := (Ctx.in_nu hL m hm).tree.sk
  if e : q = Γ.newAt m then
    subst e
    exact ((h hi m (hL ▸ hm)).mono hS).arrow (Ctx.arrow_nu Γ m hm)
  else
    exact (h hi q (hL ▸ (Tree.has_add hq).resolve_left e)).mono hS

namespace Craig.Inv

variable {C : Ctx} {f : Pos} {Δ Θ : List (Hyp σ)}

def mono (h : Craig.Inv C f Δ Θ) {C' : Ctx} (hC : C.In C')
    (hall : ModalSys.HasLaw → ∀ q, C'.tree.Has q → C'.tree.ReachD f q) : Craig.Inv C' f Δ Θ :=
  ⟨h.inΔ.mono hC, h.inΘ.mono hC, fun x hx => match h.left x hx with
    | .inl r => .inl (r.mono hC.tree.sk)
    | .inr t => .inr t,
    fun y hy => (h.right y hy).mono hC.tree.sk, hall⟩

def addL (h : Craig.Inv C f Δ Θ) {x : Hyp σ} (hx : x.1.In C)
    (hr : PSum (C.tree.ReachD f x.1.focus) x.Triv) : Craig.Inv C f (x :: Δ) Θ :=
  ⟨h.inΔ.cons hx, h.inΘ, fun y hy => if e : y = x then by subst e; exact hr
    else h.left y ((List.mem_cons.mp hy).resolve_left e), h.right, h.all⟩

def addR (h : Craig.Inv C f Δ Θ) {y : Hyp σ} (hy : y.1.In C)
    (hr : C.tree.ReachD f y.1.focus) : Craig.Inv C f Δ (y :: Θ) :=
  ⟨h.inΔ, h.inΘ.cons hy, h.left, fun z hz => if e : z = y then by subst e; exact hr
    else h.right z ((List.mem_cons.mp hz).resolve_left e), h.all⟩

def reachL (h : Craig.Inv C f Δ Θ) {x : Hyp σ} (hx : x ∈ Δ) (hn : ¬ x.Triv) :
    C.tree.ReachD f x.1.focus :=
  match h.left x hx with
  | .inl r => r
  | .inr t => absurd t hn

/-- A principal formula read on the left, not an equation: its place is reached. -/
def readL (h : Craig.Inv C f Δ Θ) {x : Hyp σ} {Γ : Ctx} {φ : WFF σ Γ} (hx : x ∈ Δ)
    (r : Hyp.Reads C x ⟨Γ, φ⟩) (hn : ∀ u, φ ≠ .eq u u) : C.tree.ReachD f Γ.focus := by
  rw [r.focus]; exact h.reachL hx (r.not_triv hn)

/-- A principal formula read on the right: its place is reached. -/
def readR (h : Craig.Inv C f Δ Θ) {x : Hyp σ} {Γ : Ctx} {φ : WFF σ Γ} (hx : x ∈ Θ)
    (r : Hyp.Reads C x ⟨Γ, φ⟩) : C.tree.ReachD f Γ.focus := by
  rw [r.focus]; exact h.right x hx

end Craig.Inv

/-! ## The dispatcher -/

/-- ⭐⭐**Craig for a cut-free derivation**, every split, reading at `f`. -/
def craigA {f : Pos} : ∀ {C : Ctx} {Δ Θ : List (Hyp σ)}, Der.Raw σ false C Δ Θ →
    ∀ (hf : C.tree.Has f), Craig.Inv C f Δ Θ → CraigStmt C f hf Δ Θ
  | _, _, _, .ax hat hl hr e, _, I => CraigStmt.ax hat hl hr e (I.right _ hr)
  | _, _, _, .botL hl, _, _ => CraigStmt.botL hl
  | _, _, _, .topR hr, _, _ => CraigStmt.topR hr
  | C, _, _, .andL (Γ := Γ) (φ := φ) (ψ := ψ) h d, hf, I => by
      have hΓ : Γ.In C := I.inΔ _ h
      have hr : C.tree.ReachD f Γ.focus := I.reachL h (Hyp.not_triv fun _ e => by cases e)
      exact CraigStmt.andL h (craigA d hf ((I.addL (x := ⟨Γ, ψ⟩) hΓ (.inl hr)).addL
        (x := ⟨Γ, φ⟩) hΓ (.inl hr)))
  | C, _, _, .andR (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, hf, I => by
      have hΓ : Γ.In C := I.inΘ _ h
      have hr : C.tree.ReachD f Γ.focus := I.right _ h
      exact CraigStmt.andR h (craigA d₁ hf (I.addR (y := ⟨Γ, φ⟩) hΓ hr))
        (craigA d₂ hf (I.addR (y := ⟨Γ, ψ⟩) hΓ hr))
  | C, _, _, .orL (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, hf, I => by
      have hΓ : Γ.In C := I.inΔ _ h
      have hr : C.tree.ReachD f Γ.focus := I.reachL h (Hyp.not_triv fun _ e => by cases e)
      exact CraigStmt.orL h (craigA d₁ hf (I.addL (x := ⟨Γ, φ⟩) hΓ (.inl hr)))
        (craigA d₂ hf (I.addL (x := ⟨Γ, ψ⟩) hΓ (.inl hr)))
  | C, _, _, .orR (Γ := Γ) (φ := φ) (ψ := ψ) h d, hf, I => by
      have hΓ : Γ.In C := I.inΘ _ h
      have hr : C.tree.ReachD f Γ.focus := I.right _ h
      exact CraigStmt.orR h (craigA d hf ((I.addR (y := ⟨Γ, ψ⟩) hΓ hr).addR
        (y := ⟨Γ, φ⟩) hΓ hr))
  | C, _, _, .impL (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, hf, I => by
      have hΓ : Γ.In C := I.inΔ _ h
      have hr : C.tree.ReachD f Γ.focus := I.reachL h (Hyp.not_triv fun _ e => by cases e)
      exact CraigStmt.impL h (craigA d₁ hf (I.addR (y := ⟨Γ, φ⟩) hΓ hr))
        (craigA d₂ hf (I.addL (x := ⟨Γ, ψ⟩) hΓ (.inl hr)))
  | C, _, _, .impR (Γ := Γ) (φ := φ) (ψ := ψ) h d, hf, I => by
      have hΓ : Γ.In C := I.inΘ _ h
      have hr : C.tree.ReachD f Γ.focus := I.right _ h
      exact CraigStmt.impR h (craigA d hf ((I.addL (x := ⟨Γ, φ⟩) hΓ (.inl hr)).addR
        (y := ⟨Γ, ψ⟩) hΓ hr))
  | _, _, _, .allL (Γ := Γ) (φ := φ) h r t d, hf, I => by
      exact CraigStmt.allL h r t (craigA d hf (I.addL (x := ⟨Γ, φ.inst t⟩) r.in
        (.inl (I.readL h r fun _ e => by cases e))))
  | _, _, _, .allR (Γ := Γ) (T := T) (hT := hT) (φ := φ) h r d, hf, I => by
      have hC := Ctx.in_addEntry r.tree T hT
      have hf' := hC.tree.sk.has _ hf
      have hall := Craig.all_back hC.tree.sk
        ((Tree.sk_modify (Layer.addE T) Γ.tree Γ.focus).2.trans
          (by rw [r.tree]; exact Tree.Sk.refl _)) I.all
      exact CraigStmt.allR h r (I.right _ h) (hf' := hf')
        (craigA d hf' ((I.mono hC hall).addR (y := ⟨_, φ.instFresh⟩) (Ctx.In.refl _)
          ((I.readR h r).mono hC.tree.sk)))
  | _, _, _, .exL (Γ := Γ) (T := T) (hT := hT) (φ := φ) h r d, hf, I => by
      have hC := Ctx.in_addEntry r.tree T hT
      have hf' := hC.tree.sk.has _ hf
      have hn := r.not_triv fun _ e => by cases e
      have hall := Craig.all_back hC.tree.sk
        ((Tree.sk_modify (Layer.addE T) Γ.tree Γ.focus).2.trans
          (by rw [r.tree]; exact Tree.Sk.refl _)) I.all
      exact CraigStmt.exL h r (I.reachL h hn) (hf' := hf')
        (craigA d hf' ((I.mono hC hall).addL (x := ⟨_, φ.instFresh⟩) (Ctx.In.refl _)
          (.inl ((I.readL h r fun _ e => by cases e).mono hC.tree.sk))))
  | _, _, _, .exR (Γ := Γ) (φ := φ) h r t d, hf, I => by
      exact CraigStmt.exR h r t (craigA d hf (I.addR (y := ⟨Γ, φ.inst t⟩) r.in (I.readR h r)))
  | _, _, _, .refl hx t d, hf, I => by
      exact CraigStmt.refl hx t (craigA d hf (I.addL (Ctx.on_in _ _ hx) (.inr ⟨t, rfl⟩)))
  | C, _, _, .repl (Γ := Γ) (φ := φ) hφ s t he ha re ra d, hf, I => by
      have hn : PSum (C.tree.ReachD f Γ.focus) (Hyp.Triv (⟨Γ, φ.inst t⟩ : Hyp σ)) := by
        rcases I.left _ he with hre | hte
        · exact .inl (by rw [re.focus]; exact hre)
        · have est := hte.reads_eq re
          rcases I.left _ ha with hra | hta
          · exact .inl (by rw [ra.focus]; exact hra)
          · exact .inr (by rw [← est]; exact hta.reads ra)
      exact CraigStmt.repl hφ s t he ha re ra (I.left _ he)
        (craigA d hf (I.addL (x := ⟨Γ, φ.inst t⟩) re.in hn))
  | _, _, _, .nuR (Γ := Γ) (m := m) (hm := hm) (φ := φ) h r d, hf, I => by
      have hC := Ctx.in_nu r.tree m hm
      have hf' := hC.tree.sk.has _ hf
      exact CraigStmt.nuR h r (hf' := hf')
        (craigA d hf' ((I.mono hC (Craig.all_nu r.tree m hm I.all)).addR (y := ⟨_, φ⟩)
          (Ctx.In.refl _) ((I.readR h r).mono hC.tree.sk)))
  | _, _, _, .nuL (Γ := Γ) (φ := φ) h r ha d, hf, I => by
      exact CraigStmt.nuL h r ha (craigA d hf (I.addL (x := ⟨Γ, φ.move (Γ.nuE _ _ ha)⟩) r.in
        (.inl (I.readL h r fun _ e => by cases e))))
  | C, _, _, .gotoL (Γ := Γ) (t := t) (ha := ha) (φ := φ) h d, hf, I => by
      have hΓ : Γ.In C := I.inΔ _ h
      have hr : C.tree.ReachD f Γ.focus := I.reachL h (Hyp.not_triv fun _ e => by cases e)
      exact CraigStmt.gotoL h (craigA d hf (I.addL (x := ⟨Γ.goto t ha, φ⟩)
        (Ctx.goto_in hΓ t ha) (.inl (hr.arrow (hΓ.tree.sk.arrow ha)))))
  | C, _, _, .gotoR (Γ := Γ) (t := t) (ha := ha) (φ := φ) h d, hf, I => by
      have hΓ : Γ.In C := I.inΘ _ h
      have hr : C.tree.ReachD f Γ.focus := I.right _ h
      exact CraigStmt.gotoR h (craigA d hf (I.addR (y := ⟨Γ.goto t ha, φ⟩)
        (Ctx.goto_in hΓ t ha) (hr.arrow (hΓ.tree.sk.arrow ha))))
  | _, _, _, .opnL (Γ := Γ) (y := y) (hy := hy) (φ := φ) h r d, hf, I => by
      have hC := Ctx.in_openW r.tree y hy
      have hf' := hC.tree.sk.has _ hf
      have hall := Craig.all_back hC.tree.sk
        ((Tree.openW_sk Γ.tree y).trans (by rw [r.tree]; exact Tree.Sk.refl _)) I.all
      exact CraigStmt.opnL h r (hf' := hf')
        (craigA d hf' ((I.mono hC hall).addL (x := ⟨_, φ⟩) (Ctx.In.refl _)
          (.inl ((I.readL h r fun _ e => by cases e).mono hC.tree.sk))))
  | _, _, _, .opnR (Γ := Γ) (y := y) (hy := hy) (φ := φ) h r ho d, hf, I => by
      have hC := Ctx.in_openW r.tree y hy
      have hf' := hC.tree.sk.has _ hf
      have hall := Craig.all_back hC.tree.sk
        ((Tree.openW_sk Γ.tree y).trans (by rw [r.tree]; exact Tree.Sk.refl _)) I.all
      exact CraigStmt.opnR h r ho (hf' := hf')
        (craigA d hf' ((I.mono hC hall).addR (y := ⟨_, φ⟩) (Ctx.In.refl _)
          ((I.readR h r).mono hC.tree.sk)))
  | C, _, _, .serial hD hp d, hf, I => by
      have hC : C.In (C.nu _ hp) := (Ctx.inc_nu C _ hp).in
      have hf' := hC.tree.sk.has _ hf
      exact CraigStmt.serial hD hp (hf' := hf')
        (craigA d hf' (I.mono hC (Craig.all_nu rfl _ hp I.all)))
  | C, _, _, @Der.Raw.law _ _ _ _ Γ _ _ hx pre post hL d₁ d₂, hf, I => by
      have hr : C.tree.ReachD f Γ.focus := I.all hL.hasLaw _ (hx.tree.sk.has _ Γ.here)
      exact CraigStmt.law hx hL (craigA d₁ hf (I.addR (y := ⟨_, pre⟩) (Ctx.on_in Γ C hx) hr))
        (craigA d₂ hf (I.addL (x := ⟨_, post⟩) (Ctx.on_in Γ C hx) (.inl hr)))
  | _, _, _, .cut hk _ _ _, _, _ => absurd hk Bool.false_ne_true

/-! ## The theorem -/

theorem mem_four_left {x : Hyp σ} {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (h : x ∈ Δ₁ ++ Δ₂) :
    x ∈ Δ₁ ++ Θ₁ ++ (Δ₂ ++ Θ₂) := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · exact List.mem_append_right _ (List.mem_append_left _ h)

theorem mem_four_right {x : Hyp σ} {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (h : x ∈ Θ₁ ++ Θ₂) :
    x ∈ Δ₁ ++ Θ₁ ++ (Δ₂ ++ Θ₂) := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_right _ (List.mem_append_right _ h)

/-- ⭐⭐**Craig interpolation for raw derivations**, as an algorithm: cut elimination, then the
    dispatcher, the chains from the focus to the hypotheses' places (and, with a strong law on,
    to every place) given. -/
def Der.Raw.craigD {k : Bool} {Γ : Ctx} {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}
    (d : Der.Raw σ k Γ (Δ₁ ++ Δ₂) (Θ₁ ++ Θ₂)) (h₁ : HypsIn (Δ₁ ++ Θ₁) Γ) (h₂ : HypsIn (Δ₂ ++ Θ₂) Γ)
    (hr : ∀ x ∈ Δ₁ ++ Θ₁ ++ (Δ₂ ++ Θ₂), Γ.tree.ReachD Γ.focus x.1.focus)
    (hall : ModalSys.HasLaw → ∀ q, Γ.tree.Has q → Γ.tree.ReachD Γ.focus q) :
    Σ χ : WFF σ Γ, Itp Γ Γ.focus Γ.here Δ₁ Θ₁ Δ₂ Θ₂ χ :=
  have hΔ : HypsIn (Δ₁ ++ Δ₂) Γ := HypsIn.append h₁.app_left h₂.app_left
  have hΘ : HypsIn (Θ₁ ++ Θ₂) Γ := HypsIn.append h₁.app_right h₂.app_right
  let dt : Der.Raw σ true Γ (Δ₁ ++ Δ₂) (Θ₁ ++ Θ₂) := match k, d with
    | false, d => d.withCut
    | true, d => d
  let I : Craig.Inv Γ Γ.focus (Δ₁ ++ Δ₂) (Θ₁ ++ Θ₂) :=
    ⟨hΔ, hΘ, fun x hx => .inl (hr x (mem_four_left hx)), fun y hy => hr y (mem_four_right hy),
      hall⟩
  craigA (Der.Raw.cutElimD dt hΔ hΘ) Γ.here I Δ₁ Θ₁ Δ₂ Θ₂ (List.Subset.refl _)
    (List.Subset.refl _) h₁ h₂

/-- Craig interpolation for raw derivations whose formulas lie within the sequent's tree. -/
theorem Der.Raw.craig {k : Bool} {Γ : Ctx} {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}
    (d : Der.Raw σ k Γ (Δ₁ ++ Δ₂) (Θ₁ ++ Θ₂)) (h₁ : HypsIn (Δ₁ ++ Θ₁) Γ) (h₂ : HypsIn (Δ₂ ++ Θ₂) Γ)
    (hr : ∀ x ∈ Δ₁ ++ Θ₁ ++ (Δ₂ ++ Θ₂), Γ.tree.Reach Γ.focus x.1.focus)
    (hall : ModalSys.HasLaw → ∀ q, Γ.tree.Has q → Γ.tree.Reach Γ.focus q) :
    ∃ χ : WFF σ Γ, Nonempty (Itp Γ Γ.focus Γ.here Δ₁ Θ₁ Δ₂ Θ₂ χ) :=
  let c := Der.Raw.craigD d h₁ h₂ (fun x hx => Classical.choice (Tree.ReachD.nonempty (hr x hx)))
    fun hi q hq => Classical.choice (Tree.ReachD.nonempty (hall hi q hq))
  ⟨c.1, ⟨c.2⟩⟩

/-- ⭐⭐**Craig interpolation for tree sequents**, as an algorithm (`Der.craig`), the chains from
    the focus given. -/
def Der.craigD {k : Bool} {Γ : Ctx} {Δ₁ Θ₁ Δ₂ Θ₂ : List (HypAt σ Γ)}
    (d : Der σ k Γ (Δ₁ ++ Δ₂) (Θ₁ ++ Θ₂))
    (hr : ∀ x ∈ Δ₁ ++ Θ₁ ++ (Δ₂ ++ Θ₂), Γ.tree.ReachD Γ.focus x.pos)
    (hall : ModalSys.HasLaw → ∀ q, Γ.tree.Has q → Γ.tree.ReachD Γ.focus q) :
    Σ χ : WFF σ Γ, Itp Γ Γ.focus Γ.here (Δ₁.map HypOn.toHyp) (Θ₁.map HypOn.toHyp)
      (Δ₂.map HypOn.toHyp) (Θ₂.map HypOn.toHyp) χ := by
  have d' : Der.Raw σ k Γ (Δ₁.map HypOn.toHyp ++ Δ₂.map HypOn.toHyp)
      (Θ₁.map HypOn.toHyp ++ Θ₂.map HypOn.toHyp) := by
    rw [← List.map_append, ← List.map_append]
    exact d
  refine Der.Raw.craigD d' (by rw [← List.map_append]; exact HypsIn.toHyp _)
    (by rw [← List.map_append]; exact HypsIn.toHyp _) (fun x hx => ?_) hall
  have hx' : x ∈ (Δ₁ ++ Θ₁ ++ (Δ₂ ++ Θ₂)).map HypOn.toHyp := by
    simp only [List.map_append]; exact hx
  have y := List.memMapD HypOn.toHyp _ hx'
  rw [← y.2.2]
  exact hr y.1 y.2.1

/-- ⭐⭐**Craig interpolation for tree sequents** (every system: the weak axioms and every strong
    law, injectivity and onto rows, D's rows included, and the lifts): a derivation, with cut or
    without, of a sequent whose hypotheses lie at places of the context's tree reached from its
    focus, split into two parts, has an interpolant at the context.  With a strong law on
    (`ModalSys.HasLaw`: an injectivity or onto flag), the focus must reach every place of the
    tree: a law instance may stand at any place, and its formulas, made of `≡` only, join either
    part (`CraigStmt.law`) only where the place is reached.  Contexts focused below the root of
    their tree, in systems where the root is not reached, are not covered (plan §7.2k). -/
theorem Der.craig {k : Bool} {Γ : Ctx} {Δ₁ Θ₁ Δ₂ Θ₂ : List (HypAt σ Γ)}
    (d : Der σ k Γ (Δ₁ ++ Δ₂) (Θ₁ ++ Θ₂))
    (hr : ∀ x ∈ Δ₁ ++ Θ₁ ++ (Δ₂ ++ Θ₂), Γ.tree.Reach Γ.focus x.pos)
    (hall : ModalSys.HasLaw → ∀ q, Γ.tree.Has q → Γ.tree.Reach Γ.focus q) :
    ∃ χ : WFF σ Γ, Nonempty (Itp Γ Γ.focus Γ.here (Δ₁.map HypOn.toHyp) (Θ₁.map HypOn.toHyp)
      (Δ₂.map HypOn.toHyp) (Θ₂.map HypOn.toHyp) χ) :=
  let c := Der.craigD d (fun x hx => Classical.choice (Tree.ReachD.nonempty (hr x hx)))
    fun hi q hq => Classical.choice (Tree.ReachD.nonempty (hall hi q hq))
  ⟨c.1, ⟨c.2⟩⟩

/-- A derivation of `φ` from nothing, as a natural deduction proof (`Der.nd_iff`). -/
def Der.Raw.toProof {Γ : Ctx} {φ : WFF σ Γ} (d : Der σ true Γ [] [.here φ]) : Proof σ Γ [] φ :=
  Proof.Img.posTree rfl HypsIn.empty
    (d.toND (fun _ h => by cases h) (Proof.Img.in_one (Ctx.In.refl Γ)))

/-- ⭐⭐**Craig interpolation**, as an algorithm (`Proof.craig`): from a proof of `φ → ψ`, the
    interpolant and the proofs of `φ → χ` and `χ → ψ`, the chains to every place given when a
    strong law is on. -/
def Proof.craigD {Γ : Ctx} {φ ψ : WFF σ Γ} (p : Proof σ Γ [] (φ.imp ψ))
    (hall : ModalSys.HasLaw → ∀ q, Γ.tree.Has q → Γ.tree.ReachD Γ.focus q) :
    Σ' χ : WFF σ Γ, Proof σ Γ [] (φ.imp χ) ×' Proof σ Γ [] (χ.imp ψ) ×'
      (∀ r, χ.Occ r → φ.Occ r ∧ ψ.Occ r) := by
  have hx := Ctx.In.refl Γ
  have d : Der.Raw σ true Γ [] [⟨Γ, φ.imp ψ⟩] := Pf.toDerD p
  have d₁ := Der.Raw.wknD (Δ' := [⟨Γ, φ⟩]) (Θ' := [⟨Γ, φ.imp ψ⟩, ⟨Γ, ψ⟩]) d
    (fun _ h => by cases h)
    (fun _ h => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢; exact .inl h)
    (Proof.Img.in_one hx)
    ((Proof.Img.in_one hx).cons hx)
  have dI₁ := Der.Raw.axSameD (k := true) (C := Γ) (Δ := [⟨Γ, φ.imp ψ⟩, ⟨Γ, φ⟩])
    (Θ := [⟨Γ, φ⟩, ⟨Γ, ψ⟩]) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hx
  have dI₂ := Der.Raw.axSameD (k := true) (C := Γ) (Δ := [⟨Γ, ψ⟩, ⟨Γ, φ.imp ψ⟩, ⟨Γ, φ⟩])
    (Θ := [⟨Γ, ψ⟩]) List.mem_cons_self List.mem_cons_self hx
  have dc : Der.Raw σ true Γ ([⟨Γ, φ⟩] ++ []) ([] ++ [⟨Γ, ψ⟩]) :=
    .cut (Γ := Γ) rfl hx d₁ (.impL List.mem_cons_self dI₁ dI₂)
  obtain ⟨χ, I⟩ := Der.Raw.craigD dc (Proof.Img.in_one hx) (Proof.Img.in_one hx)
    (fun x hx => by
      have e : x.1 = Γ := by
        simp only [List.append_nil, List.nil_append, List.mem_append, List.mem_cons,
          List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> rfl
      rw [e]; exact Tree.ReachD.refl _ _) hall
  refine ⟨χ, Der.Raw.toProof (.impR List.mem_cons_self ?_),
    Der.Raw.toProof (.impR List.mem_cons_self ?_), fun r ho => ?_⟩
  · exact Der.Raw.wknD (Δ' := [⟨Γ, φ⟩]) (Θ' := [⟨Γ, χ⟩, ⟨Γ, φ.imp χ⟩]) I.right
      (List.Subset.refl _)
      (fun _ h => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢; exact .inl h)
      (Proof.Img.in_one hx) ((Proof.Img.in_one hx).cons hx)
  · exact Der.Raw.wknD (Δ' := [⟨Γ, χ⟩]) (Θ' := [⟨Γ, ψ⟩, ⟨Γ, χ.imp ψ⟩]) I.left
      (List.Subset.refl _)
      (fun _ h => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢; exact .inl h)
      (Proof.Img.in_one hx) ((Proof.Img.in_one hx).cons hx)
  · obtain ⟨⟨y, hy, hyo⟩, ⟨z, hz, hzo⟩⟩ := I.occ r ho
    simp only [List.append_nil, List.nil_append, List.mem_cons, List.mem_nil_iff,
      or_false] at hy hz
    subst hy
    subst hz
    exact ⟨hyo, hzo⟩

/-- ⭐⭐**Craig interpolation** (every system, strong laws included): if `φ → ψ` is provable at a
    context, so are `φ → χ` and `χ → ψ` for a formula `χ` at the context whose relation symbols
    occur in both `φ` and `ψ`.  With a strong law on (an injectivity or onto flag), the
    context's focus must reach every place of its tree (`Der.craig`). -/
theorem Proof.craig {Γ : Ctx} {φ ψ : WFF σ Γ} (p : Nonempty (Proof σ Γ [] (φ.imp ψ)))
    (hall : ModalSys.HasLaw → ∀ q, Γ.tree.Has q → Γ.tree.Reach Γ.focus q) :
    ∃ χ : WFF σ Γ, Nonempty (Proof σ Γ [] (φ.imp χ)) ∧ Nonempty (Proof σ Γ [] (χ.imp ψ)) ∧
      ∀ r, χ.Occ r → φ.Occ r ∧ ψ.Occ r :=
  let ⟨p⟩ := p
  let c := Proof.craigD p fun hi q hq => Classical.choice (Tree.ReachD.nonempty (hall hi q hq))
  ⟨c.1, ⟨c.2.1⟩, ⟨c.2.2.1⟩, c.2.2.2⟩

end V14
