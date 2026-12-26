import QML.QML_v14_Eta

/-!
# QML v14 — `≡`, the defined equality: the definition

`docs/v14-plan.md` §2.3; the laws are in `QML_v14_EqH`.  The definition comes before natural
deduction, whose injectivity rule (plan §7.2j) states `≡`.  Only `=` at base type is primitive;
`eqH T t s` (`t ≡ s`) is defined by recursion on the type, reading each term through its
introduction form (terms are η-long).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Terms in larger trees -/

/-- ⭐**A term in a larger tree**, the focus kept: moved along the identity. -/
def Term.wkTo {V W : Ctx} (hf : W.focus = V.focus) (hle : V.tree.Le W.tree) {T : Ty}
    (t : Term σ V T) : Term σ W T :=
  Ty.move_id T ▸
    Term.move (⟨hf, Tree.Moves.of_le hle⟩ : V.MovesT (fun p => p) W (fun r => r.name)) t

/-! ## Reading terms through their introductions -/

/-- `ν.B`'s object at the term's own branch. -/
def Term.nuBody {V : Ctx} : {B : Ty} → Term σ V (.nu B) → Term σ V.child (B.inst 0 V.c)
  | _, .nutm t => (Ty.inst_abst 0 V.c _).symm ▸ t

/-- The possible object a term of `◇A` is built on. -/
def Term.diaHeld {V : Ctx} : {A : Ty} → Term σ V (.dia A) → Addr
  | _, .diatm x _ _ _ => x

theorem Term.diaHeld_ty {V : Ctx} : ∀ {A : Ty} (t : Term σ V (.dia A)),
    ∃ X, V.Ty t.diaHeld (.dia X)
  | _, .diatm _ hx _ _ => hx

/-- `◇A`'s content term, at the term's own branch with the held object's content opened. -/
def Term.diaBodyTm {V : Ctx} : {A : Ty} → (t : Term σ V (.dia A)) →
    Term σ (V.diaBody t.diaHeld t.diaHeld_ty) (A.inst 0 V.c)
  | _, .diatm _ _ _ u => (Ty.inst_abst 0 V.c _).symm ▸ u

/-! ## `≡` -/

/-- The content of a second possible object, with a first one's opened, in `□`'s body. -/
theorem Ctx.wit_cont₂ (Γ : Ctx) {x x' : Addr} (hx : ∃ X, Γ.Ty x (.dia X))
    (hx' : ∃ X, Γ.Ty x' (.dia X)) :
    ∃ X, (WFF.diaXCtx Γ x hx).tree.Wit (Γ.cont x') X :=
  (Γ.wit_cont hx').imp fun _ => (Tree.le_openW (Γ.nu Γ.focus Γ.here).tree (Γ.cont x)).wit

/-- `◇`'s body for two possible objects: both contents opened at `□`'s branch. -/
abbrev Ctx.diaXXCtx (Γ : Ctx) (x x' : Addr) (hx : ∃ X, Γ.Ty x (.dia X))
    (hx' : ∃ X, Γ.Ty x' (.dia X)) : Ctx :=
  (WFF.diaXCtx Γ x hx).openW (Γ.cont x') (Γ.wit_cont₂ hx hx')

theorem Ctx.le_diaXX₁ (Γ : Ctx) {x x' : Addr} (hx : ∃ X, Γ.Ty x (.dia X))
    (hx' : ∃ X, Γ.Ty x' (.dia X)) :
    (Γ.diaBody x hx).tree.Le (Γ.diaXXCtx x x' hx hx').tree :=
  Tree.le_openW ((Γ.tree.add Γ.c).openW (Γ.cont x)) (Γ.cont x')

theorem Ctx.le_diaXX₂ (Γ : Ctx) {x x' : Addr} (hx : ∃ X, Γ.Ty x (.dia X))
    (hx' : ∃ X, Γ.Ty x' (.dia X)) :
    (Γ.diaBody x' hx').tree.Le (Γ.diaXXCtx x x' hx hx').tree :=
  (Tree.le_openW (Γ.tree.add Γ.c) (Γ.cont x)).openW (Γ.cont x')

/-- ⭐**`≡`**, defined by recursion on the type. -/
def WFF.eqH : (T : Ty) → {Γ : Ctx} → Term σ Γ T → Term σ Γ T → WFF σ Γ
  | .base, _, t, s => .eq t s
  | .unit, _, _, _ => .top
  | .prod A B, _, .pair t₁ t₂, .pair s₁ s₂ => .and (WFF.eqH A t₁ s₁) (WFF.eqH B t₂ s₂)
  | .nu B, Γ, t, s =>
      .nu Γ.focus Γ.here (WFF.eqH (B.inst 0 Γ.c) t.nuBody s.nuBody)
  | .at _ A, _, .atm p ha u, .atm _ _ v => .goto p ha (WFF.eqH A u v)
  | .dia A, Γ, t, s =>
      .box (.imp (.or (.opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty) .top)
          (.opn (Γ.cont s.diaHeld) (Γ.wit_cont s.diaHeld_ty) .top))
        (.opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty)
          (.opn (Γ.cont s.diaHeld) (Γ.wit_cont₂ t.diaHeld_ty s.diaHeld_ty)
            (WFF.eqH (A.inst 0 Γ.c)
              (Term.wkTo (V := Γ.diaBody _ t.diaHeld_ty)
                (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty)) rfl
                (Γ.le_diaXX₁ t.diaHeld_ty s.diaHeld_ty) t.diaBodyTm)
              (Term.wkTo (V := Γ.diaBody _ s.diaHeld_ty)
                (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty)) rfl
                (Γ.le_diaXX₂ t.diaHeld_ty s.diaHeld_ty) s.diaBodyTm)))))
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

/-- `≡` at `ν.B`, its body: the two values at the new branch, the focus staying. -/
abbrev WFF.eqHNu {Γ : Ctx} {B : Ty} (t s : Term σ Γ (.nu B)) :
    WFF σ (Γ.nu Γ.focus Γ.here) :=
  WFF.eqH (B.inst 0 Γ.c) t.nuBody s.nuBody

theorem WFF.eqH_nu {Γ : Ctx} {B : Ty} (t s : Term σ Γ (.nu B)) :
    WFF.eqH (.nu B) t s = .nu Γ.focus Γ.here (WFF.eqHNu t s) := by
  rw [WFF.eqH]

/-- `≡` at `◇A`, the consequent of its `□`-body: both contents present at the new branch, and
    `≡` there. -/
abbrev WFF.eqHDiaBoth {Γ : Ctx} {A : Ty} (t s : Term σ Γ (.dia A)) :
    WFF σ (WFF.boxCtx Γ) :=
  .opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty)
    (.opn (Γ.cont s.diaHeld) (Γ.wit_cont₂ t.diaHeld_ty s.diaHeld_ty)
      (WFF.eqH (A.inst 0 Γ.c)
        (Term.wkTo (V := Γ.diaBody _ t.diaHeld_ty)
          (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty)) rfl
          (Γ.le_diaXX₁ t.diaHeld_ty s.diaHeld_ty) t.diaBodyTm)
        (Term.wkTo (V := Γ.diaBody _ s.diaHeld_ty)
          (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty)) rfl
          (Γ.le_diaXX₂ t.diaHeld_ty s.diaHeld_ty) s.diaBodyTm)))

theorem WFF.eqH_dia_both {Γ : Ctx} {A : Ty} (t s : Term σ Γ (.dia A)) :
    WFF.eqH (.dia A) t s = WFF.box (.imp (.or (.opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty)
      .top) (.opn (Γ.cont s.diaHeld) (Γ.wit_cont s.diaHeld_ty) .top)) (WFF.eqHDiaBoth t s)) := by
  rw [WFF.eqH]

/-- `≡` at `◇A`, its `ν`-body: at the new branch, either content present only if both are, and
    then `≡`. -/
abbrev WFF.eqHDiaNu {Γ : Ctx} {A : Ty} (t s : Term σ Γ (.dia A)) :
    WFF σ (Γ.nu Γ.focus Γ.here) :=
  .goto _ (Γ.arrow_nu Γ.focus Γ.here) (.imp (.or (.opn (Γ.cont t.diaHeld)
    (Γ.wit_cont t.diaHeld_ty) .top) (.opn (Γ.cont s.diaHeld) (Γ.wit_cont s.diaHeld_ty) .top))
    (WFF.eqHDiaBoth t s))

theorem WFF.eqH_dia_nu {Γ : Ctx} {A : Ty} (t s : Term σ Γ (.dia A)) :
    WFF.eqH (.dia A) t s = .nu Γ.focus Γ.here (WFF.eqHDiaNu t s) :=
  WFF.eqH_dia_both t s

/-! ## The onto laws' formulas -/

theorem Ctx.le_bind (Γ : Ctx) (T : V14.Ty) (hT : Γ.WfTy T) : Γ.tree.Le (Γ.bind T hT).tree :=
  Tree.le_modify fun ℓ hℓ => Layer.le_bindF (Tree.slotsBelow_nextSlot _ _ ℓ hℓ) T

theorem Ctx.sd_bind (Γ : Ctx) (T : V14.Ty) (hT : Γ.WfTy T) : (Γ.bind T hT).sd = Γ.sd + 1 := by
  unfold Ctx.sd
  change (Γ.tree.modify _ Γ.focus).nextSlot = _
  rw [Tree.nextSlot_bind _ _ _ _ Γ.here]
  exact Nat.max_eq_left (Nat.le_succ _)

/-- The newest slot, typed. -/
theorem Ctx.ty_slot (Γ : Ctx) (T : V14.Ty) (hT : Γ.WfTy T) :
    (Γ.bind T hT).Ty (.root ⟨Γ.focus, .bnd Γ.sd⟩) T :=
  ⟨rfl, Tree.entry_bind_self Γ.here Γ.sd T⟩

/-- The two binders of an onto law: `∀n : T`, then `∃o : U`. -/
abbrev Ctx.bind₂ (Γ : Ctx) {T U : V14.Ty} (hT : Γ.WfTy T) (hU : Γ.WfTy U) : Ctx :=
  (Γ.bind T hT).bind U (hU.mono (Γ.le_bind T hT))

theorem Ctx.le_bind₂ (Γ : Ctx) {T U : V14.Ty} (hT : Γ.WfTy T) (hU : Γ.WfTy U) :
    Γ.tree.Le (Γ.bind₂ hT hU).tree :=
  (Γ.le_bind T hT).trans (Ctx.le_bind _ _ _)

/-- The outer slot `n`, in the inner body. -/
abbrev Ctx.slotN (Γ : Ctx) : Addr := .root ⟨Γ.focus, .bnd Γ.sd⟩

/-- The inner slot `o`, in the inner body. -/
abbrev Ctx.slotO (Γ : Ctx) {T : V14.Ty} (hT : Γ.WfTy T) : Addr :=
  .root ⟨Γ.focus, .bnd (Γ.bind T hT).sd⟩

theorem Ctx.ty_slotN (Γ : Ctx) {T U : V14.Ty} (hT : Γ.WfTy T) (hU : Γ.WfTy U) :
    (Γ.bind₂ hT hU).Ty Γ.slotN T :=
  ⟨rfl, (Ctx.le_bind _ _ _).ref (Γ.ty_slot T hT).2⟩

/-- ⭐**The box onto law** (step 5c), at an arrow `Γ.focus → t`: every object of `B`'s value
    type at `t` is some `ν`-object's value there, `∀n : B[t]. ∃o : ν.B. o.app t ≡ n`. -/
def WFF.ontoBox (Γ : Ctx) {B : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hT : Γ.WfTy (B.inst 0 t)) (hB : Γ.WfTy (.nu B)) : WFF σ Γ :=
  have hle := Γ.le_bind₂ hT hB
  .all _ hT (.ex _ _ (WFF.eqH (B.inst 0 t)
    (Term.eta _ (.step (Γ.slotO hT) (.app t))
      ⟨rfl, B, ((Γ.bind _ hT).ty_slot (.nu B) _).2, hle.sk.arrow ha, rfl⟩ (hT.mono hle))
    (Term.eta _ Γ.slotN (Γ.ty_slotN hT hB) (hT.mono hle))))

/-- The inner slot `o`'s content at `t`. -/
abbrev Ctx.contO (Γ : Ctx) {T : V14.Ty} (hT : Γ.WfTy T) (t : Pos) : Addr :=
  .step (Γ.slotO hT) (.dia t)

/-- `o`'s content at a successor `t` is a possible content in the inner body. -/
theorem Ctx.wit_contO (Γ : Ctx) {T A : V14.Ty} (hT : Γ.WfTy T) (hA : Γ.WfTy (.dia A))
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) :
    (Γ.bind₂ hT hA).tree.Wit (Γ.contO hT t) (A.inst 0 t) :=
  ⟨A, ((Γ.bind _ hT).ty_slot (.dia A) _).2, (Γ.le_bind₂ hT hA).sk.arrow ha, rfl⟩

/-- The dia onto law's body: at `t`, with `o`'s content there opened. -/
abbrev Ctx.ontoDiaCtx (Γ : Ctx) {T A : V14.Ty} (hT : Γ.WfTy T) (hA : Γ.WfTy (.dia A))
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) : Ctx :=
  ((Γ.bind₂ hT hA).goto t ((Γ.le_bind₂ hT hA).sk.arrow ha)).openW (Γ.contO hT t)
    ⟨_, Γ.wit_contO hT hA ha⟩

theorem Ctx.le_ontoDia (Γ : Ctx) {T A : V14.Ty} (hT : Γ.WfTy T) (hA : Γ.WfTy (.dia A))
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) : Γ.tree.Le (Γ.ontoDiaCtx hT hA ha).tree :=
  (Γ.le_bind₂ hT hA).trans (Tree.le_openW (Γ.bind₂ hT hA).tree (Γ.contO hT t))

/-- ⭐**The dia onto law** (step 5c), at an arrow `Γ.focus → t`: every object of `A`'s content
    type at `t` is some possible object's content there,
    `∀n : @t A[t]. ∃o : ◇A. goto t ◇⁰_{o.dia t} (o.dia t ≡ n.at t)`. -/
def WFF.ontoDia (Γ : Ctx) {A : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) (A.inst 0 t))) (hA : Γ.WfTy (.dia A)) :
    WFF σ Γ :=
  have hw := Γ.wit_contO hT hA ha
  have hX : (Γ.ontoDiaCtx hT hA ha).tree.WfTy t (A.inst 0 t) :=
    (Tree.WfTy.at_inv hT).2.mono (Γ.le_ontoDia hT hA ha)
  .all _ hT (.ex _ _ (.goto t _ (.opn _ ⟨_, hw⟩ (WFF.eqH (A.inst 0 t)
    (Term.eta _ (Γ.contO hT t) ⟨rfl, ((Tree.le_openW _ _).wit hw).ref hw.opened_openW⟩ hX)
    (Term.eta _ (.step Γ.slotN (.at t))
      ⟨rfl, (Tree.le_openW (Γ.bind₂ hT hA).tree (Γ.contO hT t)).ref (Γ.ty_slotN hT hA).2⟩
      hX)))))

/-- ⭐**The box injectivity law, as an axiom**, at an arrow `Γ.focus → t` (D's rows, plan §8
    item 3): `ν`-objects with one value at `t` are the same,
    `∀x y : ν.B. x.app t ≡ y.app t → x ≡ y`. -/
def WFF.injBox (Γ : Ctx) {B : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hT : Γ.WfTy (B.inst 0 t)) (hB : Γ.WfTy (.nu B)) : WFF σ Γ :=
  have hle := Γ.le_bind₂ hB hB
  .all _ hB (.all _ _ (.imp
    (WFF.eqH (B.inst 0 t)
      (Term.eta _ (.step (Γ.slotO hB) (.app t))
        ⟨rfl, B, ((Γ.bind _ hB).ty_slot (.nu B) _).2, hle.sk.arrow ha, rfl⟩ (hT.mono hle))
      (Term.eta _ (.step Γ.slotN (.app t))
        ⟨rfl, B, (Γ.ty_slotN hB hB).2, hle.sk.arrow ha, rfl⟩ (hT.mono hle)))
    (WFF.eqH (.nu B)
      (Term.eta _ (Γ.slotO hB) ((Γ.bind _ hB).ty_slot (.nu B) _) (hB.mono hle))
      (Term.eta _ Γ.slotN (Γ.ty_slotN hB hB) (hB.mono hle)))))

/-- The outer slot `n`'s content at a successor `t` is a possible content in the inner body. -/
theorem Ctx.wit_contN (Γ : Ctx) {A U : V14.Ty} (hA : Γ.WfTy (.dia A)) (hU : Γ.WfTy U)
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) :
    (Γ.bind₂ hA hU).tree.Wit (.step Γ.slotN (.dia t)) (A.inst 0 t) :=
  ⟨A, (Γ.ty_slotN hA hU).2, (Γ.le_bind₂ hA hU).sk.arrow ha, rfl⟩

/-- The dia injectivity law's premise context: at `t`, both contents opened. -/
abbrev Ctx.injDiaCtx (Γ : Ctx) {A : V14.Ty} (hA : Γ.WfTy (.dia A)) {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) : Ctx :=
  (Γ.ontoDiaCtx hA hA ha).openW (.step Γ.slotN (.dia t))
    ⟨_, (Tree.le_openW _ (Γ.contO hA t)).wit (Γ.wit_contN hA hA ha)⟩

theorem Ctx.le_injDia (Γ : Ctx) {A : V14.Ty} (hA : Γ.WfTy (.dia A)) {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) : Γ.tree.Le (Γ.injDiaCtx hA ha).tree :=
  (Γ.le_ontoDia hA hA ha).trans (Tree.le_openW _ (.step Γ.slotN (.dia t)))

/-- ⭐**The dia injectivity law, as an axiom**, at an arrow `Γ.focus → t` (D's rows, plan §8
    item 3): possible objects both present at `t` with one content there are the same,
    `∀o o' : ◇A. goto t ◇⁰_{o.dia t} ◇⁰_{o'.dia t} (o.dia t ≡ o'.dia t) → o ≡ o'`. -/
def WFF.injDia (Γ : Ctx) {A : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) (A.inst 0 t))) (hA : Γ.WfTy (.dia A)) :
    WFF σ Γ :=
  have hle := Γ.le_bind₂ hA hA
  have hw := Γ.wit_contO hA hA ha
  have hwN := (Tree.le_openW _ (Γ.contO hA t)).wit (Γ.wit_contN hA hA ha)
  have hX : (Γ.injDiaCtx hA ha).tree.WfTy t (A.inst 0 t) :=
    (Tree.WfTy.at_inv hT).2.mono (Γ.le_injDia hA ha)
  .all _ hA (.all _ (hA.mono (Γ.le_bind _ hA)) (.imp
    (.goto t (hle.sk.arrow ha) (.opn (Γ.contO hA t) ⟨_, hw⟩
      (.opn (.step Γ.slotN (.dia t)) ⟨_, hwN⟩ (WFF.eqH (A.inst 0 t)
      (Term.eta _ (Γ.contO hA t)
        ⟨rfl, (Tree.le_openW _ (.step Γ.slotN (.dia t))).ref
          (((Tree.le_openW _ (Γ.contO hA t)).wit hw).ref hw.opened_openW)⟩ hX)
      (Term.eta _ (.step Γ.slotN (.dia t))
        ⟨rfl, ((Tree.le_openW _ (.step Γ.slotN (.dia t))).wit hwN).ref
          hwN.opened_openW⟩ hX)))))
    (WFF.eqH (.dia A)
      (Term.eta _ (Γ.slotO hA) ((Γ.bind _ hA).ty_slot (.dia A) _) (hA.mono hle))
      (Term.eta _ Γ.slotN (Γ.ty_slotN hA hA) (hA.mono hle)))))

/-- `◇𝟙` is well formed anywhere. -/
theorem Ctx.wfTy_diaUnit (Γ : Ctx) : Γ.WfTy (.dia .unit) := .dia fun _ _ => .unit

/-- ⭐**Strong D** (step 5c): some possible object has a nonempty extent, `∃o : ◇𝟙. ◇_o ⊤`.  No
    longer an axiom: D's dia onto row at `𝟙`, derived (`Proof.dStrong`, `QML_v14_StrongD`). -/
def WFF.dStrong (Γ : Ctx) : WFF σ Γ :=
  .ex (.dia .unit) Γ.wfTy_diaUnit
    (.diaX (.root ⟨Γ.focus, .bnd Γ.sd⟩) ⟨.unit, Γ.ty_slot _ Γ.wfTy_diaUnit⟩ .top)

/-! ## Gluing, pairing and extension (plan §7.2u) -/

/-- ⭐**`c` extends `t`** (`t ⊑ c`, plan §7.2u): wherever `t` is present, so is `s`, with the
    same content, `□(◇⁰_t ⊤ → ◇⁰_t ◇⁰_s (t° ≡ s°))`: `≡`'s body at `◇A` with one presence
    giving the other. -/
def WFF.leDia {Γ : Ctx} {A : Ty} (t s : Term σ Γ (.dia A)) : WFF σ Γ :=
  .box (.imp (.opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty) .top) (WFF.eqHDiaBoth t s))

/-- The third binder of the gluing and pairing laws, `∃c`. -/
abbrev Ctx.bind₃ (Γ : Ctx) {T U X : V14.Ty} (hT : Γ.WfTy T) (hU : Γ.WfTy U) (hX : Γ.WfTy X) :
    Ctx :=
  (Γ.bind₂ hT hU).bind X (hX.mono (Γ.le_bind₂ hT hU))

theorem Ctx.le_bind₃ (Γ : Ctx) {T U X : V14.Ty} (hT : Γ.WfTy T) (hU : Γ.WfTy U)
    (hX : Γ.WfTy X) : Γ.tree.Le (Γ.bind₃ hT hU hX).tree :=
  (Γ.le_bind₂ hT hU).trans (Ctx.le_bind _ _ _)

/-- The third slot `c`, in the third binder's body. -/
abbrev Ctx.slotC (Γ : Ctx) {T U : V14.Ty} (hT : Γ.WfTy T) (hU : Γ.WfTy U) : Addr :=
  .root ⟨Γ.focus, .bnd (Γ.bind₂ hT hU).sd⟩

/-- `n`, `o` and `c` in the third binder's body. -/
theorem Ctx.ty₃N (Γ : Ctx) {T U X : V14.Ty} (hT : Γ.WfTy T) (hU : Γ.WfTy U) (hX : Γ.WfTy X) :
    (Γ.bind₃ hT hU hX).Ty Γ.slotN T :=
  ⟨rfl, (Ctx.le_bind _ _ _).ref (Γ.ty_slotN hT hU).2⟩

theorem Ctx.ty₃O (Γ : Ctx) {T U X : V14.Ty} (hT : Γ.WfTy T) (hU : Γ.WfTy U) (hX : Γ.WfTy X) :
    (Γ.bind₃ hT hU hX).Ty (Γ.slotO hT) U :=
  ⟨rfl, (Ctx.le_bind _ _ _).ref ((Γ.bind _ hT).ty_slot U _).2⟩

theorem Ctx.ty₃C (Γ : Ctx) {T U X : V14.Ty} (hT : Γ.WfTy T) (hU : Γ.WfTy U) (hX : Γ.WfTy X) :
    (Γ.bind₃ hT hU hX).Ty (Γ.slotC hT hU) X :=
  (Γ.bind₂ hT hU).ty_slot X _

/-- ⭐**The dia gluing law** (plan §7.2u), at an arrow `Γ.focus → t`: possible objects both
    present at `t` with one content there have a common extension,
    `∀n o : ◇A. goto t ◇⁰_{o.dia t} ◇⁰_{n.dia t} (o.dia t ≡ n.dia t) → ∃c : ◇A. o ⊑ c ∧ n ⊑ c`:
    `injDia`'s premise, `∃c` for `o ≡ n`. -/
def WFF.glueDia (Γ : Ctx) {A : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) (A.inst 0 t))) (hA : Γ.WfTy (.dia A)) :
    WFF σ Γ :=
  have hle := Γ.le_bind₂ hA hA
  have hw := Γ.wit_contO hA hA ha
  have hwN := (Tree.le_openW _ (Γ.contO hA t)).wit (Γ.wit_contN hA hA ha)
  have hX : (Γ.injDiaCtx hA ha).tree.WfTy t (A.inst 0 t) :=
    (Tree.WfTy.at_inv hT).2.mono (Γ.le_injDia hA ha)
  have h₃ : (Γ.bind₃ hA hA hA).WfTy (.dia A) := hA.mono (Γ.le_bind₃ hA hA hA)
  .all _ hA (.all _ (hA.mono (Γ.le_bind _ hA)) (.imp
    (.goto t (hle.sk.arrow ha) (.opn (Γ.contO hA t) ⟨_, hw⟩
      (.opn (.step Γ.slotN (.dia t)) ⟨_, hwN⟩ (WFF.eqH (A.inst 0 t)
      (Term.eta _ (Γ.contO hA t)
        ⟨rfl, (Tree.le_openW _ (.step Γ.slotN (.dia t))).ref
          (((Tree.le_openW _ (Γ.contO hA t)).wit hw).ref hw.opened_openW)⟩ hX)
      (Term.eta _ (.step Γ.slotN (.dia t))
        ⟨rfl, ((Tree.le_openW _ (.step Γ.slotN (.dia t))).wit hwN).ref
          hwN.opened_openW⟩ hX)))))
    (.ex _ (hA.mono hle) (.and
      (WFF.leDia (Term.eta _ (Γ.slotO hA) (Γ.ty₃O hA hA hA) h₃)
        (Term.eta _ (Γ.slotC hA hA) (Γ.ty₃C hA hA hA) h₃))
      (WFF.leDia (Term.eta _ Γ.slotN (Γ.ty₃N hA hA hA) h₃)
        (Term.eta _ (Γ.slotC hA hA) (Γ.ty₃C hA hA hA) h₃))))))

/-! ### Pairing -/

/-- A product term's first component: terms are η-long, so a product's terms are pairs. -/
def Term.fst {V : Ctx} {A B : Ty} : Term σ V (.prod A B) → Term σ V A
  | .pair a _ => a

/-- A product term's second component. -/
def Term.snd {V : Ctx} {A B : Ty} : Term σ V (.prod A B) → Term σ V B
  | .pair _ b => b

/-- A possible pair's content type, componentwise well formed at the new branch. -/
theorem Term.wfTy_diaProd {V : Ctx} {A B : Ty} (t : Term σ V (.dia (.prod A B))) :
    V.child.tree.WfTy V.c (A.inst 0 V.c) ∧ V.child.tree.WfTy V.c (B.inst 0 V.c) :=
  ((Term.wfTy t).dia_inv V.bd (V.good.freshB (Nat.le_refl _))).prod_inv

/-- ⭐**A possible pair's first projection** (plan §7.2u): built on the pair's held object, its
    content the first component, so its extent is the pair's (D18: no new extent). -/
def Term.diaFst {V : Ctx} {A B : Ty} (t : Term σ V (.dia (.prod A B))) : Term σ V (.dia A) :=
  have e : (A.inst 0 V.c).abst 0 V.c = A :=
    Ty.abst_inst (V.not_has_bd V.focus) 0 A (show (Ty.prod A B).Supp _ _ 1 from Term.suppTy t).1
  (congrArg Ty.dia e) ▸ Term.diatm t.diaHeld t.diaHeld_ty (Term.wfTy_diaProd t).1
    (Term.fst t.diaBodyTm)

/-- ⭐**A possible pair's second projection**, as `Term.diaFst`. -/
def Term.diaSnd {V : Ctx} {A B : Ty} (t : Term σ V (.dia (.prod A B))) : Term σ V (.dia B) :=
  have e : (B.inst 0 V.c).abst 0 V.c = B :=
    Ty.abst_inst (V.not_has_bd V.focus) 0 B (show (Ty.prod A B).Supp _ _ 1 from Term.suppTy t).2
  (congrArg Ty.dia e) ▸ Term.diatm t.diaHeld t.diaHeld_ty (Term.wfTy_diaProd t).2
    (Term.snd t.diaBodyTm)

/-- `t` present at `□`'s new branch, `◇⁰_t ⊤`. -/
abbrev WFF.presDia {Γ : Ctx} {A : Ty} (t : Term σ Γ (.dia A)) : WFF σ (WFF.boxCtx Γ) :=
  .opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty) .top

/-- `t` present at every successor, `□ ◇⁰_t ⊤`. -/
def WFF.boxPres {Γ : Ctx} {A : Ty} (t : Term σ Γ (.dia A)) : WFF σ Γ := .box (WFF.presDia t)

/-- ⭐**`c` is present wherever `t` and `s` are**, `□(◇⁰_t ⊤ ∧ ◇⁰_s ⊤ → ◇⁰_c ⊤)`. -/
def WFF.meetDia {Γ : Ctx} {A B C : Ty} (t : Term σ Γ (.dia A)) (s : Term σ Γ (.dia B))
    (c : Term σ Γ (.dia C)) : WFF σ Γ :=
  .box (.imp (.and (WFF.presDia t) (WFF.presDia s)) (WFF.presDia c))

/-- Possible pairs of well-formed possible objects are well formed. -/
theorem Ctx.wfTy_diaProd (Γ : Ctx) {A B : V14.Ty} (hA : Γ.WfTy (.dia A)) (hB : Γ.WfTy (.dia B)) :
    Γ.WfTy (.dia (.prod A B)) :=
  .dia fun b hb => .prod (hA.dia_inv b hb) (hB.dia_inv b hb)

/-- ⭐**Binary pairing** (plan §7.2u), at an arrow `Γ.focus → t`: possible objects both present
    at `t` have a possible pair present exactly where both are, its projections restrictions of
    them, `∀o : ◇A ∀o' : ◇B. goto t ◇⁰_{o.dia t} ◇⁰_{o'.dia t} ⊤ →
    ∃c : ◇(A × B). □(◇⁰_o ⊤ ∧ ◇⁰_{o'} ⊤ → ◇⁰_c ⊤) ∧ c.1 ⊑ o ∧ c.2 ⊑ o'`. -/
def WFF.pairBin (Γ : Ctx) {A B : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hA : Γ.WfTy (.dia A)) (hB : Γ.WfTy (.dia B)) : WFF σ Γ :=
  have hle := Γ.le_bind₂ hA hB
  have hw := Γ.wit_contO hA hB ha
  have hwN := (Tree.le_openW _ (Γ.contO hA t)).wit (Γ.wit_contN hA hB ha)
  have hC := Γ.wfTy_diaProd hA hB
  have hle₃ := Γ.le_bind₃ hA hB hC
  .all _ hA (.all _ (hB.mono (Γ.le_bind _ hA)) (.imp
    (.goto t (hle.sk.arrow ha) (.opn (Γ.contO hA t) ⟨_, hw⟩
      (.opn (.step Γ.slotN (.dia t)) ⟨_, hwN⟩ .top)))
    (.ex _ (hC.mono hle) (.and
      (WFF.meetDia (Term.eta _ Γ.slotN (Γ.ty₃N hA hB hC) (hA.mono hle₃))
        (Term.eta _ (Γ.slotO hA) (Γ.ty₃O hA hB hC) (hB.mono hle₃))
        (Term.eta _ (Γ.slotC hA hB) (Γ.ty₃C hA hB hC) (hC.mono hle₃)))
      (.and
        (WFF.leDia (Term.diaFst (Term.eta _ (Γ.slotC hA hB) (Γ.ty₃C hA hB hC) (hC.mono hle₃)))
          (Term.eta _ Γ.slotN (Γ.ty₃N hA hB hC) (hA.mono hle₃)))
        (WFF.leDia (Term.diaSnd (Term.eta _ (Γ.slotC hA hB) (Γ.ty₃C hA hB hC) (hC.mono hle₃)))
          (Term.eta _ (Γ.slotO hA) (Γ.ty₃O hA hB hC) (hB.mono hle₃))))))))

/-- ⭐**Nullary pairing** (plan §7.2u): a possible object present at every successor, the meet of
    no extents, `∃e : ◇𝟙. □ ◇⁰_e ⊤`. -/
def WFF.pairNull (Γ : Ctx) : WFF σ Γ :=
  .ex (.dia .unit) Γ.wfTy_diaUnit (WFF.boxPres (Term.eta _ (.root ⟨Γ.focus, .bnd Γ.sd⟩)
    (Γ.ty_slot _ Γ.wfTy_diaUnit) (Γ.wfTy_diaUnit.mono (Γ.le_bind _ _))))

/-- ⭐**The dia pairing law** (plan §7.2u), at an arrow `Γ.focus → t`: binary and nullary
    pairing. -/
def WFF.pairDia (Γ : Ctx) {A B : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hA : Γ.WfTy (.dia A)) (hB : Γ.WfTy (.dia B)) : WFF σ Γ :=
  .and (WFF.pairBin Γ ha hA hB) (WFF.pairNull Γ)

/-! ### Extension -/

/-- `□A` as the lift rows and extension read it: `ν.@▢0 A`, each value held where it is
    formed. -/
abbrev Ty.boxT (A : Ty) : Ty := .nu (.at (.bnd 0) A)

/-- `◇A` well formed, so is `□A`: the content type at a new branch is the value type there. -/
theorem Ctx.wfTy_boxT (Γ : Ctx) {A : V14.Ty} (hA : Γ.WfTy (.dia A)) : Γ.WfTy A.boxT :=
  .nu fun b hb =>
    have hn : ¬ Γ.tree.Has (b :: Γ.focus) := fun h => hb _ h List.mem_cons_self
    .at (.up ((Tree.le_add hn).sk.has _ Γ.here) ⟨Layer.new, if_pos rfl⟩) (hA.dia_inv b hb)

/-- Extension's two binders, `∀p : ◇A` then `∃n : □A`. -/
abbrev Ctx.extCtx (Γ : Ctx) {A : V14.Ty} (hA : Γ.WfTy (.dia A)) : Ctx :=
  Γ.bind₂ hA (Γ.wfTy_boxT hA)

/-- `p` is a possible object in extension's body. -/
theorem Ctx.ext_slotN (Γ : Ctx) {A : V14.Ty} (hA : Γ.WfTy (.dia A)) :
    ∃ X, (Γ.extCtx hA).Ty Γ.slotN (.dia X) :=
  ⟨A, Γ.ty_slotN hA (Γ.wfTy_boxT hA)⟩

/-- `p`'s content at `□`'s branch is a possible content there. -/
theorem Ctx.wit_extP (Γ : Ctx) {A : V14.Ty} (hA : Γ.WfTy (.dia A)) :
    (WFF.boxCtx (Γ.extCtx hA)).tree.Wit ((Γ.extCtx hA).cont Γ.slotN)
      (A.inst 0 ((Γ.extCtx hA).newAt Γ.focus)) :=
  (Γ.extCtx hA).wit_addChild _ (Γ.extCtx hA).here (Γ.ty_slotN hA (Γ.wfTy_boxT hA)).2
    (Γ.ty_slotN hA (Γ.wfTy_boxT hA)).1

/-- Extension's inner body: `□`'s branch, with `p`'s content there opened. -/
abbrev Ctx.extBody (Γ : Ctx) {A : V14.Ty} (hA : Γ.WfTy (.dia A)) : Ctx :=
  WFF.diaXCtx (Γ.extCtx hA) Γ.slotN (Γ.ext_slotN hA)

/-- `n`'s value at `□`'s branch, `(n.app ▢0).at ▢0`. -/
abbrev Ctx.extVal (Γ : Ctx) {A : V14.Ty} (hA : Γ.WfTy (.dia A)) : Addr :=
  .step (.step (Γ.slotO hA) (.app ((Γ.extCtx hA).newAt Γ.focus)))
    (.at ((Γ.extCtx hA).newAt Γ.focus))

theorem Ctx.ty_extP (Γ : Ctx) {A : V14.Ty} (hA : Γ.WfTy (.dia A)) :
    (Γ.extBody hA).Ty ((Γ.extCtx hA).cont Γ.slotN) (A.inst 0 ((Γ.extCtx hA).newAt Γ.focus)) :=
  ⟨rfl, ((Tree.le_openW _ _).wit (Γ.wit_extP hA)).ref (Γ.wit_extP hA).opened_openW⟩

theorem Ctx.ty_extVal (Γ : Ctx) {A : V14.Ty} (hA : Γ.WfTy (.dia A)) :
    (Γ.extBody hA).Ty (Γ.extVal hA) (A.inst 0 ((Γ.extCtx hA).newAt Γ.focus)) :=
  ⟨rfl, (Tree.le_openW _ _).ref ⟨_, (Tree.le_add ((Γ.extCtx hA).not_has_bd _)).ref
    ((Γ.bind _ hA).ty_slot A.boxT _).2, (Γ.extCtx hA).arrow_nu _ (Γ.extCtx hA).here, rfl⟩⟩

theorem Ctx.wfTy_extBody (Γ : Ctx) {A : V14.Ty} (hA : Γ.WfTy (.dia A)) :
    (Γ.extBody hA).WfTy (A.inst 0 ((Γ.extCtx hA).newAt Γ.focus)) :=
  ((hA.mono (Γ.le_bind₂ hA (Γ.wfTy_boxT hA))).dia_inv _
    ((Γ.extCtx hA).good.freshB (Nat.le_refl _))).mono (Tree.le_openW _ _)

/-- ⭐**`n` extends `p`**: wherever `p` is present its content is `n`'s value,
    `□(◇⁰_p ⊤ → ◇⁰_p (p° ≡ (n.app ▢0).at ▢0))`. -/
def WFF.extLe (Γ : Ctx) {A : Ty} (hA : Γ.WfTy (.dia A)) : WFF σ (Γ.extCtx hA) :=
  WFF.box (.imp (.opn ((Γ.extCtx hA).cont Γ.slotN) ((Γ.extCtx hA).wit_cont (Γ.ext_slotN hA)) .top)
    (.opn ((Γ.extCtx hA).cont Γ.slotN) ((Γ.extCtx hA).wit_cont (Γ.ext_slotN hA))
      (WFF.eqH _ (Term.eta _ _ (Γ.ty_extP hA) (Γ.wfTy_extBody hA))
        (Term.eta _ _ (Γ.ty_extVal hA) (Γ.wfTy_extBody hA)))))

/-- ⭐**The dia extension law** (plan §7.2u), at an arrow `Γ.focus → t`: a possible object
    present at `t` is a necessary object restricted to its extent,
    `∀p : ◇A. goto t ◇⁰_{p.dia t} ⊤ → ∃n : □A. □(◇⁰_p ⊤ → ◇⁰_p (p° ≡ n's value))`. -/
def WFF.extDia (Γ : Ctx) {A : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hA : Γ.WfTy (.dia A)) : WFF σ Γ :=
  have hle₁ := Γ.le_bind _ hA
  have hw : ((Γ.bind _ hA).goto t (hle₁.sk.arrow ha)).tree.Wit (.step Γ.slotN (.dia t))
      (A.inst 0 t) :=
    ⟨A, (Γ.ty_slot (.dia A) hA).2, hle₁.sk.arrow ha, rfl⟩
  .all _ hA (.imp
    (.goto t (hle₁.sk.arrow ha) (.opn (.step Γ.slotN (.dia t)) ⟨_, hw⟩ .top))
    (.ex _ ((Γ.wfTy_boxT hA).mono hle₁) (WFF.extLe Γ hA)))

end V14
