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

/-! ## A term's own branch, thawed -/

/-- ⭐**A frozen new layer is included in a thawed one.** -/
theorem Tree.le_add_thaw (L : Tree) (c : Pos) : (L.add c true).Le (L.add c false) :=
  fun q ℓ hq => by
    rw [Tree.at_add] at hq ⊢
    split_ifs at hq ⊢ with e
    · cases hq
      exact ⟨_, rfl, ⟨List.prefix_refl _, fun _ _ h => h, fun _ h => h, fun h => by cases h⟩⟩
    · exact ⟨ℓ, hq, .refl ℓ⟩

/-- ⭐**A term in a larger tree**, the focus kept: moved along the identity. -/
def Term.wkTo {V W : View} (hf : W.focus = V.focus) (hle : V.tree.Le W.tree) {T : Ty}
    (t : Term σ V T) : Term σ W T :=
  Ty.move_id T ▸ Term.move (⟨hf, Tree.Moves.of_le hle⟩ : V.Moves (fun p => p) W (fun r => r.name)) t

/-! ## Reading terms through their introductions -/

/-- `ν.B`'s object at the term's own branch. -/
def Term.nuBody {V : View} : {B : Ty} → Term σ V (.nu B) → Term σ V.child (B.inst 0 V.c)
  | _, .nutm t => (Ty.inst_abst 0 V.c _).symm ▸ t

/-- The possible object a term of `◇A` is built on. -/
def Term.diaHeld {V : View} : {A : Ty} → Term σ V (.dia A) → Addr
  | _, .diatm x _ _ _ => x

theorem Term.diaHeld_ty {V : View} : ∀ {A : Ty} (t : Term σ V (.dia A)),
    ∃ X, V.Ty t.diaHeld (.dia X)
  | _, .diatm _ hx _ _ => hx

/-- `◇A`'s content term, at the term's own branch with the held object's content opened. -/
def Term.diaBodyTm {V : View} : {A : Ty} → (t : Term σ V (.dia A)) →
    Term σ (V.diaBody t.diaHeld t.diaHeld_ty) (A.inst 0 V.c)
  | _, .diatm _ _ _ u => (Ty.inst_abst 0 V.c _).symm ▸ u

/-! ## `≡` -/

/-- The content of a second possible object, with a first one's opened, in `□`'s body. -/
theorem Ctx.wit_cont₂ (Γ : Ctx) {x x' : Addr} (hx : ∃ X, Γ.toView.Ty x (.dia X))
    (hx' : ∃ X, Γ.toView.Ty x' (.dia X)) :
    ∃ X, (WFF.diaXCtx Γ x hx).tree.Wit (Γ.cont x') X :=
  (Γ.wit_cont hx').imp fun _ => (Tree.le_openW (Γ.nu Γ.focus Γ.here).tree (Γ.cont x)).wit

/-- `◇`'s body for two possible objects: both contents opened at `□`'s branch. -/
abbrev Ctx.diaXXCtx (Γ : Ctx) (x x' : Addr) (hx : ∃ X, Γ.toView.Ty x (.dia X))
    (hx' : ∃ X, Γ.toView.Ty x' (.dia X)) : Ctx :=
  (WFF.diaXCtx Γ x hx).openW (Γ.cont x') (Γ.wit_cont₂ hx hx')

theorem Ctx.le_diaXX₁ (Γ : Ctx) {x x' : Addr} (hx : ∃ X, Γ.toView.Ty x (.dia X))
    (hx' : ∃ X, Γ.toView.Ty x' (.dia X)) :
    (Γ.toView.diaBody x hx).tree.Le (Γ.diaXXCtx x x' hx hx').tree :=
  ((Tree.le_add_thaw Γ.tree Γ.toView.c).openW (Γ.cont x)).trans
    (Tree.le_openW ((Γ.tree.add Γ.toView.c false).openW (Γ.cont x)) (Γ.cont x'))

theorem Ctx.le_diaXX₂ (Γ : Ctx) {x x' : Addr} (hx : ∃ X, Γ.toView.Ty x (.dia X))
    (hx' : ∃ X, Γ.toView.Ty x' (.dia X)) :
    (Γ.toView.diaBody x' hx').tree.Le (Γ.diaXXCtx x x' hx hx').tree :=
  ((Tree.le_add_thaw Γ.tree Γ.toView.c).openW (Γ.cont x')).trans
    ((Tree.le_openW (Γ.tree.add Γ.toView.c false) (Γ.cont x)).openW (Γ.cont x'))

/-- ⭐**`≡`**, defined by recursion on the type. -/
def WFF.eqH : (T : Ty) → {Γ : Ctx} → Term σ Γ.toView T → Term σ Γ.toView T → WFF σ Γ
  | .base, _, t, s => .eq t s
  | .unit, _, _, _ => .top
  | .prod A B, _, .pair t₁ t₂, .pair s₁ s₂ => .and (WFF.eqH A t₁ s₁) (WFF.eqH B t₂ s₂)
  | .nu B, Γ, t, s =>
      .nu Γ.focus Γ.here (WFF.eqH (B.inst 0 Γ.toView.c)
        (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
          (Tree.le_add_thaw _ _) t.nuBody)
        (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
          (Tree.le_add_thaw _ _) s.nuBody))
  | .at _ A, _, .atm p ha u, .atm _ _ v => .goto p ha (WFF.eqH A u v)
  | .dia A, Γ, t, s =>
      .box (.imp (.or (.opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty) .top)
          (.opn (Γ.cont s.diaHeld) (Γ.wit_cont s.diaHeld_ty) .top))
        (.opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty)
          (.opn (Γ.cont s.diaHeld) (Γ.wit_cont₂ t.diaHeld_ty s.diaHeld_ty)
            (WFF.eqH (A.inst 0 Γ.toView.c)
              (Term.wkTo (V := Γ.toView.diaBody _ t.diaHeld_ty)
                (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty).toView) rfl
                (Γ.le_diaXX₁ t.diaHeld_ty s.diaHeld_ty) t.diaBodyTm)
              (Term.wkTo (V := Γ.toView.diaBody _ s.diaHeld_ty)
                (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty).toView) rfl
                (Γ.le_diaXX₂ t.diaHeld_ty s.diaHeld_ty) s.diaBodyTm)))))
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

/-- `≡` at `ν.B`, its body: the two values at the new branch, the focus staying. -/
abbrev WFF.eqHNu {Γ : Ctx} {B : Ty} (t s : Term σ Γ.toView (.nu B)) :
    WFF σ (Γ.nu Γ.focus Γ.here) :=
  WFF.eqH (B.inst 0 Γ.toView.c)
    (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
      (Tree.le_add_thaw _ _) t.nuBody)
    (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
      (Tree.le_add_thaw _ _) s.nuBody)

theorem WFF.eqH_nu {Γ : Ctx} {B : Ty} (t s : Term σ Γ.toView (.nu B)) :
    WFF.eqH (.nu B) t s = .nu Γ.focus Γ.here (WFF.eqHNu t s) := by
  rw [WFF.eqH]

/-- `≡` at `◇A`, the consequent of its `□`-body: both contents present at the new branch, and
    `≡` there. -/
abbrev WFF.eqHDiaBoth {Γ : Ctx} {A : Ty} (t s : Term σ Γ.toView (.dia A)) :
    WFF σ (WFF.boxCtx Γ) :=
  .opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty)
    (.opn (Γ.cont s.diaHeld) (Γ.wit_cont₂ t.diaHeld_ty s.diaHeld_ty)
      (WFF.eqH (A.inst 0 Γ.toView.c)
        (Term.wkTo (V := Γ.toView.diaBody _ t.diaHeld_ty)
          (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty).toView) rfl
          (Γ.le_diaXX₁ t.diaHeld_ty s.diaHeld_ty) t.diaBodyTm)
        (Term.wkTo (V := Γ.toView.diaBody _ s.diaHeld_ty)
          (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty).toView) rfl
          (Γ.le_diaXX₂ t.diaHeld_ty s.diaHeld_ty) s.diaBodyTm)))

theorem WFF.eqH_dia_both {Γ : Ctx} {A : Ty} (t s : Term σ Γ.toView (.dia A)) :
    WFF.eqH (.dia A) t s = WFF.box (.imp (.or (.opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty)
      .top) (.opn (Γ.cont s.diaHeld) (Γ.wit_cont s.diaHeld_ty) .top)) (WFF.eqHDiaBoth t s)) := by
  rw [WFF.eqH]

/-- `≡` at `◇A`, its `ν`-body: at the new branch, either content present only if both are, and
    then `≡`. -/
abbrev WFF.eqHDiaNu {Γ : Ctx} {A : Ty} (t s : Term σ Γ.toView (.dia A)) :
    WFF σ (Γ.nu Γ.focus Γ.here) :=
  .goto _ (Γ.arrow_nu Γ.focus Γ.here) (.imp (.or (.opn (Γ.cont t.diaHeld)
    (Γ.wit_cont t.diaHeld_ty) .top) (.opn (Γ.cont s.diaHeld) (Γ.wit_cont s.diaHeld_ty) .top))
    (WFF.eqHDiaBoth t s))

theorem WFF.eqH_dia_nu {Γ : Ctx} {A : Ty} (t s : Term σ Γ.toView (.dia A)) :
    WFF.eqH (.dia A) t s = .nu Γ.focus Γ.here (WFF.eqHDiaNu t s) :=
  WFF.eqH_dia_both t s

/-! ## The onto laws' formulas -/

theorem Ctx.le_bind (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) : Γ.tree.Le (Γ.bind T hT).tree :=
  Tree.le_modify fun ℓ hℓ => Layer.le_bindF (Tree.slotsBelow_nextSlot _ _ ℓ hℓ) T

theorem Ctx.sd_bind (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) : (Γ.bind T hT).sd = Γ.sd + 1 := by
  unfold Ctx.sd
  change (Γ.tree.modify _ Γ.focus).nextSlot = _
  rw [Tree.nextSlot_bind _ _ _ _ Γ.here]
  exact Nat.max_eq_left (Nat.le_succ _)

/-- The newest slot, typed. -/
theorem Ctx.ty_slot (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) :
    (Γ.bind T hT).toView.Ty (.root ⟨Γ.focus, .bnd Γ.sd⟩) T :=
  ⟨rfl, Tree.entry_bind_self Γ.here Γ.sd T⟩

/-- The two binders of an onto law: `∀n : T`, then `∃o : U`. -/
abbrev Ctx.bind₂ (Γ : Ctx) {T U : Ty} (hT : Γ.toView.WfTy T) (hU : Γ.toView.WfTy U) : Ctx :=
  (Γ.bind T hT).bind U (hU.mono (Γ.le_bind T hT))

theorem Ctx.le_bind₂ (Γ : Ctx) {T U : Ty} (hT : Γ.toView.WfTy T) (hU : Γ.toView.WfTy U) :
    Γ.tree.Le (Γ.bind₂ hT hU).tree :=
  (Γ.le_bind T hT).trans (Ctx.le_bind _ _ _)

/-- The outer slot `n`, in the inner body. -/
abbrev Ctx.slotN (Γ : Ctx) : Addr := .root ⟨Γ.focus, .bnd Γ.sd⟩

/-- The inner slot `o`, in the inner body. -/
abbrev Ctx.slotO (Γ : Ctx) {T : Ty} (hT : Γ.toView.WfTy T) : Addr :=
  .root ⟨Γ.focus, .bnd (Γ.bind T hT).sd⟩

theorem Ctx.ty_slotN (Γ : Ctx) {T U : Ty} (hT : Γ.toView.WfTy T) (hU : Γ.toView.WfTy U) :
    (Γ.bind₂ hT hU).toView.Ty Γ.slotN T :=
  ⟨rfl, (Ctx.le_bind _ _ _).ref (Γ.ty_slot T hT).2⟩

/-- ⭐**The box onto law** (step 5c), at an arrow `Γ.focus → t`: every object of `B`'s value
    type at `t` is some `ν`-object's value there, `∀n : B[t]. ∃o : ν.B. o.app t ≡ n`. -/
def WFF.ontoBox (Γ : Ctx) {B : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hT : Γ.toView.WfTy (B.inst 0 t)) (hB : Γ.toView.WfTy (.nu B)) : WFF σ Γ :=
  have hle := Γ.le_bind₂ hT hB
  .all _ hT (.ex _ _ (WFF.eqH (B.inst 0 t)
    (Term.eta _ (.step (Γ.slotO hT) (.app (.free t)))
      ⟨rfl, B, ((Γ.bind _ hT).ty_slot (.nu B) _).2, hle.sk.arrow ha, rfl⟩ (hT.mono hle))
    (Term.eta _ Γ.slotN (Γ.ty_slotN hT hB) (hT.mono hle))))

/-- The inner slot `o`'s content at `t`. -/
abbrev Ctx.contO (Γ : Ctx) {T : Ty} (hT : Γ.toView.WfTy T) (t : Pos) : Addr :=
  .step (Γ.slotO hT) (.dia (.free t))

/-- `o`'s content at a successor `t` is a possible content in the inner body. -/
theorem Ctx.wit_contO (Γ : Ctx) {T A : Ty} (hT : Γ.toView.WfTy T) (hA : Γ.toView.WfTy (.dia A))
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) :
    (Γ.bind₂ hT hA).tree.Wit (Γ.contO hT t) (A.inst 0 t) :=
  ⟨A, ((Γ.bind _ hT).ty_slot (.dia A) _).2, (Γ.le_bind₂ hT hA).sk.arrow ha, rfl⟩

/-- The dia onto law's body: at `t`, with `o`'s content there opened. -/
abbrev Ctx.ontoDiaCtx (Γ : Ctx) {T A : Ty} (hT : Γ.toView.WfTy T) (hA : Γ.toView.WfTy (.dia A))
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) : Ctx :=
  ((Γ.bind₂ hT hA).goto t ((Γ.le_bind₂ hT hA).sk.arrow ha)).openW (Γ.contO hT t)
    ⟨_, Γ.wit_contO hT hA ha⟩

theorem Ctx.le_ontoDia (Γ : Ctx) {T A : Ty} (hT : Γ.toView.WfTy T) (hA : Γ.toView.WfTy (.dia A))
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) : Γ.tree.Le (Γ.ontoDiaCtx hT hA ha).tree :=
  (Γ.le_bind₂ hT hA).trans (Tree.le_openW (Γ.bind₂ hT hA).tree (Γ.contO hT t))

/-- ⭐**The dia onto law** (step 5c), at an arrow `Γ.focus → t`: every object of `A`'s content
    type at `t` is some possible object's content there,
    `∀n : @t A[t]. ∃o : ◇A. goto t ◇⁰_{o.dia t} (o.dia t ≡ n.at t)`. -/
def WFF.ontoDia (Γ : Ctx) {A : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hT : Γ.toView.WfTy (.at (.free t) (A.inst 0 t))) (hA : Γ.toView.WfTy (.dia A)) :
    WFF σ Γ :=
  have hw := Γ.wit_contO hT hA ha
  have hX : (Γ.ontoDiaCtx hT hA ha).tree.WfTy t (A.inst 0 t) :=
    (Tree.WfTy.at_inv hT).2.mono (Γ.le_ontoDia hT hA ha)
  .all _ hT (.ex _ _ (.goto t _ (.opn _ ⟨_, hw⟩ (WFF.eqH (A.inst 0 t)
    (Term.eta _ (Γ.contO hT t) ⟨rfl, ((Tree.le_openW _ _).wit hw).ref hw.opened_openW⟩ hX)
    (Term.eta _ (.step Γ.slotN (.at (.free t)))
      ⟨rfl, (Tree.le_openW (Γ.bind₂ hT hA).tree (Γ.contO hT t)).ref (Γ.ty_slotN hT hA).2⟩
      hX)))))

/-- ⭐**The box injectivity law, as an axiom**, at an arrow `Γ.focus → t` (D's rows, plan §8
    item 3): `ν`-objects with one value at `t` are the same,
    `∀x y : ν.B. x.app t ≡ y.app t → x ≡ y`. -/
def WFF.injBox (Γ : Ctx) {B : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hT : Γ.toView.WfTy (B.inst 0 t)) (hB : Γ.toView.WfTy (.nu B)) : WFF σ Γ :=
  have hle := Γ.le_bind₂ hB hB
  .all _ hB (.all _ _ (.imp
    (WFF.eqH (B.inst 0 t)
      (Term.eta _ (.step (Γ.slotO hB) (.app (.free t)))
        ⟨rfl, B, ((Γ.bind _ hB).ty_slot (.nu B) _).2, hle.sk.arrow ha, rfl⟩ (hT.mono hle))
      (Term.eta _ (.step Γ.slotN (.app (.free t)))
        ⟨rfl, B, (Γ.ty_slotN hB hB).2, hle.sk.arrow ha, rfl⟩ (hT.mono hle)))
    (WFF.eqH (.nu B)
      (Term.eta _ (Γ.slotO hB) ((Γ.bind _ hB).ty_slot (.nu B) _) (hB.mono hle))
      (Term.eta _ Γ.slotN (Γ.ty_slotN hB hB) (hB.mono hle)))))

/-- The outer slot `n`'s content at a successor `t` is a possible content in the inner body. -/
theorem Ctx.wit_contN (Γ : Ctx) {A U : Ty} (hA : Γ.toView.WfTy (.dia A)) (hU : Γ.toView.WfTy U)
    {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) :
    (Γ.bind₂ hA hU).tree.Wit (.step Γ.slotN (.dia (.free t))) (A.inst 0 t) :=
  ⟨A, (Γ.ty_slotN hA hU).2, (Γ.le_bind₂ hA hU).sk.arrow ha, rfl⟩

/-- The dia injectivity law's premise context: at `t`, both contents opened. -/
abbrev Ctx.injDiaCtx (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy (.dia A)) {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) : Ctx :=
  (Γ.ontoDiaCtx hA hA ha).openW (.step Γ.slotN (.dia (.free t)))
    ⟨_, (Tree.le_openW _ (Γ.contO hA t)).wit (Γ.wit_contN hA hA ha)⟩

theorem Ctx.le_injDia (Γ : Ctx) {A : Ty} (hA : Γ.toView.WfTy (.dia A)) {t : Pos}
    (ha : Γ.tree.Arrow Γ.focus t) : Γ.tree.Le (Γ.injDiaCtx hA ha).tree :=
  (Γ.le_ontoDia hA hA ha).trans (Tree.le_openW _ (.step Γ.slotN (.dia (.free t))))

/-- ⭐**The dia injectivity law, as an axiom**, at an arrow `Γ.focus → t` (D's rows, plan §8
    item 3): possible objects both present at `t` with one content there are the same,
    `∀o o' : ◇A. goto t ◇⁰_{o.dia t} ◇⁰_{o'.dia t} (o.dia t ≡ o'.dia t) → o ≡ o'`. -/
def WFF.injDia (Γ : Ctx) {A : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hT : Γ.toView.WfTy (.at (.free t) (A.inst 0 t))) (hA : Γ.toView.WfTy (.dia A)) :
    WFF σ Γ :=
  have hle := Γ.le_bind₂ hA hA
  have hw := Γ.wit_contO hA hA ha
  have hwN := (Tree.le_openW _ (Γ.contO hA t)).wit (Γ.wit_contN hA hA ha)
  have hX : (Γ.injDiaCtx hA ha).tree.WfTy t (A.inst 0 t) :=
    (Tree.WfTy.at_inv hT).2.mono (Γ.le_injDia hA ha)
  .all _ hA (.all _ (hA.mono (Γ.le_bind _ hA)) (.imp
    (.goto t (hle.sk.arrow ha) (.opn (Γ.contO hA t) ⟨_, hw⟩
      (.opn (.step Γ.slotN (.dia (.free t))) ⟨_, hwN⟩ (WFF.eqH (A.inst 0 t)
      (Term.eta _ (Γ.contO hA t)
        ⟨rfl, (Tree.le_openW _ (.step Γ.slotN (.dia (.free t)))).ref
          (((Tree.le_openW _ (Γ.contO hA t)).wit hw).ref hw.opened_openW)⟩ hX)
      (Term.eta _ (.step Γ.slotN (.dia (.free t)))
        ⟨rfl, ((Tree.le_openW _ (.step Γ.slotN (.dia (.free t)))).wit hwN).ref
          hwN.opened_openW⟩ hX)))))
    (WFF.eqH (.dia A)
      (Term.eta _ (Γ.slotO hA) ((Γ.bind _ hA).ty_slot (.dia A) _) (hA.mono hle))
      (Term.eta _ Γ.slotN (Γ.ty_slotN hA hA) (hA.mono hle)))))

/-- `◇𝟙` is well formed anywhere. -/
theorem Ctx.wfTy_diaUnit (Γ : Ctx) : Γ.toView.WfTy (.dia .unit) := .dia fun _ _ _ => .unit

/-- ⭐**Strong D** (step 5c): some possible object has a nonempty extent, `∃o : ◇𝟙. ◇_o ⊤`.  No
    longer an axiom: D's dia onto row at `𝟙`, derived (`Proof.dStrong`, `QML_v14_StrongD`). -/
def WFF.dStrong (Γ : Ctx) : WFF σ Γ :=
  .ex (.dia .unit) Γ.wfTy_diaUnit
    (.diaX (.root ⟨Γ.focus, .bnd Γ.sd⟩) ⟨.unit, Γ.ty_slot _ Γ.wfTy_diaUnit⟩ .top)

end V14
