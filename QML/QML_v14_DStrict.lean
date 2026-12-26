import QML.QML_v14_Full

/-!
# QML v14 — strong surjective D for possible objects is strictly stronger than strong D

`docs/v12-metatheory-todo.md` §9 item 10, `docs/v14-plan.md` §8 item 3.  Strong D
(`∃o : ◇𝟙. ◇_o ⊤`, `WFF.dStrong`) is D's dia onto row at `𝟙` (`Proof.dStrong`).  At `base` the
row says more: in a system with no onto flag on, a full model satisfies strong D everywhere and
fails the row at `base` (⭐`DStrict.row_fails`), so the row does not follow from strong D
(⭐`DStrict.not_proves`: `dStrong → row` has no proof at the root, D on or off, any weak axioms,
any injectivity flags).

**The model.**  One world, its own successor, two base objects (`false`, `true`).  A value is a
tree (`DStrict.Val`); a semantic type says which values are its objects (`HasT`).  The carriers
of `ν`- and `◇`-types are cut down: every base part of a value that lies at the bound world
(`Rk`) is `false`.  So no `◇base` object has the content `true`, and no `□base` object has the
value `true` (comprehension fails); a `◇𝟙` object present at the world gives strong D.

**Not by world.**  A context may hold a base variable at an old place `p` with the value `true`,
and `ν.(@p base)` must hold its constant family, while `□base = ν.@▢0 base` must not: the cut is
by the body's dependence on its bound world, at every depth (`Rk` goes inside nested bodies).

**Fullness.**  Every term has a value (`DStrict.full`): by induction on terms, with the parts of
values at a set `P` of restricted places `false` (`RQ`, read on the syntax: a part lies where its
type puts it).  A term's own new branch joins `P`; whatever lives there comes from carriers'
values at their bound worlds (`DStrict.inv_of_roots`, `DStrict.roots_push`), so it is `false`,
and so is what the term builds (`DStrict.term_full`).
-/

namespace V14

set_option linter.unusedSectionVars false

namespace DStrict

/-! ## Values -/

/-- ⭐**A value**: a base object, the unit, a pair, a `ν`-object (its value at the one
    successor), a possible object (its content there, if present). -/
inductive Val where
  | b (x : Bool)
  | u
  | pr (x y : Val)
  | fam (x : Val)
  | pos (o : Option Val)

namespace Val

def getB : Val → Bool
  | b x => x
  | _ => false

def fst : Val → Val
  | pr x _ => x
  | _ => u

def snd : Val → Val
  | pr _ y => y
  | _ => u

def body : Val → Val
  | fam x => x
  | _ => u

def opt : Val → Option Val
  | pos o => o
  | _ => none

end Val

/-! ## Restriction and typing on semantic types -/

/-- ⭐**Base parts at the bound world `d` are `false`**: `h` says the current part lies at the
    bound world.  Inside a `ν`-body the holder stays (so `h` passes) and `d` goes up one; inside
    a `◇`-body the content's world is the inner binder's. -/
def Rk : ℕ → Bool → SemTy Unit → Val → Prop
  | _, h, .base, x => h = true → x.getB = false
  | _, _, .unit, _ => True
  | d, h, .prod S T, x => Rk d h S x.fst ∧ Rk d h T x.snd
  | d, h, .nu B, x => Rk (d + 1) h B x.body
  | d, _, .at _ S, x => Rk d false S x
  | d, _, .atB i S, x => Rk d (decide (i = d)) S x
  | d, _, .dia A, x => ∀ y, x.opt = some y → Rk (d + 1) false A y

/-- ⭐**The values of a semantic type** (worlds play no part: there is one).  A `ν`-object's value
    and a possible object's content are cut down by `Rk` at their own bound world. -/
def HasT : SemTy Unit → Val → Prop
  | .base, x => x = .b x.getB
  | .unit, x => x = .u
  | .prod S T, x => x = .pr x.fst x.snd ∧ HasT S x.fst ∧ HasT T x.snd
  | .nu B, x => x = .fam x.body ∧ HasT B x.body ∧ Rk 0 false B x.body
  | .at _ S, x => HasT S x
  | .atB _ S, x => HasT S x
  | .dia A, x => x = .pos x.opt ∧ ∀ y, x.opt = some y → HasT A y ∧ Rk 0 true A y

/-- Opening an index above `d` leaves the restriction at `d` as it was. -/
theorem rk_inst : ∀ (S : SemTy Unit) {d m : ℕ} {h : Bool} {x : Val} (v : Unit), d < m →
    (Rk d h (S.inst m v) x ↔ Rk d h S x)
  | .base, _, _, _, _, _, _ => Iff.rfl
  | .unit, _, _, _, _, _, _ => Iff.rfl
  | .prod S T, _, _, _, _, v, hd => by
      simp only [SemTy.inst, Rk, rk_inst S v hd, rk_inst T v hd]
  | .nu B, _, _, _, _, v, hd => by
      simp only [SemTy.inst, Rk, rk_inst B v (Nat.succ_lt_succ hd)]
  | .at _ S, _, _, _, _, v, hd => by
      simp only [SemTy.inst, Rk, rk_inst S v hd]
  | .atB i S, d, m, _, _, v, hd => by
      simp only [SemTy.inst, SemTy.atInst]
      split_ifs with h₁ h₂
      · subst h₁
        simp only [Rk, rk_inst S v hd, show decide (i = d) = false from decide_eq_false (by omega)]
      · simp only [Rk, rk_inst S v hd, show decide (i - 1 = d) = false from
          decide_eq_false (by omega), show decide (i = d) = false from decide_eq_false (by omega)]
      · simp only [Rk, rk_inst S v hd]
  | .dia A, _, _, _, _, v, hd => by
      simp only [SemTy.inst, Rk, rk_inst A v (Nat.succ_lt_succ hd)]

/-- Opening leaves the values of a type as they were. -/
theorem hasT_inst : ∀ (S : SemTy Unit) (k : ℕ) (v : Unit) (x : Val),
    HasT (S.inst k v) x ↔ HasT S x
  | .base, _, _, _ => Iff.rfl
  | .unit, _, _, _ => Iff.rfl
  | .prod S T, k, v, x => by simp only [SemTy.inst, HasT, hasT_inst S k v, hasT_inst T k v]
  | .nu B, k, v, x => by
      simp only [SemTy.inst, HasT, hasT_inst B (k + 1) v, rk_inst B v (Nat.succ_pos k)]
  | .at _ S, k, v, x => by simp only [SemTy.inst, HasT, hasT_inst S k v]
  | .atB i S, k, v, x => by
      simp only [SemTy.inst, SemTy.atInst]
      split_ifs <;> simp only [HasT, hasT_inst S k v]
  | .dia A, k, v, x => by
      simp only [SemTy.inst, HasT, hasT_inst A (k + 1) v, rk_inst A v (Nat.succ_pos k)]

/-! ## The frame -/

variable [ModalSys] (σ : Signature)

/-- ⭐**The frame**: one world, its own successor, two base objects, and the carriers cut down. -/
def frame : Frame.{0} σ where
  W := Unit
  R _ _ := True
  D _ := Bool
  Nec _ B := {x : Val // HasT B x ∧ Rk 0 false B x}
  Pos _ A := {o : Option Val // ∀ y, o = some y → HasT A y ∧ Rk 0 true A y}
  serial _ w := ⟨w, trivial⟩
  refl _ _ := trivial
  trans _ := fun _ _ => trivial
  symm _ := fun _ => trivial
  eucl _ := fun _ _ => trivial

variable {σ}

/-- An object's value. -/
def enc : (S : SemTy Unit) → (w : Unit) → (frame σ).Dom w S → Val
  | .base, _, x => .b x
  | .unit, _, _ => .u
  | .prod S T, w, x => .pr (enc S w x.1) (enc T w x.2)
  | .nu _, _, n => .fam n.1
  | .at v S, _, x => enc S v x
  | .atB _ S, w, x => enc S w x
  | .dia _, _, p => .pos p.1

/-- The object of a value. -/
def dec : (S : SemTy Unit) → (w : Unit) → (x : Val) → HasT S x → (frame σ).Dom w S
  | .base, _, x, _ => x.getB
  | .unit, _, _, _ => PUnit.unit
  | .prod S T, w, x, h => (dec S w x.fst h.2.1, dec T w x.snd h.2.2)
  | .nu _, _, x, h => ⟨x.body, h.2⟩
  | .at v S, _, x, h => dec S v x h
  | .atB _ S, w, x, h => dec S w x h
  | .dia _, _, x, h => ⟨x.opt, h.2⟩

theorem enc_has : ∀ (S : SemTy Unit) (w : Unit) (x : (frame σ).Dom w S), HasT S (enc S w x)
  | .base, _, _ => rfl
  | .unit, _, _ => rfl
  | .prod S T, w, x => ⟨rfl, enc_has S w x.1, enc_has T w x.2⟩
  | .nu _, _, n => ⟨rfl, n.2⟩
  | .at v S, _, x => enc_has S v x
  | .atB _ S, w, x => enc_has S w x
  | .dia _, _, p => ⟨rfl, p.2⟩

theorem enc_dec : ∀ (S : SemTy Unit) (w : Unit) (x : Val) (h : HasT S x),
    enc (σ := σ) S w (dec S w x h) = x
  | .base, _, _, h => h.symm
  | .unit, _, _, h => h.symm
  | .prod S T, w, x, h => by
      change Val.pr (enc S w (dec S w x.fst h.2.1)) (enc T w (dec T w x.snd h.2.2)) = x
      rw [enc_dec S w _ h.2.1, enc_dec T w _ h.2.2]
      exact h.1.symm
  | .nu _, _, _, h => h.1.symm
  | .at v S, _, x, h => enc_dec S v x h
  | .atB _ S, w, x, h => enc_dec S w x h
  | .dia _, _, _, h => h.1.symm

theorem dec_enc : ∀ (S : SemTy Unit) (w : Unit) (x : (frame σ).Dom w S),
    dec S w (enc S w x) (enc_has S w x) = x
  | .base, _, _ => rfl
  | .unit, _, _ => rfl
  | .prod S T, w, x => by
      change (dec S w (enc S w x.1) _, dec T w (enc T w x.2) _) = x
      rw [dec_enc S w x.1, dec_enc T w x.2]
      rfl
  | .nu _, _, _ => rfl
  | .at v S, _, x => dec_enc S v x
  | .atB _ S, w, x => dec_enc S w x
  | .dia _, _, _ => rfl

theorem enc_inj {S : SemTy Unit} {w : Unit} {x y : (frame σ).Dom w S}
    (h : enc S w x = enc S w y) : x = y := by
  rw [← dec_enc S w x, ← dec_enc S w y]
  congr 1

theorem dec_inj {S : SemTy Unit} {w : Unit} {x y : Val} {hx : HasT S x} {hy : HasT S y}
    (h : dec (σ := σ) S w x hx = dec S w y hy) : x = y := by
  rw [← enc_dec (σ := σ) S w x hx, ← enc_dec (σ := σ) S w y hy, h]

/-! ## The model -/

variable (σ) in
/-- ⭐**The model**: every function symbol is `false`; a `ν`-object's value and a possible
    object's content are read off their values. -/
noncomputable def model : Model.{0} σ where
  frame := frame σ
  relInterp _ _ _ := True
  funcInterp _ _ _ := false
  ev {w G} n v _ := dec (G.inst 0 v) w n.1 ((hasT_inst G 0 v n.1).mpr n.2.1)
  ev_inj {_ _ a b} h := Subtype.ext (dec_inj (h () trivial))
  ext p _ := p.1.isSome
  ext_R _ _ _ := trivial
  cont {_ G} p v h := dec (G.inst 0 v) v (p.1.get h) ((hasT_inst G 0 v _).mpr (p.2 _ (by simp)).1)
  pos_inj {_ _ p q} hE hC := by
    apply Subtype.ext
    cases hp : p.1 with
    | none =>
        cases hq : q.1 with
        | none => rfl
        | some y => exact absurd ((hE ()).mpr (by simp [hq])) (by simp [hp])
    | some x =>
        have hpq : q.1.isSome := (hE ()).mp (by simp [hp])
        obtain ⟨y, hq⟩ := Option.isSome_iff_exists.mp hpq
        have := dec_inj (hC () (by simp [hp]) hpq)
        simp only [hp, hq, Option.get_some] at this
        rw [hq, this]
  ev_injK _ _ h := Subtype.ext (dec_inj h)
  cont_injK {_ _ _ _ p q} _ _ hp hq h := by
    apply Subtype.ext
    obtain ⟨x, ex⟩ := Option.isSome_iff_exists.mp hp
    obtain ⟨y, ey⟩ := Option.isSome_iff_exists.mp hq
    have := dec_inj h
    simp only [ex, ey, Option.get_some] at this
    rw [ex, ey, this]
  ev_liftK _ _ h := Subtype.ext (dec_inj (h () trivial))
  cont_liftK {_ _ _ _ p q} _ _ hE hC := by
    apply Subtype.ext
    cases hp : p.1 with
    | none =>
        cases hq : q.1 with
        | none => rfl
        | some y => exact absurd ((hE () trivial).mpr (by simp [hq])) (by simp [hp])
    | some x =>
        have hpq : q.1.isSome := (hE () trivial).mp (by simp [hp])
        obtain ⟨y, hq⟩ := Option.isSome_iff_exists.mp hpq
        have := dec_inj (hC () trivial (by simp [hp]) hpq)
        simp only [hp, hq, Option.get_some] at this
        rw [hq, this]

/-- Pairing in the model: the pair of the contents, present at the one successor; and the unit,
    present there. -/
theorem pairAt (w v : Unit) (G H : SemTy Unit) : (model σ).PairAt w v G H := by
  refine ⟨fun x y hy hx => ⟨⟨some (.pr (x.1.get hx) (y.1.get hy)), fun z hz => ?_⟩,
    fun _ _ _ => rfl, fun _ _ => ⟨hx, rfl⟩, fun _ _ => ⟨hy, rfl⟩⟩,
    ⟨some .u, fun z hz => ?_⟩, fun _ _ => rfl⟩
  · obtain rfl := Option.some.inj hz
    exact ⟨⟨rfl, (x.2 _ (Option.some_get _).symm).1, (y.2 _ (Option.some_get _).symm).1⟩,
      (x.2 _ (Option.some_get _).symm).2, (y.2 _ (Option.some_get _).symm).2⟩
  · obtain rfl := Option.some.inj hz
    exact ⟨rfl, trivial⟩

/-- Extension in the model: a possible object's content, as a necessary object's value (both
    cut down at their bound world). -/
theorem extAt (w v : Unit) (G : SemTy Unit) : (model σ).ExtAt w v G :=
  fun x hx => ⟨⟨x.1.get hx, (x.2 _ (Option.some_get _).symm).1,
    (x.2 _ (Option.some_get _).symm).2⟩, fun _ _ _ => rfl⟩

/-- ⭐**The model meets the strong laws' conditions** when no onto flag is on: the injective rows
    of D hold at the one successor. -/
theorem laws (hon : ∀ m k, ModalSys.onto m k = false) : (model σ).Laws where
  box hs := absurd hs (by rw [hon]; decide)
  dia hs := absurd hs (by rw [hon]; decide)
  liftB hs := absurd hs (by rw [hon]; decide)
  liftD hs := absurd hs (by rw [hon]; decide)
  liftBE hs := absurd hs (by rw [hon]; decide)
  liftDE hs := absurd hs (by rw [hon]; decide)
  boxD _ hs := absurd hs (by rw [hon]; decide)
  diaD _ hs := absurd hs (by rw [hon]; decide)
  injBoxD _ _ _ _ _ _ _ := ⟨(), trivial, fun _ _ h => Subtype.ext (dec_inj h)⟩
  injDiaD _ _ _ _ _ _ _ := ⟨(), trivial, fun x y hy hx h => by
    apply Subtype.ext
    obtain ⟨a, ea⟩ := Option.isSome_iff_exists.mp hy
    obtain ⟨b, eb⟩ := Option.isSome_iff_exists.mp hx
    have := dec_inj h
    simp only [ea, eb, Option.get_some] at this
    rw [ea, eb, this]⟩
  glue := by
    intro _ _ _ _ _ _ _ v _ x y _ hx h
    exact ⟨x, fun u _ => by cases u; cases v; exact ⟨hx, h.symm⟩, fun _ hu => ⟨hu, rfl⟩⟩
  glueD _ _ _ _ _ _ _ := ⟨(), trivial, fun x y _ hx h =>
    ⟨x, fun u _ => by cases u; exact ⟨hx, h.symm⟩, fun _ hu => ⟨hu, rfl⟩⟩⟩
  glueL := by
    intro _ _ _ _ _ _ _ _ _ v _ x y _ hx h
    exact ⟨x, fun u _ => by cases u; cases v; exact ⟨hx, h.symm⟩, fun _ hu => ⟨hu, rfl⟩⟩
  pair _ _ _ _ _ _ _ _ _ _ := pairAt _ _ _ _
  pairD _ _ _ _ _ _ _ _ _ := ⟨(), trivial, pairAt _ _ _ _⟩
  pairL _ _ _ _ _ _ _ _ _ _ _ _ := pairAt _ _ _ _
  ext _ _ _ _ _ _ _ _ := extAt _ _ _
  extD _ _ _ _ _ _ _ := ⟨(), trivial, extAt _ _ _⟩
  extL _ _ _ _ _ _ _ _ _ _ := extAt _ _ _

/-! ## Restriction on the syntax -/

/-- Restricted references, under one more binder: its own bound world is not restricted. -/
def under (P : WRef → Prop) : WRef → Prop
  | .free p => P (.free p)
  | .bnd 0 => False
  | .bnd (i + 1) => P (.bnd i)

/-- ⭐**Base parts at restricted places are `false`**, read on the syntax: `l` is where the
    current part lies; `@r` moves it to `r`; a `ν`-body's parts lie at the holder, a `◇`-body's
    at its own bound world. -/
def RQ : (P : WRef → Prop) → WRef → Ty → Val → Prop
  | P, l, .base, x => P l → x.getB = false
  | _, _, .unit, _ => True
  | P, l, .prod A B, x => RQ P l A x.fst ∧ RQ P l B x.snd
  | P, l, .nu B, x => RQ (under P) (l.shift 0) B x.body
  | P, _, .at r A, x => RQ P r A x
  | P, _, .dia A, x => ∀ y, x.opt = some y → RQ (under P) (.bnd 0) A y

theorem under_congr {P Q : WRef → Prop} (h : ∀ r, P r ↔ Q r) : ∀ r, under P r ↔ under Q r
  | .free _ => h _
  | .bnd 0 => Iff.rfl
  | .bnd (_ + 1) => h _

theorem rq_congr : ∀ {P Q : WRef → Prop} (_ : ∀ r, P r ↔ Q r) (l : WRef) (T : Ty) (x : Val),
    RQ P l T x ↔ RQ Q l T x
  | _, _, h, l, .base, _ => by simp only [RQ, h l]
  | _, _, _, _, .unit, _ => Iff.rfl
  | _, _, h, l, .prod A B, x => by simp only [RQ, rq_congr h l A, rq_congr h l B]
  | _, _, h, l, .nu B, x => by simp only [RQ, rq_congr (under_congr h) _ B]
  | _, _, h, _, .at r A, x => by simp only [RQ, rq_congr h r A]
  | _, _, h, _, .dia A, x => by simp only [RQ, rq_congr (under_congr h) _ A]

theorem rq_or : ∀ (P Q : WRef → Prop) (l : WRef) (T : Ty) (x : Val),
    RQ (fun r => P r ∨ Q r) l T x ↔ RQ P l T x ∧ RQ Q l T x
  | _, _, l, .base, _ => by simp only [RQ]; exact or_imp
  | _, _, _, .unit, _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  | P, Q, l, .prod A B, x => by
      simp only [RQ, rq_or P Q l A, rq_or P Q l B]
      tauto
  | P, Q, l, .nu B, x => by
      simp only [RQ]
      rw [rq_congr (Q := fun r => under P r ∨ under Q r) (fun r => by
        rcases r with p | (_ | i) <;> simp [under]) _ B, rq_or]
  | P, Q, _, .at r A, x => by simp only [RQ, rq_or P Q r A]
  | P, Q, _, .dia A, x => by
      simp only [RQ]
      rw [show (∀ y, x.opt = some y → RQ (under fun r => P r ∨ Q r) (.bnd 0) A y) ↔
          ∀ y, x.opt = some y → RQ (under P) (.bnd 0) A y ∧ RQ (under Q) (.bnd 0) A y from
        forall_congr' fun y => imp_congr_right fun _ => by
          rw [rq_congr (Q := fun r => under P r ∨ under Q r) (fun r => by
            rcases r with p | (_ | i) <;> simp [under]) _ A, rq_or]]
      exact ⟨fun h => ⟨fun y hy => (h y hy).1, fun y hy => (h y hy).2⟩,
        fun h y hy => ⟨h.1 y hy, h.2 y hy⟩⟩

theorem rq_mono {P Q : WRef → Prop} (h : ∀ r, Q r → P r) {l : WRef} {T : Ty} {x : Val}
    (hP : RQ P l T x) : RQ Q l T x := by
  have e : ∀ r, P r ↔ (P r ∨ Q r) := fun r => ⟨Or.inl, fun h' => h'.elim id (h r)⟩
  exact ((rq_or P Q l T x).mp ((rq_congr e l T x).mp hP)).2

theorem rq_false : ∀ (l : WRef) (T : Ty) (x : Val), RQ (fun _ => False) l T x
  | _, .base, _ => fun h => h.elim
  | _, .unit, _ => trivial
  | l, .prod A B, x => ⟨rq_false l A _, rq_false l B _⟩
  | l, .nu B, x => (rq_congr (fun r => by rcases r with p | (_ | i) <;> simp [under]) _ B _).mpr
      (rq_false _ B _)
  | _, .at r A, x => rq_false r A x
  | _, .dia A, x => fun y _ =>
      (rq_congr (fun r => by rcases r with p | (_ | i) <;> simp [under]) _ A _).mpr
        (rq_false _ A _)

theorem WRef.inst_shift_zero (k : ℕ) (p : Pos) :
    ∀ l : WRef, (l.inst k p).shift 0 = (l.shift 0).inst (k + 1) p
  | .free _ => rfl
  | .bnd i => by
      by_cases h1 : i = k
      · subst h1
        simp [WRef.inst, WRef.shift]
      · by_cases h2 : k < i
        · simp only [WRef.inst, WRef.shift, h1, h2, if_false, if_true, Nat.zero_le,
            show i + 1 ≠ k + 1 by omega, show k + 1 < i + 1 by omega]
          congr 1
          omega
        · simp only [WRef.inst, WRef.shift, h1, h2, if_false, Nat.zero_le, if_true,
            show i + 1 ≠ k + 1 by omega, show ¬ k + 1 < i + 1 by omega]

theorem WRef.abst_shift_zero (k : ℕ) (p : Pos) :
    ∀ l : WRef, (l.abst k p).shift 0 = (l.shift 0).abst (k + 1) p
  | .free q => by
      by_cases h : q = p
      · simp [WRef.abst, WRef.shift, h]
      · simp [WRef.abst, WRef.shift, h]
  | .bnd i => by
      by_cases h : k ≤ i
      · simp [WRef.abst, WRef.shift, h]
      · simp [WRef.abst, WRef.shift, h]

theorem under_inst (P : WRef → Prop) (k : ℕ) (p : Pos) :
    ∀ r, under P (r.inst (k + 1) p) ↔ under (fun r => P (r.inst k p)) r
  | .free _ => Iff.rfl
  | .bnd 0 => by simp [WRef.inst, under]
  | .bnd (i + 1) => by
      by_cases h1 : i = k
      · subst h1
        simp [WRef.inst, under]
      · by_cases h2 : k < i
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          change under P (WRef.inst (k + 1) p (.bnd (j + 1 + 1))) ↔ P (WRef.inst k p (.bnd (j + 1)))
          simp only [WRef.inst, h1, h2, if_false, if_true,
            show j + 1 + 1 ≠ k + 1 by omega, show k + 1 < j + 1 + 1 by omega,
            show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega]
          rfl
        · change under P (WRef.inst (k + 1) p (.bnd (i + 1))) ↔ P (WRef.inst k p (.bnd i))
          simp only [WRef.inst, h1, h2, if_false,
            show i + 1 ≠ k + 1 by omega, show ¬ k + 1 < i + 1 by omega]
          rfl

/-- ⭐**Opening a type**: the index's parts lie at the position. -/
theorem rq_inst : ∀ (P : WRef → Prop) (k : ℕ) (p : Pos) (l : WRef) (T : Ty) (x : Val),
    RQ P (l.inst k p) (T.inst k p) x ↔ RQ (fun r => P (r.inst k p)) l T x
  | _, _, _, _, .base, _ => Iff.rfl
  | _, _, _, _, .unit, _ => Iff.rfl
  | P, k, p, l, .prod A B, x => by simp only [Ty.inst, RQ, rq_inst P k p l A, rq_inst P k p l B]
  | P, k, p, l, .nu B, x => by
      simp only [Ty.inst, RQ]
      rw [WRef.inst_shift_zero, rq_inst (under P) (k + 1) p _ B]
      exact rq_congr (under_inst P k p) _ B _
  | P, k, p, _, .at r A, x => by simp only [Ty.inst, RQ, rq_inst P k p r A]
  | P, k, p, _, .dia A, x => by
      simp only [Ty.inst, RQ]
      refine forall_congr' fun y => imp_congr_right fun _ => ?_
      rw [show (WRef.bnd 0 : WRef) = (WRef.bnd 0).inst (k + 1) p by simp [WRef.inst],
        rq_inst (under P) (k + 1) p _ A]
      exact rq_congr (under_inst P k p) _ A _

theorem under_abst (P : WRef → Prop) (k : ℕ) (p : Pos) :
    ∀ r, under P (r.abst (k + 1) p) ↔ under (fun r => P (r.abst k p)) r
  | .free q => by
      by_cases h : q = p
      · simp [WRef.abst, under, h]
      · simp [WRef.abst, under, h]
  | .bnd 0 => by simp [WRef.abst, under]
  | .bnd (i + 1) => by
      by_cases h : k ≤ i
      · change under P (WRef.abst (k + 1) p (.bnd (i + 1))) ↔ P (WRef.abst k p (.bnd i))
        simp only [WRef.abst, h, show k + 1 ≤ i + 1 by omega, if_true]
        rfl
      · change under P (WRef.abst (k + 1) p (.bnd (i + 1))) ↔ P (WRef.abst k p (.bnd i))
        simp only [WRef.abst, h, show ¬ k + 1 ≤ i + 1 by omega, if_false]
        rfl

/-- ⭐**Closing a type**: the position's parts lie at the index. -/
theorem rq_abst : ∀ (P : WRef → Prop) (k : ℕ) (p : Pos) (l : WRef) (T : Ty) (x : Val),
    RQ P (l.abst k p) (T.abst k p) x ↔ RQ (fun r => P (r.abst k p)) l T x
  | _, _, _, _, .base, _ => Iff.rfl
  | _, _, _, _, .unit, _ => Iff.rfl
  | P, k, p, l, .prod A B, x => by simp only [Ty.abst, RQ, rq_abst P k p l A, rq_abst P k p l B]
  | P, k, p, l, .nu B, x => by
      simp only [Ty.abst, RQ]
      rw [WRef.abst_shift_zero, rq_abst (under P) (k + 1) p _ B]
      exact rq_congr (under_abst P k p) _ B _
  | P, k, p, _, .at r A, x => by simp only [Ty.abst, RQ, rq_abst P k p r A]
  | P, k, p, _, .dia A, x => by
      simp only [Ty.abst, RQ]
      refine forall_congr' fun y => imp_congr_right fun _ => ?_
      rw [show (WRef.bnd 0 : WRef) = (WRef.bnd 0).abst (k + 1) p by simp [WRef.abst],
        rq_abst (under P) (k + 1) p _ A]
      exact rq_congr (under_abst P k p) _ A _

/-- ⭐**The carriers' cut, on the syntax**: `Rk` at the bound world `d` of a type's meaning is
    `RQ` with that index restricted. -/
theorem rk_rq (ws : WRef → Unit) : ∀ (T : Ty) (d : ℕ) (l : WRef) (x : Val),
    Rk d (decide (l = .bnd d)) (SemTy.ofTyK ws (d + 1) T) x ↔ RQ (fun r => r = .bnd d) l T x
  | .base, _, l, _ => by simp only [SemTy.ofTyK, Rk, RQ, decide_eq_true_iff]
  | .unit, _, _, _ => Iff.rfl
  | .prod A B, d, l, x => by simp only [SemTy.ofTyK, Rk, RQ, rk_rq ws A d l, rk_rq ws B d l]
  | .nu B, d, l, x => by
      simp only [SemTy.ofTyK, Rk, RQ]
      have e : decide (l = .bnd d) = decide (l.shift 0 = .bnd (d + 1)) := by
        rcases l with q | i <;> simp [WRef.shift]
      rw [e, rk_rq ws B (d + 1) _ _]
      exact rq_congr (fun r => by rcases r with q | (_ | i) <;> simp [under]) _ B _
  | .at r A, d, _, x => by
      simp only [SemTy.ofTyK, RQ]
      rcases r with q | i
      · simp only [SemTy.atRef, Rk]
        rw [← rk_rq ws A d (.free q) x]
        simp
      · simp only [SemTy.atRef]
        split_ifs with h
        · simp only [Rk]
          rw [← rk_rq ws A d (.bnd i) x]
          simp
        · simp only [Rk]
          rw [← rk_rq ws A d (.bnd i) x]
          simp only [WRef.bnd.injEq]
          rw [show decide (i = d) = false from decide_eq_false (by omega)]
  | .dia A, d, _, x => by
      simp only [SemTy.ofTyK, Rk, RQ]
      refine forall_congr' fun y => imp_congr_right fun _ => ?_
      rw [show false = decide ((WRef.bnd 0 : WRef) = .bnd (d + 1)) by simp, rk_rq ws A (d + 1)]
      exact rq_congr (fun r => by rcases r with q | (_ | i) <;> simp [under]) _ A _

/-- A position a type never mentions, where the part does not lie, restricts nothing. -/
theorem rq_avoid (c : Pos) {Q : Root → Prop} : ∀ (T : Ty) {k : ℕ} (l : WRef) (x : Val),
    T.Supp (· ≠ c) Q k → l ≠ .free c → RQ (fun r => r = .free c) l T x
  | .base, _, _, _, _, hl => fun h => absurd h hl
  | .unit, _, _, _, _, _ => trivial
  | .prod A B, _, l, _, hT, hl => ⟨rq_avoid c A l _ hT.1 hl, rq_avoid c B l _ hT.2 hl⟩
  | .nu B, _, l, _, hT, hl =>
      (rq_congr (fun r => by rcases r with q | (_ | i) <;> simp [under]) _ B _).mpr
        (rq_avoid c B (l.shift 0) _ hT (by rcases l with q | i <;> simp_all [WRef.shift]))
  | .at r A, _, _, _, hT, _ => rq_avoid c A r _ hT.2 (by
      rcases r with q | i
      · exact fun e => hT.1 (WRef.free.inj e)
      · simp)
  | .dia A, _, _, _, hT, _ => fun _ _ =>
      (rq_congr (fun r => by rcases r with q | (_ | i) <;> simp [under]) _ A _).mpr
        (rq_avoid c A _ _ hT (by simp))

/-! ## The invariant -/

/-- An object's value. -/
def encO (o : (model σ).frame.Obj) : Val := enc o.2.1 o.1 o.2.2

/-- The roots' values have their parts at restricted places `false`. -/
def RootsQ (η : Env (model σ)) (P : WRef → Prop) (L : Tree) : Prop :=
  ∀ r T, L.entry r = some T → ∀ o, η.root r = some o → RQ P (.free r.pos) T (encO o)

/-- A `ν`-value's index joins the restriction, read at `l`. -/
theorem inst_mono (P : WRef → Prop) (l : Pos) :
    ∀ r, P (r.inst 0 l) → under P r ∨ r = .bnd 0
  | .free _, h => Or.inl h
  | .bnd 0, _ => Or.inr rfl
  | .bnd (i + 1), h => Or.inl (by simpa [WRef.inst] using h)

/-- ⭐**Every address's value has its parts at restricted places `false`**, if the roots' do:
    a `ν`-object's value and a possible object's content come from the carriers, cut down at
    their bound world. -/
theorem inv_of_roots {η : Env (model σ)} {P : WRef → Prop} {L : Tree} (hη : η.Fits L)
    (hr : RootsQ η P L) :
    ∀ y T, L.Ref y T → ∀ o, η.get y = some o → RQ P (.free y.pos) T (encO o)
  | .root r, T, hT, o, ho => hr r T hT o ho
  | .step v .fst, T, ⟨B, hv⟩, o, ho => by
      obtain ⟨x, hx⟩ := hη.get v _ hv
      have h₁ := inv_of_roots hη hr v _ hv _ hx
      simp only [Env.get, hx, Option.bind_some] at ho
      obtain rfl := (Option.some.inj
        (show some (⟨_, _, x.1⟩ : (model σ).frame.Obj) = some o from ho))
      exact h₁.1
  | .step v .snd, T, ⟨A, hv⟩, o, ho => by
      obtain ⟨x, hx⟩ := hη.get v _ hv
      have h₁ := inv_of_roots hη hr v _ hv _ hx
      simp only [Env.get, hx, Option.bind_some] at ho
      obtain rfl := (Option.some.inj
        (show some (⟨_, _, x.2⟩ : (model σ).frame.Obj) = some o from ho))
      exact h₁.2
  | .step v (.at u), T, hv, o, ho => by
      obtain ⟨x, hx⟩ := hη.get v _ hv
      have h₁ := inv_of_roots hη hr v _ hv _ hx
      simp only [Env.get, hx, Option.bind_some] at ho
      obtain rfl := (Option.some.inj
        (show some (⟨η.world u, η.sem T, x⟩ : (model σ).frame.Obj) = some o from ho))
      exact h₁
  | .step v (.app l), T, ⟨B, hv, ha, e⟩, o, ho => by
      subst e
      obtain ⟨x, hx⟩ := hη.get v _ hv
      have h₁ : RQ (under P) (.free v.pos) B x.1 := inv_of_roots hη hr v _ hv _ hx
      simp only [Env.get, hx, Option.bind_some] at ho
      obtain rfl := Option.some.inj ((Model.stepObj_app η.world (w := η.world v.pos)
        (G := η.semB η.ρ₀ B) x l (hη.arrow ha)).symm.trans ho)
      have h₂ : RQ (fun r => r = .bnd 0) (.free v.pos) B x.1 := by
        refine (rk_rq (η.wsem η.ρ₀) B 0 (.free v.pos) x.1).mp ?_
        have e : decide ((WRef.free v.pos) = .bnd 0) = false := by simp
        rw [e]
        exact x.2.2
      have h₃ := rq_mono (inst_mono P l) ((rq_or _ _ _ B x.1).mpr ⟨h₁, h₂⟩)
      have h₄ := (rq_inst P 0 l (.free v.pos) B x.1).mpr h₃
      change RQ P (.free v.pos) (B.inst 0 l) (enc _ _ (dec _ _ x.1 _))
      rw [enc_dec]
      exact h₄
  | .step v (.dia u), T, ⟨A, hv, ha, e, _⟩, o, ho => by
      subst e
      obtain ⟨x, hx⟩ := hη.get v _ hv
      have h₁ : ∀ y, x.1 = some y → RQ (under P) (.bnd 0) A y :=
        inv_of_roots hη hr v _ hv _ hx
      simp only [Env.get, hx, Option.bind_some] at ho
      by_cases he : (model σ).ext x (η.world u)
      · obtain rfl := Option.some.inj ((Model.stepObj_dia η.world (w := η.world v.pos)
          (G := η.semB η.ρ₀ A) x u he).symm.trans ho)
        have hs : x.1 = some (x.1.get he) := (Option.some_get he).symm
        have h₂ : RQ (fun r => r = .bnd 0) (.bnd 0) A (x.1.get he) := by
          refine (rk_rq (η.wsem η.ρ₀) A 0 (.bnd 0) _).mp ?_
          have e : decide ((WRef.bnd 0 : WRef) = .bnd 0) = true := by simp
          rw [e]
          exact (x.2 _ hs).2
        have h₃ := rq_mono (inst_mono P u) ((rq_or _ _ _ A _).mpr ⟨h₁ _ hs, h₂⟩)
        have h₄ := (rq_inst P 0 u (.bnd 0) A _).mpr h₃
        change RQ P (.free u) (A.inst 0 u) (enc _ _ (dec _ _ (x.1.get he) _))
        rw [enc_dec]
        exact h₄
      · cases (Model.stepObj_dia_neg η.world (w := η.world v.pos)
          (G := η.semB η.ρ₀ A) x u he).symm.trans ho

/-- ⭐**Into a new branch**: its own position joins the restriction; the roots there have no
    values, and no older root's type mentions it. -/
theorem roots_push {η : Env (model σ)} {P : WRef → Prop} {V : Ctx} (hr : RootsQ η P V.tree)
    (v : Unit) :
    RootsQ (η.push V.c v) (fun r => P r ∨ r = .free V.c) V.child.tree := by
  intro r T hT o ho
  have hT' : V.tree.entry r = some T := Tree.entry_add hT
  have hp : r.pos ≠ V.c := V.ne_newAt (Tree.HasRoot.has ⟨T, hT'⟩) _
  have ho' : η.root r = some o := by
    simpa [Env.push, hp] using ho
  have hs : T.Supp (· ≠ V.c) V.tree.HasRoot 0 :=
    Ty.Supp.mono (fun q hq e => V.ne_newAt hq _ e) (fun _ h => h) (Nat.le_refl _)
      (V.good.supp r T hT')
  exact (rq_or _ _ _ T _).mpr
    ⟨hr r T hT' o ho', rq_avoid V.c T _ _ hs fun e => hp (WRef.free.inj e)⟩

theorem roots_openW {η : Env (model σ)} {P : WRef → Prop} {L : Tree} {y : Addr}
    (hr : RootsQ η P L) : RootsQ η P (L.openW y) := fun r T hT =>
  hr r T (by rw [Tree.entry_openW] at hT; exact hT)

/-! ## Fullness -/

/-- Objects with one type and one value are the same (there is one world). -/
theorem obj_eq {o o' : (model σ).frame.Obj} (h : o.2.1 = o'.2.1) (he : encO o = encO o') :
    o = o' := by
  obtain ⟨⟨⟩, S, x⟩ := o
  obtain ⟨⟨⟩, S', x'⟩ := o'
  dsimp only at h
  subst h
  cases enc_inj (S := S) (w := PUnit.unit) (x := x) (y := x') he
  rfl

/-- Closing at the new branch: only it lands on the new index. -/
theorem abst_mono₁ (P : WRef → Prop) (c : Pos) :
    ∀ r, r.abst 0 c = .bnd 0 → P r ∨ r = .free c
  | .free q, h => by
      by_cases e : q = c
      · exact Or.inr (by rw [e])
      · simp [WRef.abst, e] at h
  | .bnd _, h => by simp [WRef.abst] at h

/-- Closing at the new branch: what lands on the outer indices was restricted. -/
theorem abst_mono₂ (P : WRef → Prop) (c : Pos) :
    ∀ r, under P (r.abst 0 c) → P r ∨ r = .free c
  | .free q, h => by
      by_cases e : q = c
      · exact Or.inr (by rw [e])
      · exact Or.inl (by simpa [WRef.abst, e, under] using h)
  | .bnd _, h => Or.inl (by simpa [WRef.abst, under] using h)

mutual
  /-- Every function symbol's value is `false`. -/
  theorem func_full : ∀ {V : Ctx} {n : ℕ} (g : Func σ V n) (η : Env (model σ))
      (P : WRef → Prop), η.Fits V.tree → RootsQ η P V.tree →
      ∃ G, Func.interp η g = some G ∧ ∀ args, G.2 args = false
    | _, _, .F _, _, _, _, _ => ⟨_, rfl, fun _ => rfl⟩
    | _, _, .eval g t, η, P, hη, hr => by
        obtain ⟨⟨w, G⟩, hG, hf⟩ := func_full g η P hη hr
        obtain ⟨o, ho, -⟩ := term_full t η P hη hr
        obtain ⟨d, rfl⟩ := Term.interp_typed t hη ho
        refine ⟨⟨w, fun args => G (Fin.cons d args)⟩, ?_, fun args => hf _⟩
        simp only [Func.interp, hG, ho, Option.bind_some]
        rw [show (⟨_, _, d⟩ : (model σ).frame.Obj) = ⟨w, .base, d⟩ from rfl,
          Frame.Obj.as_self]
        rfl

  /-- ⭐**Every term has a value, with its parts at restricted places `false`.** -/
  theorem term_full : ∀ {V : Ctx} {T : Ty} (t : Term σ V T) (η : Env (model σ))
      (P : WRef → Prop), η.Fits V.tree → RootsQ η P V.tree →
      ∃ o, Term.interp η t = some o ∧ RQ P (.free V.focus) T (encO o)
    | _, _, .var v hv, η, P, hη, hr => by
        obtain ⟨x, hx⟩ := hη.get v .base hv.2
        refine ⟨_, hx, ?_⟩
        have h := inv_of_roots hη hr v .base hv.2 _ hx
        rw [hv.1] at h
        exact h
    | _, _, .func f, η, P, hη, hr => by
        obtain ⟨G, hG, hf⟩ := func_full f η P hη hr
        exact ⟨⟨G.1, .base, G.2 Fin.elim0⟩, by simp only [Term.interp, hG, Option.map_some],
          fun _ => hf _⟩
    | _, _, .unit, _, _, _, _ => ⟨_, rfl, trivial⟩
    | _, _, .pair s t, η, P, hη, hr => by
        obtain ⟨o₁, h₁, q₁⟩ := term_full s η P hη hr
        obtain ⟨o₂, h₂, q₂⟩ := term_full t η P hη hr
        obtain ⟨a, rfl⟩ := Term.interp_typed s hη h₁
        obtain ⟨b, rfl⟩ := Term.interp_typed t hη h₂
        exact ⟨_, Term.interp_pair h₁ h₂, q₁, q₂⟩
    | V, _, .nutm (B := B) t, η, P, hη, hr => by
        have hf := hη.push V.good V.here (v := ()) trivial
        obtain ⟨o, ho, hq⟩ := term_full t _ _ hf (roots_push hr ())
        obtain ⟨y, rfl⟩ := Term.interp_typed t hf ho
        have es := Env.sem_push η V (Term.suppTy t) ()
        have hne : V.focus ≠ V.c := V.ne_newAt V.here _
        have ea : (WRef.free V.focus).abst 0 V.c = .free V.focus := by simp [WRef.abst, hne]
        have hH : HasT (η.semB η.ρ₀ (B.abst 0 V.c)) (enc _ _ y) :=
          (hasT_inst _ 0 () _).mp (es ▸ enc_has _ _ y)
        have hR : Rk 0 false (η.semB η.ρ₀ (B.abst 0 V.c)) (enc _ _ y) := by
          have h₁ : RQ (fun r => r.abst 0 V.c = .bnd 0) (.free V.focus) B (enc _ _ y) :=
            rq_mono (abst_mono₁ P V.c) hq
          have h₂ := (rq_abst (fun r => r = .bnd 0) 0 V.c (.free V.focus) B _).mpr h₁
          rw [ea] at h₂
          have h₃ := (rk_rq (η.wsem η.ρ₀) (B.abst 0 V.c) 0 _ _).mpr h₂
          rwa [show decide ((WRef.free V.focus) = .bnd 0) = false by simp] at h₃
        let n : (model σ).frame.Nec (η.world V.focus) (η.semB η.ρ₀ (B.abst 0 V.c)) :=
          ⟨enc _ _ y, hH, hR⟩
        refine ⟨_, Model.nuVal_eq (model σ) n fun v hv => ?_, ?_⟩
        · obtain ⟨⟩ := v
          rw [ho]
          exact congrArg some (obj_eq es (enc_dec _ _ _ _).symm)
        · have h₄ := (rq_abst (under P) 0 V.c (.free V.focus) B _).mpr
            (rq_mono (abst_mono₂ P V.c) hq)
          rw [ea] at h₄
          exact h₄
    | V, _, .atm _ _ u, η, P, hη, hr => by
        obtain ⟨o, ho, hq⟩ := term_full u η P hη hr
        exact ⟨⟨η.world V.focus, .at o.1 o.2.1, o.2.2⟩,
          by simp only [Term.interp, ho, Option.map_some], hq⟩
    | V, _, .diatm (A := A) x _ _ u, η, P, hη, hr => by
        have ec : (WRef.free V.c).abst 0 V.c = .bnd 0 := by simp [WRef.abst]
        by_cases hE : ((η.push V.c ()).get (V.contC x)).isSome
        · have hf := (hη.push V.good V.here (v := ()) trivial).openW (y := V.contC x) hE
          obtain ⟨o, ho, hq⟩ := term_full u _ _ hf (roots_openW (roots_push hr ()))
          obtain ⟨y, rfl⟩ := Term.interp_typed u hf ho
          have es := Env.sem_push η V
            (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u)) ()
          have hH : HasT (η.semB η.ρ₀ (A.abst 0 V.c)) (enc _ _ y) :=
            (hasT_inst _ 0 () _).mp (es ▸ enc_has _ _ y)
          have hR : Rk 0 true (η.semB η.ρ₀ (A.abst 0 V.c)) (enc _ _ y) := by
            have h₁ : RQ (fun r => r.abst 0 V.c = .bnd 0) (.free V.c) A (enc _ _ y) :=
              rq_mono (abst_mono₁ P V.c) hq
            have h₂ := (rq_abst (fun r => r = .bnd 0) 0 V.c (.free V.c) A _).mpr h₁
            rw [ec] at h₂
            have h₃ := (rk_rq (η.wsem η.ρ₀) (A.abst 0 V.c) 0 _ _).mpr h₂
            rwa [show decide ((WRef.bnd 0 : WRef) = .bnd 0) = true by simp] at h₃
          let q : (model σ).frame.Pos (η.world V.focus) (η.semB η.ρ₀ (A.abst 0 V.c)) :=
            ⟨some (enc _ _ y), fun z hz => by
              cases Option.some.inj hz
              exact ⟨hH, hR⟩⟩
          refine ⟨_, Model.diaVal_eq (model σ) q (fun v => ?_) (fun v hv => ?_), ?_⟩
          · obtain ⟨⟩ := v
            simp [q, hE, model, frame]
          · obtain ⟨⟩ := v
            rw [ho]
            exact congrArg some (obj_eq es (enc_dec _ _ _ _).symm)
          · intro z hz
            cases Option.some.inj hz
            have h₄ := (rq_abst (under P) 0 V.c (.free V.c) A _).mpr
              (rq_mono (abst_mono₂ P V.c) hq)
            rw [ec] at h₄
            exact h₄
        · let q : (model σ).frame.Pos (η.world V.focus) (η.semB η.ρ₀ (A.abst 0 V.c)) :=
            ⟨none, fun _ h => by cases h⟩
          refine ⟨_, Model.diaVal_eq (model σ) q (fun v => ?_) (fun v hv => ?_), ?_⟩
          · obtain ⟨⟩ := v
            simp [q, hE, model]
          · cases hv
          · intro z hz
            cases hz
end

/-- ⭐**The model is full.** -/
theorem full : (model σ).Full := fun _ _ t η hη => by
  obtain ⟨o, ho, -⟩ := term_full t η (fun _ => False) hη (fun _ _ _ _ _ => rq_false _ _ _)
  simp [ho]

/-! ## Strong D holds; the row at `base` fails -/

/-- ⭐**Strong D holds everywhere**: the `◇𝟙` object with the content `()` is present. -/
theorem dStrong_holds {Γ : Ctx} (η : Env (model σ)) : sat η (WFF.dStrong (σ := σ) Γ) :=
  (Model.sat_dStrong η).mpr ⟨⟨some .u, fun _ hy => by
    cases Option.some.inj hy
    exact ⟨rfl, trivial⟩⟩, (), rfl⟩

/-- D's dia onto row at `base`, in any context: at some successor, every base object there is
    some possible object's content. -/
abbrev rowBase (Γ : Ctx) : WFF σ Γ :=
  WFF.serD Γ (WFF.ontoDia (A := .base) _ (Γ.arrow_nu Γ.focus Γ.here)
    (.at (Γ.arrow_nu Γ.focus Γ.here) .base) (.dia fun _ _ => .base))

/-- ⭐**The row at `base` fails everywhere**: no possible object has the content `true`. -/
theorem row_fails {Γ : Ctx} (η : Env (model σ)) (hη : η.Fits Γ.tree) :
    ¬ sat η (rowBase (σ := σ) Γ) := fun h => h fun v hv hφ => by
  obtain ⟨p, hp, hc⟩ := Model.dia_of_sat full (hη.push Γ.good Γ.here hv) _ _ _ hφ true
  have hs : p.1 = some (p.1.get hp) := (Option.some_get hp).symm
  have hf : (p.1.get hp).getB = false := (p.2 _ hs).2 rfl
  change (p.1.get hp).getB = true at hc
  rw [hf] at hc
  cases hc

/-- The empty environment fits the root context. -/
theorem fits_root : (⟨fun _ => (), fun _ => none⟩ : Env (model σ)).Fits Ctx.root.tree := by
  refine ⟨fun _ _ _ _ => trivial, fun r T h => ?_, fun y ⟨_, h, hy⟩ => ?_⟩
  · change Tree.root.entry r = some T at h
    rw [Tree.entry_root] at h
    cases h
  · rw [(Tree.at_root h).2] at hy
    cases hy

/-- ⭐**Strong surjective D for possible objects is strictly stronger than strong D**: with D on
    and no onto flag, `dStrong → row` at `base` has no proof (any weak axioms, any injectivity
    flags). -/
theorem not_proves (hon : ∀ m k, ModalSys.onto m k = false) :
    IsEmpty (Proof σ Ctx.root [] (.imp (WFF.dStrong Ctx.root) (rowBase Ctx.root))) :=
  ⟨fun p => row_fails _ fits_root
    (Proof.sound full (laws hon) p _ fits_root (fun _ h => by cases h) (dStrong_holds _))⟩

end DStrict

end V14
