import QML.QML_v14_Strengthen

/-!
# QML v14 — linear trees: the stacked fragment

`docs/v14-plan.md` §7.2p, the packing route, for the weak systems with B and 5 off.  The fragment
is what the stacked language can write:
* ⭐**Stacked types** (`Ty.Stk`): base, unit, products, `□A = ν.@▢0 A` and `◇A` whose content
  type does not read the extent.  They mention no position, so they are well formed everywhere.
* ⭐**Stacked formulas** (`WFF.Stk`): every `ν` a box (`ν` at the focus, its body a `goto` to the
  new branch), no other `goto`, every `◇⁰` at the focus, quantified types stacked.

⭐**With stacked roots every address is a chain of moves** (`Addr.chain`): an address lands where
its last `at`/`dia` step leads, and every position it mentions is on the way there.  An unstacked
root breaks this: with `r : ν.ν.@▢0 base` held at `a`, `r.app s .app p .at p` is a base address at
`p` that mentions `s`, a sibling of `p`.  So terms and stacked formulas over a tree with stacked
roots stay within the path to their place (`Term.within_of`, `WFF.within_of`): they avoid every
region upward-closed and rooted in the tree that misses the place.

Metatheory: classical where convenient; not part of the proof library.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Stacked types -/

/-- ⭐**Stacked types**: built by products, `□` and `◇` (whose content type does not read the
    extent) from the base type and the unit. -/
inductive Ty.Stk : Ty → Prop
  | base : Ty.Stk .base
  | unit : Ty.Stk .unit
  | prod {A B : Ty} : A.Stk → B.Stk → (Ty.prod A B).Stk
  | box {A : Ty} : A.Stk → (Ty.nu (.at (.bnd 0) (A.shift 0))).Stk
  | dia {A : Ty} : A.Stk → (Ty.dia (A.shift 0)).Stk

namespace Ty.Stk

/-- ⭐**A stacked type is closed**: shifting and opening leave it alone. -/
theorem closed {A : Ty} (h : A.Stk) : (∀ k, A.shift k = A) ∧ (∀ k p, A.inst k p = A) := by
  induction h with
  | base => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | unit => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | prod _ _ ih₁ ih₂ =>
      exact ⟨fun k => by simp only [Ty.shift, ih₁.1, ih₂.1],
        fun k p => by simp only [Ty.inst, ih₁.2, ih₂.2]⟩
  | box _ ih =>
      refine ⟨fun k => ?_, fun k p => ?_⟩
      · simp only [Ty.shift, WRef.shift, ih.1]
        rfl
      · simp only [Ty.inst, WRef.inst, ih.1, ih.2]
        rfl
  | dia _ ih =>
      exact ⟨fun k => by simp only [Ty.shift, ih.1], fun k p => by simp only [Ty.inst, ih.1, ih.2]⟩

theorem shift_eq {A : Ty} (h : A.Stk) (k : ℕ) : A.shift k = A := h.closed.1 k

/-- ⭐**A stacked type mentions no position.** -/
theorem supp {A : Ty} (h : A.Stk) : ∀ (P : Pos → Prop) (Q : Root → Prop) (k : ℕ), A.Supp P Q k := by
  induction h with
  | base => intros; trivial
  | unit => intros; trivial
  | prod _ _ ih₁ ih₂ => intro P Q k; exact ⟨ih₁ P Q k, ih₂ P Q k⟩
  | box h ih =>
      intro P Q k
      refine ⟨Nat.succ_pos k, ?_⟩
      rw [h.shift_eq]
      exact ih P Q (k + 1)
  | dia h ih =>
      intro P Q k
      change (Ty.shift 0 _).Supp P Q (k + 1)
      rw [h.shift_eq]
      exact ih P Q (k + 1)

/-- ⭐**A stacked type is well formed everywhere.** -/
theorem wfTy {A : Ty} (h : A.Stk) : ∀ {L : Tree} {p : Pos}, L.Has p → L.WfTy p A := by
  induction h with
  | base => intros; exact .base
  | unit => intros; exact .unit
  | prod _ _ ih₁ ih₂ => intro _ _ hp; exact .prod (ih₁ hp) (ih₂ hp)
  | @box A h ih =>
      intro L p hp
      refine .nu fun b hb f => ?_
      have hn : ¬ L.Has (b :: p) := fun h' => hb _ h' List.mem_cons_self
      have hc : (L.add (b :: p) f).Has (b :: p) := ⟨_, if_pos rfl⟩
      have e : (Ty.at (.bnd 0) (A.shift 0)).inst 0 (b :: p) = .at (.free (b :: p)) A := by
        simp only [Ty.inst, WRef.inst, h.shift_eq, h.closed.2]
        rfl
      rw [e]
      exact .at (.up ((Tree.le_add hn f).sk.has _ hp) hc) (ih hc)
  | dia h ih =>
      intro L p hp
      refine .dia fun b hb f => ?_
      change (L.add (b :: p) f).WfTy (b :: p) ((Ty.shift 0 _).inst 0 (b :: p))
      rw [h.shift_eq, h.closed.2]
      exact ih ⟨_, if_pos rfl⟩

end Ty.Stk

/-! ## Stacked roots -/

/-- ⭐**Every root of the tree has a stacked type.** -/
def Tree.StkRoots (L : Tree) : Prop := ∀ r T, L.entry r = some T → T.Stk

namespace Tree.StkRoots

variable {L : Tree}

theorem add (h : L.StkRoots) (p : Pos) (f : Bool) : (L.add p f).StkRoots :=
  fun _ _ hr => h _ _ (Tree.entry_add hr)

theorem openW (h : L.StkRoots) (y : Addr) : (L.openW y).StkRoots :=
  fun r T hr => h r T (by rw [Tree.entry_openW] at hr; exact hr)

theorem bindF (h : L.StkRoots) {d : ℕ} {T : Ty} (hT : T.Stk) (p : Pos) :
    (L.modify (Layer.bindF d T) p).StkRoots := fun r U hr => by
  rcases Tree.entry_bindF hr with ⟨-, rfl⟩ | hr
  · exact hT
  · exact h r U hr

theorem addE (h : L.StkRoots) {T : Ty} (hT : T.Stk) (p : Pos) :
    (L.modify (Layer.addE T) p).StkRoots := fun r U hr => by
  rcases Tree.entry_modify hr with hr | ⟨ℓ, hℓ, ep, hU⟩
  · exact h r U hr
  · rcases Layer.entryOf_addE hU with hU | rfl
    · exact h r U (by rw [Tree.entry_eq, ep, hℓ]; exact hU)
    · exact hT

end Tree.StkRoots

/-! ## Regions -/

/-- ⭐**A region of a tree**: closed upwards, and rooted in the tree (each of its positions
    extends one of the tree's in it). -/
structure Region (R : Pos → Prop) (L : Tree) : Prop where
  up : ∀ b p, R p → R (b :: p)
  rooted : ∀ p, R p → ∃ q, L.Has q ∧ R q ∧ q <:+ p

namespace Region

variable {R : Pos → Prop} {L : Tree}

theorem up_suffix (h : Region R L) {p q : Pos} (hp : R p) (hq : p <:+ q) : R q := by
  obtain ⟨l, rfl⟩ := hq
  induction l with
  | nil => exact hp
  | cons b l ih => exact h.up b _ ih

/-- Outside the region, so is the path below. -/
theorem not_suffix (h : Region R L) {p q : Pos} (hp : ¬ R p) (hq : q <:+ p) : ¬ R q :=
  fun e => hp (h.up_suffix e hq)

/-- A new branch of a position outside the region is outside it. -/
theorem not_new (h : Region R L) {b : ℕ} {p : Pos} (hp : ¬ R p) (hc : ¬ L.Has (b :: p)) :
    ¬ R (b :: p) := fun e => by
  obtain ⟨q, hq, hR, hs⟩ := h.rooted _ e
  rcases List.suffix_cons_iff.mp hs with rfl | hs
  · exact hc hq
  · exact hp (h.up_suffix hR hs)

/-- A region of a tree is one of any tree with its positions. -/
theorem mono (h : Region R L) {L' : Tree} (hle : ∀ q, L.Has q → L'.Has q) : Region R L' :=
  ⟨h.up, fun p hp => (h.rooted p hp).imp fun _ ⟨hq, hR, hs⟩ => ⟨hle _ hq, hR, hs⟩⟩

end Region

/-- Support on the path below `p`, outside a region that misses `p`. -/
theorem Addr.Supp.avoid {R : Pos → Prop} {L : Tree} (hR : Region R L) {p : Pos} (hp : ¬ R p)
    {v : Addr} (h : v.Supp (· <:+ p) (fun r => r.pos <:+ p)) :
    v.Supp (Avoid R) (fun r => Avoid R r.pos) :=
  h.mono (fun _ hq => hR.not_suffix hp hq) (fun _ hq => hR.not_suffix hp hq)

/-- A body closed over a position outside the region avoids the region. -/
theorem Ty.Supp.of_abst {R : Pos → Prop} {c : Pos} (hc : ¬ R c) {B : Ty}
    (h : (B.abst 0 c).Supp (Avoid R) (fun _ => True) 1) : B.Supp (Avoid R) (fun _ => True) 0 := by
  have := Ty.Supp.inst (P := fun q => Avoid R q ∨ q = c) (l := c) (k := 0) (j := 0) (.inr rfl)
    (Nat.le_refl 0) (h.mono (fun _ h => .inl h) (fun _ h => h) (Nat.le_refl _))
  rw [Ty.inst_abst] at this
  exact this.mono (fun q h => h.elim id (fun e => e ▸ hc)) (fun _ h => h) (Nat.le_refl _)

/-! ## Addresses are chains -/

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-- ⭐⭐**With stacked roots an address is a chain of moves**: of stacked type, everything it
    mentions is on the way to where it lives; just after an `app l` step (type `@l A`), on the way
    there or `l`. -/
theorem Addr.chain {L : Tree} (hS : L.StkRoots) : ∀ {v : Addr} {T : Ty}, L.Ref v T →
    (T.Stk ∧ v.Supp (· <:+ v.pos) (fun r => r.pos <:+ v.pos)) ∨
    (∃ l A, T = .at (.free l) A ∧ A.Stk ∧ v.pos <:+ l ∧
      v.Supp (fun q => q <:+ v.pos ∨ q = l) (fun r => r.pos <:+ v.pos))
  | .root r, T, hv => .inl ⟨hS r T hv, List.suffix_refl _⟩
  | .step v .fst, T, ⟨B, hv⟩ => by
      rcases Addr.chain hS hv with ⟨hst, hs⟩ | ⟨_, _, e, _⟩
      · cases hst with
        | prod hA _ => exact .inl ⟨hA, hs, trivial⟩
      · cases e
  | .step v .snd, T, ⟨A, hv⟩ => by
      rcases Addr.chain hS hv with ⟨hst, hs⟩ | ⟨_, _, e, _⟩
      · cases hst with
        | prod _ hB' => exact .inl ⟨hB', hs, trivial⟩
      · cases e
  | .step v (.app l), T, ⟨B, hv, ha, e⟩ => by
      rcases Addr.chain hS hv with ⟨hst, hs⟩ | ⟨_, _, e', _⟩
      · cases hst with
        | box hA =>
            subst e
            refine .inr ⟨l, _, ?_, hA, ha.suffix hB h5, ?_⟩
            · simp only [Ty.inst, WRef.inst, Ty.inst_shift]
              rfl
            · exact ⟨hs.mono (fun _ h => .inl h) (fun _ h => h), .inr rfl⟩
      · cases e'
  | .step v (.at u), T, hv => by
      rcases Addr.chain hS (v := v) (T := .at (.free u) T) hv with ⟨hst, _⟩ | ⟨l, A, e, hA, hl, hs⟩
      · cases hst
      · injection e with e₁ e₂
        injection e₁ with e₁
        subst e₁ e₂
        refine .inl ⟨hA, ?_, List.suffix_refl _⟩
        exact hs.mono (fun _ h => h.elim (fun h => h.trans hl) (fun e => e ▸ List.suffix_refl _))
          (fun _ h => h.trans hl)
  | .step v (.dia u), T, ⟨A, hv, ha, e, _⟩ => by
      rcases Addr.chain hS hv with ⟨hst, hs⟩ | ⟨_, _, e', _⟩
      · cases hst with
        | dia hA =>
            subst e
            have hu := ha.suffix hB h5
            refine .inl ⟨by rw [Ty.inst_shift]; exact hA, ?_, List.suffix_refl _⟩
            exact hs.mono (fun _ h => h.trans hu) (fun _ h => h.trans hu)
      · cases e'

/-- A base address at a place mentions only that place's path. -/
theorem Addr.chain_base {L : Tree} (hS : L.StkRoots) {v : Addr} (hv : L.Ref v .base) :
    v.Supp (· <:+ v.pos) (fun r => r.pos <:+ v.pos) := by
  rcases Addr.chain hB h5 hS hv with ⟨_, hs⟩ | ⟨_, _, e, _⟩
  · exact hs
  · cases e

/-- A possible object mentions only its place's path. -/
theorem Addr.chain_dia {L : Tree} (hS : L.StkRoots) {v : Addr} {X : Ty} (hv : L.Ref v (.dia X)) :
    v.Supp (· <:+ v.pos) (fun r => r.pos <:+ v.pos) := by
  rcases Addr.chain hB h5 hS hv with ⟨_, hs⟩ | ⟨_, _, e, _⟩
  · exact hs
  · cases e

/-- A possible content mentions only its place's path. -/
theorem Addr.chain_wit {L : Tree} (hS : L.StkRoots) :
    ∀ {y : Addr} {X : Ty}, L.Wit y X → y.Supp (· <:+ y.pos) (fun r => r.pos <:+ y.pos)
  | .step v (.dia u), _, ⟨_, hv, ha, _⟩ => by
      have hu := ha.suffix hB h5
      exact ⟨(Addr.chain_dia hB h5 hS hv).mono (fun _ h => h.trans hu) (fun _ h => h.trans hu),
        List.suffix_refl _⟩
  | .root _, _, hy => hy.elim
  | .step _ .fst, _, hy => hy.elim
  | .step _ .snd, _, hy => hy.elim
  | .step _ (.app _), _, hy => hy.elim
  | .step _ (.at _), _, hy => hy.elim

/-! ## Terms stay within the path -/

mutual
  /-- Applications over a tree with stacked roots avoid a region missing the focus. -/
  theorem Func.within_of {R : Pos → Prop} : {V : View} → {n : ℕ} → (f : Func σ V n) →
      V.tree.StkRoots → Region R V.tree → ¬ R V.focus → Func.Within R f
    | _, _, .F _, _, _, _ => trivial
    | _, _, .eval f t, hS, hR, hf =>
        ⟨Func.within_of f hS hR hf, Term.within_of t hS hR hf trivial⟩

  /-- ⭐⭐**Terms over a tree with stacked roots stay within the path** to their focus (and their
      own branches): they avoid every region missing the focus that their type avoids. -/
  theorem Term.within_of {R : Pos → Prop} : {V : View} → {T : Ty} → (t : Term σ V T) →
      V.tree.StkRoots → Region R V.tree → ¬ R V.focus →
      T.Supp (Avoid R) (fun _ => True) 0 → Term.Within R t
    | _, _, .var v hv, hS, hR, hf, _ =>
        (Addr.chain_base hB h5 hS hv.2).avoid hR (hv.1 ▸ hf)
    | _, _, .func f, hS, hR, hf, _ => Func.within_of f hS hR hf
    | _, _, .unit, _, _, _, _ => trivial
    | _, _, .pair t s, hS, hR, hf, hT =>
        ⟨Term.within_of t hS hR hf hT.1, Term.within_of s hS hR hf hT.2⟩
    | V, _, .nutm t, hS, hR, hf, hT =>
        have hc : ¬ R V.c := hR.not_new hf (V.not_has_bd _)
        Term.within_of t (hS.add _ _) (hR.mono fun _ => V.tree_child.sk.has _) hf
          (Ty.Supp.of_abst hc hT)
    | _, _, .atm _ _ u, hS, hR, _, hT => ⟨hT.1, Term.within_of u hS hR hT.1 hT.2⟩
    | V, _, .diatm x hx _ u, hS, hR, hf, hT =>
        have hc : ¬ R V.c := hR.not_new hf (V.not_has_bd _)
        have hx' : x.Supp (Avoid R) (fun r => Avoid R r.pos) := by
          obtain ⟨X, hxp, hxr⟩ := hx
          exact (Addr.chain_dia hB h5 hS hxr).avoid hR (hxp ▸ hf)
        ⟨hx', Ty.Supp.of_abst hc hT,
          Term.within_of u ((hS.add _ _).openW _)
            (hR.mono fun _ h => Tree.has_modify_iff.mpr (V.tree_child.sk.has _ h)) hc
            (Ty.Supp.of_abst hc hT)⟩
end

/-! ## Stacked formulas -/

/-- ⭐**Stacked formulas**: every `ν` a box (at the focus, its body a `goto` to the new branch),
    no other `goto`, every `◇⁰` at the focus, quantified types stacked. -/
def WFF.Stk : {Γ : Ctx} → WFF σ Γ → Prop
  | _, .atom _ => True
  | _, .eq _ _ => True
  | _, .top => True
  | _, .bot => True
  | _, .and φ ψ => WFF.Stk φ ∧ WFF.Stk ψ
  | _, .or φ ψ => WFF.Stk φ ∧ WFF.Stk ψ
  | _, .imp φ ψ => WFF.Stk φ ∧ WFF.Stk ψ
  | _, .all T _ φ => T.Stk ∧ WFF.Stk φ
  | _, .ex T _ φ => T.Stk ∧ WFF.Stk φ
  | Γ, .nu m _ (.goto t _ ψ) => m = Γ.focus ∧ t = Γ.newAt m ∧ WFF.Stk ψ
  | _, .nu _ _ _ => False
  | _, .goto _ _ _ => False
  | Γ, .opn y _ φ => y.pos = Γ.focus ∧ WFF.Stk φ

/-- Relations over a tree with stacked roots avoid a region missing the focus. -/
theorem Rel.within_of {R : Pos → Prop} {V : View} (hS : V.tree.StkRoots) (hR : Region R V.tree)
    (hf : ¬ R V.focus) : ∀ {n : ℕ} (ρ : Rel σ V n), Rel.Within R ρ
  | _, .R _ => by rw [Rel.Within]; trivial
  | _, .eval ρ t => by
      rw [Rel.Within]
      exact ⟨Rel.within_of hS hR hf ρ, Term.within_of hB h5 t hS hR hf trivial⟩

/-- ⭐⭐**Stacked formulas over a tree with stacked roots stay within the path** to their focus:
    they avoid every region missing the focus. -/
theorem WFF.within_of {R : Pos → Prop} : {Γ : Ctx} → (φ : WFF σ Γ) → φ.Stk →
    Γ.tree.StkRoots → Region R Γ.tree → ¬ R Γ.focus → φ.Within R
  | _, .atom ρ, _, hS, hR, hf => Rel.within_of hB h5 hS hR hf ρ
  | _, .eq s t, _, hS, hR, hf =>
      ⟨Term.within_of hB h5 s hS hR hf trivial, Term.within_of hB h5 t hS hR hf trivial⟩
  | _, .top, _, _, _, _ => trivial
  | _, .bot, _, _, _, _ => trivial
  | _, .and φ ψ, h, hS, hR, hf =>
      ⟨WFF.within_of φ h.1 hS hR hf, WFF.within_of ψ h.2 hS hR hf⟩
  | _, .or φ ψ, h, hS, hR, hf =>
      ⟨WFF.within_of φ h.1 hS hR hf, WFF.within_of ψ h.2 hS hR hf⟩
  | _, .imp φ ψ, h, hS, hR, hf =>
      ⟨WFF.within_of φ h.1 hS hR hf, WFF.within_of ψ h.2 hS hR hf⟩
  | _, .all T _ φ, h, hS, hR, hf =>
      ⟨h.1.supp _ _ 0, WFF.within_of φ h.2 (hS.bindF h.1 _)
        (hR.mono fun _ h => Tree.has_modify_iff.mpr h) hf⟩
  | _, .ex T _ φ, h, hS, hR, hf =>
      ⟨h.1.supp _ _ 0, WFF.within_of φ h.2 (hS.bindF h.1 _)
        (hR.mono fun _ h => Tree.has_modify_iff.mpr h) hf⟩
  | Γ, .nu m hm (.goto t _ ψ), h, hS, hR, hf => by
      have hm' : ¬ R m := h.1 ▸ hf
      have hc : ¬ R t := by
        rw [h.2.1]
        exact hR.not_new hm' (Γ.toView.not_has_bd _)
      exact ⟨hm', hc, WFF.within_of ψ h.2.2 (hS.add _ _)
        (hR.mono fun _ => (Γ.inc_nu _ hm).tree.sk.has _) hc⟩
  | _, .opn y hy φ, h, hS, hR, hf =>
      ⟨hy.elim fun _ hX => (Addr.chain_wit hB h5 hS hX).avoid hR (h.1 ▸ hf),
        WFF.within_of φ h.2 (hS.openW _) (hR.mono fun _ h => Tree.has_modify_iff.mpr h) hf⟩

end V14
