import QML.QML_v14_SubstFits
import QML.QML_v14_MoveWFF

/-!
# QML v14 — substitution

As V13's `QML_v13_Subst` (its end).  Positions stay: a substitution
`θ` from a view to another (`Subst.On`) keeps the focus and the next branch number, and fits
(`Subst.Ok`) from one tree to the other.

* ⭐**The formers keep a fitting substitution**: a new branch (`Subst.Ok.add`), an opened content
  going to its image's (`Subst.Ok.openW`), a binder's slot going to the target's slot
  (`Subst.Ok.setSlot`, `Subst.under`).
* ⭐`Tree.WfTy.subst`: a well-formed type stays well formed in the target.
* ⭐`Term.subst`, `WFF.subst`: a variable becomes its entry (`SubE.toTerm`: an address, or a
  term moved into place); `◇A`'s objects are rebuilt on the possible object the entry holds
  (`SubE.held`).  Types mention no object, so they are left alone.
* ⭐**Instantiation**: a binder's body with an entry for its slot (`WFF.instE`), with a term
  (`WFF.inst`, through `Term.ent`; an address enters as its η-expansion, `Term.eta`), or with a
  new free root (`WFF.instFresh`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Trees under the formers -/

theorem Tree.opened_add {L : Tree} {c : Pos} {f : Bool} {y : Addr}
    (h : (L.add c f).Opened y) : L.Opened y := by
  obtain ⟨p, ℓ, hp, hℓ, hy⟩ := h
  rw [Tree.at_add] at hℓ
  split_ifs at hℓ with e
  · cases hℓ
    cases hy
  · exact ⟨p, ℓ, hp, hℓ, hy⟩

theorem Tree.opened_modify {f : Layer → Layer} (hf : ∀ ℓ, (f ℓ).opened = ℓ.opened) {L : Tree}
    {p : Pos} {y : Addr} (h : (L.modify f p).Opened y) : L.Opened y := by
  obtain ⟨q, ℓ, hq, hℓ, hy⟩ := h
  rw [Tree.at_modify] at hℓ
  split_ifs at hℓ with e
  · subst e
    cases hℓ' : L.at q with
    | none => rw [hℓ'] at hℓ; cases hℓ
    | some ℓ₀ =>
        rw [hℓ'] at hℓ
        cases hℓ
        exact ⟨q, ℓ₀, hq, hℓ', by rw [hf] at hy; exact hy⟩
  · exact ⟨q, ℓ, hq, hℓ, hy⟩

theorem Tree.opened_openW {L : Tree} {y z : Addr} (h : (L.openW y).Opened z) :
    L.Opened z ∨ z = y := by
  unfold Tree.openW at h
  split at h
  · obtain ⟨q, ℓ, hq, hℓ, hz⟩ := h
    rw [Tree.at_modify] at hℓ
    split_ifs at hℓ with e
    · subst e
      cases hℓ' : L.at q with
      | none => rw [hℓ'] at hℓ; cases hℓ
      | some ℓ₀ =>
          rw [hℓ'] at hℓ
          cases hℓ
          simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz
          exact hz.imp (fun hz => ⟨q, ℓ₀, hq, hℓ', hz⟩) id
    · exact Or.inl ⟨q, ℓ, hq, hℓ, hz⟩
  · exact Or.inl h

theorem Tree.entry_openW (L : Tree) (y : Addr) (r : Root) : (L.openW y).entry r = L.entry r := by
  unfold Tree.openW
  split
  · rw [Tree.entry_eq, Tree.entry_eq, Tree.at_modify]
    split_ifs with e
    · rw [e]
      cases L.at _ with
      | none => rfl
      | some ℓ => exact Layer.entryOf_openF y ℓ r.name
    · rfl
  · rfl

theorem Tree.openW_sk (L : Tree) (y : Addr) : (L.openW y).Sk L := by
  unfold Tree.openW
  split
  · exact (Tree.sk_modify (Layer.openF y) (fun _ => rfl) _ _).2
  · exact Tree.Sk.refl L

/-- A binder's slot has the bound type. -/
theorem Tree.entry_bind_self {L : Tree} {p : Pos} (hp : L.Has p) (d : ℕ) (T : Ty) :
    (L.modify (Layer.bindF d T) p).entry ⟨p, .bnd d⟩ = some T := by
  obtain ⟨ℓ, hℓ⟩ := hp
  rw [Tree.entry_eq, Tree.at_modify, if_pos rfl, hℓ]
  change List.lookup d ((d, T) :: ℓ.slots) = some T
  have e : (d == d) = true := decide_eq_true rfl
  rw [List.lookup_cons, e]

/-- A binder's tree has the old entries and the slot. -/
theorem Tree.entry_bindF {L : Tree} {p : Pos} {d : ℕ} {T U : Ty} {r : Root}
    (hr : (L.modify (Layer.bindF d T) p).entry r = some U) :
    (r = ⟨p, .bnd d⟩ ∧ U = T) ∨ L.entry r = some U := by
  rcases Tree.entry_modify hr with hr' | ⟨ℓ, hℓ, ep, hU⟩
  · exact Or.inr hr'
  · rcases Layer.entryOf_bindF' hU with hU' | hn
    · exact Or.inr (by rw [Tree.entry_eq, ep, hℓ]; exact hU')
    · obtain ⟨q, n⟩ := r
      simp only at ep hn
      subst ep hn
      exact Or.inl ⟨rfl, Option.some.inj (hr.symm.trans (Tree.entry_bind_self ⟨ℓ, hℓ⟩ d T))⟩

/-! ## Possible objects held by entries -/

namespace SubE

/-- ⭐**What an entry of `◇A` holds**: a possible object at the position, whose contents are the
    entry's. -/
theorem Fits.held {e : SubE σ} {L : Tree} {p : Pos} {A : Ty} (h : e.Fits L p (.dia A)) :
    e.held.pos = .free p ∧ (∃ X, L.Ref e.held (.dia X)) ∧
      ∀ w, (e.proj (.dia w)).wIdx = e.held.step (.dia w) := by
  have key : ∀ {V : View} {U : Ty} (t : Term σ V U) {f : Pos → WRef} {ν : Root → Name},
      TmFits L p V U f ν (.dia A) →
      (heldTm V f ν U t).pos = .free p ∧ (∃ X, L.Ref (heldTm V f ν U t) (.dia X)) ∧
        ∀ w, (projTm V f ν U t (.dia w)).wIdx = (heldTm V f ν U t).step (.dia w) := by
    intro V U t f ν h
    cases t
    case diatm x hx _ u =>
      obtain ⟨X, hxp, hxr⟩ := hx
      have hxm : x.mapW f ν = x.move (posOf f) ν := by
        rw [← Addr.mapW_free]
        exact Addr.mapW_congr (fun q hq => h.free q hq) (fun r hr => hr.has) (V.good.ref hxr).1
      refine ⟨?_, ⟨X.move (posOf f) ν, ?_⟩, fun w => rfl⟩
      · change (x.mapW f ν).pos = _
        rw [hxm, Addr.pos_move, hxp, h.focus]
        rfl
      · change L.Ref (x.mapW f ν) _
        rw [hxm]
        exact h.moves.ref hxr
    all_goals exact absurd h.ty (fun e => by cases e)
  cases e with
  | ren w => exact ⟨h.1, ⟨A, h.2⟩, fun _ => rfl⟩
  | tm V U t f ν => exact key t h
  | body z V U t f ν => exact key t h.1
  | hide => exact h.elim

end SubE

/-! ## The formers keep a fitting substitution -/

namespace Subst

variable {θ : Subst σ} {L L' : Tree}

/-- ⭐**Into a new branch**, the same on both sides. -/
theorem Ok.add (h : θ.Ok L L') {c : Pos} (hc : ¬ L.Has c) (hc' : ¬ L'.Has c) (f : Bool) :
    θ.Ok (L.add c f) (L'.add c f) := by
  have hle := Tree.le_add hc' f
  refine ⟨h.sk.add c f, fun r T hr => (h.decl r T (Tree.entry_add hr)).mono hle,
    fun y hy => ?_⟩
  obtain ⟨X, hX, hf⟩ := h.opened y (Tree.opened_add hy)
  exact ⟨X, (Tree.le_add hc f).wit hX, hf.mono hle⟩

/-- ⭐**Opening a content**: its image is opened. -/
theorem Ok.openW (h : θ.Ok L L') {bd bd' : ℕ} (hg : L.Good bd) (hg' : L'.Good bd') {y : Addr}
    (hy : ∃ X, L.Wit y X) : θ.Ok (L.openW y) (L'.openW (θ.wit y)) := by
  have hle := Tree.le_openW L' (θ.wit y)
  refine ⟨(Tree.openW_sk L y).trans (h.sk.trans hle.sk), fun r T hr => ?_, fun z hz => ?_⟩
  · rw [Tree.entry_openW] at hr
    exact (h.decl r T hr).mono hle
  · rcases Tree.opened_openW hz with hz' | e
    · obtain ⟨X, hX, hf⟩ := h.opened z hz'
      exact ⟨X, (Tree.le_openW L y).wit hX, hf.mono hle⟩
    · subst e
      obtain ⟨X, hX⟩ := hy
      obtain ⟨q, ℓ, hq, hℓ, -⟩ := hz
      have hp : L'.Has z.pos.toPos := by
        rw [hq]
        exact h.sk.has q (Tree.has_openW (L := L) (y := z) ⟨ℓ, hℓ⟩)
      exact ⟨X, (Tree.le_openW L z).wit hX, (h.fitsW hg hg' hX).opened hp⟩

/-- ⭐**A binder's slot given an entry**: no root of the source is the slot. -/
theorem Ok.setSlot {L'' : Tree} (h : θ.Ok L L'') {bd : ℕ} (hg : L.Good bd) {p : Pos}
    (hp : L.Has p) {d : ℕ} (hd : L.SlotsBelow d) {T : Ty} {e : SubE σ}
    (he : e.Fits L'' p T) :
    (θ.set ⟨p, .bnd d⟩ e).Ok (L.modify (Layer.bindF d T) p) L'' := by
  have hle : L.Le (L.modify (Layer.bindF d T) p) :=
    Tree.le_modify fun ℓ hℓ => Layer.le_bindF (hd _ ℓ hℓ) T
  have hroot : ∀ r, L.HasRoot r → (θ.set ⟨p, .bnd d⟩ e).root r = θ.root r := fun r hr =>
    Subst.set_ne fun e' => Tree.not_hasRoot_slot hd p (e' ▸ hr)
  refine ⟨(Tree.sk_modify (Layer.bindF d T) (fun _ => rfl) L p).2.trans h.sk,
    fun r U hr => ?_, fun y hy => ?_⟩
  · rcases Tree.entry_modify hr with hr' | ⟨ℓ, hℓ, ep, hU⟩
    · rw [hroot r ⟨U, hr'⟩]
      exact h.decl r U hr'
    · rcases Layer.entryOf_bindF' hU with hU | hn
      · have hr' : L.entry r = some U := by rw [Tree.entry_eq, ep, hℓ]; exact hU
        rw [hroot r ⟨U, hr'⟩]
        exact h.decl r U hr'
      · obtain ⟨q, n⟩ := r
        simp only at ep hn
        subst ep hn
        have eU : U = T := Option.some.inj (hr.symm.trans (Tree.entry_bind_self hp d T))
        subst eU
        rw [Subst.set_self]
        exact he
  · obtain ⟨X, hX, hf⟩ := h.opened y (Tree.opened_modify (f := Layer.bindF d T) (fun _ => rfl) hy)
    have hs := hg.wit' hX
    refine ⟨X, hle.wit hX, ?_⟩
    rw [Subst.at_set (fun (e' : y.rt = ⟨p, .bnd d⟩) => Tree.not_hasRoot_slot hd p (e' ▸ hs.1.rt))]
    exact hf

/-- Under a binder: its slot goes to the target's. -/
def under (θ : Subst σ) (p : Pos) (d d' : ℕ) : Subst σ :=
  θ.set ⟨p, .bnd d⟩ (.ren (.root ⟨p, .bnd d'⟩))

/-- ⭐**Under binders on both sides.** -/
theorem Ok.bindF (h : θ.Ok L L') {bd : ℕ} (hg : L.Good bd) {p : Pos} (hp : L.Has p)
    {d d' : ℕ} (hd : L.SlotsBelow d) (hd' : L'.SlotsBelow d') (T : Ty) :
    (θ.under p d d').Ok (L.modify (Layer.bindF d T) p) (L'.modify (Layer.bindF d' T) p) := by
  have hle' : L'.Le (L'.modify (Layer.bindF d' T) p) :=
    Tree.le_modify fun ℓ hℓ => Layer.le_bindF (hd' _ ℓ hℓ) _
  exact (h.mono hle').setSlot hg hp hd ⟨rfl, Tree.entry_bind_self (h.sk.has _ hp) d' _⟩

/-- ⭐**The identity fits** into a larger tree. -/
theorem Ok.id (hle : L.Le L') {bd : ℕ} (hg : L.Good bd) : (Subst.id : Subst σ).Ok L L' := by
  refine ⟨hle.sk, fun r T hr => ?_, fun y hy => ?_⟩
  · exact ⟨rfl, hle.entry hr⟩
  · obtain ⟨X, hX⟩ := hg.wit hy
    refine ⟨X, hX, ?_⟩
    rw [Subst.at_id]
    have ⟨q, _, hq, _⟩ := hy
    refine ⟨?_, (hle.wit hX).ref (hle.opened hy)⟩
    rw [hq]
    rfl

end Subst

/-! ## Substituting well-formed types -/

/-- ⭐**A well-formed type stays well formed** in the target, at the same position.  Under `ν`
    and `◇` a fresh branch of the target is fresh in the source. -/
theorem Tree.WfTy.subst {θ : Subst σ} {L : Tree} {p : Pos} {A : Ty} (hA : L.WfTy p A) :
    ∀ {L' : Tree} {bd bd' : ℕ}, θ.Ok L L' → L.Good bd → L'.Good bd' → L.Has p →
      L'.WfTy p A := by
  induction hA with
  | base => intros; exact .base
  | unit => intros; exact .unit
  | prod _ _ ih₁ ih₂ =>
      intro _ _ _ h hg hg' hp
      exact .prod (ih₁ h hg hg' hp) (ih₂ h hg hg' hp)
  | @nu L p B hB ih =>
      intro L' bd bd' h hg hg' hp
      refine .nu fun b hb' f => ?_
      have hb : L.FreshB b := fun q hq => hb' q (h.sk.has q hq)
      have hc : ¬ L.Has (b :: p) := fun h' => hb _ h' List.mem_cons_self
      have hc' : ¬ L'.Has (b :: p) := fun h' => hb' _ h' List.mem_cons_self
      have ih' := ih b hb f (h.add hc hc' f) (hg.addF hp hb f)
        (hg'.addF (h.sk.has _ hp) hb' f) ((Tree.le_add hc f).sk.has _ hp)
      exact ih'
  | «at» ha _ ih =>
      intro _ _ _ h hg hg' _
      exact .at (h.sk.arrow ha) (ih h hg hg' (Tree.Arrow.has ha).2)
  | @dia L p A hA ih =>
      intro L' bd bd' h hg hg' hp
      refine .dia fun b hb' f => ?_
      have hb : L.FreshB b := fun q hq => hb' q (h.sk.has q hq)
      have hc : ¬ L.Has (b :: p) := fun h' => hb _ h' List.mem_cons_self
      have hc' : ¬ L'.Has (b :: p) := fun h' => hb' _ h' List.mem_cons_self
      have ih' := ih b hb f (h.add hc hc' f) (hg.addF hp hb f)
        (hg'.addF (h.sk.has _ hp) hb' f) ⟨Layer.new f, if_pos rfl⟩
      exact ih'

/-! ## Substitutions between views -/

namespace Subst

/-- ⭐**A substitution from a view to another**: the focus and the next branch number stay, and it
    fits from one tree to the other. -/
structure On (θ : Subst σ) (V W : View) : Prop where
  focus : W.focus = V.focus
  bd : W.bd = V.bd
  ok : θ.Ok V.tree W.tree

namespace On

variable {θ : Subst σ} {V W : View}

theorem c (h : θ.On V W) : W.c = V.c := by
  change W.bd :: W.focus = V.bd :: V.focus
  rw [h.focus, h.bd]

theorem not_has_c (h : θ.On V W) : ¬ W.tree.Has V.c := by
  have := W.not_has_bd W.focus
  change ¬ W.tree.Has W.c at this
  rw [h.c] at this
  exact this

theorem arrow (h : θ.On V W) {t : Pos} (ha : V.tree.Arrow V.focus t) : W.tree.Arrow W.focus t := by
  rw [h.focus]
  exact h.ok.sk.arrow ha

/-- ⭐**A typed address's entry fits** at the focus. -/
theorem fits (h : θ.On V W) {v : Addr} {T : Ty} (hv : V.Ty v T) :
    (θ.at v).Fits W.tree W.focus T := by
  rw [h.focus]
  have := h.ok.fits V.good W.good hv.2
  rw [hv.1] at this
  exact this

theorem wit (h : θ.On V W) {y : Addr} (hy : ∃ X, V.tree.Wit y X) :
    ∃ X, W.tree.Wit (θ.wit y) X :=
  hy.elim fun _ hX => (h.ok.fitsW V.good W.good hX).wit.2

/-- ⭐**The possible object an entry of `◇A` holds**, at the focus. -/
theorem held (h : θ.On V W) {x : Addr} (hx : ∃ X, V.Ty x (.dia X)) :
    ∃ X, W.Ty (θ.at x).held (.dia X) :=
  hx.elim fun _ hX =>
    let hf := (h.fits hX).held
    hf.2.1.imp fun _ hr => ⟨hf.1, hr⟩

theorem child (h : θ.On V W) : θ.On V.child W.child := by
  refine ⟨h.focus, congrArg (· + 1) h.bd, ?_⟩
  change θ.Ok (V.tree.add V.c true) (W.tree.add W.c true)
  rw [h.c]
  exact h.ok.add (V.not_has_bd _) h.not_has_c true

theorem «at» (h : θ.On V W) (t : Pos) (ht : V.tree.Has t) {t' : Pos} (e : t' = t)
    (ht' : W.tree.Has t') : θ.On (V.at t ht) (W.at t' ht') := by
  subst e
  exact ⟨rfl, h.bd, h.ok⟩

theorem openW (h : θ.On V W) (y : Addr) (hy : ∃ X, V.tree.Wit y X) {y' : Addr}
    (e : θ.wit y = y') (hy' : ∃ X, W.tree.Wit y' X) :
    θ.On (V.openW y hy) (W.openW y' hy') := by
  subst e
  exact ⟨h.focus, h.bd, h.ok.openW V.good W.good hy⟩

/-- ⭐**Into a possible object's body**, rebuilt on what the entry holds. -/
theorem diaBody (h : θ.On V W) {x : Addr} (hx : ∃ X, V.Ty x (.dia X))
    (hx' : ∃ X, W.Ty (θ.at x).held (.dia X)) :
    θ.On (V.diaBody x hx) (W.diaBody (θ.at x).held hx') := by
  have ⟨_, hX⟩ := hx
  have hf := (h.fits hX).held
  unfold View.diaBody
  refine (h.child.at V.c V.child_has_c h.c W.child_has_c).openW (V.contC x) _ ?_ _
  change ((θ.at x).proj (.dia (.free V.c))).wIdx = (θ.at x).held.step (.dia (.free W.c))
  rw [hf.2.2, h.c]

/-- ⭐**A well-formed type stays well formed.** -/
theorem wfTy (h : θ.On V W) {T : Ty} (hT : V.WfTy T) : W.WfTy T := by
  change W.tree.WfTy W.focus _
  rw [h.focus]
  exact hT.subst h.ok V.good W.good V.here

end On

end Subst

/-! ## Substituting terms -/

/-- ⭐**A base-type entry as a term**: an address, or a term moved into place. -/
def SubE.toTerm : (e : SubE σ) → {W : View} → e.Fits W.tree W.focus .base → Term σ W .base
  | .ren w, _, h => .var w h
  | .tm _ _ t _ _, _, h => h.ty ▸ Term.move ⟨h.focus, h.moves⟩ t
  | .body _ _ _ t _ _, _, h => h.1.ty ▸ Term.move ⟨h.1.focus, h.1.moves⟩ t
  | .hide, _, h => h.elim

mutual
  /-- Substituting in function applications. -/
  def Func.subst {θ : Subst σ} {V W : View} (h : θ.On V W) : {n : ℕ} → Func σ V n → Func σ W n
    | _, .F f => .F f
    | _, .eval f t => .eval (Func.subst h f) (Term.subst h t)

  /-- ⭐**Substituting terms**, their types left alone. -/
  def Term.subst {θ : Subst σ} {V W : View} (h : θ.On V W) :
      {T : Ty} → Term σ V T → Term σ W T
    | _, .var v hv => (θ.at v).toTerm (h.fits hv)
    | _, .func f => .func (Func.subst h f)
    | _, .unit => .unit
    | _, .pair t s => .pair (Term.subst h t) (Term.subst h s)
    | _, .nutm (B := B) t =>
        have e : Ty.nu (B.abst 0 W.c) = .nu (B.abst 0 V.c) := by rw [h.c]
        e ▸ .nutm (Term.subst h.child t)
    | _, .atm t ha u =>
        .atm t (h.arrow ha) (Term.subst (h.at t ha.has.2 rfl (h.arrow ha).has.2) u)
    | _, .diatm (A := A) x hx hA u =>
        have e : Ty.dia (A.abst 0 W.c) = .dia (A.abst 0 V.c) := by rw [h.c]
        have hA' : W.child.tree.WfTy W.c A := by
          rw [h.c]
          exact hA.subst h.child.ok V.child.good W.child.good V.child_has_c
        e ▸ .diatm _ (h.held hx) hA' (Term.subst (h.diaBody hx (h.held hx)) u)
end

/-! ## Substituting formulas -/

namespace Subst

/-- ⭐**A substitution from a context to another.** -/
structure OnC (θ : Subst σ) (Γ Δ : Ctx) : Prop where
  view : θ.On Γ.toView Δ.toView

namespace OnC

variable {θ : Subst σ} {Γ Δ : Ctx}

theorem nu (h : θ.OnC Γ Δ) (m : Pos) (hm : Γ.tree.Has m) (hm' : Δ.tree.Has m) :
    θ.OnC (Γ.nu m hm) (Δ.nu m hm') := by
  refine ⟨⟨h.view.focus, congrArg (· + 1) h.view.bd, ?_⟩⟩
  change θ.Ok (Γ.tree.add (Γ.bd :: m) false) (Δ.tree.add (Δ.bd :: m) false)
  rw [h.view.bd]
  refine h.view.ok.add (Γ.toView.not_has_bd m) ?_ false
  rw [← h.view.bd]
  exact Δ.toView.not_has_bd m

theorem goto (h : θ.OnC Γ Δ) (t : Pos) (ha : Γ.tree.Arrow Γ.focus t)
    (ha' : Δ.tree.Arrow Δ.focus t) : θ.OnC (Γ.goto t ha) (Δ.goto t ha') :=
  ⟨⟨rfl, h.view.bd, h.view.ok⟩⟩

theorem openW (h : θ.OnC Γ Δ) (y : Addr) (hy : ∃ X, Γ.tree.Wit y X)
    (hy' : ∃ X, Δ.tree.Wit (θ.wit y) X) : θ.OnC (Γ.openW y hy) (Δ.openW (θ.wit y) hy') :=
  ⟨h.view.openW y hy rfl hy'⟩

/-- ⭐**Under binders**: the slot goes to the target's. -/
theorem bind (h : θ.OnC Γ Δ) (T : Ty) (hT : Γ.toView.WfTy T) (hT' : Δ.toView.WfTy T) :
    (θ.under Γ.focus Γ.sd Δ.sd).OnC (Γ.bind T hT) (Δ.bind T hT') := by
  refine ⟨⟨h.view.focus, h.view.bd, ?_⟩⟩
  change Subst.Ok _ (Γ.tree.modify (Layer.bindF Γ.sd T) Γ.focus)
    (Δ.tree.modify (Layer.bindF Δ.sd T) Δ.focus)
  rw [h.view.focus]
  exact h.view.ok.bindF Γ.good Γ.here (Tree.slotsBelow_nextSlot _) (Tree.slotsBelow_nextSlot _) T

end OnC

end Subst

/-- Substituting in relation applications. -/
def Rel.subst {θ : Subst σ} {V W : View} (h : θ.On V W) : {n : ℕ} → Rel σ V n → Rel σ W n
  | _, .R r => .R r
  | _, .eval r t => .eval (Rel.subst h r) (Term.subst h t)

/-- ⭐**Substituting formulas.** -/
def WFF.subst : {Γ Δ : Ctx} → {θ : Subst σ} → θ.OnC Γ Δ → WFF σ Γ → WFF σ Δ
  | _, _, _, h, .atom r => .atom (Rel.subst h.view r)
  | _, _, _, h, .eq s t => .eq (Term.subst h.view s) (Term.subst h.view t)
  | _, _, _, _, .top => .top
  | _, _, _, _, .bot => .bot
  | _, _, _, h, .and φ ψ => .and (WFF.subst h φ) (WFF.subst h ψ)
  | _, _, _, h, .or φ ψ => .or (WFF.subst h φ) (WFF.subst h ψ)
  | _, _, _, h, .imp φ ψ => .imp (WFF.subst h φ) (WFF.subst h ψ)
  | _, Δ, _, h, .all T hT φ =>
      have hT' : Δ.toView.WfTy T := h.view.wfTy hT
      .all T hT' (WFF.subst (h.bind T _ _) φ)
  | _, Δ, _, h, .ex T hT φ =>
      have hT' : Δ.toView.WfTy T := h.view.wfTy hT
      .ex T hT' (WFF.subst (h.bind T _ _) φ)
  | _, _, _, h, .nu m hm φ =>
      .nu m (h.view.ok.sk.has m hm) (WFF.subst (h.nu m hm (h.view.ok.sk.has m hm)) φ)
  | _, _, _, h, .goto t ha φ => .goto t (h.view.arrow ha) (WFF.subst (h.goto t ha _) φ)
  | _, _, θ, h, .opn y hy φ =>
      .opn (θ.wit y) (h.view.wit hy) (WFF.subst (h.openW y hy (h.view.wit hy)) φ)

/-! ## Instantiation -/

namespace Subst

/-- ⭐**Instantiating a binder**: its slot gets the entry, every other root stays. -/
def inst (Γ : Ctx) (e : SubE σ) : Subst σ := Subst.id.set ⟨Γ.focus, .bnd Γ.sd⟩ e

/-- ⭐**Instantiation fits** into any larger tree with the same focus and next branch number. -/
theorem OnC.inst {Γ Δ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (hle : Γ.tree.Le Δ.tree)
    (hf : Δ.focus = Γ.focus) (hb : Δ.bd = Γ.bd) {e : SubE σ} (he : e.Fits Δ.tree Γ.focus T) :
    (Subst.inst Γ e).OnC (Γ.bind T hT) Δ := by
  refine ⟨⟨hf, hb, ?_⟩⟩
  exact (Ok.id hle Γ.good).setSlot Γ.good Γ.here (Tree.slotsBelow_nextSlot _) he

end Subst

/-- ⭐**A binder's body with an entry for its slot.** -/
def WFF.instE {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT)) (e : SubE σ)
    (he : e.Fits Γ.tree Γ.focus T) : WFF σ Γ :=
  WFF.subst (Subst.OnC.inst (Tree.Le.refl _) rfl rfl he) φ

/-! ## A new free root at a view's focus -/

namespace View

/-- The name of the next free root at the focus. -/
def nextEntry (V : View) : ℕ := ((V.tree.at V.focus).map (·.entries.length)).getD 0

/-- The next free root of the focus. -/
abbrev newRoot (V : View) : Root := ⟨V.focus, .free V.nextEntry⟩

theorem not_hasRoot_newRoot (V : View) : ¬ V.tree.HasRoot V.newRoot := by
  rintro ⟨T, hT⟩
  obtain ⟨ℓ, hℓ⟩ := V.here
  change (V.tree.at V.focus).bind
    (fun ℓ => ℓ.entries[((V.tree.at V.focus).map (·.entries.length)).getD 0]?) = some T at hT
  rw [hℓ] at hT
  change ℓ.entries[ℓ.entries.length]? = some T at hT
  rw [List.getElem?_eq_none (Nat.le_refl _)] at hT
  cases hT

theorem le_addEntry (V : View) (T : V14.Ty) (hT : V.WfTy T) : V.tree.Le (V.addEntry T hT).tree :=
  Tree.le_modify fun ℓ _ => ℓ.le_addE T

/-- The new free root has the given type. -/
theorem entry_addEntry (V : View) (T : V14.Ty) (hT : V.WfTy T) :
    (V.addEntry T hT).tree.entry V.newRoot = some T := by
  obtain ⟨ℓ, hℓ⟩ := V.here
  change ((V.tree.modify (Layer.addE T) V.focus).at V.focus).bind
    (fun ℓ => ℓ.entries[((V.tree.at V.focus).map (·.entries.length)).getD 0]?) = some T
  rw [Tree.at_modify, if_pos rfl, hℓ]
  exact List.getElem?_concat_length ..

/-- The entries of a view with a new free root: the new one, or old ones. -/
theorem entry_addEntry_cases (V : View) (T : V14.Ty) (hT : V.WfTy T) {r : Root} {U : V14.Ty}
    (h : (V.addEntry T hT).tree.entry r = some U) :
    (r = V.newRoot ∧ U = T) ∨ V.tree.entry r = some U := by
  rcases Tree.entry_modify h with h' | ⟨ℓ, hℓ, ep, hU⟩
  · exact Or.inr h'
  · obtain ⟨p, n⟩ := r
    simp only at ep
    subst ep
    have old : ℓ.entryOf n = some U → V.tree.entry ⟨V.focus, n⟩ = some U := fun h' => by
      rw [Tree.entry_eq]
      change (V.tree.at V.focus).bind (·.entryOf n) = some U
      rw [hℓ]
      exact h'
    cases n with
    | bnd d => exact Or.inr (old hU)
    | free k =>
        change (ℓ.entries ++ [T])[k]? = some U at hU
        by_cases hk : k < ℓ.entries.length
        · rw [List.getElem?_append_left hk] at hU
          exact Or.inr (old hU)
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hk), List.getElem?_singleton] at hU
          split_ifs at hU with h0
          cases hU
          refine Or.inl ⟨?_, rfl⟩
          have hk' : k = ℓ.entries.length := by omega
          subst hk'
          change _ = (⟨V.focus, .free (((V.tree.at V.focus).map (·.entries.length)).getD 0)⟩ :
            Root)
          rw [hℓ]
          rfl

/-- The new free root is a variable of the view with it. -/
theorem ty_newRoot (V : View) (T : V14.Ty) (hT : V.WfTy T) :
    (V.addEntry T hT).Ty (.root V.newRoot) T :=
  ⟨rfl, V.entry_addEntry T hT⟩

end View

/-- The name of the next free root at the focus. -/
def Ctx.nextEntry (Γ : Ctx) : ℕ := Γ.toView.nextEntry

/-- The next free root of the focus. -/
abbrev Ctx.newRoot (Γ : Ctx) : Root := ⟨Γ.focus, .free Γ.nextEntry⟩

theorem Ctx.not_hasRoot_newRoot (Γ : Ctx) : ¬ Γ.tree.HasRoot Γ.newRoot :=
  Γ.toView.not_hasRoot_newRoot

/-- The new free root has the given type. -/
theorem Ctx.entry_addEntry (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) :
    (Γ.addEntry T hT).tree.entry ⟨Γ.focus, .free Γ.nextEntry⟩ = some T :=
  Γ.toView.entry_addEntry T hT

/-- The entries of a context with a new free root: the new one, or old ones. -/
theorem Ctx.entry_addEntry_cases (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) {r : Root} {U : Ty}
    (h : (Γ.addEntry T hT).tree.entry r = some U) :
    (r = Γ.newRoot ∧ U = T) ∨ Γ.tree.entry r = some U :=
  Γ.toView.entry_addEntry_cases T hT h

theorem Ctx.le_addEntry (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) :
    Γ.tree.Le (Γ.addEntry T hT).tree :=
  Γ.toView.le_addEntry T hT

/-- ⭐**A binder's body with a new free root for its slot** (∀-introduction, ∃-elimination). -/
def WFF.instFresh {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT)) :
    WFF σ (Γ.addEntry T hT) :=
  WFF.subst (Subst.OnC.inst (e := .ren (.root ⟨Γ.focus, .free Γ.nextEntry⟩))
    (Γ.le_addEntry T hT) rfl rfl ⟨rfl, Γ.entry_addEntry T hT⟩) φ

/-! ## Terms' types are well formed -/

/-- A type well formed at a term's own branch, closed over it, is well formed opened at every
    fresh branch: the branch renamed. -/
theorem View.wfTy_close (V : View) {p : Pos} {B : V14.Ty} (hB : V.child.tree.WfTy p B)
    (hp : V.child.tree.Has p) {b : ℕ} (hb : V.tree.FreshB b) (f : Bool) :
    (V.tree.add (b :: V.focus) f).WfTy (upd (fun q => q) V.c (b :: V.focus) p)
      ((B.abst 0 V.c).inst 0 (b :: V.focus)) := by
  have hid := Tree.Moves.of_le (Tree.Le.refl V.tree)
  have hm := hid.addFreshB V.good hb V.here (f := true) (f' := f) (fun e => by cases e)
  have e : B.abst 0 V.c = (B.move (upd (fun q => q) V.c (b :: V.focus)) (fun r => r.name)).abst 0
      (b :: V.focus) := by
    have := hid.closeB V.good hb V.focus (f := true) (hB.supp V.child.good hp)
    rw [Ty.move_id] at this
    exact this.symm
  rw [e, Ty.inst_abst]
  exact hB.move hm V.child.good (V.good.addF V.here hb f) hp

/-- ⭐**A term's type is well formed** at its view's focus: introductions form what the type
    formers form (`diatm`'s content type by its side condition). -/
theorem Term.wfTy : ∀ {V : View} {T : Ty}, Term σ V T → V.tree.WfTy V.focus T
  | _, _, .var _ _ => .base
  | _, _, .func _ => .base
  | _, _, .unit => .unit
  | _, _, .pair s t => .prod (Term.wfTy s) (Term.wfTy t)
  | V, _, .nutm t => .nu fun b hb f => by
      have := V.wfTy_close (p := V.focus) (Term.wfTy t) V.child.here hb f
      rwa [upd_ne (V.ne_newAt V.here V.focus)] at this
  | _, _, .atm _ ha u => .at ha (Term.wfTy u)
  | V, _, .diatm _ _ hA _ => .dia fun b hb f => by
      have := V.wfTy_close hA V.child_has_c hb f
      rwa [upd_self] at this

/-- ⭐**A term as an entry**, placed where it is. -/
def Term.ent {V : View} {T : Ty} (t : Term σ V T) : SubE σ :=
  .tm V T t (fun q => .free q) (fun r => r.name)

theorem Term.ent_fits {V : View} {T : Ty} (t : Term σ V T) {L : Tree} (hle : V.tree.Le L) :
    t.ent.Fits L V.focus T :=
  ⟨fun _ _ => rfl, rfl, Tree.Moves.of_le hle, Ty.move_id T⟩

/-- ⭐**A binder's body with a term for its slot**: the quantifier rules' instantiation. -/
def WFF.inst {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT))
    (t : Term σ Γ.toView T) : WFF σ Γ :=
  φ.instE t.ent (t.ent_fits (.refl _))

end V14
