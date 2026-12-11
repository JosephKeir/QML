import QML.QML_v14_Terms
import QML.QML_v14_MoveSyn

/-!
# QML v14 — maps of trees and views

As V13's `QML_v13_MoveBase` (its second half).  `Tree.Moves ρ L L' ν`: `L'` has at `ρ p` what `L`
has at `p`, with roots renamed by `ν` and **types moved** (the one change from V13: stored types
mention positions), and going up a branch becomes a move.  Then every move becomes one, and every
typed address and possible content moves with its type moved (`Tree.Moves.ref`, `.wit`).

* ⭐`Tree.Moves.addFresh`: a new branch goes to a new branch.  Old layers' types do not mention
  the new position (they are supported by the old tree), so the updated map moves them as the
  old one did.
* `View.Moves` passes into every former: `child` (a term's `ν`), `at`, `openW`, `bind`.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys]

/-! ## Moving layers and trees -/

/-- A layer at `p`, found within a layer of the target, its types moved. -/
structure Layer.Moves (ρ : Pos → Pos) (ν : Root → Name) (p : Pos) (ℓ ℓ' : Layer) : Prop where
  entries : ∀ n T, ℓ.entries[n]? = some T →
    ∃ m, ν ⟨p, .free n⟩ = .free m ∧ ℓ'.entries[m]? = some (T.move ρ ν)
  slots : ∀ d T, ℓ.slots.lookup d = some T → ℓ'.slots.lookup d = some (T.move ρ ν)
  opened : ∀ y ∈ ℓ.opened, y.move ρ ν ∈ ℓ'.opened
  frozen : ℓ.frozen = false → ℓ'.frozen = false

/-- ⭐**A tree moved into another**: each layer found at its new place with its types moved, and
    going up a branch a move.  Bound slots keep their names. -/
structure Tree.Moves (ρ : Pos → Pos) (L L' : Tree) (ν : Root → Name) : Prop where
  layer : ∀ (p : Pos) (ℓ : Layer), L.at p = some ℓ →
    ∃ ℓ', L'.at (ρ p) = some ℓ' ∧ ℓ.Moves ρ ν p ℓ'
  up : ∀ (p : Pos) (b : ℕ), L.Has p → L.Has (b :: p) → L'.Arrow (ρ p) (ρ (b :: p))
  bnd : ∀ (p : Pos) (d : ℕ), ν ⟨p, .bnd d⟩ = .bnd d

namespace Tree.Moves

variable {ρ : Pos → Pos} {ν : Root → Name} {L L' : Tree}

theorem has (h : Tree.Moves ρ L L' ν) {p : Pos} (hp : L.Has p) : L'.Has (ρ p) :=
  hp.elim fun ℓ hℓ => (h.layer p ℓ hℓ).imp fun _ h => h.1

theorem free (h : Tree.Moves ρ L L' ν) {p : Pos} (hp : L.Free p) : L'.Free (ρ p) :=
  hp.elim fun ℓ hℓ => (h.layer p ℓ hℓ.1).imp fun _ h => ⟨h.1, h.2.frozen hℓ.2⟩

theorem arrow (h : Tree.Moves ρ L L' ν) {p q : Pos} (ha : L.Arrow p q) : L'.Arrow (ρ p) (ρ q) :=
  ha.map (fun _ => h.has) (fun _ => h.free) h.up

theorem arrowW (h : Tree.Moves ρ L L' ν) : ∀ {a b : WRef}, L.ArrowW a b →
    L'.ArrowW (a.move ρ) (b.move ρ)
  | .free _, .free _, ha => h.arrow ha
  | .free _, .bnd _, ha => ha.elim
  | .bnd _, _, ha => ha.elim

/-- ⭐**Roots' types move along.** -/
theorem entry (h : Tree.Moves ρ L L' ν) {r : Root} {T : Ty} (hr : L.entry r = some T) :
    L'.entry ⟨ρ r.pos, ν r⟩ = some (T.move ρ ν) := by
  obtain ⟨p, n | d⟩ := r
  · simp only [Tree.entry] at hr
    cases hℓ : L.at p with
    | none => rw [hℓ] at hr; cases hr
    | some ℓ =>
        rw [hℓ] at hr
        obtain ⟨ℓ', hℓ', hle⟩ := h.layer p ℓ hℓ
        simp only [Option.bind_some] at hr
        obtain ⟨m, hm, he⟩ := hle.entries n T hr
        rw [hm]
        simp only [Tree.entry, hℓ', Option.bind_some]
        exact he
  · simp only [Tree.entry] at hr
    rw [h.bnd p d]
    simp only [Tree.entry]
    cases hℓ : L.at p with
    | none => rw [hℓ] at hr; cases hr
    | some ℓ =>
        rw [hℓ] at hr
        obtain ⟨ℓ', hℓ', hle⟩ := h.layer p ℓ hℓ
        rw [hℓ']
        simp only [Option.bind_some] at hr ⊢
        exact hle.slots d T hr

theorem hasRoot (h : Tree.Moves ρ L L' ν) {r : Root} (hr : L.HasRoot r) :
    L'.HasRoot ⟨ρ r.pos, ν r⟩ :=
  hr.elim fun _ hT => ⟨_, h.entry hT⟩

theorem opened (h : Tree.Moves ρ L L' ν) {y : Addr} (hy : L.Opened y) :
    L'.Opened (y.move ρ ν) := by
  obtain ⟨p, ℓ, hp, hℓ, ho⟩ := hy
  obtain ⟨ℓ', hℓ', hm⟩ := h.layer p ℓ hℓ
  exact ⟨ρ p, ℓ', by rw [Addr.pos_move, hp]; rfl, hℓ', hm.opened y ho⟩

/-- ⭐**Typed addresses move along, their types moved.** -/
theorem ref (h : Tree.Moves ρ L L' ν) :
    ∀ {v : Addr} {T : Ty}, L.Ref v T → L'.Ref (v.move ρ ν) (T.move ρ ν)
  | .root _, _, hv => h.entry hv
  | .step _ .fst, _, ⟨B, hv⟩ => ⟨B.move ρ ν, h.ref hv⟩
  | .step _ .snd, _, ⟨A, hv⟩ => ⟨A.move ρ ν, h.ref hv⟩
  | .step v (.app (.free l)), _, ⟨B, hv, ha, e⟩ => by
      subst e
      refine ⟨B.move ρ ν, h.ref hv, ?_, Ty.inst_move ρ ν 0 l B⟩
      rw [Addr.pos_move]
      exact h.arrowW ha
  | .step _ (.app (.bnd _)), _, hv => hv.elim
  | .step v (.at _), _, hv => h.ref (v := v) hv
  | .step v (.dia (.free u)), _, ⟨A, hv, ha, e, ho⟩ => by
      subst e
      refine ⟨A.move ρ ν, h.ref hv, ?_, Ty.inst_move ρ ν 0 u A, h.opened ho⟩
      rw [Addr.pos_move]
      exact h.arrowW ha
  | .step _ (.dia (.bnd _)), _, hv => hv.elim
  | .step _ .opn, _, ⟨y, hv, ho⟩ => ⟨y.move ρ ν, h.ref hv, h.opened ho⟩

/-- ⭐**Evidence of presence moves along.** -/
theorem present (h : Tree.Moves ρ L L' ν) {y : Addr} : L.Present y → L'.Present (y.move ρ ν)
  | .inl ho => .inl (h.opened ho)
  | .inr ⟨w, B, hw⟩ => .inr ⟨w.move ρ ν, B.move ρ ν, h.ref hw⟩

/-- ⭐**Possible contents move along.** -/
theorem wit (h : Tree.Moves ρ L L' ν) :
    ∀ {y : Addr} {X : Ty}, L.Wit y X → L'.Wit (y.move ρ ν) (X.move ρ ν)
  | .step v (.dia (.free u)), _, ⟨A, hv, ha, e⟩ => by
      subst e
      refine ⟨A.move ρ ν, h.ref hv, ?_, Ty.inst_move ρ ν 0 u A⟩
      rw [Addr.pos_move]
      exact h.arrowW ha
  | .step _ (.dia (.bnd _)), _, hy => hy.elim
  | .root _, _, hy => hy.elim
  | .step _ .fst, _, hy => hy.elim
  | .step _ .snd, _, hy => hy.elim
  | .step _ (.app _), _, hy => hy.elim
  | .step _ (.at _), _, hy => hy.elim
  | .step _ .opn, _, hy => hy.elim

/-- A layer's types, moved by a map agreeing with `ρ` on the tree. -/
theorem layer_congr {bd : ℕ} (hg : L.Good bd) {ρ' : Pos → Pos} (e : ∀ q, L.Has q → ρ q = ρ' q)
    {p : Pos} {ℓ ℓ' : Layer} (hp : L.at p = some ℓ) (hm : ℓ.Moves ρ ν p ℓ') :
    ℓ.Moves ρ' ν p ℓ' := by
  have hn : ∀ r, L.HasRoot r → ρ r.pos = ρ' r.pos ∧ ν r = ν r :=
    fun r hr => ⟨e _ hr.has, rfl⟩
  refine ⟨fun n T hT => ?_, fun d T hT => ?_, fun y hy => ?_, hm.frozen⟩
  · obtain ⟨m, hm₁, hm₂⟩ := hm.entries n T hT
    have hs := hg.supp ⟨p, .free n⟩ T (by simp only [Tree.entry, hp, Option.bind_some]; exact hT)
    exact ⟨m, hm₁, by rw [← Ty.move_congr e hn hs]; exact hm₂⟩
  · have hs := hg.supp ⟨p, .bnd d⟩ T (by simp only [Tree.entry, hp, Option.bind_some]; exact hT)
    rw [← Ty.move_congr e hn hs]
    exact hm.slots d T hT
  · obtain ⟨-, X, hX⟩ := hg.opened p ℓ hp y hy
    rw [← Addr.move_congr e hn (hg.wit' hX).1]
    exact hm.opened y hy

/-- ⭐**A new branch goes to a new branch**, numbered by any fresh number. -/
theorem addFreshB (h : Tree.Moves ρ L L' ν) {bd bd' : ℕ} (hg : L.Good bd) (hb' : L'.FreshB bd')
    {m : Pos} (hm : L.Has m) {f f' : Bool} (hf : f = false → f' = false) :
    Tree.Moves (upd ρ (bd :: m) (bd' :: ρ m)) (L.add (bd :: m) f) (L'.add (bd' :: ρ m) f') ν := by
  have hc : ¬ L.Has (bd :: m) := fun h' => Nat.lt_irrefl _ (hg.boxes _ h' _ List.mem_cons_self)
  have hc' : ¬ L'.Has (bd' :: ρ m) := fun h' => hb' _ h' List.mem_cons_self
  have hold : ∀ q, L.Has q → upd ρ (bd :: m) (bd' :: ρ m) q = ρ q := fun q hq =>
    upd_ne fun e => hc (e ▸ hq)
  refine ⟨fun q ℓ hq => ?_, fun q b hq hqb => ?_, h.bnd⟩
  · rw [Tree.at_add] at hq
    split_ifs at hq with e
    · subst e
      cases hq
      rw [upd_self, Tree.at_add, if_pos rfl]
      exact ⟨_, rfl, fun _ _ h => (by cases h), fun _ _ h => (by cases h),
        fun _ h => (by cases h), hf⟩
    · obtain ⟨ℓ', hℓ', hmv⟩ := h.layer q ℓ hq
      rw [hold q ⟨ℓ, hq⟩, Tree.at_add, if_neg (fun e => hc' (by rw [← e]; exact ⟨ℓ', hℓ'⟩))]
      exact ⟨ℓ', hℓ', layer_congr hg (fun q hq => (hold q hq).symm) hq hmv⟩
  · have hle' := Tree.le_add hc' f'
    rcases Tree.has_add hqb with e | hqb
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      rw [upd_self, hold _ hm]
      exact .up (hle'.sk.has _ (h.has hm)) ⟨Layer.new f', if_pos rfl⟩
    · rcases Tree.has_add hq with rfl | hq
      · exact absurd (hg.boxes _ hqb bd (List.mem_cons_of_mem _ List.mem_cons_self))
          (Nat.lt_irrefl _)
      · rw [hold _ hqb, hold _ hq]
        exact hle'.sk.arrow (h.up q b hq hqb)

/-- A new branch goes to the next new branch. -/
theorem addFresh (h : Tree.Moves ρ L L' ν) {bd bd' : ℕ} (hg : L.Good bd) (hg' : L'.Good bd')
    {m : Pos} (hm : L.Has m) {f f' : Bool} (hf : f = false → f' = false) :
    Tree.Moves (upd ρ (bd :: m) (bd' :: ρ m)) (L.add (bd :: m) f) (L'.add (bd' :: ρ m) f') ν :=
  h.addFreshB hg (hg'.freshB (Nat.le_refl _)) hm hf

/-- A change of one layer, and of its image. -/
theorem modify (h : Tree.Moves ρ L L' ν) (p : Pos) {f f' : Layer → Layer}
    (hk : ∀ ℓ, (f ℓ).frozen = ℓ.frozen) (hk' : ∀ ℓ, (f' ℓ).frozen = ℓ.frozen)
    (hf : ∀ ℓ ℓ' : Layer, L.at p = some ℓ → ℓ.Moves ρ ν p ℓ' → (f ℓ).Moves ρ ν p (f' ℓ'))
    (hg : ∀ (q : Pos) (ℓ ℓ' : Layer), L.at q = some ℓ → ℓ.Moves ρ ν q ℓ' →
      ℓ.Moves ρ ν q (f' ℓ')) :
    Tree.Moves ρ (L.modify f p) (L'.modify f' (ρ p)) ν := by
  have hs := (Tree.sk_modify f hk L p).2
  have hs' := (Tree.sk_modify f' hk' L' (ρ p)).1
  refine ⟨fun q ℓ hq => ?_, fun q b hq hb => hs'.arrow (h.up q b (hs.has q hq) (hs.has _ hb)),
    h.bnd⟩
  rw [Tree.at_modify] at hq ⊢
  by_cases e : q = p
  · subst e
    rw [if_pos rfl] at hq ⊢
    cases hℓ : L.at q with
    | none => rw [hℓ] at hq; cases hq
    | some ℓ₀ =>
        rw [hℓ] at hq
        cases hq
        obtain ⟨ℓ', hℓ', hm⟩ := h.layer q ℓ₀ hℓ
        rw [hℓ']
        exact ⟨_, rfl, hf _ _ hℓ hm⟩
  · rw [if_neg e] at hq
    obtain ⟨ℓ', hℓ', hm⟩ := h.layer q ℓ hq
    split_ifs with e'
    · rw [← e', hℓ']; exact ⟨_, rfl, hg q _ _ hq hm⟩
    · exact ⟨ℓ', hℓ', hm⟩

/-- ⭐**Into `◇⁰`**: a content opened, and its image. -/
theorem openW (h : Tree.Moves ρ L L' ν) (y : Addr) :
    Tree.Moves ρ (L.openW y) (L'.openW (y.move ρ ν)) ν := by
  unfold Tree.openW
  rw [Addr.pos_move]
  cases hp : y.pos with
  | bnd _ => exact h
  | free q =>
      exact h.modify q (fun _ => rfl) (fun _ => rfl) (fun _ _ _ hm =>
        ⟨hm.entries, hm.slots, fun z hz => by
          simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz ⊢
          exact hz.imp (hm.opened z) fun e => by rw [e], hm.frozen⟩)
        fun _ _ _ _ hm => ⟨hm.entries, hm.slots, fun z hz => by
          simp only [Layer.openF, List.mem_append, List.mem_singleton]
          exact Or.inl (hm.opened z hz), hm.frozen⟩

/-- Under a binder: a slot at `p`, and its image with its type moved. -/
theorem bind (h : Tree.Moves ρ L L' ν) (p : Pos) {d : ℕ} (hd : L.SlotsBelow d) (T : Ty) :
    Tree.Moves ρ (L.modify (Layer.bindF d T) p) (L'.modify (Layer.bindF d (T.move ρ ν)) (ρ p))
      ν := by
  refine h.modify p (fun _ => rfl) (fun _ => rfl) (fun _ _ _ hm =>
    ⟨hm.entries, fun e U he => ?_, hm.opened, hm.frozen⟩)
    fun q ℓ _ hq hm => ⟨hm.entries, fun e U he => ?_, hm.opened, hm.frozen⟩
  · simp only [Layer.bindF, List.lookup_cons] at he ⊢
    rcases Nat.decEq e d with hb | hb
    · have hb' : (e == d) = false := beq_false_of_ne hb
      simp only [hb'] at he ⊢
      exact hm.slots e U he
    · subst hb
      have hb' : (e == e) = true := beq_iff_eq.mpr rfl
      simp only [hb', Option.some.injEq] at he ⊢
      rw [he]
  · simp only [Layer.bindF, List.lookup_cons]
    rcases Nat.decEq e d with hb | hb
    · simp only [beq_false_of_ne hb]
      exact hm.slots e U he
    · subst hb
      obtain ⟨s, hs, hse⟩ := lookup_some_mem he
      exact absurd (hse ▸ hd q ℓ hq s hs) (Nat.lt_irrefl _)

end Tree.Moves

/-! ## Moving views -/

/-- ⭐**A view moved into another.** -/
structure View.Moves (ρ : Pos → Pos) (V V' : View) (ν : Root → Name) : Prop where
  focus : V'.focus = ρ V.focus
  tree : Tree.Moves ρ V.tree V'.tree ν

namespace View.Moves

variable {ρ : Pos → Pos} {ν : Root → Name} {V V' : View}

theorem ty (h : V.Moves ρ V' ν) {v : Addr} {T : V14.Ty} (hv : V.Ty v T) :
    V'.Ty (v.move ρ ν) (T.move ρ ν) :=
  ⟨by rw [Addr.pos_move, hv.1, h.focus]; rfl, h.tree.ref hv.2⟩

/-- ⭐**Into a term's `ν`**: the new branch goes to the new one. -/
theorem child (h : V.Moves ρ V' ν) : V.child.Moves (upd ρ V.c V'.c) V'.child ν := by
  refine ⟨?_, ?_⟩
  · change V'.focus = upd ρ V.c V'.c V.focus
    rw [upd_ne (V.ne_newAt V.here _), h.focus]
  · have := h.tree.addFresh V.good V'.good V.here (f := true) (f' := true) (fun e => e)
    rw [← h.focus] at this
    exact this

theorem «at» (h : V.Moves ρ V' ν) (t : Pos) (ht : V.tree.Has t) (ht' : V'.tree.Has (ρ t)) :
    (V.at t ht).Moves ρ (V'.at (ρ t) ht') ν := ⟨rfl, h.tree⟩

theorem openW (h : V.Moves ρ V' ν) (y : Addr) (hy : ∃ X, V.tree.Wit y X)
    (hy' : ∃ X, V'.tree.Wit (y.move ρ ν) X) :
    (V.openW y hy).Moves ρ (V'.openW (y.move ρ ν) hy') ν := ⟨h.focus, h.tree.openW y⟩

theorem bind (h : V.Moves ρ V' ν) {d : ℕ} (hd : V.tree.SlotsBelow d) (hd' : V'.tree.SlotsBelow d)
    (T : V14.Ty) (hT : V.WfTy T) (hT' : V'.WfTy (T.move ρ ν)) :
    (V.bind d hd T hT).Moves ρ (V'.bind d hd' (T.move ρ ν) hT') ν := by
  refine ⟨h.focus, ?_⟩
  change Tree.Moves ρ (V.tree.modify _ V.focus) (V'.tree.modify _ V'.focus) ν
  rw [h.focus]
  exact h.tree.bind V.focus hd T

end View.Moves

end V14
