import QML.QML_v13_Mono

/-!
# QML v13 — maps of positions, and moving views

Spec §5.17.  `□φ`'s body `φ` sits up a new branch.  Along a move to `l` it is read there instead:
its new position is sent to `l`, and every other one stays (`upd`).

* `VarSymb.move ρ ν`: an address, with each position it passes through sent along `ρ`, and its
  root renamed by `ν` (by default keeping its name).  A map with a renaming can merge layers
  (spec §5.19, step 3); a move is the case that renames nothing.
* ⭐`View.Moves ρ V V'`: `V'` has at `ρ p` everything that `V` has at `p`, and going up a branch
  becomes a move.  Then every move becomes one (`Tree.Arrow.map`).  `Ctx.Moves` also sends the past
  along. Both pass through every former; the new position goes to the new one.
* ⭐`Ctx.push_moves`: `□`'s body, along any move.
-/

namespace V13

set_option linter.unusedSectionVars false

/-! ## Moving addresses -/

/-- A map of positions, changed at one of them. -/
def upd (ρ : Pos → Pos) (a b : Pos) : Pos → Pos := fun p => if p = a then b else ρ p

theorem upd_self (ρ : Pos → Pos) (a b : Pos) : upd ρ a b a = b := if_pos rfl

theorem upd_ne {ρ : Pos → Pos} {a b p : Pos} (h : p ≠ a) : upd ρ a b p = ρ p := if_neg h

/-- A step, moved. -/
def Step.move (ρ : Pos → Pos) : Step → Step
  | .fst => .fst
  | .snd => .snd
  | .box l => .box (ρ l)
  | .dia l => .dia (ρ l)

/-- ⭐**An address, moved**, its root renamed by `ν`. -/
def VarSymb.move (ρ : Pos → Pos) (ν : Root → Name := fun r => r.name) : VarSymb → VarSymb
  | .root r => .root ⟨ρ r.pos, ν r⟩
  | .step v s => .step (v.move ρ ν) (s.move ρ)

/-- ⭐**A moved address lives where its position goes.** -/
theorem VarSymb.pos_move {ν : Root → Name} (ρ : Pos → Pos) :
    ∀ v : VarSymb, (v.move ρ ν).pos = ρ v.pos
  | .root _ => rfl
  | .step v .fst => VarSymb.pos_move ρ v
  | .step v .snd => VarSymb.pos_move ρ v
  | .step _ (.box _) => rfl
  | .step _ (.dia _) => rfl

theorem VarSymb.base_move {ν : Root → Name} (ρ : Pos → Pos) :
    ∀ v : VarSymb, (v.move ρ ν).base = ρ v.base
  | .root _ => rfl
  | .step v _ => v.pos_move ρ

/-- A moved address depends on where its positions go. -/
theorem VarSymb.move_congr {ρ ρ' : Pos → Pos} {ν : Root → Name} :
    ∀ {v : VarSymb}, v.All (fun p => ρ p = ρ' p) → v.move ρ ν = v.move ρ' ν
  | .root r, h => by simp only [VarSymb.move]; rw [show ρ r.pos = ρ' r.pos from h]
  | .step v s, h => by
      simp only [VarSymb.move]
      rw [VarSymb.move_congr h.1]
      cases s with
      | fst => rfl
      | snd => rfl
      | box l => simp only [Step.move]; rw [show ρ l = ρ' l from h.2]
      | dia l => simp only [Step.move]; rw [show ρ l = ρ' l from h.2]

theorem VarSymb.move_self : ∀ v : VarSymb, v.move (fun p => p) = v
  | .root _ => rfl
  | .step v s => by
      simp only [VarSymb.move]
      rw [VarSymb.move_self v]
      cases s <;> rfl

theorem VarSymb.move_id {ρ : Pos → Pos} {v : VarSymb} (h : v.All (fun p => ρ p = p)) :
    v.move ρ = v := (VarSymb.move_congr h).trans v.move_self

theorem VarSymb.move_move (ρ ρ' : Pos → Pos) : ∀ v : VarSymb,
    (v.move ρ).move ρ' = v.move fun p => ρ' (ρ p)
  | .root _ => rfl
  | .step v s => by
      simp only [VarSymb.move]
      rw [VarSymb.move_move ρ ρ' v]
      cases s <;> rfl

/-- Two maps with renamings, in turn. -/
theorem VarSymb.move_move' (ρ ρ' : Pos → Pos) (ν ν' : Root → Name) : ∀ v : VarSymb,
    (v.move ρ ν).move ρ' ν' = v.move (fun p => ρ' (ρ p)) (fun r => ν' ⟨ρ r.pos, ν r⟩)
  | .root _ => rfl
  | .step v s => by
      simp only [VarSymb.move]
      rw [VarSymb.move_move' ρ ρ' ν ν' v]
      cases s <;> rfl

/-- A prefix keeps the entries it has. -/
theorem _root_.List.IsPrefix.getElem?_some {α : Type*} {l l' : List α} (h : l <+: l') {n : ℕ}
    {a : α} (hn : l[n]? = some a) : l'[n]? = some a := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1, hn]

variable [ModalSys]

/-! ## Moving layers and trees -/

/-- A layer at `p`, found within a layer of the target: each entry under the name `ν` gives it. -/
structure Layer.Moves (ρ : Pos → Pos) (ν : Root → Name) (p : Pos) (ℓ ℓ' : Layer) : Prop where
  entries : ∀ n e, ℓ.entries[n]? = some e →
    ∃ m, ν ⟨p, .free n⟩ = .free m ∧ ℓ'.entries[m]? = some e
  slots : ∀ d T, ℓ.slots.lookup d = some T → ℓ'.slots.lookup d = some T
  opened : ∀ y ∈ ℓ.opened, y.move ρ ν ∈ ℓ'.opened
  frozen : ℓ.frozen = false → ℓ'.frozen = false

/-- Without renaming, a layer's entries are found where they are. -/
theorem Layer.entries_of_prefix {p : Pos} {ℓ ℓ' : Layer} (h : ℓ.entries <+: ℓ'.entries) :
    ∀ n e, ℓ.entries[n]? = some e →
      ∃ m, (fun r : Root => r.name) ⟨p, .free n⟩ = .free m ∧ ℓ'.entries[m]? = some e :=
  fun n _ hn => ⟨n, rfl, h.getElem?_some hn⟩

theorem Layer.Moves.trans_le {ρ : Pos → Pos} {ν : Root → Name} {p : Pos} {ℓ ℓ' ℓ'' : Layer}
    (h : ℓ.Moves ρ ν p ℓ') (h' : ℓ'.Le ℓ'') : ℓ.Moves ρ ν p ℓ'' :=
  ⟨fun n e hn => (h.entries n e hn).imp fun _ hm => ⟨hm.1, h'.entries.getElem?_some hm.2⟩,
    fun d T hd => h'.slots d T (h.slots d T hd),
    fun y hy => h'.opened _ (h.opened y hy), fun hf => h'.frozen (h.frozen hf)⟩

/-- ⭐**A tree moved into another**: each layer is found at its new place, and going up a branch
    becomes a move. -/
structure Tree.Moves (ρ : Pos → Pos) (L L' : Tree) (ν : Root → Name := fun r => r.name) :
    Prop where
  layer : ∀ (p : Pos) (ℓ : Layer), L.at p = some ℓ →
    ∃ ℓ', L'.at (ρ p) = some ℓ' ∧ ℓ.Moves ρ ν p ℓ'
  up : ∀ (p : Pos) (b : ℕ), L.Has p → L.Has (b :: p) → L'.Arrow (ρ p) (ρ (b :: p))
  /-- Bound slots keep their names. -/
  bnd : ∀ (p : Pos) (d : ℕ), ν ⟨p, .bnd d⟩ = .bnd d := by intros; rfl

namespace Tree.Moves

variable {ρ : Pos → Pos} {ν : Root → Name} {L L' : Tree}

theorem has (h : Tree.Moves ρ L L' ν) {p : Pos} (hp : L.Has p) : L'.Has (ρ p) :=
  hp.elim fun ℓ hℓ => (h.layer p ℓ hℓ).imp fun _ h => h.1

theorem free (h : Tree.Moves ρ L L' ν) {p : Pos} (hp : L.Free p) : L'.Free (ρ p) :=
  hp.elim fun ℓ hℓ => (h.layer p ℓ hℓ.1).imp fun _ h => ⟨h.1, h.2.frozen hℓ.2⟩

theorem arrow (h : Tree.Moves ρ L L' ν) {p q : Pos} (ha : L.Arrow p q) : L'.Arrow (ρ p) (ρ q) :=
  ha.map (fun _ => h.has) (fun _ => h.free) h.up

theorem entry (h : Tree.Moves ρ L L' ν) {r : Root} {e : Entry} (hr : L.entry r = some e) :
    L'.entry ⟨ρ r.pos, ν r⟩ = some e := by
  obtain ⟨p, n | d⟩ := r
  · simp only [Tree.entry] at hr
    cases hℓ : L.at p with
    | none => rw [hℓ] at hr; cases hr
    | some ℓ =>
        rw [hℓ] at hr
        obtain ⟨ℓ', hℓ', hle⟩ := h.layer p ℓ hℓ
        simp only [Option.bind_some] at hr
        obtain ⟨m, hm, he⟩ := hle.entries n e hr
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
        cases hd : ℓ.slots.lookup d with
        | none => rw [hd] at hr; cases hr
        | some T => rw [hd] at hr; rw [hle.slots d T hd]; exact hr

theorem opened (h : Tree.Moves ρ L L' ν) {y : VarSymb} (hy : L.Opened y) :
    L'.Opened (y.move ρ ν) := by
  obtain ⟨ℓ, hℓ, ho⟩ := hy
  obtain ⟨ℓ', hℓ', hm⟩ := h.layer _ ℓ hℓ
  exact ⟨ℓ', by rw [y.pos_move]; exact hℓ', hm.opened y ho⟩

/-- ⭐**The lookup moves along.** -/
theorem ref (h : Tree.Moves ρ L L' ν) :
    ∀ {v : VarSymb} {T : VarType}, L.Ref v T → L'.Ref (v.move ρ ν) T
  | .root r, _, hv => hv.imp h.entry fun hv => ⟨h.entry hv.1, h.opened (y := .root r) hv.2⟩
  | .step _ .fst, _, hv => hv.imp fun _ => h.ref
  | .step _ .snd, _, hv => hv.imp fun _ => h.ref
  | .step v (.box _), _, hv => ⟨h.ref hv.1, by rw [v.pos_move]; exact h.arrow hv.2⟩
  | .step v (.dia l), _, hv => ⟨h.ref hv.1, by rw [v.pos_move]; exact h.arrow hv.2.1,
      h.opened (y := .step v (.dia l)) hv.2.2⟩

/-- ⭐**Witnesses move along.** -/
theorem wit (h : Tree.Moves ρ L L' ν) :
    ∀ {y : VarSymb} {X : VarType}, L.Wit y X → L'.Wit (y.move ρ ν) X
  | .root _, _, hy => h.entry hy
  | .step v (.dia _), _, hy => ⟨h.ref hy.1, by rw [v.pos_move]; exact h.arrow hy.2⟩

theorem trans_le {L'' : Tree} (h : Tree.Moves ρ L L' ν) (h' : L'.Le L'') :
    Tree.Moves ρ L L'' ν :=
  ⟨fun p ℓ hp => (h.layer p ℓ hp).elim fun ℓ' hℓ' => (h' _ ℓ' hℓ'.1).imp fun _ h'' =>
      ⟨h''.1, hℓ'.2.trans_le h''.2⟩, fun p b hp hb => h'.arrow (h.up p b hp hb), h.bnd⟩

theorem le_trans {L₀ : Tree} (h : Tree.Moves ρ L L' ν) (h₀ : L₀.Le L) : Tree.Moves ρ L₀ L' ν :=
  ⟨fun p ℓ hp => by
      obtain ⟨ℓ₁, hℓ₁, hle⟩ := h₀ p ℓ hp
      obtain ⟨ℓ', hℓ', hm⟩ := h.layer p ℓ₁ hℓ₁
      exact ⟨ℓ', hℓ', fun n e hn => hm.entries n e (hle.entries.getElem?_some hn),
        fun d T hd => hm.slots d T (hle.slots d T hd),
        fun y hy => hm.opened y (hle.opened y hy), fun hf => hm.frozen (hle.frozen hf)⟩,
    fun p b hp hb => h.up p b (h₀.sk.has p hp) (h₀.sk.has _ hb), h.bnd⟩

theorem of_le (h : L.Le L') : Tree.Moves (fun p => p) L L' :=
  ⟨fun p ℓ hp => (h p ℓ hp).imp fun _ h => ⟨h.1, Layer.entries_of_prefix h.2.entries, h.2.slots,
      fun y hy => by rw [y.move_self]; exact h.2.opened y hy, h.2.frozen⟩,
    fun p b hp hb => .up (h.sk.has p hp) (h.sk.has _ hb), fun _ _ => rfl⟩

/-- What matters is where the source's positions go. -/
theorem congr (h : Tree.Moves ρ L L' ν) {bd : ℕ} (hg : L.Good bd) {ρ' : Pos → Pos}
    (e : ∀ p, L.Has p → ρ p = ρ' p) : Tree.Moves ρ' L L' ν :=
  ⟨fun p ℓ hp => (h.layer p ℓ hp).imp fun ℓ' h => ⟨by rw [← e p ⟨ℓ, hp⟩]; exact h.1, h.2.entries,
      h.2.slots, fun y hy => by
        rw [← VarSymb.move_congr ((hg.opened p ℓ hp y hy).2.elim fun _ h => h.all.imp e)]
        exact h.2.opened y hy, h.2.frozen⟩,
    fun p b hp hb => by rw [← e p hp, ← e _ hb]; exact h.up p b hp hb, h.bnd⟩

/-- Maps with renamings, in turn. -/
theorem comp' {ρ' : Pos → Pos} {ν' : Root → Name} {L'' : Tree} (h : Tree.Moves ρ L L' ν)
    (h' : Tree.Moves ρ' L' L'' ν') :
    Tree.Moves (fun p => ρ' (ρ p)) L L'' (fun r => ν' ⟨ρ r.pos, ν r⟩) :=
  ⟨fun p ℓ hp => by
      obtain ⟨ℓ', hℓ', hm⟩ := h.layer p ℓ hp
      obtain ⟨ℓ'', hℓ'', hm'⟩ := h'.layer _ ℓ' hℓ'
      refine ⟨ℓ'', hℓ'', fun n e hn => ?_, fun d T hd => hm'.slots d T (hm.slots d T hd),
        fun y hy => by rw [← VarSymb.move_move']; exact hm'.opened _ (hm.opened y hy),
        fun hf => hm'.frozen (hm.frozen hf)⟩
      obtain ⟨m, hm₁, hm₂⟩ := hm.entries n e hn
      obtain ⟨k, hk₁, hk₂⟩ := hm'.entries m e hm₂
      exact ⟨k, by rw [hm₁]; exact hk₁, hk₂⟩,
    fun p b hp hb => h'.arrow (h.up p b hp hb), fun p d => by
      simp only; rw [h.bnd, h'.bnd]⟩

/-- Moves in turn. -/
theorem comp {ρ' : Pos → Pos} {L'' : Tree} (h : Tree.Moves ρ L L') (h' : Tree.Moves ρ' L' L'') :
    Tree.Moves (fun p => ρ' (ρ p)) L L'' := h.comp' h'

/-- ⭐**A new layer goes to the end of a move.** -/
theorem add (h : Tree.Moves ρ L L' ν) {bd : ℕ} (hg : L.Good bd) {p : Pos} {b : ℕ}
    (hn : ¬ L.Has (b :: p)) (hc : ∀ c, ¬ L.Has (c :: b :: p)) {l : Pos} (ha : L'.Arrow (ρ p) l)
    {f : Bool} (hf : f = false → L'.Free l) :
    Tree.Moves (upd ρ (b :: p) l) (L.add (b :: p) f) L' ν := by
  have hold : ∀ q, L.Has q → upd ρ (b :: p) l q = ρ q := fun q hq =>
    upd_ne fun e => hn (e ▸ hq)
  refine ⟨fun q ℓ hq => ?_, fun q c hq hqc => ?_, h.bnd⟩
  · rw [Tree.at_add] at hq
    split_ifs at hq with e
    · subst e
      cases hq
      rw [upd_self]
      have key : ∃ ℓ', L'.at l = some ℓ' ∧ (f = false → ℓ'.frozen = false) := by
        cases f with
        | false => exact (hf rfl).imp fun _ h => ⟨h.1, fun _ => h.2⟩
        | true => exact ha.has.2.imp fun _ h => ⟨h, fun h => by cases h⟩
      exact key.imp fun _ h => ⟨h.1, fun _ _ h => (by cases h), fun _ _ h => (by cases h),
        fun _ h => (by cases h), h.2⟩
    · rw [hold q ⟨ℓ, hq⟩]
      exact (h.layer q ℓ hq).imp fun _ h => ⟨h.1, h.2.entries, h.2.slots, fun y hy => by
        rw [VarSymb.move_congr ((hg.opened q ℓ hq y hy).2.elim fun _ h => h.all.imp hold)]
        exact h.2.opened y hy, h.2.frozen⟩
  · rcases Tree.has_add hqc with e | hqc
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      rw [upd_self, upd_ne fun e => absurd (congrArg List.length e)
        (Nat.ne_of_lt (Nat.lt_succ_self _))]
      exact ha
    · rcases Tree.has_add hq with rfl | hq
      · exact absurd hqc (hc c)
      · rw [hold _ hqc, hold _ hq]
        exact h.up q c hq hqc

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

end Tree.Moves

/-! ## Moving views -/

/-- ⭐**A view moved into another.** -/
structure View.Moves (ρ : Pos → Pos) (V V' : View) (ν : Root → Name := fun r => r.name) :
    Prop where
  focus : V'.focus = ρ V.focus
  tree : Tree.Moves ρ V.tree V'.tree ν

namespace View.Moves

variable {ρ : Pos → Pos} {ν : Root → Name} {V V' : View}

theorem ty (h : V.Moves ρ V' ν) {v : VarSymb} {T : VarType} (hv : V.Ty v T) :
    V'.Ty (v.move ρ ν) T :=
  ⟨by rw [v.pos_move, hv.1, h.focus], h.tree.ref hv.2⟩

theorem wit (h : V.Moves ρ V' ν) {y : VarSymb} {X : VarType} (hy : V.Wit y X) :
    V'.Wit (y.move ρ ν) X :=
  ⟨by rw [y.pos_move, hy.1, h.focus], h.tree.wit hy.2⟩

/-- ⭐**Up a new branch**: along a move of the target. -/
theorem fresh (h : Tree.Moves ρ V.tree V'.tree ν) (ha : V'.tree.Arrow (ρ V.focus) V'.focus)
    {f : Bool} (hf : f = false → V'.tree.Free V'.focus) :
    (V.push f).Moves (upd ρ V.new V'.focus) V' ν :=
  ⟨(upd_self _ _ _).symm, h.add V.good V.not_has_new (fun _ hc => Nat.lt_irrefl _
    (V.good.boxes _ hc _ (List.mem_cons_of_mem _ List.mem_cons_self))) ha hf⟩

/-- ⭐**Into `□`**: the new position goes to the new one. -/
theorem push (h : V.Moves ρ V' ν) {f f' : Bool} (hf : f = false → f' = false) :
    (V.push f).Moves (upd ρ V.new V'.new) (V'.push f') ν :=
  fresh (V' := V'.push f') (h.tree.trans_le (V'.tree_push f')) (by
    rw [← h.focus]; exact V'.arrow_push f') fun e => ⟨_, if_pos rfl, hf e⟩

/-- A possible object held in the tree stays held. -/
theorem poss (h : V.Moves ρ V' ν) {y : VarSymb} {X : VarType} (hy : V.Poss y X) :
    V'.Poss (y.move (upd ρ V.new V'.new) ν) X := by
  have hm := h.push (f := true) (f' := true) fun h => h
  refine ⟨hm.wit hy.1, ?_⟩
  rw [VarSymb.base_move, upd_ne hy.2]
  have hb : (V.push true).tree.Has y.base := by
    have := hy.1.2.all
    cases y with
    | root _ => exact this
    | step _ _ => exact this.1.pos
  exact V'.ne_new (h.tree.has ((Tree.has_add hb).resolve_left hy.2))

/-- Into `◇⁰`. -/
theorem openW (h : V.Moves ρ V' ν) (y : VarSymb) (hy : ∃ X, V.Wit y X)
    (hy' : ∃ X, V'.Wit (y.move ρ ν) X) :
    (V.openW y hy).Moves ρ (V'.openW (y.move ρ ν) hy') ν := by
  refine ⟨h.focus, ?_⟩
  change Tree.Moves ρ (V.tree.modify _ V.focus) (V'.tree.modify _ V'.focus) ν
  rw [h.focus]
  exact h.tree.modify V.focus (fun _ => by rfl) (fun _ => by rfl) (fun _ _ _ hm =>
    ⟨hm.entries, hm.slots, fun z hz => by
      simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz ⊢
      exact hz.imp (hm.opened z) fun e => by rw [e], hm.frozen⟩)
    fun _ _ _ _ hm => ⟨hm.entries, hm.slots, fun z hz => by
      simp only [Layer.openF, List.mem_append, List.mem_singleton]
      exact Or.inl (hm.opened z hz), hm.frozen⟩

/-- Under a binder. -/
theorem bind (h : V.Moves ρ V' ν) {d d' : ℕ} (e : d = d') (hd : V.tree.SlotsBelow d)
    (hd' : V'.tree.SlotsBelow d') (T : VarType) :
    (V.bind d hd T).Moves ρ (V'.bind d' hd' T) ν := by
  subst e
  refine ⟨h.focus, ?_⟩
  change Tree.Moves ρ (V.tree.modify _ V.focus) (V'.tree.modify _ V'.focus) ν
  rw [h.focus]
  refine h.tree.modify V.focus (fun _ => by rfl) (fun _ => by rfl) (fun _ _ _ hm =>
    ⟨hm.entries, fun e U he => ?_, hm.opened, hm.frozen⟩)
    fun q ℓ _ hq hm => ⟨hm.entries, fun e U he => ?_, hm.opened, hm.frozen⟩
  · simp only [Layer.bindF, List.lookup_cons] at he ⊢
    split at he
    · exact he
    · exact hm.slots e U he
  · simp only [Layer.bindF, List.lookup_cons]
    split
    · rename_i hb
      obtain ⟨p, hp, rfl⟩ := lookup_some_mem he
      exact absurd (of_decide_eq_true hb) (Nat.ne_of_lt (hd q ℓ hq p hp))
    · exact hm.slots e U he

/-- Under a binder at another position (a walk node). -/
theorem bindAt (h : V.Moves ρ V' ν) {q q' : Pos} (eq : ρ q = q') {d d' : ℕ} (e : d = d')
    (hd : V.tree.SlotsBelow d) (hd' : V'.tree.SlotsBelow d') (T : VarType) :
    (V.bindAt q d hd T).Moves ρ (V'.bindAt q' d' hd' T) ν := by
  subst e eq
  refine ⟨h.focus, ?_⟩
  change Tree.Moves ρ (V.tree.modify _ q) (V'.tree.modify _ (ρ q)) ν
  refine h.tree.modify q (fun _ => by rfl) (fun _ => by rfl) (fun _ _ _ hm =>
    ⟨hm.entries, fun e U he => ?_, hm.opened, hm.frozen⟩)
    fun q₁ ℓ _ hq hm => ⟨hm.entries, fun e U he => ?_, hm.opened, hm.frozen⟩
  · simp only [Layer.bindF, List.lookup_cons] at he ⊢
    split at he
    · exact he
    · exact hm.slots e U he
  · simp only [Layer.bindF, List.lookup_cons]
    split
    · rename_i hb
      obtain ⟨p, hp, rfl⟩ := lookup_some_mem he
      exact absurd (of_decide_eq_true hb) (Nat.ne_of_lt (hd q₁ ℓ hq p hp))
    · exact hm.slots e U he

/-- A possible object's body context. -/
theorem pushW (h : V.Moves ρ V' ν) (y : VarSymb) (hy : ∃ X, V.Poss y X)
    (hy' : ∃ X, V'.Poss (y.move (upd ρ V.new V'.new) ν) X) :
    (V.pushW y hy).Moves (upd ρ V.new V'.new) (V'.pushW _ hy') ν :=
  (h.push fun h => h).openW y _ _

theorem trans_le {V'' : View} (h : V.Moves ρ V' ν) (h' : V'.Le V'') : V.Moves ρ V'' ν :=
  ⟨h'.focus ▸ h.focus, h.tree.trans_le h'.tree⟩

theorem le_trans {V₀ : View} (h : V.Moves ρ V' ν) (h₀ : V₀.Le V) : V₀.Moves ρ V' ν :=
  ⟨by rw [h₀.focus]; exact h.focus, h.tree.le_trans h₀.tree⟩

theorem of_le (h : V.Le V') : V.Moves (fun p => p) V' := ⟨h.focus.symm, .of_le h.tree⟩

theorem congr (h : V.Moves ρ V' ν) {ρ' : Pos → Pos} (e : ∀ p, V.tree.Has p → ρ p = ρ' p) :
    V.Moves ρ' V' ν := ⟨h.focus.trans (e _ V.here), h.tree.congr V.good e⟩

theorem comp' {ρ' : Pos → Pos} {ν' : Root → Name} {V'' : View} (h : V.Moves ρ V' ν)
    (h' : V'.Moves ρ' V'' ν') :
    V.Moves (fun p => ρ' (ρ p)) V'' (fun r => ν' ⟨ρ r.pos, ν r⟩) :=
  ⟨by rw [h'.focus, h.focus], h.tree.comp' h'.tree⟩

theorem comp {ρ' : Pos → Pos} {V'' : View} (h : V.Moves ρ V') (h' : V'.Moves ρ' V'') :
    V.Moves (fun p => ρ' (ρ p)) V'' :=
  ⟨by rw [h'.focus, h.focus], h.tree.comp h'.tree⟩

end View.Moves

/-- ⭐**A term's body, along a move**: its new position goes to the end. -/
theorem View.push_moves {V W : View} {f : Bool} (h : V.tree.Le W.tree)
    (ha : W.tree.Arrow V.focus W.focus) (hf : f = false → W.tree.Free W.focus) :
    (V.push f).Moves (upd (fun p => p) V.new W.focus) W := .fresh (.of_le h) ha hf

/-! ## Maps that agree where it matters -/

/-- Agreement passes into `□`. -/
theorem upd_agree {V : View} {f : Bool} {ρ ρ' : Pos → Pos} (e : ∀ p, V.tree.Has p → ρ p = ρ' p)
    (l : Pos) : ∀ p, (V.push f).tree.Has p → upd ρ V.new l p = upd ρ' V.new l p := fun p hp => by
  rcases Tree.has_add hp with rfl | hp
  · rw [upd_self, upd_self]
  · rw [upd_ne (V.ne_new hp), upd_ne (V.ne_new hp), e p hp]

/-- Two maps in turn agree, into `□`. -/
theorem upd_agree₂ {V V' : View} {f : Bool} {ρ ρ' ρ'' : Pos → Pos} {ν : Root → Name}
    (h : Tree.Moves ρ V.tree V'.tree ν)
    (e : ∀ p, V.tree.Has p → ρ' (ρ p) = ρ'' p) (l : Pos) : ∀ p, (V.push f).tree.Has p →
      upd ρ' V'.new l (upd ρ V.new V'.new p) = upd ρ'' V.new l p := fun p hp => by
  rcases Tree.has_add hp with rfl | hp
  · rw [upd_self, upd_self, upd_self]
  · rw [upd_ne (V.ne_new hp), upd_ne (V.ne_new hp), upd_ne (V'.ne_new (h.has hp)), e p hp]

theorem upd_id (a p : Pos) : upd (fun p => p) a a p = p := by
  unfold upd
  split_ifs with h
  · exact h.symm
  · rfl

/-! ## Moving contexts -/

/-- ⭐**A context moved into another**, its past along. -/
structure Ctx.Moves (ρ : Pos → Pos) (Γ Γ' : Ctx) (ν : Root → Name := fun r => r.name) :
    Prop where
  view : Γ.toView.Moves ρ Γ'.toView ν
  sd : Γ.sd = Γ'.sd
  past : Γ.past.map ρ <+: Γ'.past

namespace Ctx.Moves

variable {ρ : Pos → Pos} {ν : Root → Name} {Γ Γ' : Ctx}

theorem push (h : Γ.Moves ρ Γ' ν) : Γ.push.Moves (upd ρ Γ.new Γ'.new) Γ'.push ν := by
  refine ⟨h.view.push fun h => h, h.sd, ?_⟩
  change (Γ.focus :: Γ.past).map _ <+: Γ'.focus :: Γ'.past
  rw [List.map_cons, upd_ne (Γ.ne_new Γ.here), h.view.focus]
  refine (List.prefix_cons_inj _).mpr ?_
  rw [List.map_congr_left fun p hp => upd_ne (Γ.ne_new (Γ.visited p hp))]
  exact h.past

theorem past_ne (h : Γ.Moves ρ Γ' ν) (hh : Γ.past ≠ []) : Γ'.past ≠ [] := fun e =>
  hh (List.map_eq_nil_iff.mp (List.prefix_nil.mp (e ▸ h.past)))

theorem down (h : Γ.Moves ρ Γ' ν) (hh : Γ.past ≠ []) (hh' : Γ'.past ≠ []) :
    (Γ.down hh).Moves ρ (Γ'.down hh') ν := by
  have key : ∀ {P P' : List Pos} (_ : P.map ρ <+: P') (hP : P ≠ []) (hP' : P' ≠ []),
      P'.head hP' = ρ (P.head hP) ∧ P.tail.map ρ <+: P'.tail := by
    intro P P' h hP hP'
    cases P with
    | nil => exact absurd rfl hP
    | cons a P =>
        obtain ⟨t, rfl⟩ := h
        exact ⟨rfl, List.prefix_append _ _⟩
  obtain ⟨h₁, h₂⟩ := key h.past hh hh'
  exact ⟨⟨h₁, h.view.tree⟩, h.sd, h₂⟩

theorem bind (h : Γ.Moves ρ Γ' ν) (T : VarType) : (Γ.bind T).Moves ρ (Γ'.bind T) ν :=
  ⟨h.view.bind h.sd Γ.slots Γ'.slots T, by rw [Ctx.sd_bind, Ctx.sd_bind, h.sd], h.past⟩

/-- ⭐**A walk node moves to the same walk node**, within the walk. -/
theorem node (h : Γ.Moves ρ Γ' ν) {i : ℕ} (hi : i ≤ Γ.past.length) : ρ (Γ.node i) = Γ'.node i := by
  unfold Ctx.node
  have hp : (Γ.focus :: Γ.past).map ρ <+: Γ'.focus :: Γ'.past := by
    rw [List.map_cons, h.view.focus]
    exact (List.prefix_cons_inj _).mpr h.past
  exact Ctx.getD_map_prefix hp (Nat.lt_succ_of_le hi) _ _

theorem length_le (h : Γ.Moves ρ Γ' ν) : Γ.past.length ≤ Γ'.past.length := by
  have := h.past.length_le
  rwa [List.length_map] at this

theorem bindAt (h : Γ.Moves ρ Γ' ν) {i : ℕ} (hi : i ≤ Γ.past.length) (T : VarType) :
    (Γ.bindAt i T).Moves ρ (Γ'.bindAt i T) ν :=
  ⟨h.view.bindAt (h.node hi) h.sd Γ.slots Γ'.slots T, by rw [Ctx.sd_bindAt, Ctx.sd_bindAt, h.sd],
    h.past⟩

theorem openW (h : Γ.Moves ρ Γ' ν) (y : VarSymb) (hy : ∃ X, Γ.Wit y X)
    (hy' : ∃ X, Γ'.Wit (y.move ρ ν) X) :
    (Γ.openW y hy).Moves ρ (Γ'.openW (y.move ρ ν) hy') ν :=
  ⟨h.view.openW y hy hy', by rw [Ctx.sd_openW, Ctx.sd_openW, h.sd], h.past⟩

theorem trans_le {Γ'' : Ctx} (h : Γ.Moves ρ Γ' ν) (h' : Γ'.Le Γ'') : Γ.Moves ρ Γ'' ν :=
  ⟨h.view.trans_le h'.view, h.sd.trans h'.sd, h.past.trans h'.past⟩

theorem le_trans {Γ₀ : Ctx} (h : Γ.Moves ρ Γ' ν) (h₀ : Γ₀.Le Γ) : Γ₀.Moves ρ Γ' ν :=
  ⟨h.view.le_trans h₀.view, h₀.sd.trans h.sd, (h₀.past.map ρ).trans h.past⟩

theorem of_le (h : Γ.Le Γ') : Γ.Moves (fun p => p) Γ' :=
  ⟨.of_le h.view, h.sd, by rw [List.map_id']; exact h.past⟩

end Ctx.Moves

/-! ## Weakening into a context with more branches -/

/-- ⭐**The same place in a larger tree**, which may have opened more branches. -/
structure View.Inc (V V' : View) : Prop where
  tree : V.tree.Le V'.tree
  focus : V.focus = V'.focus

theorem View.Le.inc {V V' : View} (h : V.Le V') : V.Inc V' := ⟨h.tree, h.focus⟩

theorem View.Inc.refl (V : View) : V.Inc V := ⟨.refl _, rfl⟩

theorem View.Inc.trans {V V' V'' : View} (h : V.Inc V') (h' : V'.Inc V'') : V.Inc V'' :=
  ⟨h.tree.trans h'.tree, h.focus.trans h'.focus⟩

theorem View.Inc.moves {V V' : View} (h : V.Inc V') : V.Moves (fun p => p) V' :=
  ⟨h.focus.symm, .of_le h.tree⟩

/-- ⭐**The same place and route in a larger tree**, which may have opened more branches; the past
    may be longer. -/
structure Ctx.Inc (Γ Γ' : Ctx) : Prop where
  view : Γ.toView.Inc Γ'.toView
  sd : Γ.sd = Γ'.sd
  past : Γ.past <+: Γ'.past

theorem Ctx.Le.inc {Γ Γ' : Ctx} (h : Γ.Le Γ') : Γ.Inc Γ' := ⟨h.view.inc, h.sd, h.past⟩

theorem Ctx.Inc.refl (Γ : Ctx) : Γ.Inc Γ := ⟨.refl _, rfl, List.prefix_refl _⟩

theorem Ctx.Inc.trans {Γ Γ' Γ'' : Ctx} (h : Γ.Inc Γ') (h' : Γ'.Inc Γ'') : Γ.Inc Γ'' :=
  ⟨h.view.trans h'.view, h.sd.trans h'.sd, h.past.trans h'.past⟩

theorem Ctx.Inc.moves {Γ Γ' : Ctx} (h : Γ.Inc Γ') : Γ.Moves (fun p => p) Γ' :=
  ⟨h.view.moves, h.sd, by rw [List.map_id']; exact h.past⟩

theorem Ctx.inc_grow (Γ : Ctx) (p : Pos) (hp : Γ.tree.Has p) : Γ.Inc (Γ.grow p hp) :=
  ⟨⟨Tree.le_add (Γ.not_has_bd p) false, rfl⟩, rfl, List.prefix_refl _⟩

/-! ## `□`'s body -/

/-- ⭐**`□`'s body, along a move to `l`.** -/
theorem Ctx.push_moves {Γ Δ : Ctx} (h : Γ.Inc Δ) {l : Pos} (ha : Δ.tree.Arrow Δ.focus l)
    (hl : Δ.tree.Free l) : Γ.push.Moves (upd (fun p => p) Γ.new l) (Δ.go l ha) := by
  have ha' : Δ.tree.Arrow Γ.focus l := by rw [h.view.focus]; exact ha
  refine ⟨View.push_moves (W := Δ.toView.at l ha.has.2) h.view.tree ha' fun _ => hl, h.sd, ?_⟩
  change (Γ.focus :: Γ.past).map _ <+: Δ.focus :: Δ.past
  rw [List.map_cons, upd_ne (Γ.ne_new Γ.here), h.view.focus]
  refine (List.prefix_cons_inj _).mpr ?_
  rw [List.map_congr_left fun p hp => upd_ne (Γ.ne_new (Γ.visited p hp)), List.map_id']
  exact h.past

/-! ## Changes that add no position -/

theorem View.has_openW {V : View} {y : VarSymb} {hy : ∃ X, V.Wit y X} {p : Pos}
    (h : (V.openW y hy).tree.Has p) : V.tree.Has p :=
  (Tree.sk_modify _ (fun _ => by rfl) _ _).2.has p h

theorem Ctx.has_bindAt {Γ : Ctx} {i : ℕ} {T : VarType} {p : Pos} (h : (Γ.bindAt i T).tree.Has p) :
    Γ.tree.Has p :=
  (Tree.sk_modify _ (fun _ => by rfl) _ _).2.has p h

theorem Ctx.has_bind {Γ : Ctx} {T : VarType} {p : Pos} (h : (Γ.bind T).tree.Has p) :
    Γ.tree.Has p := Ctx.has_bindAt (i := 0) h

/-- Views with one witness opened, where the witnesses are the same. -/
theorem View.openW_le_of_eq (V : View) {y y' : VarSymb} (e : y = y') (hy : ∃ X, V.Wit y X)
    (hy' : ∃ X, V.Wit y' X) : (V.openW y hy).Le (V.openW y' hy') := by
  subst e
  exact .refl _

theorem Ctx.openW_le_of_eq (Γ : Ctx) {y y' : VarSymb} (e : y = y') (hy : ∃ X, Γ.Wit y X)
    (hy' : ∃ X, Γ.Wit y' X) : (Γ.openW y hy).Le (Γ.openW y' hy') := by
  subst e
  exact .refl _

end V13
