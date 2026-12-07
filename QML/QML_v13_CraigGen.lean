import QML.QML_v13_SeqCraig
import QML.QML_v13_Completeness

/-!
# QML v13 — Craig interpolation at every context

Spec §5.19, step 5 (Craig A, general contexts).  `Der.craig` holds at contexts whose tree is the
focus and the walk.  A context of a formula under `⇑` also has subtrees off the walk.  They are cut
away: the context `Γ` is padded, when needed, with a slot of type `One` at the focus so that the
cut-down context keeps the slot counter (no formula can mention a `One`-slot: terms look up only
base-type addresses); a symbol-free description of the subtrees joins the first part; the cut-down
sequent is valid (an environment satisfying the description extends to the whole tree), hence
derivable, and the walk-context theorem applies.

* `WalkSupp`: lowering with `⇑` along the walk, ignoring `One`-slots (`WFF.lowerW`).
* `Ctx.padOne`, `Ctx.walkPart`, `exists_pad`: the padded context and its walk part.
* `descAt`, `DescSem`, `walkDesc`: the description and what it says; `exists_extend`.
* ⭐⭐⭐`craigGen`: Craig interpolation at every context of the fragment.
-/

namespace V13

set_option linter.unusedSectionVars false

universe u

variable [ModalSys] {σ : Signature}

/-! ## Entries and openings away from a change -/

theorem Tree.entry_modify_ne {L : Tree} {f : Layer → Layer} {q : Pos} {r : Root}
    (hr : r.pos ≠ q) : (L.modify f q).entry r = L.entry r := by
  obtain ⟨p, n | d⟩ := r <;> simp only [Tree.entry, Tree.at_modify] <;>
    rw [if_neg (show p ≠ q from hr)]

theorem Tree.opened_modify_ne {L : Tree} {f : Layer → Layer} {q : Pos} {y : VarSymb}
    (hy : y.pos ≠ q) : (L.modify f q).Opened y ↔ L.Opened y := by
  unfold Tree.Opened
  rw [Tree.at_modify, if_neg hy]

theorem Tree.entry_add_ne {L : Tree} {f : Bool} {q : Pos} {r : Root} (hr : r.pos ≠ q) :
    (L.add q f).entry r = L.entry r := by
  obtain ⟨p, n | d⟩ := r <;> simp only [Tree.entry, Tree.at_add] <;>
    rw [if_neg (show p ≠ q from hr)]

theorem Tree.opened_add_ne {L : Tree} {f : Bool} {q : Pos} {y : VarSymb} (hy : y.pos ≠ q) :
    (L.add q f).Opened y ↔ L.Opened y := by
  unfold Tree.Opened
  rw [Tree.at_add, if_neg hy]

/-! ## Agreement at a place, `One`-slots aside -/

/-- ⭐**`L` adds nothing usable at `p` to `L₀`**: its roots there are `L₀`'s or slots of type `One`,
    and its openings there are `L₀`'s. -/
def Tree.Cond (L₀ L : Tree) (p : Pos) : Prop :=
  (∀ r : Root, r.pos = p → L.entry r = L₀.entry r ∨ L.entry r = some (.decl .VTypeOne)) ∧
  (∀ y : VarSymb, y.pos = p → L.Opened y → L₀.Opened y)

theorem Tree.Cond.of_at {L₀ L : Tree} {p : Pos} (h : L₀.at p = L.at p) : L₀.Cond L p :=
  ⟨fun r hr => .inl (Tree.entry_agree (show L₀.at r.pos = L.at r.pos by rw [hr]; exact h)).symm,
    fun y hy ho => by
      obtain ⟨ℓ, hℓ, hm⟩ := ho
      exact ⟨ℓ, by rw [hy, h]; rw [hy] at hℓ; exact hℓ, hm⟩⟩

/-- The condition carried along changes that leave the place alone on both sides. -/
theorem Tree.Cond.transfer {L₀ L L₀' L' : Tree} {p : Pos} (h : L₀.Cond L p)
    (e₀ : ∀ r : Root, r.pos = p → L₀'.entry r = L₀.entry r)
    (e : ∀ r : Root, r.pos = p → L'.entry r = L.entry r)
    (o : ∀ y : VarSymb, y.pos = p → L'.Opened y → L.Opened y)
    (o₀ : ∀ y : VarSymb, y.pos = p → L₀.Opened y → L₀'.Opened y) : L₀'.Cond L' p :=
  ⟨fun r hr => by rw [e r hr, e₀ r hr]; exact h.1 r hr,
    fun y hy ho => o₀ y hy (h.2 y hy (o y hy ho))⟩

/-- ⭐**A value over a local root is one of the smaller tree's, or a `One`-slot.** -/
theorem Tree.Ref.cond {L₀ L : Tree} (hL : L.LocalEntries) {F : Pos} (hc : L₀.Cond L F) :
    ∀ {v : VarSymb} {U : VarType}, L.Ref v U → v.pos = F → L₀.Ref v U ∨ U = .VTypeOne
  | .root r, U, h, hv => by
      have hv' : r.pos = F := hv
      rcases h with h | ⟨h, ho⟩
      · rcases hc.1 r hv' with e | e
        · exact .inl (.inl (e ▸ h))
        · rw [e] at h
          injection h with h
          injection h with h
          exact .inr h.symm
      · rcases hc.1 r hv' with e | e
        · exact .inl (.inr ⟨e ▸ h, hc.2 _ hv ho⟩)
        · rw [e] at h; cases h
  | .step _ .fst, _, ⟨B, h⟩, hv => by
      rcases Tree.Ref.cond hL hc h hv with h₀ | e
      · exact .inl ⟨B, h₀⟩
      · cases e
  | .step _ .snd, _, ⟨A, h⟩, hv => by
      rcases Tree.Ref.cond hL hc h hv with h₀ | e
      · exact .inl ⟨A, h₀⟩
      · cases e
  | .step _ (.box _), _, h, _ => (hL.ref h.1).elim
  | .step _ (.dia _), _, h, _ => (hL.ref h.1).elim

theorem Tree.Wit.cond {L₀ L : Tree} (hL : L.LocalEntries) {F : Pos} (hc : L₀.Cond L F) :
    ∀ {y : VarSymb} {X : VarType}, L.Wit y X → y.pos = F → L₀.Wit y X
  | .root r, _, h, hv => by
      change L.entry r = _ at h
      change L₀.entry r = _
      rcases hc.1 r hv with e | e
      · rw [← e]; exact h
      · rw [e] at h; cases h
  | .step _ (.dia _), _, h, _ => (hL.ref h.1).elim
  | .step _ .fst, _, h, _ => h.elim
  | .step _ .snd, _, h, _ => h.elim
  | .step _ (.box _), _, h, _ => h.elim

/-- ⭐**A smaller view that adds nothing usable at the focus.** -/
def FocusAgree (V₀ V : View) : Prop :=
  V₀.Le V ∧ V.tree.LocalEntries ∧ V₀.tree.Cond V.tree V.focus

/-- ⭐⭐**Adding nothing usable at the focus is a support relation** for local formulas. -/
theorem focusSupp : SuppL FocusAgree where
  le h := h.1
  ty h _ hv := ⟨hv.1.trans h.1.focus.symm,
    (Tree.Ref.cond h.2.1 h.2.2 hv.2 hv.1).resolve_right fun e => by cases e⟩
  wit h _ _ hy := ⟨hy.1.trans h.1.focus.symm, Tree.Wit.cond h.2.1 h.2.2 hy.2 hy.1⟩
  push := fun {V₀ V} f h => ⟨h.1.push fun h => h, h.2.1.add _ _, Tree.Cond.of_at (by
    change Tree.at (V₀.tree.add V₀.new f) V.new = Tree.at (V.tree.add V.new f) V.new
    rw [Tree.at_add, Tree.at_add, h.1.new, if_pos rfl, if_pos rfl])⟩
  openW := fun {V₀ V} y hy₀ hy h => by
    refine ⟨h.1.openW y _ _, h.2.1.openF _ _, fun r hr => ?_, fun z hz ho => ?_⟩
    · change Tree.entry (V.tree.modify (Layer.openF y) V.focus) r =
          Tree.entry (V₀.tree.modify (Layer.openF y) V₀.focus) r ∨
        Tree.entry (V.tree.modify (Layer.openF y) V.focus) r = some (.decl .VTypeOne)
      simp only [Tree.entry_openF]
      exact h.2.2.1 r hr
    · change Tree.Opened (V.tree.modify (Layer.openF y) V.focus) z at ho
      change Tree.Opened (V₀.tree.modify (Layer.openF y) V₀.focus) z
      rcases Tree.opened_openF ho with rfl | ho
      · obtain ⟨X, hX⟩ := hy₀
        rw [← hX.1]
        exact Tree.opened_openF_self (by rw [hX.1]; exact V₀.here)
      · exact (V₀.le_openW y hy₀).tree.opened (h.2.2.2 z hz ho)
  bind := fun {V₀ V} {d₀ d} e hd₀ hd T hT h => by
    subst e
    refine ⟨h.1.bind rfl _ _ T, h.2.1.bindF V.here _ hT, fun r hr => ?_, fun z hz ho => ?_⟩
    · change Tree.entry (V.tree.modify _ _) r = Tree.entry (V₀.tree.modify _ _) r ∨
        Tree.entry (V.tree.modify _ _) r = _
      rw [← h.1.focus]
      by_cases e : r = ⟨V₀.focus, .bnd d₀⟩
      · subst e
        rw [Tree.entry_bindF_self V₀.here, h.1.focus, Tree.entry_bindF_self V.here]
        exact .inl rfl
      · rw [Tree.entry_bindF_ne e, h.1.focus, Tree.entry_bindF_ne (by rw [← h.1.focus]; exact e)]
        exact h.2.2.1 r hr
    · exact (V₀.le_bind _ _ T).tree.opened (h.2.2.2 z hz (Tree.opened_bindF ho))

/-! ## Along the walk -/

/-- ⭐**A smaller context that adds nothing usable along the walk**: same route, and at every
    place of the walk the larger tree's roots are the smaller one's or `One`-slots. -/
def WalkSupp (Γ₀ Γ : Ctx) : Prop :=
  Γ₀.Le Γ ∧ Γ₀.past = Γ.past ∧ Γ.tree.LocalEntries ∧
    ∀ p ∈ Γ.focus :: Γ.past, Γ₀.tree.Cond Γ.tree p

namespace WalkSupp

variable {Γ₀ Γ : Ctx}

theorem view (h : WalkSupp Γ₀ Γ) : FocusAgree Γ₀.toView Γ.toView :=
  ⟨h.1.view, h.2.2.1, h.2.2.2 _ List.mem_cons_self⟩

theorem push (h : WalkSupp Γ₀ Γ) : WalkSupp Γ₀.push Γ.push := by
  refine ⟨h.1.push, by change Γ₀.focus :: Γ₀.past = Γ.focus :: Γ.past; rw [h.1.view.focus, h.2.1],
    h.2.2.1.add _ _, fun p hp => ?_⟩
  change p ∈ Γ.toView.new :: Γ.focus :: Γ.past at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Tree.Cond.of_at (by
      change Tree.at (Γ₀.tree.add Γ₀.toView.new false) Γ.toView.new =
        Tree.at (Γ.tree.add Γ.toView.new false) Γ.toView.new
      rw [Tree.at_add, Tree.at_add, h.1.view.new, if_pos rfl, if_pos rfl])
  · have hHas : Γ.tree.Has p := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Γ.here
      · exact Γ.visited p hp
    have hne : p ≠ Γ.toView.new := Γ.toView.ne_new hHas
    have hne₀ : p ≠ Γ₀.toView.new := by rw [h.1.view.new]; exact hne
    refine (h.2.2.2 p hp).transfer (fun r hr => ?_) (fun r hr => ?_) (fun y hy ho => ?_)
      (fun y hy ho => ?_)
    · exact Tree.entry_add_ne (by rw [hr]; exact hne₀)
    · exact Tree.entry_add_ne (by rw [hr]; exact hne)
    · exact (Tree.opened_add_ne (by rw [hy]; exact hne)).mp ho
    · exact (Tree.opened_add_ne (by rw [hy]; exact hne₀)).mpr ho

theorem down (h : WalkSupp Γ₀ Γ) (hh₀ : Γ₀.past ≠ []) (hh : Γ.past ≠ []) :
    WalkSupp (Γ₀.down hh₀) (Γ.down hh) := by
  have key : ∀ (l₁ l₂ : List Pos), l₁ = l₂ → ∀ (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      l₁.head h₁ = l₂.head h₂ := by rintro _ _ rfl _ _; rfl
  have e : Γ₀.past.head hh₀ = Γ.past.head hh := key _ _ h.2.1 hh₀ hh
  refine ⟨⟨⟨h.1.view.tree, h.1.view.bd, e⟩, h.1.sd, by
      change Γ₀.past.tail <+: Γ.past.tail; rw [h.2.1]⟩,
    by change Γ₀.past.tail = Γ.past.tail; rw [h.2.1], h.2.2.1, fun p hp => ?_⟩
  change p ∈ Γ.past.head hh :: Γ.past.tail at hp
  rw [List.cons_head_tail] at hp
  exact h.2.2.2 p (List.mem_cons_of_mem _ hp)

/-- A change at the focus, the same on both sides, that keeps the condition at the focus. -/
theorem modify (h : WalkSupp Γ₀ Γ) {Γ₀' Γ' : Ctx} (hle : Γ₀'.Le Γ') (hp₀ : Γ₀'.past = Γ₀.past)
    (hp : Γ'.past = Γ.past) (hf : Γ'.focus = Γ.focus) (hL : Γ'.tree.LocalEntries)
    (hT₀ : ∃ f, Γ₀'.tree = Γ₀.tree.modify f Γ₀.focus)
    (hT : ∃ f, Γ'.tree = Γ.tree.modify f Γ.focus)
    (hc : Γ₀'.tree.Cond Γ'.tree Γ.focus) : WalkSupp Γ₀' Γ' := by
  refine ⟨hle, by rw [hp₀, hp, h.2.1], hL, fun p hp' => ?_⟩
  rw [hf, hp] at hp'
  by_cases e : p = Γ.focus
  · subst e; exact hc
  · obtain ⟨f₀, e₀⟩ := hT₀
    obtain ⟨f, e'⟩ := hT
    have e₀' : p ≠ Γ₀.focus := by rw [h.1.view.focus]; exact e
    refine (h.2.2.2 p hp').transfer (fun r hr => ?_) (fun r hr => ?_) (fun y hy ho => ?_)
      (fun y hy ho => ?_)
    · rw [e₀]; exact Tree.entry_modify_ne (by rw [hr]; exact e₀')
    · rw [e']; exact Tree.entry_modify_ne (by rw [hr]; exact e)
    · rw [e'] at ho; exact (Tree.opened_modify_ne (by rw [hy]; exact e)).mp ho
    · rw [e₀]; exact (Tree.opened_modify_ne (by rw [hy]; exact e₀')).mpr ho

theorem bind (h : WalkSupp Γ₀ Γ) {T : VarType} (hT : T.Local) :
    WalkSupp (Γ₀.bind T) (Γ.bind T) :=
  h.modify (h.1.bind T) rfl rfl rfl (h.2.2.1.bindF Γ.here _ hT) ⟨_, rfl⟩ ⟨_, rfl⟩
    ((focusSupp.bind h.1.sd Γ₀.slots Γ.slots T hT h.view).2.2)

theorem openW (h : WalkSupp Γ₀ Γ) (y : VarSymb) (hy₀ : ∃ X, Γ₀.Wit y X) (hy : ∃ X, Γ.Wit y X) :
    WalkSupp (Γ₀.openW y hy₀) (Γ.openW y hy) :=
  h.modify (h.1.openW y hy₀ hy) rfl rfl rfl (h.2.2.1.openF _ _) ⟨_, rfl⟩ ⟨_, rfl⟩
    ((focusSupp.openW y hy₀ hy h.view).2.2)

end WalkSupp

/-- ⭐⭐**Every local formula is supported along the walk**, `⇑` included. -/
theorem wff_lowW : ∀ {Γ₀ Γ : Ctx} (φ : WFF σ Γ), φ.LocalB → WalkSupp Γ₀ Γ → WFF.Low Γ₀ φ
  | _, _, .atom ρ, _, h => focusSupp.rel_low h.view ρ
  | _, _, .eq t s, _, h => ⟨focusSupp.term_low h.view t, focusSupp.term_low h.view s⟩
  | _, _, .top, _, _ => trivial
  | _, _, .bot, _, _ => trivial
  | _, _, .and φ ψ, hl, h => ⟨wff_lowW φ hl.1 h, wff_lowW ψ hl.2 h⟩
  | _, _, .or φ ψ, hl, h => ⟨wff_lowW φ hl.1 h, wff_lowW ψ hl.2 h⟩
  | _, _, .imp φ ψ, hl, h => ⟨wff_lowW φ hl.1 h, wff_lowW ψ hl.2 h⟩
  | _, _, .allAt 0 _ _ φ, hl, h => ⟨Nat.zero_le _, wff_lowW φ hl.2.2 (h.bind hl.2.1)⟩
  | _, _, .allAt (_ + 1) _ _ _, hl, _ => absurd hl.1 (Nat.succ_ne_zero _)
  | _, _, .exAt 0 _ _ φ, hl, h => ⟨Nat.zero_le _, wff_lowW φ hl.2.2 (h.bind hl.2.1)⟩
  | _, _, .exAt (_ + 1) _ _ _, hl, _ => absurd hl.1 (Nat.succ_ne_zero _)
  | _, _, .box φ, hl, h => wff_lowW φ hl h.push
  | _, _, .optx y hy φ, hl, h =>
      have hy₀ : ∃ X, _ := hy.imp fun _ hX => focusSupp.wit h.view hX
      ⟨hy₀, wff_lowW φ hl (h.openW y hy₀ hy)⟩
  | Γ₀, _, .up hh φ, hl, h =>
      have hh₀ : Γ₀.past ≠ [] := by rw [h.2.1]; exact hh
      ⟨hh₀, wff_lowW φ hl (h.down hh₀ hh)⟩

/-- ⭐**A local formula lowered along the walk.** -/
def WFF.lowerW {Γ₀ Γ : Ctx} (h : WalkSupp Γ₀ Γ) (φ : WFF σ Γ) (hl : φ.LocalB) : WFF σ Γ₀ :=
  WFF.lower h.1 φ (wff_lowW φ hl h)

theorem WFF.mono_lowerW {Γ₀ Γ : Ctx} (h : WalkSupp Γ₀ Γ) (φ : WFF σ Γ) (hl : φ.LocalB) :
    (WFF.lowerW h φ hl).mono h.1 = φ :=
  WFF.mono_lower _ φ _

theorem WFF.occ_lowerW {Γ₀ Γ : Ctx} (h : WalkSupp Γ₀ Γ) (φ : WFF σ Γ) (hl : φ.LocalB)
    (r : σ.RelSyms) : (WFF.lowerW h φ hl).Occ r ↔ φ.Occ r := by
  conv_rhs => rw [← WFF.mono_lowerW h φ hl]
  rw [WFF.occ_mono]

theorem WFF.localB_lowerW {Γ₀ Γ : Ctx} (h : WalkSupp Γ₀ Γ) (φ : WFF σ Γ) (hl : φ.LocalB) :
    (WFF.lowerW h φ hl).LocalB := by
  have := hl
  rw [← WFF.mono_lowerW h φ hl, WFF.localB_mono] at this
  exact this

/-! ## The padding: a `One`-slot at the focus -/

/-- ⭐**A `One`-slot of depth `d` at the focus**, below which the focus's slots lie. -/
def Ctx.padOne (Γ : Ctx) (d : ℕ) (hd : ∀ ℓ, Γ.tree.at Γ.focus = some ℓ → ∀ s ∈ ℓ.slots, s.1 < d) :
    Ctx where
  toView :=
    { tree := Γ.tree.modify (Layer.bindF d .VTypeOne) Γ.focus
      bd := Γ.bd
      focus := Γ.focus
      good := Γ.good.modify (fun ℓ hℓ => Layer.le_bindF (hd ℓ hℓ) _) fun _ _ hz => Or.inl hz
      here := (Tree.sk_modify _ (fun _ => by rfl) _ _).1.has _ Γ.here }
  past := Γ.past
  walk := Ctx.walk_modify (fun _ => by rfl) Γ.walk
  thawed := Γ.thawed.modify (f := Layer.bindF d .VTypeOne) (fun _ => rfl) _

namespace Ctx.padOne

variable {Γ : Ctx} {d : ℕ} {hd : ∀ ℓ, Γ.tree.at Γ.focus = some ℓ → ∀ s ∈ ℓ.slots, s.1 < d}

theorem sd (hd' : d < Γ.sd) : (Γ.padOne d hd).sd = Γ.sd := by
  change (Γ.tree.modify _ Γ.focus).nextSlot = Γ.tree.nextSlot
  rw [Tree.nextSlot_bindF _ _ _ _ Γ.here]
  exact Nat.max_eq_right hd'

theorem le (hd' : d < Γ.sd) : Γ.Le (Γ.padOne d hd) :=
  ⟨⟨Tree.le_modify fun ℓ hℓ => Layer.le_bindF (hd ℓ hℓ) _, rfl, rfl⟩, (sd hd').symm,
    List.prefix_refl _⟩

/-- ⭐**The padding adds nothing usable.** -/
theorem walkSupp (hL : Γ.tree.LocalEntries) (hd' : d < Γ.sd) :
    WalkSupp Γ (Γ.padOne d hd) := by
  refine ⟨le hd', rfl, hL.bindF Γ.here d trivial, fun p _ => ?_⟩
  by_cases e : p = Γ.focus
  · subst e
    refine ⟨fun r hr => ?_, fun y _ ho => Tree.opened_bindF ho⟩
    by_cases er : r = ⟨Γ.focus, .bnd d⟩
    · subst er
      exact .inr (Tree.entry_bindF_self Γ.here _ _)
    · exact .inl (Tree.entry_bindF_ne er)
  · exact Tree.Cond.of_at (by
      change Γ.tree.at p = (Γ.tree.modify _ Γ.focus).at p
      rw [Tree.at_modify, if_neg e])

end Ctx.padOne

/-! ## The walk part of a context -/

/-- Every move of the walk goes up a branch. -/
def UpWalk : Pos → List Pos → Prop
  | _, [] => True
  | q, p :: P => (∃ b, q = b :: p) ∧ UpWalk p P

theorem Tree.at_filter (P : Pos → Prop) [DecidablePred P] :
    ∀ (L : Tree) (p : Pos),
      Tree.at (L.filter fun e => decide (P e.1)) p = if P p then L.at p else none
  | [], _ => by simp [Tree.at]
  | (q, ℓ) :: L, p => by
      by_cases hq : P q
      · rw [List.filter_cons_of_pos (by simp [hq])]
        simp only [Tree.at]
        by_cases e : p = q
        · subst e; simp [hq]
        · rw [if_neg e, Tree.at_filter P L p]
          split_ifs <;> rfl
      · rw [List.filter_cons_of_neg (by simp [hq]), Tree.at_filter P L p]
        simp only [Tree.at]
        by_cases e : p = q
        · subst e; simp [hq]
        · rw [if_neg e]

theorem Layer.slotTop_mono : ∀ (ss : List (ℕ × VarType)) {m m' : ℕ}, m ≤ m' →
    Layer.slotTop ss m ≤ Layer.slotTop ss m'
  | [], _, _, h => h
  | _ :: ss, _, _, h => max_le_max le_rfl (Layer.slotTop_mono ss h)

theorem Tree.nextSlot_filter_le (P : (Pos × Layer) → Bool) :
    ∀ L : Tree, Tree.nextSlot (L.filter P) ≤ L.nextSlot
  | [] => le_rfl
  | e :: L => by
      by_cases h : P e
      · rw [List.filter_cons_of_pos h]
        exact Layer.slotTop_mono _ (Tree.nextSlot_filter_le P L)
      · rw [List.filter_cons_of_neg h]
        exact (Tree.nextSlot_filter_le P L).trans (Layer.le_slotTop _ _)

theorem Tree.UpWalk.walk {L : Tree} {W : List Pos} (hW : ∀ p ∈ W, L.Has p) :
    ∀ {q : Pos} {P : List Pos}, q ∈ W → (∀ p ∈ P, p ∈ W) → UpWalk q P → L.Walk q P
  | _, [], _, _, _ => trivial
  | _, p :: P, hq, hP, ⟨⟨b, e⟩, hu⟩ => by
      subst e
      exact ⟨.up (hW p (hP p List.mem_cons_self)) (hW _ hq),
        Tree.UpWalk.walk hW (hP p List.mem_cons_self) (fun r hr => hP r (List.mem_cons_of_mem _ hr))
          hu⟩

/-- ⭐**The walk part of a context**: its tree cut down to the focus and the walk. -/
def Ctx.walkPart (Δ : Ctx) (hL : Δ.tree.LocalEntries) (hup : UpWalk Δ.focus Δ.past) : Ctx where
  toView :=
    { tree := Δ.tree.filter fun e => decide (e.1 ∈ Δ.focus :: Δ.past)
      bd := Δ.bd
      focus := Δ.focus
      good := ⟨fun p hp d hd => by
          obtain ⟨ℓ, h⟩ := hp
          rw [Tree.at_filter] at h
          split_ifs at h
          exact Δ.good.boxes p ⟨ℓ, h⟩ d hd,
        fun p ℓ h y hy => by
          rw [Tree.at_filter] at h
          split_ifs at h with hp
          obtain ⟨hyp, X, hX⟩ := Δ.good.opened p ℓ h y hy
          refine ⟨hyp, X, ?_⟩
          cases y with
          | root r =>
              change Tree.entry _ r = _
              rw [Tree.entry_agree (L := Δ.tree) (by
                have hyp' : r.pos = p := hyp
                rw [Tree.at_filter, if_pos (show r.pos ∈ _ by rw [hyp']; exact hp)])]
              exact hX
          | step v s =>
              cases s with
              | dia l => exact (hL.ref hX.1).elim
              | _ => exact hX.elim⟩
      here := by
        obtain ⟨ℓ, h⟩ := Δ.here
        exact ⟨ℓ, by rw [Tree.at_filter, if_pos List.mem_cons_self]; exact h⟩ }
  past := Δ.past
  walk := Tree.UpWalk.walk (L := Δ.tree.filter fun e => decide (e.1 ∈ Δ.focus :: Δ.past))
    (fun p hp => by
      have : Δ.tree.Has p := by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Δ.here
        · exact Δ.visited p hp
      obtain ⟨ℓ, h⟩ := this
      exact ⟨ℓ, by rw [Tree.at_filter, if_pos hp]; exact h⟩)
    List.mem_cons_self (fun p hp => List.mem_cons_of_mem _ hp) hup
  thawed := fun p hp => by
    obtain ⟨ℓ, h⟩ := hp
    have h' := h
    rw [Tree.at_filter] at h'
    split_ifs at h' with hp'
    obtain ⟨ℓ', h₁, h₂⟩ := Δ.thawed p ⟨ℓ, h'⟩
    exact ⟨ℓ', by rw [Tree.at_filter, if_pos hp']; exact h₁, h₂⟩

namespace Ctx.walkPart

variable {Δ : Ctx} {hL : Δ.tree.LocalEntries} {hup : UpWalk Δ.focus Δ.past}

theorem at_eq {p : Pos} : (Δ.walkPart hL hup).tree.at p =
    if p ∈ Δ.focus :: Δ.past then Δ.tree.at p else none :=
  Tree.at_filter (· ∈ Δ.focus :: Δ.past) _ _

theorem tree_le : (Δ.walkPart hL hup).tree.Le Δ.tree := fun p ℓ h => by
  rw [at_eq] at h
  split_ifs at h
  exact ⟨ℓ, h, .refl ℓ⟩

/-- ⭐**The walk part keeps the slot counter** when the focus holds the deepest slot. -/
theorem sd (htop : Δ.sd = 0 ∨ ∃ ℓ, Δ.tree.at Δ.focus = some ℓ ∧ ∃ s ∈ ℓ.slots, s.1 + 1 = Δ.sd) :
    (Δ.walkPart hL hup).sd = Δ.sd := by
  apply Nat.le_antisymm (Tree.nextSlot_filter_le _ _)
  change Δ.sd ≤ _
  rcases htop with h0 | ⟨ℓ, hℓ, s, hs, e⟩
  · rw [h0]; exact Nat.zero_le _
  · rw [← e]
    exact Tree.slotsBelow_nextSlot _ Δ.focus ℓ
      (by rw [Tree.at_filter, if_pos List.mem_cons_self]; exact hℓ) s hs

theorem le (htop : Δ.sd = 0 ∨ ∃ ℓ, Δ.tree.at Δ.focus = some ℓ ∧ ∃ s ∈ ℓ.slots, s.1 + 1 = Δ.sd) :
    (Δ.walkPart hL hup).Le Δ :=
  ⟨⟨tree_le, rfl, rfl⟩, sd htop, List.prefix_refl _⟩

/-- ⭐**The walk part adds nothing usable along the walk.** -/
theorem walkSupp
    (htop : Δ.sd = 0 ∨ ∃ ℓ, Δ.tree.at Δ.focus = some ℓ ∧ ∃ s ∈ ℓ.slots, s.1 + 1 = Δ.sd) :
    WalkSupp (Δ.walkPart hL hup) Δ :=
  ⟨le htop, rfl, hL, fun p hp => Tree.Cond.of_at (by rw [at_eq, if_pos hp])⟩

theorem localEntries : (Δ.walkPart hL hup).tree.LocalEntries := fun r e he =>
  hL r e (tree_le.entry he)

/-- Its tree is the focus and the walk. -/
theorem hwalk : ∀ q, (Δ.walkPart hL hup).tree.Has q →
    q = (Δ.walkPart hL hup).focus ∨ q ∈ (Δ.walkPart hL hup).past := fun q ⟨ℓ, h⟩ => by
  rw [at_eq] at h
  split_ifs at h with hq
  exact List.mem_cons.mp hq

end Ctx.walkPart

/-! ## Describing the subtrees off the walk -/

/-- The longest position of a tree. -/
def Tree.maxLen (L : Tree) : ℕ := (L.map fun e => e.1.length).foldr max 0

theorem Tree.le_maxLen : ∀ {L : Tree} {q : Pos} {ℓ : Layer}, (q, ℓ) ∈ L → q.length ≤ L.maxLen
  | e :: L, q, ℓ, h => by
      simp only [Tree.maxLen, List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact (Tree.le_maxLen h).trans (Nat.le_max_right _ _)

/-- The children of a position. -/
def Tree.children (L : Tree) (p : Pos) : List Pos :=
  (L.map Prod.fst).filter fun q => decide (q ≠ [] ∧ q.tail = p)

theorem Tree.mem_children {L : Tree} {p q : Pos} :
    q ∈ L.children p ↔ (∃ ℓ, (q, ℓ) ∈ L) ∧ q ≠ [] ∧ q.tail = p := by
  simp [Tree.children, List.mem_filter, List.mem_map]

theorem Tree.children_len {L : Tree} {p q : Pos} (h : q ∈ L.children p) :
    q.length = p.length + 1 ∧ q.length ≤ L.maxLen := by
  obtain ⟨⟨ℓ, hm⟩, hne, ht⟩ := Tree.mem_children.mp h
  refine ⟨?_, Tree.le_maxLen hm⟩
  cases q with
  | nil => exact absurd rfl hne
  | cons b q => subst ht; rfl

theorem List.lookup_mem' {β : Type*} : ∀ {l : List (ℕ × β)} {a : ℕ} {b : β}, l.lookup a = some b →
    ∃ s ∈ l, s.1 = a
  | [], _, _, h => by simp at h
  | (x, y) :: l, a, b, h => by
      by_cases e : a = x
      · exact ⟨(x, y), List.mem_cons_self, e.symm⟩
      · have h' : l.lookup a = some b := by
          have hb : (a == x) = false := by simp [e]
          simp only [List.lookup_cons, hb] at h
          exact h
        obtain ⟨s, hs, hs1⟩ := List.lookup_mem' h'
        exact ⟨s, List.mem_cons_of_mem _ hs, hs1⟩

theorem Tree.has_of_mem : ∀ {L : Tree} {q : Pos} {ℓ : Layer}, (q, ℓ) ∈ L → L.Has q
  | (q', ℓ') :: L, q, ℓ, h => by
      by_cases e : q = q'
      · exact ⟨ℓ', by simp [Tree.at, e]⟩
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h) e
        · obtain ⟨ℓ₁, h₁⟩ := Tree.has_of_mem h
          exact ⟨ℓ₁, by simp only [Tree.at, if_neg e]; exact h₁⟩

/-- The types of the roots at a position. -/
def Tree.rootTypes (L : Tree) (p : Pos) : List VarType :=
  match L.at p with
  | none => []
  | some ℓ => ℓ.entries.filterMap (fun e => match e with | .decl T => some T | .wit _ => none) ++
      ℓ.slots.filterMap fun s => ℓ.slots.lookup s.1

/-- ⭐**Every declared root's type is listed at its position.** -/
theorem Tree.rootTypes_complete {L : Tree} {r : Root} {T : VarType}
    (h : L.entry r = some (.decl T)) : T ∈ L.rootTypes r.pos := by
  obtain ⟨p, n | d⟩ := r
  · simp only [Tree.entry] at h
    unfold Tree.rootTypes
    cases hp : L.at p with
    | none => rw [hp] at h; cases h
    | some ℓ =>
        rw [hp] at h
        simp only [Option.bind_some] at h
        refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨.decl T, ?_, rfl⟩)
        exact List.mem_of_getElem? h
  · simp only [Tree.entry] at h
    unfold Tree.rootTypes
    cases hp : L.at p with
    | none => rw [hp] at h; cases h
    | some ℓ =>
        rw [hp] at h
        simp only [Option.bind_some, Option.map_eq_some_iff] at h
        obtain ⟨U, hU, e⟩ := h
        cases e
        obtain ⟨s, hs, hs1⟩ := List.lookup_mem' hU
        exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨s, hs, by rw [hs1]; exact hU⟩)

/-- ⭐**Every listed type is some root's.** -/
theorem Tree.rootTypes_sound {L : Tree} {p : Pos} {T : VarType} (h : T ∈ L.rootTypes p) :
    ∃ r : Root, r.pos = p ∧ L.entry r = some (.decl T) := by
  unfold Tree.rootTypes at h
  cases hp : L.at p with
  | none => rw [hp] at h; cases h
  | some ℓ =>
      rw [hp] at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨e, he, hT⟩ := List.mem_filterMap.mp h
        obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
        refine ⟨⟨p, .free n⟩, rfl, ?_⟩
        simp only [Tree.entry, hp, Option.bind_some, List.getElem?_eq_getElem hn]
        cases e' : ℓ.entries[n] with
        | decl U => rw [e'] at hT; cases hT; rfl
        | wit X => rw [e'] at hT; cases hT
      · obtain ⟨s, -, hT⟩ := List.mem_filterMap.mp h
        exact ⟨⟨p, .bnd s.1⟩, rfl, by simp only [Tree.entry, hp, Option.bind_some, hT]; rfl⟩

theorem Tree.LocalEntries.rootTypes {L : Tree} (hL : L.LocalEntries) {p : Pos} {T : VarType}
    (h : T ∈ L.rootTypes p) : T.Local :=
  let ⟨r, _, he⟩ := Tree.rootTypes_sound h; hL r _ he

/-- ⭐**The description of the subtree at `p`**: an object of each root type, and each child as
    a successor described in turn.  It uses no relation symbol. -/
def descAt (L : Tree) (p : Pos) (X : Ctx) : WFF σ X :=
  WFF.conjF ((L.rootTypes p).map (fun T => (WFF.ex T .top : WFF σ X)) ++
    (L.children p).attach.map fun c => (descAt L c.1 X.push).dia)
termination_by L.maxLen + 1 - p.length
decreasing_by
  have := Tree.children_len c.2
  omega

/-- ⭐**What the description says**, of a world. -/
def DescSem {M : Model.{u} σ} (L : Tree) (p : Pos) (w : M.frame.W) : Prop :=
  (∀ T ∈ L.rootTypes p, Nonempty (M.frame.Dom T w)) ∧
    ∀ c : {q // q ∈ L.children p}, ∃ v, M.frame.R w v ∧ DescSem L c.1 v
termination_by L.maxLen + 1 - p.length
decreasing_by
  have := Tree.children_len c.2
  omega

theorem sat_conjF {M : Model.{u} σ} (η : Env M) {Λ : Ctx} :
    ∀ l : List (WFF σ Λ), sat η (WFF.conjF l) ↔ ∀ φ ∈ l, sat η φ
  | [] => by simp [WFF.conjF, sat]
  | φ :: l => by simp [WFF.conjF, sat, sat_conjF η l]

theorem sat_dia {M : Model.{u} σ} (η : Env M) {Λ : Ctx} (χ : WFF σ Λ.push) :
    sat η χ.dia ↔ ∃ v, M.frame.R (η.world Λ.focus) v ∧ sat (η.push Λ.new v) χ := by
  simp only [sat]
  constructor
  · intro h
    by_contra hn
    exact h fun v hv hs => hn ⟨v, hv, hs⟩
  · rintro ⟨v, hv, hs⟩ h
    exact h v hv hs

/-- ⭐⭐**The description means what `DescSem` says.** -/
theorem sat_descAt {M : Model.{u} σ} (L : Tree) (p : Pos) :
    ∀ (X : Ctx) (η : Env M), sat η (descAt L p X) ↔ DescSem L p (η.world X.focus) := by
  intro X η
  rw [descAt, DescSem, sat_conjF]
  simp only [List.forall_mem_append, List.forall_mem_map]
  apply and_congr
  · exact forall_congr' fun T => forall_congr' fun _ => by
      simp only [sat]
      exact ⟨fun ⟨x, _⟩ => ⟨x⟩, fun ⟨x⟩ => ⟨x, trivial⟩⟩
  · simp only [List.mem_attach, true_implies]
    refine forall_congr' fun c => ?_
    rw [sat_dia]
    refine exists_congr fun v => and_congr Iff.rfl ?_
    have := Tree.children_len c.2
    rw [sat_descAt L c.1 X.push]
    change DescSem L c.1 (if X.new = X.new then v else _) ↔ _
    rw [if_pos rfl]
termination_by L.maxLen + 1 - p.length
decreasing_by
  omega

theorem localB_descAt (L : Tree) (hL : L.LocalEntries) (p : Pos) :
    ∀ X : Ctx, (descAt (σ := σ) L p X).LocalB := by
  intro X
  rw [descAt]
  refine WFF.localB_conjF _ fun φ hφ => ?_
  rcases List.mem_append.mp hφ with h | h
  · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, hL.rootTypes hT, trivial⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp h
    have := Tree.children_len c.2
    exact ⟨⟨localB_descAt L hL c.1 X.push, trivial⟩, trivial⟩
termination_by L.maxLen + 1 - p.length
decreasing_by
  omega

theorem occ_descAt (L : Tree) (p : Pos) (r : σ.RelSyms) :
    ∀ X : Ctx, ¬ (descAt (σ := σ) L p X).Occ r := by
  intro X ho
  rw [descAt] at ho
  obtain ⟨φ, hφ, ho⟩ := (WFF.occ_conjF r _).mp ho
  rcases List.mem_append.mp hφ with h | h
  · obtain ⟨T, -, rfl⟩ := List.mem_map.mp h
    exact ho
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp h
    have := Tree.children_len c.2
    simp only [WFF.Occ, or_false] at ho
    exact occ_descAt L c.1 r X.push ho
termination_by L.maxLen + 1 - p.length
decreasing_by
  omega

/-- ⭐**Every environment that fits the tree satisfies the descriptions of its places.** -/
theorem descSem_of_fits {M : Model.{u} σ} {η : Env M} {L : Tree} (hη : η.Fits L) (p : Pos) :
    L.Has p → DescSem L p (η.world p) := by
  intro hp
  rw [DescSem]
  refine ⟨fun T hT => ?_, fun c => ?_⟩
  · obtain ⟨r, hr, he⟩ := Tree.rootTypes_sound hT
    obtain ⟨x, -⟩ := hη.decl r T he
    exact ⟨hr ▸ x⟩
  · have := Tree.children_len c.2
    obtain ⟨⟨ℓ, hm⟩, hne, ht⟩ := Tree.mem_children.mp c.2
    have hc : L.Has c.1 := Tree.has_of_mem hm
    refine ⟨η.world c.1, ?_, descSem_of_fits hη c.1 hc⟩
    obtain ⟨c, hcm⟩ := c
    dsimp only at hne ht hc ⊢
    cases c with
    | nil => exact absurd rfl hne
    | cons b q =>
        change q = p at ht
        subst ht
        exact hη.up q b hp hc
termination_by L.maxLen + 1 - p.length
decreasing_by
  omega

/-! ## The description at the walk, and extending an environment -/

theorem Tree.mem_of_at : ∀ {L : Tree} {q : Pos} {ℓ : Layer}, L.at q = some ℓ → (q, ℓ) ∈ L
  | [], _, _, h => by cases h
  | (q', ℓ') :: L, q, ℓ, h => by
      simp only [Tree.at] at h
      split_ifs at h with e
      · cases h; subst e; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (Tree.mem_of_at h)

/-- The children of a walk place off the walk. -/
def Tree.offChildren (L : Tree) (W : List Pos) (w : Pos) : List Pos :=
  (L.children w).filter fun c => decide (c ∉ W)

theorem push_world_new {M : Model.{u} σ} (η : Env M) (Y : Ctx) (v : M.frame.W) :
    (η.push Y.new v).world Y.push.focus = v := if_pos rfl

/-- An object read at an equal world. -/
theorem obj_transport {F : Frame.{u} σ} {T : VarType} {w w' : F.W} (hw : w' = w)
    (x : F.Dom T w) : ∃ x' : F.Dom T w', (⟨w, T, x⟩ : F.Obj) = ⟨w', T, x'⟩ := by
  subst hw; exact ⟨x, rfl⟩

theorem sat_ups {M : Model.{u} σ} (η : Env M) : ∀ (Γ : Ctx) (i : ℕ) (h : i ≤ Γ.past.length)
    (φ : WFF σ (Γ.downs i h)), sat η (WFF.ups Γ i h φ) ↔ sat η φ
  | _, 0, _, _ => Iff.rfl
  | Γ, i + 1, _, φ => sat_ups η (Γ.down _) i _ φ

section walkDesc

variable (Δ : Ctx) (hL : Δ.tree.LocalEntries) (hup : UpWalk Δ.focus Δ.past)

theorem range_le {n i : ℕ} (h : i ∈ List.range (n + 1)) : i ≤ n :=
  Nat.lt_succ_iff.mp (List.mem_range.mp h)

/-- ⭐**The description of the subtrees off the walk**, at the walk part: at each walk place, read
    back by `⇑ⁱ`, each child off the walk as a successor described. -/
def walkDesc : WFF σ (Δ.walkPart hL hup) :=
  WFF.conjF ((List.range ((Δ.walkPart hL hup).past.length + 1)).attach.map fun i =>
    WFF.ups (Δ.walkPart hL hup) i.1 (range_le i.2)
      (WFF.conjF ((Δ.tree.offChildren (Δ.focus :: Δ.past)
          ((Δ.walkPart hL hup).downs i.1 (range_le i.2)).focus).map fun c =>
        (descAt Δ.tree c ((Δ.walkPart hL hup).downs i.1 (range_le i.2)).push).dia)))

theorem localB_walkDesc : (walkDesc (σ := σ) Δ hL hup).LocalB := by
  refine WFF.localB_conjF _ fun φ hφ => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hφ
  refine (WFF.localB_ups _ _ _ _).mpr (WFF.localB_conjF _ fun ψ hψ => ?_)
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hψ
  exact ⟨⟨localB_descAt _ hL c _, trivial⟩, trivial⟩

theorem occ_walkDesc (r : σ.RelSyms) : ¬ (walkDesc (σ := σ) Δ hL hup).Occ r := by
  intro ho
  obtain ⟨φ, hφ, ho⟩ := (WFF.occ_conjF r _).mp ho
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hφ
  obtain ⟨ψ, hψ, ho⟩ := (WFF.occ_conjF r _).mp ((WFF.occ_ups r _ _ _ _).mp ho)
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hψ
  simp only [WFF.Occ, or_false] at ho
  exact occ_descAt _ c r _ ho

/-- Every walk place is some `i` moves back. -/
theorem walk_index {w : Pos} (hw : w ∈ Δ.focus :: Δ.past) :
    ∃ (i : ℕ) (h : i ≤ (Δ.walkPart hL hup).past.length),
      ((Δ.walkPart hL hup).downs i h).focus = w := by
  rcases List.mem_cons.mp hw with rfl | hw
  · exact ⟨0, Nat.zero_le _, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨j + 1, hj, Ctx.downs_focus (Δ.walkPart hL hup) j hj⟩

/-- ⭐**What the walk's description says.** -/
theorem sat_walkDesc {M : Model.{u} σ} (η : Env M) :
    sat η (walkDesc (σ := σ) Δ hL hup) ↔ ∀ w ∈ Δ.focus :: Δ.past,
      ∀ c ∈ Δ.tree.offChildren (Δ.focus :: Δ.past) w,
        ∃ v, M.frame.R (η.world w) v ∧ DescSem Δ.tree c v := by
  rw [walkDesc, sat_conjF]
  constructor
  · intro h w hw c hc
    obtain ⟨i, hi, e⟩ := walk_index Δ hL hup hw
    have := h _ (List.mem_map.mpr ⟨⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi)⟩,
      List.mem_attach _ _, rfl⟩)
    rw [sat_ups, sat_conjF] at this
    have := this _ (List.mem_map.mpr ⟨c, by rw [e]; exact hc, rfl⟩)
    rw [sat_dia] at this
    obtain ⟨v, hv, hs⟩ := this
    rw [sat_descAt, push_world_new] at hs
    exact ⟨v, e ▸ hv, hs⟩
  · intro h φ hφ
    obtain ⟨⟨i, hi'⟩, -, rfl⟩ := List.mem_map.mp hφ
    have hi := range_le hi'
    rw [sat_ups, sat_conjF]
    intro ψ hψ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hψ
    have hw : ((Δ.walkPart hL hup).downs i hi).focus ∈ Δ.focus :: Δ.past := by
      cases i with
      | zero => exact List.mem_cons_self
      | succ j =>
          rw [Ctx.downs_focus]
          exact List.mem_cons_of_mem _ (List.getElem_mem _)
    obtain ⟨v, hv, hs⟩ := h _ hw c hc
    rw [sat_dia]
    refine ⟨v, hv, ?_⟩
    rw [sat_descAt, push_world_new]
    exact hs

/-- ⭐**The description holds wherever the whole tree fits.** -/
theorem sat_walkDesc_of_fits {M : Model.{u} σ} {η : Env M} (hη : η.Fits Δ.tree) :
    sat η (walkDesc (σ := σ) Δ hL hup) := by
  rw [sat_walkDesc]
  intro w hw c hc
  obtain ⟨hc, -⟩ := List.mem_filter.mp hc
  obtain ⟨⟨ℓ, hm⟩, hne, ht⟩ := Tree.mem_children.mp hc
  have hcH : Δ.tree.Has c := Tree.has_of_mem hm
  have hwH : Δ.tree.Has w := by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Δ.here
    · exact Δ.visited w hw
  refine ⟨η.world c, ?_, descSem_of_fits hη c hcH⟩
  cases c with
  | nil => exact absurd rfl hne
  | cons b q =>
      change q = w at ht
      subst ht
      exact hη.up q b hwH hcH

end walkDesc

/-! ### Extending an environment of the walk part -/

section ext

attribute [local instance] Classical.propDecidable

variable {M : Model.{u} σ} (η : Env M) (L : Tree) (W : List Pos)

/-- The worlds of the subtrees off the walk, chosen along the descriptions. -/
noncomputable def extWorld : Pos → M.frame.W
  | [] => η.world []
  | b :: p =>
      if h : (b :: p) ∉ W ∧ ∃ v, M.frame.R (extWorld p) v ∧ DescSem L (b :: p) v then
        Classical.choose h.2
      else η.world (b :: p)

theorem extWorld_walk {w : Pos} (hw : w ∈ W) : extWorld η L W w = η.world w := by
  cases w with
  | nil => rfl
  | cons b p => rw [extWorld, dif_neg fun h => h.1 hw]

theorem extWorld_spec {b : ℕ} {p : Pos} (hn : (b :: p) ∉ W)
    (h : ∃ v, M.frame.R (extWorld η L W p) v ∧ DescSem L (b :: p) v) :
    M.frame.R (extWorld η L W p) (extWorld η L W (b :: p)) ∧
      DescSem L (b :: p) (extWorld η L W (b :: p)) := by
  rw [extWorld, dif_pos ⟨hn, h⟩]
  exact Classical.choose_spec h

/-- The roots off the walk, given objects of their types. -/
noncomputable def extRoot (r : Root) : Option M.frame.Obj :=
  if r.pos ∈ W then η.root r
  else match L.entry r with
    | some (.decl T) =>
        if h : Nonempty (M.frame.Dom T (extWorld η L W r.pos)) then some ⟨_, T, Classical.choice h⟩
        else none
    | _ => none

/-- The environment extended to the subtrees off the walk. -/
noncomputable def extEnv : Env M := ⟨extWorld η L W, extRoot η L W⟩

end ext

section extend

variable (Δ : Ctx) (hL : Δ.tree.LocalEntries) (hup : UpWalk Δ.focus Δ.past)
  (hpar : ∀ q, Δ.tree.Has q → q ∉ Δ.focus :: Δ.past → ∃ b p, q = b :: p ∧ Δ.tree.Has p)
  (hcl : ∀ b p, b :: p ∈ Δ.focus :: Δ.past → Δ.tree.Has p → p ∈ Δ.focus :: Δ.past)
  (hwit : ∀ r X, Δ.tree.entry r = some (.wit X) → r.pos ∈ Δ.focus :: Δ.past)

include hpar in
/-- ⭐**Off the walk, the chosen worlds are successors described as they should be.** -/
theorem extWorld_inv {M : Model.{u} σ} {η : Env M} (hD : sat η (walkDesc (σ := σ) Δ hL hup)) :
    ∀ q, Δ.tree.Has q → q ∉ Δ.focus :: Δ.past →
      M.frame.R (extWorld η Δ.tree (Δ.focus :: Δ.past) q.tail)
        (extWorld η Δ.tree (Δ.focus :: Δ.past) q) ∧
      DescSem Δ.tree q (extWorld η Δ.tree (Δ.focus :: Δ.past) q)
  | [], hq, hn => by
      obtain ⟨b, p, e, -⟩ := hpar [] hq hn
      cases e
  | b :: p, hq, hn => by
      obtain ⟨b', p', e, hp⟩ := hpar _ hq hn
      cases e
      have hc : (b :: p) ∈ Δ.tree.children p := by
        obtain ⟨ℓ, h⟩ := hq
        exact Tree.mem_children.mpr ⟨⟨ℓ, Tree.mem_of_at h⟩, List.cons_ne_nil _ _, rfl⟩
      change M.frame.R (extWorld η Δ.tree _ p) _ ∧ _
      refine extWorld_spec η Δ.tree _ hn ?_
      by_cases hpw : p ∈ Δ.focus :: Δ.past
      · rw [extWorld_walk η Δ.tree _ hpw]
        exact (sat_walkDesc Δ hL hup η).mp hD p hpw (b :: p)
          (List.mem_filter.mpr ⟨hc, by simpa using hn⟩)
      · have ih := (extWorld_inv hD p hp hpw).2
        rw [DescSem] at ih
        exact ih.2 ⟨b :: p, hc⟩

include hpar hcl hwit in
/-- ⭐⭐**An environment of the walk part satisfying the description extends to the whole tree.** -/
theorem exists_extend {M : Model.{u} σ} {η : Env M}
    (hη : η.Fits (Δ.walkPart hL hup).tree) (hD : sat η (walkDesc (σ := σ) Δ hL hup)) :
    ∃ η' : Env M, η'.Fits Δ.tree ∧ Env.Agree (Δ.walkPart hL hup).tree η η' := by
  let W := Δ.focus :: Δ.past
  have hat : ∀ p ∈ W, (Δ.walkPart hL hup).tree.at p = Δ.tree.at p := fun p hp => by
    rw [Ctx.walkPart.at_eq, if_pos hp]
  have hent : ∀ r : Root, r.pos ∈ W → (Δ.walkPart hL hup).tree.entry r = Δ.tree.entry r :=
    fun r hr => Tree.entry_agree (hat _ hr)
  have hinW : ∀ p, (Δ.walkPart hL hup).tree.Has p → p ∈ W := fun p ⟨ℓ, h⟩ => by
    rw [Ctx.walkPart.at_eq] at h
    split_ifs at h with hp
    exact hp
  have hHasW : ∀ p ∈ W, (Δ.walkPart hL hup).tree.Has p := fun p hp => by
    have : Δ.tree.Has p := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Δ.here
      · exact Δ.visited p hp
    obtain ⟨ℓ, h⟩ := this
    exact ⟨ℓ, by rw [hat p hp]; exact h⟩
  have inv := extWorld_inv Δ hL hup hpar hD
  refine ⟨extEnv η Δ.tree W, ⟨fun p b hp hc => ?_, fun r T he => ?_, fun r X he o ho => ?_,
    fun y hy => ?_⟩, ⟨fun p hp => ?_, fun r hr => ?_⟩⟩
  · change M.frame.R (extWorld η Δ.tree W p) (extWorld η Δ.tree W (b :: p))
    by_cases hbW : (b :: p) ∈ W
    · have hpW := hcl b p hbW hp
      rw [extWorld_walk η Δ.tree W hpW, extWorld_walk η Δ.tree W hbW]
      exact hη.up p b (hHasW p hpW) (hHasW _ hbW)
    · exact (inv (b :: p) hc hbW).1
  · change ∃ x : M.frame.Dom T (extWorld η Δ.tree W r.pos), extRoot η Δ.tree W r = _
    by_cases hrW : r.pos ∈ W
    · obtain ⟨x, hx⟩ := hη.decl r T (by rw [hent r hrW]; exact he)
      obtain ⟨x', e'⟩ := obj_transport (extWorld_walk η Δ.tree W hrW) x
      refine ⟨x', ?_⟩
      unfold extRoot
      rw [if_pos hrW, hx, e']
      rfl
    · have hrH : Δ.tree.Has r.pos := Tree.Typed.has ⟨_, he⟩
      have hds := (inv r.pos hrH hrW).2
      rw [DescSem] at hds
      have hne := hds.1 T (Tree.rootTypes_complete he)
      unfold extRoot
      rw [if_neg hrW]
      simp only [he]
      rw [dif_pos hne]
      exact ⟨_, rfl⟩
  · have hrW := hwit r X he
    change extRoot η Δ.tree W r = some o at ho
    unfold extRoot at ho
    rw [if_pos hrW] at ho
    obtain ⟨x, hx⟩ := hη.wroot r X (by rw [hent r hrW]; exact he) o ho
    obtain ⟨x', e'⟩ := obj_transport (extWorld_walk η Δ.tree W hrW) x
    exact ⟨x', hx.trans e'⟩
  · obtain ⟨ℓ, hℓ, hm⟩ := hy
    obtain ⟨-, X, hX⟩ := Δ.good.opened _ ℓ hℓ y hm
    cases y with
    | root r =>
        have hrW : r.pos ∈ W := hwit r X hX
        have ho : (Δ.walkPart hL hup).tree.Opened (.root r) :=
          ⟨ℓ, by rw [show (VarSymb.root r).pos = r.pos from rfl, hat _ hrW]; exact hℓ, hm⟩
        have := hη.opened _ ho
        change (extRoot η Δ.tree W r).isSome
        unfold extRoot
        rw [if_pos hrW]
        exact this
    | step v s =>
        cases s with
        | dia l => exact (hL.ref hX.1).elim
        | _ => exact hX.elim
  · exact (extWorld_walk η Δ.tree W (hinW p hp)).symm
  · have hrW : r.pos ∈ W := hinW _ hr.has
    change η.root r = extRoot η Δ.tree W r
    unfold extRoot
    rw [if_pos hrW]

end extend

/-! ## The padding exists -/

/-- The focus holds the deepest slot (or there is none). -/
def Ctx.TopAtFocus (Δ : Ctx) : Prop :=
  Δ.sd = 0 ∨ ∃ ℓ, Δ.tree.at Δ.focus = some ℓ ∧ ∃ s ∈ ℓ.slots, s.1 + 1 = Δ.sd

/-- ⭐⭐**A padded context**: the same places, walk and witnesses, the deepest slot at the focus,
    adding nothing usable, and every environment of the context extends to it. -/
theorem exists_pad (Γ : Ctx) (hL : Γ.tree.LocalEntries) :
    ∃ Δ : Ctx, WalkSupp Γ Δ ∧ Δ.focus = Γ.focus ∧ Δ.past = Γ.past ∧
      (∀ q, Δ.tree.Has q ↔ Γ.tree.Has q) ∧
      (∀ r X, Δ.tree.entry r = some (.wit X) → Γ.tree.entry r = some (.wit X)) ∧
      Δ.TopAtFocus ∧
      ∀ {M : Model.{u} σ} (η : Env M), η.Fits Γ.tree →
        ∃ η₂ : Env M, η₂.Fits Δ.tree ∧ Env.Agree Γ.tree η η₂ := by
  classical
  by_cases htop : Γ.TopAtFocus
  · refine ⟨Γ, ⟨Ctx.Le.refl Γ, rfl, hL, fun p _ => Tree.Cond.of_at rfl⟩, rfl, rfl,
      fun _ => Iff.rfl, fun _ _ h => h, htop, fun η hη => ⟨η, hη, Env.Agree.refl _ _⟩⟩
  · have hsd : Γ.sd ≠ 0 := fun h => htop (.inl h)
    have hd : ∀ ℓ, Γ.tree.at Γ.focus = some ℓ → ∀ s ∈ ℓ.slots, s.1 < Γ.sd - 1 := by
      intro ℓ hℓ s hs
      have h1 : s.1 < Γ.sd := Tree.slotsBelow_nextSlot _ _ ℓ hℓ s hs
      have h2 : s.1 + 1 ≠ Γ.sd := fun e => htop (.inr ⟨ℓ, hℓ, s, hs, e⟩)
      omega
    have hd' : Γ.sd - 1 < Γ.sd := by omega
    let Δ := Γ.padOne (Γ.sd - 1) hd
    have hne : ∀ r : Root, Γ.tree.Typed r → r ≠ ⟨Γ.focus, .bnd (Γ.sd - 1)⟩ := by
      rintro r ⟨e, he⟩ rfl
      simp only [Tree.entry] at he
      obtain ⟨ℓ, hℓ⟩ := Γ.here
      rw [hℓ] at he
      simp only [Option.bind_some, Option.map_eq_some_iff] at he
      obtain ⟨T, hT, -⟩ := he
      obtain ⟨s, hs, hs1⟩ := List.lookup_mem' hT
      have := hd ℓ hℓ s hs
      omega
    refine ⟨Δ, Ctx.padOne.walkSupp hL hd', rfl, rfl, fun q => ?_, fun r X he => ?_, ?_,
      fun {M} η hη => ?_⟩
    · exact ⟨(Tree.sk_modify _ (fun _ => by rfl) _ _).2.has q,
        (Tree.sk_modify _ (fun _ => by rfl) _ _).1.has q⟩
    · change Tree.entry (Γ.tree.modify _ _) r = _ at he
      by_cases er : r = ⟨Γ.focus, .bnd (Γ.sd - 1)⟩
      · subst er
        rw [Tree.entry_bindF_self Γ.here] at he
        cases he
      · rwa [Tree.entry_bindF_ne er] at he
    · refine .inr ⟨Layer.bindF (Γ.sd - 1) .VTypeOne (Γ.tree.at Γ.focus |>.getD {}), ?_,
        (Γ.sd - 1, .VTypeOne), List.mem_cons_self, ?_⟩
      · obtain ⟨ℓ, hℓ⟩ := Γ.here
        change Tree.at (Γ.tree.modify _ Γ.focus) Γ.focus = _
        rw [Tree.at_modify, if_pos rfl, hℓ]
        rfl
      · rw [Ctx.padOne.sd hd']; omega
    · let o : M.frame.Obj := ⟨η.world Γ.focus, .VTypeOne, PUnit.unit⟩
      have hag : Env.Agree Γ.tree η (η.set ⟨Γ.focus, .bnd (Γ.sd - 1)⟩ o) :=
        ⟨fun _ _ => rfl, fun r hr => by
          change η.root r = if r = _ then _ else η.root r
          rw [if_neg (hne r hr)]⟩
      refine ⟨η.set ⟨Γ.focus, .bnd (Γ.sd - 1)⟩ o, ⟨fun p b hp hc => ?_, fun r T he => ?_,
        fun r X he o' ho => ?_, fun y hy => ?_⟩, hag⟩
      · exact hη.up p b ((Tree.sk_modify _ (fun _ => by rfl) _ _).2.has p hp)
          ((Tree.sk_modify _ (fun _ => by rfl) _ _).2.has _ hc)
      · change Tree.entry (Γ.tree.modify _ _) r = _ at he
        by_cases er : r = ⟨Γ.focus, .bnd (Γ.sd - 1)⟩
        · subst er
          rw [Tree.entry_bindF_self Γ.here] at he
          cases he
          exact ⟨PUnit.unit, by
            change (if _ = _ then some o else _) = _
            rw [if_pos rfl]
            rfl⟩
        · rw [Tree.entry_bindF_ne er] at he
          obtain ⟨x, hx⟩ := hη.decl r T he
          exact ⟨x, by
            change (if r = _ then some o else η.root r) = _
            rw [if_neg er]; exact hx⟩
      · change Tree.entry (Γ.tree.modify _ _) r = _ at he
        by_cases er : r = ⟨Γ.focus, .bnd (Γ.sd - 1)⟩
        · subst er
          rw [Tree.entry_bindF_self Γ.here] at he
          cases he
        · rw [Tree.entry_bindF_ne er] at he
          change (if r = _ then some o else η.root r) = _ at ho
          rw [if_neg er] at ho
          exact hη.wroot r X he o' ho
      · have hy' : Γ.tree.Opened y := Tree.opened_bindF hy
        obtain ⟨ℓ, hℓ, hm⟩ := hy'
        obtain ⟨-, X, hX⟩ := Γ.good.opened _ ℓ hℓ y hm
        rw [← Env.get_agree_wit hag hX]
        exact hη.opened y ⟨ℓ, hℓ, hm⟩

/-! ## The contexts of formulas -/

/-- ⭐**The contexts of formulas**: reached from a one-place context with no walk by the formers'
    contexts — `□`'s body, `⇑`'s body, a binder's body, `◇⁰`'s body. -/
inductive Ctx.Reach : Ctx → Prop
  | base {Γ : Ctx} : (∀ q, Γ.tree.Has q → q = Γ.focus) → Γ.past = [] → Ctx.Reach Γ
  | push {Γ : Ctx} : Ctx.Reach Γ → Ctx.Reach Γ.push
  | down {Γ : Ctx} (hh : Γ.past ≠ []) : Ctx.Reach Γ → Ctx.Reach (Γ.down hh)
  | bind {Γ : Ctx} (T : VarType) : Ctx.Reach Γ → Ctx.Reach (Γ.bind T)
  | openW {Γ : Ctx} (y : VarSymb) (hy : ∃ X, Γ.Wit y X) : Ctx.Reach Γ →
      Ctx.Reach (Γ.openW y hy)

/-- ⭐**What `craigGen` asks of a context**: the walk goes up branches, the places off it hang below
    it, the walk is closed under parents, and witness roots are at the walk's start. -/
structure Ctx.CraigReady (Γ : Ctx) : Prop where
  up : UpWalk Γ.focus Γ.past
  par : ∀ q, Γ.tree.Has q → q ∉ Γ.focus :: Γ.past → ∃ b p, q = b :: p ∧ Γ.tree.Has p
  cl : ∀ b p, b :: p ∈ Γ.focus :: Γ.past → Γ.tree.Has p → p ∈ Γ.focus :: Γ.past
  wit : ∀ r X, Γ.tree.entry r = some (.wit X) → r.pos = (Γ.focus :: Γ.past).getLast (by simp)

theorem UpWalk.lt : ∀ {q : Pos} {P : List Pos}, UpWalk q P → ∀ p ∈ P, p.length < q.length
  | _, [], _, _, hp => by cases hp
  | _, p₀ :: P, ⟨⟨b, e⟩, hu⟩, p, hp => by
      subst e
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.lt_succ_self _
      · exact (UpWalk.lt hu p hp).trans (Nat.lt_succ_self _)

namespace Ctx.CraigReady

variable {Γ : Ctx}

theorem pos_mem (h : Γ.CraigReady) {r : Root} {X : VarType}
    (he : Γ.tree.entry r = some (.wit X)) : r.pos ∈ Γ.focus :: Γ.past := by
  rw [h.wit r X he]; exact List.getLast_mem _

theorem base (h₁ : ∀ q, Γ.tree.Has q → q = Γ.focus) (h₂ : Γ.past = []) : Γ.CraigReady := by
  refine ⟨by rw [h₂]; trivial, fun q hq hn => ?_, fun b p hb hp => ?_, fun r X he => ?_⟩
  · exact absurd (List.mem_cons.mpr (.inl (h₁ q hq))) hn
  · have e₁ := h₁ p hp
    rw [h₂] at hb
    have e₂ : b :: p = Γ.focus := List.mem_singleton.mp hb
    have := congrArg List.length (e₂.trans e₁.symm)
    simp at this
  · simp only [h₂, List.getLast_singleton]
    exact h₁ _ (Tree.Typed.has ⟨_, he⟩)

theorem push (h : Γ.CraigReady) : Γ.push.CraigReady := by
  have hW : ∀ q ∈ Γ.focus :: Γ.past, q ∈ Γ.push.focus :: Γ.push.past :=
    fun q hq => List.mem_cons_of_mem _ hq
  have hnew : ¬ Γ.tree.Has Γ.toView.new := Γ.toView.not_has_new
  refine ⟨⟨⟨Γ.bd, rfl⟩, h.up⟩, fun q hq hn => ?_, fun b p hb hp => ?_, fun r X he => ?_⟩
  · rcases Tree.has_add hq with rfl | hq
    · exact absurd List.mem_cons_self hn
    · obtain ⟨b, p, e, hp⟩ := h.par q hq (fun hm => hn (hW q hm))
      exact ⟨b, p, e, (Γ.toView.tree_push false).sk.has p hp⟩
  · change b :: p ∈ Γ.toView.new :: Γ.focus :: Γ.past at hb
    rcases List.mem_cons.mp hb with e | hb
    · injection e with _ e
      subst e
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases Tree.has_add hp with e | hp
      · have hbp : Γ.tree.Has (b :: p) := by
          rcases List.mem_cons.mp hb with e' | hb
          · rw [e']; exact Γ.here
          · exact Γ.visited _ hb
        subst e
        exact absurd (Γ.good.boxes _ hbp Γ.bd (List.mem_cons_of_mem _ List.mem_cons_self))
          (Nat.lt_irrefl _)
      · exact hW _ (h.cl b p hb hp)
  · obtain ⟨-, he⟩ := Tree.entry_add he
    rw [h.wit r X he]
    change _ = (Γ.toView.new :: Γ.focus :: Γ.past).getLast _
    exact (List.getLast_cons (List.cons_ne_nil _ _)).symm

theorem down (h : Γ.CraigReady) (hh : Γ.past ≠ []) : (Γ.down hh).CraigReady := by
  have eW : (Γ.down hh).focus :: (Γ.down hh).past = Γ.past := List.cons_head_tail hh
  obtain ⟨⟨b₀, e₀⟩, hu₀⟩ : UpWalk Γ.focus (Γ.past.head hh :: Γ.past.tail) := by
    rw [List.cons_head_tail]; exact h.up
  refine ⟨hu₀, fun q hq hn => ?_, fun b p hb hp => ?_, fun r X he => ?_⟩
  · rw [eW] at hn
    by_cases e : q = Γ.focus
    · subst e
      exact ⟨b₀, _, e₀, Γ.visited _ (List.head_mem hh)⟩
    · exact h.par q hq fun hm => (List.mem_cons.mp hm).elim e hn
  · rw [eW] at hb ⊢
    rcases List.mem_cons.mp (h.cl b p (List.mem_cons_of_mem _ hb) hp) with e | hm
    · subst e
      have := UpWalk.lt h.up _ hb
      simp at this
    · exact hm
  · rw [h.wit r X he]
    simp only [eW]
    exact List.getLast_cons hh

theorem modify (h : Γ.CraigReady) {Γ' : Ctx} (hf : Γ'.focus = Γ.focus) (hp : Γ'.past = Γ.past)
    (hs : Γ.tree.Sk Γ'.tree ∧ Γ'.tree.Sk Γ.tree)
    (he : ∀ r X, Γ'.tree.entry r = some (.wit X) → Γ.tree.entry r = some (.wit X)) :
    Γ'.CraigReady := by
  refine ⟨by rw [hf, hp]; exact h.up, fun q hq hn => ?_, fun b p hb hp' => ?_, fun r X hr => ?_⟩
  · rw [hf, hp] at hn
    obtain ⟨b, p, e, hp'⟩ := h.par q (hs.2.has q hq) hn
    exact ⟨b, p, e, hs.1.has p hp'⟩
  · rw [hf, hp] at hb ⊢
    exact h.cl b p hb (hs.2.has p hp')
  · simp only [hf, hp]
    exact h.wit r X (he r X hr)

theorem bind (h : Γ.CraigReady) (T : VarType) : (Γ.bind T).CraigReady :=
  h.modify rfl rfl (Tree.sk_modify (Layer.bindF Γ.sd T) (fun _ => rfl) Γ.tree Γ.focus)
    fun r X hr => by
    change Tree.entry (Γ.tree.modify _ _) r = _ at hr
    by_cases e : r = ⟨Γ.focus, .bnd Γ.sd⟩
    · subst e
      rw [Tree.entry_bindF_self Γ.here] at hr
      cases hr
    · rwa [Tree.entry_bindF_ne e] at hr

theorem openW (h : Γ.CraigReady) (y : VarSymb) (hy : ∃ X, Γ.Wit y X) :
    (Γ.openW y hy).CraigReady :=
  h.modify rfl rfl (Tree.sk_modify (Layer.openF y) (fun _ => rfl) Γ.tree Γ.focus)
    fun r X hr => by
    change Tree.entry (Γ.tree.modify _ _) r = _ at hr
    rwa [Tree.entry_openF] at hr

end Ctx.CraigReady

/-- ⭐⭐**Every context of a formula is ready for `craigGen`.** -/
theorem Ctx.Reach.craigReady {Γ : Ctx} : Γ.Reach → Γ.CraigReady
  | .base h₁ h₂ => .base h₁ h₂
  | .push h => h.craigReady.push
  | .down hh h => h.craigReady.down hh
  | .bind T h => h.craigReady.bind T
  | .openW y hy h => h.craigReady.openW y hy

/-! ## Craig interpolation at every context -/

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐⭐⭐**Craig interpolation at every context** (every system of the cube, weak forms; `∀`/`∃`
    over local types, roots of local types): from `⊢ φ → ψ`, a formula `χ` with `⊢ φ → χ` and
    `⊢ χ → ψ`, every relation symbol of `χ` in both.  The context's walk goes up branches, its
    places off the walk hang below it, and its witness roots are on the walk (every context of a
    formula reached from a one-place context is so). -/
theorem craigGen (hW : ModalSys.WeakForms) {Γ : Ctx} (hL : Γ.tree.LocalEntries)
    (hup : UpWalk Γ.focus Γ.past)
    (hpar : ∀ q, Γ.tree.Has q → q ∉ Γ.focus :: Γ.past → ∃ b p, q = b :: p ∧ Γ.tree.Has p)
    (hcl : ∀ b p, b :: p ∈ Γ.focus :: Γ.past → Γ.tree.Has p → p ∈ Γ.focus :: Γ.past)
    (hwit : ∀ r X, Γ.tree.entry r = some (.wit X) → r.pos ∈ Γ.focus :: Γ.past)
    {φ ψ : WFF σ Γ} (hφ : φ.LocalB) (hψ : ψ.LocalB) (p : Proof σ Γ [] (φ.imp ψ)) :
    ∃ χ : WFF σ Γ, Nonempty (Proof σ Γ [] (φ.imp χ)) ∧ Nonempty (Proof σ Γ [] (χ.imp ψ)) ∧
      (∀ r, χ.Occ r → φ.Occ r ∧ ψ.Occ r) ∧ χ.LocalB := by
  obtain ⟨Δ, hsΔ, hf, hp, hhas, hwitΔ, htop, hext⟩ := exists_pad.{0} Γ hL
  have hLΔ : Δ.tree.LocalEntries := hsΔ.2.2.1
  have hupΔ : UpWalk Δ.focus Δ.past := by rw [hf, hp]; exact hup
  have hparΔ : ∀ q, Δ.tree.Has q → q ∉ Δ.focus :: Δ.past → ∃ b p, q = b :: p ∧ Δ.tree.Has p :=
    fun q hq hn => by
      rw [hf, hp] at hn
      obtain ⟨b, p, e, h⟩ := hpar q ((hhas q).mp hq) hn
      exact ⟨b, p, e, (hhas p).mpr h⟩
  have hclΔ : ∀ b p, b :: p ∈ Δ.focus :: Δ.past → Δ.tree.Has p → p ∈ Δ.focus :: Δ.past :=
    fun b p h hp' => by
      rw [hf, hp] at h ⊢
      exact hcl b p h ((hhas p).mp hp')
  have hwitΔ' : ∀ r X, Δ.tree.entry r = some (.wit X) → r.pos ∈ Δ.focus :: Δ.past :=
    fun r X h => by rw [hf, hp]; exact hwit r X (hwitΔ r X h)
  have hs₀ : WalkSupp (Δ.walkPart hLΔ hupΔ) Δ := Ctx.walkPart.walkSupp htop
  have hle : Γ.Le Δ := hsΔ.1
  have hφΔ : (φ.mono hle).LocalB := (WFF.localB_mono _ _).mpr hφ
  have hψΔ : (ψ.mono hle).LocalB := (WFF.localB_mono _ _).mpr hψ
  let φ₀ := (φ.mono hle).lowerW hs₀ hφΔ
  let ψ₀ := (ψ.mono hle).lowerW hs₀ hψΔ
  let D := walkDesc (σ := σ) Δ hLΔ hupΔ
  -- reading a formula of `Γ` at the walk part
  have read : ∀ {M : Model.{0} σ} (η η' : Env M), Env.Agree (Δ.walkPart hLΔ hupΔ).tree η η' →
      ∀ (θ : WFF σ Γ) (hθ : (θ.mono hle).LocalB),
        (sat η' θ ↔ sat η ((θ.mono hle).lowerW hs₀ hθ)) := fun η η' hag θ hθ =>
    calc sat η' θ ↔ sat η' (θ.mono hle) := (sat_mono θ hle η').symm
      _ ↔ sat η' (((θ.mono hle).lowerW hs₀ hθ).mono hs₀.1) := by rw [WFF.mono_lowerW]
      _ ↔ sat η' ((θ.mono hle).lowerW hs₀ hθ) := sat_mono _ _ _
      _ ↔ sat η ((θ.mono hle).lowerW hs₀ hθ) := (sat_agree _ hag).symm
  have hv : Nonempty (Proof σ (Δ.walkPart hLΔ hupΔ) [] ((D.and φ₀).imp ψ₀)) :=
    proves_iff.mpr fun M η hη => by
      rintro ⟨hD, hφs⟩
      obtain ⟨η', hη', hag⟩ := exists_extend Δ hLΔ hupΔ hparΔ hclΔ hwitΔ' hη hD
      have hsound := proves_iff.mp ⟨p⟩ M η' (hη'.anti hle.view.tree)
      exact (read η η' hag ψ hψΔ).mp (hsound ((read η η' hag φ hφΔ).mpr hφs))
  obtain ⟨χ₀, ⟨p₁⟩, ⟨p₂⟩, hocc, hlχ⟩ := Der.craigND (φ := D.and φ₀) (ψ := ψ₀) hW
    Ctx.walkPart.hwalk Ctx.walkPart.localEntries
    (show (D.and φ₀).LocalB from ⟨localB_walkDesc Δ hLΔ hupΔ, WFF.localB_lowerW _ _ _⟩)
    (WFF.localB_lowerW _ _ _) hv.some
  have hlχΔ : (χ₀.mono hs₀.1).LocalB := (WFF.localB_mono _ _).mpr hlχ
  let χ := (χ₀.mono hs₀.1).lowerW hsΔ hlχΔ
  have eχ : χ.mono hle = χ₀.mono hs₀.1 := WFF.mono_lowerW hsΔ _ hlχΔ
  -- reading at the padded context
  have up₂ : ∀ {M : Model.{0} σ} (η : Env M), η.Fits Γ.tree → ∃ η₂ : Env M,
      η₂.Fits (Δ.walkPart hLΔ hupΔ).tree ∧ sat η₂ D ∧
      (∀ θ : WFF σ Γ, ∀ hθ : (θ.mono hle).LocalB,
        (sat η θ ↔ sat η₂ ((θ.mono hle).lowerW hs₀ hθ))) ∧
      (sat η χ ↔ sat η₂ χ₀) := fun η hη => by
    obtain ⟨η₂, hη₂, hag⟩ := hext η hη
    refine ⟨η₂, hη₂.anti hs₀.1.view.tree, sat_walkDesc_of_fits Δ hLΔ hupΔ hη₂,
      fun θ hθ => ?_, ?_⟩
    · calc sat η θ ↔ sat η₂ θ := sat_agree θ hag
        _ ↔ sat η₂ (θ.mono hle) := (sat_mono θ hle η₂).symm
        _ ↔ sat η₂ (((θ.mono hle).lowerW hs₀ hθ).mono hs₀.1) := by rw [WFF.mono_lowerW]
        _ ↔ sat η₂ ((θ.mono hle).lowerW hs₀ hθ) := sat_mono _ _ _
    · rw [sat_agree χ hag, ← sat_mono χ hle η₂, eχ, sat_mono]
  refine ⟨χ, proves_iff.mpr fun M η hη hφs => ?_, proves_iff.mpr fun M η hη hχs => ?_,
    fun r ho => ?_, WFF.localB_lowerW _ _ _⟩
  · obtain ⟨η₂, hη₂, hD, hrd, hχ⟩ := up₂ η hη
    exact hχ.mpr (proves_iff.mp ⟨p₁⟩ M η₂ hη₂ ⟨hD, (hrd φ hφΔ).mp hφs⟩)
  · obtain ⟨η₂, hη₂, -, hrd, hχ⟩ := up₂ η hη
    exact (hrd ψ hψΔ).mpr (proves_iff.mp ⟨p₂⟩ M η₂ hη₂ (hχ.mp hχs))
  · have ho₀ : χ₀.Occ r := by
      rw [WFF.occ_lowerW, WFF.occ_mono] at ho; exact ho
    obtain ⟨h₁, h₂⟩ := hocc r ho₀
    rcases h₁ with h₁ | h₁
    · exact absurd h₁ (occ_walkDesc Δ hLΔ hupΔ r)
    · rw [WFF.occ_lowerW, WFF.occ_mono] at h₁ h₂
      exact ⟨h₁, h₂⟩

/-- ⭐⭐⭐**Craig interpolation at the context of any formula** (every system of the cube, weak forms;
    `∀`/`∃` over local types, roots of local types): from `⊢ φ → ψ`, a formula `χ` with `⊢ φ → χ`
    and `⊢ χ → ψ`, every relation symbol of `χ` in both. -/
theorem craigReach (hW : ModalSys.WeakForms) {Γ : Ctx} (hΓ : Γ.Reach) (hL : Γ.tree.LocalEntries)
    {φ ψ : WFF σ Γ} (hφ : φ.LocalB) (hψ : ψ.LocalB) (p : Proof σ Γ [] (φ.imp ψ)) :
    ∃ χ : WFF σ Γ, Nonempty (Proof σ Γ [] (φ.imp χ)) ∧ Nonempty (Proof σ Γ [] (χ.imp ψ)) ∧
      (∀ r, χ.Occ r → φ.Occ r ∧ ψ.Occ r) ∧ χ.LocalB :=
  have h := hΓ.craigReady
  craigGen hW hL h.up h.par h.cl (fun _ _ he => h.pos_mem he) hφ hψ p

end V13
