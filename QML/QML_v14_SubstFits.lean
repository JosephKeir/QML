import QML.QML_v14_SubstBase

/-!
# QML v14 — substitution: fitting the target

As V13's `QML_v13_Subst` (its middle), with types substituted: a root of type `T` gets an entry
of type `T.subst θ`.

* **More maps of trees**: weakening (`Tree.Moves.of_le`), into a larger tree (`trans_le`),
  ⭐`ν`'s **graft** (a term's new branch sent to a position one move away: modal β), and into a
  tree where the image of a content is already opened (`openW_into`).
* ⭐**An entry fits** a value of a type at a position (`SubE.Fits`): an address there, or a term
  whose view moves there with its type moved to the given one.  A content entry fits a possible
  content (`SubE.FitsW`), and a value once that content is opened.
* ⭐**A substitution fits** from a tree to another (`Subst.Ok`): positions stay, declared roots and
  opened contents fit.  Then every typed address fits (`Subst.Ok.fits`), its type substituted:
  this is where substitution must commute with opening (`Ty.subst_inst`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The identity map -/

theorem prefix_getElem? {α : Type*} {l l' : List α} (h : l <+: l') {n : ℕ} {a : α}
    (hn : l[n]? = some a) : l'[n]? = some a := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1, hn]

theorem WRef.move_id : ∀ w : WRef, w.move (fun p => p) = w
  | .free _ => rfl
  | .bnd _ => rfl

theorem Step.move_id : ∀ s : Step, s.move (fun p => p) = s
  | .app w => congrArg Step.app w.move_id
  | .at w => congrArg Step.at w.move_id
  | .dia w => congrArg Step.dia w.move_id
  | .fst => rfl
  | .snd => rfl
  | .opn => rfl

theorem Addr.move_id : ∀ v : Addr, v.move (fun p => p) (fun r => r.name) = v
  | .root _ => rfl
  | .step v s => by rw [Addr.move, Addr.move_id v, Step.move_id]

theorem Ty.move_id : ∀ A : Ty, A.move (fun p => p) (fun r => r.name) = A
  | .base => rfl
  | .unit => rfl
  | .prod A B => by rw [Ty.move, Ty.move_id A, Ty.move_id B]
  | .nu B => by rw [Ty.move, Ty.move_id B]
  | .at w A => by rw [Ty.move, WRef.move_id, Ty.move_id A]
  | .opn y B => by rw [Ty.move, Addr.move_id, Ty.move_id B]
  | .dia A => by rw [Ty.move, Ty.move_id A]

/-! ## More maps of trees -/

theorem Layer.Moves.trans_le {ρ : Pos → Pos} {ν : Root → Name} {p : Pos} {ℓ ℓ' ℓ'' : Layer}
    (h : ℓ.Moves ρ ν p ℓ') (h' : ℓ'.Le ℓ'') : ℓ.Moves ρ ν p ℓ'' :=
  ⟨fun n T hn => (h.entries n T hn).imp fun _ hm => ⟨hm.1, prefix_getElem? h'.entries hm.2⟩,
    fun d T hd => h'.slots d _ (h.slots d T hd),
    fun y hy => h'.opened _ (h.opened y hy), fun hf => h'.frozen (h.frozen hf)⟩

/-- An opened content where it lives. -/
theorem Tree.opened_openW_self {L : Tree} {y : Addr} {p : Pos} (hp : L.Has p)
    (e : y.pos = .free p) : (L.openW y).Opened y := by
  obtain ⟨ℓ, hℓ⟩ := hp
  refine ⟨p, ℓ.openF y, e, ?_, ?_⟩
  · simp only [Tree.openW, e]
    rw [Tree.at_modify, if_pos rfl, hℓ]
    rfl
  · exact List.mem_append_right ℓ.opened (List.mem_singleton_self y)

namespace Tree.Moves

variable {ρ : Pos → Pos} {ν : Root → Name} {L L' : Tree}

/-- Into a larger tree. -/
theorem trans_le {L'' : Tree} (h : Tree.Moves ρ L L' ν) (h' : L'.Le L'') : Tree.Moves ρ L L'' ν :=
  ⟨fun p ℓ hp => (h.layer p ℓ hp).elim fun ℓ' hℓ' => (h' _ ℓ' hℓ'.1).imp fun _ h'' =>
      ⟨h''.1, hℓ'.2.trans_le h''.2⟩, fun p b hp hb => h'.sk.arrow (h.up p b hp hb), h.bnd⟩

/-- ⭐**Weakening** is a map. -/
theorem of_le (h : L.Le L') : Tree.Moves (fun p => p) L L' (fun r => r.name) :=
  ⟨fun p ℓ hp => (h p ℓ hp).imp fun _ h => ⟨h.1,
      ⟨fun n T hn => ⟨n, rfl, by rw [Ty.move_id]; exact prefix_getElem? h.2.entries hn⟩,
        fun d T hd => by rw [Ty.move_id]; exact h.2.slots d T hd,
        fun y hy => by rw [Addr.move_id]; exact h.2.opened y hy, h.2.frozen⟩⟩,
    fun p b hp hb => .up (h.sk.has p hp) (h.sk.has _ hb), fun _ _ => rfl⟩

/-- ⭐**`ν`'s graft**: a new branch at `m` goes to `l`, one move from where `m` goes. -/
theorem graft (h : Tree.Moves ρ L L' ν) {bd : ℕ} (hg : L.Good bd) {m : Pos} (hm : L.Has m)
    {f : Bool} {l : Pos} (ha : L'.Arrow (ρ m) l) (hf : f = false → L'.Free l) :
    Tree.Moves (upd ρ (bd :: m) l) (L.add (bd :: m) f) L' ν := by
  have hc : ¬ L.Has (bd :: m) := fun h' => Nat.lt_irrefl _ (hg.boxes _ h' _ List.mem_cons_self)
  have hold : ∀ q, L.Has q → upd ρ (bd :: m) l q = ρ q := fun q hq =>
    upd_ne fun (e : q = bd :: m) => hc (e ▸ hq)
  refine ⟨fun q ℓ hq => ?_, fun q b hq hqb => ?_, h.bnd⟩
  · rw [Tree.at_add] at hq
    split_ifs at hq with e
    · subst e
      cases hq
      rw [upd_self]
      obtain ⟨ℓ', hℓ'⟩ := ha.has.2
      refine ⟨ℓ', hℓ', fun _ _ h => (by cases h), fun _ _ h => (by cases h),
        fun _ h => (by cases h), fun hf' => ?_⟩
      obtain ⟨ℓ'', h'', hfr⟩ := hf hf'
      rw [hℓ'] at h''
      cases h''
      exact hfr
    · obtain ⟨ℓ', hℓ', hmv⟩ := h.layer q ℓ hq
      rw [hold q ⟨ℓ, hq⟩]
      exact ⟨ℓ', hℓ', layer_congr hg (fun q hq => (hold q hq).symm) hq hmv⟩
  · rcases Tree.has_add hqb with e | hqb
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      rw [upd_self, hold _ hm]
      exact ha
    · rcases Tree.has_add hq with rfl | hq
      · exact absurd (hg.boxes _ hqb bd (List.mem_cons_of_mem _ List.mem_cons_self))
          (Nat.lt_irrefl _)
      · rw [hold _ hqb, hold _ hq]
        exact h.up q b hq hqb

/-- Into a tree where the content's image is opened already. -/
theorem openW_into (h : Tree.Moves ρ L L' ν) (y : Addr) (hy : L'.Opened (y.move ρ ν)) :
    Tree.Moves ρ (L.openW y) L' ν := by
  unfold Tree.openW
  cases hp : y.pos with
  | bnd _ => exact h
  | free q =>
      obtain ⟨p', ℓy, hp', hℓy, hmem⟩ := hy
      rw [Addr.pos_move, hp] at hp'
      cases hp'
      refine ⟨fun q' ℓ hq' => ?_, fun q' b h₁ h₂ => ?_, h.bnd⟩
      · rw [Tree.at_modify] at hq'
        split_ifs at hq' with e
        · subst e
          cases hℓ : L.at q' with
          | none => rw [hℓ] at hq'; cases hq'
          | some ℓ₀ =>
              rw [hℓ] at hq'
              cases hq'
              obtain ⟨ℓ', hℓ', hm⟩ := h.layer q' ℓ₀ hℓ
              have e : ℓ' = ℓy := Option.some.inj (hℓ'.symm.trans hℓy)
              subst e
              refine ⟨ℓ', hℓ', hm.entries, hm.slots, fun z hz => ?_, hm.frozen⟩
              simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz
              rcases hz with hz | rfl
              · exact hm.opened z hz
              · exact hmem
        · exact h.layer q' ℓ hq'
      · have hs := (Tree.sk_modify (Layer.openF y) (fun _ => rfl) L q).2
        exact h.up q' b (hs.has _ h₁) (hs.has _ h₂)

end Tree.Moves

/-! ## Typed addresses have one type -/

theorem Tree.Ref.unique {L : Tree} : ∀ {v : Addr} {T T' : Ty}, L.Ref v T → L.Ref v T' → T = T'
  | .root _, _, _, h, h' => Option.some.inj (h.symm.trans h')
  | .step _ .fst, _, _, ⟨_, h⟩, ⟨_, h'⟩ => (Ty.prod.inj (Tree.Ref.unique h h')).1
  | .step _ .snd, _, _, ⟨_, h⟩, ⟨_, h'⟩ => (Ty.prod.inj (Tree.Ref.unique h h')).2
  | .step _ (.app (.free _)), _, _, ⟨_, h, _, e⟩, ⟨_, h', _, e'⟩ => by
      rw [e, e', Ty.nu.inj (Tree.Ref.unique h h')]
  | .step _ (.app (.bnd _)), _, _, h, _ => h.elim
  | .step v (.at _), _, _, h, h' => (Ty.at.inj (Tree.Ref.unique (v := v) h h')).2
  | .step _ (.dia (.free _)), _, _, ⟨_, h, _, e, _⟩, ⟨_, h', _, e', _⟩ => by
      rw [e, e', Ty.dia.inj (Tree.Ref.unique h h')]
  | .step _ (.dia (.bnd _)), _, _, h, _ => h.elim
  | .step _ .opn, _, _, ⟨_, h, _⟩, ⟨_, h', _⟩ => (Ty.opn.inj (Tree.Ref.unique h h')).2

/-! ## Fitting entries -/

namespace SubE

/-- Where a map into references sends positions, as positions. -/
abbrev posOf (f : Pos → WRef) : Pos → Pos := fun q => (f q).toPos

theorem posOf_updW (f : Pos → WRef) (c l : Pos) :
    posOf (updW f c (.free l)) = upd (posOf f) c l := by
  funext q
  by_cases e : q = c
  · subst e
    change (updW f q (.free l) q).toPos = _
    rw [updW_self, upd_self]
    rfl
  · change (updW f c (.free l) q).toPos = _
    rw [updW_ne e, upd_ne e]

/-- ⭐**A term entry fits**: its view's positions go to free ones, its view moves into the target
    with the focus going to `p`, and its type moves to `T`. -/
structure TmFits (L : Tree) (p : Pos) (V : View) (U : Ty) (f : Pos → WRef) (ν : Root → Name)
    (T : Ty) : Prop where
  free : ∀ q, V.tree.Has q → f q = .free (posOf f q)
  focus : p = posOf f V.focus
  moves : Tree.Moves (posOf f) V.tree L ν
  ty : U.move (posOf f) ν = T

/-- ⭐**An entry fits a value** of type `T` at `p`: an address there, or a term that moves there. -/
def Fits (L : Tree) (p : Pos) : SubE σ → Ty → Prop
  | .ren w, T => w.pos = .free p ∧ L.Ref w T
  | .tm V U _ f ν, T => TmFits L p V U f ν T
  | .body z V U _ f ν, T => TmFits L p V U f ν T ∧ (∃ Z, L.Wit z Z) ∧ L.Opened z
  | .hide, _ => False

/-- ⭐**An entry fits a possible content** of type `X` at `p`: a content there, possibly read
    through a term that moves there once the content is opened. -/
def FitsW (L : Tree) (p : Pos) : SubE σ → Ty → Prop
  | .ren z, X => z.pos = .free p ∧ L.Wit z X
  | .body z V U _ f ν, X => z.pos = .free p ∧ (∃ Z, L.Wit z Z) ∧ TmFits (L.openW z) p V U f ν X
  | _, _ => False

theorem TmFits.mono {L L' : Tree} {p : Pos} {V : View} {U T : Ty} {f : Pos → WRef}
    {ν : Root → Name} (h : TmFits L p V U f ν T) (hR : L.Le L') : TmFits L' p V U f ν T :=
  ⟨h.free, h.focus, h.moves.trans_le hR, h.ty⟩

theorem Fits.mono {e : SubE σ} {L L' : Tree} {p : Pos} {T : Ty} (h : e.Fits L p T)
    (hR : L.Le L') : e.Fits L' p T := by
  cases e with
  | ren w => exact ⟨h.1, hR.ref h.2⟩
  | tm _ _ _ _ _ => exact TmFits.mono h hR
  | body _ _ _ _ _ _ =>
      exact ⟨TmFits.mono h.1 hR, h.2.1.imp fun _ => hR.wit, hR.opened h.2.2⟩
  | hide => exact h

theorem FitsW.mono {e : SubE σ} {L L' : Tree} {p : Pos} {X : Ty} (h : e.FitsW L p X)
    (hR : L.Le L') : e.FitsW L' p X := by
  cases e with
  | ren z => exact ⟨h.1, hR.wit h.2⟩
  | body z _ _ _ _ _ =>
      exact ⟨h.1, h.2.1.imp fun _ => hR.wit, TmFits.mono h.2.2 (Tree.Le.openW hR z)⟩
  | tm _ _ _ _ _ => exact h
  | hide => exact h

/-- ⭐**Opening a content's image**: a content entry fits a value once its content is opened. -/
theorem FitsW.opened {e : SubE σ} {L : Tree} {p : Pos} {X : Ty} (h : e.FitsW L p X)
    (hp : L.Has p) : e.Fits (L.openW e.wIdx) p X := by
  cases e with
  | ren z =>
      exact ⟨h.1, ((Tree.le_openW L z).wit h.2).ref (Tree.opened_openW_self hp h.1)⟩
  | body z _ _ _ _ _ =>
      exact ⟨h.2.2, h.2.1.imp fun _ => (Tree.le_openW L z).wit,
        Tree.opened_openW_self hp h.1⟩
  | tm _ _ _ _ _ => exact h.elim
  | hide => exact h.elim

theorem FitsW.wit {e : SubE σ} {L : Tree} {p : Pos} {X : Ty} (h : e.FitsW L p X) :
    e.wIdx.pos = .free p ∧ ∃ Z, L.Wit e.wIdx Z := by
  cases e with
  | ren z => exact ⟨h.1, X, h.2⟩
  | body z _ _ _ _ _ => exact ⟨h.1, h.2.1⟩
  | tm _ _ _ _ _ => exact h.elim
  | hide => exact h.elim

/-- ⭐**What a fitting entry holds is clean**: positions of the target. -/
theorem Fits.clean {e : SubE σ} {L : Tree} {bd : ℕ} (hg : L.Good bd) {p : Pos} {T : Ty}
    (h : e.Fits L p T) : e.Clean L.Has := by
  have key : ∀ {V : View} {U : Ty} {f : Pos → WRef} {ν : Root → Name},
      TmFits L p V U f ν T → ∀ q, V.tree.Has q → ∃ p', f q = .free p' ∧ L.Has p' :=
    fun h q hq => ⟨_, h.free q hq, h.moves.has hq⟩
  cases e with
  | ren w =>
      exact Addr.Supp.mono (fun _ h => h) (fun _ _ => trivial) (Nat.le_refl 0) (hg.ref h.2).1
  | tm _ _ _ _ _ => exact key h
  | body z _ _ _ _ _ =>
      obtain ⟨Z, hZ⟩ := h.2.1
      exact ⟨Addr.Supp.mono (fun _ h => h) (fun _ _ => trivial) (Nat.le_refl 0) (hg.wit' hZ).1,
        key h.1⟩
  | hide => exact h.elim

/-! ### Steps into entries -/

variable {e : SubE σ} {L : Tree} {p : Pos} {A B : Ty}

theorem Fits.fst (h : e.Fits L p (.prod A B)) : (e.proj .fst).Fits L p A := by
  cases e with
  | ren w => exact ⟨h.1, B, h.2⟩
  | tm V U t f ν =>
      cases t
      case pair a b => exact ⟨h.free, h.focus, h.moves, (Ty.prod.inj h.ty).1⟩
      all_goals exact absurd h.ty (fun e => by cases e)
  | body z V U t f ν =>
      cases t
      case pair a b => exact ⟨h.1.free, h.1.focus, h.1.moves, (Ty.prod.inj h.1.ty).1⟩
      all_goals exact absurd h.1.ty (fun e => by cases e)
  | hide => exact h

theorem Fits.snd (h : e.Fits L p (.prod A B)) : (e.proj .snd).Fits L p B := by
  cases e with
  | ren w => exact ⟨h.1, A, h.2⟩
  | tm V U t f ν =>
      cases t
      case pair a b => exact ⟨h.free, h.focus, h.moves, (Ty.prod.inj h.ty).2⟩
      all_goals exact absurd h.ty (fun e => by cases e)
  | body z V U t f ν =>
      cases t
      case pair a b => exact ⟨h.1.free, h.1.focus, h.1.moves, (Ty.prod.inj h.1.ty).2⟩
      all_goals exact absurd h.1.ty (fun e => by cases e)
  | hide => exact h

/-- The body of a closing introduction, moved along the graft. -/
theorem ty_graft {V : View} {B₀ : Ty} (hB : V.child.tree.SuppTy B₀) {f : Pos → WRef}
    {ν : Root → Name} (l : Pos) :
    B₀.move (upd (posOf f) V.c l) ν = ((B₀.abst 0 V.c).move (posOf f) ν).inst 0 l := by
  have hold : ∀ q, V.tree.Has q → upd (posOf f) V.c l q = posOf f q := fun q hq =>
    upd_ne fun e => V.not_has_bd V.focus (by have h := hq; rw [e] at h; exact h)
  have hs := Tree.suppTy_abst_add hB
  rw [Ty.move_congr (ρ' := upd (posOf f) V.c l) (ν' := ν) (fun q hq => (hold q hq).symm)
    (fun r hr => ⟨(hold _ hr.has).symm, rfl⟩) hs]
  have e := Ty.inst_move (upd (posOf f) V.c l) ν 0 V.c (B₀.abst 0 V.c)
  rw [upd_self] at e
  rw [← e, Ty.inst_abst]

/-- The term entry of a `ν`-object, one move away. -/
theorem TmFits.app {V : View} {B₀ : Ty} (t : Term σ V.child B₀) {f : Pos → WRef}
    {ν : Root → Name} {T : Ty} (h : TmFits L p V (.nu (B₀.abst 0 V.c)) f ν (.nu T)) {l : Pos}
    (ha : L.Arrow p l) : TmFits L p V.child B₀ (updW f V.c (.free l)) ν (T.inst 0 l) := by
  have hne : V.focus ≠ V.c := V.ne_newAt V.here V.focus
  refine ⟨fun q hq => ?_, ?_, ?_, ?_⟩
  · by_cases e : q = V.c
    · subst e
      change updW f _ (.free l) _ = .free (updW f _ (.free l) _).toPos
      rw [updW_self]
      rfl
    · change updW f V.c (.free l) q = .free (updW f V.c (.free l) q).toPos
      rw [updW_ne e]
      exact h.free q ((Tree.has_add hq).resolve_left e)
  · change p = (updW f V.c (.free l) V.focus).toPos
    rw [updW_ne hne]
    exact h.focus
  · rw [posOf_updW]
    exact h.moves.graft V.good V.here (h.focus ▸ ha) (fun e => by cases e)
  · rw [posOf_updW, ty_graft (Term.suppTy t), ← Ty.nu.inj h.ty]

theorem Fits.app (h : e.Fits L p (.nu B)) {l : Pos} (ha : L.Arrow p l) :
    (e.proj (.app (.free l))).Fits L p (B.inst 0 l) := by
  cases e with
  | ren w => exact ⟨h.1, B, h.2, by rw [h.1]; exact ha, rfl⟩
  | tm V U t f ν =>
      cases t
      case nutm t => exact TmFits.app t h ha
      all_goals exact absurd h.ty (fun e => by cases e)
  | body z V U t f ν =>
      cases t
      case nutm t => exact TmFits.app t h.1 ha
      all_goals exact absurd h.1.ty (fun e => by cases e)
  | hide => exact h

theorem Fits.at {t : Pos} (h : e.Fits L p (.at (.free t) A)) :
    (e.proj (.at (.free t))).Fits L t A := by
  have key : ∀ {V : View} {f : Pos → WRef} {ν : Root → Name} {t₀ : Pos} {A₀ : Ty},
      TmFits L p V (.at (.free t₀) A₀) f ν (.at (.free t) A) → (ht : V.tree.Has t₀) →
        TmFits L t (V.at t₀ ht) A₀ f ν A := fun h _ =>
    ⟨h.free, (WRef.free.inj (Ty.at.inj h.ty).1).symm, h.moves, (Ty.at.inj h.ty).2⟩
  cases e with
  | ren w => exact ⟨rfl, h.2⟩
  | tm V U u f ν =>
      cases u
      case atm t₀ ha u => exact key h _
      all_goals exact absurd h.ty (fun e => by cases e)
  | body z V U u f ν =>
      cases u
      case atm t₀ ha u => exact key h.1 _
      all_goals exact absurd h.1.ty (fun e => by cases e)
  | hide => exact h

theorem Fits.opn {y : Addr} (h : e.Fits L p (.opn y B)) (ho : L.Opened y) :
    (e.proj .opn).Fits L p B := by
  have key : ∀ {V : View} {f : Pos → WRef} {ν : Root → Name} {y₀ : Addr} {B₀ : Ty}
      (hy : ∃ X, V.tree.Wit y₀ X),
      TmFits L p V (.opn y₀ B₀) f ν (.opn y B) → TmFits L p (V.openW y₀ hy) B₀ f ν B :=
    fun {V f ν y₀ B₀} _ h => ⟨fun q hq => h.free q (Tree.has_openW hq), h.focus,
      h.moves.openW_into y₀ (by rw [(Ty.opn.inj h.ty).1]; exact ho), (Ty.opn.inj h.ty).2⟩
  cases e with
  | ren w => exact ⟨h.1, y, h.2, ho⟩
  | tm V U u f ν =>
      cases u
      case opm y₀ hy _ u => exact key hy h
      all_goals exact absurd h.ty (fun e => by cases e)
  | body z V U u f ν =>
      cases u
      case opm y₀ hy _ u => exact key hy h.1
      all_goals exact absurd h.1.ty (fun e => by cases e)
  | hide => exact h

/-- ⭐**An entry of `◇⁰_y B` is evidence that `y` is present**: an address of that type, or a
    pair whose evidence moves along. -/
theorem Fits.present {y : Addr} (h : e.Fits L p (.opn y B)) : L.Present y := by
  have key : ∀ {V : View} {f : Pos → WRef} {ν : Root → Name} {y₀ : Addr} {B₀ : Ty},
      V.tree.Present y₀ → TmFits L p V (.opn y₀ B₀) f ν (.opn y B) → L.Present y :=
    fun hp h => (Ty.opn.inj h.ty).1 ▸ h.moves.present hp
  cases e with
  | ren w => exact .inr ⟨w, B, h.2⟩
  | tm V U u f ν =>
      cases u
      case opm y₀ _ hp u => exact key hp h
      all_goals exact absurd h.ty (fun e => by cases e)
  | body z V U u f ν =>
      cases u
      case opm y₀ _ hp u => exact key hp h.1
      all_goals exact absurd h.1.ty (fun e => by cases e)
  | hide => exact h.elim

/-- The content entry of a possible object built on `x`, one move away. -/
theorem TmFits.dia {V : View} {A₀ : Ty} {x : Addr} (hx : ∃ X, V.Ty x (.dia X))
    (u : Term σ (V.diaBody x hx) A₀) {f : Pos → WRef} {ν : Root → Name} {T : Ty}
    (h : TmFits L p V (.dia (A₀.abst 0 V.c)) f ν (.dia T)) {l : Pos} (ha : L.Arrow p l) :
    SubE.FitsW L l (.body ((x.mapW f ν).step (.dia (.free l))) (V.diaBody x hx) A₀ u
      (updW f V.c (.free l)) ν) (T.inst 0 l) := by
  obtain ⟨X, hxp, hxr⟩ := hx
  have hs := (V.good.ref hxr).1
  have hxm : x.mapW f ν = x.move (posOf f) ν := by
    rw [← Addr.mapW_free]
    exact Addr.mapW_congr (fun q hq => h.free q hq) (fun r hr => hr.has) hs
  have hne : V.focus ≠ V.c := V.ne_newAt V.here V.focus
  have hz : ∃ Z, L.Wit ((x.mapW f ν).step (.dia (.free l))) Z := by
    refine ⟨_, X.move (posOf f) ν, ?_, ?_, rfl⟩
    · rw [hxm]
      exact h.moves.ref hxr
    · rw [hxm, Addr.pos_move, hxp]
      change L.Arrow (posOf f V.focus) l
      rw [← h.focus]
      exact ha
  have hold : ∀ q, V.tree.Has q → upd (posOf f) V.c l q = posOf f q := fun q hq =>
    upd_ne fun e => V.not_has_bd V.focus (by have h := hq; rw [e] at h; exact h)
  refine ⟨rfl, hz, fun q hq => ?_, ?_, ?_, ?_⟩
  · have hq' := Tree.has_openW (L := V.child.tree) (y := V.contC x) hq
    by_cases e : q = V.c
    · subst e
      change updW f _ (.free l) _ = .free (updW f _ (.free l) _).toPos
      rw [updW_self]
      rfl
    · change updW f V.c (.free l) q = .free (updW f V.c (.free l) q).toPos
      rw [updW_ne e]
      exact h.free q ((Tree.has_add hq').resolve_left e)
  · change l = (updW f V.c (.free l) V.c).toPos
    rw [updW_self]
    rfl
  · rw [posOf_updW]
    refine ((h.moves.graft V.good V.here (h.focus ▸ ha) (fun e => by cases e)).trans_le
      (Tree.le_openW L _)).openW_into (V.contC x) ?_
    have hc : (V.contC x).move (upd (posOf f) V.c l) ν =
        (x.mapW f ν).step (.dia (.free l)) := by
      simp only [Addr.move, Step.move, WRef.move, upd_self]
      rw [hxm, Addr.move_congr (ρ' := posOf f) (ν' := ν) (fun q hq => hold q hq)
        (fun r hr => ⟨hold _ hr.has, rfl⟩) hs]
    rw [hc]
    obtain ⟨-, hZ⟩ := hz
    exact Tree.opened_openW_self (h.focus ▸ ha).has.2 rfl
  · rw [posOf_updW, ty_graft (Tree.openW_le _ (V.contC x) (Term.suppTy u)), ← Ty.dia.inj h.ty]

/-- ⭐**A possible-object entry's content, one move away.** -/
theorem Fits.dia (h : e.Fits L p (.dia A)) {l : Pos} (ha : L.Arrow p l) :
    (e.proj (.dia (.free l))).FitsW L l (A.inst 0 l) := by
  cases e with
  | ren w => exact ⟨rfl, A, h.2, by rw [h.1]; exact ha, rfl⟩
  | tm V U t f ν =>
      cases t
      case diatm x hx _ u => exact TmFits.dia hx u h ha
      all_goals exact absurd h.ty (fun e => by cases e)
  | body z V U t f ν =>
      cases t
      case diatm x hx _ u => exact TmFits.dia hx u h.1 ha
      all_goals exact absurd h.1.ty (fun e => by cases e)
  | hide => exact h

/-- A content entry that fits a value lands on an opened content. -/
theorem Fits.opened_wIdx {w : WRef} {X : Ty} (h : (e.proj (.dia w)).Fits L p X) :
    L.Opened (e.proj (.dia w)).wIdx := by
  cases e with
  | ren v =>
      cases w with
      | free u =>
          obtain ⟨-, -, -, -, -, ho⟩ := h
          exact ho
      | bnd _ => exact h.2.elim
  | tm V U t f ν =>
      cases t
      case diatm x hx _ u => exact h.2.2
      all_goals exact h.elim
  | body z V U t f ν =>
      cases t
      case diatm x hx _ u => exact h.2.2
      all_goals exact h.elim
  | hide => exact h.elim

end SubE

/-! ## Fitting substitutions -/

namespace Subst

/-- ⭐**A substitution fits** from the tree `L` to `L'`: the positions are there, and the declared
    roots and the opened contents fit, their types substituted. -/
structure Ok (θ : Subst σ) (L L' : Tree) : Prop where
  sk : L.Sk L'
  decl : ∀ r T, L.entry r = some T → (θ.root r).Fits L' r.pos (T.subst θ)
  opened : ∀ y, L.Opened y → ∃ X, L.Wit y X ∧ (θ.at y).Fits L' y.pos.toPos (X.subst θ)

variable {θ : Subst σ} {L L' : Tree}

/-- The entries of the roots of the source are clean. -/
theorem Ok.clean (h : θ.Ok L L') {bd' : ℕ} (hg' : L'.Good bd') :
    ∀ r, L.HasRoot r → (θ.root r).Clean L'.Has :=
  fun r ⟨T, hT⟩ => (h.decl r T hT).clean hg'

/-- ⭐**Every typed address fits**, its type substituted. -/
theorem Ok.fits (h : θ.Ok L L') {bd bd' : ℕ} (hg : L.Good bd) (hg' : L'.Good bd') :
    ∀ {v : Addr} {T : Ty}, L.Ref v T → (θ.at v).Fits L' v.pos.toPos (T.subst θ)
  | .root r, T, hv => h.decl r T hv
  | .step v .fst, _, ⟨_, hv⟩ => (h.fits hg hg' hv).fst
  | .step v .snd, _, ⟨_, hv⟩ => (h.fits hg hg' hv).snd
  | .step v (.app (.free l)), _, ⟨B, hv, ha, e⟩ => by
      subst e
      have hB := (hg.ref hv).2
      rw [Ty.subst_inst (h.clean hg') 0 l (j := 1) hB]
      have ih := h.fits hg hg' hv
      change ((θ.at v).proj (.app (.free l))).Fits L' v.pos.toPos _
      cases hp : v.pos with
      | free q =>
          rw [hp] at ha ih
          exact SubE.Fits.app ih (h.sk.arrow ha)
      | bnd _ => rw [hp] at ha; exact ha.elim
  | .step v (.app (.bnd _)), _, hv => hv.elim
  | .step v (.at u), _, hv => by
      have hu := (hg.ref (v := v) hv).2.1
      cases u with
      | free t => exact (h.fits hg hg' (v := v) hv).at
      | bnd i => exact absurd hu (Nat.not_lt_zero i)
  | .step v (.dia (.free u)), T, hv => by
      obtain ⟨A, hA, -, rfl, ho⟩ := hv
      obtain ⟨X, hX, hf⟩ := h.opened _ ho
      obtain ⟨A', hA', -, rfl⟩ := hX
      rw [Ty.dia.inj (Tree.Ref.unique hA' hA)] at hf
      exact hf
  | .step v (.dia (.bnd _)), _, hv => hv.elim
  | .step v .opn, _, ⟨y, hv, ho⟩ => by
      have ih := h.fits hg hg' hv
      obtain ⟨X, hX, hf⟩ := h.opened y ho
      have ho' : L'.Opened (θ.wit y) := by
        cases y with
        | step y s =>
            cases s
            case dia w => exact SubE.Fits.opened_wIdx hf
            all_goals exact hX.elim
        | root _ => exact hX.elim
      exact ih.opn ho'

/-- ⭐**Every possible content fits one.** -/
theorem Ok.fitsW (h : θ.Ok L L') {bd bd' : ℕ} (hg : L.Good bd) (hg' : L'.Good bd') :
    ∀ {y : Addr} {X : Ty}, L.Wit y X → (θ.at y).FitsW L' y.pos.toPos (X.subst θ)
  | .step v (.dia (.free u)), _, ⟨A, hv, ha, e⟩ => by
      subst e
      have hA := (hg.ref hv).2
      rw [Ty.subst_inst (h.clean hg') 0 u (j := 1) hA]
      have ih := h.fits hg hg' hv
      change ((θ.at v).proj (.dia (.free u))).FitsW L' u _
      cases hp : v.pos with
      | free q =>
          rw [hp] at ha ih
          exact SubE.Fits.dia ih (h.sk.arrow ha)
      | bnd _ => rw [hp] at ha; exact ha.elim
  | .step _ (.dia (.bnd _)), _, hy => hy.elim
  | .root _, _, hy => hy.elim
  | .step _ .fst, _, hy => hy.elim
  | .step _ .snd, _, hy => hy.elim
  | .step _ (.app _), _, hy => hy.elim
  | .step _ (.at _), _, hy => hy.elim
  | .step _ .opn, _, hy => hy.elim

/-- An opened content's image is opened. -/
theorem Ok.opened_wit (h : θ.Ok L L') {bd bd' : ℕ} (hg : L.Good bd) (hg' : L'.Good bd')
    {y : Addr} (ho : L.Opened y) : L'.Opened (θ.wit y) := by
  obtain ⟨X, hX, hf⟩ := h.opened y ho
  have hw := h.fitsW hg hg' hX
  change L'.Opened (θ.at y).wIdx
  generalize θ.at y = e at hf hw
  cases e with
  | ren z => exact hw.2.opened_of_ref hf.2
  | body z _ _ _ _ _ => exact hf.2.2
  | tm _ _ _ _ _ => exact hw.elim
  | hide => exact hf.elim

/-- ⭐**Evidence of presence is substituted**: the content's image is present. -/
theorem Ok.present (h : θ.Ok L L') {bd bd' : ℕ} (hg : L.Good bd) (hg' : L'.Good bd')
    {y : Addr} : L.Present y → L'.Present (θ.wit y)
  | .inl ho => .inl (h.opened_wit hg hg' ho)
  | .inr ⟨_, _, hw⟩ => (h.fits hg hg' hw).present

theorem Ok.mono {L'' : Tree} (h : θ.Ok L L') (h' : L'.Le L'') : θ.Ok L L'' :=
  ⟨h.sk.trans h'.sk, fun r T hr => (h.decl r T hr).mono h',
    fun y hy => (h.opened y hy).imp fun _ h => ⟨h.1, h.2.mono h'⟩⟩

end Subst

end V14
