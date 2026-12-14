import QML.QML_v14_MoveSubst

/-!
# QML v14 — a substitution after a term entry

As V13's `QML_v13_SubstComp`.  Substituting by `θ` and then by `κ` is substituting by one
substitution when each of its entries is `κ` after `θ`'s (`SubE.CompT`): an address goes to `κ`'s
entry for it, a term entry to the term substituted by `κ`.  `SubE.Comp` (SubstLaws) covers only a
`κ` that leaves `θ`'s terms alone; here `κ` reaches into them.  Only term entries that start where
they are used (instantiation's) are needed: their map fixes the target tree `L'`, and they keep
their roots' names.  So instantiation commutes with substitution (`WFF.subst_inst'`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Entries that a map leaves alone -/

/-- An entry whose positions a map fixes is its own image, without renaming. -/
theorem SubE.Moved.refl {ρ : Pos → Pos} {L : Tree} (hρ : ∀ q, L.Has q → ρ q = q) :
    ∀ {e : SubE σ}, e.In L → SubE.Moved ρ (fun r => r.name) e e
  | .hide, _ => .hide
  | .ren w, hi => .ren w (Addr.move_fix hρ hi).symm
  | .tm V T t f ν, hi => by
      have M : V.Moves (fun p => p) V (fun r => r.name) := ⟨rfl, Tree.Moves.of_le (.refl _)⟩
      have := SubE.Moved.tm (ρ := ρ) (ν := fun r => r.name) (f' := f) (ν₁ := ν) t M
        (fun q hq => (hi q hq).1)
        (fun q hq => by rw [(hi q hq).1]; simp only [WRef.move]; rw [hρ _ (hi q hq).2])
        (fun _ _ => rfl)
      rwa [SubE.tm_heq (Ty.move_id T) (Term.move_fix M rfl (fun _ _ => rfl) t)] at this
  | .body z V T t f ν, hi => by
      have M : V.Moves (fun p => p) V (fun r => r.name) := ⟨rfl, Tree.Moves.of_le (.refl _)⟩
      have := SubE.Moved.body (ρ := ρ) (ν := fun r => r.name) (f' := f) (ν₁ := ν) (z := z)
        (z' := z) t M (fun q hq => (hi.2 q hq).1)
        (fun q hq => by rw [(hi.2 q hq).1]; simp only [WRef.move]; rw [hρ _ (hi.2 q hq).2])
        (fun _ _ => rfl) (Addr.move_fix hρ hi.1).symm
      rwa [SubE.body_heq (Ty.move_id T) (Term.move_fix M rfl (fun _ _ => rfl) t)] at this

/-- A substitution fits with any entries that agree on the source's roots. -/
theorem Subst.Ok.congr {θ θ' : Subst σ} {L L' : Tree} (h : θ.Ok L L') {bd : ℕ} (hg : L.Good bd)
    (e : ∀ r, L.HasRoot r → θ.root r = θ'.root r) : θ'.Ok L L' :=
  ⟨h.sk, fun r T hr => e r ⟨T, hr⟩ ▸ h.decl r T hr, fun y hy => (h.opened y hy).imp
    fun X (hX : L.Wit y X ∧ (θ.at y).Fits L' y.pos.toPos X) =>
      ⟨hX.1, Subst.at_congr y (e _ (hg.wit' hX.1).1.rt) ▸ hX.2⟩⟩

theorem Subst.On.congr {θ θ' : Subst σ} {V W : View} (h : θ.On V W)
    (e : ∀ r, V.tree.HasRoot r → θ.root r = θ'.root r) : θ'.On V W :=
  ⟨h.focus, h.bd, h.ok.congr V.good e⟩

theorem Term.subst_heq_arg {θ : Subst σ} {V W : View} (h : θ.On V W) {T T' : Ty} (e : T = T')
    {t : Term σ V T} {t' : Term σ V T'} (ht : HEq t t') :
    HEq (Term.subst h t) (Term.subst h t') := by
  subst e
  cases ht
  rfl

/-- ⭐**A term's substitute depends only on its roots' entries.** -/
theorem Term.subst_congr {θ θ' : Subst σ} {V W : View} (h : θ.On V W) (h' : θ'.On V W)
    (e : ∀ r, V.tree.HasRoot r → θ.root r = θ'.root r) {T : Ty} (t : Term σ V T) :
    Term.subst h t = Term.subst h' t := by
  have MV : V.Moves (fun p => p) V (fun r => r.name) := ⟨rfl, Tree.Moves.of_le (.refl _)⟩
  have MW : W.Moves (fun p => p) W (fun r => r.name) := ⟨rfl, Tree.Moves.of_le (.refl _)⟩
  have k := Term.move_subst h h' MV MW rfl (fun _ _ => rfl) (fun r hr => by
    rw [e r hr]
    exact SubE.Moved.refl (fun _ _ => rfl) (h'.ok.rootIn W.good hr)) t
  exact eq_of_heq ((Term.move_fix MW rfl (fun _ _ => rfl) _).symm.trans (k.trans
    (Term.subst_heq_arg h' (Ty.move_id T) (Term.move_fix MV rfl (fun _ _ => rfl) t))))

/-! ## A substitution after an entry -/

/-- ⭐**`e'` is `κ` after `e`**: an address goes to `κ`'s entry for it; a term entry that starts
    where it is used goes to the term substituted by `κ`.  `L` holds the roots of the entries'
    terms, `L'` is the tree `κ` targets: the entry's map fixes `L'` and sends its own view to free
    references, and its term's roots stay where they are. -/
inductive SubE.CompT (κ : Subst σ) (L L' : Tree) : SubE σ → SubE σ → Prop
  | hide : SubE.CompT κ L L' .hide .hide
  | ren (w : Addr) {e' : SubE σ} (h : e' = κ.at w) : SubE.CompT κ L L' (.ren w) e'
  | tm {V X : View} {T : Ty} (t : Term σ V T) {f : Pos → WRef} (h : κ.On V X)
      (hf : ∀ q, L'.Has q → f q = .free q)
      (hfree : ∀ q, X.tree.Has q → f q = .free (SubE.posOf f q))
      (hV : ∀ r, V.tree.HasRoot r → L.HasRoot r ∧ SubE.posOf f r.pos = r.pos)
      (hX : ∀ q, L'.Has q → X.tree.Has q) :
      SubE.CompT κ L L' (.tm V T t f fun r => r.name)
        (.tm X T (Term.subst h t) f fun r => r.name)
  | body {z z' : Addr} {V X : View} {T : Ty} (t : Term σ V T) {f : Pos → WRef} (h : κ.On V X)
      (hf : ∀ q, L'.Has q → f q = .free q)
      (hfree : ∀ q, X.tree.Has q → f q = .free (SubE.posOf f q))
      (hV : ∀ r, V.tree.HasRoot r → L.HasRoot r ∧ SubE.posOf f r.pos = r.pos)
      (hX : ∀ q, L'.Has q → X.tree.Has q) (hz : z' = (κ.at z).wIdx) :
      SubE.CompT κ L L' (.body z V T t f fun r => r.name)
        (.body z' X T (Term.subst h t) f fun r => r.name)

/-- `κ` after `θ` on the roots of a tree. -/
def Subst.CompTOn (κ θ θ' : Subst σ) (L L' : Tree) (L₀ : Tree) : Prop :=
  ∀ r, L₀.HasRoot r → SubE.CompT κ L L' (θ.root r) (θ'.root r)

namespace SubE

/-- A step `◇` into an entry of `◇A` lands on its possible object's content. -/
theorem Moved.proj_dia_wIdx {ρ : Pos → Pos} {ν : Root → Name} {e e' : SubE σ}
    (h : SubE.Moved ρ ν e e') {L : Tree} {p : Pos} {A : Ty} (hf : e.Fits L p (.dia A))
    (w : WRef) : (e'.proj (.dia w)).wIdx = e'.held.step (.dia w) := by
  have key : ∀ {V V' : View} {U : Ty} (t : Term σ V U) {f f' : Pos → WRef} {π : Pos → Pos}
      {ν₀ ν₁ μ : Root → Name} (M : V.Moves π V' μ), U.move (SubE.posOf f) ν₀ = .dia A →
      (SubE.projTm V' f' ν₁ (U.move π μ) (t.move M) (.dia w)).wIdx =
        (SubE.heldTm V' f' ν₁ (U.move π μ) (t.move M)).step (.dia w) := by
    intro V V' U t f f' π ν₀ ν₁ μ M hU
    cases t
    case diatm A x hx hA u =>
      have eT := (congrArg Ty.dia (M.close (Tree.openW_le V.child.tree (V.contC x)
        (Term.suppTy u)))).symm
      rw [projTm_heq (V := V') (f := f') (ν₀ := ν₁) (T := Ty.move π μ (.dia (A.abst 0 V.c)))
          (t := Term.move M (Term.diatm x hx hA u)) eT (Term.cast_heq _ _),
        heldTm_heq (V := V') (f := f') (ν₀ := ν₁) (T := Ty.move π μ (.dia (A.abst 0 V.c)))
          (t := Term.move M (Term.diatm x hx hA u)) eT (Term.cast_heq _ _)]
      rfl
    all_goals exact absurd hU (fun e => by cases e)
  cases h with
  | hide => exact hf.elim
  | ren w' hw => rfl
  | tm t M _ _ _ => exact key t M hf.ty
  | body t M _ _ _ _ => exact key t M hf.1.ty

end SubE

namespace SubE.CompT

variable {κ : Subst σ} {L L' : Tree}

/-- A base-type term has no steps. -/
theorem _root_.V14.SubE.projTm_base {X : View} {f : Pos → WRef} {ν : Root → Name}
    (t : Term σ X .base) (s : Step) : SubE.projTm X f ν .base t s = .hide := by
  cases t <;> cases s <;> rfl

/-- A possible object of a term entry's view, under `κ` and the entry's map. -/
theorem held_map {V X : View} {f : Pos → WRef} (h : κ.On V X)
    (hf : ∀ q, L'.Has q → f q = .free q)
    (hfree : ∀ q, X.tree.Has q → f q = .free (SubE.posOf f q))
    (hV : ∀ r, V.tree.HasRoot r → L.HasRoot r ∧ SubE.posOf f r.pos = r.pos)
    (hin : ∀ r, L.HasRoot r → (κ.root r).In L') {x : Addr} {X₀ : Ty} (hx : V.Ty x (.dia X₀)) :
    (κ.at (x.mapW f fun r => r.name)).held = (κ.at x).held.mapW f (fun r => r.name) ∧
      ∀ w : WRef, (κ.at ((x.mapW f fun r => r.name).step (.dia w))).wIdx =
        ((κ.at x).held.mapW f (fun r => r.name)).step (.dia w) := by
  have hsx := (V.good.ref hx.2).1
  have em : x.mapW f (fun r => r.name) = x.move (SubE.posOf f) (fun r => r.name) :=
    (Addr.mapW_congr (f' := fun q => .free (SubE.posOf f q))
      (fun q hq => hfree q (h.ok.sk.has q hq)) (fun r hr => hr.has) hsx).trans
      (Addr.mapW_free _ _ x)
  have hρ : ∀ q, L'.Has q → SubE.posOf f q = q := fun q hq => by
    change (f q).toPos = q
    rw [hf q hq]
    rfl
  have hm : SubE.Moved (SubE.posOf f) (fun r => r.name) (κ.at x)
      (κ.at (x.move (SubE.posOf f) fun r => r.name)) :=
    SubE.Moved.at (L := V.tree) (fun r hr => by
      rw [(hV r hr).2]
      exact SubE.Moved.refl hρ (hin r (hV r hr).1)) (fun _ _ => rfl) hsx
  have hfit := h.fits hx
  obtain ⟨Y, hY⟩ := h.held ⟨_, hx⟩
  have eh : (κ.at x).held.mapW f (fun r => r.name) =
      (κ.at x).held.move (SubE.posOf f) (fun r => r.name) :=
    (Addr.mapW_congr (f' := fun q => .free (SubE.posOf f q)) (fun q hq => hfree q hq)
      (fun r hr => hr.has) (X.good.ref hY.2).1).trans (Addr.mapW_free _ _ _)
  rw [em, eh]
  refine ⟨hm.held hfit, fun w => ?_⟩
  change ((κ.at (x.move (SubE.posOf f) fun r => r.name)).proj (.dia w)).wIdx = _
  rw [hm.proj_dia_wIdx hfit w, hm.held hfit]

/-- ⭐**A step into a term entry, and into its image.** -/
theorem projTm {V X : View} {T : Ty} (t : Term σ V T) {f : Pos → WRef} (h : κ.On V X)
    (hf : ∀ q, L'.Has q → f q = .free q)
    (hfree : ∀ q, X.tree.Has q → f q = .free (SubE.posOf f q))
    (hV : ∀ r, V.tree.HasRoot r → L.HasRoot r ∧ SubE.posOf f r.pos = r.pos)
    (hX : ∀ q, L'.Has q → X.tree.Has q) (hin : ∀ r, L.HasRoot r → (κ.root r).In L')
    {P : Pos → Prop} (s : Step) (hs : s.Supp P 0) :
    SubE.CompT κ L L' (SubE.projTm V f (fun r => r.name) T t s)
      (SubE.projTm X f (fun r => r.name) T (Term.subst h t) s) := by
  -- up the new branch, sent to `l`
  have hc : ∀ q, L'.Has q → q ≠ V.c := fun q hq e => h.not_has_c (e ▸ hX q hq)
  have hf' : ∀ l q, L'.Has q → updW f V.c (.free l) q = .free q := fun l q hq => by
    rw [updW_ne (hc q hq)]
    exact hf q hq
  have hfree' : ∀ l q, X.child.tree.Has q →
      updW f V.c (.free l) q = .free (SubE.posOf (updW f V.c (.free l)) q) := fun l q hq => by
    by_cases e : q = V.c
    · rw [e]
      change updW f V.c (.free l) V.c = .free (updW f V.c (.free l) V.c).toPos
      rw [updW_self]
      rfl
    · have hq : X.tree.Has q :=
        (Tree.has_add hq).resolve_left (fun e' => e (e'.trans h.c))
      change updW f V.c (.free l) q = .free (updW f V.c (.free l) q).toPos
      rw [updW_ne e]
      exact hfree q hq
  have hV' : ∀ l r, V.child.tree.HasRoot r →
      L.HasRoot r ∧ SubE.posOf (updW f V.c (.free l)) r.pos = r.pos := fun l r hr => by
    have hr' := Tree.hasRoot_add hr
    refine ⟨(hV r hr').1, ?_⟩
    change (updW f V.c (.free l) r.pos).toPos = r.pos
    rw [updW_ne (V.ne_newAt hr'.has V.focus)]
    exact (hV r hr').2
  have hX' : ∀ q, L'.Has q → X.child.tree.Has q := fun q hq => X.tree_child.sk.has q (hX q hq)
  cases t
  case pair a b =>
    cases s
    · exact .tm a h hf hfree hV hX
    · exact .tm b h hf hfree hV hX
    all_goals exact .hide
  case nutm B u =>
    have eT : Ty.nu (B.abst 0 V.c) = .nu (B.abst 0 X.c) := by rw [h.c]
    rw [projTm_heq (V := X) (f := f) (ν₀ := fun r => r.name) (T := .nu (B.abst 0 V.c))
      (t := Term.subst h (Term.nutm u)) eT (Term.cast_heq _ _) s]
    cases s
    case app w =>
      cases w
      case bnd i => exact absurd hs (Nat.not_lt_zero i)
      case free l =>
        change SubE.CompT κ L L' (.tm V.child B u (updW f V.c (.free l)) _)
          (.tm X.child B (Term.subst h.child u) (updW f X.c (.free l)) _)
        rw [h.c]
        exact .tm u h.child (hf' l) (hfree' l) (hV' l) hX'
    all_goals exact .hide
  case atm t' ha u =>
    cases s
    case «at» w => exact .tm u _ hf hfree hV hX
    all_goals exact .hide
  case diatm A x hx hA u =>
    have eT : Ty.dia (A.abst 0 V.c) = .dia (A.abst 0 X.c) := by rw [h.c]
    rw [projTm_heq (V := X) (f := f) (ν₀ := fun r => r.name) (T := .dia (A.abst 0 V.c))
      (t := Term.subst h (Term.diatm x hx hA u)) eT (Term.cast_heq _ _) s]
    cases s
    case dia w =>
      cases w
      case bnd i => exact absurd hs (Nat.not_lt_zero i)
      case free l =>
        obtain ⟨X₀, hX₀⟩ := hx
        have k := (held_map h hf hfree hV hin hX₀).2 (.free l)
        change SubE.CompT κ L L'
          (.body ((x.mapW f fun r => r.name).step (.dia (.free l))) _ A u
            (updW f V.c (.free l)) _)
          (.body (((κ.at x).held.mapW f fun r => r.name).step (.dia (.free l))) _ A
            (Term.subst (h.diaBody ⟨X₀, hX₀⟩ (h.held ⟨X₀, hX₀⟩)) u) (updW f X.c (.free l)) _)
        rw [h.c]
        exact .body u _ (hf' l)
          (fun q hq => hfree' l q
            (Tree.has_openW (L := X.child.tree) (y := X.contC (κ.at x).held) hq))
          (fun r hr => hV' l r (Tree.hasRoot_openW (L := V.child.tree) (y := V.contC x) hr))
          (fun q hq => (Tree.le_openW X.child.tree (X.contC (κ.at x).held)).sk.has q
            (hX' q hq)) k.symm
    all_goals exact .hide
  case var v hv =>
    exact (SubE.projTm_base _ s).symm ▸ (SubE.projTm_base _ s).symm ▸ .hide
  all_goals cases s <;> exact .hide

/-- ⭐**Steps keep "`κ` after".** -/
theorem proj {e e' : SubE σ} (hc : SubE.CompT κ L L' e e')
    (hin : ∀ r, L.HasRoot r → (κ.root r).In L') {P : Pos → Prop} (s : Step) (hs : s.Supp P 0) :
    SubE.CompT κ L L' (e.proj s) (e'.proj s) := by
  cases hc with
  | hide => exact .hide
  | ren w hw => subst hw; exact .ren _ rfl
  | tm t h hf hfree hV hX => exact projTm t h hf hfree hV hX hin s hs
  | body t h hf hfree hV hX _ => exact projTm t h hf hfree hV hX hin s hs

end SubE.CompT

/-- "`κ` after", at every address. -/
theorem Subst.CompTOn.at {κ θ θ' : Subst σ} {L L' L₀ : Tree} (hc : κ.CompTOn θ θ' L L' L₀)
    (hin : ∀ r, L.HasRoot r → (κ.root r).In L') {P : Pos → Prop} :
    ∀ {v : Addr}, v.Supp P L₀.HasRoot 0 → SubE.CompT κ L L' (θ.at v) (θ'.at v)
  | .root r, hr => hc r hr
  | .step v s, hr => (Subst.CompTOn.at hc hin (v := v) hr.1).proj hin s hr.2

namespace SubE.CompT

variable {κ : Subst σ} {L L' : Tree}

/-- ⭐**An entry's term, substituted, is the composed entry's.** -/
theorem toTerm {W Y : View} (hκ : κ.On W Y) {e e' : SubE σ} (hc : SubE.CompT κ L L' e e')
    (hin : ∀ r, L.HasRoot r → (κ.root r).In L') (he : e.Fits W.tree W.focus .base)
    (he' : e'.Fits Y.tree Y.focus .base) : Term.subst hκ (e.toTerm he) = e'.toTerm he' := by
  have key : ∀ {V X : View} {U : Ty} (t : Term σ V U) {f : Pos → WRef} (h : κ.On V X),
      (∀ q, L'.Has q → f q = .free q) →
      (∀ r, V.tree.HasRoot r → L.HasRoot r ∧ SubE.posOf f r.pos = r.pos) →
      ∀ (h₁ : TmFits W.tree W.focus V U f (fun r => r.name) .base)
        (h₂ : TmFits Y.tree Y.focus X U f (fun r => r.name) .base),
      HEq (Term.subst hκ (Term.move ⟨h₁.focus, h₁.moves⟩ t))
        (Term.move ⟨h₂.focus, h₂.moves⟩ (Term.subst h t)) := by
    intro V X U t f h hf hV h₁ h₂
    have hρ : ∀ q, L'.Has q → SubE.posOf f q = q := fun q hq => by
      change (f q).toPos = q
      rw [hf q hq]
      rfl
    refine (Term.move_subst h hκ ⟨h₁.focus, h₁.moves⟩ ⟨h₂.focus, h₂.moves⟩ rfl
      (fun _ _ => rfl) (fun r hr => ?_) t).symm
    obtain ⟨hL, hp⟩ := hV r hr
    rw [hp]
    exact SubE.Moved.refl hρ (hin r hL)
  cases hc with
  | hide => exact he.elim
  | ren w hw => exact SubE.toTerm_congr hw.symm _ _
  | tm t h hf _ hV _ =>
      exact eq_of_heq ((Term.subst_cast_heq _ _ _).trans ((key t h hf hV he he').trans
        (Term.cast_heq _ _).symm))
  | body t h hf _ hV _ _ =>
      exact eq_of_heq ((Term.subst_cast_heq _ _ _).trans ((key t h hf hV he.1 he'.1).trans
        (Term.cast_heq _ _).symm))

/-- The composed possible object. -/
theorem held {e e' : SubE σ} (hc : SubE.CompT κ L L' e e')
    (hin : ∀ r, L.HasRoot r → (κ.root r).In L') {M : Tree} {p : Pos} {A : Ty}
    (he : e.Fits M p (.dia A)) : (κ.at e.held).held = e'.held := by
  have key : ∀ {V X : View} {U : Ty} (t : Term σ V U) {f : Pos → WRef} (h : κ.On V X),
      (∀ q, L'.Has q → f q = .free q) →
      (∀ q, X.tree.Has q → f q = .free (SubE.posOf f q)) →
      (∀ r, V.tree.HasRoot r → L.HasRoot r ∧ SubE.posOf f r.pos = r.pos) →
      U.move (SubE.posOf f) (fun r => r.name) = .dia A →
      (κ.at (SubE.heldTm V f (fun r => r.name) U t)).held =
        SubE.heldTm X f (fun r => r.name) U (Term.subst h t) := by
    intro V X U t f h hf hfree hV hU
    cases t
    case diatm A' x hx hA u =>
      have eT : Ty.dia (A'.abst 0 V.c) = .dia (A'.abst 0 X.c) := by rw [h.c]
      rw [SubE.heldTm_heq (V := X) (f := f) (ν₀ := fun r => r.name)
        (T := .dia (A'.abst 0 V.c)) (t := Term.subst h (Term.diatm x hx hA u)) eT
        (Term.cast_heq _ _)]
      obtain ⟨X₀, hX₀⟩ := hx
      exact (held_map h hf hfree hV hin hX₀).1
    all_goals exact absurd hU (fun e => by cases e)
  cases hc with
  | hide => exact he.elim
  | ren w hw => rw [hw]; rfl
  | tm t h hf hfree hV _ => exact key t h hf hfree hV he.ty
  | body t h hf hfree hV _ _ => exact key t h hf hfree hV he.1.ty

/-- The composed possible content. -/
theorem wIdx {e e' : SubE σ} (h : SubE.CompT κ L L' e e') {M : Tree} {p : Pos} {X : Ty}
    (he : e.FitsW M p X) : (κ.at e.wIdx).wIdx = e'.wIdx := by
  cases h with
  | hide => exact he.elim
  | ren w hw => rw [hw]; rfl
  | tm _ _ _ _ _ _ => exact he.elim
  | body _ _ _ _ _ _ hz => exact hz.symm

end SubE.CompT

/-! ## Substituting twice -/

mutual
  theorem Func.subst_subst {κ θ θ' : Subst σ} {L L' : Tree} :
      ∀ {V W X X' : View} (hθ : θ.On V W) (hκ : κ.On W X) (hθ' : θ'.On V X'), X = X' →
        κ.CompTOn θ θ' L L' V.tree → (∀ r, L.HasRoot r → (κ.root r).In L') →
        ∀ {n : ℕ} (g : Func σ V n), HEq (Func.subst hκ (Func.subst hθ g)) (Func.subst hθ' g)
    | _, _, _, _, _, _, _, eX, _, _, _, .F _ => by subst eX; rfl
    | _, _, _, _, hθ, hκ, hθ', eX, hc, hin, _, .eval g t => by
        subst eX
        have k₁ := eq_of_heq (Func.subst_subst hθ hκ hθ' rfl hc hin g)
        have k₂ := eq_of_heq (Term.subst_subst hθ hκ hθ' rfl hc hin t)
        simp only [Func.subst]
        rw [k₁, k₂]

  /-- ⭐**Substituting by `θ` then `κ` is substituting by `κ` after `θ`**, term entries
      included. -/
  theorem Term.subst_subst {κ θ θ' : Subst σ} {L L' : Tree} :
      ∀ {V W X X' : View} (hθ : θ.On V W) (hκ : κ.On W X) (hθ' : θ'.On V X'), X = X' →
        κ.CompTOn θ θ' L L' V.tree → (∀ r, L.HasRoot r → (κ.root r).In L') →
        ∀ {T : Ty} (t : Term σ V T), HEq (Term.subst hκ (Term.subst hθ t)) (Term.subst hθ' t)
    | V, _, _, _, hθ, hκ, hθ', eX, hc, hin, _, .var v hv => by
        subst eX
        exact heq_of_eq ((hc.at hin (V.good.ref hv.2).1).toTerm hκ hin _ _)
    | _, _, _, _, hθ, hκ, hθ', eX, hc, hin, _, .func g => by
        subst eX
        have k := eq_of_heq (Func.subst_subst hθ hκ hθ' rfl hc hin g)
        simp only [Term.subst]
        rw [k]
    | _, _, _, _, _, _, _, eX, _, _, _, .unit => by subst eX; rfl
    | _, _, _, _, hθ, hκ, hθ', eX, hc, hin, _, .pair t s => by
        subst eX
        exact Term.pair_heq rfl rfl (Term.subst_subst hθ hκ hθ' rfl hc hin t)
          (Term.subst_subst hθ hκ hθ' rfl hc hin s)
    | _, _, _, _, hθ, hκ, hθ', eX, hc, hin, _, .nutm t => by
        subst eX
        refine (Term.subst_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.nutm_heq rfl (Term.subst_subst hθ.child hκ.child hθ'.child rfl
            (fun r hr => hc r (Tree.hasRoot_add hr)) hin t)).trans (Term.cast_heq _ _).symm))
    | V, _, _, _, hθ, hκ, hθ', eX, hc, hin, _, .atm t ha u => by
        subst eX
        exact Term.atm_heq rfl rfl _ _
          (Term.subst_subst (V := V.at t ha.has.2) _ _ _ rfl hc hin u)
    | V, _, _, _, hθ, hκ, hθ', eX, hc, hin, _, .diatm x hx hA u => by
        subst eX
        have ex : (κ.at (θ.at x).held).held = (θ'.at x).held := hx.elim fun _ hX =>
          (hc.at hin (V.good.ref hX.2).1).held hin (hθ.fits hX)
        refine (Term.subst_cast_heq _ _ _).trans ((Term.cast_heq _ _).trans
          ((Term.diatm_heq ex rfl _ _ _ _
            (Term.subst_subst (V := V.diaBody x hx) _ _ _ (View.diaBody_congr ex _ _)
              (fun r hr => hc r (Tree.hasRoot_add
                (Tree.hasRoot_openW (L := V.child.tree) (y := V.contC x) hr))) hin u)).trans
            (Term.cast_heq _ _).symm))
end

theorem Rel.subst_subst {κ θ θ' : Subst σ} {L L' : Tree} :
    ∀ {V W X X' : View} (hθ : θ.On V W) (hκ : κ.On W X) (hθ' : θ'.On V X'), X = X' →
      κ.CompTOn θ θ' L L' V.tree → (∀ r, L.HasRoot r → (κ.root r).In L') →
      ∀ {n : ℕ} (r : Rel σ V n), HEq (Rel.subst hκ (Rel.subst hθ r)) (Rel.subst hθ' r)
  | _, _, _, _, _, _, _, eX, _, _, _, .R _ => by subst eX; rfl
  | _, _, _, _, hθ, hκ, hθ', eX, hc, hin, _, .eval r t => by
      subst eX
      have k₁ := eq_of_heq (Rel.subst_subst hθ hκ hθ' rfl hc hin r)
      have k₂ := eq_of_heq (Term.subst_subst hθ hκ hθ' rfl hc hin t)
      simp only [Rel.subst]
      rw [k₁, k₂]

/-! ### Under a binder -/

/-- "`κ` after" survives a change of `κ` at a root that is new for the target. -/
theorem SubE.CompT.set {κ : Subst σ} {L L' M : Tree} {bd : ℕ} (hg : M.Good bd) {r₀ : Root}
    (hn : ¬ M.HasRoot r₀) (hLM : ∀ r, L.HasRoot r → M.HasRoot r) {e e' : SubE σ}
    (hc : SubE.CompT κ L L' e e') {p : Pos} {T : Ty} (hf : e.Fits M p T) (e₀ : SubE σ) :
    SubE.CompT (κ.set r₀ e₀) L L' e e' := by
  have hne : ∀ r, L.HasRoot r → r ≠ r₀ := fun r hr e => hn (e ▸ hLM r hr)
  cases hc with
  | hide => exact .hide
  | ren w hw =>
      exact .ren w (hw.trans
        (Subst.at_set fun e => hn (by rw [← e]; exact (hg.ref hf.2).1.rt)).symm)
  | @tm V X T t f h hf' hfree hV hX =>
      have eq : ∀ r, V.tree.HasRoot r → κ.root r = (κ.set r₀ e₀).root r := fun r hr =>
        (Subst.set_ne (hne r (hV r hr).1)).symm
      have h' := h.congr eq
      rw [Term.subst_congr h h' eq t]
      exact .tm t h' hf' hfree hV hX
  | @body z z' V X T t f h hf' hfree hV hX hz =>
      have eq : ∀ r, V.tree.HasRoot r → κ.root r = (κ.set r₀ e₀).root r := fun r hr =>
        (Subst.set_ne (hne r (hV r hr).1)).symm
      have h' := h.congr eq
      rw [Term.subst_congr h h' eq t]
      refine .body t h' hf' hfree hV hX (hz.trans ?_)
      obtain ⟨Z, hZ⟩ := hf.2.1
      rw [Subst.at_set fun e => hn (by rw [← e]; exact (hg.wit' hZ).1.rt)]

/-- ⭐**"`κ` after" passes under a binder.** -/
theorem Subst.CompTOn.bind {κ θ θ' : Subst σ} {L L' : Tree} {Γ Δ Ω : Ctx} (hθ : θ.OnC Γ Δ)
    (hLΔ : ∀ r, L.HasRoot r → Δ.tree.HasRoot r) (hc : κ.CompTOn θ θ' L L' Γ.tree) (T : Ty)
    (hT : Γ.toView.WfTy T) :
    (κ.under Δ.focus Δ.sd Ω.sd).CompTOn (θ.under Γ.focus Γ.sd Δ.sd) (θ'.under Γ.focus Γ.sd Ω.sd)
      L L' (Γ.bind T hT).tree := fun r hr => by
  rcases Ctx.hasRoot_bind hr with rfl | hr'
  · unfold Subst.under
    rw [Subst.set_self, Subst.set_self, hθ.view.focus]
    exact .ren _ (Subst.set_self _ _ _).symm
  · have hne : r ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := fun e => Tree.not_hasRoot_slot
      (Tree.slotsBelow_nextSlot _) Γ.focus (e ▸ hr')
    unfold Subst.under
    rw [Subst.set_ne hne, Subst.set_ne hne]
    obtain ⟨U, hU⟩ := hr'
    exact (hc r ⟨U, hU⟩).set Δ.good (Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot _) _) hLΔ
      (hθ.view.ok.decl r U hU) _

/-- `κ`'s entries stay in the base target, under a binder. -/
theorem Subst.under_in {κ : Subst σ} {L L' : Tree} {Δ : Ctx} {d : ℕ}
    (hLΔ : ∀ r, L.HasRoot r → Δ.tree.HasRoot r) (hin : ∀ r, L.HasRoot r → (κ.root r).In L') :
    ∀ r, L.HasRoot r → ((κ.under Δ.focus Δ.sd d).root r).In L' := fun r hr => by
  unfold Subst.under
  rw [Subst.set_ne fun e => Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot _) Δ.focus
    (e ▸ hLΔ r hr)]
  exact hin r hr

/-- ⭐⭐**Substituting a formula by `θ` then `κ` is substituting it by `κ` after `θ`**, term
    entries included. -/
theorem WFF.subst_subst {Γ : Ctx} (φ : WFF σ Γ) : ∀ {κ θ θ' : Subst σ} {L L' : Tree} {Δ Ω Ω' : Ctx}
    (hθ : θ.OnC Γ Δ) (hκ : κ.OnC Δ Ω) (hθ' : θ'.OnC Γ Ω'), Ω = Ω' →
    (∀ r, L.HasRoot r → Δ.tree.HasRoot r) → κ.CompTOn θ θ' L L' Γ.tree →
    (∀ r, L.HasRoot r → (κ.root r).In L') →
    HEq (WFF.subst hκ (WFF.subst hθ φ)) (WFF.subst hθ' φ) := by
  induction φ with
  | atom r =>
      intro κ θ θ' L L' Δ Ω Ω' hθ hκ hθ' eΩ _ hc hin
      subst eΩ
      simp only [WFF.subst]
      rw [eq_of_heq (Rel.subst_subst hθ.view hκ.view hθ'.view rfl hc hin r)]
  | eq s t =>
      intro κ θ θ' L L' Δ Ω Ω' hθ hκ hθ' eΩ _ hc hin
      subst eΩ
      simp only [WFF.subst]
      rw [eq_of_heq (Term.subst_subst hθ.view hκ.view hθ'.view rfl hc hin s),
        eq_of_heq (Term.subst_subst hθ.view hκ.view hθ'.view rfl hc hin t)]
  | top => intro _ _ _ _ _ _ _ _ _ _ _ eΩ _ _ _; subst eΩ; rfl
  | bot => intro _ _ _ _ _ _ _ _ _ _ _ eΩ _ _ _; subst eΩ; rfl
  | and φ ψ i₁ i₂ =>
      intro κ θ θ' L L' Δ Ω Ω' hθ hκ hθ' eΩ hL hc hin
      subst eΩ
      simp only [WFF.subst]
      rw [eq_of_heq (i₁ hθ hκ hθ' rfl hL hc hin), eq_of_heq (i₂ hθ hκ hθ' rfl hL hc hin)]
  | or φ ψ i₁ i₂ =>
      intro κ θ θ' L L' Δ Ω Ω' hθ hκ hθ' eΩ hL hc hin
      subst eΩ
      simp only [WFF.subst]
      rw [eq_of_heq (i₁ hθ hκ hθ' rfl hL hc hin), eq_of_heq (i₂ hθ hκ hθ' rfl hL hc hin)]
  | imp φ ψ i₁ i₂ =>
      intro κ θ θ' L L' Δ Ω Ω' hθ hκ hθ' eΩ hL hc hin
      subst eΩ
      simp only [WFF.subst]
      rw [eq_of_heq (i₁ hθ hκ hθ' rfl hL hc hin), eq_of_heq (i₂ hθ hκ hθ' rfl hL hc hin)]
  | all T hT φ ih =>
      intro κ θ θ' L L' Δ Ω Ω' hθ hκ hθ' eΩ hL hc hin
      subst eΩ
      simp only [WFF.subst]
      exact heq_of_eq (WFF.all_congr rfl _ _ (ih _ _ _ rfl
        (fun r hr => (Tree.le_modify fun ℓ hℓ =>
          Layer.le_bindF (Tree.slotsBelow_nextSlot _ _ ℓ hℓ) _).hasRoot (hL r hr))
        (hc.bind hθ hL T hT) (Subst.under_in hL hin)))
  | ex T hT φ ih =>
      intro κ θ θ' L L' Δ Ω Ω' hθ hκ hθ' eΩ hL hc hin
      subst eΩ
      simp only [WFF.subst]
      exact heq_of_eq (WFF.ex_congr rfl _ _ (ih _ _ _ rfl
        (fun r hr => (Tree.le_modify fun ℓ hℓ =>
          Layer.le_bindF (Tree.slotsBelow_nextSlot _ _ ℓ hℓ) _).hasRoot (hL r hr))
        (hc.bind hθ hL T hT) (Subst.under_in hL hin)))
  | nu m hm φ ih =>
      intro κ θ θ' L L' Δ Ω Ω' hθ hκ hθ' eΩ hL hc hin
      subst eΩ
      simp only [WFF.subst]
      exact heq_of_eq (WFF.nu_congr rfl _ _
        (ih _ _ _ rfl (fun r hr => (Δ.inc_nu _ _).tree.hasRoot (hL r hr))
          (fun r hr => hc r (Tree.hasRoot_add hr)) hin))
  | goto t ha φ ih =>
      intro κ θ θ' L L' Δ Ω Ω' hθ hκ hθ' eΩ hL hc hin
      subst eΩ
      simp only [WFF.subst]
      exact heq_of_eq (WFF.goto_congr rfl _ _ (ih _ _ _ rfl hL hc hin))
  | opn y hy φ ih =>
      intro κ θ θ' L L' Δ Ω Ω' hθ hκ hθ' eΩ hL hc hin
      subst eΩ
      have ew : (κ.at (θ.at y).wIdx).wIdx = (θ'.at y).wIdx := hy.elim fun _ hX =>
        (hc.at hin ((View.good _).wit' hX).1).wIdx (hθ.view.ok.fitsW (View.good _) Δ.good hX)
      simp only [WFF.subst]
      exact heq_of_eq (WFF.opn_congr ew _ _ (ih _ _ _ (Ctx.openW_congr ew _ _)
        (fun r hr => (Δ.inc_openW _ _).tree.hasRoot (hL r hr))
        (fun r hr => hc r (Tree.hasRoot_openW hr)) hin))

/-- ⭐⭐**Instantiation commutes with substitution**: substituting an instance is instantiating the
    substituted body at the substituted term. -/
theorem WFF.subst_inst' {κ : Subst σ} {Γ Δ : Ctx} (h : κ.OnC Γ Δ) {T : Ty}
    {hT : Γ.toView.WfTy T} {hT' : Δ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT))
    (t : Term σ Γ.toView T) :
    WFF.subst h (φ.inst t) = (WFF.subst (h.bind T hT hT') φ).inst (Term.subst h.view t) := by
  have hk' : (κ.set ⟨Γ.focus, .bnd Γ.sd⟩ (Term.subst h.view t).ent).OnC (Γ.bind T hT) Δ :=
    h.set ((Term.subst h.view t).ent_fits (.refl _))
  refine (eq_of_heq (WFF.subst_subst φ _ h hk' rfl (L := Γ.tree) (L' := Δ.tree)
    (fun _ hr => hr) (fun r hr => ?_) fun r hr => h.view.ok.rootIn Δ.good hr)).trans
    (WFF.subst_instE h _ hk' φ).symm
  unfold Subst.inst
  by_cases hs : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · rw [hs, Subst.set_self, Subst.set_self]
    exact .tm t h.view (fun _ _ => rfl) (fun _ _ => rfl) (fun r hr => ⟨hr, rfl⟩) fun _ h => h
  · rw [Subst.set_ne hs, Subst.set_ne hs]
    exact .ren _ rfl

/-! ## A substitution that leaves a formula alone -/

/-- ⭐**A substitution that leaves a term's roots alone leaves the term alone.** -/
theorem Term.subst_idOn {θ : Subst σ} {V : View} (h : θ.On V V)
    (hid : θ.IdOn (fun p => p) V.tree (fun r => r.name)) {T : Ty} (t : Term σ V T) :
    Term.subst h t = t := by
  have M : V.Moves (fun p => p) V (fun r => r.name) := ⟨rfl, Tree.Moves.of_le (.refl _)⟩
  have k := Term.move_fix M rfl (fun _ _ => rfl) t
  exact eq_of_heq ((Term.subst_heq_arg h (Ty.move_id T).symm k.symm).trans
    ((Term.subst_move_id M M h rfl (fun _ _ => rfl) hid t).trans k))

theorem Rel.subst_idOn {θ : Subst σ} {V : View} (h : θ.On V V)
    (hid : θ.IdOn (fun p => p) V.tree (fun r => r.name)) :
    {n : ℕ} → (r : Rel σ V n) → Rel.subst h r = r
  | _, .R _ => rfl
  | _, .eval r t => by simp only [Rel.subst, Rel.subst_idOn h hid r, Term.subst_idOn h hid t]

/-- Leaving roots alone passes under a binder. -/
theorem Subst.IdOn.under {θ : Subst σ} {Γ : Ctx}
    (hid : θ.IdOn (fun p => p) Γ.tree (fun r => r.name)) (T : Ty) (hT : Γ.toView.WfTy T) :
    (θ.under Γ.focus Γ.sd Γ.sd).IdOn (fun p => p) (Γ.bind T hT).tree (fun r => r.name) :=
  fun r hr => by
  change (θ.under Γ.focus Γ.sd Γ.sd).root r = .ren (.root r)
  unfold Subst.under
  rcases Ctx.hasRoot_bind hr with rfl | hr'
  · rw [Subst.set_self]
  · rw [Subst.set_ne fun e => Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot _) Γ.focus
      (e ▸ hr')]
    exact hid r hr'

/-- ⭐**A substitution that leaves a formula's roots alone leaves the formula alone.** -/
theorem WFF.subst_idOn {Γ : Ctx} (φ : WFF σ Γ) : ∀ {θ : Subst σ} {Δ : Ctx} (h : θ.OnC Γ Δ),
    Γ = Δ → θ.IdOn (fun p => p) Γ.tree (fun r => r.name) → HEq (WFF.subst h φ) φ := by
  induction φ with
  | atom r =>
      intro θ Δ h e hid
      subst e
      simp only [WFF.subst]
      rw [Rel.subst_idOn h.view hid r]
  | eq s t =>
      intro θ Δ h e hid
      subst e
      simp only [WFF.subst]
      rw [Term.subst_idOn h.view hid s, Term.subst_idOn h.view hid t]
  | top => intro _ _ _ e _; subst e; rfl
  | bot => intro _ _ _ e _; subst e; rfl
  | and φ ψ i₁ i₂ =>
      intro θ Δ h e hid
      subst e
      simp only [WFF.subst]
      rw [eq_of_heq (i₁ h rfl hid), eq_of_heq (i₂ h rfl hid)]
  | or φ ψ i₁ i₂ =>
      intro θ Δ h e hid
      subst e
      simp only [WFF.subst]
      rw [eq_of_heq (i₁ h rfl hid), eq_of_heq (i₂ h rfl hid)]
  | imp φ ψ i₁ i₂ =>
      intro θ Δ h e hid
      subst e
      simp only [WFF.subst]
      rw [eq_of_heq (i₁ h rfl hid), eq_of_heq (i₂ h rfl hid)]
  | all T hT φ ih =>
      intro θ Δ h e hid
      subst e
      simp only [WFF.subst]
      exact heq_of_eq (WFF.all_congr rfl _ _ (ih _ rfl (Subst.IdOn.under hid T hT)))
  | ex T hT φ ih =>
      intro θ Δ h e hid
      subst e
      simp only [WFF.subst]
      exact heq_of_eq (WFF.ex_congr rfl _ _ (ih _ rfl (Subst.IdOn.under hid T hT)))
  | nu m hm φ ih =>
      intro θ Δ h e hid
      subst e
      simp only [WFF.subst]
      exact heq_of_eq (WFF.nu_congr rfl _ _ (ih _ rfl fun r hr => hid r (Tree.hasRoot_add hr)))
  | goto t ha φ ih =>
      intro θ Δ h e hid
      subst e
      simp only [WFF.subst]
      exact heq_of_eq (WFF.goto_congr rfl _ _ (ih _ rfl hid))
  | opn y hy φ ih =>
      intro θ Δ h e hid
      subst e
      have hs := hy.elim fun _ hX => ((View.good _).wit' hX).1
      have ew : θ.wit y = y := by
        change (θ.at y).wIdx = y
        have k := hid.at hs
        rw [Addr.move_id] at k
        rw [k]
        rfl
      simp only [WFF.subst]
      exact heq_of_eq (WFF.opn_congr ew _ _ (ih _ (Ctx.openW_congr ew.symm _ _)
        (hid.openW y)))

end V14
