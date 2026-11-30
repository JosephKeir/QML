import QML.QML_v12m_SlotsFresh

/-!
# QML v12m — presented contexts

Contexts are partial functions on addresses, which is what the machinery wants.  But a function
can declare infinitely many roots (no fresh eigenvariables), or make addresses visible that no
declaration produces.  A **presentation** rules both out: an expression built from the empty
context by declaring free variables and taking modal views, whose denotation is the context.

* `Ctx.Presented Γ` carries the expression as data, so fresh names are computed from it
  (`Ctx.Presented.bound`, `Ctx.Presented.fresh_bound`).  It also gives `Ctx.NoSlots`.
* ⭐It also carries `CtxExpr.Fresh`: **each declaration's name is unused in its own prefix**.  That
  is the locally nameless discipline's own obligation on the user, and the only one — so it belongs
  to what "presented" means rather than travelling as a side condition on the metatheorems.  It is
  what `Ctx.LevelFlat` (hence the view renaming of §2d) is read off.
* Instances follow the proof rules: the empty context, declaring a *fresh* free variable, `□`,
  `◇_x` and `◇⁰_y` views.  Declaring a name the context may already have is no longer a
  presentation, so `Ctx.Presented.insertFree` asks for the freshness the rule itself asks for.
* `Ctx.ofDecls` builds a context from a finite list of declarations `(u, T)`; the head of the list
  is declared last, so it is presented when the names are distinct (`Ctx.presentedOfDecls`).
-/

namespace V12M

/-- How a proof context is built. -/
inductive CtxExpr where
  | empty
  | insertFree (e : CtxExpr) (u : ℕ) (T : VarType)
  | boxIn (e : CtxExpr)
  | diaIn (e : CtxExpr) (x : VarSymb)
  /-- The view of the witness `y` of kind `k` (`◇⁰_y`, or `◇⁰ᵀ_y` at the identity arrow). -/
  | optIn (e : CtxExpr) (k : WitKind) (y : VarSymb)
  /-- ⭐**A witness declared at a fresh root** `u`, of content type `X`: a possible object one
      level out read along the arrow just taken, as the `□` view makes one of each possible
      address (docs §12.57, (P1)).  Like a `□` view's witness, `u` itself is not visible, only its
      content `u.dia` under `◇⁰_u`.  What a node of the growing tree has for its parent's possible
      objects; at the origin an optional variable. -/
  | witAt (e : CtxExpr) (u : ℕ) (X : VarType)
  /-- ⭐**`⇑`'s view** (docs §12.67): one level out, at the home this context was entered from.  Its
      roots are the home's, so it declares no new name. -/
  | up (e : CtxExpr)

/-- Every free variable from here on is unused. -/
def CtxExpr.freeBound : CtxExpr → ℕ
  | .empty => 0
  | .insertFree e u _ => max e.freeBound (u + 1)
  | .boxIn e => e.freeBound
  | .diaIn e _ => e.freeBound
  | .optIn e _ _ => e.freeBound
  | .witAt e u _ => max e.freeBound (u + 1)
  | .up e => e.freeBound

/-- Declare the free variables of a finite list; the head is declared last. -/
def Ctx.ofDecls : List (ℕ × VarType) → Ctx
  | [] => Ctx.empty
  | (u, T) :: ds => (Ctx.ofDecls ds).insert (.free u) T

def CtxExpr.ofDecls : List (ℕ × VarType) → CtxExpr
  | [] => .empty
  | (u, T) :: ds => .insertFree (CtxExpr.ofDecls ds) u T

variable [ModalSys]

/-- ⭐**Declare a witness at the root `free u`**, with arrow witnesses in force (`Opt` on,
    `keepOpt` off); otherwise only the hiding.  As `Ctx.insert` does, it hides every address and
    every other witness at its root (docs §12.78 5), so that a declaration at a root already in
    use keeps up-freshness. -/
def Ctx.addWit (Γ : Ctx) (u : ℕ) (X : VarType) : Ctx where
  ty := fun v => if v.rt = .free u then none else Γ v
  home := Γ.home
  linked := Γ.linked
  wit z := if z.rt = .free u then
      (if ModalSys.Opt = true ∧ ModalSys.keepOpt = false ∧ z = .root (.free u) then some X
        else none)
    else Γ.wit z
  wit_dia z Z hz := by
    by_cases h₁ : z.rt = .free u
    · exact .inl (if_pos (show (VarSymb.step z .dia).rt = .free u from h₁))
    · rw [if_neg h₁] at hz
      rw [if_neg (show ¬ (VarSymb.step z .dia).rt = .free u from h₁)]
      exact Γ.wit_dia z Z hz
  at_coh y U h := by
    split_ifs at h with hb
    have hy : y.rt ≠ .free u := hb
    rw [VarSymb.refAll_congr_rt y (g := Γ.ty) fun v hv => by rw [if_neg (by rw [hv]; exact hy)]]
    exact Γ.at_coh y U h

theorem Ctx.addWit_apply (Γ : Ctx) (u : ℕ) (X : VarType) (v : VarSymb) :
    Γ.addWit u X v = if v.rt = .free u then none else Γ v := rfl

theorem Ctx.addWit_ty_ne {Γ : Ctx} {u : ℕ} {X : VarType} {v : VarSymb} (hv : v.rt ≠ .free u) :
    Γ.addWit u X v = Γ v := if_neg hv

/-- What the declaration declares, `Γ` declared. -/
theorem Ctx.addWit_ty_some {Γ : Ctx} {u : ℕ} {X T : VarType} {v : VarSymb}
    (hv : Γ.addWit u X v = some T) : Γ v = some T := by
  rw [Ctx.addWit_apply] at hv
  split_ifs at hv
  exact hv

/-- At a fresh root the declaration declares what `Γ` does. -/
theorem Ctx.addWit_ty_of_fresh {Γ : Ctx} {u : ℕ} (hu : Γ.RootFresh (.free u)) (X : VarType) :
    (Γ.addWit u X).ty = Γ.ty :=
  funext fun v => by
    change (if v.rt = .free u then none else Γ v) = Γ v
    split_ifs with h
    · exact (hu v h).symm
    · rfl

theorem Ctx.addWit_wit {Γ : Ctx} {u : ℕ} {z : VarSymb} {X Z : VarType}
    (h : (Γ.addWit u X).wit z = some Z) :
    Γ.wit z = some Z ∨ (z = .root (.free u) ∧ Z = X) := by
  change (if _ then _ else _) = _ at h
  split_ifs at h with h₁ hc
  · exact .inr ⟨hc.2.2, (Option.some.inj h).symm⟩
  · exact .inl h

theorem Ctx.addWit_wit_of {Γ : Ctx} {u : ℕ} {X : VarType} (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) (_hu : Γ.RootFresh (.free u)) :
    (Γ.addWit u X).wit (.root (.free u)) = some X := by
  change (if _ then _ else _) = _
  rw [if_pos (show (VarSymb.root (.free u)).rt = .free u from rfl), if_pos ⟨hO, hk, rfl⟩]

theorem Ctx.addWit_wit_ne {Γ : Ctx} {u : ℕ} {z : VarSymb} (X : VarType)
    (hz : z.rt ≠ .free u) : (Γ.addWit u X).wit z = Γ.wit z :=
  if_neg hz

theorem Ctx.addWit_ref_ne {Γ : Ctx} {u : ℕ} (X : VarType) {v : VarSymb} (hv : v.rt ≠ .free u) :
    (Γ.addWit u X).ref v = Γ.ref v :=
  Ctx.ref_congr_rt v fun w hw => Ctx.addWit_ty_ne (by rw [hw]; exact hv)

theorem Ctx.addWit_ref_some {Γ : Ctx} {u : ℕ} {X T : VarType} {v : VarSymb}
    (hv : (Γ.addWit u X).ref v = some T) : Γ.ref v = some T :=
  Ctx.ref_of_ty (fun _ _ h => Ctx.addWit_ty_some h) hv

theorem Ctx.addWit_ref {Γ : Ctx} {u : ℕ} (hu : Γ.RootFresh (.free u)) (X : VarType)
    (v : VarSymb) : (Γ.addWit u X).ref v = Γ.ref v := by
  have h := Ctx.addWit_ty_of_fresh hu X
  induction v with
  | root r => exact congrFun h _
  | step v s ih =>
      simp only [Ctx.ref, ih]
      rw [show (Γ.addWit u X).ty = Γ.ty from h]

/-- Without arrow witnesses in force the declaration adds no witness. -/
theorem Ctx.addWit_off {Γ : Ctx} {u : ℕ} (hu : Γ.RootFresh (.free u)) (X : VarType)
    (h : ¬ (ModalSys.Opt = true ∧ ModalSys.keepOpt = false)) : (Γ.addWit u X).wit = Γ.wit :=
  funext fun z => by
    change (if _ then _ else _) = _
    split_ifs with h₁ h₂
    · exact absurd ⟨h₂.1, h₂.2.1⟩ h
    · exact (hu.wit z h₁).symm
    · rfl

theorem Ctx.le_addWit {Γ : Ctx} {u : ℕ} (hu : Γ.RootFresh (.free u)) (X : VarType) :
    Γ.Le (Γ.addWit u X) := by
  refine ⟨fun v T hv => ?_, fun y Y hy => ?_, fun _ => Ctx.HomeRel.refl _⟩
  · rw [Ctx.addWit_ty_of_fresh hu X]; exact hv
  · by_cases hrt : y.rt = .free u
    · rw [hu.wit y hrt] at hy; cases hy
    · rw [Ctx.addWit_wit_ne X hrt]; exact hy

theorem Ctx.RootFresh.addWit {Γ : Ctx} {r : Root} (h : Γ.RootFresh r) {u : ℕ}
    (hne : r ≠ .free u) (X : VarType) : (Γ.addWit u X).RootFresh r := by
  refine ⟨fun v hv => ?_, fun z hz => ?_⟩
  · rw [Ctx.addWit_ty_ne (by rw [hv]; exact hne)]
    exact h v hv
  · rw [Ctx.addWit_wit_ne X (by rw [hz]; exact hne)]
    exact h.wit z hz

/-- Away from its root a witness root's declaration completes as the context does. -/
theorem Ctx.fullTy_addWit_ne {Γ : Ctx} {u : ℕ} (X : VarType) {v : VarSymb}
    (hv : v.rt ≠ .free u) : (Γ.addWit u X).fullTy v = Γ.fullTy v := by
  by_cases hd : ∃ z, v = .step z .dia
  · obtain ⟨z, rfl⟩ := hd
    rw [Ctx.fullTy_dia, Ctx.fullTy_dia, Ctx.addWit_wit_ne (z := z) X hv, Ctx.addWit_ty_ne hv]
  · rw [Ctx.fullTy_ne fun z he => hd ⟨z, he⟩, Ctx.fullTy_ne fun z he => hd ⟨z, he⟩,
      Ctx.addWit_ty_ne hv]

/-- At its root a witness root's completion declares only the witness's content. -/
theorem Ctx.fullTy_addWit_at {Γ : Ctx} {u : ℕ} {X T : VarType} {v : VarSymb}
    (hv : v.rt = .free u) (h : (Γ.addWit u X).fullTy v = some T) :
    v = .step (.root (.free u)) .dia := by
  by_cases hd : ∃ z, v = .step z .dia
  · obtain ⟨z, rfl⟩ := hd
    rw [Ctx.fullTy_dia] at h
    have hz : z.rt = .free u := hv
    change (match (if z.rt = .free u then
        (if ModalSys.Opt = true ∧ ModalSys.keepOpt = false ∧ z = .root (.free u) then some X
          else none) else Γ.wit z) with
      | some X => some X | none => Γ.addWit u X (.step z .dia)) = some T at h
    rw [if_pos hz] at h
    split_ifs at h with hc
    · rw [hc.2.2]
    · rw [Ctx.addWit_apply, if_pos hv] at h
      cases h
  · rw [Ctx.fullTy_ne fun z he => hd ⟨z, he⟩, Ctx.addWit_apply, if_pos hv] at h
    cases h

/-- ⭐**A witness root keeps the invariant**, fresh or not: its root is hidden but for the
    witness's content, which extends no item and has no declared extension. -/
theorem Ctx.UpFreshW.addWit {Γ : Ctx} (h : Γ.UpFreshW) (u : ℕ) (X : VarType) :
    (Γ.addWit u X).UpFreshW := by
  have hdecl : ∀ {v : VarSymb} {T : VarType}, (Γ.addWit u X).full.ref v = some T →
      v.rt = .free u → ∃ π, v = (VarSymb.step (.root (.free u)) .dia).ext π ∧
        ∀ s ∈ π, s.isStruct = true := by
    intro v T hT hv
    obtain ⟨d, U, hd, π, rfl, -, hπ⟩ := Ctx.ref_decomp _ v hT
    have hdr : d.rt = .free u := by rw [VarSymb.ext_rt] at hv; exact hv
    exact ⟨π, by rw [Ctx.fullTy_addWit_at hdr hd], hπ⟩
  intro Y t q T hY hq hT
  by_cases hYr : Y.rt = .free u
  · obtain ⟨A, hA⟩ := hY.ref
    obtain ⟨π, hYπ, hπ⟩ := hdecl hA hYr
    obtain ⟨ρ, hρ, hρs⟩ := hdecl hT (by rw [VarSymb.ext_rt]; exact hYr)
    rw [hYπ] at hρ
    have hp := congrArg VarSymb.path hρ
    simp only [VarSymb.ext_path, VarSymb.path, List.nil_append,
      List.cons_append, List.append_assoc, List.cons.injEq, true_and] at hp
    have := hρs t (by rw [← hp]; simp)
    rcases hY.step with rfl | rfl <;> cases this
  · have hcongr : ∀ w : VarSymb, w.rt = Y.rt → (Γ.addWit u X).full w = Γ.full w := fun w hw =>
      Ctx.fullTy_addWit_ne X (by rw [hw]; exact hYr)
    have hY' : Γ.full.ItemAt Y t := by
      cases t <;> first
        | exact (hY : False).elim
        | (obtain ⟨A, hA⟩ := hY; exact ⟨A, (Ctx.ref_congr_rt Y hcongr).symm.trans hA⟩)
    refine h Y t q T hY' hq ((Ctx.ref_congr_rt _ fun w hw => hcongr w ?_).symm.trans hT)
    rw [hw, VarSymb.ext_rt]
    rfl

theorem Ctx.UpFreshWH.addWit {Γ : Ctx} (h : Γ.UpFreshWH) (u : ℕ) (X : VarType) :
    (Γ.addWit u X).UpFreshWH :=
  Ctx.UpFreshWH.mk (h.self.addWit u X) fun _ hH => h.home hH

theorem Ctx.SlotsFrom.addWit {Γ : Ctx} {d : ℕ} (h : Γ.SlotsFrom d) (u : ℕ)
    (X : VarType) : (Γ.addWit u X).SlotsFrom d := by
  refine ⟨fun v n hv hn => ?_, fun z n hz hn => ?_,
    fun hU => Ctx.HomeSlots.mk fun _ hH => (h.homes hU).of_home hH,
    fun hU => (h.fresh hU).addWit u X⟩
  · rw [Ctx.addWit_ty_ne (by rw [hv]; exact fun he => by cases he)]
    exact h v n hv hn
  · rw [Ctx.addWit_wit_ne X (by rw [hz]; exact fun he => by cases he)]
    exact h.wit z n hz hn

namespace CtxExpr

def denote : CtxExpr → Ctx
  | .empty => Ctx.empty
  | .insertFree e u T => e.denote.insert (.free u) T
  | .boxIn e => e.denote.boxIn
  | .diaIn e x => e.denote.diaIn x
  | .optIn e k y => e.denote.optInK k y
  | .witAt e u X => e.denote.addWit u X
  | .up e => e.denote.up

/-- ⭐**Fresh at the context and at every home above it**, from the bound. -/
theorem freshH_of_bound : ∀ (e : CtxExpr) (n : ℕ), e.freeBound ≤ n →
    e.denote.RootFresh (.free n) ∧ Ctx.OnHomes (fun H => H.RootFresh (.free n)) e.denote
  | .empty, _, _ => ⟨Ctx.RootFresh.empty _, trivial⟩
  | .insertFree e u T, n, hn =>
      have ih := freshH_of_bound e n (Nat.max_le.mp hn).1
      ⟨ih.1.insert_ne
        (fun he => by
          cases he
          exact absurd (Nat.max_le.mp hn).2 (Nat.not_succ_le_self _)) T,
        Ctx.OnHomes.of_home_eq (Γ := e.denote) rfl ih.2⟩
  | .boxIn e, n, hn =>
      have ih := freshH_of_bound e n hn
      ⟨ih.1.boxIn, Ctx.OnHomes.boxIn ih.1 ih.2⟩
  | .diaIn e x, n, hn =>
      have ih := freshH_of_bound e n hn
      ⟨ih.1.diaIn x, Ctx.OnHomes.diaIn ih.1 ih.2 x⟩
  | .optIn e k y, n, hn =>
      have ih := freshH_of_bound e n hn
      ⟨ih.1.optInK k y, ih.2.of_home_eq (Ctx.optInK_home k y)⟩
  | .witAt e u X, n, hn =>
      have ih := freshH_of_bound e n (Nat.max_le.mp hn).1
      ⟨ih.1.addWit
        (fun he => by
          cases he
          exact absurd (Nat.max_le.mp hn).2 (Nat.not_succ_le_self _)) X,
        Ctx.OnHomes.of_home_eq (Γ := e.denote) rfl ih.2⟩
  | .up e, n, hn =>
      have ih := freshH_of_bound e n hn
      ⟨Ctx.RootFresh.upFrom ih.1 (ih.2.homeD (Ctx.RootFresh.empty _)), ih.2.up⟩

theorem fresh_of_bound (e : CtxExpr) (n : ℕ) (h : e.freeBound ≤ n) :
    e.denote.RootFresh (.free n) :=
  (freshH_of_bound e n h).1

/-- No slot, at the context or at any home above it. -/
theorem slotsH : ∀ (e : CtxExpr), e.denote.SlotsFrom 0 ∧ e.denote.HomeSlots 0
  | .empty => ⟨(Ctx.SlotsFrom.empty _), trivial⟩
  | .insertFree e u T =>
      ⟨(slotsH e).1.insertFree u T, Ctx.HomeSlots.mk fun _ hH => (slotsH e).2.of_home hH⟩
  | .boxIn e => ⟨(slotsH e).1.boxIn, Ctx.HomeSlots.boxIn (slotsH e).1.toSlotsAt (slotsH e).2⟩
  | .diaIn e x => ⟨(slotsH e).1.diaIn x, Ctx.HomeSlots.diaIn (slotsH e).1.toSlotsAt (slotsH e).2 x⟩
  | .optIn e k y => ⟨(slotsH e).1.optInK k y, Ctx.HomeSlots.mk fun _ hH =>
      (slotsH e).2.of_home ((Ctx.optInK_home k y).symm.trans hH)⟩
  | .witAt e u X =>
      ⟨(slotsH e).1.addWit u X, Ctx.HomeSlots.mk fun _ hH => (slotsH e).2.of_home hH⟩
  | .up e => ⟨(slotsH e).1.up (slotsH e).2, (slotsH e).2.up⟩

theorem slots (e : CtxExpr) : e.denote.SlotsFrom 0 := (slotsH e).1

/-- ⭐**The one non-shadowing condition**: a presentation **declares no name already in scope** —
    each free variable is fresh for its own prefix.  This is the *only* obligation on the user, the
    locally nameless discipline's own rule, "do not redeclare a free name the context already has",
    read so that a view counts what it exposes (under `□`, a declared `n : □A` is still in scope as
    `n.box`).  It says nothing about bound variables: slots are never declared in a presented
    context (`Ctx.NoSlots`), so every address it quantifies over is rooted at a name the user chose.

    `Ctx.insert` is a function update, so without this a presentation may redeclare a name that a
    view has already made visible below it, and then no address map can serve both (§2d,
    `Ctx.ViewClean`).  It is therefore a field of `Ctx.Presented`: the metatheorems get
    `Ctx.LevelFlat` from the instance (`Ctx.Presented.levelFlat`) instead of asking for it.
    `CtxExpr.fresh_of_bound` turns the decidable arithmetic criterion `e.freeBound ≤ u` into the
    freshness this asks for, which is how the instances discharge it. -/
def Fresh : CtxExpr → Prop
  | .empty => True
  | .insertFree e u _ => e.Fresh ∧ e.denote.RootFresh (.free u)
  | .boxIn e => e.Fresh
  | .diaIn e _ => e.Fresh
  | .optIn e _ _ => e.Fresh
  | .witAt e u _ => e.Fresh ∧ e.denote.RootFresh (.free u)
  | .up e => e.Fresh ∧ ModalSys.upOn = true

/-- Views are taken at declared witnesses: a `◇_x` view needs `x` declared at a `◇`-type.  Not a
    freshness condition — it is the side condition of the `◇`-rule itself — and needed only where a
    presentation is taken apart constructor by constructor (`BArrow.CtxExpr.chain`). -/
def Views : CtxExpr → Prop
  | .empty => True
  | .insertFree e _ _ => e.Views
  | .boxIn e => e.Views
  | .diaIn e x => e.Views ∧ ∃ X, e.denote.ref x = some (.VTypeDia X)
  | .optIn e k y => e.Views ∧ ∃ X, e.denote.witK k y = some X
  | .witAt e _ _ => e.Views ∧ ModalSys.Opt = true ∧ ModalSys.keepOpt = false
  | .up e => e.Views ∧ e.denote.home.isSome = true

/-- Without the box view of possible objects a presentation has no witnesses, at the context or
    any home, so it takes no `◇⁰` view (`CtxExpr.Views`). -/
theorem wit_noneH (hO : ModalSys.Opt = false) : ∀ e : CtxExpr,
    (∀ y, e.denote.wit y = none) ∧ Ctx.OnHomes (fun H => ∀ y, H.wit y = none) e.denote
  | .empty => ⟨fun _ => rfl, trivial⟩
  | .insertFree e _ _ => ⟨fun y => by
        change (Ctx.insert e.denote _ _).wit y = none
        rw [Ctx.insert_wit]
        split_ifs
        · rfl
        · exact (wit_noneH hO e).1 y,
      Ctx.OnHomes.of_home_eq (Γ := e.denote) rfl (wit_noneH hO e).2⟩
  | .boxIn e => ⟨fun _ => V12M.option_eq_none_of_ne_some fun _ h => (by
        have h' := (Ctx.boxIn_wit (Γ := e.denote).mp h).1
        rw [hO] at h'
        cases h'), Ctx.OnHomes.boxIn (wit_noneH hO e).1 (wit_noneH hO e).2⟩
  | .diaIn e x => ⟨fun _ => V12M.option_eq_none_of_ne_some fun _ h => (by
        have h' := (Ctx.boxIn_wit (Γ := e.denote).mp h).1
        rw [hO] at h'
        cases h'), Ctx.OnHomes.diaIn (wit_noneH hO e).1 (wit_noneH hO e).2 x⟩
  | .optIn e k y' => ⟨fun y => by
        change (e.denote.optInK k y').wit y = none
        rw [Ctx.optInK_wit]; exact (wit_noneH hO e).1 y,
      (wit_noneH hO e).2.of_home_eq (Ctx.optInK_home k y')⟩
  | .witAt e _ _ => ⟨fun y => by
        change (if _ then _ else _) = none
        split_ifs with h₁ h₂
        · rw [hO] at h₂; cases h₂.1
        · rfl
        · exact (wit_noneH hO e).1 y,
      Ctx.OnHomes.of_home_eq (Γ := e.denote) rfl (wit_noneH hO e).2⟩
  | .up e => ⟨fun y => Ctx.upFrom_wit_none (fun h => by rw [hO] at h; cases h.2)
        ((wit_noneH hO e).2.homeD (fun _ => rfl)) y, (wit_noneH hO e).2.up⟩

theorem wit_none (hO : ModalSys.Opt = false) (y : VarSymb) (e : CtxExpr) :
    e.denote.wit y = none :=
  (wit_noneH hO e).1 y

theorem views_optIn_false (hO : ModalSys.Opt = false) {e : CtxExpr} {k : WitKind}
    {y : VarSymb} : ¬ (CtxExpr.optIn e k y).Views := fun h => by
  obtain ⟨X, hX⟩ := h.2
  cases k
  · change e.denote.wit y = some X at hX
    rw [wit_none hO y e] at hX
    cases hX
  · obtain ⟨-, hO', -⟩ := Ctx.witT_spec hX
    rw [hO] at hO'
    cases hO'

/-- A presentation built the way the proof rules build one: non-shadowing, views at witnesses. -/
def Wf (e : CtxExpr) : Prop := e.Fresh ∧ e.Views

end CtxExpr

/-- ⭐A presentation of the context, declaring no name already in scope: found by instance search. -/
class Ctx.Presented (Γ : Ctx) where
  expr : CtxExpr
  fresh : expr.Fresh
  denote_eq : expr.denote = Γ

namespace Ctx.Presented

/-- The first free variable guaranteed unused. -/
def bound (Γ : Ctx) [h : Γ.Presented] : ℕ := h.expr.freeBound

theorem fresh_bound {Γ : Ctx} [h : Γ.Presented] (n : ℕ) (hn : bound Γ ≤ n) :
    Γ.RootFresh (.free n) :=
  h.denote_eq ▸ h.expr.fresh_of_bound n hn

/-- Declaring a fresh free variable presents the extension.  Not an instance: the rule's own
    freshness side condition has to come from somewhere. -/
def insertFree {Γ : Ctx} (h : Γ.Presented) (u : ℕ) (hu : Γ.RootFresh (.free u)) (T : VarType) :
    (Γ.insert (.free u) T).Presented where
  expr := .insertFree h.expr u T
  fresh := ⟨h.fresh, by rw [h.denote_eq]; exact hu⟩
  denote_eq := congrArg (fun Δ => Ctx.insert Δ (.free u) T) h.denote_eq

/-- Declaring a witness at a fresh root presents the extension (`CtxExpr.witAt`). -/
def witAt {Γ : Ctx} (h : Γ.Presented) (u : ℕ) (hu : Γ.RootFresh (.free u)) (X : VarType) :
    (Γ.addWit u X).Presented where
  expr := .witAt h.expr u X
  fresh := ⟨h.fresh, by rw [h.denote_eq]; exact hu⟩
  denote_eq := congrArg (fun Δ => Ctx.addWit Δ u X) h.denote_eq

end Ctx.Presented

instance : Ctx.empty.Presented := ⟨.empty, trivial, rfl⟩

/-- Declaring the first name the presentation guarantees unused: the eigenvariable of the rules. -/
instance {Γ : Ctx} [h : Γ.Presented] {T : VarType} :
    (Γ.insert (.free (Ctx.Presented.bound Γ)) T).Presented :=
  h.insertFree _ (Ctx.Presented.fresh_bound _ le_rfl) T

instance {Γ : Ctx} [h : Γ.Presented] : Γ.boxIn.Presented :=
  ⟨.boxIn h.expr, h.fresh, congrArg Ctx.boxIn h.denote_eq⟩

instance {Γ : Ctx} [h : Γ.Presented] {x : VarSymb} : (Γ.diaIn x).Presented :=
  ⟨.diaIn h.expr x, h.fresh, congrArg (fun Δ => Ctx.diaIn Δ x) h.denote_eq⟩

instance {Γ : Ctx} [h : Γ.Presented] {y : VarSymb} : (Γ.optIn y).Presented :=
  ⟨.optIn h.expr .arrow y, h.fresh, congrArg (fun Δ => Ctx.optIn Δ y) h.denote_eq⟩

instance {Γ : Ctx} [h : Γ.Presented] {y : VarSymb} : (Γ.optInT y).Presented :=
  ⟨.optIn h.expr .ident y, h.fresh, congrArg (fun Δ => Ctx.optInT Δ y) h.denote_eq⟩

instance {Γ : Ctx} [h : Γ.Presented] {k : WitKind} {y : VarSymb} : (Γ.optInK k y).Presented :=
  ⟨.optIn h.expr k y, h.fresh, congrArg (fun Δ => Ctx.optInK Δ k y) h.denote_eq⟩

/-- ⭐`⇑`'s view of a presented context is presented, with `⇑` in force (docs §12.67,
    `CtxExpr.up`).  Not an instance: it needs `upOn`. -/
def Ctx.Presented.up {Γ : Ctx} (h : Γ.Presented) (hU : ModalSys.upOn = true) : Γ.up.Presented :=
  ⟨.up h.expr, ⟨h.fresh, hU⟩, congrArg Ctx.up h.denote_eq⟩

instance (priority := low) {Γ : Ctx} [h : Γ.Presented] : Γ.NoSlots :=
  ⟨h.denote_eq ▸ h.expr.slots⟩

/-- Without arrow witnesses' views a presented context has no witnesses. -/
theorem Ctx.Presented.wit_none (hO : ModalSys.Opt = false) (Γ : Ctx) [h : Γ.Presented]
    (y : VarSymb) : Γ.wit y = none :=
  h.denote_eq ▸ CtxExpr.wit_none hO y h.expr

/-- A presentation declares no slots (the instance's proof, by name). -/
theorem Ctx.Presented.slots0 {Γ : Ctx} (h : Γ.Presented) : Γ.SlotsFrom 0 :=
  h.denote_eq ▸ h.expr.slots

/-! ## Contexts from finite declaration lists -/

theorem CtxExpr.denote_ofDecls : ∀ ds, (CtxExpr.ofDecls ds).denote = Ctx.ofDecls ds
  | [] => rfl
  | (u, T) :: ds => congrArg (fun Δ => Ctx.insert Δ (.free u) T) (denote_ofDecls ds)

omit [ModalSys] in
/-- A name none of the declarations uses is fresh for the context they build. -/
theorem Ctx.ofDecls_rootFresh : ∀ (ds : List (ℕ × VarType)) {u : ℕ}, (∀ p ∈ ds, p.1 ≠ u) →
    (Ctx.ofDecls ds).RootFresh (.free u)
  | [], _, _ => Ctx.RootFresh.empty _
  | (v, T) :: ds, _, h =>
      (Ctx.ofDecls_rootFresh ds (fun p hp => h p (List.mem_cons_of_mem _ hp))).insert_ne
        (fun he => h (v, T) List.mem_cons_self (Root.free.inj he)) T

/-- ⭐Declarations with distinct names present their context: the decidable form of the user's
    obligation. -/
theorem CtxExpr.fresh_ofDecls : ∀ (ds : List (ℕ × VarType)), (ds.map Prod.fst).Nodup →
    (CtxExpr.ofDecls ds).Fresh
  | [], _ => trivial
  | (u, T) :: ds, h => by
      rw [List.map_cons, List.nodup_cons] at h
      refine ⟨fresh_ofDecls ds h.2, ?_⟩
      rw [show (CtxExpr.ofDecls ds).denote = Ctx.ofDecls ds from denote_ofDecls ds]
      exact Ctx.ofDecls_rootFresh ds
        (fun p hp he => h.1 (List.mem_map.mpr (Exists.intro p (And.intro hp he))))

/-- A context written as a list of declarations with distinct names. -/
def Ctx.presentedOfDecls (ds : List (ℕ × VarType)) (hnd : (ds.map Prod.fst).Nodup) :
    (Ctx.ofDecls ds).Presented :=
  ⟨CtxExpr.ofDecls ds, CtxExpr.fresh_ofDecls ds hnd, CtxExpr.denote_ofDecls ds⟩

/-! ## Checks -/

example : (Ctx.ofDecls [(3, .Var), (0, .VTypeBox .Var)]).boxIn.NoSlots :=
  letI := Ctx.presentedOfDecls [(3, .Var), (0, .VTypeBox .Var)] (by decide)
  inferInstance

example :
    letI := Ctx.presentedOfDecls [(3, .Var), (0, .VTypeBox .Var)] (by decide)
    Ctx.Presented.bound ((Ctx.ofDecls [(3, .Var), (0, .VTypeBox .Var)]).boxIn) = 4 := rfl

end V12M
