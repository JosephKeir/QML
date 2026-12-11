import QML.QML_v14_Proof

/-!
# QML v14 — laws of moving

* ⭐`Term.move_fix`, `WFF.move_fix`: a move into the same context whose map fixes the tree's
  positions, roots keeping their names, changes nothing.  Weakening along the identity inclusion
  is the identity (`WFF.wk_self`).

Stated as `HEq`, since a moved term's type is the moved type; the congruence lemmas for the formers
carry the type equations.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Fixed syntax -/

/-- A map fixing the tree's positions, roots keeping their names, fixes what the tree supports. -/
theorem Addr.move_fix {L : Tree} {ρ : Pos → Pos} (hρ : ∀ p, L.Has p → ρ p = p) {k : ℕ}
    {v : Addr} (hv : v.Supp L.Has L.HasRoot k) : v.move ρ (fun r => r.name) = v :=
  (Addr.move_congr (ρ' := fun p => p) (ν' := fun r => r.name) hρ
    (fun _ hr => ⟨hρ _ hr.has, rfl⟩) hv).trans (Addr.move_id v)

theorem Ty.move_fix {L : Tree} {ρ : Pos → Pos} (hρ : ∀ p, L.Has p → ρ p = p) {k : ℕ}
    {A : Ty} (hA : A.Supp L.Has L.HasRoot k) : A.move ρ (fun r => r.name) = A :=
  (Ty.move_congr (ρ' := fun p => p) (ν' := fun r => r.name) hρ
    (fun _ hr => ⟨hρ _ hr.has, rfl⟩) hA).trans (Ty.move_id A)

/-- A map fixing a tree, sending a new branch to itself, fixes the tree with the branch. -/
theorem fix_add {L : Tree} {ρ : Pos → Pos} (hρ : ∀ p, L.Has p → ρ p = p) (c : Pos) (f : Bool) :
    ∀ p, (L.add c f).Has p → upd ρ c c p = p := fun p hp => by
  by_cases e : p = c
  · subst e
    exact upd_self _ _ _
  · rw [upd_ne e]
    exact hρ p ((Tree.has_add hp).resolve_left e)

theorem fix_openW {L : Tree} {ρ : Pos → Pos} (hρ : ∀ p, L.Has p → ρ p = p) (y : Addr) :
    ∀ p, (L.openW y).Has p → ρ p = p := fun p hp => hρ p (Tree.has_openW hp)

theorem fix_modify {L : Tree} {ρ : Pos → Pos} (hρ : ∀ p, L.Has p → ρ p = p) {g : Layer → Layer}
    (hg : ∀ ℓ, (g ℓ).frozen = ℓ.frozen) (q : Pos) :
    ∀ p, (L.modify g q).Has p → ρ p = p := fun p hp =>
  hρ p ((Tree.sk_modify g hg L q).2.has p hp)

/-! ## Congruence of the term formers -/

theorem Term.cast_heq {V : View} {T T' : Ty} (e : T = T') (t : Term σ V T) :
    HEq (e ▸ t : Term σ V T') t := by
  subst e
  rfl

theorem Term.var_congr {V : View} {v v' : Addr} (e : v = v') (hv : V.Ty v .base)
    (hv' : V.Ty v' .base) : (Term.var v hv : Term σ V .base) = .var v' hv' := by
  subst e
  rfl

theorem Term.pair_heq {V : View} {A A' B B' : Ty} (eA : A = A') (eB : B = B')
    {t : Term σ V A} {t' : Term σ V A'} {s : Term σ V B} {s' : Term σ V B'}
    (ht : HEq t t') (hs : HEq s s') : HEq (Term.pair t s) (Term.pair t' s') := by
  subst eA eB
  cases ht
  cases hs
  rfl

theorem Term.nutm_heq {V : View} {B B' : Ty} (e : B = B') {t : Term σ V.child B}
    {t' : Term σ V.child B'} (h : HEq t t') : HEq (Term.nutm t) (Term.nutm t') := by
  subst e
  cases h
  rfl

theorem Term.atm_heq {V : View} {A A' : Ty} {t t' : Pos} (et : t = t') (eA : A = A')
    (ha : V.tree.Arrow V.focus t) (ha' : V.tree.Arrow V.focus t')
    {u : Term σ (V.at t ha.has.2) A} {u' : Term σ (V.at t' ha'.has.2) A'} (h : HEq u u') :
    HEq (Term.atm t ha u) (Term.atm t' ha' u') := by
  subst et eA
  cases h
  rfl

theorem Term.opm_heq {V : View} {B B' : Ty} {y y' : Addr} (ey : y = y') (eB : B = B')
    (hy : ∃ X, V.tree.Wit y X) (hy' : ∃ X, V.tree.Wit y' X) (hp : V.tree.Present y)
    (hp' : V.tree.Present y') {u : Term σ (V.openW y hy) B} {u' : Term σ (V.openW y' hy') B'}
    (h : HEq u u') : HEq (Term.opm y hy hp u) (Term.opm y' hy' hp' u') := by
  subst ey eB
  cases h
  rfl

theorem Term.diatm_heq {V : View} {A A' : Ty} {x x' : Addr} (ex : x = x') (eA : A = A')
    (hx : ∃ X, V.Ty x (.dia X)) (hx' : ∃ X, V.Ty x' (.dia X)) (hA : V.child.tree.WfTy V.c A)
    (hA' : V.child.tree.WfTy V.c A') {u : Term σ (V.diaBody x hx) A}
    {u' : Term σ (V.diaBody x' hx') A'} (h : HEq u u') :
    HEq (Term.diatm x hx hA u) (Term.diatm x' hx' hA' u') := by
  subst ex eA
  cases h
  rfl

theorem View.at_congr {V : View} {t t' : Pos} (e : t = t') (ht : V.tree.Has t)
    (ht' : V.tree.Has t') : V.at t ht = V.at t' ht' := by
  subst e
  rfl

theorem View.openW_congr {V : View} {y y' : Addr} (e : y = y') (hy : ∃ X, V.tree.Wit y X)
    (hy' : ∃ X, V.tree.Wit y' X) : V.openW y hy = V.openW y' hy' := by
  subst e
  rfl

theorem View.diaBody_congr {V : View} {x x' : Addr} (e : x = x') (hx : ∃ X, V.Ty x (.dia X))
    (hx' : ∃ X, V.Ty x' (.dia X)) : V.diaBody x hx = V.diaBody x' hx' := by
  subst e
  rfl

/-! ## Fixed terms -/

mutual
  theorem Func.move_fix :
      ∀ {V W : View} {ρ : Pos → Pos} (h : V.Moves ρ W (fun r => r.name)), V = W →
        (∀ p, V.tree.Has p → ρ p = p) → ∀ {n : ℕ} (g : Func σ V n), HEq (Func.move h g) g
    | _, _, _, _, e, _, _, .F _ => by subst e; rfl
    | _, _, _, h, e, hρ, _, .eval g t => by
        subst e
        have h₁ := eq_of_heq (Func.move_fix h rfl hρ g)
        have h₂ := eq_of_heq (Term.move_fix h rfl hρ t)
        simp only [Func.move]
        rw [h₁, h₂]

  /-- ⭐**A move fixing the context changes no term.** -/
  theorem Term.move_fix :
      ∀ {V W : View} {ρ : Pos → Pos} (h : V.Moves ρ W (fun r => r.name)), V = W →
        (∀ p, V.tree.Has p → ρ p = p) → ∀ {T : Ty} (t : Term σ V T), HEq (Term.move h t) t
    | V, _, _, h, e, hρ, _, .var v hv => by
        subst e
        exact heq_of_eq (Term.var_congr (Addr.move_fix hρ (V.good.ref hv.2).1) _ _)
    | _, _, _, h, e, hρ, _, .func g => by
        subst e
        have h₁ := eq_of_heq (Func.move_fix h rfl hρ g)
        simp only [Term.move]
        rw [h₁]
    | _, _, _, _, e, _, _, .unit => by subst e; rfl
    | V, _, _, h, e, hρ, _, .pair t s => by
        subst e
        exact Term.pair_heq (Ty.move_fix hρ (Term.suppTy t)) (Ty.move_fix hρ (Term.suppTy s))
          (Term.move_fix h rfl hρ t) (Term.move_fix h rfl hρ s)
    | V, _, _, h, e, hρ, _, .nutm (B := B) t => by
        subst e
        have hρ' := fix_add hρ V.c true
        simp only [Term.move]
        refine (Term.cast_heq _ _).trans (Term.nutm_heq ?_ (Term.move_fix h.child rfl hρ' t))
        exact Ty.move_fix hρ' (Term.suppTy t)
    | V, _, _, h, e, hρ, _, .atm t ha u => by
        subst e
        have et := hρ t ha.has.2
        simp only [Term.move]
        exact Term.atm_heq et (Ty.move_fix hρ (Term.suppTy (V := V.at t ha.has.2) u)) _ _
          (Term.move_fix _ (View.at_congr et.symm _ _) hρ u)
    | V, _, ρ, h, e, hρ, _, .opm y hy hp u => by
        subst e
        have ey : y.move ρ (fun r => r.name) = y :=
          Addr.move_fix hρ (hy.elim fun _ hX => (V.good.wit' hX).1)
        simp only [Term.move]
        exact Term.opm_heq ey
          (Ty.move_fix (fix_openW hρ y) (Term.suppTy (V := V.openW y hy) u)) _ _ _ _
          (Term.move_fix _ (View.openW_congr ey.symm _ _) (fix_openW hρ y) u)
    | V, _, ρ, h, e, hρ, _, .diatm (A := A) x hx hA u => by
        subst e
        have hρ' := fix_add hρ V.c true
        have ex : x.move ρ (fun r => r.name) = x :=
          Addr.move_fix hρ (hx.elim fun _ hX => (V.good.ref hX.2).1)
        simp only [Term.move]
        refine (Term.cast_heq _ _).trans (Term.diatm_heq ex ?_ _ _ _ _
          (Term.move_fix (V := V.diaBody x hx) _ (View.diaBody_congr ex.symm _ _)
            (fix_openW (y := V.contC x) hρ') u))
        exact Ty.move_fix hρ' (Tree.openW_le V.child.tree (V.contC x) (Term.suppTy u))
end

/-! ## Congruence of the formula formers -/

theorem Ctx.bind_congr {Γ : Ctx} {T T' : Ty} (e : T = T') (hT : Γ.toView.WfTy T)
    (hT' : Γ.toView.WfTy T') : Γ.bind T hT = Γ.bind T' hT' := by
  subst e
  rfl

theorem Ctx.nu_congr {Γ : Ctx} {m m' : Pos} (e : m = m') (hm : Γ.tree.Has m)
    (hm' : Γ.tree.Has m') : Γ.nu m hm = Γ.nu m' hm' := by
  subst e
  rfl

theorem Ctx.goto_congr {Γ : Ctx} {t t' : Pos} (e : t = t') (ha : Γ.tree.Arrow Γ.focus t)
    (ha' : Γ.tree.Arrow Γ.focus t') : Γ.goto t ha = Γ.goto t' ha' := by
  subst e
  rfl

theorem Ctx.openW_congr {Γ : Ctx} {y y' : Addr} (e : y = y') (hy : ∃ X, Γ.tree.Wit y X)
    (hy' : ∃ X, Γ.tree.Wit y' X) : Γ.openW y hy = Γ.openW y' hy' := by
  subst e
  rfl

theorem WFF.all_congr {Γ : Ctx} {T T' : Ty} (e : T = T') (hT : Γ.toView.WfTy T)
    (hT' : Γ.toView.WfTy T') {φ : WFF σ (Γ.bind T hT)} {φ' : WFF σ (Γ.bind T' hT')}
    (h : HEq φ φ') : WFF.all T hT φ = WFF.all T' hT' φ' := by
  subst e
  cases h
  rfl

theorem WFF.ex_congr {Γ : Ctx} {T T' : Ty} (e : T = T') (hT : Γ.toView.WfTy T)
    (hT' : Γ.toView.WfTy T') {φ : WFF σ (Γ.bind T hT)} {φ' : WFF σ (Γ.bind T' hT')}
    (h : HEq φ φ') : WFF.ex T hT φ = WFF.ex T' hT' φ' := by
  subst e
  cases h
  rfl

theorem WFF.nu_congr {Γ : Ctx} {m m' : Pos} (e : m = m') (hm : Γ.tree.Has m)
    (hm' : Γ.tree.Has m') {φ : WFF σ (Γ.nu m hm)} {φ' : WFF σ (Γ.nu m' hm')} (h : HEq φ φ') :
    WFF.nu m hm φ = WFF.nu m' hm' φ' := by
  subst e
  cases h
  rfl

theorem WFF.goto_congr {Γ : Ctx} {t t' : Pos} (e : t = t') (ha : Γ.tree.Arrow Γ.focus t)
    (ha' : Γ.tree.Arrow Γ.focus t') {φ : WFF σ (Γ.goto t ha)} {φ' : WFF σ (Γ.goto t' ha')}
    (h : HEq φ φ') : WFF.goto t ha φ = WFF.goto t' ha' φ' := by
  subst e
  cases h
  rfl

theorem WFF.opn_congr {Γ : Ctx} {y y' : Addr} (e : y = y') (hy : ∃ X, Γ.tree.Wit y X)
    (hy' : ∃ X, Γ.tree.Wit y' X) {φ : WFF σ (Γ.openW y hy)} {φ' : WFF σ (Γ.openW y' hy')}
    (h : HEq φ φ') : WFF.opn y hy φ = WFF.opn y' hy' φ' := by
  subst e
  cases h
  rfl

/-! ## Fixed formulas -/

theorem Rel.move_fix :
    ∀ {V W : View} {ρ : Pos → Pos} (h : V.Moves ρ W (fun r => r.name)), V = W →
      (∀ p, V.tree.Has p → ρ p = p) → ∀ {n : ℕ} (r : Rel σ V n), HEq (Rel.move h r) r
  | _, _, _, _, e, _, _, .R _ => by subst e; rfl
  | _, _, _, h, e, hρ, _, .eval r t => by
      subst e
      have h₁ := eq_of_heq (Rel.move_fix h rfl hρ r)
      have h₂ := eq_of_heq (Term.move_fix h rfl hρ t)
      simp only [Rel.move]
      rw [h₁, h₂]

/-- ⭐**A move fixing the context changes no formula.** -/
theorem WFF.move_fix :
    ∀ {Γ Γ' : Ctx} {ρ : Pos → Pos} (h : Γ.Moves ρ Γ' (fun r => r.name)), Γ = Γ' →
      (∀ p, Γ.tree.Has p → ρ p = p) → ∀ φ : WFF σ Γ, HEq (φ.move h) φ
  | _, _, _, h, e, hρ, .atom r => by
      subst e
      simp only [WFF.move]
      rw [eq_of_heq (Rel.move_fix h.view rfl hρ r)]
  | _, _, _, h, e, hρ, .eq s t => by
      subst e
      simp only [WFF.move]
      rw [eq_of_heq (Term.move_fix h.view rfl hρ s), eq_of_heq (Term.move_fix h.view rfl hρ t)]
  | _, _, _, _, e, _, .top => by subst e; rfl
  | _, _, _, _, e, _, .bot => by subst e; rfl
  | _, _, _, h, e, hρ, .and φ ψ => by
      subst e
      simp only [WFF.move]
      rw [eq_of_heq (WFF.move_fix h rfl hρ φ), eq_of_heq (WFF.move_fix h rfl hρ ψ)]
  | _, _, _, h, e, hρ, .or φ ψ => by
      subst e
      simp only [WFF.move]
      rw [eq_of_heq (WFF.move_fix h rfl hρ φ), eq_of_heq (WFF.move_fix h rfl hρ ψ)]
  | _, _, _, h, e, hρ, .imp φ ψ => by
      subst e
      simp only [WFF.move]
      rw [eq_of_heq (WFF.move_fix h rfl hρ φ), eq_of_heq (WFF.move_fix h rfl hρ ψ)]
  | Γ, _, _, h, e, hρ, .all T hT φ => by
      subst e
      have eT := Ty.move_fix hρ (hT.supp Γ.good Γ.here)
      simp only [WFF.move]
      exact heq_of_eq (WFF.all_congr eT _ _ (WFF.move_fix _ (Ctx.bind_congr eT.symm _ _)
        (fix_modify (g := Layer.bindF Γ.sd T) hρ (fun _ => rfl) Γ.focus) φ))
  | Γ, _, _, h, e, hρ, .ex T hT φ => by
      subst e
      have eT := Ty.move_fix hρ (hT.supp Γ.good Γ.here)
      simp only [WFF.move]
      exact heq_of_eq (WFF.ex_congr eT _ _ (WFF.move_fix _ (Ctx.bind_congr eT.symm _ _)
        (fix_modify (g := Layer.bindF Γ.sd T) hρ (fun _ => rfl) Γ.focus) φ))
  | Γ, _, ρ, h, e, hρ, .nu m hm φ => by
      subst e
      have em := hρ m hm
      have hc : Γ.newAt (ρ m) = Γ.newAt m := by rw [em]
      have hρ' : ∀ p, (Γ.nu m hm).tree.Has p → upd ρ (Γ.newAt m) (Γ.newAt (ρ m)) p = p := by
        rw [hc]
        exact fix_add hρ _ false
      simp only [WFF.move]
      exact heq_of_eq (WFF.nu_congr em _ _
        (WFF.move_fix _ (Ctx.nu_congr em.symm _ _) hρ' φ))
  | Γ, _, ρ, h, e, hρ, .goto t ha φ => by
      subst e
      have et := hρ t ha.has.2
      simp only [WFF.move]
      exact heq_of_eq (WFF.goto_congr et _ _
        (WFF.move_fix _ (Ctx.goto_congr et.symm _ _) hρ φ))
  | Γ, _, ρ, h, e, hρ, .opn y hy φ => by
      subst e
      have ey : y.move ρ (fun r => r.name) = y :=
        Addr.move_fix hρ (hy.elim fun _ hX => (Γ.good.wit' hX).1)
      simp only [WFF.move]
      exact heq_of_eq (WFF.opn_congr ey _ _
        (WFF.move_fix _ (Ctx.openW_congr ey.symm _ _) (fix_openW hρ y) φ))

/-- ⭐**Weakening into the same context is the identity.** -/
theorem WFF.wk_self {Γ : Ctx} (h : Γ.Inc Γ) (φ : WFF σ Γ) : φ.wk h = φ :=
  eq_of_heq (WFF.move_fix _ rfl (fun _ _ => rfl) φ)

end V14
