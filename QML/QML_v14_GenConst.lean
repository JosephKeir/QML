import QML.QML_v14_USubst

/-!
# QML v14 — generalisation on constants, semantically

`docs/v12-metatheory-todo.md` §9 item 3, for V14.  A constant (a nullary function symbol `f`) read
at the root of the context's tree, occurring in neither the hypotheses nor the formula `ψ`: from
`ψ(f)`, `∀x:base. ψ(x)` (⭐`Proof.genConst`).

**The scope is forced.**  `f` is read world by world, and a family can carry its value at the
focus's world back to the focus: there the constant is tied to the family, and a variable is not.
* *T* (the loop): `∃n:□base. (n.app ▢).at ▢ = f`, at the root (`n := □f`, read at the loop),
  but not `∀x ∃n:□base. (n.app ▢).at ▢ = x` without strong surjective T.
* *B* (the converse arrow): `□∃m:□base. ((m.app root).at root) = f`, likewise.
* *A focus below the root* (already in K): the hypothesis `∀y:□base. Q((y.app p).at p)` at the
  parent gives `Q(f)` at `p` (`y := □f`), but not `∀x. Q(x)` without strong surjective K.
So the focus is the root, and T and B are off: then no move of the tree reaches the root
(`Tree.Arrow.ne_nil`), and the canonical countermodel's root world has no predecessor
(`exists_model_focus`: its arrows are the tree's).  Every other flag is allowed (D, 4, 5, and every
strong law).

**The proof.**  Soundness and strong completeness.  From a closed, onto countermodel `M` whose
root world `w₀` has no predecessor and a base object `d` at `w₀`: the model `M.setF f w₀ d` reads
`f` as `d` at `w₀` (otherwise as `M`).  It has `M`'s frame, values and contents, so it is onto; it
is full (`SetF.full_setF`): a term read at another world is read as in `M` (no successor is `w₀`,
`SetF.interp_ne`), and one read at `w₀` is read as `M` reads it with `f` at the focus replaced by
a new variable holding `d` (`SetF.interp_replF`), which `M`, being full, values.  It satisfies
what `M` does of formulas without `f` (`SetF.sat_toF`), and reads `f` at the root as `d`.

`Model.funcInterp` is the model's, not the frame's, for this (as `relInterp`, plan §8).
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## A constant's absence -/

mutual
  /-- `f` occurs nowhere in a function application. -/
  def Func.Avoids (f : σ.FuncSyms) : {V : View} → {n : ℕ} → Func σ V n → Prop
    | _, _, .F g => g.1 ≠ f
    | _, _, .eval g t => Func.Avoids f g ∧ Term.Avoids f t

  /-- `f` occurs nowhere in a term. -/
  def Term.Avoids (f : σ.FuncSyms) : {V : View} → {T : Ty} → Term σ V T → Prop
    | _, _, .var _ _ => True
    | _, _, .func g => Func.Avoids f g
    | _, _, .unit => True
    | _, _, .pair s t => Term.Avoids f s ∧ Term.Avoids f t
    | _, _, .nutm t => Term.Avoids f t
    | _, _, .atm _ _ u => Term.Avoids f u
    | _, _, .diatm _ _ _ u => Term.Avoids f u
end

/-- `f` occurs nowhere in a relation application. -/
def Rel.Avoids (f : σ.FuncSyms) : {V : View} → {n : ℕ} → Rel σ V n → Prop
  | _, _, .R _ => True
  | _, _, .eval ρ t => Rel.Avoids f ρ ∧ Term.Avoids f t

/-- ⭐**`f` occurs nowhere in a formula.** -/
def WFF.Avoids (f : σ.FuncSyms) : {Γ : Ctx} → WFF σ Γ → Prop
  | _, .atom ρ => Rel.Avoids f ρ
  | _, .eq s t => Term.Avoids f s ∧ Term.Avoids f t
  | _, .top => True
  | _, .bot => True
  | _, .and φ ψ => WFF.Avoids f φ ∧ WFF.Avoids f ψ
  | _, .or φ ψ => WFF.Avoids f φ ∧ WFF.Avoids f ψ
  | _, .imp φ ψ => WFF.Avoids f φ ∧ WFF.Avoids f ψ
  | _, .all _ _ φ => WFF.Avoids f φ
  | _, .ex _ _ φ => WFF.Avoids f φ
  | _, .nu _ _ φ => WFF.Avoids f φ
  | _, .goto _ _ φ => WFF.Avoids f φ
  | _, .opn _ _ φ => WFF.Avoids f φ

/-! ## A constant read at the focus as a variable -/

/-- A view's address, visible at its terms' own branch (the focus stays). -/
theorem View.Ty.child {V : View} {x : Addr} {T : V14.Ty} (h : V.Ty x T) : V.child.Ty x T :=
  ⟨h.1, V.tree_child.ref h.2⟩

mutual
  /-- `f` replaced by the root `r` where it is read at the focus (`Term.replF`); a symbol with
      arguments is not `f`. -/
  def Func.replF (f : σ.FuncSyms) (r : Root) : {V : View} → {n : ℕ} → V.Ty (.root r) .base →
      Func σ V n → Func σ V n
    | _, _, _, .F g => .F g
    | _, _, hr, .eval g t => .eval (Func.replF f r hr g) (Term.replF f r hr t)

  /-- ⭐**`f` replaced by the root `r` wherever it is read at the focus**: in the arguments, the
      components and a `ν`-object's body (the focus stays); not in an `@` object's or a possible
      object's body, read elsewhere. -/
  def Term.replF (f : σ.FuncSyms) (r : Root) : {V : View} → {T : Ty} → V.Ty (.root r) .base →
      Term σ V T → Term σ V T
    | _, _, _, .var v hv => .var v hv
    | _, _, hr, .func (.F g) => if g.1 = f then .var (.root r) hr else .func (.F g)
    | _, _, hr, .func (.eval g t) => .func (.eval (Func.replF f r hr g) (Term.replF f r hr t))
    | _, _, _, .unit => .unit
    | _, _, hr, .pair s t => .pair (Term.replF f r hr s) (Term.replF f r hr t)
    | _, _, hr, .nutm t => .nutm (Term.replF f r (View.Ty.child hr) t)
    | _, _, _, .atm t ha u => .atm t ha u
    | _, _, _, .diatm x hx hA u => .diatm x hx hA u
end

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

section
variable {M : Model.{u} σ}

/-- The fresh root is no root of the tree. -/
theorem Env.agree_newRootV (η : Env M) (V : View) (o : M.frame.Obj) :
    Env.Agree V.tree η (η.set V.newRoot o) :=
  ⟨fun _ _ => rfl, fun r hr =>
    (if_neg fun (e : r = V.newRoot) => V.not_hasRoot_newRoot (e ▸ hr)).symm⟩

/-- ⭐**A fresh root of a view given an object of its type.** -/
theorem Env.Fits.addEntryV {η : Env M} {V : View} (h : η.Fits V.tree) (T : Ty)
    (hT : V.WfTy T) (x : M.frame.Dom (η.world V.focus) (η.sem (η.world V.focus) T)) :
    (η.set V.newRoot ⟨_, _, x⟩).Fits (V.addEntry T hT).tree := by
  have ha := Env.agree_newRootV η V ⟨_, _, x⟩
  have h' := h.agree V.good ha
  have hs := (Tree.sk_modify (Layer.addE T) (fun _ => rfl) V.tree V.focus).2
  refine ⟨fun p b hp hb => h'.up p b (hs.has _ hp) (hs.has _ hb), fun r U hr => ?_,
    fun y hy => h'.opened y (Tree.opened_modify (f := Layer.addE T) (fun _ => rfl) hy)⟩
  rcases View.entry_addEntry_cases V T hT hr with ⟨rfl, rfl⟩ | hr
  · have e : η.sem (η.world V.focus) U =
        (η.set V.newRoot ⟨_, _, x⟩).sem (η.world V.focus) U :=
      ha.sem (hT.supp V.good V.here)
    obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq rfl e x
    exact ⟨x', (if_pos rfl).trans (congrArg some hx')⟩
  · exact h'.decl r U hr

end

/-! ## The model reading a constant anew at one world -/

open Classical in
/-- ⭐**`M` with the constant `f` read as `d` at the world `w₀`**; otherwise `M`. -/
noncomputable def Model.setF (M : Model.{u} σ) (f : σ.FuncSyms) (w₀ : M.frame.W)
    (d : M.frame.D w₀) : Model.{u} σ :=
  { M with funcInterp := fun g w a =>
      if h : g = f ∧ w = w₀ then cast (congrArg M.frame.D h.2.symm) d else M.funcInterp g w a }

/-- An environment, in the model reading `f` anew. -/
def Env.toF {M : Model.{u} σ} (η : Env M) (f : σ.FuncSyms) (w₀ : M.frame.W)
    (d : M.frame.D w₀) : Env (M.setF f w₀ d) := ⟨η.world, η.root⟩

namespace SetF

variable {M : Model.{u} σ} {f : σ.FuncSyms} {w₀ : M.frame.W} {d : M.frame.D w₀}

theorem wsem_toF (η : Env M) (ρ : ℕ → M.frame.W) : (η.toF f w₀ d).wsem ρ = η.wsem ρ := by
  funext x
  cases x <;> rfl

theorem semTy_toF (η : Env M) : ∀ (T : Ty) (ρ : ℕ → M.frame.W) (w : M.frame.W),
    (η.toF f w₀ d).semTy ρ w T = η.semTy ρ w T
  | .base, _, _ => rfl
  | .unit, _, _ => rfl
  | .prod A B, ρ, w => by simp only [Env.semTy, semTy_toF η A, semTy_toF η B]
  | .nu B, ρ, w => by simp only [Env.semTy, semTy_toF η B]; rfl
  | .at u A, ρ, w => by simp only [Env.semTy, semTy_toF η A, wsem_toF]
  | .dia A, ρ, w => by simp only [Env.semTy, semTy_toF η A]; rfl

theorem stepObj_setF (ws : WRef → M.frame.W) (o : M.frame.Obj) (s : Step) :
    (M.setF f w₀ d).stepObj ws o s = M.stepObj ws o s := by
  obtain ⟨w, S, x⟩ := o
  cases S <;> cases s <;> rfl

theorem get_toF (η : Env M) (ρ : ℕ → M.frame.W) : ∀ v : Addr,
    (η.toF f w₀ d).get ρ v = η.get ρ v
  | .root _ => rfl
  | .step v s => by
      simp only [Env.get, get_toF η ρ v, wsem_toF, stepObj_setF]
      rfl

theorem push_toF (η : Env M) (c : Pos) (v : M.frame.W) :
    (η.toF f w₀ d).push c v = (η.push c v).toF f w₀ d := rfl

theorem set_toF (η : Env M) (r : Root) (o : M.frame.Obj) :
    (η.toF f w₀ d).set r o = (η.set r o).toF f w₀ d := rfl

theorem fits_toF {η : Env M} {L : Tree} (h : η.Fits L) : (η.toF f w₀ d).Fits L := by
  refine ⟨h.up, fun r T hr => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := h.decl r T hr
    obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq rfl (semTy_toF η T _ _).symm x
    exact ⟨x', hx.trans (congrArg some hx')⟩
  · change ((η.toF f w₀ d).get _ y).isSome
    rw [get_toF]
    exact h.opened y hy

theorem fits_ofF {η : Env M} {L : Tree} (h : (η.toF f w₀ d).Fits L) : η.Fits L := by
  refine ⟨h.up, fun r T hr => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := h.decl r T hr
    obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq rfl (semTy_toF η T _ _) x
    exact ⟨x', hx.trans (congrArg some hx')⟩
  · have := h.opened y hy
    change ((η.toF f w₀ d).get _ y).isSome at this
    rwa [get_toF] at this

theorem onto_setF (hO : M.Onto) : (M.setF f w₀ d).Onto :=
  ⟨hO.box, hO.dia, hO.liftB, hO.liftD, hO.liftBE, hO.liftDE, hO.boxD, hO.diaD, hO.injBoxD,
    hO.injDiaD⟩

/-- `f` read away from `w₀`: as in `M`. -/
theorem funcInterp_ne {g : σ.FuncSyms} {w : M.frame.W} (h : ¬ (g = f ∧ w = w₀))
    (a : Fin (σ.funcArity g) → M.frame.D w) :
    (M.setF f w₀ d).funcInterp g w a = M.funcInterp g w a := dif_neg h

/-- A function symbol read where it is not `f` at `w₀`: as in `M`. -/
theorem func_F {V : View} {n : ℕ} (g : {g : σ.FuncSyms // σ.funcArity g = n}) (η : Env M)
    (h : ¬ (g.1 = f ∧ η.world V.focus = w₀)) :
    Func.interp (η.toF f w₀ d) (.F g : Func σ V n) = Func.interp η (.F g : Func σ V n) := by
  change some (⟨η.world V.focus, fun args => (M.setF f w₀ d).funcInterp g.1 (η.world V.focus)
      (fun i => args (Fin.cast g.2 i))⟩ : M.frame.FObj n) =
    some (⟨η.world V.focus, fun args => M.funcInterp g.1 (η.world V.focus)
      (fun i => args (Fin.cast g.2 i))⟩ : M.frame.FObj n)
  simp only [funcInterp_ne h]

/-! ### Without `f`, as in `M` -/

mutual
  theorem func_toF : ∀ {V : View} {n : ℕ} (g : Func σ V n) (η : Env M), g.Avoids f →
      Func.interp (η.toF f w₀ d) g = Func.interp η g
    | _, _, .F g, η, hg => func_F g η fun h => hg h.1
    | _, _, .eval g t, η, h => by
        simp only [Func.interp, func_toF g η (And.left h), interp_toF t η (And.right h)]
        rfl

  theorem interp_toF : ∀ {V : View} {T : Ty} (t : Term σ V T) (η : Env M), t.Avoids f →
      Term.interp (η.toF f w₀ d) t = Term.interp η t
    | _, _, .var v _, η, _ => get_toF η _ v
    | _, _, .func g, η, hg => by
        simp only [Term.interp, func_toF g η hg]
        rfl
    | _, _, .unit, _, _ => rfl
    | _, _, .pair s t, η, h => by
        simp only [Term.interp, interp_toF s η (And.left h), interp_toF t η (And.right h)]
        rfl
    | _, _, .nutm t, η, ht => by
        simp only [Term.interp]
        change M.nuVal _ _ _ = M.nuVal _ _ _
        congr 1
        · funext v
          exact semTy_toF η _ _ _
        · funext v
          exact interp_toF t (η.push _ v) ht
    | _, _, .atm _ _ u, η, hu => by
        simp only [Term.interp, interp_toF u η hu]
        rfl
    | _, _, .diatm _ _ _ u, η, hu => by
        simp only [Term.interp]
        change M.diaVal _ _ _ _ = M.diaVal _ _ _ _
        congr 1
        · funext v
          exact semTy_toF η _ _ _
        · funext v
          rw [push_toF, get_toF]
          rfl
        · funext v
          exact interp_toF u (η.push _ v) hu
end

theorem rel_toF : ∀ {V : View} {n : ℕ} (ρ : Rel σ V n) (η : Env M), ρ.Avoids f →
    Rel.interp (η.toF f w₀ d) ρ = Rel.interp η ρ
  | _, _, .R _, _, _ => by
      simp only [Rel.interp]
      rfl
  | _, _, .eval ρ t, η, h => by
      simp only [Rel.Avoids] at h
      simp only [Rel.interp, rel_toF ρ η h.1, interp_toF t η h.2]
      rfl

/-- ⭐**Formulas without `f` hold in the model reading `f` anew just when in `M`.** -/
theorem sat_toF : ∀ {Γ : Ctx} (φ : WFF σ Γ) (η : Env M), φ.Avoids f →
    (sat (η.toF f w₀ d) φ ↔ sat η φ)
  | _, .atom ρ, η, h => by
      simp only [sat, rel_toF ρ η h]
      rfl
  | _, .eq s t, η, h => by
      simp only [sat, interp_toF s η (And.left h), interp_toF t η (And.right h)]
      rfl
  | _, .top, _, _ => Iff.rfl
  | _, .bot, _, _ => Iff.rfl
  | _, .and φ χ, η, h => and_congr (sat_toF φ η (And.left h)) (sat_toF χ η (And.right h))
  | _, .or φ χ, η, h => or_congr (sat_toF φ η (And.left h)) (sat_toF χ η (And.right h))
  | _, .imp φ χ, η, h => imp_congr (sat_toF φ η (And.left h)) (sat_toF χ η (And.right h))
  | Γ, .all T hT φ, η, h => by
      simp only [sat]
      refine (USubst.forall_obj_congr (semTy_toF η T _ _)
        (fun o => sat ((η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).toF f w₀ d) φ)).trans
        (forall_congr' fun x => ?_)
      exact sat_toF φ _ h
  | Γ, .ex T hT φ, η, h => by
      simp only [sat]
      refine (USubst.exists_obj_congr (semTy_toF η T _ _)
        (fun o => sat ((η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).toF f w₀ d) φ)).trans
        (exists_congr fun x => ?_)
      exact sat_toF φ _ h
  | _, .nu m hm φ, η, h => by
      simp only [sat]
      exact forall_congr' fun v => imp_congr_right fun _ => sat_toF φ (η.push _ v) h
  | _, .goto t ha φ, η, h => by
      simp only [sat]
      exact sat_toF φ η h
  | _, .opn y hy φ, η, h => by
      simp only [sat, get_toF]
      exact and_congr_right fun _ => sat_toF φ η h

/-- A possible object's body opened at a successor: its environment fits. -/
theorem fits_diaBody {V : View} {η : Env M} (hη : η.Fits V.tree) {x : Addr}
    (hx : ∃ X, V.Ty x (.dia X)) {v : M.frame.W} (hv : M.frame.R (η.world V.focus) v)
    (hE : ((η.push V.c v).get η.ρ₀ (V.contC x)).isSome) :
    (η.push V.c v).Fits (V.diaBody x hx).tree :=
  (hη.push V.good V.here true hv).openW
    (y := V.contC x) (by rw [Env.ρ₀_push η (List.cons_ne_nil _ _)]; exact hE)

/-- `f` read at `w₀`: `d`. -/
theorem interp_const {V : View} (η : Env M) (hw : η.world V.focus = w₀)
    (hf : σ.funcArity f = 0) :
    Term.interp (η.toF f w₀ d) (.func (.F ⟨f, hf⟩) : Term σ V .base) = some ⟨w₀, .base, d⟩ := by
  have key : ∀ w (e : w = w₀) (a : Fin (σ.funcArity f) → M.frame.D w),
      (⟨w, .base, (M.setF f w₀ d).funcInterp f w a⟩ : M.frame.Obj) = ⟨w₀, .base, d⟩ := by
    rintro w rfl a
    simp [Model.setF]
  exact congrArg some (key _ hw _)

/-- Hypotheses of the replacement: `r` holds `d` at `w₀`, the focus's world. -/
structure At (w₀ : M.frame.W) (d : M.frame.D w₀) (V : View) (η : Env M) (r : Root) : Prop where
  fits : η.Fits V.tree
  world : η.world V.focus = w₀
  root : η.root r = some ⟨w₀, .base, d⟩

theorem At.push {V : View} {η : Env M} {r : Root} (h : At w₀ d V η r)
    (hr : V.Ty (.root r) .base) {v : M.frame.W} (hv : M.frame.R (η.world V.focus) v) :
    At w₀ d V.child (η.push V.c v) r := by
  have hc : r.pos ≠ V.c := fun e' =>
    V.ne_newAt V.here V.focus ((WRef.free.inj hr.1).symm.trans e')
  refine ⟨h.fits.push V.good V.here true hv, ?_, ?_⟩
  · change (if V.focus = V.c then v else η.world V.focus) = w₀
    rw [if_neg (V.ne_newAt V.here V.focus)]
    exact h.world
  · change (if r.pos = V.c then none else η.root r) = _
    rw [if_neg hc]
    exact h.root

/-! ### Away from `w₀`, as in `M` -/

variable (hw₀ : ∀ v, ¬ M.frame.R v w₀)
include hw₀

mutual
  theorem func_ne : ∀ {V : View} {n : ℕ} (g : Func σ V n) (η : Env M), η.Fits V.tree →
      η.world V.focus ≠ w₀ → Func.interp (η.toF f w₀ d) g = Func.interp η g
    | _, _, .F g, η, _, hw => func_F g η fun h => hw h.2
    | _, _, .eval g t, η, hη, hw => by
        simp only [Func.interp, func_ne g η hη hw, interp_ne t η hη hw]
        rfl

  /-- ⭐**A term read away from `w₀` is read as in `M`**: what it reads elsewhere is at a
      successor, never `w₀`. -/
  theorem interp_ne : ∀ {V : View} {T : Ty} (t : Term σ V T) (η : Env M), η.Fits V.tree →
      η.world V.focus ≠ w₀ → Term.interp (η.toF f w₀ d) t = Term.interp η t
    | _, _, .var v _, η, _, _ => get_toF η _ v
    | _, _, .func g, η, hη, hw => by
        simp only [Term.interp, func_ne g η hη hw]
        rfl
    | _, _, .unit, _, _, _ => rfl
    | _, _, .pair s t, η, hη, hw => by
        simp only [Term.interp, interp_ne s η hη hw, interp_ne t η hη hw]
        rfl
    | V, _, .nutm t, η, hη, hw => by
        simp only [Term.interp]
        change M.nuVal _ _ _ = M.nuVal _ _ _
        rw [show (fun v => (η.toF f w₀ d).semTy (Bnd.cons v (η.toF f w₀ d).ρ₀)
            ((η.toF f w₀ d).world V.focus) _) = fun v => η.semTy (Bnd.cons v η.ρ₀)
            (η.world V.focus) _ from funext fun v => semTy_toF η _ _ _]
        refine Model.nuVal_congr fun v hv => ?_
        rw [push_toF]
        refine interp_ne t (η.push V.c v) (hη.push V.good V.here true hv) ?_
        change (if V.focus = V.c then v else η.world V.focus) ≠ w₀
        rw [if_neg (V.ne_newAt V.here V.focus)]
        exact hw
    | V, _, .atm s ha u, η, hη, _ => by
        simp only [Term.interp]
        rw [interp_ne u η hη (fun e => hw₀ _ (e ▸ hη.arrow ha))]
        rfl
    | V, _, .diatm x hx _ u, η, hη, _ => by
        simp only [Term.interp]
        change M.diaVal _ _ _ _ = M.diaVal _ _ _ _
        rw [show (fun v => (η.toF f w₀ d).semTy (Bnd.cons v (η.toF f w₀ d).ρ₀) v _) =
            fun v => η.semTy (Bnd.cons v η.ρ₀) v _ from funext fun v => semTy_toF η _ _ _]
        refine Model.diaVal_congr (fun v _ => ?_) fun v hv hE => ?_
        · rw [push_toF, get_toF]
          rfl
        · rw [push_toF, get_toF] at hE
          rw [push_toF]
          refine interp_ne u (η.push V.c v) (fits_diaBody hη hx hv hE) ?_
          change (if V.c = V.c then v else η.world V.c) ≠ w₀
          rw [if_pos rfl]
          exact fun e => hw₀ _ (e ▸ hv)
end

/-! ### At `w₀`, as `M` reads it with `f` a variable -/

mutual
  theorem func_replF (hf : σ.funcArity f = 0) : ∀ {V : View} {n : ℕ} (g : Func σ V n) (η : Env M)
      {r : Root} (hr : V.Ty (.root r) .base), At w₀ d V η r → n ≠ 0 →
      Func.interp (η.toF f w₀ d) g = Func.interp η (Func.replF f r hr g)
    | _, _, .F g, η, _, _, _, hn => func_F g η fun h => hn (by rw [← g.2, h.1, hf])
    | _, _, .eval g t, η, _, hr, h, _ => by
        simp only [Func.interp, Func.replF, func_replF hf g η hr h (Nat.succ_ne_zero _),
          interp_replF hf t η hr h]
        rfl

  /-- ⭐**A term read at `w₀`, in the model reading `f` as `d` there, is read as `M` reads it
      with `f` at the focus replaced by a root holding `d`.** -/
  theorem interp_replF (hf : σ.funcArity f = 0) : ∀ {V : View} {T : Ty} (t : Term σ V T)
      (η : Env M) {r : Root} (hr : V.Ty (.root r) .base), At w₀ d V η r →
      Term.interp (η.toF f w₀ d) t = Term.interp η (Term.replF f r hr t)
    | _, _, .var v _, η, _, _, _ => get_toF η _ v
    | _, _, .func (.F g), η, _, hr, h => by
        obtain ⟨g, hg⟩ := g
        by_cases e : g = f
        · subst e
          simp only [Term.replF]
          rw [interp_const η h.world hg]
          exact h.root.symm
        · simp only [Term.replF, if_neg e]
          exact interp_toF (.func (.F ⟨g, hg⟩)) η e
    | _, _, .func (.eval g t), η, _, hr, h => by
        simp only [Term.interp, Term.replF]
        rw [show Func.interp (η.toF f w₀ d) (.eval g t) =
            Func.interp η (.eval (Func.replF f _ hr g) (Term.replF f _ hr t)) by
          simp only [Func.interp, func_replF hf g η hr h one_ne_zero, interp_replF hf t η hr h]
          rfl]
        rfl
    | _, _, .unit, _, _, _, _ => rfl
    | _, _, .pair s t, η, _, hr, h => by
        simp only [Term.interp, Term.replF, interp_replF hf s η hr h, interp_replF hf t η hr h]
        rfl
    | V, _, .nutm t, η, _, hr, h => by
        simp only [Term.interp, Term.replF]
        change M.nuVal _ _ _ = M.nuVal _ _ _
        rw [show (fun v => (η.toF f w₀ d).semTy (Bnd.cons v (η.toF f w₀ d).ρ₀)
            ((η.toF f w₀ d).world V.focus) _) = fun v => η.semTy (Bnd.cons v η.ρ₀)
            (η.world V.focus) _ from funext fun v => semTy_toF η _ _ _]
        refine Model.nuVal_congr fun v hv => ?_
        rw [push_toF]
        exact interp_replF hf t (η.push V.c v) (View.Ty.child hr) (h.push hr hv)
    | V, _, .atm s ha u, η, _, _, h => by
        simp only [Term.interp, Term.replF]
        rw [interp_ne hw₀ u η h.fits (fun e => hw₀ _ (e ▸ h.fits.arrow ha))]
        rfl
    | V, _, .diatm x hx _ u, η, _, _, h => by
        simp only [Term.interp, Term.replF]
        change M.diaVal _ _ _ _ = M.diaVal _ _ _ _
        rw [show (fun v => (η.toF f w₀ d).semTy (Bnd.cons v (η.toF f w₀ d).ρ₀) v _) =
            fun v => η.semTy (Bnd.cons v η.ρ₀) v _ from funext fun v => semTy_toF η _ _ _]
        refine Model.diaVal_congr (fun v _ => ?_) fun v hv hE => ?_
        · rw [push_toF, get_toF]
          rfl
        · rw [push_toF, get_toF] at hE
          rw [push_toF]
          refine interp_ne hw₀ u (η.push V.c v) (fits_diaBody h.fits hx hv hE) ?_
          change (if V.c = V.c then v else η.world V.c) ≠ w₀
          rw [if_pos rfl]
          exact fun e => hw₀ _ (e ▸ hv)
end

/-- `d` read at a world equal to `w₀`. -/
theorem obj_cast {w : M.frame.W} (e : w = w₀) :
    (⟨w, .base, (cast (congrArg M.frame.D e.symm) d : M.frame.D w)⟩ : M.frame.Obj) =
      ⟨w₀, .base, d⟩ := by
  subst e
  rfl

/-- ⭐**The model reading `f` anew at a world without predecessors is full**: a term read at
    another world is read as in `M`; one read at `w₀`, as `M` reads it with `f` at the focus a new
    root holding `d`. -/
theorem full_setF (hM : M.Full) (hf : σ.funcArity f = 0) : (M.setF f w₀ d).Full := by
  intro V T t η' hη'
  let η : Env M := ⟨η'.world, η'.root⟩
  have hη : η.Fits V.tree := fits_ofF (f := f) (w₀ := w₀) (d := d) hη'
  change (Term.interp (η.toF f w₀ d) t).isSome
  by_cases hw : η.world V.focus = w₀
  · have hb : V.WfTy .base := .base
    let x : M.frame.D (η.world V.focus) := cast (congrArg M.frame.D hw.symm) d
    let o : M.frame.Obj := ⟨η.world V.focus, .base, x⟩
    have hη₁ : (η.set V.newRoot o).Fits (V.addEntry .base hb).tree := hη.addEntryV .base hb x
    have hA : At w₀ d (V.addEntry .base hb) (η.set V.newRoot o) V.newRoot :=
      ⟨hη₁, hw, (if_pos rfl).trans (congrArg some (obj_cast hw₀ hw))⟩
    have e₁ : Term.interp (η.toF f w₀ d) t =
        Term.interp ((η.set V.newRoot o).toF f w₀ d)
          (Term.wkTo (V := V) (W := V.addEntry .base hb) rfl (V.le_addEntry .base hb) t) := by
      rw [Term.interp_wkTo]
      exact Term.interp_agree t (Env.agree_newRootV (η.toF f w₀ d) V o)
    rw [e₁, interp_replF hw₀ hf _ _ (V.ty_newRoot .base hb) hA]
    exact hM _ _ _ _ hη₁
  · rw [interp_ne hw₀ t η hη hw]
    exact hM V T t η hη

end SetF

/-! ## No move reaches the root without T and B -/

/-- ⭐**Without T and B, no move of a tree reaches the root**: going up a branch lands above it;
    4 and 5 only compose moves. -/
theorem Tree.Arrow.ne_nil (hT : ModalSys.T = false) (hB : ModalSys.B = false) {L : Tree}
    {p q : Pos} (h : L.Arrow p q) : q ≠ [] := by
  induction h with
  | up _ _ => exact List.cons_ne_nil _ _
  | refl hT' _ => exact (Bool.false_ne_true (hT.symm.trans hT')).elim
  | symm hB' _ _ _ => exact (Bool.false_ne_true (hB.symm.trans hB')).elim
  | trans _ _ _ _ ih => exact ih
  | eucl _ _ _ _ _ ih => exact ih

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐**Model existence, with the arrows into the focus's world the tree's**: the canonical model
    (`exists_model`), whose arrows are the limit tree's moves. -/
theorem exists_model_focus {Γ : Ctx} {S₀ : Set (Hyp σ)} (hS : ∀ x ∈ S₀, x.1.In Γ)
    (hc : Cons Γ S₀) :
    ∃ M : Model.{0} σ, M.Closed ∧ M.Onto ∧ ∃ η : Env M, η.Fits Γ.tree ∧ (∀ x ∈ S₀, sat η x.2) ∧
      ∀ v, M.frame.R v (η.world Γ.focus) → ∃ (L : Tree) (p : Pos), L.Arrow p Γ.focus := by
  let s₀ : Stage Γ σ := ⟨Γ, rfl, Tree.Le.refl _, S₀, hS, hc⟩
  haveI : Nonempty (Req σ) := ⟨⟨Γ, .top⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Req σ)
  have H := henk_grow s₀ he
  refine ⟨Canon.model _ _ H H.serial, Canon.closed H, Canon.onto H, Canon.env H H.serial,
    Canon.env_fits_lim H (lim_chain s₀ e 0), fun x hx => ?_, fun v hv => ?_⟩
  · have hx' := holds_of_mem s₀ e (k := 0) hx
    exact (Canon.truth H hx'.lim x.2).mpr hx'
  · obtain ⟨n, hn⟩ := hv
    have hw : (Canon.wd (grow s₀ e) Γ.focus).1 = Γ.focus := by
      unfold Canon.wd
      split <;> rfl
    exact ⟨_, _, hw ▸ hn⟩

/-- ⭐⭐**Generalisation on constants**, for every flag combination with T and B off: a constant
    `f` read at the root of the context's tree, occurring in neither the hypotheses nor `ψ`; from
    `ψ(f)`, `∀x:base. ψ(x)`.  The scope is forced (module note): with T or B, or below the root, a
    family carries the constant's value back to the focus. -/
theorem Proof.genConst (hT : ModalSys.T = false) (hB : ModalSys.B = false) {Γ : Ctx}
    (hΓ : Γ.focus = []) {f : σ.FuncSyms} (hf : σ.funcArity f = 0) {hb : Γ.toView.WfTy .base}
    {ψ : WFF σ (Γ.bind .base hb)} {H : List (HypAt σ Γ)} (hH : ∀ x ∈ H, x.fml.Avoids f)
    (hψ : ψ.Avoids f) (p : Proof σ Γ H (ψ.inst (.func (.F ⟨f, hf⟩)))) :
    Nonempty (Proof σ Γ H (.all .base hb ψ)) := by
  by_contra hn
  have hc : Cons Γ (insert ⟨Γ, (WFF.all .base hb ψ).neg⟩ {x | x ∈ H.map HypAt.toHyp}) :=
    Cons.of_insert (Ctx.In.refl Γ) fun H₀ hH₀ _ q => hn ⟨(Proof.Raw.raa q).addHyps hH₀⟩
  obtain ⟨M, hM, hO, η, hη, hsat, hroot⟩ := exists_model_focus (fun x hx =>
    (Set.mem_insert_iff.mp hx).elim (fun e => e ▸ Ctx.In.refl Γ) (HypsIn.toHyp H x)) hc
  have hw₀ : ∀ v, ¬ M.frame.R v (η.world Γ.focus) := fun v hv => by
    obtain ⟨L, q, hq⟩ := hroot v hv
    exact Tree.Arrow.ne_nil hT hB hq hΓ
  refine hsat _ (Set.mem_insert _ _) fun x => ?_
  have hF' := SetF.full_setF (d := x) hw₀ (Model.Closed.full hM) hf
  have hη' := SetF.fits_toF (f := f) (d := x) hη
  have hs := p.sound hF' (SetF.onto_setF hO) _ hη' fun y hy =>
    (SetF.sat_toF y.fml η (hH y hy)).mpr
      (hsat _ (Set.mem_insert_of_mem _ (List.mem_map.mpr ⟨y, hy, rfl⟩)))
  rw [sat_inst hF' hη' ψ _ (SetF.interp_const η rfl hf)] at hs
  exact (SetF.sat_toF ψ _ hψ).mp hs

/-- ⭐**Generalisation on constants for theorems at the root**: from `⊢ ψ(f)`, `⊢ ∀x. ψ(x)`. -/
theorem Proof.genConst_root (hT : ModalSys.T = false) (hB : ModalSys.B = false)
    {f : σ.FuncSyms} (hf : σ.funcArity f = 0) {hb : Ctx.root.toView.WfTy .base}
    {ψ : WFF σ (Ctx.root.bind .base hb)} (hψ : ψ.Avoids f)
    (p : Proof σ Ctx.root [] (ψ.inst (.func (.F ⟨f, hf⟩)))) :
    Nonempty (Proof σ Ctx.root [] (.all .base hb ψ)) :=
  Proof.genConst hT hB rfl hf (fun _ h => by cases h) hψ p

end V14
