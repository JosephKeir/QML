import QML.QML_v12m_CtxComm
import QML.QML_v12m_Compactness

/-!
# QML v12m — identity views opened at the top: route 2's reduction

World-free (any system with `Opt`), moved out of `QML_v12m_TCanonOpenT` for the growing tree
(docs §12.56, step 5b):

* `Ctx.optInTs`, `Ctx.OptTEff`: several identity openings, each taking effect; they commute with
  a fresh declaration and an arrow opening (`Ctx.insert_optInTs_comm`, `Ctx.optIn_optInTs_comm`).
* `ValidO`: validity in every environment respecting its identity contents.
* ⭐`complete_optInT`: a valid sequent over `C.optInT y` is provable when every valid sequent over
  `C` is (`◇⁰ᵀ_y` wrappers, then `opt_reopen` and `opt_out`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

/-! ## Several identity openings -/

/-- The identity views of the list's addresses opened, the head last. -/
def Ctx.optInTs (Γ : Ctx) : List VarSymb → Ctx
  | [] => Γ
  | y :: L => (Γ.optInTs L).optInT y

/-- Every opening of the list takes effect: each address is a possibility where it is opened. -/
def Ctx.OptTEff (Γ : Ctx) : List VarSymb → Prop
  | [] => True
  | y :: L => Γ.OptTEff L ∧ ∃ X, (Γ.optInTs L).witT y = some X

theorem Ctx.optInTs_wit (Γ : Ctx) : ∀ L : List VarSymb, (Γ.optInTs L).wit = Γ.wit
  | [] => rfl
  | _ :: L => Ctx.optInTs_wit Γ L

theorem Ctx.le_optInTs (Γ : Ctx) : ∀ L : List VarSymb, Γ.Le (Γ.optInTs L)
  | [] => Ctx.Le.refl Γ
  | y :: L => (Ctx.le_optInTs Γ L).trans (Ctx.le_optInT _ y)

theorem Ctx.Le.optInTs {Γ Γ' : Ctx} (h : Γ.Le Γ') : ∀ L : List VarSymb,
    (Γ.optInTs L).Le (Γ'.optInTs L)
  | [] => h
  | y :: L => (Ctx.Le.optInTs h L).optInT y

theorem Ctx.OptTEff.mono {Γ Γ' : Ctx} (h : Γ.Le Γ') : ∀ {L : List VarSymb}, Γ.OptTEff L →
    Γ'.OptTEff L
  | [], _ => trivial
  | _ :: L, ⟨he, X, hX⟩ => ⟨Ctx.OptTEff.mono h he, X, (Ctx.Le.optInTs h L).witT hX⟩

/-- The identity openings keep every declaration. -/
theorem Ctx.optInTs_ty_le (Γ : Ctx) : ∀ (L : List VarSymb) {v : VarSymb} {U : VarType},
    Γ v = some U → Γ.optInTs L v = some U
  | [], _, _, h => h
  | y :: L, _, _, h => Ctx.optInT_ty_le _ y _ (Ctx.optInTs_ty_le Γ L h)

theorem Ctx.RootFresh.optInTs {Γ : Ctx} {r : Root} (h : Γ.RootFresh r) :
    ∀ L : List VarSymb, (Γ.optInTs L).RootFresh r
  | [] => h
  | y :: L => (Ctx.RootFresh.optInTs h L).optInK .ident y

theorem Ctx.insert_optInTs_comm {Γ : Ctx} {u : ℕ} (hu : Γ.RootFresh (.free u)) (T : VarType) :
    ∀ {L : List VarSymb}, Γ.OptTEff L →
      (Γ.optInTs L).insert (.free u) T = (Γ.insert (.free u) T).optInTs L
  | [], _ => rfl
  | y :: L, ⟨he, _, hX⟩ => by
      change ((Γ.optInTs L).optInT y).insert (.free u) T =
        ((Γ.insert (.free u) T).optInTs L).optInT y
      rw [Ctx.insert_optInT_comm (Ctx.RootFresh.optInTs hu L) hX T,
        Ctx.insert_optInTs_comm hu T he]

theorem Ctx.optIn_optInTs_comm {Γ : Ctx} (z : VarSymb) :
    ∀ {L : List VarSymb}, Γ.OptTEff L → (Γ.optInTs L).optIn z = (Γ.optIn z).optInTs L
  | [], _ => rfl
  | y :: L, ⟨he, _, hX⟩ => by
      change ((Γ.optInTs L).optInT y).optIn z = ((Γ.optIn z).optInTs L).optInT y
      rw [Ctx.optIn_optInT_comm hX z, Ctx.optIn_optInTs_comm z he]

/-- ⭐**A witness declaration commutes with an identity opening**: the opening writes only at
    `y.at`, the declaration only the witness at its root. -/
theorem Ctx.addWit_optInT_comm (Γ : Ctx) (u : ℕ) (X : VarType) (y : VarSymb) :
    (Γ.optInT y).addWit u X = (Γ.addWit u X).optInT y := by
  refine Ctx.ext' (funext fun v => ?_) rfl
  change (if v.rt = .free u then none else Γ.optInTTy y v) = (Γ.addWit u X).optInTTy y v
  unfold Ctx.optInTTy
  by_cases hv : v = .step y .at
  · subst hv
    simp only [↓reduceIte]
    by_cases hy : y.rt = .free u
    · rw [if_pos (show (VarSymb.step y .at).rt = .free u from hy)]
      have hr : (Γ.addWit u X).ref y = none :=
        Ctx.ref_none_of_rootFresh (fun _ hw => if_pos hw) y hy
      have hw : (Γ.addWit u X).witT y = none := by
        unfold Ctx.witT
        rw [hr]
        split_ifs <;> rfl
      rw [hw]
      change none = Γ.addWit u X (.step y .at)
      exact (if_pos (show (VarSymb.step y .at).rt = .free u from hy)).symm
    · rw [if_neg (show ¬ (VarSymb.step y .at).rt = .free u from hy)]
      have hw : (Γ.addWit u X).witT y = Γ.witT y := by
        unfold Ctx.witT
        rw [Ctx.addWit_ref_ne X hy]
      rw [hw]
      cases Γ.witT y with
      | some _ => rfl
      | none =>
          change Γ (.step y .at) = Γ.addWit u X (.step y .at)
          exact (Ctx.addWit_ty_ne (Γ := Γ) (X := X)
            (show (VarSymb.step y .at).rt ≠ .free u from hy)).symm
  · rw [if_neg hv, if_neg hv]
    rfl

theorem Ctx.addWit_optInTs_comm (Γ : Ctx) (u : ℕ) (X : VarType) :
    ∀ L : List VarSymb, (Γ.optInTs L).addWit u X = (Γ.addWit u X).optInTs L
  | [] => rfl
  | y :: L => by
      change ((Γ.optInTs L).optInT y).addWit u X = ((Γ.addWit u X).optInTs L).optInT y
      rw [Ctx.addWit_optInT_comm, Ctx.addWit_optInTs_comm Γ u X L]

/-! ## Presentations of the opened contexts -/

/-- A presentation with identity views opened at the end. -/
def CtxExpr.optInTs (e : CtxExpr) : List VarSymb → CtxExpr
  | [] => e
  | y :: L => .optIn (e.optInTs L) .ident y

theorem CtxExpr.denote_optInTs (e : CtxExpr) : ∀ L : List VarSymb,
    (e.optInTs L).denote = e.denote.optInTs L
  | [] => rfl
  | y :: L => by
      change (e.optInTs L).denote.optInT y = (e.denote.optInTs L).optInT y
      rw [CtxExpr.denote_optInTs e L]

theorem CtxExpr.Fresh.optInTs {e : CtxExpr} (h : e.Fresh) : ∀ L : List VarSymb,
    (e.optInTs L).Fresh
  | [] => h
  | _ :: L => CtxExpr.Fresh.optInTs h L

/-- The opened contexts of a presented context are presented. -/
def Ctx.presentedOptInTs (e : CtxExpr) (h : e.Fresh) (L : List VarSymb) :
    (e.denote.optInTs L).Presented :=
  ⟨e.optInTs L, h.optInTs L, CtxExpr.denote_optInTs e L⟩

/-! ## Validity, and the reduction -/

variable {σ : Signature}

/-- A sequent **holds in every model**, in every environment respecting its identity contents
    (what soundness asks; vacuous where no identity reading is declared at the top). -/
def ValidO {Γ : Ctx} (Δ : List (WFF σ Γ 0)) (φ : WFF σ Γ 0) : Prop :=
  ∀ (M : Model.{0, 0} σ), M.IndInvariant → ∀ {w : M.frame.W} (env : M.Env Γ w),
    Γ.NoProjLast → env.OpenedT → (∀ ψ ∈ Δ, M.sat env ψ) → M.sat env φ

/-- ⭐**Route 2's reduction**: a valid sequent over `C.optInT y` is provable when every valid
    sequent over `C` is.  Over `C`, `◇⁰ᵀ_y ⊤` and `◇⁰ᵀ_y` of its formulas give `◇⁰ᵀ_y` of its
    conclusion (an environment over the view is one over `C` pushed into it, `optPushT`); back
    in the view, where `y.at` is declared, the hypotheses reopen (`opt_reopen`) and the
    conclusion comes out (`opt_out`). -/
theorem complete_optInT {C : Ctx} {y : VarSymb} {X : VarType} (hy : C.witT y = some X)
    [(C.optInT y).Presented]
    (ih : ∀ {Δ : List (WFF σ C 0)} {φ : WFF σ C 0}, ValidO Δ φ → Provable Δ φ)
    {Δ : List (WFF σ (C.optInT y) 0)} {φ : WFF σ (C.optInT y) 0} (hval : ValidO Δ φ) :
    Provable Δ φ := by
  obtain ⟨-, hO, -⟩ := Ctx.witT_spec hy
  have hyK : ∃ X, C.witK .ident y = some X := ⟨X, hy⟩
  let W : WFF σ (C.optInT y) 0 → WFF σ C 0 := fun ψ => .optx hO .ident y hyK ψ
  have hv' : ValidO (W .top :: Δ.map W) (W φ) := by
    intro M hM w env _ hop hΔ
    obtain ⟨X', h', hd, -⟩ := hΔ _ List.mem_cons_self
    obtain rfl : X' = X := Option.some.inj (h'.symm.trans hy)
    refine ⟨X', h', hd, hval M hM (env.optPushT y h' hd) (Ctx.Presented.noProjLast _)
      (hop.optPushT h' hd) fun ψ hψ => ?_⟩
    obtain ⟨X'', h'', hd'', hs⟩ := hΔ (W ψ) (List.mem_cons_of_mem _ (List.mem_map_of_mem hψ))
    obtain rfl : X'' = X' := Option.some.inj (h''.symm.trans h')
    exact hs
  have hp := Provable.monoCtx (Ctx.le_optInT C y) (ih hv')
  have hdecl : ∃ X', (C.optInT y).witK .ident y = some X' ∧
      (C.optInT y) (.step y .at) = some X' :=
    ⟨X, (Ctx.le_optInT C y).witT hy, Ctx.optInT_content hy⟩
  have hall : ∀ x ∈ (W .top :: Δ.map W).map (WFF.mono (Ctx.le_optInT C y)), Provable Δ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨Proof.opt_reopen hO .ident y hdecl .top_intro⟩
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp ha
      exact ⟨Proof.opt_reopen hO .ident y hdecl (Proof.lookup hψ)⟩
  exact (Provable.of_all hall hp).map
    (Proof.opt_out hO .ident y ⟨X, (Ctx.le_optInT C y).witT hy⟩)

/-! ## Route 2 for sets -/

/-- A set is **satisfiable respecting identity contents**: in some model, at some world, in some
    environment respecting its identity contents (what soundness asks). -/
def WFF.SetSatisfiableO {Γ : Ctx} (S : Set (WFF σ Γ 0)) : Prop :=
  ∃ (M : Model.{0, 0} σ) (_ : M.IndInvariant) (w : M.frame.W) (env : M.Env Γ w),
    env.OpenedT ∧ ∀ ψ ∈ S, M.sat env ψ

omit [ModalSys] in
theorem list_preimageO {α β : Type} {f : α → β} {P : Set α} :
    ∀ L : List β, (∀ y ∈ L, ∃ x ∈ P, y = f x) →
      ∃ M : List α, (∀ x ∈ M, x ∈ P) ∧ M.map f = L
  | [], _ => ⟨[], by simp, rfl⟩
  | y :: L, h => by
      obtain ⟨x, hx, rfl⟩ := h y List.mem_cons_self
      obtain ⟨M, hM, hML⟩ := list_preimageO L fun z hz => h z (List.mem_cons_of_mem _ hz)
      refine ⟨x :: M, fun z hz => ?_, by simp [hML]⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact hM z hz

open Classical in
/-- ⭐**Route 2's reduction for sets**: a consistent set over `C.optInT y` is satisfiable when
    every consistent set over `C` is.  Over `C`, `◇⁰ᵀ_y ⊤` and `◇⁰ᵀ_y` of its formulas are
    consistent (back in the view they reopen, `opt_reopen`); a model of them, pushed into the
    identity view (`optPushT`), is one of the set. -/
theorem satisfiable_optInT {C : Ctx} {y : VarSymb} {X : VarType} (hy : C.witT y = some X)
    [(C.optInT y).Presented]
    (ih : ∀ S : Set (WFF σ C 0), WFF.SetConsistent S → WFF.SetSatisfiableO S)
    {S : Set (WFF σ (C.optInT y) 0)} (hS : WFF.SetConsistent S) : WFF.SetSatisfiableO S := by
  obtain ⟨-, hO, -⟩ := Ctx.witT_spec hy
  have hyK : ∃ X, C.witK .ident y = some X := ⟨X, hy⟩
  let W : WFF σ (C.optInT y) 0 → WFF σ C 0 := fun ψ => .optx hO .ident y hyK ψ
  have hdecl : ∃ X', (C.optInT y).witK .ident y = some X' ∧
      (C.optInT y) (.step y .at) = some X' :=
    ⟨X, (Ctx.le_optInT C y).witT hy, Ctx.optInT_content hy⟩
  have hS' : WFF.SetConsistent (W '' (insert .top S)) := by
    intro Δ' hΔ' p
    obtain ⟨M, hM, rfl⟩ := list_preimageO (f := W) (P := insert .top S) Δ' fun δ hδ => by
      obtain ⟨ψ, hψ, rfl⟩ := hΔ' δ hδ
      exact ⟨ψ, hψ, rfl⟩
    have hp := Provable.monoCtx (Ctx.le_optInT C y) p
    have h₁ : Provable M .bot := Provable.of_all (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp ha
      exact ⟨Proof.opt_reopen hO .ident y hdecl (Proof.lookup hψ)⟩) hp
    refine hS (M.filter (· ≠ .top)) (fun x hx => ?_) (Provable.of_all (fun x hx => ?_) h₁)
    · obtain ⟨hxM, hne⟩ := List.mem_filter.mp hx
      exact (Set.mem_insert_iff.mp (hM x hxM)).resolve_left (by simpa using hne)
    · by_cases ht : x = .top
      · subst ht
        exact ⟨.top_intro⟩
      · exact ⟨Proof.lookup (List.mem_filter.mpr ⟨hx, by simpa using ht⟩)⟩
  obtain ⟨Mo, hMo, w, env, hop, hsat⟩ := ih _ hS'
  obtain ⟨X', h', hd, -⟩ := hsat (W .top) ⟨.top, Set.mem_insert _ _, rfl⟩
  refine ⟨Mo, hMo, w, env.optPushT y h' hd, hop.optPushT h' hd, fun ψ hψ => ?_⟩
  obtain ⟨X'', h'', hd'', hs⟩ := hsat (W ψ) ⟨ψ, Set.mem_insert_of_mem _ hψ, rfl⟩
  obtain rfl : X'' = X' := Option.some.inj (h''.symm.trans h')
  exact hs

end V12M
