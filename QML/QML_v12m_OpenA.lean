import QML.QML_v12m_OpenT

/-!
# QML v12m — arrow views opened at the top: route 2's reduction for the arrow kind

`OpenT`'s identity openings, for the arrow kind (docs §12.57, step 5, piece 4): K4 and KD4 with
`◇⁰` present contexts whose arrow witnesses may be opened.

* `Ctx.optIns`: several arrow openings; they keep the witnesses (`Ctx.optIns_wit`) and commute
  with a fresh declaration (`Ctx.insert_optIns_comm`) and with a witness declared at another root
  (`Ctx.addWit_optIns_comm`).
* ⭐`complete_optIn`: a valid sequent over `C.optIn y` is provable when every valid sequent over
  `C` is (`◇⁰_y` wrappers, then `opt_reopen` and `opt_out`) — `complete_optInT`'s argument, the
  rules being kind-generic.
* ⭐`satisfiable_optIn`: the same for sets.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

/-! ## Several arrow openings -/

/-- The arrow views of the list's witnesses opened, the head last. -/
def Ctx.optIns (Γ : Ctx) : List VarSymb → Ctx
  | [] => Γ
  | y :: L => (Γ.optIns L).optIn y

omit [ModalSys] in
theorem Ctx.optIns_wit (Γ : Ctx) : ∀ L : List VarSymb, (Γ.optIns L).wit = Γ.wit
  | [] => rfl
  | _ :: L => Ctx.optIns_wit Γ L

omit [ModalSys] in
theorem Ctx.le_optIns (Γ : Ctx) : ∀ L : List VarSymb, Γ.Le (Γ.optIns L)
  | [] => Ctx.Le.refl Γ
  | y :: L => (Ctx.le_optIns Γ L).trans (Ctx.le_optIn _ y)

omit [ModalSys] in
theorem Ctx.Le.optIns {Γ Γ' : Ctx} (h : Γ.Le Γ') : ∀ L : List VarSymb,
    (Γ.optIns L).Le (Γ'.optIns L)
  | [] => h
  | y :: L => (Ctx.Le.optIns h L).optIn y

omit [ModalSys] in
theorem Ctx.RootFresh.optIns {Γ : Ctx} {r : Root} (h : Γ.RootFresh r) :
    ∀ L : List VarSymb, (Γ.optIns L).RootFresh r
  | [] => h
  | y :: L => (Ctx.RootFresh.optIns h L).optIn y

theorem Ctx.insert_optIns_comm (Γ : Ctx) (r : Root) (T : VarType) :
    ∀ L : List VarSymb, (Γ.optIns L).insert r T = (Γ.insert r T).optIns L
  | [] => rfl
  | y :: L => by
      change ((Γ.optIns L).optIn y).insert r T = ((Γ.insert r T).optIns L).optIn y
      rw [Ctx.insert_optIn_comm, Ctx.insert_optIns_comm Γ r T L]

/-- ⭐**A witness declaration commutes with an arrow opening at another root**: the opening writes
    only at `y.dia` (reading `y`'s witness, which the declaration leaves alone), the declaration
    only the witness at its root. -/
theorem Ctx.addWit_optIn_comm (Γ : Ctx) (u : ℕ) (X : VarType) {y : VarSymb}
    (hy : y.rt ≠ .free u) : (Γ.optIn y).addWit u X = (Γ.addWit u X).optIn y := by
  have hw : (Γ.addWit u X).wit y = Γ.wit y := Ctx.addWit_wit_ne X hy
  refine Ctx.ext' (funext fun v => ?_) (funext fun z => ?_)
  · change (if v = .step y .dia then (match Γ.wit y with | some X => some X | none => Γ v)
        else Γ v) =
      (if v = .step y .dia then (match (Γ.addWit u X).wit y with | some X => some X | none => Γ v)
        else Γ v)
    rw [hw]
  · by_cases hz : z = .root (.free u)
    · subst hz
      have hne : VarSymb.step (.root (.free u)) .dia ≠ .step y .dia := fun he => by
        cases he
        exact hy rfl
      change (if _ ∧ _ ∧ _ ∧ (Γ.optIn y).ty (.step (.root (.free u)) .dia) = none then _
          else _) = (if _ ∧ _ ∧ _ ∧ Γ.ty (.step (.root (.free u)) .dia) = none then _ else _)
      rw [show (Γ.optIn y).ty (.step (.root (.free u)) .dia) = Γ.ty (.step (.root (.free u)) .dia)
        from if_neg hne]
      rfl
    · change (if _ ∧ _ ∧ z = _ ∧ _ then _ else _) = (if _ ∧ _ ∧ z = _ ∧ _ then _ else _)
      rw [if_neg (fun h => hz h.2.2.1), if_neg (fun h => hz h.2.2.1)]
      rfl

theorem Ctx.addWit_optIns_comm (Γ : Ctx) (u : ℕ) (X : VarType) :
    ∀ L : List VarSymb, (∀ y ∈ L, y.rt ≠ .free u) →
      (Γ.optIns L).addWit u X = (Γ.addWit u X).optIns L
  | [], _ => rfl
  | y :: L, h => by
      change ((Γ.optIns L).optIn y).addWit u X = ((Γ.addWit u X).optIns L).optIn y
      rw [Ctx.addWit_optIn_comm _ u X (h y List.mem_cons_self),
        Ctx.addWit_optIns_comm Γ u X L fun z hz => h z (List.mem_cons_of_mem _ hz)]

/-! ## Presentations of the opened contexts -/

/-- A presentation with arrow views opened at the end. -/
def CtxExpr.optIns (e : CtxExpr) : List VarSymb → CtxExpr
  | [] => e
  | y :: L => .optIn (e.optIns L) .arrow y

theorem CtxExpr.denote_optIns (e : CtxExpr) : ∀ L : List VarSymb,
    (e.optIns L).denote = e.denote.optIns L
  | [] => rfl
  | y :: L => by
      change (e.optIns L).denote.optIn y = (e.denote.optIns L).optIn y
      rw [CtxExpr.denote_optIns e L]

theorem CtxExpr.Fresh.optIns {e : CtxExpr} (h : e.Fresh) : ∀ L : List VarSymb,
    (e.optIns L).Fresh
  | [] => h
  | _ :: L => CtxExpr.Fresh.optIns h L

/-- The opened contexts of a presented context are presented. -/
def Ctx.presentedOptIns (e : CtxExpr) (h : e.Fresh) (L : List VarSymb) :
    (e.denote.optIns L).Presented :=
  ⟨e.optIns L, h.optIns L, CtxExpr.denote_optIns e L⟩

/-! ## The reduction -/

variable {σ : Signature}

/-- ⭐**Route 2's reduction for the arrow kind**: a valid sequent over `C.optIn y` is provable when
    every valid sequent over `C` is.  Over `C`, `◇⁰_y ⊤` and `◇⁰_y` of its formulas give `◇⁰_y` of
    its conclusion (an environment over the view is one over `C` pushed into it, `optPush`); back
    in the view, where `y.dia` is declared, the hypotheses reopen (`opt_reopen`) and the
    conclusion comes out (`opt_out`). -/
theorem complete_optIn (hO : ModalSys.Opt = true) {C : Ctx} {y : VarSymb} {X : VarType}
    (hy : C.wit y = some X) [(C.optIn y).Presented]
    (ih : ∀ {Δ : List (WFF σ C 0)} {φ : WFF σ C 0}, ValidO Δ φ → Provable Δ φ)
    {Δ : List (WFF σ (C.optIn y) 0)} {φ : WFF σ (C.optIn y) 0} (hval : ValidO Δ φ) :
    Provable Δ φ := by
  have hyK : ∃ X, C.witK .arrow y = some X := ⟨X, hy⟩
  let W : WFF σ (C.optIn y) 0 → WFF σ C 0 := fun ψ => .optx hO .arrow y hyK ψ
  have hv' : ValidO (W .top :: Δ.map W) (W φ) := by
    intro M hM w env _ hop hΔ
    obtain ⟨X', h', hd, -⟩ := hΔ _ List.mem_cons_self
    refine ⟨X', h', hd, hval M hM (env.optPush y h' hd) (Ctx.Presented.noProjLast _)
      (hop.optPush h' hd) fun ψ hψ => ?_⟩
    obtain ⟨X'', h'', hd'', hs⟩ := hΔ (W ψ) (List.mem_cons_of_mem _ (List.mem_map_of_mem hψ))
    obtain rfl : X'' = X' := Option.some.inj (h''.symm.trans h')
    exact hs
  have hp := Provable.monoCtx (Ctx.le_optIn C y) (ih hv')
  have hdecl : ∃ X', (C.optIn y).witK .arrow y = some X' ∧
      (C.optIn y) (.step y .dia) = some X' :=
    ⟨X, hy, Ctx.optIn_content hy⟩
  have hall : ∀ x ∈ (W .top :: Δ.map W).map (WFF.mono (Ctx.le_optIn C y)), Provable Δ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨Proof.opt_reopen hO .arrow y hdecl .top_intro⟩
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp ha
      exact ⟨Proof.opt_reopen hO .arrow y hdecl (Proof.lookup hψ)⟩
  exact (Provable.of_all hall hp).map
    (Proof.opt_out hO .arrow y ⟨X, (show (C.optIn y).witK .arrow y = some X from hy)⟩)

open Classical in
/-- ⭐**Route 2's reduction for sets, for the arrow kind**: a consistent set over `C.optIn y` is
    satisfiable when every consistent set over `C` is. -/
theorem satisfiable_optIn (hO : ModalSys.Opt = true) {C : Ctx} {y : VarSymb} {X : VarType}
    (hy : C.wit y = some X) [(C.optIn y).Presented]
    (ih : ∀ S : Set (WFF σ C 0), WFF.SetConsistent S → WFF.SetSatisfiableO S)
    {S : Set (WFF σ (C.optIn y) 0)} (hS : WFF.SetConsistent S) : WFF.SetSatisfiableO S := by
  have hyK : ∃ X, C.witK .arrow y = some X := ⟨X, hy⟩
  let W : WFF σ (C.optIn y) 0 → WFF σ C 0 := fun ψ => .optx hO .arrow y hyK ψ
  have hdecl : ∃ X', (C.optIn y).witK .arrow y = some X' ∧
      (C.optIn y) (.step y .dia) = some X' :=
    ⟨X, hy, Ctx.optIn_content hy⟩
  have hS' : WFF.SetConsistent (W '' (insert .top S)) := by
    intro Δ' hΔ' p
    obtain ⟨M, hM, rfl⟩ := list_preimageO (f := W) (P := insert .top S) Δ' fun δ hδ => by
      obtain ⟨ψ, hψ, rfl⟩ := hΔ' δ hδ
      exact ⟨ψ, hψ, rfl⟩
    have hp := Provable.monoCtx (Ctx.le_optIn C y) p
    have h₁ : Provable M .bot := Provable.of_all (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp ha
      exact ⟨Proof.opt_reopen hO .arrow y hdecl (Proof.lookup hψ)⟩) hp
    refine hS (M.filter (· ≠ .top)) (fun x hx => ?_) (Provable.of_all (fun x hx => ?_) h₁)
    · obtain ⟨hxM, hne⟩ := List.mem_filter.mp hx
      exact (Set.mem_insert_iff.mp (hM x hxM)).resolve_left (by simpa using hne)
    · by_cases ht : x = .top
      · subst ht
        exact ⟨.top_intro⟩
      · exact ⟨Proof.lookup (List.mem_filter.mpr ⟨hx, by simpa using ht⟩)⟩
  obtain ⟨Mo, hMo, w, env, hop, hsat⟩ := ih _ hS'
  obtain ⟨X', h', hd, -⟩ := hsat (W .top) ⟨.top, Set.mem_insert _ _, rfl⟩
  refine ⟨Mo, hMo, w, env.optPush y h' hd, hop.optPush h' hd, fun ψ hψ => ?_⟩
  obtain ⟨X'', h'', hd'', hs⟩ := hsat (W ψ) ⟨ψ, Set.mem_insert_of_mem _ hψ, rfl⟩
  obtain rfl : X'' = X' := Option.some.inj (h''.symm.trans h')
  exact hs

end V12M
