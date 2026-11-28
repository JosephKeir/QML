import QML.QML_v12m_ViewFresh
import Mathlib.Data.Set.Finite.List

/-!
# QML v12m — finite contexts

`Ctx.Fin Γ`: `Γ` declares finitely many addresses.  This is the precondition of
`Model.IndInvariant` (docs §10.38).  In the canonical model an environment over a finite context
can be named address by address at one stage, which is what lets the truth lemma speak about it.
Over an infinite context there may be no common stage.

* Every presented context is finite (`Ctx.Presented.fin`), so nothing usable in a proof is lost.
* Finiteness passes to weakenings (`Ctx.Fin.mono`, needed for `Proof.weak_ctx`, whose premise
  lives in the smaller context), to insertions and to both views.  So soundness can carry it
  through its induction.
* `Ctx.Fin.reach`: a finite context reaches finitely many addresses.  Projections only descend
  into the type, so every reachable address is a declared one followed by a bounded path.
-/

namespace V12M

/-- The structural steps (`fst`, `snd`, `here`) are finitely many: what bounds the addresses a
    declared one reaches.  `Step` itself is infinite (`up` carries an index). -/
instance : Finite {s : Step // s.isStruct = true} :=
  Finite.of_injective (fun s => (match s.1 with | .fst => 0 | .snd => 1 | _ => 2 : Fin 3))
    (fun ⟨a, ha⟩ ⟨b, hb⟩ h => by
      cases a <;> cases b <;>
        first | rfl | (cases ha; done) | (cases hb; done) | (exfalso; simp at h))

/-- The number of constructors of a type. -/
def VarType.sz : VarType → ℕ
  | .Var => 1
  | .VTypeOne => 1
  | .VTypeProd A B => A.sz + B.sz + 1
  | .VTypeBox A => A.sz + 1
  | .VTypeDia A => A.sz + 1

theorem VarSymb.step_ext (v : VarSymb) (s : Step) :
    ∀ p : List Step, (v.ext p).step s = v.ext (p ++ [s]) := by
  intro p
  induction p generalizing v with
  | nil => rfl
  | cons t p ih => exact ih (.step v t)

variable [ModalSys]

/-- A projection step goes to a smaller type. -/
theorem VarType.sz_step {U T : VarType} {s : Step} (h : U.step s = some T) : T.sz < U.sz := by
  cases U <;> cases s <;> simp only [VarType.step, reduceCtorEq, Option.some.injEq] at h
  · subst h; simp only [VarType.sz]; omega
  · subst h; simp only [VarType.sz]; omega
  · subst h; simp only [VarType.sz]; omega
  · rename_i A
    obtain ⟨-, rfl⟩ := VarType.step_here (A := A) (T := T) (by simpa [VarType.step] using h)
    simp only [VarType.sz]; omega
  · subst h; simp only [VarType.sz]; omega

namespace Ctx

/-- ⭐`Γ` declares finitely many addresses. -/
def Fin (Γ : Ctx) : Prop := {v | (Γ v).isSome}.Finite

theorem Fin.mono {Γ Γ' : Ctx} (h : Γ.Le Γ') (h' : Γ'.Fin) : Γ.Fin := by
  refine h'.subset fun v hv => ?_
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hv
  change (Γ' v).isSome
  rw [h v T hT]
  rfl

omit [ModalSys] in
theorem Fin.insert {Γ : Ctx} (h : Γ.Fin) (r : Root) (T : VarType) : (Γ.insert r T).Fin := by
  refine (Set.Finite.insert (VarSymb.root r) h).subset fun v hv => ?_
  change ((Γ.insert r T) v).isSome at hv
  by_cases hvr : v = .root r
  · exact Or.inl hvr
  · obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hv
    exact Or.inr (show (Γ v).isSome by rw [Ctx.insert_ne_some hU hvr]; rfl)

/-- Every reachable address is a declared one followed by projections, no more of them than the
    declared type has room for. -/
theorem ref_decomp (Γ : Ctx) : ∀ (v : VarSymb) {T : VarType}, Γ.ref v = some T →
    ∃ (d : VarSymb) (U : VarType), Γ d = some U ∧ ∃ π : List Step, v = d.ext π ∧
      π.length + T.sz ≤ U.sz ∧ ∀ s ∈ π, s.isStruct = true
  | .root r, T, h => ⟨.root r, T, h, [], rfl, by simp, by simp⟩
  | .step v s, T, h => by
      by_cases hs : s.isStruct = true
      · change (if s.isStruct then (Γ.ref v).bind (·.step s) else Γ (.step v s)) = some T at h
        rw [if_pos hs] at h
        cases hv : Γ.ref v with
        | none => rw [hv] at h; cases h
        | some U' =>
            rw [hv] at h
            obtain ⟨d, U, hd, π, rfl, hle, hπ⟩ := ref_decomp Γ v hv
            have hlt := VarType.sz_step (s := s) h
            refine ⟨d, U, hd, π ++ [s], VarSymb.step_ext d s π, ?_, ?_⟩
            · simp only [List.length_append, List.length_singleton]
              omega
            · intro t ht
              rcases List.mem_append.mp ht with ht | ht
              · exact hπ t ht
              · rw [List.mem_singleton.mp ht]; exact hs
      · change (if s.isStruct then (Γ.ref v).bind (·.step s) else Γ (.step v s)) = some T at h
        rw [if_neg hs] at h
        exact ⟨.step v s, T, h, [], rfl, by simp, by simp⟩

/-- ⭐A finite context reaches finitely many addresses. -/
theorem Fin.reach {Γ : Ctx} (h : Γ.Fin) : {v | (Γ.ref v).isSome}.Finite := by
  refine (h.biUnion fun d _ =>
    ((List.finite_length_le {s : Step // s.isStruct = true}
      (((Γ d).map VarType.sz).getD 0)).image fun π => d.ext (π.map Subtype.val))).subset ?_
  intro v hv
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨d, U, hd, π, rfl, hle, hπ⟩ := ref_decomp Γ v hT
  refine Set.mem_biUnion (x := d) (by change (Γ d).isSome; rw [hd]; rfl)
    ⟨π.pmap Subtype.mk hπ, ?_, ?_⟩
  · change (π.pmap Subtype.mk hπ).length ≤ ((Γ d).map VarType.sz).getD 0
    rw [hd, List.length_pmap]
    simp only [Option.map_some, Option.getD_some]
    omega
  · change d.ext ((π.pmap Subtype.mk hπ).map Subtype.val) = d.ext π
    rw [List.map_pmap]
    simp

theorem Fin.boxIn {Γ : Ctx} (h : Γ.Fin) : Γ.boxIn.Fin := by
  refine ((h.reach.image fun u => VarSymb.step u .box).union
    (h.reach.image fun u => VarSymb.step u .keep)).subset ?_
  intro v hv
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hv
  match v, hT with
  | .step u .box, hT =>
      obtain ⟨-, hu⟩ := Ctx.boxIn_box hT
      exact Or.inl ⟨u, by change (Γ.ref u).isSome; rw [hu]; rfl, rfl⟩
  | .step u .keep, hT =>
      obtain ⟨-, hu, -⟩ := Ctx.boxIn_keep hT
      exact Or.inr ⟨u, by change (Γ.ref u).isSome; rw [hu]; rfl, rfl⟩
  | .root _, hT => cases hT
  | .step _ .fst, hT => cases hT
  | .step _ .snd, hT => cases hT
  | .step _ .dia, hT => cases hT
  | .step _ .here, hT => cases hT

theorem Fin.diaIn {Γ : Ctx} (h : Γ.Fin) (x : VarSymb) : (Γ.diaIn x).Fin := by
  refine (Set.Finite.insert (VarSymb.step (.step x .keep) .at)
    (Set.Finite.insert (VarSymb.step x .dia) h.boxIn)).subset ?_
  intro v hv
  by_cases hva : v = .step (.step x .keep) .at
  · exact Or.inl hva
  by_cases hvx : v = .step x .dia
  · exact Or.inr (Or.inl hvx)
  · right; right
    match v, hvx, hva, hv with
    | .step u .dia, hvx, _, hv =>
        have hv' : ((Γ.diaIn x) (.step u .dia)).isSome := hv
        rw [Ctx.diaIn_dia_ne (x := x) (fun h => hvx (by rw [h]))] at hv'
        cases hv'
    | .step u .at, _, hva, hv =>
        have hv' : ((Γ.diaIn x) (.step u .at)).isSome := hv
        rw [Ctx.diaIn_at_ne (x := x) (fun h => hva (by rw [h]))] at hv'
        cases hv'
    | .step _ .box, _, _, hv => exact hv
    | .step _ .keep, _, _, hv => exact hv
    | .root _, _, _, hv => exact hv
    | .step _ .fst, _, _, hv => exact hv
    | .step _ .snd, _, _, hv => exact hv
    | .step _ .here, _, _, hv => exact hv

omit [ModalSys] in
theorem Fin.empty : Ctx.empty.Fin := by
  refine Set.finite_empty.subset fun v hv => ?_
  cases hv

omit [ModalSys] in
theorem Fin.optIn {Γ : Ctx} (h : Γ.Fin) (y : VarSymb) : (Γ.optIn y).Fin := by
  refine (Set.Finite.insert (VarSymb.step y .dia) h).subset ?_
  intro v hv
  by_cases hc : v = .step y .dia
  · exact Or.inl hc
  · right
    change (Γ.optIn y v).isSome at hv
    rwa [Ctx.optIn_ne hc] at hv

theorem Fin.optInT {Γ : Ctx} (h : Γ.Fin) (y : VarSymb) : (Γ.optInT y).Fin := by
  refine (Set.Finite.insert (VarSymb.step y .at) h).subset ?_
  intro v hv
  by_cases hc : v = .step y .at
  · exact Or.inl hc
  · right
    change (Γ.optInT y v).isSome at hv
    rwa [Ctx.optInT_ne hc] at hv

end Ctx

/-- `⇑`'s view of finite contexts is finite: its home's addresses one level out, and the back
    entries of the context's reachable addresses. -/
theorem Ctx.Fin.upFrom {Γ H : Ctx} (hΓ : Γ.Fin) (hH : H.Fin) : (Γ.upFrom H).Fin := by
  refine ((hH.image VarSymb.upShift).union
    (hΓ.reach.image fun n => VarSymb.step n (.up .back 0))).subset ?_
  intro v hv
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hv
  rcases Ctx.upFrom_cases hT with ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
  · exact Or.inl ⟨v', by change (H v').isSome; rw [hv']; rfl, rfl⟩
  · exact Or.inr ⟨n, by change (Γ.ref n).isSome; rw [(Ctx.backTy_ref hn).2]; rfl, rfl⟩

/-- Finite, at the context and at every home above it. -/
theorem CtxExpr.finH : ∀ e : CtxExpr, e.denote.Fin ∧ Ctx.OnHomes Ctx.Fin e.denote
  | .empty => ⟨Ctx.Fin.empty, trivial⟩
  | .insertFree e u T => ⟨(CtxExpr.finH e).1.insert (.free u) T,
      Ctx.OnHomes.of_home_eq (Γ := e.denote) rfl (CtxExpr.finH e).2⟩
  | .boxIn e =>
      ⟨(CtxExpr.finH e).1.boxIn, Ctx.OnHomes.boxIn (CtxExpr.finH e).1 (CtxExpr.finH e).2⟩
  | .diaIn e x => ⟨(CtxExpr.finH e).1.diaIn x,
      Ctx.OnHomes.diaIn (CtxExpr.finH e).1 (CtxExpr.finH e).2 x⟩
  | .optIn e .arrow y => ⟨(CtxExpr.finH e).1.optIn y,
      Ctx.OnHomes.of_home_eq (Γ := e.denote) rfl (CtxExpr.finH e).2⟩
  | .optIn e .ident y => ⟨(CtxExpr.finH e).1.optInT y,
      Ctx.OnHomes.of_home_eq (Γ := e.denote) rfl (CtxExpr.finH e).2⟩
  | .witAt e _ _ => ⟨(CtxExpr.finH e).1,
      Ctx.OnHomes.of_home_eq (Γ := e.denote) rfl (CtxExpr.finH e).2⟩
  | .up e => ⟨(CtxExpr.finH e).1.upFrom ((CtxExpr.finH e).2.homeD Ctx.Fin.empty),
      (CtxExpr.finH e).2.up⟩

theorem CtxExpr.fin (e : CtxExpr) : e.denote.Fin := (CtxExpr.finH e).1

/-- ⭐Every presented context is finite. -/
theorem Ctx.Presented.fin (Γ : Ctx) [h : Γ.Presented] : Γ.Fin :=
  h.denote_eq ▸ CtxExpr.fin h.expr

/-! ## Tame contexts -/

namespace Ctx

/-- With `Opt` off, **no content at the identity arrow is declared** (no address ends in `at`):
    only an identity view (T with `Opt`) declares one. -/
def AtOK (Γ : Ctx) : Prop := ModalSys.Opt = true ∨ ∀ u, Γ (.step u .at) = none

theorem AtOK.mono {Γ Γ' : Ctx} (h : Γ.Le Γ') (h' : Γ'.AtOK) : Γ.AtOK :=
  h'.imp id fun hn u => by
    cases hv : Γ (.step u .at) with
    | none => rfl
    | some T =>
        have h₁ := h _ _ hv
        rw [hn u] at h₁
        cases h₁

/-- ⭐A context a proof can live in, as models proper see it: finitely many declared addresses,
    every address at one view depth (`Ctx.LevelDepth`), every witness's content at that depth
    with them (`Ctx.WitDepth`), and, with `Opt` off, no identity content declared (`Ctx.AtOK`).
    Every presented context is tame (`Ctx.Presented.tame`), and tameness passes to weakenings,
    fresh insertions and the views.  Finiteness lets the canonical model name an environment at
    one stage; one view depth makes the naming coherent (no declared address extends another). -/
def Tame (Γ : Ctx) : Prop := Γ.Fin ∧ (∃ d, Γ.LevelDepth d ∧ Γ.WitDepth d) ∧ Γ.AtOK

theorem Tame.mono {Γ Γ' : Ctx} (h : Γ.Le Γ') (h' : Γ'.Tame) : Γ.Tame :=
  ⟨h'.1.mono h, h'.2.1.imp fun _ ⟨hd, hw⟩ => ⟨fun v T hv => hd v T (h.ref hv),
    witDepth_mono h hw⟩, h'.2.2.mono h⟩

theorem Tame.insert {Γ : Ctx} (h : Γ.Tame) {r : Root} (hr : Γ.RootFresh r) (T : VarType) :
    (Γ.insert r T).Tame :=
  ⟨h.1.insert r T, h.2.1.elim fun _ ⟨hd, hw⟩ =>
    ⟨_, Ctx.levelDepth_insert hd hr T, Ctx.witDepth_insert hw hr T⟩,
    h.2.2.imp id fun hn u => (Ctx.insert_ne_of_fresh (fun he => by cases he) hr.root).trans (hn u)⟩

theorem Tame.boxIn {Γ : Ctx} (h : Γ.Tame) : Γ.boxIn.Tame :=
  ⟨h.1.boxIn, h.2.1.elim fun _ ⟨hd, _⟩ => ⟨_, Ctx.levelDepth_boxIn hd, Ctx.witDepth_boxIn hd⟩,
    h.2.2.imp id fun _ _ => rfl⟩

/-- `◇_x` declares an identity content only under `keepOpt`, so `Opt` on. -/
theorem atOK_diaIn (Γ : Ctx) (x : VarSymb) : (Γ.diaIn x).AtOK := by
  cases hO : ModalSys.Opt
  · refine Or.inr fun u => ?_
    cases hv : Γ.diaIn x (.step u .at) with
    | none => rfl
    | some T =>
        have := (diaIn_at hv).1
        rw [ModalSys.keepOpt_false_of_noOpt hO] at this
        cases this
  · exact Or.inl hO

theorem Tame.diaIn {Γ : Ctx} (h : Γ.Tame) (x : VarSymb) : (Γ.diaIn x).Tame :=
  ⟨h.1.diaIn x, h.2.1.elim fun _ ⟨hd, _⟩ =>
    ⟨_, Ctx.levelDepth_diaIn hd x, Ctx.witDepth_diaIn hd x⟩, atOK_diaIn Γ x⟩

/-- ⭐The view of a witness is tame: its content is at the witness's depth. -/
theorem Tame.optIn {Γ : Ctx} (h : Γ.Tame) (y : VarSymb) : (Γ.optIn y).Tame :=
  ⟨h.1.optIn y, h.2.1.elim fun _ ⟨hd, hw⟩ =>
    ⟨_, Ctx.levelDepth_optIn hd hw y, Ctx.witDepth_optIn hw y⟩,
    h.2.2.imp id fun hn u => (Ctx.optIn_ne (fun he => by cases he)).trans (hn u)⟩

/-- The identity view is tame: its content is at its possible object's depth, and declaring it
    needs `Opt`. -/
theorem Tame.optInT {Γ : Ctx} (h : Γ.Tame) (y : VarSymb) : (Γ.optInT y).Tame :=
  ⟨h.1.optInT y, h.2.1.elim fun _ ⟨hd, hw⟩ =>
    ⟨_, Ctx.levelDepth_optInT hd y, Ctx.witDepth_optInT hw y⟩, by
    cases hO : ModalSys.Opt
    · refine Or.inr fun u => ?_
      have hn := h.2.2.resolve_left (by rw [hO]; decide) u
      by_cases hc : VarSymb.step u .at = .step y .at
      · obtain rfl : u = y := (VarSymb.step.inj hc).1
        have hw : Γ.witT u = none :=
          Option.eq_none_iff_forall_ne_some.mpr fun _ h' => by
            rw [(Ctx.witT_spec h').2.1] at hO; cases hO
        rw [Ctx.optInT_content_none hw]; exact hn
      · rw [Ctx.optInT_ne hc]; exact hn
    · exact Or.inl hO⟩

end Ctx

/-- With `Opt` off, no presentation declares a content at the identity arrow. -/
theorem CtxExpr.at_none (hO : ModalSys.Opt = false) :
    ∀ (e : CtxExpr), e.Fresh → ∀ (u : VarSymb), e.denote (.step u .at) = none
  | .empty, _, _ => rfl
  | .insertFree e _ _, hf, u => by
      change (Ctx.insert _ _ _) (.step u .at) = none
      rw [Ctx.insert_apply, if_neg (fun he => by cases he)]
      split_ifs
      · rfl
      · exact CtxExpr.at_none hO e hf.1 u
  | .boxIn _, _, _ => rfl
  | .diaIn e x, _, u => by
      change e.denote.diaIn x (.step u .at) = none
      cases hv : e.denote.diaIn x (.step u .at) with
      | none => rfl
      | some T =>
          have := (Ctx.diaIn_at hv).1
          rw [ModalSys.keepOpt_false_of_noOpt hO] at this
          cases this
  | .optIn e .arrow _, hf, u =>
      (Ctx.optIn_ne (fun he => by cases he)).trans (CtxExpr.at_none hO e hf u)
  | .optIn e .ident y, hf, u => by
      change (e.denote.optInT y) (.step u .at) = none
      by_cases hc : VarSymb.step u .at = .step y .at
      · obtain rfl : u = y := (VarSymb.step.inj hc).1
        have hw : e.denote.witT u = none :=
          Option.eq_none_iff_forall_ne_some.mpr fun _ h' => by
            rw [(Ctx.witT_spec h').2.1] at hO; cases hO
        rw [Ctx.optInT_content_none hw]; exact CtxExpr.at_none hO e hf u
      · rw [Ctx.optInT_ne hc]; exact CtxExpr.at_none hO e hf u
  | .witAt e _ _, hf, u => CtxExpr.at_none hO e hf.1 u
  | .up _, hf, _ => absurd hf.2 (by rw [ModalSys.upOn_eq_false_of_noOpt hO]; decide)

/-- Every presentation has `Ctx.AtOK`. -/
theorem CtxExpr.atOK (e : CtxExpr) (hf : e.Fresh) : e.denote.AtOK := by
  cases hO : ModalSys.Opt
  · exact Or.inr (CtxExpr.at_none hO e hf)
  · exact Or.inl hO

/-- ⭐Every presented context is tame, while `⇑` is off (soundness asks tameness only then,
    `Model.soundness_up`). -/
theorem Ctx.Presented.tame (Γ : Ctx) [h : Γ.Presented]
    (hU : ModalSys.upOn = false := by up_false_scope) : Γ.Tame :=
  ⟨Ctx.Presented.fin Γ, h.denote_eq ▸ h.expr.levelDepth h.fresh hU,
    h.denote_eq ▸ CtxExpr.atOK h.expr h.fresh⟩

end V12M
