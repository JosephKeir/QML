import QML.QML_v12m_GKNCollapse
import QML.QML_v12m_ShiftSubstW

/-!
# QML v12m — `GKN`: moving a child one level down (4, docs §12.60 step 2)

4's principal cut reductions (`boxR` against `boxL` along a path, `diaL` against `diaR` or
`foldR` along a path) need a derivation over a tree with a fresh child `c = k :: τ` turned into one
with `c`'s subtree **moved below** a node `d + 1` edges under `τ`.  As `GKN.collapse` does for T,
the move is a direct formula map: one level at a time, `c` goes under `τ`'s child `i :: τ` as its
child `k'`, `c`'s formulas shifted at level 0 (`WFF.shift`), those below it at their depth below
`c`, the rest of the tree weakened.  Iterated `d` times and then merged onto the target node by
`GKN.retargetR`, it is 4's retarget.

* `Ctx.Shifts.mono_right`, `mono_left`, `inserts_of`, `optInK_of`, `optInsK_of`: shifts weakened,
  with births and openings (`shOpen`: an arrow witness at its shifted witness `shiftW`, an identity
  one at its shift).
* `dmap τ k i k' g`: the label map, `lmap g` with the step into `c` replaced by the steps into
  `i :: τ` and its new child `k'`.
* `EdgeKind.sh`, `EdgeKind.keepK`: an edge under `c` shifted at its depth; `c`'s own edge kept
  (`◇_x` to `◇_{x.keep}`).
* `DSetup`: the conditions, as `CSetup`'s; ⭐`DSetup.ctx`: every node's context goes into its
  image's, by inclusion off `c`'s subtree and by `Ctx.Shifts` at its depth below `c` on it.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

-- As `GKNCollapse`: `GKN` with T and 4 together with `Opt` is 4e's later part (docs §12.60).
variable [ModalSys.KeepOff]

/-! ## Shifts, weakened -/

namespace Ctx

theorem Shifts.mono_right {k : ℕ} {Γ₁ Γ₂ Γ₃ : Ctx} (h : Shifts k Γ₁ Γ₂) (l : Γ₂.Le Γ₃) :
    Shifts k Γ₁ Γ₃ :=
  ⟨h.hF, fun v T hv => l.ref (h v T hv), fun y X hy => l.wit _ _ (h.wit y X hy)⟩

theorem Shifts.mono_left {k : ℕ} {Γ₀ Γ₁ Γ₂ : Ctx} (l : Γ₀.Le Γ₁) (h : Shifts k Γ₁ Γ₂) :
    Shifts k Γ₀ Γ₂ :=
  ⟨h.hF, fun v T hv => h v T (l.ref hv), fun y X hy => h.wit y X (l.wit y X hy)⟩

/-- Declarations the target holds already. -/
theorem Shifts.inserts_of {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Shifts k Γ₁ Γ₂) :
    ∀ {L : List (Root × VarType)}, L.Pairwise (fun b b' => b.1 ≠ b'.1) →
      (∀ b ∈ L, Γ₁.RootFresh b.1) → (∀ b ∈ L, Γ₂ (.root b.1) = some b.2) →
      Shifts k (Γ₁.inserts L) Γ₂
  | [], _, _, _ => h
  | b :: L, hp, hf, hL => by
      obtain ⟨hb, hp⟩ := List.pairwise_cons.mp hp
      have ih := Shifts.inserts_of h hp (fun b' h' => hf b' (List.mem_cons_of_mem _ h'))
        (fun b' h' => hL b' (List.mem_cons_of_mem _ h'))
      have hfr : (Γ₁.inserts L).RootFresh b.1 :=
        (hf b List.mem_cons_self).inserts L fun b' hm => (hb b' hm).symm
      exact (ih.insert hfr b.2).mono_right
        (Ctx.insert_le_of (Ctx.Le.refl Γ₂) (hL b List.mem_cons_self))

end Ctx

namespace GKN

/-- An opening shifted at level `j`: an arrow witness at its shifted witness, an identity one at
    its shift. -/
def shOpen (j : ℕ) : WitKind × VarSymb → WitKind × VarSymb
  | (.arrow, y) => (.arrow, y.shiftW j)
  | (.ident, y) => (.ident, y.shift j)

/-- ⭐**Opening a shifted view** where the target opens the shifted opening. -/
theorem _root_.V12M.Ctx.Shifts.optInK_of {j : ℕ} {Γ₁ Γ₂ : Ctx} (h : Ctx.Shifts j Γ₁ Γ₂)
    {κ : WitKind} {y : VarSymb} {X : VarType} (hw : Γ₁.witK κ y = some X)
    (hop : Γ₂.Opened (shOpen j (κ, y)).1 (shOpen j (κ, y)).2) :
    Ctx.Shifts j (Γ₁.optInK κ y) Γ₂ := by
  cases κ with
  | arrow => exact (h.optIn hw).mono_right (Ctx.optInK_le_of (κ := .arrow) (Ctx.Le.refl _) hop)
  | ident => exact (h.optInT hw).mono_right (Ctx.optInK_le_of (κ := .ident) (Ctx.Le.refl _) hop)

theorem _root_.V12M.Ctx.Shifts.optInsK_of {j : ℕ} {Γ₁ Γ₂ : Ctx} (h : Ctx.Shifts j Γ₁ Γ₂) :
    ∀ {L : List (WitKind × VarSymb)}, Γ₁.OptsEff L →
      (∀ o ∈ L, Γ₂.Opened (shOpen j o).1 (shOpen j o).2) →
      Ctx.Shifts j (Γ₁.optInsK L) Γ₂
  | [], _, _ => h
  | _ :: _, ⟨he, _, _, hX⟩, hop =>
      (Ctx.Shifts.optInsK_of h he fun o h' => hop o (List.mem_cons_of_mem _ h')).optInK_of
        hX (hop _ List.mem_cons_self)

/-! ## The label map -/

/-- ⭐**The label map moving `c = k :: τ` one level down**, under `τ`'s child `i :: τ` as its
    child `k'`: child indices by `g` (as `lmap g`), the step into `c` replaced by the steps into
    `i :: τ` and `k'`. -/
def dmap (τ : Lab) (k i k' : ℕ) (g : Lab → ℕ → ℕ) : Lab → Lab
  | [] => []
  | j :: ρ => if j :: ρ = k :: τ then k' :: g ρ i :: dmap τ k i k' g ρ
      else g ρ j :: dmap τ k i k' g ρ

theorem dmap_c (τ : Lab) (k i k' : ℕ) (g : Lab → ℕ → ℕ) :
    dmap τ k i k' g (k :: τ) = k' :: g τ i :: dmap τ k i k' g τ := by
  simp [dmap]

theorem dmap_cons {τ : Lab} {k i k' : ℕ} {g : Lab → ℕ → ℕ} {j : ℕ} {ρ : Lab}
    (h : j :: ρ ≠ k :: τ) : dmap τ k i k' g (j :: ρ) = g ρ j :: dmap τ k i k' g ρ := by
  simp only [dmap, if_neg h]

/-- An edge under `c`, shifted at its parent's depth below `c`: a `◇_y`-edge follows its
    witness. -/
def EdgeKind.sh (d : ℕ) : EdgeKind → EdgeKind
  | .box => .box
  | .dia y => .dia (y.shift d)

/-- `c`'s own edge, moved one level down: a `◇_x`-edge to the kept `◇_{x.keep}`. -/
def EdgeKind.keepK : EdgeKind → EdgeKind
  | .box => .box
  | .dia x => .dia (.step x .keep)

/-- ⭐**The deepening conditions**: the target satisfies the invariant (under 4); `τ`'s child
    `i :: τ` (not `c`) has an edge; off `c`'s subtree edges, births and openings go to themselves
    (edges fitting, openings opened); `c`'s edge to its kept kind; under `c` edges and openings
    go to their shifts at their depth, births to the image; the target's names are the
    source's. -/
structure DSetup (Γ₀ : Ctx) (τ : Lab) (k i k' : ℕ) (g : Lab → ℕ → ℕ) (S S' : Tree) : Prop where
  ok : S'.OK Γ₀
  hF : ModalSys.Four = true
  hik : i ≠ k
  hi : S.edge (i :: τ) ≠ none
  edge_off : ∀ c e, S.edge c = some e → ¬ (k :: τ) <:+ c →
    ∃ e', S'.edge (dmap τ k i k' g c) = some e' ∧
      e.Fits (S'.ctxAt Γ₀ (dmap τ k i k' g c)) e'
  edge_c : ∀ e, S.edge (k :: τ) = some e → S'.edge (dmap τ k i k' g (k :: τ)) = some e.keepK
  edge_under : ∀ j ρ e, S.edge (j :: ρ) = some e → (k :: τ) <:+ ρ →
    S'.edge (dmap τ k i k' g (j :: ρ)) = some (e.sh (cdepth τ ρ))
  birth : ∀ ρ b, b ∈ S.birthsAt ρ → b ∈ S'.birthsAt (dmap τ k i k' g ρ)
  opens_off : ∀ ρ, ¬ (k :: τ) <:+ ρ → ∀ o ∈ S.opensAt ρ,
    (S'.ctxAt Γ₀ (dmap τ k i k' g ρ)).Opened o.1 o.2
  opens_under : ∀ ρ, (k :: τ) <:+ ρ → ∀ o ∈ S.opensAt ρ,
    (S'.ctxAt Γ₀ (dmap τ k i k' g ρ)).Opened (shOpen (cdepth τ ρ) o).1
      (shOpen (cdepth τ ρ) o).2
  names : ∀ b ∈ S'.births, ∃ b₀ ∈ S.births, b₀.2.1 = b.2.1
  hc : S.edge (k :: τ) ≠ none

namespace DSetup

variable {Γ₀ : Ctx} {τ : Lab} {k i k' : ℕ} {g : Lab → ℕ → ℕ} {S S' : Tree}

/-- A node's births, shifted into its image. -/
theorem births_sh (ds : DSetup Γ₀ τ k i k' g S S') (hS : S.OK Γ₀) {d : ℕ} {V W : Ctx}
    (ρ : Lab) (hV : Ctx.Shifts d V W) (hW : W.Le (S'.ctxAt Γ₀ (dmap τ k i k' g ρ)))
    (hfr : ∀ b ∈ S.birthsAt ρ, V.RootFresh b.1) :
    Ctx.Shifts d (V.inserts (S.birthsAt ρ)) (S'.ctxAt Γ₀ (dmap τ k i k' g ρ)) :=
  (hV.mono_right hW).inserts_of (Tree.birthsAt_pairwise hS ρ) hfr
    fun b hb => Tree.ctxAt_root ds.ok (ds.birth ρ b hb)

/-- ⭐**Every node's context goes into its image's**: by inclusion off `c`'s subtree, shifted
    at its depth below `c` on it. -/
theorem ctx (ds : DSetup Γ₀ τ k i k' g S S') (hS : S.OK Γ₀) :
    ∀ ρ, (¬ (k :: τ) <:+ ρ → (S.ctxAt Γ₀ ρ).Le (S'.ctxAt Γ₀ (dmap τ k i k' g ρ))) ∧
      ((k :: τ) <:+ ρ →
        Ctx.Shifts (cdepth τ ρ) (S.ctxAt Γ₀ ρ) (S'.ctxAt Γ₀ (dmap τ k i k' g ρ)))
  | [] => by
      refine ⟨fun _ => ?_, fun h => absurd h.length_le (by simp)⟩
      have hΞ : Γ₀.Le (S'.ctxAt Γ₀ []) := by
        simp only [Tree.ctxAt]
        exact (Ctx.le_inserts _ (Tree.birthsAt_pairwise ds.ok _)
          fun b hb => ds.ok.fresh _ (Tree.mem_birthsAt.mp hb)).trans (Ctx.le_optInsK _ _)
      simp only [Tree.ctxAt]
      exact Ctx.optInsK_le_of _
        (Ctx.inserts_le_of _ hΞ fun b hb => Tree.ctxAt_root ds.ok (ds.birth [] b hb))
        (ds.opens_off [] (fun h => absurd h.length_le (by simp)))
  | j :: ρ => by
      obtain ⟨ihL, ihC⟩ := ctx ds hS ρ
      by_cases hc : j :: ρ = k :: τ
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hc
        refine ⟨fun h => absurd (List.suffix_refl _) h, fun _ => ?_⟩
        have hoff : ¬ (j :: ρ) <:+ ρ := fun h' => by have := h'.length_le; simp at this
        have hL := ihL hoff
        -- `c`'s parent's view, shifted into the view of `i :: ρ`'s image
        have hP : (S.ctxAt Γ₀ ρ).boxIn.Le (S'.ctxAt Γ₀ (g ρ i :: dmap ρ j i k' g ρ)) :=
          hL.boxIn.trans (Tree.boxIn_le_child ds.ok _ _)
        have hV : Ctx.Shifts 0 (S.view (j :: ρ) (S.ctxAt Γ₀ ρ))
            (S'.ctxAt Γ₀ (dmap ρ j i k' g (j :: ρ))) := by
          rw [dmap_c]
          cases he : S.edge (j :: ρ) with
          | none => exact absurd he ds.hc
          | some e =>
              have he' := ds.edge_c e he
              rw [dmap_c] at he'
              cases e with
              | box =>
                  rw [Tree.view_box (Or.inr he)]
                  refine (Ctx.shifts_boxIn_boxIn ds.hF _).mono_right ?_
                  have hv := Tree.view_le_ctxAt ds.ok k' (g ρ i :: dmap ρ j i k' g ρ)
                  rw [Tree.view_box (Or.inr he')] at hv
                  exact hP.boxIn.trans hv
              | dia x =>
                  rw [Tree.view_dia he]
                  refine (Ctx.shifts_diaIn_keep ds.hF _ x).mono_right ?_
                  have hv := Tree.view_le_ctxAt ds.ok k' (g ρ i :: dmap ρ j i k' g ρ)
                  rw [Tree.view_dia he'] at hv
                  exact (hP.diaIn _).trans hv
        have hB := ds.births_sh hS (j :: ρ) hV (Ctx.Le.refl _)
          fun b hb => Tree.view_fresh hS j ρ hb
        rw [cdepth_c]
        rw [Tree.ctxAt_eq_pre]
        refine hB.optInsK_of (hS.eff (j :: ρ)) fun o ho => ?_
        have := ds.opens_under (j :: ρ) (List.suffix_refl _) o ho
        rwa [cdepth_c] at this
      · by_cases hu : (k :: τ) <:+ ρ
        · refine ⟨fun h => absurd (hu.trans (List.suffix_cons j ρ)) h, fun _ => ?_⟩
          have hC := ihC hu
          rw [cdepth_cons hu]
          have hV : Ctx.Shifts (cdepth τ ρ + 1) (S.view (j :: ρ) (S.ctxAt Γ₀ ρ))
              (S'.ctxAt Γ₀ (dmap τ k i k' g (j :: ρ))) := by
            rw [dmap_cons hc]
            cases he : S.edge (j :: ρ) with
            | none =>
                rw [Tree.view_box (Or.inl he)]
                exact hC.boxIn.mono_right (Tree.boxIn_le_child ds.ok _ _)
            | some e =>
                have he' := ds.edge_under j ρ e he hu
                rw [dmap_cons hc] at he'
                cases e with
                | box =>
                    rw [Tree.view_box (Or.inr he)]
                    exact hC.boxIn.mono_right (Tree.boxIn_le_child ds.ok _ _)
                | dia y =>
                    rw [Tree.view_dia he]
                    have hv := Tree.view_le_ctxAt ds.ok (g ρ j) (dmap τ k i k' g ρ)
                    rw [Tree.view_dia he'] at hv
                    exact (hC.diaIn y).mono_right hv
          have hB := ds.births_sh hS (j :: ρ) hV (Ctx.Le.refl _)
            fun b hb => Tree.view_fresh hS j ρ hb
          rw [Tree.ctxAt_eq_pre]
          refine hB.optInsK_of (hS.eff (j :: ρ)) fun o ho => ?_
          have := ds.opens_under (j :: ρ) (hu.trans (List.suffix_cons j ρ)) o ho
          rwa [cdepth_cons hu] at this
        · have hoff : ¬ (k :: τ) <:+ (j :: ρ) := fun h => by
            rcases List.suffix_cons_iff.mp h with h | h
            · exact hc h.symm
            · exact hu h
          refine ⟨fun _ => ?_, fun h => absurd h hoff⟩
          have hL := ihL hu
          have e₁ := dmap_cons (τ := τ) (k := k) (i := i) (k' := k') (g := g) hc
          have hv : (S.view (j :: ρ) (S.ctxAt Γ₀ ρ)).Le
              (S'.ctxAt Γ₀ (dmap τ k i k' g (j :: ρ))) := by
            rw [e₁]
            exact Tree.view_le_of hL (Tree.view_le_ctxAt ds.ok (g ρ j) (dmap τ k i k' g ρ))
              (Tree.ctxAt_wit ds.ok (g ρ j) (dmap τ k i k' g ρ)) fun e he => by
                obtain ⟨e', he', hf⟩ := ds.edge_off _ e he hoff
                rw [e₁] at he' hf
                exact ⟨e', he', hf⟩
          have hO' := ds.opens_off (j :: ρ) hoff
          have hb' : ∀ b ∈ S.birthsAt (j :: ρ),
              (S'.ctxAt Γ₀ (dmap τ k i k' g (j :: ρ))) (.root b.1) = some b.2 :=
            fun b hb => Tree.ctxAt_root ds.ok (ds.birth (j :: ρ) b hb)
          simp only [Tree.ctxAt]
          exact Ctx.optInsK_le_of _ (Ctx.inserts_le_of _ hv hb') hO'

/-- Reachable nodes go to reachable nodes: the moved edge goes through the new node under
    `i :: τ`, the others map to edges. -/
theorem reach (ds : DSetup Γ₀ τ k i k' g S S') {ν : Lab} (hr : S.Reach ν) :
    S'.Reach (dmap τ k i k' g ν) :=
  Tree.reach_map (dmap τ k i k' g) rfl (fun j ρ he hr' => by
    obtain ⟨e, he'⟩ := Option.ne_none_iff_exists'.mp he
    by_cases hc : j :: ρ = k :: τ
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hc
      have hni : i :: ρ ≠ j :: ρ := fun e => ds.hik (List.cons.inj e).1
      have hi' := dmap_cons (k := j) (i := i) (k' := k') (g := g) hni
      rw [dmap_c]
      refine Tree.reach_cons (Tree.reach_cons hr' ?_) ?_
      · obtain ⟨ei, hei⟩ := Option.ne_none_iff_exists'.mp ds.hi
        obtain ⟨e', h', _⟩ := ds.edge_off _ ei hei (fun h => hni
          (List.IsSuffix.eq_of_length h rfl).symm)
        rw [← hi', h']
        exact Option.some_ne_none _
      · rw [← dmap_c, ds.edge_c e he']
        exact Option.some_ne_none _
    · refine (dmap_cons hc).symm ▸ Tree.reach_cons hr' ?_
      rw [← dmap_cons hc]
      by_cases hu : (k :: τ) <:+ (j :: ρ)
      · rw [ds.edge_under j ρ e he'
          ((List.suffix_cons_iff.mp hu).resolve_left fun e => hc e.symm)]
        exact Option.some_ne_none _
      · obtain ⟨e', h', _⟩ := ds.edge_off _ e he' hu
        rw [h']
        exact Option.some_ne_none _) ν hr

end DSetup


/-! ## The setup as the tree grows -/

theorem dmap_setIdx_off {τ : Lab} {k i k' : ℕ} (g : Lab → ℕ → ℕ) {σ' : Lab} {j j' : ℕ}
    (hν : ¬ (σ' = τ ∧ i = j)) :
    ∀ ρ, ¬ (j :: σ') <:+ ρ → dmap τ k i k' (setIdx g σ' j j') ρ = dmap τ k i k' g ρ
  | [], _ => rfl
  | l :: ρ, h => by
      have hρ : ¬ (j :: σ') <:+ ρ := fun h' => h (h'.trans (List.suffix_cons l ρ))
      have hne : ¬ (ρ = σ' ∧ l = j) := fun ⟨h₁, h₂⟩ => h (by subst h₁ h₂; exact List.suffix_refl _)
      simp only [dmap]
      rw [dmap_setIdx_off g hν ρ hρ]
      split
      · rename_i hc
        obtain ⟨-, rfl⟩ := List.cons.inj hc
        unfold setIdx
        rw [if_neg (fun h' => hν ⟨h'.1.symm, h'.2⟩)]
      · unfold setIdx
        rw [if_neg hne]

theorem dmap_setIdx_new {τ : Lab} {k i k' : ℕ} (g : Lab → ℕ → ℕ) {σ' : Lab} {j j' : ℕ}
    (hν : ¬ (σ' = τ ∧ i = j)) (h : j :: σ' ≠ k :: τ) :
    dmap τ k i k' (setIdx g σ' j j') (j :: σ') = j' :: dmap τ k i k' g σ' := by
  rw [dmap_cons h, dmap_setIdx_off g hν σ' (fun h' => by have := h'.length_le; simp at this)]
  unfold setIdx
  rw [if_pos ⟨rfl, rfl⟩]

namespace DSetup

variable {Γ₀ : Ctx} {τ : Lab} {k i k' : ℕ} {g : Lab → ℕ → ℕ} {S S' : Tree}

theorem fresh (ds : DSetup Γ₀ τ k i k' g S S') {r : Root} (hr : S.Fresh Γ₀ r) : S'.Fresh Γ₀ r :=
  ⟨hr.ctx, fun b hb he => by
    obtain ⟨b₀, hb₀, he₀⟩ := ds.names b hb
    exact hr.births b₀ hb₀ (he₀.trans he)⟩

/-- ⭐**The setup survives a birth**, at the node's image, under the same name. -/
theorem addBirth (ds : DSetup Γ₀ τ k i k' g S S') {u : ℕ} (hu : S.Fresh Γ₀ (.free u))
    (σ' : Lab) (T : VarType) :
    DSetup Γ₀ τ k i k' g (S.addBirth σ' (.free u) T)
      (S'.addBirth (dmap τ k i k' g σ') (.free u) T) := by
  have hk := Tree.ctxAt_addBirth (Γ₀ := Γ₀) (ds.fresh hu) (dmap τ k i k' g σ') T
  refine ⟨ds.ok.addBirth (ds.fresh hu) _ T, ds.hF, ds.hik, ds.hi, fun c e he hc => ?_, ds.edge_c,
    ds.edge_under, fun ρ b hb => ?_, fun ρ hρ o ho => (ds.opens_off ρ hρ o ho).mono (hk _),
    fun ρ hρ o ho => (ds.opens_under ρ hρ o ho).mono (hk _), fun b hb => ?_, ds.hc⟩
  · obtain ⟨e', he', hf⟩ := ds.edge_off c e he hc
    exact ⟨e', he', hf.mono (hk _)⟩
  · rw [Tree.birthsAt_addBirth] at hb ⊢
    split_ifs at hb with hσ
    · subst hσ
      rw [if_pos rfl]
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ds.birth _ b hb)
    · have := ds.birth ρ b hb
      split_ifs
      · exact List.mem_cons_of_mem _ this
      · exact this
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨(σ', .free u, T), List.mem_cons_self, rfl⟩
    · obtain ⟨b₀, hb₀, he⟩ := ds.names b hb
      exact ⟨b₀, List.mem_cons_of_mem _ hb₀, he⟩

/-- The opening a node's opening goes to: itself off `c`'s subtree, shifted on it. -/
def openImg (τ : Lab) (k : ℕ) (ρ : Lab) (o : WitKind × VarSymb) : WitKind × VarSymb :=
  if (k :: τ) <:+ ρ then shOpen (cdepth τ ρ) o else o

/-- A source witness gives the target's witness for the image opening. -/
theorem wit_img (ds : DSetup Γ₀ τ k i k' g S S') (hS : S.OK Γ₀) {ρ : Lab}
    {κ : WitKind} {y : VarSymb} {X : VarType} (hX : (S.ctxAt Γ₀ ρ).witK κ y = some X) :
    (S'.ctxAt Γ₀ (dmap τ k i k' g ρ)).witK (openImg τ k ρ (κ, y)).1 (openImg τ k ρ (κ, y)).2 =
      some X := by
  unfold openImg
  split_ifs with hu
  · have hC := (ds.ctx hS ρ).2 hu
    cases κ with
    | ident => exact hC.witT hX
    | arrow => exact hC.wit y X hX
  · exact ((ds.ctx hS ρ).1 hu).witK hX

/-- ⭐**The setup survives an opening** that takes effect, its image opened at the node's
    image. -/
theorem addOpen (ds : DSetup Γ₀ τ k i k' g S S') (hO : ModalSys.Opt = true) (hS : S.OK Γ₀)
    {σ' : Lab} {κ : WitKind} {y : VarSymb} {X : VarType}
    (hX : (S.ctxAt Γ₀ σ').witK κ y = some X) :
    DSetup Γ₀ τ k i k' g (S.addOpen σ' κ y)
      (S'.addOpen (dmap τ k i k' g σ') (openImg τ k σ' (κ, y)).1 (openImg τ k σ' (κ, y)).2) := by
  have hk := Tree.ctxAt_addOpen (D := S') (Γ₀ := Γ₀) (dmap τ k i k' g σ')
    (openImg τ k σ' (κ, y)).1 (openImg τ k σ' (κ, y)).2
  have hwX := ds.wit_img hS hX
  have hnew : ((S'.addOpen (dmap τ k i k' g σ') (openImg τ k σ' (κ, y)).1
      (openImg τ k σ' (κ, y)).2).ctxAt Γ₀ (dmap τ k i k' g σ')).Opened
      (openImg τ k σ' (κ, y)).1 (openImg τ k σ' (κ, y)).2 := by
    rw [Tree.ctxAt_addOpen_self]
    exact Ctx.opened_self hwX
  have hnew' : ∀ o', o' = openImg τ k σ' (κ, y) →
      ((S'.addOpen (dmap τ k i k' g σ') (openImg τ k σ' (κ, y)).1
        (openImg τ k σ' (κ, y)).2).ctxAt Γ₀ (dmap τ k i k' g σ')).Opened o'.1 o'.2 :=
    fun o' e => by subst e; exact hnew
  refine ⟨ds.ok.addOpen hO hwX, ds.hF, ds.hik, ds.hi, fun c e he hc => ?_, ds.edge_c,
    ds.edge_under, ds.birth, fun ρ hρ o ho => ?_, fun ρ hρ o ho => ?_, ds.names, ds.hc⟩
  · obtain ⟨e', he', hf⟩ := ds.edge_off c e he hc
    exact ⟨e', he', hf.mono (hk _)⟩
  · rw [Tree.opensAt_addOpen] at ho
    split_ifs at ho with hσ
    · subst hσ
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hnew' _ (by simp [openImg, hρ])
      · exact (ds.opens_off _ hρ o ho).mono (hk _)
    · exact (ds.opens_off ρ hρ o ho).mono (hk _)
  · rw [Tree.opensAt_addOpen] at ho
    split_ifs at ho with hσ
    · subst hσ
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hnew' _ (by simp [openImg, hρ])
      · exact (ds.opens_under _ hρ o ho).mono (hk _)
    · exact (ds.opens_under ρ hρ o ho).mono (hk _)

/-- The edge a new child's edge goes to: itself off `c`'s subtree, shifted on it. -/
def edgeImg (τ : Lab) (k : ℕ) (σ' : Lab) (e : EdgeKind) : EdgeKind :=
  if (k :: τ) <:+ σ' then e.sh (cdepth τ σ') else e

/-- ⭐**The setup survives a new child**: the source's vacant, the target's fresh, its edge
    shifted on `c`'s subtree. -/
theorem addEdge {Δ Θ : Seq σ Γ₀ S} {Δ' Θ' : Seq σ Γ₀ S'} (ds : DSetup Γ₀ τ k i k' g S S')
    {σ' : Lab} {j j' : ℕ} (hv : Vacant S (j :: σ') Δ Θ)
    (hv' : Vacant S' (j' :: dmap τ k i k' g σ') Δ' Θ') (e : EdgeKind)
    (hne : j :: σ' ≠ k :: τ) :
    DSetup Γ₀ τ k i k' (setIdx g σ' j j') (S.addEdge (j :: σ') e)
      (S'.addEdge (j' :: dmap τ k i k' g σ') (edgeImg τ k σ' e)) := by
  have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) (hv'.edge _ (List.suffix_refl _)) (edgeImg τ k σ' e)
  have hν : ¬ (σ' = τ ∧ i = j) := fun ⟨h₁, h₂⟩ => by
    subst h₁ h₂
    exact ds.hi (hv.edge _ (List.suffix_refl _))
  have hnew := dmap_setIdx_new (τ := τ) (k := k) (k' := k') g hν hne (j' := j')
  have hoff : ∀ ρ, ¬ (j :: σ') <:+ ρ →
      dmap τ k i k' (setIdx g σ' j j') ρ = dmap τ k i k' g ρ := dmap_setIdx_off g hν
  have hcS : ¬ (j :: σ') <:+ (k :: τ) := fun h => ds.hc (hv.edge _ h)
  have hiS : ¬ (j :: σ') <:+ (i :: τ) := fun h => ds.hi (hv.edge _ h)
  have hvac : ∀ c e₁, S'.edge (dmap τ k i k' g c) = some e₁ →
      dmap τ k i k' g c ≠ j' :: dmap τ k i k' g σ' := fun c e₁ he₁ heq => by
    rw [heq, hv'.edge _ (List.suffix_refl _)] at he₁
    cases he₁
  refine ⟨ds.ok.addEdge (hv'.edge _ (List.suffix_refl _)) _, ds.hF, ds.hik, ?_,
    fun c e₁ he₁ hc₁ => ?_, fun e₁ he => ?_, fun j₁ ρ e₁ he₁ hu => ?_, fun ρ b hb => ?_,
    fun ρ hρ o ho => ?_, fun ρ hρ o ho => ?_, ds.names, ?_⟩
  · rw [Tree.edge_addEdge]
    split_ifs
    · exact Option.some_ne_none _
    · exact ds.hi
  · rw [Tree.edge_addEdge] at he₁
    split_ifs at he₁ with hcj
    · cases he₁
      subst hcj
      have hσ : ¬ (k :: τ) <:+ σ' := fun h => hc₁ (h.trans (List.suffix_cons j σ'))
      refine ⟨e, ?_, .of_compat (EdgeKind.compat_refl' e)⟩
      rw [hnew, Tree.edge_addEdge, if_pos rfl]
      unfold edgeImg
      rw [if_neg hσ]
    · have hoffc : ¬ (j :: σ') <:+ c := fun hs => by rw [hv.edge c hs] at he₁; cases he₁
      obtain ⟨e', he', hf⟩ := ds.edge_off c e₁ he₁ hc₁
      rw [hoff c hoffc]
      refine ⟨e', ?_, hf.mono (hk _)⟩
      rw [Tree.edge_addEdge, if_neg (hvac c e' he')]
      exact he'
  · rw [Tree.edge_addEdge, if_neg (fun h => hcS (by simp [h]))] at he
    have he' := ds.edge_c e₁ he
    rw [hoff _ hcS, Tree.edge_addEdge, if_neg (hvac _ _ he')]
    exact he'
  · rw [Tree.edge_addEdge] at he₁
    split_ifs at he₁ with hcj
    · cases he₁
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcj
      rw [hnew, Tree.edge_addEdge, if_pos rfl]
      unfold edgeImg
      rw [if_pos hu]
    · have hoffc : ¬ (j :: σ') <:+ (j₁ :: ρ) := fun hs => by
        rw [hv.edge _ hs] at he₁; cases he₁
      have he' := ds.edge_under j₁ ρ e₁ he₁ hu
      rw [hoff _ hoffc, Tree.edge_addEdge, if_neg (hvac _ _ he')]
      exact he'
  · rw [hoff ρ (hv.births _ (Tree.mem_birthsAt.mp hb))]
    exact ds.birth ρ b hb
  · rw [hoff ρ (hv.not_opensAt ho)]
    exact (ds.opens_off ρ hρ o ho).mono (hk _)
  · rw [hoff ρ (hv.not_opensAt ho)]
    exact (ds.opens_under ρ hρ o ho).mono (hk _)
  · rw [Tree.edge_addEdge]
    split_ifs
    · exact Option.some_ne_none _
    · exact ds.hc

end DSetup


/-! ## Formulas at nodes, shifted -/

/-- A single-root substitution's witnesses go to themselves, so across a shift they
    correspond. -/
theorem _root_.V12M.Subst.ShiftCorrW.single {σ : Signature} {k : ℕ} {Λ Ω Ω' : Ctx} {r : Root}
    {T : VarType} {D : Ctx.Shifts k Ω Ω'} (_hr : Λ.RootFresh r) (hle : Λ.Le Ω) {e : SubE σ Ω}
    {e' : SubE σ Ω'} :
    Subst.ShiftCorrW (Λ.insert r T) D (Subst.single r e) (Subst.single r e') := by
  intro y X hy z hzi
  have hz : y = z := hzi
  subst hz
  refine ⟨rfl, rfl, rfl, X, hle.wit y X (Ctx.insert_wit_some hy), ?_⟩
  change SubE.Sim X (SubE.ren (.step (y.shiftW k) .dia))
    (SubE.ren ((VarSymb.step y .dia).shift k))
  rw [VarSymb.shift_dia_shiftW]
  exact .refl _

/-- ⭐**Shifting a single-root substitution** is substituting the shifted entry into the
    shifted formula. -/
theorem _root_.V12M.WFF.shift_single {σ : Signature} {k : ℕ} {Λ Λ' Ω Ω' : Ctx} {d d' : ℕ}
    (C : Ctx.Shifts k Λ Λ') (D : Ctx.Shifts k Ω Ω') {r : Root} (hr : Λ.RootFresh r)
    (hr' : Λ'.RootFresh r) {T : VarType} (hle : Λ.Le Ω) (hle' : Λ'.Le Ω') {e : SubE σ Ω}
    (he : e.OkRef T) (hs : (Λ.insert r T).SlotsFrom d) (hs' : (Λ'.insert r T).SlotsFrom d)
    (ht : Ω.SlotsFrom d') (ht' : Ω'.SlotsFrom d') (φ : WFF σ (Λ.insert r T) d) :
    WFF.shift D ht (WFF.subst (Subst.singleIdx r e) (Subst.single r e)
        (Subst.ok_single hle he) (Subst.coh_single hr hle he) hs ht φ) =
      WFF.subst (Subst.singleIdx r (e.shift D)) (Subst.single r (e.shift D))
        (Subst.ok_single hle' (SubE.okRef_shift D he))
        (Subst.coh_single hr' hle' (SubE.okRef_shift D he)) hs' ht'
        (WFF.shift (C.insert hr T) hs φ) := by
  refine WFF.shift_subst (C.insert hr T) D _ _ _ _ _ _ hs hs' ht ht' ?_ φ
    (fun _ => Subst.ShiftCorrW.single hr hle)
  refine Subst.shiftCorr_of (Subst.ok_single hle he) ?_
  intro v U hlp hv
  by_cases hvr : v = .root r
  · subst hvr
    have hU : T = U := by simpa [Ctx.insert] using hv
    subst hU
    change SubE.Sim _ (Subst.at _ (.root r)) _
    rw [Subst.single_self, Subst.at_single_root]
    exact .refl _
  · have hv' : Λ v = some U := Ctx.insert_ne_some hv hvr
    have hne := Ctx.ref_rt_ne hr ((Ctx.ref_nonproj _ hlp).trans hv')
    change SubE.Sim U (Subst.at _ _) (SubE.shift _ (if v = _ then _ else _))
    rw [if_neg hvr, Subst.single_at_ne (by rwa [VarSymb.shift_rt])]
    exact .refl _

/-- Shifting an instance is instantiating the shift with the shifted term. -/
theorem _root_.V12M.WFF.shift_instantiate {σ : Signature} {k : ℕ} {Γ₁ Γ₂ : Ctx} [Γ₁.NoSlots]
    [Γ₂.NoSlots] (C : Ctx.Shifts k Γ₁ Γ₂) {T : VarType} {a : Ann T} (t : Term σ Γ₁ T a)
    (φ : WFF σ (Γ₁.insert (.bnd 0) T) 1) :
    WFF.shift C Ctx.NoSlots.slots (WFF.instantiate Ctx.NoSlots.slots t φ) =
      WFF.instantiate Ctx.NoSlots.slots (Term.shift C t)
        (WFF.shift (C.insert ((Ctx.NoSlots.slots (Γ := Γ₁)).rootFresh le_rfl) T)
          ((Ctx.NoSlots.slots (Γ := Γ₁)).insert T) φ) :=
  WFF.shift_single C C ((Ctx.NoSlots.slots (Γ := Γ₁)).rootFresh le_rfl)
    ((Ctx.NoSlots.slots (Γ := Γ₂)).rootFresh le_rfl) (Ctx.Le.refl _) (Ctx.Le.refl _)
    (e := .tm t) rfl _ _ _ _ φ

/-- Shifting a bound eigenvariable is binding it in the shift, the root fresh on both sides. -/
theorem _root_.V12M.WFF.shift_bindFree {σ : Signature} {k : ℕ} {Γ₁ Γ₂ : Ctx} [Γ₁.NoSlots]
    [Γ₂.NoSlots] (C : Ctx.Shifts k Γ₁ Γ₂) {u : ℕ} (hu : Γ₁.RootFresh (.free u))
    (hu' : Γ₂.RootFresh (.free u)) (T : VarType) (φ : WFF σ (Γ₁.insert (.free u) T) 0) :
    WFF.shift (C.insert ((Ctx.NoSlots.slots (Γ := Γ₁)).rootFresh le_rfl) T)
        ((Ctx.NoSlots.slots (Γ := Γ₁)).insert T) (WFF.bindFree u hu Ctx.NoSlots.slots T φ) =
      WFF.bindFree u hu' Ctx.NoSlots.slots T
        (WFF.shift (C.insert hu T) ((Ctx.NoSlots.slots (Γ := Γ₁)).insertFree u T) φ) :=
  WFF.shift_single C (C.insert ((Ctx.NoSlots.slots (Γ := Γ₁)).rootFresh le_rfl) T) hu hu'
    (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ₁)).rf T)
    (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ₂)).rf T)
    (e := .ren (.root (.bnd 0))) (Ctx.ref_insert_root Γ₁ (.bnd 0) T) _ _ _ _ φ

theorem _root_.V12M.WFF.shift_level {σ : Signature} {k k' : ℕ} {Γ₁ Γ₂ : Ctx} {d : ℕ}
    (e : k = k') (h : Ctx.Shifts k Γ₁ Γ₂) (h' : Ctx.Shifts k' Γ₁ Γ₂)
    (hs : Γ₁.SlotsFrom d) (φ : WFF σ Γ₁ d) : WFF.shift h hs φ = WFF.shift h' hs φ := by
  subst e
  rfl

/-- A witness, shifted: of its shifted opening's kind. -/
theorem _root_.V12M.Ctx.Shifts.witK_sh {j : ℕ} {Γ₁ Γ₂ : Ctx} (C : Ctx.Shifts j Γ₁ Γ₂)
    {κ : WitKind} {y : VarSymb} {X : VarType} (hw : Γ₁.witK κ y = some X) :
    Γ₂.witK (shOpen j (κ, y)).1 (shOpen j (κ, y)).2 = some X := by
  cases κ with
  | arrow => exact C.wit y X hw
  | ident => exact C.witT hw

/-- A witness's view, shifted into its shifted opening's view. -/
theorem _root_.V12M.Ctx.Shifts.optInKS {j : ℕ} {Γ₁ Γ₂ : Ctx} (C : Ctx.Shifts j Γ₁ Γ₂)
    {κ : WitKind} {y : VarSymb} {X : VarType} (hw : Γ₁.witK κ y = some X) :
    Ctx.Shifts j (Γ₁.optInK κ y) (Γ₂.optInK (shOpen j (κ, y)).1 (shOpen j (κ, y)).2) := by
  cases κ with
  | arrow => exact C.optIn hw
  | ident => exact C.optInT hw

/-- ⭐**An opened witness stays opened under a shift**, as its shifted opening. -/
theorem _root_.V12M.Ctx.Shifts.opened {j : ℕ} {Γ₁ Γ₂ : Ctx} (C : Ctx.Shifts j Γ₁ Γ₂)
    {κ : WitKind} {y : VarSymb} (h : Γ₁.Opened κ y) :
    Γ₂.Opened (shOpen j (κ, y)).1 (shOpen j (κ, y)).2 := by
  obtain ⟨X, hX, hXd⟩ := h
  refine ⟨X, C.witK_sh hX, ?_⟩
  cases κ with
  | arrow =>
      have := C (.step y .dia) X ((Ctx.ref_nonproj _ rfl).trans hXd)
      rwa [VarSymb.shift_dia_shiftW, Ctx.ref_nonproj _ rfl] at this
  | ident =>
      have := C (.step y .at) X ((Ctx.ref_nonproj _ rfl).trans hXd)
      rwa [VarSymb.shift_proj (s := Step.at) rfl, Ctx.ref_nonproj _ rfl] at this

/-- Shifting `◇⁰_y ψ` is `◇⁰` of the shifted opening, of `ψ` shifted into its view. -/
theorem _root_.V12M.WFF.shift_optx {σ : Signature} (hO : ModalSys.Opt = true) {j : ℕ}
    {Γ₁ Γ₂ : Ctx} (C : Ctx.Shifts j Γ₁ Γ₂) (hs : Γ₁.SlotsFrom 0) {κ : WitKind} {y : VarSymb}
    {X : VarType} (hw : Γ₁.witK κ y = some X) (hy : ∃ X, Γ₁.witK κ y = some X)
    (ψ : WFF σ (Γ₁.optInK κ y) 0) (hs' : (Γ₁.optInK κ y).SlotsFrom 0) :
    WFF.shift C hs (.optx hO κ y hy ψ) = .optx hO (shOpen j (κ, y)).1 (shOpen j (κ, y)).2
      ⟨X, C.witK_sh hw⟩ (WFF.shift (C.optInKS hw) hs' ψ) := by
  cases κ <;> rfl

/-- Shifting a fold one level in is folding the shift. -/
theorem _root_.V12M.WFF.shift_fold {σ : Signature} (hO : ModalSys.Opt = true) {j : ℕ}
    {Γ₁ Γ₂ : Ctx} (C : Ctx.Shifts j Γ₁ Γ₂) (hs : Γ₁.SlotsFrom 0) (x : VarSymb)
    (hx : ∃ X, Γ₁.ref x = some (.VTypeDia X))
    (hx' : ∃ X, Γ₂.ref (x.shift j) = some (.VTypeDia X)) (θ : WFF σ (Γ₁.diaIn x) 0) :
    WFF.shift C.boxIn hs.boxIn (WFF.fold hO x hx θ) =
      WFF.fold hO (x.shift j) hx' (WFF.shift (C.diaIn x) (hs.diaIn x) θ) := by
  obtain ⟨X, hX⟩ := id hx
  unfold WFF.fold
  exact congrArg (WFF.optx hO .arrow (x.shift j) _)
    (WFF.shift_mono (C.diaIn x) (C.boxIn.optIn (Ctx.boxIn_wit_mk hO hX)) _ _ _ _ θ)

/-- Shifting keeps atoms atoms. -/
theorem _root_.V12M.WFF.IsAtom.shift {σ : Signature} {k : ℕ} {Γ₁ Γ₂ : Ctx} {d : ℕ}
    {h : Ctx.Shifts k Γ₁ Γ₂} {hs : Γ₁.SlotsFrom d} :
    ∀ {φ : WFF σ Γ₁ d}, φ.IsAtom → (WFF.shift h hs φ).IsAtom
  | .atom _, _ => trivial
  | .eq _ _, _ => trivial

/-- ⭐A shift of a weakening at a node is a weakening of a shift, labels and levels agreeing. -/
theorem LF.sh_eq {σ : Signature} {Γ₀ : Ctx} {D : Tree} {A A' B : Ctx} {d d' : ℕ} {a a' : Lab}
    (e : a = a') (ed : d = d') (h : Ctx.Shifts d A' (D.ctxAt Γ₀ a)) (hs : A'.SlotsFrom 0)
    (l : A.Le A') (h₀ : Ctx.Shifts d' A B) (hs₀ : A.SlotsFrom 0) (l' : B.Le (D.ctxAt Γ₀ a'))
    (φ : WFF σ A 0) :
    (⟨a, WFF.shift h hs (WFF.mono l φ)⟩ : LF σ Γ₀ D) =
      ⟨a', WFF.mono l' (WFF.shift h₀ hs₀ φ)⟩ := by
  subst e ed
  exact congrArg (Sigma.mk a) (WFF.shift_mono h₀ h l l' hs₀ hs φ)

namespace DSetup

variable {σ : Signature} {Γ₀ : Ctx} {τ : Lab} {k i k' : ℕ} {g : Lab → ℕ → ℕ} {S S' : Tree}

/-- ⭐**A formula at a node, into its image**: shifted under `c`, weakened elsewhere. -/
noncomputable def F (ds : DSetup Γ₀ τ k i k' g S S') (h0 : Γ₀.SlotsFrom 0) (hS : S.OK Γ₀)
    (ρ : Lab) (φ : WFF σ (S.ctxAt Γ₀ ρ) 0) : WFF σ (S'.ctxAt Γ₀ (dmap τ k i k' g ρ)) 0 :=
  if h : (k :: τ) <:+ ρ then WFF.shift ((ds.ctx hS ρ).2 h) (Tree.ctxAt_slots h0 hS ρ) φ
  else WFF.mono ((ds.ctx hS ρ).1 h) φ

/-- A formula at a node, shifted into its image. -/
noncomputable def lf (ds : DSetup Γ₀ τ k i k' g S S') (h0 : Γ₀.SlotsFrom 0) (hS : S.OK Γ₀)
    (p : LF σ Γ₀ S) : LF σ Γ₀ S' :=
  ⟨dmap τ k i k' g p.1, ds.F h0 hS p.1 p.2⟩

variable (ds : DSetup Γ₀ τ k i k' g S S') (h0 : Γ₀.SlotsFrom 0) (hS : S.OK Γ₀)

theorem lf_mk (ρ : Lab) (φ : WFF σ (S.ctxAt Γ₀ ρ) 0) :
    ds.lf h0 hS ⟨ρ, φ⟩ = ⟨dmap τ k i k' g ρ, ds.F h0 hS ρ φ⟩ := rfl

theorem mem_lf {L : Seq σ Γ₀ S} {ρ : Lab} {φ : WFF σ (S.ctxAt Γ₀ ρ) 0} (h : ⟨ρ, φ⟩ ∈ L) :
    (⟨dmap τ k i k' g ρ, ds.F h0 hS ρ φ⟩ : LF σ Γ₀ S') ∈ L.map (ds.lf h0 hS) :=
  List.mem_map_of_mem (f := ds.lf h0 hS) h

theorem F_off {ρ : Lab} (hu : ¬ (k :: τ) <:+ ρ) (φ : WFF σ (S.ctxAt Γ₀ ρ) 0) :
    ds.F h0 hS ρ φ = WFF.mono ((ds.ctx hS ρ).1 hu) φ := dif_neg hu

theorem F_under {ρ : Lab} (hu : (k :: τ) <:+ ρ) (φ : WFF σ (S.ctxAt Γ₀ ρ) 0) :
    ds.F h0 hS ρ φ = WFF.shift ((ds.ctx hS ρ).2 hu) (Tree.ctxAt_slots h0 hS ρ) φ :=
  dif_pos hu

theorem F_top (ρ : Lab) : ds.F h0 hS ρ (.top : WFF σ _ 0) = .top := by
  unfold F; split <;> rfl

theorem F_bot (ρ : Lab) : ds.F h0 hS ρ (.bot : WFF σ _ 0) = .bot := by
  unfold F; split <;> rfl

theorem F_and (ρ : Lab) (φ ψ : WFF σ (S.ctxAt Γ₀ ρ) 0) :
    ds.F h0 hS ρ (φ.and ψ) = (ds.F h0 hS ρ φ).and (ds.F h0 hS ρ ψ) := by
  unfold F; split <;> rfl

theorem F_or (ρ : Lab) (φ ψ : WFF σ (S.ctxAt Γ₀ ρ) 0) :
    ds.F h0 hS ρ (φ.or ψ) = (ds.F h0 hS ρ φ).or (ds.F h0 hS ρ ψ) := by
  unfold F; split <;> rfl

theorem F_imp (ρ : Lab) (φ ψ : WFF σ (S.ctxAt Γ₀ ρ) 0) :
    ds.F h0 hS ρ (φ.imp ψ) = (ds.F h0 hS ρ φ).imp (ds.F h0 hS ρ ψ) := by
  unfold F; split <;> rfl

theorem F_atom (ρ : Lab) {P : WFF σ (S.ctxAt Γ₀ ρ) 0} (hP : P.IsAtom) :
    (ds.F h0 hS ρ P).IsAtom := by
  unfold F
  split
  · exact hP.shift
  · exact isAtom_mono hP

/-- ⭐**Growing both trees**: the images of a weakened side are the weakened images, where the
    label map agrees on its nodes. -/
theorem lf_mono_sub {g₂ : Lab → ℕ → ℕ} {S₂ S₂' : Tree} (ds₂ : DSetup Γ₀ τ k i k' g₂ S₂ S₂')
    (hS₂ : S₂.OK Γ₀) (hk : ∀ ρ, (S.ctxAt Γ₀ ρ).Le (S₂.ctxAt Γ₀ ρ))
    (hk' : ∀ ρ, (S'.ctxAt Γ₀ ρ).Le (S₂'.ctxAt Γ₀ ρ)) {L : Seq σ Γ₀ S} {L' : Seq σ Γ₀ S'}
    (hL : L.map (ds.lf h0 hS) ⊆ L')
    (hl : ∀ p ∈ L, dmap τ k i k' g₂ p.1 = dmap τ k i k' g p.1) :
    (Seq.mono hk L).map (ds₂.lf h0 hS₂) ⊆ Seq.mono hk' L' := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have hm := hL (List.mem_map_of_mem (f := ds.lf h0 hS) hp)
  have := List.mem_map_of_mem (f := fun p : LF σ Γ₀ S' =>
    (⟨p.1, WFF.mono (hk' p.1) p.2⟩ : LF σ Γ₀ S₂')) hm
  refine (congrArg (· ∈ Seq.mono hk' L') ?_).mpr this
  obtain ⟨ρ, φ⟩ := p
  change (⟨dmap τ k i k' g₂ ρ, ds₂.F h0 hS₂ ρ (WFF.mono (hk ρ) φ)⟩ : LF σ Γ₀ S₂') =
    ⟨dmap τ k i k' g ρ, WFF.mono (hk' _) (ds.F h0 hS ρ φ)⟩
  by_cases hu : (k :: τ) <:+ ρ
  · rw [ds₂.F_under h0 hS₂ hu, ds.F_under h0 hS hu]
    exact LF.sh_eq (hl _ hp) rfl _ _ _ _ _ _ φ
  · rw [ds₂.F_off h0 hS₂ hu, ds.F_off h0 hS hu]
    exact LF.mono_mono_eq φ (hl _ hp) _ _ _ _

end DSetup

/-! ## Paths, moved -/

namespace DSetup

variable {σ : Signature} {Γ₀ : Ctx} {τ : Lab} {k i k' : ℕ} {g : Lab → ℕ → ℕ} {S S' : Tree}

/-- A vacant child is not `i :: τ`, which has an edge. -/
theorem setIdx_ok (ds : DSetup Γ₀ τ k i k' g S S') {Δ Θ : Seq σ Γ₀ S} {σ' : Lab} {j : ℕ}
    (hv : Vacant S (j :: σ') Δ Θ) : ¬ (σ' = τ ∧ i = j) := fun ⟨h₁, h₂⟩ => by
  subst h₁ h₂
  exact ds.hi (hv.edge _ (List.suffix_refl _))

theorem i_off (ds : DSetup Γ₀ τ k i k' g S S') : ¬ (k :: τ) <:+ (i :: τ) := fun h => by
  rcases List.suffix_cons_iff.mp h with h | h
  · exact ds.hik (List.cons.inj h).1.symm
  · exact absurd h.length_le (by simp)

/-- The edge into `i :: τ`'s image. -/
theorem edge_i (ds : DSetup Γ₀ τ k i k' g S S') :
    ∃ e', S'.edge (g τ i :: dmap τ k i k' g τ) = some e' := by
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp ds.hi
  obtain ⟨e', he', -⟩ := ds.edge_off _ e he ds.i_off
  rw [dmap_cons (fun h => ds.hik (List.cons.inj h).1)] at he'
  exact ⟨e', he'⟩

/-- The path from `τ`'s image to `c`'s, through `i :: τ`'s. -/
theorem below_c (ds : DSetup Γ₀ τ k i k' g S S') :
    S'.Below (dmap τ k i k' g τ) (dmap τ k i k' g (k :: τ)) 1 := by
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp ds.hc
  obtain ⟨e', he'⟩ := ds.edge_i
  have hc' := ds.edge_c e he
  rw [dmap_c] at hc' ⊢
  exact .step (.child he') hc'

/-- A path from `τ`'s image prolonged by the step into `c`'s. -/
theorem below_c_of (ds : DSetup Γ₀ τ k i k' g S S') {τ' : Lab} {n : ℕ}
    (hb : S'.Below τ' (dmap τ k i k' g τ) n) :
    S'.Below τ' (dmap τ k i k' g (k :: τ)) (n + 2) := by
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp ds.hc
  obtain ⟨e', he'⟩ := ds.edge_i
  have hc' := ds.edge_c e he
  rw [dmap_c] at hc' ⊢
  exact .step (.step hb he') hc'

/-- ⭐**Paths off `c`'s subtree go to paths of the same depth.** -/
theorem below_off (ds : DSetup Γ₀ τ k i k' g S S') : ∀ {τ' ν : Lab} {n : ℕ},
    S.Below τ' ν n → ¬ (k :: τ) <:+ ν →
    S'.Below (dmap τ k i k' g τ') (dmap τ k i k' g ν) n
  | _, _, _, .child (k := j) (τ := ρ) he, hu => by
      have hne : j :: ρ ≠ k :: τ := fun h => hu (h ▸ List.suffix_refl _)
      obtain ⟨e', he', -⟩ := ds.edge_off _ _ he hu
      rw [dmap_cons hne] at he' ⊢
      exact .child he'
  | _, _, _, .step (k := j) (ρ := ρ) hb he, hu => by
      have hne : j :: ρ ≠ k :: τ := fun h => hu (h ▸ List.suffix_refl _)
      have hρ : ¬ (k :: τ) <:+ ρ := fun h => hu (h.trans (List.suffix_cons j ρ))
      obtain ⟨e', he', -⟩ := ds.edge_off _ _ he hu
      rw [dmap_cons hne] at he' ⊢
      exact .step (ds.below_off hb hρ) he'

/-- ⭐**Paths into `c`'s subtree from outside it go one edge deeper**, through `i :: τ`; the
    bottom's depth below `c` is at most the path's. -/
theorem below_thru (ds : DSetup Γ₀ τ k i k' g S S') : ∀ {τ' ν : Lab} {n : ℕ},
    S.Below τ' ν n → ¬ (k :: τ) <:+ τ' → (k :: τ) <:+ ν →
    S'.Below (dmap τ k i k' g τ') (dmap τ k i k' g ν) (n + 1) ∧ cdepth τ ν ≤ n
  | _, _, _, .child (k := j) (τ := ρ) _, hu, hu' => by
      rcases List.suffix_cons_iff.mp hu' with h | h
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨ds.below_c, by rw [cdepth_c]⟩
      · exact absurd h hu
  | _, _, _, .step (k := j) (ρ := ρ) hb he, hu, hu' => by
      rcases List.suffix_cons_iff.mp hu' with h | h
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨ds.below_c_of (ds.below_off hb (Tree.not_suffix_cons _ _)), by rw [cdepth_c]; omega⟩
      · obtain ⟨ih, hd⟩ := ds.below_thru hb hu h
        have he' := ds.edge_under j ρ _ he h
        rw [dmap_cons (ne_c_of_under h j)] at he' ⊢
        exact ⟨.step ih he', by rw [cdepth_cons h j]; omega⟩

/-- ⭐**Paths inside `c`'s subtree go to paths of the same depth**; the depths below `c` add
    up. -/
theorem below_in (ds : DSetup Γ₀ τ k i k' g S S') : ∀ {τ' ν : Lab} {n : ℕ},
    S.Below τ' ν n → (k :: τ) <:+ τ' →
    S'.Below (dmap τ k i k' g τ') (dmap τ k i k' g ν) n ∧ cdepth τ ν = cdepth τ τ' + n + 1
  | _, _, _, .child (k := j) (τ := ρ) he, hu => by
      have he' := ds.edge_under j ρ _ he hu
      rw [dmap_cons (ne_c_of_under hu j)] at he' ⊢
      exact ⟨.child he', cdepth_cons hu j⟩
  | _, _, _, .step (k := j) (ρ := ρ) hb he, hu => by
      have hρ : (k :: τ) <:+ ρ := hu.trans hb.suffix
      obtain ⟨ih, hd⟩ := ds.below_in hb hu
      have he' := ds.edge_under j ρ _ he hρ
      rw [dmap_cons (ne_c_of_under hρ j)] at he' ⊢
      refine ⟨.step ih he', ?_⟩
      have := cdepth_cons hρ j
      omega

/-- An edge off `c`'s subtree that the kept `◇_y` view fits goes to one it fits. -/
theorem fits_off (ds : DSetup Γ₀ τ k i k' g S S') (hS : S.OK Γ₀) {ν : Lab} {e : EdgeKind}
    {y : VarSymb} (he : S.edge ν = some e) (hu : ¬ (k :: τ) <:+ ν)
    (hf : (EdgeKind.dia y).Fits (S.ctxAt Γ₀ ν) e) :
    ∃ e', S'.edge (dmap τ k i k' g ν) = some e' ∧
      (EdgeKind.dia y).Fits (S'.ctxAt Γ₀ (dmap τ k i k' g ν)) e' := by
  obtain ⟨e', he', hc⟩ := ds.edge_off _ e he hu
  refine ⟨e', he', ?_⟩
  rcases hf with hf | ⟨x', hx', ho⟩
  · cases e with
    | box => exact hf.elim
    | dia z =>
        change y = z at hf
        subst hf
        exact hc
  · cases hx'
    exact .inr ⟨_, rfl, ho.mono ((ds.ctx hS ν).1 hu)⟩

/-- An edge on `c`'s subtree that the kept `◇_y` view fits goes to one the shifted witness's
    view fits. -/
theorem fits_under (ds : DSetup Γ₀ τ k i k' g S S') (hS : S.OK Γ₀) {ν : Lab} {e : EdgeKind}
    {y : VarSymb} (he : S.edge ν = some e) (hu : (k :: τ) <:+ ν)
    (hf : (EdgeKind.dia y).Fits (S.ctxAt Γ₀ ν) e) :
    ∃ e', S'.edge (dmap τ k i k' g ν) = some e' ∧
      (EdgeKind.dia (y.shiftW (cdepth τ ν))).Fits (S'.ctxAt Γ₀ (dmap τ k i k' g ν)) e' := by
  have C := (ds.ctx hS ν).2 hu
  have hop : ∀ {z : VarSymb}, (S.ctxAt Γ₀ ν).Opened .arrow z →
      (S'.ctxAt Γ₀ (dmap τ k i k' g ν)).Opened .arrow (z.shiftW (cdepth τ ν)) :=
    fun ho => C.opened ho
  obtain ⟨j, ρ, rfl⟩ : ∃ j ρ, ν = j :: ρ := by
    cases ν with
    | nil => exact absurd hu.length_le (by simp)
    | cons j ρ => exact ⟨j, ρ, rfl⟩
  rcases List.suffix_cons_iff.mp hu with h | h
  · obtain ⟨rfl, rfl⟩ := List.cons.inj h
    refine ⟨_, ds.edge_c e he, ?_⟩
    rcases hf with hf | ⟨x', hx', ho⟩
    · cases e with
      | box => exact hf.elim
      | dia z =>
          change y = z at hf
          subst hf
          refine .inl ?_
          rw [cdepth_c]
          rfl
    · cases hx'
      exact .inr ⟨_, rfl, hop ho⟩
  · refine ⟨_, ds.edge_under j ρ e he h, ?_⟩
    rcases hf with hf | ⟨x', hx', ho⟩
    · cases e with
      | box => exact hf.elim
      | dia z =>
          change y = z at hf
          subst hf
          refine .inl ?_
          rw [cdepth_cons h j]
          rfl
    · cases hx'
      exact .inr ⟨_, rfl, hop ho⟩

end DSetup

/-! ## The deepening across a derivation -/

open DSetup in
/-- ⭐**Moving a fresh child one level down across a derivation** (4e, docs §12.60): a
    derivation over the source tree gives one over the target tree, of every formula's image.
    Paths through `c` grow by an edge (one shift more, `WFF.shift_shiftIter`); paths inside its
    subtree keep their length (the shift moves inside, `WFF.shiftIter_shift`). -/
-- 4e, temporary: T off (`hT`); T + 4 along paths, with `TL`, is 4e's step 3.
theorem deepen {σ : Signature} {Γ₀ : Ctx} (hT : ModalSys.T = false) (h0 : Γ₀.SlotsFrom 0)
    {n : ℕ} {D : Tree} {Δ Θ : Seq σ Γ₀ D} (p : GKN σ Γ₀ n D Δ Θ) :
    ∀ (hS : D.OK Γ₀) {τ : Lab} {k a k' : ℕ} {g : Lab → ℕ → ℕ} {S' : Tree}
      (ds : DSetup Γ₀ τ k a k' g D S') (Δ' Θ' : Seq σ Γ₀ S'),
      Δ.map (ds.lf h0 hS) ⊆ Δ' → Θ.map (ds.lf h0 hS) ⊆ Θ' → ∃ m, GKN σ Γ₀ m S' Δ' Θ' := by
  induction p with
  | ax ρ P hP h₁ h₂ =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      exact ⟨0, .ax _ _ (ds.F_atom h0 hS ρ hP) (hΔ (ds.mem_lf h0 hS h₁))
        (hΘ (ds.mem_lf h0 hS h₂))⟩
  | botL ρ h =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have := hΔ (ds.mem_lf h0 hS h)
      rw [ds.F_bot] at this
      exact ⟨0, .botL _ this⟩
  | topR ρ h =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have := hΘ (ds.mem_lf h0 hS h)
      rw [ds.F_top] at this
      exact ⟨0, .topR _ this⟩
  | @andL n D Δ Θ ρ φ ψ h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hm := hΔ (ds.mem_lf h0 hS h)
      rw [ds.F_and] at hm
      obtain ⟨m, d⟩ := ih hS ds (⟨_, ds.F h0 hS ρ φ⟩ :: ⟨_, ds.F h0 hS ρ ψ⟩ :: Δ') Θ'
        (List.cons_subset_cons _ (List.cons_subset_cons _ hΔ)) hΘ
      exact ⟨m + 1, .andL _ hm d⟩
  | @andR n D Δ Θ ρ φ ψ h _ _ ih₁ ih₂ =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hm := hΘ (ds.mem_lf h0 hS h)
      rw [ds.F_and] at hm
      obtain ⟨m₁, d₁⟩ := ih₁ hS ds Δ' (⟨_, ds.F h0 hS ρ φ⟩ :: Θ') hΔ
        (List.cons_subset_cons _ hΘ)
      obtain ⟨m₂, d₂⟩ := ih₂ hS ds Δ' (⟨_, ds.F h0 hS ρ ψ⟩ :: Θ') hΔ
        (List.cons_subset_cons _ hΘ)
      exact ⟨max m₁ m₂ + 1, .andR _ hm (d₁.mono_height (le_max_left _ _))
        (d₂.mono_height (le_max_right _ _))⟩
  | @orL n D Δ Θ ρ φ ψ h _ _ ih₁ ih₂ =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hm := hΔ (ds.mem_lf h0 hS h)
      rw [ds.F_or] at hm
      obtain ⟨m₁, d₁⟩ := ih₁ hS ds (⟨_, ds.F h0 hS ρ φ⟩ :: Δ') Θ'
        (List.cons_subset_cons _ hΔ) hΘ
      obtain ⟨m₂, d₂⟩ := ih₂ hS ds (⟨_, ds.F h0 hS ρ ψ⟩ :: Δ') Θ'
        (List.cons_subset_cons _ hΔ) hΘ
      exact ⟨max m₁ m₂ + 1, .orL _ hm (d₁.mono_height (le_max_left _ _))
        (d₂.mono_height (le_max_right _ _))⟩
  | @orR n D Δ Θ ρ φ ψ h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hm := hΘ (ds.mem_lf h0 hS h)
      rw [ds.F_or] at hm
      obtain ⟨m, d⟩ := ih hS ds Δ' (⟨_, ds.F h0 hS ρ φ⟩ :: ⟨_, ds.F h0 hS ρ ψ⟩ :: Θ')
        hΔ (List.cons_subset_cons _ (List.cons_subset_cons _ hΘ))
      exact ⟨m + 1, .orR _ hm d⟩
  | @impL n D Δ Θ ρ φ ψ h _ _ ih₁ ih₂ =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hm := hΔ (ds.mem_lf h0 hS h)
      rw [ds.F_imp] at hm
      obtain ⟨m₁, d₁⟩ := ih₁ hS ds Δ' (⟨_, ds.F h0 hS ρ φ⟩ :: Θ') hΔ
        (List.cons_subset_cons _ hΘ)
      obtain ⟨m₂, d₂⟩ := ih₂ hS ds (⟨_, ds.F h0 hS ρ ψ⟩ :: Δ') Θ'
        (List.cons_subset_cons _ hΔ) hΘ
      exact ⟨max m₁ m₂ + 1, .impL _ hm (d₁.mono_height (le_max_left _ _))
        (d₂.mono_height (le_max_right _ _))⟩
  | @impR n D Δ Θ ρ φ ψ h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hm := hΘ (ds.mem_lf h0 hS h)
      rw [ds.F_imp] at hm
      obtain ⟨m, d⟩ := ih hS ds (⟨_, ds.F h0 hS ρ φ⟩ :: Δ') (⟨_, ds.F h0 hS ρ ψ⟩ :: Θ')
        (List.cons_subset_cons _ hΔ) (List.cons_subset_cons _ hΘ)
      exact ⟨m + 1, .impR _ hm d⟩
  | @allL n D Δ Θ ν hs T φ _ t h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hs' := Tree.ctxAt_slots h0 ds.ok (dmap τ k a k' g ν)
      have hm := hΔ (ds.mem_lf h0 hS h)
      by_cases hu : (k :: τ) <:+ ν
      · have C := (ds.ctx hS ν).2 hu
        haveI : (D.ctxAt Γ₀ ν).NoSlots := ⟨hs⟩
        haveI : (S'.ctxAt Γ₀ (dmap τ k a k' g ν)).NoSlots := ⟨hs'⟩
        rw [ds.F_under h0 hS hu] at hm
        have e₁ := congrArg (Sigma.mk (β := fun ρ => WFF σ (S'.ctxAt Γ₀ ρ) 0) (dmap τ k a k' g ν))
          (WFF.shift_instantiate C t φ)
        rw [← ds.F_under h0 hS hu, ← ds.lf_mk] at e₁
        obtain ⟨m, d⟩ := ih hS ds _ Θ' (cons_sub e₁ hΔ) hΘ
        exact ⟨m + 1, .allL _ Ctx.NoSlots.slots T _ hm d⟩
      · have L := (ds.ctx hS ν).1 hu
        rw [ds.F_off h0 hS hu] at hm
        have e₁ : ds.lf h0 hS ⟨ν, WFF.instantiate hs t φ⟩ = ⟨dmap τ k a k' g ν,
            WFF.instantiate hs' (Term.mono L t) (WFF.mono (L.insert (.bnd 0) T) φ)⟩ := by
          rw [ds.lf_mk, ds.F_off h0 hS hu]
          exact congrArg (Sigma.mk _) (WFF.mono_instantiate L hs hs' t _)
        obtain ⟨m, d⟩ := ih hS ds _ Θ' (cons_sub e₁ hΔ) hΘ
        exact ⟨m + 1, .allL _ hs' T _ hm d⟩
  | @exR n D Δ Θ ν hs T φ _ t h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hs' := Tree.ctxAt_slots h0 ds.ok (dmap τ k a k' g ν)
      have hm := hΘ (ds.mem_lf h0 hS h)
      by_cases hu : (k :: τ) <:+ ν
      · have C := (ds.ctx hS ν).2 hu
        haveI : (D.ctxAt Γ₀ ν).NoSlots := ⟨hs⟩
        haveI : (S'.ctxAt Γ₀ (dmap τ k a k' g ν)).NoSlots := ⟨hs'⟩
        rw [ds.F_under h0 hS hu] at hm
        have e₁ := congrArg (Sigma.mk (β := fun ρ => WFF σ (S'.ctxAt Γ₀ ρ) 0) (dmap τ k a k' g ν))
          (WFF.shift_instantiate C t φ)
        rw [← ds.F_under h0 hS hu, ← ds.lf_mk] at e₁
        obtain ⟨m, d⟩ := ih hS ds Δ' _ hΔ (cons_sub e₁ hΘ)
        exact ⟨m + 1, .exR _ Ctx.NoSlots.slots T _ hm d⟩
      · have L := (ds.ctx hS ν).1 hu
        rw [ds.F_off h0 hS hu] at hm
        have e₁ : ds.lf h0 hS ⟨ν, WFF.instantiate hs t φ⟩ = ⟨dmap τ k a k' g ν,
            WFF.instantiate hs' (Term.mono L t) (WFF.mono (L.insert (.bnd 0) T) φ)⟩ := by
          rw [ds.lf_mk, ds.F_off h0 hS hu]
          exact congrArg (Sigma.mk _) (WFF.mono_instantiate L hs hs' t _)
        obtain ⟨m, d⟩ := ih hS ds Δ' _ hΔ (cons_sub e₁ hΘ)
        exact ⟨m + 1, .exR _ hs' T _ hm d⟩
  | @ref n D Δ Θ ν t _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      by_cases hu : (k :: τ) <:+ ν
      · have C := (ds.ctx hS ν).2 hu
        have e₁ : ds.lf h0 hS ⟨ν, .eq t t⟩ =
            ⟨dmap τ k a k' g ν, .eq (Term.shift C t) (Term.shift C t)⟩ := by
          rw [ds.lf_mk, ds.F_under h0 hS hu]
          rfl
        obtain ⟨m, d⟩ := ih hS ds _ Θ' (cons_sub e₁ hΔ) hΘ
        exact ⟨m + 1, .ref _ _ d⟩
      · have L := (ds.ctx hS ν).1 hu
        have e₁ : ds.lf h0 hS ⟨ν, .eq t t⟩ =
            ⟨dmap τ k a k' g ν, .eq (Term.mono L t) (Term.mono L t)⟩ := by
          rw [ds.lf_mk, ds.F_off h0 hS hu]
          rfl
        obtain ⟨m, d⟩ := ih hS ds _ Θ' (cons_sub e₁ hΔ) hΘ
        exact ⟨m + 1, .ref _ _ d⟩
  | @repl n D Δ Θ ν hs P hP t s h₁ h₂ _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hs' := Tree.ctxAt_slots h0 ds.ok (dmap τ k a k' g ν)
      have hm₁ := hΔ (ds.mem_lf h0 hS h₁)
      have hm₂ := hΔ (ds.mem_lf h0 hS h₂)
      by_cases hu : (k :: τ) <:+ ν
      · have C := (ds.ctx hS ν).2 hu
        haveI : (D.ctxAt Γ₀ ν).NoSlots := ⟨hs⟩
        haveI : (S'.ctxAt Γ₀ (dmap τ k a k' g ν)).NoSlots := ⟨hs'⟩
        rw [ds.F_under h0 hS hu] at hm₁ hm₂
        rw [WFF.shift_instantiate C t P] at hm₂
        have e₁ := congrArg (Sigma.mk (β := fun ρ => WFF σ (S'.ctxAt Γ₀ ρ) 0) (dmap τ k a k' g ν))
          (WFF.shift_instantiate C s P)
        rw [← ds.F_under h0 hS hu, ← ds.lf_mk] at e₁
        obtain ⟨m, d⟩ := ih hS ds _ Θ' (cons_sub e₁ hΔ) hΘ
        exact ⟨m + 1, .repl _ Ctx.NoSlots.slots hP.shift (Term.shift C t)
          (Term.shift C s) hm₁ hm₂ d⟩
      · have L := (ds.ctx hS ν).1 hu
        rw [ds.F_off h0 hS hu] at hm₁ hm₂
        rw [WFF.mono_instantiate L hs hs' t _] at hm₂
        have e₁ : ds.lf h0 hS ⟨ν, WFF.instantiate hs s P⟩ = ⟨dmap τ k a k' g ν,
            WFF.instantiate hs' (Term.mono L s) (WFF.mono (L.insert (.bnd 0) .Var) P)⟩ := by
          rw [ds.lf_mk, ds.F_off h0 hS hu]
          exact congrArg (Sigma.mk _) (WFF.mono_instantiate L hs hs' s _)
        obtain ⟨m, d⟩ := ih hS ds _ Θ' (cons_sub e₁ hΔ) hΘ
        exact ⟨m + 1, .repl _ hs' (isAtom_mono (h := L.insert (.bnd 0) .Var) hP) (Term.mono L t)
          (Term.mono L s) hm₁ hm₂ d⟩
  | @allR n D Δ Θ ν hs u T hu φ hle h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hs' := Tree.ctxAt_slots h0 ds.ok (dmap τ k a k' g ν)
      have hu' := ds.fresh hu
      have ds₂ := ds.addBirth hu ν T
      have hS₂ := hS.addBirth hu ν T
      have hk := Tree.ctxAt_addBirth hu ν T
      have hk' := Tree.ctxAt_addBirth hu' (dmap τ k a k' g ν) T
      have hle' := Tree.insert_le_addBirth hu' (dmap τ k a k' g ν) T
      have hm := hΘ (ds.mem_lf h0 hS h)
      have hsub : ∀ {L : Seq σ Γ₀ D} {L' : Seq σ Γ₀ S'}, L.map (ds.lf h0 hS) ⊆ L' →
          (Seq.mono hk L).map (ds₂.lf h0 hS₂) ⊆ Seq.mono hk' L' :=
        fun hL => ds.lf_mono_sub h0 hS ds₂ hS₂ hk hk' hL fun _ _ => rfl
      by_cases hu₀ : (k :: τ) <:+ ν
      · have C := (ds.ctx hS ν).2 hu₀
        haveI : (D.ctxAt Γ₀ ν).NoSlots := ⟨hs⟩
        haveI : (S'.ctxAt Γ₀ (dmap τ k a k' g ν)).NoSlots := ⟨hs'⟩
        rw [ds.F_under h0 hS hu₀] at hm
        have hm' : (⟨dmap τ k a k' g ν, .all T (WFF.bindFree u (hu'.at _) Ctx.NoSlots.slots T
            (WFF.shift (C.insert (hu.at ν) T) (hs.insertFree u T) φ))⟩ : LF σ Γ₀ S') ∈ Θ' := by
          rw [← WFF.shift_bindFree C (hu.at ν) (hu'.at _) T φ]
          exact hm
        have e₁ : ds₂.lf h0 hS₂ ⟨ν, WFF.mono hle φ⟩ = ⟨dmap τ k a k' g ν, WFF.mono hle'
            (WFF.shift (C.insert (hu.at ν) T) (hs.insertFree u T) φ)⟩ := by
          rw [ds₂.lf_mk, ds₂.F_under h0 hS₂ hu₀]
          exact LF.sh_eq rfl rfl _ _ _ _ _ _ φ
        obtain ⟨m, d⟩ := ih hS₂ ds₂ _ _ (hsub hΔ) (cons_sub e₁ (hsub hΘ))
        exact ⟨m + 1, .allR _ hs' u T hu' hle' hm' d⟩
      · have L := (ds.ctx hS ν).1 hu₀
        rw [ds.F_off h0 hS hu₀] at hm
        have hm' : (⟨dmap τ k a k' g ν, .all T (WFF.bindFree u (hu'.at _) hs' T
            (WFF.mono (L.insert (.free u) T) φ))⟩ : LF σ Γ₀ S') ∈ Θ' := by
          rw [← WFF.mono_bindFree L (hu.at ν) (hu'.at _) hs hs' T φ]
          exact hm
        have e₁ : ds₂.lf h0 hS₂ ⟨ν, WFF.mono hle φ⟩ = ⟨dmap τ k a k' g ν, WFF.mono hle'
            (WFF.mono (L.insert (.free u) T) φ)⟩ := by
          rw [ds₂.lf_mk, ds₂.F_off h0 hS₂ hu₀]
          exact LF.mono_mono_eq φ rfl _ _ _ _
        obtain ⟨m, d⟩ := ih hS₂ ds₂ _ _ (hsub hΔ) (cons_sub e₁ (hsub hΘ))
        exact ⟨m + 1, .allR _ hs' u T hu' hle' hm' d⟩
  | @exL n D Δ Θ ν hs u T hu φ hle h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hs' := Tree.ctxAt_slots h0 ds.ok (dmap τ k a k' g ν)
      have hu' := ds.fresh hu
      have ds₂ := ds.addBirth hu ν T
      have hS₂ := hS.addBirth hu ν T
      have hk := Tree.ctxAt_addBirth hu ν T
      have hk' := Tree.ctxAt_addBirth hu' (dmap τ k a k' g ν) T
      have hle' := Tree.insert_le_addBirth hu' (dmap τ k a k' g ν) T
      have hm := hΔ (ds.mem_lf h0 hS h)
      have hsub : ∀ {L : Seq σ Γ₀ D} {L' : Seq σ Γ₀ S'}, L.map (ds.lf h0 hS) ⊆ L' →
          (Seq.mono hk L).map (ds₂.lf h0 hS₂) ⊆ Seq.mono hk' L' :=
        fun hL => ds.lf_mono_sub h0 hS ds₂ hS₂ hk hk' hL fun _ _ => rfl
      by_cases hu₀ : (k :: τ) <:+ ν
      · have C := (ds.ctx hS ν).2 hu₀
        haveI : (D.ctxAt Γ₀ ν).NoSlots := ⟨hs⟩
        haveI : (S'.ctxAt Γ₀ (dmap τ k a k' g ν)).NoSlots := ⟨hs'⟩
        rw [ds.F_under h0 hS hu₀] at hm
        have hm' : (⟨dmap τ k a k' g ν, .ex T (WFF.bindFree u (hu'.at _) Ctx.NoSlots.slots T
            (WFF.shift (C.insert (hu.at ν) T) (hs.insertFree u T) φ))⟩ : LF σ Γ₀ S') ∈ Δ' := by
          rw [← WFF.shift_bindFree C (hu.at ν) (hu'.at _) T φ]
          exact hm
        have e₁ : ds₂.lf h0 hS₂ ⟨ν, WFF.mono hle φ⟩ = ⟨dmap τ k a k' g ν, WFF.mono hle'
            (WFF.shift (C.insert (hu.at ν) T) (hs.insertFree u T) φ)⟩ := by
          rw [ds₂.lf_mk, ds₂.F_under h0 hS₂ hu₀]
          exact LF.sh_eq rfl rfl _ _ _ _ _ _ φ
        obtain ⟨m, d⟩ := ih hS₂ ds₂ _ _ (cons_sub e₁ (hsub hΔ)) (hsub hΘ)
        exact ⟨m + 1, .exL _ hs' u T hu' hle' hm' d⟩
      · have L := (ds.ctx hS ν).1 hu₀
        rw [ds.F_off h0 hS hu₀] at hm
        have hm' : (⟨dmap τ k a k' g ν, .ex T (WFF.bindFree u (hu'.at _) hs' T
            (WFF.mono (L.insert (.free u) T) φ))⟩ : LF σ Γ₀ S') ∈ Δ' := by
          rw [← WFF.mono_bindFree L (hu.at ν) (hu'.at _) hs hs' T φ]
          exact hm
        have e₁ : ds₂.lf h0 hS₂ ⟨ν, WFF.mono hle φ⟩ = ⟨dmap τ k a k' g ν, WFF.mono hle'
            (WFF.mono (L.insert (.free u) T) φ)⟩ := by
          rw [ds₂.lf_mk, ds₂.F_off h0 hS₂ hu₀]
          exact LF.mono_mono_eq φ rfl _ _ _ _
        obtain ⟨m, d⟩ := ih hS₂ ds₂ _ _ (cons_sub e₁ (hsub hΔ)) (hsub hΘ)
        exact ⟨m + 1, .exL _ hs' u T hu' hle' hm' d⟩
  | @exist n D Δ Θ ν hr hs T K u hu _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      cases K with
      | real hT' => exact absurd hT' (by rw [hT]; decide)
      | nec hT' => exact absurd hT' (by rw [hT]; decide)
      | poss hDS =>
      have hs' := Tree.ctxAt_slots h0 ds.ok (dmap τ k a k' g ν)
      have hu' := ds.fresh hu
      have e₁ : ds.lf h0 hS ⟨ν, .ex _ (WFF.bindFree u (hu.at ν) hs _
          ((ExistKind.poss hDS).hyp u (hu.at ν)))⟩ =
          ⟨dmap τ k a k' g ν, .ex _ (WFF.bindFree u (hu'.at _) hs' _
            ((ExistKind.poss (σ := σ) (Γ := S'.ctxAt Γ₀ (dmap τ k a k' g ν)) hDS).hyp u
              (hu'.at _)))⟩ := by
        by_cases hu₀ : (k :: τ) <:+ ν
        · have C := (ds.ctx hS ν).2 hu₀
          haveI : (D.ctxAt Γ₀ ν).NoSlots := ⟨hs⟩
          haveI : (S'.ctxAt Γ₀ (dmap τ k a k' g ν)).NoSlots := ⟨hs'⟩
          have e : (ExistKind.poss (σ := σ) (Γ := S'.ctxAt Γ₀ (dmap τ k a k' g ν)) hDS).hyp u
              (hu'.at _) = WFF.shift (C.insert (hu.at ν) _) (hs.insertFree u _)
                ((ExistKind.poss hDS).hyp u (hu.at ν)) := rfl
          rw [ds.lf_mk, ds.F_under h0 hS hu₀, e]
          exact congrArg (fun φ => (⟨dmap τ k a k' g ν, WFF.ex _ φ⟩ : LF σ Γ₀ S'))
            (WFF.shift_bindFree C (hu.at ν) (hu'.at _) _ _)
        · have L := (ds.ctx hS ν).1 hu₀
          rw [ds.lf_mk, ds.F_off h0 hS hu₀]
          exact congrArg (fun φ => (⟨dmap τ k a k' g ν, WFF.ex _ φ⟩ : LF σ Γ₀ S'))
            (WFF.mono_bindFree L (hu.at ν) (hu'.at _) hs hs' _ _)
      obtain ⟨m, d⟩ := ih hS ds _ _ (cons_sub e₁ hΔ) hΘ
      exact ⟨m + 1, .exist _ (ds.reach hr) hs' (.poss hDS) u hu' d⟩
  | @boxR n D Δ Θ ν i φ hv hle h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      obtain ⟨i', hv'⟩ := exists_vacant (dmap τ k a k' g ν) S' Δ' Θ'
      have hnone := hv.edge _ (List.suffix_refl _)
      have hnone' := hv'.edge _ (List.suffix_refl _)
      have hne : i :: ν ≠ k :: τ := fun e => ds.hc (e ▸ hnone)
      have ds₂ := ds.addEdge hv hv' .box hne
      have eI : edgeImg τ k ν .box = .box := by unfold edgeImg; split <;> rfl
      rw [eI] at ds₂
      have hS₂ := hS.addEdge hnone .box
      have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hnone EdgeKind.box
      have hk' := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hnone' EdgeKind.box
      have hle' := Tree.boxIn_le_addEdge (Γ₀ := Γ₀) hnone' hv'.birthsAt hv'.opensAt
      have hsub : ∀ {L : Seq σ Γ₀ D} {L' : Seq σ Γ₀ S'}, (∀ p ∈ L, ¬ (i :: ν) <:+ p.1) →
          L.map (ds.lf h0 hS) ⊆ L' →
          (Seq.mono hk L).map (ds₂.lf h0 hS₂) ⊆ Seq.mono hk' L' :=
        fun hL hL' => ds.lf_mono_sub h0 hS ds₂ hS₂ hk hk' hL'
          fun p hp => dmap_setIdx_off g (ds.setIdx_ok hv) p.1 (hL p hp)
      have hm := hΘ (ds.mem_lf h0 hS h)
      by_cases hu : (k :: τ) <:+ ν
      · have C := (ds.ctx hS ν).2 hu
        rw [ds.F_under h0 hS hu] at hm
        have e₁ : ds₂.lf h0 hS₂ ⟨i :: ν, WFF.mono hle φ⟩ = ⟨i' :: dmap τ k a k' g ν,
            WFF.mono hle' (WFF.shift C.boxIn (Tree.ctxAt_slots h0 hS ν).boxIn φ)⟩ := by
          rw [ds₂.lf_mk, ds₂.F_under h0 hS₂ (hu.trans (List.suffix_cons i ν))]
          exact LF.sh_eq (dmap_setIdx_new g (ds.setIdx_ok hv) hne) (cdepth_cons hu i) _ _ _ _ _ _ φ
        obtain ⟨m, d⟩ := ih hS₂ ds₂ _ _ (hsub hv.left hΔ) (cons_sub e₁ (hsub hv.right hΘ))
        exact ⟨m + 1, .boxR _ i' hv' hle' hm d⟩
      · have L := (ds.ctx hS ν).1 hu
        rw [ds.F_off h0 hS hu] at hm
        have e₁ : ds₂.lf h0 hS₂ ⟨i :: ν, WFF.mono hle φ⟩ = ⟨i' :: dmap τ k a k' g ν,
            WFF.mono hle' (WFF.mono L.boxIn φ)⟩ := by
          rw [ds₂.lf_mk, ds₂.F_off h0 hS₂ (off_cons hu hne)]
          exact LF.mono_mono_eq φ (dmap_setIdx_new g (ds.setIdx_ok hv) hne) _ _ _ _
        obtain ⟨m, d⟩ := ih hS₂ ds₂ _ _ (hsub hv.left hΔ) (cons_sub e₁ (hsub hv.right hΘ))
        exact ⟨m + 1, .boxR _ i' hv' hle' hm d⟩
  | @serial n D Δ Θ hD ν i hv _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      obtain ⟨i', hv'⟩ := exists_vacant (dmap τ k a k' g ν) S' Δ' Θ'
      have hnone := hv.edge _ (List.suffix_refl _)
      have hnone' := hv'.edge _ (List.suffix_refl _)
      have hne : i :: ν ≠ k :: τ := fun e => ds.hc (e ▸ hnone)
      have ds₂ := ds.addEdge hv hv' .box hne
      have eI : edgeImg τ k ν .box = .box := by unfold edgeImg; split <;> rfl
      rw [eI] at ds₂
      have hS₂ := hS.addEdge hnone .box
      have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hnone EdgeKind.box
      have hk' := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hnone' EdgeKind.box
      obtain ⟨m, d⟩ := ih hS₂ ds₂ _ _
        (ds.lf_mono_sub h0 hS ds₂ hS₂ hk hk' hΔ
          fun p hp => dmap_setIdx_off g (ds.setIdx_ok hv) p.1 (hv.left p hp))
        (ds.lf_mono_sub h0 hS ds₂ hS₂ hk hk' hΘ
          fun p hp => dmap_setIdx_off g (ds.setIdx_ok hv) p.1 (hv.right p hp))
      exact ⟨m + 1, .serial hD _ i' hv' d⟩
  | @diaL n D Δ Θ ν i x hx ψ hv hle h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      obtain ⟨i', hv'⟩ := exists_vacant (dmap τ k a k' g ν) S' Δ' Θ'
      have hnone := hv.edge _ (List.suffix_refl _)
      have hnone' := hv'.edge _ (List.suffix_refl _)
      have hne : i :: ν ≠ k :: τ := fun e => ds.hc (e ▸ hnone)
      have hS₂ := hS.addEdge hnone (.dia x)
      have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hnone (EdgeKind.dia x)
      have hm := hΔ (ds.mem_lf h0 hS h)
      by_cases hu : (k :: τ) <:+ ν
      · have C := (ds.ctx hS ν).2 hu
        have ds₂ := ds.addEdge hv hv' (.dia x) hne
        have eI : edgeImg τ k ν (.dia x) = .dia (x.shift (cdepth τ ν)) := by
          unfold edgeImg
          rw [if_pos hu]
          rfl
        rw [eI] at ds₂
        have hk' := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hnone' (EdgeKind.dia (x.shift (cdepth τ ν)))
        have hle' := Tree.diaIn_le_addEdge (Γ₀ := Γ₀) hnone' hv'.birthsAt hv'.opensAt
          (x.shift (cdepth τ ν))
        rw [ds.F_under h0 hS hu] at hm
        have e₁ : ds₂.lf h0 hS₂ ⟨i :: ν, WFF.mono hle ψ⟩ = ⟨i' :: dmap τ k a k' g ν,
            WFF.mono hle' (WFF.shift (C.diaIn x) ((Tree.ctxAt_slots h0 hS ν).diaIn x) ψ)⟩ := by
          rw [ds₂.lf_mk, ds₂.F_under h0 hS₂ (hu.trans (List.suffix_cons i ν))]
          exact LF.sh_eq (dmap_setIdx_new g (ds.setIdx_ok hv) hne) (cdepth_cons hu i) _ _ _ _ _ _ ψ
        obtain ⟨m, d⟩ := ih hS₂ ds₂ _ _
          (cons_sub e₁ (ds.lf_mono_sub h0 hS ds₂ hS₂ hk hk' hΔ
            fun p hp => dmap_setIdx_off g (ds.setIdx_ok hv) p.1 (hv.left p hp)))
          (ds.lf_mono_sub h0 hS ds₂ hS₂ hk hk' hΘ
            fun p hp => dmap_setIdx_off g (ds.setIdx_ok hv) p.1 (hv.right p hp))
        exact ⟨m + 1, .diaL _ i' _ _ hv' hle' hm d⟩
      · have L := (ds.ctx hS ν).1 hu
        have ds₂ := ds.addEdge hv hv' (.dia x) hne
        have eI : edgeImg τ k ν (.dia x) = .dia x := by
          unfold edgeImg
          rw [if_neg hu]
        rw [eI] at ds₂
        have hk' := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hnone' (EdgeKind.dia x)
        have hle' := Tree.diaIn_le_addEdge (Γ₀ := Γ₀) hnone' hv'.birthsAt hv'.opensAt x
        rw [ds.F_off h0 hS hu] at hm
        have e₁ : ds₂.lf h0 hS₂ ⟨i :: ν, WFF.mono hle ψ⟩ = ⟨i' :: dmap τ k a k' g ν,
            WFF.mono hle' (WFF.mono (L.diaIn x) ψ)⟩ := by
          rw [ds₂.lf_mk, ds₂.F_off h0 hS₂ (off_cons hu hne)]
          exact LF.mono_mono_eq ψ (dmap_setIdx_new g (ds.setIdx_ok hv) hne) _ _ _ _
        obtain ⟨m, d⟩ := ih hS₂ ds₂ _ _
          (cons_sub e₁ (ds.lf_mono_sub h0 hS ds₂ hS₂ hk hk' hΔ
            fun p hp => dmap_setIdx_off g (ds.setIdx_ok hv) p.1 (hv.left p hp)))
          (ds.lf_mono_sub h0 hS ds₂ hS₂ hk hk' hΘ
            fun p hp => dmap_setIdx_off g (ds.setIdx_ok hv) p.1 (hv.right p hp))
        exact ⟨m + 1, .diaL _ i' _ _ hv' hle' hm d⟩
  | @boxL n D Δ Θ ν ν' d e hb h4 hs₀ χ he hle h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hF := ds.hF
      have hm := hΔ (ds.mem_lf h0 hS h)
      have hsν := Tree.ctxAt_slots h0 hS ν
      have hsν' := Tree.ctxAt_slots h0 ds.ok (dmap τ k a k' g ν)
      by_cases hu : (k :: τ) <:+ ν
      · -- inside `c`'s subtree: the same depth, the shift moved inside the iteration
        have C := (ds.ctx hS ν).2 hu
        have hu' : (k :: τ) <:+ ν' := hu.trans hb.suffix
        obtain ⟨hb', hd⟩ := ds.below_in hb hu
        obtain ⟨e', he'⟩ := hb'.edge
        have hle' := Tree.boxIter_le_below ds.ok hb'
        have hI : Ctx.Shifts (cdepth τ ν') (Ctx.boxIter (d + 1) (D.ctxAt Γ₀ ν))
            (Ctx.boxIter (d + 1) (S'.ctxAt Γ₀ (dmap τ k a k' g ν))) := by
          rw [hd]
          exact C.boxIter (d + 1)
        rw [ds.F_under h0 hS hu] at hm
        have e₁ : ds.lf h0 hS ⟨ν', WFF.mono hle (WFF.shiftIter d h4 hs₀ χ)⟩ =
            ⟨dmap τ k a k' g ν', WFF.mono hle'
              (WFF.shiftIter d (fun _ => hF) hsν' (WFF.shift C.boxIn hsν.boxIn χ))⟩ := by
          rw [ds.lf_mk, ds.F_under h0 hS hu']
          refine (LF.sh_eq rfl rfl _ _ hle hI (hsν.boxIter (d + 1)) hle' _).trans ?_
          exact congrArg (Sigma.mk _) (congrArg (WFF.mono hle')
            (WFF.shiftIter_shift hF d C hd hI hsν hsν' _ χ))
        obtain ⟨m, dd⟩ := ih hS ds _ Θ' (cons_sub e₁ hΔ) hΘ
        exact ⟨m + 1, .boxL _ _ d e' hb' (fun _ => hF) hsν' he' hle' hm dd⟩
      · have L := (ds.ctx hS ν).1 hu
        rw [ds.F_off h0 hS hu] at hm
        by_cases hu' : (k :: τ) <:+ ν'
        · -- into `c`'s subtree: one edge deeper, one shift more
          obtain ⟨hb', hj⟩ := ds.below_thru hb hu hu'
          obtain ⟨e', he'⟩ := hb'.edge
          have hle' := Tree.boxIter_le_below ds.ok hb'
          have e₁ : ds.lf h0 hS ⟨ν', WFF.mono hle (WFF.shiftIter d h4 hs₀ χ)⟩ =
              ⟨dmap τ k a k' g ν', WFF.mono hle'
                (WFF.shiftIter (d + 1) (fun _ => hF) hsν' (WFF.mono L.boxIn χ))⟩ := by
            rw [ds.lf_mk, ds.F_under h0 hS hu',
              WFF.shiftIter_mono (d + 1) (fun _ => hF) L hsν hsν' χ]
            refine (LF.sh_eq rfl rfl _ _ hle (Ctx.shifts_boxIter hF _ d _ hj)
              (hsν.boxIter (d + 1)) ((Ctx.Le.boxIter (d + 2) L).trans hle') _).trans ?_
            rw [WFF.shift_shiftIter hF hsν d _ hj, WFF.mono_mono]
          obtain ⟨m, dd⟩ := ih hS ds _ Θ' (cons_sub e₁ hΔ) hΘ
          exact ⟨m + 1, .boxL _ _ (d + 1) e' hb' (fun _ => hF) hsν' he' hle' hm dd⟩
        · -- off `c`'s subtree: the same path
          have hb' := ds.below_off hb hu'
          obtain ⟨e', he'⟩ := hb'.edge
          have hle' := Tree.boxIter_le_below ds.ok hb'
          have e₁ : ds.lf h0 hS ⟨ν', WFF.mono hle (WFF.shiftIter d h4 hs₀ χ)⟩ =
              ⟨dmap τ k a k' g ν', WFF.mono hle'
                (WFF.shiftIter d h4 hsν' (WFF.mono L.boxIn χ))⟩ := by
            rw [ds.lf_mk, ds.F_off h0 hS hu', WFF.shiftIter_mono d h4 L hs₀ hsν' χ]
            exact LF.mono_mono_eq _ rfl _ _ _ _
          obtain ⟨m, dd⟩ := ih hS ds _ Θ' (cons_sub e₁ hΔ) hΘ
          exact ⟨m + 1, .boxL _ _ d e' hb' h4 hsν' he' hle' hm dd⟩
  | @diaR n D Δ Θ ν ν' d e x hb h4 hs₀ hx θ he hf hle h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hF := ds.hF
      have hm := hΘ (ds.mem_lf h0 hS h)
      have hsν := Tree.ctxAt_slots h0 hS ν
      have hsν' := Tree.ctxAt_slots h0 ds.ok (dmap τ k a k' g ν)
      by_cases hu : (k :: τ) <:+ ν
      · have C := (ds.ctx hS ν).2 hu
        have hu' : (k :: τ) <:+ ν' := hu.trans hb.suffix
        obtain ⟨hb', hd⟩ := ds.below_in hb hu
        obtain ⟨e', he', hf'⟩ := ds.fits_under hS he hu' hf
        rw [hd, VarSymb.keepIter_shiftW_add] at hf'
        have hle' := Tree.diaIter_le_below ds.ok hb' he' hf'
        have hx' : ∃ X, (S'.ctxAt Γ₀ (dmap τ k a k' g ν)).ref (x.shift (cdepth τ ν)) =
            some (.VTypeDia X) := hx.imp fun _ hX => C x _ hX
        have hI : Ctx.Shifts (cdepth τ ν')
            ((Ctx.boxIter d (D.ctxAt Γ₀ ν)).diaIn (VarSymb.keepIter d x))
            ((Ctx.boxIter d (S'.ctxAt Γ₀ (dmap τ k a k' g ν))).diaIn
              (VarSymb.keepIter d (x.shift (cdepth τ ν)))) := by
          rw [hd, ← VarSymb.keepIter_shift_add]
          exact (C.boxIter d).diaIn _
        rw [ds.F_under h0 hS hu] at hm
        have e₁ : ds.lf h0 hS ⟨ν', WFF.mono hle (WFF.shiftDiaIter d h4 hs₀ θ)⟩ =
            ⟨dmap τ k a k' g ν', WFF.mono hle' (WFF.shiftDiaIter d (fun _ => hF) hsν'
              (WFF.shift (C.diaIn x) (hsν.diaIn x) θ))⟩ := by
          rw [ds.lf_mk, ds.F_under h0 hS hu']
          refine (LF.sh_eq rfl rfl _ _ hle hI ((hsν.boxIter d).diaIn _) hle' _).trans ?_
          exact congrArg (Sigma.mk _) (congrArg (WFF.mono hle')
            (WFF.shiftDiaIter_shift hF d C rfl hd hI (C.diaIn x) hsν hsν' _ θ))
        obtain ⟨m, dd⟩ := ih hS ds Δ' _ hΔ (cons_sub e₁ hΘ)
        exact ⟨m + 1, .diaR _ _ d e' _ hb' (fun _ => hF) hsν' hx' he' hf' hle' hm dd⟩
      · have L := (ds.ctx hS ν).1 hu
        have hx' : ∃ X, (S'.ctxAt Γ₀ (dmap τ k a k' g ν)).ref x = some (.VTypeDia X) :=
          hx.imp fun _ hX => L.ref hX
        rw [ds.F_off h0 hS hu] at hm
        by_cases hu' : (k :: τ) <:+ ν'
        · obtain ⟨hb', hj⟩ := ds.below_thru hb hu hu'
          obtain ⟨e', he', hf'⟩ := ds.fits_under hS he hu' hf
          rw [VarSymb.keepIter_shiftW d _ x hj] at hf'
          have hle' := Tree.diaIter_le_below ds.ok hb' he' hf'
          have e₁ : ds.lf h0 hS ⟨ν', WFF.mono hle (WFF.shiftDiaIter d h4 hs₀ θ)⟩ =
              ⟨dmap τ k a k' g ν', WFF.mono hle'
                (WFF.shiftDiaIter (d + 1) (fun _ => hF) hsν' (WFF.mono (L.diaIn x) θ))⟩ := by
            rw [ds.lf_mk, ds.F_under h0 hS hu',
              WFF.shiftDiaIter_mono (d + 1) (fun _ => hF) L hsν hsν' θ]
            refine (LF.sh_eq rfl rfl _ _ hle (Ctx.shifts_diaIter hF _ x d _ hj)
              ((hsν.boxIter d).diaIn _) (((Ctx.Le.boxIter (d + 1) L).diaIn _).trans hle')
              _).trans ?_
            rw [WFF.shift_shiftDiaIter hF hsν d _ hj, WFF.mono_mono]
          obtain ⟨m, dd⟩ := ih hS ds Δ' _ hΔ (cons_sub e₁ hΘ)
          exact ⟨m + 1, .diaR _ _ (d + 1) e' x hb' (fun _ => hF) hsν' hx' he' hf' hle' hm dd⟩
        · have hb' := ds.below_off hb hu'
          obtain ⟨e', he', hf'⟩ := ds.fits_off hS he hu' hf
          have hle' := Tree.diaIter_le_below ds.ok hb' he' hf'
          have e₁ : ds.lf h0 hS ⟨ν', WFF.mono hle (WFF.shiftDiaIter d h4 hs₀ θ)⟩ =
              ⟨dmap τ k a k' g ν', WFF.mono hle'
                (WFF.shiftDiaIter d h4 hsν' (WFF.mono (L.diaIn x) θ))⟩ := by
            rw [ds.lf_mk, ds.F_off h0 hS hu', WFF.shiftDiaIter_mono d h4 L hs₀ hsν' θ]
            exact LF.mono_mono_eq _ rfl _ _ _ _
          obtain ⟨m, dd⟩ := ih hS ds Δ' _ hΔ (cons_sub e₁ hΘ)
          exact ⟨m + 1, .diaR _ _ d e' x hb' h4 hsν' hx' he' hf' hle' hm dd⟩
  | @foldR n D Δ Θ hO' hkf ν ν' d e x hb h4 hs₀ hx θ he hle h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hF := ds.hF
      have hm := hΘ (ds.mem_lf h0 hS h)
      have hsν := Tree.ctxAt_slots h0 hS ν
      have hsν' := Tree.ctxAt_slots h0 ds.ok (dmap τ k a k' g ν)
      by_cases hu : (k :: τ) <:+ ν
      · have C := (ds.ctx hS ν).2 hu
        have hu' : (k :: τ) <:+ ν' := hu.trans hb.suffix
        obtain ⟨hb', hd⟩ := ds.below_in hb hu
        obtain ⟨e', he'⟩ := hb'.edge
        have hle' := Tree.boxIter_le_below ds.ok hb'
        have hx' : ∃ X, (S'.ctxAt Γ₀ (dmap τ k a k' g ν)).ref (x.shift (cdepth τ ν)) =
            some (.VTypeDia X) := hx.imp fun _ hX => C x _ hX
        have hI : Ctx.Shifts (cdepth τ ν') (Ctx.boxIter (d + 1) (D.ctxAt Γ₀ ν))
            (Ctx.boxIter (d + 1) (S'.ctxAt Γ₀ (dmap τ k a k' g ν))) := by
          rw [hd]
          exact C.boxIter (d + 1)
        rw [ds.F_under h0 hS hu] at hm
        have e₁ : ds.lf h0 hS ⟨ν', WFF.mono hle (WFF.shiftIter d h4 hs₀
            (WFF.fold hO' x hx θ hkf))⟩ =
            ⟨dmap τ k a k' g ν', WFF.mono hle' (WFF.shiftIter d (fun _ => hF) hsν'
              (WFF.fold hO' (x.shift (cdepth τ ν)) hx'
                (WFF.shift (C.diaIn x) (hsν.diaIn x) θ) hkf))⟩ := by
          rw [ds.lf_mk, ds.F_under h0 hS hu']
          refine (LF.sh_eq rfl rfl _ _ hle hI (hsν.boxIter (d + 1)) hle' _).trans ?_
          rw [WFF.shiftIter_shift hF d C hd hI hsν hsν' _ _, WFF.shift_fold hO' C hsν x hx hx' θ]
        obtain ⟨m, dd⟩ := ih hS ds Δ' _ hΔ (cons_sub e₁ hΘ)
        exact ⟨m + 1, .foldR hO' hkf _ _ d e' _ hb' (fun _ => hF) hsν' hx' he' hle' hm dd⟩
      · have L := (ds.ctx hS ν).1 hu
        have hx' : ∃ X, (S'.ctxAt Γ₀ (dmap τ k a k' g ν)).ref x = some (.VTypeDia X) :=
          hx.imp fun _ hX => L.ref hX
        rw [ds.F_off h0 hS hu] at hm
        by_cases hu' : (k :: τ) <:+ ν'
        · obtain ⟨hb', hj⟩ := ds.below_thru hb hu hu'
          obtain ⟨e', he'⟩ := hb'.edge
          have hle' := Tree.boxIter_le_below ds.ok hb'
          have e₁ : ds.lf h0 hS ⟨ν', WFF.mono hle (WFF.shiftIter d h4 hs₀
              (WFF.fold hO' x hx θ hkf))⟩ =
              ⟨dmap τ k a k' g ν', WFF.mono hle' (WFF.shiftIter (d + 1) (fun _ => hF) hsν'
                (WFF.fold hO' x hx' (WFF.mono (L.diaIn x) θ) hkf))⟩ := by
            rw [ds.lf_mk, ds.F_under h0 hS hu', WFF.fold_mono hO' L x hx hx' θ hkf,
              WFF.shiftIter_mono (d + 1) (fun _ => hF) L hsν hsν' _]
            refine (LF.sh_eq rfl rfl _ _ hle (Ctx.shifts_boxIter hF _ d _ hj)
              (hsν.boxIter (d + 1)) ((Ctx.Le.boxIter (d + 2) L).trans hle') _).trans ?_
            rw [WFF.shift_shiftIter hF hsν d _ hj, WFF.mono_mono]
          obtain ⟨m, dd⟩ := ih hS ds Δ' _ hΔ (cons_sub e₁ hΘ)
          exact ⟨m + 1, .foldR hO' hkf _ _ (d + 1) e' x hb' (fun _ => hF) hsν' hx' he' hle'
            hm dd⟩
        · have hb' := ds.below_off hb hu'
          obtain ⟨e', he'⟩ := hb'.edge
          have hle' := Tree.boxIter_le_below ds.ok hb'
          have e₁ : ds.lf h0 hS ⟨ν', WFF.mono hle (WFF.shiftIter d h4 hs₀
              (WFF.fold hO' x hx θ hkf))⟩ =
              ⟨dmap τ k a k' g ν', WFF.mono hle' (WFF.shiftIter d h4 hsν'
                (WFF.fold hO' x hx' (WFF.mono (L.diaIn x) θ) hkf))⟩ := by
            rw [ds.lf_mk, ds.F_off h0 hS hu', WFF.fold_mono hO' L x hx hx' θ hkf,
              WFF.shiftIter_mono d h4 L hs₀ hsν' _]
            exact LF.mono_mono_eq _ rfl _ _ _ _
          obtain ⟨m, dd⟩ := ih hS ds Δ' _ hΔ (cons_sub e₁ hΘ)
          exact ⟨m + 1, .foldR hO' hkf _ _ d e' x hb' h4 hsν' hx' he' hle' hm dd⟩
  | @optL n D Δ Θ hO' ν κ y hy ψ hle h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      obtain ⟨X, hX⟩ := id hy
      have hS₂ := hS.addOpen hO' hX
      have hk := Tree.ctxAt_addOpen (D := D) (Γ₀ := Γ₀) ν κ y
      have hm := hΔ (ds.mem_lf h0 hS h)
      have hs := Tree.ctxAt_slots h0 hS ν
      by_cases hu : (k :: τ) <:+ ν
      · have C := (ds.ctx hS ν).2 hu
        have ds₂ := ds.addOpen hO' hS hX
        have eo : openImg τ k ν (κ, y) = shOpen (cdepth τ ν) (κ, y) := if_pos hu
        rw [eo] at ds₂
        have hk' := Tree.ctxAt_addOpen (D := S') (Γ₀ := Γ₀) (dmap τ k a k' g ν)
          (shOpen (cdepth τ ν) (κ, y)).1 (shOpen (cdepth τ ν) (κ, y)).2
        have hle' : ((S'.ctxAt Γ₀ (dmap τ k a k' g ν)).optInK (shOpen (cdepth τ ν) (κ, y)).1
            (shOpen (cdepth τ ν) (κ, y)).2).Le ((S'.addOpen (dmap τ k a k' g ν)
              (shOpen (cdepth τ ν) (κ, y)).1 (shOpen (cdepth τ ν) (κ, y)).2).ctxAt Γ₀
                (dmap τ k a k' g ν)) := by
          rw [Tree.ctxAt_addOpen_self]
          exact Ctx.Le.refl _
        rw [ds.F_under h0 hS hu, WFF.shift_optx hO' C hs hX hy ψ (hs.optInK κ y)] at hm
        have e₁ : ds₂.lf h0 hS₂ ⟨ν, WFF.mono hle ψ⟩ = ⟨dmap τ k a k' g ν,
            WFF.mono hle' (WFF.shift (C.optInKS hX) (hs.optInK κ y) ψ)⟩ := by
          rw [ds₂.lf_mk, ds₂.F_under h0 hS₂ hu]
          exact LF.sh_eq rfl rfl _ _ _ _ _ _ ψ
        obtain ⟨m, d⟩ := ih hS₂ ds₂ _ _
          (cons_sub e₁ (ds.lf_mono_sub h0 hS ds₂ hS₂ hk hk' hΔ fun _ _ => rfl))
          (ds.lf_mono_sub h0 hS ds₂ hS₂ hk hk' hΘ fun _ _ => rfl)
        exact ⟨m + 1, .optL hO' _ _ _ ⟨X, C.witK_sh hX⟩ hle' hm d⟩
      · have L := (ds.ctx hS ν).1 hu
        have ds₂ := ds.addOpen hO' hS hX
        have eo : openImg τ k ν (κ, y) = (κ, y) := if_neg hu
        rw [eo] at ds₂
        have hk' := Tree.ctxAt_addOpen (D := S') (Γ₀ := Γ₀) (dmap τ k a k' g ν) κ y
        have hle' : ((S'.ctxAt Γ₀ (dmap τ k a k' g ν)).optInK κ y).Le
            ((S'.addOpen (dmap τ k a k' g ν) κ y).ctxAt Γ₀ (dmap τ k a k' g ν)) := by
          rw [Tree.ctxAt_addOpen_self]
          exact Ctx.Le.refl _
        rw [ds.F_off h0 hS hu] at hm
        have e₁ : ds₂.lf h0 hS₂ ⟨ν, WFF.mono hle ψ⟩ = ⟨dmap τ k a k' g ν,
            WFF.mono hle' (WFF.mono (L.optInK κ y) ψ)⟩ := by
          rw [ds₂.lf_mk, ds₂.F_off h0 hS₂ hu]
          exact LF.mono_mono_eq ψ rfl _ _ _ _
        obtain ⟨m, d⟩ := ih hS₂ ds₂ _ _
          (cons_sub e₁ (ds.lf_mono_sub h0 hS ds₂ hS₂ hk hk' hΔ fun _ _ => rfl))
          (ds.lf_mono_sub h0 hS ds₂ hS₂ hk hk' hΘ fun _ _ => rfl)
        exact ⟨m + 1, .optL hO' _ κ y ⟨X, L.witK hX⟩ hle' hm d⟩
  | @reopenR n D Δ Θ hO' ν κ y hy χ h _ ih =>
      intro hS τ k a k' g S' ds Δ' Θ' hΔ hΘ
      have hm := hΘ (ds.mem_lf h0 hS h)
      have hs := Tree.ctxAt_slots h0 hS ν
      obtain ⟨X, hX, -⟩ := id hy
      by_cases hu : (k :: τ) <:+ ν
      · have C := (ds.ctx hS ν).2 hu
        have hop := C.opened hy
        rw [ds.F_under h0 hS hu, WFF.shift_optx hO' C hs hX _ _ (hs.optInK κ y),
          WFF.shift_mono C (C.optInKS hX) (Ctx.le_optInK _ κ y) (Ctx.le_optInK _ _ _) hs
            (hs.optInK κ y) χ] at hm
        have e₁ : ds.lf h0 hS ⟨ν, χ⟩ = ⟨dmap τ k a k' g ν, WFF.shift C hs χ⟩ := by
          rw [ds.lf_mk, ds.F_under h0 hS hu]
        obtain ⟨m, d⟩ := ih hS ds Δ' _ hΔ (cons_sub e₁ hΘ)
        exact ⟨m + 1, .reopenR hO' _ _ _ hop hm d⟩
      · have L := (ds.ctx hS ν).1 hu
        have hy' := hy.mono L
        rw [ds.F_off h0 hS hu] at hm
        have hm' : (⟨dmap τ k a k' g ν, .optx hO' κ y (hy'.imp fun _ h => h.1)
            (WFF.mono (Ctx.le_optInK _ κ y) (WFF.mono L χ))⟩ : LF σ Γ₀ S') ∈ Θ' := by
          refine (congrArg (· ∈ Θ') (congrArg (Sigma.mk _) ?_)).mp hm
          change WFF.optx hO' κ y _ (WFF.mono (L.optInK κ y) (WFF.mono _ _)) = _
          rw [WFF.mono_mono, WFF.mono_mono]
        have e₁ : ds.lf h0 hS ⟨ν, χ⟩ = ⟨dmap τ k a k' g ν, WFF.mono L χ⟩ := by
          rw [ds.lf_mk, ds.F_off h0 hS hu]
        obtain ⟨m, d⟩ := ih hS ds Δ' _ hΔ (cons_sub e₁ hΘ)
        exact ⟨m + 1, .reopenR hO' _ κ y hy' hm' d⟩
  | TL hT' => exact absurd (hT'.symm.trans hT) (by decide)
  | diaT hT' => exact absurd (hT'.symm.trans hT) (by decide)

/-! ## 4's retarget: a fresh child moved down a path and merged onto its end -/

theorem dmap_idIdx_off {τ : Lab} {k i k' : ℕ} :
    ∀ ρ, ¬ (k :: τ) <:+ ρ → dmap τ k i k' idIdx ρ = ρ
  | [], _ => rfl
  | j :: ρ, h => by
      have hne : j :: ρ ≠ k :: τ := fun e => h (e ▸ List.suffix_refl _)
      rw [dmap_cons hne, dmap_idIdx_off ρ (fun h' => h (h'.trans (List.suffix_cons j ρ)))]
      rfl

theorem dmap_idIdx_c (τ : Lab) (k i k' : ℕ) : dmap τ k i k' idIdx (k :: τ) = k' :: i :: τ := by
  rw [dmap_c, dmap_idIdx_off τ (Tree.not_suffix_cons k τ)]
  rfl

namespace DSetup

variable {σ : Signature} {Γ₀ : Ctx}

/-- ⭐**One deepening of a vacant child**: `c = k :: τ`, made by a rule, moved under `τ`'s child
    `i :: τ` as its vacant child `k'`; everything else stays. -/
theorem ofFresh {D : Tree} (hok : D.OK Γ₀) (hF : ModalSys.Four = true) {τ : Lab} {k i k' : ℕ}
    {Δ Θ : Seq σ Γ₀ D} (hv : Vacant D (k :: τ) Δ Θ) (hv' : Vacant D (k' :: i :: τ) Δ Θ)
    {e₀ : EdgeKind} (hi : D.edge (i :: τ) = some e₀) (e : EdgeKind) :
    DSetup Γ₀ τ k i k' idIdx (D.addEdge (k :: τ) e) (D.addEdge (k' :: i :: τ) e.keepK) := by
  have hc := hv.edge _ (List.suffix_refl _)
  have hc' := hv'.edge _ (List.suffix_refl _)
  have hik : i ≠ k := fun h => by
    subst h
    rw [hc] at hi
    cases hi
  refine ⟨hok.addEdge hc' _, hF, hik, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun b hb => ⟨b, hb, rfl⟩, ?_⟩
  · rw [Tree.edge_addEdge, if_neg (fun h => hik (List.cons.inj h).1), hi]
    exact Option.some_ne_none _
  · intro c e₁ he₁ hu
    rw [Tree.edge_addEdge, if_neg (fun (h : c = k :: τ) => hu (h ▸ List.suffix_refl _))] at he₁
    rw [dmap_idIdx_off c hu]
    refine ⟨e₁, ?_, .of_compat (EdgeKind.compat_refl' e₁)⟩
    rw [Tree.edge_addEdge, if_neg (fun h => by rw [h, hc'] at he₁; cases he₁)]
    exact he₁
  · intro e₁ he₁
    rw [Tree.edge_addEdge, if_pos rfl] at he₁
    cases he₁
    rw [dmap_idIdx_c, Tree.edge_addEdge, if_pos rfl]
  · intro j ρ e₁ he₁ hu
    rw [Tree.edge_addEdge, if_neg (ne_c_of_under hu j),
      hv.edge _ (hu.trans (List.suffix_cons j ρ))] at he₁
    cases he₁
  · intro ρ b hb
    rw [dmap_idIdx_off ρ (hv.births _ (Tree.mem_birthsAt.mp hb))]
    exact hb
  · intro ρ hu o ho
    rw [dmap_idIdx_off ρ hu]
    exact (hok.opened ρ o ho).mono (Tree.ctxAt_addEdge hc' _ ρ)
  · intro ρ hu o ho
    exact absurd hu (hv.not_opensAt ho)
  · rw [Tree.edge_addEdge, if_pos rfl]
    exact Option.some_ne_none _

/-- Away from the moved child, a weakened side goes to the same side weakened. -/
theorem lf_fresh_sub {D S S' : Tree} {τ : Lab} {k i k' : ℕ}
    (ds : DSetup Γ₀ τ k i k' idIdx S S') (h0 : Γ₀.SlotsFrom 0) (hS : S.OK Γ₀)
    {L : Seq σ Γ₀ D} (hL : ∀ p ∈ L, ¬ (k :: τ) <:+ p.1)
    (hk : ∀ ρ, (D.ctxAt Γ₀ ρ).Le (S.ctxAt Γ₀ ρ)) (hk' : ∀ ρ, (D.ctxAt Γ₀ ρ).Le (S'.ctxAt Γ₀ ρ)) :
    (Seq.mono hk L).map (ds.lf h0 hS) ⊆ Seq.mono hk' L := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have hu := hL p hp
  have e : ds.lf h0 hS ⟨p.1, WFF.mono (hk p.1) p.2⟩ = ⟨p.1, WFF.mono (hk' p.1) p.2⟩ := by
    rw [ds.lf_mk, ds.F_off h0 hS hu, WFF.mono_mono]
    exact LF.mono_eq p.2 (dmap_idIdx_off p.1 hu) _ _
  rw [e]
  exact List.mem_map_of_mem (f := fun p : LF σ Γ₀ D => (⟨p.1, WFF.mono (hk' p.1) p.2⟩ :
    LF σ Γ₀ S')) hp

end DSetup

open DSetup in
/-- ⭐**4's retarget for `boxR`'s child** (4e, docs §12.60): a derivation over the tree with the
    vacant child `k :: τ` and `φ` there on the right gives one with `φ` shifted `d` times at a node
    `d + 1` edges below `τ`: deepened `d` times down the path, then merged onto its end
    (`GKN.retargetR`). -/
theorem retargetBoxPath {σ : Signature} {Γ₀ : Ctx} (hT : ModalSys.T = false)
    (hF : ModalSys.Four = true) (h0 : Γ₀.SlotsFrom 0) :
    ∀ (d : ℕ) {n : ℕ} {D : Tree} {τ ν : Lab} {k : ℕ} {Δ Θ : Seq σ Γ₀ D} (hok : D.OK Γ₀)
      (hv : Vacant D (k :: τ) Δ Θ), D.Below τ ν d → ∀ {φ : WFF σ (D.ctxAt Γ₀ τ).boxIn 0}
      (h₁ : (D.ctxAt Γ₀ τ).boxIn.Le ((D.addEdge (k :: τ) .box).ctxAt Γ₀ (k :: τ)))
      (hle : (Ctx.boxIter (d + 1) (D.ctxAt Γ₀ τ)).Le (D.ctxAt Γ₀ ν)),
      GKN σ Γ₀ n (D.addEdge (k :: τ) .box)
        (Seq.mono (Tree.ctxAt_addEdge (hv.edge _ (List.suffix_refl _)) .box) Δ)
        (⟨k :: τ, WFF.mono h₁ φ⟩ ::
          Seq.mono (Tree.ctxAt_addEdge (hv.edge _ (List.suffix_refl _)) .box) Θ) →
      ∃ m, GKN σ Γ₀ m D Δ
        (⟨ν, WFF.mono hle (WFF.shiftIter d (fun _ => hF) (Tree.ctxAt_slots h0 hok τ) φ)⟩ :: Θ)
  | 0, n, D, τ, ν, k, Δ, Θ, hok, hv, hb, φ, h₁, hle, p => by
      obtain ⟨k₀, rfl⟩ := hb.zero
      obtain ⟨e', he'⟩ := hb.edge
      exact ⟨n, GKN.retargetR h0 hok hv he' (e := .box) (.of_compat trivial) h₁ hle p⟩
  | d + 1, n, D, τ, ν, k, Δ, Θ, hok, hv, hb, φ, h₁, hle, p => by
      obtain ⟨i, e₀, hi, hb'⟩ := hb.head
      obtain ⟨k', hv'⟩ := exists_vacant (i :: τ) D Δ Θ
      have hc := hv.edge _ (List.suffix_refl _)
      have hc' := hv'.edge _ (List.suffix_refl _)
      have ds := DSetup.ofFresh hok hF hv hv' hi .box
      have hS := hok.addEdge hc .box
      have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hc EdgeKind.box
      have hk' := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hc' EdgeKind.box
      have hs := Tree.ctxAt_slots h0 hok τ
      have hsi := Tree.ctxAt_slots h0 hok (i :: τ)
      have L : (D.ctxAt Γ₀ τ).boxIn.Le (D.ctxAt Γ₀ (i :: τ)) := Tree.boxIn_le_child hok i τ
      have h₁' := Tree.boxIn_le_addEdge (Γ₀ := Γ₀) hc' hv'.birthsAt hv'.opensAt
      have e₁ : ds.lf h0 hS ⟨k :: τ, WFF.mono h₁ φ⟩ = ⟨k' :: i :: τ, WFF.mono h₁'
          (WFF.mono L.boxIn (WFF.shift (Ctx.shifts_boxIn_boxIn hF _) hs.boxIn φ))⟩ := by
        rw [ds.lf_mk, ds.F_under h0 hS (List.suffix_refl _)]
        refine (LF.sh_eq (dmap_idIdx_c τ k i k') (cdepth_c τ k) _ _ h₁
          (Ctx.shifts_boxIn_boxIn hF _) hs.boxIn (L.boxIn.trans h₁') φ).trans ?_
        rw [WFF.mono_mono]
      obtain ⟨m₁, q⟩ := GKN.deepen hT h0 p hS ds (Seq.mono hk' Δ)
        (⟨k' :: i :: τ, WFF.mono h₁'
          (WFF.mono L.boxIn (WFF.shift (Ctx.shifts_boxIn_boxIn hF _) hs.boxIn φ))⟩ ::
            Seq.mono hk' Θ)
        (ds.lf_fresh_sub h0 hS hv.left hk hk')
        (cons_sub e₁ (ds.lf_fresh_sub h0 hS hv.right hk hk'))
      obtain ⟨m, r⟩ := retargetBoxPath hT hF h0 d hok hv' hb' h₁'
        (Tree.boxIter_le_below hok hb') q
      rw [WFF.shiftIter_mono d _ L hs.boxIn hsi, WFF.mono_mono] at r
      exact ⟨m, r⟩

open DSetup in
/-- ⭐**4's retarget for `diaL`'s child**: the same with `θ` on the left of a `◇_x`-child, read
    at the end through `x.keepᵈ`. -/
theorem retargetDiaPath {σ : Signature} {Γ₀ : Ctx} (hT : ModalSys.T = false)
    (hF : ModalSys.Four = true) (h0 : Γ₀.SlotsFrom 0) :
    ∀ (d : ℕ) {n : ℕ} {D : Tree} {τ ν : Lab} {k : ℕ} {x : VarSymb} {Δ Θ : Seq σ Γ₀ D}
      (hok : D.OK Γ₀) (hv : Vacant D (k :: τ) Δ Θ), D.Below τ ν d → ∀ {e' : EdgeKind},
      D.edge ν = some e' → (EdgeKind.dia (VarSymb.keepIter d x)).Fits (D.ctxAt Γ₀ ν) e' →
      ∀ {θ : WFF σ ((D.ctxAt Γ₀ τ).diaIn x) 0}
      (h₁ : ((D.ctxAt Γ₀ τ).diaIn x).Le ((D.addEdge (k :: τ) (.dia x)).ctxAt Γ₀ (k :: τ)))
      (hle : ((Ctx.boxIter d (D.ctxAt Γ₀ τ)).diaIn (VarSymb.keepIter d x)).Le (D.ctxAt Γ₀ ν)),
      GKN σ Γ₀ n (D.addEdge (k :: τ) (.dia x))
        (⟨k :: τ, WFF.mono h₁ θ⟩ ::
          Seq.mono (Tree.ctxAt_addEdge (hv.edge _ (List.suffix_refl _)) (.dia x)) Δ)
        (Seq.mono (Tree.ctxAt_addEdge (hv.edge _ (List.suffix_refl _)) (.dia x)) Θ) →
      ∃ m, GKN σ Γ₀ m D
        (⟨ν, WFF.mono hle (WFF.shiftDiaIter d (fun _ => hF) (Tree.ctxAt_slots h0 hok τ) θ)⟩ :: Δ)
        Θ
  | 0, n, D, τ, ν, k, x, Δ, Θ, hok, hv, hb, e', he', hf, θ, h₁, hle, p => by
      obtain ⟨k₀, rfl⟩ := hb.zero
      exact ⟨n, GKN.retargetL h0 hok hv he' (e := .dia x) hf h₁ hle p⟩
  | d + 1, n, D, τ, ν, k, x, Δ, Θ, hok, hv, hb, e', he', hf, θ, h₁, hle, p => by
      obtain ⟨i, e₀, hi, hb'⟩ := hb.head
      obtain ⟨k', hv'⟩ := exists_vacant (i :: τ) D Δ Θ
      have hc := hv.edge _ (List.suffix_refl _)
      have hc' := hv'.edge _ (List.suffix_refl _)
      have ds := DSetup.ofFresh hok hF hv hv' hi (.dia x)
      have hS := hok.addEdge hc (.dia x)
      have hk := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hc (EdgeKind.dia x)
      have hk' := Tree.ctxAt_addEdge (Γ₀ := Γ₀) hc' (EdgeKind.dia (.step x .keep))
      have hs := Tree.ctxAt_slots h0 hok τ
      have hsi := Tree.ctxAt_slots h0 hok (i :: τ)
      have L : (D.ctxAt Γ₀ τ).boxIn.Le (D.ctxAt Γ₀ (i :: τ)) := Tree.boxIn_le_child hok i τ
      have h₁' := Tree.diaIn_le_addEdge (Γ₀ := Γ₀) hc' hv'.birthsAt hv'.opensAt (.step x .keep)
      have e₁ : ds.lf h0 hS ⟨k :: τ, WFF.mono h₁ θ⟩ = ⟨k' :: i :: τ, WFF.mono h₁'
          (WFF.mono (L.diaIn _) (WFF.shift (Ctx.shifts_diaIn_keep hF _ x) (hs.diaIn x) θ))⟩ := by
        rw [ds.lf_mk, ds.F_under h0 hS (List.suffix_refl _)]
        refine (LF.sh_eq (dmap_idIdx_c τ k i k') (cdepth_c τ k) _ _ h₁
          (Ctx.shifts_diaIn_keep hF _ x) (hs.diaIn x) ((L.diaIn _).trans h₁') θ).trans ?_
        rw [WFF.mono_mono]
      obtain ⟨m₁, q⟩ := GKN.deepen hT h0 p hS ds
        (⟨k' :: i :: τ, WFF.mono h₁'
          (WFF.mono (L.diaIn _) (WFF.shift (Ctx.shifts_diaIn_keep hF _ x) (hs.diaIn x) θ))⟩ ::
            Seq.mono hk' Δ) (Seq.mono hk' Θ)
        (cons_sub e₁ (ds.lf_fresh_sub h0 hS hv.left hk hk'))
        (ds.lf_fresh_sub h0 hS hv.right hk hk')
      obtain ⟨m, r⟩ := retargetDiaPath hT hF h0 d (x := .step x .keep) hok hv' hb' he' hf h₁'
        (Tree.diaIter_le_below hok hb' he' hf) q
      rw [WFF.shiftDiaIter_mono d _ L hs.boxIn hsi, WFF.mono_mono] at r
      exact ⟨m, r⟩

end GKN

end V12M
