import QML.QML_v12m_GEntries
import QML.QML_v12m_GEntry
import QML.QML_v12m_WitSplit

/-!
# QML v12m — the growing tree: an edge's witness component

With arrow witnesses in force (`ModalSys.arrowWit`, 4c-i), a world's `□` view has witnesses —
its possible addresses `y = r·p` (a root and a projection path) — and an edge's substitution
needs an entry for each: the child's witness root for `y` (docs §12.57, "step 3 on paper", (A)).

* ⭐`eSW σ Δ g fw`: the edge substitution `eS σ Δ g` with the witness component
  `y ↦ .ren (root (free (fw y)))`.
* ⭐`eIdxW g fw`: its index map — `eIdx g` at every address with a `box`/`keep` level step (the
  view's declared items), the witness root's at a `dia` step and at a level-free address (the
  witnesses); `eIdxW_item`, `eIdxW_wit`.
* ⭐`WitOkE Γ Δ fw`: each witness of the view goes to a witness root of its content type.
* ⭐`ok_eSW`, `coh_eSW`: a substitution of the `□` view, for any flags.
* ⭐`contentFree_boxIn`: in a flat world's `□` view, nothing else lies in a witness's content
  (`Ctx.ContentFree`, the case split's side condition).
-/

namespace V12M

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature}

/-- ⭐**An edge's substitution with its witness component**: the view's witness `y` to the
    child's witness root `fw y`. -/
noncomputable def eSW (σ : Signature) (Δ : Ctx) (g : VarSymb → LEnt σ) (fw : VarSymb → ℕ) :
    Subst σ Δ where
  ty := (eS σ Δ g).ty
  wit y := .ren (.root (.free (fw y)))

/-- ⭐**Its index map**: at a `dia` level step and at a level-free address the witness root's
    indices, elsewhere `eIdx g`. -/
def eIdxW (g : VarSymb → LEnt σ) (fw : VarSymb → ℕ) (a : VarSymb) : VarSymb :=
  match splitLevel a.path with
  | some (q, s, k) =>
      if s = .dia then (VarSymb.root (.free (fw ((VarSymb.root a.rt).ext q)))).ext (.dia :: k)
      else entIdx (g (.step ((VarSymb.root a.rt).ext q) s)) k
  | none => .root (.free (fw a))

/-- ⭐**The witness map fits**: each witness of the `□` view goes to a witness root of the same
    content type. -/
def WitOkE (Γ Δ : Ctx) (fw : VarSymb → ℕ) : Prop :=
  ∀ y X, Γ.boxIn.wit y = some X → Δ.wit (.root (.free (fw y))) = some X

theorem eSW_at (Δ : Ctx) (g : VarSymb → LEnt σ) (fw : VarSymb → ℕ) :
    ∀ v, (eSW σ Δ g fw).at v = (eS σ Δ g).at v
  | .root _ => rfl
  | .step v s => by
      change (if s.isStruct then ((eSW σ Δ g fw).at v).proj s else (eS σ Δ g) (.step v s)) =
        (if s.isStruct then ((eS σ Δ g).at v).proj s else (eS σ Δ g) (.step v s))
      rw [eSW_at Δ g fw v]

/-- At an item `u.s` (`u` a projection path, `s` a level step other than `dia`), followed by
    `p`: as `eIdx`. -/
theorem eIdxW_item (g : VarSymb → LEnt σ) (fw : VarSymb → ℕ) {u : VarSymb} (hu : PPath u.path)
    {s : Step} (hs : s.isStruct = false) (hd : s ≠ .dia) (p : List Step) :
    eIdxW g fw ((VarSymb.step u s).ext p) = entIdx (g (.step u s)) p := by
  unfold eIdxW
  rw [VarSymb.ext_path, VarSymb.ext_rt]
  rw [show (VarSymb.step u s).path ++ p = u.path ++ s :: p by
    change (u.path ++ [s]) ++ p = _
    simp, splitLevel_ppath hu hs p]
  change (if s = .dia then _ else entIdx (g (.step ((VarSymb.root u.rt).ext u.path) s)) p) = _
  rw [if_neg hd, ← VarSymb.eq_root_ext u]

/-- At a witness `y` (a projection path) along a witness path: the witness root's indices. -/
theorem eIdxW_wit (g : VarSymb → LEnt σ) (fw : VarSymb → ℕ) {y : VarSymb} (hy : PPath y.path) :
    ∀ {p : List Step}, WitPath p →
      eIdxW g fw (y.ext p) = (VarSymb.root (.free (fw y))).ext p
  | [], _ => by
      unfold eIdxW
      change (match splitLevel y.path with
        | some (q, s, k) => _
        | none => VarSymb.root (.free (fw y))) = _
      rw [splitLevel_ppath_none hy]
      rfl
  | .dia :: k, _ => by
      unfold eIdxW
      rw [VarSymb.ext_path, VarSymb.ext_rt, splitLevel_ppath hy (s := .dia) rfl k]
      change (if Step.dia = .dia then _ else _) = _
      rw [if_pos rfl, ← VarSymb.eq_root_ext y]
  | .box :: _, h => (h : False).elim
  | .keep :: _, h => (h : False).elim
  | .fst :: _, h => (h : False).elim
  | .snd :: _, h => (h : False).elim
  | .here :: _, h => (h : False).elim
  | .at :: _, h => (h : False).elim

/-- The `□` view declares nothing at a `dia` step. -/
theorem boxIn_dia_none (Γ : Ctx) (u : VarSymb) : Γ.boxIn (.step u .dia) = none := rfl

theorem boxIn_at_none (Γ : Ctx) (u : VarSymb) : Γ.boxIn (.step u .at) = none := rfl

/-- ⭐**The edge substitution with witnesses is a substitution of the `□` view.** -/
theorem ok_eSW {Γ : Ctx} [hf : Γ.Flat] {Δ : Ctx} {g : VarSymb → LEnt σ} {fw : VarSymb → ℕ}
    (hg : EntOk Γ.boxIn Δ g) (hw : WitOkE Γ Δ fw) : Subst.Ok Γ.boxIn (eSW σ Δ g fw) := by
  refine ⟨fun v T hl hT => ?_, fun _ y X hy => hw y X hy⟩
  obtain ⟨u, s, rfl, -, -⟩ := boxIn_item hT
  change ((eS σ Δ g) (.step u s)).OkRef T
  rw [eS_item g hl]
  exact hg _ T hl hT

/-- ⭐**Coherent with its index map.** -/
theorem coh_eSW {Γ : Ctx} [hf : Γ.Flat] {Δ : Ctx} {g : VarSymb → LEnt σ} {fw : VarSymb → ℕ}
    (hg : EntOk Γ.boxIn Δ g) (hw : WitOkE Γ Δ fw)
    (hhome : Subst.HomesFit Γ.boxIn (eSW σ Δ g fw) := by homes_fit) :
    Subst.Coh (eIdxW g fw) Γ.boxIn (eSW σ Δ g fw) := by
  refine Subst.coh_of (ok_eSW hg hw) (hhome := hhome) ?_ ?_ (fun _ y X _ _ hyd _ => ?_)
    (fun _ y X _ _ hyd _ _ => ?_) (fun y X _ _ hyd _ => ?_) (fun y X _ _ hyd _ => ?_)
  · intro v T hl hT p _
    obtain ⟨u, s, rfl, hu, -⟩ := boxIn_item hT
    have hd : s ≠ .dia := fun e => by
      subst e
      rw [boxIn_dia_none] at hT
      cases hT
    change ((eS σ Δ g) (.step u s)).idxAlong p = _
    rw [eS_item g hl, idxAlong_entOf (hg _ T hl hT) p, eIdxW_item g fw hu hl hd p]
  · intro _ y X hy p hp _
    have hr := (Ctx.boxIn_wit.mp hy).2.2
    have hu := (hf.addr hr).1
    exact (eIdxW_wit g fw hu hp).symm
  · rw [boxIn_dia_none] at hyd
    cases hyd
  · rw [boxIn_dia_none] at hyd
    cases hyd
  · rw [boxIn_at_none] at hyd
    cases hyd
  · rw [boxIn_at_none] at hyd
    cases hyd

/-! ## Nothing else in a witness's content -/

omit [ModalSys] in
/-- A projection path in front does not move a split. -/
theorem splitLevel_ppath_append : ∀ {a : List Step}, PPath a → ∀ b : List Step,
    splitLevel (a ++ b) = (splitLevel b).map fun t => (a ++ t.1, t.2.1, t.2.2)
  | [], _, b => by simp
  | x :: a, h, b => by
      change (if x.isStruct then _ else _) = _
      rw [if_pos (h x List.mem_cons_self)]
      change Option.map _ (splitLevel (a ++ b)) = _
      rw [splitLevel_ppath_append (fun t ht => h t (List.mem_cons_of_mem _ ht)) b]
      cases splitLevel b <;> rfl

omit [ModalSys] in
/-- A split survives steps appended at the end. -/
theorem splitLevel_append_some : ∀ (b : List Step) {a q k : List Step} {s : Step},
    splitLevel a = some (q, s, k) → splitLevel (a ++ b) = some (q, s, k ++ b)
  | [], a, q, k, s, h => by rw [List.append_nil, List.append_nil]; exact h
  | t :: b, a, q, k, s, h => by
      have h' := splitLevel_snoc a t h
      have e := splitLevel_append_some b h'
      simpa using e

/-- An address of a world's `□` view splits at a `box` or `keep` step: never at `dia`. -/
theorem boxIn_ref_split {Γ : Ctx} [Γ.Flat] :
    ∀ {w : VarSymb} {T : VarType}, Γ.boxIn.ref w = some T →
      ∃ q s k, splitLevel w.path = some (q, s, k) ∧ s ≠ .dia
  | .root _, _, h => by cases h
  | .step v s, T, h => by
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ v hs] at h
        obtain ⟨U, hU, -⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨q, s', k, hq, hd⟩ := boxIn_ref_split hU
        exact ⟨q, s', k ++ [s], splitLevel_snoc v.path s hq, hd⟩
      · rw [Ctx.ref_step_nonproj _ v hs] at h
        obtain ⟨u, s', e, hu, -⟩ := boxIn_item h
        have hv : PPath v.path := by rw [(VarSymb.step.inj e).1]; exact hu
        refine ⟨v.path, s, [], ?_, fun hd => ?_⟩
        · change splitLevel (v.path ++ [s]) = _
          exact splitLevel_ppath hv (Bool.eq_false_iff.mpr hs) []
        · subst hd
          rw [boxIn_dia_none] at h
          cases h

/-- ⭐**Nothing else in a witness's content** in a flat world's `□` view: an item of the view
    splits at `box`/`keep`, and another witness is a different projection path of a `◇`-typed
    address, which has no projections. -/
theorem contentFree_boxIn {Γ : Ctx} [hf : Γ.Flat] {y : VarSymb} {X : VarType}
    (hy : Γ.boxIn.wit y = some X) : Γ.boxIn.ContentFree y := by
  have hyr := (Ctx.boxIn_wit.mp hy).2.2
  have hyp : PPath y.path := (hf.addr hyr).1
  intro w hw p q he
  have hpath := congrArg VarSymb.path he
  have hrt := congrArg VarSymb.rt he
  rw [VarSymb.ext_path, VarSymb.ext_path] at hpath
  rw [VarSymb.ext_rt, VarSymb.ext_rt] at hrt
  have hy' : splitLevel (w.path ++ p) = some (y.path, .dia, q) := by
    rw [hpath]
    exact splitLevel_ppath hyp rfl q
  rcases hw with ⟨T, hT⟩ | ⟨⟨Y, hY⟩, hne⟩
  · obtain ⟨q₀, s, k, hs, hsd⟩ := boxIn_ref_split hT
    rw [splitLevel_append_some p hs] at hy'
    simp only [Option.some.injEq, Prod.mk.injEq] at hy'
    exact hsd hy'.2.1
  · have hwr := (Ctx.boxIn_wit.mp hY).2.2
    have hwp : PPath w.path := (hf.addr hwr).1
    rw [splitLevel_ppath_append hwp] at hy'
    obtain ⟨⟨p₀, s, k⟩, hp, he'⟩ := Option.map_eq_some_iff.mp hy'
    simp only [Prod.mk.injEq] at he'
    obtain ⟨-, hp₀, -⟩ := splitLevel_spec p hp
    have hyw : y = w.ext p₀ := by
      rw [VarSymb.eq_root_ext y, VarSymb.eq_root_ext w, ← hrt, ← he'.1, VarSymb.ext_append]
    cases p₀ with
    | nil => exact hne (by rw [hyw]; rfl)
    | cons s₀ p₁ =>
        rw [hyw, Ctx.ref_ext_ppath Γ (s₀ :: p₁) w hp₀, hwr] at hyr
        have hs₀ : s₀.isStruct = true := hp₀ s₀ List.mem_cons_self
        have hst : (VarType.VTypeDia Y).step s₀ = none := by
          cases s₀ <;> first | rfl | exact absurd hs₀ (by decide)
        change ((VarType.VTypeDia Y).step s₀).bind _ = _ at hyr
        rw [hst] at hyr
        cases hyr

end GArrow

end V12M
