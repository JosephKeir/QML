import QML.QML_v12m_Shift
import QML.QML_v12m_ViewFresh

/-!
# QML v12m — up-freshness, `ret`'s well-formedness (docs §12.67, 3c)

`ret` reads a `□` view's items back at home: `u.box ↦ u.up back 0`, and a possible object's
content `y.dia ↦ (y.up back 0).dia`.  Its address map has to decide, at an address of the view,
which item it extends.  That is unique when no item's extension along an up-free path is declared
in the context itself: ⭐`Ctx.UpFresh`.  The views keep it (`UpFresh.boxIn`, `UpFresh.diaIn`, by
one argument on paths, `UpFresh.of_items`), and so does `⇑`'s view from its home
(`UpFresh.upFrom`), where an item's extension may pass an up step (a back entry `w.box.up back 0`
extends the `□`-view address `w.box`): hence up-free paths.

* `VarSymb.ext_append`, `ext_step`, `eq_root_ext` (moved here from `BSyntax`), `eq_of_rt_path`,
  ⭐`ext_eq_step_ext`: an address reached through a level step `t` and projections, met again.
* `VarSymb.upShift_ext`, `upUnshift_ext_none`, `lastUp`, `lastUp_ext`: the last up step.
* `Ctx.ItemAt`, ⭐`Ctx.UpFresh`, `Ctx.UpFreshH` (and every home), with the propagation lemmas.
-/

namespace V12M

variable [ModalSys]

/-! ## Reachable addresses decompose (moved from `CtxFin`, so that the proof library does not
    import finiteness) -/

/-- The number of constructors of a type. -/
def VarType.sz : VarType → ℕ
  | .Var => 1
  | .VTypeOne => 1
  | .VTypeProd A B => A.sz + B.sz + 1
  | .VTypeBox A => A.sz + 1
  | .VTypeDia A => A.sz + 1

omit [ModalSys] in
theorem VarSymb.step_ext (v : VarSymb) (s : Step) :
    ∀ p : List Step, (v.ext p).step s = v.ext (p ++ [s]) := by
  intro p
  induction p generalizing v with
  | nil => rfl
  | cons t p ih => exact ih (.step v t)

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

end Ctx


theorem VarSymb.lastProj_upShift_of {v : VarSymb} (h : v.lastProj = false) :
    v.upShift.lastProj = false := by
  cases v with
  | root => exact h
  | step u st =>
      change st.upShift.isStruct = false
      rw [Step.isStruct_upShift]
      exact h


/-! ## Addresses as paths -/

namespace VarSymb

omit [ModalSys]

theorem ext_append : ∀ (v : VarSymb) (p q : List Step), v.ext (p ++ q) = (v.ext p).ext q
  | _, [], _ => rfl
  | v, s :: p, q => ext_append (.step v s) p q

theorem ext_nil (v : VarSymb) : v.ext [] = v := rfl

theorem ext_step (v : VarSymb) (p : List Step) (s : Step) :
    v.ext (p ++ [s]) = .step (v.ext p) s :=
  ext_append v p [s]

/-- An address is its root followed by its path. -/
theorem eq_root_ext : ∀ v : VarSymb, v = (VarSymb.root v.rt).ext v.path
  | .root _ => rfl
  | .step v s => by
      change VarSymb.step v s = (VarSymb.root v.rt).ext (v.path ++ [s])
      rw [ext_step, ← eq_root_ext v]

/-- Addresses with the same root and path are equal. -/
theorem eq_of_rt_path {v w : VarSymb} (hr : v.rt = w.rt) (hp : v.path = w.path) : v = w := by
  rw [eq_root_ext v, eq_root_ext w, hr, hp]

/-- ⭐**An address reached through a step `t` and then `π'`, met again as `X.ext α`**: either `t`
    is a step of `α`, and what it was taken from is `X` extended by what comes before it in `α`,
    or `α` is a tail of `π'`. -/
theorem ext_eq_step_ext {X Y : VarSymb} {t : Step} {α π' : List Step}
    (h : (VarSymb.step Y t).ext π' = X.ext α) :
    (∃ α₁ α₂, α = α₁ ++ t :: α₂ ∧ Y = X.ext α₁) ∨ (∃ β, π' = β ++ α) := by
  have hr : Y.rt = X.rt := by
    have := congrArg VarSymb.rt h
    rwa [ext_rt, ext_rt] at this
  have hp : (Y.path ++ [t]) ++ π' = X.path ++ α := by
    have := congrArg VarSymb.path h
    rwa [ext_path, ext_path] at this
  rcases List.append_eq_append_iff.mp hp with ⟨a', h₁, h₂⟩ | ⟨c', h₁, h₂⟩
  · exact .inr ⟨a', h₂⟩
  · rcases List.eq_nil_or_concat c' with rfl | ⟨c'', t', rfl⟩
    · exact .inr ⟨[], by simp [h₂]⟩
    · rw [List.concat_eq_append] at h₁ h₂
      rw [← List.append_assoc] at h₁
      obtain ⟨h₃, h₄⟩ := List.append_inj' h₁ rfl
      have ht : t = t' := by simpa using h₄
      subst ht
      refine .inl ⟨c'', π', by rw [h₂]; simp, eq_of_rt_path (by rw [ext_rt, hr]) ?_⟩
      rw [ext_path, h₃]

end VarSymb

/-! ## Shifting and the last up step -/

omit [ModalSys] in
theorem Step.upShift_of_ne_up {s : Step} (h : ∀ k i, s ≠ .up k i) : s.upShift = s := by
  cases s with
  | up k i => exact absurd rfl (h k i)
  | _ => rfl

namespace VarSymb

omit [ModalSys]

/-- Shifting commutes with extension along an up-free path. -/
theorem upShift_ext : ∀ (v : VarSymb) {p : List Step}, Step.UpFree p →
    (v.ext p).upShift = v.upShift.ext p
  | _, [], _ => rfl
  | v, s :: p, hp => by
      change ((VarSymb.step v s).ext p).upShift = (VarSymb.step v.upShift s).ext p
      rw [upShift_ext (.step v s) hp.tail]
      change (VarSymb.step v.upShift s.upShift).ext p = _
      rw [Step.upShift_of_ne_up hp.head]

/-- An address with an index-0 up step stays one under extension. -/
theorem upUnshift_ext_none : ∀ {v : VarSymb} (p : List Step), v.upUnshift = none →
    (v.ext p).upUnshift = none
  | _, [], h => h
  | v, s :: p, h => upUnshift_ext_none (v := .step v s) p (by simp only [upUnshift, h]; rfl)

/-- B's back entry has no unshifted form. -/
theorem upUnshift_back (n : VarSymb) (p : List Step) :
    ((VarSymb.step n (.up .back 0)).ext p).upUnshift = none :=
  upUnshift_ext_none p (by simp only [upUnshift, Step.upUnshift]; cases n.upUnshift <;> rfl)

/-- A shifted address has its unshifted form. -/
theorem upUnshift_upShift_ext [ModalSys] (v : VarSymb) {p : List Step} (hp : Step.UpFree p) :
    (v.upShift.ext p).upUnshift = some (v.ext p) := by
  rw [← upShift_ext v hp, upUnshift_upShift]

/-- The last up step of an address: what it is taken from, its kind and index, and the up-free
    path after it. -/
def lastUp : VarSymb → Option (VarSymb × UpKind × ℕ × List Step)
  | root _ => none
  | step v s =>
      match s with
      | .up k i => some (v, k, i, [])
      | s => (lastUp v).map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2 ++ [s])

theorem lastUp_ext : ∀ {v : VarSymb} {n : VarSymb} {k : UpKind} {i : ℕ} {p₀ : List Step}
    (p : List Step), v.lastUp = some (n, k, i, p₀) → Step.UpFree p →
    (v.ext p).lastUp = some (n, k, i, p₀ ++ p)
  | _, _, _, _, _, [], h, _ => by rw [List.append_nil]; exact h
  | v, n, k, i, p₀, s :: p, h, hp => by
      have h' : (VarSymb.step v s).lastUp = some (n, k, i, p₀ ++ [s]) := by
        cases s with
        | up k' i' => exact absurd rfl (hp.head k' i')
        | _ => simp [lastUp, h]
      rw [show p₀ ++ s :: p = (p₀ ++ [s]) ++ p by simp]
      exact lastUp_ext p h' hp.tail

/-- ⭐The last up step of `n.up k i` followed by an up-free path. -/
theorem lastUp_up (n : VarSymb) (k : UpKind) (i : ℕ) {p : List Step} (hp : Step.UpFree p) :
    ((VarSymb.step n (.up k i)).ext p).lastUp = some (n, k, i, p) := by
  simpa using lastUp_ext (v := VarSymb.step n (.up k i)) p rfl hp

end VarSymb

/-! ## Up-freshness -/

namespace Ctx

/-- `Y` is reached at the type the step `t` enters: `Y : □A` for `t = box`, `Y : ◇X` for
    `t = dia`. -/
def ItemAt (Δ : Ctx) (Y : VarSymb) : Step → Prop
  | .box => ∃ A, Δ.ref Y = some (.VTypeBox A)
  | .dia => ∃ X, Δ.ref Y = some (.VTypeDia X)
  | _ => False

theorem ItemAt.ref {Δ : Ctx} {Y : VarSymb} {t : Step} (h : Δ.ItemAt Y t) :
    ∃ T, Δ.ref Y = some T := by
  cases t <;> first | exact h.elim | (obtain ⟨A, hA⟩ := h; exact ⟨_, hA⟩)

theorem ItemAt.step {Δ : Ctx} {Y : VarSymb} {t : Step} (h : Δ.ItemAt Y t) :
    t = .box ∨ t = .dia := by
  cases t <;> first | exact h.elim | exact .inl rfl | exact .inr rfl

/-- ⭐**Up-freshness** (docs §12.67, 3c): no item a `□` or `◇` view would show — `u.box` for
    `u : □A`, `y.dia` for `y : ◇X` — has an extension along an up-free path declared in the
    context.  What makes `ret`'s address map unique. -/
def UpFresh (Δ : Ctx) : Prop :=
  ∀ (Y : VarSymb) (t : Step) (q : List Step) (T : VarType), Δ.ItemAt Y t → Step.UpFree q →
    Δ.ref ((VarSymb.step Y t).ext q) = some T → False

/-- ⭐**Up-freshness at a context and every home above it.** -/
def UpFreshH : Ctx → Prop
  | ⟨ty, wit, wd, ac, none, lk⟩ => UpFresh ⟨ty, wit, wd, ac, none, lk⟩
  | ⟨ty, wit, wd, ac, some H, lk⟩ => UpFresh ⟨ty, wit, wd, ac, some H, lk⟩ ∧ UpFreshH H
termination_by structural H => H

theorem UpFreshH.self {Δ : Ctx} (h : Δ.UpFreshH) : Δ.UpFresh := by
  rcases Δ with ⟨_, _, _, _, _ | _, _⟩
  · exact h
  · exact h.1

theorem UpFreshH.home {Δ H : Ctx} (h : Δ.UpFreshH) (hH : Δ.home = some H) : H.UpFreshH := by
  rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · cases hH
  · cases hH
    exact h.2

theorem UpFreshH.mk {Δ : Ctx} (h : Δ.UpFresh) (hH : ∀ H, Δ.home = some H → H.UpFreshH) :
    Δ.UpFreshH := by
  rcases Δ with ⟨_, _, _, _, _ | H', _⟩
  · exact h
  · exact ⟨h, hH H' rfl⟩

/-- ⭐**A view keeps up-freshness** when every address it reaches is an item of the context
    followed by projections. -/
theorem UpFresh.of_items {Δ Δ' : Ctx} (h : Δ.UpFresh)
    (hv : ∀ v T, Δ'.ref v = some T → ∃ Y t π, v = (VarSymb.step Y t).ext π ∧
      (∀ s ∈ π, s.isStruct = true) ∧ Δ.ItemAt Y t) :
    Δ'.UpFresh := by
  intro u t q T hu hq hT
  obtain ⟨U, hU⟩ := hu.ref
  obtain ⟨Y₀, t₀, π, rfl, hπ, hY₀⟩ := hv u U hU
  obtain ⟨Y₁, t₁, π', he, hπ', hY₁⟩ := hv _ T hT
  have he' : (VarSymb.step Y₁ t₁).ext π' = (VarSymb.step Y₀ t₀).ext (π ++ t :: q) := by
    rw [VarSymb.ext_append]; exact he.symm
  have hfree : Step.UpFree (π ++ t :: q) :=
    Step.UpFree.append (fun k i hm => by cases hπ _ hm) (Step.UpFree.cons (by
      rcases hu.step with rfl | rfl <;> exact fun _ _ e => nomatch e) hq)
  rcases VarSymb.ext_eq_step_ext he' with ⟨α₁, α₂, hα, rfl⟩ | ⟨β, hβ⟩
  · obtain ⟨T₁, hT₁⟩ := hY₁.ref
    exact h Y₀ t₀ α₁ T₁ hY₀ (Step.UpFree.of_append_left (hα ▸ hfree)) hT₁
  · have := hπ' t (by rw [hβ]; simp)
    rcases hu.step with rfl | rfl <;> cases this

/-- A declaration of the `□` view without 4 is an item `u.box`. -/
theorem boxIn_decl {Δ : Ctx} (hF : ModalSys.Four = false) {d : VarSymb} {U : VarType}
    (hd : Δ.boxIn d = some U) : ∃ Y t, d = VarSymb.step Y t ∧ Δ.ItemAt Y t := by
  match d, hd with
  | .step u .box, hd => exact ⟨u, .box, rfl, _, (boxIn_box hd).2⟩
  | .step u .keep, hd =>
      exfalso
      change (if ModalSys.Four then _ else none) = some U at hd
      rw [hF] at hd
      cases hd
  | .root _, hd => cases hd
  | .step _ .fst, hd => cases hd
  | .step _ .snd, hd => cases hd
  | .step _ .dia, hd => cases hd
  | .step _ .here, hd => cases hd
  | .step _ .at, hd => cases hd
  | .step _ (.up _ _), hd => cases hd

/-- The addresses the `□` view reaches without 4: items `u.box` followed by projections. -/
theorem boxIn_items {Δ : Ctx} (hF : ModalSys.Four = false) {v : VarSymb} {T : VarType}
    (h : Δ.boxIn.ref v = some T) : ∃ Y t π, v = (VarSymb.step Y t).ext π ∧
      (∀ s ∈ π, s.isStruct = true) ∧ Δ.ItemAt Y t := by
  obtain ⟨d, U, hd, π, rfl, -, hπ⟩ := ref_decomp _ v h
  obtain ⟨Y, t, rfl, hY⟩ := boxIn_decl hF hd
  exact ⟨Y, t, π, rfl, hπ, hY⟩

/-- ⭐**The `□` view is up-fresh** (4 off). -/
theorem UpFresh.boxIn {Δ : Ctx} (hF : ModalSys.Four = false) (h : Δ.UpFresh) :
    Δ.boxIn.UpFresh :=
  h.of_items fun _ _ hv => boxIn_items hF hv

/-- ⭐**The `◇_x` view is up-fresh** (4 off). -/
theorem UpFresh.diaIn {Δ : Ctx} (hF : ModalSys.Four = false) (h : Δ.UpFresh) (x : VarSymb) :
    (Δ.diaIn x).UpFresh := by
  refine h.of_items fun v T hv => ?_
  obtain ⟨d, U, hd, π, rfl, -, hπ⟩ := ref_decomp _ v hv
  have fin : Δ.boxIn d = some U → ∃ Y t π', d.ext π = (VarSymb.step Y t).ext π' ∧
      (∀ s ∈ π', s.isStruct = true) ∧ Δ.ItemAt Y t := fun hd' => by
    obtain ⟨Y, t, rfl, hY⟩ := boxIn_decl hF hd'
    exact ⟨Y, t, π, rfl, hπ, hY⟩
  match d, hd with
  | .root _, hd => exact fin hd
  | .step _ .fst, hd => exact fin hd
  | .step _ .snd, hd => exact fin hd
  | .step _ .box, hd => exact fin hd
  | .step _ .here, hd => exact fin hd
  | .step _ .keep, hd => exact fin hd
  | .step _ (.up _ _), hd => exact fin hd
  | .step u .dia, hd =>
          obtain ⟨-, rfl, hu⟩ := diaIn_dia hd
          cases hx : Δ.ref u with
          | none => rw [hx] at hu; cases hu
          | some X =>
              rw [hx] at hu
              cases X <;> first | (cases hu; done) | exact ⟨u, .dia, π, rfl, hπ, _, hx⟩
  | .step u .at, hd =>
          exfalso
          have := (diaIn_at hd).1
          rw [ModalSys.keepOpt_false_of_keepOnly (by simp [ModalSys.keepOnly, hF])] at this
          cases this

/-- The up view's declarations reached along projections: a home address one level out, or a
    back entry followed by projections. -/
theorem upFrom_ref_cases {Δ H : Ctx} {v : VarSymb} {T : VarType}
    (h : (Δ.upFrom H).ref v = some T) :
    (∃ v' : VarSymb, v = v'.upShift) ∨
      (∃ n π, v = (VarSymb.step n (.up .back 0)).ext π ∧ ∀ s ∈ π, s.isStruct = true) := by
  obtain ⟨d, U, hd, π, rfl, -, hπ⟩ := ref_decomp _ v h
  rcases upFrom_cases hd with ⟨d', rfl, -⟩ | ⟨n, rfl, -⟩
  · exact .inl ⟨d'.ext π, (VarSymb.upShift_ext d' fun k i hm => by cases hπ _ hm).symm⟩
  · exact .inr ⟨n, π, rfl, hπ⟩

/-- The up view reaches the home's types at its addresses one level out. -/
theorem upFrom_ref_upShift (Γ H : Ctx) : ∀ v : VarSymb, (Γ.upFrom H).ref v.upShift = H.ref v
  | .root r => upFrom_upShift Γ H (.root r)
  | .step v st => by
      by_cases hs : st.isStruct = true
      · cases st with
        | fst =>
            change (Γ.upFrom H).ref (.step v.upShift .fst) = _
            rw [ref_step_proj _ _ rfl, ref_step_proj _ _ rfl, upFrom_ref_upShift Γ H v]
        | snd =>
            change (Γ.upFrom H).ref (.step v.upShift .snd) = _
            rw [ref_step_proj _ _ rfl, ref_step_proj _ _ rfl, upFrom_ref_upShift Γ H v]
        | here =>
            change (Γ.upFrom H).ref (.step v.upShift .here) = _
            rw [ref_step_proj _ _ rfl, ref_step_proj _ _ rfl, upFrom_ref_upShift Γ H v]
        | _ => cases hs
      · change (Γ.upFrom H).ref (.step v.upShift st.upShift) = _
        rw [ref_step_nonproj _ _ (by rwa [Step.isStruct_upShift]), ref_step_nonproj _ _ hs]
        exact upFrom_upShift Γ H (.step v st)

theorem itemAt_upShift {Δ H : Ctx} {v : VarSymb} {t : Step}
    (h : (Δ.upFrom H).ItemAt v.upShift t) : H.ItemAt v t := by
  cases t <;> (simp only [ItemAt, upFrom_ref_upShift] at h ⊢; try exact h)

/-- ⭐**`⇑`'s view is up-fresh when its home is.**  A home item's extension is the home's, shifted;
    a back entry's extension passes no further up step, so it ends in projections. -/
theorem UpFresh.upFrom {Δ H : Ctx} (h : H.UpFresh) : (Δ.upFrom H).UpFresh := by
  intro u t q T hu hq hT
  have htn : ∀ k i, t ≠ .up k i := by
    rcases hu.step with rfl | rfl <;> exact fun _ _ e => nomatch e
  obtain ⟨U, hU⟩ := hu.ref
  rcases upFrom_ref_cases hU with ⟨u', rfl⟩ | ⟨n, π, rfl, hπ⟩
  · have hq' : Step.UpFree (t :: q) := Step.UpFree.cons htn hq
    have e : (VarSymb.step u'.upShift t).ext q = ((VarSymb.step u' t).ext q).upShift :=
      (VarSymb.upShift_ext u' hq').symm
    rw [e, upFrom_ref_upShift] at hT
    exact h u' t q T (itemAt_upShift hu) hq hT
  · have hfree : Step.UpFree (π ++ t :: q) :=
      Step.UpFree.append (fun k i hm => by cases hπ _ hm) (Step.UpFree.cons htn hq)
    rw [show (VarSymb.step ((VarSymb.step n (.up .back 0)).ext π) t).ext q =
      (VarSymb.step n (.up .back 0)).ext (π ++ t :: q) by rw [VarSymb.ext_append]; rfl] at hT
    rcases upFrom_ref_cases hT with ⟨v', hv'⟩ | ⟨n', π', hv', hπ'⟩
    · have h₁ := VarSymb.upUnshift_back n (π ++ t :: q)
      rw [hv', VarSymb.upUnshift_upShift] at h₁
      cases h₁
    · have h₁ := VarSymb.lastUp_up n .back 0 hfree
      rw [hv', VarSymb.lastUp_up n' .back 0 (fun k i hm => by cases hπ' _ hm)] at h₁
      simp only [Option.some.injEq, Prod.mk.injEq] at h₁
      have := hπ' t (by rw [h₁.2.2.2]; simp)
      rcases hu.step with rfl | rfl <;> cases this

end Ctx

end V12M
