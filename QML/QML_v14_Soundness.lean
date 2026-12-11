import QML.QML_v14_Proof
import QML.QML_v14_SemSubst

/-!
# QML v14 — soundness of natural deduction on trees

⭐`Proof.sound`: in a full model (every term has a value, `Model.Full`), every environment that
fits the judgment's tree and satisfies its hypotheses satisfies its conclusion.  The hypotheses'
trees lie within the judgment's, which every rule keeps (premises only grow the tree, and `use`
checks it).  So a new branch or a new root is read by no hypothesis.

* weakening is a move along the identity (`sat_wk`);
* `∀`/`∃` at an entry: the substitution lemma (`sat_inst`); at a fresh root, `sat_instFresh`;
* `ν`-introduction: the new branch goes to any successor; `ν`-elimination: the move to `l` is an
  arrow of the frame, and the graft reads as the environment with the branch sent to `l`
  (`Env.along_nuE`, `sat_move`);
* `◇⁰`: opened contents are present (`Env.Fits.opened`), and presence opens.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Weakening and hypotheses -/

/-- A weakened formula means what it did. -/
theorem sat_wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') (φ : WFF σ Γ) (η : Env M) :
    sat η (φ.wk h) ↔ sat η φ :=
  sat_move h.moves φ ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Agreement on a tree, on a smaller one. -/
theorem Env.Agree.anti {L L' : Tree} {η η' : Env M} (h : Env.Agree L' η η') (hle : L.Le L') :
    Env.Agree L η η' :=
  h.mono (fun q hq => hle.sk.has q hq) (fun _ ⟨T, hr⟩ => ⟨T, hle.entry hr⟩)

/-- A fit to a tree, to a smaller one. -/
theorem Env.Fits.anti {η : Env M} {L L' : Tree} (h : η.Fits L') (hle : L.Le L') : η.Fits L :=
  ⟨fun p b hp hb => h.up p b (hle.sk.has _ hp) (hle.sk.has _ hb),
    fun r T hr => h.decl r T (hle.entry hr), fun y hy => h.opened y (hle.opened hy)⟩

/-- Hypotheses within a tree, in an agreeing environment. -/
theorem hyps_agree {H : List (Hyp σ)} {L : Tree} (hin : ∀ x ∈ H, x.1.tree.Le L) {η η' : Env M}
    (ag : Env.Agree L η η') (hH : ∀ x ∈ H, sat η x.2) : ∀ x ∈ H, sat η' x.2 := fun x hx =>
  (sat_agree x.2 (ag.anti (hin x hx))).mp (hH x hx)

theorem hyps_cons {H : List (Hyp σ)} {L L' : Tree} (hin : ∀ x ∈ H, x.1.tree.Le L) (hL : L.Le L')
    {y : Hyp σ} (hy : y.1.tree.Le L') : ∀ x ∈ y :: H, x.1.tree.Le L' := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact (hin x hx).trans hL

theorem sat_cons {H : List (Hyp σ)} {η : Env M} {y : Hyp σ} (hy : sat η y.2)
    (hH : ∀ x ∈ H, sat η x.2) : ∀ x ∈ y :: H, sat η x.2 := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hH x hx

/-! ## The fresh root -/

namespace Ctx

/-- The next free root of the focus. -/
abbrev newRoot (Γ : Ctx) : Root := ⟨Γ.focus, .free Γ.nextEntry⟩

theorem not_hasRoot_newRoot (Γ : Ctx) : ¬ Γ.tree.HasRoot Γ.newRoot := by
  rintro ⟨T, hT⟩
  obtain ⟨ℓ, hℓ⟩ := Γ.here
  change (Γ.tree.at Γ.focus).bind
    (fun ℓ => ℓ.entries[((Γ.tree.at Γ.focus).map (·.entries.length)).getD 0]?) = some T at hT
  rw [hℓ] at hT
  simp at hT

/-- The entries of a context with a new free root: the new one, or old ones. -/
theorem entry_addEntry_cases (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) {r : Root} {U : Ty}
    (h : (Γ.addEntry T hT).tree.entry r = some U) :
    (r = Γ.newRoot ∧ U = T) ∨ Γ.tree.entry r = some U := by
  rcases Tree.entry_modify h with h' | ⟨ℓ, hℓ, ep, hU⟩
  · exact Or.inr h'
  · obtain ⟨p, n⟩ := r
    simp only at ep
    subst ep
    have old : ℓ.entryOf n = some U → Γ.tree.entry ⟨Γ.focus, n⟩ = some U := fun h' => by
      rw [Tree.entry_eq]
      change (Γ.tree.at Γ.focus).bind (·.entryOf n) = some U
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
          change _ = (⟨Γ.focus, .free (((Γ.tree.at Γ.focus).map (·.entries.length)).getD 0)⟩ :
            Root)
          rw [hℓ]
          rfl

end Ctx

/-- The fresh root is no root of the tree. -/
theorem Env.agree_newRoot (η : Env M) (Γ : Ctx) (o : M.frame.Obj) :
    Env.Agree Γ.tree η (η.set Γ.newRoot o) :=
  ⟨fun _ _ => rfl, fun r hr =>
    (if_neg fun (e : r = Γ.newRoot) => Γ.not_hasRoot_newRoot (e ▸ hr)).symm⟩

/-- ⭐**A fresh root given an object of its type.** -/
theorem Env.Fits.addEntry {η : Env M} {Γ : Ctx} (h : η.Fits Γ.tree) (T : Ty)
    (hT : Γ.toView.WfTy T) (x : M.frame.Dom (η.world Γ.focus) (η.sem (η.world Γ.focus) T)) :
    (η.set Γ.newRoot ⟨_, _, x⟩).Fits (Γ.addEntry T hT).tree := by
  have ha := Env.agree_newRoot η Γ ⟨_, _, x⟩
  have h' := h.agree Γ.good ha
  have hs := (Tree.sk_modify (Layer.addE T) (fun _ => rfl) Γ.tree Γ.focus).2
  refine ⟨fun p b hp hb => h'.up p b (hs.has _ hp) (hs.has _ hb), fun r U hr => ?_,
    fun y hy => h'.opened y (Tree.opened_modify (f := Layer.addE T) (fun _ => rfl) hy)⟩
  rcases Ctx.entry_addEntry_cases Γ T hT hr with ⟨rfl, rfl⟩ | hr
  · have e : η.sem (η.world Γ.focus) U =
        (η.set Γ.newRoot ⟨_, _, x⟩).sem (η.world Γ.focus) U :=
      ha.sem (hT.supp Γ.good Γ.here)
    obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq rfl e x
    exact ⟨x', (if_pos rfl).trans (congrArg some hx')⟩
  · exact h'.decl r U hr

/-! ## Instantiation, semantically -/

/-- A term as an entry has the term's value. -/
theorem SubE.val_ent {η : Env M} {V : View} {T : Ty} (t : Term σ V T) :
    SubE.val η t.ent = Term.interp η t := rfl

/-- ⭐**Instantiation at an entry**: the slot gets the entry's value. -/
theorem sat_instE (hM : M.Full) {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} {η : Env M}
    (hη : η.Fits Γ.tree) (φ : WFF σ (Γ.bind T hT)) (e : SubE σ) (he : e.Fits Γ.tree Γ.focus T)
    {o : M.frame.Obj} (ho : SubE.val η e = some o) :
    sat η (φ.instE e he) ↔ sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o) φ := by
  unfold WFF.instE
  rw [sat_subst hM φ (Δ := Γ) _ hη]
  refine sat_agree φ ⟨fun _ _ => rfl, fun r _ => ?_⟩
  by_cases hr : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · subst hr
    have e₁ : (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).root ⟨Γ.focus, .bnd Γ.sd⟩ = some o := if_pos rfl
    rw [e₁]
    exact (congrArg (SubE.val η) (Subst.set_self Subst.id _ e)).trans ho
  · have e₁ : (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).root r = η.root r := if_neg hr
    rw [e₁]
    exact congrArg (SubE.val η) (Subst.set_ne (θ := Subst.id) (e := e) hr)

/-- ⭐**Instantiation at a term**: the slot gets the term's value. -/
theorem sat_inst (hM : M.Full) {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} {η : Env M}
    (hη : η.Fits Γ.tree) (φ : WFF σ (Γ.bind T hT)) (t : Term σ Γ.toView T)
    {o : M.frame.Obj} (ho : Term.interp η t = some o) :
    sat η (φ.inst t) ↔ sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o) φ :=
  sat_instE hM hη φ _ _ ((SubE.val_ent t).trans ho)

/-- ⭐**Instantiation at a fresh root** given an object: the slot gets the object. -/
theorem sat_instFresh (hM : M.Full) {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} {η : Env M}
    (hη : η.Fits Γ.tree) (φ : WFF σ (Γ.bind T hT))
    (x : M.frame.Dom (η.world Γ.focus) (η.sem (η.world Γ.focus) T)) :
    sat (η.set Γ.newRoot ⟨_, _, x⟩) φ.instFresh ↔ sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩) φ := by
  unfold WFF.instFresh
  rw [sat_subst hM φ (Δ := Γ.addEntry T hT) _ (hη.addEntry T hT x)]
  refine sat_agree φ ⟨fun _ _ => rfl, fun r hr => ?_⟩
  by_cases e : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · subst e
    have e₁ : (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩).root ⟨Γ.focus, .bnd Γ.sd⟩ =
        some ⟨_, _, x⟩ := if_pos rfl
    have e₂ : (η.set Γ.newRoot ⟨_, _, x⟩).root Γ.newRoot = some ⟨_, _, x⟩ := if_pos rfl
    rw [e₁]
    exact (congrArg (SubE.val _) (Subst.set_self Subst.id _ _)).trans e₂
  · have hr' := (Ctx.hasRoot_bind hr).resolve_left e
    have e₂ : r ≠ Γ.newRoot := fun h' => Γ.not_hasRoot_newRoot (h' ▸ hr')
    have e₁ : (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩).root r = η.root r := if_neg e
    have e₃ : (η.set Γ.newRoot ⟨_, _, x⟩).root r = η.root r := if_neg e₂
    rw [e₁, ← e₃]
    exact congrArg (SubE.val _) (Subst.set_ne (θ := Subst.id) e)

/-! ## `ν`-elimination -/

/-- ⭐**`ν`'s graft, read back**: the new branch sent to `l` is the environment with that branch
    at `l`'s world. -/
theorem Env.along_nuE (η : Env M) (Γ : Ctx) (m : Pos) (hm : Γ.tree.Has m) (l : Pos) :
    Env.Along (upd (fun p => p) (Γ.newAt m) l) (fun r => r.name) (Γ.nu m hm).tree.Has
      (Γ.nu m hm).tree.HasRoot (η.push (Γ.newAt m) (η.world l)) η := by
  refine ⟨fun q _ => ?_, fun r hr => ?_⟩
  · by_cases e : q = Γ.newAt m
    · subst e
      rw [upd_self]
      exact (if_pos rfl).symm
    · rw [upd_ne e]
      exact (if_neg e).symm
  · have e : r.pos ≠ Γ.newAt m := Γ.toView.ne_newAt (Tree.hasRoot_add hr).has m
    rw [upd_ne e]
    exact (if_neg e).symm

/-! ## Soundness -/

/-- ⭐**Soundness** (K), for full models. -/
theorem Proof.sound (hM : M.Full) {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ}
    (p : Proof σ Γ H φ) : ∀ η : Env M, η.Fits Γ.tree → (∀ x ∈ H, x.1.tree.Le Γ.tree) →
      (∀ x ∈ H, sat η x.2) → sat η φ := by
  induction p with
  | ax hm h =>
      intro η _ _ hH
      exact (sat_wk h _ η).mpr (hH _ hm)
  | @use Γ Γ' H H' h hin S φ _ ihS ih =>
      intro η hη hin' hH
      refine (sat_wk h _ η).mpr (ih η (hη.anti h.tree) (fun x hx => (hin x hx).tree)
        fun x hx => ?_)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      have hx' : x.1.In Γ' := (hin x hx).trans h.in
      exact (sat_wk _ _ η).mp (ihS i x hi hx' η hη hin' hH)
  | top_intro => intros; trivial
  | bot_elim hL φ _ ih =>
      intro η hη hin hH
      exact (ih η (hL ▸ hη) (fun x hx => hL ▸ hin x hx) hH).elim
  | and_intro _ _ ih₁ ih₂ =>
      intro η hη hin hH
      exact ⟨ih₁ η hη hin hH, ih₂ η hη hin hH⟩
  | and_elim1 _ ih => intro η hη hin hH; exact (ih η hη hin hH).1
  | and_elim2 _ ih => intro η hη hin hH; exact (ih η hη hin hH).2
  | or_intro1 ψ _ ih => intro η hη hin hH; exact Or.inl (ih η hη hin hH)
  | or_intro2 φ _ ih => intro η hη hin hH; exact Or.inr (ih η hη hin hH)
  | or_elim _ _ _ ih ih₁ ih₂ =>
      intro η hη hin hH
      rcases ih η hη hin hH with h | h
      · exact ih₁ η hη (hyps_cons hin (.refl _) (.refl _)) (sat_cons h hH)
      · exact ih₂ η hη (hyps_cons hin (.refl _) (.refl _)) (sat_cons h hH)
  | imp_intro _ ih =>
      intro η hη hin hH hφ
      exact ih η hη (hyps_cons hin (.refl _) (.refl _)) (sat_cons hφ hH)
  | imp_elim _ _ ih₁ ih₂ =>
      intro η hη hin hH
      exact ih₁ η hη hin hH (ih₂ η hη hin hH)
  | lem φ => intros; exact Classical.em _
  | @all_intro Γ H T hT φ _ ih =>
      intro η hη hin hH x
      have h1 := ih _ (hη.addEntry T hT x)
        (fun y hy => (hin y hy).trans (Γ.le_addEntry T hT))
        (hyps_agree hin (Env.agree_newRoot η Γ ⟨_, _, x⟩) hH)
      exact (sat_instFresh hM hη φ x).mp h1
  | @all_elim Γ H T hT φ t _ ih =>
      intro η hη hin hH
      obtain ⟨x, hx⟩ := SubE.val_typed hM hη (t.ent_fits (.refl _))
      exact (sat_inst hM hη φ t hx).mpr (ih η hη hin hH x)
  | @ex_intro Γ H T hT φ t _ ih =>
      intro η hη hin hH
      obtain ⟨x, hx⟩ := SubE.val_typed hM hη (t.ent_fits (.refl _))
      exact ⟨x, (sat_inst hM hη φ t hx).mp (ih η hη hin hH)⟩
  | @ex_elim Γ H T hT φ χ _ _ ih₁ ih₂ =>
      intro η hη hin hH
      obtain ⟨x, hx⟩ := ih₁ η hη hin hH
      have ag := Env.agree_newRoot η Γ ⟨_, _, x⟩
      have h2 := ih₂ _ (hη.addEntry T hT x)
        (hyps_cons (fun y hy => (hin y hy).trans (Γ.le_addEntry T hT)) (.refl _) (.refl _))
        (sat_cons ((sat_instFresh hM hη φ x).mpr hx) (hyps_agree hin ag hH))
      rw [sat_wk] at h2
      exact (sat_agree χ ag).mpr h2
  | eq_intro t =>
      intro η hη _ _
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hM _ _ t η hη)
      exact ⟨o, ho, ho⟩
  | @eq_elim Γ H φ s t _ _ ih₁ ih₂ =>
      intro η hη hin hH
      obtain ⟨o, hs, ht⟩ := ih₁ η hη hin hH
      exact (sat_inst hM hη φ t ht).mpr ((sat_inst hM hη φ s hs).mp (ih₂ η hη hin hH))
  | @nu_intro Γ H m hm φ _ ih =>
      intro η hη hin hH v hv
      exact ih _ (hη.push Γ.good hm false hv)
        (fun x hx => (hin x hx).trans (Tree.le_add (Γ.toView.not_has_bd m) false))
        (hyps_agree hin (Env.Agree.push_self η (Γ.toView.not_has_bd m) v) hH)
  | @nu_elim Γ H m hm φ l ha _ ih =>
      intro η hη hin hH
      rw [sat_move (Γ.nuE m hm ha) φ (Env.along_nuE η Γ m hm l)]
      exact ih η hη hin hH _ (hη.arrow ha)
  | goto_intro _ ih => intro η hη hin hH; exact ih η hη hin hH
  | goto_elim _ ih => intro η hη hin hH; exact ih η hη hin hH
  | @opn_intro Γ H y hy ho φ _ ih =>
      intro η hη hin hH
      exact ⟨hη.opened y ho, ih η (hη.openW (hη.opened y ho))
        (fun x hx => (hin x hx).trans (Tree.le_openW _ _)) hH⟩
  | @opn_elim Γ H y hy φ χ _ _ ih₁ ih₂ =>
      intro η hη hin hH
      obtain ⟨hy', hφ⟩ := ih₁ η hη hin hH
      have h2 := ih₂ η (hη.openW hy')
        (hyps_cons (fun x hx => (hin x hx).trans (Tree.le_openW _ _)) (.refl _) (.refl _))
        (sat_cons hφ hH)
      exact (sat_wk _ χ η).mp h2

end V14
