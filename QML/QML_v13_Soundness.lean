import QML.QML_v13_Proof
import QML.QML_v13_SemEqH

/-!
# QML v13 — soundness of natural deduction on trees

⭐`Proof.sound`: in a structure where every term has a value (`Model.Full`), every environment that
fits the judgment's tree and satisfies its hypotheses satisfies its conclusion.  The hypotheses'
trees lie within the judgment's, which every rule keeps (premises only grow the tree, and `use`
checks it). So a new branch or a new root is read by no hypothesis.

* `□`-introduction: the new branch goes to any successor;
* `□`-elimination: the move is an arrow of the frame, and `□`'s body, grafted at its end, reads as
  the environment itself (`Env.pull_upd`, `sat_move`);
* `use`: weakening, with the supplied proofs sound by induction;
* the strong laws (`Cover.sound`): read off the model's laws along the move;
* D: seriality.

`Model.one` is a model for every choice of axioms, so the calculus is consistent
(`Proof.consistent`).
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Values of addresses and of the strong laws' terms -/

theorem Model.stepObj_dia_isSome {v w : M.frame.W} {A : VarType} (q : M.frame.Pos A w) (l : Pos) :
    (M.stepObj v ⟨w, .VTypeDia A, q⟩ (.dia l)).isSome ↔ M.posExt q v := by
  by_cases h : M.posExt q v
  · rw [M.stepObj_dia_pos q h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [M.stepObj_dia_neg q h]; simp [h]

/-- An environment and itself pushed at a position not in the tree. -/
theorem Env.agree_push_fresh {L : Tree} (η : Env M) {p : Pos} (hp : ¬ L.Has p) (v : M.frame.W) :
    Env.Agree L η (η.push p v) :=
  ⟨fun q hq => (if_neg fun e => hp (by rw [← e]; exact hq)).symm,
    fun r hr => (if_neg fun e => hp (by rw [← e]; exact hr.has)).symm⟩

/-- An environment and itself with a root set that the tree does not type. -/
theorem Env.agree_set_fresh {L : Tree} (η : Env M) {r₀ : Root} (hr : ¬ L.Typed r₀)
    (o : M.frame.Obj) : Env.Agree L η (η.set r₀ o) :=
  ⟨fun _ _ => rfl, fun r hr' => (if_neg fun e => hr (by rw [← e]; exact hr')).symm⟩

theorem Env.pull_id (η : Env M) : η.pull (fun p => p) = η := rfl

theorem Env.push_self (η : Env M) (p : Pos) (v : M.frame.W) : (η.push p v).world p = v := if_pos rfl

/-- An address of a tree, after a position not in it is sent somewhere. -/
theorem Env.get_push_fresh {L : Tree} (η : Env M) {p : Pos} (hp : ¬ L.Has p) (v : M.frame.W)
    {w : VarSymb} {T : VarType} (h : L.Ref w T) : (η.push p v).get w = η.get w :=
  (Env.get_agree_ref (Env.agree_push_fresh η hp v) h).symm

/-- An address of a view, after a new branch is sent somewhere. -/
theorem Env.get_push_old {V : View} (η : Env M) (v : M.frame.W) {w : VarSymb} {T : VarType}
    (h : V.tree.Ref w T) : (η.push V.new v).get w = η.get w :=
  (Env.get_agree_ref (Env.agree_push_fresh η V.not_has_new v) h).symm

/-- ⭐**An η-expanded address's value is the address's object.** -/
theorem Term.interp_eta {η : Env M} : ∀ (T : VarType) {V : View} (_ : η.Fits V.tree) (w : VarSymb)
    (hw : V.Ty w T), Term.interp η (Term.eta (σ := σ) T w hw) = η.get w
  | .Var, _, _, _, _ => rfl
  | .VTypeOne, V, hη, w, hw => by
      obtain ⟨x, hx⟩ := (hη.get w).1 _ hw.2
      rw [hx]
      simp only [Term.eta, Term.interp]
      rw [← hw.1]
      rfl
  | .VTypeProd A B, V, hη, w, hw => by
      obtain ⟨x, hx⟩ := (hη.get w).1 _ hw.2
      have h₁ : η.get (.step w .fst) = some ⟨η.world w.pos, A, x.1⟩ := by
        rw [Env.get_step, hx]; rfl
      have h₂ : η.get (.step w .snd) = some ⟨η.world w.pos, B, x.2⟩ := by
        rw [Env.get_step, hx]; rfl
      simp only [Term.eta]
      rw [Term.interp_pair ((Term.interp_eta A hη _ _).trans h₁)
        ((Term.interp_eta B hη _ _).trans h₂), hx]
      rfl
  | .VTypeBox A, V, hη, w, hw => by
      obtain ⟨n, hn⟩ := (hη.get w).1 _ hw.2
      rw [hn]
      simp only [Term.eta, Term.interp]
      rw [← hw.1]
      refine Model.boxVal_eq n fun v hv => ?_
      rw [Term.interp_eta A (hη.push true (hw.1 ▸ hv)), Env.get_step,
        ← Env.get_agree_ref (Env.agree_push_fresh η V.not_has_new v) hw.2, hn, Option.bind_some]
      change M.stepObj ((η.push V.new v).world V.new) _ _ = _
      rw [Env.push_self]
      exact M.stepObj_box n hv
  | .VTypeDia A, V, hη, w, hw => by
      obtain ⟨q, hq⟩ := (hη.get w).1 _ hw.2
      have hg : ∀ v, (η.push V.new v).get (.step w (.dia V.new)) =
          M.stepObj v ⟨_, .VTypeDia A, q⟩ (.dia V.new) := fun v => by
        rw [Env.get_step, ← Env.get_agree_ref (Env.agree_push_fresh η V.not_has_new v) hw.2, hq,
          Option.bind_some]
        change M.stepObj ((η.push V.new v).world V.new) _ _ = _
        rw [Env.push_self]
      rw [hq]
      simp only [Term.eta, Term.interp]
      rw [← hw.1]
      refine Model.diaVal_eq q (fun v => ?_) fun v hv => ?_
      · rw [hg, Model.stepObj_dia_isSome]
        exact ⟨fun h => ⟨M.posExt_R q h, h⟩, fun h => h.2⟩
      · have hs : ((η.push V.new v).get (.step w (.dia V.new))).isSome := by
          rw [hg, Model.stepObj_dia_isSome]; exact hv
        rw [Term.interp_eta A ((hη.push true (hw.1 ▸ M.posExt_R q hv)).openW _ hs), hg,
          M.stepObj_dia_pos q hv]

/-- ⭐**Instantiation**, semantically: the slot gets the term's value. -/
theorem sat_inst (hM : M.Full) {Γ : Ctx} {T : VarType} {η : Env M} (hη : η.Fits Γ.tree)
    (φ : WFF σ (Γ.bind T)) (t : Term σ Γ.toView T) {x : M.frame.Dom T (η.world Γ.focus)}
    (ht : Term.interp η t = some ⟨_, T, x⟩) :
    sat η (φ.inst t) ↔ sat (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, T, x⟩) φ := by
  unfold WFF.inst
  rw [sat_subst hM φ _ hη]
  refine sat_agree φ ⟨fun _ _ => rfl, fun r _ => ?_⟩
  simp only [Subst.env, Env.set, Subst.inst]
  by_cases e : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · rw [e, Subst.set_self, if_pos rfl]
    exact ht
  · rw [Subst.set_ne e, if_neg e]
    rfl

/-- ⭐**Instantiation at a walk node**, semantically: the slot gets the term's value. -/
theorem sat_instAt (hM : M.Full) {Γ : Ctx} {i : ℕ} {T : VarType} {η : Env M}
    (hη : η.Fits Γ.tree) (φ : WFF σ (Γ.bindAt i T))
    (t : Term σ (Γ.toView.at (Γ.node i) (Γ.has_node i)) T) {x : M.frame.Dom T (η.world (Γ.node i))}
    (ht : Term.interp η t = some ⟨_, T, x⟩) :
    sat η (φ.instAt t) ↔ sat (η.set ⟨Γ.node i, .bnd Γ.sd⟩ ⟨_, T, x⟩) φ := by
  unfold WFF.instAt
  rw [sat_subst hM φ _ hη]
  refine sat_agree φ ⟨fun _ _ => rfl, fun r _ => ?_⟩
  simp only [Subst.env, Env.set, Subst.instAt]
  by_cases e : r = ⟨Γ.node i, .bnd Γ.sd⟩
  · rw [e, Subst.set_self, if_pos rfl]
    exact ht
  · rw [Subst.set_ne e, if_neg e]
    rfl

/-- ⭐**The value of a necessary object read one move on**: the necessary object of the focus with
    `o`'s values. -/
theorem Term.interp_liftB {η : Env M} {V : View} (hη : η.Fits V.tree) {o : VarSymb} {A : VarType}
    (ho : V.tree.Ref o (.VTypeBox A)) (ha : (V.push true).tree.Arrow o.pos V.new)
    {m : M.frame.Nec A (η.world o.pos)} (hm : η.get o = some ⟨_, .VTypeBox A, m⟩)
    (X : M.frame.Nec A (η.world V.focus))
    (hX : ∀ v (hv : M.frame.R (η.world V.focus) v) (h' : M.frame.R (η.world o.pos) v),
      M.necEval X v hv = M.necEval m v h') :
    Term.interp η (Term.liftB (σ := σ) o ho ha) = some ⟨_, .VTypeBox A, X⟩ := by
  simp only [Term.liftB, Term.interp]
  refine Model.boxVal_eq _ fun v hv => ?_
  have hp := hη.push true hv
  have h' : M.frame.R (η.world o.pos) v := by
    have := hp.arrow ha
    simp only [Env.push, if_neg (V.ne_new ho.all.pos)] at this
    exact this
  rw [Term.interp_eta A hp, Env.get_step,
    ← Env.get_agree_ref (Env.agree_push_fresh η V.not_has_new v) ho, hm, Option.bind_some,
    hX v hv h']
  change M.stepObj ((η.push V.new v).world V.new) _ _ = _
  rw [Env.push_self]
  exact M.stepObj_box m _

/-- ⭐**The value of a possible object read one move on**: the possible object of the focus with
    `o`'s extent and contents among the focus's successors. -/
theorem Term.interp_liftD {η : Env M} {V : View} (hη : η.Fits V.tree) {o : VarSymb} {A : VarType}
    (ho : V.tree.Ref o (.VTypeDia A)) (ha : (V.push true).tree.Arrow o.pos V.new)
    {q : M.frame.Pos A (η.world o.pos)} (hq : η.get o = some ⟨_, .VTypeDia A, q⟩)
    (X : M.frame.Pos A (η.world V.focus))
    (hXe : ∀ v, M.posExt X v ↔ M.frame.R (η.world V.focus) v ∧ M.posExt q v)
    (hXv : ∀ v hv hv', M.posVal X v hv = M.posVal q v hv') :
    Term.interp η (Term.liftD (σ := σ) o ho ha) = some ⟨_, .VTypeDia A, X⟩ := by
  have hg : ∀ v, (η.push V.new v).get (.step o (.dia V.new)) =
      M.stepObj v ⟨_, .VTypeDia A, q⟩ (.dia V.new) := fun v => by
    rw [Env.get_step, ← Env.get_agree_ref (Env.agree_push_fresh η V.not_has_new v) ho, hq,
      Option.bind_some]
    change M.stepObj ((η.push V.new v).world V.new) _ _ = _
    rw [Env.push_self]
  simp only [Term.liftD, Term.interp]
  refine Model.diaVal_eq (M := M) _ (fun v => ?_) fun v hv => ?_
  · rw [hg, Model.stepObj_dia_isSome]
    exact hXe v
  · obtain ⟨hRv, hv'⟩ := (hXe v).mp hv
    have hs : ((η.push V.new v).get (.step o (.dia V.new))).isSome := by
      rw [hg, Model.stepObj_dia_isSome]; exact hv'
    rw [Term.interp_eta A ((hη.push true hRv).openW _ hs), hg, M.stepObj_dia_pos q hv',
      hXv v hv hv']

/-! ## The strong laws -/

theorem ModalSys.onto.world {t b : Bool} {p q : Pos} (h : ModalSys.onto t b p q) (η : Env M) :
    ModalSys.onto t b (η.world p) (η.world q) :=
  h.imp_left fun h => ⟨h.1, h.2.1, congrArg η.world h.2.2⟩

/-- ⭐**The strong laws hold**: some object of the focus, given to the fresh root, is one that `n`
    comes from. -/
theorem Cover.sound (hM : M.Full) {Γ : Ctx} {q : Pos} {T U : VarType}
    (c : Cover Γ.tree Γ.focus q T U) (hq : Γ.tree.Has q) (n : Term σ (Γ.toView.at q hq) U)
    {η : Env M} (hη : η.Fits Γ.tree) : ∃ x : M.frame.Dom T (η.world Γ.focus),
      sat (η.set Γ.newRoot ⟨_, T, x⟩) (c.fact hq n).2 := by
  obtain ⟨a, ha⟩ := Term.interp_typed hM (V := Γ.toView.at q hq) hη n
  have key : ∀ x : M.frame.Dom T (η.world Γ.focus),
      (η.set Γ.newRoot ⟨_, T, x⟩).Fits (Γ.addEntry (.decl T)).tree ∧
      (η.set Γ.newRoot ⟨_, T, x⟩).get (.root Γ.newRoot) = some ⟨_, T, x⟩ ∧
      ∀ (V' : View) (h : (Γ.toView.at q hq).Le V'),
        Term.interp (η.set Γ.newRoot ⟨_, T, x⟩) (Term.mono h n) = some ⟨_, U, a⟩ := fun x =>
    ⟨hη.addEntry x, if_pos rfl, fun V' h => by
      rw [Term.interp_mono, ← ha]
      exact (Term.interp_agree (V := Γ.toView.at q hq)
        (Env.agree_set_fresh η Γ.not_typed_newRoot _) n).symm⟩
  have hfit : ∀ x : M.frame.Dom T (η.world Γ.focus), (η.set Γ.newRoot ⟨_, T, x⟩).Fits
      ((Γ.addEntry (.decl T)).lone q ((Γ.le_addEntry (.decl T)).view.tree.sk.has q hq)).tree :=
    fun x => (key x).1
  simp only [Cover.fact]
  cases c with
  | box hs ha' A =>
      obtain ⟨m, hm⟩ := M.boxOnto (hs.world η) (hη.arrow ha') a
      obtain ⟨-, hg, hn⟩ := key m
      refine ⟨m, (sat_eqH hM U (hfit m) _ _).mpr ?_⟩
      rw [Term.interp_eta _ (hfit m), hn, Env.get_step, hg, Option.bind_some, ← hm]
      exact M.stepObj_box m _
  | dia hs ha' A =>
      obtain ⟨p, hp, hv⟩ := M.diaOnto (hs.world η) (hη.arrow ha') a
      obtain ⟨-, hg, hn⟩ := key p
      have hst : (η.set Γ.newRoot ⟨η.world Γ.focus, .VTypeDia U, p⟩).get
          (.step (.root Γ.newRoot) (.dia q)) = some ⟨η.world q, U, a⟩ := by
        rw [Env.get_step, hg, Option.bind_some, ← hv]
        exact M.stepObj_dia_pos p hp
      have hs' : ((η.set Γ.newRoot ⟨η.world Γ.focus, .VTypeDia U, p⟩).get
          (.step (.root Γ.newRoot) (.dia q))).isSome := by rw [hst]; rfl
      have hf' := (hfit p).openF hs' q
      refine ⟨p, hs', (sat_eqH hM U hf' _ _).mpr ?_⟩
      rw [Term.interp_mono, hn]
      exact (Term.interp_eta U hf' _ _).trans hst
  | liftB hs A =>
      have key' : ∃ m : M.frame.Nec A (η.world Γ.focus), ∀ v (hv : M.frame.R (η.world q) v)
          (h' : M.frame.R (η.world Γ.focus) v), M.necEval a v hv = M.necEval m v h' := by
        rcases hs with ⟨h4, hs, ha'⟩ | ⟨h5, hs, ha'⟩
        · obtain ⟨m, hm⟩ := M.fBox h4 hs (hη.arrow ha') a
          exact ⟨m, fun v hv h' => by rw [← hm, M.necDup_eval h4 m _ (hη.arrow ha') v hv]⟩
        · obtain ⟨m, hm⟩ := M.fSide h5 hs (hη.arrow ha') a
          exact ⟨m, fun v hv h' => by rw [← hm, M.necSide_eval h5 (hη.arrow ha') m v hv]⟩
      obtain ⟨m, hm⟩ := key'
      obtain ⟨-, hg, hn⟩ := key m
      refine ⟨m, (sat_eqH hM (.VTypeBox A) (hfit m) _ _).mpr ?_⟩
      rw [hn]
      exact Term.interp_liftB (hfit m) _ _ hg a hm
  | liftD hs A =>
      have key' : ∃ p : M.frame.Pos A (η.world Γ.focus),
          (∀ v, M.posExt a v ↔ M.frame.R (η.world q) v ∧ M.posExt p v) ∧
          ∀ v hv hv', M.posVal a v hv = M.posVal p v hv' := by
        rcases hs with ⟨h4, hs, ha'⟩ | ⟨h5, hs, ha'⟩
        · obtain ⟨p, hp⟩ := M.fDia h4 hs (hη.arrow ha') a
          refine ⟨p, fun v => ?_, fun v hv hv' => ?_⟩
          · rw [← hp]; exact M.posDup_ext h4 p _ (hη.arrow ha') v
          · subst hp; exact M.posDup_val h4 p _ (hη.arrow ha') v hv hv'
        · obtain ⟨p, hp⟩ := M.fSideD h5 hs (hη.arrow ha') a
          refine ⟨p, fun v => ?_, fun v hv hv' => ?_⟩
          · rw [← hp]; exact M.posSide_ext h5 (hη.arrow ha') p v
          · subst hp; exact M.posSide_val h5 (hη.arrow ha') p v hv hv'
      obtain ⟨p, he, hv⟩ := key'
      obtain ⟨-, hg, hn⟩ := key p
      refine ⟨p, (sat_eqH hM (.VTypeDia A) (hfit p) _ _).mpr ?_⟩
      rw [hn]
      exact Term.interp_liftD (hfit p) _ _ hg a he hv
  | ext hs e =>
      obtain ⟨p, v, hv⟩ := M.someExt hs (η.world Γ.focus)
      obtain ⟨-, hg, -⟩ := key p
      have hR := M.posExt_R p hv
      rw [e] at hR
      refine ⟨p, fun hno => hno v hR ⟨?_, trivial⟩⟩
      rw [Env.get_step, Env.get_push_fresh _ ?hp v (Γ.toView.ty_newRoot (.VTypeDia .VTypeOne)).2,
        hg, Option.bind_some]
      case hp => exact (Γ.addEntry (.decl (.VTypeDia .VTypeOne))).toView.not_has_bd q
      simp only [Step.to]
      rw [Env.push_self]
      exact (Model.stepObj_dia_isSome p _).mpr hv

/-! ## Soundness -/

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

/-- A slot, set with or without a fresh root. -/
theorem agree_slot_fresh (η : Env M) (Γ : Ctx) (T : VarType) (o o' : M.frame.Obj) :
    Env.Agree (Γ.bind T).tree (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o)
      ((η.set Γ.newRoot o').set ⟨Γ.focus, .bnd Γ.sd⟩ o) := by
  refine ⟨fun _ _ => rfl, fun r hr => ?_⟩
  by_cases e₁ : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · simp only [Env.set, if_pos e₁]
  · have e₂ : r ≠ Γ.newRoot := fun e =>
      Γ.not_typed_newRoot (by rw [← e]; exact Ctx.typed_bind hr e₁)
    simp only [Env.set, if_neg e₁, if_neg e₂]

/-- A walk-node slot, set with or without a fresh root of that node. -/
theorem agree_slot_freshAt (η : Env M) (Γ : Ctx) (i : ℕ) (T : VarType) (o o' : M.frame.Obj) :
    Env.Agree (Γ.bindAt i T).tree (η.set ⟨Γ.node i, .bnd Γ.sd⟩ o)
      ((η.set (Γ.toView.at (Γ.node i) (Γ.has_node i)).newRoot o').set ⟨Γ.node i, .bnd Γ.sd⟩ o) := by
  refine ⟨fun _ _ => rfl, fun r hr => ?_⟩
  by_cases e₁ : r = ⟨Γ.node i, .bnd Γ.sd⟩
  · simp only [Env.set, if_pos e₁]
  · have e₂ : r ≠ (Γ.toView.at (Γ.node i) (Γ.has_node i)).newRoot := fun e =>
      (Γ.toView.at (Γ.node i) (Γ.has_node i)).not_typed_newRoot
        (by rw [← e]; exact Ctx.typed_bindAt hr e₁)
    simp only [Env.set, if_neg e₁, if_neg e₂]

/-- A weakened formula, into a context with more branches, means what it did. -/
theorem sat_wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') (φ : WFF σ Γ) (η : Env M) :
    sat η (φ.wk h) ↔ sat η φ := sat_move φ _ η

/-- ⭐**Soundness**, for every choice of axioms. -/
theorem Proof.sound (hM : M.Full) {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ}
    (p : Proof σ Γ H φ) : ∀ η : Env M, η.Fits Γ.tree → (∀ x ∈ H, x.1.tree.Le Γ.tree) →
      (∀ x ∈ H, sat η x.2) → sat η φ := by
  induction p with
  | ax hm h =>
      intro η _ _ hH
      exact (sat_wk h _ η).mpr (hH _ hm)
  | @use Γ Γ' H H' h hin S φ _ ihS ih =>
      intro η hη hin' hH
      refine (sat_wk h _ η).mpr (ih η (hη.anti h.view.tree) (fun x hx => (hin x hx).tree)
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
  | @all_introAt Γ H i hi T φ _ ih =>
      intro η hη hin hH x
      have hq := Γ.has_node i
      have ag := Env.agree_set_fresh η (Γ.toView.at (Γ.node i) hq).not_typed_newRoot ⟨_, T, x⟩
      have hη' : (η.set (Γ.toView.at (Γ.node i) hq).newRoot ⟨_, T, x⟩).Fits
          (Γ.addEntryAt i (.decl T)).tree := hη.addEntry (V := Γ.toView.at (Γ.node i) hq) x
      have h1 := ih _ hη' (fun y hy => (hin y hy).trans (Γ.le_addEntryAt i _).view.tree)
        (hyps_agree hin ag hH)
      have ho : Term.interp (η.set (Γ.toView.at (Γ.node i) hq).newRoot ⟨_, T, x⟩)
          (Term.eta T _ ((Γ.toView.at (Γ.node i) hq).ty_newRoot T)) = some ⟨_, T, x⟩ :=
        (Term.interp_eta (V := (Γ.toView.at (Γ.node i) hq).addEntry (.decl T)) T hη' _
          ((Γ.toView.at (Γ.node i) hq).ty_newRoot T)).trans (if_pos rfl)
      rw [WFF.instFreshAt, sat_instAt hM hη' _ _ ho, sat_mono, Ctx.sd_addEntryAt] at h1
      exact (sat_agree φ (agree_slot_freshAt η Γ i T _ _)).mpr h1
  | @all_elimAt Γ H i hi T φ t _ ih =>
      intro η hη hin hH
      obtain ⟨x, hx⟩ := Term.interp_typed (V := Γ.toView.at (Γ.node i) (Γ.has_node i)) hM hη t
      exact (sat_instAt hM hη φ t hx).mpr (ih η hη hin hH x)
  | @ex_introAt Γ H i hi T φ t _ ih =>
      intro η hη hin hH
      obtain ⟨x, hx⟩ := Term.interp_typed (V := Γ.toView.at (Γ.node i) (Γ.has_node i)) hM hη t
      exact ⟨x, (sat_instAt hM hη φ t hx).mp (ih η hη hin hH)⟩
  | @ex_elimAt Γ H i hi T φ χ _ _ ih₁ ih₂ =>
      intro η hη hin hH
      obtain ⟨x, hx⟩ := ih₁ η hη hin hH
      have hq := Γ.has_node i
      have ag := Env.agree_set_fresh η (Γ.toView.at (Γ.node i) hq).not_typed_newRoot ⟨_, T, x⟩
      have hη' : (η.set (Γ.toView.at (Γ.node i) hq).newRoot ⟨_, T, x⟩).Fits
          (Γ.addEntryAt i (.decl T)).tree := hη.addEntry (V := Γ.toView.at (Γ.node i) hq) x
      have ho : Term.interp (η.set (Γ.toView.at (Γ.node i) hq).newRoot ⟨_, T, x⟩)
          (Term.eta T _ ((Γ.toView.at (Γ.node i) hq).ty_newRoot T)) = some ⟨_, T, x⟩ :=
        (Term.interp_eta (V := (Γ.toView.at (Γ.node i) hq).addEntry (.decl T)) T hη' _
          ((Γ.toView.at (Γ.node i) hq).ty_newRoot T)).trans (if_pos rfl)
      have hφ : sat (η.set (Γ.toView.at (Γ.node i) hq).newRoot ⟨_, T, x⟩) φ.instFreshAt := by
        rw [WFF.instFreshAt, sat_instAt hM hη' _ _ ho, sat_mono, Ctx.sd_addEntryAt]
        exact (sat_agree φ (agree_slot_freshAt η Γ i T _ _)).mp hx
      have h2 := ih₂ _ hη'
        (hyps_cons (fun y hy => (hin y hy).trans (Γ.le_addEntryAt i _).view.tree) (.refl _)
          (.refl _))
        (sat_cons hφ (hyps_agree hin ag hH))
      rw [sat_mono] at h2
      exact (sat_agree χ ag).mpr h2
  | eq_intro t =>
      intro η hη _ _
      obtain ⟨x, hx⟩ := Term.interp_typed hM hη t
      exact ⟨_, hx, hx⟩
  | @eq_elim Γ H φ s t _ _ ih₁ ih₂ =>
      intro η hη hin hH
      obtain ⟨o, hs, ht⟩ := ih₁ η hη hin hH
      obtain ⟨x, hx⟩ := Term.interp_typed hM hη s
      rw [hx] at hs
      cases hs
      exact (sat_inst hM hη φ t ht).mpr ((sat_inst hM hη φ s hx).mp (ih₂ η hη hin hH))
  | @box_intro Γ H φ _ ih =>
      intro η hη hin hH v hv
      exact ih _ (hη.push false hv) (fun x hx => (hin x hx).trans (Γ.toView.tree_push false))
        (hyps_agree hin (Env.agree_push_fresh η Γ.not_has_new v) hH)
  | @box_elim Γ H l ha φ _ ih =>
      intro η hη hin hH
      unfold WFF.goto
      rw [sat_move]
      exact (sat_agree φ (Env.pull_upd (V := Γ.toView) η (fun p => p) false l)).mpr
        (ih η hη hin hH _ (hη.arrow ha))
  | up_intro hh _ ih => intro η hη hin hH; exact ih η hη hin hH
  | up_elim hh _ ih => intro η hη hin hH; exact ih η hη hin hH
  | @optx_intro Γ H y hy ho φ _ ih =>
      intro η hη hin hH
      exact ⟨hη.opened y ho, (sat_mono φ _ η).mp (ih η hη hin hH)⟩
  | @optx_elim Γ H y hy φ χ _ _ ih₁ ih₂ =>
      intro η hη hin hH
      obtain ⟨hy', hφ⟩ := ih₁ η hη hin hH
      have h2 := ih₂ η (hη.openW hy hy')
        (hyps_cons (fun x hx => (hin x hx).trans (Γ.le_openW y hy).view.tree) (.refl _) (.refl _))
        (sat_cons hφ hH)
      exact (sat_mono χ _ η).mp h2
  | @D_open Γ H hD p hp χ _ ih =>
      intro η hη hin hH
      obtain ⟨v, hv⟩ := M.frame.serial hD (η.world p)
      have ag := Env.agree_push_fresh η (Γ.not_has_bd p) v
      have h2 := ih _ (hη.grow hp hv)
        (fun x hx => (hin x hx).trans (Γ.inc_grow p hp).view.tree) (hyps_agree hin ag hH)
      rw [sat_wk] at h2
      exact (sat_agree χ ag).mpr h2
  | @cover Γ H q T U c hq n χ _ ih =>
      intro η hη hin hH
      obtain ⟨x, hx⟩ := c.sound hM hq n hη
      have ag := Env.agree_set_fresh η Γ.not_typed_newRoot ⟨_, T, x⟩
      have h2 := ih _ (hη.addEntry x)
        (hyps_cons (fun y hy => (hin y hy).trans (Γ.le_addEntry _).view.tree) (.refl _) (.refl _))
        (sat_cons hx (hyps_agree hin ag hH))
      rw [sat_mono] at h2
      exact (sat_agree χ ag).mpr h2

/-! ## Consistency -/

/-- One reflexive world with one object of each type: a frame for every choice of axioms. -/
def Frame.one (σ : Signature) : Frame.{0} σ where
  W := PUnit
  R _ _ := True
  D _ := PUnit
  Nec _ _ := PUnit
  Pos _ _ := PUnit
  funcInterp _ _ _ := PUnit.unit
  serial _ w := ⟨w, trivial⟩
  refl _ _ := trivial
  trans _ := fun _ _ => trivial
  symm _ := fun _ => trivial
  eucl _ := fun _ _ => trivial

/-- Its one object of each type. -/
def Frame.one.pt {σ : Signature} : (A : VarType) → (w : (Frame.one σ).W) → (Frame.one σ).Dom A w
  | .Var, _ => PUnit.unit
  | .VTypeOne, _ => PUnit.unit
  | .VTypeProd A B, w => (Frame.one.pt A w, Frame.one.pt B w)
  | .VTypeBox _, _ => PUnit.unit
  | .VTypeDia _, _ => PUnit.unit

theorem Frame.one.eq {σ : Signature} : ∀ {A : VarType} {w : (Frame.one σ).W}
    (x y : (Frame.one σ).Dom A w), x = y
  | .Var, _, _, _ => rfl
  | .VTypeOne, _, _, _ => rfl
  | .VTypeProd _ _, _, x, y => Prod.ext (Frame.one.eq x.1 y.1) (Frame.one.eq x.2 y.2)
  | .VTypeBox _, _, _, _ => rfl
  | .VTypeDia _, _, _, _ => rfl

/-- ⭐**A model for every choice of axioms.** -/
def Model.one (σ : Signature) : Model.{0} σ where
  frame := Frame.one σ
  relInterp _ _ _ := True
  necEval _ v _ := Frame.one.pt _ v
  posExt _ _ := True
  posExt_R _ _ _ := trivial
  posVal _ v _ := Frame.one.pt _ v
  nec_inj _ := rfl
  pos_inj _ _ := rfl
  ops :=
    { necMap := fun _ _ => PUnit.unit
      necPair := fun _ _ => PUnit.unit
      necUnit := PUnit.unit
      posMap := fun _ _ => PUnit.unit
      posStrength := fun _ _ => PUnit.unit
      necHere := fun _ _ w _ => Frame.one.pt _ w
      necDup := fun _ _ _ _ => PUnit.unit
      posDup := fun _ _ _ _ => PUnit.unit
      necSide := fun _ _ _ _ _ _ => PUnit.unit
      posSide := fun _ _ _ _ _ _ => PUnit.unit }
  necMap_eval _ _ _ _ := Frame.one.eq _ _
  necPair_eval _ _ _ _ := Frame.one.eq _ _
  posMap_ext _ _ _ := Iff.rfl
  posMap_val _ _ _ _ := Frame.one.eq _ _
  posStrength_ext _ _ _ := Iff.rfl
  posStrength_val _ _ _ _ := Frame.one.eq _ _
  necHere_eval _ _ _ _ := Frame.one.eq _ _
  necDup_eval _ _ _ _ _ _ _ _ := Frame.one.eq _ _
  posDup_ext _ _ _ _ _ _ _ := ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  posDup_val _ _ _ _ _ _ _ _ _ := Frame.one.eq _ _
  necSide_eval _ _ _ _ _ _ _ _ := Frame.one.eq _ _
  posSide_ext _ _ _ _ _ _ _ := ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  posSide_val _ _ _ _ _ _ _ _ _ := Frame.one.eq _ _
  boxOnto _ _ _ _ := ⟨PUnit.unit, Frame.one.eq _ _⟩
  diaOnto _ _ _ _ := ⟨PUnit.unit, trivial, Frame.one.eq _ _⟩
  fBox _ _ _ _ _ _ _ := ⟨PUnit.unit, Frame.one.eq _ _⟩
  fDia _ _ _ _ _ _ _ := ⟨PUnit.unit, Frame.one.eq _ _⟩
  fSide _ _ _ _ _ _ _ := ⟨PUnit.unit, rfl⟩
  fSideD _ _ _ _ _ _ _ := ⟨PUnit.unit, rfl⟩
  someExt _ _ := ⟨PUnit.unit, PUnit.unit, trivial⟩

/-- ⭐**The calculus is consistent** in every structure where terms have values. -/
theorem Proof.consistent_of (hM : (Model.one σ).Full) :
    ¬ Nonempty (Proof σ (Ctx.root []) [] .bot) := fun ⟨p⟩ => by
  refine p.sound hM ⟨fun _ => PUnit.unit, fun _ => none⟩
    ⟨fun _ _ _ _ => trivial, fun r T h => ?_, fun r X h o ho => (by cases ho), fun y h => ?_⟩
    (fun _ h => by cases h) fun _ h => by cases h
  · obtain ⟨p, n | d⟩ := r <;> simp only [Ctx.root, Tree.entry, Tree.at] at h <;>
      split_ifs at h <;> simp at h
  · obtain ⟨ℓ, hℓ, hy⟩ := h
    simp only [Ctx.root, Tree.at] at hℓ
    split_ifs at hℓ
    cases hℓ
    cases hy

end V13
