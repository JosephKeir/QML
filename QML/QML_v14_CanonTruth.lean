import QML.QML_v14_CanonEnv

/-!
# QML v14 — the truth lemma

As V13's `QML_v13_CanonTruth`: in the canonical model, a formula of a context of the limit is
satisfied by the canonical environment just when it holds there (`Canon.truth`), by induction on
the formula's size.  Atoms and `≡` are the values of terms (`Rel.interp_canon`,
`Term.interp_canon`); the connectives are the limit's being consistent and complete; `ν_m`, `◇⁰`
and `∃` use the Henkin conditions (`Henk.nu`, `Henk.opn`, `Henk.ex`), read at a later stage, and
`∀` goes through `∃¬` (`Proof.ex_neg_of_not_all`).  Instantiation needs the model full:
`Model.Closed.full` of `Canon.closed`.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- An opened content's tree, within a tree where the content is opened already. -/
theorem Tree.Le.openW_into {L L' : Tree} (h : L.Le L') {y : Addr} (hy : L'.Opened y) :
    (L.openW y).Le L' := by
  unfold Tree.openW
  cases hp : y.pos with
  | bnd _ => exact h
  | free q =>
      obtain ⟨p', ℓy, hp', hℓy, hmem⟩ := hy
      rw [hp] at hp'
      cases hp'
      intro q' ℓ hq'
      rw [Tree.at_modify] at hq'
      split_ifs at hq' with e
      · subst e
        cases hℓ : L.at q' with
        | none => rw [hℓ] at hq'; cases hq'
        | some ℓ₀ =>
            rw [hℓ] at hq'
            cases hq'
            obtain ⟨ℓ', hℓ', hm⟩ := h q' ℓ₀ hℓ
            have e : ℓ' = ℓy := Option.some.inj (hℓ'.symm.trans hℓy)
            subst e
            refine ⟨ℓ', hℓ', hm.entries, hm.slots, fun z hz => ?_, hm.frozen⟩
            simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz
            rcases hz with hz | rfl
            · exact hm.opened z hz
            · exact hmem
      · exact h q' ℓ hq'

/-- `¬∀φ ⊢ ∃¬φ`: the body at the fresh root, η-expanded, is an instance of the weakened body. -/
def Proof.ex_neg_of_not_all {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T}
    (φ : WFF σ (Γ.bind T hT)) :
    Proof σ Γ [⟨Γ, (WFF.all T hT φ).neg⟩] (.ex T hT φ.neg) := by
  have hT' : Γ.toView.WfTy (T.move (fun p => p) (fun r => r.name)) := by
    rw [Ty.move_id]; exact hT
  have eL : (Γ.addEntry _ hT').tree = (Γ.addEntry T hT).tree := by
    change Γ.tree.modify (Layer.addE _) Γ.focus = Γ.tree.modify (Layer.addE T) Γ.focus
    rw [Ty.move_id]
  have incE : (Γ.addEntry T hT).Inc (Γ.addEntry _ hT') :=
    ⟨by rw [eL]; exact Tree.Le.refl _, rfl, by
      change (Γ.addEntry T hT).tree.nextSlot = (Γ.addEntry _ hT').tree.nextSlot
      rw [eL]⟩
  have inc' : Γ.Inc (Γ.addEntry _ hT') := Γ.inc_addEntry _ hT'
  have hT'' : (Γ.addEntry _ hT').toView.WfTy (T.move (fun p => p) (fun r => r.name)) :=
    Tree.WfTy.mono hT' (Γ.le_addEntry _ hT')
  have N := inc'.moves.bind T hT hT''
  have e := WFF.move_instEta_inst (Ctx.Inc.refl Γ).moves hT' N φ
  have e' : WFF.move ((Ctx.Inc.refl Γ).moves.addEntry T hT hT') φ.instEta =
      WFF.move incE.moves φ.instEta :=
    WFF.move_congr' _ _ (fun _ _ => rfl) (fun r _ => by
      unfold Ctx.freshNames
      split_ifs with h
      · subst h; rfl
      · rfl) _
  refine Proof.raa (.imp_elim (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    (.all_intro ((Proof.instEta_iff φ _).1 (Proof.raa ?_))))
  refine .bot_elim (Γ' := Γ.addEntry _ hT') eL .bot ?_
  refine .imp_elim (φ := WFF.ex _ hT'' ((φ.neg).move N))
    (.ax (Γ' := Γ) (ψ := (WFF.ex T hT φ.neg).neg)
      (List.mem_cons_of_mem _ List.mem_cons_self) inc') ?_
  refine .ex_intro (Term.freshEta Γ _ hT') ?_
  refine Proof.cast ?_ (.ax (Γ' := Γ.addEntry T hT) (ψ := φ.instEta.neg) List.mem_cons_self incE)
  change (WFF.move incE.moves φ.instEta).neg = ((φ.move N).inst _).neg
  rw [← e', e]

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)} {hSer : Serial g}

/-! ## Contexts of the limit -/

theorem lim_on {Δ : Ctx} {n : ℕ} (hin : Δ.In (g.C n)) : (Δ.on (g.C n) hin).Lim g :=
  ⟨n, ⟨Tree.Le.refl _, rfl⟩⟩

/-- A binder's body, weakened: the slot keeps its object. -/
theorem sat_bind_wk {M : Model σ} (η : Env M) {Δ Δ' : Ctx} (inc : Δ.Inc Δ') {T : Ty}
    {hT : Δ.toView.WfTy T} (hT' : Δ'.toView.WfTy (T.move (fun p => p) (fun r => r.name)))
    (φ : WFF σ (Δ.bind T hT)) (o : M.frame.Obj) :
    sat (η.set ⟨Δ'.focus, .bnd Δ'.sd⟩ o) (φ.move (inc.moves.bind T hT hT')) ↔
      sat (η.set ⟨Δ.focus, .bnd Δ.sd⟩ o) φ := by
  rw [inc.focus, ← inc.sd]
  exact sat_move _ φ ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- An environment set at a root to the object it has there. -/
theorem agree_set_self {M : Model σ} (η : Env M) (L : Tree) {r : Root} {o : M.frame.Obj}
    (hr : η.root r = some o) : Env.Agree L η (η.set r o) :=
  ⟨fun _ _ => rfl, fun r' _ => by
    by_cases e : r' = r
    · subst e
      exact hr.trans (if_pos rfl).symm
    · exact (if_neg e).symm⟩

/-- A stage term's value is its object. -/
theorem interp_stage (H : Henk g S) {n : ℕ} {p : Pos} (h : (g.L n).Has p) {T : Ty}
    (t : Term σ (g.cx n p h).toView T) :
    Term.interp (env H hSer) t = some (tob (S := S) (hSer := hSer) t) :=
  (Term.interp_canon H t (Tree.Moves.of_le (Tree.Le.refl (g.L n)))).trans
    (congrArg some ((gom_ofTerm _ t).trans (tob_move_refl h t)))

theorem wfTy_on {Δ : Ctx} {n : ℕ} (hin : Δ.In (g.C n)) {T : Ty} (hT : Δ.toView.WfTy T) :
    (Δ.on (g.C n) hin).toView.WfTy (T.move (fun p => p) (fun r => r.name)) := by
  change (g.L n).WfTy Δ.focus _
  rw [Ty.move_id]
  exact Tree.WfTy.mono hT hin.tree

/-- An object of the focus's world is a term's value, at a later stage. -/
theorem term_of_obj (H : Henk g S) {Δ : Ctx} {n : ℕ} (hin : Δ.In (g.C n)) {T : Ty}
    (hT : Δ.toView.WfTy T)
    (x : (frame g S hSer).Dom ((env H hSer).world Δ.focus)
      ((env H hSer).sem ((env H hSer).world Δ.focus) T)) :
    ∃ m, ∃ hinm : Δ.In (g.C m),
      ∃ t : Term σ (Δ.on (g.C m) hinm).toView (T.move (fun p => p) (fun r => r.name)),
        Term.interp (env H hSer) t = some ⟨_, _, x⟩ := by
  have hf : (g.L n).Has Δ.focus := hin.tree.sk.has _ Δ.here
  have hw : (g.L n).Has (wd g Δ.focus).1 := by rw [wd_stage hf]; exact hf
  have hwf : (g.L n).WfTy (wd g Δ.focus).1 T := by
    rw [wd_stage hf]
    exact Tree.WfTy.mono hT hin.tree
  obtain ⟨m, h, t, ht⟩ := exists_val (S := S) (hSer := hSer) H.fresh T hw hwf
    (cast (congrArg ((frame g S hSer).Dom _) (env_sem H _ T)) x)
  have hinm : Δ.In (g.C (max n m)) := hin.up (Nat.le_max_left n m)
  have M₀ : (g.cx m (wd g Δ.focus).1 h).toView.Moves (fun p => p)
      (Δ.on (g.C (max n m)) hinm).toView (fun r => r.name) :=
    ⟨(congrArg Subtype.val (wd_stage hf)).symm, Tree.Moves.of_le (g.mono (Nat.le_max_right n m))⟩
  refine ⟨max n m, hinm, Term.move M₀ t, ?_⟩
  rw [Term.interp_move M₀ ⟨fun _ _ => rfl, fun _ _ => rfl⟩ t, interp_stage H h t]
  exact congrArg some (obj_eq (F := frame g S hSer) (env_sem H _ T).symm
    ((heq_of_eq ht).symm.trans (cast_heq _ x)))

/-- A possible content present in the canonical environment is opened at some stage. -/
theorem get_wit (H : Henk g S) : ∀ {n : ℕ} {y : Addr} {X : Ty}, (g.L n).Wit y X →
    ((env H hSer).get (env H hSer).ρ₀ y).isSome → ∃ K, (g.L K).Opened y
  | n, .step u (.dia (.free l)), _, ⟨A, hu, ha, _⟩, hs => by
      obtain ⟨q, hpu, hq⟩ := pos_of_ref (g.C n).good (v := u) hu
      have ha' : (g.L n).Arrow q l := by rw [hpu] at ha; exact ha
      have hl := ha'.has.2
      change (((env H hSer).get _ u).bind _).isSome at hs
      rw [get_ref H u hu hpu hq, Option.bind_some, stepObj_dia_isSome H] at hs
      change posExt g S (ob _) (wd g l).1 at hs
      rw [wd_stage hl] at hs
      obtain ⟨K, -, hSer⟩ := pres_opened H le_rfl ((posExt_ob _ le_rfl hl ha').mp hs)
      rw [etaAt_diaY] at hSer
      exact ⟨K, hSer⟩
  | _, .step _ (.dia (.bnd _)), _, hy, _ => hy.elim
  | _, .root _, _, hy, _ => hy.elim
  | _, .step _ .fst, _, hy, _ => hy.elim
  | _, .step _ .snd, _, hy, _ => hy.elim
  | _, .step _ (.app _), _, hy, _ => hy.elim
  | _, .step _ (.at _), _, hy, _ => hy.elim

/-- `ν_m`'s new branch sent to `l`, one move from `m` in a stage. -/
theorem nu_moves {Δ : Ctx} {K : ℕ} (hin : Δ.In (g.C K)) {m : Pos} (hm : Δ.tree.Has m) {l : Pos}
    (ha : (g.L K).Arrow m l) :
    (Δ.nu m hm).Moves (upd (fun p => p) (Δ.newAt m) l) (Δ.on (g.C K) hin) (fun r => r.name) := by
  refine ⟨⟨?_, (Tree.Moves.of_le hin.tree).graft Δ.good hm ha
    (fun _ => (g.C K).thawed l ha.has.2)⟩, (Δ.inc_nu m hm).sd.symm.trans hin.sd⟩
  change Δ.focus = upd (fun p => p) (Δ.newAt m) l Δ.focus
  rw [upd_ne (Δ.toView.ne_newAt Δ.here m)]

/-- `ν_m`'s body, read at a world one move from `m`. -/
theorem holds_body {Δ : Ctx} {m : Pos} {hm : Δ.tree.Has m} {φ : WFF σ (Δ.nu m hm)}
    (h : Holds g S ⟨Δ, .nu m hm φ⟩) {K : ℕ} (hin : Δ.In (g.C K)) {l : Pos}
    (ha : (g.L K).Arrow m l) : Holds g S ⟨Δ.on (g.C K) hin, φ.move (nu_moves hin hm ha)⟩ := by
  refine Holds.cut (lim_on hin) (fun x hx => by
      rw [List.mem_singleton.mp hx]; exact ⟨hin.tree, hin.sd⟩)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact h)
    (Proof.cast ?_ (Proof.nu_elim (Γ := Δ.on (g.C K) hin) (m := m) ha
      (.ax (Γ' := Δ) (ψ := .nu m hm φ) List.mem_cons_self (Ctx.inc_on hin))))
  refine eq_of_heq (WFF.move_move _ _ _ rfl (fun p hp => ?_) (fun _ _ => rfl) φ)
  by_cases e : p = Δ.newAt m
  · subst e
    simp only [upd_self]
  · have hp' : Δ.tree.Has p := (Tree.has_add hp).resolve_left e
    simp only [upd_ne e]
    exact upd_ne ((Δ.on (g.C K) hin).toView.ne_newAt (hin.tree.sk.has _ hp') m)

/-! ## Atoms, equality -/

theorem truth_atom (H : Henk g S) {Δ : Ctx} (hl : Δ.Lim g) (r : Rel σ Δ.toView 0) :
    sat (env H hSer) (.atom r) ↔ Holds g S ⟨Δ, .atom r⟩ := by
  obtain ⟨n, hin⟩ := hl
  obtain ⟨P, hP, hss⟩ := Rel.interp_canon (hSer := hSer) H r (ν := fun r => r.name)
    (Tree.Moves.of_le hin.tree)
  have hs := hss Fin.elim0 Fin.elim0 (fun i => i.elim0)
  rw [← Holds.wk_iff (Ctx.inc_on hin) (lim_on hin)]
  change (∃ P', Rel.interp ((env H hSer).pull (fun p => p) (fun r => r.name)) r = some P' ∧
    P'.2 Fin.elim0) ↔ _
  refine ⟨fun ⟨P', e', hp⟩ => ?_, fun h => ⟨_, hP, hs.mpr h⟩⟩
  have := Option.some.inj (e'.symm.trans hP)
  subst this
  exact hs.mp hp

theorem truth_eq (H : Henk g S) {Δ : Ctx} (hl : Δ.Lim g) (s t : Term σ Δ.toView .base) :
    sat (env H hSer) (.eq s t) ↔ Holds g S ⟨Δ, .eq s t⟩ := by
  obtain ⟨n, hin⟩ := hl
  have hf : (g.L n).Has Δ.focus := hin.tree.sk.has _ Δ.here
  have N : Tree.Moves (fun p => p) Δ.tree (g.L n) (fun r => r.name) := Tree.Moves.of_le hin.tree
  have key : ∀ a b : Term σ (stageAt g n Δ.focus hf) .base,
      tob (S := S) (hSer := hSer) a = tob b ↔ Holds g S ⟨g.cx n Δ.focus hf, .eq a b⟩ := by
    intro a b
    have k := val_eq_iff (S := S) (hSer := hSer) .base (w := ⟨Δ.focus, n, hf⟩) (t := a) (s := b)
    unfold EqAt at k
    rw [WFF.eqH] at k
    exact ⟨fun e => k.mp (obj_dom e),
      fun e => congrArg (fun d => (⟨_, _, d⟩ : (frame g S hSer).Obj)) (k.mpr e)⟩
  rw [← Holds.wk_iff (Ctx.inc_on hin) (lim_on hin)]
  change (∃ o, Term.interp ((env H hSer).pull (fun p => p) (fun r => r.name)) s = some o ∧
    Term.interp ((env H hSer).pull (fun p => p) (fun r => r.name)) t = some o) ↔ _
  rw [Term.interp_canon H s N, Term.interp_canon H t N, gom_ofTerm, gom_ofTerm]
  constructor
  · rintro ⟨o, h₁, h₂⟩
    exact (key _ _).mp (Option.some.inj (h₁.trans h₂.symm))
  · intro h
    exact ⟨_, rfl, congrArg some ((key _ _).mpr h).symm⟩

/-! ## The inductive step -/

section Step

variable (H : Henk g S) (k : ℕ) (ih : ∀ {Δ' : Ctx} (ψ : WFF σ Δ'), ψ.sz < k → Δ'.Lim g →
  (sat (env H hSer) ψ ↔ Holds g S ⟨Δ', ψ⟩))
include ih

theorem truth_nu {Δ : Ctx} (hl : Δ.Lim g) {m : Pos} {hm : Δ.tree.Has m}
    (φ : WFF σ (Δ.nu m hm)) (hφ : φ.sz < k) :
    sat (env H hSer) (.nu m hm φ) ↔ Holds g S ⟨Δ, .nu m hm φ⟩ := by
  obtain ⟨n, hin⟩ := id hl
  have hmn : (g.L n).Has m := hin.tree.sk.has _ hm
  have hw : ((env H hSer).world m).1 = m := by
    change (wd g m).1 = m
    rw [wd_stage hmn]
  have body : ∀ {K : ℕ} (hinK : Δ.In (g.C K)) (v : g.World) (ha : (g.L K).Arrow m v.1),
      sat ((env H hSer).push (Δ.newAt m) v) φ ↔
        Holds g S ⟨Δ.on (g.C K) hinK, φ.move (nu_moves hinK hm ha)⟩ := by
    intro K hinK v ha
    have al := Env.along_nuE (env H hSer) Δ m hm v.1
    rw [env_world H v] at al
    exact (sat_move (nu_moves hinK hm ha) φ al).symm.trans
      (ih _ (by rw [WFF.sz_move]; exact hφ) (lim_on hinK))
  change (∀ v, Acc g ((env H hSer).world m).1 v.1 → sat ((env H hSer).push (Δ.newAt m) v) φ) ↔ _
  rw [hw]
  constructor
  · intro hs
    by_contra hn
    have hneg := (H.comp Δ hl _).resolve_left hn
    obtain ⟨k', hx, hk⟩ := H.nu hneg
    have hk' := hk m _ _ rfl
    obtain ⟨K₀, hK₀⟩ := hk'.lim
    have hC := hK₀.up (Nat.le_max_left K₀ k')
    have hinK : Δ.In (g.C (max K₀ k')) := hx.up (Nat.le_max_right K₀ k')
    have ha : (g.L (max K₀ k')).Arrow m ((Δ.on (g.C k') hx).newAt m) :=
      hC.tree.sk.arrow ((Δ.on (g.C k') hx).arrow_nu m _)
    have hb := (body hinK ⟨_, _, ha.has.2⟩ ha).mp (hs _ ⟨_, ha⟩)
    have inc : ((Δ.on (g.C k') hx).nu m (hx.tree.sk.has _ hm)).Inc
        (Δ.on (g.C (max K₀ k')) hinK) := ⟨hC.tree, rfl, hC.sd⟩
    have hk₂ := (Holds.wk_iff inc (lim_on hinK)).mpr hk'
    have e : WFF.move inc.moves (φ.move ((Ctx.inc_on hx).moves.nu m hm)) =
        φ.move (nu_moves hinK hm ha) :=
      eq_of_heq (WFF.move_move _ _ _ rfl (fun _ _ => rfl) (fun _ _ => rfl) φ)
    have hk₃ : Holds g S ⟨Δ.on (g.C (max K₀ k')) hinK, (φ.move (nu_moves hinK hm ha)).neg⟩ := by
      rw [← e]
      exact hk₂
    exact Holds.not_both H.cons hb hk₃
  · intro h v hv
    obtain ⟨K, hSer, ha⟩ := hv.at_stage n
    exact (body (hin.up hSer) v ha).mpr (holds_body h (hin.up hSer) ha)

theorem truth_opn {Δ : Ctx} (hl : Δ.Lim g) {y : Addr} {hy : ∃ X, Δ.tree.Wit y X}
    (φ : WFF σ (Δ.openW y hy)) (hφ : φ.sz < k) :
    sat (env H hSer) (.opn y hy φ) ↔ Holds g S ⟨Δ, .opn y hy φ⟩ := by
  obtain ⟨n, hin⟩ := id hl
  change ((env H hSer).get (env H hSer).ρ₀ y).isSome ∧ sat (env H hSer) φ ↔ _
  constructor
  · rintro ⟨hs, hsφ⟩
    obtain ⟨X, hX⟩ := id hy
    obtain ⟨K, hSer'⟩ := get_wit H (hin.tree.wit hX) hs
    have hinK := hin.up (Nat.le_max_left n K)
    have ho : (g.L (max n K)).Opened y := (g.mono (Nat.le_max_right n K)).opened hSer'
    have hsdW : (Δ.openW y hy).sd = Δ.sd := (Δ.inc_openW y hy).sd.symm
    have hinW : (Δ.openW y hy).In (g.C (max n K)) :=
      ⟨Tree.Le.openW_into hinK.tree ho, hsdW.trans hinK.sd⟩
    have hφ' := (ih φ hφ ⟨_, hinW⟩).mp hsφ
    have hy' : ∃ X, (Δ.on (g.C (max n K)) hinK).tree.Wit
        (y.move (fun p => p) (fun r => r.name)) X := by
      rw [Addr.move_id]; exact ⟨X, hinK.tree.wit hX⟩
    have ho' : (Δ.on (g.C (max n K)) hinK).tree.Opened
        (y.move (fun p => p) (fun r => r.name)) := by
      rw [Addr.move_id]; exact ho
    have incW : (Δ.openW y hy).Inc ((Δ.on (g.C (max n K)) hinK).openW _ hy') := by
      refine ⟨?_, rfl, hsdW.trans (hinK.sd.trans
        ((Δ.on (g.C (max n K)) hinK).inc_openW _ hy').sd)⟩
      change (Δ.tree.openW y).Le ((g.L (max n K)).openW (y.move (fun p => p) (fun r => r.name)))
      rw [Addr.move_id]
      exact Tree.Le.openW_into (hinK.tree.trans (Tree.le_openW _ y))
        ((Tree.le_openW _ y).opened ho)
    have hc := Holds.cut (lim_on hinK) (H₀ := [⟨Δ.openW y hy, φ⟩])
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨hinW.tree, hinW.sd⟩)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hφ')
      (Proof.opn_intro (Γ := Δ.on (g.C (max n K)) hinK) (hy := hy') ho'
        (.ax List.mem_cons_self incW))
    exact (Holds.wk_iff (Ctx.inc_on hinK) (lim_on hinK) (φ := .opn y hy φ)).mp hc
  · intro h
    obtain ⟨k', hx, hk⟩ := H.opn h
    have hk' := hk _ _ _ rfl
    have hl₂ := hk'.lim
    refine ⟨?_, (sat_move _ φ ⟨fun _ _ => rfl, fun _ _ => rfl⟩).mp
      ((ih _ (by rw [WFF.sz_move]; exact hφ) hl₂).mpr hk')⟩
    obtain ⟨K, hSer'⟩ := hl₂
    have hy' : ∃ X, (Δ.on (g.C k') hx).tree.Wit (y.move (fun p => p) (fun r => r.name)) X := by
      rw [Addr.move_id]; exact hy.imp fun _ hX => hx.tree.wit hX
    obtain ⟨X', hX'⟩ := hy'
    have ho := hSer'.tree.opened (Tree.Wit.opened_openW hX')
    rw [Addr.move_id] at ho
    exact (env_fits H K).opened y ho

theorem truth_ex {Δ : Ctx} (hl : Δ.Lim g) {T : Ty} {hT : Δ.toView.WfTy T}
    (φ : WFF σ (Δ.bind T hT)) (hφ : φ.sz < k) :
    sat (env H hSer) (.ex T hT φ) ↔ Holds g S ⟨Δ, .ex T hT φ⟩ := by
  have hM : (model g S H hSer).Full := Model.Closed.full (closed H)
  obtain ⟨n, hin⟩ := id hl
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨m, hinm, t, ht⟩ := term_of_obj H hin hT x
    have inc := Ctx.inc_on hinm
    rw [← Holds.wk_iff inc (lim_on hinm)]
    have h1 := (sat_bind_wk (env H hSer) inc (wfTy_on hinm hT) φ _).mpr hx
    have h2 := (sat_inst hM (Γ := Δ.on (g.C m) hinm) (env_fits H m) _ t ht).mpr h1
    have h3 := (ih _ (by rw [WFF.sz_inst, WFF.sz_move]; exact hφ) (lim_on hinm)).mp h2
    exact h3.map (.ex_intro t (Proof.hyp List.mem_cons_self))
  · intro h
    obtain ⟨k', hx, hk⟩ := H.ex h
    have hk' := hk _ _ _ rfl
    have hl₂ := hk'.lim
    have h1 := (ih _ (by unfold WFF.instFresh; rw [WFF.sz_subst, WFF.sz_move]; exact hφ)
      hl₂).mpr hk'
    obtain ⟨x, hx₀⟩ := (env_fits_lim H hl₂).decl _ _ (Ctx.entry_addEntry _ _ _)
    have h2 := (sat_agree _ (agree_set_self (env H hSer) _ hx₀)).mp h1
    have h3 := (sat_instFresh hM (Γ := Δ.on (g.C k') hx) (env_fits H k') _ x).mp h2
    have h4 := (sat_bind_wk (env H hSer) (Ctx.inc_on hx) (wfTy_on hx hT) φ _).mp h3
    obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq (F := frame g S hSer) rfl
      (congrArg ((env H hSer).sem _) (Ty.move_id T)) x
    rw [hx'] at h4
    exact ⟨x', h4⟩

theorem truth_all {Δ : Ctx} (hl : Δ.Lim g) {T : Ty} {hT : Δ.toView.WfTy T}
    (φ : WFF σ (Δ.bind T hT)) (hφ : φ.sz < k) :
    sat (env H hSer) (.all T hT φ) ↔ Holds g S ⟨Δ, .all T hT φ⟩ := by
  have hM : (model g S H hSer).Full := Model.Closed.full (closed H)
  obtain ⟨n, hin⟩ := id hl
  constructor
  · intro hs
    by_contra hn
    have hneg := (H.comp Δ hl _).resolve_left hn
    obtain ⟨k', hx, hk⟩ := H.ex (hneg.map (Proof.ex_neg_of_not_all φ))
    have hk' := hk _ _ _ rfl
    have hl₂ := hk'.lim
    refine (Holds.neg_iff H.cons H.comp hl₂
      (φ := (φ.move ((Ctx.inc_on hx).moves.bind T hT (wfTy_on hx hT))).instFresh)).mp hk'
      ((ih _ (by unfold WFF.instFresh; rw [WFF.sz_subst, WFF.sz_move]; exact hφ) hl₂).mp ?_)
    obtain ⟨x, hx₀⟩ := (env_fits_lim H hl₂).decl _ _ (Ctx.entry_addEntry _ _ _)
    refine (sat_agree _ (agree_set_self (env H hSer) _ hx₀)).mpr
      ((sat_instFresh hM (Γ := Δ.on (g.C k') hx) (env_fits H k') _ x).mpr
        ((sat_bind_wk (env H hSer) (Ctx.inc_on hx) (wfTy_on hx hT) φ _).mpr ?_))
    obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq (F := frame g S hSer) rfl
      (congrArg ((env H hSer).sem _) (Ty.move_id T)) x
    rw [hx']
    exact hs x'
  · intro h x
    obtain ⟨m, hinm, t, ht⟩ := term_of_obj H hin hT x
    have inc := Ctx.inc_on hinm
    have h2 := ((Holds.wk_iff inc (lim_on hinm)).mpr h).map
      (.all_elim t (Proof.hyp List.mem_cons_self))
    have h3 := (ih _ (by rw [WFF.sz_inst, WFF.sz_move]; exact hφ) (lim_on hinm)).mpr h2
    exact (sat_bind_wk (env H hSer) inc (wfTy_on hinm hT) φ _).mp
      ((sat_inst hM (Γ := Δ.on (g.C m) hinm) (env_fits H m) _ t ht).mp h3)

end Step

/-! ## The truth lemma -/

theorem truth_lt (H : Henk g S) : ∀ (k : ℕ) {Δ : Ctx} (φ : WFF σ Δ), φ.sz < k → Δ.Lim g →
    (sat (env H hSer) φ ↔ Holds g S ⟨Δ, φ⟩)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, Δ, φ, hφ, hl => by
      have ih : ∀ {Δ' : Ctx} (ψ : WFF σ Δ'), ψ.sz < k → Δ'.Lim g →
          (sat (env H hSer) ψ ↔ Holds g S ⟨Δ', ψ⟩) := fun ψ h hl' => truth_lt H k ψ h hl'
      cases φ with
      | atom r => exact truth_atom H hl r
      | eq s t => exact truth_eq H hl s t
      | top => exact ⟨fun _ => Holds.top hl, fun _ => trivial⟩
      | bot => exact ⟨fun h => h.elim, fun h => H.cons Δ h⟩
      | and φ ψ =>
          simp only [WFF.sz] at hφ
          change sat _ φ ∧ sat _ ψ ↔ _
          rw [Holds.and_iff, ih φ (by omega) hl, ih ψ (by omega) hl]
      | or φ ψ =>
          simp only [WFF.sz] at hφ
          change sat _ φ ∨ sat _ ψ ↔ _
          rw [Holds.or_iff H.cons H.comp hl, ih φ (by omega) hl, ih ψ (by omega) hl]
      | imp φ ψ =>
          simp only [WFF.sz] at hφ
          change (sat _ φ → sat _ ψ) ↔ _
          rw [Holds.imp_iff H.cons H.comp hl, ih φ (by omega) hl, ih ψ (by omega) hl]
      | all T hT φ =>
          simp only [WFF.sz] at hφ
          exact truth_all H k ih hl φ (by omega)
      | ex T hT φ =>
          simp only [WFF.sz] at hφ
          exact truth_ex H k ih hl φ (by omega)
      | nu m hm φ =>
          simp only [WFF.sz] at hφ
          exact truth_nu H k ih hl φ (by omega)
      | goto t ha φ =>
          simp only [WFF.sz] at hφ
          change sat _ φ ↔ _
          rw [Holds.goto_iff hl]
          exact ih φ (by omega) (hl.of_in ⟨Tree.Le.refl _, rfl⟩)
      | opn y hy φ =>
          simp only [WFF.sz] at hφ
          exact truth_opn H k ih hl φ (by omega)

/-- ⭐⭐**The truth lemma**: in the canonical model, a formula of a context of the limit is
    satisfied by the canonical environment just when it holds there. -/
theorem truth (H : Henk g S) {Δ : Ctx} (hl : Δ.Lim g) (φ : WFF σ Δ) :
    sat (env H hSer) φ ↔ Holds g S ⟨Δ, φ⟩ :=
  truth_lt H _ φ (Nat.lt_succ_self _) hl

end Canon

end V14
