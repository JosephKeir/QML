import QML.QML_v13_CanonEnv

/-!
# QML v13 — the truth lemma

Spec §5.17.  ⭐In the canonical model, the canonical environment satisfies a formula of a context of
the limit just when it holds there (`truth`).  The induction is on the formula's size (`WFF.sz`),
which moving and instantiating keep: `□`'s body is read along a move to each world it reaches
(`Ctx.push_moves`), `∀`/`∃` are instantiated at a term for the object (or at the Henkin witness),
`◇⁰` opens its witness at the stage where it is opened, and `⇑` stays in the same environment.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Size -/

/-- The number of connectives, quantifiers and modal formers. -/
def WFF.sz : {Γ : Ctx} → WFF σ Γ → ℕ
  | _, .atom _ => 0
  | _, .eq _ _ => 0
  | _, .top => 0
  | _, .bot => 0
  | _, .and φ ψ => φ.sz + ψ.sz + 1
  | _, .or φ ψ => φ.sz + ψ.sz + 1
  | _, .imp φ ψ => φ.sz + ψ.sz + 1
  | _, .all _ φ => φ.sz + 1
  | _, .ex _ φ => φ.sz + 1
  | _, .box φ => φ.sz + 1
  | _, .optx _ _ φ => φ.sz + 1
  | _, .up _ φ => φ.sz + 1

theorem WFF.sz_move {Γ : Ctx} (φ : WFF σ Γ) :
    ∀ {ρ : Pos → Pos} {Γ' : Ctx} (h : Γ.Moves ρ Γ'), (φ.move h).sz = φ.sz := by
  induction φ with
  | atom => intros; rfl
  | eq => intros; rfl
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ => intro ρ Γ' h; simp only [WFF.move, WFF.sz, i₁, i₂]
  | or φ ψ i₁ i₂ => intro ρ Γ' h; simp only [WFF.move, WFF.sz, i₁, i₂]
  | imp φ ψ i₁ i₂ => intro ρ Γ' h; simp only [WFF.move, WFF.sz, i₁, i₂]
  | all T φ ih => intro ρ Γ' h; simp only [WFF.move, WFF.sz, ih]
  | ex T φ ih => intro ρ Γ' h; simp only [WFF.move, WFF.sz, ih]
  | box φ ih => intro ρ Γ' h; simp only [WFF.move, WFF.sz, ih]
  | optx y hy φ ih => intro ρ Γ' h; simp only [WFF.move, WFF.sz, ih]
  | up hh φ ih => intro ρ Γ' h; simp only [WFF.move, WFF.sz, ih]

theorem WFF.sz_mono {Γ : Ctx} (φ : WFF σ Γ) : ∀ {Γ' : Ctx} (h : Γ.Le Γ'), (φ.mono h).sz = φ.sz := by
  induction φ with
  | atom => intros; rfl
  | eq => intros; rfl
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ => intro Γ' h; simp only [WFF.mono, WFF.sz, i₁, i₂]
  | or φ ψ i₁ i₂ => intro Γ' h; simp only [WFF.mono, WFF.sz, i₁, i₂]
  | imp φ ψ i₁ i₂ => intro Γ' h; simp only [WFF.mono, WFF.sz, i₁, i₂]
  | all T φ ih => intro Γ' h; simp only [WFF.mono, WFF.sz, ih]
  | ex T φ ih => intro Γ' h; simp only [WFF.mono, WFF.sz, ih]
  | box φ ih => intro Γ' h; simp only [WFF.mono, WFF.sz, ih]
  | optx y hy φ ih => intro Γ' h; simp only [WFF.mono, WFF.sz, ih]
  | up hh φ ih => intro Γ' h; simp only [WFF.mono, WFF.sz, ih]

theorem WFF.sz_subst {Γ : Ctx} (φ : WFF σ Γ) :
    ∀ {θ : Subst σ} {Δ : Ctx} (h : θ.OnC Γ Δ), (φ.subst θ h).sz = φ.sz := by
  induction φ with
  | atom => intros; rfl
  | eq => intros; rfl
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ => intro θ Δ h; simp only [WFF.subst, WFF.sz, i₁, i₂]
  | or φ ψ i₁ i₂ => intro θ Δ h; simp only [WFF.subst, WFF.sz, i₁, i₂]
  | imp φ ψ i₁ i₂ => intro θ Δ h; simp only [WFF.subst, WFF.sz, i₁, i₂]
  | all T φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]
  | ex T φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]
  | box φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]
  | optx y hy φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]
  | up hh φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]

theorem WFF.sz_inst {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T)) (t : Term σ Γ.toView T) :
    (φ.inst t).sz = φ.sz := WFF.sz_subst φ _

theorem WFF.sz_instFresh {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T)) :
    φ.instFresh.sz = φ.sz := by
  unfold WFF.instFresh
  rw [WFF.sz_inst, WFF.sz_mono]

/-- `¬∀φ ⊢ ∃¬φ`. -/
def Proof.ex_neg_of_not_all {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T)) :
    Proof σ Γ [⟨Γ, (WFF.all T φ).neg⟩] (.ex T φ.neg) := by
  have inc := (Γ.le_addEntry (.decl T)).inc
  have e : φ.move (inc.moves.bind T) = φ.mono ((Γ.le_addEntry (.decl T)).bind T) :=
    WFF.move_id φ _ _ fun _ _ => rfl
  refine Proof.raa (.imp_elim (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    (.all_intro (Proof.raa (.imp_elim (.ax (List.mem_cons_of_mem _ List.mem_cons_self) inc)
      (.ex_intro (Term.eta T _ (Γ.toView.ty_newRoot T)) ?_)))))
  change Proof σ _ _ (WFF.inst (φ.move (inc.moves.bind T)) _).neg
  rw [e]
  exact Proof.hyp List.mem_cons_self

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)} {H : Henk g S}

/-! ## Relations -/

theorem Spine.ofFn_cons_fillR {V : View} {k : ℕ} (a : Term σ V .Var) (ss : Fin k → Term σ V .Var)
    (r : Rel σ V (k + 1)) :
    (Spine.ofFn (Fin.cons a ss : Fin (k + 1) → Term σ V .Var)).fillR r =
      (Spine.ofFn ss).fillR (.eval r a) := by
  simp only [Spine.ofFn, Spine.fillR, Fin.cons_zero, Fin.cons_succ]

/-- ⭐**A relation application's value**, along a move into a stage. -/
theorem Rel.interp_canon {V : View} {k : ℕ} :
    (r : Rel σ V k) → {ρ : Pos → Pos} → {n : ℕ} → {w : g.World} → {h : (g.L n).Has w.1} →
    (M : V.Moves ρ (g.cx n w.1 h).toView) →
    ∃ P : (Fin k → Obj (σ := σ) g S w.1 .Var) → Prop,
      Rel.interp ((env H).pull ρ) r = some ⟨w, P⟩ ∧
      ∀ ss : Fin k → Term σ (g.cx n w.1 h).toView .Var,
        (P (fun i => ob (ss i)) ↔
          Holds g S ⟨g.cx n w.1 h, .atom ((Spine.ofFn ss).fillR (Rel.move M r))⟩)
  | .R r, ρ, n, w, h, M => by
      obtain ⟨r, rfl⟩ := r
      refine ⟨fun args => relObj g S w.1 r args, ?_, fun ss => relObj_ob r ss⟩
      have e : ((env H).pull ρ).world V.focus = w := by
        change wd g (ρ V.focus) = w; rw [← M.focus]; exact wd_world w
      simp only [Rel.interp]
      rw [e]
      rfl
  | .eval r t, ρ, n, w, h, M => by
      obtain ⟨P, hP, hss⟩ := Rel.interp_canon r M
      refine ⟨fun args => P (Fin.cons (ob (Term.move M t)) args), ?_, fun ss => ?_⟩
      · simp only [Rel.interp, hP, Option.bind_some, Term.interp_canon t M]
        change ((Frame.Obj.as w .Var (⟨w, .Var, ob (Term.move M t)⟩ : (cframe H).Obj)).map _) = _
        rw [Frame.Obj.as_mk, Option.map_some]
        rfl
      · have := hss (Fin.cons (Term.move M t) ss)
        have e : (fun i => ob (S := S) ((Fin.cons (Term.move M t) ss :
            Fin (k + 1) → Term σ (g.cx n w.1 h).toView .Var) i)) =
            Fin.cons (ob (Term.move M t)) (fun i => ob (ss i)) := by
          funext i
          refine Fin.cases ?_ (fun i => ?_) i
          · simp only [Fin.cons_zero]
          · simp only [Fin.cons_succ]
        rw [e, Spine.ofFn_cons_fillR] at this
        exact this

/-! ## Contexts of the limit -/

theorem env_pull_id : (env H).pull (fun p => p) = env H := rfl

/-- A weakened formula is satisfied where the formula is. -/
theorem sat_wk {Δ Δ' : Ctx} (inc : Δ.Inc Δ') (φ : WFF σ Δ) :
    sat (env H) (φ.wk inc) ↔ sat (env H) φ :=
  sat_move φ inc.moves (env H)

theorem Lim.in_stage {Δ : Ctx} (hl : Δ.Lim g) : ∃ n, Δ.In (g.C n) :=
  hl.imp fun _ h => ⟨h.tree, h.sd⟩

theorem lim_on {Δ : Ctx} {n : ℕ} (hin : Δ.In (g.C n)) : (Δ.on (g.C n) hin).Lim g :=
  ⟨n, ⟨Tree.Le.refl _, rfl⟩⟩

/-- A context of a stage, without its walk: a place where terms are read. -/
theorem cx_le_on {Δ : Ctx} {n : ℕ} (hin : Δ.In (g.C n)) (hf : (g.L n).Has Δ.focus) :
    (g.cx n Δ.focus hf).Le (Δ.on (g.C n) hin) := ⟨⟨.refl _, rfl, rfl⟩, rfl, List.nil_prefix⟩

/-- The canonical environment fits every tree of the limit. -/
theorem env_fits_lim {Δ : Ctx} (hl : Δ.Lim g) : (env H).Fits Δ.tree := by
  obtain ⟨n, hin⟩ := Lim.in_stage hl
  exact (env_fits n).anti hin.tree

/-! ## Atoms -/

theorem truth_atom {Δ : Ctx} (hl : Δ.Lim g) (r : Rel σ Δ.toView 0) :
    sat (env H) (.atom r) ↔ Holds g S ⟨Δ, .atom r⟩ := by
  obtain ⟨n, hin⟩ := Lim.in_stage hl
  have hf : (g.L n).Has Δ.focus := hin.tree.sk.has _ Δ.here
  have M : Δ.toView.Moves (fun p => p) (g.cx n (⟨Δ.focus, n, hf⟩ : g.World).1 hf).toView :=
    (Ctx.inc_on hin).view.moves
  obtain ⟨P, hP, hss⟩ := Rel.interp_canon (H := H) r M
  have e : (Fin.elim0 : Fin 0 → Obj (σ := σ) g S Δ.focus .Var) =
      fun i => ob (Fin.elim0 i : Term σ (g.cx n Δ.focus hf).toView .Var) := funext fun i => i.elim0
  have hs := hss Fin.elim0
  rw [← e] at hs
  change (∃ P', Rel.interp ((env H).pull fun p => p) r = some P' ∧ P'.2 Fin.elim0) ↔ _
  rw [hP, ← Holds.wk_iff (Ctx.inc_on hin) (lim_on hin),
    ← Holds.mono_iff (cx_le_on hin hf) (lim_on hin)] at *
  refine ⟨fun ⟨P', e', hp⟩ => ?_, fun h => ⟨_, rfl, ?_⟩⟩
  · cases e'
    have := hs.mp hp
    simp only [WFF.mono, Rel.mono_self] at this
    exact this
  · refine hs.mpr ?_
    simp only [WFF.mono, Rel.mono_self]
    exact h

/-! ## Equality, the connectives, `⇑` -/

theorem truth_eq {Δ : Ctx} (hl : Δ.Lim g) (s t : Term σ Δ.toView .Var) :
    sat (env H) (.eq s t) ↔ Holds g S ⟨Δ, .eq s t⟩ := by
  obtain ⟨n, hin⟩ := Lim.in_stage hl
  have hf : (g.L n).Has Δ.focus := hin.tree.sk.has _ Δ.here
  have M : Δ.toView.Moves (fun p => p) (g.cx n (⟨Δ.focus, n, hf⟩ : g.World).1 hf).toView :=
    (Ctx.inc_on hin).view.moves
  have key : ob (S := S) (Term.move M s) = ob (Term.move M t) ↔ Holds g S ⟨Δ, .eq s t⟩ := by
    rw [ob_eq_iff, EqAt, ← Holds.wk_iff (Ctx.inc_on hin) (lim_on hin),
      ← Holds.mono_iff (cx_le_on hin hf) (lim_on hin)]
    simp only [WFF.eqH, WFF.mono, Term.mono_self, WFF.wk, WFF.move]
  change (∃ o, Term.interp ((env H).pull fun p => p) s = some o ∧
    Term.interp ((env H).pull fun p => p) t = some o) ↔ _
  rw [Term.interp_canon s M, Term.interp_canon t M, ← key]
  constructor
  · rintro ⟨o, h₁, h₂⟩
    exact Frame.Obj.mk_inj (F := (cmodel H).frame) (Option.some.inj (h₁.trans h₂.symm))
  · intro e
    exact ⟨_, rfl, by rw [show val H (⟨Δ.focus, n, hf⟩ : g.World) .Var (Term.move M t) =
      val H (⟨Δ.focus, n, hf⟩ : g.World) .Var (Term.move M s) from e.symm]⟩

theorem truth_top {Δ : Ctx} (hl : Δ.Lim g) : sat (env H) (.top : WFF σ Δ) ↔ Holds g S ⟨Δ, .top⟩ :=
  ⟨fun _ => Holds.top hl, fun _ => trivial⟩

theorem truth_bot {Δ : Ctx} : sat (env H) (.bot : WFF σ Δ) ↔ Holds g S ⟨Δ, .bot⟩ :=
  ⟨fun h => h.elim, fun h => H.cons Δ h⟩

theorem holds_up_iff {Δ : Ctx} (hl : Δ.Lim g) (hh : Δ.past ≠ []) (φ : WFF σ (Δ.down hh)) :
    Holds g S ⟨Δ, .up hh φ⟩ ↔ Holds g S ⟨Δ.down hh, φ⟩ := by
  have hd : (Δ.down hh).Lim g := hl.of_in ⟨Tree.Le.refl _, rfl⟩
  constructor
  · intro h
    exact Holds.cut hd (fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨Tree.Le.refl _, rfl⟩)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact h)
      (.up_elim hh (Proof.hyp List.mem_cons_self))
  · intro h
    exact Holds.cut hl (fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨Tree.Le.refl _, rfl⟩)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact h)
      (.up_intro hh (Proof.hyp List.mem_cons_self))

/-! ## `◇⁰` -/

/-! ## `□`'s body -/

/-- `□`'s body, read at `l` from the stage `K`. -/
theorem body_moves {Δ : Ctx} {K : ℕ} (hin : Δ.In (g.C K)) {l : Pos}
    (ha : (g.L K).Arrow Δ.focus l) :
    Δ.push.Moves (upd (fun p => p) Δ.new l) ((Δ.on (g.C K) hin).go l ha) :=
  Ctx.push_moves (Ctx.inc_on hin) ha ((g.C K).thawed _ ha.has.2)

theorem body_lim {Δ : Ctx} {K : ℕ} (hin : Δ.In (g.C K)) {l : Pos}
    (ha : (g.L K).Arrow Δ.focus l) : ((Δ.on (g.C K) hin).go l ha).Lim g :=
  ⟨K, ⟨Tree.Le.refl _, rfl⟩⟩

section Step

variable (k : ℕ) (ih : ∀ {Δ' : Ctx} (ψ : WFF σ Δ'), ψ.sz < k → Δ'.Lim g →
  (sat (env H) ψ ↔ Holds g S ⟨Δ', ψ⟩))
include ih

/-- `◇⁰` where its witness is opened in the context's own tree. -/
theorem truth_optx_open {Δ : Ctx} (hl : Δ.Lim g) {y : VarSymb} (hy : ∃ X, Δ.Wit y X)
    (ho : Δ.tree.Opened y) (φ : WFF σ (Δ.openW y hy)) (hφ : φ.sz < k) :
    sat (env H) (.optx y hy φ) ↔ Holds g S ⟨Δ, .optx y hy φ⟩ := by
  have hle := Ctx.openW_le hy ho
  have hl' : (Δ.openW y hy).Lim g := hl.of_in ⟨hle.view.tree, hle.sd⟩
  have hs : ((env H).get y).isSome := (env_fits_lim hl).opened y ho
  have key : Holds g S ⟨Δ, .optx y hy φ⟩ ↔ Holds g S ⟨Δ, φ.mono hle⟩ :=
    ⟨fun h => h.map (Proof.optx_open ho (Proof.hyp List.mem_cons_self)),
      fun h => h.map (.optx_intro hy ho (Proof.hyp List.mem_cons_self))⟩
  change ((env H).get y).isSome ∧ sat (env H) φ ↔ _
  rw [key, Holds.mono_iff hle hl, ← ih φ hφ hl']
  exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

theorem truth_optx {Δ : Ctx} (hl : Δ.Lim g) {y : VarSymb} (hy : ∃ X, Δ.Wit y X)
    (φ : WFF σ (Δ.openW y hy)) (hφ : φ.sz < k) :
    sat (env H) (.optx y hy φ) ↔ Holds g S ⟨Δ, .optx y hy φ⟩ := by
  obtain ⟨n, hin⟩ := Lim.in_stage hl
  obtain ⟨X, hX⟩ := hy
  have hW : (g.L n).Wit y X := hin.tree.wit hX.2
  by_cases hop : ∃ m, (g.L m).Opened y
  · obtain ⟨m, hm⟩ := hop
    have hinK : Δ.In (g.C (max n m)) := hin.trans (g.mono_in (Nat.le_max_left n m))
    rw [← sat_wk (Ctx.inc_on hinK), ← Holds.wk_iff (Ctx.inc_on hinK) (lim_on hinK)]
    have ho : (Δ.on (g.C (max n m)) hinK).tree.Opened (y.move fun p => p) := by
      rw [VarSymb.move_self]; exact (g.mono (Nat.le_max_right n m)).opened hm
    exact truth_optx_open k ih (lim_on hinK) _ ho _ (by rw [WFF.sz_move]; exact hφ)
  · have hs : ¬ ((env H).get y).isSome := fun h => hop ((get_wit y hW).mp h)
    refine ⟨fun h => absurd h.1 hs, fun h => absurd ?_ hop⟩
    obtain ⟨k', hx, hy', hk⟩ := H.optx (h.map (Proof.optx_top (Proof.hyp List.mem_cons_self)))
    obtain ⟨K, hK⟩ := hk.lim
    have ho : (g.L K).Opened (y.move fun p => p) :=
      hK.tree.opened ((Δ.on (g.C k') hx).opened_openW _ hy')
    rw [VarSymb.move_self] at ho
    exact ⟨K, ho⟩

/-! ## `□` -/

/-- `□`'s body at a world it reaches. -/
theorem truth_body {Δ : Ctx} (φ : WFF σ Δ.push) (hφ : φ.sz < k) {K : ℕ} (hin : Δ.In (g.C K))
    (v : g.World) (ha : (g.L K).Arrow Δ.focus v.1) :
    sat ((env H).push Δ.new v) φ ↔
      Holds g S ⟨(Δ.on (g.C K) hin).go v.1 ha, φ.move (body_moves hin ha)⟩ := by
  exact (sat_agree φ (push_agree (env H) (fun p => p) (V := Δ.toView) false (env_world v))).trans
    ((sat_move φ (body_moves hin ha) (env H)).symm.trans
      (ih _ (by rw [WFF.sz_move]; exact hφ) (body_lim hin ha)))

omit ih in
/-- `□` read along a move. -/
theorem holds_body {Δ : Ctx} {φ : WFF σ Δ.push} (h : Holds g S ⟨Δ, .box φ⟩) {K : ℕ}
    (hin : Δ.In (g.C K)) {l : Pos} (ha : (g.L K).Arrow Δ.focus l) :
    Holds g S ⟨(Δ.on (g.C K) hin).go l ha, φ.move (body_moves hin ha)⟩ := by
  refine Holds.cut (body_lim hin ha) (fun x hx => by
      rw [List.mem_singleton.mp hx]; exact ⟨hin.tree, hin.sd⟩)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact h)
    (Proof.cast ?_ (Proof.box_elim (Γ := Δ.on (g.C K) hin) ha
      (.ax (Γ' := Δ) (ψ := .box φ) (List.mem_singleton_self _) (Ctx.inc_on hin))))
  unfold WFF.goto
  exact WFF.move_move φ _ _ _ (upd_comp_new (V := Δ.toView) (f := false)
    (fun hb => (Δ.on (g.C K) hin).toView.not_has_new (hin.tree.sk.has _ hb)))

theorem truth_box {Δ : Ctx} (hl : Δ.Lim g) (φ : WFF σ Δ.push) (hφ : φ.sz < k) :
    sat (env H) (.box φ) ↔ Holds g S ⟨Δ, .box φ⟩ := by
  obtain ⟨n, hin⟩ := Lim.in_stage hl
  have hf : (g.L n).Has Δ.focus := hin.tree.sk.has _ Δ.here
  have hw : ((env H).world Δ.focus).1 = Δ.focus := wd_pos hf
  change (∀ v : g.World, Acc g ((env H).world Δ.focus).1 v.1 → sat ((env H).push Δ.new v) φ) ↔ _
  rw [hw]
  constructor
  · intro hs
    by_contra hn
    have hneg : Holds g S ⟨Δ, (WFF.box φ).neg⟩ := (H.comp Δ hl _).resolve_left hn
    obtain ⟨k', hx, hk⟩ := H.box hneg
    obtain ⟨K₀, hK₀⟩ := hk.lim
    have l₁ := Nat.le_max_left K₀ k'
    have hC : ((Δ.on (g.C k') hx).push).In (g.C (max K₀ k')) :=
      ⟨(hK₀.up l₁).tree, (hK₀.up l₁).sd⟩
    have hu : (g.L (max K₀ k')).Has (Δ.on (g.C k') hx).new :=
      hC.tree.sk.has _ (Δ.on (g.C k') hx).push.here
    have ha : (g.L (max K₀ k')).Arrow Δ.focus (Δ.on (g.C k') hx).new :=
      hC.tree.arrow ((Δ.on (g.C k') hx).toView.arrow_push false)
    have hinK : Δ.In (g.C (max K₀ k')) := hx.trans (g.mono_in (Nat.le_max_right K₀ k'))
    have hb := (truth_body k ih φ hφ hinK ⟨_, _, hu⟩ ha).mp (hs _ ⟨_, ha⟩)
    have inc : ((Δ.on (g.C k') hx).push).Inc ((Δ.on (g.C (max K₀ k')) hinK).go _ ha) :=
      ⟨⟨hC.tree, rfl⟩, hC.sd, List.prefix_refl _⟩
    have hk' := (Holds.wk_iff inc (body_lim hinK ha)).mpr hk
    have e : ((φ.move ((Ctx.inc_on hx).moves.push)).neg).wk inc =
        (φ.move (body_moves hinK ha)).neg := by
      change WFF.neg (WFF.move _ (WFF.move _ φ)) = _
      exact congrArg WFF.neg (WFF.move_move φ _ _ (body_moves hinK ha) (fun _ _ => rfl))
    rw [e] at hk'
    exact Holds.not_both H.cons hb hk'
  · intro h v hv
    obtain ⟨K, hK, ha⟩ := hv.at_stage n
    have hinK : Δ.In (g.C K) := hin.trans (g.mono_in hK)
    exact (truth_body k ih φ hφ hinK v ha).mpr (holds_body h hinK ha)

/-! ## Quantifiers -/

omit ih in
/-- A binder's body, weakened: the slot keeps its object. -/
theorem sat_bind_wk {Δ Δ' : Ctx} (inc : Δ.Inc Δ') {T : VarType} (φ : WFF σ (Δ.bind T))
    (o : (cframe H).Obj) :
    sat ((env H).set ⟨Δ'.focus, .bnd Δ'.sd⟩ o) (φ.move (inc.moves.bind T)) ↔
      sat ((env H).set ⟨Δ.focus, .bnd Δ.sd⟩ o) φ :=
  (sat_move φ _ _).trans (sat_agree φ (Env.pull_set inc.moves (env H) T o))

omit ih in
/-- An object of the focus's world is a term's value, at a later stage. -/
theorem term_of_obj {Δ : Ctx} {n : ℕ} (hin : Δ.In (g.C n)) {T : VarType}
    (x : (cframe H).Dom T (wd g Δ.focus)) :
    ∃ m, ∃ hinm : Δ.In (g.C m), ∃ t : Term σ (Δ.on (g.C m) hinm).toView T,
      Term.interp (env H) t = some ⟨wd g Δ.focus, T, x⟩ := by
  have hf : (g.L n).Has Δ.focus := hin.tree.sk.has _ Δ.here
  obtain ⟨m₀, h₀, t₀, rfl⟩ := exists_val (H := H) (wd g Δ.focus) T x
  have l := Nat.le_max_right n m₀
  have hinm : Δ.In (g.C (max n m₀)) := hin.trans (g.mono_in (Nat.le_max_left n m₀))
  have hfm : (g.L (max n m₀)).Has Δ.focus := hinm.tree.sk.has _ Δ.here
  have M₀ : (g.cx m₀ (wd g Δ.focus).1 h₀).toView.Moves (fun p => p)
      (Δ.on (g.C (max n m₀)) hinm).toView := ⟨(wd_pos hf).symm, .of_le (g.mono l)⟩
  have M : (Δ.on (g.C (max n m₀)) hinm).toView.Moves (fun p => p)
      (g.cx (max n m₀) (wd g Δ.focus).1 (wd_has hfm)).toView :=
    ⟨wd_pos hfm, .of_le (Tree.Le.refl _)⟩
  refine ⟨_, hinm, Term.move M₀ t₀, ?_⟩
  refine (Term.interp_canon (H := H) (Term.move M₀ t₀) (w := wd g Δ.focus) M).trans ?_
  rw [Term.move_comp]
  exact congrArg (fun x => some (⟨wd g Δ.focus, T, x⟩ : (cframe H).Obj))
    ((val_move _ T _ (Grow.cx_inc l h₀ (wd_has hfm)).view.moves (fun _ _ => rfl) t₀).trans
      (val_wk _ T l t₀))

omit ih in
/-- A fresh root's object. -/
theorem fresh_obj {Δ : Ctx} {T : VarType} (hl : (Δ.addEntry (.decl T)).Lim g) :
    ∃ x : (cframe H).Dom T (wd g Δ.focus),
      Term.interp (env H) (Term.eta (σ := σ) T _ (Δ.toView.ty_newRoot T) :
        Term σ (Δ.addEntry (.decl T)).toView T) = some ⟨wd g Δ.focus, T, x⟩ := by
  obtain ⟨K, hinK⟩ := Lim.in_stage hl
  have hf : (g.L K).Has Δ.focus := hinK.tree.sk.has _ (Δ.addEntry (.decl T)).here
  have M : (Δ.addEntry (.decl T)).toView.Moves (fun p => p)
      (g.cx K (wd g Δ.focus).1 (wd_has hf)).toView := ⟨wd_pos hf, .of_le hinK.tree⟩
  exact ⟨_, Term.interp_canon (H := H) _ (w := wd g Δ.focus) M⟩

theorem truth_ex {Δ : Ctx} (hl : Δ.Lim g) {T : VarType} (φ : WFF σ (Δ.bind T)) (hφ : φ.sz < k) :
    sat (env H) (.ex T φ) ↔ Holds g S ⟨Δ, .ex T φ⟩ := by
  obtain ⟨n, hin⟩ := Lim.in_stage hl
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨m, hinm, t, ht⟩ := term_of_obj hin x
    have inc := Ctx.inc_on hinm
    rw [← Holds.wk_iff inc (lim_on hinm)]
    have h1 := (sat_bind_wk inc φ _).mpr hx
    have h2 := (sat_inst (Model.full _) (Γ := Δ.on (g.C m) hinm) (env_fits m)
      (φ.move (inc.moves.bind T)) t ht).mpr h1
    have h3 := (ih _ (by rw [WFF.sz_inst, WFF.sz_move]; exact hφ) (lim_on hinm)).mp h2
    exact h3.map (.ex_intro t (Proof.hyp List.mem_cons_self))
  · intro h
    obtain ⟨k', hx, hk⟩ := H.ex h
    have hl₂ := hk.lim
    have h1 := (ih _ (by rw [WFF.sz_instFresh, WFF.sz_move]; exact hφ) hl₂).mpr hk
    obtain ⟨x₀, hx₀⟩ := fresh_obj (H := H) hl₂
    unfold WFF.instFresh at h1
    rw [sat_inst (Model.full _) (env_fits_lim hl₂) _ _ hx₀, sat_mono] at h1
    simp only [Ctx.sd_addEntry] at h1
    exact ⟨_, (sat_bind_wk (Ctx.inc_on hx) φ _).mp h1⟩

theorem truth_all {Δ : Ctx} (hl : Δ.Lim g) {T : VarType} (φ : WFF σ (Δ.bind T)) (hφ : φ.sz < k) :
    sat (env H) (.all T φ) ↔ Holds g S ⟨Δ, .all T φ⟩ := by
  obtain ⟨n, hin⟩ := Lim.in_stage hl
  constructor
  · intro hs
    by_contra hn
    have hneg : Holds g S ⟨Δ, (WFF.all T φ).neg⟩ := (H.comp Δ hl _).resolve_left hn
    obtain ⟨k', hx, hk⟩ := H.ex (hneg.map (Proof.ex_neg_of_not_all φ))
    have hl₂ := hk.lim
    have hk' : Holds g S ⟨_, ((φ.move ((Ctx.inc_on hx).moves.bind T)).instFresh).neg⟩ := hk
    refine (Holds.neg_iff H.cons H.comp hl₂).mp hk' ((ih _ (by
      rw [WFF.sz_instFresh, WFF.sz_move]; exact hφ) hl₂).mp ?_)
    obtain ⟨x₀, hx₀⟩ := fresh_obj (H := H) hl₂
    unfold WFF.instFresh
    rw [sat_inst (Model.full _) (env_fits_lim hl₂) _ _ hx₀, sat_mono]
    simp only [Ctx.sd_addEntry]
    exact (sat_bind_wk (Ctx.inc_on hx) φ _).mpr (hs _)
  · intro h x
    obtain ⟨m, hinm, t, ht⟩ := term_of_obj hin x
    have inc := Ctx.inc_on hinm
    have h2 := ((Holds.wk_iff inc (lim_on hinm)).mpr h).map
      (.all_elim t (Proof.hyp List.mem_cons_self))
    have h3 := (ih _ (by rw [WFF.sz_inst, WFF.sz_move]; exact hφ) (lim_on hinm)).mpr h2
    rw [sat_inst (Model.full _) (Γ := Δ.on (g.C m) hinm) (env_fits m) _ t ht] at h3
    exact (sat_bind_wk inc φ _).mp h3

end Step

/-! ## The truth lemma -/

theorem truth_lt : ∀ (k : ℕ) {Δ : Ctx} (φ : WFF σ Δ), φ.sz < k → Δ.Lim g →
    (sat (env H) φ ↔ Holds g S ⟨Δ, φ⟩)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, Δ, φ, hφ, hl => by
      have ih : ∀ {Δ' : Ctx} (ψ : WFF σ Δ'), ψ.sz < k → Δ'.Lim g →
          (sat (env H) ψ ↔ Holds g S ⟨Δ', ψ⟩) := fun ψ h hl' => truth_lt k ψ h hl'
      cases φ with
      | atom r => exact truth_atom hl r
      | eq s t => exact truth_eq hl s t
      | top => exact truth_top hl
      | bot => exact truth_bot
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
      | all T φ =>
          simp only [WFF.sz] at hφ
          exact truth_all k ih hl φ (by omega)
      | ex T φ =>
          simp only [WFF.sz] at hφ
          exact truth_ex k ih hl φ (by omega)
      | box φ =>
          simp only [WFF.sz] at hφ
          exact truth_box k ih hl φ (by omega)
      | optx y hy φ =>
          simp only [WFF.sz] at hφ
          exact truth_optx k ih hl hy φ (by omega)
      | up hh φ =>
          simp only [WFF.sz] at hφ
          change sat _ φ ↔ _
          rw [holds_up_iff hl hh φ]
          exact ih φ (by omega) (hl.of_in ⟨Tree.Le.refl _, rfl⟩)

/-- ⭐⭐**The truth lemma**: in the canonical model, a formula of a context of the limit is
    satisfied by the canonical environment just when it holds there. -/
theorem truth {Δ : Ctx} (hl : Δ.Lim g) (φ : WFF σ Δ) : sat (env H) φ ↔ Holds g S ⟨Δ, φ⟩ :=
  truth_lt _ φ (Nat.lt_succ_self _) hl

end Canon

end V13
