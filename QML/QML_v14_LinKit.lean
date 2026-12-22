import QML.QML_v14_LinND

/-!
# QML v14 — linear trees: a kit of linear proofs

What the packing's descent and the rules' local facts use (`docs/v14-plan.md` §7.2p, Stage A):
weakening through lists, list conjunctions and disjunctions, case analysis, `ν` read up its own
branch, moves restricted to a path (B and 5 off).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Weakening through the connectives -/

theorem WFF.wk_conj {Γ Γ' : Ctx} (h : Γ.Inc Γ') :
    ∀ l : List (WFF σ Γ), (WFF.conj l).wk h = WFF.conj (l.map (·.wk h))
  | [] => rfl
  | φ :: l => by
      rw [List.map_cons, WFF.conj, WFF.conj, ← WFF.wk_conj h l]
      rfl

theorem WFF.wk_disj {Γ Γ' : Ctx} (h : Γ.Inc Γ') :
    ∀ l : List (WFF σ Γ), (WFF.disj l).wk h = WFF.disj (l.map (·.wk h))
  | [] => rfl
  | φ :: l => by
      rw [List.map_cons, WFF.disj, WFF.disj, ← WFF.wk_disj h l]
      rfl

theorem WFF.wk_imp {Γ Γ' : Ctx} (h : Γ.Inc Γ') (φ ψ : WFF σ Γ) :
    (φ.imp ψ).wk h = (φ.wk h).imp (ψ.wk h) := rfl

theorem WFF.wk_and {Γ Γ' : Ctx} (h : Γ.Inc Γ') (φ ψ : WFF σ Γ) :
    (φ.and ψ).wk h = (φ.wk h).and (ψ.wk h) := rfl

theorem WFF.wk_or {Γ Γ' : Ctx} (h : Γ.Inc Γ') (φ ψ : WFF σ Γ) :
    (φ.or ψ).wk h = (φ.wk h).or (ψ.wk h) := rfl

theorem WFF.wk_bot {Γ Γ' : Ctx} (h : Γ.Inc Γ') : (WFF.bot : WFF σ Γ).wk h = .bot := rfl

theorem WFF.wk_top {Γ Γ' : Ctx} (h : Γ.Inc Γ') : (WFF.top : WFF σ Γ).wk h = .top := rfl

/-! ## Moves along a path -/

/-- ⭐**A move of a tree is a move of a smaller one holding its end** (B and 5 off: moves go up,
    and trees hold their places' parents). -/
theorem Tree.Arrow.restrict (hB : ModalSys.B = false) (h5 : ModalSys.Five = false) {L L' : Tree}
    {bd : ℕ} (hg : L'.Good bd) : ∀ {p q : Pos}, L.Arrow p q → L'.Has q → L'.Arrow p q := by
  have hsuf : ∀ {r q : Pos}, r <:+ q → L'.Has q → L'.Has r := by
    intro r q hs hq
    obtain ⟨t, rfl⟩ := hs
    induction t with
    | nil => exact hq
    | cons b t ih => exact ih (hg.parent b _ hq)
  intro p q h
  induction h with
  | up _ _ => exact fun hq => .up (hg.parent _ _ hq) hq
  | refl hT _ => exact fun hq => .refl hT hq
  | symm hB' _ _ _ => exact absurd (hB ▸ hB') (by decide)
  | trans h4 a₁ _ i₁ i₂ =>
      exact fun hq => .trans h4 (i₁ (hsuf ((Tree.Arrow.suffix hB h5) ‹_›) hq)) (i₂ hq)
  | eucl h5' _ _ _ _ _ => exact absurd (h5 ▸ h5') (by decide)

namespace LinPr

variable {Γ : Ctx} {H : List (Hyp σ)}

/-! ## Lists of formulas -/

theorem conj_intro (hL : Γ.tree.Linear) :
    ∀ l : List (WFF σ Γ), (∀ φ ∈ l, LinPr Γ H φ) → LinPr Γ H (WFF.conj l)
  | [], _ => top_intro hL
  | φ :: l, h => and_intro (h φ List.mem_cons_self)
      (conj_intro hL l fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

theorem conj_elim : ∀ {l : List (WFF σ Γ)} {φ : WFF σ Γ}, LinPr Γ H (WFF.conj l) → φ ∈ l →
    LinPr Γ H φ
  | _ :: _, _, h, .head _ => and_elim1 h
  | _ :: _, _, h, .tail _ hm => conj_elim (and_elim2 h) hm

theorem disj_intro : ∀ {l : List (WFF σ Γ)} {φ : WFF σ Γ}, φ ∈ l → LinPr Γ H φ →
    LinPr Γ H (WFF.disj l)
  | _ :: l, _, .head _, h => or_intro1 (WFF.disj l) h
  | ψ :: _, _, .tail _ hm, h => or_intro2 ψ (disj_intro hm h)

/-- Case analysis over a disjunction of a list. -/
theorem disj_elim {χ : WFF σ Γ} : ∀ {H : List (Hyp σ)} {l : List (WFF σ Γ)}, HypsIn H Γ →
    LinPr Γ H (WFF.disj l) → (∀ φ ∈ l, LinPr Γ (⟨Γ, φ⟩ :: H) χ) → LinPr Γ H χ
  | _, [], _, h, _ => bot_elim rfl χ h
  | H, φ :: l, hin, h, hs => or_elim h (hs φ List.mem_cons_self)
      (disj_elim (hin.cons (Ctx.In.refl Γ)) (hyp h.lin List.mem_cons_self) fun ψ hψ =>
          addHyps (hin.cons (Ctx.In.refl Γ))
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
            (hs ψ (List.mem_cons_of_mem _ hψ)))

/-- ⭐**Classical case analysis.** -/
theorem byCases (ψ : WFF σ Γ) {χ : WFF σ Γ}
    (h₁ : LinPr Γ (⟨Γ, ψ⟩ :: H) χ) (h₂ : LinPr Γ (⟨Γ, ψ.neg⟩ :: H) χ) : LinPr Γ H χ :=
  or_elim (lem h₁.lin ψ) h₁ h₂

/-- One more hypothesis, in front. -/
theorem cons {x : Hyp σ} {φ : WFF σ Γ} (hin : HypsIn H Γ) (h : LinPr Γ H φ) :
    LinPr Γ (x :: H) φ :=
  addHyps hin (fun _ hy => List.mem_cons_of_mem _ hy) h

/-- ⭐**`ν`, read up its own new branch** (as `Proof.Raw.nu_up`), at the top of the path. -/
theorem nu_up {m : Pos} {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)} (ht : Γ.tree.Top m)
    (hin : HypsIn H Γ) (p : LinPr Γ H (.nu m hm φ)) : LinPr (Γ.nu m hm) H φ := by
  have hL : (Γ.nu m hm).tree.Linear := p.lin.add_top ht _ _
  have q := nu_elim (Γ.arrow_nu m hm) (weakTo hL (Γ.inc_nu m hm) hin p)
  have e : ∀ q, (Γ.nu m hm).tree.Has q →
      upd (fun p => p) ((Γ.nu m hm).newAt m) (Γ.newAt m)
        (upd (fun p => p) (Γ.newAt m) ((Γ.nu m hm).newAt m) q) = q := fun q hq => by
    by_cases hc : q = Γ.newAt m
    · subst hc
      rw [upd_self, upd_self]
    · rw [upd_ne hc]
      exact upd_ne ((Γ.nu m hm).toView.ne_newAt hq m)
  exact q.cast (eq_of_heq ((WFF.move_move _ _ (Ctx.Inc.refl _).moves rfl e (fun _ _ => rfl)
    φ).trans (WFF.move_fix _ rfl (fun _ _ => rfl) φ)))

end LinPr

/-! ## `◇⁰` and `□⁰` -/

theorem Ctx.Inc.openW {Γ Γ' : Ctx} (h : Γ.Inc Γ') (y : Addr) (hy : ∃ X, Γ.tree.Wit y X)
    (hy' : ∃ X, Γ'.tree.Wit y X) : (Γ.openW y hy).Inc (Γ'.openW y hy') := by
  refine ⟨h.tree.openW y, h.focus, ?_⟩
  change (Γ.tree.openW y).nextSlot = (Γ'.tree.openW y).nextSlot
  rw [Tree.nextSlot_openW, Tree.nextSlot_openW]
  exact h.sd

theorem Tree.Linear.openW {L : Tree} (h : L.Linear) (y : Addr) : (L.openW y).Linear :=
  h.modify _ _

/-- Weakening through `◇⁰`. -/
theorem WFF.wk_opn {Γ Γ' : Ctx} (h : Γ.Inc Γ') {y : Addr} (hy : ∃ X, Γ.tree.Wit y X)
    (hy' : ∃ X, Γ'.tree.Wit y X) (φ : WFF σ (Γ.openW y hy)) :
    (WFF.opn y hy φ).wk h = WFF.opn y hy' (φ.wk (h.openW y hy hy')) := by
  have key : ∀ (z : Addr) (ez : z = y) (hz : ∃ X, Γ'.tree.Wit z X)
      (N : (Γ.openW y hy).Moves (fun p => p) (Γ'.openW z hz) (fun r => r.name)),
      HEq (WFF.opn z hz (φ.move N)) (WFF.opn y hy' (φ.wk (h.openW y hy hy'))) := by
    intro z ez hz N
    subst ez
    rfl
  exact eq_of_heq (key _ (Addr.move_id y) _ _)

theorem WFF.wk_neg {Γ Γ' : Ctx} (h : Γ.Inc Γ') (φ : WFF σ Γ) : φ.neg.wk h = (φ.wk h).neg := rfl

theorem WFF.wk_boxW {Γ Γ' : Ctx} (h : Γ.Inc Γ') {y : Addr} (hy : ∃ X, Γ.tree.Wit y X)
    (hy' : ∃ X, Γ'.tree.Wit y X) (φ : WFF σ (Γ.openW y hy)) :
    (WFF.boxW y hy φ).wk h = WFF.boxW y hy' (φ.wk (h.openW y hy hy')) := by
  rw [WFF.boxW, WFF.wk_neg, WFF.wk_opn h hy hy']
  rfl

namespace LinPr

variable {Γ : Ctx} {H : List (Hyp σ)}

/-- ⭐**`□⁰` introduced**: `φ` proved with the content opened. -/
theorem boxW_intro {y : Addr} {hy : ∃ X, Γ.tree.Wit y X} {φ : WFF σ (Γ.openW y hy)}
    (hin : HypsIn H Γ) (h : LinPr (Γ.openW y hy) H φ) : LinPr Γ H (WFF.boxW y hy φ) := by
  have hin' : HypsIn H (Γ.openW y hy) := hin.mono (Γ.inc_openW y hy).in
  refine imp_intro (opn_elim (hyp (h.lin.of_le (Γ.inc_openW y hy).tree) List.mem_cons_self) ?_)
  exact imp_elim (hyp h.lin List.mem_cons_self)
    (cons (hin'.cons (Γ.inc_openW y hy).in) (cons hin' h))

/-- ⭐**`□⁰` eliminated**: `φ` once the content is opened. -/
theorem boxW_elim {y : Addr} {hy : ∃ X, Γ.tree.Wit y X} {φ : WFF σ (Γ.openW y hy)}
    (hin : HypsIn H Γ) (h : LinPr Γ H (WFF.boxW y hy φ)) : LinPr (Γ.openW y hy) H φ := by
  have hQ : (Γ.openW y hy).tree.Linear := h.lin.openW y
  have hinQ : HypsIn H (Γ.openW y hy) := hin.mono (Γ.inc_openW y hy).in
  have hyQ : ∃ X, (Γ.openW y hy).tree.Wit y X :=
    hy.elim fun _ hX => ⟨_, (Γ.inc_openW y hy).tree.wit hX⟩
  have hb := (weakTo hQ (Γ.inc_openW y hy) hin h).cast
    (WFF.wk_boxW (Γ.inc_openW y hy) hy hyQ φ)
  refine byCases φ (hyp hQ List.mem_cons_self) ?_
  refine bot_elim rfl φ (imp_elim (cons hinQ hb) (opn_intro (hy.elim fun _ hX => ?_) ?_))
  · exact hX.opened_openW
  · exact (ax (hQ.openW y) List.mem_cons_self ((Γ.openW y hy).inc_openW y hyQ)).cast rfl

end LinPr

/-! ## `∀` at the fresh entry -/

namespace LinPr

variable {Γ : Ctx} {H : List (Hyp σ)}

/-- Change the context along an equation, the formula along the matching `HEq`. -/
theorem ctxCast {Γ' : Ctx} {φ : WFF σ Γ} {φ' : WFF σ Γ'} (e : Γ = Γ') (hφ : HEq φ φ')
    (h : LinPr Γ H φ) : LinPr Γ' H φ' := by
  subst e
  exact h.cast (eq_of_heq hφ)

/-- ⭐**`∀` at the fresh entry** (A1): a `∀` gives its body at a fresh root of the focus, as
    `Proof.Raw.ex_neg_of_not_all`. -/
theorem inst_fresh {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)}
    (hin : HypsIn H Γ) (h : LinPr Γ H (.all T hT φ)) :
    LinPr (Γ.addEntry T hT) H φ.instFresh := by
  have hT' : Γ.toView.WfTy (T.move (fun p => p) (fun r => r.name)) := by
    rw [Ty.move_id]; exact hT
  have key : ∀ T₁ (_ : T₁ = T) (h₁ : Γ.toView.WfTy T₁), Γ.addEntry T₁ h₁ = Γ.addEntry T hT := by
    intro T₁ e h₁; subst e; rfl
  have eE : Γ.addEntry _ hT' = Γ.addEntry T hT := key _ (Ty.move_id T) hT'
  have eL : (Γ.addEntry _ hT').tree = (Γ.addEntry T hT).tree := by rw [eE]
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
  have hL : (Γ.addEntry _ hT').tree.Linear := eL ▸ h.lin.modify _ _
  have w := all_elim (Term.freshEta (σ := σ) Γ _ hT') (weakTo hL inc' hin h)
  have w' : LinPr (Γ.addEntry _ hT') H (WFF.move incE.moves φ.instEta) := by
    rw [← e', e]
    exact w
  refine ctxCast eE ?_ w'
  rw [← WFF.instEta_eq_instFresh]
  exact WFF.move_fix _ eE.symm (fun _ _ => rfl) _

end LinPr

/-! ## Hypotheses discharged, and boxes -/

namespace LinPr

variable {Γ : Ctx} {H : List (Hyp σ)}

/-- Hypotheses at the context itself. -/
abbrev here (Γ : Ctx) (A : List (WFF σ Γ)) : List (Hyp σ) := A.map fun a => ⟨Γ, a⟩

theorem hypsIn_here {A : List (WFF σ Γ)} (hin : HypsIn H Γ) : HypsIn (here Γ A ++ H) Γ :=
  fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact Ctx.In.refl Γ
    · exact hin x hx

/-- ⭐**Hypotheses at the context, discharged** by proofs of them. -/
theorem discharge {A : List (WFF σ Γ)} {B : List (Hyp σ)} {φ : WFF σ Γ} (hin : HypsIn H Γ)
    (hsub : ∀ x ∈ H, x ∈ B) (hA : ∀ a ∈ A, LinPr Γ B a) (h : LinPr Γ (here Γ A ++ H) φ) :
    LinPr Γ B φ := by
  refine (use h.lin (Ctx.Inc.refl Γ) (hypsIn_here hin) (fun i x hi hx => ?_) h).cast
    (WFF.wk_refl φ)
  have hm := List.mem_of_getElem? hi
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    exact (hA a ha).cast (WFF.wk_refl a).symm
  · exact ax (Γ := x.1.on Γ hx) h.lin (hsub x hm) (Ctx.inc_on hx)

/-- The packed box's body context holds the packed context. -/
theorem in_boxCtx (P : Ctx) (b : ℕ) (hb : P.tree.Good b) :
    P.In (WFF.boxCtx (P.withBd b hb)) :=
  ⟨((P.withBd b hb).inc_nu _ (P.withBd b hb).here).tree,
    ((P.withBd b hb).inc_nu _ (P.withBd b hb).here).sd⟩

/-- ⭐**Packed boxes are monotone** (K): what follows from bodies follows from the boxes. -/
theorem pbox_mono {P : Ctx} {b : ℕ} {hb : P.tree.Good b} (ht : P.tree.Top P.focus)
    {A : List (WFF σ (WFF.boxCtx (P.withBd b hb)))} {ψ : WFF σ (WFF.boxCtx (P.withBd b hb))}
    (hin : HypsIn H P) (h : LinPr (WFF.boxCtx (P.withBd b hb)) (here _ A ++ H) ψ) :
    LinPr P (here P (A.map (P.pbox b hb)) ++ H) (P.pbox b hb ψ) := by
  have hPW : P.Inc (P.withBd b hb) := ⟨Tree.Le.refl _, rfl, rfl⟩
  have hB : HypsIn (here P (A.map (P.pbox b hb)) ++ H) P := hypsIn_here hin
  have hBW := hB.mono hPW.in
  have hBQ := hB.mono (in_boxCtx P b hb)
  have hW : (P.withBd b hb).tree.Linear := h.lin.of_le
    ((P.withBd b hb).inc_nu _ (P.withBd b hb).here).tree
  refine weakTo (Γ' := P) hW (P.inc_withBd b hb) hBW (nu_intro (goto_intro ?_))
  refine discharge (hin.mono (in_boxCtx P b hb)) (fun x hx => List.mem_append_right _ hx)
    (fun a ha => ?_) h
  have hm : (⟨P, P.pbox b hb a⟩ : Hyp σ) ∈ here P (A.map (P.pbox b hb)) ++ H :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩)
  have q : LinPr (P.withBd b hb) (here P (A.map (P.pbox b hb)) ++ H) (WFF.box a) :=
    (ax hW hm hPW).cast (by rw [Ctx.pbox, WFF.wk_trans]; exact WFF.wk_refl _)
  exact goto_elim (nu_up ht hBW q)

end LinPr

end V14
