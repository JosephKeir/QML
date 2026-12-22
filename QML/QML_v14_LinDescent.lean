import QML.QML_v14_LinAbs

/-!
# QML v14 — linear trees: the descent

The packing of a conclusion follows linearly from the packings of its premises, built from it
(`docs/v14-plan.md` §7.2p, Stage A), once it does at the rule's place:

* `Sq`: a sequent; `PremOK`: a premise agreeing with the conclusion off the subtree of the
  rule's place `p`.
* `AncOK`: the hypotheses carry the left formulas of the places above, as their packed
  conjunctions at their own packed contexts.
* `Mirror`: packings of the premises at `P`, from which `φ` follows linearly.
* ⭐`descent`: from the local fact at `p` (`LocalOK`), a mirror of every packing at a place on
  the way to `p`.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Positions -/

theorem List.exists_cons_suffix_of_ne {q p : Pos} (h : q <:+ p) (hne : q ≠ p) :
    ∃ c, c :: q <:+ p := by
  obtain ⟨l, rfl⟩ := h
  rcases List.eq_nil_or_concat l with rfl | ⟨l', c, rfl⟩
  · exact absurd rfl hne
  · exact ⟨c, l', by simp⟩

/-- Off the path's child: another child's subtree misses `p`. -/
theorem List.not_suffix_of_sibling {q p r : Pos} {b c : ℕ} (hc : c :: q <:+ p) (hb : b ≠ c)
    (hr : b :: q <:+ r) : ¬ p <:+ r := fun hp => by
  rcases List.suffix_or_suffix_of_suffix hp hr with h | h
  · have := (hc.trans h).eq_of_length (by simp)
    exact hb (List.cons.inj this).1.symm
  · have := (List.suffix_of_suffix_length_le h hc (by simp)).eq_of_length (by simp)
    exact hb (List.cons.inj this).1

/-- Above the rule's place, off its subtree. -/
theorem List.not_suffix_of_strict {q p : Pos} (h : q <:+ p) (hne : q ≠ p) : ¬ p <:+ q :=
  fun h' => hne (h.eq_of_length (Nat.le_antisymm h.length_le h'.length_le))

theorem Tree.Good.has_suffix {L : Tree} {bd : ℕ} (hg : L.Good bd) {p : Pos} (hp : L.Has p) :
    ∀ {q : Pos}, q <:+ p → L.Has q := by
  intro q ⟨l, e⟩
  subst e
  induction l with
  | nil => exact hp
  | cons c l ih => exact ih (hg.parent c _ hp)

/-! ## Sequents and premises -/

/-- A sequent. -/
structure Sq (σ : Signature) where
  C : Ctx
  Δ : List (Hyp σ)
  Θ : List (Hyp σ)

abbrev Sq.Packs (S : Sq σ) (P : Ctx) (φ : WFF σ P) : Prop := V14.Packs S.C S.Δ S.Θ P φ

abbrev Sq.Boxes (S : Sq σ) (P : Ctx) (cs : List ℕ) (bs : List (WFF σ P)) : Prop :=
  V14.Boxes S.C S.Δ S.Θ P cs bs

/-- ⭐**A premise agreeing with the conclusion** off the subtree of the rule's place. -/
structure PremOK (S S' : Sq σ) (p : Pos) : Prop where
  inc : S.C.In S'.C
  lay : ∀ r, ¬ p <:+ r → S'.C.tree.at r = S.C.tree.at r
  kids : ∀ r, ¬ p <:+ r → S'.C.tree.kids r = S.C.tree.kids r
  left : ∀ r, ¬ p <:+ r → Hyps.at S'.Δ r = Hyps.at S.Δ r
  right : ∀ r, ¬ p <:+ r → Hyps.at S'.Θ r = Hyps.at S.Θ r

theorem PremOK.agree {S S' : Sq σ} {p q : Pos} (h : PremOK S S' p)
    (hq : ∀ r, q <:+ r → ¬ p <:+ r) : SeqAgree S.C S'.C S.Δ S.Θ S'.Δ S'.Θ q :=
  ⟨h.inc, fun r hr => h.lay r (hq r hr), fun r hr => h.kids r (hq r hr),
    fun r hr => h.left r (hq r hr), fun r hr => h.right r (hq r hr)⟩

/-! ## Boxes, split and joined -/

theorem Boxes.append {C : Ctx} {Δ Θ : List (Hyp σ)} {P : Ctx} :
    ∀ {cs₁ cs₂ : List ℕ} {bs₁ bs₂ : List (WFF σ P)}, Boxes C Δ Θ P cs₁ bs₁ →
      Boxes C Δ Θ P cs₂ bs₂ → Boxes C Δ Θ P (cs₁ ++ cs₂) (bs₁ ++ bs₂)
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, .cons hb h hbs, h₂ => .cons hb h (Boxes.append hbs h₂)

/-- ⭐**A box picked out.** -/
theorem Boxes.split {C : Ctx} {Δ Θ : List (Hyp σ)} {P : Ctx} :
    ∀ {cs : List ℕ} {bs : List (WFF σ P)}, Boxes C Δ Θ P cs bs →
      ∀ (cs₁ : List ℕ) (c : ℕ) (cs₂ : List ℕ), cs = cs₁ ++ c :: cs₂ →
      ∃ (bs₁ bs₂ : List (WFF σ P)) (hb : P.tree.Good c)
        (ψ : WFF σ (WFF.boxCtx (P.withBd c hb))),
        bs = bs₁ ++ P.pbox c hb ψ :: bs₂ ∧ Boxes C Δ Θ P cs₁ bs₁ ∧
        Packs C Δ Θ (WFF.boxCtx (P.withBd c hb)) ψ ∧ Boxes C Δ Θ P cs₂ bs₂
  | _, _, .nil, cs₁, _, _, e => by cases cs₁ <;> cases e
  | _, _, .cons hb h hbs, [], c, cs₂, e => by
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ⟨[], _, hb, _, rfl, .nil, h, hbs⟩
  | _, _, .cons hb h hbs, b :: cs₁, c, cs₂, e => by
      obtain ⟨rfl, e'⟩ := List.cons.inj e
      obtain ⟨bs₁, bs₂, hb', ψ, rfl, h₁, hψ, h₂⟩ := Boxes.split hbs cs₁ c cs₂ e'
      exact ⟨_ :: bs₁, bs₂, hb', ψ, rfl, .cons hb h h₁, hψ, h₂⟩

/-- Boxes for children whose subtrees agree. -/
theorem Boxes.mono' {C C' : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} {P : Ctx} :
    ∀ {cs : List ℕ} {bs : List (WFF σ P)}, Boxes C Δ Θ P cs bs →
      (∀ b ∈ cs, SeqAgree C C' Δ Θ Δ' Θ' (b :: P.focus)) → Boxes C' Δ' Θ' P cs bs
  | _, _, .nil, _ => .nil
  | _, _, .cons hb h hbs, hA =>
      .cons hb (Packs.mono h (hA _ List.mem_cons_self))
        (Boxes.mono' hbs fun b hb => hA b (List.mem_cons_of_mem _ hb))

/-! ## Paths and the places above -/

/-- ⭐**A packed context on a path through `C`'s tree**: its tree is linear, its focus at the
    top, above the focus its layers are `C`'s, and its next bound slot is `C`'s. -/
structure PathOK (C P : Ctx) : Prop where
  lin : P.tree.Linear
  top : P.tree.Top P.focus
  agree : ∀ q, P.tree.Has q → q ≠ P.focus → P.tree.at q = C.tree.at q
  sd : P.sd = C.sd

theorem PathOK.modify {C P P' : Ctx} (h : PathOK C P) {f : Layer → Layer}
    (hL : P'.tree = P.tree.modify f P.focus) (hf : P'.focus = P.focus) (hsd : P'.sd = P.sd) :
    PathOK C P' := by
  refine ⟨hL ▸ h.lin.modify _ _, hf ▸ hL ▸ h.top.modify _ _, fun q hq hne => ?_,
    hsd.trans h.sd⟩
  rw [hL] at hq ⊢
  rw [Tree.at_modify, if_neg (hf ▸ hne)]
  exact h.agree q (Tree.has_modify_iff.mp hq) (hf ▸ hne)

theorem PathOK.addEntry {C P : Ctx} (h : PathOK C P) (T : Ty) (hT : P.toView.WfTy T) :
    PathOK C (P.addEntry T hT) :=
  h.modify rfl rfl (P.inc_addEntry T hT).sd.symm

theorem PathOK.openW {C P : Ctx} (h : PathOK C P) {y : Addr} (hy : ∃ X, P.tree.Wit y X)
    (e : y.pos = P.focus) : PathOK C (P.openW y hy) :=
  h.modify (f := Layer.openF y) (by
    change P.tree.modify (Layer.openF y) y.pos = _
    rw [e]) rfl (P.inc_openW y hy).sd.symm

theorem PathOK.boxCtx {C P : Ctx} (h : PathOK C P) (hl : P.tree.at P.focus = C.tree.at P.focus)
    (b : ℕ) (hb : P.tree.Good b) : PathOK C (WFF.boxCtx (P.withBd b hb)) := by
  refine ⟨h.lin.add_top h.top _ _, h.top.add _ _, fun q hq hne => ?_,
    (LinPr.in_boxCtx P b hb).sd.symm.trans h.sd⟩
  change (P.tree.add (b :: P.focus) false).at q = _
  rw [Tree.at_add, if_neg (show q ≠ b :: P.focus from hne)]
  have hq' : P.tree.Has q := (Tree.has_add hq).resolve_left hne
  by_cases e : q = P.focus
  · rw [e]; exact hl
  · exact h.agree q hq' e

/-- ⭐**The left formulas above**, as hypotheses: for each place strictly above the focus, the
    packed conjunction of its left formulas at its packed context, which the context refocused
    there includes. -/
def AncOK (C : Ctx) (Δ : List (Hyp σ)) (H : List (Hyp σ)) (P : Ctx) : Prop :=
  ∀ m, m <:+ P.focus → m ≠ P.focus → ∃ (hm : P.tree.Has m) (Pm : Ctx) (ls : List (WFF σ Pm)),
    ⟨Pm, WFF.conj ls⟩ ∈ H ∧ Pm.Inc (P.atP m hm) ∧ List.Forall₂ (Emb C Pm) ls (Hyps.at Δ m)

/-- Refocused contexts, along a larger tree. -/
theorem Ctx.inc_atP {P P' : Ctx} (hL : P.tree.Le P'.tree) (hsd : P.sd = P'.sd) {m : Pos}
    (hm : P.tree.Has m) (hm' : P'.tree.Has m) : (P.atP m hm).Inc (P'.atP m hm') :=
  ⟨hL, rfl, hsd⟩

/-- The places above stay above, along a larger tree with the same focus. -/
theorem AncOK.mono {C : Ctx} {Δ H H' : List (Hyp σ)} {P P' : Ctx} (h : AncOK C Δ H P)
    (hL : P.tree.Le P'.tree) (hsd : P.sd = P'.sd) (hf : P'.focus = P.focus)
    (hH : ∀ x ∈ H, x ∈ H') : AncOK C Δ H' P' := fun m hm hne => by
  obtain ⟨hmP, Pm, ls, hx, hi, hls⟩ := h m (hf ▸ hm) (hf ▸ hne)
  exact ⟨hL.sk.has _ hmP, Pm, ls, hH _ hx, hi.trans (Ctx.inc_atP hL hsd _ _), hls⟩

/-! ## Mirrors -/

/-- ⭐**A mirror of `φ` at `P`**: packings of the premises there, from which `φ` follows
    linearly, with the left formulas above as hypotheses. -/
def Mirror (Ss : List (Sq σ)) (C : Ctx) (Δ : List (Hyp σ)) (P : Ctx) (φ : WFF σ P) : Prop :=
  ∃ φs : List (WFF σ P), List.Forall₂ (fun (S : Sq σ) ψ => S.Packs P ψ) Ss φs ∧
    ∀ H, HypsIn H P → AncOK C Δ H P → LinPr P (LinPr.here P φs ++ H) φ

/-- ⭐**The local fact at the rule's place**: a mirror of every body there. -/
def LocalOK (S : Sq σ) (Ss : List (Sq σ)) (p : Pos) : Prop :=
  ∀ (P : Ctx) (ls rs bs : List (WFF σ P)), P.focus = p → PathOK S.C P →
    P.tree.at p = S.C.tree.at p → List.Forall₂ (Emb S.C P) ls (Hyps.at S.Δ p) →
    List.Forall₂ (Emb S.C P) rs (Hyps.at S.Θ p) → S.Boxes P (S.C.tree.kids p) bs →
    Mirror Ss S.C S.Δ P ((WFF.conj ls).imp (WFF.disj (rs ++ bs)))

namespace LinPr

variable {Γ : Ctx} {B : List (Hyp σ)}

/-- ⭐**One disjunct picked**, the others refuted. -/
theorem pick (hin : HypsIn B Γ) {L₁ L₂ M : List (WFF σ Γ)} {x : WFF σ Γ}
    (h : LinPr Γ B (WFF.disj (L₁ ++ x :: L₂))) (hn : LinPr Γ B (WFF.disj M).neg)
    (hs : ∀ δ ∈ L₁ ++ L₂, δ ∈ M) : LinPr Γ B x := by
  classical
  refine disj_elim hin h fun δ hδ => ?_
  by_cases e : δ = x
  · subst e
    exact hyp h.lin List.mem_cons_self
  · have hm : δ ∈ L₁ ++ L₂ := by
      rcases List.mem_append.mp hδ with h' | h'
      · exact List.mem_append_left _ h'
      · rcases List.mem_cons.mp h' with h'' | h''
        · exact absurd h'' e
        · exact List.mem_append_right _ h''
    exact bot_elim rfl _ (imp_elim (cons hin hn)
      (disj_intro (hs δ hm) (hyp h.lin List.mem_cons_self)))

/-- Hypotheses with more in front. -/
theorem mono_front {A : List (Hyp σ)} {φ : WFF σ Γ} (hin : HypsIn B Γ) (h : LinPr Γ B φ) :
    LinPr Γ (A ++ B) φ :=
  addHyps hin (fun _ hx => List.mem_append_right _ hx) h

end LinPr

/-! ## The descent -/

theorem List.forall₂_imp_mem {α β : Type*} {R R' : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a ∈ l₁, ∀ b, R a b → R' a b) →
      List.Forall₂ R' l₁ l₂
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, f =>
      .cons (f _ List.mem_cons_self _ h) (List.forall₂_imp_mem hs fun a ha => f a
        (List.mem_cons_of_mem _ ha))

/-- Every list of formulas at a new free root abstracts. -/
theorem WFF.abstract_list {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} :
    ∀ φs : List (WFF σ (Γ.addEntry T hT)), ∃ χs : List (WFF σ (Γ.bind T hT)),
      χs.map WFF.instFresh = φs
  | [] => ⟨[], rfl⟩
  | φ :: φs =>
      let ⟨χ, e⟩ := WFF.abstract φ
      let ⟨χs, es⟩ := WFF.abstract_list φs
      ⟨χ :: χs, by rw [List.map_cons, e, es]⟩

section Descent

variable {S : Sq σ} {Ss : List (Sq σ)}

/-- ⭐**A mirror through a `∀`.** -/
theorem Mirror.ent {P : Ctx} {T : Ty} {hT : P.toView.WfTy T} {φ : WFF σ (P.bind T hT)}
    (hP : PathOK S.C P) (h : Mirror Ss S.C S.Δ (P.addEntry T hT) φ.instFresh) :
    Mirror Ss S.C S.Δ P (.all T hT φ) := by
  obtain ⟨φs, hF, hpr⟩ := h
  obtain ⟨χs, rfl⟩ := WFF.abstract_list φs
  refine ⟨χs.map (WFF.all T hT), ?_, fun H hin hA => ?_⟩
  · rw [List.forall₂_map_right_iff] at hF ⊢
    exact hF.imp fun _ _ h => .ent h
  · have hinB : HypsIn (LinPr.here P (χs.map (WFF.all T hT)) ++ H) P := LinPr.hypsIn_here hin
    have hinB' := hinB.mono (P.inc_addEntry T hT).in
    refine LinPr.all_intro (LinPr.discharge hinB' (fun _ hx => hx) (fun a ha => ?_)
      (hpr _ hinB' (hA.mono (P.inc_addEntry T hT).tree (P.inc_addEntry T hT).sd
        (P.inc_addEntry T hT).focus fun _ hx => List.mem_append_right _ hx)))
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp ha
    exact LinPr.inst_fresh hinB (LinPr.hyp hP.lin (List.mem_append_left _
      (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨χ, hχ, rfl⟩, rfl⟩)))

/-- ⭐**A mirror through a `□⁰`.** -/
theorem Mirror.opn {P : Ctx} {y : Addr} {hy : ∃ X, P.tree.Wit y X} {φ : WFF σ (P.openW y hy)}
    (hyp : y.pos = P.focus) (hP : PathOK S.C P) (h : Mirror Ss S.C S.Δ (P.openW y hy) φ) :
    Mirror Ss S.C S.Δ P (WFF.boxW y hy φ) := by
  obtain ⟨φs, hF, hpr⟩ := h
  refine ⟨φs.map (WFF.boxW y hy), ?_, fun H hin hA => ?_⟩
  · rw [List.forall₂_map_right_iff]
    exact hF.imp fun _ _ h => .opn hyp h
  · have hinB : HypsIn (LinPr.here P (φs.map (WFF.boxW y hy)) ++ H) P := LinPr.hypsIn_here hin
    have hinB' := hinB.mono (P.inc_openW y hy).in
    refine LinPr.boxW_intro hinB (LinPr.discharge hinB' (fun _ hx => hx) (fun a ha => ?_)
      (hpr _ hinB' (hA.mono (P.inc_openW y hy).tree (P.inc_openW y hy).sd
        (P.inc_openW y hy).focus fun _ hx => List.mem_append_right _ hx)))
    exact LinPr.boxW_elim hinB (LinPr.hyp hP.lin (List.mem_append_left _
      (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩)))

/-- The places above a packed box's body: the packed context's, and its own left formulas. -/
theorem AncOK.down {C : Ctx} {Δ H : List (Hyp σ)} {P : Ctx} (h : AncOK C Δ H P) {b : ℕ}
    {hb : P.tree.Good b} {ls : List (WFF σ P)}
    (hls : List.Forall₂ (Emb C P) ls (Hyps.at Δ P.focus)) :
    AncOK C Δ (⟨P, WFF.conj ls⟩ :: H) (WFF.boxCtx (P.withBd b hb)) := by
  have hi := LinPr.in_boxCtx P b hb
  intro m hm hne
  have hm' : m <:+ P.focus := by
    rcases List.suffix_cons_iff.mp hm with e | e
    · exact absurd e hne
    · exact e
  by_cases e : m = P.focus
  · subst e
    exact ⟨hi.tree.sk.has _ P.here, P, ls, List.mem_cons_self, ⟨hi.tree, rfl, hi.sd⟩, hls⟩
  · obtain ⟨hmP, Pm, ls', hx, hi', hls'⟩ := h m hm' e
    exact ⟨hi.tree.sk.has _ hmP, Pm, ls', List.mem_cons_of_mem _ hx,
      hi'.trans (Ctx.inc_atP hi.tree hi.sd _ _), hls'⟩

/-- ⭐**A mirror at a place above the rule's**: the path's box mirrored, the rest kept; the
    premises' bodies give the path's box (or a disjunct of the conclusion's), and the boxes'
    bodies the conclusion's box (`LinPr.pbox_mono`). -/
theorem Mirror.anc {p : Pos} (hS : ∀ S' ∈ Ss, PremOK S S' p) (hp : S.C.tree.Has p) {P : Ctx}
    (hP : PathOK S.C P) (hq : P.focus <:+ p) (hne : P.focus ≠ p) {ls rs bs : List (WFF σ P)}
    (hl : P.tree.at P.focus = S.C.tree.at P.focus)
    (hls : List.Forall₂ (Emb S.C P) ls (Hyps.at S.Δ P.focus))
    (hrs : List.Forall₂ (Emb S.C P) rs (Hyps.at S.Θ P.focus))
    (hbs : S.Boxes P (S.C.tree.kids P.focus) bs)
    (ih : ∀ (b : ℕ) (hb : P.tree.Good b) (ψ : WFF σ (WFF.boxCtx (P.withBd b hb))),
      S.Packs _ ψ → b :: P.focus <:+ p → Mirror Ss S.C S.Δ _ ψ) :
    Mirror Ss S.C S.Δ P ((WFF.conj ls).imp (WFF.disj (rs ++ bs))) := by
  obtain ⟨c, hc⟩ := List.exists_cons_suffix_of_ne hq hne
  have hnp := List.not_suffix_of_strict hq hne
  have hcm : c ∈ S.C.tree.kids P.focus := Tree.mem_kids.mpr (S.C.good.has_suffix hp hc)
  obtain ⟨cs₁, cs₂, ecs⟩ := List.append_of_mem hcm
  have hnd := Tree.kids_nodup S.C.tree P.focus
  rw [ecs, List.nodup_append, List.nodup_cons] at hnd
  have hc₁ : ∀ b ∈ cs₁, b ≠ c := fun b hb e => hnd.2.2 b hb c List.mem_cons_self e
  have hc₂ : ∀ b ∈ cs₂, b ≠ c := fun b hb e => hnd.2.1.1 (e ▸ hb)
  obtain ⟨bs₁, bs₂, hb, ψ, rfl, h₁, hψ, h₂⟩ := Boxes.split hbs cs₁ c cs₂ ecs
  obtain ⟨ψs, hFψ, hprψ⟩ := ih c hb ψ hψ hc
  let π : WFF σ (WFF.boxCtx (P.withBd c hb)) → WFF σ P := fun ψ' =>
    (WFF.conj ls).imp (WFF.disj (rs ++ (bs₁ ++ P.pbox c hb ψ' :: bs₂)))
  refine ⟨ψs.map π, ?_, fun H hin hA => ?_⟩
  · rw [List.forall₂_map_right_iff]
    refine List.forall₂_imp_mem hFψ fun S' hS' ψ' hψ' => ?_
    have hok := hS S' hS'
    have ag : ∀ b, b ≠ c → SeqAgree S.C S'.C S.Δ S.Θ S'.Δ S'.Θ (b :: P.focus) := fun b hbc =>
      hok.agree fun r hr => List.not_suffix_of_sibling hc hbc hr
    refine .body (by rw [hok.lay _ hnp]; exact hl) ?_ ?_ ?_
    · rw [hok.left _ hnp]
      exact hls.imp fun _ _ h => Emb.mono h hok.inc
    · rw [hok.right _ hnp]
      exact hrs.imp fun _ _ h => Emb.mono h hok.inc
    · rw [hok.kids _ hnp, ecs]
      exact Boxes.append (Boxes.mono' h₁ fun b hb => ag b (hc₁ b hb))
        (.cons hb hψ' (Boxes.mono' h₂ fun b hb => ag b (hc₂ b hb)))
  · have hB₀ : HypsIn (LinPr.here P (ψs.map π) ++ H) P := LinPr.hypsIn_here hin
    refine LinPr.imp_intro (LinPr.byCases (WFF.disj (rs ++ (bs₁ ++ P.pbox c hb ψ :: bs₂)))
      (LinPr.hyp hP.lin List.mem_cons_self) ?_)
    have hB₁ := hB₀.cons (x := ⟨P, WFF.conj ls⟩) (Ctx.In.refl P)
    have hB₂ := hB₁.cons
      (x := ⟨P, (WFF.disj (rs ++ (bs₁ ++ P.pbox c hb ψ :: bs₂))).neg⟩) (Ctx.In.refl P)
    refine LinPr.disj_intro (List.mem_append_right _ (List.mem_append_right _
      List.mem_cons_self)) ?_
    have hH' : HypsIn (⟨P, WFF.conj ls⟩ :: H) P := hin.cons (Ctx.In.refl P)
    have q := LinPr.pbox_mono hP.top hH'
      (hprψ _ (hH'.mono (LinPr.in_boxCtx P c hb)) (hA.down hls))
    refine LinPr.discharge hH' (fun x hx => ?_) (fun a ha => ?_) q
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
    · obtain ⟨ψ', hψ', rfl⟩ := List.mem_map.mp ha
      have hπ : (⟨P, π ψ'⟩ : Hyp σ) ∈
          (⟨P, (WFF.disj (rs ++ (bs₁ ++ P.pbox c hb ψ :: bs₂))).neg⟩ ::
            ⟨P, WFF.conj ls⟩ :: (LinPr.here P (ψs.map π) ++ H) : List (Hyp σ)) :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨ψ', hψ', rfl⟩, rfl⟩)))
      have hd := LinPr.imp_elim (LinPr.hyp hP.lin hπ)
        (LinPr.hyp hP.lin (List.mem_cons_of_mem _ List.mem_cons_self))
      refine LinPr.pick hB₂ (L₁ := rs ++ bs₁) (L₂ := bs₂) (hd.cast (by rw [List.append_assoc]))
        (LinPr.hyp hP.lin List.mem_cons_self) fun δ hδ => ?_
      rcases List.mem_append.mp hδ with hδ | hδ
      · rcases List.mem_append.mp hδ with hδ | hδ
        · exact List.mem_append_left _ hδ
        · exact List.mem_append_right _ (List.mem_append_left _ hδ)
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ hδ))

/-- The descent at one distance from the rule's place, through the stages at the focus. -/
theorem descentAux {p : Pos} (hS : ∀ S' ∈ Ss, PremOK S S' p) (hp : S.C.tree.Has p)
    (hloc : LocalOK S Ss p) (n : ℕ)
    (ih : ∀ m < n, ∀ (P : Ctx) (φ : WFF σ P), S.Packs P φ → PathOK S.C P → P.focus <:+ p →
      p.length = P.focus.length + m → Mirror Ss S.C S.Δ P φ) :
    ∀ {P : Ctx} {φ : WFF σ P}, S.Packs P φ → PathOK S.C P → P.focus <:+ p →
      p.length = P.focus.length + n → Mirror Ss S.C S.Δ P φ
  | _, _, .ent h, hP, hq, hn =>
      Mirror.ent hP (descentAux hS hp hloc n ih h (hP.addEntry _ _) hq hn)
  | _, _, .opn hy h, hP, hq, hn =>
      Mirror.opn hy hP (descentAux hS hp hloc n ih h (hP.openW _ hy) hq hn)
  | P, _, .body hl hls hrs hbs, hP, hq, hn => by
      by_cases e : P.focus = p
      · rw [e] at hl hls hrs hbs
        exact hloc P _ _ _ e hP hl hls hrs hbs
      · have hn0 : n ≠ 0 := fun h0 => e (hq.eq_of_length (by omega))
        refine Mirror.anc hS hp hP hq e hl hls hrs hbs fun b hb ψ hψ hb' =>
          ih (n - 1) (by omega) _ ψ hψ (hP.boxCtx hl b hb) hb' ?_
        change p.length = (b :: P.focus).length + (n - 1)
        simp only [List.length_cons]
        omega

/-- ⭐⭐**The descent**: given the local fact at the rule's place, every packing at a place on
    the way there has a mirror. -/
theorem descent {p : Pos} (hS : ∀ S' ∈ Ss, PremOK S S' p) (hp : S.C.tree.Has p)
    (hloc : LocalOK S Ss p) {P : Ctx} {φ : WFF σ P} (h : S.Packs P φ) (hP : PathOK S.C P)
    (hq : P.focus <:+ p) : Mirror Ss S.C S.Δ P φ := by
  have key : ∀ n, ∀ (P : Ctx) (φ : WFF σ P), S.Packs P φ → PathOK S.C P → P.focus <:+ p →
      p.length = P.focus.length + n → Mirror Ss S.C S.Δ P φ := fun n =>
    Nat.strong_induction_on n fun n ih _ _ h hP hq hn => descentAux hS hp hloc n ih h hP hq hn
  exact key (p.length - P.focus.length) P φ h hP hq (by have := hq.length_le; omega)

end Descent

end V14
