import QML.QML_v14_SeqRepl

/-!
# QML v14 — natural deduction into tree sequents

As V13's `QML_v13_NDSeq`.  ⭐An ND proof of `φ` at `Γ` from `H` gives a derivation, with cut, of
the tree sequent `Γ ⊢ H ⇒ ⟨Γ, φ⟩` (`Proof.Raw.toDer`).  Introductions are right rules; eliminations
are
a cut on the major premise and a left rule closed by identity.  Where the tree grows, a derivation
is carried along the inclusion (`Der.Raw.retree`, from `Der.Raw.map`); a formula on the right is
exchanged
for one that reads the same (`Der.Raw.relabelR`, a cut and identity).  Natural deduction's fresh
root
(`WFF.instFresh`) becomes the sequent rules' η-expanded one (`WFF.instEta`) by a substitution
sending the root to its η-expansion (`WFF.instFresh_subst`, `Der.Raw.subst`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Readings and images -/

namespace Hyp

/-- A hypothesis at a context reads as itself there. -/
theorem reads_self (Γ : Ctx) (φ : WFF σ Γ) : Hyp.Reads Γ ⟨Γ, φ⟩ ⟨Γ, φ⟩ :=
  ⟨Ctx.In.refl Γ, Sigma.ext rfl (heq_of_eq (WFF.wk_self (Ctx.Inc.refl Γ) φ))⟩

/-- A reading reads as itself. -/
theorem reads_on_on (x : Hyp σ) {C : Ctx} (hx : x.1.In C) :
    Hyp.Reads C (x.on C hx) (x.on C hx) :=
  ⟨Ctx.on_in _ _ hx, Hyp.on_on x hx (Ctx.In.refl C)⟩

/-- A hypothesis and its reading read the same. -/
theorem same_on (x : Hyp σ) {C : Ctx} (hx : x.1.In C) : Hyp.Same C (x.on C hx) x :=
  Hyp.Same.of_reads (reads_on_on x hx) (reads_on x hx)

/-- ⭐**A formula and its weakening read the same.** -/
theorem same_wk {Γ Γ' C : Ctx} (h : Γ'.Inc Γ) (hx : Γ.In C) (ψ : WFF σ Γ') :
    Hyp.Same C ⟨Γ', ψ⟩ ⟨Γ, ψ.wk h⟩ :=
  ⟨h.in.trans hx, hx, Sigma.ext (Ctx.on_focus (h.in.trans hx) hx h.focus.symm)
    (WFF.move_move h.moves (Ctx.inc_on hx).moves (Ctx.inc_on (h.in.trans hx)).moves
      (Ctx.on_focus hx (h.in.trans hx) h.focus) (fun _ _ => rfl) (fun _ _ => rfl) ψ).symm⟩

end Hyp

/-- Every hypothesis is its own image along the identity. -/
theorem Hyp.Moved.refl (x : Hyp σ) : Hyp.Moved (fun p => p) (fun r => r.name) x x :=
  ⟨(Ctx.Inc.refl x.1).moves,
    (eq_of_heq (WFF.move_fix (Ctx.Inc.refl x.1).moves rfl (fun _ _ => rfl) x.2)).symm⟩

/-- A hypothesis's reading on the tree is its image along the identity. -/
theorem Hyp.Moved.on (x : Hyp σ) {C : Ctx} (hx : x.1.In C) :
    Hyp.Moved (fun p => p) (fun r => r.name) x (x.on C hx) :=
  ⟨(Ctx.inc_on hx).moves, rfl⟩

/-! ## The fresh root sent to an entry -/

/-- ⭐**The fresh root sent to an entry**, the rest fixed: into any tree with the old one, the
    same focus and the same next branch number. -/
theorem Subst.OnC.fresh {Γ Δ : Ctx} {T : Ty} (hT : Γ.toView.WfTy T) (hle : Γ.tree.Le Δ.tree)
    (hf : Δ.focus = Γ.focus) (hb : Δ.bd = Γ.bd) {e : SubE σ} (he : e.Fits Δ.tree Γ.focus T) :
    (Subst.id.set Γ.newRoot e).OnC (Γ.addEntry T hT) Δ := by
  have h := Subst.Ok.id (σ := σ) hle Γ.good
  refine ⟨⟨hf, hb, ⟨(Tree.sk_modify (Layer.addE T) (fun _ => rfl) Γ.tree Γ.focus).2.trans h.sk,
    fun r U hr => ?_, fun y hy => ?_⟩⟩⟩
  · rcases Ctx.entry_addEntry_cases Γ T hT hr with ⟨rfl, rfl⟩ | hr'
    · rw [Subst.set_self]
      exact he
    · rw [Subst.set_ne fun e => Γ.not_hasRoot_newRoot (by rw [← e]; exact ⟨U, hr'⟩)]
      exact h.decl r U hr'
  · obtain ⟨X, hX, hfi⟩ := h.opened y (Tree.opened_modify (f := Layer.addE T) (fun _ => rfl) hy)
    refine ⟨X, (Γ.le_addEntry T hT).wit hX, ?_⟩
    rw [Subst.at_set fun e => Γ.not_hasRoot_newRoot (by rw [← e]; exact (Γ.good.wit' hX).1.rt)]
    exact hfi

/-- ⭐**A binder's body at the fresh root, the root then sent to an entry**, is the body with the
    slot sent to that entry. -/
theorem WFF.instFresh_subst {Γ Δ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} {e : SubE σ}
    (φ : WFF σ (Γ.bind T hT)) (hκ : (Subst.id.set Γ.newRoot e).OnC (Γ.addEntry T hT) Δ)
    (hi : (Subst.inst Γ e).OnC (Γ.bind T hT) Δ) :
    WFF.subst hκ φ.instFresh = WFF.subst hi φ := by
  unfold WFF.instFresh
  refine eq_of_heq (WFF.subst_subst φ _ hκ hi rfl (L := (Γ.addEntry T hT).tree) (L' := Δ.tree)
    (fun _ hr => hr) (fun r hr => ?_) fun r hr => hκ.view.ok.rootIn (View.good _) hr)
  unfold Subst.inst
  by_cases hs : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · rw [hs, Subst.set_self, Subst.set_self]
    exact .ren _ (Subst.set_self _ _ _).symm
  · rw [Subst.set_ne hs, Subst.set_ne hs]
    refine .ren _ ?_
    have hr' : Γ.tree.HasRoot r := (Ctx.hasRoot_bind hr).resolve_left hs
    exact (Subst.set_ne fun e => Γ.not_hasRoot_newRoot (by rw [← e]; exact hr')).symm

/-- The fresh root sent to its η-expansion. -/
theorem Subst.OnC.freshEta (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) :
    (Subst.id.set Γ.newRoot (Term.freshEta (σ := σ) Γ T hT).ent).OnC (Γ.addEntry T hT)
      (Γ.addEntry T hT) :=
  Subst.OnC.fresh hT (Γ.le_addEntry T hT) rfl rfl
    ((Term.freshEta (σ := σ) Γ T hT).ent_fits (.refl _))

/-- ⭐**The fresh root, sent to its η-expansion**, gives the η-expanded body. -/
theorem WFF.instFresh_eta {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT)) :
    WFF.subst (Subst.OnC.freshEta Γ T hT) φ.instFresh = φ.instEta :=
  WFF.instFresh_subst φ _ _

/-- Hypotheses within `Γ` are their own images when its fresh root is sent anywhere. -/
theorem Hyps.Subst.fresh {Γ : Ctx} {e : SubE σ} {L : List (Hyp σ)} (hL : HypsIn L Γ) :
    Hyps.Subst (Subst.id.set Γ.newRoot e) L L :=
  Hyps.Subst.self hL fun _ hr => Subst.set_ne fun e => Γ.not_hasRoot_newRoot (e ▸ hr)

/-- Hypotheses within `Γ` are their own images when its fresh root is sent anywhere, given. -/
def Hyps.SubstD.fresh {Γ : Ctx} {e : SubE σ} {L : List (Hyp σ)} (hL : HypsIn L Γ) :
    Hyps.SubstD (V14.Subst.id.set Γ.newRoot e) L L :=
  fun y hy => ⟨y, hy, Hyp.Subst.self y fun _ hr => V14.Subst.set_ne fun e =>
    Γ.not_hasRoot_newRoot (e ▸ (Tree.Moves.of_le (hL y hy).tree).hasRoot hr)⟩

/-! ## Weakening, relabelling, cutting -/

namespace Der.Raw

variable {k : Bool}

/-- ⭐**Weakening, and a larger tree**: a derivation carried along an inclusion of trees, with
    more hypotheses. -/
def retreeD {C C' : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ)
    (hL : C.tree.Le C'.tree) (hsd : C.sd = C'.sd) (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C)
    (sΔ : Δ ⊆ Δ') (sΘ : Θ ⊆ Θ') (hΔ' : HypsIn Δ' C') (hΘ' : HypsIn Θ' C') :
    Der.Raw σ k C' Δ' Θ' :=
  Der.Raw.mapD d (.of_le hL) hsd hΔ hΘ hΔ' hΘ' (fun x hx => ⟨x, sΔ hx, .refl x⟩)
    (fun x hx => ⟨x, sΘ hx, .refl x⟩)

/-- Weakening. -/
def wknD {C : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ) (sΔ : Δ ⊆ Δ')
    (sΘ : Θ ⊆ Θ') (hΔ' : HypsIn Δ' C) (hΘ' : HypsIn Θ' C) : Der.Raw σ k C Δ' Θ' :=
  retreeD d (.refl _) rfl (fun x hx => hΔ' x (sΔ hx)) (fun x hx => hΘ' x (sΘ hx)) sΔ sΘ hΔ' hΘ'

/-- ⭐**A formula on the right, exchanged for one that reads the same**: a cut and identity. -/
def relabelRD {C : Ctx} {Δ Θ : List (Hyp σ)} {x y : Hyp σ} (hS : Hyp.Same C x y)
    (d : Der.Raw σ true C Δ (x :: Θ)) (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) :
    Der.Raw σ true C Δ (y :: Θ) := by
  have ho := Ctx.on_in x.1 C hS.hx
  have d₁ := Der.Raw.mapD (Δ' := Δ) (Θ' := x.on C hS.hx :: y :: Θ) d (.of_le (.refl _)) rfl hΔ
    (HypsIn.cons (hx := hS.hx) hΘ) hΔ (HypsIn.cons (hx := ho) (HypsIn.cons (hx := hS.hy) hΘ))
    (fun z hz => ⟨z, hz, .refl z⟩)
    (Hyps.ImgD.cons (.on x hS.hx) fun z hz =>
      ⟨z, List.mem_cons_of_mem _ hz, .refl z⟩)
  have dI := Der.Raw.idSameD (k := true) _ (Nat.lt_succ_self _)
    ((Hyp.same_on x hS.hx).trans hS) (List.mem_cons_self (a := x.on C hS.hx) (l := Δ))
    (List.mem_cons_self (a := y) (l := Θ))
  exact .cut rfl hS.hx d₁ dI

/-- Cut away a list of hypotheses, each proved from the rest. -/
def cutAllD {C : Ctx} {H Θ : List (Hyp σ)} : ∀ (L : List (Hyp σ)), HypsIn L C →
    (∀ x ∈ L, Der.Raw σ true C H (x :: Θ)) → HypsIn H C → HypsIn Θ C →
    Der.Raw σ true C (L ++ H) Θ → Der.Raw σ true C H Θ
  | [], _, _, _, _, d => d
  | x :: L, hL, hs, hH, hΘ, d => by
      have hx : x.1.In C := hL x List.mem_cons_self
      have hL' : HypsIn L C := fun y hy => hL y (List.mem_cons_of_mem _ hy)
      have hLH : HypsIn (L ++ H) C := fun y hy =>
        (List.mem_append.mp hy).elim (hL' y) (hH y)
      have ho := Ctx.on_in x.1 C hx
      have d₁ := hs x List.mem_cons_self
      have d₁' := Der.Raw.mapD (Δ' := L ++ H) (Θ' := x.on C hx :: Θ) d₁ (.of_le (.refl _)) rfl hH
        (HypsIn.cons (hx := hx) hΘ) hLH (HypsIn.cons (hx := ho) hΘ)
        (fun y hy => ⟨y, List.mem_append_right _ hy, .refl y⟩)
        (Hyps.ImgD.cons (.on x hx) fun y hy => ⟨y, hy, .refl y⟩)
      have d' := Der.Raw.mapD (Δ' := x.on C hx :: (L ++ H)) (Θ' := Θ) d (.of_le (.refl _)) rfl
        (HypsIn.cons (hx := hx) hLH) hΘ (HypsIn.cons (hx := ho) hLH) hΘ
        (Hyps.ImgD.cons (.on x hx) fun y hy => ⟨y, hy, .refl y⟩) (fun y hy => ⟨y, hy, .refl y⟩)
      exact cutAllD L hL' (fun y hy => hs y (List.mem_cons_of_mem _ hy)) hH hΘ
        (.cut rfl hx d₁' d')

/-- ⭐**Natural deduction's fresh root, η-expanded**, on the right. -/
def etaRD {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)}
    {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k (Γ.addEntry T hT) Δ (⟨_, φ.instFresh⟩ :: Θ))
    (hΔ : HypsIn Δ Γ) (hΘ : HypsIn Θ Γ) :
    Der.Raw σ k (Γ.addEntry T hT) Δ (⟨_, φ.instEta⟩ :: Θ) := by
  have hC := (Γ.inc_addEntry T hT).in
  have hκ := Subst.OnC.freshEta (σ := σ) Γ T hT
  exact Der.Raw.substD d hκ.view.ok rfl rfl (hΔ.mono hC)
    (HypsIn.cons (hx := Ctx.In.refl _) (hΘ.mono hC)) (hΔ.mono hC)
    (HypsIn.cons (hx := Ctx.In.refl _) (hΘ.mono hC)) (Hyps.SubstD.fresh hΔ)
    (Hyps.ImgD.cons (.of hκ (WFF.instFresh_eta φ).symm) (Hyps.SubstD.fresh hΘ))

/-- Natural deduction's fresh root, η-expanded, on the left. -/
def etaLD {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)}
    {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k (Γ.addEntry T hT) (⟨_, φ.instFresh⟩ :: Δ) Θ)
    (hΔ : HypsIn Δ Γ) (hΘ : HypsIn Θ Γ) :
    Der.Raw σ k (Γ.addEntry T hT) (⟨_, φ.instEta⟩ :: Δ) Θ := by
  have hC := (Γ.inc_addEntry T hT).in
  have hκ := Subst.OnC.freshEta (σ := σ) Γ T hT
  exact Der.Raw.substD d hκ.view.ok rfl rfl (HypsIn.cons (hx := Ctx.In.refl _) (hΔ.mono hC))
    (hΘ.mono hC) (HypsIn.cons (hx := Ctx.In.refl _) (hΔ.mono hC)) (hΘ.mono hC)
    (Hyps.ImgD.cons (.of hκ (WFF.instFresh_eta φ).symm) (Hyps.SubstD.fresh hΔ))
    (Hyps.SubstD.fresh hΘ)

end Der.Raw

/-- Inclusion of short lists (constructive: no `tauto`). -/
macro "subs" : tactic => `(tactic| ((try simp only [List.cons_subset, List.nil_subset,
  List.mem_cons, true_or, or_true, and_true, true_and]) <;>
  repeat (first | exact List.Subset.refl _ | apply List.subset_cons_of_subset)))

/-- A place of a hypothesis in a list, found (deciding equality of hypotheses). -/
def Hyps.index : ∀ (L : List (Hyp σ)) (x : Hyp σ), x ∈ L → {i : ℕ // L[i]? = some x}
  | y :: L, x, h =>
    if e : x = y then ⟨0, by rw [e]; rfl⟩ else
      let i := Hyps.index L x ((List.mem_cons.mp h).resolve_left e)
      ⟨i.1 + 1, i.2⟩

namespace Proof.Raw

open Der.Raw

set_option maxHeartbeats 400000 in
-- One match over the 25 rules of natural deduction; elaborating it takes about twice the default.
/-- ⭐⭐**Natural deduction into tree sequents with cut**: a proof of `φ` at `Γ` from `H` gives
    `Γ ⊢ H ⇒ ⟨Γ, φ⟩`. -/
def toDerD : ∀ {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ}, Proof.Raw σ Γ H φ → HypsIn H Γ →
    Der.Raw σ true Γ H [⟨Γ, φ⟩]
  | Γ, H, _, .ax (ψ := ψ) hm h, _ =>
      Der.Raw.idSameD _ (Nat.lt_succ_self _) (Hyp.same_wk h (Ctx.In.refl Γ) ψ) hm List.mem_cons_self
  | Γ', H, _, .use (Γ := Γ) (H' := H') (φ := φ) h hin S p, hH => by
      have d₀ := toDerD p hin
      have hin' : HypsIn H' Γ' := fun x hx => (hin x hx).trans h.in
      have hHH : HypsIn (H' ++ H) Γ' := fun y hy => (List.mem_append.mp hy).elim (hin' y) (hH y)
      have d₁ := retreeD (Δ' := H' ++ H) (Θ' := [⟨Γ, φ⟩]) d₀ h.tree h.sd hin
        (in_one (Ctx.In.refl Γ)) (List.subset_append_left _ _) (List.Subset.refl _) hHH
        (in_one h.in)
      have hS : ∀ x ∈ H', Der.Raw σ true Γ' H (x :: [⟨Γ, φ⟩]) := fun x hx => by
        have hi := (Hyps.index H' x hx).2
        have hx' : x.1.In Γ' := hin' x hx
        have hHo : HypsIn H (x.1.on Γ' hx') := fun y hy => ⟨(hH y hy).tree, (hH y hy).sd⟩
        have d := toDerD (S _ x hi hx') hHo
        have d' := retreeD (C' := Γ') (Δ' := H) (Θ' := x.on Γ' hx' :: [⟨Γ, φ⟩]) d (.refl _) rfl
          hHo (in_one (Ctx.In.refl _)) (List.Subset.refl _)
          (List.cons_subset_cons _ (List.nil_subset _)) hH
          (HypsIn.cons (hx := Ctx.on_in _ _ hx') (in_one h.in))
        exact relabelRD (Hyp.same_on x hx') d' hH (in_one h.in)
      have d₂ := cutAllD H' hin' hS hH (in_one h.in) d₁
      exact relabelRD (Hyp.same_wk h (Ctx.In.refl Γ') φ) d₂ hH (fun _ h => by cases h)
  | Γ, H, _, .top_intro, _ => .topR List.mem_cons_self
  | Γ, H, _, .bot_elim (Γ' := Γ') hL φ p, hH => by
      have hH' : HypsIn H Γ' := hH.base hL
      have d := toDerD p hH'
      exact retreeD (Θ := []) (.cut (φ := .bot) rfl (Ctx.In.refl Γ') d (.botL List.mem_cons_self))
        (by rw [hL]; exact Tree.Le.refl _) (Ctx.sd_of_tree hL) hH' (fun _ h => by cases h)
        (List.Subset.refl _) (List.nil_subset _) hH (in_one (Ctx.In.refl Γ))
  | Γ, H, _, .and_intro (φ := φ) (ψ := ψ) p q, hH => by
      have d₁ := toDerD p hH
      have d₂ := toDerD q hH
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d₁' := wknD (Θ' := [⟨Γ, φ⟩, ⟨Γ, φ.and ψ⟩]) d₁ (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      have d₂' := wknD (Θ' := [⟨Γ, ψ⟩, ⟨Γ, φ.and ψ⟩]) d₂ (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      exact .andR List.mem_cons_self d₁' d₂'
  | Γ, H, _, .and_elim1 (φ := φ) (ψ := ψ) p, hH => by
      have d := toDerD p hH
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d₁ := wknD (Θ' := [⟨Γ, φ.and ψ⟩, ⟨Γ, φ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      exact .cut rfl hx d₁ (.andL List.mem_cons_self
        (axSameD List.mem_cons_self List.mem_cons_self hx))
  | Γ, H, _, .and_elim2 (φ := φ) (ψ := ψ) p, hH => by
      have d := toDerD p hH
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d₁ := wknD (Θ' := [⟨Γ, φ.and ψ⟩, ⟨Γ, ψ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      exact .cut rfl hx d₁ (.andL List.mem_cons_self
        (axSameD (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hx))
  | Γ, H, _, .or_intro1 (φ := φ) ψ p, hH => by
      have d := toDerD p hH
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d' := wknD (Θ' := [⟨Γ, φ⟩, ⟨Γ, ψ⟩, ⟨Γ, φ.or ψ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) (in_one hx)))
      exact .orR List.mem_cons_self d'
  | Γ, H, _, .or_intro2 φ (ψ := ψ) p, hH => by
      have d := toDerD p hH
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d' := wknD (Θ' := [⟨Γ, φ⟩, ⟨Γ, ψ⟩, ⟨Γ, φ.or ψ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) (in_one hx)))
      exact .orR List.mem_cons_self d'
  | Γ, H, _, .or_elim (φ := φ) (ψ := ψ) (χ := χ) p q r, hH => by
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p hH
      have dq := toDerD q (HypsIn.cons (hx := hx) hH)
      have dr := toDerD r (HypsIn.cons (hx := hx) hH)
      have d₁ := wknD (Θ' := [⟨Γ, φ.or ψ⟩, ⟨Γ, χ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      have dq' := wknD (Δ' := ⟨Γ, φ⟩ :: ⟨Γ, φ.or ψ⟩ :: H) dq (by subs) (List.Subset.refl _)
        (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hH)) (in_one hx)
      have dr' := wknD (Δ' := ⟨Γ, ψ⟩ :: ⟨Γ, φ.or ψ⟩ :: H) dr (by subs) (List.Subset.refl _)
        (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hH)) (in_one hx)
      exact .cut rfl hx d₁ (.orL List.mem_cons_self dq' dr')
  | Γ, H, _, .imp_intro (φ := φ) (ψ := ψ) p, hH => by
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p (HypsIn.cons (hx := hx) hH)
      have d' := wknD (Θ' := [⟨Γ, ψ⟩, ⟨Γ, φ.imp ψ⟩]) d (List.Subset.refl _) (by subs)
        (HypsIn.cons (hx := hx) hH) (HypsIn.cons (hx := hx) (in_one hx))
      exact .impR List.mem_cons_self d'
  | Γ, H, _, .imp_elim (φ := φ) (ψ := ψ) p q, hH => by
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p hH
      have dq := toDerD q hH
      have d₁ := wknD (Θ' := [⟨Γ, φ.imp ψ⟩, ⟨Γ, ψ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      have dq' := wknD (Δ' := ⟨Γ, φ.imp ψ⟩ :: H) (Θ' := [⟨Γ, φ⟩, ⟨Γ, ψ⟩]) dq (by subs)
        (by subs) (HypsIn.cons (hx := hx) hH) (HypsIn.cons (hx := hx) (in_one hx))
      exact .cut rfl hx d₁ (.impL List.mem_cons_self dq'
        (axSameD List.mem_cons_self List.mem_cons_self hx))
  | Γ, H, _, .lem φ, hH => by
      have hx : Γ.In Γ := Ctx.In.refl Γ
      exact .orR List.mem_cons_self (.impR (List.mem_cons_of_mem _ List.mem_cons_self)
        (axSameD List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hx))
  | Γ, H, _, .all_intro (T := T) (hT := hT) (φ := φ) p, hH => by
      have hC : Γ.In (Γ.addEntry T hT) := (Γ.inc_addEntry T hT).in
      have d := toDerD p (hH.mono hC)
      have d₁ := etaRD (Θ := []) d hH (fun _ h => by cases h)
      have d' := wknD (Θ' := [⟨_, φ.instEta⟩, ⟨Γ, .all T hT φ⟩]) d₁ (List.Subset.refl _)
        (by subs) (hH.mono hC) (HypsIn.cons (hx := Ctx.In.refl _) (in_one hC))
      exact .allR List.mem_cons_self (Hyp.reads_self Γ _) d'
  | Γ, H, _, .all_elim (T := T) (hT := hT) (φ := φ) t p, hH => by
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p hH
      have d₁ := wknD (Θ' := [⟨Γ, .all T hT φ⟩, ⟨Γ, φ.inst t⟩]) d (List.Subset.refl _)
        (by subs) hH (HypsIn.cons (hx := hx) (in_one hx))
      have dI : Der.Raw σ true Γ (⟨Γ, φ.inst t⟩ :: ⟨Γ, .all T hT φ⟩ :: H)
          [⟨Γ, φ.inst t⟩] :=
        axSameD List.mem_cons_self List.mem_cons_self hx
      exact .cut rfl hx d₁ (.allL List.mem_cons_self (Hyp.reads_self Γ _) t dI)
  | Γ, H, _, .ex_intro (T := T) (hT := hT) (φ := φ) t p, hH => by
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p hH
      have d' := wknD (Θ' := [⟨Γ, φ.inst t⟩, ⟨Γ, .ex T hT φ⟩]) d (List.Subset.refl _)
        (by subs) hH (HypsIn.cons (hx := hx) (in_one hx))
      exact .exR List.mem_cons_self (Hyp.reads_self Γ _) t d'
  | Γ, H, _, .ex_elim (T := T) (hT := hT) (φ := φ) (χ := χ) p q, hH => by
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have hC : Γ.In (Γ.addEntry T hT) := (Γ.inc_addEntry T hT).in
      have hHC : HypsIn (⟨_, φ.instFresh⟩ :: H) (Γ.addEntry T hT) :=
        HypsIn.cons (hx := Ctx.In.refl _) (hH.mono hC)
      have d := toDerD p hH
      have dq := toDerD q hHC
      have dq₁ := relabelRD (Θ := [])
        (Hyp.same_wk (Γ.inc_addEntry T hT) (Ctx.In.refl _) χ).symm dq hHC (fun _ h => by cases h)
      have dq₂ := etaLD dq₁ hH (in_one hx)
      have dq₃ := wknD (Δ' := ⟨_, φ.instEta⟩ :: ⟨Γ, .ex T hT φ⟩ :: H) dq₂ (by subs)
        (List.Subset.refl _)
        (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.cons (hx := hC) (hH.mono hC))) (in_one hC)
      have d₁ := wknD (Θ' := [⟨Γ, .ex T hT φ⟩, ⟨Γ, χ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      exact .cut rfl hx d₁ (.exL List.mem_cons_self (Hyp.reads_self Γ _) dq₃)
  | Γ, H, _, .eq_intro t, _ => by
      have hx : Γ.In Γ := Ctx.In.refl Γ
      exact .refl hx t (axSameD List.mem_cons_self List.mem_cons_self hx)
  | Γ, H, _, .eq_elim (φ := φ) s t p q, hH => by
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have dp := toDerD p hH
      have dq := toDerD q hH
      have d₀ := Der.Raw.replGenD (k := true) φ s t
      have d₃ := wknD (Δ' := ⟨Γ, φ.inst s⟩ :: ⟨Γ, .eq s t⟩ :: H)
        (Θ' := [⟨Γ, φ.inst t⟩]) d₀ (by subs) (List.Subset.refl _)
        (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hH)) (in_one hx)
      have dq' := wknD (Δ' := ⟨Γ, .eq s t⟩ :: H) (Θ' := [⟨Γ, φ.inst s⟩, ⟨Γ, φ.inst t⟩]) dq
        (by subs) (by subs) (HypsIn.cons (hx := hx) hH) (HypsIn.cons (hx := hx) (in_one hx))
      have dp' := wknD (Θ' := [⟨Γ, .eq s t⟩, ⟨Γ, φ.inst t⟩]) dp (List.Subset.refl _) (by subs)
        hH (HypsIn.cons (hx := hx) (in_one hx))
      exact .cut rfl hx dp' (.cut rfl hx dq' d₃)
  | Γ, H, _, .nu_intro (m := m) (hm := hm) (φ := φ) p, hH => by
      have hC : Γ.In (Γ.nu m hm) := (Γ.inc_nu m hm).in
      have d := toDerD p (hH.mono hC)
      have d' := wknD (Θ' := [⟨_, φ⟩, ⟨Γ, .nu m hm φ⟩]) d (List.Subset.refl _) (by subs)
        (hH.mono hC) (HypsIn.cons (hx := Ctx.In.refl _) (in_one hC))
      exact .nuR List.mem_cons_self (Hyp.reads_self Γ _) d'
  | Γ, H, _, .law (pre := pre) (post := post) hL p, hH => by
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p hH
      have d₁ := wknD (Θ' := [⟨Γ, pre⟩, ⟨Γ, post⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      have dI := axSameD (k := true) (C := Γ) (Δ := ⟨Γ, post⟩ :: H) (Θ := [⟨Γ, post⟩])
        List.mem_cons_self List.mem_cons_self hx
      exact .law hx hL d₁ dI
  | Γ, H, _, .nu_elim (m := m) (hm := hm) (φ := φ) ha p, hH => by
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p hH
      have d₁ := wknD (Θ' := [⟨Γ, .nu m hm φ⟩, ⟨Γ, φ.move (Γ.nuE m hm ha)⟩]) d
        (List.Subset.refl _) (by subs) hH (HypsIn.cons (hx := hx) (in_one hx))
      have dI := axSameD (k := true) (C := Γ)
        (Δ := ⟨Γ, φ.move (Γ.nuE m hm ha)⟩ :: ⟨Γ, .nu m hm φ⟩ :: H)
        (Θ := [⟨Γ, φ.move (Γ.nuE m hm ha)⟩]) List.mem_cons_self List.mem_cons_self hx
      exact .cut rfl hx d₁ (.nuL List.mem_cons_self (Hyp.reads_self Γ _) ha dI)
  | Γ, H, _, .goto_intro (t := t) (ha := ha) (φ := φ) p, hH => by
      have hg : (Γ.goto t ha).In Γ := Ctx.goto_in (Ctx.In.refl Γ) t ha
      have hH' : HypsIn H (Γ.goto t ha) := hH.base rfl
      have d := toDerD p hH'
      have d' := retreeD (C' := Γ) (Δ' := H) (Θ' := [⟨Γ.goto t ha, φ⟩, ⟨Γ, .goto t ha φ⟩]) d
        (.refl _) rfl hH' (in_one (Ctx.In.refl _)) (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hg) (in_one (Ctx.In.refl Γ)))
      exact .gotoR List.mem_cons_self d'
  | _, H, _, .goto_elim (Γ := Γ) (t := t) (ha := ha) (φ := φ) p, hH => by
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have hg : (Γ.goto t ha).In Γ := Ctx.goto_in hx t ha
      have hH' : HypsIn H Γ := hH.base rfl
      have d := toDerD p hH'
      have d₁ := wknD (Θ' := [⟨Γ, .goto t ha φ⟩, ⟨Γ.goto t ha, φ⟩]) d (List.Subset.refl _)
        (by subs) hH' (HypsIn.cons (hx := hx) (in_one hg))
      have dI := axSameD (k := true) (C := Γ)
        (Δ := ⟨Γ.goto t ha, φ⟩ :: ⟨Γ, .goto t ha φ⟩ :: H) (Θ := [⟨Γ.goto t ha, φ⟩])
        List.mem_cons_self List.mem_cons_self hg
      exact retreeD (.cut rfl hx d₁ (.gotoL List.mem_cons_self dI)) (.refl _) rfl hH' (in_one hg)
        (List.Subset.refl _) (List.Subset.refl _) hH (in_one (Ctx.In.refl _))
  | Γ, H, _, .opn_intro (y := y) (hy := hy) (φ := φ) ho p, hH => by
      have hC : Γ.In (Γ.openW y hy) := (Γ.inc_openW y hy).in
      have d := toDerD p (hH.mono hC)
      have d' := wknD (Θ' := [⟨_, φ⟩, ⟨Γ, .opn y hy φ⟩]) d (List.Subset.refl _) (by subs)
        (hH.mono hC) (HypsIn.cons (hx := Ctx.In.refl _) (in_one hC))
      exact .opnR List.mem_cons_self (Hyp.reads_self Γ _) ho d'
  | Γ, H, _, .opn_elim (y := y) (hy := hy) (φ := φ) (χ := χ) p q, hH => by
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have hC : Γ.In (Γ.openW y hy) := (Γ.inc_openW y hy).in
      have hHC : HypsIn (⟨_, φ⟩ :: H) (Γ.openW y hy) :=
        HypsIn.cons (hx := Ctx.In.refl _) (hH.mono hC)
      have d := toDerD p hH
      have dq := toDerD q hHC
      have dq₁ := relabelRD (Θ := [])
        (Hyp.same_wk (Γ.inc_openW y hy) (Ctx.In.refl _) χ).symm dq hHC (fun _ h => by cases h)
      have dq₂ := wknD (Δ' := ⟨_, φ⟩ :: ⟨Γ, .opn y hy φ⟩ :: H) dq₁ (by subs)
        (List.Subset.refl _)
        (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.cons (hx := hC) (hH.mono hC))) (in_one hC)
      have d₁ := wknD (Θ' := [⟨Γ, .opn y hy φ⟩, ⟨Γ, χ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      exact .cut rfl hx d₁ (.opnL List.mem_cons_self (Hyp.reads_self Γ _) dq₂)
  | Γ, H, _, .D_open (m := m) (χ := χ) hD hm p, hH => by
      have hHC := hH.mono (Γ.inc_nu m hm).in
      have d := toDerD p hHC
      have d' := relabelRD (Θ := [])
        (Hyp.same_wk (Γ.inc_nu m hm) (Ctx.In.refl _) χ).symm d hHC (fun _ h => by cases h)
      exact .serial hD hm d'

end Proof.Raw

namespace Der.Raw

/-- ⭐**Weakening, and a larger tree.** -/
theorem retree {k : Bool} {C C' : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ)
    (hL : C.tree.Le C'.tree) (hsd : C.sd = C'.sd) (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C)
    (sΔ : Δ ⊆ Δ') (sΘ : Θ ⊆ Θ') (hΔ' : HypsIn Δ' C') (hΘ' : HypsIn Θ' C') :
    Nonempty (Der.Raw σ k C' Δ' Θ') :=
  ⟨retreeD d hL hsd hΔ hΘ sΔ sΘ hΔ' hΘ'⟩

/-- Weakening. -/
theorem wkn {k : Bool} {C : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ)
    (sΔ : Δ ⊆ Δ') (sΘ : Θ ⊆ Θ') (hΔ' : HypsIn Δ' C) (hΘ' : HypsIn Θ' C) :
    Nonempty (Der.Raw σ k C Δ' Θ') :=
  ⟨wknD d sΔ sΘ hΔ' hΘ'⟩

/-- A formula on the right, exchanged for one that reads the same. -/
theorem relabelR {C : Ctx} {Δ Θ : List (Hyp σ)} {x y : Hyp σ} (hS : Hyp.Same C x y)
    (d : Der.Raw σ true C Δ (x :: Θ)) (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) :
    Nonempty (Der.Raw σ true C Δ (y :: Θ)) :=
  ⟨relabelRD hS d hΔ hΘ⟩

end Der.Raw

/-- ⭐⭐**Natural deduction into tree sequents with cut.** -/
theorem Proof.Raw.toDer {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} (p : Proof.Raw σ Γ H φ)
    (hH : HypsIn H Γ) : Nonempty (Der.Raw σ true Γ H [⟨Γ, φ⟩]) :=
  ⟨p.toDerD hH⟩

/-- ⭐⭐**Natural deduction and tree sequents with cut prove the same.** -/
theorem Der.nd_iff {Γ : Ctx} {φ : WFF σ Γ} :
    Nonempty (Proof σ Γ [] φ) ↔ Nonempty (Der σ true Γ [] [.here φ]) :=
  ⟨fun ⟨p⟩ => p.toDer (fun _ h => by cases h), fun ⟨d⟩ =>
    ⟨Proof.Raw.posTree rfl (d.toND (fun _ h => by cases h) (Proof.Raw.in_one (Ctx.In.refl Γ)))⟩⟩

end V14
