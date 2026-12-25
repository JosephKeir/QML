import QML.QML_v14_SeqRepl

/-!
# QML v14 — natural deduction into tree sequents

As V13's `QML_v13_NDSeq`.  ⭐An ND proof of `φ` at `Γ` from `H` gives a derivation, with cut, of
the tree sequent `Γ ⊢ H ⇒ ⟨Γ, φ⟩`
    (`Pf.toDerD`, `Proof.Img.toDerD`).  Introductions are right rules; eliminations
are
a cut on the major premise and a left rule closed by identity.  Where the tree grows, a derivation
is carried along the inclusion (`Der.Raw.retree`, from `Der.Raw.map`); a formula on the right is
exchanged
for one that reads the same (`Der.Raw.relabelR`, a cut and identity).  Natural deduction's fresh
root (`WFF.instFresh`) is the sequent rules' own.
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
  refine ⟨⟨hf, hb, ⟨(Tree.sk_modify (Layer.addE T) Γ.tree Γ.focus).2.trans h.sk,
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

end Der.Raw

/-- One step of `subs`: a list inclusion or membership, up to definitional equality. -/
syntax "subs1" : tactic
macro_rules
  | `(tactic| subs1) => `(tactic| first
      | exact List.Subset.refl _
      | exact Or.inl rfl
      | refine ⟨?_, ?_⟩
      | apply Or.inr
      | apply List.subset_cons_of_subset)

/-- Inclusion of short lists (constructive: no `tauto`). -/
macro "subs" : tactic => `(tactic| ((try simp +zetaDelta only [List.cons_subset, List.nil_subset,
  List.mem_cons, true_or, or_true, and_true, true_and, List.map_cons, List.nil_append,
  List.singleton_append, List.cons_append, HypOn.toHyp]) <;> repeat subs1))

/-- A board's hypotheses lie at each of its places. -/
theorem HypOn.mapIn {B : Board} (H : List (HypOn σ B)) (f : Pos) (hf : B.tree.Has f) :
    HypsIn (H.map HypOn.toHyp) (B.at f hf) := fun y hy => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
  exact ⟨Tree.Le.refl _, rfl⟩

namespace Der.Raw

/-- ⭐**Hypotheses exchanged for ones that read the same**, each by a cut and identity. -/
def relabelMapD {α : Type} {C : Ctx} {Θ : List (Hyp σ)} (g₁ g₂ : α → Hyp σ) (A : List α)
    (E : List (Hyp σ)) (hS : ∀ a ∈ A, Hyp.Same C (g₂ a) (g₁ a)) (h₁ : HypsIn (A.map g₁) C)
    (h₂ : HypsIn (E ++ A.map g₂) C) (hΘ : HypsIn Θ C)
    (d : Der.Raw σ true C (E ++ A.map g₁) Θ) : Der.Raw σ true C (E ++ A.map g₂) Θ := by
  refine cutAllD (A.map g₁) h₁ (fun x hx => ?_) h₂ hΘ
    (wknD d (fun y hy => ?_) (List.Subset.refl _) (fun y hy => ?_) hΘ)
  · obtain ⟨a, ha, rfl⟩ := List.memMapD g₁ A hx
    exact idSameD _ (Nat.lt_succ_self _) (hS a ha)
      (List.mem_append_right _ (List.mem_map_of_mem ha)) List.mem_cons_self
  · rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_right _ (List.mem_append_left _ hy)
    · exact List.mem_append_left _ hy
  · rcases List.mem_append.mp hy with hy | hy
    exacts [h₁ y hy, h₂ y hy]

/-- ⭐**The hypotheses of a grown premise, read back at their own places.** -/
def unwkD {B : Board} {f : Pos} {hf : B.tree.Has f} {C : Ctx} (inc : (B.at f hf).Inc C)
    (H : List (HypOn σ B)) (E : List (Hyp σ)) {Θ : List (Hyp σ)} (hE : HypsIn E C)
    (hΘ : HypsIn Θ C)
    (d : Der.Raw σ true C (E ++ (H.map (HypOn.wk inc)).map HypOn.toHyp) Θ) :
    Der.Raw σ true C (E ++ H.map HypOn.toHyp) Θ := by
  rw [List.map_map] at d
  refine relabelMapD (fun z => (z.wk inc).toHyp) HypOn.toHyp H E
    (fun z _ => Hyp.same_wk (C := C) (inc.at z.pos z.has) ⟨Tree.Le.refl _, rfl⟩ z.fml)
    (fun y hy => ?_) (fun y hy => ?_) hΘ d
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨Tree.Le.refl _, rfl⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact hE y hy
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
      exact ⟨inc.tree, inc.sd⟩

end Der.Raw

namespace Pf

open Der.Raw Proof.Img

set_option maxHeartbeats 400000 in
-- One match over the 25 rules of natural deduction; elaborating it takes about twice the default.
/-- ⭐⭐**Natural deduction into tree sequents with cut**: a proof of `φ` at a place of a board
    gives the tree sequent `Γ ⊢ H ⇒ ⟨Γ, φ⟩` at that place, its hypotheses at theirs. -/
def toDerD : ∀ {B : Board} {f : Pos} {hf : B.tree.Has f} {H : List (HypOn σ B)}
    {φ : WFF σ (B.at f hf)}, Pf σ B f hf H φ →
    Der.Raw σ true (B.at f hf) (H.map HypOn.toHyp) [⟨B.at f hf, φ⟩]
  | B, _, _, H, _, .ax (x := x) hm =>
      Der.Raw.idSameD _ (Nat.lt_succ_self _) (Hyp.Same.refl ⟨Tree.Le.refl _, rfl⟩)
        (List.mem_map_of_mem hm) List.mem_cons_self
  | _, _, _, _, _, .use (B := B₀) (p := f₀) (hp := hf₀) (Γ' := Γ') (H := H) (H' := H') (φ := φ)
      h S p => by
      let Γ := B₀.at f₀ hf₀
      let H₀ := H.map HypOn.toHyp
      let H₀' := H'.map HypOn.toHyp
      have d₀ := toDerD p
      have hin : HypsIn H₀' Γ := HypOn.mapIn H' f₀ hf₀
      have hin' : HypsIn H₀' Γ' := hin.mono h.in
      have hH : HypsIn H₀ Γ' := HypOn.mapIn H Γ'.focus Γ'.here
      have hHH : HypsIn (H₀' ++ H₀) Γ' := fun y hy =>
        (List.mem_append.mp hy).elim (hin' y) (hH y)
      have d₁ := retreeD (Δ' := H₀' ++ H₀) (Θ' := [⟨Γ, φ⟩]) d₀ h.tree h.sd hin
        (in_one (Ctx.In.refl Γ)) (List.subset_append_left _ _) (List.Subset.refl _) hHH
        (in_one h.in)
      have hS : ∀ x ∈ H₀', Der.Raw σ true Γ' H₀ (x :: [⟨Γ, φ⟩]) := fun x hx => by
        obtain ⟨i, hi⟩ := List.indexD H₀' x hx
        match hz : H'[i]? with
        | none =>
            exfalso
            rw [List.getElem?_map, hz] at hi
            cases hi
        | some z =>
            have e : z.toHyp = x := by
              rw [List.getElem?_map, hz] at hi
              exact Option.some.inj hi
            subst e
            have hx' : z.toHyp.1.In Γ' := hin' _ hx
            have hHo : HypsIn H₀ (z.toHyp.1.on Γ' hx') := HypOn.mapIn H z.pos _
            have d := toDerD (S i z hz)
            have d' := retreeD (C' := Γ') (Δ' := H₀) (Θ' := z.toHyp.on Γ' hx' :: [⟨Γ, φ⟩]) d
              (.refl _) rfl hHo (in_one (Ctx.In.refl _)) (List.Subset.refl _)
              (List.cons_subset_cons _ (List.nil_subset _)) hH
              (HypsIn.cons (hx := Ctx.on_in _ _ hx') (in_one h.in))
            exact relabelRD (Hyp.same_on z.toHyp hx') d' hH (in_one h.in)
      have d₂ := cutAllD H₀' hin' hS hH (in_one h.in) d₁
      exact relabelRD (Hyp.same_wk h (Ctx.In.refl Γ') φ) d₂ hH (fun _ h => by cases h)
  | B, f, hf, H, _, .top_intro => .topR List.mem_cons_self
  | B, f, hf, H, _, .bot_elim (q := q) hq φ p => by
      let Γ := B.at f hf
      let Γ' := B.at q hq
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hH' : HypsIn H₀ Γ' := HypOn.mapIn H q hq
      have d := toDerD p
      exact retreeD (Θ := []) (.cut (φ := .bot) rfl (Ctx.In.refl Γ') d (.botL List.mem_cons_self))
        (Tree.Le.refl _) rfl hH' (fun _ h => by cases h)
        (List.Subset.refl _) (List.nil_subset _) hH (in_one (Ctx.In.refl Γ))
  | B, f, hf, H, _, .and_intro (φ := φ) (ψ := ψ) p q => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have d₁ := toDerD p
      have d₂ := toDerD q
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d₁' := wknD (Θ' := [⟨Γ, φ⟩, ⟨Γ, φ.and ψ⟩]) d₁ (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      have d₂' := wknD (Θ' := [⟨Γ, ψ⟩, ⟨Γ, φ.and ψ⟩]) d₂ (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      exact .andR List.mem_cons_self d₁' d₂'
  | B, f, hf, H, _, .and_elim1 (φ := φ) (ψ := ψ) p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have d := toDerD p
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d₁ := wknD (Θ' := [⟨Γ, φ.and ψ⟩, ⟨Γ, φ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      exact .cut rfl hx d₁ (.andL List.mem_cons_self
        (axSameD List.mem_cons_self List.mem_cons_self hx))
  | B, f, hf, H, _, .and_elim2 (φ := φ) (ψ := ψ) p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have d := toDerD p
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d₁ := wknD (Θ' := [⟨Γ, φ.and ψ⟩, ⟨Γ, ψ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      exact .cut rfl hx d₁ (.andL List.mem_cons_self
        (axSameD (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hx))
  | B, f, hf, H, _, .or_intro1 (φ := φ) ψ p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have d := toDerD p
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d' := wknD (Θ' := [⟨Γ, φ⟩, ⟨Γ, ψ⟩, ⟨Γ, φ.or ψ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) (in_one hx)))
      exact .orR List.mem_cons_self d'
  | B, f, hf, H, _, .or_intro2 φ (ψ := ψ) p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have d := toDerD p
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d' := wknD (Θ' := [⟨Γ, φ⟩, ⟨Γ, ψ⟩, ⟨Γ, φ.or ψ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) (in_one hx)))
      exact .orR List.mem_cons_self d'
  | B, f, hf, H, _, .or_elim (φ := φ) (ψ := ψ) (χ := χ) p q r => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p
      have dq := toDerD q
      have dr := toDerD r
      have d₁ := wknD (Θ' := [⟨Γ, φ.or ψ⟩, ⟨Γ, χ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      have dq' := wknD (Δ' := ⟨Γ, φ⟩ :: ⟨Γ, φ.or ψ⟩ :: H₀) dq (by subs) (List.Subset.refl _)
        (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hH)) (in_one hx)
      have dr' := wknD (Δ' := ⟨Γ, ψ⟩ :: ⟨Γ, φ.or ψ⟩ :: H₀) dr (by subs) (List.Subset.refl _)
        (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hH)) (in_one hx)
      exact .cut rfl hx d₁ (.orL List.mem_cons_self dq' dr')
  | B, f, hf, H, _, .imp_intro (φ := φ) (ψ := ψ) p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p
      have d' := wknD (Θ' := [⟨Γ, ψ⟩, ⟨Γ, φ.imp ψ⟩]) d (List.Subset.refl _) (by subs)
        (HypsIn.cons (hx := hx) hH) (HypsIn.cons (hx := hx) (in_one hx))
      exact .impR List.mem_cons_self d'
  | B, f, hf, H, _, .imp_elim (φ := φ) (ψ := ψ) p q => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p
      have dq := toDerD q
      have d₁ := wknD (Θ' := [⟨Γ, φ.imp ψ⟩, ⟨Γ, ψ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      have dq' := wknD (Δ' := ⟨Γ, φ.imp ψ⟩ :: H₀) (Θ' := [⟨Γ, φ⟩, ⟨Γ, ψ⟩]) dq (by subs)
        (by subs) (HypsIn.cons (hx := hx) hH) (HypsIn.cons (hx := hx) (in_one hx))
      exact .cut rfl hx d₁ (.impL List.mem_cons_self dq'
        (axSameD List.mem_cons_self List.mem_cons_self hx))
  | B, f, hf, H, _, .lem φ => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hx : Γ.In Γ := Ctx.In.refl Γ
      exact .orR List.mem_cons_self (.impR (List.mem_cons_of_mem _ List.mem_cons_self)
        (axSameD List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hx))
  | B, f, hf, H, _, .all_intro (T := T) (hT := hT) (φ := φ) p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hC : Γ.In (Γ.addEntry T hT) := (Γ.inc_addEntry T hT).in
      have d := unwkD (Γ.inc_addEntry T hT) H [] HypsIn.empty (in_one (Ctx.In.refl _)) (toDerD p)
      have d' := wknD (Θ' := [⟨_, φ.instFresh⟩, ⟨Γ, .all T hT φ⟩]) d (List.Subset.refl _)
        (by subs) (hH.mono hC) (HypsIn.cons (hx := Ctx.In.refl _) (in_one hC))
      exact .allR List.mem_cons_self (Hyp.reads_self Γ _) d'
  | B, f, hf, H, _, .all_elim (T := T) (hT := hT) (φ := φ) t p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p
      have d₁ := wknD (Θ' := [⟨Γ, .all T hT φ⟩, ⟨Γ, φ.inst t⟩]) d (List.Subset.refl _)
        (by subs) hH (HypsIn.cons (hx := hx) (in_one hx))
      have dI : Der.Raw σ true Γ (⟨Γ, φ.inst t⟩ :: ⟨Γ, .all T hT φ⟩ :: H₀)
          [⟨Γ, φ.inst t⟩] :=
        axSameD List.mem_cons_self List.mem_cons_self hx
      exact .cut rfl hx d₁ (.allL List.mem_cons_self (Hyp.reads_self Γ _) t dI)
  | B, f, hf, H, _, .ex_intro (T := T) (hT := hT) (φ := φ) t p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p
      have d' := wknD (Θ' := [⟨Γ, φ.inst t⟩, ⟨Γ, .ex T hT φ⟩]) d (List.Subset.refl _)
        (by subs) hH (HypsIn.cons (hx := hx) (in_one hx))
      exact .exR List.mem_cons_self (Hyp.reads_self Γ _) t d'
  | B, f, hf, H, _, .ex_elim (T := T) (hT := hT) (φ := φ) (χ := χ) p q => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have hC : Γ.In (Γ.addEntry T hT) := (Γ.inc_addEntry T hT).in
      have hHC : HypsIn (⟨_, φ.instFresh⟩ :: H₀) (Γ.addEntry T hT) :=
        HypsIn.cons (hx := Ctx.In.refl _) (hH.mono hC)
      have d := toDerD p
      have dq := unwkD (Γ.inc_addEntry T hT) H [_] (in_one (Ctx.In.refl _)) (in_one
        (Ctx.In.refl _)) (toDerD q)
      have dq₁ := relabelRD (Θ := [])
        (Hyp.same_wk (Γ.inc_addEntry T hT) (Ctx.In.refl _) χ).symm dq hHC (fun _ h => by cases h)
      have dq₃ := wknD (Δ' := ⟨_, φ.instFresh⟩ :: ⟨Γ, .ex T hT φ⟩ :: H₀) dq₁ (by subs)
        (List.Subset.refl _)
        (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.cons (hx := hC) (hH.mono hC))) (in_one hC)
      have d₁ := wknD (Θ' := [⟨Γ, .ex T hT φ⟩, ⟨Γ, χ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      exact .cut rfl hx d₁ (.exL List.mem_cons_self (Hyp.reads_self Γ _) dq₃)
  | B, f, hf, H, _, .eq_intro t => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hx : Γ.In Γ := Ctx.In.refl Γ
      exact .refl hx t (axSameD List.mem_cons_self List.mem_cons_self hx)
  | B, f, hf, H, _, .eq_elim (φ := φ) s t p q => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have dp := toDerD p
      have dq := toDerD q
      have d₀ := Der.Raw.replGenD (k := true) φ s t
      have d₃ := wknD (Δ' := ⟨Γ, φ.inst s⟩ :: ⟨Γ, .eq s t⟩ :: H₀)
        (Θ' := [⟨Γ, φ.inst t⟩]) d₀ (by subs) (List.Subset.refl _)
        (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hH)) (in_one hx)
      have dq' := wknD (Δ' := ⟨Γ, .eq s t⟩ :: H₀) (Θ' := [⟨Γ, φ.inst s⟩, ⟨Γ, φ.inst t⟩]) dq
        (by subs) (by subs) (HypsIn.cons (hx := hx) hH) (HypsIn.cons (hx := hx) (in_one hx))
      have dp' := wknD (Θ' := [⟨Γ, .eq s t⟩, ⟨Γ, φ.inst t⟩]) dp (List.Subset.refl _) (by subs)
        hH (HypsIn.cons (hx := hx) (in_one hx))
      exact .cut rfl hx dp' (.cut rfl hx dq' d₃)
  | B, f, hf, H, _, .nu_intro (m := m) (hm := hm) (φ := φ) p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hC : Γ.In (Γ.nu m hm) := (Γ.inc_nu m hm).in
      have d := unwkD (Γ.inc_nu m hm) H [] HypsIn.empty (in_one (Ctx.In.refl _)) (toDerD p)
      have d' := wknD (Θ' := [⟨_, φ⟩, ⟨Γ, .nu m hm φ⟩]) d (List.Subset.refl _) (by subs)
        (hH.mono hC) (HypsIn.cons (hx := Ctx.In.refl _) (in_one hC))
      exact .nuR List.mem_cons_self (Hyp.reads_self Γ _) d'
  | B, f, hf, H, _, .law (pre := pre) (post := post) hL p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p
      have d₁ := wknD (Θ' := [⟨Γ, pre⟩, ⟨Γ, post⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      have dI := axSameD (k := true) (C := Γ) (Δ := ⟨Γ, post⟩ :: H₀) (Θ := [⟨Γ, post⟩])
        List.mem_cons_self List.mem_cons_self hx
      exact .law hx hL d₁ dI
  | B, f, hf, H, _, .nu_elim (m := m) (hm := hm) (φ := φ) ha p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have d := toDerD p
      have d₁ := wknD (Θ' := [⟨Γ, .nu m hm φ⟩, ⟨Γ, φ.move (Γ.nuE m hm ha)⟩]) d
        (List.Subset.refl _) (by subs) hH (HypsIn.cons (hx := hx) (in_one hx))
      have dI := axSameD (k := true) (C := Γ)
        (Δ := ⟨Γ, φ.move (Γ.nuE m hm ha)⟩ :: ⟨Γ, .nu m hm φ⟩ :: H₀)
        (Θ := [⟨Γ, φ.move (Γ.nuE m hm ha)⟩]) List.mem_cons_self List.mem_cons_self hx
      exact .cut rfl hx d₁ (.nuL List.mem_cons_self (Hyp.reads_self Γ _) ha dI)
  | B, f, hf, H, _, .goto_intro (t := t) (ha := ha) (φ := φ) p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hg : (Γ.goto t ha).In Γ := Ctx.goto_in (Ctx.In.refl Γ) t ha
      have hH' : HypsIn H₀ (Γ.goto t ha) := HypOn.mapIn H t ha.has.2
      have d := toDerD p
      have d' := retreeD (C' := Γ) (Δ' := H₀) (Θ' := [⟨Γ.goto t ha, φ⟩, ⟨Γ, .goto t ha φ⟩]) d
        (.refl _) rfl hH' (in_one (Ctx.In.refl _)) (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hg) (in_one (Ctx.In.refl Γ)))
      exact .gotoR List.mem_cons_self d'
  | B, _, _, H, _, .goto_elim (p := f) (hp := hf) (t := t) (ha := ha) (φ := φ) p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have hg : (Γ.goto t ha).In Γ := Ctx.goto_in hx t ha
      have hH' : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hH : HypsIn H₀ (Γ.goto t ha) := HypOn.mapIn H t ha.has.2
      have d := toDerD p
      have d₁ := wknD (Θ' := [⟨Γ, .goto t ha φ⟩, ⟨Γ.goto t ha, φ⟩]) d (List.Subset.refl _)
        (by subs) hH' (HypsIn.cons (hx := hx) (in_one hg))
      have dI := axSameD (k := true) (C := Γ)
        (Δ := ⟨Γ.goto t ha, φ⟩ :: ⟨Γ, .goto t ha φ⟩ :: H₀) (Θ := [⟨Γ.goto t ha, φ⟩])
        List.mem_cons_self List.mem_cons_self hg
      exact retreeD (.cut rfl hx d₁ (.gotoL List.mem_cons_self dI)) (.refl _) rfl hH' (in_one hg)
        (List.Subset.refl _) (List.Subset.refl _) hH (in_one (Ctx.In.refl _))
  | B, f, hf, H, _, .opn_intro (y := y) (hy := hy) (φ := φ) ho p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hC : Γ.In (Γ.openW y hy) := (Γ.inc_openW y hy).in
      have d := unwkD (Γ.inc_openW y hy) H [] HypsIn.empty (in_one (Ctx.In.refl _)) (toDerD p)
      have d' := wknD (Θ' := [⟨_, φ⟩, ⟨Γ, .opn y hy φ⟩]) d (List.Subset.refl _) (by subs)
        (hH.mono hC) (HypsIn.cons (hx := Ctx.In.refl _) (in_one hC))
      exact .opnR List.mem_cons_self (Hyp.reads_self Γ _) ho d'
  | B, f, hf, H, _, .opn_elim (y := y) (hy := hy) (φ := φ) (χ := χ) p q => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hx : Γ.In Γ := Ctx.In.refl Γ
      have hC : Γ.In (Γ.openW y hy) := (Γ.inc_openW y hy).in
      have hHC : HypsIn (⟨_, φ⟩ :: H₀) (Γ.openW y hy) :=
        HypsIn.cons (hx := Ctx.In.refl _) (hH.mono hC)
      have d := toDerD p
      have dq := unwkD (Γ.inc_openW y hy) H [_] (in_one (Ctx.In.refl _)) (in_one (Ctx.In.refl _))
        (toDerD q)
      have dq₁ := relabelRD (Θ := [])
        (Hyp.same_wk (Γ.inc_openW y hy) (Ctx.In.refl _) χ).symm dq hHC (fun _ h => by cases h)
      have dq₂ := wknD (Δ' := ⟨_, φ⟩ :: ⟨Γ, .opn y hy φ⟩ :: H₀) dq₁ (by subs)
        (List.Subset.refl _)
        (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.cons (hx := hC) (hH.mono hC))) (in_one hC)
      have d₁ := wknD (Θ' := [⟨Γ, .opn y hy φ⟩, ⟨Γ, χ⟩]) d (List.Subset.refl _) (by subs) hH
        (HypsIn.cons (hx := hx) (in_one hx))
      exact .cut rfl hx d₁ (.opnL List.mem_cons_self (Hyp.reads_self Γ _) dq₂)
  | B, f, hf, H, _, .D_open (m := m) (χ := χ) hD hm p => by
      let Γ := B.at f hf
      let H₀ := H.map HypOn.toHyp
      have hH : HypsIn H₀ Γ := HypOn.mapIn H f hf
      have hHC := hH.mono (Γ.inc_nu m hm).in
      have d := unwkD (Γ.inc_nu m hm) H [] HypsIn.empty (in_one (Ctx.In.refl _)) (toDerD p)
      have d' := relabelRD (Θ := [])
        (Hyp.same_wk (Γ.inc_nu m hm) (Ctx.In.refl _) χ).symm d hHC (fun _ h => by cases h)
      exact .serial hD hm d'

end Pf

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

/-- ⭐⭐**Natural deduction into tree sequents with cut**, from hypotheses at their own
    contexts: the proof's hypotheses read back (`Der.Raw.relabelMapD`). -/
def Proof.Img.toDerD {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} {hin : HypsIn H Γ}
    (p : Proof.Img σ Γ H φ hin) : Der.Raw σ true Γ H [⟨Γ, φ⟩] := by
  have d := Pf.toDerD p
  have e : (Hyps.img H hin).map HypOn.toHyp =
      H.attach.map (fun a => (a.1.img (hin a.1 a.2)).toHyp) := by
    unfold Hyps.img
    rw [List.pmap_eq_map_attach, List.map_map]
    rfl
  rw [e] at d
  have d' := Der.Raw.relabelMapD (E := []) (fun a => (a.1.img (hin a.1 a.2)).toHyp) Subtype.val
    H.attach (fun a _ => (Hyp.same_on a.1 (hin a.1 a.2)).symm) (fun y hy => ?_)
    (fun y hy => ?_) (Proof.Img.in_one (Ctx.In.refl Γ)) d
  · rw [List.nil_append, List.attach_map_subtype_val] at d'
    exact d'
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨Tree.Le.refl _, rfl⟩
  · rw [List.nil_append, List.attach_map_subtype_val] at hy
    exact hin y hy

/-- ⭐⭐**Natural deduction into tree sequents with cut.** -/
theorem Proof.Img.toDer {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} {hin : HypsIn H Γ}
    (p : Proof.Img σ Γ H φ hin) : Nonempty (Der.Raw σ true Γ H [⟨Γ, φ⟩]) :=
  ⟨p.toDerD⟩

/-- ⭐⭐**Natural deduction and tree sequents with cut prove the same.** -/
theorem Der.nd_iff {Γ : Ctx} {φ : WFF σ Γ} :
    Nonempty (Proof σ Γ [] φ) ↔ Nonempty (Der σ true Γ [] [.here φ]) :=
  ⟨fun ⟨p⟩ => ⟨Pf.toDerD p⟩, fun ⟨d⟩ => ⟨Proof.Img.posTree rfl HypsIn.empty
    (d.toND (fun _ h => by cases h) (Proof.Img.in_one (Ctx.In.refl Γ)))⟩⟩

end V14
