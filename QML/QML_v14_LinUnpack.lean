import QML.QML_v14_LinMain

/-!
# QML v14 — linear trees: unpacking at a linear context (Stage B)

A packing of a sequent over a linear tree, proved linearly at the root, unpacks at the sequent's
own context: going up the path, each place's `∀`s are instantiated at the place's entries, its
`□⁰`s eliminated at its openings, its body applied to the place's hypotheses, and each box opened
along the tree's arrow to the place above (`docs/v14-plan.md` §7.2p, Stage B).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## A packing's place grows towards the sequent's -/

theorem Ctx.atP_tree (Γ : Ctx) (q : Pos) (hq : Γ.tree.Has q) : (Γ.atP q hq).tree = Γ.tree := rfl

theorem Ctx.atP_focus (Γ : Ctx) (q : Pos) (hq : Γ.tree.Has q) : (Γ.atP q hq).focus = q := rfl

/-- A packing's layer at its place is included in the sequent's there. -/
theorem Packs.layer_le {C : Ctx} {Δ Θ : List (Hyp σ)} : ∀ {P : Ctx} {ψ : WFF σ P},
    Packs C Δ Θ P ψ → ∃ ℓ ℓC, P.tree.at P.focus = some ℓ ∧ C.tree.at P.focus = some ℓC ∧
      ℓ.Le ℓC
  | P, _, .ent (T := T) h => by
      obtain ⟨ℓ, ℓC, e1, e2, hle⟩ := Packs.layer_le h
      obtain ⟨ℓ₀, e0⟩ := P.here
      have e1' : (P.tree.at P.focus).map (Layer.addE T) = some ℓ := by
        have := e1
        change (P.tree.modify (Layer.addE T) P.focus).at P.focus = some ℓ at this
        rwa [Tree.at_modify, if_pos rfl] at this
      rw [e0] at e1'
      obtain rfl := Option.some.inj e1'
      exact ⟨ℓ₀, ℓC, e0, e2, (Layer.le_addE T ℓ₀).trans hle⟩
  | P, _, .opn (y := y) _ h => by
      obtain ⟨ℓ, ℓC, e1, e2, hle⟩ := Packs.layer_le h
      obtain ⟨ℓ₀, e0⟩ := P.here
      have e1' : (P.tree.at y.pos).map (Layer.openF y) = some ℓ ∧ y.pos = P.focus ∨
          P.tree.at P.focus = some ℓ := by
        have := e1
        change (P.tree.modify (Layer.openF y) y.pos).at P.focus = some ℓ at this
        rw [Tree.at_modify] at this
        split_ifs at this with hy
        · exact Or.inl ⟨hy ▸ this, hy.symm⟩
        · exact Or.inr this
      rcases e1' with ⟨e1', hy⟩ | e1'
      · rw [hy, e0] at e1'
        obtain rfl := Option.some.inj e1'
        exact ⟨ℓ₀, ℓC, e0, e2, (Layer.le_openF y ℓ₀).trans hle⟩
      · exact ⟨ℓ, ℓC, e1', e2, hle⟩
  | P, _, .body hl _ _ _ => by
      obtain ⟨ℓ, e0⟩ := P.here
      exact ⟨ℓ, ℓ, e0, hl ▸ e0, .refl ℓ⟩

/-- ⭐**A packed context at any stage is included in the place of the sequent's tree at its
    focus.** -/
theorem PathOK.inc_stage {C P : Ctx} (h : PathOK C P) {ℓ ℓC : Layer}
    (e1 : P.tree.at P.focus = some ℓ) (e2 : C.tree.at P.focus = some ℓC) (hle : ℓ.Le ℓC) :
    P.Inc (C.atP P.focus ⟨ℓC, e2⟩) := by
  refine ⟨fun q ℓ' hq => ?_, rfl, h.sd⟩
  by_cases e : q = P.focus
  · subst e
    rw [e1] at hq
    obtain rfl := Option.some.inj hq
    exact ⟨ℓC, e2, hle⟩
  · exact ⟨ℓ', (h.agree q ⟨ℓ', hq⟩ e).symm.trans hq, .refl ℓ'⟩

/-! ## `∀` at an entry the context has -/

/-- ⭐**A binder's body at an address, η-expanded or not, is the same formula.** -/
theorem WFF.inst_eta {G : Ctx} {T : Ty} {hT : G.toView.WfTy T} (χ : WFF σ (G.bind T hT))
    (w : Addr) (hw : G.toView.Ty w T) : χ.inst (Term.eta T w hw hT) = χ.instE (.ren w) hw := by
  have hθ : Subst.ObsFrom G.tree (Subst.inst G (Term.eta (σ := σ) T w hw hT).ent)
      (Subst.inst G (.ren w)) := fun L _ r => by
    unfold Subst.inst Subst.set
    dsimp only
    split_ifs
    · exact fun ss => SubE.obsAt_eta ss w hw hT w (Addr.move_id _) (.inl rfl)
    · exact SubE.ObsIn.refl L _
  exact eq_of_heq (WFF.subst_obs hθ _ _ rfl (Tree.Le.refl _) χ)

/-- ⭐**The fresh instance, weakened to a context that has the entry**, is the weakened body at
    the entry. -/
theorem WFF.instFresh_wk_at {P G : Ctx} (h : P.Inc G) {T : Ty} {hT : P.toView.WfTy T}
    (hT' : G.toView.WfTy (T.move (fun p => p) (fun r => r.name)))
    (h₂ : (P.addEntry T hT).Inc G) (φ : WFF σ (P.bind T hT))
    (hw : (SubE.ren (.root ⟨G.focus, .free P.nextEntry⟩) : SubE σ).Fits G.tree G.focus
      (T.move (fun p => p) (fun r => r.name))) :
    φ.instFresh.wk h₂ = (φ.move (h.moves.bind T hT hT')).instE _ hw := by
  refine eq_of_heq (WFF.move_subst _ _ (h.moves.bind T hT hT') h₂.moves rfl (fun _ _ => rfl)
    ?_ φ)
  intro r hr
  unfold Subst.inst
  rcases Ctx.hasRoot_bind hr with rfl | ht
  · rw [Subst.set_self]
    dsimp only
    rw [show (⟨P.focus, Name.bnd P.sd⟩ : Root) = ⟨G.focus, .bnd G.sd⟩ by rw [h.focus, h.sd],
      Subst.set_self]
    refine .ren _ ?_
    simp only [Addr.move]
    rw [h.focus]
  · have hne : r ≠ ⟨P.focus, .bnd P.sd⟩ := fun e' => Tree.not_hasRoot_slot
      (Tree.slotsBelow_nextSlot _) P.focus (e' ▸ ht)
    have hne' : (⟨r.pos, r.name⟩ : Root) ≠ ⟨G.focus, .bnd G.sd⟩ := fun e' =>
      Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot G.tree) G.focus
        (e' ▸ h.moves.view.tree.hasRoot ht)
    rw [Subst.set_ne hne, Subst.set_ne hne']
    exact .ren _ rfl

/-! ## The stages, unpacked at the sequent's own places -/

namespace LinPr

variable {B : List (Hyp σ)}

/-- ⭐**`∀` at an entry the place has**: a weakened `∀` gives the weakened fresh instance. -/
theorem all_at {P G : Ctx} (h : P.Inc G) {T : Ty} {hT : P.toView.WfTy T}
    (h₂ : (P.addEntry T hT).Inc G) {φ : WFF σ (P.bind T hT)}
    (hz : LinPr G B ((WFF.all T hT φ).wk h)) : LinPr G B (φ.instFresh.wk h₂) := by
  have hT' : G.toView.WfTy (T.move (fun p => p) (fun r => r.name)) := by
    have := hT.move h.moves.view.tree P.good G.good P.here
    rw [← h.moves.view.focus] at this
    exact this
  have hw : G.toView.Ty (.root ⟨G.focus, .free P.nextEntry⟩)
      (T.move (fun p => p) (fun r => r.name)) := by
    refine ⟨rfl, ?_⟩
    rw [Ty.move_id]
    have := h₂.tree.entry (P.entry_addEntry T hT)
    rw [h.focus]
    exact this
  have k := LinPr.all_elim (Term.eta _ _ hw hT') hz
  rw [WFF.inst_eta, ← WFF.instFresh_wk_at h hT' h₂ φ hw] at k
  exact k

/-- A layer with an opening it has already. -/
theorem _root_.V14.Tree.le_openW_of {L : Tree} {y : Addr} (hy : L.Opened y) :
    (L.openW y).Le L := fun q ℓ hq => by
  obtain ⟨ℓ₀, e₀, hy₀⟩ := hy
  change (L.modify (Layer.openF y) y.pos).at q = some ℓ at hq
  rw [Tree.at_modify] at hq
  split_ifs at hq with e
  · subst e
    rw [e₀] at hq
    obtain rfl := Option.some.inj hq
    refine ⟨ℓ₀, e₀, ⟨List.prefix_refl _, fun _ _ h => h, fun z hz => ?_, fun h => h⟩⟩
    rcases List.mem_append.mp hz with hz | hz
    · exact hz
    · obtain rfl := List.mem_singleton.mp hz; exact hy₀
  · exact ⟨ℓ, hq, .refl ℓ⟩

/-- ⭐**`□⁰` at an opening the place has**: a weakened `□⁰` gives its weakened body. -/
theorem boxW_at {P G : Ctx} (h : P.Inc G) {y : Addr} {hy : ∃ X, P.tree.Wit y X}
    (h₂ : (P.openW y hy).Inc G) {φ : WFF σ (P.openW y hy)} (hin : HypsIn B G)
    (hyo : G.tree.Opened y) (hz : LinPr G B ((WFF.boxW y hy φ).wk h)) :
    LinPr G B (φ.wk h₂) := by
  have hy' : ∃ X, G.tree.Wit y X := hy.elim fun X hX => ⟨X, h.tree.wit hX⟩
  rw [WFF.wk_boxW h hy hy'] at hz
  have k := LinPr.boxW_elim hin hz
  have hG : (G.openW y hy').Inc G :=
    ⟨Tree.le_openW_of hyo, rfl, Tree.nextSlot_openW _ _⟩
  have k' := LinPr.weakTo hz.lin hG (hin.mono (G.inc_openW y hy').in) k
  rwa [WFF.wk_trans] at k'

theorem _root_.V14.Tree.Le.add_of {L L' : Tree} (h : L.Le L') {c : Pos} {ℓ : Layer}
    (hc : L'.at c = some ℓ) (hf : ℓ.frozen = false) : (L.add c false).Le L' := fun q ℓ' hq => by
  rw [Tree.at_add] at hq
  split_ifs at hq with e
  · subst e
    obtain rfl := Option.some.inj hq
    exact ⟨ℓ, hc, Layer.new_le false fun _ => hf⟩
  · exact h q ℓ' hq

/-- ⭐**A packed box opened along the tree's arrow** to its child. -/
theorem pbox_at {P G : Ctx} (h : P.Inc G) {b : ℕ} {hb : P.tree.Good b}
    {ψ : WFF σ (WFF.boxCtx (P.withBd b hb))} (ha : G.tree.Arrow G.focus (b :: P.focus))
    (hc : (WFF.boxCtx (P.withBd b hb)).Inc (G.goto _ ha))
    (hz : LinPr G B ((P.pbox b hb ψ).wk h)) : LinPr (G.goto _ ha) B (ψ.wk hc) := by
  have h₁ : (P.withBd b hb).Inc G := (P.inc_withBd b hb).trans h
  have hz' : LinPr G B ((WFF.box ψ).wk h₁) := by rw [← WFF.wk_trans]; exact hz
  have hf : P.focus = G.focus := h.focus.symm
  have ha' : G.tree.Arrow (P.withBd b hb).focus (b :: P.focus) := by
    have := ha; rw [← hf] at this; exact this
  have k := LinPr.nu_elim ha' hz'
  obtain ⟨ℓc, hℓc, hfc⟩ := G.thawed _ ha.has.2
  have hW : ((P.withBd b hb).nu P.focus P.here).Inc G :=
    ⟨Tree.Le.add_of h₁.tree hℓc hfc, h.focus, h₁.sd⟩
  have e := WFF.move_move (h₁.moves.nu (P.withBd b hb).focus (P.withBd b hb).here)
    (G.nuE _ _ ha') hW.moves rfl (fun p hp => by
      change upd (fun p => p) (G.newAt P.focus) (b :: P.focus)
        (upd (fun p => p) (b :: P.focus) (G.newAt P.focus) p) = p
      by_cases e : p = b :: P.focus
      · subst e
        rw [upd_self, upd_self]
      · have hp' : P.tree.Has p := (Tree.has_add hp).resolve_left e
        have hne : p ≠ G.newAt P.focus := G.toView.ne_newAt (h₁.tree.sk.has _ hp') _
        rw [upd_ne e, upd_ne hne]) (fun _ _ => rfl)
    (WFF.goto _ ((P.withBd b hb).arrow_nu _ (P.withBd b hb).here) ψ)
  exact LinPr.goto_elim (k.cast (eq_of_heq e))

end LinPr

/-! ## Leaves, from the sequent's hypotheses -/

theorem forall₂_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {a : α}, a ∈ l₁ → ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hab hl, _, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨b, hb, hr⟩ := forall₂_left hl h
        exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem Hyps.mem_at_inv {Δ : List (Hyp σ)} {q : Pos} {x : Hyp σ} (h : x ∈ Hyps.at Δ q) :
    ∃ z ∈ Δ, z.strip = x ∧ x.1.focus = q := by
  obtain ⟨hm, hf⟩ := List.mem_filter.mp h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
  exact ⟨z, hz, rfl, by simpa using hf⟩

/-- Weakenings into equal contexts. -/
theorem WFF.wk_heq {P Γ₁ Γ₂ : Ctx} (e : Γ₁ = Γ₂) (h₁ : P.Inc Γ₁) (h₂ : P.Inc Γ₂) (y : WFF σ P) :
    HEq (y.wk h₁) (y.wk h₂) := by
  subst e; rfl

/-- ⭐**A hypothesis's strip at its place**, from the hypothesis at its own. -/
theorem LinPr.strip_on {C : Ctx} {B : List (Hyp σ)} : ∀ {Γz : Ctx} (φ : WFF σ Γz) (hz : Γz.In C)
    (hs : (φ.strip).1.In C), LinPr (Γz.on C hz) B (φ.wk (Ctx.inc_on hz)) →
    LinPr ((φ.strip).1.on C hs) B ((φ.strip).2.wk (Ctx.inc_on hs))
  | Γz, .goto t ha φ, hz, hs, h => by
      have k := LinPr.goto_elim (Γ := Γz.on C hz) h
      exact LinPr.strip_on φ (Ctx.goto_in hz t ha) hs k
  | _, .atom _, _, _, h => h
  | _, .eq _ _, _, _, h => h
  | _, .top, _, _, h => h
  | _, .bot, _, _, h => h
  | _, .and _ _, _, _, h => h
  | _, .or _ _, _, _, h => h
  | _, .imp _ _, _, _, h => h
  | _, .all _ _ _, _, _, h => h
  | _, .ex _ _ _, _, _, h => h
  | _, .nu _ _ _, _, _, h => h
  | _, .opn _ _ _, _, _, h => h

/-! ## Unpacking -/

section Unpack

variable {Γ : Ctx} {Δ : List (Hyp σ)} {φ : WFF σ Γ}

/-- The goal's leaf: the packed place is the goal's. -/
theorem Emb.goal {P : Ctx} {a : WFF σ P} {x : Hyp σ} (hφ : φ.Stk)
    (hx : x ∈ Hyps.at [⟨Γ, φ⟩] P.focus) (he : Emb Γ P a x) :
    Γ.focus = P.focus ∧ ∃ h' : P.Inc (Γ.on Γ (Ctx.In.refl Γ)), a.wk h' = φ.wk (Ctx.inc_on _) := by
  obtain ⟨z, hz, rfl, hzf⟩ := Hyps.mem_at_inv hx
  obtain rfl := List.mem_singleton.mp hz
  have e : Hyp.strip (⟨Γ, φ⟩ : Hyp σ) = ⟨Γ, φ⟩ := WFF.strip_of_stk hφ
  rw [e] at he hzf
  obtain ⟨hxin, h', e'⟩ := he
  exact ⟨hzf, h', e'⟩

mutual

/-- ⭐⭐**Unpacking**: a packing of `Γ ⊢ Δ ⇒ φ` at a packed context on the path, held at its
    place of `Γ`'s tree, refutes `¬φ` there with `Δ`. -/
theorem Packs.unpack (hL : Γ.tree.Linear) (hΔ : HypsIn Δ Γ) (hφ : φ.Stk) :
    ∀ {P : Ctx} {ψ : WFF σ P}, Packs Γ Δ [⟨Γ, φ⟩] P ψ → PathOK Γ P →
    ∀ (hq : Γ.tree.Has P.focus) (ι : P.Inc (Γ.atP P.focus hq)) {B : List (Hyp σ)},
    HypsIn B Γ → (∀ x ∈ Δ, x ∈ B) → ⟨Γ, φ.neg⟩ ∈ B →
    LinPr (Γ.atP P.focus hq) B (ψ.wk ι) → LinPr (Γ.atP P.focus hq) B .bot
  | P, _, .ent (T := T) (hT := hT) hp, hP, hq, ι, B, hin, hsub, hneg, h => by
      have hP' : PathOK Γ (P.addEntry T hT) := hP.modify rfl rfl (P.inc_addEntry T hT).sd.symm
      obtain ⟨ℓ, ℓC, e1, e2, hle⟩ := Packs.layer_le hp
      have ι' := hP'.inc_stage e1 e2 hle
      exact Packs.unpack hL hΔ hφ hp hP' hq ι' hin hsub hneg (LinPr.all_at ι ι' h)
  | P, _, .opn (y := y) (hy := hy) hyf hp, hP, hq, ι, B, hin, hsub, hneg, h => by
      have hP' : PathOK Γ (P.openW y hy) := hP.modify
        (by change P.tree.modify (Layer.openF y) y.pos = _; rw [hyf]) rfl
        (P.inc_openW y hy).sd.symm
      obtain ⟨ℓ, ℓC, e1, e2, hle⟩ := Packs.layer_le hp
      have ι' := hP'.inc_stage e1 e2 hle
      have hyo : (Γ.atP P.focus hq).tree.Opened y :=
        hy.elim fun _ hX => ι'.tree.opened hX.opened_openW
      have hinG : HypsIn B (Γ.atP P.focus hq) := fun x hx => ⟨(hin x hx).tree, (hin x hx).sd⟩
      exact Packs.unpack hL hΔ hφ hp hP' hq ι' hin hsub hneg (LinPr.boxW_at ι ι' hinG hyo h)
  | P, _, .body (ls := ls) (rs := rs) (bs := bs) hl hls hrs hbs, hP, hq, ι, B, hin, hsub,
      hneg, h => by
      rw [WFF.wk_imp, WFF.wk_conj, WFF.wk_disj, List.map_append] at h
      have hLG : (Γ.atP P.focus hq).tree.Linear := hL
      have hinG : HypsIn B (Γ.atP P.focus hq) := fun x hx => ⟨(hin x hx).tree, (hin x hx).sd⟩
      have hc : LinPr (Γ.atP P.focus hq) B (WFF.conj (ls.map (·.wk ι))) := by
        refine LinPr.conj_intro hLG _ fun a ha => ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        obtain ⟨x, hx, he⟩ := forall₂_left hls hy
        obtain ⟨⟨Γz, χ⟩, hz, rfl, hzf⟩ := Hyps.mem_at_inv hx
        obtain ⟨hxin, h', e⟩ := he
        have k := LinPr.strip_on χ (hΔ _ hz) hxin
          (LinPr.ax (Γ := Γz.on Γ (hΔ _ hz)) hL (hsub _ hz) (Ctx.inc_on (hΔ _ hz)))
        rw [← e] at k
        have eC : (Hyp.strip (⟨Γz, χ⟩ : Hyp σ)).1.on Γ hxin = Γ.atP P.focus hq :=
          Ctx.eq_of_parts rfl rfl hzf
        exact LinPr.ctxCast eC (WFF.wk_heq eC _ _ y) k
      have hd := LinPr.imp_elim h hc
      refine LinPr.disj_elim hinG hd fun δ hδ => ?_
      have hin' : HypsIn (⟨Γ.atP P.focus hq, δ⟩ :: B) Γ := hin.cons ⟨Tree.Le.refl _, rfl⟩
      have hδ' : LinPr (Γ.atP P.focus hq) (⟨Γ.atP P.focus hq, δ⟩ :: B) δ :=
        LinPr.hyp hLG List.mem_cons_self
      rcases List.mem_append.mp hδ with hδ | hδ
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hδ
        obtain ⟨x, hx, he⟩ := forall₂_left hrs ha
        obtain ⟨hf, h', e⟩ := Emb.goal hφ hx he
        have hΓG : Γ.Inc (Γ.atP P.focus hq) := ⟨Tree.Le.refl _, hf.symm, rfl⟩
        have hn := LinPr.ax hLG (List.mem_cons_of_mem ⟨Γ.atP P.focus hq, a.wk ι⟩ hneg) hΓG
        have eG : Γ.on Γ (Ctx.In.refl Γ) = Γ.atP P.focus hq := Ctx.eq_of_parts rfl rfl hf
        have ea : a.wk ι = φ.wk hΓG := eq_of_heq (((WFF.wk_heq eG.symm ι h' a).trans
          (heq_of_eq e)).trans (WFF.wk_heq eG _ hΓG φ))
        exact LinPr.imp_elim hn (hδ'.cast ea)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hδ
        exact Boxes.unpack hL hΔ hφ hbs hP hl (fun c hc => Tree.mem_kids.mp hc) hq ι hin'
          (fun x hx => List.mem_cons_of_mem _ (hsub x hx)) (List.mem_cons_of_mem _ hneg) a ha hδ'

/-- ⭐⭐**Unpacking a place's boxes**: each opened along the tree's arrow to its child. -/
theorem Boxes.unpack (hL : Γ.tree.Linear) (hΔ : HypsIn Δ Γ) (hφ : φ.Stk) :
    ∀ {P : Ctx} {cs : List ℕ} {bs : List (WFF σ P)}, Boxes Γ Δ [⟨Γ, φ⟩] P cs bs →
    PathOK Γ P → P.tree.at P.focus = Γ.tree.at P.focus → (∀ c ∈ cs, Γ.tree.Has (c :: P.focus)) →
    ∀ (hq : Γ.tree.Has P.focus) (ι : P.Inc (Γ.atP P.focus hq)) {B : List (Hyp σ)},
    HypsIn B Γ → (∀ x ∈ Δ, x ∈ B) → ⟨Γ, φ.neg⟩ ∈ B →
    ∀ a ∈ bs, LinPr (Γ.atP P.focus hq) B (a.wk ι) → LinPr (Γ.atP P.focus hq) B .bot
  | _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, ha, _ => absurd ha List.not_mem_nil
  | P, _, _, .cons (b := c) hb hpc hbs, hP, hl, hcs, hq, ι, B, hin, hsub, hneg, a, ha, h => by
      rcases List.mem_cons.mp ha with rfl | ha
      · have hc : Γ.tree.Has (c :: P.focus) := hcs c List.mem_cons_self
        have har : (Γ.atP P.focus hq).tree.Arrow (Γ.atP P.focus hq).focus (c :: P.focus) :=
          Tree.Arrow.up hq hc
        have hPc := hP.boxCtx hl c hb
        obtain ⟨ℓ, ℓC, e1, e2, hle⟩ := Packs.layer_le hpc
        have ιc := hPc.inc_stage e1 e2 hle
        have k := LinPr.pbox_at ι har ιc h
        exact LinPr.bot_elim (Γ := Γ.atP P.focus hq) (Γ' := Γ.atP (c :: P.focus) ⟨ℓC, e2⟩) rfl _
          (Packs.unpack hL hΔ hφ hpc hPc ⟨ℓC, e2⟩ ιc hin hsub hneg k)
      · exact Boxes.unpack hL hΔ hφ hbs hP hl (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
          hq ι hin hsub hneg a ha h

end

end Unpack

end V14
