import QML.QML_v14_Craig

/-!
# QML v14 — Craig interpolation: the eigenvariable rules

Plan §7.2i.  `∀R` and `∃L` add a root `o` at the principal formula's place `q`, reached from the
reading place `f` by a chain of moves `f → c₁ → … → q`.  The premise's interpolant `χ'` may
mention `o`; the conclusion's is `∃z. χ'[o := z.at c₁ … at q]`, `z` a slot at `f` of the nested
type `@c₁ … @q T` (`Ty.atChain`).

* **The first part** (`Itp.eigenR`): the premise's derivation carried along `o ↦ η o`, which
  fixes every hypothesis there (`WFF.instEta_eta` for the principal formula's instance), then `∃R`
  at the term `atm c₁ (… (atm q (η o)))` (`Term.atmChain`), whose steps lead back to `η o`
  (`Subst.at_atChain`).
* **The second part** (`Itp.eigenL`): `∃L` at a new root `o'` at `f`, and the premise's derivation
  carried along `o ↦ o'.at c₁ … at q` (η-expanded).

Both identities are `WFF.subst_subst`, the abstraction being a renaming (`.ren`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Chains of `@` -/

/-- ⭐**The type of an object at the end of a chain, seen from its start**: `@c₁ … @cₖ T`. -/
def Ty.atChain : List Pos → Ty → Ty
  | [], T => T
  | c :: cs, T => .at (.free c) (Ty.atChain cs T)

/-- ⭐**An address stepped into `@` along a chain.** -/
def Addr.atChain : Addr → List Pos → Addr
  | v, [] => v
  | v, c :: cs => Addr.atChain (.step v (.at c)) cs

/-- The nested type is well formed at the chain's start. -/
theorem Tree.WfTy.atChain {L : Tree} {T : Ty} : ∀ {p : Pos} {ts : List Pos}, L.Path p ts →
    L.WfTy (Tree.Path.last p ts) T → L.WfTy p (Ty.atChain ts T)
  | _, [], _, h => h
  | _, _ :: _, ⟨ha, hp⟩, h => .at ha (Tree.WfTy.atChain hp h)

/-- An address of the nested type, stepped along the chain, has the chain's end's type. -/
theorem Tree.Ref.atChain {L : Tree} {T : Ty} : ∀ {v : Addr} {ts : List Pos},
    L.Ref v (Ty.atChain ts T) → L.Ref (Addr.atChain v ts) T
  | _, [], h => h
  | v, c :: cs, h => Tree.Ref.atChain (v := .step v (.at c)) (ts := cs) h

/-- The stepped address lives at the chain's end. -/
theorem Addr.pos_atChain : ∀ {v : Addr} {p : Pos} (ts : List Pos), v.pos = p →
    (Addr.atChain v ts).pos = (Tree.Path.last p ts)
  | _, _, [], h => h
  | _, _, c :: cs, _ => Addr.pos_atChain (v := .step _ (.at c)) (p := c) cs rfl

/-- The stepped address has the root it starts from. -/
theorem Addr.rt_atChain : ∀ (v : Addr) (ts : List Pos), (Addr.atChain v ts).rt = v.rt
  | _, [] => rfl
  | v, c :: cs => Addr.rt_atChain (.step v (.at c)) cs

/-- ⭐**A term at the end of a chain, as an object of the nested type at its start**: one `atm`
    per move. -/
def Term.atmChain : (V : View) → (ts : List Pos) → (h : V.tree.Path V.focus ts) → {T : Ty} →
    Term σ (V.at (Tree.Path.last V.focus ts) (Tree.Path.has_last V.here h)) T →
    Term σ V (Ty.atChain ts T)
  | _, [], _, _, u => u
  | V, c :: cs, h, _, u => .atm c h.1 (Term.atmChain (V.at c h.1.has.2) cs h.2 u)

/-- ⭐**The steps of a chain of `atm`s lead back to the term at its end.** -/
theorem Subst.at_atChain {κ : Subst σ} : ∀ (V : View) (ts : List Pos)
    (h : V.tree.Path V.focus ts) {T : Ty}
    (u : Term σ (V.at (Tree.Path.last V.focus ts) (Tree.Path.has_last V.here h)) T) (v : Addr),
    κ.at v = (Term.atmChain V ts h u).ent → κ.at (Addr.atChain v ts) = u.ent
  | _, [], _, _, _, _, hv => hv
  | V, c :: cs, h, _, u, v, hv => by
      refine Subst.at_atChain (V.at c h.1.has.2) cs h.2 u (.step v (.at c)) ?_
      change (κ.at v).proj (.at c) = _
      rw [hv]
      rfl

/-! ## Small congruences -/

theorem WFF.subst_heq_tgt {θ : Subst σ} {X Y Y' : Ctx} (e : Y = Y') (h : θ.OnC X Y)
    (h' : θ.OnC X Y') (φ : WFF σ X) : HEq (WFF.subst h φ) (WFF.subst h' φ) := by
  subst e; rfl

/-- A root of a tree is not a slot of its next bound name. -/
theorem Ctx.ne_slot {C : Ctx} {d : ℕ} (hd : d = C.sd) {r : Root} (hr : C.tree.HasRoot r)
    (p : Pos) : r ≠ ⟨p, .bnd d⟩ := fun e =>
  Tree.not_hasRoot_slot (hd ▸ Tree.slotsBelow_nextSlot C.tree) p (e ▸ hr)

/-- ⭐**The fresh root sent to an entry**, into a tree with the old one at the same next branch
    number. -/
theorem Subst.ok_fresh {Γ D : Ctx} {T : Ty} (hT : Γ.toView.WfTy T) (hle : Γ.tree.Le D.tree)
    (hb : D.bd = Γ.bd) (hq : D.tree.Has Γ.focus) {e : SubE σ} (he : e.Fits D.tree Γ.focus T) :
    (Subst.id.set Γ.newRoot e).Ok (Γ.addEntry T hT).tree D.tree :=
  (Subst.OnC.fresh (Δ := D.atF Γ.focus hq) hT hle rfl hb he).view.ok

/-! ## The fresh root sent to its own η-expansion -/

/-- ⭐**The fresh root sent to its η-expansion fixes the η-expanded body.** -/
theorem WFF.instEta_eta {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT)) :
    WFF.subst (Subst.OnC.freshEta Γ T hT) φ.instEta = φ.instEta := by
  have hκ := Subst.OnC.freshEta (σ := σ) Γ T hT
  have hfr : ∀ t : Term σ (Γ.addEntry T hT).toView T, t = Term.freshEta Γ T hT →
      Term.subst hκ.view (Term.freshEta (σ := σ) Γ T hT) = t := by
    rintro t rfl
    conv_lhs => unfold Term.freshEta
    rw [Term.subst_eta T hκ.view _ _ _ (hκ.view.fits (Γ.ty_fresh T hT))
      (Term.wfTy (Term.freshEta (σ := σ) Γ T hT))]
    have hw := Term.wfTy (Term.freshEta (σ := σ) Γ T hT)
    exact (SubE.toTermT_congr (Subst.set_self _ _ _) _ _ ((Term.freshEta Γ T hT).ent_fits
      (.refl _)) hw).trans (SubE.toTermT_ent _ _ hw)
  unfold WFF.instEta
  refine eq_of_heq (WFF.subst_subst φ _ hκ _ rfl (L := (Γ.addEntry T hT).tree)
    (L' := (Γ.addEntry T hT).tree) (fun _ hr => hr) (fun r hr => ?_)
    fun r hr => hκ.view.ok.rootIn (View.good _) hr)
  unfold Subst.inst
  by_cases hs : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · rw [hs, Subst.set_self]
    conv => rhs; rw [← hfr _ rfl]
    exact .tm _ hκ.view (fun _ _ => rfl) (fun r hr => ⟨hr, rfl⟩) fun _ h => h
  · rw [Subst.set_ne hs]
    refine .ren _ ?_
    have hr' : Γ.tree.HasRoot r := (Ctx.hasRoot_bind hr).resolve_left hs
    exact (Subst.set_ne fun e => Γ.not_hasRoot_newRoot (by rw [← e]; exact hr')).symm

/-- Hypotheses on the tree, and the principal formula's instance, are fixed by the fresh root
    sent to its η-expansion. -/
theorem Hyp.Subst.instEta_eta {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T}
    (φ : WFF σ (Γ.bind T hT)) :
    Hyp.Subst (Subst.id.set Γ.newRoot (Term.freshEta (σ := σ) Γ T hT).ent)
      ⟨Γ.addEntry T hT, φ.instEta⟩ ⟨Γ.addEntry T hT, φ.instEta⟩ :=
  .of (Subst.OnC.freshEta Γ T hT) (WFF.instEta_eta φ).symm

/-- The same, at the fresh root (`WFF.instEta_eq_instFresh`). -/
theorem Hyp.Subst.instFresh_eta {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T}
    (φ : WFF σ (Γ.bind T hT)) :
    Hyp.Subst (Subst.id.set Γ.newRoot (Term.freshEta (σ := σ) Γ T hT).ent)
      ⟨Γ.addEntry T hT, φ.instFresh⟩ ⟨Γ.addEntry T hT, φ.instFresh⟩ := by
  rw [← WFF.instEta_eq_instFresh]; exact Hyp.Subst.instEta_eta φ

/-! ## The eigenvariable fold -/

variable {C : Ctx} {f : Pos} {hf : C.tree.Has f}

/-- ⭐**The eigenvariable fold**: from an interpolant at the premise's tree, which has a new root
    `o` at the end `q` of a chain from `f`, one at the sequent's, `∃z. χ'[o := z.at c₁ … at q]`.
    The first part's derivations are carried along `o ↦ η o` and end in `∃R` at
    `atm c₁ (… (η o))`; the second part's are carried along `o ↦ η (o'.at c₁ … at q)` after `∃L`
    at a new root `o'` at `f`. -/
def Itp.eigen {Γ : Ctx} {ts : List Pos} (hp : C.tree.Path f ts)
    (hΓ : Γ = C.atF _ (Tree.Path.has_last hf hp)) {T : Ty} {hT : Γ.toView.WfTy T}
    {hf' : (Γ.addEntry T hT).tree.Has f} (χ' : WFF σ ((Γ.addEntry T hT).atF f hf')) :
    Σ' χ : WFF σ (C.atF f hf), (∀ s, χ.Occ s → χ'.Occ s) ×'
      (∀ {A B : List (Hyp σ)}, HypsIn A (Γ.addEntry T hT) → HypsIn B (Γ.addEntry T hT) →
        Hyps.SubstD (Subst.id.set Γ.newRoot (Term.freshEta (σ := σ) Γ T hT).ent) A A →
        Hyps.SubstD (Subst.id.set Γ.newRoot (Term.freshEta (σ := σ) Γ T hT).ent) B B →
        Der.Raw σ true (Γ.addEntry T hT) A (⟨_, χ'⟩ :: B) →
        Der.Raw σ true (Γ.addEntry T hT) A (⟨C.atF f hf, χ⟩ :: B)) ×'
      (∀ {A B : List (Hyp σ)}, HypsIn A C → HypsIn B C →
        Der.Raw σ true (Γ.addEntry T hT) (⟨_, χ'⟩ :: A) B →
        Der.Raw σ true C (⟨C.atF f hf, χ⟩ :: A) B) := by
  subst hΓ
  have hq := Tree.Path.has_last hf hp
  have hle : C.tree.Le ((C.atF _ hq).addEntry T hT).tree := (C.atF _ hq).le_addEntry T hT
  have hsdC : C.sd = ((C.atF _ hq).addEntry T hT).sd := ((C.atF _ hq).inc_addEntry T hT).sd
  have hTz : (C.atF f hf).toView.WfTy (Ty.atChain ts T) := Tree.WfTy.atChain hp hT
  have hTz' : (((C.atF _ hq).addEntry T hT).atF f hf').toView.WfTy (Ty.atChain ts T) :=
    hTz.mono hle
  have hpos : (Addr.atChain (.root ⟨f, .bnd C.sd⟩) ts).pos = (Tree.Path.last f ts) :=
    Addr.pos_atChain ts rfl
  -- the abstraction: the new root to the slot's chain address
  set θ₁ : V14.Subst σ := Subst.id.set (C.atF _ hq).newRoot
    (.ren (Addr.atChain (.root ⟨f, .bnd C.sd⟩) ts)) with eθ₁
  have hB : C.tree.Le ((C.atF f hf).bind (Ty.atChain ts T) hTz).tree :=
    Ctx.le_bind (C.atF f hf) _ hTz
  have ok₁ : θ₁.Ok ((C.atF _ hq).addEntry T hT).tree
      ((C.atF f hf).bind (Ty.atChain ts T) hTz).tree :=
    Subst.ok_fresh hT hB rfl (hB.sk.has _ hq)
      ⟨hpos, Tree.Ref.atChain (Tree.entry_bind_self hf _ _)⟩
  have hθ₁ : θ₁.OnC (((C.atF _ hq).addEntry T hT).atF f hf')
      ((C.atF f hf).bind (Ty.atChain ts T) hTz) := ⟨⟨rfl, rfl, ok₁⟩⟩
  refine ⟨WFF.ex (Ty.atChain ts T) hTz (WFF.subst hθ₁ χ'),
    fun s ho => (WFF.occ_subst s hθ₁ χ').mp ho, ?_, ?_⟩
  · -- the first part: along `o ↦ η o`, then `∃R`
    intro A B hA hB rA rB d
    have hB' : ((C.atF _ hq).addEntry T hT).tree.Le
        ((((C.atF _ hq).addEntry T hT).atF f hf').bind (Ty.atChain ts T) hTz').tree :=
      Ctx.le_bind (((C.atF _ hq).addEntry T hT).atF f hf') _ hTz'
    have ok₁₀ : θ₁.Ok ((C.atF _ hq).addEntry T hT).tree
        ((((C.atF _ hq).addEntry T hT).atF f hf').bind (Ty.atChain ts T) hTz').tree :=
      Subst.ok_fresh hT (hle.trans hB') rfl (hB'.sk.has _ (hle.sk.has _ hq))
        ⟨hpos, Tree.Ref.atChain (by
          change Tree.entry _ _ = _
          rw [hsdC]
          exact Tree.entry_bind_self hf' _ _)⟩
    have hθ₁₀ : θ₁.OnC (((C.atF _ hq).addEntry T hT).atF f hf')
        ((((C.atF _ hq).addEntry T hT).atF f hf').bind (Ty.atChain ts T) hTz') :=
      ⟨⟨rfl, rfl, ok₁₀⟩⟩
    have hp' : ((C.atF _ hq).addEntry T hT).tree.Path f ts := hp.mono hle.sk
    let t₀ : Term σ (((C.atF _ hq).addEntry T hT).atF f hf').toView (Ty.atChain ts T) :=
      Term.atmChain _ ts hp' (Term.freshEta (C.atF _ hq) T hT)
    have hκ₁ : (Subst.inst (((C.atF _ hq).addEntry T hT).atF f hf') t₀.ent).OnC
        ((((C.atF _ hq).addEntry T hT).atF f hf').bind (Ty.atChain ts T) hTz')
        (((C.atF _ hq).addEntry T hT).atF f hf') :=
      Subst.OnC.inst (Tree.Le.refl _) rfl rfl (t₀.ent_fits (.refl _))
    have hθs : (Subst.id.set (C.atF _ hq).newRoot
        (Term.freshEta (σ := σ) (C.atF _ hq) T hT).ent).OnC
        (((C.atF _ hq).addEntry T hT).atF f hf') (((C.atF _ hq).addEntry T hT).atF f hf') :=
      ⟨⟨rfl, rfl, (Subst.OnC.freshEta (C.atF _ hq) T hT).view.ok⟩⟩
    have E1 : WFF.subst hθs χ' = (WFF.subst hθ₁₀ χ').inst t₀ := by
      unfold WFF.inst WFF.instE
      refine (eq_of_heq (WFF.subst_subst χ' hθ₁₀ hκ₁ hθs rfl
        (L := ((((C.atF _ hq).addEntry T hT).atF f hf').bind (Ty.atChain ts T) hTz').tree)
        (L' := ((C.atF _ hq).addEntry T hT).tree) (fun _ hr => hr) (fun r hr => ?_)
        fun r hr => hκ₁.view.ok.rootIn (View.good _) hr)).symm
      by_cases hs : r = (C.atF _ hq).newRoot
      · rw [hs, eθ₁, Subst.set_self, Subst.set_self]
        refine .ren _ (Subst.at_atChain (κ := Subst.inst _ t₀.ent)
          (((C.atF _ hq).addEntry T hT).atF f hf').toView ts hp'
          (Term.freshEta (C.atF _ hq) T hT) (.root ⟨f, .bnd C.sd⟩) ?_).symm
        change Subst.root (Subst.id.set _ t₀.ent) ⟨f, .bnd C.sd⟩ = t₀.ent
        rw [hsdC]
        exact Subst.set_self _ _ _
      · rw [eθ₁, Subst.set_ne hs, Subst.set_ne hs]
        exact .ren _ (Subst.set_ne (Ctx.ne_slot (C := (C.atF _ hq).addEntry T hT) rfl hr f)).symm
    -- the conclusion's interpolant, read on the premise's tree
    have hRC : (C.atF f hf).In ((C.atF _ hq).addEntry T hT) :=
      (Ctx.atF_in C f hf).trans (Ctx.in_addEntry (Γ := C.atF _ hq) (C := C) rfl T hT)
    have hR'C : (((C.atF _ hq).addEntry T hT).atF f hf').In ((C.atF _ hq).addEntry T hT) :=
      Ctx.atF_in _ f hf'
    have N := (Ctx.inc_on hRC).moves
    have hX := N.wfTy hTz
    have eX : (((C.atF f hf).on _ hRC).bind ((Ty.atChain ts T).move (fun p => p)
        (fun r => r.name)) hX) =
        ((((C.atF _ hq).addEntry T hT).atF f hf').bind (Ty.atChain ts T) hTz') :=
      Ctx.bind_congr (Ty.move_id _) _ _
    have hθ₁₁ : θ₁.OnC (((C.atF _ hq).addEntry T hT).atF f hf')
        (((C.atF f hf).on _ hRC).bind ((Ty.atChain ts T).move (fun p => p)
          (fun r => r.name)) hX) := eX ▸ hθ₁₀
    have k₁ := WFF.move_subst hθ₁ hθ₁₁ (Ctx.Inc.refl _).moves (N.bind _ hTz hX) rfl
      (fun _ _ => rfl) (fun r hr => SubE.Moved.refl (fun _ _ => rfl)
        (ok₁.rootIn ((C.atF f hf).bind (Ty.atChain ts T) hTz).good hr)) χ'
    have k₂ : χ'.move (Ctx.Inc.refl _).moves = χ' :=
      eq_of_heq (WFF.move_fix _ rfl (fun _ _ => rfl) χ')
    rw [k₂] at k₁
    have desc : Hyp.on ⟨C.atF f hf, WFF.ex _ hTz (WFF.subst hθ₁ χ')⟩ _ hRC =
        ⟨((C.atF _ hq).addEntry T hT).atF f hf', WFF.ex _ hTz' (WFF.subst hθ₁₀ χ')⟩ :=
      Sigma.ext rfl (heq_of_eq (WFF.ex_congr (Ty.move_id _) _ _
        (k₁.trans (WFF.subst_heq_tgt eX hθ₁₁ hθ₁₀ χ'))))
    have hS : Hyp.Same ((C.atF _ hq).addEntry T hT)
        ⟨((C.atF _ hq).addEntry T hT).atF f hf', WFF.ex _ hTz' (WFF.subst hθ₁₀ χ')⟩
        ⟨C.atF f hf, WFF.ex _ hTz (WFF.subst hθ₁ χ')⟩ :=
      ⟨hR'C, hRC, (Hyp.reads_here hR'C rfl rfl _).eq.trans desc.symm⟩
    have d₀ := Der.Raw.substD (C' := (C.atF _ hq).addEntry T hT) d
      (Subst.OnC.freshEta (C.atF _ hq) T hT).view.ok rfl rfl
      (Θ' := ⟨_, (WFF.subst hθ₁₀ χ').inst t₀⟩ ::
        ⟨_, WFF.ex _ hTz' (WFF.subst hθ₁₀ χ')⟩ :: B)
      hA (hB.cons hR'C) hA ((hB.cons hR'C).cons hR'C) rA
      (Hyps.ImgD.cons (.of hθs E1.symm) (rB.sub (List.subset_cons_self _ _)))
    exact Der.Raw.relabelRD hS (.exR List.mem_cons_self (Hyp.reads_here hR'C rfl rfl _) t₀ d₀) hA hB
  · -- the second part: `∃L` at a new root `o'`, then along `o ↦ η (o'.at c₁ … at q)`
    intro A B hA hB d
    have hκ₂ : (Subst.inst (C.atF f hf) (Term.freshEta (σ := σ) (C.atF f hf) _ hTz).ent).OnC
        ((C.atF f hf).bind (Ty.atChain ts T) hTz) ((C.atF f hf).addEntry (Ty.atChain ts T) hTz) :=
      Subst.OnC.inst ((C.atF f hf).le_addEntry _ hTz) rfl rfl
        ((Term.freshEta (σ := σ) (C.atF f hf) _ hTz).ent_fits (.refl _))
    have hRef : ((C.atF f hf).bind (Ty.atChain ts T) hTz).tree.Ref
        (Addr.atChain (.root ⟨f, .bnd C.sd⟩) ts) T :=
      Tree.Ref.atChain (Tree.entry_bind_self hf _ _)
    have he₂ := hκ₂.view.ok.fits ((C.atF f hf).bind _ hTz).good
      ((C.atF f hf).addEntry _ hTz).good hRef
    rw [hpos] at he₂
    have hle₂ : C.tree.Le ((C.atF f hf).addEntry (Ty.atChain ts T) hTz).tree :=
      (C.atF f hf).le_addEntry _ hTz
    set θ₂ : V14.Subst σ := Subst.id.set (C.atF _ hq).newRoot
      ((Subst.inst (C.atF f hf) (Term.freshEta (σ := σ) (C.atF f hf) _ hTz).ent).at
        (Addr.atChain (.root ⟨f, .bnd C.sd⟩) ts)) with eθ₂
    have ok₂ : θ₂.Ok ((C.atF _ hq).addEntry T hT).tree
        ((C.atF f hf).addEntry (Ty.atChain ts T) hTz).tree :=
      Subst.ok_fresh hT hle₂ rfl (hle₂.sk.has _ hq) he₂
    have hθ₂ : θ₂.OnC (((C.atF _ hq).addEntry T hT).atF f hf')
        ((C.atF f hf).addEntry (Ty.atChain ts T) hTz) := ⟨⟨rfl, rfl, ok₂⟩⟩
    have E3 : WFF.subst hθ₂ χ' = (WFF.subst hθ₁ χ').instFresh := by
      rw [← WFF.instEta_eq_instFresh]
      unfold WFF.instEta
      refine (eq_of_heq (WFF.subst_subst χ' hθ₁ hκ₂ hθ₂ rfl
        (L := ((C.atF f hf).bind (Ty.atChain ts T) hTz).tree)
        (L' := ((C.atF f hf).addEntry (Ty.atChain ts T) hTz).tree) (fun _ hr => hr)
        (fun r hr => ?_) fun r hr => hκ₂.view.ok.rootIn (View.good _) hr)).symm
      by_cases hs : r = (C.atF _ hq).newRoot
      · rw [hs, eθ₁, eθ₂, Subst.set_self, Subst.set_self]
        exact .ren _ rfl
      · rw [eθ₁, eθ₂, Subst.set_ne hs, Subst.set_ne hs]
        exact .ren _ (Subst.set_ne (Ctx.ne_slot (C := (C.atF _ hq).addEntry T hT) hsdC hr f)).symm
    have hR := Ctx.atF_in C f hf
    have hCN : C.In ((C.atF f hf).addEntry (Ty.atChain ts T) hTz) :=
      Ctx.in_addEntry (Γ := C.atF f hf) (C := C) rfl _ hTz
    have hRN : (C.atF f hf).In ((C.atF f hf).addEntry (Ty.atChain ts T) hTz) :=
      ((C.atF f hf).inc_addEntry _ hTz).in
    have hCC : C.In ((C.atF _ hq).addEntry T hT) :=
      Ctx.in_addEntry (Γ := C.atF _ hq) (C := C) rfl T hT
    have d' := Der.Raw.substD (C' := (C.atF f hf).addEntry (Ty.atChain ts T) hTz) d ok₂ rfl
      (hsdC.symm.trans ((C.atF f hf).inc_addEntry _ hTz).sd)
      (Δ' := ⟨_, (WFF.subst hθ₁ χ').instFresh⟩ ::
        ⟨C.atF f hf, WFF.ex _ hTz (WFF.subst hθ₁ χ')⟩ :: A) (Θ' := B)
      ((hA.mono hCC).cons (Ctx.atF_in _ f hf')) (hB.mono hCC)
      (((hA.mono hCN).cons hRN).cons (Ctx.In.refl _)) (hB.mono hCN)
      (Hyps.ImgD.cons (.of hθ₂ E3.symm)
        ((Hyps.SubstD.fresh (Γ := C.atF _ hq) (hA.base rfl)).sub (List.subset_cons_self _ _)))
      (Hyps.SubstD.fresh (Γ := C.atF _ hq) (hB.base rfl))
    exact .exL List.mem_cons_self (Hyp.reads_here hR rfl rfl _) d'

/-! ## `∀R` and `∃L` -/

/-- ⭐**`∀R`**: the interpolant `∃z. χ'[o := z.at c₁ … at q]` when the principal formula is in the
    first part, its negation (by the swap) when in the second. -/
def CraigStmt.allR {Δ Θ : List (Hyp σ)} {Γ : Ctx} {x : Hyp σ} {T : Ty}
    {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (h : x ∈ Θ)
    (r : Hyp.Reads C x ⟨Γ, .all T hT φ⟩) (hg : C.tree.ReachD f x.1.focus)
    {hf' : (Γ.addEntry T hT).tree.Has f}
    (ih : CraigStmt (Γ.addEntry T hT) f hf' Δ (⟨_, φ.instFresh⟩ :: Θ)) : CraigStmt C f hf Δ Θ := by
  obtain ⟨ts, hp, e⟩ := hg
  have hΓ : Γ = C.atF _ (Tree.Path.has_last hf hp) :=
    Ctx.ext_of r.tree r.bd (r.focus.trans e.symm)
  have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
  have hP : (⟨_, φ.instFresh⟩ : Hyp σ).1.In (Γ.addEntry T hT) := Ctx.In.refl _
  have key : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), x ∈ Θ₁ → Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ →
      HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C → Σ χ, Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ := by
    intro Δ₁ Θ₁ Δ₂ Θ₂ hx sΔ sΘ h₁ h₂
    obtain ⟨χ', I⟩ := ih Δ₁ (⟨_, φ.instFresh⟩ :: Θ₁) Δ₂ Θ₂ sΔ
      (fun y hy => by
        simp only [List.mem_cons, List.mem_append] at hy ⊢
        rcases hy with hy | hy
        · exact Or.inl (Or.inl hy)
        · rcases List.mem_append.mp (sΘ hy) with hy | hy
          · exact Or.inl (Or.inr hy)
          · exact Or.inr hy)
      (HypsIn.append (h₁.app_left.mono hC) ((h₁.app_right.mono hC).cons hP)) (h₂.mono hC)
    obtain ⟨χ, ho, P₁, P₂⟩ := Itp.eigen (hf := hf) hp hΓ χ'
    refine ⟨χ, ?_, ?_, fun s hs => ?_⟩
    · have d := I.right
      have d₁ := P₁ (A := Δ₁) (B := ⟨_, φ.instFresh⟩ :: Θ₁) (h₁.app_left.mono hC)
        ((h₁.app_right.mono hC).cons hP) (Hyps.SubstD.fresh (h₁.app_left.base r.tree))
        (Hyps.ImgD.cons (Hyp.Subst.instFresh_eta φ) (Hyps.SubstD.fresh (h₁.app_right.base r.tree)))
        d
      have hR := (Ctx.atF_in C f hf).trans hC
      have d₂ := Der.Raw.wknD
        (Θ' := ⟨_, φ.instFresh⟩ :: ⟨C.atF f hf, χ⟩ :: Θ₁) d₁ (List.Subset.refl _)
        (fun y hy => by
          simp only [List.mem_cons] at hy ⊢
          rcases hy with rfl | rfl | hy
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hy))
        (h₁.app_left.mono hC) (((h₁.app_right.mono hC).cons hR).cons hP)
      exact .allR (List.mem_cons_of_mem _ hx) r d₂
    · have d := I.left
      exact P₂ h₂.app_left h₂.app_right d
    · obtain ⟨o₁, o₂⟩ := I.occ s (ho s hs)
      refine ⟨?_, o₂⟩
      obtain ⟨y, hy, hyo⟩ := o₁
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with hy | rfl | hy
      · exact occL hy hyo
      · exact occR hx ((r.occ s).mp ((WFF.occ_instFresh s φ).mp hyo))
      · exact occR hy hyo
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases memApp (sΘ h) with hx | hx
  · exact key _ _ _ _ hx sΔ sΘ h₁ h₂
  · obtain ⟨χ, I⟩ := key _ _ _ _ hx (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₁ h₂⟩

/-- ⭐**`∃L`**: the interpolant `∃z. χ'[o := z.at c₁ … at q]` when the principal formula is in the
    first part, its negation (by the swap) when in the second. -/
def CraigStmt.exL {Δ Θ : List (Hyp σ)} {Γ : Ctx} {x : Hyp σ} {T : Ty}
    {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)} (h : x ∈ Δ)
    (r : Hyp.Reads C x ⟨Γ, .ex T hT φ⟩) (hg : C.tree.ReachD f x.1.focus)
    {hf' : (Γ.addEntry T hT).tree.Has f}
    (ih : CraigStmt (Γ.addEntry T hT) f hf' (⟨_, φ.instFresh⟩ :: Δ) Θ) : CraigStmt C f hf Δ Θ := by
  obtain ⟨ts, hp, e⟩ := hg
  have hΓ : Γ = C.atF _ (Tree.Path.has_last hf hp) :=
    Ctx.ext_of r.tree r.bd (r.focus.trans e.symm)
  have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
  have hP : (⟨_, φ.instFresh⟩ : Hyp σ).1.In (Γ.addEntry T hT) := Ctx.In.refl _
  have key : ∀ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ), x ∈ Δ₁ → Δ ⊆ Δ₁ ++ Δ₂ → Θ ⊆ Θ₁ ++ Θ₂ →
      HypsIn (Δ₁ ++ Θ₁) C → HypsIn (Δ₂ ++ Θ₂) C → Σ χ, Itp C f hf Δ₁ Θ₁ Δ₂ Θ₂ χ := by
    intro Δ₁ Θ₁ Δ₂ Θ₂ hx sΔ sΘ h₁ h₂
    obtain ⟨χ', I⟩ := ih (⟨_, φ.instFresh⟩ :: Δ₁) Θ₁ Δ₂ Θ₂
      (fun y hy => by
        simp only [List.mem_cons, List.mem_append] at hy ⊢
        rcases hy with hy | hy
        · exact Or.inl (Or.inl hy)
        · rcases List.mem_append.mp (sΔ hy) with hy | hy
          · exact Or.inl (Or.inr hy)
          · exact Or.inr hy)
      sΘ (HypsIn.append ((h₁.app_left.mono hC).cons hP) (h₁.app_right.mono hC)) (h₂.mono hC)
    obtain ⟨χ, ho, P₁, P₂⟩ := Itp.eigen (hf := hf) hp hΓ χ'
    refine ⟨χ, ?_, ?_, fun s hs => ?_⟩
    · have d := I.right
      have d₁ := P₁ (A := ⟨_, φ.instFresh⟩ :: Δ₁) (B := Θ₁)
        ((h₁.app_left.mono hC).cons hP) (h₁.app_right.mono hC)
        (Hyps.ImgD.cons (Hyp.Subst.instFresh_eta φ) (Hyps.SubstD.fresh (h₁.app_left.base r.tree)))
        (Hyps.SubstD.fresh (h₁.app_right.base r.tree)) d
      exact .exL hx r d₁
    · have d := I.left
      exact P₂ h₂.app_left h₂.app_right d
    · obtain ⟨o₁, o₂⟩ := I.occ s (ho s hs)
      refine ⟨?_, o₂⟩
      obtain ⟨y, hy, hyo⟩ := o₁
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with (rfl | hy) | hy
      · exact occL hx ((r.occ s).mp ((WFF.occ_instFresh s φ).mp hyo))
      · exact occL hy hyo
      · exact occR hy hyo
  intro Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  rcases memApp (sΔ h) with hx | hx
  · exact key _ _ _ _ hx sΔ sΘ h₁ h₂
  · obtain ⟨χ, I⟩ := key _ _ _ _ hx (sub_comm sΔ) (sub_comm sΘ) h₂ h₁
    exact ⟨_, I.swap h₁ h₂⟩

end V14
