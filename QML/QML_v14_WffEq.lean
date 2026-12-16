import QML.QML_v14_Leibniz
import QML.QML_v14_SubstComp
import QML.QML_v14_MoveSubst
import QML.QML_v14_SubstLaws
import QML.QML_v14_MoveComp
import QML.QML_v14_EqHLaws

/-!
# QML v14 — equations between formulas, and tactics for them

Derivations meet equations between one formula taken through different substitutions and moves
(a hypothesis weakened, then instantiated; a binder's body read at a value).  Each is settled by
bringing both sides to one substitution of the formula and comparing the substitutions root by
root.  This file gives the lemmas in that form and tactics for their side conditions:

* `Subst.OnC.restrict`: a substitution fits on a smaller context;
* `WFF.subst_moveFix`: substituting after a move that fixes every place and name is substituting;
* `WFF.subst_subst'`: `WFF.subst_subst` with its target condition discharged;
* `ne_slot`: a root of a tree is not a slot of its next bound name;
* `comp_side`: the root-by-root condition of `WFF.subst_subst'` for instantiations;
* `wff_eq`: an equation `κ(θ(φ)) = θ'(φ moved)` by the two lemmas and `comp_side`.
-/

namespace V14

variable [ModalSys] {σ : Signature}

/-- ⭐**A substitution fits on a smaller context** with the same focus and branch count. -/
theorem Subst.OnC.restrict {θ : Subst σ} {Γ Γ' Δ : Ctx} (h : θ.OnC Γ' Δ)
    (hle : Γ.tree.Le Γ'.tree) (hf : Γ'.focus = Γ.focus) (hb : Γ'.bd = Γ.bd) : θ.OnC Γ Δ :=
  ⟨⟨h.view.focus.trans hf, h.view.bd.trans hb,
    ⟨hle.sk.trans h.view.ok.sk, fun r T hr => h.view.ok.decl r T (hle.entry hr), fun y hy => by
      obtain ⟨X, hX⟩ := Γ.good.wit hy
      obtain ⟨X', hX', hf'⟩ := h.view.ok.opened y (hle.opened hy)
      exact ⟨X, hX, (Tree.Wit.unique hX' (hle.wit hX)) ▸ hf'⟩⟩⟩⟩

/-- ⭐**Substituting after a move that fixes every place and name is substituting.** -/
theorem WFF.subst_moveFix {θ : Subst σ} {Γ Γ' Δ : Ctx} {ρ : Pos → Pos}
    (M : Γ.Moves ρ Γ' (fun r => r.name)) (fix : ∀ p, Γ.tree.Has p → ρ p = p)
    (h' : θ.OnC Γ' Δ) (hle : Γ.tree.Le Γ'.tree) (hf : Γ'.focus = Γ.focus) (hb : Γ'.bd = Γ.bd)
    (φ : WFF σ Γ) : HEq (WFF.subst h' (φ.move M)) (WFF.subst (h'.restrict hle hf hb) φ) := by
  have h := h'.restrict hle hf hb
  have k := WFF.move_subst h h' M (Ctx.Inc.refl Δ).moves rfl (fun p hp => fix p hp)
    (fun r hr => by
      have er : (⟨ρ r.pos, r.name⟩ : Root) = r := by rw [fix _ hr.has]
      rw [er]
      exact SubE.Moved.refl (fun _ _ => rfl) (h.view.ok.rootIn Δ.good hr)) φ
  exact k.symm.trans (WFF.move_fix _ rfl (fun _ _ => rfl) _)

/-- ⭐**Substituting twice is substituting once**, `κ` after `θ` root by root
    (`WFF.subst_subst` with the entries' roots in `θ`'s target). -/
theorem WFF.subst_subst' {Γ Δ Ω : Ctx} {κ θ θ' : Subst σ} (φ : WFF σ Γ) (hθ : θ.OnC Γ Δ)
    (hκ : κ.OnC Δ Ω) (hθ' : θ'.OnC Γ Ω) (hc : κ.CompTOn θ θ' Δ.tree Ω.tree Γ.tree) :
    HEq (WFF.subst hκ (WFF.subst hθ φ)) (WFF.subst hθ' φ) :=
  WFF.subst_subst φ hθ hκ hθ' rfl (fun _ hr => hr) hc fun _ hr => hκ.view.ok.rootIn Ω.good hr

/-- An instantiation at its slot. -/
theorem Subst.inst_slot (Γ : Ctx) (e : SubE σ) :
    (Subst.inst Γ e).root ⟨Γ.focus, .bnd Γ.sd⟩ = e :=
  Subst.set_self _ _ _

/-- An instantiation away from its slot. -/
theorem Subst.inst_ne (Γ : Ctx) (e : SubE σ) {r : Root} (h : r ≠ ⟨Γ.focus, .bnd Γ.sd⟩) :
    (Subst.inst Γ e).root r = .ren (.root r) :=
  Subst.set_ne h

/-- An instantiation at an address away from its slot. -/
theorem Subst.inst_at_ne (Γ : Ctx) (e : SubE σ) {v : Addr} (h : v.rt ≠ ⟨Γ.focus, .bnd Γ.sd⟩) :
    (Subst.inst Γ e).at v = .ren v :=
  (Subst.at_set h).trans (Subst.at_id v)

/-! ## Next bound names and foci of built contexts -/

theorem Ctx.sd_nu (Γ : Ctx) (m : Pos) (hm : Γ.tree.Has m) : (Γ.nu m hm).sd = Γ.sd := rfl
theorem Ctx.sd_goto (Γ : Ctx) (t : Pos) (ha : Γ.tree.Arrow Γ.focus t) :
    (Γ.goto t ha).sd = Γ.sd := rfl
theorem Ctx.sd_addEntry (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) :
    (Γ.addEntry T hT).sd = Γ.sd := (Γ.inc_addEntry T hT).sd.symm
theorem Ctx.sd_openW (Γ : Ctx) (y : Addr) (hy : ∃ X, Γ.tree.Wit y X) :
    (Γ.openW y hy).sd = Γ.sd := (Γ.inc_openW y hy).sd.symm
theorem Ctx.sd_on (Δ Γ : Ctx) (h : Δ.In Γ) : (Δ.on Γ h).sd = Γ.sd := rfl

theorem Ctx.focus_nu (Γ : Ctx) (m : Pos) (hm : Γ.tree.Has m) : (Γ.nu m hm).focus = Γ.focus :=
  rfl
theorem Ctx.focus_goto (Γ : Ctx) (t : Pos) (ha : Γ.tree.Arrow Γ.focus t) :
    (Γ.goto t ha).focus = t := rfl
theorem Ctx.focus_addEntry (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) :
    (Γ.addEntry T hT).focus = Γ.focus := rfl
theorem Ctx.focus_bind (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) :
    (Γ.bind T hT).focus = Γ.focus := rfl
theorem Ctx.focus_openW (Γ : Ctx) (y : Addr) (hy : ∃ X, Γ.tree.Wit y X) :
    (Γ.openW y hy).focus = Γ.focus := rfl
theorem Ctx.focus_on (Δ Γ : Ctx) (h : Δ.In Γ) : (Δ.on Γ h).focus = Δ.focus := rfl


/-! ## Binders on included trees -/

/-- ⭐**A binder on an included tree**, at the same place and slot, of an equal type. -/
theorem Ctx.bind_le {Γ Γ' : Ctx} {T T' : Ty} (hT : Γ.toView.WfTy T) (hT' : Γ'.toView.WfTy T')
    (hle : Γ.tree.Le Γ'.tree) (hf : Γ'.focus = Γ.focus) (hs : Γ'.sd = Γ.sd) (e : T' = T) :
    (Γ.bind T hT).tree.Le (Γ'.bind T' hT').tree := by
  subst e
  change (Γ.tree.modify (Layer.bindF Γ.sd T') Γ.focus).Le
    (Γ'.tree.modify (Layer.bindF Γ'.sd T') Γ'.focus)
  rw [hf, hs]
  exact hle.modify (fun _ _ h => h.bindF _ _) _

omit [ModalSys] in
/-- ⭐**A new branch, into a larger tree that already has it, unfrozen.** -/
theorem Tree.Le.add_into {L L' : Tree} (h : L.Le L') {p : Pos} (hp : L'.Free p) (f : Bool) :
    (L.add p f).Le L' := fun q ℓ hq => by
  rw [Tree.at_add] at hq
  split_ifs at hq with e
  · cases hq
    subst e
    obtain ⟨ℓ', h', hf⟩ := hp
    exact ⟨ℓ', h', Layer.new_le f fun _ => hf⟩
  · exact h q ℓ hq

/-- A type well formed at a context is well formed at a larger one. -/
theorem Ctx.Inc.wfTy {Γ Δ : Ctx} (inc : Γ.Inc Δ) {T : Ty} (hT : Γ.toView.WfTy T) :
    Δ.toView.WfTy T := by
  change Δ.tree.WfTy Δ.focus T
  rw [inc.focus]
  exact hT.mono inc.tree

/-- A type moved along the identity updated to itself. -/
theorem Ty.move_upd_self (T : Ty) (a : Pos) :
    T.move (upd (fun p => p) a a) (fun r => r.name) = T := by
  rw [upd_id_self, Ty.move_id]


theorem Ctx.tree_goto (Γ : Ctx) (t : Pos) (ha : Γ.tree.Arrow Γ.focus t) :
    (Γ.goto t ha).tree = Γ.tree := rfl
theorem Ctx.tree_on (Δ Γ : Ctx) (h : Δ.In Γ) : (Δ.on Γ h).tree = Γ.tree := rfl

theorem Ctx.bd_goto (Γ : Ctx) (t : Pos) (ha : Γ.tree.Arrow Γ.focus t) :
    (Γ.goto t ha).bd = Γ.bd := rfl
theorem Ctx.bd_addEntry (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) :
    (Γ.addEntry T hT).bd = Γ.bd := rfl
theorem Ctx.bd_bind (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) : (Γ.bind T hT).bd = Γ.bd := rfl
theorem Ctx.bd_openW (Γ : Ctx) (y : Addr) (hy : ∃ X, Γ.tree.Wit y X) :
    (Γ.openW y hy).bd = Γ.bd := rfl
theorem Ctx.bd_on (Δ Γ : Ctx) (h : Δ.In Γ) : (Δ.on Γ h).bd = Γ.bd := rfl

/-! ## Instantiations, root by root -/

/-- A root of a tree is not a slot of its next bound name. -/
theorem Ctx.ne_slotOf {C : Ctx} {d : ℕ} (hd : d = C.sd) {r : Root} (hr : C.tree.HasRoot r)
    (p : Pos) : r ≠ ⟨p, .bnd d⟩ := fun e =>
  Tree.not_hasRoot_slot (hd ▸ Tree.slotsBelow_nextSlot C.tree) p (e ▸ hr)

theorem Subst.inst_root_slot {Γ : Ctx} {e : SubE σ} {r : Root} (h : r = ⟨Γ.focus, .bnd Γ.sd⟩) :
    (Subst.inst Γ e).root r = e := h ▸ Subst.set_self _ _ _

theorem Subst.inst_root_ne {Γ : Ctx} {e : SubE σ} {r : Root} (h : r ≠ ⟨Γ.focus, .bnd Γ.sd⟩) :
    (Subst.inst Γ e).root r = .ren (.root r) := Subst.set_ne h

theorem Subst.at_root' (θ : Subst σ) (r : Root) : θ.at (.root r) = θ.root r := rfl

theorem Subst.at_step' (θ : Subst σ) (v : Addr) (s : Step) :
    θ.at (.step v s) = (θ.at v).proj s := rfl

/-- The names and places of built contexts, in terms of the context they are built from. -/
syntax "ctx_simp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| ctx_simp $[$loc]?) => `(tactic| simp only [Ctx.sd_nu, Ctx.sd_goto, Ctx.sd_addEntry,
      Ctx.sd_openW, Ctx.sd_on, Ctx.sd_bind, Ctx.focus_nu, Ctx.focus_goto, Ctx.focus_addEntry,
      Ctx.focus_bind, Ctx.focus_openW, Ctx.focus_on, Ctx.bd_goto, Ctx.bd_addEntry, Ctx.bd_bind,
      Ctx.bd_openW, Ctx.bd_on] $[$loc]?)

/-- ⭐**Two slots, or a root and a slot, are equal**: the next bound names and places of built
    contexts compared. -/
macro "slot_eq" : tactic => `(tactic| first | rfl | (ctx_simp; done) | (ctx_simp; rfl))

/-- ⭐**An entry and its composite** (`SubE.CompT`) for renaming entries: `κ` at the address is
    computed root by root. -/
macro "comp_ent" : tactic => `(tactic| first
  | exact .hide
  | (refine .ren _ ?_
     simp only [Subst.at_step', Subst.at_root']
     first
       | rfl
       | (rw [Subst.inst_root_slot]
          all_goals first | rfl | slot_eq)
       | (rw [Subst.inst_root_ne]
          all_goals first | rfl | ((try ctx_simp); assumption))))

/-- ⭐**The root-by-root condition of `WFF.subst_subst'`** (`Subst.CompTOn`) for instantiations
    with renaming entries: the slot goes to its entry, every other root stays. -/
macro "comp_side" : tactic => `(tactic| (
  intro r hr
  rcases Ctx.hasRoot_bind hr with hs | hr'
  · subst hs
    rw [Subst.inst_root_slot, Subst.inst_root_slot]
    all_goals first | rfl | slot_eq | comp_ent
  · have hn := fun p => Ctx.ne_slotOf rfl hr' p
    try ctx_simp at hn
    rw [Subst.inst_root_ne, Subst.inst_root_ne]
    all_goals first
      | ((try ctx_simp); exact hn _)
      | (refine .ren _ ?_
         rw [Subst.at_root', Subst.inst_root_ne]
         (try ctx_simp); exact hn _)))


/-- ⭐**Substituting after a move that fixes every place and name, after substituting**:
    `κ(θ(φ) moved)` is `θ'(φ)` when `κ` after `θ` is `θ'` root by root. -/
theorem WFF.subst_move_subst {Γ Δ Δ' Ω : Ctx} {κ θ θ' : Subst σ} {ρ : Pos → Pos} (φ : WFF σ Γ)
    (hθ : θ.OnC Γ Δ) (M : Δ.Moves ρ Δ' (fun r => r.name)) (fix : ∀ p, Δ.tree.Has p → ρ p = p)
    (hle : Δ.tree.Le Δ'.tree) (hf : Δ'.focus = Δ.focus) (hb : Δ'.bd = Δ.bd) (hκ : κ.OnC Δ' Ω)
    (hθ' : θ'.OnC Γ Ω) (hc : κ.CompTOn θ θ' Δ'.tree Ω.tree Γ.tree) :
    HEq (WFF.subst hκ ((WFF.subst hθ φ).move M)) (WFF.subst hθ' φ) :=
  (heq_of_eq (congrArg (WFF.subst hκ) (eq_of_heq (WFF.move_subst_id M hθ (hθ.mono hle hf hb)
    rfl rfl fix φ)))).trans (WFF.subst_subst' φ _ hκ hθ' hc)

/-- ⭐**One tree within another**, for trees built by the same steps from included ones. -/
syntax "tree_le" : tactic
macro_rules
  | `(tactic| tree_le) => `(tactic| first
    | exact Tree.Le.refl _
    | assumption
    | exact Ctx.In.tree ‹_›
    | exact Ctx.Inc.tree ‹_›
    | (simp only [Ctx.tree_goto, Ctx.tree_on]
       tree_le)
    | exact Ctx.le_addEntry _ _ _
    | exact Tree.le_openW _ _
    | exact (Ctx.inc_nu _ _ _).tree
    | (refine Tree.Le.trans ?_ (Ctx.le_addEntry _ _ _)
       tree_le)
    | (refine Tree.Le.trans ?_ (Ctx.inc_nu _ _ _).tree
       tree_le)
    | (refine Ctx.bind_le _ _ ?_ ?_ ?_ ?_
       all_goals first
         | tree_le
         | rfl
         | (ctx_simp; done)
         | exact Ty.move_upd_self _ _
         | exact Ty.move_id _)
    | (refine Tree.Le.add ?_ _ fun h => h
       tree_le)
    | (refine Tree.Le.modify ?_ (fun _ _ h => h.bindF _ _) _
       tree_le))

/-- ⭐**Moving after substituting twice**: `(κ(θ(φ))) moved` is `θ'(φ)` when the move fixes every
    place and name and `κ` after `θ` is `θ'` root by root. -/
theorem WFF.move_subst_subst {Γ Δ Ω Ω' : Ctx} {κ θ θ' : Subst σ} {ρ : Pos → Pos} (φ : WFF σ Γ)
    (hθ : θ.OnC Γ Δ) (hκ : κ.OnC Δ Ω) (M : Ω.Moves ρ Ω' (fun r => r.name))
    (fix : ∀ p, Ω.tree.Has p → ρ p = p) (hle : Ω.tree.Le Ω'.tree) (hf : Ω'.focus = Ω.focus)
    (hb : Ω'.bd = Ω.bd) (hθ' : θ'.OnC Γ Ω') (hc : κ.CompTOn θ θ' Δ.tree Ω'.tree Γ.tree) :
    HEq ((WFF.subst hκ (WFF.subst hθ φ)).move M) (WFF.subst hθ' φ) :=
  (WFF.move_subst_id M hκ (hκ.mono hle hf hb) rfl rfl fix _).trans
    (WFF.subst_subst' φ hθ _ hθ' hc)

/-- ⭐**A context within a built one**: its tree included, the same next bound name. -/
macro "ctx_in" : tactic => `(tactic| exact ⟨by tree_le, by first | rfl | (ctx_simp; done)⟩)

/-- ⭐**A context included in a built one**: tree, focus and next bound name. -/
macro "ctx_inc" : tactic => `(tactic| exact ⟨by tree_le, by first | rfl | (ctx_simp; done),
  by first | rfl | (ctx_simp; done)⟩)

/-- A map fixing every place: the identity, or `upd id a a`. -/
macro "fix_tac" : tactic => `(tactic| first
  | exact fun _ _ => rfl
  | exact fun p _ => congrFun (upd_id_self _) p)

/-- ⭐**One formula through substitutions and moves, heterogeneously**: `κ(θ(φ))`, `κ(θ(φ)
    moved)` or `κ(θ(φ)) moved` against `θ'(φ)`, or `κ(φ moved)` against `θ'(φ)`, the moves
    fixing every place and name; both sides are brought to one substitution of `φ`, compared
    root by root (`comp_side`). -/
syntax "wff_heq" : tactic
macro_rules
  | `(tactic| wff_heq) => `(tactic| first
  | exact WFF.subst_subst' _ _ _ _ (by comp_side)
  | exact WFF.move_subst_id _ _ _ rfl rfl (by fix_tac) _
  | exact HEq.symm (WFF.move_subst_id _ _ _ rfl rfl (by fix_tac) _)
  | (refine (WFF.move_move _ _ ?M rfl (fun _ _ => rfl) (fun _ _ => rfl) _).trans ?_
     all_goals first | wff_heq | exact Ctx.Inc.moves (by ctx_inc))
  | (refine HEq.symm ((WFF.move_move _ _ ?M rfl (fun _ _ => rfl) (fun _ _ => rfl) _).trans ?_)
     all_goals first | wff_heq | exact Ctx.Inc.moves (by ctx_inc))
  | (refine WFF.subst_move_subst _ _ _ ?_ ?_ ?_ ?_ _ _ ?_
     · fix_tac
     · tree_le
     · first | rfl | (ctx_simp; done)
     · first | rfl | (ctx_simp; done)
     · comp_side)
  | (refine (WFF.subst_moveFix _ ?_ _ ?_ ?_ ?_ _).trans (WFF.subst_subst' _ _ _ _ ?_).symm
     · fix_tac
     · tree_le
     · first | rfl | (ctx_simp; done)
     · first | rfl | (ctx_simp; done)
     · comp_side)
  | (refine HEq.symm (WFF.move_subst_subst _ _ _ _ ?_ ?_ ?_ ?_ _ ?_)
     · fix_tac
     · tree_le
     · first | rfl | (ctx_simp; done)
     · first | rfl | (ctx_simp; done)
     · comp_side))

/-- ⭐**An equation between one formula through substitutions and moves** (`wff_heq`), under
    any number of `goto`s. -/
macro "wff_eq" : tactic => `(tactic| (
  try unfold WFF.instEta
  repeat refine WFF.goto_congr rfl _ _ ?_
  try apply eq_of_heq
  wff_heq))

/-! ## `≡` of renamed addresses through substitutions -/

/-- An η-expanded address through a substitution that renames it. -/
theorem Term.subst_eta_ren {θ : Subst σ} {T : Ty} {V W : View} (h : θ.On V W) {v v' : Addr}
    (hv : V.Ty v T) (hT : V.tree.WfTy V.focus T) (hv' : W.Ty v' T) (hT' : W.tree.WfTy W.focus T)
    (e : θ.at v = .ren v') : Term.subst h (Term.eta T v hv hT) = Term.eta T v' hv' hT' := by
  rw [Term.subst_eta T h v hv hT (by rw [e]; exact hv') hT', SubE.toTermT_congr e _ _ hv' hT']
  rfl

/-- An η-expanded address through two substitutions whose composite renames it. -/
theorem Term.subst_subst_eta_ren {θ κ : Subst σ} {T : Ty} {U V W : View} (hθ : θ.On U V)
    (hκ : κ.On V W) {L L' : Tree} {v v' : Addr} (hv : U.Ty v T) (hT : U.tree.WfTy U.focus T)
    (hv' : W.Ty v' T) (hT' : W.tree.WfTy W.focus T) (c : SubE.CompT κ L L' (θ.at v) (.ren v')) :
    Term.subst hκ (Term.subst hθ (Term.eta T v hv hT)) = Term.eta T v' hv' hT' := by
  have hT₁ : V.tree.WfTy V.focus T := hθ.wfTy hT
  rw [Term.subst_eta T hθ v hv hT (hθ.fits hv) hT₁]
  have key : ∀ (E : SubE σ) (hf : E.Fits V.tree V.focus T),
      SubE.CompT κ L L' E (.ren v') → Term.subst hκ (E.toTermT hf hT₁) =
        Term.eta T v' hv' hT' := by
    intro E hf c
    cases c with
    | ren w h => exact Term.subst_eta_ren hκ hf _ hv' hT' h.symm
  exact key _ _ c

/-- ⭐**`≡` of two renamed addresses through a substitution**. -/
theorem WFF.subst_eqH_ren {θ : Subst σ} {Γ Δ : Ctx} (h : θ.OnC Γ Δ) {T : Ty} {v w v' w' : Addr}
    {hv : Γ.toView.Ty v T} {hw : Γ.toView.Ty w T} {hT : Γ.toView.WfTy T}
    {hv' : Δ.toView.Ty v' T} {hw' : Δ.toView.Ty w' T} {hT' : Δ.toView.WfTy T}
    (ev : θ.at v = .ren v') (ew : θ.at w = .ren w') :
    WFF.subst h (WFF.eqH T (Term.eta T v hv hT) (Term.eta T w hw hT)) =
      WFF.eqH T (Term.eta T v' hv' hT') (Term.eta T w' hw' hT') := by
  rw [WFF.subst_eqH, Term.subst_eta_ren h.view hv hT hv' hT' ev,
    Term.subst_eta_ren h.view hw hT hw' hT' ew]

/-- ⭐**`≡` of two renamed addresses through two substitutions**, their composite renaming
    each (`SubE.CompT`). -/
theorem WFF.subst_subst_eqH_ren {θ κ : Subst σ} {Γ Δ Ω : Ctx} (hθ : θ.OnC Γ Δ) (hκ : κ.OnC Δ Ω)
    {T : Ty} {v w v' w' : Addr}
    {hv : Γ.toView.Ty v T} {hw : Γ.toView.Ty w T} {hT : Γ.toView.WfTy T}
    {hv' : Ω.toView.Ty v' T} {hw' : Ω.toView.Ty w' T} {hT' : Ω.toView.WfTy T}
    (cv : SubE.CompT κ Δ.tree Ω.tree (θ.at v) (.ren v'))
    (cw : SubE.CompT κ Δ.tree Ω.tree (θ.at w) (.ren w')) :
    WFF.subst hκ (WFF.subst hθ (WFF.eqH T (Term.eta T v hv hT) (Term.eta T w hw hT))) =
      WFF.eqH T (Term.eta T v' hv' hT') (Term.eta T w' hw' hT') := by
  rw [WFF.subst_eqH, WFF.subst_eqH, Term.subst_subst_eta_ren hθ.view hκ.view hv hT hv' hT' cv,
    Term.subst_subst_eta_ren hθ.view hκ.view hw hT hw' hT' cw]

/-! ## Substitutions at concrete addresses -/

theorem Subst.under_slot (θ : Subst σ) {p : Pos} {d d' : ℕ} {r : Root} (h : r = ⟨p, .bnd d⟩) :
    (θ.under p d d').root r = .ren (.root ⟨p, .bnd d'⟩) := h ▸ Subst.set_self _ _ _

theorem Subst.under_ne (θ : Subst σ) {p : Pos} {d d' : ℕ} {r : Root} (h : r ≠ ⟨p, .bnd d⟩) :
    (θ.under p d d').root r = θ.root r := Subst.set_ne h

/-- ⭐**Two roots differ**: a root of a tree is no slot from its next bound name on, a free
    name is no bound one, and two bound names differ by their built contexts' counts. -/
macro "root_ne" : tactic => `(tactic| first
  | exact Ctx.ne_slotOf rfl (by assumption) _
  | (intro h
     injection h with h₁ h₂
     injection h₂ with h₃
     (try ctx_simp at h₃)
     omega)
  | (intro h
     injection h with h₁ h₂
     injection h₂
     done))

/-- ⭐**A substitution at a concrete address**, computed: the address taken apart into its root
    and steps, then the root looked up through `inst` and `under`. -/
macro "at_norm" : tactic => `(tactic| (
  (try simp only [Subst.at_step', Subst.at_root'])
  repeat (first
    | (rewrite [Subst.under_slot]; on_goal 2 => slot_eq)
    | (rewrite [Subst.inst_root_slot]; on_goal 2 => slot_eq)
    | (rewrite [Subst.under_ne]; on_goal 2 => root_ne)
    | (rewrite [Subst.inst_root_ne]; on_goal 2 => root_ne)
    | (rewrite [Subst.inst_at_ne]; on_goal 2 => root_ne))))

/-- ⭐**A composite renaming** (`SubE.CompT … (.ren v')`), computed by `at_norm` on each side. -/
macro "comp_ren" : tactic => `(tactic| (
  at_norm
  refine .ren _ ?_
  at_norm
  rfl))

/-! ## Terms weakened and instantiated -/

/-- An η-expanded address, weakened, is the address η-expanded in the larger view. -/
theorem Term.wkTo_eta {V W : View} (hf : W.focus = V.focus) (hle : V.tree.Le W.tree) {T : Ty}
    {w : Addr} (hw : V.Ty w T) (hT : V.tree.WfTy V.focus T) (hw' : W.Ty w T)
    (hT' : W.tree.WfTy W.focus T) :
    Term.wkTo hf hle (Term.eta (σ := σ) T w hw hT) = Term.eta T w hw' hT' :=
  eq_of_heq ((Term.wkTo_heq hf hle _).trans ((Term.move_eta T _ w hw hT
    (by rw [Addr.move_id, Ty.move_id]; exact hw') (by rw [Ty.move_id]; exact hT')).trans
    (Term.eta_heq (Ty.move_id T) (Addr.move_id w) _ _ _ _)))

/-- A content `@t` of an η-expanded address, weakened. -/
theorem Term.wkTo_atm_eta {V W : View} (hf : W.focus = V.focus) (hle : V.tree.Le W.tree)
    {t : Pos} (ha : V.tree.Arrow V.focus t) (ha' : W.tree.Arrow W.focus t) {X : Ty} {w : Addr}
    (hw : (V.at t ha.has.2).Ty w X) (hX : V.tree.WfTy t X)
    (hw' : (W.at t ha'.has.2).Ty w X) (hX' : W.tree.WfTy t X) :
    Term.wkTo hf hle (Term.atm t ha (Term.eta (σ := σ) X w hw hX)) =
      Term.atm t ha' (Term.eta X w hw' hX') :=
  eq_of_heq ((Term.wkTo_heq hf hle _).trans (Term.atm_heq rfl (Ty.move_id X) _ _
    ((Term.move_eta X _ w hw hX (by rw [Addr.move_id, Ty.move_id]; exact hw')
      (by rw [Ty.move_id]; exact hX')).trans
      (Term.eta_heq (Ty.move_id X) (Addr.move_id w) _ _ _ _))))

/-- An instantiation leaves a weakened term of its own context alone, in any larger target. -/
theorem Term.subst_inst_wkTo {Γ Δ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} {e : SubE σ}
    (h : (Subst.inst Γ e).On (Γ.bind T hT).toView Δ.toView) (hf : Δ.focus = Γ.focus)
    (hle : Γ.tree.Le Δ.tree) {U : Ty} (u : Term σ Γ.toView U) :
    Term.subst h (Term.wkB hT u) = Term.wkTo (V := Γ.toView) (W := Δ.toView) hf hle u :=
  eq_of_heq ((Term.subst_cast_heq _ _ _).trans ((Term.subst_move_id _
    (⟨hf, Tree.Moves.of_le hle⟩ : Γ.toView.Moves (fun p => p) Δ.toView (fun r => r.name)) h rfl
    (fun _ _ => rfl) (Subst.inst_idOn Γ e) u).trans (Term.wkTo_heq hf hle u).symm))

/-- ⭐**`≡` at `@c X` of an η-expanded address and a content**: `≡` of the contents at `c`. -/
theorem WFF.eqH_at_tm {Γ : Ctx} {c : Pos} {X : Ty} {v : Addr}
    (hv : Γ.toView.Ty v (.at (.free c) X)) (hT : Γ.toView.WfTy (.at (.free c) X))
    (ha : Γ.tree.Arrow Γ.focus c) (u : Term σ (Γ.toView.at c ha.has.2) X) :
    WFF.eqH (.at (.free c) X) (Term.eta _ v hv hT) (Term.atm c ha u) =
      .goto c ha (WFF.eqH X (Term.eta X (.step v (.at (.free c))) ⟨rfl, hv.2⟩ hT.at_inv.2) u) := by
  rw [Term.eta, WFF.eqH]

/-- `≡`, weakened, is `≡` of the weakened terms. -/
theorem WFF.wk_eqH {Γ Γ' : Ctx} (inc : Γ.Inc Γ') {T : Ty} (t s : Term σ Γ.toView T) :
    (WFF.eqH T t s).wk inc = WFF.eqH T (Term.wkTo (V := Γ.toView) (W := Γ'.toView) inc.focus
      inc.tree t) (Term.wkTo (V := Γ.toView) (W := Γ'.toView) inc.focus inc.tree s) :=
  (WFF.eqH_move _ _ _ _).trans (eq_of_heq (WFF.eqH_heq rfl (Ty.move_id T)
    (Term.wkTo_heq _ _ t).symm (Term.wkTo_heq _ _ s).symm))

/-- ⭐**Typing in a built context**: a fresh root (or a step `@c` from one) has its entry's type in
    any context built on, and a type well formed in a context is well formed in one built on it
    (same focus). -/
macro "ty_tac" : tactic => `(tactic| first
  | exact ⟨rfl, Tree.Le.ref (by tree_le) (Ctx.entry_addEntry _ _ _)⟩
  | exact ⟨rfl, Tree.Le.ref (by tree_le) (Ctx.entry_addEntry _ _ (by assumption))⟩
  | exact Tree.WfTy.mono (by assumption) (by tree_le))

/-! ## Hypotheses and inclusions of built contexts -/

theorem HypsIn.nil {Δ : Ctx} : HypsIn ([] : List (Hyp σ)) Δ := fun _ h => by cases h


/-- ⭐**Hypotheses within a built context**, one by one (`ctx_in`). -/
macro "hyps_in" : tactic => `(tactic| (
  repeat (refine HypsIn.cons ?_ ?_; on_goal 2 => ctx_in)
  exact HypsIn.nil))

/-- ⭐**An arrow of a smaller tree**, carried up (`tree_le`). -/
macro "arrow_tac" : tactic => `(tactic| first
  | assumption
  | (refine Tree.Sk.arrow (Tree.Le.sk ?_) (by assumption)
     tree_le))

/-- ⭐**An equation of `≡`-facts through weakenings**: weakenings pushed into `η`-expansions,
    `≡` at `@c X` read at `c`; the typings left over closed by `ty_tac` and `arrow_tac`. -/
macro "fact_eq" : tactic => `(tactic| (
  (try rw [WFF.wk_eqH])
  repeat (first | rw [Term.wkTo_atm_eta] | rw [Term.wkTo_eta])
  (try rw [WFF.eqH_at_tm])
  all_goals first | ty_tac | arrow_tac))

end V14
