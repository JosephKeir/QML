import QML.QML_v12m_GNet
import QML.QML_v12m_GView
import QML.QML_v12m_BNetOps
import QML.QML_v12m_GLiftW
import QML.QML_v12m_GEntries

/-!
# QML v12m — the growing tree: Henkin witnesses, children and lifts

The operations on a growing tree besides `realF`, each preserving `Good`:

* `henk`: a Henkin witness for an existential, or a counter-instance for a failing universal, of
  one node's theory (as B's);
* `mkChild`: a new child for a failing `□φ` or a true `◇_x φ`, its seed from
  `gchild_consistent`;
* ⭐`lift`: strong 4.  For an edge into `k` whose parent `p` is fully committed and an address `n`
  of `k` of a liftable type `T`, `p` gets a fresh root `m : T` holding the seed
  (`glift_consistent`), `k` a fresh variable for `m`'s residual (`gliftRealise_consistent`), and
  the edge sends `m.keep ↦ n` (`gliftG`).  With arrow witnesses (`liftEW`, 4d-C) the seed is read
  with the edge's witnesses (`glift_consistentW`), and the child grows by the lifted root's
  witness roots too (`liftL`, `gliftRealise_consistentW`), the edge's witness map with them
  (`gextW`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature}

namespace GNetSt

variable {N : GNetSt σ}

/-! ## Henkin witnesses -/

theorem henk_growE {t : GNodeSt σ} {A : VarType} (ht : Theory.IsMCS t.M)
    {χ : WFF σ ((ctxOfE t.l).insert (.bnd 0) A) 1} (hex : Theory.Derives t.M (.ex A χ)) :
    Theory.IsMCS (complete (WFF.mono (ctxOfE_le_append [.decl A] t.l) '' t.M ∪
        {WFF.openFree t.l.length (ctxOfE_fresh le_rfl) Ctx.NoSlots.slots χ})) ∧
      GGrows t ⟨.decl A :: t.l, complete (WFF.mono (ctxOfE_le_append [.decl A] t.l) '' t.M ∪
        {WFF.openFree t.l.length (ctxOfE_fresh le_rfl) Ctx.NoSlots.slots χ})⟩ := by
  obtain ⟨hS, hmcs⟩ :=
    complete_spec (henkin_consistent ht.1 hex (ctxOfE_fresh (l := t.l) le_rfl))
  exact ⟨hmcs, ⟨[_], rfl⟩, fun φ hφ => hS (Or.inl ⟨φ, hφ, rfl⟩)⟩

open Classical in
/-- ⭐A Henkin witness for an existential, or a counter-instance for a failing universal, of the
    node `s`'s theory — given as a formula over an earlier list of its variables. -/
noncomputable def henk (N : GNetSt σ) (s : Node) :
    (Σ l : List Entry, WFF σ (ctxOfE l) 0) → GNetSt σ
  | ⟨l, φ⟩ =>
      if h : l <:+ (N.st s).l then
        match φ with
        | .ex A ψ =>
            if WFF.mono (ctxOfE_le_of_suffix h) (.ex A ψ) ∈ (N.st s).M then
              N.setSt s ⟨.decl A :: (N.st s).l, complete
                (WFF.mono (ctxOfE_le_append [.decl A] (N.st s).l) '' (N.st s).M ∪
                  {WFF.openFree (N.st s).l.length (ctxOfE_fresh le_rfl) Ctx.NoSlots.slots
                    (WFF.mono ((ctxOfE_le_of_suffix h).insert _ A) ψ)})⟩
            else N
        | .imp (.all A ψ) .bot =>
            if WFF.mono (ctxOfE_le_of_suffix h) (.imp (.all A ψ) .bot) ∈ (N.st s).M then
              N.setSt s ⟨.decl A :: (N.st s).l, complete
                (WFF.mono (ctxOfE_le_append [.decl A] (N.st s).l) '' (N.st s).M ∪
                  {WFF.openFree (N.st s).l.length (ctxOfE_fresh le_rfl) Ctx.NoSlots.slots
                    (WFF.mono ((ctxOfE_le_of_suffix h).insert _ A) ψ).neg})⟩
            else N
        | _ => N
      else N

/-- ⭐Henkin witnesses preserve the invariants. -/
theorem Good.henk (hN : N.Good) {s : Node} (hs : N.Live s)
    (o : Σ l : List Entry, WFF σ (ctxOfE l) 0) : (N.henk s o).Good := by
  obtain ⟨l, φ⟩ := o
  simp only [GNetSt.henk]
  split_ifs with h
  · have hM := hN.mcs s hs
    match φ with
    | .ex A ψ =>
        simp only
        split_ifs with hmem
        · obtain ⟨h₁, h₂⟩ := henk_growE hM (Theory.Derives.of_mem hmem)
          exact hN.setSt hs h₂ h₁
        · exact hN
    | .imp (.all A ψ) .bot =>
        simp only
        split_ifs with hmem
        · have hex : Theory.Derives (N.st s).M
              (.ex A (WFF.mono ((ctxOfE_le_of_suffix h).insert _ A) ψ).neg) :=
            ⟨[_], fun x hx => by rw [List.mem_singleton.mp hx]; exact hmem,
              ⟨Proof.exNeg_of_negAll _⟩⟩
          obtain ⟨h₁, h₂⟩ := henk_growE hM hex
          exact hN.setSt hs h₂ h₁
        · exact hN
    | .atom _ => exact hN
    | .eq _ _ => exact hN
    | .top => exact hN
    | .bot => exact hN
    | .and _ _ => exact hN
    | .or _ _ => exact hN
    | .imp (.atom _) _ => exact hN
    | .imp (.eq _ _) _ => exact hN
    | .imp .top _ => exact hN
    | .imp .bot _ => exact hN
    | .imp (.and _ _) _ => exact hN
    | .imp (.or _ _) _ => exact hN
    | .imp (.imp _ _) _ => exact hN
    | .imp (.ex _ _) _ => exact hN
    | .imp (.box _) _ => exact hN
    | .imp (.dia _ _ _) _ => exact hN
    | .imp (.here _ _ _ _) _ => exact hN
    | .imp (.back _ _ _ _) _ => exact hN
    | .imp (.retS _ _ _ _) _ => exact hN
    | .imp (.retxS _ _ _ _ _ _) _ => exact hN
    | .imp (.link _ _ _ _) _ => exact hN
    | .imp (.linkx _ _ _ _ _ _) _ => exact hN
    | .imp (.optx _ _ _ _ _) _ => exact hN
    | .imp (.up _ _ _) _ => exact hN
    | .up _ _ _ => exact hN
    | .imp (.all _ _) (.atom _) => exact hN
    | .imp (.all _ _) (.eq _ _) => exact hN
    | .imp (.all _ _) .top => exact hN
    | .imp (.all _ _) (.and _ _) => exact hN
    | .imp (.all _ _) (.or _ _) => exact hN
    | .imp (.all _ _) (.imp _ _) => exact hN
    | .imp (.all _ _) (.all _ _) => exact hN
    | .imp (.all _ _) (.ex _ _) => exact hN
    | .imp (.all _ _) (.box _) => exact hN
    | .imp (.all _ _) (.dia _ _ _) => exact hN
    | .imp (.all _ _) (.here _ _ _ _) => exact hN
    | .imp (.all _ _) (.back _ _ _ _) => exact hN
    | .imp (.all _ _) (.retS _ _ _ _) => exact hN
    | .imp (.all _ _) (.retxS _ _ _ _ _ _) => exact hN
    | .imp (.all _ _) (.link _ _ _ _) => exact hN
    | .imp (.all _ _) (.linkx _ _ _ _ _ _) => exact hN
    | .imp (.all _ _) (.optx _ _ _ _ _) => exact hN
    | .imp (.all _ _) (.up _ _ _) => exact hN
    | .all _ _ => exact hN
    | .box _ => exact hN
    | .dia _ _ _ => exact hN
    | .here _ _ _ _ => exact hN
    | .back _ _ _ _ => exact hN
    | .retS _ _ _ _ => exact hN
    | .retxS _ _ _ _ _ _ => exact hN
    | .link _ _ _ _ => exact hN
    | .linkx _ _ _ _ _ _ => exact hN
    | .optx _ _ _ _ _ => exact hN
  · exact hN

open Classical in
/-- `henk`'s step on a node's state alone: the world asked about grows by it (`henkSrc`). -/
noncomputable def henkT (t : GNodeSt σ) : (Σ l : List Entry, WFF σ (ctxOfE l) 0) → GNodeSt σ
  | ⟨l, φ⟩ =>
      if h : l <:+ t.l then
        match φ with
        | .ex A ψ =>
            if WFF.mono (ctxOfE_le_of_suffix h) (.ex A ψ) ∈ t.M then
              ⟨.decl A :: t.l, complete
                (WFF.mono (ctxOfE_le_append [.decl A] t.l) '' t.M ∪
                  {WFF.openFree t.l.length (ctxOfE_fresh le_rfl) Ctx.NoSlots.slots
                    (WFF.mono ((ctxOfE_le_of_suffix h).insert _ A) ψ)})⟩
            else t
        | .imp (.all A ψ) .bot =>
            if WFF.mono (ctxOfE_le_of_suffix h) (.imp (.all A ψ) .bot) ∈ t.M then
              ⟨.decl A :: t.l, complete
                (WFF.mono (ctxOfE_le_append [.decl A] t.l) '' t.M ∪
                  {WFF.openFree t.l.length (ctxOfE_fresh le_rfl) Ctx.NoSlots.slots
                    (WFF.mono ((ctxOfE_le_of_suffix h).insert _ A) ψ).neg})⟩
            else t
        | _ => t
      else t

theorem henkT_ok {t : GNodeSt σ} (hM : Theory.IsMCS t.M)
    (o : Σ l : List Entry, WFF σ (ctxOfE l) 0) :
    Theory.IsMCS (henkT t o).M ∧ GGrows t (henkT t o) := by
  obtain ⟨l, φ⟩ := o
  suffices H : ∀ u, u = henkT t ⟨l, φ⟩ → Theory.IsMCS u.M ∧ GGrows t u from H _ rfl
  intro u hu
  simp only [henkT] at hu
  split_ifs at hu with h
  · revert hu
    match φ with
    | .ex A ψ =>
        intro hu
        simp only at hu
        split_ifs at hu with hmem
        · subst hu
          exact henk_growE hM (Theory.Derives.of_mem hmem)
        · subst hu
          exact ⟨hM, GGrows.refl _⟩
    | .imp (.all A ψ) .bot =>
        intro hu
        simp only at hu
        split_ifs at hu with hmem
        · subst hu
          exact henk_growE hM ⟨[_], fun x hx => by
            rw [List.mem_singleton.mp hx]; exact hmem, ⟨Proof.exNeg_of_negAll _⟩⟩
        · subst hu
          exact ⟨hM, GGrows.refl _⟩
    | .atom _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .eq _ _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .top => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .bot => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .and _ _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .or _ _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.atom _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.eq _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp .top _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp .bot _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.and _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.or _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.imp _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.ex _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.box _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.dia _ _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.here _ _ _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.back _ _ _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.retS _ _ _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.retxS _ _ _ _ _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.link _ _ _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.linkx _ _ _ _ _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.optx _ _ _ _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.up _ _ _) _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .up _ _ _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.atom _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.eq _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) .top => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.and _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.or _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.imp _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.all _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.ex _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.box _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.dia _ _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.here _ _ _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.back _ _ _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.retS _ _ _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.retxS _ _ _ _ _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.link _ _ _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.linkx _ _ _ _ _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.optx _ _ _ _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .imp (.all _ _) (.up _ _ _) => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .all _ _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .box _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .dia _ _ _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .here _ _ _ _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .back _ _ _ _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .retS _ _ _ _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .retxS _ _ _ _ _ _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .link _ _ _ _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .linkx _ _ _ _ _ _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
    | .optx _ _ _ _ _ => intro hu; subst hu; exact ⟨hM, GGrows.refl _⟩
  · subst hu
    exact ⟨hM, GGrows.refl _⟩

/-- The network with the world asked about in state `t`. -/
def withSrc (N : GNetSt σ) (t : GNodeSt σ) : GNetSt σ := { N with src := t }

theorem live_withSrc (N : GNetSt σ) (t : GNodeSt σ) (k : Node) : (N.withSrc t).Live k ↔ N.Live k :=
  live_of_nch (N := N) (N' := N.withSrc t) rfl k

/-- Growing the world asked about conservatively preserves the invariants. -/
theorem Good.withSrc (hN : N.Good) {t : GNodeSt σ} (hg : N.hb → GGrows N.src t)
    (ht : N.hb → Theory.IsMCS t.M) : (N.withSrc t).Good := by
  have hl : ∀ k, (N.withSrc t).Live k ↔ N.Live k := live_of_nch rfl
  exact ⟨fun k hk => hN.mcs k ((hl k).mp hk), fun c p hk => hN.fwd c p ((hl _).mp hk),
    hN.kindRoot, hN.flags, hN.loop, fun k hk hn => hN.ax k ((hl k).mp hk) hn, ht,
    fun hb => (hN.hub hb).grow_src (hN.srcMcs hb) (ht hb) (hg hb), hN.excl⟩

open Classical in
/-- ⭐A Henkin step at the root is one at the world asked about too, when the root is a hub. -/
noncomputable def henkSrc (N : GNetSt σ) (s : Node)
    (o : Σ l : List Entry, WFF σ (ctxOfE l) 0) : GNetSt σ :=
  N.withSrc (if s = [] ∧ N.hb then henkT N.src o else N.src)

theorem Good.henkSrc (hN : N.Good) (s : Node) (o : Σ l : List Entry, WFF σ (ctxOfE l) 0) :
    (N.henkSrc s o).Good := by
  unfold GNetSt.henkSrc GNetSt.withSrc
  split_ifs with h
  · obtain ⟨h₁, h₂⟩ := henkT_ok (hN.srcMcs h.2) o
    have hl : ∀ k, ({ N with src := henkT N.src o } : GNetSt σ).Live k ↔ N.Live k :=
      live_of_nch rfl
    exact ⟨fun k hk => hN.mcs k ((hl k).mp hk), fun c p hk => hN.fwd c p ((hl _).mp hk),
      hN.kindRoot, hN.flags, hN.loop, fun k hk hn => hN.ax k ((hl k).mp hk) hn, fun _ => h₁,
      fun hb => (hN.hub hb).grow_src (hN.srcMcs hb) h₁ h₂, hN.excl⟩
  · exact hN

/-! ## Children -/

/-- ⭐The network with a new child of `s` of kind `kd` in state `t`, all of `s`'s variables
    committed by `f`, the `□` view's witnesses at `fw`. -/
def newChild (N : GNetSt σ) (s : Node) (kd : Option VarSymb) (t : GNodeSt σ)
    (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) : GNetSt σ where
  st := Function.update N.st (N.nch s :: s) t
  nch := Function.update (Function.update N.nch s (N.nch s + 1)) (N.nch s :: s) 0
  kind := Function.update N.kind (N.nch s :: s) kd
  fcl := Function.update N.fcl (N.nch s :: s) (N.st s).l
  fmap := Function.update N.fmap (N.nch s :: s) f
  fwit := Function.update N.fwit (N.nch s :: s) fw
  lp := N.lp
  src := N.src
  hb := N.hb

theorem not_live_new {N : GNetSt σ} (s : Node) : ¬ N.Live (N.nch s :: s) :=
  fun h => lt_irrefl _ h.2

theorem not_live_below_new {N : GNetSt σ} (s : Node) (d : ℕ) :
    ¬ N.Live (d :: N.nch s :: s) := fun h => not_live_new s h.1

/-- The live nodes after adding a child: the old ones and the new one. -/
theorem live_newChild {N : GNetSt σ} {s : Node} (hs : N.Live s) (kd : Option VarSymb)
    (t : GNodeSt σ) (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) :
    ∀ k, (N.newChild s kd t f fw).Live k ↔ N.Live k ∨ k = N.nch s :: s
  | [] => by simp [Live]
  | d :: p => by
      have ih := live_newChild hs kd t f fw p
      change (N.newChild s kd t f fw).Live p ∧ d < (N.newChild s kd t f fw).nch p ↔ _
      by_cases hpk : p = N.nch s :: s
      · subst hpk
        have e : (N.newChild s kd t f fw).nch (N.nch s :: s) = 0 := Function.update_self _ _ _
        rw [e]
        simp only [Nat.not_lt_zero, and_false, false_iff, not_or]
        exact ⟨not_live_below_new s d, fun h => by
          have := congrArg List.length h
          simp at this⟩
      · have hnch : (N.newChild s kd t f fw).nch p = Function.update N.nch s (N.nch s + 1) p :=
          Function.update_of_ne hpk _ _
        rw [hnch, ih]
        simp only [hpk, or_false]
        by_cases hps : p = s
        · subst hps
          simp only [Function.update_self]
          change N.Live p ∧ d < N.nch p + 1 ↔ (N.Live p ∧ d < N.nch p) ∨ d :: p = N.nch p :: p
          simp only [List.cons.injEq, and_true, hs, true_and]
          omega
        · rw [Function.update_of_ne hps]
          change _ ↔ (N.Live p ∧ d < N.nch p) ∨ _
          simp only [List.cons.injEq, hps, and_false, or_false]

/-- ⭐A new child with a good edge keeps the invariants. -/
theorem Good.newChild
    (hN : N.Good) {s : Node} (hs : N.Live s) {kd : Option VarSymb}
    {t : GNodeSt σ} {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ} (ht : Theory.IsMCS t.M)
    (hf : FwdData (N.st s) t kd (N.st s).l f fw) : (N.newChild s kd t f fw).Good := by
  have hks : (N.nch s :: s : Node) ≠ s := NetSt.ne_parent _ s
  have hold : ∀ k, N.Live k → k ≠ N.nch s :: s := fun k hk h => not_live_new s (h ▸ hk)
  have hr : ([] : Node) ≠ N.nch s :: s := (List.cons_ne_nil _ _).symm
  refine ⟨fun k hk => ?_, fun c p hk => ?_, ?_, hN.flags, fun hl _ => ?_, fun k hk hn => ?_,
    hN.srcMcs, fun hb => ?_, hN.excl⟩
  · rcases (live_newChild hs kd t f fw k).mp hk with hk | rfl
    · change Theory.IsMCS (Function.update N.st _ t k).M
      rw [Function.update_of_ne (hold k hk)]
      exact hN.mcs k hk
    · change Theory.IsMCS (Function.update N.st _ t _).M
      rw [Function.update_self]
      exact ht
  · rcases (live_newChild hs kd t f fw _).mp hk with hk | he
    · have hne := hold _ hk
      have hpne := hold p hk.1
      have := hN.fwd c p hk
      unfold FwdOk at this ⊢
      change FwdData (Function.update N.st _ t p) (Function.update N.st _ t (c :: p))
        (Function.update N.kind _ kd (c :: p)) (Function.update N.fcl _ (N.st s).l (c :: p))
        (Function.update N.fmap _ f (c :: p)) (Function.update N.fwit _ fw (c :: p))
      simp only [Function.update_of_ne hne, Function.update_of_ne hpne]
      exact this
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he
      unfold FwdOk
      change FwdData (Function.update N.st _ t p) (Function.update N.st _ t (N.nch p :: p))
        (Function.update N.kind _ kd _) (Function.update N.fcl _ (N.st p).l _)
        (Function.update N.fmap _ f _) (Function.update N.fwit _ fw _)
      simp only [Function.update_self, Function.update_of_ne hks.symm]
      exact hf
  · exact (Function.update_of_ne hr kd N.kind).trans hN.kindRoot
  · have e₁ : (N.newChild s kd t f fw).st [] = N.st [] := Function.update_of_ne hr t N.st
    have e₂ : (N.newChild s kd t f fw).fcl [] = N.fcl [] :=
      Function.update_of_ne hr (N.st s).l N.fcl
    have e₃ : (N.newChild s kd t f fw).fmap [] = N.fmap [] := Function.update_of_ne hr f N.fmap
    rw [e₁, e₂, e₃]
    exact hN.loop hl
  · rcases (live_newChild hs kd t f fw k).mp hk with hk | rfl
    · change AxOk (Function.update N.st _ t k).M
      rw [Function.update_of_ne (hold k hk)]
      exact hN.ax k hk hn
    · change AxOk (Function.update N.st _ t _).M
      rw [Function.update_self]
      haveI : ModalSys.NoArrowWit := ModalSys.noArrowWit_of (ModalSys.arrowWit_of_axNeed hn)
      exact hf.axOk (hN.mcs s hs)
  · have e₁ : (N.newChild s kd t f fw).st [] = N.st [] := Function.update_of_ne hr t N.st
    have e₂ : (N.newChild s kd t f fw).fcl [] = N.fcl [] :=
      Function.update_of_ne hr (N.st s).l N.fcl
    have e₃ : (N.newChild s kd t f fw).fmap [] = N.fmap [] := Function.update_of_ne hr f N.fmap
    have e₄ : (N.newChild s kd t f fw).fwit [] = N.fwit [] := Function.update_of_ne hr fw N.fwit
    rw [e₁, e₂, e₃, e₄]
    exact hN.hub hb

/-- A failing necessity gives the possibility of the negation. -/
theorem kDia_neg_of_not_box {Γ : Ctx} {M : Set (WFF σ Γ 0)} (hM : Theory.IsMCS M)
    {ψ : WFF σ Γ.boxIn 0} (h : WFF.box ψ ∉ M) :
    kDia none (kDecl_none Γ) (Γ := Γ) ψ.neg ∈ M :=
  hM.neg_mem_iff.mpr fun hb => h (hM.closed ⟨[_], fun x hx => by
    rw [List.mem_singleton.mp hx]; exact hb,
    Provable.mono (fun y hy => by rw [List.mem_singleton.mp hy]; exact List.mem_cons_self)
      ⟨Proof.K_box (Δ := [ψ.neg.neg]) (Proof.byContra (.imp_elim
        (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
        (Proof.lookup List.mem_cons_self)))⟩⟩)

/-- The seed of a child of kind `k` for `φ`. -/
noncomputable def childSeed [ModalSys.NoArrowWit] (hF : ModalSys.Four = true) (L : List Entry)
    (M : Set (WFF σ (ctxOfE L) 0))
    {k : Option VarSymb} {X : VarType} (hk : KContent (ctxOfE L) k X)
    (φ : WFF σ ((ctxOfE L).kView k) 0) : Set (WFF σ (ctxOfE (childE L k X)) 0) :=
  {gchildArrow hF L hk φ} ∪
    {χ | ∃ ψ, kBox k (kDecl_of_kContent hk) ψ ∈ M ∧ χ = gchildArrow hF L hk ψ}

/-- Without arrow witnesses a `□`-child's translation with witnesses is the old one (the view has
    none). -/
theorem gchildArrowW_eq [ModalSys.NoArrowWit] (hF : ModalSys.Four = true) (l : List Entry)
    (X : VarType) (χ : WFF σ (ctxOfE l).boxIn 0) :
    gchildArrowW hF l X χ = gchildArrow hF l (kContent_none _ X) χ :=
  WFF.subst_congr (eSW σ (ctxOfE (childE l none X)) (ofRen (gchildMap l none)) (birthWit l))
    (eS σ (ctxOfE (childE l none X)) (ofRen (gchildMap l none))) _ _ _ _ _ _
    (Subst.sim_of (fun v T _ _ => .refl _) (hwit := by kview_nowit)) χ

/-- The seed of a `□`-child for `φ`, the view's witnesses at the child's witness roots
    (`birthWit`). -/
noncomputable def childSeedW (hF : ModalSys.Four = true) (L : List Entry)
    (M : Set (WFF σ (ctxOfE L) 0)) (X : VarType) (φ : WFF σ (ctxOfE L).boxIn 0) :
    Set (WFF σ (ctxOfE (childE L none X)) 0) :=
  {gchildArrowW hF L X φ} ∪
    {χ | ∃ ψ, kBox none (kDecl_none _) ψ ∈ M ∧ χ = gchildArrowW hF L X ψ}

/-- ⭐A `□`-child's seed, completed, is a good edge, its witnesses at the child's witness roots
    (`gchild_consistentW`). -/
theorem childSeedW_ok (hF : ModalSys.Four = true) {L : List Entry}
    {M : Set (WFF σ (ctxOfE L) 0)} (hM : Theory.IsMCS M) (X : VarType)
    {φ : WFF σ (ctxOfE L).boxIn 0} (hφ : kDia none (kDecl_none _) φ ∈ M) :
    Theory.IsMCS (complete (childSeedW hF L M X φ)) ∧
      FwdData ⟨L, M⟩ ⟨childE L none X, complete (childSeedW hF L M X φ)⟩ none L
        (ofRen (gchildMap L none)) (birthWit L) := by
  obtain ⟨hS, ht⟩ := complete_spec (gchild_consistentW hF hM X hφ)
  refine ⟨ht, List.suffix_refl _, kDecl_none _,
    entOk_ofRen (itemOk_gchild hF L (kContent_none _ X)), witOkE_birth L X, ?_⟩
  intro ψ hψ
  rw [WFF.mono_refl] at hψ
  exact hS (Or.inr ⟨ψ, hψ, rfl⟩)

open Classical in
/-- ⭐A new child for a failing `□φ`, or a true `◇_x φ`, of the node `s`'s theory — given as a
    formula over an earlier list of its variables.  A `□`-child carries the view's witnesses at
    its witness roots (`childSeedW`).  A `◇_x` child only with `keepOpt` off (`KindOk`) and
    without arrow witnesses; under T and 4 with `Opt`, `◇_x φ` is `◇ ◇⁰ᵀ_{x.keep} φ′` (the
    bridge), whose `□`-failure child serves (docs §12.56). -/
noncomputable def mkChild (hF : ModalSys.Four = true) (N : GNetSt σ) (s : Node) :
    (Σ l : List Entry, WFF σ (ctxOfE l) 0) → GNetSt σ
  | ⟨l, φ⟩ =>
      if h : l <:+ (N.st s).l then
        match φ with
        | .box ψ =>
            if WFF.mono (ctxOfE_le_of_suffix h) (.box ψ) ∈ (N.st s).M then N else
              N.newChild s none ⟨childE (N.st s).l none .VTypeOne, complete
                (childSeedW hF (N.st s).l (N.st s).M .VTypeOne
                  (WFF.mono (ctxOfE_le_of_suffix h).boxIn ψ).neg)⟩
                (ofRen (gchildMap (N.st s).l none)) (birthWit (N.st s).l)
        | .dia x hx ψ =>
            if hk : WFF.mono (ctxOfE_le_of_suffix h) (.dia x hx ψ) ∈ (N.st s).M ∧
                ModalSys.keepOpt = false ∧ ModalSys.arrowWit = false then
              haveI : ModalSys.NoArrowWit := ModalSys.noArrowWit_of hk.2.2
              match hX : (ctxOfE (N.st s).l).ref x with
              | some (.VTypeDia X) =>
                  N.newChild s (some x) ⟨childE (N.st s).l (some x) X, complete
                    (childSeed hF (N.st s).l (N.st s).M (k := some x)
                      ⟨fun _ e => by cases e; exact hX, fun _ _ => hk.2.1⟩
                      (WFF.mono ((ctxOfE_le_of_suffix h).diaIn x) ψ))⟩
                    (ofRen (gchildMap (N.st s).l (some x))) (fun _ => 0)
              | _ => N
            else N
        | _ => N
      else N

/-- A child's seed, completed, is a good edge. -/
theorem childSeed_ok [ModalSys.NoArrowWit] (hF : ModalSys.Four = true) {L : List Entry}
    {M : Set (WFF σ (ctxOfE L) 0)} (hM : Theory.IsMCS M) {k : Option VarSymb} {X : VarType}
    (hk : KContent (ctxOfE L) k X) {φ : WFF σ ((ctxOfE L).kView k) 0}
    (hφ : kDia k (kDecl_of_kContent hk) φ ∈ M) (fw : VarSymb → ℕ) :
    Theory.IsMCS (complete (childSeed hF L M hk φ)) ∧
      FwdData ⟨L, M⟩ ⟨childE L k X, complete (childSeed hF L M hk φ)⟩ k L
        (ofRen (gchildMap L k)) fw := by
  obtain ⟨hS, ht⟩ := complete_spec (gchild_consistent hF hM hk hφ)
  refine ⟨ht, FwdData.ofE ?_ fw⟩
  refine ⟨List.suffix_refl _, kDecl_of_kContent hk, entOk_ofRen (itemOk_gchild hF L hk), ?_⟩
  intro ψ hψ
  rw [WFF.mono_refl] at hψ
  exact hS (Or.inr ⟨ψ, hψ, rfl⟩)

/-- ⭐Creating a child preserves the invariants. -/
theorem Good.mkChild
    (hF : ModalSys.Four = true) (hN : N.Good) {s : Node} (hs : N.Live s)
    (o : Σ l : List Entry, WFF σ (ctxOfE l) 0) : (N.mkChild hF s o).Good := by
  obtain ⟨l, φ⟩ := o
  simp only [GNetSt.mkChild]
  split_ifs with h
  · have hM := hN.mcs s hs
    match φ with
    | .box ψ =>
        simp only
        split_ifs with hmem
        · exact hN
        · obtain ⟨ht, hf⟩ := childSeedW_ok hF hM .VTypeOne (kDia_neg_of_not_box hM hmem)
          exact hN.newChild hs ht hf
    | .dia x hx ψ =>
        simp only
        split_ifs with hmem
        · haveI : ModalSys.NoArrowWit := ModalSys.noArrowWit_of hmem.2.2
          split
          · rename_i X hX
            obtain ⟨ht, hf⟩ := childSeed_ok hF hM (k := some x) (φ :=
              WFF.mono ((ctxOfE_le_of_suffix h).diaIn x) ψ)
              ⟨fun _ e => by cases e; exact hX, fun _ _ => hmem.2.1⟩ hmem.1 _
            exact hN.newChild hs ht hf
          · exact hN
        · exact hN
    | .atom _ => exact hN
    | .eq _ _ => exact hN
    | .top => exact hN
    | .bot => exact hN
    | .and _ _ => exact hN
    | .or _ _ => exact hN
    | .imp _ _ => exact hN
    | .all _ _ => exact hN
    | .ex _ _ => exact hN
    | .here _ _ _ _ => exact hN
    | .back _ _ _ _ => exact hN
    | .retS _ _ _ _ => exact hN
    | .retxS _ _ _ _ _ _ => exact hN
    | .link _ _ _ _ => exact hN
    | .linkx _ _ _ _ _ _ => exact hN
    | .optx _ _ _ _ _ => exact hN
    | .up _ _ _ => exact hN
  · exact hN

/-! ## Lifts -/

/-- The seed of a lifted root, over every proof of the edge's data. -/
noncomputable def liftSeedE [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (tp tk : GNodeSt σ) (k : Option VarSymb)
    (f : VarSymb → LEnt σ) {T : VarType} {a : Ann T} (t : Term σ (ctxOfE tk.l) T a)
    (hl : T.liftable = true) : Set (WFF σ ((ctxOfE tp.l).insert (.free tp.l.length) T) 0) :=
  {φ | ∃ (hk : KDecl (ctxOfE tp.l) k) (hf : EntOk ((ctxOfE tp.l).kView k) (ctxOfE tk.l) f),
    φ ∈ liftSeed hF hl hk hf t tk.M}

/-- What the lifted root's residual puts into the child. -/
noncomputable def liftRealSet [ModalSys.NoArrowWit] (hF : ModalSys.Four = true)
    (tp tk : GNodeSt σ)
    (k : Option VarSymb) (f : VarSymb → LEnt σ) {T : VarType} {a : Ann T}
    (t : Term σ (ctxOfE tk.l) T a) (hl : T.liftable = true)
    (Mp : Set (WFF σ (ctxOfE (.decl T :: tp.l)) 0)) : Set (WFF σ (ctxOfE (.decl T.lr :: tk.l)) 0) :=
  {φ | ∃ (hk : KDecl (ctxOfE tp.l) k) (hf : EntOk ((ctxOfE tp.l).kView k) (ctxOfE tk.l) f)
    (ψ : WFF σ ((ctxOfE (.decl T :: tp.l)).kView k) 0),
    kBox k (kDecl_mono (ctxOfE_le_append [.decl T] tp.l) hk) ψ ∈ Mp ∧
      φ = gliftArrow hF (VarType.keepable_of_liftable hl) (kOld_of_kDeclE hk) hf t ψ}

/-- The lifted parent. -/
noncomputable def liftPar [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (tp tk : GNodeSt σ) (k : Option VarSymb)
    (f : VarSymb → LEnt σ) {T : VarType} {a : Ann T} (t : Term σ (ctxOfE tk.l) T a)
    (hl : T.liftable = true) : GNodeSt σ :=
  ⟨.decl T :: tp.l, complete (WFF.weaken (ctxOfE_fresh (l := tp.l) le_rfl).rf T '' tp.M ∪
    liftSeedE hF tp tk k f t hl)⟩

/-- The child grown by the lifted root's residual. -/
noncomputable def liftChild [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (tp tk : GNodeSt σ) (k : Option VarSymb)
    (f : VarSymb → LEnt σ) {T : VarType} {a : Ann T} (t : Term σ (ctxOfE tk.l) T a)
    (hl : T.liftable = true) : GNodeSt σ :=
  ⟨.decl T.lr :: tk.l, complete (WFF.mono (ctxOfE_le_append [.decl T.lr] tk.l) '' tk.M ∪
    liftRealSet hF tp tk k f t hl (liftPar hF tp tk k f t hl).M)⟩

/-- ⭐One lift of a term along an edge whose parent is fully committed. -/
theorem lift_ok [ModalSys.NoArrowWit] (hF : ModalSys.Four = true) {tp tk : GNodeSt σ}
    {k : Option VarSymb}
    {f : VarSymb → LEnt σ} {T : VarType} {a : Ann T} (t : Term σ (ctxOfE tk.l) T a)
    (hl : T.liftable = true) (hp : Theory.IsMCS tp.M) (ht : Theory.IsMCS tk.M)
    {fw : VarSymb → ℕ} (hd : FwdData tp tk k tp.l f fw)
    (hax : T.liftableR = false → ModalSys.T = false → AxOk tp.M) :
    Theory.IsMCS (liftPar hF tp tk k f t hl).M ∧ GGrows tp (liftPar hF tp tk k f t hl) ∧
      Theory.IsMCS (liftChild hF tp tk k f t hl).M ∧ GGrows tk (liftChild hF tp tk k f t hl) ∧
      FwdData (liftPar hF tp tk k f t hl) (liftChild hF tp tk k f t hl) k (.decl T :: tp.l)
        (gliftG f T tp.l.length (.inr ⟨tk.l, T, a, t⟩) (.free tk.l.length)) fw := by
  obtain ⟨_, hk, hf, htr⟩ := hd.toE
  have hseed : liftSeedE hF tp tk k f t hl = liftSeed hF hl hk hf t tk.M := by
    ext φ
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hk, hf, h⟩⟩
  obtain ⟨hS₁, hmcs₁⟩ := complete_spec (show Theory.Consistent
    (WFF.weaken (ctxOfE_fresh (l := tp.l) le_rfl).rf T '' tp.M ∪ liftSeedE hF tp tk k f t hl) by
      rw [hseed]
      exact glift_consistent hF hl hp ht hk hf htr t hax)
  have hreal := gliftRealise_consistent hF hl ht hk hf t (M' := (liftPar hF tp tk k f t hl).M)
    hmcs₁ (fun φ h => hS₁ (Or.inr (hseed ▸ h)))
  obtain ⟨hS₂, hmcs₂⟩ := complete_spec (show Theory.Consistent
    (WFF.mono (ctxOfE_le_append [.decl T.lr] tk.l) '' tk.M ∪
      liftRealSet hF tp tk k f t hl (liftPar hF tp tk k f t hl).M) from
    hreal.mono (by
      rintro φ (h | ⟨_, _, ψ, h₁, h₂⟩)
      · exact Or.inl h
      · exact Or.inr ⟨ψ, h₁, h₂⟩))
  refine ⟨hmcs₁, ⟨⟨[.decl T], rfl⟩, fun φ hφ => hS₁ (Or.inl ⟨φ, hφ, rfl⟩)⟩, hmcs₂,
    ⟨⟨[.decl T.lr], rfl⟩, fun φ hφ => hS₂ (Or.inl ⟨φ, hφ, rfl⟩)⟩, FwdData.ofE ?_ fw⟩
  refine ⟨List.suffix_refl _, kDecl_mono (ctxOfE_le_append [.decl T] tp.l) hk,
    itemOk_gliftZ hF (VarType.keepable_of_liftable hl) (kOld_of_kDeclE hk) hf t, ?_⟩
  intro ψ hψ
  rw [WFF.mono_refl] at hψ
  exact hS₂ (Or.inr ⟨hk, hf, ψ, hψ, rfl⟩)

/-- An address of the child `k` that its edge already names as a kept parent item, committed: a
    forward image, or the η-term of a lifted root (docs §3 5, names by origin). -/
def KeepImage (N : GNetSt σ) (k : Node) (z : VarSymb) : Prop :=
  ∃ v U, (ctxOfE (N.fcl k)).kView (N.kind k) (.step v .keep) = some U ∧
    (N.fmap k (.step v .keep) = .inl z ∨
      ∃ (L : List Entry) (T : VarType) (hz : (ctxOfE L).ref z = some T),
        N.fmap k (.step v .keep) = .inr ⟨L, T, _, Term.eta z T hz⟩)

/-- ⭐**Names by origin** (N1, docs §3 5): under 5 a lift is the η-term of an address that the
    edge does not name yet, so every object of the child has exactly one origin. -/
def OriginAdm (N : GNetSt σ) (k : Node) (e : LTerm σ) : Prop :=
  ∃ (z : VarSymb) (T : VarType) (hz : (ctxOfE e.1).ref z = some T),
    e = ⟨e.1, T, _, Term.eta z T hz⟩ ∧ ¬ N.KeepImage k z

open Classical in
/-- ⭐**Lift** a term of the child `c :: p` along its edge, if the parent is fully committed along
    it, the term is over the child's variables, its type is liftable, and it is a necessary term or
    a view tuple (`LiftAdm`): the edge then sends the new root's kept item to the term (docs §3 4,
    D5 (a), D-H1).  At the root, with the hub, the same clause from the world asked about, at every
    term of a type lifted by flag (docs, "the hub", step 6): the rule needs no closed sentence
    there.  Without arrow witnesses (with them, `liftEW`). -/
noncomputable def liftE [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (N : GNetSt σ) : Node → LTerm σ → GNetSt σ
  | [], ⟨l, T, a, t⟩ =>
      if N.hb ∧ N.fcl [] = N.src.l then
        if h : l <:+ (N.st []).l then
          if hl : T.liftableR = true then
            ((N.withSrc (liftPar hF N.src (N.st []) none (N.fmap [])
                (Term.mono (ctxOfE_le_of_suffix h) t) (VarType.liftable_of_R hl))).setSt []
              (liftChild hF N.src (N.st []) none (N.fmap []) (Term.mono (ctxOfE_le_of_suffix h) t)
                (VarType.liftable_of_R hl))).setFwd [] (.decl T :: N.src.l)
              (gliftG (N.fmap []) T N.src.l.length
                (.inr ⟨(N.st []).l, T, a, Term.mono (ctxOfE_le_of_suffix h) t⟩)
                (.free (N.st []).l.length)) (N.fwit [])
          else N
        else N
      else N
  | c :: p, ⟨l, T, a, t⟩ =>
      if N.fcl (c :: p) = (N.st p).l then
        if h : l <:+ (N.st (c :: p)).l then
          if hl : T.liftable = true then
            if LiftAdm hF ⟨l, T, a, t⟩ ∧
                (ModalSys.Five = true → N.OriginAdm (c :: p) ⟨l, T, a, t⟩) then
              ((N.setSt p (liftPar hF (N.st p) (N.st (c :: p)) (N.kind (c :: p)) (N.fmap (c :: p))
                  (Term.mono (ctxOfE_le_of_suffix h) t) hl)).setSt (c :: p)
                (liftChild hF (N.st p) (N.st (c :: p)) (N.kind (c :: p)) (N.fmap (c :: p))
                  (Term.mono (ctxOfE_le_of_suffix h) t) hl)).setFwd
                (c :: p) (.decl T :: (N.st p).l)
                (gliftG (N.fmap (c :: p)) T (N.st p).l.length
                  (.inr ⟨(N.st (c :: p)).l, T, a, Term.mono (ctxOfE_le_of_suffix h) t⟩)
                  (.free (N.st (c :: p)).l.length)) (N.fwit (c :: p))
            else N
          else N
        else N
      else N

/-- ⭐Lifting preserves the invariants. -/
theorem Good.liftE [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (hN : N.Good) {k : Node} (hk : N.Live k)
    (o : LTerm σ) : (N.liftE hF k o).Good := by
  match k, o with
  | [], ⟨l, T, a, t⟩ =>
      simp only [GNetSt.liftE]
      split_ifs with hcl h hl
      · obtain ⟨hb, hcl⟩ := hcl
        have hd := hN.hub hb
        rw [hcl] at hd
        obtain ⟨hmp, hgp, hmk, hgk, hfd⟩ :=
          lift_ok hF (Term.mono (ctxOfE_le_of_suffix h) t) (VarType.liftable_of_R hl)
            (hN.srcMcs hb) (hN.mcs [] trivial) hd
            (fun h₁ _ => Bool.noConfusion (hl.symm.trans h₁))
        have hN₁ := hN.withSrc (fun _ => hgp) (fun _ => hmp)
        have hN₂ := hN₁.setSt (s := []) trivial hgk hmk
        refine hN₂.setHub hb ?_
        change FwdData _ ((GNetSt.setSt _ [] _).st []) none _ _ _
        rw [setSt_self]
        exact hfd
      all_goals exact hN
  | c :: p, ⟨l, T, a, t⟩ =>
      simp only [GNetSt.liftE]
      split_ifs with hcl h hl hv
      · have hd := hN.fwd c p hk
        unfold FwdOk at hd
        rw [hcl] at hd
        obtain ⟨hmp, hgp, hmk, hgk, hfd⟩ :=
          lift_ok hF (Term.mono (ctxOfE_le_of_suffix h) t) hl (hN.mcs p hk.1) (hN.mcs _ hk) hd
            (fun h₁ h₂ => hN.ax p hk.1 (VarType.axNeed_of hl h₁ h₂))
        have hN₁ := hN.setSt hk.1 hgp hmp
        have hk₁ : (N.setSt p (liftPar hF (N.st p) (N.st (c :: p)) (N.kind (c :: p))
            (N.fmap (c :: p)) (Term.mono (ctxOfE_le_of_suffix h) t) hl)).Live (c :: p) :=
          (live_setSt _ _ _ _).mpr hk
        have hN₂ := hN₁.setSt hk₁ (by
          rw [setSt_ne _ _ (NetSt.ne_parent c p)]
          exact hgk) hmk
        refine hN₂.setFwd ?_
        change FwdData ((((N.setSt p _).setSt (c :: p) _)).st p)
          (((N.setSt p _).setSt (c :: p) _).st (c :: p)) _ _ _ _
        rw [setSt_ne _ _ (fun h => NetSt.ne_parent c p h.symm), setSt_self, setSt_self]
        exact hfd
      · exact hN
      · exact hN
      · exact hN
      · exact hN

/-! ## Lifts with arrow witnesses -/

/-- The seed of a lifted root, read with the edge's witnesses, over every proof of the edge's
    data. -/
noncomputable def liftSeedEW (hF : ModalSys.Four = true) (tp tk : GNodeSt σ)
    (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) {T : VarType} {a : Ann T}
    (t : Term σ (ctxOfE tk.l) T a) (hl : T.liftable = true) :
    Set (WFF σ ((ctxOfE tp.l).insert (.free tp.l.length) T) 0) :=
  {φ | ∃ (hf : EntOk (ctxOfE tp.l).boxIn (ctxOfE tk.l) f)
    (hw : WitOkE (ctxOfE tp.l) (ctxOfE tk.l) fw), φ ∈ liftSeedW hF hl hf hw t tk.M}

/-- The lifted parent, with arrow witnesses. -/
noncomputable def liftParW (hF : ModalSys.Four = true) (tp tk : GNodeSt σ)
    (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) {T : VarType} {a : Ann T}
    (t : Term σ (ctxOfE tk.l) T a) (hl : T.liftable = true) : GNodeSt σ :=
  ⟨.decl T :: tp.l, complete (WFF.weaken (ctxOfE_fresh (l := tp.l) le_rfl).rf T '' tp.M ∪
    liftSeedEW hF tp tk f fw t hl)⟩

/-- What the lifted root puts into the child, with arrow witnesses. -/
noncomputable def liftRealSetW (hF : ModalSys.Four = true) (tp tk : GNodeSt σ)
    (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) {T : VarType} {a : Ann T}
    (t : Term σ (ctxOfE tk.l) T a) (hl : T.liftable = true)
    (Mp : Set (WFF σ (ctxOfE (.decl T :: tp.l)) 0)) : Set (WFF σ (ctxOfE (liftL T tk.l)) 0) :=
  {φ | ∃ (hf : EntOk (ctxOfE tp.l).boxIn (ctxOfE tk.l) f)
    (hw : WitOkE (ctxOfE tp.l) (ctxOfE tk.l) fw) (ψ : WFF σ (ctxOfE (.decl T :: tp.l)).boxIn 0),
    WFF.box ψ ∈ Mp ∧ φ = gliftR hF (VarType.keepable_of_liftable hl) hf hw t ψ}

/-- The child grown by the lifted root's residual and its witness roots. -/
noncomputable def liftChildW (hF : ModalSys.Four = true) (tp tk : GNodeSt σ)
    (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) {T : VarType} {a : Ann T}
    (t : Term σ (ctxOfE tk.l) T a) (hl : T.liftable = true) : GNodeSt σ :=
  ⟨liftL T tk.l, complete (WFF.mono (ctxOfE_le_of_suffix (suffix_liftL T tk.l)) '' tk.M ∪
    liftRealSetW hF tp tk f fw t hl (liftParW hF tp tk f fw t hl).M)⟩

/-- ⭐One lift with arrow witnesses, along an edge whose parent is fully committed. -/
theorem lift_okW (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    {tp tk : GNodeSt σ} {k : Option VarSymb} {f : VarSymb → LEnt σ} {T : VarType} {a : Ann T}
    (t : Term σ (ctxOfE tk.l) T a) (hl : T.liftable = true) (hp : Theory.IsMCS tp.M)
    (ht : Theory.IsMCS tk.M) {fw : VarSymb → ℕ} (hd : FwdData tp tk k tp.l f fw) :
    Theory.IsMCS (liftParW hF tp tk f fw t hl).M ∧ GGrows tp (liftParW hF tp tk f fw t hl) ∧
      Theory.IsMCS (liftChildW hF tp tk f fw t hl).M ∧
      GGrows tk (liftChildW hF tp tk f fw t hl) ∧
      FwdData (liftParW hF tp tk f fw t hl) (liftChildW hF tp tk f fw t hl) k (.decl T :: tp.l)
        (gliftG f T tp.l.length (.inr ⟨tk.l, T, a, t⟩) (.free tk.l.length))
        (gextW fw T tp.l.length tk.l) := by
  obtain ⟨hO, hko⟩ := ModalSys.arrowWit_iff.mp hwa
  cases k with
  | some x =>
      obtain ⟨-, -, -, ha, -⟩ := hd
      exact absurd (hwa.symm.trans ha) (by decide)
  | none =>
      obtain ⟨_, _, hf, hw, htr⟩ := hd
      have hseed : liftSeedEW hF tp tk f fw t hl = liftSeedW hF hl hf hw t tk.M := by
        ext φ
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hf, hw, h⟩⟩
      obtain ⟨hS₁, hmcs₁⟩ := complete_spec (show Theory.Consistent
          (WFF.weaken (ctxOfE_fresh (l := tp.l) le_rfl).rf T '' tp.M ∪
            liftSeedEW hF tp tk f fw t hl) by
        rw [hseed]
        exact glift_consistentW hF hO hl hp ht hf hw htr t)
      have hreal := gliftRealise_consistentW hF hO hko hl ht hf hw t
        (M' := (liftParW hF tp tk f fw t hl).M) hmcs₁ (fun φ h => hS₁ (Or.inr (hseed ▸ h)))
        (realR_wits tp.l.length T tk.l) (realR_freshB tp.l.length T (.decl T.lr) tk.l)
      have hcons : Theory.Consistent
          (WFF.mono (ctxOfE_le_of_suffix (suffix_liftL T tk.l)) '' tk.M ∪
            liftRealSetW hF tp tk f fw t hl (liftParW hF tp tk f fw t hl).M) := by
        refine consistent_cast (ctxOfE_witsB tp.l.length T (.decl T.lr) tk.l).symm hreal
          fun φ' h' => ?_
        rcases h' with ⟨χ, hχ, rfl⟩ | ⟨hf', hw', ψ, hψ, rfl⟩
        · exact ⟨_, Or.inl ⟨χ, hχ, rfl⟩,
            mono_cast (ctxOfE_witsB tp.l.length T (.decl T.lr) tk.l).symm _ _ χ⟩
        · exact ⟨_, Or.inr ⟨ψ, hψ, rfl⟩, gliftArrowW_cast hF hO hko _ hf' hw' t ψ⟩
      obtain ⟨hS₂, hmcs₂⟩ := complete_spec hcons
      refine ⟨hmcs₁, ⟨⟨[.decl T], rfl⟩, fun φ hφ => hS₁ (Or.inl ⟨φ, hφ, rfl⟩)⟩, hmcs₂,
        ⟨suffix_liftL T tk.l, fun φ hφ => hS₂ (Or.inl ⟨φ, hφ, rfl⟩)⟩, List.suffix_refl _,
        kDecl_none _, entOk_gliftR hF (VarType.keepable_of_liftable hl) hf t,
        witOkE_gextWB _ hw, fun ψ hψ => ?_⟩
      rw [WFF.mono_refl] at hψ
      exact hS₂ (Or.inr ⟨hf, hw, ψ, hψ, rfl⟩)

open Classical in
/-- ⭐**Lift with arrow witnesses** (4d-C): as `liftE`, the parent and the child by `liftParW` and
    `liftChildW` — the child grows by the residual and the lifted root's witness roots, the edge's
    witness map with them (`gextW`). -/
noncomputable def liftEW (hF : ModalSys.Four = true) (N : GNetSt σ) : Node → LTerm σ → GNetSt σ
  | [], ⟨l, T, a, t⟩ =>
      if N.hb ∧ N.fcl [] = N.src.l then
        if h : l <:+ (N.st []).l then
          if hl : T.liftableR = true then
            ((N.withSrc (liftParW hF N.src (N.st []) (N.fmap []) (N.fwit [])
                (Term.mono (ctxOfE_le_of_suffix h) t) (VarType.liftable_of_R hl))).setSt []
              (liftChildW hF N.src (N.st []) (N.fmap []) (N.fwit [])
                (Term.mono (ctxOfE_le_of_suffix h) t) (VarType.liftable_of_R hl))).setFwd []
              (.decl T :: N.src.l)
              (gliftG (N.fmap []) T N.src.l.length
                (.inr ⟨(N.st []).l, T, a, Term.mono (ctxOfE_le_of_suffix h) t⟩)
                (.free (N.st []).l.length)) (gextW (N.fwit []) T N.src.l.length (N.st []).l)
          else N
        else N
      else N
  | c :: p, ⟨l, T, a, t⟩ =>
      if N.fcl (c :: p) = (N.st p).l then
        if h : l <:+ (N.st (c :: p)).l then
          if hl : T.liftable = true then
            if LiftAdm hF ⟨l, T, a, t⟩ ∧
                (ModalSys.Five = true → N.OriginAdm (c :: p) ⟨l, T, a, t⟩) then
              ((N.setSt p (liftParW hF (N.st p) (N.st (c :: p)) (N.fmap (c :: p))
                  (N.fwit (c :: p)) (Term.mono (ctxOfE_le_of_suffix h) t) hl)).setSt (c :: p)
                (liftChildW hF (N.st p) (N.st (c :: p)) (N.fmap (c :: p)) (N.fwit (c :: p))
                  (Term.mono (ctxOfE_le_of_suffix h) t) hl)).setFwd
                (c :: p) (.decl T :: (N.st p).l)
                (gliftG (N.fmap (c :: p)) T (N.st p).l.length
                  (.inr ⟨(N.st (c :: p)).l, T, a, Term.mono (ctxOfE_le_of_suffix h) t⟩)
                  (.free (N.st (c :: p)).l.length))
                (gextW (N.fwit (c :: p)) T (N.st p).l.length (N.st (c :: p)).l)
            else N
          else N
        else N
      else N

/-- ⭐**Lift**: `liftE` without arrow witnesses, `liftEW` with them. -/
noncomputable def lift (hF : ModalSys.Four = true) (N : GNetSt σ) (k : Node) (o : LTerm σ) :
    GNetSt σ :=
  if hw : ModalSys.arrowWit = false then
    haveI : ModalSys.NoArrowWit := ModalSys.noArrowWit_of hw
    N.liftE hF k o
  else N.liftEW hF k o

theorem lift_eq [ModalSys.NoArrowWit] (hF : ModalSys.Four = true) (N : GNetSt σ) (k : Node)
    (o : LTerm σ) : N.lift hF k o = N.liftE hF k o := by
  unfold lift
  rw [dif_pos ModalSys.arrowWit_false]

theorem lift_eqW (hF : ModalSys.Four = true) (N : GNetSt σ) (k : Node) (o : LTerm σ)
    (hw : ModalSys.arrowWit = true) : N.lift hF k o = N.liftEW hF k o := by
  unfold lift
  rw [dif_neg (by simp [hw])]

/-- ⭐Lifting with arrow witnesses preserves the invariants. -/
theorem Good.liftEW (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true) (hN : N.Good)
    {k : Node} (hk : N.Live k) (o : LTerm σ) : (N.liftEW hF k o).Good := by
  match k, o with
  | [], ⟨l, T, a, t⟩ =>
      simp only [GNetSt.liftEW]
      split_ifs with hcl h hl
      · obtain ⟨hb, hcl⟩ := hcl
        have hd := hN.hub hb
        rw [hcl] at hd
        obtain ⟨hmp, hgp, hmk, hgk, hfd⟩ :=
          lift_okW hF hwa (Term.mono (ctxOfE_le_of_suffix h) t) (VarType.liftable_of_R hl)
            (hN.srcMcs hb) (hN.mcs [] trivial) hd
        have hN₁ := hN.withSrc (fun _ => hgp) (fun _ => hmp)
        have hN₂ := hN₁.setSt (s := []) trivial hgk hmk
        refine hN₂.setHub hb ?_
        change FwdData _ ((GNetSt.setSt _ [] _).st []) none _ _ _
        rw [setSt_self]
        exact hfd
      all_goals exact hN
  | c :: p, ⟨l, T, a, t⟩ =>
      simp only [GNetSt.liftEW]
      split_ifs with hcl h hl hv
      · have hd := hN.fwd c p hk
        unfold FwdOk at hd
        rw [hcl] at hd
        obtain ⟨hmp, hgp, hmk, hgk, hfd⟩ :=
          lift_okW hF hwa (Term.mono (ctxOfE_le_of_suffix h) t) hl (hN.mcs p hk.1)
            (hN.mcs _ hk) hd
        have hN₁ := hN.setSt hk.1 hgp hmp
        have hk₁ : (N.setSt p (liftParW hF (N.st p) (N.st (c :: p)) (N.fmap (c :: p))
            (N.fwit (c :: p)) (Term.mono (ctxOfE_le_of_suffix h) t) hl)).Live (c :: p) :=
          (live_setSt _ _ _ _).mpr hk
        have hN₂ := hN₁.setSt hk₁ (by
          rw [setSt_ne _ _ (NetSt.ne_parent c p)]
          exact hgk) hmk
        refine hN₂.setFwd ?_
        change FwdData ((((N.setSt p _).setSt (c :: p) _)).st p)
          (((N.setSt p _).setSt (c :: p) _).st (c :: p)) _ _ _ _
        rw [setSt_ne _ _ (fun h => NetSt.ne_parent c p h.symm), setSt_self, setSt_self]
        exact hfd
      · exact hN
      · exact hN
      · exact hN
      · exact hN

theorem Good.lift (hF : ModalSys.Four = true) (hN : N.Good) {k : Node} (hk : N.Live k)
    (o : LTerm σ) : (N.lift hF k o).Good := by
  unfold GNetSt.lift
  split_ifs with hw
  · haveI : ModalSys.NoArrowWit := ModalSys.noArrowWit_of hw
    exact hN.liftE hF hk o
  · exact hN.liftEW hF (by simpa using hw) hk o

end GNetSt

end GArrow

end V12M
