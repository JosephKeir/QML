import QML.QML_v12m_OBBirth
import QML.QML_v12m_GNetOps

/-!
# QML v12m — the operations on OB's network (docs §12.86)

B's operations (`BNetOps`, `BNetChild`) on G's nodes, each preserving `OBNetSt.Good`:

* `setSt` (a node grows conservatively; every edge at it grows along, `OBFwdData.grow_tgt`/
  `grow_src`), `setFwd`, `setBack` (an edge recommitted);
* `obrealStep`: commit the source's next entry along an edge, a declaration by its fresh
  realisation at `A.bc` with its witnesses (`obrealise_consistentR`), a witness entry by nothing
  (`OBFwdData.wit`);
* ⭐`realF` (the parent's next entry, into a child) and ⭐`realB` (a child's next entry, into its
  parent): the same step, as B's are;
* ⭐`henk`: a Henkin witness at a node;
* ⭐`newChild`, ⭐`mkChild`: a new `□`-child for a failing up-local `□ψ` (`obBirth`).

Scope: weak B with `◇⁰` and `⇑` (`ModalSys.upOn`), which gives B on, T off and arrow witnesses
on; 4 off as an instance.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

theorem arrowWit_of_upOn (hU : ModalSys.upOn = true) : ModalSys.arrowWit = true :=
  ModalSys.arrowWit_iff.mpr ⟨ModalSys.Opt_of_upOn hU,
    ModalSys.keepOpt_false_of_noT (ModalSys.noT_of_upOn hU)⟩

namespace OBNetSt

variable {N : OBNetSt σ}

theorem live_of_nch {N N' : OBNetSt σ} (h : N'.nch = N.nch) : ∀ k, N'.Live k ↔ N.Live k
  | [] => Iff.rfl
  | c :: p => by
      change N'.Live p ∧ c < N'.nch p ↔ N.Live p ∧ c < N.nch p
      rw [live_of_nch h p, h]

/-! ## Growing one node, and recommitting one edge -/

/-- The network with node `s` in state `t`. -/
def setSt (N : OBNetSt σ) (s : Node) (t : GNodeSt σ) : OBNetSt σ :=
  { N with st := Function.update N.st s t }

theorem setSt_self (N : OBNetSt σ) (s : Node) (t : GNodeSt σ) : (N.setSt s t).st s = t := by
  unfold setSt
  exact Function.update_self s t N.st

theorem setSt_ne (N : OBNetSt σ) {s k : Node} (t : GNodeSt σ) (h : k ≠ s) :
    (N.setSt s t).st k = N.st k := by
  unfold setSt
  exact Function.update_of_ne h t N.st

theorem live_setSt (N : OBNetSt σ) (s : Node) (t : GNodeSt σ) (k : Node) :
    (N.setSt s t).Live k ↔ N.Live k :=
  live_of_nch (N := N) (N' := N.setSt s t) rfl k

/-- ⭐Growing one live node conservatively preserves the invariants. -/
theorem Good.setSt (hN : N.Good) {s : Node} {t : GNodeSt σ} (hs : N.Live s)
    (hg : GGrows (N.st s) t) (ht : Theory.IsMCS t.M) : (N.setSt s t).Good := by
  refine ⟨fun k hk => ?_, fun c p hk => ?_, fun c p hk => ?_⟩
  · rw [live_setSt] at hk
    by_cases hks : k = s
    · subst hks
      rw [setSt_self]
      exact ht
    · rw [setSt_ne _ _ hks]
      exact hN.mcs k hk
  · rw [live_setSt] at hk
    have hf := hN.fwd c p hk
    unfold FwdOk at hf ⊢
    change OBFwdData ((N.setSt s t).st p) ((N.setSt s t).st (c :: p)) _ _ _
    by_cases hkp : (c :: p : Node) = s
    · subst hkp
      rw [setSt_ne _ _ (fun h => NetSt.ne_parent c p h.symm), setSt_self]
      exact hf.grow_tgt hg
    · rw [setSt_ne _ _ hkp]
      by_cases hps : p = s
      · subst hps
        rw [setSt_self]
        exact hf.grow_src (hN.mcs p hk.1) ht hg
      · rw [setSt_ne _ _ hps]
        exact hf
  · rw [live_setSt] at hk
    have hb := hN.back c p hk
    unfold BackOk at hb ⊢
    change OBFwdData ((N.setSt s t).st (c :: p)) ((N.setSt s t).st p) _ _ _
    by_cases hkp : (c :: p : Node) = s
    · subst hkp
      rw [setSt_ne _ _ (fun h => NetSt.ne_parent c p h.symm), setSt_self]
      exact hb.grow_src (hN.mcs _ hk) ht hg
    · rw [setSt_ne _ _ hkp]
      by_cases hps : p = s
      · subst hps
        rw [setSt_self]
        exact hb.grow_tgt hg
      · rw [setSt_ne _ _ hps]
        exact hb

/-- The network with the forward edge into `k` recommitted. -/
def setFwd (N : OBNetSt σ) (k : Node) (cl : List Entry) (f : VarSymb → LEnt σ)
    (fw : VarSymb → ℕ) : OBNetSt σ :=
  { N with fcl := Function.update N.fcl k cl, fmap := Function.update N.fmap k f,
           fwit := Function.update N.fwit k fw }

/-- The network with the back edge out of `k` recommitted. -/
def setBack (N : OBNetSt σ) (k : Node) (cl : List Entry) (f : VarSymb → LEnt σ)
    (fw : VarSymb → ℕ) : OBNetSt σ :=
  { N with bcl := Function.update N.bcl k cl, bmap := Function.update N.bmap k f,
           bwit := Function.update N.bwit k fw }

theorem live_setFwd (N : OBNetSt σ) (k : Node) (cl : List Entry) (f : VarSymb → LEnt σ)
    (fw : VarSymb → ℕ) (k' : Node) : (N.setFwd k cl f fw).Live k' ↔ N.Live k' :=
  live_of_nch (N := N) (N' := N.setFwd k cl f fw) rfl k'

theorem live_setBack (N : OBNetSt σ) (k : Node) (cl : List Entry) (f : VarSymb → LEnt σ)
    (fw : VarSymb → ℕ) (k' : Node) : (N.setBack k cl f fw).Live k' ↔ N.Live k' :=
  live_of_nch (N := N) (N' := N.setBack k cl f fw) rfl k'

/-- Recommitting a forward edge with good data preserves the invariants. -/
theorem Good.setFwd (hN : N.Good) {c : ℕ} {p : Node} {cl : List Entry}
    {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ}
    (hd : OBFwdData (N.st p) (N.st (c :: p)) cl f fw) : (N.setFwd (c :: p) cl f fw).Good := by
  refine ⟨fun s hs => hN.mcs s ((live_setFwd _ _ _ _ _ s).mp hs), fun c' p' hk' => ?_,
    fun c' p' hk' => hN.back c' p' ((live_setFwd _ _ _ _ _ _).mp hk')⟩
  rw [live_setFwd] at hk'
  by_cases he : (c' :: p' : Node) = c :: p
  · obtain ⟨rfl, rfl⟩ := List.cons.inj he.symm
    change OBFwdData (N.st p) (N.st (c :: p)) (Function.update N.fcl (c :: p) cl (c :: p))
      (Function.update N.fmap (c :: p) f (c :: p)) (Function.update N.fwit (c :: p) fw (c :: p))
    simp only [Function.update_self]
    exact hd
  · have := hN.fwd c' p' hk'
    change OBFwdData (N.st p') (N.st (c' :: p')) (Function.update N.fcl (c :: p) cl (c' :: p'))
      (Function.update N.fmap (c :: p) f (c' :: p'))
      (Function.update N.fwit (c :: p) fw (c' :: p'))
    simp only [Function.update_of_ne he]
    exact this

/-- Recommitting a back edge with good data preserves the invariants. -/
theorem Good.setBack (hN : N.Good) {c : ℕ} {p : Node} {cl : List Entry}
    {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ}
    (hd : OBFwdData (N.st (c :: p)) (N.st p) cl f fw) : (N.setBack (c :: p) cl f fw).Good := by
  refine ⟨fun s hs => hN.mcs s ((live_setBack _ _ _ _ _ s).mp hs),
    fun c' p' hk' => hN.fwd c' p' ((live_setBack _ _ _ _ _ _).mp hk'), fun c' p' hk' => ?_⟩
  rw [live_setBack] at hk'
  by_cases he : (c' :: p' : Node) = c :: p
  · obtain ⟨rfl, rfl⟩ := List.cons.inj he.symm
    change OBFwdData (N.st (c :: p)) (N.st p) (Function.update N.bcl (c :: p) cl (c :: p))
      (Function.update N.bmap (c :: p) f (c :: p)) (Function.update N.bwit (c :: p) fw (c :: p))
    simp only [Function.update_self]
    exact hd
  · have := hN.back c' p' hk'
    change OBFwdData (N.st (c' :: p')) (N.st p') (Function.update N.bcl (c :: p) cl (c' :: p'))
      (Function.update N.bmap (c :: p) f (c' :: p'))
      (Function.update N.bwit (c :: p) fw (c' :: p'))
    simp only [Function.update_of_ne he]
    exact this

end OBNetSt

/-! ## One realisation step along an edge -/

/-- The target grown by committing the source's next entry: a declaration by its fresh
    realisation at `A.bc` with its witnesses (`realEB`, `obrealSetW`), a witness entry by
    nothing. -/
noncomputable def obrealStep [ModalSys.FourFalse] (ts tt : GNodeSt σ) (cl : List Entry)
    (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) : GNodeSt σ :=
  match nextE ts.l cl with
  | .decl A => ⟨realEB A tt.l,
      complete (WFF.mono (ctxOfE_le_of_suffix (suffix_realEB A tt.l)) '' tt.M ∪
        obrealSetW ts tt cl f fw A)⟩
  | .wit _ => tt

/-- The edge's item map after committing the source's next entry. -/
def obrealMap (ts tt : GNodeSt σ) (cl : List Entry) (f : VarSymb → LEnt σ) : VarSymb → LEnt σ :=
  match nextE ts.l cl with
  | .decl _ => obextF f cl.length tt.l.length
  | .wit _ => f

/-- The edge's witness map after committing the source's next entry. -/
def obrealWit (ts tt : GNodeSt σ) (cl : List Entry) (fw : VarSymb → ℕ) : VarSymb → ℕ :=
  match nextE ts.l cl with
  | .decl A => gextW fw A cl.length tt.l
  | .wit _ => fw

/-- ⭐**One realisation step along an OB edge**: the grown target is maximal consistent, grows
    the old one, and the edge with the next entry committed is good. -/
theorem obrealStep_ok [ModalSys.FourFalse] (hwa : ModalSys.arrowWit = true) {ts tt : GNodeSt σ}
    {cl : List Entry} {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ} (hs : Theory.IsMCS ts.M)
    (ht : Theory.IsMCS tt.M) (hd : OBFwdData ts tt cl f fw) (hlt : cl.length < ts.l.length) :
    Theory.IsMCS (obrealStep ts tt cl f fw).M ∧ GGrows tt (obrealStep ts tt cl f fw) ∧
      OBFwdData ts (obrealStep ts tt cl f fw) (nextE ts.l cl :: cl) (obrealMap ts tt cl f)
        (obrealWit ts tt cl fw) := by
  have hsuf' := suffix_nextE hd.1 hlt
  unfold obrealStep obrealMap obrealWit
  cases he : nextE ts.l cl with
  | wit X =>
      rw [he] at hsuf'
      exact ⟨ht, GGrows.refl tt, hd.wit hsuf'⟩
  | decl A =>
      rw [he] at hsuf'
      obtain ⟨hsuf, hf, hw, htr⟩ := hd
      have hle : (ctxOfD (.decl A :: cl)).Le (ctxOfE ts.l) := ctxOfD_le_of_suffix hsuf'
      obtain ⟨hS, hmcs⟩ := complete_spec (obrealise_consistentR hwa hs ht hle hf hw htr)
      exact ⟨hmcs, ⟨suffix_realEB _ _, fun φ hφ => hS (Or.inl ⟨φ, hφ, rfl⟩)⟩, hsuf',
        entOk_obextR hf, witOkE_obextW hw,
        fun ψ hψu hψ => hS (Or.inr ⟨hle, hf, hw, ψ, hψu, hψ, rfl⟩)⟩

namespace OBNetSt

variable {N : OBNetSt σ}

/-! ## Realising forward and back -/

/-- ⭐Commit the parent's next entry along the forward edge into `k`. -/
noncomputable def realF [ModalSys.FourFalse] (N : OBNetSt σ) : Node → OBNetSt σ
  | [] => N
  | c :: p =>
      if (N.fcl (c :: p)).length < (N.st p).l.length then
        (N.setSt (c :: p) (obrealStep (N.st p) (N.st (c :: p)) (N.fcl (c :: p))
          (N.fmap (c :: p)) (N.fwit (c :: p)))).setFwd (c :: p)
          (nextE (N.st p).l (N.fcl (c :: p)) :: N.fcl (c :: p))
          (obrealMap (N.st p) (N.st (c :: p)) (N.fcl (c :: p)) (N.fmap (c :: p)))
          (obrealWit (N.st p) (N.st (c :: p)) (N.fcl (c :: p)) (N.fwit (c :: p)))
      else N

/-- ⭐Realising forward preserves the invariants. -/
theorem Good.realF [ModalSys.FourFalse] (hwa : ModalSys.arrowWit = true) (hN : N.Good)
    {k : Node} (hk : N.Live k) : (N.realF k).Good := by
  match k with
  | [] => exact hN
  | c :: p =>
      simp only [OBNetSt.realF]
      split_ifs with hlt
      · obtain ⟨hmcs, hg, hfd⟩ :=
          obrealStep_ok hwa (hN.mcs p hk.1) (hN.mcs _ hk) (hN.fwd c p hk) hlt
        refine (hN.setSt hk hg hmcs).setFwd ?_
        rw [setSt_ne _ _ (fun h => NetSt.ne_parent c p h.symm), setSt_self]
        exact hfd
      · exact hN

/-- ⭐Commit the child `k`'s next entry along its back edge into its parent. -/
noncomputable def realB [ModalSys.FourFalse] (N : OBNetSt σ) : Node → OBNetSt σ
  | [] => N
  | c :: p =>
      if (N.bcl (c :: p)).length < (N.st (c :: p)).l.length then
        (N.setSt p (obrealStep (N.st (c :: p)) (N.st p) (N.bcl (c :: p))
          (N.bmap (c :: p)) (N.bwit (c :: p)))).setBack (c :: p)
          (nextE (N.st (c :: p)).l (N.bcl (c :: p)) :: N.bcl (c :: p))
          (obrealMap (N.st (c :: p)) (N.st p) (N.bcl (c :: p)) (N.bmap (c :: p)))
          (obrealWit (N.st (c :: p)) (N.st p) (N.bcl (c :: p)) (N.bwit (c :: p)))
      else N

/-- ⭐Realising back preserves the invariants. -/
theorem Good.realB [ModalSys.FourFalse] (hwa : ModalSys.arrowWit = true) (hN : N.Good)
    {k : Node} (hk : N.Live k) : (N.realB k).Good := by
  match k with
  | [] => exact hN
  | c :: p =>
      simp only [OBNetSt.realB]
      split_ifs with hlt
      · obtain ⟨hmcs, hg, hbd⟩ :=
          obrealStep_ok hwa (hN.mcs _ hk) (hN.mcs p hk.1) (hN.back c p hk) hlt
        refine (hN.setSt hk.1 hg hmcs).setBack ?_
        rw [setSt_ne _ _ (NetSt.ne_parent c p), setSt_self]
        exact hbd
      · exact hN

/-! ## Henkin witnesses -/

/-- The existential an obligation asks a witness for: `∃A.ψ` itself, or `∃A.¬ψ` for a failing
    `∀A.ψ`. -/
def exBody {Γ : Ctx} : WFF σ Γ 0 → Option (Σ A : VarType, WFF σ (Γ.insert (.bnd 0) A) 1)
  | .ex A ψ => some ⟨A, ψ⟩
  | .imp (.all A ψ) .bot => some ⟨A, ψ.neg⟩
  | _ => none

/-- A formula of a maximal consistent theory derives the existential it asks a witness for. -/
theorem exBody_derives {Γ : Ctx} [Γ.Presented] {M : Set (WFF σ Γ 0)} {φ : WFF σ Γ 0}
    {A : VarType} {χ : WFF σ (Γ.insert (.bnd 0) A) 1} (he : exBody φ = some ⟨A, χ⟩)
    (hφ : φ ∈ M) : Theory.Derives M (.ex A χ) := by
  unfold exBody at he
  split at he
  · cases he
    exact Theory.Derives.of_mem hφ
  · cases he
    exact ⟨[_], fun x hx => by rw [List.mem_singleton.mp hx]; exact hφ,
      ⟨Proof.exNeg_of_negAll _⟩⟩
  · cases he

open Classical in
/-- ⭐A Henkin witness for an existential, or a counter-instance for a failing universal, of the
    node `s`'s theory — given as a formula over an earlier list of its entries. -/
noncomputable def henk (N : OBNetSt σ) (s : Node) :
    (Σ l : List Entry, WFF σ (ctxOfE l) 0) → OBNetSt σ
  | ⟨l, φ⟩ =>
      if h : l <:+ (N.st s).l then
        if WFF.mono (ctxOfE_le_of_suffix h) φ ∈ (N.st s).M then
          match exBody (WFF.mono (ctxOfE_le_of_suffix h) φ) with
          | some ⟨A, χ⟩ =>
              N.setSt s ⟨.decl A :: (N.st s).l, complete
                (WFF.mono (ctxOfE_le_append [.decl A] (N.st s).l) '' (N.st s).M ∪
                  {WFF.openFree (N.st s).l.length (ctxOfE_fresh le_rfl) Ctx.NoSlots.slots χ})⟩
          | none => N
        else N
      else N

/-- ⭐Henkin witnesses preserve the invariants. -/
theorem Good.henk (hN : N.Good) {s : Node} (hs : N.Live s)
    (o : Σ l : List Entry, WFF σ (ctxOfE l) 0) : (N.henk s o).Good := by
  obtain ⟨l, φ⟩ := o
  simp only [OBNetSt.henk]
  split_ifs with h hm
  · split
    · rename_i A χ he
      obtain ⟨h₁, h₂⟩ := GNetSt.henk_growE (hN.mcs s hs) (exBody_derives he hm)
      exact hN.setSt hs h₂ h₁
    · exact hN
  · exact hN
  · exact hN

/-! ## A new child -/

/-- ⭐The network with a new child of `s` in state `t`: all of `s`'s entries committed forward by
    `f`, `fw`; nothing yet committed back. -/
def newChild (N : OBNetSt σ) (s : Node) (t : GNodeSt σ) (f : VarSymb → LEnt σ)
    (fw : VarSymb → ℕ) : OBNetSt σ where
  st := Function.update N.st (N.nch s :: s) t
  nch := Function.update (Function.update N.nch s (N.nch s + 1)) (N.nch s :: s) 0
  fcl := Function.update N.fcl (N.nch s :: s) (N.st s).l
  fmap := Function.update N.fmap (N.nch s :: s) f
  fwit := Function.update N.fwit (N.nch s :: s) fw
  bcl := Function.update N.bcl (N.nch s :: s) []
  bmap := Function.update N.bmap (N.nch s :: s) fun _ => .inl (.root (.free 0))
  bwit := Function.update N.bwit (N.nch s :: s) fun _ => 0

theorem not_live_new {N : OBNetSt σ} (s : Node) : ¬ N.Live (N.nch s :: s) :=
  fun h => lt_irrefl _ h.2

theorem not_live_below_new {N : OBNetSt σ} (s : Node) (d : ℕ) :
    ¬ N.Live (d :: N.nch s :: s) := fun h => not_live_new s h.1

/-- The live nodes after adding a child: the old ones and the new one. -/
theorem live_newChild {N : OBNetSt σ} {s : Node} (hs : N.Live s) (t : GNodeSt σ)
    (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) :
    ∀ k, (N.newChild s t f fw).Live k ↔ N.Live k ∨ k = N.nch s :: s
  | [] => by simp [Live]
  | d :: p => by
      have ih := live_newChild hs t f fw p
      change (N.newChild s t f fw).Live p ∧ d < (N.newChild s t f fw).nch p ↔ _
      by_cases hpk : p = N.nch s :: s
      · subst hpk
        have e : (N.newChild s t f fw).nch (N.nch s :: s) = 0 := Function.update_self _ _ _
        rw [e]
        simp only [Nat.not_lt_zero, and_false, false_iff, not_or]
        exact ⟨not_live_below_new s d, fun h => by
          have := congrArg List.length h
          simp at this⟩
      · have hnch : (N.newChild s t f fw).nch p = Function.update N.nch s (N.nch s + 1) p :=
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

/-- ⭐A new child with a good forward edge and a good back edge keeps the invariants. -/
theorem Good.newChild (hN : N.Good) {s : Node} (hs : N.Live s) {t : GNodeSt σ}
    {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ} (ht : Theory.IsMCS t.M)
    (hf : OBFwdData (N.st s) t (N.st s).l f fw)
    (hb : OBFwdData t (N.st s) [] (fun _ => .inl (.root (.free 0))) fun _ => 0) :
    (N.newChild s t f fw).Good := by
  have hks : (N.nch s :: s : Node) ≠ s := NetSt.ne_parent _ s
  have hold : ∀ k, N.Live k → k ≠ N.nch s :: s := fun k hk h => not_live_new s (h ▸ hk)
  refine ⟨fun k hk => ?_, fun c p hk => ?_, fun c p hk => ?_⟩
  · rcases (live_newChild hs t f fw k).mp hk with hk | rfl
    · change Theory.IsMCS (Function.update N.st _ t k).M
      rw [Function.update_of_ne (hold k hk)]
      exact hN.mcs k hk
    · change Theory.IsMCS (Function.update N.st _ t _).M
      rw [Function.update_self]
      exact ht
  · rcases (live_newChild hs t f fw _).mp hk with hk | he
    · have hne := hold _ hk
      have hpne := hold p hk.1
      have := hN.fwd c p hk
      unfold FwdOk at this ⊢
      change OBFwdData (Function.update N.st _ t p) (Function.update N.st _ t (c :: p))
        (Function.update N.fcl _ (N.st s).l (c :: p)) (Function.update N.fmap _ f (c :: p))
        (Function.update N.fwit _ fw (c :: p))
      simp only [Function.update_of_ne hne, Function.update_of_ne hpne]
      exact this
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he
      unfold FwdOk
      change OBFwdData (Function.update N.st _ t p) (Function.update N.st _ t (N.nch p :: p))
        (Function.update N.fcl _ (N.st p).l _) (Function.update N.fmap _ f _)
        (Function.update N.fwit _ fw _)
      simp only [Function.update_self, Function.update_of_ne hks.symm]
      exact hf
  · rcases (live_newChild hs t f fw _).mp hk with hk | he
    · have hne := hold _ hk
      have hpne := hold p hk.1
      have := hN.back c p hk
      unfold BackOk at this ⊢
      change OBFwdData (Function.update N.st _ t (c :: p)) (Function.update N.st _ t p)
        (Function.update N.bcl _ [] (c :: p)) (Function.update N.bmap _ _ (c :: p))
        (Function.update N.bwit _ _ (c :: p))
      simp only [Function.update_of_ne hne, Function.update_of_ne hpne]
      exact this
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he
      unfold BackOk
      change OBFwdData (Function.update N.st _ t (N.nch p :: p)) (Function.update N.st _ t p)
        (Function.update N.bcl _ [] _) (Function.update N.bmap _ _ _)
        (Function.update N.bwit _ _ _)
      simp only [Function.update_self, Function.update_of_ne hks.symm]
      exact hb

/-- The necessity an obligation asks a child for, when it is up-local. -/
def boxBody {Γ : Ctx} : WFF σ Γ 0 → Option (WFF σ Γ.boxIn 0)
  | .box ψ => if ψ.upReach = 0 then some ψ else none
  | _ => none

theorem boxBody_spec {Γ : Ctx} {φ : WFF σ Γ 0} {ψ : WFF σ Γ.boxIn 0} (h : boxBody φ = some ψ) :
    φ = .box ψ ∧ ψ.upReach = 0 := by
  unfold boxBody at h
  split at h
  · split_ifs at h with hu
    cases h
    exact ⟨rfl, hu⟩
  · cases h

open Classical in
/-- ⭐**A new child for a failing up-local `□ψ`** of the node `s`'s theory — given as a formula over
    an earlier list of its entries.  (A `◇_x` obligation goes through `◇⁰_x` and a `□`-child, as
    in OA, §12.80; obligations with escaping `⇑` through the normal form's links, §12.82.) -/
noncomputable def mkChild [ModalSys.FourFalse] (N : OBNetSt σ) (s : Node) :
    (Σ l : List Entry, WFF σ (ctxOfE l) 0) → OBNetSt σ
  | ⟨l, φ⟩ =>
      if h : l <:+ (N.st s).l then
        match boxBody (WFF.mono (ctxOfE_le_of_suffix h) φ) with
        | some ψ =>
            if WFF.box ψ ∈ (N.st s).M then N else
              N.newChild s ⟨childEB (N.st s).l, complete (obSeed (N.st s).l (N.st s).M ψ.neg)⟩
                (ofRen obChildF) (birthWit (N.st s).l)
        | none => N
      else N

/-- ⭐**Creating a child preserves the invariants** — using weak B for the back edge. -/
theorem Good.mkChild [ModalSys.FourFalse] (hU : ModalSys.upOn = true) (hN : N.Good) {s : Node}
    (hs : N.Live s) (o : Σ l : List Entry, WFF σ (ctxOfE l) 0) : (N.mkChild s o).Good := by
  obtain ⟨l, φ⟩ := o
  simp only [OBNetSt.mkChild]
  split_ifs with h
  · split
    · rename_i ψ hψ
      have hψu := (boxBody_spec hψ).2
      split_ifs with hmem
      · exact hN
      · have hM := hN.mcs s hs
        have hneg : (WFF.neg ψ).upReach = 0 := by
          change max ψ.upReach 0 = 0
          rw [hψu]
          rfl
        obtain ⟨hmcs, -, hf, hb⟩ := obBirth (ModalSys.B_of_upOn hU) (ModalSys.noT_of_upOn hU) hM
          hneg (GNetSt.kDia_neg_of_not_box hM hmem)
        exact hN.newChild hs hmcs hf (hb _ _)
    · exact hN
  · exact hN

end OBNetSt

end OBArrow

end V12M
