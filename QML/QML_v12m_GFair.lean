import QML.QML_v12m_GNetOps
import QML.QML_v12m_BNetChain

/-!
# QML v12m — the growing tree: the chain and its fairness

As B's `BNetMono`, `BNetChain` and `BFair`, for the growing tree.

* `Ext N N'`: every live node of `N` stays live in `N'`, its world grows, its kind is kept, and
  its edge's commitments only extend, keeping the images of the items already committed.
* The operations (`GOp`): a Henkin step or a child at a node, realising forward along an edge,
  and ⭐a **lift** of an address of a child along its edge.  A lift first catches the edge up
  (`catchUp`: realise forward until the parent is fully committed), then lifts (`GNetSt.lift`),
  as paper check 1 has it: the parent's other edges and its Henkin steps may grow it at any time,
  so the catching up belongs to the operation.
* `gnet`: the chain under a fair schedule, each network good (`good_gnet`) and extending the
  earlier ones (`ext_gnet`).
* ⭐`GFairChain`: what the limit needs — every variable of a parent is eventually committed
  (`fwd_total`), every existential and failing universal witnessed (`henk_ex`, `henk_negAll`),
  every failing `□φ` and true `◇_x φ` given a child (`child_box`, `child_dia`), and every
  liftable address of a child lifted (`lift_total`).  `fairChain` is the chain's.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature}

deriving instance Countable for BArrow.Entry

/-- An obligation: a formula over a list of a node's entries. -/
abbrev OblE (σ : Signature) := Σ l : List Entry, WFF σ (ctxOfE l) 0

namespace GNetSt

/-! ## Extension -/

/-- ⭐`N'` extends `N`. -/
structure Ext (N N' : GNetSt σ) : Prop where
  live : ∀ k, N.Live k → N'.Live k
  grows : ∀ k, N.Live k → GGrows (N.st k) (N'.st k)
  kind : ∀ k, N.Live k → N'.kind k = N.kind k
  fcl : ∀ k, N.Live k → N.fcl k <:+ N'.fcl k
  fmap : ∀ k, N.Live k → ∀ v T, (ctxOfE (N.fcl k)).kView (N.kind k) v = some T →
    N'.fmap k v = N.fmap k v
  lp : N'.lp = N.lp
  src : N.hb → GGrows N.src N'.src
  hb : N'.hb = N.hb
  /-- The edge's witness map is kept on its committed view's witnesses. -/
  fwit : ∀ k, N.Live k → ∀ y X, (ctxOfE (N.fcl k)).boxIn.wit y = some X →
    N'.fwit k y = N.fwit k y

theorem Ext.refl (N : GNetSt σ) : Ext N N :=
  ⟨fun _ h => h, fun _ _ => GGrows.refl _, fun _ _ => rfl, fun _ _ => List.suffix_refl _,
    fun _ _ _ _ _ => rfl, rfl, fun _ => GGrows.refl _, rfl, fun _ _ _ _ _ => rfl⟩

theorem Ext.trans {N N' N'' : GNetSt σ} (h₁ : Ext N N') (h₂ : Ext N' N'') : Ext N N'' where
  live k hk := h₂.live k (h₁.live k hk)
  grows k hk := (h₁.grows k hk).trans (h₂.grows k (h₁.live k hk))
  kind k hk := (h₂.kind k (h₁.live k hk)).trans (h₁.kind k hk)
  fcl k hk := (h₁.fcl k hk).trans (h₂.fcl k (h₁.live k hk))
  fmap k hk v T hv := by
    refine (h₂.fmap k (h₁.live k hk) v T ?_).trans (h₁.fmap k hk v T hv)
    rw [h₁.kind k hk]
    exact ((ctxOfE_le_of_suffix (h₁.fcl k hk)).kView _) v T hv
  lp := h₂.lp.trans h₁.lp
  src h := (h₁.src h).trans (h₂.src (by rw [h₁.hb]; exact h))
  hb := h₂.hb.trans h₁.hb
  fwit k hk y X hy :=
    (h₂.fwit k (h₁.live k hk) y X ((ctxOfE_le_of_suffix (h₁.fcl k hk)).boxIn.wit y X hy)).trans
      (h₁.fwit k hk y X hy)

theorem Ext.setSt {N : GNetSt σ} {s : Node} {t : GNodeSt σ} (hg : GGrows (N.st s) t) :
    Ext N (N.setSt s t) where
  live k hk := (live_setSt N s t k).mpr hk
  grows k _ := by
    by_cases hks : k = s
    · subst hks
      rw [setSt_self]
      exact hg
    · rw [setSt_ne _ _ hks]
      exact GGrows.refl _
  kind _ _ := rfl
  fcl _ _ := List.suffix_refl _
  fmap _ _ _ _ _ := rfl
  lp := rfl
  src _ := GGrows.refl _
  hb := rfl
  fwit _ _ _ _ _ := rfl

/-- The items of a committed view have older roots than the next variable. -/
theorem kView_rt_lt {cl : List Entry} {k : Option VarSymb} {u : VarSymb} {s : Step}
    {T : VarType} (h : (ctxOfE cl).kView k (.step u s) = some T) (hkk : KindOk k := by kok) :
    ¬ u.rt = .free cl.length := by
  obtain ⟨u', s', e, -, U, hU⟩ := kView_item h hkk
  cases e
  obtain ⟨r, hr, hlt, -⟩ := ref_rtE hU
  rw [hr]
  exact fun h => by cases h; omega

/-- Committing the next entry keeps the map on the old view. -/
theorem grealMap_old {ts tt : GNodeSt σ} {cl : List Entry} {f : VarSymb → LEnt σ}
    {k : Option VarSymb} {v : VarSymb} {T : VarType} (hv : (ctxOfE cl).kView k v = some T)
    (hkk : KindOk k) : grealMap ts tt cl f v = f v := by
  obtain ⟨u, s, rfl, -, -⟩ := kView_item hv hkk
  cases he : nextE ts.l cl with
  | decl A => rw [grealMap_decl he]; exact gextF_old (kView_rt_lt hv hkk) s
  | wit X => rw [grealMap_wit he]

theorem gloopMap_old [ModalSys.NoArrowWit] {t : GNodeSt σ} {cl : List Entry} {f : VarSymb → LEnt σ}
    {k : Option VarSymb} {v : VarSymb} {T : VarType} (hv : (ctxOfE cl).kView k v = some T)
    (hkk : KindOk k) :
    gloopMap t cl f v = f v := by
  obtain ⟨u, s, rfl, -, -⟩ := kView_item hv hkk
  cases he : nextE t.l cl with
  | decl A => rw [gloopMap_decl he]; exact gloopF_old (kView_rt_lt hv hkk) s
  | wit X => rw [gloopMap_wit he]

/-- Recommitting an edge to an extension of its map extends. -/
theorem Ext.setFwd {N : GNetSt σ} {k : Node} {e : Entry} {f : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ}
    (hf : ∀ v T, (ctxOfE (N.fcl k)).kView (N.kind k) v = some T → f v = N.fmap k v)
    (hfw : ∀ y X, (ctxOfE (N.fcl k)).boxIn.wit y = some X → fw y = N.fwit k y := by
      intro _ _ _; rfl) :
    Ext N (N.setFwd k (e :: N.fcl k) f fw) where
  live k' hk := (live_setFwd _ _ _ _ _ k').mpr hk
  grows _ _ := GGrows.refl _
  kind _ _ := rfl
  fcl k' _ := by
    by_cases h : k' = k
    · subst h
      change N.fcl k' <:+ Function.update N.fcl k' _ k'
      rw [Function.update_self]
      exact List.suffix_cons _ _
    · change N.fcl k' <:+ Function.update N.fcl k _ k'
      rw [Function.update_of_ne h]
  fmap k' _ v T hv := by
    by_cases h : k' = k
    · subst h
      change Function.update N.fmap k' _ k' v = _
      rw [Function.update_self]
      exact hf v T hv
    · change Function.update N.fmap k _ k' v = _
      rw [Function.update_of_ne h]
  lp := rfl
  src _ := GGrows.refl _
  hb := rfl
  fwit k' _ y X hy := by
    by_cases h : k' = k
    · subst h
      change Function.update N.fwit k' _ k' y = _
      rw [Function.update_self]
      exact hfw y X hy
    · change Function.update N.fwit k _ k' y = _
      rw [Function.update_of_ne h]

theorem Ext.newChild {N : GNetSt σ} {s : Node} (hs : N.Live s) (kd : Option VarSymb)
    (t : GNodeSt σ) (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) :
    Ext N (N.newChild s kd t f fw) := by
  have hold : ∀ k, N.Live k → k ≠ N.nch s :: s := fun k hk h => not_live_new s (h ▸ hk)
  refine ⟨fun k hk => (live_newChild hs kd t f fw k).mpr (Or.inl hk), fun k hk => ?_,
    fun k hk => ?_, fun k hk => ?_, fun k hk v _ _ => ?_, rfl, fun _ => GGrows.refl _, rfl,
    fun k hk y _ _ => ?_⟩
  · change GGrows (N.st k) (Function.update N.st _ t k)
    rw [Function.update_of_ne (hold k hk)]
    exact GGrows.refl _
  · exact Function.update_of_ne (hold k hk) _ _
  · change N.fcl k <:+ Function.update N.fcl _ _ k
    rw [Function.update_of_ne (hold k hk)]
  · change Function.update N.fmap _ _ k v = _
    rw [Function.update_of_ne (hold k hk)]
  · change Function.update N.fwit _ _ k y = _
    rw [Function.update_of_ne (hold k hk)]

/-- Committing the next entry keeps the witness map on the old view's witnesses. -/
theorem grealWit_old {ts tt : GNodeSt σ} {cl : List Entry} {fw : VarSymb → ℕ} {y : VarSymb}
    {X : VarType} (hy : (ctxOfE cl).boxIn.wit y = some X) : grealWit ts tt cl fw y = fw y := by
  cases he : nextE ts.l cl with
  | wit X => rw [grealWit_wit he]
  | decl A =>
      rw [grealWit_decl he]
      obtain ⟨r, hr, hlt, -⟩ := ref_rtE (Ctx.boxIn_wit.mp hy).2.2
      refine if_neg ?_
      rw [hr]
      exact fun h => by cases h; omega

/-! ## Each operation extends -/

theorem Ext.realF
    (hF : ModalSys.Four = true) {N : GNetSt σ} (hN : N.Good) {k : Node}
    (hk : N.Live k) : Ext N (N.realF hF k) := by
  match k with
  | [] =>
      simp only [GNetSt.realF]
      split_ifs with h hw h'
      · obtain ⟨hl, hlt⟩ := h
        haveI : ModalSys.NoArrowWit := ModalSys.noArrowWit_of hw
        obtain ⟨-, hV, hS, hT⟩ := hN.flags hl
        obtain ⟨_, hg, _⟩ := gloopStep_ok hF hV hS hT (hN.mcs [] trivial) (hN.loop hl) hlt
        refine (Ext.setSt hg).trans (Ext.setFwd fun v T hv => ?_)
        exact gloopMap_old hv (hN.kindOk [] trivial)
      · exact Ext.refl N
      · obtain ⟨hb, hlt⟩ := h'
        obtain ⟨_, hg, _⟩ :=
          grealStep_ok hF (hN.srcMcs hb) (hN.mcs [] trivial) (hN.hub hb) hlt
        refine (Ext.setSt hg).trans (Ext.setFwd (fun v T hv => ?_)
          (hfw := fun y X hy => grealWit_old hy))
        exact grealMap_old hv (hN.kindOk [] trivial)
      · exact Ext.refl N
  | c :: p =>
      simp only [GNetSt.realF]
      split_ifs with hlt
      · obtain ⟨_, hg, _⟩ := grealStep_ok hF (hN.mcs p hk.1) (hN.mcs _ hk) (hN.fwd c p hk) hlt
        refine (Ext.setSt hg).trans (Ext.setFwd (fun v T hv => ?_)
          (hfw := fun y X hy => grealWit_old hy))
        exact grealMap_old hv (hN.kindOk _ hk)
      · exact Ext.refl N

theorem Ext.henk {N : GNetSt σ} (hN : N.Good) {s : Node} (hs : N.Live s) (o : OblE σ) :
    Ext N (N.henk s o) := by
  obtain ⟨l, φ⟩ := o
  simp only [GNetSt.henk]
  split_ifs with h
  · have hM := hN.mcs s hs
    match φ with
    | .ex A ψ =>
        simp only
        split_ifs with hmem
        · exact Ext.setSt (henk_growE hM (Theory.Derives.of_mem hmem)).2
        · exact Ext.refl N
    | .imp (.all A ψ) .bot =>
        simp only
        split_ifs with hmem
        · have hex : Theory.Derives (N.st s).M
              (.ex A (WFF.mono ((ctxOfE_le_of_suffix h).insert _ A) ψ).neg) :=
            ⟨[_], fun x hx => by rw [List.mem_singleton.mp hx]; exact hmem,
              ⟨Proof.exNeg_of_negAll _⟩⟩
          exact Ext.setSt (henk_growE hM hex).2
        · exact Ext.refl N
    | .atom _ => exact Ext.refl N
    | .eq _ _ => exact Ext.refl N
    | .top => exact Ext.refl N
    | .bot => exact Ext.refl N
    | .and _ _ => exact Ext.refl N
    | .or _ _ => exact Ext.refl N
    | .imp (.atom _) _ => exact Ext.refl N
    | .imp (.eq _ _) _ => exact Ext.refl N
    | .imp .top _ => exact Ext.refl N
    | .imp .bot _ => exact Ext.refl N
    | .imp (.and _ _) _ => exact Ext.refl N
    | .imp (.or _ _) _ => exact Ext.refl N
    | .imp (.imp _ _) _ => exact Ext.refl N
    | .imp (.ex _ _) _ => exact Ext.refl N
    | .imp (.box _) _ => exact Ext.refl N
    | .imp (.dia _ _ _) _ => exact Ext.refl N
    | .imp (.here _ _ _ _) _ => exact Ext.refl N
    | .imp (.back _ _ _ _) _ => exact Ext.refl N
    | .imp (.retS _ _ _ _) _ => exact Ext.refl N
    | .imp (.retxS _ _ _ _ _ _) _ => exact Ext.refl N
    | .imp (.link _ _ _ _) _ => exact Ext.refl N
    | .imp (.linkx _ _ _ _ _ _) _ => exact Ext.refl N
    | .imp (.optx _ _ _ _ _) _ => exact Ext.refl N
    | .imp (.up _ _ _) _ => exact Ext.refl N
    | .up hU _ _ => up_off hU
    | .imp (.all _ _) (.atom _) => exact Ext.refl N
    | .imp (.all _ _) (.eq _ _) => exact Ext.refl N
    | .imp (.all _ _) .top => exact Ext.refl N
    | .imp (.all _ _) (.and _ _) => exact Ext.refl N
    | .imp (.all _ _) (.or _ _) => exact Ext.refl N
    | .imp (.all _ _) (.imp _ _) => exact Ext.refl N
    | .imp (.all _ _) (.all _ _) => exact Ext.refl N
    | .imp (.all _ _) (.ex _ _) => exact Ext.refl N
    | .imp (.all _ _) (.box _) => exact Ext.refl N
    | .imp (.all _ _) (.dia _ _ _) => exact Ext.refl N
    | .imp (.all _ _) (.here _ _ _ _) => exact Ext.refl N
    | .imp (.all _ _) (.back _ _ _ _) => exact Ext.refl N
    | .imp (.all _ _) (.retS _ _ _ _) => exact Ext.refl N
    | .imp (.all _ _) (.retxS _ _ _ _ _ _) => exact Ext.refl N
    | .imp (.all _ _) (.link _ _ _ _) => exact Ext.refl N
    | .imp (.all _ _) (.linkx _ _ _ _ _ _) => exact Ext.refl N
    | .imp (.all _ _) (.optx _ _ _ _ _) => exact Ext.refl N
    | .imp (.all _ _) (.up _ _ _) => exact Ext.refl N
    | .all _ _ => exact Ext.refl N
    | .box _ => exact Ext.refl N
    | .dia _ _ _ => exact Ext.refl N
    | .here _ _ _ _ => exact Ext.refl N
    | .back _ _ _ _ => exact Ext.refl N
    | .retS _ _ _ _ => exact Ext.refl N
    | .retxS _ _ _ _ _ _ => exact Ext.refl N
    | .link _ _ _ _ => exact Ext.refl N
    | .linkx _ _ _ _ _ _ => exact Ext.refl N
    | .optx _ _ _ _ _ => exact Ext.refl N
  · exact Ext.refl N

theorem Ext.henkSrc {N : GNetSt σ} (hN : N.Good) (s : Node) (o : OblE σ) :
    Ext N (N.henkSrc s o) := by
  unfold GNetSt.henkSrc GNetSt.withSrc
  split_ifs with h
  · have hl : ∀ k, ({ N with src := henkT N.src o } : GNetSt σ).Live k ↔ N.Live k :=
      live_of_nch rfl
    exact ⟨fun k h => (hl k).mpr h, fun _ _ => GGrows.refl _, fun _ _ => rfl,
      fun _ _ => List.suffix_refl _, fun _ _ _ _ _ => rfl, rfl,
      fun hb => (henkT_ok (hN.srcMcs hb) o).2, rfl, fun _ _ _ _ _ => rfl⟩
  · exact Ext.refl N

theorem Ext.mkChild (hF : ModalSys.Four = true) {N : GNetSt σ} {s : Node} (hs : N.Live s)
    (o : OblE σ) : Ext N (N.mkChild hF s o) := by
  obtain ⟨l, φ⟩ := o
  simp only [GNetSt.mkChild]
  split_ifs with h
  · match φ with
    | .box ψ =>
        simp only
        split_ifs
        · exact Ext.refl N
        · exact Ext.newChild hs _ _ _ _
    | .dia x hx ψ =>
        simp only
        split_ifs
        · split
          · exact Ext.newChild hs _ _ _ _
          · exact Ext.refl N
        · exact Ext.refl N
    | .atom _ => exact Ext.refl N
    | .eq _ _ => exact Ext.refl N
    | .top => exact Ext.refl N
    | .bot => exact Ext.refl N
    | .and _ _ => exact Ext.refl N
    | .or _ _ => exact Ext.refl N
    | .imp _ _ => exact Ext.refl N
    | .all _ _ => exact Ext.refl N
    | .ex _ _ => exact Ext.refl N
    | .here _ _ _ _ => exact Ext.refl N
    | .back _ _ _ _ => exact Ext.refl N
    | .retS _ _ _ _ => exact Ext.refl N
    | .retxS _ _ _ _ _ _ => exact Ext.refl N
    | .link _ _ _ _ => exact Ext.refl N
    | .linkx _ _ _ _ _ _ => exact Ext.refl N
    | .optx _ _ _ _ _ => exact Ext.refl N
    | .up hU _ _ => up_off hU
  · exact Ext.refl N

/-! ## Catching up, then lifting -/

theorem nch_realF (hF : ModalSys.Four = true) (N : GNetSt σ) (k : Node) :
    (N.realF hF k).nch = N.nch := by
  match k with
  | [] =>
      simp only [GNetSt.realF]
      split_ifs <;> rfl
  | c :: p =>
      simp only [GNetSt.realF]
      split_ifs <;> rfl

theorem realF_st_par
    (hF : ModalSys.Four = true) (N : GNetSt σ) (c : ℕ) (p : Node) :
    (N.realF hF (c :: p)).st p = N.st p := by
  simp only [GNetSt.realF]
  split_ifs
  · exact setSt_ne _ _ (fun h => NetSt.ne_parent c p h.symm)
  · rfl

theorem realF_fcl (hF : ModalSys.Four = true) (N : GNetSt σ) (c : ℕ) (p : Node) :
    (N.realF hF (c :: p)).fcl (c :: p) =
      if (N.fcl (c :: p)).length < (N.st p).l.length then
        nextE (N.st p).l (N.fcl (c :: p)) :: N.fcl (c :: p)
      else N.fcl (c :: p) := by
  simp only [GNetSt.realF]
  split_ifs
  · exact Function.update_self _ _ _
  · rfl

open Classical in
/-- Realise forward along the edge into `k` until its parent is fully committed; at the root,
    with the hub, along the edge from the world asked about. -/
noncomputable def catchUp
    (hF : ModalSys.Four = true) (N : GNetSt σ) : Node → GNetSt σ
  | [] => if N.hb then (fun N' => N'.realF hF [])^[N.src.l.length - (N.fcl []).length] N else N
  | c :: p => (fun N' => N'.realF hF (c :: p))^[(N.st p).l.length - (N.fcl (c :: p)).length] N

theorem iterate_realF (hF : ModalSys.Four = true) (c : ℕ) (p : Node) :
    ∀ (j : ℕ) (N : GNetSt σ), (N.fcl (c :: p)).length + j ≤ (N.st p).l.length →
      ((fun N' => N'.realF hF (c :: p))^[j] N).st p = N.st p ∧
        (((fun N' => N'.realF hF (c :: p))^[j] N).fcl (c :: p)).length =
          (N.fcl (c :: p)).length + j
  | 0, _, _ => ⟨rfl, rfl⟩
  | j + 1, N, h => by
      rw [Function.iterate_succ_apply]
      have hlt : (N.fcl (c :: p)).length < (N.st p).l.length := by omega
      have h₁ := realF_st_par hF N c p
      have h₂ : ((N.realF hF (c :: p)).fcl (c :: p)).length = (N.fcl (c :: p)).length + 1 := by
        rw [realF_fcl, if_pos hlt, List.length_cons]
      obtain ⟨ih₁, ih₂⟩ := iterate_realF hF c p j (N.realF hF (c :: p)) (by rw [h₁, h₂]; omega)
      exact ⟨ih₁.trans h₁, by rw [ih₂, h₂]; omega⟩

theorem Good.iterate_realF (hF : ModalSys.Four = true) (k : Node) :
    ∀ (j : ℕ) {N : GNetSt σ}, N.Good → N.Live k →
      ((fun N' => N'.realF hF k)^[j] N).Good ∧ ((fun N' => N'.realF hF k)^[j] N).Live k ∧
        Ext N ((fun N' => N'.realF hF k)^[j] N)
  | 0, _, hN, hk => ⟨hN, hk, Ext.refl _⟩
  | j + 1, N, hN, hk => by
      rw [Function.iterate_succ_apply]
      have hN' := hN.realF hF hk
      have hk' : (N.realF hF k).Live k := (live_of_nch (nch_realF hF N k) k).mpr hk
      obtain ⟨h₁, h₂, h₃⟩ := Good.iterate_realF hF k j hN' hk'
      exact ⟨h₁, h₂, (Ext.realF hF hN hk).trans h₃⟩

theorem Good.catchUp
    (hF : ModalSys.Four = true) {N : GNetSt σ} (hN : N.Good) {k : Node}
    (hk : N.Live k) :
    (N.catchUp hF k).Good ∧ (N.catchUp hF k).Live k ∧ Ext N (N.catchUp hF k) := by
  match k with
  | [] =>
      simp only [GNetSt.catchUp]
      split_ifs
      · exact Good.iterate_realF hF [] _ hN hk
      · exact ⟨hN, hk, Ext.refl N⟩
  | c :: p => exact Good.iterate_realF hF (c :: p) _ hN hk

/-- ⭐After catching up, the parent is fully committed along the edge. -/
theorem catchUp_full
    (hF : ModalSys.Four = true) {N : GNetSt σ} (hN : N.Good) {c : ℕ}
    {p : Node} (hk : N.Live (c :: p)) :
    (N.catchUp hF (c :: p)).fcl (c :: p) = ((N.catchUp hF (c :: p)).st p).l := by
  obtain ⟨hsuf, -⟩ := hN.fwd c p hk
  have hle := hsuf.length_le
  obtain ⟨h₁, h₂⟩ := iterate_realF hF c p ((N.st p).l.length - (N.fcl (c :: p)).length) N
    (by omega)
  obtain ⟨hN', hk', -⟩ := hN.catchUp hF hk
  obtain ⟨hsuf', -⟩ := hN'.fwd c p hk'
  change ((fun N' => N'.realF hF (c :: p))^[_] N).fcl (c :: p) <:+
    (((fun N' => N'.realF hF (c :: p))^[_] N).st p).l at hsuf'
  change ((fun N' => N'.realF hF (c :: p))^[_] N).fcl (c :: p) =
    (((fun N' => N'.realF hF (c :: p))^[_] N).st p).l
  refine hsuf'.eq_of_length ?_
  rw [h₂, h₁]
  omega

theorem nch_liftE [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (N : GNetSt σ) (k : Node) (o : LTerm σ) :
    (N.liftE hF k o).nch = N.nch := by
  match k, o with
  | [], ⟨l, T, a, t⟩ =>
      simp only [GNetSt.liftE]
      split_ifs <;> rfl
  | c :: p, ⟨l, T, a, t⟩ =>
      simp only [GNetSt.liftE]
      split_ifs <;> rfl

theorem nch_liftEW (hF : ModalSys.Four = true) (N : GNetSt σ) (k : Node) (o : LTerm σ) :
    (N.liftEW hF k o).nch = N.nch := by
  match k, o with
  | [], ⟨l, T, a, t⟩ =>
      simp only [GNetSt.liftEW]
      split_ifs <;> rfl
  | c :: p, ⟨l, T, a, t⟩ =>
      simp only [GNetSt.liftEW]
      split_ifs <;> rfl

theorem nch_lift
    (hF : ModalSys.Four = true) (N : GNetSt σ) (k : Node) (o : LTerm σ) :
    (N.lift hF k o).nch = N.nch := by
  unfold GNetSt.lift
  split_ifs with hw
  · haveI : ModalSys.NoArrowWit := ModalSys.noArrowWit_of hw
    exact nch_liftE hF N k o
  · exact nch_liftEW hF N k o

/-- What a lift does, when it applies. -/
theorem lift_spec [ModalSys.NoArrowWit] (hF : ModalSys.Four = true) {N : GNetSt σ} {c : ℕ}
    {p : Node}
    {l : List Entry} {T : VarType} {a : Ann T} {t : Term σ (ctxOfE l) T a}
    (hcl : N.fcl (c :: p) = (N.st p).l) (h : l <:+ (N.st (c :: p)).l) (hl : T.liftable = true)
    (hv : LiftAdm hF ⟨l, T, a, t⟩ ∧
      (ModalSys.Five = true → N.OriginAdm (c :: p) ⟨l, T, a, t⟩)) :
    N.lift hF (c :: p) ⟨l, T, a, t⟩ = ((N.setSt p (liftPar hF (N.st p) (N.st (c :: p))
        (N.kind (c :: p)) (N.fmap (c :: p)) (Term.mono (ctxOfE_le_of_suffix h) t) hl)).setSt
        (c :: p) (liftChild hF (N.st p) (N.st (c :: p)) (N.kind (c :: p)) (N.fmap (c :: p))
          (Term.mono (ctxOfE_le_of_suffix h) t) hl)).setFwd
      (c :: p) (.decl T :: (N.st p).l)
      (gliftG (N.fmap (c :: p)) T (N.st p).l.length
        (.inr ⟨(N.st (c :: p)).l, T, a, Term.mono (ctxOfE_le_of_suffix h) t⟩)
        (.free (N.st (c :: p)).l.length)) (N.fwit (c :: p)) := by
  rw [lift_eq]
  simp only [GNetSt.liftE, if_pos hcl, dif_pos h, dif_pos hl, if_pos hv]

/-- What a lift with arrow witnesses does, when it applies. -/
theorem lift_specW (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true) {N : GNetSt σ}
    {c : ℕ} {p : Node} {l : List Entry} {T : VarType} {a : Ann T} {t : Term σ (ctxOfE l) T a}
    (hcl : N.fcl (c :: p) = (N.st p).l) (h : l <:+ (N.st (c :: p)).l) (hl : T.liftable = true)
    (hv : LiftAdm hF ⟨l, T, a, t⟩ ∧
      (ModalSys.Five = true → N.OriginAdm (c :: p) ⟨l, T, a, t⟩)) :
    N.lift hF (c :: p) ⟨l, T, a, t⟩ = ((N.setSt p (liftParW hF (N.st p) (N.st (c :: p))
        (N.fmap (c :: p)) (N.fwit (c :: p)) (Term.mono (ctxOfE_le_of_suffix h) t) hl)).setSt
        (c :: p) (liftChildW hF (N.st p) (N.st (c :: p)) (N.fmap (c :: p)) (N.fwit (c :: p))
          (Term.mono (ctxOfE_le_of_suffix h) t) hl)).setFwd
      (c :: p) (.decl T :: (N.st p).l)
      (gliftG (N.fmap (c :: p)) T (N.st p).l.length
        (.inr ⟨(N.st (c :: p)).l, T, a, Term.mono (ctxOfE_le_of_suffix h) t⟩)
        (.free (N.st (c :: p)).l.length))
      (gextW (N.fwit (c :: p)) T (N.st p).l.length (N.st (c :: p)).l) := by
  rw [lift_eqW hF _ _ _ hwa]
  simp only [GNetSt.liftEW, if_pos hcl, dif_pos h, dif_pos hl, if_pos hv]

/-- ⭐**What a lift does at the edge**, with or without arrow witnesses: the parent's new root is
    committed along the edge, its kept item to the term, and the child's list only grows. -/
theorem lift_facts (hF : ModalSys.Four = true) {N : GNetSt σ} {c : ℕ} {p : Node}
    {l : List Entry} {T : VarType} {a : Ann T} {t : Term σ (ctxOfE l) T a}
    (hcl : N.fcl (c :: p) = (N.st p).l) (h : l <:+ (N.st (c :: p)).l) (hl : T.liftable = true)
    (hv : LiftAdm hF ⟨l, T, a, t⟩ ∧
      (ModalSys.Five = true → N.OriginAdm (c :: p) ⟨l, T, a, t⟩)) :
    (N.lift hF (c :: p) ⟨l, T, a, t⟩).fcl (c :: p) = .decl T :: (N.st p).l ∧
      ((N.lift hF (c :: p) ⟨l, T, a, t⟩).st p).l = .decl T :: (N.st p).l ∧
      (N.lift hF (c :: p) ⟨l, T, a, t⟩).fmap (c :: p)
          (.step (.root (.free (N.st p).l.length)) .keep) =
        .inr ⟨(N.st (c :: p)).l, T, a, Term.mono (ctxOfE_le_of_suffix h) t⟩ ∧
      (N.st (c :: p)).l <:+ ((N.lift hF (c :: p) ⟨l, T, a, t⟩).st (c :: p)).l := by
  cases hwa : ModalSys.arrowWit with
  | false =>
      haveI : ModalSys.NoArrowWit := ModalSys.noArrowWit_of hwa
      rw [lift_spec hF hcl h hl hv]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [GNetSt.setFwd, Function.update_self]
      · change ((((GNetSt.setSt _ p _).setSt (c :: p) _)).st p).l = _
        rw [GNetSt.setSt_ne _ _ (fun h => NetSt.ne_parent c p h.symm), GNetSt.setSt_self]
        rfl
      · simp only [GNetSt.setFwd, Function.update_self]
        exact gliftG_keep _ _ _ _ _
      · change _ <:+ ((((GNetSt.setSt _ p _).setSt (c :: p) _)).st (c :: p)).l
        rw [GNetSt.setSt_self]
        exact List.suffix_cons _ _
  | true =>
      rw [lift_specW hF hwa hcl h hl hv]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [GNetSt.setFwd, Function.update_self]
      · change ((((GNetSt.setSt _ p _).setSt (c :: p) _)).st p).l = _
        rw [GNetSt.setSt_ne _ _ (fun h => NetSt.ne_parent c p h.symm), GNetSt.setSt_self]
        rfl
      · simp only [GNetSt.setFwd, Function.update_self]
        exact gliftG_keep _ _ _ _ _
      · change _ <:+ ((((GNetSt.setSt _ p _).setSt (c :: p) _)).st (c :: p)).l
        rw [GNetSt.setSt_self]
        exact suffix_liftL T _

theorem Ext.withSrc {N : GNetSt σ} {t : GNodeSt σ} (hg : N.hb → GGrows N.src t) :
    Ext N (N.withSrc t) :=
  have hl : ∀ k, (N.withSrc t).Live k ↔ N.Live k := live_of_nch rfl
  ⟨fun k h => (hl k).mpr h, fun _ _ => GGrows.refl _, fun _ _ => rfl,
    fun _ _ => List.suffix_refl _, fun _ _ _ _ _ => rfl, rfl, hg, rfl, fun _ _ _ _ _ => rfl⟩

theorem Ext.liftE [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) {N : GNetSt σ} (hN : N.Good) {k : Node}
    (hk : N.Live k) (o : LTerm σ) : Ext N (N.liftE hF k o) := by
  match k, o with
  | [], ⟨l, T, a, t⟩ =>
      simp only [GNetSt.liftE]
      split_ifs with hcl h hl
      · obtain ⟨hb, hcl⟩ := hcl
        have hd := hN.hub hb
        rw [hcl] at hd
        obtain ⟨-, hgp, -, hgk, -⟩ :=
          lift_ok hF (Term.mono (ctxOfE_le_of_suffix h) t) (VarType.liftable_of_R hl)
            (hN.srcMcs hb) (hN.mcs [] trivial) hd
            (fun h₁ _ => Bool.noConfusion (hl.symm.trans h₁))
        have e₁ := Ext.withSrc (N := N) (fun _ => hgp)
        have e₂ := Ext.setSt (N := N.withSrc (liftPar hF N.src (N.st []) none (N.fmap [])
          (Term.mono (ctxOfE_le_of_suffix h) t) (VarType.liftable_of_R hl))) (s := [])
          (t := liftChild hF N.src (N.st []) none (N.fmap []) (Term.mono (ctxOfE_le_of_suffix h) t)
            (VarType.liftable_of_R hl)) hgk
        refine e₁.trans (e₂.trans ?_)
        have e₃ := Ext.setFwd (N := (N.withSrc (liftPar hF N.src (N.st []) none (N.fmap [])
          (Term.mono (ctxOfE_le_of_suffix h) t) (VarType.liftable_of_R hl))).setSt []
            (liftChild hF N.src (N.st []) none (N.fmap []) (Term.mono (ctxOfE_le_of_suffix h) t)
              (VarType.liftable_of_R hl))) (k := []) (e := .decl T)
          (f := gliftG (N.fmap []) T N.src.l.length
            (.inr ⟨(N.st []).l, T, a, Term.mono (ctxOfE_le_of_suffix h) t⟩)
            (.free (N.st []).l.length)) (fw := N.fwit []) (fun v T' hv => by
            change (ctxOfE (N.fcl [])).kView (N.kind []) v = some T' at hv
            obtain ⟨u, s, rfl, -, -⟩ := kView_item hv (hN.kindOk [] trivial)
            rw [hcl] at hv
            exact gliftG_old (kView_rt_lt hv (hN.kindOk [] trivial)))
        change Ext _ (GNetSt.setFwd _ [] (.decl T :: N.fcl []) _ _) at e₃
        rw [hcl] at e₃
        exact e₃
      all_goals exact Ext.refl N
  | c :: p, ⟨l, T, a, t⟩ =>
      by_cases hcl : N.fcl (c :: p) = (N.st p).l
      · by_cases h : l <:+ (N.st (c :: p)).l
        · by_cases hl : T.liftable = true
          · by_cases hv : LiftAdm hF ⟨l, T, a, t⟩ ∧
                (ModalSys.Five = true → N.OriginAdm (c :: p) ⟨l, T, a, t⟩)
            swap
            · simp only [GNetSt.liftE, if_pos hcl, dif_pos h, dif_pos hl, if_neg hv]
              exact Ext.refl N
            rw [← lift_eq, lift_spec hF hcl h hl hv]
            have hd := hN.fwd c p hk
            unfold FwdOk at hd
            rw [hcl] at hd
            obtain ⟨-, hgp, -, hgk, -⟩ := lift_ok hF (Term.mono (ctxOfE_le_of_suffix h) t) hl
              (hN.mcs p hk.1) (hN.mcs _ hk) hd
              (fun h₁ h₂ => hN.ax p hk.1 (VarType.axNeed_of hl h₁ h₂))
            have e₁ := Ext.setSt (N := N) hgp
            have e₂ := Ext.setSt (N := N.setSt p (liftPar hF (N.st p) (N.st (c :: p))
              (N.kind (c :: p)) (N.fmap (c :: p)) (Term.mono (ctxOfE_le_of_suffix h) t) hl))
              (s := c :: p)
              (t := liftChild hF (N.st p) (N.st (c :: p)) (N.kind (c :: p)) (N.fmap (c :: p))
                (Term.mono (ctxOfE_le_of_suffix h) t) hl)
              (by rw [setSt_ne _ _ (NetSt.ne_parent c p)]; exact hgk)
            refine e₁.trans (e₂.trans ?_)
            have e₃ := Ext.setFwd (N := (N.setSt p (liftPar hF (N.st p) (N.st (c :: p))
              (N.kind (c :: p)) (N.fmap (c :: p)) (Term.mono (ctxOfE_le_of_suffix h) t) hl)).setSt
              (c :: p) (liftChild hF (N.st p) (N.st (c :: p)) (N.kind (c :: p))
                (N.fmap (c :: p)) (Term.mono (ctxOfE_le_of_suffix h) t) hl)) (k := c :: p) (e :=
                    .decl T)
              (f := gliftG (N.fmap (c :: p)) T (N.st p).l.length
                (.inr ⟨(N.st (c :: p)).l, T, a, Term.mono (ctxOfE_le_of_suffix h) t⟩)
                (.free (N.st (c :: p)).l.length)) (fw := N.fwit (c :: p)) (fun v T' hv => by
                change (ctxOfE (N.fcl (c :: p))).kView (N.kind (c :: p)) v = some T' at hv
                obtain ⟨u, s, rfl, -, -⟩ := kView_item hv (hN.kindOk _ ‹_›)
                rw [hcl] at hv
                exact gliftG_old (kView_rt_lt hv (hN.kindOk _ ‹_›)))
            change Ext _ (GNetSt.setFwd _ (c :: p) (.decl T :: N.fcl (c :: p)) _ _) at e₃
            rw [hcl] at e₃
            exact e₃
          · simp only [GNetSt.liftE, if_pos hcl, dif_pos h, dif_neg hl]
            exact Ext.refl N
        · simp only [GNetSt.liftE, if_pos hcl, dif_neg h]
          exact Ext.refl N
      · simp only [GNetSt.liftE, if_neg hcl]
        exact Ext.refl N

/-- The grown witness map keeps the committed view's witnesses where they were. -/
theorem gextW_old {cl tl : List Entry} {fw : VarSymb → ℕ} {A : VarType} {y : VarSymb}
    {X : VarType} (hy : (ctxOfE cl).boxIn.wit y = some X) : gextW fw A cl.length tl y = fw y := by
  obtain ⟨r, hr, hlt, -⟩ := ref_rtE (Ctx.boxIn_wit.mp hy).2.2
  refine if_neg ?_
  rw [hr]
  exact fun h => by cases h; omega

theorem Ext.liftEW (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true) {N : GNetSt σ}
    (hN : N.Good) {k : Node} (hk : N.Live k) (o : LTerm σ) : Ext N (N.liftEW hF k o) := by
  match k, o with
  | [], ⟨l, T, a, t⟩ =>
      simp only [GNetSt.liftEW]
      split_ifs with hcl h hl
      · obtain ⟨hb, hcl⟩ := hcl
        have hd := hN.hub hb
        rw [hcl] at hd
        obtain ⟨-, hgp, -, hgk, -⟩ :=
          lift_okW hF hwa (Term.mono (ctxOfE_le_of_suffix h) t) (VarType.liftable_of_R hl)
            (hN.srcMcs hb) (hN.mcs [] trivial) hd
        have e₁ := Ext.withSrc (N := N) (fun _ => hgp)
        have e₂ := Ext.setSt (N := N.withSrc (liftParW hF N.src (N.st []) (N.fmap []) (N.fwit [])
          (Term.mono (ctxOfE_le_of_suffix h) t) (VarType.liftable_of_R hl))) (s := [])
          (t := liftChildW hF N.src (N.st []) (N.fmap []) (N.fwit [])
            (Term.mono (ctxOfE_le_of_suffix h) t) (VarType.liftable_of_R hl)) hgk
        refine e₁.trans (e₂.trans ?_)
        have e₃ := Ext.setFwd (N := (N.withSrc (liftParW hF N.src (N.st []) (N.fmap [])
          (N.fwit []) (Term.mono (ctxOfE_le_of_suffix h) t) (VarType.liftable_of_R hl))).setSt []
            (liftChildW hF N.src (N.st []) (N.fmap []) (N.fwit [])
              (Term.mono (ctxOfE_le_of_suffix h) t) (VarType.liftable_of_R hl))) (k := [])
          (e := .decl T)
          (f := gliftG (N.fmap []) T N.src.l.length
            (.inr ⟨(N.st []).l, T, a, Term.mono (ctxOfE_le_of_suffix h) t⟩)
            (.free (N.st []).l.length))
          (fw := gextW (N.fwit []) T N.src.l.length (N.st []).l) (fun v T' hv => by
            change (ctxOfE (N.fcl [])).kView (N.kind []) v = some T' at hv
            obtain ⟨u, s, rfl, -, -⟩ := kView_item hv (hN.kindOk [] trivial)
            rw [hcl] at hv
            exact gliftG_old (kView_rt_lt hv (hN.kindOk [] trivial)))
          (fun y X hy => by
            change (ctxOfE (N.fcl [])).boxIn.wit y = some X at hy
            rw [hcl] at hy
            exact gextW_old hy)
        change Ext _ (GNetSt.setFwd _ [] (.decl T :: N.fcl []) _ _) at e₃
        rw [hcl] at e₃
        exact e₃
      all_goals exact Ext.refl N
  | c :: p, ⟨l, T, a, t⟩ =>
      by_cases hcl : N.fcl (c :: p) = (N.st p).l
      · by_cases h : l <:+ (N.st (c :: p)).l
        · by_cases hl : T.liftable = true
          · by_cases hv : LiftAdm hF ⟨l, T, a, t⟩ ∧
                (ModalSys.Five = true → N.OriginAdm (c :: p) ⟨l, T, a, t⟩)
            swap
            · simp only [GNetSt.liftEW, if_pos hcl, dif_pos h, dif_pos hl, if_neg hv]
              exact Ext.refl N
            simp only [GNetSt.liftEW, if_pos hcl, dif_pos h, dif_pos hl, if_pos hv]
            have hd := hN.fwd c p hk
            unfold FwdOk at hd
            rw [hcl] at hd
            obtain ⟨-, hgp, -, hgk, -⟩ := lift_okW hF hwa (Term.mono (ctxOfE_le_of_suffix h) t)
              hl (hN.mcs p hk.1) (hN.mcs _ hk) hd
            have e₁ := Ext.setSt (N := N) hgp
            have e₂ := Ext.setSt (N := N.setSt p (liftParW hF (N.st p) (N.st (c :: p))
              (N.fmap (c :: p)) (N.fwit (c :: p)) (Term.mono (ctxOfE_le_of_suffix h) t) hl))
              (s := c :: p)
              (t := liftChildW hF (N.st p) (N.st (c :: p)) (N.fmap (c :: p)) (N.fwit (c :: p))
                (Term.mono (ctxOfE_le_of_suffix h) t) hl)
              (by rw [setSt_ne _ _ (NetSt.ne_parent c p)]; exact hgk)
            refine e₁.trans (e₂.trans ?_)
            have e₃ := Ext.setFwd (N := (N.setSt p (liftParW hF (N.st p) (N.st (c :: p))
              (N.fmap (c :: p)) (N.fwit (c :: p)) (Term.mono (ctxOfE_le_of_suffix h) t)
                hl)).setSt (c :: p) (liftChildW hF (N.st p) (N.st (c :: p)) (N.fmap (c :: p))
                  (N.fwit (c :: p)) (Term.mono (ctxOfE_le_of_suffix h) t) hl)) (k := c :: p)
              (e := .decl T)
              (f := gliftG (N.fmap (c :: p)) T (N.st p).l.length
                (.inr ⟨(N.st (c :: p)).l, T, a, Term.mono (ctxOfE_le_of_suffix h) t⟩)
                (.free (N.st (c :: p)).l.length))
              (fw := gextW (N.fwit (c :: p)) T (N.st p).l.length (N.st (c :: p)).l)
              (fun v T' hv => by
                change (ctxOfE (N.fcl (c :: p))).kView (N.kind (c :: p)) v = some T' at hv
                obtain ⟨u, s, rfl, -, -⟩ := kView_item hv (hN.kindOk _ ‹_›)
                rw [hcl] at hv
                exact gliftG_old (kView_rt_lt hv (hN.kindOk _ ‹_›)))
              (fun y X hy => by
                change (ctxOfE (N.fcl (c :: p))).boxIn.wit y = some X at hy
                rw [hcl] at hy
                exact gextW_old hy)
            change Ext _ (GNetSt.setFwd _ (c :: p) (.decl T :: N.fcl (c :: p)) _ _) at e₃
            rw [hcl] at e₃
            exact e₃
          · simp only [GNetSt.liftEW, if_pos hcl, dif_pos h, dif_neg hl]
            exact Ext.refl N
        · simp only [GNetSt.liftEW, if_pos hcl, dif_neg h]
          exact Ext.refl N
      · simp only [GNetSt.liftEW, if_neg hcl]
        exact Ext.refl N

theorem Ext.lift
    (hF : ModalSys.Four = true) {N : GNetSt σ} (hN : N.Good) {k : Node}
    (hk : N.Live k) (o : LTerm σ) : Ext N (N.lift hF k o) := by
  unfold GNetSt.lift
  split_ifs with hw
  · haveI : ModalSys.NoArrowWit := ModalSys.noArrowWit_of hw
    exact Ext.liftE hF hN hk o
  · exact Ext.liftEW hF (by simpa using hw) hN hk o

/-! ## The chain -/

/-- An operation: a Henkin witness or a child for an obligation at a node, realising forward
    along an edge, or lifting a term of a child along its edge. -/
abbrev GOp (σ : Signature) := (Node × OblE σ) ⊕ (Node × OblE σ) ⊕ Node ⊕ (Node × LTerm σ)

instance : Nonempty (GOp σ) := ⟨.inr (.inr (.inl []))⟩

open Classical in
/-- Perform one operation, at a live node only. -/
noncomputable def applyOp
    (hF : ModalSys.Four = true) (N : GNetSt σ) : GOp σ → GNetSt σ
  | .inl (s, o) => if N.Live s then (N.henk s o).henkSrc s o else N
  | .inr (.inl (s, o)) => if N.Live s then N.mkChild hF s o else N
  | .inr (.inr (.inl k)) => if N.Live k then N.realF hF k else N
  | .inr (.inr (.inr (k, n))) => if N.Live k then (N.catchUp hF k).lift hF k n else N

theorem Good.applyOp
    (hF : ModalSys.Four = true) {N : GNetSt σ} (hN : N.Good) (o : GOp σ) :
    (N.applyOp hF o).Good := by
  rcases o with ⟨s, o⟩ | ⟨s, o⟩ | k | ⟨k, n⟩
  · simp only [GNetSt.applyOp]
    split_ifs with h
    · exact (hN.henk h o).henkSrc s o
    · exact hN
  · simp only [GNetSt.applyOp]
    split_ifs with h
    · exact hN.mkChild hF h o
    · exact hN
  · simp only [GNetSt.applyOp]
    split_ifs with h
    · exact hN.realF hF h
    · exact hN
  · simp only [GNetSt.applyOp]
    split_ifs with h
    · obtain ⟨h₁, h₂, -⟩ := hN.catchUp hF h
      exact h₁.lift hF h₂ n
    · exact hN

theorem Ext.applyOp
    (hF : ModalSys.Four = true) {N : GNetSt σ} (hN : N.Good) (o : GOp σ) :
    Ext N (N.applyOp hF o) := by
  rcases o with ⟨s, o⟩ | ⟨s, o⟩ | k | ⟨k, n⟩
  · simp only [GNetSt.applyOp]
    split_ifs with h
    · exact (Ext.henk hN h o).trans (Ext.henkSrc (hN.henk h o) s o)
    · exact Ext.refl N
  · simp only [GNetSt.applyOp]
    split_ifs with h
    · exact Ext.mkChild hF h o
    · exact Ext.refl N
  · simp only [GNetSt.applyOp]
    split_ifs with h
    · exact Ext.realF hF hN h
    · exact Ext.refl N
  · simp only [GNetSt.applyOp]
    split_ifs with h
    · obtain ⟨h₁, h₂, h₃⟩ := hN.catchUp hF h
      exact h₃.trans (Ext.lift hF h₁ h₂ n)
    · exact Ext.refl N

/-- When the root gets a self-edge: B and the flags, with T off, and `□⊥` refuted. -/
def LoopOn {l₀ : List Entry} (M₀ : Set (WFF σ (ctxOfE l₀) 0)) : Prop :=
  ModalSys.B = true ∧ LoopFlags ∧ (WFF.box (Γ := ctxOfE l₀) .bot).neg ∈ M₀

/-- ⭐**When the tree's root is a hub** (docs, "K45 and KD45 without both lifts: the hub"): the
    flags, and `□⊥` refuted.  The root then holds only the closed sentences `M₀` necessitates, and
    `M₀`'s world is put on top of the cluster afterwards. -/
def HubOn {l₀ : List Entry} (M₀ : Set (WFF σ (ctxOfE l₀) 0)) : Prop :=
  ModalSys.hubFlags = true ∧ (WFF.box (Γ := ctxOfE l₀) .bot).neg ∈ M₀

/-- The hub's seed: the closed sentences whose necessity `M₀` holds. -/
def hubSeed {l₀ : List Entry} (M₀ : Set (WFF σ (ctxOfE l₀) 0)) : Set (WFF σ (ctxOfE []) 0) :=
  {φ | WFF.box (WFF.closed (ctxOfE l₀).boxIn φ) ∈ M₀}

theorem hubSeed_consistent {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}
    (hM₀ : Theory.IsMCS M₀) (hne : (WFF.box (Γ := ctxOfE l₀) .bot).neg ∈ M₀) :
    Theory.Consistent (hubSeed M₀) := by
  rintro ⟨L, hL, ⟨p⟩⟩
  have q := Proof.K_box (Proof.mono (Ctx.empty_le (ctxOfE l₀).boxIn) p)
  refine hM₀.neg_mem_iff.mp hne (hM₀.closed ⟨_, fun x hx => ?_, ⟨q⟩⟩)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  exact hL z hz

/-- The hub: a maximal extension of its seed, over no variables yet. -/
noncomputable def hubSt {l₀ : List Entry} (M₀ : Set (WFF σ (ctxOfE l₀) 0)) : GNodeSt σ :=
  ⟨[], complete (hubSeed M₀)⟩

theorem hubSt_mcs {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (hM₀ : Theory.IsMCS M₀)
    (h : HubOn M₀) : Theory.IsMCS (hubSt M₀).M :=
  (complete_spec (hubSeed_consistent hM₀ h.2)).2

/-- ⭐The hub holds every necessitated closed sentence. -/
theorem hubSt_axOk {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (hM₀ : Theory.IsMCS M₀)
    (h : HubOn M₀) : AxOk (hubSt M₀).M := by
  refine Or.inl fun ψ hψ => (complete_spec (hubSeed_consistent hM₀ h.2)).1 ?_
  change WFF.box (WFF.mono _ (WFF.mono _ ψ)) ∈ M₀
  rw [WFF.mono_mono]
  exact mem_box_of_necThm hM₀ hψ

/-- The hub runs without arrow witnesses (its flags need 5). -/
theorem HubOn.arrowWit {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (h : HubOn M₀) :
    ModalSys.arrowWit = false := by
  have h' := h.1
  simp only [ModalSys.hubFlags, Bool.and_eq_true] at h'
  exact ModalSys.arrowWit_of_axNeed h'.1

/-- ⭐The hub's edge from the world asked about, with nothing committed yet. -/
theorem hubSt_fwd {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (hM₀ : Theory.IsMCS M₀)
    (h : HubOn M₀) (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) :
    FwdData ⟨l₀, M₀⟩ (hubSt M₀) none [] f fw := by
  haveI : ModalSys.NoArrowWit := ModalSys.noArrowWit_of h.arrowWit
  have hf : EntOk ((ctxOfE []).kView none) (ctxOfE (hubSt M₀).l) f := fun v T _ hv => by
    rw [show (ctxOfE []).kView none v = none from boxIn_empty v] at hv
    cases hv
  refine FwdData.ofE ⟨List.nil_suffix, kDecl_none _, hf, fun ψ hψ => ?_⟩ fw
  have hψ' : WFF.mono (ctxOfE_le_of_suffix List.nil_suffix) (.box ψ) ∈ M₀ := hψ
  rw [eq_closed_boxIn_empty ψ] at hψ' ⊢
  rw [WFF.closed, WFF.subst_mono_empty _ (Ctx.empty_le _)]
  change WFF.box (WFF.mono _ (WFF.mono _ _)) ∈ M₀ at hψ'
  rw [WFF.mono_mono] at hψ'
  refine (complete_spec (hubSeed_consistent hM₀ h.2)).1 ?_
  change WFF.box (WFF.mono _ (WFF.mono _ _)) ∈ M₀
  rw [WFF.mono_mono]
  exact hψ'

open Classical in
/-- The network of one world with theory `M₀`, or, with `HubOn M₀`, of the hub. -/
noncomputable def init {l₀ : List Entry} (M₀ : Set (WFF σ (ctxOfE l₀) 0)) : GNetSt σ where
  st := fun _ => if HubOn M₀ then hubSt M₀ else ⟨l₀, M₀⟩
  nch := fun _ => 0
  kind := fun _ => none
  fcl := fun _ => []
  fmap := fun _ => ofRen id
  fwit := fun _ _ => 0
  lp := LoopOn M₀
  src := ⟨l₀, M₀⟩
  hb := HubOn M₀

theorem init_live {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)} :
    ∀ {k : Node}, (init M₀).Live k → k = []
  | [], _ => rfl
  | _ :: _, h => absurd h.2 (Nat.not_lt_zero _)

theorem init_st_hub {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (h : HubOn M₀)
    (s : Node) : (init M₀).st s = hubSt M₀ :=
  if_pos h

theorem init_st {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (h : ¬ HubOn M₀)
    (s : Node) : (init M₀).st s = ⟨l₀, M₀⟩ :=
  if_neg h

/-- With B on the root is no hub. -/
theorem not_hubOn_of_B {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}
    (hB : ModalSys.B = true) : ¬ HubOn M₀ := fun h => by
  have := h.1
  simp [ModalSys.hubFlags, hB] at this

theorem not_hubOn_of_flags {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}
    (h : ModalSys.hubFlags = false) : ¬ HubOn M₀ := fun hh =>
  Bool.false_ne_true (h.symm.trans hh.1)

theorem Good.init (hF : ModalSys.Four = true) {l₀ : List Entry}
    {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (h : Theory.IsMCS M₀) : (init M₀).Good := by
  refine ⟨fun s _ => ?_, fun _ _ hk => absurd (init_live hk) (by simp), rfl, fun hl => hl.2.1,
    fun hl _ => ?_, fun s _ hn => ?_, fun _ => h, fun hh => ?_,
    fun hh hl => not_hubOn_of_B hl.1 hh⟩
  · by_cases hh : HubOn M₀
    · rw [init_st_hub hh]
      exact hubSt_mcs h hh
    · rw [init_st hh]
      exact h
  · change LoopData ((GNetSt.init M₀).st []) _ _
    rw [init_st (not_hubOn_of_B hl.1)]
    exact loopData_nil hl.1 hl.2.1.1 (t := ⟨l₀, M₀⟩) h hl.2.2 _
  · by_cases hh : HubOn M₀
    · rw [init_st_hub hh]
      exact hubSt_axOk h hh
    rw [init_st hh]
    cases hB : ModalSys.B
    · refine Or.inr ?_
      by_contra hb
      exact hh ⟨by simp [ModalSys.hubFlags, hn, hB], h.neg_mem_iff.mpr hb⟩
    · exact axOk_of_B hB hF h
  · change FwdData ⟨l₀, M₀⟩ ((GNetSt.init M₀).st []) none [] (ofRen id) (fun _ => 0)
    rw [init_st_hub hh]
    exact hubSt_fwd h hh _ _

end GNetSt

section Chain

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- An enumeration of the operations. -/
noncomputable def enumGOp : ℕ → GNetSt.GOp σ :=
  Classical.choose (exists_surjective_nat (GNetSt.GOp σ))

theorem enumGOp_surjective : Function.Surjective (enumGOp (σ := σ)) :=
  Classical.choose_spec (exists_surjective_nat (GNetSt.GOp σ))

/-- ⭐The schedule: round `n` performs operation `n.unpair.1`, so each recurs forever. -/
noncomputable def gsched (n : ℕ) : GNetSt.GOp σ := enumGOp n.unpair.1

theorem gsched_after (o : GNetSt.GOp σ) (m : ℕ) : ∃ n, m ≤ n ∧ gsched n = o := by
  obtain ⟨e, he⟩ := enumGOp_surjective o
  refine ⟨Nat.pair e m, Nat.right_le_pair e m, ?_⟩
  simp [gsched, Nat.unpair_pair, he]

/-- ⭐The chain of growing trees from a root theory `M₀`. -/
noncomputable def gnet (hF : ModalSys.Four = true) {l₀ : List Entry}
    (M₀ : Set (WFF σ (ctxOfE l₀) 0)) : ℕ → GNetSt σ
  | 0 => GNetSt.init M₀
  | n + 1 => (gnet hF M₀ n).applyOp hF (gsched n)

/-- ⭐Every network of the chain is good. -/
theorem good_gnet (hF : ModalSys.Four = true) {l₀ : List Entry}
    {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (h : Theory.IsMCS M₀) : ∀ n, (gnet hF M₀ n).Good
  | 0 => GNetSt.Good.init hF h
  | n + 1 => (good_gnet hF h n).applyOp hF (gsched n)

/-- ⭐Along the chain, later networks extend earlier ones. -/
theorem ext_gnet (hF : ModalSys.Four = true) {l₀ : List Entry}
    {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (h : Theory.IsMCS M₀) {n m : ℕ} (hnm : n ≤ m) :
    GNetSt.Ext (gnet hF M₀ n) (gnet hF M₀ m) := by
  induction hnm with
  | refl => exact GNetSt.Ext.refl _
  | step _ ih => exact ih.trans (GNetSt.Ext.applyOp hF (good_gnet hF h _) _)

theorem gnet_succ_of (hF : ModalSys.Four = true) {l₀ : List Entry}
    {M₀ : Set (WFF σ (ctxOfE l₀) 0)} {n : ℕ} {o : GNetSt.GOp σ} (h : gsched n = o) :
    gnet hF M₀ (n + 1) = (gnet hF M₀ n).applyOp hF o := by
  rw [← h]
  rfl

end Chain

end GArrow

end V12M
