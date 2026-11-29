import QML.QML_v12m_BPack
import QML.QML_v12m_RetDerived
import QML.QML_v12m_ProofSubst

/-!
# QML v12m — strong B's returning possibility: the syntactic lemmas the derived rules use

Moved below B's canonical model (networks, Henkin's construction) so that the derived rules of the
returning possibility (`RetK`, `RetKX`, `RetKD`, `RetKXD`, `RetForget`, `RouteDerived`) join the
proof library (`QML_v12m_ProofLib`, which stays computable and free of `Classical.choice`).  Each
group keeps its original wording; the file it came from is noted.
-/

namespace V12M

variable [ModalSys]

-- from `Henkin`
/-- Proof by contradiction, as a proof. -/
def Proof.byContra {σ : Signature} {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0}
    (p : Proof σ Γ (φ.neg :: Δ) .bot) : Proof σ Γ Δ φ :=
  .or_elim (.lem φ) (Proof.lookup List.mem_cons_self) (.bot_elim φ p)

namespace Subst

variable {σ : Signature} {Δ : Ctx}

-- from `Henkin`
theorem toFree_root (θ : Subst σ Δ) (d u : ℕ) (T : VarType) (h : Δ (.root (.free u)) = none) :
    θ.toFree d u T h (.root (.bnd d)) = .ren (.root (.free u)) :=
  if_pos rfl

theorem toFree_ne (θ : Subst σ Δ) {d : ℕ} (u : ℕ) (T : VarType) (h : Δ (.root (.free u)) = none)
    {v : VarSymb} (hv : v ≠ .root (.bnd d)) :
    θ.toFree d u T h v = (θ v).mono (Ctx.le_insert h T) :=
  if_neg hv

end Subst

namespace BArrow

variable {σ : Signature}

-- from `BDia`
/-- `□_x` distributes over a derivation in the witness view. -/
def Proof.boxxK {Γ : Ctx} {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    {Δ : List (WFF σ (Γ.diaIn x) 0)} {φ : WFF σ (Γ.diaIn x) 0} (p : Proof σ (Γ.diaIn x) Δ φ) :
    Proof σ Γ (Δ.map (WFF.boxx x hx)) (WFF.boxx x hx φ) :=
  .imp_intro (.dia_bot x hx (Proof.castHyps (by simp) (Proof.K_dia (Δ₁ := []) (Δ₂ := Δ) x hx
    (ψ := φ.neg) (φ := .bot) (.imp_elim (Proof.lookup List.mem_cons_self)
      (Proof.ofSubset (fun y hy => List.mem_cons_of_mem _ (by simpa using hy)) p)))))

-- from `BRet`
/-- Reading a hole formula at depth 0 is reading it at any depth. -/
theorem WFF.holeRead_eq_holeAt {Γ : Ctx} [Γ.NoSlots] {A : VarType} {a : Ann A}
    (t : Term σ Γ A a) (ψ : WFF σ (Ctx.empty.insert (.bnd 0) A) 1) :
    WFF.holeRead t ψ = WFF.holeAt Ctx.NoSlots.slots t ψ :=
  WFF.subst_mono _ _ _ _ _ _ _ ψ

/-- Weakening a hole formula's reading is reading it at the weakened term. -/
theorem WFF.mono_holeAt {Γ Γ' : Ctx} (h : Γ.Le Γ') {d : ℕ} (hs : Γ.SlotsFrom d)
    (hs' : Γ'.SlotsFrom d) {A : VarType} {a : Ann A} (t : Term σ Γ A a)
    (ψ : WFF σ (Ctx.empty.insert (.bnd 0) A) 1) :
    WFF.mono h (WFF.holeAt hs t ψ) = WFF.holeAt hs' (Term.mono h t) ψ := by
  unfold WFF.holeAt
  rw [WFF.mono_subst h _ _ _ _ hs hs']
  refine WFF.subst_congr _ _ _ _ _ _ _ _ (Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) ?_) ψ
  intro v T _ hv
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    change SubE.Sim T
      (SubE.mono h (Subst.single (σ := σ) (Δ := Γ) (.bnd 0) (.tm t) (.root (.bnd 0))))
      (Subst.single (σ := σ) (Δ := Γ') (.bnd 0) (.tm (Term.mono h t)) (.root (.bnd 0)))
    rw [Subst.single_self, Subst.single_self]
    exact .refl _
  · replace hv := Ctx.insert_ne_some hv hvr
    cases hv

section NoFour

variable [ModalSys.NoFour]

-- from `BRet`
omit [ModalSys.NoFour] in
/-- A returning possibility whose body refutes itself is absurd: it is a possibility (`ret_dia`)
    of an existential that nothing satisfies. -/
def Proof.ret_absurd {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
    {A : VarType} {a : Ann A} (t : Term σ Γ A a)
    (U : WFF σ (Γ.boxIn.insert (.bnd 0) (.VTypeBox A)) 1) {u : ℕ} (hu : Γ.RootFresh (.free u))
    (p : Proof σ Γ Δ (WFF.ret hS t (WFF.and (WFF.neg U) U))) : Proof σ Γ Δ .bot := by
  have hd := Proof.ret_dia hS .nec t _ p
  have q : Proof σ Γ.boxIn [] (WFF.neg (WFF.ex (.VTypeBox A) (WFF.and (WFF.neg U) U))) := by
    refine Proof.imp_intro (Proof.ex_elim u (.VTypeBox A) hu.boxIn
      (φ := WFF.openFree u hu.boxIn Ctx.NoSlots.slots (WFF.and (WFF.neg U) U)) (ψ := .bot)
      (Proof.conv (congrArg (WFF.ex _) (WFF.bindFree_openFree _ _ _ _).symm)
        (Proof.lookup List.mem_cons_self)) ?_)
    exact Proof.imp_elim (Proof.and_elim_l (Proof.lookup List.mem_cons_self))
      (Proof.and_elim_r (Proof.lookup List.mem_cons_self))
  exact Proof.imp_elim hd
    (Proof.ofSubset (fun _ h => absurd h List.not_mem_nil) (Proof.K_box (Δ := []) q))

-- from `BRetX`
omit [ModalSys.NoFour] in
/-- Some arrow of `x` returns home with `ψ` impossible: `◇_x[t] (¬U ∧ U)` is absurd. -/
def Proof.retx_absurd {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} (hS : ModalSys.BStrong = true)
    {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (t : Term σ Γ A a) (U : WFF σ ((Γ.diaIn x).insert (.bnd 0) (.VTypeBox A)) 1) {u : ℕ}
    (hu : Γ.RootFresh (.free u)) (p : Proof σ Γ Δ (WFF.retx hS x hx t (WFF.and (WFF.neg U) U))) :
    Proof σ Γ Δ .bot := by
  have hd := Proof.ret_dia hS (.pos x hx) t _ p
  have q : Proof σ (Γ.diaIn x) [WFF.ex (.VTypeBox A) (WFF.and (WFF.neg U) U)] .bot := by
    refine Proof.ex_elim u (.VTypeBox A) (hu.diaIn x)
      (φ := WFF.openFree u (hu.diaIn x) Ctx.NoSlots.slots (WFF.and (WFF.neg U) U)) (ψ := .bot)
      (Proof.conv (congrArg (WFF.ex _) (WFF.bindFree_openFree _ _ _ _).symm)
        (Proof.lookup List.mem_cons_self)) ?_
    exact Proof.imp_elim (Proof.and_elim_l (Proof.lookup List.mem_cons_self))
      (Proof.and_elim_r (Proof.lookup List.mem_cons_self))
  exact Proof.dia_bot x hx (Proof.imp_elim (Proof.ofSubset (fun _ h => by simp at h)
    (Proof.imp_intro (Proof.K_dia x hx (Δ₁ := []) (Δ₂ := []) q))) hd)

-- from `BRetW`
/-! ## Packing a body along `x` -/

/-- ⭐Packing the roots and `x`'s content: the item `u.box` goes to its entry of the tuple at `b`,
    as `packS` sends it, and `x.dia` to `c`. -/
def packXS (σ : Signature) (Δ : Ctx) (l : List VarType) (b x c : VarSymb) : Subst σ Δ where
  ty v := match v with
  | .step u .box => .ren ((packBase l b u.rt).ext (encPath u.path ++ itemTail))
  | .step u .dia => if u = x then .ren c else .hide
  | _ => .hide

/-- Where `packXS` sends annotation indices: below `x.dia` to below `c`. -/
def packXIdx (l : List VarType) (b x c : VarSymb) (a : VarSymb) : VarSymb :=
  if a.rt = x.rt ∧ (x.path ++ [Step.dia]) <+: a.path then
    c.ext (a.path.drop (x.path.length + 1))
  else packIdx l b a

theorem ok_packXS (l : List VarType) {Δ : Ctx} {b : VarSymb} (hb : Δ.ref b = some (bcT l))
    {x : VarSymb} {X : VarType} (hx : (ctxOf l).ref x = some (.VTypeDia X)) {c : VarSymb}
    (hc : Δ.ref c = some X) :
    Subst.Ok ((ctxOf l).diaIn x) (packXS σ Δ l b x c) := by
  refine ⟨fun v T _ hv => ?_, by wit_triv⟩
  rcases diaIn_item hv with ⟨u, rfl, hu⟩ | ⟨rfl, hxT⟩
  · exact ok_packS (σ := σ) l hb (.step u .box) T rfl
      (by rw [Ctx.boxIn_box_of ModalSys.FourOff.keepOnly hu])
  · rw [hx] at hxT
    cases hxT
    change (if x = x then SubE.ren c else .hide).OkRef X
    rw [if_pos rfl]
    exact hc

theorem coh_packXS (l : List VarType) {Δ : Ctx} {b : VarSymb} (hb : Δ.ref b = some (bcT l))
    {x : VarSymb} {X : VarType} (hx : (ctxOf l).ref x = some (.VTypeDia X)) {c : VarSymb}
    (hc : Δ.ref c = some X) :
    Subst.Coh (packXIdx l b x c) ((ctxOf l).diaIn x) (packXS σ Δ l b x c) := by
  have hxp := (reach_ppath hx).1
  refine Subst.coh_of (ok_packXS l hb hx hc) ?_
  intro v T _ hv p _
  rcases diaIn_item hv with ⟨u, rfl, hu⟩ | ⟨rfl, _⟩
  · have hup := (reach_ppath hu).1
    have hnot : ¬ (((VarSymb.step u .box).ext p).rt = x.rt ∧
        (x.path ++ [Step.dia]) <+: ((VarSymb.step u .box).ext p).path) := by
      rintro ⟨_, k, hk⟩
      rw [VarSymb.ext_path] at hk
      change x.path ++ [Step.dia] ++ k = u.path ++ [Step.box] ++ p at hk
      simp only [List.append_assoc, List.singleton_append] at hk
      exact absurd (ppath_level hxp hup rfl rfl hk).2.1 (by simp)
    change ((packBase l b u.rt).ext (encPath u.path ++ itemTail)).ext p = packXIdx l b x c _
    rw [packXIdx, if_neg hnot, packIdx, itemPath_item hup p, VarSymb.ext_rt,
      VarSymb.ext_append _ (encPath u.path ++ itemTail) p]
    rfl
  · change (if x = x then SubE.ren c else .hide).idxAlong p = _
    rw [if_pos rfl]
    have hpre : ((VarSymb.step x .dia).ext p).rt = x.rt ∧
        (x.path ++ [Step.dia]) <+: ((VarSymb.step x .dia).ext p).path :=
      ⟨VarSymb.ext_rt _ _, ⟨p, by rw [VarSymb.ext_path]; rfl⟩⟩
    change c.ext p = packXIdx l b x c _
    rw [packXIdx, if_pos hpre, VarSymb.ext_path]
    change _ = c.ext ((x.path ++ [Step.dia] ++ p).drop (x.path.length + 1))
    have hl : x.path.length + 1 = (x.path ++ [Step.dia]).length := by simp
    rw [hl, List.drop_left]

section Pack2X

variable (l : List VarType) (x : VarSymb) (X U : VarType)

/-- The hole's context for a body packed along `x`: the roots' tuple with `x`'s content, paired
    with the body's slot. -/
abbrev pack2XCtx : Ctx := Ctx.empty.insert (.bnd 0) (.VTypeProd (.VTypeProd (bcT l) X) U)

omit [ModalSys.NoFour] in
theorem pack2XCtx_ff :
    (pack2XCtx l X U).ref (.step (.step (.root (.bnd 0)) .fst) .fst) = some (bcT l) := by
  simp only [Ctx.ref]
  rfl

omit [ModalSys.NoFour] in
theorem pack2XCtx_fs :
    (pack2XCtx l X U).ref (.step (.step (.root (.bnd 0)) .fst) .snd) = some X := by
  simp only [Ctx.ref]
  rfl

omit [ModalSys.NoFour] in
theorem pack2XCtx_snd : (pack2XCtx l X U).ref (.step (.root (.bnd 0)) .snd) = some U := by
  simp only [Ctx.ref]
  rfl

/-- ⭐Packing a body over `l`'s view along `x` and a slot `e : U`. -/
def pack2XS : Subst σ (pack2XCtx l X U) :=
  (packXS σ _ l (.step (.step (.root (.bnd 0)) .fst) .fst) x
    (.step (.step (.root (.bnd 0)) .fst) .snd)).set (.bnd 0) (.ren (.step (.root (.bnd 0)) .snd))

/-- Where `pack2XS` sends annotation indices. -/
def pack2XIdx : VarSymb → VarSymb :=
  Subst.setIdx (packXIdx l (.step (.step (.root (.bnd 0)) .fst) .fst) x
    (.step (.step (.root (.bnd 0)) .fst) .snd)) (.bnd 0)
    (.ren (.step (.root (.bnd 0)) .snd) : SubE σ (pack2XCtx l X U))

variable {l x X}

theorem ok_pack2XS (hx : (ctxOf l).ref x = some (.VTypeDia X)) :
    Subst.Ok (((ctxOf l).diaIn x).insert (.bnd 0) U) (pack2XS (σ := σ) l x X U) :=
  Subst.ok_set (ok_packXS l (pack2XCtx_ff l X U) hx (pack2XCtx_fs l X U)) (pack2XCtx_snd l X U)

theorem coh_pack2XS (hx : (ctxOf l).ref x = some (.VTypeDia X)) :
    Subst.Coh (pack2XIdx (σ := σ) l x X U) (((ctxOf l).diaIn x).insert (.bnd 0) U)
      (pack2XS (σ := σ) l x X U) :=
  Subst.coh_set (ok_packXS l (pack2XCtx_ff l X U) hx (pack2XCtx_fs l X U))
    (coh_packXS l (pack2XCtx_ff l X U) hx (pack2XCtx_fs l X U))
    ((Ctx.NoSlots.slots (Γ := (ctxOf l).diaIn x)).rootFresh (le_refl 0)) (pack2XCtx_snd l X U)

/-- ⭐A body over `l`'s view along `x` with a slot, packed into a hole formula over the roots'
    tuple, `x`'s content and the slot. -/
def pack2X (hx : (ctxOf l).ref x = some (.VTypeDia X))
    (Φ : WFF σ (((ctxOf l).diaIn x).insert (.bnd 0) U) 1) : WFF σ (pack2XCtx l X U) 1 :=
  WFF.subst (pack2XIdx (σ := σ) l x X U) (pack2XS l x X U) (ok_pack2XS U hx) (coh_pack2XS U hx)
    ((Ctx.NoSlots.slots (Γ := (ctxOf l).diaIn x)).insert U) (Ctx.slotsFrom_empty.insert _) Φ

end Pack2X

/-- ⭐A body packed along `x`, read at the roots' items, `x`'s content and its slot's η-expansion:
    the body, weakened. -/
theorem holeAt_tupT_pack2X {l : List VarType} {x : VarSymb} {X U : VarType} {Δ : Ctx}
    [Δ.NoSlots] (h : ((ctxOf l).diaIn x).Le Δ) (hx : (ctxOf l).ref x = some (.VTypeDia X))
    (Φ : WFF σ (((ctxOf l).diaIn x).insert (.bnd 0) U) 1) :
    WFF.holeAt ((Ctx.NoSlots.slots (Γ := Δ)).insert U)
      (Term.pair
        (Term.pair
          (Term.mono (((Ctx.le_boxIn_diaIn _ x).trans h).trans
            (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Δ)).root U)) (tupT l).2)
          (Term.eta (x.step .dia) X
            ((h.trans (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Δ)).root U)).ref
              (Ctx.ref_diaIn_of hx))))
        (Term.eta (.root (.bnd 0)) U (Ctx.ref_insert_root Δ (.bnd 0) U)))
      (pack2X U hx Φ) = WFF.mono (h.insert (.bnd 0) U) Φ := by
  have hle := ((Ctx.le_boxIn_diaIn _ x).trans h).trans
    (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Δ)).root U)
  unfold WFF.holeAt pack2X
  refine (WFF.subst_comp _ _ (Subst.idS σ _) _ _ _ _ (Subst.ok_idS_le (h.insert (.bnd 0) U))
    (Subst.coh_idS_le (h.insert (.bnd 0) U)) _ _ _ ?_ Φ).trans
    (WFF.subst_ren (h.insert (.bnd 0) U) _ _ _ _ _ (fun v _ _ => Subst.at_idS v) Φ)
  refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v T hlp hv => ?_
  have h0 : (Subst.single (σ := σ) (Δ := Δ.insert (.bnd 0) U) (.bnd 0)
      (.tm (Term.pair (Term.pair (Term.mono hle (tupT l).2)
          (Term.eta (x.step .dia) X ((h.trans (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Δ)).root
            U)).ref (Ctx.ref_diaIn_of hx))))
        (Term.eta (.root (.bnd 0)) U (Ctx.ref_insert_root Δ (.bnd 0) U))))).at (.root (.bnd 0)) =
      .tm (Term.pair (Term.pair (Term.mono hle (tupT l).2)
          (Term.eta (x.step .dia) X ((h.trans (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Δ)).root
            U)).ref (Ctx.ref_diaIn_of hx))))
        (Term.eta (.root (.bnd 0)) U (Ctx.ref_insert_root Δ (.bnd 0) U))) := by
    change Subst.single _ _ (.root (.bnd 0)) = _
    exact Subst.single_self _ _
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    obtain rfl : T = U := by
      rw [Ctx.insert_apply, if_pos rfl] at hv
      exact (Option.some.inj hv).symm
    dsimp only [Subst.comp, pack2XS]
    rw [Subst.set_root]
    dsimp only [SubE.comp]
    rw [Subst.at_proj _ _ rfl, h0]
    exact .ren_eta _ _
  · have hv' : ((ctxOf l).diaIn x) v = some T := by
      exact Ctx.insert_ne_some hv hvr
    rcases diaIn_item hv' with ⟨u, rfl, hu⟩ | ⟨rfl, hxT⟩
    · obtain ⟨r, hr, hlt, _⟩ := ref_rt hu
      dsimp only [Subst.comp, pack2XS]
      rw [Subst.set_ne _ _ hvr]
      dsimp only [packXS, SubE.comp]
      rw [hr]
      change SubE.Sim T _ (Subst.at _ ((((VarSymb.step (.root (.bnd 0)) .fst).step .fst).ext
        (tupPath l r)).ext (encPath u.path ++ itemTail)))
      have hb : (Subst.single (σ := σ) (Δ := Δ.insert (.bnd 0) U) (.bnd 0)
          (.tm (Term.pair (Term.pair (Term.mono hle (tupT l).2)
              (Term.eta (x.step .dia) X ((h.trans (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Δ)).root
                U)).ref (Ctx.ref_diaIn_of hx))))
            (Term.eta (.root (.bnd 0)) U (Ctx.ref_insert_root Δ (.bnd 0) U))))).at
            ((VarSymb.step (.root (.bnd 0)) .fst).step .fst) = .tm (Term.mono hle (tupT l).2) := by
        rw [Subst.at_proj _ _ rfl, Subst.at_proj _ _ rfl, h0]
        rfl
      obtain ⟨R, hR, h1⟩ := at_tupPath_tupT _ l hle hb hlt
      have h2 := at_enc_tupB_mono hle _ ModalSys.T rfl hR h1 hu hr
      rw [at_item_of_tupB_base_mono hle _ _ hu ModalSys.T rfl h2, Term.mono_eta]
      exact .ren_eta _ _
    · rw [hx] at hxT
      cases hxT
      dsimp only [Subst.comp, pack2XS]
      rw [Subst.set_ne _ _ hvr]
      change SubE.Sim X _
        ((if x = x then SubE.ren (.step (.step (.root (.bnd 0)) .fst) .snd) else .hide).comp _ _ _)
      rw [if_pos rfl]
      dsimp only [SubE.comp]
      rw [Subst.at_proj _ _ rfl, Subst.at_proj _ _ rfl, h0]
      exact .ren_eta _ _

omit [ModalSys.NoFour] in
/-- A returning possibility at any shape whose body refutes itself is absurd. -/
def Proof.retS_absurd {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)}
    (hS : ModalSys.BStrong = true) (S : RShape) {a : Ann S.flat} (t : Term σ Γ S.flat a)
    (U : WFF σ (Γ.boxIn.insert (.bnd 0) S.ty) 1) {u : ℕ} (hu : Γ.RootFresh (.free u))
    (p : Proof σ Γ Δ (WFF.retS hS S t (WFF.and (WFF.neg U) U))) : Proof σ Γ Δ .bot := by
  have hd := Proof.ret_diaS hS .nec t _ p
  have q : Proof σ Γ.boxIn [] (WFF.neg (WFF.ex S.ty (WFF.and (WFF.neg U) U))) := by
    refine Proof.imp_intro (Proof.ex_elim u S.ty hu.boxIn
      (φ := WFF.openFree u hu.boxIn Ctx.NoSlots.slots (WFF.and (WFF.neg U) U)) (ψ := .bot)
      (Proof.conv (congrArg (WFF.ex _) (WFF.bindFree_openFree _ _ _ _).symm)
        (Proof.lookup List.mem_cons_self)) ?_)
    exact Proof.imp_elim (Proof.and_elim_l (Proof.lookup List.mem_cons_self))
      (Proof.and_elim_r (Proof.lookup List.mem_cons_self))
  exact Proof.imp_elim hd
    (Proof.ofSubset (fun _ h => absurd h List.not_mem_nil) (Proof.K_box (Δ := []) q))

-- from `BRetChildD`
omit [ModalSys.NoFour] in
/-- A returning possibility at any shape whose body the `□` view refutes is absurd. -/
def Proof.retS_refute {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)}
    (hS : ModalSys.BStrong = true) (S : RShape) {a : Ann S.flat} (t : Term σ Γ S.flat a)
    (Ξ : WFF σ (Γ.boxIn.insert (.bnd 0) S.ty) 1)
    (q : Proof σ Γ.boxIn [] (WFF.neg (WFF.ex S.ty Ξ)))
    (p : Proof σ Γ Δ (WFF.retS hS S t Ξ)) : Proof σ Γ Δ .bot :=
  Proof.imp_elim (Proof.ret_diaS hS .nec t _ p)
    (Proof.ofSubset (fun _ h => absurd h List.not_mem_nil) (Proof.K_box (Δ := []) q))

-- from `BRetChildXD`
omit [ModalSys.NoFour] in
/-- A returning possibility along `x`, at any shape, whose body `x`'s view refutes is absurd. -/
def Proof.retxS_refute {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)}
    (hS : ModalSys.BStrong = true) {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (S : RShape) {a : Ann S.flat} (t : Term σ Γ S.flat a)
    (Ξ : WFF σ ((Γ.diaIn x).insert (.bnd 0) S.ty) 1)
    (q : Proof σ (Γ.diaIn x) [WFF.ex S.ty Ξ] .bot)
    (p : Proof σ Γ Δ (WFF.retxS hS x hx S t Ξ)) : Proof σ Γ Δ .bot :=
  Proof.dia_bot x hx (Proof.imp_elim (Proof.ofSubset (fun _ h => by simp at h)
    (Proof.imp_intro (Proof.K_dia x hx (Δ₁ := []) (Δ₂ := []) q)))
    (Proof.ret_diaS hS (.pos x hx) t _ p))

end NoFour

end BArrow


namespace BArrow

variable {σ : Signature}

-- from `BDia`
/-- What is necessary is `□_x`-necessary. -/
def Proof.box_boxx {Γ : Ctx} {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (χ : WFF σ Γ.boxIn 0) :
    Proof σ Γ [.box χ] (WFF.boxx x hx (WFF.mono (Ctx.le_boxIn_diaIn Γ x) χ)) :=
  .imp_intro (.dia_bot x hx (Proof.castHyps (by simp) (Proof.K_dia (Δ₁ := [χ]) (Δ₂ := []) x hx
    (ψ := (WFF.mono (Ctx.le_boxIn_diaIn Γ x) χ).neg) (φ := .bot)
    (.imp_elim (Proof.lookup List.mem_cons_self)
      (Proof.lookup (List.mem_cons_of_mem _ (by simp)))))))

end BArrow

-- from `Henkin`
/-- `¬◇_x χ ⊢ □_x ¬χ`. -/
def Proof.boxx_neg_of_not_dia {σ : Signature} {Γ : Ctx} (x : VarSymb)
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (χ : WFF σ (Γ.diaIn x) 0) :
    Proof σ Γ [(WFF.dia x hx χ).neg] (WFF.boxx x hx χ.neg) :=
  .imp_intro (.imp_elim (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
    (Proof.ofSubset (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | h
        · exact List.mem_cons_self
        · simp at h)
      (Proof.K_dia (Δ₁ := []) (Δ₂ := []) (ψ := χ.neg.neg) (φ := χ) x hx
        (Proof.byContra (.imp_elim (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
          (Proof.lookup List.mem_cons_self))))))

section RetLiftRead

variable {σ : Signature} {Γ : Ctx} {A : VarType} {a₀ : Ann A} {c₀ : Ann A}

-- from `RetLift`
/-- An entry of a kept address, one view in. -/
theorem Subst.box_at_keep {Δ : Ctx} (θ : Subst σ Δ) (v : VarSymb) :
    θ.box.at (.step v .keep) = (θ.at v).keepE := by
  rw [Subst.at_nonproj _ rfl]
  rfl

end RetLiftRead

section RetLiftKeep

variable {σ : Signature} {A : VarType} {a₀ c₀ : Ann A} {Γ : Ctx}

-- from `RetLift`
theorem keepOnly_of (hT : ModalSys.T = true) (hF : ModalSys.Four = true) :
    ModalSys.keepOnly = true := by
  simp [ModalSys.keepOnly, hT, hF]

/-- Shifting then collapsing in a `□` view undoes itself. -/
theorem Term.collapse_shift_boxIn (hT : ModalSys.T = true) (hF : ModalSys.Four = true)
    {T : VarType} {b : Ann T} (t : Term σ Γ.boxIn T b) :
    (⟨_, Term.collapse (Ctx.collapses_boxIn_self hT Γ.boxIn)
        (Term.shift (Ctx.shifts_boxIn_boxIn hF Γ) t)⟩ : Σ e, Term σ Γ.boxIn T e) = ⟨_, t⟩ :=
  (Term.collapse_shift_same (Ctx.shifts_boxIn_boxIn hF Γ) (Ctx.collapses_boxIn_self hT Γ.boxIn)
    (Ctx.Le.refl _) (Ctx.shiftCollapseId_keepOnly (keepOnly_of hT hF) Γ) t).trans
      (congrArg (Sigma.mk _) (Term.mono_refl _ t))

end RetLiftKeep

section RetLiftLegs

variable {σ : Signature} {Γ : Ctx} [Γ.NoSlots]

-- from `RetLift`
/-- Possibility along a leg is monotone. -/
def Proof.leg_dia {Δ : List (WFF σ Γ 0)} : (O : OutLeg Γ) → {φ χ : WFF σ O.view 0} →
    Proof σ O.view [φ] χ → Proof σ Γ Δ (O.dia φ) → Proof σ Γ Δ (O.dia χ)
  | .nec, φ, χ, h, p => by
      refine Proof.imp_intro (Proof.imp_elim (Proof.ofSubset (fun _ hx =>
        List.mem_cons_of_mem _ hx) p) ?_)
      have q : Proof σ Γ.boxIn [χ.neg] φ.neg := Proof.imp_intro (Proof.imp_elim
        (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
        (Proof.ofSubset (fun _ hx => by
          rw [List.mem_singleton.mp hx]
          exact List.mem_cons_self) h))
      exact Proof.ofSubset (fun _ hx => by
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
        subst hx
        exact List.mem_cons_self) (Proof.K_box q)
  | .pos y hy, φ, χ, h, p =>
      Proof.imp_elim (Proof.imp_intro (Proof.ofSubset (fun _ hx => by
          simp only [List.map_nil, List.append_nil, List.mem_singleton] at hx
          subst hx
          exact List.mem_cons_self)
        (Proof.K_dia (Δ₁ := []) (Δ₂ := []) y hy (ψ := φ) (φ := χ)
          (Proof.ofSubset (fun _ hx => by simpa using hx) h)))) p

end RetLiftLegs

section RetLiftWKeep

variable [ModalSys.NoOpt] {σ : Signature} {V : Ctx} [V.NoSlots] {F X : VarType}

-- from `RetLiftW`
/-- Necessity along a leg distributes over a derivation in its view. -/
def Proof.leg_K {Γ : Ctx} [Γ.NoSlots] {Δ : List (WFF σ Γ 0)} : (O : OutLeg Γ) →
    {ψ χ : WFF σ O.view 0} → Proof σ O.view [ψ] χ → Proof σ Γ Δ (O.box ψ) → Proof σ Γ Δ (O.box χ)
  | .nec, ψ, _, h, p => Proof.imp_elim (Proof.imp_intro (Proof.ofSubset (fun _ hx => by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
      subst hx
      exact List.mem_cons_self) (Proof.K_box (Δ := [ψ]) h))) p
  | .pos _ hy, ψ, _, h, p => Proof.imp_elim (Proof.imp_intro (Proof.ofSubset (fun _ hx => by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
      subst hx
      exact List.mem_cons_self) (BArrow.Proof.boxxK hy (Δ := [ψ]) h))) p

end RetLiftWKeep

section RetLiftHole

variable {σ : Signature}

-- from `RetLift`
/-- Filling a slot leaves a term without it alone. -/
theorem Term.subst_single_mono {Ω₀ Ω : Ctx} [Ω.NoSlots] (h : Ω₀.Le Ω) {B : VarType}
    (l : Ω₀.Le (Ω.insert (.bnd 0) B)) (e : SubE σ Ω) (hθ : Subst.Ok (Ω.insert (.bnd 0) B)
      (Subst.single (.bnd 0) e)) {ι : VarSymb → VarSymb}
    (hc : Subst.Coh ι (Ω.insert (.bnd 0) B) (Subst.single (.bnd 0) e))
    (hfr : Ω₀.RootFresh (.bnd 0)) {T : VarType} {b : Ann T} (t : Term σ Ω₀ T b) :
    (⟨_, Term.subst ι (Subst.single (.bnd 0) e) hθ hc (Term.mono l t)⟩ : Σ c, Term σ Ω T c) =
      ⟨_, Term.mono h t⟩ := by
  rw [Term.subst_mono]
  exact Term.subst_ren h _ _ _ (fun v _ hv => Subst.single_at_ne (Ctx.ref_rt_ne hfr hv)) t

/-- ⭐Filling the slot of a pair hole. -/
theorem WFF.instantiate_holeAt_pair {Ω : Ctx} [Ω.NoSlots] {X Y : VarType} {x₀ : Ann X}
    (E : Term σ Ω X x₀) (ψ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd X Y)) 1) {y₀ : Ann Y}
    (t : Term σ Ω Y y₀) :
    WFF.instantiate Ctx.NoSlots.slots t (WFF.holeAt ((Ctx.NoSlots.slots (Γ := Ω)).insert Y)
      (Term.pair (Term.mono (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Ω)).root Y) E)
        (Term.eta (.root (.bnd 0)) Y (Ctx.ref_insert_root Ω (.bnd 0) Y))) ψ) =
      WFF.holeAt Ctx.NoSlots.slots (Term.pair E t) ψ := by
  unfold WFF.instantiate WFF.substRoot
  rw [WFF.subst_holeAt]
  refine WFF.holeAt_congr _ (sig_pair ?_ (Term.subst_eta_tm _ _ _ _ _ _ t
    (Subst.at_single_root _ _))) ψ
  exact (Term.subst_single_mono (Ctx.Le.refl _) _ _ _ _
    ((Ctx.NoSlots.slots (Γ := Ω)).rootFresh (le_refl 0)) E).trans
    (congrArg (Sigma.mk _) (Term.mono_refl _ E))

end RetLiftHole

end V12M
