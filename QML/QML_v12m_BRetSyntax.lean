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

namespace BArrow

variable {σ : Signature} [ModalSys.NoFour] {V : Ctx} [V.NoSlots]

-- from `BRet`
omit [ModalSys.NoFour] in
/-- The view with two slots for a paired item's components. -/
theorem pair_le (X Y : VarType) :
    V.Le ((V.insert (.bnd 0) (.VTypeBox X)).insert (.bnd 1) (.VTypeBox Y)) :=
  (body_le _).trans (Ctx.le_insert (((Ctx.NoSlots.slots (Γ := V)).insert _).root) _)

/-- The paired item from its two components: `□⟨d₀.box, d₁.box⟩`. -/
def pairItem (X Y : VarType) :
    Term σ ((V.insert (.bnd 0) (.VTypeBox X)).insert (.bnd 1) (.VTypeBox Y))
      (.VTypeBox (.VTypeProd X Y))
      (.box (.prod (Ann.eta (VarSymb.root (.bnd 0)).inner X)
        (Ann.eta (VarSymb.root (.bnd 1)).inner Y))) :=
  .boxtm (.pair
    (Term.eta (VarSymb.root (.bnd 0)).inner X (Ctx.ref_inner
      ((Ctx.le_insert (((Ctx.NoSlots.slots (Γ := V)).insert _).root) _).ref
        (Ctx.ref_insert_root V (.bnd 0) (.VTypeBox X)))))
    (Term.eta (VarSymb.root (.bnd 1)).inner Y
      (Ctx.ref_inner (Ctx.ref_insert_root _ (.bnd 1) (.VTypeBox Y)))))

/-- ⭐A body about a paired item, as a body about its two components. -/
def WFF.pairUp {X Y : VarType} (Φ : WFF σ (V.insert (.bnd 0) (.VTypeBox (.VTypeProd X Y))) 1) :
    WFF σ ((V.insert (.bnd 0) (.VTypeBox X)).insert (.bnd 1) (.VTypeBox Y)) 2 :=
  WFF.subst (Subst.setIdx id (.bnd 0) (.tm (pairItem X Y)))
    ((Subst.idS σ _).set (.bnd 0) (.tm (pairItem X Y)))
    (Subst.ok_set (Subst.ok_idS_le (pair_le X Y)) rfl)
    (Subst.coh_set (Subst.ok_idS_le (pair_le X Y)) (Subst.coh_idS_le (pair_le X Y))
      ((Ctx.NoSlots.slots (Γ := V)).rootFresh (le_refl 0)) rfl)
    ((Ctx.NoSlots.slots (Γ := V)).insert _) (((Ctx.NoSlots.slots (Γ := V)).insert _).insert _) Φ

omit [ModalSys.NoFour] in
/-- The paired item, substituted by an entry sending its components to `w`'s components: the
    η-expansion of `w`. -/
theorem sim_pairItem {X Y : VarType} {Δ : Ctx} {ι : VarSymb → VarSymb} (θ : Subst σ Δ)
    (hθ : Subst.Ok ((V.insert (.bnd 0) (.VTypeBox X)).insert (.bnd 1) (.VTypeBox Y)) θ)
    (hc : Subst.Coh ι ((V.insert (.bnd 0) (.VTypeBox X)).insert (.bnd 1) (.VTypeBox Y)) θ)
    {w : VarSymb} (hw : Δ.ref w = some (.VTypeBox (.VTypeProd X Y)))
    (h0 : θ.at (.root (.bnd 0)) = .tm (Term.boxFst hw))
    (h1 : θ.at (.root (.bnd 1)) = .tm (Term.boxSnd hw)) :
    SubE.Sim (.VTypeBox (.VTypeProd X Y)) (.ren w)
      (.tm (Term.subst ι θ hθ hc (pairItem (σ := σ) (V := V) X Y))) := by
  have e : (⟨_, Term.subst ι θ hθ hc (pairItem (σ := σ) (V := V) X Y)⟩ :
      Σ b, Term σ Δ (.VTypeBox (.VTypeProd X Y)) b) = ⟨_, Term.eta w _ hw⟩ :=
    sig_boxtm (sig_pair
      (Term.subst_eta_tm _ _ _ _ _ _ _ (Subst.box_at_inner_boxtm _ h0))
      (Term.subst_eta_tm _ _ _ _ _ _ _ (Subst.box_at_inner_boxtm _ h1)))
  rw [SubE.tm_sigma e]
  exact .ren_eta _ hw

omit [ModalSys.NoFour] in
/-- ⭐Splitting the paired item into its components undoes `pairUp`: the composite sends the slot
    to its own η-expansion. -/
theorem WFF.bodySplit_pairUp {X Y : VarType}
    (Φ : WFF σ (V.insert (.bnd 0) (.VTypeBox (.VTypeProd X Y))) 1) :
    WFF.bodySplit (Term.boxFst (Ctx.ref_insert_root V (.bnd 0) (.VTypeBox (.VTypeProd X Y))))
      (Term.boxSnd (Ctx.ref_insert_root V (.bnd 0) (.VTypeBox (.VTypeProd X Y))))
      (WFF.pairUp Φ) = Φ := by
  unfold WFF.bodySplit WFF.pairUp
  refine (WFF.subst_comp _ _ (Subst.idS σ _) _ _ _ _ Subst.ok_idS Subst.coh_idS _ _ _ ?_ Φ).trans
    (WFF.subst_id _ _ _ Φ)
  refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v U hlp hv => ?_
  have hb1 : v ≠ .root (.bnd 1) → v ≠ .root (.bnd 0) →
      (((Subst.idS σ (V.insert (.bnd 0) (.VTypeBox (.VTypeProd X Y)))).set (.bnd 0)
        (.tm (Term.boxFst (Ctx.ref_insert_root V (.bnd 0) (.VTypeBox (.VTypeProd X Y)))))).set
        (.bnd 1) (.tm (Term.boxSnd (Ctx.ref_insert_root V (.bnd 0)
          (.VTypeBox (.VTypeProd X Y)))))) v = .ren v := fun h₁ h₀ => by
    rw [Subst.set_ne _ _ h₁, Subst.set_ne _ _ h₀]
    rfl
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    obtain rfl : U = .VTypeBox (.VTypeProd X Y) := by
      rw [Ctx.insert_apply, if_pos rfl] at hv
      exact (Option.some.inj hv).symm
    change SubE.Sim _ (.ren (.root (.bnd 0)))
      ((((Subst.idS σ _).set (.bnd 0) (.tm (pairItem X Y))) (.root (.bnd 0))).comp _ _ _)
    rw [Subst.set_root]
    refine sim_pairItem _ _ _ (Ctx.ref_insert_root V (.bnd 0) _) ?_ ?_
    · change (Subst.set _ _ _) (.root (.bnd 0)) = _
      rw [Subst.set_ne _ _ (fun h => by cases h), Subst.set_root]
    · change (Subst.set _ _ _) (.root (.bnd 1)) = _
      rw [Subst.set_root]
  · have hv' : V v = some U := by
      exact Ctx.insert_ne_some hv hvr
    have hv1 : v ≠ .root (.bnd 1) := fun h => by
      subst h
      rw [((Ctx.NoSlots.slots (Γ := V)).rootFresh (Nat.zero_le 1)).root] at hv'
      cases hv'
    change SubE.Sim U (.ren v)
      ((((Subst.idS σ _).set (.bnd 0) (.tm (pairItem X Y))) v).comp _ _ _)
    rw [Subst.set_ne _ _ hvr]
    change SubE.Sim U (.ren v) ((Subst.set _ _ _).at v)
    rw [Subst.at_nonproj _ hlp, hb1 hv1 hvr]
    exact .refl _

end BArrow

-- from `CanonInterch`
/-- ⭐**Filling a replaced slot** is filling the original slot with the replacement, filled. -/
theorem WFF.instantiate_bodyRepl [ModalSys.NoOpt]
    {σ : Signature} {V : Ctx} [V.NoSlots] {A B : VarType}
    {b : Ann B} (X : Term σ (V.insert (.bnd 0) A) B b) (φ : WFF σ (V.insert (.bnd 0) B) 1)
    {a : Ann A} (t : Term σ V A a) :
    WFF.instantiate Ctx.NoSlots.slots t (WFF.bodyRepl X φ) =
      WFF.instantiate Ctx.NoSlots.slots (Term.subst (Subst.singleIdx (.bnd 0) (.tm t))
        (Subst.single (.bnd 0) (.tm t)) (Subst.ok_single (Ctx.Le.refl V) rfl)
        (Subst.coh_single ((Ctx.NoSlots.slots (Γ := V)).rootFresh (le_refl 0)) (Ctx.Le.refl V)
          rfl) X) φ := by
  unfold WFF.bodyRepl WFF.instantiate WFF.substRoot
  refine WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _
    (Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v U hlp hv => ?_) φ
  rw [Subst.comp_apply]
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    rw [Subst.set_root, Subst.single_self]
    exact .refl _
  · rw [Subst.set_ne _ _ hvr, show (Subst.idS σ (V.insert (.bnd 0) A) v) = .ren v from rfl,
      SubE.comp_ren, Subst.at_nonproj _ hlp]
    change SubE.Sim U (if v = .root (.bnd 0) then _ else _) (if v = .root (.bnd 0) then _ else _)
    rw [if_neg hvr, if_neg hvr]
    exact .refl _

namespace BArrow

variable {σ : Signature}

section BRetWPairs

variable [ModalSys.NoFour]

-- from `BRetW`
/-! ## Hole terms on pairs -/

omit [ModalSys.NoFour] in
/-- Filling a hole term's hole with a hole term. -/
theorem Term.holeAt_holeAt_sig {Γ : Ctx} {A : VarType} {a : Ann A} (t : Term σ Γ A a)
    {B : VarType} {b : Ann B} (s : Term σ (Ctx.empty.insert (.bnd 0) A) B b)
    {C : VarType} {c : Ann C} (u : Term σ (Ctx.empty.insert (.bnd 0) B) C c) :
    (⟨_, Term.holeAt t (Term.holeAt s u)⟩ : Σ e, Term σ Γ C e) =
      ⟨_, Term.holeAt (Term.holeAt t s) u⟩ :=
  Term.subst_holeAt_sig (Subst.single (.bnd 0) (.tm t)) _ _ s u

omit [ModalSys.NoFour] in
/-- A pair's first component, read through the hole. -/
theorem Term.holeAt_pair_fst {Γ : Ctx} {A B : VarType} {a : Ann A} {b : Ann B}
    (p : Term σ Γ A a) (q : Term σ Γ B b) :
    (⟨_, Term.holeAt (Term.pair p q) (Term.eta (.step (.root (.bnd 0)) .fst) A
        (Ctx.ref_fst_of (Ctx.ref_insert_root Ctx.empty (.bnd 0) (.VTypeProd A B))))⟩ :
        Σ e, Term σ Γ A e) = ⟨a, p⟩ :=
  Term.subst_eta_tm _ _ _ _ _ _ p (by
    rw [Subst.at_proj _ _ rfl]
    change SubE.proj (Subst.single (.bnd 0) _ (.root (.bnd 0))) .fst = _
    rw [show Subst.single (σ := σ) (Δ := Γ) (.bnd 0) (.tm (Term.pair p q)) (.root (.bnd 0)) =
      .tm (Term.pair p q) from by slot_rfl]
    rfl)

omit [ModalSys.NoFour] in
/-- A pair's second component, read through the hole. -/
theorem Term.holeAt_pair_snd {Γ : Ctx} {A B : VarType} {a : Ann A} {b : Ann B}
    (p : Term σ Γ A a) (q : Term σ Γ B b) :
    (⟨_, Term.holeAt (Term.pair p q) (Term.eta (.step (.root (.bnd 0)) .snd) B
        (Ctx.ref_snd_of (Ctx.ref_insert_root Ctx.empty (.bnd 0) (.VTypeProd A B))))⟩ :
        Σ e, Term σ Γ B e) = ⟨b, q⟩ :=
  Term.subst_eta_tm _ _ _ _ _ _ q (by
    rw [Subst.at_proj _ _ rfl]
    change SubE.proj (Subst.single (.bnd 0) _ (.root (.bnd 0))) .snd = _
    rw [show Subst.single (σ := σ) (Δ := Γ) (.bnd 0) (.tm (Term.pair p q)) (.root (.bnd 0)) =
      .tm (Term.pair p q) from by slot_rfl]
    rfl)

omit [ModalSys.NoFour] in
/-- The hole itself, read through the hole. -/
theorem Term.holeAt_eta_root {Γ : Ctx} {A : VarType} {a : Ann A} (t : Term σ Γ A a) :
    (⟨_, Term.holeAt t (Term.eta (.root (.bnd 0)) A (Ctx.ref_insert_root Ctx.empty (.bnd 0) A))⟩ :
        Σ e, Term σ Γ A e) = ⟨a, t⟩ :=
  Term.subst_eta_tm _ _ _ _ _ _ t (by
    change Subst.single (σ := σ) (Δ := Γ) (.bnd 0) (.tm t) (.root (.bnd 0)) = _
    exact Subst.single_self _ _)

omit [ModalSys.NoFour] in
/-- Two necessary objects, packed through the hole. -/
theorem Term.holeAt_pack {Γ : Ctx} {A B : VarType} {a : Ann A} {b : Ann B}
    (s : Term σ Γ.boxIn A a) (t : Term σ Γ.boxIn B b) :
    (⟨_, Term.holeAt (Term.pair (Term.boxtm s) (Term.boxtm t))
        (ShapeMap.pack (σ := σ) A B).obj.2⟩ :
        Σ e, Term σ Γ (.VTypeBox (.VTypeProd A B)) e) = ⟨_, Term.boxtm (Term.pair s t)⟩ := by
  have h0 : (Subst.single (σ := σ) (Δ := Γ) (.bnd 0)
      (.tm (Term.pair (Term.boxtm s) (Term.boxtm t)))).at (.root (.bnd 0)) =
      .tm (Term.pair (Term.boxtm s) (Term.boxtm t)) := by
    change Subst.single _ _ (.root (.bnd 0)) = _
    exact Subst.single_self _ _
  exact sig_boxtm (sig_pair
    (Term.subst_eta_tm _ _ _ _ _ _ s
      (Subst.box_at_inner_boxtm _ (by rw [Subst.at_proj _ _ rfl, h0]; rfl)))
    (Term.subst_eta_tm _ _ _ _ _ _ t
      (Subst.box_at_inner_boxtm _ (by rw [Subst.at_proj _ _ rfl, h0]; rfl))))

omit [ModalSys.NoFour] in
/-- A hole term read at the slot's own η-expansion is the hole term weakened. -/
theorem Term.holeAt_eta_slot {V : Ctx} [V.NoSlots] {A : VarType} {B : VarType} {b : Ann B}
    (s : Term σ (Ctx.empty.insert (.bnd 0) A) B b) :
    (⟨_, Term.holeAt (Term.eta (.root (.bnd 0)) A (Ctx.ref_insert_root V (.bnd 0) A)) s⟩ :
        Σ c, Term σ (V.insert (.bnd 0) A) B c) =
      ⟨_, Term.mono ((Ctx.empty_le V).insert (.bnd 0) A) s⟩ := by
  unfold Term.holeAt
  have hle := (Ctx.empty_le V).insert (.bnd 0) A
  refine (Term.subst_congr _ (Subst.idS σ _) _ (Subst.ok_idS_le hle) _ (Subst.coh_idS_le hle)
    (Subst.simT_of fun v T _ hv => ?_) s).trans (Term.subst_idS_mono _ _ _ s)
  have hvr : v = .root (.bnd 0) := by
    by_contra hne
    simp [Ctx.insert, hne, Ctx.empty] at hv
  subst hvr
  obtain rfl : T = A := by simpa [Ctx.insert] using hv.symm
  change SubE.Sim _ (Subst.single _ _ (.root (.bnd 0))) (Subst.idS σ _ (.root (.bnd 0)))
  dsimp only [Subst.single, Subst.idS]
  rw [if_pos rfl]
  exact .eta_ren _ _

/-! ## Packing at the witness shape -/

omit [ModalSys.NoFour] in
/-- The first component of a pair's first component, read through the hole. -/
theorem Term.holeAt_pair_fst_fst {Γ : Ctx} {A B C : VarType} {a : Ann A} {b : Ann B} {c : Ann C}
    (p : Term σ Γ A a) (q : Term σ Γ B b) (r : Term σ Γ C c) :
    (⟨_, Term.holeAt (Term.pair (Term.pair p q) r)
        (Term.eta (.step (.step (.root (.bnd 0)) .fst) .fst) A
          (Ctx.ref_fst_of (Ctx.ref_fst_of (Ctx.ref_insert_root Ctx.empty (.bnd 0)
            (.VTypeProd (.VTypeProd A B) C)))))⟩ : Σ e, Term σ Γ A e) = ⟨a, p⟩ :=
  Term.subst_eta_tm _ _ _ _ _ _ p (by
    rw [Subst.at_proj _ _ rfl, Subst.at_proj _ _ rfl]
    change SubE.proj (SubE.proj (Subst.single (.bnd 0) _ (.root (.bnd 0))) .fst) .fst = _
    rw [show Subst.single (σ := σ) (Δ := Γ) (.bnd 0) (.tm (Term.pair (Term.pair p q) r))
      (.root (.bnd 0)) = .tm (Term.pair (Term.pair p q) r) from by slot_rfl]
    rfl)

omit [ModalSys.NoFour] in
/-- The second component of a pair's first component, read through the hole. -/
theorem Term.holeAt_pair_fst_snd {Γ : Ctx} {A B C : VarType} {a : Ann A} {b : Ann B} {c : Ann C}
    (p : Term σ Γ A a) (q : Term σ Γ B b) (r : Term σ Γ C c) :
    (⟨_, Term.holeAt (Term.pair (Term.pair p q) r)
        (Term.eta (.step (.step (.root (.bnd 0)) .fst) .snd) B
          (Ctx.ref_snd_of (Ctx.ref_fst_of (Ctx.ref_insert_root Ctx.empty (.bnd 0)
            (.VTypeProd (.VTypeProd A B) C)))))⟩ : Σ e, Term σ Γ B e) = ⟨b, q⟩ :=
  Term.subst_eta_tm _ _ _ _ _ _ q (by
    rw [Subst.at_proj _ _ rfl, Subst.at_proj _ _ rfl]
    change SubE.proj (SubE.proj (Subst.single (.bnd 0) _ (.root (.bnd 0))) .fst) .snd = _
    rw [show Subst.single (σ := σ) (Δ := Γ) (.bnd 0) (.tm (Term.pair (Term.pair p q) r))
      (.root (.bnd 0)) = .tm (Term.pair (Term.pair p q) r) from by slot_rfl]
    rfl)

omit [ModalSys.NoFour] in
/-- The companion step's value at a witnessed shape: `⟨⟨a, x⟩, c⟩ ↦ ⟨⟨a, c⟩, x⟩`. -/
theorem RShape.extTm_wit {Γ : Ctx} [Γ.NoSlots] {N : NShape} {X B : VarType} {a : Ann N.flat}
    {x : Ann X} {c : Ann B} (s : Term σ Γ N.flat a) (e : Term σ Γ X x) (t : Term σ Γ B c) :
    (⟨_, ((RShape.wit N X).extTm (Term.pair s e) t).2⟩ :
        Σ b, Term σ Γ ((RShape.wit N X).ext B).flat b) =
      ⟨_, Term.pair (Term.pair s t) e⟩ := by
  dsimp only [RShape.extTm]
  rw [Term.holeRead_eq_holeAt]
  exact sig_pair (sig_pair (Term.holeAt_pair_fst_fst _ _ _) (Term.holeAt_pair_snd _ _))
    (Term.holeAt_pair_fst_snd _ _ _)

omit [ModalSys.NoFour] in
/-- Packing at the witness shape, on the object out there: `⟨⟨□s, □t⟩, e⟩ ↦ ⟨□⟨s, t⟩, e⟩`. -/
theorem ShapeMap.liftObj_pack_wit {Γ : Ctx} {C B X : VarType} {c : Ann C} {b : Ann B}
    {x : Ann (.VTypeDia X)} (s : Term σ Γ.boxIn C c) (t : Term σ Γ.boxIn B b)
    (e : Term σ Γ (.VTypeDia X) x) :
    (⟨_, Term.holeAt (Term.pair (Term.pair (Term.boxtm s) (Term.boxtm t)) e)
        (ShapeMap.liftObj (σ := σ) (.wit (.prod (.box C) (.box B)) X) (.pack C B)).2⟩ :
        Σ a, Term σ Γ (RShape.wit (.box (.VTypeProd C B)) X).ty a) =
      ⟨_, Term.pair (Term.boxtm (Term.pair s t)) e⟩ := by
  refine sig_pair ?_ (Term.holeAt_pair_snd _ _)
  exact (Term.holeAt_holeAt_sig _ _ _).trans
    ((Term.holeAt_congr_sig (Term.holeAt_pair_fst _ _) _).trans (Term.holeAt_pack s t))

omit [ModalSys.NoFour] in
/-- Packing at the witness shape, on the value: unchanged. -/
theorem ShapeMap.liftVal_pack_wit {Γ : Ctx} {C B X : VarType} {c : Ann (.VTypeProd C B)}
    {x : Ann X} (s : Term σ Γ (.VTypeProd C B) c) (e : Term σ Γ X x) :
    (⟨_, Term.holeAt (Term.pair s e)
        (ShapeMap.liftVal (σ := σ) (.wit (.prod (.box C) (.box B)) X) (.pack C B)).2⟩ :
        Σ a, Term σ Γ (RShape.wit (.box (.VTypeProd C B)) X).flat a) =
      ⟨_, Term.pair s e⟩ := by
  refine sig_pair ?_ (Term.holeAt_pair_snd _ _)
  exact (Term.holeAt_holeAt_sig _ _ _).trans
    ((Term.holeAt_congr_sig (Term.holeAt_pair_fst _ _) _).trans (Term.holeAt_eta_root _))

/-! ## A body over a companion step -/

section PairS

variable {V : Ctx} [V.NoSlots]

omit [ModalSys.NoFour] in
/-- The view with the object's slot and a companion's. -/
theorem pairS_le (T : VarType) (B : VarType) :
    V.Le ((V.insert (.bnd 0) T).insert (.bnd 1) (.VTypeBox B)) :=
  (body_le _).trans (Ctx.le_insert (((Ctx.NoSlots.slots (Γ := V)).insert _).root) _)

omit [ModalSys.NoFour] in
/-- The object and its companion, arranged as the extended shape: the companion joins the
    necessary part. -/
def slotPairS : (S : RShape) → (B : VarType) →
    Σ a, Term σ ((V.insert (.bnd 0) S.ty).insert (.bnd 1) (.VTypeBox B)) (S.ext B).ty a
  | .nec N, B => ⟨_, Term.pair
      (Term.eta (.root (.bnd 0)) N.ty
        ((Ctx.le_insert (((Ctx.NoSlots.slots (Γ := V)).insert _).root) _).ref
          (Ctx.ref_insert_root V (.bnd 0) (RShape.nec N).ty)))
      (Term.eta (.root (.bnd 1)) (.VTypeBox B) (Ctx.ref_insert_root _ (.bnd 1) _))⟩
  | .wit N X, B => ⟨_, Term.pair
      (Term.pair
        (Term.eta (.step (.root (.bnd 0)) .fst) N.ty
          ((Ctx.le_insert (((Ctx.NoSlots.slots (Γ := V)).insert _).root) _).ref
            (Ctx.ref_fst_of (Ctx.ref_insert_root V (.bnd 0) (RShape.wit N X).ty))))
        (Term.eta (.root (.bnd 1)) (.VTypeBox B) (Ctx.ref_insert_root _ (.bnd 1) _)))
      (Term.eta (.step (.root (.bnd 0)) .snd) (.VTypeDia X)
        ((Ctx.le_insert (((Ctx.NoSlots.slots (Γ := V)).insert _).root) _).ref
          (Ctx.ref_snd_of (Ctx.ref_insert_root V (.bnd 0) (RShape.wit N X).ty))))⟩

omit [ModalSys.NoFour] in
/-- ⭐A body over a shape `T`, as a body over an object of shape `S` and a companion `b : □B`,
    through a hole term `G` from the extended shape to `T`: the body read at `G(S ⊕ b)`.  What
    `ret_extS` then `ret_map` turn back into the body. -/
def WFF.pairUpS (S : RShape) (B : VarType) {T : VarType} {g : Ann T}
    (G : Term σ (Ctx.empty.insert (.bnd 0) (S.ext B).ty) T g) (Φ : WFF σ (V.insert (.bnd 0) T) 1) :
    WFF σ ((V.insert (.bnd 0) S.ty).insert (.bnd 1) (.VTypeBox B)) 2 :=
  WFF.subst (Subst.setIdx id (.bnd 0) (.tm (Term.holeAt (slotPairS S B).2 G)))
    ((Subst.idS σ _).set (.bnd 0) (.tm (Term.holeAt (slotPairS S B).2 G)))
    (Subst.ok_set (Subst.ok_idS_le (pairS_le S.ty B)) rfl)
    (Subst.coh_set (Subst.ok_idS_le (pairS_le S.ty B)) (Subst.coh_idS_le (pairS_le S.ty B))
      ((Ctx.NoSlots.slots (Γ := V)).rootFresh (le_refl 0)) rfl)
    ((Ctx.NoSlots.slots (Γ := V)).insert _) (((Ctx.NoSlots.slots (Γ := V)).insert _).insert _) Φ

omit [ModalSys.NoFour] in
/-- ⭐Splitting the companion step undoes `pairUpS` up to `G`: the split body is the body with `G`
    in its slot — `ret_map`'s premise. -/
theorem WFF.bodySplit_mono_pairUpS {V' : Ctx} [V'.NoSlots] (h : V.Le V') (S : RShape)
    (B : VarType) {T : VarType} {g : Ann T}
    (G : Term σ (Ctx.empty.insert (.bnd 0) (S.ext B).ty) T g) (Φ : WFF σ (V.insert (.bnd 0) T) 1) :
    WFF.bodySplit (S.extL V' B).2 (S.extR V' B).2
      (WFF.mono ((h.insert (.bnd 0) _).insert (.bnd 1) _) (WFF.pairUpS S B G Φ)) =
      WFF.bodyRepl (Term.mono ((Ctx.empty_le V').insert (.bnd 0) _) G)
        (WFF.mono (h.insert (.bnd 0) _) Φ) := by
  unfold WFF.bodySplit WFF.pairUpS WFF.bodyRepl
  rw [WFF.mono_subst _ _ _ _ _ _ (((Ctx.NoSlots.slots (Γ := V')).insert _).insert _),
    WFF.subst_mono]
  refine WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _ ?_ Φ (by up_triv)
  refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v U hlp hv => ?_
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    obtain rfl : U = T := by
      rw [Ctx.insert_apply, if_pos rfl] at hv
      exact (Option.some.inj hv).symm
    dsimp only [Subst.comp, Subst.mono]
    rw [Subst.set_root, Subst.set_root]
    dsimp only [SubE.mono, SubE.comp]
    rw [Term.subst_mono]
    refine SubE.sim_tm_sigma (Eq.symm ((Term.subst_holeAt_sig _ _ _ _ _).trans ?_))
    have h0 : ∀ {X₀ : Σ a, Term σ (V'.insert (.bnd 0) (S.ext B).ty) S.ty a}
        {X₁ : Σ a, Term σ (V'.insert (.bnd 0) (S.ext B).ty) (.VTypeBox B) a},
        (((Subst.idS σ (V'.insert (.bnd 0) (S.ext B).ty)).set (.bnd 0) (.tm X₀.2)).set (.bnd 1)
          (.tm X₁.2)).at (.root (.bnd 0)) = .tm X₀.2 := fun {_ _} => by
      change (Subst.set _ _ _) (.root (.bnd 0)) = _
      rw [Subst.set_ne _ _ (fun h => by cases h), Subst.set_root]
    have h1 : ∀ {X₀ : Σ a, Term σ (V'.insert (.bnd 0) (S.ext B).ty) S.ty a}
        {X₁ : Σ a, Term σ (V'.insert (.bnd 0) (S.ext B).ty) (.VTypeBox B) a},
        (((Subst.idS σ (V'.insert (.bnd 0) (S.ext B).ty)).set (.bnd 0) (.tm X₀.2)).set (.bnd 1)
          (.tm X₁.2)).at (.root (.bnd 1)) = .tm X₁.2 := fun {_ _} => by
      change (Subst.set _ _ _) (.root (.bnd 1)) = _
      rw [Subst.set_root]
    refine (Term.holeAt_congr_sig ?_ _).trans (Term.holeAt_eta_slot _)
    cases S with
    | nec N =>
        exact sig_pair (Term.subst_eta_tm _ _ _ _ _ _ _ h0) (Term.subst_eta_tm _ _ _ _ _ _ _ h1)
    | wit N X =>
        refine sig_pair (sig_pair (Term.subst_eta_tm _ _ _ _ _ _ _ ?_)
          (Term.subst_eta_tm _ _ _ _ _ _ _ h1)) (Term.subst_eta_tm _ _ _ _ _ _ _ ?_)
        · rw [Subst.at_proj _ _ rfl, h0]
          rfl
        · rw [Subst.at_proj _ _ rfl, h0]
          rfl
  · have hv' : V v = some U := by
      exact Ctx.insert_ne_some hv hvr
    have hv1 : v ≠ .root (.bnd 1) := fun h => by
      subst h
      rw [((Ctx.NoSlots.slots (Γ := V)).rootFresh (Nat.zero_le 1)).root] at hv'
      cases hv'
    dsimp only [Subst.comp, Subst.mono]
    rw [Subst.set_ne _ _ hvr, Subst.set_ne _ _ hvr]
    dsimp only [Subst.idS, SubE.mono, SubE.comp]
    rw [Subst.at_nonproj _ hlp, Subst.set_ne _ _ hv1, Subst.set_ne _ _ hvr]
    exact .refl _

end PairS

-- from `BRetW`
/-- The companion step's packing map at the witness shape. -/
abbrev packW (C B X : VarType) :
    Σ a, Term σ (Ctx.empty.insert (.bnd 0) ((RShape.wit (.box C) X).ext B).ty)
      (RShape.wit (.box (.VTypeProd C B)) X).ty a :=
  ShapeMap.liftObj (σ := σ) (.wit (.prod (.box C) (.box B)) X) (.pack C B)

-- from `BRetChildC`
omit [ModalSys.NoFour] in
/-- A substitution holding a value with companions at `v` holds the object's own contents along
    the first components. -/
theorem at_compsFst_compsSlot {Δ₀ Δ' : Ctx} (θ : Subst σ Δ') {u : VarSymb} {C : VarType}
    (hu : Δ₀.ref u = some (.VTypeBox C)) (hle : Δ₀.boxIn.Le Δ') :
    ∀ (cs : List (List Step)) (h : C.CompOk cs) (v : VarSymb),
      θ.at v = .tm (compsSlot (σ := σ) hu hle cs h).2 →
      θ.at (v.ext (compsFst cs)) = .tm (Term.eta u.inner C (hle.ref (Ctx.ref_inner hu)))
  | [], _, _, hv => hv
  | _ :: ps, h, v, hv => by
      change θ.at ((VarSymb.step v .fst).ext (compsFst ps)) = _
      exact at_compsFst_compsSlot θ hu hle ps h.tail _ (by rw [Subst.at_proj θ v rfl, hv]; rfl)

end BRetWPairs

end BArrow

-- from `BItems`
/-- The contents of a necessary shape's items packed into one `□`: their types, paired as the
    shape pairs them. -/
def NShape.packTy : NShape → VarType
  | .boxC A _ _ => A
  | .prod R S => .VTypeProd R.packTy S.packTy

-- from `BRetOutC`
/-- The companions of a necessary shape's items packed into one `□` (`NShape.packTy`): each item's
    own, under the steps to it. -/
def NShape.packComps : NShape → List (List Step)
  | .boxC _ cs _ => cs
  | .prod R S => pairComps R.packComps S.packComps

theorem NShape.packOk : (N : NShape) → N.packTy.CompOk N.packComps
  | .boxC _ _ h => h
  | .prod R S => VarType.compOk_pairComps R.packOk S.packOk

/-- A necessary shape packed into one `□` with companions. -/
abbrev NShape.packed (N : NShape) : NShape := .boxC N.packTy N.packComps N.packOk

namespace BArrow

variable {σ : Signature}

section RetSlots

variable [ModalSys.NoFour]

-- from `BRet`
omit [ModalSys.NoFour] in
/-- Replacing a body's slot by its own η-expansion leaves it alone. -/
theorem WFF.bodyRepl_eta [ModalSys.NoOpt]
    {V : Ctx} [V.NoSlots] {A : VarType} (Φ : WFF σ (V.insert (.bnd 0) A) 1) :
    WFF.bodyRepl (Term.mono ((Ctx.empty_le V).insert (.bnd 0) A)
      (Term.eta (.root (.bnd 0)) A (Ctx.ref_insert_root _ _ _))) Φ = Φ := by
  unfold WFF.bodyRepl
  refine (WFF.subst_congr _ (Subst.idS σ _) _ (Subst.ok_idS_le (Ctx.Le.refl _)) _
    (Subst.coh_idS_le (Ctx.Le.refl _)) _ _ ?_ Φ).trans
    ((WFF.subst_ren (Ctx.Le.refl _) _ _ _ _ _ (fun v _ _ => Subst.at_idS v) Φ).trans
      (WFF.mono_refl _ Φ))
  refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v T _ hv => ?_
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    obtain rfl : T = A := by
      rw [Ctx.insert_apply, if_pos rfl] at hv
      exact (Option.some.inj hv).symm
    change SubE.Sim _ (((Subst.idS σ _).set (.bnd 0) _) (.root (.bnd 0))) (.ren _)
    rw [Subst.set_root, Term.mono_eta]
    exact .eta_ren _ _
  · change SubE.Sim T (((Subst.idS σ _).set (.bnd 0) _) v) (.ren v)
    rw [Subst.set_ne _ _ hvr]
    exact .refl _

-- from `BStepC`
omit [ModalSys.NoFour] in
/-- Re-reading the slot through its own η-expansion is no change. -/
theorem WFF.bodyRepl_eta' [ModalSys.NoOpt] {V : Ctx} [V.NoSlots] {T : VarType} (Φ : WFF σ (V.insert
  (.bnd 0) T) 1) :
    WFF.bodyRepl (Term.eta (.root (.bnd 0)) T (Ctx.ref_insert_root V (.bnd 0) T)) Φ = Φ := by
  have e := Term.mono_eta (σ := σ) ((Ctx.empty_le V).insert (.bnd 0) T) (.root (.bnd 0)) T
    (Ctx.ref_insert_root _ _ _)
  rw [← e]
  exact WFF.bodyRepl_eta Φ

-- from `BBackTail`
/-- `ret_counitC`'s body over a leg's view `V`: necessarily, `ψ` of the object and the carrier. -/
def counitBodyC {V : Ctx} [V.NoSlots] {A C : VarType} {c₀ : Ann C}
    (bd : Term σ V.boxIn C c₀) (ψ : WFF σ (Ctx.empty.insert (.bnd 0) (.VTypeProd A C)) 1) :
    WFF σ (V.insert (.bnd 0) (.VTypeBox A)) 1 :=
  WFF.box (WFF.holeAt ((Ctx.NoSlots.slots (Γ := V)).insert (.VTypeBox A)).boxIn
    (Term.pair (Term.eta (VarSymb.root (.bnd 0)).inner A
        (Ctx.ref_inner (Ctx.ref_insert_root V (.bnd 0) (.VTypeBox A))))
      (Term.mono ((Ctx.le_insert (Ctx.NoSlots.slots (Γ := V)).root (.VTypeBox A)).boxIn)
        bd)) ψ)

-- from `BRetTruth`
/-! ## The returning possibility as a slot formula -/

section RetSlot

variable {Γ : Ctx} [Γ.NoSlots]

omit [ModalSys.NoFour] in
theorem slots_insert_boxIn : ((Γ.insert (.bnd 0) T).boxIn).SlotsFrom 1 :=
  ((Ctx.NoSlots.slots (Γ := Γ)).insert T).boxIn

/-- The body of a returning possibility, its slot moved one binder out (`bnd 0 ↦ bnd 1`), in the
    context with the value's slot. -/
def bodyUp {T : VarType} (S : RShape) (Φ : WFF σ (Γ.boxIn.insert (.bnd 0) S.ty) 1) :
    WFF σ ((Γ.insert (.bnd 0) T).boxIn.insert (.bnd 1) S.ty) 2 :=
  WFF.subst (VarSymb.shiftSlot id 0 1)
    ((Subst.idS σ (Γ.insert (.bnd 0) T).boxIn).under 0 1 S.ty (slots_insert_boxIn.root))
    (Subst.ok_under (Subst.ok_idS_le (Ctx.le_insert
      (Ctx.NoSlots.slots (Γ := Γ)).root T).boxIn) _ _)
    (Subst.coh_under (Subst.ok_idS_le (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).root T).boxIn)
      (Subst.coh_idS_le (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).root T).boxIn)
      (Ctx.NoSlots.slots (Γ := Γ)).boxIn _ _)
    ((Ctx.NoSlots.slots (Γ := Γ)).boxIn.insert _) (slots_insert_boxIn.insert _) Φ

/-- ⭐`◇[d ↦ z] Φ(d)` with the value `z` a slot: the slot formula of a returning possibility. -/
def WFF.retSlot (hS : ModalSys.BStrong = true) (S : RShape)
    (Φ : WFF σ (Γ.boxIn.insert (.bnd 0) S.ty) 1) : WFF σ (Γ.insert (.bnd 0) S.flat) 1 :=
  WFF.retS hS S (Term.eta (.root (.bnd 0)) S.flat (Ctx.ref_insert_root Γ (.bnd 0) S.flat))
    (bodyUp S Φ)

omit [ModalSys.NoFour] in
/-- ⭐Instantiating the slot formula of a returning possibility gives it, valued at the term. -/
theorem WFF.instantiate_retSlot (hS : ModalSys.BStrong = true) (S : RShape)
    (Φ : WFF σ (Γ.boxIn.insert (.bnd 0) S.ty) 1) {a : Ann S.flat} (z : Term σ Γ S.flat a) :
    WFF.instantiate Ctx.NoSlots.slots z (WFF.retSlot hS S Φ) = WFF.retS hS S z Φ := by
  unfold WFF.instantiate WFF.substRoot WFF.retSlot bodyUp
  simp only [WFF.subst]
  refine OutLeg.retS_congr (O := .nec) hS S
    (Term.subst_eta_tm _ _ _ _ _ _ z (Subst.at_single_root _ _)) ?_
  refine (WFF.subst_comp _ _ (Subst.idS σ _) _ _ _ _ Subst.ok_idS Subst.coh_idS _ _ _ ?_ Φ).trans
    (WFF.subst_id _ _ _ Φ)
  refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v U hlp hv => ?_
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    rw [Subst.comp_apply]
    rw [show Subst.under (Subst.idS σ (Γ.insert (.bnd 0) S.flat).boxIn) 0 1 S.ty
      slots_insert_boxIn.root (.root (.bnd 0)) = .ren (.root (.bnd 1)) from by slot_rfl]
    dsimp only [SubE.comp]
    change SubE.Sim U _ (Subst.under _ 1 0 _ _ (.root (.bnd 1)))
    rw [show ∀ θ h, Subst.under (σ := σ) (Δ := Γ.boxIn) θ 1 0 S.ty h (.root (.bnd 1)) =
      .ren (.root (.bnd 0)) from fun _ _ => Subst.under_slot _ _ _ _ _]
    exact .refl _
  · have hv' : Γ.boxIn v = some U := Ctx.insert_ne_some hv hvr
    have hrt : v.rt ≠ .bnd 0 := Ctx.ref_rt_ne
      ((Ctx.NoSlots.slots (Γ := Γ)).boxIn.rootFresh (le_refl 0))
      ((Ctx.ref_nonproj _ hlp).trans hv')
    change SubE.Sim U (Subst.idS σ _ v) ((Subst.under _ 0 1 _ _ v).comp _ _ _)
    rw [show Subst.under (Subst.idS σ (Γ.insert (.bnd 0) S.flat).boxIn) 0 1 S.ty
      slots_insert_boxIn.root v = .ren v from if_neg hvr]
    dsimp only [SubE.comp]
    rw [Subst.at_nonproj _ hlp]
    rw [show ∀ θ h, Subst.under (σ := σ) (Δ := Γ.boxIn) θ 1 0 S.ty h v =
      (θ v).mono (Ctx.le_insert h S.ty) from fun _ _ => if_neg (fun e => by
        rw [e, ((Ctx.NoSlots.slots (Γ := Γ)).boxIn.rootFresh (Nat.zero_le 1)).root] at hv'
        cases hv')]
    match v, hv' with
    | .step w .box, hv' =>
        have hw0 : w.rt ≠ .bnd 0 := hrt
        change SubE.Sim U _ (SubE.mono _ ((Subst.at _ w).unbox))
        rw [Subst.single_at_ne hw0]
        change SubE.Sim U (.ren (.step w .box)) (.ren w.inner)
        rw [VarSymb.inner_box (Ctx.boxIn_box hv').1]
        exact .refl _
    | .step w .keep, hv' =>
        have hw0 : w.rt ≠ .bnd 0 := hrt
        change SubE.Sim U _ (SubE.mono _ ((Subst.at _ w).keepE))
        rw [Subst.single_at_ne hw0]
        exact .refl _
    | .root _, hv' => cases hv'
    | .step _ .fst, hv' => cases hv'
    | .step _ .snd, hv' => cases hv'
    | .step _ .here, hv' => cases hv'
    | .step _ .dia, hv' => cases hv'

end RetSlot

/-! ## Along a witness: the slot formula -/

section RetxSlot

omit [ModalSys.NoFour] in
/-- ⭐**Substituting through a returning possibility along a witness the substitution fixes**: the
    witness stays, and the body goes under the witness's view. -/
theorem WFF.subst_retxS_fix {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d')
    (hS : ModalSys.BStrong = true) {y : VarSymb} (hy : ∃ Y, Γ.ref y = some (.VTypeDia Y))
    {S : RShape} {a : Ann S.flat} (t : Term σ Γ S.flat a)
    (Φ : WFF σ ((Γ.diaIn y).insert (.bnd d) S.ty) (d + 1)) (hιy : ι y = y)
    (hy' : ∃ Y, Δ.ref y = some (.VTypeDia Y))
    (hok : Subst.Ok ((Γ.diaIn y).insert (.bnd d) S.ty)
      ((θ.dia y y).under d d' S.ty (hΔ.diaIn y).root))
    (hcoh : Subst.Coh (VarSymb.shiftSlot ι d d') ((Γ.diaIn y).insert (.bnd d) S.ty)
      ((θ.dia y y).under d d' S.ty (hΔ.diaIn y).root)) :
    WFF.subst ι θ hθ hc hΓ hΔ (WFF.retxS hS y hy S t Φ) =
      WFF.retxS hS y hy' S (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d') ((θ.dia y y).under d d' S.ty (hΔ.diaIn y).root)
          hok hcoh ((hΓ.diaIn y).insert _) ((hΔ.diaIn y).insert _) Φ) := by
  have aux : ∀ (y₁ : VarSymb) (_e : y₁ = y) (P₁ : ∃ Y, Δ.ref y₁ = some (.VTypeDia Y))
      (OK₁ : Subst.Ok ((Γ.diaIn y).insert (.bnd d) S.ty)
        ((θ.dia y y₁).under d d' S.ty (hΔ.diaIn y₁).root))
      (COH₁ : Subst.Coh (VarSymb.shiftSlot ι d d') ((Γ.diaIn y).insert (.bnd d) S.ty)
        ((θ.dia y y₁).under d d' S.ty (hΔ.diaIn y₁).root)),
      WFF.retxS hS y₁ P₁ S (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d') ((θ.dia y y₁).under d d' S.ty (hΔ.diaIn y₁).root)
          OK₁ COH₁ ((hΓ.diaIn y).insert _) ((hΔ.diaIn y₁).insert _) Φ) =
      WFF.retxS hS y hy' S (Term.subst ι θ hθ hc t)
        (WFF.subst (VarSymb.shiftSlot ι d d') ((θ.dia y y).under d d' S.ty (hΔ.diaIn y).root)
          hok hcoh ((hΓ.diaIn y).insert _) ((hΔ.diaIn y).insert _) Φ) := by
    intro y₁ e _ _ _
    subst e
    rfl
  exact aux (ι y) hιy _ _ _

variable {Γ : Ctx} [Γ.NoSlots]

/-- The body of a returning possibility along `y`, its slot moved one binder out. -/
def bodyUpX {T : VarType} (y : VarSymb) (S : RShape)
    (Φ : WFF σ ((Γ.diaIn y).insert (.bnd 0) S.ty) 1) :
    WFF σ (((Γ.insert (.bnd 0) T).diaIn y).insert (.bnd 1) S.ty) 2 :=
  WFF.subst (VarSymb.shiftSlot id 0 1)
    ((Subst.idS σ ((Γ.insert (.bnd 0) T).diaIn y)).under 0 1 S.ty
      (((Ctx.NoSlots.slots (Γ := Γ)).insert T).diaIn y).root)
    (Subst.ok_under (Subst.ok_idS_le ((Ctx.le_insert
      (Ctx.NoSlots.slots (Γ := Γ)).root T).diaIn y)) _ _)
    (Subst.coh_under (Subst.ok_idS_le ((Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).root T).diaIn y))
      (Subst.coh_idS_le ((Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).root T).diaIn y))
      ((Ctx.NoSlots.slots (Γ := Γ)).diaIn y) _ _)
    (((Ctx.NoSlots.slots (Γ := Γ)).diaIn y).insert _)
    ((((Ctx.NoSlots.slots (Γ := Γ)).insert T).diaIn y).insert _) Φ

/-- ⭐`◇_y[d ↦ z] Φ(d)` with the value `z` a slot. -/
def WFF.retxSlot (hS : ModalSys.BStrong = true) (y : VarSymb)
    (hy : ∃ Y, Γ.ref y = some (.VTypeDia Y)) (S : RShape)
    (Φ : WFF σ ((Γ.diaIn y).insert (.bnd 0) S.ty) 1) : WFF σ (Γ.insert (.bnd 0) S.flat) 1 :=
  WFF.retxS hS y (hy.imp fun _ h => (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).root _).ref h) S
    (Term.eta (.root (.bnd 0)) S.flat (Ctx.ref_insert_root Γ (.bnd 0) S.flat)) (bodyUpX y S Φ)

omit [ModalSys.NoFour] in
/-- ⭐Instantiating the slot formula of a returning possibility along `y` gives it. -/
theorem WFF.instantiate_retxSlot (hS : ModalSys.BStrong = true) (y : VarSymb)
    (hy : ∃ Y, Γ.ref y = some (.VTypeDia Y)) (S : RShape)
    (Φ : WFF σ ((Γ.diaIn y).insert (.bnd 0) S.ty) 1) {a : Ann S.flat} (z : Term σ Γ S.flat a) :
    WFF.instantiate Ctx.NoSlots.slots z (WFF.retxSlot hS y hy S Φ) = WFF.retxS hS y hy S z Φ := by
  have hy0 : y.rt ≠ .bnd 0 := hy.elim fun _ h =>
    Ctx.ref_rt_ne ((Ctx.NoSlots.slots (Γ := Γ)).rootFresh (le_refl 0)) h
  have hιy : Subst.singleIdx (σ := σ) (Δ := Γ) (.bnd 0) (.tm z) y = y := if_neg hy0
  have hw : ((Subst.single (σ := σ) (Δ := Γ) (.bnd 0) (.tm z)).at y).idxAlong [] = y := by
    rw [Subst.single_at_ne hy0]
    rfl
  have hyS : ∃ Y, (Γ.insert (.bnd 0) S.flat).ref y = some (.VTypeDia Y) :=
    hy.imp fun _ h => (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).root _).ref h
  have hθ := Subst.ok_single (σ := σ) (r := .bnd 0) (Ctx.Le.refl Γ) (e := .tm z) (T := S.flat) rfl
  have hc := Subst.coh_single (σ := σ) ((Ctx.NoSlots.slots (Γ := Γ)).rootFresh (le_refl 0))
    (Ctx.Le.refl Γ) (e := .tm z) (T := S.flat) rfl
  obtain ⟨Y₀, hY₀⟩ := id hyS
  have hcoh := Subst.coh_under (Subst.ok_dia hθ hyS (hc y _ hY₀ [] (by up_free)))
    (Subst.coh_dia hθ hc hyS)
    (((Ctx.NoSlots.slots (Γ := Γ)).insert S.flat).diaIn y) S.ty
    ((Ctx.NoSlots.slots (Γ := Γ)).diaIn (Subst.singleIdx (.bnd 0) (.tm z) y)).root
  simp only [VarSymb.ext_nil] at hcoh
  rw [hιy] at hcoh
  unfold WFF.instantiate WFF.substRoot WFF.retxSlot
  rw [WFF.subst_retxS_fix _ _ _ _ _ hS hyS _ _ hιy hy (Subst.ok_under (Subst.ok_dia hθ hyS hw) _ _)
    hcoh]
  refine OutLeg.retS_congr (O := .pos y hy) hS S
    (Term.subst_eta_tm _ _ _ _ _ _ z (Subst.at_single_root _ _)) ?_
  unfold bodyUpX
  refine (WFF.subst_comp _ _ (Subst.idS σ _) _ _ _ _ Subst.ok_idS Subst.coh_idS _ _ _ ?_ Φ).trans
    (WFF.subst_id _ _ _ Φ)
  refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v U hlp hv => ?_
  by_cases hvr : v = .root (.bnd 0)
  · subst hvr
    rw [Subst.comp_apply]
    rw [show ∀ θ h, Subst.under (σ := σ) (Δ := (Γ.insert (.bnd 0) S.flat).diaIn y) θ 0 1 S.ty h
      (.root (.bnd 0)) = .ren (.root (.bnd 1)) from fun _ _ => Subst.under_slot _ _ _ _ _]
    dsimp only [SubE.comp]
    change SubE.Sim U _ (Subst.under _ 1 0 _ _ (.root (.bnd 1)))
    rw [show ∀ θ h, Subst.under (σ := σ) (Δ := Γ.diaIn y) θ 1 0 S.ty h (.root (.bnd 1)) =
      .ren (.root (.bnd 0)) from fun _ _ => Subst.under_slot _ _ _ _ _]
    exact .refl _
  · have hv' : (Γ.diaIn y) v = some U := Ctx.insert_ne_some hv hvr
    have hrt : v.rt ≠ .bnd 0 := Ctx.ref_rt_ne
      ((Ctx.NoSlots.slots (Γ := Γ)).diaIn y |>.rootFresh (le_refl 0))
      ((Ctx.ref_nonproj _ hlp).trans hv')
    change SubE.Sim U (Subst.idS σ _ v) ((Subst.under _ 0 1 _ _ v).comp _ _ _)
    rw [show ∀ θ h, Subst.under (σ := σ) (Δ := (Γ.insert (.bnd 0) S.flat).diaIn y) θ 0 1 S.ty h
      v = (θ v).mono (Ctx.le_insert h S.ty) from fun _ _ => if_neg hvr]
    dsimp only [Subst.idS, SubE.mono, SubE.comp]
    rw [Subst.at_nonproj _ hlp]
    rw [show ∀ θ h, Subst.under (σ := σ) (Δ := Γ.diaIn y) θ 1 0 S.ty h v =
      (θ v).mono (Ctx.le_insert h S.ty) from fun _ _ => if_neg (fun e => by
        rw [e, (((Ctx.NoSlots.slots (Γ := Γ)).diaIn y).rootFresh (Nat.zero_le 1)).root] at hv'
        cases hv')]
    match v, hv' with
    | .step u .at, hv' =>
        have := (Ctx.diaIn_at hv').1
        rw [show ModalSys.keepOpt = false by keepopt_off] at this
        cases this
    | .step u .dia, hv' =>
        obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hv'
        change SubE.Sim U _ (SubE.mono _ (if u = u then _ else _))
        rw [if_pos rfl, Subst.single_at_ne hy0]
        exact .refl _
    | .step u .box, hv' =>
        have hu0 : u.rt ≠ .bnd 0 := hrt
        change SubE.Sim U _ (SubE.mono _ (SubE.mono _ (Subst.at _ u).unbox))
        rw [Subst.single_at_ne hu0]
        change SubE.Sim U (.ren (.step u .box)) (.ren u.inner)
        rw [VarSymb.inner_box (Ctx.boxIn_box ((Ctx.ref_nonproj _ rfl).trans hv')).1]
        exact .refl _
    | .step u .keep, hv' =>
        have hu0 : u.rt ≠ .bnd 0 := hrt
        change SubE.Sim U _ (SubE.mono _ (SubE.mono _ (Subst.at _ u).keepE))
        rw [Subst.single_at_ne hu0]
        exact .refl _

end RetxSlot

-- from `BCompNamed`
/-! ## The slot formula along a leg -/

/-- The slot formula of a returning possibility along a leg: `WFF.retSlot` or `WFF.retxSlot`. -/
def _root_.V12M.OutLeg.retSlot {Γ : Ctx} [Γ.NoSlots] (hS : ModalSys.BStrong = true) :
    (O : OutLeg Γ) → (S : RShape) → WFF σ (O.view.insert (.bnd 0) S.ty) 1 →
      WFF σ (Γ.insert (.bnd 0) S.flat) 1
  | .nec, S, Φ => WFF.retSlot hS S Φ
  | .pos y hy, S, Φ => WFF.retxSlot hS y hy S Φ

omit [ModalSys.NoFour] in
theorem _root_.V12M.OutLeg.instantiate_retSlot {Γ : Ctx} [Γ.NoSlots]
    (hS : ModalSys.BStrong = true) :
    (O : OutLeg Γ) → (S : RShape) → (Φ : WFF σ (O.view.insert (.bnd 0) S.ty) 1) →
    {a : Ann S.flat} → (z : Term σ Γ S.flat a) →
    WFF.instantiate Ctx.NoSlots.slots z (O.retSlot hS S Φ) = O.retS hS S z Φ
  | .nec, S, Φ, _, z => WFF.instantiate_retSlot hS S Φ z
  | .pos y hy, S, Φ, _, z => WFF.instantiate_retxSlot hS y hy S Φ z

omit [ModalSys.NoFour] in
/-- Instantiating a slot formula along a leg whose value was replaced. -/
theorem _root_.V12M.OutLeg.instantiate_compSlot [ModalSys.NoOpt]
    {Γ : Ctx} [Γ.NoSlots] (hS : ModalSys.BStrong = true)
    (O : OutLeg Γ) (S : RShape) {C : VarType} {b : Ann S.flat}
    (X : Term σ (Γ.insert (.bnd 0) C) S.flat b) (Φ : WFF σ (O.view.insert (.bnd 0) S.ty) 1)
    {c : Ann C} (z : Term σ Γ C c) :
    WFF.instantiate Ctx.NoSlots.slots z (WFF.bodyRepl X (O.retSlot hS S Φ)) =
      O.retS hS S (Term.subst (Subst.singleIdx (.bnd 0) (.tm z)) (Subst.single (.bnd 0) (.tm z))
        (Subst.ok_single (Ctx.Le.refl Γ) rfl)
        (Subst.coh_single ((Ctx.NoSlots.slots (Γ := Γ)).rootFresh (le_refl 0)) (Ctx.Le.refl Γ)
          rfl) X) Φ :=
  (WFF.instantiate_bodyRepl X _ z).trans (OutLeg.instantiate_retSlot hS O S Φ _)

section CompNamed

variable {Γ : Ctx} [Γ.NoSlots] (hS : ModalSys.BStrong = true) {A : VarType}
  {cs : List (List Step)} {h : A.CompOk cs} (p : List Step) (h' : A.CompOk (p :: cs))

/-- ⭐The slot formula `◇^{boxC A (p :: cs)}[d ↦ ⟨V, z⟩] Φ(d)` along a leg, with `z` the slot. -/
def compSlot (O : OutLeg Γ) {a : Ann (A.compsFlat cs)} (V : Term σ Γ (A.compsFlat cs) a)
    (Φ : WFF σ (O.view.insert (.bnd 0) (.VTypeBox A)) 1) :
    WFF σ (Γ.insert (.bnd 0) ((A.compAt p).getD .VTypeOne)) 1 :=
  WFF.bodyRepl (Term.pair (Term.mono (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ)).root _) V)
      (Term.eta (.root (.bnd 0)) ((A.compAt p).getD .VTypeOne) (Ctx.ref_insert_root _ _ _)))
    (O.retSlot hS (.nec (.boxC A (p :: cs) h')) Φ)

end CompNamed

-- from `BRetOutC`
/-- ⭐The **unpacking map with companions**: each half with its companions (`fstC`, `sndC`). -/
def unpackG : (N : NShape) → ShapeMap σ N.packed N
  | .boxC A cs h => .id (.boxC A cs h)
  | .prod R S => .pair
      (.comp (.fstC R.packTy S.packTy R.packComps S.packComps R.packOk S.packOk) (unpackG R))
      (.comp (.sndC R.packTy S.packTy R.packComps S.packComps R.packOk S.packOk) (unpackG S))

end RetSlots

end BArrow

end V12M
