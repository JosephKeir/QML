import QML.QML_v13_CanonModel
import QML.QML_v13_Soundness

/-!
# QML v13 — ⭐the truth lemma

An environment over a world (`Over η w`) follows the path of worlds that `w` came from and sends
every name of the path to its own object.  Over a world, an address has its own name's object
(`Over.get`), a term has its object (`Over.interp`), and ⭐a formula of the top layer is true just
when it is in the world's theory (`Over.truth`), by induction on its size:
* `□`: the children (`World.box_iff`), each reached by extending the environment by its names;
* `∀`, `∃`: the named witnesses, and every object has a term;
* `◇⁰_y`: the witness has an object just when it is opened;
* `⇑`: the parent, with the same environment.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.KEdges] {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- An environment in the canonical model. -/
abbrev CEnv (σ : Signature) [Countable σ.FuncSyms] [Countable σ.RelSyms] := Env (cmodel σ)

/-- The world of a layer. -/
abbrev Env.wd (η : CEnv σ) (j : ℕ) : World σ := η.world j

/-- The names of the world's own layer have their own objects. -/
structure Named (η : CEnv σ) (u : World σ) : Prop where
  ref : ∀ (r : Root) (n : ℕ) (T : VarType) (h : (u.ctx n).ty (.root r) = some T),
    η.root r = some ⟨u, T, u.val T (Term.eta T _ h)⟩
  wit : ∀ (r : Root) (n : ℕ) (X : VarType), (u.ctx n).wit (.root r) = some X →
    ¬ u.Opened (.root r) → η.root r = none

theorem World.layer_of_ty {u : World σ} {r : Root} {n : ℕ} {T : VarType}
    (h : (u.ctx n).ty (.root r) = some T) : r.layer = u.top := Int.ofNat.inj (Ctx.ty_iff.mp h).1

theorem World.layer_of_wit {u : World σ} {r : Root} {n : ℕ} {T : VarType}
    (h : (u.ctx n).wit (.root r) = some T) : r.layer = u.top := Int.ofNat.inj (Ctx.wit_iff.mp h).1

theorem Frame.obj_inj {F : Frame.{0} σ} {w : F.W} {T : VarType} {x y : F.Dom T w}
    (h : (some ⟨w, T, x⟩ : Option F.Obj) = some ⟨w, T, y⟩) : x = y := by
  simpa using h

/-- ⭐**The environment is over the world**: the worlds it came through, every name its own
    object. -/
structure Over (η : CEnv σ) (w : World σ) : Prop where
  top : ∀ j, j ≤ w.top → (η.wd j).top = j
  last : η.wd w.top = w
  child : ∀ j, j + 1 ≤ w.top → (η.wd j).Child (η.wd (j + 1))
  named : ∀ j, j ≤ w.top → Named η (η.wd j)

namespace Over

variable {η : CEnv σ} {w : World σ}

/-- The environment is over the parent too. -/
theorem parent (h : Over η w) (h0 : 0 < w.top) :
    Over η (η.wd (w.top - 1)) ∧ (η.wd (w.top - 1)).Child w := by
  have ht := h.top (w.top - 1) (Nat.sub_le _ _)
  have hc := h.child (w.top - 1) (by omega)
  rw [show w.top - 1 + 1 = w.top by omega, h.last] at hc
  refine ⟨⟨fun j hj => h.top j (by omega), by rw [ht], fun j hj => h.child j (by omega),
    fun j hj => h.named j (by omega)⟩, hc⟩

/-- The languages below, along the path. -/
theorem lower : ∀ (d : ℕ) {w : World σ}, Over η w → ∀ j, j + d = w.top → ∀ n, ∃ m,
    Stack.Le ((w.L n).take (j + 1)) ((η.wd j).L m)
  | 0, w, h, j, e, n => by
      obtain rfl : j = w.top := by omega
      rw [h.last]
      exact ⟨n, Stack.take_le _ _⟩
  | d + 1, w, h, j, e, n => by
      obtain ⟨hp, hc⟩ := h.parent (by omega)
      have ht := h.top (w.top - 1) (Nat.sub_le _ _)
      obtain ⟨m, hm⟩ := hc.down n
      obtain ⟨m', hm'⟩ := lower d hp j (by omega) m
      refine ⟨m', Stack.Le.trans ?_ hm'⟩
      have := hm.take (j + 1)
      rwa [List.take_take, Nat.min_eq_left (by omega)] at this

theorem val_eta (u : World σ) (T : VarType) {v : VarSymb} {n m : ℕ}
    (h : (u.ctx n).ty v = some T) (h' : (u.ctx m).ty v = some T) :
    u.val T (Term.eta T v h) = u.val T (Term.eta T v h') := by
  rw [← u.val_mono T (Nat.le_max_left n m), ← u.val_mono T (Nat.le_max_right n m), Term.mono_eta,
    Term.mono_eta]

/-- The parent's typing of an address the child steps from. -/
theorem parent_ty {u u' : World σ} (hc : u'.Child u) {n : ℕ} {x : VarSymb} {U : VarType}
    (hx : (u.L n).ref x = some U) (hl : x.layer = (u'.top : ℤ)) :
    ∃ m, (u'.ctx m).ty x = some U := by
  obtain ⟨m, hm⟩ := hc.down n
  exact ⟨m, Ctx.ty_iff.mpr ⟨hl, hm.ref x (Stack.ref_take hx (Int.le_of_eq hl))⟩⟩

/-- ⭐**An address has its own name's object**, and an unopened witness none. -/
theorem get (h : Over η w) : ∀ (v : VarSymb) (j : ℕ), j ≤ w.top → v.layer = (j : ℤ) →
    (∀ (n : ℕ) (T : VarType) (hv : ((η.wd j).ctx n).ty v = some T),
      η.get v = some ⟨η.wd j, T, (η.wd j).val T (Term.eta T v hv)⟩) ∧
    (∀ (n : ℕ) (X : VarType), ((η.wd j).ctx n).wit v = some X → ¬ (η.wd j).Opened v →
      η.get v = none)
  | .root r, j, hj, hl =>
      ⟨fun n T hv => (h.named j hj).ref r n T hv, fun n X hX ho => (h.named j hj).wit r n X hX ho⟩
  | .step x s, j, hj, hl => by
      have ht := h.top j hj
      have hjn : (VarSymb.step x s).layer.toNat = j := by rw [hl]; exact Int.toNat_natCast j
      refine ⟨fun n T hv => ?_, fun n X hX ho => ?_⟩
      · obtain ⟨-, hr⟩ := Ctx.ty_iff.mp hv
        obtain ⟨U, hU, hs, -, -⟩ := Stack.ref_step_iff.mp hr
        rw [VarSymb.layer_step] at hl
        have h0 := (Stack.layerAt_isSome (Stack.ref_layerAt hU)).1
        rw [Env.get_step, hjn]
        rcases VarType.step_kEdges hs with rfl | rfl | rfl | rfl
        · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
          cases hs
          have hl' : x.layer = (j : ℤ) := by rw [← hl]; simp [Step.levels]
          have hx : ((η.wd j).ctx n).ty x = some _ :=
            Ctx.ty_iff.mpr ⟨by rw [hl']; congr; exact ht.symm, hU⟩
          rw [(get h x j hj hl').1 n _ hx]
          rfl
        · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
          cases hs
          have hl' : x.layer = (j : ℤ) := by rw [← hl]; simp [Step.levels]
          have hx : ((η.wd j).ctx n).ty x = some _ :=
            Ctx.ty_iff.mpr ⟨by rw [hl']; congr; exact ht.symm, hU⟩
          rw [(get h x j hj hl').1 n _ hx]
          rfl
        · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
          cases hs
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by simp only [Step.levels] at hl; omega⟩
          have hl' : x.layer = (i : ℤ) := by simp only [Step.levels] at hl; omega
          have hc := h.child i hj
          obtain ⟨m, hx⟩ := parent_ty hc hU (by rw [hl', h.top i (by omega)])
          rw [(get h x i (by omega) hl').1 m _ hx, Option.bind_some]
          refine ((cmodel σ).stepObj_box _ hc).trans ?_
          obtain ⟨M, hM⟩ := hc.push_le (Γ := (η.wd i).ctx m) rfl ((η.wd i).ctx_in m)
          refine congrArg (fun z => some (⟨η.wd (i + 1), T, z⟩ : (cmodel σ).frame.Obj)) ?_
          refine (World.necVal_ob hc (Term.eta (.VTypeBox T) x hx) hM).trans ?_
          simp only [Term.eta, Term.boxBody, Term.mono_eta]
          exact val_eta _ _ _ _
        · cases U <;> simp only [VarType.step, reduceCtorEq] at hs
          cases hs
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by simp only [Step.levels] at hl; omega⟩
          have hl' : x.layer = (i : ℤ) := by simp only [Step.levels] at hl; omega
          have hc := h.child i hj
          obtain ⟨m, hx⟩ := parent_ty hc hU (by rw [hl', h.top i (by omega)])
          rw [(get h x i (by omega) hl').1 m _ hx, Option.bind_some]
          have ho : (η.wd (i + 1)).Opened (.step x .dia) := by
            obtain ⟨_, hU', _, _, ho⟩ := Stack.ref_step_iff.mp hr
            have ho' := ho T (by rw [hU] at hU'; exact (Option.some.inj hU').symm) rfl
            refine ⟨n, ?_⟩
            rw [ht]
            have e : x.layer + Step.levels .dia = ((i + 1 : ℕ) : ℤ) := hl
            rwa [e] at ho'
          have hp : World.posExt ((η.wd i).ob (Term.eta (.VTypeDia T) x hx)) (η.wd (i + 1)) :=
            (World.posExt_ob _).mpr ⟨hc, ho⟩
          refine ((cmodel σ).stepObj_dia_pos _ hp).trans ?_
          obtain ⟨M, hM⟩ := ho.le (Γ := ((η.wd i).ctx m).push) hc.top.symm
            (hc.push_in (Γ := (η.wd i).ctx m) rfl ((η.wd i).ctx_in m))
          refine congrArg (fun z => some (⟨η.wd (i + 1), T, z⟩ : (cmodel σ).frame.Obj)) ?_
          refine (World.posVal_ob (Term.eta (.VTypeDia T) x hx) hp hM).trans ?_
          simp only [Term.eta, Term.diaBody, Term.mono_eta]
          exact val_eta _ _ _ _
      · obtain ⟨-, hw⟩ := Ctx.wit_iff.mp hX
        obtain ⟨hcs, -, A, hA, hs⟩ := Stack.wit_step_iff.mp hw
        rw [VarSymb.layer_step] at hl
        have h0 := (Stack.layerAt_isSome (Stack.ref_layerAt hA)).1
        rcases VarType.step_kEdges hs with rfl | rfl | rfl | rfl
        · cases hcs
        · cases hcs
        · cases hcs
        · cases hs
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by simp only [Step.levels] at hl; omega⟩
          have hl' : x.layer = (i : ℤ) := by simp only [Step.levels] at hl; omega
          have hc := h.child i hj
          obtain ⟨m, hx⟩ := parent_ty hc hA (by rw [hl', h.top i (by omega)])
          rw [Env.get_step, hjn, (get h x i (by omega) hl').1 m _ hx, Option.bind_some]
          exact (cmodel σ).stepObj_dia_neg _ fun hp => ho ((World.posExt_ob _).mp hp).2

/-- ⭐**The environment fits the world's language.** -/
theorem fits (h : Over η w) (n : ℕ) : η.Fits (w.L n) where
  rel k hk := h.child k (by rw [w.height] at hk; omega)
  decl r T hd := by
    have hr : r.layer ≤ w.top := by
      have := (Stack.layerAt_isSome (Stack.ref_layerAt (Stack.ref_of_decl hd))).2
      rw [w.height] at this
      simp only [VarSymb.layer] at this
      omega
    obtain ⟨m, hm⟩ := lower _ h r.layer (Nat.add_sub_cancel' hr) n
    have hty : ((η.wd r.layer).ctx m).ty (.root r) = some T := Ctx.ty_iff.mpr
      ⟨congrArg Nat.cast (h.top _ hr).symm, hm.ref _ (Stack.ref_take (Stack.ref_of_decl hd)
        (Int.le_refl _))⟩
    exact ⟨_, (h.named _ hr).ref r m T hty⟩
  wroot r X hX o ho := by
    have hr : r.layer ≤ w.top := by
      have := (Stack.layerAt_isSome (Stack.wit_layerAt hX)).2
      rw [w.height] at this
      simp only [VarSymb.layer] at this
      omega
    obtain ⟨m, hm⟩ := lower _ h r.layer (Nat.add_sub_cancel' hr) n
    have ht := h.top _ hr
    have hw' : ((η.wd r.layer).L m).wit (.root r) = some X :=
      hm.wit _ (Stack.wit_take hX (Int.le_refl _))
    have hwit : ((η.wd r.layer).ctx m).wit (.root r) = some X := Ctx.wit_iff.mpr
      ⟨congrArg Nat.cast ht.symm, hw'⟩
    by_cases hop : (η.wd r.layer).Opened (.root r)
    · obtain ⟨m', hm', ho'⟩ := hop.later m
      have hty : ((η.wd r.layer).ctx m').ty (.root r) = some X := Ctx.ty_iff.mpr
        ⟨congrArg Nat.cast ht.symm, Stack.ref_of_wit (((η.wd r.layer).mono hm').wit _ hw') (by
          rw [ht] at ho'; exact ho')⟩
      rw [(h.named _ hr).ref r m' X hty] at ho
      cases ho
      exact ⟨_, rfl⟩
    · rw [(h.named _ hr).wit r m X hwit hop] at ho
      cases ho
  opened y ho := by
    obtain ⟨X, hX⟩ := (w.wf n).2 y ho
    have hy := Stack.layerAt_isSome (Stack.wit_layerAt hX)
    have hr : y.layer.toNat ≤ w.top := by have := hy.2; rw [w.height] at this; omega
    have hl : y.layer = (y.layer.toNat : ℤ) := (Int.toNat_of_nonneg hy.1).symm
    obtain ⟨m, hm⟩ := lower _ h y.layer.toNat (Nat.add_sub_cancel' hr) n
    have ho' : ((η.wd y.layer.toNat).L m).isOpened y.layer y = true :=
      hm.isOpened (by rw [Stack.isOpened_take (Int.le_of_eq hl)]; exact ho)
    have hty : ((η.wd y.layer.toNat).ctx m).ty y = some X := Ctx.ty_iff.mpr
      ⟨hl.trans (congrArg Nat.cast (h.top _ hr).symm), Stack.ref_of_wit
        (hm.wit _ (Stack.wit_take hX (Int.le_of_eq hl))) ho'⟩
    rw [(h.get y _ hr hl).1 m X hty]
    rfl

end Over

/-! ## Into a child -/

open Classical in
/-- The object of a name of the world's own layer. -/
noncomputable def World.nameOb (v : World σ) (r : Root) : Option (cmodel σ).frame.Obj :=
  if h : ∃ (n : ℕ) (T : VarType), (v.ctx n).ty (.root r) = some T then
    some ⟨v, h.choose_spec.choose, v.val _ (Term.eta _ _ h.choose_spec.choose_spec)⟩
  else none

theorem World.nameOb_ref (v : World σ) {r : Root} {n : ℕ} {T : VarType}
    (h : (v.ctx n).ty (.root r) = some T) :
    v.nameOb r = some ⟨v, T, v.val T (Term.eta T _ h)⟩ := by
  have hex : ∃ (n : ℕ) (T : VarType), (v.ctx n).ty (.root r) = some T := ⟨n, T, h⟩
  unfold World.nameOb
  rw [dif_pos hex]
  have h' := hex.choose_spec.choose_spec
  have e : hex.choose_spec.choose = T := by
    have h₁ := (v.ctx_le (Nat.le_max_left n hex.choose)).ty h
    have h₂ := (v.ctx_le (Nat.le_max_right n hex.choose)).ty h'
    rw [h₁] at h₂
    exact (Option.some.inj h₂).symm
  have key : ∀ (U : VarType) (_ : U = T) (hU : (v.ctx hex.choose).ty (.root r) = some U),
      (some ⟨v, U, v.val U (Term.eta U _ hU)⟩ : Option (cmodel σ).frame.Obj) =
        some ⟨v, T, v.val T (Term.eta T _ h)⟩ := by
    intro U e hU
    subst e
    rw [Over.val_eta v _ hU h]
  exact key _ e h'

/-- ⭐**The environment extended to a child**: its world on top, with its names. -/
noncomputable def Env.ext (η : CEnv σ) (f : ℕ) (v : World σ) : CEnv σ where
  world i := if i ≤ f then η.world i else v
  root r := if r.layer ≤ f then η.root r else v.nameOb r

theorem Named.of_root {η η' : CEnv σ} {u : World σ} (h : Named η u)
    (e : ∀ r : Root, r.layer = u.top → η'.root r = η.root r) : Named η' u where
  ref r n T hr := by
    rw [e r (World.layer_of_ty hr)]
    exact h.ref r n T hr
  wit r n X hr ho := by
    rw [e r (World.layer_of_wit hr)]
    exact h.wit r n X hr ho

theorem World.named_nameOb {η : CEnv σ} {v : World σ}
    (e : ∀ r : Root, r.layer = v.top → η.root r = v.nameOb r) : Named η v where
  ref r n T hr := by
    rw [e r (World.layer_of_ty hr)]
    exact v.nameOb_ref hr
  wit r n X hr ho := by
    rw [e r (World.layer_of_wit hr)]
    unfold World.nameOb
    rw [dif_neg]
    rintro ⟨m, T, hT⟩
    obtain ⟨hl, hT'⟩ := Ctx.ty_iff.mp hT
    refine ho ⟨max n m, ?_⟩
    have hd := (v.mono (Nat.le_max_right n m)).ref _ hT'
    have hw := (v.mono (Nat.le_max_left n m)).wit _ (Ctx.wit_iff.mp hr).2
    have hl' : (r.layer : ℤ) = v.top := hl
    rcases Stack.ref_root hd with hd | ⟨-, ho⟩
    · obtain ⟨j, k | d⟩ := r
      · simp only [Stack.decl] at hd
        simp only [Stack.wit] at hw
        cases hℓ : (v.L (max n m))[j]? with
        | none => rw [hℓ] at hd; cases hd
        | some ℓ =>
            rw [hℓ] at hd hw
            dsimp only at hd hw
            cases he : ℓ.entries[k]? with
            | none => rw [he] at hd; cases hd
            | some e => rw [he] at hd hw; cases e <;> simp at hd hw
      · simp [Stack.wit] at hw
    · rw [← hl']; exact ho

namespace Over

variable {η : CEnv σ} {w : World σ}

theorem ext (h : Over η w) {v : World σ} (hv : w.Child v) : Over (η.ext w.top v) v := by
  have hlow : ∀ j, j ≤ w.top → (η.ext w.top v).wd j = η.wd j := fun j hj => if_pos hj
  have hhigh : (η.ext w.top v).wd (w.top + 1) = v := if_neg (by omega)
  refine ⟨fun j hj => ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hv.top] at hj
    rcases Nat.lt_or_ge w.top j with hlt | hge
    · obtain rfl : j = w.top + 1 := by omega
      rw [hhigh, hv.top]
    · rw [hlow j hge, h.top j hge]
  · rw [hv.top, hhigh]
  · rw [hv.top] at hj
    rw [hlow j (by omega)]
    rcases Nat.lt_or_ge j w.top with hlt | hge
    · rw [hlow (j + 1) hlt]
      exact h.child j hlt
    · obtain rfl : j = w.top := by omega
      rw [hhigh, h.last]
      exact hv
  · rw [hv.top] at hj
    rcases Nat.lt_or_ge w.top j with hlt | hge
    · obtain rfl : j = w.top + 1 := by omega
      rw [hhigh]
      exact World.named_nameOb fun r hr => if_neg (by rw [hr, hv.top]; omega)
    · rw [hlow j hge]
      exact (h.named j hge).of_root fun r hr => if_pos (by rw [hr, h.top j hge]; exact hge)

/-- The extended environment agrees with `□`'s. -/
theorem agree_push (η : CEnv σ) (v : World σ) (Γ : Ctx) :
    Env.Agree Γ.push (η.push Γ.focus v) (η.ext Γ.focus v) := by
  refine ⟨fun i _ => rfl, fun r _ hr => ?_⟩
  have hl : r.layer ≤ Γ.focus := by
    obtain ⟨T, hT | hT⟩ := hr
    · exact (Stack.decl_push Γ.wf hT).1
    · exact (Stack.wit_root_push Γ.wf hT).1
  change (if r.layer ≤ Γ.focus then _ else _) = if r.layer ≤ Γ.focus then _ else _
  rw [if_pos hl, if_pos hl]

theorem agree_openW (η : CEnv σ) (v : World σ) (Γ : Ctx) (y : VarSymb) :
    Env.Agree (Γ.push.openW y) (η.push Γ.focus v) (η.ext Γ.focus v) := by
  refine ⟨fun i _ => rfl, fun r hl hr => (agree_push η v Γ).root r hl ?_⟩
  obtain ⟨T, hT⟩ := hr
  rw [Ctx.openW_layers, Stack.decl_openAt, Stack.wit_root_openAt] at hT
  exact ⟨T, hT⟩

end Over

/-! ## Values of terms -/

theorem Model.boxVal_eq {M : Model.{0} σ} {A : VarType} {w : M.frame.W}
    {I : M.frame.W → Option M.frame.Obj} (n : M.frame.Nec A w)
    (h : ∀ v (hv : M.frame.R w v), I v = some ⟨v, A, M.necEval n v hv⟩) :
    M.boxVal A w I = some ⟨w, .VTypeBox A, n⟩ := by
  have hex : ∃ n : M.frame.Nec A w, ∀ v (hv : M.frame.R w v), I v = some ⟨v, A, M.necEval n v hv⟩ :=
    ⟨n, h⟩
  unfold Model.boxVal
  rw [dif_pos hex]
  have e : hex.choose = n := M.nec_inj fun v hv =>
    Frame.obj_inj ((hex.choose_spec v hv).symm.trans (h v hv))
  rw [e]

theorem Model.diaVal_eq {M : Model.{0} σ} {A X : VarType} {w w' : M.frame.W} {p : M.frame.Pos X w'}
    {I : M.frame.W → Option M.frame.Obj} (q : M.frame.Pos A w)
    (he : ∀ v, M.posExt q v ↔ M.posExt p v)
    (h : ∀ v (hv : M.posExt q v), I v = some ⟨v, A, M.posVal q v hv⟩) :
    M.diaVal A w (some ⟨w', .VTypeDia X, p⟩) I = some ⟨w, .VTypeDia A, q⟩ := by
  have hex : ∃ q : M.frame.Pos A w, (∀ v, M.posExt q v ↔ M.posExt p v) ∧
      ∀ v (hv : M.posExt q v), I v = some ⟨v, A, M.posVal q v hv⟩ := ⟨q, he, h⟩
  unfold Model.diaVal
  dsimp only
  rw [dif_pos hex]
  have e : hex.choose = q := M.pos_inj (fun v => (hex.choose_spec.1 v).trans (he v).symm)
    fun v hp hq => Frame.obj_inj ((hex.choose_spec.2 v hp).symm.trans (h v hq))
  rw [e]

mutual
  /-- A function application's function, on objects of terms. -/
  theorem Over.interpF {Γ : Ctx} : ∀ {k : ℕ} (g : Func σ Γ k) {η : CEnv σ} {w : World σ}
      (_ : Over η w) {n : ℕ} (hn : Γ.Le (w.ctx n)),
      ∃ G : (Fin k → w.Obj .Var) → w.Obj .Var, Func.interp η g = some ⟨w, G⟩ ∧
        ∀ {m : ℕ} (l : n ≤ m) (ts : Fin k → Term σ (w.ctx m) .Var), G (fun i => w.ob (ts i)) =
          w.ob (.func ((Spine.ofFn ts).fill (Func.mono (hn.trans (w.ctx_le l)) g)))
    | _, .F ⟨f, rfl⟩, η, w, h, n, hn => by
        have e : η.world Γ.focus = w := by rw [hn.focus]; exact h.last
        refine ⟨fun args => w.funcObj f args, ?_, fun l ts => World.funcObj_ob f ts⟩
        simp only [Func.interp]
        rw [e]
        rfl
    | k, .eval g t, η, w, h, n, hn => by
        obtain ⟨G, hG, hG'⟩ := Over.interpF g h hn
        refine ⟨fun args => G (Fin.cons (w.ob (Term.mono hn t)) args), ?_, fun {m} l ts => ?_⟩
        · simp only [Func.interp, hG, Option.bind_some, Over.interp t h hn]
          exact congrArg (Option.map _)
            (Frame.Obj.as_mk (F := (cmodel σ).frame) (w.val .Var (Term.mono hn t)))
        · have e : (Fin.cons (w.ob (Term.mono hn t)) fun i => w.ob (ts i) :
              Fin (k + 1) → w.Obj .Var) =
              fun i => w.ob ((Fin.cons (Term.mono (hn.trans (w.ctx_le l)) t) ts :
                Fin (k + 1) → Term σ (w.ctx m) .Var) i) := funext fun i => by
            refine Fin.cases ?_ (fun i => ?_) i
            · rw [Fin.cons_zero, Fin.cons_zero]
              exact ((congrArg w.ob (Term.mono_mono hn (w.ctx_le l) t).symm).trans
                (World.ob_mono l _)).symm
            · rw [Fin.cons_succ, Fin.cons_succ]
          change G (Fin.cons _ fun i => w.ob (ts i)) = _
          rw [e, hG' l]
          rfl

  /-- ⭐**A term's value is its object.** -/
  theorem Over.interp {Γ : Ctx} : ∀ {T : VarType} (t : Term σ Γ T) {η : CEnv σ} {w : World σ}
      (_ : Over η w) {n : ℕ} (hn : Γ.Le (w.ctx n)),
      Term.interp η t = some ⟨w, T, w.val T (Term.mono hn t)⟩
    | _, .var v hv, η, w, h, n, hn => by
        have hv' := hn.ty hv
        have hl : v.layer = (w.top : ℤ) := (Ctx.ty_iff.mp hv').1
        have := (h.get v w.top (Nat.le_refl _) hl).1
        rw [h.last] at this
        exact this n .Var hv'
    | _, .func f, η, w, h, n, hn => by
        obtain ⟨G, hG, hG'⟩ := Over.interpF f h hn
        simp only [Term.interp, hG, Option.map_some]
        have := hG' (Nat.le_refl n) Fin.elim0
        refine congrArg (fun z => some (⟨w, .Var, z⟩ : (cmodel σ).frame.Obj)) ?_
        refine Eq.trans (congrArg G (funext fun i => i.elim0)) this
    | _, .unit, η, w, h, n, hn => by
        simp only [Term.interp]
        rw [show η.world Γ.focus = w by rw [hn.focus]; exact h.last]
        rfl
    | _, .pair s t, η, w, h, n, hn => Term.interp_pair (Over.interp s h hn) (Over.interp t h hn)
    | _, .boxtm (A := A) t, η, w, h, n, hn => by
        have e : η.world Γ.focus = w := by rw [hn.focus]; exact h.last
        simp only [Term.interp]
        rw [e]
        refine Model.boxVal_eq (M := cmodel σ) (w.ob (Term.mono hn (.boxtm t))) fun v hv => ?_
        obtain ⟨m, hm⟩ := World.Child.push_le hv (Γ := w.ctx n) rfl (w.ctx_in n)
        have hf : Γ.focus = w.top := hn.focus
        have ho := h.ext hv
        rw [← hf] at ho
        rw [Term.interp_agree (Over.agree_push η v Γ) t, Over.interp t ho (hn.push.trans hm)]
        refine congrArg (fun z => some (⟨v, A, z⟩ : (cmodel σ).frame.Obj)) ?_
        refine Eq.trans ?_ (World.necVal_ob hv (Term.mono hn (.boxtm t)) hm).symm
        exact congrArg (v.val A) (Term.mono_mono _ _ _).symm
    | _, .diatm (A := A) x hx t, η, w, h, n, hn => by
        have e : η.world Γ.focus = w := by rw [hn.focus]; exact h.last
        have hf : Γ.focus = w.top := hn.focus
        obtain ⟨X, hX⟩ := hx
        have hX' := hn.ty hX
        have hl : x.layer = (w.top : ℤ) := (Ctx.ty_iff.mp hX').1
        have hg := (h.get x w.top (Nat.le_refl _) hl).1
        rw [h.last] at hg
        simp only [Term.interp]
        rw [e, hg n _ hX']
        refine Model.diaVal_eq (M := cmodel σ) (w.ob (Term.mono hn (.diatm x ⟨X, hX⟩ t)))
          (fun v => (World.posExt_ob _).trans (World.posExt_ob (Term.eta (.VTypeDia X) x hX')).symm)
          fun v hp => ?_
        obtain ⟨hv, ho⟩ := (World.posExt_ob _).mp hp
        obtain ⟨m, hm⟩ := ho.le (Γ := (w.ctx n).push) hv.top.symm
          (hv.push_in (Γ := w.ctx n) rfl (w.ctx_in n))
        have ho' := h.ext hv
        rw [← hf] at ho'
        rw [Term.interp_agree (Over.agree_openW η v Γ _) t,
          Over.interp t ho' ((hn.push.openW _).trans hm)]
        refine congrArg (fun z => some (⟨v, A, z⟩ : (cmodel σ).frame.Obj)) ?_
        refine Eq.trans ?_ (World.posVal_ob (Term.mono hn (.diatm x ⟨X, hX⟩ t)) hp hm).symm
        exact congrArg (v.val A) (Term.mono_mono _ _ _).symm
end

/-- A relation application's predicate, on objects of terms. -/
theorem Over.interpR {Γ : Ctx} : ∀ {k : ℕ} (ρ : Rel σ Γ k) {η : CEnv σ} {w : World σ}
    (_ : Over η w) {n : ℕ} (hn : Γ.Le (w.ctx n)),
    ∃ P : (Fin k → w.Obj .Var) → Prop, Rel.interp η ρ = some ⟨w, P⟩ ∧
      ∀ {m : ℕ} (l : n ≤ m) (ts : Fin k → Term σ (w.ctx m) .Var), P (fun i => w.ob (ts i)) ↔
        w.Th (Γ := w.ctx m)
          (.atom ((Spine.ofFn ts).fillR (Rel.mono (hn.trans (w.ctx_le l)) ρ)))
  | _, .R ⟨r, rfl⟩, η, w, h, n, hn => by
      have e : η.world Γ.focus = w := by rw [hn.focus]; exact h.last
      refine ⟨fun args => w.relObj r args, ?_, fun l ts => World.relObj_ob r ts⟩
      simp only [Rel.interp]
      rw [e]
      rfl
  | k, .eval ρ t, η, w, h, n, hn => by
      obtain ⟨P, hP, hP'⟩ := Over.interpR ρ h hn
      refine ⟨fun args => P (Fin.cons (w.ob (Term.mono hn t)) args), ?_, fun {m} l ts => ?_⟩
      · simp only [Rel.interp, hP, Option.bind_some, Over.interp t h hn]
        exact congrArg (Option.map _)
          (Frame.Obj.as_mk (F := (cmodel σ).frame) (w.val .Var (Term.mono hn t)))
      · have e : (Fin.cons (w.ob (Term.mono hn t)) fun i => w.ob (ts i) :
            Fin (k + 1) → w.Obj .Var) =
            fun i => w.ob ((Fin.cons (Term.mono (hn.trans (w.ctx_le l)) t) ts :
              Fin (k + 1) → Term σ (w.ctx m) .Var) i) := funext fun i => by
          refine Fin.cases ?_ (fun i => ?_) i
          · rw [Fin.cons_zero, Fin.cons_zero]
            exact ((congrArg w.ob (Term.mono_mono hn (w.ctx_le l) t).symm).trans
              (World.ob_mono l _)).symm
          · rw [Fin.cons_succ, Fin.cons_succ]
        change P (Fin.cons _ fun i => w.ob (ts i)) ↔ _
        rw [e, hP' l]
        rfl

/-! ## The quantifiers at a world -/

namespace World

variable {w : World σ}

/-- From `¬∀x φ`, `∃x ¬φ`. -/
def _root_.V13.Proof.ex_neg {Γ : Ctx} (hw : Γ.Wf) {H : List (Hyp σ)} {T : VarType}
    {φ : WFF σ (Γ.bind 0 T) 1} (p : Proof σ Γ H (.neg (.all T φ))) :
    Proof σ Γ H (.ex T φ.neg) :=
  .or_elim (.lem (.ex T φ.neg)) (Proof.hyp List.mem_cons_self)
    (.bot_elim rfl _ (.imp_elim (Proof.lift p) (.all_intro hw (.or_elim (.lem (WFF.instFresh hw φ))
      (Proof.hyp List.mem_cons_self) (.bot_elim rfl _ (.imp_elim
        (.ax (List.mem_cons_of_mem _ List.mem_cons_self) (Γ.le_addEntry _))
        (.ex_intro (hw.addEntry _) _ (Proof.hyp List.mem_cons_self))))))))

theorem ex_iff {n : ℕ} {T : VarType} {φ : WFF σ ((w.ctx n).bind 0 T) 1} :
    w.Th (Γ := w.ctx n) (.ex T φ) ↔ ∃ (m : ℕ) (h : n ≤ m) (t : Term σ (w.ctx m) T),
      w.Th (WFF.inst (w.ctx_wf m).2 (w.ctx_wf m).1 (φ.mono ((w.ctx_le h).bind 0 T)) t) :=
  ⟨w.henkin n T φ, fun ⟨m, h, t, ht⟩ => Holds.of_mono (w.ctx_le h)
    (ht.map (.ex_intro (w.ctx_wf m) t (Proof.hyp List.mem_cons_self)))⟩

theorem all_iff {n : ℕ} {T : VarType} {φ : WFF σ ((w.ctx n).bind 0 T) 1} :
    w.Th (Γ := w.ctx n) (.all T φ) ↔ ∀ (m : ℕ) (h : n ≤ m) (t : Term σ (w.ctx m) T),
      w.Th (WFF.inst (w.ctx_wf m).2 (w.ctx_wf m).1 (φ.mono ((w.ctx_le h).bind 0 T)) t) := by
  refine ⟨fun ha m h t => (ha.mono (w.ctx_le h) (w.ctx_in m)).map
    (.all_elim (w.ctx_wf m) t (Proof.hyp List.mem_cons_self)), fun h => ?_⟩
  by_contra hn
  have h₁ := (neg_iff (Γ := w.ctx n) rfl (w.ctx_in n)).mpr hn
  obtain ⟨m, hm, t, ht⟩ := w.henkin n T φ.neg
    (h₁.map (Proof.ex_neg (w.ctx_wf n) (Proof.hyp List.mem_cons_self)))
  exact w.con _ (ht.map₂ (h m hm t) (.imp_elim (Proof.hyp List.mem_cons_self)
    (Proof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- Every object is a term's, at a late stage. -/
theorem exists_val_ge (T : VarType) (x : (cframe σ).Dom T w) (n₀ : ℕ) :
    ∃ (n : ℕ) (_ : n₀ ≤ n) (t : Term σ (w.ctx n) T), x = w.val T t := by
  obtain ⟨n, t, rfl⟩ := exists_val T x
  exact ⟨max n₀ n, Nat.le_max_left _ _, Term.mono (w.ctx_le (Nat.le_max_right _ _)) t,
    (val_mono T (Nat.le_max_right n₀ n) t).symm⟩

end World

/-! ## Truth -/

/-- Satisfaction at an instance is satisfaction at the term's object. -/
theorem Over.sat_inst {η : CEnv σ} {w : World σ} (h : Over η w) {Γ : Ctx} {T : VarType}
    (φ : WFF σ (Γ.bind 0 T) 1) {n : ℕ} (hn : Γ.Le (w.ctx n)) (t : Term σ (w.ctx n) T) :
    sat η (WFF.inst (w.ctx_wf n).2 (w.ctx_wf n).1 (φ.mono (hn.bind 0 T)) t) ↔
      sat (η.set ⟨Γ.focus, .bnd 0⟩ ⟨w, T, w.val T t⟩) φ := by
  have hi := Over.interp t h (Ctx.Le.refl (w.ctx n))
  rw [Term.mono_self] at hi
  refine (V13.sat_inst (cmodel σ).full (h.fits n) (w.ctx_wf n) _ t hi).trans ?_
  rw [sat_mono, hn.focus]

/-- ⭐⭐**The truth lemma**: over a world, a formula of the top layer is true just when it is in the
    world's theory. -/
theorem Over.truth : ∀ (N : ℕ) {Γ : Ctx} (φ : WFF σ Γ 0), φ.size ≤ N → ∀ {η : CEnv σ}
    {w : World σ}, Over η w → ∀ {n : ℕ}, Γ.Le (w.ctx n) → (sat η φ ↔ w.Th φ) := by
  intro N
  induction N with
  | zero =>
      intro Γ φ hs η w h n hn
      have hin : Γ.layers.In w.toChain := ⟨n, hn.layers⟩
      cases φ with
      | atom ρ =>
          obtain ⟨P, hP, hP'⟩ := Over.interpR ρ h hn
          have := hP' (Nat.le_refl n) Fin.elim0
          refine Iff.trans ?_ (this.trans (Holds.mono_iff hn (w.ctx_in n)
            (φ := .atom ρ)))
          refine ⟨fun ⟨Q, hQ, hq⟩ => ?_, fun hq => ⟨_, hP, ?_⟩⟩
          · rw [hP] at hQ
            cases hQ
            exact (congrArg P (funext fun i => i.elim0)).mp hq
          · exact (congrArg P (funext fun i => i.elim0)).mpr hq
      | eq s t =>
          refine Iff.trans ?_ (((World.val_eq_iff .Var).trans (Holds.mono_iff hn (w.ctx_in n)
            (φ := .eq s t))))
          simp only [sat, Over.interp s h hn, Over.interp t h hn]
          refine ⟨fun ⟨o, h₁, h₂⟩ => ?_, fun e => ⟨_, rfl, by rw [e]⟩⟩
          exact Frame.obj_inj (F := (cmodel σ).frame) (h₁.trans h₂.symm)
      | top => exact ⟨fun _ => .thm hin .top_intro, fun _ => trivial⟩
      | bot => exact ⟨fun h => h.elim, fun h => w.con _ h⟩
      | _ => simp [WFF.size] at hs
  | succ N ih =>
      intro Γ φ hs η w h n hn
      have hin : Γ.layers.In w.toChain := ⟨n, hn.layers⟩
      have hf : Γ.focus = w.top := hn.focus
      have e : η.world Γ.focus = w := by rw [hf]; exact h.last
      cases φ with
      | atom ρ => exact ih (.atom ρ) (Nat.zero_le _) h hn
      | eq s t => exact ih (.eq s t) (Nat.zero_le _) h hn
      | top => exact ih .top (Nat.zero_le _) h hn
      | bot => exact ih .bot (Nat.zero_le _) h hn
      | and φ ψ =>
          simp only [WFF.size] at hs
          exact (and_congr (ih φ (by omega) h hn) (ih ψ (by omega) h hn)).trans World.and_iff.symm
      | or φ ψ =>
          simp only [WFF.size] at hs
          exact (or_congr (ih φ (by omega) h hn) (ih ψ (by omega) h hn)).trans
            (World.or_iff hf hin).symm
      | imp φ ψ =>
          simp only [WFF.size] at hs
          exact (imp_congr (ih φ (by omega) h hn) (ih ψ (by omega) h hn)).trans
            (World.imp_iff hf hin).symm
      | all T φ =>
          simp only [WFF.size] at hs
          refine Iff.trans ?_ (World.all_iff.symm.trans (Holds.mono_iff hn (w.ctx_in n)
            (φ := .all T φ)))
          simp only [sat]
          rw [e]
          have key : ∀ (m : ℕ) (l : n ≤ m) (t : Term σ (w.ctx m) T),
              sat (η.set ⟨Γ.focus, .bnd 0⟩ ⟨w, T, w.val T t⟩) φ ↔
                w.Th (WFF.inst (w.ctx_wf m).2 (w.ctx_wf m).1
                  ((φ.mono (hn.bind 0 T)).mono ((w.ctx_le l).bind 0 T)) t) := fun m l t => by
            rw [WFF.mono_mono, ← h.sat_inst φ (hn.trans (w.ctx_le l)) t]
            have hsz := WFF.size_inst (w.ctx_wf m) (φ.mono ((hn.trans (w.ctx_le l)).bind 0 T)) t
            rw [WFF.size_mono] at hsz
            exact ih _ (by omega) h (Ctx.Le.refl _)
          refine ⟨fun ha m l t => (key m l t).mp (ha _), fun ha x => ?_⟩
          obtain ⟨m, l, t, rfl⟩ := World.exists_val_ge T x n
          exact (key m l t).mpr (ha m l t)
      | ex T φ =>
          simp only [WFF.size] at hs
          refine Iff.trans ?_ (World.ex_iff.symm.trans (Holds.mono_iff hn (w.ctx_in n)
            (φ := .ex T φ)))
          simp only [sat]
          rw [e]
          have key : ∀ (m : ℕ) (l : n ≤ m) (t : Term σ (w.ctx m) T),
              sat (η.set ⟨Γ.focus, .bnd 0⟩ ⟨w, T, w.val T t⟩) φ ↔
                w.Th (WFF.inst (w.ctx_wf m).2 (w.ctx_wf m).1
                  ((φ.mono (hn.bind 0 T)).mono ((w.ctx_le l).bind 0 T)) t) := fun m l t => by
            rw [WFF.mono_mono, ← h.sat_inst φ (hn.trans (w.ctx_le l)) t]
            have hsz := WFF.size_inst (w.ctx_wf m) (φ.mono ((hn.trans (w.ctx_le l)).bind 0 T)) t
            rw [WFF.size_mono] at hsz
            exact ih _ (by omega) h (Ctx.Le.refl _)
          refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨m, l, t, ht⟩ => ⟨_, (key m l t).mpr ht⟩⟩
          obtain ⟨m, l, t, rfl⟩ := World.exists_val_ge T x n
          exact ⟨m, l, t, (key m l t).mp hx⟩
      | box φ =>
          simp only [WFF.size] at hs
          refine Iff.trans ?_ (World.box_iff hf hin).symm
          simp only [sat]
          rw [e]
          refine forall_congr' fun v => forall_congr' fun hv => ?_
          obtain ⟨m, hm⟩ := World.Child.push_le hv hf hin
          have ho := h.ext hv
          rw [← hf] at ho
          exact (sat_agree φ (Over.agree_push η v Γ)).trans (ih φ (by omega) ho hm)
      | optx y hy φ =>
          simp only [WFF.size] at hs
          refine Iff.trans ?_ (World.optx_iff hf hin).symm
          obtain ⟨X, hX⟩ := hy
          have hX' := hn.witF hX
          have hl : y.layer = (w.top : ℤ) := (Ctx.wit_iff.mp hX').1
          have hg := h.get y w.top (Nat.le_refl _) hl
          rw [h.last] at hg
          have hiff : (η.get y).isSome ↔ w.Opened y := by
            constructor
            · intro hs
              by_contra hno
              rw [hg.2 n X hX' hno] at hs
              cases hs
            · intro ho
              obtain ⟨m, hm, ho'⟩ := ho.later n
              have hty : (w.ctx m).ty y = some X := Ctx.ty_iff.mpr ⟨hl, Stack.ref_of_wit
                ((w.mono hm).wit _ (Ctx.wit_iff.mp hX').2) (by rw [hl]; exact ho')⟩
              rw [hg.1 m X hty]
              rfl
          simp only [sat]
          constructor
          · rintro ⟨h₁, h₂⟩
            have ho := hiff.mp h₁
            obtain ⟨m, hm⟩ := ho.le hf hin
            exact ⟨ho, (ih φ (by omega) h hm).mp h₂⟩
          · rintro ⟨ho, h₂⟩
            obtain ⟨m, hm⟩ := ho.le hf hin
            exact ⟨hiff.mpr ho, (ih φ (by omega) h hm).mpr h₂⟩
      | up hh φ =>
          simp only [WFF.size] at hs
          have h0 : 0 < w.top := hf ▸ hh
          obtain ⟨hp, hc⟩ := h.parent h0
          refine Iff.trans ?_ (hc.up_iff hf hin hh).symm
          simp only [sat]
          obtain ⟨m, hm⟩ := hc.down_in hf hin
          have hfd : Γ.down.trunc.focus = (η.wd (w.top - 1)).top := by
            change Γ.focus - 1 = _
            rw [h.top _ (Nat.sub_le _ _), hf]
          refine Iff.trans ?_ (ih (WFF.restrict φ) (by rw [WFF.size_restrict]; omega) hp
            (n := m) ⟨hfd, hm⟩)
          conv => lhs; rw [← WFF.restrict_mono φ]
          exact sat_mono _ _ _

end V13
