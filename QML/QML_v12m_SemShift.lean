import QML.QML_v12m_SemCollapse

/-!
# QML v12m — semantics of shifting (weak 4)

Shifting moves syntax one view further in.  Semantically it changes nothing, provided the two
environments agree across the shift (`Env.ShiftAgree`): every reachable address of the first view
has the value of its shifted address.

* Agreement passes into `□` and `◇_x` views and under binders.
* ⭐`Env.shiftAgree_twoBox`: under 4, the `□` view pushed to a world `s` two steps away agrees,
  across the shift, with the `□□` view pushed through the intermediate world `v` — `u.box` is `u`
  read at `s`, which is `u` kept at `v` and read at `s` (`u.keep.box`).
* ⭐`interp_shift`, ⭐`sat_shift`; hence `sat_shift_twoBox`, the semantic content of the 4 rule.
-/

namespace V12M

variable [ModalSys]

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-! ## Agreement across a shift -/

/-- Two environments at one world agree across a shift: on objects, and (4 with `Opt`, docs
    §12.53) on witnesses, the parent's `y` read as its shifted witness `y.shiftW k`.  Witnesses
    are read only by `◇⁰`, which exists with `Opt` on, so their agreement is asked only then. -/
structure Env.ShiftAgree {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Ctx.Shifts k Γ₁ Γ₂) {w : M.frame.W}
    (env₁ : M.Env Γ₁ w) (env₂ : M.Env Γ₂ w) : Prop where
  val : ∀ v T (hv : Γ₁.ref v = some T), env₁.ref v hv = env₂.ref (v.shift k) (h v T hv)
  wit : ModalSys.Opt = true → ∀ y X (hy : Γ₁.wit y = some X),
    env₁.wit y X hy = env₂.wit (y.shiftW k) X (h.wit y X hy)

instance {k : ℕ} {Γ₁ Γ₂ : Ctx} {h : Ctx.Shifts k Γ₁ Γ₂} {w : M.frame.W} {env₁ : M.Env Γ₁ w}
    {env₂ : M.Env Γ₂ w} : CoeFun (Env.ShiftAgree h env₁ env₂)
      (fun _ => ∀ v T (hv : Γ₁.ref v = some T), env₁.ref v hv = env₂.ref (v.shift k) (h v T hv)) :=
  ⟨Env.ShiftAgree.val⟩

omit [ModalSys] in
theorem _root_.V12M.Shp.map_comp.{y} {L L' L'' : Type y} (g : L → L') (g' : L' → L'') :
    ∀ {A : VarType} (a : Shp L A), (a.map g).map g' = a.map (g' ∘ g)
  | _, .var => rfl
  | _, .one => rfl
  | _, .prod a b => by simp only [Shp.map]; rw [Shp.map_comp g g' a, Shp.map_comp g g' b]
  | _, .box a => by simp only [Shp.map]; rw [Shp.map_comp g g' a]
  | _, .dia _ a => by simp only [Shp.map]; rw [Shp.map_comp g g' a]; rfl

omit [ModalSys] in
theorem _root_.V12M.Shp.map_congr'.{y} {L L' : Type y} {g g' : L → L'}
    (h : ∀ ℓ, g ℓ = g' ℓ) :
    ∀ {A : VarType} (a : Shp L A), a.map g = a.map g'
  | _, .var => rfl
  | _, .one => rfl
  | _, .prod a b => by simp only [Shp.map]; rw [Shp.map_congr' h a, Shp.map_congr' h b]
  | _, .box a => by simp only [Shp.map]; rw [Shp.map_congr' h a]
  | _, .dia ℓ a => by simp only [Shp.map]; rw [Shp.map_congr' h a, h]

/-- Restricting a leaf along two arrows is restricting it along their composite. -/
theorem keepAlong_keepAlong (hF : ModalSys.Four = true) {w : M.frame.W} (v : M.frame.Acc w)
    (s : M.frame.Acc v.1) (ℓ : M.frame.Leaf M.RootPoss w) :
    Arrows.Leaf.keepAlong hF s (Arrows.Leaf.keepAlong hF v ℓ) =
      Arrows.Leaf.keepAlong hF ⟨s.1, ⟨M.frame.trans hF v.2.down s.2.down⟩⟩ ℓ :=
  Arrows.Leaf.keepAlong_comp hF v s ℓ

/-- ⭐**Keeping twice is keeping once along the composite**: a possible object restricted along
    `v`, then along `s`, is its restriction along `v ; s` — the extents by associativity, the
    labels by the root action's composition law. -/
theorem posKeep_posKeep (hF : ModalSys.Four = true) {A : VarType}
    {w : M.frame.W} (x : M.frame.Pos A w) (v : M.frame.Acc w) (s : M.frame.Acc v.1) :
    M.necEval (M.ops.posKeep hF (M.necEval (M.ops.posKeep hF x) v)) s =
      M.necEval (M.ops.posKeep hF x) ⟨s.1, ⟨M.frame.trans hF v.2.down s.2.down⟩⟩ := by
  apply M.posFull_inj
  rw [M.posKeep_full, M.posKeep_full, M.posKeep_full]
  dsimp only
  refine Prod.ext ?_ (funext fun hS => ?_)
  · dsimp only
    refine sec_ext (β := fun a : M.frame.Acc s.1 => M.frame.Dom A a.1)
      (Set.ext fun b => ?_) (fun b h₁ h₂ => ?_)
    · change (⟨b.1, ⟨M.frame.trans hF v.2.down (M.frame.trans hF s.2.down b.2.down)⟩⟩ :
          M.frame.Acc w) ∈ (M.posFull x).1.1 ↔
        (⟨b.1, ⟨M.frame.trans hF (M.frame.trans hF v.2.down s.2.down) b.2.down⟩⟩ :
          M.frame.Acc w) ∈ (M.posFull x).1.1
      rw [M.frame.trans_assoc hF]
    · change (M.posFull x).1.2 ⟨⟨b.1,
          ⟨M.frame.trans hF v.2.down (M.frame.trans hF s.2.down b.2.down)⟩⟩, _⟩ =
        (M.posFull x).1.2 ⟨⟨b.1,
          ⟨M.frame.trans hF (M.frame.trans hF v.2.down s.2.down) b.2.down⟩⟩, _⟩
      generalize_proofs p₁ p₂
      revert p₂
      rw [M.frame.trans_assoc hF]
      intro p₂
      rfl
  · simp only
    rw [Shp.map_comp]
    exact Shp.map_congr' (fun ℓ => keepAlong_keepAlong hF v s ℓ) _


variable {k : ℕ} {Γ₁ Γ₂ : Ctx} {h : Ctx.Shifts k Γ₁ Γ₂} {w : M.frame.W}
  {env₁ : M.Env Γ₁ w} {env₂ : M.Env Γ₂ w}

/-- It suffices to check the visible non-projection addresses. -/
theorem Env.ShiftAgree.of_raw
    (hvis : ∀ v T (hlp : v.lastProj = false) (hv : Γ₁ v = some T),
      env₁ v T hv = env₂.ref (v.shift k) (h v T ((Ctx.ref_nonproj Γ₁ hlp).trans hv)))
    (hwit : ModalSys.Opt = true → ∀ y X (hy : Γ₁.wit y = some X),
      env₁.wit y X hy = env₂.wit (y.shiftW k) X (h.wit y X hy)) :
    Env.ShiftAgree h env₁ env₂ := by
  refine ⟨?_, hwit⟩
  intro v
  induction v with
  | root r => intro T hv; exact hvis _ _ rfl hv
  | step v s ih =>
      intro T hv
      by_cases hs : s.isStruct = true
      · have hv₂ : Γ₂.ref (.step (v.shift k) s) = some T := by
          rw [← VarSymb.shift_proj (Step.isProj_of_isStruct hs)]
          exact h _ T hv
        rw [Env.ref_congr env₂ (VarSymb.shift_proj (Step.isProj_of_isStruct hs)) _ hv₂, Env.ref,
          Env.ref, dif_pos hs,
          dif_pos hs]
        split
        · rename_i U hU
          split
          · rename_i U' hU'
            have hUU : U' = U := Option.some.inj (hU'.symm.trans (h v U hU))
            subst hUU
            rw [ih U' hU]
          · rename_i hU'
            exfalso
            rw [h v U hU] at hU'
            cases hU'
        · rename_i hU
          exfalso
          rw [Ctx.ref_step_proj Γ₁ v hs, hU] at hv
          cases hv
      · have hlp : (VarSymb.step v s).lastProj = false := Bool.eq_false_iff.mpr hs
        rw [Env.ref, dif_neg hs]
        exact hvis _ _ hlp _

theorem Env.ShiftAgree.boxPush (hag : Env.ShiftAgree h env₁ env₂) (w' : M.frame.Acc w)
    {c c' : M.frame.Back w'} :
    Env.ShiftAgree h.boxIn (env₁.boxPush w' c) (env₂.boxPush w' c') := by
  refine Env.ShiftAgree.of_raw ?_ fun _ y X hy =>
    posPart_congr (hag y _ (Ctx.boxIn_wit.mp hy).2.2) w'
  intro v T _ hv
  match v with
  | .step u .box =>
      obtain ⟨hk, hu⟩ := Ctx.boxIn_box hv
      rw [Env.ref_congr _ (VarSymb.shift_level_succ (s := .box) rfl) _
        (Ctx.ref_boxIn_of hk (h u _ hu)), Env.ref,
        dif_neg (by decide : ¬ Step.box.isStruct = true)]
      change M.necEval (env₁.ref u hu) w' = M.necEval (env₂.ref (u.shift k) (h u _ hu)) w'
      rw [hag u _ hu]
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep hv
      rw [Env.ref_congr _ (VarSymb.shift_level_succ (s := .keep) rfl) _
        (Ctx.ref_keep_of' hF (h u _ hu) hk), Env.ref,
        dif_neg (by decide : ¬ Step.keep.isStruct = true)]
      change M.necEval (GFunc.eval M.ops (GFunc.keep (σ := σ) hF hk) w (env₁.ref u hu)) w' =
        M.necEval (GFunc.eval M.ops (GFunc.keep (σ := σ) hF hk) w
          (env₂.ref (u.shift k) (h u _ hu))) w'
      rw [hag u _ hu]
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem Env.ShiftAgree.diaPush (hag : Env.ShiftAgree h env₁ env₂) {x : VarSymb}
    {X : VarType} (hr : Γ₁.ref x = some (.VTypeDia X)) (w₁ : (M.posEval (env₁.ref x hr)).1)
    (hm : w₁.1 ∈ (M.posEval (env₂.ref (x.shift k) (h x _ hr))).1)
    {c c' : M.frame.Back w₁.1} :
    Env.ShiftAgree (h.diaIn x) (env₁.diaPush x hr w₁ c)
      (env₂.diaPush (x.shift k) (h x _ hr) ⟨w₁.1, hm⟩ c') := by
  refine Env.ShiftAgree.of_raw ?_ fun _ y X hy =>
    posPart_congr (hag y _ (Ctx.boxIn_wit.mp hy).2.2) w₁.1
  intro v T _ hv
  match v with
  | .step u .dia =>
      obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hv
      have hXT := Ctx.diaIn_step_dia hr hv
      subst hXT
      rw [Env.ref_congr _ (VarSymb.shift_level_succ (s := .dia) rfl) _
        (Ctx.ref_diaIn_of (h u _ hr) (Ctx.diaIn_dia hv).1), Env.ref,
        dif_neg (by decide : ¬ Step.dia.isStruct = true)]
      simp only [Env.diaPush]
      exact posEval_snd_congr (hag u _ hr) w₁ hm
  | .step u .at =>
      obtain ⟨hk, rfl, -⟩ := Ctx.diaIn_at hv
      have hXT := Ctx.diaIn_step_at hr hv
      subst hXT
      have hc := Ctx.ref_diaIn_content (h x _ hr)
      rw [VarSymb.content_keepOpt hk] at hc
      rw [Env.ref_congr _ (show (VarSymb.step (.step x .keep) .at).shift (k + 1) =
          .step (.step (x.shift k) .keep) .at by
            rw [VarSymb.shift_proj rfl, VarSymb.shift_level_succ rfl]) _ hc, Env.ref,
        dif_neg (by decide : ¬ Step.at.isStruct = true)]
      simp only [Env.diaPush]
      exact posEval_snd_congr (hag x _ hr) w₁ hm
  | .step u .box =>
      obtain ⟨hk, hu⟩ := Ctx.boxIn_box (Γ := Γ₁) hv
      rw [Env.ref_congr _ (VarSymb.shift_level_succ (s := .box) rfl) _
        ((Ctx.le_boxIn_diaIn Γ₂ _).ref (Ctx.ref_boxIn_of hk (h u _ hu))), Env.ref,
        dif_neg (by decide : ¬ Step.box.isStruct = true)]
      change M.necEval (env₁.ref u hu) w₁.1 = M.necEval (env₂.ref (u.shift k) (h u _ hu)) w₁.1
      rw [hag u _ hu]
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep (Γ := Γ₁) hv
      rw [Env.ref_congr _ (VarSymb.shift_level_succ (s := .keep) rfl) _
        ((Ctx.le_boxIn_diaIn Γ₂ _).ref (Ctx.ref_keep_of' hF (h u _ hu) hk)), Env.ref,
        dif_neg (by decide : ¬ Step.keep.isStruct = true)]
      change M.necEval (GFunc.eval M.ops (GFunc.keep (σ := σ) hF hk) w (env₁.ref u hu)) w₁.1 =
        M.necEval (GFunc.eval M.ops (GFunc.keep (σ := σ) hF hk) w
          (env₂.ref (u.shift k) (h u _ hu))) w₁.1
      rw [hag u _ hu]
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

theorem Env.ShiftAgree.extend (hag : Env.ShiftAgree h env₁ env₂) {r : Root}
    (hr : Γ₁.RootFresh r) {T : VarType} (o : M.frame.Dom T w) :
    Env.ShiftAgree (h.insert hr T) (env₁.extend r o) (env₂.extend r o) := by
  refine Env.ShiftAgree.of_raw ?_ fun hO y X hy => hag.wit hO y X (Ctx.insert_wit_some hy)
  intro v U hlp hv
  by_cases hvr : v = .root r
  · subst hvr
    have hTU : T = U := by simpa [Ctx.insert] using hv
    subst hTU
    change (env₁.extend r o) (.root r) T hv = (env₂.extend r o) (.root r) T _
    rw [Env.extend_root, Env.extend_root]
  · have hv' : Γ₁ v = some U := Ctx.insert_ne_some hv hvr
    have hrt : v.rt ≠ r := fun he => by
      rw [hr v he] at hv'
      cases hv'
    have href : Γ₁.ref v = some U := (Ctx.ref_nonproj Γ₁ hlp).trans hv'
    rw [Env.extend_ne env₁ r o hv hvr hv', ← Env.ref_of_nonproj env₁ hlp href hv', hag v U href,
      Env.ref_extend_ne env₂ o _ (h v U href) (by rwa [VarSymb.shift_rt])]

/-- ⭐Under 4, the `□` view at a world two steps away agrees, across the shift, with the `□□`
    view through the intermediate world. -/
theorem Env.shiftAgree_twoBox (hF : ModalSys.Four = true) {Γ : Ctx} (env : M.Env Γ w)
    (v : M.frame.Acc w) (s : M.frame.Acc v.1) :
    Env.ShiftAgree (Ctx.shifts_boxIn_boxIn hF Γ)
      (env.boxPush ⟨s.1, ⟨M.frame.trans hF v.2.down s.2.down⟩⟩)
      ((env.boxPush v).boxPush s) := by
  refine Env.ShiftAgree.of_raw ?_ fun _ y X hy => ?_
  swap
  · obtain ⟨hO, -, hr⟩ := Ctx.boxIn_wit.mp hy
    have hk : Γ.boxIn.ref (.step y .keep) = some (.VTypeDia X) :=
      Ctx.ref_keep_of' hF hr VarType.keepable_dia
    change posPart (env.ref y hr) ⟨s.1, ⟨M.frame.trans hF v.2.down s.2.down⟩⟩ =
      posPart ((env.boxPush v).ref (.step y .keep) hk) s
    rw [Env.ref, dif_neg (by decide : ¬ Step.keep.isStruct = true)]
    change _ = posPart (M.necEval (M.ops.posKeep hF (env.ref y hr)) v) s
    rw [posPart_keep]
  intro x T _ hx
  match x with
  | .step u .box =>
      obtain ⟨hk, hu⟩ := Ctx.boxIn_box hx
      rw [Env.ref_congr _ (VarSymb.shift_level_zero (s := .box) rfl) _
        (Ctx.ref_boxIn_of hk (Ctx.ref_keep_of hF hu)), Env.ref,
        dif_neg (by decide : ¬ Step.box.isStruct = true)]
      change M.necEval (env.ref u hu) ⟨s.1, _⟩ =
        M.necEval ((env.boxPush v).ref (.step u .keep) (Ctx.ref_keep_of hF hu)) s
      rw [Env.ref, dif_neg (by decide : ¬ Step.keep.isStruct = true)]
      change _ = M.necEval (M.necEval (M.ops.necDup hF (env.ref u hu)) v) s
      rw [M.necDup_eval]
  | .step u .keep =>
      obtain ⟨_, hu, hk⟩ := Ctx.boxIn_keep hx
      cases T with
      | VTypeDia A =>
          rw [Env.ref_congr _ (VarSymb.shift_level_zero (s := .keep) rfl) _
            (Ctx.ref_keep_of' hF (Ctx.ref_keep_of' hF hu hk) hk), Env.ref,
            dif_neg (by decide : ¬ Step.keep.isStruct = true)]
          change M.necEval (M.ops.posKeep hF (env.ref u hu)) ⟨s.1, _⟩ =
            M.necEval (M.ops.posKeep hF ((env.boxPush v).ref (.step u .keep)
              (Ctx.ref_keep_of' hF hu hk))) s
          rw [Env.ref, dif_neg (by decide : ¬ Step.keep.isStruct = true)]
          change _ = M.necEval (M.ops.posKeep hF
            (M.necEval (M.ops.posKeep hF (env.ref u hu)) v)) s
          rw [posKeep_posKeep]
      | VTypeBox A =>
      rw [Env.ref_congr _ (VarSymb.shift_level_zero (s := .keep) rfl) _
        (Ctx.ref_keep_of hF (Ctx.ref_keep_of hF hu)), Env.ref,
        dif_neg (by decide : ¬ Step.keep.isStruct = true)]
      change M.necEval (M.ops.necDup hF (env.ref u hu)) ⟨s.1, _⟩ =
        M.necEval (M.ops.necDup hF ((env.boxPush v).ref (.step u .keep)
          (Ctx.ref_keep_of hF hu))) s
      rw [Env.ref, dif_neg (by decide : ¬ Step.keep.isStruct = true)]
      change _ = M.necEval (M.ops.necDup hF (M.necEval (M.ops.necDup hF (env.ref u hu)) v)) s
      apply M.nec_inj
      funext t
      rw [M.necDup_eval, M.necDup_eval, M.necDup_eval, M.frame.trans_assoc hF]
      | _ => cases hk
  | .root _ => cases hx
  | .step _ .fst => cases hx
  | .step _ .snd => cases hx
  | .step _ .dia => cases hx
  | .step _ .here => cases hx

/-- Into a witness's view on both sides, its content agreeing by the witness agreement. -/
theorem Env.ShiftAgree.optPush (hag : Env.ShiftAgree h env₁ env₂) (hO : ModalSys.Opt = true)
    {y : VarSymb} {X : VarType}
    (hy : Γ₁.wit y = some X) (hd₁ : (env₁.wit y X hy).Dom)
    (hd₂ : (env₂.wit (y.shiftW k) X (h.wit y X hy)).Dom) :
    Env.ShiftAgree (h.optIn hy) (env₁.optPush y hy hd₁)
      (env₂.optPush (y.shiftW k) (h.wit y X hy) hd₂) := by
  have he := hag.wit hO y X hy
  refine Env.ShiftAgree.of_raw ?_ fun hO' z Z hz => hag.wit hO' z Z hz
  intro v T hlp hv
  by_cases hc : v = .step y .dia
  · subst hc
    have hXT : X = T := by rw [Ctx.optIn_content hy] at hv; exact Option.some.inj hv
    subst hXT
    rw [Env.ref_congr _ (VarSymb.shift_dia_shiftW y k) _
        ((Ctx.ref_nonproj _ rfl).trans (Ctx.optIn_content (h.wit y X hy))), Env.ref,
      dif_neg (by decide : ¬ Step.dia.isStruct = true)]
    change (if hv' : VarSymb.step y .dia = .step y .dia then _ else _) =
      (if hv' : VarSymb.step (y.shiftW k) .dia = .step (y.shiftW k) .dia then _ else _)
    rw [dif_pos rfl, dif_pos rfl]
    exact (Part.get_eq_of_mem (he ▸ Part.get_mem hd₁) hd₂).symm
  · have hv₁ : Γ₁ v = some T := by rwa [Ctx.optIn_ne hc] at hv
    change (if hv' : v = .step y .dia then _ else _) = _
    rw [dif_neg hc]
    have href : Γ₁.ref v = some T := (Ctx.ref_nonproj Γ₁ hlp).trans hv₁
    rw [← Env.ref_of_nonproj env₁ hlp href hv₁, hag v T href]
    exact Env.ref_agree (Env.agree_optPush env₂ _ hd₂) _ (h v T href)

omit [ModalSys] in
/-- A shifted step address ends with the same step. -/
theorem _root_.V12M.VarSymb.shift_step_eq (k : ℕ) (v : VarSymb) (t : Step) :
    ∃ w, (VarSymb.step v t).shift k = .step w t := by
  by_cases ht : t.isProj = true
  · exact ⟨_, VarSymb.shift_proj ht⟩
  · cases k with
    | zero => exact ⟨.step v .keep, by simp only [VarSymb.shift, if_neg ht]⟩
    | succ k => exact ⟨v.shift k, by simp only [VarSymb.shift, if_neg ht]⟩

omit [ModalSys] in
/-- ⭐**Shifting is injective**: it only inserts a `keep`. -/
theorem _root_.V12M.VarSymb.shift_injective :
    ∀ (u v : VarSymb) (k : ℕ), u.shift k = v.shift k → u = v
  | .root _, .root _, _, h => h
  | .root _, .step v t, k, h => by
      obtain ⟨w, hw⟩ := VarSymb.shift_step_eq k v t
      rw [hw] at h
      cases h
  | .step u s, .root _, k, h => by
      obtain ⟨w, hw⟩ := VarSymb.shift_step_eq k u s
      rw [hw] at h
      cases h
  | .step u s, .step v t, k, h => by
      obtain ⟨w, hw⟩ := VarSymb.shift_step_eq k u s
      obtain ⟨w', hw'⟩ := VarSymb.shift_step_eq k v t
      have hst : s = t := by
        rw [hw, hw'] at h
        cases h
        rfl
      subst hst
      by_cases hs : s.isProj = true
      · rw [VarSymb.shift_proj hs, VarSymb.shift_proj hs] at h
        rw [VarSymb.shift_injective u v k (VarSymb.step.inj h).1]
      · cases k with
        | zero =>
            simp only [VarSymb.shift, if_neg hs] at h
            rw [(VarSymb.step.inj (VarSymb.step.inj h).1).1]
        | succ k =>
            simp only [VarSymb.shift, if_neg hs] at h
            rw [VarSymb.shift_injective u v k (VarSymb.step.inj h).1]

omit [ModalSys] in
/-- Shifting keeps an address's last step. -/
theorem _root_.V12M.VarSymb.lastProj_shift (k : ℕ) : ∀ v : VarSymb,
    (v.shift k).lastProj = v.lastProj
  | .root _ => rfl
  | .step v t => by
      obtain ⟨w, hw⟩ := VarSymb.shift_step_eq k v t
      rw [hw]
      rfl

/-- ⭐The identity contents agree across a shift: each is its object's content at the world
    itself, and the shift keeps the objects (`Env.ShiftAgree.val`). -/
theorem Env.ShiftAgree.witT (hag : Env.ShiftAgree h env₁ env₂) {y : VarSymb} {X : VarType}
    (hy : Γ₁.witT y = some X) : env₁.witT y hy = env₂.witT (y.shift k) (h.witT hy) := by
  unfold Env.witT
  rw [hag y _ (Ctx.witT_spec hy).2.2]

/-- ⭐**Into an identity view on both sides** (T + 4 with `Opt`, docs §12.53): the content
    agrees by `Env.ShiftAgree.witT`, and nothing else is overridden, since shifting is
    injective (`VarSymb.shift_injective`). -/
theorem Env.ShiftAgree.optPushT (hag : Env.ShiftAgree h env₁ env₂) {y : VarSymb} {X : VarType}
    (hy : Γ₁.witT y = some X) (hd₁ : (env₁.witT y hy).Dom)
    (hd₂ : (env₂.witT (y.shift k) (h.witT hy)).Dom) :
    Env.ShiftAgree (h.optInT hy) (env₁.optPushT y hy hd₁)
      (env₂.optPushT (y.shift k) (h.witT hy) hd₂) := by
  have he := hag.witT hy
  refine Env.ShiftAgree.of_raw ?_ fun hO' z Z hz => hag.wit hO' z Z hz
  intro v T hlp hv
  by_cases hc : v = .step y .at
  · subst hc
    have hXT : X = T := by rw [Ctx.optInT_content hy] at hv; exact Option.some.inj hv
    subst hXT
    rw [Env.ref_congr _ (VarSymb.shift_proj (s := Step.at) rfl) _
        ((Ctx.ref_nonproj _ rfl).trans (Ctx.optInT_content (h.witT hy))), Env.ref,
      dif_neg (by decide : ¬ Step.at.isStruct = true)]
    change (if hv' : VarSymb.step y .at = .step y .at then _ else _) =
      (if hv' : VarSymb.step (y.shift k) .at = .step (y.shift k) .at then _ else _)
    rw [dif_pos rfl, dif_pos rfl]
    exact (Part.get_eq_of_mem (he ▸ Part.get_mem hd₁) hd₂).symm
  · have hv₁ : Γ₁ v = some T := by rwa [Ctx.optInT_ne hc] at hv
    change (if hv' : v = .step y .at then _ else _) = _
    rw [dif_neg hc]
    have href : Γ₁.ref v = some T := (Ctx.ref_nonproj Γ₁ hlp).trans hv₁
    rw [← Env.ref_of_nonproj env₁ hlp href hv₁, hag v T href]
    have hlp₂ : (v.shift k).lastProj = false := (VarSymb.lastProj_shift k v).trans hlp
    have hne : v.shift k ≠ .step (y.shift k) .at := fun he' =>
      hc (VarSymb.shift_injective v _ k (he'.trans (VarSymb.shift_proj (s := Step.at) rfl).symm))
    have hv₂ : Γ₂ (v.shift k) = some T := (Ctx.ref_nonproj Γ₂ hlp₂).symm.trans (h v T href)
    have hv₂' : (Γ₂.optInT (y.shift k)) (v.shift k) = some T := by
      rwa [Ctx.optInT_ne hne]
    rw [Env.ref_of_nonproj env₂ hlp₂ (h v T href) hv₂,
      Env.ref_of_nonproj (env₂.optPushT (y.shift k) (h.witT hy) hd₂) hlp₂ _ hv₂']
    change _ = (if hv' : v.shift k = .step (y.shift k) .at then _ else _)
    rw [dif_neg hne]

end Model

namespace Model

variable {σ : Signature} {F : Arrows.{u, v} σ} {Root : F.W → Type u}
  [Arrows.RootKeep F Root]
  {k : ℕ} {Γ₁ Γ₂ : Ctx} {h : Ctx.Shifts k Γ₁ Γ₂} {w : F.W}

/-! ## Shapes across a shift -/

/-- Two shape environments agree across a shift, at one depth. -/
def ShEnv.ShiftAgree {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : Ctx.Shifts k Γ₁ Γ₂) {w' : F.W}
    (ρ₁ : ShEnv F Root Γ₁ w') (ρ₂ : ShEnv F Root Γ₂ w') (j : ℕ) : Prop :=
  ∀ v T (hv : Γ₁.ref v = some T), ρ₁.ref j v hv = ρ₂.ref j (v.shift k) (h v T hv)

theorem ShEnv.ShiftAgree.of_raw {ρ₁ : ShEnv F Root Γ₁ w}
    {ρ₂ : ShEnv F Root Γ₂ w} {j : ℕ}
    (hvis : ∀ v T (hlp : v.lastProj = false) (hv : Γ₁ v = some T),
      ρ₁ v T hv = ρ₂.ref j (v.shift k) (h v T ((Ctx.ref_nonproj Γ₁ hlp).trans hv))) :
    ShEnv.ShiftAgree h ρ₁ ρ₂ j := by
  intro v
  induction v with
  | root r => intro T hv; exact hvis _ _ rfl hv
  | step v s ih =>
      intro T hv
      by_cases hs : s.isStruct = true
      · obtain ⟨U, hU⟩ : ∃ U, Γ₁.ref v = some U := by
          rw [Ctx.ref_step_proj Γ₁ v hs] at hv
          cases hU : Γ₁.ref v with
          | none => rw [hU] at hv; cases hv
          | some U => exact ⟨U, rfl⟩
        have hv₂ : Γ₂.ref (.step (v.shift k) s) = some T := by
          rw [← VarSymb.shift_proj (Step.isProj_of_isStruct hs)]
          exact h _ T hv
        rw [ShEnv.ref_congr ρ₂ j (VarSymb.shift_proj (Step.isProj_of_isStruct hs)) _ hv₂,
          ShEnv.ref_proj ρ₁ j hs hU hv,
          ShEnv.ref_proj ρ₂ j hs (h v U hU) hv₂, ih U hU]
      · have hlp : (VarSymb.step v s).lastProj = false := Bool.eq_false_iff.mpr hs
        rw [ShEnv.ref_nonproj ρ₁ j hs hv]
        exact hvis _ _ hlp _

theorem ShEnv.ShiftAgree.boxPush {ρ₁ : ShEnv F Root Γ₁ w}
    {ρ₂ : ShEnv F Root Γ₂ w} {j : ℕ}
    (hag : ShEnv.ShiftAgree h ρ₁ ρ₂ j) :
    ShEnv.ShiftAgree h.boxIn (ρ₁.boxPush j) (ρ₂.boxPush j) (j + 1) := by
  refine ShEnv.ShiftAgree.of_raw ?_
  intro v T _ hv
  match v with
  | .step u .box =>
      obtain ⟨hk, hu⟩ := Ctx.boxIn_box hv
      rw [ShEnv.ref_congr _ _ (VarSymb.shift_level_succ (s := .box) rfl) _
        (Ctx.ref_boxIn_of hk (h u _ hu)),
        ShEnv.ref_nonproj _ _ (by decide : ¬ Step.box.isStruct = true)]
      change (ρ₁.ref j u hu).inner = (ρ₂.ref j (u.shift k) (h u _ hu)).inner
      rw [hag u _ hu]
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep hv
      rw [ShEnv.ref_congr _ _ (VarSymb.shift_level_succ (s := .keep) rfl) _
        (Ctx.ref_keep_of' hF (h u _ hu) hk),
        ShEnv.ref_nonproj _ _ (by decide : ¬ Step.keep.isStruct = true)]
      change (GFunc.shp (GFunc.keep (σ := σ) hF hk) j (ρ₁.ref j u hu)).inner =
        (GFunc.shp (GFunc.keep (σ := σ) hF hk) j (ρ₂.ref j (u.shift k) (h u _ hu))).inner
      rw [hag u _ hu]
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem ShEnv.ShiftAgree.diaPush {ρ₁ : ShEnv F Root Γ₁ w}
    {ρ₂ : ShEnv F Root Γ₂ w} {j : ℕ}
    (hag : ShEnv.ShiftAgree h ρ₁ ρ₂ j) {x : VarSymb} {X : VarType}
    (hr : Γ₁.ref x = some (.VTypeDia X)) :
    ShEnv.ShiftAgree (h.diaIn x) (ρ₁.diaPush j x hr) (ρ₂.diaPush j (x.shift k) (h x _ hr))
      (j + 1) := by
  refine ShEnv.ShiftAgree.of_raw ?_
  intro v T _ hv
  match v with
  | .step u .dia =>
      obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hv
      have hXT := Ctx.diaIn_step_dia hr hv
      subst hXT
      rw [ShEnv.ref_congr _ _ (VarSymb.shift_level_succ (s := .dia) rfl) _
        (Ctx.ref_diaIn_of (h u _ hr) (Ctx.diaIn_dia hv).1),
        ShEnv.ref_nonproj _ _ (by decide : ¬ Step.dia.isStruct = true)]
      simp only [ShEnv.diaPush]
      rw [hag u _ hr]
  | .step u .at =>
      obtain ⟨hk, rfl, -⟩ := Ctx.diaIn_at hv
      have hXT := Ctx.diaIn_step_at hr hv
      subst hXT
      have hc := Ctx.ref_diaIn_content (h x _ hr)
      rw [VarSymb.content_keepOpt hk] at hc
      rw [ShEnv.ref_congr _ _ (show (VarSymb.step (.step x .keep) .at).shift (k + 1) =
          .step (.step (x.shift k) .keep) .at by
            rw [VarSymb.shift_proj rfl, VarSymb.shift_level_succ rfl]) _ hc,
        ShEnv.ref_nonproj _ _ (by decide : ¬ Step.at.isStruct = true)]
      simp only [ShEnv.diaPush]
      rw [hag x _ hr]
  | .step u .box =>
      obtain ⟨hk, hu⟩ := Ctx.boxIn_box (Γ := Γ₁) hv
      rw [ShEnv.ref_congr _ _ (VarSymb.shift_level_succ (s := .box) rfl) _
        ((Ctx.le_boxIn_diaIn Γ₂ _).ref (Ctx.ref_boxIn_of hk (h u _ hu))),
        ShEnv.ref_nonproj _ _ (by decide : ¬ Step.box.isStruct = true)]
      change (ρ₁.ref j u hu).inner = (ρ₂.ref j (u.shift k) (h u _ hu)).inner
      rw [hag u _ hu]
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep (Γ := Γ₁) hv
      rw [ShEnv.ref_congr _ _ (VarSymb.shift_level_succ (s := .keep) rfl) _
        ((Ctx.le_boxIn_diaIn Γ₂ _).ref (Ctx.ref_keep_of' hF (h u _ hu) hk)),
        ShEnv.ref_nonproj _ _ (by decide : ¬ Step.keep.isStruct = true)]
      change (GFunc.shp (GFunc.keep (σ := σ) hF hk) j (ρ₁.ref j u hu)).inner =
        (GFunc.shp (GFunc.keep (σ := σ) hF hk) j (ρ₂.ref j (u.shift k) (h u _ hu))).inner
      rw [hag u _ hu]
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

/-- ⭐Shifting does not change shapes. -/
theorem termShp_shift {k : ℕ} {Γ₁ Γ₂ : Ctx} {h : Ctx.Shifts k Γ₁ Γ₂} {w : F.W}
    {ρ₁ : ShEnv F Root Γ₁ w} {ρ₂ : ShEnv F Root Γ₂ w} {j : ℕ}
    (hag : ShEnv.ShiftAgree h ρ₁ ρ₂ j) :
    ∀ {T : VarType} {a : Ann T} (t : Term σ Γ₁ T a),
      termShp ρ₂ j (Term.shift h t) = termShp ρ₁ j t
  | _, _, .var _ _ => rfl
  | _, _, .func _ => rfl
  | _, _, .unit => rfl
  | _, _, .pair s t => by
      change Shp.prod (termShp ρ₂ j (Term.shift h s)) (termShp ρ₂ j (Term.shift h t)) = _
      rw [termShp_shift hag s, termShp_shift hag t]
      rfl
  | _, _, .boxtm t => by
      change Shp.box (termShp (ρ₂.boxPush j) (j + 1) (Term.shift h.boxIn t)) = _
      rw [termShp_shift hag.boxPush t]
      rfl
  | _, _, .diatm x hx t => by
      obtain ⟨X, hr⟩ := id hx
      change termShp ρ₂ j (Term.diatm (x.shift k) _ (Term.shift (h.diaIn x) t)) = _
      rw [termShp_diatm ρ₂ j (h x _ hr), termShp_diatm ρ₁ j hr,
        termShp_shift (hag.diaPush hr) t, hag x _ hr]

end Model

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}
  {k : ℕ} {Γ₁ Γ₂ : Ctx} {h : Ctx.Shifts k Γ₁ Γ₂} {w : M.frame.W}
  {env₁ : M.Env Γ₁ w} {env₂ : M.Env Γ₂ w}

/-- Environments agreeing across a shift have shape environments agreeing across it. -/
theorem Env.ShiftAgree.shape (hag : Env.ShiftAgree h env₁ env₂)
    (hSh : ModalSys.shaped = true) :
    ShEnv.ShiftAgree h (envShape hSh env₁) (envShape hSh env₂) 0 := by
  intro v T hv
  rw [ref_envShape, ref_envShape, hag v T hv]

end Model

/-! ## Values and satisfaction are unchanged -/

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

mutual
  theorem interpFunc_shift {k : ℕ} {Γ₁ Γ₂ : Ctx} {h : Ctx.Shifts k Γ₁ Γ₂} {w : M.frame.W}
      {env₁ : M.Env Γ₁ w} {env₂ : M.Env Γ₂ w} (hag : Env.ShiftAgree h env₁ env₂) :
      ∀ {n : ℕ} (g : Func σ Γ₁ n) (args : Fin n → M.frame.D w),
        interpFunc env₂ (Func.shift h g) args = interpFunc env₁ g args
    | _, .F _, _ => rfl
    | _, .eval g t, args => by
        change interpFunc env₂ (Func.shift h g)
            (Fin.cons (interp env₂ (Term.shift h t)) args) =
          interpFunc env₁ g (Fin.cons (interp env₁ t) args)
        rw [interp_shift hag t, interpFunc_shift hag g]

  /-- ⭐Shifting does not change values. -/
  theorem interp_shift {k : ℕ} {Γ₁ Γ₂ : Ctx} {h : Ctx.Shifts k Γ₁ Γ₂} {w : M.frame.W}
      {env₁ : M.Env Γ₁ w} {env₂ : M.Env Γ₂ w} (hag : Env.ShiftAgree h env₁ env₂) :
      ∀ {T : VarType} {a : Ann T} (t : Term σ Γ₁ T a),
        interp env₂ (Term.shift h t) = interp env₁ t
    | _, _, .var v hv => (hag v _ hv).symm
    | _, _, .func f => interpFunc_shift hag f Fin.elim0
    | _, _, .unit => rfl
    | _, _, .pair s t => by
        change (interp env₂ (Term.shift h s), interp env₂ (Term.shift h t)) =
          (interp env₁ s, interp env₁ t)
        rw [interp_shift hag s, interp_shift hag t]
    | _, _, .boxtm t => by
        apply M.nec_inj
        funext w'
        change M.necEval (interp env₂ (Term.boxtm (Term.shift h.boxIn t))) w' = _
        rw [box_beta env₂ _ w' (M.frame.someBack w'), box_beta env₁ t w' (M.frame.someBack w'),
          interp_shift (hag.boxPush w') t]
    | _, _, .diatm x hx t => by
        obtain ⟨X, hr⟩ := hx
        refine M.pos_inj ?_ fun hSh => ?_
        swap
        · change domSh hSh (interp env₂ (Term.shift h (Term.diatm x _ t))) =
            domSh hSh (interp env₁ (Term.diatm x _ t))
          rw [domSh_interp, domSh_interp]
          exact termShp_shift (hag.shape hSh) _
        change M.posEval (interp env₂
          (Term.diatm (x.shift k) _ (Term.shift (h.diaIn x) t))) = _
        rw [dia_beta env₂ _ (h x _ hr) _ (fun w₂ => M.frame.someBack w₂.1),
          dia_beta env₁ _ hr _ (fun w₁ => M.frame.someBack w₁.1)]
        exact posSec_ext (hag x _ hr).symm
          (fun w₂ => interp (env₂.diaPush (x.shift k) (h x _ hr) w₂ (M.frame.someBack w₂.1))
            (Term.shift (h.diaIn x) t))
          (fun w₁ => interp (env₁.diaPush x hr w₁ (M.frame.someBack w₁.1)) t)
          (fun w₂ => interp_shift (hag.diaPush hr ⟨w₂.1, (hag x _ hr).symm ▸ w₂.2⟩ w₂.2) t)
end

theorem relSat_shift {k : ℕ} {Γ₁ Γ₂ : Ctx} {h : Ctx.Shifts k Γ₁ Γ₂} {w : M.frame.W}
    {env₁ : M.Env Γ₁ w} {env₂ : M.Env Γ₂ w} (hag : Env.ShiftAgree h env₁ env₂) :
    ∀ {n : ℕ} (ρ : Rel σ Γ₁ n) (args : Fin n → M.frame.D w),
      relSat env₂ (Rel.shift h ρ) args ↔ relSat env₁ ρ args
  | _, .R _, _ => Iff.rfl
  | _, .eval ρ t, args => by
      change relSat env₂ (Rel.shift h ρ) (Fin.cons (interp env₂ (Term.shift h t)) args) ↔
        relSat env₁ ρ (Fin.cons (interp env₁ t) args)
      rw [interp_shift hag t]
      exact relSat_shift hag ρ _

/-- ⭐Shifting does not change satisfaction. -/
theorem sat_shift : ∀ {k : ℕ} {Γ₁ Γ₂ : Ctx} {h : Ctx.Shifts k Γ₁ Γ₂} {d : ℕ}
    {w : M.frame.W} {env₁ : M.Env Γ₁ w} {env₂ : M.Env Γ₂ w} (hs : Γ₁.SlotsFrom d),
    Env.ShiftAgree h env₁ env₂ → (φ : WFF σ Γ₁ d) →
    (M.sat env₂ (WFF.shift h hs φ) ↔ M.sat env₁ φ)
  | _, _, _, _, _, _, _, _, _, hag, .atom ρ => relSat_shift hag ρ Fin.elim0
  | k, _, _, h, _, _, env₁, env₂, hs, hag, .optx hO .arrow y hy φ => by
      constructor
      · rintro ⟨X, h₂, hd₂, hsat⟩
        obtain ⟨X₀, hy₀⟩ := hy
        have hXX : X₀ = X := Option.some.inj ((h.wit y _ hy₀).symm.trans h₂)
        subst hXX
        have he := hag.wit hO y X₀ hy₀
        have hd₁ : (env₁.wit y X₀ hy₀).Dom := by rw [he]; exact hd₂
        exact ⟨X₀, hy₀, hd₁, (sat_shift (hs.optIn y) (hag.optPush hO hy₀ hd₁ hd₂) φ).mp hsat⟩
      · rintro ⟨X, hy₀, hd₁, hsat⟩
        have he := hag.wit hO y X hy₀
        have hd₂ : (env₂.wit (y.shiftW k) X (h.wit y X hy₀)).Dom := by rw [← he]; exact hd₁
        exact ⟨X, h.wit y X hy₀, hd₂,
          (sat_shift (hs.optIn y) (hag.optPush hO hy₀ hd₁ hd₂) φ).mpr hsat⟩
  | _, _, _, _, _, _, _, _, _, _, .up hU _ _ => by up_off hU
  | k, _, _, h, _, _, env₁, env₂, hs, hag, .optx hO .ident y hy φ => by
      -- T + 4 with `Opt` (docs §12.53, 4b): the identity contents agree across the shift
      obtain ⟨X₀, hy₀⟩ := hy
      have he := hag.witT hy₀
      constructor
      · rintro ⟨X, h₂, hd₂, hsat⟩
        obtain rfl : X₀ = X := Option.some.inj ((h.witT hy₀).symm.trans h₂)
        have hd₁ : (env₁.witT y hy₀).Dom := by rw [he]; exact hd₂
        exact ⟨X₀, hy₀, hd₁, (sat_shift (hs.optInT y) (hag.optPushT hy₀ hd₁ hd₂) φ).mp hsat⟩
      · rintro ⟨X, hy', hd₁, hsat⟩
        obtain rfl : X₀ = X := Option.some.inj (hy₀.symm.trans hy')
        have hd₂ : (env₂.witT (y.shift k) (h.witT hy₀)).Dom := by rw [← he]; exact hd₁
        exact ⟨X₀, h.witT hy₀, hd₂,
          (sat_shift (hs.optInT y) (hag.optPushT hy₀ hd₁ hd₂) φ).mpr hsat⟩
  | _, _, _, _, _, _, _, _, _, hag, .eq t s => by
      change interp _ (Term.shift _ t) = interp _ (Term.shift _ s) ↔ _
      rw [interp_shift hag t, interp_shift hag s]
      exact Iff.rfl
  | _, _, _, _, _, _, _, _, _, _, .top => Iff.rfl
  | _, _, _, _, _, _, _, _, _, _, .bot => Iff.rfl
  | _, _, _, _, _, _, _, _, hs, hag, .and φ ψ =>
      and_congr (sat_shift hs hag φ) (sat_shift hs hag ψ)
  | _, _, _, _, _, _, _, _, hs, hag, .or φ ψ =>
      or_congr (sat_shift hs hag φ) (sat_shift hs hag ψ)
  | _, _, _, _, _, _, _, _, hs, hag, .imp φ ψ =>
      imp_congr (sat_shift hs hag φ) (sat_shift hs hag ψ)
  | _, _, _, _, _, _, _, _, hs, hag, .all _ φ =>
      forall_congr' fun o => sat_shift (hs.insert _) (hag.extend (hs.rootFresh le_rfl) o) φ
  | _, _, _, _, _, _, _, _, hs, hag, .ex _ φ =>
      exists_congr fun o => sat_shift (hs.insert _) (hag.extend (hs.rootFresh le_rfl) o) φ
  | _, _, _, _, _, _, _, _, hs, hag, .box φ =>
      forall_congr' fun w' => forall_congr' fun c => sat_shift hs.boxIn (hag.boxPush w') φ
  | k, _, _, h, _, _, env₁, env₂, hs, hag, .dia x hx φ => by
      constructor
      · rintro ⟨X, h₂, w₂, c, hsat⟩
        obtain ⟨X₀, hr⟩ := hx
        have hXX : X₀ = X := by
          have e := h x _ hr
          rw [h₂] at e
          cases e
          rfl
        subst hXX
        have href := hag x _ hr
        refine ⟨X₀, hr, ⟨w₂.1, by rw [href]; exact w₂.2⟩, c, ?_⟩
        exact (sat_shift (hs.diaIn x) (hag.diaPush hr ⟨w₂.1, _⟩ w₂.2) φ).mp hsat
      · rintro ⟨X, hr, w₁, c, hsat⟩
        have href := hag x _ hr
        exact ⟨X, h x _ hr, ⟨w₁.1, by rw [← href]; exact w₁.2⟩, c,
          (sat_shift (hs.diaIn x) (hag.diaPush hr w₁ _) φ).mpr hsat⟩
  | _, _, _, _, _, _, _, _, _, hag, .here hT s t _ => by
      change Model.Realised hT (interp _ (Term.shift _ s)) (interp _ (Term.shift _ t)) ↔ _
      rw [interp_shift hag s, interp_shift hag t]
      exact Iff.rfl
  | _, _, _, _, _, _, _, _, _, hag, .back hB L s t => by
      change Model.Backs L (interp _ (Term.shift _ s)) (interp _ (Term.shift _ t)) ↔ _
      rw [interp_shift hag s, interp_shift hag t]
      exact Iff.rfl
  | _, _, _, _, _, _, _, _, hs, hag, .retS hB S t Φ =>
      exists_congr fun a => exists_congr fun c => exists_congr fun e =>
        and_congr (sat_shift (hs.boxIn.insert _)
            ((hag.boxPush a).extend (hs.boxIn.rootFresh le_rfl) e) Φ)
          (by rw [interp_shift hag t])
  | k, _, _, h, _, _, env₁, env₂, hs, hag, .retxS hB y hy S t Φ => by
      constructor
      · rintro ⟨Y, h₂, a, c, e, hsat, hr⟩
        obtain ⟨Y₀, hy₀⟩ := hy
        have hYY : Y₀ = Y := by
          have e' := h y _ hy₀
          rw [h₂] at e'
          cases e'
          rfl
        subst hYY
        have href := hag y _ hy₀
        refine ⟨Y₀, hy₀, ⟨a.1, by rw [href]; exact a.2⟩, c, e, ?_, ?_⟩
        · exact (sat_shift ((hs.diaIn y).insert _)
            ((hag.diaPush hy₀ ⟨a.1, _⟩ a.2).extend ((hs.diaIn y).rootFresh le_rfl) e) Φ).mp hsat
        · rw [interp_shift hag t] at hr
          exact hr
      · rintro ⟨Y, hr', a, c, e, hsat, hr⟩
        have href := hag y _ hr'
        refine ⟨Y, h y _ hr', ⟨a.1, by rw [← href]; exact a.2⟩, c, e,
          (sat_shift ((hs.diaIn y).insert _)
            ((hag.diaPush hr' a _).extend ((hs.diaIn y).rootFresh le_rfl) e) Φ).mpr hsat, ?_⟩
        rw [interp_shift hag t]
        exact hr
  | _, _, _, _, _, _, _, _, hs, hag, .link hV hF t Φ =>
      forall_congr' fun a => forall_congr' fun c => by
        rw [interp_shift hag t]
        exact sat_shift (hs.boxIn.insert _) ((hag.boxPush a).extend (hs.boxIn.rootFresh le_rfl) _) Φ
  | k, _, _, h, _, _, env₁, env₂, hs, hag, .linkx hV hF y hy t Φ => by
      constructor
      · rintro ⟨Y, h₂, a, c, hsat⟩
        obtain ⟨Y₀, hy₀⟩ := hy
        have hYY : Y₀ = Y := by
          have e' := h y _ hy₀
          rw [h₂] at e'
          cases e'
          rfl
        subst hYY
        have href := hag y _ hy₀
        refine ⟨Y₀, hy₀, ⟨a.1, by rw [href]; exact a.2⟩, c, ?_⟩
        rw [interp_shift hag t] at hsat
        exact (sat_shift ((hs.diaIn y).insert _)
          ((hag.diaPush hy₀ ⟨a.1, _⟩ a.2).extend ((hs.diaIn y).rootFresh le_rfl) _) Φ).mp hsat
      · rintro ⟨Y, hr', a, c, hsat⟩
        have href := hag y _ hr'
        refine ⟨Y, h y _ hr', ⟨a.1, by rw [← href]; exact a.2⟩, c, ?_⟩
        rw [interp_shift hag t]
        exact (sat_shift ((hs.diaIn y).insert _)
          ((hag.diaPush hr' a _).extend ((hs.diaIn y).rootFresh le_rfl) _) Φ).mpr hsat

/-- ⭐The semantic content of the 4 rule: a shifted `□`-body holds two steps in exactly when the
    body holds at the composite step. -/
theorem sat_shift_twoBox (hF : ModalSys.Four = true) {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (hs : Γ.boxIn.SlotsFrom 0) (φ : WFF σ Γ.boxIn 0) (v : M.frame.Acc w) (s : M.frame.Acc v.1) :
    M.sat ((env.boxPush v).boxPush s) (WFF.shift (Ctx.shifts_boxIn_boxIn hF Γ) hs φ) ↔
      M.sat (env.boxPush ⟨s.1, ⟨M.frame.trans hF v.2.down s.2.down⟩⟩) φ :=
  sat_shift hs (Env.shiftAgree_twoBox hF env v s) φ

end Model

end V12M
