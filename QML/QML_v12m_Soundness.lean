import QML.QML_v12m_SatInst
import QML.QML_v12m_SemUp
import QML.QML_v12m_SemStrongT
import QML.QML_v12m_SemHere
import QML.QML_v12m_SemBack
import QML.QML_v12m_SemRealise
import QML.QML_v12m_SemRefl
import QML.QML_v12m_SemLink
import QML.QML_v12m_SemEqH
import QML.QML_v12m_SemLoopB

/-!
# QML v12m — soundness

⭐`Model.soundness`: if `Δ ⊢ φ` then, in every model, at every world, in every environment in which
all hypotheses hold, `φ` holds.  By induction on the proof.

The contexts of proofs have no visible address ending in a projection (`Ctx.NoProjLast`; every
presented context qualifies), which the substitution lemma needs.
-/

namespace V12M

variable [ModalSys]

universe u v

namespace Model

variable {σ : Signature}

theorem hyps_cons {M : Model.{u, v} σ} {Γ : Ctx} {w : M.frame.W} {env : M.Env Γ w}
    {ψ : WFF σ Γ 0} {Δ : List (WFF σ Γ 0)} (h : M.sat env ψ) (hΔ : ∀ χ ∈ Δ, M.sat env χ) :
    ∀ χ ∈ ψ :: Δ, M.sat env χ := by
  intro χ hχ
  rcases List.mem_cons.mp hχ with rfl | h'
  · exact h
  · exact hΔ χ h'

/-- ⭐**The bridge's formula means `◇_u φ`**, in both its forms (`WFF.diaOpt`): along some arrow
    `u` is present and `φ` holds in its view.  Along the arrow by `Env.diaPush_agree_optPush`; at
    the identity (T and 4 with `Opt`, docs §12.53) the kept object's identity content along `a` is
    `u`'s content along `a` (`Env.witT_boxPush_keep`), and the identity view of `u.keep` agrees
    with `◇_u`'s (`Env.agree_optPushT_diaPush`). -/
theorem sat_diaOpt {M : Model.{u, v} σ} (hO : ModalSys.Opt = true) {Γ : Ctx} {w : M.frame.W}
    (env : M.Env Γ w) (u : VarSymb) (hu : ∃ X, Γ.ref u = some (.VTypeDia X))
    (φ : WFF σ (Γ.diaIn u) 0) :
    M.sat env (WFF.diaOpt hO u hu φ) ↔ M.sat env (.dia u hu φ) := by
  obtain ⟨X, hr⟩ := id hu
  by_cases hk : ModalSys.keepOpt = true
  · obtain ⟨hk₁, -⟩ := ModalSys.keepOpt_flags hk
    obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk₁
    have hb : Γ.boxIn.witT (.step u .keep) = some X :=
      Ctx.witT_of hT hO ((Ctx.ref_nonproj _ rfl).trans (Ctx.boxIn_keep_of' hF hr rfl))
    have hW : ∀ a : M.frame.Acc w, (env.boxPush a).witT (.step u .keep) hb =
        posPart (env.ref u hr) a := fun a => Env.witT_boxPush_keep env hr a hk hb
    have key : ∀ (a : M.frame.Acc w) (hm : a ∈ (M.posEval (env.ref u hr)).1)
        (hd : ((env.boxPush a).witT (.step u .keep) hb).Dom),
        M.sat ((env.boxPush a).optPushT (.step u .keep) hb hd)
          (WFF.mono (Ctx.le_diaIn_optInT hk Γ u) φ) ↔ M.sat (env.diaPush u hr ⟨a, hm⟩) φ :=
      fun a hm hd => sat_mono ((Env.agree_optPushT_diaPush env hk hr ⟨a, hm⟩ hb hd
        (hW a)).flip _) φ (fun _ _ _ hy => absurd (Ctx.boxIn_wit.mp hy).2.1 (by rw [hk]; decide))
        fun _ => (Frame.Stack.restrict_self _ _ _).symm
    rw [WFF.diaOpt_ident hO hk u hu φ]
    constructor
    · intro h
      by_contra hne
      refine h fun a ca ha => hne ?_
      back_off ca
      obtain ⟨X', h', hd, hs⟩ := ha
      obtain rfl : X = X' := Option.some.inj (hb.symm.trans h')
      have hm : a ∈ (M.posEval (env.ref u hr)).1 := by rw [hW a] at hd; exact hd
      exact ⟨X, hr, ⟨a, hm⟩, M.frame.someBack _, (key a hm hd).mp hs⟩
    · rintro ⟨X', hr', w', c, hφ⟩ hb'
      back_off c
      obtain rfl : X = X' := by
        have := hr.symm.trans hr'
        cases this
        rfl
      exact hb' w'.1 (M.frame.someBack _)
        ⟨X, hb, by rw [hW w'.1]; exact w'.2, (key w'.1 w'.2 _).mpr hφ⟩
  · have hk' : ModalSys.keepOpt = false := Bool.eq_false_iff.mpr hk
    rw [WFF.diaOpt_arrow hO u hu φ hk']
    constructor
    · intro h
      by_contra hne
      refine h fun w' c hw => hne ?_
      obtain ⟨X, hX, hd, hφ⟩ := hw
      have hr := (Ctx.boxIn_wit.mp hX).2.2
      exact ⟨X, hr, ⟨w', hd⟩, c, (sat_mono (Env.diaPush_agree_optPush env hO hr ⟨w', hd⟩
        (c := c) (c' := c) hk') φ (fun _ _ _ _ => rfl)
        fun _ => (Frame.Stack.restrict_self _ _ _).symm).mp hφ⟩
    · rintro ⟨X, hr, w', c, hφ⟩ hb
      exact hb w'.1 c ⟨X, Ctx.boxIn_wit.mpr ⟨hO, hk', hr⟩, w'.2,
        (sat_mono (Env.diaPush_agree_optPush env hO hr w' (c := c) (c' := c) hk') φ
          (fun _ _ _ _ => rfl) fun _ => (Frame.Stack.restrict_self _ _ _).symm).mpr hφ⟩

/-- Pair elimination's formulas hold in one environment exactly when their premises hold in
    another (the components read by projection). -/
theorem sat_bindPair {M : Model.{u, v} σ} {Γ : Ctx} {d : ℕ} {w : M.frame.W} (hnp : Γ.NoProjLast)
    (u₁ u₂ z : ℕ) (hu : u₁ ≠ u₂) (hz₁ : z ≠ u₁) (hu₁ : Γ.RootFresh (.free u₁))
    (hu₂ : Γ.RootFresh (.free u₂)) (hzf : Γ.RootFresh (.free z)) (hs : Γ.SlotsFrom d)
    (A B : VarType) (envZ : M.Env (Γ.insert (.free z) (.VTypeProd A B)) w)
    (hop : envZ.OpenedT)
    (hot : ∀ hU : ModalSys.upOn = true, Model.StackOT (envZ.up hU) := by up_triv)
    (hnpH : ModalSys.upOn = true → Γ.HomesNPL := by up_triv) :
    ∃ E : M.Env ((Γ.insert (.free u₁) A).insert (.free u₂) B) w, E.OpenedT ∧
      (∀ hU : ModalSys.upOn = true, Model.StackOT (envZ.up hU) → Model.StackOT (E.up hU)) ∧
      (∀ hU : ModalSys.upOn = true, envZ.Linked hU → E.Linked hU) ∧
      ∀ φ, M.sat envZ (WFF.bindPair u₁ u₂ z hu hz₁ hu₁ hu₂ hzf hs A B φ) ↔ M.sat E φ := by
  have hne₁₂ : Root.free u₁ ≠ Root.free u₂ := fun h => hu (Root.free.inj h)
  have hne_z₁ : Root.free z ≠ Root.free u₁ := fun h => hz₁ (Root.free.inj h)
  let E₁ := (envZ.restrict (Ctx.Le.refl _)).extend (.free u₁)
    (envZ.ref (.step (.root (.free z)) .fst) (Ctx.ref_insert_fst _ _ A B))
  let E₁' := E₁.restrict (Ctx.insert_swap_le hne_z₁.symm A (.VTypeProd A B))
  let E₂ := (E₁'.restrict
    (Ctx.le_insert (hzf.insert_ne hne_z₁.symm A).rf (.VTypeProd A B))).extend
    (.free u₂) (E₁'.ref (.step (.root (.free z)) .snd) (Ctx.ref_insert_snd _ _ A B))
  have L₁ := Ctx.insert_swap_le (Γ := Γ) hne_z₁.symm A (.VTypeProd A B)
  have L₂ := Ctx.le_insert (hzf.insert_ne hne_z₁.symm A).rf (.VTypeProd A B)
  have hop₁ : E₁'.OpenedT :=
    ((hop.restrict (Ctx.Le.refl _)).extend (hu₁.insert_ne hne_z₁ _).rf _).restrict _
  refine ⟨E₂, (hop₁.restrict _).extend (hu₂.insert_ne hne₁₂ A).rf _,
    fun hU h => Model.stackOT_restrict _ _ (Model.stackOT_restrict _ _
      (Model.stackOT_restrict _ _ h)),
    fun _ h => Env.linked_extend (E₁'.restrict L₂) (.free u₂) _
      (Env.linked_restrict L₂ rfl rfl E₁' (Env.linked_restrict L₁ rfl rfl E₁
        (Env.linked_extend (envZ.restrict (Ctx.Le.refl _)) (.free u₁) _
          (Env.linked_restrict _ rfl rfl envZ h)))), fun φ => ?_⟩
  exact (sat_renameRoot envZ (hnp.insert _ _) (.free u₁) (hu₁.insert_ne hne_z₁ _) (Ctx.Le.refl _)
      (.step (.root (.free z)) .fst) (Ctx.ref_insert_fst _ _ A B)
      ((hs.insertFree z _).insertFree u₁ A) (hs.insertFree z _) _ (fun _ _ => hop)
      (fun hU => stackGen_of_stackOT _ (hot hU)) hnpH
      fun hU => ⟨hnp.insert _ _, hnpH hU⟩).trans
    ((sat_mono (env := E₁') (Env.agree_restrict _ E₁) _ (fun _ _ _ _ => rfl)
      (Env.upAgree_restrict _ E₁)).trans
      (sat_renameRoot E₁' (hnp.insert _ A) (.free u₂) (hu₂.insert_ne hne₁₂ A)
        (Ctx.le_insert (hzf.insert_ne hne_z₁.symm A).rf _) (.step (.root (.free z)) .snd)
        (Ctx.ref_insert_snd _ _ A B) ((hs.insertFree u₁ A).insertFree u₂ B)
        ((hs.insertFree u₁ A).insertFree z _) φ (fun _ _ => hop₁)
        (fun hU => stackGen_of_stackOT _ (Model.stackOT_restrict _ _
          (Model.stackOT_restrict _ _ (hot hU))))
        hnpH fun hU => ⟨(hnp.insert _ _).insert _ _, hnpH hU⟩))

/-- ⭐**Strong T's hypothesis holds of a possible object realised here by `t`**, in both forms: the
    `Here` atom with `Opt` off; with `Opt` on the identity view `◇⁰ᵀ_c (c.at ≡ t)`, where `Ind`
    is equality (`IndInvariant.eq_of_opt`) and `≡` is identity (`sat_eqH`). -/
theorem sat_realHyp_extend {M : Model.{u, v} σ} (hM : M.IndInvariant) (hT : ModalSys.T = true)
    {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hop : env.OpenedT) (r : Root)
    (hr : Γ.RootFresh r) {A : VarType} (p : M.frame.Dom (.VTypeDia A) w) {a : Ann A}
    (t : Term σ Γ A a) (hm : M.frame.reflAcc hT w ∈ (M.posEval p).1)
    (hc : M.Ind ((M.posEval p).2 ⟨M.frame.reflAcc hT w, hm⟩) (interp env t)) :
    M.sat (env.extend r p) (WFF.realHyp hT (.root r) (Ctx.ref_insert_root Γ r (.VTypeDia A))
      (Term.weaken hr.rf (.VTypeDia A) t)) := by
  by_cases hO : ModalSys.Opt = true
  · rw [WFF.realHyp_opt hT hO]
    have hslot : (env.extend r p).ref (.root r) (Ctx.ref_insert_root Γ r (.VTypeDia A)) = p :=
      Env.extend_root env r p (Ctx.ref_insert_root Γ r (.VTypeDia A))
    have hw := Ctx.witT_of hT hO (Ctx.ref_insert_root Γ r (.VTypeDia A))
    have hd : ((env.extend r p).witT (.root r) hw).Dom := by
      change M.frame.reflAcc hT w ∈ (M.posEval (A := A)
        ((env.extend r p).ref (.root r) (Ctx.ref_insert_root Γ r (.VTypeDia A)))).1
      rw [hslot]
      exact hm
    refine ⟨A, hw, hd, ?_⟩
    rw [sat_eqH hO, interp_eta,
      interp_mono (Env.agree_optPushT _ (hop.extend hr.rf p) hw hd)]
    have key : ∀ (q : M.frame.Dom (.VTypeDia A) w) (_ : q = p)
        (h : M.frame.reflAcc hT w ∈ (M.posEval q).1),
        (M.posEval q).2 ⟨M.frame.reflAcc hT w, h⟩ =
          (M.posEval p).2 ⟨M.frame.reflAcc hT w, hm⟩ := by
      intro q hq h
      subst hq
      rfl
    refine Eq.trans ?_ ((hM.eq_of_opt hO _ _ hc).trans
      (interp_mono (Env.agree_extend env hr.rf p) t).symm)
    change (if hv : VarSymb.step (.root r) .at = .step (.root r) .at then _ else _) = _
    rw [dif_pos rfl]
    exact key _ hslot hd
  · rw [WFF.realHyp_noOpt hT (Bool.eq_false_iff.mpr hO)]
    exact (sat_hereAt_extend hT env r hr p t).mpr ⟨hm, hc⟩

/-- ⭐**NecT's hypothesis holds of a necessary object whose value here is `t`'s**: `c.here`
    denotes the value at the own arrow (`Env.ref_here`), and `≡` is identity (`sat_eqH`). -/
theorem sat_necHyp_extend {M : Model.{u, v} σ} (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (r : Root)
    (hr : Γ.RootFresh r) {A : VarType} (n : M.frame.Nec A w) {a : Ann A} (t : Term σ Γ A a)
    (hn : M.necEval n (M.frame.reflAcc hT w) = interp env t) :
    M.sat (env.extend (T := .VTypeBox A) r n)
      (WFF.necHyp hT hO (.root r) (Ctx.ref_insert_root Γ r (.VTypeBox A))
        (Term.weaken hr.rf (.VTypeBox A) t)) := by
  have hslot : (env.extend (T := .VTypeBox A) r n).ref (.root r)
      (Ctx.ref_insert_root Γ r (.VTypeBox A)) = n :=
    Env.extend_root (T := .VTypeBox A) env r n (Ctx.ref_insert_root Γ r (.VTypeBox A))
  rw [WFF.necHyp, sat_eqH hO, interp_eta,
    Env.ref_here _ hT (Ctx.ref_insert_root Γ r (.VTypeBox A)), hslot]
  exact hn.trans (interp_mono (Env.agree_extend (T := .VTypeBox A) env hr.rf n) t).symm

/-- A closed formula's truth depends only on the world. -/
theorem sat_closed {M : Model.{u, v} σ} {Γ Γ' : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (env' : M.Env Γ' w) {d : ℕ} (ψ : WFF σ Ctx.empty d) :
    M.sat env (ψ.closed Γ) ↔ M.sat env' (ψ.closed Γ') :=
  have e₀ : M.Env Ctx.empty w := Env.empty w
  (sat_mono (env := e₀) (fun _ _ h => nomatch h) ψ (fun _ _ _ h => (nomatch h))
    fun _ => rfl).trans
    (sat_mono (env := e₀) (fun _ _ h => nomatch h) ψ (fun _ _ _ h => (nomatch h))
      fun _ => rfl).symm

/-- ⭐**`here_keep` is valid** (T + 4): at a member `b` of `x`'s extent along `a`, `x` kept
    there has the identity in its extent, since `a ; refl = a` (`trans_refl`), and its content
    there is `bd` read at `x`'s content at `a`, across the shift (`Env.shiftAgree_diaKeep`). -/
theorem sat_hereKeep {M : Model.{u, v} σ} (hT : ModalSys.T = true) (hF : ModalSys.Four = true)
    {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) {x : VarSymb} {X : VarType}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hr : Γ.ref x = some (.VTypeDia X))
    (b : (M.posEval (env.ref x hr)).1) {A : VarType} {a : Ann A}
    (bd : Term σ (Γ.diaIn x) A a) (hO : ModalSys.Opt = false) :
    sat (env.diaPush x hr b) (WFF.here (d := 0) hT (Term.mono (Ctx.le_boxIn_diaIn Γ x)
      (Term.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
        (Term.shift (Ctx.shifts_diaIn_keep hF Γ x) bd))) bd) := by
  obtain ⟨⟨u, ⟨r⟩⟩, hb₀⟩ := b
  have hk : Γ.boxIn.ref (.step x .keep) = some (.VTypeDia X) :=
    Ctx.ref_keep_of' hF hr VarType.keepable_dia
  change Realised hT (interp _ (Term.mono _ _)) _
  rw [interp_mono (Env.box_dia_agree env hr ⟨⟨u, ⟨r⟩⟩, hb₀⟩ (c := M.frame.someBack _)
    (c' := M.frame.someBack _))]
  unfold Realised
  rw [dia_beta _ _ hk _ (fun _ => M.frame.someBack _)]
  have hm₀ : (⟨u, ⟨M.frame.trans hF r (M.frame.refl hT u)⟩⟩ : M.frame.Acc w) ∈
      (M.posEval (env.ref x hr)).1 := by
    rw [M.frame.trans_refl hT hF]
    exact hb₀
  have H := congrArg Prod.fst (M.posKeep_full hF (env.ref x hr) ⟨u, ⟨r⟩⟩)
  have hm : M.frame.reflAcc hT u ∈
      (M.posEval ((env.boxPush ⟨u, ⟨r⟩⟩).ref (.step x .keep) hk)).1 :=
    (congrArg (fun S : M.frame.PosSec _ _ => M.frame.reflAcc hT u ∈ S.1) H).mpr hm₀
  refine ⟨hm, ?_⟩
  change M.Ind (interp ((env.boxPush ⟨u, ⟨r⟩⟩).diaPush (.step x .keep) hk ⟨_, hm⟩)
    (Term.shift (Ctx.shifts_diaIn_keep hF Γ x) bd)) _
  rw [interp_shift (Env.shiftAgree_diaKeep hF env hr ⟨u, ⟨r⟩⟩ (M.frame.reflAcc hT u) hm₀ hk hm)
    bd]
  change M.Ind (interp (env.diaPush x hr
    ⟨⟨u, ⟨M.frame.trans hF r (M.frame.refl hT u)⟩⟩, hm₀⟩) bd) _
  revert hm₀
  rw [M.frame.trans_refl hT hF]
  intro _
  exact M.Ind_refl _

/-- ⭐**The hypothesis `keep_lift` hands its subproof holds of the lifted object**: along the
    leg's arrow, `c.keep` is the object the premise found there (`Model.keepLift`). -/
theorem sat_liftRead {M : Model.{u, v} σ} (hF : ModalSys.Four = true) {T : VarType}
    (hl : T.liftable = true) {Γ : Ctx} [Γ.NoSlots] {w : M.frame.W} (env : M.Env Γ w) {c : ℕ}
    (hc : Γ.RootFresh (.free c)) (O : OutLeg Γ) (φ : WFF σ (O.view.insert (.bnd 0) T) 1)
    (i : O.Arr env) (m : M.frame.Dom T w) {o : M.frame.Dom T (O.acc env i).1}
    (hm : M.necEval (GFunc.eval M.ops (GFunc.keep (σ := σ) hF (VarType.keepable_of_liftable hl))
      w m) (O.acc env i) = o)
    (ho : M.sat ((O.push env i).extend (.bnd 0) o) φ) :
    M.sat (env.extend (.free c) m) (WFF.liftRead hF hl O hc φ) := by
  have hag := Env.agree_extend env hc.rf m
  cases O with
  | nec =>
      refine (OutLeg.sat_dia _ .nec _).mpr ⟨i, ?_⟩
      change M.sat ((env.extend (.free c) m).boxPush i) (WFF.instantiate _ _ _)
      rw [sat_instantiate _ (Ctx.noProjLast_boxIn _) _ _ _ fun _ _ => Env.openedT_boxPush _ _,
        interp_eta]
      have key : ∀ h, ((env.extend (.free c) m).boxPush i).ref
          (.step (.root (.free c)) .keep) h = o := fun _ => by
        change M.necEval (GFunc.eval M.ops (GFunc.keep _ _) w
          ((env.extend (.free c) m) (.root (.free c)) T (Ctx.ref_insert_root Γ _ T))) i = o
        rw [Env.extend_root]
        exact hm
      rw [key]
      exact (sat_mono (Env.extend_agree (Env.boxPush_agree hag i) (.bnd 0) o) φ
        fun _ => Env.extend_witAgree (Env.boxPush_witAgree hag i) _ o).mpr ho
  | pos y hy =>
      have href := Env.ref_agree hag y hy.choose_spec
      have hle := Ctx.le_insert hc.rf T
      refine ⟨_, hle.ref hy.choose_spec, ⟨i.1, by rw [← href]; exact i.2⟩, M.frame.someBack _, ?_⟩
      rw [sat_instantiate _ (Ctx.noProjLast_diaIn _ _) _ _ _ fun _ _ => Env.openedT_diaPush _ _ _ _,
        interp_eta]
      have key : ∀ h, ((env.extend (.free c) m).diaPush y (hle.ref hy.choose_spec)
          ⟨i.1, by rw [← href]; exact i.2⟩).ref (.step (.root (.free c)) .keep) h = o :=
        fun _ => by
          change M.necEval (GFunc.eval M.ops (GFunc.keep _ _) w
            ((env.extend (.free c) m) (.root (.free c)) T (Ctx.ref_insert_root Γ _ T))) i.1 = o
          rw [Env.extend_root]
          exact hm
      rw [key]
      exact (sat_mono (Env.extend_agree (Env.diaPush_agree hag hy.choose_spec i _) (.bnd 0) o)
        φ fun _ => Env.extend_witAgree (Env.diaPush_witAgree hag hy.choose_spec i _) _ o).mpr ho

/-- ⭐**The join follows from the `◇`-lift** (docs §3 4, "4's strong forms", Finding 3): along
    an arrow, every member of a possible object's extent there lies, composed with the arrow, in
    the extent of a possible object here, with the same content.  The `◇`-lift gives `z` with
    `posKeep z a = q`, and the weak law (`Model.posKeep_full`) pulls the extent back. -/
theorem join_of_keepLift (M : Model.{u, v} σ) (hF : ModalSys.Four = true)
    (hW : ModalSys.FourStrongW = true) {A : VarType} {w : M.frame.W} (a : M.frame.Acc w)
    (q : M.frame.Pos A a.1) (b : M.frame.Acc a.1) (hb : b ∈ (M.posEval q).1) :
    ∃ (z : M.frame.Pos A w)
      (hz : (⟨b.1, ⟨M.frame.trans hF a.2.down b.2.down⟩⟩ : M.frame.Acc w) ∈ (M.posEval z).1),
      (M.posEval z).2 ⟨_, hz⟩ = (M.posEval q).2 ⟨b, hb⟩ := by
  obtain ⟨z, hz⟩ := M.keepLift hF (T := .VTypeDia A) (by simp [VarType.liftableR, hW]) a q
  change M.necEval (M.ops.posKeep hF z) a = q at hz
  have H := congrArg Prod.fst (M.posKeep_full hF z a)
  rw [hz] at H
  have hm : b ∈ {b' : M.frame.Acc a.1 | (⟨b'.1, ⟨M.frame.trans hF a.2.down b'.2.down⟩⟩ :
      M.frame.Acc w) ∈ (M.posFull z).1.1} := by
    exact (congrArg (fun S : M.frame.PosSec A a.1 => b ∈ S.1) H).mp hb
  exact ⟨z, hm, (sec_apply H ⟨b, hb⟩ hm).symm⟩

/-- `⇑` is off where `Opt` is: what the `Opt`-off rules give `Tame` from. -/
macro "up_on_off" : tactic => `(tactic| exact ModalSys.upOn_eq_false_of_noOpt (by opt_off))

/-- ⭐**B's transfer** (B1), semantically: at a genuine home, an up-local `χ` true at every
    successor is true, read back through `ret`, at home. -/
theorem sat_B_up {M : Model.{u, v} σ} {Γ : Ctx} [Γ.NoSlots]
    (hU : ModalSys.upOn = true) (hT : ModalSys.T = false) (hF : ModalSys.Four = false)
    (hh : Γ.home.isSome = true) {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (hup : Γ.HomesNPL ∧ StackOT (env.up hU)) (χ : WFF σ Γ.boxIn 0) (hχ : χ.upReach = 0)
    (hbox : M.sat env (.box χ)) :
    M.sat env (.up hU hh (WFF.subst (Subst.retIdx Γ) (Subst.retS Γ.up)
      (Subst.ok_retS_box hU hF) (Subst.coh_retS_box hU hF (Ctx.NoSlots.upFreshH (Γ := Γ) hU).self)
      Ctx.NoSlots.slots (Ctx.slotsFrom_up' hU) χ)) := by
  rcases Γ with ⟨ty, wit, wd, ac, _ | H, lk⟩
  · cases hh
  obtain ⟨d, r, e, ⟨-, hgen⟩, hrest⟩ := stackOT_top (env.up hU) hup.2
  obtain ⟨a, rb, hback, hbackPos⟩ := hgen (ModalSys.B_of_upOn hU)
  rw [sat_up]
  change M.satUpOf (env.upPair (env.up hU)) _
  rw [e, Env.upPair_push, satUpOf_some]
  have hnpH : H.HomeNPL := hup.1
  refine (sat_substG _ _ _ _ _ (Ctx.noProjLast_boxIn _) _ χ
    (fun hT' _ => absurd hT' (by rw [hT]; decide)) (fun _ => ⟨hT, hF⟩)
    (fun _ => stackGen_of_stackOT _ hrest) (fun _ => Ctx.HomesNPL.boxIn hnp hup.1)
    (fun _ => ⟨Ctx.noProjLast_upFrom (Ctx.homeNPL_iff.mp hnpH).1,
      Ctx.HomesNPL.up hup.1⟩)).mpr ?_
  -- out along the home's arrow back, back along its arrow in: a pair `□χ` covers (§12.70 (α′))
  have h₁ := (sat_upLocal
    (env := env.boxPush (backAcc (Δ := ⟨ty, wit, wd, ac, some H, lk⟩) d rb) (fun _ => a))
    (fun v T hv => (retS_agree env d r hU hF rb hback (c := fun _ => a) v T hv).symm)
    (retS_witAgree env d r hU hF rb hbackPos) χ hχ).mpr
      (hbox (backAcc (Δ := ⟨ty, wit, wd, ac, some H, lk⟩) d rb) (fun _ => a))
  rwa [WFF.mono_refl] at h₁

/-- ⭐**Soundness**, with `⇑`: `Tame` is asked for only while `⇑` is off (only `Opt`-off rules use
    it), and every home above the context keeps soundness's invariants (`Ctx.HomesNPL`,
    `Model.StackOT`). -/
theorem soundness_up {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} (p : Proof σ Γ Δ φ) :
    ∀ (M : Model.{u, v} σ), M.IndInvariant → ∀ {w : M.frame.W} (env : M.Env Γ w),
      (ModalSys.upOn = false → Γ.Tame) → Γ.NoProjLast → env.OpenedT →
      (∀ hU : ModalSys.upOn = true,
        Γ.HomesNPL ∧ Model.StackOT (env.up hU) ∧ env.Linked hU) →
      (∀ ψ ∈ Δ, M.sat env ψ) → M.sat env φ := by
  induction p with
  | @ax Γ φ =>
      intro M hM w env hfin hnp hop hup hΔ
      exact hΔ φ List.mem_cons_self
  | @weak Γ Δ φ ψ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact ih M hM env hfin hnp hop hup (fun χ hχ => hΔ χ (List.mem_cons_of_mem _ hχ))
  | @contr Γ Δ φ ψ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact ih M hM env hfin hnp hop hup (hyps_cons (hΔ ψ List.mem_cons_self) hΔ)
  | @exch Γ Δ₁ Δ₂ φ ψ χ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact ih M hM env hfin hnp hop hup (fun θ hθ => hΔ θ (by
        simp only [List.mem_append, List.mem_cons] at hθ ⊢
        tauto))
  | @weak_ctx Γ Δ φ u T hu p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (sat_weaken_restrict hu.rf env φ).mpr
        (ih M hM (env.restrict _) (fun h => (hfin h).mono (Ctx.le_insert hu.rf T))
            (hnp.of_insert hu.rf)
          (hop.restrict _) (Env.hup_restrict (Ctx.le_insert hu.rf T) rfl rfl env hup) (fun ψ hψ =>
          (sat_weaken_restrict hu.rf env ψ).mp (hΔ _ (List.mem_map.mpr ⟨ψ, hψ, rfl⟩))))
  | @and_intro Γ Δ φ ψ p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      exact ⟨ihp M hM env hfin hnp hop hup hΔ, ihq M hM env hfin hnp hop hup hΔ⟩
  | @and_elim_l Γ Δ φ ψ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (ih M hM env hfin hnp hop hup hΔ).1
  | @and_elim_r Γ Δ φ ψ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (ih M hM env hfin hnp hop hup hΔ).2
  | @or_intro_l Γ Δ φ ψ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact Or.inl (ih M hM env hfin hnp hop hup hΔ)
  | @or_intro_r Γ Δ φ ψ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact Or.inr (ih M hM env hfin hnp hop hup hΔ)
  | @or_elim Γ Δ φ ψ χ p q r ihp ihq ihr =>
      intro M hM w env hfin hnp hop hup hΔ
      exact
        (ihp M hM env hfin hnp hop hup hΔ).elim (fun h => ihq M hM env hfin hnp hop hup
            (hyps_cons h hΔ))
        (fun h => ihr M hM env hfin hnp hop hup (hyps_cons h hΔ))
  | @imp_intro Γ Δ φ ψ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact fun h => ih M hM env hfin hnp hop hup (hyps_cons h hΔ)
  | @imp_elim Γ Δ φ ψ p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      exact ihp M hM env hfin hnp hop hup hΔ (ihq M hM env hfin hnp hop hup hΔ)
  | @top_intro Γ Δ =>
      intro M hM w env _ _ _ _ _
      trivial
  | @bot_elim Γ Δ φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (ih M hM env hfin hnp hop hup hΔ).elim
  | @lem Γ Δ φ =>
      intro M hM w env _ _ _ _ _
      exact Classical.em (M.sat env φ)
  | @all_intro Γ _ Δ u T hu φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ o
      exact (sat_bindFree env hnp u hu Ctx.NoSlots.slots T o φ (fun _ _ => hop)
          (fun hU => stackGen_of_stackOT _ (hup hU).2.1) fun hU => (hup hU).1).mpr
        (ih M hM (env.extend (.free u) o) (fun h => (hfin h).insert hu T) (hnp.insert _ T)
          (hop.extend hu.rf o) (Env.hup_extend hup _ _) (fun ψ hψ => by
          obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
          exact (sat_weaken env hu.rf o χ).mpr (hΔ χ hχ)))
  | @all_elim Γ _ Δ T φ a t p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (sat_instantiate env hnp Ctx.NoSlots.slots t φ (fun _ _ => hop)
          (fun hU => stackGen_of_stackOT _ (hup hU).2.1) fun hU => (hup hU).1).mpr
        (ih M hM env hfin hnp hop hup hΔ (interp env t))
  | @ex_intro Γ _ Δ T φ a t p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact ⟨interp env t,
        (sat_instantiate env hnp Ctx.NoSlots.slots t φ (fun _ _ => hop)
          (fun hU => stackGen_of_stackOT _ (hup hU).2.1) fun hU => (hup hU).1).mp
          (ih M hM env hfin hnp hop hup hΔ)⟩
  | @ex_elim Γ _ Δ u T hu φ ψ p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨o, ho⟩ := ihp M hM env hfin hnp hop hup hΔ
      have h₁ := (sat_bindFree env hnp u hu Ctx.NoSlots.slots T o φ (fun _ _ => hop)
          (fun hU => stackGen_of_stackOT _ (hup hU).2.1) fun hU => (hup hU).1).mp ho
      exact (sat_weaken env hu.rf o ψ).mp
        (ihq M hM (env.extend (.free u) o) (fun h => (hfin h).insert hu T) (hnp.insert _ T)
          (hop.extend hu.rf o) (Env.hup_extend hup _ _) (hyps_cons h₁ (fun χ hχ => by
          obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp hχ
          exact (sat_weaken env hu.rf o χ').mpr (hΔ χ' hχ'))))
  | @eq_intro Γ Δ t =>
      intro M hM w env _ _ _ _ _
      exact rfl
  | @eq_elim Γ _ Δ φ t s p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      have he : interp env t = interp env s := ihp M hM env hfin hnp hop hup hΔ
      refine (sat_instantiate env hnp Ctx.NoSlots.slots s φ (fun _ _ => hop)
          (fun hU => stackGen_of_stackOT _ (hup hU).2.1) fun hU => (hup hU).1).mpr ?_
      rw [← he]
      exact (sat_instantiate env hnp Ctx.NoSlots.slots t φ (fun _ _ => hop)
          (fun hU => stackGen_of_stackOT _ (hup hU).2.1) fun hU => (hup hU).1).mp
        (ihq M hM env hfin hnp hop hup hΔ)
  | @pair_elim Γ _ A B u₁ u₂ z hu hz₁ hu₁ hu₂ hzf Δ φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      have hnpΓ := hnp.of_insert hzf.rf
      obtain ⟨E, hEo, hEs, hEl, hE⟩ :=
        sat_bindPair hnpΓ u₁ u₂ z hu hz₁ hu₁ hu₂ hzf Ctx.NoSlots.slots A B env hop
          (fun hU => (hup hU).2.1) (fun hU => (hup hU).1)
      have hfinΓ := fun h => (hfin h).mono (Ctx.le_insert hzf.rf _)
      exact (hE φ).mpr (ih M hM E (fun h => ((hfinΓ h).insert hu₁ A).insert
        (hu₂.insert_ne (fun h => hu (Root.free.inj h)) A) B) ((hnpΓ.insert _ A).insert _ B) hEo
        (fun hU => ⟨(hup hU).1, hEs hU (hup hU).2.1, hEl hU (hup hU).2.2⟩)
        (fun ψ hψ => (hE ψ).mp (hΔ _ (List.mem_map.mpr ⟨ψ, hψ, rfl⟩))))
  | @K_box Γ Δ φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ w' c
      exact ih M hM (env.boxPush w' c) (fun h => (hfin h).boxIn) (Ctx.noProjLast_boxIn Γ)
          (env.openedT_boxPush w') (Env.hup_boxPush env hnp hop hup w')
        (fun ψ hψ => hΔ _ (List.mem_map.mpr ⟨ψ, hψ, rfl⟩) w' c)
  | @K_dia Γ x hx Δ₁ Δ₂ φ ψ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨X, hr, w', c, hψ⟩ := hΔ _ List.mem_cons_self
      refine ⟨X, hr, w', c, ih M hM (env.diaPush x hr w' c) (fun h => (hfin h).diaIn x)
          (Ctx.noProjLast_diaIn Γ x)
        (env.openedT_diaPush x hr w') (Env.hup_diaPush env hnp hop hup x hr w') (hyps_cons hψ
            (fun χ hχ => ?_))⟩
      rcases List.mem_append.mp hχ with h₂ | h₁
      · have hb := hΔ (WFF.boxx x hx χ)
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨χ, h₂, rfl⟩)))
        by_contra hne
        exact hb ⟨X, hr, w', c, hne⟩
      · obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp h₁
        have hb := hΔ (WFF.box χ')
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨χ', hχ', rfl⟩)))
        exact (sat_mono (Env.box_dia_agree env hr w') χ' fun _ _ _ _ => rfl).mpr (hb w'.1 c)
  | @dia_bot Γ Δ x hx p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨_, _, _, _, h⟩ := ih M hM env hfin hnp hop hup hΔ
      exact h
  | @K_opt Γ hO k y hy Δ₁ Δ₂ φ ψ p ih =>
      cases k
      swap
      · intro M hM w env hfin hnp hop hup hΔ
        obtain ⟨X, hX, hd, hψ⟩ := hΔ _ List.mem_cons_self
        refine ⟨X, hX, hd, ih M hM (env.optPushT y hX hd) (fun h => (hfin h).optInT y)
            (hnp.optInT y)
          (hop.optPushT hX hd)
          (fun hU => ⟨(hup hU).1, (hup hU).2.1, Env.linked_optPushT env hX hd (hup hU).2.2⟩)
          (hyps_cons hψ (fun χ hχ => ?_))⟩
        rcases List.mem_append.mp hχ with h₂ | h₁
        · have hb := hΔ (WFF.optBox hO .ident y hy χ)
            (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨χ, h₂, rfl⟩)))
          by_contra hne
          exact hb ⟨X, hX, hd, hne⟩
        · obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp h₁
          have hb := hΔ χ' (List.mem_cons_of_mem _ (List.mem_append_right _ hχ'))
          exact (sat_mono (Env.agree_optPushT env hop hX hd) χ' fun _ _ _ _ => rfl).mpr hb
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨X, hX, hd, hψ⟩ := hΔ _ List.mem_cons_self
      refine ⟨X, hX, hd, ih M hM (env.optPush y hX hd) (fun h => (hfin h).optIn y) (hnp.optIn y)
        (hop.optPush hX hd)
        (fun hU => ⟨(hup hU).1, (hup hU).2.1, Env.linked_optPush env hX hd (hup hU).2.2⟩)
        (hyps_cons hψ (fun χ hχ => ?_))⟩
      rcases List.mem_append.mp hχ with h₂ | h₁
      · have hb := hΔ (WFF.optBox hO .arrow y hy χ)
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨χ, h₂, rfl⟩)))
        by_contra hne
        exact hb ⟨X, hX, hd, hne⟩
      · obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp h₁
        have hb := hΔ χ' (List.mem_cons_of_mem _ (List.mem_append_right _ hχ'))
        exact (sat_mono (Env.agree_optPush env hX hd) χ' fun _ _ _ _ => rfl).mpr hb
  | @opt_bot Γ Δ hO k y hy p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      cases k <;>
      · obtain ⟨_, _, _, h⟩ := ih M hM env hfin hnp hop hup hΔ
        exact h
  | @opt_reopen Γ Δ hO k y hy ψ p ih =>
      cases k
      swap
      · intro M hM w env hfin hnp hop hup hΔ
        obtain ⟨X, hX, hXd⟩ := hy
        obtain ⟨hd, -⟩ := hop y X hX hXd
        exact ⟨X, hX, hd, (sat_mono (Env.agree_optPushT env hop hX hd) ψ fun _ _ _ _ => rfl).mpr
          (ih M hM env hfin hnp hop hup hΔ)⟩
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨X, hX, hXd⟩ := hy
      obtain ⟨hd, -⟩ := env.opened y X hX hXd
      exact ⟨X, hX, hd, (sat_mono (Env.agree_optPush env hX hd) ψ fun _ _ _ _ => rfl).mpr
        (ih M hM env hfin hnp hop hup hΔ)⟩
  | @dia_opt Γ Δ hO u hu φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (sat_diaOpt hO env u hu φ).mpr (ih M hM env hfin hnp hop hup hΔ)
  | @opt_dia Γ Δ hO u hu φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (sat_diaOpt hO env u hu φ).mp (ih M hM env hfin hnp hop hup hΔ)
  | @D_box Γ Δ hD p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨v, ⟨hv⟩⟩ := M.frame.serial hD w
      exact ih M hM env hfin hnp hop hup hΔ ⟨v, ⟨hv⟩⟩ (M.frame.someBack _)
  | @D_ex Γ Δ hDS =>
      intro M hM w env _ _ _ _ _
      obtain ⟨p, ⟨v⟩⟩ := M.posSerial hDS w
      have hr : (env.extend (.bnd 0) (T := .VTypeDia .VTypeOne) p).ref (.root (.bnd 0))
          (Ctx.ref_insert_root Γ (.bnd 0) _) = p := by
        simp [Model.Env.ref, Model.Env.extend]
      exact ⟨p, .VTypeOne, Ctx.ref_insert_root Γ (.bnd 0) _, ⟨v.1, by rw [hr]; exact v.2⟩,
        M.frame.someBack _, trivial⟩
  | @T_box Γ _ hT Δ φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (sat_boxHere hT env Ctx.NoSlots.slots φ fun _ => ⟨hop, Ctx.NoSlots.slots⟩).mpr
        (ih M hM env hfin hnp hop hup hΔ ⟨w, ⟨M.frame.refl hT w⟩⟩ (M.frame.someBack _))
  | @four_box Γ _ hF Δ φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ v cv s cs
      back_off cv
      back_off cs
      exact (sat_shift_twoBox hF env Ctx.NoSlots.slots φ v s).mpr
        (ih M hM env hfin hnp hop hup hΔ ⟨s.1, ⟨M.frame.trans hF v.2.down s.2.down⟩⟩
          (M.frame.someBack _))
  | @four_dia Γ _ hF Δ x hx φ p ih =>
      -- An arrow of `x.keep`'s extent at a successor is the second half of one of `x`'s
      -- (`Model.posKeep_full`), and the kept view agrees with `x`'s across the shift.
      intro M hM w env hfin hnp hop hup hΔ v cv hd
      back_off cv
      obtain ⟨X, hr, b, cb, hb⟩ := hd
      back_off cb
      have hx' : Γ.ref x = some (.VTypeDia X) :=
        (Ctx.boxIn_keep ((Ctx.ref_nonproj _ rfl).symm.trans hr)).2.1
      have H := congrArg Prod.fst (M.posKeep_full hF (env.ref x hx') v)
      have hm : (⟨b.1.1, ⟨M.frame.trans hF v.2.down b.1.2.down⟩⟩ : M.frame.Acc w) ∈
          (M.posEval (env.ref x hx')).1 :=
        (congrArg (fun S : M.frame.PosSec _ _ => (b.1 : M.frame.Acc v.1) ∈ S.1) H).mp b.2
      exact ih M hM env hfin hnp hop hup hΔ ⟨X, hx', ⟨_, hm⟩, M.frame.someBack _,
        (sat_shift (φ := φ.neg) Ctx.NoSlots.slots
          (Env.shiftAgree_diaKeep hF env hx' v b.1 hm hr b.2)).mp hb⟩
  | @five_box Γ _ hF hV Δ φ p ih =>
      -- Any arrow `b` is the premise's arrow `a` followed by the arrow across, `a ; side a b`.
      intro M hM w env hfin hnp hop hup hΔ b cb
      back_off cb
      by_contra hb
      refine ih M hM env hfin hnp hop hup hΔ fun a ca ha => hb ?_
      back_off ca
      have h := (sat_shift_twoBox hF env Ctx.NoSlots.slots φ a (M.frame.sideAcc hV a b)).mp
        (ha (M.frame.sideAcc hV a b) (M.frame.someBack _))
      obtain ⟨t, ⟨c⟩⟩ := b
      dsimp only [Frame.sideAcc] at h
      rwa [M.frame.trans_side hF hV] at h
  | @five_dia Γ _ hF hV Δ x hx φ p ih =>
      -- `x`'s arrow `b`, moved across `v`, is in `x.keep`'s extent there, `v ; side v b = b`
      -- (`Model.posKeep_full`), and the kept view agrees with `x`'s across the shift.
      intro M hM w env hfin hnp hop hup hΔ v cv
      back_off cv
      obtain ⟨X, hr, ⟨⟨t, ⟨c⟩⟩, hb⟩, cb, hφ⟩ := ih M hM env hfin hnp hop hup hΔ
      back_off cb
      have e : M.frame.trans hF v.2.down (M.frame.side hV v.2.down c) = c :=
        M.frame.trans_side hF hV _ _
      have hrk : Γ.boxIn.ref (.step x .keep) = some (.VTypeDia X) :=
        Ctx.ref_keep_of' hF hr VarType.keepable_dia
      have hm : (⟨t, ⟨M.frame.trans hF v.2.down (M.frame.side hV v.2.down c)⟩⟩ : M.frame.Acc w) ∈
          (M.posEval (env.ref x hr)).1 := by
        rw [e]; exact hb
      have H := congrArg Prod.fst (M.posKeep_full hF (env.ref x hr) v)
      have hm' : M.frame.sideAcc hV v ⟨t, ⟨c⟩⟩ ∈
          (M.posEval ((env.boxPush v).ref (.step x .keep) hrk)).1 :=
        (congrArg (fun S : M.frame.PosSec _ _ => M.frame.sideAcc hV v ⟨t, ⟨c⟩⟩ ∈ S.1) H).mpr hm
      have key : ∀ (c' : M.frame.R w t) (hc : (⟨t, ⟨c'⟩⟩ : M.frame.Acc w) ∈
          (M.posEval (env.ref x hr)).1), c' = c → M.sat (env.diaPush x hr ⟨⟨t, ⟨c'⟩⟩, hc⟩) φ := by
        rintro c' hc rfl; exact hφ
      exact ⟨X, hrk, ⟨_, hm'⟩, M.frame.someBack _, (sat_shift Ctx.NoSlots.slots
        (Env.shiftAgree_diaKeep hF env hr v _ hm hrk hm') φ).mpr (key _ hm e)⟩
  | @five_refl Γ _ Δ hF hV hN O T hT φ =>
      intro M _ _ env _ _ _ _ _
      exact Model.sat_fiveRefl hF hV hN hT env O φ
  | @five_diaL Γ _ Δ hV hN y hy A a h χ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact Model.sat_fiveDiaL hV hN hM env y hy h χ (ih M hM env hfin hnp hop hup hΔ)
  | @five_dia_backL Γ _ Δ hV hN y hy A a h χ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact Model.sat_fiveDiaBackL hV hN hM env y hy h χ (ih M hM env hfin hnp hop hup hΔ)
  | @five_boxL Γ _ Δ hV hN hS D a t χ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact Model.sat_fiveBoxL hV hN hM hS env t χ (ih M hM env hfin hnp hop hup hΔ)
  | @five_gatherL Γ _ Δ hV hN hS h5 O B D a t χ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact Model.sat_fiveGatherL hV hN hM hS h5 env O t χ (ih M hM env hfin hnp hop hup hΔ)
  | @five_reflL Γ _ Δ hV hN hS B D χ =>
      intro M hM w env _ _ _ _ _
      exact (sat_mono (env := Model.Env.empty w) (fun _ _ h => nomatch h) _).mpr
        (Model.sat_fiveReflL hV hN hM hS _ χ)
  | @link_K Γ _ hV hN D a t u hu Δ φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ b cb
      have hnpb := Ctx.noProjLast_boxIn Γ
      refine (sat_bindFree (env.boxPush b cb) hnpb u hu _ D.ty _ φ).mpr ?_
      exact ih M hM _ (fun h => (hfin h).boxIn.insert hu D.ty) (hnpb.insert _ D.ty)
        (fun _ _ _ hv => by cases Ctx.insert_ne_some hv (fun he => by cases he))
        (Env.hup_extend (Env.hup_boxPush env hnp hop hup b) _ _)
        (fun ψ hψ => (sat_bindFree (env.boxPush b cb) hnpb u hu _ D.ty _ ψ).mp
          (hΔ _ (List.mem_map.mpr ⟨ψ, hψ, rfl⟩) b cb))
  | @linkx_K Γ _ hV hN y hy D a t u hu Δ₁ Δ₂ φ ψ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨Y, hr, b, cb, hψ⟩ := hΔ _ List.mem_cons_self
      have hnpd := Ctx.noProjLast_diaIn Γ y
      have hnpb := Ctx.noProjLast_boxIn Γ
      refine ⟨Y, hr, b, cb, (sat_bindFree _ hnpd u hu _ D.ty _ φ).mpr
        (ih M hM _ (fun h => ((hfin h).diaIn y).insert hu D.ty) (hnpd.insert _ D.ty)
          ((Env.openedT_diaPush env y hr b).extend hu.rf _)
          (Env.hup_extend (Env.hup_diaPush env hnp hop hup y hr b) _ _)
          (hyps_cons ((sat_bindFree _ hnpd u hu _ D.ty _ ψ).mp hψ) (fun χ hχ => ?_)))⟩
      rcases List.mem_append.mp hχ with h₂ | h₁
      · have hb := hΔ _
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨χ, h₂, rfl⟩)))
        refine (sat_bindFree _ hnpd u hu ((Ctx.NoSlots.slots (Γ := Γ)).diaIn y) D.ty _ χ).mp ?_
        by_contra hne
        exact hb ⟨Y, hr, b, cb, hne⟩
      · obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp h₁
        have hb := hΔ _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_map.mpr ⟨χ', hχ', rfl⟩)))
        exact (sat_mono (Env.extend_agree (Env.box_dia_agree env hr b) (.free u) _) χ').mpr
          ((sat_bindFree _ hnpb u _ _ D.ty _ χ').mp (hb b.1 cb))
  | @link_map Γ _ Δ hV hN O D E f a t Φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (Model.sat_linkMap hV hN hnp env O f t Φ).mp (ih M hM env hfin hnp hop hup hΔ)
  | @link_comap Γ _ Δ hV hN O D E f a t Φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (Model.sat_linkMap hV hN hnp env O f t Φ).mpr (ih M hM env hfin hnp hop hup hΔ)
  | @link_oneI Γ _ Δ hV hN O Φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (Model.sat_linkOne hV hN env O Φ).mpr (ih M hM env hfin hnp hop hup hΔ)
  | @link_oneE Γ _ Δ hV hN O Φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (Model.sat_linkOne hV hN env O Φ).mp (ih M hM env hfin hnp hop hup hΔ)
  | @here_keep Γ _ Δ hT hF x hx A a bd hO =>
      intro M hM w env hfin hnp hop hup hΔ hd
      obtain ⟨X, hr, b, cb, hb⟩ := hd
      back_off cb
      exact hb (sat_hereKeep hT hF env hx hr b bd hO)
  | @keep_lift Γ _ Δ hF T hl O φ c hc ψ p q ihp ihq =>
      -- The premise's arrow and object; the law lifts the object; the subproof sees it kept.
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨i, o, ho⟩ := (OutLeg.sat_dia env O _).mp (ihp M hM env hfin hnp hop hup hΔ)
      obtain ⟨m, hm⟩ := M.keepLift hF hl (O.acc env i) o
      refine (sat_weaken env hc.rf m ψ).mp
        (ihq M hM (env.extend (.free c) m) (fun h => (hfin h).insert hc _) (hnp.insert _ _)
          (hop.extend hc.rf _) (Env.hup_extend hup _ _) ?_)
      intro χ hχ
      rcases List.mem_cons.mp hχ with h₁ | h₂
      · subst h₁
        exact sat_liftRead hF (VarType.liftable_of_R hl) env hc O φ i m hm ho
      · obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp h₂
        exact (sat_weaken env hc.rf m χ').mpr (hΔ χ' hχ')
  | @T_dia Γ _ hT hS A a t c hc Δ φ p ih =>
      -- Interpret the eigenvariable as some possible object realised here — `posRet_exists` says
      -- there is one, and that *is* the hypothesis the subproof gets.
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨q, hmem, hcont⟩ := M.posRet_exists hT hS (interp env t)
      refine (sat_weaken (T := .VTypeDia A) env hc.rf q φ).mp
        (ih M hM (env.extend (T := .VTypeDia A) (.free c) q) (fun h => (hfin h).insert hc _)
            (hnp.insert _ _)
          (hop.extend hc.rf _) (Env.hup_extend hup _ _) ?_)
      intro χ hχ
      rcases List.mem_cons.mp hχ with h₁ | h₂
      · -- The `Here` hypothesis: the witness is realised here, by `t`.
        subst h₁
        exact sat_realHyp_extend hM hT env hop (.free c) hc q t hmem hcont
      · -- An old hypothesis, merely weakened by the eigenvariable.
        obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp h₂
        exact (sat_weaken (T := .VTypeDia A) env hc.rf q χ').mpr (hΔ χ' hχ')
  | @T_nec Γ _ hT hS hO A a t c hc Δ φ p ih =>
      -- Interpret the eigenvariable as a necessary object whose value here is `t`'s:
      -- `necRet_exists` says there is one.
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨n, hn⟩ := M.necRet_exists hT hS hO (interp env t)
      refine (sat_weaken (T := .VTypeBox A) env hc.rf n φ).mp
        (ih M hM (env.extend (T := .VTypeBox A) (.free c) n) (fun h => (hfin h).insert hc _)
            (hnp.insert _ _)
          (hop.extend hc.rf _) (Env.hup_extend hup _ _) ?_)
      intro χ hχ
      rcases List.mem_cons.mp hχ with h₁ | h₂
      · subst h₁
        exact sat_necHyp_extend hT hO env (.free c) hc n t hn
      · obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp h₂
        exact (sat_weaken (T := .VTypeBox A) env hc.rf n χ').mpr (hΔ χ' hχ')
  | @here_elim Γ _ Δ hT hO x hx A a t a₁ bd ψ ph pb ihh ihb =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_here_elim hT env hnp (hfin (by up_on_off)) hM hop hx t bd ψ
          (ihh M hM env hfin hnp hop hup hΔ)
        (ihb M hM env hfin hnp hop hup hΔ)
  | @here_intro Γ _ Δ hT hO x hx A a t a₁ bd ψ ph pr ihh ihr =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_here_intro hT env hnp (hfin (by up_on_off)) hM hop hx t bd ψ
          (ihh M hM env hfin hnp hop hup hΔ)
        (ihr M hM env hfin hnp hop hup hΔ)
  | @here_beta Γ _ Δ hT hO x hx A a t a₁ bd B b s ph ihh =>
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨Y, h⟩ := id hx
      exact sat_here_beta hT env hnp (hfin (by up_on_off)) hM hx h t bd s
          (ihh M hM env hfin hnp hop hup hΔ)
  | @here_name Γ _ Δ hT hO x hx B β bd p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨Y, h⟩ := id hx
      exact sat_here_name hT env hx h bd (ih M hM env hfin hnp hop hup hΔ)
  | @here_subst Γ _ Δ hT hO A b s a a' t t' φ ph ph' pf ihh ihh' ihf =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_here_subst hT env hnp (hfin (by up_on_off)) hM hop s t t' φ
          (ihh M hM env hfin hnp hop hup hΔ)
        (ihh' M hM env hfin hnp hop hup hΔ)
        (ihf M hM env hfin hnp hop hup hΔ)
  | @here_eq Γ _ Δ hT hO A b s a t t' ph pe ihh ihe =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_here_eq hT env s t t' (ihh M hM env hfin hnp hop hup hΔ)
          (ihe M hM env hfin hnp hop hup hΔ)
  | @B_dia Γ Δ hB ψ p ih =>
      -- `◇□ψ`: along some arrow `w → v`, `ψ` holds after every arrow out of `v`; one leads back.
      intro M hM w env hfin hnp hop hup hΔ
      by_contra hn
      refine ih M hM env hfin hnp hop hup hΔ fun v _ hv => ?_
      obtain ⟨b⟩ := M.frame.symm hB v.2.down
      exact hn ((sat_closed _ env ψ).mp (hv ⟨w, ⟨b⟩⟩ (M.frame.someBack _)))
  | @back_counit Γ _ Δ hS O A a₀ bd a t ψ pb pd ihb ihd =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_back_counit env hnp hM hS O bd t ψ (ihb M hM env hfin hnp hop hup hΔ)
        (ihd M hM env hfin hnp hop hup hΔ)
  | @back_unit Γ _ Δ hS O A a₀ bd a t ψ pb pr ihb ihr =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_back_unit env hnp hM hS O bd t ψ (ihb M hM env hfin hnp hop hup hΔ)
        (ihr M hM env hfin hnp hop hup hΔ)
  | @back_ne Γ _ Δ hS O A a₀ bd a t pb ihb =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_back_ne env hS O bd t (ihb M hM env hfin hnp hop hup hΔ)
  | @back_beta Γ _ Δ hS O A a₀ bd a t B b s pb ihb =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_back_beta env hnp hM hS O bd t s (ihb M hM env hfin hnp hop hup hΔ)
  | @back_pair Γ _ Δ hS O A a₀ bd a t B b₀ bd' b t' pb pb' ihb ihb' =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_back_pair env hM hS O bd t bd' t' (ihb M hM env hfin hnp hop hup hΔ)
        (ihb' M hM env hfin hnp hop hup hΔ)
  | @back_eq Γ _ Δ hS L A b s a t t' pb pe ihb ihe =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_back_eq env hS L s t t' (ihb M hM env hfin hnp hop hup hΔ)
        (ihe M hM env hfin hnp hop hup hΔ)
  | @back_eqC Γ _ Δ hS L A b s s' a t pb pe ihb ihe =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_back_eqC env hS L s s' t (ihb M hM env hfin hnp hop hup hΔ)
        (ihe M hM env hfin hnp hop hup hΔ)
  | @back_here Γ _ Δ hS hT A a₀ bd a t φ pb pφ ihb ihφ =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_back_here env hnp (hfin (by up_on_off)) hM hS hT bd t φ
          (ihb M hM env hfin hnp hop hup hΔ)
        (ihφ M hM env hfin hnp hop hup hΔ)
  | @back_ret Γ _ hS hB O A hA a₀ bd a t c hc Δ pne p ihne ih =>
      -- Each arrow's return is a value of the carrier's returning possibility, which the
      -- subproof makes `t`.
      intro M hM w env hfin hnp hop hup hΔ
      refine sat_back_ret env hS hB O hA bd t c hc
          (ihne M hM env hfin hnp hop hup hΔ) fun o hr => ?_
      refine ih M hM (env.extend (T := A) (.free c) o) (fun h => (hfin h).insert hc _)
          (hnp.insert _ _)
        (hop.extend hc.rf _) (Env.hup_extend hup _ _) ?_
      intro χ hχ
      rcases List.mem_cons.mp hχ with h₁ | h₂
      · subst h₁
        exact hr
      · obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp h₂
        exact (sat_weaken (T := A) env hc.rf o χ').mpr (hΔ χ' hχ')
  | @B_strong Γ _ hS A a t c hc Δ φ pne p ihne ih =>
      -- Interpret the eigenvariable as a carrier that comes back as `t` — `backRet_exists` says
      -- there is one wherever there is a way out, and that *is* the hypothesis the subproof gets.
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨i, _⟩ := (OutLeg.sat_dia env .nec _).mp (ihne M hM env hfin hnp hop hup hΔ)
      obtain ⟨c₀, hc₀⟩ := M.backRet_exists hS ⟨i⟩ (interp env t)
      let q : M.frame.Dom (.VTypeBox (.VTypeBox A)) w := c₀
      refine (sat_weaken (T := .VTypeBox (.VTypeBox A)) env hc.rf q φ).mp
        (ih M hM (env.extend (T := .VTypeBox (.VTypeBox A)) (.free c) q) (fun h =>
            (hfin h).insert hc _)
          (hnp.insert _ _) (hop.extend hc.rf _) (Env.hup_extend hup _ _) ?_)
      intro χ hχ
      rcases List.mem_cons.mp hχ with h₁ | h₂
      · subst h₁
        exact (sat_back_eta_extend hS env (.free c) hc q t).mpr hc₀
      · obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp h₂
        exact (sat_weaken (T := .VTypeBox (.VTypeBox A)) env hc.rf q χ').mpr (hΔ χ' hχ')
  | @ret_new Γ _ hS hB O A Φ c hc Δ φ pd p ihd ih =>
      -- Some arrow of the leg reaches an object with `Φ`; weak B brings it home as some value,
      -- which interprets the eigenvariable.
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨i, e, hΦ⟩ := (OutLeg.sat_dia env O _).mp (ihd M hM env hfin hnp hop hup hΔ)
      obtain ⟨r⟩ := M.frame.symm hB (O.acc env i).2.down
      set o := M.necEval (e : M.frame.Nec A (O.acc env i).1) ⟨w, ⟨r⟩⟩
      refine (sat_weaken (T := A) env hc.rf o φ).mp
        (ih M hM (env.extend (T := A) (.free c) o) (fun h => (hfin h).insert hc _) (hnp.insert _ _)
          (hop.extend hc.rf _) (Env.hup_extend hup _ _) ?_)
      intro χ hχ
      rcases List.mem_cons.mp hχ with h₁ | h₂
      · subst h₁
        exact sat_ret_fresh env hS O Φ c hc o i e hΦ r (M.Ind_refl _)
      · obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp h₂
        exact (sat_weaken (T := A) env hc.rf o χ').mpr (hΔ χ' hχ')
  | @ret_extS Γ _ hS O S B a t Φ c hc Δ φ pr p ihr ih =>
      -- The companion's value along the same way home interprets the eigenvariable.
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨i, d, ⟨b, hΦ⟩, r, hr⟩ :=
        (OutLeg.sat_retS hS env O S t _).mp (ihr M hM env hfin hnp hop hup hΔ)
      refine (sat_weaken (T := B) env hc.rf
        (M.necEval (b : M.frame.Nec B (O.acc env i).1) ⟨w, ⟨r⟩⟩)
        φ).mp (ih M hM (env.extend (T := B) (.free c) _) (fun h => (hfin h).insert hc _)
            (hnp.insert _ _)
          (hop.extend hc.rf _) (Env.hup_extend hup _ _) ?_)
      intro χ hχ
      rcases List.mem_cons.mp hχ with h₁ | h₂
      · subst h₁
        exact sat_ret_extS env hnp hS O t Φ c hc i d b hΦ r hr
      · obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp h₂
        exact (sat_weaken (T := B) env hc.rf _ χ').mpr (hΔ χ' hχ')
  | @ret_compS Γ _ hS O S A cs h p h' a t Φ c hc Δ φ pr pf ihr ih =>
      -- The companion's reading along the same way home interprets the eigenvariable.
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨i, d, hΦ, r, hr⟩ :=
        (OutLeg.sat_retS hS env O _ t _).mp (ihr M hM env hfin hnp hop hup hΔ)
      obtain ⟨o, ho⟩ := sat_ret_compS env hnp hS O S p h' t Φ c hc i d hΦ r hr
      refine (sat_weaken env hc.rf o φ).mp
        (ih M hM (env.extend (.free c) o) (fun h => (hfin h).insert hc _) (hnp.insert _ _)
          (hop.extend hc.rf _) (Env.hup_extend hup _ _) ?_)
      intro χ hχ
      rcases List.mem_cons.mp hχ with h₁ | h₂
      · subst h₁
        exact ho
      · obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp h₂
        exact (sat_weaken env hc.rf _ χ').mpr (hΔ χ' hχ')
  | @ret_map Γ _ Δ hS O S T F a y Φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_map env hnp hM.toIndCongr hS O F y Φ (ih M hM env hfin hnp hop hup hΔ)
  | @ret_mapD Γ _ Δ hS O C X Z cs hcs b h a y Φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_mapD env hnp hM hS O h y Φ (ih M hM env hfin hnp hop hup hΔ)
  | @ret_realise Γ _ Δ hS hW O N X a y c₀ c Φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_realise env hS hW O N y c Φ (ih M hM env hfin hnp hop hup hΔ)
  | @ret_keep Γ _ Δ hS hT hF O N x hx A b₀ bd c₀ c a y Φ ph p ihh ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_keep env hS hT hF O N hx bd c y Φ (ihh M hM env hfin hnp hop hup hΔ)
        (ih M hM env hfin hnp hop hup hΔ)
  | @ret_counit Γ _ Δ hS O A a t ψ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (sat_holeRead hnp env t ψ).mpr
        (sat_ret_counit env hM hS O t ψ (ih M hM env hfin hnp hop hup hΔ))
  | @ret_counitC Γ _ Δ hS O A C a y c₀ bd c t ψ pr pb ihr ihb =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (sat_holeRead hnp env _ ψ).mpr (sat_ret_counitC env hM hS O y bd t ψ
        (ihr M hM env hfin hnp hop hup hΔ) (ihb M hM env hfin hnp hop hup hΔ))
  | @ret_unitC Γ _ Δ hS O C A co ho c y Ψ a₀ sb cs h θ p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_unitC env hM hS O co ho y Ψ sb cs h θ (ihp M hM env hfin hnp hop hup hΔ)
        ((sat_holeRead hnp env _ θ).mp (ihq M hM env hfin hnp hop hup hΔ))
  | @ret_unitWC Γ _ Δ hS x hx C A X co ho c y Ψ a₀ sb b₀ u cs h θ p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_unitWC env hM hS hx co ho y Ψ sb u cs h θ (ihp M hM env hfin hnp hop hup hΔ)
        ((sat_holeRead hnp env _ θ).mp (ihq M hM env hfin hnp hop hup hΔ))
  | @ret_unitDC Γ _ Δ hS O C X A co ho c y Ψ a₀ sb cs h θ p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_unitDC env hM hS O co ho y Ψ sb cs h θ (ihp M hM env hfin hnp hop hup hΔ)
        ((sat_holeRead hnp env _ θ).mp (ihq M hM env hfin hnp hop hup hΔ))
  | @ret_unitWDC Γ _ Δ hS x hx C Xe A X co ho c y Ψ a₀ sb b₀ u cs h θ p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_unitWDC env hM hS hx co ho y Ψ sb u cs h θ (ihp M hM env hfin hnp hop hup hΔ)
        ((sat_holeRead hnp env _ θ).mp (ihq M hM env hfin hnp hop hup hΔ))
  | @ret_counitD Γ _ Δ hS C X c y ψ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact (sat_holeRead hnp env y ψ).mpr (sat_ret_counitD env hM hS y ψ
        (ih M hM env hfin hnp hop hup hΔ))
  | @ret_monoS Γ _ Δ hS O S a t Φ Φ' p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_mono env hS O t Φ Φ' (ihp M hM env hfin hnp hop hup hΔ)
        (ihq M hM env hfin hnp hop hup hΔ)
  | @ret_diaS Γ _ Δ hS O S a t Φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_dia env hS O t Φ (ih M hM env hfin hnp hop hup hΔ)
  | @ret_eqS Γ _ Δ hS O S a t t' Φ p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_eqS env hS O t t' Φ (ihp M hM env hfin hnp hop hup hΔ)
        (ihq M hM env hfin hnp hop hup hΔ)
  | @ret_hereC Γ _ Δ hS hT A a₀ sb cs h Φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_hereC env hnp hS hT sb cs h Φ (ih M hM env hfin hnp hop hup hΔ)
  | @ret_hereWC Γ _ Δ hS hT A Y a₀ sb cs h b pt c u Φ ph p ihh ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_hereWC env hnp hS hT sb cs h pt u Φ (ihh M hM env hfin hnp hop hup hΔ)
        (ih M hM env hfin hnp hop hup hΔ)
  | @ret_hereXC Γ _ Δ hS hT x hx X A a₁ bd a' t₀ a₀ sb cs h χ ph p ihh ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_hereXC env hnp (hfin (by up_on_off)) hM hS hT x hx bd t₀ sb cs h χ
        (ihh M hM env hfin hnp hop hup hΔ) (ih M hM env hfin hnp hop hup hΔ)
  | @ret_hereXWC Γ _ Δ hS hT x hx X A Y a₁ bd a' t₀ a₀ sb cs h b pt c u χ ph php p ihh ihp ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_hereXWC env hnp (hfin (by up_on_off)) hM hS hT x hx bd t₀ sb cs h pt u χ
        (ihh M hM env hfin hnp hop hup hΔ) (ihp M hM env hfin hnp hop hup hΔ)
        (ih M hM env hfin hnp hop hup hΔ)
  | @back_hereX Γ _ Δ hS hT y hy A a₀ bd a t a' t₀ φ pb ph pφ ihb ihh ihφ =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_back_hereX env hnp (hfin (by up_on_off)) hM hS hT y hy bd t t₀ φ
          (ihb M hM env hfin hnp hop hup hΔ)
        (ihh M hM env hfin hnp hop hup hΔ) (ihφ M hM env hfin hnp hop hup hΔ)
  | @back_keep Γ _ Δ hS hT hF O A a b pne ihne =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_back_keep env hM hS hT hF O b (ihne M hM env hfin hnp hop hup hΔ)
  | @ret_bridge Γ _ Δ hS O A a₀ bd a t Φ pb pd ihb ihd =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_ret_bridge env hS O bd t Φ (ihb M hM env hfin hnp hop hup hΔ)
        (ihd M hM env hfin hnp hop hup hΔ)
  | @up_K Γ hU hh Δ φ p ih =>
      intro M hM w env _ _ _ hup hΔ
      obtain ⟨P, hP, hnp', hop', hup'⟩ := Env.upView_inv env hU hh hup
      have hΔ' : ∀ ψ ∈ Δ, M.sat P.2 ψ := fun ψ hψ => by
        have := hΔ _ (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
        rwa [sat_up, hP] at this
      rw [sat_up, hP]
      exact ih M hM P.2 (fun h => absurd hU (by rw [h]; decide)) hnp' hop' hup' hΔ'
  | @up_bot Γ Δ hU hh p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      have := ih M hM env hfin hnp hop hup hΔ
      rw [sat_up] at this
      revert this
      cases env.upView hU with
      | some P => exact id
      | none => exact False.elim
  | @up_home Γ _ Δ hU hT hF φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      have hφ := ih M hM env hfin hnp hop hup hΔ
      intro w' c
      exact (sat_up_home hU hT hF env hnp ⟨(hup hU).1, (hup hU).2.1⟩ w' φ).mpr hφ
  | @B_up Γ _ Δ hU hT hF hh χ hχ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      exact sat_B_up hU hT hF hh env hnp ⟨(hup hU).1, (hup hU).2.1⟩ χ hχ
        (ih M hM env hfin hnp hop hup hΔ)
  | @up_name Γ _ Δ hU u hu A a b ψ χ p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨o, ho⟩ := sat_up_name hU env hu.rf b ψ (ihp M hM env hfin hnp hop hup hΔ)
      exact (sat_weaken env hu.rf o χ).mp
        (ihq M hM (env.extend (.free u) o) (fun h => (hfin h).insert hu A) (hnp.insert _ A)
          (hop.extend hu.rf o) (Env.hup_extend hup _ _) (hyps_cons ho (fun χ' hχ' => by
          obtain ⟨χ'', hχ'', rfl⟩ := List.mem_map.mp hχ'
          exact (sat_weaken env hu.rf o χ'').mpr (hΔ χ'' hχ''))))
  | @up_nameB Γ _ Δ hU u hu A B Φ a b χ p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨o, ho⟩ := sat_up_nameB hU env hu.rf B Φ b (ihp M hM env hfin hnp hop hup hΔ)
      exact (sat_weaken env hu.rf o χ).mp
        (ihq M hM (env.extend (.free u) o) (fun h => (hfin h).insert hu A) (hnp.insert _ A)
          (hop.extend hu.rf o) (Env.hup_extend hup _ _) (hyps_cons ho (fun χ' hχ' => by
          obtain ⟨χ'', hχ'', rfl⟩ := List.mem_map.mp hχ'
          exact (sat_weaken env hu.rf o χ'').mpr (hΔ χ'' hχ''))))
  | @loop_b Γ _ Δ hU u hu B' C B Θ as s Q χ p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨o, ho⟩ := sat_loopB hU env hnp hup hu B' C B Θ s Q
        (ihp M hM env hfin hnp hop hup hΔ)
      exact (sat_weaken env hu.rf o χ).mp
        (ihq M hM (env.extend (.free u) o) (fun h => (hfin h).insert hu _) (hnp.insert _ _)
          (hop.extend hu.rf o) (Env.hup_extend hup _ _) (hyps_cons ho (fun χ' hχ' => by
          obtain ⟨χ'', hχ'', rfl⟩ := List.mem_map.mp hχ'
          exact (sat_weaken env hu.rf o χ'').mpr (hΔ χ'' hχ''))))
  | @up_nameW Γ _ Δ hU u hu X Y q hq hb a c ψ χ p r ihp ihr =>
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨P, hP⟩ := sat_up_nameW hU env hu q hq c ψ (ihp M hM env hfin hnp hop hup hΔ)
      exact (sat_weakenW env hu X P χ).mp
        (ihr M hM (env.addWit hu X P) (fun h => absurd hU (by rw [h]; decide))
          (fun v T hv => hnp v T (Ctx.addWit_ty_some hv))
          (Env.openedT_off _ fun h => by rw [ModalSys.noT_of_upOn hU] at h; cases h.1)
          (Env.hup_addWit env hu X P hup)
          (hyps_cons hP (fun χ' hχ' => by
          obtain ⟨χ'', hχ'', rfl⟩ := List.mem_map.mp hχ'
          exact (sat_weakenW env hu X P χ'').mpr (hΔ χ'' hχ''))))
  | @loop Γ _ Δ hU hT hF hh ψ ρs Θ φ p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      have hψ := ihp M hM env hfin hnp hop hup fun χ hχ => hΔ χ (List.mem_append_left _ hχ)
      obtain ⟨w', c, hψL, hRT⟩ := sat_loop hU hh env hnp ⟨(hup hU).1, (hup hU).2.1⟩ ψ hψ
      refine (sat_up_home hU hT hF env hnp ⟨(hup hU).1, (hup hU).2.1⟩ w' φ).mp
        (ihq M hM (env.boxPush w' c) (fun h => absurd hU (by rw [h]; decide))
          (Ctx.noProjLast_boxIn Γ) (env.openedT_boxPush w') (Env.hup_boxPush env hnp hop hup w')
          fun χ hχ => ?_)
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact hψL
      rcases List.mem_append.mp hχ with hχ | hχ
      · obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp hχ
        exact hRT ρ.1 ρ.2
      · exact hΔ _ (List.mem_append_right _ (List.mem_map.mpr ⟨χ, hχ, rfl⟩)) w' c
  | @loopP Γ _ Δ hU hT hF hh hlk hle Bs ps ψ ρs Θ φ p q ihp ihq =>
      intro M hM w env hfin hnp hop hup hΔ
      have hψ := ihp M hM env hfin hnp hop hup fun χ hχ => hΔ χ (List.mem_append_left _ hχ)
      obtain ⟨w', c, hψL, hRT⟩ := sat_loopP hU hh hlk hle env hnp (hup hU) ps ψ hψ
      refine (sat_up_home hU hT hF env hnp ⟨(hup hU).1, (hup hU).2.1⟩ w' φ).mp
        (ihq M hM (env.boxPush w' c) (fun h => absurd hU (by rw [h]; decide))
          (Ctx.noProjLast_boxIn Γ) (env.openedT_boxPush w') (Env.hup_boxPush env hnp hop hup w')
          fun χ hχ => ?_)
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact hψL
      rcases List.mem_append.mp hχ with hχ | hχ
      · obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp hχ
        exact hRT ρ.1 ρ.2
      · exact hΔ _ (List.mem_append_right _ (List.mem_map.mpr ⟨χ, hχ, rfl⟩)) w' c
  | @up_neg Γ Δ hU hh φ p ih =>
      intro M hM w env hfin hnp hop hup hΔ
      obtain ⟨P, hP, -⟩ := Env.upView_inv env hU hh hup
      have := ih M hM env hfin hnp hop hup hΔ
      change ¬ M.sat env (.up hU hh φ) at this
      rw [sat_up, hP] at this
      rw [sat_up, hP]
      exact this

/-- At a context with no home, `⇑`'s hypothesis on homes holds of every environment. -/
theorem homesOK_of_home_none {M : Model.{u, v} σ} {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (h : Γ.home = none) :
    ∀ hU : ModalSys.upOn = true,
      Γ.HomesNPL ∧ Model.StackOT (env.up hU) ∧ env.Linked hU := by
  intro hU
  refine ⟨?_, ?_, env.linked_of_home_none h hU⟩
  · unfold Ctx.HomesNPL
    rw [h]
    trivial
  · generalize env.up hU = s
    revert s
    rw [h]
    intro _
    trivial

set_option hygiene false in
/-- `⇑`'s hypothesis on homes, by default: `⇑` off by scope (`up_scope`), or no home at the
    context (a flat one, or one with the home `none` in hand).  Names later lemmas at the use
    site. -/
macro "homes_ok" : tactic => `(tactic| first
  | (intro hU; up_scope hU)
  | exact V12M.Model.homesOK_of_home_none _
      (by first | rfl | assumption | exact V12M.Ctx.Flat.home))

/-- ⭐**Soundness** (the form every caller uses).  `⇑`'s hypothesis on homes, last, holds by
    default where `⇑` is off by scope or the context has no home (`homes_ok`); in general it is
    `soundness_up`'s. -/
theorem soundness {Γ : Ctx} {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} (p : Proof σ Γ Δ φ) :
    ∀ (M : Model.{u, v} σ), M.IndInvariant → ∀ {w : M.frame.W} (env : M.Env Γ w),
      Γ.Tame → Γ.NoProjLast → env.OpenedT →
      (∀ ψ ∈ Δ, M.sat env ψ) →
      (_hup : ∀ hU : ModalSys.upOn = true,
        Γ.HomesNPL ∧ Model.StackOT (env.up hU) ∧ env.Linked hU := by homes_ok) →
      M.sat env φ :=
  fun M hM _ env ht hnp hop hΔ hup => soundness_up p M hM env (fun _ => ht) hnp hop hup hΔ

end Model

end V12M
