import QML.QML_v12m_SemUpNameW

/-!
# QML v12m — the loop rule, semantically (docs §12.76)

`Proof.loop`: the loop successor, the home entered back from here along the stack's own arrows
`(r, a)`, satisfies every `□`-hypothesis, the home's closed facts and every round-trip clause
`WFF.loopRT`; what it says of here (`⇑φ°`) holds here.

* `Env.eq_of_val`, ⭐`sat_mono_closed`: a formula over a small home-less context without witnesses
  reads the same at any two points of one world agreeing on its objects.
* ⭐`sat_loopRT`, ⭐`sat_loop`.
-/

namespace V12M

variable [ModalSys]

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-! ## Closed formulas -/

/-- Over a home-less context without witnesses, an environment is its objects. -/
theorem Env.eq_of_val {S : Ctx} (hS : S.home = none) (hw : ∀ y, S.wit y = none) {w : M.frame.W}
    {e₁ e₂ : M.Env S w} (hv : ∀ v T h, e₁ v T h = e₂ v T h) : e₁ = e₂ := by
  obtain ⟨v₁, w₁, o₁, u₁⟩ := e₁
  obtain ⟨v₂, w₂, o₂, u₂⟩ := e₂
  have e₁ : v₁ = v₂ := funext fun v => funext fun T => funext fun h => hv v T h
  subst e₁
  have e₂ : w₁ = w₂ := funext fun y => funext fun X => funext fun h => by
    rw [hw y] at h
    cases h
  subst e₂
  have key : ∀ (a b : M.frame.Stack S.home w), a = b := by
    rw [hS]
    intro _ _
    rfl
  have e₃ : u₁ = u₂ := funext fun hU => key _ _
  subst e₃
  rfl

/-- ⭐**A closed formula reads the same at two points of one world** agreeing on its objects: over
    a home-less context without witnesses it reads no stack and no witness. -/
theorem sat_mono_closed {S Γ₁ Γ₂ : Ctx} {d : ℕ} (hS : S.home = none) (hw : ∀ y, S.wit y = none)
    (h₁ : S.Le Γ₁) (h₂ : S.Le Γ₂) {w : M.frame.W} (e₁ : M.Env Γ₁ w) (e₂ : M.Env Γ₂ w)
    (hv : ∀ v T (h : S v = some T), e₁ v T (h₁ v T h) = e₂ v T (h₂ v T h)) (φ : WFF σ S d) :
    M.sat e₁ (WFF.mono h₁ φ) ↔ M.sat e₂ (WFF.mono h₂ φ) := by
  rw [sat_mono (Env.agree_restrict h₁ e₁) φ (fun _ _ _ _ => rfl) (fun _ => rfl),
    sat_mono (Env.agree_restrict h₂ e₂) φ (fun _ _ _ _ => rfl) (fun _ => rfl),
    Env.eq_of_val hS hw (e₁ := e₁.restrict h₁) (e₂ := e₂.restrict h₂) (fun v T h => hv v T h)]

/-! ## The loop successor -/

theorem sat_up_of_view {Γ : Ctx} {d : ℕ} {w : M.frame.W} (env : M.Env Γ w)
    (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true) (φ : WFF σ Γ.up d)
    {P : (w₀ : M.frame.W) × M.Env Γ.up w₀} (hP : env.upView hU = some P) :
    M.sat env (.up hU hh φ) ↔ M.sat P.2 φ := by
  rw [sat_up, hP]
  rfl

/-- `⇑`'s view of a push is the pushing environment, one level out. -/
theorem Env.upView_boxPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (hU : ModalSys.upOn = true) (w' : M.frame.Acc w) (c : M.frame.Back w') :
    (env.boxPush w' c).upView hU =
      some ⟨w, (env.boxPush w' c).upEnvOf (env.boxHome w' (c hU)) (env.up hU)⟩ := by
  change (env.boxPush w' c).upPair (Frame.Stack.push (env.boxHome w' (c hU)) (env.up hU)) = _
  rw [Env.upPair_push]
  rfl

/-- ⭐**The round-trip clause holds at the loop successor**, the push along the stack's arrow back
    `r` and back along any arrow in `a`: an object's round trip through here is what its values
    read at the pair `(a, r)` give. -/
theorem sat_loopRT_at {ty wit : VarSymb → Option VarType} {wd ac} {H : Ctx} {lk : Bool}
    [Ctx.NoSlots ⟨ty, wit, wd, ac, some H, lk⟩]
    (hU : ModalSys.upOn = true) (hh : (⟨ty, wit, wd, ac, some H, lk⟩ : Ctx).home.isSome = true)
    {w : M.frame.W} (env : M.Env ⟨ty, wit, wd, ac, some H, lk⟩ w) (hnpH : H.HomeNPL)
    (d : M.frame.HomeData H w) (s₀ : M.frame.Stack H.home d.w₀)
    (e : env.up hU = Frame.Stack.push d s₀) (a : M.frame.R d.w₀ w) (r : M.frame.R w d.w₀)
    (hback : ∀ {A : VarType} (n : M.frame.Dom (.VTypeBox A) w),
      d.back n = M.necEval n ⟨d.w₀, ⟨r⟩⟩)
    (hnpΓ : (⟨ty, wit, wd, ac, some H, lk⟩ : Ctx).NoProjLast) (hgen : StackGen (env.up hU))
    (A : VarType) (ρ : WFF σ (Ctx.empty.insert (.bnd 1) A) 2) :
    M.sat (env.boxPush ⟨d.w₀, ⟨r⟩⟩ fun _ => a) (WFF.loopRT hU hh A ρ) := by
  intro n hl
  have hT₀ : ∀ {Δ : Ctx} {v : M.frame.W} (en : M.Env Δ v), ModalSys.T = true →
      ModalSys.Opt = true → en.OpenedT := fun _ hT' _ =>
    absurd hT' (by rw [ModalSys.noT_of_upOn hU]; decide)
  have hnpC : (Ctx.loopBody ⟨ty, wit, wd, ac, some H, lk⟩ A).NoProjLast :=
    (Ctx.noProjLast_boxIn _).insert _ _
  set Ln := (env.boxPush ⟨d.w₀, ⟨r⟩⟩ fun _ => a).extend (.bnd 0) n with hLn
  set V := Ln.upEnvOf (env.boxHome ⟨d.w₀, ⟨r⟩⟩ a) (env.up hU) with hV
  have h₁ := hl ⟨w, ⟨a⟩⟩ (fun _ => r)
  rw [sat_up_of_view _ hU rfl _ (Env.upView_boxPush _ hU _ _),
    sat_instantiate _ (Ctx.noProjLast_upFrom hnpC) _ _ _ (hT₀ _)
      (fun _ => Env.stackGen_boxPush env ⟨d.w₀, ⟨r⟩⟩ (c := fun _ => a) hU hgen)
      (fun _ => Ctx.HomesNPL.upFrom (Ctx.homeNPL_iff.mpr ⟨hnpC, Ctx.HomesNPL.boxIn hnpΓ hnpH⟩))]
      at h₁
  rw [sat_up_of_view Ln hU rfl _ (P := ⟨w, V⟩) (by
      change Env.upPair _ (Frame.Stack.push (env.boxHome ⟨d.w₀, ⟨r⟩⟩ a) (env.up hU)) = _
      exact Env.upPair_push _ _ _)]
  rw [sat_up_of_view V hU hh _ (P := ⟨d.w₀, V.upEnvOf d s₀⟩) (by
      change Env.upPair _ (env.up hU) = _
      rw [e]
      exact Env.upPair_push _ _ _)]
  dsimp only
  refine (sat_instantiate _ (Ctx.noProjLast_upFrom (Ctx.homeNPL_iff.mp hnpH).1) _ _ _
    (hT₀ _) (fun _ => ((stackGen_push d s₀).mp (e ▸ hgen)).2)
    (fun _ => Ctx.HomesNPL.upFrom hnpH)).mpr ?_
  refine (sat_mono_closed rfl (fun y => (Ctx.insert_wit _ _ _ y).trans (ite_self none)) _ _ _ _
    ?_ ρ).mp h₁
  intro v T hv
  have hvr : v = .root (.bnd 1) := by
    by_contra hne
    have := Ctx.insert_ne_some hv hne
    cases this
  subst hvr
  have hTA : T = A := by simpa [Ctx.insert] using hv.symm
  subst hTA
  erw [Env.extend_root, Env.extend_root]
  dsimp only
  rw [interp_eta, interp_eta, Env.ref_nonproj' _ (by decide), Env.ref_nonproj' _ (by decide)]
  rw [Env.upEnvOf_val, Env.upEnvOf_val, Env.upVal_back, Env.upVal_back, hback,
    Env.ref_nonproj' _ (by decide), Env.ref_nonproj' _ (by decide), Env.upEnvOf_val,
    Env.upVal_back]
  rfl

/-- ⭐**The loop successor** (docs §12.76): at a context with a genuine home, the home entered back
    from here along the stack's arrow back `r` (and back along its arrow in `a`) satisfies the
    home's closed facts and every round-trip clause. -/
theorem sat_loop {Γ : Ctx} [Γ.NoSlots] (hU : ModalSys.upOn = true)
    (hh : Γ.home.isSome = true) {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (hup : Γ.HomesNPL ∧ StackOT (env.up hU)) (ψ : WFF σ Ctx.empty 0)
    (hψ : M.sat env (.up hU hh (ψ.mono (Ctx.empty_le _)))) :
    ∃ (w' : M.frame.Acc w) (c : M.frame.Back w'),
      M.sat (env.boxPush w' c) (ψ.mono (Ctx.empty_le _)) ∧
      ∀ A ρ, M.sat (env.boxPush w' c) (WFF.loopRT hU hh A ρ) := by
  rcases Γ with ⟨ty, wit, wd, ac, _ | H, lk⟩
  · cases hh
  have hnpH : H.HomeNPL := hup.1
  obtain ⟨d, s₀, e, ⟨-, hgen⟩, -⟩ := stackOT_top (env.up hU) hup.2
  obtain ⟨a, r, hback, -⟩ := hgen (ModalSys.B_of_upOn hU)
  have hP : env.upView hU = some ⟨d.w₀, env.upEnvOf d s₀⟩ := by
    change env.upPair (env.up hU) = _
    rw [e, Env.upPair_push]
  refine ⟨⟨d.w₀, ⟨r⟩⟩, fun _ => a, ?_, ?_⟩
  · rw [sat_up_of_view env hU hh _ hP] at hψ
    exact (sat_mono_closed rfl (fun _ => rfl) (Ctx.empty_le _) (Ctx.empty_le _)
      (env.upEnvOf d s₀) (env.boxPush ⟨d.w₀, ⟨r⟩⟩ fun _ => a) (fun _ _ h => nomatch h) ψ).mp hψ
  · exact sat_loopRT_at hU hh env hnpH d s₀ e a r hback hnp (stackGen_of_stackOT _ hup.2)

/-! ## The loop with home parameters (docs §12.77) -/

/-- A copy equation `⇑(o.back ≡ t°)` at a context with home `H` whose stack is the push `(D, s)`:
    `o`'s value read back home is `t` there. -/
theorem sat_copyEq {C H K : Ctx} {d : ℕ} (hO : ModalSys.Opt = true) (hU : ModalSys.upOn = true)
    (hC : C.home = some H) (hh : C.home.isSome = true) {w : M.frame.W} (e : M.Env C w)
    (hnpH : H.NoProjLast) (D : M.frame.HomeData H w) (s : M.frame.Stack H.home D.w₀)
    (hs : HEq (e.up hU) (Frame.Stack.push D s)) {B : VarType} {r : Root}
    (hr : C.ref (.root r) = some (.VTypeBox B)) {b : Ann B} (t : Term σ K B b)
    (hle : K.Le C.homeD) (hle' : K.Le H) :
    M.sat e (.up hU hh (eqH hO B (Term.eta (.step (.root r) (.up .back 0)) B
        (Subst.up_ref_back hU hr))
      (Term.subst VarSymb.upShift (Subst.shiftS C.up)
        (Subst.ok_shiftS (Subst.ShiftFits.upFrom C C.homeD))
        (Subst.coh_shiftS (Subst.ShiftFits.upFrom C C.homeD)) (Term.mono hle t)) : WFF σ _ d)) ↔
      D.back (e.ref (.root r) hr) = interp (D.toEnv s) (Term.mono hle' t) := by
  rcases C with ⟨ty, wit, wd, ac, _ | H', lk⟩
  · cases hC
  obtain rfl : H' = H := Option.some.inj hC
  have e' := eq_of_heq hs
  rw [sat_up_of_view e hU hh _ (P := ⟨D.w₀, e.upEnvOf D s⟩) (by
      change Env.upPair _ (e.up hU) = _
      rw [e']
      exact Env.upPair_push _ _ _)]
  dsimp only
  rw [sat_eqH hO, interp_eta, Env.ref_nonproj' _ (by decide), Env.upEnvOf_val, Env.upVal_back]
  exact iff_of_eq (congrArg (D.back (e.ref (.root r) hr) = ·)
    (interp_shiftS (Subst.ShiftFits.upFrom _ _) hnpH (Env.upEnvOf_shiftAgree e D s) _))

/-- A home equation `y ≡ t`: the slot's object is the term's value. -/
theorem sat_homeEq {Y : Ctx} {d : ℕ} {w : M.frame.W} (e : M.Env Y w) (hO : ModalSys.Opt = true)
    {B : VarType} {r : Root} (hr : Y.ref (.root r) = some (.VTypeBox B)) {b : Ann (.VTypeBox B)}
    (t : Term σ Y (.VTypeBox B) b) :
    M.sat e (eqH hO (.VTypeBox B) (Term.eta (.root r) _ hr) t : WFF σ Y d) ↔
      e.ref (.root r) hr = interp e t := by
  rw [sat_eqH hO, interp_eta]

/-- ⭐**The home side transfers to the loop side**, slot by slot: what satisfies the home's
    existential satisfies the loop's with the same objects in the slots, given that each home
    term's copy reads back as the term's forward value (`hpar`). -/
theorem sat_loopEx_transfer {G X Y H : Ctx} (hO : ModalSys.Opt = true) (hU : ModalSys.upOn = true)
    (hS : Subst.ShiftFits G X) (hX : X.SlotsFrom 0) (hY : Y.SlotsFrom 0) (hYh : Y.home = some H)
    (hle : G.boxIn.Le H) (hnpH : H.NoProjLast) {w₀ : M.frame.W} (Eh : M.Env X w₀)
    (EL : M.Env Y w₀) (D : M.frame.HomeData H w₀) (sD : M.frame.Stack H.home D.w₀)
    (hEL : HEq (EL.up hU) (Frame.Stack.push D sD))
    (hpar : ∀ {B : VarType} {b : Ann B} (t : Term σ G.boxIn B b)
      (o : M.frame.Dom (.VTypeBox B) w₀),
      o = interp Eh (Term.subst VarSymb.upShift (Subst.shiftS X) (Subst.ok_shiftS hS)
        (Subst.coh_shiftS hS) (Term.boxtm t)) →
      D.back o = interp (D.toEnv sD) (Term.mono hle t)) :
    ∀ {Bs : List VarType} (ps : TermList σ G.boxIn Bs)
      (φh : WFF σ (X.insertSlots 0 Bs) (0 + Bs.length))
      (φL : WFF σ (Y.insertSlots 0 Bs) (0 + Bs.length)),
      (∀ (eh : M.Env (X.insertSlots 0 Bs) w₀)
        (eL : M.Env (Y.insertSlots 0 Bs) w₀),
        Env.Agree (Ctx.le_insertSlots hX _) Eh eh → HEq (eL.up hU) (EL.up hU) →
        (∀ v T (h : (Ctx.empty.insertSlots 0 Bs) v = some T),
          eh v T (((Ctx.empty_le X).insertSlots 0 _) v T h) =
            eL v T (((Ctx.empty_le Y).insertSlots 0 _) v T h)) →
        M.sat eh φh → M.sat eL φL) →
      M.sat Eh (WFF.loopHomeEx hO hS hX ps φh) →
      M.sat EL (WFF.loopCopyEx hU hO hY hYh hle ps φL)
  | _, .nil, _, _, hφ, h => hφ Eh EL (fun _ _ _ => rfl) HEq.rfl (fun _ _ h => nomatch h) h
  | _, .cons (B := B) (Bs := Bs) (b := b) t ps, φh, φL, hφ, h => by
      refine sat_loopEx_transfer hO hU hS hX hY hYh hle hnpH Eh EL D sD hEL hpar ps _ _ ?_ h
      intro eh eL hag hup hsl ⟨o, h₁, h₂⟩
      have agE : Env.Agree ((Ctx.le_insertSlots hX _).trans
          (Ctx.le_insert (hX.insertSlots Bs).rf (.VTypeBox B))) Eh
          (eh.extend _ o) := fun v T hv =>
        (hag v T hv).trans (Env.agree_extend eh (hX.insertSlots _).rf o v T _)
      refine ⟨o, ⟨?_, hφ (eh.extend _ o) (eL.extend _ o) agE hup ?_ h₂⟩⟩
      · have ho := (sat_homeEq _ hO _ _).mp h₁
        rw [show (eh.extend _ o).ref (.root (.bnd _)) _ = o from Env.extend_root _ _ _ _,
          interp_mono agE] at ho
        refine (sat_copyEq (C := (Y.insertSlots 0 Bs).insert
            (.bnd (0 + Bs.length)) (.VTypeBox B)) hO hU
          ((Ctx.insertSlots_home Y 0 _).trans hYh) _ (eL.extend _ o)
          hnpH D sD (hup.trans hEL) (Ctx.ref_insert_root _ _ _) t _ hle).mpr ?_
        rw [show (eL.extend _ o).ref (.root (.bnd _)) _ = o from Env.extend_root _ _ _ _]
        exact hpar t o ho
      · intro v T hv
        by_cases hvr : v = .root (.bnd (0 + Bs.length))
        · subst hvr
          have hTB : T = .VTypeBox B := by
            change (if VarSymb.root _ = .root _ then _ else _) = some T at hv
            rw [if_pos rfl] at hv
            exact (Option.some.inj hv).symm
          subst hTB
          rw [Env.extend_root, Env.extend_root]
        · have hv' := Ctx.insert_ne_some hv hvr
          rw [Env.extend_ne eh _ o _ hvr (((Ctx.empty_le X).insertSlots 0 _) v T hv'),
            Env.extend_ne eL _ o _ hvr (((Ctx.empty_le Y).insertSlots 0 _) v T hv')]
          exact hsl v T hv'

/-- ⭐**The loop successor, with home parameters** (docs §12.77): at a linked view, the loop push
    along the stack's arrow back `r` and the linked arrow in `a` satisfies the copies' existential
    and every round-trip clause. -/
theorem sat_loopP {Γ : Ctx} [Γ.NoSlots] (hU : ModalSys.upOn = true)
    (hh : Γ.home.isSome = true) (hlk : Γ.linked = true) (hle : Γ.homeD.boxIn.Le Γ)
    {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (hup : Γ.HomesNPL ∧ StackOT (env.up hU) ∧ env.Linked hU)
    {Bs : List VarType} (ps : TermList σ Γ.homeD.boxIn Bs)
    (ψ : WFF σ (Ctx.empty.insertSlots 0 Bs) (0 + Bs.length))
    (hψ : M.sat env (.up hU hh (WFF.loopHomeEx (ModalSys.Opt_of_upOn hU)
      (Subst.ShiftFits.upFrom Γ Γ.homeD) (Ctx.slotsFrom_up' hU) ps
      (ψ.mono ((Ctx.empty_le _).insertSlots 0 _))))) :
    ∃ (w' : M.frame.Acc w) (c : M.frame.Back w'),
      M.sat (env.boxPush w' c) (WFF.loopCopyEx hU (ModalSys.Opt_of_upOn hU)
        Ctx.NoSlots.slots.boxIn rfl hle ps (ψ.mono ((Ctx.empty_le _).insertSlots 0 _))) ∧
      ∀ A ρ, M.sat (env.boxPush w' c) (WFF.loopRT hU hh A ρ) := by
  rcases Γ with ⟨ty, wit, wd, ac, _ | H, lk⟩
  · cases hh
  have hnpH : H.HomeNPL := hup.1
  obtain ⟨d, s₀, e, ⟨-, hgen⟩, -⟩ := stackOT_top (env.up hU) hup.2.1
  obtain ⟨-, r, hback, -⟩ := hgen (ModalSys.B_of_upOn hU)
  obtain ⟨a, ha⟩ := hup.2.2 hlk H rfl d s₀ (heq_of_eq e)
  have hP : env.upView hU = some ⟨d.w₀, env.upEnvOf d s₀⟩ := by
    change env.upPair (env.up hU) = _
    rw [e, Env.upPair_push]
  refine ⟨⟨d.w₀, ⟨r⟩⟩, fun _ => a, ?_, fun A ρ =>
    sat_loopRT_at hU hh env hnpH d s₀ e a r hback hnp (stackGen_of_stackOT _ hup.2.1) A ρ⟩
  rw [sat_up_of_view env hU hh _ hP] at hψ
  refine sat_loopEx_transfer (ModalSys.Opt_of_upOn hU) hU _ _ _ rfl hle hnp
    (env.upEnvOf d s₀) _ _ _ HEq.rfl ?_ ps _ _ ?_ hψ
  · -- each home term's copy reads back as its value here: linkage along `a`
    intro B b t o ho
    have hag : Env.Agree hle (Env.boxPush (M := M) (d.toEnv s₀) ⟨w, ⟨a⟩⟩)
        ((env.boxHome ⟨d.w₀, ⟨r⟩⟩ a).toEnv (env.up hU)) := by
      intro v T hv
      rcases v with _ | ⟨u, st⟩
      · cases hv
      cases st with
      | box => exact (ha u T (Ctx.boxIn_box hv).2 (hle _ _ hv)).symm
      | keep => exact absurd (Ctx.boxIn_keep hv).1 (by rw [ModalSys.noFour_of_upOn hU]; decide)
      | _ => cases hv
    change M.necEval o ⟨w, ⟨a⟩⟩ = _
    rw [ho, interp_shiftS (Subst.ShiftFits.upFrom _ _) (Ctx.homeNPL_iff.mp hnpH).1
      (Env.upEnvOf_shiftAgree env d s₀), box_beta (M := M) (d.toEnv s₀) t ⟨w, ⟨a⟩⟩,
      interp_mono hag]
  · -- the home fact: closed over the slots, and the slots agree
    intro eh eL _ _ hsl h
    exact (sat_mono_closed ((Ctx.insertSlots_home _ 0 _).trans rfl)
      (fun y => by rw [Ctx.insertSlots_wit (Ctx.NoSlots.slots (Γ := Ctx.empty))]; rfl) _ _ eh eL
      hsl ψ).mp h

end Model

end V12M
