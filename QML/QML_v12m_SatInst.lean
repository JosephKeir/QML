import QML.QML_v12m_SatSubst

/-!
# QML v12m — semantics of the substitutions the proof rules use

* `sat_substRoot` / `sat_instantiate`: substituting a term for a root is extending the environment
  by the term's value.
* `sat_renameRoot`: renaming a root to an address of a larger context is extending the restricted
  environment by that address's value.
* `sat_bindFree`: binding a free variable to a slot swaps which root carries the object.
* `sat_weaken`, `sat_weaken_restrict`: weakening changes nothing.
-/

namespace V12M

variable [ModalSys]

theorem Ctx.NoProjLast.of_insert {Γ : Ctx} {r : Root} {T : VarType}
    (h : (Γ.insert r T).NoProjLast) (hr : Γ.RootFresh r) : Γ.NoProjLast :=
  fun v U hv => h v U (Ctx.le_insert hr T v U hv)

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-- A level substituted by a renaming of every address and witness to itself is the level. -/
theorem substData_ren {G : Ctx} {w : M.frame.W} (θ : Subst σ G) (hty : ∀ v, θ.ty v = .ren v)
    (hwit : ∀ y, θ.wit y = .ren y) (hθ : Subst.Ok G θ) (hnp : G.NoProjLast)
    (d : M.frame.HomeData G w) (s : M.frame.Stack G.home d.w₀) : substData θ hθ hnp d s = d := by
  obtain ⟨w₀, val, wit, op, b, p⟩ := d
  unfold substData
  refine Frame.HomeData.mk_congr (funext fun v => funext fun T => funext fun hv => ?_)
    (funext fun y => funext fun X => funext fun hy => ?_)
  · unfold substVal
    have hr : G.ref v = some T := (Ctx.ref_nonproj G (hnp v T hv)).trans hv
    rw [entryVal_congr _ (hty v) _ hr]
    exact Env.ref_of_nonproj _ (hnp v T hv) hr hv
  · unfold substWitF
    split
    · rename_i hv
      have hr : G.ref (.step y .dia) = some X := (Ctx.ref_nonproj G rfl).trans hv
      rw [entryVal_congr _ (hty _) _ hr]
      change Part.some (Env.ref (M := M) (Frame.HomeData.toEnv ⟨w₀, val, wit, op, b, p⟩ s) _ hr) = _
      rw [Env.ref_of_nonproj _ rfl hr hv]
      obtain ⟨hd, he⟩ := op y X hy hv
      change Part.some (val _ X hv) = wit y X hy
      rw [he]
      exact Part.some_get hd
    · rw [substWit_of _ (show (θ.wit y).OkW X by rw [hwit]; exact hy),
        witVal_congr _ (hwit y) _ hy]
      rfl

theorem SubstStack.id_some {σ : Signature} (G : Ctx) :
    SubstStack.id σ (some G) =
      SubstStack.push (some (SubstLevel.id σ G)) (SubstStack.id σ G.home) := by
  rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

/-- ⭐**The identity's homes leave a stack as it is**, where the homes declare no projection
    last. -/
theorem substStackC_id : (G : Ctx) → G.HomeNPL → {w : M.frame.W} →
    (s : M.frame.Stack (some G) w) → substStackC G (SubstStack.id σ (some G)) s = s
  | ⟨ty, wit, wd, ac, none, lk⟩, h, _, s => by
      have key := Frame.Stack.eq_of_view s
      rcases hv : s.view with _ | ⟨d, r⟩
      · rw [hv] at key
        change s = Frame.Stack.absent at key
        rw [key]
        exact substStackC_absentR _ _
      · rw [hv] at key
        change s = Frame.Stack.push d r at key
        rw [key, SubstStack.id_some,
          substStackC_push _ _ _ d r ⟨⟨Subst.ok_idRen.ty, Subst.ok_idRen.wit⟩, h⟩]
        exact Frame.Stack.push_congr
          (substData_ren _ (fun _ => rfl) (fun _ => rfl) _ _ d r) HEq.rfl
  | ⟨ty, wit, wd, ac, some G₀, lk⟩, h, _, s => by
      have key := Frame.Stack.eq_of_view s
      rcases hv : s.view with _ | ⟨d, r⟩
      · rw [hv] at key
        change s = Frame.Stack.absent at key
        rw [key]
        exact substStackC_absentR _ _
      · rw [hv] at key
        change s = Frame.Stack.push d r at key
        rw [key, SubstStack.id_some,
          substStackC_push _ _ _ d r ⟨⟨Subst.ok_idRen.ty, Subst.ok_idRen.wit⟩, h.1⟩]
        exact Frame.Stack.push_congr
          (substData_ren _ (fun _ => rfl) (fun _ => rfl) _ _ d r)
          (heq_of_eq (substStackC_id G₀ h.2 r))
termination_by structural G => G

theorem substStack_id : (o : Option Ctx) →
    (match o with | none => True | some G => G.HomeNPL) → {w : M.frame.W} →
    (s : M.frame.Stack o w) → substStack o (SubstStack.id σ o) s = s
  | none, _, _, _ => rfl
  | some G, h, _, s => substStackC_id G h s

/-- A level renamed to itself, read at a smaller source, is the level restricted. -/
theorem substData_ren_le {G H' : Ctx} {w : M.frame.W} (θ : Subst σ H')
    (hty : ∀ v, θ.ty v = .ren v) (hwit : ∀ y, θ.wit y = .ren y) (hθ : Subst.Ok G θ)
    (hnp : G.NoProjLast) (hT : ∀ v T, G v = some T → H' v = some T)
    (hW : ∀ y X, G.wit y = some X → H'.wit y = some X)
    (d : M.frame.HomeData H' w) (s : M.frame.Stack H'.home d.w₀) :
    substData θ hθ hnp d s = d.restrict hT hW := by
  obtain ⟨w₀, val, wit, op, b, p⟩ := d
  unfold substData
  refine Frame.HomeData.mk_congr (funext fun v => funext fun T => funext fun hv => ?_)
    (funext fun y => funext fun X => funext fun hy => ?_)
  · unfold substVal
    have hr : H'.ref v = some T := (Ctx.ref_nonproj H' (hnp v T hv)).trans (hT v T hv)
    rw [entryVal_congr _ (hty v) _ hr]
    exact Env.ref_of_nonproj _ (hnp v T hv) hr (hT v T hv)
  · unfold substWitF
    split
    · rename_i hv
      have hr : H'.ref (.step y .dia) = some X := (Ctx.ref_nonproj H' rfl).trans (hT _ _ hv)
      rw [entryVal_congr _ (hty _) _ hr]
      change Part.some (Env.ref (M := M) (Frame.HomeData.toEnv ⟨w₀, val, wit, op, b, p⟩ s) _ hr) =
        _
      rw [Env.ref_of_nonproj _ rfl hr (hT _ _ hv)]
      obtain ⟨hd, he⟩ := op y X (hW y X hy) (hT _ _ hv)
      change Part.some (val _ X (hT _ _ hv)) = wit y X (hW y X hy)
      rw [he]
      exact Part.some_get hd
    · rw [substWit_of _ (show (θ.wit y).OkW X by rw [hwit]; exact hW y X hy),
        witVal_congr _ (hwit y) _ (hW y X hy)]
      rfl

/-- ⭐**The identity's homes over a smaller source restrict the stack**, where the source's homes
    declare no projection last. -/
theorem substStackC_idIncl : (G G' : Ctx) → (h : Ctx.HomeIncl G (some G')) → G.HomeNPL →
    {w : M.frame.W} → (s : M.frame.Stack (some G') w) →
    substStackC G (SubstStack.id σ (some G')) s =
      Frame.Stack.restrict (o := some G) (o' := some G') h s
  | ⟨ty, wit, wd, ac, none, lk⟩, G', h, hG, _, s => by
      have key := Frame.Stack.eq_of_view s
      rcases hv : s.view with _ | ⟨d, r⟩
      · rw [hv] at key
        change s = Frame.Stack.absent at key
        rw [key, Frame.Stack.restrict_absent]
        exact substStackC_absentR _ _
      · rw [hv] at key
        change s = Frame.Stack.push d r at key
        rw [key, SubstStack.id_some, Frame.Stack.restrict_push,
          substStackC_push _ (SubstLevel.id σ _) (SubstStack.id σ _) d r
            ⟨⟨fun v T hlp hv => Subst.ok_idRen.ty v T hlp (h.1 v T hv),
            fun hO y X hy => Subst.ok_idRen.wit hO y X (h.2.1 y X hy)⟩, hG⟩]
        exact Frame.Stack.push_congr
          (substData_ren_le _ (fun _ => rfl) (fun _ => rfl) _ _ h.1 h.2.1 d r) HEq.rfl
  | ⟨ty, wit, wd, ac, some G₀, lk⟩, ⟨_, _, _, _, none, _⟩, h, _, _, _ =>
      (Ctx.HomeIncl.none_false _ h.2.2.2).elim
  | ⟨ty, wit, wd, ac, some G₀, lk⟩, ⟨ty', wit', wd', ac', some G'₀, lk'⟩, h, hG, _, s => by
      have key := Frame.Stack.eq_of_view s
      rcases hv : s.view with _ | ⟨d, r⟩
      · rw [hv] at key
        change s = Frame.Stack.absent at key
        rw [key, Frame.Stack.restrict_absent]
        exact substStackC_absentR _ _
      · rw [hv] at key
        change s = Frame.Stack.push d r at key
        rw [key, SubstStack.id_some, Frame.Stack.restrict_push,
          substStackC_push _ (SubstLevel.id σ _) (SubstStack.id σ _) d r
            ⟨⟨fun v T hlp hv => Subst.ok_idRen.ty v T hlp (h.1 v T hv),
            fun hO y X hy => Subst.ok_idRen.wit hO y X (h.2.1 y X hy)⟩, hG.1⟩]
        exact Frame.Stack.push_congr
          (substData_ren_le _ (fun _ => rfl) (fun _ => rfl) _ _ h.1 h.2.1 d r)
          (heq_of_eq (substStackC_idIncl G₀ G'₀ h.2.2.2 hG.2 r))
termination_by structural G => G

theorem substStack_idIncl : (o o' : Option Ctx) →
    (match o with | none => True | some G => G.HomeNPL) →
    (h : match o with | none => True | some H => Ctx.HomeIncl H o') → {w : M.frame.W} →
    (s : M.frame.Stack o' w) → substStack o (SubstStack.id σ o') s = Frame.Stack.restrict h s
  | none, _, _, _, _, _ => rfl
  | some _, none, _, h, _, _ => (Ctx.HomeIncl.none_false _ h).elim
  | some G, some G', hG, h, _, s => substStackC_idIncl G G' h hG s


/-- An environment restricted to a smaller context. -/
def Env.restrict {Γ Γ' : Ctx} (h : Γ.Le Γ') {w : M.frame.W} (env : M.Env Γ' w) : M.Env Γ w where
  val v T hv := env v T (h v T hv)
  wit y X hy := env.wit y X (h.wit y X hy)
  opened z Z hz hv := env.opened z Z (h.wit z Z hz) (h _ _ hv)
  up hU := Frame.Stack.restrict (h.home hU).incl (env.up hU)

theorem Env.agree_restrict {Γ Γ' : Ctx} (h : Γ.Le Γ') {w : M.frame.W} (env : M.Env Γ' w) :
    Env.Agree h (env.restrict h) env :=
  fun _ _ _ => rfl

theorem Env.restrict_extend {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) {r : Root}
    (h : Γ.RootFresh r) {T : VarType} (o : M.frame.Dom T w) :
    (env.extend r o).restrict (Ctx.le_insert h T) = env := by
  refine Env.ext' (fun v U hv => ?_) (fun _ _ _ => rfl)
    (fun hU => Frame.Stack.restrict_self Γ.home _ (env.up hU))
  exact Env.extend_ne env r o (Ctx.le_insert h T v U hv)
    (fun he => by subst he; rw [h.root] at hv; cases hv) hv

theorem Env.upAgree_restrict {Γ Γ' : Ctx} (h : Γ.Le Γ') {w : M.frame.W} (env : M.Env Γ' w) :
    Env.UpAgree h (env.restrict h) env :=
  fun _ => rfl

theorem Env.upAgree_extend {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) {r : Root}
    (h : Γ.RootFresh r) {T : VarType} (o : M.frame.Dom T w) :
    Env.UpAgree (Ctx.le_insert h T) env (env.extend r o) :=
  fun hU => (Frame.Stack.restrict_self Γ.home _ (env.up hU)).symm

/-! ## Substituting a term for a root -/

/-- The objects of `substEnv_single_tm`, without the stack. -/
theorem substEnv_single_tm_val {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (r : Root) {T : VarType} {a : Ann T} (s : Term σ Γ T a) :
    ∀ v U (hv : (Γ.insert r T) v = some U),
      substEnv (Subst.single r (.tm s)) (Subst.ok_single (Ctx.Le.refl Γ) rfl) (hnp.insert r T)
        env v U hv = env.extend r (interp env s) v U hv := by
  intro v U hv
  by_cases hvr : v = .root r
  · subst hvr
    have hTU : T = U := by simpa [Ctx.insert] using hv
    subst hTU
    exact (entryVal_congr env
      (Subst.single_self r (.tm s)) _ rfl).trans
      (Env.extend_root env r _ hv).symm
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    exact (entryVal_congr env (show Subst.single r (.tm s) v = .ren v from
      if_neg (t := SubE.tm s) hvr) _
      ((Ctx.ref_nonproj Γ (hnp v U hv')).trans hv')).trans
      ((Env.ref_of_nonproj env (hnp v U hv') _ hv').trans (Env.extend_ne env r _ hv hvr hv').symm)

theorem substEnv_single_tm {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (r : Root) {T : VarType} {a : Ann T} (s : Term σ Γ T a)
    (hnpH : ModalSys.upOn = true → Γ.HomesNPL := by up_triv) :
    substEnv (Subst.single r (.tm s)) (Subst.ok_single (Ctx.Le.refl Γ) rfl) (hnp.insert r T) env =
      env.extend r (interp env s) := by
  refine Env.ext_val (substEnv_single_tm_val env hnp r s) (fun y X hy hn => ?_)
    (fun hU => substStack_id Γ.home (hnpH hU) (env.up hU))
  rw [substEnv_wit_substWit _ _ _ _ hy hn]
  exact substWit_of env (show (WitE.ren y : WitE σ Γ).OkW X from Ctx.insert_wit_some hy)

/-- ⭐Substituting a term for a root. -/
theorem sat_substRoot {Γ : Ctx} {d d' : ℕ} {w : M.frame.W} (env : M.Env Γ w)
    (hnp : Γ.NoProjLast) (r : Root) {T : VarType} (hr : Γ.RootFresh r) (hs : Γ.SlotsFrom d)
    (hs' : (Γ.insert r T).SlotsFrom d') {a : Ann T} (s : Term σ Γ T a)
    (φ : WFF σ (Γ.insert r T) d') (hop : ModalSys.T = true → ModalSys.Opt = true → env.OpenedT :=
        by witT_off)
    (hg : ∀ hU : ModalSys.upOn = true, StackGen (env.up hU) := by up_triv)
    (hnpH : ModalSys.upOn = true → Γ.HomesNPL := by up_triv) :
    M.sat env (WFF.substRoot r hr hs hs' s φ) ↔ M.sat (env.extend r (interp env s)) φ :=
  (sat_substG (Subst.single r (.tm s)) (Subst.ok_single (Ctx.Le.refl Γ) rfl)
    (Subst.coh_single hr (Ctx.Le.refl Γ) rfl) hs' hs (hnp.insert r T) env φ hop (by tf_off) hg
    hnpH fun hU => ⟨hnp, hnpH hU⟩).trans
    (iff_of_eq (congrArg (fun e => M.sat e φ) (substEnv_single_tm env hnp r s hnpH)))

/-- ⭐Instantiating the slot. -/
theorem sat_instantiate {Γ : Ctx} {d : ℕ} {w : M.frame.W} (env : M.Env Γ w)
    (hnp : Γ.NoProjLast) (hs : Γ.SlotsFrom d) {T : VarType} {a : Ann T} (t : Term σ Γ T a)
    (φ : WFF σ (Γ.insert (.bnd d) T) (d + 1)) (hop : ModalSys.T = true → ModalSys.Opt = true →
        env.OpenedT := by witT_off)
    (hg : ∀ hU : ModalSys.upOn = true, StackGen (env.up hU) := by up_triv)
    (hnpH : ModalSys.upOn = true → Γ.HomesNPL := by up_triv) :
    M.sat env (WFF.instantiate hs t φ) ↔ M.sat (env.extend (.bnd d) (interp env t)) φ :=
  sat_substRoot env hnp (.bnd d) (hs.rootFresh le_rfl) hs (hs.insert T) t φ hop hg hnpH

/-! ## Renaming a root -/

theorem substEnv_single_ren {Γ Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) (hnp : Γ.NoProjLast)
    {r : Root} {T : VarType} (hle : Γ.Le Δ) (x : VarSymb) (hx : Δ.ref x = some T)
    (hnpH : ModalSys.upOn = true → Γ.HomesNPL := by up_triv) :
    substEnv (Subst.single (σ := σ) r (.ren x)) (Subst.ok_single hle hx) (hnp.insert r T) env =
      (env.restrict hle).extend r (env.ref x hx) := by
  refine Env.ext_val (fun v U hv => ?_) (fun y X hy hn => ?_)
    (fun hU => substStack_idIncl Γ.home Δ.home (hnpH hU) (hle.home hU).incl (env.up hU))
  swap
  · rw [substEnv_wit_substWit _ _ _ _ hy hn]
    exact substWit_of env
      (show (WitE.ren y : WitE σ Δ).OkW X from hle.wit y X (Ctx.insert_wit_some hy))
  by_cases hvr : v = .root r
  · subst hvr
    have hTU : T = U := by simpa [Ctx.insert] using hv
    subst hTU
    exact (entryVal_congr env
      (Subst.single_self (σ := σ) r (.ren x)) _ hx).trans
      (Env.extend_root (env.restrict hle) r _ hv).symm
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    exact (entryVal_congr env
      (show Subst.single (σ := σ) r (.ren x) v = .ren v from if_neg (t := SubE.ren x) hvr) _
      ((Ctx.ref_nonproj Δ (hnp v U hv')).trans (hle v U hv'))).trans
      ((Env.ref_of_nonproj env (hnp v U hv') _ (hle v U hv')).trans
        (Env.extend_ne (env.restrict hle) r _ hv hvr hv').symm)

/-- ⭐Renaming a root to an address of a larger context. -/
theorem sat_renameRoot {Γ Δ : Ctx} {d d' : ℕ} {w : M.frame.W} (env : M.Env Δ w)
    (hnp : Γ.NoProjLast) (r : Root) {T : VarType} (hr : Γ.RootFresh r) (hle : Γ.Le Δ)
    (x : VarSymb) (hx : Δ.ref x = some T) (hs : (Γ.insert r T).SlotsFrom d)
    (hs' : Δ.SlotsFrom d') (φ : WFF σ (Γ.insert r T) d) (hop : ModalSys.T = true → ModalSys.Opt =
        true → env.OpenedT := by witT_off)
    (hg : ∀ hU : ModalSys.upOn = true, StackGen (env.up hU) := by up_triv)
    (hnpH : ModalSys.upOn = true → Γ.HomesNPL := by up_triv)
    (hnpΔ : ModalSys.upOn = true → Δ.NoProjLast ∧ Δ.HomesNPL := by up_triv) :
    M.sat env (WFF.renameRoot r hr hle x hx hs hs' φ) ↔
      M.sat ((env.restrict hle).extend r (env.ref x hx)) φ :=
  (sat_substG (Subst.single r (.ren x)) (Subst.ok_single hle hx) (Subst.coh_single hr hle hx) hs
    hs' (hnp.insert r T) env φ hop (by tf_off) hg hnpH hnpΔ).trans
    (iff_of_eq (congrArg (fun e => M.sat e φ) (substEnv_single_ren env hnp hle x hx hnpH)))

/-- ⭐Binding a free variable to the slot. -/
theorem sat_bindFree {Γ : Ctx} {d : ℕ} {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (u : ℕ) (hu : Γ.RootFresh (.free u)) (hs : Γ.SlotsFrom d) (T : VarType)
    (o : M.frame.Dom T w) (φ : WFF σ (Γ.insert (.free u) T) d) (hop : ModalSys.T = true →
        ModalSys.Opt = true → env.OpenedT := by witT_off)
    (hg : ∀ hU : ModalSys.upOn = true, StackGen (env.up hU) := by up_triv)
    (hnpH : ModalSys.upOn = true → Γ.HomesNPL := by up_triv) :
    M.sat (env.extend (.bnd d) o) (WFF.bindFree u hu hs T φ) ↔
      M.sat (env.extend (.free u) o) φ := by
  refine (sat_renameRoot (env.extend (.bnd d) o) hnp (.free u) hu (Ctx.le_insert hs.rf T)
    (.root (.bnd d)) (Ctx.ref_insert_root Γ _ T) (hs.insertFree u T) (hs.insert T) φ
    (fun hT hO => (hop hT hO).extend hs.rf o) hg hnpH
    fun hU => ⟨hnp.insert _ T, hnpH hU⟩).trans ?_
  rw [Env.restrict_extend env hs.rf o]
  exact iff_of_eq (congrArg (fun o' => M.sat (env.extend (.free u) o') φ)
    (Env.extend_root env (.bnd d) o (Ctx.ref_insert_root Γ _ T)))

/-! ## Weakening -/

theorem sat_weaken {Γ : Ctx} {d : ℕ} {w : M.frame.W} (env : M.Env Γ w) {r : Root}
    (hr : Γ.RootFresh r) {T : VarType} (o : M.frame.Dom T w) (φ : WFF σ Γ d) :
    M.sat (env.extend r o) (WFF.weaken hr T φ) ↔ M.sat env φ :=
  sat_mono (Env.agree_extend env hr o) φ (fun _ _ _ _ => rfl) (Env.upAgree_extend env hr o)

theorem sat_weaken_restrict {Γ : Ctx} {d : ℕ} {w : M.frame.W} {r : Root}
    (hr : Γ.RootFresh r) {T : VarType} (env : M.Env (Γ.insert r T) w) (φ : WFF σ Γ d) :
    M.sat env (WFF.weaken hr T φ) ↔ M.sat (env.restrict (Ctx.le_insert hr T)) φ :=
  sat_mono (Env.agree_restrict _ env) φ (fun _ _ _ _ => rfl) (Env.upAgree_restrict _ env)

/-! ## Identity contents under restriction (M2, docs §12.30) -/

theorem Env.OpenedT.restrict {Γ Γ' : Ctx} (h : Γ.Le Γ') {w : M.frame.W} {env : M.Env Γ' w}
    (hop : env.OpenedT) : (env.restrict h).OpenedT :=
  Env.OpenedT.mono (Env.agree_restrict h env) hop

end Model

end V12M
