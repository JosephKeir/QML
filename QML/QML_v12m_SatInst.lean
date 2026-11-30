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
  exact Env.extend_ne env r o (Ctx.le_insert h T v U hv)
    (fun he => by subst he; rw [h.root] at hv; cases hv) hv

/-! ## Substituting a term for a root -/

theorem substEnv_single_tm {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (r : Root) {T : VarType} {a : Ann T} (s : Term σ Γ T a) :
    substEnv (Subst.single r (.tm s)) (Subst.ok_single (Ctx.Le.refl Γ) rfl) (hnp.insert r T) env =
      env.extend r (interp env s) := by
  refine Env.ext_val (fun v U hv => ?_) (fun y X hy hn => ?_)
  swap
  · rw [substEnv_wit_substWit _ _ _ _ hy hn]
    exact substWit_of env (show (WitE.ren y : WitE σ Γ).OkW X from Ctx.insert_wit_some hy)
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

/-- ⭐Substituting a term for a root. -/
theorem sat_substRoot {Γ : Ctx} {d d' : ℕ} {w : M.frame.W} (env : M.Env Γ w)
    (hnp : Γ.NoProjLast) (r : Root) {T : VarType} (hr : Γ.RootFresh r) (hs : Γ.SlotsFrom d)
    (hs' : (Γ.insert r T).SlotsFrom d') {a : Ann T} (s : Term σ Γ T a)
    (φ : WFF σ (Γ.insert r T) d') (hop : ModalSys.T = true → ModalSys.Opt = true → env.OpenedT :=
        by witT_off) :
    M.sat env (WFF.substRoot r hr hs hs' s φ) ↔ M.sat (env.extend r (interp env s)) φ :=
  (sat_subst (Subst.single r (.tm s)) (Subst.ok_single (Ctx.Le.refl Γ) rfl)
    (Subst.coh_single hr (Ctx.Le.refl Γ) rfl) hs' hs (hnp.insert r T) env φ hop).trans
    (iff_of_eq (congrArg (fun e => M.sat e φ) (substEnv_single_tm env hnp r s)))

/-- ⭐Instantiating the slot. -/
theorem sat_instantiate {Γ : Ctx} {d : ℕ} {w : M.frame.W} (env : M.Env Γ w)
    (hnp : Γ.NoProjLast) (hs : Γ.SlotsFrom d) {T : VarType} {a : Ann T} (t : Term σ Γ T a)
    (φ : WFF σ (Γ.insert (.bnd d) T) (d + 1)) (hop : ModalSys.T = true → ModalSys.Opt = true →
        env.OpenedT := by witT_off) :
    M.sat env (WFF.instantiate hs t φ) ↔ M.sat (env.extend (.bnd d) (interp env t)) φ :=
  sat_substRoot env hnp (.bnd d) (hs.rootFresh le_rfl) hs (hs.insert T) t φ hop

/-! ## Renaming a root -/

theorem substEnv_single_ren {Γ Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) (hnp : Γ.NoProjLast)
    {r : Root} {T : VarType} (hle : Γ.Le Δ) (x : VarSymb) (hx : Δ.ref x = some T) :
    substEnv (Subst.single (σ := σ) r (.ren x)) (Subst.ok_single hle hx) (hnp.insert r T) env =
      (env.restrict hle).extend r (env.ref x hx) := by
  refine Env.ext_val (fun v U hv => ?_) (fun y X hy hn => ?_)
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
        true → env.OpenedT := by witT_off) :
    M.sat env (WFF.renameRoot r hr hle x hx hs hs' φ) ↔
      M.sat ((env.restrict hle).extend r (env.ref x hx)) φ :=
  (sat_subst (Subst.single r (.ren x)) (Subst.ok_single hle hx) (Subst.coh_single hr hle hx) hs hs'
    (hnp.insert r T) env φ hop).trans
    (iff_of_eq (congrArg (fun e => M.sat e φ) (substEnv_single_ren env hnp hle x hx)))

/-- ⭐Binding a free variable to the slot. -/
theorem sat_bindFree {Γ : Ctx} {d : ℕ} {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (u : ℕ) (hu : Γ.RootFresh (.free u)) (hs : Γ.SlotsFrom d) (T : VarType)
    (o : M.frame.Dom T w) (φ : WFF σ (Γ.insert (.free u) T) d) (hop : ModalSys.T = true →
        ModalSys.Opt = true → env.OpenedT := by witT_off) :
    M.sat (env.extend (.bnd d) o) (WFF.bindFree u hu hs T φ) ↔
      M.sat (env.extend (.free u) o) φ := by
  refine (sat_renameRoot (env.extend (.bnd d) o) hnp (.free u) hu (Ctx.le_insert hs.rf T)
    (.root (.bnd d)) (Ctx.ref_insert_root Γ _ T) (hs.insertFree u T) (hs.insert T) φ
    fun hT hO => (hop hT hO).extend hs.rf o).trans ?_
  rw [Env.restrict_extend env hs.rf o]
  exact iff_of_eq (congrArg (fun o' => M.sat (env.extend (.free u) o') φ)
    (Env.extend_root env (.bnd d) o (Ctx.ref_insert_root Γ _ T)))

/-! ## Weakening -/

theorem sat_weaken {Γ : Ctx} {d : ℕ} {w : M.frame.W} (env : M.Env Γ w) {r : Root}
    (hr : Γ.RootFresh r) {T : VarType} (o : M.frame.Dom T w) (φ : WFF σ Γ d) :
    M.sat (env.extend r o) (WFF.weaken hr T φ) ↔ M.sat env φ :=
  sat_mono (Env.agree_extend env hr o) φ fun _ _ _ _ => rfl

theorem sat_weaken_restrict {Γ : Ctx} {d : ℕ} {w : M.frame.W} {r : Root}
    (hr : Γ.RootFresh r) {T : VarType} (env : M.Env (Γ.insert r T) w) (φ : WFF σ Γ d) :
    M.sat env (WFF.weaken hr T φ) ↔ M.sat (env.restrict (Ctx.le_insert hr T)) φ :=
  sat_mono (Env.agree_restrict _ env) φ fun _ _ _ _ => rfl

/-! ## Identity contents under restriction (M2, docs §12.30) -/

theorem Env.OpenedT.restrict {Γ Γ' : Ctx} (h : Γ.Le Γ') {w : M.frame.W} {env : M.Env Γ' w}
    (hop : env.OpenedT) : (env.restrict h).OpenedT :=
  Env.OpenedT.mono (Env.agree_restrict h env) hop

end Model

end V12M
