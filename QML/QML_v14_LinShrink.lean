import QML.QML_v14_LinFrag

/-!
# QML v14 — linear trees: shrinking undoes weakening

`docs/v14-plan.md` §7.2p.  The other half of `WFF.move_shrink`: a formula over the smaller
context, weakened into the larger and shrunk back, is itself (`WFF.shrink_move`).  So weakening
into a context whose region it avoids is injective (`WFF.wk_inj_of_shrink`): a formula over the
path to a place has at most one source over the path.

Metatheory: classical where convenient; not part of the proof library.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}
theorem Term.within_heq {R : Pos → Prop} {V : View} {T T' : Ty} (e : T = T') {t : Term σ V T}
    {t' : Term σ V T'} (ht : HEq t t') : Term.Within R t ↔ Term.Within R t' := by
  subst e
  cases ht
  rfl

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-! ## Shrinking respects equal inputs -/

theorem Term.shrink_heq {R : Pos → Prop} {V V' : View} (h : V.Shrink R V') {T T' : Ty}
    (e : T = T') {t : Term σ V T} {t' : Term σ V T'} (ht : HEq t t') (hw : Term.Within R t)
    (hw' : Term.Within R t') :
    HEq (Term.shrink hB h5 h t hw) (Term.shrink hB h5 h t' hw') := by
  subst e
  cases ht
  rfl

/-! ## Shrinking a weakened term -/

mutual
  /-- Shrinking a weakened application gives it back. -/
  theorem Func.shrink_move {R : Pos → Prop} : {V' : View} → {n : ℕ} → (f : Func σ V' n) →
      {W : View} → {ρ : Pos → Pos} → (∀ q, ρ q = q) → (hm : V'.Moves ρ W (fun r => r.name)) →
      {V'' : View} → (h : W.Shrink R V'') → (hw : Func.Within R (Func.move hm f)) → V'' = V' →
      HEq (Func.shrink hB h5 h (Func.move hm f) hw) f
    | _, _, .F _, _, _, _, _, _, _, _, eV => by subst eV; rfl
    | _, _, .eval f t, _, ρ, hρ, hm, _, h, hw, eV =>
        have h1 := Func.shrink_move f hρ hm h hw.1 eV
        have h2 := Term.shrink_move t hρ hm h hw.2 eV
        by
          subst eV
          obtain rfl : ρ = fun q => q := funext hρ
          exact heq_of_eq (congrArg₂ Func.eval (eq_of_heq h1) (eq_of_heq h2))

  /-- ⭐**Shrinking a weakened term gives it back.** -/
  theorem Term.shrink_move {R : Pos → Prop} : {V' : View} → {T : Ty} → (t : Term σ V' T) →
      {W : View} → {ρ : Pos → Pos} → (∀ q, ρ q = q) → (hm : V'.Moves ρ W (fun r => r.name)) →
      {V'' : View} → (h : W.Shrink R V'') → (hw : Term.Within R (Term.move hm t)) → V'' = V' →
      HEq (Term.shrink hB h5 h (Term.move hm t) hw) t
    | _, _, .var v hv, _, ρ, hρ, hm, _, h, hw, eV => by
        subst eV
        obtain rfl : ρ = fun q => q := funext hρ
        exact heq_of_eq (Term.var_congr (Addr.move_id v) _ _)
    | _, _, .func f, _, ρ, hρ, hm, _, h, hw, eV =>
        have h1 := Func.shrink_move f hρ hm h hw eV
        by
          subst eV
          obtain rfl : ρ = fun q => q := funext hρ
          exact heq_of_eq (congrArg Term.func (eq_of_heq h1))
    | _, _, .unit, _, _, _, _, _, _, _, eV => by subst eV; rfl
    | _, _, .pair t s, _, ρ, hρ, hm, _, h, hw, eV =>
        have h1 := Term.shrink_move t hρ hm h hw.1 eV
        have h2 := Term.shrink_move s hρ hm h hw.2 eV
        by
          subst eV
          obtain rfl : ρ = fun q => q := funext hρ
          exact Term.pair_heq (Ty.move_id _) (Ty.move_id _) h1 h2
    | V', _, .nutm (B := B) t, W, ρ, hρ, hm, V'', h, hw, eV =>
        have hc : W.c = V'.c := h.c.symm.trans (congrArg View.c eV)
        have e0 : Ty.nu ((B.move (upd ρ V'.c W.c) (fun r => r.name)).abst 0 W.c) =
            Ty.move ρ (fun r => r.name) (.nu (B.abst 0 V'.c)) :=
          congrArg Ty.nu (hm.close (Term.suppTy t))
        have hw' : Term.Within R (Term.move hm.child t) :=
          (Term.within_heq e0.symm
            (Term.cast_heq e0 (Term.nutm (Term.move hm.child t)) :
              HEq (Term.move hm (Term.nutm t)) _)).mp hw
        have ih := Term.shrink_move t (upd_fix hρ hc) hm.child h.child hw'
          (congrArg View.child eV)
        by
          subst V''
          obtain rfl : ρ = fun q => q := funext hρ
          have e : upd (fun q => q) V'.c W.c = fun q => q := by rw [hc]; exact upd_id_self _
          refine (Term.shrink_heq hB h5 h e0.symm
            (Term.cast_heq e0 (Term.nutm (Term.move hm.child t)) :
              HEq (Term.move hm (Term.nutm t)) _) hw hw').trans ?_
          rw [Term.shrink]
          exact (Term.cast_heq _ _).trans (Term.nutm_heq (by rw [e, Ty.move_id]) ih)
    | V', _, .atm t ha u, W, ρ, hρ, hm, V'', h, hw, eV =>
        have ha' : W.tree.Arrow W.focus (ρ t) := hm.focus ▸ hm.tree.arrow ha
        have ht'' : V''.tree.Has (ρ t) := by
          subst V''; rw [hρ t]; exact ha.has.2
        have ih := Term.shrink_move u hρ (hm.at t ha.has.2 ha'.has.2)
          (h.at rfl ha'.has.2 ht'') hw.2 (by subst V''; exact View.at_congr (hρ t) _ _)
        by
          subst V''
          obtain rfl : ρ = fun q => q := funext hρ
          exact Term.atm_heq rfl (Ty.move_id _) _ _ ih
    | V', _, .diatm (A := A) x hx hA u, W, ρ, hρ, hm, V'', h, hw, eV =>
        have hc : W.c = V'.c := h.c.symm.trans (congrArg View.c eV)
        have hx' : ∃ X, W.Ty (x.move ρ (fun r => r.name)) (.dia X) :=
          hx.elim fun _ hX => ⟨_, hm.ty hX⟩
        have hmd : (V'.diaBody x hx).Moves (upd ρ V'.c W.c)
            (W.diaBody (x.move ρ (fun r => r.name)) hx') (fun r => r.name) :=
          (hm.child.at' V'.c V'.child_has_c (upd_self _ _ _) W.child_has_c).openW' _ _
            (hx.elim fun _ hX => hm.contC_move hX) _
        have e0 : Ty.dia ((A.move (upd ρ V'.c W.c) (fun r => r.name)).abst 0 W.c) =
            Ty.move ρ (fun r => r.name) (.dia (A.abst 0 V'.c)) :=
          congrArg Ty.dia (hm.close (Tree.openW_le V'.child.tree (V'.contC x) (Term.suppTy u)))
        have hA' : W.child.tree.WfTy W.c (A.move (upd ρ V'.c W.c) (fun r => r.name)) := by
          have := hA.move hm.child.tree V'.child.good W.child.good V'.child_has_c
          rwa [upd_self] at this
        have hcast : HEq (Term.move hm (Term.diatm x hx hA u))
            (Term.diatm (x.move ρ (fun r => r.name)) hx' hA' (Term.move hmd u)) :=
          (Term.cast_heq e0 (Term.diatm (x.move ρ (fun r => r.name)) hx' hA' (Term.move hmd u)) :
            HEq (Term.move hm (Term.diatm x hx hA u)) _)
        have hw' := (Term.within_heq e0.symm hcast).mp hw
        have hx3 : ∃ X, V''.Ty (x.move ρ (fun r => r.name)) (.dia X) :=
          hx'.elim fun X hX => ⟨X, h.ty hB h5 hX hw'.1⟩
        have hcR : ¬ R W.c := h.tree.pos.not_child (h.tree.has' (h.focus ▸ V''.here)).2
          (W.not_has_bd _)
        have hsh : (W.diaBody (x.move ρ (fun r => r.name)) hx').Shrink R
            (V''.diaBody (x.move ρ (fun r => r.name)) hx3) :=
          (h.child.at h.c W.child_has_c V''.child_has_c).openW
            (y := W.contC (x.move ρ (fun r => r.name))) (by simp only [View.contC, h.c]) hcR _ _
        have ih := Term.shrink_move u (upd_fix hρ hc) hmd hsh hw'.2.2
          (by
            subst V''
            obtain rfl : ρ = fun q => q := funext hρ
            exact View.diaBody_congr (Addr.move_id x) _ _)
        by
          subst V''
          obtain rfl : ρ = fun q => q := funext hρ
          have e : upd (fun q => q) V'.c W.c = fun q => q := by rw [hc]; exact upd_id_self _
          refine (Term.shrink_heq hB h5 h e0.symm hcast hw hw').trans ?_
          rw [Term.shrink]
          exact (Term.cast_heq _ _).trans
            (Term.diatm_heq (Addr.move_id x) (by rw [e, Ty.move_id]) _ _ _ _ ih)
end

/-! ## Shrinking a weakened formula -/

/-- Shrinking a weakened relation application gives it back. -/
theorem Rel.shrink_move {R : Pos → Prop} {V' : View} : {n : ℕ} → (r : Rel σ V' n) →
    {W : View} → {ρ : Pos → Pos} → (∀ q, ρ q = q) → (hm : V'.Moves ρ W (fun r => r.name)) →
    {V'' : View} → (h : W.Shrink R V'') → (hw : Rel.Within R (Rel.move hm r)) → V'' = V' →
    HEq (Rel.shrink hB h5 h (Rel.move hm r) hw) r
  | _, .R _, _, _, _, _, _, _, _, eV => by subst eV; rfl
  | _, .eval r t, W, ρ, hρ, hm, V'', h, hw, eV =>
      have hw' : Rel.Within R (Rel.move hm r) ∧ Term.Within R (Term.move hm t) := by
        simp only [Rel.move, Rel.Within] at hw; exact hw
      have h1 := Rel.shrink_move r hρ hm h hw'.1 eV
      have h2 := Term.shrink_move hB h5 t hρ hm h hw'.2 eV
      by
        subst eV
        obtain rfl : ρ = fun q => q := funext hρ
        dsimp only [Rel.move]
        rw [Rel.shrink]
        exact heq_of_eq (congrArg₂ Rel.eval (eq_of_heq h1) (eq_of_heq h2))

/-- ⭐**Shrinking a weakened formula gives it back.** -/
theorem WFF.shrink_move {R : Pos → Prop} : {Γ' : Ctx} → (φ : WFF σ Γ') →
    {W : Ctx} → {ρ : Pos → Pos} → (∀ q, ρ q = q) → (hm : Γ'.Moves ρ W (fun r => r.name)) →
    {Γ'' : Ctx} → (h : W.Shrink R Γ'') → (hw : WFF.Within R (WFF.move hm φ)) → Γ'' = Γ' →
    HEq (WFF.shrink hB h5 h (WFF.move hm φ) hw) φ
  | _, .atom r, W, ρ, hρ, hm, Γ'', h, hw, eV =>
      have h1 := Rel.shrink_move hB h5 r hρ hm.view h.view hw (congrArg Ctx.toView eV)
      by
        subst eV
        obtain rfl : ρ = fun q => q := funext hρ
        exact heq_of_eq (congrArg WFF.atom (eq_of_heq h1))
  | _, .eq s t, W, ρ, hρ, hm, Γ'', h, hw, eV =>
      have h1 := Term.shrink_move hB h5 s hρ hm.view h.view hw.1 (congrArg Ctx.toView eV)
      have h2 := Term.shrink_move hB h5 t hρ hm.view h.view hw.2 (congrArg Ctx.toView eV)
      by
        subst eV
        obtain rfl : ρ = fun q => q := funext hρ
        exact heq_of_eq (congrArg₂ WFF.eq (eq_of_heq h1) (eq_of_heq h2))
  | _, .top, _, _, _, _, _, _, _, eV => by subst eV; rfl
  | _, .bot, _, _, _, _, _, _, _, eV => by subst eV; rfl
  | _, .and φ ψ, W, ρ, hρ, hm, Γ'', h, hw, eV =>
      have h1 := WFF.shrink_move φ hρ hm h hw.1 eV
      have h2 := WFF.shrink_move ψ hρ hm h hw.2 eV
      by
        subst eV
        obtain rfl : ρ = fun q => q := funext hρ
        exact heq_of_eq (congrArg₂ WFF.and (eq_of_heq h1) (eq_of_heq h2))
  | _, .or φ ψ, W, ρ, hρ, hm, Γ'', h, hw, eV =>
      have h1 := WFF.shrink_move φ hρ hm h hw.1 eV
      have h2 := WFF.shrink_move ψ hρ hm h hw.2 eV
      by
        subst eV
        obtain rfl : ρ = fun q => q := funext hρ
        exact heq_of_eq (congrArg₂ WFF.or (eq_of_heq h1) (eq_of_heq h2))
  | _, .imp φ ψ, W, ρ, hρ, hm, Γ'', h, hw, eV =>
      have h1 := WFF.shrink_move φ hρ hm h hw.1 eV
      have h2 := WFF.shrink_move ψ hρ hm h hw.2 eV
      by
        subst eV
        obtain rfl : ρ = fun q => q := funext hρ
        exact heq_of_eq (congrArg₂ WFF.imp (eq_of_heq h1) (eq_of_heq h2))
  | Γ', .all T hT φ, W, ρ, hρ, hm, Γ'', h, hw, eV =>
      have hT' : W.toView.WfTy (T.move ρ (fun r => r.name)) := by
        have := hT.move hm.view.tree Γ'.good W.good Γ'.here
        rw [← hm.view.focus] at this
        exact this
      have hR : ¬ R W.focus := (h.view.tree.has' (h.view.focus ▸ Γ''.here)).2
      have hT'' : Γ''.toView.WfTy (T.move ρ (fun r => r.name)) := by
        change Γ''.tree.WfTy Γ''.focus _
        rw [h.view.focus]
        exact hT'.shrink' hB h5 h.view.tree.pos W.good W.here hR hw.1
      have ih := WFF.shrink_move φ hρ (hm.bind T hT hT') (h.bind _ hT' hT'') hw.2
        (by
          subst eV
          obtain rfl : ρ = fun q => q := funext hρ
          exact Ctx.bind_congr (Ty.move_id T) _ _)
      by
        subst eV
        obtain rfl : ρ = fun q => q := funext hρ
        dsimp only [WFF.move]
        rw [WFF.shrink]
        exact WFF.all_heq' rfl (Ty.move_id T) _ _ ih
  | Γ', .ex T hT φ, W, ρ, hρ, hm, Γ'', h, hw, eV =>
      have hT' : W.toView.WfTy (T.move ρ (fun r => r.name)) := by
        have := hT.move hm.view.tree Γ'.good W.good Γ'.here
        rw [← hm.view.focus] at this
        exact this
      have hR : ¬ R W.focus := (h.view.tree.has' (h.view.focus ▸ Γ''.here)).2
      have hT'' : Γ''.toView.WfTy (T.move ρ (fun r => r.name)) := by
        change Γ''.tree.WfTy Γ''.focus _
        rw [h.view.focus]
        exact hT'.shrink' hB h5 h.view.tree.pos W.good W.here hR hw.1
      have ih := WFF.shrink_move φ hρ (hm.bind T hT hT') (h.bind _ hT' hT'') hw.2
        (by
          subst eV
          obtain rfl : ρ = fun q => q := funext hρ
          exact Ctx.bind_congr (Ty.move_id T) _ _)
      by
        subst eV
        obtain rfl : ρ = fun q => q := funext hρ
        dsimp only [WFF.move]
        rw [WFF.shrink]
        exact WFF.ex_heq' rfl (Ty.move_id T) _ _ ih
  | Γ', .nu m hm0 φ, W, ρ, hρ, hm, Γ'', h, hw, eV =>
      have hm1 : W.tree.Has (ρ m) := hm.has hm0
      have hm2 : Γ''.tree.Has (ρ m) := (h.view.tree.pos.has _).mpr ⟨hm1, hw.1⟩
      have ih := WFF.shrink_move φ
        (upd_fix hρ (by
          subst eV; rw [hρ m]
          simp only [Ctx.newAt, View.newAt, h.view.bd]))
        (hm.nu m hm0) (h.nu (ρ m) hm1 hm2) hw.2
        (by
          subst eV
          obtain rfl : ρ = fun q => q := funext hρ
          rfl)
      by
        subst eV
        obtain rfl : ρ = fun q => q := funext hρ
        dsimp only [WFF.move]
        rw [WFF.shrink]
        exact heq_of_eq (congrArg (WFF.nu m hm0) (eq_of_heq ih))
  | Γ', .goto t ha φ, W, ρ, hρ, hm, Γ'', h, hw, eV =>
      have ha' : W.tree.Arrow W.focus (ρ t) := hm.view.focus ▸ hm.view.tree.arrow ha
      have ha'' : Γ''.tree.Arrow Γ''.focus (ρ t) :=
        h.view.focus ▸ h.view.tree.pos.arrow hB h5 ha' hw.1
      have ih := WFF.shrink_move φ hρ (hm.goto t ha ha') (h.goto (ρ t) ha' ha'') hw.2
        (by
          subst eV
          obtain rfl : ρ = fun q => q := funext hρ
          rfl)
      by
        subst eV
        obtain rfl : ρ = fun q => q := funext hρ
        dsimp only [WFF.move]
        rw [WFF.shrink]
        exact heq_of_eq (congrArg (WFF.goto t ha) (eq_of_heq ih))
  | Γ', .opn y hy φ, W, ρ, hρ, hm, Γ'', h, hw, eV =>
      have hy' : ∃ X, W.tree.Wit (y.move ρ (fun r => r.name)) X :=
        hy.elim fun _ hX => ⟨_, hm.view.tree.wit hX⟩
      have hy'' : ∃ X, Γ''.tree.Wit (y.move ρ (fun r => r.name)) X :=
        hy'.elim fun X hX => ⟨X, h.view.tree.wit hB h5 hX hw.1⟩
      have ih := WFF.shrink_move φ hρ (hm.openW y hy hy')
        (h.openW (Addr.Supp.pos (fun _ h => h) hw.1 rfl) hy' hy'') hw.2
        (by
          subst eV
          obtain rfl : ρ = fun q => q := funext hρ
          exact Ctx.openW_congr' rfl (Addr.move_id y) _ _)
      by
        subst eV
        obtain rfl : ρ = fun q => q := funext hρ
        dsimp only [WFF.move]
        rw [WFF.shrink]
        exact WFF.opn_heq rfl (Addr.move_id y) _ _ ih

/-! ## Weakening is injective off a region -/

/-- ⭐**Shrinking a weakened formula**, for an inclusion. -/
theorem WFF.shrink_wk {R : Pos → Prop} {P C : Ctx} (hinc : P.Inc C) (h : C.Shrink R P)
    (y : WFF σ P) (hw : WFF.Within R (y.wk hinc)) :
    WFF.shrink hB h5 h (y.wk hinc) hw = y :=
  eq_of_heq (WFF.shrink_move hB h5 y (fun _ => rfl) hinc.moves h hw rfl)

/-- ⭐⭐**Weakening into a context whose region a formula avoids is injective.** -/
theorem WFF.wk_inj_of_shrink {R : Pos → Prop} {P C : Ctx} (hinc : P.Inc C) (h : C.Shrink R P)
    {y₁ y₂ : WFF σ P} (e : y₁.wk hinc = y₂.wk hinc) (hw : WFF.Within R (y₁.wk hinc)) :
    y₁ = y₂ := by
  have hw' : WFF.Within R (y₂.wk hinc) := e ▸ hw
  rw [← WFF.shrink_wk hB h5 hinc h y₁ hw, ← WFF.shrink_wk hB h5 hinc h y₂ hw']
  congr 1

end V14
