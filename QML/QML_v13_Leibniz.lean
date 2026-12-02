import QML.QML_v13_LeibnizCases

/-!
# QML v13 — ⭐Leibniz along `≡`

Spec §5.11.  `Proof.leib`: two related substitutions send a formula to formulas that imply each
other, both ways (`LeibAt`, with its plain cases in `QML_v13_LeibnizCases`), by induction on the
formula's size.  The cases here:
* `◇⁰_y`: a witness root keeps its entry.  A possible object's content `w.dia` is sent to two
  witnesses, and `w`'s fact at `◇`, read one layer up (`diaFact`), opens both at once, their
  contents `≡` (as v12m's `optTwoFwd`);
* `⇑`: the body restricted to the truncated contexts, where the target is top-focused again, and
  the hypotheses of the layer left behind dropped.

`Proof.leibniz`: from `t ≡ s` and `φ[t]`, `φ[s]`, at every type and every judgment context.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- A witness entry is an address or a body on its witness. -/
theorem SubE.wit_shape {e : SubE σ} (hw : e.isWit = true) :
    e = .ren e.wIdx ∨ ∃ Δ₀ U b, e = .body e.wIdx Δ₀ U b := by
  cases e with
  | ren z => exact Or.inl rfl
  | body z Δ₀ U b => exact Or.inr ⟨Δ₀, U, b, rfl⟩
  | tm _ _ _ => cases hw
  | hide => cases hw
  | absent => cases hw

theorem Ctx.isOpened_openW_self (Δ : Ctx) (z : VarSymb) :
    (Δ.openW z).layers.isOpened (Δ.openW z).focus z = true := by
  rw [Ctx.openW_layers]
  exact Stack.isOpened_openAt_self Δ.wf z

theorem Hyp.sub3 {a b c : Hyp σ} {E : List (Hyp σ)} : ∀ x ∈ a :: E, x ∈ a :: b :: c :: E := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

namespace LeibAt

variable [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} (hs : Γ.layers.BndBelow d)

/-- `◇⁰_y` with the same witness image on both sides. -/
def witSame {y : VarSymb} (hy : ∃ X, Γ.wit y = some X) {ψ : WFF σ (Γ.openW y) d}
    (ih : LeibAt (hs.openAt _ _) ψ) {θ₁ θ₂ : Subst σ} {Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ₁ : θ₁.Ok Γ.layers Δ.layers) (hθ₂ : θ₂.Ok Γ.layers Δ.layers) (hw : Δ.Wf) (ht : Δ.Top)
    {E : List (Hyp σ)} (hin : HypsIn E Δ.layers) (R : SubstRel E Δ.layers θ₁ θ₂ Γ.layers)
    {X : VarType} (hX : Γ.layers.wit y = some X) (hyl : y.layer = Γ.focus) {e : SubE σ}
    (he₁ : θ₁.at y = e) (he₂ : θ₂.at y = e) (hew : e.isWit = true) :
    Proof σ Δ E (.imp (WFF.subst θ₁ hf hθ₁ hs hw.1 (.optx y hy ψ))
        (WFF.subst θ₂ hf hθ₂ hs hw.1 (.optx y hy ψ))) ×
      Proof σ Δ E (.imp (WFF.subst θ₂ hf hθ₂ hs hw.1 (.optx y hy ψ))
        (WFF.subst θ₁ hf hθ₁ hs hw.1 (.optx y hy ψ))) :=
  have hXΓ : Γ.wit y = some X := Ctx.wit_iff.mpr ⟨hyl, hX⟩
  have hθ₁' := hθ₁.ctxOpenW_eq hf hXΓ he₁ hew
  have hθ₂' := hθ₂.ctxOpenW_eq hf hXΓ he₂ hew
  have hzw : e.wIdx.layer = Δ.focus ∧ ∃ Z, Δ.layers.wit e.wIdx = some Z := by
    have := hθ₁.fitsW_wit hf hXΓ
    rw [he₁] at this
    exact this.wit_wIdx hew
  have hz : ∃ Z, Δ.wit e.wIdx = some Z :=
    hzw.2.imp fun _ h => Ctx.wit_iff.mpr ⟨hzw.1, h⟩
  have sh₁ : θ₁.at y = .ren e.wIdx ∨ ∃ Δ₀ U b, θ₁.at y = .body e.wIdx Δ₀ U b := by
    rw [he₁]; exact SubE.wit_shape hew
  have sh₂ : θ₂.at y = .ren e.wIdx ∨ ∃ Δ₀ U b, θ₂.at y = .body e.wIdx Δ₀ U b := by
    rw [he₂]; exact SubE.wit_shape hew
  have eq₁ := WFF.subst_optx_wit θ₁ hf hθ₁ hs hw.1 y hy ψ hz hθ₁' sh₁
  have eq₂ := WFF.subst_optx_wit θ₂ hf hθ₂ hs hw.1 y hy ψ hz hθ₂' sh₂
  have ho := Δ.isOpened_openW_self e.wIdx
  have p := ih θ₁ θ₂ (Δ.openW e.wIdx) hf hθ₁' hθ₂' (hw.openW hz)
    (ht.modifyFocus _) E (hin.mono (Δ.le_openW _).layers)
    (R.openAt hθ₁ (Δ.le_openW _).layers (fun _ h => h) hyl hX
      (EqFact.refl (he₁.trans he₂.symm)))
  (Proof.cast (by rw [eq₁, eq₂]) (.imp_intro (.optx_elim hyp0
      (Proof.optxIn (Δ.le_openW _) hz ho (Ctx.Le.refl _) (Proof.cast (WFF.mono_self _ _).symm
        (.imp_elim (Proof.lift (Proof.lift p.1)) hyp0))))),
    Proof.cast (by rw [eq₁, eq₂]) (.imp_intro (.optx_elim hyp0
      (Proof.optxIn (Δ.le_openW _) hz ho (Ctx.Le.refl _) (Proof.cast (WFF.mono_self _ _).symm
        (.imp_elim (Proof.lift (Proof.lift p.2)) hyp0))))))

/-- `◇⁰` at a witness root: the same entry on both sides. -/
def optxRoot (r : Root) (hy : ∃ X, Γ.wit (.root r) = some X) {ψ : WFF σ (Γ.openW (.root r)) d}
    (ih : LeibAt (hs.openAt _ _) ψ) : LeibAt hs (.optx (.root r) hy ψ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R =>
    match hX : Γ.layers.wit (.root r) with
    | none => False.elim (hy.elim fun X hX' => by
        rw [(Ctx.wit_iff.mp hX').2] at hX; cases hX)
    | some X =>
        have hyl : (VarSymb.root r).layer = Γ.focus := hy.elim fun _ h => (Ctx.wit_iff.mp h).1
        have hXΓ : Γ.wit (.root r) = some X := Ctx.wit_iff.mpr ⟨hyl, hX⟩
        have heq : θ₁.at (.root r) = θ₂.at (.root r) := R.wroot r X hX
        match he : θ₁.at (.root r) with
        | .ren z => witSame hs hy ih hf hθ₁ hθ₂ hw ht hin R hX hyl he (heq.symm.trans he) rfl
        | .body z Δ₀ U b =>
            witSame hs hy ih hf hθ₁ hθ₂ hw ht hin R hX hyl he (heq.symm.trans he) rfl
        | .tm Δ₀ U b =>
            have he₂ := heq.symm.trans he
            have hθ₁' := hθ₁.ctxOpenVal hf hXΓ (by
              have := hθ₁.fitsW_wit hf hXΓ; rw [he] at this ⊢; exact this)
            have hθ₂' := hθ₂.ctxOpenVal hf hXΓ (by
              have := hθ₂.fitsW_wit hf hXΓ; rw [he₂] at this ⊢; exact this)
            have eq₁ := WFF.subst_optx_val θ₁ hf hθ₁ hs hw.1 _ hy ψ hθ₁' ⟨_, _, _, he⟩
            have eq₂ := WFF.subst_optx_val θ₂ hf hθ₂ hs hw.1 _ hy ψ hθ₂' ⟨_, _, _, he₂⟩
            have p := ih θ₁ θ₂ Δ hf hθ₁' hθ₂' hw ht E hin
              (R.openAt hθ₁ (Stack.Le.refl _) (fun _ h => h) hyl hX (EqFact.refl heq))
            (Proof.cast (by rw [eq₁, eq₂]) p.1, Proof.cast (by rw [eq₁, eq₂]) p.2)
        | .absent =>
            have eq₁ := WFF.subst_optx_absent θ₁ hf hθ₁ hs hw.1 _ hy ψ he
            have eq₂ := WFF.subst_optx_absent θ₂ hf hθ₂ hs hw.1 _ hy ψ (heq.symm.trans he)
            (Proof.cast (by rw [eq₁, eq₂]) (.imp_intro (φ := .bot) hyp0),
              Proof.cast (by rw [eq₁, eq₂]) (.imp_intro (φ := .bot) hyp0))
        | .hide => False.elim (by
            have := hθ₁.fitsW_wit hf hXΓ; rw [he] at this; exact this)

/-- `◇⁰_z ⊤` from `◇⁰_z φ`. -/
def optxTop {Δ : Ctx} {H : List (Hyp σ)} {z : VarSymb} {hz : ∃ X, Δ.wit z = some X}
    {φ : WFF σ (Δ.openW z) 0} (p : Proof σ Δ H (.optx z hz φ)) :
    Proof σ Δ H (.optx z hz .top) :=
  .optx_elim p (Proof.optxIn (φ := .top) (Δ.le_openW z) hz (Δ.isOpened_openW_self z)
    (Ctx.Le.refl _) .top_intro)

/-- ⭐`◇⁰` at a possible object's content: the two images opened at once, their contents `≡`. -/
def optxDia {w : VarSymb} {A : VarType} (hwA : Γ.layers.ref w = some (.VTypeDia A))
    (hX : Γ.layers.wit (.step w .dia) = some A)
    (hy : ∃ X, Γ.wit (.step w .dia) = some X) {ψ : WFF σ (Γ.openW (.step w .dia)) d}
    (ih : LeibAt (hs.openAt _ _) ψ) : LeibAt hs (.optx (.step w .dia) hy ψ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw ht E hin R =>
    have hyl : (VarSymb.step w .dia).layer = Γ.focus := hy.elim fun _ h => (Ctx.wit_iff.mp h).1
    have hXΓ : Γ.wit (.step w .dia) = some A := Ctx.wit_iff.mpr ⟨hyl, hX⟩
    have hj : Δ.focus = w.layer.toNat + 1 := by
      have h0 := Stack.ref_rt_layer hwA
      have h1 : w.layer + 1 = Γ.focus := by
        rw [VarSymb.layer_step] at hyl; exact hyl
      omega
    have hf₁ := (hθ₁.fits w).1 _ hwA
    have hf₂ := (hθ₂.fits w).1 _ hwA
    have w₁ := hf₁.wIdx_dia
    have w₂ := hf₂.wIdx_dia
    have g₁ : ((θ₁.at w).proj .dia).FitsW Δ.layers Δ.focus A := hθ₁.fitsW_wit hf hXΓ
    have g₂ : ((θ₂.at w).proj .dia).FitsW Δ.layers Δ.focus A := hθ₂.fitsW_wit hf hXΓ
    have hz₁ : ∃ Z, Δ.wit (.step (θ₁.at w).dIdx .dia) = some Z := by
      have := g₁.wit_wIdx w₁.2
      rw [w₁.1] at this
      exact this.2.imp fun _ h => Ctx.wit_iff.mpr ⟨this.1, h⟩
    have hz₂ : ∃ Z, Δ.wit (.step (θ₂.at w).dIdx .dia) = some Z := by
      have := g₂.wit_wIdx w₂.2
      rw [w₂.1] at this
      exact this.2.imp fun _ h => Ctx.wit_iff.mpr ⟨this.1, h⟩
    have hz₂' : ∃ Z, (Δ.openW (.step (θ₁.at w).dIdx .dia)).wit (.step (θ₂.at w).dIdx .dia) =
        some Z := hz₂.imp fun _ h => (Δ.le_openW _).witF h
    have l₁ := (Δ.openW (.step (θ₁.at w).dIdx .dia)).le_openW (.step (θ₂.at w).dIdx .dia)
    have l₂ := Δ.le_open₂' (.step (θ₁.at w).dIdx .dia) (.step (θ₂.at w).dIdx .dia)
    have l := Δ.le_open₂ (.step (θ₁.at w).dIdx .dia) (.step (θ₂.at w).dIdx .dia)
    have k₁ : ((θ₁.at w).proj .dia).Fits (Δ.open₂ (.step (θ₁.at w).dIdx .dia)
        (.step (θ₂.at w).dIdx .dia)).layers Δ.focus A := by
      have := g₁.fits_openAt w₁.2 Δ.wf
      rw [w₁.1] at this
      exact this.mono (l₁.layers.leTo _)
    have k₂ : ((θ₂.at w).proj .dia).Fits (Δ.open₂ (.step (θ₁.at w).dIdx .dia)
        (.step (θ₂.at w).dIdx .dia)).layers Δ.focus A := by
      have := g₂.fits_openAt w₂.2 Δ.wf
      rw [w₂.1] at this
      exact this.mono (l₂.layers.leTo _)
    have P := diaFact (addrFact hθ₁ hθ₂ R w _ hwA) hf₁ hf₂ Δ hj hin (Stack.Le.refl _) hz₁ hz₂ hz₂'
      k₁ k₂
    have hθ₁' : θ₁.Ok (Γ.openW (.step w .dia)).layers
        (Δ.openW (.step (θ₁.at w).dIdx .dia)).layers := by
      have := hθ₁.ctxOpenW hf hXΓ w₁.2
      rwa [show (θ₁.at (.step w .dia)).wIdx = _ from w₁.1] at this
    have hθ₂' : θ₂.Ok (Γ.openW (.step w .dia)).layers
        (Δ.openW (.step (θ₂.at w).dIdx .dia)).layers := by
      have := hθ₂.ctxOpenW hf hXΓ w₂.2
      rwa [show (θ₂.at (.step w .dia)).wIdx = _ from w₂.1] at this
    have eq₁ := WFF.subst_optx_wit θ₁ hf hθ₁ hs hw.1 _ hy ψ hz₁ hθ₁' hf₁.proj_dia_shape
    have eq₂ := WFF.subst_optx_wit θ₂ hf hθ₂ hs hw.1 _ hy ψ hz₂ hθ₂' hf₂.proj_dia_shape
    have hθ₁'' := hθ₁'.target l₁.layers (Stack.length_modifyAt _ _ _)
    have hθ₂'' := hθ₂'.target l₂.layers (by rw [← hθ₂'.length, hθ₁''.length])
    have hw' : (Δ.open₂ (.step (θ₁.at w).dIdx .dia) (.step (θ₂.at w).dIdx .dia)).Wf :=
      (hw.openW hz₁).openW hz₂'
    have ht' : (Δ.open₂ (.step (θ₁.at w).dIdx .dia) (.step (θ₂.at w).dIdx .dia)).Top :=
      (ht.modifyFocus _).modifyFocus _
    have hl : (Δ.open₂ (.step (θ₁.at w).dIdx .dia) (.step (θ₂.at w).dIdx .dia)).layers.length =
        Γ.focus + 1 := by rw [← ht', hf]; rfl
    have Fy : EqFact (⟨Δ.open₂ (.step (θ₁.at w).dIdx .dia) (.step (θ₂.at w).dIdx .dia),
          WFF.eqH A (((θ₁.at w).proj .dia).toTerm _ A k₁)
            (((θ₂.at w).proj .dia).toTerm _ A k₂)⟩ :: E)
        (Δ.open₂ (.step (θ₁.at w).dIdx .dia) (.step (θ₂.at w).dIdx .dia)).layers Γ.focus A
        (θ₁.at (.step w .dia)) (θ₂.at (.step w .dia)) :=
      EqFact.ofHyp (Δ₀ := Δ.open₂ (.step (θ₁.at w).dIdx .dia) (.step (θ₂.at w).dIdx .dia))
        hf.symm (Nat.le_of_eq hl) (by rw [← hl, List.take_length]; exact Stack.Le.refl _) k₁ k₂
        List.mem_cons_self
    have p := ih θ₁ θ₂ (Δ.open₂ (.step (θ₁.at w).dIdx .dia) (.step (θ₂.at w).dIdx .dia)) hf
      hθ₁'' hθ₂'' hw' ht' _
      ((hin.mono l.layers).cons (Stack.Le.refl _))
      (R.openAt hθ₁ l.layers (fun _ h => List.mem_cons_of_mem _ h) hyl hX Fy)
    have m₁ := WFF.mono_subst ψ θ₁ l₁ hf hθ₁' (hs.openAt _ _) (hw.1.openAt _ _) hf hθ₁'' hw'.1
    have m₂ := WFF.mono_subst ψ θ₂ l₂ hf hθ₂' (hs.openAt _ _) (hw.1.openAt _ _) hf hθ₂'' hw'.1
    have o₂ := (Δ.openW (.step (θ₁.at w).dIdx .dia)).isOpened_openW_self
      (.step (θ₂.at w).dIdx .dia)
    have o₁ := l₁.layers.isOpened (Δ.isOpened_openW_self (.step (θ₁.at w).dIdx .dia))
    have hm : ∀ {a b c : Hyp σ}, c ∈ a :: b :: c :: E :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    (Proof.cast (by rw [eq₁, eq₂]) (.imp_intro (.optx_elim
        (.imp_elim (Proof.lift P) (.or_intro1 _ (optxTop hyp0)))
        (.optx_elim hyp0 (Proof.cast (WFF.mono_mono _ _ _).symm (Proof.optxIn l hz₂ o₂ l₂
          (Proof.cast m₂.symm (.imp_elim (Proof.addHyps p.1 Hyp.sub3)
            (Proof.cast m₁ (Proof.optxOut l o₁ l₁ (.ax hm l)))))))))),
      Proof.cast (by rw [eq₁, eq₂]) (.imp_intro (.optx_elim
        (.imp_elim (Proof.lift P) (.or_intro2 _ (optxTop hyp0)))
        (.optx_elim hyp0 (Proof.cast (WFF.mono_mono _ _ _).symm (Proof.optxIn l hz₁ o₁ l₁
          (Proof.cast m₁.symm (.imp_elim (Proof.addHyps p.2 Hyp.sub3)
            (Proof.cast m₂ (Proof.optxOut l o₂ l₂ (.ax hm l)))))))))))

/-- `◇⁰` at a step: under K's edges, a possible object's content. -/
def optxStep (w : VarSymb) (s : Step) (hy : ∃ X, Γ.wit (.step w s) = some X)
    {ψ : WFF σ (Γ.openW (.step w s)) d} (ih : LeibAt (hs.openAt _ _) ψ) :
    LeibAt hs (.optx (.step w s) hy ψ) :=
  match hX : Γ.layers.wit (.step w s) with
  | none => False.elim (hy.elim fun X hX' => by
      rw [(Ctx.wit_iff.mp hX').2] at hX; cases hX)
  | some A =>
      if hsd : s = .dia then by
        subst hsd
        exact optxDia hs (by
          obtain ⟨-, -, B, hB, h⟩ := Stack.wit_step_iff.mp hX
          cases h
          exact hB) hX hy ih
      else False.elim (by
        obtain ⟨hc, -, B, -, h⟩ := Stack.wit_step_iff.mp hX
        rcases VarType.step_kEdges h with rfl | rfl | rfl | rfl
        · cases hc
        · cases hc
        · cases hc
        · exact hsd rfl)

/-- ⭐`⇑`: the body restricted to the truncated contexts, the hypotheses of the layer left behind
    dropped. -/
def up (hh : 0 < Γ.focus) {ψ : WFF σ Γ.down d}
    (ih : LeibAt (Γ := Γ.down.trunc) (hs.take _) (WFF.restrict ψ)) : LeibAt hs (.up hh ψ) :=
  fun θ₁ θ₂ Δ hf hθ₁ hθ₂ hw _ E hin R =>
    have hd : Γ.down.focus = Δ.down.focus := by simp only [Ctx.down, hf]
    have ok : ∀ {θ : Subst σ}, θ.Ok Γ.layers Δ.layers →
        θ.Ok Γ.down.trunc.layers Δ.down.trunc.layers := fun {θ} h => by
      change θ.Ok (Γ.layers.take (Γ.down.focus + 1)) (Δ.layers.take (Δ.down.focus + 1))
      rw [hd]
      exact h.take _
    have hw₀ : Δ.down.trunc.Wf := Ctx.Wf.trunc (Δ := Δ.down) hw
    let E₀ := E.filter fun h => decide (h.1.layers.length ≤ Δ.down.focus + 1)
    have hin₀ : HypsIn E₀ Δ.down.trunc.layers := fun h hm => by
      obtain ⟨hm, hl⟩ := List.mem_filter.mp hm
      have := (hin h hm).take (Δ.down.focus + 1)
      rwa [List.take_of_length_le (of_decide_eq_true hl)] at this
    have R₀ : SubstRel E₀ Δ.down.trunc.layers θ₁ θ₂ Γ.down.trunc.layers := by
      change SubstRel E₀ (Δ.layers.take (Δ.down.focus + 1)) θ₁ θ₂
        (Γ.layers.take (Γ.down.focus + 1))
      rw [hd]
      exact R.take _ fun h hm hl => List.mem_filter.mpr ⟨hm, decide_eq_true hl⟩
    have p := ih θ₁ θ₂ Δ.down.trunc hd (ok hθ₁) (ok hθ₂) hw₀ Δ.down.top_trunc E₀ hin₀ R₀
    have m₁ := WFF.subst_mono_both (WFF.restrict ψ) θ₁ Γ.down.trunc_le Δ.down.trunc_le hd (ok hθ₁)
      (hs.take _) hw₀.1 hd hθ₁ hs hw.1
    have m₂ := WFF.subst_mono_both (WFF.restrict ψ) θ₂ Γ.down.trunc_le Δ.down.trunc_le hd (ok hθ₂)
      (hs.take _) hw₀.1 hd hθ₂ hs hw.1
    have sub : ∀ {a : Hyp σ}, ∀ x ∈ E₀, x ∈ a :: E := fun x hx =>
      List.mem_cons_of_mem _ (List.mem_filter.mp hx).1
    have hh' : 0 < Δ.focus := hf ▸ hh
    (.imp_intro (.up_intro hh' (.imp_elim
        (Proof.addHyps (Proof.cast (by
          change WFF.imp _ _ = WFF.imp _ _
          rw [m₁, m₂, WFF.restrict_mono]) (Proof.weakTo Δ.down.trunc_le hin₀ p.1)) sub)
        (.up_elim hh' hyp0))),
      .imp_intro (.up_intro hh' (.imp_elim
        (Proof.addHyps (Proof.cast (by
          change WFF.imp _ _ = WFF.imp _ _
          rw [m₁, m₂, WFF.restrict_mono]) (Proof.weakTo Δ.down.trunc_le hin₀ p.2)) sub)
        (.up_elim hh' hyp0))))

end LeibAt

/-! ## The recursion -/

/-- A formula's size. -/
def WFF.size : {Γ : Ctx} → {d : ℕ} → WFF σ Γ d → ℕ
  | _, _, .atom _ => 0
  | _, _, .eq _ _ => 0
  | _, _, .top => 0
  | _, _, .bot => 0
  | _, _, .and φ ψ => φ.size + ψ.size + 1
  | _, _, .or φ ψ => φ.size + ψ.size + 1
  | _, _, .imp φ ψ => φ.size + ψ.size + 1
  | _, _, .all _ φ => φ.size + 1
  | _, _, .ex _ φ => φ.size + 1
  | _, _, .box φ => φ.size + 1
  | _, _, .optx _ _ φ => φ.size + 1
  | _, _, .up _ φ => φ.size + 1

theorem WFF.size_mono {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    ∀ {Γ' : Ctx} (h : Γ.Le Γ'), (WFF.mono h φ).size = φ.size := by
  induction φ with
  | atom _ => intros; rfl
  | eq _ _ => intros; rfl
  | top => intros; rfl
  | bot => intros; rfl
  | and _ _ ih₁ ih₂ => intros; simp only [WFF.mono, WFF.size, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => intros; simp only [WFF.mono, WFF.size, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => intros; simp only [WFF.mono, WFF.size, ih₁, ih₂]
  | all _ _ ih => intros; simp only [WFF.mono, WFF.size, ih]
  | ex _ _ ih => intros; simp only [WFF.mono, WFF.size, ih]
  | box _ ih => intros; simp only [WFF.mono, WFF.size, ih]
  | optx _ _ _ ih => intros; simp only [WFF.mono, WFF.size, ih]
  | up _ _ ih => intros; simp only [WFF.mono, WFF.size, ih]

theorem WFF.size_restrict [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    (WFF.restrict φ).size = φ.size := by
  rw [← WFF.size_mono (WFF.restrict φ) Γ.trunc_le, WFF.restrict_mono]

/-- ⭐**Leibniz, for substitutions**: related substitutions send a formula to formulas that imply
    each other, both ways. -/
def Proof.leib [ModalSys.KEdges] : {Γ : Ctx} → {d : ℕ} → (hs : Γ.layers.BndBelow d) →
    (φ : WFF σ Γ d) → LeibAt hs φ
  | _, _, hs, .atom ρ => .atom hs ρ
  | _, _, hs, .eq s t => .eq hs s t
  | _, _, hs, .top => .top hs
  | _, _, hs, .bot => .bot hs
  | _, _, hs, .and φ ψ => .and hs (Proof.leib hs φ) (Proof.leib hs ψ)
  | _, _, hs, .or φ ψ => .or hs (Proof.leib hs φ) (Proof.leib hs ψ)
  | _, _, hs, .imp φ ψ => .imp hs (Proof.leib hs φ) (Proof.leib hs ψ)
  | _, _, hs, .all _ φ => .all hs (Proof.leib (hs.bindAt _ _) φ)
  | _, _, hs, .ex _ φ => .ex hs (Proof.leib (hs.bindAt _ _) φ)
  | _, _, hs, .box φ => .box hs (Proof.leib (hs.push _) φ)
  | _, _, hs, .optx (.root r) hy φ => .optxRoot hs r hy (Proof.leib (hs.openAt _ _) φ)
  | _, _, hs, .optx (.step w s) hy φ => .optxStep hs w s hy (Proof.leib (hs.openAt _ _) φ)
  | Γ, _, hs, .up hh φ =>
      .up hs hh (Proof.leib (Γ := Γ.down.trunc) (hs.take _) (WFF.restrict φ))
termination_by _ _ _ φ => φ.size
decreasing_by
  all_goals simp only [WFF.size, WFF.size_restrict]
  all_goals omega

/-! ## ⭐Leibniz -/

/-- A term's entry at its own context is the term. -/
theorem SubE.toTerm_self [ModalSys.KEdges] {Δ : Ctx} {U : VarType} (t : Term σ Δ U) :
    ∀ h : (SubE.tm Δ U t).Fits Δ.layers Δ.focus U, (SubE.tm Δ U t).toTerm Δ U h = t
  | ⟨_, _⟩ => Term.mono_self _ t

/-- ⭐**Leibniz along `≡`**: from `t ≡ s` and `φ[t]`, `φ[s]`, at every type and every judgment
    context.  The implication is proved at the layers up to the focus, then weakened. -/
def Proof.leibniz [ModalSys.KEdges] {Γ : Ctx} (hw : Γ.Wf) {H : List (Hyp σ)} {T : VarType}
    {φ : WFF σ (Γ.bind 0 T) 1} {t s : Term σ Γ T} (hts : Proof σ Γ H (WFF.eqH T t s))
    (hφ : Proof σ Γ H (WFF.inst hw.2 hw.1 φ t)) : Proof σ Γ H (WFF.inst hw.2 hw.1 φ s) :=
  have ok : ∀ u : Term σ Γ T, (Subst.inst Γ.focus 0 (.tm Γ.trunc T u.restrict)).Ok
      (Γ.bind 0 T).layers Γ.layers := fun u =>
    Subst.Ok.inst (Stack.Le.refl _) rfl hw.2 hw.1 Γ.wf ⟨rfl, Γ.trunc_at⟩
  have hs := hw.1.bindAt Γ.focus T
  have f : ∀ u : Term σ Γ T, (SubE.tm Γ.trunc T u.restrict : SubE σ).Fits Γ.trunc.layers
      Γ.trunc.focus T := fun u =>
    ⟨rfl, rfl, by
      change Stack.Le (Γ.layers.take (Γ.focus + 1))
        ((Γ.layers.take (Γ.focus + 1)).take (Γ.focus + 1))
      rw [List.take_take, Nat.min_self]; exact Stack.Le.refl _⟩
  have ft : ∀ u : Term σ Γ T, (SubE.tm Γ.trunc T u.restrict).toTerm Γ.trunc T (f u) = u.restrict :=
    fun u => SubE.toTerm_self u.restrict _
  have R : SubstRel [⟨Γ.trunc, WFF.eqH T t.restrict s.restrict⟩] Γ.trunc.layers
      (Subst.inst Γ.focus 0 (.tm Γ.trunc T t.restrict))
      (Subst.inst Γ.focus 0 (.tm Γ.trunc T s.restrict)) (Γ.bind 0 T).trunc.layers :=
    { decl := fun r U hd =>
        if hr : r = ⟨Γ.focus, .bnd 0⟩ then by
          subst hr
          have hU := (Stack.take_le _ _).decl hd
          rw [Ctx.bind_layers, Stack.decl_bindAt_self Γ.wf] at hU
          cases hU
          simp only [Subst.inst, if_true]
          exact EqFact.ofHyp (Δ₀ := Γ.trunc) rfl (Nat.le_of_eq Γ.top_trunc.symm) (f t).2.2 (f t)
            (f s) (by rw [ft, ft]; exact List.mem_cons_self)
        else EqFact.refl (by simp only [Subst.inst, if_neg hr])
      wroot := fun r X hX => by
        have hr : r ≠ ⟨Γ.focus, .bnd 0⟩ := by
          rintro rfl
          simp [Stack.wit] at hX
        simp only [Subst.inst, if_neg hr]
      opened := fun y X ho _ => EqFact.refl (by
        have ho' := (Stack.take_le _ _).isOpened ho
        rw [Ctx.bind_layers, Stack.isOpened_bindAt] at ho'
        obtain ⟨X', hX'⟩ := hw.2 y ho'
        have hr : y.rt ≠ ⟨Γ.focus, .bnd 0⟩ := fun h => absurd (hw.1.lt_of_wit hX' h) (lt_irrefl 0)
        exact Subst.at_congr y (by simp only [Subst.inst, if_neg hr])) }
  have p := (Proof.leib (Γ := (Γ.bind 0 T).trunc) (hs.take _) (WFF.restrict φ) _ _ Γ.trunc rfl
    ((ok t).take _) ((ok s).take _) hw.trunc Γ.top_trunc _
    (fun h hm => by rw [List.mem_singleton.mp hm]; exact Stack.Le.refl _) R).1
  have q := Proof.weak (H := H) Γ.trunc_le (fun _ h => by cases h) (fun _ h => by cases h)
    (Proof.imp_intro p)
  have m : ∀ u : Term σ Γ T, WFF.mono Γ.trunc_le (WFF.subst
      (Subst.inst Γ.focus 0 (.tm Γ.trunc T u.restrict)) (Γ := (Γ.bind 0 T).trunc) (Δ := Γ.trunc)
      rfl ((ok u).take _) (hs.take _) hw.trunc.1 (WFF.restrict φ)) =
      WFF.inst hw.2 hw.1 φ u := fun u => by
    rw [WFF.subst_mono_both (WFF.restrict φ) _ (Γ.bind 0 T).trunc_le Γ.trunc_le rfl
      ((ok u).take _) (hs.take _) hw.trunc.1 rfl (ok u) hs hw.1, WFF.restrict_mono]
    rfl
  .imp_elim (.imp_elim (Proof.cast (by
    change WFF.imp (WFF.mono _ (WFF.eqH T _ _)) (WFF.imp _ _) = _
    rw [WFF.eqH_mono, Term.restrict_mono, Term.restrict_mono, m t, m s]) q) hts) hφ

end V13
