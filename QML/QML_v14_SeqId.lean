import QML.QML_v14_SeqMap
import QML.QML_v14_Size

/-!
# QML v14 — identity in tree sequents

As V13's `QML_v13_SeqId`.  `ax` closes atoms only; identity for every formula is derived, cut-free,
by recursion on its size (`Der.Raw.idSameD`, an algorithm; plan §8 item 9).  Hypotheses that
read the same have equal readings, so the connectives and `goto` (which act on hypotheses as they
stand) invert a moved formula (read off the other formula's constructor), while `∀`/`∃`, `ν` and
`◇⁰` (which act on readings) take the one hypothesis's reading for the other's.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## A moved formula has its source's top former -/

section inv

variable {Γ Γ' Λ Λ' : Ctx} {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} {A : Γ.Moves ρ Λ ν}
  {B : Γ'.Moves ρ' Λ' ν'}

theorem WFF.sz_heq {Γ Γ' : Ctx} (e : Γ = Γ') {φ : WFF σ Γ} {χ : WFF σ Γ'} (h : HEq φ χ) :
    φ.sz = χ.sz := by
  subst e
  cases h
  rfl

theorem WFF.move_inv_top {χ : WFF σ Γ'} (eΛ : Λ = Λ')
    (h : HEq ((WFF.top : WFF σ Γ).move A) (χ.move B)) : χ = .top := by
  subst eΛ
  replace h := eq_of_heq h
  cases χ <;> first | rfl | cases h

theorem WFF.move_inv_and {a b : WFF σ Γ} {χ : WFF σ Γ'} (eΛ : Λ = Λ')
    (h : HEq ((WFF.and a b).move A) (χ.move B)) :
    ∃ a' b', χ = .and a' b' ∧ HEq (a.move A) (a'.move B) ∧ HEq (b.move A) (b'.move B) := by
  subst eΛ
  replace h := eq_of_heq h
  cases χ <;> try cases h
  case and =>
    rename_i a' b'
    injection h with _ h₁ h₂
    exact ⟨a', b', rfl, heq_of_eq h₁, heq_of_eq h₂⟩

theorem WFF.move_inv_or {a b : WFF σ Γ} {χ : WFF σ Γ'} (eΛ : Λ = Λ')
    (h : HEq ((WFF.or a b).move A) (χ.move B)) :
    ∃ a' b', χ = .or a' b' ∧ HEq (a.move A) (a'.move B) ∧ HEq (b.move A) (b'.move B) := by
  subst eΛ
  replace h := eq_of_heq h
  cases χ <;> try cases h
  case or =>
    rename_i a' b'
    injection h with _ h₁ h₂
    exact ⟨a', b', rfl, heq_of_eq h₁, heq_of_eq h₂⟩

theorem WFF.move_inv_imp {a b : WFF σ Γ} {χ : WFF σ Γ'} (eΛ : Λ = Λ')
    (h : HEq ((WFF.imp a b).move A) (χ.move B)) :
    ∃ a' b', χ = .imp a' b' ∧ HEq (a.move A) (a'.move B) ∧ HEq (b.move A) (b'.move B) := by
  subst eΛ
  replace h := eq_of_heq h
  cases χ <;> try cases h
  case imp =>
    rename_i a' b'
    injection h with _ h₁ h₂
    exact ⟨a', b', rfl, heq_of_eq h₁, heq_of_eq h₂⟩

theorem WFF.move_inv_goto {t : Pos} {ha : Γ.tree.Arrow Γ.focus t} {φ : WFF σ (Γ.goto t ha)}
    {χ : WFF σ Γ'} (eΛ : Λ = Λ') (h : HEq ((WFF.goto t ha φ).move A) (χ.move B)) :
    ∃ t' ha' φ', χ = .goto t' ha' φ' ∧ ρ t = ρ' t' ∧
      HEq (φ.move (A.goto t ha (A.view.focus ▸ A.view.tree.arrow ha)))
        (φ'.move (B.goto t' ha' (B.view.focus ▸ B.view.tree.arrow ha'))) := by
  subst eΛ
  replace h := eq_of_heq h
  cases χ <;> try cases h
  case goto => rename_i t' ha' φ'; injection h with _ h₁ h₂; exact ⟨t', ha', φ', rfl, h₁, h₂⟩

theorem WFF.move_inv_and' {a b : WFF σ Γ} {a' b' : WFF σ Γ'} (eΛ : Λ = Λ')
    (h : HEq ((WFF.and a b).move A) ((WFF.and a' b').move B)) :
    HEq (a.move A) (a'.move B) ∧ HEq (b.move A) (b'.move B) := by
  obtain ⟨_, _, e, ea, eb⟩ := WFF.move_inv_and eΛ h
  cases e
  exact ⟨ea, eb⟩

theorem WFF.move_inv_or' {a b : WFF σ Γ} {a' b' : WFF σ Γ'} (eΛ : Λ = Λ')
    (h : HEq ((WFF.or a b).move A) ((WFF.or a' b').move B)) :
    HEq (a.move A) (a'.move B) ∧ HEq (b.move A) (b'.move B) := by
  obtain ⟨_, _, e, ea, eb⟩ := WFF.move_inv_or eΛ h
  cases e
  exact ⟨ea, eb⟩

theorem WFF.move_inv_imp' {a b : WFF σ Γ} {a' b' : WFF σ Γ'} (eΛ : Λ = Λ')
    (h : HEq ((WFF.imp a b).move A) ((WFF.imp a' b').move B)) :
    HEq (a.move A) (a'.move B) ∧ HEq (b.move A) (b'.move B) := by
  obtain ⟨_, _, e, ea, eb⟩ := WFF.move_inv_imp eΛ h
  cases e
  exact ⟨ea, eb⟩

theorem WFF.move_inv_goto' {t t' : Pos} {ha : Γ.tree.Arrow Γ.focus t}
    {ha' : Γ'.tree.Arrow Γ'.focus t'} {φ : WFF σ (Γ.goto t ha)} {φ' : WFF σ (Γ'.goto t' ha')}
    (eΛ : Λ = Λ') (h : HEq ((WFF.goto t ha φ).move A) ((WFF.goto t' ha' φ').move B)) :
    ρ t = ρ' t' ∧
      HEq (φ.move (A.goto t ha (A.view.focus ▸ A.view.tree.arrow ha)))
        (φ'.move (B.goto t' ha' (B.view.focus ▸ B.view.tree.arrow ha'))) := by
  obtain ⟨_, _, _, e, et, eφ⟩ := WFF.move_inv_goto eΛ h
  cases e
  exact ⟨et, eφ⟩

end inv

/-! ## Readings on a larger tree -/

namespace Hyp

/-- The parts of two equal readings. -/
theorem Same.parts {C Γ Γ' : Ctx} {φ : WFF σ Γ} {χ : WFF σ Γ'} (h : Hyp.Same C ⟨Γ, φ⟩ ⟨Γ', χ⟩) :
    Γ.on C h.hx = Γ'.on C h.hy ∧ HEq (φ.wk (Ctx.inc_on h.hx)) (χ.wk (Ctx.inc_on h.hy)) :=
  Sigma.mk.inj h.eq

/-- Reading a reading on a larger tree. -/
theorem on_on {C D : Ctx} (x : Hyp σ) (hx : x.1.In C) (hCD : C.In D) :
    (x.on C hx).on D (Ctx.In.trans (Ctx.on_in _ _ hx) hCD) = x.on D (hx.trans hCD) :=
  Sigma.ext rfl (heq_of_eq (eq_of_heq (WFF.move_move _ _ _ rfl (fun _ _ => rfl)
    (fun _ _ => rfl) x.2)))

/-- ⭐**Hypotheses that read the same read the same on a larger tree.** -/
theorem Same.mono {C D : Ctx} {x y : Hyp σ} (h : Hyp.Same C x y) (hCD : C.In D) :
    Hyp.Same D x y := by
  refine ⟨h.hx.trans hCD, h.hy.trans hCD, ?_⟩
  have key : ∀ (z w : Hyp σ) (e : z = w) (hz : z.1.In D) (hw : w.1.In D),
      z.on D hz = w.on D hw := by
    intro z w e _ _
    subst e
    rfl
  rw [← on_on x h.hx hCD, ← on_on y h.hy hCD]
  exact key _ _ h.eq _ _

end Hyp

/-! ## Identity -/

namespace Der.Raw

/-- ⭐⭐**Identity, derived**, as an algorithm: hypotheses on both sides that read the same give a
    cut-free derivation, by recursion on the size. -/
def idSameD {k : Bool} : ∀ (n : ℕ) {C : Ctx} {Δ Θ : List (Hyp σ)} {x y : Hyp σ},
    x.2.sz < n → Hyp.Same C x y → x ∈ Δ → y ∈ Θ → Der.Raw σ k C Δ Θ
  | 0, _, _, _, _, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, C, Δ, Θ, ⟨Γ, φ⟩, ⟨Γ', χ⟩, hn, hS, hl, hr => by
      obtain ⟨eΛ, e⟩ := hS.parts
      have hx := hS.hx
      have hy := hS.hy
      dsimp only at hx hy hn
      cases φ with
      | atom r => exact .ax (x := ⟨Γ, .atom r⟩) trivial hl hr hS
      | eq s t => exact .ax (x := ⟨Γ, .eq s t⟩) trivial hl hr hS
      | bot => exact .botL hl
      | top =>
          obtain rfl := WFF.move_inv_top eΛ e
          exact .topR hr
      | and a b =>
          cases χ <;> try (exfalso; obtain ⟨_, _, h, -⟩ := WFF.move_inv_and eΛ e; cases h; done)
          rename_i a' b'
          obtain ⟨ea, eb⟩ := WFF.move_inv_and' eΛ e
          have hsz : a.sz < n ∧ b.sz < n := by
            simp only [WFF.sz] at hn; exact ⟨by omega, by omega⟩
          have d₁ := idSameD (k := k) n (x := ⟨Γ, a⟩) (y := ⟨Γ', a'⟩)
            (Δ := ⟨Γ, a⟩ :: ⟨Γ, b⟩ :: Δ) (Θ := ⟨Γ', a'⟩ :: Θ) hsz.1
            ⟨hS.hx, hS.hy, Sigma.ext eΛ ea⟩ List.mem_cons_self List.mem_cons_self
          have d₂ := idSameD (k := k) n (x := ⟨Γ, b⟩) (y := ⟨Γ', b'⟩)
            (Δ := ⟨Γ, a⟩ :: ⟨Γ, b⟩ :: Δ) (Θ := ⟨Γ', b'⟩ :: Θ) hsz.2
            ⟨hS.hx, hS.hy, Sigma.ext eΛ eb⟩
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          exact .andR hr (.andL hl d₁) (.andL hl d₂)
      | or a b =>
          cases χ <;> try (exfalso; obtain ⟨_, _, h, -⟩ := WFF.move_inv_or eΛ e; cases h; done)
          rename_i a' b'
          obtain ⟨ea, eb⟩ := WFF.move_inv_or' eΛ e
          have hsz : a.sz < n ∧ b.sz < n := by
            simp only [WFF.sz] at hn; exact ⟨by omega, by omega⟩
          have d₁ := idSameD (k := k) n (x := ⟨Γ, a⟩) (y := ⟨Γ', a'⟩)
            (Δ := ⟨Γ, a⟩ :: Δ) (Θ := ⟨Γ', a'⟩ :: ⟨Γ', b'⟩ :: Θ) hsz.1
            ⟨hS.hx, hS.hy, Sigma.ext eΛ ea⟩ List.mem_cons_self List.mem_cons_self
          have d₂ := idSameD (k := k) n (x := ⟨Γ, b⟩) (y := ⟨Γ', b'⟩)
            (Δ := ⟨Γ, b⟩ :: Δ) (Θ := ⟨Γ', a'⟩ :: ⟨Γ', b'⟩ :: Θ) hsz.2
            ⟨hS.hx, hS.hy, Sigma.ext eΛ eb⟩ List.mem_cons_self
            (List.mem_cons_of_mem _ List.mem_cons_self)
          exact .orR hr (.orL hl d₁ d₂)
      | imp a b =>
          cases χ <;> try (exfalso; obtain ⟨_, _, h, -⟩ := WFF.move_inv_imp eΛ e; cases h; done)
          rename_i a' b'
          obtain ⟨ea, eb⟩ := WFF.move_inv_imp' eΛ e
          have hsz : a.sz < n ∧ b.sz < n := by
            simp only [WFF.sz] at hn; exact ⟨by omega, by omega⟩
          have hsz' : a'.sz < n := by
            rw [← WFF.sz_move a' (Ctx.inc_on hS.hy).moves, ← WFF.sz_heq eΛ ea, WFF.sz_move]
            exact hsz.1
          have d₁ := idSameD (k := k) n (x := ⟨Γ', a'⟩) (y := ⟨Γ, a⟩)
            (Δ := ⟨Γ', a'⟩ :: Δ) (Θ := ⟨Γ, a⟩ :: ⟨Γ', b'⟩ :: Θ) hsz'
            (Hyp.Same.symm ⟨hS.hx, hS.hy, Sigma.ext eΛ ea⟩) List.mem_cons_self
            List.mem_cons_self
          have d₂ := idSameD (k := k) n (x := ⟨Γ, b⟩) (y := ⟨Γ', b'⟩)
            (Δ := ⟨Γ, b⟩ :: ⟨Γ', a'⟩ :: Δ) (Θ := ⟨Γ', b'⟩ :: Θ) hsz.2
            ⟨hS.hx, hS.hy, Sigma.ext eΛ eb⟩ List.mem_cons_self List.mem_cons_self
          exact .impR hr (.impL (List.mem_cons_of_mem _ hl) d₁ d₂)
      | goto t ha φ =>
          cases χ <;>
            try (exfalso; obtain ⟨_, _, _, h, -⟩ := WFF.move_inv_goto eΛ e; cases h; done)
          rename_i t' ha' φ'
          obtain ⟨et, eφ⟩ := WFF.move_inv_goto' eΛ e
          change t = t' at et
          subst et
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          have d := idSameD (k := k) n (x := ⟨Γ.goto t ha, φ⟩) (y := ⟨Γ'.goto t ha', φ'⟩)
            (Δ := ⟨Γ.goto t ha, φ⟩ :: Δ) (Θ := ⟨Γ'.goto t ha', φ'⟩ :: Θ) hsz
            ⟨⟨hS.hx.tree, hS.hx.sd⟩, ⟨hS.hy.tree, hS.hy.sd⟩, Sigma.ext rfl eφ⟩
            List.mem_cons_self List.mem_cons_self
          exact .gotoR hr (.gotoL hl d)
      | all T hT φ =>
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          have N := (Ctx.inc_on hS.hx).moves
          have hT' := N.wfTy hT
          have hCD : C.In ((Γ.on C hS.hx).addEntry _ hT') :=
            ⟨((Γ.on C hS.hx).inc_addEntry _ hT').tree, ((Γ.on C hS.hx).inc_addEntry _ hT').sd⟩
          have hxD := hS.hx.trans hCD
          have ND := (Ctx.inc_on hxD).moves
          have eq : (φ.move (ND.bind T hT (ND.wfTy hT))).inst
              (Term.freshEta (σ := σ) (Γ.on C hS.hx) _ hT') =
                (φ.move (N.bind T hT hT')).instFresh :=
            (WFF.move_instEta_inst N hT' _ φ).symm.trans
              ((WFF.move_instEta N hT' φ).trans (WFF.instEta_eq_instFresh _))
          have d := idSameD (k := k) n
            (x := ⟨Γ.on _ hxD, (φ.move (ND.bind T hT (ND.wfTy hT))).inst
              (Term.freshEta (σ := σ) (Γ.on C hS.hx) _ hT')⟩)
            (y := ⟨_, (φ.move (N.bind T hT hT')).instFresh⟩)
            (Δ := ⟨Γ.on _ hxD, (φ.move (ND.bind T hT (ND.wfTy hT))).inst
              (Term.freshEta (σ := σ) (Γ.on C hS.hx) _ hT')⟩ :: Δ)
            (Θ := ⟨_, (φ.move (N.bind T hT hT')).instFresh⟩ :: Θ)
            (by rw [WFF.sz_inst, WFF.sz_move]; exact hsz)
            ⟨Ctx.on_in _ _ hxD, Ctx.In.refl _, Sigma.ext rfl (heq_of_eq (by rw [eq]))⟩
            List.mem_cons_self List.mem_cons_self
          exact .allR hr hS.reads (.allL hl (Hyp.reads_on _ hxD) _ d)
      | ex T hT φ =>
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          have N := (Ctx.inc_on hS.hx).moves
          have hT' := N.wfTy hT
          have hCD : C.In ((Γ.on C hS.hx).addEntry _ hT') :=
            ⟨((Γ.on C hS.hx).inc_addEntry _ hT').tree, ((Γ.on C hS.hx).inc_addEntry _ hT').sd⟩
          have hSD := hS.mono hCD
          have hxD := hS.hx.trans hCD
          have ND := (Ctx.inc_on hxD).moves
          have eq : (φ.move (ND.bind T hT (ND.wfTy hT))).inst
              (Term.freshEta (σ := σ) (Γ.on C hS.hx) _ hT') =
                (φ.move (N.bind T hT hT')).instFresh :=
            (WFF.move_instEta_inst N hT' _ φ).symm.trans
              ((WFF.move_instEta N hT' φ).trans (WFF.instEta_eq_instFresh _))
          have d := idSameD (k := k) n
            (x := ⟨_, (φ.move (N.bind T hT hT')).instFresh⟩)
            (y := ⟨Γ.on _ hxD, (φ.move (ND.bind T hT (ND.wfTy hT))).inst
              (Term.freshEta (σ := σ) (Γ.on C hS.hx) _ hT')⟩)
            (Δ := ⟨_, (φ.move (N.bind T hT hT')).instFresh⟩ :: Δ)
            (Θ := ⟨Γ.on _ hxD, (φ.move (ND.bind T hT (ND.wfTy hT))).inst
              (Term.freshEta (σ := σ) (Γ.on C hS.hx) _ hT')⟩ :: Θ)
            (by rw [WFF.sz_instFresh, WFF.sz_move]; exact hsz)
            ⟨Ctx.In.refl _, Ctx.on_in _ _ hxD, Sigma.ext rfl (heq_of_eq (by rw [eq]))⟩
            List.mem_cons_self List.mem_cons_self
          exact .exL hl (Hyp.reads_on _ hS.hx) (.exR hr hSD.reads _ d)
      | nu m hm φ =>
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          have N := (Ctx.inc_on hS.hx).moves
          have hmΛ := N.has hm
          have hCD : C.In ((Γ.on C hS.hx).nu m hmΛ) :=
            ⟨((Γ.on C hS.hx).inc_nu m hmΛ).tree, ((Γ.on C hS.hx).inc_nu m hmΛ).sd⟩
          have hxD := hS.hx.trans hCD
          have ND := (Ctx.inc_on hxD).moves
          have ha := (Γ.on C hS.hx).arrow_nu m hmΛ
          have eq : (φ.move (ND.nu m hm)).move ((Γ.on _ hxD).nuE m (ND.has hm) ha) =
              φ.move (N.nu m hm) := by
            refine eq_of_heq (WFF.move_move _ _ _ rfl (fun p hp => ?_) (fun _ _ => rfl) φ)
            rcases Tree.has_add hp with rfl | hp
            · rw [upd_self, upd_self, upd_self]
            · have h₁ := (Γ.toView.ne_newAt hp m)
              have h₂ := ((Γ.on _ hxD).toView.ne_newAt (hxD.tree.sk.has _ hp) m)
              rw [upd_ne h₁, upd_ne h₁, upd_ne h₂]
          have d := idSameD (k := k) n (x := ⟨_, φ.move (N.nu m hm)⟩) (y := ⟨_, φ.move (N.nu m hm)⟩)
            (Δ := ⟨Γ.on _ hxD, (φ.move (ND.nu m hm)).move
              ((Γ.on _ hxD).nuE m (ND.has hm) ha)⟩ :: Δ)
            (Θ := ⟨_, φ.move (N.nu m hm)⟩ :: Θ)
            (by rw [WFF.sz_move]; exact hsz) (Hyp.Same.refl (Ctx.In.refl _))
            (by rw [← eq]; exact List.mem_cons_self) List.mem_cons_self
          exact .nuR hr hS.reads (.nuL hl (Hyp.reads_on _ hxD) ha d)
      | opn w hw φ =>
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          have N := (Ctx.inc_on hS.hx).moves
          have hw' : ∃ X, (Γ.on C hS.hx).tree.Wit (w.move (fun p => p) (fun r => r.name)) X :=
            hw.elim fun _ hX => ⟨_, N.view.tree.wit hX⟩
          have hCD : C.In ((Γ.on C hS.hx).openW _ hw') :=
            ⟨((Γ.on C hS.hx).inc_openW _ hw').tree, ((Γ.on C hS.hx).inc_openW _ hw').sd⟩
          have hSD := hS.mono hCD
          have hxD := hS.hx.trans hCD
          have ND := (Ctx.inc_on hxD).moves
          have hw'' : ∃ X, (Γ.on _ hxD).tree.Wit (w.move (fun p => p) (fun r => r.name)) X :=
            hw.elim fun _ hX => ⟨_, ND.view.tree.wit hX⟩
          have ho : (Γ.on _ hxD).tree.Opened (w.move (fun p => p) (fun r => r.name)) :=
            hw'.elim fun _ hX => hX.opened_openW
          have hDE := ((Γ.on _ hxD).inc_openW _ hw'').in
          have d := idSameD (k := k) n (x := ⟨_, φ.move (N.openW w hw hw')⟩)
            (y := ⟨_, φ.move (ND.openW w hw hw'')⟩)
            (Δ := ⟨_, φ.move (N.openW w hw hw')⟩ :: Δ)
            (Θ := ⟨_, φ.move (ND.openW w hw hw'')⟩ :: Θ)
            (by rw [WFF.sz_move]; exact hsz)
            ⟨hDE, Ctx.In.refl _, Sigma.ext rfl (heq_of_eq (WFF.move_square φ _ _ _ _
              (fun _ _ => rfl) (fun _ _ => rfl)))⟩
            List.mem_cons_self List.mem_cons_self
          exact .opnL hl (Hyp.reads_on _ hS.hx) (.opnR hr hSD.reads ho d)

/-- Identity at one context, as an algorithm. -/
def axSameD {k : Bool} {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ : WFF σ Γ} (hl : ⟨Γ, φ⟩ ∈ Δ)
    (hr : ⟨Γ, φ⟩ ∈ Θ) (hx : Γ.In C) : Der.Raw σ k C Δ Θ :=
  idSameD _ (Nat.lt_succ_self _) (Hyp.Same.refl hx) hl hr

/-- Identity, derived (`idSameD`). -/
theorem idSame {k : Bool} (n : ℕ) {C : Ctx} {Δ Θ : List (Hyp σ)} {x y : Hyp σ}
    (hn : x.2.sz < n) (hS : Hyp.Same C x y) (hl : x ∈ Δ) (hr : y ∈ Θ) :
    Nonempty (Der.Raw σ k C Δ Θ) :=
  ⟨idSameD n hn hS hl hr⟩

/-- Identity, at one context. -/
theorem axSame {k : Bool} {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ : WFF σ Γ} (hl : ⟨Γ, φ⟩ ∈ Δ)
    (hr : ⟨Γ, φ⟩ ∈ Θ) (hx : Γ.In C) : Nonempty (Der.Raw σ k C Δ Θ) :=
  ⟨axSameD hl hr hx⟩

end Der.Raw

end V14
