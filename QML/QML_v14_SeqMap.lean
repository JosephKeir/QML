import QML.QML_v14_SeqND
import QML.QML_v14_MoveSubst
import QML.QML_v14_DecEq

/-!
# QML v14 — tree sequents along maps of trees

As V13's `QML_v13_SeqMap`, without routes.  ⭐A derivation of `C ⊢ Δ ⇒ Θ` carries along any map of
trees `C → C'` (`Der.Raw.map`): each hypothesis goes to its **image**, the formula moved into a
context
at the image place (`Hyp.Moved`); the branches and roots the derivation creates go to new ones of
the image, so the map grows as the derivation does.  A reading on the tree goes to a reading at the
image place (`Hyp.Reads.image`): readings are places of the tree, and the image of a place is the
image tree at the image focus (`Ctx.place`).  The map is an algorithm (`Der.Raw.mapHD`, plan §8
item 9): the images of the hypotheses are given as data (`Hyps.MovedD`); `Der.Raw.map` is its
relational form, whose images are only known to exist (`Hyps.Moved.nonempty`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Maps of contexts -/

/-- A move agreeing with another on the tree. -/
theorem Tree.Moves.congr_pos {ρ ρ' : Pos → Pos} {ν : Root → Name} {L L' : Tree} {bd : ℕ}
    (h : Tree.Moves ρ L L' ν) (hg : L.Good bd) (e : ∀ q, L.Has q → ρ q = ρ' q) :
    Tree.Moves ρ' L L' ν := by
  refine ⟨fun q ℓ hq => ?_, fun q b hq hb => ?_, h.bnd⟩
  · obtain ⟨ℓ', hℓ', hm⟩ := h.layer q ℓ hq
    rw [← e q ⟨ℓ, hq⟩]
    exact ⟨ℓ', hℓ', Tree.Moves.layer_congr (ρ := ρ) (ν := ν) hg e hq hm⟩
  · rw [← e q hq, ← e _ hb]
    exact h.up q b hq hb

/-- Moving composes. -/
theorem Ctx.Moves.comp {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} {Γ Γ' Γ'' : Ctx}
    (h : Γ.Moves ρ Γ' ν) (h' : Γ'.Moves ρ' Γ'' ν') :
    Γ.Moves (fun p => ρ' (ρ p)) Γ'' (fun r => ν' ⟨ρ r.pos, ν r⟩) :=
  ⟨⟨by rw [h'.focus, h.focus], h.tree.comp h'.tree⟩, h.sd.trans h'.sd⟩

theorem Ctx.Moves.wfTy {ρ : Pos → Pos} {ν : Root → Name} {Γ Γ' : Ctx} (h : Γ.Moves ρ Γ' ν)
    {T : V14.Ty} (hT : Γ.WfTy T) : Γ'.WfTy (T.move ρ ν) := by
  have := hT.move h.tree Γ.good Γ'.good Γ.here
  rw [← h.focus] at this
  exact this

/-- ⭐**Two routes of moves agree** when their composites do. -/
theorem WFF.move_square {Γ Γ₁ Γ₂ Γ' : Ctx} (φ : WFF σ Γ) {ρ₁ ρ₂ ρ₃ ρ₄ : Pos → Pos}
    {ν₁ ν₂ ν₃ ν₄ : Root → Name} (h₁ : Γ.Moves ρ₁ Γ₁ ν₁) (h₂ : Γ₁.Moves ρ₂ Γ' ν₂)
    (h₃ : Γ.Moves ρ₃ Γ₂ ν₃) (h₄ : Γ₂.Moves ρ₄ Γ' ν₄)
    (e : ∀ p, Γ.tree.Has p → ρ₂ (ρ₁ p) = ρ₄ (ρ₃ p))
    (en : ∀ r, Γ.tree.HasRoot r → ν₂ ⟨ρ₁ r.pos, ν₁ r⟩ = ν₄ ⟨ρ₃ r.pos, ν₃ r⟩) :
    WFF.move h₂ (WFF.move h₁ φ) = WFF.move h₄ (WFF.move h₃ φ) :=
  eq_of_heq ((WFF.move_move h₁ h₂ (h₁.comp h₂) rfl (fun _ _ => rfl) (fun _ _ => rfl) φ).trans
    (WFF.move_move h₃ h₄ (h₁.comp h₂) rfl (fun p hp => (e p hp).symm)
      (fun r hr => (en r hr).symm) φ).symm)

/-- A move depends only on where the tree's positions and roots go. -/
theorem WFF.move_congr' {Γ Γ' : Ctx} {ρ ρ' : Pos → Pos} {ν ν' : Root → Name}
    (N : Γ.Moves ρ Γ' ν) (N' : Γ.Moves ρ' Γ' ν') (e : ∀ p, Γ.tree.Has p → ρ p = ρ' p)
    (en : ∀ r, Γ.tree.HasRoot r → ν r = ν' r) (φ : WFF σ Γ) : φ.move N = φ.move N' :=
  eq_of_heq ((WFF.move_fix (Ctx.Inc.refl Γ').moves rfl (fun _ _ => rfl) (φ.move N)).symm.trans
    (WFF.move_move N (Ctx.Inc.refl Γ').moves N' rfl e en φ))

/-! ## The injectivity laws along a map -/

/-- Bodies at `ν`'s new branches of equal places, sent to the same `l`. -/
theorem WFF.move_nuE_heq {Γ : Ctx} {m m' : Pos} (e : m = m') {hm : Γ.tree.Has m}
    {hm' : Γ.tree.Has m'} {l : Pos} (ha : Γ.tree.Arrow m l) (ha' : Γ.tree.Arrow m' l)
    {A : WFF σ (Γ.nu m hm)} {B : WFF σ (Γ.nu m' hm')} (h : HEq A B) :
    A.move (Γ.nuE m hm ha) = B.move (Γ.nuE m' hm' ha') := by
  subst e; cases h; rfl

/-- From `ν(goto c (a → b))` equal to another such, the places and the `goto`s of the
    consequents. -/
theorem WFF.nu_goto_imp_heq {Γ : Ctx} {m m' : Pos} {hm : Γ.tree.Has m} {hm' : Γ.tree.Has m'}
    {c c' : Pos} {hc : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus c}
    {hc' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus c'}
    {a b : WFF σ ((Γ.nu m hm).goto c hc)} {a' b' : WFF σ ((Γ.nu m' hm').goto c' hc')}
    (h : WFF.nu m hm (.goto c hc (.imp a b)) = WFF.nu m' hm' (.goto c' hc' (.imp a' b'))) :
    m = m' ∧ HEq (WFF.goto (Γ := Γ.nu m hm) c hc b) (WFF.goto (Γ := Γ.nu m' hm') c' hc' b') := by
  obtain ⟨rfl, h₂⟩ := WFF.nu.inj h
  obtain ⟨rfl, h₃⟩ := WFF.goto.inj (eq_of_heq h₂)
  obtain ⟨-, rfl⟩ := WFF.imp.inj (eq_of_heq h₃)
  exact ⟨rfl, HEq.rfl⟩

/-- Bodies at `ν`'s new branches of equal places, sent to the same `ν_t`'s by the lift. -/
theorem WFF.move_liftE_heq {Γ : Ctx} {m m' : Pos} (e : m = m') {hm : Γ.tree.Has m}
    {hm' : Γ.tree.Has m'} {t : Pos} {ht : Γ.tree.Has t}
    (ha : (Γ.nu t ht).tree.Arrow m (Γ.newAt t)) (ha' : (Γ.nu t ht).tree.Arrow m' (Γ.newAt t))
    {A : WFF σ (Γ.nu m hm)} {B : WFF σ (Γ.nu m' hm')} (h : HEq A B) :
    A.move (Γ.liftE m hm ht ha) = B.move (Γ.liftE m' hm' ht ha') := by
  subst e; cases h; rfl

/-- ⭐**A lift law's premise along a map**: the body's image, taken at the image of `t`. -/
theorem WFF.liftPre_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {k : Kind} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t) (hl' : Γ'.tree.LiftK k Γ'.focus (ρ t))
    {ψ : WFF σ (Γ.nu Γ.focus Γ.here)} {ψ' : WFF σ (Γ'.nu Γ'.focus Γ'.here)}
    (hb : HEq (ψ.move (N.nu Γ.focus Γ.here)) ψ') :
    (WFF.nu t hl.has (ψ.move (Γ.liftE Γ.focus Γ.here hl.has (Γ.liftArrow hl)))).move N =
      WFF.nu (ρ t) hl'.has (ψ'.move (Γ'.liftE Γ'.focus Γ'.here hl'.has (Γ'.liftArrow hl'))) := by
  have em : ρ Γ.focus = Γ'.focus := N.focus.symm
  have ha'' : (Γ'.nu (ρ t) hl'.has).tree.Arrow (ρ Γ.focus) (Γ'.newAt (ρ t)) := by
    rw [em]; exact Γ'.liftArrow hl'
  have ep : ∀ q, (Γ.nu Γ.focus Γ.here).tree.Has q →
      upd ρ (Γ.newAt t) (Γ'.newAt (ρ t)) (upd (fun p => p) (Γ.newAt Γ.focus) (Γ.newAt t) q) =
        upd (fun p => p) (Γ'.newAt (ρ Γ.focus)) (Γ'.newAt (ρ t))
          (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) q) := fun q hq => by
    by_cases hq' : q = Γ.newAt Γ.focus
    · subst hq'
      simp only [upd_self]
    · have hq₀ : Γ.tree.Has q := (Tree.has_add hq).resolve_left hq'
      rw [upd_ne hq', upd_ne hq', upd_ne (Γ.ne_newAt hq₀ t),
        upd_ne (Γ'.ne_newAt (N.has hq₀) (ρ Γ.focus))]
  have en : ∀ r, (Γ.nu Γ.focus Γ.here).tree.HasRoot r →
      ν ⟨upd (fun p => p) (Γ.newAt Γ.focus) (Γ.newAt t) r.pos, r.name⟩ = ν r := fun r hr => by
    rw [upd_ne (Γ.ne_newAt (Tree.hasRoot_add hr).has Γ.focus)]
  change WFF.nu (ρ t) (N.has hl.has) ((ψ.move _).move (N.nu t hl.has)) = _
  rw [WFF.move_square _ (Γ.liftE Γ.focus Γ.here hl.has (Γ.liftArrow hl)) (N.nu t hl.has)
    (N.nu Γ.focus Γ.here) (Γ'.liftE (ρ Γ.focus) (N.has Γ.here) hl'.has ha'') ep en,
    WFF.move_liftE_heq em ha'' (Γ'.liftArrow hl') hb]

/-- The onto laws' shape, congruent in its types and terms. -/
theorem WFF.all_ex_eqH_congr {Γ : Ctx} {T T' U U' : Ty} (eT : T = T') (eU : U = U')
    {hT : Γ.WfTy T} {hT' : Γ.WfTy T'} {hU : (Γ.bind T hT).WfTy U}
    {hU' : (Γ.bind T' hT').WfTy U'} {a b : Term σ ((Γ.bind T hT).bind U hU) T}
    {a' b' : Term σ ((Γ.bind T' hT').bind U' hU') T'} (ha : HEq a a') (hb : HEq b b') :
    WFF.all T hT (.ex U hU (WFF.eqH T a b)) = WFF.all T' hT' (.ex U' hU' (WFF.eqH T' a' b')) := by
  subst eT eU
  cases ha
  cases hb
  rfl

/-- Moving an η-expansion, its typings read along the move. -/
theorem Term.move_eta' {T : Ty} {V V' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : V.MovesT ρ V' ν) (w : Addr) (hw : V.Ty w T) (hT : V.tree.WfTy V.focus T) :
    HEq (Term.move M (Term.eta (σ := σ) T w hw hT))
      (Term.eta (σ := σ) (T.move ρ ν) (w.move ρ ν) (M.ty hw) (M.wfTy hT)) :=
  Term.move_eta T M w hw hT _ _

/-- An η-expansion under two binders, congruent in the first binder's type and the address. -/
theorem Term.eta_bind₂_heq {Γ : Ctx} {T T' U : Ty} (eT : T = T') {hT : Γ.WfTy T}
    {hT' : Γ.WfTy T'} {hU : (Γ.bind T hT).WfTy U}
    {hU' : (Γ.bind T' hT').WfTy U} {w w' : Addr} (ew : w = w')
    {hw : ((Γ.bind T hT).bind U hU).Ty w T}
    {hX : ((Γ.bind T hT).bind U hU).tree.WfTy ((Γ.bind T hT).bind U hU).focus T}
    {hw' : ((Γ.bind T' hT').bind U hU').Ty w' T'}
    {hX' : ((Γ.bind T' hT').bind U hU').tree.WfTy ((Γ.bind T' hT').bind U hU').focus T'} :
    HEq (Term.eta (σ := σ) T w hw hX) (Term.eta (σ := σ) T' w' hw' hX') := by
  subst eT ew
  rfl

/-- ⭐**The box onto law along a map**: the moved type, at the image of `t`. -/
theorem WFF.ontoBox_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {B : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (B.inst 0 t))
    (hB : Γ.WfTy (.nu B)) (ha' : Γ'.tree.Arrow Γ'.focus (ρ t))
    (hT' : Γ'.WfTy ((B.move ρ ν).inst 0 (ρ t)))
    (hB' : Γ'.WfTy (.nu (B.move ρ ν))) :
    (WFF.ontoBox (σ := σ) Γ ha hT hB).move N = WFF.ontoBox Γ' ha' hT' hB' := by
  have eT := Ty.inst_move ρ ν 0 t B
  have ef : ρ Γ.focus = Γ'.focus := N.focus.symm
  have esd : Γ.sd = Γ'.sd := N.sd
  unfold WFF.ontoBox
  simp only [WFF.move, WFF.eqH_move]
  refine WFF.all_ex_eqH_congr eT rfl ?_ ?_
  · refine (Term.move_eta' _ _ _ _).trans
      (Term.eta_bind₂_heq eT ?_)
    simp only [Addr.move, Step.move, ef, N.tree.bnd, Ctx.sd_bind, esd, Ctx.slotO]
  · refine (Term.move_eta' _ _ _ _).trans
      (Term.eta_bind₂_heq eT ?_)
    simp only [Addr.move, ef, N.tree.bnd, esd]

/-- An η-expansion, congruent in its type and address. -/
theorem Term.eta_heq' {V : Ctx} {T T' : Ty} (eT : T = T') {w w' : Addr} (ew : w = w')
    {hw : V.Ty w T} {hX : V.tree.WfTy V.focus T} {hw' : V.Ty w' T'}
    {hX' : V.tree.WfTy V.focus T'} :
    HEq (Term.eta (σ := σ) T w hw hX) (Term.eta (σ := σ) T' w' hw' hX') := by
  subst eT ew
  rfl

/-- The box injectivity law's shape, congruent in its value type and terms. -/
theorem WFF.all_all_imp_eqH_congr {Γ : Ctx} {T X X' : Ty} (eX : X = X')
    {hT : Γ.WfTy T} {hU : (Γ.bind T hT).WfTy T}
    {a b : Term σ ((Γ.bind T hT).bind T hU) X}
    {a' b' : Term σ ((Γ.bind T hT).bind T hU) X'}
    {c d c' d' : Term σ ((Γ.bind T hT).bind T hU) T}
    (ha : HEq a a') (hb : HEq b b') (hc : c = c') (hd : d = d') :
    WFF.all T hT (.all T hU (.imp (WFF.eqH X a b) (WFF.eqH T c d))) =
      WFF.all T hT (.all T hU (.imp (WFF.eqH X' a' b') (WFF.eqH T c' d'))) := by
  subst eX hc hd
  cases ha
  cases hb
  rfl

/-- ⭐**The box injectivity law along a map**: the moved type, at the image of `t`. -/
theorem WFF.injBox_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {B : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hT : Γ.WfTy (B.inst 0 t))
    (hB : Γ.WfTy (.nu B)) (ha' : Γ'.tree.Arrow Γ'.focus (ρ t))
    (hT' : Γ'.WfTy ((B.move ρ ν).inst 0 (ρ t)))
    (hB' : Γ'.WfTy (.nu (B.move ρ ν))) :
    (WFF.injBox (σ := σ) Γ ha hT hB).move N = WFF.injBox Γ' ha' hT' hB' := by
  have eT := Ty.inst_move ρ ν 0 t B
  have ef : ρ Γ.focus = Γ'.focus := N.focus.symm
  have esd : Γ.sd = Γ'.sd := N.sd
  unfold WFF.injBox
  simp only [WFF.move, WFF.eqH_move]
  refine WFF.all_all_imp_eqH_congr eT ?_ ?_ (eq_of_heq ?_) (eq_of_heq ?_)
  · refine (Term.move_eta' _ _ _ _).trans (Term.eta_heq' eT ?_)
    simp only [Addr.move, Step.move, ef, N.tree.bnd, Ctx.sd_bind, esd, Ctx.slotO]
  · refine (Term.move_eta' _ _ _ _).trans (Term.eta_heq' eT ?_)
    simp only [Addr.move, Step.move, ef, N.tree.bnd, esd]
  · refine (Term.move_eta' _ _ _ _).trans (Term.eta_heq' rfl ?_)
    simp only [Addr.move, ef, N.tree.bnd, Ctx.sd_bind, esd, Ctx.slotO]
  · refine (Term.move_eta' _ _ _ _).trans (Term.eta_heq' rfl ?_)
    simp only [Addr.move, ef, N.tree.bnd, esd]

/-- The dia onto law's body context, in general: two binders, a move to `t`, a content opened. -/
abbrev Ctx.dshape (Γ : Ctx) {T U : V14.Ty} {t : Pos} {y : Addr} (hT : Γ.WfTy T)
    (hU : (Γ.bind T hT).WfTy U)
    (ha : ((Γ.bind T hT).bind U hU).tree.Arrow ((Γ.bind T hT).bind U hU).focus t)
    (hy : ∃ Y, (((Γ.bind T hT).bind U hU).goto t ha).tree.Wit y Y) : Ctx :=
  (((Γ.bind T hT).bind U hU).goto t ha).openW y hy

/-- The dia onto law's shape, congruent in its types, world, content and terms. -/
theorem WFF.dshape_congr {Γ : Ctx} {T T' U U' X X' : Ty} {t t' : Pos} {y y' : Addr}
    (eT : T = T') (eU : U = U') (et : t = t') (ey : y = y') (eX : X = X')
    {hT : Γ.WfTy T} {hT' : Γ.WfTy T'} {hU : (Γ.bind T hT).WfTy U}
    {hU' : (Γ.bind T' hT').WfTy U'}
    {ha : ((Γ.bind T hT).bind U hU).tree.Arrow ((Γ.bind T hT).bind U hU).focus t}
    {ha' : ((Γ.bind T' hT').bind U' hU').tree.Arrow ((Γ.bind T' hT').bind U' hU').focus t'}
    {hy : ∃ Y, (((Γ.bind T hT).bind U hU).goto t ha).tree.Wit y Y}
    {hy' : ∃ Y, (((Γ.bind T' hT').bind U' hU').goto t' ha').tree.Wit y' Y}
    {a b : Term σ (Γ.dshape hT hU ha hy) X}
    {a' b' : Term σ (Γ.dshape hT' hU' ha' hy') X'} (hab : HEq a a') (hbb : HEq b b') :
    WFF.all T hT (.ex U hU (.goto t ha (.opn y hy (WFF.eqH X a b)))) =
      WFF.all T' hT' (.ex U' hU' (.goto t' ha' (.opn y' hy' (WFF.eqH X' a' b')))) := by
  subst eT eU et ey eX
  cases hab
  cases hbb
  rfl

/-- An η-expansion in the dia onto law's body, congruent in everything. -/
theorem Term.eta_dshape_heq {Γ : Ctx} {T T' U U' X X' : Ty} {t t' : Pos} {y y' w w' : Addr}
    (eT : T = T') (eU : U = U') (et : t = t') (ey : y = y') (eX : X = X') (ew : w = w')
    {hT : Γ.WfTy T} {hT' : Γ.WfTy T'} {hU : (Γ.bind T hT).WfTy U}
    {hU' : (Γ.bind T' hT').WfTy U'}
    {ha : ((Γ.bind T hT).bind U hU).tree.Arrow ((Γ.bind T hT).bind U hU).focus t}
    {ha' : ((Γ.bind T' hT').bind U' hU').tree.Arrow ((Γ.bind T' hT').bind U' hU').focus t'}
    {hy : ∃ Y, (((Γ.bind T hT).bind U hU).goto t ha).tree.Wit y Y}
    {hy' : ∃ Y, (((Γ.bind T' hT').bind U' hU').goto t' ha').tree.Wit y' Y}
    {hw : (Γ.dshape hT hU ha hy).Ty w X}
    {hX : (Γ.dshape hT hU ha hy).tree.WfTy (Γ.dshape hT hU ha hy).focus X}
    {hw' : (Γ.dshape hT' hU' ha' hy').Ty w' X'}
    {hX' : (Γ.dshape hT' hU' ha' hy').tree.WfTy (Γ.dshape hT' hU' ha' hy').focus X'} :
    HEq (Term.eta (σ := σ) X w hw hX) (Term.eta (σ := σ) X' w' hw' hX') := by
  subst eT eU et ey eX ew
  rfl

/-- ⭐**The dia onto law along a map**: the moved type, at the image of `t`. -/
theorem WFF.ontoDia_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) (A.inst 0 t))) (hA : Γ.WfTy (.dia A))
    (ha' : Γ'.tree.Arrow Γ'.focus (ρ t))
    (hT' : Γ'.WfTy (.at (.free (ρ t)) ((A.move ρ ν).inst 0 (ρ t))))
    (hA' : Γ'.WfTy (.dia (A.move ρ ν))) :
    (WFF.ontoDia (σ := σ) Γ ha hT hA).move N = WFF.ontoDia Γ' ha' hT' hA' := by
  have eX := Ty.inst_move ρ ν 0 t A
  have eT : (Ty.at (.free t) (A.inst 0 t)).move ρ ν = .at (.free (ρ t)) ((A.move ρ ν).inst 0 (ρ t))
    := by rw [← eX]; rfl
  have ef : ρ Γ.focus = Γ'.focus := N.focus.symm
  have esd : Γ.sd = Γ'.sd := N.sd
  unfold WFF.ontoDia
  simp only [WFF.move, WFF.eqH_move]
  have ey : (Γ.contO hT t).move ρ ν = Γ'.contO hT' (ρ t) := by
    simp only [Addr.move, Step.move, ef, N.tree.bnd, Ctx.sd_bind, esd, Ctx.slotO,
      Ctx.contO]
  refine WFF.dshape_congr eT rfl rfl ey eX ?_ ?_
  · exact (Term.move_eta' _ _ _ _).trans (Term.eta_dshape_heq eT rfl rfl ey eX ey)
  · refine (Term.move_eta' _ _ _ _).trans (Term.eta_dshape_heq eT rfl rfl ey eX ?_)
    simp only [Addr.move, Step.move, ef, N.tree.bnd, esd]

/-- The dia injectivity law's premise context, in general: two binders, a move to `t`, two
    contents opened. -/
abbrev Ctx.ishape (Γ : Ctx) {T : V14.Ty} {t : Pos} {y z : Addr} (hT : Γ.WfTy T)
    (hU : (Γ.bind T hT).WfTy T)
    (ha : ((Γ.bind T hT).bind T hU).tree.Arrow ((Γ.bind T hT).bind T hU).focus t)
    (hy : ∃ Y, (((Γ.bind T hT).bind T hU).goto t ha).tree.Wit y Y)
    (hz : ∃ Z, ((((Γ.bind T hT).bind T hU).goto t ha).openW y hy).tree.Wit z Z) : Ctx :=
  ((((Γ.bind T hT).bind T hU).goto t ha).openW y hy).openW z hz

/-- The dia injectivity law's shape, congruent in its world, contents and terms. -/
theorem WFF.ishape_congr {Γ : Ctx} {T X X' : Ty} {t t' : Pos} {y y' z z' : Addr}
    (eX : X = X') (et : t = t') (ey : y = y') (ez : z = z')
    {hT : Γ.WfTy T} {hU : (Γ.bind T hT).WfTy T}
    {ha : ((Γ.bind T hT).bind T hU).tree.Arrow ((Γ.bind T hT).bind T hU).focus t}
    {ha' : ((Γ.bind T hT).bind T hU).tree.Arrow ((Γ.bind T hT).bind T hU).focus t'}
    {hy : ∃ Y, (((Γ.bind T hT).bind T hU).goto t ha).tree.Wit y Y}
    {hy' : ∃ Y, (((Γ.bind T hT).bind T hU).goto t' ha').tree.Wit y' Y}
    {hz : ∃ Z, ((((Γ.bind T hT).bind T hU).goto t ha).openW y hy).tree.Wit z Z}
    {hz' : ∃ Z, ((((Γ.bind T hT).bind T hU).goto t' ha').openW y' hy').tree.Wit z' Z}
    {a b : Term σ (Γ.ishape hT hU ha hy hz) X}
    {a' b' : Term σ (Γ.ishape hT hU ha' hy' hz') X'}
    {c d c' d' : Term σ ((Γ.bind T hT).bind T hU) T}
    (h₁ : HEq a a') (h₂ : HEq b b') (h₃ : c = c') (h₄ : d = d') :
    WFF.all T hT (.all T hU (.imp (.goto t ha (.opn y hy (.opn z hz (WFF.eqH X a b))))
      (WFF.eqH T c d))) =
    WFF.all T hT (.all T hU (.imp (.goto t' ha' (.opn y' hy' (.opn z' hz' (WFF.eqH X' a' b'))))
      (WFF.eqH T c' d'))) := by
  subst eX et ey ez h₃ h₄
  cases h₁
  cases h₂
  rfl

/-- An η-expansion in the dia injectivity law's premise, congruent in everything. -/
theorem Term.eta_ishape_heq {Γ : Ctx} {T X X' : Ty} {t t' : Pos} {y y' z z' w w' : Addr}
    (eX : X = X') (et : t = t') (ey : y = y') (ez : z = z') (ew : w = w')
    {hT : Γ.WfTy T} {hU : (Γ.bind T hT).WfTy T}
    {ha : ((Γ.bind T hT).bind T hU).tree.Arrow ((Γ.bind T hT).bind T hU).focus t}
    {ha' : ((Γ.bind T hT).bind T hU).tree.Arrow ((Γ.bind T hT).bind T hU).focus t'}
    {hy : ∃ Y, (((Γ.bind T hT).bind T hU).goto t ha).tree.Wit y Y}
    {hy' : ∃ Y, (((Γ.bind T hT).bind T hU).goto t' ha').tree.Wit y' Y}
    {hz : ∃ Z, ((((Γ.bind T hT).bind T hU).goto t ha).openW y hy).tree.Wit z Z}
    {hz' : ∃ Z, ((((Γ.bind T hT).bind T hU).goto t' ha').openW y' hy').tree.Wit z' Z}
    {hw : (Γ.ishape hT hU ha hy hz).Ty w X}
    {hX : (Γ.ishape hT hU ha hy hz).tree.WfTy (Γ.ishape hT hU ha hy hz).focus X}
    {hw' : (Γ.ishape hT hU ha' hy' hz').Ty w' X'}
    {hX' : (Γ.ishape hT hU ha' hy' hz').tree.WfTy (Γ.ishape hT hU ha' hy' hz').focus X'} :
    HEq (Term.eta (σ := σ) X w hw hX) (Term.eta (σ := σ) X' w' hw' hX') := by
  subst eX et ey ez ew
  rfl

/-- ⭐**The dia injectivity law along a map**: the moved type, at the image of `t`. -/
theorem WFF.injDia_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) (A.inst 0 t))) (hA : Γ.WfTy (.dia A))
    (ha' : Γ'.tree.Arrow Γ'.focus (ρ t))
    (hT' : Γ'.WfTy (.at (.free (ρ t)) ((A.move ρ ν).inst 0 (ρ t))))
    (hA' : Γ'.WfTy (.dia (A.move ρ ν))) :
    (WFF.injDia (σ := σ) Γ ha hT hA).move N = WFF.injDia Γ' ha' hT' hA' := by
  have eX := Ty.inst_move ρ ν 0 t A
  have ef : ρ Γ.focus = Γ'.focus := N.focus.symm
  have esd : Γ.sd = Γ'.sd := N.sd
  unfold WFF.injDia
  simp only [WFF.move, WFF.eqH_move]
  have ey : (Γ.contO hA t).move ρ ν = Γ'.contO hA' (ρ t) := by
    simp only [Addr.move, Step.move, ef, N.tree.bnd, Ctx.sd_bind, esd, Ctx.slotO,
      Ctx.contO]
  have ez : (Addr.step Γ.slotN (.dia t)).move ρ ν =
      .step Γ'.slotN (.dia (ρ t)) := by
    simp only [Addr.move, Step.move, ef, N.tree.bnd, esd]
  refine WFF.ishape_congr eX rfl ey ez ?_ ?_ (eq_of_heq ?_) (eq_of_heq ?_)
  · exact (Term.move_eta' _ _ _ _).trans (Term.eta_ishape_heq eX rfl ey ez ey)
  · exact (Term.move_eta' _ _ _ _).trans (Term.eta_ishape_heq eX rfl ey ez ez)
  · refine (Term.move_eta' _ _ _ _).trans (Term.eta_heq' rfl ?_)
    simp only [Addr.move, ef, N.tree.bnd, Ctx.sd_bind, esd, Ctx.slotO]
  · refine (Term.move_eta' _ _ _ _).trans (Term.eta_heq' rfl ?_)
    simp only [Addr.move, ef, N.tree.bnd, esd]

/-- `ν.goto (a ∨ b → c)`'s equations give `ν.goto (a → c)`'s. -/
theorem WFF.nu_goto_imp_or_left {Γ : Ctx} {m m' : Pos} {hm : Γ.tree.Has m}
    {hm' : Γ.tree.Has m'} {c c' : Pos} {hc : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus c}
    {hc' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus c'}
    {a₁ a₂ b : WFF σ ((Γ.nu m hm).goto c hc)} {a₁' a₂' b' : WFF σ ((Γ.nu m' hm').goto c' hc')}
    (h : WFF.nu m hm (.goto c hc (.imp (.or a₁ a₂) b)) =
      WFF.nu m' hm' (.goto c' hc' (.imp (.or a₁' a₂') b'))) :
    WFF.nu m hm (.goto c hc (.imp a₁ b)) = WFF.nu m' hm' (.goto c' hc' (.imp a₁' b')) := by
  obtain ⟨rfl, h₂⟩ := WFF.nu.inj h
  obtain ⟨rfl, h₃⟩ := WFF.goto.inj (eq_of_heq h₂)
  obtain ⟨h₄, rfl⟩ := WFF.imp.inj (eq_of_heq h₃)
  obtain ⟨rfl, -⟩ := WFF.or.inj h₄
  rfl

/-- ⭐**`⊑` along a map.** -/
theorem WFF.leDia_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A : Ty} (t s : Term σ Γ (.dia A)) :
    (WFF.leDia t s).move N = WFF.leDia (Term.move N.toMovesT t) (Term.move N.toMovesT s) := by
  have e : (WFF.eqH (.dia A) t s).move N =
      WFF.eqH (.dia (A.move ρ ν)) (Term.move N.toMovesT t) (Term.move N.toMovesT s) :=
    WFF.eqH_move (.dia A) N t s
  rw [WFF.eqH_dia_both, WFF.eqH_dia_both] at e
  simp only [WFF.box, WFF.move] at e
  unfold WFF.leDia
  simp only [WFF.box, WFF.move]
  exact WFF.nu_goto_imp_or_left e

/-- The dia injectivity law's shape, any conclusion. -/
theorem WFF.ishape_congr' {Γ : Ctx} {T X X' : Ty} {t t' : Pos} {y y' z z' : Addr}
    (eX : X = X') (et : t = t') (ey : y = y') (ez : z = z')
    {hT : Γ.WfTy T} {hU : (Γ.bind T hT).WfTy T}
    {ha : ((Γ.bind T hT).bind T hU).tree.Arrow ((Γ.bind T hT).bind T hU).focus t}
    {ha' : ((Γ.bind T hT).bind T hU).tree.Arrow ((Γ.bind T hT).bind T hU).focus t'}
    {hy : ∃ Y, (((Γ.bind T hT).bind T hU).goto t ha).tree.Wit y Y}
    {hy' : ∃ Y, (((Γ.bind T hT).bind T hU).goto t' ha').tree.Wit y' Y}
    {hz : ∃ Z, ((((Γ.bind T hT).bind T hU).goto t ha).openW y hy).tree.Wit z Z}
    {hz' : ∃ Z, ((((Γ.bind T hT).bind T hU).goto t' ha').openW y' hy').tree.Wit z' Z}
    {a b : Term σ (Γ.ishape hT hU ha hy hz) X}
    {a' b' : Term σ (Γ.ishape hT hU ha' hy' hz') X'}
    {φ φ' : WFF σ ((Γ.bind T hT).bind T hU)}
    (h₁ : HEq a a') (h₂ : HEq b b') (h₃ : φ = φ') :
    WFF.all T hT (.all T hU (.imp (.goto t ha (.opn y hy (.opn z hz (WFF.eqH X a b)))) φ)) =
    WFF.all T hT (.all T hU (.imp (.goto t' ha' (.opn y' hy' (.opn z' hz' (WFF.eqH X' a' b'))))
      φ')) := by
  subst eX et ey ez h₃
  cases h₁
  cases h₂
  rfl

/-- ⭐**The dia gluing law along a map**: the moved type, at the image of `t`. -/
theorem WFF.glueDia_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) (A.inst 0 t))) (hA : Γ.WfTy (.dia A))
    (ha' : Γ'.tree.Arrow Γ'.focus (ρ t))
    (hT' : Γ'.WfTy (.at (.free (ρ t)) ((A.move ρ ν).inst 0 (ρ t))))
    (hA' : Γ'.WfTy (.dia (A.move ρ ν))) :
    (WFF.glueDia (σ := σ) Γ ha hT hA).move N = WFF.glueDia Γ' ha' hT' hA' := by
  have eX := Ty.inst_move ρ ν 0 t A
  have ef : ρ Γ.focus = Γ'.focus := N.focus.symm
  have esd : Γ.sd = Γ'.sd := N.sd
  unfold WFF.glueDia
  simp only [WFF.move, WFF.eqH_move, WFF.leDia_move]
  have ey : (Γ.contO hA t).move ρ ν = Γ'.contO hA' (ρ t) := by
    simp only [Addr.move, Step.move, ef, N.tree.bnd, Ctx.sd_bind, esd, Ctx.slotO,
      Ctx.contO]
  have ez : (Addr.step Γ.slotN (.dia t)).move ρ ν =
      .step Γ'.slotN (.dia (ρ t)) := by
    simp only [Addr.move, Step.move, ef, N.tree.bnd, esd]
  refine WFF.ishape_congr' eX rfl ey ez ?_ ?_ ?_
  · exact (Term.move_eta' _ _ _ _).trans (Term.eta_ishape_heq eX rfl ey ez ey)
  · exact (Term.move_eta' _ _ _ _).trans (Term.eta_ishape_heq eX rfl ey ez ez)
  · congr 1
    congr 1 <;> congr 1
    all_goals refine eq_of_heq ((Term.move_eta' _ _ _ _).trans (Term.eta_heq' rfl ?_))
    all_goals simp only [Addr.move, ef, N.tree.bnd, Ctx.sd_bind, esd, Ctx.slotO, Ctx.slotC]

/-- `ν.goto (a ∨ b → c)`'s equations give `ν.goto a`'s. -/
theorem WFF.nu_goto_imp_or_left_left {Γ : Ctx} {m m' : Pos} {hm : Γ.tree.Has m}
    {hm' : Γ.tree.Has m'} {c c' : Pos} {hc : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus c}
    {hc' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus c'}
    {a₁ a₂ b : WFF σ ((Γ.nu m hm).goto c hc)} {a₁' a₂' b' : WFF σ ((Γ.nu m' hm').goto c' hc')}
    (h : WFF.nu m hm (.goto c hc (.imp (.or a₁ a₂) b)) =
      WFF.nu m' hm' (.goto c' hc' (.imp (.or a₁' a₂') b'))) :
    WFF.nu m hm (.goto c hc a₁) = WFF.nu m' hm' (.goto c' hc' a₁') := by
  obtain ⟨rfl, h₂⟩ := WFF.nu.inj h
  obtain ⟨rfl, h₃⟩ := WFF.goto.inj (eq_of_heq h₂)
  obtain ⟨h₄, -⟩ := WFF.imp.inj (eq_of_heq h₃)
  obtain ⟨rfl, -⟩ := WFF.or.inj h₄
  rfl

/-- `ν.goto a`, `ν.goto b` and `ν.goto d`'s equations give `ν.goto (a ∧ b → d)`'s. -/
theorem WFF.nu_goto_imp_and {Γ : Ctx} {m m' : Pos} {hm : Γ.tree.Has m}
    {hm' : Γ.tree.Has m'} {c c' : Pos} {hc : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus c}
    {hc' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus c'}
    {a b d : WFF σ ((Γ.nu m hm).goto c hc)} {a' b' d' : WFF σ ((Γ.nu m' hm').goto c' hc')}
    (h₁ : WFF.nu m hm (.goto c hc a) = WFF.nu m' hm' (.goto c' hc' a'))
    (h₂ : WFF.nu m hm (.goto c hc b) = WFF.nu m' hm' (.goto c' hc' b'))
    (h₃ : WFF.nu m hm (.goto c hc d) = WFF.nu m' hm' (.goto c' hc' d')) :
    WFF.nu m hm (.goto c hc (.imp (.and a b) d)) =
      WFF.nu m' hm' (.goto c' hc' (.imp (.and a' b') d')) := by
  obtain ⟨rfl, k₁⟩ := WFF.nu.inj h₁
  obtain ⟨rfl, k₁⟩ := WFF.goto.inj (eq_of_heq k₁)
  obtain ⟨-, k₂⟩ := WFF.nu.inj h₂
  obtain ⟨-, k₂⟩ := WFF.goto.inj (eq_of_heq k₂)
  obtain ⟨-, k₃⟩ := WFF.nu.inj h₃
  obtain ⟨-, k₃⟩ := WFF.goto.inj (eq_of_heq k₃)
  cases eq_of_heq k₁
  cases eq_of_heq k₂
  cases eq_of_heq k₃
  rfl

/-- A possible object's presence at every successor, along a map. -/
theorem WFF.presDia_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A : Ty} (t : Term σ Γ (.dia A)) :
    (WFF.box (WFF.presDia t)).move N = WFF.box (WFF.presDia (Term.move N.toMovesT t)) := by
  have e : (WFF.eqH (.dia A) t t).move N =
      WFF.eqH (.dia (A.move ρ ν)) (Term.move N.toMovesT t) (Term.move N.toMovesT t) :=
    WFF.eqH_move (.dia A) N t t
  rw [WFF.eqH_dia_both, WFF.eqH_dia_both] at e
  simp only [WFF.box, WFF.move] at e
  simp only [WFF.box, WFF.move]
  exact WFF.nu_goto_imp_or_left_left e

theorem WFF.boxPres_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A : Ty} (t : Term σ Γ (.dia A)) :
    (WFF.boxPres t).move N = WFF.boxPres (Term.move N.toMovesT t) :=
  WFF.presDia_move N t

/-- ⭐**Presence in a meet, along a map.** -/
theorem WFF.meetDia_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A B C : Ty} (t : Term σ Γ (.dia A)) (s : Term σ Γ (.dia B)) (c : Term σ Γ (.dia C)) :
    (WFF.meetDia t s c).move N =
      WFF.meetDia (Term.move N.toMovesT t) (Term.move N.toMovesT s) (Term.move N.toMovesT c) := by
  have e₁ := WFF.presDia_move N t
  have e₂ := WFF.presDia_move N s
  have e₃ := WFF.presDia_move N c
  simp only [WFF.box, WFF.move] at e₁ e₂ e₃
  unfold WFF.meetDia
  simp only [WFF.box, WFF.move]
  exact WFF.nu_goto_imp_and e₁ e₂ e₃

/-- The pairing law's shape, any conclusion. -/
theorem WFF.pshape_congr {Γ : Ctx} {T U : Ty} {t t' : Pos} {y y' z z' : Addr}
    (et : t = t') (ey : y = y') (ez : z = z')
    {hT : Γ.WfTy T} {hU : (Γ.bind T hT).WfTy U}
    {ha : ((Γ.bind T hT).bind U hU).tree.Arrow ((Γ.bind T hT).bind U hU).focus t}
    {ha' : ((Γ.bind T hT).bind U hU).tree.Arrow ((Γ.bind T hT).bind U hU).focus t'}
    {hy : ∃ Y, (((Γ.bind T hT).bind U hU).goto t ha).tree.Wit y Y}
    {hy' : ∃ Y, (((Γ.bind T hT).bind U hU).goto t' ha').tree.Wit y' Y}
    {hz : ∃ Z, ((((Γ.bind T hT).bind U hU).goto t ha).openW y hy).tree.Wit z Z}
    {hz' : ∃ Z, ((((Γ.bind T hT).bind U hU).goto t' ha').openW y' hy').tree.Wit z' Z}
    {φ φ' : WFF σ ((Γ.bind T hT).bind U hU)} (h : φ = φ') :
    WFF.all T hT (.all U hU (.imp (.goto t ha (.opn y hy (.opn z hz .top))) φ)) =
    WFF.all T hT (.all U hU (.imp (.goto t' ha' (.opn y' hy' (.opn z' hz' .top))) φ')) := by
  subst et ey ez h
  rfl

/-- ⭐**Binary pairing along a map**: the moved types, at the image of `t`. -/
theorem WFF.pairBin_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A B : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hA : Γ.WfTy (.dia A))
    (hB : Γ.WfTy (.dia B)) (ha' : Γ'.tree.Arrow Γ'.focus (ρ t))
    (hA' : Γ'.WfTy (.dia (A.move ρ ν))) (hB' : Γ'.WfTy (.dia (B.move ρ ν))) :
    (WFF.pairBin (σ := σ) Γ ha hA hB).move N = WFF.pairBin Γ' ha' hA' hB' := by
  have ef : ρ Γ.focus = Γ'.focus := N.focus.symm
  have esd : Γ.sd = Γ'.sd := N.sd
  unfold WFF.pairBin
  simp only [WFF.move, WFF.leDia_move, WFF.meetDia_move, Term.diaFst_move, Term.diaSnd_move]
  have ey : (Γ.contO hA t).move ρ ν = Γ'.contO hA' (ρ t) := by
    simp only [Addr.move, Step.move, ef, N.tree.bnd, Ctx.sd_bind, esd, Ctx.slotO,
      Ctx.contO]
  have ez : (Addr.step Γ.slotN (.dia t)).move ρ ν =
      .step Γ'.slotN (.dia (ρ t)) := by
    simp only [Addr.move, Step.move, ef, N.tree.bnd, esd]
  refine WFF.pshape_congr rfl ey ez ?_
  congr 1
  congr 1 <;> congr 1
  all_goals try refine congrArg₂ WFF.leDia ?_ ?_
  all_goals first
    | refine congrArg Term.diaFst (eq_of_heq ((Term.move_eta' _ _ _ _).trans
        (Term.eta_heq' rfl ?_)))
    | refine congrArg Term.diaSnd (eq_of_heq ((Term.move_eta' _ _ _ _).trans
        (Term.eta_heq' rfl ?_)))
    | refine eq_of_heq ((Term.move_eta' _ _ _ _).trans (Term.eta_heq' rfl ?_))
  all_goals simp only [Addr.move, ef, N.tree.bnd, Ctx.sd_bind, esd, Ctx.slotO, Ctx.slotC]

/-- ⭐**Nullary pairing along a map.** -/
theorem WFF.pairNull_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν) :
    (WFF.pairNull (σ := σ) Γ).move N = WFF.pairNull Γ' := by
  have ef : ρ Γ.focus = Γ'.focus := N.focus.symm
  have esd : Γ.sd = Γ'.sd := N.sd
  unfold WFF.pairNull
  simp only [WFF.move, WFF.boxPres_move]
  congr 1
  congr 1
  refine eq_of_heq ((Term.move_eta' _ _ _ _).trans (Term.eta_heq' rfl ?_))
  simp only [Addr.move, ef, N.tree.bnd, esd]

/-- ⭐**The pairing law along a map.** -/
theorem WFF.pairDia_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A B : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hA : Γ.WfTy (.dia A))
    (hB : Γ.WfTy (.dia B)) (ha' : Γ'.tree.Arrow Γ'.focus (ρ t))
    (hA' : Γ'.WfTy (.dia (A.move ρ ν))) (hB' : Γ'.WfTy (.dia (B.move ρ ν))) :
    (WFF.pairDia (σ := σ) Γ ha hA hB).move N = WFF.pairDia Γ' ha' hA' hB' := by
  unfold WFF.pairDia
  simp only [WFF.move]
  rw [WFF.pairBin_move N ha hA hB ha' hA' hB', WFF.pairNull_move]

/-- Extension's body context, in general: `ν_m`, a move to `c`, a content opened. -/
abbrev Ctx.eshape (Δ : Ctx) {m c : Pos} {y : Addr} (hm : Δ.tree.Has m)
    (hc : (Δ.nu m hm).tree.Arrow (Δ.nu m hm).focus c)
    (hy : ∃ Y, ((Δ.nu m hm).goto c hc).tree.Wit y Y) : Ctx :=
  ((Δ.nu m hm).goto c hc).openW y hy

/-- Extension's body, congruent in its world, content and terms. -/
theorem WFF.eshape_congr {Δ : Ctx} {m m' c c' : Pos} {y y' : Addr} {X X' : Ty}
    (em : m = m') (ec : c = c') (ey : y = y') (eX : X = X')
    {hm : Δ.tree.Has m} {hm' : Δ.tree.Has m'}
    {hc : (Δ.nu m hm).tree.Arrow (Δ.nu m hm).focus c}
    {hc' : (Δ.nu m' hm').tree.Arrow (Δ.nu m' hm').focus c'}
    {hy₁ hy : ∃ Y, ((Δ.nu m hm).goto c hc).tree.Wit y Y}
    {hy₁' hy' : ∃ Y, ((Δ.nu m' hm').goto c' hc').tree.Wit y' Y}
    {a b : Term σ (Δ.eshape hm hc hy) X} {a' b' : Term σ (Δ.eshape hm' hc' hy') X'}
    (ha : HEq a a') (hb : HEq b b') :
    WFF.nu m hm (.goto c hc (.imp (.opn y hy₁ .top) (.opn y hy (WFF.eqH X a b)))) =
      WFF.nu m' hm' (.goto c' hc' (.imp (.opn y' hy₁' .top) (.opn y' hy' (WFF.eqH X' a' b')))) := by
  subst em ec ey eX
  cases ha
  cases hb
  rfl

/-- An η-expansion in extension's body, congruent in everything. -/
theorem Term.eta_eshape_heq {Δ : Ctx} {m m' c c' : Pos} {y y' w w' : Addr} {X X' : Ty}
    (em : m = m') (ec : c = c') (ey : y = y') (eX : X = X') (ew : w = w')
    {hm : Δ.tree.Has m} {hm' : Δ.tree.Has m'}
    {hc : (Δ.nu m hm).tree.Arrow (Δ.nu m hm).focus c}
    {hc' : (Δ.nu m' hm').tree.Arrow (Δ.nu m' hm').focus c'}
    {hy : ∃ Y, ((Δ.nu m hm).goto c hc).tree.Wit y Y}
    {hy' : ∃ Y, ((Δ.nu m' hm').goto c' hc').tree.Wit y' Y}
    {hw : (Δ.eshape hm hc hy).Ty w X}
    {hX : (Δ.eshape hm hc hy).tree.WfTy (Δ.eshape hm hc hy).focus X}
    {hw' : (Δ.eshape hm' hc' hy').Ty w' X'}
    {hX' : (Δ.eshape hm' hc' hy').tree.WfTy (Δ.eshape hm' hc' hy').focus X'} :
    HEq (Term.eta (σ := σ) X w hw hX) (Term.eta (σ := σ) X' w' hw' hX') := by
  subst em ec ey eX ew
  rfl

/-- ⭐**`n` extends `p`, along a map.** -/
theorem WFF.extLe_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A : Ty} (hA : Γ.WfTy (.dia A)) (hA' : Γ'.WfTy (.dia (A.move ρ ν)))
    (N₂ : (Γ.extCtx hA).Moves ρ (Γ'.extCtx hA') ν) :
    (WFF.extLe (σ := σ) Γ hA).move N₂ = WFF.extLe Γ' hA' := by
  have ef : ρ Γ.focus = Γ'.focus := N.focus.symm
  have esd : Γ.sd = Γ'.sd := N.sd
  set c := (Γ.extCtx hA).newAt Γ.focus with hc
  set c' := (Γ'.extCtx hA').newAt (ρ Γ.focus) with hc'
  have hne : Γ.focus ≠ c := (Γ.extCtx hA).ne_newAt (Γ.extCtx hA).here Γ.focus
  have ec : upd ρ c c' c = (Γ'.extCtx hA').newAt Γ'.focus := by rw [upd_self, hc', ef]
  have ey : ((Γ.extCtx hA).cont Γ.slotN).move (upd ρ c c') ν = (Γ'.extCtx hA').cont Γ'.slotN := by
    simp only [Ctx.cont, Addr.move, Step.move, upd_ne hne, ef, N.tree.bnd, esd, hc']
    erw [upd_self]
    rfl
  have ew : (Γ.extVal hA).move (upd ρ c c') ν = Γ'.extVal hA' := by
    simp only [Ctx.extVal, Addr.move, Step.move, upd_ne hne, ef, N.tree.bnd, esd,
      Ctx.sd_bind, Ctx.slotO, hc']
    erw [upd_self]
  have hS : A.Supp (Γ.extCtx hA).tree.Has (Γ.extCtx hA).tree.HasRoot 1 :=
    (hA.mono (Γ.le_bind₂ hA (Γ.wfTy_boxT hA))).supp (Γ.extCtx hA).good (Γ.extCtx hA).here
  have eX : (A.inst 0 c).move (upd ρ c c') ν = (A.move ρ ν).inst 0 ((Γ'.extCtx hA').newAt Γ'.focus)
      := by
    rw [Ty.inst_move, upd_self, hc', ef]
    congr 1
    exact Ty.move_congr (fun q hq => upd_ne ((Γ.extCtx hA).ne_newAt hq Γ.focus))
      (fun r hr => ⟨upd_ne ((Γ.extCtx hA).ne_newAt hr.has Γ.focus), rfl⟩) hS
  unfold WFF.extLe
  simp only [WFF.move, WFF.eqH_move]
  refine WFF.eshape_congr ef ec ey eX ?_ ?_
  · exact (Term.move_eta' _ _ _ _).trans (Term.eta_eshape_heq ef ec ey eX ey)
  · exact (Term.move_eta' _ _ _ _).trans (Term.eta_eshape_heq ef ec ey eX ew)

/-- The extension law's shape, any conclusion. -/
theorem WFF.xshape_congr {Γ : Ctx} {T U : Ty} {t : Pos} {y y' : Addr} (ey : y = y')
    {hT : Γ.WfTy T} {hU : (Γ.bind T hT).WfTy U}
    {ha : (Γ.bind T hT).tree.Arrow (Γ.bind T hT).focus t}
    {hy : ∃ Y, ((Γ.bind T hT).goto t ha).tree.Wit y Y}
    {hy' : ∃ Y, ((Γ.bind T hT).goto t ha).tree.Wit y' Y}
    {φ φ' : WFF σ ((Γ.bind T hT).bind U hU)} (h : φ = φ') :
    WFF.all T hT (.imp (.goto t ha (.opn y hy .top)) (.ex U hU φ)) =
      WFF.all T hT (.imp (.goto t ha (.opn y' hy' .top)) (.ex U hU φ')) := by
  subst ey h
  rfl

/-- ⭐**The extension law along a map**: the moved type, at the image of `t`. -/
theorem WFF.extDia_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A : Ty} {t : Pos} (ha : Γ.tree.Arrow Γ.focus t) (hA : Γ.WfTy (.dia A))
    (ha' : Γ'.tree.Arrow Γ'.focus (ρ t)) (hA' : Γ'.WfTy (.dia (A.move ρ ν))) :
    (WFF.extDia (σ := σ) Γ ha hA).move N = WFF.extDia Γ' ha' hA' := by
  have ef : ρ Γ.focus = Γ'.focus := N.focus.symm
  have esd : Γ.sd = Γ'.sd := N.sd
  unfold WFF.extDia
  simp only [WFF.move]
  have ez : (Addr.step Γ.slotN (.dia t)).move ρ ν = .step Γ'.slotN (.dia (ρ t)) := by
    simp only [Addr.move, Step.move, ef, N.tree.bnd, esd]
  exact WFF.xshape_congr ez (WFF.extLe_move N hA hA' _)

/-- The forward lift law's body context, in general: two binders, `ν_m`, moved to `u`. -/
abbrev Ctx.lshape (Γ : Ctx) {T U : V14.Ty} {m u : Pos} (hT : Γ.WfTy T)
    (hU : (Γ.bind T hT).WfTy U) (hm : ((Γ.bind T hT).bind U hU).tree.Has m)
    (ha : (((Γ.bind T hT).bind U hU).nu m hm).tree.Arrow
      (((Γ.bind T hT).bind U hU).nu m hm).focus u) : Ctx :=
  (((Γ.bind T hT).bind U hU).nu m hm).goto u ha

/-- The forward lift law's shape, congruent in its types, worlds and terms. -/
theorem WFF.lshape_congr {Γ : Ctx} {T T' U U' X X' : Ty} {m m' u u' : Pos}
    (eT : T = T') (eU : U = U') (em : m = m') (eu : u = u') (eX : X = X')
    {hT : Γ.WfTy T} {hT' : Γ.WfTy T'} {hU : (Γ.bind T hT).WfTy U}
    {hU' : (Γ.bind T' hT').WfTy U'} {hm : ((Γ.bind T hT).bind U hU).tree.Has m}
    {hm' : ((Γ.bind T' hT').bind U' hU').tree.Has m'}
    {ha : (((Γ.bind T hT).bind U hU).nu m hm).tree.Arrow
      (((Γ.bind T hT).bind U hU).nu m hm).focus u}
    {ha' : (((Γ.bind T' hT').bind U' hU').nu m' hm').tree.Arrow
      (((Γ.bind T' hT').bind U' hU').nu m' hm').focus u'}
    {a b : Term σ (Γ.lshape hT hU hm ha) X}
    {a' b' : Term σ (Γ.lshape hT' hU' hm' ha') X'} (hab : HEq a a') (hbb : HEq b b') :
    WFF.all T hT (.ex U hU (.nu m hm (.goto u ha (WFF.eqH X a b)))) =
      WFF.all T' hT' (.ex U' hU' (.nu m' hm' (.goto u' ha' (WFF.eqH X' a' b')))) := by
  subst eT eU em eu eX
  cases hab
  cases hbb
  rfl

/-- An η-expansion in the forward lift law's body, congruent in everything. -/
theorem Term.eta_lshape_heq {Γ : Ctx} {T T' U U' X X' : Ty} {m m' u u' : Pos} {w w' : Addr}
    (eT : T = T') (eU : U = U') (em : m = m') (eu : u = u') (eX : X = X') (ew : w = w')
    {hT : Γ.WfTy T} {hT' : Γ.WfTy T'} {hU : (Γ.bind T hT).WfTy U}
    {hU' : (Γ.bind T' hT').WfTy U'} {hm : ((Γ.bind T hT).bind U hU).tree.Has m}
    {hm' : ((Γ.bind T' hT').bind U' hU').tree.Has m'}
    {ha : (((Γ.bind T hT).bind U hU).nu m hm).tree.Arrow
      (((Γ.bind T hT).bind U hU).nu m hm).focus u}
    {ha' : (((Γ.bind T' hT').bind U' hU').nu m' hm').tree.Arrow
      (((Γ.bind T' hT').bind U' hU').nu m' hm').focus u'}
    {hw : (Γ.lshape hT hU hm ha).Ty w X}
    {hX : (Γ.lshape hT hU hm ha).tree.WfTy (Γ.lshape hT hU hm ha).focus X}
    {hw' : (Γ.lshape hT' hU' hm' ha').Ty w' X'}
    {hX' : (Γ.lshape hT' hU' hm' ha').tree.WfTy (Γ.lshape hT' hU' hm' ha').focus X'} :
    HEq (Term.eta (σ := σ) X w hw hX) (Term.eta (σ := σ) X' w' hw' hX') := by
  subst eT eU em eu eX ew
  rfl

/-- ⭐**The forward `□A` lift law along a map**: the moved type, at the image of `t`. -/
theorem WFF.ontoLiftB_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (N : Γ.Moves ρ Γ' ν) {k : Kind} {A : Ty} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) A.boxT)) (hB : Γ.WfTy A.boxT)
    (hl' : Γ'.tree.LiftK k Γ'.focus (ρ t))
    (hT' : Γ'.WfTy (.at (.free (ρ t)) (A.move ρ ν).boxT))
    (hB' : Γ'.WfTy (A.move ρ ν).boxT) :
    (WFF.ontoLiftB (σ := σ) Γ hl hT hB).move N = WFF.ontoLiftB Γ' hl' hT' hB' := by
  have ef : ρ Γ.focus = Γ'.focus := N.focus.symm
  have esd : Γ.sd = Γ'.sd := N.sd
  have hA : A.Supp Γ.tree.Has Γ.tree.HasRoot 1 := (hB.supp Γ.good Γ.here).2
  have hle := Γ.le_bind₂ hT hB
  have hnf : Γ.focus ≠ (Γ.bind₂ hT hB).newAt t :=
    (Γ.bind₂ hT hB).ne_newAt (Γ.bind₂ hT hB).here t
  have hnt : t ≠ (Γ.bind₂ hT hB).newAt t :=
    (Γ.bind₂ hT hB).ne_newAt (Γ.liftK_bind₂ hl hT hB).has t
  have eX : (A.inst 0 ((Γ.bind₂ hT hB).newAt t)).move
      (upd ρ ((Γ.bind₂ hT hB).newAt t) ((Γ'.bind₂ hT' hB').newAt (ρ t))) ν =
      (A.move ρ ν).inst 0 ((Γ'.bind₂ hT' hB').newAt (ρ t)) := by
    rw [Ty.inst_move, upd_self]
    congr 1
    exact Ty.move_congr (fun q hq => upd_ne ((Γ.bind₂ hT hB).ne_newAt (hle.sk.has _ hq) t))
      (fun r hr => ⟨upd_ne ((Γ.bind₂ hT hB).ne_newAt (hle.sk.has _ hr.has) t), rfl⟩) hA
  unfold WFF.ontoLiftB
  simp only [WFF.move, WFF.eqH_move]
  refine WFF.lshape_congr rfl rfl rfl (upd_self _ _ _) eX ?_ ?_
  · refine (Term.move_eta' _ _ _ _).trans (Term.eta_lshape_heq rfl rfl rfl (upd_self _ _ _) eX ?_)
    simp only [Addr.move, Step.move, upd_self, upd_ne hnf, ef, N.tree.bnd,
      Ctx.sd_bind, esd, Ctx.slotO]
    rfl
  · refine (Term.move_eta' _ _ _ _).trans (Term.eta_lshape_heq rfl rfl rfl (upd_self _ _ _) eX ?_)
    simp only [Addr.move, Step.move, upd_self, upd_ne hnf, upd_ne hnt, ef,
      N.tree.bnd, esd]
    rfl

/-- The forward `◇A` lift law's body context: `lshape`, two contents opened. -/
abbrev Ctx.ldshape (Γ : Ctx) {T U : V14.Ty} {m u : Pos} {y₁ y₂ : Addr} (hT : Γ.WfTy T)
    (hU : (Γ.bind T hT).WfTy U) (hm : ((Γ.bind T hT).bind U hU).tree.Has m)
    (ha : (((Γ.bind T hT).bind U hU).nu m hm).tree.Arrow
      (((Γ.bind T hT).bind U hU).nu m hm).focus u)
    (h₁ : ∃ X, (Γ.lshape hT hU hm ha).tree.Wit y₁ X)
    (h₂ : ∃ X, ((Γ.lshape hT hU hm ha).openW y₁ h₁).tree.Wit y₂ X) : Ctx :=
  ((Γ.lshape hT hU hm ha).openW y₁ h₁).openW y₂ h₂

/-- The forward `◇A` lift law's shape, congruent in its types, worlds, contents and terms. -/
theorem WFF.ldshape_congr {Γ : Ctx} {T T' U U' X X' : Ty} {m m' u u' : Pos}
    {y₁ y₁' y₂ y₂' : Addr} (eT : T = T') (eU : U = U') (em : m = m') (eu : u = u')
    (e₁ : y₁ = y₁') (e₂ : y₂ = y₂') (eX : X = X')
    {hT : Γ.WfTy T} {hT' : Γ.WfTy T'} {hU : (Γ.bind T hT).WfTy U}
    {hU' : (Γ.bind T' hT').WfTy U'} {hm : ((Γ.bind T hT).bind U hU).tree.Has m}
    {hm' : ((Γ.bind T' hT').bind U' hU').tree.Has m'}
    {ha : (((Γ.bind T hT).bind U hU).nu m hm).tree.Arrow
      (((Γ.bind T hT).bind U hU).nu m hm).focus u}
    {ha' : (((Γ.bind T' hT').bind U' hU').nu m' hm').tree.Arrow
      (((Γ.bind T' hT').bind U' hU').nu m' hm').focus u'}
    {h₁ : ∃ X, (Γ.lshape hT hU hm ha).tree.Wit y₁ X}
    {h₁' : ∃ X, (Γ.lshape hT' hU' hm' ha').tree.Wit y₁' X}
    {h₂ : ∃ X, (Γ.lshape hT hU hm ha).tree.Wit y₂ X}
    {h₂' : ∃ X, (Γ.lshape hT' hU' hm' ha').tree.Wit y₂' X}
    {h₃ : ∃ X, ((Γ.lshape hT hU hm ha).openW y₁ h₁).tree.Wit y₂ X}
    {h₃' : ∃ X, ((Γ.lshape hT' hU' hm' ha').openW y₁' h₁').tree.Wit y₂' X}
    {a b : Term σ (Γ.ldshape hT hU hm ha h₁ h₃) X}
    {a' b' : Term σ (Γ.ldshape hT' hU' hm' ha' h₁' h₃') X'}
    (hab : HEq a a') (hbb : HEq b b') :
    WFF.all T hT (.ex U hU (.nu m hm (.goto u ha (.imp (.or (.opn y₁ h₁ .top) (.opn y₂ h₂ .top))
      (.opn y₁ h₁ (.opn y₂ h₃ (WFF.eqH X a b))))))) =
    WFF.all T' hT' (.ex U' hU' (.nu m' hm' (.goto u' ha' (.imp
      (.or (.opn y₁' h₁' .top) (.opn y₂' h₂' .top))
      (.opn y₁' h₁' (.opn y₂' h₃' (WFF.eqH X' a' b'))))))) := by
  subst eT eU em eu e₁ e₂ eX
  cases hab
  cases hbb
  rfl

/-- An η-expansion in the forward `◇A` lift law's body, congruent in everything. -/
theorem Term.eta_ldshape_heq {Γ : Ctx} {T T' U U' X X' : Ty} {m m' u u' : Pos}
    {y₁ y₁' y₂ y₂' w w' : Addr} (eT : T = T') (eU : U = U') (em : m = m') (eu : u = u')
    (e₁ : y₁ = y₁') (e₂ : y₂ = y₂') (eX : X = X') (ew : w = w')
    {hT : Γ.WfTy T} {hT' : Γ.WfTy T'} {hU : (Γ.bind T hT).WfTy U}
    {hU' : (Γ.bind T' hT').WfTy U'} {hm : ((Γ.bind T hT).bind U hU).tree.Has m}
    {hm' : ((Γ.bind T' hT').bind U' hU').tree.Has m'}
    {ha : (((Γ.bind T hT).bind U hU).nu m hm).tree.Arrow
      (((Γ.bind T hT).bind U hU).nu m hm).focus u}
    {ha' : (((Γ.bind T' hT').bind U' hU').nu m' hm').tree.Arrow
      (((Γ.bind T' hT').bind U' hU').nu m' hm').focus u'}
    {h₁ : ∃ X, (Γ.lshape hT hU hm ha).tree.Wit y₁ X}
    {h₁' : ∃ X, (Γ.lshape hT' hU' hm' ha').tree.Wit y₁' X}
    {h₃ : ∃ X, ((Γ.lshape hT hU hm ha).openW y₁ h₁).tree.Wit y₂ X}
    {h₃' : ∃ X, ((Γ.lshape hT' hU' hm' ha').openW y₁' h₁').tree.Wit y₂' X}
    {hw : (Γ.ldshape hT hU hm ha h₁ h₃).Ty w X}
    {hX : (Γ.ldshape hT hU hm ha h₁ h₃).tree.WfTy (Γ.ldshape hT hU hm ha h₁ h₃).focus X}
    {hw' : (Γ.ldshape hT' hU' hm' ha' h₁' h₃').Ty w' X'}
    {hX' : (Γ.ldshape hT' hU' hm' ha' h₁' h₃').tree.WfTy
      (Γ.ldshape hT' hU' hm' ha' h₁' h₃').focus X'} :
    HEq (Term.eta (σ := σ) X w hw hX) (Term.eta (σ := σ) X' w' hw' hX') := by
  subst eT eU em eu e₁ e₂ eX ew
  rfl

/-- ⭐**The forward `◇A` lift law along a map**: the moved type, at the image of `t`. -/
theorem WFF.ontoLiftD_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (N : Γ.Moves ρ Γ' ν) {k : Kind} {A : Ty} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) (.dia A))) (hA : Γ.WfTy (.dia A))
    (hl' : Γ'.tree.LiftK k Γ'.focus (ρ t))
    (hT' : Γ'.WfTy (.at (.free (ρ t)) (.dia (A.move ρ ν))))
    (hA' : Γ'.WfTy (.dia (A.move ρ ν))) :
    (WFF.ontoLiftD (σ := σ) Γ hl hT hA).move N = WFF.ontoLiftD Γ' hl' hT' hA' := by
  have ef : ρ Γ.focus = Γ'.focus := N.focus.symm
  have esd : Γ.sd = Γ'.sd := N.sd
  have hA₁ : A.Supp Γ.tree.Has Γ.tree.HasRoot 1 := hA.supp Γ.good Γ.here
  have hle := Γ.le_bind₂ hT hA
  have hnf : Γ.focus ≠ (Γ.bind₂ hT hA).newAt t :=
    (Γ.bind₂ hT hA).ne_newAt (Γ.bind₂ hT hA).here t
  have hnt : t ≠ (Γ.bind₂ hT hA).newAt t :=
    (Γ.bind₂ hT hA).ne_newAt (Γ.liftK_bind₂ hl hT hA).has t
  have eX : (A.inst 0 ((Γ.bind₂ hT hA).newAt t)).move
      (upd ρ ((Γ.bind₂ hT hA).newAt t) ((Γ'.bind₂ hT' hA').newAt (ρ t))) ν =
      (A.move ρ ν).inst 0 ((Γ'.bind₂ hT' hA').newAt (ρ t)) := by
    rw [Ty.inst_move, upd_self]
    congr 1
    exact Ty.move_congr (fun q hq => upd_ne ((Γ.bind₂ hT hA).ne_newAt (hle.sk.has _ hq) t))
      (fun r hr => ⟨upd_ne ((Γ.bind₂ hT hA).ne_newAt (hle.sk.has _ hr.has) t), rfl⟩) hA₁
  have e₁ : (Γ.liftDO hT ((Γ.bind₂ hT hA).newAt t)).move
      (upd ρ ((Γ.bind₂ hT hA).newAt t) ((Γ'.bind₂ hT' hA').newAt (ρ t))) ν =
      Γ'.liftDO hT' ((Γ'.bind₂ hT' hA').newAt (ρ t)) := by
    simp only [Addr.move, Step.move, upd_self, upd_ne hnf, ef, N.tree.bnd,
      Ctx.sd_bind, esd, Ctx.slotO, Ctx.liftDO]
  have e₂ : (Γ.liftDN t ((Γ.bind₂ hT hA).newAt t)).move
      (upd ρ ((Γ.bind₂ hT hA).newAt t) ((Γ'.bind₂ hT' hA').newAt (ρ t))) ν =
      Γ'.liftDN (ρ t) ((Γ'.bind₂ hT' hA').newAt (ρ t)) := by
    simp only [Addr.move, Step.move, upd_self, upd_ne hnf, upd_ne hnt, ef,
      N.tree.bnd, esd, Ctx.liftDN]
  unfold WFF.ontoLiftD
  simp only [WFF.move, WFF.eqH_move]
  refine WFF.ldshape_congr rfl rfl rfl (upd_self _ _ _) e₁ e₂ eX ?_ ?_
  · exact (Term.move_eta' _ _ _ _).trans
      (Term.eta_ldshape_heq rfl rfl rfl (upd_self _ _ _) e₁ e₂ eX e₁)
  · exact (Term.move_eta' _ _ _ _).trans
      (Term.eta_ldshape_heq rfl rfl rfl (upd_self _ _ _) e₁ e₂ eX e₂)

/-- ⭐**The backward `□A` lift law along a map**: the moved type, at the image of `s`. -/
theorem WFF.ontoLiftBE_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (N : Γ.Moves ρ Γ' ν) {k : Kind} {A : Ty} {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus)
    (hT : Γ.WfTy A.boxT) (hU : Γ.WfTy (.at (.free s) A.boxT))
    (hl' : Γ'.tree.LiftK k (ρ s) Γ'.focus) (hT' : Γ'.WfTy (A.move ρ ν).boxT)
    (hU' : Γ'.WfTy (.at (.free (ρ s)) (A.move ρ ν).boxT)) :
    (WFF.ontoLiftBE (σ := σ) Γ hl hT hU).move N = WFF.ontoLiftBE Γ' hl' hT' hU' := by
  have ef : ρ Γ.focus = Γ'.focus := N.focus.symm
  have esd : Γ.sd = Γ'.sd := N.sd
  have hA : A.Supp Γ.tree.Has Γ.tree.HasRoot 1 := (hT.supp Γ.good Γ.here).2
  have hle := Γ.le_bind₂ hT hU
  have hnf : Γ.focus ≠ (Γ.bind₂ hT hU).newAt Γ.focus :=
    (Γ.bind₂ hT hU).ne_newAt (Γ.bind₂ hT hU).here Γ.focus
  have hns : s ≠ (Γ.bind₂ hT hU).newAt Γ.focus :=
    (Γ.bind₂ hT hU).ne_newAt (Γ.liftKE_bind₂ hl hT hU).has₁ Γ.focus
  have eu : upd ρ ((Γ.bind₂ hT hU).newAt Γ.focus) ((Γ'.bind₂ hT' hU').newAt (ρ Γ.focus))
      ((Γ.bind₂ hT hU).newAt Γ.focus) = (Γ'.bind₂ hT' hU').newAt Γ'.focus :=
    (upd_self _ _ _).trans (congrArg (List.cons _) ef)
  have eX : (A.inst 0 ((Γ.bind₂ hT hU).newAt Γ.focus)).move
      (upd ρ ((Γ.bind₂ hT hU).newAt Γ.focus) ((Γ'.bind₂ hT' hU').newAt (ρ Γ.focus))) ν =
      (A.move ρ ν).inst 0 ((Γ'.bind₂ hT' hU').newAt Γ'.focus) := by
    rw [Ty.inst_move, eu]
    congr 1
    exact Ty.move_congr
      (fun q hq => upd_ne ((Γ.bind₂ hT hU).ne_newAt (hle.sk.has _ hq) Γ.focus))
      (fun r hr => ⟨upd_ne ((Γ.bind₂ hT hU).ne_newAt (hle.sk.has _ hr.has) Γ.focus),
        rfl⟩) hA
  unfold WFF.ontoLiftBE
  simp only [WFF.move, WFF.eqH_move]
  refine WFF.lshape_congr rfl rfl ef eu eX ?_ ?_
  · refine (Term.move_eta' _ _ _ _).trans (Term.eta_lshape_heq rfl rfl ef eu eX ?_)
    simp only [Addr.move, Step.move]
    erw [upd_ne hnf, upd_ne hns, upd_self]
    simp only [ef, N.tree.bnd, Ctx.sd_bind, esd, Ctx.slotO]
    erw [ef]
    rfl
  · refine (Term.move_eta' _ _ _ _).trans (Term.eta_lshape_heq rfl rfl ef eu eX ?_)
    simp only [Addr.move, Step.move]
    erw [upd_ne hnf, upd_self]
    simp only [ef, N.tree.bnd, esd]
    erw [ef]
    rfl

/-- ⭐**The backward `◇A` lift law along a map**: the moved type, at the image of `s`. -/
theorem WFF.ontoLiftDE_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (N : Γ.Moves ρ Γ' ν) {k : Kind} {A : Ty} {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus)
    (hT : Γ.WfTy (.dia A)) (hU : Γ.WfTy (.at (.free s) (.dia A)))
    (hl' : Γ'.tree.LiftK k (ρ s) Γ'.focus) (hT' : Γ'.WfTy (.dia (A.move ρ ν)))
    (hU' : Γ'.WfTy (.at (.free (ρ s)) (.dia (A.move ρ ν)))) :
    (WFF.ontoLiftDE (σ := σ) Γ hl hT hU).move N = WFF.ontoLiftDE Γ' hl' hT' hU' := by
  have ef : ρ Γ.focus = Γ'.focus := N.focus.symm
  have esd : Γ.sd = Γ'.sd := N.sd
  have hA : A.Supp Γ.tree.Has Γ.tree.HasRoot 1 := hT.supp Γ.good Γ.here
  have hle := Γ.le_bind₂ hT hU
  have hnf : Γ.focus ≠ (Γ.bind₂ hT hU).newAt Γ.focus :=
    (Γ.bind₂ hT hU).ne_newAt (Γ.bind₂ hT hU).here Γ.focus
  have hns : s ≠ (Γ.bind₂ hT hU).newAt Γ.focus :=
    (Γ.bind₂ hT hU).ne_newAt (Γ.liftKE_bind₂ hl hT hU).has₁ Γ.focus
  have eu : upd ρ ((Γ.bind₂ hT hU).newAt Γ.focus) ((Γ'.bind₂ hT' hU').newAt (ρ Γ.focus))
      ((Γ.bind₂ hT hU).newAt Γ.focus) = (Γ'.bind₂ hT' hU').newAt Γ'.focus :=
    (upd_self _ _ _).trans (congrArg (List.cons _) ef)
  have eX : (A.inst 0 ((Γ.bind₂ hT hU).newAt Γ.focus)).move
      (upd ρ ((Γ.bind₂ hT hU).newAt Γ.focus) ((Γ'.bind₂ hT' hU').newAt (ρ Γ.focus))) ν =
      (A.move ρ ν).inst 0 ((Γ'.bind₂ hT' hU').newAt Γ'.focus) := by
    rw [Ty.inst_move, eu]
    congr 1
    exact Ty.move_congr
      (fun q hq => upd_ne ((Γ.bind₂ hT hU).ne_newAt (hle.sk.has _ hq) Γ.focus))
      (fun r hr => ⟨upd_ne ((Γ.bind₂ hT hU).ne_newAt (hle.sk.has _ hr.has) Γ.focus),
        rfl⟩) hA
  have e₁ : (Γ.liftDOE hT s ((Γ.bind₂ hT hU).newAt Γ.focus)).move
      (upd ρ ((Γ.bind₂ hT hU).newAt Γ.focus) ((Γ'.bind₂ hT' hU').newAt (ρ Γ.focus))) ν =
      Γ'.liftDOE hT' (ρ s) ((Γ'.bind₂ hT' hU').newAt Γ'.focus) := by
    simp only [Addr.move, Step.move, upd_ne hnf, upd_ne hns, ef, N.tree.bnd,
      Ctx.sd_bind, esd, Ctx.slotO, Ctx.liftDOE, upd_self]
  have e₂ : (Γ.liftDNE ((Γ.bind₂ hT hU).newAt Γ.focus)).move
      (upd ρ ((Γ.bind₂ hT hU).newAt Γ.focus) ((Γ'.bind₂ hT' hU').newAt (ρ Γ.focus))) ν =
      Γ'.liftDNE ((Γ'.bind₂ hT' hU').newAt Γ'.focus) := by
    simp only [Addr.move, Step.move, upd_ne hnf, ef, N.tree.bnd, esd,
      Ctx.liftDNE, upd_self]
  unfold WFF.ontoLiftDE
  simp only [WFF.move, WFF.eqH_move]
  refine WFF.ldshape_congr rfl rfl ef eu e₁ e₂ eX ?_ ?_
  · exact (Term.move_eta' _ _ _ _).trans (Term.eta_ldshape_heq rfl rfl ef eu e₁ e₂ eX e₁)
  · exact (Term.move_eta' _ _ _ _).trans (Term.eta_ldshape_heq rfl rfl ef eu e₁ e₂ eX e₂)

/-- Well-formedness in `ν`'s extension, congruent in `ν`'s world. -/
theorem Ctx.wfTy_nu_congr {Γ : Ctx} {m m' : Pos} (e : m = m') {hm : Γ.tree.Has m}
    {hm' : Γ.tree.Has m'} {A : V14.Ty} (h : (Γ.nu m hm).WfTy A) :
    (Γ.nu m' hm').WfTy A := by
  subst e; exact h

/-- ⭐**D's box row along a map**: K's, moved into the image's `ν`. -/
theorem WFF.ontoBoxD_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {B : Ty} (hT : (Γ.nu Γ.focus Γ.here).WfTy (B.inst 0 (Γ.newAt Γ.focus)))
    (hB : (Γ.nu Γ.focus Γ.here).WfTy (.nu B))
    (hT' : (Γ'.nu Γ'.focus Γ'.here).WfTy
      ((B.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν).inst 0 (Γ'.newAt Γ'.focus)))
    (hB' : (Γ'.nu Γ'.focus Γ'.here).WfTy
      (.nu (B.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν))) :
    (WFF.serD Γ (WFF.ontoBox (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hB)).move N =
      WFF.serD Γ' (WFF.ontoBox _ (Γ'.arrow_nu Γ'.focus Γ'.here) hT' hB') := by
  have em : ρ Γ.focus = Γ'.focus := N.focus.symm
  have N' := N.nu Γ.focus Γ.here
  have et : upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus) =
      Γ'.newAt Γ'.focus := by rw [upd_self, em]
  have ha'' : (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).tree.Arrow
      (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).focus
      (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)) := by
    rw [N'.focus]; exact N'.tree.arrow (Γ.arrow_nu Γ.focus Γ.here)
  have hT'' := N'.wfTy hT
  rw [Ty.inst_move] at hT''
  simp only [WFF.serD, WFF.neg, WFF.move]
  rw [WFF.ontoBox_move N' _ hT hB ha'' hT'' (N'.wfTy hB)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_ontoBox_congr em et)

/-- ⭐**D's box injectivity row along a map**: K's, moved into the image's `ν`. -/
theorem WFF.injBoxD_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {B : Ty} (hT : (Γ.nu Γ.focus Γ.here).WfTy (B.inst 0 (Γ.newAt Γ.focus)))
    (hB : (Γ.nu Γ.focus Γ.here).WfTy (.nu B))
    (hT' : (Γ'.nu Γ'.focus Γ'.here).WfTy
      ((B.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν).inst 0 (Γ'.newAt Γ'.focus)))
    (hB' : (Γ'.nu Γ'.focus Γ'.here).WfTy
      (.nu (B.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν))) :
    (WFF.serD Γ (WFF.injBox (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hB)).move N =
      WFF.serD Γ' (WFF.injBox _ (Γ'.arrow_nu Γ'.focus Γ'.here) hT' hB') := by
  have em : ρ Γ.focus = Γ'.focus := N.focus.symm
  have N' := N.nu Γ.focus Γ.here
  have et : upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus) =
      Γ'.newAt Γ'.focus := by rw [upd_self, em]
  have ha'' : (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).tree.Arrow
      (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).focus
      (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)) := by
    rw [N'.focus]; exact N'.tree.arrow (Γ.arrow_nu Γ.focus Γ.here)
  have hT'' := N'.wfTy hT
  rw [Ty.inst_move] at hT''
  simp only [WFF.serD, WFF.neg, WFF.move]
  rw [WFF.injBox_move N' _ hT hB ha'' hT'' (N'.wfTy hB)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_injBox_congr em et)

/-- ⭐**D's dia row along a map**: K's, moved into the image's `ν`. -/
theorem WFF.ontoDiaD_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A : Ty} (hT : (Γ.nu Γ.focus Γ.here).WfTy
      (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
    (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A))
    (hT' : (Γ'.nu Γ'.focus Γ'.here).WfTy (.at (.free (Γ'.newAt Γ'.focus))
      ((A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν).inst 0 (Γ'.newAt Γ'.focus))))
    (hA' : (Γ'.nu Γ'.focus Γ'.here).WfTy
      (.dia (A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν))) :
    (WFF.serD Γ (WFF.ontoDia (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hA)).move N =
      WFF.serD Γ' (WFF.ontoDia _ (Γ'.arrow_nu Γ'.focus Γ'.here) hT' hA') := by
  have em : ρ Γ.focus = Γ'.focus := N.focus.symm
  have N' := N.nu Γ.focus Γ.here
  have et : upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus) =
      Γ'.newAt Γ'.focus := by rw [upd_self, em]
  have ha'' : (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).tree.Arrow
      (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).focus
      (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)) := by
    rw [N'.focus]; exact N'.tree.arrow (Γ.arrow_nu Γ.focus Γ.here)
  have hT'' : (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).WfTy
      (.at (.free (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)))
        ((A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν).inst 0
          (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)))) := by
    rw [← Ty.inst_move]; exact N'.wfTy hT
  simp only [WFF.serD, WFF.neg, WFF.move]
  rw [WFF.ontoDia_move N' _ hT hA ha'' hT'' (N'.wfTy hA)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_ontoDia_congr em et)

/-- ⭐**D's dia injectivity row along a map**: K's, moved into the image's `ν`. -/
theorem WFF.injDiaD_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A : Ty} (hT : (Γ.nu Γ.focus Γ.here).WfTy
      (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
    (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A))
    (hT' : (Γ'.nu Γ'.focus Γ'.here).WfTy (.at (.free (Γ'.newAt Γ'.focus))
      ((A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν).inst 0 (Γ'.newAt Γ'.focus))))
    (hA' : (Γ'.nu Γ'.focus Γ'.here).WfTy
      (.dia (A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν))) :
    (WFF.serD Γ (WFF.injDia (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hA)).move N =
      WFF.serD Γ' (WFF.injDia _ (Γ'.arrow_nu Γ'.focus Γ'.here) hT' hA') := by
  have em : ρ Γ.focus = Γ'.focus := N.focus.symm
  have N' := N.nu Γ.focus Γ.here
  have et : upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus) =
      Γ'.newAt Γ'.focus := by rw [upd_self, em]
  have ha'' : (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).tree.Arrow
      (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).focus
      (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)) := by
    rw [N'.focus]; exact N'.tree.arrow (Γ.arrow_nu Γ.focus Γ.here)
  have hT'' : (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).WfTy
      (.at (.free (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)))
        ((A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν).inst 0
          (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)))) := by
    rw [← Ty.inst_move]; exact N'.wfTy hT
  simp only [WFF.serD, WFF.neg, WFF.move]
  rw [WFF.injDia_move N' _ hT hA ha'' hT'' (N'.wfTy hA)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_injDia_congr em et)

/-- ⭐**D's gluing row along a map**: K's, moved into the image's `ν`. -/
theorem WFF.glueDiaD_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A : Ty} (hT : (Γ.nu Γ.focus Γ.here).WfTy
      (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
    (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A))
    (hT' : (Γ'.nu Γ'.focus Γ'.here).WfTy (.at (.free (Γ'.newAt Γ'.focus))
      ((A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν).inst 0 (Γ'.newAt Γ'.focus))))
    (hA' : (Γ'.nu Γ'.focus Γ'.here).WfTy
      (.dia (A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν))) :
    (WFF.serD Γ (WFF.glueDia (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hT hA)).move N =
      WFF.serD Γ' (WFF.glueDia _ (Γ'.arrow_nu Γ'.focus Γ'.here) hT' hA') := by
  have em : ρ Γ.focus = Γ'.focus := N.focus.symm
  have N' := N.nu Γ.focus Γ.here
  have et : upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus) =
      Γ'.newAt Γ'.focus := by rw [upd_self, em]
  have ha'' : (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).tree.Arrow
      (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).focus
      (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)) := by
    rw [N'.focus]; exact N'.tree.arrow (Γ.arrow_nu Γ.focus Γ.here)
  have hT'' : (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).WfTy
      (.at (.free (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)))
        ((A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν).inst 0
          (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)))) := by
    rw [← Ty.inst_move]; exact N'.wfTy hT
  simp only [WFF.serD, WFF.neg, WFF.move]
  rw [WFF.glueDia_move N' _ hT hA ha'' hT'' (N'.wfTy hA)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_glueDia_congr em et)

/-- ⭐**A lift gluing row along a map**: K's under `ν_q`, moved into the image's `ν_{ρ q}`. -/
theorem WFF.glueDiaL_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {k : Kind} {q : Pos} (hl : Γ.tree.LiftK k Γ.focus q) (hl' : Γ'.tree.LiftK k Γ'.focus (ρ q))
    {A : Ty} (hT : (Γ.nu q hl.has).WfTy (.at (.free (Γ.newAt q)) (A.inst 0 (Γ.newAt q))))
    (hA : (Γ.nu q hl.has).WfTy (.dia A))
    (hT' : (Γ'.nu (ρ q) hl'.has).WfTy (.at (.free (Γ'.newAt (ρ q)))
      ((A.move (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q))) ν).inst 0 (Γ'.newAt (ρ q)))))
    (hA' : (Γ'.nu (ρ q) hl'.has).WfTy (.dia (A.move (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q))) ν))) :
    (WFF.nu q hl.has (WFF.glueDia (σ := σ) _ (Γ.liftArrow hl) hT hA)).move N =
      WFF.nu (ρ q) hl'.has (WFF.glueDia _ (Γ'.liftArrow hl') hT' hA') := by
  have N' := N.nu q hl.has
  have et : upd ρ (Γ.newAt q) (Γ'.newAt (ρ q)) (Γ.newAt q) = Γ'.newAt (ρ q) := upd_self _ _ _
  have ha'' : (Γ'.nu (ρ q) (N.has hl.has)).tree.Arrow (Γ'.nu (ρ q) (N.has hl.has)).focus
      (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q)) (Γ.newAt q)) := by
    rw [N'.focus]; exact N'.tree.arrow (Γ.liftArrow hl)
  have hT'' : (Γ'.nu (ρ q) (N.has hl.has)).WfTy
      (.at (.free (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q)) (Γ.newAt q)))
        ((A.move (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q))) ν).inst 0
          (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q)) (Γ.newAt q)))) := by
    rw [← Ty.inst_move]; exact N'.wfTy hT
  simp only [WFF.move]
  rw [WFF.glueDia_move N' _ hT hA ha'' hT'' (N'.wfTy hA)]
  exact congrArg (WFF.nu _ _) (WFF.glueDia_congr et)

/-- ⭐**D's pairing row along a map**: K's at the new branch, under `¬ν¬`. -/
theorem WFF.pairDiaD_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A B : Ty} (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A))
    (hB : (Γ.nu Γ.focus Γ.here).WfTy (.dia B))
    (hA' : (Γ'.nu Γ'.focus Γ'.here).WfTy
      (.dia (A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν)))
    (hB' : (Γ'.nu Γ'.focus Γ'.here).WfTy
      (.dia (B.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν))) :
    (WFF.serD Γ (WFF.pairDia (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hA hB)).move N =
      WFF.serD Γ' (WFF.pairDia _ (Γ'.arrow_nu Γ'.focus Γ'.here) hA' hB') := by
  have em : ρ Γ.focus = Γ'.focus := N.focus.symm
  have N' := N.nu Γ.focus Γ.here
  have et : upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus) =
      Γ'.newAt Γ'.focus := by rw [upd_self, em]
  have ha'' : (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).tree.Arrow
      (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).focus
      (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)) := by
    rw [N'.focus]; exact N'.tree.arrow (Γ.arrow_nu Γ.focus Γ.here)
  simp only [WFF.serD, WFF.neg, WFF.move]
  rw [WFF.pairDia_move N' _ hA hB ha'' (N'.wfTy hA) (N'.wfTy hB)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_pairDia_congr em et)

/-- ⭐**A lift pairing row along a map**: K's under `ν_q`, moved into the image's `ν_{ρ q}`. -/
theorem WFF.pairDiaL_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {k : Kind} {q : Pos} (hl : Γ.tree.LiftK k Γ.focus q) (hl' : Γ'.tree.LiftK k Γ'.focus (ρ q))
    {A B : Ty} (hA : (Γ.nu q hl.has).WfTy (.dia A)) (hB : (Γ.nu q hl.has).WfTy (.dia B))
    (hA' : (Γ'.nu (ρ q) hl'.has).WfTy (.dia (A.move (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q))) ν)))
    (hB' : (Γ'.nu (ρ q) hl'.has).WfTy (.dia (B.move (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q))) ν))) :
    (WFF.nu q hl.has (WFF.pairDia (σ := σ) _ (Γ.liftArrow hl) hA hB)).move N =
      WFF.nu (ρ q) hl'.has (WFF.pairDia _ (Γ'.liftArrow hl') hA' hB') := by
  have N' := N.nu q hl.has
  have et : upd ρ (Γ.newAt q) (Γ'.newAt (ρ q)) (Γ.newAt q) = Γ'.newAt (ρ q) := upd_self _ _ _
  have ha'' : (Γ'.nu (ρ q) (N.has hl.has)).tree.Arrow (Γ'.nu (ρ q) (N.has hl.has)).focus
      (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q)) (Γ.newAt q)) := by
    rw [N'.focus]; exact N'.tree.arrow (Γ.liftArrow hl)
  simp only [WFF.move]
  rw [WFF.pairDia_move N' _ hA hB ha'' (N'.wfTy hA) (N'.wfTy hB)]
  exact congrArg (WFF.nu _ _) (WFF.pairDia_congr et)

/-- ⭐**D's extension row along a map**: K's at the new branch, under `¬ν¬`. -/
theorem WFF.extDiaD_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {A : Ty} (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A))
    (hA' : (Γ'.nu Γ'.focus Γ'.here).WfTy
      (.dia (A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν))) :
    (WFF.serD Γ (WFF.extDia (σ := σ) _ (Γ.arrow_nu Γ.focus Γ.here) hA)).move N =
      WFF.serD Γ' (WFF.extDia _ (Γ'.arrow_nu Γ'.focus Γ'.here) hA') := by
  have em : ρ Γ.focus = Γ'.focus := N.focus.symm
  have N' := N.nu Γ.focus Γ.here
  have et : upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus) =
      Γ'.newAt Γ'.focus := by rw [upd_self, em]
  have ha'' : (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).tree.Arrow
      (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).focus
      (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)) := by
    rw [N'.focus]; exact N'.tree.arrow (Γ.arrow_nu Γ.focus Γ.here)
  simp only [WFF.serD, WFF.neg, WFF.move]
  rw [WFF.extDia_move N' _ hA ha'' (N'.wfTy hA)]
  exact congrArg (fun x => WFF.imp x .bot) (WFF.nu_extDia_congr em et)

/-- ⭐**A lift extension row along a map**: K's under `ν_q`, moved into the image's `ν_{ρ q}`. -/
theorem WFF.extDiaL_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {k : Kind} {q : Pos} (hl : Γ.tree.LiftK k Γ.focus q) (hl' : Γ'.tree.LiftK k Γ'.focus (ρ q))
    {A : Ty} (hA : (Γ.nu q hl.has).WfTy (.dia A))
    (hA' : (Γ'.nu (ρ q) hl'.has).WfTy (.dia (A.move (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q))) ν))) :
    (WFF.nu q hl.has (WFF.extDia (σ := σ) _ (Γ.liftArrow hl) hA)).move N =
      WFF.nu (ρ q) hl'.has (WFF.extDia _ (Γ'.liftArrow hl') hA') := by
  have N' := N.nu q hl.has
  have et : upd ρ (Γ.newAt q) (Γ'.newAt (ρ q)) (Γ.newAt q) = Γ'.newAt (ρ q) := upd_self _ _ _
  have ha'' : (Γ'.nu (ρ q) (N.has hl.has)).tree.Arrow (Γ'.nu (ρ q) (N.has hl.has)).focus
      (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q)) (Γ.newAt q)) := by
    rw [N'.focus]; exact N'.tree.arrow (Γ.liftArrow hl)
  simp only [WFF.move]
  rw [WFF.extDia_move N' _ hA ha'' (N'.wfTy hA)]
  exact congrArg (WFF.nu _ _) (WFF.extDia_congr et)

/-- ⭐**The injectivity laws carry along maps of trees**: the premise as `νL`'s instance
    (`WFF.move_square`), the conclusion as `≡` (`WFF.eqH_move`). -/
theorem LawInst.move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (N : Γ.Moves ρ Γ' ν)
    {pre post : WFF σ Γ} (h : LawInst Γ pre post) : LawInst Γ' (pre.move N) (post.move N) := by
  cases h with
  | @box k hs t ha B x y =>
    have ha' : Γ'.tree.ArrowK k Γ'.focus (ρ t) := by
      rw [N.focus]; exact N.tree.arrowK ha
    have ha'' : Γ'.tree.Arrow (ρ Γ.focus) (ρ t) := N.tree.arrow ha.arrow
    have e₁ : (WFF.eqH (.nu B) x y).move N =
        WFF.eqH (.nu (B.move ρ ν)) (Term.move N.toMovesT x) (Term.move N.toMovesT y) :=
      WFF.eqH_move (.nu B) N x y
    have e₂ : WFF.nu (ρ Γ.focus) (N.has Γ.here) ((WFF.eqHNu x y).move (N.nu Γ.focus Γ.here)) =
        WFF.nu Γ'.focus Γ'.here (WFF.eqHNu (Term.move N.toMovesT x) (Term.move N.toMovesT y)) := by
      have := e₁
      rw [WFF.eqH_nu, WFF.eqH_nu] at this
      exact this
    injection e₂ with _ em hb
    have ep : ∀ q, (Γ.nu Γ.focus Γ.here).tree.Has q →
        ρ (upd (fun p => p) (Γ.newAt Γ.focus) t q) =
          upd (fun p => p) (Γ'.newAt (ρ Γ.focus)) (ρ t)
            (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) q) := fun q hq => by
      by_cases hq' : q = Γ.newAt Γ.focus
      · rw [hq', upd_self, upd_self, upd_self]
      · have hq₀ : Γ.tree.Has q := (Tree.has_add hq).resolve_left hq'
        rw [upd_ne hq', upd_ne hq', upd_ne (Γ'.ne_newAt (N.has hq₀) (ρ Γ.focus))]
    have en : ∀ r, (Γ.nu Γ.focus Γ.here).tree.HasRoot r →
        ν ⟨upd (fun p => p) (Γ.newAt Γ.focus) t r.pos, r.name⟩ = ν r := fun r hr => by
      rw [upd_ne (Γ.ne_newAt (Tree.hasRoot_add hr).has Γ.focus)]
    have epre : ((WFF.eqHNu x y).move (Γ.nuE Γ.focus Γ.here ha.arrow)).move N =
        (WFF.eqHNu (Term.move N.toMovesT x) (Term.move N.toMovesT y)).move
          (Γ'.nuE Γ'.focus Γ'.here ha'.arrow) := by
      rw [WFF.move_square _ (Γ.nuE Γ.focus Γ.here ha.arrow) N (N.nu Γ.focus Γ.here)
        (Γ'.nuE (ρ Γ.focus) (N.has Γ.here) ha'') ep en]
      exact WFF.move_nuE_heq em ha'' ha'.arrow hb
    rw [epre, e₁]
    exact LawInst.box hs ha' _ _
  | @dia k hs t ha A x y =>
    have ha' : Γ'.tree.ArrowK k Γ'.focus (ρ t) := by
      rw [N.focus]; exact N.tree.arrowK ha
    have ha'' : Γ'.tree.Arrow (ρ Γ.focus) (ρ t) := N.tree.arrow ha.arrow
    have e₁ : (WFF.eqH (.dia A) x y).move N =
        WFF.eqH (.dia (A.move ρ ν)) (Term.move N.toMovesT x) (Term.move N.toMovesT y) :=
      WFF.eqH_move (.dia A) N x y
    have e₂ := e₁
    rw [WFF.eqH_dia_both, WFF.eqH_dia_both] at e₂
    obtain ⟨em, hb⟩ := WFF.nu_goto_imp_heq e₂
    have hb' : HEq ((WFF.goto (Γ.newAt Γ.focus) (Γ.arrow_nu Γ.focus Γ.here)
        (WFF.eqHDiaBoth x y)).move (N.nu Γ.focus Γ.here))
        (WFF.goto _ (Γ'.arrow_nu Γ'.focus Γ'.here)
          (WFF.eqHDiaBoth (Term.move N.toMovesT x) (Term.move N.toMovesT y))) := hb
    have ep : ∀ q, (Γ.nu Γ.focus Γ.here).tree.Has q →
        ρ (upd (fun p => p) (Γ.newAt Γ.focus) t q) =
          upd (fun p => p) (Γ'.newAt (ρ Γ.focus)) (ρ t)
            (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) q) := fun q hq => by
      by_cases hq' : q = Γ.newAt Γ.focus
      · rw [hq', upd_self, upd_self, upd_self]
      · have hq₀ : Γ.tree.Has q := (Tree.has_add hq).resolve_left hq'
        rw [upd_ne hq', upd_ne hq', upd_ne (Γ'.ne_newAt (N.has hq₀) (ρ Γ.focus))]
    have en : ∀ r, (Γ.nu Γ.focus Γ.here).tree.HasRoot r →
        ν ⟨upd (fun p => p) (Γ.newAt Γ.focus) t r.pos, r.name⟩ = ν r := fun r hr => by
      rw [upd_ne (Γ.ne_newAt (Tree.hasRoot_add hr).has Γ.focus)]
    rw [WFF.move_square _ (Γ.nuE Γ.focus Γ.here ha.arrow) N (N.nu Γ.focus Γ.here)
      (Γ'.nuE (ρ Γ.focus) (N.has Γ.here) ha'') ep en, WFF.move_nuE_heq em ha'' ha'.arrow hb', e₁]
    exact LawInst.dia hs ha' _ _
  | @liftB k hs t hl B x y =>
    have hl' : Γ'.tree.LiftK k Γ'.focus (ρ t) := by
      rw [N.focus]; exact N.tree.liftK hl
    have e₁ : (WFF.eqH (.nu B) x y).move N =
        WFF.eqH (.nu (B.move ρ ν)) (Term.move N.toMovesT x) (Term.move N.toMovesT y) :=
      WFF.eqH_move (.nu B) N x y
    have e₂ : WFF.nu (ρ Γ.focus) (N.has Γ.here) ((WFF.eqHNu x y).move (N.nu Γ.focus Γ.here)) =
        WFF.nu Γ'.focus Γ'.here (WFF.eqHNu (Term.move N.toMovesT x) (Term.move N.toMovesT y)) := by
      have := e₁
      rw [WFF.eqH_nu, WFF.eqH_nu] at this
      exact this
    injection e₂ with _ _ hb
    rw [WFF.liftPre_move N hl hl' hb, e₁]
    exact LawInst.liftB hs hl' _ _
  | @liftD k hs t hl A x y =>
    have hl' : Γ'.tree.LiftK k Γ'.focus (ρ t) := by
      rw [N.focus]; exact N.tree.liftK hl
    have e₁ : (WFF.eqH (.dia A) x y).move N =
        WFF.eqH (.dia (A.move ρ ν)) (Term.move N.toMovesT x) (Term.move N.toMovesT y) :=
      WFF.eqH_move (.dia A) N x y
    have e₂ : WFF.nu (ρ Γ.focus) (N.has Γ.here) ((WFF.eqHDiaNu x y).move (N.nu Γ.focus Γ.here)) =
        WFF.nu Γ'.focus Γ'.here
          (WFF.eqHDiaNu (Term.move N.toMovesT x) (Term.move N.toMovesT y)) := by
      have := e₁
      rw [WFF.eqH_dia_nu, WFF.eqH_dia_nu] at this
      exact this
    injection e₂ with _ _ hb
    rw [WFF.liftPre_move N hl hl' hb, e₁]
    exact LawInst.liftD hs hl' _ _
  | @ontoBox k hs t ha B hT hB =>
    have ha' : Γ'.tree.ArrowK k Γ'.focus (ρ t) := by
      rw [N.focus]; exact N.tree.arrowK ha
    have hB' : Γ'.WfTy (.nu (B.move ρ ν)) := N.wfTy hB
    have hT' : Γ'.WfTy ((B.move ρ ν).inst 0 (ρ t)) := by
      rw [← Ty.inst_move]; exact N.wfTy hT
    rw [WFF.ontoBox_move N ha.arrow hT hB ha'.arrow hT' hB']
    exact LawInst.ontoBox hs ha' hT' hB'
  | @ontoDia k hs t ha A hT hA =>
    have ha' : Γ'.tree.ArrowK k Γ'.focus (ρ t) := by
      rw [N.focus]; exact N.tree.arrowK ha
    have hA' : Γ'.WfTy (.dia (A.move ρ ν)) := N.wfTy hA
    have hT' : Γ'.WfTy (.at (.free (ρ t)) ((A.move ρ ν).inst 0 (ρ t))) := by
      rw [← Ty.inst_move]; exact N.wfTy hT
    rw [WFF.ontoDia_move N ha.arrow hT hA ha'.arrow hT' hA']
    exact LawInst.ontoDia hs ha' hT' hA'
  | @ontoBoxD hD hs B hT hB =>
    have N' := N.nu Γ.focus Γ.here
    have et : upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus) =
        Γ'.newAt Γ'.focus := by rw [upd_self, N.focus]
    have hm : ρ Γ.focus = Γ'.focus := N.focus.symm
    have hT' := N'.wfTy hT
    rw [Ty.inst_move, et] at hT'
    have hT'' := Ctx.wfTy_nu_congr hm (hm' := Γ'.here) hT'
    have hB'' := Ctx.wfTy_nu_congr hm (hm' := Γ'.here) (N'.wfTy hB)
    rw [WFF.ontoBoxD_move N hT hB hT'' hB'']
    exact LawInst.ontoBoxD hD hs hT'' hB''
  | @ontoDiaD hD hs A hT hA =>
    have N' := N.nu Γ.focus Γ.here
    have et : upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus) =
        Γ'.newAt Γ'.focus := by rw [upd_self, N.focus]
    have hm : ρ Γ.focus = Γ'.focus := N.focus.symm
    have hT' : (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).WfTy
        (.at (.free (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)))
          ((A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν).inst 0
            (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)))) := by
      rw [← Ty.inst_move]; exact N'.wfTy hT
    rw [et] at hT'
    have hT'' := Ctx.wfTy_nu_congr hm (hm' := Γ'.here) hT'
    have hA'' := Ctx.wfTy_nu_congr hm (hm' := Γ'.here) (N'.wfTy hA)
    rw [WFF.ontoDiaD_move N hT hA hT'' hA'']
    exact LawInst.ontoDiaD hD hs hT'' hA''
  | @injBoxD hD hs B hT hB =>
    have N' := N.nu Γ.focus Γ.here
    have et : upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus) =
        Γ'.newAt Γ'.focus := by rw [upd_self, N.focus]
    have hm : ρ Γ.focus = Γ'.focus := N.focus.symm
    have hT' := N'.wfTy hT
    rw [Ty.inst_move, et] at hT'
    have hT'' := Ctx.wfTy_nu_congr hm (hm' := Γ'.here) hT'
    have hB'' := Ctx.wfTy_nu_congr hm (hm' := Γ'.here) (N'.wfTy hB)
    rw [WFF.injBoxD_move N hT hB hT'' hB'']
    exact LawInst.injBoxD hD hs hT'' hB''
  | @injDiaD hD hs A hT hA =>
    have N' := N.nu Γ.focus Γ.here
    have et : upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus) =
        Γ'.newAt Γ'.focus := by rw [upd_self, N.focus]
    have hm : ρ Γ.focus = Γ'.focus := N.focus.symm
    have hT' : (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).WfTy
        (.at (.free (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)))
          ((A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν).inst 0
            (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)))) := by
      rw [← Ty.inst_move]; exact N'.wfTy hT
    rw [et] at hT'
    have hT'' := Ctx.wfTy_nu_congr hm (hm' := Γ'.here) hT'
    have hA'' := Ctx.wfTy_nu_congr hm (hm' := Γ'.here) (N'.wfTy hA)
    rw [WFF.injDiaD_move N hT hA hT'' hA'']
    exact LawInst.injDiaD hD hs hT'' hA''
  | @ontoLiftB hs t hl A hT hB =>
    have hl' : Γ'.tree.LiftK .comp Γ'.focus (ρ t) := by
      rw [N.focus]; exact Tree.LiftK.map N.tree.arrow hl
    have hT' : Γ'.WfTy (.at (.free (ρ t)) (A.move ρ ν).boxT) := N.wfTy hT
    have hB' : Γ'.WfTy (A.move ρ ν).boxT := N.wfTy hB
    rw [WFF.ontoLiftB_move N hl hT hB hl' hT' hB']
    exact LawInst.ontoLiftB hs hl' hT' hB'
  | @ontoLiftD hs t hl A hT hA =>
    have hl' : Γ'.tree.LiftK .comp Γ'.focus (ρ t) := by
      rw [N.focus]; exact Tree.LiftK.map N.tree.arrow hl
    have hT' : Γ'.WfTy (.at (.free (ρ t)) (.dia (A.move ρ ν))) := N.wfTy hT
    have hA' : Γ'.WfTy (.dia (A.move ρ ν)) := N.wfTy hA
    rw [WFF.ontoLiftD_move N hl hT hA hl' hT' hA']
    exact LawInst.ontoLiftD hs hl' hT' hA'
  | @ontoLiftBE hs s hl A hT hU =>
    have hl' : Γ'.tree.LiftK .eucl (ρ s) Γ'.focus := by
      rw [N.focus]; exact Tree.LiftK.map N.tree.arrow hl
    have hT' : Γ'.WfTy (A.move ρ ν).boxT := N.wfTy hT
    have hU' : Γ'.WfTy (.at (.free (ρ s)) (A.move ρ ν).boxT) := N.wfTy hU
    rw [WFF.ontoLiftBE_move N hl hT hU hl' hT' hU']
    exact LawInst.ontoLiftBE hs hl' hT' hU'
  | @ontoLiftDE hs s hl A hT hU =>
    have hl' : Γ'.tree.LiftK .eucl (ρ s) Γ'.focus := by
      rw [N.focus]; exact Tree.LiftK.map N.tree.arrow hl
    have hT' : Γ'.WfTy (.dia (A.move ρ ν)) := N.wfTy hT
    have hU' : Γ'.WfTy (.at (.free (ρ s)) (.dia (A.move ρ ν))) := N.wfTy hU
    rw [WFF.ontoLiftDE_move N hl hT hU hl' hT' hU']
    exact LawInst.ontoLiftDE hs hl' hT' hU'
  | @glue k hs t ha A hT hA =>
    have ha' : Γ'.tree.ArrowK k Γ'.focus (ρ t) := by
      rw [N.focus]; exact N.tree.arrowK ha
    have hA' : Γ'.WfTy (.dia (A.move ρ ν)) := N.wfTy hA
    have hT' : Γ'.WfTy (.at (.free (ρ t)) ((A.move ρ ν).inst 0 (ρ t))) := by
      rw [← Ty.inst_move]; exact N.wfTy hT
    rw [WFF.glueDia_move N ha.arrow hT hA ha'.arrow hT' hA']
    exact LawInst.glue hs ha' hT' hA'
  | @glueD hD hs A hT hA =>
    have N' := N.nu Γ.focus Γ.here
    have et : upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus) =
        Γ'.newAt Γ'.focus := by rw [upd_self, N.focus]
    have hm : ρ Γ.focus = Γ'.focus := N.focus.symm
    have hT' : (Γ'.nu (ρ Γ.focus) (N.has Γ.here)).WfTy
        (.at (.free (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)))
          ((A.move (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus))) ν).inst 0
            (upd ρ (Γ.newAt Γ.focus) (Γ'.newAt (ρ Γ.focus)) (Γ.newAt Γ.focus)))) := by
      rw [← Ty.inst_move]; exact N'.wfTy hT
    rw [et] at hT'
    have hT'' := Ctx.wfTy_nu_congr hm (hm' := Γ'.here) hT'
    have hA'' := Ctx.wfTy_nu_congr hm (hm' := Γ'.here) (N'.wfTy hA)
    rw [WFF.glueDiaD_move N hT hA hT'' hA'']
    exact LawInst.glueD hD hs hT'' hA''
  | @glueL k hs q hl A hT hA =>
    have hl' : Γ'.tree.LiftK k Γ'.focus (ρ q) := by
      rw [N.focus]; exact Tree.LiftK.map N.tree.arrow hl
    have N' := N.nu q hl.has
    have hT' : (Γ'.nu (ρ q) hl'.has).WfTy
        (.at (.free (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q)) (Γ.newAt q)))
          ((A.move (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q))) ν).inst 0
            (upd ρ (Γ.newAt q) (Γ'.newAt (ρ q)) (Γ.newAt q)))) := by
      rw [← Ty.inst_move]; exact N'.wfTy hT
    rw [upd_self] at hT'
    rw [WFF.glueDiaL_move N hl hl' hT hA hT' (N'.wfTy hA)]
    exact LawInst.glueL hs hl' hT' (N'.wfTy hA)
  | @pair k hs t ha A B hA hB =>
    have ha' : Γ'.tree.ArrowK k Γ'.focus (ρ t) := by
      rw [N.focus]; exact N.tree.arrowK ha
    rw [WFF.pairDia_move N ha.arrow hA hB ha'.arrow (N.wfTy hA) (N.wfTy hB)]
    exact LawInst.pair hs ha' (N.wfTy hA) (N.wfTy hB)
  | @pairD hD hs A B hA hB =>
    have N' := N.nu Γ.focus Γ.here
    have hm : ρ Γ.focus = Γ'.focus := N.focus.symm
    have hA'' := Ctx.wfTy_nu_congr hm (hm' := Γ'.here) (N'.wfTy hA)
    have hB'' := Ctx.wfTy_nu_congr hm (hm' := Γ'.here) (N'.wfTy hB)
    rw [WFF.pairDiaD_move N hA hB hA'' hB'']
    exact LawInst.pairD hD hs hA'' hB''
  | @pairL k hs q hl A B hA hB =>
    have hl' : Γ'.tree.LiftK k Γ'.focus (ρ q) := by
      rw [N.focus]; exact Tree.LiftK.map N.tree.arrow hl
    have N' := N.nu q hl.has
    rw [WFF.pairDiaL_move N hl hl' hA hB (N'.wfTy hA) (N'.wfTy hB)]
    exact LawInst.pairL hs hl' (N'.wfTy hA) (N'.wfTy hB)
  | @ext k hs t ha A hA =>
    have ha' : Γ'.tree.ArrowK k Γ'.focus (ρ t) := by
      rw [N.focus]; exact N.tree.arrowK ha
    rw [WFF.extDia_move N ha.arrow hA ha'.arrow (N.wfTy hA)]
    exact LawInst.ext hs ha' (N.wfTy hA)
  | @extD hD hs A hA =>
    have N' := N.nu Γ.focus Γ.here
    have hm : ρ Γ.focus = Γ'.focus := N.focus.symm
    have hA'' := Ctx.wfTy_nu_congr hm (hm' := Γ'.here) (N'.wfTy hA)
    rw [WFF.extDiaD_move N hA hA'']
    exact LawInst.extD hD hs hA''
  | @extL k hs q hl A hA =>
    have hl' : Γ'.tree.LiftK k Γ'.focus (ρ q) := by
      rw [N.focus]; exact Tree.LiftK.map N.tree.arrow hl
    have N' := N.nu q hl.has
    rw [WFF.extDiaL_move N hl hl' hA (N'.wfTy hA)]
    exact LawInst.extL hs hl' (N'.wfTy hA)

/-- ⭐**A place of the tree**: the context `C` focused at `p`. -/
def Ctx.place (C : Ctx) (p : Pos) (hp : C.tree.Has p) : Ctx :=
  ⟨C.tree, C.bd, p, C.good, hp⟩

theorem Ctx.place_in (C : Ctx) (p : Pos) (hp : C.tree.Has p) : (C.place p hp).In C :=
  ⟨.refl _, rfl⟩

/-- A reading is a place. -/
theorem Ctx.on_place {Γ C : Ctx} (hx : Γ.In C) {p : Pos} (hp : C.tree.Has p) (e : Γ.focus = p) :
    Γ.on C hx = C.place p hp := by
  subst e
  rfl

/-- A place of the tree, moved to the image place. -/
theorem Ctx.place_moves {C C' Γ : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd) (hL : Γ.tree = C.tree)
    (hp : C'.tree.Has (ρ Γ.focus)) : Γ.Moves ρ (C'.place (ρ Γ.focus) hp) ν :=
  ⟨⟨rfl, by rw [hL]; exact M⟩, (Ctx.sd_of_tree hL).trans hsd⟩

/-! ## The η-expanded fresh root along a map -/

/-- The η-expanded fresh roots correspond along a map. -/
theorem Ctx.Moves.freshEta_moved {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Γ.Moves ρ Γ' ν) {T : V14.Ty} {hT : Γ.WfTy T} (hT' : Γ'.WfTy (T.move ρ ν)) :
    ∀ r, (Γ.bind T hT).tree.HasRoot r → SubE.Moved ρ (Γ.freshNames Γ' ν)
      ((Subst.inst Γ (Term.freshEta (σ := σ) Γ T hT).ent).root r)
      ((Subst.inst Γ' (Term.freshEta (σ := σ) Γ' (T.move ρ ν) hT').ent).root
        ⟨ρ r.pos, ν r⟩) := by
  intro r hr
  unfold Subst.inst
  rcases Ctx.hasRoot_bind hr with rfl | ht
  · rw [Subst.set_self, M.slot, Subst.set_self]
    have N := (M.addEntry T hT hT').toMovesT
    have ew : Γ.freshAddr.move ρ (Γ.freshNames Γ' ν) = Γ'.freshAddr := by
      simp only [Addr.move]
      unfold Ctx.freshNames
      rw [if_pos rfl]
      change _ = Addr.root ⟨Γ'.focus, .free Γ'.nextEntry⟩
      rw [M.focus]
    have k : (Term.freshEta (σ := σ) Γ' (T.move ρ ν) hT').ent =
        SubE.tm (Γ'.addEntry _ hT') (T.move ρ (Γ.freshNames Γ' ν))
          (Term.move N (Term.freshEta (σ := σ) Γ T hT)) (fun q => q) (fun r => r.name) :=
      have hw := N.ty (Γ.ty_fresh T hT)
      have hT₁ := N.wfTy (hT.mono (Γ.le_addEntry T hT))
      SubE.tm_heq (Ty.move_name ρ ν _ T) ((Term.eta_heq (Ty.move_name ρ ν (Γ.freshNames Γ' ν) T)
        ew.symm _ _ hw hT₁).trans (Term.move_eta T N _ _ _ hw hT₁).symm)
    rw [k]
    exact .tm _ N (fun _ _ => rfl) (fun _ _ => rfl)
  · have hne : r ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := fun e' => Tree.not_hasRoot_slot
      (Tree.slotsBelow_nextSlot _) Γ.focus (e' ▸ ht)
    have hne' : (⟨ρ r.pos, ν r⟩ : Root) ≠ ⟨Γ'.focus, .bnd Γ'.sd⟩ := fun e' =>
      Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ'.tree) Γ'.focus
        (e' ▸ M.tree.hasRoot ht)
    rw [Subst.set_ne hne, Subst.set_ne hne']
    refine .ren _ ?_
    simp only [Addr.move]
    rw [Ctx.freshNames_ne ht]

/-- ⭐⭐**Moving commutes with taking the fresh root, η-expanded.** -/
theorem WFF.move_instEta {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (M : Γ.Moves ρ Γ' ν)
    {T : Ty} {hT : Γ.WfTy T} (hT' : Γ'.WfTy (T.move ρ ν))
    (φ : WFF σ (Γ.bind T hT)) :
    WFF.move (M.addEntry T hT hT') φ.instEta = (φ.move (M.bind T hT hT')).instEta :=
  eq_of_heq (WFF.move_subst _ _ (M.bind T hT hT') (M.addEntry T hT hT') rfl
    (fun _ _ => rfl) (M.freshEta_moved hT') φ)

/-- ⭐**The fresh root, η-expanded, along a map, as an instance** in the image with the root
    added: the body moved there and instantiated at the image's fresh root. -/
theorem WFF.move_instEta_inst {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Γ.Moves ρ Γ' ν) {T : Ty} {hT : Γ.WfTy T} (hT' : Γ'.WfTy (T.move ρ ν))
    {hT'' : (Γ'.addEntry _ hT').WfTy (T.move ρ ν)}
    (N : (Γ.bind T hT).Moves ρ ((Γ'.addEntry _ hT').bind (T.move ρ ν) hT'') ν)
    (φ : WFF σ (Γ.bind T hT)) :
    WFF.move (M.addEntry T hT hT') φ.instEta =
      (φ.move N).inst (Term.freshEta (σ := σ) Γ' (T.move ρ ν) hT') := by
  have eθ : ∀ e : SubE σ, Subst.inst (Γ'.addEntry _ hT') e = Subst.inst Γ' e := fun e => by
    unfold Subst.inst
    rw [← (Γ'.inc_addEntry _ hT').sd]
    rfl
  refine eq_of_heq (WFF.move_subst _ _ N (M.addEntry T hT hT') rfl (fun _ _ => rfl) ?_ φ)
  intro r hr
  rw [eθ]
  exact M.freshEta_moved hT' r hr

/-! ## Hypotheses and their images -/

/-- ⭐**A hypothesis and its image** along a map of trees: the formula moved into a context at the
    image place. -/
def Hyp.Moved (ρ : Pos → Pos) (ν : Root → Name) (x x' : Hyp σ) : Prop :=
  ∃ N : x.1.Moves ρ x'.1 ν, x'.2 = x.2.move N

/-- Every hypothesis of a list has an image in another. -/
def Hyps.Moved (ρ : Pos → Pos) (ν : Root → Name) (H H' : List (Hyp σ)) : Prop :=
  ∀ x ∈ H, ∃ x' ∈ H', Hyp.Moved ρ ν x x'

namespace Hyp.Moved

variable {ρ ρ' : Pos → Pos} {ν ν' : Root → Name}

theorem mk {Γ Γ' : Ctx} (N : Γ.Moves ρ Γ' ν) (φ : WFF σ Γ) :
    Hyp.Moved ρ ν ⟨Γ, φ⟩ ⟨Γ', φ.move N⟩ := ⟨N, rfl⟩

theorem of {Γ Γ' : Ctx} {φ : WFF σ Γ} {φ' : WFF σ Γ'} (N : Γ.Moves ρ Γ' ν)
    (e : φ' = φ.move N) : Hyp.Moved ρ ν ⟨Γ, φ⟩ ⟨Γ', φ'⟩ :=
  ⟨N, e⟩

theorem congr_pos {x x' : Hyp σ} (h : Hyp.Moved ρ ν x x')
    (e : ∀ p, x.1.tree.Has p → ρ p = ρ' p) : Hyp.Moved ρ' ν x x' := by
  obtain ⟨N, he⟩ := h
  refine ⟨⟨⟨by rw [← e _ x.1.here]; exact N.focus, N.tree.congr_pos x.1.good e⟩,
    N.sd⟩, he.trans (WFF.move_congr' _ _ e (fun _ _ => rfl) _)⟩

theorem congr_name {x x' : Hyp σ} (h : Hyp.Moved ρ ν x x')
    (en : ∀ r, x.1.tree.HasRoot r → ν' r = ν r) (hb : ∀ p d, ν' ⟨p, .bnd d⟩ = .bnd d) :
    Hyp.Moved ρ ν' x x' := by
  obtain ⟨N, he⟩ := h
  refine ⟨⟨⟨N.focus, N.tree.rename x.1.good en hb⟩, N.sd⟩,
    he.trans (WFF.move_congr' _ _ (fun _ _ => rfl) (fun r hr => (en r hr).symm) _)⟩

/-- Two images of a hypothesis at the same context are the same. -/
theorem unique {y z₁ z₂ : Hyp σ} (h₁ : Hyp.Moved ρ ν y z₁) (h₂ : Hyp.Moved ρ ν y z₂)
    (e : z₁.1 = z₂.1) : z₁ = z₂ := by
  obtain ⟨Z₁, χ₁⟩ := z₁
  obtain ⟨Z₂, χ₂⟩ := z₂
  obtain ⟨N₁, e₁⟩ := h₁
  obtain ⟨N₂, e₂⟩ := h₂
  dsimp only at e N₁ N₂ e₁ e₂
  subst e
  rw [e₁, e₂]

end Hyp.Moved

namespace Hyps.Moved

variable {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} {H H' : List (Hyp σ)}

theorem cons {x x' : Hyp σ} (hx : Hyp.Moved ρ ν x x') (h : Hyps.Moved ρ ν H H') :
    Hyps.Moved ρ ν (x :: H) (x' :: H') := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨x', List.mem_cons_self, hx⟩
  · obtain ⟨y', hy', hm⟩ := h y hy
    exact ⟨y', List.mem_cons_of_mem _ hy', hm⟩

theorem cons₂ {x x' z z' : Hyp σ} (hx : Hyp.Moved ρ ν x x') (hz : Hyp.Moved ρ ν z z')
    (h : Hyps.Moved ρ ν H H') : Hyps.Moved ρ ν (x :: z :: H) (x' :: z' :: H') :=
  cons hx (cons hz h)

/-- ⭐**A hypothesis's image**, in moved form. -/
theorem get (r : Hyps.Moved ρ ν H H') {Γ : Ctx} {φ : WFF σ Γ} (h : ⟨Γ, φ⟩ ∈ H) :
    ∃ (Γ₁ : Ctx) (N : Γ.Moves ρ Γ₁ ν), ⟨Γ₁, φ.move N⟩ ∈ H' := by
  obtain ⟨⟨Γ₁, χ⟩, hm, N, he⟩ := r _ h
  dsimp only at N he
  subst he
  exact ⟨Γ₁, N, hm⟩

/-- Positions outside the tree may go anywhere. -/
theorem congr_pos {C : Ctx} (h : Hyps.Moved ρ ν H H') (hH : HypsIn H C)
    (e : ∀ p, C.tree.Has p → ρ p = ρ' p) : Hyps.Moved ρ' ν H H' := fun x hx =>
  (h x hx).imp fun _ hm => ⟨hm.1, hm.2.congr_pos fun p hp => e p ((hH x hx).tree.sk.has p hp)⟩

/-- Names of roots outside the tree may go anywhere. -/
theorem congr_name {C : Ctx} (h : Hyps.Moved ρ ν H H') (hH : HypsIn H C)
    (en : ∀ r, C.tree.HasRoot r → ν' r = ν r) (hb : ∀ p d, ν' ⟨p, .bnd d⟩ = .bnd d) :
    Hyps.Moved ρ ν' H H' := fun x hx =>
  (h x hx).imp fun _ hm => ⟨hm.1, hm.2.congr_name
    (fun r hr => en r ((Tree.Moves.of_le (hH x hx).tree).hasRoot hr)) hb⟩

end Hyps.Moved

/-- ⭐**Images given**: the data form of `Hyps.Moved`, for the map as an algorithm. -/
abbrev Hyps.MovedD (ρ : Pos → Pos) (ν : Root → Name) (H H' : List (Hyp σ)) : Type :=
  Hyps.ImgD (Hyp.Moved ρ ν) H H'

namespace Hyps.MovedD

variable {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} {H H' : List (Hyp σ)}

/-- ⭐**A hypothesis's image**, in moved form. -/
def get (r : Hyps.MovedD ρ ν H H') {Γ : Ctx} {φ : WFF σ Γ} (h : ⟨Γ, φ⟩ ∈ H) :
    Σ' (Γ₁ : Ctx) (N : Γ.Moves ρ Γ₁ ν), (⟨Γ₁, φ.move N⟩ : Hyp σ) ∈ H' :=
  match r _ h with
  | ⟨⟨Γ₁, _⟩, hm, hM⟩ => ⟨Γ₁, Exists.fst hM, by rw [← Exists.snd hM]; exact hm⟩

/-- Positions outside the tree may go anywhere. -/
def congr_pos {C : Ctx} (h : Hyps.MovedD ρ ν H H') (hH : HypsIn H C)
    (e : ∀ p, C.tree.Has p → ρ p = ρ' p) : Hyps.MovedD ρ' ν H H' :=
  Hyps.ImgD.mono h fun x _ hx hm => hm.congr_pos fun p hp => e p ((hH x hx).tree.sk.has p hp)

/-- Names of roots outside the tree may go anywhere. -/
def congr_name {C : Ctx} (h : Hyps.MovedD ρ ν H H') (hH : HypsIn H C)
    (en : ∀ r, C.tree.HasRoot r → ν' r = ν r) (hb : ∀ p d, ν' ⟨p, .bnd d⟩ = .bnd d) :
    Hyps.MovedD ρ ν' H H' :=
  Hyps.ImgD.mono h fun x _ hx hm => hm.congr_name
    (fun r hr => en r ((Tree.Moves.of_le (hH x hx).tree).hasRoot hr)) hb

end Hyps.MovedD

/-- ⭐**Images that exist can be given**, inside a proof. -/
theorem Hyps.Moved.nonempty {ρ : Pos → Pos} {ν : Root → Name} {H H' : List (Hyp σ)}
    (h : Hyps.Moved ρ ν H H') : Nonempty (Hyps.MovedD ρ ν H H') :=
  Hyps.ImgD.nonempty h

/-! ## Readings along the map -/

namespace Hyp

variable {C C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}

/-- ⭐**A reading, along a map of trees**: the image reads at the image place as the reading moved
    there. -/
theorem Reads.image (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd) {x x' : Hyp σ}
    {Γ : Ctx} {φ : WFF σ Γ} (r : Hyp.Reads C x ⟨Γ, φ⟩) (hx' : x'.1.In C')
    (rx : Hyp.Moved ρ ν x x') (hp : C'.tree.Has (ρ Γ.focus)) :
    Hyp.Reads C' x' ⟨C'.place (ρ Γ.focus) hp, φ.move (Ctx.place_moves M hsd r.tree hp)⟩ := by
  have hL := r.tree
  obtain ⟨hx, e⟩ := r
  obtain ⟨Γx, φx⟩ := x
  obtain ⟨Γx', φx'⟩ := x'
  obtain ⟨N, eφ⟩ := rx
  dsimp only at hx hx' N e eφ ⊢
  subst eφ
  obtain ⟨rfl, e⟩ := Sigma.mk.inj e
  subst e
  refine ⟨hx', ?_⟩
  have eC : Γx'.on C' hx' = C'.place (ρ Γx.focus) hp := Ctx.on_place hx' hp N.focus
  have O' : Γx.Moves ρ (Γx'.on C' hx') ν :=
    ⟨⟨N.focus, (Tree.Moves.of_le hx.tree).comp M⟩, hx.sd.trans hsd⟩
  refine Sigma.ext eC ?_
  exact (WFF.move_move N (Ctx.inc_on hx').moves O' rfl (fun _ _ => rfl) (fun _ _ => rfl)
    φx).trans (WFF.move_move (Ctx.inc_on hx).moves (Ctx.place_moves M hsd hL hp) O' eC.symm
      (fun _ _ => rfl) (fun _ _ => rfl) φx).symm

/-- ⭐**Reading the same, along a map of trees.** -/
theorem Same.map (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd) {x y x' y' : Hyp σ}
    (h : Hyp.Same C x y) (hx' : x'.1.In C') (hy' : y'.1.In C') (rx : Hyp.Moved ρ ν x x')
    (ry : Hyp.Moved ρ ν y y') : Hyp.Same C' x' y' := by
  have r₁ : Hyp.Reads C x (x.on C h.hx) := Hyp.reads_on x h.hx
  have hp : C'.tree.Has (ρ (x.1.on C h.hx).focus) := M.has (h.hx.tree.sk.has _ x.1.here)
  exact Same.of_reads (r₁.image M hsd hx' rx hp) (h.reads.image M hsd hy' ry hp)

end Hyp

theorem WFF.IsAtom.move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (h : Γ.Moves ρ Γ' ν) {φ : WFF σ Γ} (hφ : φ.IsAtom) : (φ.move h).IsAtom := by
  cases φ <;> first | exact hφ.elim | trivial

/-! ## Derivations along maps of trees -/

namespace Der.Raw

/-- ⭐⭐**Derivations carry along maps of trees**, as an algorithm: a map of the sequent's tree,
    and images of the hypotheses, give a derivation of the image sequent, no higher.  The map
    grows with the derivation: each new branch goes to a new branch of the image, each new root
    to a new root.  A rule whose premise adds only formulas whose images are there already is
    dropped, its premise mapped with them sent to those (contraction on the way): without this,
    cut elimination copies such redundant steps and doubles them at every cut in a chain. -/
def mapHD {k : Bool} : ∀ {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ),
    ∀ {C' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}, Tree.Moves ρ C.tree C'.tree ν →
    C.sd = C'.sd → ∀ {Δ' Θ' : List (Hyp σ)}, HypsIn Δ C → HypsIn Θ C → HypsIn Δ' C' →
    HypsIn Θ' C' → Hyps.MovedD ρ ν Δ Δ' → Hyps.MovedD ρ ν Θ Θ' →
    {d' : Der.Raw σ k C' Δ' Θ' // d'.height ≤ d.height}
  | C, Δ, Θ, .ax hat hl hr e, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hm₁, r₁⟩ := rΔ _ hl
      obtain ⟨y', hm₂, r₂⟩ := rΘ _ hr
      have hat' : x'.2.IsAtom := by obtain ⟨N, e⟩ := r₁; rw [e]; exact hat.move N
      exact ⟨.ax hat' hm₁ hm₂ (e.map M hsd (hΔ' _ hm₁) (hΘ' _ hm₂) r₁ r₂),
        by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .botL hl, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hm⟩ := rΔ.get hl
      exact ⟨.botL hm, by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .topR hr, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hm⟩ := rΘ.get hr
      exact ⟨.topR hm, by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .andL (Γ := Γ) (φ := φ) (ψ := ψ) h d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ, rΘ => by
      obtain ⟨Γ₁, N, hm⟩ := rΔ.get h
      have hx : Γ.In C := hΔ _ h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      refine if hin : (⟨Γ₁, φ.move N⟩ : Hyp σ) ∈ Δ' ∧ (⟨Γ₁, ψ.move N⟩ : Hyp σ) ∈ Δ' then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d M hsd ((hΔ.cons hx).cons hx) hΘ hΔ' hΘ'
          ((rΔ.consIn (.mk N ψ) hin.2).consIn (.mk N φ) hin.1) rΘ
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d', hd'⟩ := mapHD d M hsd ((hΔ.cons hx).cons hx) hΘ ((hΔ'.cons hx₁).cons hx₁) hΘ'
        (rΔ.cons₂ (.mk N φ) (.mk N ψ)) rΘ
      exact ⟨.andL hm d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .andR (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hm⟩ := rΘ.get h
      have hx : Γ.In C := hΘ _ h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      refine if hin : (⟨Γ₁, φ.move N⟩ : Hyp σ) ∈ Θ' then ?_ else
        if hin' : (⟨Γ₁, ψ.move N⟩ : Hyp σ) ∈ Θ' then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d₁ M hsd hΔ (hΘ.cons hx) hΔ' hΘ' rΔ (rΘ.consIn (.mk N φ) hin)
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      · obtain ⟨d', hd'⟩ := mapHD d₂ M hsd hΔ (hΘ.cons hx) hΔ' hΘ' rΔ (rΘ.consIn (.mk N ψ) hin')
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d₁', hd₁'⟩ := mapHD d₁ M hsd hΔ (hΘ.cons hx) hΔ' (hΘ'.cons hx₁) rΔ (rΘ.cons (.mk N φ))
      obtain ⟨d₂', hd₂'⟩ := mapHD d₂ M hsd hΔ (hΘ.cons hx) hΔ' (hΘ'.cons hx₁) rΔ (rΘ.cons (.mk N ψ))
      exact ⟨.andR hm d₁' d₂', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .orL (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hm⟩ := rΔ.get h
      have hx : Γ.In C := hΔ _ h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      refine if hin : (⟨Γ₁, φ.move N⟩ : Hyp σ) ∈ Δ' then ?_ else
        if hin' : (⟨Γ₁, ψ.move N⟩ : Hyp σ) ∈ Δ' then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d₁ M hsd (hΔ.cons hx) hΘ hΔ' hΘ' (rΔ.consIn (.mk N φ) hin) rΘ
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      · obtain ⟨d', hd'⟩ := mapHD d₂ M hsd (hΔ.cons hx) hΘ hΔ' hΘ' (rΔ.consIn (.mk N ψ) hin') rΘ
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d₁', hd₁'⟩ := mapHD d₁ M hsd (hΔ.cons hx) hΘ (hΔ'.cons hx₁) hΘ' (rΔ.cons (.mk N φ)) rΘ
      obtain ⟨d₂', hd₂'⟩ := mapHD d₂ M hsd (hΔ.cons hx) hΘ (hΔ'.cons hx₁) hΘ' (rΔ.cons (.mk N ψ)) rΘ
      exact ⟨.orL hm d₁' d₂', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .orR (Γ := Γ) (φ := φ) (ψ := ψ) h d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ, rΘ => by
      obtain ⟨Γ₁, N, hm⟩ := rΘ.get h
      have hx : Γ.In C := hΘ _ h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      refine if hin : (⟨Γ₁, φ.move N⟩ : Hyp σ) ∈ Θ' ∧ (⟨Γ₁, ψ.move N⟩ : Hyp σ) ∈ Θ' then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d M hsd hΔ ((hΘ.cons hx).cons hx) hΔ' hΘ' rΔ
          ((rΘ.consIn (.mk N ψ) hin.2).consIn (.mk N φ) hin.1)
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d', hd'⟩ := mapHD d M hsd hΔ ((hΘ.cons hx).cons hx) hΔ' ((hΘ'.cons hx₁).cons hx₁) rΔ
        (rΘ.cons₂ (.mk N φ) (.mk N ψ))
      exact ⟨.orR hm d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .impL (Γ := Γ) (φ := φ) (ψ := ψ) h d₁ d₂, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ',
      hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hm⟩ := rΔ.get h
      have hx : Γ.In C := hΔ _ h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      refine if hin : (⟨Γ₁, φ.move N⟩ : Hyp σ) ∈ Θ' then ?_ else
        if hin' : (⟨Γ₁, ψ.move N⟩ : Hyp σ) ∈ Δ' then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d₁ M hsd hΔ (hΘ.cons hx) hΔ' hΘ' rΔ (rΘ.consIn (.mk N φ) hin)
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      · obtain ⟨d', hd'⟩ := mapHD d₂ M hsd (hΔ.cons hx) hΘ hΔ' hΘ' (rΔ.consIn (.mk N ψ) hin') rΘ
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d₁', hd₁'⟩ := mapHD d₁ M hsd hΔ (hΘ.cons hx) hΔ' (hΘ'.cons hx₁) rΔ (rΘ.cons (.mk N φ))
      obtain ⟨d₂', hd₂'⟩ := mapHD d₂ M hsd (hΔ.cons hx) hΘ (hΔ'.cons hx₁) hΘ' (rΔ.cons (.mk N ψ)) rΘ
      exact ⟨.impL hm d₁' d₂', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .impR (Γ := Γ) (φ := φ) (ψ := ψ) h d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ, rΘ => by
      obtain ⟨Γ₁, N, hm⟩ := rΘ.get h
      have hx : Γ.In C := hΘ _ h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      refine if hin : (⟨Γ₁, φ.move N⟩ : Hyp σ) ∈ Δ' ∧ (⟨Γ₁, ψ.move N⟩ : Hyp σ) ∈ Θ' then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d M hsd (hΔ.cons hx) (hΘ.cons hx) hΔ' hΘ'
          (rΔ.consIn (.mk N φ) hin.1) (rΘ.consIn (.mk N ψ) hin.2)
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d', hd'⟩ := mapHD d M hsd (hΔ.cons hx) (hΘ.cons hx) (hΔ'.cons hx₁) (hΘ'.cons hx₁)
        (rΔ.cons (.mk N φ)) (rΘ.cons (.mk N ψ))
      exact ⟨.impR hm d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .allL (Γ := Γ) (T := T) (hT := hT) (φ := φ) h r t d, C', ρ, ν, M, hsd, Δ', Θ', hΔ,
      hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hm, rx⟩ := rΔ _ h
      have hp : C'.tree.Has (ρ Γ.focus) := M.has (r.tree ▸ Γ.here)
      have O := Ctx.place_moves M hsd r.tree hp
      have hT' := O.wfTy hT
      have r' : Hyp.Reads C' x' ⟨_, .all (T.move ρ ν) hT' (φ.move (O.bind T hT hT'))⟩ :=
        r.image M hsd (hΔ' _ hm) rx hp
      refine if hin :
          (⟨_, (φ.move (O.bind T hT hT')).inst (t.move O.toMovesT)⟩ : Hyp σ) ∈ Δ'
        then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d M hsd (hΔ.cons r.in) hΘ hΔ' hΘ'
          (rΔ.consIn (.of O (WFF.move_inst O hT' φ t).symm) hin) rΘ
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d', hd'⟩ := mapHD d M hsd (hΔ.cons r.in) hΘ (hΔ'.cons (Ctx.place_in _ _ hp)) hΘ'
        (rΔ.cons (.of O (WFF.move_inst O hT' φ t).symm)) rΘ
      exact ⟨.allL hm r' (t.move O.toMovesT) d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .exR (Γ := Γ) (T := T) (hT := hT) (φ := φ) h r t d, C', ρ, ν, M, hsd, Δ', Θ', hΔ,
      hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hm, rx⟩ := rΘ _ h
      have hp : C'.tree.Has (ρ Γ.focus) := M.has (r.tree ▸ Γ.here)
      have O := Ctx.place_moves M hsd r.tree hp
      have hT' := O.wfTy hT
      have r' : Hyp.Reads C' x' ⟨_, .ex (T.move ρ ν) hT' (φ.move (O.bind T hT hT'))⟩ :=
        r.image M hsd (hΘ' _ hm) rx hp
      refine if hin :
          (⟨_, (φ.move (O.bind T hT hT')).inst (t.move O.toMovesT)⟩ : Hyp σ) ∈ Θ'
        then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d M hsd hΔ (hΘ.cons r.in) hΔ' hΘ' rΔ
          (rΘ.consIn (.of O (WFF.move_inst O hT' φ t).symm) hin)
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d', hd'⟩ := mapHD d M hsd hΔ (hΘ.cons r.in) hΔ' (hΘ'.cons (Ctx.place_in _ _ hp))
        rΔ (rΘ.cons (.of O (WFF.move_inst O hT' φ t).symm))
      exact ⟨.exR hm r' (t.move O.toMovesT) d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .allR (Γ := Γ) (T := T) (hT := hT) (φ := φ) h r d, C', ρ, ν, M, hsd, Δ', Θ', hΔ,
      hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hm, rx⟩ := rΘ _ h
      have hL := r.tree
      have hp : C'.tree.Has (ρ Γ.focus) := M.has (hL ▸ Γ.here)
      have O := Ctx.place_moves M hsd hL hp
      have hT' := O.wfTy hT
      have r' : Hyp.Reads C' x' ⟨_, .all (T.move ρ ν) hT' (φ.move (O.bind T hT hT'))⟩ :=
        r.image M hsd (hΘ' _ hm) rx hp
      have O₁ := O.addEntry T hT hT'
      have hC := Ctx.in_addEntry hL T hT
      have hC' := Ctx.in_addEntry (Γ := C'.place _ hp) (C := C') rfl _ hT'
      have en : ∀ r, C.tree.HasRoot r → Γ.freshNames (C'.place _ hp) ν r = ν r :=
        fun r hr => Ctx.freshNames_ne (hL ▸ hr)
      obtain ⟨d', hd'⟩ := mapHD d O₁.tree O₁.sd (hΔ.mono hC) ((hΘ.mono hC).cons (.refl _))
        (hΔ'.mono hC') ((hΘ'.mono hC').cons (.refl _)) (rΔ.congr_name hΔ en O₁.tree.bnd)
        ((rΘ.congr_name hΘ en O₁.tree.bnd).cons (.of O₁ (WFF.move_instFresh O hT' φ).symm))
      exact ⟨.allR hm r' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .exL (Γ := Γ) (T := T) (hT := hT) (φ := φ) h r d, C', ρ, ν, M, hsd, Δ', Θ', hΔ,
      hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hm, rx⟩ := rΔ _ h
      have hL := r.tree
      have hp : C'.tree.Has (ρ Γ.focus) := M.has (hL ▸ Γ.here)
      have O := Ctx.place_moves M hsd hL hp
      have hT' := O.wfTy hT
      have r' : Hyp.Reads C' x' ⟨_, .ex (T.move ρ ν) hT' (φ.move (O.bind T hT hT'))⟩ :=
        r.image M hsd (hΔ' _ hm) rx hp
      have O₁ := O.addEntry T hT hT'
      have hC := Ctx.in_addEntry hL T hT
      have hC' := Ctx.in_addEntry (Γ := C'.place _ hp) (C := C') rfl _ hT'
      have en : ∀ r, C.tree.HasRoot r → Γ.freshNames (C'.place _ hp) ν r = ν r :=
        fun r hr => Ctx.freshNames_ne (hL ▸ hr)
      obtain ⟨d', hd'⟩ := mapHD d O₁.tree O₁.sd ((hΔ.mono hC).cons (.refl _)) (hΘ.mono hC)
        ((hΔ'.mono hC').cons (.refl _)) (hΘ'.mono hC')
        ((rΔ.congr_name hΔ en O₁.tree.bnd).cons (.of O₁ (WFF.move_instFresh O hT' φ).symm))
        (rΘ.congr_name hΘ en O₁.tree.bnd)
      exact ⟨.exL hm r' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .refl (Γ := Γ) hx t d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      have hp : C'.tree.Has (ρ Γ.focus) := M.has (hx.tree.sk.has _ Γ.here)
      have hx₁ := Ctx.place_in C' _ hp
      have O : (Γ.on C hx).Moves ρ ((C'.place _ hp).on C' hx₁) ν := ⟨⟨rfl, M⟩, hsd⟩
      refine if hin : (⟨_, (WFF.eq t t).move O⟩ : Hyp σ) ∈ Δ' then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d M hsd (hΔ.cons (Ctx.on_in Γ C hx)) hΘ hΔ' hΘ'
          (rΔ.consIn (.mk O (.eq t t)) hin) rΘ
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d', hd'⟩ := mapHD d M hsd (hΔ.cons (Ctx.on_in Γ C hx)) hΘ
        (hΔ'.cons (Ctx.on_in _ C' hx₁)) hΘ' (rΔ.cons (.mk O (.eq t t))) rΘ
      exact ⟨.refl hx₁ (t.move O.toMovesT) d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, @law _ _ _ _ Γ _ _ hx pre post hL d₁ d₂, C', ρ, ν, M, hsd, Δ', Θ',
      hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      have hp : C'.tree.Has (ρ Γ.focus) := M.has (hx.tree.sk.has _ Γ.here)
      have hx₁ := Ctx.place_in C' _ hp
      have O : (Γ.on C hx).Moves ρ ((C'.place _ hp).on C' hx₁) ν := ⟨⟨rfl, M⟩, hsd⟩
      refine if hin : (⟨_, pre.move O⟩ : Hyp σ) ∈ Θ' then ?_ else
        if hin' : (⟨_, post.move O⟩ : Hyp σ) ∈ Δ' then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d₁ M hsd hΔ (hΘ.cons (Ctx.on_in Γ C hx)) hΔ' hΘ' rΔ
          (rΘ.consIn (.mk O pre) hin)
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      · obtain ⟨d', hd'⟩ := mapHD d₂ M hsd (hΔ.cons (Ctx.on_in Γ C hx)) hΘ hΔ' hΘ'
          (rΔ.consIn (.mk O post) hin') rΘ
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d₁', h₁⟩ := mapHD d₁ M hsd hΔ (hΘ.cons (Ctx.on_in Γ C hx)) hΔ'
        (hΘ'.cons (Ctx.on_in _ C' hx₁)) rΔ (rΘ.cons (.mk O pre))
      obtain ⟨d₂', h₂⟩ := mapHD d₂ M hsd (hΔ.cons (Ctx.on_in Γ C hx)) hΘ
        (hΔ'.cons (Ctx.on_in _ C' hx₁)) hΘ' (rΔ.cons (.mk O post)) rΘ
      exact ⟨.law hx₁ (hL.move O) d₁' d₂', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .repl (Γ := Γ) (φ := φ) hφ s t he ha re ra d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ,
      hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨e', he', rex⟩ := rΔ _ he
      obtain ⟨a', ha', rax⟩ := rΔ _ ha
      have hL := re.tree
      have hp : C'.tree.Has (ρ Γ.focus) := M.has (hL ▸ Γ.here)
      have O := Ctx.place_moves M hsd hL hp
      have O₁ := O.bind .base Tree.WfTy.base Tree.WfTy.base
      have re' := re.image M hsd (hΔ' _ he') rex hp
      have ra' := ra.image M hsd (hΔ' _ ha') rax hp
      rw [WFF.move_inst (T := .base) O Tree.WfTy.base φ s] at ra'
      refine if hin : (⟨_, (φ.move O₁).inst (t.move O.toMovesT)⟩ : Hyp σ) ∈ Δ' then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d M hsd (hΔ.cons re.in) hΘ hΔ' hΘ'
          (rΔ.consIn (.of O (WFF.move_inst (T := .base) O Tree.WfTy.base φ t).symm) hin) rΘ
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d', hd'⟩ := mapHD d M hsd (hΔ.cons re.in) hΘ (hΔ'.cons (Ctx.place_in _ _ hp)) hΘ'
        (rΔ.cons (.of O (WFF.move_inst (T := .base) O Tree.WfTy.base φ t).symm)) rΘ
      exact ⟨.repl (hφ.move O₁) (s.move O.toMovesT) (t.move O.toMovesT) he' ha' re' ra' d',
        by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .nuR (Γ := Γ) (m := m) (hm := hm) (φ := φ) h r d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ,
      hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hmx, rx⟩ := rΘ _ h
      have hL := r.tree
      have hp : C'.tree.Has (ρ Γ.focus) := M.has (hL ▸ Γ.here)
      have O := Ctx.place_moves M hsd hL hp
      have O₁ := O.nu m hm
      have r' : Hyp.Reads C' x' ⟨_, .nu (ρ m) (O.has hm) (φ.move O₁)⟩ :=
        r.image M hsd (hΘ' _ hmx) rx hp
      have hC := Ctx.in_nu hL m hm
      have hC' := Ctx.in_nu (Γ := C'.place _ hp) (C := C') rfl (ρ m) (O.has hm)
      have e : ∀ q, C.tree.Has q → ρ q = upd ρ (Γ.newAt m) ((C'.place _ hp).newAt (ρ m)) q :=
        fun q hq => (upd_ne (Γ.ne_newAt (hL ▸ hq) m)).symm
      obtain ⟨d', hd'⟩ := mapHD d O₁.tree O₁.sd (hΔ.mono hC) ((hΘ.mono hC).cons (.refl _))
        (hΔ'.mono hC') ((hΘ'.mono hC').cons (.refl _)) (rΔ.congr_pos hΔ e)
        ((rΘ.congr_pos hΘ e).cons (.mk O₁ φ))
      exact ⟨.nuR hmx r' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .nuL (Γ := Γ) (m := m) (hm := hm) (φ := φ) (l := l) h r ha d, C', ρ, ν, M, hsd, Δ',
      Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hmx, rx⟩ := rΔ _ h
      have hL := r.tree
      have hp : C'.tree.Has (ρ Γ.focus) := M.has (hL ▸ Γ.here)
      have O := Ctx.place_moves M hsd hL hp
      have O₁ := O.nu m hm
      have r' : Hyp.Reads C' x' ⟨_, .nu (ρ m) (O.has hm) (φ.move O₁)⟩ :=
        r.image M hsd (hΔ' _ hmx) rx hp
      have ha' : (C'.place _ hp).tree.Arrow (ρ m) (ρ l) := O.tree.arrow ha
      have ep : ∀ q, (Γ.nu m hm).tree.Has q →
          upd (fun p => p) ((C'.place _ hp).newAt (ρ m)) (ρ l)
            (upd ρ (Γ.newAt m) ((C'.place _ hp).newAt (ρ m)) q) =
          ρ (upd (fun p => p) (Γ.newAt m) l q) := fun q hq => by
        by_cases hq' : q = Γ.newAt m
        · rw [hq', upd_self, upd_self, upd_self]
        · have hq₀ : Γ.tree.Has q := (Tree.has_add hq).resolve_left hq'
          rw [upd_ne hq', upd_ne hq',
            upd_ne ((C'.place _ hp).ne_newAt (O.tree.has hq₀) (ρ m))]
      have en : ∀ r, (Γ.nu m hm).tree.HasRoot r → ν r =
          ν ⟨upd (fun p => p) (Γ.newAt m) l r.pos, r.name⟩ := fun r hr => by
        rw [upd_ne (Γ.ne_newAt (Tree.hasRoot_add hr).has m)]
      refine if hin : (⟨_, (φ.move O₁).move ((C'.place _ hp).nuE (ρ m) (O.has hm) ha')⟩ : Hyp σ)
        ∈ Δ' then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d M hsd (hΔ.cons r.in) hΘ hΔ' hΘ'
          (rΔ.consIn (.of O (WFF.move_square φ O₁ ((C'.place _ hp).nuE (ρ m) (O.has hm) ha')
            (Γ.nuE m hm ha) O ep en)) hin) rΘ
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d', hd'⟩ := mapHD d M hsd (hΔ.cons r.in) hΘ (hΔ'.cons (Ctx.place_in _ _ hp)) hΘ'
        (rΔ.cons (.of O (WFF.move_square φ O₁ ((C'.place _ hp).nuE (ρ m) (O.has hm) ha')
          (Γ.nuE m hm ha) O ep en))) rΘ
      exact ⟨.nuL hmx r' ha' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .gotoL (Γ := Γ) (t := t) (ha := ha) (φ := φ) h d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ,
      hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hm⟩ := rΔ.get h
      have hx₁ : Γ₁.In C' := hΔ' _ hm
      have ha' : Γ₁.tree.Arrow Γ₁.focus (ρ t) := N.focus ▸ N.tree.arrow ha
      have hm' : (⟨Γ₁, .goto (ρ t) ha' (φ.move (N.goto t ha ha'))⟩ : Hyp σ) ∈ Δ' := hm
      refine if hin : (⟨_, φ.move (N.goto t ha ha')⟩ : Hyp σ) ∈ Δ' then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d M hsd (hΔ.cons (Ctx.goto_in (hΔ _ h) t ha)) hΘ hΔ' hΘ'
          (rΔ.consIn (.mk (N.goto t ha ha') φ) hin) rΘ
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d', hd'⟩ := mapHD d M hsd (hΔ.cons (Ctx.goto_in (hΔ _ h) t ha)) hΘ
        (hΔ'.cons (Ctx.goto_in hx₁ _ ha')) hΘ' (rΔ.cons (.mk (N.goto t ha ha') φ)) rΘ
      exact ⟨.gotoL hm' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .gotoR (Γ := Γ) (t := t) (ha := ha) (φ := φ) h d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ,
      hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨Γ₁, N, hm⟩ := rΘ.get h
      have hx₁ : Γ₁.In C' := hΘ' _ hm
      have ha' : Γ₁.tree.Arrow Γ₁.focus (ρ t) := N.focus ▸ N.tree.arrow ha
      have hm' : (⟨Γ₁, .goto (ρ t) ha' (φ.move (N.goto t ha ha'))⟩ : Hyp σ) ∈ Θ' := hm
      refine if hin : (⟨_, φ.move (N.goto t ha ha')⟩ : Hyp σ) ∈ Θ' then ?_ else ?_
      · obtain ⟨d', hd'⟩ := mapHD d M hsd hΔ (hΘ.cons (Ctx.goto_in (hΘ _ h) t ha)) hΔ' hΘ' rΔ
          (rΘ.consIn (.mk (N.goto t ha ha') φ) hin)
        exact ⟨d', by simp only [Der.Raw.height]; omega⟩
      obtain ⟨d', hd'⟩ := mapHD d M hsd hΔ (hΘ.cons (Ctx.goto_in (hΘ _ h) t ha)) hΔ'
        (hΘ'.cons (Ctx.goto_in hx₁ _ ha')) rΔ (rΘ.cons (.mk (N.goto t ha ha') φ))
      exact ⟨.gotoR hm' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .opnL (Γ := Γ) (y := y) (hy := hy) (φ := φ) h r d, C', ρ, ν, M, hsd, Δ', Θ', hΔ,
      hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hmx, rx⟩ := rΔ _ h
      have hL := r.tree
      have hp : C'.tree.Has (ρ Γ.focus) := M.has (hL ▸ Γ.here)
      have O := Ctx.place_moves M hsd hL hp
      have hy' : ∃ X, (C'.place _ hp).tree.Wit (y.move ρ ν) X :=
        hy.elim fun _ hX => ⟨_, O.tree.wit hX⟩
      have O₁ := O.openW y hy hy'
      have r' : Hyp.Reads C' x' ⟨_, .opn (y.move ρ ν) hy' (φ.move O₁)⟩ :=
        r.image M hsd (hΔ' _ hmx) rx hp
      have hC := Ctx.in_openW hL y hy
      have hC' := Ctx.in_openW (Γ := C'.place _ hp) (C := C') rfl _ hy'
      obtain ⟨d', hd'⟩ := mapHD d O₁.tree O₁.sd ((hΔ.mono hC).cons (.refl _)) (hΘ.mono hC)
        ((hΔ'.mono hC').cons (.refl _)) (hΘ'.mono hC') (rΔ.cons (.mk O₁ φ)) rΘ
      exact ⟨.opnL hmx r' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .opnR (Γ := Γ) (y := y) (hy := hy) (φ := φ) h r ho d, C', ρ, ν, M, hsd, Δ', Θ', hΔ,
      hΘ, hΔ', hΘ', rΔ, rΘ => by
      obtain ⟨x', hmx, rx⟩ := rΘ _ h
      have hL := r.tree
      have hp : C'.tree.Has (ρ Γ.focus) := M.has (hL ▸ Γ.here)
      have O := Ctx.place_moves M hsd hL hp
      have hy' : ∃ X, (C'.place _ hp).tree.Wit (y.move ρ ν) X :=
        hy.elim fun _ hX => ⟨_, O.tree.wit hX⟩
      have O₁ := O.openW y hy hy'
      have r' : Hyp.Reads C' x' ⟨_, .opn (y.move ρ ν) hy' (φ.move O₁)⟩ :=
        r.image M hsd (hΘ' _ hmx) rx hp
      have hC := Ctx.in_openW hL y hy
      have hC' := Ctx.in_openW (Γ := C'.place _ hp) (C := C') rfl _ hy'
      obtain ⟨d', hd'⟩ := mapHD d O₁.tree O₁.sd (hΔ.mono hC) ((hΘ.mono hC).cons (.refl _))
        (hΔ'.mono hC') ((hΘ'.mono hC').cons (.refl _)) rΔ (rΘ.cons (.mk O₁ φ))
      exact ⟨.opnR hmx r' (O.tree.opened ho) d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .serial (p := p) hD hp d, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ', rΔ, rΘ => by
      have O₁ := (Ctx.place_moves M hsd rfl (M.has C.here)).nu p hp
      have hC : C.In (C.nu p hp) := (C.inc_nu p hp).in
      have hC' : C'.In (C'.nu (ρ p) (M.has hp)) := (C'.inc_nu _ _).in
      have e : ∀ q, C.tree.Has q → ρ q = upd ρ (C.newAt p) (C'.newAt (ρ p)) q :=
        fun q hq => (upd_ne (C.ne_newAt hq p)).symm
      obtain ⟨d', hd'⟩ := mapHD (C' := C'.nu (ρ p) (M.has hp)) d O₁.tree O₁.sd
        (hΔ.mono hC) (hΘ.mono hC) (hΔ'.mono hC') (hΘ'.mono hC') (rΔ.congr_pos hΔ e)
        (rΘ.congr_pos hΘ e)
      exact ⟨.serial hD (M.has hp) d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, @Der.Raw.cut _ _ _ _ Γ _ _ hk hx φ d₁ d₂, C', ρ, ν, M, hsd, Δ', Θ', hΔ, hΘ, hΔ', hΘ',
      rΔ,
      rΘ => by
      have hp : C'.tree.Has (ρ Γ.focus) := M.has (hx.tree.sk.has _ Γ.here)
      have hx₁ := Ctx.place_in C' _ hp
      have O : (Γ.on C hx).Moves ρ ((C'.place _ hp).on C' hx₁) ν := ⟨⟨rfl, M⟩, hsd⟩
      have ho := Ctx.on_in Γ C hx
      have ho₁ := Ctx.on_in _ C' hx₁
      obtain ⟨d₁', hd₁'⟩ := mapHD d₁ M hsd hΔ (hΘ.cons ho) hΔ' (hΘ'.cons ho₁) rΔ
        (rΘ.cons (.mk O φ))
      obtain ⟨d₂', hd₂'⟩ := mapHD d₂ M hsd (hΔ.cons ho) hΘ (hΔ'.cons ho₁) hΘ'
        (rΔ.cons (.mk O φ)) rΘ
      exact ⟨.cut hk hx₁ d₁' d₂', by simp only [Der.Raw.height]; omega⟩

/-- ⭐⭐**Derivations carry along maps of trees**, as an algorithm. -/
def mapD {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ) {C' : Ctx}
    {ρ : Pos → Pos} {ν : Root → Name} (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd)
    {Δ' Θ' : List (Hyp σ)} (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (hΔ' : HypsIn Δ' C')
    (hΘ' : HypsIn Θ' C') (rΔ : Hyps.MovedD ρ ν Δ Δ') (rΘ : Hyps.MovedD ρ ν Θ Θ') :
    Der.Raw σ k C' Δ' Θ' :=
  (mapHD d M hsd hΔ hΘ hΔ' hΘ' rΔ rΘ).1

/-- Derivations carry along maps of trees, no higher, with images known to exist. -/
theorem mapH {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ) {C' : Ctx}
    {ρ : Pos → Pos} {ν : Root → Name} (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd)
    {Δ' Θ' : List (Hyp σ)} (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (hΔ' : HypsIn Δ' C')
    (hΘ' : HypsIn Θ' C') (rΔ : Hyps.Moved ρ ν Δ Δ') (rΘ : Hyps.Moved ρ ν Θ Θ') :
    ∃ d' : Der.Raw σ k C' Δ' Θ', d'.height ≤ d.height :=
  rΔ.nonempty.elim fun rΔ => rΘ.nonempty.elim fun rΘ =>
    let r := mapHD d M hsd hΔ hΘ hΔ' hΘ' rΔ rΘ
    ⟨r.1, r.2⟩

/-- ⭐⭐**Derivations carry along maps of trees.** -/
theorem map {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ) {C' : Ctx}
    {ρ : Pos → Pos} {ν : Root → Name} (M : Tree.Moves ρ C.tree C'.tree ν) (hsd : C.sd = C'.sd)
    {Δ' Θ' : List (Hyp σ)} (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (hΔ' : HypsIn Δ' C')
    (hΘ' : HypsIn Θ' C') (rΔ : Hyps.Moved ρ ν Δ Δ') (rΘ : Hyps.Moved ρ ν Θ Θ') :
    Nonempty (Der.Raw σ k C' Δ' Θ') :=
  let ⟨d', _⟩ := mapH d M hsd hΔ hΘ hΔ' hΘ' rΔ rΘ
  ⟨d'⟩

end Der.Raw

/-- `¬∀φ ⊢ ∃¬φ`: the body at the fresh root, η-expanded, is an instance of the weakened body. -/
def Proof.Img.ex_neg_of_not_all {Γ : Ctx} {T : Ty} {hT : Γ.WfTy T}
    (φ : WFF σ (Γ.bind T hT)) :
    Proof.Img σ Γ [⟨Γ, (WFF.all T hT φ).neg⟩] (.ex T hT φ.neg) := by
  have hT' : Γ.WfTy (T.move (fun p => p) (fun r => r.name)) := by
    rw [Ty.move_id]; exact hT
  have eL : (Γ.addEntry _ hT').tree = (Γ.addEntry T hT).tree := by
    change Γ.tree.modify (Layer.addE _) Γ.focus = Γ.tree.modify (Layer.addE T) Γ.focus
    rw [Ty.move_id]
  have incE : (Γ.addEntry T hT).Inc (Γ.addEntry _ hT') :=
    ⟨by rw [eL]; exact Tree.Le.refl _, rfl, by
      change (Γ.addEntry T hT).tree.nextSlot = (Γ.addEntry _ hT').tree.nextSlot
      rw [eL]⟩
  have inc' : Γ.Inc (Γ.addEntry _ hT') := Γ.inc_addEntry _ hT'
  have hT'' : (Γ.addEntry _ hT').WfTy (T.move (fun p => p) (fun r => r.name)) :=
    Tree.WfTy.mono hT' (Γ.le_addEntry _ hT')
  have N := inc'.moves.bind T hT hT''
  have e := WFF.move_instEta_inst (Ctx.Inc.refl Γ).moves hT' N φ
  have e' : WFF.move ((Ctx.Inc.refl Γ).moves.addEntry T hT hT') φ.instEta =
      WFF.move incE.moves φ.instEta :=
    WFF.move_congr' _ _ (fun _ _ => rfl) (fun r _ => by
      unfold Ctx.freshNames
      split_ifs with h
      · subst h; rfl
      · rfl) _
  refine Proof.Img.raa (.imp_elim (Proof.Img.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    (.all_intro ((Proof.Img.instEta_iff φ _).1 (Proof.Img.raa ?_))))
  refine .bot_elim (Γ' := Γ.addEntry _ hT') eL .bot ?_
  refine .imp_elim (φ := WFF.ex _ hT'' ((φ.neg).move N))
    (.ax (Γ' := Γ) (ψ := (WFF.ex T hT φ.neg).neg)
      (List.mem_cons_of_mem _ List.mem_cons_self) inc') ?_
  refine .ex_intro (Term.freshEta Γ _ hT') ?_
  refine Proof.Img.cast ?_
      (.ax (Γ' := Γ.addEntry T hT) (ψ := φ.instEta.neg) List.mem_cons_self incE)
  change (WFF.move incE.moves φ.instEta).neg = ((φ.move N).inst _).neg
  rw [← e', e]

end V14
