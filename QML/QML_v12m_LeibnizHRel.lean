import QML.QML_v12m_EqH
import QML.QML_v12m_LeibnizProof
import QML.QML_v12m_LeibnizSpine
import QML.QML_v12m_EqHShift

/-!
# QML v12m — Leibniz along `≡`: substitutions with provably `≡` entries

The relation the Leibniz induction along `≡` (`QML_v12m_LeibnizH`) carries, with the box view of
possible objects on (`Opt`).  As the K-only one (`QML_v12_LeibnizRel`), with two differences:
* entries are compared by `≡`, which relates terms of different annotations, so the two
  substitutions may send a possible object to different witnesses;
* witnesses have entries too (`Subst.wit`), compared by `witEq`: what `≡` at a `◇` type says in
  the `□` view (`eqH_dia`).

The relation is **oriented**: `Proof.substEqH` proves both directions at once, so neither `≡` nor
the relation needs symmetry.  It passes to the views a formula can enter: `□` (the hypotheses
under a box, `boxConjs`), a fresh eigenvariable (`toFree`), and the views of a witness or a
possible object, with one witness (`eqRelH_optIn`, `eqRelH_dia`) or two opened together
(`eqRelH_optIn₂`, `eqRelH_dia₂`).
-/

namespace V12M

-- Under 4 the `□` view shows kept items, whose hypotheses are the shifted ones boxed once more
-- (`four_box`; docs §12.56, step 2a)
set_option linter.unusedSectionVars false

variable [ModalSys]

/-- A type with projections: a product (`fst`, `snd`) or, under T, a box (`here`). -/
def VarType.hasProj : VarType → Bool
  | .VTypeProd _ _ => true
  | .VTypeBox _ => true
  | _ => false

theorem VarType.hasProj_of_step {U T : VarType} {s : Step}
    (hs : s.isStruct = true) (hst : U.step s = some T) : U.hasProj = true := by
  cases s <;> cases U <;> (try cases hs) <;> (try cases hst) <;> rfl

/-! ## Hypotheses under a box -/

/-- The conjuncts under a box, and under 4 also each one's box shifted one view further in: what
    `four_box` gives, and what a kept item's hypotheses are (docs §12.56). -/
def WFF.boxConjs {σ : Signature} {Γ : Ctx} [Γ.NoSlots] : WFF σ Γ 0 → List (WFF σ Γ.boxIn 0)
  | .box ψ => ψ.conjuncts ++
      (if hF : ModalSys.Four = true then
        ψ.conjuncts.map fun c => .box (WFF.shift (Ctx.shifts_boxIn_boxIn hF Γ) Ctx.NoSlots.slots c)
      else [])
  | _ => []

theorem WFF.mem_boxConjs_left {σ : Signature} {Γ : Ctx} [Γ.NoSlots] {ψ c : WFF σ Γ.boxIn 0}
    (h : c ∈ ψ.conjuncts) : c ∈ (WFF.box ψ).boxConjs :=
  List.mem_append_left _ h

theorem WFF.mem_boxConjs_keep {σ : Signature} {Γ : Ctx} [Γ.NoSlots] (hF : ModalSys.Four = true)
    {ψ c : WFF σ Γ.boxIn 0} (h : c ∈ ψ.conjuncts) :
    WFF.box (WFF.shift (Ctx.shifts_boxIn_boxIn hF Γ) Ctx.NoSlots.slots c) ∈ (WFF.box ψ).boxConjs :=
  List.mem_append_right _ (by rw [dif_pos hF]; exact List.mem_map.mpr ⟨c, h, rfl⟩)

namespace Proof

variable {σ : Signature} {Γ : Ctx}

/-- The shifted boxes of proved boxes, by `four_box`. -/
def boxShifted [Γ.NoSlots] (hF : ModalSys.Four = true) {a : WFF σ Γ 0} {c : WFF σ Γ.boxIn 0} :
    (L : List (WFF σ Γ.boxIn 0)) → (∀ c₀ ∈ L, Proof σ Γ [a] (.box c₀)) →
    c ∈ L.map (fun c => .box (WFF.shift (Ctx.shifts_boxIn_boxIn hF Γ) Ctx.NoSlots.slots c)) →
    Proof σ Γ [a] (.box c)
  | [], _, h => absurd h List.not_mem_nil
  | c₀ :: L, p, h =>
      if he : c = .box (WFF.shift (Ctx.shifts_boxIn_boxIn hF Γ) Ctx.NoSlots.slots c₀) then
        Proof.conv (congrArg WFF.box he.symm)
          (Proof.four_box hF (p c₀ List.mem_cons_self))
      else boxShifted hF L (fun c₁ h₁ => p c₁ (List.mem_cons_of_mem _ h₁))
        ((List.mem_cons.mp h).resolve_left he)

def boxConj [Γ.NoSlots] {c : WFF σ Γ.boxIn 0} :
    (a : WFF σ Γ 0) → c ∈ a.boxConjs → Proof σ Γ [a] (.box c)
  | .box ψ, h =>
      if hc : c ∈ ψ.conjuncts then Proof.box_mono (Proof.conjunct ψ hc)
      else if hF : ModalSys.Four = true then
        boxShifted hF ψ.conjuncts (fun c₀ h₀ => Proof.box_mono (Proof.conjunct ψ h₀))
          (by
            rcases List.mem_append.mp h with h | h
            · exact absurd h hc
            · rwa [dif_pos hF] at h)
      else absurd h (by
        intro h
        rcases List.mem_append.mp h with h | h
        · exact hc h
        · rw [dif_neg hF] at h; cases h)
  | .atom _, h | .eq _ _, h | .top, h | .bot, h | .and _ _, h | .or _ _, h | .imp _ _, h
  | .all _ _, h | .ex _ _, h | .dia _ _ _, h | .here _ _ _ _, h | .back _ _ _ _, h
  | .retS _ _ _ _, h | .retxS _ _ _ _ _ _, h | .link _ _ _ _, h | .linkx _ _ _ _ _ _, h
  | .optx _ _ _ _ _, h => absurd h List.not_mem_nil

/-- ⭐The hypotheses prove the box of each conjunct under a box among them. -/
def boxedConj [Γ.NoSlots] : (E : List (WFF σ Γ 0)) → {c : WFF σ Γ.boxIn 0} →
    c ∈ E.flatMap WFF.boxConjs → Proof σ Γ E (.box c)
  | [], _, h => absurd h List.not_mem_nil
  | a :: E, c, h =>
      if ha : c ∈ a.boxConjs then Proof.weakenTail E (Proof.boxConj a ha)
      else Proof.weak a (boxedConj E ((List.mem_append.mp h).resolve_left ha))

end Proof

/-! ## A witness's optional value, as a hypothesis (docs §12.57, the case split) -/

/-- The witness `z` is absent along the arrow in: `¬◇⁰_z ⊤`. -/
abbrev witNone {σ : Signature} {d : ℕ} (hO : ModalSys.Opt = true) {Γ : Ctx} {z : VarSymb}
    (hz : ∃ Z, Γ.wit z = some Z) : WFF σ Γ d :=
  (WFF.optx hO .arrow z hz .top).neg

/-- The witness `z` is present along the arrow in, its content `c` `≡` to `t`:
    `◇⁰_z (c ≡ t)`. -/
abbrev witIs {σ : Signature} {d : ℕ} (hO : ModalSys.Opt = true) {Γ : Ctx} (X : VarType)
    {z : VarSymb} (hz : ∃ Z, Γ.wit z = some Z) {a b : Ann X} (c : Term σ (Γ.optIn z) X a)
    (t : Term σ Γ X b) : WFF σ Γ d :=
  .optx hO .arrow z hz (eqH hO X c (Term.mono (Ctx.le_optIn Γ z) t))

theorem witNone_mono {σ : Signature} {d : ℕ} (hO : ModalSys.Opt = true) {Δ Δ' : Ctx}
    (hle : Δ.Le Δ') {z : VarSymb} (hz : ∃ Z, Δ.wit z = some Z) :
    WFF.mono hle (witNone hO hz : WFF σ Δ d) = witNone hO (hz.imp fun _ h => hle.wit _ _ h) :=
  rfl

theorem witIs_mono {σ : Signature} {d : ℕ} (hO : ModalSys.Opt = true) {Δ Δ' : Ctx}
    (hle : Δ.Le Δ') (X : VarType) {z : VarSymb} (hz : ∃ Z, Δ.wit z = some Z) {a b : Ann X}
    (c : Term σ (Δ.optIn z) X a) (t : Term σ Δ X b) :
    WFF.mono hle (witIs hO X hz c t : WFF σ Δ d) =
      witIs hO X (hz.imp fun _ h => hle.wit _ _ h) (Term.mono (hle.optIn z) c)
        (Term.mono hle t) := by
  change WFF.optx _ .arrow _ _ (WFF.mono (hle.optIn z) (eqH hO X _ _)) = _
  rw [eqH_mono]
  change _ = WFF.optx _ .arrow _ _ (eqH hO X (Term.mono (hle.optIn z) c)
    (Term.mono _ (Term.mono hle t)))
  simp only [Term.mono_mono]

/-! ## Two witnesses' equality, weakened -/

/-- Weakening commutes with `witEq`. -/
theorem witEq_mono {σ : Signature} {d : ℕ} (hO : ModalSys.Opt = true) {Δ Δ' : Ctx}
    (hle : Δ.Le Δ') (X : VarType) {z z' : VarSymb} (hz : ∃ Z, Δ.wit z = some Z)
    (hz' : ∃ Z, Δ.wit z' = some Z) {a b : Ann X} (c : Term σ (Δ.optIn z) X a)
    (c' : Term σ (Δ.optIn z') X b) :
    WFF.mono hle (witEq hO X hz hz' c c' : WFF σ Δ d) =
      witEq hO X (hz.imp fun _ h => hle.wit _ _ h) (hz'.imp fun _ h => hle.wit _ _ h)
        (Term.mono (hle.optIn z) c) (Term.mono (hle.optIn z') c') := by
  change WFF.imp (WFF.or _ _) (WFF.optx _ .arrow _ _ (WFF.optx _ .arrow _ _
    (WFF.mono ((hle.optIn z).optIn z') (eqH hO X _ _)))) = _
  rw [eqH_mono]
  change _ = WFF.imp (WFF.or _ _) (WFF.optx _ .arrow _ _ (WFF.optx _ .arrow _ _
    (eqH hO X (Term.mono _ (Term.mono (hle.optIn z) c))
      (Term.mono _ (Term.mono (hle.optIn z') c')))))
  simp only [Term.mono_mono]
  rfl

/-- A possible entry's witness entry, under `Opt`. -/
theorem SubE.toWit_diatm {σ : Signature} {Δ : Ctx} (hO : ModalSys.Opt = true) {x : VarSymb}
    (hx : ∃ X, Δ.ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ (Δ.diaIn x) A a) (hk : ModalSys.keepOpt = false := by keepopt_off) :
    SubE.toWit (.tm (.diatm x hx b)) =
      WitE.tm x (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx hk) b) :=
  dif_pos ⟨hO, hk⟩

/-- Under T and 4 with `Opt` a possible entry has no witness entry: the `□` view has no arrow
    witnesses. -/
theorem SubE.toWit_diatm_keep {σ : Signature} {Δ : Ctx} (hk : ModalSys.keepOpt = true)
    {x : VarSymb} (hx : ∃ X, Δ.ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ (Δ.diaIn x) A a) : SubE.toWit (.tm (.diatm x hx b)) = WitE.hide :=
  dif_neg fun h => absurd (hk.symm.trans h.2) (by decide)

/-- `≡` at `◇` types is a box, of a formula that is its own conjunct. -/
theorem eqH_dia_box {σ : Signature} {Γ : Ctx} {d : ℕ} (hO : ModalSys.Opt = true) {A : VarType}
    {x x' : VarSymb} {a b : Ann A} (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (hx' : ∃ X, Γ.ref x' = some (.VTypeDia X)) (t : Term σ (Γ.diaIn x) A a)
    (s : Term σ (Γ.diaIn x') A b) :
    ∃ W, (eqH hO (.VTypeDia A) (Term.diatm x hx t) (Term.diatm x' hx' s) : WFF σ Γ d) =
      .box W ∧ W ∈ W.conjuncts := by
  by_cases hk : ModalSys.keepOpt = true
  · exact ⟨_, eqH_diaT hO hk hx hx' t s, List.mem_singleton_self _⟩
  · exact ⟨_, eqH_dia hO hx hx' t s (Bool.eq_false_iff.mpr hk), List.mem_singleton_self _⟩

/-! ## What `≡` gives -/

/-- Proofs from one hypothesis, with the hypothesis proved. -/
def Proofs.cutOne {σ : Signature} {Γ : Ctx} {φ : WFF σ Γ 0} {Δ : List (WFF σ Γ 0)} :
    {L : List (WFF σ Γ 0)} → Proofs σ Γ [φ] L → Proof σ Γ Δ φ → Proofs σ Γ Δ L
  | [], .nil, _ => .nil
  | _ :: _, .cons p ps, q => .cons (Proof.cut (Proof.weakenTail Δ p) q) (Proofs.cutOne ps q)

/-- Proofs inside `□`, boxed. -/
def Proofs.boxAll {σ : Signature} {Γ : Ctx} {φ : WFF σ Γ.boxIn 0} :
    {L : List (WFF σ Γ.boxIn 0)} → Proofs σ Γ.boxIn [φ] L →
      Proofs σ Γ [WFF.box φ] (L.map fun c => WFF.box (Γ := Γ) c)
  | [], .nil => .nil
  | _ :: _, .cons p ps => .cons (Proof.K_box p) (Proofs.boxAll ps)

/-- ⭐**Every member of `eqHSat` follows from the equality**: conjuncts by `∧`-elimination, the
    boxed ones by `K_box` inside, and the world's own reading by `T_box` and `collapse_eqH`. -/
def Proof.eqHSatProofs {σ : Signature} (hO : ModalSys.Opt = true) : {Γ : Ctx} → [Γ.NoSlots] →
    (T : VarType) → {a b : Ann T} → (t : Term σ Γ T a) → (s : Term σ Γ T b) →
    Proofs σ Γ [eqH hO T t s] (eqHSat hO T t s)
  | _, _, .VTypeProd A B, .prod _ _, .prod _ _, .pair t₁ t₂, .pair s₁ s₂ =>
      Proofs.append
        (Proofs.cutOne (Proof.eqHSatProofs hO A t₁ s₁)
          (.and_elim_l (Proof.lookup List.mem_cons_self)))
        (Proofs.cutOne (Proof.eqHSatProofs hO B t₂ s₂)
          (.and_elim_r (Proof.lookup List.mem_cons_self)))
  | Γ, _, .VTypeBox A, .box _, .box _, .boxtm t, .boxtm s => by
      refine Proofs.append (Proofs.boxAll (Proof.eqHSatProofs hO A t s)) ?_
      by_cases hT : ModalSys.T = true
      · rw [dif_pos hT]
        exact Proofs.cutOne (Proof.eqHSatProofs hO A _ _)
          (Proof.conv (WFF.collapse_eqH hO _ _ A t s)
            (Proof.T_box hT (Proof.lookup List.mem_cons_self)))
      · rw [dif_neg hT]
        exact .nil
  | _, _, .Var, .var, .var, _, _ => .cons (Proof.lookup List.mem_cons_self) .nil
  | _, _, .VTypeOne, _, _, _, _ => .cons (Proof.lookup List.mem_cons_self) .nil
  | _, _, .VTypeDia _, _, _, _, _ => .cons (Proof.lookup List.mem_cons_self) .nil

/-- No member of `eqHSat` is a conjunction, so each is its own conjunct (and its box's, read in
    the `□` view). -/
theorem mem_conjuncts_of_eqHSat {σ : Signature} (hO : ModalSys.Opt = true) : {Γ : Ctx} →
    (T : VarType) → {a b : Ann T} → (t : Term σ Γ T a) → (s : Term σ Γ T b) →
    ∀ {c : WFF σ Γ 0}, c ∈ eqHSat hO T t s → c ∈ c.conjuncts
  | _, .VTypeProd A B, .prod _ _, .prod _ _, .pair t₁ t₂, .pair s₁ s₂, _, hc => by
      rcases List.mem_append.mp hc with h | h
      · exact mem_conjuncts_of_eqHSat hO A t₁ s₁ h
      · exact mem_conjuncts_of_eqHSat hO B t₂ s₂ h
  | _, .VTypeBox A, .box _, .box _, .boxtm t, .boxtm s, _, hc => by
      rcases List.mem_append.mp hc with h | h
      · obtain ⟨c', _, rfl⟩ := List.mem_map.mp h
        exact List.mem_singleton_self _
      · by_cases hT : ModalSys.T = true
        · rw [dif_pos hT] at h
          exact mem_conjuncts_of_eqHSat hO A _ _ h
        · rw [dif_neg hT] at h
          cases h
  | _, .Var, .var, .var, t, s, _, hc => by
      rw [List.mem_singleton.mp hc, eqH_Var]
      exact List.mem_singleton_self _
  | _, .VTypeOne, _, _, _, _, _, hc => by
      rw [List.mem_singleton.mp hc]
      exact List.mem_singleton_self _
  | _, .VTypeDia _, .dia _ _, .dia _ _, .diatm _ hx t, .diatm _ hx' s, _, hc => by
      obtain ⟨W, hW, -⟩ := eqH_dia_box (d := 0) hO hx hx' t s
      rw [List.mem_singleton.mp hc, hW]
      exact List.mem_singleton_self _

/-! ## Provably `≡` entries -/

/-- Term entries that are equal, componentwise so at a product, boxed at `□` with T's reading at
    the world itself (`u.here`), or whose `≡` is a hypothesis.  At `□` the hypotheses are the boxed
    members of `eqHSat`, so that the `□` view and the projection both find theirs (§12.32). -/
inductive SubE.EqH {σ : Signature} {Δ : Ctx} (hO : ModalSys.Opt = true) (E : List (WFF σ Δ 0)) :
    VarType → SubE σ Δ → SubE σ Δ → Prop
  | same {T : VarType} (e : SubE σ Δ) : EqH hO E T e e
  | prod {A B : VarType} {e e' : SubE σ Δ} :
      EqH hO E A (e.proj .fst) (e'.proj .fst) → EqH hO E B (e.proj .snd) (e'.proj .snd) →
      EqH hO E (.VTypeProd A B) e e'
  | box {A : VarType} {a b : Ann A} (t : Term σ Δ.boxIn A a) (s : Term σ Δ.boxIn A b) :
      (∀ c ∈ eqHSat hO A t s, WFF.box (Γ := Δ) c ∈ E) →
      (∀ hT : ModalSys.T = true,
        EqH hO E A (.tm (Term.collapse (Ctx.collapses_boxIn_self hT Δ) t))
          (.tm (Term.collapse (Ctx.collapses_boxIn_self hT Δ) s))) →
      EqH hO E (.VTypeBox A) (.tm (.boxtm t)) (.tm (.boxtm s))
  | mem {T : VarType} {a b : Ann T} (t : Term σ Δ T a) (s : Term σ Δ T b) : T.hasProj = false →
      eqH hO T t s ∈ E → EqH hO E T (.tm t) (.tm s)

/-- Witness entries that are equal, or whose `witEq` is a hypothesis. -/
inductive WitE.EqH {σ : Signature} {Δ : Ctx} (hO : ModalSys.Opt = true) (E : List (WFF σ Δ 0)) :
    VarType → WitE σ Δ → WitE σ Δ → Prop
  | same {X : VarType} (w : WitE σ Δ) : EqH hO E X w w
  | mem {X : VarType} {z z' : VarSymb} (hz : ∃ Z, Δ.wit z = some Z)
      (hz' : ∃ Z, Δ.wit z' = some Z) {a b : Ann X} (c : Term σ (Δ.optIn z) X a)
      (c' : Term σ (Δ.optIn z') X b) :
      witEq hO X hz hz' c c' ∈ E → EqH hO E X (.tm z c) (.tm z' c')
  /-- A witness against absence, given that it is absent (`witNone`). -/
  | none {X : VarType} {z : VarSymb} (hz : ∃ Z, Δ.wit z = some Z) {a : Ann X}
      (c : Term σ (Δ.optIn z) X a) : witNone hO hz ∈ E → EqH hO E X (.tm z c) .absent
  /-- A witness against a present value, given that its content is `≡` to it (`witIs`). -/
  | val {X : VarType} {z : VarSymb} (hz : ∃ Z, Δ.wit z = some Z) {a b : Ann X}
      (c : Term σ (Δ.optIn z) X a) (t : Term σ Δ X b) :
      witIs hO X hz c t ∈ E → EqH hO E X (.tm z c) (.val t)

section Rel

variable {σ : Signature} {Δ : Ctx} {hO : ModalSys.Opt = true} {E : List (WFF σ Δ 0)}

theorem SubE.EqH.sub {E' : List (WFF σ Δ 0)} (hE : ∀ φ ∈ E, φ ∈ E') {T : VarType}
    {e e' : SubE σ Δ} (h : SubE.EqH hO E T e e') : SubE.EqH hO E' T e e' := by
  induction h with
  | same e => exact .same e
  | prod _ _ ih₁ ih₂ => exact .prod ih₁ ih₂
  | box t s hm _ ih => exact .box t s (fun c hc => hE _ (hm c hc)) ih
  | mem t s hT hm => exact .mem t s hT (hE _ hm)

theorem WitE.EqH.sub {E' : List (WFF σ Δ 0)} (hE : ∀ φ ∈ E, φ ∈ E') {X : VarType}
    {w w' : WitE σ Δ} (h : WitE.EqH hO E X w w') : WitE.EqH hO E' X w w' := by
  cases h with
  | same => exact .same _
  | mem hz hz' c c' hm => exact .mem hz hz' c c' (hE _ hm)
  | none hz c hm => exact .none hz c (hE _ hm)
  | val hz c t hm => exact .val hz c t (hE _ hm)

theorem SubE.EqH.proj_step {U T : VarType} {s : Step} {e e' : SubE σ Δ}
    (h : SubE.EqH hO E U e e') (hs : s.isStruct = true) (hst : U.step s = some T) :
    SubE.EqH hO E T (e.proj s) (e'.proj s) := by
  cases h with
  | same => exact .same _
  | prod h₁ h₂ => cases s <;> (try cases hs) <;> cases hst <;> assumption
  | box t₀ s₀ _ hh =>
      cases s <;> (try cases hs) <;> (try cases hst)
      obtain ⟨hT, rfl⟩ := VarType.step_here hst
      change SubE.EqH hO E _ (if hT : ModalSys.T = true then _ else _)
        (if hT : ModalSys.T = true then _ else _)
      rw [dif_pos hT, dif_pos hT]
      exact hh hT
  | mem _ _ hT _ => exact nomatch (VarType.hasProj_of_step hs hst).symm.trans hT

theorem SubE.EqH.mono {Δ' : Ctx} (hle : Δ.Le Δ') {T : VarType} {e e' : SubE σ Δ}
    (h : SubE.EqH hO E T e e') :
    SubE.EqH hO (E.map (WFF.mono hle)) T (e.mono hle) (e'.mono hle) := by
  induction h with
  | same e => exact .same _
  | prod _ _ ih₁ ih₂ =>
      refine .prod ?_ ?_
      · rw [SubE.proj_mono, SubE.proj_mono]
        exact ih₁
      · rw [SubE.proj_mono, SubE.proj_mono]
        exact ih₂
  | box t s hm _ ih =>
      refine .box (Term.mono hle.boxIn t) (Term.mono hle.boxIn s) (fun c hc => ?_) fun hT => ?_
      · rw [← eqHSat_mono hO hle.boxIn] at hc
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        exact List.mem_map.mpr ⟨_, hm c' hc', rfl⟩
      · have := ih hT
        rwa [SubE.mono, SubE.mono, ← Term.collapse_mono (Ctx.collapses_boxIn_self hT _)
          (Ctx.collapses_boxIn_self hT _) hle.boxIn hle, ← Term.collapse_mono
          (Ctx.collapses_boxIn_self hT _) (Ctx.collapses_boxIn_self hT _) hle.boxIn hle] at this
  | mem t s hT hm => exact .mem _ _ hT (List.mem_map.mpr ⟨_, hm, eqH_mono hO hle _ t s⟩)

theorem WitE.EqH.mono {Δ' : Ctx} (hle : Δ.Le Δ') {X : VarType} {w w' : WitE σ Δ}
    (h : WitE.EqH hO E X w w') :
    WitE.EqH hO (E.map (WFF.mono hle)) X (w.mono hle) (w'.mono hle) := by
  cases h with
  | same => exact .same _
  | mem hz hz' c c' hm =>
      exact .mem (hz.imp fun _ h => hle.wit _ _ h) (hz'.imp fun _ h => hle.wit _ _ h) _ _
        (List.mem_map.mpr ⟨_, hm, witEq_mono hO hle X hz hz' c c'⟩)
  | none hz c hm =>
      exact .none (hz.imp fun _ h => hle.wit _ _ h) _
        (List.mem_map.mpr ⟨_, hm, witNone_mono hO hle hz⟩)
  | val hz c t hm =>
      exact .val (hz.imp fun _ h => hle.wit _ _ h) _ _
        (List.mem_map.mpr ⟨_, hm, witIs_mono hO hle _ hz c t⟩)

/-- ⭐Hypotheses containing what `t ≡ s` gives (`eqHSat`) relate `t` and `s`. -/
theorem SubE.eqH_of_sat : {Δ : Ctx} → {L : List (WFF σ Δ 0)} → (T : VarType) → {a b : Ann T} →
    (t : Term σ Δ T a) → (s : Term σ Δ T b) →
    (∀ c ∈ eqHSat hO T t s, c ∈ L) → SubE.EqH hO L T (.tm t) (.tm s)
  | _, _, .Var, .var, .var, t, s, h => .mem t s rfl (h _ (List.mem_singleton_self _))
  | _, _, .VTypeOne, _, _, t, s, h => .mem t s rfl (h _ (List.mem_singleton_self _))
  | _, _, .VTypeProd A B, .prod _ _, .prod _ _, .pair t₁ t₂, .pair s₁ s₂, h =>
      .prod (SubE.eqH_of_sat A t₁ s₁ fun c hc => h c (List.mem_append_left _ hc))
        (SubE.eqH_of_sat B t₂ s₂ fun c hc => h c (List.mem_append_right _ hc))
  | _, _, .VTypeBox A, .box _, .box _, .boxtm t, .boxtm s, h =>
      .box t s (fun c hc => h _ (List.mem_append_left _ (List.mem_map_of_mem hc))) fun hT =>
        SubE.eqH_of_sat A _ _ fun c hc => h c
        (List.mem_append_right _ (by rw [dif_pos hT]; exact hc))
  | _, _, .VTypeDia _, .dia _ _, .dia _ _, .diatm _ _ _, .diatm _ _ _, h =>
      .mem _ _ rfl (h _ (List.mem_singleton_self _))

theorem SubE.EqH.unbox [Δ.NoSlots] {A : VarType} {e e' : SubE σ Δ}
    (h : SubE.EqH hO E (.VTypeBox A) e e') :
    SubE.EqH hO (E.flatMap WFF.boxConjs) A e.unbox e'.unbox := by
  cases h with
  | same => exact .same _
  | box t s hm _ =>
      exact SubE.eqH_of_sat A t s fun c hc =>
        List.mem_flatMap.mpr ⟨_, hm c hc,
          WFF.mem_boxConjs_left (mem_conjuncts_of_eqHSat hO A t s hc)⟩
  | mem t s hT _ => exact nomatch hT

theorem SubE.EqH.toWit [Δ.NoSlots] {X : VarType} {e e' : SubE σ Δ}
    (h : SubE.EqH hO E (.VTypeDia X) e e') :
    WitE.EqH hO (E.flatMap WFF.boxConjs) X e.toWit e'.toWit := by
  cases h with
  | same => exact .same _
  | mem t s _ hm =>
      cases t with
      | diatm x hx t' =>
          cases s with
          | diatm x' hx' s' =>
              by_cases hk : ModalSys.keepOpt = true
              · rw [SubE.toWit_diatm_keep hk, SubE.toWit_diatm_keep hk]
                exact .same _
              · have hk : ModalSys.keepOpt = false := Bool.eq_false_iff.mpr hk
                rw [SubE.toWit_diatm hO hx _ hk, SubE.toWit_diatm hO hx' _ hk]
                exact .mem (Ctx.boxIn_wit_of hO hx hk) (Ctx.boxIn_wit_of hO hx' hk) _ _
                  (List.mem_flatMap.mpr ⟨_, hm, by
                    rw [eqH_dia hO hx hx' _ _ hk]
                    exact WFF.mem_boxConjs_left (List.mem_singleton_self _)⟩)

/-- ⭐**Kept entries of provably `≡` entries are provably `≡`** in the `□` view (4): their
    hypotheses are the shifted ones, boxed once more (`WFF.boxConjs`, from `four_box`).  At `□`
    by `eqHSat_shift`, with T's reading at the world itself the entries' own (`keepOnly`:
    shifting then collapsing at `0` is the identity); at `◇` by `eqH_dia_keep`. -/
theorem SubE.EqH.keepE [Δ.NoSlots] (hF : ModalSys.Four = true) {T : VarType}
    (hT : T.keepable = true) {e e' : SubE σ Δ} (h : SubE.EqH hO E T e e') :
    SubE.EqH hO (E.flatMap WFF.boxConjs) T e.keepE e'.keepE := by
  cases h with
  | same => exact .same _
  | prod _ _ => cases hT
  | box t s hm _ =>
      have hk : ∀ {A : VarType} {a : Ann A} (u : Term σ Δ.boxIn A a),
          SubE.keepE (.tm (.boxtm u)) =
            .tm (.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF Δ) u)) :=
        fun _ => dif_pos hF
      rw [hk, hk]
      refine .box _ _ (fun c hc => ?_) fun hT' => ?_
      · rw [← eqHSat_shift hO (Ctx.shifts_boxIn_boxIn hF Δ) Ctx.NoSlots.slots] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact List.mem_flatMap.mpr ⟨_, hm c₀ hc₀,
          WFF.mem_boxConjs_keep hF (mem_conjuncts_of_eqHSat hO _ t s hc₀)⟩
      · have hko : ModalSys.keepOnly = true := by simp [ModalSys.keepOnly, hT', hF]
        have hid := Ctx.shiftCollapseId_boxIn_zero hko Δ
        have e₁ := Term.collapse_shift_same (Ctx.shifts_boxIn_boxIn hF Δ)
          (Ctx.collapses_boxIn_self hT' Δ.boxIn) (Ctx.Le.refl _) hid t
        have e₂ := Term.collapse_shift_same (Ctx.shifts_boxIn_boxIn hF Δ)
          (Ctx.collapses_boxIn_self hT' Δ.boxIn) (Ctx.Le.refl _) hid s
        rw [Term.mono_refl] at e₁ e₂
        rw [SubE.tm_sigma e₁, SubE.tm_sigma e₂]
        exact SubE.eqH_of_sat _ t s fun c hc =>
          List.mem_flatMap.mpr ⟨_, hm c hc,
            WFF.mem_boxConjs_left (mem_conjuncts_of_eqHSat hO _ t s hc)⟩
  | mem t s hP hm =>
      cases T with
      | Var => cases hT
      | VTypeOne => cases hT
      | VTypeProd _ _ => cases hT
      | VTypeBox _ => cases hP
      | VTypeDia A =>
          cases t with
          | diatm x hx b =>
              cases s with
              | diatm x' hx' b' =>
                  have hk : ∀ {z : VarSymb} {hz : ∃ X, Δ.ref z = some (.VTypeDia X)}
                      {a' : Ann A} (u : Term σ (Δ.diaIn z) A a'),
                      SubE.keepE (.tm (.diatm z hz u)) =
                        .tm (.diatm (.step z .keep) (Ctx.exists_keep_dia hF hz)
                          (Term.shift (Ctx.shifts_diaIn_keep hF Δ z) u)) :=
                    fun _ => dif_pos hF
                  rw [hk, hk]
                  obtain ⟨W, hW, hWc⟩ := eqH_dia_box (d := 0) hO hx hx' b b'
                  refine .mem _ _ rfl (List.mem_flatMap.mpr ⟨_, hm, ?_⟩)
                  rw [eqH_dia_keep hO hF hx hx' b b' W hW Ctx.NoSlots.slots, hW]
                  exact WFF.mem_boxConjs_keep hF hWc

end Rel

/-- ⭐A base-typed `≡` between related entries, found by search. -/
def Proof.eqH_var {σ : Signature} {Δ : Ctx} [Δ.NoSlots] {hO : ModalSys.Opt = true}
    {E : List (WFF σ Δ 0)} {e e' : SubE σ Δ} (h : SubE.EqH hO E .Var e e') (he : e.OkRef .Var)
    (he' : e'.OkRef .Var) : Proof σ Δ E (.eq (e.toVar he) (e'.toVar he')) :=
  if h₁ : e.toVar he = e'.toVar he' then
    Proof.conv (congrArg (WFF.eq (e.toVar he)) h₁) (Proof.eq_intro _)
  else if h₂ : WFF.eq (e.toVar he) (e'.toVar he') ∈ E then Proof.lookup h₂
  else False.elim (by
    cases h with
    | same => exact h₁ rfl
    | @mem _ a b t s _ hm =>
        cases a
        cases b
        rw [eqH_Var] at hm
        exact h₂ (by rw [SubE.toVar_tmSelf, SubE.toVar_tmSelf]; exact hm))

/-! ## Related substitutions -/

/-- Two substitutions whose entries, and whose witnesses' entries, are provably `≡`. -/
structure Subst.EqRelH {σ : Signature} {Δ : Ctx} (hO : ModalSys.Opt = true)
    (E : List (WFF σ Δ 0)) (Γ : Ctx) (θ θ' : Subst σ Δ) : Prop where
  ty : ∀ v T, Γ.ref v = some T → SubE.EqH hO E T (θ.at v) (θ'.at v)
  wit : ∀ y X, Γ.wit y = some X → WitE.EqH hO E X (θ.wit y) (θ'.wit y)

namespace Subst

variable {σ : Signature} {Δ : Ctx} {hO : ModalSys.Opt = true} {E : List (WFF σ Δ 0)}

theorem eqRelH_of {Γ : Ctx} {θ θ' : Subst σ Δ}
    (hvis : ∀ v T, v.lastProj = false → Γ v = some T → SubE.EqH hO E T (θ v) (θ' v))
    (hwit : ∀ y X, Γ.wit y = some X → WitE.EqH hO E X (θ.wit y) (θ'.wit y)) :
    EqRelH hO E Γ θ θ' := by
  refine ⟨?_, hwit⟩
  intro v
  induction v with
  | root r => intro T hv; exact hvis _ _ rfl hv
  | step v s ih =>
      intro T hv
      simp only [Ctx.ref] at hv
      simp only [Subst.at]
      split_ifs at hv ⊢ with hs
      · cases hU : Γ.ref v with
        | none => rw [hU] at hv; cases hv
        | some U =>
            rw [hU] at hv
            exact (ih U hU).proj_step hs hv
      · exact hvis _ _ (show (VarSymb.step v s).lastProj = false from Bool.eq_false_iff.mpr hs) hv

theorem eqRelH_box [Δ.NoSlots] {Γ : Ctx} {θ θ' : Subst σ Δ} (h : EqRelH hO E Γ θ θ') :
    EqRelH hO (E.flatMap WFF.boxConjs) Γ.boxIn θ.box θ'.box := by
  refine eqRelH_of ?_ fun y X hy => ?_
  · intro v T _ hv
    match v with
    | .step u .box => exact (h.ty u _ (Ctx.boxIn_box hv).2).unbox
    | .step u .keep =>
        obtain ⟨hF, hu, hkp⟩ := Ctx.boxIn_keep hv
        exact (h.ty u _ hu).keepE hF hkp
    | .root _ => cases hv
    | .step _ .fst => cases hv
    | .step _ .snd => cases hv
    | .step _ .dia => cases hv
    | .step _ .here => cases hv
  · exact (h.ty y _ (Ctx.boxIn_wit.mp hy).2.2).toWit

theorem eqRelH_toFree {Γ : Ctx} {θ θ' : Subst σ Δ} (h : EqRelH hO E Γ θ θ') {d u : ℕ}
    (T : VarType) (hh : Δ.RootFresh (.free u)) :
    EqRelH hO (E.map (WFF.mono (Ctx.le_insert hh T))) (Γ.insert (.bnd d) T) (θ.toFree d u T hh)
      (θ'.toFree d u T hh) := by
  refine eqRelH_of ?_ fun y X hy => (h.wit y X (Ctx.insert_wit_some hy)).mono _
  intro v U hlp hv
  by_cases hvr : v = .root (.bnd d)
  · rw [show θ.toFree d u T hh v = .ren (.root (.free u)) from if_pos hvr,
      show θ'.toFree d u T hh v = .ren (.root (.free u)) from if_pos hvr]
    exact .same _
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    rw [show θ.toFree d u T hh v = (θ v).mono (Ctx.le_insert hh T) from if_neg hvr,
      show θ'.toFree d u T hh v = (θ' v).mono (Ctx.le_insert hh T) from if_neg hvr]
    have h₁ := h.ty v U ((Ctx.ref_nonproj Γ hlp).trans hv')
    rw [Subst.at_nonproj θ hlp, Subst.at_nonproj θ' hlp] at h₁
    exact h₁.mono _

/-- Into the view of a witness with one entry under both substitutions. -/
theorem eqRelH_optIn {Γ : Ctx} {θ θ' : Subst σ Δ} (h : EqRelH hO E Γ θ θ') {y z : VarSymb}
    (hsame : θ.wit y = θ'.wit y) :
    EqRelH hO (E.map (WFF.mono (Ctx.le_optIn Δ z))) (Γ.optIn y) (θ.optIn y z) (θ'.optIn y z) := by
  refine eqRelH_of ?_ fun y' X hy' => (h.wit y' X hy').mono _
  intro v T hlp hv
  by_cases hc : v = .step y .dia
  · subst hc
    rw [Subst.optIn_content, Subst.optIn_content, hsame]
    exact .same _
  · rw [Subst.optIn_ne _ _ hc, Subst.optIn_ne _ _ hc]
    rw [Ctx.optIn_ne hc] at hv
    have h₁ := h.ty v T ((Ctx.ref_nonproj Γ hlp).trans hv)
    rw [Subst.at_nonproj θ hlp, Subst.at_nonproj θ' hlp] at h₁
    exact h₁.mono _

/-- Into the body of `◇⁰_y` read at one present value. -/
theorem eqRelH_optVal {Γ : Ctx} {θ θ' : Subst σ Δ} (h : EqRelH hO E Γ θ θ') {y : VarSymb}
    (hsame : θ.wit y = θ'.wit y) :
    EqRelH hO E (Γ.optIn y) (θ.optVal y) (θ'.optVal y) := by
  refine eqRelH_of ?_ fun y' X hy' => h.wit y' X hy'
  intro v T hlp hv
  by_cases hc : v = .step y .dia
  · subst hc
    rw [Subst.optVal_content, Subst.optVal_content, hsame]
    exact .same _
  · rw [Subst.optVal_ne _ hc, Subst.optVal_ne _ hc]
    rw [Ctx.optIn_ne hc] at hv
    have h₁ := h.ty v T ((Ctx.ref_nonproj Γ hlp).trans hv)
    rw [Subst.at_nonproj θ hlp, Subst.at_nonproj θ' hlp] at h₁
    exact h₁

/-- ⭐Into the view of a witness with two entries, both opened: the contents are related by
    their `≡`, which the caller supplies as hypotheses. -/
theorem eqRelH_optIn₂ {Γ : Ctx} {θ θ' : Subst σ Δ} (h : EqRelH hO E Γ θ θ') {y z₁ z₂ : VarSymb}
    {X : VarType} (hy : Γ.wit y = some X) {a₁ a₂ : Ann X} {c₁ : Term σ (Δ.optIn z₁) X a₁}
    {c₂ : Term σ (Δ.optIn z₂) X a₂} (hw₁ : θ.wit y = .tm z₁ c₁) (hw₂ : θ'.wit y = .tm z₂ c₂) :
    EqRelH hO (eqHSat hO X (Term.mono (Ctx.le_optIn _ z₂) c₁)
          (Term.mono ((Ctx.le_optIn Δ z₁).optIn z₂) c₂) ++
        E.map (WFF.mono ((Ctx.le_optIn Δ z₁).trans (Ctx.le_optIn _ z₂))))
      (Γ.optIn y) ((θ.optIn y z₁).mono (Ctx.le_optIn _ z₂))
      ((θ'.optIn y z₂).mono ((Ctx.le_optIn Δ z₁).optIn z₂)) := by
  refine eqRelH_of ?_ fun y' X' hy' => ?_
  · intro v T hlp hv
    by_cases hc : v = .step y .dia
    · subst hc
      rw [Ctx.optIn_content hy] at hv
      cases hv
      change SubE.EqH _ _ _ ((θ.optIn y z₁ (.step y .dia)).mono _)
        ((θ'.optIn y z₂ (.step y .dia)).mono _)
      rw [Subst.optIn_content, Subst.optIn_content, hw₁, hw₂]
      change SubE.EqH _ _ _ (SubE.mono _ (dite (z₁ = z₁) _ _)) (SubE.mono _ (dite (z₂ = z₂) _ _))
      rw [dif_pos rfl, dif_pos rfl]
      change SubE.EqH _ _ _ (SubE.tm (Term.mono _ (Term.mono _ c₁)))
        (SubE.tm (Term.mono _ (Term.mono _ c₂)))
      rw [Term.mono_mono, Term.mono_mono]
      exact SubE.eqH_of_sat X _ _ fun c hc => List.mem_append_left _ hc
    · change SubE.EqH _ _ _ ((θ.optIn y z₁ v).mono _) ((θ'.optIn y z₂ v).mono _)
      rw [Subst.optIn_ne _ _ hc, Subst.optIn_ne _ _ hc, SubE.mono_mono, SubE.mono_mono]
      rw [Ctx.optIn_ne hc] at hv
      have h₁ := h.ty v T ((Ctx.ref_nonproj Γ hlp).trans hv)
      rw [Subst.at_nonproj θ hlp, Subst.at_nonproj θ' hlp] at h₁
      exact (h₁.mono _).sub fun φ hφ => List.mem_append_right _ hφ
  · change WitE.EqH _ _ _ (((θ.wit y').mono (Ctx.le_optIn Δ z₁)).mono (Ctx.le_optIn _ z₂))
      (((θ'.wit y').mono (Ctx.le_optIn Δ z₂)).mono ((Ctx.le_optIn Δ z₁).optIn z₂))
    rw [WitE.mono_mono, WitE.mono_mono]
    exact ((h.wit y' X' hy').mono _).sub fun φ hφ => List.mem_append_right _ hφ

/-- ⭐Into the view of a witness against a present value (docs §12.57, the case split): the
    witness's content and the value are related by their `≡`, which the caller supplies as
    hypotheses; the value side reads the body at the value (`optVal`), weakened into the view. -/
theorem eqRelH_optInVal {Γ : Ctx} {θ θ' : Subst σ Δ} (h : EqRelH hO E Γ θ θ') {y z : VarSymb}
    {X : VarType} (hy : Γ.wit y = some X) {a b : Ann X} {c : Term σ (Δ.optIn z) X a}
    {t : Term σ Δ X b} (hw₁ : θ.wit y = .tm z c) (hw₂ : θ'.wit y = .val t) :
    EqRelH hO (eqHSat hO X c (Term.mono (Ctx.le_optIn Δ z) t) ++
        E.map (WFF.mono (Ctx.le_optIn Δ z)))
      (Γ.optIn y) (θ.optIn y z) ((θ'.optVal y).mono (Ctx.le_optIn Δ z)) := by
  refine eqRelH_of ?_ fun y' X' hy' => ?_
  · intro v T hlp hv
    by_cases hc : v = .step y .dia
    · subst hc
      rw [Ctx.optIn_content hy] at hv
      cases hv
      change SubE.EqH _ _ _ (θ.optIn y z (.step y .dia)) ((θ'.optVal y (.step y .dia)).mono _)
      rw [Subst.optIn_content, Subst.optVal_content, hw₁, hw₂]
      change SubE.EqH _ _ _ (dite (z = z) _ _) (SubE.tm (Term.mono _ t))
      rw [dif_pos rfl, Term.mono_refl]
      exact SubE.eqH_of_sat X _ _ fun c hc => List.mem_append_left _ hc
    · change SubE.EqH _ _ _ (θ.optIn y z v) ((θ'.optVal y v).mono _)
      rw [Subst.optIn_ne _ _ hc, Subst.optVal_ne _ hc]
      rw [Ctx.optIn_ne hc] at hv
      have h₁ := h.ty v T ((Ctx.ref_nonproj Γ hlp).trans hv)
      rw [Subst.at_nonproj θ hlp, Subst.at_nonproj θ' hlp] at h₁
      exact (h₁.mono _).sub fun φ hφ => List.mem_append_right _ hφ
  · change WitE.EqH _ _ _ ((θ.wit y').mono (Ctx.le_optIn Δ z)) ((θ'.wit y').mono _)
    exact ((h.wit y' X' hy').mono _).sub fun φ hφ => List.mem_append_right _ hφ

/-- Into the identity view of a possible object with one entry under both substitutions. -/
theorem eqRelH_optInT {Γ : Ctx} {θ θ' : Subst σ Δ} (h : EqRelH hO E Γ θ θ') {y z : VarSymb}
    (hsame : θ.at y = θ'.at y) :
    EqRelH hO (E.map (WFF.mono (Ctx.le_optInT Δ z))) (Γ.optInT y) (θ.optInT y z)
      (θ'.optInT y z) := by
  refine eqRelH_of ?_ fun y' X hy' => (h.wit y' X hy').mono _
  intro v T hlp hv
  by_cases hc : v = .step y .at
  · subst hc
    rw [Subst.optInT_content, Subst.optInT_content, hsame]
    exact .same _
  · rw [Subst.optInT_ne _ _ hc, Subst.optInT_ne _ _ hc]
    rw [Ctx.optInT_ne hc] at hv
    have h₁ := h.ty v T ((Ctx.ref_nonproj Γ hlp).trans hv)
    rw [Subst.at_nonproj θ hlp, Subst.at_nonproj θ' hlp] at h₁
    exact h₁.mono _

/-- ⭐Into the identity views of two possible objects, both opened: the identity contents are
    related by their `≡`, which the caller supplies as hypotheses (as `eqRelH_optIn₂`). -/
theorem eqRelH_optInT₂ {Γ : Ctx} {θ θ' : Subst σ Δ} (h : EqRelH hO E Γ θ θ')
    {y z₁ z₂ : VarSymb} {X : VarType} (hy : Γ.witT y = some X) {a₁ a₂ : Ann X}
    {c₁ : Term σ (Δ.optInT z₁) X a₁} {c₂ : Term σ (Δ.optInT z₂) X a₂}
    (hw₁ : (θ.at y).atBody z₁ = .tm c₁) (hw₂ : (θ'.at y).atBody z₂ = .tm c₂) :
    EqRelH hO (eqHSat hO X (Term.mono (Ctx.le_optInT _ z₂) c₁)
          (Term.mono ((Ctx.le_optInT Δ z₁).optInT z₂) c₂) ++
        E.map (WFF.mono ((Ctx.le_optInT Δ z₁).trans (Ctx.le_optInT _ z₂))))
      (Γ.optInT y) ((θ.optInT y z₁).mono (Ctx.le_optInT _ z₂))
      ((θ'.optInT y z₂).mono ((Ctx.le_optInT Δ z₁).optInT z₂)) := by
  refine eqRelH_of ?_ fun y' X' hy' => ?_
  · intro v T hlp hv
    by_cases hc : v = .step y .at
    · subst hc
      rw [Ctx.optInT_content hy] at hv
      cases hv
      change SubE.EqH _ _ _ ((θ.optInT y z₁ (.step y .at)).mono _)
        ((θ'.optInT y z₂ (.step y .at)).mono _)
      rw [Subst.optInT_content, Subst.optInT_content, hw₁, hw₂]
      exact SubE.eqH_of_sat X _ _ fun c hc => List.mem_append_left _ hc
    · change SubE.EqH _ _ _ ((θ.optInT y z₁ v).mono _) ((θ'.optInT y z₂ v).mono _)
      rw [Subst.optInT_ne _ _ hc, Subst.optInT_ne _ _ hc, SubE.mono_mono, SubE.mono_mono]
      rw [Ctx.optInT_ne hc] at hv
      have h₁ := h.ty v T ((Ctx.ref_nonproj Γ hlp).trans hv)
      rw [Subst.at_nonproj θ hlp, Subst.at_nonproj θ' hlp] at h₁
      exact (h₁.mono _).sub fun φ hφ => List.mem_append_right _ hφ
  · change WitE.EqH _ _ _ (((θ.wit y').mono (Ctx.le_optInT Δ z₁)).mono (Ctx.le_optInT _ z₂))
      (((θ'.wit y').mono (Ctx.le_optInT Δ z₂)).mono ((Ctx.le_optInT Δ z₁).optInT z₂))
    rw [WitE.mono_mono, WitE.mono_mono]
    exact ((h.wit y' X' hy').mono _).sub fun φ hφ => List.mem_append_right _ hφ

/-- Into a `◇_x` view where both substitutions send `x` to one entry. -/
theorem eqRelH_dia [Δ.NoSlots] {Γ : Ctx} {θ θ' : Subst σ Δ} (h : EqRelH hO E Γ θ θ')
    {x z : VarSymb} (hsame : θ.at x = θ'.at x) :
    EqRelH hO ((E.flatMap WFF.boxConjs).map (WFF.mono (Ctx.le_boxIn_diaIn Δ z))) (Γ.diaIn x)
      (θ.dia x z) (θ'.dia x z) := by
  refine eqRelH_of ?_ fun y X hy => (h.ty y _ (Ctx.boxIn_wit.mp hy).2.2).toWit.mono _
  intro v T _ hv
  match v with
  | .step u .at =>
      -- T and 4 with `Opt`: the content `x.keep.at`, read off `x`'s entry (`SubE.keptAt`)
      change SubE.EqH _ _ _
        (if h' : ModalSys.keepOpt = true ∧ u = .step x .keep then (θ.at x).keptAt h'.1 z
          else SubE.hide)
        (if h' : ModalSys.keepOpt = true ∧ u = .step x .keep then (θ'.at x).keptAt h'.1 z
          else SubE.hide)
      rw [hsame]
      exact .same _
  | .step u .dia =>
      obtain ⟨-, rfl, hv⟩ := Ctx.diaIn_dia hv
      change SubE.EqH _ _ _ (if u = u then (θ.at u).diaBody z else SubE.hide)
        (if u = u then (θ'.at u).diaBody z else SubE.hide)
      rw [if_pos rfl, if_pos rfl, hsame]
      exact .same _
  | .step u .box => exact (h.ty u _ (Ctx.boxIn_box (Γ := Γ) hv).2).unbox.mono _
  | .step u .keep =>
      obtain ⟨hF, hu, hkp⟩ := Ctx.boxIn_keep (Γ := Γ) hv
      exact ((h.ty u _ hu).keepE hF hkp).mono _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

/-- ⭐Into a `◇_x` view where the two substitutions send `x` to possible objects over the
    witnesses `x₁` and `x₂`: both views weakened into the `□` view with `x₁` and `x₂` opened,
    the contents related by their `≡`, which the caller supplies as hypotheses. -/
theorem eqRelH_dia₂ [Δ.NoSlots] (hk : ModalSys.keepOpt = false) {Γ : Ctx} {θ θ' : Subst σ Δ}
    (h : EqRelH hO E Γ θ θ') {x x₁ x₂ : VarSymb}
    {X : VarType} (hrx : Γ.ref x = some (.VTypeDia X))
    (hx₁ : ∃ Y, Δ.ref x₁ = some (.VTypeDia Y)) (hx₂ : ∃ Y, Δ.ref x₂ = some (.VTypeDia Y))
    {a₁ a₂ : Ann X} {b₁ : Term σ (Δ.diaIn x₁) X a₁} {b₂ : Term σ (Δ.diaIn x₂) X a₂}
    (he₁ : θ.at x = .tm (.diatm x₁ hx₁ b₁)) (he₂ : θ'.at x = .tm (.diatm x₂ hx₂ b₂)) :
    EqRelH hO (eqHSat hO X (Term.mono (Ctx.le_diaIn_optIn₂ hO hx₁ x₂) b₁)
          (Term.mono (Ctx.le_diaIn_optIn₂' hO x₁ hx₂) b₂) ++
        (E.flatMap WFF.boxConjs).map
          (WFF.mono ((Ctx.le_optIn Δ.boxIn x₁).trans (Ctx.le_optIn _ x₂))))
      (Γ.diaIn x) ((θ.dia x x₁).mono (Ctx.le_diaIn_optIn₂ hO hx₁ x₂))
      ((θ'.dia x x₂).mono (Ctx.le_diaIn_optIn₂' hO x₁ hx₂)) := by
  refine eqRelH_of ?_ fun y Y hy => ?_
  · intro v T _ hv
    match v with
    | .step u .at =>
        have := (Ctx.diaIn_at hv).1
        rw [hk] at this
        cases this
    | .step u .dia =>
        obtain ⟨-, rfl, hv⟩ := Ctx.diaIn_dia hv
        rw [hrx] at hv
        cases hv
        change SubE.EqH _ _ _ (SubE.mono _ (if u = u then (θ.at u).diaBody x₁ else SubE.hide))
          (SubE.mono _ (if u = u then (θ'.at u).diaBody x₂ else SubE.hide))
        rw [if_pos rfl, if_pos rfl, he₁, he₂]
        change SubE.EqH _ _ _ (SubE.mono _ (dite (x₁ = x₁) _ _))
          (SubE.mono _ (dite (x₂ = x₂) _ _))
        rw [dif_pos rfl, dif_pos rfl]
        change SubE.EqH _ _ _ (SubE.tm (Term.mono _ (Term.mono _ b₁)))
          (SubE.tm (Term.mono _ (Term.mono _ b₂)))
        rw [Term.mono_mono, Term.mono_mono]
        exact SubE.eqH_of_sat X _ _ fun c hc => List.mem_append_left _ hc
    | .step u .box =>
        change SubE.EqH _ _ _
          ((((θ.at u).unbox).mono (Ctx.le_boxIn_diaIn Δ x₁)).mono
            (Ctx.le_diaIn_optIn₂ hO hx₁ x₂))
          ((((θ'.at u).unbox).mono (Ctx.le_boxIn_diaIn Δ x₂)).mono
            (Ctx.le_diaIn_optIn₂' hO x₁ hx₂))
        rw [SubE.mono_mono, SubE.mono_mono]
        exact (((h.ty u _ (Ctx.boxIn_box (Γ := Γ) hv).2).unbox).mono _).sub
          fun φ hφ => List.mem_append_right _ hφ
    | .step u .keep =>
        obtain ⟨hF, hu, hkp⟩ := Ctx.boxIn_keep (Γ := Γ) hv
        change SubE.EqH _ _ _
          ((((θ.at u).keepE).mono (Ctx.le_boxIn_diaIn Δ x₁)).mono
            (Ctx.le_diaIn_optIn₂ hO hx₁ x₂))
          ((((θ'.at u).keepE).mono (Ctx.le_boxIn_diaIn Δ x₂)).mono
            (Ctx.le_diaIn_optIn₂' hO x₁ hx₂))
        rw [SubE.mono_mono, SubE.mono_mono]
        exact ((((h.ty u _ hu).keepE hF hkp)).mono _).sub
          fun φ hφ => List.mem_append_right _ hφ
    | .root _ => cases hv
    | .step _ .fst => cases hv
    | .step _ .snd => cases hv
    | .step _ .here => cases hv
  · change WitE.EqH _ _ _
      ((((θ.at y).toWit).mono (Ctx.le_boxIn_diaIn Δ x₁)).mono (Ctx.le_diaIn_optIn₂ hO hx₁ x₂))
      ((((θ'.at y).toWit).mono (Ctx.le_boxIn_diaIn Δ x₂)).mono (Ctx.le_diaIn_optIn₂' hO x₁ hx₂))
    rw [WitE.mono_mono, WitE.mono_mono]
    exact (((h.ty y _ (Ctx.boxIn_wit.mp hy).2.2).toWit).mono _).sub
      fun φ hφ => List.mem_append_right _ hφ

end Subst

end V12M
