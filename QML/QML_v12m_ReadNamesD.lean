import QML.QML_v12m_ReadNames

/-!
# QML v12m — reading arrow-witness contents at names

The sibling of `QML_v12m_ReadNames` for an **arrow** witness's content `y.dia` (docs §12.57, (N)):
in `Γ.optIn y` the content is declared, and a node of the growing tree can only name it (a Henkin
root `n` with `◇⁰_y (y.dia ≡ n)`).  Reading the view at the names renames `y.dia.p ↦ n.p`.  An
identity content `y.at` is a projection, so `readNames` renames it among the projections; `y.dia`
is a **level** step, so `readNamesD` renames it where the level count reaches 0.

* `VarSymb.readNamesD ν k`: the `dia` step with exactly `k` level steps after it, at a named
  witness, becomes the name.
* `Ctx.ReadsNamesD ν k Γ₁ Γ₂`: as `ReadsNames`, the named addresses being witnesses of `Γ₁`.
-/

namespace V12M

variable [ModalSys]

namespace VarSymb

/-- ⭐**Rename the named arrow contents**: the `dia` step with exactly `k` level steps after it,
    at a named witness, becomes the name. -/
def readNamesD (ν : VarSymb → Option VarSymb) : ℕ → VarSymb → VarSymb
  | _, root r => root r
  | k, step v s =>
      if s.isProj then step (readNamesD ν k v) s
      else match k with
        | 0 => if s = .dia then (ν v).elim (step v s) id else step v s
        | k + 1 => step (readNamesD ν k v) s

/-- The witness map one level out: at level 0 nothing, at `k + 1` the renaming at `k`. -/
def readNamesDW (ν : VarSymb → Option VarSymb) : ℕ → VarSymb → VarSymb
  | 0, y => y
  | k + 1, y => y.readNamesD ν k

variable {ν : VarSymb → Option VarSymb}

omit [ModalSys] in
theorem readNamesD_root {k : ℕ} {r : Root} : (root r).readNamesD ν k = root r := rfl

omit [ModalSys] in
theorem readNamesD_proj {k : ℕ} {v : VarSymb} {s : Step} (hs : s.isProj = true) :
    (step v s).readNamesD ν k = step (v.readNamesD ν k) s := by
  simp only [readNamesD, hs, if_true]

omit [ModalSys] in
theorem readNamesD_dia_named {v n : VarSymb} (h : ν v = some n) :
    (step v .dia).readNamesD ν 0 = n := by
  simp only [readNamesD, Step.isProj, Bool.false_eq_true, if_false, if_true, h, Option.elim_some,
    id]

omit [ModalSys] in
theorem readNamesD_dia_unnamed {v : VarSymb} (h : ν v = none) :
    (step v .dia).readNamesD ν 0 = step v .dia := by
  simp only [readNamesD, Step.isProj, Bool.false_eq_true, if_false, if_true, h, Option.elim_none]

omit [ModalSys] in
theorem readNamesD_level_zero {v : VarSymb} {s : Step} (hs : s.isProj = false)
    (hd : s ≠ .dia) : (step v s).readNamesD ν 0 = step v s := by
  simp only [readNamesD, hs, Bool.false_eq_true, if_false, if_neg hd]

omit [ModalSys] in
theorem readNamesD_level_succ {k : ℕ} {v : VarSymb} {s : Step} (hs : s.isProj = false) :
    (step v s).readNamesD ν (k + 1) = step (v.readNamesD ν k) s := by
  simp only [readNamesD, hs, Bool.false_eq_true, if_false]

omit [ModalSys] in
/-- Structural steps commute with the renaming. -/
theorem readNamesD_struct {k : ℕ} {v : VarSymb} {s : Step} (hs : s.isStruct = true) :
    (step v s).readNamesD ν k = step (v.readNamesD ν k) s :=
  readNamesD_proj (Step.isProj_of_isStruct hs)

omit [ModalSys] in
theorem readNamesD_rt {k : ℕ} (hν : ∀ v n, ν v = some n → n.rt = v.rt) :
    ∀ v : VarSymb, (v.readNamesD ν k).rt = v.rt
  | root _ => rfl
  | step v s => by
      by_cases hs : s.isProj = true
      · rw [readNamesD_proj hs]; exact readNamesD_rt hν v
      · have hs' : s.isProj = false := Bool.eq_false_iff.mpr hs
        cases k with
        | zero =>
            by_cases hd : s = .dia
            · subst hd
              cases hv : ν v with
              | none => rw [readNamesD_dia_unnamed hv]
              | some n => rw [readNamesD_dia_named hv, hν v n hv]; rfl
            · rw [readNamesD_level_zero hs' hd]
        | succ k => rw [readNamesD_level_succ hs']; exact readNamesD_rt (k := k) hν v

end VarSymb

/-- Rename the indices of an annotation found `k` levels below the named contents. -/
def Ann.readNamesD (ν : VarSymb → Option VarSymb) : ℕ → {T : VarType} → Ann T → Ann T
  | _, _, .var => .var
  | _, _, .one => .one
  | k, _, .prod a b => .prod (a.readNamesD ν k) (b.readNamesD ν k)
  | k, _, .box a => .box (a.readNamesD ν (k + 1))
  | k, _, .dia i a => .dia (i.readNamesD ν k) (a.readNamesD ν (k + 1))

namespace Ctx

/-- ⭐**Reading at names is well typed**: everything `Γ₁` reaches, `Γ₂` reaches after renaming;
    `Γ₁`'s witnesses, one level out, are read one level out; and at level 0 every named address is
    a witness of `Γ₁` whose name has the content type. -/
structure ReadsNamesD (ν : VarSymb → Option VarSymb) (k : ℕ) (Γ₁ Γ₂ : Ctx) : Prop where
  ty : ∀ v T, Γ₁.ref v = some T → Γ₂.ref (v.readNamesD ν k) = some T
  wit : ∀ y X, Γ₁.wit y = some X → Γ₂.wit (y.readNamesDW ν k) = some X
  named : k = 0 → ∀ y n, ν y = some n → ∃ X, Γ₁.wit y = some X ∧ Γ₂.ref n = some X
  /-- Reading names is the box view's trees' (B off), and carries `⇑` being off, as
      `ReadsNames.noUp`: a scope assumption until B with `Opt` reads names (docs §12.68). -/
  noUp : ModalSys.upOn = false := by up_false

instance {ν : VarSymb → Option VarSymb} {k : ℕ} {Γ₁ Γ₂ : Ctx} :
    CoeFun (ReadsNamesD ν k Γ₁ Γ₂)
      (fun _ => ∀ v T, Γ₁.ref v = some T → Γ₂.ref (v.readNamesD ν k) = some T) :=
  ⟨ReadsNamesD.ty⟩

variable {ν : VarSymb → Option VarSymb}

/-- It suffices to check the visible non-projection addresses. -/
theorem ReadsNamesD.of_raw {k : ℕ} {Γ₁ Γ₂ : Ctx}
    (h : ∀ v T, v.lastProj = false → Γ₁ v = some T → Γ₂.ref (v.readNamesD ν k) = some T)
    (hwit : ∀ y X, Γ₁.wit y = some X → Γ₂.wit (y.readNamesDW ν k) = some X)
    (hnamed : k = 0 → ∀ y n, ν y = some n →
      ∃ X, Γ₁.wit y = some X ∧ Γ₂.ref n = some X)
    (hU : ModalSys.upOn = false := by up_false) :
    ReadsNamesD ν k Γ₁ Γ₂ := by
  refine ⟨?_, hwit, hnamed, hU⟩
  intro v
  induction v with
  | root r => intro T hv; exact h _ _ rfl hv
  | step v s ih =>
      intro T hv
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ _ hs] at hv
        rw [VarSymb.readNamesD_struct hs, Ctx.ref_step_proj _ _ hs]
        cases hU : Γ₁.ref v with
        | none => rw [hU] at hv; cases hv
        | some U => rw [hU] at hv; rw [ih U hU]; exact hv
      · exact h _ _ (show s.isStruct = false from Bool.eq_false_iff.mpr hs)
          (by rwa [Ctx.ref_step_nonproj _ _ hs] at hv)

theorem ReadsNamesD.boxIn {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : ReadsNamesD ν k Γ₁ Γ₂) :
    ReadsNamesD ν (k + 1) Γ₁.boxIn Γ₂.boxIn := by
  refine ReadsNamesD.of_raw (hU := h.noUp) ?_ (fun y X hy => ?_) (fun h0 => absurd h0 (by omega))
  · intro v T _ hv
    match v with
    | .step u .box =>
        obtain ⟨hk, hu⟩ := boxIn_box hv
        rw [VarSymb.readNamesD_level_succ rfl, Ctx.ref_nonproj _ rfl]
        exact boxIn_box_of hk (h u _ hu)
    | .step u .keep =>
        obtain ⟨hF, hu, hk⟩ := boxIn_keep hv
        rw [VarSymb.readNamesD_level_succ rfl, Ctx.ref_nonproj _ rfl]
        exact boxIn_keep_of' hF (h u _ hu) hk
    | .root _ => cases hv
    | .step _ .fst => cases hv
    | .step _ .snd => cases hv
    | .step _ .dia => cases hv
    | .step _ .here => cases hv
    | .step _ .at => cases hv
  · obtain ⟨hO, hk, hr⟩ := boxIn_wit.mp hy
    exact boxIn_wit.mpr ⟨hO, hk, h y _ hr⟩

theorem ReadsNamesD.diaIn {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : ReadsNamesD ν k Γ₁ Γ₂) (x : VarSymb) :
    ReadsNamesD ν (k + 1) (Γ₁.diaIn x) (Γ₂.diaIn (x.readNamesD ν k)) := by
  refine ReadsNamesD.of_raw (hU := h.noUp) ?_ (fun y X hy => ?_) (fun h0 => absurd h0 (by omega))
  · intro v T _ hv
    match v with
    | .step u .dia =>
        obtain ⟨hk, rfl, hx⟩ := diaIn_dia hv
        rw [VarSymb.readNamesD_level_succ rfl]
        exact ref_diaIn_of (h u _ hx) hk
    | .step u .at =>
        obtain ⟨hk, rfl, hx⟩ := diaIn_at hv
        have hc := ref_diaIn_content (h x _ hx)
        rw [VarSymb.content_keepOpt hk] at hc
        rwa [VarSymb.readNamesD_proj rfl, VarSymb.readNamesD_level_succ rfl]
    | .step u .box =>
        obtain ⟨hk, hu⟩ := boxIn_box (Γ := Γ₁) hv
        rw [VarSymb.readNamesD_level_succ rfl, Ctx.ref_nonproj _ rfl]
        exact boxIn_box_of (Γ := Γ₂) hk (h u _ hu)
    | .step u .keep =>
        obtain ⟨hF, hu, hk⟩ := boxIn_keep (Γ := Γ₁) hv
        rw [VarSymb.readNamesD_level_succ rfl, Ctx.ref_nonproj _ rfl]
        exact boxIn_keep_of' hF (h u _ hu) hk
    | .root _ => cases hv
    | .step _ .fst => cases hv
    | .step _ .snd => cases hv
    | .step _ .here => cases hv
  · obtain ⟨hO, hk, hr⟩ := (boxIn_wit (Γ := Γ₁)).mp hy
    exact (boxIn_wit (Γ := Γ₂)).mpr ⟨hO, hk, h y _ hr⟩

omit [ModalSys] in
/-- The renaming leaves an address's root alone unless a name supplies it. -/
theorem _root_.V12M.VarSymb.readNamesD_rt_ne {r : Root} (hn : ∀ y n, ν y = some n → n.rt ≠ r) :
    ∀ {k : ℕ} (v : VarSymb), v.rt ≠ r → (v.readNamesD ν k).rt ≠ r
  | _, .root _, h => h
  | k, .step v s, h => by
      by_cases hs : s.isProj = true
      · rw [VarSymb.readNamesD_proj hs]; exact VarSymb.readNamesD_rt_ne hn v h
      · have hs' : s.isProj = false := Bool.eq_false_iff.mpr hs
        cases k with
        | zero =>
            by_cases hd : s = .dia
            · subst hd
              cases hv : ν v with
              | none => rw [VarSymb.readNamesD_dia_unnamed hv]; exact h
              | some n => rw [VarSymb.readNamesD_dia_named hv]; exact hn v n hv
            · rw [VarSymb.readNamesD_level_zero hs' hd]; exact h
        | succ k => rw [VarSymb.readNamesD_level_succ hs']; exact VarSymb.readNamesD_rt_ne hn v h

omit [ModalSys] in
theorem _root_.V12M.VarSymb.readNamesDW_rt_ne {r : Root} (hn : ∀ y n, ν y = some n → n.rt ≠ r) :
    ∀ {k : ℕ} (v : VarSymb), v.rt ≠ r → (v.readNamesDW ν k).rt ≠ r
  | 0, _, h => h
  | _ + 1, v, h => VarSymb.readNamesD_rt_ne hn v h

/-- Into a binder: the fresh root stays, the names avoiding it. -/
theorem ReadsNamesD.insert {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : ReadsNamesD ν k Γ₁ Γ₂) {r : Root}
    (hr : Γ₁.RootFresh r) (hn : ∀ y n, ν y = some n → n.rt ≠ r) (T : VarType) :
    ReadsNamesD ν k (Γ₁.insert r T) (Γ₂.insert r T) := by
  refine ReadsNamesD.of_raw (hU := h.noUp) ?_ (fun y X hy => ?_) (fun h0 y n hyn => ?_)
  · intro v U hlp hv
    by_cases hvr : v = .root r
    · subst hvr
      have hTU : T = U := by simpa [Ctx.insert] using hv
      subst hTU
      exact ref_insert_root Γ₂ r T
    · have hv' : Γ₁ v = some U := Ctx.insert_ne_some hv hvr
      have hrt : v.rt ≠ r := fun he => by rw [hr v he] at hv'; cases hv'
      rw [ref_insert_ne T (VarSymb.readNamesD_rt_ne hn v hrt)]
      exact h v U ((Ctx.ref_nonproj Γ₁ hlp).trans hv')
  · rw [Ctx.insert_wit_ne (VarSymb.readNamesDW_rt_ne hn y (Ctx.insert_wit_rt hy))]
    exact h.wit y X (Ctx.insert_wit_some hy)
  · obtain ⟨X, hX, hn'⟩ := h.named h0 y n hyn
    have hrt : y.rt ≠ r := fun he => by rw [hr.wit y he] at hX; cases hX
    exact ⟨X, by rw [Ctx.insert_wit_ne hrt]; exact hX,
      by rw [ref_insert_ne T (hn y n hyn)]; exact hn'⟩

/-- ⭐Into the view of a witness along the arrow: its content is renamed to its name at level 0
    when it has one, and otherwise to the renamed witness's content. -/
theorem ReadsNamesD.optIn {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : ReadsNamesD ν k Γ₁ Γ₂) {y : VarSymb}
    {X : VarType} (hy : Γ₁.wit y = some X) :
    ReadsNamesD ν k (Γ₁.optIn y) (Γ₂.optIn (y.readNamesDW ν k)) := by
  refine ReadsNamesD.of_raw (hU := h.noUp) ?_ (fun z Z hz => (le_optIn Γ₂ _).wit _ _ (h.wit z Z hz))
    (fun h0 z n hzn => ?_)
  · intro v T hlp hv
    by_cases hc : v = .step y .dia
    · subst hc
      rw [optIn_content hy] at hv
      cases hv
      by_cases hk : k = 0 ∧ (ν y).isSome
      · obtain ⟨rfl, hs⟩ := hk
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
        rw [VarSymb.readNamesD_dia_named hn]
        obtain ⟨X', hX', hn'⟩ := h.named rfl y n hn
        rw [hy] at hX'
        cases hX'
        exact (le_optIn Γ₂ _).ref hn'
      · have e : (VarSymb.step y .dia).readNamesD ν k = .step (y.readNamesDW ν k) .dia := by
          cases k with
          | zero =>
              have hnone : ν y = none := by
                cases hv : ν y with
                | none => rfl
                | some _ => exact absurd ⟨rfl, by rw [hv]; rfl⟩ hk
              exact VarSymb.readNamesD_dia_unnamed hnone
          | succ k => exact VarSymb.readNamesD_level_succ rfl
        rw [e, Ctx.ref_nonproj _ rfl]
        exact optIn_content (h.wit y _ hy)
    · rw [optIn_ne hc] at hv
      exact (le_optIn Γ₂ _).ref (h v T ((Ctx.ref_nonproj Γ₁ hlp).trans hv))
  · obtain ⟨Z, hZ, hn⟩ := h.named h0 z n hzn
    exact ⟨Z, (le_optIn Γ₁ y).wit _ _ hZ, (le_optIn Γ₂ _).ref hn⟩

/-- Into a witness's identity view: its content follows the renamed witness. -/
theorem ReadsNamesD.optInT {k : ℕ} {Γ₁ Γ₂ : Ctx} (h : ReadsNamesD ν k Γ₁ Γ₂) {y : VarSymb}
    {X : VarType} (hy : Γ₁.witT y = some X) :
    ReadsNamesD ν k (Γ₁.optInT y) (Γ₂.optInT (y.readNamesD ν k)) := by
  obtain ⟨hT, hO, hr⟩ := witT_spec hy
  refine ReadsNamesD.of_raw (hU := h.noUp) ?_
    (fun z Z hz => (le_optInT Γ₂ _).wit _ _ (h.wit z Z hz))
    (fun h0 z n hzn => ?_)
  · intro v T hlp hv
    by_cases hc : v = .step y .at
    · subst hc
      rw [optInT_content hy] at hv
      cases hv
      have e : (VarSymb.step y .at).readNamesD ν k = .step (y.readNamesD ν k) .at :=
        VarSymb.readNamesD_proj rfl
      rw [e, Ctx.ref_nonproj _ rfl]
      exact optInT_content (witT_of hT hO (h y _ hr))
    · rw [optInT_ne hc] at hv
      exact (le_optInT Γ₂ _).ref (h v T ((Ctx.ref_nonproj Γ₁ hlp).trans hv))
  · obtain ⟨Z, hZ, hn⟩ := h.named h0 z n hzn
    exact ⟨Z, (le_optInT Γ₁ y).wit _ _ hZ, (le_optInT Γ₂ _).ref hn⟩

end Ctx

/-! ## Reading terms and formulas at names -/

mutual
  def Func.readNamesD {σ : Signature} {ν : VarSymb → Option VarSymb} {k : ℕ} :
      {Γ₁ Γ₂ : Ctx} → Ctx.ReadsNamesD ν k Γ₁ Γ₂ → {n : ℕ} → Func σ Γ₁ n → Func σ Γ₂ n
    | _, _, _, _, .F f => .F f
    | _, _, h, _, .eval g t => .eval (Func.readNamesD h g) (Term.readNamesD h t)

  /-- ⭐A term read at the names. -/
  def Term.readNamesD {σ : Signature} {ν : VarSymb → Option VarSymb} {k : ℕ} :
      {Γ₁ Γ₂ : Ctx} → Ctx.ReadsNamesD ν k Γ₁ Γ₂ → {T : VarType} → {a : Ann T} →
      Term σ Γ₁ T a → Term σ Γ₂ T (a.readNamesD ν k)
    | _, _, h, _, _, .var v hv => .var (v.readNamesD ν k) (h v _ hv)
    | _, _, h, _, _, .func f => .func (Func.readNamesD h f)
    | _, _, _, _, _, .unit => .unit
    | _, _, h, _, _, .pair s t => .pair (Term.readNamesD h s) (Term.readNamesD h t)
    | _, _, h, _, _, .boxtm t => .boxtm (Term.readNamesD h.boxIn t)
    | _, _, h, _, _, .diatm x hx t =>
        .diatm (x.readNamesD ν k) (hx.imp fun _ hX => h x _ hX) (Term.readNamesD (h.diaIn x) t)
end

def Rel.readNamesD {σ : Signature} {ν : VarSymb → Option VarSymb} {k : ℕ} {Γ₁ Γ₂ : Ctx}
    (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) : {n : ℕ} → Rel σ Γ₁ n → Rel σ Γ₂ n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (Rel.readNamesD h ρ) (Term.readNamesD h t)

/-- Identity witnesses map along: they are read off the context. -/
theorem Ctx.ReadsNamesD.witT {ν : VarSymb → Option VarSymb} {k : ℕ} {Γ₁ Γ₂ : Ctx}
    (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) {y : VarSymb} {X : VarType} (hy : Γ₁.witT y = some X) :
    Γ₂.witT (y.readNamesD ν k) = some X := by
  obtain ⟨hT, hO, hr⟩ := Ctx.witT_spec hy
  exact Ctx.witT_of hT hO (h y _ hr)

/-- ⭐**A formula read at the names**, the names avoiding the slots. -/
def WFF.readNamesD {σ : Signature} {ν : VarSymb → Option VarSymb}
    (hν : ∀ y n, ν y = some n → ∀ e, n.rt ≠ .bnd e) : {k : ℕ} → {Γ₁ Γ₂ : Ctx} → {d : ℕ} →
    Ctx.ReadsNamesD ν k Γ₁ Γ₂ → Γ₁.SlotsFrom d → WFF σ Γ₁ d → WFF σ Γ₂ d
  | _, _, _, _, h, _, .atom ρ => .atom (Rel.readNamesD h ρ)
  | _, _, _, _, h, _, .eq t s => .eq (Term.readNamesD h t) (Term.readNamesD h s)
  | _, _, _, _, _, _, .top => .top
  | _, _, _, _, _, _, .bot => .bot
  | _, _, _, _, h, hs, .and φ ψ => .and (WFF.readNamesD hν h hs φ) (WFF.readNamesD hν h hs ψ)
  | _, _, _, _, h, hs, .or φ ψ => .or (WFF.readNamesD hν h hs φ) (WFF.readNamesD hν h hs ψ)
  | _, _, _, _, h, hs, .imp φ ψ => .imp (WFF.readNamesD hν h hs φ) (WFF.readNamesD hν h hs ψ)
  | _, _, _, d, h, hs, .all T φ =>
      .all T (WFF.readNamesD hν (h.insert (hs.rootFresh le_rfl) (fun y n hy => hν y n hy d) T)
        (hs.insert T) φ)
  | _, _, _, d, h, hs, .ex T φ =>
      .ex T (WFF.readNamesD hν (h.insert (hs.rootFresh le_rfl) (fun y n hy => hν y n hy d) T)
        (hs.insert T) φ)
  | _, _, _, _, h, hs, .box φ => .box (WFF.readNamesD hν h.boxIn hs.boxIn φ)
  | k, _, _, _, h, hs, .dia x hx φ =>
      .dia (x.readNamesD ν k) (hx.imp fun _ hX => h x _ hX)
        (WFF.readNamesD hν (h.diaIn x) (hs.diaIn x) φ)
  | _, _, _, _, h, _, .here hT s t hO => .here hT (Term.readNamesD h s) (Term.readNamesD h t)
  | _, _, _, _, h, _, .back hB L s t => .back hB L (Term.readNamesD h s) (Term.readNamesD h t)
  | _, _, _, d, h, hs, .retS hB S t Φ =>
      .retS hB S (Term.readNamesD h t)
        (WFF.readNamesD hν (h.boxIn.insert (hs.boxIn.rootFresh le_rfl)
          (fun y n hy => hν y n hy d) _) (hs.boxIn.insert _) Φ)
  | k, _, _, d, h, hs, .retxS hB y hy S t Φ =>
      .retxS hB (y.readNamesD ν k) (hy.imp fun _ hY => h y _ hY) S (Term.readNamesD h t)
        (WFF.readNamesD hν ((h.diaIn y).insert ((hs.diaIn y).rootFresh le_rfl)
          (fun y n hy => hν y n hy d) _) ((hs.diaIn y).insert _) Φ)
  | _, _, _, d, h, hs, .link hV hF t Φ =>
      .link hV hF (Term.readNamesD h t)
        (WFF.readNamesD hν (h.boxIn.insert (hs.boxIn.rootFresh le_rfl)
          (fun y n hy => hν y n hy d) _) (hs.boxIn.insert _) Φ)
  | k, _, _, d, h, hs, .linkx hV hF y hy t Φ =>
      .linkx hV hF (y.readNamesD ν k) (hy.imp fun _ hY => h y _ hY) (Term.readNamesD h t)
        (WFF.readNamesD hν ((h.diaIn y).insert ((hs.diaIn y).rootFresh le_rfl)
          (fun y n hy => hν y n hy d) _) ((hs.diaIn y).insert _) Φ)
  | k, _, _, _, h, hs, .optx hO .arrow y hy φ =>
      .optx hO .arrow (y.readNamesDW ν k) (hy.imp fun _ hX => h.wit y _ hX)
        (WFF.readNamesD hν (hy.elim fun _ hX => h.optIn hX) (hs.optIn y) φ)
  | _, _, _, _, h, _, .up hU _ _ => absurd hU (by rw [h.noUp]; decide)
  | k, _, _, _, h, hs, .optx hO .ident y hy φ =>
      .optx hO .ident (y.readNamesD ν k) (hy.imp fun _ hX => h.witT hX)
        (WFF.readNamesD hν (hy.elim fun _ hX => h.optInT hX) (hs.optInT y) φ)

end V12M
