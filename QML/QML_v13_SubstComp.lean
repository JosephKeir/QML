import QML.QML_v13_MoveSubst

/-!
# QML v13 — a substitution after a term entry

Spec §5.19, `Der.subst` on paper.  Substituting by `θ` and then by `κ` is substituting by one
substitution, when each of its entries is `κ` after `θ`'s (`SubE.CompT`): an address goes to
`κ`'s entry for it, a term entry to the term substituted by `κ`.  `SubE.Comp` covers only a `κ`
that leaves `θ`'s terms alone; here `κ` reaches into them.  Only term entries that start where
they are used (instantiation's) are needed: their map fixes the base target tree, and moves only
the term's own new branches, which are never positions of it.  So instantiation commutes with
substitution (`WFF.subst_inst'`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Entries that a map leaves alone -/

/-- An entry whose positions a map fixes is its own image, without renaming. -/
theorem SubE.Moved.refl {ρ : Pos → Pos} {L : Tree} (hρ : ∀ q, L.Has q → ρ q = q) :
    ∀ {e : SubE σ}, e.In L → SubE.Moved ρ (fun r => r.name) e e
  | .hide, _ => .hide
  | .ren w, hi => .ren w (VarSymb.move_id (hi.imp hρ)).symm
  | .tm V T t ρ₀ ν₀, hi => by
      have := SubE.Moved.tm (ρ := ρ) (ν := fun r => r.name) t (.of_le (View.Le.refl V))
        (ρ₁ := ρ₀) (ν₁ := ν₀) (fun p hp => (hρ _ (hi p hp)).symm) fun _ _ => rfl
      rwa [Term.move_le _ (View.Le.refl V), Term.mono_self] at this
  | .body z V T t ρ₀ ν₀, hi => by
      have := SubE.Moved.body (ρ := ρ) (ν := fun r => r.name) (z := z) t
        (.of_le (View.Le.refl V)) (ρ₁ := ρ₀) (ν₁ := ν₀) (fun p hp => (hρ _ (hi.2 p hp)).symm)
        (fun _ _ => rfl) (VarSymb.move_id (hi.1.imp hρ)).symm
      rwa [Term.move_le _ (View.Le.refl V), Term.mono_self] at this

/-- A substitution fits with any entries that agree on the source's roots. -/
theorem Subst.Ok.congr {θ θ' : Subst σ} {L L' : Tree} (h : θ.Ok L L')
    (e : ∀ r, L.Typed r → θ.root r = θ'.root r) : θ'.Ok L L' :=
  ⟨h.sk, fun r T hr => e r ⟨_, hr⟩ ▸ h.decl r T hr, fun r X hr => e r ⟨_, hr⟩ ▸ h.wroot r X hr,
    fun y hy => (h.opened y hy).imp fun X (hX : L.Wit y X ∧ (θ.at y).Fits L' y.pos X) =>
      ⟨hX.1, Subst.at_agree e hX.1.typed ▸ hX.2⟩⟩

theorem Subst.On.congr {θ θ' : Subst σ} {V W : View} (h : θ.On V W)
    (e : ∀ r, V.tree.Typed r → θ.root r = θ'.root r) : θ'.On V W :=
  ⟨h.focus, h.bd, h.ok.congr e⟩

/-! ## A substitution after an entry -/

/-- ⭐**`e'` is `κ` after `e`**: an address goes to `κ`'s entry for it; a term entry that starts
    where it is used goes to the term substituted by `κ`.  `L` is the tree `e` fits, `L'` the tree
    `κ` targets: the entry's map fixes `L'`, and its term's roots are `L`'s. -/
inductive SubE.CompT (κ : Subst σ) (L L' : Tree) : SubE σ → SubE σ → Prop
  | hide : SubE.CompT κ L L' .hide .hide
  | ren (w : VarSymb) {e' : SubE σ} (h : e' = κ.at w) : SubE.CompT κ L L' (.ren w) e'
  | tm {V X : View} {T : VarType} (t : Term σ V T) {ρ : Pos → Pos} (h : κ.On V X)
      (hρ : ∀ q, L'.Has q → ρ q = q) (hV : ∀ r, V.tree.Typed r → L.Typed r ∧ ρ r.pos = r.pos)
      (hX : ∀ q, L'.Has q → X.tree.Has q) :
      SubE.CompT κ L L' (.tm V T t ρ fun r => r.name) (.tm X T (t.subst κ h) ρ fun r => r.name)
  | body {z z' : VarSymb} {V X : View} {T : VarType} (t : Term σ V T) {ρ : Pos → Pos}
      (h : κ.On V X) (hρ : ∀ q, L'.Has q → ρ q = q)
      (hV : ∀ r, V.tree.Typed r → L.Typed r ∧ ρ r.pos = r.pos)
      (hX : ∀ q, L'.Has q → X.tree.Has q) (hz : z' = (κ.at z).wIdx) :
      SubE.CompT κ L L' (.body z V T t ρ fun r => r.name)
        (.body z' X T (t.subst κ h) ρ fun r => r.name)

/-- `κ` after `θ` on the roots of a tree. -/
def Subst.CompTOn (κ θ θ' : Subst σ) (L L' : Tree) (L₀ : Tree) : Prop :=
  ∀ r, L₀.Typed r → SubE.CompT κ L L' (θ.root r) (θ'.root r)

namespace SubE.CompT

variable {κ : Subst σ} {L L' : Tree}

/-- A step into a term of the base type: nothing. -/
theorem _root_.V13.SubE.projTm_var {X : View} {ρ : Pos → Pos} {ν : Root → Name}
    (t : Term σ X .Var) (s : Step) : SubE.projTm X ρ ν .Var t s = .hide := by
  cases t <;> cases s <;> rfl

/-- A step into a term entry, and into its image. -/
theorem projTm {V X : View} {T : VarType} (t : Term σ V T) {ρ : Pos → Pos} (h : κ.On V X)
    (hρ : ∀ q, L'.Has q → ρ q = q) (hV : ∀ r, V.tree.Typed r → L.Typed r ∧ ρ r.pos = r.pos)
    (hX : ∀ q, L'.Has q → X.tree.Has q) (hin : ∀ r, L.Typed r → (κ.root r).In L') (s : Step) :
    SubE.CompT κ L L' (SubE.projTm V ρ (fun r => r.name) T t s)
      (SubE.projTm X ρ (fun r => r.name) T (t.subst κ h) s) := by
  have hn : ∀ q, L'.Has q → q ≠ V.new := fun q hq e =>
    X.not_has_new (by rw [← h.new, ← e]; exact hX q hq)
  have hρ' : ∀ l q, L'.Has q → upd ρ V.new l q = q := fun l q hq => by
    rw [upd_ne (hn q hq)]; exact hρ q hq
  have hV' : ∀ l r, (V.push true).tree.Typed r → L.Typed r ∧ upd ρ V.new l r.pos = r.pos :=
    fun l r hr => by
      obtain ⟨hr, hne⟩ := View.typed_push_ne hr
      rw [upd_ne hne]
      exact hV r hr
  have hX' : ∀ q, L'.Has q → (X.push true).tree.Has q := fun q hq =>
    (X.tree_push true).sk.has _ (hX q hq)
  cases t with
  | pair a b =>
      cases s
      · exact .tm a h hρ hV hX
      · exact .tm b h hρ hV hX
      · exact .hide
      · exact .hide
  | boxtm a =>
      cases s with
      | box l =>
          change SubE.CompT κ L L' (.tm _ _ a (upd ρ V.new l) _)
            (.tm _ _ (a.subst κ (h.push true)) (upd ρ X.new l) _)
          rw [← h.new]
          exact .tm a (h.push true) (hρ' l) (hV' l) hX'
      | _ => exact .hide
  | diatm y hy a =>
      cases s with
      | dia l =>
          change SubE.CompT κ L L' (.body _ _ _ a (upd ρ V.new l) _)
            (.body _ _ _ (a.subst κ (h.pushW y hy _)) (upd ρ X.new l) _)
          rw [← h.new]
          refine .body a (h.pushW y hy _) (hρ' l) (fun r hr => hV' l r (View.typed_openW hr))
            (fun q hq => ((X.push true).le_openW _ _).tree.sk.has _ (hX' q hq)) ?_
          -- the witness: `κ`'s image of `y`, moved to `l`
          have hm : SubE.Moved (upd ρ V.new l) (fun r => r.name) (κ.at y)
              (κ.at (y.move (upd ρ V.new l) fun r => r.name)) := by
            refine SubE.Moved.at (L := (V.push true).tree) (fun r hr => ?_) (fun _ _ => rfl)
              (hy.elim fun _ h => h.1.2.typed) (hy.elim fun _ h => h.1.2.all)
            obtain ⟨hL, hp⟩ := hV' l r hr
            have : (⟨upd ρ V.new l r.pos, r.name⟩ : Root) = r := by rw [hp]
            rw [this]
            exact SubE.Moved.refl (hρ' l) (hin r hL)
          exact (hy.elim fun _ hX₀ => hm.wIdx ((h.push true).ok.fitsW hX₀.1.2)).symm
      | _ => exact .hide
  | var v hv => cases s <;> (rw [SubE.projTm_var (X := X)]; exact .hide)
  | func f => cases s <;> exact .hide
  | unit => cases s <;> exact .hide

/-- ⭐**Steps keep "`κ` after".** -/
theorem proj {e e' : SubE σ} (h : SubE.CompT κ L L' e e')
    (hin : ∀ r, L.Typed r → (κ.root r).In L') (s : Step) :
    SubE.CompT κ L L' (e.proj s) (e'.proj s) := by
  cases h with
  | hide => exact .hide
  | ren w hw => subst hw; exact .ren _ rfl
  | tm t h hρ hV hX => exact projTm t h hρ hV hX hin s
  | body t h hρ hV hX _ => exact projTm t h hρ hV hX hin s

end SubE.CompT

/-- "`κ` after", at every address. -/
theorem Subst.CompTOn.at {κ θ θ' : Subst σ} {L L' L₀ : Tree} (hc : κ.CompTOn θ θ' L L' L₀)
    (hin : ∀ r, L.Typed r → (κ.root r).In L') :
    ∀ {v : VarSymb}, L₀.Typed v.rt → SubE.CompT κ L L' (θ.at v) (θ'.at v)
  | .root r, hr => hc r hr
  | .step v s, hr => (Subst.CompTOn.at hc hin (v := v) hr).proj hin s

namespace SubE.CompT

variable {κ : Subst σ} {L L' : Tree}

/-- ⭐**An entry's term, substituted, is the composed entry's.** -/
theorem toTerm {W Y : View} (hκ : κ.On W Y) {e e' : SubE σ} (hc : SubE.CompT κ L L' e e')
    (hin : ∀ r, L.Typed r → (κ.root r).In L') {T : VarType} (he : e.Fits W.tree W.focus T)
    (he' : e'.Fits Y.tree Y.focus T) : Term.subst κ hκ (e.toTerm W T he) = e'.toTerm Y T he' := by
  cases hc with
  | hide => exact he.elim
  | ren w hw =>
      subst hw
      exact Term.subst_eta κ T hκ w he
  | tm t h hρ hV hX =>
      obtain ⟨rfl, h₁, h₂⟩ := he
      obtain ⟨_, h₁', h₂'⟩ := he'
      refine (Term.move_subst h hκ ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ (fun _ _ => rfl) (fun r hr => ?_) t).symm
      obtain ⟨hL, hp⟩ := hV r hr
      rw [hp]
      exact SubE.Moved.refl hρ (hin r hL)
  | body t h hρ hV hX _ =>
      obtain ⟨rfl, h₁, h₂, -⟩ := he
      obtain ⟨_, h₁', h₂', -⟩ := he'
      refine (Term.move_subst h hκ ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ (fun _ _ => rfl) (fun r hr => ?_) t).symm
      obtain ⟨hL, hp⟩ := hV r hr
      rw [hp]
      exact SubE.Moved.refl hρ (hin r hL)

/-- The composed witness. -/
theorem wIdx {e e' : SubE σ} (h : SubE.CompT κ L L' e e') {M : Tree} {p : Pos} {X : VarType}
    (he : e.FitsW M p X) : (κ.at e.wIdx).wIdx = e'.wIdx := by
  cases h with
  | hide => exact he.elim
  | ren w hw => rw [hw]; rfl
  | tm _ _ _ _ _ => exact he.elim
  | body _ _ _ _ _ hz => exact hz.symm

end SubE.CompT

/-! ## Substituting twice -/

mutual
  theorem Func.subst_subst {κ θ θ' : Subst σ} {L L' : Tree} {V W X : View} (hθ : θ.On V W)
      (hκ : κ.On W X) (hθ' : θ'.On V X) (hc : κ.CompTOn θ θ' L L' V.tree)
      (hin : ∀ r, L.Typed r → (κ.root r).In L') :
      {n : ℕ} → (g : Func σ V n) → Func.subst κ hκ (Func.subst θ hθ g) = Func.subst θ' hθ' g
    | _, .F _ => rfl
    | _, .eval g t => by
        simp only [Func.subst, Func.subst_subst hθ hκ hθ' hc hin g,
          Term.subst_subst hθ hκ hθ' hc hin t]

  /-- ⭐**Substituting by `θ` then `κ` is substituting by `κ` after `θ`**, term entries
      included. -/
  theorem Term.subst_subst {κ θ θ' : Subst σ} {L L' : Tree} {V W X : View} (hθ : θ.On V W)
      (hκ : κ.On W X) (hθ' : θ'.On V X) (hc : κ.CompTOn θ θ' L L' V.tree)
      (hin : ∀ r, L.Typed r → (κ.root r).In L') :
      {T : VarType} → (t : Term σ V T) → Term.subst κ hκ (Term.subst θ hθ t) = Term.subst θ' hθ' t
    | _, .var v hv => (hc.at hin hv.2.typed).toTerm hκ hin _ _
    | _, .func f => by simp only [Term.subst, Func.subst_subst hθ hκ hθ' hc hin f]
    | _, .unit => rfl
    | _, .pair s t => by
        simp only [Term.subst, Term.subst_subst hθ hκ hθ' hc hin s,
          Term.subst_subst hθ hκ hθ' hc hin t]
    | _, .boxtm t => by
        simp only [Term.subst]
        exact congrArg _ (Term.subst_subst _ _ _ (fun r hr => hc r (View.typed_push hr)) hin t)
    | _, .diatm y hy t => by
        have hcp : κ.CompTOn θ θ' L L' (V.push true).tree := fun r hr => hc r (View.typed_push hr)
        have hw : (κ.at (θ.at y).wIdx).wIdx = (θ'.at y).wIdx := hy.elim fun _ h =>
          (hcp.at hin h.1.2.typed).wIdx ((hθ.push true).ok.fitsW h.1.2)
        have hy₁ := hθ.poss hy
        have k : θ'.On (V.pushW y hy) (X.pushW _ (hκ.poss hy₁)) :=
          (hθ'.pushW y hy (hθ'.poss hy)).mono ((X.push true).openW_le_of_eq hw.symm _ _)
        simp only [Term.subst]
        rw [Term.subst_subst _ _ k
          (fun r hr => hcp r (View.typed_openW (hy := View.Poss.wit hy) hr)) hin t]
        refine Term.diatm_congr hw _ _ ?_
        rw [Term.subst_mono_both (.refl _) _ k (hθ'.pushW y hy (hθ'.poss hy)) (fun _ _ => rfl),
          Term.mono_self]
end

theorem Rel.subst_subst {κ θ θ' : Subst σ} {L L' : Tree} {V W X : View} (hθ : θ.On V W)
    (hκ : κ.On W X) (hθ' : θ'.On V X) (hc : κ.CompTOn θ θ' L L' V.tree)
    (hin : ∀ r, L.Typed r → (κ.root r).In L') :
    {n : ℕ} → (ρ : Rel σ V n) → Rel.subst κ hκ (Rel.subst θ hθ ρ) = Rel.subst θ' hθ' ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.subst, Rel.subst_subst hθ hκ hθ' hc hin ρ,
        Term.subst_subst hθ hκ hθ' hc hin t]

/-! ### Under a binder -/

/-- "`κ` after" survives a change of `κ` at a root that is new for the target. -/
theorem SubE.CompT.set {κ : Subst σ} {L L' M : Tree} {r₀ : Root} (hn : ¬ M.Typed r₀)
    (hLM : L.Le M) {e e' : SubE σ} (hc : SubE.CompT κ L L' e e') {p : Pos} {T : VarType}
    (hf : e.Fits M p T ∨ e.FitsW M p T) (e₀ : SubE σ) : SubE.CompT (κ.set r₀ e₀) L L' e e' := by
  have hne : ∀ r, L.Typed r → r ≠ r₀ := fun r hr e => hn (e ▸ hLM.typed hr)
  cases hc with
  | hide => exact .hide
  | ren w hw =>
      refine .ren w (hw.trans (Subst.at_set fun e => hn ?_).symm)
      rw [← e]
      exact hf.elim (fun h => h.2.typed) fun h => h.2.typed
  | @tm V X T t ρ h hρ hV hX =>
      have eq : ∀ r, V.tree.Typed r → κ.root r = (κ.set r₀ e₀).root r := fun r hr =>
        (Subst.set_ne (hne r (hV r hr).1)).symm
      have h' := h.congr eq
      have k := Term.subst_mono_both (View.Le.refl _) (View.Le.refl _) h h' eq t
      rw [Term.mono_self, Term.mono_self] at k
      rw [k]
      exact .tm t h' hρ hV hX
  | @body z z' V X T t ρ h hρ hV hX hz =>
      have eq : ∀ r, V.tree.Typed r → κ.root r = (κ.set r₀ e₀).root r := fun r hr =>
        (Subst.set_ne (hne r (hV r hr).1)).symm
      have h' := h.congr eq
      have k := Term.subst_mono_both (View.Le.refl _) (View.Le.refl _) h h' eq t
      rw [Term.mono_self, Term.mono_self] at k
      rw [k]
      refine .body t h' hρ hV hX (hz.trans ?_)
      have hz₀ : M.Typed z.rt := hf.elim (fun h => h.2.2.2.1.elim fun _ hZ => hZ.typed)
        fun h => h.2.1.elim fun _ hZ => hZ.typed
      rw [Subst.at_set fun e => hn (by rw [← e]; exact hz₀)]

/-- ⭐**"`κ` after" passes under a binder.** -/
theorem Subst.CompTOn.bind {κ θ θ' : Subst σ} {L L' : Tree} {Γ Δ Ω : Ctx} (hθ : θ.OnC Γ Δ)
    (hLΔ : L.Le Δ.tree) (hc : κ.CompTOn θ θ' L L' Γ.tree) (T : VarType) :
    (κ.under Δ Ω).CompTOn (θ.under Γ Δ) (θ'.under Γ Ω) L L' (Γ.bind T).tree := fun r hr => by
  by_cases h : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · unfold Subst.under
    rw [h, Subst.set_self, Subst.set_self]
    exact .ren _ (Subst.set_self _ _ _).symm
  · have ht := Ctx.typed_bind hr h
    unfold Subst.under
    rw [Subst.set_ne h, Subst.set_ne h]
    obtain ⟨U, hU⟩ := hθ.view.ok.typed ht
    exact (hc r ht).set (fun ht => Δ.slots.ne ht Δ.focus rfl) hLΔ hU _

/-- `κ`'s entries stay in the base target, under a binder. -/
theorem Subst.under_in {κ : Subst σ} {L L' : Tree} {Δ Ω : Ctx} (hLΔ : L.Le Δ.tree)
    (hin : ∀ r, L.Typed r → (κ.root r).In L') :
    ∀ r, L.Typed r → ((κ.under Δ Ω).root r).In L' := fun r hr => by
  unfold Subst.under
  rw [Subst.set_ne fun e => Δ.slots.ne (hLΔ.typed hr) Δ.focus e]
  exact hin r hr

/-- "`κ` after" passes under a binder at a walk node. -/
theorem Subst.CompTOn.bindAt {κ θ θ' : Subst σ} {L L' : Tree} {Γ Δ Ω : Ctx} (hθ : θ.OnC Γ Δ)
    (hLΔ : L.Le Δ.tree) (hc : κ.CompTOn θ θ' L L' Γ.tree) {i : ℕ} (hi : i ≤ Γ.past.length)
    (T : VarType) :
    (κ.underAt Δ Ω i).CompTOn (θ.underAt Γ Δ i) (θ'.underAt Γ Ω i) L L' (Γ.bindAt i T).tree :=
  fun r hr => by
  by_cases h : r = ⟨Γ.node i, .bnd Γ.sd⟩
  · unfold Subst.underAt
    rw [h, Subst.set_self, ← hθ.node hi, Subst.set_self]
    exact .ren _ (Subst.set_self _ _ _).symm
  · have ht := Ctx.typed_bindAt hr h
    unfold Subst.underAt
    rw [Subst.set_ne h, Subst.set_ne h]
    obtain ⟨U, hU⟩ := hθ.view.ok.typed ht
    exact (hc r ht).set (fun ht => Δ.slots.ne ht (Δ.node i) rfl) hLΔ hU _

/-- `κ`'s entries stay in the base target, under a binder at a walk node. -/
theorem Subst.underAt_in {κ : Subst σ} {L L' : Tree} {Δ Ω : Ctx} (hLΔ : L.Le Δ.tree) (i : ℕ)
    (hin : ∀ r, L.Typed r → (κ.root r).In L') :
    ∀ r, L.Typed r → ((κ.underAt Δ Ω i).root r).In L' := fun r hr => by
  unfold Subst.underAt
  rw [Subst.set_ne fun e => Δ.slots.ne (hLΔ.typed hr) (Δ.node i) e]
  exact hin r hr

/-- ⭐⭐**Substituting a formula by `θ` then `κ` is substituting it by `κ` after `θ`**, term
    entries included. -/
theorem WFF.subst_subst {Γ : Ctx} (φ : WFF σ Γ) : ∀ {κ θ θ' : Subst σ} {L L' : Tree} {Δ Ω : Ctx}
    (hθ : θ.OnC Γ Δ) (hκ : κ.OnC Δ Ω) (hθ' : θ'.OnC Γ Ω), L.Le Δ.tree →
    κ.CompTOn θ θ' L L' Γ.tree → (∀ r, L.Typed r → (κ.root r).In L') →
    WFF.subst κ hκ (WFF.subst θ hθ φ) = WFF.subst θ' hθ' φ := by
  induction φ with
  | atom ρ =>
      intro κ θ θ' L L' Δ Ω hθ hκ hθ' hLΔ hc hin
      simp only [WFF.subst, Rel.subst_subst hθ.view hκ.view hθ'.view hc hin]
  | eq s t =>
      intro κ θ θ' L L' Δ Ω hθ hκ hθ' hLΔ hc hin
      simp only [WFF.subst, Term.subst_subst hθ.view hκ.view hθ'.view hc hin]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ =>
      intro κ θ θ' L L' Δ Ω hθ hκ hθ' hLΔ hc hin
      simp only [WFF.subst, i₁ hθ hκ hθ' hLΔ hc hin, i₂ hθ hκ hθ' hLΔ hc hin]
  | or φ ψ i₁ i₂ =>
      intro κ θ θ' L L' Δ Ω hθ hκ hθ' hLΔ hc hin
      simp only [WFF.subst, i₁ hθ hκ hθ' hLΔ hc hin, i₂ hθ hκ hθ' hLΔ hc hin]
  | imp φ ψ i₁ i₂ =>
      intro κ θ θ' L L' Δ Ω hθ hκ hθ' hLΔ hc hin
      simp only [WFF.subst, i₁ hθ hκ hθ' hLΔ hc hin, i₂ hθ hκ hθ' hLΔ hc hin]
  | allAt i hi T φ ih =>
      intro κ θ θ' L L' Δ Ω hθ hκ hθ' hLΔ hc hin
      simp only [WFF.subst]
      exact congrArg _ (ih _ _ _ (hLΔ.trans (Δ.toView.le_bindAt (Δ.node i) Δ.sd Δ.slots T).tree)
        (hc.bindAt hθ hLΔ hi T) (Subst.underAt_in hLΔ i hin))
  | exAt i hi T φ ih =>
      intro κ θ θ' L L' Δ Ω hθ hκ hθ' hLΔ hc hin
      simp only [WFF.subst]
      exact congrArg _ (ih _ _ _ (hLΔ.trans (Δ.toView.le_bindAt (Δ.node i) Δ.sd Δ.slots T).tree)
        (hc.bindAt hθ hLΔ hi T) (Subst.underAt_in hLΔ i hin))
  | box φ ih =>
      intro κ θ θ' L L' Δ Ω hθ hκ hθ' hLΔ hc hin
      simp only [WFF.subst]
      exact congrArg _ (ih _ _ _ (hLΔ.trans (Δ.toView.tree_push false))
        (fun r hr => hc r (View.typed_push (f := false) hr)) hin)
  | optx y hy φ ih =>
      intro κ θ θ' L L' Δ Ω hθ hκ hθ' hLΔ hc hin
      have hw : (κ.at (θ.at y).wIdx).wIdx = (θ'.at y).wIdx := hy.elim fun _ h =>
        (hc.at hin h.2.typed).wIdx (hθ.view.ok.fitsW h.2)
      have hy₁ := hθ.view.wit hy
      have hy₂ := hθ'.view.wit hy
      have k : θ'.OnC (_ : Ctx) (Ω.openW _ (hκ.view.wit hy₁)) :=
        (hθ'.openW y hy hy₂).mono (Ω.openW_le_of_eq hw.symm _ _)
      simp only [WFF.subst]
      rw [ih _ _ k (hLΔ.trans (Δ.le_openW _ hy₁).view.tree)
        (fun r hr => hc r (View.typed_openW (hy := hy) hr)) hin]
      refine WFF.optx_congr hw _ _ ?_
      exact WFF.mono_subst φ _ k (hθ'.openW y hy hy₂)
  | up hh φ ih =>
      intro κ θ θ' L L' Δ Ω hθ hκ hθ' hLΔ hc hin
      simp only [WFF.subst]
      exact congrArg _ (ih _ _ _ hLΔ hc hin)

/-- ⭐⭐**Instantiation commutes with substitution**: substituting an instance is instantiating the
    substituted body at the substituted term. -/
theorem WFF.subst_inst' {κ : Subst σ} {Γ Δ : Ctx} (h : κ.OnC Γ Δ) {T : VarType}
    (φ : WFF σ (Γ.bind T)) (t : Term σ Γ.toView T) :
    WFF.subst κ h (φ.inst t) =
      (WFF.subst (κ.under Γ Δ) (h.bind T) φ).inst (Term.subst κ h.view t) := by
  have e := WFF.subst_inst h (Ctx.Le.refl Δ) φ (Term.subst κ h.view t)
  rw [WFF.mono_self] at e
  rw [e]
  unfold WFF.inst
  refine WFF.subst_subst φ _ h _ (L := Γ.tree) (L' := Δ.tree) (.refl _) (fun r hr => ?_)
    fun r hr => h.view.ok.rootIn hr
  unfold Subst.inst
  by_cases hs : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · rw [hs, Subst.set_self, Subst.set_self]
    exact .tm t h.view (fun _ _ => rfl) (fun r hr => ⟨hr, rfl⟩) fun _ h => h
  · rw [Subst.set_ne hs, Subst.set_ne hs]
    exact .ren _ rfl

/-- ⭐⭐**Instantiation at a walk node commutes with substitution.** -/
theorem WFF.subst_instAt' {κ : Subst σ} {Γ Δ : Ctx} (h : κ.OnC Γ Δ) {i : ℕ}
    (hi : i ≤ Γ.past.length) {T : VarType} (φ : WFF σ (Γ.bindAt i T))
    (t : Term σ (Γ.toView.at (Γ.node i) (Γ.has_node i)) T) :
    WFF.subst κ h (φ.instAt t) =
      (WFF.subst (κ.underAt Γ Δ i) (h.bindAt hi T) φ).instAt (Term.subst κ (h.atNode hi) t) := by
  have e := WFF.subst_instAt h (Ctx.Le.refl Δ) hi φ (Term.subst κ (h.atNode hi) t)
  rw [WFF.mono_self] at e
  rw [e]
  unfold WFF.instAt
  refine WFF.subst_subst φ _ h _ (L := Γ.tree) (L' := Δ.tree) (.refl _) (fun r hr => ?_)
    fun r hr => h.view.ok.rootIn hr
  unfold Subst.instAt
  by_cases hs : r = ⟨Γ.node i, .bnd Γ.sd⟩
  · rw [hs, Subst.set_self, Subst.set_self]
    exact .tm t (h.atNode hi) (fun _ _ => rfl) (fun r hr => ⟨hr, rfl⟩) fun _ h => h
  · rw [Subst.set_ne hs, Subst.set_ne hs]
    exact .ren _ rfl

end V13
