import QML.QML_v13_SeqMap
import QML.QML_v13_Size

/-!
# QML v13 — identity in tree sequents

Spec §5.19, step 4.  `ax` closes atoms only (up to `≈`); identity for every formula is derived,
cut-free, by induction on its size (`Der.idSame`).  Two hypotheses **read alike** (`Hyp.Same`) when,
read on the tree, both extend to one place and route where they read the same: route extension in
either direction, so the induction passes through `→`, whose antecedent changes sides.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## A moved formula has its source's top former -/

section inv

variable {Γ Γ' Λ : Ctx} {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} {A : Γ.Moves ρ Λ ν}
  {B : Γ'.Moves ρ' Λ ν'}

theorem WFF.move_inv_top {χ : WFF σ Γ'} (h : (WFF.top : WFF σ Γ).move A = χ.move B) :
    χ = .top := by
  cases χ <;> first | rfl | cases h

theorem WFF.move_inv_and {a b : WFF σ Γ} {χ : WFF σ Γ'} (h : (WFF.and a b).move A = χ.move B) :
    ∃ a' b', χ = .and a' b' ∧ a.move A = a'.move B ∧ b.move A = b'.move B := by
  cases χ <;> try cases h
  case and a' b' => injection h with _ h₁ h₂; exact ⟨a', b', rfl, h₁, h₂⟩

theorem WFF.move_inv_or {a b : WFF σ Γ} {χ : WFF σ Γ'} (h : (WFF.or a b).move A = χ.move B) :
    ∃ a' b', χ = .or a' b' ∧ a.move A = a'.move B ∧ b.move A = b'.move B := by
  cases χ <;> try cases h
  case or a' b' => injection h with _ h₁ h₂; exact ⟨a', b', rfl, h₁, h₂⟩

theorem WFF.move_inv_imp {a b : WFF σ Γ} {χ : WFF σ Γ'} (h : (WFF.imp a b).move A = χ.move B) :
    ∃ a' b', χ = .imp a' b' ∧ a.move A = a'.move B ∧ b.move A = b'.move B := by
  cases χ <;> try cases h
  case imp a' b' => injection h with _ h₁ h₂; exact ⟨a', b', rfl, h₁, h₂⟩

theorem WFF.move_inv_all {m : ℕ} {hm : m ≤ Γ.past.length} {T : VarType}
    {φ : WFF σ (Γ.bindAt m T)} {χ : WFF σ Γ'} (h : (WFF.allAt m hm T φ).move A = χ.move B) :
    ∃ hm' φ', χ = .allAt m hm' T φ' ∧ φ.move (A.bindAt hm T) = φ'.move (B.bindAt hm' T) := by
  cases χ <;> try cases h
  case allAt m' T' hm' φ' =>
    injection h with _ h₁ h₂ h₃
    subst h₁ h₂
    exact ⟨hm', φ', rfl, eq_of_heq h₃⟩

theorem WFF.move_inv_ex {m : ℕ} {hm : m ≤ Γ.past.length} {T : VarType}
    {φ : WFF σ (Γ.bindAt m T)} {χ : WFF σ Γ'} (h : (WFF.exAt m hm T φ).move A = χ.move B) :
    ∃ hm' φ', χ = .exAt m hm' T φ' ∧ φ.move (A.bindAt hm T) = φ'.move (B.bindAt hm' T) := by
  cases χ <;> try cases h
  case exAt m' T' hm' φ' =>
    injection h with _ h₁ h₂ h₃
    subst h₁ h₂
    exact ⟨hm', φ', rfl, eq_of_heq h₃⟩

theorem WFF.move_inv_box {φ : WFF σ Γ.push} {χ : WFF σ Γ'} (h : (WFF.box φ).move A = χ.move B) :
    ∃ φ', χ = .box φ' ∧ φ.move A.push = φ'.move B.push := by
  cases χ <;> try cases h
  case box φ' => injection h with _ h₁; exact ⟨φ', rfl, h₁⟩

theorem WFF.move_inv_up {hh : Γ.past ≠ []} {φ : WFF σ (Γ.down hh)} {χ : WFF σ Γ'}
    (h : (WFF.up hh φ).move A = χ.move B) :
    ∃ (hh' : Γ'.past ≠ []) (φ' : WFF σ (Γ'.down hh')), χ = .up hh' φ' ∧
      φ.move (A.down hh (A.past_ne hh)) = φ'.move (B.down hh' (A.past_ne hh)) := by
  cases χ <;> try cases h
  case up hh' φ' => injection h with _ h₁; exact ⟨hh', φ', rfl, h₁⟩

theorem WFF.move_inv_optx {y : VarSymb} {hy : ∃ X, Γ.Wit y X} {φ : WFF σ (Γ.openW y hy)}
    {χ : WFF σ Γ'} (h : (WFF.optx y hy φ).move A = χ.move B) :
    ∃ (y' : VarSymb) (hy' : ∃ X, Γ'.Wit y' X) (φ' : WFF σ (Γ'.openW y' hy')),
      χ = .optx y' hy' φ' ∧ y.move ρ ν = y'.move ρ' ν' ∧
      HEq (φ.move (A.openW y hy (hy.imp fun _ => A.view.wit)))
        (φ'.move (B.openW y' hy' (hy'.imp fun _ => B.view.wit))) := by
  cases χ <;> try cases h
  case optx y' hy' φ' => injection h with _ h₁ h₃; exact ⟨y', hy', φ', rfl, h₁, h₃⟩

end inv

/-! ## Route extension, after the operations of the rules -/

/-- Route extension, one step back. -/
theorem Ctx.Inc.down {Γ Γ' : Ctx} (h : Γ.Inc Γ') (hh : Γ.past ≠ []) (hh' : Γ'.past ≠ []) :
    (Γ.down hh).Inc (Γ'.down hh') := by
  have key : ∀ {P P' : List Pos} (_ : P <+: P') (hP : P ≠ []) (hP' : P' ≠ []),
      P'.head hP' = P.head hP ∧ P.tail <+: P'.tail := by
    intro P P' h hP hP'
    cases P with
    | nil => exact absurd rfl hP
    | cons a P =>
        obtain ⟨t, rfl⟩ := h
        exact ⟨rfl, List.prefix_append _ _⟩
  obtain ⟨h₁, h₂⟩ := key h.past hh hh'
  exact ⟨⟨h.view.tree, h₁.symm⟩, h.sd, h₂⟩

/-! ## Hypotheses that read alike -/

/-- ⭐**Two hypotheses read alike**: read on the tree, both extend to one place and route `Λ` of
    the tree where they read the same. -/
def Hyp.Same (C : Ctx) (x y : Hyp σ) : Prop :=
  ∃ (hx : x.1.In C) (hy : y.1.In C) (Λ : Ctx) (_ : Λ.In C) (i : (x.1.on C hx).Inc Λ)
    (j : (y.1.on C hy).Inc Λ), (x.2.wk (Ctx.inc_on hx)).wk i = (y.2.wk (Ctx.inc_on hy)).wk j

namespace Hyp.Same

variable {C : Ctx} {x y : Hyp σ}

theorem symm : Hyp.Same C x y → Hyp.Same C y x
  | ⟨hx, hy, Λ, hΛ, i, j, e⟩ => ⟨hy, hx, Λ, hΛ, j, i, e.symm⟩

/-- Route extension reads alike. -/
theorem of_ext (E : Hyp.Ext C x y) : Hyp.Same C x y :=
  ⟨E.hx, E.hy, _, Proof.on_in _ E.hy, E.inc, (Ctx.inc_on (Proof.on_in _ E.hy)).trans
    ⟨⟨.refl _, rfl⟩, rfl, List.prefix_refl _⟩, by rw [E.eq, WFF.wk_wk]⟩

/-- ⭐Alike hypotheses are equivalent: each extends to the common reading. -/
theorem equiv (h : Hyp.Same C x y) : Nonempty (Hyp.Equiv C x y) := by
  obtain ⟨hx, hy, Λ, hΛ, i, j, e⟩ := h
  have ix : (x.1.on C hx).Inc (Λ.on C hΛ) := i.trans (Ctx.inc_on hΛ)
  have iy : (y.1.on C hy).Inc (Λ.on C hΛ) := j.trans (Ctx.inc_on hΛ)
  have E₁ : Hyp.Ext C x ⟨Λ, (x.2.wk (Ctx.inc_on hx)).wk i⟩ :=
    ⟨hx, hΛ, ix, by dsimp only; rw [WFF.wk_wk, WFF.wk_wk, WFF.wk_wk]⟩
  have E₂ : Hyp.Ext C y ⟨Λ, (x.2.wk (Ctx.inc_on hx)).wk i⟩ :=
    ⟨hy, hΛ, iy, by dsimp only; rw [e, WFF.wk_wk, WFF.wk_wk, WFF.wk_wk]⟩
  exact ⟨.trans (.ext E₁) (.symm (.ext E₂))⟩

/-- The common reading, as one move of each formula. -/
theorem eq' (h : Hyp.Same C x y) : ∃ (hx : x.1.In C) (hy : y.1.In C) (Λ : Ctx) (_ : Λ.In C)
    (i : (x.1.on C hx).Inc Λ) (j : (y.1.on C hy).Inc Λ),
    x.2.wk ((Ctx.inc_on hx).trans i) = y.2.wk ((Ctx.inc_on hy).trans j) := by
  obtain ⟨hx, hy, Λ, hΛ, i, j, e⟩ := h
  exact ⟨hx, hy, Λ, hΛ, i, j, by rw [WFF.wk_wk, WFF.wk_wk] at e; exact e⟩

/-- Components at the same contexts, read alike along the same extensions. -/
theorem comp {Γ Γ' : Ctx} {a : WFF σ Γ} {a' : WFF σ Γ'} {hx : Γ.In C} {hy : Γ'.In C} {Λ : Ctx}
    (hΛ : Λ.In C) (i : (Γ.on C hx).Inc Λ) (j : (Γ'.on C hy).Inc Λ)
    (e : a.wk ((Ctx.inc_on hx).trans i) = a'.wk ((Ctx.inc_on hy).trans j)) :
    Hyp.Same C ⟨Γ, a⟩ ⟨Γ', a'⟩ :=
  ⟨hx, hy, Λ, hΛ, i, j, by rw [WFF.wk_wk, WFF.wk_wk]; exact e⟩

end Hyp.Same

/-! ## Identity -/

namespace Der

/-- ⭐⭐**Identity, derived**: hypotheses on both sides that read alike give a cut-free
    derivation, by induction on the size. -/
theorem idSame {k : Bool} : ∀ (n : ℕ) {C : Ctx} {Δ Θ : List (Hyp σ)} {x y : Hyp σ},
    x.2.sz < n → Hyp.Same C x y → x ∈ Δ → y ∈ Θ → Nonempty (Der σ k C Δ Θ)
  | 0, _, _, _, _, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, C, Δ, Θ, ⟨Γ, φ⟩, ⟨Γ', χ⟩, hn, hS, hl, hr => by
      obtain ⟨hx, hy, Λ, hΛ, i, j, e⟩ := hS.eq'
      dsimp only at hx hy i j e hn hS
      cases φ with
      | atom r =>
          obtain ⟨q⟩ := hS.equiv
          exact ⟨.ax (x := ⟨Γ, .atom r⟩) trivial hl hr q⟩
      | eq s t =>
          obtain ⟨q⟩ := hS.equiv
          exact ⟨.ax (x := ⟨Γ, .eq s t⟩) trivial hl hr q⟩
      | bot => exact ⟨.botL hl⟩
      | top =>
          obtain rfl := WFF.move_inv_top e
          exact ⟨.topR hr⟩
      | and a b =>
          obtain ⟨a', b', rfl, ea, eb⟩ := WFF.move_inv_and e
          have hsz : a.sz < n ∧ b.sz < n := by simp only [WFF.sz] at hn; omega
          obtain ⟨d₁⟩ := idSame n (x := ⟨Γ, a⟩) (y := ⟨Γ', a'⟩)
            (Δ := ⟨Γ, a⟩ :: ⟨Γ, b⟩ :: Δ) (Θ := ⟨Γ', a'⟩ :: Θ) hsz.1 (.comp hΛ i j ea)
            List.mem_cons_self List.mem_cons_self
          obtain ⟨d₂⟩ := idSame n (x := ⟨Γ, b⟩) (y := ⟨Γ', b'⟩)
            (Δ := ⟨Γ, a⟩ :: ⟨Γ, b⟩ :: Δ) (Θ := ⟨Γ', b'⟩ :: Θ) hsz.2 (.comp hΛ i j eb)
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          exact ⟨.andR hr (.andL hl d₁) (.andL hl d₂)⟩
      | or a b =>
          obtain ⟨a', b', rfl, ea, eb⟩ := WFF.move_inv_or e
          have hsz : a.sz < n ∧ b.sz < n := by simp only [WFF.sz] at hn; omega
          obtain ⟨d₁⟩ := idSame n (x := ⟨Γ, a⟩) (y := ⟨Γ', a'⟩)
            (Δ := ⟨Γ, a⟩ :: Δ) (Θ := ⟨Γ', a'⟩ :: ⟨Γ', b'⟩ :: Θ) hsz.1 (.comp hΛ i j ea)
            List.mem_cons_self List.mem_cons_self
          obtain ⟨d₂⟩ := idSame n (x := ⟨Γ, b⟩) (y := ⟨Γ', b'⟩)
            (Δ := ⟨Γ, b⟩ :: Δ) (Θ := ⟨Γ', a'⟩ :: ⟨Γ', b'⟩ :: Θ) hsz.2 (.comp hΛ i j eb)
            List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
          exact ⟨.orR hr (.orL hl d₁ d₂)⟩
      | imp a b =>
          obtain ⟨a', b', rfl, ea, eb⟩ := WFF.move_inv_imp e
          have hsz : a.sz < n ∧ b.sz < n := by simp only [WFF.sz] at hn; omega
          obtain ⟨d₁⟩ := idSame n (x := ⟨Γ', a'⟩) (y := ⟨Γ, a⟩)
            (Δ := ⟨Γ', a'⟩ :: Δ) (Θ := ⟨Γ, a⟩ :: ⟨Γ', b'⟩ :: Θ)
            (by rw [← WFF.sz_move a' ((Ctx.inc_on hy).trans j).moves, ← ea, WFF.sz_move];
                exact hsz.1)
            (Hyp.Same.comp hΛ i j ea).symm List.mem_cons_self List.mem_cons_self
          obtain ⟨d₂⟩ := idSame n (x := ⟨Γ, b⟩) (y := ⟨Γ', b'⟩)
            (Δ := ⟨Γ, b⟩ :: ⟨Γ', a'⟩ :: Δ) (Θ := ⟨Γ', b'⟩ :: Θ) hsz.2 (.comp hΛ i j eb)
            List.mem_cons_self List.mem_cons_self
          exact ⟨.impR hr (.impL (List.mem_cons_of_mem _ hl) d₁ d₂)⟩
      | up hh φ =>
          obtain ⟨hh', φ', rfl, eφ⟩ := WFF.move_inv_up e
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          have hΛh : Λ.past ≠ [] := ((Ctx.inc_on hx).trans i).moves.past_ne hh
          have hxd : (Γ.down hh).In C := ⟨hx.tree, hx.sd⟩
          have hyd : (Γ'.down hh').In C := ⟨hy.tree, hy.sd⟩
          obtain ⟨d⟩ := idSame n (x := ⟨Γ.down hh, φ⟩) (y := ⟨Γ'.down hh', φ'⟩)
            (Δ := ⟨Γ.down hh, φ⟩ :: Δ) (Θ := ⟨Γ'.down hh', φ'⟩ :: Θ) hsz
            (Hyp.Same.comp (hx := hxd) (hy := hyd) (Λ := Λ.down hΛh) ⟨hΛ.tree, hΛ.sd⟩
              (i.down hh hΛh) (j.down hh' hΛh) eφ)
            List.mem_cons_self List.mem_cons_self
          exact ⟨.upR hh' hr (.upL hh hl d)⟩
      | allAt m hm T φ =>
          obtain ⟨hm', φ', rfl, eφ⟩ := WFF.move_inv_all e
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          let D := (Γ'.on C hy).addEntryAt m (.decl T)
          have hC : C.In D :=
            ⟨((Γ'.on C hy).le_addEntryAt m _).view.tree, ((Γ'.on C hy).le_addEntryAt m _).sd⟩
          have hxD : Γ.In D := hx.trans hC
          have hΛD : Λ.In D := hΛ.trans hC
          have hfx : Γ.node m = Λ.node m := i.moves.node hm
          have hfy : Γ'.node m = Λ.node m := j.moves.node hm'
          have hmΛ : m ≤ Λ.past.length := hm.trans i.past.length_le
          have vI : (D.toView.at (D.node m) (D.has_node m)).Inc
              ((Γ.on D hxD).toView.at ((Γ.on D hxD).node m) ((Γ.on D hxD).has_node m)) :=
            ⟨Tree.Le.refl _, by change Γ'.node m = Γ.node m; rw [hfx, hfy]⟩
          let t : Term σ ((Γ.on D hxD).toView.at ((Γ.on D hxD).node m)
              ((Γ.on D hxD).has_node m)) T :=
            Term.wk vI (Ctx.freshTm (Γ'.on C hy) m T)
          have hLD : (Γ.on D hxD).In D := Proof.on_in _ hxD
          have i₁ : ((Γ.on D hxD).on D hLD).Inc (Λ.on D hΛD) :=
            ⟨⟨Tree.Le.refl _, i.view.focus⟩, rfl, i.past⟩
          have j₁ : (D.on D (Ctx.In.refl _)).Inc (Λ.on D hΛD) :=
            ⟨⟨Tree.Le.refl _, j.view.focus⟩, rfl, j.past⟩
          have eq : ((φ.move ((Ctx.inc_on hxD).moves.bindAt hm T)).instAt t).wk
              ((Ctx.inc_on hLD).trans i₁) =
              (φ'.move ((Ctx.inc_on hy).moves.bindAt hm' T)).instFreshAt.wk
              ((Ctx.inc_on (Ctx.In.refl D)).trans j₁) := by
            unfold WFF.instFreshAt WFF.wk
            rw [WFF.move_instAt (Γ := Γ.on D hxD) (i := m) _ hm _ t,
              WFF.move_instAt (Γ := D) (i := m) _ hm' _ (Ctx.freshTm (Γ'.on C hy) m T),
              ← WFF.wk_le]
            unfold WFF.wk
            congr 1
            · have P := ((Ctx.inc_on hx).trans i).moves
              have Q := ((Ctx.inc_on hy).trans j).moves
              have S := (Ctx.inc_on hΛD).moves.bindAt hmΛ T
              rw [WFF.move_square φ _ _ (P.bindAt hm T) S (fun _ _ => rfl) (fun _ _ => rfl), eφ,
                WFF.move_move φ' _ _ (((Ctx.inc_on hy).moves.bindAt hm' T).trans_le
                  (((Γ'.on C hy).le_addEntryAt m (.decl T)).bindAtN rfl T)) (fun _ _ => rfl)]
              exact WFF.move_square φ' (Q.bindAt hm' T) S _ _ (fun _ _ => rfl) (fun _ _ => rfl)
            · exact Term.move_move vI.moves _ _ (fun _ _ => rfl) _
          obtain ⟨d⟩ := idSame n
            (x := ⟨Γ.on D hxD, (φ.move ((Ctx.inc_on hxD).moves.bindAt hm T)).instAt t⟩)
            (y := ⟨D, (φ'.move ((Ctx.inc_on hy).moves.bindAt hm' T)).instFreshAt⟩)
            (Δ := ⟨Γ.on D hxD, (φ.move ((Ctx.inc_on hxD).moves.bindAt hm T)).instAt t⟩ :: Δ)
            (Θ := ⟨D, (φ'.move ((Ctx.inc_on hy).moves.bindAt hm' T)).instFreshAt⟩ :: Θ)
            (by rw [WFF.sz_instAt, WFF.sz_move]; exact hsz)
            (Hyp.Same.comp (hx := hLD) (hy := Ctx.In.refl D) (Λ := Λ.on D hΛD)
              (Proof.on_in _ hΛD) i₁ j₁ eq)
            List.mem_cons_self List.mem_cons_self
          exact ⟨.allR hr hy (.allL hl hxD t d)⟩
      | exAt m hm T φ =>
          obtain ⟨hm', φ', rfl, eφ⟩ := WFF.move_inv_ex e
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          let D := (Γ.on C hx).addEntryAt m (.decl T)
          have hC : C.In D :=
            ⟨((Γ.on C hx).le_addEntryAt m _).view.tree, ((Γ.on C hx).le_addEntryAt m _).sd⟩
          have hyD : Γ'.In D := hy.trans hC
          have hΛD : Λ.In D := hΛ.trans hC
          have hfx : Γ.node m = Λ.node m := i.moves.node hm
          have hfy : Γ'.node m = Λ.node m := j.moves.node hm'
          have hmΛ : m ≤ Λ.past.length := hm.trans i.past.length_le
          have vI : (D.toView.at (D.node m) (D.has_node m)).Inc
              ((Γ'.on D hyD).toView.at ((Γ'.on D hyD).node m) ((Γ'.on D hyD).has_node m)) :=
            ⟨Tree.Le.refl _, by change Γ.node m = Γ'.node m; rw [hfx, hfy]⟩
          let t : Term σ ((Γ'.on D hyD).toView.at ((Γ'.on D hyD).node m)
              ((Γ'.on D hyD).has_node m)) T :=
            Term.wk vI (Ctx.freshTm (Γ.on C hx) m T)
          have hLD : (Γ'.on D hyD).In D := Proof.on_in _ hyD
          have i₁ : (D.on D (Ctx.In.refl _)).Inc (Λ.on D hΛD) :=
            ⟨⟨Tree.Le.refl _, i.view.focus⟩, rfl, i.past⟩
          have j₁ : ((Γ'.on D hyD).on D hLD).Inc (Λ.on D hΛD) :=
            ⟨⟨Tree.Le.refl _, j.view.focus⟩, rfl, j.past⟩
          have eq : (φ.move ((Ctx.inc_on hx).moves.bindAt hm T)).instFreshAt.wk
              ((Ctx.inc_on (Ctx.In.refl D)).trans i₁) =
              ((φ'.move ((Ctx.inc_on hyD).moves.bindAt hm' T)).instAt t).wk
              ((Ctx.inc_on hLD).trans j₁) := by
            unfold WFF.instFreshAt WFF.wk
            rw [WFF.move_instAt (Γ := D) (i := m) _ hm _ (Ctx.freshTm (Γ.on C hx) m T),
              WFF.move_instAt (Γ := Γ'.on D hyD) (i := m) _ hm' _ t, ← WFF.wk_le]
            unfold WFF.wk
            congr 1
            · have P := ((Ctx.inc_on hx).trans i).moves
              have Q := ((Ctx.inc_on hy).trans j).moves
              have S := (Ctx.inc_on hΛD).moves.bindAt hmΛ T
              rw [WFF.move_move φ _ _ (((Ctx.inc_on hx).moves.bindAt hm T).trans_le
                  (((Γ.on C hx).le_addEntryAt m (.decl T)).bindAtN rfl T)) (fun _ _ => rfl),
                WFF.move_square φ _ _ (P.bindAt hm T) S (fun _ _ => rfl) (fun _ _ => rfl), eφ]
              exact WFF.move_square φ' (Q.bindAt hm' T) S _ _ (fun _ _ => rfl) (fun _ _ => rfl)
            · exact (Term.move_move vI.moves _ _ (fun _ _ => rfl) _).symm
          obtain ⟨d⟩ := idSame n
            (x := ⟨D, (φ.move ((Ctx.inc_on hx).moves.bindAt hm T)).instFreshAt⟩)
            (y := ⟨Γ'.on D hyD, (φ'.move ((Ctx.inc_on hyD).moves.bindAt hm' T)).instAt t⟩)
            (Δ := ⟨D, (φ.move ((Ctx.inc_on hx).moves.bindAt hm T)).instFreshAt⟩ :: Δ)
            (Θ := ⟨Γ'.on D hyD, (φ'.move ((Ctx.inc_on hyD).moves.bindAt hm' T)).instAt t⟩ :: Θ)
            (by rw [WFF.sz_instFreshAt, WFF.sz_move]; exact hsz)
            (Hyp.Same.comp (hx := Ctx.In.refl D) (hy := hLD) (Λ := Λ.on D hΛD)
              (Proof.on_in _ hΛD) i₁ j₁ eq)
            List.mem_cons_self List.mem_cons_self
          exact ⟨.exL hl hx (.exR hr hyD t d)⟩
      | box φ =>
          obtain ⟨φ', rfl, eφ⟩ := WFF.move_inv_box e
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          let C₁ := (Γ'.on C hy).push
          have hC : C.In C₁ := ⟨(Γ'.on C hy).toView.tree_push false, rfl⟩
          have hx₁ : Γ.In C₁ := hx.trans hC
          have hΛ₁ : Λ.In C₁ := hΛ.trans hC
          have hfx : Γ.focus = Λ.focus := i.view.focus
          have hfy : Γ'.focus = Λ.focus := j.view.focus
          have ha : C₁.tree.Arrow Γ.focus C₁.focus := by
            rw [hfx, ← hfy]; exact (Γ'.on C hy).toView.arrow_push false
          have haΛ : C₁.tree.Arrow (Λ.on C₁ hΛ₁).focus C₁.focus := by
            change C₁.tree.Arrow Λ.focus C₁.focus
            rw [← hfy]; exact (Γ'.on C hy).toView.arrow_push false
          let L := (Γ.on C₁ hx₁).go C₁.focus ha
          let Λ₁ := (Λ.on C₁ hΛ₁).go C₁.focus haΛ
          have hL : L.In C₁ := ⟨Tree.Le.refl _, rfl⟩
          have i₁ : (L.on C₁ hL).Inc Λ₁ := ⟨⟨Tree.Le.refl _, rfl⟩, rfl, by
            change Γ.focus :: Γ.past <+: Λ.focus :: Λ.past
            rw [hfx]; exact (List.prefix_cons_inj _).mpr i.past⟩
          have j₁ : (C₁.on C₁ (Ctx.In.refl _)).Inc Λ₁ := ⟨⟨Tree.Le.refl _, rfl⟩, rfl, by
            change Γ'.focus :: Γ'.past <+: Λ.focus :: Λ.past
            rw [hfy]; exact (List.prefix_cons_inj _).mpr j.past⟩
          have R := Ctx.push_moves (Ctx.inc_on hΛ₁) haΛ (C₁.thawed _ haΛ.has.2)
          have P := ((Ctx.inc_on hx).trans i).moves
          have Q := ((Ctx.inc_on hy).trans j).moves
          have hΛt : ∀ p, Γ.tree.Has p → Λ.tree.Has p := fun p hp => P.view.tree.has hp
          have hΛt' : ∀ p, Γ'.tree.Has p → Λ.tree.Has p := fun p hp => Q.view.tree.has hp
          have eL : (φ.goto (Ctx.inc_on hx₁) ha (C₁.thawed _ ha.has.2)).wk
              ((Ctx.inc_on hL).trans i₁) = (φ.move P.push).move R := by
            unfold WFF.goto
            refine WFF.move_square φ _ _ P.push R (fun p hp => ?_) fun _ _ => rfl
            rcases Tree.has_add hp with rfl | hp
            · rw [upd_self, upd_self, upd_self]
            · rw [upd_ne (Γ.ne_new hp), upd_ne (Γ.ne_new hp), upd_ne (Λ.ne_new (hΛt p hp))]
          have eR : (φ'.move ((Ctx.inc_on hy).moves.push)).wk
              ((Ctx.inc_on (Ctx.In.refl C₁)).trans j₁) = (φ'.move Q.push).move R := by
            refine WFF.move_square φ' _ _ Q.push R (fun p hp => ?_) fun _ _ => rfl
            rcases Tree.has_add hp with rfl | hp
            · rw [upd_self, upd_self, upd_self]; rfl
            · rw [upd_ne (Γ'.ne_new hp), upd_ne (Γ'.ne_new hp), upd_ne (Λ.ne_new (hΛt' p hp))]
          obtain ⟨d⟩ := idSame n
            (x := ⟨L, φ.goto (Ctx.inc_on hx₁) ha (C₁.thawed _ ha.has.2)⟩)
            (y := ⟨C₁, φ'.move ((Ctx.inc_on hy).moves.push)⟩)
            (Δ := ⟨L, φ.goto (Ctx.inc_on hx₁) ha (C₁.thawed _ ha.has.2)⟩ :: Δ)
            (Θ := ⟨C₁, φ'.move ((Ctx.inc_on hy).moves.push)⟩ :: Θ)
            (by unfold WFF.goto; rw [WFF.sz_move]; exact hsz)
            (Hyp.Same.comp (hx := hL) (hy := Ctx.In.refl C₁) (Λ := Λ₁) ⟨Tree.Le.refl _, rfl⟩
              i₁ j₁ (by rw [eL, eR, eφ]))
            List.mem_cons_self List.mem_cons_self
          exact ⟨.boxR hr hy (.boxL hl hx₁ ha d)⟩
      | optx w hw φ =>
          obtain ⟨w', hw', φ', rfl, ew, eφ⟩ := WFF.move_inv_optx e
          rw [VarSymb.move_self, VarSymb.move_self] at ew
          subst ew
          have hsz : φ.sz < n := by simp only [WFF.sz] at hn; omega
          have hwx : ∃ X, (Γ.on C hx).Wit (w.move fun p => p) X :=
            hw.imp fun _ => (Ctx.inc_on hx).moves.view.wit
          let D := (Γ.on C hx).openW _ hwx
          have hC : C.In D :=
            ⟨((Γ.on C hx).le_openW _ hwx).view.tree, ((Γ.on C hx).le_openW _ hwx).sd⟩
          have hyD : Γ'.In D := hy.trans hC
          have hΛD : Λ.In D := hΛ.trans hC
          have hfx : Γ.focus = Λ.focus := i.view.focus
          have hfy : Γ'.focus = Λ.focus := j.view.focus
          have hwy : ∃ X, (Γ'.on D hyD).Wit (w.move fun p => p) X :=
            hw'.imp fun _ => (Ctx.inc_on hyD).moves.view.wit
          have ho : (Γ'.on D hyD).tree.Opened (w.move fun p => p) :=
            (Γ.on C hx).opened_openW _ hwx
          have hLD : (Γ'.on D hyD).In D := Proof.on_in _ hyD
          have i₁ : (D.on D (Ctx.In.refl _)).Inc (Λ.on D hΛD) :=
            ⟨⟨Tree.Le.refl _, hfx⟩, rfl, i.past⟩
          have j₁ : ((Γ'.on D hyD).on D hLD).Inc (Λ.on D hΛD) :=
            ⟨⟨Tree.Le.refl _, hfy⟩, rfl, j.past⟩
          have eq : (φ.move ((Ctx.inc_on hx).moves.openW w hw hwx)).wk
              ((Ctx.inc_on (Ctx.In.refl D)).trans i₁) =
              ((φ'.move ((Ctx.inc_on hyD).moves.openW w hw' hwy)).mono
                (Ctx.openW_le hwy ho)).wk ((Ctx.inc_on hLD).trans j₁) := by
            have eφ' := eq_of_heq eφ
            have P := ((Ctx.inc_on hx).trans i).moves
            have Q := ((Ctx.inc_on hy).trans j).moves
            have hwP : ∃ X, Λ.Wit (w.move fun p => p) X := hw.imp fun _ => P.view.wit
            have hwΛ : ∃ X, (Λ.on D hΛD).Wit ((w.move fun p => p).move fun p => p) X :=
              hwP.imp fun _ => (Ctx.inc_on hΛD).moves.view.wit
            have hoΛ : (Λ.on D hΛD).tree.Opened ((w.move fun p => p).move fun p => p) := by
              rw [VarSymb.move_self]; exact ho
            have S := ((Ctx.inc_on hΛD).moves.openW _ hwP hwΛ).trans_le (Ctx.openW_le hwΛ hoΛ)
            unfold WFF.wk
            rw [← WFF.wk_le]
            unfold WFF.wk
            rw [WFF.move_square φ _ _ (P.openW w hw _) S (fun _ _ => rfl) (fun _ _ => rfl), eφ',
              WFF.move_move φ' _ _ (((Ctx.inc_on hyD).moves.openW w hw' hwy).trans_le
                (Ctx.openW_le hwy ho)) (fun _ _ => rfl)]
            exact WFF.move_square φ' (Q.openW w hw' _) S _ _ (fun _ _ => rfl) (fun _ _ => rfl)
          obtain ⟨d⟩ := idSame n
            (x := ⟨D, φ.move ((Ctx.inc_on hx).moves.openW w hw hwx)⟩)
            (y := ⟨Γ'.on D hyD, (φ'.move ((Ctx.inc_on hyD).moves.openW w hw' hwy)).mono
              (Ctx.openW_le hwy ho)⟩)
            (Δ := ⟨D, φ.move ((Ctx.inc_on hx).moves.openW w hw hwx)⟩ :: Δ)
            (Θ := ⟨Γ'.on D hyD, (φ'.move ((Ctx.inc_on hyD).moves.openW w hw' hwy)).mono
              (Ctx.openW_le hwy ho)⟩ :: Θ)
            (by rw [WFF.sz_move]; exact hsz)
            (Hyp.Same.comp (hx := Ctx.In.refl D) (hy := hLD) (Λ := Λ.on D hΛD)
              (Proof.on_in _ hΛD) i₁ j₁ eq)
            List.mem_cons_self List.mem_cons_self
          exact ⟨.optL hl hx hwx (.optR hr hyD hwy ho d)⟩

/-- Identity along route extension. -/
theorem idExt {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} {x y : Hyp σ} (E : Hyp.Ext C x y)
    (hl : x ∈ Δ) (hr : y ∈ Θ) : Nonempty (Der σ k C Δ Θ) :=
  idSame _ (Nat.lt_succ_self _) (.of_ext E) hl hr

/-- Identity, at a context and any context that includes it. -/
theorem axInc {k : Bool} {C Γ Γ' : Ctx} {Δ Θ : List (Hyp σ)} {φ : WFF σ Γ} (hl : ⟨Γ, φ⟩ ∈ Δ)
    (h : Γ.Inc Γ') (hr : ⟨Γ', φ.wk h⟩ ∈ Θ) (hx' : Γ'.In C) : Nonempty (Der σ k C Δ Θ) :=
  idExt ⟨h.in.trans hx', hx', h.on _ hx',
    (WFF.wk_wk (Ctx.inc_on _) _ φ).trans (WFF.wk_wk h (Ctx.inc_on hx') φ).symm⟩ hl hr

/-- Identity, at one context. -/
theorem axSame {k : Bool} {C Γ : Ctx} {Δ Θ : List (Hyp σ)} {φ : WFF σ Γ} (hl : ⟨Γ, φ⟩ ∈ Δ)
    (hr : ⟨Γ, φ⟩ ∈ Θ) (hx : Γ.In C) : Nonempty (Der σ k C Δ Θ) :=
  axInc hl (.refl Γ) (by rw [WFF.wk_self]; exact hr) hx

end Der

end V13
