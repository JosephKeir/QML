import QML.QML_v14_NDSeq

/-!
# QML v14 — rereading atoms in tree sequents

As V13's `QML_v13_SeqReread`.  Atoms enter derivations only through identity (`ax`, which compares
readings) and replacement (`repl`, which reads its hypotheses), so a derivation stays a derivation,
no higher, when atomic hypotheses are exchanged for ones that read the same (`Der.Raw.rereadH`).
The
rules that act on a reading (`∀`/`∃`, `ν`, `◇⁰`, `repl`) take the rereading as it stands, since it
reads the same (`Hyps.Reread.getR`).  Cut elimination needs it where an atomic cut formula is
closed by `ax`.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- ⭐**A hypothesis and its rereading**: itself, or, for an atom, an atom that reads the same. -/
def Hyp.Reread (C : Ctx) (x x' : Hyp σ) : Prop :=
  x' = x ∨ (x.2.IsAtom ∧ x'.2.IsAtom ∧ Hyp.Same C x x')

/-- Every hypothesis of a list has a rereading in another. -/
def Hyps.Reread (C : Ctx) (H H' : List (Hyp σ)) : Prop :=
  ∀ x ∈ H, ∃ x' ∈ H', Hyp.Reread C x x'

namespace Hyps.Reread

variable {C : Ctx} {H H' : List (Hyp σ)}

theorem refl (H : List (Hyp σ)) : Hyps.Reread C H H := fun x hx => ⟨x, hx, .inl rfl⟩

theorem cons (r : Hyps.Reread C H H') (x : Hyp σ) : Hyps.Reread C (x :: H) (x :: H') :=
  fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨y, List.mem_cons_self, .inl rfl⟩
    · obtain ⟨y', hm, hr⟩ := r y hy
      exact ⟨y', List.mem_cons_of_mem _ hm, hr⟩

theorem mono {C₁ : Ctx} (r : Hyps.Reread C H H') (hC : C.In C₁) : Hyps.Reread C₁ H H' :=
  fun x hx => (r x hx).imp fun _ ⟨hm, hr⟩ =>
    ⟨hm, hr.imp id fun ⟨a, b, e⟩ => ⟨a, b, e.mono hC⟩⟩

/-- A compound hypothesis is its own rereading. -/
theorem get (r : Hyps.Reread C H H') {x : Hyp σ} (hx : x ∈ H) (hn : ¬ x.2.IsAtom) : x ∈ H' := by
  obtain ⟨x', hm, rfl | ⟨ha, -⟩⟩ := r x hx
  · exact hm
  · exact absurd ha hn

/-- A hypothesis's rereading, as one that reads the same. -/
theorem getE (r : Hyps.Reread C H H') {x : Hyp σ} (hx : x ∈ H) (hxC : x.1.In C) :
    ∃ x' ∈ H', Hyp.Same C x x' ∧ (x.2.IsAtom → x'.2.IsAtom) := by
  obtain ⟨x', hm, rfl | ⟨-, ha', q⟩⟩ := r x hx
  · exact ⟨_, hm, Hyp.Same.refl hxC, id⟩
  · exact ⟨x', hm, q, fun _ => ha'⟩

/-- ⭐**A hypothesis's rereading reads as it does.** -/
theorem getR (r : Hyps.Reread C H H') {x z : Hyp σ} (hx : x ∈ H) (rd : Hyp.Reads C x z) :
    ∃ x' ∈ H', Hyp.Reads C x' z := by
  obtain ⟨x', hm, q, -⟩ := r.getE hx rd.hx
  exact ⟨x', hm, ⟨q.hy, q.eq.symm.trans rd.eq⟩⟩

end Hyps.Reread

namespace Der.Raw

/-- ⭐⭐**Rereading atoms**: a derivation, with atomic hypotheses exchanged for ones that read the
    same on either side, is a derivation no higher. -/
theorem rereadH {k : Bool} : ∀ {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ)
    {Δ' Θ' : List (Hyp σ)}, Hyps.Reread C Δ Δ' → Hyps.Reread C Θ Θ' →
    ∃ d' : Der.Raw σ k C Δ' Θ', d'.height ≤ d.height
  | C, Δ, Θ, .ax hat hl hr e, Δ', Θ', rΔ, rΘ => by
      obtain ⟨x', hx', qx, ix⟩ := rΔ.getE hl e.hx
      obtain ⟨y', hy', qy, -⟩ := rΘ.getE hr e.hy
      exact ⟨.ax (ix hat) hx' hy' (qx.symm.trans (e.trans qy)),
          by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .botL hl, Δ', Θ', rΔ, rΘ =>
      ⟨.botL (rΔ.get hl fun h => h), by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .topR hr, Δ', Θ', rΔ, rΘ =>
      ⟨.topR (rΘ.get hr fun h => h), by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .andL h d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d ((rΔ.cons _).cons _) rΘ
      exact ⟨.andL (rΔ.get h fun h => h) d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .andR h d₁ d₂, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d₁', hd₁⟩ := rereadH d₁ rΔ (rΘ.cons _)
      obtain ⟨d₂', hd₂⟩ := rereadH d₂ rΔ (rΘ.cons _)
      exact ⟨.andR (rΘ.get h fun h => h) d₁' d₂', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .orL h d₁ d₂, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d₁', hd₁⟩ := rereadH d₁ (rΔ.cons _) rΘ
      obtain ⟨d₂', hd₂⟩ := rereadH d₂ (rΔ.cons _) rΘ
      exact ⟨.orL (rΔ.get h fun h => h) d₁' d₂', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .orR h d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d rΔ ((rΘ.cons _).cons _)
      exact ⟨.orR (rΘ.get h fun h => h) d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .impL h d₁ d₂, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d₁', hd₁⟩ := rereadH d₁ rΔ (rΘ.cons _)
      obtain ⟨d₂', hd₂⟩ := rereadH d₂ (rΔ.cons _) rΘ
      exact ⟨.impL (rΔ.get h fun h => h) d₁' d₂', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .impR h d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d (rΔ.cons _) (rΘ.cons _)
      exact ⟨.impR (rΘ.get h fun h => h) d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .allL h r t d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨x', hx', r'⟩ := rΔ.getR h r
      obtain ⟨d', hd⟩ := rereadH d (rΔ.cons _) rΘ
      exact ⟨.allL hx' r' t d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .allR (Γ := Γ) (T := T) (hT := hT) h r d, Δ', Θ', rΔ, rΘ => by
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      obtain ⟨x', hx', r'⟩ := rΘ.getR h r
      obtain ⟨d', hd⟩ := rereadH d (rΔ.mono hC) ((rΘ.mono hC).cons _)
      exact ⟨.allR hx' r' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .exL (Γ := Γ) (T := T) (hT := hT) h r d, Δ', Θ', rΔ, rΘ => by
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      obtain ⟨x', hx', r'⟩ := rΔ.getR h r
      obtain ⟨d', hd⟩ := rereadH d ((rΔ.mono hC).cons _) (rΘ.mono hC)
      exact ⟨.exL hx' r' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .exR h r t d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨x', hx', r'⟩ := rΘ.getR h r
      obtain ⟨d', hd⟩ := rereadH d rΔ (rΘ.cons _)
      exact ⟨.exR hx' r' t d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .refl hx t d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d (rΔ.cons _) rΘ
      exact ⟨.refl hx t d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .repl hφ s t he ha re ra d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨e', he', re'⟩ := rΔ.getR he re
      obtain ⟨a', ha', ra'⟩ := rΔ.getR ha ra
      obtain ⟨d', hd⟩ := rereadH d (rΔ.cons _) rΘ
      exact ⟨.repl hφ s t he' ha' re' ra' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .nuR (Γ := Γ) (m := m) (hm := hm) h r d, Δ', Θ', rΔ, rΘ => by
      have hC : C.In (Γ.nu m hm) := Ctx.in_nu r.tree m hm
      obtain ⟨x', hx', r'⟩ := rΘ.getR h r
      obtain ⟨d', hd⟩ := rereadH d (rΔ.mono hC) ((rΘ.mono hC).cons _)
      exact ⟨.nuR hx' r' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .nuL h r ha d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨x', hx', r'⟩ := rΔ.getR h r
      obtain ⟨d', hd⟩ := rereadH d (rΔ.cons _) rΘ
      exact ⟨.nuL hx' r' ha d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .gotoL h d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d (rΔ.cons _) rΘ
      exact ⟨.gotoL (rΔ.get h fun h => h) d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .gotoR h d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d rΔ (rΘ.cons _)
      exact ⟨.gotoR (rΘ.get h fun h => h) d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .opnL (Γ := Γ) (y := y) (hy := hy) h r d, Δ', Θ', rΔ, rΘ => by
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      obtain ⟨x', hx', r'⟩ := rΔ.getR h r
      obtain ⟨d', hd⟩ := rereadH d ((rΔ.mono hC).cons _) (rΘ.mono hC)
      exact ⟨.opnL hx' r' d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .opnR (Γ := Γ) (y := y) (hy := hy) h r ho d, Δ', Θ', rΔ, rΘ => by
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      obtain ⟨x', hx', r'⟩ := rΘ.getR h r
      obtain ⟨d', hd⟩ := rereadH d (rΔ.mono hC) ((rΘ.mono hC).cons _)
      exact ⟨.opnR hx' r' ho d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .serial hD hp d, Δ', Θ', rΔ, rΘ => by
      have hC : C.In (C.nu _ hp) := (C.inc_nu _ hp).in
      obtain ⟨d', hd⟩ := rereadH d (rΔ.mono hC) (rΘ.mono hC)
      exact ⟨.serial hD hp d', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .law hx hL d₁ d₂, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d₁', hd₁⟩ := rereadH d₁ rΔ (rΘ.cons _)
      obtain ⟨d₂', hd₂⟩ := rereadH d₂ (rΔ.cons _) rΘ
      exact ⟨.law hx hL d₁' d₂', by simp only [Der.Raw.height]; omega⟩
  | C, Δ, Θ, .cut hk hx d₁ d₂, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d₁', hd₁⟩ := rereadH d₁ rΔ (rΘ.cons _)
      obtain ⟨d₂', hd₂⟩ := rereadH d₂ (rΔ.cons _) rΘ
      exact ⟨.cut hk hx d₁' d₂', by simp only [Der.Raw.height]; omega⟩

/-- ⭐**An atomic hypothesis exchanged for one that reads the same**, on the left. -/
theorem rereadL {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} {x x' : Hyp σ}
    (d : Der.Raw σ k C (x :: Δ) Θ) (ha : x.2.IsAtom) (ha' : x'.2.IsAtom) (q : Hyp.Same C x x')
    (hx' : x' ∈ Δ) : ∃ d' : Der.Raw σ k C Δ Θ, d'.height ≤ d.height :=
  rereadH d (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x', hx', .inr ⟨ha, ha', q⟩⟩
      · exact ⟨y, hy, .inl rfl⟩) (Hyps.Reread.refl Θ)

/-- An atomic hypothesis exchanged for one that reads the same, on the right. -/
theorem rereadR {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} {x x' : Hyp σ}
    (d : Der.Raw σ k C Δ (x :: Θ)) (ha : x.2.IsAtom) (ha' : x'.2.IsAtom) (q : Hyp.Same C x x')
    (hx' : x' ∈ Θ) : ∃ d' : Der.Raw σ k C Δ Θ, d'.height ≤ d.height :=
  rereadH d (Hyps.Reread.refl Δ) fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x', hx', .inr ⟨ha, ha', q⟩⟩
    · exact ⟨y, hy, .inl rfl⟩

end Der.Raw

end V14
