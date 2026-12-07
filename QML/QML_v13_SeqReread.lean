import QML.QML_v13_NDSeq

/-!
# QML v13 — rereading atoms in tree sequents

Spec §5.19, step 4.  Atoms enter derivations only through `≈` (in `ax` and `repl`), so a derivation
stays a derivation, no higher, when atomic hypotheses are exchanged for equivalent ones
(`Der.rereadH`).  Cut elimination needs it where an atomic cut formula is closed by `ax`.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- Equivalence, on a larger tree. -/
def Hyp.Equiv.mono {C C₁ : Ctx} (hC : C.In C₁) {x y : Hyp σ} (e : Hyp.Equiv C x y) :
    Hyp.Equiv C₁ x y :=
  e.map (Tree.Moves.of_le hC.tree) hC.sd ((Hyp.Equiv.ends e).1.trans hC)
    ((Hyp.Equiv.ends e).2.trans hC) (Hyp.Moved.self x) (Hyp.Moved.self y)

/-- ⭐**A hypothesis and its rereading**: itself, or, for an atom, an equivalent atom. -/
def Hyp.Reread (C : Ctx) (x x' : Hyp σ) : Prop :=
  x' = x ∨ (x.2.IsAtom ∧ x'.2.IsAtom ∧ Nonempty (Hyp.Equiv C x x'))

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
    ⟨hm, hr.imp id fun ⟨a, b, ⟨e⟩⟩ => ⟨a, b, ⟨e.mono hC⟩⟩⟩

/-- A compound hypothesis is its own rereading. -/
theorem get (r : Hyps.Reread C H H') {x : Hyp σ} (hx : x ∈ H) (hn : ¬ x.2.IsAtom) : x ∈ H' := by
  obtain ⟨x', hm, rfl | ⟨ha, -⟩⟩ := r x hx
  · exact hm
  · exact absurd ha hn

/-- A hypothesis's rereading, as an equivalent one. -/
theorem getE (r : Hyps.Reread C H H') {x : Hyp σ} (hx : x ∈ H) (hxC : x.1.In C) :
    ∃ x' ∈ H', Nonempty (Hyp.Equiv C x x') ∧ (x.2.IsAtom → x'.2.IsAtom) := by
  obtain ⟨x', hm, rfl | ⟨-, ha', q⟩⟩ := r x hx
  · exact ⟨_, hm, ⟨.ext (Hyp.Ext.self hxC)⟩, id⟩
  · exact ⟨x', hm, q, fun _ => ha'⟩

end Hyps.Reread

namespace Der

/-- ⭐⭐**Rereading atoms**: a derivation, with atomic hypotheses exchanged for equivalent ones on
    either side, is a derivation no higher. -/
theorem rereadH {k : Bool} : ∀ {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der σ k C Δ Θ)
    {Δ' Θ' : List (Hyp σ)}, Hyps.Reread C Δ Δ' → Hyps.Reread C Θ Θ' →
    ∃ d' : Der σ k C Δ' Θ', d'.height ≤ d.height
  | C, Δ, Θ, .ax hat hl hr e, Δ', Θ', rΔ, rΘ => by
      obtain ⟨x', hx', ⟨qx⟩, ix⟩ := rΔ.getE hl (Hyp.Equiv.ends e).1
      obtain ⟨y', hy', ⟨qy⟩, -⟩ := rΘ.getE hr (Hyp.Equiv.ends e).2
      exact ⟨.ax (ix hat) hx' hy' (.trans (.symm qx) (.trans e qy)),
        by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .botL hl, Δ', Θ', rΔ, rΘ =>
      ⟨.botL (rΔ.get hl fun h => h), by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .topR hr, Δ', Θ', rΔ, rΘ =>
      ⟨.topR (rΘ.get hr fun h => h), by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .andL h d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d ((rΔ.cons _).cons _) rΘ
      exact ⟨.andL (rΔ.get h fun h => h) d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .andR h d₁ d₂, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d₁', hd₁⟩ := rereadH d₁ rΔ (rΘ.cons _)
      obtain ⟨d₂', hd₂⟩ := rereadH d₂ rΔ (rΘ.cons _)
      exact ⟨.andR (rΘ.get h fun h => h) d₁' d₂', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .orL h d₁ d₂, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d₁', hd₁⟩ := rereadH d₁ (rΔ.cons _) rΘ
      obtain ⟨d₂', hd₂⟩ := rereadH d₂ (rΔ.cons _) rΘ
      exact ⟨.orL (rΔ.get h fun h => h) d₁' d₂', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .orR h d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d rΔ ((rΘ.cons _).cons _)
      exact ⟨.orR (rΘ.get h fun h => h) d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .impL h d₁ d₂, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d₁', hd₁⟩ := rereadH d₁ rΔ (rΘ.cons _)
      obtain ⟨d₂', hd₂⟩ := rereadH d₂ (rΔ.cons _) rΘ
      exact ⟨.impL (rΔ.get h fun h => h) d₁' d₂', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .impR h d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d (rΔ.cons _) (rΘ.cons _)
      exact ⟨.impR (rΘ.get h fun h => h) d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .allL h hx t d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d (rΔ.cons _) rΘ
      exact ⟨.allL (rΔ.get h fun h => h) hx t d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .allR (Γ := Γ) (i := i) (T := T) h hx d, Δ', Θ', rΔ, rΘ => by
      have hC : C.In ((Γ.on C hx).addEntryAt i (.decl T)) :=
        ⟨((Γ.on C hx).le_addEntryAt i _).view.tree, ((Γ.on C hx).le_addEntryAt i _).sd⟩
      obtain ⟨d', hd⟩ := rereadH d (rΔ.mono hC) ((rΘ.mono hC).cons _)
      exact ⟨.allR (rΘ.get h fun h => h) hx d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .exL (Γ := Γ) (i := i) (T := T) h hx d, Δ', Θ', rΔ, rΘ => by
      have hC : C.In ((Γ.on C hx).addEntryAt i (.decl T)) :=
        ⟨((Γ.on C hx).le_addEntryAt i _).view.tree, ((Γ.on C hx).le_addEntryAt i _).sd⟩
      obtain ⟨d', hd⟩ := rereadH d ((rΔ.mono hC).cons _) (rΘ.mono hC)
      exact ⟨.exL (rΔ.get h fun h => h) hx d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .exR h hx t d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d rΔ (rΘ.cons _)
      exact ⟨.exR (rΘ.get h fun h => h) hx t d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .refl hx t d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d (rΔ.cons _) rΘ
      exact ⟨.refl hx t d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .repl hx hφ s t he ha hee haa d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨e', he', ⟨qe⟩, -⟩ := rΔ.getE he (Hyp.Equiv.ends hee).1
      obtain ⟨a', ha', ⟨qa⟩, -⟩ := rΔ.getE ha (Hyp.Equiv.ends haa).1
      obtain ⟨d', hd⟩ := rereadH d (rΔ.cons _) rΘ
      exact ⟨.repl hx hφ s t he' ha' (.trans (.symm qe) hee) (.trans (.symm qa) haa) d',
        by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .boxR (Γ := Γ) h hx d, Δ', Θ', rΔ, rΘ => by
      have hC : C.In (Γ.on C hx).push := ⟨(Γ.on C hx).toView.tree_push false, rfl⟩
      obtain ⟨d', hd⟩ := rereadH d (rΔ.mono hC) ((rΘ.mono hC).cons _)
      exact ⟨.boxR (rΘ.get h fun h => h) hx d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .boxL h hx ha d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d (rΔ.cons _) rΘ
      exact ⟨.boxL (rΔ.get h fun h => h) hx ha d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .upL hh h d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d (rΔ.cons _) rΘ
      exact ⟨.upL hh (rΔ.get h fun h => h) d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .upR hh h d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d rΔ (rΘ.cons _)
      exact ⟨.upR hh (rΘ.get h fun h => h) d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .optL (Γ := Γ) h hx hy' d, Δ', Θ', rΔ, rΘ => by
      have hC : C.In ((Γ.on C hx).openW _ hy') :=
        ⟨((Γ.on C hx).le_openW _ hy').view.tree, ((Γ.on C hx).le_openW _ hy').sd⟩
      obtain ⟨d', hd⟩ := rereadH d ((rΔ.mono hC).cons _) (rΘ.mono hC)
      exact ⟨.optL (rΔ.get h fun h => h) hx hy' d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .optR h hx hy' ho d, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d', hd⟩ := rereadH d rΔ (rΘ.cons _)
      exact ⟨.optR (rΘ.get h fun h => h) hx hy' ho d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .serial hD hp d, Δ', Θ', rΔ, rΘ => by
      have hC : C.In (C.grow _ hp) := (Ctx.inc_grow C _ hp).in
      obtain ⟨d', hd⟩ := rereadH d (rΔ.mono hC) (rΘ.mono hC)
      exact ⟨.serial hD hp d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .cover (T := T) hp c hq n d, Δ', Θ', rΔ, rΘ => by
      have hC : C.In ((C.lone _ hp).addEntry (.decl T)) :=
        ⟨((C.lone _ hp).le_addEntry _).view.tree, ((C.lone _ hp).le_addEntry _).sd⟩
      obtain ⟨d', hd⟩ := rereadH d ((rΔ.mono hC).cons _) (rΘ.mono hC)
      exact ⟨.cover hp c hq n d', by simp only [Der.height]; omega⟩
  | C, Δ, Θ, .cut hk hx d₁ d₂, Δ', Θ', rΔ, rΘ => by
      obtain ⟨d₁', hd₁⟩ := rereadH d₁ rΔ (rΘ.cons _)
      obtain ⟨d₂', hd₂⟩ := rereadH d₂ (rΔ.cons _) rΘ
      exact ⟨.cut hk hx d₁' d₂', by simp only [Der.height]; omega⟩

/-- ⭐**An atomic hypothesis exchanged for an equivalent one**, on the left. -/
theorem rereadL {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} {x x' : Hyp σ}
    (d : Der σ k C (x :: Δ) Θ) (ha : x.2.IsAtom) (ha' : x'.2.IsAtom) (q : Hyp.Equiv C x x')
    (hx' : x' ∈ Δ) : ∃ d' : Der σ k C Δ Θ, d'.height ≤ d.height :=
  rereadH d (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x', hx', .inr ⟨ha, ha', ⟨q⟩⟩⟩
      · exact ⟨y, hy, .inl rfl⟩) (Hyps.Reread.refl Θ)

/-- An atomic hypothesis exchanged for an equivalent one, on the right. -/
theorem rereadR {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} {x x' : Hyp σ}
    (d : Der σ k C Δ (x :: Θ)) (ha : x.2.IsAtom) (ha' : x'.2.IsAtom) (q : Hyp.Equiv C x x')
    (hx' : x' ∈ Θ) : ∃ d' : Der σ k C Δ Θ, d'.height ≤ d.height :=
  rereadH d (Hyps.Reread.refl Δ) fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x', hx', .inr ⟨ha, ha', ⟨q⟩⟩⟩
    · exact ⟨y, hy, .inl rfl⟩

end Der

end V13
