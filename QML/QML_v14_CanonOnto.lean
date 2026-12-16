import QML.QML_v14_CanonTruth
import QML.QML_v14_CanonClosed
import QML.QML_v14_Onto

/-!
# QML v14 — the canonical model satisfies the onto conditions

Step 5c.  A type well formed in some tree, read under a map of references respecting the tree's
arrows, is the canonical meaning of the type renamed to positions (`fam_ws`); the renamed type is
well formed at a late enough stage (`Tree.WfTy.map`, along `Tree.PosMap`).  The onto axiom there
is a theorem, so by the truth lemma (`Canon.truth`) the canonical environment satisfies it, which
gives the preimages (`Model.box_of_sat`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Well-formed types along maps of positions -/

/-- ⭐**Positions carried into another tree**: positions to positions, free ones to free ones,
    going up a branch to a move (`TreeMap`, on positions). -/
structure Tree.PosMap (ρ : Pos → Pos) (L L' : Tree) : Prop where
  has : ∀ q, L.Has q → L'.Has (ρ q)
  free : ∀ q, L.Free q → L'.Free (ρ q)
  up : ∀ q b, L.Has q → L.Has (b :: q) → L'.Arrow (ρ q) (ρ (b :: q))

namespace Tree.PosMap

variable {ρ : Pos → Pos} {L L' : Tree}

theorem arrow (h : Tree.PosMap ρ L L') {p q : Pos} (ha : L.Arrow p q) : L'.Arrow (ρ p) (ρ q) :=
  ha.map h.has h.free h.up

/-- A new branch goes to a fresh branch of the image. -/
theorem addFreshB (h : Tree.PosMap ρ L L') {bd bd' : ℕ} (hg : L.Good bd) (hb' : L'.FreshB bd')
    {m : Pos} (hm : L.Has m) (f : Bool) :
    Tree.PosMap (upd ρ (bd :: m) (bd' :: ρ m)) (L.add (bd :: m) f) (L'.add (bd' :: ρ m) f) := by
  have hc : ¬ L.Has (bd :: m) := fun h' => Nat.lt_irrefl _ (hg.boxes _ h' _ List.mem_cons_self)
  have hc' : ¬ L'.Has (bd' :: ρ m) := fun h' => hb' _ h' List.mem_cons_self
  have hold : ∀ q, L.Has q → upd ρ (bd :: m) (bd' :: ρ m) q = ρ q := fun q hq =>
    upd_ne fun e => hc (e ▸ hq)
  have hle' := Tree.le_add hc' f
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q b hq hqb => ?_⟩
  · rcases Tree.has_add hq with rfl | hq
    · rw [upd_self]
      exact ⟨Layer.new f, if_pos rfl⟩
    · rw [hold q hq]
      exact hle'.sk.has _ (h.has q hq)
  · obtain ⟨ℓ, hℓ, hfz⟩ := hq
    rw [Tree.at_add] at hℓ
    split_ifs at hℓ with e
    · subst e
      cases hℓ
      rw [upd_self]
      exact ⟨Layer.new f, if_pos rfl, hfz⟩
    · rw [hold q ⟨ℓ, hℓ⟩]
      exact hle'.sk.free _ (h.free q ⟨ℓ, hℓ, hfz⟩)
  · rcases Tree.has_add hqb with e | hqb
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      rw [upd_self, hold _ hm]
      exact .up (hle'.sk.has _ (h.has _ hm)) ⟨Layer.new f, if_pos rfl⟩
    · rcases Tree.has_add hq with rfl | hq
      · exact absurd (hg.boxes _ hqb bd (List.mem_cons_of_mem _ List.mem_cons_self))
          (Nat.lt_irrefl _)
      · rw [hold _ hqb, hold _ hq]
        exact hle'.sk.arrow (h.up q b hq hqb)

end Tree.PosMap

/-- ⭐**A well-formed type along a map of positions** (as `Tree.WfTy.move`, needing only the
    positions and moves). -/
theorem Tree.WfTy.map {ν : Root → Name} {L : Tree} {p : Pos} {A : Ty} (hA : L.WfTy p A) :
    ∀ {ρ : Pos → Pos} {L' : Tree} {bd bd' : ℕ}, Tree.PosMap ρ L L' → L.Good bd → L'.Good bd' →
      L.Has p → L'.WfTy (ρ p) (A.move ρ ν) := by
  induction hA with
  | base => intros; exact .base
  | unit => intros; exact .unit
  | prod _ _ ih₁ ih₂ =>
      intro _ _ _ _ h hg hg' hp
      exact .prod (ih₁ h hg hg' hp) (ih₂ h hg hg' hp)
  | @nu L p B hB ih =>
      intro ρ L' bd bd' h hg hg' hp
      have hs : B.Supp L.Has L.HasRoot 1 := (Tree.WfTy.nu hB).supp hg hp
      refine .nu fun b' hb' f => ?_
      have hc : ¬ L.Has (bd :: p) := fun h' => hg.freshB (Nat.le_refl _) _ h' List.mem_cons_self
      have hold : ∀ q, L.Has q → upd ρ (bd :: p) (b' :: ρ p) q = ρ q := fun q hq =>
        upd_ne fun e => hc (e ▸ hq)
      have ih' := ih bd (hg.freshB (Nat.le_refl _)) f (h.addFreshB hg hb' hp f)
        (hg.addB hp (Nat.le_refl _) f) (hg'.addF (h.has _ hp) hb' f)
        ((Tree.le_add hc f).sk.has _ hp)
      rw [hold p hp, Ty.inst_move, upd_self, Ty.move_congr (ρ' := ρ) (ν' := ν) hold
        (fun r hr => ⟨hold _ hr.has, rfl⟩) hs] at ih'
      exact ih'
  | «at» ha _ ih =>
      intro _ _ _ _ h hg hg' _
      exact .at (h.arrow ha) (ih h hg hg' (Tree.Arrow.has ha).2)
  | @dia L p A hA ih =>
      intro ρ L' bd bd' h hg hg' hp
      have hs : A.Supp L.Has L.HasRoot 1 := (Tree.WfTy.dia hA).supp hg hp
      refine .dia fun b' hb' f => ?_
      have hc : ¬ L.Has (bd :: p) := fun h' => hg.freshB (Nat.le_refl _) _ h' List.mem_cons_self
      have hold : ∀ q, L.Has q → upd ρ (bd :: p) (b' :: ρ p) q = ρ q := fun q hq =>
        upd_ne fun e => hc (e ▸ hq)
      have ih' := ih bd (hg.freshB (Nat.le_refl _)) f (h.addFreshB hg hb' hp f)
        (hg.addB hp (Nat.le_refl _) f) (hg'.addF (h.has _ hp) hb' f)
        ⟨Layer.new f, if_pos rfl⟩
      rw [upd_self, Ty.inst_move, upd_self, Ty.move_congr (ρ' := ρ) (ν' := ν) hold
        (fun r hr => ⟨hold _ hr.has, rfl⟩) hs] at ih'
      exact ih'

/-- A supported type, renamed, is the type moved. -/
theorem Ty.ren_eq_move (f : WRef → Pos) (ν : Root → Name) {P : Pos → Prop} {Q : Root → Prop} :
    ∀ (k : ℕ) (A : Ty), A.Supp P Q k → A.ren f k = A.move (fun p => f (.free p)) ν
  | _, .base, _ => rfl
  | _, .unit, _ => rfl
  | k, .prod A B, ⟨h₁, h₂⟩ => by
      rw [Ty.ren, Ty.move, Ty.ren_eq_move f ν k A h₁, Ty.ren_eq_move f ν k B h₂]
  | k, .nu B, h => by rw [Ty.ren, Ty.move, Ty.ren_eq_move f ν (k + 1) B h]
  | k, .at w A, ⟨hw, hA⟩ => by
      rw [Ty.ren, Ty.move, Ty.ren_eq_move f ν k A hA]
      cases w with
      | free q => rfl
      | bnd i =>
          change Ty.at (if i < k then .bnd i else _) _ = _
          rw [if_pos (show i < k from hw)]
          rfl
  | k, .dia A, h => by rw [Ty.ren, Ty.move, Ty.ren_eq_move f ν (k + 1) A h]

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)} {hSer : Serial g}

/-- ⭐**A stage carrying a tree's positions along a map of references**, with a value pair of an
    axiom from the focus's image. -/
theorem onto_stage (V : View) (ws : WRef → (model g S H hSer).frame.W)
    (hws : ∀ a b, V.tree.ArrowW a b → (model g S H hSer).frame.R (ws a) (ws b)) {k : Kind}
    {v : (model g S H hSer).frame.W} (hk : (model g S H hSer).frame.RelK k (ws (.free V.focus)) v) :
    ∃ n, Tree.PosMap (fun p => (ws (.free p)).1) V.tree (g.L n) ∧
      (g.L n).ArrowK k (ws (.free V.focus)).1 v.1 := by
  set Ps := V.tree.map Prod.fst
  obtain ⟨nT, hnT⟩ := exists_stage_all
    (fun p n => (g.L n).Has (ws (.free p)).1 ∧ ∀ q ∈ Ps, ∀ b, q = b :: p → V.tree.Has p →
      V.tree.Has q → (g.L n).Arrow (ws (.free p)).1 (ws (.free q)).1)
    (fun _ _ _ hm h => ⟨Grow.has_up hm h.1,
      fun q hq b e hp h' => arrow_of_le hm (h.2 q hq b e hp h')⟩)
    Ps fun p _ => by
      obtain ⟨n, hn⟩ := (ws (.free p)).2
      obtain ⟨n', hn'⟩ := exists_stage_all (fun q n => ∀ b, q = b :: p → V.tree.Has p →
          V.tree.Has q → (g.L n).Arrow (ws (.free p)).1 (ws (.free q)).1)
        (fun _ _ _ hm h b e hp hq => arrow_of_le hm (h b e hp hq)) Ps fun q _ => by
          by_cases hh : ∃ b, q = b :: p ∧ V.tree.Has p ∧ V.tree.Has q
          · obtain ⟨b, rfl, hp, hq⟩ := hh
            obtain ⟨n, hn⟩ := hws (.free p) (.free (b :: p)) (Tree.Arrow.up hp hq)
            exact ⟨n, fun _ _ _ _ => hn⟩
          · exact ⟨0, fun b e hp hq => absurd ⟨b, e, hp, hq⟩ hh⟩
      exact ⟨max n n', Grow.has_up (Nat.le_max_left _ _) hn,
        fun q hq b e hp h' => arrow_of_le (Nat.le_max_right _ _) (hn' q hq b e hp h')⟩
  obtain ⟨nK, hK⟩ := relK_stage hk
  have hT₁ : nT ≤ max nT nK := Nat.le_max_left _ _
  exact ⟨max nT nK, ⟨fun p hp => Grow.has_up hT₁ (hnT p (Tree.mem_of_has hp)).1,
      fun p hp => (g.C (max nT nK)).thawed _
        (Grow.has_up hT₁ (hnT p (Tree.mem_of_has (Tree.Free.has hp))).1),
      fun p b hp hb => arrow_of_le hT₁
        ((hnT p (Tree.mem_of_has hp)).2 _ (Tree.mem_of_has hb) b rfl hp hb)⟩,
    (g.mono (Nat.le_max_right _ _)).sk.arrowK hK⟩

/-- ⭐**The canonical model satisfies the onto conditions.** -/
theorem onto (H : Henk g S) : (model g S H hSer).Onto := by
  refine ⟨fun {k} hs V B ws hws hB v hk => ?_, fun {k} hs V A ws hws hA v hk => ?_,
    fun hs V A ws hws t hl hT hB => ?_, fun hs V A ws hws t hl hT hA => ?_,
    fun hs V A ws hws s hl hT hU => ?_, fun hs V A ws hws s hl hT hU => ?_, fun hD hs w => ?_⟩
  · obtain ⟨n, hPM, hKN⟩ := onto_stage V ws hws hk
    have hw : (g.L n).Has (ws (.free V.focus)).1 := hKN.arrow.has.1
    have hB' : (g.L n).WfTy (ws (.free V.focus)).1 (.nu (B.ren (fun r => (ws r).1) 1)) := by
      have := hB.map (ν := fun r => r.name) hPM V.good (g.C n).good V.here
      rw [← Ty.ren_eq_move (fun r => (ws r).1) (fun r => r.name) 0 (.nu B)
        (hB.supp V.good V.here)] at this
      exact this
    have hl := Grow.cx_lim (g := g) hw
    have hT' : (g.cx n _ hw).toView.WfTy ((B.ren (fun r => (ws r).1) 1).inst 0 v.1) :=
      Tree.WfTy.inst_arrow (V := (g.cx n _ hw).toView) hB' hKN.arrow
    have hsat := (truth (hSer := hSer) H hl (WFF.ontoBox (σ := σ) _ hKN.arrow hT' hB')).mpr
      (Holds.map (Holds.top hl) (.law (.ontoBox hs hKN hT' hB') (Proof.Raw.hyp List.mem_cons_self)))
    refine Model.box_transfer (G₁ := fun u => (env H hSer).semTy (Bnd.cons u (env H hSer).ρ₀)
        ((env H hSer).world (ws (.free V.focus)).1) (B.ren (fun r => (ws r).1) 1))
      (G₂ := fun u => SemTy.ofTy (RefMap.cons u ws) (ws (.free V.focus)) B)
      (env_world H (ws (.free V.focus))) (env_world H v) ?_
      (Model.box_of_sat (Model.Closed.full (closed H)) (env_fits_lim H hl) hKN.arrow hT' hB' hsat)
    funext u
    rw [Env.semTy_ofTy, Env.wsem_cons, env_wsem, env_world]
    exact fam_ws ws (Ty.within_refs 1 B) u _
  · obtain ⟨n, hPM, hKN⟩ := onto_stage V ws hws hk
    have hw : (g.L n).Has (ws (.free V.focus)).1 := hKN.arrow.has.1
    have hA' : (g.L n).WfTy (ws (.free V.focus)).1 (.dia (A.ren (fun r => (ws r).1) 1)) := by
      have := hA.map (ν := fun r => r.name) hPM V.good (g.C n).good V.here
      rw [← Ty.ren_eq_move (fun r => (ws r).1) (fun r => r.name) 0 (.dia A)
        (hA.supp V.good V.here)] at this
      exact this
    have hl := Grow.cx_lim (g := g) hw
    have hT' : (g.cx n _ hw).toView.WfTy
        (.at (.free v.1) ((A.ren (fun r => (ws r).1) 1).inst 0 v.1)) :=
      .at hKN.arrow (Tree.WfTy.inst_arrow_dia (V := (g.cx n _ hw).toView) hA' hKN.arrow)
    have hsat := (truth (hSer := hSer) H hl (WFF.ontoDia (σ := σ) _ hKN.arrow hT' hA')).mpr
      (Holds.map (Holds.top hl) (.law (.ontoDia hs hKN hT' hA') (Proof.Raw.hyp List.mem_cons_self)))
    refine Model.dia_transfer (G₁ := fun u => (env H hSer).semTy (Bnd.cons u (env H hSer).ρ₀)
        u (A.ren (fun r => (ws r).1) 1))
      (G₂ := fun u => SemTy.ofTy (RefMap.cons u ws) u A)
      (env_world H (ws (.free V.focus))) (env_world H v) ?_
      (Model.dia_of_sat (Model.Closed.full (closed H)) (env_fits_lim H hl) hKN.arrow hT' hA' hsat)
    funext u
    rw [Env.semTy_ofTy, Env.wsem_cons, env_wsem]
    exact fam_ws ws (Ty.within_refs 1 A) u u
  · obtain ⟨n, hPM, hKN⟩ := onto_stage (k := .edge) V ws hws (hws (.free V.focus) (.free t) hl.2)
    have hw : (g.L n).Has (ws (.free V.focus)).1 := hKN.has.1
    have hl' : (g.L n).LiftK .comp (ws (.free V.focus)).1 (ws (.free t)).1 := ⟨hl.1, hKN⟩
    have hB' : (g.L n).WfTy (ws (.free V.focus)).1 (A.ren (fun r => (ws r).1) 1).boxT := by
      have := hB.map (ν := fun r => r.name) hPM V.good (g.C n).good V.here
      rw [← Ty.ren_eq_move (fun r => (ws r).1) (fun r => r.name) 0 A.boxT
        (hB.supp V.good V.here)] at this
      exact this
    have hT' : (g.L n).WfTy (ws (.free V.focus)).1
        (.at (.free (ws (.free t)).1) (A.ren (fun r => (ws r).1) 1).boxT) := by
      have := hT.map (ν := fun r => r.name) hPM V.good (g.C n).good V.here
      rw [← Ty.ren_eq_move (fun r => (ws r).1) (fun r => r.name) 0 (.at (.free t) A.boxT)
        (hT.supp V.good V.here)] at this
      exact this
    have hl := Grow.cx_lim (g := g) hw
    have hsat := (truth (hSer := hSer) H hl (WFF.ontoLiftB (σ := σ) (g.cx n _ hw) hl' hT' hB')).mpr
      (Holds.map (Holds.top hl) (.law (LawInst.ontoLiftB (Γ := g.cx n _ hw) hs hl' hT' hB')
        (Proof.Raw.hyp List.mem_cons_self)))
    refine Model.liftB_transfer
      (F₁ := fun u => (env H hSer).semTy (Bnd.cons u (env H hSer).ρ₀) u
        (A.ren (fun r => (ws r).1) 1))
      (F₂ := fun u => SemTy.ofTy (RefMap.cons u ws) u A)
      (env_world H (ws (.free V.focus))) (env_world H (ws (.free t))) ?_
      ((Model.sat_ontoLiftB (Model.Closed.full (closed H)) (env_fits_lim H hl) hl' hT' hB').mp
        hsat)
    funext u
    rw [Env.semTy_ofTy, Env.wsem_cons, env_wsem]
    exact fam_ws ws (Ty.within_refs 1 A) u u
  · obtain ⟨n, hPM, hKN⟩ := onto_stage (k := .edge) V ws hws (hws (.free V.focus) (.free t) hl.2)
    have hw : (g.L n).Has (ws (.free V.focus)).1 := hKN.has.1
    have hl' : (g.L n).LiftK .comp (ws (.free V.focus)).1 (ws (.free t)).1 := ⟨hl.1, hKN⟩
    have hA' : (g.L n).WfTy (ws (.free V.focus)).1 (.dia (A.ren (fun r => (ws r).1) 1)) := by
      have := hA.map (ν := fun r => r.name) hPM V.good (g.C n).good V.here
      rw [← Ty.ren_eq_move (fun r => (ws r).1) (fun r => r.name) 0 (.dia A)
        (hA.supp V.good V.here)] at this
      exact this
    have hT' : (g.L n).WfTy (ws (.free V.focus)).1
        (.at (.free (ws (.free t)).1) (.dia (A.ren (fun r => (ws r).1) 1))) := by
      have := hT.map (ν := fun r => r.name) hPM V.good (g.C n).good V.here
      rw [← Ty.ren_eq_move (fun r => (ws r).1) (fun r => r.name) 0 (.at (.free t) (.dia A))
        (hT.supp V.good V.here)] at this
      exact this
    have hl := Grow.cx_lim (g := g) hw
    have hsat := (truth (hSer := hSer) H hl (WFF.ontoLiftD (σ := σ) (g.cx n _ hw) hl' hT' hA')).mpr
      (Holds.map (Holds.top hl) (.law (LawInst.ontoLiftD (Γ := g.cx n _ hw) hs hl' hT' hA')
        (Proof.Raw.hyp List.mem_cons_self)))
    refine Model.liftD_transfer'
      (G₁ := fun u => (env H hSer).semTy (Bnd.cons u (env H hSer).ρ₀) u
        (A.ren (fun r => (ws r).1) 1))
      (G₂ := fun u => SemTy.ofTy (RefMap.cons u ws) u A)
      (env_world H (ws (.free V.focus))) (env_world H (ws (.free t))) ?_
      ((Model.sat_ontoLiftD (Model.Closed.full (closed H)) (env_fits_lim H hl) hl' hT' hA').mp
        hsat)
    funext u
    rw [Env.semTy_ofTy, Env.wsem_cons, env_wsem]
    exact fam_ws ws (Ty.within_refs 1 A) u u
  · obtain ⟨n, hPM, hKN⟩ := onto_stage (k := .edge) V ws hws (hws (.free V.focus) (.free s) hl.2)
    have hw : (g.L n).Has (ws (.free V.focus)).1 := hKN.has.1
    have hl' : (g.L n).LiftK .eucl (ws (.free s)).1 (ws (.free V.focus)).1 := ⟨hl.1, hKN⟩
    have hT' : (g.L n).WfTy (ws (.free V.focus)).1 (A.ren (fun r => (ws r).1) 1).boxT := by
      have := hT.map (ν := fun r => r.name) hPM V.good (g.C n).good V.here
      rw [← Ty.ren_eq_move (fun r => (ws r).1) (fun r => r.name) 0 A.boxT
        (hT.supp V.good V.here)] at this
      exact this
    have hU' : (g.L n).WfTy (ws (.free V.focus)).1
        (.at (.free (ws (.free s)).1) (A.ren (fun r => (ws r).1) 1).boxT) := by
      have := hU.map (ν := fun r => r.name) hPM V.good (g.C n).good V.here
      rw [← Ty.ren_eq_move (fun r => (ws r).1) (fun r => r.name) 0 (.at (.free s) A.boxT)
        (hU.supp V.good V.here)] at this
      exact this
    have hl := Grow.cx_lim (g := g) hw
    have hsat := (truth (hSer := hSer) H hl (WFF.ontoLiftBE (σ := σ) (g.cx n _ hw) hl' hT' hU')).mpr
      (Holds.map (Holds.top hl) (.law (LawInst.ontoLiftBE (Γ := g.cx n _ hw) hs hl' hT' hU')
        (Proof.Raw.hyp List.mem_cons_self)))
    refine Model.liftB_transfer
      (F₁ := fun u => (env H hSer).semTy (Bnd.cons u (env H hSer).ρ₀) u
        (A.ren (fun r => (ws r).1) 1))
      (F₂ := fun u => SemTy.ofTy (RefMap.cons u ws) u A)
      (env_world H (ws (.free s))) (env_world H (ws (.free V.focus))) ?_
      ((Model.sat_ontoLiftBE (Model.Closed.full (closed H)) (env_fits_lim H hl) hl' hT' hU').mp
        hsat)
    funext u
    rw [Env.semTy_ofTy, Env.wsem_cons, env_wsem]
    exact fam_ws ws (Ty.within_refs 1 A) u u
  · obtain ⟨n, hPM, hKN⟩ := onto_stage (k := .edge) V ws hws (hws (.free V.focus) (.free s) hl.2)
    have hw : (g.L n).Has (ws (.free V.focus)).1 := hKN.has.1
    have hl' : (g.L n).LiftK .eucl (ws (.free s)).1 (ws (.free V.focus)).1 := ⟨hl.1, hKN⟩
    have hT' : (g.L n).WfTy (ws (.free V.focus)).1 (.dia (A.ren (fun r => (ws r).1) 1)) := by
      have := hT.map (ν := fun r => r.name) hPM V.good (g.C n).good V.here
      rw [← Ty.ren_eq_move (fun r => (ws r).1) (fun r => r.name) 0 (.dia A)
        (hT.supp V.good V.here)] at this
      exact this
    have hU' : (g.L n).WfTy (ws (.free V.focus)).1
        (.at (.free (ws (.free s)).1) (.dia (A.ren (fun r => (ws r).1) 1))) := by
      have := hU.map (ν := fun r => r.name) hPM V.good (g.C n).good V.here
      rw [← Ty.ren_eq_move (fun r => (ws r).1) (fun r => r.name) 0 (.at (.free s) (.dia A))
        (hU.supp V.good V.here)] at this
      exact this
    have hl := Grow.cx_lim (g := g) hw
    have hsat := (truth (hSer := hSer) H hl (WFF.ontoLiftDE (σ := σ) (g.cx n _ hw) hl' hT' hU')).mpr
      (Holds.map (Holds.top hl) (.law (LawInst.ontoLiftDE (Γ := g.cx n _ hw) hs hl' hT' hU')
        (Proof.Raw.hyp List.mem_cons_self)))
    refine Model.liftD_transfer'
      (G₁ := fun u => (env H hSer).semTy (Bnd.cons u (env H hSer).ρ₀) u
        (A.ren (fun r => (ws r).1) 1))
      (G₂ := fun u => SemTy.ofTy (RefMap.cons u ws) u A)
      (env_world H (ws (.free s))) (env_world H (ws (.free V.focus))) ?_
      ((Model.sat_ontoLiftDE (Model.Closed.full (closed H)) (env_fits_lim H hl) hl' hT' hU').mp
        hsat)
    funext u
    rw [Env.semTy_ofTy, Env.wsem_cons, env_wsem]
    exact fam_ws ws (Ty.within_refs 1 A) u u
  · obtain ⟨n, hw⟩ := w.2
    have hl := Grow.cx_lim (g := g) hw
    have hsat := (truth (hSer := hSer) H hl (WFF.dStrong (σ := σ) _)).mpr
      (Holds.map (Holds.top hl) (.law (.dStrong hD hs) (Proof.Raw.hyp List.mem_cons_self)))
    have h := (Model.sat_dStrong _).mp hsat
    rw [show (g.cx n _ hw).focus = w.1 from rfl, env_world H w] at h
    exact h

end Canon

end V14
