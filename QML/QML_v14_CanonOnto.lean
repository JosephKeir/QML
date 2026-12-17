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

/-- A supported type's references are positions where the support says. -/
theorem Ty.within_of_supp {P : Pos → Prop} {Q : Root → Prop} :
    ∀ {k : ℕ} {A : Ty}, A.Supp P Q k → A.Within (fun r => ∃ p, r = .free p ∧ P p) k
  | _, .base, _ => trivial
  | _, .unit, _ => trivial
  | _, .prod A B, ⟨h₁, h₂⟩ => ⟨Ty.within_of_supp (A := A) h₁, Ty.within_of_supp (A := B) h₂⟩
  | k, .nu B, h => Ty.within_of_supp (k := k + 1) (A := B) h
  | k, .at w A, ⟨h₁, h₂⟩ => by
      refine ⟨?_, Ty.within_of_supp (A := A) h₂⟩
      cases w with
      | free q => exact ⟨q, rfl, h₁⟩
      | bnd i =>
          intro hk
          exact absurd (show i < k from h₁) (Nat.not_lt.mpr hk)
  | k, .dia A, h => Ty.within_of_supp (k := k + 1) (A := A) h

/-- A map of positions carried to a later stage. -/
theorem Tree.PosMap.stage_up {g : Grow} {ρ : Pos → Pos} {L : Tree} {n m : ℕ}
    (h : Tree.PosMap ρ L (g.L n)) (hm : n ≤ m) : Tree.PosMap ρ L (g.L m) :=
  ⟨fun p hp => Grow.has_up hm (h.has p hp),
    fun p hp => (g.C m).thawed _ (Grow.has_up hm (h.has p (Tree.Free.has hp))),
    fun p b hp hb => Canon.arrow_of_le hm (h.up p b hp hb)⟩

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)} {hSer : Serial g}

/-- ⭐**A stage carrying a tree's positions along a map of references.** -/
theorem onto_stage₀ (V : View) (ws : WRef → (model g S H hSer).frame.W)
    (hws : ∀ a b, V.tree.ArrowW a b → (model g S H hSer).frame.R (ws a) (ws b)) :
    ∃ n, Tree.PosMap (fun p => (ws (.free p)).1) V.tree (g.L n) := by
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
  exact ⟨nT, fun p hp => (hnT p (Tree.mem_of_has hp)).1,
    fun p hp => (g.C nT).thawed _ (hnT p (Tree.mem_of_has (Tree.Free.has hp))).1,
    fun p b hp hb => (hnT p (Tree.mem_of_has hp)).2 _ (Tree.mem_of_has hb) b rfl hp hb⟩

/-- ⭐**A stage carrying a tree's positions along a map of references**, with a value pair of an
    axiom from the focus's image. -/
theorem onto_stage (V : View) (ws : WRef → (model g S H hSer).frame.W)
    (hws : ∀ a b, V.tree.ArrowW a b → (model g S H hSer).frame.R (ws a) (ws b)) {k : Kind}
    {v : (model g S H hSer).frame.W} (hk : (model g S H hSer).frame.RelK k (ws (.free V.focus)) v) :
    ∃ n, Tree.PosMap (fun p => (ws (.free p)).1) V.tree (g.L n) ∧
      (g.L n).ArrowK k (ws (.free V.focus)).1 v.1 := by
  obtain ⟨nT, hT⟩ := onto_stage₀ V ws hws
  obtain ⟨nK, hK⟩ := relK_stage hk
  exact ⟨max nT nK, hT.stage_up (Nat.le_max_left _ _),
    (g.mono (Nat.le_max_right _ _)).sk.arrowK hK⟩

/-- ⭐**D's successor in the canonical model**: a satisfied `serD` at a stage has its body
    satisfied, moved to a successor reached at a later stage. -/
theorem serD_succ (H : Henk g S) {Δ : Ctx} {n : ℕ} (hin : Δ.In (g.C n))
    {φ : WFF σ (Δ.nu Δ.focus Δ.here)} (h : sat (env H hSer) (WFF.serD Δ φ)) :
    ∃ v : g.World, ∃ K, ∃ hinK : Δ.In (g.C K), ∃ ha : (g.L K).Arrow Δ.focus v.1,
      sat (env H hSer) (φ.move (nu_moves hinK Δ.here ha)) := by
  by_contra hn
  refine h fun v hv hφ => hn ?_
  have hmn : (g.L n).Has Δ.focus := hin.tree.sk.has _ Δ.here
  have hw : ((env H hSer).world Δ.focus).1 = Δ.focus := by
    change (wd g Δ.focus).1 = Δ.focus
    rw [wd_stage hmn]
  have hv' : Acc g Δ.focus v.1 := by rw [← hw]; exact hv
  obtain ⟨K, hnK, ha⟩ := Acc.at_stage (g := g) hv' n
  have al := Env.along_nuE (env H hSer) Δ Δ.focus Δ.here v.1
  rw [env_world H v] at al
  exact ⟨v, K, hin.up hnK, ha, (sat_move (nu_moves (hin.up hnK) Δ.here ha) φ al).mpr hφ⟩

/-- D's references: `ν`'s new branch to the stage's, then to the successor; the rest to their
    worlds. -/
theorem d_refs (V : View) (ws : WRef → g.World) {n : ℕ}
    (hPM : Tree.PosMap (fun p => (ws (.free p)).1) V.tree (g.L n)) (v : g.World) :
    ∀ r, (∃ p, r = .free p ∧ (V.addChild V.focus V.here false).tree.Has p) →
      RefMap.upd ws (V.newAt V.focus) v r = wd g (upd (fun p => p)
        ((g.C n).bd :: (ws (.free V.focus)).1) v.1
        (RefPos.upd (fun r => (ws r).1) (V.newAt V.focus)
          ((g.C n).bd :: (ws (.free V.focus)).1) r)) := by
  rintro r ⟨p, rfl, hp⟩
  by_cases ep : p = V.newAt V.focus
  · subst ep
    simp only [RefMap.upd, RefPos.upd, if_true, upd_self, wd_world]
  · have hpV : V.tree.Has p := (Tree.has_add hp).resolve_left ep
    have hne : (ws (.free p)).1 ≠ (g.C n).bd :: (ws (.free V.focus)).1 := fun e =>
      (g.C n).toView.not_has_bd _ (e ▸ hPM.has p hpV)
    have e' : WRef.free p ≠ WRef.free (V.newAt V.focus) := fun e => ep (by injection e)
    simp only [RefMap.upd, RefPos.upd, if_neg e', upd_ne hne, wd_world]

/-- D's stage: the tree, with `ν`'s new branch, carried to a stage's, with its new branch. -/
theorem d_posMap (V : View) (ws : WRef → g.World) {n : ℕ}
    (hPM : Tree.PosMap (fun p => (ws (.free p)).1) V.tree (g.L n)) :
    Tree.PosMap (fun p => RefPos.upd (fun r => (ws r).1) (V.newAt V.focus)
        ((g.C n).bd :: (ws (.free V.focus)).1) (.free p))
      (V.addChild V.focus V.here false).tree
      ((g.L n).add ((g.C n).bd :: (ws (.free V.focus)).1) false) := by
  have e : (fun p => RefPos.upd (fun r => (ws r).1) (V.newAt V.focus)
      ((g.C n).bd :: (ws (.free V.focus)).1) (.free p)) =
      upd (fun p => (ws (.free p)).1) (V.bd :: V.focus) ((g.C n).bd :: (ws (.free V.focus)).1) := by
    funext p
    by_cases ep : p = V.bd :: V.focus
    · subst ep
      simp only [RefPos.upd, if_true, upd_self]
    · have e' : WRef.free p ≠ WRef.free (V.newAt V.focus) := fun e => ep (by injection e)
      simp only [RefPos.upd, if_neg e', upd_ne ep]
  rw [e]
  exact hPM.addFreshB V.good ((g.C n).good.freshB (Nat.le_refl _)) V.here false

/-- ⭐**The canonical model satisfies the onto conditions.** -/
theorem onto (H : Henk g S) : (model g S H hSer).Onto := by
  refine ⟨fun {k} hs V B ws hws hB v hk => ?_, fun {k} hs V A ws hws hA v hk => ?_,
    fun hs V A ws hws t hl hT hB => ?_, fun hs V A ws hws t hl hT hA => ?_,
    fun hs V A ws hws s hl hT hU => ?_, fun hs V A ws hws s hl hT hU => ?_,
    fun hD hs V B ws hws hB => ?_, fun hD hs V A ws hws hA => ?_,
    fun hD hs V B ws hws hB => ?_, fun hD hs V A ws hws hA => ?_⟩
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
  · obtain ⟨n, hPM⟩ := onto_stage₀ V ws hws
    have hw : (g.L n).Has (ws (.free V.focus)).1 := hPM.has _ V.here
    have hPM' := d_posMap V ws hPM
    have hrefs := d_refs V ws hPM
    set q : Pos := (g.C n).bd :: (ws (.free V.focus)).1 with hq
    have hl := Grow.cx_lim (g := g) hw
    have hin : (g.cx n _ hw).In (g.C n) := Ctx.place_in _ _ hw
    have hsV := hB.supp (V.addChild V.focus V.here false).good
      (V.addChild V.focus V.here false).here
    have hB' := hB.map (ν := fun r => r.name) hPM' (V.addChild V.focus V.here false).good
      ((g.cx n _ hw).nu _ hw).good (V.addChild V.focus V.here false).here
    have hfoc : RefPos.upd (fun r => (ws r).1) (V.newAt V.focus)
        q (.free V.focus) = (ws (.free V.focus)).1 :=
      if_neg fun e => V.ne_newAt V.here V.focus (by injection e)
    rw [← Ty.ren_eq_move _ (fun r => r.name) 0 _ hsV] at hB'
    erw [hfoc] at hB'
    change ((g.cx n _ hw).nu _ hw).toView.WfTy (.nu (B.ren _ 1)) at hB'
    have hT' := Tree.WfTy.inst_arrow (V := ((g.cx n _ hw).nu _ hw).toView) hB'
      ((g.cx n _ hw).arrow_nu _ hw)
    have hsat := (truth (hSer := hSer) H hl (WFF.serD (g.cx n _ hw)
      (WFF.ontoBox (σ := σ) _ ((g.cx n _ hw).arrow_nu _ hw) hT' hB'))).mpr
      (Holds.map (Holds.top hl) (.law (.ontoBoxD hD hs hT' hB') (Proof.Raw.hyp List.mem_cons_self)))
    obtain ⟨v, K, hinK, ha, hφ⟩ := serD_succ H hin hsat
    have N := nu_moves (g := g) hinK (g.cx n _ hw).here ha
    have ha'' : (Ctx.on (g.cx n _ hw) (g.C K) hinK).tree.Arrow
        (Ctx.on (g.cx n _ hw) (g.C K) hinK).focus (upd (fun p => p) q v.1 q) := by
      rw [upd_self]; exact ha
    have ev : (env H hSer).world (upd (fun p => p) q v.1 q) = v := by
      rw [upd_self, env_world]
    have hT'' := N.wfTy hT'
    rw [Ty.inst_move] at hT''
    rw [WFF.ontoBox_move N _ hT' hB' ha'' hT'' (N.wfTy hB')] at hφ
    have P := Model.box_of_sat (Model.Closed.full (closed H)) (env_fits_lim H (lim_on hinK)) ha''
      hT'' (N.wfTy hB') hφ
    refine ⟨v, ⟨K, ha⟩, ?_⟩
    refine Model.box_transfer (G₁ := fun u => (env H hSer).semTy (Bnd.cons u (env H hSer).ρ₀)
        ((env H hSer).world (ws (.free V.focus)).1)
        ((B.ren (RefPos.upd (fun r => (ws r).1) (V.newAt V.focus) q) 1).move
          (upd (fun p => p) q v.1) (fun r => r.name)))
      (G₂ := fun u => SemTy.ofTy (RefMap.cons u (RefMap.upd ws (V.newAt V.focus) v))
        (ws (.free V.focus)) B)
      (env_world H _) ev ?_ P
    funext u
    rw [Env.semTy_ofTy, Env.wsem_cons, env_wsem, env_world]
    exact congrFun (fam_ren (ν := fun r => r.name) (hrefs v)
      (Ty.within_of_supp (k := 0) (A := .nu B) hsV) _) u
  · obtain ⟨n, hPM⟩ := onto_stage₀ V ws hws
    have hw : (g.L n).Has (ws (.free V.focus)).1 := hPM.has _ V.here
    have hPM' := d_posMap V ws hPM
    have hrefs := d_refs V ws hPM
    set q : Pos := (g.C n).bd :: (ws (.free V.focus)).1 with hq
    have hl := Grow.cx_lim (g := g) hw
    have hin : (g.cx n _ hw).In (g.C n) := Ctx.place_in _ _ hw
    have hsV := hA.supp (V.addChild V.focus V.here false).good
      (V.addChild V.focus V.here false).here
    have hA' := hA.map (ν := fun r => r.name) hPM' (V.addChild V.focus V.here false).good
      ((g.cx n _ hw).nu _ hw).good (V.addChild V.focus V.here false).here
    have hfoc : RefPos.upd (fun r => (ws r).1) (V.newAt V.focus)
        q (.free V.focus) = (ws (.free V.focus)).1 :=
      if_neg fun e => V.ne_newAt V.here V.focus (by injection e)
    rw [← Ty.ren_eq_move _ (fun r => r.name) 0 _ hsV] at hA'
    erw [hfoc] at hA'
    change ((g.cx n _ hw).nu _ hw).toView.WfTy (.dia (A.ren _ 1)) at hA'
    have hT' : ((g.cx n _ hw).nu _ hw).toView.WfTy (.at (.free ((g.cx n _ hw).newAt
        (g.cx n _ hw).focus)) ((A.ren _ 1).inst 0 ((g.cx n _ hw).newAt (g.cx n _ hw).focus))) :=
      .at ((g.cx n _ hw).arrow_nu _ hw) (Tree.WfTy.inst_arrow_dia
        (V := ((g.cx n _ hw).nu _ hw).toView) hA' ((g.cx n _ hw).arrow_nu _ hw))
    have hsat := (truth (hSer := hSer) H hl (WFF.serD (g.cx n _ hw)
      (WFF.ontoDia (σ := σ) _ ((g.cx n _ hw).arrow_nu _ hw) hT' hA'))).mpr
      (Holds.map (Holds.top hl) (.law (.ontoDiaD hD hs hT' hA') (Proof.Raw.hyp List.mem_cons_self)))
    obtain ⟨v, K, hinK, ha, hφ⟩ := serD_succ H hin hsat
    have N := nu_moves (g := g) hinK (g.cx n _ hw).here ha
    have ha'' : (Ctx.on (g.cx n _ hw) (g.C K) hinK).tree.Arrow
        (Ctx.on (g.cx n _ hw) (g.C K) hinK).focus (upd (fun p => p) q v.1 q) := by
      rw [upd_self]; exact ha
    have ev : (env H hSer).world (upd (fun p => p) q v.1 q) = v := by
      rw [upd_self, env_world]
    have hT'' : (Ctx.on (g.cx n _ hw) (g.C K) hinK).toView.WfTy
        (.at (.free (upd (fun p => p) q v.1 q))
          (((A.ren (RefPos.upd (fun r => (ws r).1) (V.newAt V.focus) q) 1).move
            (upd (fun p => p) q v.1) (fun r => r.name)).inst 0
            (upd (fun p => p) q v.1 q))) := by
      rw [← Ty.inst_move]; exact N.wfTy hT'
    rw [WFF.ontoDia_move N _ hT' hA' ha'' hT'' (N.wfTy hA')] at hφ
    have P := Model.dia_of_sat (Model.Closed.full (closed H)) (env_fits_lim H (lim_on hinK)) ha''
      hT'' (N.wfTy hA') hφ
    refine ⟨v, ⟨K, ha⟩, ?_⟩
    refine Model.dia_transfer (G₁ := fun u => (env H hSer).semTy (Bnd.cons u (env H hSer).ρ₀) u
        ((A.ren (RefPos.upd (fun r => (ws r).1) (V.newAt V.focus) q) 1).move
          (upd (fun p => p) q v.1) (fun r => r.name)))
      (G₂ := fun u => SemTy.ofTy (RefMap.cons u (RefMap.upd ws (V.newAt V.focus) v)) u A)
      (env_world H _) ev ?_ P
    funext u
    rw [Env.semTy_ofTy, Env.wsem_cons, env_wsem]
    exact congrFun (fam_ren (ν := fun r => r.name) (hrefs v)
      (Ty.within_of_supp (k := 0) (A := .dia A) hsV) u) u
  · obtain ⟨n, hPM⟩ := onto_stage₀ V ws hws
    have hw : (g.L n).Has (ws (.free V.focus)).1 := hPM.has _ V.here
    have hPM' := d_posMap V ws hPM
    have hrefs := d_refs V ws hPM
    set q : Pos := (g.C n).bd :: (ws (.free V.focus)).1 with hq
    have hl := Grow.cx_lim (g := g) hw
    have hin : (g.cx n _ hw).In (g.C n) := Ctx.place_in _ _ hw
    have hsV := hB.supp (V.addChild V.focus V.here false).good
      (V.addChild V.focus V.here false).here
    have hB' := hB.map (ν := fun r => r.name) hPM' (V.addChild V.focus V.here false).good
      ((g.cx n _ hw).nu _ hw).good (V.addChild V.focus V.here false).here
    have hfoc : RefPos.upd (fun r => (ws r).1) (V.newAt V.focus)
        q (.free V.focus) = (ws (.free V.focus)).1 :=
      if_neg fun e => V.ne_newAt V.here V.focus (by injection e)
    rw [← Ty.ren_eq_move _ (fun r => r.name) 0 _ hsV] at hB'
    erw [hfoc] at hB'
    change ((g.cx n _ hw).nu _ hw).toView.WfTy (.nu (B.ren _ 1)) at hB'
    have hT' := Tree.WfTy.inst_arrow (V := ((g.cx n _ hw).nu _ hw).toView) hB'
      ((g.cx n _ hw).arrow_nu _ hw)
    have hsat := (truth (hSer := hSer) H hl (WFF.serD (g.cx n _ hw)
      (WFF.injBox (σ := σ) _ ((g.cx n _ hw).arrow_nu _ hw) hT' hB'))).mpr
      (Holds.map (Holds.top hl) (.law (.injBoxD hD hs hT' hB') (Proof.Raw.hyp List.mem_cons_self)))
    obtain ⟨v, K, hinK, ha, hφ⟩ := serD_succ H hin hsat
    have N := nu_moves (g := g) hinK (g.cx n _ hw).here ha
    have ha'' : (Ctx.on (g.cx n _ hw) (g.C K) hinK).tree.Arrow
        (Ctx.on (g.cx n _ hw) (g.C K) hinK).focus (upd (fun p => p) q v.1 q) := by
      rw [upd_self]; exact ha
    have ev : (env H hSer).world (upd (fun p => p) q v.1 q) = v := by
      rw [upd_self, env_world]
    have hT'' := N.wfTy hT'
    rw [Ty.inst_move] at hT''
    rw [WFF.injBox_move N _ hT' hB' ha'' hT'' (N.wfTy hB')] at hφ
    have P := (Model.sat_injBox (Model.Closed.full (closed H)) (env_fits_lim H (lim_on hinK)) ha''
      hT'' (N.wfTy hB')).mp hφ
    refine ⟨v, ⟨K, ha⟩, ?_⟩
    refine Model.injB_transfer (G₁ := fun u => (env H hSer).semTy (Bnd.cons u (env H hSer).ρ₀)
        ((env H hSer).world (ws (.free V.focus)).1)
        ((B.ren (RefPos.upd (fun r => (ws r).1) (V.newAt V.focus)
          q) 1).move
          (upd (fun p => p) q v.1) (fun r => r.name)))
      (G₂ := fun u => SemTy.ofTy (RefMap.cons u (RefMap.upd ws (V.newAt V.focus) v))
        (ws (.free V.focus)) B)
      (env_world H _) ev ?_ _ _ P
    funext u
    rw [Env.semTy_ofTy, Env.wsem_cons, env_wsem, env_world]
    exact congrFun (fam_ren (ν := fun r => r.name) (hrefs v)
      (Ty.within_of_supp (k := 0) (A := .nu B) hsV) _) u
  · obtain ⟨n, hPM⟩ := onto_stage₀ V ws hws
    have hw : (g.L n).Has (ws (.free V.focus)).1 := hPM.has _ V.here
    have hPM' := d_posMap V ws hPM
    have hrefs := d_refs V ws hPM
    set q : Pos := (g.C n).bd :: (ws (.free V.focus)).1 with hq
    have hl := Grow.cx_lim (g := g) hw
    have hin : (g.cx n _ hw).In (g.C n) := Ctx.place_in _ _ hw
    have hsV := hA.supp (V.addChild V.focus V.here false).good
      (V.addChild V.focus V.here false).here
    have hA' := hA.map (ν := fun r => r.name) hPM' (V.addChild V.focus V.here false).good
      ((g.cx n _ hw).nu _ hw).good (V.addChild V.focus V.here false).here
    have hfoc : RefPos.upd (fun r => (ws r).1) (V.newAt V.focus)
        q (.free V.focus) = (ws (.free V.focus)).1 :=
      if_neg fun e => V.ne_newAt V.here V.focus (by injection e)
    rw [← Ty.ren_eq_move _ (fun r => r.name) 0 _ hsV] at hA'
    erw [hfoc] at hA'
    change ((g.cx n _ hw).nu _ hw).toView.WfTy (.dia (A.ren _ 1)) at hA'
    have hT' : ((g.cx n _ hw).nu _ hw).toView.WfTy (.at (.free ((g.cx n _ hw).newAt
        (g.cx n _ hw).focus)) ((A.ren _ 1).inst 0 ((g.cx n _ hw).newAt (g.cx n _ hw).focus))) :=
      .at ((g.cx n _ hw).arrow_nu _ hw) (Tree.WfTy.inst_arrow_dia
        (V := ((g.cx n _ hw).nu _ hw).toView) hA' ((g.cx n _ hw).arrow_nu _ hw))
    have hsat := (truth (hSer := hSer) H hl (WFF.serD (g.cx n _ hw)
      (WFF.injDia (σ := σ) _ ((g.cx n _ hw).arrow_nu _ hw) hT' hA'))).mpr
      (Holds.map (Holds.top hl) (.law (.injDiaD hD hs hT' hA') (Proof.Raw.hyp List.mem_cons_self)))
    obtain ⟨v, K, hinK, ha, hφ⟩ := serD_succ H hin hsat
    have N := nu_moves (g := g) hinK (g.cx n _ hw).here ha
    have ha'' : (Ctx.on (g.cx n _ hw) (g.C K) hinK).tree.Arrow
        (Ctx.on (g.cx n _ hw) (g.C K) hinK).focus (upd (fun p => p) q v.1 q) := by
      rw [upd_self]; exact ha
    have ev : (env H hSer).world (upd (fun p => p) q v.1 q) = v := by
      rw [upd_self, env_world]
    have hT'' : (Ctx.on (g.cx n _ hw) (g.C K) hinK).toView.WfTy
        (.at (.free (upd (fun p => p) q v.1 q))
          (((A.ren (RefPos.upd (fun r => (ws r).1) (V.newAt V.focus) q) 1).move
            (upd (fun p => p) q v.1) (fun r => r.name)).inst 0
            (upd (fun p => p) q v.1 q))) := by
      rw [← Ty.inst_move]; exact N.wfTy hT'
    rw [WFF.injDia_move N _ hT' hA' ha'' hT'' (N.wfTy hA')] at hφ
    have P := (Model.sat_injDia (Model.Closed.full (closed H)) (env_fits_lim H (lim_on hinK)) ha''
      hT'' (N.wfTy hA')).mp hφ
    refine ⟨v, ⟨K, ha⟩, ?_⟩
    refine Model.injD_transfer (G₁ := fun u => (env H hSer).semTy (Bnd.cons u (env H hSer).ρ₀) u
        ((A.ren (RefPos.upd (fun r => (ws r).1) (V.newAt V.focus) q) 1).move
          (upd (fun p => p) q v.1) (fun r => r.name)))
      (G₂ := fun u => SemTy.ofTy (RefMap.cons u (RefMap.upd ws (V.newAt V.focus) v)) u A)
      (env_world H _) ev ?_ P
    funext u
    rw [Env.semTy_ofTy, Env.wsem_cons, env_wsem]
    exact congrFun (fam_ren (ν := fun r => r.name) (hrefs v)
      (Ty.within_of_supp (k := 0) (A := .dia A) hsV) u) u

end Canon

end V14
