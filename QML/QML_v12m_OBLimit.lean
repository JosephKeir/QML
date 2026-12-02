import QML.QML_v12m_OBData

/-!
# QML v12m — OB's limit: the canonical data (docs §12.88 5, E1)

The limit of the chain `obnet M₀` (as B's `BLimit`, with G's item and witness maps, `GLimit`):

* **Worlds** are the nodes ever created (`OBW`).  A node's stages are the rounds from its birth on
  (`obw`, a `BArrow.BWorld`): stage `i` is round `birth + i`.  Henkin witnesses come from
  `obnet_henk_ex`, `obnet_henk_negAll`.
* **Accessibility** is the tree's edges, both ways (`OBR`), symmetric.  A forward edge and a back
  edge are both `OBFwdData` from source to target, so one lemma serves both (`obarrow_at`).
* An arrow's **maps** are those committed at some round (`obfmapL`, `obfwitL`, `obbmapL`,
  `obbwitL`); later rounds keep them (`Ext`).  A stage `i` of the source is sent to the first
  stage of the target by which it is committed (`oblstg`, from `obnet_fwd_total`,
  `obnet_back_total`).
* ⭐`obtr`: up-local transfer over the full `□` view (`OBTransferW.full`); ⭐`obex`: existence, from
  `obnet_child_box`; ⭐`obdata`: the canonical data.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

/-! ## Similarity of edge substitutions -/

theorem sim_eSW_congrOB {Γ : Ctx} [Γ.Flat] {Δ : Ctx} {g g' : VarSymb → LEnt σ}
    {fw fw' : VarSymb → ℕ} (hag : ∀ v T, v.lastProj = false → Γ.boxIn v = some T → g' v = g v)
    (haw : ∀ y X, Γ.boxIn.wit y = some X → fw' y = fw y) :
    Subst.Sim Γ.boxIn (eSW σ Δ g fw) (eSW σ Δ g' fw') :=
  Subst.sim_of (fun v T hl hv => by
      obtain ⟨u, s, rfl, -, -⟩ := boxIn_item hv
      change SubE.Sim T ((eS σ Δ g) (.step u s)) ((eS σ Δ g') (.step u s))
      rw [eS_item g hl, eS_item g' hl, hag _ T hl hv]
      exact .refl _)
    fun _ y X hy => by
      change WitE.Sim X (.ren _) (.ren _)
      rw [haw y X hy]
      exact .refl _

/-- A grown target, and other maps agreeing on the view: one step. -/
theorem sim_eSW_mono_congr {Γ : Ctx} [Γ.Flat] {Δ Δ' : Ctx} (h : Δ.Le Δ')
    {g g' : VarSymb → LEnt σ} {fw fw' : VarSymb → ℕ} (hg : EntOk Γ.boxIn Δ g)
    (hag : ∀ v T, v.lastProj = false → Γ.boxIn v = some T → g' v = g v)
    (haw : ∀ y X, Γ.boxIn.wit y = some X → fw' y = fw y) :
    Subst.Sim Γ.boxIn ((eSW σ Δ g fw).mono h) (eSW σ Δ' g' fw') :=
  Subst.sim_of (fun v T hl hv => by
      obtain ⟨u, s, rfl, -, -⟩ := boxIn_item hv
      change SubE.Sim T (SubE.mono h (eS σ Δ g (.step u s))) (eS σ Δ' g' (.step u s))
      rw [eS_item g hl, eS_item g' hl, entOf_mono h (hg _ T hl hv), hag _ T hl hv]
      exact .refl _)
    fun _ y X hy => by
      change WitE.Sim X (.ren _) (.ren _)
      rw [haw y X hy]
      exact .refl _

variable [Countable σ.FuncSyms] [Countable σ.RelSyms] [ModalSys.FourFalse] {l₀ : List Entry}
  (M₀ : Set (WFF σ (ctxOfE l₀) 0))

/-! ## Worlds -/

/-- The nodes ever created. -/
def OBBorn (k : Node) : Prop := ∃ n, (obnet M₀ n).Live k

open Classical in
/-- The round at which a node is created. -/
noncomputable def obbirth {k : Node} (hk : OBBorn M₀ k) : ℕ := Nat.find hk

variable {M₀}

section Lim

variable (hU : ModalSys.upOn = true) (h₀ : Theory.IsMCS M₀)

include hU h₀

open Classical in
theorem live_obbirth {k : Node} (hk : OBBorn M₀ k) {n : ℕ} (hn : obbirth M₀ hk ≤ n) :
    (obnet M₀ n).Live k :=
  obnet_live_mono hU h₀ hn (Nat.find_spec hk)

omit hU h₀ in
open Classical in
theorem obbirth_le {k : Node} (hk : OBBorn M₀ k) {n : ℕ} (hn : (obnet M₀ n).Live k) :
    obbirth M₀ hk ≤ n :=
  Nat.find_min' hk hn

theorem le_obbirth {k : Node} (hk : OBBorn M₀ k) {n : ℕ} (hn : ¬ (obnet M₀ n).Live k) :
    n < obbirth M₀ hk := by
  by_contra h
  exact hn (live_obbirth hU h₀ hk (not_lt.mp h))

/-- ⭐A node as a world: its stages are the rounds from its birth on. -/
noncomputable def obw (k : Node) (hk : OBBorn M₀ k) : BWorld σ where
  ctx i := ctxOfE ((obnet M₀ (obbirth M₀ hk + i)).st k).l
  le {i j} h := ctxOfE_le_of_suffix (obnet_lang_suffix hU h₀ (by omega)
    (live_obbirth hU h₀ hk (Nat.le_add_right _ i)))
  pres i := presented_ctxOfE _
  flat i := ctxOfE_flat _
  M i := ((obnet M₀ (obbirth M₀ hk + i)).st k).M
  mcs i := (good_obnet hU h₀ _).mcs k (live_obbirth hU h₀ hk (Nat.le_add_right _ i))
  sub {i j} h φ hφ := ((ext_obnet hU h₀
    (by omega : obbirth M₀ hk + i ≤ obbirth M₀ hk + j)).grows k
      (live_obbirth hU h₀ hk (Nat.le_add_right _ i))).sub φ hφ
  exW {i A ψ} hmem := by
    obtain ⟨m, hnm, hle, c, hc, hm⟩ :=
      obnet_henk_ex hU h₀ (live_obbirth hU h₀ hk (Nat.le_add_right _ i)) hmem
    obtain ⟨j, rfl⟩ : ∃ j, m = obbirth M₀ hk + j := ⟨m - obbirth M₀ hk, by omega⟩
    exact ⟨j, by omega, c, hc, hm⟩
  allW {i A ψ} hmem := by
    obtain ⟨m, hnm, hle, a, t, hm⟩ :=
      obnet_henk_negAll hU h₀ (live_obbirth hU h₀ hk (Nat.le_add_right _ i)) hmem
    obtain ⟨j, rfl⟩ : ∃ j, m = obbirth M₀ hk + j := ⟨m - obbirth M₀ hk, by omega⟩
    exact ⟨j, by omega, a, t, hm⟩

end Lim

variable (M₀) in
/-- The worlds of the limit. -/
abbrev OBW : Type := {k : Node // OBBorn M₀ k}

/-- An arrow: an edge of the tree, either way. -/
def OBR (s t : OBW M₀) : Prop := (∃ c, t.1 = c :: s.1) ∨ ∃ c, s.1 = c :: t.1

theorem OBR.symm {s t : OBW M₀} (h : OBR s t) : OBR t s := Or.symm h

/-- A world's entries at a stage. -/
noncomputable abbrev olat (s : OBW M₀) (i : ℕ) : List Entry :=
  ((obnet M₀ (obbirth M₀ s.2 + i)).st s.1).l

/-! ## Committed maps -/

section Maps

variable (M₀)

open Classical in
/-- A forward edge's committed item map. -/
noncomputable def obfmapL (k : Node) (v : VarSymb) : LEnt σ :=
  if h : ∃ m, (obnet M₀ m).Live k ∧ ∃ T, (ctxOfD ((obnet M₀ m).fcl k)).boxIn v = some T then
    (obnet M₀ (Nat.find h)).fmap k v
  else .inl v

open Classical in
/-- A forward edge's committed witness map. -/
noncomputable def obfwitL (k : Node) (y : VarSymb) : ℕ :=
  if h : ∃ m, (obnet M₀ m).Live k ∧ ∃ X, (ctxOfD ((obnet M₀ m).fcl k)).boxIn.wit y = some X then
    (obnet M₀ (Nat.find h)).fwit k y
  else 0

open Classical in
/-- A back edge's committed item map. -/
noncomputable def obbmapL (k : Node) (v : VarSymb) : LEnt σ :=
  if h : ∃ m, (obnet M₀ m).Live k ∧ ∃ T, (ctxOfD ((obnet M₀ m).bcl k)).boxIn v = some T then
    (obnet M₀ (Nat.find h)).bmap k v
  else .inl v

open Classical in
/-- A back edge's committed witness map. -/
noncomputable def obbwitL (k : Node) (y : VarSymb) : ℕ :=
  if h : ∃ m, (obnet M₀ m).Live k ∧ ∃ X, (ctxOfD ((obnet M₀ m).bcl k)).boxIn.wit y = some X then
    (obnet M₀ (Nat.find h)).bwit k y
  else 0

end Maps

section Lim

variable (hU : ModalSys.upOn = true) (h₀ : Theory.IsMCS M₀)

include hU h₀

open Classical in
theorem obfmapL_eq {k : Node} {m : ℕ} {v : VarSymb} {T : VarType} (hm : (obnet M₀ m).Live k)
    (hv : (ctxOfD ((obnet M₀ m).fcl k)).boxIn v = some T) :
    obfmapL M₀ k v = (obnet M₀ m).fmap k v := by
  have h : ∃ m, (obnet M₀ m).Live k ∧ ∃ T, (ctxOfD ((obnet M₀ m).fcl k)).boxIn v = some T :=
    ⟨m, hm, T, hv⟩
  rw [obfmapL, dif_pos h]
  obtain ⟨hs, T', hs'⟩ := Nat.find_spec h
  exact ((ext_obnet hU h₀ (Nat.find_min' h ⟨hm, T, hv⟩)).fmap k hs v T' hs').symm

open Classical in
theorem obfwitL_eq {k : Node} {m : ℕ} {y : VarSymb} {X : VarType} (hm : (obnet M₀ m).Live k)
    (hy : (ctxOfD ((obnet M₀ m).fcl k)).boxIn.wit y = some X) :
    obfwitL M₀ k y = (obnet M₀ m).fwit k y := by
  have h : ∃ m, (obnet M₀ m).Live k ∧ ∃ X, (ctxOfD ((obnet M₀ m).fcl k)).boxIn.wit y = some X :=
    ⟨m, hm, X, hy⟩
  rw [obfwitL, dif_pos h]
  obtain ⟨hs, X', hs'⟩ := Nat.find_spec h
  exact ((ext_obnet hU h₀ (Nat.find_min' h ⟨hm, X, hy⟩)).fwit k hs y X' hs').symm

open Classical in
theorem obbmapL_eq {k : Node} {m : ℕ} {v : VarSymb} {T : VarType} (hm : (obnet M₀ m).Live k)
    (hv : (ctxOfD ((obnet M₀ m).bcl k)).boxIn v = some T) :
    obbmapL M₀ k v = (obnet M₀ m).bmap k v := by
  have h : ∃ m, (obnet M₀ m).Live k ∧ ∃ T, (ctxOfD ((obnet M₀ m).bcl k)).boxIn v = some T :=
    ⟨m, hm, T, hv⟩
  rw [obbmapL, dif_pos h]
  obtain ⟨hs, T', hs'⟩ := Nat.find_spec h
  exact ((ext_obnet hU h₀ (Nat.find_min' h ⟨hm, T, hv⟩)).bmap k hs v T' hs').symm

open Classical in
theorem obbwitL_eq {k : Node} {m : ℕ} {y : VarSymb} {X : VarType} (hm : (obnet M₀ m).Live k)
    (hy : (ctxOfD ((obnet M₀ m).bcl k)).boxIn.wit y = some X) :
    obbwitL M₀ k y = (obnet M₀ m).bwit k y := by
  have h : ∃ m, (obnet M₀ m).Live k ∧ ∃ X, (ctxOfD ((obnet M₀ m).bcl k)).boxIn.wit y = some X :=
    ⟨m, hm, X, hy⟩
  rw [obbwitL, dif_pos h]
  obtain ⟨hs, X', hs'⟩ := Nat.find_spec h
  exact ((ext_obnet hU h₀ (Nat.find_min' h ⟨hm, X, hy⟩)).bwit k hs y X' hs').symm

end Lim

open Classical in
/-- An arrow's item map: forward into a child, back into a parent. -/
noncomputable def obf (s t : OBW M₀) : VarSymb → LEnt σ :=
  if ∃ c, t.1 = c :: s.1 then obfmapL M₀ t.1 else obbmapL M₀ s.1

open Classical in
/-- An arrow's witness map. -/
noncomputable def obfw (s t : OBW M₀) : VarSymb → ℕ :=
  if ∃ c, t.1 = c :: s.1 then obfwitL M₀ t.1 else obbwitL M₀ s.1

open Classical in
/-- The committed entries along an arrow at a round. -/
noncomputable def obccl (s t : OBW M₀) (n : ℕ) : List Entry :=
  if ∃ c, t.1 = c :: s.1 then (obnet M₀ n).fcl t.1 else (obnet M₀ n).bcl s.1

/-! ## Stages along an arrow -/

/-- A stage `j` of the target where stage `i` of the source is committed. -/
def ObStgP (s t : OBW M₀) (i j : ℕ) : Prop :=
  obbirth M₀ s.2 + i ≤ obbirth M₀ t.2 + j ∧
    (olat s i).length ≤ (obccl s t (obbirth M₀ t.2 + j)).length

theorem not_fwd_of_backOB {s t : OBW M₀} {c : ℕ} (hc : s.1 = c :: t.1) :
    ¬ ∃ c, t.1 = c :: s.1 := by
  rintro ⟨c', hc'⟩
  have h₁ := congrArg List.length hc
  have h₂ := congrArg List.length hc'
  simp only [List.length_cons] at h₁ h₂
  omega

section Lim

variable (hU : ModalSys.upOn = true) (h₀ : Theory.IsMCS M₀)

include hU h₀

theorem obfwd_total' {n c : ℕ} {p : Node} (hk : (obnet M₀ n).Live (c :: p)) {L : ℕ}
    (hL : L ≤ ((obnet M₀ n).st p).l.length) :
    ∃ m, n ≤ m ∧ L ≤ ((obnet M₀ m).fcl (c :: p)).length := by
  rcases L with _ | L
  · exact ⟨n, le_rfl, Nat.zero_le _⟩
  · obtain ⟨m, hnm, hm⟩ := obnet_fwd_total hU h₀ hk (r := L) (by omega)
    exact ⟨m, hnm, hm⟩

theorem obback_total' {n c : ℕ} {p : Node} (hk : (obnet M₀ n).Live (c :: p)) {L : ℕ}
    (hL : L ≤ ((obnet M₀ n).st (c :: p)).l.length) :
    ∃ m, n ≤ m ∧ L ≤ ((obnet M₀ m).bcl (c :: p)).length := by
  rcases L with _ | L
  · exact ⟨n, le_rfl, Nat.zero_le _⟩
  · obtain ⟨m, hnm, hm⟩ := obnet_back_total hU h₀ hk (r := L) (by omega)
    exact ⟨m, hnm, hm⟩

open Classical in
theorem obstg_exists {s t : OBW M₀} (h : OBR s t) (i : ℕ) : ∃ j, ObStgP s t i j := by
  set n := max (obbirth M₀ s.2 + i) (obbirth M₀ t.2)
  have hsn : (obnet M₀ n).Live s.1 := live_obbirth hU h₀ s.2 (by omega)
  have htn : (obnet M₀ n).Live t.1 := live_obbirth hU h₀ t.2 (le_max_right _ _)
  have hL : (olat s i).length ≤ ((obnet M₀ n).st s.1).l.length :=
    (obnet_lang_suffix hU h₀ (le_max_left _ _)
      (live_obbirth hU h₀ s.2 (Nat.le_add_right _ i))).length_le
  have key : ∃ m, n ≤ m ∧ (olat s i).length ≤ (obccl s t m).length := by
    rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
    · rw [hc] at htn
      obtain ⟨m, hnm, hm⟩ := obfwd_total' hU h₀ htn hL
      refine ⟨m, hnm, ?_⟩
      rw [obccl, if_pos ⟨c, hc⟩, hc]
      exact hm
    · rw [hc] at hsn hL
      obtain ⟨m, hnm, hm⟩ := obback_total' hU h₀ hsn hL
      refine ⟨m, hnm, ?_⟩
      rw [obccl, if_neg (not_fwd_of_backOB hc), hc]
      exact hm
  obtain ⟨m, hnm, hm⟩ := key
  refine ⟨m - obbirth M₀ t.2, ?_, ?_⟩ <;>
    rw [show obbirth M₀ t.2 + (m - obbirth M₀ t.2) = m by omega]
  · omega
  · exact hm

end Lim

open Classical in
/-- ⭐The stage of the target where stage `i` of the source is committed. -/
noncomputable def oblstg (s t : OBW M₀) (i : ℕ) : ℕ :=
  if h : ∃ j, ObStgP s t i j then Nat.find h else 0

/-- The round at which stage `i` of the source is read along the arrow. -/
noncomputable abbrev obrnd (s t : OBW M₀) (i : ℕ) : ℕ := obbirth M₀ t.2 + oblstg s t i

section Lim

variable (hU : ModalSys.upOn = true) (h₀ : Theory.IsMCS M₀)

include hU h₀

open Classical in
theorem oblstg_spec {s t : OBW M₀} (h : OBR s t) (i : ℕ) : ObStgP s t i (oblstg s t i) := by
  have he := obstg_exists hU h₀ h i
  rw [oblstg, dif_pos he]
  exact Nat.find_spec he

open Classical in
theorem oblstg_monotone {s t : OBW M₀} (h : OBR s t) {i i' : ℕ} (hii : i ≤ i') :
    oblstg s t i ≤ oblstg s t i' := by
  have hP := oblstg_spec hU h₀ h i'
  have hP' : ObStgP s t i (oblstg s t i') :=
    ⟨by have := hP.1; omega, le_trans (obnet_lang_suffix hU h₀ (by omega)
      (live_obbirth hU h₀ s.2 (Nat.le_add_right _ i))).length_le hP.2⟩
  rw [oblstg, dif_pos ⟨_, hP'⟩]
  exact Nat.find_min' _ hP'

/-! ## The arrow at a stage -/

/-- ⭐**An arrow at a stage**, either way: at the round where stage `i` is read, the source's
    entries `olat s i` are committed, the network's maps agree with the limit's on their view, and
    the edge is an OB edge from source to target. -/
theorem obarrow_at {s t : OBW M₀} (h : OBR s t) (i : ℕ) :
    ∃ (cl : List Entry) (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ),
      olat s i <:+ cl ∧
      (∀ v T, (ctxOfD (olat s i)).boxIn v = some T → f v = obf s t v) ∧
      (∀ y X, (ctxOfD (olat s i)).boxIn.wit y = some X → fw y = obfw s t y) ∧
      OBFwdData ((obnet M₀ (obrnd s t i)).st s.1) ((obnet M₀ (obrnd s t i)).st t.1) cl f fw := by
  obtain ⟨hle, hlen⟩ := oblstg_spec hU h₀ h i
  have hle' : obbirth M₀ s.2 + i ≤ obrnd s t i := hle
  have hls : olat s i <:+ ((obnet M₀ (obrnd s t i)).st s.1).l :=
    obnet_lang_suffix hU h₀ hle (live_obbirth hU h₀ s.2 (Nat.le_add_right _ i))
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · rw [obccl, if_pos ⟨c, hc⟩] at hlen
    have htm : (obnet M₀ (obrnd s t i)).Live t.1 := live_obbirth hU h₀ t.2 (Nat.le_add_right _ _)
    have hfwd : (obnet M₀ (obrnd s t i)).FwdOk t.1 s.1 := by
      have := (good_obnet hU h₀ (obrnd s t i)).fwd c s.1 (hc ▸ htm)
      rwa [← hc] at this
    obtain ⟨hsuf, _⟩ := id hfwd
    have hsuf' := List.suffix_of_suffix_length_le hls hsuf hlen
    refine ⟨_, _, _, hsuf', fun v T hv => ?_, fun y X hy => ?_, hfwd⟩
    · rw [obf, if_pos ⟨c, hc⟩]
      exact (obfmapL_eq hU h₀ htm ((ctxOfD_le_ofD hsuf').boxIn v T hv)).symm
    · rw [obfw, if_pos ⟨c, hc⟩]
      exact (obfwitL_eq hU h₀ htm ((ctxOfD_le_ofD hsuf').boxIn.wit y X hy)).symm
  · rw [obccl, if_neg (not_fwd_of_backOB hc)] at hlen
    have hsm : (obnet M₀ (obrnd s t i)).Live s.1 :=
      live_obbirth hU h₀ s.2 (le_trans (Nat.le_add_right _ i) hle')
    have hback : (obnet M₀ (obrnd s t i)).BackOk s.1 t.1 := by
      have := (good_obnet hU h₀ (obrnd s t i)).back c t.1 (hc ▸ hsm)
      rwa [← hc] at this
    obtain ⟨hsuf, _⟩ := id hback
    have hsuf' := List.suffix_of_suffix_length_le hls hsuf hlen
    refine ⟨_, _, _, hsuf', fun v T hv => ?_, fun y X hy => ?_, hback⟩
    · rw [obf, if_neg (not_fwd_of_backOB hc)]
      exact (obbmapL_eq hU h₀ hsm ((ctxOfD_le_ofD hsuf').boxIn v T hv)).symm
    · rw [obfw, if_neg (not_fwd_of_backOB hc)]
      exact (obbwitL_eq hU h₀ hsm ((ctxOfD_le_ofD hsuf').boxIn.wit y X hy)).symm

/-- ⭐An arrow's item map types a stage's full `□` view at the target's stage. -/
theorem obentOk {s t : OBW M₀} (h : OBR s t) (i : ℕ) :
    EntOk (ctxOfE (olat s i)).boxIn (ctxOfE (olat t (oblstg s t i))) (obf s t) := by
  obtain ⟨cl, f, fw, hL, hag, -, hsufN, hf, -, -⟩ := obarrow_at hU h₀ h i
  refine EntOk.ofD fun v T hl hv => ?_
  rw [← hag v T hv]
  exact hf v T hl ((ctxOfD_le_ofD hL).boxIn v T hv)

/-- ⭐An arrow's witness map sends a stage's `□`-view witnesses to witness roots of the target's
    stage. -/
theorem obwitOk {s t : OBW M₀} (h : OBR s t) (i : ℕ) :
    WitOkE (ctxOfE (olat s i)) (ctxOfE (olat t (oblstg s t i))) (obfw s t) := by
  obtain ⟨cl, f, fw, hL, -, haw, hsufN, -, hw, -⟩ := obarrow_at hU h₀ h i
  refine WitOkE.ofD fun y X hy => ?_
  rw [← haw y X hy]
  exact hw y X ((ctxOfD_le_ofD hL).boxIn.wit y X hy)

/-- ⭐**Up-local necessity transfer along an arrow**, over the full `□` view. -/
theorem obtr {s t : OBW M₀} (h : OBR s t) (i : ℕ) (ψ : WFF σ (ctxOfE (olat s i)).boxIn 0)
    (hψu : ψ.upReach = 0) (hψ : .box ψ ∈ ((obnet M₀ (obbirth M₀ s.2 + i)).st s.1).M) :
    WFF.subst (eIdxW (obf s t) (obfw s t)) (eSW σ _ (obf s t) (obfw s t))
      (ok_eSW (obentOk hU h₀ h i) (obwitOk hU h₀ h i))
      (coh_eSW (obentOk hU h₀ h i) (obwitOk hU h₀ h i))
      Ctx.NoSlots.slots Ctx.NoSlots.slots ψ ∈ ((obnet M₀ (obrnd s t i)).st t.1).M := by
  have hle := (oblstg_spec hU h₀ h i).1
  have hg := (ext_obnet hU h₀ hle).grows s.1 (live_obbirth hU h₀ s.2 (Nat.le_add_right _ i))
  have hψ' := hg.sub _ hψ
  obtain ⟨cl, f, fw, hL, hag, haw, hsufN, hf, hw, htr⟩ := obarrow_at hU h₀ h i
  have hfE : EntOk (ctxOfE (olat s i)).boxIn (ctxOfE ((obnet M₀ (obrnd s t i)).st t.1).l) f :=
    EntOk.ofD fun v T hl hv => hf v T hl ((ctxOfD_le_ofD hL).boxIn v T hv)
  have hwE : WitOkE (ctxOfE (olat s i)) (ctxOfE ((obnet M₀ (obrnd s t i)).st t.1).l) fw :=
    WitOkE.ofD fun y X hy => hw y X ((ctxOfD_le_ofD hL).boxIn.wit y X hy)
  have h₁ := OBTransferW.full (ModalSys.noT_of_upOn hU) htr hL _ hfE hwE ψ hψu hψ'
  rwa [WFF.subst_congr _ _ _ (ok_eSW (obentOk hU h₀ h i) (obwitOk hU h₀ h i)) _
    (coh_eSW (obentOk hU h₀ h i) (obwitOk hU h₀ h i)) _ _
    (sim_eSW_congrOB (fun v T _ hv => (hag v T (by rwa [ctxOfD_boxIn_apply])).symm)
      fun y X hy => (haw y X (by rwa [ctxOfD_boxIn_wit])).symm) ψ] at h₁

/-! ## Existence -/

/-- ⭐**A failing up-local necessity has an arrow where its translation fails**: the chain's
    child (`obnet_child_box`). -/
theorem obex (s : OBW M₀) (i : ℕ) (ψ : WFF σ (ctxOfE (olat s i)).boxIn 0) (hψu : ψ.upReach = 0)
    (hψ : .box ψ ∉ ((obnet M₀ (obbirth M₀ s.2 + i)).st s.1).M) :
    ∃ (t : OBW M₀) (h : OBR s t),
      (WFF.subst (eIdxW (obf s t) (obfw s t)) (eSW σ _ (obf s t) (obfw s t))
        (ok_eSW (obentOk hU h₀ h i) (obwitOk hU h₀ h i))
        (coh_eSW (obentOk hU h₀ h i) (obwitOk hU h₀ h i))
        Ctx.NoSlots.slots Ctx.NoSlots.slots ψ).neg ∈ ((obnet M₀ (obrnd s t i)).st t.1).M := by
  obtain ⟨m, -, hsuf, M', hnot, hlive, hst, hfcl, hfmap, hfwit, hmem⟩ :=
    obnet_child_box hU h₀ (live_obbirth hU h₀ s.2 (Nat.le_add_right _ i)) hψu hψ
  let t : OBW M₀ := ⟨(obnet M₀ m).nch s.1 :: s.1, m + 1, hlive⟩
  have hc : t.1 = (obnet M₀ m).nch s.1 :: s.1 := rfl
  have h : OBR s t := Or.inl ⟨_, hc⟩
  refine ⟨t, h, ?_⟩
  have hbt : m < obbirth M₀ t.2 := le_obbirth hU h₀ t.2 hnot
  have hg : GGrows ((obnet M₀ (m + 1)).st t.1) ((obnet M₀ (obrnd s t i)).st t.1) :=
    (ext_obnet hU h₀ (show m + 1 ≤ obbirth M₀ t.2 + oblstg s t i by omega)).grows t.1 hlive
  rw [hst] at hg
  have hm := hg.sub _ hmem
  set l := ((obnet M₀ m).st s.1).l
  have hfull := entOk_ofRen (σ := σ) (itemOk_obChildF l)
  have hgL : EntOk (ctxOfE (olat s i)).boxIn (ctxOfE (childEB l)) (ofRen obChildF) :=
    fun v T hl hv => hfull v T hl ((ctxOfE_le_of_suffix hsuf).boxIn v T hv)
  have e : WFF.mono (ctxOfE_le_of_suffix hg.suf)
      (obChildArrowW l (WFF.mono (ctxOfE_le_of_suffix hsuf).boxIn ψ)) =
      WFF.subst (eIdxW (obf s t) (obfw s t)) (eSW σ _ (obf s t) (obfw s t))
        (ok_eSW (obentOk hU h₀ h i) (obwitOk hU h₀ h i))
        (coh_eSW (obentOk hU h₀ h i) (obwitOk hU h₀ h i))
        Ctx.NoSlots.slots Ctx.NoSlots.slots ψ := by
    rw [WFF.mono_subst, WFF.subst_mono _ _ _ _ Ctx.NoSlots.slots]
    refine WFF.subst_congr _ _ _ _ _ _ _ _ (sim_eSW_mono_congr _ hgL (fun v T _ hv => ?_)
      fun y X hy => ?_) ψ
    · have hv' : (ctxOfD ((obnet M₀ (m + 1)).fcl t.1)).boxIn v = some T := by
        rw [hfcl]
        exact (ctxOfD_le_ofD hsuf).boxIn v T (by rwa [ctxOfD_boxIn_apply])
      rw [obf, if_pos ⟨_, hc⟩, obfmapL_eq hU h₀ hlive hv', hfmap]
    · have hy' : (ctxOfD ((obnet M₀ (m + 1)).fcl t.1)).boxIn.wit y = some X := by
        rw [hfcl]
        exact (ctxOfD_le_ofD hsuf).boxIn.wit y X (by rwa [ctxOfD_boxIn_wit])
      rw [obfw, if_pos ⟨_, hc⟩, obfwitL_eq hU h₀ hlive hy', hfwit]
  rw [← e]
  exact hm

end Lim

/-! ## The canonical data -/

/-- ⭐**The data of OB's canonical model**, from the limit of the chain. -/
noncomputable def obdata (hU : ModalSys.upOn = true) (h₀ : Theory.IsMCS M₀) : OBData σ where
  W := OBW M₀
  actual := ⟨[], 0, trivial⟩
  w s := obw hU h₀ s.1 s.2
  R := OBR
  symm := OBR.symm
  stg := oblstg
  stg_mono h _ _ hii := oblstg_monotone hU h₀ h hii
  f := obf
  fw := obfw
  entOk h i := obentOk hU h₀ h i
  witOk h i := obwitOk hU h₀ h i
  tr h i ψ hψu hψ := obtr hU h₀ h i ψ hψu hψ
  ex s i ψ hψu hψ := obex hU h₀ s i ψ hψu hψ

end OBArrow

end V12M
