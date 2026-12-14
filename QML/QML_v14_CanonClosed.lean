import QML.QML_v14_CanonGT

/-!
# QML v14 — the canonical model is closed

`docs/v14-plan.md` §7.2g.  Every combinator that respects arrows is **realised** on generalised
terms (`Canon.Realises`): from a generalised term for its argument, one for its value, at any view,
such that wherever the view is moved into a stage, the combinator's value on the first's object is
the second's.  The references that matter (`Rel`) are sent to positions of the view (`f`), and
those positions to the worlds the combinator reads them as.

Most combinators rearrange the generalised term; function symbols apply; `app u` grafts the
`ν`-term at `u`'s position (`Term.graft_move`).  The binders realise their bodies at the view
extended by the new branch, turned back into terms along their spines: the result's value at each
successor is the body's moved there.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Evaluation facts, any model -/

theorem Comb.eval_func_of (M : Model σ) {f : σ.FuncSyms} {gs : Fin (σ.funcArity f) → Comb σ}
    {ws : WRef → M.frame.W} {o : M.frame.Obj} {ds : Fin (σ.funcArity f) → M.frame.D o.1}
    (h : ∀ i, Comb.eval M (gs i) ws o = some ⟨o.1, .base, ds i⟩) :
    Comb.eval M (.func f gs) ws o = some ⟨o.1, .base, M.frame.funcInterp f o.1 ds⟩ := by
  have hh : ∀ i, ∃ d, (Comb.eval M (gs i) ws o).bind (Frame.Obj.as o.1 .base) = some d :=
    fun i => ⟨ds i, by rw [h i]; exact Frame.Obj.as_self _⟩
  simp only [Comb.eval, dif_pos hh]
  congr
  funext i
  have := (hh i).choose_spec
  generalize (hh i).choose = d at this ⊢
  rw [h i] at this
  exact Option.some.inj ((Frame.Obj.as_self (F := M.frame) (S := .base) (ds i)).symm.trans
    this) |>.symm

/-! ## Terms -/

theorem Model.stepObj_app_eq (M : Model σ) (ws : WRef → M.frame.W) {w : M.frame.W}
    {G : M.frame.W → SemTy M.frame.W} (o : M.frame.Nec w G) (w₀ : M.frame.W) (u : WRef)
    (v : M.frame.W) (hv : ws u = v) (h : M.frame.R w v) :
    M.stepObj ws ⟨w₀, .nu w G, o⟩ (.app u) = some ⟨w, G v, M.ev o v h⟩ := by
  subst hv
  simp [Model.stepObj, h]

theorem Term.app_move {V V' : View} {ρ : Pos → Pos} {ν : Root → Name} (h : V.Moves ρ V' ν)
    (f : σ.FuncSyms) (ts : Fin (σ.funcArity f) → Term σ V .base) :
    Term.move h (Term.app f ts) = Term.app f fun i => Term.move h (ts i) :=
  congrArg Term.func (Spine.ofFn_move h ts _)

/-- `ν`'s new branch sent along a move, then to a successor of the image. -/
theorem View.Moves.graftC {W W' : View} {ρ : Pos → Pos} {ν : Root → Name} (M : W.Moves ρ W' ν)
    {l : Pos} (ha' : W'.tree.Arrow W'.focus (ρ l)) :
    W.child.Moves (upd ρ W.c (ρ l)) W' ν :=
  ⟨by
    change W'.focus = upd ρ W.c (ρ l) W.focus
    rw [upd_ne (W.ne_newAt W.here W.focus)]
    exact M.focus,
    M.tree.graft W.good W.here (M.focus ▸ ha') (fun e => by cases e)⟩

/-- ⭐**Grafting commutes with moves.** -/
theorem Term.graft_move {W W' : View} {ρ : Pos → Pos} {ν : Root → Name} (M : W.Moves ρ W' ν)
    {B : Ty} (t : Term σ W (.nu B)) {l : Pos} (ha : W.tree.Arrow W.focus l)
    (ha' : W'.tree.Arrow W'.focus (ρ l)) :
    HEq ((Term.move M t).graft ha') (Term.move M (t.graft ha)) := by
  have C := M.graftC ha'
  have hB : B.Supp W.tree.Has W.tree.HasRoot 1 := (Term.wfTy t).supp W.good W.here
  refine (Term.graft_heq _ ha').trans ?_
  refine (Term.move_heq _ (Ty.inst_move_c (V := W) (V' := W') (ρ := ρ) (ν := ν) hB).symm
    (Term.nuBody_move M t)).trans ?_
  refine (Term.move_move M.child (W'.graftMoves ha') C rfl (fun p hp => ?_)
    (fun _ _ => rfl) t.nuBody).trans ?_
  · by_cases e : p = W.c
    · subst e
      simp only [upd_self]
    · rw [upd_ne e, upd_ne e]
      exact upd_ne fun e' => W'.not_has_bd _
        (e' ▸ M.tree.has ((Tree.has_add hp).resolve_left e))
  refine HEq.symm ((Term.move_heq M (Ty.inst_c_move hB l).symm (Term.graft_heq t ha)).trans ?_)
  refine Term.move_move (W.graftMoves ha) M C rfl (fun p hp => ?_) (fun r hr => ?_) t.nuBody
  · by_cases e : p = W.c
    · subst e
      simp only [upd_self]
    · rw [upd_ne e, upd_ne e]
  · have hr' := Tree.hasRoot_add hr
    have hne : r.pos ≠ W.c := fun e' => W.not_has_bd _ (e' ▸ hr'.has)
    simp only [upd_ne hne]

/-- A generalised term at an equal position. -/
def GT.castP {L : Tree} {bd : ℕ} {hg : L.Good bd} {p p' : Pos} {T : Ty} (e : p = p')
    (G : GTb σ L bd hg p T) : GTb σ L bd hg p' T := e ▸ G

/-- A generalised term of an equal type. -/
def GT.castT {L : Tree} {bd : ℕ} {hg : L.Good bd} {p : Pos} {T T' : Ty} (e : T = T')
    (G : GTb σ L bd hg p T) : GTb σ L bd hg p T' := e ▸ G

/-! ## Realising combinators -/

/-- ⭐**A tree carried into another by `f`**: positions to positions, free ones to free ones, going
    up a branch to a move.  Every move then goes to a move (`Tree.Arrow.map`). -/
structure TreeMap (L L' : Tree) (f : WRef → Pos) : Prop where
  has : ∀ p, L.Has p → L'.Has (f (.free p))
  free : ∀ p, L.Free p → L'.Free (f (.free p))
  up : ∀ p b, L.Has p → L.Has (b :: p) → L'.Arrow (f (.free p)) (f (.free (b :: p)))

theorem TreeMap.arrowW {L L' : Tree} {f : WRef → Pos} (h : TreeMap L L' f) :
    ∀ {a b : WRef}, L.ArrowW a b → L'.Arrow (f a) (f b)
  | .free _, .free _, ha => ha.map (ρ := fun p => f (.free p)) h.has h.free h.up
  | .free _, .bnd _, ha => ha.elim
  | .bnd _, _, ha => ha.elim

/-- ⭐**Under a binder**: the binder's world goes to a successor `c'` of `x`'s image. -/
theorem TreeMap.add {L L' L'' : Tree} {f : WRef → Pos} (h : TreeMap L L' f) {c : Pos} {x : WRef}
    (hn : Comb.NewAt L c x) (hs : L'.Sk L'') {c' : Pos} (hc : L''.Has c')
    (ha : L''.Arrow (f x) c') : TreeMap (L.add c true) L'' (RefPos.upd f c c') := by
  have old : ∀ p, p ≠ c → RefPos.upd f c c' (.free p) = f (.free p) := fun p e =>
    if_neg fun e' => e (by injection e')
  have new : RefPos.upd f c c' (.free c) = c' := if_pos rfl
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p b hp hb => ?_⟩
  · by_cases e : p = c
    · subst e; rw [new]; exact hc
    · rw [old p e]
      exact hs.has _ (h.has p ((Tree.has_add hp).resolve_left e))
  · obtain ⟨e, hp⟩ := Tree.free_of_add hp
    rw [old p e]
    exact hs.free _ (h.free p hp)
  · obtain ⟨⟨b₀, p₀, rfl, rfl⟩, hn⟩ := hn
    have hpc : p ≠ b₀ :: p₀ := fun e => by
      subst e
      exact (Tree.has_add hb).elim (fun e => List.cons_ne_self _ _ (List.cons.inj e).2)
        (hn b)
    by_cases e : b :: p = b₀ :: p₀
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      rw [old _ hpc, new]
      exact ha
    · rw [old _ hpc, old _ e]
      exact hs.arrow (h.up p b ((Tree.has_add hp).resolve_left hpc)
        ((Tree.has_add hb).resolve_left e))

namespace Canon

variable {g : Grow} {S : Set (Hyp σ)}

/-- ⭐**A combinator realised on generalised terms.** -/
def Realises (H : Henk g S) (hSer : Serial g) (P : Comb σ) (A B : Ty) : Prop :=
  ∀ (Arr : Tree) (x : WRef) (Rel : WRef → Prop) (V : View) (f : WRef → Pos),
    P.Ok Arr x → P.Within Rel → A.Within Rel 0 → Rel x →
    (∀ r, Rel r → V.tree.Has (f r)) → TreeMap Arr V.tree f →
    ∀ G : GT σ V (f x) (A.ren f 0), ∃ G' : GT σ V (f x) (B.ren f 0),
      ∀ (n : ℕ) (ρ : Pos → Pos) (ν : Root → Name) (N : Tree.Moves ρ V.tree (g.L n) ν)
        (ws : WRef → g.World), (∀ r, Rel r → ws r = wd g (ρ (f r))) →
        Comb.eval (model g S H hSer) P ws (gom (S := S) (hSer := hSer) N G) =
          some (gom (S := S) (hSer := hSer) N G')

variable {hSer : Serial g} (H : Henk g S)

theorem realises_id (A : Ty) : Realises H hSer .id A A :=
  fun _ _ _ _ _ _ _ _ _ _ _ G => ⟨G, fun _ _ _ _ _ _ => rfl⟩

theorem realises_comp {P Q : Comb σ} {A B C : Ty} (hQ : Q.Has A B)
    (iP : Realises H hSer P B C) (iQ : Realises H hSer Q A B) :
    Realises H hSer (.comp P Q) A C := by
  intro Arr x Rel V f hOk hW hA hx hf harr G
  obtain ⟨G₁, h₁⟩ := iQ Arr x Rel V f hOk.2 hW.2 hA hx hf harr G
  obtain ⟨G₂, h₂⟩ := iP Arr x Rel V f hOk.1 hW.1 (hQ.within hW.2 hA) hx hf harr G₁
  refine ⟨G₂, fun n ρ ν N ws hws => ?_⟩
  simp only [Comb.eval, h₁ n ρ ν N ws hws, Option.bind_some, h₂ n ρ ν N ws hws]

theorem realises_fst (A B : Ty) : Realises H hSer .fst (.prod A B) A := by
  intro _ _ _ _ _ _ _ _ _ _ _ G
  obtain ⟨a, b⟩ := G
  exact ⟨a, fun _ _ _ _ _ _ => rfl⟩

theorem realises_snd (A B : Ty) : Realises H hSer .snd (.prod A B) B := by
  intro _ _ _ _ _ _ _ _ _ _ _ G
  obtain ⟨a, b⟩ := G
  exact ⟨b, fun _ _ _ _ _ _ => rfl⟩

theorem realises_pair {P Q : Comb σ} {A B C : Ty} (iP : Realises H hSer P A B)
    (iQ : Realises H hSer Q A C) : Realises H hSer (.pair P Q) A (.prod B C) := by
  intro Arr x Rel V f hOk hW hA hx hf harr G
  obtain ⟨G₁, h₁⟩ := iP Arr x Rel V f hOk.1 hW.1 hA hx hf harr G
  obtain ⟨G₂, h₂⟩ := iQ Arr x Rel V f hOk.2 hW.2 hA hx hf harr G
  refine ⟨(G₁, G₂), fun n ρ ν N ws hws => ?_⟩
  simp only [Comb.eval, h₁ n ρ ν N ws hws, Option.bind_some, h₂ n ρ ν N ws hws]
  unfold Frame.Obj.pair gom
  rw [Frame.Obj.as_self]
  rfl

theorem realises_unit (A : Ty) : Realises H hSer .unit A .unit :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨PUnit.unit, fun _ _ _ _ _ _ => rfl⟩

/-! ## Helpers -/

theorem obj_eq {F : Frame.{u} σ} {w : F.W} {S S' : SemTy F.W} {x : F.Dom w S}
    {y : F.Dom w S'} (e : S = S') (h : HEq x y) : (⟨w, S, x⟩ : F.Obj) = ⟨w, S', y⟩ := by
  subst e
  cases h
  rfl

theorem val_heq {n : ℕ} {w : g.World} {h : (g.L n).Has w.1} {T T' : Ty}
    {t : Term σ (g.cx n w.1 h).toView T} {t' : Term σ (g.cx n w.1 h).toView T'} (e : T = T')
    (ht : HEq t t') :
    HEq (val (S := S) (hSer := hSer) T t) (val (S := S) (hSer := hSer) T' t') := by
  subst e
  cases ht
  rfl

theorem gom_cast {L : Tree} {bd : ℕ} {hg : L.Good bd} {ρ : Pos → Pos} {ν : Root → Name}
    {n : ℕ} (N : Tree.Moves ρ L (g.L n) ν) {p : Pos} {T T' : Ty} (e : T = T')
    (G : GTb σ L bd hg p T) : gom (S := S) (hSer := hSer) N (e ▸ G) = gom N G := by
  subst e
  rfl

theorem func_obj {n : ℕ} {p : Pos} (h : (g.L n).Has p) (f : σ.FuncSyms)
    (ts : Fin (σ.funcArity f) → Term σ (g.cx n p h).toView .base) (w : g.World)
    (hw : w = ⟨p, n, h⟩) (ds : Fin (σ.funcArity f) → (frame g S hSer).D w)
    (hd : ∀ i, (⟨w, .base, ds i⟩ : (frame g S hSer).Obj) = tob (ts i)) :
    (⟨w, .base, (frame g S hSer).funcInterp f w ds⟩ : (frame g S hSer).Obj) =
      tob (Term.app f ts) := by
  subst hw
  have e : ds = fun i => ob (ts i) := funext fun i => obj_dom (F := frame g S hSer) (hd i)
  subst e
  exact congrArg (fun d => (⟨⟨p, n, h⟩, .base, d⟩ : (frame g S hSer).Obj))
    (funcObj_ob (w := ⟨p, n, h⟩) f ts)

/-! ## Function symbols, `ν`-values -/

theorem realises_func (f : σ.FuncSyms) {gs : Fin (σ.funcArity f) → Comb σ} {A : Ty}
    (ih : ∀ i, Realises H hSer (gs i) A .base) : Realises H hSer (.func f gs) A .base := by
  intro Arr x Rel V f' hOk hW hA hx hf harr G
  choose Gs hGs using fun i => ih i Arr x Rel V f' (hOk i) (hW i) hA hx hf harr G
  have hp : V.tree.Has (f' x) := hf x hx
  refine ⟨⟨hp, Term.app f fun i => (Gs i).2⟩, fun n ρ ν N ws hws => ?_⟩
  rw [Comb.eval_func_of _ (ds := fun i => gm (S := S) (hSer := hSer) N (Gs i))
    (fun i => hGs i n ρ ν N ws hws)]
  have M : View.Moves ρ ⟨V.tree, V.bd, f' x, V.good, hp⟩
      (stageAt g n (ρ (f' x)) (N.has hp)) ν := ⟨rfl, N⟩
  refine congrArg some ((func_obj (N.has hp) f (fun i => Term.move M (Gs i).2) _
    (wd_stage (N.has hp)) _
    fun i => gom_piece N hp (Gs i).2 (Gs i) rfl).trans ?_)
  rw [← Term.app_move M]
  exact (gom_piece N hp _ _ rfl).symm

theorem realises_app (u : WRef) (B : Ty) : Realises H hSer (.app u) (.nu B) (B.instW 0 u) := by
  intro Arr x Rel V f hOk hW hA hx hf harr G
  obtain ⟨hp, t⟩ := G
  have ha : V.tree.Arrow (f x) (f u) := harr.arrowW hOk
  have e := Ty.ren_instW f 0 u (f u) (WRef.ren_zero f u) B
  refine ⟨e ▸ GT.ofTerm (V := ⟨V.tree, V.bd, f x, V.good, hp⟩) (t.graft ha),
    fun n ρ ν N ws hws => ?_⟩
  rw [gom_cast]
  erw [gom_ofTerm (V := ⟨V.tree, V.bd, f x, V.good, hp⟩) N (t.graft ha)]
  rw [gom_piece N hp t _ rfl]
  have hu : (g.L n).Has (ρ (f u)) := N.has ha.has.2
  have ha' : (g.L n).Arrow (ρ (f x)) (ρ (f u)) := N.arrow ha
  have M : View.Moves ρ ⟨V.tree, V.bd, f x, V.good, hp⟩
      (stageAt g n (ρ (f x)) (N.has hp)) ν := ⟨rfl, N⟩
  refine Eq.trans (Model.stepObj_app_eq (model g S H hSer) ws (w := ⟨ρ (f x), n, N.has hp⟩) _ _ u
    (⟨ρ (f u), n, hu⟩ : g.World) ((hws u hW).trans (wd_stage hu)) ⟨n, ha'⟩) ?_
  refine congrArg some (obj_eq (F := frame g S hSer) ?_ ?_)
  · change SemTy.ofTy (RefMap.cons _ (ws₀ g)) _ _ = csem g _ _
    rw [← csem_inst, Ty.inst_move]
  · refine (heq_of_eq (ev_val (S := S) (hSer := hSer) (w := ⟨ρ (f x), n, N.has hp⟩) rfl
      (Term.move M t) (⟨ρ (f u), n, hu⟩ : g.World) ⟨n, ha'⟩ ha')).trans ?_
    refine (cast_heq _ _).trans (val_heq (Ty.inst_move _ _ _ _ _).symm ?_)
    exact Term.graft_move M t ha ha'

/-! ## `@` -/

theorem realises_atOut (u : WRef) (A : Ty) : Realises H hSer (.atOut u) (.at u A) A := by
  intro Arr x Rel V f hOk hW hA hx hf harr G
  subst hOk
  cases u <;> exact ⟨G, fun _ _ _ _ _ _ => rfl⟩

theorem realises_atIn (u : WRef) (A : Ty) : Realises H hSer (.atIn u) A (.at u A) := by
  intro Arr x Rel V f hOk hW hA hx hf harr G
  subst hOk
  cases u <;> exact ⟨G, fun _ _ _ _ _ _ => rfl⟩

theorem realises_atRe (u p : WRef) (A : Ty) :
    Realises H hSer (.atRe u) (.at p A) (.at u (.at p A)) := by
  intro Arr x Rel V f hOk hW hA hx hf harr G
  cases u <;> cases p <;> exact ⟨G, fun n ρ ν N ws hws => by
    simp only [Comb.eval, gom]
    rw [hws _ hW]
    rfl⟩

theorem realises_atJoin (u p : WRef) (A : Ty) :
    Realises H hSer .atJoin (.at u (.at p A)) (.at p A) := by
  intro Arr x Rel V f hOk hW hA hx hf harr G
  cases u <;> cases p <;> exact ⟨G, fun _ _ _ _ _ _ => rfl⟩

theorem realises_atMap (u : WRef) {P : Comb σ} {A B : Ty} (ih : Realises H hSer P A B) :
    Realises H hSer (.atMap u P) (.at u A) (.at u B) := by
  intro Arr x Rel V f hOk hW hA hx hf harr G
  obtain ⟨G₁, h₁⟩ := ih Arr u Rel V f hOk hW.2 hA.2 hW.1 hf harr (by cases u <;> exact G)
  refine ⟨by cases u <;> exact G₁, fun n ρ ν N ws hws => ?_⟩
  cases u <;>
  · change Option.map _ (Option.bind (some (gom N _)) _) = _
    rw [Option.bind_some, h₁ n ρ ν N ws hws]
    rfl

theorem realises_atPair (u : WRef) (A B : Ty) :
    Realises H hSer (.atPair u) (.prod (.at u A) (.at u B)) (.at u (.prod A B)) := by
  intro Arr x Rel V f hOk hW hA hx hf harr G
  obtain ⟨a, b⟩ := G
  cases u <;> refine ⟨(a, b), fun n ρ ν N ws hws => ?_⟩ <;>
  · change Option.map _ (Frame.Obj.pair (gom N _) (gom N _)) = _
    unfold Frame.Obj.pair gom
    rw [Frame.Obj.as_self]
    rfl

theorem realises_atUnit (u : WRef) (A : Ty) : Realises H hSer (.atUnit u) A (.at u .unit) := by
  intro Arr x Rel V f hOk hW hA hx hf harr G
  cases u <;> exact ⟨PUnit.unit, fun n ρ ν N ws hws => by
    simp only [Comb.eval, gom]
    rw [hws _ hW]
    rfl⟩

/-! ## Binders: helpers -/

theorem Model.nuVal_eq (M : Model σ) {w : M.frame.W} {F : M.frame.W → SemTy M.frame.W}
    {I : M.frame.W → Option M.frame.Obj} (q : M.frame.Nec w F)
    (hq : ∀ v hv, I v = some ⟨w, F v, M.ev q v hv⟩) : M.nuVal w F I = some ⟨w, .nu w F, q⟩ := by
  have h : ∃ q : M.frame.Nec w F, ∀ v hv, I v = some ⟨w, F v, M.ev q v hv⟩ := ⟨q, hq⟩
  unfold Model.nuVal
  rw [dif_pos h]
  have e : h.choose = q := M.ev_inj fun v hv =>
    obj_dom (F := M.frame) (Option.some.inj ((h.choose_spec v hv).symm.trans (hq v hv)))
  rw [e]

theorem gom_castP {L : Tree} {bd : ℕ} {hg : L.Good bd} {ρ : Pos → Pos} {ν : Root → Name}
    {n : ℕ} (N : Tree.Moves ρ L (g.L n) ν) {p p' : Pos} {T : Ty} (e : p = p')
    (G : GTb σ L bd hg p T) : gom (S := S) (hSer := hSer) N (GT.castP e G) = gom N G := by
  subst e
  rfl

theorem gom_castT {L : Tree} {bd : ℕ} {hg : L.Good bd} {ρ : Pos → Pos} {ν : Root → Name}
    {n : ℕ} (N : Tree.Moves ρ L (g.L n) ν) {p : Pos} {T T' : Ty} (e : T = T')
    (G : GTb σ L bd hg p T) : gom (S := S) (hSer := hSer) N (GT.castT e G) = gom N G := by
  subst e
  rfl

/-- A generalised term's object, at its stage world. -/
theorem gom_stage {L : Tree} {bd : ℕ} {hg : L.Good bd} {ρ : Pos → Pos} {ν : Root → Name}
    {n : ℕ} (N : Tree.Moves ρ L (g.L n) ν) {p : Pos} {T : Ty} (G : GTb σ L bd hg p T)
    (hp : L.Has p) :
    gom (S := S) (hSer := hSer) N G = ⟨⟨ρ p, n, N.has hp⟩, csem g ⟨ρ p, n, N.has hp⟩ (T.move ρ ν),
      cast (dom_eq (N.has hp) _).symm (gm N G)⟩ := by
  have := obj_wd (S := S) (hSer := hSer) (N.has hp) (T.move ρ ν)
    (cast (dom_eq (N.has hp) _).symm (gm (S := S) (hSer := hSer) N G))
  rw [cast_cast, cast_eq] at this
  exact this

theorem nec_mk {w : g.World} {B : Ty} {F : g.World → SemTy g.World}
    (hB : (fun v => SemTy.ofTy (RefMap.cons v (ws₀ g)) w B) = F)
    (q : Obj (σ := σ) g S w.1 (.nu B)) :
    (⟨w, .nu w F, (⟨⟨B, hB⟩, q⟩ : (frame g S hSer).Nec w F)⟩ : (frame g S hSer).Obj) =
      ⟨w, csem g w (.nu B), (⟨⟨B, rfl⟩, q⟩ : (frame g S hSer).Nec w _)⟩ := by
  subst hB
  rfl

/-- A body renamed and moved means, as a family, the body under the references' worlds. -/
theorem fam_ren {Rel : WRef → Prop} {f : WRef → Pos} {ρ : Pos → Pos} {ν : Root → Name}
    {ws : WRef → g.World} (hws : ∀ r, Rel r → ws r = wd g (ρ (f r))) {B₀ : Ty}
    (hB : B₀.Within Rel 1) (w : g.World) :
    (fun v => SemTy.ofTy (RefMap.cons v (ws₀ g)) w ((B₀.ren f 1).move ρ ν)) =
      fun v => SemTy.ofTy (RefMap.cons v ws) w B₀ := by
  funext v
  rw [Ty.move_ren]
  refine SemTy.ofTy_ren _ 1 _ _ w B₀ hB (SemTy.ofTy_ren_lift (fun r hr => ?_) v)
  rw [WRef.ren_zero]
  exact (hws r (WRef.within_zero.mp hr)).symm

theorem model_ev {w : g.World} {F : g.World → SemTy g.World} (q : (frame g S hSer).Nec w F)
    (v : g.World) (hv : Acc g w.1 v.1) : (model g S H hSer).ev q v hv = ev q v hv := rfl

/-- A stage term's object, with its type's meaning rewritten. -/
theorem tob_eq {n : ℕ} {p : Pos} {h : (g.L n).Has p} {T : Ty} (t : Term σ (g.cx n p h).toView T)
    {F' : SemTy g.World} (e : csem g ⟨p, n, h⟩ T = F') :
    tob (S := S) (hSer := hSer) t = ⟨⟨p, n, h⟩, F',
      cast (congrArg ((frame g S hSer).Dom ⟨p, n, h⟩) e) (val (S := S) (hSer := hSer) T t)⟩ := by
  subst e
  rfl

/-- The body of a `ν`-term built from a body is the body. -/
theorem Term.nuBody_cast_nutm {V : View} {B' X : Ty} (e : B'.abst 0 V.c = X)
    (b : Term σ V.child B') : HEq ((congrArg Ty.nu e) ▸ Term.nutm b : Term σ V (.nu X)).nuBody b :=
  (Term.nuBody_heq e.symm (Term.cast_heq _ _)).trans (Term.cast_heq _ _)

/-- A body with its new branch abstracted, moved and opened at `l`: the branch sent to `l`. -/
theorem Ty.nu_inst_upd {X : Ty} {cp l : Pos} {ρ : Pos → Pos} {ν : Root → Name}
    (hX : X.Supp (· ≠ cp) (fun _ => False) 1) :
    (X.move ρ ν).inst 0 l = (X.inst 0 cp).move (upd ρ cp l) ν := by
  rw [Ty.inst_move, upd_self]
  congr 1
  exact Ty.move_congr (fun q hq => (upd_ne hq).symm) (fun r hr => hr.elim) hX

/-- A stage term moved to equal positions has the same object. -/
theorem tob_move_pos {V : View} {ρ : Pos → Pos} {ν : Root → Name} {m : ℕ} {p p' : Pos}
    (e : p = p') {h : (g.L m).Has p} {h' : (g.L m).Has p'} (M₁ : V.Moves ρ (stageAt g m p h) ν)
    (M₂ : V.Moves ρ (stageAt g m p' h') ν) {T : Ty} (t : Term σ V T) :
    tob (S := S) (hSer := hSer) (Term.move M₁ t) = tob (Term.move M₂ t) := by
  subst e
  rfl

/-! ## `ν`'s binder -/

theorem realises_nuLam {c : Pos} {P : Comb σ} {E B : Ty} (hE : E.Avoids c)
    (ih : Realises H hSer P E B) : Realises H hSer (.nuLam c B P) E (.nu (B.abst 0 c)) := by
  intro Arr x Rel V f hOk hW hA hx hf harr G
  obtain ⟨hnew, hsp, hOkP⟩ := hOk
  have hxc := hnew.ne
  obtain ⟨hBW, hPW⟩ := hW
  have hp : V.tree.Has (f x) := hf x hx
  have hle : V.tree.Le (V.at (f x) hp).child.tree := (V.at (f x) hp).tree_child
  have hfx : RefPos.upd f c (V.bd :: f x) x = f x := if_neg hxc
  have hfr : ∀ r, Rel r → f r ≠ V.bd :: f x := fun r hr e => V.not_has_bd (f x) (e ▸ hf r hr)
  have hf' : ∀ r, RefSet.add Rel c r →
      (V.at (f x) hp).child.tree.Has (RefPos.upd f c (V.bd :: f x) r) := by
    intro r hr
    by_cases e : r = .free c
    · subst e
      simp only [RefPos.upd, if_true]
      exact (V.at (f x) hp).child_has_c
    · rw [RefPos.upd, if_neg e]
      exact hle.sk.has _ (hf r (hr.resolve_right e))
  have harr' : TreeMap (Arr.add c true) (V.at (f x) hp).child.tree
      (RefPos.upd f c (V.bd :: f x)) :=
    harr.add hnew hle.sk (V.at (f x) hp).child_has_c (V.at (f x) hp).arrow_child
  obtain ⟨Gb, hGb⟩ := ih (Arr.add c true) x (RefSet.add Rel c) (V.at (f x) hp).child
    (RefPos.upd f c (V.bd :: f x)) hOkP hPW (hA.mono fun _ h => Or.inl h) (Or.inl hx) hf' harr'
    (GT.castP hfx.symm (GT.castT (Ty.ren_avoid f c _ 0 E hE).symm
      (GT.wk (hg' := (V.at (f x) hp).child.good) hle G)))
  have hs := Ty.Spine.ren (fun _ _ hab _ _ => harr'.arrowW hab) hsp hBW (Or.inl hx)
  have eT : (B.ren (RefPos.upd f c (V.bd :: f x)) 0).abst 0 (V.bd :: f x) =
      (B.abst 0 c).ren f 1 := Ty.ren_abst hfr 0 B hBW
  refine ⟨⟨hp, (congrArg Ty.nu eT) ▸ Term.nutm (V := V.at (f x) hp)
    (GT.toTerm (GT.castP hfx Gb) (Eq.mp (congrArg (fun q => Ty.SpineL _ q _) hfx) hs)
      (V.at (f x) hp).child.here)⟩, fun n ρ ν N ws hws => ?_⟩
  have hpn : (g.L n).Has (ρ (f x)) := N.has hp
  have hX : ((B.abst 0 c).ren f 1).Supp (· ≠ V.bd :: f x) (fun _ => False) 1 :=
    Ty.supp_ren hfr (Ty.within_abst hBW)
  have hXi : ((B.abst 0 c).ren f 1).inst 0 (V.bd :: f x) =
      B.ren (RefPos.upd f c (V.bd :: f x)) 0 := by
    rw [← eT, Ty.inst_abst]
  have eTyL : ∀ l, (((B.abst 0 c).ren f 1).move ρ ν).inst 0 l =
      (B.ren (RefPos.upd f c (V.bd :: f x)) 0).move (upd ρ (V.bd :: f x) l) ν := fun l => by
    rw [Ty.nu_inst_upd hX, hXi]
  have hF := fam_ren (g := g) (ν := ν) hws (Ty.within_abst hBW) ⟨ρ (f x), n, hpn⟩
  have M : View.Moves ρ (V.at (f x) hp) (stageAt g n (ρ (f x)) hpn) ν := ⟨rfl, N⟩
  rw [gom_stage N G hp, gom_piece N hp _ _ rfl]
  rw [Comb.eval]
  refine (Model.nuVal_eq (model g S H hSer) (w := ⟨ρ (f x), n, hpn⟩)
    (⟨⟨_, hF⟩, ob (Term.move M ((congrArg Ty.nu eT) ▸ Term.nutm (V := V.at (f x) hp)
      (GT.toTerm (GT.castP hfx Gb) (Eq.mp (congrArg (fun q => Ty.SpineL _ q _) hfx) hs)
        (V.at (f x) hp).child.here)))⟩ : (frame g S hSer).Nec _ _) ?_).trans
    (congrArg some ((nec_mk hF _).trans rfl))
  intro v hv
  obtain ⟨m, hnm, ham⟩ := Acc.at_stage (g := g) hv n
  have hpm : (g.L m).Has (ρ (f x)) := Grow.has_up hnm hpn
  have N'' : Tree.Moves (upd ρ (V.bd :: f x) v.1) (V.at (f x) hp).child.tree (g.L m) ν :=
    (stage_moves hnm N).graft V.good hp ham (fun e => by cases e)
  have hws' : ∀ r, RefSet.add Rel c r → RefMap.upd ws c v r =
      wd g (upd ρ (V.bd :: f x) v.1 (RefPos.upd f c (V.bd :: f x) r)) := by
    intro r hr
    by_cases e : r = .free c
    · subst e
      simp only [RefMap.upd, RefPos.upd, if_true, upd_self, wd_world]
    · simp only [RefMap.upd, RefPos.upd, if_neg e]
      rw [upd_ne (hfr r (hr.resolve_right e)), hws r (hr.resolve_right e)]
  have h1 := hGb m _ ν N'' (RefMap.upd ws c v) hws'
  rw [gom_castP, gom_castT, gom_wk hle N N''
    (fun q hq => upd_ne fun e => V.not_has_bd (f x) (e ▸ hq)) (fun _ _ => rfl) G hp
    (Ty.supp_ren hf hA)] at h1
  rw [← gom_stage N G hp, h1]
  refine congrArg some ?_
  rw [← gom_castP N'' hfx Gb, gom_toTerm N'' _
    (Eq.mp (congrArg (fun q => Ty.SpineL _ q _) hfx) hs) (V.at (f x) hp).child.here]
  rw [← ob_wk hnm (h' := hpm) (Term.move M _)]
  rw [model_ev]
  erw [ev_val (S := S) (hSer := hSer) hF _ v hv ham]
  have M₃ : View.Moves (upd ρ (V.bd :: f x) v.1) (V.at (f x) hp).child
      (stageAt g m (ρ (f x)) hpm) ν := ⟨(upd_ne (V.ne_newAt hp (f x))).symm, N''⟩
  have N₁ : (stageAt g n (ρ (f x)) hpn).child.Moves
      (upd (fun q => q) (stageAt g n (ρ (f x)) hpn).c v.1) (stageAt g m (ρ (f x)) hpm)
      (fun r => r.name) :=
    ⟨(upd_ne (ρ := fun q => q) (b := v.1)
      ((stageAt g n _ hpn).ne_newAt (stageAt g n _ hpn).here _)).symm,
      (Grow.cx_inc hnm hpn hpm).moves.view.tree.graft (stageAt g n _ hpn).good
        (stageAt g n _ hpn).here ham (fun e => by cases e)⟩
  refine (tob_move_pos (upd_ne (V.ne_newAt hp (f x))) _ M₃ _).trans
    ((tob_heq rfl (eTyL v.1).symm ?_).trans
      (tob_eq _ ((csem_inst _ v _).trans (congrFun hF v))))
  set body := GT.toTerm (GT.castP hfx Gb) (Eq.mp (congrArg (fun q => Ty.SpineL _ q _) hfx) hs)
    (V.at (f x) hp).child.here with hbody
  set tN := (congrArg Ty.nu eT) ▸ Term.nutm (V := V.at (f x) hp) body with htN
  refine (Term.move_move M.child N₁ M₃ rfl (fun q hq => ?_) (fun _ _ => rfl) body).symm.trans
    ((Term.move_heq N₁ (eTyL _).symm ((Term.nuBody_move M tN).trans
      (Term.move_heq M.child hXi (Term.nuBody_cast_nutm eT body))).symm).trans
      (Term.graft_of_move (Grow.cx_inc hnm hpn hpm) (Term.move M tN) ham N₁ (fun _ _ => rfl)
        (fun _ _ => rfl)))
  change upd (fun q => q) _ v.1 (upd ρ (V.bd :: f x) _ q) = upd ρ (V.bd :: f x) v.1 q
  by_cases e : q = V.bd :: f x
  · subst e
    simp only [upd_self]
  · have hq' : V.tree.Has q := (Tree.has_add hq).resolve_left e
    rw [upd_ne e, upd_ne e, upd_ne ((stageAt g n _ hpn).ne_newAt (N.has hq') _)]

/-! ## `◇`'s binder: helpers -/

/-- A type well formed in a tree is so in any with the same positions. -/
theorem _root_.V14.Tree.WfTy.of_sk {L : Tree} {p : Pos} {A : Ty} (hA : L.WfTy p A) :
    ∀ {L' : Tree}, L.Sk L' → L'.WfTy p A := by
  induction hA with
  | base => intros; exact .base
  | unit => intros; exact .unit
  | prod _ _ ih₁ ih₂ => intro _ h; exact .prod (ih₁ h) (ih₂ h)
  | nu _ ih =>
    intro _ h
    exact .nu fun b hb f => ih b (fun q hq => hb q (h.has q hq)) f
      (h.add (fun h' => hb _ h' List.mem_cons_self) f)
  | «at» ha _ ih => intro _ h; exact .at (h.arrow ha) (ih h)
  | dia _ ih =>
    intro _ h
    exact .dia fun b hb f => ih b (fun q hq => hb q (h.has q hq)) f
      (h.add (fun h' => hb _ h' List.mem_cons_self) f)

theorem Model.diaVal_eq (M : Model σ) {w : M.frame.W} {F : M.frame.W → SemTy M.frame.W}
    {E : M.frame.W → Prop} {I : M.frame.W → Option M.frame.Obj} (q : M.frame.Pos w F)
    (hE : ∀ v, M.ext q v ↔ M.frame.R w v ∧ E v)
    (hI : ∀ v hv, I v = some ⟨v, F v, M.cont q v hv⟩) :
    M.diaVal w F E I = some ⟨w, .dia w F, q⟩ := by
  have h : ∃ q : M.frame.Pos w F, (∀ v, M.ext q v ↔ M.frame.R w v ∧ E v) ∧
      ∀ v (hv : M.ext q v), I v = some ⟨v, F v, M.cont q v hv⟩ := ⟨q, hE, hI⟩
  unfold Model.diaVal
  rw [dif_pos h]
  have e : h.choose = q := M.pos_inj (fun v => (h.choose_spec.1 v).trans (hE v).symm)
    fun v hp hq => obj_dom (F := M.frame)
      (Option.some.inj ((h.choose_spec.2 v hp).symm.trans (hI v hq)))
  rw [e]

theorem pos_mk {w : g.World} {A : Ty} {F : g.World → SemTy g.World}
    (hA : (fun v => SemTy.ofTy (RefMap.cons v (ws₀ g)) v A) = F)
    (q : Obj (σ := σ) g S w.1 (.dia A)) :
    (⟨w, .dia w F, (⟨⟨A, hA⟩, q⟩ : (frame g S hSer).Pos w F)⟩ : (frame g S hSer).Obj) =
      ⟨w, csem g w (.dia A), (⟨⟨A, rfl⟩, q⟩ : (frame g S hSer).Pos w _)⟩ := by
  subst hA
  rfl

/-- Presence depends only on the held object. -/
theorem pres_held {n m : ℕ} (hm : n ≤ m) {w v : Pos} {h : (g.L n).Has w} (hv : (g.L m).Has v)
    (ha : (g.L m).Arrow w v) {A A' : Ty} (t : Term σ (g.cx n w h).toView (.dia A))
    (t' : Term σ (g.cx n w h).toView (.dia A')) (e : t.diaHeld = t'.diaHeld) :
    Pres g S hm hv ha t ↔ Pres g S hm hv ha t' := by
  have e' : t.diaY v = t'.diaY v := by rw [Term.diaY, Term.diaY, e]
  unfold Pres
  rw [WFF.opn_congr (Γ := g.cx m v hv) e' _ (t'.diaY_wit (g.mono hm) ha)
    (WFF.top_heq (Ctx.openW_congr e' _ _))]

theorem posExt_held {n : ℕ} {w : Pos} {h : (g.L n).Has w} {A A' : Ty}
    (t : Term σ (g.cx n w h).toView (.dia A)) (t' : Term σ (g.cx n w h).toView (.dia A'))
    (e : t.diaHeld = t'.diaHeld) (v : Pos) : posExt g S (ob t) v ↔ posExt g S (ob t') v := by
  suffices k : ∀ {A A' : Ty} (t : Term σ (g.cx n w h).toView (.dia A))
      (t' : Term σ (g.cx n w h).toView (.dia A')), t.diaHeld = t'.diaHeld →
      posExt g S (ob t) v → posExt g S (ob t') v from ⟨k t t' e, k t' t e.symm⟩
  intro A A' t t' e hp
  obtain ⟨m, hm, ha⟩ := (posExt_acc hp).at_stage n
  have hv := ha.has.2
  exact (posExt_ob t' hm hv ha).mpr
    ((pres_held hm hv ha t t' e).mp ((posExt_ob t hm hv ha).mp hp))

theorem stepObj_dia_some {n : ℕ} {p : Pos} {h : (g.L n).Has p} {A : Ty}
    (s : Term σ (g.cx n p h).toView (.dia A)) (ws : WRef → g.World) (u : WRef)
    (hp : posExt g S (ob s) (ws u).1) :
    (model g S H hSer).stepObj ws (tob (S := S) (hSer := hSer) s) (.dia u) =
      some ⟨ws u, SemTy.ofTy (RefMap.cons (ws u) (ws₀ g)) (ws u) A,
        cont H (hSer := hSer) (⟨⟨A, rfl⟩, ob s⟩ : (frame g S hSer).Pos ⟨p, n, h⟩ _) (ws u) hp⟩ :=
  dif_pos hp

theorem stepObj_dia_isSome {n : ℕ} {p : Pos} {h : (g.L n).Has p} {A : Ty}
    (s : Term σ (g.cx n p h).toView (.dia A)) (ws : WRef → g.World) (u : WRef) :
    ((model g S H hSer).stepObj ws (tob (S := S) (hSer := hSer) s) (.dia u)).isSome ↔
      posExt g S (ob s) (ws u).1 := by
  by_cases hp : posExt g S (ob s) (ws u).1
  · rw [stepObj_dia_some H s ws u hp]
    simp only [Option.isSome_some, hp]
  · have e : (model g S H hSer).stepObj ws (tob (S := S) (hSer := hSer) s) (.dia u) = none :=
      dif_neg hp
    rw [e]
    simp [hp]

/-- ⭐**A moved possible object's content is its body moved there.** -/
theorem Term.diaAt_move_of {V V₁ W : View} {ρ : Pos → Pos} {ν : Root → Name} {A : Ty}
    (s : Term σ V (.dia A)) (M : V.Moves ρ V₁ ν) {l : Pos}
    (hle : V₁.tree.Le W.tree) (ha : W.tree.Arrow V₁.focus l) (hW : W.focus = l)
    (ho : W.tree.Opened ((Term.move M s).diaY l)) {ρ' : Pos → Pos}
    (Mo : (V.diaBody s.diaHeld s.diaHeld_ty).Moves ρ' W ν)
    (e : ∀ p, (V.diaBody s.diaHeld s.diaHeld_ty).tree.Has p →
      upd (fun q => q) V₁.c l (upd ρ V.c V₁.c p) = ρ' p) :
    HEq ((Term.move M s).diaAt hle ha hW ho) (Term.move Mo s.diaBodyTm) := by
  have hmv : (V.diaBody s.diaHeld s.diaHeld_ty).Moves (upd ρ V.c V₁.c)
      (V₁.diaBody (Term.move M s).diaHeld (Term.move M s).diaHeld_ty) ν :=
    (M.child.at' V.c V.child_has_c (upd_self _ _ _) V₁.child_has_c).openW' _ _ (by
        rw [Term.diaHeld_move]
        exact s.diaHeld_ty.elim fun _ hX => M.contC_move hX) _
  refine ((Term.move M s).diaAt_heq hle ha hW ho).trans ?_
  refine (Term.move_heq _ (Ty.inst_move_c (show A.Supp _ _ 1 from Term.suppTy s)).symm
    (Term.diaBodyTm_move M s hmv)).trans ?_
  exact Term.move_move hmv _ Mo rfl e (fun _ _ => rfl) _

theorem Term.move_heq_view {ρ : Pos → Pos} {ν : Root → Name} {V₁ V₂ W : View} (e : V₁ = V₂)
    {T₁ T₂ : Ty} (eT : T₁ = T₂) {t₁ : Term σ V₁ T₁} {t₂ : Term σ V₂ T₂} (h : HEq t₁ t₂)
    (M₁ : V₁.Moves ρ W ν) (M₂ : V₂.Moves ρ W ν) : HEq (Term.move M₁ t₁) (Term.move M₂ t₂) := by
  subst e eT
  cases h
  rfl

theorem Term.diaBodyTm_cast_diatm {V : View} {B' X : Ty} (e : B'.abst 0 V.c = X) (y : Addr)
    (hy : ∃ X, V.Ty y (.dia X)) (hA : V.child.tree.WfTy V.c B') (b : Term σ (V.diaBody y hy) B') :
    HEq ((congrArg Ty.dia e) ▸ Term.diatm y hy hA b : Term σ V (.dia X)).diaBodyTm b :=
  (Term.diaBodyTm_heq e.symm (Term.cast_heq _ _)).trans (Term.cast_heq _ _)

theorem Term.diaHeld_cast_diatm {V : View} {B' X : Ty} (e : B'.abst 0 V.c = X) (y : Addr)
    (hy : ∃ X, V.Ty y (.dia X)) (hA : V.child.tree.WfTy V.c B') (b : Term σ (V.diaBody y hy) B') :
    ((congrArg Ty.dia e) ▸ Term.diatm y hy hA b : Term σ V (.dia X)).diaHeld = y :=
  Term.diaHeld_heq e.symm (Term.cast_heq _ _)

theorem stepObj_dia_some' {n : ℕ} {p : Pos} {h : (g.L n).Has p} {A : Ty}
    (s : Term σ (g.cx n p h).toView (.dia A)) (ws : WRef → g.World) (u : WRef) {v : g.World}
    (hu : ws u = v) (hp : posExt g S (ob s) v.1) :
    (model g S H hSer).stepObj ws (tob (S := S) (hSer := hSer) s) (.dia u) =
      some ⟨v, SemTy.ofTy (RefMap.cons v (ws₀ g)) v A,
        cont H (hSer := hSer) (⟨⟨A, rfl⟩, ob s⟩ : (frame g S hSer).Pos ⟨p, n, h⟩ _) v hp⟩ := by
  subst hu
  exact stepObj_dia_some H s ws u hp

theorem model_cont {w : g.World} {F : g.World → SemTy g.World} (q : (frame g S hSer).Pos w F)
    (v : g.World) (hv : posExt g S q.2 v.1) : (model g S H hSer).cont q v hv = cont H q v hv := rfl

/-- A pair of generalised terms' objects is the pair's. -/
theorem gom_pair {L : Tree} {bd : ℕ} {hg : L.Good bd} {ρ : Pos → Pos} {ν : Root → Name}
    {n : ℕ} (N : Tree.Moves ρ L (g.L n) ν) {p : Pos} {A B : Ty} (G : GTb σ L bd hg p (.prod A B)) :
    Frame.Obj.pair (gom (S := S) (hSer := hSer) N G.1) (gom N G.2) = some (gom N G) := by
  unfold Frame.Obj.pair gom
  rw [Frame.Obj.as_self]
  rfl

/-- A generalised term of `@` type: the one inside, read where it is. -/
theorem gom_at {L : Tree} {bd : ℕ} {hg : L.Good bd} {ρ : Pos → Pos} {ν : Root → Name}
    {n : ℕ} (N : Tree.Moves ρ L (g.L n) ν) {p q : Pos} {A : Ty} (G : GTb σ L bd hg q A) :
    gom (S := S) (hSer := hSer) (p := p) (T := .at (.free q) A) N G =
      (gom (S := S) (hSer := hSer) N G).wrapAt (wd g (ρ p)) := rfl

theorem View.contC_move_upd {V : View} {x : Addr} {X : Ty} (hx : V.Ty x (.dia X))
    (ρ : Pos → Pos) (ν : Root → Name) (l : Pos) :
    (V.contC x).move (upd ρ V.c l) ν = .step (x.move ρ ν) (.dia (.free l)) := by
  have hc : ¬ V.tree.Has V.c := V.not_has_bd _
  have hold : ∀ q, V.tree.Has q → upd ρ V.c l q = ρ q := fun q hq =>
    upd_ne fun e => hc (e ▸ hq)
  simp only [Addr.move, Step.move, WRef.move, upd_self]
  rw [Addr.move_congr (ρ' := ρ) (ν' := ν) (fun q hq => hold q hq)
    (fun r hr => ⟨hold _ hr.has, rfl⟩) (V.good.ref hx.2).1]

theorem View.diaBody_congr {V : View} {x x' : Addr} (e : x = x') (hx : ∃ X, V.Ty x (.dia X))
    (hx' : ∃ X, V.Ty x' (.dia X)) : V.diaBody x hx = V.diaBody x' hx' := by
  subst e
  rfl

/-! ## `◇`'s binder -/

theorem realises_diaLam {x : WRef} {c : Pos} {P : Comb σ} {E A B : Ty} (hE : E.Avoids c)
    (hAc : A.Avoids c) (ih : Realises H hSer P (.prod (.at x E) (A.instW 0 (.free c))) B) :
    Realises H hSer (.diaLam x c B P) (.prod E (.dia A)) (.dia (B.abst 0 c)) := by
  intro Arr x' Rel V f hOk hW hA hx hf harr G
  obtain ⟨hxx, hnew, hsp, hOkP⟩ := hOk
  subst hxx
  have hxc := hnew.ne
  obtain ⟨-, hBW, hPW⟩ := hW
  obtain ⟨hEW, hAW⟩ := hA
  obtain ⟨Ge, hp, t⟩ := G
  have hleC : (V.at (f x) hp).child.tree.Le
      ((V.at (f x) hp).diaBody t.diaHeld t.diaHeld_ty).tree := by
    exact Tree.le_openW (V.at (f x) hp).child.tree ((V.at (f x) hp).contC t.diaHeld)
  have hleW : V.tree.Le ((V.at (f x) hp).diaBody t.diaHeld t.diaHeld_ty).tree :=
    (V.at (f x) hp).tree_child.trans hleC
  have hfx : RefPos.upd f c (V.bd :: f x) x = f x := if_neg hxc
  have hfc : RefPos.upd f c (V.bd :: f x) (.free c) = V.bd :: f x := if_pos rfl
  have hfr : ∀ r, Rel r → f r ≠ V.bd :: f x := fun r hr e => V.not_has_bd (f x) (e ▸ hf r hr)
  have hf' : ∀ r, RefSet.add Rel c r → ((V.at (f x) hp).diaBody t.diaHeld t.diaHeld_ty).tree.Has
      (RefPos.upd f c (V.bd :: f x) r) := by
    intro r hr
    by_cases e : r = .free c
    · subst e
      rw [hfc]
      exact hleC.sk.has _ (V.at (f x) hp).child_has_c
    · rw [RefPos.upd, if_neg e]
      exact hleW.sk.has _ (hf r (hr.resolve_right e))
  have harr' : TreeMap (Arr.add c true) ((V.at (f x) hp).diaBody t.diaHeld t.diaHeld_ty).tree
      (RefPos.upd f c (V.bd :: f x)) :=
    harr.add hnew hleW.sk (hleC.sk.has _ (V.at (f x) hp).child_has_c)
      (hleC.sk.arrow (V.at (f x) hp).arrow_child)
  have hu : (WRef.free c).ren (RefPos.upd f c (V.bd :: f x)) 0 = .free (V.bd :: f x) := by
    rw [WRef.ren_zero, hfc]
  have eA : (A.ren f 1).inst 0 (V.bd :: f x) =
      (A.instW 0 (.free c)).ren (RefPos.upd f c (V.bd :: f x)) 0 := by
    rw [Ty.ren_instW _ 0 _ (V.bd :: f x) hu A, Ty.ren_avoid f c _ 1 A hAc]
  have hWsk : ((V.at (f x) hp).diaBody t.diaHeld t.diaHeld_ty).tree.Sk
      (V.at (f x) hp).child.tree :=
    Tree.openW_sk (V.at (f x) hp).child.tree ((V.at (f x) hp).contC t.diaHeld)
  set W := (V.at (f x) hp).diaBody t.diaHeld t.diaHeld_ty with hW
  set f' := RefPos.upd f c (V.bd :: f x) with hf'def
  set Gin : GT σ W (f' (.free c)) ((Ty.prod (.at x E) (A.instW 0 (.free c))).ren f' 0) :=
    (GT.castT (congrArg (fun u => Ty.at u (E.ren f' 0)) (WRef.ren_zero f' x).symm)
      ((GT.castP hfx.symm (GT.castT (Ty.ren_avoid f c _ 0 E hE).symm
        (GT.wk (hg' := W.good) hleW Ge)) : GTb σ W.tree W.bd W.good (f' x) (E.ren f' 0)) :
        GTb σ _ _ _ (f' (.free c)) (.at (.free (f' x)) _)),
      GT.castP hfc.symm (GT.castT eA (GT.ofTerm t.diaBodyTm))) with hGin
  have hinW : (Ty.prod (.at x E) (A.instW 0 (.free c))).Within (RefSet.add Rel c) 0 :=
    ⟨⟨WRef.within_zero.mpr (Or.inl hx), hEW.mono fun _ h => Or.inl h⟩,
      Ty.within_instW (WRef.within_zero.mpr (Or.inr rfl)) (hAW.mono fun _ h => Or.inl h)⟩
  obtain ⟨Gb, hGb⟩ := ih (Arr.add c true) (.free c) (RefSet.add Rel c) W f' hOkP hPW
    hinW (Or.inr rfl) hf' harr' Gin
  have hs := Ty.Spine.ren (fun _ _ hab _ _ => harr'.arrowW hab) hsp hBW (Or.inr rfl)
  have hs₁ := Eq.mp (congrArg (fun q => Ty.SpineL _ q _) hfc) hs
  set body := GT.toTerm (GT.castP hfc Gb) hs₁ W.here with hbody
  have hWf : (V.at (f x) hp).child.tree.WfTy (V.at (f x) hp).c (B.ren f' 0) :=
    (Term.wfTy body).of_sk hWsk
  have eT : (B.ren f' 0).abst 0 (V.bd :: f x) = (B.abst 0 c).ren f 1 := Ty.ren_abst hfr 0 B hBW
  set tout : Term σ (V.at (f x) hp) (.dia ((B.abst 0 c).ren f 1)) :=
    (congrArg Ty.dia eT) ▸ Term.diatm (V := V.at (f x) hp) t.diaHeld t.diaHeld_ty hWf body
    with htout
  have hheld0 : tout.diaHeld = t.diaHeld := Term.diaHeld_cast_diatm eT _ _ hWf body
  have hbodyTm : HEq tout.diaBodyTm body := Term.diaBodyTm_cast_diatm eT _ _ hWf body
  refine ⟨⟨hp, tout⟩, fun n ρ ν N ws hws => ?_⟩
  have hpn : (g.L n).Has (ρ (f x)) := N.has hp
  have M : View.Moves ρ (V.at (f x) hp) (stageAt g n (ρ (f x)) hpn) ν := ⟨rfl, N⟩
  have hX : ((B.abst 0 c).ren f 1).Supp (· ≠ V.bd :: f x) (fun _ => False) 1 :=
    Ty.supp_ren hfr (Ty.within_abst hBW)
  have hXi : ((B.abst 0 c).ren f 1).inst 0 (V.bd :: f x) = B.ren f' 0 := by
    rw [← eT, Ty.inst_abst]
  have eTyL : ∀ l, (((B.abst 0 c).ren f 1).move ρ ν).inst 0 l =
      (B.ren f' 0).move (upd ρ (V.bd :: f x) l) ν := fun l => by
    rw [Ty.nu_inst_upd hX, hXi]
  have eTyA : ∀ l, ((A.ren f 1).move ρ ν).inst 0 l =
      ((A.ren f 1).inst 0 (V.bd :: f x)).move (upd ρ (V.bd :: f x) l) ν := fun _ =>
    Ty.nu_inst_upd (Ty.supp_ren hfr hAW)
  have hF : (fun v => SemTy.ofTy (RefMap.cons v (ws₀ g)) v (((B.abst 0 c).ren f 1).move ρ ν)) =
      fun v => SemTy.ofTy (RefMap.cons v ws) v (B.abst 0 c) :=
    funext fun v => congrFun (fam_ren (g := g) (ν := ν) hws (Ty.within_abst hBW) v) v
  have hheld : (Term.move M tout).diaHeld = (Term.move M t).diaHeld := by
    rw [Term.diaHeld_move, Term.diaHeld_move, hheld0]
  have hsnd : (model g S H hSer).stepObj ws
      (gom (S := S) (hSer := hSer) (p := f x) (T := (Ty.prod E (.dia A)).ren f 0) N (Ge, ⟨hp, t⟩))
      .snd = some (tob (Term.move M t)) :=
    congrArg some (gom_piece N hp t
      (⟨hp, t⟩ : GTb σ V.tree V.bd V.good (f x) ((Ty.dia A).ren f 0)) rfl)
  rw [gom_piece N hp tout _ rfl, Comb.eval]
  rw [show (gom (S := S) (hSer := hSer) (p := f x) (T := (Ty.prod E (.dia A)).ren f 0) N
    (Ge, ⟨hp, t⟩)).1 = ⟨ρ (f x), n, hpn⟩ from wd_stage hpn]
  refine (Model.diaVal_eq (model g S H hSer)
    (⟨⟨_, hF⟩, ob (Term.move M tout)⟩ : (frame g S hSer).Pos ⟨ρ (f x), n, hpn⟩ _)
    (fun v => ?_) (fun v hv => ?_)).trans (congrArg some ((pos_mk hF _).trans rfl))
  · change posExt g S (ob (Term.move M tout)) v.1 ↔ Acc g (ρ (f x)) v.1 ∧ _
    simp only [hsnd, Option.bind_some]
    rw [stepObj_dia_isSome H]
    simp only [RefMap.upd, if_true]
    exact (posExt_held _ _ hheld v.1).trans ⟨fun h => ⟨posExt_acc h, h⟩, fun h => h.2⟩
  have hv₀ : posExt g S (ob (Term.move M tout)) v.1 := hv
  have hv' : posExt g S (ob (Term.move M t)) v.1 := (posExt_held _ _ hheld v.1).mp hv₀
  obtain ⟨m, hnm, ham⟩ := (posExt_acc hv').at_stage n
  obtain ⟨K, hmK, hoK⟩ := pres_opened H hnm ((posExt_ob _ hnm ham.has.2 ham).mp hv')
  have hnK := hnm.trans hmK
  have hvK : (g.L K).Has v.1 := Grow.has_up hmK ham.has.2
  have haK : (g.L K).Arrow (ρ (f x)) v.1 := arrow_of_le hmK ham
  have hoK' : (g.L K).Opened ((Term.move M tout).diaY v.1) := by
    change (g.L K).Opened (.step (Term.move M tout).diaHeld (.dia (.free v.1)))
    rw [hheld]
    exact hoK
  obtain ⟨Xd, hXd⟩ := t.diaHeld_ty
  have hoC : (g.L K).Opened
      (((V.at (f x) hp).contC t.diaHeld).move (upd ρ (V.at (f x) hp).c v.1) ν) := by
    rw [View.contC_move_upd (V := V.at (f x) hp) hXd, ← Term.diaHeld_move M t]
    exact hoK
  have N'' : Tree.Moves (upd ρ (V.bd :: f x) v.1) W.tree (g.L K) ν :=
    ((stage_moves hnK N).graft V.good hp haK (fun e => by cases e)).openW_into _ hoC
  have Mo : W.Moves (upd ρ (V.bd :: f x) v.1) (stageAt g K v.1 hvK) ν :=
    ⟨(upd_self _ _ _).symm, N''⟩
  have hagree : ∀ q, (V.at (f x) hp).child.tree.Has q →
      upd (fun q => q) (stageAt g n _ hpn).c v.1 (upd ρ (V.bd :: f x) (stageAt g n _ hpn).c q) =
        upd ρ (V.bd :: f x) v.1 q := by
    intro q hq
    by_cases e : q = V.bd :: f x
    · subst e
      simp only [upd_self]
    · have hq' : V.tree.Has q := (Tree.has_add hq).resolve_left e
      rw [upd_ne e, upd_ne e, upd_ne ((stageAt g n _ hpn).ne_newAt (N.has hq') _)]
  have hws' : ∀ r, RefSet.add Rel c r → RefMap.upd ws c v r =
      wd g (upd ρ (V.bd :: f x) v.1 (f' r)) := by
    intro r hr
    by_cases e : r = .free c
    · subst e
      simp only [hf'def, RefMap.upd, RefPos.upd, if_true, upd_self, wd_world]
    · simp only [hf'def, RefMap.upd, RefPos.upd, if_neg e]
      rw [upd_ne (hfr r (hr.resolve_right e)), hws r (hr.resolve_right e)]
  have h1 := hGb K _ ν N'' (RefMap.upd ws c v) hws'
  have hfst : (model g S H hSer).stepObj ws
      (gom (S := S) (hSer := hSer) (p := f x) (T := (Ty.prod E (.dia A)).ren f 0) N (Ge, ⟨hp, t⟩))
      .fst = some (gom N Ge) := rfl
  have hc : gom (S := S) (hSer := hSer) N'' Gin.2 = tob ((Term.move M t).diaAt
      (W := (g.cx K v.1 hvK).toView) (g.mono hnK) haK rfl hoK) := by
    simp only [hGin]
    rw [gom_castP, gom_castT]
    erw [gom_ofTerm (V := W) N'' t.diaBodyTm]
    exact (tob_move_pos (upd_self _ _ _) _ Mo _).trans (tob_heq rfl (eTyA v.1).symm
      (Term.diaAt_move_of t M (W := (g.cx K v.1 hvK).toView) (g.mono hnK) haK rfl hoK Mo
        fun q hq => hagree q (Tree.has_openW (L := (V.at (f x) hp).child.tree)
          (y := (V.at (f x) hp).contC t.diaHeld) hq)).symm)
  have hdia : (model g S H hSer).stepObj (RefMap.upd ws c v) (tob (Term.move M t))
      (.dia (.free c)) = some (gom N'' Gin.2) :=
    (stepObj_dia_some' H _ _ _ (if_pos rfl) hv').trans (congrArg some
      ((congrArg (fun d => (⟨v, _, d⟩ : (frame g S hSer).Obj))
        (cont_ob H (hSer := hSer) (w := ⟨ρ (f x), n, hpn⟩) rfl (Term.move M t) v hv' hnK hvK haK
          hoK)).trans
        ((tob_eq _ (csem_inst _ v _)).symm.trans hc.symm)))
  have hat :
      (gom (S := S) (hSer := hSer) N Ge).wrapAt v = gom (S := S) (hSer := hSer) N'' Gin.1 := by
    simp only [hGin]
    rw [gom_castT, gom_at, gom_castP, gom_castT, gom_wk hleW N N''
      (fun q hq => upd_ne fun e => V.not_has_bd (f x) (e ▸ hq)) (fun _ _ => rfl) Ge hp
      (Ty.supp_ren hf hEW), hfc, upd_self, wd_world]
  simp only [hfst, hsnd, Option.bind_some]
  rw [hdia, Option.bind_some, hat, gom_pair, Option.bind_some, h1]
  refine congrArg some ?_
  rw [model_cont, cont_ob H (hSer := hSer) (w := ⟨ρ (f x), n, hpn⟩) hF (Term.move M tout) v hv hnK
      hvK haK hoK',
    ← gom_castP N'' hfc Gb, gom_toTerm N'' _ hs₁ W.here, ← hbody]
  have hview : (V.at (f x) hp).diaBody tout.diaHeld tout.diaHeld_ty = W :=
    View.diaBody_congr hheld0 _ _
  have Mo' : ((V.at (f x) hp).diaBody tout.diaHeld tout.diaHeld_ty).Moves
      (upd ρ (V.bd :: f x) v.1) (stageAt g K v.1 hvK) ν := hview ▸ Mo
  exact (tob_move_pos (upd_self _ _ _) _ Mo body).trans ((tob_heq rfl (eTyL v.1).symm
    ((Term.diaAt_move_of tout M (W := (g.cx K v.1 hvK).toView) (g.mono hnK) haK rfl hoK' Mo'
      fun q hq => hagree q (Tree.has_openW (L := (V.at (f x) hp).child.tree)
          (y := (V.at (f x) hp).contC tout.diaHeld) hq)).trans
      (Term.move_heq_view hview hXi hbodyTm Mo' Mo)).symm).trans
    (tob_eq _ ((csem_inst _ v _).trans (congrFun hF v))))


/-! ## Every combinator is realised -/

/-- ⭐**The canonical closure**: every typed combinator is realised on generalised terms. -/
theorem realises : ∀ {P : Comb σ} {A B : Ty}, P.Has A B → Realises H hSer P A B
  | _, _, _, .id A => realises_id H A
  | _, _, _, .comp hP hQ => realises_comp H hQ (realises hP) (realises hQ)
  | _, _, _, .fst A B => realises_fst H A B
  | _, _, _, .snd A B => realises_snd H A B
  | _, _, _, .pair hP hQ => realises_pair H (realises hP) (realises hQ)
  | _, _, _, .unit A => realises_unit H A
  | _, _, _, .func f hs => realises_func H f fun i => realises (hs i)
  | _, _, _, .app u B => realises_app H u B
  | _, _, _, .atOut u A => realises_atOut H u A
  | _, _, _, .atIn u A => realises_atIn H u A
  | _, _, _, .atRe u p A => realises_atRe H u p A
  | _, _, _, .atJoin u p A => realises_atJoin H u p A
  | _, _, _, .atMap u hP => realises_atMap H u (realises hP)
  | _, _, _, .atPair u A B => realises_atPair H u A B
  | _, _, _, .atUnit u A => realises_atUnit H u A
  | _, _, _, .nuLam hP hE => realises_nuLam H hE (realises hP)
  | _, _, _, .diaLam hP hE hA => realises_diaLam H hE hA (realises hP)


/-! ## The canonical model is closed -/

theorem exists_stage_all {α : Type*} (Q : α → ℕ → Prop) (hQ : ∀ a n m, n ≤ m → Q a n → Q a m) :
    ∀ (l : List α), (∀ a ∈ l, ∃ n, Q a n) → ∃ n, ∀ a ∈ l, Q a n
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | a :: l, h => by
    obtain ⟨n₁, h₁⟩ := h a List.mem_cons_self
    obtain ⟨n₂, h₂⟩ := exists_stage_all Q hQ l fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨max n₁ n₂, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hQ _ _ _ (Nat.le_max_left _ _) h₁
    · exact hQ _ _ _ (Nat.le_max_right _ _) (h₂ b hb)

theorem obj_mk {F : Frame.{u} σ} (o : F.Obj) {w : F.W} {S : SemTy F.W} (hw : o.1 = w)
    (hS : o.2.1 = S) : ∃ e : F.Dom w S, o = ⟨w, S, e⟩ := by
  obtain ⟨w', S', e'⟩ := o
  subst hw hS
  exact ⟨e', rfl⟩

/-- A stage term moved into its own stage by the identity. -/
theorem tob_move_refl {n : ℕ} {p : Pos} (hp : (g.L n).Has p) {T : Ty}
    (s : Term σ (g.cx n p hp).toView T) :
    tob (S := S) (hSer := hSer) (Term.move (⟨rfl, Tree.Moves.of_le (Tree.Le.refl (g.L n))⟩ :
      (g.cx n p hp).toView.Moves (fun q => q) (stageAt g n p hp) (fun r => r.name)) s) =
      tob s :=
  (tob_heq rfl (Ty.move_id T) (Term.wk_heq (Grow.cx_inc le_rfl hp hp) s).symm).trans
    (tob_wk le_rfl s)

/-- A type whose references are among `Rel`, renamed to their worlds' positions: supported at
    any stage with them. -/
theorem supp_ren_ws (ws : WRef → g.World) {Rel : WRef → Prop} {n k : ℕ}
    (hR : ∀ r, Rel r → (g.L n).Has (ws r).1) {A : Ty} (hA : A.Within Rel k) :
    (A.ren (fun r => (ws r).1) k).Supp (g.L n).Has (g.L n).HasRoot k :=
  Ty.supp_ren hR hA

/-- The family of a body renamed to its references' worlds' positions. -/
theorem fam_ws (ws : WRef → g.World) {Rel : WRef → Prop} {B : Ty} (hB : B.Within Rel 1)
    (v w : g.World) :
    SemTy.ofTy (RefMap.cons v (ws₀ g)) w (B.ren (fun r => (ws r).1) 1) =
      SemTy.ofTy (RefMap.cons v ws) w B := by
  have := congrFun (fam_ren (g := g) (ρ := fun p => p) (ν := fun r => r.name)
    (fun r _ => (wd_world (ws r)).symm) hB w) v
  simp only [Ty.move_id] at this
  exact this

/-- A type's references are at some stage. -/
theorem exists_stage_refs (ws : WRef → g.World) (k : ℕ) (B : Ty) :
    ∃ m, ∀ r ∈ B.refs k, (g.L m).Has (ws r).1 :=
  exists_stage_all (fun r m => (g.L m).Has (ws r).1) (fun _ _ _ hm h => Grow.has_up hm h)
    (B.refs k) fun r _ => (ws r).2

include H in
/-- ⭐**Every object is a generalised term's**, at every late enough stage holding its
    references. -/
theorem exists_gval (ws : WRef → g.World) {Rel : WRef → Prop} :
    ∀ (A : Ty) (w : g.World), A.Within Rel 0 →
      ∀ d : (frame g S hSer).Dom w (SemTy.ofTy ws w A), ∃ n₀, ∀ n, n₀ ≤ n →
        (∀ r, Rel r → (g.L n).Has (ws r).1) → ∀ _ : (g.L n).Has w.1,
        ∃ G : GTb σ (g.L n) (g.C n).bd (g.C n).good w.1 (A.ren (fun r => (ws r).1) 0),
          gom (S := S) (hSer := hSer) (Tree.Moves.of_le (Tree.Le.refl (g.L n))) G = ⟨w, _, d⟩
  | .base, w, _, d => by
      obtain ⟨n₀, h₀, t, rfl⟩ := exists_ob d
      refine ⟨n₀, fun n hn₀ _ hn => ⟨⟨hn, t.wk (Grow.cx_inc hn₀ h₀ hn)⟩, ?_⟩⟩
      exact (gom_piece _ hn _ _ rfl).trans ((tob_move_refl hn _).trans (tob_wk hn₀ t))
  | .unit, w, _, d => ⟨0, fun n _ _ hn => ⟨PUnit.unit, by
      cases d
      change (⟨wd g w.1, .unit, PUnit.unit⟩ : (frame g S hSer).Obj) = ⟨w, .unit, PUnit.unit⟩
      rw [wd_world]⟩⟩
  | .prod A B, w, ⟨hA, hB⟩, d => by
      obtain ⟨n₁, h₁⟩ := exists_gval ws A w hA d.1
      obtain ⟨n₂, h₂⟩ := exists_gval ws B w hB d.2
      refine ⟨max n₁ n₂, fun n hn hR hw => ?_⟩
      obtain ⟨G₁, e₁⟩ := h₁ n ((Nat.le_max_left _ _).trans hn) hR hw
      obtain ⟨G₂, e₂⟩ := h₂ n ((Nat.le_max_right _ _).trans hn) hR hw
      exact ⟨(G₁, G₂), obj_prod (F := frame g S hSer) e₁ e₂⟩
  | .at u A, w, ⟨hu, hA⟩, d => by
      obtain ⟨n₁, h₁⟩ := exists_gval ws A (ws u) hA d
      refine ⟨n₁, fun n hn hR hw => ?_⟩
      obtain ⟨G₁, e₁⟩ := h₁ n hn hR (hR u (WRef.within_zero.mp hu))
      refine ⟨GT.castT (congrArg (fun r => Ty.at r (A.ren (fun r => (ws r).1) 0))
        (WRef.ren_zero (fun r => (ws r).1) u).symm)
        (G₁ : GTb σ _ _ _ w.1 (.at (.free (ws u).1) (A.ren (fun r => (ws r).1) 0))), ?_⟩
      rw [gom_castT]
      erw [gom_at, e₁, wd_world]
      rfl
  | .nu B, w, hB, d => by
      obtain ⟨⟨B₀, hB₀⟩, q⟩ := d
      obtain ⟨n₀, h₀, t, rfl⟩ := exists_ob q
      obtain ⟨m, hm⟩ := exists_stage_refs ws 1 B
      have hM₀ := Nat.le_max_left n₀ m
      have hs : (g.L (max n₀ m)).SuppTy (.nu B₀) :=
        Ty.Supp.mono (fun _ h => Grow.has_up hM₀ h) (fun _ h => (g.mono hM₀).hasRoot h)
          (Nat.le_refl _) ((Term.wfTy t).supp (g.C n₀).good h₀)
      have hs' : (g.L (max n₀ m)).SuppTy (.nu (B.ren (fun r => (ws r).1) 1)) :=
        supp_ren_ws ws (fun r hr => Grow.has_up (Nat.le_max_right n₀ m) (hm r hr))
          (Ty.within_refs 1 B)
      have e : csem g w (.nu B₀) = csem g w (.nu (B.ren (fun r => (ws r).1) 1)) :=
        congrArg (SemTy.nu w) (hB₀.trans (funext fun v => (fam_ws ws hB v w).symm))
      obtain rfl : B₀ = B.ren (fun r => (ws r).1) 1 := by
        injection csem_inj H.fresh hs hs' e
      refine ⟨n₀, fun n hn₀ _ hn => ⟨⟨hn, t.wk (Grow.cx_inc hn₀ h₀ hn)⟩, ?_⟩⟩
      exact (gom_piece _ hn _ _ rfl).trans ((tob_move_refl hn _).trans
        ((tob_wk hn₀ t).trans (nec_mk hB₀ (ob t)).symm))
  | .dia A, w, hA, d => by
      obtain ⟨⟨A₀, hA₀⟩, q⟩ := d
      obtain ⟨n₀, h₀, t, rfl⟩ := exists_ob q
      obtain ⟨m, hm⟩ := exists_stage_refs ws 1 A
      have hM₀ := Nat.le_max_left n₀ m
      have hs : (g.L (max n₀ m)).SuppTy (.dia A₀) :=
        Ty.Supp.mono (fun _ h => Grow.has_up hM₀ h) (fun _ h => (g.mono hM₀).hasRoot h)
          (Nat.le_refl _) ((Term.wfTy t).supp (g.C n₀).good h₀)
      have hs' : (g.L (max n₀ m)).SuppTy (.dia (A.ren (fun r => (ws r).1) 1)) :=
        supp_ren_ws ws (fun r hr => Grow.has_up (Nat.le_max_right n₀ m) (hm r hr))
          (Ty.within_refs 1 A)
      have e : csem g w (.dia A₀) = csem g w (.dia (A.ren (fun r => (ws r).1) 1)) :=
        congrArg (SemTy.dia w) (hA₀.trans (funext fun v => (fam_ws ws hA v v).symm))
      obtain rfl : A₀ = A.ren (fun r => (ws r).1) 1 := by
        injection csem_inj H.fresh hs hs' e
      refine ⟨n₀, fun n hn₀ _ hn => ⟨⟨hn, t.wk (Grow.cx_inc hn₀ h₀ hn)⟩, ?_⟩⟩
      exact (gom_piece _ hn _ _ rfl).trans ((tob_move_refl hn _).trans
        ((tob_wk hn₀ t).trans (pos_mk hA₀ (ob t)).symm))

/-- ⭐**The canonical model is closed**: every typed combinator respecting a tree of its arrows has
    a value on every object.  The tree is finite, so one stage holds its positions and moves. -/
theorem closed : Model.Closed (model g S H hSer) := by
  intro P A B Arr x ws hHas hOk hArr d
  set L := x :: (P.refs ++ A.refs 0) with hL
  have hW : P.Within (· ∈ L) := (Comb.within_refs P).mono fun _ h =>
    List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hA : A.Within (· ∈ L) 0 := (Ty.within_refs 0 A).mono fun _ h =>
    List.mem_cons_of_mem _ (List.mem_append_right _ h)
  have hx : x ∈ L := List.mem_cons_self
  set Ps := Arr.map Prod.fst
  have hQ : ∀ p, ∃ n, ∀ q ∈ Ps, ∀ b, q = b :: p → Arr.Has p → Arr.Has q →
      (g.L n).Arrow (ws (.free p)).1 (ws (.free q)).1 := fun p =>
    exists_stage_all (fun q n => ∀ b, q = b :: p → Arr.Has p → Arr.Has q →
        (g.L n).Arrow (ws (.free p)).1 (ws (.free q)).1)
      (fun _ _ _ hm h b e hp hq => arrow_of_le hm (h b e hp hq)) Ps fun q _ => by
        by_cases hh : ∃ b, q = b :: p ∧ Arr.Has p ∧ Arr.Has q
        · obtain ⟨b, rfl, hp, hq⟩ := hh
          obtain ⟨n, hn⟩ := hArr (.free p) (.free (b :: p)) (Tree.Arrow.up hp hq)
          exact ⟨n, fun _ _ _ _ => hn⟩
        · exact ⟨0, fun b e hp hq => absurd ⟨b, e, hp, hq⟩ hh⟩
  obtain ⟨nT, hnT⟩ := exists_stage_all
    (fun p n => (g.L n).Has (ws (.free p)).1 ∧ ∀ q ∈ Ps, ∀ b, q = b :: p → Arr.Has p →
      Arr.Has q → (g.L n).Arrow (ws (.free p)).1 (ws (.free q)).1)
    (fun _ _ _ hm h => ⟨Grow.has_up hm h.1,
      fun q hq b e hp h' => arrow_of_le hm (h.2 q hq b e hp h')⟩)
    Ps fun p _ => by
      obtain ⟨n, hn⟩ := (ws (.free p)).2
      obtain ⟨n', hn'⟩ := hQ p
      exact ⟨max n n', Grow.has_up (Nat.le_max_left _ _) hn,
        fun q hq b e hp h' => arrow_of_le (Nat.le_max_right _ _) (hn' q hq b e hp h')⟩
  obtain ⟨nL, hnL⟩ := exists_stage_all (fun a n => (g.L n).Has (ws a).1)
    (fun _ _ _ hm h => Grow.has_up hm h) L fun a _ => (ws a).2
  set n₁ := max nL nT
  obtain ⟨n₂, hn₂⟩ := exists_gval H ws A (ws x) hA d
  have hR : ∀ r ∈ L, (g.L (max n₁ n₂)).Has (ws r).1 := fun r hr =>
    Grow.has_up ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)) (hnL r hr)
  have hle : nT ≤ max n₁ n₂ := (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
  have hTM : TreeMap Arr (g.L (max n₁ n₂)) (fun r => (ws r).1) :=
    ⟨fun p hp => Grow.has_up hle (hnT p (Tree.mem_of_has hp)).1,
      fun p hp => (g.C (max n₁ n₂)).thawed _
        (Grow.has_up hle (hnT p (Tree.mem_of_has (Tree.Free.has hp))).1),
      fun p b hp hb => arrow_of_le hle
        ((hnT p (Tree.mem_of_has hp)).2 _ (Tree.mem_of_has hb) b rfl hp hb)⟩
  obtain ⟨G, eG⟩ := hn₂ (max n₁ n₂) (Nat.le_max_right _ _) hR (hR x hx)
  obtain ⟨G', hG'⟩ := realises H hHas Arr x (· ∈ L) (g.cx (max n₁ n₂) (ws x).1 (hR x hx)).toView
    (fun r => (ws r).1) hOk hW hA hx hR hTM G
  have h := hG' (max n₁ n₂) (fun p => p) (fun r => r.name) (Tree.Moves.of_le (Tree.Le.refl _))
    ws (fun r _ => (wd_world (ws r)).symm)
  rw [eG] at h
  have hBW := Comb.Has.within hHas hW hA
  obtain ⟨e, he⟩ := obj_mk (gom (S := S) (hSer := hSer)
    (Tree.Moves.of_le (Tree.Le.refl (g.L (max n₁ n₂)))) G') (w := ws x)
    (S := SemTy.ofTy ws (ws x) B) (wd_world (ws x)) (by
      change csem g (wd g (ws x).1) ((B.ren (fun r => (ws r).1) 0).move _ _) = _
      rw [Ty.move_id, wd_world]
      refine SemTy.ofTy_ren _ 0 _ _ _ B hBW fun r hr => ?_
      rw [WRef.ren_zero]
      exact wd_world (ws r))
  exact ⟨e, h.trans (congrArg some he)⟩

end Canon

end V14
