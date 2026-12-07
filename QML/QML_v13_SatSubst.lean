import QML.QML_v13_SatFits

/-!
# QML v13 — the substitution lemma

A substitution `θ` into a target environment `η` induces a source environment (`Subst.env`): the
same worlds, and each root's object the value of its entry in `η` (`SubE.val`: a term entry's value
in the environment pulled back along its map).  Then, in a model proper (`Model.Full`):

* ⭐`Subst.env_get`: the induced environment computes every typed address as its entry's value
  (modal β: a step into `boxtm t` is `t` with its new position sent to the step's end);
* ⭐`Term.interp_subst`: a substituted term's value is the term's value in the induced environment;
* ⭐`sat_subst`: a substituted formula holds in `η` iff the formula holds in the induced one.
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

noncomputable section

/-! ## Values of entries -/

/-- ⭐**The object an entry stands for**: an address's object, or a term's value in the environment
    pulled back along its map; a content read through a term only where its witness is present. -/
def SubE.val (η : Env M) : SubE σ → Option M.frame.Obj
  | .ren w => η.get w
  | .tm _ _ t ρ ν => Term.interp (η.pull ρ ν) t
  | .body z _ _ t ρ ν => if (η.get z).isSome then Term.interp (η.pull ρ ν) t else none
  | .hide => none

/-- ⭐**The source environment a substitution induces.** -/
def Subst.env (θ : Subst σ) (η : Env M) : Env M := ⟨η.world, fun r => SubE.val η (θ.root r)⟩

theorem Model.boxVal_some {A : VarType} {w : M.frame.W} {I : M.frame.W → Option M.frame.Obj}
    {o : M.frame.Obj} (h : M.boxVal A w I = some o) :
    ∃ n : M.frame.Nec A w, o = ⟨w, .VTypeBox A, n⟩ ∧
      ∀ v (hv : M.frame.R w v), I v = some ⟨v, A, M.necEval n v hv⟩ := by
  unfold Model.boxVal at h
  split_ifs at h with hc
  cases h
  exact ⟨hc.choose, rfl, hc.choose_spec⟩

theorem Model.boxVal_congr {A : VarType} {w : M.frame.W} {I I' : M.frame.W → Option M.frame.Obj}
    (hI : ∀ v, M.frame.R w v → I v = I' v) : M.boxVal A w I = M.boxVal A w I' := by
  unfold Model.boxVal
  have e : (fun n : M.frame.Nec A w =>
      ∀ v (hv : M.frame.R w v), I v = some ⟨v, A, M.necEval n v hv⟩) =
      fun n => ∀ v (hv : M.frame.R w v), I' v = some ⟨v, A, M.necEval n v hv⟩ :=
    funext fun n => propext (forall_congr' fun v => forall_congr' fun hv => by rw [hI v hv])
  rw [e]

/-- A possible object's value depends on its extent and contents at the successors only. -/
theorem Model.diaVal_congr {A : VarType} {w : M.frame.W} {E E' : M.frame.W → Prop}
    (hE : ∀ v, M.frame.R w v → (E v ↔ E' v)) {I I' : M.frame.W → Option M.frame.Obj}
    (hI : ∀ v, M.frame.R w v → E v → I v = I' v) : M.diaVal A w E I = M.diaVal A w E' I' := by
  unfold Model.diaVal
  have e : (fun q : M.frame.Pos A w => (∀ v, M.posExt q v ↔ M.frame.R w v ∧ E v) ∧
      ∀ v (hv : M.posExt q v), I v = some ⟨v, A, M.posVal q v hv⟩) =
      fun q => (∀ v, M.posExt q v ↔ M.frame.R w v ∧ E' v) ∧
        ∀ v (hv : M.posExt q v), I' v = some ⟨v, A, M.posVal q v hv⟩ := by
    have hE' : ∀ v, (M.frame.R w v ∧ E v) ↔ (M.frame.R w v ∧ E' v) := fun v =>
      and_congr_right (hE v)
    funext q
    refine propext ⟨fun ⟨h1, h2⟩ => ⟨fun v => (h1 v).trans (hE' v), fun v hv => ?_⟩,
      fun ⟨h1, h2⟩ => ⟨fun v => (h1 v).trans (hE' v).symm, fun v hv => ?_⟩⟩
    · rw [← hI v ((h1 v).mp hv).1 ((h1 v).mp hv).2]; exact h2 v hv
    · have := (hE' v).mpr ((h1 v).mp hv)
      rw [hI v this.1 this.2]; exact h2 v hv
  rw [e]

/-! ## Agreement and fitting, for entries -/

theorem Env.Agree.pull {L L₀ : Tree} {η η' : Env M} (h : Env.Agree L η η') {ρ : Pos → Pos}
    {ν : Root → Name} (hm : Tree.Moves ρ L₀ L ν) : Env.Agree L₀ (η.pull ρ ν) (η'.pull ρ ν) :=
  ⟨fun _ hp => h.world _ (hm.has hp), fun _ hr => h.root _ (hr.imp fun _ => hm.entry)⟩

theorem Env.Agree.openF {L : Tree} {η η' : Env M} (h : Env.Agree L η η') (z : VarSymb) (q : Pos) :
    Env.Agree (L.modify (Layer.openF z) q) η η' :=
  ⟨fun p hp => h.world p ((Tree.sk_modify _ (fun _ => by rfl) _ _).2.has p hp),
    fun r hr => h.root r (hr.imp fun _ h => by rwa [Tree.entry_openF] at h)⟩

/-- An opening of a present witness keeps the fit. -/
theorem Env.Fits.openF {η : Env M} {L : Tree} (h : η.Fits L) {z : VarSymb}
    (hs : (η.get z).isSome) (p : Pos) : η.Fits (L.modify (Layer.openF z) p) := by
  refine ⟨fun q b hq hb => h.up q b ((Tree.sk_modify _ (fun _ => by rfl) _ _).2.has q hq)
    ((Tree.sk_modify _ (fun _ => by rfl) _ _).2.has _ hb), fun r T hr => ?_, fun r X hr => ?_,
    fun y hy => ?_⟩
  · rw [Tree.entry_openF] at hr; exact h.decl r T hr
  · rw [Tree.entry_openF] at hr; exact h.wroot r X hr
  · rcases Tree.opened_openF hy with rfl | hy
    · exact hs
    · exact h.opened y hy

/-- ⭐**Entries that fit a tree are read off it.** -/
theorem SubE.val_agree {L : Tree} {η η' : Env M} (h : Env.Agree L η η') {e : SubE σ} {p : Pos}
    {T : VarType} (he : e.Fits L p T ∨ e.FitsW L p T) : SubE.val η e = SubE.val η' e := by
  cases e with
  | ren w =>
      simp only [SubE.val]
      rcases he with ⟨-, hw⟩ | ⟨-, hw⟩
      · exact Env.get_agree_ref h hw
      · exact Env.get_agree_wit h hw
  | tm V U t ρ ν =>
      rcases he with ⟨-, -, hm⟩ | he
      · exact Term.interp_agree (h.pull hm) t
      · exact he.elim
  | body z V U t ρ ν =>
      simp only [SubE.val]
      rcases he with ⟨-, -, hm, ⟨Z, hZ⟩, -⟩ | ⟨-, ⟨Z, hZ⟩, -, -, hm⟩
      · rw [Env.get_agree_wit h hZ, Term.interp_agree (h.pull hm) t]
      · rw [Env.get_agree_wit h hZ, Term.interp_agree ((h.openF z p).pull hm) t]
  | hide => rfl

theorem Term.interp_castT {η : Env M} {V : View} {U T : VarType} (e : U = T) (t : Term σ V U) :
    Term.interp η (Term.castT e t) = Term.interp η t := by
  subst e
  rfl

/-- ⭐**A value entry's value has its type**, in a model proper. -/
theorem SubE.val_typed (hM : M.Full) {η : Env M} {L : Tree} (hη : η.Fits L) {e : SubE σ}
    {p : Pos} {T : VarType} (he : e.Fits L p T) :
    ∃ x : M.frame.Dom T (η.world p), SubE.val η e = some ⟨_, T, x⟩ := by
  cases e with
  | ren w =>
      obtain ⟨rfl, hw⟩ := he
      exact (hη.get w).1 T hw
  | tm V U t ρ ν =>
      obtain ⟨rfl, rfl, hm⟩ := he
      exact Term.interp_typed hM (hη.pull hm) t
  | body z V U t ρ ν =>
      obtain ⟨rfl, rfl, hm, -, ho⟩ := he
      simp only [SubE.val, if_pos (hη.opened z ho)]
      exact Term.interp_typed hM (hη.pull hm) t
  | hide => exact he.elim

/-- A witness entry's value is absent, or has its content type. -/
theorem SubE.val_wit (hM : M.Full) {η : Env M} {L : Tree} (hη : η.Fits L) {e : SubE σ}
    {p : Pos} {X : VarType} (he : e.FitsW L p X) : SubE.val η e = none ∨
      ∃ x : M.frame.Dom X (η.world p), SubE.val η e = some ⟨_, X, x⟩ := by
  cases e with
  | ren z =>
      obtain ⟨rfl, hz⟩ := he
      exact (hη.get z).2 X hz
  | body z V U t ρ ν =>
      obtain ⟨rfl, -, rfl, he₂, hm⟩ := he
      simp only [SubE.val]
      split_ifs with hs
      · obtain ⟨x, hx⟩ := Term.interp_typed hM ((hη.openF hs _).pull hm) t
        obtain ⟨x', hx'⟩ := Frame.exists_obj_of_eq (congrArg η.world he₂).symm x
        exact Or.inr ⟨x', hx.trans (congrArg some hx')⟩
      · exact Or.inl rfl
  | tm _ _ _ _ _ => exact he.elim
  | hide => exact he.elim

/-- A witness entry has a value just when its witness is present. -/
theorem SubE.val_isSome (hM : M.Full) {η : Env M} {L : Tree} (hη : η.Fits L) {e : SubE σ}
    {p : Pos} {X : VarType} (he : e.FitsW L p X) :
    (SubE.val η e).isSome ↔ (η.get e.wIdx).isSome := by
  cases e with
  | ren z => rfl
  | body z V U t ρ ν =>
      obtain ⟨rfl, -, rfl, -, hm⟩ := he
      simp only [SubE.val, SubE.wIdx]
      split_ifs with hs
      · obtain ⟨x, hx⟩ := Term.interp_typed hM ((hη.openF hs _).pull hm) t
        rw [hx, hs]
        rfl
      · simp only [Option.isSome_none, Bool.false_eq, hs]
  | tm _ _ _ _ _ => exact he.elim
  | hide => exact he.elim

theorem SubE.toTerm_val {η : Env M} {W : View} (hη : η.Fits W.tree) {e : SubE σ}
    (he : e.Fits W.tree W.focus .Var) : Term.interp η (e.toTerm W .Var he) = SubE.val η e := by
  cases e with
  | ren w => rfl
  | tm V U t ρ ν =>
      simp only [SubE.toTerm, Term.interp_castT, Term.interp_move, SubE.val]
  | body z V U t ρ ν =>
      simp only [SubE.toTerm, Term.interp_castT, Term.interp_move, SubE.val,
        if_pos (hη.opened z he.2.2.2.2)]
  | hide => exact he.elim

/-! ## Modal β in values -/

/-- A term's new branch, sent to the end of a move. -/
theorem Env.pull_upd {V : View} (η : Env M) (ρ : Pos → Pos) {ν : Root → Name} (f : Bool)
    (l : Pos) :
    Env.Agree (V.push f).tree (η.pull (upd ρ V.new l) ν) ((η.pull ρ ν).push V.new (η.world l)) := by
  refine ⟨fun p _ => ?_, fun r hr => ?_⟩
  · simp only [Env.pull, Env.push]
    by_cases e : p = V.new
    · rw [if_pos e, e, upd_self]
    · rw [if_neg e, upd_ne e]
  · have hn := V.ne_new (View.typed_push hr).has
    simp only [Env.pull, Env.push]
    rw [upd_ne hn, if_neg hn]

variable (hM : M.Full) {η : Env M} {L : Tree} (hη : η.Fits L) {p : Pos}
include hM hη

theorem SubE.val_fst {e : SubE σ} {A B : VarType} (he : e.Fits L p (.VTypeProd A B)) :
    SubE.val η (e.proj .fst) = (SubE.val η e).bind fun o => M.stepObj (η.world p) o .fst := by
  cases e with
  | ren w => obtain ⟨rfl, -⟩ := he; rfl
  | tm V U t ρ ν =>
      obtain ⟨rfl, rfl, hm⟩ := he
      cases t with
      | pair a b =>
          obtain ⟨a', ha⟩ := Term.interp_typed hM (hη.pull hm) a
          obtain ⟨b', hb⟩ := Term.interp_typed hM (hη.pull hm) b
          simp only [SubE.proj, SubE.projTm, SubE.val, Term.interp, ha, hb, Option.bind_some,
            Frame.Obj.pair, Frame.Obj.as_mk, Option.map_some]
          rfl
  | body z V U t ρ ν =>
      obtain ⟨rfl, rfl, hm, -, ho⟩ := he
      cases t with
      | pair a b =>
          obtain ⟨a', ha⟩ := Term.interp_typed hM (hη.pull hm) a
          obtain ⟨b', hb⟩ := Term.interp_typed hM (hη.pull hm) b
          simp only [SubE.proj, SubE.projTm, SubE.val, Term.interp, ha, hb, Option.bind_some,
            Frame.Obj.pair, Frame.Obj.as_mk, Option.map_some, if_pos (hη.opened z ho)]
          rfl
  | hide => exact he.elim

theorem SubE.val_snd {e : SubE σ} {A B : VarType} (he : e.Fits L p (.VTypeProd A B)) :
    SubE.val η (e.proj .snd) = (SubE.val η e).bind fun o => M.stepObj (η.world p) o .snd := by
  cases e with
  | ren w => obtain ⟨rfl, -⟩ := he; rfl
  | tm V U t ρ ν =>
      obtain ⟨rfl, rfl, hm⟩ := he
      cases t with
      | pair a b =>
          obtain ⟨a', ha⟩ := Term.interp_typed hM (hη.pull hm) a
          obtain ⟨b', hb⟩ := Term.interp_typed hM (hη.pull hm) b
          simp only [SubE.proj, SubE.projTm, SubE.val, Term.interp, ha, hb, Option.bind_some,
            Frame.Obj.pair, Frame.Obj.as_mk, Option.map_some]
          rfl
  | body z V U t ρ ν =>
      obtain ⟨rfl, rfl, hm, -, ho⟩ := he
      cases t with
      | pair a b =>
          obtain ⟨a', ha⟩ := Term.interp_typed hM (hη.pull hm) a
          obtain ⟨b', hb⟩ := Term.interp_typed hM (hη.pull hm) b
          simp only [SubE.proj, SubE.projTm, SubE.val, Term.interp, ha, hb, Option.bind_some,
            Frame.Obj.pair, Frame.Obj.as_mk, Option.map_some, if_pos (hη.opened z ho)]
          rfl
  | hide => exact he.elim

/-- ⭐**A necessary object's value, one move away**, by modal β. -/
theorem SubE.val_box {e : SubE σ} {A : VarType} (he : e.Fits L p (.VTypeBox A)) {l : Pos}
    (ha : L.Arrow p l) :
    SubE.val η (e.proj (.box l)) = (SubE.val η e).bind fun o => M.stepObj (η.world l) o (.box
        l) := by
  have key : ∀ (V : View) (ρ : Pos → Pos) (ν : Root → Name) (_ : Tree.Moves ρ V.tree L ν)
      (_ : p = ρ V.focus) (t' : Term σ (V.push true) A),
      Term.interp (η.pull (upd ρ V.new l) ν) t' = (Term.interp (η.pull ρ ν) (Term.boxtm t')).bind
        fun o => M.stepObj (η.world l) o (.box l) := by
    rintro V ρ ν hm rfl t'
    obtain ⟨n', hn'⟩ := Term.interp_typed hM (hη.pull hm) (Term.boxtm t')
    have hb := hn'
    simp only [Term.interp] at hb
    obtain ⟨n, hno, hspec⟩ := Model.boxVal_some hb
    have hR := hη.arrow ha
    rw [hn', hno, Option.bind_some, M.stepObj_box n hR, ← hspec _ hR]
    exact Term.interp_agree (Env.pull_upd η ρ true l) t'
  cases e with
  | ren w => obtain ⟨rfl, -⟩ := he; rfl
  | tm V U t ρ ν =>
      obtain ⟨rfl, h₁, hm⟩ := he
      cases t with
      | boxtm t' => exact key V ρ ν hm h₁ t'
  | body z V U t ρ ν =>
      obtain ⟨rfl, h₁, hm, -, ho⟩ := he
      cases t with
      | boxtm t' =>
          simp only [SubE.val, if_pos (hη.opened z ho)]
          exact key V ρ ν hm h₁ t'
  | hide => exact he.elim

/-- ⭐**A possible object's content, one move away**, by modal β. -/
theorem SubE.val_dia {e : SubE σ} {A : VarType} (he : e.Fits L p (.VTypeDia A)) {l : Pos}
    (ha : L.Arrow p l) :
    SubE.val η (e.proj (.dia l)) = (SubE.val η e).bind fun o => M.stepObj (η.world l) o (.dia
        l) := by
  have key : ∀ (V : View) (ρ : Pos → Pos) (ν : Root → Name) (_ : Tree.Moves ρ V.tree L ν)
      (_ : p = ρ V.focus) (y : VarSymb) (hy : ∃ X, V.Poss y X) (t' : Term σ (V.pushW y hy) A),
      SubE.val η (.body (y.move (upd ρ V.new l) ν) (V.pushW y hy) A t' (upd ρ V.new l) ν) =
        (Term.interp (η.pull ρ ν) (Term.diatm y hy t')).bind
          fun o => M.stepObj (η.world l) o (.dia l) := by
    rintro V ρ ν hm rfl y hy t'
    obtain ⟨q', hq'⟩ := Term.interp_typed hM (hη.pull hm) (Term.diatm y hy t')
    have hq := hq'
    simp only [Term.interp] at hq
    obtain ⟨q, hqo, hext, hspec⟩ := Model.diaVal_some hq
    have hR := hη.arrow ha
    have ag := Env.pull_upd (V := V) η ρ (ν := ν) true l
    have hg : η.get (y.move (upd ρ V.new l) ν) = ((η.pull ρ ν).push V.new (η.world l)).get y := by
      rw [Env.get_move]
      exact hy.elim fun _ hX => Env.get_agree_wit ag hX.1.2
    rw [hq', hqo, Option.bind_some]
    simp only [SubE.val]
    by_cases hp : M.posExt q (η.world l)
    · rw [M.stepObj_dia_pos q hp, if_pos (by rw [hg]; exact ((hext _).mp hp).2), ← hspec _ hp]
      exact Term.interp_agree (ag.openW y _) t'
    · rw [M.stepObj_dia_neg q hp, if_neg]
      intro hs
      rw [hg] at hs
      exact hp ((hext _).mpr ⟨hR, hs⟩)
  cases e with
  | ren w => obtain ⟨rfl, -⟩ := he; rfl
  | tm V U t ρ ν =>
      obtain ⟨rfl, h₁, hm⟩ := he
      cases t with
      | diatm y hy t' => exact key V ρ ν hm h₁ y hy t'
  | body z V U t ρ ν =>
      obtain ⟨rfl, h₁, hm, -, ho⟩ := he
      cases t with
      | diatm y hy t' =>
          rw [show SubE.val η (.body z V _ (.diatm y hy t') ρ ν) =
            Term.interp (η.pull ρ ν) (.diatm y hy t') from if_pos (hη.opened z ho)]
          exact key V ρ ν hm h₁ y hy t'
  | hide => exact he.elim

omit hη

/-! ## The induced environment -/

variable {θ : Subst σ} {L₀ : Tree} (hθ : θ.Ok L₀ L)
include hθ

/-- ⭐**The induced environment computes every typed address as its entry's value.** -/
theorem Subst.env_get (hη : η.Fits L) : ∀ {v : VarSymb} {T : VarType}, L₀.Ref v T →
    (θ.env η).get v = SubE.val η (θ.at v)
  | .root _, _, _ => rfl
  | .step u .fst, _, ⟨_, hu⟩ => by
      rw [Env.get_step, Subst.env_get hη hu]
      exact (SubE.val_fst hM hη (hθ.fits hu)).symm
  | .step u .snd, _, ⟨_, hu⟩ => by
      rw [Env.get_step, Subst.env_get hη hu]
      exact (SubE.val_snd hM hη (hθ.fits hu)).symm
  | .step u (.box _), _, hv => by
      rw [Env.get_step, Subst.env_get hη hv.1]
      exact (SubE.val_box hM hη (hθ.fits hv.1) (hθ.sk.arrow hv.2)).symm
  | .step u (.dia _), _, hv => by
      rw [Env.get_step, Subst.env_get hη hv.1]
      exact (SubE.val_dia hM hη (hθ.fits hv.1) (hθ.sk.arrow hv.2.1)).symm

theorem Subst.env_get_wit (hη : η.Fits L) : ∀ {y : VarSymb} {X : VarType}, L₀.Wit y X →
    (θ.env η).get y = SubE.val η (θ.at y)
  | .root _, _, _ => rfl
  | .step u (.dia _), _, hy => by
      rw [Env.get_step, Subst.env_get hM hθ hη hy.1]
      exact (SubE.val_dia hM hη (hθ.fits hy.1) (hθ.sk.arrow hy.2)).symm

/-- ⭐**The induced environment fits the source.** -/
theorem Subst.env_fits (hη : η.Fits L) : (θ.env η).Fits L₀ where
  up p b hp hb := hη.arrow (hθ.sk.arrow (.up hp hb))
  decl r T hr := SubE.val_typed hM hη (hθ.decl r T hr)
  wroot r X hr o ho := by
    rcases SubE.val_wit hM hη (hθ.wroot r X hr) with h | ⟨x, h⟩
    · exact absurd (ho.symm.trans h) (by simp)
    · exact ⟨x, Option.some.inj (ho.symm.trans h)⟩
  opened y hy := by
    obtain ⟨X, hX, hf⟩ := hθ.opened y hy
    rw [Subst.env_get hM hθ hη (hX.ref hy)]
    obtain ⟨x, hx⟩ := SubE.val_typed hM hη hf
    rw [hx]
    rfl

omit hθ

omit hM in
/-- Into `□`: substituting, then pushing, is pushing, then substituting. -/
theorem Subst.env_push {V W : View} (h : θ.On V W) (η : Env M) (f : Bool) (v : M.frame.W) :
    Env.Agree (V.push f).tree (θ.env (η.push W.new v)) ((θ.env η).push V.new v) := by
  have ag : Env.Agree W.tree η (η.push W.new v) :=
    ⟨fun q hq => (if_neg fun e => W.not_has_new (by rw [← e]; exact hq)).symm,
      fun r hr => (if_neg fun e => W.not_has_new (by rw [← e]; exact hr.has)).symm⟩
  refine ⟨fun q _ => ?_, fun r hr => ?_⟩
  · simp only [Subst.env, Env.push, h.new]
  · have ht := View.typed_push hr
    simp only [Subst.env, Env.push, if_neg (V.ne_new ht.has)]
    obtain ⟨T, hT⟩ := h.ok.typed ht
    exact (SubE.val_agree ag hT).symm

omit hM in
/-- Under a binder: the slot's object in both. -/
theorem Subst.env_set {Γ Δ : Ctx} (h : θ.OnC Γ Δ) (η : Env M) (T : VarType) (o : M.frame.Obj) :
    Env.Agree (Γ.bind T).tree ((θ.under Γ Δ).env (η.set ⟨Δ.focus, .bnd Δ.sd⟩ o))
      ((θ.env η).set ⟨Γ.focus, .bnd Γ.sd⟩ o) := by
  have hn : ¬ Δ.tree.Typed ⟨Δ.focus, .bnd Δ.sd⟩ := fun ht => Δ.slots.ne ht Δ.focus rfl
  have ag : Env.Agree Δ.tree η (η.set ⟨Δ.focus, .bnd Δ.sd⟩ o) :=
    ⟨fun _ _ => rfl, fun r hr => (if_neg fun e => hn (by rw [← e]; exact hr)).symm⟩
  refine ⟨fun _ _ => rfl, fun r hr => ?_⟩
  by_cases e : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · subst e
    simp only [Subst.env, Env.set, Subst.under, Subst.set_self, if_true]
    exact if_pos rfl
  · have ht := Ctx.typed_bind hr e
    simp only [Subst.env, Env.set, Subst.under, Subst.set_ne e, if_neg e]
    obtain ⟨U, hU⟩ := h.view.ok.typed ht
    exact (SubE.val_agree ag hU).symm

omit hM in
/-- Under a binder at a walk node: the slot's object in both. -/
theorem Subst.env_setAt {Γ Δ : Ctx} (h : θ.OnC Γ Δ) (i : ℕ) (η : Env M) (T : VarType)
    (o : M.frame.Obj) :
    Env.Agree (Γ.bindAt i T).tree ((θ.underAt Γ Δ i).env (η.set ⟨Δ.node i, .bnd Δ.sd⟩ o))
      ((θ.env η).set ⟨Γ.node i, .bnd Γ.sd⟩ o) := by
  have hn : ¬ Δ.tree.Typed ⟨Δ.node i, .bnd Δ.sd⟩ := fun ht => Δ.slots.ne ht (Δ.node i) rfl
  have ag : Env.Agree Δ.tree η (η.set ⟨Δ.node i, .bnd Δ.sd⟩ o) :=
    ⟨fun _ _ => rfl, fun r hr => (if_neg fun e => hn (by rw [← e]; exact hr)).symm⟩
  refine ⟨fun _ _ => rfl, fun r hr => ?_⟩
  by_cases e : r = ⟨Γ.node i, .bnd Γ.sd⟩
  · subst e
    simp only [Subst.env, Env.set, Subst.underAt, Subst.set_self, if_true]
    exact if_pos rfl
  · have ht := Ctx.typed_bindAt hr e
    simp only [Subst.env, Env.set, Subst.underAt, Subst.set_ne e, if_neg e]
    obtain ⟨U, hU⟩ := h.view.ok.typed ht
    exact (SubE.val_agree ag hU).symm

/-! ## Terms and formulas -/

mutual
  theorem Func.interp_subst {V W : View} (h : θ.On V W) {η : Env M} (hη : η.Fits W.tree) :
      {n : ℕ} → (g : Func σ V n) → Func.interp η (Func.subst θ h g) = Func.interp (θ.env η) g
    | _, .F f => by simp only [Func.subst, Func.interp, Subst.env]; rw [h.focus]
    | _, .eval g t => by
        simp only [Func.subst, Func.interp, Func.interp_subst h hη g, Term.interp_subst h hη t]

  /-- ⭐**A substituted term's value** is the term's value in the induced environment. -/
  theorem Term.interp_subst {V W : View} (h : θ.On V W) {η : Env M} (hη : η.Fits W.tree) :
      {T : VarType} → (t : Term σ V T) → Term.interp η (Term.subst θ h t) =
        Term.interp (θ.env η) t
    | _, .var v hv => (SubE.toTerm_val hη _).trans (Subst.env_get hM h.ok hη hv.2).symm
    | _, .func f => by simp only [Term.subst, Term.interp, Func.interp_subst h hη f]
    | _, .unit => by simp only [Term.subst, Term.interp, Subst.env]; rw [h.focus]
    | _, .pair s t => by
        simp only [Term.subst, Term.interp, Term.interp_subst h hη s, Term.interp_subst h hη t]
    | _, .boxtm t => by
        simp only [Term.subst, Term.interp]
        rw [show (θ.env η).world V.focus = η.world W.focus by rw [h.focus]; rfl]
        refine Model.boxVal_congr fun v hv => ?_
        rw [Term.interp_subst (h.push true) (hη.push true hv) t]
        exact Term.interp_agree (Subst.env_push h η true v) t
    | _, .diatm y hy t => by
        simp only [Term.subst, Term.interp]
        rw [show (θ.env η).world V.focus = η.world W.focus by rw [h.focus]; rfl]
        have hw : ∀ v, M.frame.R (η.world W.focus) v →
            ((((θ.env η).push V.new v).get y).isSome ↔
              ((η.push W.new v).get (θ.at y).wIdx).isSome) := fun v hv => by
          obtain ⟨X, hX⟩ := View.Poss.wit hy
          rw [← Env.get_agree_wit (Subst.env_push h η true v) hX.2,
            Subst.env_get_wit hM (h.push true).ok (hη.push true hv) hX.2]
          exact SubE.val_isSome hM (hη.push true hv) ((h.push true).ok.fitsW hX.2)
        refine Model.diaVal_congr (fun v hv => (hw v hv).symm) fun v hv he => ?_
        rw [Term.interp_subst (h.pushW y hy _) ((hη.push true hv).openW _ he) t]
        exact Term.interp_agree ((Subst.env_push h η true v).openW y _) t
end

theorem Rel.interp_subst {V W : View} (h : θ.On V W) {η : Env M} (hη : η.Fits W.tree) :
    {n : ℕ} → (r : Rel σ V n) → Rel.interp η (Rel.subst θ h r) = Rel.interp (θ.env η) r
  | _, .R r => by simp only [Rel.subst, Rel.interp, Subst.env]; rw [h.focus]
  | _, .eval r t => by
      simp only [Rel.subst, Rel.interp, Rel.interp_subst h hη r, Term.interp_subst hM h hη t]

omit hM in
theorem Subst.env_world (θ : Subst σ) (η : Env M) : (θ.env η).world = η.world := rfl

/-- ⭐**The substitution lemma.** -/
theorem sat_subst {Γ : Ctx} (φ : WFF σ Γ) : ∀ {θ : Subst σ} {Δ : Ctx} (h : θ.OnC Γ Δ)
    {η : Env M}, η.Fits Δ.tree → (sat η (φ.subst θ h) ↔ sat (θ.env η) φ) := by
  induction φ with
  | atom r => intro θ Δ h η hη; simp only [WFF.subst, sat, Rel.interp_subst hM h.view hη]
  | eq s t => intro θ Δ h η hη; simp only [WFF.subst, sat, Term.interp_subst hM h.view hη]
  | top => intros; exact Iff.rfl
  | bot => intros; exact Iff.rfl
  | and φ ψ i₁ i₂ => intro θ Δ h η hη; exact and_congr (i₁ h hη) (i₂ h hη)
  | or φ ψ i₁ i₂ => intro θ Δ h η hη; exact or_congr (i₁ h hη) (i₂ h hη)
  | imp φ ψ i₁ i₂ => intro θ Δ h η hη; exact imp_congr (i₁ h hη) (i₂ h hη)
  | @allAt Γ i hi T φ ih =>
      intro θ Δ h η hη
      simp only [WFF.subst, sat, Subst.env_world]
      rw [show η.world (Γ.node i) = η.world (Δ.node i) from congrArg η.world (h.node hi)]
      exact forall_congr' fun x => (ih (h.bindAt hi T) (hη.bindAt i x)).trans
        (sat_agree φ (Subst.env_setAt h i η T _))
  | @exAt Γ i hi T φ ih =>
      intro θ Δ h η hη
      simp only [WFF.subst, sat, Subst.env_world]
      rw [show η.world (Γ.node i) = η.world (Δ.node i) from congrArg η.world (h.node hi)]
      exact exists_congr fun x => (ih (h.bindAt hi T) (hη.bindAt i x)).trans
        (sat_agree φ (Subst.env_setAt h i η T _))
  | @box Γ φ ih =>
      intro θ Δ h η hη
      simp only [WFF.subst, sat, Subst.env_world]
      rw [show η.world Γ.focus = η.world Δ.focus from congrArg η.world h.view.focus]
      exact forall_congr' fun v => imp_congr_right fun hv =>
        (ih h.push (hη.push false hv)).trans (sat_agree φ (Subst.env_push h.view η false v))
  | optx y hy φ ih =>
      intro θ Δ h η hη
      obtain ⟨X, hX⟩ := id hy
      have e : ((θ.env η).get y).isSome ↔ (η.get (θ.at y).wIdx).isSome := by
        rw [Subst.env_get_wit hM h.view.ok hη hX.2]
        exact SubE.val_isSome hM hη (h.view.ok.fitsW hX.2)
      simp only [WFF.subst, sat]
      rw [e]
      exact and_congr_right fun hs => ih _ (hη.openW (h.view.wit hy) hs)
  | up hh φ ih => intro θ Δ h η hη; exact ih _ hη

end

end V13
