import QML.QML_v14_SemFits

/-!
# QML v14 — the substitution lemma

As V13's `QML_v13_SatSubst`.  A substitution `θ` into a target environment `η` induces a source
environment (`Subst.env`): the same worlds, and each root's object the value of its entry in `η`
(`SubE.val`: a term entry's value in the environment pulled back along its map).  Then, in a full
model (`Model.Full`):

* ⭐`Subst.env_get`: the induced environment computes every typed address as its entry's value
  (modal β: a step into `nutm t` is `t` with its new branch sent to the step's end);
* ⭐`Subst.env_semTy`: a well-formed type means in the induced environment what its substitution
  means in `η` (new in V14: types mention possible contents, and `◇⁰_y B ↦ ◇⁰_{θ.wit y} B`);
* ⭐`Term.interp_subst`: a substituted term's value is the term's value in the induced environment;
* ⭐`sat_subst`: a substituted formula holds in `η` iff the formula holds in the induced one.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

noncomputable section

open SubE (posOf)

/-! ## Values of entries -/

/-- ⭐**The object an entry stands for**: an address's object, or a term's value in the environment
    pulled back along its map; a content read through a term only where it is present. -/
def SubE.val (η : Env M) : SubE σ → Option M.frame.Obj
  | .ren w => η.get η.ρ₀ w
  | .tm _ _ t f ν => Term.interp (η.pull (posOf f) ν) t
  | .body z _ _ t f ν =>
      if (η.get η.ρ₀ z).isSome then Term.interp (η.pull (posOf f) ν) t else none
  | .hide => none

/-- ⭐**The source environment a substitution induces.** -/
def Subst.env (θ : Subst σ) (η : Env M) : Env M := ⟨η.world, fun r => SubE.val η (θ.root r)⟩

theorem Subst.env_world (θ : Subst σ) (η : Env M) : (θ.env η).world = η.world := rfl

/-! ## Agreement, typing and presence, for entries -/

theorem Env.Agree.pull {L L₀ : Tree} {η η' : Env M} (h : Env.Agree L η η') {ρ : Pos → Pos}
    {ν : Root → Name} (hm : Tree.Moves ρ L₀ L ν) : Env.Agree L₀ (η.pull ρ ν) (η'.pull ρ ν) :=
  ⟨fun _ hp => h.world _ (hm.has hp), fun _ hr => h.root _ (hr.elim fun _ hT => ⟨_, hm.entry hT⟩)⟩

/-- ⭐**Entries that fit a tree are read off it.** -/
theorem SubE.val_agree {L : Tree} {bd : ℕ} (hg : L.Good bd) {η η' : Env M}
    (h : Env.Agree L η η') {e : SubE σ} {p : Pos} {T : Ty} (he : e.Fits L p T ∨ e.FitsW L p T) :
    SubE.val η e = SubE.val η' e := by
  cases e with
  | ren w =>
      simp only [SubE.val]
      rcases he with ⟨-, hw⟩ | ⟨-, hw⟩
      · exact h.get (hg.ref hw).1
      · exact h.get (hg.wit' hw).1
  | tm V U t f ν =>
      rcases he with he | he
      · exact Term.interp_agree t (h.pull he.moves)
      · exact he.elim
  | body z V U t f ν =>
      simp only [SubE.val]
      rcases he with ⟨he, ⟨Z, hZ⟩, -⟩ | ⟨-, ⟨Z, hZ⟩, he⟩
      · rw [h.get (hg.wit' hZ).1, Term.interp_agree t (h.pull he.moves)]
      · rw [h.get (hg.wit' hZ).1, Term.interp_agree t ((h.openW z).pull he.moves)]
  | hide => rfl

/-- A term entry's value has the moved type's meaning where it lands. -/
theorem SubE.TmFits.interp (hM : M.Full) {η : Env M} {L : Tree} (hη : η.Fits L) {p : Pos}
    {V : View} {U T : Ty} (t : Term σ V U) {f : Pos → WRef} {ν : Root → Name}
    (h : SubE.TmFits L p V U f ν T) :
    ∃ x : M.frame.Dom (η.world p) (η.sem (η.world p) T),
      Term.interp (η.pull (posOf f) ν) t = some ⟨_, _, x⟩ := by
  obtain ⟨x, hx⟩ := Term.interp_some hM t (hη.pull V.good h.moves)
  have hw : (η.pull (posOf f) ν).world V.focus = η.world p := by
    change η.world (posOf f V.focus) = _
    rw [← h.focus]
  have hs : (η.pull (posOf f) ν).sem (η.world p) U = η.sem (η.world p) T := by
    rw [← h.ty]
    exact ((η.along_pull (posOf f) ν V.tree.Has V.tree.HasRoot).sem0 (Term.suppTy t)).symm
  obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq (S' := η.sem (η.world p) T) hw (by rw [hw]; exact hs) x
  exact ⟨x', hx.trans (congrArg some hx')⟩

/-- ⭐**A value entry's value has its type**, in a full model. -/
theorem SubE.val_typed (hM : M.Full) {η : Env M} {L : Tree} (hη : η.Fits L) {e : SubE σ}
    {p : Pos} {T : Ty} (he : e.Fits L p T) :
    ∃ x : M.frame.Dom (η.world p) (η.sem (η.world p) T), SubE.val η e = some ⟨_, _, x⟩ := by
  cases e with
  | ren w =>
      obtain ⟨hp, hw⟩ := he
      obtain ⟨x, hx⟩ := hη.get w T hw
      have e : η.wsem η.ρ₀ w.pos = η.world p := by rw [hp]; rfl
      obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq (S' := η.sem (η.world p) T) e (by rw [e]) x
      exact ⟨x', hx.trans (congrArg some hx')⟩
  | tm V U t f ν => exact SubE.TmFits.interp hM hη t he
  | body z V U t f ν =>
      simp only [SubE.val, if_pos (hη.opened z he.2.2)]
      exact SubE.TmFits.interp hM hη t he.1
  | hide => exact he.elim

/-- ⭐**A content entry has a value just when its content is present.** -/
theorem SubE.val_isSome (hM : M.Full) {η : Env M} {L : Tree} (hη : η.Fits L) {e : SubE σ}
    {p : Pos} {X : Ty} (he : e.FitsW L p X) :
    (SubE.val η e).isSome = (η.get η.ρ₀ e.wIdx).isSome := by
  cases e with
  | ren z => rfl
  | body z V U t f ν =>
      obtain ⟨-, -, h⟩ := he
      simp only [SubE.val, SubE.wIdx]
      split_ifs with hs
      · obtain ⟨x, hx⟩ := SubE.TmFits.interp hM (hη.openW hs) t h
        rw [hx, hs]
        rfl
      · exact (Bool.eq_false_iff.mpr hs).symm
  | tm _ _ _ _ _ => exact he.elim
  | hide => exact he.elim

/-- A variable's substitute has the entry's value. -/
theorem SubE.toTerm_val {η : Env M} {W : View} {e : SubE σ} (hη : η.Fits W.tree)
    (he : e.Fits W.tree W.focus .base) : Term.interp η (e.toTerm he) = SubE.val η e := by
  cases e with
  | ren w => rfl
  | tm V U t f ν =>
      simp only [SubE.toTerm, SubE.val]
      rw [Term.interp_cast]
      exact Term.interp_move ⟨he.focus, he.moves⟩ (η.along_pull _ _ _ _) t
  | body z V U t f ν =>
      simp only [SubE.toTerm, SubE.val, if_pos (hη.opened z he.2.2)]
      rw [Term.interp_cast]
      exact Term.interp_move ⟨he.1.focus, he.1.moves⟩ (η.along_pull _ _ _ _) t
  | hide => exact he.elim

/-! ## Modal β in values -/

/-- A term's new branch, sent to the end of a move. -/
theorem Env.pull_upd (V : View) (η : Env M) (ρ : Pos → Pos) (ν : Root → Name) (f : Bool)
    (l : Pos) :
    Env.Agree (V.tree.add V.c f) (η.pull (upd ρ V.c l) ν) ((η.pull ρ ν).push V.c (η.world l)) := by
  refine ⟨fun p _ => ?_, fun r hr => ?_⟩
  · simp only [Env.pull, Env.push]
    by_cases e : p = V.c
    · rw [if_pos e, e, upd_self]
    · rw [if_neg e, upd_ne e]
  · have hn : r.pos ≠ V.c := fun e =>
      V.not_has_bd V.focus (by have := (Tree.hasRoot_add hr).has; rw [e] at this; exact this)
    simp only [Env.pull, Env.push]
    rw [upd_ne hn, if_neg hn]

variable (hM : M.Full) {η : Env M} {L : Tree} (hη : η.Fits L) {p : Pos}
include hM hη

omit hM in
/-- A content entry that fits a value is read as its term. -/
theorem SubE.val_body {z : Addr} {V : View} {U : Ty} {t : Term σ V U} {f : Pos → WRef}
    {ν : Root → Name} {T : Ty} (he : (SubE.body z V U t f ν).Fits L p T) :
    SubE.val η (.body z V U t f ν) = Term.interp (η.pull (posOf f) ν) t :=
  if_pos (hη.opened z he.2.2)

theorem SubE.val_fst {e : SubE σ} {A B : Ty} (he : e.Fits L p (.prod A B)) :
    SubE.val η (e.proj .fst) = (SubE.val η e).bind fun o => M.stepObj (η.wsem η.ρ₀) o .fst := by
  have key : ∀ {V : View} {U : Ty} (t : Term σ V U) {f : Pos → WRef} {ν : Root → Name},
      SubE.TmFits L p V U f ν (.prod A B) →
      SubE.val η (SubE.projTm V f ν U t .fst) =
        (Term.interp (η.pull (posOf f) ν) t).bind fun o => M.stepObj (η.wsem η.ρ₀) o .fst := by
    intro V U t f ν h
    cases t
    case pair a b =>
      obtain ⟨xa, ha⟩ := Term.interp_some hM a (hη.pull V.good h.moves)
      obtain ⟨xb, hb⟩ := Term.interp_some hM b (hη.pull V.good h.moves)
      simp only [SubE.projTm, SubE.val, Term.interp, ha, hb, Option.bind_some, Frame.Obj.pair,
        Frame.Obj.as_self, Option.map_some]
      rfl
    all_goals exact absurd h.ty (fun e => by cases e)
  cases e with
  | ren w => rfl
  | tm V U t f ν => exact key t he
  | body z V U t f ν => rw [SubE.val_body hη he]; exact key t he.1
  | hide => exact he.elim

theorem SubE.val_snd {e : SubE σ} {A B : Ty} (he : e.Fits L p (.prod A B)) :
    SubE.val η (e.proj .snd) = (SubE.val η e).bind fun o => M.stepObj (η.wsem η.ρ₀) o .snd := by
  have key : ∀ {V : View} {U : Ty} (t : Term σ V U) {f : Pos → WRef} {ν : Root → Name},
      SubE.TmFits L p V U f ν (.prod A B) →
      SubE.val η (SubE.projTm V f ν U t .snd) =
        (Term.interp (η.pull (posOf f) ν) t).bind fun o => M.stepObj (η.wsem η.ρ₀) o .snd := by
    intro V U t f ν h
    cases t
    case pair a b =>
      obtain ⟨xa, ha⟩ := Term.interp_some hM a (hη.pull V.good h.moves)
      obtain ⟨xb, hb⟩ := Term.interp_some hM b (hη.pull V.good h.moves)
      simp only [SubE.projTm, SubE.val, Term.interp, ha, hb, Option.bind_some, Frame.Obj.pair,
        Frame.Obj.as_self, Option.map_some]
      rfl
    all_goals exact absurd h.ty (fun e => by cases e)
  cases e with
  | ren w => rfl
  | tm V U t f ν => exact key t he
  | body z V U t f ν => rw [SubE.val_body hη he]; exact key t he.1
  | hide => exact he.elim

/-- ⭐**A `ν`-object's value, one move away**, by modal β. -/
theorem SubE.val_app {e : SubE σ} {B : Ty} (he : e.Fits L p (.nu B)) {l : Pos}
    (ha : L.Arrow p l) :
    SubE.val η (e.proj (.app (.free l))) =
      (SubE.val η e).bind fun o => M.stepObj (η.wsem η.ρ₀) o (.app (.free l)) := by
  have key : ∀ {V : View} {U : Ty} (t : Term σ V U) {f : Pos → WRef} {ν : Root → Name},
      SubE.TmFits L p V U f ν (.nu B) →
      SubE.val η (SubE.projTm V f ν U t (.app (.free l))) =
        (Term.interp (η.pull (posOf f) ν) t).bind
          fun o => M.stepObj (η.wsem η.ρ₀) o (.app (.free l)) := by
    intro V U t f ν h
    cases t
    case nutm B₀ t =>
      have hR : M.frame.R ((η.pull (posOf f) ν).world V.focus) (η.world l) := by
        change M.frame.R (η.world (posOf f V.focus)) _
        rw [← h.focus]
        exact hη.arrow ha
      obtain ⟨n', hn'⟩ := Term.interp_some hM (Term.nutm t) (hη.pull V.good h.moves)
      have hb := hn'
      simp only [Term.interp] at hb
      obtain ⟨n, hno, hspec⟩ := Model.nuVal_some hb
      simp only [SubE.projTm, SubE.val]
      rw [SubE.posOf_updW, hn', hno, Option.bind_some,
        M.stepObj_app (η.wsem η.ρ₀) n (.free l) hR]
      exact (Term.interp_agree t (Env.pull_upd V η (posOf f) ν true l)).trans (hspec _ hR)
    all_goals exact absurd h.ty (fun e => by cases e)
  cases e with
  | ren w => rfl
  | tm V U t f ν => exact key t he
  | body z V U t f ν => rw [SubE.val_body hη he]; exact key t he.1
  | hide => exact he.elim

omit hM in
/-- An `@` object's value. -/
theorem SubE.val_at {e : SubE σ} {t : Pos} {A : Ty} (he : e.Fits L p (.at (.free t) A)) :
    SubE.val η (e.proj (.at (.free t))) =
      (SubE.val η e).bind fun o => M.stepObj (η.wsem η.ρ₀) o (.at (.free t)) := by
  have key : ∀ {V : View} {U : Ty} (u : Term σ V U) {f : Pos → WRef} {ν : Root → Name},
      SubE.TmFits L p V U f ν (.at (.free t) A) →
      SubE.val η (SubE.projTm V f ν U u (.at (.free t))) =
        (Term.interp (η.pull (posOf f) ν) u).bind
          fun o => M.stepObj (η.wsem η.ρ₀) o (.at (.free t)) := by
    intro V U u f ν h
    cases u
    case atm t₀ ha₀ u =>
      simp only [SubE.projTm, SubE.val, Term.interp]
      cases Term.interp _ u <;> rfl
    all_goals exact absurd h.ty (fun e => by cases e)
  cases e with
  | ren w => rfl
  | tm V U u f ν => exact key u he
  | body z V U u f ν => rw [SubE.val_body hη he]; exact key u he.1
  | hide => exact he.elim

omit hM in
/-- A `◇⁰` object's value, where the content is opened. -/
theorem SubE.val_opn {e : SubE σ} {y : Addr} {B : Ty} (he : e.Fits L p (.opn y B))
    (ho : L.Opened y) :
    SubE.val η (e.proj .opn) = (SubE.val η e).bind fun o => M.stepObj (η.wsem η.ρ₀) o .opn := by
  have key : ∀ {V : View} {U : Ty} (u : Term σ V U) {f : Pos → WRef} {ν : Root → Name},
      SubE.TmFits L p V U f ν (.opn y B) →
      SubE.val η (SubE.projTm V f ν U u .opn) =
        (Term.interp (η.pull (posOf f) ν) u).bind fun o => M.stepObj (η.wsem η.ρ₀) o .opn := by
    intro V U u f ν h
    cases u
    case opm y₀ hy _ u =>
      have hP : ((η.pull (posOf f) ν).get (η.pull (posOf f) ν).ρ₀ y₀).isSome = true := by
        obtain ⟨X, hX⟩ := hy
        rw [← (η.along_pull (posOf f) ν V.tree.Has V.tree.HasRoot).get0 (b' := η.ρ₀)
          (V.good.wit' hX).1, (Ty.opn.inj h.ty).1]
        exact hη.opened y ho
      simp only [SubE.projTm, SubE.val, Term.interp]
      cases Term.interp _ u with
      | none => rfl
      | some o =>
          simp only [Option.bind_some, dif_pos hP]
          rfl
    all_goals exact absurd h.ty (fun e => by cases e)
  cases e with
  | ren w => rfl
  | tm V U u f ν => exact key u he
  | body z V U u f ν => rw [SubE.val_body hη he]; exact key u he.1
  | hide => exact he.elim

/-- ⭐**A possible object's content, one move away**, by modal β. -/
theorem SubE.val_dia {e : SubE σ} {A : Ty} (he : e.Fits L p (.dia A)) {l : Pos}
    (ha : L.Arrow p l) :
    SubE.val η (e.proj (.dia (.free l))) =
      (SubE.val η e).bind fun o => M.stepObj (η.wsem η.ρ₀) o (.dia (.free l)) := by
  have key : ∀ {V : View} {U : Ty} (t : Term σ V U) {f : Pos → WRef} {ν : Root → Name},
      SubE.TmFits L p V U f ν (.dia A) →
      SubE.val η (SubE.projTm V f ν U t (.dia (.free l))) =
        (Term.interp (η.pull (posOf f) ν) t).bind
          fun o => M.stepObj (η.wsem η.ρ₀) o (.dia (.free l)) := by
    intro V U t f ν h
    cases t
    case diatm A₀ x hx hA u =>
      have hR : M.frame.R ((η.pull (posOf f) ν).world V.focus) (η.world l) := by
        change M.frame.R (η.world (posOf f V.focus)) _
        rw [← h.focus]
        exact hη.arrow ha
      obtain ⟨q', hq'⟩ := Term.interp_some hM (Term.diatm x hx hA u) (hη.pull V.good h.moves)
      have hq := hq'
      simp only [Term.interp] at hq
      obtain ⟨q, hqo, hext, hspec⟩ := Model.diaVal_some hq
      obtain ⟨X, hxp, hxr⟩ := hx
      have hs := (V.good.ref hxr).1
      have hxm : x.mapW f ν = x.move (posOf f) ν := by
        rw [← Addr.mapW_free]
        exact Addr.mapW_congr (fun q hq => h.free q hq) (fun r hr => hr.has) hs
      have hold : ∀ q, V.tree.Has q → upd (posOf f) V.c l q = posOf f q := fun q hq =>
        upd_ne fun e => V.not_has_bd V.focus (by have h := hq; rw [e] at h; exact h)
      have hc : (V.contC x).move (upd (posOf f) V.c l) ν =
          (x.mapW f ν).step (.dia (.free l)) := by
        simp only [Addr.move, Step.move, WRef.move, upd_self]
        rw [hxm, Addr.move_congr (ρ' := posOf f) (ν' := ν) (fun q hq => hold q hq)
          (fun r hr => ⟨hold _ hr.has, rfl⟩) hs]
      have ag := Env.pull_upd V η (posOf f) ν true l
      have hsc := (V.child.good.wit' (View.wit_contC ⟨hxp, hxr⟩)).1
      have hg : η.get η.ρ₀ ((x.mapW f ν).step (.dia (.free l))) =
          ((η.pull (posOf f) ν).push V.c (η.world l)).get
            ((η.pull (posOf f) ν).push V.c (η.world l)).ρ₀ (V.contC x) := by
        rw [← hc, (η.along_pull (upd (posOf f) V.c l) ν V.child.tree.Has
          V.child.tree.HasRoot).get0 hsc]
        exact ag.get hsc
      simp only [SubE.projTm, SubE.val]
      rw [SubE.posOf_updW, hq', hqo, Option.bind_some]
      by_cases hp : M.ext q (η.world l)
      · rw [M.stepObj_dia (η.wsem η.ρ₀) q (.free l) hp,
          if_pos (by rw [hg]; exact ((hext _).mp hp).2)]
        exact (Term.interp_agree u (ag.openW (V.contC x))).trans (hspec _ hp)
      · rw [M.stepObj_dia_neg (η.wsem η.ρ₀) q (.free l) hp, if_neg]
        intro hs'
        rw [hg] at hs'
        exact hp ((hext _).mpr ⟨hR, hs'⟩)
    all_goals exact absurd h.ty (fun e => by cases e)
  cases e with
  | ren w => rfl
  | tm V U t f ν => exact key t he
  | body z V U t f ν => rw [SubE.val_body hη he]; exact key t he.1
  | hide => exact he.elim

/-! ## The induced environment -/

variable {θ : Subst σ} {L₀ : Tree} {bd₀ bd : ℕ} (hθ : θ.Ok L₀ L) (hg₀ : L₀.Good bd₀)
  (hg : L.Good bd)
include hθ hg₀ hg

theorem Subst.env_get_dia {u : Addr} {A : Ty} (hu : L₀.Ref u (.dia A)) {l : Pos}
    (ha : L₀.ArrowW u.pos (.free l))
    (ih : (θ.env η).get (θ.env η).ρ₀ u = SubE.val η (θ.at u)) :
    (θ.env η).get (θ.env η).ρ₀ (u.step (.dia (.free l))) =
      SubE.val η (θ.at (u.step (.dia (.free l)))) := by
  have hf := hθ.fits hg₀ hg hu
  simp only [Env.get]
  rw [ih]
  cases hp : u.pos with
  | free q =>
      rw [hp] at ha hf
      exact (SubE.val_dia hM hη hf (hθ.sk.arrow ha)).symm
  | bnd _ => rw [hp] at ha; exact ha.elim

/-- ⭐**The induced environment computes every typed address as its entry's value.** -/
theorem Subst.env_get : ∀ {v : Addr} {T : Ty}, L₀.Ref v T →
    (θ.env η).get (θ.env η).ρ₀ v = SubE.val η (θ.at v)
  | .root _, _, _ => rfl
  | .step u .fst, _, ⟨_, hu⟩ => by
      simp only [Env.get]
      rw [Subst.env_get hu]
      exact (SubE.val_fst hM hη (hθ.fits hg₀ hg hu)).symm
  | .step u .snd, _, ⟨_, hu⟩ => by
      simp only [Env.get]
      rw [Subst.env_get hu]
      exact (SubE.val_snd hM hη (hθ.fits hg₀ hg hu)).symm
  | .step u (.app (.free l)), _, ⟨_, hu, ha, _⟩ => by
      have hf := hθ.fits hg₀ hg hu
      simp only [Env.get]
      rw [Subst.env_get hu]
      cases hp : u.pos with
      | free q =>
          rw [hp] at ha hf
          exact (SubE.val_app hM hη hf (hθ.sk.arrow ha)).symm
      | bnd _ => rw [hp] at ha; exact ha.elim
  | .step u (.app (.bnd _)), _, hv => hv.elim
  | .step u (.at w), _, hv => by
      have hw := (hg₀.ref (v := u) hv).2.1
      cases w with
      | free t =>
          simp only [Env.get]
          rw [Subst.env_get (v := u) hv]
          exact (SubE.val_at hη (hθ.fits hg₀ hg (v := u) hv)).symm
      | bnd i => exact absurd hw (Nat.not_lt_zero i)
  | .step u (.dia (.free l)), _, ⟨_, hu, ha, _, _⟩ =>
      Subst.env_get_dia hM hη hθ hg₀ hg hu ha (Subst.env_get hu)
  | .step u (.dia (.bnd _)), _, hv => hv.elim
  | .step u .opn, _, ⟨y, hu, ho⟩ => by
      have hf := hθ.fits hg₀ hg hu
      obtain ⟨X, hX, hfX⟩ := hθ.opened y ho
      have ho' : L.Opened (θ.wit y) := by
        cases y with
        | step y s =>
            cases s
            case dia w => exact SubE.Fits.opened_wIdx hfX
            all_goals exact hX.elim
        | root _ => exact hX.elim
      simp only [Env.get]
      rw [Subst.env_get hu]
      exact (SubE.val_opn hη hf ho').symm

/-- The induced environment computes every possible content as its entry's value. -/
theorem Subst.env_get_wit : ∀ {y : Addr} {X : Ty}, L₀.Wit y X →
    (θ.env η).get (θ.env η).ρ₀ y = SubE.val η (θ.at y)
  | .step _ (.dia (.free _)), _, ⟨_, hu, ha, _⟩ =>
      Subst.env_get_dia hM hη hθ hg₀ hg hu ha (Subst.env_get hM hη hθ hg₀ hg hu)
  | .step _ (.dia (.bnd _)), _, hy => hy.elim
  | .root _, _, hy => hy.elim
  | .step _ .fst, _, hy => hy.elim
  | .step _ .snd, _, hy => hy.elim
  | .step _ (.app _), _, hy => hy.elim
  | .step _ (.at _), _, hy => hy.elim
  | .step _ .opn, _, hy => hy.elim

/-- A possible content of the source is present just when its image is. -/
theorem Subst.env_present {y : Addr} {X : Ty} (hy : L₀.Wit y X) :
    ((θ.env η).get (θ.env η).ρ₀ y).isSome = (η.get η.ρ₀ (θ.wit y)).isSome := by
  rw [Subst.env_get_wit hM hη hθ hg₀ hg hy]
  exact SubE.val_isSome hM hη (hθ.fitsW hg₀ hg hy)

omit hM hη

/-- Environments agreeing on the target induce environments agreeing on the source. -/
theorem Subst.env_agree {η η' : Env M} (h : Env.Agree L η η') :
    Env.Agree L₀ (θ.env η) (θ.env η') :=
  ⟨fun q hq => h.world q (hθ.sk.has q hq),
    fun r ⟨T, hr⟩ => SubE.val_agree hg h (Or.inl (hθ.decl r T hr))⟩

end

/-- A family read at a successor is the body opened at a branch sent there, in any environment
    agreeing on what the body mentions. -/
theorem Env.semTy_cons_inst {η η' : Env M} {L : Tree} (h : Env.Agree L η η') {c : Pos}
    {v w : M.frame.W} (hc : η'.world c = v) {B : Ty} (hB : B.Supp L.Has L.HasRoot 1) :
    η.semTy (Bnd.cons v η.ρ₀) w B = η'.sem w (B.inst 0 c) := by
  rw [η'.sem_inst_zero w B c, hc]
  exact Env.semTy_congr h.world h.root (fun i hi => by
    cases i with
    | zero => rfl
    | succ i => exact absurd hi (by omega)) hB

/-- ⭐**A well-formed type means in the induced environment what its substitution means.**  Under
    `ν` and `◇` the family is compared at each successor through a fresh branch sent there; under
    `◇⁰_y` the bodies are compared where `y` is present, which is where `θ.wit y` is. -/
theorem Subst.env_semTy (hM : M.Full) {θ : Subst σ} {L₀ : Tree} {p : Pos} {T : Ty}
    (hT : L₀.WfTy p T) :
    ∀ {L : Tree} {bd₀ bd : ℕ} {η : Env M}, θ.Ok L₀ L → L₀.Good bd₀ → L.Good bd → η.Fits L →
      L₀.Has p → (θ.env η).sem (η.world p) T = η.sem (η.world p) (T.subst θ) := by
  induction hT with
  | base => intros; rfl
  | unit => intros; rfl
  | prod _ _ ih₁ ih₂ =>
      intro L bd₀ bd η hθ hg₀ hg hη hp
      exact congrArg₂ SemTy.prod (ih₁ hθ hg₀ hg hη hp) (ih₂ hθ hg₀ hg hη hp)
  | @nu L₀ p B hB ih =>
      intro L bd₀ bd η hθ hg₀ hg hη hp
      have hs₀ : B.Supp L₀.Has L₀.HasRoot 1 := (Tree.WfTy.nu hB).supp hg₀ hp
      have hs : (B.subst θ).Supp L.Has L.HasRoot 1 :=
        ((Tree.WfTy.nu hB).subst hθ hg₀ hg hp).supp hg (hθ.sk.has p hp)
      change SemTy.nu _ _ = SemTy.nu _ _
      congr 1
      funext v hv
      have hb₀ : L₀.FreshB (max bd₀ bd) := hg₀.freshB (Nat.le_max_left _ _)
      have hb : L.FreshB (max bd₀ bd) := hg.freshB (Nat.le_max_right _ _)
      have hc₀ : ¬ L₀.Has (max bd₀ bd :: p) := fun h' => hb₀ _ h' List.mem_cons_self
      have hc : ¬ L.Has (max bd₀ bd :: p) := fun h' => hb _ h' List.mem_cons_self
      have hpc : p ≠ max bd₀ bd :: p := fun e => hc₀ (e ▸ hp)
      have ag := Env.Agree.push_self η hc v
      have hη' := hη.pushB hg (hθ.sk.has p hp) hb false hv
      have hw : (η.push (max bd₀ bd :: p) v).world p = η.world p := if_neg hpc
      have hcv : (η.push (max bd₀ bd :: p) v).world (max bd₀ bd :: p) = v := if_pos rfl
      have ih' := ih _ hb₀ false (hθ.add hc₀ hc false) (hg₀.addB hp (Nat.le_max_left _ _) false)
        (hg.addF (hθ.sk.has p hp) hb false) hη' ((Tree.le_add hc₀ false).sk.has _ hp)
      rw [hw, Ty.subst_inst (fun r hr => hθ.clean hg r hr) 0 _ hs₀] at ih'
      rw [Env.semTy_cons_inst (Subst.env_agree hθ hg₀ hg ag) hcv hs₀,
        Env.semTy_cons_inst ag hcv hs]
      exact ih'
  | «at» ha _ ih =>
      intro L bd₀ bd η hθ hg₀ hg hη _
      exact congrArg (SemTy.at _) (ih hθ hg₀ hg hη (Tree.Arrow.has ha).2)
  | @opn L₀ p y X B hy _ ih =>
      intro L bd₀ bd η hθ hg₀ hg hη hp
      have hP := Subst.env_present hM hη hθ hg₀ hg hy
      refine SemTy.opn_congr (by rw [hP]) fun h _ => ?_
      rw [hP] at h
      exact ih (hθ.openW hg₀ hg ⟨X, hy⟩) (hg₀.openW ⟨X, hy⟩) (hg.openW ((hθ.fitsW hg₀ hg hy).wit.2))
        (hη.openW h) ((Tree.le_openW L₀ y).sk.has _ hp)
  | @dia L₀ p A hA ih =>
      intro L bd₀ bd η hθ hg₀ hg hη hp
      have hs₀ : A.Supp L₀.Has L₀.HasRoot 1 := (Tree.WfTy.dia hA).supp hg₀ hp
      have hs : (A.subst θ).Supp L.Has L.HasRoot 1 :=
        ((Tree.WfTy.dia hA).subst hθ hg₀ hg hp).supp hg (hθ.sk.has p hp)
      change SemTy.dia _ _ = SemTy.dia _ _
      congr 1
      funext v hv
      have hb₀ : L₀.FreshB (max bd₀ bd) := hg₀.freshB (Nat.le_max_left _ _)
      have hb : L.FreshB (max bd₀ bd) := hg.freshB (Nat.le_max_right _ _)
      have hc₀ : ¬ L₀.Has (max bd₀ bd :: p) := fun h' => hb₀ _ h' List.mem_cons_self
      have hc : ¬ L.Has (max bd₀ bd :: p) := fun h' => hb _ h' List.mem_cons_self
      have ag := Env.Agree.push_self η hc v
      have hη' := hη.pushB hg (hθ.sk.has p hp) hb false hv
      have hcv : (η.push (max bd₀ bd :: p) v).world (max bd₀ bd :: p) = v := if_pos rfl
      have ih' := ih _ hb₀ false (hθ.add hc₀ hc false) (hg₀.addB hp (Nat.le_max_left _ _) false)
        (hg.addF (hθ.sk.has p hp) hb false) hη' ⟨Layer.new false, if_pos rfl⟩
      rw [hcv, Ty.subst_inst (fun r hr => hθ.clean hg r hr) 0 _ hs₀] at ih'
      rw [Env.semTy_cons_inst (Subst.env_agree hθ hg₀ hg ag) hcv hs₀,
        Env.semTy_cons_inst ag hcv hs]
      exact ih'

/-- ⭐**The induced environment fits the source.** -/
theorem Subst.env_fits (hM : M.Full) {θ : Subst σ} {L₀ L : Tree} {bd₀ bd : ℕ} {η : Env M}
    (hθ : θ.Ok L₀ L) (hg₀ : L₀.Good bd₀) (hg : L.Good bd) (hη : η.Fits L) :
    (θ.env η).Fits L₀ where
  up p b hp hb := hη.arrow (hθ.sk.arrow (.up hp hb))
  decl r T hr := by
    obtain ⟨x, hx⟩ := SubE.val_typed hM hη (hθ.decl r T hr)
    have e := Subst.env_semTy hM (hg₀.wf r T hr) hθ hg₀ hg hη (Tree.HasRoot.has ⟨T, hr⟩)
    obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq (S' := (θ.env η).sem ((θ.env η).world r.pos) T) rfl
      e.symm x
    exact ⟨x', hx.trans (congrArg some hx')⟩
  opened y hy := by
    obtain ⟨X, hX, hf⟩ := hθ.opened y hy
    rw [Subst.env_get hM hη hθ hg₀ hg (hX.ref hy)]
    obtain ⟨x, hx⟩ := SubE.val_typed hM hη hf
    rw [hx]
    rfl

/-! ## Into new branches and under binders -/

/-- ⭐**Into a new branch**: substituting, then pushing, is pushing, then substituting. -/
theorem Subst.env_push {θ : Subst σ} {L₀ L : Tree} (hθ : θ.Ok L₀ L) {bd : ℕ} (hg : L.Good bd)
    {c : Pos} (hc₀ : ¬ L₀.Has c) (hc : ¬ L.Has c) (η : Env M) (f : Bool) (v : M.frame.W) :
    Env.Agree (L₀.add c f) (θ.env (η.push c v)) ((θ.env η).push c v) := by
  have ag := Env.Agree.push_self η hc v
  refine ⟨fun _ _ => rfl, fun r hr => ?_⟩
  obtain ⟨T, hT⟩ := Tree.hasRoot_add hr
  change SubE.val (η.push c v) (θ.root r) = if r.pos = c then none else SubE.val η (θ.root r)
  rw [if_neg fun (e : r.pos = c) => hc₀ (e ▸ Tree.HasRoot.has ⟨T, hT⟩)]
  exact (SubE.val_agree hg ag (Or.inl (hθ.decl r T hT))).symm

/-- Into a term's own new branch. -/
theorem Subst.On.env_push {θ : Subst σ} {V W : View} (h : θ.On V W) (η : Env M) (f : Bool)
    (v : M.frame.W) :
    Env.Agree (V.tree.add V.c f) (θ.env (η.push W.c v)) ((θ.env η).push V.c v) := by
  rw [h.c]
  exact Subst.env_push h.ok W.good (V.not_has_bd _) h.not_has_c η f v

/-- ⭐**Under a binder**: the slot's object in both. -/
theorem Subst.env_set {θ : Subst σ} {Γ Δ : Ctx} (h : θ.OnC Γ Δ) (η : Env M) (T : Ty)
    (hT : Γ.toView.WfTy T) (o : M.frame.Obj) :
    Env.Agree (Γ.bind T hT).tree ((θ.under Γ.focus Γ.sd Δ.sd).env (η.set ⟨Δ.focus, .bnd Δ.sd⟩ o))
      ((θ.env η).set ⟨Γ.focus, .bnd Γ.sd⟩ o) := by
  have ag := Env.Agree.set_slot (Γ := Δ) η o
  refine ⟨fun _ _ => rfl, fun r hr => ?_⟩
  by_cases e : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · subst e
    have e₁ : ((θ.env η).set ⟨Γ.focus, .bnd Γ.sd⟩ o).root ⟨Γ.focus, .bnd Γ.sd⟩ = some o :=
      if_pos rfl
    have e₂ : ((θ.under Γ.focus Γ.sd Δ.sd).env (η.set ⟨Δ.focus, .bnd Δ.sd⟩ o)).root
        ⟨Γ.focus, .bnd Γ.sd⟩ = some o := by
      change SubE.val _ ((θ.set _ _).root _) = _
      rw [Subst.set_self]
      change (if (⟨Γ.focus, .bnd Δ.sd⟩ : Root) = ⟨Δ.focus, .bnd Δ.sd⟩ then some o
        else η.root ⟨Γ.focus, .bnd Δ.sd⟩) = some o
      rw [if_pos (by rw [h.view.focus])]
    rw [e₁, e₂]
  · obtain ⟨U, hU⟩ := (Ctx.hasRoot_bind hr).resolve_left e
    have e₁ : ((θ.env η).set ⟨Γ.focus, .bnd Γ.sd⟩ o).root r = SubE.val η (θ.root r) := if_neg e
    have e₂ : ((θ.under Γ.focus Γ.sd Δ.sd).env (η.set ⟨Δ.focus, .bnd Δ.sd⟩ o)).root r =
        SubE.val (η.set ⟨Δ.focus, .bnd Δ.sd⟩ o) (θ.root r) :=
      congrArg (SubE.val _) (Subst.set_ne e)
    rw [e₁, e₂]
    exact (SubE.val_agree Δ.good ag (Or.inl (h.view.ok.decl r U hU))).symm

/-! ## Terms and formulas -/

/-- A `ν`-object's value, its family given pointwise. -/
theorem Model.nuVal_congr' {w : M.frame.W} {G G' : M.Fam w} (hG : ∀ v hv, G v hv = G' v hv)
    {I I' : M.frame.W → Option M.frame.Obj} (hI : ∀ v, M.frame.R w v → I v = I' v) :
    M.nuVal w G I = M.nuVal w G' I' := by
  obtain rfl : G = G' := funext fun v => funext (hG v)
  exact Model.nuVal_congr hI

/-- A possible object's value, its family given pointwise. -/
theorem Model.diaVal_congr' {w : M.frame.W} {G G' : M.Fam w} (hG : ∀ v hv, G v hv = G' v hv)
    {E E' : M.frame.W → Prop} (hE : ∀ v, M.frame.R w v → (E v ↔ E' v))
    {I I' : M.frame.W → Option M.frame.Obj} (hI : ∀ v, M.frame.R w v → E v → I v = I' v) :
    M.diaVal w G E I = M.diaVal w G' E' I' := by
  obtain rfl : G = G' := funext fun v => funext (hG v)
  exact Model.diaVal_congr hE hI

/-- An object of a `◇⁰` type is the same object under an equal presence. -/
theorem Frame.Obj.opn_eq {F : Frame.{u} σ} {P Q : Prop} (e : P = Q) (hp : P) (hq : Q) (w : F.W)
    (S : SemTy F.W F.R) (x : F.Dom w S) :
    (⟨w, .opn P fun _ => S, (⟨hp, x⟩ : (_ : P) ×' F.Dom w S)⟩ : F.Obj) =
      ⟨w, .opn Q fun _ => S, (⟨hq, x⟩ : (_ : Q) ×' F.Dom w S)⟩ := by
  subst e
  rfl

/-- An address supported by a tree reads the same under any bound worlds. -/
theorem Env.get_bnd {η : Env M} {L : Tree} {a : Addr} (ha : L.SuppAddr a) (ρ ρ' : ℕ → M.frame.W) :
    η.get ρ a = η.get ρ' a :=
  Env.get_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => absurd h (Nat.not_lt_zero _)) ha

mutual
  theorem Func.interp_subst (hM : M.Full) {θ : Subst σ} {V W : View} (h : θ.On V W) {η : Env M}
      (hη : η.Fits W.tree) :
      ∀ {n : ℕ} (g : Func σ V n), Func.interp η (Func.subst h g) = Func.interp (θ.env η) g
    | _, .F f => by
        simp only [Func.subst, Func.interp]
        rw [Subst.env_world, h.focus]
    | _, .eval g t => by
        simp only [Func.subst, Func.interp, Func.interp_subst hM h hη g,
          Term.interp_subst hM h hη t]

  /-- ⭐**A substituted term's value** is the term's value in the induced environment. -/
  theorem Term.interp_subst (hM : M.Full) {θ : Subst σ} {V W : View} (h : θ.On V W) {η : Env M}
      (hη : η.Fits W.tree) :
      ∀ {T : Ty} (t : Term σ V T), Term.interp η (Term.subst h t) = Term.interp (θ.env η) t
    | _, .var v hv =>
        (SubE.toTerm_val hη (h.fits hv)).trans (Subst.env_get hM hη h.ok V.good W.good hv.2).symm
    | _, .func f => by simp only [Term.subst, Term.interp, Func.interp_subst hM h hη f]
    | _, .unit => by
        simp only [Term.subst, Term.interp]
        rw [Subst.env_world, h.focus]
    | _, .pair s t => by
        simp only [Term.subst, Term.interp, Term.interp_subst hM h hη s,
          Term.interp_subst hM h hη t]
    | _, .nutm (B := B) t => by
        have hsB := Term.suppTy t
        have hw : (θ.env η).world V.focus = η.world W.focus := by rw [h.focus]; rfl
        simp only [Term.subst]
        rw [Term.interp_cast]
        simp only [Term.interp]
        rw [hw]
        refine Model.nuVal_congr' (fun v hv => ?_) (fun v hv => ?_)
        · have hη₁ : (η.push W.c v).Fits W.child.tree := hη.push W.good W.here true hv
          have pW : Env.Agree W.tree η (η.push W.c v) :=
            Env.Agree.push_self η (W.not_has_bd W.focus) v
          have pV : Env.Agree V.tree (θ.env η) ((θ.env η).push V.c v) :=
            Env.Agree.push_self (θ.env η) (V.not_has_bd V.focus) v
          have hcW : (η.push W.c v).world W.c = v := if_pos rfl
          have hcV : ((θ.env η).push V.c v).world V.c = v := if_pos rfl
          have hw₁ : (η.push W.c v).world V.child.focus = η.world W.focus := by
            change (if V.focus = W.c then v else η.world V.focus) = _
            rw [if_neg fun e => V.ne_newAt V.here V.focus (e.trans h.c), h.focus]
          rw [Env.semTy_cons_inst pW hcW
              (Tree.suppTy_abst_add (f := true) (Term.suppTy (Term.subst h.child t))),
            Ty.inst_abst, Env.semTy_cons_inst pV hcV (Tree.suppTy_abst_add (f := true) hsB),
            Ty.inst_abst, ← (h.env_push η true v).sem hsB]
          have e := Subst.env_semTy hM (Term.wfTy t) h.child.ok V.child.good W.child.good hη₁
            V.child.here
          rw [hw₁] at e
          exact e.symm
        · have hη₁ : (η.push W.c v).Fits W.child.tree := hη.push W.good W.here true hv
          rw [Term.interp_subst hM h.child hη₁ t]
          exact Term.interp_agree t (h.env_push η true v)
    | _, .atm t ha u => by
        simp only [Term.subst, Term.interp]
        rw [Term.interp_subst hM (h.at t ha.has.2 rfl (h.arrow ha).has.2) hη u, Subst.env_world,
          h.focus]
    | _, .opm y hy _ u => by
        obtain ⟨X, hX⟩ := id hy
        have hP := Subst.env_present hM hη h.ok V.good W.good hX
        simp only [Term.subst, Term.interp]
        by_cases hs : (η.get η.ρ₀ (θ.wit y)).isSome = true
        · rw [Term.interp_subst hM (h.openW y hy rfl (h.wit hy)) (hη.openW hs) u]
          congr 1
          funext o
          rw [dif_pos hs, dif_pos (hP.trans hs)]
          exact congrArg some
            (Frame.Obj.opn_eq (congrArg (· = true) hP).symm hs (hP.trans hs) o.1 o.2.1 o.2.2)
        · have hs' : ¬ ((θ.env η).get (θ.env η).ρ₀ y).isSome = true := by rw [hP]; exact hs
          simp only [dif_neg hs, dif_neg hs', Option.bind_fun_none]
    | _, .diatm (A := A) x hx hA u => by
        obtain ⟨X, hX⟩ := id hx
        have hy : V.child.tree.SuppAddr (V.contC x) := (V.child.good.wit' (View.wit_contC hX)).1
        have hwit : θ.wit (V.contC x) = W.contC (θ.at x).held := by
          have hf := (h.fits hX).held
          change ((θ.at x).proj (.dia (.free V.c))).wIdx = (θ.at x).held.step (.dia (.free W.c))
          rw [hf.2.2, h.c]
        have hfw := h.child.ok.fitsW V.child.good W.child.good (View.wit_contC hX)
        obtain ⟨X', hX'⟩ := hfw.wit.2
        have hy' : W.child.tree.SuppAddr (W.contC (θ.at x).held) := by
          rw [← hwit]; exact (W.child.good.wit' hX').1
        have key : ∀ v, M.frame.R (η.world W.focus) v →
            ((η.push W.c v).get η.ρ₀ (W.contC (θ.at x).held)).isSome =
              (((θ.env η).push V.c v).get (θ.env η).ρ₀ (V.contC x)).isSome := fun v hv => by
          have hη₁ : (η.push W.c v).Fits W.child.tree := hη.push W.good W.here true hv
          have ag := h.env_push η true v
          rw [Env.get_bnd hy' η.ρ₀ (η.push W.c v).ρ₀, ← hwit,
            ← Env.get_congr ag.world ag.root (ρ := (θ.env (η.push W.c v)).ρ₀)
              (fun _ h => absurd h (Nat.not_lt_zero _)) hy,
            Subst.env_get_wit hM hη₁ h.child.ok V.child.good W.child.good (View.wit_contC hX)]
          exact (SubE.val_isSome hM hη₁ hfw).symm
        have hw : (θ.env η).world V.focus = η.world W.focus := by rw [h.focus]; rfl
        simp only [Term.subst]
        rw [Term.interp_cast]
        simp only [Term.interp]
        rw [hw]
        refine Model.diaVal_congr' (fun v hv => ?_) (fun v hv => ?_) (fun v hv hE => ?_)
        · have hη₁ : (η.push W.c v).Fits W.child.tree := hη.push W.good W.here true hv
          have pW : Env.Agree W.tree η (η.push W.c v) :=
            Env.Agree.push_self η (W.not_has_bd W.focus) v
          have pV : Env.Agree V.tree (θ.env η) ((θ.env η).push V.c v) :=
            Env.Agree.push_self (θ.env η) (V.not_has_bd V.focus) v
          have hcW : (η.push W.c v).world W.c = v := if_pos rfl
          have hcV : ((θ.env η).push V.c v).world V.c = v := if_pos rfl
          have hV : (η.push W.c v).world V.c = v := if_pos h.c.symm
          have hA0 : V.child.tree.SuppTy A := hA.supp V.child.good V.child_has_c
          have hA1 : W.child.tree.SuppTy (A.subst θ) :=
            (hA.subst h.child.ok V.child.good W.child.good V.child_has_c).supp W.child.good
              (h.child.ok.sk.has _ V.child_has_c)
          rw [Env.semTy_cons_inst pW hcW (Tree.suppTy_abst_add (f := true) hA1), Ty.inst_abst,
            Env.semTy_cons_inst pV hcV (Tree.suppTy_abst_add (f := true) hA0), Ty.inst_abst,
            ← (h.env_push η true v).sem hA0]
          have e := Subst.env_semTy hM hA h.child.ok V.child.good W.child.good hη₁
            V.child_has_c
          rw [hV] at e
          exact e.symm
        · rw [key v hv]
        · have hη₁ : (η.push W.c v).Fits W.child.tree := hη.push W.good W.here true hv
          have hs : ((η.push W.c v).get (η.push W.c v).ρ₀ (W.contC (θ.at x).held)).isSome := by
            rw [Env.get_bnd hy' _ η.ρ₀]; exact hE
          rw [Term.interp_subst hM (h.diaBody hx (h.held hx)) (hη₁.openW hs) u]
          exact Term.interp_agree u ((h.env_push η true v).openW (V.contC x))
end

theorem Rel.interp_subst (hM : M.Full) {θ : Subst σ} {V W : View} (h : θ.On V W) {η : Env M}
    (hη : η.Fits W.tree) :
    ∀ {n : ℕ} (r : Rel σ V n), Rel.interp η (Rel.subst h r) = Rel.interp (θ.env η) r
  | _, .R r => by
      simp only [Rel.subst, Rel.interp]
      rw [Subst.env_world, h.focus]
  | _, .eval r t => by
      simp only [Rel.subst, Rel.interp, Rel.interp_subst hM h hη r, Term.interp_subst hM h hη t]

/-- ⭐**The substitution lemma**: a substituted formula holds just when the formula holds in the
    induced environment. -/
theorem sat_subst (hM : M.Full) : ∀ {Γ : Ctx} (φ : WFF σ Γ) {θ : Subst σ} {Δ : Ctx}
    (h : θ.OnC Γ Δ) {η : Env M}, η.Fits Δ.tree → (sat η (WFF.subst h φ) ↔ sat (θ.env η) φ)
  | _, .atom r, _, _, h, _, hη => by
      simp only [WFF.subst, sat, Rel.interp_subst hM h.view hη r]
  | _, .eq s t, _, _, h, _, hη => by
      simp only [WFF.subst, sat, Term.interp_subst hM h.view hη s, Term.interp_subst hM h.view hη t]
  | _, .top, _, _, _, _, _ => Iff.rfl
  | _, .bot, _, _, _, _, _ => Iff.rfl
  | _, .and φ ψ, _, _, h, _, hη => and_congr (sat_subst hM φ h hη) (sat_subst hM ψ h hη)
  | _, .or φ ψ, _, _, h, _, hη => or_congr (sat_subst hM φ h hη) (sat_subst hM ψ h hη)
  | _, .imp φ ψ, _, _, h, _, hη => imp_congr (sat_subst hM φ h hη) (sat_subst hM ψ h hη)
  | Γ, .all T hT φ, θ, Δ, h, η, hη => by
      have hT' : Δ.toView.WfTy (T.subst θ) := h.view.wfTy hT
      simp only [WFF.subst, sat]
      rw [Subst.env_world, Subst.env_semTy hM hT h.view.ok Γ.good Δ.good hη Γ.here,
        show η.world Γ.focus = η.world Δ.focus from congrArg η.world h.view.focus.symm]
      exact forall_congr' fun x =>
        (sat_subst hM φ (h.bind T hT hT') (hη.set (T.subst θ) hT' x)).trans
          (sat_agree φ (Subst.env_set h η T hT _))
  | Γ, .ex T hT φ, θ, Δ, h, η, hη => by
      have hT' : Δ.toView.WfTy (T.subst θ) := h.view.wfTy hT
      simp only [WFF.subst, sat]
      rw [Subst.env_world, Subst.env_semTy hM hT h.view.ok Γ.good Δ.good hη Γ.here,
        show η.world Γ.focus = η.world Δ.focus from congrArg η.world h.view.focus.symm]
      exact exists_congr fun x =>
        (sat_subst hM φ (h.bind T hT hT') (hη.set (T.subst θ) hT' x)).trans
          (sat_agree φ (Subst.env_set h η T hT _))
  | Γ, .nu m hm φ, θ, Δ, h, η, hη => by
      have hm' := h.view.ok.sk.has m hm
      have e : Δ.toView.newAt m = Γ.toView.newAt m := by
        change Δ.bd :: m = Γ.bd :: m
        rw [h.view.bd]
      have hc : ¬ Δ.tree.Has (Γ.toView.newAt m) := by rw [← e]; exact Δ.toView.not_has_bd m
      have ag : ∀ v, Env.Agree (Γ.tree.add (Γ.toView.newAt m) false)
          (θ.env (η.push (Δ.toView.newAt m) v)) ((θ.env η).push (Γ.toView.newAt m) v) :=
        fun v => by
          rw [e]
          exact Subst.env_push h.view.ok Δ.good (Γ.toView.not_has_bd m) hc η false v
      simp only [WFF.subst, sat]
      exact forall_congr' fun v => imp_congr_right fun hv =>
        (sat_subst hM φ (h.nu m hm hm') (hη.push Δ.good hm' false hv)).trans
          (sat_agree φ (ag v))
  | _, .goto t ha φ, _, _, h, _, hη => by
      simp only [WFF.subst, sat]
      exact sat_subst hM φ _ hη
  | Γ, .opn y hy φ, θ, Δ, h, η, hη => by
      obtain ⟨X, hX⟩ := id hy
      have hP := Subst.env_present hM hη h.view.ok Γ.good Δ.good hX
      simp only [WFF.subst, sat]
      rw [hP]
      exact and_congr_right fun hs => sat_subst hM φ _ (hη.openW hs)

end V14
