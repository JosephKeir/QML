import QML.QML_v12m_Model
import QML.QML_v12m_Collapse

/-!
# QML v12m — environments

An environment over a context gives an object of the right type to every VISIBLE address.
Projection components are read from their parent (`Env.ref`, following `Ctx.ref`): product
components by projection, and under T the `here` component of a necessary object by evaluating it
at the current world (reflexivity).  Entering a modality moves the environment into the modal view
of the context:

* `Env.boxPush env w'` — at an accessible world `w'`, the content `u.box` of each necessary
  `u` is its value at `w'`, and under 4 the kept `u.keep` is `u` kept at `w'` (`GFunc.keep`);
* `Env.diaPush env x hx w'` — at a world `w'` of the extent of the possible object `x`, its
  content `x.dia` is its one object there, and the necessary objects are read at `w'` as for `□`.

`Env.extend` declares a root (a quantifier slot or an eigenvariable).
-/

namespace V12M

variable [ModalSys]

theorem Ctx.diaIn_step_dia {Γ : Ctx} {x u : VarSymb} {X T : VarType}
    (hx : Γ.ref x = some (.VTypeDia X)) (h : (Γ.diaIn x) (.step u .dia) = some T) : X = T := by
  have h' := (Ctx.diaIn_dia h).2.2
  rw [hx] at h'
  exact VarType.VTypeDia.inj (Option.some.inj h')

/-- The content `x.keep.at` (`keepOpt`) has `x`'s content type. -/
theorem Ctx.diaIn_step_at {Γ : Ctx} {x u : VarSymb} {X T : VarType}
    (hx : Γ.ref x = some (.VTypeDia X)) (h : (Γ.diaIn x) (.step u .at) = some T) : X = T := by
  have h' := (Ctx.diaIn_at h).2.2
  rw [hx] at h'
  exact VarType.VTypeDia.inj (Option.some.inj h')

/-- An environment's respect for its opened witnesses, where there is nothing to check: no
    witness, or none whose content is declared (a `□` view).  Later files add rules
    (`ctxOf_wit`). -/
macro_rules | `(tactic| opened_triv) => `(tactic| (intro _ _ h _; cases h))
macro_rules | `(tactic| opened_triv) => `(tactic| (intro _ _ _ h; cases h))

/-- ⭐**A home's data** (`⇑`, docs §12.65): the world a context was entered from (`w₀`), that
    world's environment (its objects and witnesses, respecting its opened witnesses as
    `Frame.Env.opened`), and what B reads along the way home: the values there of this world's
    necessary objects (`back`) and its possible objects' contents there (`backPos`). -/
structure Frame.HomeData {σ : Signature} (F : Frame.{u, v} σ) (H : Ctx) (w : F.W) : Type u where
  w₀ : F.W
  val : ∀ v T, H v = some T → F.Dom T w₀
  wit : ∀ y X, H.wit y = some X → Part (F.Dom X w₀)
  opened : ∀ z Z (hz : H.wit z = some Z) (hv : H (.step z .dia) = some Z),
    ∃ hd : (wit z Z hz).Dom, val (.step z .dia) Z hv = (wit z Z hz).get hd
  back : ∀ {A : VarType}, F.Dom (.VTypeBox A) w → F.Dom A w₀
  backPos : ∀ {X : VarType}, F.Dom (.VTypeDia X) w → Part (F.Dom X w₀)

/-- ⭐**The stack of homes above a home `H`** (`⇑`, docs §12.65, §12.67): `H`'s data, then its own
    home's stack, or **absent** (`none`) where the home is not reachable (a substitution's absent
    level, B1's `ret`).  An absent level has no world, so the levels above it are absent too.
    Structural recursion on `H`, reaching its home through `some`, so it unfolds by definition on a
    known context. -/
def Frame.StackC {σ : Signature} (F : Frame.{u, v} σ) : (H : Ctx) → F.W → Type u
  | ⟨ty, wit, wd, ac, none, lk⟩, w =>
      Option ((_ : F.HomeData ⟨ty, wit, wd, ac, none, lk⟩ w) × PUnit)
  | ⟨ty, wit, wd, ac, some H', lk⟩, w =>
      Option ((d : F.HomeData ⟨ty, wit, wd, ac, some H', lk⟩ w) × Frame.StackC F H' d.w₀)
termination_by structural H => H

/-- ⭐**The stack of homes** (`⇑`, docs §12.65): for a context entered from a home, that home's data
    and the home's own stack, or absent.  Indexed by the home, so it passes through every
    home-copying operation.  Used through `push`, `absent` and `view`. -/
def Frame.Stack {σ : Signature} (F : Frame.{u, v} σ) : Option Ctx → F.W → Type u
  | none, _ => PUnit
  | some H, w => F.StackC H w

namespace Frame.Stack

variable {σ : Signature} {F : Frame.{u, v} σ}

/-- Push a home onto the stack. -/
def push {H : Ctx} {w : F.W} (d : F.HomeData H w) (s : F.Stack H.home d.w₀) :
    F.Stack (some H) w := by
  rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> exact some (Sigma.mk d s)

/-- An absent home: not reachable from here. -/
def absent {H : Ctx} {w : F.W} : F.Stack (some H) w := by
  rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> exact none

/-- No home reachable, whatever the home: absent above a home, trivial without one. -/
def absentAll : (o : Option Ctx) → {w : F.W} → F.Stack o w
  | none, _ => PUnit.unit
  | some _, _ => absent

/-- The top home's data and the rest of the stack, where the top is present. -/
def view {H : Ctx} {w : F.W} (s : F.Stack (some H) w) :
    Option ((d : F.HomeData H w) × F.Stack H.home d.w₀) := by
  rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> exact s

@[simp] theorem view_push {H : Ctx} {w : F.W} (d : F.HomeData H w) (s : F.Stack H.home d.w₀) :
    (push d s).view = some ⟨d, s⟩ := by
  rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

@[simp] theorem view_absent {H : Ctx} {w : F.W} : (absent : F.Stack (some H) w).view = none := by
  rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

/-- Every stack above a home is absent or a push. -/
theorem eq_of_view {H : Ctx} {w : F.W} (s : F.Stack (some H) w) :
    match s.view with
    | none => s = absent
    | some P => s = push P.1 P.2 := by
  rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> rcases s with _ | ⟨_, _⟩ <;> rfl

theorem view_inj {H : Ctx} {w : F.W} {s s' : F.Stack (some H) w} (h : s.view = s'.view) :
    s = s' := by
  rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> exact h

end Frame.Stack

/-- A home's data restricted to a smaller home: the same world and maps. -/
def Frame.HomeData.restrict {σ : Signature} {F : Frame.{u, v} σ} {H H' : Ctx} {w : F.W}
    (hty : ∀ v T, H v = some T → H' v = some T) (hwit : ∀ y X, H.wit y = some X → H'.wit y = some X)
    (d : F.HomeData H' w) : F.HomeData H w where
  w₀ := d.w₀
  val v T h := d.val v T (hty v T h)
  wit y X h := d.wit y X (hwit y X h)
  opened z Z hz hv := d.opened z Z (hwit z Z hz) (hty _ Z hv)
  back := d.back
  backPos := d.backPos

/-- A stack above a home restricted to a smaller home, level by level (`Ctx.HomeIncl`); an absent
    level stays absent. -/
def Frame.StackC.restrict {σ : Signature} {F : Frame.{u, v} σ} :
    (H H' : Ctx) → Ctx.HomeIncl H (some H') → {w : F.W} → F.StackC H' w → F.StackC H w
  | ⟨_, _, _, _, none, _⟩, ⟨_, _, _, _, _, _⟩, h, _, s =>
      match (Frame.Stack.view (H := ⟨_, _, _, _, _, _⟩) s) with
      | none => none
      | some P => some (Sigma.mk (P.1.restrict h.1 h.2.1) PUnit.unit)
  | ⟨_, _, _, _, some _, _⟩, ⟨_, _, _, _, none, _⟩, h, _, _ =>
      (Ctx.HomeIncl.none_false _ h.2.2.2).elim
  | ⟨_, _, _, _, some H₀, _⟩, ⟨_, _, _, _, some H₁, _⟩, h, _, s =>
      match s with
      | none => none
      | some P =>
          some (Sigma.mk (P.1.restrict h.1 h.2.1) (Frame.StackC.restrict H₀ H₁ h.2.2.2 P.2))
termination_by structural H => H

/-- ⭐**A stack restricted along included homes** (`Ctx.HomeRel`, level by level): what weakening
    does to the homes. -/
def Frame.Stack.restrict {σ : Signature} {F : Frame.{u, v} σ} :
    {o o' : Option Ctx} → (match o with | none => True | some H => Ctx.HomeIncl H o') →
      {w : F.W} → F.Stack o' w → F.Stack o w
  | none, _, _, _, _ => PUnit.unit
  | some _, none, h, _, _ => (Ctx.HomeIncl.none_false _ h).elim
  | some H, some H', h, _, s => Frame.StackC.restrict H H' h s

/-- Restricting a stack to the same homes changes nothing. -/
theorem Frame.StackC.restrict_self {σ : Signature} {F : Frame.{u, v} σ} :
    (H : Ctx) → (h : Ctx.HomeIncl H (some H)) → {w : F.W} → (s : F.StackC H w) →
      Frame.StackC.restrict H H h s = s
  | ⟨_, _, _, _, none, _⟩, _, _, s => by
      rcases s with _ | ⟨d, ⟨⟩⟩ <;> rfl
  | ⟨_, _, _, _, some H₀, _⟩, h, _, s => by
      rcases s with _ | ⟨d, s₀⟩
      · rfl
      · simp only [Frame.StackC.restrict, Frame.StackC.restrict_self H₀ h.2.2.2 s₀]
        rfl

theorem Frame.Stack.restrict_self {σ : Signature} {F : Frame.{u, v} σ} :
    (o : Option Ctx) → (h : match o with | none => True | some H => Ctx.HomeIncl H o) →
      {w : F.W} → (s : F.Stack o w) → Frame.Stack.restrict (o := o) (o' := o) h s = s
  | none, _, _, _ => rfl
  | some H, h, _, s => Frame.StackC.restrict_self H h s

/-- Restricting a pushed stack restricts the pushed data and the rest. -/
theorem Frame.Stack.restrict_push {σ : Signature} {F : Frame.{u, v} σ} {H H' : Ctx}
    (hH : Ctx.HomeIncl H (some H')) {w : F.W} (d : F.HomeData H' w) (s : F.Stack H'.home d.w₀) :
    Frame.Stack.restrict (o := some H) (o' := some H') hH (Frame.Stack.push d s) =
      Frame.Stack.push (d.restrict (Ctx.HomeIncl.some_iff.mp hH).1
        (Ctx.HomeIncl.some_iff.mp hH).2.1)
        (Frame.Stack.restrict (Ctx.HomeIncl.some_iff.mp hH).2.2.incl s) := by
  rcases H with ⟨_, _, _, _, _ | H₀, _⟩ <;> rcases H' with ⟨_, _, _, _, _ | H₁, _⟩
  · rfl
  · rfl
  · exact (Ctx.HomeIncl.none_false _ hH.2.2.2).elim
  · rfl

/-- Restricting an absent level leaves it absent. -/
theorem Frame.Stack.restrict_absent {σ : Signature} {F : Frame.{u, v} σ} {H H' : Ctx}
    (hH : Ctx.HomeIncl H (some H')) {w : F.W} :
    Frame.Stack.restrict (o := some H) (o' := some H') hH (Frame.Stack.absent (w := w)) =
      Frame.Stack.absent := by
  rcases H with ⟨_, _, _, _, _ | H₀, _⟩ <;> rcases H' with ⟨_, _, _, _, _ | H₁, _⟩
  · rfl
  · rfl
  · exact (Ctx.HomeIncl.none_false _ hH.2.2.2).elim
  · rfl

/-- Pushing equal data on equal stacks. -/
theorem Frame.Stack.push_congr {σ : Signature} {F : Frame.{u, v} σ} {H : Ctx} {w : F.W}
    {d₁ d₂ : F.HomeData H w} (e : d₁ = d₂) {s₁ : F.Stack H.home d₁.w₀} {s₂ : F.Stack H.home d₂.w₀}
    (es : HEq s₁ s₂) : Frame.Stack.push d₁ s₁ = Frame.Stack.push d₂ s₂ := by
  subst e
  cases eq_of_heq es
  rfl

/-- Home data given by its fields, equal when the objects and witnesses are. -/
theorem Frame.HomeData.mk_congr {σ : Signature} {F : Frame.{u, v} σ} {H : Ctx} {w w₀ : F.W}
    {v₁ v₂ : ∀ v T, H v = some T → F.Dom T w₀} {x₁ x₂ : ∀ y X, H.wit y = some X → Part (F.Dom X w₀)}
    {o₁ o₂} {b : ∀ {A : VarType}, F.Dom (.VTypeBox A) w → F.Dom A w₀}
    {p : ∀ {X : VarType}, F.Dom (.VTypeDia X) w → Part (F.Dom X w₀)} (hv : v₁ = v₂) (hx : x₁ = x₂) :
    (⟨w₀, v₁, x₁, o₁, b, p⟩ : F.HomeData H w) = ⟨w₀, v₂, x₂, o₂, b, p⟩ := by
  subst hv hx
  rfl

/-- ⭐An environment: an object for every visible address (`val`), and for every witness in view
    (branch `wip/in-atom`, docs §12.16) its value along the arrow just taken — present exactly when
    the arrow is in its extent, as a `Part` (`wit`).  It needs only the frame, so a model with its
    relations replaced has the same environments (`QML_v12m_SemAdmissible`). -/
structure Frame.Env {σ : Signature} (F : Frame.{u, v} σ) (Γ : Ctx) (w : F.W) : Type u where
  val : ∀ v T, Γ v = some T → F.Dom T w
  wit : ∀ y X, Γ.wit y = some X → Part (F.Dom X w) := fun _ _ _ => Part.none
  /-- ⭐It **respects its opened witnesses**: where a witness's content is in view as well
      (inside `◇_x`, or `◇⁰_y`), the witness is present and its content is the object there.  The
      two names for one object agree, so no environment can tell them apart. -/
  opened : ∀ z Z (hz : Γ.wit z = some Z) (hv : Γ (.step z .dia) = some Z),
    ∃ hd : (wit z Z hz).Dom, val (.step z .dia) Z hv = (wit z Z hz).get hd := by opened_triv
  /-- ⭐`⇑`'s **stack** (docs §12.65): the homes this context was entered from.  Only with `⇑` in
      force (`ModalSys.upOn`); dismissed by default while it is off (`up_off`). -/
  up : ModalSys.upOn = true → F.Stack Γ.home w := by
    intro hU; up_off hU

/-- An environment given by its objects: a witness whose content is in view is present with it,
    every other one absent, and no home reachable (`Frame.Stack.absentAll`). -/
def Frame.Env.ofVal {σ : Signature} {F : Frame.{u, v} σ} {Γ : Ctx} {w : F.W}
    (f : ∀ v T, Γ v = some T → F.Dom T w) : F.Env Γ w where
  val := f
  wit z Z _ := if hv : Γ (.step z .dia) = some Z then Part.some (f _ Z hv) else Part.none
  opened z Z _ hv := by
    split
    · exact ⟨trivial, rfl⟩
    · contradiction
  up _ := Frame.Stack.absentAll _

/-- A home's data with the rest of the stack, as an environment of the home. -/
def Frame.HomeData.toEnv {σ : Signature} {F : Frame.{u, v} σ} {H : Ctx} {w : F.W}
    (d : F.HomeData H w) (s : F.Stack H.home d.w₀) : F.Env H d.w₀ where
  val := d.val
  wit := d.wit
  opened := d.opened
  up _ := s

namespace Model

variable {σ : Signature} (M : Model.{u, v} σ)

/-- An environment of the model: one of its frame. -/
abbrev Env (Γ : Ctx) (w : M.frame.W) : Type u := M.frame.Env Γ w

instance {Γ : Ctx} {w : M.frame.W} :
    CoeFun (M.Env Γ w) (fun _ => ∀ v T, Γ v = some T → M.frame.Dom T w) := ⟨Frame.Env.val⟩

/-- An environment written as a function (`Frame.Env.ofVal`). -/
instance {Γ : Ctx} {w : M.frame.W} :
    Coe (∀ v T, Γ v = some T → M.frame.Dom T w) (M.Env Γ w) := ⟨Frame.Env.ofVal⟩

/-- The component of an object along a projection step. -/
def stepObj {w : M.frame.W} {U T : VarType} {s : Step} (hs : s.isStruct = true)
    (h : U.step s = some T) (a : M.frame.Dom U w) : M.frame.Dom T w := by
  cases U <;> cases s <;> (try cases hs) <;> (try cases h)
  · exact a.1
  · exact a.2
  · exact (VarType.step_here h).2 ▸ M.necEval a ⟨w, ⟨M.frame.refl (VarType.step_here h).1 w⟩⟩

variable {M}

/-- ⭐A possible object read along an arrow: present exactly when the arrow is in its extent, with
    its content there.  What a witness is worth one view in. -/
def posPart {X : VarType} {w : M.frame.W} (p : M.frame.Dom (.VTypeDia X) w) (w' : M.frame.Acc w) :
    Part (M.frame.Dom X w'.1) :=
  ⟨w' ∈ (M.posEval p).1, fun hm => (M.posEval p).2 ⟨w', hm⟩⟩

/-- Environments are equal when their objects, their witnesses and their stacks are (the last
    dismissed by default while `⇑` is off). -/
theorem Env.ext' {Γ : Ctx} {w : M.frame.W} {e₁ e₂ : M.Env Γ w}
    (hv : ∀ v T (h : Γ v = some T), e₁ v T h = e₂ v T h)
    (hw : ∀ y X (h : Γ.wit y = some X), e₁.wit y X h = e₂.wit y X h)
    (hu : ∀ hU, e₁.up hU = e₂.up hU := by
      intro hU; up_off hU) : e₁ = e₂ := by
  obtain ⟨v₁, w₁, _, u₁⟩ := e₁
  obtain ⟨v₂, w₂, _, u₂⟩ := e₂
  have h₁ : v₁ = v₂ := funext fun v => funext fun T => funext fun h => hv v T h
  have h₂ : w₁ = w₂ := funext fun y => funext fun X => funext fun h => hw y X h
  have h₃ : u₁ = u₂ := funext hu
  subst h₁ h₂ h₃
  rfl

/-- An opened witness is present, with its content the object at its content address. -/
theorem Env.wit_opened {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) {z : VarSymb} {Z : VarType}
    (hz : Γ.wit z = some Z) (hv : Γ (.step z .dia) = some Z) :
    env.wit z Z hz = Part.some (env (.step z .dia) Z hv) := by
  obtain ⟨hd, he⟩ := env.opened z Z hz hv
  rw [he]
  exact (Part.some_get hd).symm

/-- Environments are equal when their objects are, and their witnesses whose content is not in
    view (an opened witness is its content, `Env.wit_opened`). -/
theorem Env.ext_val {Γ : Ctx} {w : M.frame.W} {e₁ e₂ : M.Env Γ w}
    (hv : ∀ v T (h : Γ v = some T), e₁ v T h = e₂ v T h)
    (hw : ∀ y X (h : Γ.wit y = some X), Γ (.step y .dia) ≠ some X →
      e₁.wit y X h = e₂.wit y X h)
    (hu : ∀ hU, e₁.up hU = e₂.up hU := by
      intro hU; up_off hU) : e₁ = e₂ :=
  Env.ext' hv (fun y X h => by
    by_cases ho : Γ (.step y .dia) = some X
    · rw [e₁.wit_opened h ho, e₂.wit_opened h ho, hv]
    · exact hw y X h ho) hu

/-- The object at a reachable address: projection components from the parent. -/
def Env.ref {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) :
    (v : VarSymb) → {T : VarType} → Γ.ref v = some T → M.frame.Dom T w
  | .root r, _, h => env (.root r) _ h
  | .step v s, T, h =>
      if hs : s.isStruct = true then
        match hU : Γ.ref v with
        | some U =>
            M.stepObj hs (by rw [Ctx.ref_step_proj Γ v hs, hU] at h; exact h)
              (Env.ref env v hU)
        | none => False.elim (by rw [Ctx.ref_step_proj Γ v hs, hU] at h; cases h)
      else env (.step v s) T (by rw [Ctx.ref_step_nonproj Γ v hs] at h; exact h)

/-- Into a `□`, at an accessible world: the objects. -/
def Env.boxPushVal {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (w' : M.frame.Acc w) :
    ∀ v T, Γ.boxIn v = some T → M.frame.Dom T w'.1
  | .step u .box, _, h => M.necEval (env.ref u (Ctx.boxIn_step_box h)) w'
  | .step u .keep, _, h =>
      M.necEval (GFunc.eval M.ops (GFunc.keep (σ := σ) (Ctx.boxIn_keep h).1 (Ctx.boxIn_keep h).2.2)
        w (env.ref u (Ctx.boxIn_keep h).2.1)) w'
  | .root _, _, h => False.elim (by cases h)
  | .step _ .fst, _, h => False.elim (by cases h)
  | .step _ .snd, _, h => False.elim (by cases h)
  | .step _ .dia, _, h => False.elim (by cases h)
  | .step _ .here, _, h => False.elim (by cases h)

/-- ⭐**Into a `□`, the home pushed**: this world, its objects and witnesses, and B's readings
    back here along the arrow back `r` (docs §12.70 (α′)). -/
def Env.boxHome {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (w' : M.frame.Acc w)
    (r : M.frame.R w'.1 w) : M.frame.HomeData Γ w'.1 where
  w₀ := w
  val := env.val
  wit := env.wit
  opened := env.opened
  back := fun n => M.necEval n ⟨w, ⟨r⟩⟩
  backPos := fun x => posPart x ⟨w, ⟨r⟩⟩

/-- ⭐Into a `□`, at an accessible world, along the arrow back `c` (read only where `⇑` is in
    force; by default `Frame.someBack`, which nothing but `⇑` can tell from another): the objects,
    each possible object of `Γ` as a witness, present exactly when the arrow is in its extent, with
    its content there, and this world pushed as home. -/
def Env.boxPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (w' : M.frame.Acc w)
    (c : M.frame.Back w' := M.frame.someBack w') : M.Env Γ.boxIn w'.1 where
  val := env.boxPushVal w'
  wit y _ h := posPart (env.ref y (Ctx.boxIn_wit.mp h).2.2) w'
  up hU := Frame.Stack.push (env.boxHome w' (c hU)) (env.up hU)

/-- Into a `◇_x`, at a world of the extent of the possible object `x`: the objects. -/
def Env.diaPushVal {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (x : VarSymb) {X : VarType}
    (hx : Γ.ref x = some (.VTypeDia X)) (w' : (M.posEval (env.ref x hx)).1) :
    ∀ v T, Γ.diaIn x v = some T → M.frame.Dom T w'.1.1
  | .step _ .dia, _, h => Ctx.diaIn_step_dia hx h ▸ (M.posEval (env.ref x hx)).2 w'
  | .step _ .at, _, h => Ctx.diaIn_step_at hx h ▸ (M.posEval (env.ref x hx)).2 w'
  | .step u .box, T, h => env.boxPushVal w'.1 (.step u .box) T h
  | .step u .keep, T, h => env.boxPushVal w'.1 (.step u .keep) T h
  | .root _, _, h => False.elim (by cases h)
  | .step _ .fst, _, h => False.elim (by cases h)
  | .step _ .snd, _, h => False.elim (by cases h)
  | .step _ .here, _, h => False.elim (by cases h)

/-- Into a `◇_x`, at a world of the extent of the possible object `x`; the witnesses as in the
    `□` view. -/
def Env.diaPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (x : VarSymb) {X : VarType}
    (hx : Γ.ref x = some (.VTypeDia X)) (w' : (M.posEval (env.ref x hx)).1)
    (c : M.frame.Back w'.1 := M.frame.someBack w'.1) : M.Env (Γ.diaIn x) w'.1.1 where
  val := env.diaPushVal x hx w'
  wit := (env.boxPush w'.1 c).wit
  up := (env.boxPush w'.1 c).up
  opened z Z _ hv := by
    have hzx : z = x := (Ctx.diaIn_dia hv).2.1
    subst hzx
    have hXZ := Ctx.diaIn_step_dia hx hv
    subst hXZ
    exact ⟨w'.2, rfl⟩

/-- Declare a root with an object.  The witnesses stay. -/
def Env.extend {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (r : Root) {T : VarType}
    (o : M.frame.Dom T w) : M.Env (Γ.insert r T) w where
  val v U h :=
    if hv : v = .root r then
      (show T = U by rw [hv] at h; simpa [Ctx.insert] using h) ▸ o
    else env v U (Ctx.insert_ne_some h hv)
  wit y X h := env.wit y X (Ctx.insert_wit_some h)
  up := env.up
  opened z Z hz hv := by
    have hne : VarSymb.step z .dia ≠ .root r := fun he => by cases he
    have hv' : Γ (.step z .dia) = some Z := Ctx.insert_ne_some hv hne
    obtain ⟨hd, he⟩ := env.opened z Z (Ctx.insert_wit_some hz) hv'
    refine ⟨hd, ?_⟩
    rw [dif_neg hne]
    exact he

/-- ⭐Into the view of the witness `y` (`◇⁰_y`), at the same world, where it is present: its
    content in view. -/
def Env.optPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (y : VarSymb) {X : VarType}
    (hy : Γ.wit y = some X) (hd : (env.wit y X hy).Dom) : M.Env (Γ.optIn y) w where
  val v T h :=
    if hv : v = .step y .dia then
      (show X = T by
        subst hv
        rw [Ctx.optIn_content hy] at h
        exact Option.some.inj h) ▸ (env.wit y X hy).get hd
    else env v T (by rwa [Ctx.optIn_ne hv] at h)
  wit := env.wit
  up := env.up
  opened z Z hz hv := by
    by_cases hzy : z = y
    · subst hzy
      have hXZ : X = Z := Option.some.inj (hy.symm.trans hz)
      subst hXZ
      exact ⟨hd, by rw [dif_pos rfl]⟩
    · have hne : VarSymb.step z .dia ≠ .step y .dia := fun he => hzy (by cases he; rfl)
      have hv' : Γ (.step z .dia) = some Z := by rwa [Ctx.optIn_ne hne] at hv
      obtain ⟨hd', he⟩ := env.opened z Z hz hv'
      exact ⟨hd', by rw [dif_neg hne]; exact he⟩

/-! ### Identity witnesses (M2, docs §12.30) -/

/-- ⭐**An identity witness's value**: its possible object read at the identity arrow, present
    exactly when the identity arrow is in its extent.  Computed, not stored: `(env.boxPush
    reflAcc).wit y` is it by definition (docs §12.30). -/
def Env.witT {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (y : VarSymb) {X : VarType}
    (h : Γ.witT y = some X) : Part (M.frame.Dom X w) :=
  posPart (env.ref y (Ctx.witT_spec h).2.2) (M.frame.reflAcc (Ctx.witT_spec h).1 w)

/-- ⭐The environment **respects its identity contents**: a declared `z.at` holds `z`'s content at
    the identity arrow, which is present.  A content is read through the model, so this is a
    hypothesis of soundness rather than a field of `Frame.Env` (docs §12.30). -/
def Env.OpenedT {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) : Prop :=
  ∀ z Z (hz : Γ.witT z = some Z) (hv : Γ (.step z .at) = some Z),
    ∃ hd : (env.witT z hz).Dom, env (.step z .at) Z hv = (env.witT z hz).get hd

/-- ⭐Into the identity view of `y` (`◇⁰ᵀ_y`), at the same world, where `y` is present at the
    identity arrow: its content there in view. -/
def Env.optPushT {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (y : VarSymb) {X : VarType}
    (hy : Γ.witT y = some X) (hd : (env.witT y hy).Dom) : M.Env (Γ.optInT y) w where
  val v T h :=
    if hv : v = .step y .at then
      (show X = T by
        subst hv
        rw [Ctx.optInT_content hy] at h
        exact Option.some.inj h) ▸ (env.witT y hy).get hd
    else env v T (by rwa [Ctx.optInT_ne hv] at h)
  wit := env.wit
  up := env.up
  opened z Z hz hv := by
    have hne : VarSymb.step z .dia ≠ .step y .at := fun he => by cases he
    have hv' : Γ (.step z .dia) = some Z := by rwa [Ctx.optInT_ne hne] at hv
    obtain ⟨hd', he⟩ := env.opened z Z hz hv'
    exact ⟨hd', by rw [dif_neg hne]; exact he⟩

/-! ### `⇑`'s environment (docs §12.65) -/

/-- The objects of `⇑`'s view from `Γ` entered from `H`, at the home's world: a back entry
    `n.up back 0` is B's value at home of `n : □A` (`HomeData.back`); a shifted address is the
    home's object. -/
def Env.upVal {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w) (d : M.frame.HomeData H w) :
    ∀ v T, Γ.upFrom H v = some T → M.frame.Dom T d.w₀ := fun v T h =>
  match hb : v.backOf, hu : v.upUnshift with
  | some n, _ => d.back (env.ref n (Ctx.backTy_ref (by rw [Ctx.upFrom_ty, hb] at h; exact h)).2)
  | none, some v' => d.val v' T (by rw [Ctx.upFrom_ty, hb, hu] at h; exact h)
  | none, none => False.elim (by rw [Ctx.upFrom_ty, hb, hu] at h; cases h)

/-- The witnesses of `⇑`'s view: a back witness `x.up back 0` is `x`'s content at home
    (`HomeData.backPos`); a shifted one is the home's witness. -/
def Env.upWit {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w) (d : M.frame.HomeData H w) :
    ∀ y X, (Γ.upFrom H).wit y = some X → Part (M.frame.Dom X d.w₀) := fun y X h =>
  match hb : y.backOf, hu : y.upUnshift with
  | some x, _ =>
      d.backPos (env.ref x (Ctx.backWit_ref (by rw [Ctx.upFrom_wit, hb] at h; exact h)).2)
  | none, some y' => d.wit y' X (by rw [Ctx.upFrom_wit, hb, hu] at h; exact h)
  | none, none => False.elim (by rw [Ctx.upFrom_wit, hb, hu] at h; cases h)

theorem Env.upVal_shift {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w) (d : M.frame.HomeData H w)
    (v : VarSymb) (T : VarType) (h : Γ.upFrom H v.upShift = some T) :
    env.upVal d v.upShift T h = d.val v T (by rwa [Ctx.upFrom_upShift] at h) := by
  unfold Env.upVal
  split
  next _ hb => exact absurd hb (by rw [VarSymb.backOf_upShift]; simp)
  next _ _ hu =>
    rw [VarSymb.upUnshift_upShift] at hu
    cases hu
    rfl
  next _ hu =>
    rw [VarSymb.upUnshift_upShift] at hu
    cases hu

theorem Env.upWit_shift {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w) (d : M.frame.HomeData H w)
    (y : VarSymb) (X : VarType) (h : (Γ.upFrom H).wit y.upShift = some X) :
    env.upWit d y.upShift X h = d.wit y X (by rwa [Ctx.upFrom_wit_upShift] at h) := by
  unfold Env.upWit
  split
  next _ hb => exact absurd hb (by rw [VarSymb.backOf_upShift]; simp)
  next _ _ hu =>
    rw [VarSymb.upUnshift_upShift] at hu
    cases hu
    rfl
  next _ hu =>
    rw [VarSymb.upUnshift_upShift] at hu
    cases hu

theorem Env.upVal_back {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w) (d : M.frame.HomeData H w)
    (n : VarSymb) (T : VarType) (h : Γ.upFrom H (.step n (.up .back 0)) = some T) :
    env.upVal d (.step n (.up .back 0)) T h = d.back (env.ref n (Ctx.backTy_ref h).2) := by
  unfold Env.upVal
  split
  next _ hb =>
    cases hb
    rfl
  next _ hb _ => cases hb
  next hb _ => cases hb

theorem Env.upWit_back {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w) (d : M.frame.HomeData H w)
    (x : VarSymb) (X : VarType) (h : (Γ.upFrom H).wit (.step x (.up .back 0)) = some X) :
    env.upWit d (.step x (.up .back 0)) X h = d.backPos (env.ref x (Ctx.backWit_ref h).2) := by
  unfold Env.upWit
  split
  next _ hb =>
    cases hb
    rfl
  next _ hb _ => cases hb
  next hb _ => cases hb

/-- A witness of the up view is a shifted home witness or a back witness. -/
theorem Ctx.upFrom_wit_cases {Γ H : Ctx} {y : VarSymb} {X : VarType}
    (h : (Γ.upFrom H).wit y = some X) :
    (∃ y', y = y'.upShift ∧ H.wit y' = some X) ∨ y.backOf.isSome = true := by
  rw [Ctx.upFrom_wit] at h
  cases hb : y.backOf with
  | some x => exact .inr rfl
  | none =>
      rw [hb] at h
      left
      cases hu : y.upUnshift with
      | none => rw [hu] at h; cases h
      | some y' =>
          rw [hu] at h
          exact ⟨y', VarSymb.eq_upShift_of_upUnshift hu, h⟩

/-- ⭐**The environment of `⇑`'s view from `Γ` entered from `H`** (docs §12.65), at the home's
    world: the home's objects and witnesses one level out, B's back values and back witnesses, and
    the home's own stack. -/
def Env.upEnvOf {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w) (d : M.frame.HomeData H w)
    (s : M.frame.Stack H.home d.w₀) : M.Env (Γ.upFrom H) d.w₀ where
  val := env.upVal d
  wit := env.upWit d
  opened z Z hz hv := by
    rcases Ctx.upFrom_wit_cases hz with ⟨z', rfl, hz'⟩ | hb
    · have hv' : H (.step z' .dia) = some Z := by
        rw [← Ctx.upFrom_upShift Γ H]; exact hv
      obtain ⟨hd, he⟩ := d.opened z' Z hz' hv'
      rw [Env.upWit_shift]
      refine ⟨hd, ?_⟩
      rw [← he]
      exact Env.upVal_shift env d (.step z' .dia) Z hv
    · exfalso
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hb
      have hu := VarSymb.upUnshift_of_backOf hx
      rw [Ctx.upFrom_ty] at hv
      simp [VarSymb.backOf, VarSymb.upUnshift, hu] at hv
  up _ := s

theorem Env.upEnvOf_val {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w) (d : M.frame.HomeData H w)
    (s : M.frame.Stack H.home d.w₀) : (env.upEnvOf d s).val = env.upVal d := rfl

theorem Env.upEnvOf_wit {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w) (d : M.frame.HomeData H w)
    (s : M.frame.Stack H.home d.w₀) : (env.upEnvOf d s).wit = env.upWit d := rfl

/-- `⇑`'s home world and environment off a stack above `H`: none where the top is absent. -/
def Env.upPair {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w) (s : M.frame.Stack (some H) w) :
    Option ((w₀ : M.frame.W) × M.Env (Γ.upFrom H) w₀) :=
  s.view.map fun P => ⟨P.1.w₀, env.upEnvOf P.1 P.2⟩

theorem Env.upPair_push {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w) (d : M.frame.HomeData H w)
    (s : M.frame.Stack H.home d.w₀) :
    env.upPair (Frame.Stack.push d s) = some ⟨d.w₀, env.upEnvOf d s⟩ := by
  rw [Env.upPair, Frame.Stack.view_push]
  rfl

theorem Env.upPair_absent {Γ H : Ctx} {w : M.frame.W} (env : M.Env Γ w) :
    env.upPair (Frame.Stack.absent (H := H)) = none := by
  rw [Env.upPair, Frame.Stack.view_absent]
  rfl

/-- `⇑`'s home world and environment, read off the stack. -/
def Env.upAt {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hU : ModalSys.upOn = true) :
    (o : Option Ctx) → Γ.home = o →
      Option ((w₀ : M.frame.W) × M.Env (Γ.upFrom (o.getD Ctx.empty)) w₀)
  | none, _ => none
  | some _, ho => env.upPair (ho ▸ env.up hU)

/-- ⭐**`⇑`'s home world and environment** (`Env.upEnvOf` at the stack's top): none where the
    home is absent (docs §12.67, partial stacks). -/
def Env.upView {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) (hU : ModalSys.upOn = true) :
    Option ((w₀ : M.frame.W) × M.Env Γ.up w₀) :=
  env.upAt hU Γ.home rfl

end Model

end V12M
